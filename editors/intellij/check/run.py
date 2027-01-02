"""Looks at the built plugin inside of a real IDE, without windows and without the IDE's own settings:

    python3 editors/intellij/check/run.py IDE PLUGIN AHOM OUT [FILE..]

IDE is `Contents` inside of an app on macOS. PLUGIN is the folder `ahom` that build.sh makes. OUT is a folder
that does not exist yet, and gets the settings, caches and logs. On macOS, a sandbox keeps the IDE from
writing anywhere else and from using the network. Each FILE is split by the plugin as well, and compared with
what the extension for VS Code finds in it.
"""
import json
import os
import pathlib
import shutil
import subprocess
import sys

here = pathlib.Path(__file__).resolve().parent
ide, plugin, ahom, out = (pathlib.Path(a).resolve() for a in sys.argv[1:5])
out.mkdir(parents=True)
plugins = out / "plugins"
shutil.copytree(plugin, plugins / "ahom")

java_home = os.environ.get("JAVA_HOME")
tool = (lambda n: f"{java_home}/bin/{n}") if java_home else (lambda n: n)
jars = [*ide.glob("lib/*.jar"), *ide.glob("plugins/textmate-plugin/lib/**/*.jar"), *(plugin / "lib").glob("*.jar")]
classes = out / "classes"
subprocess.run([tool("javac"), "-nowarn", "-proc:none", "--release", "21", "-cp", ":".join(map(str, jars)),
                "-d", classes, here / "src/org/ahomlang/check/Check.java"], check=True)
(plugins / "check/lib").mkdir(parents=True)
subprocess.run([tool("jar"), "--create", "--file", plugins / "check/lib/check.jar", "-C", classes, ".",
                "-C", here, "META-INF/plugin.xml"], check=True)

files = []
for i, name in enumerate(sys.argv[5:]):
    to = out / "files" / f"{i}.ah"
    to.parent.mkdir(exist_ok=True)
    shutil.copyfile(name, to)
    files.append(to)
find = """const fs = require("fs"); const { scan } = require(process.argv[1]);
for (const f of process.argv.slice(2)) fs.writeFileSync(f + ".places",
  scan(fs.readFileSync(f, "utf8")).filter((s) => s.kind !== "bench").map((s) => `${s.kind} ${s.name}\\n`).join(""));"""
if files:
    subprocess.run(["node", "-e", find, here / "../../vscode/lib/scan.js", *files], check=True)

info = json.loads((ide / "Resources/product-info.json").read_text())
launch = info["launch"][0]
fill = lambda a: a.replace("$APP_PACKAGE/Contents", str(ide)).replace("$IDE_HOME", str(ide))
given = [a for a in map(fill, launch["additionalJvmArguments"]) if "splash" not in a]
options = [a for a in (ide / launch["vmOptionsFilePath"].removeprefix("../")).read_text().split("\n") if a.startswith("-")]
java = ide / launch["javaExecutablePath"].removeprefix("../") if "javaExecutablePath" in launch else ide / "jbr/Contents/Home/bin/java"
home = out / "home"
home.mkdir()
command = [
    str(java), "-cp", ":".join(str(ide / "lib" / j) for j in launch["bootClassPathJarNames"]), *options, *given,
    "-Djava.awt.headless=true", f"-Duser.home={home}", f"-Didea.config.path={out}/config", f"-Didea.system.path={out}/system",
    f"-Didea.log.path={out}/log", f"-Didea.plugins.path={plugins}", "-Didea.trust.all.projects=false",
    f"-Djava.io.tmpdir={out}", launch.get("mainClass", "com.intellij.idea.Main"),
    "ahomCheck", str(out / "project"), str(ahom), str(out / "result"), *map(str, files),
]
(out / "project").mkdir()
if sys.platform == "darwin":
    rules = f"""(version 1)(allow default)(deny network*)(allow network* (local unix-socket))(allow network* (remote unix-socket))
      (allow network-bind network-inbound (local ip "localhost:*"))(allow network-outbound (remote ip "localhost:*"))
      (deny file-write*)(allow file-write* (subpath "{out}") (subpath "/dev") (subpath "/private/var/folders"))
      (deny mach-lookup (global-name "com.apple.cfprefsd.agent") (global-name "com.apple.cfprefsd.daemon"))"""
    command = ["sandbox-exec", "-p", rules, *command]
env = {k: v for k, v in os.environ.items() if not k.startswith(("AHOM", "JAVA"))} | {"HOME": str(home)}
try:
    with open(out / "said", "wb") as said:
        subprocess.run(command, env=env, stdout=said, stderr=subprocess.STDOUT, timeout=400)
except subprocess.TimeoutExpired:
    print("the IDE did not come to an end")
result = out / "result"
print(result.read_text() if result.exists() else f"no result; look at {out}/said and {out}/log")
sys.exit(0 if result.exists() and result.read_text().endswith("\n0 failed\n") else 1)
