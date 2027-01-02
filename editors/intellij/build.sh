#!/bin/sh
# Builds the plugin with nothing but a JDK and an IDE that is installed, without Gradle and without
# downloads: sh editors/intellij/build.sh IDE OUT
# IDE is the folder with `lib` and `plugins`, which is `Contents` inside of an app on macOS. It has to be
# of the oldest version that the plugin supports, or newer. OUT is a folder that does not exist yet.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
ide=${1:?the folder of an IDE}
out=${2:?a new folder for what is built}
javac=${JAVA_HOME:+$JAVA_HOME/bin/}javac
jar=${JAVA_HOME:+$JAVA_HOME/bin/}jar

if [ -e "$out" ]; then
    echo "$out is there already; name a new folder" >&2
    exit 1
fi
version=$(sed -n 's:.*<version>\(.*\)</version>.*:\1:p' "$here/src/main/resources/META-INF/plugin.xml")
classpath=$(find "$ide/lib" "$ide/plugins/textmate-plugin/lib" -name '*.jar' | tr '\n' ':')
mkdir -p "$out/classes" "$out/ahom/lib" "$out/ahom/textmate/syntaxes"
out=$(cd "$out" && pwd)
find "$here/src/main/java" -name '*.java' > "$out/sources"
"$javac" -nowarn -proc:none --release 21 -encoding UTF-8 -cp "$classpath" -d "$out/classes" @"$out/sources"
"$jar" --create --file "$out/ahom/lib/ahom-intellij-$version.jar" \
    -C "$out/classes" . -C "$here/src/main/resources" .
cp "$here/src/main/bundle/package.json" "$here/../vscode/language-configuration.json" "$out/ahom/textmate/"
cp "$here/../vscode/syntaxes/ahom.tmLanguage.json" "$out/ahom/textmate/syntaxes/"
(cd "$out" && "$jar" --create --no-manifest --file "ahom-intellij-$version.zip" ahom)
echo "$out/ahom-intellij-$version.zip"
