#!/bin/sh
# Installs the newest `ahom`, or the version that AHOM_VERSION names, into ~/.ahom or AHOM_HOME.
set -eu

repo="https://github.com/michaelspeed/ahom"
home="${AHOM_HOME:-$HOME/.ahom}"

fail() {
    echo "error: $1" >&2
    exit 1
}

case "$(uname -s) $(uname -m)" in
    "Darwin arm64") target=aarch64-apple-darwin ;;
    "Darwin x86_64") target=x86_64-apple-darwin ;;
    "Linux x86_64") target=x86_64-unknown-linux-gnu ;;
    "Linux aarch64" | "Linux arm64") target=aarch64-unknown-linux-gnu ;;
    *) fail "there is no ready-made ahom for $(uname -s) $(uname -m); see the README to build it" ;;
esac

if [ -n "${AHOM_VERSION:-}" ]; then
    from="$repo/releases/download/v${AHOM_VERSION#v}"
else
    from="$repo/releases/latest/download"
fi

dir="$(mktemp -d)"
trap 'rm -rf "$dir"' EXIT
file="ahom-$target.tar.gz"
echo "downloading $from/$file"
for f in "$file" "$file.sha256"; do
    curl --proto '=https' --tlsv1.2 -fsSL "$from/$f" -o "$dir/$f" || fail "cannot download $f"
done
cd "$dir"
if command -v sha256sum > /dev/null; then
    sha256sum -c "$file.sha256" > /dev/null || fail "$file is damaged"
else
    shasum -a 256 -c "$file.sha256" > /dev/null || fail "$file is damaged"
fi
tar xzf "$file"
mkdir -p "$home/bin" "$home/lib"
# A program that runs keeps its old file this way.
for f in bin/ahom lib/libahom_ui.a; do
    [ -e "ahom/$f" ] || continue
    cp "ahom/$f" "$home/$f.new"
    mv -f "$home/$f.new" "$home/$f"
done
# The package manager is the same file under another name. Older versions have none.
if [ -e ahom/bin/awm ]; then
    ln -f "$home/bin/ahom" "$home/bin/awm" 2> /dev/null || cp "$home/bin/ahom" "$home/bin/awm"
fi
# The standard library and the runtime.
if [ -d ahom/lib/ahom ]; then
    rm -rf "$home/lib/ahom"
    cp -R ahom/lib/ahom "$home/lib/ahom"
fi

"$home/bin/ahom" --version
command -v cc > /dev/null || echo "note: ahom needs a C compiler named \`cc\` to link programs"
case ":$PATH:" in
    *":$home/bin:"*) ;;
    *) echo "add this to your shell's settings: export PATH=\"$home/bin:\$PATH\"" ;;
esac
