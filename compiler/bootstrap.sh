#!/bin/sh
# Makes `ahom` from its sources, with nothing but an `ahom` and a linker: sh compiler/bootstrap.sh FOLDER
#
# The first one is `$AHOM`, or the one that is installed, or else the newest release. What it makes
# is made once more by itself, and then a third time, which has to give the same bytes.
set -eu
to=$1
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
first=${AHOM:-$(command -v ahom || true)}
if [ -z "$first" ]; then
    AHOM_HOME="$work/release" sh "$here/../install.sh" > /dev/null
    first="$work/release/bin/ahom"
fi
end=
case "$(uname -s)" in MINGW* | MSYS*) end=.exe ;; esac
sh "$here/make.sh" "$first" "$work/one"
sh "$here/make.sh" "$work/one/bin/ahom$end" "$work/two"
sh "$here/make.sh" "$work/two/bin/ahom$end" "$work/three"
# The linker may write the name of the file, which is the same for all of them.
cmp "$work/two/bin/ahom$end" "$work/three/bin/ahom$end"
cmp "$work/two/lib/ahom/rt.o" "$work/three/lib/ahom/rt.o"
mkdir -p "$to"
cp -R "$work/three/." "$to/"
"$to/bin/ahom$end" --version
