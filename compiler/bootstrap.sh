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
# An older `ahom` has an older library, which can lack what the compiler uses now. The one in Rust
# holds the library of this folder, and knows no `dev`.
if AHOM_STD="$here/../library" "$first" dev runtime "$here/rt/main.ah" "$work/rt.o" 2> /dev/null \
    && [ -s "$work/rt.o" ]; then
    AHOM_STD="$here/../library" AHOM_RT="$work/rt.o" sh "$here/make.sh" "$first" "$work/one"
else
    sh "$here/make.sh" "$first" "$work/one"
fi
sh "$here/make.sh" "$work/one/bin/ahom$end" "$work/two"
sh "$here/make.sh" "$work/two/bin/ahom$end" "$work/three"
# The linker may write the name of the file, which is the same for all of them.
cmp "$work/two/bin/ahom$end" "$work/three/bin/ahom$end"
cmp "$work/two/lib/ahom/rt.o" "$work/three/lib/ahom/rt.o"
mkdir -p "$to"
cp -R "$work/three/." "$to/"
# Copying makes two files of one.
ln -f "$to/bin/ahom$end" "$to/bin/awm$end" 2> /dev/null || true
"$to/bin/ahom$end" --version
