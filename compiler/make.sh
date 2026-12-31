#!/bin/sh
# Makes `ahom` with an `ahom` that is there already, and puts it into a folder together with the
# standard library and the runtime: sh compiler/make.sh AHOM FOLDER
set -eu
with=$1
to=$2
here=$(cd "$(dirname "$0")/.." && pwd)
mkdir -p "$to/bin" "$to/lib/ahom"
rm -rf "$to/lib/ahom/std" "$to/lib/ahom/rt" "$to/lib/ahom/rt.o"
rm -rf "$to/lib/ahom/ui" "$to/lib/ahom/ui.o"
cp "$here/crates/ahom_check/src/prelude.ah" "$to/lib/ahom/prelude.ah"
cp -R "$here/crates/ahom_check/src/std" "$to/lib/ahom/std"
cp -R "$here/compiler/rt" "$to/lib/ahom/rt"
"$with" build "$here/compiler" -o "$to/bin/ahom.new"
mv "$to/bin/ahom.new" "$to/bin/ahom"
# Its messages name its files, which should not depend on the folder.
cd "$to/lib/ahom"
../../bin/ahom dev runtime rt/main.ah rt.o
# Other systems use the library for windows in Rust.
if [ "$(uname -sm)" = "Darwin arm64" ]; then
    cp -R "$here/compiler/ui" ui
    ../../bin/ahom dev library ui/macos/main.ah ui.o
fi
