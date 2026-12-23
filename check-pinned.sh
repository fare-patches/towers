#!/usr/bin/env bash
# Check this checkout without changing the user's Agda library registry.
set -euo pipefail
cd "$(dirname "$0")"

version=2.8.0
revision=0e213c019387833394c4f13da09932ae84188e91
compiler=env/agda-$version-linux-x86_64
cubical=env/cubical-$revision
mkdir -p env
tmp=$(mktemp -d env/bootstrap.XXXXXXXX)
trap 'rm -rf "$tmp"' EXIT

download() {
  local url=$1 digest=$2
  curl --fail --location --silent --show-error --retry 3 "$url" -o "$tmp/archive"
  printf '%s  %s\n' "$digest" "$tmp/archive" | sha256sum --check -
}

if [[ -z ${AGDA:-} ]]; then
  if [[ $(uname -sm) != 'Linux x86_64' ]]; then
    echo "Set AGDA to an installed Agda $version executable on this platform." >&2
    exit 1
  fi
  if [[ ! -x $compiler ]]; then
    download "https://github.com/agda/agda/releases/download/v$version/Agda-v$version-linux.tar.xz" \
      824081b8dcbe431289a50ac6bd83e451f390c51c3884ac7a8c4a5c0df2632faf
    tar -xJf "$tmp/archive" -C "$tmp" agda
    mv "$tmp/agda" "$compiler"
  fi
  AGDA=$compiler
fi
actual=$("$AGDA" --numeric-version)
if [[ $actual != "$version" ]]; then
  echo "Expected Agda $version, found $actual." >&2
  exit 1
fi

if [[ ! -d $cubical ]]; then
  download "https://codeload.github.com/fare-patches/cubical/tar.gz/$revision" \
    b4f43ddbed9705b5c0e828d5374a84883ef5fe602f8265c05db39cc1ae124e71
  mkdir "$tmp/cubical"
  tar -xzf "$tmp/archive" --strip-components=1 -C "$tmp/cubical"
  test -f "$tmp/cubical/cubical.agda-lib"
  mv "$tmp/cubical" "$cubical"
fi

printf '%s\n' "$PWD/$cubical/cubical.agda-lib" > "$tmp/libraries"
make check AGDA="\"$AGDA\" --library-file=$tmp/libraries"
