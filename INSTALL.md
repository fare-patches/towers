# Recovering a Towers proof-checking environment

If you have a checkout, run [`./check-pinned.sh`](check-pinned.sh) from
its root. On x86-64 Linux the script can install its own copy of Agda.
The [README](README.md#checking-the-proofs) lists the prerequisites and
explains how to use an existing compiler on other platforms.

## Starting without a checkout

In a fresh Debian 13 x86-64 session, Git rejected the certificate chain
during cloning. curl could verify HTTPS and fetch the source archive.
The following Bash commands reproduce that route in a new directory.
For a reproducible check, replace `skew-implementation` with the full
commit SHA reported by GitHub for the revision you want to test.

```bash
(
  set -eu
  rev=skew-implementation
  dir=$(mktemp -d)
  echo "Checking Towers in $dir"
  curl -fsSL --retry 3 "https://codeload.github.com/fare-patches/towers/tar.gz/$rev" -o "$dir/towers.tar.gz"
  cd "$dir"
  tar -xzf towers.tar.gz --strip-components=1
  ./check-pinned.sh
)
```

The printed directory contains a source snapshot without Git history.
Keep it for repeat checks in this session. An archive includes only
committed changes, so apply any local edits there before checking them.

## What the script does

1. Fetches the [Agda 2.8.0 Linux binary](https://github.com/agda/agda/releases/tag/v2.8.0)
   and the [pinned Cubical sources](https://github.com/fare-patches/cubical/tree/6f87369c507c4ba63af87c35040a4b6b1664440f).
   It verifies both archives against the SHA-256 digests in the script
   before extracting them under `env/`. No GHC or Cabal build is needed.
2. Checks the compiler version. Writes the absolute path of
   `cubical.agda-lib` to a temporary file and passes that file to Agda
   with `--library-file`. Your usual library registrations stay unchanged.
3. Runs `make check`, which regenerates `Towers/Everything.agda` and checks
   it with `-W error`. Allow several minutes for the first run. Check the
   exit status even if the last module printed looks successful.

A repeat run reuses the compiler, Cubical sources and compiled interfaces.
If downloads are unavailable and the cache is empty, an existing compiler
alone will still need a local copy of the pinned Cubical library. See
[checking with an existing registry](README.md#with-an-existing-agda-library-registry).
