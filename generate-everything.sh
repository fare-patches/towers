#!/usr/bin/env bash
set -euo pipefail

printf 'module Towers.Everything where\n\n'
find Towers -type f -name '*.agda' ! -path 'Towers/Everything.agda' |
  LC_ALL=C sort |
  sed -e 's|/|.|g' -e 's/\.agda$//' -e 's/^/import /'
