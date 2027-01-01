#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Prepare the pinned Trjitt subset used by the standalone compiler.
set -euo pipefail
cd "$(dirname "$0")/.."
upstream=d4705351543bee11a0c889a69591e6e75f63a284
manifest=host/trjitt-inputs.sha256
if sha256sum -c --quiet "$manifest" >/dev/null 2>&1; then exit 0; fi
work=$(mktemp -d .sinter-inputs.XXXXXXXX)
trap 'rm -rf -- "$work"' EXIT
while read -r sum file; do
    mkdir -p "$work/$(dirname "$file")"
    if [[ -e $file || -L $file ]]; then
        if ! printf '%s  %s\n' "$sum" "$file" | sha256sum -c --quiet; then
            echo "Refusing to replace a different file at $file" >&2
            exit 1
        fi
        cp "$file" "$work/$file"
    elif [[ -n ${SINTER_TRJITT_SRC:-} ]]; then
        cp "$SINTER_TRJITT_SRC/$file" "$work/$file"
    else
        curl -fsSL "https://raw.githubusercontent.com/emberian/trjitt/$upstream/$file" -o "$work/$file"
    fi
done < "$manifest"
(cd "$work" && sha256sum -c --quiet -) < "$manifest"
while read -r _ file; do
    if [[ ! -e $file ]]; then
        mkdir -p "$(dirname "$file")"
        ln "$work/$file" "$file"
    fi
done < "$manifest"
sha256sum -c --quiet "$manifest"
