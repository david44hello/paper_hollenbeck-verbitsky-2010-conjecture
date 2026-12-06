#!/usr/bin/env bash
# ci_check.sh - source policy check, lake build (HVFalse + RegistrySolution), and audit.py.
# Author: Dave Goel. Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
set -euo pipefail

cd "$(dirname "$0")/.."

# forbid WHAT RG_ARGS...: fail if rg finds a match; an rg error fails too (never a silent pass).
forbid() {
    local what=$1 status=0
    shift
    rg "$@" || status=$?
    case $status in
        0) echo "ERROR: $what (lines above)." >&2; exit 1 ;;
        1) ;;
        *) echo "ERROR: rg failed (exit $status) while checking: $what." >&2; exit 2 ;;
    esac
}

forbid "sorry or admit in HVFalse or RegistrySolution" -n -w \
    --glob '*.lean' --glob '!.lake/**' --glob '!RegistryChallenge.lean' 'sorry|admit' .
forbid "custom axiom anywhere in lean/" -n \
    --glob '*.lean' --glob '!.lake/**' \
    '^\s*((private|protected|noncomputable)\s+)*axiom\s' .
forbid "native_decide anywhere in lean/" -n -w \
    --glob '*.lean' --glob '!.lake/**' 'native_decide' .

lake build HVFalse RegistrySolution
python3 scripts/audit.py
forbid "an OPEN, VIOLATION or PROVED-FROM-TEMP row in AUDIT.md" -n '[|] (OPEN|VIOLATION|PROVED-FROM-TEMP)( [^|]*)? [|]' AUDIT.md
