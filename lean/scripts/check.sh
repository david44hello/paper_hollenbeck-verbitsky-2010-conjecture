#!/usr/bin/env bash
# scripts/check.sh - local verification script (builds HVFalse + RegistrySolution and runs policy + axiom audit).
# Author: Dave Goel. Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
set -euo pipefail
cd "$(dirname "$0")/.."
bash scripts/ci_check.sh
