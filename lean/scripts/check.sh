#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
sha256sum -c FROZEN_STATEMENTS_SHA256SUMS
python3 -B scripts/audit.py --scan
lake build StronglyPolyVI RegistrySolution RegistryChallenge
python3 -B scripts/audit.py
echo 'PASS Build, source scan and mapped declaration audit.'
