# The Hollenbeck–Verbitsky (2010) conjecture is false — Lean 4 proof

Paper: Dave Goel, *The Hollenbeck–Verbitsky (2010) conjecture is false*
([doi:10.5281/zenodo.23728902](https://doi.org/10.5281/zenodo.23728902)).

This folder contains the Lean `4.35.0` (`module`-mode) formalization (`HVFalse`), the self-contained Mathlib-only Palomar challenge (`RegistryChallenge.lean`), the solution wrapper (`RegistrySolution.lean`), the comparator configuration (`comparator.json`), and the Palomar metadata (`formalization.yaml`).

All proofs depend strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom Lean axioms, zero `native_decide`, and no proof holes in `HVFalse/` or `RegistrySolution.lean`. All five cited literature results and Proposition 8's Arb-certified quadrature enclosure are explicit named `Prop` hypotheses.

## Directions to Reproduce

Install Git, Lean (`https://lean-lang.org/install/`), Python 3, and ripgrep, then run:

```bash
cd lean
lake exe cache get
bash scripts/check.sh
```

To see the guide to the compared headline theorems, Mathlib dependencies, and exact claim-by-claim audit table, read [WHAT_TO_READ.md](WHAT_TO_READ.md) and [AUDIT.md](AUDIT.md).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see ../LICENSE.
