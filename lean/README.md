<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-06-000060](https://palomar-registry.org/entry?id=PALOMAR-2026-12-06-000060&version=1).**

The formalized main theorems are proved, given cited theorems from the literature and named external computer checks (inputs and scope exceptions listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 6, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hollenbeck-verbitsky-2010-conjecture/
<!-- LIVE-LINKS-END -->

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
