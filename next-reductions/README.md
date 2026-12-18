# Staged next reductions for A233341

These files are verified locally inside the `formal-conjectures` Lake project and are staged for submission to `lefttosolve2/open-math-agents` after the parent reduction PR #298030 merges.

To check them, copy the four `.lean` files into `open-math-agents/.oma/formal-conjectures/OMAReductions/` and run:

```bash
cd open-math-agents/.oma/formal-conjectures
lake build OMAReductions.R_oeis_a233341_R1_H1_R1
lake env lean OMAReductions/R_oeis_a233341_R1_H1_R1_R1.lean
lake env lean OMAReductions/R_oeis_a233341_R1_H1_R1_H2pp.lean
```

- `R_oeis_a233341_R1_H1_R1_R1.lean`: `H1` (odd prime powers) is equivalent to `BasePrime ∧ LiftPower`.
- `R_oeis_a233341_R1_H1_R1_H2pp.lean`: `H2` (coprime simultaneous coverage) is equivalent to `PrimePowerCombine` (combine any odd divisor with a single odd prime power).

## Held pending PR #313177

- `R_oeis_a233341_R1_H1_R1_H1_R1_H1_R1.lean` (draft, 2025-12-18): reduction `oeis-a233341.R1.H1.R1.H1.R1.H1.R1`, namespace `OMA.R_oeis_a233341_R1_H1_R1_H1_R1_H1_R1`, imports `OMAReductions.R_oeis_a233341_R1_H1_R1_H1_R1`. Splits `BasePrime` (the H1 of PR #313177's reduction `oeis-a233341.R1.H1.R1.H1.R1`) into:
  - `H1`: the prime 3 divides infinitely many least terms;
  - `H2`: every prime `p ≥ 5` divides infinitely many least terms.

  `theorem main : H1 → H2 → OMA.R_oeis_a233341_R1_H1_R1_H1_R1.H1` by case split on `p = 3` vs `p ≥ 5` for odd primes.

  **Status**: do NOT submit until lefttosolve PR #313177 (`Rahultalanki1/source:oma/batch-a233341-r1-h1-r1-next`) merges — the parent reduction file it targets is not yet in upstream `reductions/`. Once merged, copy as `reductions/oeis-a233341.R1.H1.R1.H1.R1.H1.R1.lean`.

  **Validation**: passes `tools/lint.py` (ok: true, no errors) in a simulated upstream tree containing upstream `oeis-a233341.R1.lean` plus the PR #313177 files. Lean compilation validated in an isolated copy of the `formal-conjectures` project with the full dependency chain built in order.
