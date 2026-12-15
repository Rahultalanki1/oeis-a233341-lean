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
