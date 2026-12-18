import OMAReductions.R_oeis_a233341_R1_H1_R1_H1_R1

/-!
# Reduction oeis-a233341.R1.H1.R1.H1.R1.H1.R1 of A233341

The base-prime step `OMA.R_oeis_a233341_R1_H1_R1_H1_R1.H1` (every odd prime
divides infinitely many least terms) is split by the smallest odd prime:

* `H1`: the prime 3 divides infinitely many least terms;
* `H2`: every prime `p ≥ 5` divides infinitely many least terms.

Every odd prime is either 3 or at least 5, so the two cases recombine directly.
-/

namespace OMA.R_oeis_a233341_R1_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a233341
open OMA.R_oeis_a233341_R1_H1_R1_H1_R1

/-- The smallest odd prime divides infinitely many least witnesses. -/
def H1 : Prop :=
  {n : ℕ | 1 ≤ n ∧ ∃ m, IsLeast {m | ZeroAfter n m} m ∧ 3 ∣ m}.Infinite

/-- Every prime from 5 onward divides infinitely many least witnesses. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    {n : ℕ | 1 ≤ n ∧ ∃ m, IsLeast {m | ZeroAfter n m} m ∧ p ∣ m}.Infinite

theorem main : H1 → H2 → OMA.R_oeis_a233341_R1_H1_R1_H1_R1.H1 := by
  intro h3 h5 p hp hpo
  obtain ⟨c, hc⟩ := hpo
  rcases eq_or_ne p 3 with rfl | hne
  · exact h3
  · have h2 := hp.two_le
    exact h5 p hp (by omega)

end OMA.R_oeis_a233341_R1_H1_R1_H1_R1_H1_R1
