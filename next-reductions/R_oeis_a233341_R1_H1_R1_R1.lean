import OMAReductions.R_oeis_a233341_R1_H1_R1

/-!
# Further reduction of A233341 odd prime powers

The odd-prime-power step `OMA.R_oeis_a233341_R1_H1_R1.H1` is split into:

* `BasePrime`: every odd prime divides infinitely many least terms;
* `LiftPower`: if `p^k` divides infinitely many least terms, then `p^(k+1)` does too.

Induction on the exponent proves the prime-power step from these two pieces.
-/

namespace OMA.R_oeis_a233341_R1_H1_R1_R1

open OMA.S_oeis_a233341
open OMA.R_oeis_a233341_R1_H1_R1

/-- Every odd prime divides infinitely many least witnesses. -/
def BasePrime : Prop :=
  ∀ p : ℕ, p.Prime → Odd p →
    {n : ℕ | 1 ≤ n ∧ ∃ m, IsLeast {m | ZeroAfter n m} m ∧ p ∣ m}.Infinite

/-- One-step exponent lifting for odd prime powers. -/
def LiftPower : Prop :=
  ∀ p k : ℕ, p.Prime → Odd p → 1 ≤ k →
    {n : ℕ | 1 ≤ n ∧ ∃ m, IsLeast {m | ZeroAfter n m} m ∧ p ^ k ∣ m}.Infinite →
    {n : ℕ | 1 ≤ n ∧ ∃ m, IsLeast {m | ZeroAfter n m} m ∧ p ^ (k + 1) ∣ m}.Infinite

theorem main : BasePrime → LiftPower → H1 := by
  intro hbase hlift p k hp hpo hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simpa using hbase p hp hpo
    | succ k =>
      exact hlift p (k + 1) hp hpo (by omega) (ih (by omega))

theorem of_H1 (h : H1) : BasePrime ∧ LiftPower := by
  constructor
  · intro p hp hpo
    simpa using h p 1 hp hpo (by omega)
  · intro p k hp hpo _ _
    exact h p (k + 1) hp hpo (by omega)

end OMA.R_oeis_a233341_R1_H1_R1_R1
