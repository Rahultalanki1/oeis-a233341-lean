import OMAReductions.R_oeis_a233341_R1_H1_R1

/-!
# Further reduction of A233341 coprime simultaneous coverage

The binary coprime-coverage step `OMA.R_oeis_a233341_R1_H1_R1.H2` is reduced
to the case where the second factor is a single odd prime power:

* `PrimePowerCombine`: if an odd `d` coprime to an odd prime `q` and `q^k` each
  divide infinitely many least terms, then `d * q^k` does too.

Factoring the second factor of `H2` into prime powers and using strong induction
recovers `H2`.
-/

namespace OMA.R_oeis_a233341_R1_H1_R1_H2pp

open OMA.S_oeis_a233341
open OMA.R_oeis_a233341_R1_H1_R1

/-- Coprime divisibility propagates when one factor is a single odd prime power. -/
def PrimePowerCombine : Prop :=
  ∀ q k d : ℕ, q.Prime → Odd q → 1 ≤ k → 1 ≤ d → Odd d → Nat.Coprime d q →
    {n : ℕ | 1 ≤ n ∧ ∃ m, IsLeast {m | ZeroAfter n m} m ∧ q ^ k ∣ m}.Infinite →
    {n : ℕ | 1 ≤ n ∧ ∃ m, IsLeast {m | ZeroAfter n m} m ∧ d ∣ m}.Infinite →
    {n : ℕ | 1 ≤ n ∧ ∃ m, IsLeast {m | ZeroAfter n m} m ∧ d * q ^ k ∣ m}.Infinite

private lemma infinite_of_dvd {a b : ℕ} (hab : a ∣ b)
    (h : {n : ℕ | 1 ≤ n ∧ ∃ m, IsLeast {m | ZeroAfter n m} m ∧ b ∣ m}.Infinite) :
    {n : ℕ | 1 ≤ n ∧ ∃ m, IsLeast {m | ZeroAfter n m} m ∧ a ∣ m}.Infinite := by
  refine h.mono ?_
  rintro n ⟨hn, m, hm, hbm⟩
  exact ⟨hn, m, hm, hab.trans hbm⟩

theorem main (hcomb : PrimePowerCombine) : H2 := by
  intro d e
  induction e using Nat.strong_induction_on generalizing d with
  | h e ih =>
    intro hd he hdo heo hcop hdinf heinf
    by_cases he1 : e = 1
    · subst he1
      simpa using hdinf
    · obtain ⟨q, hq, hqe⟩ := Nat.exists_prime_and_dvd (by omega : e ≠ 1)
      have hqo : Odd q := Odd.of_dvd_nat heo hqe
      have he0 : e ≠ 0 := by omega
      let k := e.factorization q
      have hkpos : 1 ≤ k := (hq.dvd_iff_one_le_factorization he0).mp hqe
      let e' := ordCompl[q] e
      have hprod : q ^ k * e' = e := by
        simpa [k, e'] using Nat.ordProj_mul_ordCompl_eq_self e q
      have hk_dvd : q ^ k ∣ e := ⟨e', hprod.symm⟩
      have he'_dvd : e' ∣ e := ⟨q ^ k, by rw [mul_comm, hprod]⟩
      have he'pos : 1 ≤ e' := Nat.ordCompl_pos q he0
      have he'odd : Odd e' := Odd.of_dvd_nat heo he'_dvd
      have hqkinf :
          {n : ℕ | 1 ≤ n ∧ ∃ m, IsLeast {m | ZeroAfter n m} m ∧ q ^ k ∣ m}.Infinite :=
        infinite_of_dvd hk_dvd heinf
      have he'inf :
          {n : ℕ | 1 ≤ n ∧ ∃ m, IsLeast {m | ZeroAfter n m} m ∧ e' ∣ m}.Infinite :=
        infinite_of_dvd he'_dvd heinf
      have hdqk : Nat.Coprime d (q ^ k) := hcop.of_dvd_right hk_dvd
      have hd_qk_inf :
          {n : ℕ | 1 ≤ n ∧ ∃ m, IsLeast {m | ZeroAfter n m} m ∧ d * q ^ k ∣ m}.Infinite :=
        hcomb q k d hq hqo hkpos hd hdo (hcop.of_dvd_right hqe) hqkinf hdinf
      by_cases he'1 : e' = 1
      · have hqk_eq : q ^ k = e := by simpa [he'1] using hprod
        rw [← hqk_eq]
        exact hd_qk_inf
      · have he'lt : e' < e := by
          have hqk_gt1 : 1 < q ^ k := one_lt_pow₀ hq.one_lt (by omega : k ≠ 0)
          calc
            e' = 1 * e' := (one_mul e').symm
            _ < q ^ k * e' := Nat.mul_lt_mul_of_pos_right hqk_gt1 (by omega)
            _ = e := hprod
        have hd_e' : Nat.Coprime d e' := hcop.of_dvd_right he'_dvd
        have hqk_e' : Nat.Coprime (q ^ k) e' := by
          exact (Nat.coprime_pow_left_iff (by omega : 0 < k) q e').mpr
            (by simpa [e'] using Nat.coprime_ordCompl hq he0)
        have hcop_prod : Nat.Coprime (d * q ^ k) e' :=
          Nat.Coprime.mul_left hd_e' hqk_e'
        have hprod_odd : Odd (d * q ^ k) := Odd.mul hdo (Odd.pow hqo)
        have hfinal := ih e' he'lt (d * q ^ k)
          (Nat.mul_pos (by omega : 0 < d) (pow_pos hq.pos k)) he'pos hprod_odd he'odd
          hcop_prod hd_qk_inf he'inf
        simpa [mul_assoc, hprod] using hfinal

theorem of_H2 (h : H2) : PrimePowerCombine := by
  intro q k d hq hqo hk hd hdo hdq hqkinf hdinf
  have hqkpos : 1 ≤ q ^ k := by
    have := pow_pos hq.pos k
    omega
  have hcop : Nat.Coprime d (q ^ k) := by
    exact ((Nat.coprime_pow_left_iff (by omega : 0 < k) q d).mpr hdq.symm).symm
  exact h d (q ^ k) hd hqkpos hdo (Odd.pow hqo) hcop hdinf hqkinf

end OMA.R_oeis_a233341_R1_H1_R1_H2pp
