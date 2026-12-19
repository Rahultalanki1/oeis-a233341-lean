import Mathlib

/-!
# OEIS A233341: Verified Partial Results in Lean 4

For `r(k) = k - gpf(k)` (with `gpf(1) = 1`, `gpf(0) = 0`), let `a(n)` be the least
positive integer `m` that reaches `0` after exactly `n` applications of `r`.

The open OEIS conjecture (A233341, Clark Kimberling) asserts that every positive
integer `d ≥ 1` divides infinitely many terms `a(n)`.

This file contains `sorry`-free, Lean 4 kernel-verified proofs of:
- `gpf_le_gpf_r`: `gpf` is non-decreasing along any non-terminating step of `r`
- `r_eq_iff`: exact preimage characterization of `r`
- `exists_zeroAfter_le_sq`, `exists_isLeast_zeroAfter`: `a(n)` exists for all `n ≥ 1` and `a(n) ≤ n^2`
- `isLeast_le_r_succ`, `isLeast_strictMono`: strict monotonicity `a(n) ≤ r(a(n + 1)) < a(n + 1)`
  (resolving Christian N. K. Anderson's May 2023 OEIS empirical observation)
- `isLeast_record`: every `a(n)` is a strict record of the stopping time
- `odd_zeroAfter_odd`, `even_of_zeroAfter_even`, `main_d_one`, `main_d_two`:
  complete proofs of the `d = 1` and `d = 2` cases (`2 ∣ a(n)` for every even `n ≥ 2`)
- `main_of_const_step_ap`: arbitrarily long coprime-step arithmetic progressions in `a(n)`
  imply the full conjecture for all `d ≥ 1`
- `unbounded_gpf`: the greatest prime factors `gpf (a n)` are unbounded
- `exists_gt_lt_r_succ`: infinitely many consecutive links are broken (`a n < r (a (n+1))`)
- `tight_triple_avoid_three`, `isLeast_of_forward_gap`, `main_d_three_of_forward_gap`,
  `isLeast_succ_iff_preimage_gap`: structural restrictions on triples avoiding `3` and a
  forward-gap sufficient condition for the `d = 3` case
- `greatestPrimeAtMost`, `zeroAfter_mul_greatestPrimeAtMost`,
  `isLeast_le_mul_greatestPrimeAtMost`: the pure prime witness `n * P` (with `P` the
  largest prime at most `n`) always has depth exactly `n`, so `a(n) ≤ n * P`
- `avoid_three_gpf_lt_greatestPrimeAtMost`: avoidance pressure — if `3 ∣ n` but
  `3 ∤ a(n)`, then `gpf (a n) < P` and `a n` lies strictly below the pure witness
- `zeroAfter_terminal_two_step`, `zeroAfter_terminal_three_step`,
  `zeroAfter_terminal_phases`: terminal phase structure — the final iterate is prime
  `q`, the antepenultimate iterate is exactly `2 * q` (so the last two steps subtract
  the same prime), and the third-to-last step subtracts `2` or `q`
- `gpf_mono_iterate`: `gpf` is non-decreasing along the whole trajectory
- `dvd_of_step_residues_congruent`, `dvd_three_of_step_residues_congruent`:
  congruence forcing — if all subtracted primes share one residue modulo `d` and
  `d ∣ n`, then `d ∣ m` (telescoping in `ZMod d`)
- `avoid_three_mixed_step_residues`, `avoid_three_both_residues_of_no_three`:
  trajectories avoiding `3` at depth divisible by `3` must mix step residues, using
  both residues `1` and `2` when no step subtracts exactly `3`
- `pure_prime_eq_greatestPrimeAtMost`: pure least records `a(n) = p * n` all of
  whose steps subtract `p` force `p = greatestPrimeAtMost n`
- `dvd_three_of_pure_extension`: pure records at depth `n` with `3 ∣ n + 1` extend
  to `a(n + 1)` divisible by `3` under the smoothness and `gpf` hypotheses
- `stepSum_le_mul_terminal_gpf`, `dvd_three_iff_defect`, `dvd_three_of_defect`:
  the terminal-gpf bound and the defect criterion `3 ∣ m ↔ 3 ∣ (n * qmax - m)` for `3 ∣ n`
- `stepSum_two_phases`, `dvd_three_iff_two_phase`, `dvd_three_of_two_phase_lengths`:
  the two-phase step sum, the sharp two-phase divisibility criterion
  (`3 ∣ m ↔ q % 3 = p % 3 ∨ 3 ∣ L0` when `3 ∣ n`), and the length-multiple criterion
- `zeroAfter_pure_gap`, `pure_gap_witness_lt`, `isLeast_lt_pure_gap`: pure-record
  exclusion — for consecutive primes `q < P` (no prime strictly between), with `r`
  the next prime after `P` and `g = P - q`, if `q ≤ n` and `n + g < r` then
  `(n + g) * q` is a `ZeroAfter n` witness strictly below `n * P`, so depth `n` has
  no pure least record
- `zeroAfter_two_phase_ladder`, `zeroAfter_two_phase_ladder_of_le`: the generalized
  two-phase prime ladder — for primes `p < P` with `p ∣ t`, if the cofactor
  interval `P * (t / p) + i` (`1 ≤ i ≤ L`) is `p`-smooth and every `1 ≤ j ≤ t` is
  `P`-smooth (automatic when `t ≤ P`), then `p * L + P * t` is a
  `ZeroAfter (L + t)` witness: `L` first-phase steps subtracting `p` followed by
  `t` terminal steps subtracting `P`
- `isLeast_lt_two_phase_ladder`: under the ladder hypotheses at depth `n = L + t`,
  every least witness satisfies `a(n) < n * P` — a pure-record obstruction by the
  two-phase ladder, strictly smaller than `n * P` by `(P - p) * L > 0`
- `dvd_of_phase_lengths`, `dvd_three_iff_phase_weighted_sum`: general multi-phase
  length-divisibility and exact weighted-residue mod-`3` criteria

The full conjecture for `d ≥ 3` remains open.
-/

namespace OeisA233341

/-- The greatest prime divisor, with `gpf 1 = 1` (and `gpf 0 = 0`). -/
def gpf (k : ℕ) : ℕ := if k = 1 then 1 else k.primeFactors.sup id

/-- The map `r(k) = k - gpf(k)`. -/
def r (k : ℕ) : ℕ := k - gpf k

/-- `m` is mapped to `0` by exactly `n` applications of `r`, and not fewer. -/
def ZeroAfter (n m : ℕ) : Prop := r^[n] m = 0 ∧ ∀ j < n, r^[j] m ≠ 0

lemma gpf_zero : gpf 0 = 0 := by
  simp [gpf]

lemma gpf_one : gpf 1 = 1 := by
  simp [gpf]

lemma r_zero : r 0 = 0 := by
  simp [r, gpf_zero]

lemma r_one : r 1 = 0 := by
  simp [r, gpf_one]

lemma gpf_eq_sup {k : ℕ} (hk : k ≠ 1) : gpf k = k.primeFactors.sup id := by
  simp [gpf, hk]

lemma gpf_prime {p : ℕ} (hp : p.Prime) : gpf p = p := by
  rw [gpf_eq_sup hp.ne_one, hp.primeFactors]
  simp

lemma r_prime {p : ℕ} (hp : p.Prime) : r p = 0 := by
  simp [r, gpf_prime hp]

lemma gpf_mem_primeFactors {k : ℕ} (hk : 2 ≤ k) : gpf k ∈ k.primeFactors := by
  have hk1 : k ≠ 1 := by omega
  have hne : k.primeFactors.Nonempty := by
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hk1
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩⟩
  rw [gpf_eq_sup hk1]
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup k.primeFactors hne id
  rw [hmax]
  exact hm

lemma gpf_prime_of_two_le {k : ℕ} (hk : 2 ≤ k) : (gpf k).Prime :=
  Nat.prime_of_mem_primeFactors (gpf_mem_primeFactors hk)

lemma gpf_dvd (k : ℕ) : gpf k ∣ k := by
  rcases k with _ | _ | k
  · simp [gpf_zero]
  · simp [gpf_one]
  · exact Nat.dvd_of_mem_primeFactors (gpf_mem_primeFactors (by omega))

lemma le_gpf_of_mem_primeFactors {k p : ℕ} (hp : p ∈ k.primeFactors) : p ≤ gpf k := by
  have hk1 : k ≠ 1 := by
    intro h
    subst h
    simp at hp
  rw [gpf_eq_sup hk1]
  exact Finset.le_sup (f := id) hp

lemma gpf_pos {k : ℕ} (hk : 1 ≤ k) : 0 < gpf k := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · simp [gpf_one]
  · exact (gpf_prime_of_two_le hlt).pos

lemma gpf_le_self (k : ℕ) : gpf k ≤ k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [gpf_zero]
  · exact Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (gpf_dvd k)

lemma r_lt {k : ℕ} (hk : 1 ≤ k) : r k < k := by
  unfold r
  have hpos := gpf_pos hk
  have hle := gpf_le_self k
  omega

lemma r_iterate_zero (k : ℕ) : r^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, r_zero]

/-- Non-decreasing `gpf` along any non-terminating step of `r`. -/
theorem gpf_le_gpf_r {k : ℕ} (hk : 2 ≤ k) (hr : r k ≠ 0) : gpf k ≤ gpf (r k) := by
  have hp : (gpf k).Prime := gpf_prime_of_two_le hk
  have hdvd : gpf k ∣ r k := by
    unfold r
    exact Nat.dvd_sub (gpf_dvd k) (dvd_refl _)
  exact le_gpf_of_mem_primeFactors (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hr⟩)

lemma gpf_mul_eq_left {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (hsm : ∀ q ∈ j.primeFactors, q ≤ p) : gpf (p * j) = p := by
  have h2 : 2 ≤ p * j := by
    have := hp.two_le
    nlinarith
  apply le_antisymm
  · have hmem := gpf_mem_primeFactors h2
    have hq_prime := Nat.prime_of_mem_primeFactors hmem
    have hq_dvd := Nat.dvd_of_mem_primeFactors hmem
    rcases hq_prime.dvd_mul.mp hq_dvd with hd1 | hd2
    · exact Nat.le_of_dvd hp.pos hd1
    · exact hsm _ (Nat.mem_primeFactors.mpr ⟨hq_prime, hd2, by omega⟩)
  · exact le_gpf_of_mem_primeFactors
      (Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right p j, by omega⟩)

/-- Exact characterization of preimages of `y ≥ 1` under `r`. -/
theorem r_eq_iff {x y : ℕ} (hy : 1 ≤ y) :
    r x = y ↔ ∃ p, p.Prime ∧ p ∣ y ∧ x = y + p ∧ ∀ q ∈ (y / p + 1).primeFactors, q ≤ p := by
  constructor
  · intro hxy
    have hx_ne0 : x ≠ 0 := by
      intro h0
      subst h0
      rw [r_zero] at hxy
      omega
    have hx_ne1 : x ≠ 1 := by
      intro h1
      subst h1
      rw [r_one] at hxy
      omega
    have hx2 : 2 ≤ x := by omega
    refine ⟨gpf x, gpf_prime_of_two_le hx2, ?_, ?_, ?_⟩
    · rw [← hxy]
      unfold r
      exact Nat.dvd_sub (gpf_dvd x) (dvd_refl _)
    · have hle := gpf_le_self x
      unfold r at hxy
      omega
    · intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hdvd_y : gpf x ∣ y := by
        rw [← hxy]
        unfold r
        exact Nat.dvd_sub (gpf_dvd x) (dvd_refl _)
      have hx_eq : x = gpf x * (y / gpf x + 1) := by
        have hle := gpf_le_self x
        unfold r at hxy
        have h1 : gpf x * (y / gpf x) = y := Nat.mul_div_cancel' hdvd_y
        rw [mul_add, mul_one, h1]
        omega
      have hq_dvd_x : q ∣ x := by
        rw [hx_eq]
        exact dvd_mul_of_dvd_right hqd _
      exact le_gpf_of_mem_primeFactors (Nat.mem_primeFactors.mpr ⟨hqp, hq_dvd_x, hx_ne0⟩)
  · rintro ⟨p, hp, hdvd, rfl, hsm⟩
    have hmul : y + p = p * (y / p + 1) := by
      have h1 : p * (y / p) = y := Nat.mul_div_cancel' hdvd
      linarith
    have hgpf : gpf (y + p) = p := by
      rw [hmul]
      exact gpf_mul_eq_left hp (Nat.succ_pos _) hsm
    unfold r
    rw [hgpf]
    omega

lemma zeroAfter_succ_iff {n m : ℕ} (hm : m ≠ 0) :
    ZeroAfter (n + 1) m ↔ ZeroAfter n (r m) := by
  constructor
  · rintro ⟨h0, hne⟩
    refine ⟨?_, ?_⟩
    · rwa [← Function.iterate_succ_apply]
    · intro j hj
      have h1 := hne (j + 1) (by omega)
      rwa [Function.iterate_succ_apply] at h1
  · rintro ⟨h0, hne⟩
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply]
      exact h0
    · intro j hj
      rcases j with _ | j
      · simpa using hm
      · rw [Function.iterate_succ_apply]
        exact hne j (by omega)

lemma zeroAfter_zero_iff {m : ℕ} : ZeroAfter 0 m ↔ m = 0 := by
  simp [ZeroAfter]

lemma zeroAfter_one_of_one : ZeroAfter 1 1 := by
  refine ⟨by simp [r_one], ?_⟩
  intro j hj
  have : j = 0 := by omega
  subst this
  simp

lemma zeroAfter_prime_mul {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (hsm : ∀ i, 1 ≤ i → i ≤ j → ∀ q ∈ i.primeFactors, q ≤ p) :
    ZeroAfter j (p * j) := by
  induction j with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · simp only [Nat.reduceAdd, mul_one]
      refine ⟨by simp [r_prime hp], ?_⟩
      intro j hj
      have : j = 0 := by omega
      subst this
      exact hp.ne_zero
    · have hne : p * (k + 2) ≠ 0 := by
        have := hp.pos
        positivity
      rw [zeroAfter_succ_iff hne]
      have hgpf : gpf (p * (k + 2)) = p :=
        gpf_mul_eq_left hp (by omega) (hsm (k + 2) (by omega) (le_refl _))
      have hr : r (p * (k + 2)) = p * (k + 1) := by
        unfold r
        rw [hgpf]
        have : p * (k + 2) = p * (k + 1) + p := by ring
        rw [this]
        exact Nat.add_sub_cancel _ _
      rw [hr]
      exact ih (by omega) (fun i hi1 hi2 => hsm i hi1 (by omega))

/-- Every `n ≥ 1` has a witnessing `m ≤ n^2` with `ZeroAfter n m` (using `p * n` for the largest prime `p ≤ n`). -/
theorem exists_zeroAfter_le_sq {n : ℕ} (hn : 1 ≤ n) : ∃ m, ZeroAfter n m ∧ m ≤ n ^ 2 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · exact ⟨1, zeroAfter_one_of_one, by norm_num⟩
  · let P := (Finset.Icc 2 n).filter Nat.Prime
    have hPne : P.Nonempty := ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl _, hn2⟩, Nat.prime_two⟩⟩
    let p := P.max' hPne
    have hp_mem : p ∈ P := Finset.max'_mem P hPne
    have hp_le : p ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).2
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp_mem).2
    refine ⟨p * n, zeroAfter_prime_mul hp_prime hn ?_, ?_⟩
    · intro i hi1 hin q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hq_le_n : q ≤ n := le_trans (Nat.le_of_dvd (by omega) hqd) hin
      have hq_mem : q ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp.two_le, hq_le_n⟩, hqp⟩
      exact Finset.le_max' P q hq_mem
    · nlinarith

theorem exists_isLeast_zeroAfter {n : ℕ} (hn : 1 ≤ n) :
    ∃ m, IsLeast {m | ZeroAfter n m} m ∧ m ≤ n ^ 2 := by
  classical
  obtain ⟨m₀, hm₀, hle⟩ := exists_zeroAfter_le_sq hn
  have hne : {m | ZeroAfter n m}.Nonempty := ⟨m₀, hm₀⟩
  let m := Nat.find hne
  have hm : ZeroAfter n m := Nat.find_spec hne
  have hleast : IsLeast {m | ZeroAfter n m} m := ⟨hm, fun k hk => Nat.find_min' hne hk⟩
  exact ⟨m, hleast, le_trans (hleast.2 hm₀) hle⟩

/-- `a(n) ≤ r(a(n + 1))`, hence `a(n) + gpf(a(n + 1)) ≤ a(n + 1)` and `a(n) < a(n + 1)`. -/
theorem isLeast_le_r_succ {n m₁ m₂ : ℕ} (hn : 1 ≤ n)
    (h₁ : IsLeast {m | ZeroAfter n m} m₁)
    (h₂ : IsLeast {m | ZeroAfter (n + 1) m} m₂) : m₁ ≤ r m₂ := by
  have hm₂_ne0 : m₂ ≠ 0 := by
    have := h₂.1.2 0 (by omega)
    simpa using this
  have hrm₂ : ZeroAfter n (r m₂) := (zeroAfter_succ_iff hm₂_ne0).mp h₂.1
  exact h₁.2 hrm₂

/-- Strict monotonicity of A233341: `a(n) < a(n + 1)` for all `n ≥ 1`. -/
theorem isLeast_strictMono {n m₁ m₂ : ℕ} (hn : 1 ≤ n)
    (h₁ : IsLeast {m | ZeroAfter n m} m₁)
    (h₂ : IsLeast {m | ZeroAfter (n + 1) m} m₂) : m₁ < m₂ := by
  have hm₂_pos : 1 ≤ m₂ := by
    have := h₂.1.2 0 (by omega)
    simp at this
    omega
  exact lt_of_le_of_lt (isLeast_le_r_succ hn h₁ h₂) (r_lt hm₂_pos)

/-- Every `a(n)` is a strict record of the stopping time: `m < a(n) → ZeroAfter k m → k < n`. -/
theorem isLeast_record {n m₀ m k : ℕ} (h₀ : IsLeast {m | ZeroAfter n m} m₀)
    (hm : m < m₀) (hk : ZeroAfter k m) : k < n := by
  by_contra hge
  push Not at hge
  have hr_le : ∀ t x, r^[t] x ≤ x := by
    intro t
    induction t with
    | zero => intro x; simp
    | succ t ih =>
      intro x
      rw [Function.iterate_succ_apply]
      exact le_trans (ih (r x)) (Nat.sub_le _ _)
  have hsub : ZeroAfter n (r^[k - n] m) := by
    have hkn : (k - n) + n = k := Nat.sub_add_cancel hge
    refine ⟨?_, ?_⟩
    · rw [← Function.iterate_add_apply, add_comm, hkn]
      exact hk.1
    · intro j hj
      rw [← Function.iterate_add_apply]
      exact hk.2 (j + (k - n)) (by omega)
  have hle : m₀ ≤ r^[k - n] m := h₀.2 hsub
  have := le_trans hle (hr_le (k - n) m)
  omega

/-- Parity theorem: every odd `m ≥ 1` has an odd stopping time `n`. -/
theorem odd_zeroAfter_odd {n m : ℕ} (hm : Odd m) (h : ZeroAfter n m) : Odd n := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    rcases n with _ | n
    · have hm0 : m = 0 := zeroAfter_zero_iff.mp h
      subst hm0
      exact absurd hm (by decide)
    · rcases eq_or_ne m 1 with rfl | hm1
      · have h0 : r 1 = 0 := r_one
        have hn0 : n = 0 := by
          by_contra hn
          have h1 := h.2 1 (by omega)
          simp [h0] at h1
        subst hn0
        exact ⟨0, rfl⟩
      · have hm0 : m ≠ 0 := by
          intro h0; subst h0; exact absurd hm (by decide)
        have hm2 : 2 ≤ m := by omega
        have hrm : ZeroAfter n (r m) := (zeroAfter_succ_iff hm0).mp h
        have hp_prime : (gpf m).Prime := gpf_prime_of_two_le hm2
        have hp_odd : Odd (gpf m) := by
          rcases hp_prime.eq_two_or_odd with h2 | hmod
          · exfalso
            have h2dvd : 2 ∣ m := h2 ▸ gpf_dvd m
            obtain ⟨k, hk⟩ := hm
            omega
          · exact Nat.odd_iff.mpr hmod
        rcases n with _ | n'
        · exact ⟨0, rfl⟩
        · have hrm_ne0 : r m ≠ 0 := by
            have := hrm.2 0 (by omega)
            simpa using this
          have hrm_even : Even (r m) := by
            unfold r
            obtain ⟨a, ha⟩ := hm
            obtain ⟨b, hb⟩ := hp_odd
            have hle := gpf_le_self m
            refine ⟨a - b, ?_⟩
            omega
          have hrm2 : 2 ≤ r m := by
            obtain ⟨t, ht⟩ := hrm_even
            omega
          have hq_prime : (gpf (r m)).Prime := gpf_prime_of_two_le hrm2
          have hq_ge3 : 3 ≤ gpf (r m) := by
            have h3 : 3 ≤ gpf m := by
              have := hp_prime.two_le
              obtain ⟨b, hb⟩ := hp_odd
              omega
            exact le_trans h3 (gpf_le_gpf_r hm2 hrm_ne0)
          have hq_odd : Odd (gpf (r m)) := by
            rcases hq_prime.eq_two_or_odd with h2 | hmod
            · omega
            · exact Nat.odd_iff.mpr hmod
          have hr2m_odd : Odd (r (r m)) := by
            change Odd (r m - gpf (r m))
            obtain ⟨t, ht⟩ := hrm_even
            obtain ⟨b, hb⟩ := hq_odd
            have hle := gpf_le_self (r m)
            refine ⟨t - b - 1, ?_⟩
            omega
          have hr2m : ZeroAfter n' (r (r m)) := (zeroAfter_succ_iff hrm_ne0).mp hrm
          have hn'_odd : Odd n' := ih n' (by omega) hr2m_odd hr2m
          obtain ⟨k, hk⟩ := hn'_odd
          exact ⟨k + 1, by omega⟩

/-- Every number with an even stopping time is even. -/
theorem even_of_zeroAfter_even {n m : ℕ} (hn : Even n) (h : ZeroAfter n m) : 2 ∣ m := by
  by_contra hndvd
  have hodd : Odd m := Nat.odd_iff.mpr (by omega)
  have hn_odd : Odd n := odd_zeroAfter_odd hodd h
  obtain ⟨a, ha⟩ := hn
  obtain ⟨b, hb⟩ := hn_odd
  omega

/-- An even number with an odd stopping time must be a power of two: its greatest prime
divisor cannot be odd, because subtracting an odd prime from an even number leaves an odd
number, whose stopping time is odd. -/
theorem gpf_eq_two_of_even_zeroAfter_odd {n m : ℕ} (hm : Even m) (hn : Odd n)
    (h : ZeroAfter n m) : gpf m = 2 := by
  have hm0 : m ≠ 0 := by
    intro h0
    subst h0
    have hn1 : 1 ≤ n := by
      obtain ⟨k, hk⟩ := hn
      omega
    have hv := h.2 0 (by omega)
    simp at hv
  have hm2 : 2 ≤ m := by
    obtain ⟨k, hk⟩ := hm
    omega
  have hpm : (gpf m).Prime := gpf_prime_of_two_le hm2
  by_contra hne
  have hp_odd : Odd (gpf m) := by
    rcases hpm.eq_two_or_odd with h2 | hmod
    · exact absurd h2 hne
    · exact Nat.odd_iff.mpr hmod
  have hrm_odd : Odd (r m) := by
    unfold r
    obtain ⟨a, ha⟩ := hm
    obtain ⟨b, hb⟩ := hp_odd
    have hle := gpf_le_self m
    refine ⟨a - b - 1, ?_⟩
    omega
  have hrm_ne0 : r m ≠ 0 := by
    intro h0
    have hle := gpf_le_self m
    unfold r at h0
    have hmeq : m = gpf m := by omega
    have hmprime : m.Prime := hmeq ▸ hpm
    rcases hmprime.eq_two_or_odd with h2 | hmod
    · omega
    · have hm_odd : Odd m := Nat.odd_iff.mpr hmod
      obtain ⟨a, ha⟩ := hm
      obtain ⟨b, hb⟩ := hm_odd
      omega
  rcases n with _ | n'
  · exact absurd hn (by decide)
  · have htail : ZeroAfter n' (r m) := (zeroAfter_succ_iff hm0).mp h
    have hn'_even : Even n' := by
      obtain ⟨k, hk⟩ := hn
      exact ⟨k, by omega⟩
    have hn'_odd : Odd n' := odd_zeroAfter_odd hrm_odd htail
    obtain ⟨a, ha⟩ := hn'_even
    obtain ⟨b, hb⟩ := hn'_odd
    omega

/-- If `m` is even and has an odd stopping time, then `m = 2^k` for some `k`. -/
theorem exists_pow_two_of_even_zeroAfter_odd {n m : ℕ} (hm : Even m) (hn : Odd n)
    (h : ZeroAfter n m) : ∃ k, m = 2 ^ k := by
  have hg : gpf m = 2 := gpf_eq_two_of_even_zeroAfter_odd hm hn h
  have hm0 : m ≠ 0 := by
    intro h0
    subst h0
    have hn1 : 1 ≤ n := by
      obtain ⟨k, hk⟩ := hn
      omega
    have hv := h.2 0 (by omega)
    simp at hv
  refine ⟨m.primeFactorsList.length, ?_⟩
  have huniq : ∀ {p : ℕ}, p.Prime → p ∣ m → p = 2 := by
    intro p hp hdvd
    have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, hm0⟩
    have hle := le_gpf_of_mem_primeFactors hmem
    rw [hg] at hle
    have h2 := hp.two_le
    omega
  simpa using Nat.eq_prime_pow_of_unique_prime_dvd hm0 huniq

/-- Consequence for least witnesses: for odd `n`, the least witness `a(n)` is either odd or
a power of two. -/
theorem odd_or_pow_two_of_isLeast_zeroAfter_odd {n m : ℕ} (hn : Odd n)
    (hm : IsLeast {m | ZeroAfter n m} m) : Odd m ∨ ∃ k, m = 2 ^ k := by
  by_cases hodd : Odd m
  · exact Or.inl hodd
  · exact Or.inr (exists_pow_two_of_even_zeroAfter_odd (Nat.not_odd_iff_even.mp hodd) hn hm.1)

/-- Equivalently, an even non-power-of-two always has an even stopping time. -/
theorem even_of_even_not_pow_two {n m : ℕ} (hm : Even m) (hpow : ¬ ∃ k, m = 2 ^ k)
    (h : ZeroAfter n m) : Even n := by
  by_contra hn
  have hoddn : Odd n := Nat.not_even_iff_odd.mp hn
  exact hpow (exists_pow_two_of_even_zeroAfter_odd hm hoddn h)

/-- The `d = 1` case of the OEIS A233341 conjecture. -/
theorem main_d_one :
    {n : ℕ | 1 ≤ n ∧ ∃ m, IsLeast {m | ZeroAfter n m} m ∧ 1 ∣ m}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨m, hm, _⟩ := exists_isLeast_zeroAfter (n := N + 1) (by omega)
  exact ⟨N + 1, ⟨by omega, m, hm, one_dvd m⟩, by omega⟩

/-- The `d = 2` case of the OEIS A233341 conjecture: every even `n ≥ 2` has `2 ∣ a(n)`. -/
theorem main_d_two :
    {n : ℕ | 1 ≤ n ∧ ∃ m, IsLeast {m | ZeroAfter n m} m ∧ 2 ∣ m}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  let n := 2 * (N + 1)
  obtain ⟨m, hm, _⟩ := exists_isLeast_zeroAfter (n := n) (by omega)
  have h2 : 2 ∣ m := even_of_zeroAfter_even ⟨N + 1, by omega⟩ hm.1
  exact ⟨n, ⟨by omega, m, hm, h2⟩, by omega⟩

/-- Sufficient condition: arbitrarily long coprime-step arithmetic progressions in `a(n)` imply the full conjecture. -/
theorem main_of_const_step_ap
    (hAP : ∀ d N : ℕ, 1 ≤ d →
      ∃ n a₀ p : ℕ, N < n ∧ Nat.Coprime p d ∧
        ∀ j < d, IsLeast {m | ZeroAfter (n + j) m} (a₀ + j * p)) :
    ∀ d : ℕ, 1 ≤ d →
      {n : ℕ | 1 ≤ n ∧ ∃ m, IsLeast {m | ZeroAfter n m} m ∧ d ∣ m}.Infinite := by
  intro d hd
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨n, a₀, p, hN, hcop, hap⟩ := hAP d N hd
  have : NeZero d := ⟨by omega⟩
  have hunit : IsUnit (p : ZMod d) := (ZMod.isUnit_iff_coprime p d).mpr hcop
  let u := hunit.unit
  let x : ZMod d := -(a₀ : ZMod d) * (↑(u⁻¹) : ZMod d)
  let j : ℕ := x.val
  have hj : j < d := x.val_lt
  have hj_cast : (j : ZMod d) = x := ZMod.natCast_zmod_val x
  have hzero : ((a₀ + j * p : ℕ) : ZMod d) = 0 := by
    push_cast
    rw [hj_cast]
    simp only [x]
    have hmul : (↑(u⁻¹) : ZMod d) * (p : ZMod d) = 1 := by
      have hu : (u : ZMod d) = (p : ZMod d) := hunit.unit_spec
      rw [← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [mul_assoc, hmul, mul_one, add_neg_cancel]
  have hdvd : d ∣ (a₀ + j * p) := (ZMod.natCast_eq_zero_iff (a₀ + j * p) d).mp hzero
  exact ⟨n + j, ⟨by omega, a₀ + j * p, hap j hj, hdvd⟩, by omega⟩


/-- `r x` is never equal to `1`: if `x - gpf x = 1` then `gpf x` divides `1`,
forcing `x ∈ {0, 1}` and hence `r x = 0`. -/
lemma r_ne_one (x : ℕ) : r x ≠ 1 := by
  intro h
  have hdvd : gpf x ∣ r x := Nat.dvd_sub (gpf_dvd x) (dvd_refl _)
  rw [h] at hdvd
  have hg1 : gpf x = 1 := Nat.eq_one_of_dvd_one hdvd
  have hx1 : x = 1 := by
    rcases Nat.eq_zero_or_pos x with h0 | hpos
    · subst h0
      simp [gpf_zero] at hg1
    · by_contra hne
      have h2 : 2 ≤ x := by omega
      have h2' := (gpf_prime_of_two_le h2).two_le
      omega
  subst hx1
  rw [r_one] at h
  omega

/-- Transition divisibility at a `gpf` change. If the trajectory moves from greatest
prime factor `p` to a different greatest prime factor `q`, then the previous prime `p`
divides the new cofactor `(r x) / q`: `p` divides both `x` and `gpf x = p`, hence it
divides `r x = x - p`; since distinct primes are coprime, `p` survives the division
of `r x` by its own greatest prime factor `q`. -/
theorem prev_gpf_dvd_cofactor {x p q : ℕ}
    (hp : gpf x = p) (hq : gpf (r x) = q) (hpq : p ≠ q) :
    p ∣ (r x) / q := by
  by_cases hr : r x = 0
  · rw [hr, Nat.zero_div]
    exact dvd_zero p
  · have hq_dvd : q ∣ r x := hq ▸ gpf_dvd (r x)
    have hp_dvd_rx : p ∣ r x := Nat.dvd_sub (hp ▸ gpf_dvd x) (hp ▸ dvd_refl p)
    have hr2 : 2 ≤ r x := by
      rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hr) with h1 | hlt
      · exact absurd h1.symm (r_ne_one x)
      · exact hlt
    have hx2 : 2 ≤ x := le_trans hr2 (Nat.sub_le x (gpf x))
    have hp_prime : p.Prime := hp.symm ▸ gpf_prime_of_two_le hx2
    have hq_prime : q.Prime := hq.symm ▸ gpf_prime_of_two_le hr2
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_prime hq_prime).mpr hpq
    obtain ⟨k, hk⟩ : ∃ k, r x = q * k := ⟨r x / q, (Nat.mul_div_cancel' hq_dvd).symm⟩
    have hp_dvd_k : p ∣ k := by
      have h' : p ∣ q * k := hk ▸ hp_dvd_rx
      have h'' : p ∣ k * q := by simpa [Nat.mul_comm] using h'
      exact (Nat.Coprime.dvd_mul_right hcop).mp h''
    rw [hk, Nat.mul_div_right k hq_prime.pos]
    exact hp_dvd_k

/-- The sum of the greatest prime factors subtracted along the first `n` iterates of `r`
starting from `m`. -/
def stepSum (n m : ℕ) : ℕ := (Finset.range n).sum (fun j => gpf (r^[j] m))

/-- The iterates of `r` are non-increasing: `r^[n] m ≤ m`. -/
lemma iterate_le (n m : ℕ) : r^[n] m ≤ m := by
  induction n with
  | zero => simp
  | succ k ihk =>
    rw [Function.iterate_succ_apply']
    exact le_trans (Nat.sub_le _ _) ihk

/-- Telescoping identity: since each iterate subtracts its own greatest prime factor,
`m - r^[n] m = ∑_{j < n} gpf (r^[j] m)`. -/
theorem sub_iterate_eq_stepSum (n m : ℕ) :
    m - r^[n] m = stepSum n m := by
  induction n with
  | zero => simp [stepSum]
  | succ n ih =>
    have hiter : r^[n + 1] m = r^[n] m - gpf (r^[n] m) := by
      rw [Function.iterate_succ_apply']
      rfl
    have hle_iter : r^[n] m ≤ m := iterate_le n m
    have hle_gpf : gpf (r^[n] m) ≤ r^[n] m := gpf_le_self _
    have hsum : stepSum (n + 1) m = stepSum n m + gpf (r^[n] m) := by
      rw [stepSum, Finset.sum_range_succ]
      rfl
    rw [hiter, hsum, ← ih]
    omega

/-- Telescoping endpoint form of the trajectory: when `r^[n] m = 0`, the initial value
`m` is exactly the sum of the greatest prime factors subtracted at each step,
`m = ∑_{j < n} gpf (r^[j] m)`. This decomposes every `ZeroAfter n m` trajectory into its
`n` prime steps. -/
theorem zeroAfter_eq_stepSum {n m : ℕ} (h : ZeroAfter n m) :
    m = stepSum n m := by
  have key := sub_iterate_eq_stepSum n m
  rw [h.1] at key
  omega

/-- Modular corollary of the telescoping identity: `m` cast into `ZMod d` equals the
sum of the subtracted greatest prime factors, for any modulus `d`. -/
theorem zeroAfter_eq_stepSum_mod {n m d : ℕ} (h : ZeroAfter n m) :
    (m : ZMod d) = stepSum n m := by
  exact congrArg (fun t : ℕ => (t : ZMod d)) (zeroAfter_eq_stepSum h)

/-- Concatenation of trajectories: if `m` reaches `x` after exactly `a` steps
(with no earlier hit of `0`) and `x` reaches `0` after exactly `b` steps,
then `m` reaches `0` after exactly `a + b` steps. -/
lemma zeroAfter_add {a b m x : ℕ} (hiter : r^[a] m = x)
    (hne : ∀ j < a, r^[j] m ≠ 0) (hx : ZeroAfter b x) :
    ZeroAfter (a + b) m := by
  constructor
  · rw [add_comm a b, Function.iterate_add_apply, hiter]
    exact hx.1
  · intro j hj
    rcases lt_or_ge j a with hja | hja
    · exact hne j hja
    · obtain ⟨k, hk⟩ : ∃ k, j = a + k := ⟨j - a, by omega⟩
      subst hk
      have hkb : k < b := by omega
      rw [add_comm a k, Function.iterate_add_apply, hiter]
      exact hx.2 k hkb

/-- Iterated cofactor descent: starting from `p * (c + L)`, as long as every
cofactor `c + i` for `1 ≤ i ≤ L` is `p`-smooth (all prime divisors `≤ p`), each
step subtracts exactly `p`, so `r^[k] (p * (c + L)) = p * (c + L - k)`. -/
lemma iterate_prime_mul_smooth {p c : ℕ} (hp : p.Prime) (L : ℕ)
    (hsm : ∀ i, 1 ≤ i → i ≤ L → ∀ q' ∈ (c + i).primeFactors, q' ≤ p) :
    ∀ k, k ≤ L → r^[k] (p * (c + L)) = p * (c + L - k) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hkL : k ≤ L := by omega
    have hdk : 1 ≤ L - k := by omega
    have hdkL : L - k ≤ L := by omega
    rw [Function.iterate_succ_apply', ih hkL]
    have h1 : c + L - k = c + (L - k) := by omega
    have hgpf : gpf (p * (c + L - k)) = p := by
      rw [h1]
      exact gpf_mul_eq_left hp (by omega) (hsm (L - k) hdk hdkL)
    unfold r
    rw [hgpf]
    have heq2 : c + L - k = (c + L - (k + 1)) + 1 := by omega
    rw [heq2, mul_add, mul_one]
    omega

/-- Generalized smooth-cofactor witness: for primes `p < q` and any `L`, if every
cofactor `q + i` for `1 ≤ i ≤ L` is `p`-smooth (all prime divisors `≤ p`), then
`p * (q + L)` reaches `0` after exactly `p + L` steps: `L` initial steps with
greatest prime factor `p` down to `p * q`, followed by `p` terminal steps with
greatest prime factor `q`. No size comparison between `q` and `p + L` is needed. -/
theorem zeroAfter_of_smooth_cofactors {p q L : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q)
    (hsm : ∀ i, 1 ≤ i → i ≤ L → ∀ q' ∈ (q + i).primeFactors, q' ≤ p) :
    ZeroAfter (p + L) (p * (q + L)) := by
  have hiter : ∀ k, k ≤ L → r^[k] (p * (q + L)) = p * (q + L - k) :=
    iterate_prime_mul_smooth hp L hsm
  have hne : ∀ j < L, r^[j] (p * (q + L)) ≠ 0 := by
    intro j hj
    rw [hiter j (Nat.le_of_lt hj)]
    have hpos1 : 0 < p := hp.pos
    have hpos2 : 0 < q := hq.pos
    have hpos3 : 0 < q + L - j := by omega
    exact Nat.mul_ne_zero (by omega) (by omega)
  have hiterL : r^[L] (p * (q + L)) = p * q := by
    have h := hiter L (le_refl L)
    have h2 : q + L - L = q := by omega
    rw [h2] at h
    exact h
  have hsm2 : ∀ i, 1 ≤ i → i ≤ p → ∀ q' ∈ i.primeFactors, q' ≤ q := by
    intro i hi1 hi2 q' hq'
    have hd := Nat.dvd_of_mem_primeFactors hq'
    have hle : q' ≤ i := Nat.le_of_dvd hi1 hd
    omega
  have hphase2 : ZeroAfter p (p * q) := by
    rw [mul_comm p q]
    exact zeroAfter_prime_mul hq hp.pos hsm2
  have hcomp := zeroAfter_add hiterL hne hphase2
  rwa [add_comm L p] at hcomp

/-- A composite number `c` (not prime, nonzero) has `2 * q' ≤ c` for every prime
divisor `q'` of `c`: the cofactor `c / q'` is at least `2`. -/
lemma two_mul_le_of_primeFactor_of_not_prime {c q' : ℕ}
    (hmem : q' ∈ c.primeFactors) (hc : ¬ c.Prime) : 2 * q' ≤ c := by
  obtain ⟨hqp, hdvd, hc0⟩ := Nat.mem_primeFactors.mp hmem
  obtain ⟨k, hk⟩ := hdvd
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hk
    exact hc0 hk
  have hk1 : k ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hk
    subst hk
    exact hc hqp
  have hk2 : 2 ≤ k := by omega
  rw [hk]
  obtain ⟨t, rfl⟩ : ∃ t, k = 2 + t := ⟨k - 2, by omega⟩
  rw [mul_add]
  have he : 2 * q' = q' * 2 := by ring
  rw [he]
  exact Nat.le_add_right _ _

/-- Prime divisors of a composite `c ≤ 2 * p + 1` are at most `p`. -/
lemma primeFactor_le_of_not_prime_of_le {c q' p : ℕ} (hmem : q' ∈ c.primeFactors)
    (hc : ¬ c.Prime) (hle : c ≤ 2 * p + 1) : q' ≤ p := by
  have h2 := two_mul_le_of_primeFactor_of_not_prime hmem hc
  omega

/-- Prime-gap obstruction witness: for primes `p < q`, if `L > 0` with
`q + L ≤ 2 * p + 1` and there is no prime in the interval `(q, q + L]`, then
`p * (q + L)` reaches `0` after exactly `p + L` steps. Indeed each cofactor
`q + i` (`1 ≤ i ≤ L`) lies in `(q, q + L]`, hence is composite, and being at most
`2 * p + 1` all of its prime divisors are at most `p`. Note that no comparison
between `q` and `n = p + L` is required. -/
theorem zeroAfter_prime_gap {p q L : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (_hL : 0 < L) (hb : q + L ≤ 2 * p + 1)
    (hgap : ∀ t, q < t → t ≤ q + L → ¬ t.Prime) :
    ZeroAfter (p + L) (p * (q + L)) := by
  apply zeroAfter_of_smooth_cofactors hp hq hpq
  intro i hi1 hi2 q' hq'
  have hlt : q < q + i := by omega
  have hle2 : q + i ≤ q + L := by omega
  have hnp : ¬ (q + i).Prime := hgap (q + i) hlt hle2
  have hle3 : q + i ≤ 2 * p + 1 := le_trans hle2 hb
  exact primeFactor_le_of_not_prime_of_le hq' hnp hle3

/-- The strict inequality behind the obstruction: `p * (q + L) < q * (p + L)`
whenever `p < q` and `L > 0`, since `p * (q + L) = p * q + p * L` and
`q * (p + L) = p * q + q * L` with `p * L < q * L`. -/
lemma prime_gap_witness_lt {p q L : ℕ} (hpq : p < q) (hL : 0 < L) :
    p * (q + L) < q * (p + L) := by
  have hpqL : p * L < q * L := mul_lt_mul_of_pos_right hpq hL
  have e1 : p * (q + L) = p * q + p * L := by ring
  have e2 : q * (p + L) = q * p + q * L := by ring
  rw [e1, e2, mul_comm q p]
  exact Nat.add_lt_add_left hpqL _

/-- Minimality obstruction: under the prime-gap hypotheses, `q * n` with
`n = p + L` is never the least witness `a(n)`, because `p * (q + L)` is a
strictly smaller witness of `ZeroAfter n`. -/
theorem not_isLeast_prime_gap {p q L : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hL : 0 < L) (hb : q + L ≤ 2 * p + 1)
    (hgap : ∀ t, q < t → t ≤ q + L → ¬ t.Prime) :
    ¬ IsLeast {m | ZeroAfter (p + L) m} (q * (p + L)) := by
  intro hmin
  have hz : ZeroAfter (p + L) (p * (q + L)) := zeroAfter_prime_gap hp hq hpq hL hb hgap
  have hle : q * (p + L) ≤ p * (q + L) := hmin.2 hz
  exact absurd hle (not_le.mpr (prime_gap_witness_lt hpq hL))

/-- Any least witness `a(n)` for `n = p + L` is strictly smaller than `q * n`
under the prime-gap hypotheses. -/
theorem isLeast_lt_prime_gap {p q L m₀ : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hL : 0 < L) (hb : q + L ≤ 2 * p + 1)
    (hgap : ∀ t, q < t → t ≤ q + L → ¬ t.Prime)
    (hm : IsLeast {m | ZeroAfter (p + L) m} m₀) :
    m₀ < q * (p + L) :=
  lt_of_le_of_lt (hm.2 (zeroAfter_prime_gap hp hq hpq hL hb hgap))
    (prime_gap_witness_lt hpq hL)

/-- The step count times the initial greatest prime factor is bounded by the
start: `n * gpf m ≤ m` whenever `ZeroAfter n m`. Indeed `gpf` is non-decreasing
along the trajectory (`gpf_le_gpf_r`), so each of the `n` steps subtracts at
least `gpf m`. -/
theorem mul_gpf_le_of_zeroAfter {n m : ℕ} (h : ZeroAfter n m) :
    n * gpf m ≤ m := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    rcases n with _ | n
    · simp
    · by_cases hm0 : m = 0
      · subst hm0
        simp [gpf_zero]
      · have htail : ZeroAfter n (r m) := (zeroAfter_succ_iff hm0).mp h
        rcases n with _ | n'
        · have hg := gpf_le_self m
          omega
        · have hrm_ne0 : r m ≠ 0 := by
            have hz := htail.2 0 (Nat.succ_pos n')
            simpa using hz
          have hm2 : 2 ≤ m := by
            rcases Nat.eq_zero_or_pos m with h0 | hpos
            · exact absurd h0 hm0
            · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hlt
              · subst h1
                rw [r_one] at hrm_ne0
                exact absurd rfl hrm_ne0
              · exact hlt
          have hgle : gpf m ≤ gpf (r m) := gpf_le_gpf_r hm2 hrm_ne0
          have hih : (n' + 1) * gpf (r m) ≤ r m := ih (n' + 1) (by omega) htail
          have hmul_le : (n' + 1) * gpf m ≤ (n' + 1) * gpf (r m) :=
            Nat.mul_le_mul (le_refl _) hgle
          have hle_self : gpf m ≤ m := gpf_le_self m
          have hrdef : r m = m - gpf m := rfl
          have e : (n' + 1 + 1) * gpf m = (n' + 1) * gpf m + gpf m := by ring
          omega

/-- Consequence of the minimality obstruction: under the prime-gap hypotheses,
the greatest prime factor of any least witness `m₀` for `n = p + L` is strictly
below `q`. -/
theorem gpf_isLeast_lt_prime_gap {p q L m₀ : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hL : 0 < L) (hb : q + L ≤ 2 * p + 1)
    (hgap : ∀ t, q < t → t ≤ q + L → ¬ t.Prime)
    (hm : IsLeast {m | ZeroAfter (p + L) m} m₀) :
    gpf m₀ < q := by
  by_contra hge
  push Not at hge
  have hlt : m₀ < q * (p + L) := isLeast_lt_prime_gap hp hq hpq hL hb hgap hm
  rw [mul_comm q (p + L)] at hlt
  have h1 : (p + L) * q ≤ (p + L) * gpf m₀ := Nat.mul_le_mul (le_refl _) hge
  have h2 : (p + L) * gpf m₀ ≤ m₀ := mul_gpf_le_of_zeroAfter hm.1
  omega

/-- Divisibility connection of the obstruction: under the prime-gap hypotheses,
`q` never divides any least witness `m₀` for `n = p + L`, because `q` exceeds
`gpf m₀` and hence cannot be a prime factor of the nonzero `m₀`. -/
theorem prime_not_dvd_isLeast_prime_gap {p q L m₀ : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hL : 0 < L) (hb : q + L ≤ 2 * p + 1)
    (hgap : ∀ t, q < t → t ≤ q + L → ¬ t.Prime)
    (hm : IsLeast {m | ZeroAfter (p + L) m} m₀) :
    ¬ q ∣ m₀ := by
  intro hdvd
  have hglt : gpf m₀ < q := gpf_isLeast_lt_prime_gap hp hq hpq hL hb hgap hm
  have hm0 : m₀ ≠ 0 := by
    have hpp : 0 < p + L := by
      have := hp.pos
      omega
    have hz := hm.1.2 0 hpp
    simpa using hz
  have hmem : q ∈ m₀.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hdvd, hm0⟩
  have hle := le_gpf_of_mem_primeFactors hmem
  omega

/-! ### Pure-record exclusion via the previous-prime gap

Let `n ≥ 2`, let `P = greatestPrimeAtMost n`, let `q < P` be the prime immediately
before `P` and `r` the prime immediately after `P`, and put `g = P - q`. If
`n + g < r`, then `m = q * (n + g)` satisfies `ZeroAfter n m` and `m < n * P`, so
`a(n)` is strictly below the pure witness and `n` is not a pure record.

A note on the smoothness argument: the cofactors `c = P + i` (`1 ≤ i ≤ n - q`) lie
in `(P, r)`, hence are composite. They are not in general bounded by `2 * q + 1`
(this is where the naive size argument fails), but every prime divisor `q'` of `c`
satisfies `2 * q' ≤ c < r < 2 * P` (composite cofactor bound plus Bertrand's
postulate), so `q' < P`; since there is no prime strictly between `q` and `P`, this
forces `q' ≤ q`, giving `q`-smoothness of every cofactor. -/

/-- Pure-record obstruction witness: let `q < P` be primes with no prime strictly
between them, let `r` be the next prime after `P` (no prime in `(P, r)`), and let
`n` lie in `[P, r - (P - q))`, i.e. `P ≤ n` and `n + (P - q) < r`. Then
`q * (n + (P - q))` reaches `0` after exactly `n` steps: the first `n - q` steps
subtract `q` while the cofactor descends through the composites `P + 1, …,
n + (P - q)`, landing on `P * q`, and the remaining `q` steps subtract `P`. -/
theorem zeroAfter_pure_gap {q P r n : ℕ} (hq : q.Prime) (hP : P.Prime)
    (hqP : q < P) (hr : r.Prime) (_hP_lt_r : P < r)
    (hgapPr : ∀ t, P < t → t < r → ¬ t.Prime)
    (hgapqP : ∀ t, q < t → t < P → ¬ t.Prime)
    (hPn : P ≤ n) (hwin : n + (P - q) < r) :
    ZeroAfter n (q * (n + (P - q))) := by
  have hbert : r < 2 * P := by
    rcases Nat.exists_prime_lt_and_le_two_mul P hP.ne_zero with ⟨p', hp'prime, hp'lt, hp'le⟩
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hp'le with heq | hlt'
    · have hp'r : p' ≤ r := heq ▸ hge
      rcases eq_or_lt_of_le hp'r with heqr | hlt'r
      · exfalso
        have hr2P : r = 2 * P := by omega
        have h2dvd : 2 ∣ r := ⟨P, hr2P⟩
        rcases (Nat.dvd_prime hr).mp h2dvd with h21 | h22
        · omega
        · have hP2 : P = 1 := by omega
          exact hP.ne_one hP2
      · exact hgapPr p' hp'lt hlt'r hp'prime
    · exact hgapPr p' hp'lt (lt_of_lt_of_le hlt' hge) hp'prime
  have hqn : q < n := lt_of_lt_of_le hqP hPn
  set L := n - q with hLdef
  have hLpos : 0 < L := by omega
  have hqs : q + L = n := by omega
  have hcof : q + L + (P - q) = P + L := by omega
  have hLbound : P + L < r := by omega
  have hsm : ∀ i, 1 ≤ i → i ≤ L → ∀ q' ∈ (P + i).primeFactors, q' ≤ q := by
    intro i hi1 hi2 q' hq'mem
    have hcomp : ¬ (P + i).Prime := hgapPr (P + i) (by omega) (by omega)
    have hq'le : q' ≤ P := primeFactor_le_of_not_prime_of_le hq'mem hcomp (by omega)
    have hq'lt : q' < P := by
      rcases eq_or_lt_of_le hq'le with heq | hlt
      · exfalso
        have hdvd : q' ∣ P + i := Nat.dvd_of_mem_primeFactors hq'mem
        have hdvd' : P ∣ P + i := heq ▸ hdvd
        have hdvd2 : P ∣ i := by
          have h := (Nat.dvd_add_iff_right (dvd_refl P)).mpr hdvd'
          exact h
        have hlei : P ≤ i := Nat.le_of_dvd hi1 hdvd2
        omega
      · exact hlt
    have hq'prime : q'.Prime := Nat.prime_of_mem_primeFactors hq'mem
    by_contra hgt
    push Not at hgt
    exact hgapqP q' hgt hq'lt hq'prime
  have key := zeroAfter_of_smooth_cofactors hq hP hqP hsm
  rw [hqs] at key
  have htarget : n + (P - q) = P + L := by omega
  rw [htarget]
  exact key

/-- The strict comparison behind the pure-record obstruction:
`q * (n + g) < n * P` whenever `q < P` and `q < n`, since
`n * P - q * (n + g) = (P - q) * (n - q) > 0` for `g = P - q`. -/
theorem pure_gap_witness_lt {q P n : ℕ} (hqP : q < P) (hqn : q < n) :
    q * (n + (P - q)) < n * P := by
  have hPq : 0 < P - q := by omega
  have e1 : q * (n + (P - q)) = q * n + q * (P - q) := by ring
  have e2 : n * P = n * q + n * (P - q) := by
    have h : P = q + (P - q) := by omega
    conv_lhs => rw [h]
    ring
  rw [e1, e2]
  have hlt : q * (P - q) < n * (P - q) := mul_lt_mul_of_pos_right hqn hPq
  have hq_comm : q * n = n * q := mul_comm _ _
  rw [hq_comm]
  exact Nat.add_lt_add_left hlt _

/-- Pure-record exclusion: let `q < P` be primes with no prime strictly between them
and `r` the next prime after `P`. If `P ≤ n` and `n + (P - q) < r`, then any least
witness `m₀` for depth `n` is strictly below the pure witness `n * P`, so depth `n`
has no pure least record. In the intended application `P = greatestPrimeAtMost n`,
which automatically satisfies `P ≤ n` for `n ≥ 2`. -/
theorem isLeast_lt_pure_gap {q P r n m₀ : ℕ} (hq : q.Prime) (hP : P.Prime)
    (hqP : q < P) (hr : r.Prime) (hP_lt_r : P < r)
    (hgapPr : ∀ t, P < t → t < r → ¬ t.Prime)
    (hgapqP : ∀ t, q < t → t < P → ¬ t.Prime)
    (hPn : P ≤ n) (hwin : n + (P - q) < r)
    (hm : IsLeast {m | ZeroAfter n m} m₀) :
    m₀ < n * P := by
  have hqn : q < n := lt_of_lt_of_le hqP hPn
  have hz : ZeroAfter n (q * (n + (P - q))) :=
    zeroAfter_pure_gap hq hP hqP hr hP_lt_r hgapPr hgapqP hPn hwin
  exact lt_of_le_of_lt (hm.2 hz) (pure_gap_witness_lt hqP hqn)

/-- Extension step: if `a(n) = p * c` with `p` prime, `p ≤ gpf (a(n+1))`, and every
prime factor of `c + 1` is at most `p`, then `a(n + 1) = p * (c + 1)`. Indeed
`p * (c + 1)` is itself a witness of `ZeroAfter (n + 1)` (one step lands on `p * c`),
giving the upper bound, while `p * c ≤ r b = b - gpf b ≤ b - p` gives the lower bound. -/
theorem isLeast_eq_prime_mul_succ {n p c b : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (h : IsLeast {x | ZeroAfter n x} (p * c))
    (H : IsLeast {x | ZeroAfter (n + 1) x} b)
    (hpg : p ≤ gpf b)
    (hsm : ∀ q ∈ (c + 1).primeFactors, q ≤ p) :
    b = p * (c + 1) := by
  have hne : p * (c + 1) ≠ 0 := Nat.mul_ne_zero hp.ne_zero (Nat.succ_ne_zero c)
  have hub : b ≤ p * (c + 1) := by
    apply H.2
    apply (zeroAfter_succ_iff hne).mpr
    have hgpf : gpf (p * (c + 1)) = p := gpf_mul_eq_left hp (Nat.succ_pos c) hsm
    have hr : r (p * (c + 1)) = p * c := by
      unfold r
      rw [hgpf, mul_add, mul_one]
      exact Nat.add_sub_cancel _ _
    rw [hr]
    exact h.1
  have ht := isLeast_le_r_succ hn h H
  unfold r at ht
  have hg := gpf_le_self b
  have key : p * (c + 1) = p * c + p := by ring
  omega

/-- Divisibility version of the extension step: if `d` with `1 ≤ d ≤ p` divides `c + 1`
and `c + 1 ≤ d * p`, then every prime factor of `c + 1` is at most `p` (writing
`c + 1 = d * k` with `k ≤ p`), so the extension step applies and `d ∣ a(n + 1)`. -/
theorem isLeast_eq_prime_mul_succ_of_dvd {n p c b d : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (h : IsLeast {x | ZeroAfter n x} (p * c))
    (H : IsLeast {x | ZeroAfter (n + 1) x} b)
    (hpg : p ≤ gpf b)
    (hd1 : 1 ≤ d) (hdp : d ≤ p) (hdvd : d ∣ c + 1) (hle : c + 1 ≤ d * p) :
    b = p * (c + 1) ∧ d ∣ b := by
  obtain ⟨k, hk⟩ := hdvd
  have hkpos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0, mul_zero] at hk
      omega
    · exact hpos
  have hkp : k ≤ p := by
    have hdk : d * k ≤ d * p := by
      rw [← hk]
      exact hle
    exact Nat.le_of_mul_le_mul_left hdk (by omega)
  have hsm : ∀ q ∈ (c + 1).primeFactors, q ≤ p := by
    intro q hq
    obtain ⟨hqprime, hqdvd, _⟩ := Nat.mem_primeFactors.mp hq
    rw [hk] at hqdvd
    rcases hqprime.dvd_mul.mp hqdvd with hdvd1 | hdvd2
    · exact le_trans (Nat.le_of_dvd hd1 hdvd1) hdp
    · exact le_trans (Nat.le_of_dvd hkpos hdvd2) hkp
  have hb := isLeast_eq_prime_mul_succ hn hp h H hpg hsm
  refine ⟨hb, ?_⟩
  rw [hb]
  exact dvd_mul_of_dvd_right ⟨k, hk⟩ p

/-- Conditional `d = 3` case: if the extension-step hypotheses are realized at
arbitrarily large indices, then `3` divides infinitely many terms `a(n)`. -/
theorem main_d_three_of_extension
    (hext : ∀ N : ℕ, ∃ n p c b : ℕ, N < n ∧ 1 ≤ n ∧ p.Prime ∧
      IsLeast {x | ZeroAfter n x} (p * c) ∧
      IsLeast {x | ZeroAfter (n + 1) x} b ∧
      p ≤ gpf b ∧ 3 ≤ p ∧ 3 ∣ c + 1 ∧ c + 1 ≤ 3 * p) :
    {n : ℕ | 1 ≤ n ∧ ∃ m, IsLeast {m | ZeroAfter n m} m ∧ 3 ∣ m}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨n, p, c, b, hN, hn, hp, h1, h2, hpg, h3p, hdvd, hle⟩ := hext N
  obtain ⟨hbeq, h3b⟩ :=
    isLeast_eq_prime_mul_succ_of_dvd hn hp h1 h2 hpg (by omega) h3p hdvd hle
  exact ⟨n + 1, ⟨by omega, b, h2, h3b⟩, by omega⟩


/-- In a tight triple `r z = y`, `r y = x` where none of `x, y, z` is divisible by `3`,
the greatest prime factor strictly increases and the two greatest prime factors sum to a
multiple of `3`; in particular `x` and `z` share the same nonzero residue mod `3`. -/
theorem tight_triple_avoid_three {x y z : ℕ} (hy : 2 ≤ y) (hz : 2 ≤ z)
    (hl : r y = x) (hr : r z = y)
    (hx3 : ¬ 3 ∣ x) (hy3 : ¬ 3 ∣ y) (hz3 : ¬ 3 ∣ z) :
    gpf z < gpf y ∧ (gpf z + gpf y) % 3 = 0 ∧ x % 3 = z % 3 := by
  have hrz : r z ≠ 0 := by
    intro h0
    rw [hr] at h0
    omega
  have hle : gpf z ≤ gpf (r z) := gpf_le_gpf_r hz hrz
  rw [hr] at hle
  have hg1 : ¬ 3 ∣ gpf y := fun h => hy3 (dvd_trans h (gpf_dvd y))
  have hg2 : ¬ 3 ∣ gpf z := fun h => hz3 (dvd_trans h (gpf_dvd z))
  have hpy := gpf_le_self y
  have hpz := gpf_le_self z
  unfold r at hl hr
  have hx' : x + gpf y = y := by omega
  have hz' : z = y + gpf z := by omega
  have m3 : ∀ m : ℕ, ¬ 3 ∣ m ↔ m % 3 ≠ 0 := fun m => by omega
  rw [m3] at hx3 hy3 hz3 hg1 hg2
  have hmod : ∀ m : ℕ, m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := fun m => by omega
  rcases hmod (gpf y) with ha | ha | ha <;> rcases hmod (gpf z) with hb | hb | hb <;>
    rcases hmod y with hym | hym | hym <;> omega


/-- Forward gap certificate: if `m = a(n)` is the least witness of `ZeroAfter n`,
`u` is the least preimage of `m` under `r`, and every larger witness `y` of
`ZeroAfter n` satisfies `u ≤ y + 2`, then `u` is the least witness of
`ZeroAfter (n + 1)`. -/
theorem isLeast_of_forward_gap {n m u : ℕ} (hn : 1 ≤ n)
    (hm : IsLeast {x | ZeroAfter n x} m)
    (hu : IsLeast {x | r x = m} u)
    (hgap : ∀ y, ZeroAfter n y → m < y → u ≤ y + 2) :
    IsLeast {x | ZeroAfter (n + 1) x} u := by
  have hru : r u = m := hu.1
  have hmne : m ≠ 0 := by
    have h := hm.1.2 0 (by omega)
    simpa using h
  have hu_ne0 : u ≠ 0 := by
    intro h0
    subst h0
    rw [r_zero] at hru
    exact hmne hru.symm
  have hzu : ZeroAfter n (r u) := by
    rw [hru]
    exact hm.1
  refine ⟨(zeroAfter_succ_iff hu_ne0).mpr hzu, ?_⟩
  intro b hb
  have hb_ne0 : b ≠ 0 := by
    intro h0
    subst h0
    have h := hb.2 0 (by omega)
    simp at h
  have hb_ne1 : b ≠ 1 := by
    intro h1
    subst h1
    have h := hb.2 1 (by omega)
    simp [r_one] at h
  have hb2 : 2 ≤ b := by omega
  have hrb : ZeroAfter n (r b) := (zeroAfter_succ_iff hb_ne0).mp hb
  have hle : m ≤ r b := hm.2 hrb
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact hu.2 heq.symm
  · have hg := hgap (r b) hrb hlt
    have hgpf2 : 2 ≤ gpf b := (gpf_prime_of_two_le hb2).two_le
    have hgpfle : gpf b ≤ b := gpf_le_self b
    have hrdef : r b = b - gpf b := rfl
    omega

/-- Conditional `d = 3` case from forward gap certificates: if arbitrarily large
indices `n` admit a least witness `m` of `ZeroAfter n`, a least preimage `u` of `m`
satisfying the forward gap bound, and `3 ∣ u`, then `3` divides infinitely many
terms `a(n)`. -/
theorem main_d_three_of_forward_gap
    (hfg : ∀ N : ℕ, ∃ n m u : ℕ, N < n ∧ 1 ≤ n ∧
      IsLeast {x | ZeroAfter n x} m ∧
      IsLeast {x | r x = m} u ∧
      (∀ y, ZeroAfter n y → m < y → u ≤ y + 2) ∧ 3 ∣ u) :
    {n : ℕ | 1 ≤ n ∧ ∃ m, IsLeast {m | ZeroAfter n m} m ∧ 3 ∣ m}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨n, m, u, hN, hn, hm, hu, hgap, h3u⟩ := hfg N
  have hu_least := isLeast_of_forward_gap hn hm hu hgap
  exact ⟨n + 1, ⟨by omega, u, hu_least, h3u⟩, by omega⟩

/-- No infinite chain of tight links: for any least-witness sequence `a`,
there are arbitrarily large `n` with `a n < r (a (n + 1))` (the inequality
`a n ≤ r (a (n + 1))` of `isLeast_le_r_succ` is strict infinitely often).
Otherwise all links past `N` are tight, forcing `gpf (a k)` non-increasing
in `k`; at its minimum `p` the values stabilize, so `a` grows by exactly `p`
per step and `a (j + t) = a j + p * t`. Writing `a j = p * c` and choosing a
prime `q > p` with `t = c * (q - 1)` gives `a (j + t) = p * c * q` divisible
by `q`, contradicting `gpf (a (j + t)) = p < q`. -/
theorem exists_gt_lt_r_succ (a : ℕ → ℕ)
    (ha : ∀ n, 1 ≤ n → IsLeast {x | ZeroAfter n x} (a n)) (N : ℕ) :
    ∃ n, N < n ∧ a n < r (a (n + 1)) := by
  by_contra hcon
  push Not at hcon
  have htight : ∀ n, N < n → a n = r (a (n + 1)) := by
    intro n hn
    have h1 := isLeast_le_r_succ (by omega) (ha n (by omega)) (ha (n + 1) (by omega))
    have h2 := hcon n hn
    omega
  have hne : ∀ n, 1 ≤ n → a n ≠ 0 := by
    intro n hn
    have h := (ha n hn).1.2 0 (by omega)
    simpa using h
  have hge2 : ∀ n, 2 ≤ n → 2 ≤ a n := by
    intro n hn
    have hne0 := hne n (by omega)
    rcases Nat.eq_zero_or_pos (a n) with h0 | hpos
    · exact absurd h0 hne0
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hlt
      · exfalso
        have hz := (ha n (by omega)).1.2 1 (by omega)
        rw [← h1] at hz
        exact hz (by simp [r_one])
      · exact hlt
  have hmono : ∀ k, N + 1 ≤ k → gpf (a (k + 1)) ≤ gpf (a k) := by
    intro k hk
    have ht := htight k (by omega)
    have h2 : 2 ≤ a (k + 1) := hge2 (k + 1) (by omega)
    have hrne : r (a (k + 1)) ≠ 0 := by
      rw [← ht]
      exact hne k (by omega)
    have hgl := gpf_le_gpf_r h2 hrne
    rw [← ht] at hgl
    exact hgl
  classical
  have hne_img : ∃ x, ∃ j, N + 1 ≤ j ∧ gpf (a j) = x :=
    ⟨gpf (a (N + 1)), N + 1, le_refl _, rfl⟩
  set p := Nat.find hne_img with hp_def
  obtain ⟨j₁, hj₁, hgj⟩ : ∃ j, N + 1 ≤ j ∧ gpf (a j) = p := Nat.find_spec hne_img
  have hp_min : ∀ k, N + 1 ≤ k → p ≤ gpf (a k) := by
    intro k hk
    exact Nat.find_min' hne_img ⟨k, hk, rfl⟩
  have hind : ∀ t, gpf (a (j₁ + t)) = p ∧ a (j₁ + t) = a j₁ + p * t := by
    intro t
    induction t with
    | zero => exact ⟨hgj, by simp⟩
    | succ t iht =>
      obtain ⟨hg, hval⟩ := iht
      have ht := htight (j₁ + t) (by omega)
      have hmono1 : gpf (a (j₁ + t + 1)) ≤ gpf (a (j₁ + t)) := hmono (j₁ + t) (by omega)
      have hmin1 : p ≤ gpf (a (j₁ + t + 1)) := hp_min (j₁ + (t + 1)) (by omega)
      have hidx : j₁ + (t + 1) = j₁ + t + 1 := by omega
      rw [hg] at hmono1
      have hgpfeq : gpf (a (j₁ + t + 1)) = p := by omega
      rw [hidx]
      refine ⟨hgpfeq, ?_⟩
      have hrdef : r (a (j₁ + t + 1)) = a (j₁ + t + 1) - gpf (a (j₁ + t + 1)) := rfl
      rw [hgpfeq] at hrdef
      have hself := gpf_le_self (a (j₁ + t + 1))
      rw [hgpfeq] at hself
      have key : p * (t + 1) = p * t + p := by ring
      rw [key]
      omega
  have hp_dvd : p ∣ a j₁ := by
    have h := gpf_dvd (a j₁)
    rw [hgj] at h
    exact h
  obtain ⟨c, hc⟩ := hp_dvd
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h0 | hpos
    · rw [h0, mul_zero] at hc
      exact absurd hc (hne j₁ (by omega))
    · exact hpos
  obtain ⟨q, hqge, hqprime⟩ := Nat.exists_infinite_primes (p + 1)
  have hq1 : 1 ≤ q := hqprime.one_le
  set t := c * (q - 1) with ht_def
  obtain ⟨hgpft, hvalt⟩ := hind t
  have hqq : (q - 1) + 1 = q := Nat.sub_add_cancel hq1
  have hexpand : a j₁ + p * t = p * c * q := by
    calc a j₁ + p * t = p * c + p * (c * (q - 1)) := by rw [hc, ht_def]
    _ = p * c * ((q - 1) + 1) := by ring
    _ = p * c * q := by rw [hqq]
  have hq_mem : q ∈ (a (j₁ + t)).primeFactors := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨hqprime, ?_, ?_⟩
    · rw [hvalt, hexpand]
      exact ⟨p * c, by ring⟩
    · exact hne (j₁ + t) (by omega)
  have hqle := le_gpf_of_mem_primeFactors hq_mem
  rw [hgpft] at hqle
  omega

/-- Preimage-gap characterization of the least witness at depth `n + 1` without any
reference to `a (n + 1)`: for `u > 0` with `ZeroAfter n (r u)`, `u` is the least
witness of `ZeroAfter (n + 1)` iff every smooth prime extension `y + p` of a
witness `y` of depth `n` lying at least `3` below `u` (`y + 2 < u`) satisfies
`u ≤ y + p`. Forward uses `r_eq_iff` to exhibit `y + p` as a competitor; backward
writes any competitor `b` as `r b + p` via `r_eq_iff` and either applies the
hypothesis (when `r b + 2 < u`) or uses `p ≥ 2`. -/
theorem isLeast_succ_iff_preimage_gap {n u : ℕ} (hn : 1 ≤ n) (hu0 : 0 < u)
    (hu : ZeroAfter n (r u)) :
    IsLeast {x | ZeroAfter (n + 1) x} u ↔
      ∀ y, ZeroAfter n y → y + 2 < u → ∀ p : ℕ, p.Prime → p ∣ y →
        (∀ q ∈ (y / p + 1).primeFactors, q ≤ p) → u ≤ y + p := by
  have hu_ne0 : u ≠ 0 := by omega
  have hmem : ZeroAfter (n + 1) u := (zeroAfter_succ_iff hu_ne0).mpr hu
  constructor
  · intro hleast y hy hgap p hp hdvd hsm
    have hy1 : 1 ≤ y := by
      have hz := hy.2 0 (by omega)
      exact Nat.pos_of_ne_zero (fun h0 => hz (by simp [h0]))
    have hx0 : y + p ≠ 0 := by positivity
    have hrxy : r (y + p) = y := by
      rw [r_eq_iff hy1]
      exact ⟨p, hp, hdvd, rfl, hsm⟩
    have hcomp : ZeroAfter (n + 1) (y + p) := by
      apply (zeroAfter_succ_iff hx0).mpr
      rw [hrxy]
      exact hy
    exact hleast.2 hcomp
  · intro hgap
    refine ⟨hmem, ?_⟩
    intro b hb
    have hb0 : b ≠ 0 := by
      intro h0
      subst h0
      have h := hb.2 0 (by omega)
      simp at h
    have hrb : ZeroAfter n (r b) := (zeroAfter_succ_iff hb0).mp hb
    have hrb_ne0 : r b ≠ 0 := by
      have h := hrb.2 0 (by omega)
      simpa using h
    have hy1 : 1 ≤ r b := Nat.pos_of_ne_zero hrb_ne0
    have hrewrite := (r_eq_iff hy1).mp rfl
    obtain ⟨p, hp, hdvd, hbeq, hsm⟩ := hrewrite
    by_cases hclose : r b + 2 < u
    · have := hgap (r b) hrb hclose p hp hdvd hsm
      omega
    · have hp2 := hp.two_le
      omega


/-! ### Unbounded greatest prime factors -/

/-- Doubling the cut-off `N` to `N^2` only adds one factor `2^(#k.primesBelow)`. -/
lemma smoothNumbersUpTo_sq_card_le (N k : ℕ) :
    (Nat.smoothNumbersUpTo (N ^ 2) k).card ≤
      2 ^ k.primesBelow.card * (Nat.smoothNumbersUpTo N k).card := by
  classical
  let f : Finset ℕ × ℕ → ℕ := fun x => x.2 ^ 2 * x.1.prod id
  have hsub : Nat.smoothNumbersUpTo (N ^ 2) k ⊆
      Finset.image f (k.primesBelow.powerset ×ˢ Nat.smoothNumbersUpTo N k) := by
    intro n hn
    rw [Nat.mem_smoothNumbersUpTo] at hn
    obtain ⟨hle, hsm⟩ := hn
    obtain ⟨s, hs, m, hnm⟩ := Nat.eq_prod_primes_mul_sq_of_mem_smoothNumbers hsm
    have hm_dvd_n : m ∣ n := by
      rw [hnm]
      exact ⟨m * s.prod id, by ring⟩
    have hm_sm : m ∈ Nat.smoothNumbers k := Nat.mem_smoothNumbers_of_dvd hsm hm_dvd_n
    have hPpos : 0 < s.prod id := by
      apply Finset.prod_pos
      intro p hp
      have hpmem : p ∈ k.primesBelow := Finset.mem_powerset.mp hs hp
      exact (Nat.prime_of_mem_primesBelow hpmem).pos
    have hm2_le : m ^ 2 ≤ n := by
      rw [hnm]
      exact Nat.le_mul_of_pos_right (m ^ 2) hPpos
    have hm_le_N : m ≤ N := by
      by_contra hnot
      have hNlt : N < m := lt_of_not_ge hnot
      have hsucc : N + 1 ≤ m := by omega
      have hsq : (N + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hsucc 2
      have hcontra : (N + 1) ^ 2 ≤ N ^ 2 := le_trans hsq (le_trans hm2_le hle)
      nlinarith
    have hmT : m ∈ Nat.smoothNumbersUpTo N k := by
      rw [Nat.mem_smoothNumbersUpTo]
      exact ⟨hm_le_N, hm_sm⟩
    rw [Finset.mem_image]
    exact ⟨(s, m), Finset.mem_product.mpr ⟨hs, hmT⟩, hnm.symm⟩
  calc (Nat.smoothNumbersUpTo (N ^ 2) k).card
      ≤ (Finset.image f (k.primesBelow.powerset ×ˢ Nat.smoothNumbersUpTo N k)).card :=
        Finset.card_le_card hsub
    _ ≤ (k.primesBelow.powerset ×ˢ Nat.smoothNumbersUpTo N k).card := Finset.card_image_le
    _ = 2 ^ k.primesBelow.card * (Nat.smoothNumbersUpTo N k).card := by
        rw [Finset.card_product, Finset.card_powerset]

/-- The least preimages `a n` have unbounded greatest prime factor. -/
theorem unbounded_gpf (a : ℕ → ℕ)
    (ha : ∀ n, 1 ≤ n → IsLeast {x | ZeroAfter n x} (a n)) :
    ∀ B, ∃ n, 1 ≤ n ∧ B < gpf (a n) := by
  classical
  intro B
  by_contra h
  push Not at h
  have ha_le_sq : ∀ n, 1 ≤ n → a n ≤ n ^ 2 := by
    intro n hn
    obtain ⟨m, hm, hle⟩ := exists_zeroAfter_le_sq hn
    exact le_trans ((ha n hn).2 hm) hle
  have hstep : ∀ t, 1 ≤ t → a t < a (t + 1) := by
    intro t ht
    exact isLeast_strictMono ht (ha t ht) (ha (t + 1) (by omega))
  have hmono : ∀ x y, 1 ≤ x → x < y → a x < a y := by
    intro x y hx
    induction y with
    | zero => intro hxy; omega
    | succ y ih =>
        intro hxy
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hxy) with hlt | heq
        · exact lt_trans (ih hlt) (hstep y (by omega))
        · rw [heq]
          exact hstep y (by omega)
  let k := B + 1
  let C := 2 ^ k.primesBelow.card
  let L := C * C + 1
  have hC2pos : 0 < C * C := by positivity
  have hLpos : 0 < L := by dsimp [L]; omega
  let T := (Finset.range (L ^ 2)).image (fun i => a (i + 1))
  have hTinj : Set.InjOn (fun i => a (i + 1)) (↑(Finset.range (L ^ 2)) : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' := hmono (i + 1) (j + 1) (by omega) (by omega)
      exact absurd hij (ne_of_lt hlt')
    · have hgt' := hmono (j + 1) (i + 1) (by omega) (by omega)
      exact absurd hij.symm (ne_of_lt hgt')
  have hTcard : T.card = L ^ 2 := by
    simp [T, Finset.card_image_of_injOn hTinj]
  have hTsub : T ⊆ Nat.smoothNumbersUpTo ((L ^ 2) ^ 2) k := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [Finset.mem_range] at hi
    have hi1 : 1 ≤ i + 1 := by omega
    have hle1 : a (i + 1) ≤ (i + 1) ^ 2 := ha_le_sq (i + 1) hi1
    have hiL : i + 1 ≤ L ^ 2 := by omega
    have hle2 : (i + 1) ^ 2 ≤ (L ^ 2) ^ 2 := Nat.pow_le_pow_left hiL 2
    have ha_ne0 : a (i + 1) ≠ 0 := by
      have hz := (ha (i + 1) hi1).1.2 0 (by omega)
      simpa using hz
    rw [Nat.mem_smoothNumbersUpTo]
    refine ⟨le_trans hle1 hle2, ?_⟩
    rw [Nat.mem_smoothNumbers']
    intro p hp hdvd
    have hple : p ≤ gpf (a (i + 1)) :=
      le_gpf_of_mem_primeFactors (Nat.mem_primeFactors.mpr ⟨hp, hdvd, ha_ne0⟩)
    have hbg : gpf (a (i + 1)) ≤ B := h (i + 1) hi1
    have hk : k = B + 1 := rfl
    omega
  have hcard1 : L ^ 2 ≤ (Nat.smoothNumbersUpTo ((L ^ 2) ^ 2) k).card := by
    have hc := Finset.card_le_card hTsub
    rwa [hTcard] at hc
  have hbase : (Nat.smoothNumbersUpTo (L ^ 2) k).card ≤ C * L := by
    have h := Nat.smoothNumbersUpTo_card_le (L ^ 2) k
    rw [Nat.sqrt_eq'] at h
    simpa [C] using h
  have hbound : (Nat.smoothNumbersUpTo ((L ^ 2) ^ 2) k).card ≤ C * (C * L) := by
    calc (Nat.smoothNumbersUpTo ((L ^ 2) ^ 2) k).card
        ≤ 2 ^ k.primesBelow.card * (Nat.smoothNumbersUpTo (L ^ 2) k).card :=
          smoothNumbersUpTo_sq_card_le (L ^ 2) k
      _ = C * (Nat.smoothNumbersUpTo (L ^ 2) k).card := by rfl
      _ ≤ C * (C * L) := mul_le_mul_of_nonneg_left hbase (Nat.zero_le C)
  have hcontra : L ^ 2 ≤ C * C * L := by
    calc L ^ 2 ≤ (Nat.smoothNumbersUpTo ((L ^ 2) ^ 2) k).card := hcard1
      _ ≤ C * (C * L) := hbound
      _ = C * C * L := by ring
  have hlt : C * C * L < L ^ 2 := by
    have hC2lt : C * C < L := by dsimp [L]; omega
    calc C * C * L < L * L := Nat.mul_lt_mul_of_pos_right hC2lt hLpos
      _ = L ^ 2 := by ring
  exact (not_lt_of_ge hcontra) hlt

/-- Single-step mod-3 restrictions for tight links avoiding `3`: if `r b = y` with
neither `y` nor `b` divisible by `3`, then `gpf b` is not `3`, divides `y`, agrees
with `y` mod `3`, the cofactor `y / gpf b` is `1` mod `3`, and `b ≡ 2 y (mod 3)`. -/
theorem r_avoid_three_step {y b : ℕ} (hb : 2 ≤ b) (hr : r b = y)
    (hy3 : ¬ 3 ∣ y) (hb3 : ¬ 3 ∣ b) :
    gpf b ≠ 3 ∧ gpf b ∣ y ∧ gpf b % 3 = y % 3 ∧ (y / gpf b) % 3 = 1 ∧
      b % 3 = (2 * y) % 3 := by
  have hp_prime : (gpf b).Prime := gpf_prime_of_two_le hb
  have hdvd_b : gpf b ∣ b := gpf_dvd b
  have hle : gpf b ≤ b := gpf_le_self b
  have hr' : b - gpf b = y := hr
  have hb_eq : b = y + gpf b := by omega
  have hdvd_y : gpf b ∣ y := by
    have h := Nat.dvd_sub hdvd_b (dvd_refl (gpf b))
    rwa [hr'] at h
  have hp_ne3 : gpf b ≠ 3 := by
    intro h3
    rw [h3] at hdvd_y
    exact hy3 hdvd_y
  have hy3' : y % 3 ≠ 0 := by omega
  have hb3' : b % 3 ≠ 0 := by omega
  have hp3' : gpf b % 3 ≠ 0 := by
    intro h0
    have h3dvd : 3 ∣ gpf b := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hp_prime).mp h3dvd with h1 | h2
    · omega
    · exact hp_ne3 h2.symm
  have hmod_eq : gpf b % 3 = y % 3 := by
    have hb_mod : (y + gpf b) % 3 ≠ 0 := by rw [← hb_eq]; exact hb3'
    omega
  have hy_eq : y = gpf b * (y / gpf b) := (Nat.mul_div_cancel' hdvd_y).symm
  have hk1 : (y / gpf b) % 3 ≠ 0 := by
    intro h0
    have h3 : 3 ∣ (y / gpf b) := Nat.dvd_of_mod_eq_zero h0
    have hd : 3 ∣ gpf b * (y / gpf b) := dvd_mul_of_dvd_right h3 _
    rw [← hy_eq] at hd
    exact hy3 hd
  have hk2 : (y / gpf b + 1) % 3 ≠ 0 := by
    intro h0
    have h3 : 3 ∣ (y / gpf b + 1) := Nat.dvd_of_mod_eq_zero h0
    have hb_eq2 : b = gpf b * (y / gpf b + 1) := by
      have h1 : gpf b * (y / gpf b + 1) = gpf b * (y / gpf b) + gpf b := by ring
      rw [h1, ← hy_eq]
      omega
    have hd : 3 ∣ gpf b * (y / gpf b + 1) := dvd_mul_of_dvd_right h3 _
    rw [← hb_eq2] at hd
    exact hb3 hd
  have hkmod : (y / gpf b) % 3 = 1 := by omega
  have hfin : b % 3 = (2 * y) % 3 := by omega
  exact ⟨hp_ne3, hdvd_y, hmod_eq, hkmod, hfin⟩

/-- Chain version of `tight_triple_avoid_three`: along any chain of tight links
`r (f (i+1)) = f i` avoiding divisibility by `3`, the greatest prime factor is
strictly decreasing in the forward direction. -/
theorem tight_chain_avoid_three {f : ℕ → ℕ} {L : ℕ}
    (hstep : ∀ i < L, r (f (i + 1)) = f i)
    (havoid : ∀ i ≤ L, ¬ 3 ∣ f i) :
    ∀ i, i + 2 ≤ L → gpf (f (i + 2)) < gpf (f (i + 1)) := by
  intro i hi
  have hz2 : 2 ≤ f (i + 2) := by
    have h0 : f (i + 2) ≠ 0 := by
      intro h0
      exact havoid (i + 2) hi (h0 ▸ dvd_zero 3)
    have h1 : f (i + 2) ≠ 1 := by
      intro h1
      have hs := hstep (i + 1) (by omega)
      rw [h1, r_one] at hs
      exact havoid (i + 1) (by omega) (hs ▸ dvd_zero 3)
    omega
  have hy2 : 2 ≤ f (i + 1) := by
    have h0 : f (i + 1) ≠ 0 := by
      intro h0
      exact havoid (i + 1) (by omega) (h0 ▸ dvd_zero 3)
    have h1 : f (i + 1) ≠ 1 := by
      intro h1
      have hs := hstep (i + 1) (by omega)
      rw [h1] at hs
      exact r_ne_one _ hs
    omega
  exact (tight_triple_avoid_three hy2 hz2 (hstep i (by omega)) (hstep (i + 1) (by omega))
    (havoid i (by omega)) (havoid (i + 1) (by omega)) (havoid (i + 2) hi)).1

/-- Square case of the extension step: if `a(n) = p^2` for a prime `p ≥ 5` and
`p ≤ gpf (a (n+1))`, then `a (n+1) = p * (p + 1)`, which is divisible by `3`
whenever `p ≡ 2 (mod 3)`. Every prime factor of `p + 1` is at most `p` because
`p + 1` is even and larger than `2`, hence composite. -/
theorem isLeast_eq_prime_mul_succ_sq {n p b : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (hp5 : 5 ≤ p) (h : IsLeast {x | ZeroAfter n x} (p ^ 2))
    (H : IsLeast {x | ZeroAfter (n + 1) x} b) (hpg : p ≤ gpf b) :
    b = p * (p + 1) ∧ (p % 3 = 2 → 3 ∣ b) := by
  have hodd : Odd p := by
    rcases hp.eq_two_or_odd with h2 | hmod
    · omega
    · exact Nat.odd_iff.mpr hmod
  have hsm : ∀ q ∈ (p + 1).primeFactors, q ≤ p := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hle : q ≤ p + 1 := Nat.le_of_dvd (by omega) hqd
    rcases eq_or_lt_of_le hle with heq | hlt
    · exfalso
      have hp1p : (p + 1).Prime := heq ▸ hqp
      obtain ⟨t, ht⟩ : Even (p + 1) := by
        obtain ⟨k, hk⟩ := hodd
        exact ⟨k + 1, by omega⟩
      rcases hp1p.eq_two_or_odd with h2 | hmod
      · omega
      · omega
    · omega
  have hpp : IsLeast {x | ZeroAfter n x} (p * p) := by
    have he : p * p = p ^ 2 := by ring
    rw [he]
    exact h
  have hb_eq : b = p * (p + 1) := isLeast_eq_prime_mul_succ hn hp hpp H hpg hsm
  refine ⟨hb_eq, ?_⟩
  intro hmod
  rw [hb_eq]
  have h3 : 3 ∣ p + 1 := by omega
  exact dvd_mul_of_dvd_right h3 p

/-- Conditional `d = 3` case from exact preimage-gap certificates: if arbitrarily
large indices `n` admit a positive `u` divisible by `3` with `ZeroAfter n (r u)`
satisfying the exact preimage-gap bound, then `3` divides infinitely many terms
`a(n)`, the witness being at index `n + 1` via `isLeast_succ_iff_preimage_gap`. -/
theorem main_d_three_of_exact_gap
    (h : ∀ N, ∃ n u, N < n ∧ 1 ≤ n ∧ 0 < u ∧ ZeroAfter n (r u) ∧ 3 ∣ u ∧
      ∀ y, ZeroAfter n y → y + 2 < u → ∀ p : ℕ, p.Prime → p ∣ y →
        (∀ q ∈ (y / p + 1).primeFactors, q ≤ p) → u ≤ y + p) :
    {n : ℕ | 1 ≤ n ∧ ∃ m, IsLeast {m | ZeroAfter n m} m ∧ 3 ∣ m}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨n, u, hN, hn, hu0, hu, h3u, hgap⟩ := h N
  have hleast : IsLeast {x | ZeroAfter (n + 1) x} u :=
    (isLeast_succ_iff_preimage_gap hn hu0 hu).mpr hgap
  exact ⟨n + 1, ⟨by omega, u, hleast, h3u⟩, by omega⟩

/-! ### Largest prime at most `n` and the pure prime witness -/

/-- The largest prime at most `n`, defined totally: it is `1` when `n < 2`
(so that there is no prime `≤ n`), and otherwise the maximum of the primes in
`Finset.Icc 2 n`, which is nonempty as it contains `2`. -/
def greatestPrimeAtMost (n : ℕ) : ℕ :=
  if h : 2 ≤ n then
    ((Finset.Icc 2 n).filter Nat.Prime).max' ⟨2, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_refl 2, h⟩, Nat.prime_two⟩⟩
  else 1

/-- For `n ≥ 2`, `greatestPrimeAtMost n` is prime. -/
lemma greatestPrimeAtMost_prime {n : ℕ} (hn : 2 ≤ n) :
    (greatestPrimeAtMost n).Prime := by
  rw [greatestPrimeAtMost, dif_pos hn]
  exact (Finset.mem_filter.mp (Finset.max'_mem _ _)).2

/-- Every prime `q ≤ n` is at most `greatestPrimeAtMost n`. -/
lemma prime_le_greatestPrimeAtMost {n q : ℕ} (hq : q.Prime) (hqn : q ≤ n) :
    q ≤ greatestPrimeAtMost n := by
  have hn : 2 ≤ n := le_trans hq.two_le hqn
  rw [greatestPrimeAtMost, dif_pos hn]
  apply Finset.le_max'
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.two_le, hqn⟩, hq⟩

/-- For `n ≥ 2`, `greatestPrimeAtMost n` is at most `n`. -/
lemma greatestPrimeAtMost_le {n : ℕ} (hn : 2 ≤ n) : greatestPrimeAtMost n ≤ n := by
  rw [greatestPrimeAtMost, dif_pos hn]
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.max'_mem _ _)).1).2

/-- The pure prime witness: `n * greatestPrimeAtMost n` always reaches `0` after
exactly `n` steps. For `n = 1` the witness is `1` itself; for `n ≥ 2` it is the
smooth-cofactor trajectory of `zeroAfter_prime_mul`, since every prime factor of
any cofactor `i ≤ n` is a prime at most `n`, hence at most `greatestPrimeAtMost n`. -/
theorem zeroAfter_mul_greatestPrimeAtMost {n : ℕ} (hn : 1 ≤ n) :
    ZeroAfter n (n * greatestPrimeAtMost n) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have h1 : greatestPrimeAtMost 1 = 1 := by
      simp [greatestPrimeAtMost]
    rw [h1]
    simpa using zeroAfter_one_of_one
  · have hp : (greatestPrimeAtMost n).Prime := greatestPrimeAtMost_prime hn2
    have hsm : ∀ i, 1 ≤ i → i ≤ n → ∀ q ∈ i.primeFactors, q ≤ greatestPrimeAtMost n := by
      intro i hi1 hin q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hqle : q ≤ n := le_trans (Nat.le_of_dvd hi1 hqd) hin
      exact prime_le_greatestPrimeAtMost hqp hqle
    have e : n * greatestPrimeAtMost n = greatestPrimeAtMost n * n := mul_comm _ _
    rw [e]
    exact zeroAfter_prime_mul hp hn hsm

/-- The least witness `a(n)` is bounded by the pure prime witness:
`a(n) ≤ n * greatestPrimeAtMost n`. -/
theorem isLeast_le_mul_greatestPrimeAtMost {n m : ℕ} (hn : 1 ≤ n)
    (hm : IsLeast {m | ZeroAfter n m} m) :
    m ≤ n * greatestPrimeAtMost n :=
  hm.2 (zeroAfter_mul_greatestPrimeAtMost hn)

/-- Avoidance pressure at indices divisible by `3`: if `3 ∣ n` but `3 ∤ a(n)`,
then the least witness `m` lies strictly below the pure witness `n * P` (which is
itself divisible by `3`) and its greatest prime factor is strictly below
`P = greatestPrimeAtMost n`. -/
theorem avoid_three_gpf_lt_greatestPrimeAtMost {n m : ℕ} (hn : 1 ≤ n)
    (hm : IsLeast {m | ZeroAfter n m} m) (h3n : 3 ∣ n) (h3m : ¬ 3 ∣ m) :
    gpf m < greatestPrimeAtMost n ∧ m < n * greatestPrimeAtMost n := by
  obtain ⟨k, hk⟩ := h3n
  have hn3 : 3 ≤ n := by
    rcases k with _ | k
    · omega
    · omega
  have hn2 : 2 ≤ n := by omega
  have hp : (greatestPrimeAtMost n).Prime := greatestPrimeAtMost_prime hn2
  have hz : ZeroAfter n (n * greatestPrimeAtMost n) := zeroAfter_mul_greatestPrimeAtMost hn
  have hle : m ≤ n * greatestPrimeAtMost n := hm.2 hz
  have h3dvd : 3 ∣ n * greatestPrimeAtMost n := dvd_mul_of_dvd_left ⟨k, hk⟩ _
  have hne : m ≠ n * greatestPrimeAtMost n := by
    intro hmeq
    rw [hmeq] at h3m
    exact h3m h3dvd
  have hlt : m < n * greatestPrimeAtMost n := lt_of_le_of_ne hle hne
  have hmul : n * gpf m ≤ m := mul_gpf_le_of_zeroAfter hm.1
  have hglt : gpf m < greatestPrimeAtMost n := by
    by_contra hge
    push Not at hge
    have h1 : n * greatestPrimeAtMost n ≤ n * gpf m := Nat.mul_le_mul (le_refl n) hge
    omega
  exact ⟨hglt, hlt⟩

/-! ### Terminal phase structure of optimal trajectories -/

/-- Terminal two-step structure: for `n ≥ 2` and any `m` with `ZeroAfter n m`,
the penultimate iterate `q = r^[n-1] m` is prime, the antepenultimate iterate is
exactly `2 * q`, and its greatest prime factor is `q`. Indeed `q` is nonzero,
satisfies `r q = 0` (hence `q = gpf q`, so `q` is prime), and `q ≠ 1` because
`r x = 1` is impossible; writing `x = r^[n-2] m = q + gpf x`, the prime `gpf x`
divides `q`, hence equals `q`. -/
theorem zeroAfter_terminal_two_step {n m : ℕ} (hn : 2 ≤ n) (h : ZeroAfter n m) :
    (r^[n - 1] m).Prime ∧ r^[n - 2] m = 2 * r^[n - 1] m ∧
      gpf (r^[n - 2] m) = r^[n - 1] m := by
  have hrx : r (r^[n - 2] m) = r^[n - 1] m := by
    have e : n - 1 = (n - 2) + 1 := by omega
    conv_rhs => rw [e, Function.iterate_succ_apply']
  have hrq : r (r^[n - 1] m) = 0 := by
    have e : n = (n - 1) + 1 := by omega
    have h1 := h.1
    rw [e, Function.iterate_succ_apply'] at h1
    exact h1
  have hqne0 : r^[n - 1] m ≠ 0 := h.2 (n - 1) (by omega)
  have hqne1 : r^[n - 1] m ≠ 1 := by
    intro h1
    rw [h1] at hrx
    exact r_ne_one _ hrx
  have hq2 : 2 ≤ r^[n - 1] m := by omega
  have hqeq : gpf (r^[n - 1] m) = r^[n - 1] m := by
    have hle := gpf_le_self (r^[n - 1] m)
    have hrq' : r^[n - 1] m - gpf (r^[n - 1] m) = 0 := hrq
    omega
  have hqprime : (r^[n - 1] m).Prime := hqeq ▸ gpf_prime_of_two_le hq2
  have hxne0 : r^[n - 2] m ≠ 0 := h.2 (n - 2) (by omega)
  have hxne1 : r^[n - 2] m ≠ 1 := by
    intro h1
    rw [h1, r_one] at hrx
    exact hqne0 hrx.symm
  have hx2 : 2 ≤ r^[n - 2] m := by omega
  have hgxprime : (gpf (r^[n - 2] m)).Prime := gpf_prime_of_two_le hx2
  have hgxdvd : gpf (r^[n - 2] m) ∣ r^[n - 2] m := gpf_dvd _
  have hgxle : gpf (r^[n - 2] m) ≤ r^[n - 2] m := gpf_le_self _
  have hsub : r^[n - 2] m - gpf (r^[n - 2] m) = r^[n - 1] m := hrx
  have hxeq : r^[n - 2] m = r^[n - 1] m + gpf (r^[n - 2] m) := by omega
  have hgxdvdq : gpf (r^[n - 2] m) ∣ r^[n - 1] m := by
    have hd : gpf (r^[n - 2] m) ∣ r^[n - 2] m - gpf (r^[n - 2] m) :=
      Nat.dvd_sub hgxdvd (dvd_refl _)
    rw [hsub] at hd
    exact hd
  rcases (Nat.dvd_prime hqprime).mp hgxdvdq with h1 | h1
  · exact absurd h1 hgxprime.ne_one
  · have hxq : r^[n - 2] m = 2 * r^[n - 1] m := by
      rw [h1] at hxeq
      omega
    exact ⟨hqprime, hxq, h1⟩

/-- Terminal three-step structure: for `n ≥ 3` and any `m` with `ZeroAfter n m`,
the greatest prime factor subtracted at the third-to-last step is either `2` or
the terminal prime `q = r^[n-1] m`. Indeed `gpf y` is prime and divides both `y`
and `r y = 2 * q`, hence divides `2 * q`. -/
theorem zeroAfter_terminal_three_step {n m : ℕ} (hn : 3 ≤ n) (h : ZeroAfter n m) :
    gpf (r^[n - 3] m) = 2 ∨ gpf (r^[n - 3] m) = r^[n - 1] m := by
  obtain ⟨hqprime, hx2q, -⟩ := zeroAfter_terminal_two_step (by omega) h
  have hry : r (r^[n - 3] m) = 2 * r^[n - 1] m := by
    have h1 : r (r^[n - 3] m) = r^[n - 2] m := by
      have e : n - 2 = (n - 3) + 1 := by omega
      conv_rhs => rw [e, Function.iterate_succ_apply']
    rw [h1, hx2q]
  have hyne0 : r^[n - 3] m ≠ 0 := h.2 (n - 3) (by omega)
  have hqne0 : r^[n - 1] m ≠ 0 := h.2 (n - 1) (by omega)
  have hyne1 : r^[n - 3] m ≠ 1 := by
    intro h1
    rw [h1, r_one] at hry
    omega
  have hy2 : 2 ≤ r^[n - 3] m := by omega
  have hgprime : (gpf (r^[n - 3] m)).Prime := gpf_prime_of_two_le hy2
  have hgdvd : gpf (r^[n - 3] m) ∣ r^[n - 3] m := gpf_dvd _
  have hgsub : gpf (r^[n - 3] m) ∣ r^[n - 3] m - gpf (r^[n - 3] m) :=
    Nat.dvd_sub hgdvd (dvd_refl _)
  have hrdvd : gpf (r^[n - 3] m) ∣ 2 * r^[n - 1] m := by
    have hrdef : r^[n - 3] m - gpf (r^[n - 3] m) = 2 * r^[n - 1] m := hry
    rwa [hrdef] at hgsub
  rcases hgprime.dvd_mul.mp hrdvd with hd2 | hdq
  · left
    rcases (Nat.dvd_prime Nat.prime_two).mp hd2 with h1 | h2
    · exact absurd h1 hgprime.ne_one
    · exact h2
  · right
    rcases (Nat.dvd_prime hqprime).mp hdq with h1 | h2
    · exact absurd h1 hgprime.ne_one
    · exact h2

/-- Monotonicity of `gpf` along the iterates of a `ZeroAfter n m` trajectory:
for `i ≤ j < n`, `gpf (r^[i] m) ≤ gpf (r^[j] m)`. Every iterate before index `n`
is nonzero, and every iterate before index `n - 1` is at least `2` (it cannot be
`1` since `r 1 = 0` would terminate the trajectory early), so `gpf_le_gpf_r`
applies at each step. -/
theorem gpf_mono_iterate {n m i j : ℕ} (h : ZeroAfter n m) (hij : i ≤ j)
    (hj : j < n) :
    gpf (r^[i] m) ≤ gpf (r^[j] m) := by
  obtain ⟨k, hk⟩ : ∃ k, j = i + k := ⟨j - i, by omega⟩
  subst hk
  clear hij
  induction k with
  | zero => simp
  | succ k ih =>
    have hle1 : gpf (r^[i] m) ≤ gpf (r^[i + k] m) := ih (by omega)
    have hne2 : r^[i + k + 1] m ≠ 0 := h.2 (i + k + 1) hj
    have hne1' : r^[i + k] m ≠ 1 := by
      intro h1
      have hz : r^[i + k + 1] m = 0 := by
        rw [Function.iterate_succ_apply', h1, r_one]
      exact hne2 hz
    have hne1 : r^[i + k] m ≠ 0 := h.2 (i + k) (by omega)
    have hge2 : 2 ≤ r^[i + k] m := by omega
    have hsucc : r (r^[i + k] m) = r^[i + k + 1] m :=
      (Function.iterate_succ_apply' r (i + k) m).symm
    have hrne : r (r^[i + k] m) ≠ 0 := hsucc ▸ hne2
    have hstep : gpf (r^[i + k] m) ≤ gpf (r^[i + k + 1] m) :=
      hsucc ▸ gpf_le_gpf_r hge2 hrne
    exact le_trans hle1 hstep

/-- Terminal phase summary: for every depth `n ≥ 3` and any `m` reaching `0`
after exactly `n` steps, the final step subtracts the prime `q = r^[n-1] m`,
the second-to-last step also subtracts `q` (the antepenultimate iterate is
exactly `2 * q`), and the third-to-last step subtracts either `2` or `q`. -/
theorem zeroAfter_terminal_phases {n m : ℕ} (hn : 3 ≤ n) (h : ZeroAfter n m) :
    (r^[n - 1] m).Prime ∧ r^[n - 2] m = 2 * r^[n - 1] m ∧
      gpf (r^[n - 2] m) = r^[n - 1] m ∧
        (gpf (r^[n - 3] m) = 2 ∨ gpf (r^[n - 3] m) = r^[n - 1] m) := by
  obtain ⟨h1, h2, h3⟩ := zeroAfter_terminal_two_step (by omega) h
  exact ⟨h1, h2, h3, zeroAfter_terminal_three_step hn h⟩

/-! ### Step-residue congruence forcing -/

/-- Congruence forcing by constant step residues: if every greatest prime factor
subtracted along a `ZeroAfter n m` trajectory is congruent to `c` modulo `d`,
and `d ∣ n`, then `d ∣ m`. Indeed the telescoping identity in `ZMod d` gives
`m = ∑_{j<n} gpf (r^[j] m) ≡ n * c ≡ 0 (mod d)`. -/
theorem dvd_of_step_residues_congruent {n m d c : ℕ} (_hd : 0 < d) (h : ZeroAfter n m)
    (hstep : ∀ j < n, gpf (r^[j] m) % d = c % d) (hdn : d ∣ n) :
    d ∣ m := by
  have hz : (m : ZMod d) = stepSum n m := zeroAfter_eq_stepSum_mod h
  have hterm : ∀ j < n, ((gpf (r^[j] m) : ℕ) : ZMod d) = (c : ZMod d) := by
    intro j hj
    rw [ZMod.natCast_eq_natCast_iff]
    exact hstep j hj
  have hsum : (stepSum n m : ZMod d) = (n : ZMod d) * (c : ZMod d) := by
    rw [stepSum, Nat.cast_sum]
    rw [Finset.sum_eq_card_nsmul (s := Finset.range n) (b := (c : ZMod d))]
    · rw [Finset.card_range, nsmul_eq_mul]
    · intro j hj
      rw [Finset.mem_range] at hj
      exact hterm j hj
  have hn0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff n d).mpr hdn
  rw [hsum, hn0, zero_mul] at hz
  exact (ZMod.natCast_eq_zero_iff m d).mp hz

/-- The mod-3 special case: if `3 ∣ n` and every step of a `ZeroAfter n m`
trajectory subtracts a prime congruent to a fixed residue modulo `3`, then
`3 ∣ m`. -/
theorem dvd_three_of_step_residues_congruent {n m c : ℕ} (h : ZeroAfter n m)
    (h3n : 3 ∣ n) (hstep : ∀ j < n, gpf (r^[j] m) % 3 = c % 3) :
    3 ∣ m :=
  dvd_of_step_residues_congruent (by omega) h hstep h3n

/-- Trajectories avoiding divisibility by `3` at a depth divisible by `3` cannot
have a constant step residue: two steps differ modulo `3`. -/
theorem avoid_three_mixed_step_residues {n m : ℕ} (h : ZeroAfter n m)
    (h3n : 3 ∣ n) (h3m : ¬ 3 ∣ m) :
    ∃ i < n, ∃ j < n, gpf (r^[i] m) % 3 ≠ gpf (r^[j] m) % 3 := by
  by_contra hcon
  push Not at hcon
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exfalso
      rw [h0, zeroAfter_zero_iff] at h
      exact h3m (h ▸ dvd_zero 3)
    · exact hpos
  have hall : ∀ j < n, gpf (r^[j] m) % 3 = gpf (r^[0] m) % 3 := by
    intro j hj
    by_contra hne
    exact absurd (hcon 0 hn1 j hj).symm (by simpa using hne)
  have hdvd : 3 ∣ m := dvd_three_of_step_residues_congruent h h3n hall
  exact h3m hdvd

/-- Along a `ZeroAfter n m` trajectory with `n ≥ 2`, no iterate before index `n`
equals `1`: for `j = 0` the value `m = 1` would terminate after exactly one step,
and for `j ≥ 1` the iterate is an image of `r`, which never takes the value `1`
(`r_ne_one`). -/
lemma iterate_ne_one {n m j : ℕ} (hn : 2 ≤ n) (h : ZeroAfter n m) (hj : j < n) :
    r^[j] m ≠ 1 := by
  intro h1
  rcases j with _ | j
  · have hm1 : m = 1 := h1
    have hz := h.2 1 (by omega)
    rw [Function.iterate_one, hm1] at hz
    exact hz r_one
  · have hs : r^[j + 1] m = r (r^[j] m) := Function.iterate_succ_apply' r j m
    exact r_ne_one _ (hs ▸ h1)

/-- If `3 ∣ n` but `3 ∤ m` and no step of the trajectory subtracts exactly `3`,
then both nonzero residues modulo `3` occur among the subtracted greatest prime
factors: there are indices `j, k < n` with `gpf (r^[j] m) % 3 = 1` and
`gpf (r^[k] m) % 3 = 2`. -/
theorem avoid_three_both_residues_of_no_three {n m : ℕ} (h : ZeroAfter n m)
    (h3n : 3 ∣ n) (h3m : ¬ 3 ∣ m) (hno3 : ∀ j < n, gpf (r^[j] m) ≠ 3) :
    (∃ j < n, gpf (r^[j] m) % 3 = 1) ∧ (∃ k < n, gpf (r^[k] m) % 3 = 2) := by
  have hn0 : n ≠ 0 := by
    intro h0
    rw [h0, zeroAfter_zero_iff] at h
    exact h3m (h ▸ dvd_zero 3)
  have hn3 : 3 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h3n
  have hres : ∀ j < n, gpf (r^[j] m) % 3 = 1 ∨ gpf (r^[j] m) % 3 = 2 := by
    intro j hj
    have hne0 : r^[j] m ≠ 0 := h.2 j hj
    have hne1 : r^[j] m ≠ 1 := iterate_ne_one (by omega) h hj
    have hge2 : 2 ≤ r^[j] m := by omega
    have hprime : (gpf (r^[j] m)).Prime := gpf_prime_of_two_le hge2
    have hne3 : gpf (r^[j] m) ≠ 3 := hno3 j hj
    have hmod3 : gpf (r^[j] m) % 3 ≠ 0 := by
      intro h0
      have hdvd : 3 ∣ gpf (r^[j] m) := Nat.dvd_of_mod_eq_zero h0
      rcases (Nat.dvd_prime hprime).mp hdvd with h1' | h2'
      · omega
      · exact hne3 h2'.symm
    omega
  have hdiff := avoid_three_mixed_step_residues h h3n h3m
  obtain ⟨i, hi, j, hj, hne⟩ := hdiff
  constructor
  · rcases hres i hi with h1 | h2
    · exact ⟨i, hi, h1⟩
    · rcases hres j hj with h1' | h2'
      · exact ⟨j, hj, h1'⟩
      · exact absurd (h2.trans h2'.symm) hne
  · rcases hres i hi with h1 | h2
    · rcases hres j hj with h1' | h2'
      · exact absurd (h1.trans h1'.symm) hne
      · exact ⟨j, hj, h2'⟩
    · exact ⟨i, hi, h2⟩

/-- Pure trajectory characterization: if `a(n) = p * n` with `p` prime and every
step of the trajectory subtracts exactly `p`, then `p` is the largest prime at
most `n`. The upper bound `p ≤ greatestPrimeAtMost n` follows from the pure
witness bound; conversely, iterating the pure steps down to cofactor
`greatestPrimeAtMost n` shows `greatestPrimeAtMost n` divides the value
`p * greatestPrimeAtMost n` of the corresponding iterate, whose greatest prime
factor is `p`, forcing `greatestPrimeAtMost n ≤ p`. -/
theorem pure_prime_eq_greatestPrimeAtMost {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (hleast : IsLeast {m | ZeroAfter n m} (p * n))
    (hstep : ∀ j < n, gpf (r^[j] (p * n)) = p) :
    p = greatestPrimeAtMost n := by
  have hle1 : p * n ≤ n * greatestPrimeAtMost n := isLeast_le_mul_greatestPrimeAtMost hn hleast
  have hn1 : 1 ≤ n := hn
  have hple : p ≤ greatestPrimeAtMost n := by
    have h : p * n ≤ greatestPrimeAtMost n * n := by rwa [mul_comm n] at hle1
    exact le_of_mul_le_mul_right h (by omega)
  have hn2 : 2 ≤ n := by
    rcases eq_or_lt_of_le hn with rfl | hlt
    · exfalso
      have hz : ZeroAfter 1 1 := zeroAfter_one_of_one
      have hle := hleast.2 hz
      have hp2 := hp.two_le
      nlinarith
    · exact hlt
  have hPprime : (greatestPrimeAtMost n).Prime := greatestPrimeAtMost_prime hn2
  have hPle : greatestPrimeAtMost n ≤ n := greatestPrimeAtMost_le hn2
  -- Iterate formula: `r^[k] (p * n) = p * (n - k)` for `k ≤ n`.
  have hiter : ∀ k, k ≤ n → r^[k] (p * n) = p * (n - k) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hkn : k < n := hk
      rw [Function.iterate_succ_apply', ih (by omega)]
      have hg : gpf (p * (n - k)) = p := by
        have := hstep k hkn
        rwa [ih (by omega)] at this
      unfold r
      rw [hg]
      have heq : p * (n - k) = p * (n - (k + 1)) + p := by
        have h1 : n - k = (n - (k + 1)) + 1 := by omega
        rw [h1, mul_add, mul_one]
      omega
  -- Take `k = n - q` where `q = greatestPrimeAtMost n`.
  set q := greatestPrimeAtMost n with hqdef
  have hq2 : 2 ≤ q := hPprime.two_le
  have hk : n - q ≤ n := by omega
  have hiterk : r^[n - q] (p * n) = p * q := by
    rw [hiter (n - q) hk]
    congr 1
    omega
  have hnqlt : n - q < n := by omega
  have hgpf : gpf (p * q) = p := by
    rw [← hiterk]
    exact hstep (n - q) hnqlt
  have hppos : 0 < p := hp.pos
  have hqmem : q ∈ (p * q).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hPprime, dvd_mul_left q p, by positivity⟩
  have hqle := le_gpf_of_mem_primeFactors hqmem
  rw [hgpf] at hqle
  exact le_antisymm hple hqle

/-- Pure-next-term divisibility by `3`: if `a(n) = p * n` is pure with `p` prime,
`a(n+1) = b` satisfies `p ≤ gpf b`, `3 ∣ n + 1`, and `n + 1` is `p`-smooth, then
`3 ∣ b` since `b = p * (n + 1)`. -/
theorem dvd_three_of_pure_extension {n p b : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (h : IsLeast {x | ZeroAfter n x} (p * n))
    (H : IsLeast {x | ZeroAfter (n + 1) x} b)
    (hpg : p ≤ gpf b) (h3 : 3 ∣ n + 1)
    (hsm : ∀ q ∈ (n + 1).primeFactors, q ≤ p) :
    3 ∣ b := by
  have hb : b = p * (n + 1) := isLeast_eq_prime_mul_succ hn hp h H hpg hsm
  rw [hb]
  exact dvd_mul_of_dvd_right h3 p

/-! ### Terminal-gpf bound, defect criterion, and two-phase step sums -/

/-- Terminal-gpf bound: since `gpf` is non-decreasing along the trajectory and the
last nonzero iterate carries the maximal step prime, every one of the `n` subtracted
greatest prime factors is at most `gpf (r^[n-1] m)`, so the step sum is bounded by
`n` times that terminal prime. -/
theorem stepSum_le_mul_terminal_gpf {n m : ℕ} (hn : 1 ≤ n) (h : ZeroAfter n m) :
    stepSum n m ≤ n * gpf (r^[n - 1] m) := by
  have hb : ∀ j ∈ Finset.range n, gpf (r^[j] m) ≤ gpf (r^[n - 1] m) := by
    intro j hj
    rw [Finset.mem_range] at hj
    exact gpf_mono_iterate h (by omega) (by omega)
  calc stepSum n m = (Finset.range n).sum (fun j => gpf (r^[j] m)) := rfl
    _ ≤ (Finset.range n).card • gpf (r^[n - 1] m) :=
        Finset.sum_le_card_nsmul _ _ _ hb
    _ = n * gpf (r^[n - 1] m) := by
      rw [Finset.card_range, nsmul_eq_mul, Nat.cast_id]

/-- Defect criterion: for `3 ∣ n`, divisibility of `m` by `3` is equivalent to
divisibility of the defect `n * gpf (r^[n-1] m) - m`. Indeed the terminal-gpf bound
shows the defect is a genuine natural subtraction, and in `ZMod 3` the term `n * q`
vanishes because `3 ∣ n`, so the defect reduces to `-m`. -/
theorem dvd_three_iff_defect {n m : ℕ} (hn : 1 ≤ n) (h : ZeroAfter n m) (h3n : 3 ∣ n) :
    3 ∣ m ↔ 3 ∣ (n * gpf (r^[n - 1] m) - m) := by
  have hle : stepSum n m ≤ n * gpf (r^[n - 1] m) := stepSum_le_mul_terminal_gpf hn h
  have hm_eq : m = stepSum n m := zeroAfter_eq_stepSum h
  have hlem : m ≤ n * gpf (r^[n - 1] m) := by omega
  have hcast : ((n * gpf (r^[n - 1] m) - m : ℕ) : ZMod 3) = -(m : ZMod 3) := by
    rw [Nat.cast_sub hlem]
    push_cast
    have hn0 : (n : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff n 3).mpr h3n
    rw [hn0, zero_mul, zero_sub]
  constructor
  · intro hdvd
    have hm0 : (m : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff m 3).mpr hdvd
    have hz : ((n * gpf (r^[n - 1] m) - m : ℕ) : ZMod 3) = 0 := by
      rw [hcast, hm0, neg_zero]
    exact (ZMod.natCast_eq_zero_iff _ 3).mp hz
  · intro hdvd
    have hd : ((n * gpf (r^[n - 1] m) - m : ℕ) : ZMod 3) = 0 :=
      (ZMod.natCast_eq_zero_iff (n * gpf (r^[n - 1] m) - m) 3).mpr hdvd
    rw [hcast] at hd
    have hm0 : (m : ZMod 3) = 0 := neg_eq_zero.mp hd
    exact (ZMod.natCast_eq_zero_iff m 3).mp hm0

/-- Corollary of the defect criterion: for `3 ∣ n`, if `3` divides the defect
`n * gpf (r^[n-1] m) - m` then `3 ∣ m`. -/
theorem dvd_three_of_defect {n m : ℕ} (hn : 1 ≤ n) (h : ZeroAfter n m) (h3n : 3 ∣ n)
    (hD : 3 ∣ (n * gpf (r^[n - 1] m) - m)) : 3 ∣ m :=
  (dvd_three_iff_defect hn h h3n).mpr hD

/-- Two-phase step sum: if the first `L0` steps of a trajectory subtract the prime
`p` and the remaining `L1` steps subtract the prime `q` (with `L0 + L1 = n`), then
the step sum — hence the starting value of any terminating trajectory — is exactly
`p * L0 + q * L1`. -/
theorem stepSum_two_phases {n m p q L0 L1 : ℕ} (hL : L0 + L1 = n)
    (h0 : ∀ j < L0, gpf (r^[j] m) = p)
    (h1 : ∀ j, L0 ≤ j → j < n → gpf (r^[j] m) = q) :
    stepSum n m = p * L0 + q * L1 := by
  subst hL
  rw [stepSum, Finset.sum_range_add]
  have hfst : (Finset.range L0).sum (fun j => gpf (r^[j] m)) = p * L0 := by
    have h := Finset.sum_eq_card_nsmul (s := Finset.range L0)
      (f := fun j => gpf (r^[j] m)) (b := p)
      (fun j hj => h0 j (Finset.mem_range.mp hj))
    rw [Finset.card_range, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm L0 p] at h
    exact h
  have hsnd : (Finset.range L1).sum (fun i => gpf (r^[L0 + i] m)) = q * L1 := by
    have h := Finset.sum_eq_card_nsmul (s := Finset.range L1)
      (f := fun i => gpf (r^[L0 + i] m)) (b := q)
      (fun i hi => h1 (L0 + i) (Nat.le_add_right _ _) (by
        have hlt := Finset.mem_range.mp hi
        omega))
    rw [Finset.card_range, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm L1 q] at h
    exact h
  rw [hfst, hsnd]

/-- Sharp two-phase divisibility criterion: for a two-phase record
`m = p * L0 + q * L1` with `L0 + L1 = n` and `3 ∣ n`, divisibility `3 ∣ m` holds
exactly when the phase primes share a residue mod `3` or `3 ∣ L0`. Since `3 ∣ n`
forces `L1 ≡ -L0 (mod 3)`, one has `m ≡ (p - q) * L0` in `ZMod 3`, which vanishes
iff one of the factors vanishes. -/
theorem dvd_three_iff_two_phase {n m p q L0 L1 : ℕ} (h3n : 3 ∣ n)
    (hL : L0 + L1 = n) (hm : m = p * L0 + q * L1) :
    3 ∣ m ↔ q % 3 = p % 3 ∨ 3 ∣ L0 := by
  have hn0 : (n : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff n 3).mpr h3n
  have hL1 : (L1 : ZMod 3) = -(L0 : ZMod 3) := by
    have hcast : ((L0 + L1 : ℕ) : ZMod 3) = 0 := by
      rw [hL]
      exact hn0
    push_cast at hcast
    have hcomm : (L0 : ZMod 3) + (L1 : ZMod 3) = (L1 : ZMod 3) + (L0 : ZMod 3) :=
      add_comm _ _
    rw [hcomm] at hcast
    exact eq_neg_of_add_eq_zero_left hcast
  have hmz : (m : ZMod 3) = ((p : ZMod 3) - (q : ZMod 3)) * (L0 : ZMod 3) := by
    rw [hm]
    push_cast
    rw [hL1]
    ring
  constructor
  · intro hdvd
    have hz : (m : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff m 3).mpr hdvd
    rw [hmz] at hz
    rcases mul_eq_zero.mp hz with hpq | hl0
    · left
      have hpq' : (p : ZMod 3) = (q : ZMod 3) := sub_eq_zero.mp hpq
      rw [ZMod.natCast_eq_natCast_iff] at hpq'
      exact hpq'.symm
    · right
      exact (ZMod.natCast_eq_zero_iff L0 3).mp hl0
  · intro h
    rcases h with hpq | hl0
    · have hpq' : (p : ZMod 3) = (q : ZMod 3) := by
        rw [ZMod.natCast_eq_natCast_iff]
        exact hpq.symm
      have hz : (m : ZMod 3) = 0 := by
        rw [hmz, sub_eq_zero.mpr hpq', zero_mul]
      exact (ZMod.natCast_eq_zero_iff m 3).mp hz
    · have hl0' : (L0 : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff L0 3).mpr hl0
      have hz : (m : ZMod 3) = 0 := by
        rw [hmz, hl0', mul_zero]
      exact (ZMod.natCast_eq_zero_iff m 3).mp hz

/-- Length-multiple criterion for two phases: if both phase lengths are divisible
by `3`, then `m = p * L0 + q * L1` is divisible by `3` termwise. -/
theorem dvd_three_of_two_phase_lengths {m p q L0 L1 : ℕ}
    (h0 : 3 ∣ L0) (h1 : 3 ∣ L1) (hm : m = p * L0 + q * L1) : 3 ∣ m := by
  rw [hm]
  exact Nat.dvd_add (dvd_mul_of_dvd_right h0 p) (dvd_mul_of_dvd_right h1 q)

/-! ### General multi-phase algebra -/

/-- General multi-phase length-divisibility criterion: in a weighted sum of
phase contributions, if `d` divides every phase length, then `d` divides the
whole contribution. This is independent of ordering or primality of the phase
primes. -/
theorem dvd_of_phase_lengths {d : ℕ} {ι : Type*} (s : Finset ι)
    (p L : ι → ℕ) (hL : ∀ i ∈ s, d ∣ L i) :
    d ∣ s.sum (fun i => p i * L i) := by
  classical
  apply Finset.dvd_sum
  intro i hi
  exact dvd_mul_of_dvd_right (hL i hi) (p i)

/-- Exact multi-phase weighted mod-`3` criterion: if the step sum is represented
as a finite sum of phase contributions `pᵢ * Lᵢ`, then divisibility of `m` by `3`
is exactly vanishing modulo `3` of the weighted residue sum
`∑ ((pᵢ % 3) * (Lᵢ % 3) % 3)`. The condition is algebraic: it needs no constancy or
ordering assumptions on the phases. -/
theorem dvd_three_iff_phase_weighted_sum {ι : Type*} (s : Finset ι)
    (p L : ι → ℕ) {m : ℕ} (hm : m = s.sum (fun i => p i * L i)) :
    3 ∣ m ↔ (s.sum (fun i => (p i % 3) * (L i % 3) % 3)) % 3 = 0 := by
  have hcongr : s.sum (fun i => p i * L i) % 3 =
      (s.sum (fun i => (p i % 3) * (L i % 3) % 3)) % 3 := by
    calc s.sum (fun i => p i * L i) % 3
        = (s.sum (fun i => (p i * L i) % 3)) % 3 := Finset.sum_nat_mod s 3 _
    _ = (s.sum (fun i => (p i % 3) * (L i % 3) % 3)) % 3 := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact Nat.mul_mod (p i) (L i) 3
  rw [← Nat.dvd_iff_mod_eq_zero, hm, Nat.dvd_iff_mod_eq_zero, hcongr,
    Nat.dvd_iff_mod_eq_zero]

/-! ### Generalized two-phase prime ladder -/

/-- Generalized two-phase ladder witness: primes `p`, `P` with `p < P`, positive
`t, L` with `p ∣ t`, and writing `c = P * (t / p)`, if every cofactor `c + i` for
`1 ≤ i ≤ L` is `p`-smooth and every `1 ≤ j ≤ t` has all prime factors `≤ P`
(automatic when `t ≤ P`), then `m = p * L + P * t` reaches `0` after exactly
`L + t` steps: `L` initial steps subtracting `p` descend the cofactor onto
`P * t`, and the remaining `t` terminal steps subtract `P`. This strictly
generalizes `zeroAfter_of_smooth_cofactors`, which is the case `t = p`. -/
theorem zeroAfter_two_phase_ladder {p P t L : ℕ} (hp : p.Prime) (hP : P.Prime)
    (_hpP : p < P) (ht : 1 ≤ t) (_hL : 1 ≤ L) (hpdt : p ∣ t)
    (hsm : ∀ i, 1 ≤ i → i ≤ L → ∀ q' ∈ (P * (t / p) + i).primeFactors, q' ≤ p)
    (hterm : ∀ j, 1 ≤ j → j ≤ t → ∀ q' ∈ j.primeFactors, q' ≤ P) :
    ZeroAfter (L + t) (p * L + P * t) := by
  set c := P * (t / p) with hcdef
  have h1 : p * (t / p) = t := Nat.mul_div_cancel' hpdt
  have hpc : p * c = P * t := by
    calc p * c = P * (p * (t / p)) := by rw [hcdef]; ring
    _ = P * t := by rw [h1]
  have hstart : p * (c + L) = p * L + P * t := by
    rw [mul_add, ← hpc]
    ring
  have hiter : ∀ k, k ≤ L → r^[k] (p * (c + L)) = p * (c + L - k) :=
    iterate_prime_mul_smooth hp L hsm
  have hiterL : r^[L] (p * (c + L)) = p * c := by
    have h := hiter L (le_refl L)
    rw [Nat.add_sub_cancel] at h
    exact h
  have hne : ∀ j < L, r^[j] (p * (c + L)) ≠ 0 := by
    intro j hj
    rw [hiter j (Nat.le_of_lt hj)]
    have hcpos : 0 < c :=
      Nat.mul_pos hP.pos (Nat.div_pos (Nat.le_of_dvd ht hpdt) hp.pos)
    have hpos3 : 0 < c + L - j := by omega
    exact Nat.mul_ne_zero hp.ne_zero hpos3.ne'
  have hphase2 : ZeroAfter t (p * c) := by
    rw [hpc]
    exact zeroAfter_prime_mul hP ht hterm
  rw [← hstart]
  exact zeroAfter_add hiterL hne hphase2

/-- Special case of the two-phase ladder with automatic terminal smoothness:
when `t ≤ P` every `j ≤ t` is trivially `P`-smooth. -/
theorem zeroAfter_two_phase_ladder_of_le {p P t L : ℕ} (hp : p.Prime) (hP : P.Prime)
    (hpP : p < P) (ht : 1 ≤ t) (htP : t ≤ P) (hL : 1 ≤ L) (hpdt : p ∣ t)
    (hsm : ∀ i, 1 ≤ i → i ≤ L → ∀ q' ∈ (P * (t / p) + i).primeFactors, q' ≤ p) :
    ZeroAfter (L + t) (p * L + P * t) := by
  apply zeroAfter_two_phase_ladder hp hP hpP ht hL hpdt hsm
  intro j hj1 hj2 q' hq'
  have hd := Nat.dvd_of_mem_primeFactors hq'
  have hle : q' ≤ j := Nat.le_of_dvd hj1 hd
  omega

/-- Pure-witness obstruction by a two-phase ladder: if the ladder hypotheses hold
at depth `n = L + t` with terminal prime `P`, then every least witness satisfies
`a(n) < n * P`, since the ladder value `p * L + P * t` is strictly smaller than
`n * P = P * L + P * t` by `(P - p) * L > 0`. -/
theorem isLeast_lt_two_phase_ladder {p P t L n m₀ : ℕ} (hp : p.Prime) (hP : P.Prime)
    (hpP : p < P) (ht : 1 ≤ t) (hL : 1 ≤ L) (hpdt : p ∣ t) (hn : n = L + t)
    (hsm : ∀ i, 1 ≤ i → i ≤ L → ∀ q' ∈ (P * (t / p) + i).primeFactors, q' ≤ p)
    (hterm : ∀ j, 1 ≤ j → j ≤ t → ∀ q' ∈ j.primeFactors, q' ≤ P)
    (hm : IsLeast {m | ZeroAfter n m} m₀) :
    m₀ < n * P := by
  subst hn
  have hz : ZeroAfter (L + t) (p * L + P * t) :=
    zeroAfter_two_phase_ladder hp hP hpP ht hL hpdt hsm hterm
  have hle : m₀ ≤ p * L + P * t := hm.2 hz
  have hlt : p * L + P * t < (L + t) * P := by
    have he : (L + t) * P = P * L + P * t := by ring
    rw [he]
    have h2 : p * L < P * L := Nat.mul_lt_mul_of_pos_right hpP hL
    omega
  omega

/-! ### Sylvester–Schur theorem (full form)

The full Sylvester–Schur theorem — for `n ≥ 2k`, the binomial coefficient
`n.choose k` has a prime divisor exceeding `k` — is formalized here from scratch
(the `Sylvester` subnamespace is adapted from FormalBook Chapter 3, Sylvester.lean,
Copyright 2022 Moritz Firsching, AItoBit, Apache 2.0). Small cases `n < 4096` are
dispatched by a kernel-checked finite computation (`decide +kernel`, no
`native_decide`); large `n` use the Erdős prime-factorization estimates
`choose n k ≤ n^{π(√n)} · 4^{min k (n/3)}` against elementary lower bounds.
The consequence for smooth blocks is `smooth_interval_prime_gt_length`: if
`c + 1, …, c + L` are all `p`-smooth and `c ≥ L`, then `L < p`. -/

namespace Sylvester

open Nat Finset

/-- The number of primes `≤ x`. -/
def numPrimes (x : ℕ) : ℕ := #{p ∈ range (x + 1) | p.Prime}

/-- A prime `p > k` with a multiple among `n - k + 1, …, n` divides `choose n k`. -/
theorem prime_dvd_choose_of_mod_lt {n k p : ℕ} (hp : p.Prime) (hkp : k < p)
    (hmod : n % p < k) : p ∣ choose n k := by
  have h1 : p ∣ n.descFactorial k := by
    rw [descFactorial_eq_prod_range]
    exact (Nat.dvd_sub_mod n).trans (dvd_prod_of_mem _ (mem_range.mpr hmod))
  rw [descFactorial_eq_factorial_mul_choose] at h1
  rcases (Nat.Prime.dvd_mul hp).mp h1 with h | h
  · exact absurd h (by rw [hp.dvd_factorial]; omega)
  · exact h

/-! ### The finite check

For `n < 4096` we verify by a computation (checked by the kernel) that for every `1 ≤ k ≤ n / 2`
there is a prime `p > k` with `n % p < k`, i.e. a prime `p > k` having a multiple among
`n - k + 1, …, n`. -/

/-- Trial division primality test (only used for numbers `< 65 ^ 2`). -/
def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && decide (p < 4225) &&
    (List.range' 2 63).all fun d => decide (p < d * d) || p % d != 0

/-- The primes below `4096`. -/
def primesBelow4096 : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
  97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
  193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293,
  307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
  421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541,
  547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653,
  659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
  797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919,
  929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033,
  1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129,
  1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249,
  1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367,
  1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481,
  1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579,
  1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693,
  1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801,
  1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931,
  1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039,
  2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143,
  2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281,
  2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383,
  2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521,
  2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657,
  2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731,
  2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851,
  2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971,
  2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119,
  3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253,
  3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361,
  3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499,
  3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607,
  3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719,
  3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851,
  3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967,
  3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093
  ]

/-- Search for a prime `p > k` with `n % p < k` in `primesBelow4096`. -/
def witness (n k : ℕ) : Bool :=
  primesBelow4096.any fun p => decide (k < p) && decide (n % p < k)

/-- For `q ≤ n < q'` the prime `q` itself works for `k > n - q`; the remaining `k` are checked. -/
def blockOK (q q' : ℕ) : Bool :=
  (List.range' q (q' - q)).all fun n =>
    (List.range' 1 (n - q)).all fun k => decide (n < 2 * k) || witness n k

/-- Run `blockOK` on all consecutive pairs of a list, checking that the lower ends are prime. -/
def checkAll : List ℕ → Bool
  | [] => true
  | [_] => true
  | q :: q' :: rest => isPrimeB q && blockOK q q' && checkAll (q' :: rest)

set_option maxRecDepth 100000 in
theorem primes_ok : primesBelow4096.all isPrimeB = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem check_ok : checkAll (primesBelow4096 ++ [4096]) = true := by decide +kernel

theorem isPrimeB_sound (p : ℕ) (h : isPrimeB p = true) : p.Prime := by
  unfold isPrimeB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h2, h4225⟩, hd⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm hms hmd => ?_⟩
  have hmm : m * m ≤ p := Nat.le_sqrt.mp hms
  have hm65 : m < 65 := by nlinarith
  rcases hd m ⟨hm, by omega⟩ with h | h
  · omega
  · exact h (Nat.mod_eq_zero_of_dvd hmd)

theorem witness_sound (n k : ℕ) (h : witness n k = true) :
    ∃ p, p.Prime ∧ k < p ∧ n % p < k := by
  unfold witness at h
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨p, hp, h1, h2⟩ := h
  have hall := primes_ok
  rw [List.all_eq_true] at hall
  exact ⟨p, isPrimeB_sound p (hall p hp), h1, h2⟩

theorem blockOK_sound (q q' n k : ℕ) (hq : q.Prime) (hb : blockOK q q' = true) (hqn : q ≤ n)
    (hnq : n < q') (hk : 0 < k) (h2k : 2 * k ≤ n) : ∃ p, p.Prime ∧ k < p ∧ n % p < k := by
  rcases le_or_gt k (n - q) with hkq | hkq
  · unfold blockOK at hb
    simp only [List.all_eq_true, List.mem_range'_1, Bool.or_eq_true, decide_eq_true_eq] at hb
    rcases hb n ⟨hqn, by omega⟩ k ⟨hk, by omega⟩ with h | h
    · omega
    · exact witness_sound n k h
  · refine ⟨q, hq, by omega, ?_⟩
    rw [Nat.mod_eq_sub_mod hqn, Nat.mod_eq_of_lt (by omega)]
    omega

theorem checkAll_sound : ∀ (L : List ℕ) (hL : L ≠ []), checkAll L = true →
    ∀ n, L.head hL ≤ n → n < L.getLast hL →
    ∀ k, 0 < k → 2 * k ≤ n → ∃ p, p.Prime ∧ k < p ∧ n % p < k := by
  intro L
  induction L with
  | nil => intro hL; exact absurd rfl hL
  | cons a l ih =>
    intro _ hc n han hnl k hk h2k
    cases l with
    | nil => simp at han hnl; omega
    | cons b rest =>
      simp only [checkAll, Bool.and_eq_true] at hc
      obtain ⟨⟨hpa, hab⟩, hrest⟩ := hc
      rw [List.getLast_cons_cons] at hnl
      rcases lt_or_ge n b with hnb | hnb
      · exact blockOK_sound a b n k (isPrimeB_sound a hpa) hab han hnb hk h2k
      · exact ih (List.cons_ne_nil _ _) hrest n hnb hnl k hk h2k

theorem small_n (n : ℕ) (hn : n < 4096) (k : ℕ) (hk : 0 < k) (h2k : 2 * k ≤ n) :
    ∃ p, p.Prime ∧ k < p ∧ n % p < k := by
  have hL : primesBelow4096 ++ [4096] ≠ [] := by simp
  have hhead : (primesBelow4096 ++ [4096]).head hL = 2 := rfl
  have hlast : (primesBelow4096 ++ [4096]).getLast hL = 4096 := List.getLast_append_singleton _
  have h2 : 2 ≤ n := by omega
  exact checkAll_sound _ hL check_ok n (hhead.trans_le h2) (hn.trans_eq hlast.symm) k hk h2k

/-! ### Upper bounds when all prime factors are small -/

theorem choose_eq_prod_small (n k T : ℕ) (hkn : k ≤ n) (hTn : T ≤ n)
    (hT : ∀ p, p.Prime → p ∣ choose n k → p ≤ T) :
    choose n k = ∏ p ∈ range (T + 1) with p.Prime, p ^ (choose n k).factorization p := by
  conv_lhs => rw [← prod_pow_factorization_choose n k hkn]
  symm
  apply prod_subset
  · intro p hp; simp only [mem_filter, mem_range] at hp ⊢; omega
  · intro p _ hp
    simp only [mem_filter, mem_range, not_and] at hp
    by_cases hpp : p.Prime
    · have : (choose n k).factorization p = 0 := by
        by_contra h0
        have := hT p hpp (Nat.dvd_of_factorization_pos h0)
        exact absurd hpp (hp (by omega))
      simp [this]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hpp]

theorem choose_le_pow_numPrimes (n k : ℕ) (hkn : k ≤ n)
    (hsmooth : ∀ p, p.Prime → p ∣ choose n k → p ≤ k) :
    choose n k ≤ n ^ numPrimes k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : k = 0 := by omega
    subst this; decide
  rw [choose_eq_prod_small n k k hkn hkn hsmooth]
  apply prod_le_pow_card
  intro p _
  exact pow_factorization_choose_le hn

theorem choose_le_of_smooth (n k : ℕ) (hn : 9 ≤ n) (hkn : 2 * k ≤ n)
    (hsmooth : ∀ p, p.Prime → p ∣ choose n k → p ≤ k) :
    choose n k ≤ n ^ numPrimes (sqrt n) * 4 ^ min k (n / 3) := by
  have hT : ∀ p, p.Prime → p ∣ choose n k → p ≤ min k (n / 3) := by
    intro p hp hd
    have hpk := hsmooth p hp hd
    by_contra hlt
    have h3 : n < 3 * p := by omega
    have := factorization_choose_of_lt_three_mul (n := n) (k := k) (p := p) (by omega) hpk
      (by omega) h3
    have hpos : 0 < (choose n k).factorization p :=
      hp.factorization_pos_of_dvd (choose_pos (by omega)).ne' hd
    omega
  rw [choose_eq_prod_small n k (min k (n / 3)) (by omega) (by omega) hT]
  set S := {p ∈ range (min k (n / 3) + 1) | p.Prime}
  set f := fun p => p ^ (choose n k).factorization p
  rw [← prod_filter_mul_prod_filter_not S (· ≤ sqrt n)]
  apply Nat.mul_le_mul
  · refine (prod_le_pow_card _ _ n fun p _ => pow_factorization_choose_le (by omega)).trans ?_
    apply Nat.pow_le_pow_right (by omega)
    apply card_le_card
    intro p hp
    simp only [S, mem_filter, mem_range] at hp ⊢
    exact ⟨by omega, hp.1.2⟩
  · refine le_trans ?_ (primorial_le_four_pow (min k (n / 3)))
    refine (prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => (?_ : f p ≤ p)).trans ?_
    · simp only [S, mem_filter, mem_range, not_le] at hp
      refine (Nat.pow_le_pow_right hp.1.2.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (sqrt_lt'.mp hp.2)
    refine prod_le_prod_of_subset_of_one_le (filter_subset _ _) (fun _ _ => Nat.zero_le _) ?_
    intro p hp _
    simp only [mem_filter] at hp
    exact hp.2.one_lt.le

/-! ### Lower bounds -/

theorem pow_le_pow_mul_choose (n k : ℕ) (hkn : k ≤ n) : n ^ k ≤ k ^ k * choose n k := by
  have h1 : k ! * choose n k = ∏ i ∈ range k, (n - i) := by
    rw [← descFactorial_eq_factorial_mul_choose, descFactorial_eq_prod_range]
  have h2 : k ! = ∏ i ∈ range k, (k - i) := by
    rw [factorial_eq_prod_range_add_one, ← prod_range_reflect]
    apply prod_congr rfl; intro i hi; simp at hi; omega
  have h3 : n ^ k * k ! ≤ k ^ k * (k ! * choose n k) := by
    have en : n ^ k = ∏ _i ∈ range k, n := by simp
    have ek : k ^ k = ∏ _i ∈ range k, k := by simp
    rw [h1, h2, en, ek, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_; intro i hi; simp at hi
    have : n * (k - i) ≤ k * (n - i) := by
      rw [Nat.mul_sub, Nat.mul_sub]
      have : k * i ≤ n * i := Nat.mul_le_mul_right _ hkn
      have : n * i ≤ n * k := Nat.mul_le_mul_left _ hi.le
      rw [mul_comm k n]; omega
    exact this
  have hpos : 0 < k ! := factorial_pos k
  have : n ^ k * k ! ≤ (k ^ k * choose n k) * k ! := by linarith [h3]
  exact Nat.le_of_mul_le_mul_right this hpos

theorem choose_mono_half (n a : ℕ) :
    ∀ b, a ≤ b → b ≤ n / 2 → choose n a ≤ choose n b := by
  intro b hab hb
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem four_mul_choose_le_succ (n j : ℕ) (h : 5 * j + 4 ≤ n) :
    4 * choose n j ≤ choose n (j + 1) := by
  have e := Nat.choose_succ_right_eq n j
  have : 4 * choose n j * (j + 1) ≤ choose n (j + 1) * (j + 1) := by
    rw [e]; have : 4 * (j + 1) ≤ n - j := by omega
    nlinarith
  exact Nat.le_of_mul_le_mul_right this (by omega)

theorem choose_succ_le_four_mul (n j : ℕ) (h : n ≤ 5 * j + 4) :
    choose n (j + 1) ≤ 4 * choose n j := by
  have e := Nat.choose_succ_right_eq n j
  have : choose n (j + 1) * (j + 1) ≤ 4 * choose n j * (j + 1) := by
    rw [e]; have : n - j ≤ 4 * (j + 1) := by omega
    nlinarith
  exact Nat.le_of_mul_le_mul_right this (by omega)

theorem four_pow_mul_choose_le (n K : ℕ) : ∀ k, K ≤ k → 5 * k ≤ n + 1 →
    4 ^ (k - K) * choose n K ≤ choose n k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => intro _; simp
  | succ k hk ih =>
    intro h5
    have := ih (by omega)
    have h4 := four_mul_choose_le_succ n k (by omega)
    rw [show k + 1 - K = (k - K) + 1 by omega, pow_succ]
    nlinarith

theorem choose_le_four_pow_mul (n k : ℕ) (hk : n ≤ 5 * k + 4) : ∀ m, k ≤ m →
    choose n m ≤ 4 ^ (m - k) * choose n k := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h4 := choose_succ_le_four_mul n m (by omega)
    rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ]
    nlinarith

theorem six_pow_le_choose (m : ℕ) (hm : 20 ≤ m) : 6 ^ m ≤ choose (3 * m) m := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
    norm_num [Nat.factorial]
  | succ m hm ih =>
    have e1 := Nat.choose_mul_succ_eq (3 * m) m
    have e2 := Nat.choose_mul_succ_eq (3 * m + 1) m
    have e3 := Nat.add_one_mul_choose_eq (3 * m + 2) m
    rw [show 3 * m + 1 - m = 2 * m + 1 by omega] at e1
    rw [show 3 * m + 1 + 1 - m = 2 * m + 2 by omega, show 3 * m + 1 + 1 = 3 * m + 2 by ring] at e2
    rw [show 3 * (m + 1) = 3 * m + 2 + 1 by ring, pow_succ]
    have eD : choose (3 * m + 2 + 1) (m + 1) * ((m + 1) * (2 * m + 2) * (2 * m + 1)) =
        choose (3 * m) m * ((3 * m + 1) * (3 * m + 2) * (3 * m + 3)) := by
      calc choose (3 * m + 2 + 1) (m + 1) * ((m + 1) * (2 * m + 2) * (2 * m + 1))
          = (choose (3 * m + 2 + 1) (m + 1) * (m + 1)) * (2 * m + 2) * (2 * m + 1) := by ring
        _ = (3 * m + 2 + 1) * (choose (3 * m + 2) m * (2 * m + 2)) * (2 * m + 1) := by
            rw [← e3]; ring
        _ = (3 * m + 2 + 1) * (3 * m + 2) * (choose (3 * m + 1) m * (2 * m + 1)) := by
            rw [← e2]; ring
        _ = _ := by rw [← e1]; ring
    have hpoly : 6 * ((m + 1) * (2 * m + 2) * (2 * m + 1)) ≤
        (3 * m + 1) * (3 * m + 2) * (3 * m + 3) := by
      have h1 : 20 * (m * m) ≤ m * (m * m) := Nat.mul_le_mul_right _ hm
      nlinarith
    have key : 6 * choose (3 * m) m * ((m + 1) * (2 * m + 2) * (2 * m + 1)) ≤
        choose (3 * m + 2 + 1) (m + 1) * ((m + 1) * (2 * m + 2) * (2 * m + 1)) := by
      calc 6 * choose (3 * m) m * ((m + 1) * (2 * m + 2) * (2 * m + 1))
          = choose (3 * m) m * (6 * ((m + 1) * (2 * m + 2) * (2 * m + 1))) := by ring
        _ ≤ choose (3 * m) m * ((3 * m + 1) * (3 * m + 2) * (3 * m + 3)) :=
            Nat.mul_le_mul_left _ hpoly
        _ = _ := eD.symm
    have := Nat.le_of_mul_le_mul_right key (by positivity)
    nlinarith

/-! ### Counting primes -/

theorem numPrimes_eq (x : ℕ) : numPrimes x = primeCounting' (x + 1) := by
  rw [numPrimes, primeCounting', count_eq_card_filter_range]

theorem numPrimes_le (x : ℕ) : 3 * numPrimes x ≤ x + 12 := by
  rcases lt_or_ge x 6 with hx | hx
  · interval_cases x <;> decide
  · have h := primeCounting'_add_le (a := 6) (k := 7) (by norm_num) (by norm_num) (x - 6)
    have ht : Nat.totient 6 = 2 := by decide
    have h7 : primeCounting' 7 = 3 := by decide
    rw [ht, h7, show 7 + (x - 6) = x + 1 by omega] at h
    rw [numPrimes_eq]
    omega

theorem numPrimes_le_self (x : ℕ) : numPrimes x ≤ x := by
  unfold numPrimes
  calc #{p ∈ range (x + 1) | p.Prime} ≤ #(Ioc 0 x) := by
        apply card_le_card; intro p hp
        simp only [mem_filter, mem_range, mem_Ioc] at hp ⊢
        exact ⟨hp.2.pos, by omega⟩
    _ = x := by simp

/-! ### Numerical inequalities -/

theorem small_table : ∀ k < 64, 0 < k → k ^ k < 4096 ^ (k - numPrimes k) := by
  decide +kernel

theorem regimeA (n k : ℕ) (hn : 4096 ≤ n) (hk : 0 < k) (hkn : k * k ≤ 4 * n) :
    k ^ k < n ^ (k - numPrimes k) := by
  rcases lt_or_ge k 64 with hk2 | hk2
  · exact (small_table k hk2 hk).trans_le (Nat.pow_le_pow_left hn _)
  · set d := k - numPrimes k with hd
    have h3 := numPrimes_le k
    have hle := numPrimes_le_self k
    have hd3 : 3 * d + 12 ≥ 2 * k := by omega
    have h1 : k ^ (2 * d) ≤ 4 ^ d * n ^ d := by
      rw [pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left (by nlinarith) _
    have h2 : 4 ^ d < k ^ (2 * d - k) := by
      calc 4 ^ d = 2 ^ (2 * d) := by rw [pow_mul]; norm_num
        _ < 2 ^ (6 * (2 * d - k)) := Nat.pow_lt_pow_right (by norm_num) (by omega)
        _ = 64 ^ (2 * d - k) := by rw [pow_mul]; norm_num
        _ ≤ k ^ (2 * d - k) := Nat.pow_le_pow_left hk2 _
    have e : k ^ (2 * d) = k ^ k * k ^ (2 * d - k) := by
      rw [← pow_add]; congr 1; omega
    have hkk : 0 < k ^ k := by positivity
    have : 4 ^ d * k ^ k < 4 ^ d * n ^ d := by
      calc 4 ^ d * k ^ k < k ^ (2 * d - k) * k ^ k := Nat.mul_lt_mul_of_pos_right h2 hkk
        _ = k ^ (2 * d) := by rw [e]; ring
        _ ≤ _ := h1
    exact Nat.lt_of_mul_lt_mul_left this

theorem ineqE1 (n : ℕ) (hn : 4096 ≤ n) :
    4 ^ (2 * sqrt n) * n ^ numPrimes (sqrt n) < choose n (2 * sqrt n) := by
  set s := sqrt n with hs_def
  set e := numPrimes s
  have hs : 64 ≤ s := by rw [hs_def, Nat.le_sqrt]; omega
  have hsq : s * s ≤ n := Nat.sqrt_le n
  have hsq' : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
  have he := numPrimes_le s
  have h14 : 14 * e < 6 * s := by omega
  have hlow := pow_le_pow_mul_choose n (2 * s) (by nlinarith)
  have hn1 : s ^ (4 * s) ≤ n ^ (2 * s) := by
    rw [show 4 * s = 2 * (2 * s) by ring, pow_mul, sq]
    exact Nat.pow_le_pow_left hsq _
  have hn2 : n ^ e ≤ 4 ^ e * s ^ (2 * e) := by
    rw [pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith) _
  have h2 : 2 ^ (6 * s + 2 * e) < s ^ (2 * s - 2 * e) := by
    calc 2 ^ (6 * s + 2 * e) < 2 ^ (6 * (2 * s - 2 * e)) :=
          Nat.pow_lt_pow_right (by norm_num) (by omega)
      _ = 64 ^ (2 * s - 2 * e) := by rw [pow_mul]; norm_num
      _ ≤ s ^ (2 * s - 2 * e) := Nat.pow_le_pow_left hs _
  have key : 4 ^ (2 * s) * n ^ e * (2 * s) ^ (2 * s) < (2 * s) ^ (2 * s) * choose n (2 * s) := by
    calc 4 ^ (2 * s) * n ^ e * (2 * s) ^ (2 * s)
        ≤ 4 ^ (2 * s) * (4 ^ e * s ^ (2 * e)) * (2 * s) ^ (2 * s) := by gcongr
      _ = 2 ^ (6 * s + 2 * e) * s ^ (2 * s + 2 * e) := by
          have h1 : (4:ℕ) ^ (2 * s) = 2 ^ (4 * s) := by
            rw [show (4:ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
          have h2 : (4:ℕ) ^ e = 2 ^ (2 * e) := by
            rw [show (4:ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
          rw [h1, h2, mul_pow, pow_add, pow_add, show 6 * s = 4 * s + 2 * s by ring, pow_add]
          ring
      _ < s ^ (2 * s - 2 * e) * s ^ (2 * s + 2 * e) :=
          Nat.mul_lt_mul_of_pos_right h2 (by positivity)
      _ = s ^ (4 * s) := by rw [← pow_add]; congr 1; omega
      _ ≤ n ^ (2 * s) := hn1
      _ ≤ _ := hlow
  rw [mul_comm ((2 * s) ^ (2 * s))] at key
  exact Nat.lt_of_mul_lt_mul_right key

theorem ineqE2 (n : ℕ) (hn : 4096 ≤ n) :
    4 ^ (n / 3) * n ^ numPrimes (sqrt n) < choose n (n / 3) := by
  set s := sqrt n with hs_def
  set e := numPrimes s
  set m := n / 3 with hm_def
  have hs : 64 ≤ s := by rw [hs_def, Nat.le_sqrt]; omega
  have hsq : s * s ≤ n := Nat.sqrt_le n
  have hsq' : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
  have he := numPrimes_le s
  set u := s / 8 with hu
  have hu8 : 8 ≤ u := by omega
  have hsu : s + 1 ≤ 2 ^ (u + 3) := by
    have := Nat.lt_two_pow_self (n := u)
    rw [pow_add]; omega
  have hn2 : n ^ e ≤ 2 ^ ((2 * u + 6) * e) := by
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    calc n ≤ (s + 1) * (s + 1) := hsq'.le
      _ ≤ 2 ^ (u + 3) * 2 ^ (u + 3) := Nat.mul_le_mul hsu hsu
      _ = 2 ^ (2 * u + 6) := by rw [← pow_add]; ring_nf
  have hexp : (2 * u + 6) * e + 1 < m / 2 := by
    have h1 : (2 * u + 6) * (3 * e) ≤ (2 * u + 6) * (8 * u + 19) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : (8 * u) * (8 * u) ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
    have h3 : 3 * m + 2 ≥ n := by omega
    have h4 : 2 * (m / 2) + 1 ≥ m := by omega
    nlinarith
  have hlow : 6 ^ m ≤ choose n m :=
    (six_pow_le_choose m (by omega)).trans (Nat.choose_le_choose _ (by omega))
  have h3m : 2 ^ (3 * (m / 2)) ≤ 3 ^ m := by
    calc 2 ^ (3 * (m / 2)) = 8 ^ (m / 2) := by rw [pow_mul]; norm_num
      _ ≤ 9 ^ (m / 2) := Nat.pow_le_pow_left (by norm_num) _
      _ = 3 ^ (2 * (m / 2)) := by rw [pow_mul]; norm_num
      _ ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2m : 2 ^ m * n ^ e < 3 ^ m := by
    calc 2 ^ m * n ^ e ≤ 2 ^ m * 2 ^ ((2 * u + 6) * e) := Nat.mul_le_mul_left _ hn2
      _ = 2 ^ (m + (2 * u + 6) * e) := by rw [← pow_add]
      _ < 2 ^ (3 * (m / 2)) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      _ ≤ 3 ^ m := h3m
  calc 4 ^ m * n ^ e = 2 ^ m * (2 ^ m * n ^ e) := by
        rw [show (4:ℕ) = 2 * 2 by norm_num, mul_pow]; ring
    _ < 2 ^ m * 3 ^ m := Nat.mul_lt_mul_of_pos_left h2m (by positivity)
    _ = 6 ^ m := by rw [← mul_pow]; norm_num
    _ ≤ _ := hlow

/-! ### Sylvester's theorem -/

theorem exists_prime_gt_dvd_choose (k n : ℕ) (h : 2 * k ≤ n) (hk : 0 < k) :
    ∃ p, k < p ∧ p.Prime ∧ p ∣ choose n k := by
  by_contra hcon
  push Not at hcon
  have hsmooth : ∀ p, p.Prime → p ∣ choose n k → p ≤ k := fun p hp hd => by
    by_contra hlt
    exact hcon p (by omega) hp hd
  rcases lt_or_ge n 4096 with hn | hn
  · obtain ⟨p, hp, hkp, hmod⟩ := small_n n hn k hk h
    exact absurd (hsmooth p hp (prime_dvd_choose_of_mod_lt hp hkp hmod)) (by omega)
  have hs : 64 ≤ sqrt n := by
    rw [Nat.le_sqrt]; omega
  have hsq : sqrt n * sqrt n ≤ n := Nat.sqrt_le n
  rcases le_or_gt k (2 * sqrt n) with hk2 | hk2
  · -- regime A
    have h1 := choose_le_pow_numPrimes n k (by omega) hsmooth
    have h2 := pow_le_pow_mul_choose n k (by omega)
    have h3 := regimeA n k hn hk (by nlinarith)
    have hle := numPrimes_le_self k
    have hn0 : 0 < n := by omega
    have : n ^ k ≤ k ^ k * n ^ numPrimes k := h2.trans (Nat.mul_le_mul_left _ h1)
    have e : n ^ k = n ^ (k - numPrimes k) * n ^ numPrimes k := by
      rw [← pow_add]; congr 1; omega
    rw [e] at this
    have := Nat.le_of_mul_le_mul_right this (by positivity)
    omega
  · have hU := choose_le_of_smooth n k (by omega) h hsmooth
    rcases le_or_gt (5 * k) (n + 1) with h5 | h5
    · have hc := four_pow_mul_choose_le n (2 * sqrt n) k hk2.le h5
      have hE := ineqE1 n hn
      have hmin : min k (n / 3) ≤ k := min_le_left _ _
      have : n ^ numPrimes (sqrt n) * 4 ^ min k (n / 3) ≤ n ^ numPrimes (sqrt n) * 4 ^ k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hmin)
      have e : 4 ^ k = 4 ^ (k - 2 * sqrt n) * 4 ^ (2 * sqrt n) := by
        rw [← pow_add]; congr 1; omega
      have hpos : 0 < 4 ^ (k - 2 * sqrt n) := by positivity
      have h4 : 4 ^ (k - 2 * sqrt n) * (4 ^ (2 * sqrt n) * n ^ numPrimes (sqrt n)) <
          4 ^ (k - 2 * sqrt n) * choose n (2 * sqrt n) := Nat.mul_lt_mul_of_pos_left hE hpos
      have : choose n k < choose n k :=
        calc choose n k ≤ n ^ numPrimes (sqrt n) * 4 ^ k := hU.trans this
          _ = 4 ^ (k - 2 * sqrt n) * (4 ^ (2 * sqrt n) * n ^ numPrimes (sqrt n)) := by
            rw [e]; ring
          _ < 4 ^ (k - 2 * sqrt n) * choose n (2 * sqrt n) := h4
          _ ≤ choose n k := hc
      exact lt_irrefl _ this
    · rcases le_or_gt k (n / 3) with h3 | h3
      · have hc := choose_le_four_pow_mul n k (by omega) (n / 3) h3
        have hE := ineqE2 n hn
        have hmin : min k (n / 3) = k := min_eq_left h3
        rw [hmin] at hU
        have e : 4 ^ (n / 3) = 4 ^ (n / 3 - k) * 4 ^ k := by
          rw [← pow_add]; congr 1; omega
        have h4 : 4 ^ (n / 3 - k) * (4 ^ k * n ^ numPrimes (sqrt n)) <
            4 ^ (n / 3 - k) * choose n k :=
          calc 4 ^ (n / 3 - k) * (4 ^ k * n ^ numPrimes (sqrt n))
              = 4 ^ (n / 3) * n ^ numPrimes (sqrt n) := by rw [e]; ring
            _ < choose n (n / 3) := hE
            _ ≤ 4 ^ (n / 3 - k) * choose n k := hc
        have h5 := Nat.lt_of_mul_lt_mul_left h4
        have : choose n k < choose n k :=
          calc choose n k ≤ n ^ numPrimes (sqrt n) * 4 ^ k := hU
            _ = 4 ^ k * n ^ numPrimes (sqrt n) := by ring
            _ < choose n k := h5
        exact lt_irrefl _ this
      · have hmin : min k (n / 3) = n / 3 := min_eq_right h3.le
        rw [hmin] at hU
        have hE := ineqE2 n hn
        have hmono : choose n (n / 3) ≤ choose n k :=
          choose_mono_half n (n / 3) k h3.le (by omega)
        have : choose n k < choose n k :=
          calc choose n k ≤ n ^ numPrimes (sqrt n) * 4 ^ (n / 3) := hU
            _ = 4 ^ (n / 3) * n ^ numPrimes (sqrt n) := by ring
            _ < choose n (n / 3) := hE
            _ ≤ choose n k := hmono
        exact lt_irrefl _ this


end Sylvester


open Nat Finset in
/-- Reduction: a prime `q > L` dividing `(c + L).choose L` divides one of `c + 1, …, c + L`. -/
theorem smooth_interval_prime_gt_length_of_binom {p c L : ℕ}
    (hsm : ∀ i, 1 ≤ i → i ≤ L → ∀ q' ∈ (c + i).primeFactors, q' ≤ p)
    (H : ∃ q, q.Prime ∧ L < q ∧ q ∣ Nat.choose (c + L) L) : L < p := by
  obtain ⟨q, hq, hLq, hdvd⟩ := H
  have h1 : q ∣ (c + L).descFactorial L := by
    rw [descFactorial_eq_factorial_mul_choose]
    exact Dvd.dvd.mul_left hdvd _
  rw [descFactorial_eq_prod_range] at h1
  obtain ⟨i, hi, hqi⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp h1
  rw [mem_range] at hi
  have hj : c + L - i = c + (L - i) := by omega
  rw [hj] at hqi
  have hmem : q ∈ (c + (L - i)).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, hqi, by omega⟩
  have := hsm (L - i) (by omega) (by omega) q hmem
  omega

/-- Sylvester–Schur: if c + 1, …, c + L are all p-smooth and c ≥ L ≥ 1, then L < p. -/
theorem smooth_interval_prime_gt_length_of_pos {p c L : ℕ}
    (hc : L ≤ c) (hL : 1 ≤ L)
    (hsm : ∀ i, 1 ≤ i → i ≤ L → ∀ q' ∈ (c + i).primeFactors, q' ≤ p) :
    L < p := by
  obtain ⟨q, hLq, hq, hdvd⟩ :=
    Sylvester.exists_prime_gt_dvd_choose L (c + L) (by omega) (by omega)
  exact smooth_interval_prime_gt_length_of_binom hsm ⟨q, hq, hLq, hdvd⟩

/-- Sylvester–Schur: if c + 1, …, c + L are all p-smooth and c ≥ L, then L < p. -/
theorem smooth_interval_prime_gt_length {p c L : ℕ} (hp : p.Prime)
    (hc : L ≤ c)
    (hsm : ∀ i, 1 ≤ i → i ≤ L → ∀ q' ∈ (c + i).primeFactors, q' ≤ p) :
    L < p := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact hp.pos
  · exact smooth_interval_prime_gt_length_of_pos hc hL hsm

/-! ### Sylvester–Schur-type phase-length bounds

The full Sylvester–Schur theorem — the product of `L` consecutive integers each
exceeding `L` has a prime factor exceeding `L` — is not currently in Mathlib.
The elementary covering argument below proves the strictly weaker but already
useful fact that a run of `p`-smooth consecutive integers cannot span a complete
residue system of any prime `q > p`: among any `q` consecutive integers one is
divisible by `q`, forcing `q` into the prime factors of a `p`-smooth integer.
This yields the sharp conditional bound `L < q` for every prime `q` with
`p < q` (hence `L` is smaller than the next prime after `p`) and the
unconditional Bertrand bound `L < 2 * p`. -/

/-- Division covering lemma: among the `q` consecutive integers `c + 1, …, c + q`
one is divisible by `q` — namely `i = q - c % q`. -/
theorem exists_dvd_of_mem_Icc_add {q : ℕ} (hq : 0 < q) (c : ℕ) :
    ∃ i ∈ Finset.Icc 1 q, q ∣ c + i := by
  have hmod := Nat.mod_lt c hq
  refine ⟨q - c % q, ?_, ?_⟩
  · rw [Finset.mem_Icc]
    rcases eq_zero_or_pos (c % q) with h | h <;> omega
  · rcases eq_zero_or_pos (c % q) with h | h
    · simp only [h, Nat.sub_zero]
      exact Nat.dvd_add (Nat.dvd_iff_mod_eq_zero.mpr h) (dvd_refl q)
    · have h2 : c = q * (c / q) + c % q := (Nat.div_add_mod c q).symm
      have h3 : c + (q - c % q) = q * (c / q) + q := by omega
      rw [h3]
      exact Nat.dvd_add (dvd_mul_right q (c / q)) (dvd_refl q)

/-- Prime-free-interval obstruction to smooth covering intervals: if `q` is prime
and every integer in `c + 1, …, c + L` is `p`-smooth, then `L < q` or `q ≤ p`.
Indeed if `q ≤ L` the interval contains the `q` consecutive integers
`c + 1, …, c + q`, one of which is divisible by `q`; since that integer is at
least `q ≥ 2`, the prime `q` occurs among its prime factors, forcing `q ≤ p`
by smoothness. -/
theorem smooth_interval_lt_prime {p q c L : ℕ} (hqprime : q.Prime)
    (hsm : ∀ i, 1 ≤ i → i ≤ L → ∀ q' ∈ (c + i).primeFactors, q' ≤ p) :
    L < q ∨ q ≤ p := by
  by_cases hqL : q ≤ L
  swap
  · exact Or.inl (Nat.lt_of_not_ge hqL)
  · obtain ⟨i, hi, hdvd⟩ := exists_dvd_of_mem_Icc_add hqprime.pos c
    rw [Finset.mem_Icc] at hi
    have hci : 2 ≤ c + i := by
      have h2q : 2 ≤ q := hqprime.two_le
      have hdq : c + i ≥ q := Nat.le_of_dvd (by omega) hdvd
      omega
    have hmem : q ∈ (c + i).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hqprime, hdvd, by omega⟩
    exact Or.inr (hsm i hi.1 (le_trans hi.2 hqL) q hmem)

/-- Sylvester-type first-phase-length bound: a covering interval of `p`-smooth
consecutive integers `c + 1, …, c + L` satisfies `L < q` for every prime
`q > p` — in particular `L` is smaller than the least prime strictly above `p`.
This is the elementary special case of the Sylvester–Schur principle relevant
to two-phase ladder cofactor intervals (with `c = P * (t / p)`). -/
theorem two_phase_ladder_length_lt_prime {p q c L : ℕ} (hqprime : q.Prime)
    (hpq : p < q)
    (hsm : ∀ i, 1 ≤ i → i ≤ L → ∀ q' ∈ (c + i).primeFactors, q' ≤ p) :
    L < q := by
  have h := smooth_interval_lt_prime (p := p) (c := c) (L := L) hqprime hsm
  rcases h with h | h
  · exact h
  · omega

/-- Bertrand corollary: every covering interval of `p`-smooth consecutive
integers satisfies `L < 2 * p`, since Bertrand's postulate supplies a prime
`q` with `p < q ≤ 2 * p` and the covering argument forces `L < q`. -/
theorem two_phase_ladder_length_lt_two_mul {p c L : ℕ} (_hp : p.Prime)
    (hsm : ∀ i, 1 ≤ i → i ≤ L → ∀ q' ∈ (c + i).primeFactors, q' ≤ p) :
    L < 2 * p := by
  obtain ⟨q, hqprime, hpg, hq2p⟩ := Nat.bertrand p _hp.ne_zero
  rcases smooth_interval_lt_prime hqprime hsm with h | h
  · omega
  · omega

/-- First-phase-prime depth exclusion: in the strict two-phase ladder regime
`p ∣ t` with first-phase length `L < p`, the first-phase prime `p` cannot divide
the depth `n = L + t`, since `p ∣ t` and `p ∣ L + t` would force `p ∣ L` with
`0 < L < p`. -/
theorem two_phase_ladder_prime_not_dvd_depth {p t L : ℕ} (_hp : p.Prime)
    (hpdt : p ∣ t) (hLp : L < p) (hL : 1 ≤ L) :
    ¬ p ∣ L + t := by
  intro hdvd
  have hsub : p ∣ L := by
    have h1 : p ∣ (L + t) - t := Nat.dvd_sub hdvd hpdt
    have h2 : (L + t) - t = L := by omega
    rwa [h2] at h1
  exact Nat.not_dvd_of_pos_of_lt hL hLp hsub

/-- Three-exclusion corollary: under the strict ladder regime `L < p` with
`p ∣ t`, if `3` divides the depth `n = L + t` then the first-phase step prime
cannot be `3`. -/
theorem first_prime_ne_three_of_dvd_three_depth {p t L : ℕ} (hp : p.Prime)
    (hpdt : p ∣ t) (hLp : L < p) (hL : 1 ≤ L) (h3 : 3 ∣ L + t) :
    p ≠ 3 := by
  intro hpe
  subst hpe
  exact two_phase_ladder_prime_not_dvd_depth hp hpdt hLp hL h3

/-- Unconditional first-phase-prime depth exclusion: in the two-phase ladder
regime with cofactor interval starting above the first-phase length
(`L ≤ P * (t / p)`), the `L < p` hypothesis is superfluous — it follows from the
Sylvester–Schur smooth-block bound `smooth_interval_prime_gt_length` applied to
the `p`-smooth cofactor interval `P * (t / p) + i` (`1 ≤ i ≤ L`). -/
theorem two_phase_ladder_prime_not_dvd_depth_of_smooth {p P t L : ℕ} (hp : p.Prime)
    (hpdt : p ∣ t) (hc : L ≤ P * (t / p)) (hL : 1 ≤ L)
    (hsm : ∀ i, 1 ≤ i → i ≤ L → ∀ q' ∈ (P * (t / p) + i).primeFactors, q' ≤ p) :
    ¬ p ∣ L + t :=
  two_phase_ladder_prime_not_dvd_depth hp hpdt
    (smooth_interval_prime_gt_length hp hc hsm) hL

/-- Unconditional three-exclusion corollary: with the cofactor interval starting
above `L`, if `3` divides the depth `n = L + t` then the first-phase step prime
cannot be `3` — no separate `L < p` hypothesis needed. -/
theorem first_prime_ne_three_of_dvd_three_depth_of_smooth {p P t L : ℕ} (hp : p.Prime)
    (hpdt : p ∣ t) (hc : L ≤ P * (t / p)) (hL : 1 ≤ L)
    (hsm : ∀ i, 1 ≤ i → i ≤ L → ∀ q' ∈ (P * (t / p) + i).primeFactors, q' ≤ p)
    (h3 : 3 ∣ L + t) :
    p ≠ 3 :=
  first_prime_ne_three_of_dvd_three_depth hp hpdt
    (smooth_interval_prime_gt_length hp hc hsm) hL h3

end OeisA233341
