# OEIS A233341 — Lean 4 Verified Partial Results

Formalized partial results in Lean 4 / Mathlib for [OEIS A233341](https://oeis.org/A233341) (tracked at [lefttosolve.com/p/oeis-a233341](https://lefttosolve.com/p/oeis-a233341)).

> **Status: Partial progress (full conjecture remains open for $d \ge 3$).**
> This repository proves structural theorems on A233341 — including strict monotonicity and the $d = 1, 2$ divisibility cases — with zero `sorry`s, and records computational verification up to $m = 10^8$. It does **not** settle the full divisibility conjecture for $d \ge 3$.

## Problem

Define $r(k) = k - \operatorname{gpf}(k)$, where $\operatorname{gpf}(k)$ is the greatest prime factor of $k$ (with $\operatorname{gpf}(1) = 1$, $\operatorname{gpf}(0) = 0$). Let $a(n)$ be the least positive integer $m$ reaching $0$ after **exactly** $n$ applications of $r$.

- **Open conjecture (Clark Kimberling, 2013):** Every positive integer $d \ge 1$ divides infinitely many terms $a(n)$.
- **Observation (Christian N. K. Anderson, May 2023):** $a(n)$ was empirically observed to be strictly increasing for $n \le 1000$.

## Kernel-Verified Theorems (`OeisA233341.lean`)

All theorems in `OeisA233341.lean` compile with Lean 4 + Mathlib (v4.33.1) with zero `sorry`s and only standard axioms:

| Theorem | Statement |
|---|---|
| `gpf_le_gpf_r` | $\operatorname{gpf}(k) \le \operatorname{gpf}(r(k))$ for all $k \ge 2$ with $r(k) \ne 0$ |
| `r_eq_iff` | $r(x) = y \iff \exists p\text{ prime},\; p \mid y \land x = y + p \land (y/p + 1)$ is $p$-smooth ($y \ge 1$) |
| `exists_isLeast_zeroAfter` | $a(n)$ exists for every $n \ge 1$ and satisfies $a(n) \le n \cdot \operatorname{prevprime}(n) \le n^2$ |
| `isLeast_le_r_succ`, `isLeast_strictMono` | $a(n) \le r(a(n+1)) < a(n+1)$ for all $n \ge 1$ (**proves strict monotonicity**) |
| `isLeast_record` | $a(n)$ is a strict record of the stopping time: $m < a(n) \implies S(m) < n$ |
| `odd_zeroAfter_odd`, `even_of_zeroAfter_even` | Every odd $m \ge 1$ has odd stopping time; every $m$ with even stopping time is even |
| `gpf_eq_two_of_even_zeroAfter_odd`, `exists_pow_two_of_even_zeroAfter_odd` | An even $m$ has an odd stopping time only if $m = 2^k$ |
| `odd_or_pow_two_of_isLeast_zeroAfter_odd`, `even_of_even_not_pow_two` | For odd $n$, $a(n)$ is either odd or a power of two; even non-powers of two always have even stopping time |
| `main_d_one`, `main_d_two` | Complete proofs of the $d = 1$ and $d = 2$ cases ($2 \mid a(n)$ for every even $n \ge 2$) |
| `main_of_const_step_ap` | Arbitrarily long coprime-step arithmetic progressions in $a(n)$ imply the full conjecture |
| `prev_gpf_dvd_cofactor` | When $\operatorname{gpf}$ changes from $p$ to $q \ne p$ in one step, $p \mid r(x)/q$ |
| `zeroAfter_eq_stepSum`, `zeroAfter_eq_stepSum_mod` | Telescoping identity: $m = \sum_{j<n} \operatorname{gpf}(r^j(m))$ whenever $r^n(m) = 0$, and its congruence corollary |

## Next-step reductions (staged, not yet submitted upstream)

[PR #298030](https://github.com/lefttosolve2/open-math-agents/pull/298030) splits the odd-divisor branch into odd prime powers and coprime simultaneous coverage. Two further verified reductions are staged in `next-reductions/` and will be submitted after that parent PR merges:

- `R_oeis_a233341_R1_H1_R1_R1.lean`: splits prime-power divisibility into every odd prime dividing infinitely often, plus a one-step exponent-lifting implication $p^k \Rightarrow p^{k+1}$.
- `R_oeis_a233341_R1_H1_R1_H2pp.lean`: reduces coprime simultaneous coverage to combining an arbitrary odd abundant divisor with one odd prime-power abundant divisor.

Both compile with no `sorry` locally against the parent reduction modules.

## Computational Summary ($m \le 10^8$ and extended $m \le 2 \cdot 10^8$)

- Exact terms computed for $1 \le n \le 10{,}010$, with $a(10{,}010) = 99{,}805{,}784$.
- Every $d \le 1000$ divides at least $10{,}010 / d$ terms (e.g., $d = 2$: 50.0%, $d = 3$: 38.2%, $d = 5$: 25.0%, $d = 7$: 19.6%).
- $\gcd\{m \le 2 \cdot 10^7 \mid S(m) = n\} \le 2$ for every $n \le 1000$, showing that no congruence obstruction on $S(m) = n$ exists for any $d \ge 3$.
- Longest constant-`gpf` chain up to $n = 10{,}010$ has length 12 ($n = 6604..6615$, step $p = 3301$).
- Extended census through $m = 2 \cdot 10^8$ gives 14,149 exact least terms, with $a(14{,}149) = 199{,}505{,}963$; the $d=3,5,7$ rates stay at 38.3%, 25.0%, and 19.5%, and the $d=15$ rate is 9.3%.
- Among primes $p \le 14{,}149$, every odd prime below 4,493 occurs in at least one least term; 407 larger primes have no occurrence in this finite range. Prime-square occurrences are much rarer: only 313 of 1,662 eligible odd primes appear squared.
- Up to $m = 20{,}000{,}000$, the only even numbers with odd stopping time are powers of two, consistent with the verified theorem above. For odd $n \le 10{,}010$, $a(n)$ is odd except at $n = 3$ ($a(3)=8$) and $n = 7$ ($a(7)=32$).

## Verification

In any Lean 4 project with Mathlib (such as `formal-conjectures` / `open-math-agents`):

```bash
lake env lean /path/to/OeisA233341.lean
```

## Structural exploration (December 15, 2026)

Further first-principles and computational checks through the 14,149-term census gave the following diagnostic results, none of which prove the divisibility conjecture:

- Every record trajectory splits into maximal constant-`gpf` phases; the average number of phases is 2.80 and the maximum observed is 9. Single-phase records are exactly the pure cases $a(n)=nP(n)$ (2,254 of 14,149 records).
- Constant-step arithmetic-progression runs in $a(n)$ cover about 47% of indices and have prime steps, but they cannot give an infinite family: purity of the growing first phase requires a sliding interval of consecutive $p$-smooth cofactors, and such runs always terminate at a smoothness obstruction.
- The last phase of a record has length equal to its cofactor and its prime is close to $\sqrt{a(n)}$; this is forced by ending at zero in a pure phase, but does not control the starting residue.
- No deterministic finite rule predicts $3 \mid a(n)$ from $n \bmod M$ or local phase features. The observed rates remain close to independent uniform divisibility: $d=3,5,7,15$ give 38.3%, 25.0%, 19.5%, 9.3%.
- Literature search found no published proof of the A233341 divisibility conjecture. The only relevant analytic input in prior work is Erdős's consecutive-smooth-integers bound used for growth estimates, not divisibility.

### Second structural iteration

- Formalized the exact transition-divisibility lemma and telescoping identity in `OeisA233341.lean`.
- The phase transition parameters satisfy `c_i = L_i + p_{i+1} t_i` and `c_{i+1} = p_i t_i` for `t_i = c_{i+1}/p_i`; this was checked on all 11,894 multi-phase records with no exception. It encodes the previous-prime divisibility constraint but does not yet control residues modulo a fixed `d`.
- Exact-level multiples `b_d(n)` (least multiple of `d` at depth `n`) are either equal to `a(n)` or separated by a large unstructured gap: median nonzero gap is about 8-13 times `n` for `d=3,5,7`. Nearby-multiple interlacing does not occur, removing that candidate proof route.
- Two-phase AP-run candidates built from `p:L:q*t+L` hit actual records only 52/258 times; valid `p`-smooth intervals are short and longest consecutive hit-run observed was 4. This route is empirically dead in its simple form.
- Pure records (`a(n)=nP(n)`) are 15.9% of the census. Purity correlates with a small forward prime gap but no sufficient local condition emerged; only 10.3% of prime indices give pure records.
- Literature search on Jacobsthal/Rankin CRT forcing, Collatz-style level-set residue theorems, and Balog-Wooley smooth strings found no transferable proof: all such constructions control divisibility or smoothness at fixed positions, while the obstacle here is minimality of the stopping-time record.
- Phase-template mining found almost no recurring normalized multi-phase templates: the only recurring broad shape is the single-phase pure family; the other shapes are essentially unique across the census. Thus no repeated template family currently provides an extendable infinite construction, and the "all phase lengths divisible by `d`" sufficient condition is driven mostly by pure records (800 of 998 cases for `d=3`).

