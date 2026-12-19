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

## Next-step reductions

[PR #298030](https://github.com/lefttosolve2/open-math-agents/pull/298030) splits the odd-divisor branch into odd prime powers and coprime simultaneous coverage. The two further verified reductions have been submitted upstream in [PR #313177](https://github.com/lefttosolve2/open-math-agents/pull/313177) (upstream paths shown, mapped from the local staged filenames in `next-reductions/`):

- `reductions/oeis-a233341.R1.H1.R1.H1.R1.lean` (local: `R_oeis_a233341_R1_H1_R1_R1.lean`): splits prime-power divisibility into every odd prime dividing infinitely often, plus a one-step exponent-lifting implication $p^k \Rightarrow p^{k+1}$.
- `reductions/oeis-a233341.R1.H1.R1.H2.R1.lean` (local: `R_oeis_a233341_R1_H1_R1_H2pp.lean`): reduces coprime simultaneous coverage to combining an arbitrary odd abundant divisor with one odd prime-power abundant divisor.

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
- Constant-step arithmetic-progression runs in $a(n)$ cover about 47% of indices and have prime steps. Purity of the growing first phase requires a sliding interval of consecutive $p$-smooth cofactors, and in the finite census such runs terminate at a smoothness obstruction; this finite observation does not preclude arbitrarily long finite runs.
- The last phase of a record has length equal to its cofactor and its prime is close to $\sqrt{a(n)}$; this is forced by ending at zero in a pure phase, but does not control the starting residue.
- No deterministic rule predicting $3 \mid a(n)$ from $n \bmod M$ or local phase features was found in the finite census; finite data cannot in principle rule out the existence of such a rule. The observed rates remain close to independent uniform divisibility: $d=3,5,7,15$ give 38.3%, 25.0%, 19.5%, 9.3%.
- Literature search found no published proof of the A233341 divisibility conjecture. The only relevant analytic input in prior work is Erdős's consecutive-smooth-integers bound used for growth estimates, not divisibility.

### Second structural iteration

- Formalized the exact transition-divisibility lemma and telescoping identity in `OeisA233341.lean`.
- The phase transition parameters satisfy `c_i = L_i + p_{i+1} t_i` and `c_{i+1} = p_i t_i` for `t_i = c_{i+1}/p_i`; this was checked on all 11,894 multi-phase records with no exception. It encodes the previous-prime divisibility constraint but does not yet control residues modulo a fixed `d`.
- Exact-level multiples `b_d(n)` (least multiple of `d` at depth `n`) are either equal to `a(n)` or separated by a large unstructured gap: median nonzero gap is about 8-13 times `n` for `d=3,5,7`. Nearby-multiple interlacing does not occur, removing that candidate proof route.
- Two-phase AP-run candidates built from `p:L:q*t+L` hit actual records only 52/258 times; valid `p`-smooth intervals are short and longest consecutive hit-run observed was 4. This route is empirically dead in its simple form.
- Pure records (`a(n)=nP(n)`) are 15.9% of the census. Purity correlates with a small forward prime gap but no sufficient local condition emerged; only 10.3% of prime indices give pure records.
- Literature search on Jacobsthal/Rankin CRT forcing, Collatz-style level-set residue theorems, and Balog-Wooley smooth strings found no transferable proof: all such constructions control divisibility or smoothness at fixed positions, while the obstacle here is minimality of the stopping-time record.
- Phase-template mining found almost no recurring normalized multi-phase templates: the only recurring broad shape is the single-phase pure family; the other shapes are essentially unique across the census. Thus no repeated template family currently provides an extendable infinite construction, and the "all phase lengths divisible by `d`" sufficient condition is driven mostly by pure records (800 of 998 cases for `d=3`).

## Prime gaps and divisibility (December 17, 2026)

Lean verifies the construction, strict bound, and exclusion of the prime divisor (`zeroAfter_prime_gap`, `isLeast_lt_prime_gap`, `prime_not_dvd_isLeast_prime_gap`). The argument that infinitely many prime indices qualify is a written proof, not a Lean theorem.

### A smaller starting number

Let $p < q$ be primes and $L > 0$. Suppose $q+L \le 2p+1$ and there is no prime in $(q,q+L]$.

- For $c=q+L,\ldots,q+1$, each $c$ is composite. Every prime factor of $c$ is at most $c/2$, hence at most $p$. Starting from $p(q+L)$, each of the first $L$ steps therefore subtracts $p$, leaving $pq$.
- The next $p$ steps subtract $q$, since $jq$ has greatest prime factor $q$ for $1\le j\le p<q$. Only the last step reaches zero.
- Thus $a(p+L)\le p(q+L)<q(p+L)$, since the difference between the two products is $(q-p)L>0$.
- Each subtraction is at least as large as the first, so a start $m$ taking $n$ steps satisfies $n\operatorname{gpf}(m)\le m$ (`mul_gpf_le_of_zeroAfter`). With $n=p+L$, the strict bound forces $\operatorname{gpf}(a(n))<q$, so $q$ cannot divide $a(n)$.

For example, with $p=5$, $q=7$ and $L=2$, both $45$ and $49$ take seven steps. The bound rules out $49$ but does not say $45$ wins: the smallest start is actually $32$.

### Infinitely many primes $q$ satisfy $q \nmid a(q)$

1. Above any cutoff there are consecutive primes $p<q$ with $q-p\le p/2$. Otherwise successive primes on a tail would grow by a factor greater than $3/2$. Their reciprocals would be bounded by a geometric sequence of ratio $2/3$, contradicting Euler's theorem that the sum of the reciprocals of primes diverges.
2. Starting with this gap, follow consecutive prime gaps until one is strictly larger than its predecessor. Such an increase must occur: otherwise the positive integer gaps would eventually be constant, say $g$. Starting at a prime $s$ in this constant tail, the term $s+sg=s(1+g)$ would then be prime, which is impossible.
3. Relabel the pair just before the increase as $p<q$. Its gap $L=q-p$ has not grown, so $L\le p/2$. The next gap is larger than $L$, and $q+L=p+2L\le 2p$. The construction gives

   $$a(q)\le p(2q-p)=q^2-(q-p)^2<q^2.$$

4. Every positive multiple $jq<q^2$ takes exactly $j<q$ steps, each subtracting $q$. None can equal $a(q)$. Since the initial cutoff was arbitrary, this proves the claim.

This rules out the shortcut of assuming the step count always divides the smallest start, even for large primes. It does **not** disprove Kimberling's conjecture: here the divisor changes with the index. Whether each fixed prime divides infinitely many terms is a separate question.

### Finite checks

For $3\le n\le 7750$, choose $q$ as the greatest prime at most $n$, $p$ as the preceding prime, and $L=n-p$. The test applied at **3,047** indices. None had $a(n)=nq$, as predicted.

In the same sample (including $n=2$), **1,356** records had $a(n)=nq$. We tried to certify each by ruling out every $a(n-1)<x<nq$ using $r^i(x)<a(n-i)$ for some $1\le i\le 60$ with $i<n$. This worked for only **24** records, and for none of the **1,117** with $n>1000$. These counts do not prove that short tests must fail in general.

## When the next term is a multiple of 3

Let $m=a(n)=pc$ with $n\ge 1$ and $p$ prime, and let $b=a(n+1)$. Suppose $p\le\operatorname{gpf}(b)$, $1\le d\le p$, $d\mid(c+1)$ and $c+1\le dp$. Then **$b=p(c+1)$ and $d\mid b$**.

- Write $c+1=dk$. Both $d$ and $k$ are at most $p$, so the largest prime factor of $p(c+1)$ is $p$. One step takes it to $m$, proving $b\le p(c+1)$.
- After one step from $b$, exactly $n$ steps remain. By minimality of $m$, we have $b-\operatorname{gpf}(b)\ge m$. Thus $b\ge m+p=p(c+1)$, proving equality.

For $d=3$, it would suffice to prove that these conditions hold for arbitrarily large $n$. This remains open. The test uses the next term's greatest prime factor, so it cannot predict the next term from $m$ alone.

An exact sieve through 100,000,000 starting values covered 10,008 pairs ($2\le n\le 10{,}009$). The test for 3 applied at 428 indices using $p=\operatorname{gpf}(m)$ and 429 allowing any prime divisor of $m$, with no discrepancies. The single extra case was $n=10$: $a(10)=70=5\cdot14$ and $a(11)=75=5\cdot15$.

The comparison $p\le\operatorname{gpf}(b)$ matters for equality. At $n=29$, $a(29)=29^2$ and $29\cdot30=870$ takes 30 steps, but $a(30)=858$ has greatest prime factor 13. Both numbers are multiples of 3.

## Forward records and the divisibility-by-3 hypothesis (December 17, 2026)

### Avoiding the prime 3 in tight triples

A new Lean theorem `tight_triple_avoid_three` states: if $r(y)=x$, $r(z)=y$ with $y,z\ge 2$, and none of $x,y,z$ is divisible by 3, then $\operatorname{gpf}(z)<\operatorname{gpf}(y)$, the sum $\operatorname{gpf}(y)+\operatorname{gpf}(z)$ is divisible by 3, and $x\equiv z\pmod 3$. Hence linked triples avoiding 3 are constrained to shrinking, complementary-residue prime steps.

Computationally, an exact sieve through $m\le 10^8$ found **3,412 linked triples** of consecutive records, of which only **168 avoid 3**; the first occurs at $n=234$: $54418 \to 54395 \to 54352$ under $r$. Extending the window length, only **10 linked length-4 windows** avoid 3 and **zero linked length-5 windows** avoid 3. This is a finite observation only; it does not prove that long avoiding windows cannot exist.

### The forward-gap certificate

The theorem `isLeast_of_forward_gap` states: for $n\ge 1$, let $m=a(n)$, and let $u$ be the least input with $r(u)=m$, if such an input exists. If no integer strictly between $m$ and $u-2$ takes exactly $n$ steps, then $u=a(n+1)$.

In plain words: any start $b$ taking exactly $n+1$ steps satisfies $r(b)\ge m$ by minimality of $m$. If $r(b)=m$ then the leastness of the preimage $u$ gives $b\ge u$; otherwise $r(b)>m$, the gap hypothesis forces $r(b)\ge u-2$, and since $\operatorname{gpf}(b)\ge 2$ we get $b=r(b)+\operatorname{gpf}(b)\ge u$. Either way $b\ge u$, so $u$ is minimal. Unlike the earlier conditional test, this certificate needs **no knowledge of the next record** $a(n+1)$.

The conditional theorem `main_d_three_of_forward_gap` is proved in Lean; only its unboundedness assumption — that arbitrarily large $n$ meet the gap condition with $3\mid u$ — remains open.

### Reproduction

```
python3 check_records.py --limit 100000000
```

This covers the levels $2\le n\le 10{,}009$ with preimage $u\le 100{,}000{,}000$: 6,163 indices $n$ are eligible (a preimage $u$ exists), of which **5,071** yield forward-gap certificates, and **1,957** of these have $3\mid u$ — 352 overlap the 429 indices from the earlier next-term test. These finite counts do not establish that qualifying indices are unbounded.

## Tight links and broken transitions (December 17, 2026)

The unconditional theorem `exists_gt_lt_r_succ` states that infinitely many $n$ satisfy $r(a(n+1)) > a(n)$: consecutive records are broken infinitely often. If equality persisted for all large $n$, the greatest prime factors would stabilize at a fixed prime $p$, forcing an arithmetic progression of multiples of $p$ that eventually contains a larger prime factor — a contradiction. This does not rule out infinitely many individual tight links.

`isLeast_succ_iff_preimage_gap` also gives a rigorous cutoff for multi-start scans: for each depth-$n$ start $y$, inspect ascending prime divisors $p$ with $\operatorname{gpf}(y+p)=p$, retain the least candidate $U$, and stop once $y+2\ge U$. At $n=29$: $841+29=870$ is beaten by $845+13=858=a(30)$.

C and Python scans verified all 10,008 transitions $n=2..10{,}009$: 4,029 broken (1,522 next terms multiples of 3), 5,979 linked (2,300 multiples); at most 13 depth-$n$ starts inspected per level. No uniform bound or infinitude of the factor 3 is inferred.

## Unbounded greatest prime factors (December 18, 2026)

The unconditional theorem `unbounded_gpf` proves that the greatest prime factors of the least preimages are unbounded: for every bound $B$ there is $n\ge 1$ with $B < \operatorname{gpf}(a(n))$.

The proof applies the Mathlib smooth-number counting function twice. The auxiliary `smoothNumbersUpTo_sq_card_le` shows `#(Nat.smoothNumbersUpTo (N^2) k) ≤ 2^(#k.primesBelow) * #(Nat.smoothNumbersUpTo N k)`: every `k`-smooth `u ≤ N^2` writes as `m^2 * s.prod id` with `m ≤ N` and `m` `k`-smooth. Taking `k = B+1`, `C = 2^(#k.primesBelow)` and `L = C^2+1`, if every `gpf(a(n)) ≤ B` then the first `L^2` records `a(1),…,a(L^2)` are distinct, `k`-smooth, and at most `(L^2)^2`; the two counting bounds give the contradictory `L^2 ≤ C·(C·L) = C^2·L < L^2`. This does not by itself prove the full divisibility conjecture.

## Phase 1 diagnostics through 100,000,000 (December 18, 2026)

Exact full sieve (no sampling) through $m = 10^8$: 10,010 terms, $a(10{,}010) = 99{,}805{,}784$; 429 extension hits, 5,071 forward certificates, 1,957 with $3 \mid u$, 352 overlap, 0 discrepancies against the baseline reproduction. Unless noted otherwise, every statement below is a **finite-data observation only** on these 10,010 terms and does not establish any unbounded or asymptotic behavior.

- Of the 10,010 records, 3,822 (38.18%) are divisible by 3. Coverage by the two proved mechanisms: extension hit 429, forward-certificate-div3 1,957, both 352, union 2,034 (53.2% of div-3 indices), neither 1,788 (46.8%). Both mechanisms are exact implications with zero counterexamples in the census, as expected since they are already Lean-proven conditional theorems.
- **Extension hits.** All 429 occur at tight links ($r(a(n+1)) = a(n)$); $p/n$ mean 0.995, $c/n$ mean 1.001, $n - p \in [0, 31]$ — the near-pure family $a(n) \approx n \cdot p$. Among 10,784 candidates satisfying $3 \mid (c+1)$, 10,157 fail $c+1 \le 3p$, making the cofactor-size condition the binding constraint; this rule is therefore restricted to the near-pure family.
- **Forward-gap certificates.** 5,071 of 6,163 eligible indices (82.3%), uniformly spread across deciles of $n$ with no decay. All 5,071 are tight links; 1,957 (38.6%) have $3 \mid u$. There are 5,979 tight links total, and the exact preimage-gap criterion accounts for all 2,300 tight-link cases with $3 \mid a(n+1)$, versus 1,957 for the crude forward certificate.
- **The neither group** (1,788 cases): 1,522 broken links and 266 tight links. In 1,520 of the 1,522 broken cases $y = r(a(n))$ is not divisible by 3 and lies far above $a(n-1)$ (median gap 4,924). In all but 2 small $p = 3$ cases the factor 3 enters through the cofactor of $a(n)$, never through the step — no hidden $p = 3$ mechanism exists in this range.
- **Runs avoiding 3.** The longest run with $3 \nmid a(n)$ has length 11 ($n = 8230..8240$). Among the 3,103 maximal runs, endings split as 1,604 forward-cert, 352 both mechanisms, 77 extension alone, and 1,069 neither (34.4%) — a substantial fraction of div-3 events are unexplained by the proved rules.
- **Record-high gpf indices** (683 total): $n - \operatorname{gpf}(a(n)) \in [0, 31]$ in this census (finite evidence only); only 204 (29.9%) are divisible by 3, so record highs are not a positive mechanism for divisibility.
- **No new perfect local implication** beyond the already-proven extension and forward-gap rules was found among the tested record-high, tight/broken, $n \bmod 3/6$, inheritance, and parity conditions; inheritance is even anti-correlated (18.8% vs the 38.2% base rate).

Separately, one **exact structural observation** (deterministic arithmetic, not merely statistical): for an edge $r(b) = y$ with $3 \nmid y$ and $3 \nmid b$, writing $p = \operatorname{gpf}(b)$, one has $p \mid y$, $p \equiv y \pmod 3$, and $y/p \equiv 1 \pmod 3$. This constrains linked pairs avoiding 3. This is formalized in Lean as `r_avoid_three_step`.

## Phase 2 Lean additions: avoiding-3 chains and exact-gap criterion (December 18, 2026)

Four new theorems in `OeisA233341.lean` formalize the exact structural constraints found in the Phase 1 diagnostics:

- `r_avoid_three_step`: for a single edge `r(b) = y` with `b ≥ 2` and `3 ∤ y`, `3 ∤ b`, writing `p = gpf(b)`, proves `p ≠ 3`, `p ∣ y`, `p ≡ y (mod 3)`, `(y/p) ≡ 1 (mod 3)`, and `b ≡ 2y (mod 3)`.
- `tight_chain_avoid_three`: along any chain of tight links `r(f(i+1)) = f(i)` (`i < L`) with all `f(i)` avoiding divisibility by 3, `gpf(f(i+2)) < gpf(f(i+1))` whenever `i + 2 ≤ L`; consecutive avoiding-3 tight chains have strictly decreasing greatest prime factors.
- `isLeast_eq_prime_mul_succ_sq`: square-case extension. If `1 ≤ n`, `p` prime with `5 ≤ p`, `a(n) = p²`, and `p ≤ gpf(a(n+1))`, then `a(n+1) = p(p+1)`; when `p ≡ 2 (mod 3)`, `3 ∣ a(n+1)`.
- `main_d_three_of_exact_gap`: conditional `d = 3` theorem using the exact preimage-gap criterion `isLeast_succ_iff_preimage_gap`. The hypothesis permits blockers `y` in `(m, u-2]` when they have no valid smooth prime extension below `u`; this is strictly sharper than the crude forward-gap hypothesis of `main_d_three_of_forward_gap`.

## Trajectory phases, congruence forcing, and pure records (December 18, 2026)

### New Lean-verified theorems

The following structural theorems were added to `OeisA233341.lean`, all `sorry`-free with only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `greatestPrimeAtMost` with `greatestPrimeAtMost_prime`, `prime_le_greatestPrimeAtMost`, `greatestPrimeAtMost_le`: a total definition of the largest prime `P(n) ≤ n`.
- `zeroAfter_mul_greatestPrimeAtMost`, `isLeast_le_mul_greatestPrimeAtMost`: the pure witness `n·P(n)` always reaches zero in exactly `n` steps, so `a(n) ≤ n·P(n)`.
- `avoid_three_gpf_lt_greatestPrimeAtMost`: avoidance pressure. If `3 ∣ n` but `3 ∤ a(n)`, then `a(n)` lies strictly below the pure witness `n·P(n)` and `gpf(a(n)) < P(n)` — the pure witness is itself divisible by 3, so any avoiding record is strictly smaller with a strictly smaller greatest prime factor.
- `zeroAfter_terminal_two_step`, `zeroAfter_terminal_three_step`, `zeroAfter_terminal_phases`: exact terminal structure of **every** depth-`n` trajectory. The final nonzero iterate is prime `q`; the antepenultimate iterate is exactly `2q` (so the last two steps subtract the same prime `q`); for `n ≥ 3` the third-to-last step subtracts either `2` or `q`.
- `gpf_mono_iterate`: `gpf` is non-decreasing along the whole trajectory up to the final prime.
- `dvd_of_step_residues_congruent`, `dvd_three_of_step_residues_congruent`: congruence forcing. If every step prime of a depth-`n` trajectory is congruent to a fixed residue modulo `d` and `d ∣ n`, then `d ∣ m` (the telescoping sum `m = Σ gpf(r^j m) ≡ n·c ≡ 0` in `ZMod d`). In particular all-congruent step residues mod 3 with `3 ∣ n` force `3 ∣ m`.
- `avoid_three_mixed_step_residues`, `avoid_three_both_residues_of_no_three`: contrapositively, any trajectory with `3 ∣ n` and `3 ∤ m` must use at least two distinct step residues mod 3; when additionally no step subtracts exactly `3`, both residues `1` and `2` must occur.
- `pure_prime_eq_greatestPrimeAtMost`: a pure least record `a(n) = p·n` all of whose steps subtract `p` forces `p = P(n)` — the pure prime is necessarily the largest prime at most `n`.
- `dvd_three_of_pure_extension`: if `a(n) = p·n` is pure, `p ≤ gpf(a(n+1))`, `3 ∣ n+1` and `n+1` is `p`-smooth, then `a(n+1) = p·(n+1)` is divisible by 3.

### Exact phase decomposition (finite data, extended census)

Unless noted otherwise, everything in the remainder of this section is a **finite-data observation** on the exact sieve extended through `m ≤ 5·10^8`, yielding 22,366 consecutive exact terms with `a(22,366) = 499,857,734`; none of it establishes any unbounded or asymptotic behavior.

- Every record trajectory decomposes into maximal constant-`gpf` phases with **strictly increasing** phase primes `p_1 < p_2 < …`, lengths summing exactly to the depth (`Σ L_i = n`) and weighted sum exactly the record (`Σ p_i L_i = a(n)`): zero violations across all 22,366 terms. These two identities are finite verifications of the telescoping and monotonicity facts now proved in Lean (`gpf_mono_iterate`, `zeroAfter_eq_stepSum`) for all trajectories.
- Pure (single-phase) records `a(n) = p·n` number **3,479** (≈ 15.6%) of the census. In every pure record with `n ≥ 2` the step prime is `p = P(n)`, consistent with the new theorem `pure_prime_eq_greatestPrimeAtMost`; and every pure record with `3 ∣ n` is divisible by 3 (since `3 ∣ n·P(n)`), consistent with congruence forcing.
- The maximal step prime `qmax(n)` satisfies `qmax(n)/n ≥ 0.967` for all `n ≥ 100` in the census, and `qmax(n) = P(n)` in 74.2% of cases — finite evidence only.
- `a(n)/n² > 0.9955` for all `n > 15,000` in the census — finite evidence only, no asymptotic claim.

### Congruence forcing in the census

Among the 7,455 indices `n ≤ 22,366` with `3 ∣ n`, exactly **3,025 (40.6%)** have all step primes congruent to a single residue mod 3; in **every one** of those cases `3 ∣ a(n)`, exactly as the proved theorem requires (this is algebraically forced, so the perfect rate is a consistency check, not evidence). Conversely, the avoiding cases (`3 ∤ a(n)`, `3 ∣ n`) always exhibit mixed step residues: 3,307 of 3,308 avoiding cases in the census use **both** residues 1 and 2 among their step primes (the single exception is a small-`n` artifact where a step subtracts exactly 3), matching `avoid_three_both_residues_of_no_three`. The phase-length-divisibility criterion (all phase lengths multiples of 3, implying `3 ∣ a(n)` since each phase contributes `p_i L_i`) is driven mostly by pure records in this range and remains a finite observation.

### Pure records and the next term (finite data)

In the census there are **1,055** pure indices `n` with `3 ∣ (n+1)`. In **949** of them `3 ∣ a(n+1)`; the other **106** are exceptions where the extension mechanism fails (typically because `p ≤ gpf(a(n+1))` or the `p`-smoothness of `n+1` fails, or the record at `n+1` is not the pure extension). These counts are finite-range facts only; whether the mechanism succeeds at arbitrarily large such `n` is exactly the open hypothesis of `dvd_three_of_pure_extension`/`main_d_three_of_extension`.

### Phase 4b addendum: sharp two-phase criterion, defect form, and refined pure-extension failures (December 18, 2026)

> **Finite-data caveat.** Every census number in this subsection is a finite-data observation on the exact sieve through `m ≤ 5·10^8` (the 22,366 consecutive exact terms, `a(22,366) = 499,857,734`). None of these statistics establishes any unbounded or asymptotic behavior. The Lean theorems themselves, of course, are unconditional and hold for all inputs.

#### Newly formalized Lean theorems

All of the following are `sorry`-free in `OeisA233341.lean`:

- `stepSum_le_mul_terminal_gpf`: the step sum of any depth-`n` trajectory is bounded by `n` times the terminal step prime `gpf(r^[n-1] m)`, since `gpf` is non-decreasing along the trajectory.
- `dvd_three_iff_defect` (with corollary `dvd_three_of_defect`): the **defect criterion**. For `1 ≤ n` with `3 ∣ n` and any `ZeroAfter n m`, `3 ∣ m ↔ 3 ∣ (n * gpf(r^[n-1] m) - m)` — divisibility of the starting value is exactly divisibility of the defect `D = qmax·n − m`, since `n·qmax ≡ 0 (mod 3)`.
- `stepSum_two_phases`: if the first `L0` steps subtract the prime `p` and the remaining `L1` steps subtract the prime `q` (`L0 + L1 = n`), the step sum is exactly `p·L0 + q·L1`.
- `dvd_three_iff_two_phase`: the **sharp two-phase criterion**. Pure algebra, no primality hypotheses needed: for `m = p·L0 + q·L1` with `L0 + L1 = n` and `3 ∣ n`, `3 ∣ m ↔ q % 3 = p % 3 ∨ 3 ∣ L0`. Since `3 ∣ n` forces `L1 ≡ −L0 (mod 3)`, one has `m ≡ (p − q)·L0` in `ZMod 3`, which vanishes iff one of the factors vanishes.
- `dvd_three_of_two_phase_lengths`: if both phase lengths are divisible by `3`, then `m = p·L0 + q·L1` is divisible by `3` termwise.

#### Refined pure-extension failure census

Exact Phase 4b finite data on `n ≤ 22,366` (`m ≤ 5·10^8`): among the **1,055** pure indices `n` with `3 ∣ (n+1)`, **949** have `3 ∣ a(n+1)` (89.95%) and **106** are exceptions (correcting an earlier rough estimate of "~11"). The exceptions persist at about 10% per octave — 8.3% below `n = 2,000` versus 10.3% in `[18,000, 22,367)` — and the largest exception index is `n = 22,130`. All 106 exceptions are non-pure at `n + 1`; 105/106 satisfy `gpf(a(n+1)) < P(n)`, and the remaining `n = 2` is a small artifact (`n+1 = 3` is prime). There are **zero counterexamples** to the proved pure-extension theorem `dvd_three_of_pure_extension` in the census — as expected, since it is already a theorem.

#### Generalized congruence-forcing census

Among the 7,455 indices `n ≤ 22,366` with `3 ∣ n`:

- all phase primes share one nonzero residue mod 3 in **3,025 (40.6%)** cases; every one of them is divisible by 3;
- all phase lengths are divisible by 3 in **1,555 (20.9%)** cases; again every one is divisible by 3;
- together these mechanisms explain **3,204 / 4,147 = 77.3%** of the 3-divisible cases; the remaining **943** are numerically accidental (no congruence forcing observed).

The sharp two-phase criterion `dvd_three_iff_two_phase` was verified numerically with **0 mismatches** on all 2,114 two-phase cases with `3 ∣ n`, covering all 1,198 of the 3-divisible two-phase cases.

#### The defect

Write `D = qmax·n − a(n) = Σ (qmax − p_i)·L_i` over the non-terminal phases. `D` is nonnegative (this is the content of the terminal-gpf bound). For `3 ∣ n`, `3 ∣ a(n) ↔ 3 ∣ D` exactly, verified with no mismatch in the census — again a consistency check on a proved theorem, not evidence. `D = 0` characterizes the pure cases. `D` is small in practice (median 21,456 on `n ≤ 22,366`; `D ≤ 100` in 19.6% of cases), and `D mod 3` is near-equidistributed (`{0: 4,147, 1: 1,634, 2: 1,674}`). Nothing in the finite range forces `3 ∣ D`; this is the open analytic core of the `d = 3` problem in defect form.

#### Avoidance structure

Among the 3,308 avoiding cases (`3 ∣ n`, `3 ∤ a(n)`): the link `r(a(n)) = a(n−1)` is unbroken in 2,056 (62%) and broken in 1,252. No descent or recurrence structure was found. Avoiding runs at multiples of 3 reach length 15–16 in the census, so no finite-block covering argument exists in this range. **These are finite-data observations, not proofs** — they neither prove nor disprove that avoiding runs stay bounded.

## Pure-record exclusion by the previous-prime gap (December 18, 2026)

Three new `sorry`-free theorems in `OeisA233341.lean` formalize a clean necessary
condition for pure records:

- `zeroAfter_pure_gap`: let `q < P` be primes with **no prime strictly between them**,
  let `r` be the next prime after `P` (no prime in `(P, r)`), and let `P ≤ n` satisfy
  the window inequality `n + (P - q) < r`. Then `q * (n + (P - q))` reaches `0` after
  exactly `n` steps. The first `n - q` steps subtract `q` while the cofactor descends
  through the composites `P + 1, …, n + (P - q)`, landing on `P * q`, and the last
  `q` steps subtract `P`. Smoothness of the composite cofactors uses Bertrand's
  postulate (`r < 2P`) and the absence of primes in `(q, P)`: every prime divisor
  `q'` of a cofactor `c` satisfies `2q' ≤ c < r < 2P`, hence `q' < P`, hence
  `q' ≤ q`. Note the hypothesis that no prime lies strictly between `q` and `P` is
  essential; the naive size bound `n + g ≤ 2q + 1` is false in general, and the
  correct argument goes through the strict bound `q' < P` instead.
- `pure_gap_witness_lt`: the strict comparison `q * (n + (P - q)) < n * P`, since
  `n * P - q * (n + g) = (P - q)(n - q) > 0` for `g = P - q` and `q < n`.
- `isLeast_lt_pure_gap`: under those hypotheses every least witness satisfies
  `a(n) < n * P`, so depth `n` has **no pure least record**.

### The pure-record window

With `P = P(n)`, `q` the previous prime, `r` the next prime, and `g = P - q`: a pure
record `a(n) = nP` at `n ≥ 2` forces `n + g ≥ r`, i.e. `n` must lie in the window
`[r - g, r - 1]` of length `g` just below the next prime.

> **Finite-data caveat.** The following are exact finite-data observations on the
> census through `m ≤ 5·10⁸` (the 22,366 consecutive exact terms,
> `a(22,366) = 499,857,734`); none of them establishes unbounded behavior.

- The window condition applies at **9,067** indices `3 ≤ n ≤ 22,366` with
  `n + g < r`; in **every one** of them `a(n) < nP` holds, with zero exceptions —
  a consistency check on the proved theorem.
- All **3,477** pure records in the census satisfy `n + g ≥ r` with **zero
  exceptions**, including all **1,230** pure records with `3 ∣ n`. Direct exact-depth
  verification of the witness trajectory `q * (n + g)` confirmed exactly `n` steps
  on 100 sampled applicable indices.
- Inside the window, purity is far from automatic: only **26.1%** (3,477 of 13,297)
  of in-window indices are pure, and the rate stays flat (roughly 17–32%) at every
  position inside the window — purity is governed by minimality competition with
  non-pure witnesses, not by the window position alone. The purity rate among
  in-window indices with `3 ∣ n` is 26.4%, statistically indistinguishable.
- Simple primality restrictions do not yield a sufficient condition: `n + 1` prime
  gives 27.8% purity, `n + 2` prime 28.4%, `n` prime 9.3%.
- The gap witness itself is usually nearly optimal but rarely exact: `a(n)` equals
  the witness in only 8.7% of applicable cases, with mean ratio `a(n)/witness ≈ 0.999`.
- Among applicable indices with `3 ∣ n`, divisibility `3 ∣ a(n)` holds at 43.1%,
  close to the 40.6% base rate at multiples of 3 — the obstruction gives no direct
  divisibility leverage.

The window reformulation shifts the problem but does not solve it: a pure record with
`3 ∣ n` (which would immediately give `3 ∣ a(n)`) requires not just `n` in the window
but the absence of any smaller competing witness — precisely the minimality question
that makes the conjecture hard. Whether infinitely many window indices `n` with
`3 ∣ n` are pure remains open and is now the sharpest form of the `d = 3` bottleneck.

## Generalized two-phase ladders and window minimality (December 18, 2026)

### Lean-verified theorems

Three new `sorry`-free theorems in `OeisA233341.lean`:

- `zeroAfter_two_phase_ladder`: the generalized two-phase prime ladder. For primes
  `p < P` with `p ∣ t`, writing `c = P * (t / p)`, if every cofactor `c + i` for
  `1 ≤ i ≤ L` is `p`-smooth and every `1 ≤ j ≤ t` has all prime factors `≤ P`,
  then `m = p * L + P * t` reaches `0` after exactly `L + t` steps: `L` first-phase
  steps subtracting `p` descend the cofactor onto `P * t`, and the remaining `t`
  terminal steps subtract `P`. This strictly generalizes the earlier
  `zeroAfter_of_smooth_cofactors` (the case `t = p`).
- `zeroAfter_two_phase_ladder_of_le`: the special case `t ≤ P`, in which terminal
  smoothness is automatic since every `j ≤ t ≤ P` is trivially `P`-smooth.
- `isLeast_lt_two_phase_ladder`: pure-record obstruction — under the ladder
  hypotheses at depth `n = L + t`, every least witness satisfies `a(n) < n * P`,
  since the ladder value `p * L + P * t` is strictly smaller than `n * P` by
  `(P - p) * L > 0`.

### Finite-data observations

> **Finite-data caveat.** Everything in this subsection is an exact finite-data
> observation on the 22,366-term census (`a(22,366) = 499,857,734`); none of it
> establishes unbounded behavior or constitutes a proof.

- In-window indices with `3 ∣ n`: **4,662** total; **1,230 pure (26.4%)** and
  **3,432 non-pure**.
- Every non-pure in-window winner has first-phase prime `p0 < q` (the previous
  prime): **3,432 of 3,432** cases.
- Dominant terminal-prime-`P` two-phase winners have first-phase length `L0 ≤ 20`
  throughout the census, with `L0 = 1` in **1,122 of 2,608** cases.
- The original gap witness `q(n + g)` is exact for `a(n)` in **0 of 3,432** non-pure
  window cases at `3 ∣ n` — the two-phase ladder, not the gap witness, supplies the
  winning non-pure values.
- Two-phase winners with terminal `P`: `qmax = P` in **2,271 (66%)** and
  `qmax < P` in **1,161 (34%)** of cases.
- Universal transition divisibility `p_i ∣ c_{i+1}` observed at **40,997 of 40,997**
  phase transitions — a finite-census check of the existing general transition
  structure, not a new Lean theorem.
- The sharp two-phase criterion (`3 ∣ m ↔ q % 3 = p % 3 ∨ 3 ∣ L0`) had **0
  mismatches on 2,114 cases**; avoiding cases use both residues `{1, 2}` mod 3
  (**1,718 of 1,718** non-pure window cases), consistent with the proved theorems
  `avoid_three_both_residues_of_no_three` and `dvd_three_iff_two_phase`.
- The purity rate is flat at roughly **24–26%** across octaves and across window
  positions.

### Honest bottleneck statement

Purity at depth `n` requires the simultaneous nonexistence of **all** short
smooth-cofactor ladder witnesses — two-phase, recursive multi-phase, and gpf-drop —
and no local modular selector is known. This is a finite-data/structural
observation, not a proof of infinitude: the census constrains the shape of the
competition but says nothing about asymptotic behavior.

## Transition recurrences, multi-phase algebra, and negative propagation search (December 19, 2026)

### Lean-verified theorems

Two new `sorry`-free theorems in `OeisA233341.lean` generalize the two-phase
length criteria to arbitrary finite phase decompositions:

- `dvd_of_phase_lengths`: for any finite index set, if `d` divides every phase
  length `L i`, then `d` divides the weighted phase sum `Σ pᵢ·Lᵢ` — independent
  of ordering or primality of the phase primes.
- `dvd_three_iff_phase_weighted_sum`: an exact `iff` criterion. If
  `m = Σ pᵢ·Lᵢ`, then `3 ∣ m` if and only if the weighted residue sum
  `Σ (pᵢ % 3)·(Lᵢ % 3) % 3` vanishes modulo 3 — pure algebra needing no
  constancy or ordering assumptions on the phases.

### Negative propagation search (finite data only)

> **Finite-data caveat.** Everything in the remainder of this section is a
> finite-data observation on the exact 22,366-term census
> (`a(22,366) = 499,857,734`); none of it establishes any unbounded behavior,
> and none of it is a proof or disproof of the conjecture.

A systematic search for deterministic propagation of 3-divisibility — rules of
the form "`3 ∣ a(n)` forces `3 ∣ a(n + k)`" for steps `k ∈ {1, 2, 3}` (in
particular the `n + 3`, `2n`, `3n` rescalings suggested by congruence forcing) —
came back **negative**: no such deterministic rule exists in the census, even
when restricted to forced congruence classes (fixed residue of `n` modulo small
moduli or fixed phase-residue configurations). Pure extension
(`a(n+1) = p·(n+1)` continuing a pure record `a(n) = p·n`) remains the only
mechanism with high coverage (~90% success on eligible indices), but its roughly
10% exception rate persists across octaves rather than decaying. These are
finite-range facts only; they neither prove nor disprove that some propagation
rule holds asymptotically, and they are **not** evidence for or against the
conjecture itself — only a negative result on the specific elementary
propagation routes tested.
## Sylvester-type covering bounds and first-phase-prime exclusion (December 18, 2026)

### Lean-verified theorems

Six new `sorry`-free theorems in `OeisA233341.lean` establish elementary
Sylvester–Schur-type phase-length bounds and their depth-divisibility
corollaries:

- `exists_dvd_of_mem_Icc_add`: covering lemma — among any `q` consecutive
  integers `c + 1, …, c + q` one is divisible by `q`.
- `smooth_interval_lt_prime`: a covering interval of `p`-smooth consecutive
  integers satisfies `L < q` or `q ≤ p` for every prime `q`; the full
  Sylvester–Schur theorem is not in Mathlib, but the elementary covering
  argument suffices for this weaker form.
- `two_phase_ladder_length_lt_prime`: conditional sharp bound — every
  `p`-smooth covering interval satisfies `L < q` for every prime `q > p`,
  so `L` is smaller than the least prime above `p`.
- `two_phase_ladder_length_lt_two_mul`: unconditional Bertrand corollary —
  `L < 2·p` for every `p`-smooth covering interval.
- `two_phase_ladder_prime_not_dvd_depth`: in the strict two-phase ladder
  regime `p ∣ t` with `L < p`, the first-phase prime `p` cannot divide the
  depth `n = L + t` (else `p ∣ L` with `0 < L < p`).
- `first_prime_ne_three_of_dvd_three_depth`: corollary — if `3` divides the
  depth `n` in that regime, the first-phase step prime is not `3`.

### Census confrontation (finite data only)

> **Finite-data caveat.** The following are observations on the exact census
> of least terms only; they concern no asymptotic behavior and neither prove
> nor disprove any part of the conjecture.

- The first-phase covering bound was checked against every strict two-phase
  record in the census: the first-phase length `L₀` is strictly below the
  next prime above the first-phase prime `p₀` in **zero violations**, exactly
  as the verified theorem requires.
- Consistently with `two_phase_ladder_prime_not_dvd_depth`, `p₀` does not
  divide the depth `n` for any strict two-phase record in the census.
- The `p₀ ≠ 3` corollary is practically vacuous in the finite data: first
  phases with step prime `p = 3` are nearly absent among strict two-phase
  records, so the exclusion does not yet yield any new `3`-divisibility
  forcing mechanism. No new deterministic route to `3 ∣ a(n)` emerged from
  combining the covering bounds with phase-residue data — a negative
  exploitation result for these elementary bounds in this finite range.

## Full Sylvester–Schur formalization (December 19, 2026)

The full Sylvester–Schur theorem — for `n ≥ 2k > 0`, the binomial coefficient
`n.choose k` has a prime divisor exceeding `k` — is now formalized from scratch
in `OeisA233341.lean` (namespace `OeisA233341.Sylvester`, adapted from
FormalBook Chapter 3, Sylvester.lean, Copyright 2022 Moritz Firsching,
AItoBit, Apache 2.0):

- `Sylvester.exists_prime_gt_dvd_choose`: the full Sylvester–Schur theorem.
  Small cases `n < 4096` are dispatched by a kernel-checked finite computation
  (`decide +kernel`, no `native_decide`): the theorems `primes_ok` and
  `check_ok` certify the prime table below `4096` and a witness search over
  every `n < 4096` and `1 ≤ k ≤ n/2`. Large `n` use the Erdős
  prime-factorization estimates `choose n k ≤ n^{π(√n)} · 4^{min k (n/3)}`
  against elementary lower bounds.
- `smooth_interval_prime_gt_length_of_binom`,
  `smooth_interval_prime_gt_length_of_pos`, and the main consequence
  `smooth_interval_prime_gt_length`: if `c + 1, …, c + L` are all `p`-smooth
  and `c ≥ L`, then `L < p`. **Caveat:** the hypothesis `c ≥ L` is required —
  smooth blocks that start below their own length (in particular blocks
  starting at `c = 0`, i.e. initial segments `1, …, L`) are not covered, since
  the proof applies Sylvester–Schur to `(c + L).choose L` and needs the block
  to lie in the upper binomial regime.
- `two_phase_ladder_prime_not_dvd_depth_of_smooth`: unconditional
  first-phase-prime depth exclusion — in the strict two-phase ladder regime,
  the first-phase prime `p` cannot divide the depth `n`, now without the
  separate `L < p` hypothesis (it follows from smoothness).
- `first_prime_ne_three_of_dvd_three_depth_of_smooth`: unconditional
  corollary — if `3` divides the depth `n` in that regime, the first-phase
  step prime is not `3`.

All proofs are `sorry`-free and verified by the Lean 4 kernel; the finite
computation uses `decide +kernel` only.
