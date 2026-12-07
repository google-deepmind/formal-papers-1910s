# On the number of divisors of a number

> This formalization is of the published version of the paper — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Srinivasa Ramanujan, *"On the number of divisors of a number"*, *Journal of the Indian Mathematical Society*, vol. 7 (1915), pp. 131–133 (Public Domain).

## Source & Attribution

- **Source:** Srinivasa Ramanujan, *On the number of divisors of a number*, *Journal of the Indian Mathematical Society*, vol. 7 (1915), pp. 131–133 — <https://ramanujan.sirinudi.org/Volumes/published/ram08.html>
- **License:** `LicenseRef-PublicDomain` (public domain worldwide; Lean 4 formalization licensed under Apache-2.0)

## Main Results

- **Section 1 (Equations (1)–(2))**: `card_divisors_le_sqrt_eq_ge_sqrt`, `card_divisors_lt_two_mul_sqrt` ($d(N) < 2\sqrt{N}$ for all $N \ge 1$)
- **Section 2 (Equations (3)–(5))**: `card_divisors_eq_prod_succ_factorization`, `am_gm_prime_divisors_strict`, `card_divisors_lt_known_primes` (and non-strict `card_divisors_le_known_primes` for $n \ge 1$)
- **Section 3 (Equations (6)–(9))**: `compressedNumber_le`, `card_divisors_compressedNumber`, `card_divisors_compressedNumber_lt`, `card_divisors_lt_known_num_primes` (and non-strict `card_divisors_le_known_num_primes` for $n \ge 1$)
- **Section 4 (Equations (10)–(16))**: `card_divisors_div_rpow_eq_prod`, `factor_le_one_of_gt_x`, `card_divisors_div_rpow_le_prod_primesLE`, `card_divisors_div_rpow_le_pow_primeCount`, `card_divisors_le_subst_h`, `card_divisors_lt_two_rpow_mul_log_pow` ($d(N) < 2^{\log N / \log x} (\log x)^{\omega(x)}$ for $x \ge 6.05$)
- **Section 5 (Equations (17)–(20))**: `primeCountReal_isBigO`, `log_ramanujanX_sub_log_log_isBigO`, `log_div_log_ramanujanX_isBigO`, `primeCountReal_mul_log_log_isBigO`, `log_card_divisors_asymptotic_bound`, `log_card_divisors_eventually_lt`

## Formalization Notes

- **Boundary precision for $n = 1$ prime divisor (Equations (4)–(5); Equations (8)–(9))**: In Sections 2 and 3, Ramanujan writes strict inequalities assuming the AM–GM terms $(1 + a_i)\log p_i$ are unequal positive numbers. When $N$ has only $n = 1$ prime factor ($N = p^a$, e.g. $N = 2$), there is a single term and equality holds in (4)–(5) (and in (8)–(9) when $N = 2^a$), while for $n = 0$ ($N = 1$) the formulas divide by $n = 0$. The boundary equalities at $N = 2$ are witnessed by `card_divisors_eq_known_primes_two` and `card_divisors_eq_known_num_primes_two`. Accordingly, the strict inequalities (`am_gm_prime_divisors_strict`, `card_divisors_lt_known_primes`, `card_divisors_compressedNumber_lt`, `card_divisors_lt_known_num_primes`) take `2 ≤ N.primeFactors.card`, while `card_divisors_le_known_primes` and `card_divisors_le_known_num_primes` cover all `1 ≤ N.primeFactors.card`.
- **Domain and totalization guards**: Throughout Sections 1–4, "a number" / integer $N$ is formalized as a positive integer (`1 ≤ N` or `N ≠ 0`), guarding Lean's totalizations `Nat.divisors 0 = ∅` and `Real.log 0 = 0`. In Section 4, `x ^ h = 2` with `0 < h` and `0 < x` implies `1 < x` (taken directly as `hx : 1 < x`). In Section 5, Equation (20) is proved both with a big-$O$ remainder (`log_card_divisors_asymptotic_bound`) and with an explicit positive constant (`log_card_divisors_eventually_lt`), with `log d(N)` and `log log N` guarded by `atTop`.
- Formalized in Lean 4 (`v4.36.0`) under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero custom axioms.
