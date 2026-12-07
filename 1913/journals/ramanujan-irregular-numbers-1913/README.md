# Irregular numbers

> This formalization is of the published version of the paper (DOI `10.18311/jims/1913/17739`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Srinivasa Ramanujan, *Irregular numbers*, *Journal of the Indian Mathematical Society*, Vol. V (1913), pp. 105–106 (Public Domain, DOI `10.18311/jims/1913/17739`), covering Sections 1–8 and Equations (1)–(15).

## Source & Attribution

- **Source:** Srinivasa Ramanujan, *Irregular numbers*, *Journal of the Indian Mathematical Society*, vol. 5 (1913), pp. 105–106 — <https://doi.org/10.18311/jims/1913/17739>
- **License:** `LicenseRef-PublicDomain` (public domain worldwide; Lean 4 formalization licensed under Apache-2.0)

## Main Results

- `eq1_euler_product_inv_sub`: Section 1, Equation (1)
- `eq2_euler_product_inv_add`: Section 2, Equation (2)
- `eq3_euler_product_zeta_inv`: Section 3, Equation (3)
- `eq4_euler_product_one_add`: Section 3, Equation (4)
- `eq5_example_one_add_sq`: Section 3, Equation (5)
- `eq6_example_one_add_pow_four`: Section 3, Equation (6)
- `zetaNat_two`, `zetaNat_four`, `zetaNat_eight`: Section 3 values $S_2 = \pi^2/6$, $S_4 = \pi^4/90$, $S_8 = \pi^8/9450$
- `sec4_sum_odd_primeCount`: Section 4 identity for numbers with an odd number of prime divisors (with multiplicity)
- `eq7_example_odd_primeCount_sq`: Section 4, Equation (7)
- `eq8_example_odd_primeCount_pow_four`: Section 4, Equation (8)
- `eq9_euler_product_squarefree_add`: Section 5, Equation (9)
- `eq10_euler_product_squarefree_sub`: Section 5, Equation (10)
- `eq11_sum_squarefree`: Section 6, Equation (11)
- `eq12_sum_squarefree_odd_primeCount`: Section 7, Equation (12)
- `eq13_example_squarefree_odd_sq`: Section 7, Equation (13)
- `eq14_example_squarefree_odd_pow_four`: Section 7, Equation (14)
- `eq15_sum_not_squarefree`: Section 8, Equation (15)
- `nonvacuity_witness`: non-vacuity and nonzero evaluation witness

## Formalization Notes

- **Multiplicative extension and prime-divisor count**: `primeProdExt a : ℕ →*₀ ℝ` extends `a : ℕ → ℝ` from primes to all natural numbers (`0 ↦ 0`, `1 ↦ 1`, products over `n.primeFactorsList` with multiplicity), and `primeCount n` counts prime divisors with multiplicity ($\Omega(n)$), which agrees with the number of distinct prime divisors ($\omega(n)$) whenever `Squarefree n`.
- **Convergence and domain hypotheses**: Equations (1) and (2) assume absolute summability `Summable (fun n => ‖primeProdExt a n‖)`, which implies `|a p| < 1` for every prime `p` (`abs_lt_one_of_summable_primeProdExt`), matching Section 1's assumption that the terms $a_p$ are less than unity. Equations (9) and (10) assume absolute summability over squarefree indices. Equations (3)–(8) and (11)–(15) assume `2 ≤ n` so that $S_n$ (`zetaNat n`) converges and satisfies `1 < zetaNat n`.
- **Totalization guards**: `zetaNat n`, `invPowHom`, and `eq15_sum_not_squarefree` (`k ≠ 0 ∧ ¬ Squarefree k`) explicitly exclude `k = 0` by predicate rather than relying on `1 / 0 = 0`, matching the positive-integer series $S_n = \sum_{k=1}^\infty k^{-n}$ and Section 8's index set of composite numbers having at least two equal prime divisors ($4, 8, 9, 12, \dots$; verified by `composite_of_ne_zero_not_squarefree`).
- Formalized in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero custom axioms.
