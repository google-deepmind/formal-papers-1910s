/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.EulerProduct.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Factors
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic

/-!
# Irregular Numbers (Ramanujan, 1913)

Formalization of Srinivasa Ramanujan, *Irregular numbers*, Journal of the Indian Mathematical
Society, Vol. V (1913), pp. 105–106, covering Sections 1–8 and Equations (1)–(15).
-/

public section

namespace Papers.ramanujan_irregular_numbers_1913

/-! ### Core definitions -/

/-- Number of prime divisors of `n` counted with multiplicity (`Ω(n)`), equal to
`n.primeFactorsList.length`. For squarefree `n`, this equals the number of distinct prime
divisors `ω(n)`. -/
def primeCount (n : ℕ) : ℕ :=
  n.primeFactorsList.length

/-- `primeCount 0 = 0`. -/
theorem primeCount_zero : primeCount 0 = 0 := by
  simp [primeCount]

/-- `primeCount 1 = 0`. -/
theorem primeCount_one : primeCount 1 = 0 := by
  simp [primeCount]

/-- Value of `primeCount` at a prime `p` is `1`. -/
theorem primeCount_prime {p : ℕ} (hp : p.Prime) : primeCount p = 1 := by
  simp [primeCount, Nat.primeFactorsList_prime hp]

/-- Additivity of `primeCount` on nonzero products. -/
theorem primeCount_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primeCount (a * b) = primeCount a + primeCount b := by
  simpa [primeCount] using (Nat.perm_primeFactorsList_mul ha hb).length_eq

/-- Completely multiplicative real-valued function extending `a : ℕ → ℝ` from primes to all
natural numbers: `0 ↦ 0`, `1 ↦ 1`, and for `n ≠ 0`, the product of `a p` over the prime
factorization of `n` with multiplicity. -/
def primeProdExtFun (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (n.primeFactorsList.map a).prod

/-- Multiplicativity of `primeProdExtFun` on all natural numbers. -/
private lemma primeProdExtFun_mul (a : ℕ → ℝ) (m n : ℕ) :
    primeProdExtFun a (m * n) = primeProdExtFun a m * primeProdExtFun a n := by
  by_cases hm : m = 0
  · subst hm
    simp [primeProdExtFun]
  by_cases hn : n = 0
  · subst hn
    simp [primeProdExtFun]
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  simp only [primeProdExtFun, hm, hn, hmn, ↓reduceIte]
  rw [((Nat.perm_primeFactorsList_mul hm hn).map a).prod_eq, List.map_append, List.prod_append]

/-- `primeProdExt a : ℕ →*₀ ℝ` packages `primeProdExtFun a` as a `MonoidWithZeroHom`. -/
def primeProdExt (a : ℕ → ℝ) : ℕ →*₀ ℝ where
  toFun := primeProdExtFun a
  map_zero' := by simp [primeProdExtFun]
  map_one' := by simp [primeProdExtFun]
  map_mul' := primeProdExtFun_mul a

/-- Value of `primeProdExt a` at a prime `p` is `a p`. -/
theorem primeProdExt_prime (a : ℕ → ℝ) {p : ℕ} (hp : p.Prime) :
    primeProdExt a p = a p := by
  simp [primeProdExt, primeProdExtFun, hp.ne_zero, Nat.primeFactorsList_prime hp]

/-- Negating the sequence `a` multiplies `primeProdExt a n` by `(-1) ^ primeCount n`. -/
theorem primeProdExt_neg (a : ℕ → ℝ) (n : ℕ) :
    primeProdExt (fun k => -a k) n = (-1 : ℝ) ^ primeCount n * primeProdExt a n := by
  by_cases hn : n = 0
  · simp [hn]
  · dsimp [primeProdExt, primeProdExtFun, primeCount]
    simp only [hn, ↓reduceIte]
    rw [show (fun k => -a k) = Neg.neg ∘ a from rfl, ← List.map_map, List.prod_map_neg,
      List.length_map]

/-- If `primeProdExt a` is norm-summable, then `|a p| < 1` for every prime `p`, matching
Ramanujan's Section 1 assumption that `a_p` is less than unity. -/
theorem abs_lt_one_of_summable_primeProdExt (a : ℕ → ℝ)
    (hsum : Summable (fun n => ‖primeProdExt a n‖)) {p : ℕ} (hp : p.Prime) : |a p| < 1 := by
  have hcomp : Summable (fun k : ℕ => ‖a p‖ ^ k) := by
    refine (hsum.comp_injective fun i j hij =>
      Nat.pow_right_injective hp.two_le hij).congr fun k => ?_
    simp [primeProdExt_prime a hp]
  simpa only [Real.norm_eq_abs, abs_abs] using (summable_geometric_iff_norm_lt_one.mp hcomp)

/-- The Riemann zeta value at a natural number `n`: `S_n = ∑_{k=1}^∞ 1 / k^n` (Section 3),
with the `k = 0` term explicitly guarded to `0`. -/
noncomputable def zetaNat (n : ℕ) : ℝ :=
  ∑' k : ℕ, if k = 0 then 0 else (1 : ℝ) / (k : ℝ) ^ n

/-- For `1 ≤ n`, `zetaNat n` agrees with the unguarded Mathlib `tsum` over `ℕ`. -/
theorem zetaNat_eq_tsum {n : ℕ} (hn : 1 ≤ n) :
    zetaNat n = ∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ n := by
  refine tsum_congr fun k => ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp [zero_pow (by omega : n ≠ 0)]
  · simp [hk]

/-- The completely multiplicative homomorphism `k ↦ 1 / k^n` (`0 ↦ 0`) for `n ≠ 0`. -/
noncomputable def invPowHom {n : ℕ} (_hn : n ≠ 0) : ℕ →*₀ ℝ where
  toFun k := if k = 0 then 0 else (1 : ℝ) / (k : ℝ) ^ n
  map_zero' := by simp
  map_one' := by simp
  map_mul' a b := by
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    simp only [ha, hb, hab, ↓reduceIte]
    push_cast
    rw [mul_pow, one_div_mul_one_div]

/-- Value of `invPowHom` at `k ≠ 0`. -/
theorem invPowHom_apply_of_ne_zero {n : ℕ} (hn : n ≠ 0) {k : ℕ} (hk : k ≠ 0) :
    invPowHom hn k = (1 : ℝ) / (k : ℝ) ^ n := by
  simp [invPowHom, hk]

/-- `primeProdExt` applied to `k ↦ 1 / k^n` coincides with `k ↦ 1 / k^n` for `n ≠ 0`
(and equals `0` at `k = 0`). -/
theorem primeProdExt_invPow {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    primeProdExt (fun p => (1 : ℝ) / (p : ℝ) ^ n) k = (1 : ℝ) / (k : ℝ) ^ n := by
  by_cases hk : k = 0
  · subst hk
    simp [primeProdExt, primeProdExtFun, zero_pow hn]
  · dsimp [primeProdExt, primeProdExtFun]
    rw [ite_eq_right hk]
    have hmap : k.primeFactorsList.map (fun (p : ℕ) => (1 : ℝ) / (p : ℝ) ^ n) =
        k.primeFactorsList.map (invPowHom hn) := by
      refine List.map_congr_left fun p hp => ?_
      exact (invPowHom_apply_of_ne_zero hn (Nat.prime_of_mem_primeFactorsList hp).ne_zero).symm
    rw [hmap, ← map_list_prod, Nat.prod_primeFactorsList hk, invPowHom_apply_of_ne_zero hn hk]

/-! ### Helper lemmas on summability, positivity, and special values -/

/-- Absolute summability of `k ↦ 1 / k^n` for `2 ≤ n`. -/
private lemma summable_norm_invPow {n : ℕ} (hn : 2 ≤ n) :
    Summable (fun k : ℕ => ‖(1 : ℝ) / (k : ℝ) ^ n‖) := by
  have h : (fun k : ℕ => ‖(1 : ℝ) / (k : ℝ) ^ n‖) = fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ n := by
    ext k
    exact Real.norm_of_nonneg (by positivity)
  rw [h, Real.summable_one_div_nat_pow]
  omega

/-- Summability of `k ↦ 1 / k^n` for `2 ≤ n`. -/
private lemma summable_invPow {n : ℕ} (hn : 2 ≤ n) :
    Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ n) :=
  (summable_norm_invPow hn).of_norm

/-- Strict positivity `1 < zetaNat n` for `2 ≤ n` (hence `zetaNat n ≠ 0`). -/
theorem one_lt_zetaNat {n : ℕ} (hn : 2 ≤ n) : 1 < zetaNat n := by
  rw [zetaNat_eq_tsum (by omega)]
  have hle : ∑ k ∈ ({1, 2} : Finset ℕ), (1 : ℝ) / (k : ℝ) ^ n ≤
      ∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ n :=
    (summable_invPow hn).sum_le_tsum {1, 2} (fun k _ => by positivity)
  have hsum : ∑ k ∈ ({1, 2} : Finset ℕ), (1 : ℝ) / (k : ℝ) ^ n = 1 + 1 / (2 : ℝ) ^ n := by
    simp
  have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ n := by positivity
  linarith

/-- `zetaNat n ≠ 0` for `2 ≤ n`. -/
theorem zetaNat_ne_zero {n : ℕ} (hn : 2 ≤ n) : zetaNat n ≠ 0 :=
  (zero_lt_one.trans (one_lt_zetaNat hn)).ne'

/-- Section 3: `S_2 = π^2 / 6`. -/
theorem zetaNat_two : zetaNat 2 = Real.pi ^ 2 / 6 := by
  rw [zetaNat_eq_tsum (by decide)]
  exact hasSum_zeta_two.tsum_eq

/-- Section 3: `S_4 = π^4 / 90`. -/
theorem zetaNat_four : zetaNat 4 = Real.pi ^ 4 / 90 := by
  rw [zetaNat_eq_tsum (by decide)]
  exact hasSum_zeta_four.tsum_eq

/-- Bernoulli number `B_8 = -1 / 30` (used to evaluate `S_8`). -/
private lemma bernoulli_eight : bernoulli 8 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num)]
  have h0 : bernoulli' 0 = 1 := bernoulli'_zero
  have h1 : bernoulli' 1 = 1 / 2 := bernoulli'_one
  have h2 : bernoulli' 2 = 1 / 6 := bernoulli'_two
  have h3 : bernoulli' 3 = 0 := bernoulli'_three
  have h4 : bernoulli' 4 = -1 / 30 := bernoulli'_four
  have h5 : bernoulli' 5 = 0 := by
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, Nat.choose, h0, h1, h2, h3, h4]
  have h6 : bernoulli' 6 = 1 / 42 := by
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, Nat.choose, h0, h1, h2, h3, h4, h5]
  have h7 : bernoulli' 7 = 0 := by
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, Nat.choose, h0, h1, h2, h3, h4, h5, h6]
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Nat.choose, h0, h1, h2, h3, h4, h5, h6, h7]

/-- Section 3: `S_8 = π^8 / 9450`. -/
theorem zetaNat_eight : zetaNat 8 = Real.pi ^ 8 / 9450 := by
  have h := (hasSum_zeta_nat (by norm_num : (4 : ℕ) ≠ 0)).tsum_eq
  rw [zetaNat_eq_tsum (by decide),
    show (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 8) = ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * 4) from rfl, h]
  norm_num [bernoulli_eight, Nat.factorial]
  ring

/-! ### Section 1 & Section 2: General Euler product identities (1) and (2) -/

/-- Section 1, Equation (1) (`HasProd` form):
`∏_p (1 - a_p)⁻¹ = ∑_n primeProdExt a n`. -/
private lemma eq1_hasProd (a : ℕ → ℝ) (hsum : Summable (fun n => ‖primeProdExt a n‖)) :
    HasProd (fun p : Nat.Primes => (1 - a p)⁻¹) (∑' n : ℕ, primeProdExt a n) := by
  have h := EulerProduct.eulerProduct_completely_multiplicative_hasProd hsum
  convert h using 1
  ext p
  rw [primeProdExt_prime a p.prop]

/-- Section 1, Equation (1):
`∏_{p prime} (1 - a_p)⁻¹ = 1 + a_2 + a_3 + a_2^2 + a_5 + a_2 a_3 + …`. -/
theorem eq1_euler_product_inv_sub (a : ℕ → ℝ)
    (hsum : Summable (fun n => ‖primeProdExt a n‖)) :
    ∏' p : Nat.Primes, (1 - a p)⁻¹ = ∑' n : ℕ, primeProdExt a n :=
  (eq1_hasProd a hsum).tprod_eq

/-- Section 2, Equation (2) (`HasProd` form):
`∏_p (1 + a_p)⁻¹ = ∑_n (-1)^{Ω(n)} primeProdExt a n`. -/
private lemma eq2_hasProd (a : ℕ → ℝ) (hsum : Summable (fun n => ‖primeProdExt a n‖)) :
    HasProd (fun p : Nat.Primes => (1 + a p)⁻¹)
      (∑' n : ℕ, (-1 : ℝ) ^ primeCount n * primeProdExt a n) := by
  have hsum' : Summable (fun n => ‖primeProdExt (fun k => -a k) n‖) := by
    simpa only [primeProdExt_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] using
      hsum
  have h := eq1_hasProd (fun k => -a k) hsum'
  simpa only [sub_neg_eq_add, primeProdExt_neg] using h

/-- Section 2, Equation (2):
`∏_{p prime} (1 + a_p)⁻¹ = 1 - a_2 - a_3 + a_2^2 - a_5 + a_2 a_3 - …`,
where the sign is negative whenever a term contains an odd number of prime subscripts. -/
theorem eq2_euler_product_inv_add (a : ℕ → ℝ)
    (hsum : Summable (fun n => ‖primeProdExt a n‖)) :
    ∏' p : Nat.Primes, (1 + a p)⁻¹ =
      ∑' n : ℕ, (-1 : ℝ) ^ primeCount n * primeProdExt a n :=
  (eq2_hasProd a hsum).tprod_eq

/-! ### Section 3: Euler products for `1 / S_n` and `S_n / S_{2n}`, Equations (3)–(6) -/

/-- Section 3, Equation (3) (`HasProd` form):
`∏_p (1 - 1 / p^n) = 1 / S_n`. -/
private lemma eq3_hasProd {n : ℕ} (hn : 2 ≤ n) :
    HasProd (fun p : Nat.Primes => 1 - (1 : ℝ) / (p : ℝ) ^ n) (zetaNat n)⁻¹ := by
  have hn0 : n ≠ 0 := by omega
  have hsum : Summable (fun k => ‖primeProdExt (fun p => (1 : ℝ) / (p : ℝ) ^ n) k‖) := by
    simp_rw [primeProdExt_invPow hn0]
    exact summable_norm_invPow hn
  have h1 := eq1_hasProd (fun p => (1 : ℝ) / (p : ℝ) ^ n) hsum
  have htsum : ∑' k : ℕ, primeProdExt (fun p => (1 : ℝ) / (p : ℝ) ^ n) k = zetaNat n := by
    simp_rw [primeProdExt_invPow hn0]
    exact (zetaNat_eq_tsum (by omega)).symm
  rw [htsum] at h1
  exact (Filter.Tendsto.inv₀ h1 (zetaNat_ne_zero hn)).congr
    (fun s => by simp only [Finset.prod_inv_distrib, inv_inv])

/-- Section 3, Equation (3):
`(1 - 1/2^n)(1 - 1/3^n)(1 - 1/5^n)(1 - 1/7^n)⋯ = 1 / S_n`. -/
theorem eq3_euler_product_zeta_inv {n : ℕ} (hn : 2 ≤ n) :
    ∏' p : Nat.Primes, (1 - (1 : ℝ) / (p : ℝ) ^ n) = (zetaNat n)⁻¹ :=
  (eq3_hasProd hn).tprod_eq

/-- Section 3, Equation (4) (`HasProd` form):
`∏_p (1 + 1 / p^n) = S_n / S_{2n}`. -/
private lemma eq4_hasProd {n : ℕ} (hn : 2 ≤ n) :
    HasProd (fun p : Nat.Primes => 1 + (1 : ℝ) / (p : ℝ) ^ n)
      (zetaNat n / zetaNat (2 * n)) := by
  have h1 := eq3_hasProd (by omega : 2 ≤ 2 * n)
  have h2 := eq3_hasProd hn
  have hdiv : HasProd (fun p : Nat.Primes =>
      (1 - (1 : ℝ) / (p : ℝ) ^ (2 * n)) / (1 - (1 : ℝ) / (p : ℝ) ^ n))
      ((zetaNat (2 * n))⁻¹ / (zetaNat n)⁻¹) := by
    rw [HasProd] at h1 h2 ⊢
    exact (h1.div h2 (inv_ne_zero (zetaNat_ne_zero hn))).congr fun s => by
      simp only [Pi.div_apply, Finset.prod_div_distrib]
  have hlim : (zetaNat (2 * n))⁻¹ / (zetaNat n)⁻¹ = zetaNat n / zetaNat (2 * n) := by
    rw [div_inv_eq_mul, inv_mul_eq_div]
  have hfun : (fun p : Nat.Primes =>
      (1 - (1 : ℝ) / (p : ℝ) ^ (2 * n)) / (1 - (1 : ℝ) / (p : ℝ) ^ n)) =
      (fun p : Nat.Primes => 1 + (1 : ℝ) / (p : ℝ) ^ n) := by
    funext p
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.one_lt
    have hpn : (1 : ℝ) < (p : ℝ) ^ n := one_lt_pow₀ hp1 (by omega)
    have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := zero_lt_one.trans hpn
    have hne : 1 - (1 : ℝ) / (p : ℝ) ^ n ≠ 0 := by
      have : (1 : ℝ) / (p : ℝ) ^ n < 1 := (div_lt_one hpn_pos).mpr hpn
      linarith
    rw [div_eq_iff hne]
    have hpow : (p : ℝ) ^ (2 * n) = ((p : ℝ) ^ n) ^ 2 := by rw [mul_comm, pow_mul]
    rw [hpow]
    field_simp
    ring
  rwa [hfun, hlim] at hdiv

/-- Section 3, Equation (4):
`(1 + 1/2^n)(1 + 1/3^n)(1 + 1/5^n)(1 + 1/7^n)⋯ = S_n / S_{2n}`. -/
theorem eq4_euler_product_one_add {n : ℕ} (hn : 2 ≤ n) :
    ∏' p : Nat.Primes, (1 + (1 : ℝ) / (p : ℝ) ^ n) = zetaNat n / zetaNat (2 * n) :=
  (eq4_hasProd hn).tprod_eq

/-- Section 3, Example (i), Equation (5):
`(1 + 1/2^2)(1 + 1/3^2)(1 + 1/5^2)⋯ = 15 / π^2`. -/
theorem eq5_example_one_add_sq :
    ∏' p : Nat.Primes, (1 + (1 : ℝ) / (p : ℝ) ^ 2) = 15 / Real.pi ^ 2 := by
  rw [eq4_euler_product_one_add (le_refl 2)]
  rw [show (2 : ℕ) * 2 = 4 from rfl, zetaNat_two, zetaNat_four]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Section 3, Example (ii), Equation (6):
`(1 + 1/2^4)(1 + 1/3^4)(1 + 1/5^4)⋯ = 105 / π^4`. -/
theorem eq6_example_one_add_pow_four :
    ∏' p : Nat.Primes, (1 + (1 : ℝ) / (p : ℝ) ^ 4) = 105 / Real.pi ^ 4 := by
  rw [eq4_euler_product_one_add (by norm_num : 2 ≤ 4)]
  rw [show (2 : ℕ) * 4 = 8 from rfl, zetaNat_four, zetaNat_eight]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-! ### Section 4: Sum over numbers with an odd number of prime divisors, Equations (7)–(8) -/

/-- Auxiliary identity from Section 2 and Equation (4):
`∑_k (-1)^{Ω(k)} / k^n = S_{2n} / S_n`. -/
private lemma tsum_liouville_invPow {n : ℕ} (hn : 2 ≤ n) :
    ∑' k : ℕ, (-1 : ℝ) ^ primeCount k * ((1 : ℝ) / (k : ℝ) ^ n) =
      zetaNat (2 * n) / zetaNat n := by
  have hn0 : n ≠ 0 := by omega
  have hsum : Summable (fun k : ℕ => ‖primeProdExt (fun p => (1 : ℝ) / (p : ℝ) ^ n) k‖) := by
    have hfun : (fun k : ℕ => ‖primeProdExt (fun p => (1 : ℝ) / (p : ℝ) ^ n) k‖) =
        (fun k : ℕ => ‖(1 : ℝ) / (k : ℝ) ^ n‖) := by
      funext k
      rw [primeProdExt_invPow hn0]
    rw [hfun]
    exact summable_norm_invPow hn
  have h1 := eq2_hasProd (fun p => (1 : ℝ) / (p : ℝ) ^ n) hsum
  have htsum : (∑' k : ℕ, (-1 : ℝ) ^ primeCount k *
      primeProdExt (fun p => (1 : ℝ) / (p : ℝ) ^ n) k) =
      ∑' k : ℕ, (-1 : ℝ) ^ primeCount k * ((1 : ℝ) / (k : ℝ) ^ n) := by
    congr 1
    funext k
    rw [primeProdExt_invPow hn0]
  rw [htsum] at h1
  have hne : zetaNat n / zetaNat (2 * n) ≠ 0 :=
    div_ne_zero (zetaNat_ne_zero hn) (zetaNat_ne_zero (by omega))
  have h2 : HasProd (fun p : Nat.Primes => (1 + (1 : ℝ) / (p : ℝ) ^ n)⁻¹)
      (zetaNat n / zetaNat (2 * n))⁻¹ := by
    have h4 := Filter.Tendsto.inv₀ (eq4_hasProd hn) hne
    have heq : (fun s : Finset Nat.Primes => (∏ p ∈ s, (1 + (1 : ℝ) / (p : ℝ) ^ n))⁻¹) =
        (fun s : Finset Nat.Primes => ∏ p ∈ s, (1 + (1 : ℝ) / (p : ℝ) ^ n)⁻¹) := by
      funext s
      exact (Finset.prod_inv_distrib (s := s) (f := fun p : Nat.Primes => 1
          + (1 : ℝ) / (p : ℝ) ^ n)).symm
    rw [heq] at h4
    exact h4
  exact (h1.unique h2).trans (inv_div _ _)

/-- Section 4 (main identity):
`1/2^n + 1/3^n + 1/5^n + 1/7^n + 1/8^n + 1/11^n + 1/12^n + ⋯ = (S_n^2 - S_{2n}) / (2 S_n)`,
summed over natural numbers with an odd number of prime divisors (counted with multiplicity). -/
theorem sec4_sum_odd_primeCount {n : ℕ} (hn : 2 ≤ n) :
    ∑' k : ℕ, (if Odd (primeCount k) then (1 : ℝ) / (k : ℝ) ^ n else 0) =
      (zetaNat n ^ 2 - zetaNat (2 * n)) / (2 * zetaNat n) := by
  have hsum1 : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ n) := summable_invPow hn
  have hsum2 : Summable (fun k : ℕ => (-1 : ℝ) ^ primeCount k * ((1 : ℝ) / (k : ℝ) ^ n)) := by
    refine Summable.of_norm ?_
    simpa only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] using
      summable_norm_invPow hn
  have hterm : ∀ k : ℕ,
      (if Odd (primeCount k) then (1 : ℝ) / (k : ℝ) ^ n else 0) =
        (1 / 2 : ℝ) *
          ((1 : ℝ) / (k : ℝ) ^ n - (-1 : ℝ) ^ primeCount k * ((1 : ℝ) / (k : ℝ) ^ n)) := by
    intro k
    split_ifs with h
    · rw [h.neg_one_pow]
      ring
    · rw [(Nat.not_odd_iff_even.mp h).neg_one_pow]
      ring
  simp_rw [hterm]
  rw [tsum_mul_left, hsum1.tsum_sub hsum2, tsum_liouville_invPow hn,
    ← zetaNat_eq_tsum (by omega)]
  have hz : zetaNat n ≠ 0 := zetaNat_ne_zero hn
  field_simp

/-- Section 4, Example (i), Equation (7):
`1/2^2 + 1/3^2 + 1/5^2 + 1/7^2 + 1/8^2 + ⋯ = π^2 / 20`. -/
theorem eq7_example_odd_primeCount_sq :
    ∑' k : ℕ, (if Odd (primeCount k) then (1 : ℝ) / (k : ℝ) ^ 2 else 0) =
      Real.pi ^ 2 / 20 := by
  rw [sec4_sum_odd_primeCount le_rfl]
  rw [show 2 * 2 = 4 by rfl, zetaNat_two, zetaNat_four]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Section 4, Example (ii), Equation (8):
`1/2^4 + 1/3^4 + 1/5^4 + 1/7^4 + 1/8^4 + ⋯ = π^4 / 1260`. -/
theorem eq8_example_odd_primeCount_pow_four :
    ∑' k : ℕ, (if Odd (primeCount k) then (1 : ℝ) / (k : ℝ) ^ 4 else 0) =
      Real.pi ^ 4 / 1260 := by
  rw [sec4_sum_odd_primeCount (by decide : 2 ≤ 4),
    show 2 * 4 = 8 from rfl, zetaNat_four, zetaNat_eight]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-! ### Section 5: Squarefree Euler products, Equations (9)–(10) -/

/-- Multiplicativity of the squarefree restriction of `primeProdExt a` on coprime inputs. -/
private lemma sqfPrimeProdExt_mul_coprime (a : ℕ → ℝ) {m n : ℕ} (hmn : m.Coprime n) :
    (if Squarefree (m * n) then primeProdExt a (m * n) else 0) =
      (if Squarefree m then primeProdExt a m else 0) *
      (if Squarefree n then primeProdExt a n else 0) := by
  by_cases hm : Squarefree m <;> by_cases hn : Squarefree n <;>
    simp [Nat.squarefree_mul hmn, hm, hn, map_mul]

/-- Prime-power sum of the squarefree restriction of `primeProdExt a`:
`∑_{e=0}^∞ (if Squarefree (p^e) then primeProdExt a (p^e) else 0) = 1 + a p`. -/
private lemma tsum_sqfPrimeProdExt_prime_pow (a : ℕ → ℝ) (p : Nat.Primes) :
    ∑' e : ℕ, (if Squarefree ((p : ℕ) ^ e) then primeProdExt a ((p : ℕ) ^ e) else 0) =
      1 + a p := by
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · simp [p.prop.squarefree, primeProdExt_prime a p.prop]
  · intro e he
    have h2 : 2 ≤ e := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
      omega
    have hns : ¬ Squarefree ((p : ℕ) ^ e) := by
      intro hsf
      have hdvd : (p : ℕ) * (p : ℕ) ∣ (p : ℕ) ^ e := by
        rw [← sq]
        exact pow_dvd_pow (p : ℕ) h2
      exact p.prop.ne_one (Nat.isUnit_iff.mp (hsf (p : ℕ) hdvd))
    simp [hns]

/-- Section 5, Equation (9):
`(1 + a_2)(1 + a_3)(1 + a_5)(1 + a_7)⋯ = ∑_{k squarefree} primeProdExt a k`. -/
theorem eq9_euler_product_squarefree_add (a : ℕ → ℝ)
    (hsum : Summable (fun n => ‖if Squarefree n then primeProdExt a n else 0‖)) :
    ∏' p : Nat.Primes, (1 + a p) =
      ∑' n : ℕ, if Squarefree n then primeProdExt a n else 0 := by
  let f : ℕ → ℝ := fun n => if Squarefree n then primeProdExt a n else 0
  have h : ∏' p : Nat.Primes, (∑' e : ℕ, f ((p : ℕ) ^ e)) = ∑' n : ℕ, f n := by
    apply EulerProduct.eulerProduct_tprod
    all_goals first
      | exact hsum
      | (intro m n hmn; exact sqfPrimeProdExt_mul_coprime a hmn)
      | simp [f]
  simpa only [f, tsum_sqfPrimeProdExt_prime_pow] using h

/-- Section 5, Equation (10):
`(1 - a_2)(1 - a_3)(1 - a_5)(1 - a_7)⋯ = ∑_{k squarefree} (-1)^{ω(k)} primeProdExt a k`. -/
theorem eq10_euler_product_squarefree_sub (a : ℕ → ℝ)
    (hsum : Summable (fun n => ‖if Squarefree n then primeProdExt a n else 0‖)) :
    ∏' p : Nat.Primes, (1 - a p) =
      ∑' n : ℕ, if Squarefree n then (-1 : ℝ) ^ primeCount n * primeProdExt a n else 0 := by
  have hsum' : Summable (fun n => ‖if Squarefree n then primeProdExt (fun k => -a k) n else 0‖)
      := by
    refine hsum.congr fun n => ?_
    split_ifs <;> simp [primeProdExt_neg]
  simpa [sub_eq_add_neg, primeProdExt_neg] using
    eq9_euler_product_squarefree_add (fun k => -a k) hsum'

/-! ### Sections 6, 7, 8: Squarefree and irregular-number series, Equations (11)–(15) -/

/-- Summability of the squarefree-restricted `p`-series for `2 ≤ n`. -/
private lemma summable_norm_sqf_invPow {n : ℕ} (hn : 2 ≤ n) :
    Summable (fun k : ℕ => ‖if Squarefree k then (1 : ℝ) / (k : ℝ) ^ n else 0‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (summable_norm_invPow hn)
  split_ifs <;> simp

/-- Section 6, Equation (11):
`1 + 1/2^n + 1/3^n + 1/5^n + 1/6^n + ⋯ = S_n / S_{2n}`,
summed over squarefree numbers (numbers containing dissimilar prime divisors). -/
theorem eq11_sum_squarefree {n : ℕ} (hn : 2 ≤ n) :
    ∑' k : ℕ, (if Squarefree k then (1 : ℝ) / (k : ℝ) ^ n else 0) =
      zetaNat n / zetaNat (2 * n) := by
  have hn0 : n ≠ 0 := by omega
  have hsum :
      Summable (fun k => ‖if Squarefree k then
        primeProdExt (fun p => (1 : ℝ) / (p : ℝ) ^ n) k else 0‖) := by
    simp_rw [primeProdExt_invPow hn0]
    exact summable_norm_sqf_invPow hn
  have h9 := eq9_euler_product_squarefree_add (fun p => (1 : ℝ) / (p : ℝ) ^ n) hsum
  simp_rw [primeProdExt_invPow hn0] at h9
  exact h9.symm.trans (eq4_euler_product_one_add hn)

/-- Auxiliary Möbius-weighted reciprocal power series from Equations (3) and (10):
`∑_{k squarefree} (-1)^{ω(k)} / k^n = 1 / S_n`. -/
private lemma tsum_moebius_invPow {n : ℕ} (hn : 2 ≤ n) :
    ∑' k : ℕ, (if Squarefree k then (-1 : ℝ) ^ primeCount k * ((1 : ℝ) / (k : ℝ) ^ n) else 0) =
      (zetaNat n)⁻¹ := by
  have hn0 : n ≠ 0 := by omega
  have hsum : Summable (fun k : ℕ =>
      ‖if Squarefree k then primeProdExt (fun p => (1 : ℝ) / (p : ℝ) ^ n) k else 0‖) := by
    simpa only [primeProdExt_invPow hn0] using summable_norm_sqf_invPow hn
  have h := eq10_euler_product_squarefree_sub (fun p => (1 : ℝ) / (p : ℝ) ^ n) hsum
  simp only [primeProdExt_invPow hn0] at h
  rw [← h, eq3_euler_product_zeta_inv hn]

/-- Section 7, Equation (12):
`1/2^n + 1/3^n + 1/5^n + 1/7^n + ⋯ + 1/30^n + 1/31^n + ⋯ = (S_n^2 - S_{2n}) / (2 S_n S_{2n})`,
summed over squarefree numbers containing an odd number of dissimilar prime divisors. -/
theorem eq12_sum_squarefree_odd_primeCount {n : ℕ} (hn : 2 ≤ n) :
    ∑' k : ℕ, (if Squarefree k ∧ Odd (primeCount k) then (1 : ℝ) / (k : ℝ) ^ n else 0) =
      (zetaNat n ^ 2 - zetaNat (2 * n)) / (2 * zetaNat n * zetaNat (2 * n)) := by
  have hf : Summable (fun k : ℕ => if Squarefree k then (1 : ℝ) / (k : ℝ) ^ n else 0) :=
    (summable_norm_sqf_invPow hn).of_norm
  have hg : Summable (fun k : ℕ =>
      if Squarefree k then (-1 : ℝ) ^ primeCount k * ((1 : ℝ) / (k : ℝ) ^ n) else 0) := by
    refine Summable.of_norm ((summable_norm_sqf_invPow hn).congr fun k => ?_)
    split_ifs <;> simp
  have hterm : ∀ k : ℕ,
      (if Squarefree k ∧ Odd (primeCount k) then (1 : ℝ) / (k : ℝ) ^ n else 0) =
        (1 / 2 : ℝ) * ((if Squarefree k then (1 : ℝ) / (k : ℝ) ^ n else 0) -
          (if Squarefree k then (-1 : ℝ) ^ primeCount k * ((1 : ℝ) / (k : ℝ) ^ n) else 0)) := by
    intro k
    by_cases hsq : Squarefree k
    · by_cases hodd : Odd (primeCount k)
      · simp [hsq, hodd, hodd.neg_one_pow]
        ring
      · have heven : Even (primeCount k) := Nat.not_odd_iff_even.mp hodd
        simp [hsq, hodd, heven.neg_one_pow]
    · simp [hsq]
  simp_rw [hterm]
  rw [tsum_mul_left, hf.tsum_sub hg, eq11_sum_squarefree hn, tsum_moebius_invPow hn]
  have h1 : zetaNat n ≠ 0 := zetaNat_ne_zero hn
  have h2 : zetaNat (2 * n) ≠ 0 := zetaNat_ne_zero (by omega)
  field_simp

/-- Section 7, Example (i), Equation (13):
`1/2^2 + 1/3^2 + 1/5^2 + ⋯ = 9 / (2 π^2)`. -/
theorem eq13_example_squarefree_odd_sq :
    ∑' k : ℕ, (if Squarefree k ∧ Odd (primeCount k) then (1 : ℝ) / (k : ℝ) ^ 2 else 0) =
      9 / (2 * Real.pi ^ 2) := by
  rw [eq12_sum_squarefree_odd_primeCount (le_refl 2), show 2 * 2 = 4 from rfl,
    zetaNat_two, zetaNat_four]
  field_simp [Real.pi_ne_zero]
  ring

/-- Section 7, Example (ii), Equation (14):
`1/2^4 + 1/3^4 + 1/5^4 + ⋯ = 15 / (2 π^4)`. -/
theorem eq14_example_squarefree_odd_pow_four :
    ∑' k : ℕ, (if Squarefree k ∧ Odd (primeCount k) then (1 : ℝ) / (k : ℝ) ^ 4 else 0) =
      15 / (2 * Real.pi ^ 4) := by
  rw [eq12_sum_squarefree_odd_primeCount (by norm_num : 2 ≤ 4),
    show (2 * 4 : ℕ) = 8 by norm_num, zetaNat_four, zetaNat_eight]
  field_simp [Real.pi_ne_zero]
  ring

/-- Characterization of the index set of Equation (15): a nonzero natural number is non-squarefree
iff it is divisible by the square of some prime (i.e., a composite number having at least two
equal prime divisors: 4, 8, 9, 12, …). -/
theorem not_squarefree_iff_exists_prime_sq_dvd {k : ℕ} (_hk : k ≠ 0) :
    ¬ Squarefree k ↔ ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ k := by
  rw [Nat.squarefree_iff_prime_squarefree]
  push Not
  simp [Nat.prime_iff, sq]

/-- Every nonzero non-squarefree natural number is composite and at least `4`. -/
theorem composite_of_ne_zero_not_squarefree {k : ℕ} (hk : k ≠ 0) (hns : ¬ Squarefree k) :
    4 ≤ k ∧ ¬ k.Prime := by
  obtain ⟨p, hp, hdvd⟩ := (not_squarefree_iff_exists_prime_sq_dvd hk).mp hns
  have hp2 : 4 ≤ p ^ 2 := by
    have := hp.two_le
    nlinarith
  have hk4 : 4 ≤ k := hp2.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hdvd)
  have hnp : ¬ k.Prime := fun hkp => hns hkp.squarefree
  exact ⟨hk4, hnp⟩

/-- Section 8, Equation (15):
`1/4^n + 1/8^n + 1/9^n + 1/12^n + ⋯ = S_n (S_{2n} - 1) / S_{2n}`,
summed over composite numbers having at least two equal prime divisors. -/
theorem eq15_sum_not_squarefree {n : ℕ} (hn : 2 ≤ n) :
    ∑' k : ℕ, (if k ≠ 0 ∧ ¬ Squarefree k then (1 : ℝ) / (k : ℝ) ^ n else 0) =
      zetaNat n * (zetaNat (2 * n) - 1) / zetaNat (2 * n) := by
  have hpt : (fun k : ℕ => if k ≠ 0 ∧ ¬ Squarefree k then (1 : ℝ) / (k : ℝ) ^ n else 0) =
      fun k : ℕ => (if k = 0 then (0 : ℝ) else (1 : ℝ) / (k : ℝ) ^ n) -
        (if Squarefree k then (1 : ℝ) / (k : ℝ) ^ n else 0) := by
    funext k
    rcases eq_or_ne k 0 with rfl | hk
    · simp [not_squarefree_zero]
    · by_cases hsq : Squarefree k <;> simp [hk, hsq]
  rw [hpt]
  have hsum1 : Summable (fun k : ℕ => if k = 0 then (0 : ℝ) else (1 : ℝ) / (k : ℝ) ^ n) := by
    refine (summable_invPow hn).congr fun k => ?_
    rcases eq_or_ne k 0 with rfl | hk
    · simp [zero_pow (by omega : n ≠ 0)]
    · simp [hk]
  rw [hsum1.tsum_sub (summable_norm_sqf_invPow hn).of_norm,
    show (∑' k : ℕ, if k = 0 then (0 : ℝ) else (1 : ℝ) / (k : ℝ) ^ n) = zetaNat n from rfl,
    eq11_sum_squarefree hn]
  have h2n : zetaNat (2 * n) ≠ 0 := zetaNat_ne_zero (by omega)
  field_simp [h2n]

/-! ### Non-vacuity and nonzero evaluation witness -/

/-- Concrete non-vacuity and non-collapse witness: the summability hypotheses of Equations (1),
(2), (9), and (10) are satisfied by `a p = 1 / p^2`, the number-theoretic predicates match
Ramanujan's examples (`12` has 3 prime factors, `30` is squarefree with 3 prime factors, `4` is
nonzero and non-squarefree), and `primeProdExt` / `zetaNat` take nonzero values. -/
theorem nonvacuity_witness :
    Summable (fun k : ℕ => ‖primeProdExt (fun p => (1 : ℝ) / (p : ℝ) ^ 2) k‖) ∧
    Summable (fun k : ℕ =>
      ‖if Squarefree k then primeProdExt (fun p => (1 : ℝ) / (p : ℝ) ^ 2) k else 0‖) ∧
    Odd (primeCount 12) ∧
    (Squarefree 30 ∧ Odd (primeCount 30)) ∧
    (4 ≠ 0 ∧ ¬ Squarefree 4) ∧
    primeProdExt (fun p => (1 : ℝ) / (p : ℝ) ^ 2) 6 = 1 / 36 ∧
    zetaNat 2 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ⟨by decide, ?_⟩, ?_, zetaNat_ne_zero le_rfl⟩
  · simp_rw [primeProdExt_invPow (by norm_num : (2 : ℕ) ≠ 0)]
    exact summable_norm_invPow le_rfl
  · simp_rw [primeProdExt_invPow (by norm_num : (2 : ℕ) ≠ 0)]
    exact summable_norm_sqf_invPow le_rfl
  · have h12 : primeCount 12 = 3 := by
      rw [show (12 : ℕ) = 2 * (2 * 3) by norm_num,
        primeCount_mul (by norm_num) (by norm_num), primeCount_mul (by norm_num) (by norm_num),
        primeCount_prime (by norm_num), primeCount_prime (by norm_num)]
    rw [h12]
    exact ⟨1, rfl⟩
  · intro x hx
    have hle : x * x ≤ 30 := Nat.le_of_dvd (by decide) hx
    have hx6 : x < 6 := by nlinarith
    interval_cases x
    · exact absurd hx (by decide)
    · exact isUnit_one
    all_goals exact absurd hx (by decide)
  · have h30 : primeCount 30 = 3 := by
      rw [show (30 : ℕ) = 2 * (3 * 5) by norm_num,
        primeCount_mul (by norm_num) (by norm_num), primeCount_mul (by norm_num) (by norm_num),
        primeCount_prime (by norm_num), primeCount_prime (by norm_num),
        primeCount_prime (by norm_num)]
    rw [h30]
    exact ⟨1, rfl⟩
  · rw [not_squarefree_iff_exists_prime_sq_dvd (by decide)]
    exact ⟨2, Nat.prime_two, by decide⟩
  · rw [primeProdExt_invPow (by norm_num : (2 : ℕ) ≠ 0)]
    norm_num

end Papers.ramanujan_irregular_numbers_1913
