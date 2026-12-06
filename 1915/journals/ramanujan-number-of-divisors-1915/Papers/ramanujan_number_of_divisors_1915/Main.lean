/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

public section

namespace Papers.ramanujan_number_of_divisors_1915

open Filter Asymptotics

/-!
# Ramanujan (1915): On the number of divisors of a number

Formalization of S. Ramanujan, "On the number of divisors of a number",
Journal of the Indian Mathematical Society, VII, 1915, 131–133.
-/

/-! ## Section 1: Conjugate divisors and the trivial bound `d(N) < 2 √N` -/

/-- Section 1, Equation (1): The number of divisors of `N` not exceeding `√N` equals the number
of divisors of `N` at least `√N`, via the conjugate divisor involution `δ ↦ N / δ`. -/
theorem card_divisors_le_sqrt_eq_ge_sqrt (N : ℕ) (hN : 1 ≤ N) :
    ({d ∈ N.divisors | d * d ≤ N}).card = ({d ∈ N.divisors | N ≤ d * d}).card := by
  refine Finset.card_bij (fun d _ => N / d) ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    rcases hd with ⟨⟨hdvd, hN0⟩, hle⟩
    refine ⟨⟨Nat.div_dvd_of_dvd hdvd, hN0⟩, ?_⟩
    have hmul : d * (N / d) = N := Nat.mul_div_cancel' hdvd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hdle : d ≤ N / d := Nat.le_of_mul_le_mul_left (by omega) hdpos
    calc N = d * (N / d) := hmul.symm
      _ ≤ (N / d) * (N / d) := Nat.mul_le_mul_right (N / d) hdle
  · intro d₁ hd₁ d₂ hd₂ heq
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
    have h1 : d₁ * (N / d₁) = N := Nat.mul_div_cancel' hd₁.1.1
    have h2 : d₂ * (N / d₂) = N := Nat.mul_div_cancel' hd₂.1.1
    have hpos : 0 < N / d₁ := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd₁.1.1) (by omega)
    exact Nat.eq_of_mul_eq_mul_right hpos (by rw [h1, heq, h2])
  · intro b hb
    simp only [Finset.mem_filter, Nat.mem_divisors] at hb
    rcases hb with ⟨⟨hdvd, hN0⟩, hge⟩
    refine ⟨N / b, ?_, Nat.div_div_self hdvd hN0⟩
    simp only [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨Nat.div_dvd_of_dvd hdvd, hN0⟩, ?_⟩
    have hmul : b * (N / b) = N := Nat.mul_div_cancel' hdvd
    have hbpos : 0 < b := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hle : N / b ≤ b := Nat.le_of_mul_le_mul_left (by omega) hbpos
    calc (N / b) * (N / b) ≤ (N / b) * b := Nat.mul_le_mul_left (N / b) hle
      _ = N := by rw [mul_comm, hmul]

/-- Helper for Section 1, Equation (2): Every divisor of `N` satisfies `d^2 ≤ N` or `N ≤ d^2`,
so `d(N) ≤ 2 * |{d ∣ N | d^2 ≤ N}|`. -/
lemma card_divisors_le_two_mul_le_sqrt (N : ℕ) (hN : 1 ≤ N) :
    N.divisors.card ≤ 2 * ({d ∈ N.divisors | d * d ≤ N}).card := by
  have hsub : N.divisors ⊆ {d ∈ N.divisors | d * d ≤ N} ∪ {d ∈ N.divisors | N ≤ d * d} := by
    intro d hd
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases le_total (d * d) N with h | h
    · exact Or.inl ⟨hd, h⟩
    · exact Or.inr ⟨hd, h⟩
  have hle := Finset.card_le_card hsub
  have hunion := Finset.card_union_le {d ∈ N.divisors | d * d ≤ N} {d ∈ N.divisors | N ≤ d * d}
  have heq := card_divisors_le_sqrt_eq_ge_sqrt N hN
  omega

/-- Helper for Section 1, Equation (2): If `N = k^2` is a perfect square, then `k` is counted in
both halves, giving `d(N) < 2 * |{d ∣ N | d^2 ≤ N}|`. -/
lemma card_divisors_lt_two_mul_le_sqrt_of_sq {N k : ℕ} (hN : 1 ≤ N) (hk : N = k * k) :
    N.divisors.card < 2 * ({d ∈ N.divisors | d * d ≤ N}).card := by
  set s := {d ∈ N.divisors | d * d ≤ N}
  set t := {d ∈ N.divisors | N ≤ d * d}
  have hst : s ∪ t = N.divisors := by
    ext d
    simp only [s, t, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left,
      fun hd => (le_total (d * d) N).imp (fun h => ⟨hd, h⟩) (fun h => ⟨hd, h⟩)⟩
  have hk_mem : k ∈ s ∩ t := by
    simp only [s, t, Finset.mem_inter, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨⟨⟨k, hk⟩, by omega⟩, hk.ge⟩, ⟨⟨⟨k, hk⟩, by omega⟩, hk.le⟩⟩
  have hpos : 0 < (s ∩ t).card := Finset.card_pos.mpr ⟨k, hk_mem⟩
  have hcard := Finset.card_union_add_card_inter s t
  have heq : s.card = t.card := card_divisors_le_sqrt_eq_ge_sqrt N hN
  rw [hst] at hcard
  omega

/-- Section 1, Equation (2): For every positive integer `N`, `d(N) < 2 √N`. -/
theorem card_divisors_lt_two_mul_sqrt (N : ℕ) (hN : 1 ≤ N) :
    (N.divisors.card : ℝ) < 2 * Real.sqrt N := by
  have hcard : ({d ∈ N.divisors | d * d ≤ N}).card ≤ Nat.sqrt N := by
    calc ({d ∈ N.divisors | d * d ≤ N}).card
        ≤ (Finset.Icc 1 (Nat.sqrt N)).card := by
          apply Finset.card_le_card
          intro d hd
          simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at hd ⊢
          exact ⟨Nat.pos_of_dvd_of_pos hd.1.1 (by omega), Nat.le_sqrt.mpr hd.2⟩
      _ = Nat.sqrt N := by simp
  by_cases hsq : N = Nat.sqrt N * Nat.sqrt N
  · have hlt : N.divisors.card < 2 * Nat.sqrt N :=
      lt_of_lt_of_le (card_divisors_lt_two_mul_le_sqrt_of_sq hN hsq) (by omega)
    have hlt' : (N.divisors.card : ℝ) < 2 * (Nat.sqrt N : ℝ) := by exact_mod_cast hlt
    have hs : (Nat.sqrt N : ℝ) ≤ Real.sqrt N :=
      Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le N)
    linarith
  · have hle : N.divisors.card ≤ 2 * Nat.sqrt N :=
      le_trans (card_divisors_le_two_mul_le_sqrt N hN) (by omega)
    have hle' : (N.divisors.card : ℝ) ≤ 2 * (Nat.sqrt N : ℝ) := by exact_mod_cast hle
    have hlt_sq : (Nat.sqrt N : ℝ) ^ 2 < (N : ℝ) := by
      rw [sq]
      exact_mod_cast lt_of_le_of_ne (Nat.sqrt_le N) (Ne.symm hsq)
    have hs : (Nat.sqrt N : ℝ) < Real.sqrt N := Real.lt_sqrt_of_sq_lt hlt_sq
    linarith

/-! ## Section 2: Bound when all prime divisors of `N` are known

Equation (3) is formalized by `card_divisors_eq_prod_succ_factorization`. -/

/-- Section 2, Equation (3): If `N = ∏ p^{a_p}`, then `d(N) = ∏ (1 + a_p)`. -/
theorem card_divisors_eq_prod_succ_factorization (N : ℕ) (hN : N ≠ 0) :
    N.divisors.card = ∏ p ∈ N.primeFactors, (1 + N.factorization p) := by
  simpa [add_comm] using Nat.card_divisors hN

/-- Helper for Section 2, Equation (4): For distinct primes `p ≠ q` and any `a, b : ℕ`,
`(1 + a) log p ≠ (1 + b) log q` by unique prime factorization. -/
lemma pairwise_ne_succ_mul_log_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (a b : ℕ) :
    ((1 + a : ℕ) : ℝ) * Real.log p ≠ ((1 + b : ℕ) : ℝ) * Real.log q := by
  intro h
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq.pos
  have h1 : Real.log ((p : ℝ) ^ (1 + a)) = Real.log ((q : ℝ) ^ (1 + b)) := by
    simpa [Real.log_pow] using h
  have h2 : (p : ℝ) ^ (1 + a) = (q : ℝ) ^ (1 + b) := by
    rw [← Real.exp_log (pow_pos hp0 _), ← Real.exp_log (pow_pos hq0 _), h1]
  have h3 : p ^ (1 + a) = q ^ (1 + b) := by
    exact_mod_cast h2
  have hdvd : p ∣ q ^ (1 + b) := h3 ▸ dvd_pow_self p (by omega)
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hdvd))

/-- Helper for Section 2, Equation (4)–(5):
`∑_{p ∣ N} (1 + a_p) log p = log ((∏_{p ∣ N} p) * N)`. -/
lemma sum_succ_factorization_mul_log (N : ℕ) (hN : N ≠ 0) :
    ∑ p ∈ N.primeFactors, ((1 + N.factorization p : ℕ) : ℝ) * Real.log p =
      Real.log (((∏ p ∈ N.primeFactors, p) * N : ℕ) : ℝ) := by
  have hprod : (∏ p ∈ N.primeFactors, p) * N =
      ∏ p ∈ N.primeFactors, p ^ (1 + N.factorization p) := by
    calc (∏ p ∈ N.primeFactors, p) * N
        = (∏ p ∈ N.primeFactors, p) * ∏ p ∈ N.primeFactors, p ^ N.factorization p := by
          congr 1
          exact Nat.prod_primeFactors_pow_factorization hN
      _ = ∏ p ∈ N.primeFactors, (p * p ^ N.factorization p) := by
          rw [Finset.prod_mul_distrib]
      _ = ∏ p ∈ N.primeFactors, p ^ (1 + N.factorization p) := by
          refine Finset.prod_congr rfl fun p _ => ?_
          rw [pow_add, pow_one]
  rw [hprod, Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    have hp' : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
    positivity

/-- Section 2, Equation (4): Strict AM-GM inequality applied to the `n ≥ 2` unequal positive
numbers `(1 + a_i) log p_i`. -/
theorem am_gm_prime_divisors_strict (N : ℕ) (_hN : N ≠ 0) (hn : 2 ≤ N.primeFactors.card) :
    (∏ p ∈ N.primeFactors, (((1 + N.factorization p : ℕ) : ℝ) * Real.log p)) ^
        (1 / (N.primeFactors.card : ℝ)) <
      (1 / (N.primeFactors.card : ℝ)) *
        ∑ p ∈ N.primeFactors, ((1 + N.factorization p : ℕ) : ℝ) * Real.log p := by
  have hcard_pos : (0 : ℝ) < (N.primeFactors.card : ℝ) := by
    exact_mod_cast (by omega : 0 < N.primeFactors.card)
  let z : ℕ → ℝ := fun p => ((1 + N.factorization p : ℕ) : ℝ) * Real.log p
  have hz : ∀ p ∈ N.primeFactors, 0 ≤ z p := fun p hp => by
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
    exact mul_nonneg (Nat.cast_nonneg _) hlog
  have hprod : ∀ (s : Finset ℕ) (r : ℝ), (∀ p ∈ s, 0 ≤ z p) →
      (∏ p ∈ s, z p) ^ r = ∏ p ∈ s, z p ^ r := by
    intro s r
    induction s using Finset.cons_induction with
    | empty => intro _; simp
    | cons a s has ih =>
      intro hs
      rw [Finset.prod_cons, Finset.prod_cons,
        Real.mul_rpow (hs a (Finset.mem_cons_self a s))
          (Finset.prod_nonneg fun p hp => hs p (Finset.mem_cons_of_mem hp)),
        ih (fun p hp => hs p (Finset.mem_cons_of_mem hp))]
  change (∏ p ∈ N.primeFactors, z p) ^ (1 / (N.primeFactors.card : ℝ)) <
    (1 / (N.primeFactors.card : ℝ)) * ∑ p ∈ N.primeFactors, z p
  rw [hprod N.primeFactors _ hz, Finset.mul_sum]
  refine (Real.geom_mean_lt_arith_mean_weighted_iff_of_pos N.primeFactors
    (fun _ => 1 / (N.primeFactors.card : ℝ)) z
    (fun _ _ => by positivity) ?_ hz).2 ?_
  · rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hcard_pos.ne']
  · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < N.primeFactors.card)
    exact ⟨p, hp, q, hq, pairwise_ne_succ_mul_log_prime
      (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq) hpq _ _⟩

/-- Section 2, Equation (5): Upper bound for `d(N)` when all `n ≥ 2` prime divisors of `N` are
known. -/
theorem card_divisors_lt_known_primes (N : ℕ) (hN : N ≠ 0) (hn : 2 ≤ N.primeFactors.card) :
    (N.divisors.card : ℝ) <
      ((1 / (N.primeFactors.card : ℝ)) *
        Real.log (((∏ p ∈ N.primeFactors, p) * N : ℕ) : ℝ)) ^ N.primeFactors.card /
        ∏ p ∈ N.primeFactors, Real.log p := by
  have hlog_pos : ∀ p ∈ N.primeFactors, 0 < Real.log (p : ℝ) := fun p hp =>
    Real.log_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt)
  have hprod_log_pos : 0 < ∏ p ∈ N.primeFactors, Real.log (p : ℝ) :=
    Finset.prod_pos hlog_pos
  have hprod_nonneg :
      0 ≤ ∏ p ∈ N.primeFactors, (((1 + N.factorization p : ℕ) : ℝ) * Real.log p) :=
    Finset.prod_nonneg fun p hp => mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hlog_pos p hp))
  have h := am_gm_prime_divisors_strict N hN hn
  rw [sum_succ_factorization_mul_log N hN] at h
  have hpow := pow_lt_pow_left₀ (n := N.primeFactors.card) h
    (Real.rpow_nonneg hprod_nonneg _) (by omega)
  have hcard_ne : (N.primeFactors.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_nonneg, one_div_mul_cancel hcard_ne,
    Real.rpow_one, Finset.prod_mul_distrib, ← Nat.cast_prod,
    ← card_divisors_eq_prod_succ_factorization N hN] at hpow
  exact (lt_div_iff₀ hprod_log_pos).mpr hpow

/-- Section 2, Equation (5) (non-strict form valid for all `n ≥ 1`, including prime powers). -/
theorem card_divisors_le_known_primes (N : ℕ) (hN : N ≠ 0) (hn : 1 ≤ N.primeFactors.card) :
    (N.divisors.card : ℝ) ≤
      ((1 / (N.primeFactors.card : ℝ)) *
        Real.log (((∏ p ∈ N.primeFactors, p) * N : ℕ) : ℝ)) ^ N.primeFactors.card /
        ∏ p ∈ N.primeFactors, Real.log p := by
  rcases eq_or_lt_of_le hn with h1 | h2
  · have hcard : N.primeFactors.card = 1 := h1.symm
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
    have hp_prime : p.Prime :=
      Nat.prime_of_mem_primeFactors (by rw [hp]; exact Finset.mem_singleton_self p)
    have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_prime.one_lt)
    rw [card_divisors_eq_prod_succ_factorization N hN, ← sum_succ_factorization_mul_log N hN,
      hcard, hp]
    simp only [Finset.prod_singleton, Finset.sum_singleton, Nat.cast_one, div_one, one_mul,
      pow_one, mul_div_cancel_right₀ _ hlog.ne', le_refl]
  · exact (card_divisors_lt_known_primes N hN h2).le

/-- Boundary equality for Section 2, Equation (5) when `n = 1`: at `N = 2`, equality holds, so
strict inequality requires `2 ≤ N.primeFactors.card`. -/
theorem card_divisors_eq_known_primes_two :
    ((2 : ℕ).divisors.card : ℝ) =
      ((1 / ((2 : ℕ).primeFactors.card : ℝ)) *
        Real.log (((∏ p ∈ (2 : ℕ).primeFactors, p) * 2 : ℕ) : ℝ)) ^
          (2 : ℕ).primeFactors.card /
        ∏ p ∈ (2 : ℕ).primeFactors, Real.log p := by
  have hpf : (2 : ℕ).primeFactors = {2} := (by decide : Nat.Prime 2).primeFactors
  have hcard : (2 : ℕ).primeFactors.card = 1 := by rw [hpf]; decide
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hdiv : (2 : ℕ).divisors.card = 2 := by decide
  rw [hdiv, hcard, hpf]
  simp only [Finset.prod_singleton, Nat.cast_one, div_one, one_mul, pow_one, Nat.cast_ofNat]
  rw [show ((2 * 2 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
  field_simp [hlog2]
  norm_num

/-! ## Section 3: Bound when only the number of prime divisors of `N` is known -/

/-- Section 3: Given `N = p_1^{a_1} ⋯ p_n^{a_n}` with `p_1 < ⋯ < p_n`, Ramanujan's compressed
number `N' = 2^{a_1} 3^{a_2} ⋯ q_n^{a_n}` replacing the `i`-th prime factor of `N` by the `i`-th
natural prime. -/
@[expose, nolint defsWithUnderscore] noncomputable def compressedNumber (N : ℕ) : ℕ :=
  ∏ i : Fin N.primeFactors.card,
    (Nat.nth Nat.Prime i.1) ^ (N.factorization (N.primeFactors.orderEmbOfFin rfl i))

/-- Helper for Section 3, Equation (6): The `i`-th natural prime is at most the `i`-th prime
divisor of `N`. -/
lemma nth_prime_le_orderEmbOfFin_primeFactors (N : ℕ) (i : Fin N.primeFactors.card) :
    Nat.nth Nat.Prime i.1 ≤ N.primeFactors.orderEmbOfFin rfl i := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero =>
    have hp : (N.primeFactors.orderEmbOfFin rfl ⟨0, hk⟩).Prime :=
      Nat.prime_of_mem_primeFactors (Finset.orderEmbOfFin_mem _ _ _)
    rw [← Nat.nth_count hp]
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.zero_le _)
  | succ k ih =>
    have hk' : k < N.primeFactors.card := Nat.lt_of_succ_lt hk
    have hlt : Nat.nth Nat.Prime k < N.primeFactors.orderEmbOfFin rfl ⟨k + 1, hk⟩ :=
      lt_of_le_of_lt (ih hk')
        ((N.primeFactors.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)))
    have hp : (N.primeFactors.orderEmbOfFin rfl ⟨k + 1, hk⟩).Prime :=
      Nat.prime_of_mem_primeFactors (Finset.orderEmbOfFin_mem _ _ _)
    have hpk : (Nat.nth Nat.Prime k).Prime :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
    have hle : k + 1 ≤ Nat.count Nat.Prime (N.primeFactors.orderEmbOfFin rfl ⟨k + 1, hk⟩) := by
      calc k + 1
          = Nat.count Nat.Prime (Nat.nth Nat.Prime k) + 1 := by
            rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
        _ = Nat.count Nat.Prime (Nat.nth Nat.Prime k + 1) := by
            rw [Nat.count_succ, ite_eq_left hpk]
        _ ≤ Nat.count Nat.Prime (N.primeFactors.orderEmbOfFin rfl ⟨k + 1, hk⟩) :=
            Nat.count_monotone Nat.Prime hlt
    rw [← Nat.nth_count hp]
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hle

/-- Section 3, Equation (6): `N' ≤ N`. -/
theorem compressedNumber_le (N : ℕ) (hN : N ≠ 0) : compressedNumber N ≤ N := by
  calc
    compressedNumber N
      = ∏ i : Fin N.primeFactors.card,
          (Nat.nth Nat.Prime i.1) ^ (N.factorization (N.primeFactors.orderEmbOfFin rfl i)) := rfl
    _ ≤ ∏ i : Fin N.primeFactors.card,
          (N.primeFactors.orderEmbOfFin rfl i) ^
            (N.factorization (N.primeFactors.orderEmbOfFin rfl i)) := by
        apply Finset.prod_le_prod
        intro i _
        exact Nat.pow_le_pow_left (nth_prime_le_orderEmbOfFin_primeFactors N i) _
    _ = ∏ p ∈ N.primeFactors, p ^ N.factorization p := by
        refine Finset.prod_bij (fun i _ => N.primeFactors.orderEmbOfFin rfl i) ?_ ?_ ?_ ?_
        · intro i _
          exact Finset.orderEmbOfFin_mem _ rfl i
        · intro i _ j _ h
          exact (N.primeFactors.orderEmbOfFin rfl).injective h
        · intro p hp
          have hp' : p ∈ Set.range (N.primeFactors.orderEmbOfFin rfl) := by
            rwa [Finset.range_orderEmbOfFin]
          rcases hp' with ⟨i, rfl⟩
          exact ⟨i, Finset.mem_univ i, rfl⟩
        · intro i _
          rfl
    _ = N := by
        rw [← Nat.support_factorization]
        exact Nat.prod_factorization_pow_eq_self hN

/-- Helper for Section 3: `N'` is always positive. -/
lemma compressedNumber_pos (N : ℕ) : 0 < compressedNumber N := by
  unfold compressedNumber
  refine Finset.prod_pos fun i _ => ?_
  exact pow_pos (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.1).pos _

/-- Helper for Section 3, Equations (7)–(8): The prime factors of `N'` are precisely the first
`n = ω(N)` natural primes. -/
lemma compressedNumber_primeFactors (N : ℕ) (hN : N ≠ 0) :
    (compressedNumber N).primeFactors =
      (Finset.range N.primeFactors.card).image (Nat.nth Nat.Prime) := by
  ext q
  simp only [Nat.mem_primeFactors, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hq, hdvd, -⟩
    rw [compressedNumber] at hdvd
    have hprod : ∀ (s : Finset (Fin N.primeFactors.card)),
        q ∣ ∏ i ∈ s, (Nat.nth Nat.Prime i.1) ^
          (N.factorization (N.primeFactors.orderEmbOfFin rfl i)) →
        ∃ i ∈ s, q ∣ (Nat.nth Nat.Prime i.1) ^
          (N.factorization (N.primeFactors.orderEmbOfFin rfl i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp [hq.not_dvd_one]
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, hq.dvd_mul]
        rintro (h | h)
        · exact ⟨a, Finset.mem_insert_self a s, h⟩
        · obtain ⟨i, hi, hqi⟩ := ih h
          exact ⟨i, Finset.mem_insert_of_mem hi, hqi⟩
    rcases hprod Finset.univ hdvd with ⟨i, -, hi⟩
    have hdvd' : q ∣ Nat.nth Nat.Prime i.1 := hq.dvd_of_dvd_pow hi
    have heq : q = Nat.nth Nat.Prime i.1 :=
      (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_nth_prime i.1)).mp hdvd'
    exact ⟨i.1, i.2, heq.symm⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨Nat.prime_nth_prime k, ?_, (compressedNumber_pos N).ne'⟩
    let i : Fin N.primeFactors.card := ⟨k, hk⟩
    have hmem := Finset.orderEmbOfFin_mem N.primeFactors rfl i
    have ⟨hp, hdvd, _⟩ := Nat.mem_primeFactors.mp hmem
    have hexp : N.factorization (N.primeFactors.orderEmbOfFin rfl i) ≠ 0 :=
      (hp.factorization_pos_of_dvd hN hdvd).ne'
    rw [compressedNumber]
    exact (dvd_pow_self _ hexp).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

/-- Helper for Section 3, Equation (7): For each `i < n`, the exponent of the `i`-th prime in
`N'` equals the exponent of the `i`-th prime factor in `N`. -/
lemma compressedNumber_factorization (N : ℕ) (_hN : N ≠ 0) (i : Fin N.primeFactors.card) :
    (compressedNumber N).factorization (Nat.nth Nat.Prime i.1) =
      N.factorization (N.primeFactors.orderEmbOfFin rfl i) := by
  unfold compressedNumber
  rw [Nat.factorization_prod (fun j _ =>
    pow_ne_zero _ (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j.1).ne_zero)]
  change (Finsupp.applyAddHom (Nat.nth Nat.Prime i.1)) _ = _
  rw [map_sum]
  simp only [Finsupp.applyAddHom_apply]
  rw [Finset.sum_eq_single i]
  · rw [(Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.1).factorization_pow,
      Finsupp.single_eq_same]
  · intro j _ hji
    rw [(Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j.1).factorization_pow,
      Finsupp.single_apply, ite_eq_right]
    intro h
    exact hji (Fin.ext (Nat.nth_injective Nat.infinite_setOfPred_prime h))
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Section 3, Equation (7): `d(N') = d(N)`. -/
theorem card_divisors_compressedNumber (N : ℕ) (hN : N ≠ 0) :
    (compressedNumber N).divisors.card = N.divisors.card := by
  rw [card_divisors_eq_prod_succ_factorization _ (compressedNumber_pos N).ne',
    card_divisors_eq_prod_succ_factorization N hN, compressedNumber_primeFactors N hN,
    Finset.prod_image (fun a _ b _ hab => Nat.nth_injective Nat.infinite_setOfPred_prime hab),
    ← Fin.prod_univ_eq_prod_range]
  simp_rw [compressedNumber_factorization N hN]
  refine Finset.prod_bij (fun i _ => N.primeFactors.orderEmbOfFin rfl i)
    (fun i _ => Finset.orderEmbOfFin_mem N.primeFactors rfl i)
    (fun _ _ _ _ h => (N.primeFactors.orderEmbOfFin rfl).injective h)
    (fun p hp => ?_) (fun _ _ => rfl)
  have ⟨i, hi⟩ : p ∈ Set.range (N.primeFactors.orderEmbOfFin rfl) := by
    rwa [Finset.range_orderEmbOfFin]
  exact ⟨i, Finset.mem_univ _, hi⟩

/-- Section 3, Equation (8): Equation (5) applied to `N'`. -/
theorem card_divisors_compressedNumber_lt (N : ℕ) (hN : N ≠ 0)
    (hn : 2 ≤ N.primeFactors.card) :
    ((compressedNumber N).divisors.card : ℝ) <
      ((1 / (N.primeFactors.card : ℝ)) *
        Real.log (((∏ k ∈ Finset.range N.primeFactors.card, Nat.nth Nat.Prime k) *
          compressedNumber N : ℕ) : ℝ)) ^ N.primeFactors.card /
        ∏ k ∈ Finset.range N.primeFactors.card, Real.log (Nat.nth Nat.Prime k) := by
  have hN' : compressedNumber N ≠ 0 := (compressedNumber_pos N).ne'
  have hinj : Function.Injective (Nat.nth Nat.Prime) :=
    Nat.nth_injective Nat.infinite_setOfPred_prime
  have hpf := compressedNumber_primeFactors N hN
  have hcard : (compressedNumber N).primeFactors.card = N.primeFactors.card := by
    rw [hpf, Finset.card_image_of_injective _ hinj, Finset.card_range]
  have h := card_divisors_lt_known_primes (compressedNumber N) hN' (hcard.symm ▸ hn)
  rw [hcard, hpf, Finset.prod_image (fun _ _ _ _ h => hinj h),
    Finset.prod_image (fun _ _ _ _ h => hinj h)] at h
  exact h

/-- Section 3, Equation (9): Upper bound for `d(N)` depending only on `N` and its number of
prime divisors `n ≥ 2`. -/
theorem card_divisors_lt_known_num_primes (N : ℕ) (hN : N ≠ 0)
    (hn : 2 ≤ N.primeFactors.card) :
    (N.divisors.card : ℝ) <
      ((1 / (N.primeFactors.card : ℝ)) *
        Real.log (((∏ k ∈ Finset.range N.primeFactors.card, Nat.nth Nat.Prime k) *
          N : ℕ) : ℝ)) ^ N.primeFactors.card /
        ∏ k ∈ Finset.range N.primeFactors.card, Real.log (Nat.nth Nat.Prime k) := by
  rw [← card_divisors_compressedNumber N hN]
  refine (card_divisors_compressedNumber_lt N hN hn).trans_le ?_
  have hprod_pos : 0 < ∏ k ∈ Finset.range N.primeFactors.card, Nat.nth Nat.Prime k :=
    Finset.prod_pos fun k _ => (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k).pos
  have hmul_pos :
      0 < (∏ k ∈ Finset.range N.primeFactors.card, Nat.nth Nat.Prime k) * compressedNumber N :=
    Nat.mul_pos hprod_pos (compressedNumber_pos N)
  refine div_le_div_of_nonneg_right ?_ ?_
  · refine pow_le_pow_left₀ ?_ ?_ _
    · exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hmul_pos))
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine Real.log_le_log (by exact_mod_cast hmul_pos) ?_
      exact_mod_cast Nat.mul_le_mul_left _ (compressedNumber_le N hN)
  · refine Finset.prod_nonneg fun k _ => Real.log_nonneg ?_
    exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k).one_le

/-- Section 3, Equation (9) (non-strict form valid for all `n ≥ 1`). -/
theorem card_divisors_le_known_num_primes (N : ℕ) (hN : N ≠ 0)
    (hn : 1 ≤ N.primeFactors.card) :
    (N.divisors.card : ℝ) ≤
      ((1 / (N.primeFactors.card : ℝ)) *
        Real.log (((∏ k ∈ Finset.range N.primeFactors.card, Nat.nth Nat.Prime k) *
          N : ℕ) : ℝ)) ^ N.primeFactors.card /
        ∏ k ∈ Finset.range N.primeFactors.card, Real.log (Nat.nth Nat.Prime k) := by
  have hN' : compressedNumber N ≠ 0 := (compressedNumber_pos N).ne'
  have hpf := compressedNumber_primeFactors N hN
  have hinj : Function.Injective (Nat.nth Nat.Prime) :=
    Nat.nth_injective Nat.infinite_setOfPred_prime
  have hcard : (compressedNumber N).primeFactors.card = N.primeFactors.card := by
    rw [hpf, Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hprod_p : ∏ p ∈ (compressedNumber N).primeFactors, p =
      ∏ k ∈ Finset.range N.primeFactors.card, Nat.nth Nat.Prime k := by
    rw [hpf, Finset.prod_image (fun _ _ _ _ h => hinj h)]
  have hprod_log : ∏ p ∈ (compressedNumber N).primeFactors, Real.log (p : ℝ) =
      ∏ k ∈ Finset.range N.primeFactors.card, Real.log (Nat.nth Nat.Prime k : ℝ) := by
    rw [hpf, Finset.prod_image (fun _ _ _ _ h => hinj h)]
  have hbound := card_divisors_le_known_primes (compressedNumber N) hN' (by rw [hcard]; exact hn)
  rw [card_divisors_compressedNumber N hN, hcard, hprod_p, hprod_log] at hbound
  have hden : 0 ≤ ∏ k ∈ Finset.range N.primeFactors.card, Real.log (Nat.nth Nat.Prime k : ℝ) :=
    Finset.prod_nonneg fun k _ => Real.log_nonneg (by exact_mod_cast (Nat.prime_nth_prime k).one_le)
  have hpos : 0 < (∏ k ∈ Finset.range N.primeFactors.card, Nat.nth Nat.Prime k) *
      compressedNumber N :=
    Nat.mul_pos (Finset.prod_pos fun k _ => (Nat.prime_nth_prime k).pos) (compressedNumber_pos N)
  have hlog_nn : 0 ≤ Real.log (((∏ k ∈ Finset.range N.primeFactors.card, Nat.nth Nat.Prime k) *
      compressedNumber N : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hpos)
  calc (N.divisors.card : ℝ)
      ≤ ((1 / (N.primeFactors.card : ℝ)) *
          Real.log (((∏ k ∈ Finset.range N.primeFactors.card, Nat.nth Nat.Prime k) *
            compressedNumber N : ℕ) : ℝ)) ^ N.primeFactors.card /
          ∏ k ∈ Finset.range N.primeFactors.card, Real.log (Nat.nth Nat.Prime k) := hbound
    _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hden
        apply pow_le_pow_left₀ (mul_nonneg (by positivity) hlog_nn)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.log_le_log (by exact_mod_cast hpos)
        exact_mod_cast Nat.mul_le_mul_left _ (compressedNumber_le N hN)

/-- Boundary equality for Section 3, Equation (9) when `n = 1`: at `N = 2`, equality holds, so
strict inequality requires `2 ≤ N.primeFactors.card` (or `N` not a power of `2`). -/
theorem card_divisors_eq_known_num_primes_two :
    ((2 : ℕ).divisors.card : ℝ) =
      ((1 / ((2 : ℕ).primeFactors.card : ℝ)) *
        Real.log (((∏ k ∈ Finset.range (2 : ℕ).primeFactors.card,
          Nat.nth Nat.Prime k) * 2 : ℕ) : ℝ)) ^ (2 : ℕ).primeFactors.card /
        ∏ k ∈ Finset.range (2 : ℕ).primeFactors.card, Real.log (Nat.nth Nat.Prime k) := by
  have hpf : (2 : ℕ).primeFactors = {2} := (by decide : Nat.Prime 2).primeFactors
  have hcard : (2 : ℕ).primeFactors.card = 1 := by rw [hpf]; decide
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hdiv : (2 : ℕ).divisors.card = 2 := by decide
  rw [hdiv, hcard]
  simp only [Finset.prod_range_one, Nat.nth_prime_zero_eq_two, Nat.cast_one, div_one, one_mul,
    pow_one, Nat.cast_ofNat]
  rw [show ((2 * 2 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
  field_simp [hlog2]
  norm_num

/-! ## Section 4: General upper bound for `d(N)` -/

/-- Section 4: Ramanujan's prime-counting function `ω(x)`, the number of primes not exceeding
`x`. -/
@[expose, nolint defsWithUnderscore] noncomputable def primeCountReal (x : ℝ) : ℕ :=
  (Nat.primesLE ⌊x⌋₊).card

/-- Section 4, Equation (11): Product representation of `d(N) / N^h` over any finite set of
positive integers containing `N.primeFactors`. -/
theorem card_divisors_div_rpow_eq_prod (N : ℕ) (hN : N ≠ 0) (h : ℝ) (S : Finset ℕ)
    (hS : N.primeFactors ⊆ S) (_hpos : ∀ p ∈ S, 0 < p) :
    (N.divisors.card : ℝ) / (N : ℝ) ^ h =
      ∏ p ∈ S, ((1 + N.factorization p : ℕ) : ℝ) / (p : ℝ) ^ (h * (N.factorization p : ℝ)) := by
  rw [Finset.prod_div_distrib]
  have hcard : (N.divisors.card : ℝ) = ∏ p ∈ S, ((1 + N.factorization p : ℕ) : ℝ) := by
    rw [card_divisors_eq_prod_succ_factorization N hN, Nat.cast_prod]
    refine Finset.prod_subset hS (fun p _ hp => ?_)
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp
    simp [hp]
  have hprod_rpow : ∀ (T : Finset ℕ) (f : ℕ → ℝ), (∀ x ∈ T, 0 ≤ f x) →
      (∏ x ∈ T, f x) ^ h = ∏ x ∈ T, (f x) ^ h := by
    intro T f hf
    induction T using Finset.cons_induction with
    | empty => simp
    | cons a T ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons,
        Real.mul_rpow (hf a (Finset.mem_cons_self a T))
          (Finset.prod_nonneg (fun x hx => hf x (Finset.mem_cons_of_mem hx))),
        ih (fun x hx => hf x (Finset.mem_cons_of_mem hx))]
  have hN_pow : (N : ℝ) ^ h = ∏ p ∈ S, (p : ℝ) ^ (h * (N.factorization p : ℝ)) := by
    have hN_eq : N = ∏ p ∈ S, p ^ N.factorization p := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hN]
      rw [Finsupp.prod, Nat.support_factorization]
      refine Finset.prod_subset hS (fun p _ hp => ?_)
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp
      simp [hp]
    conv_lhs => rw [hN_eq]
    push_cast
    rw [hprod_rpow S (fun p => (p : ℝ) ^ N.factorization p) (fun p _ => by positivity)]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm]
  rw [hcard, hN_pow]

/-- Section 4, Equations (10) and (12): If `x^h = 2` with `x > 0, h > 0`, and `q > x`, then
`(1 + a) / q^{h a} ≤ (1 + a) / x^{h a} = (1 + a) / 2^a ≤ 1` for every `a : ℕ`. -/
theorem factor_le_one_of_gt_x {x h q : ℝ} (hx : 0 < x) (hh : 0 < h) (hxh : x ^ h = 2)
    (hq : x < q) (a : ℕ) :
    ((1 + a : ℕ) : ℝ) / q ^ (h * (a : ℝ)) ≤ 1 := by
  have hq_pos : 0 < q := hx.trans hq
  rw [div_le_one (Real.rpow_pos_of_pos hq_pos _)]
  have h1 : 1 + a ≤ 2 ^ a := by
    have : a < 2 ^ a := Nat.lt_two_pow_self
    omega
  have h2 : ((1 + a : ℕ) : ℝ) ≤ (2 : ℝ) ^ a := by
    exact_mod_cast h1
  have h3 : (2 : ℝ) ^ a = x ^ (h * (a : ℝ)) := by
    rw [← Real.rpow_natCast, ← hxh, ← Real.rpow_mul hx.le]
  have h4 : x ^ (h * (a : ℝ)) ≤ q ^ (h * (a : ℝ)) :=
    Real.rpow_le_rpow hx.le hq.le (by positivity)
  linarith

/-- Section 4, Equation (13) (first inequality): Dropping prime factors greater than `x` gives
`d(N) / N^h ≤ ∏_{p ≤ x} (1 + a_p) / p^{h a_p}`. -/
lemma card_divisors_div_rpow_le_prod_primesLE_self (N : ℕ) (hN : N ≠ 0) {x h : ℝ}
    (hx : 1 < x) (hh : 0 < h) (hxh : x ^ h = 2) :
    (N.divisors.card : ℝ) / (N : ℝ) ^ h ≤
      ∏ p ∈ Nat.primesLE ⌊x⌋₊,
        ((1 + N.factorization p : ℕ) : ℝ) / (p : ℝ) ^ (h * (N.factorization p : ℝ)) := by
  have hpos : ∀ p ∈ N.primeFactors ∪ Nat.primesLE ⌊x⌋₊, 0 < p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (Nat.prime_of_mem_primeFactors hp).pos
    · have hp' : p.Prime := by simp only [Nat.mem_primesLE] at hp; tauto
      exact hp'.pos
  rw [card_divisors_div_rpow_eq_prod N hN h (N.primeFactors ∪ Nat.primesLE ⌊x⌋₊)
    Finset.subset_union_left hpos]
  rw [← Finset.prod_sdiff (Finset.subset_union_right (s₁ := N.primeFactors)
    (s₂ := Nat.primesLE ⌊x⌋₊))]
  apply mul_le_of_le_one_left
  · exact Finset.prod_nonneg fun p _ => by positivity
  · have hprod_le_one : ∀ T : Finset ℕ,
        (∀ p ∈ T, ((1 + N.factorization p : ℕ) : ℝ) / (p : ℝ) ^ (h * (N.factorization p : ℝ)) ≤ 1) →
        ∏ p ∈ T, ((1 + N.factorization p : ℕ) : ℝ) / (p : ℝ) ^ (h * (N.factorization p : ℝ))
            ≤ 1 := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hT
        rw [Finset.prod_insert ha]
        have ha1 := hT a (Finset.mem_insert_self a s)
        have hs1 := ih fun p hp => hT p (Finset.mem_insert_of_mem hp)
        have hs0 : 0 ≤ ∏ p ∈ s,
            ((1 + N.factorization p : ℕ) : ℝ) / (p : ℝ) ^ (h * (N.factorization p : ℝ)) :=
          Finset.prod_nonneg fun p _ => by positivity
        exact (mul_le_of_le_one_left hs0 ha1).trans hs1
    refine hprod_le_one _ fun p hp => ?_
    rw [Finset.mem_sdiff] at hp
    have hp_prime : p.Prime := by
      rcases Finset.mem_union.mp hp.1 with h1 | h1
      · exact Nat.prime_of_mem_primeFactors h1
      · exact absurd h1 hp.2
    have hgt : ⌊x⌋₊ < p := by
      by_contra hle
      push Not at hle
      exact hp.2 (by simp [Nat.mem_primesLE, hle, hp_prime])
    have hq : x < (p : ℝ) := (Nat.floor_lt (by linarith)).mp hgt
    exact factor_le_one_of_gt_x (by linarith) hh hxh hq (N.factorization p)

/-- Section 4, Equation (13) (full inequality): Replacing each prime `p ≥ 2` by `2` yields
`d(N) / N^h ≤ ∏_{p ≤ x} (1 + a_p) / 2^{h a_p}`. -/
theorem card_divisors_div_rpow_le_prod_primesLE (N : ℕ) (hN : N ≠ 0) {x h : ℝ}
    (hx : 1 < x) (hh : 0 < h) (hxh : x ^ h = 2) :
    (N.divisors.card : ℝ) / (N : ℝ) ^ h ≤
      ∏ p ∈ Nat.primesLE ⌊x⌋₊,
        ((1 + N.factorization p : ℕ) : ℝ) / (2 : ℝ) ^ (h * (N.factorization p : ℝ)) := by
  refine le_trans (card_divisors_div_rpow_le_prod_primesLE_self N hN hx hh hxh) ?_
  gcongr with p hp
  have hp' : p.Prime := by
    rw [Nat.mem_primesLE] at hp
    tauto
  exact_mod_cast hp'.two_le

/-- Section 4 (between (13) and (14)): For `h > 0`, `(1 + a) 2^{-h a} ≤ 2^h / (h e log 2)` for
all real `a`. -/
theorem max_one_add_mul_two_rpow_neg {h : ℝ} (hh : 0 < h) (a : ℝ) :
    (1 + a) * (2 : ℝ) ^ (-(h * a)) ≤ (2 : ℝ) ^ h / (h * Real.exp 1 * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < h * Real.exp 1 * Real.log 2 := by positivity
  rw [le_div_iff₀ hpos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : h * Real.log 2 * (1 + a) ≤ Real.exp (h * Real.log 2 * (1 + a) - 1) := by
    linarith [Real.add_one_le_exp (h * Real.log 2 * (1 + a) - 1)]
  have h2 : 0 ≤ Real.exp (Real.log 2 * -(h * a)) * Real.exp 1 := by positivity
  calc
    (1 + a) * Real.exp (Real.log 2 * -(h * a)) * (h * Real.exp 1 * Real.log 2)
      = h * Real.log 2 * (1 + a) * (Real.exp (Real.log 2 * -(h * a)) * Real.exp 1) := by ring
    _ ≤ Real.exp (h * Real.log 2 * (1 + a) - 1) *
          (Real.exp (Real.log 2 * -(h * a)) * Real.exp 1) :=
        mul_le_mul_of_nonneg_right h1 h2
    _ = Real.exp (Real.log 2 * h) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring

/-- Section 4 (attainment of maximum between (13) and (14)): Equality holds at
`a = 1 / (h log 2) - 1`. -/
theorem max_one_add_mul_two_rpow_neg_attained {h : ℝ} (hh : 0 < h) :
    (1 + (1 / (h * Real.log 2) - 1)) * (2 : ℝ) ^ (-(h * (1 / (h * Real.log 2) - 1))) =
      (2 : ℝ) ^ h / (h * Real.exp 1 * Real.log 2) := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hexp1 : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hexp : Real.log 2 * -(h * (1 / (h * Real.log 2) - 1)) = Real.log 2 * h - 1 := by
    field_simp
    ring
  rw [hexp, Real.exp_sub]
  field_simp
  ring

/-- Section 4, Equation (14): `d(N) / N^h ≤ (2^h / (h e log 2))^{ω(x)}`. -/
theorem card_divisors_div_rpow_le_pow_primeCount (N : ℕ) (hN : N ≠ 0) {x h : ℝ}
    (hx : 1 < x) (hh : 0 < h) (hxh : x ^ h = 2) :
    (N.divisors.card : ℝ) / (N : ℝ) ^ h ≤
      ((2 : ℝ) ^ h / (h * Real.exp 1 * Real.log 2)) ^ primeCountReal x := by
  set C : ℝ := (2 : ℝ) ^ h / (h * Real.exp 1 * Real.log 2)
  calc (N.divisors.card : ℝ) / (N : ℝ) ^ h
      ≤ ∏ p ∈ Nat.primesLE ⌊x⌋₊,
          ((1 + N.factorization p : ℕ) : ℝ) / (2 : ℝ) ^ (h * (N.factorization p : ℝ)) :=
        card_divisors_div_rpow_le_prod_primesLE N hN hx hh hxh
    _ ≤ ∏ _p ∈ Nat.primesLE ⌊x⌋₊, C := by
        gcongr with p _
        rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        simpa [Nat.cast_add, Nat.cast_one] using
          max_one_add_mul_two_rpow_neg hh (N.factorization p : ℝ)
    _ = C ^ primeCountReal x := by
        rw [Finset.prod_const, primeCountReal]

/-- Section 4, Equation (15): Substituting `h = log 2 / log x` into (14). -/
theorem card_divisors_le_subst_h (N : ℕ) (hN : N ≠ 0) {x : ℝ} (hx : 1 < x) :
    (N.divisors.card : ℝ) ≤
      (N : ℝ) ^ (Real.log 2 / Real.log x) *
        ((2 : ℝ) ^ (Real.log 2 / Real.log x) * Real.log x /
          (Real.exp 1 * (Real.log 2) ^ 2)) ^ primeCountReal x := by
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set h : ℝ := Real.log 2 / Real.log x
  have hh : 0 < h := div_pos hlog2 hlogx
  have hxh : x ^ h = 2 := by
    rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ hlogx.ne',
      Real.exp_log (by norm_num)]
  have hbound := card_divisors_div_rpow_le_pow_primeCount N hN hx hh hxh
  have hNpos : (0 : ℝ) < (N : ℝ) ^ h :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)) h
  have hbase : (2 : ℝ) ^ h / (h * Real.exp 1 * Real.log 2) =
      (2 : ℝ) ^ h * Real.log x / (Real.exp 1 * (Real.log 2) ^ 2) := by
    have hexp1 : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
    simp only [h]
    field_simp [hlogx.ne', hlog2.ne', hexp1]
  rw [hbase, div_le_iff₀ hNpos, mul_comm] at hbound
  exact hbound

/-- Helper numerical bound for Section 4 (between (15) and (16)): `exp (1.8) < 6.05`. -/
lemma exp_one_point_eight_lt : Real.exp (18 / 10 : ℝ) < 605 / 100 := by
  have h1 := Real.exp_bound' (x := (3 / 10 : ℝ)) (by norm_num) (by norm_num) (n := 6) (by norm_num)
  have h2 : Real.exp (3 / 10 : ℝ) ≤ 134986 / 100000 :=
    h1.trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h3 : Real.exp (18 / 10 : ℝ) = (Real.exp (3 / 10 : ℝ)) ^ 6 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h3]
  calc
    (Real.exp (3 / 10 : ℝ)) ^ 6 ≤ (134986 / 100000 : ℝ) ^ 6 :=
      pow_le_pow_left₀ (Real.exp_pos _).le h2 6
    _ < 605 / 100 := by norm_num

/-- Section 4 (between (15) and (16)): If `x ≥ 6.05`, then `2^{log 2 / log x} < e (log 2)^2`. -/
theorem two_rpow_h_lt_exp_mul_log_two_sq {x : ℝ} (hx : 605 / 100 ≤ x) :
    (2 : ℝ) ^ (Real.log 2 / Real.log x) < Real.exp 1 * (Real.log 2) ^ 2 := by
  have hlogx : (18 / 10 : ℝ) < Real.log x := by
    have h1 : (18 / 10 : ℝ) < Real.log (605 / 100) :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr exp_one_point_eight_lt
    have h2 : Real.log (605 / 100) ≤ Real.log x :=
      Real.log_le_log (by norm_num) hx
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog2_gt : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hexp1_gt : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have harg : Real.log 2 * (Real.log 2 / Real.log x) < 26692 / 100000 := by
    rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
    nlinarith
  have hexp_lt : Real.exp (Real.log 2 * (Real.log 2 / Real.log x)) <
      Real.exp (26692 / 100000 : ℝ) := Real.exp_lt_exp.mpr harg
  have hexp_le := Real.exp_bound' (x := (26692 / 100000 : ℝ))
    (by norm_num) (by norm_num) (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hexp_le
  norm_num at hexp_le
  have hrhs : (2.7182818283 : ℝ) * 0.6931471803 ^ 2 < Real.exp 1 * (Real.log 2) ^ 2 := by
    have hsq : (0.6931471803 : ℝ) ^ 2 < (Real.log 2) ^ 2 := by nlinarith
    nlinarith
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Section 4, Equation (16): If `x ≥ 6.05`, then `d(N) < 2^{(log N) / (log x)} (log x)^{ω(x)}`
for every positive integer `N`. -/
theorem card_divisors_lt_two_rpow_mul_log_pow (N : ℕ) (hN : N ≠ 0) {x : ℝ}
    (hx : 605 / 100 ≤ x) :
    (N.divisors.card : ℝ) <
      (2 : ℝ) ^ (Real.log N / Real.log x) * (Real.log x) ^ primeCountReal x := by
  have hx1 : 1 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hpow_eq : (N : ℝ) ^ (Real.log 2 / Real.log x) =
      (2 : ℝ) ^ (Real.log N / Real.log x) := by
    rw [Real.rpow_def_of_pos hNpos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have hpc_pos : 0 < primeCountReal x := by
    refine Finset.card_pos.mpr ⟨2, ?_⟩
    have h2le : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
    simp [Nat.mem_primesLE, h2le, Nat.prime_two]
  have hbase_lt :
      (2 : ℝ) ^ (Real.log 2 / Real.log x) * Real.log x / (Real.exp 1 * (Real.log 2) ^ 2) <
        Real.log x := by
    rw [div_lt_iff₀ (by positivity)]
    have h2 := two_rpow_h_lt_exp_mul_log_two_sq hx
    nlinarith
  have hbase_nonneg :
      0 ≤ (2 : ℝ) ^ (Real.log 2 / Real.log x) * Real.log x /
        (Real.exp 1 * (Real.log 2) ^ 2) := by
    positivity
  have hpow_lt :
      ((2 : ℝ) ^ (Real.log 2 / Real.log x) * Real.log x /
        (Real.exp 1 * (Real.log 2) ^ 2)) ^ primeCountReal x <
        (Real.log x) ^ primeCountReal x :=
    pow_lt_pow_left₀ hbase_lt hbase_nonneg (Nat.ne_of_gt hpc_pos)
  calc
    (N.divisors.card : ℝ)
      ≤ (N : ℝ) ^ (Real.log 2 / Real.log x) *
          ((2 : ℝ) ^ (Real.log 2 / Real.log x) * Real.log x /
            (Real.exp 1 * (Real.log 2) ^ 2)) ^ primeCountReal x :=
        card_divisors_le_subst_h N hN hx1
    _ = (2 : ℝ) ^ (Real.log N / Real.log x) *
          ((2 : ℝ) ^ (Real.log 2 / Real.log x) * Real.log x /
            (Real.exp 1 * (Real.log 2) ^ 2)) ^ primeCountReal x := by
        rw [hpow_eq]
    _ < (2 : ℝ) ^ (Real.log N / Real.log x) * (Real.log x) ^ primeCountReal x :=
        mul_lt_mul_of_pos_left hpow_lt (Real.rpow_pos_of_pos (by norm_num) _)

/-! ## Section 5: Asymptotic upper bound for `log d(N)` -/

/-- Helper for Section 5, Equation (17): For `x ≥ 0`, `ω(x) ≤ x`. -/
lemma primeCountReal_le {x : ℝ} (hx : 0 ≤ x) : (primeCountReal x : ℝ) ≤ x := by
  have h1 : primeCountReal x ≤ ⌊x⌋₊ := by
    unfold primeCountReal
    rw [Nat.primesLE_eq_filter_Icc_one]
    calc (Finset.filter Nat.Prime (Finset.Icc 1 ⌊x⌋₊)).card
        ≤ (Finset.Icc 1 ⌊x⌋₊).card := Finset.card_filter_le _ _
      _ = ⌊x⌋₊ := by simp
  exact le_trans (Nat.cast_le.mpr h1) (Nat.floor_le hx)

/-- Section 5, Equation (17): `ω(x) = O(x)`. -/
theorem primeCountReal_isBigO :
    (fun x : ℝ => (primeCountReal x : ℝ)) =O[atTop] id := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.eventually_atTop.mpr ⟨0, fun x hx => ?_⟩⟩
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), id_eq, Real.norm_of_nonneg hx]
  exact primeCountReal_le hx

/-- Section 5: Ramanujan's choice `x(N) = log N / (log log N)^2`. -/
@[expose, nolint defsWithUnderscore] noncomputable def ramanujanX (N : ℝ) : ℝ :=
  Real.log N / (Real.log (Real.log N)) ^ 2

/-- Helper for Section 5: `x(N) = log N / (log log N)^2 → ∞` as `N → ∞`. -/
lemma tendsto_ramanujanX_atTop : Tendsto ramanujanX atTop atTop := by
  have h0 : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (nhds 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero
  have h1 : Tendsto (fun x : ℝ => x / Real.log x ^ 2) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    have hc : 0 < max b 1 := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
    filter_upwards [h0.eventually (gt_mem_nhds (inv_pos.mpr hc)),
      eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hlog : 0 < Real.log x := Real.log_pos hx1
    have hlog2 : 0 < Real.log x ^ 2 := sq_pos_of_pos hlog
    have hxpos : 0 < x := lt_trans zero_lt_one hx1
    have hle : max b 1 ≤ x / Real.log x ^ 2 := by
      rw [le_div_iff₀ hlog2]
      rw [div_lt_iff₀ hxpos] at hx
      have hmul := mul_lt_mul_of_pos_left hx hc
      rw [mul_inv_cancel_left₀ hc.ne'] at hmul
      linarith
    exact le_trans (le_max_left b 1) hle
  exact h1.comp Real.tendsto_log_atTop

/-- Section 5 (unnumbered step before (18)):
`log x = log log N + O(log log log N)`. -/
theorem log_ramanujanX_sub_log_log_isBigO :
    (fun N : ℝ => Real.log (ramanujanX N) - Real.log (Real.log N)) =O[atTop]
      (fun N : ℝ => Real.log (Real.log (Real.log N))) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_gt_atTop (Real.exp (Real.exp 1))] with N hN
  have hN_pos : 0 < N := (Real.exp_pos _).trans hN
  have hlogN : Real.exp 1 < Real.log N := (Real.lt_log_iff_exp_lt hN_pos).mpr hN
  have hlogN_pos : 0 < Real.log N := (Real.exp_pos 1).trans hlogN
  have hloglogN : 1 < Real.log (Real.log N) := (Real.lt_log_iff_exp_lt hlogN_pos).mpr hlogN
  have hloglogN_ne : Real.log (Real.log N) ≠ 0 := by linarith
  have heq : Real.log (ramanujanX N) - Real.log (Real.log N) =
      -(2 * Real.log (Real.log (Real.log N))) := by
    rw [ramanujanX, Real.log_div hlogN_pos.ne' (pow_ne_zero 2 hloglogN_ne), Real.log_pow]
    push_cast
    ring
  rw [heq, norm_neg, norm_mul, Real.norm_ofNat]

/-- Section 5, Equation (18):
`log N / log x = log N / log log N + O(log N * log log log N / (log log N)^2)`. -/
theorem log_div_log_ramanujanX_isBigO :
    (fun N : ℝ => Real.log N / Real.log (ramanujanX N) -
        Real.log N / Real.log (Real.log N)) =O[atTop]
      (fun N : ℝ => Real.log N * Real.log (Real.log (Real.log N)) /
        (Real.log (Real.log N)) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 4 ?_
  have hL1 : Tendsto (fun N : ℝ => Real.log N) atTop atTop := Real.tendsto_log_atTop
  have hL2 : Tendsto (fun N : ℝ => Real.log (Real.log N)) atTop atTop :=
    Real.tendsto_log_atTop.comp hL1
  have hL3 : Tendsto (fun N : ℝ => Real.log (Real.log (Real.log N))) atTop atTop :=
    Real.tendsto_log_atTop.comp hL2
  filter_upwards [hL1.eventually_gt_atTop 0, hL2.eventually_ge_atTop 64,
    hL3.eventually_gt_atTop 0] with N h1 h2 h3
  set L1 := Real.log N
  set L2 := Real.log (Real.log N)
  set L3 := Real.log (Real.log (Real.log N))
  have h2pos : 0 < L2 := by linarith
  have hL3_le : L3 ≤ L2 / 4 := by
    have hsy : 0 < Real.sqrt L2 := Real.sqrt_pos.mpr h2pos
    have hsq : Real.sqrt L2 * Real.sqrt L2 = L2 := Real.mul_self_sqrt h2pos.le
    have h8 : 8 ≤ Real.sqrt L2 := Real.le_sqrt_of_sq_le (by linarith)
    have hlog_sq : L3 = 2 * Real.log (Real.sqrt L2) := by
      calc L3 = Real.log (Real.sqrt L2 ^ 2) := by rw [Real.sq_sqrt h2pos.le]
        _ = 2 * Real.log (Real.sqrt L2) := by rw [Real.log_pow]; norm_num
    have hlog_le : Real.log (Real.sqrt L2) ≤ Real.sqrt L2 - 1 :=
      Real.log_le_sub_one_of_pos hsy
    nlinarith
  have hlogX : Real.log (ramanujanX N) = L2 - 2 * L3 := by
    unfold ramanujanX
    rw [Real.log_div (ne_of_gt h1) (ne_of_gt (sq_pos_of_pos h2pos)), Real.log_pow]
    norm_num
    rfl
  have hsub_pos : 0 < L2 - 2 * L3 := by linarith
  rw [hlogX]
  have hdiff : L1 / (L2 - 2 * L3) - L1 / L2 = 2 * L1 * L3 / ((L2 - 2 * L3) * L2) := by
    field_simp
    ring
  rw [hdiff, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc 2 * L1 * L3 / ((L2 - 2 * L3) * L2)
      ≤ 2 * L1 * L3 / ((L2 / 2) * L2) := by gcongr; linarith
    _ = 4 * (L1 * L3 / L2 ^ 2) := by field_simp; ring

/-- Section 5, Equation (19):
`ω(x) log log x = O(log N * log log log N / (log log N)^2)`. -/
theorem primeCountReal_mul_log_log_isBigO :
    (fun N : ℝ => (primeCountReal (ramanujanX N) : ℝ) *
        Real.log (Real.log (ramanujanX N))) =O[atTop]
      (fun N : ℝ => Real.log N * Real.log (Real.log (Real.log N)) /
        (Real.log (Real.log N)) ^ 2) := by
  refine IsBigO.of_bound 1 ?_
  have h1 : ∀ᶠ N in atTop, Real.exp 1 < ramanujanX N :=
    tendsto_ramanujanX_atTop.eventually_gt_atTop (Real.exp 1)
  have h2 : ∀ᶠ N in atTop, 1 < Real.log (Real.log N) :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 1
  have h3 : ∀ᶠ N in atTop, 0 < Real.log N :=
    Real.tendsto_log_atTop.eventually_gt_atTop 0
  filter_upwards [h1, h2, h3] with N hX hllN hlN
  have hX_pos : 0 < ramanujanX N := (Real.exp_pos 1).trans hX
  have hlX : 1 < Real.log (ramanujanX N) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hX
  have hllX_pos : 0 < Real.log (Real.log (ramanujanX N)) := Real.log_pos hlX
  have hlllN_pos : 0 < Real.log (Real.log (Real.log N)) := Real.log_pos hllN
  have hsq : 1 ≤ (Real.log (Real.log N)) ^ 2 := by nlinarith
  have hX_le : ramanujanX N ≤ Real.log N := div_le_self hlN.le hsq
  have hlX_le : Real.log (ramanujanX N) ≤ Real.log (Real.log N) :=
    Real.log_le_log hX_pos hX_le
  have hllX_le : Real.log (Real.log (ramanujanX N)) ≤ Real.log (Real.log (Real.log N)) :=
    Real.log_le_log (by linarith) hlX_le
  have hpc_le : (primeCountReal (ramanujanX N) : ℝ) ≤ ramanujanX N :=
    primeCountReal_le hX_pos.le
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc
    (primeCountReal (ramanujanX N) : ℝ) * Real.log (Real.log (ramanujanX N))
      ≤ ramanujanX N * Real.log (Real.log (Real.log N)) :=
        mul_le_mul hpc_le hllX_le hllX_pos.le hX_pos.le
    _ = Real.log N * Real.log (Real.log (Real.log N)) / (Real.log (Real.log N)) ^ 2 := by
        unfold ramanujanX
        ring

/-- Section 5, Equation (20) (big-O remainder form): For all sufficiently large `N`,
`log d(N) < log 2 * log N / log log N + E(N)` where
`E(N) = O(log N * log log log N / (log log N)^2)`. -/
theorem log_card_divisors_asymptotic_bound :
    ∃ E : ℕ → ℝ,
      E =O[atTop] (fun N : ℕ => Real.log N * Real.log (Real.log (Real.log N)) /
        (Real.log (Real.log N)) ^ 2) ∧
      ∀ᶠ N : ℕ in atTop,
        Real.log (N.divisors.card : ℝ) <
          Real.log 2 * Real.log N / Real.log (Real.log N) + E N := by
  refine ⟨fun N : ℕ =>
    Real.log 2 * (Real.log N / Real.log (ramanujanX N) - Real.log N / Real.log (Real.log N)) +
      (primeCountReal (ramanujanX N) : ℝ) * Real.log (Real.log (ramanujanX N)), ?_, ?_⟩
  · exact ((log_div_log_ramanujanX_isBigO.const_mul_left (Real.log 2)).add
      primeCountReal_mul_log_log_isBigO).comp_tendsto tendsto_natCast_atTop_atTop
  · filter_upwards
      [(tendsto_ramanujanX_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (605 / 100 : ℝ)),
       eventually_ne_atTop 0] with N hx hN
    dsimp only [Function.comp_apply] at hx
    have hcard_pos : (0 : ℝ) < (N.divisors.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hN⟩)
    have hlogx_pos : 0 < Real.log (ramanujanX N) := Real.log_pos (by linarith)
    calc Real.log (N.divisors.card : ℝ)
        < Real.log ((2 : ℝ) ^ (Real.log N / Real.log (ramanujanX N)) *
            (Real.log (ramanujanX N)) ^ primeCountReal (ramanujanX N)) :=
          Real.log_lt_log hcard_pos (card_divisors_lt_two_rpow_mul_log_pow N hN hx)
      _ = Real.log 2 * Real.log N / Real.log (Real.log N) +
            (Real.log 2 * (Real.log N / Real.log (ramanujanX N) -
                Real.log N / Real.log (Real.log N)) +
              (primeCountReal (ramanujanX N) : ℝ) * Real.log (Real.log (ramanujanX N))) := by
          rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _))
              (ne_of_gt (pow_pos hlogx_pos _)),
            Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_pow]
          ring

/-- Section 5, Equation (20) (explicit constant form): There exists `C > 0` such that for all
sufficiently large `N`,
`log d(N) < log 2 * log N / log log N + C * (log N * log log log N / (log log N)^2)`. -/
theorem log_card_divisors_eventually_lt :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      Real.log (N.divisors.card : ℝ) <
        Real.log 2 * Real.log N / Real.log (Real.log N) +
          C * (Real.log N * Real.log (Real.log (Real.log N)) /
            (Real.log (Real.log N)) ^ 2) := by
  rcases log_card_divisors_asymptotic_bound with ⟨E, hE, hlt⟩
  rcases hE.bound with ⟨c, hc⟩
  refine ⟨max c 1, lt_of_lt_of_le zero_lt_one (le_max_right c 1), ?_⟩
  have h1 : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp h1
  have h3 : Tendsto (fun N : ℕ => Real.log (Real.log (Real.log (N : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp h2
  filter_upwards [hlt, hc, h1.eventually (eventually_ge_atTop 0),
    h3.eventually (eventually_ge_atTop 0)] with N hNlt hNc hN1 hN3
  have hg : 0 ≤ Real.log (N : ℝ) * Real.log (Real.log (Real.log (N : ℝ))) /
      (Real.log (Real.log (N : ℝ))) ^ 2 := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hg] at hNc
  have hEN : E N ≤ max c 1 * (Real.log (N : ℝ) * Real.log (Real.log (Real.log (N : ℝ))) /
      (Real.log (Real.log (N : ℝ))) ^ 2) :=
    (le_abs_self (E N)).trans (hNc.trans (mul_le_mul_of_nonneg_right (le_max_left c 1) hg))
  linarith

/-! ## Non-vacuity witness -/

/-- Non-vacuity witness: `N = 12 = 2^2 * 3` satisfies the hypotheses of Sections 1–4 with
`d(12) = 6`, `ω(12) = 2`, `compressedNumber 12 = 12`, and `primeCountReal 6.05 = 3`. -/
theorem non_vacuity_witness :
    (1 ≤ (12 : ℕ)) ∧ (12 : ℕ).divisors.card = 6 ∧ (12 : ℕ).primeFactors.card = 2 ∧
      compressedNumber 12 = 12 ∧ primeCountReal (605 / 100) = 3 := by
  have hpf : (12 : ℕ).primeFactors = {2, 3} := by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_pow 2 (by norm_num),
      (by decide : Nat.Prime 2).primeFactors,
      (by decide : Nat.Prime 3).primeFactors]
    decide
  have hcard : (12 : ℕ).primeFactors.card = 2 := by
    rw [hpf]
    decide
  refine ⟨by norm_num, by decide, hcard, ?_, ?_⟩
  · have hf2 : (12 : ℕ).factorization 2 = 2 := by
      rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
        Finsupp.add_apply, (by decide : Nat.Prime 2).factorization_pow,
        (by decide : Nat.Prime 3).factorization]
      simp
    have hf3 : (12 : ℕ).factorization 3 = 1 := by
      rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
        Finsupp.add_apply, (by decide : Nat.Prime 2).factorization_pow,
        (by decide : Nat.Prime 3).factorization]
      simp
    set e := (12 : ℕ).primeFactors.orderEmbOfFin hcard
    have he0_mem : e 0 ∈ ({2, 3} : Finset ℕ) := hpf ▸ Finset.orderEmbOfFin_mem _ hcard 0
    have he1_mem : e 1 ∈ ({2, 3} : Finset ℕ) := hpf ▸ Finset.orderEmbOfFin_mem _ hcard 1
    have he_lt : e 0 < e 1 := e.strictMono (by decide : (0 : Fin 2) < 1)
    simp only [Finset.mem_insert, Finset.mem_singleton] at he0_mem he1_mem
    have he0 : e 0 = 2 := by omega
    have he1 : e 1 = 3 := by omega
    have hcomp : compressedNumber 12 =
        ∏ i : Fin 2, Nat.nth Nat.Prime ↑i ^ (12 : ℕ).factorization (e i) := by
      unfold compressedNumber
      refine Fintype.prod_equiv (finCongr hcard) _ _ fun i => ?_
      have hcast : ∀ {n m : ℕ} (hn : (12 : ℕ).primeFactors.card = n)
          (hm : (12 : ℕ).primeFactors.card = m) (hnm : n = m) (x : Fin n),
          ((12 : ℕ).primeFactors.orderEmbOfFin hn) x =
            ((12 : ℕ).primeFactors.orderEmbOfFin hm) (finCongr hnm x) := by
        rintro n m hn hm rfl x
        rfl
      rw [hcast _ hcard hcard i]
      rfl
    rw [hcomp, Fin.prod_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
      he0, he1, hf2, hf3]
    norm_num
  · have hfloor : ⌊(605 / 100 : ℝ)⌋₊ = 6 := by
      rw [Nat.floor_eq_iff (by norm_num)]
      norm_num
    simp only [primeCountReal, hfloor]
    decide

/-- Nontrivial compression witness: `15 = 3 * 5` compresses to `2 * 3 = 6`. -/
theorem compressedNumber_fifteen : compressedNumber 15 = 6 := by
  have hpf : (15 : ℕ).primeFactors = {3, 5} := by
    rw [show (15 : ℕ) = 3 * 5 by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      (by decide : Nat.Prime 3).primeFactors,
      (by decide : Nat.Prime 5).primeFactors]
    decide
  have hcard : (15 : ℕ).primeFactors.card = 2 := by rw [hpf]; decide
  have hf3 : (15 : ℕ).factorization 3 = 1 := by
    rw [show (15 : ℕ) = 3 * 5 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
      Finsupp.add_apply, (by decide : Nat.Prime 3).factorization,
      (by decide : Nat.Prime 5).factorization]
    simp
  have hf5 : (15 : ℕ).factorization 5 = 1 := by
    rw [show (15 : ℕ) = 3 * 5 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
      Finsupp.add_apply, (by decide : Nat.Prime 3).factorization,
      (by decide : Nat.Prime 5).factorization]
    simp
  set e := (15 : ℕ).primeFactors.orderEmbOfFin hcard
  have he0_mem : e 0 ∈ ({3, 5} : Finset ℕ) := hpf ▸ Finset.orderEmbOfFin_mem _ hcard 0
  have he1_mem : e 1 ∈ ({3, 5} : Finset ℕ) := hpf ▸ Finset.orderEmbOfFin_mem _ hcard 1
  have he_lt : e 0 < e 1 := e.strictMono (by decide : (0 : Fin 2) < 1)
  simp only [Finset.mem_insert, Finset.mem_singleton] at he0_mem he1_mem
  have he0 : e 0 = 3 := by omega
  have he1 : e 1 = 5 := by omega
  have hcomp : compressedNumber 15 =
      ∏ i : Fin 2, Nat.nth Nat.Prime ↑i ^ (15 : ℕ).factorization (e i) := by
    unfold compressedNumber
    refine Fintype.prod_equiv (finCongr hcard) _ _ fun i => ?_
    have hcast : ∀ {n m : ℕ} (hn : (15 : ℕ).primeFactors.card = n)
        (hm : (15 : ℕ).primeFactors.card = m) (hnm : n = m) (x : Fin n),
        ((15 : ℕ).primeFactors.orderEmbOfFin hn) x =
          ((15 : ℕ).primeFactors.orderEmbOfFin hm) (finCongr hnm x) := by
      rintro n m hn hm rfl x
      rfl
    rw [hcast _ hcard hcard i]
    rfl
  rw [hcomp, Fin.prod_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    he0, he1, hf3, hf5]
  norm_num

end Papers.ramanujan_number_of_divisors_1915
