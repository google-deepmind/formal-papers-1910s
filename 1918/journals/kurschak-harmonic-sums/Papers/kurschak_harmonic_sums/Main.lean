/-
Released under Apache 2.0 license as described in the file LICENSE.
Source: József Kürschák, “A harmonikus sorról”, Mathematikai és Physikai Lapok
27 (1918), 299–300 (public domain).
-/
module

public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Harmonic sums over arbitrary consecutive denominators

The article's first section singles out the unique most even denominator.
The second section uses it to show that a nontrivial consecutive harmonic
sum cannot be an integer. We use the rational 2-adic valuation only, not a
completion of the rationals.
-/

namespace Papers.kurschak_harmonic_sums

@[expose] public section

open Finset

/-- Between two positive integers of the same dyadic order lies an integer
of strictly greater order (p. 299). -/
theorem exists_between_of_equal_order {x y : ℕ} (hx : 0 < x) (hxy : x < y)
    (he : multiplicity 2 x = multiplicity 2 y) :
    ∃ z, x < z ∧ z < y ∧ multiplicity 2 x < multiplicity 2 z := by
  let e := multiplicity 2 x
  let u := x.divMaxPow 2
  let v := y.divMaxPow 2
  have hx' : 2 ^ e * u = x := Nat.pow_multiplicity_mul_divMaxPow 2 x
  have hy' : 2 ^ e * v = y := by
    simpa only [e, he, v] using Nat.pow_multiplicity_mul_divMaxPow 2 y
  have hp : 0 < 2 ^ e := Nat.pow_pos (by decide)
  have huv : u < v := (Nat.mul_lt_mul_left hp).mp (hx' ▸ hy' ▸ hxy)
  have hodd : ¬2 ∣ u := Nat.not_dvd_divMaxPow (by decide) hx.ne'
  have hd : 2 ∣ u + 1 := by omega
  have hnonzero := Nat.mul_pos hp (Nat.succ_pos u)
  have hv : multiplicity 2 x < multiplicity 2 (2 ^ e * (u + 1)) := by
    apply (Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) hnonzero.ne').mp
    rw [pow_succ]
    exact Nat.mul_dvd_mul_left _ hd
  have hzle : 2 ^ e * (u + 1) ≤ y := hy' ▸ Nat.mul_le_mul_left _ huv
  refine ⟨2 ^ e * (u + 1), hx' ▸ Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self u) hp,
    lt_of_le_of_ne hzle (fun h ↦ ?_), hv⟩
  rw [h, he] at hv
  exact (lt_irrefl _ hv)

/-- Section 1: the interval has a unique most-even denominator. We index
denominators by their predecessors, so that index i represents i+1. -/
theorem exists_peak (n k : ℕ) (hk : 0 < k) :
    ∃ j ∈ Ico n (n + k), ∀ i ∈ Ico n (n + k), i ≠ j →
      multiplicity 2 (i + 1) < multiplicity 2 (j + 1) := by
  obtain ⟨j, hj, hm⟩ := (Ico n (n + k)).exists_max_image
    (fun i ↦ multiplicity 2 (i + 1)) ⟨n, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  refine ⟨j, hj, fun i hi hne ↦ ?_⟩
  by_contra! h
  have he := Nat.le_antisymm (hm i hi) h
  have hj' := mem_Ico.mp hj
  have hi' := mem_Ico.mp hi
  rcases Nat.lt_or_gt_of_ne hne with hij | hji
  · obtain ⟨z, hz, hz', hv⟩ := exists_between_of_equal_order (Nat.succ_pos i)
      (Nat.succ_lt_succ hij) he
    obtain ⟨z, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z ≠ 0)
    exact (Nat.not_lt_of_ge (hm z (mem_Ico.mpr ⟨by omega, by omega⟩))) (he ▸ hv)
  · obtain ⟨z, hz, hz', hv⟩ := exists_between_of_equal_order (Nat.succ_pos j)
      (Nat.succ_lt_succ hji) he.symm
    obtain ⟨z, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z ≠ 0)
    exact (Nat.not_lt_of_ge (hm z (mem_Ico.mpr ⟨by omega, by omega⟩))) hv

/-- The exact power of two in a consecutive harmonic sum is read off the
peak denominator. This is the odd-numerator argument on p. 300. -/
theorem valuation_at_peak {n k j : ℕ} (hj : j ∈ Ico n (n + k))
    (hpeak : ∀ i ∈ Ico n (n + k), i ≠ j →
      multiplicity 2 (i + 1) < multiplicity 2 (j + 1)) :
    padicValRat 2 (harmonic (n + k) - harmonic n) = -(multiplicity 2 (j + 1) : ℤ) := by
  let F : ℕ → ℚ := fun i ↦ (↑(i + 1))⁻¹
  have hF (i : ℕ) : 0 < F i := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos i))
  have hv (i : ℕ) : padicValRat 2 (F i) = -(multiplicity 2 (i + 1) : ℤ) := by
    change padicValRat 2 ((↑(i + 1) : ℚ)⁻¹) = _
    rw [padicValRat.inv, padicValRat.of_nat]
  change padicValRat 2 ((∑ i ∈ range (n + k), F i) - ∑ i ∈ range n, F i) = _
  rw [← sum_Ico_eq_sub F (Nat.le_add_right n k), ← hv j,
    ← add_sum_erase (Ico n (n + k)) F hj]
  by_cases H : ((Ico n (n + k)).erase j).Nonempty
  · have hpos := sum_pos (fun i _ ↦ hF i) H
    apply padicValRat.add_eq_of_lt (add_pos (hF j) hpos).ne' (hF j).ne' hpos.ne'
    apply padicValRat.lt_sum_of_lt H _ hF
    intro i hi
    rw [hv j, hv i, neg_lt_neg_iff]
    exact_mod_cast hpeak i (mem_erase.mp hi).2 (mem_erase.mp hi).1
  · simp [not_nonempty_iff_eq_empty.mp H]

/-- In lowest terms the denominator retains exactly the power of two from
the peak term; the numerator's dyadic order is zero (p. 300). -/
theorem reduced_orders_at_peak {n k j : ℕ} (hj : j ∈ Ico n (n + k))
    (hpeak : ∀ i ∈ Ico n (n + k), i ≠ j →
      multiplicity 2 (i + 1) < multiplicity 2 (j + 1)) :
    let r := harmonic (n + k) - harmonic n
    padicValInt 2 r.num = 0 ∧ multiplicity 2 r.den = multiplicity 2 (j + 1) := by
  dsimp only
  have hv := valuation_at_peak hj hpeak
  rw [padicValRat_def] at hv
  rcases Rat.num_or_den_zero_padicVal (harmonic (n + k) - harmonic n) Nat.prime_two with h | h <;>
    constructor <;> omega

/-- Theorem of §2 for k≥2, including the prefix n=0. -/
theorem harmonic_interval_not_integer {n k : ℕ} (hk : 2 ≤ k) (m : ℤ) :
    harmonic (n + k) - harmonic n ≠ m := by
  obtain ⟨j, hj, hp⟩ := exists_peak n k (by omega)
  have even_index : ∃ i ∈ Ico n (n + k), 2 ∣ i + 1 := by
    by_cases h : 2 ∣ n + 1
    · exact ⟨n, mem_Ico.mpr ⟨le_rfl, by omega⟩, h⟩
    · exact ⟨n + 1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  obtain ⟨i, hi, hd⟩ := even_index
  have hiord : 1 ≤ multiplicity 2 (i + 1) :=
    (Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) (Nat.succ_ne_zero i)).mp
      (by simpa using hd)
  have hjord : 0 < multiplicity 2 (j + 1) := by
    rcases eq_or_ne i j with rfl | h
    · exact hiord
    · exact lt_trans hiord (hp i hi h)
  intro h
  have hv := valuation_at_peak hj hp
  rw [h, padicValRat.of_int] at hv
  omega

/-- With the completed natural-number boundaries, the only integral cases
are the empty sum and the one-term interval whose sole denominator is 1. -/
theorem integral_iff (n k : ℕ) :
    (∃ m : ℤ, harmonic (n + k) - harmonic n = m) ↔ k = 0 ∨ (n = 0 ∧ k = 1) := by
  constructor
  · rintro ⟨m, hm⟩
    rcases k with _ | k
    · exact Or.inl rfl
    rcases k with _ | k
    · right
      refine ⟨?_, rfl⟩
      by_contra! hn
      have hpos : 0 < ((n + 1 : ℕ) : ℚ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
      have hlt : ((n + 1 : ℕ) : ℚ)⁻¹ < 1 :=
        (inv_lt_one₀ (by positivity)).mpr (by exact_mod_cast (by omega : 1 < n + 1))
      have hme : ((n + 1 : ℕ) : ℚ)⁻¹ = (m : ℚ) := by simpa [harmonic_succ] using hm
      rw [hme] at hpos hlt
      have hm0 : (0 : ℤ) < m := by exact_mod_cast hpos
      have hm1 : m < (1 : ℤ) := by exact_mod_cast hlt
      omega
    · exact False.elim (harmonic_interval_not_integer (by omega : 2 ≤ k + 1 + 1) m hm)
  · rintro (rfl | ⟨rfl, rfl⟩)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp [harmonic_succ]⟩

/-- Kürschák's §2 statement: for any positive n and k the sum of the
reciprocals of n+1 through n+k is not an integer, including k = 1. -/
theorem harmonic_tail_not_integer {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (m : ℤ) :
    harmonic (n + k) - harmonic n ≠ m := by
  intro h
  rcases (integral_iff n k).mp ⟨m, h⟩ with hz | ⟨hz, _⟩ <;> omega

end
end Papers.kurschak_harmonic_sums
