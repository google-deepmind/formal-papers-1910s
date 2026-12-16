/-
Released under Apache 2.0 license as described in the file LICENSE.
Source: I. Schur, Über die Kongruenz x^m + y^m ≡ z^m (mod. p), Jahresbericht der
Deutschen Mathematiker-Vereinigung 25 (1916), 114–117. Public-domain original.
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.RingTheory.Coprime.Basic
public import PaperLib.Combinatorics.ExtremalGraphTheory.SchurTemplate
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.Ramsey.RadoColumns.SchurFolkmanRado

/-!
# Schur's theorem and the Fermat congruence

We use PaperLib's `Nat.schurPartitionNumber m` for the last admissible length
and `Nat.schurNumber m` for the first forcing length. In the prime-field
application only `gcd(m, p - 1)` colours are needed, even when `m` does not divide
`p - 1`. The last section compares the cited polynomial to the geometric lower bound.
-/

namespace Papers.schur_fermat_congruence

public section

open Finset

/-- Colours on the positive interval through `N` with no monochromatic sum.
The values at zero and above `N` are ignored; the two summands may be equal. -/
def SumFree {m : ℕ} (c : ℕ → Fin m) (N : ℕ) : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y → x + y ≤ N → c x = c y → c (x + y) ≠ c x

/-- The article's row words have exactly the lengths counted by the partition
Schur number. A nonempty palette lets us extend the word outside the interval. -/
theorem exists_sumFree_iff {m N : ℕ} (hm : 0 < m) :
    (∃ c : ℕ → Fin m, SumFree c N) ↔ N ≤ Nat.schurPartitionNumber m := by
  rw [← Nat.lt_add_one_iff, ← Nat.schurNumber_eq_schurPartitionNumber_add_one,
    Nat.lt_schurNumber_iff, Nat.isSchurRamsey_iff]
  push Not
  constructor
  · rintro ⟨c, hc⟩ _
    refine ⟨c, ?_⟩
    rintro x y z hx hy hz rfl hxy hyz
    exact hc x y (mem_Icc.mp hx).1 (mem_Icc.mp hy).1 (mem_Icc.mp hz).2 hxy
      (hxy.trans hyz).symm
  · intro h
    by_cases hN : 0 < N
    · obtain ⟨c, hc⟩ := h hN
      refine ⟨c, fun x y hx hy hxy he hs ↦ ?_⟩
      exact hc x y (x + y) (mem_Icc.mpr ⟨hx, by omega⟩) (mem_Icc.mpr ⟨hy, by omega⟩)
        (mem_Icc.mpr ⟨by omega, hxy⟩) rfl he (hs.trans he).symm
    · exact ⟨fun _ ↦ ⟨0, hm⟩, fun _ _ _ _ _ _ _ ↦ by omega⟩

/-- The finite upper threshold in inequalities (2)–(5) is already a forcing length. -/
theorem schurPartitionNumber_lt_schurBound (m : ℕ) :
    Nat.schurPartitionNumber m < Nat.schurBound m := by
  by_contra! h
  obtain ⟨C, hc⟩ := Nat.le_schurPartitionNumber_iff.mp h
  obtain ⟨_, hcover, hfree⟩ := Nat.isSumFreePartition_iff.mp hc
  exact Nat.not_subset_iUnion_isSumFree_schurBound m hfree hcover.ge

private theorem bounds_agree (m : ℕ) :
    Nat.schurBound m = Combinatorics.HindmanRado.schurRamseyBound m := by
  induction m with
  | zero => rw [Nat.schurBound_zero, Combinatorics.HindmanRado.schurRamseyBound_zero]
  | succ m ih =>
    rw [Nat.schurBound_succ, Combinatorics.HindmanRado.schurRamseyBound_succ, ih]

/-- The lower and upper bounds for the maximal scheme length on pp. 116–117. -/
theorem schurPartitionNumber_bounds {m : ℕ} (hm : 0 < m) :
    (3 ^ m - 1) / 2 ≤ Nat.schurPartitionNumber m ∧
      (Nat.schurPartitionNumber m : ℝ) < m.factorial * Real.exp 1 := by
  constructor
  · have h := Nat.three_pow_add_one_div_two_le_schurNumber m
    rw [Nat.schurNumber_eq_schurPartitionNumber_add_one] at h
    have : 0 < (3 : ℕ) ^ m := by positivity
    omega
  · have h := schurPartitionNumber_lt_schurBound m
    rw [bounds_agree, Combinatorics.HindmanRado.schurRamseyBound_eq_floor_factorial_exp hm] at h
    exact lt_of_lt_of_le (Nat.cast_lt.mpr h) (Nat.floor_le (by positivity))

/-- Schur's Hilfssatz (p. 114), in the original difference notation. -/
theorem schur_difference {m N : ℕ} (c : ℕ → Fin m)
    (hN : (m.factorial : ℝ) * Real.exp 1 < N) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ b ≤ N ∧ c a = c b ∧ c (b - a) = c a := by
  have hm : 0 < m := Nat.zero_lt_of_lt (c 0).isLt
  have h : Nat.schurPartitionNumber m < N := by
    exact_mod_cast (schurPartitionNumber_bounds hm).2.trans hN
  have hf := Nat.schurNumber_le_iff.mp
    ((Nat.schurNumber_eq_schurPartitionNumber_add_one m).trans_le h)
  obtain ⟨a, d, b, ha, hd, hb, had, he, he'⟩ := (Nat.isSchurRamsey_iff.mp hf).2 c
  have hd' := (mem_Icc.mp hd).1
  refine ⟨a, b, (mem_Icc.mp ha).1, by omega, (mem_Icc.mp hb).2, he.trans he', ?_⟩
  rw [← had, Nat.add_sub_cancel_left, he]

/-! ## Prime-field power residues (pp. 114–115) -/

/-- The gcd reduction on p. 115: a nonzero `gcd(m,p−1)`-th power modulo a prime
is itself an `m`-th power. -/
theorem gcd_power {m p : ℕ} [Fact p.Prime] (x : (ZMod p)ˣ) :
    ∃ y : (ZMod p)ˣ, y ^ m = x ^ m.gcd (p - 1) := by
  have hcard : p - 1 = Fintype.card (ZMod p)ˣ := by rw [Fintype.card_units, ZMod.card]
  refine ⟨x ^ m.gcdA (p - 1), ?_⟩
  rw [← zpow_natCast x, Nat.gcd_eq_gcd_ab, zpow_add, zpow_mul x (↑(p - 1 : ℕ)),
    zpow_natCast, hcard, pow_card_eq_one, one_zpow, mul_one, mul_comm (m : ℤ),
    zpow_mul, zpow_natCast]

private theorem power_rows {m p : ℕ} (hm : 0 < m) [Fact p.Prime] :
    ∃ (c : ℕ → Fin (m.gcd (p - 1))) (g : (ZMod p)ˣ), ∀ j : ℕ, 0 < j → j < p →
      ∃ u : (ZMod p)ˣ, (j : ZMod p) = ↑(g ^ (c j).val * u ^ m) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
  have hex : ∀ j : ℕ, ∃ k : ℕ, 0 < j → j < p → (j : ZMod p) = ↑(g ^ k) := by
    intro j
    by_cases hj : 0 < j ∧ j < p
    · have hj0 : (j : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt hj.1 hj.2
      obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp (hg (Units.mk0 _ hj0))
      exact ⟨k, fun _ _ ↦ by rw [hk]; rfl⟩
    · exact ⟨0, fun a b ↦ (hj ⟨a, b⟩).elim⟩
  choose f hf using hex
  let d := m.gcd (p - 1)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hm
  refine ⟨fun j ↦ ⟨f j % d, Nat.mod_lt _ hd⟩, g, fun j hj hp ↦ ?_⟩
  obtain ⟨u, hu⟩ := gcd_power (m := m) (g ^ (f j / d))
  refine ⟨u, ?_⟩
  change (j : ZMod p) = ↑(g ^ (f j % d) * u ^ m)
  rw [hu, ← pow_mul, mul_comm _ d, ← pow_add, Nat.mod_add_div, hf j hj hp]

private theorem units_solution {m p : ℕ} (hm : 0 < m) [Fact p.Prime]
    (h : Nat.IsSchurRamsey (p - 1) (m.gcd (p - 1))) :
    ∃ x y z : (ZMod p)ˣ, (x : ZMod p) ^ m + (y : ZMod p) ^ m = (z : ZMod p) ^ m := by
  obtain ⟨c, g, hc⟩ := power_rows hm (p := p)
  obtain ⟨i, j, _, hi, hj, hij, rfl, he, he'⟩ := (Nat.isSchurRamsey_iff.mp h).2 c
  rw [mem_Icc] at hi hj hij
  obtain ⟨x, hx⟩ := hc i hi.1 (by omega)
  obtain ⟨y, hy⟩ := hc j hj.1 (by omega)
  obtain ⟨z, hz⟩ := hc (i + j) hij.1 (by omega)
  rw [← he] at hy
  rw [← (he.trans he'), Nat.cast_add, hx, hy] at hz
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, ← mul_add] at hz
  exact ⟨x, y, z, mul_left_cancel₀ (pow_ne_zero _ g.ne_zero) hz⟩

/-- The prime-field conclusion at the threshold supplied by the row method,
retaining the reduction to the gcd from p. 115. -/
theorem fermat_congruence_of_partition {m p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (h : Nat.schurPartitionNumber (m.gcd (p - 1)) < p - 1) :
    ∃ x y z : ℕ, x.Coprime p ∧ y.Coprime p ∧ z.Coprime p ∧
      x ^ m + y ^ m ≡ z ^ m [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  have hf := Nat.schurNumber_le_iff.mp
    ((Nat.schurNumber_eq_schurPartitionNumber_add_one _).trans_le h)
  obtain ⟨x, y, z, he⟩ := units_solution hm hf
  refine ⟨_, _, _, ZMod.val_coe_unit_coprime x, ZMod.val_coe_unit_coprime y,
    ZMod.val_coe_unit_coprime z, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add]
  simpa only [Nat.cast_pow, ZMod.natCast_zmod_val] using he

/-- Dickson's congruence (1) with Schur's explicit threshold `m! e + 1`,
for every positive exponent, not only for prime exponents. -/
theorem fermat_congruence {m p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (h : (m.factorial : ℝ) * Real.exp 1 + 1 < p) :
    ∃ x y z : ℕ, x.Coprime p ∧ y.Coprime p ∧ z.Coprime p ∧
      x ^ m + y ^ m ≡ z ^ m [MOD p] := by
  refine fermat_congruence_of_partition hm hp ?_
  have hfac : ((m.gcd (p - 1)).factorial : ℝ) ≤ m.factorial := by
    exact_mod_cast Nat.factorial_le (Nat.gcd_le_left (p - 1) hm)
  have hrow := ((schurPartitionNumber_bounds (m := m.gcd (p - 1))
    (Nat.gcd_pos_of_pos_left _ hm)).2).trans_le
    (mul_le_mul_of_nonneg_right hfac (Real.exp_pos 1).le)
  have ht : (Nat.schurPartitionNumber (m.gcd (p - 1)) : ℝ) + 1 < p := by linarith
  have ht' : Nat.schurPartitionNumber (m.gcd (p - 1)) + 1 < p := by exact_mod_cast ht
  omega

/-- Integer form of the congruence, with the coprimality conditions explicit. -/
theorem fermat_congruence_int {m p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (h : (m.factorial : ℝ) * Real.exp 1 + 1 < p) :
    ∃ x y z : ℤ, IsCoprime x (p : ℤ) ∧ IsCoprime y (p : ℤ) ∧ IsCoprime z (p : ℤ) ∧
      x ^ m + y ^ m ≡ z ^ m [ZMOD (p : ℤ)] := by
  obtain ⟨x, y, z, hx, hy, hz, he⟩ := fermat_congruence hm hp h
  refine ⟨x, y, z, hx.isCoprime, hy.isCoprime, hz.isCoprime, ?_⟩
  rw [← ZMod.intCast_eq_intCast_iff]
  rw [← ZMod.natCast_eq_natCast_iff] at he
  simpa only [Int.cast_add, Int.cast_pow, Int.cast_natCast, Nat.cast_add, Nat.cast_pow] using he

/-! ## Schur's explicit construction and the footnote on p. 117 -/

/-- Put `3x` and `3x−1` in the old row of `x`; use colour zero for the new row. -/
def tripleRows {m : ℕ} (c : ℕ → Fin m) (n : ℕ) : Fin (m + 1) :=
  if n % 3 = 1 then 0 else (c ((n + 1) / 3)).succ

/-- The operation on schemes described on p. 117 preserves the required property. -/
theorem SumFree.tripleRows {m N : ℕ} {c : ℕ → Fin m} (hc : SumFree c N) :
    SumFree (tripleRows c) (3 * N + 1) := by
  intro x y hx hy h hxy hs
  by_cases hx' : x % 3 = 1 <;> by_cases hy' : y % 3 = 1 <;>
    by_cases hs' : (x + y) % 3 = 1 <;>
    simp only [Papers.schur_fermat_congruence.tripleRows, hx', hy', hs', ite_true, ite_false,
      Fin.succ_inj, Fin.succ_ne_zero] at hxy hs
  · omega
  · exact Fin.succ_ne_zero _ hxy.symm
  · exact Fin.succ_ne_zero _ hs.symm
  · have hd : (x + 1) / 3 + (y + 1) / 3 = (x + y + 1) / 3 := by omega
    exact hc _ _ (by omega) (by omega) (by omega) hxy (by rw [hd]; exact hs)

/-- Schur's starting example `{1,4}, {2,3}`. -/
def twoRows (i : ℕ) : Fin 2 := if i = 1 ∨ i = 4 then 0 else 1

/-- Both schemes printed on p. 117 are sum-free. -/
theorem example_schemes : SumFree twoRows 4 ∧ SumFree (tripleRows twoRows) 13 := by
  have h : SumFree twoRows 4 := by
    intro x y hx hy hxy
    unfold twoRows
    split_ifs <;> omega
  exact ⟨h, h.tripleRows⟩

/-- Read the three rows of the worked example in increasing numerical order. -/
theorem example_entries :
    (List.range 13).map (fun i ↦ tripleRows twoRows (i + 1)) =
      ([0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0] : List (Fin 3)) := by decide

private def initialRows (c : ℕ → Fin 3) (j : ℕ) : List ℕ :=
  (List.range j).map (fun i ↦ (c (i + 1)).val)

private def canAppend (w : List ℕ) (k : ℕ) : Bool :=
  (List.range w.length).all fun i ↦ !(w[i]? == some k && w[w.length - 1 - i]? == some k)

private def extendRows (w : List ℕ) : ℕ → Bool
  | 0 => true
  | t + 1 => [0, 1, 2].any fun k ↦ canAppend w k && extendRows (w ++ [k]) t

private theorem canAppend_of_sumFree {c : ℕ → Fin 3} {N : ℕ} (hc : SumFree c N)
    {j : ℕ} (hj : j < N) : canAppend (initialRows c j) (c (j + 1)).val = true := by
  rw [canAppend, List.all_eq_true]
  intro i hi
  simp only [initialRows, List.length_map, List.length_range, List.mem_range] at hi ⊢
  rw [List.getElem?_eq_getElem (by simpa using hi),
    List.getElem?_eq_getElem (by simp; omega)]
  simp only [List.getElem_map, List.getElem_range, Bool.not_eq_true', Bool.and_eq_false_imp,
    beq_iff_eq, Option.some.injEq, beq_eq_false_iff_ne, ne_eq]
  intro hi' hne
  have hy : c (j - 1 - i + 1) = c (j + 1) := Fin.ext hne
  have hx : c (i + 1) = c (j + 1) := Fin.ext hi'
  have e : i + 1 + (j - 1 - i + 1) = j + 1 := by omega
  exact hc _ _ (by omega) (by omega) (by omega) (hx.trans hy.symm) (by rw [e]; exact hx.symm)

private theorem extendRows_of_sumFree {c : ℕ → Fin 3} {j t : ℕ}
    (hc : SumFree c (j + t)) : extendRows (initialRows c j) t = true := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    rw [extendRows, List.any_eq_true]
    refine ⟨(c (j + 1)).val, ?_, ?_⟩
    · have h := (c (j + 1)).isLt
      simp
      omega
    · rw [Bool.and_eq_true]
      refine ⟨canAppend_of_sumFree hc (by omega), ?_⟩
      have he : initialRows c (j + 1) = initialRows c j ++ [(c (j + 1)).val] := by
        simp [initialRows, List.range_succ]
      rw [← he]
      exact ih (by rw [show j + 1 + t = j + t.succ by omega]; exact hc)

private theorem no_extension : extendRows [] 14 = false := by decide +kernel

/-- A kernel-checked prefix search on three colours rules out length 14. -/
theorem schurPartitionNumber_three : Nat.schurPartitionNumber 3 = 13 := by
  refine le_antisymm ?_ ((exists_sumFree_iff (m := 3) (N := 13) (by decide)).mp
    ⟨_, example_schemes.2⟩)
  by_contra! h
  obtain ⟨c, hc⟩ := (exists_sumFree_iff (m := 3) (N := 0 + 14) (by decide)).mpr h
  have he : extendRows [] 14 = true := extendRows_of_sumFree (j := 0) (t := 14) hc
  exact Bool.false_ne_true (no_extension.symm.trans he)

/-- The footnote on p. 117: the geometric estimate is sharp exactly for one,
two or three rows. For four rows the width-ten template already gives 42 > 40. -/
theorem schurPartitionNumber_eq_iff {m : ℕ} (hm : 0 < m) :
    Nat.schurPartitionNumber m = (3 ^ m - 1) / 2 ↔ m ≤ 3 := by
  constructor
  · intro he
    by_contra! h
    have hstrict : 3 ^ m < 2 * Nat.schurPartitionNumber m + 1 := by
      clear he hm
      change 4 ≤ m at h
      induction m, h using Nat.le_induction with
      | base =>
        have h4 := Nat.ten_mul_schurPartitionNumber_add_two_le 2
        rw [Nat.schurPartitionNumber_two] at h4
        change 42 ≤ Nat.schurPartitionNumber 4 at h4
        omega
      | succ m _ ih =>
        have hstep := Nat.three_mul_schurPartitionNumber_add_one_le m
        rw [pow_succ]
        omega
    have : 0 < (3 : ℕ) ^ m := by positivity
    omega
  · intro h
    interval_cases m <;> simp [schurPartitionNumber_three]

/-- At the maximum every row is occupied, even though the definition allows empty rows. -/
theorem all_rows_used {m : ℕ} {c : ℕ → Fin m} (hc : SumFree c (Nat.schurPartitionNumber m))
    (i : Fin m) : ∃ x : ℕ, 0 < x ∧ x ≤ Nat.schurPartitionNumber m ∧ c x = i := by
  by_contra! h
  let d (x : ℕ) := if x ≤ Nat.schurPartitionNumber m then c x else i
  have hd : ∃ e : ℕ → Fin m, SumFree e (Nat.schurPartitionNumber m + 1) := by
    refine ⟨d, ?_⟩
    intro x y hx hy hxy he hs
    have hx' : x ≤ Nat.schurPartitionNumber m := by omega
    have hy' : y ≤ Nat.schurPartitionNumber m := by omega
    simp only [d, ite_eq_left hx', ite_eq_left hy'] at he hs
    by_cases hl : x + y ≤ Nat.schurPartitionNumber m
    · exact hc x y hx hy hl he ((ite_eq_left hl).symm.trans hs)
    · exact h x hx hx' (hs.symm.trans (ite_eq_right hl))
  exact Nat.lt_irrefl _ ((exists_sumFree_iff (Nat.zero_lt_of_lt i.isLt)).mp hd)

/-! ## Comparison with the cited polynomial (pp. 116–117) -/

/-- The polynomial attributed to Dickson on p. 116. We compare the two bounds;
the earlier prime-exponent estimate itself is cited there, not proved by Schur. -/
def dicksonBound (m : ℕ) : ℤ :=
  (m : ℤ) ^ 4 - 6 * (m : ℤ) ^ 3 + 13 * (m : ℤ) ^ 2 - 6 * (m : ℤ) + 1

private theorem dicksonBound_pos (k : ℕ) : 0 < dicksonBound (k + 7) := by
  unfold dicksonBound
  push_cast
  ring_nf
  positivity

private theorem dicksonBound_step (k : ℕ) :
    dicksonBound (k + 1 + 7) < 2 * dicksonBound (k + 7) := by
  rw [← sub_pos]
  unfold dicksonBound
  push_cast
  ring_nf
  positivity

private theorem dicksonBound_scaled (k : ℕ) :
    ((k : ℤ) + 2) * dicksonBound (k + 7) < (3 : ℤ) ^ (k + 7) - 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k.succ + 7 = k + 7 + 1 by omega, pow_succ, Nat.cast_succ]
    have hs := mul_lt_mul_of_pos_left (dicksonBound_step k)
      (show 0 < (k : ℤ) + 1 + 2 by omega)
    have hn := mul_nonneg (Int.natCast_nonneg k) (dicksonBound_pos k).le
    rw [show k + 1 + 7 = k + 7 + 1 by omega] at hs
    linarith only [hs, hn, ih]

/-- The geometric lower bound grows faster than the cited polynomial: it
strictly exceeds every fixed multiple from an explicit threshold on. -/
theorem dickson_comparison {C m : ℕ} (h : 2 * C + 5 ≤ m) (hm : 7 ≤ m) :
    (C : ℤ) * dicksonBound m < (((3 ^ m - 1) / 2 : ℕ) : ℤ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hle : 2 * (C : ℤ) ≤ (k : ℤ) + 2 := by omega
  have hlt := (mul_le_mul_of_nonneg_right hle (dicksonBound_pos k).le).trans_lt
    (dicksonBound_scaled k)
  have hg : (3 : ℤ) ^ (k + 7) = (↑(3 ^ (k + 7) : ℕ) : ℤ) := by push_cast; rfl
  rw [hg, mul_assoc] at hlt
  have he := geom_sum_mul_add (2 : ℕ) (k + 7)
  change (∑ i ∈ range (k + 7), (3 : ℕ) ^ i) * 2 + 1 = 3 ^ (k + 7) at he
  omega

/-- The specific comparison from p. 117, starting at `m = 7`. -/
theorem dicksonBound_lt_geometric {m : ℕ} (hm : 7 ≤ m) :
    dicksonBound m < (((3 ^ m - 1) / 2 : ℕ) : ℤ) := by
  simpa using dickson_comparison (C := 1) hm hm

end

end Papers.schur_fermat_congruence
