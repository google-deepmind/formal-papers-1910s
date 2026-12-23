/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
Based on Henry Maurice Sheffer, Trans. Amer. Math. Soc. 14 (1913), 481–488,
https://doi.org/10.1090/S0002-9947-1913-1500960-1 (public domain).
-/
module

public import Papers.sheffer_five_postulates.Base

/-! # Huntington's first presentation, as reproduced in §1

The two operations are now on the carrier, expressing Ia and Ib. No associativity,
absorption, order or complement operator is assumed. The data `Presentation` record
chosen witnesses when converting to Mathlib's ordinary Boolean algebra.
-/

@[expose] public section

namespace Papers.sheffer_five_postulates

universe u
variable {α : Type u}

/-- A right identity for an operation. -/
def RightUnit (f : α → α → α) (z : α) : Prop := ∀ x, f x z = x

/-- A right identity, together with the assertion that it is the only one. -/
def UniqueUnit (f : α → α → α) (z : α) : Prop :=
  RightUnit f z ∧ ∀ z', RightUnit f z' → z' = z

/-- Two closed operations together with the exact remaining Huntington postulates
on p. 486. Postulate V has its own existence-and-uniqueness qualification. -/
structure Huntington (j m : α → α → α) : Prop where
  zero_exists : ∃ z, RightUnit j z
  one_exists : ∃ u, RightUnit m u
  join_symm (x y) : j x y = j y x
  meet_symm (x y) : m x y = m y x
  join_dist (x y z) : j x (m y z) = m (j x y) (j x z)
  meet_dist (x y z) : m x (j y z) = j (m x y) (m x z)
  complement (z u) : UniqueUnit j z → UniqueUnit m u →
    ∀ a, ∃ c, j a c = u ∧ m a c = z
  distinct : AtLeastTwo α

/-- A useful data version of the presentation: choices of neutral elements and of
complements, without assuming lattice laws or a prior order on the carrier. -/
structure Presentation (α : Type u) where
  /-- The operation Sheffer defines as the complement of a stroke. -/
  join : α → α → α
  /-- The operation Sheffer defines as the stroke of two complements. -/
  meet : α → α → α
  /-- The chosen right identity for the first operation (IIa). -/
  zero : α
  /-- The chosen right identity for the second operation (IIb). -/
  one : α
  /-- The common complement selected in postulate V. -/
  neg : α → α
  join_unit : RightUnit join zero
  meet_unit : RightUnit meet one
  join_symm (x y) : join x y = join y x
  meet_symm (x y) : meet x y = meet y x
  join_dist (x y z) : join x (meet y z) = meet (join x y) (join x z)
  meet_dist (x y z) : meet x (join y z) = join (meet x y) (meet x z)
  join_neg (x) : join x (neg x) = one
  meet_neg (x) : meet x (neg x) = zero

/-- Commutativity forces uniqueness of a right identity. -/
theorem uniqueUnit_of_comm {f : α → α → α} {z : α} (hc : ∀ x y, f x y = f y x)
    (hz : RightUnit f z) : UniqueUnit f z := by
  refine ⟨hz, ?_⟩
  intro w hw
  exact (hz w).symm.trans ((hc w z).trans (hw z))

/-- Turn the source's conditional V into chosen complements without enlarging the
class of models: the uniqueness qualifications follow from II and III alone. -/
noncomputable def Huntington.presentation {j m : α → α → α} (h : Huntington j m) :
    Presentation α where
  join := j
  meet := m
  zero := h.zero_exists.choose
  one := h.one_exists.choose
  neg x := (h.complement _ _ (uniqueUnit_of_comm h.join_symm h.zero_exists.choose_spec)
    (uniqueUnit_of_comm h.meet_symm h.one_exists.choose_spec) x).choose
  join_unit := h.zero_exists.choose_spec
  meet_unit := h.one_exists.choose_spec
  join_symm := h.join_symm
  meet_symm := h.meet_symm
  join_dist := h.join_dist
  meet_dist := h.meet_dist
  join_neg x := (h.complement _ _ (uniqueUnit_of_comm h.join_symm h.zero_exists.choose_spec)
    (uniqueUnit_of_comm h.meet_symm h.one_exists.choose_spec) x).choose_spec.1
  meet_neg x := (h.complement _ _ (uniqueUnit_of_comm h.join_symm h.zero_exists.choose_spec)
    (uniqueUnit_of_comm h.meet_symm h.one_exists.choose_spec) x).choose_spec.2

/-- A presentation with two elements gives the literal Huntington postulates. -/
theorem Presentation.huntington (p : Presentation α) (hn : AtLeastTwo α) :
    Huntington p.join p.meet where
  zero_exists := ⟨_,p.join_unit⟩
  one_exists := ⟨_,p.meet_unit⟩
  join_symm := p.join_symm
  meet_symm := p.meet_symm
  join_dist := p.join_dist
  meet_dist := p.meet_dist
  complement z u hz hu a := by
    rw [← hz.2 _ p.join_unit, ← hu.2 _ p.meet_unit]
    exact ⟨p.neg a,p.join_neg a,p.meet_neg a⟩
  distinct := hn

/-- Dual presentation swaps both operations and units. -/
def Presentation.dual (p : Presentation α) : Presentation α :=
  ⟨p.meet,p.join,p.one,p.zero,p.neg,p.meet_unit,p.join_unit,p.meet_symm,p.join_symm,
    p.meet_dist,p.join_dist,p.meet_neg,p.join_neg⟩

namespace Presentation

variable (p : Presentation α)

theorem join_one (a : α) : p.join a p.one = p.one := by
  calc
    p.join a p.one = p.meet (p.join a p.one) p.one := (p.meet_unit _).symm
    _ = p.meet (p.join a p.one) (p.join a (p.neg a)) := congrArg _ (p.join_neg a).symm
    _ = p.join a (p.meet p.one (p.neg a)) := (p.join_dist ..).symm
    _ = p.one := by rw [p.meet_symm p.one, p.meet_unit, p.join_neg]

theorem meet_zero (a : α) : p.meet a p.zero = p.zero := p.dual.join_one a

theorem join_absorb (a b : α) : p.join a (p.meet a b) = a := by
  calc
    _ = p.join (p.meet a p.one) (p.meet a b) := congrArg (p.join · _) (p.meet_unit a).symm
    _ = p.meet a (p.join p.one b) := (p.meet_dist ..).symm
    _ = a := by rw [p.join_symm p.one, p.join_one, p.meet_unit]

theorem meet_absorb (a b : α) : p.meet a (p.join a b) = a := p.dual.join_absorb a b

theorem meet_idem (a : α) : p.meet a a = a := by
  calc
    _ = p.meet a (p.join a p.zero) := congrArg (p.meet a) (p.join_unit a).symm
    _ = a := p.meet_absorb a p.zero

theorem meet_eq_left_iff (a b : α) : p.meet a b = a ↔ p.join a b = b := by
  constructor
  · intro h
    calc
      _ = p.join b (p.meet b a) := by rw [p.meet_symm b a,h,p.join_symm]
      _ = b := p.join_absorb ..
  · intro h
    simpa only [h] using p.meet_absorb a b

/-- Construct the canonical kind of Boolean algebra on the same carrier, using the
meet equation as its order. Transitivity and the universal properties follow directly
from the two distributive laws; associativity was not an extra input. -/
@[reducible] def booleanAlgebra : BooleanAlgebra α where
  le x y := p.meet x y = x
  le_refl := p.meet_idem
  le_trans x y z hxy hyz := by
    change p.meet x y = x at hxy
    change p.meet y z = y at hyz
    have hy := (p.meet_eq_left_iff y z).1 hyz
    calc
      p.meet x z = p.meet x (p.join y z) := congrArg _ hy.symm
      _ = p.join (p.meet x y) (p.meet x z) := p.meet_dist ..
      _ = x := by rw [hxy,p.join_absorb]
  le_antisymm x y hxy hyx := hxy.symm.trans ((p.meet_symm x y).trans hyx)
  sup := p.join
  inf := p.meet
  le_sup_left := p.meet_absorb
  le_sup_right x y := by rw [p.join_symm, p.meet_absorb]
  sup_le x y z hx hy := by
    change p.meet x z = x at hx
    change p.meet y z = y at hy
    rw [p.meet_symm _ z,p.meet_dist,p.meet_symm z x,p.meet_symm z y,hx,hy]
  inf_le_left x y := (p.meet_eq_left_iff _ _).2
    ((p.join_symm _ x).trans (p.join_absorb x y))
  inf_le_right x y := by
    rw [p.meet_symm x y]
    exact (p.meet_eq_left_iff _ _).2 ((p.join_symm _ y).trans (p.join_absorb ..))
  le_inf x y z hxy hxz := (p.meet_eq_left_iff _ _).2 (by
    rw [p.join_dist,(p.meet_eq_left_iff _ _).1 hxy,(p.meet_eq_left_iff _ _).1 hxz])
  le_sup_inf x y z := by
    change p.meet (p.meet (p.join x y) (p.join x z)) (p.join x (p.meet y z)) =
      p.meet (p.join x y) (p.join x z)
    rw [p.join_dist,p.meet_idem]
  top := p.one
  bot := p.zero
  compl := p.neg
  inf_compl_le_bot x := by
    change p.meet (p.meet x (p.neg x)) p.zero = p.meet x (p.neg x)
    rw [p.meet_neg,p.meet_idem]
  top_le_sup_compl x := by
    change p.meet p.one (p.join x (p.neg x)) = p.one
    rw [p.join_neg,p.meet_idem]
  le_top := p.meet_unit
  bot_le x := (p.meet_eq_left_iff _ _).2 ((p.join_symm p.zero x).trans (p.join_unit x))

end Presentation
end Papers.sheffer_five_postulates
