/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
Based on Henry Maurice Sheffer, Trans. Amer. Math. Soc. 14 (1913), 481–488,
https://doi.org/10.1090/S0002-9947-1913-1500960-1 (public domain).
-/
module

public import Papers.sheffer_five_postulates.Base
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! # All five of Sheffer's counterinterpretations, p. 483 -/

@[expose] public section

namespace Papers.sheffer_five_postulates

universe u
variable {α : Type u}


/-- Restrict an ordinary one-valued operation into an ambient type to a specified
class, as in the paper's definition on p. 481. Only outside results are collapsed. -/
noncomputable def restrictRule {U : Type u} (K : Set U) (g : K → K → U) : Rule K :=
  fun a b => by
    classical
    exact if h : g a b ∈ K then some ⟨g a b,h⟩ else none

theorem restrictRule_some_iff {U : Type u} (K : Set U) (g : K → K → U) (a b c : K) :
    restrictRule K g a b = some c ↔ g a b = (c : U) := by
  classical
  by_cases h : g a b ∈ K
  · simp only [restrictRule,dite_eq_left h,Option.some.injEq]
    exact Subtype.ext_iff
  · simp only [restrictRule,dite_eq_right h,reduceCtorEq,false_iff]
    intro e
    apply h
    rw [e]
    exact c.property

/-- Postulate 2 is literally closure of the ambient operation on this class. -/
theorem closed_restrict_iff {U : Type u} (K : Set U) (g : K → K → U) :
    Closed (restrictRule K g) ↔ ∀ a b : K, g a b ∈ K := by
  constructor
  · intro hc a b
    obtain ⟨c,hc'⟩ := hc a b
    rw [(restrictRule_some_iff K g a b c).1 hc']
    exact c.property
  · intro hc a b
    exact ⟨⟨g a b,hc a b⟩,(restrictRule_some_iff ..).2 rfl⟩

/-- The two-element interpretation in the paper, with `m=false` and `n=true`. -/
def rejection (a b : Bool) := !(a || b)

theorem consistency : Five (total rejection) := by
  apply (five_total _).2
  exact ⟨⟨false,true,by decide⟩, ⟨by decide,by decide,by decide⟩⟩

/-- The singleton interpretation also witnesses the optional weaker first postulate 1′. -/
theorem singleton_interpretation :
    Nonempty Unit ∧ ¬ AtLeastTwo Unit ∧ Closed (total (fun _ _ : Unit => ())) ∧
      P3 (total (fun _ _ : Unit => ())) ∧ P4 (total (fun _ _ : Unit => ())) ∧
      P5 (total (fun _ _ : Unit => ())) := by
  refine ⟨⟨()⟩, ?_, closed_total _, (p3_total _).2 (fun _ => Subsingleton.elim _ _),
    (p4_total _).2 (fun _ _ => Subsingleton.elim _ _),
    (p5_total _).2 (fun _ _ _ => Subsingleton.elim _ _)⟩
  rintro ⟨x,y,h⟩
  exact h (Subsingleton.elim x y)

/-- Values from unequal elements fall outside the class; they are not defaulted
to a member. This makes postulate 2 independent for every nontrivial carrier. -/
def diagonalRule [DecidableEq α] (x y : α) : Option α := if x = y then some x else none

theorem diagonal_interpretation [DecidableEq α] (hn : AtLeastTwo α) :
    AtLeastTwo α ∧ ¬ Closed (diagonalRule (α := α)) ∧ P3 (diagonalRule (α := α)) ∧
      P4 (diagonalRule (α := α)) ∧ P5 (diagonalRule (α := α)) := by
  refine ⟨hn, ?_, ?_, ?_, ?_⟩
  · obtain ⟨x,y,hxy⟩ := hn
    intro hc
    obtain ⟨z,hz⟩ := hc x y
    simp [diagonalRule,hxy] at hz
  · intro a
    simp [primeOpt,app,diagonalRule]
  · intro a b
    by_cases h : a = b
    · subst b; simp [primeOpt,app,diagonalRule]
    · simp [primeOpt,app,diagonalRule,h]
  · intro a b c
    by_cases hbc : b = c
    · subst c
      by_cases hab : a = b
      · subst b; simp [primeOpt,app,diagonalRule]
      · simp [primeOpt,app,diagonalRule,hab,Ne.symm hab]
    · simp [primeOpt,app,diagonalRule,hbc]

/-- The original second counterinterpretation exists on every carrier with two
distinct members; decidable equality is not an assumption on this statement. -/
theorem closure_countermodel_any_carrier (hn : AtLeastTwo α) :
    ∃ r : Rule α, (∀ a b, (r a b = some a ↔ a = b) ∧ (r a b = none ↔ a ≠ b)) ∧
      ¬ Closed r ∧ P3 r ∧ P4 r ∧ P5 r := by
  classical
  refine ⟨diagonalRule,?_,(diagonal_interpretation hn).2⟩
  intro a b
  by_cases h : a = b <;> simp [diagonalRule,h]

/-- Both inputs have the constant value `m` as their output. -/
theorem constant_interpretation :
    AtLeastTwo Bool ∧ Closed (total (fun _ _ : Bool => false)) ∧
    ¬ P3 (total (fun _ _ : Bool => false)) ∧ P4 (total (fun _ _ : Bool => false)) ∧
      P5 (total (fun _ _ : Bool => false)) := by
  refine ⟨⟨false,true,by decide⟩, closed_total _, ?_, (p4_total _).2 (by decide),
    (p5_total _).2 (by decide)⟩
  intro h
  have hn := (p3_total _).1 h true
  contradiction

/-- The signed arithmetic mean, on all rationals, not a sampled finite substitute. -/
def signedMean (x y : ℚ) : ℚ := -(x + y) / 2

/-- Sheffer's stronger statement identifying exactly when postulate 4's equation holds. -/
theorem signedMean_p4_at (a b : ℚ) :
    signedMean a (signedMean b (prime signedMean b)) = prime signedMean a ↔ a = 0 := by
  unfold prime signedMean
  have e : ∀ x y : ℚ, - (x + - (y + - (y+y) / 2) / 2) / 2 = -x/2 := by intros; ring
  rw [e]
  constructor
  · intro h
    calc
      a = 2 * (-a/2 - -(a+a)/2) := by ring
      _ = 0 := by rw [h]; ring
  · rintro rfl; norm_num

theorem rational_interpretation :
    AtLeastTwo ℚ ∧ Closed (total signedMean) ∧ P3 (total signedMean) ∧
    ¬ P4 (total signedMean) ∧ P5 (total signedMean) := by
  refine ⟨⟨0,1,by decide⟩, closed_total _, (p3_total _).2 ?_, ?_, (p5_total _).2 ?_⟩
  · intro a; unfold prime signedMean; ring
  · intro h
    exact one_ne_zero ((signedMean_p4_at 1 0).1 ((p4_total _).1 h 1 0))
  · intro a b c; unfold prime signedMean; ring

/-- The three elements `l,m,n` in the last independence table. -/
inductive Three | l | m | n deriving DecidableEq

/-- Rows, then columns, in Sheffer's table: `l m n`, `n n l`, `m l m`. -/
def threeTable : Three → Three → Three
  | .l, b => b
  | .m, .l => .n
  | .m, .m => .n
  | .m, .n => .l
  | .n, .l => .m
  | .n, .m => .l
  | .n, .n => .m

theorem three_interpretation :
    AtLeastTwo Three ∧ Closed (total threeTable) ∧ P3 (total threeTable) ∧
    P4 (total threeTable) ∧ ¬ P5 (total threeTable) := by
  refine ⟨⟨.l,.m,by decide⟩, closed_total _, (p3_total _).2 ?_, (p4_total _).2 ?_, ?_⟩
  · intro a; cases a <;> rfl
  · intro a b; cases a <;> cases b <;> rfl
  · intro h
    have bad := (p5_total _).1 h .l .l .m
    contradiction

/-- No one of the five postulates is a consequence of the other four. Each
failure below uses the corresponding actual interpretation on p. 483. -/
theorem five_logically_independent :
    (¬ ∀ (α : Type) (r : Rule α), Closed r ∧ P3 r ∧ P4 r ∧ P5 r → AtLeastTwo α) ∧
    (¬ ∀ (α : Type) (r : Rule α), AtLeastTwo α ∧ P3 r ∧ P4 r ∧ P5 r → Closed r) ∧
    (¬ ∀ (α : Type) (r : Rule α), AtLeastTwo α ∧ Closed r ∧ P4 r ∧ P5 r → P3 r) ∧
    (¬ ∀ (α : Type) (r : Rule α), AtLeastTwo α ∧ Closed r ∧ P3 r ∧ P5 r → P4 r) ∧
    (¬ ∀ (α : Type) (r : Rule α), AtLeastTwo α ∧ Closed r ∧ P3 r ∧ P4 r → P5 r) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro h
  · obtain ⟨_,h1,h2,h3,h4,h5⟩ := singleton_interpretation
    exact h1 (h Unit _ ⟨h2,h3,h4,h5⟩)
  · obtain ⟨h1,h2,h3,h4,h5⟩ := diagonal_interpretation (α := Bool) ⟨false,true,by decide⟩
    exact h2 (h Bool _ ⟨h1,h3,h4,h5⟩)
  · obtain ⟨h1,h2,h3,h4,h5⟩ := constant_interpretation
    exact h3 (h Bool _ ⟨h1,h2,h4,h5⟩)
  · obtain ⟨h1,h2,h3,h4,h5⟩ := rational_interpretation
    exact h4 (h ℚ _ ⟨h1,h2,h3,h5⟩)
  · obtain ⟨h1,h2,h3,h4,h5⟩ := three_interpretation
    exact h5 (h Three _ ⟨h1,h2,h3,h4⟩)

end Papers.sheffer_five_postulates
