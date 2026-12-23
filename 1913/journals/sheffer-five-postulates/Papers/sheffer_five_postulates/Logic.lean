/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
Based on Henry Maurice Sheffer, Trans. Amer. Math. Soc. 14 (1913), 481–488,
https://doi.org/10.1090/S0002-9947-1913-1500960-1 (public domain).
-/
module

public import Papers.sheffer_five_postulates.Equivalence
public import Mathlib.ModelTheory.Semantics

/-! # The two primitive-constant reductions of §2, pp. 487–488 -/

@[expose] public section

namespace Papers.sheffer_five_postulates

universe u v
variable {ι : Type u} {α : Type v}

open FirstOrder

/-- The two function symbols of the customary propositional signature. -/
inductive UsualSymbol : ℕ → Type
  | neg : UsualSymbol 1
  | disj : UsualSymbol 2

/-- The sole symbol of the rejection signature is binary. -/
inductive RejectionSymbol : ℕ → Type
  | reject : RejectionSymbol 2

/-- The signature with unary negation, binary disjunction and no relation symbols. -/
abbrev usualLanguage : Language := ⟨UsualSymbol, fun _ => Empty⟩
/-- The signature with binary rejection as its only nonlogical symbol. -/
abbrev rejectionLanguage : Language := ⟨RejectionSymbol, fun _ => Empty⟩

/-- The primitive ideas are interpreted as Boolean operations; there are no relation symbols. -/
@[instance_reducible] def usualInterpretation [BooleanAlgebra α] : usualLanguage.Structure α where
  funMap := fun {_} op => match op with
    | .neg => fun ts => (ts 0)ᶜ
    | .disj => fun ts => ts 0 ⊔ ts 1

/-- Interpret the sole function symbol as Boolean rejection, that is, NOR. -/
@[instance_reducible] def rejectionInterpretation [BooleanAlgebra α] :
    rejectionLanguage.Structure α where
  funMap := fun {_} op => match op with
    | .reject => fun ts => nor (ts 0) (ts 1)

attribute [local instance] usualInterpretation rejectionInterpretation

/-- Write the two signatures as algebraic terms: the variables are elementary
propositions, not objects quantified over by the historical propositional language. -/
def rejectTerm (p q : rejectionLanguage.Term ι) : rejectionLanguage.Term ι :=
  .func .reject ![p,q]

/-- Theorem 1: translate the usual primitive ideas into rejection. -/
def toRejection : usualLanguage.Term ι → rejectionLanguage.Term ι
  | .var i => .var i
  | .func .neg ts => rejectTerm (toRejection (ts 0)) (toRejection (ts 0))
  | .func .disj ts =>
    let r := rejectTerm (toRejection (ts 0)) (toRejection (ts 1))
    rejectTerm r r

/-- The converse definition of rejection in terms of the two usual primitive ideas. -/
def toUsual : rejectionLanguage.Term ι → usualLanguage.Term ι
  | .var i => .var i
  | .func .reject ts =>
    let disj : usualLanguage.Term ι := .func .disj ![toUsual (ts 0),toUsual (ts 1)]
    .func .neg ![disj]

theorem usual_translation_correct [BooleanAlgebra α] (v : ι → α) (p : usualLanguage.Term ι) :
    (toRejection p).realize v = p.realize v := by
  induction p with
  | var => rfl
  | func op ts ih =>
    cases op with
    | neg =>
      change nor ((toRejection (ts 0)).realize v) ((toRejection (ts 0)).realize v) =
        ((ts 0).realize v)ᶜ
      rw [ih 0]
      simp [nor]
    | disj =>
      change nor (nor ((toRejection (ts 0)).realize v) ((toRejection (ts 1)).realize v))
        (nor ((toRejection (ts 0)).realize v) ((toRejection (ts 1)).realize v)) =
        (ts 0).realize v ⊔ (ts 1).realize v
      rw [ih 0,ih 1]
      simp [nor]

theorem rejection_translation_correct [BooleanAlgebra α] (v : ι → α)
    (p : rejectionLanguage.Term ι) : (toUsual p).realize v = p.realize v := by
  induction p with
  | var => rfl
  | func op ts ih =>
    cases op with
    | reject =>
      change ((toUsual (ts 0)).realize v ⊔ (toUsual (ts 1)).realize v)ᶜ =
        nor ((ts 0).realize v) ((ts 1).realize v)
      rw [ih 0,ih 1]
      rfl

/-- Source Theorem 2 at the level of formation rules: no pre-existing closure
of the class of elementary propositions is assumed. This uses exactly the three
definitions in Theorem 1, not completeness of a deductive calculus. -/
theorem formation_of_definitions {neg : α → α} {disj reject : α → α → α} (E : α → Prop)
    (rdef : ∀ p q, reject p q = neg (disj p q))
    (ndef : ∀ p, neg p = reject p p)
    (ddef : ∀ p q, disj p q = reject (reject p q) (reject p q)) :
    ((∀ p, E p → E (neg p)) ∧ (∀ p q, E p → E q → E (disj p q))) ↔
      ∀ p q, E p → E q → E (reject p q) := by
  constructor
  · rintro ⟨hn,hd⟩ p q hp hq
    rw [rdef]
    exact hn _ (hd _ _ hp hq)
  · intro hr
    constructor
    · intro p hp
      rw [ndef p]
      exact hr p p hp hp
    · intro p q hp hq
      rw [ddef p q]
      exact hr _ _ (hr _ _ hp hq) (hr _ _ hp hq)

/-- Principia *1.7 and *1.71 together are equivalent to Sheffer's *1.7′. -/
theorem elementary_formation [BooleanAlgebra α] (E : α → Prop) :
    ((∀ p, E p → E pᶜ) ∧ (∀ p q, E p → E q → E (p ⊔ q))) ↔
      ∀ p q, E p → E q → E (nor p q) :=
  formation_of_definitions E (fun _ _ => rfl) (by intro p; simp [nor])
    (by intro p q; simp [nor])

/-- The footnote dual: negation and conjunction as the two primitive ideas,
with the single dual stroke meaning “not both”. -/
theorem dual_elementary_formation [BooleanAlgebra α] (E : α → Prop) :
    ((∀ p, E p → E pᶜ) ∧ (∀ p q, E p → E q → E (p ⊓ q))) ↔
      ∀ p q, E p → E q → E (p ⊓ q)ᶜ :=
  @elementary_formation αᵒᵈ inferInstance E

end Papers.sheffer_five_postulates
