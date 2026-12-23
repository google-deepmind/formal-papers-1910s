/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
Based on Henry Maurice Sheffer, Trans. Amer. Math. Soc. 14 (1913), 481–488,
https://doi.org/10.1090/S0002-9947-1913-1500960-1 (public domain).
-/
module

public import Papers.sheffer_five_postulates.Huntington

/-! # Deductions A–V and the two directions of the Boolean presentation theorem -/

@[expose] public section

namespace Papers.sheffer_five_postulates

universe u
variable {α : Type u} {f : α → α → α}

namespace Equations

theorem prime_injective (h : Equations f) : Function.Injective (prime f) :=
  Function.Involutive.injective h.involutive

/-- Theorem A: commutativity is deduced by substituting the same primed argument
twice into postulate 5. -/
theorem symm (h : Equations f) (a b : α) : f a b = f b a := by
  apply h.prime_injective
  have eq := h.distribute a (prime f b) (prime f b)
  change prime f (f a (prime f (prime f b))) =
    prime f (f (prime f (prime f b)) a) at eq
  simpa only [h.involutive] using eq

/-- Theorem B: the proposed zero does not depend on the witness. -/
theorem same_zero (h : Equations f) (a b : α) : f a (prime f a) = f b (prime f b) := by
  apply h.prime_injective
  exact (h.neutral _ b).symm.trans ((h.symm _ _).trans (h.neutral _ a))

/-- Construct both source operations and the complement. Since they are defined on
the carrier, Ia/Ib hold; II gives units, III commutativity, IV distributivity and V
complementarity. Only one element is required for this construction. -/
def presentation (h : Equations f) (k : α) : Presentation α where
  join a b := prime f (f a b)
  meet a b := f (prime f a) (prime f b)
  zero := f k (prime f k)
  one := prime f (f k (prime f k))
  neg := prime f
  join_unit a := by
    change prime f (f a (f k (prime f k))) = a
    rw [h.neutral,h.involutive]
  meet_unit a := by
    change f (prime f a) (prime f (prime f (f k (prime f k)))) = a
    rw [h.involutive,h.neutral,h.involutive]
  join_symm a b := congrArg (prime f) (h.symm a b)
  meet_symm _ _ := h.symm ..
  join_dist a b c := by
    rw [h.distribute,h.involutive,h.involutive,h.involutive,h.involutive,
      h.symm b a,h.symm c a]
  meet_dist a b c := by
    rw [h.involutive]
    apply h.prime_injective
    rw [h.distribute,h.involutive,h.symm (prime f b) _,h.symm (prime f c) _]
  join_neg a := congrArg (prime f) (h.same_zero a k)
  meet_neg a := by
    rw [h.involutive,h.symm (prime f a),h.same_zero a k]

end Equations

/-- The source's rejection, not the modern alternate NAND convention. -/
def nor [BooleanAlgebra α] (a b : α) := (a ⊔ b)ᶜ

@[simp] theorem prime_nor [BooleanAlgebra α] (x : α) : prime nor x = xᶜ := by
  simp [prime,nor]

/-- The construction goes both ways: rejection on every Boolean algebra satisfies
the three equations, even before imposing nontriviality. -/
theorem nor_equations [BooleanAlgebra α] : Equations (nor (α := α)) where
  involutive a := by simp only [prime_nor,compl_compl]
  neutral a b := by
    simp only [prime_nor]
    change (a ⊔ (b ⊔ bᶜ)ᶜ)ᶜ = aᶜ
    simp
  distribute a b c := by
    simp only [prime_nor]
    change ((a ⊔ (b ⊔ c)ᶜ)ᶜ)ᶜ = ((bᶜ ⊔ a)ᶜ ⊔ (cᶜ ⊔ a)ᶜ)ᶜ
    calc
      _ = a ⊔ (bᶜ ⊓ cᶜ) := by rw [compl_compl,compl_sup_distrib b c]
      _ = (a ⊔ bᶜ) ⊓ (a ⊔ cᶜ) := sup_inf_left ..
      _ = (bᶜ ⊔ a) ⊓ (cᶜ ⊔ a) := by rw [sup_comm a bᶜ,sup_comm a cᶜ]
      _ = _ := by rw [compl_sup_distrib ((bᶜ ⊔ a)ᶜ) ((cᶜ ⊔ a)ᶜ),compl_compl,compl_compl]

/-- The operation read back on the Boolean algebra we constructed is literally the
original stroke, not merely an operation which satisfies the same equations. -/
theorem stroke_recovered (h : Equations f) (k a b : α) :
    letI := (h.presentation k).booleanAlgebra
    nor a b = f a b :=
  h.involutive (f a b)

/-- Definitional characterization of a model of the five source postulates in terms
of Mathlib's Boolean algebras, on exactly the same carrier. -/
theorem five_iff_boolean_rejection (r : Rule α) :
    Five r ↔ AtLeastTwo α ∧ ∃ b : BooleanAlgebra α, r = total (@nor α b) := by
  constructor
  · intro hr
    obtain ⟨f,rfl,hn,h⟩ := (five_iff_closed_equations r).1 hr
    obtain ⟨k,l,hne⟩ := hn
    exact ⟨⟨k,l,hne⟩,(h.presentation k).booleanAlgebra, congrArg total
      (funext fun a => funext fun c => (stroke_recovered h k a c).symm)⟩
  · rintro ⟨hn,b,rfl⟩
    let _ : BooleanAlgebra α := b
    exact (five_total _).2 ⟨hn,nor_equations⟩


/-- If 1 is replaced by the source's 1′, the same conclusion allows the singleton
Boolean algebra but still excludes the empty carrier. -/
theorem weak_iff_boolean_rejection (r : Rule α) :
    (Nonempty α ∧ Closed r ∧ P3 r ∧ P4 r ∧ P5 r) ↔
      Nonempty α ∧ ∃ b : BooleanAlgebra α, r = total (@nor α b) := by
  constructor
  · rintro ⟨⟨k⟩,hc,h3,h4,h5⟩
    have e := total_recover hc
    have h : Equations (recover hc) :=
      ⟨(p3_total _).1 (e.symm ▸ h3), (p4_total _).1 (e.symm ▸ h4),
        (p5_total _).1 (e.symm ▸ h5)⟩
    exact ⟨⟨k⟩,(h.presentation k).booleanAlgebra, e.symm.trans (congrArg total
      (funext fun a => funext fun c => (stroke_recovered h k a c).symm))⟩
  · rintro ⟨hn,b,rfl⟩
    let _ : BooleanAlgebra α := b
    have h : Equations (@nor α b) := nor_equations
    exact ⟨hn,closed_total _,(p3_total _).2 h.involutive,(p4_total _).2 h.neutral,
      (p5_total _).2 h.distribute⟩

/-- Forward half of p. 486: the same explicitly defined join/meet give Huntington's
first postulate set. -/
theorem stroke_to_huntington (hn : AtLeastTwo α) (h : Equations f) :
    Huntington (fun a b => prime f (f a b)) (fun a b => f (prime f a) (prime f b)) := by
  obtain ⟨k,l,hne⟩ := hn
  exact (h.presentation k).huntington ⟨k,l,hne⟩

/-- Reverse half of p. 486, starting with the two unstructured operations and all
of Huntington's stated postulates. The new stroke is meet of the chosen complements. -/
theorem huntington_to_stroke {j m : α → α → α} (h : Huntington j m) :
    Five (total (fun x y => m (h.presentation.neg x) (h.presentation.neg y))) := by
  let _ : BooleanAlgebra α := h.presentation.booleanAlgebra
  have he : (fun x y => m (h.presentation.neg x) (h.presentation.neg y)) = nor := by
    funext x y
    change xᶜ ⊓ yᶜ = (x ⊔ y)ᶜ
    exact (compl_sup_distrib x y).symm
  rw [he]
  exact (five_total _).2 ⟨h.distinct,nor_equations⟩

/-- Dual convention from the footnote on p. 486 is the rejection of the order dual. -/
theorem nand_equations [BooleanAlgebra α] :
    Equations (fun a b : α => (a ⊓ b)ᶜ) := @nor_equations αᵒᵈ inferInstance

end Papers.sheffer_five_postulates
