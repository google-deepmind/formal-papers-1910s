/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
Based on Henry Maurice Sheffer, Trans. Amer. Math. Soc. 14 (1913), 481–488,
https://doi.org/10.1090/S0002-9947-1913-1500960-1 (public domain).
-/
module

public import Papers.sheffer_five_postulates.Equivalence
public import Mathlib.Data.Fintype.Prod

/-! # The additional identities in the footnote on p. 484 -/

@[expose] public section

namespace Papers.sheffer_five_postulates

universe u
variable {α : Type u}

/-- The five supplementary identities C–G, including each of the six terms in F. -/
structure Supplementary (f : α → α → α) : Prop where
  C (a b) : f (f a b) (f a (prime f b)) = a
  D (a b) : prime f (f (prime f a) (f a b)) = f a (f (prime f a) (prime f b))
  E (a b) : prime f (f (f a (prime f b)) (f (prime f a) b)) =
    f (f a b) (f (prime f a) (prime f b))
  F (a b c) :
    let long := fun x y z => f x (f x (f y z))
    let short := fun x y z => f x (prime f (f y z))
    long a b c = long b c a ∧ long b c a = long c a b ∧ long c a b = short a b c ∧
    short a b c = short b c a ∧ short b c a = short c a b
  G (a b c) : f (f (prime f a) a) (f (f (prime f b) a) (f (prime f c) a)) = f a (f b c)

private theorem long_eq [BooleanAlgebra α] (a b c : α) :
    nor a (nor a (nor b c)) = aᶜ ⊓ (bᶜ ⊓ cᶜ) := by
  simp only [nor,compl_sup,compl_inf,compl_compl]
  rw [inf_sup_left]
  simp

private theorem short_eq [BooleanAlgebra α] (a b c : α) :
    nor a (prime nor (nor b c)) = aᶜ ⊓ (bᶜ ⊓ cᶜ) := by
  simp [nor,compl_sup,compl_inf]

theorem supplementary_nor [BooleanAlgebra α] : Supplementary (@nor α _) where
  C a b := by
    simp only [prime_nor,nor,compl_sup,compl_inf,compl_compl]
    rw [← sup_inf_left]
    simp
  D a b := by
    simp [nor,compl_sup,compl_compl]
  E a b := by
    simp only [prime_nor,nor,compl_sup,compl_inf,compl_compl]
    simp [inf_sup_left,inf_comm,sup_comm]
  F a b c := by
    dsimp only
    simp only [long_eq,short_eq]
    exact ⟨by ac_rfl,by ac_rfl,by ac_rfl,by ac_rfl,by ac_rfl⟩
  G a b c := by
    simp [nor,compl_sup,compl_inf,inf_sup_left,inf_comm,sup_comm]

/-- C–G hold in *every* model of the three equations, not just in a particular
truth table. If an element is supplied, even the optional singleton is included. -/
theorem supplementary_of_stroke {f : α → α → α} (h : Equations f) (k : α) :
    Supplementary f := by
  let _ : BooleanAlgebra α := (h.presentation k).booleanAlgebra
  have he : f = @nor α _ := funext fun a => funext fun b => (stroke_recovered h k a b).symm
  rw [he]
  exact supplementary_nor

/-- The introduction distinguishes a class of algebras from a categorical
presentation of one algebra. Here even the underlying carriers of two finite
models are not in bijection. -/
theorem noncategorical :
    Five (total (nor (α := Bool))) ∧ Five (total (nor (α := Bool × Bool))) ∧
      ¬ Nonempty (Bool ≃ Bool × Bool) := by
  refine ⟨(five_total _).2 ⟨⟨false,true,by decide⟩,nor_equations⟩,
    (five_total _).2 ⟨⟨(false,false),(true,true),by decide⟩,nor_equations⟩,?_⟩
  rintro ⟨e⟩
  exact (by decide : (2 : ℕ) ≠ 2 * 2) (by
    simpa only [Fintype.card_prod,Fintype.card_bool] using Fintype.card_congr e)

end Papers.sheffer_five_postulates
