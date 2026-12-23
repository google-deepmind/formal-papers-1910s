/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
Based on Henry Maurice Sheffer, Trans. Amer. Math. Soc. 14 (1913), 481–488,
https://doi.org/10.1090/S0002-9947-1913-1500960-1 (public domain).
-/
module

public import Mathlib.Order.BooleanAlgebra.Basic

/-! # The five postulates and their interpretation before closure

The carrier is Sheffer's class of elements, not a priori the whole universe of possible
values of the operation. Outside values are recorded by `none`: equations are tested
only when all of their indicated combinations belong to the class.
-/

@[expose] public section

namespace Papers.sheffer_five_postulates

universe u
variable {α : Type u}

/-- A binary rule on the class, whose resulting value need not belong to the class. -/
abbrev Rule (α : Type u) := α → α → Option α

/-- Propagate membership through a binary expression. -/
def app (r : Rule α) (x y : Option α) : Option α :=
  x.bind fun a => y.bind (r a)

/-- The entire expression is defined on both sides before its equality is required. -/
def agree (x y : Option α) : Prop :=
  ∀ a b : α, x = some a → y = some b → a = b

@[simp] theorem agree_some (x y : α) : agree (some x) (some y) ↔ x = y := by
  simp [agree]

@[simp] theorem agree_none_left (x : Option α) : agree none x := by simp [agree]
@[simp] theorem agree_none_right (x : Option α) : agree x none := by simp [agree]

/-- A prime is the diagonal of the partial rule. -/
def primeOpt (r : Rule α) (x : Option α) : Option α := app r x x

/-- The original first postulate, rather than its optional one-element weakening. -/
def AtLeastTwo (α : Type u) : Prop := ∃ x y : α, x ≠ y

/-- Postulate 2. -/
def Closed (r : Rule α) : Prop := ∀ a b, ∃ c, r a b = some c

/-- Postulate 3, with its original qualification. -/
def P3 (r : Rule α) : Prop := ∀ a : α,
  agree (primeOpt r (primeOpt r (some a))) (some a)

/-- Postulate 4, with its original qualification. -/
def P4 (r : Rule α) : Prop := ∀ a b : α,
  agree (app r (some a) (app r (some b) (primeOpt r (some b)))) (primeOpt r (some a))

/-- Postulate 5, with its original qualification. -/
def P5 (r : Rule α) : Prop := ∀ a b c : α,
  agree (primeOpt r (app r (some a) (app r (some b) (some c))))
    (app r (app r (primeOpt r (some b)) (some a)) (app r (primeOpt r (some c)) (some a)))

/-- The five independent postulates as printed on p. 482. -/
def Five (r : Rule α) : Prop := AtLeastTwo α ∧ Closed r ∧ P3 r ∧ P4 r ∧ P5 r

/-- Embed a closed rule as one of the paper's possibly nonclosed rules. -/
def total (f : α → α → α) : Rule α := fun a b => some (f a b)

/-- When closure has been proved, this is the actual, not arbitrary, value. -/
noncomputable def recover {r : Rule α} (h : Closed r) (a b : α) : α := (h a b).choose

theorem total_recover {r : Rule α} (h : Closed r) : total (recover h) = r := by
  funext a b
  exact (h a b).choose_spec.symm

/-- Prime for a closed operation. -/
def prime (f : α → α → α) (a : α) := f a a

/-- The three equational postulates on a closed operation. -/
structure Equations (f : α → α → α) : Prop where
  involutive (a) : prime f (prime f a) = a
  neutral (a b) : f a (f b (prime f b)) = prime f a
  distribute (a b c) : prime f (f a (f b c)) = f (f (prime f b) a) (f (prime f c) a)

@[simp] theorem closed_total (f : α → α → α) : Closed (total f) := fun a b => ⟨f a b, rfl⟩

@[simp] theorem p3_total (f : α → α → α) : P3 (total f) ↔ ∀ a, prime f (prime f a) = a := by
  simp [P3, primeOpt, app, total, prime]

@[simp] theorem p4_total (f : α → α → α) :
    P4 (total f) ↔ ∀ a b, f a (f b (prime f b)) = prime f a := by
  simp [P4, primeOpt, app, total, prime]

@[simp] theorem p5_total (f : α → α → α) :
    P5 (total f) ↔ ∀ a b c,
      prime f (f a (f b c)) = f (f (prime f b) a) (f (prime f c) a) := by
  simp [P5, primeOpt, app, total, prime]

theorem five_total (f : α → α → α) : Five (total f) ↔ AtLeastTwo α ∧ Equations f := by
  simp only [Five, closed_total, true_and, p3_total, p4_total, p5_total]
  constructor
  · rintro ⟨hn,h₃,h₄,h₅⟩
    exact ⟨hn, ⟨h₃,h₄,h₅⟩⟩
  · rintro ⟨hn,h⟩
    exact ⟨hn,h.involutive,h.neutral,h.distribute⟩

/-- Closure is proved, not silently built into the signature of the five postulates. -/
theorem five_iff_closed_equations (r : Rule α) :
    Five r ↔ ∃ f : α → α → α, total f = r ∧ AtLeastTwo α ∧ Equations f := by
  constructor
  · intro h
    refine ⟨recover h.2.1, total_recover h.2.1, (five_total _).mp ?_⟩
    rwa [total_recover]
  · rintro ⟨f,rfl,hn,he⟩
    exact (five_total _).mpr ⟨hn,he⟩

end Papers.sheffer_five_postulates
