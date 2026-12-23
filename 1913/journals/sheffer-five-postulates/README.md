# A set of five independent postulates for Boolean algebras, with application to logical constants

This package formalizes Henry Maurice Sheffer's five-postulate system. The starting operation need not take values in the carrier: closure is one of the independent postulates, not a hypothesis built into the operation. After closure is proved, the stroke reconstructs a Boolean algebra on the **same** carrier. The two presentations agree on the nose. The final section translates propositional formulas and proves the two original formation rules equivalent to the single rejection rule.

## Source & Attribution

Henry Maurice Sheffer, *A set of five independent postulates for Boolean algebras, with application to logical constants*, **Transactions of the American Mathematical Society** 14, no. 4 (October 1913), 481–488. [Journal DOI](https://doi.org/10.1090/S0002-9947-1913-1500960-1) · [journal record and public-domain rights](https://www.jstor.org/stable/1988701). The proof follows the published version, not the December 1912 presentation. The original article is in the public domain. No manuscript, facsimile or third-party Lean source is included.

Lean adaptation by Yuanhongde Wang, with autonomous assistance from OpenAI GPT-6.2 Astra (Max), released under this package's Apache-2.0 license. A related, independently written [Equational Theories Project proof](https://github.com/teorth/equational_theories/pull/708) treats three equations of a **total** operation. Mathlib's `Archive/MinimalSheffer.lean` treats different, later single-axiom presentations. Neither supplies the five guarded postulates or the logical formation-rule theorem used here.

## Source-to-Lean map

All declarations are in `Papers.sheffer_five_postulates`. The `Papers` library builds all six modules.

| Original location | Formal statement |
| --- | --- |
| p. 481, introduction’s distinction between one algebra and a class | `noncategorical` supplies two finite full models with no bijection even between their carriers (2 vs 4). |
| p. 481, footnote on a rule on a class; p. 482, §1, 1–5; p. 483, 1′ | `Rule`, `app`, `agree`, `AtLeastTwo`, `Closed`, `P3`–`P5`, `Five`; `five_iff_closed_equations` proves that a total operation may be recovered **after** closure. `weak_iff_boolean_rejection` handles the nonempty variant 1′, including the singleton. |
| p. 483, consistency and independence of 1–5 | `consistency`, `singleton_interpretation`, `diagonal_interpretation` / `closure_countermodel_any_carrier`, `constant_interpretation`, `rational_interpretation`, `three_interpretation`. `five_logically_independent` states formally that no postulate follows from the other four; `signedMean_p4_at` also identifies precisely the inputs for which 4 holds on all rationals. |
| pp. 483–485, A, B and Ia–V | `Equations.symm`, `Equations.same_zero`, `Equations.presentation`, `Presentation.huntington`. The last two give both closure laws, identities, commutativities, distributivities and conditional complement law with the paper's explicit constructions. |
| p. 484, footnote, identities C–G | `Supplementary`, `supplementary_of_stroke`; F includes all six successive terms, with three cyclic choices for each of its two forms. |
| p. 486, equivalence to Huntington's ten postulates | `Huntington`, `Huntington.presentation`, `Presentation.booleanAlgebra`, `stroke_to_huntington`, `huntington_to_stroke`, `five_iff_boolean_rejection`, `stroke_recovered`. Both raw rules in Huntington's list are closed; associativity, absorption, an order, and uniqueness of the two units are **proved**, not part of the input. `nand_equations` gives the dual interpretation. |
| p. 487, §2 Theorem 1 | `usual_translation_correct` and `rejection_translation_correct` translate canonical Mathlib first-order algebraic terms for the two propositional signatures in both directions, for arbitrary atoms, valuations and Boolean algebras. |
| p. 488, §2 Theorem 2 and footnote | `formation_of_definitions`, `elementary_formation`, `dual_elementary_formation`. The elementary class is a free predicate; closure is the conclusion at issue. |

## Formalization Notes

- A partial result is the restriction of a one-valued rule to membership in the class: `some x` means it returned the member `x`, and `none` means that its value lay outside the class. `restrictRule_some_iff` and `closed_restrict_iff` prove the correspondence for an arbitrary ambient operation and subset. No equality of outside values is asserted. The guarded equations compare two results only if both and their indicated subterms are in the class.
- The independence model for 2 takes **any carrier with two distinct members**, maps every diagonal pair to that member and every unequal pair outside the class. This is why a total binary operation alone cannot be the starting primitive. The model for 4 is the signed arithmetic mean on the *full* rational field, not merely a bounded table.
- The reconstructed Boolean order is determined by the meet equation. Huntington V is only stated under existence and uniqueness of the two units, just as in the paper. Its use here is justified by a separate uniqueness proof. Nontriviality is kept explicit: the theorem does not silently discard 1 or change it to 1′.
- Sheffer uses **NOR** (neither–nor) for logical rejection; the modern alternate NAND convention follows by order duality. In footnote G, the printed right side places `a` immediately before `(b|c)` without a connective. We supply the omitted stroke; G states the identity for this reading, not an identity with an unspecified product.
- Theorem 2 compares formation rules for elementary propositions. It does **not** assert that the whole of *Principia Mathematica* is complete or supply a formalization of its deductive calculus. The arbitrary-predicate formulation keeps that distinction visible. The introduction's survey of predecessor systems and bibliography do not assert additional postulates of this system.

## Verification

Use the checked-in toolchain and dependency pins. From this package directory:

```sh
lake exe cache get
lake build --no-ansi -q
lake exe runLinter --no-build Papers.sheffer_five_postulates
lake exe module-system Papers.sheffer_five_postulates
lake exe axioms --root Papers
python3 .lake/packages/PaperLib/scripts/period_ci.py check-static --paper-dir .
```
