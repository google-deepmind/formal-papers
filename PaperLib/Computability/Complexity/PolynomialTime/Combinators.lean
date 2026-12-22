/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Pointwise Polynomial-Time Combinators for Unary Arithmetic and Boolean Lists

This module packages point-free and pointwise composition combinators for
`Computability.ComputableInPolyTime` over finite alphabets, covering unary natural-number arithmetic
(`+`, `-`, `*`, `/`, `<`, `≤`, `=`) and `List Bool` primitives (`getD`, `append`, `cons`,
`replicate`, and `drop`), together with the polynomial-time suffix-drop primitive
`PaperLib.Computability.computableInPolyTime_list_drop`. All results are proved unconditionally
under standard Lean axioms.

## Main results

- `PaperLib.Computability.computableInPolyTime_list_drop`: list suffix drop
  `(L, k) ↦ L.drop k` on `List Bool × ℕ` (with `k` in unary) is computable in polynomial time.
- `PaperLib.Computability.polyTime_add`, `PaperLib.Computability.polyTime_sub`,
  `PaperLib.Computability.polyTime_mul`, `PaperLib.Computability.polyTime_div`,
  `PaperLib.Computability.polyTime_lt`, `PaperLib.Computability.polyTime_le`,
  `PaperLib.Computability.polyTime_eq`: pointwise unary arithmetic and comparison combinators.
- `PaperLib.Computability.polyTime_list_getD`, `PaperLib.Computability.polyTime_list_append`,
  `PaperLib.Computability.polyTime_list_cons`, `PaperLib.Computability.polyTime_list_replicate`,
  `PaperLib.Computability.polyTime_list_drop`: pointwise `List Bool` combinators.

## References

- A. Cobham, *The intrinsic computational difficulty of functions*, Logic, Methodology and
  Philosophy of Science (Proc. 1964 Internat. Congr.), 1965, pp. 24–30.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, Chapters 1–2, DOI `10.1017/CBO9780511804090`, ISBN 978-0-521-42426-4.
- M. Sipser, *Introduction to the Theory of Computation*, 2nd ed., Thomson Course Technology,
  2006, Chapter 7, ISBN 978-0-619-21764-8.

## Tags

complexity theory, polynomial time, Turing machine, unary arithmetic, list combinators
-/

public section

open Computability

namespace PaperLib.Computability

/-! ### 1. Pointwise Unary Arithmetic and Comparison Combinators -/

/-- Pointwise unary addition `x ↦ f x + g x` preserves `ComputableInPolyTime`. -/
theorem polyTime_add {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

/-- Pointwise unary truncated subtraction `x ↦ f x - g x` preserves `ComputableInPolyTime`. -/
theorem polyTime_sub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

/-- Pointwise unary multiplication `x ↦ f x * g x` preserves `ComputableInPolyTime`. -/
theorem polyTime_mul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

/-- Pointwise unary integer division `x ↦ f x / g x` preserves `ComputableInPolyTime`. -/
theorem polyTime_div {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

/-- Pointwise unary strict inequality `x ↦ decide (f x < g x)` preserves
`ComputableInPolyTime`. -/
theorem polyTime_lt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

/-- Pointwise unary non-strict inequality `x ↦ decide (f x ≤ g x)` preserves
`ComputableInPolyTime`. -/
theorem polyTime_le {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

/-- Pointwise unary equality `x ↦ decide (f x = g x)` preserves `ComputableInPolyTime`. -/
theorem polyTime_eq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

/-! ### 2. Pointwise `List Bool` Combinators and Suffix Drop -/

/-- Pointwise indexed lookup `x ↦ (fL x).getD (fi x) false` preserves `ComputableInPolyTime`. -/
theorem polyTime_list_getD {α αΓ : Type} {ea : α → List αΓ} {fL : α → List Bool} {fi : α → ℕ}
    (hfL : ComputableInPolyTime ea (id : List Bool → List Bool) fL)
    (hfi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (fL x).getD (fi x) false) :=
  (hfL.prodMk hfi).comp computableInPolyTime_list_getD

/-- Pointwise list concatenation `x ↦ f x ++ g x` preserves `ComputableInPolyTime`. -/
theorem polyTime_list_append {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea (id : List Bool → List Bool) g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

/-- Pointwise list cons `x ↦ fb x :: fL x` preserves `ComputableInPolyTime`. -/
theorem polyTime_list_cons {α αΓ : Type} {ea : α → List αΓ} {fb : α → Bool} {fL : α → List Bool}
    (hfb : ComputableInPolyTime ea encodeBool fb)
    (hfL : ComputableInPolyTime ea (id : List Bool → List Bool) fL) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ fb x :: fL x) :=
  (hfb.prodMk hfL).comp computableInPolyTime_list_cons

/-- Pointwise list replication `x ↦ List.replicate (fn x) (fb x)` preserves
`ComputableInPolyTime`. -/
theorem polyTime_list_replicate {α αΓ : Type} {ea : α → List αΓ} {fn : α → ℕ} {fb : α → Bool}
    (hfn : ComputableInPolyTime ea unaryUnit fn)
    (hfb : ComputableInPolyTime ea encodeBool fb) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ List.replicate (fn x) (fb x)) :=
  (hfn.prodMk hfb).comp computableInPolyTime_list_replicate

private lemma slice_eq_drop (L : List Bool) (k : ℕ) :
    (List.range (L.length - k)).map (fun q ↦ L.getD (k + q) false) = L.drop k := by
  refine List.ext_getElem (by simp) fun q hq1 hq2 ↦ ?_
  simp only [List.length_map, List.length_range] at hq1
  have hkq : k + q < L.length := by omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkq, List.getElem_drop]

/-- List suffix drop `(L, k) ↦ L.drop k` on `List Bool × ℕ` (with `k` in unary) is computable in
polynomial time. -/
theorem computableInPolyTime_list_drop :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ p.1.drop p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  have hL : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.fst :=
    computableInPolyTime_fst (id : List Bool → List Bool) unaryUnit
  have hk : ComputableInPolyTime enc unaryUnit Prod.snd :=
    computableInPolyTime_snd (id : List Bool → List Bool) unaryUnit
  have hlen : ComputableInPolyTime enc unaryUnit (fun p : List Bool × ℕ ↦ p.1.length - p.2) :=
    polyTime_sub (hL.comp (computableInPolyTime_length (id : List Bool → List Bool))) hk
  have hbit : ComputableInPolyTime (encodeProdList enc unaryUnit) encodeBool
      (fun q : (List Bool × ℕ) × ℕ ↦ q.1.1.getD (q.1.2 + q.2) false) :=
    polyTime_list_getD ((computableInPolyTime_fst enc unaryUnit).comp hL)
      (polyTime_add ((computableInPolyTime_fst enc unaryUnit).comp hk)
        (computableInPolyTime_snd enc unaryUnit))
  exact (hlen.build_bool_list hbit).of_eq fun p ↦ slice_eq_drop p.1 p.2

/-- Pointwise list suffix drop `x ↦ (fL x).drop (fk x)` preserves `ComputableInPolyTime`. -/
theorem polyTime_list_drop {α αΓ : Type} {ea : α → List αΓ} {fL : α → List Bool} {fk : α → ℕ}
    (hfL : ComputableInPolyTime ea (id : List Bool → List Bool) fL)
    (hfk : ComputableInPolyTime ea unaryUnit fk) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ (fL x).drop (fk x)) :=
  (hfL.prodMk hfk).comp computableInPolyTime_list_drop

end PaperLib.Computability
