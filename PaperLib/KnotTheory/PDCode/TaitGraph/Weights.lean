/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.PDCode.TaitGraph.Checkerboard
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Crossing Weights, Consolidated Edge Weights, and Weighted Adjacency Matrices

This module defines the crossing-weight variables (`KnotTheory.cwrW`, `KnotTheory.cwrR`), the
squaring endomorphism (`KnotTheory.cwrSqSubst`) on $\mathbb{Z}[w, r]$, the crossing and
consolidated Tait-graph edge weights (`KnotTheory.TaitGraph.Oriented.crossingWeight`,
`KnotTheory.TaitGraph.Oriented.blackEdgeWeight`, `KnotTheory.TaitGraph.Oriented.whiteEdgeWeight`),
and the weighted adjacency matrices (`KnotTheory.TaitGraph.Oriented.blackWeightedAdjMatrix`,
`KnotTheory.TaitGraph.Oriented.whiteWeightedAdjMatrix`) for alternating oriented planar diagram
codes (`TauCeti.OrientedPDCode`), together with monic evaluation at $(1, 1)$, squaring formulas,
and symmetry transport under `mirror`, `reverse`, `relabel`, and `rotateCrossing`, proved under
standard Lean axioms.

## Main declarations

* `KnotTheory.cwrW`, `KnotTheory.cwrR`, `KnotTheory.cwrSqSubst`.
* `KnotTheory.TaitGraph.Oriented.crossingWeight`,
  `KnotTheory.TaitGraph.Oriented.eval_one_crossingWeight`,
  `KnotTheory.TaitGraph.Oriented.cwrSqSubst_crossingWeight`.
* `KnotTheory.TaitGraph.Oriented.blackEdgeWeight`, `KnotTheory.TaitGraph.Oriented.whiteEdgeWeight`,
  `KnotTheory.TaitGraph.Oriented.eval_one_blackEdgeWeight`,
  `KnotTheory.TaitGraph.Oriented.eval_one_whiteEdgeWeight`,
  `KnotTheory.TaitGraph.Oriented.cwrSqSubst_blackEdgeWeight`,
  `KnotTheory.TaitGraph.Oriented.cwrSqSubst_whiteEdgeWeight`.
* `KnotTheory.TaitGraph.Oriented.blackWeightedAdjMatrix`,
  `KnotTheory.TaitGraph.Oriented.whiteWeightedAdjMatrix`.
* `KnotTheory.TaitGraph.Oriented.mirrorBlackTaitGraphIso`,
  `KnotTheory.TaitGraph.Oriented.mirrorWhiteTaitGraphIso`,
  `KnotTheory.TaitGraph.Oriented.reverseBlackTaitGraphIso`,
  `KnotTheory.TaitGraph.Oriented.reverseWhiteTaitGraphIso`,
  `KnotTheory.TaitGraph.Oriented.relabelBlackTaitGraphIso`,
  `KnotTheory.TaitGraph.Oriented.relabelWhiteTaitGraphIso`,
  `KnotTheory.TaitGraph.Oriented.rotateCrossingBlackTaitGraphIso`,
  `KnotTheory.TaitGraph.Oriented.rotateCrossingWhiteTaitGraphIso`.

## References

* Michal Jablonowski, *Squarefree Matrix Formulas for the CWR Invariant of Alternating Knots and
  Links*, arXiv:2608.06372 (2026) (source licensed under CC BY 4.0).
-/

public section

open TauCeti

namespace KnotTheory

/-- The positive-crossing weight variable $w$ in $\mathbb{Z}[w, r]$. -/
noncomputable def cwrW : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0

/-- The negative-crossing weight variable $r$ in $\mathbb{Z}[w, r]$. -/
noncomputable def cwrR : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1

/-- Definitional unfolding of `KnotTheory.cwrW`. -/
theorem cwrW_def : cwrW = MvPolynomial.X 0 := by rfl

/-- Definitional unfolding of `KnotTheory.cwrR`. -/
theorem cwrR_def : cwrR = MvPolynomial.X 1 := by rfl

/-- The squaring substitution $(w, r) \mapsto (w^2, r^2)$ on $\mathbb{Z}[w, r]$. -/
noncomputable def cwrSqSubst : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.aeval fun i : Fin 2 ↦ (MvPolynomial.X i : MvPolynomial (Fin 2) ℤ) ^ 2

/-- Definitional unfolding of `KnotTheory.cwrSqSubst`. -/
theorem cwrSqSubst_def :
    cwrSqSubst =
      MvPolynomial.aeval fun i : Fin 2 ↦ (MvPolynomial.X i : MvPolynomial (Fin 2) ℤ) ^ 2 := by
  rfl

@[simp]
theorem cwrSqSubst_X (i : Fin 2) :
    cwrSqSubst (MvPolynomial.X i) = (MvPolynomial.X i : MvPolynomial (Fin 2) ℤ) ^ 2 := by
  rw [cwrSqSubst_def, MvPolynomial.aeval_X]

@[simp]
theorem cwrSqSubst_cwrW : cwrSqSubst cwrW = cwrW ^ 2 := by
  rw [cwrW_def, cwrSqSubst_X]

@[simp]
theorem cwrSqSubst_cwrR : cwrSqSubst cwrR = cwrR ^ 2 := by
  rw [cwrR_def, cwrSqSubst_X]

/-- `KnotTheory.cwrSqSubst` commutes with swapping the two polynomial variables. -/
theorem cwrSqSubst_rename_swap (p : MvPolynomial (Fin 2) ℤ) :
    cwrSqSubst (MvPolynomial.rename (Equiv.swap 0 1) p) =
      MvPolynomial.rename (Equiv.swap 0 1) (cwrSqSubst p) := by
  have h1 : (cwrSqSubst.comp (MvPolynomial.rename (Equiv.swap 0 1))) p =
      ((MvPolynomial.rename (Equiv.swap 0 1)).comp cwrSqSubst) p := by
    congr 1
    apply MvPolynomial.algHom_ext
    intro i
    simp [cwrSqSubst_def, MvPolynomial.rename_X]
  exact h1

end KnotTheory

namespace KnotTheory.TaitGraph.Oriented

open TauCeti.OrientedPDCode

private lemma sym2_isDiag_map_iff {α β : Type*} (e : α ≃ β) (x : Sym2 α) :
    (Sym2.map e x).IsDiag ↔ x.IsDiag := by
  induction x using Sym2.ind with | _ a b => simp [e.injective.eq_iff]

private lemma prod_filter_congr_equiv {V₁ V₂ : Type*} (e : V₁ ≃ V₂) {n m : ℕ}
    (cross : Fin n ≃ Fin m) (f₁ : Fin n → Sym2 V₁) (f₂ : Fin m → Sym2 V₂)
    (hf : ∀ i, Sym2.map e (f₁ i) = f₂ (cross i))
    {R : Type*} [CommMonoid R] (w₁ : Fin n → R) (w₂ : Fin m → R) (hw : ∀ i, w₁ i = w₂ (cross i))
    (ed : Sym2 V₁) :
    (by
      classical
      exact ∏ j ∈ Finset.univ.filter (fun j ↦ f₂ j = Sym2.map e ed), w₂ j) =
      (by
        classical
        exact ∏ i ∈ Finset.univ.filter (fun i ↦ f₁ i = ed), w₁ i) := by
  classical
  refine Finset.prod_bij (fun j _ ↦ cross.symm j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    apply Sym2.map.injective e.injective
    rw [hf, Equiv.apply_symm_apply, hj]
  · intro _ _ _ _ h
    exact cross.symm.injective h
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨cross i, ?_, cross.symm_apply_apply i⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hf, hi]
  · intro j _
    rw [hw (cross.symm j), Equiv.apply_symm_apply]

private lemma blackEdgeWeight_cast {n : ℕ} {D₁ D₂ : PDCode n} (h : D₁ = D₂)
    (hAlt₁ : D₁.IsAlternating) (hAlt₂ : D₂.IsAlternating)
    (w₁ w₂ : Fin n → MvPolynomial (Fin 2) ℤ) (hw : w₁ = w₂) (e : Sym2 (BlackFace D₁ hAlt₁)) :
    (if (Sym2.map (blackFaceCast h hAlt₁ hAlt₂) e).IsDiag then 0
     else ∏ i ∈ Finset.univ.filter
        (fun i ↦ blackCrossingFaces D₂ hAlt₂ i = Sym2.map (blackFaceCast h hAlt₁ hAlt₂) e),
        w₂ i) =
      if e.IsDiag then 0
      else ∏ i ∈ Finset.univ.filter (fun i ↦ blackCrossingFaces D₁ hAlt₁ i = e), w₁ i := by
  cases h; subst hw
  simp

private lemma whiteEdgeWeight_cast {n : ℕ} {D₁ D₂ : PDCode n} (h : D₁ = D₂)
    (hAlt₁ : D₁.IsAlternating) (hAlt₂ : D₂.IsAlternating)
    (w₁ w₂ : Fin n → MvPolynomial (Fin 2) ℤ) (hw : w₁ = w₂) (e : Sym2 (WhiteFace D₁ hAlt₁)) :
    (if (Sym2.map (whiteFaceCast h hAlt₁ hAlt₂) e).IsDiag then 0
     else ∏ i ∈ Finset.univ.filter
        (fun i ↦ whiteCrossingFaces D₂ hAlt₂ i = Sym2.map (whiteFaceCast h hAlt₁ hAlt₂) e),
        w₂ i) =
      if e.IsDiag then 0
      else ∏ i ∈ Finset.univ.filter (fun i ↦ whiteCrossingFaces D₁ hAlt₁ i = e), w₁ i := by
  cases h; subst hw
  simp

private lemma edgeWeight_transport_of_equiv {V₁ V₂ : Type*} {n m : ℕ}
    (eV : V₁ ≃ V₂) (cross : Fin n ≃ Fin m) (f₁ : Fin n → Sym2 V₁) (f₂ : Fin m → Sym2 V₂)
    (hf : ∀ i, Sym2.map eV (f₁ i) = f₂ (cross i))
    (w₁ : Fin n → MvPolynomial (Fin 2) ℤ) (w₂ : Fin m → MvPolynomial (Fin 2) ℤ)
    (hw : ∀ i, w₁ i = w₂ (cross i)) (e : Sym2 V₁) :
    (by
      classical
      exact if (Sym2.map eV e).IsDiag then (0 : MvPolynomial (Fin 2) ℤ)
        else ∏ j ∈ Finset.univ.filter (fun j ↦ f₂ j = Sym2.map eV e), w₂ j) =
      (by
        classical
        exact if e.IsDiag then 0 else ∏ i ∈ Finset.univ.filter (fun i ↦ f₁ i = e), w₁ i) := by
  classical
  by_cases hd : e.IsDiag
  · have hd' : (Sym2.map eV e).IsDiag := (sym2_isDiag_map_iff eV e).mpr hd
    simp [hd, hd']
  · have hd' : ¬ (Sym2.map eV e).IsDiag := by rwa [sym2_isDiag_map_iff]
    simp only [hd, hd', ↓reduceIte]
    exact prod_filter_congr_equiv eV cross f₁ f₂ hf w₁ w₂ hw e

section WeightsAndMatrices

variable {n m : ℕ}

/-- The crossing weight $\mathrm{wg}(i) \in \mathbb{Z}[w, r]$: `cwrW` if `D.crossingSign i = 1` and
`cwrR` otherwise. -/
noncomputable def crossingWeight (D : OrientedPDCode n) (i : Fin n) : MvPolynomial (Fin 2) ℤ :=
  if D.crossingSign i = 1 then cwrW else cwrR

/-- Definitional unfolding of `KnotTheory.TaitGraph.Oriented.crossingWeight`. -/
theorem crossingWeight_def (D : OrientedPDCode n) (i : Fin n) :
    crossingWeight D i = if D.crossingSign i = 1 then cwrW else cwrR := by rfl

/-- Every crossing weight is nonzero in $\mathbb{Z}[w, r]$. -/
theorem crossingWeight_ne_zero (D : OrientedPDCode n) (i : Fin n) : crossingWeight D i ≠ 0 := by
  rw [crossingWeight_def]
  split_ifs
  · rw [cwrW_def]; exact MvPolynomial.X_ne_zero 0
  · rw [cwrR_def]; exact MvPolynomial.X_ne_zero 1

/-- Evaluating any crossing weight at $(w, r) = (1, 1)$ yields `1`. -/
@[simp]
theorem eval_one_crossingWeight (D : OrientedPDCode n) (i : Fin n) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (crossingWeight D i) = 1 := by
  rw [crossingWeight_def]
  split_ifs <;> simp [cwrW_def, cwrR_def]

/-- Applying `KnotTheory.cwrSqSubst` squares any crossing weight. -/
@[simp]
theorem cwrSqSubst_crossingWeight (D : OrientedPDCode n) (i : Fin n) :
    cwrSqSubst (crossingWeight D i) = crossingWeight D i ^ 2 := by
  rw [crossingWeight_def]
  split_ifs <;> simp

@[simp]
theorem crossingWeight_mirror (D : OrientedPDCode n) (i : Fin n) :
    crossingWeight D.mirror i = MvPolynomial.rename (Equiv.swap 0 1) (crossingWeight D i) := by
  rw [crossingWeight_def, crossingWeight_def, crossingSign_mirror]
  rcases D.crossingSign_eq_one_or_neg_one i with h | h <;>
    simp [h, cwrW_def, cwrR_def, MvPolynomial.rename_X]

@[simp]
theorem crossingWeight_reverse (D : OrientedPDCode n) (i : Fin n) :
    crossingWeight D.reverse i = crossingWeight D i := by simp [crossingWeight_def]

@[simp]
theorem crossingWeight_relabel (D : OrientedPDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) (i : Fin m) :
    crossingWeight (D.relabel half cross) i = crossingWeight D (cross.symm i) := by
  simp [crossingWeight_def]

@[simp]
theorem crossingWeight_rotateCrossing (D : OrientedPDCode n) (j i : Fin n) :
    crossingWeight (D.rotateCrossing j) i = crossingWeight D i := by simp [crossingWeight_def]

/-- Consolidated edge weight in $G_B^*(D)$: product of `crossingWeight D i` over crossings `i`
with `blackCrossingFaces = e`, or `0` if `e.IsDiag`. -/
noncomputable def blackEdgeWeight (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (e : Sym2 (BlackFace D.toPDCode hAlt)) : MvPolynomial (Fin 2) ℤ :=
  if e.IsDiag then 0
  else ∏ i ∈ Finset.univ.filter (fun i ↦ blackCrossingFaces D.toPDCode hAlt i = e),
    crossingWeight D i

/-- Definitional unfolding of `KnotTheory.TaitGraph.Oriented.blackEdgeWeight`. -/
theorem blackEdgeWeight_def (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (e : Sym2 (BlackFace D.toPDCode hAlt)) :
    blackEdgeWeight D hAlt e =
      if e.IsDiag then 0
      else ∏ i ∈ Finset.univ.filter (fun i ↦ blackCrossingFaces D.toPDCode hAlt i = e),
        crossingWeight D i := by rfl

/-- Consolidated edge weight in $G_W^*(D)$: product of `crossingWeight D i` over crossings `i`
with `whiteCrossingFaces = e`, or `0` if `e.IsDiag`. -/
noncomputable def whiteEdgeWeight (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (e : Sym2 (WhiteFace D.toPDCode hAlt)) : MvPolynomial (Fin 2) ℤ :=
  if e.IsDiag then 0
  else ∏ i ∈ Finset.univ.filter (fun i ↦ whiteCrossingFaces D.toPDCode hAlt i = e),
    crossingWeight D i

/-- Definitional unfolding of `KnotTheory.TaitGraph.Oriented.whiteEdgeWeight`. -/
theorem whiteEdgeWeight_def (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (e : Sym2 (WhiteFace D.toPDCode hAlt)) :
    whiteEdgeWeight D hAlt e =
      if e.IsDiag then 0
      else ∏ i ∈ Finset.univ.filter (fun i ↦ whiteCrossingFaces D.toPDCode hAlt i = e),
        crossingWeight D i := by rfl

/-- Non-diagonal consolidated black edge weights are nonzero. -/
theorem blackEdgeWeight_ne_zero_of_not_isDiag (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) {e : Sym2 (BlackFace D.toPDCode hAlt)}
    (hne : ¬ e.IsDiag) : blackEdgeWeight D hAlt e ≠ 0 := by
  rw [blackEdgeWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne, Finset.prod_ne_zero_iff]
  exact fun i _ ↦ crossingWeight_ne_zero D i

/-- Non-diagonal consolidated white edge weights are nonzero. -/
theorem whiteEdgeWeight_ne_zero_of_not_isDiag (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) {e : Sym2 (WhiteFace D.toPDCode hAlt)}
    (hne : ¬ e.IsDiag) : whiteEdgeWeight D hAlt e ≠ 0 := by
  rw [whiteEdgeWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne, Finset.prod_ne_zero_iff]
  exact fun i _ ↦ crossingWeight_ne_zero D i

/-- Every non-diagonal consolidated black edge weight is a monic monomial evaluating to `1` at
$(w, r) = (1, 1)$. -/
theorem eval_one_blackEdgeWeight (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    {e : Sym2 (BlackFace D.toPDCode hAlt)} (hne : ¬ e.IsDiag) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (blackEdgeWeight D hAlt e) = 1 := by
  rw [blackEdgeWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne, map_prod]
  exact Finset.prod_eq_one fun i _ ↦ eval_one_crossingWeight D i

/-- Every non-diagonal consolidated white edge weight is a monic monomial evaluating to `1` at
$(w, r) = (1, 1)$. -/
theorem eval_one_whiteEdgeWeight (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    {e : Sym2 (WhiteFace D.toPDCode hAlt)} (hne : ¬ e.IsDiag) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (whiteEdgeWeight D hAlt e) = 1 := by
  rw [whiteEdgeWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne, map_prod]
  exact Finset.prod_eq_one fun i _ ↦ eval_one_crossingWeight D i

/-- Applying `KnotTheory.cwrSqSubst` squares any consolidated black edge weight. -/
@[simp]
theorem cwrSqSubst_blackEdgeWeight (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (e : Sym2 (BlackFace D.toPDCode hAlt)) :
    cwrSqSubst (blackEdgeWeight D hAlt e) = blackEdgeWeight D hAlt e ^ 2 := by
  rw [blackEdgeWeight_def]
  split_ifs
  · simp
  · rw [map_prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ ↦ cwrSqSubst_crossingWeight D i

/-- Applying `KnotTheory.cwrSqSubst` squares any consolidated white edge weight. -/
@[simp]
theorem cwrSqSubst_whiteEdgeWeight (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (e : Sym2 (WhiteFace D.toPDCode hAlt)) :
    cwrSqSubst (whiteEdgeWeight D hAlt e) = whiteEdgeWeight D hAlt e ^ 2 := by
  rw [whiteEdgeWeight_def]
  split_ifs
  · simp
  · rw [map_prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ ↦ cwrSqSubst_crossingWeight D i

/-- Transport `BlackFace D.toPDCode hAlt ≃ WhiteFace D.mirror.toPDCode _`. -/
noncomputable def mirrorBlackToWhiteEquiv (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    BlackFace D.toPDCode hAlt ≃
      WhiteFace D.mirror.toPDCode
        (by rw [D.mirror_toPDCode, PDCode.isAlternating_mirror_iff]; exact hAlt) :=
  (TaitGraph.mirrorBlackToWhiteEquiv D.toPDCode hAlt).trans
    (whiteFaceCast D.mirror_toPDCode.symm _ _)

/-- Transport `WhiteFace D.toPDCode hAlt ≃ BlackFace D.mirror.toPDCode _`. -/
noncomputable def mirrorWhiteToBlackEquiv (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    WhiteFace D.toPDCode hAlt ≃
      BlackFace D.mirror.toPDCode
        (by rw [D.mirror_toPDCode, PDCode.isAlternating_mirror_iff]; exact hAlt) :=
  (TaitGraph.mirrorWhiteToBlackEquiv D.toPDCode hAlt).trans
    (blackFaceCast D.mirror_toPDCode.symm _ _)

/-- Transport `BlackFace D.toPDCode hAlt ≃ BlackFace D.reverse.toPDCode _`. -/
def reverseBlackFaceEquiv (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    BlackFace D.toPDCode hAlt ≃
      BlackFace D.reverse.toPDCode (by rw [D.reverse_toPDCode]; exact hAlt) :=
  blackFaceCast D.reverse_toPDCode.symm _ _

/-- Transport `WhiteFace D.toPDCode hAlt ≃ WhiteFace D.reverse.toPDCode _`. -/
def reverseWhiteFaceEquiv (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    WhiteFace D.toPDCode hAlt ≃
      WhiteFace D.reverse.toPDCode (by rw [D.reverse_toPDCode]; exact hAlt) :=
  whiteFaceCast D.reverse_toPDCode.symm _ _

/-- Transport `BlackFace D.toPDCode hAlt ≃ BlackFace (D.relabel half cross).toPDCode _`. -/
noncomputable def relabelBlackFaceEquiv (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    BlackFace D.toPDCode hAlt ≃
      BlackFace (D.relabel half cross).toPDCode
        (by rw [D.relabel_toPDCode, PDCode.isAlternating_relabel_iff]; exact hAlt) :=
  (TaitGraph.relabelBlackFaceEquiv D.toPDCode hAlt half cross).trans
    (blackFaceCast (D.relabel_toPDCode half cross).symm _ _)

/-- Transport `WhiteFace D.toPDCode hAlt ≃ WhiteFace (D.relabel half cross).toPDCode _`. -/
noncomputable def relabelWhiteFaceEquiv (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    WhiteFace D.toPDCode hAlt ≃
      WhiteFace (D.relabel half cross).toPDCode
        (by rw [D.relabel_toPDCode, PDCode.isAlternating_relabel_iff]; exact hAlt) :=
  (TaitGraph.relabelWhiteFaceEquiv D.toPDCode hAlt half cross).trans
    (whiteFaceCast (D.relabel_toPDCode half cross).symm _ _)

/-- Transport `BlackFace D.toPDCode hAlt ≃ BlackFace (D.rotateCrossing j).toPDCode _`. -/
noncomputable def rotateCrossingBlackFaceEquiv (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) (j : Fin n) :
    BlackFace D.toPDCode hAlt ≃
      BlackFace (D.rotateCrossing j).toPDCode
        (by rw [D.toPDCode_rotateCrossing, PDCode.isAlternating_rotateCrossing_iff]; exact hAlt) :=
  (TaitGraph.rotateCrossingBlackFaceEquiv D.toPDCode hAlt j).trans
    (blackFaceCast (D.toPDCode_rotateCrossing j).symm _ _)

/-- Transport `WhiteFace D.toPDCode hAlt ≃ WhiteFace (D.rotateCrossing j).toPDCode _`. -/
noncomputable def rotateCrossingWhiteFaceEquiv (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) (j : Fin n) :
    WhiteFace D.toPDCode hAlt ≃
      WhiteFace (D.rotateCrossing j).toPDCode
        (by rw [D.toPDCode_rotateCrossing, PDCode.isAlternating_rotateCrossing_iff]; exact hAlt) :=
  (TaitGraph.rotateCrossingWhiteFaceEquiv D.toPDCode hAlt j).trans
    (whiteFaceCast (D.toPDCode_rotateCrossing j).symm _ _)

@[simp]
theorem mirror_whiteEdgeWeight_map (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (e : Sym2 (BlackFace D.toPDCode hAlt)) :
    whiteEdgeWeight D.mirror
        (by rw [D.mirror_toPDCode, PDCode.isAlternating_mirror_iff]; exact hAlt)
        (Sym2.map (mirrorBlackToWhiteEquiv D hAlt) e) =
      MvPolynomial.rename (Equiv.swap 0 1) (blackEdgeWeight D hAlt e) := by
  have hcast :
      whiteEdgeWeight D.mirror
          (by rw [D.mirror_toPDCode, PDCode.isAlternating_mirror_iff]; exact hAlt)
          (Sym2.map (mirrorBlackToWhiteEquiv D hAlt) e) =
        if (Sym2.map (TaitGraph.mirrorBlackToWhiteEquiv D.toPDCode hAlt) e).IsDiag then 0
        else ∏ i ∈ Finset.univ.filter (fun i ↦ whiteCrossingFaces D.toPDCode.mirror
            ((PDCode.isAlternating_mirror_iff D.toPDCode).mpr hAlt) i =
            Sym2.map (TaitGraph.mirrorBlackToWhiteEquiv D.toPDCode hAlt) e),
          crossingWeight D.mirror i := by
    rw [whiteEdgeWeight_def, mirrorBlackToWhiteEquiv, Equiv.coe_trans, ← Sym2.map_map]
    exact whiteEdgeWeight_cast D.mirror_toPDCode.symm _ _ _ _ rfl _
  rw [hcast, blackEdgeWeight_def]
  by_cases hd : e.IsDiag
  · have hd' : (Sym2.map (TaitGraph.mirrorBlackToWhiteEquiv D.toPDCode hAlt) e).IsDiag :=
      (sym2_isDiag_map_iff _ e).mpr hd
    simp [hd, hd']
  · have hd' : ¬ (Sym2.map (TaitGraph.mirrorBlackToWhiteEquiv D.toPDCode hAlt) e).IsDiag := by
      rwa [sym2_isDiag_map_iff]
    simp only [hd, hd', ↓reduceIte, map_prod]
    convert prod_filter_congr_equiv (TaitGraph.mirrorBlackToWhiteEquiv D.toPDCode hAlt)
      (Equiv.refl _) (blackCrossingFaces D.toPDCode hAlt)
      (whiteCrossingFaces D.toPDCode.mirror _)
      (mirrorBlackToWhiteEquiv_blackCrossingFaces D.toPDCode hAlt)
      (fun i ↦ MvPolynomial.rename (Equiv.swap 0 1) (crossingWeight D i))
      (fun j ↦ crossingWeight D.mirror j) (fun i ↦ (crossingWeight_mirror D i).symm) e

@[simp]
theorem mirror_blackEdgeWeight_map (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (e : Sym2 (WhiteFace D.toPDCode hAlt)) :
    blackEdgeWeight D.mirror
        (by rw [D.mirror_toPDCode, PDCode.isAlternating_mirror_iff]; exact hAlt)
        (Sym2.map (mirrorWhiteToBlackEquiv D hAlt) e) =
      MvPolynomial.rename (Equiv.swap 0 1) (whiteEdgeWeight D hAlt e) := by
  have hcast :
      blackEdgeWeight D.mirror
          (by rw [D.mirror_toPDCode, PDCode.isAlternating_mirror_iff]; exact hAlt)
          (Sym2.map (mirrorWhiteToBlackEquiv D hAlt) e) =
        if (Sym2.map (TaitGraph.mirrorWhiteToBlackEquiv D.toPDCode hAlt) e).IsDiag then 0
        else ∏ i ∈ Finset.univ.filter (fun i ↦ blackCrossingFaces D.toPDCode.mirror
            ((PDCode.isAlternating_mirror_iff D.toPDCode).mpr hAlt) i =
            Sym2.map (TaitGraph.mirrorWhiteToBlackEquiv D.toPDCode hAlt) e),
          crossingWeight D.mirror i := by
    rw [blackEdgeWeight_def, mirrorWhiteToBlackEquiv, Equiv.coe_trans, ← Sym2.map_map]
    exact blackEdgeWeight_cast D.mirror_toPDCode.symm _ _ _ _ rfl _
  rw [hcast, whiteEdgeWeight_def]
  by_cases hd : e.IsDiag
  · have hd' : (Sym2.map (TaitGraph.mirrorWhiteToBlackEquiv D.toPDCode hAlt) e).IsDiag :=
      (sym2_isDiag_map_iff _ e).mpr hd
    simp [hd, hd']
  · have hd' : ¬ (Sym2.map (TaitGraph.mirrorWhiteToBlackEquiv D.toPDCode hAlt) e).IsDiag := by
      rwa [sym2_isDiag_map_iff]
    simp only [hd, hd', ↓reduceIte, map_prod]
    convert prod_filter_congr_equiv (TaitGraph.mirrorWhiteToBlackEquiv D.toPDCode hAlt)
      (Equiv.refl _) (whiteCrossingFaces D.toPDCode hAlt)
      (blackCrossingFaces D.toPDCode.mirror _)
      (mirrorWhiteToBlackEquiv_whiteCrossingFaces D.toPDCode hAlt)
      (fun i ↦ MvPolynomial.rename (Equiv.swap 0 1) (crossingWeight D i))
      (fun j ↦ crossingWeight D.mirror j) (fun i ↦ (crossingWeight_mirror D i).symm) e

@[simp]
theorem reverse_blackEdgeWeight_map (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (e : Sym2 (BlackFace D.toPDCode hAlt)) :
    blackEdgeWeight D.reverse (by rw [D.reverse_toPDCode]; exact hAlt)
        (Sym2.map (reverseBlackFaceEquiv D hAlt) e) =
      blackEdgeWeight D hAlt e := by
  rw [blackEdgeWeight_def, blackEdgeWeight_def, reverseBlackFaceEquiv]
  exact blackEdgeWeight_cast D.reverse_toPDCode.symm _ _ _ _
    (funext (crossingWeight_reverse D)).symm e

@[simp]
theorem reverse_whiteEdgeWeight_map (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (e : Sym2 (WhiteFace D.toPDCode hAlt)) :
    whiteEdgeWeight D.reverse (by rw [D.reverse_toPDCode]; exact hAlt)
        (Sym2.map (reverseWhiteFaceEquiv D hAlt) e) =
      whiteEdgeWeight D hAlt e := by
  rw [whiteEdgeWeight_def, whiteEdgeWeight_def, reverseWhiteFaceEquiv]
  exact whiteEdgeWeight_cast D.reverse_toPDCode.symm _ _ _ _
    (funext (crossingWeight_reverse D)).symm e

@[simp]
theorem relabel_blackEdgeWeight_map (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m)
    (e : Sym2 (BlackFace D.toPDCode hAlt)) :
    blackEdgeWeight (D.relabel half cross)
        (by rw [D.relabel_toPDCode, PDCode.isAlternating_relabel_iff]; exact hAlt)
        (Sym2.map (relabelBlackFaceEquiv D hAlt half cross) e) =
      blackEdgeWeight D hAlt e := by
  have hcast :
      blackEdgeWeight (D.relabel half cross)
          (by rw [D.relabel_toPDCode, PDCode.isAlternating_relabel_iff]; exact hAlt)
          (Sym2.map (relabelBlackFaceEquiv D hAlt half cross) e) =
        if (Sym2.map (TaitGraph.relabelBlackFaceEquiv D.toPDCode hAlt half cross) e).IsDiag then 0
        else ∏ i ∈ Finset.univ.filter
            (fun i ↦ blackCrossingFaces (D.toPDCode.relabel half cross)
              ((PDCode.isAlternating_relabel_iff D.toPDCode half cross).mpr hAlt) i =
              Sym2.map (TaitGraph.relabelBlackFaceEquiv D.toPDCode hAlt half cross) e),
          crossingWeight (D.relabel half cross) i := by
    rw [blackEdgeWeight_def, relabelBlackFaceEquiv, Equiv.coe_trans, ← Sym2.map_map]
    exact blackEdgeWeight_cast (D.relabel_toPDCode half cross).symm _ _ _ _ rfl _
  rw [hcast, blackEdgeWeight_def]
  convert edgeWeight_transport_of_equiv
    (TaitGraph.relabelBlackFaceEquiv D.toPDCode hAlt half cross) cross
    (blackCrossingFaces D.toPDCode hAlt) (blackCrossingFaces (D.toPDCode.relabel half cross) _)
    (relabelBlackFaceEquiv_blackCrossingFaces D.toPDCode hAlt half cross)
    (crossingWeight D) (crossingWeight (D.relabel half cross)) (fun i ↦ by simp) e

@[simp]
theorem relabel_whiteEdgeWeight_map (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m)
    (e : Sym2 (WhiteFace D.toPDCode hAlt)) :
    whiteEdgeWeight (D.relabel half cross)
        (by rw [D.relabel_toPDCode, PDCode.isAlternating_relabel_iff]; exact hAlt)
        (Sym2.map (relabelWhiteFaceEquiv D hAlt half cross) e) =
      whiteEdgeWeight D hAlt e := by
  have hcast :
      whiteEdgeWeight (D.relabel half cross)
          (by rw [D.relabel_toPDCode, PDCode.isAlternating_relabel_iff]; exact hAlt)
          (Sym2.map (relabelWhiteFaceEquiv D hAlt half cross) e) =
        if (Sym2.map (TaitGraph.relabelWhiteFaceEquiv D.toPDCode hAlt half cross) e).IsDiag then 0
        else ∏ i ∈ Finset.univ.filter
            (fun i ↦ whiteCrossingFaces (D.toPDCode.relabel half cross)
              ((PDCode.isAlternating_relabel_iff D.toPDCode half cross).mpr hAlt) i =
              Sym2.map (TaitGraph.relabelWhiteFaceEquiv D.toPDCode hAlt half cross) e),
          crossingWeight (D.relabel half cross) i := by
    rw [whiteEdgeWeight_def, relabelWhiteFaceEquiv, Equiv.coe_trans, ← Sym2.map_map]
    exact whiteEdgeWeight_cast (D.relabel_toPDCode half cross).symm _ _ _ _ rfl _
  rw [hcast, whiteEdgeWeight_def]
  convert edgeWeight_transport_of_equiv
    (TaitGraph.relabelWhiteFaceEquiv D.toPDCode hAlt half cross) cross
    (whiteCrossingFaces D.toPDCode hAlt) (whiteCrossingFaces (D.toPDCode.relabel half cross) _)
    (relabelWhiteFaceEquiv_whiteCrossingFaces D.toPDCode hAlt half cross)
    (crossingWeight D) (crossingWeight (D.relabel half cross)) (fun i ↦ by simp) e

@[simp]
theorem rotateCrossing_blackEdgeWeight_map (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) (j : Fin n) (e : Sym2 (BlackFace D.toPDCode hAlt)) :
    blackEdgeWeight (D.rotateCrossing j)
        (by rw [D.toPDCode_rotateCrossing, PDCode.isAlternating_rotateCrossing_iff]; exact hAlt)
        (Sym2.map (rotateCrossingBlackFaceEquiv D hAlt j) e) =
      blackEdgeWeight D hAlt e := by
  have hcast :
      blackEdgeWeight (D.rotateCrossing j)
          (by rw [D.toPDCode_rotateCrossing, PDCode.isAlternating_rotateCrossing_iff]; exact hAlt)
          (Sym2.map (rotateCrossingBlackFaceEquiv D hAlt j) e) =
        if (Sym2.map (TaitGraph.rotateCrossingBlackFaceEquiv D.toPDCode hAlt j) e).IsDiag then 0
        else ∏ i ∈ Finset.univ.filter
            (fun i ↦ blackCrossingFaces (D.toPDCode.rotateCrossing j)
              ((PDCode.isAlternating_rotateCrossing_iff D.toPDCode j).mpr hAlt) i =
              Sym2.map (TaitGraph.rotateCrossingBlackFaceEquiv D.toPDCode hAlt j) e),
          crossingWeight (D.rotateCrossing j) i := by
    rw [blackEdgeWeight_def, rotateCrossingBlackFaceEquiv, Equiv.coe_trans, ← Sym2.map_map]
    exact blackEdgeWeight_cast (D.toPDCode_rotateCrossing j).symm _ _ _ _ rfl _
  rw [hcast, blackEdgeWeight_def]
  convert edgeWeight_transport_of_equiv
    (TaitGraph.rotateCrossingBlackFaceEquiv D.toPDCode hAlt j) (Equiv.refl _)
    (blackCrossingFaces D.toPDCode hAlt) (blackCrossingFaces (D.toPDCode.rotateCrossing j) _)
    (rotateCrossingBlackFaceEquiv_blackCrossingFaces D.toPDCode hAlt j)
    (crossingWeight D) (crossingWeight (D.rotateCrossing j)) (fun i ↦ by simp) e

@[simp]
theorem rotateCrossing_whiteEdgeWeight_map (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) (j : Fin n) (e : Sym2 (WhiteFace D.toPDCode hAlt)) :
    whiteEdgeWeight (D.rotateCrossing j)
        (by rw [D.toPDCode_rotateCrossing, PDCode.isAlternating_rotateCrossing_iff]; exact hAlt)
        (Sym2.map (rotateCrossingWhiteFaceEquiv D hAlt j) e) =
      whiteEdgeWeight D hAlt e := by
  have hcast :
      whiteEdgeWeight (D.rotateCrossing j)
          (by rw [D.toPDCode_rotateCrossing, PDCode.isAlternating_rotateCrossing_iff]; exact hAlt)
          (Sym2.map (rotateCrossingWhiteFaceEquiv D hAlt j) e) =
        if (Sym2.map (TaitGraph.rotateCrossingWhiteFaceEquiv D.toPDCode hAlt j) e).IsDiag then 0
        else ∏ i ∈ Finset.univ.filter
            (fun i ↦ whiteCrossingFaces (D.toPDCode.rotateCrossing j)
              ((PDCode.isAlternating_rotateCrossing_iff D.toPDCode j).mpr hAlt) i =
              Sym2.map (TaitGraph.rotateCrossingWhiteFaceEquiv D.toPDCode hAlt j) e),
          crossingWeight (D.rotateCrossing j) i := by
    rw [whiteEdgeWeight_def, rotateCrossingWhiteFaceEquiv, Equiv.coe_trans, ← Sym2.map_map]
    exact whiteEdgeWeight_cast (D.toPDCode_rotateCrossing j).symm _ _ _ _ rfl _
  rw [hcast, whiteEdgeWeight_def]
  convert edgeWeight_transport_of_equiv
    (TaitGraph.rotateCrossingWhiteFaceEquiv D.toPDCode hAlt j) (Equiv.refl _)
    (whiteCrossingFaces D.toPDCode hAlt) (whiteCrossingFaces (D.toPDCode.rotateCrossing j) _)
    (rotateCrossingWhiteFaceEquiv_whiteCrossingFaces D.toPDCode hAlt j)
    (crossingWeight D) (crossingWeight (D.rotateCrossing j)) (fun i ↦ by simp) e

/-- The weighted adjacency matrix $\overline A_B(D)$ of $G_B^*(D)$ over $\mathbb{Z}[w, r]$. -/
noncomputable def blackWeightedAdjMatrix (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    Matrix (BlackFace D.toPDCode hAlt) (BlackFace D.toPDCode hAlt) (MvPolynomial (Fin 2) ℤ) :=
  Matrix.of fun u v ↦
    if (blackTaitGraph D.toPDCode hAlt).Adj u v then blackEdgeWeight D hAlt s(u, v) else 0

/-- Definitional unfolding of `KnotTheory.TaitGraph.Oriented.blackWeightedAdjMatrix`. -/
theorem blackWeightedAdjMatrix_def (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    blackWeightedAdjMatrix D hAlt =
      Matrix.of fun u v ↦
        if (blackTaitGraph D.toPDCode hAlt).Adj u v then blackEdgeWeight D hAlt s(u, v) else 0 :=
  by rfl

@[simp]
theorem blackWeightedAdjMatrix_apply (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (u v : BlackFace D.toPDCode hAlt) :
    blackWeightedAdjMatrix D hAlt u v =
      if (blackTaitGraph D.toPDCode hAlt).Adj u v then blackEdgeWeight D hAlt s(u, v) else 0 :=
  by rfl

/-- The weighted adjacency matrix $\overline A_W(D)$ of $G_W^*(D)$ over $\mathbb{Z}[w, r]$. -/
noncomputable def whiteWeightedAdjMatrix (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    Matrix (WhiteFace D.toPDCode hAlt) (WhiteFace D.toPDCode hAlt) (MvPolynomial (Fin 2) ℤ) :=
  Matrix.of fun u v ↦
    if (whiteTaitGraph D.toPDCode hAlt).Adj u v then whiteEdgeWeight D hAlt s(u, v) else 0

/-- Definitional unfolding of `KnotTheory.TaitGraph.Oriented.whiteWeightedAdjMatrix`. -/
theorem whiteWeightedAdjMatrix_def (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    whiteWeightedAdjMatrix D hAlt =
      Matrix.of fun u v ↦
        if (whiteTaitGraph D.toPDCode hAlt).Adj u v then whiteEdgeWeight D hAlt s(u, v) else 0 :=
  by rfl

@[simp]
theorem whiteWeightedAdjMatrix_apply (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (u v : WhiteFace D.toPDCode hAlt) :
    whiteWeightedAdjMatrix D hAlt u v =
      if (whiteTaitGraph D.toPDCode hAlt).Adj u v then whiteEdgeWeight D hAlt s(u, v) else 0 :=
  by rfl

@[simp]
theorem transpose_blackWeightedAdjMatrix (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    Matrix.transpose (blackWeightedAdjMatrix D hAlt) = blackWeightedAdjMatrix D hAlt := by
  ext u v; simp [SimpleGraph.adj_comm, Sym2.eq_swap]

@[simp]
theorem transpose_whiteWeightedAdjMatrix (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    Matrix.transpose (whiteWeightedAdjMatrix D hAlt) = whiteWeightedAdjMatrix D hAlt := by
  ext u v; simp [SimpleGraph.adj_comm, Sym2.eq_swap]

/-- Diagonal entries of `blackWeightedAdjMatrix` vanish. -/
theorem blackWeightedAdjMatrix_diag (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (u : BlackFace D.toPDCode hAlt) : blackWeightedAdjMatrix D hAlt u u = 0 := by simp

/-- Diagonal entries of `whiteWeightedAdjMatrix` vanish. -/
theorem whiteWeightedAdjMatrix_diag (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (u : WhiteFace D.toPDCode hAlt) : whiteWeightedAdjMatrix D hAlt u u = 0 := by simp

/-- An entry of `blackWeightedAdjMatrix` is nonzero iff the corresponding black faces are
adjacent in `blackTaitGraph`. -/
theorem blackWeightedAdjMatrix_ne_zero_iff (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (u v : BlackFace D.toPDCode hAlt) :
    blackWeightedAdjMatrix D hAlt u v ≠ 0 ↔ (blackTaitGraph D.toPDCode hAlt).Adj u v := by
  rw [blackWeightedAdjMatrix_apply]
  split_ifs with hadj
  · exact iff_of_true
      (blackEdgeWeight_ne_zero_of_not_isDiag D hAlt (by simpa using hadj.ne)) hadj
  · exact iff_of_false (by simp) hadj

/-- An entry of `whiteWeightedAdjMatrix` is nonzero iff the corresponding white faces are
adjacent in `whiteTaitGraph`. -/
theorem whiteWeightedAdjMatrix_ne_zero_iff (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (u v : WhiteFace D.toPDCode hAlt) :
    whiteWeightedAdjMatrix D hAlt u v ≠ 0 ↔ (whiteTaitGraph D.toPDCode hAlt).Adj u v := by
  rw [whiteWeightedAdjMatrix_apply]
  split_ifs with hadj
  · exact iff_of_true
      (whiteEdgeWeight_ne_zero_of_not_isDiag D hAlt (by simpa using hadj.ne)) hadj
  · exact iff_of_false (by simp) hadj

/-- Graph isomorphism `blackTaitGraph D.toPDCode hAlt ≃g whiteTaitGraph D.mirror.toPDCode _`. -/
noncomputable def mirrorBlackTaitGraphIso (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    blackTaitGraph D.toPDCode hAlt ≃g
      whiteTaitGraph D.mirror.toPDCode
        (by rw [D.mirror_toPDCode, PDCode.isAlternating_mirror_iff]; exact hAlt) :=
  (TaitGraph.mirrorBlackTaitGraphIso D.toPDCode hAlt).trans
    (whiteTaitGraphIsoOfEq D.mirror_toPDCode.symm _ _)

/-- Graph isomorphism `whiteTaitGraph D.toPDCode hAlt ≃g blackTaitGraph D.mirror.toPDCode _`. -/
noncomputable def mirrorWhiteTaitGraphIso (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    whiteTaitGraph D.toPDCode hAlt ≃g
      blackTaitGraph D.mirror.toPDCode
        (by rw [D.mirror_toPDCode, PDCode.isAlternating_mirror_iff]; exact hAlt) :=
  (TaitGraph.mirrorWhiteTaitGraphIso D.toPDCode hAlt).trans
    (blackTaitGraphIsoOfEq D.mirror_toPDCode.symm _ _)

/-- Graph isomorphism `blackTaitGraph D.toPDCode hAlt ≃g blackTaitGraph D.reverse.toPDCode _`. -/
noncomputable def reverseBlackTaitGraphIso (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    blackTaitGraph D.toPDCode hAlt ≃g
      blackTaitGraph D.reverse.toPDCode (by rw [D.reverse_toPDCode]; exact hAlt) :=
  blackTaitGraphIsoOfEq D.reverse_toPDCode.symm _ _

/-- Graph isomorphism `whiteTaitGraph D.toPDCode hAlt ≃g whiteTaitGraph D.reverse.toPDCode _`. -/
noncomputable def reverseWhiteTaitGraphIso (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    whiteTaitGraph D.toPDCode hAlt ≃g
      whiteTaitGraph D.reverse.toPDCode (by rw [D.reverse_toPDCode]; exact hAlt) :=
  whiteTaitGraphIsoOfEq D.reverse_toPDCode.symm _ _

/-- Graph isomorphism
`blackTaitGraph D.toPDCode hAlt ≃g blackTaitGraph (D.relabel half cross).toPDCode _`. -/
noncomputable def relabelBlackTaitGraphIso (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    blackTaitGraph D.toPDCode hAlt ≃g
      blackTaitGraph (D.relabel half cross).toPDCode
        (by rw [D.relabel_toPDCode, PDCode.isAlternating_relabel_iff]; exact hAlt) :=
  (TaitGraph.relabelBlackTaitGraphIso D.toPDCode hAlt half cross).trans
    (blackTaitGraphIsoOfEq (D.relabel_toPDCode half cross).symm _ _)

/-- Graph isomorphism
`whiteTaitGraph D.toPDCode hAlt ≃g whiteTaitGraph (D.relabel half cross).toPDCode _`. -/
noncomputable def relabelWhiteTaitGraphIso (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    whiteTaitGraph D.toPDCode hAlt ≃g
      whiteTaitGraph (D.relabel half cross).toPDCode
        (by rw [D.relabel_toPDCode, PDCode.isAlternating_relabel_iff]; exact hAlt) :=
  (TaitGraph.relabelWhiteTaitGraphIso D.toPDCode hAlt half cross).trans
    (whiteTaitGraphIsoOfEq (D.relabel_toPDCode half cross).symm _ _)

/-- Graph isomorphism
`blackTaitGraph D.toPDCode hAlt ≃g blackTaitGraph (D.rotateCrossing j).toPDCode _`. -/
noncomputable def rotateCrossingBlackTaitGraphIso (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) (j : Fin n) :
    blackTaitGraph D.toPDCode hAlt ≃g
      blackTaitGraph (D.rotateCrossing j).toPDCode
        (by rw [D.toPDCode_rotateCrossing, PDCode.isAlternating_rotateCrossing_iff]; exact hAlt) :=
  (TaitGraph.rotateCrossingBlackTaitGraphIso D.toPDCode hAlt j).trans
    (blackTaitGraphIsoOfEq (D.toPDCode_rotateCrossing j).symm _ _)

/-- Graph isomorphism
`whiteTaitGraph D.toPDCode hAlt ≃g whiteTaitGraph (D.rotateCrossing j).toPDCode _`. -/
noncomputable def rotateCrossingWhiteTaitGraphIso (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) (j : Fin n) :
    whiteTaitGraph D.toPDCode hAlt ≃g
      whiteTaitGraph (D.rotateCrossing j).toPDCode
        (by rw [D.toPDCode_rotateCrossing, PDCode.isAlternating_rotateCrossing_iff]; exact hAlt) :=
  (TaitGraph.rotateCrossingWhiteTaitGraphIso D.toPDCode hAlt j).trans
    (whiteTaitGraphIsoOfEq (D.toPDCode_rotateCrossing j).symm _ _)

/-- Underlying function of `KnotTheory.TaitGraph.Oriented.mirrorBlackTaitGraphIso`. -/
theorem coe_mirrorBlackTaitGraphIso (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    (mirrorBlackTaitGraphIso D hAlt :
      BlackFace D.toPDCode hAlt →
        WhiteFace D.mirror.toPDCode
          (by rw [D.mirror_toPDCode, PDCode.isAlternating_mirror_iff]; exact hAlt)) =
      mirrorBlackToWhiteEquiv D hAlt := by
  ext u
  simp only [mirrorBlackTaitGraphIso, mirrorBlackToWhiteEquiv, RelIso.trans_apply,
    Equiv.trans_apply]
  rw [congrFun (coe_whiteTaitGraphIsoOfEq _ _ _),
    congrFun (TaitGraph.coe_mirrorBlackTaitGraphIso _ _)]

/-- Underlying function of `KnotTheory.TaitGraph.Oriented.mirrorWhiteTaitGraphIso`. -/
theorem coe_mirrorWhiteTaitGraphIso (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    (mirrorWhiteTaitGraphIso D hAlt :
      WhiteFace D.toPDCode hAlt →
        BlackFace D.mirror.toPDCode
          (by rw [D.mirror_toPDCode, PDCode.isAlternating_mirror_iff]; exact hAlt)) =
      mirrorWhiteToBlackEquiv D hAlt := by
  ext u
  simp only [mirrorWhiteTaitGraphIso, mirrorWhiteToBlackEquiv, RelIso.trans_apply,
    Equiv.trans_apply]
  rw [congrFun (coe_blackTaitGraphIsoOfEq _ _ _),
    congrFun (TaitGraph.coe_mirrorWhiteTaitGraphIso _ _)]

/-- Underlying function of `KnotTheory.TaitGraph.Oriented.reverseBlackTaitGraphIso`. -/
theorem coe_reverseBlackTaitGraphIso (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    (reverseBlackTaitGraphIso D hAlt :
      BlackFace D.toPDCode hAlt →
        BlackFace D.reverse.toPDCode (by rw [D.reverse_toPDCode]; exact hAlt)) =
      reverseBlackFaceEquiv D hAlt := by
  simp only [reverseBlackTaitGraphIso, reverseBlackFaceEquiv, coe_blackTaitGraphIsoOfEq]

/-- Underlying function of `KnotTheory.TaitGraph.Oriented.reverseWhiteTaitGraphIso`. -/
theorem coe_reverseWhiteTaitGraphIso (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    (reverseWhiteTaitGraphIso D hAlt :
      WhiteFace D.toPDCode hAlt →
        WhiteFace D.reverse.toPDCode (by rw [D.reverse_toPDCode]; exact hAlt)) =
      reverseWhiteFaceEquiv D hAlt := by
  simp only [reverseWhiteTaitGraphIso, reverseWhiteFaceEquiv, coe_whiteTaitGraphIsoOfEq]

/-- Underlying function of `KnotTheory.TaitGraph.Oriented.relabelBlackTaitGraphIso`. -/
theorem coe_relabelBlackTaitGraphIso (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    (relabelBlackTaitGraphIso D hAlt half cross :
      BlackFace D.toPDCode hAlt →
        BlackFace (D.relabel half cross).toPDCode
          (by rw [D.relabel_toPDCode, PDCode.isAlternating_relabel_iff]; exact hAlt)) =
      relabelBlackFaceEquiv D hAlt half cross := by
  ext u
  simp only [relabelBlackTaitGraphIso, relabelBlackFaceEquiv, RelIso.trans_apply,
    Equiv.trans_apply]
  rw [congrFun (coe_blackTaitGraphIsoOfEq _ _ _),
    congrFun (TaitGraph.coe_relabelBlackTaitGraphIso _ _ _ _)]

/-- Underlying function of `KnotTheory.TaitGraph.Oriented.relabelWhiteTaitGraphIso`. -/
theorem coe_relabelWhiteTaitGraphIso (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    (relabelWhiteTaitGraphIso D hAlt half cross :
      WhiteFace D.toPDCode hAlt →
        WhiteFace (D.relabel half cross).toPDCode
          (by rw [D.relabel_toPDCode, PDCode.isAlternating_relabel_iff]; exact hAlt)) =
      relabelWhiteFaceEquiv D hAlt half cross := by
  ext u
  simp only [relabelWhiteTaitGraphIso, relabelWhiteFaceEquiv, RelIso.trans_apply,
    Equiv.trans_apply]
  rw [congrFun (coe_whiteTaitGraphIsoOfEq _ _ _),
    congrFun (TaitGraph.coe_relabelWhiteTaitGraphIso _ _ _ _)]

/-- Underlying function of `KnotTheory.TaitGraph.Oriented.rotateCrossingBlackTaitGraphIso`. -/
theorem coe_rotateCrossingBlackTaitGraphIso (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) (j : Fin n) :
    (rotateCrossingBlackTaitGraphIso D hAlt j :
      BlackFace D.toPDCode hAlt →
        BlackFace (D.rotateCrossing j).toPDCode
          (by
            rw [D.toPDCode_rotateCrossing, PDCode.isAlternating_rotateCrossing_iff]
            exact hAlt)) =
      rotateCrossingBlackFaceEquiv D hAlt j := by
  ext u
  simp only [rotateCrossingBlackTaitGraphIso, rotateCrossingBlackFaceEquiv, RelIso.trans_apply,
    Equiv.trans_apply]
  rw [congrFun (coe_blackTaitGraphIsoOfEq _ _ _),
    congrFun (TaitGraph.coe_rotateCrossingBlackTaitGraphIso _ _ _)]

/-- Underlying function of `KnotTheory.TaitGraph.Oriented.rotateCrossingWhiteTaitGraphIso`. -/
theorem coe_rotateCrossingWhiteTaitGraphIso (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) (j : Fin n) :
    (rotateCrossingWhiteTaitGraphIso D hAlt j :
      WhiteFace D.toPDCode hAlt →
        WhiteFace (D.rotateCrossing j).toPDCode
          (by
            rw [D.toPDCode_rotateCrossing, PDCode.isAlternating_rotateCrossing_iff]
            exact hAlt)) =
      rotateCrossingWhiteFaceEquiv D hAlt j := by
  ext u
  simp only [rotateCrossingWhiteTaitGraphIso, rotateCrossingWhiteFaceEquiv, RelIso.trans_apply,
    Equiv.trans_apply]
  rw [congrFun (coe_whiteTaitGraphIsoOfEq _ _ _),
    congrFun (TaitGraph.coe_rotateCrossingWhiteTaitGraphIso _ _ _)]

@[simp]
theorem submatrix_mirror_whiteWeightedAdjMatrix (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    (whiteWeightedAdjMatrix D.mirror
          (by rw [D.mirror_toPDCode, PDCode.isAlternating_mirror_iff]; exact hAlt)).submatrix
        (mirrorBlackToWhiteEquiv D hAlt) (mirrorBlackToWhiteEquiv D hAlt) =
      (blackWeightedAdjMatrix D hAlt).map (MvPolynomial.rename (Equiv.swap 0 1)) := by
  refine Matrix.ext fun u v ↦ ?_
  have hadj : (whiteTaitGraph D.mirror.toPDCode _).Adj
      (mirrorBlackToWhiteEquiv D hAlt u) (mirrorBlackToWhiteEquiv D hAlt v) ↔
      (blackTaitGraph D.toPDCode hAlt).Adj u v := by
    rw [← coe_mirrorBlackTaitGraphIso]
    exact (mirrorBlackTaitGraphIso D hAlt).map_rel_iff
  simp only [Matrix.submatrix_apply, whiteWeightedAdjMatrix_apply, Matrix.map_apply,
    blackWeightedAdjMatrix_apply, hadj]
  split_ifs
  · simpa [Sym2.map_mk] using mirror_whiteEdgeWeight_map D hAlt s(u, v)
  · simp

@[simp]
theorem submatrix_mirror_blackWeightedAdjMatrix (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    (blackWeightedAdjMatrix D.mirror
          (by rw [D.mirror_toPDCode, PDCode.isAlternating_mirror_iff]; exact hAlt)).submatrix
        (mirrorWhiteToBlackEquiv D hAlt) (mirrorWhiteToBlackEquiv D hAlt) =
      (whiteWeightedAdjMatrix D hAlt).map (MvPolynomial.rename (Equiv.swap 0 1)) := by
  refine Matrix.ext fun u v ↦ ?_
  have hadj : (blackTaitGraph D.mirror.toPDCode _).Adj
      (mirrorWhiteToBlackEquiv D hAlt u) (mirrorWhiteToBlackEquiv D hAlt v) ↔
      (whiteTaitGraph D.toPDCode hAlt).Adj u v := by
    rw [← coe_mirrorWhiteTaitGraphIso]
    exact (mirrorWhiteTaitGraphIso D hAlt).map_rel_iff
  simp only [Matrix.submatrix_apply, blackWeightedAdjMatrix_apply, Matrix.map_apply,
    whiteWeightedAdjMatrix_apply, hadj]
  split_ifs
  · simpa [Sym2.map_mk] using mirror_blackEdgeWeight_map D hAlt s(u, v)
  · simp

@[simp]
theorem submatrix_reverse_blackWeightedAdjMatrix (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    (blackWeightedAdjMatrix D.reverse (by rw [D.reverse_toPDCode]; exact hAlt)).submatrix
        (reverseBlackFaceEquiv D hAlt) (reverseBlackFaceEquiv D hAlt) =
      blackWeightedAdjMatrix D hAlt := by
  refine Matrix.ext fun u v ↦ ?_
  have hadj : (blackTaitGraph D.reverse.toPDCode _).Adj
      (reverseBlackFaceEquiv D hAlt u) (reverseBlackFaceEquiv D hAlt v) ↔
      (blackTaitGraph D.toPDCode hAlt).Adj u v := by
    rw [← coe_reverseBlackTaitGraphIso]
    exact (reverseBlackTaitGraphIso D hAlt).map_rel_iff
  simp only [Matrix.submatrix_apply, blackWeightedAdjMatrix_apply, hadj]
  split_ifs
  · simpa [Sym2.map_mk] using reverse_blackEdgeWeight_map D hAlt s(u, v)
  · rfl

@[simp]
theorem submatrix_reverse_whiteWeightedAdjMatrix (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    (whiteWeightedAdjMatrix D.reverse (by rw [D.reverse_toPDCode]; exact hAlt)).submatrix
        (reverseWhiteFaceEquiv D hAlt) (reverseWhiteFaceEquiv D hAlt) =
      whiteWeightedAdjMatrix D hAlt := by
  refine Matrix.ext fun u v ↦ ?_
  have hadj : (whiteTaitGraph D.reverse.toPDCode _).Adj
      (reverseWhiteFaceEquiv D hAlt u) (reverseWhiteFaceEquiv D hAlt v) ↔
      (whiteTaitGraph D.toPDCode hAlt).Adj u v := by
    rw [← coe_reverseWhiteTaitGraphIso]
    exact (reverseWhiteTaitGraphIso D hAlt).map_rel_iff
  simp only [Matrix.submatrix_apply, whiteWeightedAdjMatrix_apply, hadj]
  split_ifs
  · simpa [Sym2.map_mk] using reverse_whiteEdgeWeight_map D hAlt s(u, v)
  · rfl

@[simp]
theorem submatrix_relabel_blackWeightedAdjMatrix (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    (blackWeightedAdjMatrix (D.relabel half cross)
          (by rw [D.relabel_toPDCode, PDCode.isAlternating_relabel_iff]; exact hAlt)).submatrix
        (relabelBlackFaceEquiv D hAlt half cross) (relabelBlackFaceEquiv D hAlt half cross) =
      blackWeightedAdjMatrix D hAlt := by
  refine Matrix.ext fun u v ↦ ?_
  have hadj : (blackTaitGraph (D.relabel half cross).toPDCode _).Adj
      (relabelBlackFaceEquiv D hAlt half cross u) (relabelBlackFaceEquiv D hAlt half cross v) ↔
      (blackTaitGraph D.toPDCode hAlt).Adj u v := by
    rw [← coe_relabelBlackTaitGraphIso]
    exact (relabelBlackTaitGraphIso D hAlt half cross).map_rel_iff
  simp only [Matrix.submatrix_apply, blackWeightedAdjMatrix_apply, hadj]
  split_ifs
  · simpa [Sym2.map_mk] using relabel_blackEdgeWeight_map D hAlt half cross s(u, v)
  · rfl

@[simp]
theorem submatrix_relabel_whiteWeightedAdjMatrix (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    (whiteWeightedAdjMatrix (D.relabel half cross)
          (by rw [D.relabel_toPDCode, PDCode.isAlternating_relabel_iff]; exact hAlt)).submatrix
        (relabelWhiteFaceEquiv D hAlt half cross) (relabelWhiteFaceEquiv D hAlt half cross) =
      whiteWeightedAdjMatrix D hAlt := by
  refine Matrix.ext fun u v ↦ ?_
  have hadj : (whiteTaitGraph (D.relabel half cross).toPDCode _).Adj
      (relabelWhiteFaceEquiv D hAlt half cross u) (relabelWhiteFaceEquiv D hAlt half cross v) ↔
      (whiteTaitGraph D.toPDCode hAlt).Adj u v := by
    rw [← coe_relabelWhiteTaitGraphIso]
    exact (relabelWhiteTaitGraphIso D hAlt half cross).map_rel_iff
  simp only [Matrix.submatrix_apply, whiteWeightedAdjMatrix_apply, hadj]
  split_ifs
  · simpa [Sym2.map_mk] using relabel_whiteEdgeWeight_map D hAlt half cross s(u, v)
  · rfl

@[simp]
theorem submatrix_rotateCrossing_blackWeightedAdjMatrix (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) (j : Fin n) :
    (blackWeightedAdjMatrix (D.rotateCrossing j)
          (by
            rw [D.toPDCode_rotateCrossing, PDCode.isAlternating_rotateCrossing_iff]
            exact hAlt)).submatrix
        (rotateCrossingBlackFaceEquiv D hAlt j) (rotateCrossingBlackFaceEquiv D hAlt j) =
      blackWeightedAdjMatrix D hAlt := by
  refine Matrix.ext fun u v ↦ ?_
  have hadj : (blackTaitGraph (D.rotateCrossing j).toPDCode _).Adj
      (rotateCrossingBlackFaceEquiv D hAlt j u) (rotateCrossingBlackFaceEquiv D hAlt j v) ↔
      (blackTaitGraph D.toPDCode hAlt).Adj u v := by
    rw [← coe_rotateCrossingBlackTaitGraphIso]
    exact (rotateCrossingBlackTaitGraphIso D hAlt j).map_rel_iff
  simp only [Matrix.submatrix_apply, blackWeightedAdjMatrix_apply, hadj]
  split_ifs
  · simpa [Sym2.map_mk] using rotateCrossing_blackEdgeWeight_map D hAlt j s(u, v)
  · rfl

@[simp]
theorem submatrix_rotateCrossing_whiteWeightedAdjMatrix (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) (j : Fin n) :
    (whiteWeightedAdjMatrix (D.rotateCrossing j)
          (by
            rw [D.toPDCode_rotateCrossing, PDCode.isAlternating_rotateCrossing_iff]
            exact hAlt)).submatrix
        (rotateCrossingWhiteFaceEquiv D hAlt j) (rotateCrossingWhiteFaceEquiv D hAlt j) =
      whiteWeightedAdjMatrix D hAlt := by
  refine Matrix.ext fun u v ↦ ?_
  have hadj : (whiteTaitGraph (D.rotateCrossing j).toPDCode _).Adj
      (rotateCrossingWhiteFaceEquiv D hAlt j u) (rotateCrossingWhiteFaceEquiv D hAlt j v) ↔
      (whiteTaitGraph D.toPDCode hAlt).Adj u v := by
    rw [← coe_rotateCrossingWhiteTaitGraphIso]
    exact (rotateCrossingWhiteTaitGraphIso D hAlt j).map_rel_iff
  simp only [Matrix.submatrix_apply, whiteWeightedAdjMatrix_apply, hadj]
  split_ifs
  · simpa [Sym2.map_mk] using rotateCrossing_whiteEdgeWeight_map D hAlt j s(u, v)
  · rfl

end WeightsAndMatrices

end KnotTheory.TaitGraph.Oriented

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
namespace TauCeti.OrientedPDCode

section CompatShims

open KnotTheory

variable {n m : ℕ}

/-- Compatibility alias for `KnotTheory.TaitGraph.Oriented.crossingWeight`. -/
noncomputable abbrev crossingWeight (D : OrientedPDCode n) (i : Fin n) :=
  KnotTheory.TaitGraph.Oriented.crossingWeight D i

theorem crossingWeight_def (D : OrientedPDCode n) (i : Fin n) :
    D.crossingWeight i = if D.crossingSign i = 1 then cwrW else cwrR :=
  KnotTheory.TaitGraph.Oriented.crossingWeight_def D i

theorem crossingWeight_ne_zero (D : OrientedPDCode n) (i : Fin n) : D.crossingWeight i ≠ 0 :=
  KnotTheory.TaitGraph.Oriented.crossingWeight_ne_zero D i

theorem eval_one_crossingWeight (D : OrientedPDCode n) (i : Fin n) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (D.crossingWeight i) = 1 :=
  KnotTheory.TaitGraph.Oriented.eval_one_crossingWeight D i

theorem cwrSqSubst_crossingWeight (D : OrientedPDCode n) (i : Fin n) :
    cwrSqSubst (D.crossingWeight i) = D.crossingWeight i ^ 2 :=
  KnotTheory.TaitGraph.Oriented.cwrSqSubst_crossingWeight D i

theorem crossingWeight_mirror (D : OrientedPDCode n) (i : Fin n) :
    D.mirror.crossingWeight i = MvPolynomial.rename (Equiv.swap 0 1) (D.crossingWeight i) :=
  KnotTheory.TaitGraph.Oriented.crossingWeight_mirror D i

theorem crossingWeight_reverse (D : OrientedPDCode n) (i : Fin n) :
    D.reverse.crossingWeight i = D.crossingWeight i :=
  KnotTheory.TaitGraph.Oriented.crossingWeight_reverse D i

theorem crossingWeight_relabel (D : OrientedPDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) (i : Fin m) :
    (D.relabel half cross).crossingWeight i = D.crossingWeight (cross.symm i) :=
  KnotTheory.TaitGraph.Oriented.crossingWeight_relabel D half cross i

theorem crossingWeight_rotateCrossing (D : OrientedPDCode n) (j i : Fin n) :
    (D.rotateCrossing j).crossingWeight i = D.crossingWeight i :=
  KnotTheory.TaitGraph.Oriented.crossingWeight_rotateCrossing D j i

/-- Compatibility alias for `KnotTheory.TaitGraph.Oriented.blackEdgeWeight`. -/
noncomputable abbrev blackEdgeWeight (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating)
    (e : Sym2 (KnotTheory.TaitGraph.BlackFace D.toPDCode hAlt)) :=
  KnotTheory.TaitGraph.Oriented.blackEdgeWeight D hAlt e

theorem blackEdgeWeight_def (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (e : Sym2 (D.toPDCode.BlackFace hAlt)) :
    D.blackEdgeWeight hAlt e =
      if e.IsDiag then 0
      else ∏ i ∈ Finset.univ.filter (fun i ↦ D.toPDCode.blackCrossingFaces hAlt i = e),
        D.crossingWeight i :=
  KnotTheory.TaitGraph.Oriented.blackEdgeWeight_def D hAlt e

/-- Compatibility alias for `KnotTheory.TaitGraph.Oriented.whiteEdgeWeight`. -/
noncomputable abbrev whiteEdgeWeight (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating)
    (e : Sym2 (KnotTheory.TaitGraph.WhiteFace D.toPDCode hAlt)) :=
  KnotTheory.TaitGraph.Oriented.whiteEdgeWeight D hAlt e

theorem whiteEdgeWeight_def (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (e : Sym2 (D.toPDCode.WhiteFace hAlt)) :
    D.whiteEdgeWeight hAlt e =
      if e.IsDiag then 0
      else ∏ i ∈ Finset.univ.filter (fun i ↦ D.toPDCode.whiteCrossingFaces hAlt i = e),
        D.crossingWeight i :=
  KnotTheory.TaitGraph.Oriented.whiteEdgeWeight_def D hAlt e

theorem blackEdgeWeight_ne_zero_of_not_isDiag (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) {e : Sym2 (D.toPDCode.BlackFace hAlt)}
    (hne : ¬ e.IsDiag) : D.blackEdgeWeight hAlt e ≠ 0 :=
  KnotTheory.TaitGraph.Oriented.blackEdgeWeight_ne_zero_of_not_isDiag D hAlt (e := e) hne

theorem whiteEdgeWeight_ne_zero_of_not_isDiag (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) {e : Sym2 (D.toPDCode.WhiteFace hAlt)}
    (hne : ¬ e.IsDiag) : D.whiteEdgeWeight hAlt e ≠ 0 :=
  KnotTheory.TaitGraph.Oriented.whiteEdgeWeight_ne_zero_of_not_isDiag D hAlt (e := e) hne

theorem eval_one_blackEdgeWeight (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    {e : Sym2 (D.toPDCode.BlackFace hAlt)} (hne : ¬ e.IsDiag) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (D.blackEdgeWeight hAlt e) = 1 :=
  KnotTheory.TaitGraph.Oriented.eval_one_blackEdgeWeight D hAlt (e := e) hne

theorem eval_one_whiteEdgeWeight (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    {e : Sym2 (D.toPDCode.WhiteFace hAlt)} (hne : ¬ e.IsDiag) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (D.whiteEdgeWeight hAlt e) = 1 :=
  KnotTheory.TaitGraph.Oriented.eval_one_whiteEdgeWeight D hAlt (e := e) hne

theorem cwrSqSubst_blackEdgeWeight (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (e : Sym2 (D.toPDCode.BlackFace hAlt)) :
    cwrSqSubst (D.blackEdgeWeight hAlt e) = D.blackEdgeWeight hAlt e ^ 2 :=
  KnotTheory.TaitGraph.Oriented.cwrSqSubst_blackEdgeWeight D hAlt e

theorem cwrSqSubst_whiteEdgeWeight (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (e : Sym2 (D.toPDCode.WhiteFace hAlt)) :
    cwrSqSubst (D.whiteEdgeWeight hAlt e) = D.whiteEdgeWeight hAlt e ^ 2 :=
  KnotTheory.TaitGraph.Oriented.cwrSqSubst_whiteEdgeWeight D hAlt e

/-- Compatibility alias for `KnotTheory.TaitGraph.Oriented.mirrorBlackToWhiteEquiv`. -/
noncomputable abbrev mirrorBlackToWhiteEquiv (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :=
  KnotTheory.TaitGraph.Oriented.mirrorBlackToWhiteEquiv D hAlt

/-- Compatibility alias for `KnotTheory.TaitGraph.Oriented.mirrorWhiteToBlackEquiv`. -/
noncomputable abbrev mirrorWhiteToBlackEquiv (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :=
  KnotTheory.TaitGraph.Oriented.mirrorWhiteToBlackEquiv D hAlt

/-- Compatibility alias for `KnotTheory.TaitGraph.Oriented.reverseBlackFaceEquiv`. -/
abbrev reverseBlackFaceEquiv (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :=
  KnotTheory.TaitGraph.Oriented.reverseBlackFaceEquiv D hAlt

/-- Compatibility alias for `KnotTheory.TaitGraph.Oriented.reverseWhiteFaceEquiv`. -/
abbrev reverseWhiteFaceEquiv (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :=
  KnotTheory.TaitGraph.Oriented.reverseWhiteFaceEquiv D hAlt

/-- Compatibility alias for `KnotTheory.TaitGraph.Oriented.relabelBlackFaceEquiv`. -/
noncomputable abbrev relabelBlackFaceEquiv (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :=
  KnotTheory.TaitGraph.Oriented.relabelBlackFaceEquiv D hAlt half cross

/-- Compatibility alias for `KnotTheory.TaitGraph.Oriented.relabelWhiteFaceEquiv`. -/
noncomputable abbrev relabelWhiteFaceEquiv (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :=
  KnotTheory.TaitGraph.Oriented.relabelWhiteFaceEquiv D hAlt half cross

/-- Compatibility alias for `KnotTheory.TaitGraph.Oriented.rotateCrossingBlackFaceEquiv`. -/
noncomputable abbrev rotateCrossingBlackFaceEquiv (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) (j : Fin n) :=
  KnotTheory.TaitGraph.Oriented.rotateCrossingBlackFaceEquiv D hAlt j

/-- Compatibility alias for `KnotTheory.TaitGraph.Oriented.rotateCrossingWhiteFaceEquiv`. -/
noncomputable abbrev rotateCrossingWhiteFaceEquiv (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) (j : Fin n) :=
  KnotTheory.TaitGraph.Oriented.rotateCrossingWhiteFaceEquiv D hAlt j

theorem mirror_whiteEdgeWeight_map (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (e : Sym2 (D.toPDCode.BlackFace hAlt)) :
    D.mirror.whiteEdgeWeight
        (by rw [D.mirror_toPDCode, PDCode.isAlternating_mirror_iff]; exact hAlt)
        (Sym2.map (D.mirrorBlackToWhiteEquiv hAlt) e) =
      MvPolynomial.rename (Equiv.swap 0 1) (D.blackEdgeWeight hAlt e) :=
  KnotTheory.TaitGraph.Oriented.mirror_whiteEdgeWeight_map D hAlt e

theorem mirror_blackEdgeWeight_map (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (e : Sym2 (D.toPDCode.WhiteFace hAlt)) :
    D.mirror.blackEdgeWeight
        (by rw [D.mirror_toPDCode, PDCode.isAlternating_mirror_iff]; exact hAlt)
        (Sym2.map (D.mirrorWhiteToBlackEquiv hAlt) e) =
      MvPolynomial.rename (Equiv.swap 0 1) (D.whiteEdgeWeight hAlt e) :=
  KnotTheory.TaitGraph.Oriented.mirror_blackEdgeWeight_map D hAlt e

theorem reverse_blackEdgeWeight_map (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (e : Sym2 (D.toPDCode.BlackFace hAlt)) :
    D.reverse.blackEdgeWeight (by rw [D.reverse_toPDCode]; exact hAlt)
        (Sym2.map (D.reverseBlackFaceEquiv hAlt) e) =
      D.blackEdgeWeight hAlt e :=
  KnotTheory.TaitGraph.Oriented.reverse_blackEdgeWeight_map D hAlt e

theorem reverse_whiteEdgeWeight_map (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (e : Sym2 (D.toPDCode.WhiteFace hAlt)) :
    D.reverse.whiteEdgeWeight (by rw [D.reverse_toPDCode]; exact hAlt)
        (Sym2.map (D.reverseWhiteFaceEquiv hAlt) e) =
      D.whiteEdgeWeight hAlt e :=
  KnotTheory.TaitGraph.Oriented.reverse_whiteEdgeWeight_map D hAlt e

theorem relabel_blackEdgeWeight_map (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m)
    (e : Sym2 (D.toPDCode.BlackFace hAlt)) :
    (D.relabel half cross).blackEdgeWeight
        (by rw [D.relabel_toPDCode, PDCode.isAlternating_relabel_iff]; exact hAlt)
        (Sym2.map (D.relabelBlackFaceEquiv hAlt half cross) e) =
      D.blackEdgeWeight hAlt e :=
  KnotTheory.TaitGraph.Oriented.relabel_blackEdgeWeight_map D hAlt half cross e

theorem relabel_whiteEdgeWeight_map (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m)
    (e : Sym2 (D.toPDCode.WhiteFace hAlt)) :
    (D.relabel half cross).whiteEdgeWeight
        (by rw [D.relabel_toPDCode, PDCode.isAlternating_relabel_iff]; exact hAlt)
        (Sym2.map (D.relabelWhiteFaceEquiv hAlt half cross) e) =
      D.whiteEdgeWeight hAlt e :=
  KnotTheory.TaitGraph.Oriented.relabel_whiteEdgeWeight_map D hAlt half cross e

theorem rotateCrossing_blackEdgeWeight_map (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) (j : Fin n) (e : Sym2 (D.toPDCode.BlackFace hAlt)) :
    (D.rotateCrossing j).blackEdgeWeight
        (by rw [D.toPDCode_rotateCrossing, PDCode.isAlternating_rotateCrossing_iff]; exact hAlt)
        (Sym2.map (D.rotateCrossingBlackFaceEquiv hAlt j) e) =
      D.blackEdgeWeight hAlt e :=
  KnotTheory.TaitGraph.Oriented.rotateCrossing_blackEdgeWeight_map D hAlt j e

theorem rotateCrossing_whiteEdgeWeight_map (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) (j : Fin n) (e : Sym2 (D.toPDCode.WhiteFace hAlt)) :
    (D.rotateCrossing j).whiteEdgeWeight
        (by rw [D.toPDCode_rotateCrossing, PDCode.isAlternating_rotateCrossing_iff]; exact hAlt)
        (Sym2.map (D.rotateCrossingWhiteFaceEquiv hAlt j) e) =
      D.whiteEdgeWeight hAlt e :=
  KnotTheory.TaitGraph.Oriented.rotateCrossing_whiteEdgeWeight_map D hAlt j e

/-- Compatibility alias for `KnotTheory.TaitGraph.Oriented.blackWeightedAdjMatrix`. -/
noncomputable abbrev blackWeightedAdjMatrix (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :=
  KnotTheory.TaitGraph.Oriented.blackWeightedAdjMatrix D hAlt

theorem blackWeightedAdjMatrix_def (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    D.blackWeightedAdjMatrix hAlt =
      Matrix.of fun u v ↦
        if (D.toPDCode.blackTaitGraph hAlt).Adj u v then D.blackEdgeWeight hAlt s(u, v) else 0 :=
  KnotTheory.TaitGraph.Oriented.blackWeightedAdjMatrix_def D hAlt

theorem blackWeightedAdjMatrix_apply (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (u v : D.toPDCode.BlackFace hAlt) :
    D.blackWeightedAdjMatrix hAlt u v =
      if (D.toPDCode.blackTaitGraph hAlt).Adj u v then D.blackEdgeWeight hAlt s(u, v) else 0 :=
  KnotTheory.TaitGraph.Oriented.blackWeightedAdjMatrix_apply D hAlt u v

/-- Compatibility alias for `KnotTheory.TaitGraph.Oriented.whiteWeightedAdjMatrix`. -/
noncomputable abbrev whiteWeightedAdjMatrix (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :=
  KnotTheory.TaitGraph.Oriented.whiteWeightedAdjMatrix D hAlt

theorem whiteWeightedAdjMatrix_def (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    D.whiteWeightedAdjMatrix hAlt =
      Matrix.of fun u v ↦
        if (D.toPDCode.whiteTaitGraph hAlt).Adj u v then D.whiteEdgeWeight hAlt s(u, v) else 0 :=
  KnotTheory.TaitGraph.Oriented.whiteWeightedAdjMatrix_def D hAlt

theorem whiteWeightedAdjMatrix_apply (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (u v : D.toPDCode.WhiteFace hAlt) :
    D.whiteWeightedAdjMatrix hAlt u v =
      if (D.toPDCode.whiteTaitGraph hAlt).Adj u v then D.whiteEdgeWeight hAlt s(u, v) else 0 :=
  KnotTheory.TaitGraph.Oriented.whiteWeightedAdjMatrix_apply D hAlt u v

theorem transpose_blackWeightedAdjMatrix (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    Matrix.transpose (D.blackWeightedAdjMatrix hAlt) = D.blackWeightedAdjMatrix hAlt :=
  KnotTheory.TaitGraph.Oriented.transpose_blackWeightedAdjMatrix D hAlt

theorem transpose_whiteWeightedAdjMatrix (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    Matrix.transpose (D.whiteWeightedAdjMatrix hAlt) = D.whiteWeightedAdjMatrix hAlt :=
  KnotTheory.TaitGraph.Oriented.transpose_whiteWeightedAdjMatrix D hAlt

theorem blackWeightedAdjMatrix_diag (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (u : D.toPDCode.BlackFace hAlt) : D.blackWeightedAdjMatrix hAlt u u = 0 :=
  KnotTheory.TaitGraph.Oriented.blackWeightedAdjMatrix_diag D hAlt u

theorem whiteWeightedAdjMatrix_diag (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (u : D.toPDCode.WhiteFace hAlt) : D.whiteWeightedAdjMatrix hAlt u u = 0 :=
  KnotTheory.TaitGraph.Oriented.whiteWeightedAdjMatrix_diag D hAlt u

theorem blackWeightedAdjMatrix_ne_zero_iff (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (u v : D.toPDCode.BlackFace hAlt) :
    D.blackWeightedAdjMatrix hAlt u v ≠ 0 ↔ (D.toPDCode.blackTaitGraph hAlt).Adj u v :=
  KnotTheory.TaitGraph.Oriented.blackWeightedAdjMatrix_ne_zero_iff D hAlt u v

theorem whiteWeightedAdjMatrix_ne_zero_iff (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (u v : D.toPDCode.WhiteFace hAlt) :
    D.whiteWeightedAdjMatrix hAlt u v ≠ 0 ↔ (D.toPDCode.whiteTaitGraph hAlt).Adj u v :=
  KnotTheory.TaitGraph.Oriented.whiteWeightedAdjMatrix_ne_zero_iff D hAlt u v

/-- Compatibility alias for `KnotTheory.TaitGraph.Oriented.mirrorBlackTaitGraphIso`. -/
noncomputable abbrev mirrorBlackTaitGraphIso (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :=
  KnotTheory.TaitGraph.Oriented.mirrorBlackTaitGraphIso D hAlt

/-- Compatibility alias for `KnotTheory.TaitGraph.Oriented.mirrorWhiteTaitGraphIso`. -/
noncomputable abbrev mirrorWhiteTaitGraphIso (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :=
  KnotTheory.TaitGraph.Oriented.mirrorWhiteTaitGraphIso D hAlt

/-- Compatibility alias for `KnotTheory.TaitGraph.Oriented.reverseBlackTaitGraphIso`. -/
noncomputable abbrev reverseBlackTaitGraphIso (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :=
  KnotTheory.TaitGraph.Oriented.reverseBlackTaitGraphIso D hAlt

/-- Compatibility alias for `KnotTheory.TaitGraph.Oriented.reverseWhiteTaitGraphIso`. -/
noncomputable abbrev reverseWhiteTaitGraphIso (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :=
  KnotTheory.TaitGraph.Oriented.reverseWhiteTaitGraphIso D hAlt

/-- Compatibility alias for `KnotTheory.TaitGraph.Oriented.relabelBlackTaitGraphIso`. -/
noncomputable abbrev relabelBlackTaitGraphIso (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :=
  KnotTheory.TaitGraph.Oriented.relabelBlackTaitGraphIso D hAlt half cross

/-- Compatibility alias for `KnotTheory.TaitGraph.Oriented.relabelWhiteTaitGraphIso`. -/
noncomputable abbrev relabelWhiteTaitGraphIso (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :=
  KnotTheory.TaitGraph.Oriented.relabelWhiteTaitGraphIso D hAlt half cross

/-- Compatibility alias for `KnotTheory.TaitGraph.Oriented.rotateCrossingBlackTaitGraphIso`. -/
noncomputable abbrev rotateCrossingBlackTaitGraphIso (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) (j : Fin n) :=
  KnotTheory.TaitGraph.Oriented.rotateCrossingBlackTaitGraphIso D hAlt j

/-- Compatibility alias for `KnotTheory.TaitGraph.Oriented.rotateCrossingWhiteTaitGraphIso`. -/
noncomputable abbrev rotateCrossingWhiteTaitGraphIso (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) (j : Fin n) :=
  KnotTheory.TaitGraph.Oriented.rotateCrossingWhiteTaitGraphIso D hAlt j

theorem coe_mirrorBlackTaitGraphIso (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    (D.mirrorBlackTaitGraphIso hAlt :
      D.toPDCode.BlackFace hAlt →
        D.mirror.toPDCode.WhiteFace
          (by rw [D.mirror_toPDCode, PDCode.isAlternating_mirror_iff]; exact hAlt)) =
      D.mirrorBlackToWhiteEquiv hAlt :=
  KnotTheory.TaitGraph.Oriented.coe_mirrorBlackTaitGraphIso D hAlt

theorem coe_mirrorWhiteTaitGraphIso (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    (D.mirrorWhiteTaitGraphIso hAlt :
      D.toPDCode.WhiteFace hAlt →
        D.mirror.toPDCode.BlackFace
          (by rw [D.mirror_toPDCode, PDCode.isAlternating_mirror_iff]; exact hAlt)) =
      D.mirrorWhiteToBlackEquiv hAlt :=
  KnotTheory.TaitGraph.Oriented.coe_mirrorWhiteTaitGraphIso D hAlt

theorem coe_reverseBlackTaitGraphIso (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    (D.reverseBlackTaitGraphIso hAlt :
      D.toPDCode.BlackFace hAlt →
        D.reverse.toPDCode.BlackFace (by rw [D.reverse_toPDCode]; exact hAlt)) =
      D.reverseBlackFaceEquiv hAlt :=
  KnotTheory.TaitGraph.Oriented.coe_reverseBlackTaitGraphIso D hAlt

theorem coe_reverseWhiteTaitGraphIso (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    (D.reverseWhiteTaitGraphIso hAlt :
      D.toPDCode.WhiteFace hAlt →
        D.reverse.toPDCode.WhiteFace (by rw [D.reverse_toPDCode]; exact hAlt)) =
      D.reverseWhiteFaceEquiv hAlt :=
  KnotTheory.TaitGraph.Oriented.coe_reverseWhiteTaitGraphIso D hAlt

theorem coe_relabelBlackTaitGraphIso (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    (D.relabelBlackTaitGraphIso hAlt half cross :
      D.toPDCode.BlackFace hAlt →
        (D.relabel half cross).toPDCode.BlackFace
          (by rw [D.relabel_toPDCode, PDCode.isAlternating_relabel_iff]; exact hAlt)) =
      D.relabelBlackFaceEquiv hAlt half cross :=
  KnotTheory.TaitGraph.Oriented.coe_relabelBlackTaitGraphIso D hAlt half cross

theorem coe_relabelWhiteTaitGraphIso (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    (D.relabelWhiteTaitGraphIso hAlt half cross :
      D.toPDCode.WhiteFace hAlt →
        (D.relabel half cross).toPDCode.WhiteFace
          (by rw [D.relabel_toPDCode, PDCode.isAlternating_relabel_iff]; exact hAlt)) =
      D.relabelWhiteFaceEquiv hAlt half cross :=
  KnotTheory.TaitGraph.Oriented.coe_relabelWhiteTaitGraphIso D hAlt half cross

theorem coe_rotateCrossingBlackTaitGraphIso (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) (j : Fin n) :
    (D.rotateCrossingBlackTaitGraphIso hAlt j :
      D.toPDCode.BlackFace hAlt →
        (D.rotateCrossing j).toPDCode.BlackFace
          (by rw [D.toPDCode_rotateCrossing,
            PDCode.isAlternating_rotateCrossing_iff]; exact hAlt)) =
      D.rotateCrossingBlackFaceEquiv hAlt j :=
  KnotTheory.TaitGraph.Oriented.coe_rotateCrossingBlackTaitGraphIso D hAlt j

theorem coe_rotateCrossingWhiteTaitGraphIso (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) (j : Fin n) :
    (D.rotateCrossingWhiteTaitGraphIso hAlt j :
      D.toPDCode.WhiteFace hAlt →
        (D.rotateCrossing j).toPDCode.WhiteFace
          (by rw [D.toPDCode_rotateCrossing,
            PDCode.isAlternating_rotateCrossing_iff]; exact hAlt)) =
      D.rotateCrossingWhiteFaceEquiv hAlt j :=
  KnotTheory.TaitGraph.Oriented.coe_rotateCrossingWhiteTaitGraphIso D hAlt j

theorem submatrix_mirror_whiteWeightedAdjMatrix (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    (D.mirror.whiteWeightedAdjMatrix
          (by rw [D.mirror_toPDCode, PDCode.isAlternating_mirror_iff]; exact hAlt)).submatrix
        (D.mirrorBlackToWhiteEquiv hAlt) (D.mirrorBlackToWhiteEquiv hAlt) =
      (D.blackWeightedAdjMatrix hAlt).map (MvPolynomial.rename (Equiv.swap 0 1)) :=
  KnotTheory.TaitGraph.Oriented.submatrix_mirror_whiteWeightedAdjMatrix D hAlt

theorem submatrix_mirror_blackWeightedAdjMatrix (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    (D.mirror.blackWeightedAdjMatrix
          (by rw [D.mirror_toPDCode, PDCode.isAlternating_mirror_iff]; exact hAlt)).submatrix
        (D.mirrorWhiteToBlackEquiv hAlt) (D.mirrorWhiteToBlackEquiv hAlt) =
      (D.whiteWeightedAdjMatrix hAlt).map (MvPolynomial.rename (Equiv.swap 0 1)) :=
  KnotTheory.TaitGraph.Oriented.submatrix_mirror_blackWeightedAdjMatrix D hAlt

theorem submatrix_reverse_blackWeightedAdjMatrix (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    (D.reverse.blackWeightedAdjMatrix (by rw [D.reverse_toPDCode]; exact hAlt)).submatrix
        (D.reverseBlackFaceEquiv hAlt) (D.reverseBlackFaceEquiv hAlt) =
      D.blackWeightedAdjMatrix hAlt :=
  KnotTheory.TaitGraph.Oriented.submatrix_reverse_blackWeightedAdjMatrix D hAlt

theorem submatrix_reverse_whiteWeightedAdjMatrix (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    (D.reverse.whiteWeightedAdjMatrix (by rw [D.reverse_toPDCode]; exact hAlt)).submatrix
        (D.reverseWhiteFaceEquiv hAlt) (D.reverseWhiteFaceEquiv hAlt) =
      D.whiteWeightedAdjMatrix hAlt :=
  KnotTheory.TaitGraph.Oriented.submatrix_reverse_whiteWeightedAdjMatrix D hAlt

theorem submatrix_relabel_blackWeightedAdjMatrix (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    ((D.relabel half cross).blackWeightedAdjMatrix
          (by rw [D.relabel_toPDCode, PDCode.isAlternating_relabel_iff]; exact hAlt)).submatrix
        (D.relabelBlackFaceEquiv hAlt half cross) (D.relabelBlackFaceEquiv hAlt half cross) =
      D.blackWeightedAdjMatrix hAlt :=
  KnotTheory.TaitGraph.Oriented.submatrix_relabel_blackWeightedAdjMatrix D hAlt half cross

theorem submatrix_relabel_whiteWeightedAdjMatrix (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    ((D.relabel half cross).whiteWeightedAdjMatrix
          (by rw [D.relabel_toPDCode, PDCode.isAlternating_relabel_iff]; exact hAlt)).submatrix
        (D.relabelWhiteFaceEquiv hAlt half cross) (D.relabelWhiteFaceEquiv hAlt half cross) =
      D.whiteWeightedAdjMatrix hAlt :=
  KnotTheory.TaitGraph.Oriented.submatrix_relabel_whiteWeightedAdjMatrix D hAlt half cross

theorem submatrix_rotateCrossing_blackWeightedAdjMatrix (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) (j : Fin n) :
    ((D.rotateCrossing j).blackWeightedAdjMatrix
          (by rw [D.toPDCode_rotateCrossing,
            PDCode.isAlternating_rotateCrossing_iff]; exact hAlt)).submatrix
        (D.rotateCrossingBlackFaceEquiv hAlt j) (D.rotateCrossingBlackFaceEquiv hAlt j) =
      D.blackWeightedAdjMatrix hAlt :=
  KnotTheory.TaitGraph.Oriented.submatrix_rotateCrossing_blackWeightedAdjMatrix D hAlt j

theorem submatrix_rotateCrossing_whiteWeightedAdjMatrix (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) (j : Fin n) :
    ((D.rotateCrossing j).whiteWeightedAdjMatrix
          (by rw [D.toPDCode_rotateCrossing,
            PDCode.isAlternating_rotateCrossing_iff]; exact hAlt)).submatrix
        (D.rotateCrossingWhiteFaceEquiv hAlt j) (D.rotateCrossingWhiteFaceEquiv hAlt j) =
      D.whiteWeightedAdjMatrix hAlt :=
  KnotTheory.TaitGraph.Oriented.submatrix_rotateCrossing_whiteWeightedAdjMatrix D hAlt j

end CompatShims

end TauCeti.OrientedPDCode
