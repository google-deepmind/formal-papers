module

public import PaperLib.NumericalAnalysis.Approximation.SplineProduct.CurrySchoenberg
public import Mathlib.Data.Matrix.Mul

import PaperLib.NumericalAnalysis.Approximation.BSplineCalculus
import PaperLib.NumericalAnalysis.Approximation.BSplineRiesz.Marsden
import PaperLib.NumericalAnalysis.Approximation.KnotVector
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Finset.Sort

/-!
# Mørken Product Multiplicity, Spline Product Closure, and Exact Quadrature

Develops Mørken's (1991) product knot multiplicity `BSpline.productKnotMult`, merged and union
product grids (`BSpline.mergedProductKnotVector`, `BSpline.productKnotVector`,
`BSpline.unionProductKnotVector`), spline product closure
(`BSpline.mul_mem_mergedProductSplineSpace`, `BSpline.mul_mem_productSplineSpace`,
`BSpline.mul_mem_unionProductSplineSpace`), the product representation matrix
(`BSpline.productMatrixOn`, `BSpline.splineProductMatrix`, `BSpline.unionProductMatrix`), and
exact spline-product integration (`BSpline.bsplineIntegralVector`,
`BSpline.integral_sum_mul_clampedBasisFun_mul_eq_dotProduct`).

## Main declarations

* `BSpline.productKnotMult`, `BSpline.KnotVector.RefinesGrid`, `BSpline.KnotVector.IsMergedGrid`,
  `BSpline.mergedProductKnotVector`, `BSpline.productKnotVector`,
  `BSpline.unionProductKnotVector`, `BSpline.mul_mem_mergedProductSplineSpace`,
  `BSpline.mul_mem_productSplineSpace`, `BSpline.mul_mem_unionProductSplineSpace`
* `BSpline.productMatrixOn`, `BSpline.splineProductMatrix`, `BSpline.unionProductMatrix`,
  `BSpline.bsplineIntegralVector`, `BSpline.integral_clampedBasisFun_eq_bsplineIntegralVector`,
  `BSpline.sum_mul_clampedBasisFun_mul_eq_vecMul_productMatrixOn`,
  `BSpline.integral_sum_mul_clampedBasisFun_mul_eq_dotProduct`

## References

* Antonella Falini, Carlotta Giannelli, Tadej Kanduc, Maria Lucia Sampoli, Alessandra Sestini,
  *An adaptive IGA-BEM with hierarchical B-splines based on quasi-interpolation quadrature
  schemes*, arXiv:1807.03563 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Matrix MeasureTheory Polynomial
open scoped BigOperators Matrix Polynomial

namespace BSpline

open KnotVector

private lemma poly_contDiffAt (P : ℝ[X]) (k : ℕ) (x : ℝ) :
    ContDiffAt ℝ k (fun y ↦ P.eval y) x := by
  simpa using (P.contDiff_aeval (𝕜 := ℝ) k).contDiffAt

/-! ### 3. Mørken Product Knot Multiplicity and Spline Product Closure -/

/-- Mørken (1991) product knot multiplicity formula. -/
def productKnotMult (p d μ₁ μ₂ : ℕ) : ℕ :=
  if μ₁ = 0 then (if μ₂ = 0 then 0 else μ₂ + p)
  else if μ₂ = 0 then μ₁ + d
  else max (μ₁ + d) (μ₂ + p)

theorem productKnotMult_def (p d μ₁ μ₂ : ℕ) :
    productKnotMult p d μ₁ μ₂ =
      if μ₁ = 0 then (if μ₂ = 0 then 0 else μ₂ + p)
      else if μ₂ = 0 then μ₁ + d
      else max (μ₁ + d) (μ₂ + p) := rfl

@[simp, grind =]
theorem productKnotMult_apply (p d μ₁ μ₂ : ℕ) :
    productKnotMult p d μ₁ μ₂ =
      if μ₁ = 0 then (if μ₂ = 0 then 0 else μ₂ + p)
      else if μ₂ = 0 then μ₁ + d
      else max (μ₁ + d) (μ₂ + p) := rfl

theorem productKnotMult_comm (p d μ₁ μ₂ : ℕ) :
    productKnotMult p d μ₁ μ₂ = productKnotMult d p μ₂ μ₁ := by
  simp only [productKnotMult_apply]; split_ifs <;> simp [max_comm]

theorem productKnotMult_pos {p d μ₁ μ₂ : ℕ} (h : 0 < μ₁ ∨ 0 < μ₂) :
    0 < productKnotMult p d μ₁ μ₂ := by simp only [productKnotMult_apply]; split_ifs <;> omega

theorem productKnotMult_le {p d μ₁ μ₂ : ℕ} (h₁ : μ₁ ≤ p + 1) (h₂ : μ₂ ≤ d + 1) :
    productKnotMult p d μ₁ μ₂ ≤ p + d + 1 := by
  simp only [productKnotMult_apply]; split_ifs <;> omega

theorem productKnotMult_of_pos {p d μ₁ μ₂ : ℕ} (h₁ : 0 < μ₁) (h₂ : 0 < μ₂) :
    productKnotMult p d μ₁ μ₂ = max (μ₁ + d) (μ₂ + p) := by
  simp [productKnotMult_apply, Nat.ne_of_gt h₁, Nat.ne_of_gt h₂]

theorem sub_productKnotMult_eq_min {p d μ₁ μ₂ : ℕ} (h₁ : 0 < μ₁) (h₂ : 0 < μ₂)
    (hle₁ : μ₁ ≤ p) (hle₂ : μ₂ ≤ d) :
    p + d - productKnotMult p d μ₁ μ₂ = min (p - μ₁) (d - μ₂) := by
  rw [productKnotMult_of_pos h₁ h₂]; omega

theorem add_productKnotMult_le_iff {p d μ₁ μ₂ k : ℕ} (h : 0 < μ₁ ∨ 0 < μ₂) :
    k + productKnotMult p d μ₁ μ₂ ≤ p + d ↔ (μ₁ = 0 ∨ k + μ₁ ≤ p) ∧ (μ₂ = 0 ∨ k + μ₂ ≤ d) := by
  simp only [productKnotMult_apply]; split_ifs <;> omega

namespace KnotVector

/-- Grid `ξ : Fin (M + 1) → ℝ` refines `Ξ` if `0 < M`, `ξ` is strictly increasing with the same
endpoints `Ξ.firstKnot` and `Ξ.lastKnot`, and every breakpoint of `Ξ` appears in `ξ`. -/
def RefinesGrid (Ξ : KnotVector) {M : ℕ} (ξ : Fin (M + 1) → ℝ) : Prop :=
  0 < M ∧ StrictMono ξ ∧ ξ 0 = Ξ.firstKnot ∧ ξ (Fin.last M) = Ξ.lastKnot ∧
    ∀ i : Fin (Ξ.numIntervals + 1), ∃ j : Fin (M + 1), Ξ.knot i = ξ j

theorem refinesGrid_def (Ξ : KnotVector) {M : ℕ} (ξ : Fin (M + 1) → ℝ) :
    Ξ.RefinesGrid ξ = (0 < M ∧ StrictMono ξ ∧ ξ 0 = Ξ.firstKnot ∧
      ξ (Fin.last M) = Ξ.lastKnot ∧
      ∀ i : Fin (Ξ.numIntervals + 1), ∃ j : Fin (M + 1), Ξ.knot i = ξ j) := rfl

@[grind =]
theorem refinesGrid_iff (Ξ : KnotVector) {M : ℕ} (ξ : Fin (M + 1) → ℝ) :
    Ξ.RefinesGrid ξ ↔ 0 < M ∧ StrictMono ξ ∧ ξ 0 = Ξ.firstKnot ∧
      ξ (Fin.last M) = Ξ.lastKnot ∧
      ∀ i : Fin (Ξ.numIntervals + 1), ∃ j : Fin (M + 1), Ξ.knot i = ξ j := Iff.rfl

theorem RefinesGrid.self {Ξ : KnotVector} (h : Ξ.IsAdmissible) : Ξ.RefinesGrid Ξ.knot :=
  ⟨h.numIntervals_pos, h.strictMono_knot, Ξ.firstKnot_def.symm, Ξ.lastKnot_def.symm,
    fun i ↦ ⟨i, rfl⟩⟩

/-- Grid `ξ : Fin (M + 1) → ℝ` is a merged breakpoint grid for `Ξ₁` and `Ξ₂`. -/
def IsMergedGrid (Ξ₁ Ξ₂ : KnotVector) {M : ℕ} (ξ : Fin (M + 1) → ℝ) : Prop :=
  Ξ₁.RefinesGrid ξ ∧ Ξ₂.RefinesGrid ξ ∧
    ∀ j : Fin (M + 1), (∃ i₁, Ξ₁.knot i₁ = ξ j) ∨ (∃ i₂, Ξ₂.knot i₂ = ξ j)

theorem isMergedGrid_def (Ξ₁ Ξ₂ : KnotVector) {M : ℕ} (ξ : Fin (M + 1) → ℝ) :
    IsMergedGrid Ξ₁ Ξ₂ ξ = (Ξ₁.RefinesGrid ξ ∧ Ξ₂.RefinesGrid ξ ∧
      ∀ j : Fin (M + 1), (∃ i₁, Ξ₁.knot i₁ = ξ j) ∨ (∃ i₂, Ξ₂.knot i₂ = ξ j)) := rfl

@[grind =]
theorem isMergedGrid_iff (Ξ₁ Ξ₂ : KnotVector) {M : ℕ} (ξ : Fin (M + 1) → ℝ) :
    IsMergedGrid Ξ₁ Ξ₂ ξ ↔ Ξ₁.RefinesGrid ξ ∧ Ξ₂.RefinesGrid ξ ∧
      ∀ j : Fin (M + 1), (∃ i₁, Ξ₁.knot i₁ = ξ j) ∨ (∃ i₂, Ξ₂.knot i₂ = ξ j) := Iff.rfl

theorem isMergedGrid_self_of_refinesGrid {Ξ₁ Ξ₂ : KnotVector} (h₁ : Ξ₁.IsAdmissible)
    (href : Ξ₂.RefinesGrid Ξ₁.knot) : IsMergedGrid Ξ₁ Ξ₂ Ξ₁.knot :=
  ⟨RefinesGrid.self h₁, href, fun j ↦ Or.inl ⟨j, rfl⟩⟩

end KnotVector

private lemma isPiecewisePolySpline_refine {Ξ : KnotVector} (hΞ : Ξ.IsClampedGrid)
    {M : ℕ} {ξ : Fin (M + 1) → ℝ} (href : Ξ.RefinesGrid ξ) {f : ℝ → ℝ}
    (hf : IsPiecewisePolySpline Ξ f) :
    ∃ P' : Fin M → Polynomial ℝ,
      (∀ e', (P' e').natDegree ≤ Ξ.degree) ∧
      (∀ e', ∀ x ∈ Set.Ico (ξ e'.castSucc) (ξ e'.succ), f x = (P' e').eval x) ∧
      (f (ξ (Fin.last M)) = (P' ⟨M - 1, Nat.sub_lt href.1 one_pos⟩).eval (ξ (Fin.last M))) ∧
      (∀ j : Fin (M + 1), ∀ (_hj_pos : 0 < j.val) (hj_lt : j.val < M), ∀ k,
        (Ξ.knotMultAt (ξ j) = 0 ∨ k + Ξ.knotMultAt (ξ j) ≤ Ξ.degree) →
          iteratedDeriv k (fun x ↦ (P' ⟨j.val - 1, by omega⟩).eval x) (ξ j) =
            iteratedDeriv k (fun x ↦ (P' ⟨j.val, hj_lt⟩).eval x) (ξ j)) := by
  have hadm := hΞ.isAdmissible; obtain ⟨hM_pos, hξ_mono, hξ0, hξlast, hcov⟩ := href
  obtain ⟨_, P, hdeg, hIco, hlast, hderiv⟩ := hf
  have hmid (e' : Fin M) : ((ξ e'.castSucc + ξ e'.succ) / 2) ∈ Set.Ico Ξ.firstKnot Ξ.lastKnot := by
    have hlt := hξ_mono (Fin.castSucc_lt_succ (i := e'))
    exact ⟨hξ0 ▸ (hξ_mono.monotone (Fin.zero_le e'.castSucc)).trans (by linarith),
      (by linarith : (ξ e'.castSucc + ξ e'.succ) / 2 < ξ e'.succ).trans_le
        (hξlast ▸ hξ_mono.monotone (Fin.le_last e'.succ))⟩
  classical
  let spanOf : Fin M → Fin Ξ.numIntervals := fun e' ↦
    (exists_mem_Ico_knotSpan hadm (hmid e')).choose
  have hspan_mem (e' : Fin M) : ((ξ e'.castSucc + ξ e'.succ) / 2) ∈
      Set.Ico (Ξ.knot (spanOf e').castSucc) (Ξ.knot (spanOf e').succ) :=
    (exists_mem_Ico_knotSpan hadm (hmid e')).choose_spec
  have hspan_idx (e' : Fin M) :
      Ξ.knot (spanOf e').castSucc ≤ ξ e'.castSucc ∧ ξ e'.succ ≤ Ξ.knot (spanOf e').succ := by
    have hm := hspan_mem e'; have hlt := hξ_mono (Fin.castSucc_lt_succ (i := e'))
    obtain ⟨j₁, hj₁⟩ := hcov (spanOf e').castSucc; obtain ⟨j₂, hj₂⟩ := hcov (spanOf e').succ
    have h1 : j₁ ≤ e'.castSucc := by
      by_contra hc; have hlt' : e'.castSucc.val < j₁.val := not_le.mp hc
      have hle' : e'.succ ≤ j₁ :=
        Fin.le_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ] at *; omega)
      linarith [hm.1, hj₁, hξ_mono.monotone hle']
    have h2 : e'.succ ≤ j₂ := by
      by_contra hc; have hlt' : j₂.val < e'.succ.val := not_le.mp hc
      have hle' : j₂ ≤ e'.castSucc :=
        Fin.le_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ] at *; omega)
      linarith [hm.2, hj₂, hξ_mono.monotone hle']
    exact ⟨hj₁.symm ▸ hξ_mono.monotone h1, hj₂.symm ▸ hξ_mono.monotone h2⟩
  refine ⟨fun e' ↦ P (spanOf e'), fun e' ↦ hdeg _,
    fun e' x hx ↦ hIco _ x ⟨(hspan_idx e').1.trans hx.1, hx.2.trans_le (hspan_idx e').2⟩, ?_, ?_⟩
  · let eLast' : Fin M := ⟨M - 1, Nat.sub_lt hM_pos one_pos⟩; have hm_pos := hadm.numIntervals_pos
    have he_last : spanOf eLast' = ⟨Ξ.numIntervals - 1, Nat.sub_lt hm_pos one_pos⟩ := by
      let iLast : Fin (Ξ.numIntervals + 1) := ⟨Ξ.numIntervals - 1, by omega⟩
      obtain ⟨j, hj⟩ := hcov iLast
      have hj_lt : j < Fin.last M := by
        rw [← hξ_mono.lt_iff_lt, ← hj, hξlast, lastKnot_def]
        exact hadm.strictMono_knot (by change iLast.val < Ξ.numIntervals; simp [iLast]; omega)
      have hj_le : j ≤ eLast'.castSucc := Fin.le_def.mpr (by
        have hjv : j.val < M := hj_lt; simp [eLast']; omega)
      have hmid_gt : Ξ.knot iLast < (ξ eLast'.castSucc + ξ eLast'.succ) / 2 := by
        rw [hj]; linarith [hξ_mono.monotone hj_le, hξ_mono (Fin.castSucc_lt_succ (i := eLast'))]
      have h_le : iLast.val ≤ (spanOf eLast').val := by
        have := hadm.strictMono_knot.lt_iff_lt.mp (hmid_gt.trans (hspan_mem eLast').2)
        change iLast.val < (spanOf eLast').succ.val at this; simp only [Fin.val_succ] at this; omega
      ext; dsimp only [iLast] at h_le; dsimp only; omega
    have hl_eq := hlast hm_pos
    change f (ξ (Fin.last M)) = (P (spanOf eLast')).eval (ξ (Fin.last M))
    rw [hξlast, hl_eq, he_last]
  · intro j hj_pos hj_lt k hk
    let eL' : Fin M := ⟨j.val - 1, by omega⟩; let eR' : Fin M := ⟨j.val, hj_lt⟩
    have heL_succ : eL'.succ = j := by ext; simp [eL']; omega
    have heR_cast : eR'.castSucc = j := by ext; rfl
    change iteratedDeriv k (fun x ↦ (P (spanOf eL')).eval x) (ξ j) =
      iteratedDeriv k (fun x ↦ (P (spanOf eR')).eval x) (ξ j)
    by_cases hm0 : Ξ.knotMultAt (ξ j) = 0
    · have hnot : ∀ i, Ξ.knot i ≠ ξ j := fun i heq ↦ by
        have := (knotMultAt_pos_iff hadm (ξ j)).mpr ⟨i, heq⟩; omega
      have h1_lt : ξ eR'.castSucc < ξ eR'.succ := hξ_mono (Fin.castSucc_lt_succ (i := eR'))
      have heq_span : spanOf eL' = spanOf eR' := unique_mem_Ico_knotSpan hadm
        ⟨(hspan_idx eL').1.trans (hξ_mono (heL_succ ▸ Fin.castSucc_lt_succ (i := eL'))).le,
          lt_of_le_of_ne (heL_succ ▸ (hspan_idx eL').2) (hnot _).symm⟩
        ⟨by rw [← heR_cast]; exact (hspan_idx eR').1,
          by rw [← heR_cast]; exact h1_lt.trans_le (hspan_idx eR').2⟩
      rw [heq_span]
    · have hk_le : k + Ξ.knotMultAt (ξ j) ≤ Ξ.degree := hk.resolve_left hm0
      obtain ⟨i, hi⟩ := (knotMultAt_pos_iff hadm (ξ j)).mp (Nat.pos_of_ne_zero hm0)
      have hi_pos : 0 < i.val := by
        by_contra hz
        have h0 : i = 0 := Fin.ext (by simpa using hz)
        rw [h0, ← Ξ.firstKnot_def, ← hξ0] at hi
        exact (hξ_mono (show (0 : Fin (M + 1)) < j from hj_pos)).ne hi
      have hi_lt : i.val < Ξ.numIntervals := by
        by_contra hge
        have hlast_i : i = Fin.last Ξ.numIntervals := Fin.ext (by have := i.isLt; simp; omega)
        rw [hlast_i, ← Ξ.lastKnot_def, ← hξlast] at hi
        exact (hξ_mono (show j < Fin.last M from hj_lt)).ne hi.symm
      have heL_eq : spanOf eL' = ⟨i.val - 1, by omega⟩ := by
        have hs1 : (spanOf eL').castSucc.val < i.val := hadm.strictMono_knot.lt_iff_lt.mp
          ((hspan_idx eL').1.trans_lt (hi ▸ hξ_mono (heL_succ ▸ Fin.castSucc_lt_succ (i := eL'))))
        have hs2 : i.val ≤ (spanOf eL').succ.val := hadm.strictMono_knot.le_iff_le.mp
          (hi ▸ heL_succ ▸ (hspan_idx eL').2)
        ext; simp only [Fin.val_castSucc, Fin.val_succ] at hs1 hs2; dsimp only; omega
      have heR_eq : spanOf eR' = ⟨i.val, hi_lt⟩ := by
        have hs1 : (spanOf eR').castSucc.val ≤ i.val := hadm.strictMono_knot.le_iff_le.mp (by
          rw [hi, ← heR_cast]; exact (hspan_idx eR').1)
        have hs2 : i.val < (spanOf eR').succ.val := hadm.strictMono_knot.lt_iff_lt.mp (by
          rw [hi, ← heR_cast]; exact (hξ_mono (Fin.castSucc_lt_succ (i := eR'))).trans_le
            (hspan_idx eR').2)
        ext; simp only [Fin.val_castSucc, Fin.val_succ] at hs1 hs2; dsimp only; omega
      rw [heL_eq, heR_eq, ← hi]; rw [← hi, knotMultAt_knot hadm i] at hk_le
      exact hderiv i hi_pos hi_lt k hk_le

/-- Product knot vector on an arbitrary merged breakpoint grid `ξ : Fin (M + 1) → ℝ`. -/
noncomputable def mergedProductKnotVector (Ξ₁ Ξ₂ : KnotVector) {M : ℕ}
    (ξ : Fin (M + 1) → ℝ) : KnotVector where
  numIntervals := M
  knot := ξ
  mult := fun j ↦ productKnotMult Ξ₁.degree Ξ₂.degree (Ξ₁.knotMultAt (ξ j)) (Ξ₂.knotMultAt (ξ j))
  degree := Ξ₁.degree + Ξ₂.degree

theorem mergedProductKnotVector_def (Ξ₁ Ξ₂ : KnotVector) {M : ℕ} (ξ : Fin (M + 1) → ℝ) :
    mergedProductKnotVector Ξ₁ Ξ₂ ξ = ⟨M, ξ, fun j ↦
      productKnotMult Ξ₁.degree Ξ₂.degree (Ξ₁.knotMultAt (ξ j)) (Ξ₂.knotMultAt (ξ j)),
      Ξ₁.degree + Ξ₂.degree⟩ := rfl

@[simp] theorem mergedProductKnotVector_numIntervals (Ξ₁ Ξ₂ : KnotVector) {M : ℕ}
    (ξ : Fin (M + 1) → ℝ) : (mergedProductKnotVector Ξ₁ Ξ₂ ξ).numIntervals = M := rfl

@[simp] theorem mergedProductKnotVector_knot (Ξ₁ Ξ₂ : KnotVector) {M : ℕ} (ξ : Fin (M + 1) → ℝ) :
    (mergedProductKnotVector Ξ₁ Ξ₂ ξ).knot = ξ := rfl

@[simp] theorem mergedProductKnotVector_degree (Ξ₁ Ξ₂ : KnotVector) {M : ℕ}
    (ξ : Fin (M + 1) → ℝ) :
    (mergedProductKnotVector Ξ₁ Ξ₂ ξ).degree = Ξ₁.degree + Ξ₂.degree := rfl

@[simp, grind =] theorem mergedProductKnotVector_mult (Ξ₁ Ξ₂ : KnotVector) {M : ℕ}
    (ξ : Fin (M + 1) → ℝ) (j : Fin (M + 1)) :
    (mergedProductKnotVector Ξ₁ Ξ₂ ξ).mult j =
      productKnotMult Ξ₁.degree Ξ₂.degree (Ξ₁.knotMultAt (ξ j)) (Ξ₂.knotMultAt (ξ j)) := rfl

theorem isClampedGrid_mergedProductKnotVector {Ξ₁ Ξ₂ : KnotVector} (h₁ : Ξ₁.IsClampedGrid)
    (h₂ : Ξ₂.IsClampedGrid) {M : ℕ} {ξ : Fin (M + 1) → ℝ} (hm : IsMergedGrid Ξ₁ Ξ₂ ξ) :
    (mergedProductKnotVector Ξ₁ Ξ₂ ξ).IsClampedGrid := by
  have h1a := h₁.isAdmissible; have h2a := h₂.isAdmissible
  refine ⟨⟨hm.1.1, hm.1.2.1, fun j ↦ productKnotMult_pos ?_, fun j ↦ productKnotMult_le
      (knotMultAt_le_degree_add_one h1a _) (knotMultAt_le_degree_add_one h2a _)⟩, ?_, ?_⟩
  · rcases hm.2.2 j with ⟨i₁, hi₁⟩ | ⟨i₂, hi₂⟩
    · exact Or.inl ((knotMultAt_pos_iff h1a (ξ j)).mpr ⟨i₁, hi₁⟩)
    · exact Or.inr ((knotMultAt_pos_iff h2a (ξ j)).mpr ⟨i₂, hi₂⟩)
  · change productKnotMult Ξ₁.degree Ξ₂.degree (Ξ₁.knotMultAt (ξ 0)) (Ξ₂.knotMultAt (ξ 0)) =
      Ξ₁.degree + Ξ₂.degree + 1
    rw [hm.1.2.2.1, Ξ₁.firstKnot_def, knotMultAt_knot h1a 0, h₁.mult_zero,
      ← Ξ₁.firstKnot_def, ← hm.1.2.2.1, hm.2.1.2.2.1, Ξ₂.firstKnot_def, knotMultAt_knot h2a 0,
      h₂.mult_zero, productKnotMult_of_pos (Nat.succ_pos _) (Nat.succ_pos _)]; omega
  · change productKnotMult Ξ₁.degree Ξ₂.degree (Ξ₁.knotMultAt (ξ (Fin.last M)))
      (Ξ₂.knotMultAt (ξ (Fin.last M))) = Ξ₁.degree + Ξ₂.degree + 1
    rw [hm.1.2.2.2.1, Ξ₁.lastKnot_def, knotMultAt_knot h1a (Fin.last Ξ₁.numIntervals), h₁.mult_last,
      ← Ξ₁.lastKnot_def, ← hm.1.2.2.2.1, hm.2.1.2.2.2.1, Ξ₂.lastKnot_def,
      knotMultAt_knot h2a (Fin.last Ξ₂.numIntervals), h₂.mult_last,
      productKnotMult_of_pos (Nat.succ_pos _) (Nat.succ_pos _)]; omega

/-- **Mørken's Spline Product Closure Theorem** on any merged breakpoint grid `ξ`. -/
theorem mul_mem_mergedProductSplineSpace {Ξ₁ Ξ₂ : KnotVector} (h₁ : Ξ₁.IsClampedGrid)
    (h₂ : Ξ₂.IsClampedGrid) {M : ℕ} {ξ : Fin (M + 1) → ℝ} (hm : IsMergedGrid Ξ₁ Ξ₂ ξ)
    {f g : ℝ → ℝ} (hf : f ∈ splineSpace Ξ₁) (hg : g ∈ splineSpace Ξ₂) :
    (fun x ↦ f x * g x) ∈ splineSpace (mergedProductKnotVector Ξ₁ Ξ₂ ξ) := by
  have hprod := isClampedGrid_mergedProductKnotVector h₁ h₂ hm
  rw [mem_splineSpace_iff_isPiecewisePolySpline hprod]
  have hf_pp := (mem_splineSpace_iff_isPiecewisePolySpline h₁ f).mp hf
  have hg_pp := (mem_splineSpace_iff_isPiecewisePolySpline h₂ g).mp hg
  obtain ⟨P₁, hdeg₁, hIco₁, hlast₁, hderiv₁⟩ := isPiecewisePolySpline_refine h₁ hm.1 hf_pp
  obtain ⟨P₂, hdeg₂, hIco₂, hlast₂, hderiv₂⟩ := isPiecewisePolySpline_refine h₂ hm.2.1 hg_pp
  have hfirst_eq : (mergedProductKnotVector Ξ₁ Ξ₂ ξ).firstKnot = Ξ₁.firstKnot := hm.1.2.2.1
  have hlast_eq : (mergedProductKnotVector Ξ₁ Ξ₂ ξ).lastKnot = Ξ₁.lastKnot := hm.1.2.2.2.1
  have hpar : (mergedProductKnotVector Ξ₁ Ξ₂ ξ).paramInterval = Ξ₁.paramInterval := by
    rw [paramInterval_def, paramInterval_def, hfirst_eq, hlast_eq]
  refine ⟨fun x hx ↦ by rw [hpar] at hx; dsimp only; rw [hf_pp.1 x hx, zero_mul],
    fun e ↦ P₁ e * P₂ e,
    fun e ↦ Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hdeg₁ e) (hdeg₂ e)),
    fun e x hx ↦ by
      simp only [mergedProductKnotVector_knot] at hx
      dsimp only; rw [hIco₁ e x hx, hIco₂ e x hx, Polynomial.eval_mul],
    fun _ ↦ by
      have hl : (mergedProductKnotVector Ξ₁ Ξ₂ ξ).lastKnot = ξ (Fin.last M) := rfl
      dsimp only [mergedProductKnotVector_numIntervals]
      rw [hl, hlast₁, hlast₂, Polynomial.eval_mul],
    fun j hj_pos hj_lt k hk ↦ ?_⟩
  simp only [mergedProductKnotVector_knot, mergedProductKnotVector_degree] at hk ⊢
  have hmult_pos : 0 < Ξ₁.knotMultAt (ξ j) ∨ 0 < Ξ₂.knotMultAt (ξ j) := by
    rcases hm.2.2 j with ⟨i₁, hi₁⟩ | ⟨i₂, hi₂⟩
    · exact Or.inl ((knotMultAt_pos_iff h₁.isAdmissible (ξ j)).mpr ⟨i₁, hi₁⟩)
    · exact Or.inr ((knotMultAt_pos_iff h₂.isAdmissible (ξ j)).mpr ⟨i₂, hi₂⟩)
  obtain ⟨hk₁, hk₂⟩ := (add_productKnotMult_le_iff hmult_pos).mp hk
  have hjr : j.val < M := hj_lt
  have hjl : j.val - 1 < M := by omega
  simp_rw [Polynomial.eval_mul]
  change iteratedDeriv k ((fun x ↦ (P₁ ⟨j.val - 1, hjl⟩).eval x) *
      (fun x ↦ (P₂ ⟨j.val - 1, hjl⟩).eval x)) (ξ j) =
    iteratedDeriv k ((fun x ↦ (P₁ ⟨j.val, hjr⟩).eval x) *
      (fun x ↦ (P₂ ⟨j.val, hjr⟩).eval x)) (ξ j)
  rw [iteratedDeriv_mul (poly_contDiffAt _ k _) (poly_contDiffAt _ k _),
    iteratedDeriv_mul (poly_contDiffAt _ k _) (poly_contDiffAt _ k _)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have h1 := hderiv₁ j hj_pos hjr r (hk₁.imp id fun hle ↦ by omega)
  have h2 := hderiv₂ j hj_pos hjr (k - r) (hk₂.imp id fun hle ↦ by omega)
  rw [h1, h2]

/-- Product knot vector on `Ξ₁.knot`. -/
noncomputable def productKnotVector (Ξ₁ Ξ₂ : KnotVector) : KnotVector where
  numIntervals := Ξ₁.numIntervals
  knot := Ξ₁.knot
  mult := fun i ↦ productKnotMult Ξ₁.degree Ξ₂.degree (Ξ₁.mult i) (Ξ₂.knotMultAt (Ξ₁.knot i))
  degree := Ξ₁.degree + Ξ₂.degree

theorem productKnotVector_def (Ξ₁ Ξ₂ : KnotVector) :
    productKnotVector Ξ₁ Ξ₂ = ⟨Ξ₁.numIntervals, Ξ₁.knot, fun i ↦
      productKnotMult Ξ₁.degree Ξ₂.degree (Ξ₁.mult i) (Ξ₂.knotMultAt (Ξ₁.knot i)),
      Ξ₁.degree + Ξ₂.degree⟩ := rfl

@[simp] theorem productKnotVector_numIntervals (Ξ₁ Ξ₂ : KnotVector) :
    (productKnotVector Ξ₁ Ξ₂).numIntervals = Ξ₁.numIntervals := rfl

@[simp] theorem productKnotVector_knot (Ξ₁ Ξ₂ : KnotVector) :
    (productKnotVector Ξ₁ Ξ₂).knot = Ξ₁.knot := rfl

@[simp] theorem productKnotVector_degree (Ξ₁ Ξ₂ : KnotVector) :
    (productKnotVector Ξ₁ Ξ₂).degree = Ξ₁.degree + Ξ₂.degree := rfl

@[simp, grind =] theorem productKnotVector_mult (Ξ₁ Ξ₂ : KnotVector)
    (i : Fin (Ξ₁.numIntervals + 1)) :
    (productKnotVector Ξ₁ Ξ₂).mult i =
      productKnotMult Ξ₁.degree Ξ₂.degree (Ξ₁.mult i) (Ξ₂.knotMultAt (Ξ₁.knot i)) := rfl

theorem productKnotVector_eq_mergedProductKnotVector {Ξ₁ Ξ₂ : KnotVector} (h₁ : Ξ₁.IsAdmissible) :
    productKnotVector Ξ₁ Ξ₂ = mergedProductKnotVector Ξ₁ Ξ₂ Ξ₁.knot := by
  simp [productKnotVector_def, mergedProductKnotVector_def, knotMultAt_knot h₁]

theorem productKnotVector_mult_of_eq_knot {Ξ₁ Ξ₂ : KnotVector} (h₂ : Ξ₂.IsAdmissible)
    (hnum : Ξ₁.numIntervals = Ξ₂.numIntervals)
    (hknot : ∀ i : Fin (Ξ₁.numIntervals + 1), Ξ₁.knot i = Ξ₂.knot (i.cast (by omega)))
    (i : Fin (Ξ₁.numIntervals + 1)) :
    (productKnotVector Ξ₁ Ξ₂).mult i =
      productKnotMult Ξ₁.degree Ξ₂.degree (Ξ₁.mult i) (Ξ₂.mult (i.cast (by omega))) := by
  rw [productKnotVector_mult, hknot i, knotMultAt_knot h₂]

theorem isClampedGrid_productKnotVector {Ξ₁ Ξ₂ : KnotVector} (h₁ : Ξ₁.IsClampedGrid)
    (h₂ : Ξ₂.IsClampedGrid) (href : Ξ₂.RefinesGrid Ξ₁.knot) :
    (productKnotVector Ξ₁ Ξ₂).IsClampedGrid := by
  rw [productKnotVector_eq_mergedProductKnotVector h₁.isAdmissible]
  exact isClampedGrid_mergedProductKnotVector h₁ h₂
    (isMergedGrid_self_of_refinesGrid h₁.isAdmissible href)

/-- **Mørken's Spline Product Closure Theorem** for `productKnotVector Ξ₁ Ξ₂`. -/
theorem mul_mem_productSplineSpace {Ξ₁ Ξ₂ : KnotVector} (h₁ : Ξ₁.IsClampedGrid)
    (h₂ : Ξ₂.IsClampedGrid) (href : Ξ₂.RefinesGrid Ξ₁.knot)
    {f g : ℝ → ℝ} (hf : f ∈ splineSpace Ξ₁) (hg : g ∈ splineSpace Ξ₂) :
    (fun x ↦ f x * g x) ∈ splineSpace (productKnotVector Ξ₁ Ξ₂) := by
  rw [productKnotVector_eq_mergedProductKnotVector h₁.isAdmissible]
  exact mul_mem_mergedProductSplineSpace h₁ h₂
    (isMergedGrid_self_of_refinesGrid h₁.isAdmissible href) hf hg

theorem mul_mem_productSplineSpace_of_eq_knot {Ξ₁ Ξ₂ : KnotVector} (h₁ : Ξ₁.IsClampedGrid)
    (h₂ : Ξ₂.IsClampedGrid) (hnum : Ξ₁.numIntervals = Ξ₂.numIntervals)
    (hknot : ∀ i : Fin (Ξ₁.numIntervals + 1), Ξ₁.knot i = Ξ₂.knot (i.cast (by omega)))
    {f g : ℝ → ℝ} (hf : f ∈ splineSpace Ξ₁) (hg : g ∈ splineSpace Ξ₂) :
    (fun x ↦ f x * g x) ∈ splineSpace (productKnotVector Ξ₁ Ξ₂) :=
  mul_mem_productSplineSpace h₁ h₂
    ⟨h₁.isAdmissible.numIntervals_pos, h₁.isAdmissible.strictMono_knot,
      by rw [hknot 0, firstKnot_def]; rfl,
      by rw [hknot (Fin.last Ξ₁.numIntervals), lastKnot_def]; congr 1; ext; simp,
      fun i ↦ ⟨i.cast (by omega), by rw [hknot]; rfl⟩⟩ hf hg

/-- Sorted finset union of breakpoints of `Ξ₁` and `Ξ₂`. -/
noncomputable def unionGridFinset (Ξ₁ Ξ₂ : KnotVector) : Finset ℝ :=
  (Finset.univ.image Ξ₁.knot) ∪ (Finset.univ.image Ξ₂.knot)

/-- Canonical union product knot vector on the sorted union of breakpoints of `Ξ₁` and `Ξ₂`. -/
noncomputable def unionProductKnotVector (Ξ₁ Ξ₂ : KnotVector) : KnotVector :=
  let S := unionGridFinset Ξ₁ Ξ₂
  if _hS : 2 ≤ S.card then
    mergedProductKnotVector Ξ₁ Ξ₂ (S.orderEmbOfFin (by omega : S.card = (S.card - 1) + 1))
  else productKnotVector Ξ₁ Ξ₂

theorem isMergedGrid_unionProductKnotVector {Ξ₁ Ξ₂ : KnotVector} (h₁ : Ξ₁.IsClampedGrid)
    (h₂ : Ξ₂.IsClampedGrid) (hfirst : Ξ₁.firstKnot = Ξ₂.firstKnot)
    (hlast : Ξ₁.lastKnot = Ξ₂.lastKnot) :
    let S := unionGridFinset Ξ₁ Ξ₂
    ∃ _hS : 2 ≤ S.card,
      IsMergedGrid Ξ₁ Ξ₂ (S.orderEmbOfFin (by omega : S.card = (S.card - 1) + 1)) := by
  classical
  let S := unionGridFinset Ξ₁ Ξ₂
  have hf_mem : Ξ₁.firstKnot ∈ S := Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, Ξ₁.firstKnot_def.symm⟩)
  have hl_mem : Ξ₁.lastKnot ∈ S := Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨Fin.last Ξ₁.numIntervals, Finset.mem_univ _, Ξ₁.lastKnot_def.symm⟩)
  have hcard : 2 ≤ S.card := (Finset.card_pair h₁.firstKnot_lt_lastKnot.ne).symm.trans_le
    (Finset.card_le_card fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption)
  refine ⟨hcard, ?_⟩
  let M := S.card - 1; have hEq : S.card = M + 1 := by omega
  let ξ := S.orderEmbOfFin hEq; have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hmin : S.min' hS_ne = Ξ₁.firstKnot := le_antisymm (Finset.min'_le S _ hf_mem)
    (Finset.le_min' S hS_ne Ξ₁.firstKnot fun x hx ↦ by
      simp only [S, unionGridFinset, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and] at hx
      rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [firstKnot_def]; exact h₁.isAdmissible.strictMono_knot.monotone (Fin.zero_le i)
      · rw [hfirst, firstKnot_def]; exact h₂.isAdmissible.strictMono_knot.monotone (Fin.zero_le i))
  have hmax : S.max' hS_ne = Ξ₁.lastKnot := le_antisymm
    (Finset.max'_le S hS_ne Ξ₁.lastKnot fun x hx ↦ by
      simp only [S, unionGridFinset, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and] at hx
      rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [lastKnot_def]; exact h₁.isAdmissible.strictMono_knot.monotone (Fin.le_last i)
      · rw [hlast, lastKnot_def]; exact h₂.isAdmissible.strictMono_knot.monotone (Fin.le_last i))
    (Finset.le_max' S _ hl_mem)
  have hξ0 : ξ 0 = Ξ₁.firstKnot := by
    have hz : (0 : Fin (M + 1)) = ⟨0, Nat.succ_pos M⟩ := rfl
    rw [hz]; exact (Finset.orderEmbOfFin_zero hEq (Nat.succ_pos M)).trans hmin
  have hξlast : ξ (Fin.last M) = Ξ₁.lastKnot := by
    have hl : Fin.last M = ⟨(M + 1) - 1, Nat.sub_lt (Nat.succ_pos M) one_pos⟩ := by
      ext; simp [Fin.last]
    rw [hl]; exact (Finset.orderEmbOfFin_last hEq (Nat.succ_pos M)).trans hmax
  have hcov₁ (i : Fin (Ξ₁.numIntervals + 1)) : ∃ j : Fin (M + 1), Ξ₁.knot i = ξ j := by
    have hmem : Ξ₁.knot i ∈ (S : Set ℝ) := Finset.mem_coe.mpr (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    rw [← Finset.range_orderEmbOfFin S hEq] at hmem
    obtain ⟨j, hj⟩ := Set.mem_range.mp hmem; exact ⟨j, hj.symm⟩
  have hcov₂ (i : Fin (Ξ₂.numIntervals + 1)) : ∃ j : Fin (M + 1), Ξ₂.knot i = ξ j := by
    have hmem : Ξ₂.knot i ∈ (S : Set ℝ) := Finset.mem_coe.mpr (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    rw [← Finset.range_orderEmbOfFin S hEq] at hmem
    obtain ⟨j, hj⟩ := Set.mem_range.mp hmem; exact ⟨j, hj.symm⟩
  have hM_pos : 0 < M := by dsimp [M]; omega
  refine ⟨⟨hM_pos, (S.orderEmbOfFin hEq).strictMono, hξ0, hξlast, hcov₁⟩,
    ⟨hM_pos, (S.orderEmbOfFin hEq).strictMono, hξ0.trans hfirst, hξlast.trans hlast, hcov₂⟩,
    fun j ↦ ?_⟩
  have hmem : (S.orderEmbOfFin hEq) j ∈ S := Finset.orderEmbOfFin_mem S hEq j
  dsimp only [S, unionGridFinset] at hmem
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hmem
  rcases hmem with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact Or.inl ⟨i, hi⟩
  · exact Or.inr ⟨i, hi⟩

theorem isClampedGrid_unionProductKnotVector {Ξ₁ Ξ₂ : KnotVector} (h₁ : Ξ₁.IsClampedGrid)
    (h₂ : Ξ₂.IsClampedGrid) (hfirst : Ξ₁.firstKnot = Ξ₂.firstKnot)
    (hlast : Ξ₁.lastKnot = Ξ₂.lastKnot) : (unionProductKnotVector Ξ₁ Ξ₂).IsClampedGrid := by
  obtain ⟨hS, hm⟩ := isMergedGrid_unionProductKnotVector h₁ h₂ hfirst hlast
  rw [unionProductKnotVector, dite_eq_left hS]; exact isClampedGrid_mergedProductKnotVector h₁ h₂ hm

/-- **General Mørken Spline Product Closure Theorem** on `unionProductKnotVector Ξ₁ Ξ₂`. -/
theorem mul_mem_unionProductSplineSpace {Ξ₁ Ξ₂ : KnotVector} (h₁ : Ξ₁.IsClampedGrid)
    (h₂ : Ξ₂.IsClampedGrid) (hfirst : Ξ₁.firstKnot = Ξ₂.firstKnot)
    (hlast : Ξ₁.lastKnot = Ξ₂.lastKnot) {f g : ℝ → ℝ}
    (hf : f ∈ splineSpace Ξ₁) (hg : g ∈ splineSpace Ξ₂) :
    (fun x ↦ f x * g x) ∈ splineSpace (unionProductKnotVector Ξ₁ Ξ₂) := by
  obtain ⟨hS, hm⟩ := isMergedGrid_unionProductKnotVector h₁ h₂ hfirst hlast
  rw [unionProductKnotVector, dite_eq_left hS]
  exact mul_mem_mergedProductSplineSpace h₁ h₂ hm hf hg

/-! ### 4. Product Matrix Representation `G^{(p,d)}` and Exact Integration -/

/-- Matrix representing `(clampedBasisFun Ξ₁ j) * g₀` in `splineSpace Ξ_prod`. -/
noncomputable def productMatrixOn (Ξ₁ Ξ_prod : KnotVector) (g₀ : ℝ → ℝ) :
    Matrix (Fin Ξ₁.numBasis) (Fin Ξ_prod.numBasis) ℝ := by
  classical
  exact Matrix.of fun j r ↦
    if h : ∃ _hΞ : Ξ_prod.IsClampedGrid,
        (fun x ↦ clampedBasisFun Ξ₁ j.val x * g₀ x) ∈ splineSpace Ξ_prod
    then (splineSpaceBasis h.1).repr ⟨fun x ↦ clampedBasisFun Ξ₁ j.val x * g₀ x, h.2⟩ r else 0

theorem productMatrixOn_def (Ξ₁ Ξ_prod : KnotVector) (g₀ : ℝ → ℝ) :
    productMatrixOn Ξ₁ Ξ_prod g₀ = by
      classical
      exact Matrix.of fun j r ↦
        if h : ∃ _hΞ : Ξ_prod.IsClampedGrid,
            (fun x ↦ clampedBasisFun Ξ₁ j.val x * g₀ x) ∈ splineSpace Ξ_prod
        then (splineSpaceBasis h.1).repr
          ⟨fun x ↦ clampedBasisFun Ξ₁ j.val x * g₀ x, h.2⟩ r else 0 := rfl

@[grind =]
theorem productMatrixOn_apply (Ξ₁ Ξ_prod : KnotVector) (g₀ : ℝ → ℝ)
    (j : Fin Ξ₁.numBasis) (r : Fin Ξ_prod.numBasis) :
    productMatrixOn Ξ₁ Ξ_prod g₀ j r = by
      classical
      exact if h : ∃ _hΞ : Ξ_prod.IsClampedGrid,
          (fun x ↦ clampedBasisFun Ξ₁ j.val x * g₀ x) ∈ splineSpace Ξ_prod
        then (splineSpaceBasis h.1).repr
          ⟨fun x ↦ clampedBasisFun Ξ₁ j.val x * g₀ x, h.2⟩ r else 0 := rfl

private lemma productMatrixOn_eq_repr {Ξ₁ Ξ_prod : KnotVector} (hprod : Ξ_prod.IsClampedGrid)
    {g₀ : ℝ → ℝ} {j : Fin Ξ₁.numBasis}
    (hg : (fun x ↦ clampedBasisFun Ξ₁ j.val x * g₀ x) ∈ splineSpace Ξ_prod)
    (r : Fin Ξ_prod.numBasis) :
    productMatrixOn Ξ₁ Ξ_prod g₀ j r =
      (splineSpaceBasis hprod).repr ⟨fun x ↦ clampedBasisFun Ξ₁ j.val x * g₀ x, hg⟩ r := by
  dsimp only [productMatrixOn, Matrix.of_apply]
  split_ifs with h <;> [rfl; exact absurd ⟨hprod, hg⟩ h]

/-- Product representation matrix `G^{(p, d)}` on `productKnotVector Ξ₁ Ξ₂`. -/
noncomputable def splineProductMatrix (Ξ₁ Ξ₂ : KnotVector) (g₀ : ℝ → ℝ) :
    Matrix (Fin Ξ₁.numBasis) (Fin (productKnotVector Ξ₁ Ξ₂).numBasis) ℝ :=
  productMatrixOn Ξ₁ (productKnotVector Ξ₁ Ξ₂) g₀

theorem splineProductMatrix_def (Ξ₁ Ξ₂ : KnotVector) (g₀ : ℝ → ℝ) :
    splineProductMatrix Ξ₁ Ξ₂ g₀ = productMatrixOn Ξ₁ (productKnotVector Ξ₁ Ξ₂) g₀ := rfl

theorem splineProductMatrix_apply (Ξ₁ Ξ₂ : KnotVector) (g₀ : ℝ → ℝ)
    (j : Fin Ξ₁.numBasis) (r : Fin (productKnotVector Ξ₁ Ξ₂).numBasis) :
    splineProductMatrix Ξ₁ Ξ₂ g₀ j r =
      productMatrixOn Ξ₁ (productKnotVector Ξ₁ Ξ₂) g₀ j r := rfl

/-- Product representation matrix on `unionProductKnotVector Ξ₁ Ξ₂`. -/
noncomputable def unionProductMatrix (Ξ₁ Ξ₂ : KnotVector) (g₀ : ℝ → ℝ) :
    Matrix (Fin Ξ₁.numBasis) (Fin (unionProductKnotVector Ξ₁ Ξ₂).numBasis) ℝ :=
  productMatrixOn Ξ₁ (unionProductKnotVector Ξ₁ Ξ₂) g₀

theorem unionProductMatrix_def (Ξ₁ Ξ₂ : KnotVector) (g₀ : ℝ → ℝ) :
    unionProductMatrix Ξ₁ Ξ₂ g₀ = productMatrixOn Ξ₁ (unionProductKnotVector Ξ₁ Ξ₂) g₀ := rfl

theorem unionProductMatrix_apply (Ξ₁ Ξ₂ : KnotVector) (g₀ : ℝ → ℝ)
    (j : Fin Ξ₁.numBasis) (r : Fin (unionProductKnotVector Ξ₁ Ξ₂).numBasis) :
    unionProductMatrix Ξ₁ Ξ₂ g₀ j r =
      productMatrixOn Ξ₁ (unionProductKnotVector Ξ₁ Ξ₂) g₀ j r := rfl

/-- Exact B-spline integral vector `K_r = (τ_{r + p + 1} - τ_r) / (p + 1)`. -/
noncomputable def bsplineIntegralVector (Ξ : KnotVector) (r : ℕ) : ℝ :=
  (Ξ.expandedKnot (r + Ξ.degree + 1) - Ξ.expandedKnot r) / ((Ξ.degree + 1 : ℕ) : ℝ)

theorem bsplineIntegralVector_def (Ξ : KnotVector) (r : ℕ) :
    bsplineIntegralVector Ξ r =
      (Ξ.expandedKnot (r + Ξ.degree + 1) - Ξ.expandedKnot r) / ((Ξ.degree + 1 : ℕ) : ℝ) := rfl

@[simp, grind =]
theorem bsplineIntegralVector_apply (Ξ : KnotVector) (r : ℕ) :
    bsplineIntegralVector Ξ r =
      (Ξ.expandedKnot (r + Ξ.degree + 1) - Ξ.expandedKnot r) / ((Ξ.degree + 1 : ℕ) : ℝ) := rfl

/-- Exact Marsden–Hermite–Genocchi integral of `clampedBasisFun Ξ r.val` over `[a, b]`. -/
theorem integral_clampedBasisFun_eq_bsplineIntegralVector {Ξ : KnotVector} (h : Ξ.IsClampedGrid)
    (r : Fin Ξ.numBasis) :
    ∫ x in Ξ.firstKnot..Ξ.lastKnot, clampedBasisFun Ξ r.val x = bsplineIntegralVector Ξ r.val := by
  have hN := h.numBasis_pos; have hdeg := h.degree_add_one_le_numBasis
  have hleft : Ξ.expandedKnot Ξ.degree = Ξ.firstKnot := h.expandedKnot_eq_firstKnot_of_le le_rfl
  have hright : Ξ.expandedKnot ((Ξ.numBasis - 1) + 1) = Ξ.lastKnot :=
    h.expandedKnot_eq_lastKnot_of_ge (by omega)
  rw [← hleft, ← hright]
  exact integral_clampedBasis_eq (Ξ.expandedKnot_monotone h.isAdmissible) (by omega) (by omega)
    (fun j hj ↦ (h.expandedKnot_eq_firstKnot_of_le hj).trans hleft.symm)
    (fun j hj _ ↦ (h.expandedKnot_eq_lastKnot_of_ge (by omega)).trans hright.symm)

theorem intervalIntegrable_clampedBasisFun {Ξ : KnotVector} (h : Ξ.IsClampedGrid)
    (r : Fin Ξ.numBasis) :
    IntervalIntegrable (clampedBasisFun Ξ r.val) volume Ξ.firstKnot Ξ.lastKnot := by
  have hi := intervalIntegrable_basis (Ξ.expandedKnot_monotone h.isAdmissible) Ξ.degree r.val
    Ξ.firstKnot Ξ.lastKnot
  have hN := h.numBasis_pos
  have hlast : Ξ.expandedKnot ((Ξ.numBasis - 1) + 1) = Ξ.lastKnot :=
    h.expandedKnot_eq_lastKnot_of_ge (by omega)
  have hae : basis Ξ.expandedKnot Ξ.degree r.val =ᵐ[volume] clampedBasisFun Ξ r.val := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
    refine MeasureTheory.measure_mono_null (fun x hx ↦ by_contra fun hne ↦ hx (by
      rw [clampedBasisFun_apply, clampedBasis_eq_basis_of_ne _ _ _ _ (hlast.symm ▸ hne)]))
      (MeasureTheory.measure_singleton Ξ.lastKnot)
  exact hi.congr_ae hae.restrict

/-- Bilinear product matrix expansion on a target clamped grid `Ξ_prod`. -/
theorem sum_mul_clampedBasisFun_mul_eq_vecMul_productMatrixOn {Ξ₁ Ξ_prod : KnotVector}
    (hprod : Ξ_prod.IsClampedGrid) {g₀ : ℝ → ℝ}
    (hg₀ : ∀ j : Fin Ξ₁.numBasis, (fun x ↦ clampedBasisFun Ξ₁ j.val x * g₀ x) ∈ splineSpace Ξ_prod)
    (lam : Fin Ξ₁.numBasis → ℝ) (x : ℝ) :
    (∑ j : Fin Ξ₁.numBasis, lam j * clampedBasisFun Ξ₁ j.val x * g₀ x) =
      ∑ r : Fin Ξ_prod.numBasis,
        (lam ᵥ* productMatrixOn Ξ₁ Ξ_prod g₀) r * clampedBasisFun Ξ_prod r.val x := by
  have hexp (j : Fin Ξ₁.numBasis) : clampedBasisFun Ξ₁ j.val x * g₀ x =
      ∑ r : Fin Ξ_prod.numBasis,
        productMatrixOn Ξ₁ Ξ_prod g₀ j r * clampedBasisFun Ξ_prod r.val x :=
    (eq_sum_splineSpaceBasis_repr hprod (hg₀ j) x).trans (Finset.sum_congr rfl fun r _ ↦ by
      rw [productMatrixOn_eq_repr hprod (hg₀ j) r])
  calc ∑ j : Fin Ξ₁.numBasis, lam j * clampedBasisFun Ξ₁ j.val x * g₀ x
      = ∑ j : Fin Ξ₁.numBasis, lam j * ∑ r : Fin Ξ_prod.numBasis,
          productMatrixOn Ξ₁ Ξ_prod g₀ j r * clampedBasisFun Ξ_prod r.val x :=
          Finset.sum_congr rfl fun j _ ↦ by rw [← hexp j]; ring
    _ = ∑ j : Fin Ξ₁.numBasis, ∑ r : Fin Ξ_prod.numBasis,
          (lam j * productMatrixOn Ξ₁ Ξ_prod g₀ j r) * clampedBasisFun Ξ_prod r.val x :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    _ = ∑ r : Fin Ξ_prod.numBasis, ∑ j : Fin Ξ₁.numBasis,
          (lam j * productMatrixOn Ξ₁ Ξ_prod g₀ j r) * clampedBasisFun Ξ_prod r.val x :=
          Finset.sum_comm
    _ = ∑ r : Fin Ξ_prod.numBasis,
          (lam ᵥ* productMatrixOn Ξ₁ Ξ_prod g₀) r * clampedBasisFun Ξ_prod r.val x :=
          Finset.sum_congr rfl fun r _ ↦ by
            rw [← Finset.sum_mul, Matrix.vecMul_eq_sum]; simp [Finset.sum_apply]

/-- Uniqueness of `productMatrixOn` characterized by basis expansion. -/
theorem productMatrixOn_eq_of_eq {Ξ₁ Ξ_prod : KnotVector} (hprod : Ξ_prod.IsClampedGrid)
    {g₀ : ℝ → ℝ} (G : Matrix (Fin Ξ₁.numBasis) (Fin Ξ_prod.numBasis) ℝ)
    (hG : ∀ (j : Fin Ξ₁.numBasis) (x : ℝ),
      clampedBasisFun Ξ₁ j.val x * g₀ x =
        ∑ r : Fin Ξ_prod.numBasis, G j r * clampedBasisFun Ξ_prod r.val x) :
    productMatrixOn Ξ₁ Ξ_prod g₀ = G := by
  ext j r
  have hj_mem : (fun x ↦ clampedBasisFun Ξ₁ j.val x * g₀ x) ∈ splineSpace Ξ_prod := by
    rw [mem_splineSpace_iff]; exact ⟨fun s ↦ G j s, funext fun x ↦ hG j x⟩
  have hdiff : ∑ s : Fin Ξ_prod.numBasis,
      (productMatrixOn Ξ₁ Ξ_prod g₀ j s - G j s) • clampedBasisFun Ξ_prod s.val = 0 := by
    ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
      Finset.sum_sub_distrib, sub_eq_zero]
    have h2 : ∑ s : Fin Ξ_prod.numBasis,
        productMatrixOn Ξ₁ Ξ_prod g₀ j s * clampedBasisFun Ξ_prod s.val x =
        clampedBasisFun Ξ₁ j.val x * g₀ x :=
      (Finset.sum_congr rfl fun s _ ↦ by
        rw [productMatrixOn_eq_repr hprod hj_mem s]).trans
          (eq_sum_splineSpaceBasis_repr hprod hj_mem x).symm
    rw [h2, hG j x]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp (linearIndependent_clampedBasisFun hprod)
    _ hdiff r)

theorem sum_mul_clampedBasisFun_mul_eq_vecMul_splineProductMatrix {Ξ₁ Ξ₂ : KnotVector}
    (h₁ : Ξ₁.IsClampedGrid) (h₂ : Ξ₂.IsClampedGrid) (href : Ξ₂.RefinesGrid Ξ₁.knot)
    {g₀ : ℝ → ℝ} (hg₀ : g₀ ∈ splineSpace Ξ₂) (lam : Fin Ξ₁.numBasis → ℝ) (x : ℝ) :
    (∑ j : Fin Ξ₁.numBasis, lam j * clampedBasisFun Ξ₁ j.val x * g₀ x) =
      ∑ r : Fin (productKnotVector Ξ₁ Ξ₂).numBasis,
        (lam ᵥ* splineProductMatrix Ξ₁ Ξ₂ g₀) r *
          clampedBasisFun (productKnotVector Ξ₁ Ξ₂) r.val x :=
  sum_mul_clampedBasisFun_mul_eq_vecMul_productMatrixOn
    (isClampedGrid_productKnotVector h₁ h₂ href)
    (fun j ↦ mul_mem_productSplineSpace h₁ h₂ href (clampedBasisFun_mem_splineSpace Ξ₁ j) hg₀)
    lam x

/-- **Exact spline-product quadrature identity** on any target clamped grid `Ξ_prod`. -/
theorem integral_sum_mul_clampedBasisFun_mul_eq_dotProduct {Ξ₁ Ξ_prod : KnotVector}
    (hprod : Ξ_prod.IsClampedGrid) {g₀ : ℝ → ℝ}
    (hg₀ : ∀ j : Fin Ξ₁.numBasis, (fun x ↦ clampedBasisFun Ξ₁ j.val x * g₀ x) ∈ splineSpace Ξ_prod)
    (lam : Fin Ξ₁.numBasis → ℝ) :
    (∫ x in Ξ_prod.firstKnot..Ξ_prod.lastKnot,
        (∑ j : Fin Ξ₁.numBasis, lam j * clampedBasisFun Ξ₁ j.val x) * g₀ x) =
      (lam ᵥ* productMatrixOn Ξ₁ Ξ_prod g₀) ⬝ᵥ
        (fun r : Fin Ξ_prod.numBasis ↦ bsplineIntegralVector Ξ_prod r.val) := by
  have hfun : (fun x ↦ (∑ j : Fin Ξ₁.numBasis, lam j * clampedBasisFun Ξ₁ j.val x) * g₀ x) =
      fun x ↦ ∑ r : Fin Ξ_prod.numBasis,
        (lam ᵥ* productMatrixOn Ξ₁ Ξ_prod g₀) r * clampedBasisFun Ξ_prod r.val x := by
    ext x; rw [Finset.sum_mul]
    exact sum_mul_clampedBasisFun_mul_eq_vecMul_productMatrixOn hprod hg₀ lam x
  rw [hfun, intervalIntegral.integral_finsetSum fun r _ ↦
    (intervalIntegrable_clampedBasisFun hprod r).const_mul _]
  simp only [dotProduct]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [intervalIntegral.integral_const_mul,
      integral_clampedBasisFun_eq_bsplineIntegralVector hprod r]

theorem integral_sum_mul_splineProductMatrix_eq_dotProduct {Ξ₁ Ξ₂ : KnotVector}
    (h₁ : Ξ₁.IsClampedGrid) (h₂ : Ξ₂.IsClampedGrid) (href : Ξ₂.RefinesGrid Ξ₁.knot)
    {g₀ : ℝ → ℝ} (hg₀ : g₀ ∈ splineSpace Ξ₂) (lam : Fin Ξ₁.numBasis → ℝ) :
    (∫ x in Ξ₁.firstKnot..Ξ₁.lastKnot,
        (∑ j : Fin Ξ₁.numBasis, lam j * clampedBasisFun Ξ₁ j.val x) * g₀ x) =
      (lam ᵥ* splineProductMatrix Ξ₁ Ξ₂ g₀) ⬝ᵥ
        (fun r : Fin (productKnotVector Ξ₁ Ξ₂).numBasis ↦
          bsplineIntegralVector (productKnotVector Ξ₁ Ξ₂) r.val) :=
  integral_sum_mul_clampedBasisFun_mul_eq_dotProduct (isClampedGrid_productKnotVector h₁ h₂ href)
    (fun j ↦ mul_mem_productSplineSpace h₁ h₂ href (clampedBasisFun_mem_splineSpace Ξ₁ j) hg₀) lam

theorem integral_sum_mul_unionProductMatrix_eq_dotProduct {Ξ₁ Ξ₂ : KnotVector}
    (h₁ : Ξ₁.IsClampedGrid) (h₂ : Ξ₂.IsClampedGrid) (hfirst : Ξ₁.firstKnot = Ξ₂.firstKnot)
    (hlast : Ξ₁.lastKnot = Ξ₂.lastKnot) {g₀ : ℝ → ℝ} (hg₀ : g₀ ∈ splineSpace Ξ₂)
    (lam : Fin Ξ₁.numBasis → ℝ) :
    (∫ x in Ξ₁.firstKnot..Ξ₁.lastKnot,
        (∑ j : Fin Ξ₁.numBasis, lam j * clampedBasisFun Ξ₁ j.val x) * g₀ x) =
      (lam ᵥ* unionProductMatrix Ξ₁ Ξ₂ g₀) ⬝ᵥ
        (fun r : Fin (unionProductKnotVector Ξ₁ Ξ₂).numBasis ↦
          bsplineIntegralVector (unionProductKnotVector Ξ₁ Ξ₂) r.val) := by
  obtain ⟨hS, hm⟩ := isMergedGrid_unionProductKnotVector h₁ h₂ hfirst hlast
  have hprod := isClampedGrid_unionProductKnotVector h₁ h₂ hfirst hlast
  have huf : (unionProductKnotVector Ξ₁ Ξ₂).firstKnot = Ξ₁.firstKnot := by
    dsimp only [unionProductKnotVector]
    rw [dite_eq_left hS, firstKnot_def, mergedProductKnotVector_knot]; exact hm.1.2.2.1
  have hul : (unionProductKnotVector Ξ₁ Ξ₂).lastKnot = Ξ₁.lastKnot := by
    dsimp only [unionProductKnotVector]
    rw [dite_eq_left hS]; exact hm.1.2.2.2.1
  rw [← huf, ← hul]
  exact integral_sum_mul_clampedBasisFun_mul_eq_dotProduct hprod
    (fun j ↦ mul_mem_unionProductSplineSpace h₁ h₂ hfirst hlast
      (clampedBasisFun_mem_splineSpace Ξ₁ j) hg₀) lam

end BSpline
