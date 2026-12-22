module

public import PaperLib.Geometry.Lorentzian.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.Geometry.Manifold.ExtChartAt
public import TauCeti.Geometry.Manifold.ExtChartAt.ExtendTrans
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical

import PaperLib.Geometry.PseudoRiemannian.ConformalFlatness
import PaperLib.Geometry.PseudoRiemannian.ParallelRicciFlat
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.LocalPrimitive.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.LocalPrimitive.OpenCover
import TauCeti.Geometry.Manifold.Flow.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Opens
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ExteriorDerivative
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Brinkmann Coordinates for Pseudo-Riemannian Manifolds with a Parallel Null 1-Form

Local Brinkmann normal-form coordinates on smooth boundaryless pseudo-Riemannian manifolds
`(M, g)` of dimension `k + 2` admitting a parallel nowhere-vanishing null 1-form `b`, under
standard Lean axioms:

1. **Brinkmann coordinate bilinear form**: `PseudoRiemannian.brinkmannBilinForm`, symmetry,
   nondegeneracy equivalence `brinkmannBilinForm_nondegenerate_iff`, joint smoothness
   `contDiff_brinkmannBilinForm`, and positive-definiteness of `h` under Lorentzian signature
   (`sigNeg = 1`), including the manifold chart corollary.
2. **Forward theorem (`PseudoRiemannian.exists_brinkmannChart_of_parallel_null_oneForm`)**:
   local extended chart `c : M ⇀ ℝ × ℝ × (Fin k → ℝ)` onto `Metric.ball 0 r` inside `U₀` in
   which `b` reads as `du`, `h` is symmetric and nondegenerate, and `g` takes the `v`-independent
   Brinkmann normal form `-(du ⊗ dv + dv ⊗ du) + H(u, x) du² + (du ⊗ W + W ⊗ du) + h(u, x)`.
3. **Converse theorem (`PseudoRiemannian.isParallel_and_null_of_brinkmannChart`)**: any smooth
   chart in which `b` reads as `du` and `g` has `v`-independent Brinkmann form forces `b` to be
   smooth, nowhere zero, null, and parallel on `c.source`.
4. **Concrete 4D witness**: Lorentzian metric `brinkmannWitness4Metric` on `ℝ × ℝ × (Fin 2 → ℝ)`
   with `H = x₀²`, `W = 0`, `h = ⟨·, ·⟩`, and parallel null `b = du`.

## References

* Sjors Heefer, *Berwald m-Kropina spaces of arbitrary signature: Metrizability and
  Ricci-flatness*, arXiv:2407.00094 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Module Set TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

namespace PseudoRiemannian

open TauCeti.Manifold

/-! ### 1. Brinkmann Coordinate Bilinear Form and Lorentzian Positivity -/

section BrinkmannForm

/-- The Brinkmann coordinate bilinear form
`-(du ⊗ dv + dv ⊗ du) + H (du ⊗ du) + (du ⊗ W + W ⊗ du) + h` on `ℝ × ℝ × (Fin k → ℝ)`. -/
def brinkmannBilinForm {k : ℕ} (H : ℝ) (W : (Fin k → ℝ) →L[ℝ] ℝ)
    (h : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) →L[ℝ] ℝ) :
    (ℝ × ℝ × (Fin k → ℝ)) →L[ℝ] (ℝ × ℝ × (Fin k → ℝ)) →L[ℝ] ℝ :=
  let pU : (ℝ × ℝ × (Fin k → ℝ)) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin k → ℝ));
  let pV : (ℝ × ℝ × (Fin k → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (Fin k → ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin k → ℝ)));
  let pX : (ℝ × ℝ × (Fin k → ℝ)) →L[ℝ] (Fin k → ℝ) :=
    (ContinuousLinearMap.snd ℝ ℝ (Fin k → ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin k → ℝ)));
  -((pU.smulRight pV) + (pV.smulRight pU)) + H • (pU.smulRight pU) +
    ((pU.smulRight (W.comp pX)) + ((W.comp pX).smulRight pU)) + h.bilinearComp pX pX

/-- Evaluation identity for `brinkmannBilinForm`. -/
@[simp, grind =]
theorem brinkmannBilinForm_apply {k : ℕ} (H : ℝ) (W : (Fin k → ℝ) →L[ℝ] ℝ)
    (h : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) →L[ℝ] ℝ) (ξ η : ℝ × ℝ × (Fin k → ℝ)) :
    brinkmannBilinForm H W h ξ η =
      -(ξ.1 * η.2.1 + η.1 * ξ.2.1) + H * (ξ.1 * η.1) +
        (ξ.1 * W η.2.2 + η.1 * W ξ.2.2) + h ξ.2.2 η.2.2 := by
  simp only [brinkmannBilinForm, add_apply, neg_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  ring

/-- Unapplied function-valued definitional equation for `brinkmannBilinForm`. -/
theorem brinkmannBilinForm_def {k : ℕ} (H : ℝ) (W : (Fin k → ℝ) →L[ℝ] ℝ)
    (h : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) →L[ℝ] ℝ) :
    (fun ξ η : ℝ × ℝ × (Fin k → ℝ) ↦ brinkmannBilinForm H W h ξ η) =
      fun ξ η ↦ -(ξ.1 * η.2.1 + η.1 * ξ.2.1) + H * (ξ.1 * η.1) +
        (ξ.1 * W η.2.2 + η.1 * W ξ.2.2) + h ξ.2.2 η.2.2 :=
  funext fun ξ ↦ funext fun η ↦ brinkmannBilinForm_apply H W h ξ η

/-- `brinkmannBilinForm H W h` is symmetric whenever `h` is symmetric. -/
theorem brinkmannBilinForm_isSymm {k : ℕ} (H : ℝ) (W : (Fin k → ℝ) →L[ℝ] ℝ)
    {h : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) →L[ℝ] ℝ} (hh : h.toBilinForm.IsSymm) :
    (brinkmannBilinForm H W h).toBilinForm.IsSymm :=
  ⟨fun ξ η ↦ by
    simp only [ContinuousLinearMap.toBilinForm_apply, brinkmannBilinForm_apply,
      show h ξ.2.2 η.2.2 = h η.2.2 ξ.2.2 from hh.eq _ _]
    ring⟩

/-- `brinkmannBilinForm H W h` is nondegenerate iff the transverse form `h` is nondegenerate. -/
theorem brinkmannBilinForm_nondegenerate_iff {k : ℕ} (H : ℝ) (W : (Fin k → ℝ) →L[ℝ] ℝ)
    (h : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) →L[ℝ] ℝ) :
    (brinkmannBilinForm H W h).toBilinForm.Nondegenerate ↔ h.toBilinForm.Nondegenerate := by
  refine ⟨fun hnd ↦ ⟨fun x hx ↦ congrArg (fun p : ℝ × ℝ × (Fin k → ℝ) ↦ p.2.2)
      (hnd.1 (0, W x, x) fun η ↦ by simpa [ContinuousLinearMap.toBilinForm_apply] using hx η.2.2),
      fun y hy ↦ congrArg (fun p : ℝ × ℝ × (Fin k → ℝ) ↦ p.2.2)
      (hnd.2 (0, W y, y) fun ξ ↦ by simpa [ContinuousLinearMap.toBilinForm_apply] using hy ξ.2.2)⟩,
    fun hnd ↦ ⟨fun ξ hξ ↦ ?_, fun η hη ↦ ?_⟩⟩
  · have h1 : ξ.1 = 0 := by have hv := hξ (0, 1, 0); simp at hv; linarith
    have h3 : ξ.2.2 = 0 := hnd.1 _ fun y ↦ by simpa [h1] using hξ (0, 0, y)
    have h2 : ξ.2.1 = 0 := by have hu := hξ (1, 0, 0); simp [h1, h3] at hu; linarith
    exact Prod.ext h1 (Prod.ext h2 h3)
  · have h1 : η.1 = 0 := by have hv := hη (0, 1, 0); simp at hv; linarith
    have h3 : η.2.2 = 0 := hnd.2 _ fun x ↦ by simpa [h1] using hη (0, 0, x)
    have h2 : η.2.1 = 0 := by have hu := hη (1, 0, 0); simp [h1, h3] at hu; linarith
    exact Prod.ext h1 (Prod.ext h2 h3)

/-- Joint `C^∞` dependence of `brinkmannBilinForm` on `(H, W, h)`. -/
theorem contDiff_brinkmannBilinForm {k : ℕ} :
    ContDiff ℝ ∞ (fun p : ℝ × ((Fin k → ℝ) →L[ℝ] ℝ) ×
      ((Fin k → ℝ) →L[ℝ] (Fin k → ℝ) →L[ℝ] ℝ) ↦ brinkmannBilinForm p.1 p.2.1 p.2.2) := by
  let L : (ℝ × ((Fin k → ℝ) →L[ℝ] ℝ) × ((Fin k → ℝ) →L[ℝ] (Fin k → ℝ) →L[ℝ] ℝ)) →ₗ[ℝ]
      ((ℝ × ℝ × (Fin k → ℝ)) →L[ℝ] (ℝ × ℝ × (Fin k → ℝ)) →L[ℝ] ℝ) :=
    { toFun := fun p ↦ brinkmannBilinForm p.1 p.2.1 p.2.2 - brinkmannBilinForm 0 0 0
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by
        simp; ring
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by
        simp; ring }
  rw [show (fun p : ℝ × ((Fin k → ℝ) →L[ℝ] ℝ) × ((Fin k → ℝ) →L[ℝ] (Fin k → ℝ) →L[ℝ] ℝ) ↦
      brinkmannBilinForm p.1 p.2.1 p.2.2) = fun p ↦ L.toContinuousLinearMap p +
      brinkmannBilinForm 0 0 0 from funext fun p ↦ by simp [L]]
  exact L.toContinuousLinearMap.contDiff.add contDiff_const

/-- If a symmetric nondegenerate `brinkmannBilinForm H W h` has Lorentzian negative inertia
index `sigNeg = 1`, then the transverse bilinear form `h` is positive-definite on `Fin k → ℝ`. -/
theorem brinkmannBilinForm_h_posDef_of_isLorentzianMetric {k : ℕ} (H : ℝ)
    (W : (Fin k → ℝ) →L[ℝ] ℝ) (h : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) →L[ℝ] ℝ)
    (hSymm : (brinkmannBilinForm H W h).toBilinForm.IsSymm)
    (hnd : (brinkmannBilinForm H W h).toBilinForm.Nondegenerate)
    (hsig : sigNeg (brinkmannBilinForm H W h).toBilinForm.toQuadraticMap = 1) :
    ∀ y : Fin k → ℝ, y ≠ 0 → 0 < h y y := by
  let B := (brinkmannBilinForm H W h).toBilinForm
  have hh_symm : h.toBilinForm.IsSymm := ⟨fun a b ↦ by
    simpa [ContinuousLinearMap.toBilinForm_apply] using hSymm.eq (0, 0, a) (0, 0, b)⟩
  have hh_nd := (brinkmannBilinForm_nondegenerate_iff H W h).1 hnd
  let eMinus : ℝ × ℝ × (Fin k → ℝ) := (1, (H + 1) / 2, 0)
  have heMinus : B eMinus eMinus = -1 := by
    simp only [B, eMinus, ContinuousLinearMap.toBilinForm_apply, brinkmannBilinForm_apply,
      map_zero, mul_zero, add_zero]
    ring
  have hnonneg : ∀ u : Fin k → ℝ, 0 ≤ h u u := fun u ↦ by
    by_contra hu; rw [not_le] at hu
    let v : Fin 2 → ℝ × ℝ × (Fin k → ℝ) := ![eMinus, (0, W u, u)]
    have hv_orth : B.iIsOrtho v := by
      rw [LinearMap.BilinForm.iIsOrtho_def]; intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp [B, v, eMinus]
      · rw [hSymm.eq]; simp [v, eMinus]
      · exact absurd rfl hij
    have hv_neg : ∀ i : Fin 2, B (v i) (v i) < 0 := fun i ↦ by
      fin_cases i
      · change B eMinus eMinus < 0; rw [heMinus]; norm_num
      · simpa [B, v] using hu
    have hle := B.card_le_sigNeg_toQuadraticMap_of_iIsOrtho hv_orth hv_neg
    rw [Fintype.card_fin] at hle
    change 2 ≤ sigNeg (brinkmannBilinForm H W h).toBilinForm.toQuadraticMap at hle
    omega
  intro y hy
  refine lt_of_le_of_ne (hnonneg y) fun hy0 ↦ ?_
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : Fin k → ℝ, h y z₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hy (hh_nd.1 y hall)
  let z : Fin k → ℝ := (h y z₀)⁻¹ • z₀
  have hyz : h y z = 1 := by simp only [z, map_smul, smul_eq_mul, inv_mul_cancel₀ hz₀]
  have hzy : h z y = 1 := by
    have heq := hh_symm.eq y z; simp only [ContinuousLinearMap.toBilinForm_apply] at heq
    rw [← heq, hyz]
  linarith [hnonneg (z - ((h z z + 1) / 2) • y), show h (z - ((h z z + 1) / 2) • y)
    (z - ((h z z + 1) / 2) • y) = -1 by
    simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, hyz, hzy, ← hy0]; ring]

end BrinkmannForm

/-! ### Shared Manifold, Coordinate-Field, and Derivative Helpers -/

section SharedHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H₀ : Type*} [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₀ M]

private def coordVF {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : OpenPartialHomeomorph M F) (ξ : F) (y : M) : TangentSpace I y :=
  VectorField.mpullback I 𝓘(ℝ, F) c (fun _ : F ↦ ξ) y

private abbrev CotangentMk (b : (x : M) → TangentSpace I x →L[ℝ] ℝ) (y : M) :
    TauCeti.CotangentBundle I M :=
  TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)

private theorem isInvertible_mfderiv_chart_and_symm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {c : OpenPartialHomeomorph M F}
    (hc_src : ContMDiffOn I 𝓘(ℝ, F) ∞ c c.source)
    (hc_tgt : ContMDiffOn 𝓘(ℝ, F) I ∞ c.symm c.target) {y : M} (hy : y ∈ c.source) :
    (mfderiv I 𝓘(ℝ, F) c y).IsInvertible ∧
      (mfderiv 𝓘(ℝ, F) I c.symm (c y)).IsInvertible ∧
      (mfderiv I 𝓘(ℝ, F) c y).inverse = mfderiv 𝓘(ℝ, F) I c.symm (c y) := by
  have hc_d := (hc_src.contMDiffAt (c.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hcs_d := (hc_tgt.contMDiffAt (c.open_target.mem_nhds (c.map_source hy))).mdifferentiableAt
    (by simp)
  have hleft : (mfderiv 𝓘(ℝ, F) I c.symm (c y)).comp (mfderiv I 𝓘(ℝ, F) c y) =
      ContinuousLinearMap.id ℝ (TangentSpace I y) :=
    (((hcs_d.hasMFDerivAt.comp y hc_d.hasMFDerivAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (c.open_source.mem_nhds hy) fun y' hy' ↦
        (c.left_inv hy').symm)).mfderiv).symm.trans (hasMFDerivAt_id y).mfderiv
  have hc_ds : HasMFDerivAt I 𝓘(ℝ, F) c (c.symm (c y)) (mfderiv I 𝓘(ℝ, F) c y) := by
    rw [c.left_inv hy]; exact hc_d.hasMFDerivAt
  have hright : (mfderiv I 𝓘(ℝ, F) c y).comp (mfderiv 𝓘(ℝ, F) I c.symm (c y)) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, F) (c y)) :=
    (((hc_ds.comp (c y) hcs_d.hasMFDerivAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (c.open_target.mem_nhds (c.map_source hy)) fun z hz ↦
        (c.right_inv hz).symm)).mfderiv).symm.trans (hasMFDerivAt_id (c y)).mfderiv
  exact ⟨ContinuousLinearMap.IsInvertible.of_inverse hright hleft,
    ContinuousLinearMap.IsInvertible.of_inverse hleft hright,
    ContinuousLinearMap.inverse_eq hright hleft⟩

private theorem isExtendTransChart_contMDiffOn [I.Boundaryless] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {c : OpenPartialHomeomorph M F}
    (hc : c.IsExtendTransChart I ∞) :
    ContMDiffOn I 𝓘(ℝ, F) ∞ c c.source ∧ ContMDiffOn 𝓘(ℝ, F) I ∞ c.symm c.target := by
  obtain ⟨c₀, Ψ, hc₀, hΨ, hΨ', rfl⟩ := OpenPartialHomeomorph.isExtendTransChart_iff.mp hc
  exact ⟨c₀.contMDiffOn_extendTrans hc₀ hΨ.contDiffOn,
    c₀.contMDiffOn_extendTrans_symm hc₀ hΨ'.contDiffOn⟩

private theorem coordVF_props [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {c : OpenPartialHomeomorph M F}
    (hc_src : ContMDiffOn I 𝓘(ℝ, F) ∞ c c.source)
    (hc_tgt : ContMDiffOn 𝓘(ℝ, F) I ∞ c.symm c.target) :
    (∀ y ∈ c.source, ∀ ξ : F, coordVF (I := I) c ξ y = mfderiv 𝓘(ℝ, F) I c.symm (c y) ξ) ∧
    (∀ ξ : F, ContMDiffOn I I.tangent ∞
      (fun y ↦ (⟨y, coordVF (I := I) c ξ y⟩ : TangentBundle I M)) c.source) ∧
    (∀ y ∈ c.source, ∀ ξ η : F,
      mlieBracket I (coordVF (I := I) c ξ) (coordVF (I := I) c η) y = 0) := by
  have hV_const (w : F) :
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F).tangent ∞ (fun z ↦ (⟨z, w⟩ : TangentBundle 𝓘(ℝ, F) F)) :=
    (contMDiff_vectorSpace_iff_contDiff (V := fun _ : F ↦ w)).2 contDiff_const
  refine ⟨fun y hy ξ ↦ congrArg
      (fun L : TangentSpace 𝓘(ℝ, F) (c y) →L[ℝ] TangentSpace I y ↦ L ξ)
      (isInvertible_mfderiv_chart_and_symm hc_src hc_tgt hy).2.2,
    fun ξ y hy ↦ ((hV_const ξ (c y)).mpullback_vectorField_preimage
      (hc_src.contMDiffAt (c.open_source.mem_nhds hy))
      (isInvertible_mfderiv_chart_and_symm hc_src hc_tgt hy).1 (by simp)).contMDiffWithinAt,
    fun y hy ξ η ↦ ?_⟩
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold 𝓘(ℝ, F) (minSmoothness ℝ 2) F := IsManifold.of_le (n := ∞) (by simp)
  have hmp := VectorField.mpullback_mlieBracket
    (hV := (hV_const ξ (c y)).mdifferentiableAt (by simp))
    (hW := (hV_const η (c y)).mdifferentiableAt (by simp))
    (hf := hc_src.contMDiffAt (c.open_source.mem_nhds hy)) (by simp)
  have hzero : mlieBracket 𝓘(ℝ, F) (fun _ : F ↦ ξ) (fun _ : F ↦ η) = 0 := by
    ext z; exact mlieBracket_const_model_space ξ η z
  change mlieBracket I (VectorField.mpullback I 𝓘(ℝ, F) c (fun _ : F ↦ ξ))
    (VectorField.mpullback I 𝓘(ℝ, F) c (fun _ : F ↦ η)) y = 0
  rw [← hmp, hzero, VectorField.mpullback_zero]; rfl

private theorem brinkmannBilinForm_congr_of_chart [IsManifold I ∞ M] {k : ℕ}
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {c : OpenPartialHomeomorph M (ℝ × ℝ × (Fin k → ℝ))}
    (hc_src : ContMDiffOn I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) ∞ c c.source)
    (hc_tgt : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I ∞ c.symm c.target)
    {z : ℝ × ℝ × (Fin k → ℝ)} (hz : z ∈ c.target)
    {H : ℝ} {W : (Fin k → ℝ) →L[ℝ] ℝ} {h : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) →L[ℝ] ℝ}
    (hg : ∀ ξ η : ℝ × ℝ × (Fin k → ℝ),
      g (c.symm z) (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I c.symm z ξ)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I c.symm z η) = brinkmannBilinForm H W h ξ η) :
    (brinkmannBilinForm H W h).toBilinForm.IsSymm ∧
      (brinkmannBilinForm H W h).toBilinForm.Nondegenerate ∧
      QuadraticMap.Equivalent (brinkmannBilinForm H W h).toBilinForm.toQuadraticMap
        (g (c.symm z)).toBilinForm.toQuadraticMap := by
  have hinv := (isInvertible_mfderiv_chart_and_symm hc_src hc_tgt (c.map_target hz)).2.1
  rw [c.right_inv hz] at hinv
  obtain ⟨L, hL⟩ := hinv
  let e : (ℝ × ℝ × (Fin k → ℝ)) ≃L[ℝ] TangentSpace I (c.symm z) :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.trans L
  have he_app (ξ : ℝ × ℝ × (Fin k → ℝ)) :
      e ξ = mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I c.symm z ξ := DFunLike.congr_fun hL ξ
  have hcongr : (brinkmannBilinForm H W h).toBilinForm =
      (g (c.symm z)).toBilinForm.congr e.symm.toLinearEquiv :=
    LinearMap.BilinForm.ext fun ξ η ↦ by
      change brinkmannBilinForm H W h ξ η = g (c.symm z) (e ξ) (e η)
      rw [he_app ξ, he_app η, hg ξ η]
  refine ⟨⟨fun ξ η ↦ by
      rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
        ← hg ξ η, ← hg η ξ]
      exact g.apply_comm _ _ _⟩,
    by rw [hcongr]; exact (g.nondegenerate _).congr e.symm.toLinearEquiv,
    ⟨{ toLinearEquiv := e.toLinearEquiv
       map_app' := fun ξ ↦ by
         change g (c.symm z) (e ξ) (e ξ) = _; rw [he_app ξ, hg ξ ξ]; rfl }⟩⟩

private theorem hasFDerivAt_vLine {k : ℕ} (u t : ℝ) (x : Fin k → ℝ) :
    HasFDerivAt (fun s : ℝ ↦ (u, s, x))
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (0, 1, 0)) t :=
  ((hasFDerivAt_const u t).prodMk ((hasFDerivAt_id t).prodMk (hasFDerivAt_const x t))).congr_fderiv
    (by ext <;> simp)

private theorem hasDerivAt_chart_metric_vLine [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] {k : ℕ} (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {c : OpenPartialHomeomorph M (ℝ × ℝ × (Fin k → ℝ))}
    (hc_src : ContMDiffOn I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) ∞ c c.source)
    (hc_tgt : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I ∞ c.symm c.target)
    {u t : ℝ} {x : Fin k → ℝ} (hwt : (u, t, x) ∈ c.target) (ξ η : ℝ × ℝ × (Fin k → ℝ)) :
    HasDerivAt (fun s : ℝ ↦ g (c.symm (u, s, x))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I c.symm (u, s, x) ξ)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I c.symm (u, s, x) η))
      (mvfderiv I (fun y ↦ g y (coordVF c ξ y) (coordVF c η y)) (c.symm (u, t, x))
        (coordVF c (0, 1, 0) (c.symm (u, t, x)))) t := by
  obtain ⟨hX_val, hX_smooth, -⟩ := coordVF_props hc_src hc_tgt
  have hy_src : c.symm (u, t, x) ∈ c.source := c.map_target hwt
  have hXξ_d := ((hX_smooth ξ).contMDiffAt (c.open_source.mem_nhds hy_src)).mdifferentiableAt
    (by simp)
  have hXη_d := ((hX_smooth η).contMDiffAt (c.open_source.mem_nhds hy_src)).mdifferentiableAt
    (by simp)
  have hf_diff : MDiffAt (fun y' ↦ g y' (coordVF c ξ y') (coordVF c η y'))
      (c.symm (u, t, x)) := by
    have hsec := (mdifferentiableAt_section_iff I (F := ℝ) (E := Bundle.Trivial M ℝ)
      (fun y' ↦ g y' (coordVF c ξ y') (coordVF c η y')) (b₀ := c.symm (u, t, x))).mp
      (((g.contMDiff _).mdifferentiableAt (by simp)).clm_bundle_apply₂
        (E₃ := Bundle.Trivial M ℝ) hXξ_d hXη_d)
    simpa only [Bundle.Trivial.eq_trivialization M ℝ (trivializationAt ℝ (Bundle.Trivial M ℝ) _),
      Bundle.Trivial.trivialization_apply] using hsec
  have hγ_d := hasFDerivAt_vLine u t x
  have hcs_diff := (hc_tgt.contMDiffAt (c.open_target.mem_nhds hwt)).mdifferentiableAt (by simp)
  have hev : (fun y ↦ g y (coordVF c ξ y) (coordVF c η y)) ∘ (fun s ↦ c.symm (u, s, x))
      =ᶠ[𝓝 t] fun s : ℝ ↦ g (c.symm (u, s, x))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I c.symm (u, s, x) ξ)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I c.symm (u, s, x) η) := by
    filter_upwards [hγ_d.continuousAt.preimage_mem_nhds (c.open_target.mem_nhds hwt)] with s hs
    have hx1 := hX_val (c.symm (u, s, x)) (c.map_target hs) ξ
    have hx2 := hX_val (c.symm (u, s, x)) (c.map_target hs) η
    rw [c.right_inv hs] at hx1 hx2; dsimp only [Function.comp_apply]; rw [hx1, hx2]
  have hXv_wt : mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I c.symm (u, t, x) (0, 1, 0) =
      coordVF c (0, 1, 0) (c.symm (u, t, x)) := by
    have hxv := hX_val (c.symm (u, t, x)) hy_src (0, 1, 0)
    rw [c.right_inv hwt] at hxv
    exact hxv.symm
  exact hasDerivAt_iff_hasFDerivAt.2
    ((((hf_diff.hasMFDerivAt.comp t
      (hcs_diff.hasMFDerivAt.comp t hγ_d.hasMFDerivAt)).hasFDerivAt).congr_of_eventuallyEq
        hev.symm).congr_fderiv (ContinuousLinearMap.ext fun (s : ℝ) ↦ by
      have hs_eq : (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I c.symm (u, t, x))
          ((1 : ℝ →L[ℝ] ℝ) s • (0, 1, 0)) =
          s • coordVF c (0, 1, 0) (c.symm (u, t, x)) := by
        rw [one_apply_eq_self s]
        let v0 : TangentSpace 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) (u, t, x) := (0, 1, 0)
        change (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I c.symm (u, t, x)) (s • v0) = _
        rw [map_smul, show v0 = (0, 1, 0) from rfl, hXv_wt]
      change (mfderiv I 𝓘(ℝ, ℝ) (fun y' ↦ g y' (coordVF c ξ y') (coordVF c η y'))
          (c.symm (u, t, x)))
        ((mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I c.symm (u, t, x))
          ((1 : ℝ →L[ℝ] ℝ) s • (0, 1, 0))) =
        s • mvfderiv I (fun y ↦ g y (coordVF c ξ y) (coordVF c η y))
          (c.symm (u, t, x)) (coordVF c (0, 1, 0) (c.symm (u, t, x)))
      rw [hs_eq, map_smul]; rfl))

private theorem is_const_on_Ioo_of_hasDerivAt_zero {r : ℝ} (hr : 0 < r) (φ : ℝ → ℝ)
    (hφ : ∀ t ∈ Set.Ioo (-r) r, HasDerivAt φ 0 t) {v : ℝ} (hv : v ∈ Set.Ioo (-r) r) :
    φ v = φ 0 :=
  (convex_Ioo (-r) r).is_const_of_fderivWithin_eq_zero
    (fun t ht ↦ (hφ t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [fderivWithin_of_isOpen isOpen_Ioo ht, (hφ t ht).hasFDerivAt.fderiv]; simp)
    hv ⟨neg_lt_zero.mpr hr, hr⟩

private theorem mem_ball_zero_brinkmann_iff {k : ℕ} {r : ℝ} (z : ℝ × ℝ × (Fin k → ℝ)) :
    z ∈ Metric.ball (0 : ℝ × ℝ × (Fin k → ℝ)) r ↔
      z.1 ∈ Set.Ioo (-r) r ∧ z.2.1 ∈ Set.Ioo (-r) r ∧ z.2.2 ∈ Metric.ball (0 : Fin k → ℝ) r := by
  simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs,
    abs_lt, Set.mem_Ioo]

end SharedHelpers

/-- Manifold chart corollary: if `g` is Lorentzian (`IsLorentzianMetric (k + 1) g`) and in a
smooth chart `c` at `z ∈ c.target`, `g` agrees with `brinkmannBilinForm H W h`, then `h` is
positive-definite on `Fin k → ℝ`. -/
theorem brinkmannBilinForm_h_posDef_of_isLorentzianMetric_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H₀ : Type*} [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H₀ M] [IsManifold I ∞ M]
    {k : ℕ} (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hlor : IsLorentzianMetric (k + 1) g)
    {c : OpenPartialHomeomorph M (ℝ × ℝ × (Fin k → ℝ))} (hc_ext : c.IsExtendTransChart I ∞)
    {z : ℝ × ℝ × (Fin k → ℝ)} (hz : z ∈ c.target)
    {H : ℝ} {W : (Fin k → ℝ) →L[ℝ] ℝ} {h : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) →L[ℝ] ℝ}
    (hg : ∀ ξ η : ℝ × ℝ × (Fin k → ℝ),
      g (c.symm z) (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I c.symm z ξ)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I c.symm z η) =
        brinkmannBilinForm H W h ξ η) :
    ∀ y : Fin k → ℝ, y ≠ 0 → 0 < h y y := by
  obtain ⟨hc_src, hc_tgt⟩ := isExtendTransChart_contMDiffOn hc_ext
  obtain ⟨hSymm, hnd, hequiv⟩ := brinkmannBilinForm_congr_of_chart g hc_src hc_tgt hz hg
  have hsig : sigNeg (brinkmannBilinForm H W h).toBilinForm.toQuadraticMap = 1 := by
    rw [hequiv.sigNeg_eq, ← g.signature_snd _]
    exact congrArg Prod.snd ((isLorentzianMetric_iff (k + 1) g).mp hlor _)
  exact brinkmannBilinForm_h_posDef_of_isLorentzianMetric H W h hSymm hnd hsig

/-! ### 2. Forward Theorem: Existence of Brinkmann Coordinates -/

section ForwardBrinkmann

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H₀ : Type*} [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₀ M] [T2Space M] [IsManifold I ∞ M]

private theorem exists_local_primitive_of_parallel_oneForm
    (cov : CovariantDerivative I E (TangentSpace I)) (htors : cov.torsion = 0)
    {U₀ : Set M} (hU₀ : IsOpen U₀) {x₀ : M} (hx₀ : x₀ ∈ U₀)
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (CotangentMk b) U₀)
    (hb_par : ∀ y ∈ U₀, cov.hom (CovariantDerivative.trivial (I := I) ℝ) b y = 0) :
    ∃ (U₁ : Set M) (u_M : M → ℝ), IsOpen U₁ ∧ x₀ ∈ U₁ ∧ U₁ ⊆ U₀ ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u_M U₁ ∧ u_M x₀ = 0 ∧ ∀ y ∈ U₁, mvfderiv I u_M y = b y := by
  let Uopen : Opens M := ⟨U₀, hU₀⟩
  let bU : (y : Uopen) → TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ b (y : M) ∘L (tangentSpaceOpenEquiv (I := I) y).toContinuousLinearMap
  have hbU_smooth : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (CotangentMk bU) := fun y ↦ by
    refine (TauCeti.CotangentBundle.contMDiffAt_openInclusion_iff Uopen _ y).1 ?_
    have heq : TauCeti.CotangentBundle.openInclusion Uopen ∘ (CotangentMk bU) =
        (CotangentMk b) ∘ Subtype.val :=
      funext fun z ↦ TauCeti.CotangentBundle.ext
        (TauCeti.CotangentBundle.proj_openInclusion Uopen _) fun v ↦
          (TauCeti.CotangentBundle.openInclusion_snd_apply Uopen (CotangentMk bU z) v).trans
            (congrArg (b z) ((tangentSpaceOpenEquiv (I := I) z).apply_symm_apply v))
    rw [heq]; exact (hb.contMDiffAt
        (hU₀.mem_nhds y.property)).comp y contMDiff_subtypeVal.contMDiffAt
  let bU_form : TauCeti.RoughForm I Uopen ℝ 1 := fun y ↦
    ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1) (bU y)
  let covU := restrictCovariantDerivative cov Uopen
  have hclosed : TauCeti.mextDeriv bU_form = 0 := by
    funext y; ext ξ
    have hξ : ξ = ![ξ 0, ξ 1] := by ext i; fin_cases i <;> rfl
    have hbU_par : covU.hom (CovariantDerivative.trivial (I := I) ℝ) bU y = 0 := by
      ext v w
      let W_amb := extend E (tangentSpaceOpenEquiv (I := I) y w)
      have hW_amb : MDiffAt (T% W_amb) (y : M) := mdifferentiableAt_extend I E _
      let W := VectorField.mpullback I I (Subtype.val : Uopen → M) W_amb
      have hW_diff : MDiffAt (T% W) y := hW_amb.mpullback_vectorField
        (contMDiff_subtypeVal (n := ∞)).contMDiffAt
        ⟨tangentSpaceOpenEquiv (I := I) y, (mfderiv_subtype_val y).symm⟩ (by simp)
      have hW_val (z : Uopen) : W z = (tangentSpaceOpenEquiv (I := I) z).symm (W_amb (z : M)) := by
        dsimp only [W]
        rw [VectorField.mpullback_apply, mfderiv_subtype_val, ContinuousLinearMap.inverse_equiv]
        rfl
      have hWy : W y = w := by
        rw [hW_val y]; simp only [extend_apply_self, ContinuousLinearEquiv.symm_apply_apply, W_amb]
      have hd_eq : mvfderiv I (fun z : Uopen ↦ bU z (W z)) y v = mvfderiv I
          (fun z : M ↦ b z (W_amb z)) (y : M) (tangentSpaceOpenEquiv (I := I) y v) := by
        rw [show (fun z : Uopen ↦ bU z (W z)) = (fun z : M ↦ b z (W_amb z)) ∘ Subtype.val from
          funext fun z ↦ by
            dsimp only [bU]
            rw [hW_val z, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
              (tangentSpaceOpenEquiv (I := I) z).apply_symm_apply]
            rfl]
        rw [tangentSpaceOpenEquiv_apply]
        exact TauCeti.Manifold.mfderiv_comp_subtype_val_apply (I := 𝓘(ℝ, ℝ)) (J := I) v
      have hparM := congrArg (fun L ↦ L (tangentSpaceOpenEquiv (I := I) y v) (W_amb (y : M)))
        (hb_par (y : M) y.property)
      rw [← hWy, CovariantDerivative.hom_apply covU _ (hbU_smooth.mdifferentiable (by simp) y)
        hW_diff v, CovariantDerivative.trivial_apply, hd_eq,
        restrictCovariantDerivative_apply cov Uopen hW_amb v]
      rw [CovariantDerivative.hom_apply cov _
        ((hb.contMDiffAt (hU₀.mem_nhds y.property)).mdifferentiableAt (by simp)) hW_amb _,
        CovariantDerivative.trivial_apply] at hparM
      dsimp only [bU]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        (tangentSpaceOpenEquiv (I := I) y).apply_symm_apply]
      simpa only [zero_apply] using hparM
    rw [hξ, covU.mextDeriv_ofSubsingleton_of_torsion_eq_zero
      (congrFun (restrictCovariantDerivative_torsion_eq_zero htors Uopen) y)
      (hbU_smooth.mdifferentiable (by simp) y), hbU_par]
    simp
  obtain ⟨u₀, hu₀, V₁, hx₀V₁, hu₀_prim⟩ := TauCeti.exists_contMDiff_isPrimitiveOn (r := (⊤ : ℕ∞))
    le_top (TauCeti.isSmoothForm_ofSubsingleton_iff.mpr hbU_smooth) hclosed ⟨x₀, hx₀⟩
  let u₀' : Uopen → ℝ := fun y ↦ u₀ y - u₀ ⟨x₀, hx₀⟩
  let u_M : M → ℝ := Subtype.val.extend u₀' 0
  have hu_M_sm : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u_M (Subtype.val '' V₁) := by
    rintro _ ⟨y, _, rfl⟩
    exact (((hu₀.sub contMDiff_const) y).extend_subtypeVal 0).contMDiffWithinAt
  have hV₁_open : IsOpen (Subtype.val '' V₁) :=
    hU₀.isOpenEmbedding_subtypeVal.isOpenMap V₁ hu₀_prim.isOpen
  refine ⟨Subtype.val '' V₁, u_M, hV₁_open, ⟨⟨x₀, hx₀⟩, hx₀V₁, rfl⟩,
    by rintro _ ⟨y, -, rfl⟩; exact y.property, hu_M_sm,
    by change Subtype.val.extend u₀' 0 (Subtype.val (⟨x₀, hx₀⟩ : Uopen)) = 0
       rw [Subtype.val_injective.extend_apply]; simp [u₀'], ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have heq_f : u_M ∘ (Subtype.val : Uopen → M) = u₀' :=
    funext fun z ↦ Subtype.val_injective.extend_apply u₀' 0 z
  have hprim : TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I u₀') y = bU_form y := by
    simpa only [u₀', sub_eq_add_neg] using
      (TauCeti.IsPrimitiveOn.add_const hu₀_prim (-u₀ ⟨x₀, hx₀⟩)).mextDeriv_eq y hy
  ext w
  let wU : TangentSpace I y := (tangentSpaceOpenEquiv (I := I) y).symm w
  have hu_diff : MDiffAt u_M (y : M) :=
    (hu_M_sm.contMDiffAt (hV₁_open.mem_nhds ⟨y, hy, rfl⟩)).mdifferentiableAt (by simp)
  have h1 : mvfderiv I u_M (y : M) w = mvfderiv I u₀' y wU := by
    change mfderiv I 𝓘(ℝ) u_M (y : M) w = mfderiv I 𝓘(ℝ) u₀' y wU
    have hc := DFunLike.congr_fun
      (mfderiv_comp y hu_diff ((contMDiff_subtypeVal (n := ∞)).mdifferentiableAt (by simp))) wU
    rw [ContinuousLinearMap.comp_apply, mfderiv_subtype_val] at hc
    rw [← (tangentSpaceOpenEquiv (I := I) y).apply_symm_apply w, ← heq_f]
    exact hc.symm
  have h2 := congrArg (fun L ↦ L ![wU]) hprim
  rw [TauCeti.mextDeriv_ofFunction_apply] at h2
  exact h1.trans (h2.trans (by
    change b (y : M) (tangentSpaceOpenEquiv (I := I) y
      ((tangentSpaceOpenEquiv (I := I) y).symm w)) = b (y : M) w
    rw [(tangentSpaceOpenEquiv (I := I) y).apply_symm_apply]))

omit [T2Space M] [IsManifold I ∞ M] in
private theorem exists_brinkmannLinearEquiv {k : ℕ} (hdim : Module.finrank ℝ E = k + 2)
    (b₀ : E →L[ℝ] ℝ) (hb₀ : b₀ ≠ 0) (v₀ : E) (hv₀ : v₀ ≠ 0) (hbv₀ : b₀ v₀ = 0) :
    ∃ L : (ℝ × ℝ × (Fin k → ℝ)) ≃L[ℝ] E,
      (∀ p : ℝ × ℝ × (Fin k → ℝ), b₀ (L p) = p.1) ∧ L (0, 1, 0) = v₀ := by
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : E, b₀ w₀ ≠ 0 := by
    by_contra h; push Not at h; exact hb₀ (ContinuousLinearMap.ext h)
  let e_u : E := (b₀ w₀)⁻¹ • w₀
  have hbu : b₀ e_u = 1 := by simp [e_u, hw₀]
  let K := LinearMap.ker b₀.toLinearMap
  have hker_dim : Module.finrank ℝ K = k + 1 := by
    have hrk := b₀.toLinearMap.finrank_range_add_finrank_ker
    have hrng : LinearMap.range b₀.toLinearMap = ⊤ :=
      eq_top_iff.mpr fun r _ ↦ ⟨r • e_u, by simp [hbu]⟩
    rw [hrng, finrank_top, Module.finrank_self, hdim] at hrk; dsimp only [K]; omega
  let vK : K := ⟨v₀, hbv₀⟩
  have hvK : vK ≠ 0 := fun h ↦ hv₀ (congrArg Subtype.val h)
  obtain ⟨W_sub, hcompl⟩ := (Submodule.span ℝ {vK}).exists_isCompl
  have hW_dim : Module.finrank ℝ W_sub = k := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ {vK}) W_sub
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot,
      finrank_span_singleton hvK, hker_dim] at hsum; omega
  let w_basis : Module.Basis (Fin k) ℝ W_sub := Module.finBasisOfFinrankEq ℝ W_sub hW_dim
  let e_x : Fin k → E := fun i ↦ ((w_basis i : K) : E)
  have hbx (i : Fin k) : b₀ (e_x i) = 0 := (w_basis i : K).property
  let L_lin : (ℝ × ℝ × (Fin k → ℝ)) →ₗ[ℝ] E :=
    { toFun := fun p ↦ p.1 • e_u + p.2.1 • v₀ + ∑ i : Fin k, p.2.2 i • e_x i
      map_add' := fun _ _ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun _ _ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          smul_add, smul_smul, Finset.smul_sum] }
  have hL_inj : Function.Injective L_lin := by
    rw [injective_iff_map_eq_zero]; intro p hp
    have hp1 : p.1 = 0 := by simpa [L_lin, hbu, hbv₀, hbx] using congrArg b₀ hp
    have hpK : p.2.1 • vK + ∑ i : Fin k, p.2.2 i • (w_basis i : K) = 0 :=
      Subtype.ext <| by simpa [L_lin, hp1, e_x, vK] using hp
    have hvK_bot : p.2.1 • vK = 0 := by
      rw [← Submodule.mem_bot (R := ℝ), ← hcompl.inf_eq_bot]
      exact ⟨Submodule.smul_mem _ _ (Submodule.subset_span rfl),
        eq_neg_of_add_eq_zero_left hpK ▸ Submodule.neg_mem _
          (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (w_basis i).property)⟩
    have hp2 : p.2.1 = 0 := (smul_eq_zero.mp hvK_bot).resolve_right hvK
    have hw0 : ∑ i : Fin k, p.2.2 i • w_basis i = 0 := Subtype.ext <| by simpa [hvK_bot] using hpK
    exact Prod.ext hp1 (Prod.ext hp2 (funext fun i ↦
      (Fintype.linearIndependent_iff.mp w_basis.linearIndependent) p.2.2 hw0 i))
  have hfin : Module.finrank ℝ (ℝ × ℝ × (Fin k → ℝ)) = Module.finrank ℝ E := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, Module.finrank_pi,
      Fintype.card_fin, hdim]; omega
  exact ⟨(LinearEquiv.ofBijective L_lin ⟨hL_inj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hL_inj⟩
      ).toContinuousLinearEquiv,
    fun p ↦ by change b₀ (L_lin p) = p.1; simp [L_lin, hbu, hbv₀, hbx],
    by change L_lin (0, 1, 0) = v₀; simp [L_lin]⟩

private theorem exists_brinkmannChart_raw [I.Boundaryless]
    {k : ℕ} (hdim : Module.finrank ℝ E = k + 2)
    {U₂ : Set M} (hU₂ : IsOpen U₂) {x₀ : M} (hx₀ : x₀ ∈ U₂)
    {b₀ : TangentSpace I x₀ →L[ℝ] ℝ} (hb₀ : b₀ ≠ 0)
    {u_M : M → ℝ} (hu_M : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u_M U₂) (hu_M0 : u_M x₀ = 0)
    (hdu_M0 : mvfderiv I u_M x₀ = b₀)
    {V_glob : Π y : M, TangentSpace I y} (hV_glob : CMDiff ∞ (T% V_glob))
    (hVx₀ : V_glob x₀ ≠ 0) (hbV0 : b₀ (V_glob x₀) = 0) :
    ∃ (r : ℝ) (c : OpenPartialHomeomorph M (ℝ × ℝ × (Fin k → ℝ)))
      (slice : ℝ × (Fin k → ℝ) → M),
      0 < r ∧ c.IsExtendTransChart I ∞ ∧
      ContMDiffOn I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) ∞ c c.source ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I ∞ c.symm c.target ∧
      x₀ ∈ c.source ∧ c x₀ = 0 ∧ c.target = Metric.ball 0 r ∧ c.source ⊆ U₂ ∧
      (∀ z ∈ Metric.ball (0 : ℝ × ℝ × (Fin k → ℝ)) r,
        slice (z.1, z.2.2) ∈ U₂ ∧ u_M (slice (z.1, z.2.2)) = z.1 ∧
          (z.2.1, slice (z.1, z.2.2)) ∈ TauCeti.flowDomain V_glob ∧
          c.symm z = TauCeti.flowOf V_glob z.2.1 (slice (z.1, z.2.2))) := by
  let F := ℝ × ℝ × (Fin k → ℝ); let S := ℝ × (Fin k → ℝ)
  obtain ⟨L, hLb, hLv⟩ := exists_brinkmannLinearEquiv hdim b₀ hb₀ (V_glob x₀) hVx₀ hbV0
  let e₀ := extChartAt I x₀; let z₀ := e₀ x₀
  let i_sx : S →L[ℝ] F := (ContinuousLinearMap.fst ℝ ℝ (Fin k → ℝ)).prod
    ((0 : S →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ (Fin k → ℝ)))
  let slice₀ : S → M := fun p ↦ e₀.symm (z₀ + L (i_sx p))
  let W_sx : Set S := {p : S | z₀ + L (i_sx p) ∈ e₀.target ∩ e₀.symm ⁻¹' U₂}
  have hW_sx_open : IsOpen W_sx := ((continuousOn_extChartAt_symm x₀).isOpen_inter_preimage
    (isOpen_extChartAt_target x₀) hU₂).preimage
    (continuous_const.add (L.continuous.comp i_sx.continuous))
  have h0_sx : (0 : S) ∈ W_sx := ⟨by simp [z₀, e₀], by simp [z₀, e₀, hx₀]⟩
  have hslice₀_sm : ContMDiffOn 𝓘(ℝ, S) I ∞ slice₀ W_sx :=
    (contMDiffOn_extChartAt_symm x₀ (n := ∞)).comp
      ((contDiff_const.add (L.contDiff.comp i_sx.contDiff)).contMDiff.contMDiffOn)
      fun _ hp ↦ hp.1
  let ψ : S → S := fun p ↦ (u_M (slice₀ p), p.2)
  have hψ_sm : ContDiffOn ℝ ∞ ψ W_sx :=
    (contMDiffOn_iff_contDiffOn.1 (hu_M.comp hslice₀_sm fun _ hp ↦ hp.2)).prodMk
      contDiff_snd.contDiffOn
  have hψ_deriv : fderiv ℝ ψ 0 = ContinuousLinearMap.id ℝ S := by
    have hu_coord : DifferentiableAt ℝ (u_M ∘ e₀.symm) z₀ :=
      ((hu_M.contMDiffAt (hU₂.mem_nhds hx₀)).mdifferentiableAt
        (by simp)).differentiableAt_comp_extChartAt_symm
    have hdu_coord : fderiv ℝ (u_M ∘ e₀.symm) z₀ = (b₀ : E →L[ℝ] ℝ) := by
      change fderiv ℝ (u_M ∘ e₀.symm) (e₀ x₀) = _
      rw [← TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm, hdu_M0]
    have hφ_d : HasFDerivAt (fun p : S ↦ z₀ + L (i_sx p))
        (L.toContinuousLinearMap.comp i_sx) 0 :=
      (L.toContinuousLinearMap.comp i_sx).hasFDerivAt.const_add z₀
    have hu_sl_d : HasFDerivAt (fun p : S ↦ u_M (slice₀ p))
        (ContinuousLinearMap.fst ℝ ℝ (Fin k → ℝ)) 0 := by
      have hu_at : HasFDerivAt (u_M ∘ e₀.symm) (fderiv ℝ (u_M ∘ e₀.symm) z₀)
          (z₀ + L (i_sx 0)) := by simpa only [map_zero, add_zero] using hu_coord.hasFDerivAt
      refine (hu_at.comp (0 : S) hφ_d).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hdu_coord]
      change b₀ (L (i_sx p)) = p.1; exact hLb (i_sx p)
    rw [(hu_sl_d.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := Fin k → ℝ) (p := 0))).fderiv]
    ext p <;> rfl
  obtain ⟨Θ_s, hΘs_eq, h0_Θs, hΘs_src, hΘs_sm⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph
    hψ_sm hW_sx_open h0_sx (by simp) (e := ContinuousLinearEquiv.refl ℝ S) hψ_deriv.symm
  let slice : S → M := slice₀ ∘ Θ_s.symm
  have hψ0 : ψ 0 = 0 := by simp [ψ, slice₀, i_sx, z₀, e₀, hu_M0]; rfl
  have h0_Θt : (0 : S) ∈ Θ_s.target := by have hm := Θ_s.map_source h0_Θs; rwa [hΘs_eq, hψ0] at hm
  have hΘt_0 : Θ_s.symm 0 = 0 := by have hl := Θ_s.left_inv h0_Θs; rwa [hΘs_eq, hψ0] at hl
  have hslice_sm : ContMDiffOn 𝓘(ℝ, S) I ∞ slice Θ_s.target :=
    hslice₀_sm.comp hΘs_sm.contMDiffOn fun _ hp ↦ hΘs_src (Θ_s.map_target hp)
  have hslice_0 : slice 0 = x₀ := by simp [slice, hΘt_0, slice₀, z₀, e₀]
  have hslice_deriv : mfderiv 𝓘(ℝ, S) I slice 0 = L.toContinuousLinearMap.comp i_sx := by
    have hΘs_inv_d : HasFDerivAt Θ_s.symm (ContinuousLinearMap.id ℝ S) 0 := by
      have hid : Θ_s ∘ Θ_s.symm =ᶠ[𝓝 (0 : S)] id :=
        Filter.eventually_of_mem (Θ_s.open_target.mem_nhds h0_Θt) fun p hp ↦ Θ_s.right_inv hp
      have hd₁ : DifferentiableAt ℝ Θ_s 0 := by
        rw [hΘs_eq]
        exact (hψ_sm.differentiableOn (by simp)).differentiableAt (hW_sx_open.mem_nhds h0_sx)
      have hd₂ := (hΘs_sm.contDiffAt (Θ_s.open_target.mem_nhds h0_Θt)).differentiableAt (by simp)
      have hd₁' : HasFDerivAt Θ_s (fderiv ℝ Θ_s 0) (Θ_s.symm 0) := by
        rw [hΘt_0]; exact hd₁.hasFDerivAt
      have huniq := ((hd₁'.comp (0 : S) hd₂.hasFDerivAt).congr_of_eventuallyEq
        hid.symm).unique (hasFDerivAt_id (0 : S))
      rw [hΘs_eq, hψ_deriv, ContinuousLinearMap.id_comp] at huniq
      rw [← huniq]; exact hd₂.hasFDerivAt
    have hslice_md :=
      (hslice_sm.contMDiffAt (Θ_s.open_target.mem_nhds h0_Θt)).mdifferentiableAt (by simp)
    rw [hslice_md.mfderiv_eq_fderiv_extChartAt_conj hslice_0]
    have hev : (e₀ ∘ slice ∘ (extChartAt 𝓘(ℝ, S) 0).symm) =ᶠ[𝓝 0]
        fun p : S ↦ z₀ + L (i_sx (Θ_s.symm p)) := by
      filter_upwards [Θ_s.open_target.mem_nhds h0_Θt] with p hp
      simp [slice, slice₀, e₀.right_inv (hΘs_src (Θ_s.map_target hp)).1]
    have hfd :=
      ((L.toContinuousLinearMap.comp i_sx).hasFDerivAt.comp (0 : S) hΘs_inv_d).const_add z₀
    rw [ContinuousLinearMap.comp_id] at hfd
    change fderiv ℝ (e₀ ∘ slice ∘ (extChartAt 𝓘(ℝ, S) 0).symm) 0 =
      L.toContinuousLinearMap.comp i_sx
    exact (hfd.congr_of_eventuallyEq hev).fderiv
  let Φ : F → M := fun z ↦ TauCeti.flowOf V_glob z.2.1 (slice (z.1, z.2.2))
  have hflow_open := TauCeti.isOpen_flowDomain (hV_glob.of_le (by simp))
  let D_F : Set F := {z : F |
    (z.1, z.2.2) ∈ Θ_s.target ∧ (z.2.1, slice (z.1, z.2.2)) ∈ TauCeti.flowDomain V_glob ∧
    Φ z ∈ U₂ ∩ e₀.source}
  let D₂ : Set F := {z : F | (z.1, z.2.2) ∈ Θ_s.target ∧
    (z.2.1, slice (z.1, z.2.2)) ∈ TauCeti.flowDomain V_glob}
  have hD₁_open : IsOpen {z : F | (z.1, z.2.2) ∈ Θ_s.target} :=
    Θ_s.open_target.preimage
      ((continuous_fst (X := ℝ) (Y := ℝ × (Fin k → ℝ))).prodMk
        (continuous_snd (X := ℝ) (Y := ℝ × (Fin k → ℝ))).snd)
  have hD₂_open : IsOpen D₂ :=
    ((continuous_snd (X := ℝ) (Y := ℝ × (Fin k → ℝ))).fst.continuousOn.prodMk
      (hslice_sm.continuousOn.comp
        ((continuous_fst (X := ℝ) (Y := ℝ × (Fin k → ℝ))).prodMk
          (continuous_snd (X := ℝ) (Y := ℝ × (Fin k → ℝ))).snd).continuousOn
        fun _ hz ↦ hz)).isOpen_inter_preimage hD₁_open hflow_open
  have hv_sm : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ (fun z : F ↦ z.2.1) D₂ :=
    (contDiff_snd.fst : ContDiff ℝ ∞ (fun z : F ↦ z.2.1)).contMDiff.contMDiffOn
  have hux_sm : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, S) ∞ (fun z : F ↦ (z.1, z.2.2)) D₂ :=
    (contDiff_fst.prodMk contDiff_snd.snd :
      ContDiff ℝ ∞ (fun z : F ↦ (z.1, z.2.2))).contMDiff.contMDiffOn
  have hΦ_sm : ContMDiffOn 𝓘(ℝ, F) I ∞ Φ D₂ :=
    (TauCeti.contMDiffOn_flowOf (n := ⊤) le_top hV_glob).comp
      (hv_sm.prodMk (hslice_sm.comp hux_sm fun _ hz ↦ hz.1)) fun _ hz ↦ hz.2
  have hD_F_open : IsOpen D_F := by
    convert hΦ_sm.continuousOn.isOpen_inter_preimage hD₂_open
      (hU₂.inter (isOpen_extChartAt_source (I := I) x₀)) using 1
    ext z; simp only [D_F, D₂, e₀, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    tauto
  have h0_D_F : (0 : F) ∈ D_F := by
    refine ⟨h0_Θt, ?_, ?_⟩
    · change ((0 : ℝ), slice (0 : S)) ∈ TauCeti.flowDomain V_glob
      rw [hslice_0]; exact TauCeti.mem_flowDomain_zero ((hV_glob x₀).of_le (by simp))
    · change TauCeti.flowOf V_glob 0 (slice (0 : S)) ∈ U₂ ∩ e₀.source
      rw [hslice_0, TauCeti.flowOf_zero]
      exact ⟨hx₀, mem_extChartAt_source x₀⟩
  let G₀ : F → E := e₀ ∘ Φ
  have hG₀_sm : ContDiffOn ℝ ∞ G₀ D_F := contMDiffOn_iff_contDiffOn.1
    (contMDiffOn_extChartAt.comp (hΦ_sm.mono fun _ hz ↦ ⟨hz.1, hz.2.1⟩)
      fun _ hz ↦ (extChartAt_source I x₀) ▸ hz.2.2.2)
  have hG₀_deriv : fderiv ℝ G₀ 0 = (L : F →L[ℝ] E) := by
    have hp_mem : ((0 : ℝ), slice (0 : S)) ∈ TauCeti.flowDomain V_glob := by
      simpa [hslice_0] using TauCeti.mem_flowDomain_zero ((hV_glob x₀).of_le (by simp))
    have hfl := TauCeti.contMDiffAt_flowOf_comp (n := ⊤) le_top hV_glob
      (J := 𝓘(ℝ).prod 𝓘(ℝ, S)) (contMDiffAt_fst (I := 𝓘(ℝ)) (J := 𝓘(ℝ, S)))
      ((hslice_sm.contMDiffAt (Θ_s.open_target.mem_nhds h0_Θt)).comp ((0 : ℝ), (0 : S))
        (contMDiffAt_snd (I := 𝓘(ℝ)) (J := 𝓘(ℝ, S)))) hp_mem
    let j₁ : F →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ (Fin k → ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin k → ℝ)))
    let j₂ : F →L[ℝ] S :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin k → ℝ))).prod
        ((ContinuousLinearMap.snd ℝ ℝ (Fin k → ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin k → ℝ))))
    have hΦ_diff : HasMFDerivAt 𝓘(ℝ, F) I Φ 0 (L : F →L[ℝ] E) := by
      refine ((hfl.mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : F)
        (j₁.hasFDerivAt.hasMFDerivAt.prodMk j₂.hasFDerivAt.hasMFDerivAt)).congr_mfderiv
        (ContinuousLinearMap.ext fun dz ↦ ?_)
      have hval := TauCeti.mfderiv_flowOf_comp_apply (hV_glob.of_le (by simp)) (f := slice)
        (p := ((0 : ℝ), (0 : S)))
        ((hslice_sm.contMDiffAt (Θ_s.open_target.mem_nhds h0_Θt)).mdifferentiableAt (by simp))
        hp_mem ((j₁.prod j₂) dz)
      have hmf_flow0 (w : TangentSpace I x₀) :
          (mfderiv I I (TauCeti.flowOf V_glob 0) x₀) w = w := by
        have ha := ((hasMFDerivAt_id (I := I) x₀).congr_of_eventuallyEq_abuse
          (Filter.Eventually.of_forall (TauCeti.flowOf_zero V_glob))).mfderiv
        exact DFunLike.congr_fun ha w
      have hcomp0 : ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, S)) I
          (fun y : ℝ × S ↦ TauCeti.flowOf V_glob y.1 ((slice ∘ Prod.snd) y)) (0, 0) ∘SL
            (j₁.prod j₂)) dz) =
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, S)) I
            (fun q ↦ TauCeti.flowOf V_glob q.1 (slice q.2)) ((0 : ℝ), (0 : S)))
            ((j₁.prod j₂) dz) := rfl
      refine hcomp0.trans (hval.trans ?_)
      let dzF : F := dz
      change ((j₁.prod j₂) dzF).1 •
          V_glob (TauCeti.flowOf V_glob ((0 : ℝ), (0 : S)).1 (slice ((0 : ℝ), (0 : S)).2)) +
        (mfderiv I I (TauCeti.flowOf V_glob ((0 : ℝ), (0 : S)).1) (slice ((0 : ℝ), (0 : S)).2))
          ((mfderiv 𝓘(ℝ, S) I slice ((0 : ℝ), (0 : S)).2) ((j₁.prod j₂) dzF).2) =
        (L : F →L[ℝ] E) dzF
      dsimp only [Prod.fst, Prod.snd]
      rw [hslice_0, TauCeti.flowOf_zero]
      have h1 := hmf_flow0 ((mfderiv 𝓘(ℝ, S) I slice 0) ((j₁.prod j₂) dzF).2)
      refine (congrArg (fun u : TangentSpace I x₀ ↦
        ((j₁.prod j₂) dzF).1 • V_glob x₀ + u) h1).trans ?_
      rw [hslice_deriv]
      simp only [j₁, j₂, i_sx, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply]
      have hsplit : dzF = (dzF.1, 0, dzF.2.2) + dzF.2.1 • (0, 1, 0) := by
        rw [Prod.smul_mk, Prod.mk_add_mk, Prod.smul_mk, Prod.mk_add_mk]; simp
      conv_rhs =>
        rw [hsplit, map_add, map_smul,
          show (L : F →L[ℝ] E) (0, 1, 0) = L (0, 1, 0) from rfl, hLv, add_comm]
      rfl
    have hΦ0 : Φ 0 = x₀ := by
      change TauCeti.flowOf V_glob 0 (slice (0 : S)) = x₀; rw [hslice_0, TauCeti.flowOf_zero]
    have he₀_at : HasMFDerivAt I 𝓘(ℝ, E) e₀ (Φ 0) (ContinuousLinearMap.id ℝ E) := by
      rw [hΦ0]; exact TauCeti.hasMFDerivAt_extChartAt_self x₀
    have hcomp : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, E) G₀ 0 (L : F →L[ℝ] E) :=
      (he₀_at.comp 0 hΦ_diff).congr_mfderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
    have h1 := hcomp.mfderiv
    rw [mfderiv_eq_fderiv] at h1
    refine ContinuousLinearMap.ext fun dx ↦ ?_
    have h2 := congrArg (NormedSpace.fromTangentSpace (G₀ 0)) (DFunLike.congr_fun h1 dx)
    simp only [NormedSpace.fromTangentSpace_apply] at h2
    exact h2
  obtain ⟨Ψ_E, hΨ_eq, h0_Ψs, hΨ_sub, hΨ_sm⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph
    hG₀_sm hD_F_open h0_D_F (by simp) (e := L) hG₀_deriv.symm
  obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.mp Ψ_E.open_source 0 h0_Ψs
  let Θ₀ := Ψ_E.restrOpen (Metric.ball 0 r) Metric.isOpen_ball
  let Θ_EE : OpenPartialHomeomorph E E := Θ₀.symm.transHomeomorph L.toHomeomorph
  have hΘ₀_src : Θ₀.source = Metric.ball 0 r := Set.inter_eq_right.mpr hr_ball
  have hΘ₀_toFun (z : F) : Θ₀ z = G₀ z := congrFun hΨ_eq z
  have hΘ₀_tgt : Θ₀.target ⊆ e₀.target := fun w hw ↦ by
    have hw' : Θ₀.symm w ∈ Metric.ball 0 r := hΘ₀_src ▸ Θ₀.map_target hw
    rw [show w = G₀ (Θ₀.symm w) from ((Θ₀.right_inv hw).symm).trans (hΘ₀_toFun _)]
    exact e₀.map_source (hΨ_sub (hr_ball hw')).2.2.2
  have hΘ_EE_atlas : Θ_EE ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ E :=
    Θ_EE.mem_maximalAtlas_of_contMDiffOn
      (contMDiffOn_iff_contDiffOn.mpr (L.contDiff.comp_contDiffOn (hΨ_sm.mono fun _ hw ↦ hw.1)))
      (contMDiffOn_iff_contDiffOn.mpr ((hG₀_sm.comp L.symm.contDiff.contDiffOn fun w hw ↦ by
        have hw' : L.symm w ∈ Metric.ball (0 : F) r := by simpa [Θ_EE, hΘ₀_src] using hw
        exact hΨ_sub (hr_ball hw')).congr fun w _ ↦ hΘ₀_toFun (L.symm w)))
  let c₀ : OpenPartialHomeomorph M H₀ :=
    (((chartAt H₀ x₀).transHomeomorph I.toHomeomorph).trans Θ_EE).transHomeomorph
      I.toHomeomorph.symm
  have hc₀_atlas := TauCeti.conj_chartAt_mem_maximalAtlas (I := I) x₀ hΘ_EE_atlas
  let c := c₀.extendTrans I L.symm.toHomeomorph
  have hI_right (x : E) : I (I.symm x) = x := I.right_inv (I.range_eq_univ ▸ Set.mem_univ x)
  have hc_tgt : c.target = Metric.ball 0 r := by
    ext z; simp only [c, OpenPartialHomeomorph.extendTrans_target, Set.mem_preimage]
    change I.symm (L z) ∈ c₀.target ↔ z ∈ Metric.ball 0 r
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · simpa [Θ_EE, hΘ₀_src, c₀, e₀, OpenPartialHomeomorph.transHomeomorph, hI_right] using hz.1
    · have hzΘ : L z ∈ Θ_EE.target := by simpa [Θ_EE, hΘ₀_src] using hz
      have hsrc : Θ_EE.symm (L z) ∈ e₀.target := by
        simpa [Θ_EE] using hΘ₀_tgt (Θ₀.map_source (hΘ₀_src.symm ▸ hz))
      have hI : I.symm (Θ_EE.symm (L z)) ∈ (chartAt H₀ x₀).target :=
        (by simpa [e₀, extChartAt] using hsrc : _ ∧ _).2
      simpa [c₀, OpenPartialHomeomorph.transHomeomorph, ModelWithCorners.toHomeomorph_apply,
        ModelWithCorners.toHomeomorph_symm_apply, hI_right] using And.intro hzΘ hI
  have hc_symm_eq (z : F) (hz : z ∈ Metric.ball (0 : F) r) : c.symm z = Φ z := by
    have h1 : c.symm z = e₀.symm (Θ₀ z) := by
      simp [c, c₀, Θ_EE, OpenPartialHomeomorph.extendTrans_symm_apply, hI_right, e₀, extChartAt]
    rw [h1, hΘ₀_toFun]; exact e₀.left_inv (hΨ_sub (hr_ball hz)).2.2.2
  have hG0 : G₀ 0 = z₀ := by
    change e₀ (TauCeti.flowOf V_glob 0 (slice (0 : S))) = e₀ x₀
    rw [hslice_0, TauCeti.flowOf_zero]
  have h0Θ : (0 : F) ∈ Θ₀.source := hΘ₀_src.symm ▸ Metric.mem_ball_self hr
  refine ⟨r, c, slice, hr,
    OpenPartialHomeomorph.isExtendTransChart_extendTrans hc₀_atlas L.symm.contDiff L.contDiff,
    c₀.contMDiffOn_extendTrans hc₀_atlas L.symm.contDiff.contDiffOn,
    c₀.contMDiffOn_extendTrans_symm hc₀_atlas L.contDiff.contDiffOn, ?_, ?_, hc_tgt, ?_,
    fun z hz ↦ ?_⟩
  · rw [OpenPartialHomeomorph.extendTrans_source]
    simp only [c₀, OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.trans_source,
      Set.mem_inter_iff, Set.mem_preimage, OpenPartialHomeomorph.transHomeomorph_apply]
    exact ⟨mem_chart_source H₀ x₀, by
      change z₀ ∈ Θ_EE.source; have hm := Θ₀.map_source h0Θ; rwa [hΘ₀_toFun, hG0] at hm⟩
  · rw [show c = c₀.extendTrans I L.symm.toHomeomorph from rfl,
      OpenPartialHomeomorph.extendTrans_apply]
    have hΘ0 : Θ₀.symm z₀ = 0 := by have hl := Θ₀.left_inv h0Θ; rwa [hΘ₀_toFun, hG0] at hl
    change L.symm (I (I.symm (L (Θ₀.symm z₀)))) = 0
    rw [hI_right, hΘ0, L.symm_apply_apply]
  · intro y hy; have hy' : c y ∈ Metric.ball (0 : F) r := hc_tgt ▸ c.map_source hy
    rw [← c.left_inv hy, hc_symm_eq (c y) hy']; exact (hΨ_sub (hr_ball hy')).2.2.1
  · have hz_DF := hΨ_sub (hr_ball hz)
    have hψ_rw : ψ (Θ_s.symm (z.1, z.2.2)) = (z.1, z.2.2) := by
      rw [← hΘs_eq]; exact Θ_s.right_inv hz_DF.1
    exact ⟨(hΘs_src (Θ_s.map_target hz_DF.1)).2, congrArg Prod.fst hψ_rw,
      hz_DF.2.1, hc_symm_eq z hz⟩

end Helpers

/-- **Brinkmann Normal-Form Coordinates (Forward Theorem).** Let `(M, g)` be a smooth boundaryless
Hausdorff pseudo-Riemannian manifold of dimension `k + 2` with Levi-Civita connection `cov`, and
let `b` be a smooth 1-form on an open neighborhood `U₀` of `x₀` that is nonzero at `x₀`, parallel
on `U₀`, and null on `U₀` (`g (g.sharp b) (g.sharp b) = 0`). Then around `x₀` there exists a
smooth extended chart `c : M ⇀ ℝ × ℝ × (Fin k → ℝ)` onto `Metric.ball 0 r` inside `U₀` in which
`b` reads as `du` and `g` takes the `v`-independent Brinkmann form
`-(du ⊗ dv + dv ⊗ du) + H(u, x) du² + (du ⊗ W(u, x) + W(u, x) ⊗ du) + h(u, x)` with `H, W, h`
smooth and `h` pointwise symmetric and nondegenerate. -/
theorem exists_brinkmannChart_of_parallel_null_oneForm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H₀ : Type*} [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H₀ M] [T2Space M] [IsManifold I ∞ M]
    {k : ℕ} (hdim : Module.finrank ℝ E = k + 2)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov : CovariantDerivative I E (TangentSpace I)} (hcov : g.IsLeviCivitaConnection cov)
    {U₀ : Set M} (hU₀ : IsOpen U₀) {x₀ : M} (hx₀ : x₀ ∈ U₀)
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)) U₀)
    (hb_ne : b x₀ ≠ 0)
    (hb_par : ∀ y ∈ U₀, cov.hom (CovariantDerivative.trivial (I := I) ℝ) b y = 0)
    (hb_null : ∀ y ∈ U₀, g y (g.sharp y (b y)) (g.sharp y (b y)) = 0) :
    ∃ (r : ℝ) (c : OpenPartialHomeomorph M (ℝ × ℝ × (Fin k → ℝ)))
      (H : ℝ × (Fin k → ℝ) → ℝ)
      (W : ℝ × (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] ℝ)
      (h : ℝ × (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) →L[ℝ] ℝ),
      0 < r ∧ c.IsExtendTransChart I ∞ ∧
      ContMDiffOn I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) ∞ c c.source ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I ∞ c.symm c.target ∧
      x₀ ∈ c.source ∧ c x₀ = 0 ∧ c.target = Metric.ball 0 r ∧ c.source ⊆ U₀ ∧
      ContDiffOn ℝ ∞ H (Set.Ioo (-r) r ×ˢ Metric.ball (0 : Fin k → ℝ) r) ∧
      ContDiffOn ℝ ∞ W (Set.Ioo (-r) r ×ˢ Metric.ball (0 : Fin k → ℝ) r) ∧
      ContDiffOn ℝ ∞ h (Set.Ioo (-r) r ×ˢ Metric.ball (0 : Fin k → ℝ) r) ∧
      (∀ p ∈ Set.Ioo (-r) r ×ˢ Metric.ball (0 : Fin k → ℝ) r,
        (h p).toBilinForm.IsSymm ∧ (h p).toBilinForm.Nondegenerate) ∧
      (∀ z ∈ Metric.ball (0 : ℝ × ℝ × (Fin k → ℝ)) r, ∀ ξ : ℝ × ℝ × (Fin k → ℝ),
        b (c.symm z) (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I c.symm z ξ) = ξ.1) ∧
      (∀ z ∈ Metric.ball (0 : ℝ × ℝ × (Fin k → ℝ)) r, ∀ ξ η : ℝ × ℝ × (Fin k → ℝ),
        g (c.symm z) (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I c.symm z ξ)
          (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I c.symm z η) =
          brinkmannBilinForm (H (z.1, z.2.2)) (W (z.1, z.2.2)) (h (z.1, z.2.2)) ξ η) := by
  let F := ℝ × ℝ × (Fin k → ℝ)
  have hsh (y : M) (w : TangentSpace I y) : g y (g.sharp y (b y)) w = b y w :=
    g.apply_sharp_apply y (b y) w
  obtain ⟨U₁, u_M, hU₁, hx₀U₁, hU₁₀, hu_M, hu_M0, hdu_M⟩ :=
    exists_local_primitive_of_parallel_oneForm cov hcov.torsion hU₀ hx₀ hb hb_par
  obtain ⟨ρ, -, hρ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.mp (hU₁.mem_nhds hx₀U₁)
  obtain ⟨W_ρ, hW_one, hW_open, hx₀W⟩ := mem_nhds_iff.mp ρ.eventuallyEq_one
  let U₂ := U₁ ∩ W_ρ
  have hU₂ : IsOpen U₂ := hU₁.inter hW_open
  have hx₀U₂ : x₀ ∈ U₂ := ⟨hx₀U₁, hx₀W⟩
  have hU₂₁ : U₂ ⊆ U₁ := Set.inter_subset_left
  let V_glob : Π y : M, TangentSpace I y := (ρ : M → ℝ) • fun y ↦ -g.sharp y (b y)
  have hV_glob : CMDiff ∞ (T% V_glob) :=
    (ρ.contMDiff.of_le le_rfl).contMDiffOn.smul_section_of_tsupport hU₁ hρ
      ((g.contMDiffOn_sharp le_rfl (hb.mono hU₁₀)).neg_section)
  have hV_eq : ∀ y ∈ U₂, V_glob y = -g.sharp y (b y) := fun y hy ↦ by
    have hρy : ρ y = 1 := hW_one hy.2
    simp only [V_glob, Pi.smul_apply', hρy, one_smul]
  have hVx₀_ne : V_glob x₀ ≠ 0 := fun h0 ↦ hb_ne (ContinuousLinearMap.ext fun w ↦ by
    rw [← hsh x₀ w, ← neg_neg (g.sharp x₀ (b x₀)), ← hV_eq x₀ hx₀U₂, h0, neg_zero, map_zero,
      zero_apply])
  have hbV0 : b x₀ (V_glob x₀) = 0 := by
    rw [hV_eq x₀ hx₀U₂, map_neg, ← hsh x₀, hb_null x₀ hx₀, neg_zero]
  obtain ⟨r, c, slice, hr, hc_ext, hc_src, hc_tgt, hx₀c, hcx₀, hc_tgt_eq, hc_U₂, hchart_flow⟩ :=
    exists_brinkmannChart_raw hdim hU₂ hx₀U₂ hb_ne (hu_M.mono hU₂₁) hu_M0 (hdu_M x₀ hx₀U₁)
      hV_glob hVx₀_ne hbV0
  have hc_U₀ : c.source ⊆ U₀ := hc_U₂.trans (hU₂₁.trans hU₁₀)
  have hzt_mem {z : F} (hz : z ∈ Metric.ball (0 : F) r) {t : ℝ} (ht : t ∈ Set.Ioo (-r) r) :
      (z.1, t, z.2.2) ∈ Metric.ball (0 : F) r := by
    rw [mem_ball_zero_brinkmann_iff] at hz ⊢; exact ⟨hz.1, ht, hz.2.2⟩
  have hu_chart : ∀ z ∈ Metric.ball (0 : F) r, u_M (c.symm z) = z.1 := fun z hz ↦ by
    have hconst := is_const_on_Ioo_of_hasDerivAt_zero hr
      (fun t ↦ u_M (TauCeti.flowOf V_glob t (slice (z.1, z.2.2))))
      (fun t ht ↦ by
        obtain ⟨-, -, hdom, hc_eq⟩ := hchart_flow (z.1, t, z.2.2) (hzt_mem hz ht)
        have hfl : TauCeti.flowOf V_glob t (slice (z.1, z.2.2)) ∈ c.source :=
          hc_eq ▸ c.map_target (hc_tgt_eq.symm ▸ hzt_mem hz ht)
        have hd := TauCeti.hasDerivAt_comp_flowOf (hV_glob.of_le (by simp)) hdom
          ((hu_M.contMDiffAt (hU₁.mem_nhds (hU₂₁ (hc_U₂ hfl)))).mdifferentiableAt (by simp))
        rwa [hdu_M _ (hU₂₁ (hc_U₂ hfl)), hV_eq _ (hc_U₂ hfl), map_neg, ← hsh,
          hb_null _ (hc_U₀ hfl), neg_zero] at hd)
      ((mem_ball_zero_brinkmann_iff z).1 hz).2.1
    obtain ⟨-, hu_sl, -, hc_eq⟩ := hchart_flow z hz
    rw [hc_eq, hconst, TauCeti.flowOf_zero, hu_sl]
  have hb_chart : ∀ z ∈ Metric.ball (0 : F) r, ∀ ξ : F,
      b (c.symm z) (mfderiv 𝓘(ℝ, F) I c.symm z ξ) = ξ.1 := fun z hz ξ ↦ by
    have hz_c : z ∈ c.target := hc_tgt_eq.symm ▸ hz
    have hcs_diff := (hc_tgt.contMDiffAt (c.open_target.mem_nhds hz_c)).mdifferentiableAt (by simp)
    have hu_diff := (hu_M.contMDiffAt
      (hU₁.mem_nhds (hU₂₁ (hc_U₂ (c.map_target hz_c))))).mdifferentiableAt (by simp)
    have hL := ((hu_diff.hasMFDerivAt.comp z hcs_diff.hasMFDerivAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz)
        fun z' hz' ↦ (hu_chart z' hz').symm)).mfderiv
    have hR := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × (Fin k → ℝ))
      (p := z)).hasMFDerivAt.mfderiv
    have hdu := hdu_M (c.symm z) (hU₂₁ (hc_U₂ (c.map_target hz_c)))
    rw [← hdu]; exact congrArg (fun L ↦ L ξ) (hL.symm.trans hR)
  obtain ⟨hX_val, hX_smooth, hX_bracket⟩ := coordVF_props hc_src hc_tgt
  have hXv_eq : ∀ y ∈ c.source, coordVF c (0, 1, 0) y = V_glob y := fun y hy ↦ by
    let z := c y; have hz : z ∈ Metric.ball (0 : F) r := hc_tgt_eq ▸ c.map_source hy
    have hcs_diff :=
      (hc_tgt.contMDiffAt (c.open_target.mem_nhds (hc_tgt_eq ▸ hz))).mdifferentiableAt (by simp)
    have hγ_d := hasFDerivAt_vLine z.1 z.2.1 z.2.2
    have hcγ : (fun t : ℝ ↦ TauCeti.flowOf V_glob t (slice (z.1, z.2.2))) =ᶠ[𝓝 z.2.1]
        (c.symm ∘ fun t : ℝ ↦ (z.1, t, z.2.2)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ((mem_ball_zero_brinkmann_iff z).1 hz).2.1] with t ht
      exact (hchart_flow _ (hzt_mem hz ht)).2.2.2.symm
    have hcomp_rhs := (hcs_diff.hasMFDerivAt.comp z.2.1
      hγ_d.hasMFDerivAt).congr_of_eventuallyEq_abuse hcγ
    obtain ⟨-, -, hdom, hc_eq⟩ := hchart_flow z hz
    have hm1 := congrArg (fun L : TangentSpace 𝓘(ℝ) z.2.1 →L[ℝ] TangentSpace I (c.symm z) ↦
      L (1 : ℝ)) hcomp_rhs.mfderiv
    have hm2 := TauCeti.mfderiv_flowOf_trajectory_apply (hV_glob.of_le (by simp)) hdom (1 : ℝ)
    rw [← hc_eq, c.left_inv hy, one_smul] at hm2
    have hm1' : mfderiv 𝓘(ℝ, F) I c.symm (c y) (0, 1, 0) =
        mfderiv 𝓘(ℝ) I (fun t ↦ TauCeti.flowOf V_glob t (slice (z.1, z.2.2))) z.2.1 1 := by
      refine Eq.trans ?_ hm1.symm
      let v0 : TangentSpace 𝓘(ℝ, F) z := (0, 1, 0)
      change mfderiv 𝓘(ℝ, F) I c.symm z v0 =
        mfderiv 𝓘(ℝ, F) I c.symm z ((1 : ℝ →L[ℝ] ℝ) (1 : ℝ) • v0)
      rw [one_apply_eq_self (1 : ℝ), one_smul ℝ v0]
    rw [hX_val y hy (0, 1, 0)]
    exact hm1'.trans hm2
  have hcov_X_Xv : ∀ y ∈ c.source, ∀ ξ : F,
      cov (coordVF c ξ) y (coordVF c (0, 1, 0) y) = 0 := fun y hy ξ ↦ by
    have hV_par : cov V_glob y = 0 := by
      have hev : V_glob =ᶠ[𝓝 y] fun z ↦ -g.sharp z (b z) :=
        Filter.eventually_of_mem (c.open_source.mem_nhds hy) fun z hz ↦ hV_eq z (hc_U₂ hz)
      have hsh_d := ((g.contMDiffOn_sharp le_rfl (hb.mono hc_U₀)).contMDiffAt
        (c.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
      rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq ((hV_glob y).mdifferentiableAt
        (by simp)) (((g.contMDiffOn_sharp le_rfl (hb.mono hc_U₀)).neg_section.contMDiffAt
          (c.open_source.mem_nhds hy)).mdifferentiableAt (by simp)) Filter.univ_mem hev]
      ext u; refine (g.nondegenerate y).1 _ fun w ↦ ?_
      have hby := (hb.contMDiffAt (hU₀.mem_nhds (hc_U₀ hy))).mdifferentiableAt (by simp)
      rw [ContinuousLinearMap.toBilinForm_apply, cov.isCovariantDerivativeOnUniv.neg hsh_d,
        neg_apply, map_neg, neg_apply,
        hcov.isMetricCompatible.apply_covariantDerivative_sharp_eq_hom (b := b) hby u w,
        hb_par y (hc_U₀ hy)]
      simp
    have hXv_par : cov (coordVF c (0, 1, 0)) y (coordVF c ξ y) = 0 := by
      rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        (((hX_smooth (0, 1, 0)).contMDiffAt (c.open_source.mem_nhds hy)).mdifferentiableAt
          (by simp)) ((hV_glob y).mdifferentiableAt (by simp)) Filter.univ_mem
        (Filter.eventually_of_mem (c.open_source.mem_nhds hy) hXv_eq), hV_par]
      simp
    have ht := ((CovariantDerivative.isTorsionFree_iff cov).mp
      ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).2 hcov.torsion))
      (((hX_smooth (0, 1, 0)).contMDiffAt (c.open_source.mem_nhds hy)).mdifferentiableAt (by simp))
      (((hX_smooth ξ).contMDiffAt (c.open_source.mem_nhds hy)).mdifferentiableAt (by simp))
    rw [hXv_par, hX_bracket y hy (0, 1, 0) ξ, sub_zero] at ht
    exact ht
  let dcs (z : F) : F →L[ℝ] TangentSpace I (c.symm z) :=
    (mfderiv 𝓘(ℝ, F) I c.symm z).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
  let G_coord : F → F →L[ℝ] F →L[ℝ] ℝ := fun z ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun ξ ↦ (g (c.symm z) (dcs z ξ)).comp (dcs z)
        map_add' := fun ξ₁ ξ₂ ↦ ContinuousLinearMap.ext fun η ↦ by simp
        map_smul' := fun r ξ ↦ ContinuousLinearMap.ext fun η ↦ by simp }
  have hG_smooth : ContDiffOn ℝ ∞ G_coord (Metric.ball (0 : F) r) := by
    rw [← contMDiffOn_iff_contDiffOn]; intro z hz
    refine TauCeti.contMDiffWithinAt_clm_apply.mpr fun ξ ↦
      TauCeti.contMDiffWithinAt_clm_apply.mpr fun η ↦ ?_
    have hc_ball : ContMDiffOn 𝓘(ℝ, F) I ∞ c.symm (Metric.ball 0 r) := hc_tgt_eq ▸ hc_tgt
    have hg_at : ContMDiffWithinAt 𝓘(ℝ, F) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun w ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
          (c.symm w) (g (c.symm w))) (Metric.ball 0 r) z :=
      (g.contMDiff (c.symm z)).comp_contMDiffWithinAt z (hc_ball z hz)
    exact (contMDiffWithinAt_totalSpace_iff.mp (ContMDiffWithinAt.clm_bundle_apply₂ (F₃ := ℝ)
      (E₃ := Bundle.Trivial M ℝ) (b := c.symm) hg_at
      ((hc_ball.contMDiffOn_totalSpaceMk_mfderiv_apply le_rfl Metric.isOpen_ball ξ) z hz)
      ((hc_ball.contMDiffOn_totalSpaceMk_mfderiv_apply le_rfl Metric.isOpen_ball η) z hz))).2
  have hG_v_const : ∀ z ∈ Metric.ball (0 : F) r, ∀ ξ η : F,
      G_coord z ξ η = G_coord (z.1, 0, z.2.2) ξ η := fun z hz ξ η ↦
    is_const_on_Ioo_of_hasDerivAt_zero hr (fun t ↦ G_coord (z.1, t, z.2.2) ξ η) (fun t ht ↦ by
      have hwt : (z.1, t, z.2.2) ∈ c.target := hc_tgt_eq ▸ hzt_mem hz ht
      have hy_src : c.symm (z.1, t, z.2.2) ∈ c.source := c.map_target hwt
      have hd := hasDerivAt_chart_metric_vLine g hc_src hc_tgt hwt ξ η
      have hXξ_d := ((hX_smooth ξ).contMDiffAt
        (c.open_source.mem_nhds hy_src)).mdifferentiableAt (by simp)
      have hXη_d := ((hX_smooth η).contMDiffAt
        (c.open_source.mem_nhds hy_src)).mdifferentiableAt (by simp)
      rw [hcov.isMetricCompatible.mvfderiv_eq hXξ_d hXη_d (coordVF c (0, 1, 0) _),
        hcov_X_Xv _ hy_src ξ, hcov_X_Xv _ hy_src η, map_zero, zero_apply, map_zero, add_zero] at hd
      exact hd) ((mem_ball_zero_brinkmann_iff z).1 hz).2.1
  have hG_Xv : ∀ z ∈ Metric.ball (0 : F) r, ∀ ξ : F, G_coord z (0, 1, 0) ξ = -ξ.1 := fun z hz ξ ↦ by
    have hz_tgt : z ∈ c.target := hc_tgt_eq ▸ hz
    have hy_src : c.symm z ∈ c.source := c.map_target hz_tgt
    have hXv_val : mfderiv 𝓘(ℝ, F) I c.symm z (0, 1, 0) = -g.sharp (c.symm z) (b (c.symm z)) := by
      have hxv := hX_val (c.symm z) hy_src (0, 1, 0); rw [c.right_inv hz_tgt] at hxv
      rw [← hxv, hXv_eq (c.symm z) hy_src, hV_eq (c.symm z) (hc_U₂ hy_src)]
    have hdcs (w : F) : dcs z w = mfderiv 𝓘(ℝ, F) I c.symm z w := by simp [dcs]; rfl
    change g (c.symm z) (dcs z (0, 1, 0)) (dcs z ξ) = -ξ.1
    rw [hdcs, hdcs, hXv_val, map_neg, neg_apply, hsh, hb_chart z hz ξ]
  let ι_X : (Fin k → ℝ) →L[ℝ] F := (0 : (Fin k → ℝ) →L[ℝ] ℝ).prod
    ((0 : (Fin k → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Fin k → ℝ)))
  have hι_X (x : Fin k → ℝ) : ι_X x = (0, 0, x) := rfl
  let H : ℝ × (Fin k → ℝ) → ℝ := fun p ↦ G_coord (p.1, 0, p.2) (1, 0, 0) (1, 0, 0)
  let W : ℝ × (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] ℝ :=
    fun p ↦ (G_coord (p.1, 0, p.2) (1, 0, 0)).comp ι_X
  let h : ℝ × (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) →L[ℝ] ℝ :=
    fun p ↦ (G_coord (p.1, 0, p.2)).bilinearComp ι_X ι_X
  let S_box : Set (ℝ × (Fin k → ℝ)) := Set.Ioo (-r) r ×ˢ Metric.ball (0 : Fin k → ℝ) r
  have h_box_maps : Set.MapsTo (fun p : ℝ × (Fin k → ℝ) ↦ (p.1, (0 : ℝ), p.2)) S_box
      (Metric.ball (0 : F) r) := fun p hp ↦ by
    rw [mem_ball_zero_brinkmann_iff]; exact ⟨hp.1, ⟨neg_lt_zero.mpr hr, hr⟩, hp.2⟩
  have hG_box : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin k → ℝ) ↦ G_coord (p.1, 0, p.2)) S_box :=
    hG_smooth.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn h_box_maps
  have hG_form : ∀ z ∈ Metric.ball (0 : F) r, ∀ ξ η : F, G_coord z ξ η =
      brinkmannBilinForm (H (z.1, z.2.2)) (W (z.1, z.2.2)) (h (z.1, z.2.2)) ξ η := by
    intro z hz ξ η
    have hξ_sp : ξ = ξ.1 • (1, 0, 0) + ι_X ξ.2.2 + ξ.2.1 • (0, 1, 0) :=
      Prod.ext (by simp [F, hι_X]) (Prod.ext (by simp [F, hι_X]) (by ext i; simp [F, hι_X]))
    have hη_sp : η = η.1 • (1, 0, 0) + ι_X η.2.2 + η.2.1 • (0, 1, 0) :=
      Prod.ext (by simp [F, hι_X]) (Prod.ext (by simp [F, hι_X]) (by ext i; simp [F, hι_X]))
    have hSymm_z (a b : F) : G_coord z a b = G_coord z b a := g.apply_comm _ _ _
    have h3 : G_coord z (ι_X ξ.2.2) (1, 0, 0) = W (z.1, z.2.2) ξ.2.2 := by
      rw [hG_v_const z hz]; exact g.apply_comm _ _ _
    have h_1v : G_coord z (1, 0, 0) (0, 1, 0) = -1 := by
      rw [hSymm_z]; simpa using hG_Xv z hz (1, 0, 0)
    have h_xv : G_coord z (ι_X ξ.2.2) (0, 1, 0) = 0 := by
      rw [hSymm_z, hG_Xv z hz, hι_X]; simp
    have h_vx : G_coord z (0, 1, 0) (ι_X η.2.2) = 0 := by
      rw [hG_Xv z hz, hι_X]; simp
    have hH_app : H (z.1, z.2.2) = G_coord (z.1, 0, z.2.2) (1, 0, 0) (1, 0, 0) := rfl
    have hW_app (x : Fin k → ℝ) :
        W (z.1, z.2.2) x = G_coord (z.1, 0, z.2.2) (1, 0, 0) (ι_X x) := rfl
    have hh_app (x y : Fin k → ℝ) :
        h (z.1, z.2.2) x y = G_coord (z.1, 0, z.2.2) (ι_X x) (ι_X y) := rfl
    conv_lhs => rw [hξ_sp, hη_sp]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      hG_v_const z hz (1, 0, 0) (1, 0, 0), hG_v_const z hz (1, 0, 0) (ι_X η.2.2), h3,
      hG_v_const z hz (ι_X ξ.2.2) (ι_X η.2.2), h_1v, h_xv, h_vx, hG_Xv z hz (1, 0, 0),
      hG_Xv z hz (0, 1, 0), brinkmannBilinForm_apply, hH_app, hW_app, hh_app]
    ring
  refine ⟨r, c, H, W, h, hr, hc_ext, hc_src, hc_tgt, hx₀c, hcx₀, hc_tgt_eq, hc_U₀,
    (hG_box.clm_apply contDiffOn_const).clm_apply contDiffOn_const,
    fun p hp ↦ contDiffWithinAt_clm_apply.2 fun x ↦
      ((hG_box p hp).clm_apply contDiffWithinAt_const).clm_apply contDiffWithinAt_const,
    fun p hp ↦ contDiffWithinAt_clm_apply.2 fun x ↦ contDiffWithinAt_clm_apply.2 fun y ↦
      ((hG_box p hp).clm_apply contDiffWithinAt_const).clm_apply contDiffWithinAt_const,
    fun p hp ↦ ?_, hb_chart, fun z hz ξ η ↦ hG_form z hz ξ η⟩
  obtain ⟨-, hnd_p, -⟩ := brinkmannBilinForm_congr_of_chart g hc_src hc_tgt
    (hc_tgt_eq ▸ h_box_maps hp) (fun ξ η ↦ hG_form (p.1, 0, p.2) (h_box_maps hp) ξ η)
  exact ⟨⟨fun a b ↦ g.apply_comm _ _ _⟩,
    (brinkmannBilinForm_nondegenerate_iff (H p) (W p) (h p)).1 hnd_p⟩

end ForwardBrinkmann

/-! ### 3. Converse Theorem: Parallel Null 1-Form from Brinkmann Coordinates -/

section ConverseBrinkmann

/-- **Converse Brinkmann Theorem.** On any smooth extended chart `c : M ⇀ ℝ × ℝ × (Fin k → ℝ)`
in which a 1-form `b` reads as `du` and the metric `g` has `v`-independent Brinkmann form
`brinkmannBilinForm (H (z.1, z.2.2)) (W (z.1, z.2.2)) (h (z.1, z.2.2))`, `b` is smooth,
nowhere zero, null for `g`, and parallel on `c.source` for any Levi-Civita connection `cov`. -/
theorem isParallel_and_null_of_brinkmannChart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H₀ : Type*} [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H₀ M] [IsManifold I ∞ M]
    {k : ℕ} (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov : CovariantDerivative I E (TangentSpace I)} (hcov : g.IsLeviCivitaConnection cov)
    {c : OpenPartialHomeomorph M (ℝ × ℝ × (Fin k → ℝ))} (hc_ext : c.IsExtendTransChart I ∞)
    (H : ℝ × (Fin k → ℝ) → ℝ) (W : ℝ × (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] ℝ)
    (h : ℝ × (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) →L[ℝ] ℝ)
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb_coord : ∀ z ∈ c.target, ∀ ξ : ℝ × ℝ × (Fin k → ℝ),
      b (c.symm z) (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I c.symm z ξ) = ξ.1)
    (hg_coord : ∀ z ∈ c.target, ∀ ξ η : ℝ × ℝ × (Fin k → ℝ),
      g (c.symm z) (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I c.symm z ξ)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I c.symm z η) =
        brinkmannBilinForm (H (z.1, z.2.2)) (W (z.1, z.2.2)) (h (z.1, z.2.2)) ξ η) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (b y))
      c.source ∧
    (∀ y ∈ c.source, b y ≠ 0) ∧
    (∀ y ∈ c.source, g y (g.sharp y (b y)) (g.sharp y (b y)) = 0) ∧
    (∀ y ∈ c.source, cov.hom (CovariantDerivative.trivial (I := I) ℝ) b y = 0) := by
  let F := ℝ × ℝ × (Fin k → ℝ)
  obtain ⟨hc_src, hc_tgt⟩ := isExtendTransChart_contMDiffOn hc_ext
  obtain ⟨hX_val, hX_smooth, hX_bracket⟩ := coordVF_props hc_src hc_tgt
  have hbX : ∀ y ∈ c.source, ∀ a : F, b y (coordVF c a y) = a.1 := fun y hy a ↦ by
    rw [hX_val y hy a]
    have h := hb_coord (c y) (c.map_source hy) a
    let v : E := mfderiv 𝓘(ℝ, F) I c.symm (c y) a
    change b (c.symm (c y)) v = a.1 at h
    change b y v = a.1
    rwa [c.left_inv hy] at h
  have hgX : ∀ y ∈ c.source, ∀ a d : F,
      g y (coordVF c a y) (coordVF c d y) =
        brinkmannBilinForm (H ((c y).1, (c y).2.2)) (W ((c y).1, (c y).2.2))
          (h ((c y).1, (c y).2.2)) a d := fun y hy a d ↦ by
    rw [hX_val y hy a, hX_val y hy d]
    have h := hg_coord (c y) (c.map_source hy) a d
    let v : E := mfderiv 𝓘(ℝ, F) I c.symm (c y) a
    let w : E := mfderiv 𝓘(ℝ, F) I c.symm (c y) d
    change g (c.symm (c y)) v w = _ at h
    change g y v w = _
    rwa [c.left_inv hy] at h
  have hb_eq_negXv : ∀ y ∈ c.source, b y = g y (-coordVF c (0, 1, 0) y) := fun y hy ↦ by
    ext w
    obtain ⟨ξ₀, hξ⟩ := (isInvertible_mfderiv_chart_and_symm hc_src hc_tgt hy).2.1.surjective w
    let ξ : F := ξ₀; have hXw : coordVF c ξ y = w := (hX_val y hy ξ).trans hξ
    have hgv := hgX y hy (0, 1, 0) ξ
    simp only [brinkmannBilinForm_apply, zero_mul, map_zero, mul_zero, add_zero, zero_add,
      zero_apply] at hgv
    rw [← hXw, hbX y hy ξ, map_neg, neg_apply, hgv]; ring
  have hsharp_eq : ∀ y ∈ c.source, g.sharp y (b y) = -coordVF c (0, 1, 0) y :=
    fun y hy ↦ ((g.eq_sharp_iff y _ (b y)).2 fun w ↦ by rw [← hb_eq_negXv y hy]; rfl).symm
  have hb_smooth : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (CotangentMk b) c.source :=
    (g.contMDiff.contMDiffOn.clm_bundle_apply (hX_smooth (0, 1, 0)).neg_section).congr
      fun y hy ↦ TotalSpace.ext rfl (heq_of_eq (hb_eq_negXv y hy))
  refine ⟨hb_smooth, fun y hy h0 ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have h1 := hbX y hy (1, 0, 0); rw [h0, zero_apply] at h1; norm_num at h1
  · rw [hsharp_eq y hy, map_neg, map_neg, neg_apply, neg_neg, hgX y hy (0, 1, 0) (0, 1, 0)]
    simp
  · have hcov_Xv : ∀ ξ : F, cov (coordVF c (0, 1, 0)) y (coordVF c ξ y) = 0 := fun ξ ↦ by
      refine (g.nondegenerate y).1 _ fun v ↦ ?_
      obtain ⟨η₀, rfl⟩ := (isInvertible_mfderiv_chart_and_symm hc_src hc_tgt hy).2.1.surjective v
      let η : F := η₀; rw [← hX_val y hy η]
      have hXξ := ((hX_smooth ξ).contMDiffAt (c.open_source.mem_nhds hy)).mdifferentiableAt
        (by simp)
      have hXv := ((hX_smooth (0, 1, 0)).contMDiffAt (c.open_source.mem_nhds hy)).mdifferentiableAt
        (by simp)
      have hXη := ((hX_smooth η).contMDiffAt (c.open_source.mem_nhds hy)).mdifferentiableAt
        (by simp)
      have hkos := hcov.two_apply_eq_koszul hXξ hXv hXη; rw [g.koszul_apply] at hkos
      have hpair_v (a : F) :
          (fun y' ↦ g y' (coordVF c (0, 1, 0) y') (coordVF c a y')) =ᶠ[𝓝 y] fun _ ↦ -a.1 := by
        filter_upwards [c.open_source.mem_nhds hy] with y' hy'
        simpa using hgX y' hy' (0, 1, 0) a
      have hconst_d (a b' : F) (Z : Π z : M, TangentSpace I z) (k0 : ℝ)
          (hev : (fun y' ↦ g y' (coordVF c a y') (coordVF c b' y')) =ᶠ[𝓝 y] fun _ ↦ k0) :
          mvfderiv I (fun y' ↦ g y' (coordVF c a y') (coordVF c b' y')) y (Z y) = 0 := by
        rw [mvfderiv, ((hasMFDerivAt_const (I := I) (I' := 𝓘(ℝ, ℝ)) k0 y).congr_of_eventuallyEq
          hev).mfderiv]; rfl
      have hd2 : mvfderiv I (fun y' ↦ g y' (coordVF c η y') (coordVF c ξ y')) y
          (coordVF c (0, 1, 0) y) = 0 := by
        let z₀ := c y
        have hd := hasDerivAt_chart_metric_vLine g hc_src hc_tgt (c.map_source hy) η ξ
        have hc0 : (fun s : ℝ ↦ g (c.symm (z₀.1, s, z₀.2.2))
            (mfderiv 𝓘(ℝ, F) I c.symm (z₀.1, s, z₀.2.2) η)
            (mfderiv 𝓘(ℝ, F) I c.symm (z₀.1, s, z₀.2.2) ξ)) =ᶠ[𝓝 z₀.2.1] fun _ ↦
            brinkmannBilinForm (H (z₀.1, z₀.2.2)) (W (z₀.1, z₀.2.2)) (h (z₀.1, z₀.2.2)) η ξ := by
          filter_upwards [(hasFDerivAt_vLine z₀.1 z₀.2.1 z₀.2.2).continuousAt.preimage_mem_nhds
            (c.open_target.mem_nhds (c.map_source hy))] with s hs
          exact hg_coord _ hs η ξ
        have heq := hd.unique ((hasDerivAt_const z₀.2.1 _).congr_of_eventuallyEq hc0)
        have hzy : c.symm (z₀.1, z₀.2.1, z₀.2.2) = y := c.left_inv hy
        change mvfderiv I (fun y' ↦ g y' (coordVF c η y') (coordVF c ξ y'))
          (c.symm (z₀.1, z₀.2.1, z₀.2.2))
          (coordVF c (0, 1, 0) (c.symm (z₀.1, z₀.2.1, z₀.2.2))) = 0 at heq
        rwa [hzy] at heq
      rw [hconst_d (0, 1, 0) η (coordVF c ξ) (-η.1) (hpair_v η), hd2,
        hconst_d ξ (0, 1, 0) (coordVF c η) (-ξ.1)
          ((hpair_v ξ).mono fun y' hy' ↦ by dsimp only at hy' ⊢; rw [g.apply_comm]; exact hy'),
        hX_bracket y hy (0, 1, 0) η, hX_bracket y hy ξ η, hX_bracket y hy ξ (0, 1, 0)] at hkos
      simp only [map_zero, zero_apply, add_zero, sub_zero] at hkos
      change 2 * g y (cov (coordVF c (0, 1, 0)) y (coordVF c ξ y)) (coordVF c η y) = 0 at hkos
      rw [ContinuousLinearMap.toBilinForm_apply]
      linarith
    ext u w
    obtain ⟨ξ₀, rfl⟩ := (isInvertible_mfderiv_chart_and_symm hc_src hc_tgt hy).2.1.surjective u
    let ξ : F := ξ₀; rw [← hX_val y hy ξ]
    have hb_diff := (hb_smooth.contMDiffAt (c.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
    rw [← hcov.isMetricCompatible.apply_covariantDerivative_sharp_eq_hom (b := b) hb_diff
        (coordVF c ξ y) w,
      cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        (((g.contMDiffOn_sharp le_rfl hb_smooth).contMDiffAt
          (c.open_source.mem_nhds hy)).mdifferentiableAt (by simp))
        (((hX_smooth (0, 1, 0)).neg_section.contMDiffAt
          (c.open_source.mem_nhds hy)).mdifferentiableAt (by simp))
        Filter.univ_mem (Filter.eventually_of_mem (c.open_source.mem_nhds hy) hsharp_eq),
      cov.isCovariantDerivativeOnUniv.neg
        (((hX_smooth (0, 1, 0)).contMDiffAt (c.open_source.mem_nhds hy)).mdifferentiableAt
          (by simp)),
      neg_apply, hcov_Xv ξ, neg_zero, map_zero, zero_apply]
    rfl

end ConverseBrinkmann

/-! ### 4. Concrete 4D Lorentzian Brinkmann Witness -/

section Witness4D

/-- Profile function `H(u, x) = x₀²` for the concrete 4D Brinkmann metric witness. -/
def brinkmannWitness4H (p : ℝ × (Fin 2 → ℝ)) : ℝ := p.2 0 ^ 2

/-- Evaluation identity for `brinkmannWitness4H`. -/
@[simp]
theorem brinkmannWitness4H_apply (p : ℝ × (Fin 2 → ℝ)) : brinkmannWitness4H p = p.2 0 ^ 2 := by
  simp [brinkmannWitness4H]

/-- Transverse Euclidean inner product on `Fin 2 → ℝ` for the concrete 4D Brinkmann witness. -/
def brinkmannWitness4h : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ :=
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0;
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1;
  p0.smulRight p0 + p1.smulRight p1

/-- Evaluation identity for `brinkmannWitness4h`. -/
@[simp]
theorem brinkmannWitness4h_apply (a b : Fin 2 → ℝ) :
    brinkmannWitness4h a b = a 0 * b 0 + a 1 * b 1 := by
  simp [brinkmannWitness4h]

/-- Pointwise bilinear form field `-2 du dv + x₀² du² + dx₀² + dx₁²` on `ℝ × ℝ × (Fin 2 → ℝ)`. -/
def brinkmannWitness4Bilin (p : ℝ × ℝ × (Fin 2 → ℝ)) :
    (ℝ × ℝ × (Fin 2 → ℝ)) →L[ℝ] (ℝ × ℝ × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
  brinkmannBilinForm (brinkmannWitness4H (p.1, p.2.2)) 0 brinkmannWitness4h

/-- Evaluation identity for `brinkmannWitness4Bilin`. -/
@[simp, grind =]
theorem brinkmannWitness4Bilin_apply (p a b : ℝ × ℝ × (Fin 2 → ℝ)) :
    brinkmannWitness4Bilin p a b =
      -(a.1 * b.2.1 + b.1 * a.2.1) + p.2.2 0 ^ 2 * (a.1 * b.1) +
        (a.2.2 0 * b.2.2 0 + a.2.2 1 * b.2.2 1) := by
  simp [brinkmannWitness4Bilin]

/-- `brinkmannWitness4Bilin p` is symmetric at every point `p`. -/
theorem brinkmannWitness4Bilin_isSymm (p : ℝ × ℝ × (Fin 2 → ℝ)) :
    (brinkmannWitness4Bilin p).toBilinForm.IsSymm :=
  brinkmannBilinForm_isSymm _ 0 ⟨fun a b ↦ by
    simp only [ContinuousLinearMap.toBilinForm_apply, brinkmannWitness4h_apply]; ring⟩

/-- `brinkmannWitness4Bilin p` is nondegenerate at every point `p`. -/
theorem brinkmannWitness4Bilin_nondegenerate (p : ℝ × ℝ × (Fin 2 → ℝ)) :
    (brinkmannWitness4Bilin p).toBilinForm.Nondegenerate := by
  rw [brinkmannWitness4Bilin, brinkmannBilinForm_nondegenerate_iff]
  have hsep : ∀ x : Fin 2 → ℝ, (∀ y, brinkmannWitness4h x y = 0) → x = 0 := fun x hx ↦ by
    have h0 : x 0 = 0 := by simpa using hx ![1, 0]
    have h1 : x 1 = 0 := by simpa using hx ![0, 1]
    ext i; fin_cases i <;> assumption
  exact ⟨hsep, fun y hy ↦ hsep y fun x ↦ by
    simpa [brinkmannWitness4h_apply, mul_comm, add_comm] using hy x⟩

/-- Smooth 4D Lorentzian Brinkmann metric `-2 du dv + x₀² du² + dx₀² + dx₁²` on
`ℝ × ℝ × (Fin 2 → ℝ)`. -/
def brinkmannWitness4Metric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ))) (M := ℝ × ℝ × (Fin 2 → ℝ)) where
  toContMDiffSection :=
    ⟨brinkmannWitness4Bilin, by
      refine (contMDiff_hom_iff
        (V := TangentSpace 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)))
        (W := fun y ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) y →L[ℝ] ℝ)
        (fun p ↦ (brinkmannWitness4Bilin p : _))).2 fun s hs ↦ ?_
      refine (contMDiff_hom_iff
        (V := TangentSpace 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)))
        (W := Bundle.Trivial (ℝ × ℝ × (Fin 2 → ℝ)) ℝ)
        (fun p ↦ (brinkmannWitness4Bilin p (s p) : _))).2 fun t ht ↦ ?_
      have hs' : ContDiff ℝ ∞ s := contMDiff_vectorSpace_iff_contDiff.mp hs
      have ht' : ContDiff ℝ ∞ t := contMDiff_vectorSpace_iff_contDiff.mp ht
      have hval : ContDiff ℝ ∞ (fun p ↦ brinkmannWitness4Bilin p (s p) (t p)) := by
        rw [show (fun p ↦ brinkmannWitness4Bilin p (s p) (t p)) = fun p ↦
            -((s p).1 * (t p).2.1 + (t p).1 * (s p).2.1) + p.2.2 0 ^ 2 * ((s p).1 * (t p).1) +
              ((s p).2.2 0 * (t p).2.2 0 + (s p).2.2 1 * (t p).2.2 1) from
          funext fun p ↦ brinkmannWitness4Bilin_apply p (s p) (t p)]
        fun_prop
      intro x; rw [contMDiffAt_section_iff]
      simp only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply]
      exact (contMDiff_iff_contDiff.mpr hval) x⟩
  symm := brinkmannWitness4Bilin_isSymm
  nondegenerate := brinkmannWitness4Bilin_nondegenerate

/-- Evaluation identity for `brinkmannWitness4Metric`. -/
@[simp]
theorem brinkmannWitness4Metric_apply (p a b : ℝ × ℝ × (Fin 2 → ℝ)) :
    brinkmannWitness4Metric p a b = brinkmannWitness4Bilin p a b := by
  simp only [brinkmannWitness4Metric]; rfl

/-- `brinkmannWitness4Metric` is a Lorentzian metric of signature `(3, 1)`. -/
theorem isLorentzianMetric_brinkmannWitness4Metric :
    IsLorentzianMetric 3 brinkmannWitness4Metric := by
  refine isLorentzianMetric_of_signature_eq (x₀ := (0 : ℝ × ℝ × (Fin 2 → ℝ))) ?_
  let w : Fin 4 → ℝ := ![1, 1, 2, -2]
  let e : (ℝ × ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun p ↦ ![p.2.2 0, p.2.2 1, (p.1 - p.2.1) / 2, (p.1 + p.2.1) / 2]
      invFun := fun c ↦ (c 2 + c 3, c 3 - c 2, ![c 0, c 1])
      left_inv := fun p ↦ Prod.ext (by simp; ring) (Prod.ext (by simp; ring)
        (by ext i; fin_cases i <;> rfl))
      right_inv := fun c ↦ by ext i; fin_cases i <;> simp <;> ring
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r p ↦ by ext i; fin_cases i <;> simp <;> ring }
  let equiv : QuadraticMap.IsometryEquiv
      (brinkmannWitness4Metric (0 : ℝ × ℝ × (Fin 2 → ℝ))).toBilinForm.toQuadraticMap
      (QuadraticMap.weightedSumSquares ℝ w) :=
    { toLinearEquiv := e
      map_app' := fun x ↦ by
        let x' : ℝ × ℝ × (Fin 2 → ℝ) := x
        change (QuadraticMap.weightedSumSquares ℝ w) (e x') =
          brinkmannWitness4Metric (0 : ℝ × ℝ × (Fin 2 → ℝ)) x' x'
        rw [brinkmannWitness4Metric_apply, brinkmannWitness4Bilin_apply]
        simp [e, w, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four]
        ring }
  have hpos : {i : Fin 4 | 0 < w i} = ({0, 1, 2} : Set (Fin 4)) := by
    ext i; fin_cases i <;> simp [w]
  have hneg : {i : Fin 4 | w i < 0} = ({3} : Set (Fin 4)) := by
    ext i; fin_cases i <;> simp [w]
  refine Prod.ext ?_ ?_
  · rw [brinkmannWitness4Metric.signature_fst 0,
      QuadraticForm.sigPos_of_equiv_weightedSumSquares ⟨equiv⟩, hpos]; simp
  · rw [brinkmannWitness4Metric.signature_snd 0,
      QuadraticForm.sigNeg_of_equiv_weightedSumSquares ⟨equiv⟩, hneg]; simp

/-- **Concrete 4D Brinkmann Witness.** On `ℝ × ℝ × (Fin 2 → ℝ)` with `brinkmannWitness4Metric`,
`IsLorentzianMetric 3` holds and `b = du` is everywhere smooth, nowhere zero, null, and parallel
for the Levi-Civita connection. -/
theorem brinkmannWitness4Metric_witness :
    let cov := brinkmannWitness4Metric.leviCivitaConnection
    let b : (p : ℝ × ℝ × (Fin 2 → ℝ)) → TangentSpace 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) p →L[ℝ] ℝ :=
      fun _ ↦ ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin 2 → ℝ))
    IsLorentzianMetric 3 brinkmannWitness4Metric ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ))
        (𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)).prod 𝓘(ℝ, (ℝ × ℝ × (Fin 2 → ℝ)) →L[ℝ] ℝ)) ∞
        (fun p ↦ TotalSpace.mk' ((ℝ × ℝ × (Fin 2 → ℝ)) →L[ℝ] ℝ)
          (E := fun z ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) z →L[ℝ] ℝ) p (b p)) ∧
      (∀ p : ℝ × ℝ × (Fin 2 → ℝ), b p ≠ 0) ∧
      (∀ p : ℝ × ℝ × (Fin 2 → ℝ),
        brinkmannWitness4Metric p (brinkmannWitness4Metric.sharp p (b p))
          (brinkmannWitness4Metric.sharp p (b p)) = 0) ∧
      (∀ p : ℝ × ℝ × (Fin 2 → ℝ), cov.hom (CovariantDerivative.trivial ℝ) b p = 0) := by
  let F := ℝ × ℝ × (Fin 2 → ℝ)
  let c := (OpenPartialHomeomorph.refl F).extendTrans 𝓘(ℝ, F) (Homeomorph.refl F)
  have hc_ext : c.IsExtendTransChart 𝓘(ℝ, F) ∞ :=
    OpenPartialHomeomorph.isExtendTransChart_extendTrans
      (contDiffGroupoid ∞ 𝓘(ℝ, F)).id_mem_maximalAtlas contDiff_id contDiff_id
  let b : (p : F) → TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ :=
    fun _ ↦ ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin 2 → ℝ))
  have hc_src : c.source = Set.univ := by simp [c]
  have hc_symm : (c.symm : F → F) = id := funext fun z ↦ by simp [c]
  obtain ⟨hb_sm, hb_ne, hb_null, hb_par⟩ := isParallel_and_null_of_brinkmannChart (b := b)
    brinkmannWitness4Metric brinkmannWitness4Metric.isLeviCivitaConnection_leviCivitaConnection
    hc_ext brinkmannWitness4H (fun _ ↦ 0) (fun _ ↦ brinkmannWitness4h)
    (fun z _ ξ ↦ by
      have hmf : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) c.symm z = ContinuousLinearMap.id ℝ _ := by
        rw [hc_symm, mfderiv_id]
      rw [hmf]; rfl)
    (fun z _ ξ η ↦ by
      have hmf : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) c.symm z = ContinuousLinearMap.id ℝ _ := by
        rw [hc_symm, mfderiv_id]
      rw [hmf, hc_symm]; rfl)
  rw [hc_src] at hb_sm hb_ne hb_null hb_par
  exact ⟨isLorentzianMetric_brinkmannWitness4Metric, contMDiffOn_univ.mp hb_sm,
    fun p ↦ hb_ne p trivial, fun p ↦ hb_null p trivial, fun p ↦ hb_par p trivial⟩

end Witness4D

end PseudoRiemannian

end
