module

public import PaperLib.Geometry.PseudoRiemannian.PpWaveRicci

import PaperLib.Geometry.PseudoRiemannian.ParallelRicciFlat
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Signature
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Four-Dimensional Ricci-Flat Brinkmann Metrics and pp-Wave Normal Form

Local pp-wave normal-form coordinates for four-dimensional Ricci-flat Lorentzian manifolds
admitting a Brinkmann chart (equivalently, a parallel nowhere-vanishing null 1-form), under
standard Lean axioms:

1. **Forward pp-wave normal-form theorem
   (`PseudoRiemannian.exists_ppWaveChart_of_ricciFlat_brinkmannChart`)**: any 4D Ricci-flat
   Lorentzian Brinkmann chart locally transforms via transverse surface flattening, a
   `u`-dependent rotation killing the spatially constant curl `ω(u)`, and a null coordinate shift
   `v̄ = v - φ(u, x)` into a smooth pp-wave chart `c` onto `Metric.ball 0 r` with `b = du`,
   `g = ppWaveBilinForm (H(u, x))`, and `∂_0² H + ∂_1² H = 0`, together with the one-shot
   parallel null 1-form corollary
   `PseudoRiemannian.exists_ppWaveChart_of_ricciFlat_parallel_null_oneForm`.
2. **Converse theorem (`PseudoRiemannian.ricciTensor_eq_zero_and_parallel_null_of_ppWaveChart`)**:
   any smooth pp-wave chart with transversely harmonic `H` yields a smooth nowhere-zero parallel
   null 1-form `b` and vanishing Ricci tensor on the chart source.
3. **Non-flat gravitational pp-wave witness (`PseudoRiemannian.ppWaveWitness4Metric`)**:
   explicit 4D Lorentzian pp-wave with `H(u, x) = x₀² - x₁²`, proving parallel null `b = du`,
   vanishing Ricci tensor everywhere, and everywhere nonzero Riemann curvature tensor.

## References

* Sjors Heefer, *Berwald m-Kropina spaces of arbitrary signature: Metrizability and
  Ricci-flatness*, arXiv:2407.00094 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Module Set TopologicalSpace VectorField
open scoped ContDiff Interval Manifold Topology

namespace PseudoRiemannian

open TauCeti.Manifold

/-! ### 1. Chart Reparameterization and Bilinear Pullback Helpers -/

section Helpers

private abbrev F4 := ℝ × ℝ × (Fin 2 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H₀ : Type*} [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₀ M]

private theorem mem_ball_zero_4_iff {r : ℝ} (z : F4) :
    z ∈ Metric.ball (0 : F4) r ↔
      z.1 ∈ Set.Ioo (-r) r ∧ z.2.1 ∈ Set.Ioo (-r) r ∧ z.2.2 ∈ Metric.ball (0 : Fin 2 → ℝ) r := by
  simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs,
    abs_lt, Set.mem_Ioo]

private theorem isExtendTransChart_contMDiffOn [I.Boundaryless]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {c : OpenPartialHomeomorph M F}
    (hc : c.IsExtendTransChart I ∞) :
    ContMDiffOn I 𝓘(ℝ, F) ∞ c c.source ∧ ContMDiffOn 𝓘(ℝ, F) I ∞ c.symm c.target := by
  obtain ⟨c₀, Ψ, hc₀, hΨ, hΨ', rfl⟩ := OpenPartialHomeomorph.isExtendTransChart_iff.mp hc
  exact ⟨c₀.contMDiffOn_extendTrans hc₀ hΨ.contDiffOn,
    c₀.contMDiffOn_extendTrans_symm hc₀ hΨ'.contDiffOn⟩

private theorem mfderiv_chart_symm_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : OpenPartialHomeomorph M F} (hc_src : ContMDiffOn I 𝓘(ℝ, F) ∞ c c.source)
    (hc_tgt : ContMDiffOn 𝓘(ℝ, F) I ∞ c.symm c.target) {y : M} (hy : y ∈ c.source)
    (u : TangentSpace I y) :
    mfderiv 𝓘(ℝ, F) I c.symm (c y) (mfderiv I 𝓘(ℝ, F) c y u) = u := by
  have hc_d := (hc_src.contMDiffAt (c.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hcs_d := (hc_tgt.contMDiffAt (c.open_target.mem_nhds (c.map_source hy))).mdifferentiableAt
    (by simp)
  exact DFunLike.congr_fun
    ((((hcs_d.hasMFDerivAt.comp y hc_d.hasMFDerivAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (c.open_source.mem_nhds hy) fun _ hy' ↦
        (c.left_inv hy').symm)).mfderiv).symm.trans (hasMFDerivAt_id y).mfderiv) u

private theorem isExtendTransChart_trans_of_contDiffOn [I.Boundaryless] [IsManifold I ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : OpenPartialHomeomorph M F} (hc : c.IsExtendTransChart I ∞)
    (Φ : OpenPartialHomeomorph F F)
    (hΦ : ContDiffOn ℝ ∞ Φ Φ.source) (hΦ' : ContDiffOn ℝ ∞ Φ.symm Φ.target) :
    (c.trans Φ).IsExtendTransChart I ∞ := by
  obtain ⟨c₀, Ψ, hc₀, hΨ, hΨ', rfl⟩ := OpenPartialHomeomorph.isExtendTransChart_iff.mp hc
  let Φ_E : OpenPartialHomeomorph E E :=
    (Ψ.toOpenPartialHomeomorph.trans Φ).trans Ψ.symm.toOpenPartialHomeomorph
  have hΦ_E_src : Φ_E.source = {x : E | Ψ x ∈ Φ.source} := by ext x; simp [Φ_E]
  have hΦ_E_tgt : Φ_E.target = {y : E | Ψ y ∈ Φ.target} := by ext y; simp [Φ_E]
  have hΦ_E_atlas : Φ_E ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ E :=
    Φ_E.mem_maximalAtlas_of_contMDiffOn
      (contMDiffOn_iff_contDiffOn.mpr
        (hΨ'.comp_contDiffOn (hΦ.comp hΨ.contDiffOn fun _ hx ↦ by rwa [hΦ_E_src] at hx)))
      (contMDiffOn_iff_contDiffOn.mpr
        (hΨ'.comp_contDiffOn (hΦ'.comp hΨ.contDiffOn fun _ hy ↦ by rwa [hΦ_E_tgt] at hy)))
  let c₁ : OpenPartialHomeomorph M H₀ :=
    ((c₀.transHomeomorph I.toHomeomorph).trans Φ_E).transHomeomorph I.toHomeomorph.symm
  have hI_r (x : E) : I (I.symm x) = x := I.right_inv (I.range_eq_univ ▸ Set.mem_univ x)
  have hc₁_src : c₁.source = c₀.source ∩ (fun y ↦ I (c₀ y)) ⁻¹' Φ_E.source := by
    ext y; simp [c₁, OpenPartialHomeomorph.transHomeomorph]
  have hc₁_tgt : c₁.target =
      {z : H₀ | I z ∈ Φ_E.target ∧ I.symm (Φ_E.symm (I z)) ∈ c₀.target} := by
    ext z; simp [c₁, OpenPartialHomeomorph.transHomeomorph]
  have hc₁_atlas : c₁ ∈ IsManifold.maximalAtlas I ∞ M := c₁.mem_maximalAtlas_of_contMDiffOn
    ((I.contMDiffOn_symm.comp ((contMDiffOn_of_mem_maximalAtlas hΦ_E_atlas).comp
        ((I.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hc₀)).mono
          (by rw [hc₁_src]; exact Set.inter_subset_left))
        fun _ hy ↦ (hc₁_src ▸ hy).2)
      fun _ _ ↦ by simp [I.range_eq_univ]).congr fun _ _ ↦ rfl)
    (((contMDiffOn_symm_of_mem_maximalAtlas hc₀).comp (I.contMDiffOn_symm.comp
        ((contMDiffOn_symm_of_mem_maximalAtlas hΦ_E_atlas).comp I.contMDiff.contMDiffOn
          fun _ hz ↦ (hc₁_tgt ▸ hz).1)
        fun _ _ ↦ by simp [I.range_eq_univ])
      fun _ hz ↦ (hc₁_tgt ▸ hz).2).congr fun _ _ ↦ rfl)
  rw [show (c₀.extendTrans I Ψ).trans Φ = c₁.extendTrans I Ψ from OpenPartialHomeomorph.ext _ _
    (fun _ ↦ by simp [OpenPartialHomeomorph.extendTrans_apply, c₁, Φ_E, hI_r])
    (fun _ ↦ by simp [OpenPartialHomeomorph.extendTrans_symm_apply, c₁, Φ_E, hI_r])
    (by rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.extendTrans_source,
          OpenPartialHomeomorph.extendTrans_source, hc₁_src]; ext y; simp [hΦ_E_src])]
  exact OpenPartialHomeomorph.isExtendTransChart_extendTrans hc₁_atlas hΨ hΨ'

private theorem trans_chart_coord_pullback {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : OpenPartialHomeomorph M F} (hc_tgt : ContMDiffOn 𝓘(ℝ, F) I ∞ c.symm c.target)
    (Φ : OpenPartialHomeomorph F F) (hΦ' : ContDiffOn ℝ ∞ Φ.symm Φ.target)
    {z : F} (hz : z ∈ (c.trans Φ).target) :
    Φ.symm z ∈ c.target ∧ ∀ ξ : F,
      mfderiv 𝓘(ℝ, F) I (c.trans Φ).symm z ξ =
        mfderiv 𝓘(ℝ, F) I c.symm (Φ.symm z) (fderiv ℝ Φ.symm z ξ) := by
  rw [OpenPartialHomeomorph.trans_target] at hz
  have hcs_d := (hc_tgt.contMDiffAt (c.open_target.mem_nhds hz.2)).mdifferentiableAt (by simp)
  have hΦs_d := (hΦ'.contDiffAt (Φ.open_target.mem_nhds hz.1)).differentiableAt (by simp)
  exact ⟨hz.2, fun ξ ↦ DFunLike.congr_fun
    (hcs_d.hasMFDerivAt.comp z hΦs_d.hasFDerivAt.hasMFDerivAt).mfderiv ξ⟩

private theorem trans_chart_du_pullback
    {c : OpenPartialHomeomorph M F4} (hc_tgt : ContMDiffOn 𝓘(ℝ, F4) I ∞ c.symm c.target)
    (Φ : OpenPartialHomeomorph F4 F4) (hΦ' : ContDiffOn ℝ ∞ Φ.symm Φ.target)
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ∀ w ∈ c.target, ∀ ξ : F4, b (c.symm w) (mfderiv 𝓘(ℝ, F4) I c.symm w ξ) = ξ.1)
    {z : F4} (hz : z ∈ (c.trans Φ).target)
    (hdu : HasFDerivAt (fun w : F4 ↦ (Φ.symm w).1)
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin 2 → ℝ))) z) (ξ : F4) :
    b ((c.trans Φ).symm z) (mfderiv 𝓘(ℝ, F4) I (c.trans Φ).symm z ξ) = ξ.1 := by
  obtain ⟨hzc, hmf⟩ := trans_chart_coord_pullback hc_tgt Φ hΦ' hz
  rw [OpenPartialHomeomorph.trans_target] at hz
  have hΦ_d := (hΦ'.contDiffAt (Φ.open_target.mem_nhds hz.1)).differentiableAt (by simp)
  rw [hmf ξ]; exact (hb (Φ.symm z) hzc (fderiv ℝ Φ.symm z ξ)).trans
    (congrArg (fun L : F4 →L[ℝ] ℝ ↦ L ξ) (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ)
      (F := ℝ × (Fin 2 → ℝ))).comp z hΦ_d.hasFDerivAt).unique hdu))

private theorem trans_chart_metric_pullback [IsManifold I ∞ M]
    {c : OpenPartialHomeomorph M F4} (hc_tgt : ContMDiffOn 𝓘(ℝ, F4) I ∞ c.symm c.target)
    (Φ : OpenPartialHomeomorph F4 F4) (hΦ' : ContDiffOn ℝ ∞ Φ.symm Φ.target)
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {G : F4 → F4 →L[ℝ] F4 →L[ℝ] ℝ}
    (hg : ∀ w ∈ c.target, ∀ ξ η : F4,
      g (c.symm w) (mfderiv 𝓘(ℝ, F4) I c.symm w ξ) (mfderiv 𝓘(ℝ, F4) I c.symm w η) = G w ξ η)
    {z : F4} (hz : z ∈ (c.trans Φ).target) (ξ η : F4) :
    g ((c.trans Φ).symm z) (mfderiv 𝓘(ℝ, F4) I (c.trans Φ).symm z ξ)
      (mfderiv 𝓘(ℝ, F4) I (c.trans Φ).symm z η) =
      G (Φ.symm z) (fderiv ℝ Φ.symm z ξ) (fderiv ℝ Φ.symm z η) := by
  obtain ⟨hzc, hmf⟩ := trans_chart_coord_pullback hc_tgt Φ hΦ' hz
  rw [hmf ξ, hmf η]; exact hg (Φ.symm z) hzc (fderiv ℝ Φ.symm z ξ) (fderiv ℝ Φ.symm z η)

private theorem fderiv_ux_split {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {F : ℝ × (Fin 2 → ℝ) → α} {z : F4} (hF : DifferentiableAt ℝ F (z.1, z.2.2)) (w : F4) :
    fderiv ℝ F (z.1, z.2.2) (w.1, w.2.2) =
      w.1 • fderiv ℝ (fun t ↦ F (t, z.2.2)) z.1 1 +
        fderiv ℝ (fun y' ↦ F (z.1, y')) z.2.2 w.2.2 := by
  have hA : fderiv ℝ (fun t ↦ F (t, z.2.2)) z.1 =
      (fderiv ℝ F (z.1, z.2.2)).comp ((ContinuousLinearMap.id ℝ ℝ).prod 0) :=
    (hF.hasFDerivAt.comp z.1
      ((hasFDerivAt_id (𝕜 := ℝ) z.1).prodMk (hasFDerivAt_const z.2.2 z.1))).fderiv
  have hJ : fderiv ℝ (fun y' ↦ F (z.1, y')) z.2.2 =
      (fderiv ℝ F (z.1, z.2.2)).comp
        ((0 : (Fin 2 → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Fin 2 → ℝ))) :=
    (hF.hasFDerivAt.comp z.2.2
      ((hasFDerivAt_const z.1 z.2.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) z.2.2))).fderiv
  rw [show (w.1, w.2.2) = w.1 • ((1 : ℝ), (0 : Fin 2 → ℝ)) + (0, w.2.2) by ext <;> simp,
    map_add, map_smul, hA, hJ]; simp

private abbrev p1F4 : F4 →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin 2 → ℝ))

private abbrev p2F4 : F4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin 2 → ℝ)))

private abbrev p3F4 : F4 →L[ℝ] Fin 2 → ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin 2 → ℝ)))

private theorem fderiv_f4_transverse {F : ℝ × (Fin 2 → ℝ) → Fin 2 → ℝ} {z : F4}
    (hF : DifferentiableAt ℝ F (z.1, z.2.2)) (w : F4) :
    fderiv ℝ (fun w' : F4 ↦ ((w'.1, w'.2.1, F (w'.1, w'.2.2)) : F4)) z w =
      (w.1, w.2.1, w.1 • fderiv ℝ (fun t ↦ F (t, z.2.2)) z.1 1 +
        fderiv ℝ (fun y' ↦ F (z.1, y')) z.2.2 w.2.2) := by
  have htot : fderiv ℝ (fun w' : F4 ↦ ((w'.1, w'.2.1, F (w'.1, w'.2.2)) : F4)) z =
      p1F4.prod (p2F4.prod ((fderiv ℝ F (z.1, z.2.2)).comp (p1F4.prod p3F4))) :=
    (p1F4.hasFDerivAt.prodMk (p2F4.hasFDerivAt.prodMk
      (hF.hasFDerivAt.comp z (p1F4.hasFDerivAt.prodMk p3F4.hasFDerivAt)))).fderiv
  rw [htot]; exact Prod.ext rfl (Prod.ext rfl (fderiv_ux_split hF w))

private theorem fderiv_f4_vshift {F : ℝ × (Fin 2 → ℝ) → ℝ} {z : F4}
    (hF : DifferentiableAt ℝ F (z.1, z.2.2)) (w : F4) :
    fderiv ℝ (fun w' : F4 ↦ ((w'.1, w'.2.1 + F (w'.1, w'.2.2), w'.2.2) : F4)) z w =
      (w.1, w.2.1 + w.1 * fderiv ℝ (fun t ↦ F (t, z.2.2)) z.1 1 +
        fderiv ℝ (fun y' ↦ F (z.1, y')) z.2.2 w.2.2, w.2.2) := by
  have htot : fderiv ℝ (fun w' : F4 ↦ ((w'.1, w'.2.1 + F (w'.1, w'.2.2), w'.2.2) : F4)) z =
      p1F4.prod ((p2F4 + (fderiv ℝ F (z.1, z.2.2)).comp (p1F4.prod p3F4)).prod p3F4) :=
    (p1F4.hasFDerivAt.prodMk ((p2F4.hasFDerivAt.add
      (hF.hasFDerivAt.comp z (p1F4.hasFDerivAt.prodMk p3F4.hasFDerivAt))).prodMk
      p3F4.hasFDerivAt)).fderiv
  rw [htot]; refine Prod.ext rfl (Prod.ext ?_ rfl)
  change w.2.1 + fderiv ℝ F (z.1, z.2.2) (w.1, w.2.2) = _
  rw [fderiv_ux_split hF w, smul_eq_mul]; ring

private def mkBallChart (D : Set F4) (hD : IsOpen D) (r : ℝ)
    (toF invF : F4 → F4)
    (hto : ContDiffOn ℝ ∞ toF D) (hinv : ContDiffOn ℝ ∞ invF (Metric.ball 0 r))
    (hmt : ∀ z ∈ Metric.ball (0 : F4) r, invF z ∈ D ∧ toF (invF z) ∈ Metric.ball 0 r)
    (hli : ∀ z ∈ D, toF z ∈ Metric.ball 0 r → invF (toF z) = z)
    (hri : ∀ z ∈ Metric.ball (0 : F4) r, toF (invF z) = z) :
    OpenPartialHomeomorph F4 F4 where
  toFun := toF; invFun := invF
  source := D ∩ toF ⁻¹' Metric.ball 0 r; target := Metric.ball 0 r
  map_source' := fun _ hz ↦ hz.2; map_target' := fun z hz ↦ hmt z hz
  left_inv' := fun z hz ↦ hli z hz.1 hz.2; right_inv' := fun z hz ↦ hri z hz
  open_source := hto.continuousOn.isOpen_inter_preimage hD Metric.isOpen_ball
  open_target := Metric.isOpen_ball
  continuousOn_toFun := hto.continuousOn.mono Set.inter_subset_left
  continuousOn_invFun := hinv.continuousOn

private theorem brinkmannBilinForm_comp_fderiv_transverse
    (H : ℝ) (W : (Fin 2 → ℝ) →L[ℝ] ℝ) (h : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ)
    (hh_symm : h.toBilinForm.IsSymm) (A : Fin 2 → ℝ) (J : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))
    (L : F4 →L[ℝ] F4) (hL : ∀ ξ : F4, L ξ = (ξ.1, ξ.2.1, ξ.1 • A + J ξ.2.2)) (ξ η : F4) :
    brinkmannBilinForm H W h (L ξ) (L η) =
      brinkmannBilinForm (H + 2 * W A + h A A) (W.comp J + (h A).comp J)
        (h.bilinearComp J J) ξ η := by
  rw [hL ξ, hL η]
  simp only [brinkmannBilinForm_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.bilinearComp_apply, map_add, map_smul, smul_apply, smul_eq_mul]
  rw [show h (J ξ.2.2) A = h A (J ξ.2.2) from hh_symm.eq _ _]; ring

private theorem contDiffOn_chart_metric_G [I.Boundaryless]
    [IsManifold I ∞ M] (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {c : OpenPartialHomeomorph M F} (hc_ext : c.IsExtendTransChart I ∞)
    {s : Set F} (hs : s ⊆ c.target) {G : F → F →L[ℝ] F →L[ℝ] ℝ}
    (hg_coord : ∀ z ∈ s, ∀ ξ η : F,
      g (c.symm z) (mfderiv 𝓘(ℝ, F) I c.symm z ξ) (mfderiv 𝓘(ℝ, F) I c.symm z η) = G z ξ η) :
    ContDiffOn ℝ ∞ G s := by
  obtain ⟨-, hc_tgt⟩ := isExtendTransChart_contMDiffOn hc_ext
  rw [← contMDiffOn_iff_contDiffOn]
  intro z hz
  refine TauCeti.contMDiffWithinAt_clm_apply.mpr fun ξ ↦
    TauCeti.contMDiffWithinAt_clm_apply.mpr fun η ↦ ?_
  have hg_at : ContMDiffWithinAt 𝓘(ℝ, F) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun w ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        (c.symm w) (g (c.symm w))) s z :=
    (g.contMDiff (c.symm z)).comp_contMDiffWithinAt z ((hc_tgt.mono hs) z hz)
  have hval := (contMDiffWithinAt_totalSpace_iff.mp
    (ContMDiffWithinAt.clm_bundle_apply₂ (F₃ := ℝ)
      (E₃ := Bundle.Trivial M ℝ) (b := c.symm) hg_at
    (((hc_tgt.contMDiffOn_totalSpaceMk_mfderiv_apply (m := ∞) (by simp)
      c.open_target ξ) z (hs hz)).mono hs)
    (((hc_tgt.contMDiffOn_totalSpaceMk_mfderiv_apply (m := ∞) (by simp)
      c.open_target η) z (hs hz)).mono hs))).2
  exact hval.congr (fun w hw ↦ (hg_coord w hw ξ η).symm) (hg_coord z hz ξ η).symm

private theorem chartMetric_brinkmann_props [I.Boundaryless]
    [IsManifold I ∞ M] (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hlor : IsLorentzianMetric 3 g) {c : OpenPartialHomeomorph M F4}
    (hc_ext : c.IsExtendTransChart I ∞) {r : ℝ} (hr : 0 < r)
    (hc_tgt_eq : c.target = Metric.ball 0 r)
    (H : ℝ × (Fin 2 → ℝ) → ℝ) (W : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ)
    (h : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ)
    (hg_coord : ∀ z ∈ Metric.ball (0 : F4) r, ∀ ξ η : F4,
      g (c.symm z) (mfderiv 𝓘(ℝ, F4) I c.symm z ξ) (mfderiv 𝓘(ℝ, F4) I c.symm z η) =
        brinkmannBilinForm (H (z.1, z.2.2)) (W (z.1, z.2.2)) (h (z.1, z.2.2)) ξ η) :
    ContDiffOn ℝ ∞ H (Set.Ioo (-r) r ×ˢ Metric.ball (0 : Fin 2 → ℝ) r) ∧
      ContDiffOn ℝ ∞ W (Set.Ioo (-r) r ×ˢ Metric.ball (0 : Fin 2 → ℝ) r) ∧
      ContDiffOn ℝ ∞ h (Set.Ioo (-r) r ×ˢ Metric.ball (0 : Fin 2 → ℝ) r) ∧
      (∀ p ∈ Set.Ioo (-r) r ×ˢ Metric.ball (0 : Fin 2 → ℝ) r,
        (h p).toBilinForm.IsSymm ∧ (∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < h p v v)) := by
  let S : Set (ℝ × (Fin 2 → ℝ)) := Set.Ioo (-r) r ×ˢ Metric.ball (0 : Fin 2 → ℝ) r
  let G : F4 → F4 →L[ℝ] F4 →L[ℝ] ℝ :=
    fun z ↦ brinkmannBilinForm (H (z.1, z.2.2)) (W (z.1, z.2.2)) (h (z.1, z.2.2))
  have hmaps : Set.MapsTo (fun p : ℝ × (Fin 2 → ℝ) ↦ ((p.1, 0, p.2) : F4)) S
      (Metric.ball (0 : F4) r) := fun _ hp ↦
    (mem_ball_zero_4_iff _).2 ⟨hp.1, ⟨neg_lt_zero.mpr hr, hr⟩, hp.2⟩
  have hG_S : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) ↦ G (p.1, 0, p.2)) S :=
    (contDiffOn_chart_metric_G g hc_ext (hc_tgt_eq ▸ Subset.rfl) hg_coord).comp
      (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn hmaps
  refine ⟨((hG_S.clm_apply (contDiffOn_const (c := ((1, 0, 0) : F4)))).clm_apply
      (contDiffOn_const (c := ((1, 0, 0) : F4)))).congr fun _ _ ↦ by simp [G],
    fun p hp ↦ contDiffWithinAt_clm_apply.2 fun a ↦
      (((hG_S p hp).clm_apply (contDiffWithinAt_const (c := ((1, 0, 0) : F4)))).clm_apply
        (contDiffWithinAt_const (c := ((0, 0, a) : F4)))).congr
        (fun _ _ ↦ by simp [G]) (by simp [G]),
    fun p hp ↦ contDiffWithinAt_clm_apply.2 fun a ↦ contDiffWithinAt_clm_apply.2 fun b ↦
      (((hG_S p hp).clm_apply (contDiffWithinAt_const (c := ((0, 0, a) : F4)))).clm_apply
        (contDiffWithinAt_const (c := ((0, 0, b) : F4)))).congr
        (fun _ _ ↦ by simp [G]) (by simp [G]),
    fun p hp ↦ ⟨⟨fun a b ↦ ?_⟩, brinkmannBilinForm_h_posDef_of_isLorentzianMetric_chart
      g hlor hc_ext (hc_tgt_eq.symm ▸ hmaps hp) (hg_coord _ (hmaps hp))⟩⟩
  have ha := hg_coord (p.1, 0, p.2) (hmaps hp) (0, 0, a) (0, 0, b)
  have hb := hg_coord (p.1, 0, p.2) (hmaps hp) (0, 0, b) (0, 0, a)
  simp only [brinkmannBilinForm_apply, zero_mul, mul_zero, add_zero, neg_zero, zero_add] at ha hb
  rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply, ← ha, ← hb]
  exact g.apply_comm _ _ _

private theorem coordRicci_zero_at_ball [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M] (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov : CovariantDerivative I E (TangentSpace I)} [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsLeviCivitaConnection cov) {r : ℝ} (hr : 0 < r) {c : OpenPartialHomeomorph M F4}
    (hc_ext : c.IsExtendTransChart I ∞) (hc_tgt : c.target = Metric.ball 0 r)
    {G : F4 → F4 →L[ℝ] F4 →L[ℝ] ℝ}
    (hg : ∀ z ∈ Metric.ball (0 : F4) r, ∀ ξ η : F4,
      g (c.symm z) (mfderiv 𝓘(ℝ, F4) I c.symm z ξ) (mfderiv 𝓘(ℝ, F4) I c.symm z η) = G z ξ η)
    (hric : ∀ y ∈ c.source, cov.ricciTensor y = 0) {u : ℝ} (hu : u ∈ Set.Ioo (-r) r)
    {x : Fin 2 → ℝ} (hx : x ∈ Metric.ball (0 : Fin 2 → ℝ) r) :
    coordRicci G (u, 0, x) = 0 := by
  obtain ⟨hc_src, hc_tgt_sm⟩ := isExtendTransChart_contMDiffOn hc_ext
  have hz : ((u, 0, x) : F4) ∈ c.target :=
    hc_tgt.symm ▸ (mem_ball_zero_4_iff _).2 ⟨hu, ⟨neg_lt_zero.mpr hr, hr⟩, hx⟩
  have hr0 := (ricciTensor_eq_zero_iff_coordRicci_eq_zero_of_chart g hcov hc_src hc_tgt_sm
    (fun z hz' ↦ hg z (hc_tgt ▸ hz')) (c.map_target hz)).mp (hric _ (c.map_target hz))
  rwa [c.right_inv hz] at hr0

end Helpers

/-! ### 2. Forward Reduction Steps: Shift, Flattening, Curl Removal, Shift Removal -/

section ReductionSteps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H₀ : Type*} [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₀ M] [IsManifold I ∞ M]

private abbrev uxDom (r : ℝ) : Set (ℝ × (Fin 2 → ℝ)) :=
  Set.Ioo (-r) r ×ˢ Metric.ball (0 : Fin 2 → ℝ) r

private def IsBrinkmannBall (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (b : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x₀ : M) (r : ℝ)
    (c : OpenPartialHomeomorph M F4) (H : ℝ × (Fin 2 → ℝ) → ℝ)
    (W : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ)
    (h : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ) : Prop :=
  0 < r ∧ c.IsExtendTransChart I ∞ ∧ x₀ ∈ c.source ∧ c x₀ = 0 ∧
    c.target = Metric.ball 0 r ∧ ContDiffOn ℝ ∞ H (uxDom r) ∧ ContDiffOn ℝ ∞ W (uxDom r) ∧
    (∀ z ∈ Metric.ball (0 : F4) r, ∀ ξ : F4,
      b (c.symm z) (mfderiv 𝓘(ℝ, F4) I c.symm z ξ) = ξ.1) ∧
    (∀ z ∈ Metric.ball (0 : F4) r, ∀ ξ η : F4,
      g (c.symm z) (mfderiv 𝓘(ℝ, F4) I c.symm z ξ) (mfderiv 𝓘(ℝ, F4) I c.symm z η) =
        brinkmannBilinForm (H (z.1, z.2.2)) (W (z.1, z.2.2)) (h (z.1, z.2.2)) ξ η)

private def rot2DCLM (α : ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ ![Real.cos α * y 0 - Real.sin α * y 1,
        Real.sin α * y 0 + Real.cos α * y 1]
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r a ↦ by ext i; fin_cases i <;> simp <;> ring }

private theorem rot2DCLM_apply_zero (α : ℝ) (y : Fin 2 → ℝ) :
    rot2DCLM α y 0 = Real.cos α * y 0 - Real.sin α * y 1 := rfl

private theorem rot2DCLM_apply_one (α : ℝ) (y : Fin 2 → ℝ) :
    rot2DCLM α y 1 = Real.sin α * y 0 + Real.cos α * y 1 := rfl

private def rot90 (y : Fin 2 → ℝ) : Fin 2 → ℝ := ![-y 1, y 0]

private theorem rot2DCLM_add (α β : ℝ) (y : Fin 2 → ℝ) :
    rot2DCLM α (rot2DCLM β y) = rot2DCLM (α + β) y := by
  ext i; fin_cases i <;>
    simp [rot2DCLM_apply_zero, rot2DCLM_apply_one, Real.cos_add, Real.sin_add] <;> ring

private theorem rot2DCLM_zero (y : Fin 2 → ℝ) : rot2DCLM 0 y = y := by
  ext i; fin_cases i <;> simp [rot2DCLM_apply_zero, rot2DCLM_apply_one]

private theorem rot2DCLM_norm_lt {α r : ℝ} {y : Fin 2 → ℝ}
    (hy : y ∈ Metric.ball (0 : Fin 2 → ℝ) r) :
    rot2DCLM α y ∈ Metric.ball (0 : Fin 2 → ℝ) (2 * r) := by
  have hr : 0 < r := Metric.pos_of_mem_ball hy
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr] at hy
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by positivity)]
  have h0 : |y 0| < r := by simpa [Real.norm_eq_abs] using hy 0
  have h1 : |y 1| < r := by simpa [Real.norm_eq_abs] using hy 1
  intro i; fin_cases i
  · simp only [Fin.zero_eta, rot2DCLM_apply_zero, Real.norm_eq_abs]
    have := abs_sub (Real.cos α * y 0) (Real.sin α * y 1); rw [abs_mul, abs_mul] at this
    nlinarith [Real.abs_cos_le_one α, Real.abs_sin_le_one α, abs_nonneg (y 0), abs_nonneg (y 1)]
  · simp only [Fin.mk_one, rot2DCLM_apply_one, Real.norm_eq_abs]
    have := abs_add_le (Real.sin α * y 0) (Real.cos α * y 1); rw [abs_mul, abs_mul] at this
    nlinarith [Real.abs_cos_le_one α, Real.abs_sin_le_one α, abs_nonneg (y 0), abs_nonneg (y 1)]

private theorem euclideanBilin2D_rot2DCLM (α : ℝ) (a b : Fin 2 → ℝ) :
    euclideanBilin2D (rot2DCLM α a) (rot2DCLM α b) = euclideanBilin2D a b := by
  simp only [euclideanBilin2D_apply, rot2DCLM_apply_zero, rot2DCLM_apply_one]
  linear_combination (a 0 * b 0 + a 1 * b 1) * Real.cos_sq_add_sin_sq α

private theorem rot90_rot2DCLM (α : ℝ) (y : Fin 2 → ℝ) :
    rot90 (rot2DCLM α y) = rot2DCLM α (rot90 y) := by
  ext i; fin_cases i <;> simp [rot90, rot2DCLM_apply_zero, rot2DCLM_apply_one] <;> ring

private theorem hasDerivAt_rot2DCLM (y : Fin 2 → ℝ) (α : ℝ) :
    HasDerivAt (fun t : ℝ ↦ rot2DCLM t y) (rot90 (rot2DCLM α y)) α := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · convert ((Real.hasDerivAt_cos α).mul_const (y 0)).sub
      ((Real.hasDerivAt_sin α).mul_const (y 1)) using 1
    · ext t; exact rot2DCLM_apply_zero t y
    · simp [rot90, rot2DCLM_apply_one]; ring
  · convert ((Real.hasDerivAt_sin α).mul_const (y 0)).add
      ((Real.hasDerivAt_cos α).mul_const (y 1)) using 1
    · ext t; exact rot2DCLM_apply_one t y
    · simp [rot90, rot2DCLM_apply_zero]; ring

private theorem contDiffOn_rot2DCLM {s : Set ℝ} {θ : ℝ → ℝ} (hθ : ContDiffOn ℝ ∞ θ s) :
    ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) ↦ rot2DCLM (θ p.1) p.2) (s ×ˢ Set.univ) := by
  have hθ1 : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) ↦ θ p.1) (s ×ˢ Set.univ) :=
    hθ.comp contDiffOn_fst fun _ hp ↦ hp.1
  have hy (i : Fin 2) : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) ↦ p.2 i) (s ×ˢ Set.univ) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).contDiff.comp
      contDiff_snd).contDiffOn
  rw [contDiffOn_pi]; intro i; fin_cases i
  · simpa [rot2DCLM_apply_zero] using ((Real.contDiff_cos.comp_contDiffOn hθ1).mul (hy 0)).sub
      ((Real.contDiff_sin.comp_contDiffOn hθ1).mul (hy 1))
  · simpa [rot2DCLM_apply_one] using ((Real.contDiff_sin.comp_contDiffOn hθ1).mul (hy 0)).add
      ((Real.contDiff_cos.comp_contDiffOn hθ1).mul (hy 1))

omit [FiniteDimensional ℝ E] in
private theorem brinkmannChart_shift_center
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hlor : IsLorentzianMetric 3 g)
    {c₀ : OpenPartialHomeomorph M F4} (hc₀_ext : c₀.IsExtendTransChart I ∞)
    (H₀' : ℝ × (Fin 2 → ℝ) → ℝ) (W₀ : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ)
    (h₀ : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ)
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ} {x₀ : M} (hx₀ : x₀ ∈ c₀.source)
    (hb_coord : ∀ z ∈ c₀.target, ∀ ξ : F4,
      b (c₀.symm z) (mfderiv 𝓘(ℝ, F4) I c₀.symm z ξ) = ξ.1)
    (hg_coord : ∀ z ∈ c₀.target, ∀ ξ η : F4,
      g (c₀.symm z) (mfderiv 𝓘(ℝ, F4) I c₀.symm z ξ) (mfderiv 𝓘(ℝ, F4) I c₀.symm z η) =
        brinkmannBilinForm (H₀' (z.1, z.2.2)) (W₀ (z.1, z.2.2)) (h₀ (z.1, z.2.2)) ξ η) :
    ∃ (r₁ : ℝ) (c₁ : OpenPartialHomeomorph M F4)
      (H₁ : ℝ × (Fin 2 → ℝ) → ℝ) (W₁ : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ)
      (h₁ : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ),
      IsBrinkmannBall g b x₀ r₁ c₁ H₁ W₁ h₁ ∧ c₁.source ⊆ c₀.source ∧
      ContDiffOn ℝ ∞ h₁ (uxDom r₁) ∧
      (∀ p ∈ uxDom r₁, (h₁ p).toBilinForm.IsSymm ∧ (∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < h₁ p v v)) := by
  let z₀ := c₀ x₀
  obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.mp c₀.open_target z₀ (c₀.map_source hx₀)
  have hΦ₀ : ContDiffOn ℝ ∞ (fun z : F4 ↦ z - z₀) (Metric.ball z₀ r₁) := by fun_prop
  have hΦ₀' : ContDiffOn ℝ ∞ (fun z : F4 ↦ z + z₀) (Metric.ball 0 r₁) := by fun_prop
  let Φ₀ := mkBallChart (Metric.ball z₀ r₁) Metric.isOpen_ball r₁ (· - z₀) (· + z₀) hΦ₀ hΦ₀'
    (fun _ hz ↦ ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hz, by simpa using hz⟩)
    (fun _ _ _ ↦ sub_add_cancel _ _) (fun _ _ ↦ add_sub_cancel_right _ _)
  let c₁ := c₀.trans Φ₀
  have hc₁_ext := isExtendTransChart_trans_of_contDiffOn hc₀_ext Φ₀
    (hΦ₀.mono Set.inter_subset_left) hΦ₀'
  have hc₁_tgt : c₁.target = Metric.ball 0 r₁ := by
    ext z; rw [OpenPartialHomeomorph.trans_target]
    exact ⟨fun hz ↦ hz.1, fun hz ↦ ⟨hz, hball (by
      change z + z₀ ∈ Metric.ball z₀ r₁; simpa [Metric.mem_ball, dist_eq_norm] using hz)⟩⟩
  let sh (p : ℝ × (Fin 2 → ℝ)) : ℝ × (Fin 2 → ℝ) := (p.1 + z₀.1, p.2 + z₀.2.2)
  let H₁ := fun p ↦ H₀' (sh p); let W₁ := fun p ↦ W₀ (sh p); let h₁ := fun p ↦ h₀ (sh p)
  obtain ⟨-, hc₀_tgt⟩ := isExtendTransChart_contMDiffOn hc₀_ext
  have hg₁ : ∀ z ∈ Metric.ball (0 : F4) r₁, ∀ ξ η : F4,
      g (c₁.symm z) (mfderiv 𝓘(ℝ, F4) I c₁.symm z ξ) (mfderiv 𝓘(ℝ, F4) I c₁.symm z η) =
        brinkmannBilinForm (H₁ (z.1, z.2.2)) (W₁ (z.1, z.2.2)) (h₁ (z.1, z.2.2)) ξ η := by
    intro z hz ξ η
    rw [trans_chart_metric_pullback hc₀_tgt Φ₀ hΦ₀' hg_coord (hc₁_tgt.symm ▸ hz)]
    have hfd : fderiv ℝ Φ₀.symm z = ContinuousLinearMap.id ℝ F4 :=
      ((hasFDerivAt_id (𝕜 := ℝ) z).add (hasFDerivAt_const z₀ z) |>.congr_fderiv (by simp)).fderiv
    rw [hfd]; rfl
  obtain ⟨hH₁, hW₁, hh₁, hprops₁⟩ :=
    chartMetric_brinkmann_props g hlor hc₁_ext hr₁ hc₁_tgt H₁ W₁ h₁ hg₁
  exact ⟨r₁, c₁, H₁, W₁, h₁, ⟨hr₁, hc₁_ext, by
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨hx₀, ⟨by simpa [Φ₀, mkBallChart, z₀] using hr₁,
        by simpa [Φ₀, mkBallChart, z₀] using hr₁⟩⟩,
    by simp [c₁, Φ₀, mkBallChart, z₀], hc₁_tgt, hH₁, hW₁,
    fun z hz ξ ↦ trans_chart_du_pullback hc₀_tgt Φ₀ hΦ₀' hb_coord (hc₁_tgt.symm ▸ hz)
      (hasFDerivAt_fst.add_const z₀.1) ξ, hg₁⟩,
    fun _ hz ↦ (OpenPartialHomeomorph.trans_source (e := c₀) (e' := Φ₀) ▸ hz).1, hh₁, hprops₁⟩

private theorem brinkmannChart_flatten_transverse [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hlor : IsLorentzianMetric 3 g)
    {cov : CovariantDerivative I E (TangentSpace I)} [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsLeviCivitaConnection cov)
    {r₁ : ℝ} {c₁ : OpenPartialHomeomorph M F4} {H₁ : ℝ × (Fin 2 → ℝ) → ℝ}
    {W₁ : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ}
    {h₁ : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ}
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ} {x₀ : M}
    (hB₁ : IsBrinkmannBall g b x₀ r₁ c₁ H₁ W₁ h₁)
    (hh₁ : ContDiffOn ℝ ∞ h₁ (uxDom r₁))
    (hh₁_props : ∀ p ∈ uxDom r₁,
      (h₁ p).toBilinForm.IsSymm ∧ (∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < h₁ p v v))
    (hric : ∀ y ∈ c₁.source, cov.ricciTensor y = 0) :
    ∃ (r₂ : ℝ) (c₂ : OpenPartialHomeomorph M F4)
      (H₂ : ℝ × (Fin 2 → ℝ) → ℝ) (W₂ : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ),
      IsBrinkmannBall g b x₀ r₂ c₂ H₂ W₂ (fun _ ↦ euclideanBilin2D) ∧ c₂.source ⊆ c₁.source := by
  obtain ⟨hr₁, hc₁_ext, hx₀, hc₁_x₀, hc₁_tgt, hH₁, hW₁, hb₁, hg₁⟩ := hB₁
  have hS₁_open : IsOpen (uxDom r₁) := isOpen_Ioo.prod Metric.isOpen_ball
  obtain ⟨-, hc₁_tgt_sm⟩ := isExtendTransChart_contMDiffOn hc₁_ext
  have hric_2d : ∀ q ∈ uxDom r₁, coordRicci (fun x' ↦ h₁ (q.1, x')) q.2 = 0 := fun q hq ↦ by
    have hcr := coordRicci_zero_at_ball g hcov hr₁ hc₁_ext hc₁_tgt hg₁ hric hq.1 hq.2
    have hmaps : ContDiffAt ℝ ∞ (fun y : F4 ↦ (y.1, y.2.2)) (q.1, 0, q.2) :=
      contDiffAt_fst.prodMk contDiffAt_snd.snd
    have hG_at : ContDiffAt ℝ 2 (fun y : F4 ↦
        brinkmannBilinForm (H₁ (y.1, y.2.2)) (W₁ (y.1, y.2.2)) (h₁ (y.1, y.2.2))) (q.1, 0, q.2) :=
      (contDiff_brinkmannBilinForm.contDiffAt.comp _
        (((hH₁.contDiffAt (hS₁_open.mem_nhds hq)).comp _ hmaps).prodMk
          (((hW₁.contDiffAt (hS₁_open.mem_nhds hq)).comp _ hmaps).prodMk
            ((hh₁.contDiffAt (hS₁_open.mem_nhds hq)).comp _ hmaps)))).of_le (by simp)
    have hh_nd : (h₁ q).toBilinForm.Nondegenerate :=
      LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun v hv ↦ by
        by_contra hv0; exact ((hh₁_props q hq).2 v hv0).ne' (hv v)
    rw [coordRicci_eq_zero_iff]
    intro ξ η; rw [← coordRicci_brinkmann_transverse hG_at hh_nd ξ η, hcr]; rfl
  obtain ⟨δ, r_x, r_y, xbar, x_of, hδ, hr_x, hr_y, hxbar_sm, hx_of_sm,
      hxbar_0, hleft_inv, hright_inv, hpull_h₁⟩ :=
    exists_smooth_2d_flatCoords_of_coordRicci_eq_zero hS₁_open
      ⟨⟨neg_lt_zero.mpr hr₁, hr₁⟩, Metric.mem_ball_self hr₁⟩ hh₁
      (fun q hq ↦ (hh₁_props q hq).1) (fun q hq ↦ (hh₁_props q hq).2) hric_2d
  let δ' := min δ r₁; let r_x' := min r_x r₁
  have hIoo_δ : Set.Ioo (-δ') δ' ⊆ Set.Ioo (0 - δ) (0 + δ) :=
    Set.Ioo_subset_Ioo (by dsimp [δ']; linarith [min_le_left δ r₁])
      (by dsimp [δ']; linarith [min_le_left δ r₁])
  have hIoo_r₁ : Set.Ioo (-δ') δ' ⊆ Set.Ioo (-r₁) r₁ :=
    Set.Ioo_subset_Ioo (by dsimp [δ']; linarith [min_le_right δ r₁])
      (by dsimp [δ']; linarith [min_le_right δ r₁])
  have hxbar_sub := Set.prod_mono hIoo_δ (Metric.ball_subset_ball (x := (0 : Fin 2 → ℝ))
    (min_le_left r_x r₁))
  have hxof_sub := Set.prod_mono hIoo_δ (Subset.rfl : Metric.ball (0 : Fin 2 → ℝ) r_y ⊆ _)
  have hxof_00 : x_of 0 0 = 0 := by
    have hl := hleft_inv 0 (by simpa using hδ) 0 (Metric.mem_ball_self hr_x)
    rwa [hxbar_0 0 (by simpa using hδ)] at hl
  have hpre_open : IsOpen ((Set.Ioo (-δ') δ' ×ˢ Metric.ball (0 : Fin 2 → ℝ) r_y) ∩
      (fun q : ℝ × (Fin 2 → ℝ) ↦ x_of q.1 q.2) ⁻¹' Metric.ball 0 r_x') :=
    (hx_of_sm.continuousOn.mono hxof_sub).isOpen_inter_preimage
      (isOpen_Ioo.prod Metric.isOpen_ball) Metric.isOpen_ball
  obtain ⟨r₂, hr₂, hball_sub⟩ := Metric.isOpen_iff.mp hpre_open (0 : ℝ × (Fin 2 → ℝ))
    ⟨⟨⟨neg_lt_zero.mpr (lt_min hδ hr₁), lt_min hδ hr₁⟩, Metric.mem_ball_self hr_y⟩, by
      simpa [hxof_00] using
        Metric.mem_ball_self (x := (0 : Fin 2 → ℝ)) (show 0 < r_x' from lt_min hr_x hr₁)⟩
  have hball_mem : ∀ u ∈ Set.Ioo (-r₂) r₂, ∀ y ∈ Metric.ball (0 : Fin 2 → ℝ) r₂,
      (u, y) ∈ Metric.ball (0 : ℝ × (Fin 2 → ℝ)) r₂ := fun u hu y hy ↦ by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, abs_lt]
    exact ⟨hu, mem_ball_zero_iff.mp hy⟩
  have hr₂_le_δ' : Set.Ioo (-r₂) r₂ ⊆ Set.Ioo (-δ') δ' := fun u hu ↦
    (hball_sub (hball_mem u hu 0 (Metric.mem_ball_self hr₂))).1.1
  have hr₂_le_ry : Metric.ball (0 : Fin 2 → ℝ) r₂ ⊆ Metric.ball 0 r_y := fun y hy ↦
    (hball_sub (hball_mem 0 ⟨neg_lt_zero.mpr hr₂, hr₂⟩ y hy)).1.2
  have hxof_mem : ∀ u ∈ Set.Ioo (-r₂) r₂, ∀ y ∈ Metric.ball (0 : Fin 2 → ℝ) r₂,
      x_of u y ∈ Metric.ball (0 : Fin 2 → ℝ) r_x' := fun u hu y hy ↦
    (hball_sub (hball_mem u hu y hy)).2
  let D₁ : Set F4 := {z : F4 | z.1 ∈ Set.Ioo (-r₂) r₂ ∧ z.2.1 ∈ Set.Ioo (-r₂) r₂ ∧
    z.2.2 ∈ Metric.ball (0 : Fin 2 → ℝ) r_x'}
  have hto₁_sm : ContDiffOn ℝ ∞ (fun z : F4 ↦ ((z.1, z.2.1, xbar z.1 z.2.2) : F4)) D₁ :=
    contDiffOn_fst.prodMk (contDiff_snd.fst.contDiffOn.prodMk ((hxbar_sm.mono hxbar_sub).comp
      (contDiff_fst.prodMk contDiff_snd.snd).contDiffOn fun _ hz ↦ ⟨hr₂_le_δ' hz.1, hz.2.2⟩))
  have hinv₁_sm : ContDiffOn ℝ ∞ (fun z : F4 ↦ ((z.1, z.2.1, x_of z.1 z.2.2) : F4))
      (Metric.ball (0 : F4) r₂) :=
    contDiffOn_fst.prodMk (contDiff_snd.fst.contDiffOn.prodMk ((hx_of_sm.mono hxof_sub).comp
      (contDiff_fst.prodMk contDiff_snd.snd).contDiffOn fun _ hz ↦ by
        rw [mem_ball_zero_4_iff] at hz; exact ⟨hr₂_le_δ' hz.1, hr₂_le_ry hz.2.2⟩))
  let Φ₁ := mkBallChart D₁ ((isOpen_Ioo.preimage continuous_fst).inter
      ((isOpen_Ioo.preimage continuous_snd.fst).inter
        (Metric.isOpen_ball.preimage continuous_snd.snd))) r₂
    (fun z ↦ (z.1, z.2.1, xbar z.1 z.2.2)) (fun z ↦ (z.1, z.2.1, x_of z.1 z.2.2))
    hto₁_sm hinv₁_sm
    (fun z hz ↦ by
      rw [mem_ball_zero_4_iff] at hz
      have hright := (hright_inv z.1 (hIoo_δ (hr₂_le_δ' hz.1)) z.2.2 (hr₂_le_ry hz.2.2)).2
      exact ⟨⟨hz.1, hz.2.1, hxof_mem z.1 hz.1 z.2.2 hz.2.2⟩,
        by simpa [hright] using (mem_ball_zero_4_iff _).2 hz⟩)
    (fun z hz _ ↦ Prod.ext rfl (Prod.ext rfl (hleft_inv z.1 (hIoo_δ (hr₂_le_δ' hz.1)) z.2.2
      (Metric.ball_subset_ball (min_le_left _ _) hz.2.2))))
    (fun z hz ↦ by
      rw [mem_ball_zero_4_iff] at hz
      exact Prod.ext rfl (Prod.ext rfl
        (hright_inv z.1 (hIoo_δ (hr₂_le_δ' hz.1)) z.2.2 (hr₂_le_ry hz.2.2)).2))
  let c₂ := c₁.trans Φ₁
  have hc₂_ext := isExtendTransChart_trans_of_contDiffOn hc₁_ext Φ₁
    (hto₁_sm.mono Set.inter_subset_left) hinv₁_sm
  have hc₂_tgt : c₂.target = Metric.ball 0 r₂ := by
    ext z; rw [OpenPartialHomeomorph.trans_target]
    refine ⟨fun hz ↦ hz.1, fun hz ↦ ⟨hz, ?_⟩⟩
    rw [Set.mem_preimage, hc₁_tgt, mem_ball_zero_4_iff]; rw [mem_ball_zero_4_iff] at hz
    exact ⟨hIoo_r₁ (hr₂_le_δ' hz.1), hIoo_r₁ (hr₂_le_δ' hz.2.1),
      Metric.ball_subset_ball (min_le_right _ _) (hxof_mem z.1 hz.1 z.2.2 hz.2.2)⟩
  let A : ℝ × (Fin 2 → ℝ) → Fin 2 → ℝ := fun q ↦ fderiv ℝ (fun t ↦ x_of t q.2) q.1 1
  let J : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := fun q ↦ fderiv ℝ (x_of q.1) q.2
  let H₂ : ℝ × (Fin 2 → ℝ) → ℝ := fun q ↦ H₁ (q.1, x_of q.1 q.2) +
    2 * W₁ (q.1, x_of q.1 q.2) (A q) + h₁ (q.1, x_of q.1 q.2) (A q) (A q)
  let W₂ : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ := fun q ↦
    (W₁ (q.1, x_of q.1 q.2)).comp (J q) + (h₁ (q.1, x_of q.1 q.2) (A q)).comp (J q)
  have hg₂ : ∀ z ∈ Metric.ball (0 : F4) r₂, ∀ ξ η : F4,
      g (c₂.symm z) (mfderiv 𝓘(ℝ, F4) I c₂.symm z ξ) (mfderiv 𝓘(ℝ, F4) I c₂.symm z η) =
        brinkmannBilinForm (H₂ (z.1, z.2.2)) (W₂ (z.1, z.2.2)) euclideanBilin2D ξ η := by
    intro z hz ξ η
    rw [trans_chart_metric_pullback hc₁_tgt_sm Φ₁ hinv₁_sm (fun w hw ↦ hg₁ w (hc₁_tgt ▸ hw))
      (hc₂_tgt.symm ▸ hz)]
    rw [mem_ball_zero_4_iff] at hz
    have hq_mem : (z.1, z.2.2) ∈ Set.Ioo (0 - δ) (0 + δ) ×ˢ Metric.ball 0 r_y :=
      ⟨hIoo_δ (hr₂_le_δ' hz.1), hr₂_le_ry hz.2.2⟩
    have hxof_d : DifferentiableAt ℝ (fun q : ℝ × (Fin 2 → ℝ) ↦ x_of q.1 q.2) (z.1, z.2.2) :=
      (hx_of_sm.contDiffAt ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds hq_mem)).differentiableAt
        (by simp)
    have hxof_S₁ : (z.1, x_of z.1 z.2.2) ∈ uxDom r₁ :=
      ⟨hIoo_r₁ (hr₂_le_δ' hz.1),
        Metric.ball_subset_ball (min_le_right _ _) (hxof_mem z.1 hz.1 z.2.2 hz.2.2)⟩
    have hbil : (h₁ (z.1, x_of z.1 z.2.2)).bilinearComp (J (z.1, z.2.2)) (J (z.1, z.2.2)) =
        euclideanBilin2D := by
      ext a b; rw [ContinuousLinearMap.bilinearComp_apply]
      have hx_ball : x_of z.1 z.2.2 ∈ Metric.ball (0 : Fin 2 → ℝ) r_x :=
        Metric.ball_subset_ball (min_le_left _ _) (hxof_mem z.1 hz.1 z.2.2 hz.2.2)
      rw [hpull_h₁ z.1 hq_mem.1 (x_of z.1 z.2.2) hx_ball]
      have hxbar_d : DifferentiableAt ℝ (xbar z.1) (x_of z.1 z.2.2) :=
        ((hxbar_sm.comp (contDiffOn_const.prodMk contDiffOn_id)
          fun _ ht ↦ ⟨hq_mem.1, ht⟩).contDiffAt
            (Metric.isOpen_ball.mem_nhds hx_ball)).differentiableAt (by simp)
      have hxof_y_d : DifferentiableAt ℝ (x_of z.1) z.2.2 :=
        (hxof_d.hasFDerivAt.comp z.2.2
          ((hasFDerivAt_const z.1 z.2.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) z.2.2))).differentiableAt
      have hchain : (fderiv ℝ (xbar z.1) (x_of z.1 z.2.2)).comp (J (z.1, z.2.2)) =
          ContinuousLinearMap.id ℝ (Fin 2 → ℝ) :=
        (((hxbar_d.hasFDerivAt.comp z.2.2 hxof_y_d.hasFDerivAt).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hq_mem.2)
            fun y' hy' ↦ (hright_inv z.1 hq_mem.1 y' hy').2.symm)).fderiv).symm.trans
          (hasFDerivAt_id z.2.2).fderiv
      have ha' := DFunLike.congr_fun hchain a; have hb' := DFunLike.congr_fun hchain b
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha' hb'
      simp only [euclideanBilin2D_apply, ha', hb', Fin.sum_univ_two]
    rw [show Φ₁.symm z = (z.1, z.2.1, x_of z.1 z.2.2) from rfl,
      brinkmannBilinForm_comp_fderiv_transverse (H₁ (z.1, x_of z.1 z.2.2))
        (W₁ (z.1, x_of z.1 z.2.2)) (h₁ (z.1, x_of z.1 z.2.2)) (hh₁_props _ hxof_S₁).1
        (A (z.1, z.2.2)) (J (z.1, z.2.2)) (fderiv ℝ Φ₁.symm z) (fderiv_f4_transverse hxof_d) ξ η,
      hbil]
  obtain ⟨hH₂, hW₂, -, -⟩ := chartMetric_brinkmann_props g hlor hc₂_ext hr₂ hc₂_tgt H₂ W₂
    (fun _ ↦ euclideanBilin2D) hg₂
  exact ⟨r₂, c₂, H₂, W₂, ⟨hr₂, hc₂_ext, by
      rw [OpenPartialHomeomorph.trans_source]; refine ⟨hx₀, ?_⟩; rw [Set.mem_preimage, hc₁_x₀]
      exact ⟨⟨⟨neg_lt_zero.mpr hr₂, hr₂⟩, ⟨neg_lt_zero.mpr hr₂, hr₂⟩,
        Metric.mem_ball_self (lt_min hr_x hr₁)⟩, by simp [hxbar_0 0 (by simpa using hδ), hr₂]⟩,
    by change Φ₁ (c₁ x₀) = 0; rw [hc₁_x₀]; exact Prod.ext rfl (Prod.ext rfl
      (hxbar_0 0 (by simpa using hδ))), hc₂_tgt, hH₂, hW₂,
    fun z hz ξ ↦ trans_chart_du_pullback hc₁_tgt_sm Φ₁ hinv₁_sm (fun w hw ↦ hb₁ w (hc₁_tgt ▸ hw))
      (hc₂_tgt.symm ▸ hz) hasFDerivAt_fst ξ, hg₂⟩,
    fun _ hz ↦ (OpenPartialHomeomorph.trans_source (e := c₁) (e' := Φ₁) ▸ hz).1⟩

private theorem brinkmannCurl_rot2DCLM_pullback
    {W : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ} {u α : ℝ} {y : Fin 2 → ℝ}
    (hW : DifferentiableAt ℝ (fun x ↦ W (u, x)) (rot2DCLM α y)) :
    fderiv ℝ (fun y' ↦ (W (u, rot2DCLM α y')).comp (rot2DCLM α) (Pi.single 1 1))
        y (Pi.single 0 1) -
      fderiv ℝ (fun y' ↦ (W (u, rot2DCLM α y')).comp (rot2DCLM α) (Pi.single 0 1))
        y (Pi.single 1 1) =
      brinkmannCurl W (u, rot2DCLM α y) := by
  let R := rot2DCLM α; let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ := fun x ↦ W (u, x)
  have hcomp (a b : Fin 2 → ℝ) :
      fderiv ℝ (fun y' ↦ f (R y') (R a)) y b = fderiv ℝ f (R y) (R b) (R a) := by
    have heq := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ L b)
      (((hW.clm_apply (differentiableAt_const (R a))).hasFDerivAt.comp y R.hasFDerivAt).fderiv)
    rwa [ContinuousLinearMap.comp_apply, TauCeti.fderiv_clm_apply_const_apply hW] at heq
  change fderiv ℝ (fun y' ↦ f (R y') (R (Pi.single 1 1))) y (Pi.single 0 1) -
    fderiv ℝ (fun y' ↦ f (R y') (R (Pi.single 0 1))) y (Pi.single 1 1) = _
  rw [hcomp (Pi.single 1 1) (Pi.single 0 1), hcomp (Pi.single 0 1) (Pi.single 1 1),
    brinkmannCurl_apply,
    show R (Pi.single 0 1) = Real.cos α • Pi.single 0 1 + Real.sin α • Pi.single 1 1 by
      ext i; fin_cases i <;> simp [R, rot2DCLM_apply_zero, rot2DCLM_apply_one],
    show R (Pi.single 1 1) = (-Real.sin α) • Pi.single 0 1 + Real.cos α • Pi.single 1 1 by
      ext i; fin_cases i <;> simp [R, rot2DCLM_apply_zero, rot2DCLM_apply_one],
    TauCeti.fderiv_clm_apply_const_apply hW (Pi.single 1 1) (Pi.single 0 1),
    TauCeti.fderiv_clm_apply_const_apply hW (Pi.single 0 1) (Pi.single 1 1)]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  linear_combination (fderiv ℝ f (R y) (Pi.single 0 1) (Pi.single 1 1) -
    fderiv ℝ f (R y) (Pi.single 1 1) (Pi.single 0 1)) * Real.cos_sq_add_sin_sq α

private theorem brinkmannCurl_const_on_ball [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov : CovariantDerivative I E (TangentSpace I)} [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsLeviCivitaConnection cov)
    {r₂ : ℝ} {c₂ : OpenPartialHomeomorph M F4} {H₂ : ℝ × (Fin 2 → ℝ) → ℝ}
    {W₂ : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ}
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ} {x₀ : M}
    (hB₂ : IsBrinkmannBall g b x₀ r₂ c₂ H₂ W₂ (fun _ ↦ euclideanBilin2D))
    (hric : ∀ y ∈ c₂.source, cov.ricciTensor y = 0) :
    ContDiffOn ℝ ∞ (fun u ↦ brinkmannCurl W₂ (u, 0)) (Set.Ioo (-r₂) r₂) ∧
    ∀ u ∈ Set.Ioo (-r₂) r₂, ∀ x ∈ Metric.ball (0 : Fin 2 → ℝ) r₂,
      brinkmannCurl W₂ (u, x) = brinkmannCurl W₂ (u, 0) := by
  obtain ⟨hr₂, hc₂_ext, -, -, hc₂_tgt, hH₂, hW₂, -, hg₂⟩ := hB₂
  have hS₂_open : IsOpen (uxDom r₂) := isOpen_Ioo.prod Metric.isOpen_ball
  have hcurl_sm : ContDiffOn ℝ ∞ (brinkmannCurl W₂) (uxDom r₂) := by
    have hcomp (i j : Fin 2) : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) ↦
        fderiv ℝ (fun x ↦ W₂ (p.1, x) (Pi.single i 1)) p.2 (Pi.single j 1)) (uxDom r₂) := by
      have hWi : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) ↦ W₂ p (Pi.single i 1)) (uxDom r₂) :=
        hW₂.clm_apply (contDiffOn_const (c := Pi.single i 1))
      refine (((contDiffOn_infty_iff_fderiv_of_isOpen hS₂_open).mp hWi).2.clm_apply
        (contDiffOn_const (c := ((0 : ℝ), Pi.single j 1)))).congr fun p hp ↦ ?_
      have hd := (hWi.contDiffAt (hS₂_open.mem_nhds hp)).differentiableAt (by simp)
      have hc : fderiv ℝ (fun x ↦ W₂ (p.1, x) (Pi.single i 1)) p.2 =
          (fderiv ℝ (fun q ↦ W₂ q (Pi.single i 1)) p).comp
            ((0 : (Fin 2 → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Fin 2 → ℝ))) := by
        simpa [Function.comp_def] using (hd.hasFDerivAt.comp p.2
          ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))).fderiv
      rw [hc]; simp
    exact ((hcomp 1 0).sub (hcomp 0 1)).congr fun p _ ↦ brinkmannCurl_apply W₂ p
  refine ⟨hcurl_sm.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hu ↦
    ⟨hu, Metric.mem_ball_self hr₂⟩, fun u hu x hx ↦ ?_⟩
  have hgrad (y : Fin 2 → ℝ) (hy : y ∈ Metric.ball (0 : Fin 2 → ℝ) r₂) :
      fderiv ℝ (fun x' ↦ brinkmannCurl W₂ (u, x')) y = 0 := by
    have hcr := coordRicci_zero_at_ball g hcov hr₂ hc₂_ext hc₂_tgt hg₂ hric hu hy
    have hG_at : ContDiffAt ℝ 2 (fun y' : F4 ↦
        brinkmannBilinForm (H₂ (y'.1, y'.2.2)) (W₂ (y'.1, y'.2.2)) euclideanBilin2D) (u, 0, y) :=
      (contDiff_brinkmannBilinForm.contDiffAt.comp _
        (((hH₂.contDiffAt (hS₂_open.mem_nhds ⟨hu, hy⟩)).comp _
            (contDiffAt_fst.prodMk contDiffAt_snd.snd)).prodMk
          (((hW₂.contDiffAt (hS₂_open.mem_nhds ⟨hu, hy⟩)).comp _
            (contDiffAt_fst.prodMk contDiffAt_snd.snd)).prodMk contDiffAt_const))).of_le (by simp)
    obtain ⟨h0, h1⟩ := coordRicci_brinkmann_flat_mixed hG_at
    rw [hcr] at h0 h1; simp only [Pi.zero_apply] at h0 h1
    have h0' : fderiv ℝ (fun y' ↦ brinkmannCurl W₂ (u, y')) y (Pi.single 1 1) = 0 := by linarith
    have h1' : fderiv ℝ (fun y' ↦ brinkmannCurl W₂ (u, y')) y (Pi.single 0 1) = 0 := by linarith
    ext v
    rw [show v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 by ext i; fin_cases i <;> simp,
      map_add, map_smul, map_smul, h0', h1']; simp
  exact (convex_ball (0 : Fin 2 → ℝ) r₂).is_const_of_fderivWithin_eq_zero
    (fun y hy ↦ (hcurl_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx' ↦
      ⟨hu, hx'⟩).differentiableOn (by simp) y hy)
    (fun y hy ↦ by rw [fderivWithin_of_isOpen Metric.isOpen_ball hy]; exact hgrad y hy)
    hx (Metric.mem_ball_self hr₂)

private theorem brinkmannCurl_rot_shift {W : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ}
    {α c : ℝ → ℝ} {p : ℝ × (Fin 2 → ℝ)}
    (hW : DifferentiableAt ℝ (fun x ↦ W (p.1, x)) (rot2DCLM (α p.1) p.2)) :
    brinkmannCurl (fun q ↦ (W (q.1, rot2DCLM (α q.1) q.2)).comp (rot2DCLM (α q.1)) +
        (-c q.1) • euclideanBilin2D (rot90 q.2)) p =
      brinkmannCurl W (p.1, rot2DCLM (α p.1) p.2) - 2 * c p.1 := by
  let R := rot2DCLM (α p.1)
  let W_rot : (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ := fun x ↦ (W (p.1, R x)).comp R
  let W_sh : (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ := fun x ↦ (-c p.1) • euclideanBilin2D (rot90 x)
  let pr (i : Fin 2) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  have hWrot_d (a : Fin 2 → ℝ) : DifferentiableAt ℝ (fun x ↦ W_rot x a) p.2 :=
    (hW.clm_apply (differentiableAt_const (R a))).comp p.2 R.differentiableAt
  have hWsh_0 : HasFDerivAt (fun x ↦ W_sh x (Pi.single 0 1)) ((c p.1) • pr 1) p.2 := by
    rw [show (fun x : Fin 2 → ℝ ↦ W_sh x (Pi.single 0 1)) = fun x ↦ c p.1 * x 1 from
      funext fun _ ↦ by simp [W_sh, rot90, euclideanBilin2D_apply] ]
    simpa [pr] using ((pr 1).hasFDerivAt (x := p.2)).const_mul (c p.1)
  have hWsh_1 : HasFDerivAt (fun x ↦ W_sh x (Pi.single 1 1)) ((-c p.1) • pr 0) p.2 := by
    rw [show (fun x : Fin 2 → ℝ ↦ W_sh x (Pi.single 1 1)) = fun x ↦ (-c p.1) * x 0 from
      funext fun _ ↦ by simp [W_sh, rot90, euclideanBilin2D_apply] ]
    simpa [pr] using ((pr 0).hasFDerivAt (x := p.2)).const_mul (-c p.1)
  rw [brinkmannCurl_apply]
  have hd10 : fderiv ℝ (fun x ↦ W_rot x (Pi.single 1 1) + W_sh x (Pi.single 1 1)) p.2
      (Pi.single 0 1) = fderiv ℝ (fun x ↦ W_rot x (Pi.single 1 1)) p.2 (Pi.single 0 1) - c p.1 := by
    rw [((hWrot_d _).hasFDerivAt.fun_add hWsh_1).fderiv]; simp [pr]; ring
  have hd01 : fderiv ℝ (fun x ↦ W_rot x (Pi.single 0 1) + W_sh x (Pi.single 0 1)) p.2
      (Pi.single 1 1) = fderiv ℝ (fun x ↦ W_rot x (Pi.single 0 1)) p.2 (Pi.single 1 1) + c p.1 := by
    rw [((hWrot_d _).hasFDerivAt.fun_add hWsh_0).fderiv]; simp [pr]
  change fderiv ℝ (fun x ↦ W_rot x (Pi.single 1 1) + W_sh x (Pi.single 1 1)) p.2 (Pi.single 0 1) -
    fderiv ℝ (fun x ↦ W_rot x (Pi.single 0 1) + W_sh x (Pi.single 0 1)) p.2 (Pi.single 1 1) = _
  rw [hd10, hd01, show brinkmannCurl W (p.1, R p.2) =
    fderiv ℝ (fun x ↦ W_rot x (Pi.single 1 1)) p.2 (Pi.single 0 1) -
      fderiv ℝ (fun x ↦ W_rot x (Pi.single 0 1)) p.2 (Pi.single 1 1) from
    (brinkmannCurl_rot2DCLM_pullback hW).symm]; ring

private theorem exists_antideriv_curl {r₂ : ℝ} (hr₂ : 0 < r₂) {ω₀ : ℝ → ℝ}
    (hω₀ : ContDiffOn ℝ ∞ ω₀ (Set.Ioo (-r₂) r₂)) :
    ∃ θ : ℝ → ℝ, θ 0 = 0 ∧ ContDiffOn ℝ ∞ θ (Set.Ioo (-r₂) r₂) ∧
      ∀ u ∈ Set.Ioo (-r₂) r₂, HasDerivAt θ ((1 / 2 : ℝ) * ω₀ u) u := by
  let θ : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..u, ω₀ t
  have hθ_d : ∀ u ∈ Set.Ioo (-r₂) r₂, HasDerivAt θ ((1 / 2 : ℝ) * ω₀ u) u := fun u hu ↦
    (intervalIntegral.integral_hasDerivAt_right ((hω₀.continuousOn.mono
      (Set.ordConnected_Ioo.uIcc_subset ⟨neg_lt_zero.mpr hr₂, hr₂⟩ hu)).intervalIntegrable)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hω₀.continuousOn u hu)
      (hω₀.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hu))).const_mul (1 / 2 : ℝ)
  exact ⟨θ, by simp [θ], (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mpr
    ⟨fun u hu ↦ (hθ_d u hu).differentiableAt.differentiableWithinAt,
      (contDiffOn_const.mul hω₀).congr fun u hu ↦ (hθ_d u hu).deriv⟩, hθ_d⟩

omit [FiniteDimensional ℝ E] in
private theorem brinkmannChart_rot_pullback
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hlor : IsLorentzianMetric 3 g)
    {r₂ : ℝ} {c₂ : OpenPartialHomeomorph M F4} {H₂ : ℝ × (Fin 2 → ℝ) → ℝ}
    {W₂ : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ} {b : (x : M) → TangentSpace I x →L[ℝ] ℝ} {x₀ : M}
    (hB₂ : IsBrinkmannBall g b x₀ r₂ c₂ H₂ W₂ (fun _ ↦ euclideanBilin2D))
    {θ : ℝ → ℝ} (hθ_0 : θ 0 = 0) (hθ_sm : ContDiffOn ℝ ∞ θ (Set.Ioo (-r₂) r₂)) :
    ∃ (c₃ : OpenPartialHomeomorph M F4) (H₃ : ℝ × (Fin 2 → ℝ) → ℝ),
      IsBrinkmannBall g b x₀ (r₂ / 2) c₃ H₃
        (fun q ↦ (W₂ (q.1, rot2DCLM (-θ q.1) q.2)).comp (rot2DCLM (-θ q.1)) +
          (-deriv θ q.1) • euclideanBilin2D (rot90 q.2)) (fun _ ↦ euclideanBilin2D) ∧
      c₃.source ⊆ c₂.source := by
  obtain ⟨hr₂, hc₂_ext, hx₀, hc₂_x₀, hc₂_tgt, -, -, hb₂, hg₂⟩ := hB₂
  obtain ⟨-, hc₂_tgt_sm⟩ := isExtendTransChart_contMDiffOn hc₂_ext
  have hR_add := rot2DCLM_add; have hR_zero := rot2DCLM_zero; have hR_norm := @rot2DCLM_norm_lt
  have hR_euc := euclideanBilin2D_rot2DCLM; have hR_90 := rot90_rot2DCLM
  have hR_deriv := hasDerivAt_rot2DCLM; have hR_sm := @contDiffOn_rot2DCLM
  generalize rot2DCLM = R at hR_add hR_zero hR_norm hR_euc hR_90 hR_deriv hR_sm ⊢
  let r₃ := r₂ / 2; have hr₃ : 0 < r₃ := half_pos hr₂
  have hI₃_sub : Set.Ioo (-r₃) r₃ ⊆ Set.Ioo (-r₂) r₂ :=
    Set.Ioo_subset_Ioo (by dsimp [r₃]; linarith) (by dsimp [r₃]; linarith)
  have hto₂_sm : ContDiffOn ℝ ∞ (fun z : F4 ↦ ((z.1, z.2.1, R (θ z.1) z.2.2) : F4))
      {z : F4 | z.1 ∈ Set.Ioo (-r₃) r₃} := contDiffOn_fst.prodMk (contDiff_snd.fst.contDiffOn.prodMk
    ((hR_sm hθ_sm).comp (contDiff_fst.prodMk contDiff_snd.snd).contDiffOn
      fun _ hz ↦ ⟨hI₃_sub hz, trivial⟩))
  have hinv₂_sm : ContDiffOn ℝ ∞ (fun z : F4 ↦ ((z.1, z.2.1, R (-θ z.1) z.2.2) : F4))
      (Metric.ball (0 : F4) r₃) := contDiffOn_fst.prodMk (contDiff_snd.fst.contDiffOn.prodMk
    ((hR_sm hθ_sm.neg).comp (contDiff_fst.prodMk contDiff_snd.snd).contDiffOn
      fun z hz ↦ ⟨hI₃_sub ((mem_ball_zero_4_iff z).1 hz).1, trivial⟩))
  let Φ₂ := mkBallChart {z : F4 | z.1 ∈ Set.Ioo (-r₃) r₃} (isOpen_Ioo.preimage continuous_fst) r₃
    (fun z ↦ (z.1, z.2.1, R (θ z.1) z.2.2)) (fun z ↦ (z.1, z.2.1, R (-θ z.1) z.2.2))
    hto₂_sm hinv₂_sm (fun z hz ↦ by
      rw [mem_ball_zero_4_iff] at hz; refine ⟨hz.1, ?_⟩
      rw [hR_add, add_neg_cancel, hR_zero]; exact (mem_ball_zero_4_iff _).2 hz)
    (fun _ _ _ ↦ Prod.ext rfl (Prod.ext rfl (by rw [hR_add, neg_add_cancel, hR_zero])))
    (fun _ _ ↦ Prod.ext rfl (Prod.ext rfl (by rw [hR_add, add_neg_cancel, hR_zero])))
  let c₃ := c₂.trans Φ₂
  have hc₃_ext := isExtendTransChart_trans_of_contDiffOn hc₂_ext Φ₂
    (hto₂_sm.mono Set.inter_subset_left) hinv₂_sm
  have hc₃_tgt : c₃.target = Metric.ball 0 r₃ := by
    ext z; rw [OpenPartialHomeomorph.trans_target]; refine ⟨fun hz ↦ hz.1, fun hz ↦ ⟨hz, ?_⟩⟩
    rw [Set.mem_preimage, hc₂_tgt, show Φ₂.symm z = (z.1, z.2.1, R (-θ z.1) z.2.2) from rfl,
      mem_ball_zero_4_iff]
    rw [mem_ball_zero_4_iff] at hz
    exact ⟨hI₃_sub hz.1, hI₃_sub hz.2.1, by
      have h := hR_norm (α := -θ z.1) hz.2.2; rwa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h⟩
  let Arot : ℝ × (Fin 2 → ℝ) → Fin 2 → ℝ := fun q ↦ (-deriv θ q.1) • rot90 (R (-θ q.1) q.2)
  let H₃ : ℝ × (Fin 2 → ℝ) → ℝ := fun q ↦ H₂ (q.1, R (-θ q.1) q.2) +
    2 * W₂ (q.1, R (-θ q.1) q.2) (Arot q) + euclideanBilin2D (Arot q) (Arot q)
  let W₃ : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ := fun q ↦
    (W₂ (q.1, R (-θ q.1) q.2)).comp (R (-θ q.1)) + (-deriv θ q.1) • euclideanBilin2D (rot90 q.2)
  have hg₃ : ∀ z ∈ Metric.ball (0 : F4) r₃, ∀ ξ η : F4,
      g (c₃.symm z) (mfderiv 𝓘(ℝ, F4) I c₃.symm z ξ) (mfderiv 𝓘(ℝ, F4) I c₃.symm z η) =
        brinkmannBilinForm (H₃ (z.1, z.2.2)) (W₃ (z.1, z.2.2)) euclideanBilin2D ξ η := by
    intro z hz ξ η
    rw [trans_chart_metric_pullback hc₂_tgt_sm Φ₂ hinv₂_sm (fun w hw ↦ hg₂ w (hc₂_tgt ▸ hw))
      (hc₃_tgt.symm ▸ hz)]
    have hzu : z.1 ∈ Set.Ioo (-r₂) r₂ := hI₃_sub ((mem_ball_zero_4_iff z).1 hz).1
    have hθ_d := (hθ_sm.contDiffAt (isOpen_Ioo.mem_nhds hzu)).differentiableAt (by simp)
    have hA_u : HasDerivAt (fun t ↦ R (-θ t) z.2.2) (Arot (z.1, z.2.2)) z.1 := by
      simpa only [Function.comp_def] using
        (hR_deriv z.2.2 (-θ z.1)).scomp z.1 hθ_d.hasDerivAt.fun_neg
    have hR_d : DifferentiableAt ℝ (fun q : ℝ × (Fin 2 → ℝ) ↦ R (-θ q.1) q.2) (z.1, z.2.2) :=
      ((hR_sm hθ_sm.neg).contDiffAt
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hzu, trivial⟩)).differentiableAt (by simp)
    have hL_fderiv (w : F4) :
        fderiv ℝ Φ₂.symm z w = (w.1, w.2.1, w.1 • Arot (z.1, z.2.2) + R (-θ z.1) w.2.2) := by
      change fderiv ℝ (fun w' : F4 ↦ ((w'.1, w'.2.1, R (-θ w'.1) w'.2.2) : F4)) z w = _
      rw [fderiv_f4_transverse hR_d w, hA_u.hasFDerivAt.fderiv,
        (R (-θ z.1)).hasFDerivAt.fderiv]; simp
    have hbil : euclideanBilin2D.bilinearComp (R (-θ z.1)) (R (-θ z.1)) = euclideanBilin2D := by
      ext a b; exact hR_euc _ a b
    have hlin : (euclideanBilin2D (Arot (z.1, z.2.2))).comp (R (-θ z.1)) =
        (-deriv θ z.1) • euclideanBilin2D (rot90 z.2.2) := by
      ext η'; simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
        Arot, map_smul, hR_90, hR_euc]
    rw [show Φ₂.symm z = (z.1, z.2.1, R (-θ z.1) z.2.2) from rfl,
      brinkmannBilinForm_comp_fderiv_transverse (H₂ (z.1, R (-θ z.1) z.2.2))
        (W₂ (z.1, R (-θ z.1) z.2.2)) euclideanBilin2D euclideanBilin2D_isSymm
        (Arot (z.1, z.2.2)) (R (-θ z.1)) (fderiv ℝ Φ₂.symm z) hL_fderiv ξ η, hbil, hlin]
  obtain ⟨hH₃, hW₃, -, -⟩ := chartMetric_brinkmann_props g hlor hc₃_ext hr₃ hc₃_tgt H₃ W₃
    (fun _ ↦ euclideanBilin2D) hg₃
  exact ⟨c₃, H₃, ⟨hr₃, hc₃_ext, by
      rw [OpenPartialHomeomorph.trans_source]; refine ⟨hx₀, ?_⟩; rw [Set.mem_preimage, hc₂_x₀]
      refine ⟨⟨neg_lt_zero.mpr hr₃, hr₃⟩, ?_⟩
      change (0, 0, R (θ 0) 0) ∈ Metric.ball (0 : F4) r₃
      rw [hθ_0, hR_zero]; exact Metric.mem_ball_self hr₃,
    by change Φ₂ (c₂ x₀) = 0; rw [hc₂_x₀]
       change (0, 0, R (θ 0) 0) = 0; rw [hθ_0, hR_zero]; rfl, hc₃_tgt, hH₃, hW₃,
    fun z hz ξ ↦ trans_chart_du_pullback hc₂_tgt_sm Φ₂ hinv₂_sm (fun w hw ↦ hb₂ w (hc₂_tgt ▸ hw))
      (hc₃_tgt.symm ▸ hz) hasFDerivAt_fst ξ, hg₃⟩,
    fun _ hz ↦ (OpenPartialHomeomorph.trans_source (e := c₂) (e' := Φ₂) ▸ hz).1⟩

private theorem brinkmannChart_kill_curl [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hlor : IsLorentzianMetric 3 g)
    {cov : CovariantDerivative I E (TangentSpace I)} [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsLeviCivitaConnection cov) {r₂ : ℝ} {c₂ : OpenPartialHomeomorph M F4}
    {H₂ : ℝ × (Fin 2 → ℝ) → ℝ} {W₂ : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ}
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ} {x₀ : M}
    (hB₂ : IsBrinkmannBall g b x₀ r₂ c₂ H₂ W₂ (fun _ ↦ euclideanBilin2D))
    (hric : ∀ y ∈ c₂.source, cov.ricciTensor y = 0) :
    ∃ (r₃ : ℝ) (c₃ : OpenPartialHomeomorph M F4)
      (H₃ : ℝ × (Fin 2 → ℝ) → ℝ) (W₃ : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ),
      IsBrinkmannBall g b x₀ r₃ c₃ H₃ W₃ (fun _ ↦ euclideanBilin2D) ∧ c₃.source ⊆ c₂.source ∧
      (∀ p ∈ uxDom r₃, brinkmannCurl W₃ p = 0) := by
  obtain ⟨hω₀_sm, hcurl_const⟩ := brinkmannCurl_const_on_ball g hcov hB₂ hric
  obtain ⟨θ, hθ_0, hθ_sm, hθ_deriv⟩ := exists_antideriv_curl hB₂.1 hω₀_sm
  obtain ⟨c₃, H₃, hB₃, hsub⟩ := brinkmannChart_rot_pullback g hlor hB₂ hθ_0 hθ_sm
  obtain ⟨hr₂, -, -, -, -, -, hW₂, -, -⟩ := hB₂
  refine ⟨r₂ / 2, c₃, H₃, _, hB₃, hsub, fun p hp ↦ ?_⟩
  have hzu : p.1 ∈ Set.Ioo (-r₂) r₂ := Set.Ioo_subset_Ioo (by linarith) (by linarith) hp.1
  have hp_rot : rot2DCLM (-θ p.1) p.2 ∈ Metric.ball (0 : Fin 2 → ℝ) r₂ := by
    have hlt := rot2DCLM_norm_lt (α := -θ p.1) hp.2
    rwa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at hlt
  have hW₂_d : DifferentiableAt ℝ (fun x ↦ W₂ (p.1, x)) (rot2DCLM (-θ p.1) p.2) :=
    ((hW₂.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx ↦
      ⟨hzu, hx⟩).contDiffAt (Metric.isOpen_ball.mem_nhds hp_rot)).differentiableAt (by simp)
  rw [brinkmannCurl_rot_shift (α := fun u ↦ -θ u) (c := deriv θ) hW₂_d,
    hcurl_const p.1 hzu _ hp_rot, (hθ_deriv p.1 hzu).deriv]; ring

omit [FiniteDimensional ℝ E] in
private theorem brinkmannChart_kill_W
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hlor : IsLorentzianMetric 3 g)
    {r₃ : ℝ} {c₃ : OpenPartialHomeomorph M F4} {H₃ : ℝ × (Fin 2 → ℝ) → ℝ}
    {W₃ : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ}
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ} {x₀ : M}
    (hB₃ : IsBrinkmannBall g b x₀ r₃ c₃ H₃ W₃ (fun _ ↦ euclideanBilin2D))
    (hcurl₃ : ∀ p ∈ uxDom r₃, brinkmannCurl W₃ p = 0) :
    ∃ (r₄ : ℝ) (c₄ : OpenPartialHomeomorph M F4) (HBar : ℝ × (Fin 2 → ℝ) → ℝ),
      0 < r₄ ∧ c₄.IsExtendTransChart I ∞ ∧ x₀ ∈ c₄.source ∧ c₄ x₀ = 0 ∧
      c₄.target = Metric.ball 0 r₄ ∧ c₄.source ⊆ c₃.source ∧ ContDiffOn ℝ ∞ HBar (uxDom r₄) ∧
      (∀ z ∈ Metric.ball (0 : F4) r₄, ∀ ξ : F4,
        b (c₄.symm z) (mfderiv 𝓘(ℝ, F4) I c₄.symm z ξ) = ξ.1) ∧
      (∀ z ∈ Metric.ball (0 : F4) r₄, ∀ ξ η : F4,
        g (c₄.symm z) (mfderiv 𝓘(ℝ, F4) I c₄.symm z ξ) (mfderiv 𝓘(ℝ, F4) I c₄.symm z η) =
          ppWaveBilinForm (HBar (z.1, z.2.2)) ξ η) := by
  obtain ⟨hr₃, hc₃_ext, hx₀, hc₃_x₀, hc₃_tgt, _, hW₃, hb₃, hg₃⟩ := hB₃
  have hS₃_open : IsOpen (uxDom r₃) := isOpen_Ioo.prod Metric.isOpen_ball
  obtain ⟨-, hc₃_tgt_sm⟩ := isExtendTransChart_contMDiffOn hc₃_ext
  let φ : ℝ → (Fin 2 → ℝ) → ℝ := fun u y ↦ ∫ t in (0 : ℝ)..1, W₃ (u, t • y) y
  have hmaps_t : Set.MapsTo (fun q : (ℝ × (Fin 2 → ℝ)) × ℝ ↦ (q.1.1, q.2 • q.1.2))
      (uxDom r₃ ×ˢ [[(0 : ℝ), 1]]) (uxDom r₃) := by
    rintro ⟨⟨u, y⟩, t⟩ ⟨⟨hu, hy⟩, ht⟩; refine ⟨hu, ?_⟩
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
    rw [Metric.mem_ball, dist_zero_right] at hy ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hy
  have hker_sm : ContDiffOn ℝ ∞
      (Function.uncurry (fun (q : ℝ × (Fin 2 → ℝ)) (t : ℝ) ↦ W₃ (q.1, t • q.2) q.2))
      (uxDom r₃ ×ˢ [[(0 : ℝ), 1]]) :=
    (hW₃.comp (contDiff_fst.fst.prodMk (contDiff_snd.smul contDiff_fst.snd)).contDiffOn
      hmaps_t).clm_apply contDiffOn_fst.snd
  have hφ_sm : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) ↦ φ q.1 q.2) (uxDom r₃) := by
    rw [contDiffOn_infty]
    exact fun _ ↦ ContDiffOn.parametric_intervalIntegral hS₃_open (hker_sm.of_le (by simp))
  have hφ_0 : φ 0 0 = 0 := by simp [φ]
  have hdφ : ∀ u ∈ Set.Ioo (-r₃) r₃, ∀ y ∈ Metric.ball (0 : Fin 2 → ℝ) r₃,
      fderiv ℝ (φ u) y = W₃ (u, y) := fun u hu y hy ↦ by
    let g_u : (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ := fun x ↦ W₃ (u, x)
    have hg_u_sm : ContDiffOn ℝ ∞ g_u (Metric.ball (0 : Fin 2 → ℝ) r₃) :=
      hW₃.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hx ↦ ⟨hu, hx⟩
    let F_u : (Fin 2 → ℝ) → ℝ → ℝ := fun x t ↦ g_u (t • x) x
    have hsm_y : ContDiffOn ℝ 1 F_u.uncurry (Metric.ball (0 : Fin 2 → ℝ) r₃ ×ˢ [[(0 : ℝ), 1]]) :=
      ((hg_u_sm.comp (contDiff_snd.smul contDiff_fst).contDiffOn
        fun (q : (Fin 2 → ℝ) × ℝ) (hq : q ∈ Metric.ball (0 : Fin 2 → ℝ) r₃ ×ˢ [[(0 : ℝ), 1]]) ↦
          (hmaps_t (show ((u, q.1), q.2) ∈ uxDom r₃ ×ˢ [[(0 : ℝ), 1]] from
            ⟨⟨hu, hq.1⟩, hq.2⟩)).2).clm_apply contDiffOn_fst).of_le (by simp)
    rw [(intervalIntegral.hasFDerivAt_integral_of_contDiffOn
      (Metric.isOpen_ball.mem_nhds hy) hsm_y).fderiv]
    ext v
    have hgu_d : ∀ x ∈ Metric.ball (0 : Fin 2 → ℝ) r₃, DifferentiableAt ℝ g_u x := fun x hx ↦
      (hg_u_sm.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
    have hgu_symm (x : Fin 2 → ℝ) (hx : x ∈ Metric.ball (0 : Fin 2 → ℝ) r₃) (a b' : Fin 2 → ℝ) :
        fderiv ℝ g_u x a b' = fderiv ℝ g_u x b' a := by
      have hc0 := hcurl₃ (u, x) ⟨hu, hx⟩
      rw [brinkmannCurl_apply, sub_eq_zero,
        TauCeti.fderiv_clm_apply_const_apply (hgu_d x hx),
        TauCeti.fderiv_clm_apply_const_apply (hgu_d x hx)] at hc0
      rw [show a = a 0 • Pi.single 0 1 + a 1 • Pi.single 1 1 by ext i; fin_cases i <;> simp,
        show b' = b' 0 • Pi.single 0 1 + b' 1 • Pi.single 1 1 by ext i; fin_cases i <;> simp]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hc0]; ring
    have hfd_t (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (w : Fin 2 → ℝ) :
        fderiv ℝ (fun y' ↦ F_u y' t) y w = t * fderiv ℝ g_u (t • y) y w + g_u (t • y) w := by
      have hty : t • y ∈ Metric.ball (0 : Fin 2 → ℝ) r₃ :=
        (hmaps_t (show ((u, y), t) ∈ uxDom r₃ ×ˢ [[(0 : ℝ), 1]] from
          ⟨⟨hu, hy⟩, Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht⟩)).2
      have hd1 : HasFDerivAt (fun y' ↦ g_u (t • y'))
          ((fderiv ℝ g_u (t • y)).comp (t • ContinuousLinearMap.id ℝ (Fin 2 → ℝ))) y :=
        (hgu_d (t • y) hty).hasFDerivAt.comp y (hasFDerivAt_id y |>.const_smul t)
      have heq := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ L w)
        (hd1.clm_apply (hasFDerivAt_id y)).fderiv
      simp only [add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, smul_apply, map_smul, smul_eq_mul, id_eq] at heq
      change fderiv ℝ (fun y' ↦ g_u (t • y') y') y w = _
      rw [heq, hgu_symm (t • y) hty w y]; ring
    have hcont_t : ContinuousOn (fun t : ℝ ↦ fderiv ℝ (fun y' ↦ F_u y' t) y) [[(0 : ℝ), 1]] := by
      have hg_fd_c := ((contDiffOn_infty_iff_fderiv_of_isOpen Metric.isOpen_ball).mp
        hg_u_sm).2.continuousOn
      have hline_c : ContinuousOn (fun t : ℝ ↦ t • y) [[(0 : ℝ), 1]] :=
        (continuous_id.smul continuous_const).continuousOn
      have hmaps_line : Set.MapsTo (fun t : ℝ ↦ t • y) [[(0 : ℝ), 1]]
          (Metric.ball (0 : Fin 2 → ℝ) r₃) := fun t ht ↦
        (hmaps_t (show ((u, y), t) ∈ uxDom r₃ ×ˢ [[(0 : ℝ), 1]] from ⟨⟨hu, hy⟩, ht⟩)).2
      refine ((continuous_id.continuousOn.smul
          ((hg_fd_c.comp hline_c hmaps_line).clm_apply (continuousOn_const (c := y)))).add
          (hg_u_sm.continuousOn.comp hline_c hmaps_line)).congr fun t ht ↦ ?_
      ext w; simp only [Function.comp_apply]
      exact hfd_t t (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht) w
    have hcomm := (ContinuousLinearMap.apply ℝ ℝ v).intervalIntegral_comp_comm
      (hcont_t.intervalIntegrable (μ := MeasureTheory.volume))
    simp only [ContinuousLinearMap.apply_apply] at hcomm
    change (∫ t in (0 : ℝ)..1, fderiv ℝ (fun y' ↦ F_u y' t) y) v = W₃ (u, y) v; rw [← hcomm]
    have hftc : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ s * g_u (s • y) v) (fderiv ℝ (fun y' ↦ F_u y' t) y v) t := by
      intro t ht; rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
      have hty : t • y ∈ Metric.ball (0 : Fin 2 → ℝ) r₃ :=
        (hmaps_t (show ((u, y), t) ∈ uxDom r₃ ×ˢ [[(0 : ℝ), 1]] from
          ⟨⟨hu, hy⟩, Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht⟩)).2
      have hg_line : HasDerivAt (fun s : ℝ ↦ g_u (s • y) v) (fderiv ℝ g_u (t • y) y v) t := by
        have h1 := ((hgu_d (t • y) hty).clm_apply
          (differentiableAt_const v)).hasFDerivAt.comp_hasDerivAt
          t (by simpa using (hasDerivAt_id t).smul_const y)
        rwa [TauCeti.fderiv_clm_apply_const_apply (hgu_d (t • y) hty)] at h1
      rw [hfd_t t ht v]
      exact ((hasDerivAt_id' t).fun_mul hg_line).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc
      (((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn hcont_t).intervalIntegrable
        (μ := MeasureTheory.volume))]
    simp [g_u]
  obtain ⟨r₄', hr₄', hball_φ⟩ := Metric.isOpen_iff.mp
    (hφ_sm.continuousOn.isOpen_inter_preimage hS₃_open
      (Metric.isOpen_ball (x := (0 : ℝ)) (ε := r₃ / 2))) (0 : ℝ × (Fin 2 → ℝ))
    ⟨⟨⟨neg_lt_zero.mpr hr₃, hr₃⟩, Metric.mem_ball_self hr₃⟩, by simpa [hφ_0] using half_pos hr₃⟩
  let r₄ := min r₄' (r₃ / 2); have hr₄ : 0 < r₄ := lt_min hr₄' (half_pos hr₃)
  have hφ_bound : ∀ u ∈ Set.Ioo (-r₄) r₄, ∀ y ∈ Metric.ball (0 : Fin 2 → ℝ) r₄,
      (u, y) ∈ uxDom r₃ ∧ |φ u y| < r₃ / 2 := fun u hu y hy ↦ by
    have hmem := hball_φ (show (u, y) ∈ Metric.ball (0 : ℝ × (Fin 2 → ℝ)) r₄' by
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs]
      exact ⟨lt_of_lt_of_le (abs_lt.mpr hu) (min_le_left _ _),
        lt_of_lt_of_le (mem_ball_zero_iff.mp hy) (min_le_left _ _)⟩)
    exact ⟨hmem.1, by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hmem.2⟩
  let D₃ : Set F4 := {z : F4 | z.1 ∈ Set.Ioo (-r₄) r₄ ∧ z.2.2 ∈ Metric.ball (0 : Fin 2 → ℝ) r₄}
  have hto₃_sm : ContDiffOn ℝ ∞ (fun z : F4 ↦ ((z.1, z.2.1 - φ z.1 z.2.2, z.2.2) : F4)) D₃ :=
    contDiffOn_fst.prodMk ((contDiff_snd.fst.contDiffOn.sub (hφ_sm.comp
      (contDiff_fst.prodMk contDiff_snd.snd).contDiffOn fun (z : F4) (hz : z ∈ D₃) ↦
        (hφ_bound z.1 hz.1 z.2.2 hz.2).1)).prodMk contDiff_snd.snd.contDiffOn)
  have hinv₃_sm : ContDiffOn ℝ ∞ (fun z : F4 ↦ ((z.1, z.2.1 + φ z.1 z.2.2, z.2.2) : F4))
      (Metric.ball (0 : F4) r₄) :=
    contDiffOn_fst.prodMk ((contDiff_snd.fst.contDiffOn.add (hφ_sm.comp
      (contDiff_fst.prodMk contDiff_snd.snd).contDiffOn
      fun (z : F4) (hz : z ∈ Metric.ball (0 : F4) r₄) ↦ by
        rw [mem_ball_zero_4_iff] at hz; exact (hφ_bound z.1 hz.1 z.2.2 hz.2.2).1)).prodMk
      contDiff_snd.snd.contDiffOn)
  let Φ₃ := mkBallChart D₃ ((isOpen_Ioo.preimage continuous_fst).inter
      (Metric.isOpen_ball.preimage continuous_snd.snd)) r₄
    (fun z ↦ (z.1, z.2.1 - φ z.1 z.2.2, z.2.2)) (fun z ↦ (z.1, z.2.1 + φ z.1 z.2.2, z.2.2))
    hto₃_sm hinv₃_sm
    (fun z hz ↦ by
      rw [mem_ball_zero_4_iff] at hz
      exact ⟨⟨hz.1, hz.2.2⟩, by simpa [add_sub_cancel_right] using (mem_ball_zero_4_iff _).2 hz⟩)
    (fun _ _ _ ↦ Prod.ext rfl (Prod.ext (sub_add_cancel _ _) rfl))
    (fun _ _ ↦ Prod.ext rfl (Prod.ext (add_sub_cancel_right _ _) rfl))
  let c₄ := c₃.trans Φ₃
  have hc₄_ext := isExtendTransChart_trans_of_contDiffOn hc₃_ext Φ₃
    (hto₃_sm.mono Set.inter_subset_left) hinv₃_sm
  have hc₄_tgt : c₄.target = Metric.ball 0 r₄ := by
    ext z; rw [OpenPartialHomeomorph.trans_target]
    refine ⟨fun hz ↦ hz.1, fun hz ↦ ⟨hz, ?_⟩⟩
    rw [Set.mem_preimage, hc₃_tgt, show Φ₃.symm z = (z.1, z.2.1 + φ z.1 z.2.2, z.2.2) from rfl,
      mem_ball_zero_4_iff]
    rw [mem_ball_zero_4_iff] at hz
    obtain ⟨⟨hu₃, hy₃⟩, hφ_lt⟩ := hφ_bound z.1 hz.1 z.2.2 hz.2.2
    have hz2 : |z.2.1| < r₃ / 2 := lt_of_lt_of_le (abs_lt.mpr hz.2.1) (min_le_right _ _)
    exact ⟨hu₃, abs_lt.mp (by linarith [abs_add_le z.2.1 (φ z.1 z.2.2)]), hy₃⟩
  let HBar : ℝ × (Fin 2 → ℝ) → ℝ := fun q ↦ H₃ q - 2 * fderiv ℝ (fun t ↦ φ t q.2) q.1 1
  have hg₄ : ∀ z ∈ Metric.ball (0 : F4) r₄, ∀ ξ η : F4,
      g (c₄.symm z) (mfderiv 𝓘(ℝ, F4) I c₄.symm z ξ) (mfderiv 𝓘(ℝ, F4) I c₄.symm z η) =
        ppWaveBilinForm (HBar (z.1, z.2.2)) ξ η := by
    intro z hz ξ η
    rw [trans_chart_metric_pullback hc₃_tgt_sm Φ₃ hinv₃_sm (fun w hw ↦ hg₃ w (hc₃_tgt ▸ hw))
      (hc₄_tgt.symm ▸ hz)]
    have hz_mem := (mem_ball_zero_4_iff z).1 hz
    have hq_S₃ : (z.1, z.2.2) ∈ uxDom r₃ := (hφ_bound z.1 hz_mem.1 z.2.2 hz_mem.2.2).1
    have hφ_d : DifferentiableAt ℝ (fun q : ℝ × (Fin 2 → ℝ) ↦ φ q.1 q.2) (z.1, z.2.2) :=
      (hφ_sm.contDiffAt (hS₃_open.mem_nhds hq_S₃)).differentiableAt (by simp)
    have hL_fderiv (w : F4) : fderiv ℝ Φ₃.symm z w =
        (w.1, w.2.1 + w.1 * fderiv ℝ (fun t ↦ φ t z.2.2) z.1 1 + W₃ (z.1, z.2.2) w.2.2,
          w.2.2) := by
      change fderiv ℝ (fun w' : F4 ↦ ((w'.1, w'.2.1 + φ w'.1 w'.2.2, w'.2.2) : F4)) z w = _
      rw [fderiv_f4_vshift hφ_d w, hdφ z.1 hq_S₃.1 z.2.2 hq_S₃.2]
    rw [show Φ₃.symm z = (z.1, z.2.1 + φ z.1 z.2.2, z.2.2) from rfl, hL_fderiv ξ, hL_fderiv η]
    simp only [brinkmannBilinForm_apply, ppWaveBilinForm_apply, euclideanBilin2D_apply, HBar]; ring
  obtain ⟨hHBar, -, -, -⟩ := chartMetric_brinkmann_props g hlor hc₄_ext hr₄ hc₄_tgt HBar
    (fun _ ↦ 0) (fun _ ↦ euclideanBilin2D) fun z hz ξ η ↦ by
      rw [hg₄ z hz ξ η]; simp [ppWaveBilinForm_apply, brinkmannBilinForm_apply]
  exact ⟨r₄, c₄, HBar, hr₄, hc₄_ext, by
      rw [OpenPartialHomeomorph.trans_source]; refine ⟨hx₀, ?_⟩; rw [Set.mem_preimage, hc₃_x₀]
      exact ⟨⟨⟨neg_lt_zero.mpr hr₄, hr₄⟩, Metric.mem_ball_self hr₄⟩, by simp [hφ_0, hr₄]⟩,
    by change Φ₃ (c₃ x₀) = 0; rw [hc₃_x₀]
       exact Prod.ext rfl (Prod.ext (by simp [Φ₃, mkBallChart, hφ_0]) rfl), hc₄_tgt,
    fun _ hz ↦ (OpenPartialHomeomorph.trans_source (e := c₃) (e' := Φ₃) ▸ hz).1, hHBar,
    fun z hz ξ ↦ trans_chart_du_pullback hc₃_tgt_sm Φ₃ hinv₃_sm (fun w hw ↦ hb₃ w (hc₃_tgt ▸ hw))
      (hc₄_tgt.symm ▸ hz) hasFDerivAt_fst ξ, hg₄⟩

end ReductionSteps

/-! ### 3. Forward and Converse 4D Ricci-Flat Brinkmann / pp-Wave Theorems -/

section MainTheorems

/-- **4D Ricci-Flat Brinkmann to Harmonic pp-Wave Normal Form (Forward Theorem).**
Let `(M, g)` be a smooth boundaryless Hausdorff 4-dimensional Lorentzian manifold
(`IsLorentzianMetric 3 g`) with Levi-Civita connection `cov`, and let `c₀` be a smooth extended
Brinkmann chart around `x₀` in which `b` reads as `du` and `g` takes the `v`-independent
Brinkmann form `brinkmannBilinForm (H₀' (u, x)) (W₀ (u, x)) (h₀ (u, x))`. If `cov.ricciTensor = 0`
on `c₀.source`, then there exist a radius `r > 0`, a smooth extended chart `c` around `x₀` onto
`Metric.ball 0 r` inside `c₀.source`, and a smooth profile `H : ℝ × (Fin 2 → ℝ) → ℝ` on
`Ioo (-r) r ×ˢ Metric.ball 0 r` such that `b = du`, `g = ppWaveBilinForm (H (u, x))` (in both
pushforward and pullback forms), and `H` is transversely harmonic: `∂_0² H + ∂_1² H = 0`. -/
theorem exists_ppWaveChart_of_ricciFlat_brinkmannChart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H₀ : Type*} [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H₀ M] [T2Space M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hlor : IsLorentzianMetric 3 g)
    {cov : CovariantDerivative I E (TangentSpace I)} [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsLeviCivitaConnection cov) {c₀ : OpenPartialHomeomorph M (ℝ × ℝ × (Fin 2 → ℝ))}
    (hc₀_ext : c₀.IsExtendTransChart I ∞) (H₀' : ℝ × (Fin 2 → ℝ) → ℝ)
    (W₀ : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ)
    (h₀ : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ)
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ} {x₀ : M} (hx₀ : x₀ ∈ c₀.source)
    (hb_coord : ∀ z ∈ c₀.target, ∀ ξ : ℝ × ℝ × (Fin 2 → ℝ),
      b (c₀.symm z) (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) I c₀.symm z ξ) = ξ.1)
    (hg_coord : ∀ z ∈ c₀.target, ∀ ξ η : ℝ × ℝ × (Fin 2 → ℝ),
      g (c₀.symm z) (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) I c₀.symm z ξ)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) I c₀.symm z η) =
        brinkmannBilinForm (H₀' (z.1, z.2.2)) (W₀ (z.1, z.2.2)) (h₀ (z.1, z.2.2)) ξ η)
    (hric : ∀ y ∈ c₀.source, cov.ricciTensor y = 0) :
    ∃ (r : ℝ) (c : OpenPartialHomeomorph M (ℝ × ℝ × (Fin 2 → ℝ))) (H : ℝ × (Fin 2 → ℝ) → ℝ),
      0 < r ∧ c.IsExtendTransChart I ∞ ∧ ContMDiffOn I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) ∞ c c.source ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) I ∞ c.symm c.target ∧ x₀ ∈ c.source ∧ c x₀ = 0 ∧
      c.target = Metric.ball 0 r ∧ c.source ⊆ c₀.source ∧
      ContDiffOn ℝ ∞ H (Set.Ioo (-r) r ×ˢ Metric.ball (0 : Fin 2 → ℝ) r) ∧
      (∀ z ∈ Metric.ball (0 : ℝ × ℝ × (Fin 2 → ℝ)) r, ∀ ξ : ℝ × ℝ × (Fin 2 → ℝ),
        b (c.symm z) (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) I c.symm z ξ) = ξ.1) ∧
      (∀ z ∈ Metric.ball (0 : ℝ × ℝ × (Fin 2 → ℝ)) r, ∀ ξ η : ℝ × ℝ × (Fin 2 → ℝ),
        g (c.symm z) (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) I c.symm z ξ)
          (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) I c.symm z η) =
          ppWaveBilinForm (H (z.1, z.2.2)) ξ η) ∧
      (∀ y ∈ c.source, b y = mvfderiv I (fun y' ↦ (c y').1) y) ∧
      (∀ y ∈ c.source, ∀ u₁ u₂ : TangentSpace I y,
        g y u₁ u₂ = ppWaveBilinForm (H ((c y).1, (c y).2.2))
          (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) c y u₁)
          (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) c y u₂)) ∧
      (∀ u ∈ Set.Ioo (-r) r, ∀ x ∈ Metric.ball (0 : Fin 2 → ℝ) r,
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ H (u, z)) y (Pi.single 0 1)) x (Pi.single 0 1) +
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ H (u, z)) y (Pi.single 1 1))
            x (Pi.single 1 1) = 0) := by
  obtain ⟨r₁, c₁, H₁, W₁, h₁, hB₁, hc₁_sub, hh₁, hh₁_props⟩ :=
    brinkmannChart_shift_center g hlor hc₀_ext H₀' W₀ h₀ hx₀ hb_coord hg_coord
  obtain ⟨r₂, c₂, H₂, W₂, hB₂, hc₂_sub⟩ :=
    brinkmannChart_flatten_transverse g hlor hcov hB₁ hh₁ hh₁_props fun y hy ↦ hric y (hc₁_sub hy)
  obtain ⟨r₃, c₃, H₃, W₃, hB₃, hc₃_sub, hcurl₃⟩ :=
    brinkmannChart_kill_curl g hlor hcov hB₂ fun y hy ↦ hric y (hc₁_sub (hc₂_sub hy))
  obtain ⟨r₄, c₄, HBar, hr₄, hc₄_ext, hx₀₄, hc₄_x₀, hc₄_tgt, hc₄_sub, hHBar, hb₄, hg₄⟩ :=
    brinkmannChart_kill_W g hlor hB₃ hcurl₃
  obtain ⟨hc₄_src, hc₄_tgt_sm⟩ := isExtendTransChart_contMDiffOn hc₄_ext
  have hc₄_sub₀ : c₄.source ⊆ c₀.source := hc₄_sub.trans (hc₃_sub.trans (hc₂_sub.trans hc₁_sub))
  have hb_pull : ∀ y ∈ c₄.source, b y = mvfderiv I (fun y' ↦ (c₄ y').1) y := fun y hy ↦ by
    ext u
    have h1 := hb₄ (c₄ y) (hc₄_tgt ▸ c₄.map_source hy) (mfderiv I 𝓘(ℝ, F4) c₄ y u)
    rw [mfderiv_chart_symm_comp hc₄_src hc₄_tgt_sm hy u, c₄.left_inv hy] at h1
    have hc_d := (hc₄_src.contMDiffAt (c₄.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
    have hcomp := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin 2 → ℝ))).hasFDerivAt.hasMFDerivAt.comp
      y hc_d.hasMFDerivAt).mfderiv
    have h2 : mvfderiv I (fun y' ↦ (c₄ y').1) y u = (mfderiv I 𝓘(ℝ, F4) c₄ y u).1 := by
      change (mfderiv I 𝓘(ℝ) ((ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin 2 → ℝ))) ∘ c₄) y) u = _
      rw [hcomp]; rfl
    exact h1.trans h2.symm
  have hg_pull : ∀ y ∈ c₄.source, ∀ u₁ u₂ : TangentSpace I y,
      g y u₁ u₂ = ppWaveBilinForm (HBar ((c₄ y).1, (c₄ y).2.2))
        (mfderiv I 𝓘(ℝ, F4) c₄ y u₁) (mfderiv I 𝓘(ℝ, F4) c₄ y u₂) := fun y hy u₁ u₂ ↦ by
    have h1 := hg₄ (c₄ y) (hc₄_tgt ▸ c₄.map_source hy)
      (mfderiv I 𝓘(ℝ, F4) c₄ y u₁) (mfderiv I 𝓘(ℝ, F4) c₄ y u₂)
    rwa [mfderiv_chart_symm_comp hc₄_src hc₄_tgt_sm hy u₁,
      mfderiv_chart_symm_comp hc₄_src hc₄_tgt_sm hy u₂, c₄.left_inv hy] at h1
  have hharm : ∀ u ∈ Set.Ioo (-r₄) r₄, ∀ x ∈ Metric.ball (0 : Fin 2 → ℝ) r₄,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ HBar (u, z)) y (Pi.single 0 1)) x (Pi.single 0 1) +
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ HBar (u, z)) y (Pi.single 1 1))
          x (Pi.single 1 1) = 0 := fun u hu x hx ↦ by
    have hcr := coordRicci_zero_at_ball g hcov hr₄ hc₄_ext hc₄_tgt hg₄
      (fun y hy ↦ hric y (hc₄_sub₀ hy)) hu hx
    have hH_at : ContDiffAt ℝ 2 (fun y : F4 ↦ HBar (y.1, y.2.2)) (u, 0, x) :=
      ((hHBar.contDiffAt ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds ⟨hu, hx⟩)).comp
        _ (contDiffAt_fst.prodMk contDiffAt_snd.snd)).of_le (by simp)
    exact (coordRicci_ppWave_eq_zero_iff_fderiv hH_at).mp hcr
  exact ⟨r₄, c₄, HBar, hr₄, hc₄_ext, hc₄_src, hc₄_tgt_sm, hx₀₄, hc₄_x₀, hc₄_tgt, hc₄_sub₀,
    hHBar, hb₄, hg₄, hb_pull, hg_pull, hharm⟩

/-- **4D Ricci-Flat Parallel Null 1-Form to Harmonic pp-Wave Normal Form.**
Combining `exists_brinkmannChart_of_parallel_null_oneForm` with
`exists_ppWaveChart_of_ricciFlat_brinkmannChart`: on any 4D Ricci-flat Lorentzian manifold `(M, g)`
with a smooth parallel null 1-form `b` nonzero at `x₀`, there exists a smooth local pp-wave chart
with `b = du`, `g = ppWaveBilinForm (H(u, x))`, and `∂_0² H + ∂_1² H = 0`. -/
theorem exists_ppWaveChart_of_ricciFlat_parallel_null_oneForm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H₀ : Type*} [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H₀ M] [T2Space M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hlor : IsLorentzianMetric 3 g)
    {cov : CovariantDerivative I E (TangentSpace I)} [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsLeviCivitaConnection cov) {U₀ : Set M} (hU₀ : IsOpen U₀) {x₀ : M} (hx₀ : x₀ ∈ U₀)
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)) U₀)
    (hb_ne : b x₀ ≠ 0) (hb_par : ∀ y ∈ U₀, cov.hom (CovariantDerivative.trivial (I := I) ℝ) b y = 0)
    (hb_null : ∀ y ∈ U₀, g y (g.sharp y (b y)) (g.sharp y (b y)) = 0)
    (hric : ∀ y ∈ U₀, cov.ricciTensor y = 0) :
    ∃ (r : ℝ) (c : OpenPartialHomeomorph M (ℝ × ℝ × (Fin 2 → ℝ))) (H : ℝ × (Fin 2 → ℝ) → ℝ),
      0 < r ∧ c.IsExtendTransChart I ∞ ∧ ContMDiffOn I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) ∞ c c.source ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) I ∞ c.symm c.target ∧ x₀ ∈ c.source ∧ c x₀ = 0 ∧
      c.target = Metric.ball 0 r ∧ c.source ⊆ U₀ ∧
      ContDiffOn ℝ ∞ H (Set.Ioo (-r) r ×ˢ Metric.ball (0 : Fin 2 → ℝ) r) ∧
      (∀ z ∈ Metric.ball (0 : ℝ × ℝ × (Fin 2 → ℝ)) r, ∀ ξ : ℝ × ℝ × (Fin 2 → ℝ),
        b (c.symm z) (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) I c.symm z ξ) = ξ.1) ∧
      (∀ z ∈ Metric.ball (0 : ℝ × ℝ × (Fin 2 → ℝ)) r, ∀ ξ η : ℝ × ℝ × (Fin 2 → ℝ),
        g (c.symm z) (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) I c.symm z ξ)
          (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) I c.symm z η) =
          ppWaveBilinForm (H (z.1, z.2.2)) ξ η) ∧
      (∀ y ∈ c.source, b y = mvfderiv I (fun y' ↦ (c y').1) y) ∧
      (∀ y ∈ c.source, ∀ u₁ u₂ : TangentSpace I y,
        g y u₁ u₂ = ppWaveBilinForm (H ((c y).1, (c y).2.2))
          (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) c y u₁)
          (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) c y u₂)) ∧
      (∀ u ∈ Set.Ioo (-r) r, ∀ x ∈ Metric.ball (0 : Fin 2 → ℝ) r,
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ H (u, z)) y (Pi.single 0 1)) x (Pi.single 0 1) +
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ H (u, z)) y (Pi.single 1 1))
            x (Pi.single 1 1) = 0) := by
  have hdim : Module.finrank ℝ E = 2 + 2 := g.finrank_eq_add_one_of_isLorentzianMetric hlor x₀
  obtain ⟨_, c₀, H₀', W₀, h₀, _, hc₀_ext, _, _, hx₀c₀, _, hc₀_tgt, hc₀_U₀, _, _, _, _, hb₀, hg₀⟩ :=
    exists_brinkmannChart_of_parallel_null_oneForm hdim g hcov hU₀ hx₀ hb hb_ne hb_par hb_null
  obtain ⟨r, c, H, hr, hc_ext, hc_src, hc_tgt, hx₀c, hcx₀, hc_tgt_eq, hc_c₀, hH, hb_c, hg_c,
      hb_pull, hg_pull, hharm⟩ :=
    exists_ppWaveChart_of_ricciFlat_brinkmannChart g hlor hcov hc₀_ext H₀' W₀ h₀ hx₀c₀
      (fun z hz ξ ↦ hb₀ z (hc₀_tgt ▸ hz) ξ) (fun z hz ξ η ↦ hg₀ z (hc₀_tgt ▸ hz) ξ η)
      (fun y hy ↦ hric y (hc₀_U₀ hy))
  exact ⟨r, c, H, hr, hc_ext, hc_src, hc_tgt, hx₀c, hcx₀, hc_tgt_eq, hc_c₀.trans hc₀_U₀,
    hH, hb_c, hg_c, hb_pull, hg_pull, hharm⟩

/-- **Converse pp-Wave Theorem.** If on a smooth extended chart `c : M ⇀ ℝ × ℝ × (Fin 2 → ℝ)`,
a 1-form `b` reads as `du` and the metric `g` reads as `ppWaveBilinForm (H (u, x))` with `H`
transversely harmonic, then on `c.source`: `b` is smooth, nowhere zero, null, `cov`-parallel, and
`cov.ricciTensor` vanishes identically. -/
theorem ricciTensor_eq_zero_and_parallel_null_of_ppWaveChart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H₀ : Type*} [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H₀ M] [T2Space M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov : CovariantDerivative I E (TangentSpace I)} [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsLeviCivitaConnection cov) {c : OpenPartialHomeomorph M (ℝ × ℝ × (Fin 2 → ℝ))}
    (hc_ext : c.IsExtendTransChart I ∞) (H : ℝ × (Fin 2 → ℝ) → ℝ)
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb_coord : ∀ z ∈ c.target, ∀ ξ : ℝ × ℝ × (Fin 2 → ℝ),
      b (c.symm z) (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) I c.symm z ξ) = ξ.1)
    (hg_coord : ∀ z ∈ c.target, ∀ ξ η : ℝ × ℝ × (Fin 2 → ℝ),
      g (c.symm z) (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) I c.symm z ξ)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) I c.symm z η) =
        ppWaveBilinForm (H (z.1, z.2.2)) ξ η)
    (hH_harm : ∀ z ∈ c.target,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun t ↦ H (z.1, t)) y (Pi.single 0 1)) z.2.2 (Pi.single 0 1) +
        fderiv ℝ (fun y ↦ fderiv ℝ (fun t ↦ H (z.1, t)) y (Pi.single 1 1))
          z.2.2 (Pi.single 1 1) = 0) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (b y))
      c.source ∧ (∀ y ∈ c.source, b y ≠ 0) ∧
    (∀ y ∈ c.source, g y (g.sharp y (b y)) (g.sharp y (b y)) = 0) ∧
    (∀ y ∈ c.source, cov.hom (CovariantDerivative.trivial (I := I) ℝ) b y = 0) ∧
    (∀ y ∈ c.source, cov.ricciTensor y = 0) := by
  obtain ⟨hb_sm, hb_ne, hb_null, hb_par⟩ := isParallel_and_null_of_brinkmannChart g hcov hc_ext
    H (fun _ ↦ 0) (fun _ ↦ euclideanBilin2D) hb_coord fun z hz ξ η ↦ by
      rw [hg_coord z hz ξ η]
      simp only [ppWaveBilinForm_apply, brinkmannBilinForm_apply, euclideanBilin2D_apply,
        zero_apply, mul_zero, add_zero]
  obtain ⟨hc_src, hc_tgt⟩ := isExtendTransChart_contMDiffOn hc_ext
  have hG_sm := contDiffOn_chart_metric_G g hc_ext Subset.rfl hg_coord
  have hH_sm : ContDiffOn ℝ ∞ (fun z : F4 ↦ H (z.1, z.2.2)) c.target :=
    ((hG_sm.clm_apply (contDiffOn_const (c := ((1, 0, 0) : F4)))).clm_apply
      (contDiffOn_const (c := ((1, 0, 0) : F4)))).congr fun _ _ ↦ by simp [ppWaveBilinForm_apply]
  refine ⟨hb_sm, hb_ne, hb_null, hb_par, fun y hy ↦ ?_⟩
  rw [ricciTensor_eq_zero_iff_coordRicci_eq_zero_of_chart g hcov hc_src hc_tgt hg_coord hy]
  exact (coordRicci_ppWave_eq_zero_iff_fderiv
    ((hH_sm.contDiffAt (c.open_target.mem_nhds (c.map_source hy))).of_le (by simp))).2
    (hH_harm (c y) (c.map_source hy))

end MainTheorems

/-! ### 4. Concrete Non-Flat 4D Gravitational pp-Wave Witness -/

section Witness4D

/-- Profile function `H(u, x) = x₀² - x₁²` for the non-flat Ricci-flat 4D pp-wave witness. -/
def ppWaveWitness4H (p : ℝ × (Fin 2 → ℝ)) : ℝ := p.2 0 ^ 2 - p.2 1 ^ 2

/-- Evaluation identity for `ppWaveWitness4H`. -/
@[simp, grind =] theorem ppWaveWitness4H_apply (p : ℝ × (Fin 2 → ℝ)) :
    ppWaveWitness4H p = p.2 0 ^ 2 - p.2 1 ^ 2 := by simp [ppWaveWitness4H]

/-- Unapplied function-valued definitional equation for `ppWaveWitness4H`. -/
theorem ppWaveWitness4H_def :
    ppWaveWitness4H = fun p : ℝ × (Fin 2 → ℝ) ↦ p.2 0 ^ 2 - p.2 1 ^ 2 :=
  funext ppWaveWitness4H_apply

/-- Pointwise bilinear form `-2 du dv + (x₀² - x₁²) du² + dx₀² + dx₁²` on `ℝ × ℝ × (Fin 2 → ℝ)`. -/
def ppWaveWitness4Bilin (p : ℝ × ℝ × (Fin 2 → ℝ)) :
    (ℝ × ℝ × (Fin 2 → ℝ)) →L[ℝ] (ℝ × ℝ × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
  ppWaveBilinForm (ppWaveWitness4H (p.1, p.2.2))

/-- Evaluation identity for `ppWaveWitness4Bilin`. -/
@[simp, grind =] theorem ppWaveWitness4Bilin_apply (p a b : ℝ × ℝ × (Fin 2 → ℝ)) :
    ppWaveWitness4Bilin p a b =
      -(a.1 * b.2.1 + b.1 * a.2.1) + (p.2.2 0 ^ 2 - p.2.2 1 ^ 2) * (a.1 * b.1) +
        (a.2.2 0 * b.2.2 0 + a.2.2 1 * b.2.2 1) := by simp [ppWaveWitness4Bilin]

/-- Unapplied function-valued definitional equation for `ppWaveWitness4Bilin`. -/
theorem ppWaveWitness4Bilin_def :
    ppWaveWitness4Bilin = fun p : ℝ × ℝ × (Fin 2 → ℝ) ↦
      ppWaveBilinForm (ppWaveWitness4H (p.1, p.2.2)) :=
  funext fun p ↦ ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦ by
    simp [ppWaveWitness4Bilin_apply, ppWaveBilinForm_apply, ppWaveWitness4H_apply]

/-- Smooth 4D Lorentzian Ricci-flat non-flat pp-wave metric
`-2 du dv + (x₀² - x₁²) du² + dx₀² + dx₁²` on `ℝ × ℝ × (Fin 2 → ℝ)`. -/
def ppWaveWitness4Metric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ))) (M := ℝ × ℝ × (Fin 2 → ℝ)) where
  toContMDiffSection := ⟨ppWaveWitness4Bilin, by
    refine (contMDiff_hom_iff (V := TangentSpace 𝓘(ℝ, F4))
      (W := fun y ↦ TangentSpace 𝓘(ℝ, F4) y →L[ℝ] ℝ)
      (fun p ↦ (ppWaveWitness4Bilin p : _))).2 fun s hs ↦
      (contMDiff_hom_iff (V := TangentSpace 𝓘(ℝ, F4)) (W := Bundle.Trivial F4 ℝ)
        (fun p ↦ (ppWaveWitness4Bilin p (s p) : _))).2 fun t ht ↦ ?_
    have hs' : ContDiff ℝ ∞ s := contMDiff_vectorSpace_iff_contDiff.mp hs
    have ht' : ContDiff ℝ ∞ t := contMDiff_vectorSpace_iff_contDiff.mp ht
    have hval : ContDiff ℝ ∞ (fun p ↦ ppWaveWitness4Bilin p (s p) (t p)) := by
      rw [show (fun p ↦ ppWaveWitness4Bilin p (s p) (t p)) = fun p ↦
          -((s p).1 * (t p).2.1 + (t p).1 * (s p).2.1) +
            (p.2.2 0 ^ 2 - p.2.2 1 ^ 2) * ((s p).1 * (t p).1) +
            ((s p).2.2 0 * (t p).2.2 0 + (s p).2.2 1 * (t p).2.2 1) from
        funext fun p ↦ ppWaveWitness4Bilin_apply p (s p) (t p)]
      fun_prop
    intro x; rw [contMDiffAt_section_iff]
    simp only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply]
    exact (contMDiff_iff_contDiff.mpr hval) x⟩
  symm := fun _ ↦ ppWaveBilinForm_isSymm _
  nondegenerate := fun _ ↦ ppWaveBilinForm_nondegenerate _

/-- Evaluation identity for `ppWaveWitness4Metric`. -/
@[simp] theorem ppWaveWitness4Metric_apply (p a b : ℝ × ℝ × (Fin 2 → ℝ)) :
    ppWaveWitness4Metric p a b = ppWaveWitness4Bilin p a b := by
  change ppWaveWitness4Bilin p a b = _; rfl

/-- `ppWaveWitness4Metric` is a Lorentzian metric of signature `(3, 1)`. -/
theorem isLorentzianMetric_ppWaveWitness4Metric : IsLorentzianMetric 3 ppWaveWitness4Metric :=
  isLorentzianMetric_of_ppWaveBilinForm ppWaveWitness4Metric (p₀ := 0) (H := 0)
    (fun _ _ ↦ by simp [ppWaveWitness4Metric_apply, ppWaveWitness4Bilin_apply])

private def ppWaveWitness4Chart : OpenPartialHomeomorph F4 F4 :=
  (OpenPartialHomeomorph.refl F4).extendTrans 𝓘(ℝ, F4) (Homeomorph.refl F4)

private theorem ppWaveWitness4Chart_props :
    ppWaveWitness4Chart.IsExtendTransChart 𝓘(ℝ, F4) ∞ ∧ (ppWaveWitness4Chart.symm : F4 → F4) = id ∧
    (∀ z : F4, ppWaveWitness4Chart z = z) ∧ (∀ z : F4, z ∈ ppWaveWitness4Chart.source) ∧
    (∀ z : F4, mfderiv 𝓘(ℝ, F4) 𝓘(ℝ, F4) ppWaveWitness4Chart.symm z =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, F4) z)) ∧
    (∀ z ∈ ppWaveWitness4Chart.target, ∀ ξ η : F4,
      ppWaveWitness4Metric (ppWaveWitness4Chart.symm z)
        (mfderiv 𝓘(ℝ, F4) 𝓘(ℝ, F4) ppWaveWitness4Chart.symm z ξ)
        (mfderiv 𝓘(ℝ, F4) 𝓘(ℝ, F4) ppWaveWitness4Chart.symm z η) =
        ppWaveBilinForm (ppWaveWitness4H (z.1, z.2.2)) ξ η) := by
  have hsymm : (ppWaveWitness4Chart.symm : F4 → F4) = id :=
    funext fun _ ↦ by simp [ppWaveWitness4Chart]
  refine ⟨OpenPartialHomeomorph.isExtendTransChart_extendTrans
      (contDiffGroupoid ∞ 𝓘(ℝ, F4)).id_mem_maximalAtlas contDiff_id contDiff_id,
    hsymm, fun _ ↦ by simp [ppWaveWitness4Chart], fun _ ↦ by simp [ppWaveWitness4Chart],
    fun _ ↦ by rw [hsymm, mfderiv_id], fun z _ ξ η ↦ by
      have hmf : mfderiv 𝓘(ℝ, F4) 𝓘(ℝ, F4) ppWaveWitness4Chart.symm z =
          ContinuousLinearMap.id ℝ F4 := by rw [hsymm, mfderiv_id]; rfl
      rw [hmf, hsymm]; exact (ppWaveWitness4Metric_apply z ξ η).trans
        (by rw [ppWaveWitness4Bilin_def])⟩

private theorem contDiff_ppWaveWitness4H :
    ContDiff ℝ ∞ (fun y : F4 ↦ ppWaveWitness4H (y.1, y.2.2)) := by
  rw [show (fun y : F4 ↦ ppWaveWitness4H (y.1, y.2.2)) = fun y : F4 ↦ y.2.2 0 ^ 2 - y.2.2 1 ^ 2
    from funext fun _ ↦ ppWaveWitness4H_apply _]; fun_prop

private theorem ppWaveWitness4H_d2 (u : ℝ) (x : Fin 2 → ℝ) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fun t ↦ ppWaveWitness4H (u, t)) y (Pi.single 0 1))
        x (Pi.single 0 1) = 2 ∧
    fderiv ℝ (fun y ↦ fderiv ℝ (fun t ↦ ppWaveWitness4H (u, t)) y (Pi.single 1 1))
        x (Pi.single 1 1) = -2 := by
  let pr (i : Fin 2) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  have hderiv (z : Fin 2 → ℝ) : fderiv ℝ (fun t : Fin 2 → ℝ ↦ ppWaveWitness4H (u, t)) z =
      (2 * z 0) • pr 0 - (2 * z 1) • pr 1 := by
    rw [show (fun t : Fin 2 → ℝ ↦ ppWaveWitness4H (u, t)) = (fun t ↦ pr 0 t ^ 2) -
          (fun t ↦ pr 1 t ^ 2) from funext fun t ↦ ppWaveWitness4H_apply (u, t),
      (((pr 0).hasFDerivAt (x := z)).pow 2 |>.sub (((pr 1).hasFDerivAt (x := z)).pow 2)).fderiv]
    simp [pr]
  refine ⟨by
      have h0 : (fun y ↦ fderiv ℝ (fun t ↦ ppWaveWitness4H (u, t)) y (Pi.single 0 1)) =
          fun y ↦ 2 * y 0 := funext fun y ↦ by rw [hderiv]; simp [pr]
      rw [h0]
      simpa [pr] using congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single 0 1))
        (((pr 0).hasFDerivAt (x := x)).const_mul 2).fderiv,
    by
      have h1 : (fun y ↦ fderiv ℝ (fun t ↦ ppWaveWitness4H (u, t)) y (Pi.single 1 1)) =
          fun y ↦ (-2 : ℝ) * y 1 := funext fun y ↦ by rw [hderiv]; simp [pr]
      rw [h1]
      simpa [pr] using congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single 1 1))
        (((pr 1).hasFDerivAt (x := x)).const_mul (-2 : ℝ)).fderiv⟩

/-- `ppWaveWitness4Metric` is Ricci-flat everywhere on `ℝ × ℝ × (Fin 2 → ℝ)`. -/
theorem ppWaveWitness4Metric_ricciTensor_eq_zero
    {cov : CovariantDerivative 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) (ℝ × ℝ × (Fin 2 → ℝ))
      (TangentSpace 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)))} [ContMDiffCovariantDerivative cov ∞]
    (hcov : ppWaveWitness4Metric.IsLeviCivitaConnection cov) (p : ℝ × ℝ × (Fin 2 → ℝ)) :
    cov.ricciTensor p = 0 := by
  obtain ⟨hc_ext, -, hc_app, hc_mem, -, hg_coord⟩ := ppWaveWitness4Chart_props
  obtain ⟨hc_src, hc_tgt⟩ := isExtendTransChart_contMDiffOn hc_ext
  rw [ricciTensor_eq_zero_iff_coordRicci_eq_zero_of_chart ppWaveWitness4Metric hcov
    hc_src hc_tgt hg_coord (hc_mem p), hc_app p]
  refine (coordRicci_ppWave_eq_zero_iff_fderiv
    (contDiff_ppWaveWitness4H.contDiffAt.of_le (by simp))).2 ?_
  obtain ⟨h0, h1⟩ := ppWaveWitness4H_d2 p.1 p.2.2; rw [h0, h1]; norm_num

/-- `ppWaveWitness4Metric` has everywhere nonzero Riemann curvature tensor. -/
theorem ppWaveWitness4Metric_curvatureTensor_ne_zero
    {cov : CovariantDerivative 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) (ℝ × ℝ × (Fin 2 → ℝ))
      (TangentSpace 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)))} [ContMDiffCovariantDerivative cov ∞]
    (hcov : ppWaveWitness4Metric.IsLeviCivitaConnection cov) (p : ℝ × ℝ × (Fin 2 → ℝ)) :
    cov.curvatureTensor p ≠ 0 := by
  obtain ⟨hc_ext, -, hc_app, hc_mem, -, hg_coord⟩ := ppWaveWitness4Chart_props
  obtain ⟨hc_src, hc_tgt⟩ := isExtendTransChart_contMDiffOn hc_ext
  intro hzero
  rw [curvatureTensor_eq_zero_iff_coordCurvature_eq_zero_of_chart ppWaveWitness4Metric hcov
    hc_src hc_tgt hg_coord (hc_mem p), hc_app p, coordCurvature_eq_zero_iff] at hzero
  have h2 : (coordCurvature (fun y : F4 ↦ ppWaveBilinForm (ppWaveWitness4H (y.1, y.2.2))) p
      (0, 0, Pi.single 0 1) (1, 0, 0) (1, 0, 0)).2.2 0 = 0 :=
    congrArg (fun q : F4 ↦ q.2.2 0) (hzero (0, 0, Pi.single 0 1) (1, 0, 0) (1, 0, 0))
  rw [coordCurvature_ppWave_transverse_x (contDiff_ppWaveWitness4H.contDiffAt.of_le (by simp))
    0 (1, 0, 0) (1, 0, 0)] at h2
  have hH_t : ContDiff ℝ (2 : ℕ∞) (fun t : Fin 2 → ℝ ↦ ppWaveWitness4H (p.1, t)) := by
    rw [show (fun t : Fin 2 → ℝ ↦ ppWaveWitness4H (p.1, t)) = fun t ↦ t 0 ^ 2 - t 1 ^ 2 from
      funext fun _ ↦ ppWaveWitness4H_apply _]; fun_prop
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (fun t ↦ ppWaveWitness4H (p.1, t))) p.2.2 :=
    (hH_t.fderiv_right (m := 1) (by norm_num)).contDiffAt.differentiableAt one_ne_zero
  rw [iteratedFDeriv_two_eq_fderiv_fderiv hfd_diff, (ppWaveWitness4H_d2 p.1 p.2.2).1] at h2
  norm_num at h2

/-- **Non-Flat 4D Gravitational pp-Wave Witness.** On `ℝ × ℝ × (Fin 2 → ℝ)` with
`ppWaveWitness4Metric`, `IsLorentzianMetric 3` holds, `b = du` is everywhere smooth, nowhere zero,
null, and parallel, the Ricci tensor vanishes identically, yet the Riemann curvature tensor is
nonzero everywhere. -/
theorem ppWaveWitness4Metric_witness :
    let cov := ppWaveWitness4Metric.leviCivitaConnection
    let _ : ContMDiffCovariantDerivative cov ∞ :=
      ppWaveWitness4Metric.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative
        le_rfl
    let b : (p : ℝ × ℝ × (Fin 2 → ℝ)) → TangentSpace 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) p →L[ℝ] ℝ :=
      fun _ ↦ ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin 2 → ℝ))
    IsLorentzianMetric 3 ppWaveWitness4Metric ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ))
        (𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)).prod 𝓘(ℝ, (ℝ × ℝ × (Fin 2 → ℝ)) →L[ℝ] ℝ)) ∞
        (fun p ↦ TotalSpace.mk' ((ℝ × ℝ × (Fin 2 → ℝ)) →L[ℝ] ℝ)
          (E := fun z ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) z →L[ℝ] ℝ) p (b p)) ∧
      (∀ p : ℝ × ℝ × (Fin 2 → ℝ), b p ≠ 0) ∧
      (∀ p : ℝ × ℝ × (Fin 2 → ℝ), ppWaveWitness4Metric p (ppWaveWitness4Metric.sharp p (b p))
        (ppWaveWitness4Metric.sharp p (b p)) = 0) ∧
      (∀ p : ℝ × ℝ × (Fin 2 → ℝ), cov.hom (CovariantDerivative.trivial ℝ) b p = 0) ∧
      (∀ p : ℝ × ℝ × (Fin 2 → ℝ), cov.ricciTensor p = 0) ∧
      (∀ p : ℝ × ℝ × (Fin 2 → ℝ), cov.curvatureTensor p ≠ 0) := by
  let hlc := ppWaveWitness4Metric.isLeviCivitaConnection_leviCivitaConnection
  let _ : ContMDiffCovariantDerivative ppWaveWitness4Metric.leviCivitaConnection ∞ :=
    hlc.contMDiffCovariantDerivative le_rfl
  obtain ⟨hc_ext, -, -, -, hmf, hg_coord⟩ := ppWaveWitness4Chart_props
  let b : (p : F4) → TangentSpace 𝓘(ℝ, F4) p →L[ℝ] ℝ :=
    fun _ ↦ ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin 2 → ℝ))
  obtain ⟨hb_sm, hb_ne, hb_null, hb_par⟩ := isParallel_and_null_of_brinkmannChart (b := b)
    ppWaveWitness4Metric hlc hc_ext ppWaveWitness4H (fun _ ↦ 0) (fun _ ↦ euclideanBilin2D)
    (fun z _ _ ↦ by rw [hmf z]; rfl) (fun z hz ξ η ↦ by
      rw [hg_coord z hz ξ η]; simp [ppWaveBilinForm_apply, brinkmannBilinForm_apply])
  have hc_src : ppWaveWitness4Chart.source = Set.univ := by simp [ppWaveWitness4Chart]
  rw [hc_src] at hb_sm hb_ne hb_null hb_par
  exact ⟨isLorentzianMetric_ppWaveWitness4Metric, contMDiffOn_univ.mp hb_sm,
    fun p ↦ hb_ne p trivial, fun p ↦ hb_null p trivial, fun p ↦ hb_par p trivial,
    ppWaveWitness4Metric_ricciTensor_eq_zero hlc, ppWaveWitness4Metric_curvatureTensor_ne_zero hlc⟩

end Witness4D
end PseudoRiemannian
end
