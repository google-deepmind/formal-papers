module

public import PaperLib.Geometry.SymplecticFloer.CurveRegularity
public import PaperLib.Geometry.SymplecticFloer.IsothermalChart
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
public import TauCeti.Geometry.Symplectic.Manifold.Darboux

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.FDeriv.PullbackEnd
import TauCeti.Analysis.Hofer
import TauCeti.Analysis.RCLike.OperatorNorm
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Symplectic.CompatibleMetric
import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.MeanValue

/-!
# Finite Darboux Atlases and Manifold Mean-Value Inequality

On a compact boundaryless symplectic manifold `(M, σ)` equipped with a tamed smooth almost complex
structure `J`, this file constructs a finite atlas of `L²`-Euclidean Darboux charts with uniform
taming, norm, and Euclidean mean-value constants (`TauCeti.DarbouxAtlas`).

Using Hofer's lemma together with a radial chart-capture argument, we derive a one-shot manifold
small-energy mean-value inequality (`TauCeti.DarbouxAtlas.exists_manifold_mean_value`), which
simultaneously traps small-energy curves on the half-disc inside a single Darboux chart and bounds
their center area density by their disc energy.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Module Set Topology
open scoped ContDiff Manifold Real RealInnerProductSpace

namespace TauCeti

/-! ### Standard `L²` symplectic model space -/

section SymplModel

/-- The `L²`-product model space `ℝⁿ ×₂ ℝⁿ` carrying the standard compatible triple
`(stdSympL2 n, stdJ0L2 n, ⟪·, ·⟫)`. -/
abbrev SymplSpace (n : ℕ) :=
  WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))

/-- The canonical continuous linear equivalence `SymplSpace n ≃L[ℝ] ℝⁿ × ℝⁿ`. -/
def toProdL2 (n : ℕ) :
    SymplSpace n ≃L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))

/-- The standard symplectic form transported to `SymplSpace n`. -/
def stdSympL2 (n : ℕ) : SymplecticForm (SymplSpace n) where
  toBilinForm :=
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).toBilinForm.compl₁₂
      (toProdL2 n).toLinearMap (toProdL2 n).toLinearMap
  isAlt := fun u ↦ (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).isAlt (toProdL2 n u)
  nondegenerate := by
    refine (LinearMap.IsAlt.isRefl
      (B := (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).toBilinForm.compl₁₂
        (toProdL2 n).toLinearMap (toProdL2 n).toLinearMap)
      (fun u ↦ (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).isAlt
        (toProdL2 n u))).nondegenerate_iff_separatingLeft.mpr ?_
    intro u hu
    apply (toProdL2 n).injective
    rw [map_zero]
    refine (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).separatingLeft (toProdL2 n u)
      fun w ↦ ?_
    simpa [LinearMap.compl₁₂_apply] using hu ((toProdL2 n).symm w)

@[simp]
theorem stdSympL2_apply (n : ℕ) (u w : SymplSpace n) :
    stdSympL2 n u w = stdSymplecticForm (toProdL2 n u) (toProdL2 n w) := by
  unfold stdSympL2
  rfl

/-- The standard compatible almost complex structure transported to `SymplSpace n`. -/
def stdJ0L2 (n : ℕ) : AlmostComplexStructure (SymplSpace n) where
  toLinearMap :=
    (toProdL2 n).symm.toLinearMap.comp
      ((AlmostComplexStructure.product (EuclideanSpace ℝ (Fin n))).toLinearMap.comp
        (toProdL2 n).toLinearMap)
  square_neg := by
    ext u
    change (toProdL2 n).symm
      (AlmostComplexStructure.product _ (toProdL2 n ((toProdL2 n).symm
        (AlmostComplexStructure.product _ (toProdL2 n u))))) = -u
    rw [(toProdL2 n).apply_symm_apply, AlmostComplexStructure.apply_apply, map_neg,
      (toProdL2 n).symm_apply_apply]

/-- The standard form `stdSympL2 n` and `stdJ0L2 n` reproduce the `L²` inner product. -/
theorem stdSympL2_apply_stdJ0L2 (n : ℕ) (u w : SymplSpace n) :
    stdSympL2 n u (stdJ0L2 n w) = ⟪u, w⟫ := by
  change stdSymplecticForm (toProdL2 n u)
    (toProdL2 n ((toProdL2 n).symm (AlmostComplexStructure.product _ (toProdL2 n w)))) = ⟪u, w⟫
  rw [(toProdL2 n).apply_symm_apply, stdSymplecticForm_apply]
  have h1 : (AlmostComplexStructure.product (EuclideanSpace ℝ (Fin n)) (toProdL2 n w)).1 =
      -(toProdL2 n w).2 := rfl
  have h2 : (AlmostComplexStructure.product (EuclideanSpace ℝ (Fin n)) (toProdL2 n w)).2 =
      (toProdL2 n w).1 := rfl
  rw [h1, h2, inner_neg_right, sub_neg_eq_add, WithLp.prod_inner_apply]
  rfl

/-- Cauchy–Schwarz bound for `stdSympL2 n`. -/
theorem stdSympL2_abs_le (n : ℕ) (u w : SymplSpace n) :
    |stdSympL2 n u w| ≤ ‖u‖ * ‖w‖ :=
  SymplecticForm.abs_apply_le_norm_mul_norm (stdSympL2_apply_stdJ0L2 n) u w

/-- `(toProdL2 n).symm` is a linear symplectomorphism from `stdSymplecticForm` to `stdSympL2 n`. -/
theorem isSymplectomorphism_toProdL2_symm (n : ℕ) :
    SymplecticForm.IsSymplectomorphism
      (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))) (stdSympL2 n)
      (toProdL2 n).symm.toLinearEquiv := by
  rw [SymplecticForm.isSymplectomorphism_iff]
  intro u w
  rw [stdSympL2_apply]
  change stdSymplecticForm (toProdL2 n ((toProdL2 n).symm u))
    (toProdL2 n ((toProdL2 n).symm w)) = stdSymplecticForm u w
  rw [(toProdL2 n).apply_symm_apply, (toProdL2 n).apply_symm_apply]

end SymplModel

/-! ### Smoothness of chart pushforwards -/

section ChartPushforward

variable {E' H' M G : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Pushing a smooth almost complex structure forward along a smooth partial diffeomorphism into a
normed space produces a smooth endomorphism field on the chart target. -/
theorem contDiffOn_chartPushforward [BoundarylessManifold I' M]
    (J : SmoothAlmostComplexStructure I' M)
    (ψ : PartialDiffeomorph I' 𝓘(ℝ, G) M G ∞) :
    ContDiffOn ℝ ∞ (J.chartPushforward ψ.toOpenPartialHomeomorph) ψ.target := by
  intro p₀ hp₀
  let x : M := ψ.symm p₀
  let eM := extChartPartialDiffeomorph I' ∞ x
  have hx_eM : x ∈ eM.source :=
    (mem_extChartPartialDiffeomorph_source I' ∞ x).2 BoundarylessManifold.isInteriorPoint
  let e : OpenPartialHomeomorph G E' :=
    ψ.toOpenPartialHomeomorph.symm.trans eM.toOpenPartialHomeomorph
  have hp₀_e : p₀ ∈ e.source := ⟨hp₀, hx_eM⟩
  have he_cont : ContDiffOn ℝ ∞ e e.source :=
    contMDiffOn_iff_contDiffOn.mp
      (eM.contMDiffOn_toFun.comp (ψ.contMDiffOn_invFun.mono fun p hp ↦ hp.1)
        (fun p hp ↦ hp.2))
  have hes_cont : ContDiffOn ℝ ∞ e.symm e.target :=
    contMDiffOn_iff_contDiffOn.mp
      (ψ.contMDiffOn_toFun.comp (eM.contMDiffOn_invFun.mono fun y hy ↦ hy.1)
        (fun y hy ↦ hy.2))
  have hsub_t : e.target ⊆ (extChartAt I' x).target := fun y hy ↦
    (extChartPartialDiffeomorph_target I' ∞ x ▸ interior_subset) hy.1
  have hJ_e : ContDiffOn ℝ ∞ (J.inChart x) e.target :=
    (J.contDiffOn_inChart x).mono hsub_t
  have hpb : ContDiffOn ℝ ∞ (e.pullbackEnd (J.inChart x)) e.source :=
    e.contDiffOn_pullbackEnd he_cont hes_cont hJ_e (by simp)
  have heq : ∀ p ∈ e.source,
      J.chartPushforward ψ.toOpenPartialHomeomorph p = e.pullbackEnd (J.inChart x) p := by
    intro p hp
    have hp_t : p ∈ ψ.target := hp.1
    have hq_eM : ψ.symm p ∈ eM.source := hp.2
    have hep_t : e p ∈ eM.target := (e.map_source hp).1
    have hψd : MDifferentiableAt I' 𝓘(ℝ, G) ψ (ψ.symm p) :=
      ψ.mdifferentiableAt (by simp) (ψ.map_target hp_t)
    have hψsd : MDifferentiableAt 𝓘(ℝ, G) I' ψ.symm p :=
      ψ.symm.mdifferentiableAt (by simp) hp_t
    have heMd : MDifferentiableAt I' 𝓘(ℝ, E') eM (ψ.symm p) :=
      eM.mdifferentiableAt (by simp) hq_eM
    have heMsd : MDifferentiableAt 𝓘(ℝ, E') I' eM.symm (e p) :=
      eM.symm.mdifferentiableAt (by simp) hep_t
    have hfd_e (w : G) : fderiv ℝ e p w =
        mfderiv I' 𝓘(ℝ, E') eM (ψ.symm p) (mfderiv 𝓘(ℝ, G) I' ψ.symm p w) := by
      have h1 := mfderiv_comp p heMd hψsd
      have h2 : mfderiv 𝓘(ℝ, G) 𝓘(ℝ, E') (eM ∘ ψ.symm) p = fderiv ℝ e p := mfderiv_eq_fderiv
      rw [← h2, h1]; rfl
    have heMs_eq : eM.symm (e p) = ψ.symm p := eM.toPartialEquiv.left_inv hq_eM
    have hfd_es (v : E') : fderiv ℝ e.symm (e p) v =
        mfderiv I' 𝓘(ℝ, G) ψ (eM.symm (e p)) (mfderiv 𝓘(ℝ, E') I' eM.symm (e p) v) := by
      have hψd' : MDifferentiableAt I' 𝓘(ℝ, G) ψ (eM.symm (e p)) := heMs_eq ▸ hψd
      have h1 := mfderiv_comp (e p) hψd' heMsd
      have h2 : mfderiv 𝓘(ℝ, E') 𝓘(ℝ, G) (ψ ∘ eM.symm) (e p) = fderiv ℝ e.symm (e p) :=
        mfderiv_eq_fderiv
      rw [← h2, h1]; rfl
    have huniq : UniqueMDiffWithinAt 𝓘(ℝ, E') (Set.range I') (e p) :=
      (eM.open_target.uniqueMDiffOn (e p) hep_t).mono
        (fun y hy ↦ (extChartAt_target_subset_range x)
          ((extChartPartialDiffeomorph_target I' ∞ x ▸ interior_subset) hy))
    have hJin (v : E') :
        J.inChart x (e p) v =
          mfderiv I' 𝓘(ℝ, E') eM (eM.symm (e p))
            (J (eM.symm (e p)) (mfderiv 𝓘(ℝ, E') I' eM.symm (e p) v)) := by
      rw [J.inChart_apply_eq_mfderiv x (hsub_t (e.map_source hp))]
      have he_fun : (extChartAt I' x : M → E') = eM :=
        (coe_extChartPartialDiffeomorph I' ∞ x).symm
      have hes_fun : ((extChartAt I' x).symm : E' → M) = eM.symm :=
        funext fun y ↦ (extChartPartialDiffeomorph_symm_apply I' ∞ x y).symm
      rw [he_fun, hes_fun, mfderivWithin_eq_mfderiv huniq heMsd]
    ext w
    rw [e.pullbackEnd_apply, hfd_es, hJin, hfd_e]
    have hright_eM (u : TangentSpace I' (eM.symm (e p))) :
        mfderiv 𝓘(ℝ, E') I' eM.symm (e p)
          (mfderiv I' 𝓘(ℝ, E') eM (eM.symm (e p)) u) = u := by
      have h1 := eM.mfderiv_symm_apply_mfderiv_apply (by simp) (eM.map_target hep_t) u
      rw [eM.right_inv hep_t] at h1
      exact h1
    have hleft_eM : mfderiv 𝓘(ℝ, E') I' eM.symm (e p)
        (mfderiv I' 𝓘(ℝ, E') eM (ψ.symm p) (mfderiv 𝓘(ℝ, G) I' ψ.symm p w)) =
        mfderiv 𝓘(ℝ, G) I' ψ.symm p w :=
      eM.mfderiv_symm_apply_mfderiv_apply (by simp) hq_eM (mfderiv 𝓘(ℝ, G) I' ψ.symm p w)
    rw [hright_eM, hleft_eM]
    have hstep : mfderiv I' 𝓘(ℝ, G) ψ (eM.symm (e p))
        (J (eM.symm (e p)) (mfderiv 𝓘(ℝ, G) I' ψ.symm p w)) =
        mfderiv I' 𝓘(ℝ, G) ψ (ψ.symm p) (J (ψ.symm p) (mfderiv 𝓘(ℝ, G) I' ψ.symm p w)) :=
      congrArg (fun y ↦ mfderiv I' 𝓘(ℝ, G) ψ y (J y (mfderiv 𝓘(ℝ, G) I' ψ.symm p w))) heMs_eq
    rw [hstep, ← J.toContMDiff_chartPushforward ⊤ ψ.toOpenPartialHomeomorph,
      ContMDiffAlmostComplexStructure.chartPushforward_apply,
      SmoothAlmostComplexStructure.toContMDiff_apply]
    rfl
  have hAt : ContDiffAt ℝ ∞ (J.chartPushforward ψ.toOpenPartialHomeomorph) p₀ :=
    (hpb.contDiffAt (e.open_source.mem_nhds hp₀_e)).congr_of_eventuallyEq
      (eventually_of_mem (e.open_source.mem_nhds hp₀_e) heq)
  exact hAt.contDiffWithinAt

/-- At every target point of a smooth partial diffeomorphism, `J.chartPushforward ψ` squares to
`-1`. -/
theorem chartPushforward_apply_apply (J : SmoothAlmostComplexStructure I' M)
    (ψ : PartialDiffeomorph I' 𝓘(ℝ, G) M G ∞) {p : G} (hp : p ∈ ψ.target) (w : G) :
    J.chartPushforward ψ.toOpenPartialHomeomorph p
      (J.chartPushforward ψ.toOpenPartialHomeomorph p w) = -w := by
  have hψ : MDifferentiableAt I' 𝓘(ℝ, G) ψ (ψ.symm p) :=
    (ψ.contMDiffOn_toFun.contMDiffAt
      (ψ.open_source.mem_nhds (ψ.map_target hp))).mdifferentiableAt (by simp)
  have hψs : MDifferentiableAt 𝓘(ℝ, G) I' ψ.symm p :=
    (ψ.contMDiffOn_invFun.contMDiffAt (ψ.open_target.mem_nhds hp)).mdifferentiableAt (by simp)
  rw [← J.toContMDiff_chartPushforward ⊤ ψ.toOpenPartialHomeomorph]
  exact (J.toContMDiff ⊤).chartPushforward_apply_chartPushforward_apply
    ψ.toOpenPartialHomeomorph hp hψ hψs w

end ChartPushforward

/-! ### Finite Darboux atlas on a closed symplectic manifold -/

section Atlas

variable {E' H' M : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]

/-- A finite `L²`-Euclidean Darboux atlas on `(M, σ, J)` carrying uniform taming, operator-norm,
and Euclidean mean-value constants across all charts. -/
structure DarbouxAtlas (σ : SmoothTwoForm I' M) (J : SmoothAlmostComplexStructure I' M) where
  /-- Number of charts in the atlas. -/
  N : ℕ
  hN : 0 < N
  /-- Half the real dimension of `M`. -/
  n : ℕ
  /-- Smooth Darboux charts into `SymplSpace n`. -/
  ψ : Fin N → PartialDiffeomorph I' 𝓘(ℝ, SymplSpace n) M (SymplSpace n) ∞
  /-- Inner covering radii of the Darboux charts. -/
  r : Fin N → ℝ
  hr : ∀ i, 0 < r i
  hclosed : ∀ i, closedBall (0 : SymplSpace n) (4 * r i) ⊆ (ψ i).target
  hcov : ∀ x : M, ∃ i, x ∈ (ψ i).source ∧ ‖ψ i x‖ < r i
  hpull : ∀ i, ∀ x ∈ (ψ i).source, ∀ v w : TangentSpace I' x,
    σ.eval₂ x v w = stdSympL2 n (mvfderiv I' (ψ i) x v) (mvfderiv I' (ψ i) x w)
  /-- Uniform lower taming constant on all chart balls `closedBall 0 (3 * r i)`. -/
  cTame : ℝ
  hc_tame : 0 < cTame
  /-- Uniform operator-norm upper bound on chart pushforwards of `J`. -/
  boundJ : ℝ
  hM_J : 1 ≤ boundJ
  /-- Uniform Euclidean mean-value energy threshold across all charts. -/
  deltaEuc : ℝ
  hδ_euc : 0 < deltaEuc
  htame_chart : ∀ i, ∀ p ∈ closedBall (0 : SymplSpace n) (3 * r i), ∀ v : SymplSpace n,
    cTame * ‖v‖ ^ 2 ≤ stdSympL2 n v (J.chartPushforward (ψ i).toOpenPartialHomeomorph p v)
  hnorm_J : ∀ i, ∀ p ∈ closedBall (0 : SymplSpace n) (3 * r i),
    ‖J.chartPushforward (ψ i).toOpenPartialHomeomorph p‖ ≤ boundJ
  hmean_euc : ∀ i, ∀ ⦃u : ℂ → SymplSpace n⦄ ⦃z₀ : ℂ⦄ ⦃ρ : ℝ⦄, 0 ≤ ρ →
    ContDiffOn ℝ 3 u (ball z₀ ρ) →
    ContinuousOn (fun y ↦ fderiv ℝ u y 1) (closedBall z₀ ρ) →
    (∀ y ∈ ball z₀ ρ, fderiv ℝ u y I =
      J.chartPushforward (ψ i).toOpenPartialHomeomorph (u y) (fderiv ℝ u y 1)) →
    (∀ y ∈ ball z₀ ρ, u y ∈ closedBall (0 : SymplSpace n) (3 * r i)) →
    ∫ y in ball z₀ ρ, ‖fderiv ℝ u y 1‖ ^ 2 < deltaEuc →
    Real.pi * ρ ^ 2 * ‖fderiv ℝ u z₀ 1‖ ^ 2 ≤ 8 * ∫ y in ball z₀ ρ, ‖fderiv ℝ u y 1‖ ^ 2

/-- The smallest chart radius in a `DarbouxAtlas`. -/
def DarbouxAtlas.rMin {σ : SmoothTwoForm I' M} {J : SmoothAlmostComplexStructure I' M}
    (A : DarbouxAtlas σ J) : ℝ :=
  (Finset.univ.image A.r).min'
    ((Finset.univ_nonempty_iff.mpr ⟨⟨0, A.hN⟩⟩).image A.r)

/-- The minimum chart radius of a `DarbouxAtlas` is strictly positive. -/
theorem DarbouxAtlas.rMin_pos {σ : SmoothTwoForm I' M} {J : SmoothAlmostComplexStructure I' M}
    (A : DarbouxAtlas σ J) : 0 < A.rMin := by
  unfold DarbouxAtlas.rMin
  rw [Finset.lt_min'_iff]
  rintro y hy
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
  exact A.hr i

/-- Every chart radius in a `DarbouxAtlas` is at least `A.rMin`. -/
theorem DarbouxAtlas.rMin_le {σ : SmoothTwoForm I' M} {J : SmoothAlmostComplexStructure I' M}
    (A : DarbouxAtlas σ J) (i : Fin A.N) : A.rMin ≤ A.r i :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem A.r (Finset.mem_univ i))

/-- Construct a `SymplSpace n`-valued Darboux chart around `x₀` when `finrank ℝ E' = 2 * n`. -/
private theorem exists_symplL2_darbouxChart
    [FiniteDimensional ℝ E'] [BoundarylessManifold I' M]
    {σ : SmoothTwoForm I' M} (hσ : σ.IsSymplectic) {n : ℕ}
    (hn : Module.finrank ℝ E' = 2 * n) (x₀ : M) :
    ∃ ψ : PartialDiffeomorph I' 𝓘(ℝ, SymplSpace n) M (SymplSpace n) ∞,
      x₀ ∈ ψ.source ∧ ψ x₀ = 0 ∧
      ∀ x ∈ ψ.source, ∀ v w : TangentSpace I' x,
        σ.eval₂ x v w = stdSympL2 n (mvfderiv I' ψ x v) (mvfderiv I' ψ x w) := by
  obtain ⟨chart, hx₀, h0, hpull⟩ := hσ.exists_standardDarbouxChart_of_finrank_eq hn x₀
  let L := (toProdL2 n).symm
  let ψ := chart.trans L.toDiffeomorph.toPartialDiffeomorph
  have hsrc : ψ.source = chart.source := by simp [ψ]
  have hcoe (y : M) : ψ y = L (chart y) := by simp [ψ]
  have hderiv (x : M) (hx : x ∈ ψ.source) :
      mvfderiv I' ψ x = L.toContinuousLinearMap.comp (mvfderiv I' chart x) := by
    have hx' : x ∈ chart.source := hsrc ▸ hx
    have hmd : MDifferentiableAt I'
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) chart x :=
      (chart.contMDiffOn_toFun.contMDiffAt (chart.open_source.mem_nhds hx')).mdifferentiableAt
        (by simp)
    ext v
    have heq : ⇑ψ = ⇑L ∘ ⇑chart := funext hcoe
    rw [heq]
    exact L.toContinuousLinearMap.mvfderiv_comp_apply hmd v
  refine ⟨ψ, hsrc.symm ▸ hx₀, by rw [hcoe, h0, map_zero], fun x hx v w ↦ ?_⟩
  rw [hderiv x hx, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ← ContinuousLinearEquiv.coe_toLinearEquiv,
    (isSymplectomorphism_toProdL2_symm n).apply, hpull x (hsrc ▸ hx) v w]

/-- On any compact subset `K` of a Darboux chart target, the pushed-forward almost complex
structure has a uniform positive taming constant for `stdSympL2 n`. -/
theorem exists_pos_taming_chartPushforward_on_compact [BoundarylessManifold I' M]
    {σ : SmoothTwoForm I' M} {J : SmoothAlmostComplexStructure I' M} (htame : σ.Tames J)
    {n : ℕ} (ψ : PartialDiffeomorph I' 𝓘(ℝ, SymplSpace n) M (SymplSpace n) ∞)
    (hpull : ∀ x ∈ ψ.source, ∀ v w : TangentSpace I' x,
      σ.eval₂ x v w = stdSympL2 n (mvfderiv I' ψ x v) (mvfderiv I' ψ x w))
    {K : Set (SymplSpace n)} (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    (hK_sub : K ⊆ ψ.target) :
    ∃ c > 0, ∀ p ∈ K, ∀ v : SymplSpace n,
      c * ‖v‖ ^ 2 ≤ stdSympL2 n v (J.chartPushforward ψ.toOpenPartialHomeomorph p v) := by
  let Ji := J.chartPushforward ψ.toOpenPartialHomeomorph
  have hJi_cont : ContinuousOn Ji ψ.target := (contDiffOn_chartPushforward J ψ).continuousOn
  by_cases hnt : Nontrivial (SymplSpace n)
  · have hS_ne : (sphere (0 : SymplSpace n) 1).Nonempty := by
      obtain ⟨v, hv⟩ := exists_ne (0 : SymplSpace n)
      exact ⟨‖v‖⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
    let P := K ×ˢ sphere (0 : SymplSpace n) 1
    have hP_comp : IsCompact P := hK_comp.prod (isCompact_sphere _ _)
    have hP_ne : P.Nonempty := ⟨⟨hK_ne.some, hS_ne.some⟩, hK_ne.some_mem, hS_ne.some_mem⟩
    let f : SymplSpace n × SymplSpace n → ℝ := fun pv ↦ stdSympL2 n pv.2 (Ji pv.1 pv.2)
    have hf_cont : ContinuousOn f P := by
      have h1 : ContinuousOn (fun pv : SymplSpace n × SymplSpace n ↦ Ji pv.1 pv.2) P :=
        (hJi_cont.comp continuousOn_fst
          (fun (pv : SymplSpace n × SymplSpace n) (hpv : pv ∈ P) ↦ hK_sub hpv.1)).clm_apply
          continuousOn_snd
      have hbil : Continuous (fun pq : SymplSpace n × SymplSpace n ↦ stdSympL2 n pq.1 pq.2) :=
        (stdSympL2 n).toBilinForm.toContinuousBilinearMap.isBoundedBilinearMap.continuous
      exact hbil.comp_continuousOn (continuousOn_snd.prodMk h1)
    obtain ⟨pv₀, hpv₀, hmin⟩ := hP_comp.exists_isMinOn hP_ne hf_cont
    have hpos : 0 < f pv₀ := by
      have hp_t : pv₀.1 ∈ ψ.target := hK_sub hpv₀.1
      have hq_s : ψ.symm pv₀.1 ∈ ψ.source := ψ.map_target hp_t
      let w : TangentSpace I' (ψ.symm pv₀.1) :=
        mfderiv 𝓘(ℝ, SymplSpace n) I' ψ.symm pv₀.1 pv₀.2
      have hw_mv : mvfderiv I' ψ (ψ.symm pv₀.1) w = pv₀.2 :=
        ψ.mfderiv_apply_mfderiv_symm_apply (by simp) hp_t pv₀.2
      have hw_ne : w ≠ 0 := by
        intro hw0
        have hv0 : pv₀.2 = 0 := by rw [← hw_mv, hw0, map_zero]
        have h1 : ‖pv₀.2‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hpv₀.2
        simp [hv0] at h1
      have hJw_mv : mvfderiv I' ψ (ψ.symm pv₀.1) (J (ψ.symm pv₀.1) w) = Ji pv₀.1 pv₀.2 := by
        dsimp only [Ji, w]
        rw [← J.toContMDiff_chartPushforward ⊤ ψ.toOpenPartialHomeomorph,
          ContMDiffAlmostComplexStructure.chartPushforward_apply,
          SmoothAlmostComplexStructure.toContMDiff_apply]
        rfl
      have hpull_eq := hpull (ψ.symm pv₀.1) hq_s w (J (ψ.symm pv₀.1) w)
      rw [hw_mv, hJw_mv] at hpull_eq
      rw [show f pv₀ = σ.eval₂ (ψ.symm pv₀.1) w (J (ψ.symm pv₀.1) w) from hpull_eq.symm]
      exact SmoothTwoForm.tames_iff.mp htame (ψ.symm pv₀.1) w hw_ne
    refine ⟨f pv₀, hpos, fun p hp v ↦ ?_⟩
    by_cases hv : v = 0
    · subst hv; simp
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : SymplSpace n := ‖v‖⁻¹ • v
      have hu : u ∈ sphere (0 : SymplSpace n) 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hvn.ne']
      have hle : f pv₀ ≤ f (p, u) := hmin ⟨hp, hu⟩
      have hscale : stdSympL2 n v (Ji p v) = ‖v‖ ^ 2 * f (p, u) := by
        have hv_eq : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hvn.ne']
        conv_lhs => rw [hv_eq]
        simp only [f, map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring
      rw [hscale]
      nlinarith [sq_nonneg ‖v‖]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨1, one_pos, fun _ _ v ↦ ?_⟩
    have hv0 : v = 0 := Subsingleton.elim v 0
    subst hv0; simp

/-- Every compact boundaryless nonempty symplectic manifold with a tamed smooth almost complex
structure admits a finite `DarbouxAtlas`. -/
theorem exists_darbouxAtlas [FiniteDimensional ℝ E'] [BoundarylessManifold I' M]
    [CompactSpace M] [Nonempty M]
    (σ : SmoothTwoForm I' M) (hσ : σ.IsSymplectic)
    (J : SmoothAlmostComplexStructure I' M) (htame : σ.Tames J) :
    Nonempty (DarbouxAtlas σ J) := by
  classical
  let x_base : M := Classical.arbitrary M
  obtain ⟨n, ch0, hx0, -, -⟩ := hσ.exists_standardDarbouxChart x_base
  have hn : Module.finrank ℝ E' = 2 * n := by
    let e : TangentSpace I' x_base ≃ₗ[ℝ]
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
      { toLinearMap := (mfderiv I'
          𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ch0 x_base).toLinearMap
        invFun := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
          I' ch0.symm (ch0 x_base)
        left_inv := fun v ↦ ch0.mfderiv_symm_apply_mfderiv_apply (by simp) hx0 v
        right_inv := fun w ↦ by
          have h := ch0.mfderiv_apply_mfderiv_symm_apply (by simp) (ch0.map_source hx0) w
          have hleft : ch0.symm (ch0 x_base) = x_base := ch0.left_inv hx0
          rw [hleft] at h
          exact h }
    have hfr := e.finrank_eq
    change Module.finrank ℝ E' =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) at hfr
    rw [hfr, Module.finrank_prod, finrank_euclideanSpace_fin]
    ring
  have hchart_at : ∀ x : M, ∃ (ψ : PartialDiffeomorph I' 𝓘(ℝ, SymplSpace n) M (SymplSpace n) ∞)
      (r : ℝ), 0 < r ∧ x ∈ ψ.source ∧ ψ x = 0 ∧
      closedBall (0 : SymplSpace n) (4 * r) ⊆ ψ.target ∧
      ∀ y ∈ ψ.source, ∀ v w : TangentSpace I' y,
        σ.eval₂ y v w = stdSympL2 n (mvfderiv I' ψ y v) (mvfderiv I' ψ y w) := by
    intro x
    obtain ⟨ψ, hx, h0, hpull⟩ := exists_symplL2_darbouxChart hσ hn x
    have h0t : (0 : SymplSpace n) ∈ ψ.target := h0 ▸ ψ.map_source hx
    obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp ψ.open_target 0 h0t
    refine ⟨ψ, ε / 5, by positivity, hx, h0, ?_, hpull⟩
    exact (closedBall_subset_ball (by linarith)).trans hεsub
  choose ψx rx hrx hxs hx0 hclx hpullx using hchart_at
  let Ux : M → Set M := fun x ↦ (ψx x).source ∩ (ψx x) ⁻¹' ball 0 (rx x)
  have hUx_open (x : M) : IsOpen (Ux x) :=
    (ψx x).toOpenPartialHomeomorph.continuousOn_toFun.isOpen_inter_preimage
      (ψx x).open_source isOpen_ball
  have hUx_mem (x : M) : x ∈ Ux x := ⟨hxs x, by simp [hx0 x, hrx x]⟩
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover Ux hUx_open
    (fun x _ ↦ mem_iUnion.mpr ⟨x, hUx_mem x⟩)
  have ht_ne : t.Nonempty := by
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exfalso
      have h := ht_cov (mem_univ x_base)
      simp at h
    · exact hne
  let N := t.card
  have hN : 0 < N := Finset.card_pos.mpr ht_ne
  let eqv : Fin N ≃ {x // x ∈ t} := (Fintype.equivFinOfCardEq (by simp [N])).symm
  let ψ : Fin N → PartialDiffeomorph I' 𝓘(ℝ, SymplSpace n) M (SymplSpace n) ∞ :=
    fun i ↦ ψx (eqv i).val
  let r : Fin N → ℝ := fun i ↦ rx (eqv i).val
  have hr : ∀ i, 0 < r i := fun i ↦ hrx (eqv i).val
  have hclosed : ∀ i, closedBall (0 : SymplSpace n) (4 * r i) ⊆ (ψ i).target :=
    fun i ↦ hclx (eqv i).val
  have hcov : ∀ x : M, ∃ i, x ∈ (ψ i).source ∧ ‖ψ i x‖ < r i := by
    intro x
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht_cov (mem_univ x))
    refine ⟨eqv.symm ⟨y, hy⟩, ?_⟩
    have heqv : (eqv (eqv.symm ⟨y, hy⟩)).val = y :=
      congrArg Subtype.val (eqv.apply_symm_apply ⟨y, hy⟩)
    simpa [ψ, r, Ux, heqv, mem_ball, dist_zero_right] using hxy
  have hpull : ∀ i, ∀ x ∈ (ψ i).source, ∀ v w : TangentSpace I' x,
      σ.eval₂ x v w = stdSympL2 n (mvfderiv I' (ψ i) x v) (mvfderiv I' (ψ i) x w) :=
    fun i ↦ hpullx (eqv i).val
  have htame_i : ∀ i : Fin N, ∃ c > 0, ∀ p ∈ closedBall (0 : SymplSpace n) (3 * r i),
      ∀ v : SymplSpace n, c * ‖v‖ ^ 2 ≤
        stdSympL2 n v (J.chartPushforward (ψ i).toOpenPartialHomeomorph p v) := fun i ↦
    exists_pos_taming_chartPushforward_on_compact htame (ψ i) (hpull i)
      (isCompact_closedBall 0 (3 * r i))
      ⟨0, mem_closedBall_self (by linarith [hr i])⟩
      ((closedBall_subset_closedBall (by linarith [hr i])).trans (hclosed i))
  choose ci hci_pos hci_tame using htame_i
  let cTame : ℝ := (Finset.univ.image ci).min'
    ((Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩).image ci)
  have hc_tame : 0 < cTame := by
    rw [Finset.lt_min'_iff]
    rintro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    exact hci_pos i
  have hnorm_i : ∀ i : Fin N, ∃ M : ℝ, ∀ p ∈ closedBall (0 : SymplSpace n) (3 * r i),
      ‖J.chartPushforward (ψ i).toOpenPartialHomeomorph p‖ ≤ M := by
    intro i
    have hKsub : closedBall (0 : SymplSpace n) (3 * r i) ⊆ (ψ i).target :=
      (closedBall_subset_closedBall (by linarith [hr i])).trans (hclosed i)
    exact (isCompact_closedBall (0 : SymplSpace n) (3 * r i)).exists_bound_of_continuousOn
      ((contDiffOn_chartPushforward J (ψ i)).continuousOn.mono hKsub)
  choose Mi hMi using hnorm_i
  let boundJ : ℝ := max 1 ((Finset.univ.image Mi).max'
    ((Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩).image Mi))
  have hM_J : 1 ≤ boundJ := le_max_left _ _
  have hmean_i : ∀ i : Fin N, ∃ δ > 0, ∀ ⦃u : ℂ → SymplSpace n⦄ ⦃z₀ : ℂ⦄ ⦃ρ : ℝ⦄, 0 ≤ ρ →
      ContDiffOn ℝ 3 u (ball z₀ ρ) →
      ContinuousOn (fun y ↦ fderiv ℝ u y 1) (closedBall z₀ ρ) →
      (∀ y ∈ ball z₀ ρ, fderiv ℝ u y I =
        J.chartPushforward (ψ i).toOpenPartialHomeomorph (u y) (fderiv ℝ u y 1)) →
      (∀ y ∈ ball z₀ ρ, u y ∈ closedBall (0 : SymplSpace n) (3 * r i)) →
      ∫ y in ball z₀ ρ, ‖fderiv ℝ u y 1‖ ^ 2 < δ →
      Real.pi * ρ ^ 2 * ‖fderiv ℝ u z₀ 1‖ ^ 2 ≤ 8 * ∫ y in ball z₀ ρ, ‖fderiv ℝ u y 1‖ ^ 2 := by
    intro i
    have hKsub : closedBall (0 : SymplSpace n) (3 * r i) ⊆ (ψ i).target :=
      (closedBall_subset_closedBall (by linarith [hr i])).trans (hclosed i)
    exact exists_pos_forall_pi_mul_sq_mul_norm_fderiv_one_sq_le_eight_mul_setIntegral_ball
      (ψ i).open_target ((contDiffOn_chartPushforward J (ψ i)).of_le (by simp))
      (isCompact_closedBall 0 (3 * r i)) hKsub
      (fun p hp v ↦ chartPushforward_apply_apply J (ψ i) (hKsub hp) v)
  choose δi hδi_pos hδi_mean using hmean_i
  let deltaEuc : ℝ := (Finset.univ.image δi).min'
    ((Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩).image δi)
  have hδ_euc : 0 < deltaEuc := by
    rw [Finset.lt_min'_iff]
    rintro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    exact hδi_pos i
  refine ⟨⟨N, hN, n, ψ, r, hr, hclosed, hcov, hpull, cTame, hc_tame, boundJ, hM_J, deltaEuc, hδ_euc,
    ?_, ?_, ?_⟩⟩
  · intro i p hp v
    have hle : cTame ≤ ci i := Finset.min'_le _ _ (Finset.mem_image_of_mem ci (Finset.mem_univ i))
    exact (mul_le_mul_of_nonneg_right hle (sq_nonneg ‖v‖)).trans (hci_tame i p hp v)
  · intro i p hp
    have hle : Mi i ≤ boundJ :=
      (Finset.le_max' _ _ (Finset.mem_image_of_mem Mi (Finset.mem_univ i))).trans (le_max_right _ _)
    exact (hMi i p hp).trans hle
  · intro i u z₀ ρ hρ hu hu' hCR huK hE
    have hle : deltaEuc ≤ δi i :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem δi (Finset.mem_univ i))
    exact hδi_mean i hρ hu hu' hCR huK (hE.trans_le hle)

/-! ### Chart comparability of `complexAreaDensity` -/

section Comparability

variable {σ : SmoothTwoForm I' M} {J : SmoothAlmostComplexStructure I' M}
  (A : DarbouxAtlas σ J)

/-- In a chart `A.ψ i`, a `J`-holomorphic map `u` solves the pushed-forward Cauchy–Riemann
equation `∂_t (ψ_i ∘ u) = (ψ_i)_* J (∂_s (ψ_i ∘ u))`. -/
theorem DarbouxAtlas.fderiv_comp_I_eq (i : Fin A.N) {u : ℂ → M} {z : ℂ}
    (hu : IsPseudoholomorphicAt complexAlmostComplexStructure J u z)
    (hz : u z ∈ (A.ψ i).source) :
    fderiv ℝ (A.ψ i ∘ u) z I =
      J.chartPushforward (A.ψ i).toOpenPartialHomeomorph (A.ψ i (u z))
        (fderiv ℝ (A.ψ i ∘ u) z 1) := by
  have hψd : MDifferentiableAt I' 𝓘(ℝ, SymplSpace A.n) (A.ψ i) (u z) :=
    ((A.ψ i).contMDiffOn_toFun.contMDiffAt
      ((A.ψ i).open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  have hψsd : MDifferentiableAt 𝓘(ℝ, SymplSpace A.n) I' (A.ψ i).symm (A.ψ i (u z)) :=
    ((A.ψ i).contMDiffOn_invFun.contMDiffAt
      ((A.ψ i).open_target.mem_nhds ((A.ψ i).map_source hz))).mdifferentiableAt (by simp)
  have hfd (v : ℂ) : fderiv ℝ (A.ψ i ∘ u) z v =
      mfderiv I' 𝓘(ℝ, SymplSpace A.n) (A.ψ i) (u z)
        (mfderiv 𝓘(ℝ, ℂ) I' u z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) := by
    have h1 := mfderiv_comp z hψd hu.mdifferentiableAt
    have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, SymplSpace A.n) (A.ψ i ∘ u) z = fderiv ℝ (A.ψ i ∘ u) z :=
      mfderiv_eq_fderiv
    rw [← h2, h1]; rfl
  have hcomm := hu.mfderiv_apply_commute ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (1 : ℂ))
  have hJ1 : complexAlmostComplexStructure z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (1 : ℂ)) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm I := by
    change complexAlmostComplexStructure z (1 : ℂ) = I
    rw [complexAlmostComplexStructure_apply, mul_one]
  rw [hJ1] at hcomm
  rw [hfd I, hcomm, hfd 1]
  have hinter := (J.toContMDiff ⊤).mfderiv_comp_toEndomorphism (A.ψ i).toOpenPartialHomeomorph
    hz hψd hψsd
  rw [SmoothAlmostComplexStructure.toContMDiff_chartPushforward] at hinter
  have h1 : mfderiv I' 𝓘(ℝ, SymplSpace A.n) (A.ψ i) (u z)
      ((J.toContMDiff ⊤).toEndomorphism (u z)
        (mfderiv 𝓘(ℝ, ℂ) I' u z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (1 : ℂ)))) =
      J.chartPushforward (A.ψ i).toOpenPartialHomeomorph (A.ψ i (u z))
        (mfderiv I' 𝓘(ℝ, SymplSpace A.n) (A.ψ i) (u z)
          (mfderiv 𝓘(ℝ, ℂ) I' u z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (1 : ℂ)))) :=
    DFunLike.congr_fun hinter _
  simp only [SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply] at h1
  exact h1

/-- Inside `A.ψ i`, `complexAreaDensity σ u z` equals `stdSympL2 A.n (∂_s g) (∂_t g)`. -/
theorem DarbouxAtlas.complexAreaDensity_eq_stdSympL2 (i : Fin A.N) {u : ℂ → M} {z : ℂ}
    (hu : MDifferentiableAt 𝓘(ℝ, ℂ) I' u z) (hz : u z ∈ (A.ψ i).source) :
    complexAreaDensity σ u z =
      stdSympL2 A.n (fderiv ℝ (A.ψ i ∘ u) z 1) (fderiv ℝ (A.ψ i ∘ u) z I) :=
  complexAreaDensity_eq_symplecticForm_fderiv (σ := σ) (ω₀ := stdSympL2 A.n) (ψ := A.ψ i)
    (A.hpull i) hz hu

/-- Lower comparability `cTame * ‖∂_s(ψ_i ∘ u)‖² ≤ complexAreaDensity σ u` inside `3 r_i`. -/
theorem DarbouxAtlas.c_tame_mul_sq_le_complexAreaDensity (i : Fin A.N) {u : ℂ → M} {z : ℂ}
    (hu : IsPseudoholomorphicAt complexAlmostComplexStructure J u z)
    (hz : u z ∈ (A.ψ i).source)
    (hball : A.ψ i (u z) ∈ closedBall (0 : SymplSpace A.n) (3 * A.r i)) :
    A.cTame * ‖fderiv ℝ (A.ψ i ∘ u) z 1‖ ^ 2 ≤ complexAreaDensity σ u z := by
  rw [A.complexAreaDensity_eq_stdSympL2 i hu.mdifferentiableAt hz, A.fderiv_comp_I_eq i hu hz]
  exact A.htame_chart i (A.ψ i (u z)) hball _

/-- Upper comparability `complexAreaDensity σ u ≤ boundJ * ‖∂_s(ψ_i ∘ u)‖²` inside `3 r_i`. -/
theorem DarbouxAtlas.complexAreaDensity_le_M_J_mul_sq (i : Fin A.N) {u : ℂ → M} {z : ℂ}
    (hu : IsPseudoholomorphicAt complexAlmostComplexStructure J u z)
    (hz : u z ∈ (A.ψ i).source)
    (hball : A.ψ i (u z) ∈ closedBall (0 : SymplSpace A.n) (3 * A.r i)) :
    complexAreaDensity σ u z ≤ A.boundJ * ‖fderiv ℝ (A.ψ i ∘ u) z 1‖ ^ 2 := by
  rw [A.complexAreaDensity_eq_stdSympL2 i hu.mdifferentiableAt hz, A.fderiv_comp_I_eq i hu hz]
  let Ji := J.chartPushforward (A.ψ i).toOpenPartialHomeomorph
  have h1 := (le_abs_self _).trans (stdSympL2_abs_le A.n (fderiv ℝ (A.ψ i ∘ u) z 1)
    (Ji (A.ψ i (u z)) (fderiv ℝ (A.ψ i ∘ u) z 1)))
  have h2 : ‖Ji (A.ψ i (u z)) (fderiv ℝ (A.ψ i ∘ u) z 1)‖ ≤
      A.boundJ * ‖fderiv ℝ (A.ψ i ∘ u) z 1‖ :=
    ((Ji (A.ψ i (u z))).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (A.hnorm_J i _ hball) (norm_nonneg _))
  calc stdSympL2 A.n (fderiv ℝ (A.ψ i ∘ u) z 1) (Ji (A.ψ i (u z)) (fderiv ℝ (A.ψ i ∘ u) z 1))
      ≤ ‖fderiv ℝ (A.ψ i ∘ u) z 1‖ * ‖Ji (A.ψ i (u z)) (fderiv ℝ (A.ψ i ∘ u) z 1)‖ := h1
    _ ≤ ‖fderiv ℝ (A.ψ i ∘ u) z 1‖ * (A.boundJ * ‖fderiv ℝ (A.ψ i ∘ u) z 1‖) := by gcongr
    _ = A.boundJ * ‖fderiv ℝ (A.ψ i ∘ u) z 1‖ ^ 2 := by ring

/-- Full derivative operator norm bound in terms of `complexAreaDensity σ u`. -/
theorem DarbouxAtlas.norm_fderiv_comp_le_sqrt (i : Fin A.N) {u : ℂ → M} {z : ℂ}
    (hu : IsPseudoholomorphicAt complexAlmostComplexStructure J u z)
    (hz : u z ∈ (A.ψ i).source)
    (hball : A.ψ i (u z) ∈ closedBall (0 : SymplSpace A.n) (3 * A.r i)) :
    ‖fderiv ℝ (A.ψ i ∘ u) z‖ ≤
      (1 + A.boundJ) * √(complexAreaDensity σ u z / A.cTame) := by
  have h1 : ‖fderiv ℝ (A.ψ i ∘ u) z‖ ≤ (1 + A.boundJ) * ‖fderiv ℝ (A.ψ i ∘ u) z 1‖ :=
    (fderiv ℝ (A.ψ i ∘ u) z).norm_le_of_apply_I_eq (A.fderiv_comp_I_eq i hu hz)
      (A.hnorm_J i _ hball) le_rfl
  have h2 : ‖fderiv ℝ (A.ψ i ∘ u) z 1‖ ^ 2 ≤ complexAreaDensity σ u z / A.cTame := by
    rw [le_div_iff₀ A.hc_tame, mul_comm]
    exact A.c_tame_mul_sq_le_complexAreaDensity i hu hz hball
  have h3 : ‖fderiv ℝ (A.ψ i ∘ u) z 1‖ ≤ √(complexAreaDensity σ u z / A.cTame) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt h2
  have hM0 : 0 ≤ 1 + A.boundJ := by linarith [A.hM_J]
  exact h1.trans (mul_le_mul_of_nonneg_left h3 hM0)

end Comparability

end Atlas

/-! ### Conformal affine scaling of `complexAreaDensity` -/

section AffineScaling

variable {E' H' M : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]

/-- Precomposing with `w ↦ z₀ + λ • w` (`λ : ℝ`) preserves `IsPseudoholomorphicAt`. -/
theorem isPseudoholomorphicAt_comp_affine {J : SmoothAlmostComplexStructure I' M}
    {u : ℂ → M} {z₀ w : ℂ} {lam : ℝ}
    (hu : IsPseudoholomorphicAt complexAlmostComplexStructure J u (z₀ + lam • w)) :
    IsPseudoholomorphicAt complexAlmostComplexStructure J (fun y ↦ u (z₀ + lam • y)) w := by
  let g : ℂ → ℂ := fun y ↦ z₀ + lam • y
  have hg_hd : HasFDerivAt g (lam • ContinuousLinearMap.id ℝ ℂ) w := by
    have h := ((hasFDerivAt_id (𝕜 := ℝ) w).const_smul lam).const_add z₀
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hg_hol : IsPseudoholomorphicAt complexAlmostComplexStructure complexAlmostComplexStructure
      g w := by
    refine isPseudoholomorphicAt_of_hasMFDerivAt hg_hd.hasMFDerivAt fun v ↦ ?_
    let vc : ℂ := v
    change lam • complexAlmostComplexStructure w vc =
      complexAlmostComplexStructure (g w) (lam • vc)
    rw [complexAlmostComplexStructure_apply, complexAlmostComplexStructure_apply]
    have h1 : (lam • (I * vc) : ℂ) = I * (lam • vc) := by
      rw [Complex.real_smul, Complex.real_smul]
      ring
    exact h1
  exact hu.comp (u := g) hg_hol

/-- Under conformal affine rescaling `w ↦ z₀ + λ • w`, `complexAreaDensity` scales by `λ²`. -/
theorem complexAreaDensity_comp_affine (σ : SmoothTwoForm I' M)
    {u : ℂ → M} {z₀ w : ℂ} {lam : ℝ}
    (hu : MDifferentiableAt 𝓘(ℝ, ℂ) I' u (z₀ + lam • w)) :
    complexAreaDensity σ (fun y ↦ u (z₀ + lam • y)) w =
      lam ^ 2 * complexAreaDensity σ u (z₀ + lam • w) := by
  let g : ℂ → ℂ := fun y ↦ z₀ + lam • y
  have hg_hd : HasFDerivAt g (lam • ContinuousLinearMap.id ℝ ℂ) w := by
    have h := ((hasFDerivAt_id (𝕜 := ℝ) w).const_smul lam).const_add z₀
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hcomp := mfderiv_comp w hu hg_hd.differentiableAt.mdifferentiableAt
  have happ (v : ℂ) : mfderiv 𝓘(ℝ, ℂ) I' (u ∘ g) w v =
      lam • mfderiv 𝓘(ℝ, ℂ) I' u (g w) v := by
    have h1 := DFunLike.congr_fun hcomp
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v)
    have hg_v : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g w
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v) =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g w)).symm (lam • v) := by
      rw [mfderiv_eq_fderiv, hg_hd.fderiv]
      change lam • v = lam • v
      rfl
    rw [ContinuousLinearMap.comp_apply, hg_v] at h1
    change mfderiv 𝓘(ℝ, ℂ) I' (u ∘ g) w ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v) =
      lam • mfderiv 𝓘(ℝ, ℂ) I' u (g w) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (g w)).symm v)
    rw [h1]
    exact map_smul (mfderiv 𝓘(ℝ, ℂ) I' u (g w)) lam
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (g w)).symm v)
  change complexAreaDensity σ (u ∘ g) w = lam ^ 2 * complexAreaDensity σ u (g w)
  rw [complexAreaDensity_def, complexAreaDensity_def, happ 1, happ I,
    SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply]
  have hvec :
      ![lam • mfderiv 𝓘(ℝ, ℂ) I' u (g w) (1 : ℂ), lam • mfderiv 𝓘(ℝ, ℂ) I' u (g w) I] =
        fun i : Fin 2 ↦
          lam • (![mfderiv 𝓘(ℝ, ℂ) I' u (g w) (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I' u (g w) I] i) := by
    ext i
    fin_cases i <;> rfl
  change σ.val (u (g w))
      ![lam • mfderiv 𝓘(ℝ, ℂ) I' u (g w) (1 : ℂ), lam • mfderiv 𝓘(ℝ, ℂ) I' u (g w) I] =
    lam ^ 2 * σ.val (u (g w))
      ![mfderiv 𝓘(ℝ, ℂ) I' u (g w) (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I' u (g w) I]
  rw [hvec, ContinuousAlternatingMap.map_smul_univ]
  simp [sq]

/-- Set-integral change of variables under `w ↦ z₀ + λ • w` for `λ > 0`. -/
theorem setIntegral_sq_mul_comp_affine {f : ℂ → ℝ} {s : Set ℂ} (hs : MeasurableSet s)
    (z₀ : ℂ) {lam : ℝ} (hlam : 0 < lam) :
    ∫ w in s, lam ^ 2 * f (z₀ + lam • w) =
      ∫ z in (fun w ↦ z₀ + lam • w) '' s, f z := by
  let g : ℂ → ℂ := fun w ↦ z₀ + lam • w
  have hg_inj : Function.Injective g := fun a b hab ↦
    smul_right_injective ℂ hlam.ne' (add_left_cancel hab)
  have hgs : MeasurableSet (g '' s) := by
    have hsm : MeasurableSet ((fun w : ℂ ↦ lam • w) '' s) :=
      (Homeomorph.smul (isUnit_iff_ne_zero.mpr hlam.ne').unit)
        |>.toMeasurableEquiv.measurableSet_image.mpr hs
    have himg : g '' s = (fun w : ℂ ↦ z₀ + w) '' ((fun w : ℂ ↦ lam • w) '' s) := by
      ext y; simp only [g, Set.mem_image, exists_exists_and_eq_and]
    rw [himg]
    exact (Homeomorph.addLeft z₀).toMeasurableEquiv.measurableSet_image.mpr hsm
  rw [← integral_indicator hs, ← integral_indicator hgs]
  have hind : (fun w ↦ s.indicator (fun y ↦ lam ^ 2 * f (z₀ + lam • y)) w) =
      fun w ↦ lam ^ 2 * ((g '' s).indicator f (z₀ + lam • w)) := by
    funext w
    by_cases hw : w ∈ s
    · simp only [indicator_of_mem hw]
      have hgw : z₀ + lam • w ∈ g '' s := mem_image_of_mem g hw
      rw [indicator_of_mem hgw]
    · have hgw : z₀ + lam • w ∉ g '' s := fun ⟨y, hy, hyeq⟩ ↦ hw (hg_inj hyeq ▸ hy)
      simp only [indicator_of_notMem hw, indicator_of_notMem hgw, mul_zero]
  rw [hind, integral_const_mul]
  have hsmul := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure ℂ))
    (fun y ↦ (g '' s).indicator f (z₀ + y)) lam (hR := hlam.le)
  rw [Complex.finrank_real_complex, smul_eq_mul, integral_add_left_eq_self] at hsmul
  rw [hsmul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hlam.ne'), one_mul]

/-- The image of `ball 0 R` under `w ↦ z₀ + λ • w` (`λ > 0`) is `ball z₀ (λ * R)`. -/
theorem image_affine_ball (z₀ : ℂ) {lam R : ℝ} (hlam : 0 < lam) :
    (fun w : ℂ ↦ z₀ + lam • w) '' ball (0 : ℂ) R = ball z₀ (lam * R) := by
  ext z
  simp only [mem_image, mem_ball, dist_eq_norm, sub_zero]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hlam.le]
    exact mul_lt_mul_of_pos_left hw hlam
  · intro hz
    refine ⟨lam⁻¹ • (z - z₀), ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le), inv_mul_lt_iff₀ hlam]
      exact hz
    · rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul, add_sub_cancel]

/-- Ball-integral conformal invariance of `complexAreaDensity` under `w ↦ z₀ + λ • w`. -/
theorem setIntegral_ball_complexAreaDensity_comp_affine (σ : SmoothTwoForm I' M)
    {u : ℂ → M} {z₀ : ℂ} {lam R : ℝ} (hlam : 0 < lam)
    (hu : ∀ z ∈ ball z₀ (lam * R), MDifferentiableAt 𝓘(ℝ, ℂ) I' u z) :
    ∫ w in ball (0 : ℂ) R, complexAreaDensity σ (fun y ↦ u (z₀ + lam • y)) w =
      ∫ z in ball z₀ (lam * R), complexAreaDensity σ u z := by
  have hcongr : EqOn (complexAreaDensity σ (fun y ↦ u (z₀ + lam • y)))
      (fun w ↦ lam ^ 2 * complexAreaDensity σ u (z₀ + lam • w)) (ball (0 : ℂ) R) := by
    intro w hw
    have hmem : z₀ + lam • w ∈ ball z₀ (lam * R) := by
      rw [← image_affine_ball z₀ hlam]
      exact mem_image_of_mem _ hw
    exact complexAreaDensity_comp_affine σ (hu _ hmem)
  rw [setIntegral_congr_fun measurableSet_ball hcongr,
    setIntegral_sq_mul_comp_affine measurableSet_ball z₀ hlam, image_affine_ball z₀ hlam]

end AffineScaling

/-! ### Radial and circular chart capture -/

section Capture

variable {E' H' M : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  {σ : SmoothTwoForm I' M} {J : SmoothAlmostComplexStructure I' M}

/-- **1D path chart-capture lemma.** If a smooth `J`-holomorphic curve `u` on an open set `Ω ⊆ ℂ`
along a `C¹` curve `γ : ℝ → ℂ` on `[0, T]` starts at `u (γ 0) ∈ (A.ψ i).source` with
`‖A.ψ i (u (γ 0))‖ < R₀`, and satisfies
`‖deriv γ t‖ * (1 + A.boundJ) * √(complexAreaDensity σ u (γ t) / A.cTame) ≤ L`
with `R₀ + L * T < R₁ ≤ 3 * A.r i`, then `u (γ t) ∈ (A.ψ i).source` and
`‖A.ψ i (u (γ t)) - A.ψ i (u (γ 0))‖ ≤ L * t` for all `t ∈ [0, T]`. -/
theorem DarbouxAtlas.path_chart_capture (A : DarbouxAtlas σ J) (i : Fin A.N)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → M}
    (hu_sm : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ u Ω)
    (hu_hol : ∀ z ∈ Ω, IsPseudoholomorphicAt complexAlmostComplexStructure J u z)
    {γ : ℝ → ℂ} {T R₀ R₁ L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hR₁ : R₁ ≤ 3 * A.r i) (hRlt : R₀ + L * T < R₁)
    (hγ_c1 : ∀ t ∈ Icc (0 : ℝ) T, DifferentiableAt ℝ γ t)
    (hγ_mem : ∀ t ∈ Icc (0 : ℝ) T, γ t ∈ Ω)
    (hstart_src : u (γ 0) ∈ (A.ψ i).source) (hstart_nrm : ‖A.ψ i (u (γ 0))‖ < R₀)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) T,
      ‖deriv γ t‖ * (1 + A.boundJ) * √(complexAreaDensity σ u (γ t) / A.cTame) ≤ L) :
    ∀ t ∈ Icc (0 : ℝ) T,
      u (γ t) ∈ (A.ψ i).source ∧
      ‖A.ψ i (u (γ t)) - A.ψ i (u (γ 0))‖ ≤ L * t ∧
      ‖A.ψ i (u (γ t))‖ < R₁ := by
  classical
  have hR₁_t : closedBall (0 : SymplSpace A.n) R₁ ⊆ (A.ψ i).target :=
    (closedBall_subset_closedBall (by linarith [A.hr i])).trans (A.hclosed i)
  let U : Set M := (A.ψ i).source ∩ (A.ψ i) ⁻¹' ball 0 R₁
  have hU_open : IsOpen U :=
    (A.ψ i).toOpenPartialHomeomorph.continuousOn_toFun.isOpen_inter_preimage
      (A.ψ i).open_source isOpen_ball
  have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) T) :=
    fun t ht ↦ (hγ_c1 t ht).continuousAt.continuousWithinAt
  have huγ_cont : ContinuousOn (u ∘ γ) (Icc (0 : ℝ) T) :=
    hu_sm.continuousOn.comp hγ_cont hγ_mem
  let Tbad : Set ℝ := {t ∈ Icc (0 : ℝ) T | u (γ t) ∉ U}
  have hTbad_closed : IsClosed Tbad :=
    huγ_cont.preimage_isClosed_of_isClosed isClosed_Icc hU_open.isClosed_compl
  have hTbad_comp : IsCompact Tbad := isCompact_Icc.of_isClosed_subset hTbad_closed (fun _ h ↦ h.1)
  have hlip_seg : ∀ b ∈ Icc (0 : ℝ) T, (∀ s ∈ Ico (0 : ℝ) b, u (γ s) ∈ U) →
      ∀ s ∈ Ico (0 : ℝ) b, ‖A.ψ i (u (γ s)) - A.ψ i (u (γ 0))‖ ≤ L * s := by
    intro b hb hgood
    let α : ℝ → SymplSpace A.n := fun s ↦ A.ψ i (u (γ s))
    have hψu_diff : ∀ s ∈ Ico (0 : ℝ) b, DifferentiableAt ℝ (A.ψ i ∘ u) (γ s) := by
      intro s hs
      have hsI : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.le.trans hb.2⟩
      have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, SymplSpace A.n) (A.ψ i ∘ u) (γ s) :=
        (((A.ψ i).contMDiffOn_toFun.contMDiffAt
          ((A.ψ i).open_source.mem_nhds (hgood s hs).1)).mdifferentiableAt (by simp)).comp
          (γ s) ((hu_sm.contMDiffAt (hΩ.mem_nhds (hγ_mem s hsI))).mdifferentiableAt (by simp))
      exact mdifferentiableAt_iff_differentiableAt.mp hmd
    have hα_diff : ∀ s ∈ Ico (0 : ℝ) b, DifferentiableAt ℝ α s := fun s hs ↦
      (hψu_diff s hs).comp s (hγ_c1 s ⟨hs.1, hs.2.le.trans hb.2⟩)
    have hα_deriv : ∀ s ∈ Ico (0 : ℝ) b, ‖deriv α s‖ ≤ L := by
      intro s hs
      have hsI : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.le.trans hb.2⟩
      have hchain : deriv α s = fderiv ℝ (A.ψ i ∘ u) (γ s) (deriv γ s) :=
        ((hψu_diff s hs).hasFDerivAt.comp_hasDerivAt s (hγ_c1 s hsI).hasDerivAt).deriv
      rw [hchain]
      have hball3 : A.ψ i (u (γ s)) ∈ closedBall (0 : SymplSpace A.n) (3 * A.r i) := by
        have hlt : ‖A.ψ i (u (γ s))‖ < R₁ := by
          simpa [U, mem_ball, dist_zero_right] using (hgood s hs).2
        simpa [mem_closedBall, dist_zero_right] using hlt.le.trans hR₁
      calc ‖fderiv ℝ (A.ψ i ∘ u) (γ s) (deriv γ s)‖
          ≤ ‖fderiv ℝ (A.ψ i ∘ u) (γ s)‖ * ‖deriv γ s‖ := (fderiv ℝ (A.ψ i ∘ u) (γ s)).le_opNorm _
        _ ≤ ((1 + A.boundJ) * √(complexAreaDensity σ u (γ s) / A.cTame)) * ‖deriv γ s‖ := by
            gcongr
            exact A.norm_fderiv_comp_le_sqrt i (hu_hol (γ s) (hγ_mem s hsI)) (hgood s hs).1 hball3
        _ = ‖deriv γ s‖ * (1 + A.boundJ) * √(complexAreaDensity σ u (γ s) / A.cTame) := by ring
        _ ≤ L := hspeed s hsI
    have hlip := (convex_Ico (0 : ℝ) b).lipschitzOnWith_of_nnNorm_deriv_le (C := ⟨L, hL⟩)
      hα_diff (fun s hs ↦ by exact_mod_cast hα_deriv s hs)
    intro s hs
    have h0mem : (0 : ℝ) ∈ Ico (0 : ℝ) b := ⟨le_rfl, hs.1.trans_lt hs.2⟩
    have hdist := hlip.dist_le_mul s hs 0 h0mem
    simp only [α, dist_eq_norm, sub_zero, Real.norm_of_nonneg hs.1] at hdist
    exact hdist
  have hTbad_empty : Tbad = ∅ := by
    by_contra hne
    obtain ⟨t₀, ht₀, hmin⟩ := hTbad_comp.exists_isMinOn (Set.ne_empty_iff_nonempty.mp hne)
      continuousOn_id
    have ht₀_pos : 0 < t₀ := by
      rcases lt_or_eq_of_le ht₀.1.1 with hpos | heq
      · exact hpos
      · exfalso
        have h0U : u (γ 0) ∈ U := ⟨hstart_src, by
          simp only [mem_preimage, mem_ball, dist_zero_right]
          exact hstart_nrm.trans (by nlinarith)⟩
        exact ht₀.2 (heq ▸ h0U)
    have hgood : ∀ s ∈ Ico (0 : ℝ) t₀, u (γ s) ∈ U := by
      intro s hs
      by_contra hnot
      have hbad : s ∈ Tbad := ⟨⟨hs.1, hs.2.le.trans ht₀.1.2⟩, hnot⟩
      exact not_le_of_gt hs.2 (hmin hbad)
    have hlip := hlip_seg t₀ ht₀.1 hgood
    let Rb : ℝ := R₀ + L * T
    have hRb_lt : Rb < R₁ := hRlt
    have hRb_sub : closedBall (0 : SymplSpace A.n) Rb ⊆ (A.ψ i).target :=
      (closedBall_subset_closedBall hRb_lt.le).trans hR₁_t
    let seq : ℕ → ℝ := fun k ↦ t₀ * (1 - (1 : ℝ) / ((k : ℝ) + 2))
    have hseq_mem (k : ℕ) : seq k ∈ Ico (0 : ℝ) t₀ := by
      have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hlt1 : (1 : ℝ) / ((k : ℝ) + 2) < 1 := by rw [div_lt_one hk]; linarith
      exact ⟨mul_nonneg ht₀_pos.le (by linarith), by nlinarith [div_pos one_pos hk]⟩
    have hseq_t : Tendsto seq atTop (𝓝 t₀) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).const_mul t₀
    have hα_mem (k : ℕ) : A.ψ i (u (γ (seq k))) ∈ closedBall (0 : SymplSpace A.n) Rb := by
      rw [mem_closedBall, dist_zero_right]
      have hd := hlip (seq k) (hseq_mem k)
      have htri : ‖A.ψ i (u (γ (seq k)))‖ ≤
          ‖A.ψ i (u (γ 0))‖ + ‖A.ψ i (u (γ (seq k))) - A.ψ i (u (γ 0))‖ :=
        norm_le_insert' _ _
      have hst : seq k ≤ T := (hseq_mem k).2.le.trans ht₀.1.2
      nlinarith
    obtain ⟨p₀, hp₀, φ, hφ, hp_lim⟩ :=
      (isCompact_closedBall (0 : SymplSpace A.n) Rb).tendsto_subseq hα_mem
    have hp₀_t : p₀ ∈ (A.ψ i).target := hRb_sub hp₀
    have hlim1 : Tendsto (fun k ↦ u (γ (seq (φ k)))) atTop (𝓝 ((A.ψ i).symm p₀)) := by
      have hcont_s : ContinuousAt (A.ψ i).symm p₀ :=
        (A.ψ i).toOpenPartialHomeomorph.continuousOn_invFun.continuousAt
          ((A.ψ i).open_target.mem_nhds hp₀_t)
      refine (hcont_s.tendsto.comp hp_lim).congr fun k ↦ ?_
      exact (A.ψ i).left_inv (hgood (seq (φ k)) (hseq_mem (φ k))).1
    have hlim2 : Tendsto (fun k ↦ u (γ (seq (φ k)))) atTop (𝓝 (u (γ t₀))) := by
      have hseq_I : ∀ k, seq (φ k) ∈ Icc (0 : ℝ) T :=
        fun k ↦ ⟨(hseq_mem (φ k)).1, (hseq_mem (φ k)).2.le.trans ht₀.1.2⟩
      exact (huγ_cont t₀ ht₀.1).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hseq_t.comp hφ.tendsto_atTop) (Eventually.of_forall hseq_I))
    have heq : u (γ t₀) = (A.ψ i).symm p₀ := tendsto_nhds_unique hlim2 hlim1
    have ht₀_U : u (γ t₀) ∈ U := by
      rw [heq]
      refine ⟨(A.ψ i).map_target hp₀_t, ?_⟩
      have hri : (A.ψ i) ((A.ψ i).symm p₀) = p₀ := (A.ψ i).right_inv hp₀_t
      rw [mem_preimage, mem_ball, dist_zero_right, hri]
      exact (mem_closedBall_zero_iff.mp hp₀).trans_lt hRb_lt
    exact ht₀.2 ht₀_U
  have hall_U : ∀ t ∈ Icc (0 : ℝ) T, u (γ t) ∈ U := fun t ht ↦ by
    by_contra hnot
    have : t ∈ Tbad := ⟨ht, hnot⟩
    rw [hTbad_empty] at this
    exact this
  intro t ht
  have ht_U := hall_U t ht
  refine ⟨ht_U.1, ?_, by simpa [U, mem_ball, dist_zero_right] using ht_U.2⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  · have hlip := hlip_seg T ⟨hT, le_rfl⟩ (fun s hs ↦ hall_U s ⟨hs.1, hs.2.le⟩)
    rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
    · rw [ht_eq]
      have hT_pos : 0 < T := ht_eq ▸ ht_pos
      let seq : ℕ → ℝ := fun k ↦ T * (1 - (1 : ℝ) / ((k : ℝ) + 2))
      have hseq_mem (k : ℕ) : seq k ∈ Ico (0 : ℝ) T := by
        have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hlt1 : (1 : ℝ) / ((k : ℝ) + 2) < 1 := by rw [div_lt_one hk]; linarith
        exact ⟨mul_nonneg hT_pos.le (by linarith), by nlinarith [div_pos one_pos hk]⟩
      have hseq_t : Tendsto seq atTop (𝓝 T) := by
        have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [seq] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).const_mul T
      have hα_cont : ContinuousOn (fun s ↦ A.ψ i (u (γ s))) (Icc (0 : ℝ) T) :=
        (A.ψ i).toOpenPartialHomeomorph.continuousOn_toFun.comp huγ_cont
          (fun s hs ↦ (hall_U s hs).1)
      have hlim_n : Tendsto (fun k ↦ ‖A.ψ i (u (γ (seq k))) - A.ψ i (u (γ 0))‖) atTop
          (𝓝 ‖A.ψ i (u (γ T)) - A.ψ i (u (γ 0))‖) :=
        (((hα_cont T ⟨hT, le_rfl⟩).sub continuousWithinAt_const).norm.tendsto).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_t
            (Eventually.of_forall fun k ↦ ⟨(hseq_mem k).1, (hseq_mem k).2.le⟩))
      exact le_of_tendsto hlim_n (Eventually.of_forall fun k ↦
        (hlip (seq k) (hseq_mem k)).trans (mul_le_mul_of_nonneg_left (hseq_mem k).2.le hL))
    · exact hlip t ⟨ht.1, ht_lt⟩

/-- **Radial chart capture.** If `u` is smooth `J`-holomorphic on `ball z₀ R`, `u z₀` lies inside
the inner ball `‖ψ_i (u z₀)‖ < r_i`, and `complexAreaDensity σ u ≤ B` on `closedBall z₀ ρ`
(`0 ≤ ρ < R`) with `ρ * (1 + boundJ) * √(B / cTame) < r_i`, then `u` maps `closedBall z₀ ρ` into
`ψ_i⁻¹(ball 0 (2 * r_i))`. -/
theorem DarbouxAtlas.mapsTo_closedBall_of_complexAreaDensity_le
    (A : DarbouxAtlas σ J) (i : Fin A.N) {u : ℂ → M} {z₀ : ℂ} {R ρ B : ℝ}
    (hρ0 : 0 ≤ ρ) (hρR : ρ < R)
    (hu_sm : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ u (ball z₀ R))
    (hu_hol : ∀ z ∈ ball z₀ R, IsPseudoholomorphicAt complexAlmostComplexStructure J u z)
    (h0_src : u z₀ ∈ (A.ψ i).source) (h0_nrm : ‖A.ψ i (u z₀)‖ < A.r i)
    (hbd : ∀ z ∈ closedBall z₀ ρ, complexAreaDensity σ u z ≤ B)
    (hsmall : ρ * (1 + A.boundJ) * √(B / A.cTame) < A.r i) :
    ∀ z ∈ closedBall z₀ ρ, u z ∈ (A.ψ i).source ∧ ‖A.ψ i (u z)‖ < 2 * A.r i := by
  intro z hz
  let γ : ℝ → ℂ := fun t ↦ z₀ + t • (z - z₀)
  have hγ_c1 : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ γ t := fun t _ ↦
    ((differentiableAt_id.smul_const (z - z₀)).const_add z₀)
  have hγ_deriv (t : ℝ) : deriv γ t = z - z₀ := by
    have hd : HasDerivAt γ (z - z₀) t := by
      have h := ((hasDerivAt_id t).smul_const (z - z₀)).const_add z₀
      rw [one_smul] at h
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact hd.deriv
  have hγ_cb : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closedBall z₀ ρ := by
    intro t ht
    rw [mem_closedBall, dist_eq_norm]
    simp only [γ, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    have hzρ : ‖z - z₀‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hz
    calc t * ‖z - z₀‖ ≤ 1 * ρ := mul_le_mul ht.2 hzρ (norm_nonneg _) zero_le_one
      _ = ρ := one_mul ρ
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball z₀ R :=
    fun t ht ↦ closedBall_subset_ball hρR (hγ_cb t ht)
  let L : ℝ := ρ * (1 + A.boundJ) * √(B / A.cTame)
  have hM0 : 0 ≤ 1 + A.boundJ := by linarith [A.hM_J]
  have hL0 : 0 ≤ L := by positivity
  have hcap := A.path_chart_capture i isOpen_ball hu_sm hu_hol (R₀ := A.r i) zero_le_one hL0
    (by linarith [A.hr i] : 2 * A.r i ≤ 3 * A.r i)
    (by dsimp [L]; linarith)
    hγ_c1 hγ_mem (by simpa [γ] using h0_src) (by simpa [γ] using h0_nrm)
    (fun t ht ↦ by
      rw [hγ_deriv t]
      have hzρ : ‖z - z₀‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hz
      have hsq : √(complexAreaDensity σ u (γ t) / A.cTame) ≤ √(B / A.cTame) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hbd (γ t) (hγ_cb t ht)) A.hc_tame.le)
      have h1 : ‖z - z₀‖ * (1 + A.boundJ) ≤ ρ * (1 + A.boundJ) := mul_le_mul_of_nonneg_right hzρ hM0
      exact mul_le_mul h1 hsq (Real.sqrt_nonneg _) (mul_nonneg hρ0 hM0))
  have h1 := hcap 1 ⟨zero_le_one, le_rfl⟩
  simpa [γ] using And.intro h1.1 h1.2.2

/-- **Circular chart capture.** If `u` is smooth `J`-holomorphic on an open neighborhood `Ω` of
`sphere z₀ d` (`0 < d`), starts at `u (circleMap z₀ d 0) ∈ (A.ψ i).source` with
`‖A.ψ i (u (circleMap z₀ d 0))‖ < A.r i`, and `complexAreaDensity σ u ≤ B` on `sphere z₀ d`
with `2 * π * d * (1 + boundJ) * √(B / cTame) < A.r i`, then `u '' sphere z₀ d ⊆ (A.ψ i).source`
and every point on the circle stays within distance `2 * π * d * (1 + boundJ) * √(B / cTame)` of the
base point in chart `A.ψ i`. -/
theorem DarbouxAtlas.mapsTo_sphere_of_complexAreaDensity_le
    (A : DarbouxAtlas σ J) (i : Fin A.N) {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → M} {z₀ : ℂ}
    {d B : ℝ} (hd : 0 < d) (hsph : sphere z₀ d ⊆ Ω)
    (hu_sm : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ u Ω)
    (hu_hol : ∀ z ∈ Ω, IsPseudoholomorphicAt complexAlmostComplexStructure J u z)
    (h0_src : u (circleMap z₀ d 0) ∈ (A.ψ i).source)
    (h0_nrm : ‖A.ψ i (u (circleMap z₀ d 0))‖ < A.r i)
    (hbd : ∀ z ∈ sphere z₀ d, complexAreaDensity σ u z ≤ B)
    (hsmall : 2 * Real.pi * d * (1 + A.boundJ) * √(B / A.cTame) < A.r i) :
    ∀ z ∈ sphere z₀ d, u z ∈ (A.ψ i).source ∧
      ‖A.ψ i (u z) - A.ψ i (u (circleMap z₀ d 0))‖ ≤
        2 * Real.pi * d * (1 + A.boundJ) * √(B / A.cTame) ∧
      ‖A.ψ i (u z)‖ < 2 * A.r i := by
  let γ : ℝ → ℂ := circleMap z₀ d
  have hγ_c1 : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), DifferentiableAt ℝ γ t :=
    fun t _ ↦ (hasDerivAt_circleMap z₀ d t).differentiableAt
  have hγ_nrm (t : ℝ) : ‖deriv γ t‖ = d := by
    rw [(hasDerivAt_circleMap z₀ d t).deriv, norm_mul, norm_I, mul_one,
      norm_circleMap_zero, abs_of_pos hd]
  have hγ_sph (t : ℝ) : γ t ∈ sphere z₀ d := by
    simp [γ, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hd]
  let L : ℝ := d * (1 + A.boundJ) * √(B / A.cTame)
  have hM0 : 0 ≤ 1 + A.boundJ := by linarith [A.hM_J]
  have hL0 : 0 ≤ L := by positivity
  have hcap := A.path_chart_capture i hΩ hu_sm hu_hol (R₀ := A.r i)
    (by positivity : 0 ≤ 2 * Real.pi) hL0 (by linarith [A.hr i] : 2 * A.r i ≤ 3 * A.r i)
    (by dsimp [L]; linarith)
    hγ_c1 (fun t _ ↦ hsph (hγ_sph t)) h0_src h0_nrm
    (fun t _ ↦ by
      rw [hγ_nrm t]
      have hsq : √(complexAreaDensity σ u (γ t) / A.cTame) ≤ √(B / A.cTame) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hbd (γ t) (hγ_sph t)) A.hc_tame.le)
      exact mul_le_mul_of_nonneg_left hsq (mul_nonneg hd.le hM0))
  intro z hz
  have hzn : ‖z - z₀‖ = d := by simpa [mem_sphere, dist_eq_norm] using hz
  let θ0 : ℝ := Complex.arg (z - z₀)
  let θ : ℝ := if 0 ≤ θ0 then θ0 else θ0 + 2 * Real.pi
  have hθ_mem : θ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
    have hlo := Complex.neg_pi_lt_arg (z - z₀)
    have hhi := Complex.arg_le_pi (z - z₀)
    by_cases h : 0 ≤ θ0
    · simp only [θ, h, ↓reduceIte]; exact ⟨h, by linarith [Real.pi_pos]⟩
    · simp only [θ, h, ↓reduceIte]; exact ⟨by linarith [Real.pi_pos], by linarith⟩
  have hγθ : γ θ = z := by
    have hexp : Complex.exp (θ * I) = Complex.exp (θ0 * I) := by
      by_cases h : 0 ≤ θ0
      · simp [θ, h]
      · simp only [θ, h, ↓reduceIte, Complex.ofReal_add, add_mul, Complex.exp_add]
        have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * I) = 1 := by
          simpa [mul_assoc] using Complex.exp_two_pi_mul_I
        rw [h2pi, mul_one]
    simp only [γ, circleMap, hexp, θ0]
    rw [← hzn, Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]
  have hres := hcap θ hθ_mem
  rw [hγθ] at hres
  refine ⟨hres.1, hres.2.1.trans ?_, hres.2.2⟩
  calc L * θ ≤ L * (2 * Real.pi) := mul_le_mul_of_nonneg_left hθ_mem.2 hL0
    _ = 2 * Real.pi * d * (1 + A.boundJ) * √(B / A.cTame) := by dsimp [L]; ring

end Capture

/-! ### Hofer one-shot manifold mean-value inequality -/

section ManifoldMeanValue

variable {E' H' M : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  {σ : SmoothTwoForm I' M} {J : SmoothAlmostComplexStructure I' M}

/-- **Manifold small-energy mean-value inequality and half-disc chart capture.**
On any `DarbouxAtlas A`, there exist `δ_M > 0` (with `δ_M ≤ A.cTame * A.deltaEuc`) and `C_M > 0`
such that every smooth `J`-holomorphic curve `u : ℂ → M` on `ball z₀ R` (`0 < R`) with
integrable energy `< δ_M` satisfies:
1. If `u z₀` lies in the inner ball `‖A.ψ i (u z₀)‖ < A.r i`, then `u` maps `closedBall z₀ (R / 2)`
   into `(A.ψ i)⁻¹(ball 0 (2 * A.r i))`.
2. `R ^ 2 * complexAreaDensity σ u z₀ ≤ C_M * ∫ z in ball z₀ R, complexAreaDensity σ u z`. -/
theorem DarbouxAtlas.exists_manifold_mean_value (A : DarbouxAtlas σ J) (htame : σ.Tames J) :
    ∃ δ_M > 0, ∃ C_M > 0, δ_M ≤ A.cTame * A.deltaEuc ∧
      ∀ {u : ℂ → M} {z₀ : ℂ} {R : ℝ}, 0 < R →
        ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ u (ball z₀ R) →
        (∀ z ∈ ball z₀ R, IsPseudoholomorphicAt complexAlmostComplexStructure J u z) →
        IntegrableOn (complexAreaDensity σ u) (ball z₀ R) →
        (∫ z in ball z₀ R, complexAreaDensity σ u z) < δ_M →
        (∀ i : Fin A.N, u z₀ ∈ (A.ψ i).source → ‖A.ψ i (u z₀)‖ < A.r i →
          ∀ z ∈ closedBall z₀ (R / 2), u z ∈ (A.ψ i).source ∧ ‖A.ψ i (u z)‖ < 2 * A.r i) ∧
        R ^ 2 * complexAreaDensity σ u z₀ ≤
          C_M * ∫ z in ball z₀ R, complexAreaDensity σ u z := by
  let T : ℝ := A.rMin * √A.cTame / (16 * (1 + A.boundJ))
  have hM0 : 0 < 1 + A.boundJ := by linarith [A.hM_J]
  have hT_pos : 0 < T := by
    have hr := A.rMin_pos
    have hc := Real.sqrt_pos.mpr A.hc_tame
    positivity
  let δ_M : ℝ := min (A.cTame * A.deltaEuc) (Real.pi * T ^ 2 * A.cTame / (8 * A.boundJ))
  let C_M : ℝ := 32 * A.boundJ / (Real.pi * A.cTame)
  have hδ_pos : 0 < δ_M := by
    have h1 : 0 < A.cTame * A.deltaEuc := mul_pos A.hc_tame A.hδ_euc
    have hM1 : 0 < A.boundJ := by linarith [A.hM_J]
    have hc := A.hc_tame
    have h2 : 0 < Real.pi * T ^ 2 * A.cTame / (8 * A.boundJ) := by positivity
    exact lt_min h1 h2
  have hC_pos : 0 < C_M := by
    have hM1 : 0 < A.boundJ := by linarith [A.hM_J]
    have hc := A.hc_tame
    positivity
  refine ⟨δ_M, hδ_pos, C_M, hC_pos, min_le_left _ _, ?_⟩
  intro u z₀ R hR hu_sm hu_hol hu_int hE_lt
  set E := ∫ z in ball z₀ R, complexAreaDensity σ u z
  have hnn : ∀ z ∈ ball z₀ R, 0 ≤ complexAreaDensity σ u z := fun z hz ↦
    complexAreaDensity_nonneg_of_isPseudoholomorphicAt htame (hu_hol z hz)
  have hcont_e : ContinuousOn (complexAreaDensity σ u) (ball z₀ R) :=
    continuousOn_complexAreaDensity isOpen_ball hu_sm
  -- Step 1: Hofer's lemma bounds `complexAreaDensity σ u ≤ (8 * T / R) ^ 2` on the half-disc.
  let ϕ : ℂ → ℝ := fun z ↦ √(complexAreaDensity σ u z)
  have hϕ_sq (z : ℂ) (hz : z ∈ ball z₀ R) : (ϕ z) ^ 2 = complexAreaDensity σ u z :=
    Real.sq_sqrt (hnn z hz)
  have hhalf_bd : ∀ z₁ ∈ closedBall z₀ (R / 2), complexAreaDensity σ u z₁ ≤ (8 * T / R) ^ 2 := by
    intro z₁ hz₁
    have hz₁_dist : ‖z₁ - z₀‖ ≤ R / 2 := by simpa [mem_closedBall, dist_eq_norm] using hz₁
    have h3sub : closedBall z₁ (3 * (R / 8)) ⊆ ball z₀ R := by
      intro y hy
      rw [mem_closedBall, dist_eq_norm] at hy
      rw [mem_ball, dist_eq_norm]
      have htri : ‖y - z₀‖ ≤ ‖y - z₁‖ + ‖z₁ - z₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (y - z₁) (z₁ - z₀)
      linarith
    obtain ⟨ε', hε', x', hε'le, hx'z₁, hhof1, hhof2⟩ := hofer_of_continuousOn_closedBall z₁
      (by positivity : 0 < R / 8) (hcont_e.mono h3sub).sqrt (fun _ _ ↦ Real.sqrt_nonneg _)
    by_contra hgt
    push Not at hgt
    have hT_le : T < (R / 8) * ϕ z₁ := by
      have hlt : 8 * T / R < ϕ z₁ := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 * T / R)]
        exact Real.sqrt_lt_sqrt (by positivity) hgt
      have : 8 * T < ϕ z₁ * R := (div_lt_iff₀ hR).mp hlt
      linarith
    have hε'ϕ : T < ε' * ϕ x' := hT_le.trans_le hhof1
    have hϕx'_pos : 0 < ϕ x' := by
      by_contra hle
      push Not at hle
      have h0 : ε' * ϕ x' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε'.le hle
      linarith
    let ρ : ℝ := T / ϕ x'
    have hρ_pos : 0 < ρ := div_pos hT_pos hϕx'_pos
    have hρ_le : ρ ≤ ε' := (div_le_iff₀ hϕx'_pos).mpr (by linarith)
    have hρ_sub : closedBall x' ρ ⊆ ball z₀ R := by
      intro y hy
      have hy1 : dist x' y ≤ ε' := by
        rw [dist_comm]
        exact (mem_closedBall.mp hy).trans hρ_le
      have hyz₁ : dist y z₁ ≤ 3 * (R / 8) := by
        have htri := dist_triangle y x' z₁
        rw [dist_comm] at hy1
        linarith
      exact h3sub (mem_closedBall.mpr hyz₁)
    have hx'_ball : x' ∈ ball z₀ R := hρ_sub (mem_closedBall_self hρ_pos.le)
    obtain ⟨i, hi_src, hi_nrm⟩ := A.hcov (u x')
    have hρ_rad : ∃ R' > ρ, ball x' R' ⊆ ball z₀ R := by
      have hdist_x' : ‖x' - z₀‖ + ρ < R := by
        have h1 : ‖x' - z₀‖ ≤ ‖x' - z₁‖ + ‖z₁ - z₀‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (x' - z₁) (z₁ - z₀)
        rw [dist_eq_norm] at hx'z₁
        linarith
      refine ⟨R - ‖x' - z₀‖, by linarith, fun y hy ↦ ?_⟩
      rw [mem_ball, dist_eq_norm] at hy ⊢
      have htri : ‖y - z₀‖ ≤ ‖y - x'‖ + ‖x' - z₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (y - x') (x' - z₀)
      linarith
    obtain ⟨R', hR'_gt, hR'_sub⟩ := hρ_rad
    have hB_bd : ∀ y ∈ closedBall x' ρ, complexAreaDensity σ u y ≤ 4 * (ϕ x') ^ 2 := by
      intro y hy
      have hy1 : dist x' y ≤ ε' := by
        rw [dist_comm]
        exact (mem_closedBall.mp hy).trans hρ_le
      have hle := hhof2 y hy1
      rw [← hϕ_sq y (hρ_sub hy)]
      have h0 : 0 ≤ ϕ y := Real.sqrt_nonneg _
      nlinarith
    have hcap_small : ρ * (1 + A.boundJ) * √(4 * (ϕ x') ^ 2 / A.cTame) < A.r i := by
      have hsq : √(4 * (ϕ x') ^ 2 / A.cTame) = 2 * ϕ x' / √A.cTame := by
        have h4 : 4 * (ϕ x') ^ 2 / A.cTame = (2 * ϕ x' / √A.cTame) ^ 2 := by
          rw [div_pow, mul_pow, Real.sq_sqrt A.hc_tame.le]; ring
        rw [h4, Real.sqrt_sq (by positivity)]
      rw [hsq]
      have hcalc : ρ * (1 + A.boundJ) * (2 * ϕ x' / √A.cTame) = A.rMin / 8 := by
        dsimp [ρ, T]
        have hsc : √A.cTame ≠ 0 := (Real.sqrt_pos.mpr A.hc_tame).ne'
        field_simp [hϕx'_pos.ne', hM0.ne', hsc]
        ring
      rw [hcalc]
      have := A.rMin_le i
      have := A.rMin_pos
      linarith
    have hcap := A.mapsTo_closedBall_of_complexAreaDensity_le i hρ_pos.le hR'_gt
      (hu_sm.mono hR'_sub)
      (fun y hy ↦ hu_hol y (hR'_sub hy)) hi_src hi_nrm hB_bd hcap_small
    let g : ℂ → SymplSpace A.n := A.ψ i ∘ u
    have hg_cb : ∀ y ∈ closedBall x' ρ, ContDiffAt ℝ ∞ g y := by
      intro y hy
      have hmd : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, SymplSpace A.n) ∞ g y :=
        ((A.ψ i).contMDiffOn_toFun.contMDiffAt
          ((A.ψ i).open_source.mem_nhds (hcap y hy).1)).comp y
          (hu_sm.contMDiffAt (isOpen_ball.mem_nhds (hρ_sub hy)))
      exact contMDiffAt_iff_contDiffAt.mp hmd
    have hg_sm : ContDiffOn ℝ 3 g (ball x' ρ) :=
      fun y hy ↦ ((hg_cb y (ball_subset_closedBall hy)).of_le (by simp)).contDiffWithinAt
    have hg_du : ContinuousOn (fun y ↦ fderiv ℝ g y 1) (closedBall x' ρ) :=
      fun y hy ↦ (((hg_cb y hy).continuousAt_fderiv (by simp)).clm_apply
        continuousAt_const).continuousWithinAt
    have hg_3r : ∀ y ∈ ball x' ρ, g y ∈ closedBall (0 : SymplSpace A.n) (3 * A.r i) := by
      intro y hy
      rw [mem_closedBall, dist_zero_right]
      exact (hcap y (ball_subset_closedBall hy)).2.le.trans (by linarith [A.hr i])
    have hg_CR : ∀ y ∈ ball x' ρ, fderiv ℝ g y I =
        J.chartPushforward (A.ψ i).toOpenPartialHomeomorph (g y) (fderiv ℝ g y 1) :=
      fun y hy ↦ A.fderiv_comp_I_eq i (hu_hol y (hρ_sub (ball_subset_closedBall hy)))
        (hcap y (ball_subset_closedBall hy)).1
    have hEg_int : IntegrableOn (fun y ↦ ‖fderiv ℝ g y 1‖ ^ 2) (ball x' ρ) :=
      ((hg_du.norm.pow 2).integrableOn_compact (isCompact_closedBall x' ρ)).mono_set
        ball_subset_closedBall
    have hEg_le : ∫ y in ball x' ρ, ‖fderiv ℝ g y 1‖ ^ 2 ≤ E / A.cTame := by
      rw [le_div_iff₀ A.hc_tame, mul_comm, ← integral_const_mul]
      have h1 : ∫ y in ball x' ρ, A.cTame * ‖fderiv ℝ g y 1‖ ^ 2 ≤
          ∫ y in ball x' ρ, complexAreaDensity σ u y :=
        setIntegral_mono_on (hEg_int.const_mul A.cTame)
          (hu_int.mono_set (ball_subset_closedBall.trans hρ_sub)) measurableSet_ball
          (fun y hy ↦ A.c_tame_mul_sq_le_complexAreaDensity i
            (hu_hol y (hρ_sub (ball_subset_closedBall hy)))
            (hcap y (ball_subset_closedBall hy)).1 (hg_3r y hy))
      have h2 : ∫ y in ball x' ρ, complexAreaDensity σ u y ≤ E :=
        setIntegral_mono_set hu_int (ae_restrict_of_forall_mem measurableSet_ball hnn)
          (Eventually.of_forall (ball_subset_closedBall.trans hρ_sub))
      exact h1.trans h2
    have hEg_lt : ∫ y in ball x' ρ, ‖fderiv ℝ g y 1‖ ^ 2 < A.deltaEuc := by
      have h1 : E < A.cTame * A.deltaEuc := hE_lt.trans_le (min_le_left _ _)
      exact hEg_le.trans_lt ((div_lt_iff₀ A.hc_tame).mpr (by linarith))
    have hmv := A.hmean_euc i hρ_pos.le hg_sm hg_du hg_CR hg_3r hEg_lt
    have hx'_dens : (ϕ x') ^ 2 ≤ A.boundJ * ‖fderiv ℝ g x' 1‖ ^ 2 := by
      rw [hϕ_sq x' hx'_ball]
      exact A.complexAreaDensity_le_M_J_mul_sq i (hu_hol x' hx'_ball) hi_src
        (by rw [mem_closedBall, dist_zero_right]; linarith [A.hr i])
    have hT_eq : ρ ^ 2 * (ϕ x') ^ 2 = T ^ 2 := by
      dsimp [ρ]; rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hϕx'_pos.ne')]
    have hpiT : Real.pi * T ^ 2 ≤ 8 * A.boundJ / A.cTame * E := by
      have hM1 : 0 ≤ A.boundJ := by linarith [A.hM_J]
      calc Real.pi * T ^ 2 = Real.pi * ρ ^ 2 * (ϕ x') ^ 2 := by rw [← hT_eq]; ring
        _ ≤ Real.pi * ρ ^ 2 * (A.boundJ * ‖fderiv ℝ g x' 1‖ ^ 2) := by gcongr
        _ = A.boundJ * (Real.pi * ρ ^ 2 * ‖fderiv ℝ g x' 1‖ ^ 2) := by ring
        _ ≤ A.boundJ * (8 * ∫ y in ball x' ρ, ‖fderiv ℝ g y 1‖ ^ 2) := by gcongr
        _ ≤ A.boundJ * (8 * (E / A.cTame)) := by gcongr
        _ = 8 * A.boundJ / A.cTame * E := by ring
    have hE_lt2 : E < Real.pi * T ^ 2 * A.cTame / (8 * A.boundJ) :=
      hE_lt.trans_le (min_le_right _ _)
    have hM1 : 0 < A.boundJ := by linarith [A.hM_J]
    have hcontr : 8 * A.boundJ / A.cTame * E < Real.pi * T ^ 2 := by
      rw [lt_div_iff₀ (by positivity : 0 < 8 * A.boundJ)] at hE_lt2
      rw [div_mul_eq_mul_div, div_lt_iff₀ A.hc_tame]
      linarith
    linarith
  -- Step 2: Half-disc capture from `hhalf_bd` for every chart containing `u z₀` in its inner ball.
  have hcap_half : ∀ i : Fin A.N, u z₀ ∈ (A.ψ i).source → ‖A.ψ i (u z₀)‖ < A.r i →
      ∀ z ∈ closedBall z₀ (R / 2), u z ∈ (A.ψ i).source ∧ ‖A.ψ i (u z)‖ < 2 * A.r i := by
    intro i hi_src hi_nrm
    have hsmall : (R / 2) * (1 + A.boundJ) * √((8 * T / R) ^ 2 / A.cTame) < A.r i := by
      have hsq : √((8 * T / R) ^ 2 / A.cTame) = 8 * T / R / √A.cTame := by
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
      rw [hsq]
      have hcalc : (R / 2) * (1 + A.boundJ) * (8 * T / R / √A.cTame) = A.rMin / 4 := by
        dsimp [T]
        have hsc : √A.cTame ≠ 0 := (Real.sqrt_pos.mpr A.hc_tame).ne'
        field_simp [hR.ne', hM0.ne', hsc]
        ring
      rw [hcalc]
      have := A.rMin_le i
      have := A.rMin_pos
      linarith
    exact A.mapsTo_closedBall_of_complexAreaDensity_le i (by positivity : 0 ≤ R / 2)
      (by linarith) hu_sm hu_hol hi_src hi_nrm hhalf_bd hsmall
  -- Step 3: Apply Euclidean mean value on `ball z₀ (R / 2)` in a chart covering `u z₀`.
  refine ⟨hcap_half, ?_⟩
  obtain ⟨i, hi_src, hi_nrm⟩ := A.hcov (u z₀)
  have hcap := hcap_half i hi_src hi_nrm
  let g : ℂ → SymplSpace A.n := A.ψ i ∘ u
  have hcb_sub : closedBall z₀ (R / 2) ⊆ ball z₀ R := closedBall_subset_ball (by linarith)
  have hg_cb : ∀ y ∈ closedBall z₀ (R / 2), ContDiffAt ℝ ∞ g y := fun y hy ↦
    contMDiffAt_iff_contDiffAt.mp
      (((A.ψ i).contMDiffOn_toFun.contMDiffAt
        ((A.ψ i).open_source.mem_nhds (hcap y hy).1)).comp y
        (hu_sm.contMDiffAt (isOpen_ball.mem_nhds (hcb_sub hy))))
  have hg_sm : ContDiffOn ℝ 3 g (ball z₀ (R / 2)) :=
    fun y hy ↦ ((hg_cb y (ball_subset_closedBall hy)).of_le (by simp)).contDiffWithinAt
  have hg_du : ContinuousOn (fun y ↦ fderiv ℝ g y 1) (closedBall z₀ (R / 2)) :=
    fun y hy ↦ (((hg_cb y hy).continuousAt_fderiv (by simp)).clm_apply
      continuousAt_const).continuousWithinAt
  have hg_3r : ∀ y ∈ ball z₀ (R / 2), g y ∈ closedBall (0 : SymplSpace A.n) (3 * A.r i) :=
    fun y hy ↦ by
      rw [mem_closedBall, dist_zero_right]
      exact (hcap y (ball_subset_closedBall hy)).2.le.trans (by linarith [A.hr i])
  have hg_CR : ∀ y ∈ ball z₀ (R / 2), fderiv ℝ g y I =
      J.chartPushforward (A.ψ i).toOpenPartialHomeomorph (g y) (fderiv ℝ g y 1) :=
    fun y hy ↦ A.fderiv_comp_I_eq i (hu_hol y (hcb_sub (ball_subset_closedBall hy)))
      (hcap y (ball_subset_closedBall hy)).1
  have hEg_int : IntegrableOn (fun y ↦ ‖fderiv ℝ g y 1‖ ^ 2) (ball z₀ (R / 2)) :=
    ((hg_du.norm.pow 2).integrableOn_compact (isCompact_closedBall z₀ (R / 2))).mono_set
      ball_subset_closedBall
  have hEg_le : ∫ y in ball z₀ (R / 2), ‖fderiv ℝ g y 1‖ ^ 2 ≤ E / A.cTame := by
    rw [le_div_iff₀ A.hc_tame, mul_comm, ← integral_const_mul]
    have h1 : ∫ y in ball z₀ (R / 2), A.cTame * ‖fderiv ℝ g y 1‖ ^ 2 ≤
        ∫ y in ball z₀ (R / 2), complexAreaDensity σ u y :=
      setIntegral_mono_on (hEg_int.const_mul A.cTame)
        (hu_int.mono_set (ball_subset_closedBall.trans hcb_sub)) measurableSet_ball
        (fun y hy ↦ A.c_tame_mul_sq_le_complexAreaDensity i
          (hu_hol y (hcb_sub (ball_subset_closedBall hy)))
          (hcap y (ball_subset_closedBall hy)).1 (hg_3r y hy))
    have h2 : ∫ y in ball z₀ (R / 2), complexAreaDensity σ u y ≤ E :=
      setIntegral_mono_set hu_int (ae_restrict_of_forall_mem measurableSet_ball hnn)
        (Eventually.of_forall (ball_subset_closedBall.trans hcb_sub))
    exact h1.trans h2
  have hEg_lt : ∫ y in ball z₀ (R / 2), ‖fderiv ℝ g y 1‖ ^ 2 < A.deltaEuc := by
    have h1 : E < A.cTame * A.deltaEuc := hE_lt.trans_le (min_le_left _ _)
    exact hEg_le.trans_lt ((div_lt_iff₀ A.hc_tame).mpr (by linarith))
  have hmv := A.hmean_euc i (by positivity : 0 ≤ R / 2) hg_sm hg_du hg_CR hg_3r hEg_lt
  have hdens : complexAreaDensity σ u z₀ ≤ A.boundJ * ‖fderiv ℝ g z₀ 1‖ ^ 2 :=
    A.complexAreaDensity_le_M_J_mul_sq i (hu_hol z₀ (mem_ball_self hR)) hi_src
      (by rw [mem_closedBall, dist_zero_right]; linarith [A.hr i])
  have hM1 : 0 ≤ A.boundJ := by linarith [A.hM_J]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hstep : Real.pi * R ^ 2 * complexAreaDensity σ u z₀ ≤ 32 * A.boundJ / A.cTame * E := by
    calc Real.pi * R ^ 2 * complexAreaDensity σ u z₀
        ≤ Real.pi * R ^ 2 * (A.boundJ * ‖fderiv ℝ g z₀ 1‖ ^ 2) := by gcongr
      _ = 4 * A.boundJ * (Real.pi * (R / 2) ^ 2 * ‖fderiv ℝ g z₀ 1‖ ^ 2) := by ring
      _ ≤ 4 * A.boundJ * (8 * ∫ y in ball z₀ (R / 2), ‖fderiv ℝ g y 1‖ ^ 2) := by gcongr
      _ ≤ 4 * A.boundJ * (8 * (E / A.cTame)) := by gcongr
      _ = 32 * A.boundJ / A.cTame * E := by ring
  dsimp [C_M]
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hpi A.hc_tame)]
  rw [div_mul_eq_mul_div, le_div_iff₀ A.hc_tame] at hstep
  linarith

end ManifoldMeanValue

end TauCeti

end
