module

public import PaperLib.Geometry.GeometricFlowsMinMax.ParabolicMinimum

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame

/-!
# Chart-Coordinate Ellipticity, Drift, and Laplace–Beltrami Transfer Operators

Reusable geometric-analysis infrastructure proved under standard Lean axioms, transferring
`laplaceBeltrami` and time-dependent Riemannian metrics `(M, g(t))` to
`EuclideanSpace ℝ (Fin (finrank ℝ E))` coordinate charts with uniform ellipticity and drift bounds
on parabolic cylinders `[t₁, t₂] × closedBall y₀ R`, used by
`PaperLib.Geometry.GeometricFlowsMinMax.StrongParabolicMinimum`.

## Main declarations

* `Manifold.chartEucEquiv`, `Manifold.chartEucEquiv_def`, `Manifold.chartEucEquiv_symm_single`,
  `Manifold.isOpen_chartEuc_preimage`, `Manifold.contMDiffOn_chartEuc_symm`
* `Manifold.laplaceBeltrami_chartEuc`, `Manifold.continuousOn_chartEuc_laplace_coeffs`
* `Manifold.exists_ellipticity_on_chart_cyl`, `Manifold.exists_X_coord_bound_on_chart_cyl`

## References

* Jia-Yong Wu, Er-Min Wang, Yu Zheng, *First eigenvalue of the $p$-Laplace operator along the
  Ricci flow*, arXiv:0912.4775 (2010) (source licensed under CC BY 3.0).
-/

public noncomputable section

namespace Manifold

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Filter Function Matrix
  Metric Module Riemannian.Tensor Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti Topology

section ChartEucOperators

/-- Euclidean coordinate equivalence `E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E))`. -/
def chartEucEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
  ((Module.finBasis ℝ E).equivFun.trans (WithLp.linearEquiv 2 ℝ _).symm).toContinuousLinearEquiv

/-- Unfolding lemma for `chartEucEquiv`. -/
theorem chartEucEquiv_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    chartEucEquiv E =
      ((Module.finBasis ℝ E).equivFun.trans
        (WithLp.linearEquiv 2 ℝ _).symm).toContinuousLinearEquiv := by
  rw [chartEucEquiv]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

omit [I.Boundaryless] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M] in
/-- Evaluating `(chartEucEquiv E).symm` on the `i`-th standard Euclidean basis vector recovers
`Module.finBasis ℝ E i`. -/
lemma chartEucEquiv_symm_single (i : Fin (finrank ℝ E)) :
    (chartEucEquiv E).symm (EuclideanSpace.single i 1) = Module.finBasis ℝ E i := by
  apply (chartEucEquiv E).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  ext j
  simp [chartEucEquiv, Module.Basis.repr_self, PiLp.single_apply, Finsupp.single_apply, eq_comm]

omit [T2Space M] [IsManifold I ∞ M] in
/-- Openness of the Euclidean chart target `(chartEucEquiv E).symm ⁻¹' (extChartAt I p).target`. -/
lemma isOpen_chartEuc_preimage (p : M) :
    IsOpen ((chartEucEquiv E).symm ⁻¹' (extChartAt I p).target) :=
  (isOpen_extChartAt_target p).preimage (chartEucEquiv E).symm.continuous

omit [I.Boundaryless] [T2Space M] in
/-- Smoothness (`ContMDiffOn ... ∞`) of the inverse Euclidean chart parametrization
`(extChartAt I p).symm ∘ (chartEucEquiv E).symm`. -/
lemma contMDiffOn_chartEuc_symm (p : M) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) I ∞
      ((extChartAt I p).symm ∘ (chartEucEquiv E).symm)
      ((chartEucEquiv E).symm ⁻¹' (extChartAt I p).target) :=
  (contMDiffOn_extChartAt_symm p).comp (chartEucEquiv E).symm.contDiff.contMDiff.contMDiffOn
    fun _ hw ↦ hw

omit [T2Space M] in
/-- Non-divergence coordinate formula for `laplaceBeltrami` at a point of `(extChartAt I p).target`
transferred to `EuclideanSpace ℝ (Fin (finrank ℝ E))`. -/
theorem laplaceBeltrami_chartEuc [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (p : M) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u)
    {z : EuclideanSpace ℝ (Fin (finrank ℝ E))}
    (hz : (chartEucEquiv E).symm z ∈ (extChartAt I p).target) :
    let ψ : EuclideanSpace ℝ (Fin (finrank ℝ E)) → M :=
      (extChartAt I p).symm ∘ (chartEucEquiv E).symm
    let ρ : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ := fun w ↦ chartVolumeDensity (I := I) p (ψ w)
    let a : EuclideanSpace ℝ (Fin (finrank ℝ E)) →
        Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ :=
      fun w ↦ chartInvGramMatrix (I := I) p (ψ w)
    let drift : EuclideanSpace ℝ (Fin (finrank ℝ E)) → EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
      fun w ↦ ∑ l, ((ρ w)⁻¹ * ∑ k,
        fderiv ℝ (fun ζ ↦ ρ ζ * a ζ k l) w (EuclideanSpace.single k 1)) •
          EuclideanSpace.single l 1
    laplaceBeltrami I u (ψ z) =
      ∑ k, ∑ l, a z k l *
          fderiv ℝ (fderiv ℝ (u ∘ ψ)) z (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) +
        fderiv ℝ (u ∘ ψ) z (drift z) := by
  intro ψ ρ a drift
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let Ω : Set (EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
    (chartEucEquiv E).symm ⁻¹' (extChartAt I p).target
  have hΩ_open : IsOpen Ω := isOpen_chartEuc_preimage p
  have hψ_sm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) I ∞ ψ Ω :=
    contMDiffOn_chartEuc_symm p
  have hsrc : ∀ w ∈ Ω, ψ w ∈ (chartAt H p).source := fun w hw ↦ by
    rw [← extChartAt_source (I := I)]; exact (extChartAt I p).map_target hw
  have hbase : ∀ w ∈ Ω, ψ w ∈ (trivializationAt E (TangentSpace I) p).baseSet := fun w hw ↦ by
    simpa only [TangentBundle.trivializationAt_baseSet] using hsrc w hw
  have hdir : ∀ {f : M → ℝ}, ∀ w ∈ Ω,
      ∀ k : Fin (finrank ℝ E),
        mvfderiv I f (ψ w) (chartLocalFrame (I := I) p k (ψ w)) =
          fderiv ℝ (f ∘ ψ) w (EuclideanSpace.single k 1) := by
    intro f w hw k
    have hcomp : f ∘ ψ = (f ∘ (extChartAt I p).symm) ∘ (chartEucEquiv E).symm := rfl
    rw [hcomp, (chartEucEquiv E).symm.comp_right_fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, chartEucEquiv_symm_single, chartLocalFrame_def,
      (Module.finBasis ℝ E).mvfderiv_localFrame_trivializationAt_eq_fderivWithin
        p (hsrc w hw) f k,
      I.range_eq_univ, fderivWithin_univ]
    have hinv : extChartAt I p (ψ w) = (chartEucEquiv E).symm w :=
      (extChartAt I p).right_inv hw
    rw [hinv]
  have hρ_pos : 0 < ρ z := chartVolumeDensity_pos p (hbase z hz)
  have hdiv := chartVolumeDensity_mul_divergence (I := I) p (hbase z hz)
    (mdifferentiable_mgradient (I := I) hu (ψ z))
  rw [← laplaceBeltrami_def] at hdiv
  let uc := u ∘ ψ
  have huc : ContDiffOn ℝ 2 uc Ω :=
    contMDiffOn_iff_contDiffOn.mp (hu.comp_contMDiffOn (hψ_sm.of_le (by simp)))
  have huc_d2 : DifferentiableAt ℝ (fderiv ℝ uc) z :=
    (((huc.contDiffAt (hΩ_open.mem_nhds hz)).fderiv_right (m := 1) (by norm_num)
      ).differentiableAt one_ne_zero)
  let coeff (k l : Fin (finrank ℝ E)) (w : EuclideanSpace ℝ (Fin (finrank ℝ E))) : ℝ :=
    ρ w * a w k l
  have hcoeff_cd (k l : Fin (finrank ℝ E)) : ContDiffOn ℝ ∞ (coeff k l) Ω := by
    have hρ_cd : ContDiffOn ℝ ∞ ρ Ω := contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_chartVolumeDensity (I := I) (n := ∞) p).comp hψ_sm hbase)
    have ha_cd : ContDiffOn ℝ ∞ (fun w ↦ a w k l) Ω := contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_chartInvGramMatrix_entry (I := I) (n := ∞) p k l).comp hψ_sm hbase)
    exact hρ_cd.mul ha_cd
  let F_k (k : Fin (finrank ℝ E)) (w : EuclideanSpace ℝ (Fin (finrank ℝ E))) : ℝ :=
    ∑ l, coeff k l w * fderiv ℝ uc w (EuclideanSpace.single l 1)
  have hFk_eq : ∀ k, ∀ w ∈ Ω,
      chartVolumeDensity (I := I) p (ψ w) *
        (trivializationAt E (TangentSpace I) p).localFrameCoeff I (Module.finBasis ℝ E) k
          (ψ w) (mgradient I u (ψ w)) = F_k k w := fun k w hw ↦ by
    rw [mgradient_def, rieszDual_eq_sum_chartLocalFrame (I := I) p (hsrc w hw), map_sum]
    have hsum : (∑ i, (trivializationAt E (TangentSpace I) p).localFrameCoeff I
        (Module.finBasis ℝ E) k (ψ w) (((a w *ᵥ fun l ↦ mvfderiv I u (ψ w)
          (chartLocalFrame (I := I) p l (ψ w))) i) •
            chartLocalFrame (I := I) p i (ψ w))) =
        (a w *ᵥ fun l ↦ mvfderiv I u (ψ w) (chartLocalFrame (I := I) p l (ψ w))) k := by
      have ht (i : _) : (trivializationAt E (TangentSpace I) p).localFrameCoeff I
          (Module.finBasis ℝ E) k (ψ w) (((a w *ᵥ fun l ↦ mvfderiv I u (ψ w)
            (chartLocalFrame (I := I) p l (ψ w))) i) • chartLocalFrame (I := I) p i (ψ w)) =
          if k = i then (a w *ᵥ fun l ↦ mvfderiv I u (ψ w)
            (chartLocalFrame (I := I) p l (ψ w))) i else 0 := by
        rw [map_smul, smul_eq_mul, chartLocalFrame_def (I := I) p,
          localFrameCoeff_localFrame (Module.finBasis ℝ E) (hbase w hw) k i]
        split_ifs <;> simp
      simp_rw [ht]; simp
    rw [hsum, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [hdir w hw l, ← mul_assoc]
  have hterm (k : Fin (finrank ℝ E)) :
      mvfderiv I (fun q ↦ chartVolumeDensity (I := I) p q *
        (trivializationAt E (TangentSpace I) p).localFrameCoeff I (Module.finBasis ℝ E) k q
          (mgradient I u q)) (ψ z) (chartLocalFrame (I := I) p k (ψ z)) =
      ∑ l, (fderiv ℝ (coeff k l) z (EuclideanSpace.single k 1) *
          fderiv ℝ uc z (EuclideanSpace.single l 1) +
        coeff k l z * fderiv ℝ (fderiv ℝ uc) z
          (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)) := by
    rw [hdir z hz k]
    have hev : (fun q ↦ chartVolumeDensity (I := I) p q *
        (trivializationAt E (TangentSpace I) p).localFrameCoeff I (Module.finBasis ℝ E) k q
          (mgradient I u q)) ∘ ψ =ᶠ[𝓝 z] F_k k :=
      Filter.eventuallyEq_iff_exists_mem.2 ⟨Ω, hΩ_open.mem_nhds hz, fun w hw ↦ hFk_eq k w hw⟩
    rw [hev.fderiv_eq]
    have hfd : HasFDerivAt (F_k k)
        (∑ l, ((coeff k l z) • ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l 1)).comp
          (fderiv ℝ (fderiv ℝ uc) z)) +
        (fderiv ℝ uc z (EuclideanSpace.single l 1)) • fderiv ℝ (coeff k l) z)) z :=
      HasFDerivAt.fun_sum fun l _ ↦ by
        have h1 : HasFDerivAt (coeff k l) (fderiv ℝ (coeff k l) z) z :=
          (((hcoeff_cd k l).contDiffAt (hΩ_open.mem_nhds hz)).differentiableAt
            (by simp)).hasFDerivAt
        have h2 : HasFDerivAt (fun w ↦ fderiv ℝ uc w (EuclideanSpace.single l 1))
            ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l 1)).comp
              (fderiv ℝ (fderiv ℝ uc) z)) z :=
          ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l 1) :
            (EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] ℝ) →L[ℝ] ℝ).hasFDerivAt
            (x := fderiv ℝ uc z)).comp z huc_d2.hasFDerivAt
        exact h1.mul h2
    rw [hfd.fderiv, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]; ring
  have hlap : laplaceBeltrami I u (ψ z) = (ρ z)⁻¹ *
      ∑ k, ∑ l, (fderiv ℝ (coeff k l) z (EuclideanSpace.single k 1) *
          fderiv ℝ uc z (EuclideanSpace.single l 1) +
        coeff k l z * fderiv ℝ (fderiv ℝ uc) z
          (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)) := by
    rw [← inv_mul_cancel_left₀ hρ_pos.ne' (laplaceBeltrami I u (ψ z)), hdiv]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ hterm k
  rw [hlap]
  simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  rw [add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      dsimp only [coeff]; rw [← mul_assoc, inv_mul_cancel_left₀ hρ_pos.ne']
  · dsimp only [drift]
    rw [map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [coeff]; ring

omit [T2Space M] in
/-- Joint continuity on `[a, b] × Ω` of the coordinate principal matrix `g(t)^{kl}` and drift
vector of `laplaceBeltrami` in a fixed chart around `p`. -/
theorem continuousOn_chartEuc_laplace_coeffs {a b : ℝ} (hab : a < b)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (Icc a b ×ˢ Set.univ))
    (p : M) :
    let Ω : Set (EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
      (chartEucEquiv E).symm ⁻¹' (extChartAt I p).target
    let ψ : EuclideanSpace ℝ (Fin (finrank ℝ E)) → M :=
      (extChartAt I p).symm ∘ (chartEucEquiv E).symm
    let A_mat : ℝ → EuclideanSpace ℝ (Fin (finrank ℝ E)) →
        Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ := fun t w ↦
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      chartInvGramMatrix (I := I) p (ψ w)
    let B_vec : ℝ → EuclideanSpace ℝ (Fin (finrank ℝ E)) →
        EuclideanSpace ℝ (Fin (finrank ℝ E)) := fun t w ↦
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      ∑ l, ((chartVolumeDensity (I := I) p (ψ w))⁻¹ * ∑ k,
        fderiv ℝ (fun ζ ↦ chartVolumeDensity (I := I) p (ψ ζ) *
          chartInvGramMatrix (I := I) p (ψ ζ) k l) w (EuclideanSpace.single k 1)) •
        EuclideanSpace.single l 1
    (∀ k l, ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E)) ↦
      A_mat q.1 q.2 k l) (Icc a b ×ˢ Ω)) ∧
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E)) ↦
      B_vec q.1 q.2) (Icc a b ×ˢ Ω) ∧
    ∀ t ∈ Icc a b, ∀ w ∈ Ω, (A_mat t w).PosDef := by
  intro Ω ψ A_mat B_vec
  classical
  have hΩ_open : IsOpen Ω := isOpen_chartEuc_preimage p
  have hψ_sm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) I ∞ ψ Ω :=
    contMDiffOn_chartEuc_symm p
  have hsrc : ∀ w ∈ Ω, ψ w ∈ (chartAt H p).source := fun w hw ↦ by
    rw [← extChartAt_source (I := I)]; exact (extChartAt I p).map_target hw
  have hbase : ∀ w ∈ Ω, ψ w ∈ (trivializationAt E (TangentSpace I) p).baseSet := fun w hw ↦ by
    simpa only [TangentBundle.trivializationAt_baseSet] using hsrc w hw
  have hG_sm : ∀ i j : Fin (finrank ℝ E),
      ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E)) ↦
        (g q.1).inner (ψ q.2) (chartLocalFrame (I := I) p i (ψ q.2))
          (chartLocalFrame (I := I) p j (ψ q.2))) (Icc a b ×ˢ Ω) := fun i j ↦ by
    let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
    have hfr (m : Fin (finrank ℝ E)) :
        ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
          (fun q : ℝ × M ↦ TotalSpace.mk' E q.2 (chartLocalFrame (I := I) p m q.2))
          (Icc a b ×ˢ (chartAt H p).source) :=
      (contMDiffOn_chartLocalFrame (I := I) (n := ∞) p m).comp contMDiffOn_snd
        fun q hq ↦ by simpa only [mem_preimage, TangentBundle.trivializationAt_baseSet] using hq.2
    have hg' := (hg.mono (prod_mono Subset.rfl (subset_univ _))).clm_bundle_apply₂
      (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) (hfr i) (hfr j)
    have hmn : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
        (fun q : ℝ × M ↦ (g q.1).inner q.2
          (chartLocalFrame (I := I) p i q.2) (chartLocalFrame (I := I) p j q.2))
        (Icc a b ×ˢ (chartAt H p).source) :=
      fun q hq ↦ (contMDiffWithinAt_totalSpace_iff.mp (hg' q hq)).2
    have hpair : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E))) (𝓘(ℝ).prod I) ∞
        (fun q : ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E)) ↦ (q.1, ψ q.2)) (Icc a b ×ˢ Ω) :=
      contDiff_fst.contMDiff.contMDiffOn.prodMk
        (hψ_sm.comp contDiff_snd.contMDiff.contMDiffOn
          fun (q : ℝ × _) (hq : q ∈ Icc a b ×ˢ Ω) ↦ hq.2)
    rw [← contMDiffOn_iff_contDiffOn]
    exact hmn.comp hpair fun q hq ↦ ⟨hq.1, hsrc q.2 hq.2⟩
  let G_mat (q : ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E))) :
      Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ :=
    Matrix.of fun i j ↦ (g q.1).inner (ψ q.2)
      (chartLocalFrame (I := I) p i (ψ q.2)) (chartLocalFrame (I := I) p j (ψ q.2))
  have hG_eq (t : ℝ) (w : EuclideanSpace ℝ (Fin (finrank ℝ E))) :
      G_mat (t, w) = (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(g t).toRiemannianMetric⟩; chartGramMatrix (I := I) p (ψ w)) := by
    ext i j; simp [G_mat, chartGramMatrix_apply]; rfl
  have hdet_pos : ∀ q ∈ Icc a b ×ˢ Ω, 0 < (G_mat q).det := fun q hq ↦ by
    rw [hG_eq]
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g q.1).toRiemannianMetric⟩
    exact chartGramMatrix_det_pos p (hbase q.2 hq.2)
  have hdet_sm : ContDiffOn ℝ ∞ (fun q ↦ (G_mat q).det) (Icc a b ×ˢ Ω) := by
    simp_rw [Matrix.det_apply]
    refine ContDiffOn.sum fun σ _ ↦ ContDiffOn.const_smul _ ?_
    have hprod : ∀ s' : Finset (Fin (finrank ℝ E)),
        ContDiffOn ℝ ∞ (fun q ↦ ∏ i ∈ s', G_mat q (σ i) i) (Icc a b ×ˢ Ω) := fun s' ↦ by
      induction s' using Finset.induction_on with
      | empty => simpa using contDiffOn_const
      | insert i₀ s' hi₀ ih =>
        have hstep : (fun q ↦ ∏ i ∈ insert i₀ s', G_mat q (σ i) i) =
            fun q ↦ G_mat q (σ i₀) i₀ * ∏ i ∈ s', G_mat q (σ i) i :=
          funext fun _ ↦ Finset.prod_insert hi₀
        rw [hstep]
        exact (hG_sm (σ i₀) i₀).mul ih
    exact hprod Finset.univ
  have hadj_sm (k l : Fin (finrank ℝ E)) :
      ContDiffOn ℝ ∞ (fun q ↦ (G_mat q).adjugate k l) (Icc a b ×ˢ Ω) := by
    simp_rw [Matrix.adjugate_apply, Matrix.det_apply]
    refine ContDiffOn.sum fun σ _ ↦ ContDiffOn.const_smul _ ?_
    have hprod : ∀ s' : Finset (Fin (finrank ℝ E)),
        ContDiffOn ℝ ∞ (fun q ↦ ∏ i ∈ s', (G_mat q).updateRow l (Pi.single k 1) (σ i) i)
          (Icc a b ×ˢ Ω) := fun s' ↦ by
      induction s' using Finset.induction_on with
      | empty => simpa using contDiffOn_const
      | insert i₀ s' hi₀ ih =>
        by_cases hσ : σ i₀ = l
        · have heq : (fun q ↦ ∏ i ∈ insert i₀ s',
              (G_mat q).updateRow l (Pi.single k 1) (σ i) i) =
              fun q ↦ (Pi.single k (1 : ℝ) : Fin (finrank ℝ E) → ℝ) i₀ *
                ∏ i ∈ s', (G_mat q).updateRow l (Pi.single k 1) (σ i) i := funext fun q ↦ by
            rw [Finset.prod_insert hi₀, Matrix.updateRow_apply,
              ite_eq_left_iff.mpr (fun h ↦ (h hσ).elim)]
          rw [heq]; exact (contDiffOn_const (c := (Pi.single k (1 : ℝ) :
            Fin (finrank ℝ E) → ℝ) i₀)).mul ih
        · have heq : (fun q ↦ ∏ i ∈ insert i₀ s',
              (G_mat q).updateRow l (Pi.single k 1) (σ i) i) =
              fun q ↦ G_mat q (σ i₀) i₀ *
                ∏ i ∈ s', (G_mat q).updateRow l (Pi.single k 1) (σ i) i := funext fun q ↦ by
            rw [Finset.prod_insert hi₀, Matrix.updateRow_apply,
              ite_eq_right_iff.mpr (fun h ↦ (hσ h).elim)]
          rw [heq]; exact (hG_sm (σ i₀) i₀).mul ih
    exact hprod Finset.univ
  have hinv_sm (k l : Fin (finrank ℝ E)) :
      ContDiffOn ℝ ∞ (fun q ↦ A_mat q.1 q.2 k l) (Icc a b ×ˢ Ω) := by
    refine ((hdet_sm.inv fun q hq ↦ (hdet_pos q hq).ne').mul (hadj_sm k l)).congr fun q _ ↦ ?_
    dsimp only [A_mat]
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g q.1).toRiemannianMetric⟩
    rw [chartInvGramMatrix_def, ← hG_eq q.1 q.2, Matrix.inv_def]
    simp [Ring.inverse_eq_inv]
  have hρ_sm : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E)) ↦
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g q.1).toRiemannianMetric⟩
      chartVolumeDensity (I := I) p (ψ q.2)) (Icc a b ×ˢ Ω) :=
    (hdet_sm.sqrt fun q hq ↦ (hdet_pos q hq).ne').congr fun q _ ↦ by
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g q.1).toRiemannianMetric⟩
      rw [chartVolumeDensity_def, ← hG_eq q.1 q.2]
  have hU_diff : UniqueDiffOn ℝ (Icc a b ×ˢ Ω) := (uniqueDiffOn_Icc hab).prod hΩ_open.uniqueDiffOn
  refine ⟨fun k l ↦ (hinv_sm k l).continuousOn, ?_, fun t _ w hw ↦ ?_⟩
  · refine continuousOn_finsetSum _ fun l _ ↦ ?_
    have hρ_inv_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E)) ↦
        (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g q.1).toRiemannianMetric⟩
        chartVolumeDensity (I := I) p (ψ q.2))⁻¹) (Icc a b ×ˢ Ω) :=
      hρ_sm.continuousOn.inv₀ fun q hq ↦ by
        let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g q.1).toRiemannianMetric⟩
        exact (chartVolumeDensity_pos p (hbase q.2 hq.2)).ne'
    refine (hρ_inv_cont.mul (continuousOn_finsetSum _ fun k _ ↦ ?_)).smul continuousOn_const
    let Φ_kl : ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ := fun q ↦
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g q.1).toRiemannianMetric⟩
       chartVolumeDensity (I := I) p (ψ q.2)) * A_mat q.1 q.2 k l
    have hΦ_sm : ContDiffOn ℝ 1 Φ_kl (Icc a b ×ˢ Ω) :=
      (hρ_sm.mul (hinv_sm k l)).of_le (by simp)
    have hfd_cont := hΦ_sm.continuousOn_fderivWithin hU_diff le_rfl
    let inr_k : EuclideanSpace ℝ (Fin (finrank ℝ E)) := EuclideanSpace.single k 1
    refine ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), inr_k)).continuous.comp_continuousOn
      hfd_cont).congr fun q hq ↦ ?_
    have hslice : HasFDerivAt (fun ζ ↦ Φ_kl (q.1, ζ))
        ((fderivWithin ℝ Φ_kl (Icc a b ×ˢ Ω) q).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin (finrank ℝ E))))) q.2 := by
      have hinr : HasFDerivWithinAt
          (fun ζ : EuclideanSpace ℝ (Fin (finrank ℝ E)) ↦ (q.1, ζ))
          (ContinuousLinearMap.inr ℝ ℝ _) Ω q.2 :=
        (hasFDerivAt_prodMk_right q.1 q.2).hasFDerivWithinAt
      have hcomp := (hΦ_sm.differentiableOn one_ne_zero q hq).hasFDerivWithinAt.comp q.2 hinr
        fun ζ hζ ↦ (⟨hq.1, hζ⟩ : (q.1, ζ) ∈ Icc a b ×ˢ Ω)
      exact hcomp.hasFDerivAt (hΩ_open.mem_nhds hq.2)
    have hgoal : (fderiv ℝ (fun ζ ↦
        (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g q.1).toRiemannianMetric⟩
         chartVolumeDensity (I := I) p (ψ ζ) * chartInvGramMatrix (I := I) p (ψ ζ) k l)) q.2)
          (EuclideanSpace.single k 1) =
        (fderivWithin ℝ Φ_kl (Icc a b ×ˢ Ω) q) (0, inr_k) := by
      have hsub := congrArg (fun L : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] ℝ ↦
          L (EuclideanSpace.single k 1)) hslice.fderiv
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        inr_k] using hsub
    exact hgoal
  · dsimp only [A_mat]
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    rw [chartInvGramMatrix_def]
    exact (posDef_chartGramMatrix (I := I) p (hbase w hw)).inv

omit [I.Boundaryless] [T2Space M] in
/-- Uniform ellipticity constant for `α(t, x) • g(t)⁻¹` on a compact parabolic cylinder in a
chart. -/
lemma exists_ellipticity_on_chart_cyl
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b : ℝ} {α : ℝ → M → ℝ}
    (hα_pos : ∀ t ∈ Icc a b, ∀ x : M, 0 < α t x)
    (p : M) (y₀ : EuclideanSpace ℝ (Fin (finrank ℝ E))) (R : ℝ) (hR : 0 < R)
    (hcb_tgt : ∀ z ∈ closedBall y₀ R, (chartEucEquiv E).symm z ∈ (extChartAt I p).target)
    {t₁ t₂ : ℝ} (hat₁ : a ≤ t₁) (ht₁₂ : t₁ < t₂) (ht₂b : t₂ ≤ b)
    (hα_c : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E)) ↦
      α q.1 ((extChartAt I p).symm ((chartEucEquiv E).symm q.2))) (Icc t₁ t₂ ×ˢ closedBall y₀ R))
    (hA_cont : ∀ k l : Fin (finrank ℝ E), ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E)) ↦
        let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g q.1).toRiemannianMetric⟩
        chartInvGramMatrix (I := I) p ((extChartAt I p).symm ((chartEucEquiv E).symm q.2)) k l)
      (Icc a b ×ˢ ((chartEucEquiv E).symm ⁻¹' (extChartAt I p).target)))
    (hA_posDef : ∀ t ∈ Icc a b, ∀ w ∈ (chartEucEquiv E).symm ⁻¹' (extChartAt I p).target,
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
       chartInvGramMatrix (I := I) p ((extChartAt I p).symm ((chartEucEquiv E).symm w))).PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ q ∈ Icc t₁ t₂ ×ˢ closedBall y₀ R,
      ∀ ξ : EuclideanSpace ℝ (Fin (finrank ℝ E)),
        let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g q.1).toRiemannianMetric⟩
        lam * ‖ξ‖ ^ 2 ≤ (α q.1 ((extChartAt I p).symm ((chartEucEquiv E).symm q.2)) •
          chartInvGramMatrix (I := I) p ((extChartAt I p).symm
            ((chartEucEquiv E).symm q.2))).toQuadraticForm' ξ := by
  let ψ : EuclideanSpace ℝ (Fin (finrank ℝ E)) → M :=
    (extChartAt I p).symm ∘ (chartEucEquiv E).symm
  let Ω : Set (EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
    (chartEucEquiv E).symm ⁻¹' (extChartAt I p).target
  let K_cyl : Set (ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E))) := Icc t₁ t₂ ×ˢ closedBall y₀ R
  have hK_comp : IsCompact K_cyl := isCompact_Icc.prod (isCompact_closedBall y₀ R)
  have hK_ne : K_cyl.Nonempty := ⟨(t₁, y₀), left_mem_Icc.mpr ht₁₂.le, mem_closedBall_self hR.le⟩
  have hIcc_sub : Icc t₁ t₂ ⊆ Icc a b := Icc_subset_Icc hat₁ ht₂b
  have hK_sub : K_cyl ⊆ Icc a b ×ˢ Ω := prod_mono hIcc_sub hcb_tgt
  let a_euc (t : ℝ) (z : EuclideanSpace ℝ (Fin (finrank ℝ E))) :
      Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ :=
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    α t (ψ z) • chartInvGramMatrix (I := I) p (ψ z)
  have ha_cont_K (k l : Fin (finrank ℝ E)) :
      ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E)) ↦ a_euc q.1 q.2 k l) K_cyl :=
    hα_c.mul ((hA_cont k l).mono hK_sub)
  by_cases hdim0 : Nonempty (Fin (finrank ℝ E))
  · let Sph := sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) 1
    have hSph_ne : Sph.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    let q_fn (r : (ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E))) ×
        EuclideanSpace ℝ (Fin (finrank ℝ E))) : ℝ :=
      (a_euc r.1.1 r.1.2).toQuadraticForm' r.2
    have hq_cont : ContinuousOn q_fn (K_cyl ×ˢ Sph) := by
      have heq : q_fn = fun r ↦ ∑ i, ∑ j, r.2 i * (a_euc r.1.1 r.1.2 i j * r.2 j) := by
        funext r; simp only [q_fn, Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec,
          Finset.mul_sum]
      rw [heq]
      refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
      have hc_coord (m : _) : ContinuousOn (fun r : (ℝ × _) × EuclideanSpace ℝ _ ↦ r.2 m)
          (K_cyl ×ˢ Sph) := ((EuclideanSpace.proj m).continuous.comp continuous_snd).continuousOn
      exact (hc_coord i).mul (((ha_cont_K i j).comp continuousOn_fst
        fun (r : (ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E))) ×
          EuclideanSpace ℝ (Fin (finrank ℝ E))) (hr : r ∈ K_cyl ×ˢ Sph) ↦ hr.1).mul
        (hc_coord j))
    obtain ⟨⟨q₀, ξ₀⟩, hmem₀, hmin₀⟩ :=
      (hK_comp.prod (isCompact_sphere 0 1)).exists_isMinOn (hK_ne.prod hSph_ne) hq_cont
    have hξ₀_ne : (WithLp.ofLp ξ₀ : Fin (finrank ℝ E) → ℝ) ≠ 0 := fun h0 ↦ by
      have hnorm : ‖ξ₀‖ = 1 := by simpa [Sph] using hmem₀.2
      have h0' : ξ₀ = 0 := (WithLp.ofLp_injective 2) h0
      rw [h0', norm_zero] at hnorm; exact zero_ne_one hnorm
    have hpd : 0 < star (WithLp.ofLp ξ₀) ⬝ᵥ
        ((let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g q₀.1).toRiemannianMetric⟩
          chartInvGramMatrix (I := I) p (ψ q₀.2)) *ᵥ WithLp.ofLp ξ₀) :=
      (Matrix.posDef_iff_dotProduct_mulVec.mp
        (hA_posDef q₀.1 (hIcc_sub hmem₀.1.1) q₀.2 (hcb_tgt q₀.2 hmem₀.1.2))).2 hξ₀_ne
    have hpos₀ : 0 < q_fn (q₀, ξ₀) := by
      dsimp only [q_fn, a_euc]
      rw [Matrix.toQuadraticForm'_apply, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_pos (hα_pos q₀.1 (hIcc_sub hmem₀.1.1) (ψ q₀.2))
        (by simpa only [star_trivial] using hpd)
    refine ⟨q_fn (q₀, ξ₀), hpos₀, fun q hq ξ ↦ ?_⟩
    by_cases hξ : ξ = 0
    · subst hξ; simp
    · have hn_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      let ξ_u := ‖ξ‖⁻¹ • ξ
      have hξ_mem : ξ_u ∈ Sph := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hn_pos.ne']
      have hle : q_fn (q₀, ξ₀) ≤ q_fn (q, ξ_u) := hmin₀ ⟨hq, hξ_mem⟩
      have hscale : (a_euc q.1 q.2).toQuadraticForm' ξ = ‖ξ‖ ^ 2 * q_fn (q, ξ_u) := by
        have hξ_eq : ξ = ‖ξ‖ • ξ_u := by
          dsimp [ξ_u]; rw [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
        conv_lhs => rw [hξ_eq]
        dsimp [q_fn]
        rw [Matrix.toQuadraticForm'_apply, Matrix.toQuadraticForm'_apply, WithLp.ofLp_smul,
          Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        ring
      have hle2 : q_fn (q₀, ξ₀) * ‖ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 * q_fn (q, ξ_u) := by
        nlinarith [sq_nonneg ‖ξ‖]
      change q_fn (q₀, ξ₀) * ‖ξ‖ ^ 2 ≤ (a_euc q.1 q.2).toQuadraticForm' ξ
      rw [hscale]; exact hle2
  · rw [not_nonempty_iff] at hdim0
    exact ⟨1, zero_lt_one, fun q _ ξ ↦ by
      have hξ0 : ξ = 0 := Subsingleton.elim _ _
      subst hξ0; simp⟩

omit [I.Boundaryless] [T2Space M] in
/-- Uniform coordinate-drift bound for a `g(t)`-bounded vector field family `X` on a compact
parabolic cylinder in a chart. -/
lemma exists_X_coord_bound_on_chart_cyl
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b : ℝ}
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (Icc a b ×ˢ Set.univ))
    {X : (t : ℝ) → (x : M) → TangentSpace I x} {C_X : ℝ}
    (hCX : ∀ t ∈ Ioc a b, ∀ x : M, (g t).inner x (X t x) (X t x) ≤ C_X ^ 2)
    (p : M) (y₀ : EuclideanSpace ℝ (Fin (finrank ℝ E))) (R : ℝ) (hR : 0 < R)
    (hcb_tgt : ∀ z ∈ closedBall y₀ R, (chartEucEquiv E).symm z ∈ (extChartAt I p).target)
    {t₁ t₂ : ℝ} (hat₁ : a ≤ t₁) (ht₁₂ : t₁ < t₂) (ht₂b : t₂ ≤ b)
    (hA_cont : ∀ k l : Fin (finrank ℝ E), ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E)) ↦
        let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g q.1).toRiemannianMetric⟩
        chartInvGramMatrix (I := I) p ((extChartAt I p).symm ((chartEucEquiv E).symm q.2)) k l)
      (Icc a b ×ˢ ((chartEucEquiv E).symm ⁻¹' (extChartAt I p).target))) :
    ∃ M_X : ℝ, ∀ t ∈ Ioc t₁ t₂, ∀ z ∈ closedBall y₀ R,
      ‖∑ k, ((trivializationAt E (TangentSpace I) p).localFrameCoeff I (Module.finBasis ℝ E) k
        ((extChartAt I p).symm ((chartEucEquiv E).symm z))
        (X t ((extChartAt I p).symm ((chartEucEquiv E).symm z)))) •
        EuclideanSpace.single k (1 : ℝ)‖ ≤ M_X := by
  let ψ : EuclideanSpace ℝ (Fin (finrank ℝ E)) → M :=
    (extChartAt I p).symm ∘ (chartEucEquiv E).symm
  let Ω : Set (EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
    (chartEucEquiv E).symm ⁻¹' (extChartAt I p).target
  let K_cyl : Set (ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E))) := Icc t₁ t₂ ×ˢ closedBall y₀ R
  have hK_comp : IsCompact K_cyl := isCompact_Icc.prod (isCompact_closedBall y₀ R)
  have hK_ne : K_cyl.Nonempty := ⟨(t₁, y₀), left_mem_Icc.mpr ht₁₂.le, mem_closedBall_self hR.le⟩
  have hIcc_sub : Icc t₁ t₂ ⊆ Icc a b := Icc_subset_Icc hat₁ ht₂b
  have hIoc_sub : Ioc t₁ t₂ ⊆ Ioc a b :=
    fun t ht' ↦ ⟨lt_of_le_of_lt hat₁ ht'.1, le_trans ht'.2 ht₂b⟩
  have hK_sub : K_cyl ⊆ Icc a b ×ˢ Ω := prod_mono hIcc_sub hcb_tgt
  have hψ_sm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) I ∞ ψ Ω :=
    contMDiffOn_chartEuc_symm p
  have hA_max : ∀ k i : Fin (finrank ℝ E), ∃ M_ki : ℝ, 0 ≤ M_ki ∧
      ∀ q ∈ K_cyl, |let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(g q.1).toRiemannianMetric⟩; chartInvGramMatrix (I := I) p (ψ q.2) k i| ≤ M_ki := by
    intro k i
    obtain ⟨qm, _, hqm⟩ := hK_comp.exists_isMaxOn hK_ne (((hA_cont k i).mono hK_sub).abs)
    exact ⟨|let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(g qm.1).toRiemannianMetric⟩; chartInvGramMatrix (I := I) p (ψ qm.2) k i|,
      abs_nonneg _, fun q hq ↦ hqm hq⟩
  choose M_A hMA_nn hMA using hA_max
  have hGii_max : ∀ i : Fin (finrank ℝ E), ∃ M_i : ℝ, 0 ≤ M_i ∧
      ∀ q ∈ K_cyl, (g q.1).inner (ψ q.2)
        (chartLocalFrame (I := I) p i (ψ q.2))
        (chartLocalFrame (I := I) p i (ψ q.2)) ≤ M_i ^ 2 := fun i ↦ by
    let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
    have hfr : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × M ↦ TotalSpace.mk' E q.2 (chartLocalFrame (I := I) p i q.2))
        (Icc a b ×ˢ (chartAt H p).source) :=
      (contMDiffOn_chartLocalFrame (I := I) (n := ∞) p i).comp contMDiffOn_snd fun q hq ↦ by
        simpa only [mem_preimage, TangentBundle.trivializationAt_baseSet] using hq.2
    have hg' := (hg.mono (prod_mono Subset.rfl (subset_univ _))).clm_bundle_apply₂
      (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hfr hfr
    have hmn : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
        (fun q : ℝ × M ↦ (g q.1).inner q.2
          (chartLocalFrame (I := I) p i q.2) (chartLocalFrame (I := I) p i q.2))
        (Icc a b ×ˢ (chartAt H p).source) :=
      fun q hq ↦ (contMDiffWithinAt_totalSpace_iff.mp (hg' q hq)).2
    have hpair : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E))) (𝓘(ℝ).prod I) ∞
        (fun q : ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E)) ↦ (q.1, ψ q.2)) K_cyl :=
      contDiff_fst.contMDiff.contMDiffOn.prodMk
        (hψ_sm.comp contDiff_snd.contMDiff.contMDiffOn
          fun (q : ℝ × _) (hq : q ∈ K_cyl) ↦ hcb_tgt _ hq.2)
    have hcont_i : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E)) ↦
        (g q.1).inner (ψ q.2) (chartLocalFrame (I := I) p i (ψ q.2))
          (chartLocalFrame (I := I) p i (ψ q.2))) K_cyl :=
      (hmn.comp hpair fun (q : ℝ × _) (hq : q ∈ K_cyl) ↦ ⟨hIcc_sub hq.1, by
        rw [← extChartAt_source (I := I)]
        exact (extChartAt I p).map_target (hcb_tgt _ hq.2)⟩).continuousOn
    obtain ⟨qm, _, hqm⟩ := hK_comp.exists_isMaxOn hK_ne hcont_i
    let v_m := max ((g qm.1).inner (ψ qm.2) (chartLocalFrame (I := I) p i (ψ qm.2))
      (chartLocalFrame (I := I) p i (ψ qm.2))) 0
    exact ⟨Real.sqrt v_m, Real.sqrt_nonneg _, fun q hq ↦ by
      rw [Real.sq_sqrt (le_max_right _ _)]
      exact le_trans (hqm hq) (le_max_left _ _)⟩
  choose M_G hMG_nn hMG using hGii_max
  refine ⟨∑ k : Fin (finrank ℝ E), ∑ i : Fin (finrank ℝ E), M_A k i * (|C_X| * M_G i),
    fun t ht' z hz ↦ ?_⟩
  have hqK : (t, z) ∈ K_cyl := ⟨⟨ht'.1.le, ht'.2⟩, hz⟩
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
  have hsrc_z : ψ z ∈ (chartAt H p).source := by
    rw [← extChartAt_source (I := I)]; exact (extChartAt I p).map_target (hcb_tgt z hz)
  have hbase_z : ψ z ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hsrc_z
  have hexp_X : X t (ψ z) = ∑ j,
      ((trivializationAt E (TangentSpace I) p).localFrameCoeff I (Module.finBasis ℝ E) j
        (ψ z) (X t (ψ z))) • chartLocalFrame (I := I) p j (ψ z) := by
    have hsum := ((trivializationAt E (TangentSpace I) p).basisAt (Module.finBasis ℝ E)
      hbase_z).sum_repr (X t (ψ z))
    refine hsum.symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [Bundle.Trivialization.localFrameCoeff_apply_of_mem_baseSet _ _ hbase_z,
      ← Bundle.Trivialization.localFrame_apply_of_mem_baseSet _ _ hbase_z, chartLocalFrame_def]
  have hgram_mul : chartGramMatrix (I := I) p (ψ z) *ᵥ
      (fun j ↦ (trivializationAt E (TangentSpace I) p).localFrameCoeff I (Module.finBasis ℝ E)
        j (ψ z) (X t (ψ z))) =
      fun i ↦ inner ℝ (X t (ψ z)) (chartLocalFrame (I := I) p i (ψ z)) := by
    ext i; simp only [Matrix.mulVec, dotProduct]
    conv_rhs => rw [hexp_X, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, chartGramMatrix_apply, real_inner_comm, mul_comm]
  have hcoeff_eq : (fun k ↦ (trivializationAt E (TangentSpace I) p).localFrameCoeff I
      (Module.finBasis ℝ E) k (ψ z) (X t (ψ z))) =
      chartInvGramMatrix (I := I) p (ψ z) *ᵥ
        fun i ↦ inner ℝ (X t (ψ z)) (chartLocalFrame (I := I) p i (ψ z)) := by
    rw [← hgram_mul, Matrix.mulVec_mulVec, chartInvGramMatrix_mul_chartGramMatrix p hsrc_z,
      Matrix.one_mulVec]
  have hX_norm : ‖X t (ψ z)‖ ≤ |C_X| := by
    have h1 : ‖X t (ψ z)‖ ^ 2 ≤ |C_X| ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sq_abs]; exact hCX t (hIoc_sub ht') (ψ z)
    nlinarith [norm_nonneg (X t (ψ z)), abs_nonneg C_X]
  calc ‖∑ k, ((trivializationAt E (TangentSpace I) p).localFrameCoeff I (Module.finBasis ℝ E) k
          (ψ z) (X t (ψ z))) • EuclideanSpace.single k (1 : ℝ)‖
      ≤ ∑ k, ‖((trivializationAt E (TangentSpace I) p).localFrameCoeff I (Module.finBasis ℝ E)
          k (ψ z) (X t (ψ z))) • EuclideanSpace.single k (1 : ℝ)‖ := norm_sum_le _ _
    _ = ∑ k, |(trivializationAt E (TangentSpace I) p).localFrameCoeff I (Module.finBasis ℝ E)
          k (ψ z) (X t (ψ z))| := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
    _ ≤ ∑ k, ∑ i, M_A k i * (|C_X| * M_G i) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hck := congrFun hcoeff_eq k
        dsimp only [Matrix.mulVec, dotProduct] at hck
        rw [hck]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [abs_mul]
        have hcs : |inner ℝ (X t (ψ z)) (chartLocalFrame (I := I) p i (ψ z))| ≤
            |C_X| * M_G i := by
          have h1 := abs_real_inner_le_norm (X t (ψ z)) (chartLocalFrame (I := I) p i (ψ z))
          have h2 : ‖chartLocalFrame (I := I) p i (ψ z)‖ ≤ M_G i := by
            have hsq : ‖chartLocalFrame (I := I) p i (ψ z)‖ ^ 2 ≤ M_G i ^ 2 := by
              rw [← real_inner_self_eq_norm_sq]; exact hMG i (t, z) hqK
            nlinarith [norm_nonneg (chartLocalFrame (I := I) p i (ψ z)), hMG_nn i]
          exact le_trans h1 (mul_le_mul hX_norm h2 (norm_nonneg _) (abs_nonneg _))
        exact mul_le_mul (hMA k i (t, z) hqK) hcs (abs_nonneg _) (hMA_nn k i)

end ChartEucOperators

end Manifold
