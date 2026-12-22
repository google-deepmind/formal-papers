/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import TauCeti.Analysis.PDE.Ellipticity.Regularity
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Basic
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.BoundaryData
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.BoundedDomain
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.CurvedBoundary
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.FlatBoundary
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Global
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Interval
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Line
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Morrey
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Scaled
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.ZeroOrder
import TauCeti.Analysis.PDE.Regularity.Smooth
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary.Chart
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Weak
import TauCeti.Geometry.Manifold.Riemannian.Harmonic
import TauCeti.Geometry.Manifold.Riemannian.Poincare
import TauCeti.Geometry.Manifold.Riemannian.Poisson
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Chart
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Parametric Poisson Equation on Closed Riemannian Manifolds

This module develops smooth uniqueness, existence, and smooth parameter dependence for the
zero-mean Poisson equation `Δ_g f = h` on compact connected boundaryless smooth Riemannian
manifolds `(M, g)` under standard Lean axioms.

## Main results

* `PaperLib.Manifold.eq_of_laplaceBeltrami_eq_of_integral_eq`: two `C²` functions with equal
  Laplace–Beltrami operator and equal Riemannian integral coincide everywhere.
* `PaperLib.Manifold.exists_unique_zeroMean_poisson_smooth`: for every smooth zero-mean function
  `h`, there exists a unique smooth zero-mean function `f` solving `Δ_g f = h`.
* `PaperLib.Manifold.exists_parametric_poisson_family`: for a smooth one-parameter family of
  zero-mean functions `h : ℝ → M → ℝ` on `[0, b]`, the unique zero-mean Poisson solutions `f t` are
  smooth in space, have jointly continuous squared gradient norm `(t, x) ↦ ‖∇ f_t(x)‖²` on
  `[0, b] × M`, and satisfy `d/dt ‖∇ f_t(x)‖² = 2 ⟪∇ f_t(x), ∇ ψ(x)⟫` on `(0, b)` whenever
  `Δ_g ψ = ∂_t h_t`.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer (2001).
* T. Aubin, *Some Nonlinear Problems in Riemannian Geometry*, Springer Monographs in Mathematics,
  Springer (1998).
* Jia-Yong Wu, Er-Min Wang, Yu Zheng, *First eigenvalue of the $p$-Laplace operator along the
  Ricci flow*, arXiv:0912.4775 (2010) (source licensed under CC BY 3.0).
-/

public noncomputable section

open Bundle FiberBundle Filter MeasureTheory Metric Riemannian.Tensor Set TauCeti
  TauCeti.Manifold TopologicalSpace Topology
open scoped ContDiff Distributions Gradient InnerProductSpace Manifold Matrix NNReal
  RealInnerProductSpace

namespace PaperLib.Manifold

private lemma natCast_le_infty (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.2 le_top

/-! ### Part 1: Uniqueness for the Poisson Equation -/

section Uniqueness

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Two `C²` functions on a compact connected boundaryless smooth Riemannian manifold with the same
Laplace–Beltrami operator and the same Riemannian integral are equal everywhere. -/
theorem eq_of_laplaceBeltrami_eq_of_integral_eq
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {u₁ u₂ : M → ℝ} (hu₁ : ContMDiff I 𝓘(ℝ) 2 u₁) (hu₂ : ContMDiff I 𝓘(ℝ) 2 u₂)
    (hΔ : ∀ x, laplaceBeltrami I u₁ x = laplaceBeltrami I u₂ x)
    (hint : ∫ x, u₁ x ∂riemannianVolume I M = ∫ x, u₂ x ∂riemannianVolume I M) (x : M) :
    u₁ x = u₂ x := by
  have hΔ_sub : ∀ y, laplaceBeltrami I (u₁ - u₂) y = 0 := fun y ↦ by
    rw [laplaceBeltrami_sub I hu₁ hu₂ y, hΔ y, sub_self]
  have hconst : ∀ y, u₁ y - u₂ y = u₁ x - u₂ x := fun y ↦
    TauCeti.Manifold.apply_eq_of_laplaceBeltrami_eq_zero (hu₁.sub hu₂) hΔ_sub y x
  have hint_sub : ∫ y, (u₁ y - u₂ y) ∂riemannianVolume I M = 0 := by
    rw [integral_sub
        (hu₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hu₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      hint, sub_self]
  have hvol_pos : 0 < (riemannianVolume I M).real univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos _ ⟨x, mem_univ x⟩).ne' (measure_ne_top _ _)
  have hmul : (riemannianVolume I M).real univ * (u₁ x - u₂ x) = 0 := by
    simpa [hconst, smul_eq_mul] using hint_sub
  exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_left hvol_pos.ne')

end Uniqueness

/-! ### Part 2: Coordinate Divergence-Form Bridge -/

section ChartBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Continuous linear equivalence `E ≃L[ℝ] EuclideanSpace ℝ (Fin d)` built from `Module.finBasis`
and `hd : Module.finrank ℝ E = d`. -/
private def basisEquivEuclid {d : ℕ} (hd : Module.finrank ℝ E = d) :
    E ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ((Module.finBasis ℝ E).equiv (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (finCongr hd)).toContinuousLinearEquiv

private lemma basisEquivEuclid_symm_single {d : ℕ} (hd : Module.finrank ℝ E = d) (i : Fin d) :
    (basisEquivEuclid hd).symm (EuclideanSpace.single i (1 : ℝ)) =
      Module.finBasis ℝ E ((finCongr hd).symm i) := by
  have h : basisEquivEuclid hd (Module.finBasis ℝ E ((finCongr hd).symm i)) =
      EuclideanSpace.single i (1 : ℝ) := by
    simp [basisEquivEuclid, EuclideanSpace.basisFun_apply]
  simpa only [h] using
    (basisEquivEuclid hd).symm_apply_apply (Module.finBasis ℝ E ((finCongr hd).symm i))

private lemma map_volume_basisEquivEuclid_symm [MeasurableSpace E] [BorelSpace E]
    {d : ℕ} (hd : Module.finrank ℝ E = d) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).map (basisEquivEuclid hd).symm =
      (Module.finBasis ℝ E).addHaar := by
  rw [← (EuclideanSpace.basisFun (Fin d) ℝ).addHaar_eq_volume,
    Module.Basis.map_addHaar _ (basisEquivEuclid hd).symm]
  have hreindex : ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.map
      (basisEquivEuclid hd).symm.toLinearEquiv) =
      (Module.finBasis ℝ E).reindex (finCongr hd) := by
    ext i; simp [basisEquivEuclid_symm_single]
  rw [hreindex]
  exact Module.Basis.addHaar_reindex (Module.finBasis ℝ E) (finCongr hd)

/-- A continuous field of positive-definite real symmetric matrices on a compact set `K` is
uniformly elliptic on `K`. -/
private lemma exists_uniformlyEllipticOn_of_continuousOn_posDef {X ι : Type*} [TopologicalSpace X]
    [Fintype ι] [DecidableEq ι] {K : Set X} (hK : IsCompact K)
    {a : X → Matrix ι ι ℝ} (ha : ContinuousOn a K) (hpos : ∀ x ∈ K, (a x).PosDef) :
    ∃ lam Lam : ℝ, TauCeti.PDE.UniformlyEllipticOn K a lam Lam := by
  by_cases hKempty : K = ∅
  · subst hKempty
    exact ⟨1, 1, TauCeti.PDE.uniformlyEllipticOn_iff.2 ⟨zero_lt_one, le_rfl, fun _ h ↦ h.elim⟩⟩
  by_cases hι : IsEmpty ι
  · exact ⟨1, 1, TauCeti.PDE.uniformlyEllipticOn_iff.2 ⟨zero_lt_one, le_rfl, fun _ _ ↦
      ⟨fun ξ ↦ by simp [Subsingleton.elim ξ 0], fun _ ξ ↦ by simp [Subsingleton.elim ξ 0]⟩⟩⟩
  have hneK : K.Nonempty := Set.ne_empty_iff_nonempty.1 hKempty
  obtain ⟨i₀⟩ := not_isEmpty_iff.1 hι
  have hS_ne : (sphere (0 : EuclideanSpace ℝ ι) 1).Nonempty := ⟨EuclideanSpace.single i₀ 1, by simp⟩
  have hS_comp : IsCompact (sphere (0 : EuclideanSpace ℝ ι) 1) := isCompact_sphere 0 1
  let q : X × EuclideanSpace ℝ ι → ℝ := fun p ↦ (a p.1).toQuadraticForm' p.2
  have hq_cont : ContinuousOn q (K ×ˢ sphere (0 : EuclideanSpace ℝ ι) 1) := by
    have hq_eq : q = fun p ↦ ∑ i, ∑ j, p.2 i * (a p.1 i j * p.2 j) := by
      ext ⟨x, ξ⟩; simp [q, Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hq_eq]
    refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
      ((EuclideanSpace.proj i).continuous.comp continuous_snd).continuousOn.mul
        (((continuous_apply_apply i j).comp_continuousOn
          (ha.comp continuousOn_fst mapsTo_fst_prod)).mul
          ((EuclideanSpace.proj j).continuous.comp continuous_snd).continuousOn)
  obtain ⟨pmin, hpmin_mem, hpmin⟩ := (hK.prod hS_comp).exists_isMinOn (hneK.prod hS_ne) hq_cont
  have hlam_pos : 0 < q pmin := by
    have hne0 : (pmin.2 : ι → ℝ) ≠ 0 := fun h0 ↦ by
      have h1 : ‖pmin.2‖ = 1 := by simpa using hpmin_mem.2
      rw [show pmin.2 = 0 by ext i; exact congrFun h0 i, norm_zero] at h1; norm_num at h1
    simpa [q, Matrix.toQuadraticForm'_apply, star_trivial] using
      (hpos pmin.1 hpmin_mem.1).dotProduct_mulVec_pos hne0
  let b : X × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ := fun p ↦ |p.2.1 ⬝ᵥ (a p.1 *ᵥ p.2.2)|
  have hb_cont : ContinuousOn b
      (K ×ˢ (sphere (0 : EuclideanSpace ℝ ι) 1 ×ˢ sphere (0 : EuclideanSpace ℝ ι) 1)) := by
    have hb_eq : b = fun p ↦ |∑ i, ∑ j, p.2.1 i * (a p.1 i j * p.2.2 j)| := by
      ext ⟨x, η, ξ⟩; simp [b, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hb_eq]
    refine ContinuousOn.abs (continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
      ((EuclideanSpace.proj i).continuous.comp
        (continuous_fst.comp continuous_snd)).continuousOn.mul
        (((continuous_apply_apply i j).comp_continuousOn
          (ha.comp continuousOn_fst mapsTo_fst_prod)).mul
          ((EuclideanSpace.proj j).continuous.comp
            (continuous_snd.comp continuous_snd)).continuousOn))
  obtain ⟨pmax, _, hpmax⟩ :=
    (hK.prod (hS_comp.prod hS_comp)).exists_isMaxOn (hneK.prod (hS_ne.prod hS_ne)) hb_cont
  refine ⟨q pmin, max (q pmin) (b pmax), TauCeti.PDE.uniformlyEllipticOn_iff.2
    ⟨hlam_pos, le_max_left _ _, fun x hx ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩⟩
  · by_cases hξ : ξ = 0
    · simp [hξ]
    · have hnorm : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
      have hmin : q pmin ≤ q (x, ‖ξ‖⁻¹ • ξ) :=
        hpmin ⟨hx, by simp [norm_smul, inv_mul_cancel₀ hnorm.ne']⟩
      have hscale : q (x, ‖ξ‖⁻¹ • ξ) = (‖ξ‖ ^ 2)⁻¹ * (a x).toQuadraticForm' ξ := by
        simp [q, Matrix.toQuadraticForm'_apply, Matrix.mulVec_smul, dotProduct_smul,
          smul_dotProduct, smul_eq_mul]; ring
      rw [hscale, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hnorm)] at hmin; exact hmin
  · by_cases hη : η = 0
    · simp [hη]
    · by_cases hξ : ξ = 0
      · simp [hξ]
      · have hηp : 0 < ‖η‖ := norm_pos_iff.2 hη
        have hξp : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
        have hmax : b (x, ‖η‖⁻¹ • η, ‖ξ‖⁻¹ • ξ) ≤ b pmax := hpmax ⟨hx,
          by simp [norm_smul, inv_mul_cancel₀ hηp.ne'],
          by simp [norm_smul, inv_mul_cancel₀ hξp.ne']⟩
        have hscale : b (x, ‖η‖⁻¹ • η, ‖ξ‖⁻¹ • ξ) = |η ⬝ᵥ (a x *ᵥ ξ)| / (‖η‖ * ‖ξ‖) := by
          simp only [b, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
            smul_eq_mul, abs_mul, abs_inv, abs_of_pos hηp, abs_of_pos hξp]; field_simp
        rw [hscale, div_le_iff₀ (mul_pos hηp hξp)] at hmax
        calc |η ⬝ᵥ (a x *ᵥ ξ)| ≤ b pmax * (‖η‖ * ‖ξ‖) := hmax
          _ ≤ max (q pmin) (b pmax) * (‖η‖ * ‖ξ‖) := by gcongr; exact le_max_right _ _
          _ = max (q pmin) (b pmax) * ‖η‖ * ‖ξ‖ := by ring

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private def chartInvD {d : ℕ} (hd : Module.finrank ℝ E = d) (p : M)
    (y : EuclideanSpace ℝ (Fin d)) : M :=
  (extChartAt I p).symm ((basisEquivEuclid hd).symm y)

private def chartDivCoeffD {d : ℕ} (hd : Module.finrank ℝ E = d) (p : M)
    (y : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  chartVolumeDensity (I := I) p (chartInvD (I := I) hd p y) •
    (chartInvGramMatrix (I := I) p (chartInvD (I := I) hd p y)).submatrix
      (finCongr hd).symm (finCongr hd).symm

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
private lemma chartInvD_mem_source {d : ℕ} (hd : Module.finrank ℝ E = d) {p : M}
    {y : EuclideanSpace ℝ (Fin d)} (hy : (basisEquivEuclid hd).symm y ∈ (extChartAt I p).target) :
    chartInvD (I := I) hd p y ∈ (chartAt H p).source := by
  rw [← extChartAt_source (I := I)]; exact (extChartAt I p).map_target hy

omit [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
private lemma gradient_comp_chartInvD_apply {d : ℕ} (hd : Module.finrank ℝ E = d) {p : M}
    {u : M → ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hy : (basisEquivEuclid hd).symm y ∈ (extChartAt I p).target)
    (hu : MDifferentiableAt I 𝓘(ℝ) u (chartInvD (I := I) hd p y)) (i : Fin d) :
    (∇ (u ∘ chartInvD (I := I) hd p) y) i =
      mvfderiv I u (chartInvD (I := I) hd p y)
        (chartLocalFrame (I := I) p ((finCongr hd).symm i) (chartInvD (I := I) hd p y)) := by
  have hgrad : (∇ (u ∘ chartInvD (I := I) hd p) y) i =
      fderiv ℝ (u ∘ chartInvD (I := I) hd p) y (EuclideanSpace.single i (1 : ℝ)) := by
    rw [← inner_gradient_left, EuclideanSpace.inner_single_right]; simp
  rw [hgrad]
  have hcomp : u ∘ chartInvD (I := I) hd p =
      (u ∘ (extChartAt I p).symm) ∘ (basisEquivEuclid hd).symm := rfl
  rw [hcomp, (basisEquivEuclid hd).symm.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, basisEquivEuclid_symm_single, chartLocalFrame_eq_symmL,
    TangentBundle.symmL_trivializationAt (chartInvD_mem_source hd hy), I.range_eq_univ,
    mfderivWithin_univ, show extChartAt I p (chartInvD (I := I) hd p y) =
      (basisEquivEuclid hd).symm y from (extChartAt I p).right_inv hy]
  have hsymm_md :
      MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I p).symm ((basisEquivEuclid hd).symm y) :=
    ((contMDiffOn_extChartAt_symm (I := I) (n := 1) p).mdifferentiableOn one_ne_zero _
      hy).mdifferentiableAt ((isOpen_extChartAt_target p).mem_nhds hy)
  exact (TauCeti.mvfderiv_eq_fderiv_apply _ _ _).symm.trans
    (mvfderiv_comp_apply ((basisEquivEuclid hd).symm y) hu hsymm_md
      (Module.finBasis ℝ E ((finCongr hd).symm i)))

omit [T2Space M] in
private lemma inner_mgradient_eq_matrixBilinearFormD {d : ℕ} (hd : Module.finrank ℝ E = d)
    {p : M} {u v : M → ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hy : (basisEquivEuclid hd).symm y ∈ (extChartAt I p).target)
    (hu : MDifferentiableAt I 𝓘(ℝ) u (chartInvD (I := I) hd p y))
    (hv : MDifferentiableAt I 𝓘(ℝ) v (chartInvD (I := I) hd p y)) :
    inner ℝ (mgradient I u (chartInvD (I := I) hd p y))
        (mgradient I v (chartInvD (I := I) hd p y)) =
      TauCeti.PDE.matrixBilinearForm
        ((chartInvGramMatrix (I := I) p (chartInvD (I := I) hd p y)).submatrix
          (finCongr hd).symm (finCongr hd).symm)
        (∇ (v ∘ chartInvD (I := I) hd p) y) (∇ (u ∘ chartInvD (I := I) hd p) y) := by
  rw [TauCeti.PDE.matrixBilinearForm_apply, inner_mgradient_right, mgradient_def,
    rieszDual_eq_sum_chartLocalFrame (I := I) p (chartInvD_mem_source hd hy), map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp (finCongr hd).symm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gradient_comp_chartInvD_apply hd hy hv i, mul_comm]
  congr 1; rw [← Equiv.sum_comp (finCongr hd).symm]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [gradient_comp_chartInvD_apply hd hy hu j]

omit [I.Boundaryless] [T2Space M] in
private lemma contDiffOn_chartVolumeDensity_chartInvD
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {d : ℕ} (hd : Module.finrank ℝ E = d) (p : M) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MapsTo (basisEquivEuclid hd).symm Ω (extChartAt I p).target) :
    ContDiffOn ℝ ∞ (fun y ↦ chartVolumeDensity (I := I) p (chartInvD (I := I) hd p y)) Ω := by
  let _ : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
    have h : (∞ : WithTop ℕ∞) + 1 = ∞ := by norm_cast
    simpa only [h] using (inferInstance : IsManifold I ∞ M)
  have hinv : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I ∞ (chartInvD (I := I) hd p) Ω :=
    (contMDiffOn_extChartAt_symm (I := I) p).comp
      (basisEquivEuclid hd).symm.contDiff.contMDiff.contMDiffOn hΩ
  have hmaps_base : MapsTo (chartInvD (I := I) hd p) Ω
      (trivializationAt E (TangentSpace I) p).baseSet := fun y hy ↦ by
    simpa only [TangentBundle.trivializationAt_baseSet] using chartInvD_mem_source hd (hΩ hy)
  exact ((contMDiffOn_chartVolumeDensity (I := I) (n := ∞) p).comp hinv hmaps_base).contDiffOn

omit [I.Boundaryless] [T2Space M] in
private lemma contDiffOn_chartDivCoeffD_entry
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {d : ℕ} (hd : Module.finrank ℝ E = d) (p : M) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MapsTo (basisEquivEuclid hd).symm Ω (extChartAt I p).target) (i j : Fin d) :
    ContDiffOn ℝ ∞ (fun y ↦ chartDivCoeffD (I := I) hd p y i j) Ω := by
  let _ : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
    have h : (∞ : WithTop ℕ∞) + 1 = ∞ := by norm_cast
    simpa only [h] using (inferInstance : IsManifold I ∞ M)
  have hinv : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I ∞ (chartInvD (I := I) hd p) Ω :=
    (contMDiffOn_extChartAt_symm (I := I) p).comp
      (basisEquivEuclid hd).symm.contDiff.contMDiff.contMDiffOn hΩ
  have hmaps_base : MapsTo (chartInvD (I := I) hd p) Ω
      (trivializationAt E (TangentSpace I) p).baseSet := fun y hy ↦ by
    simpa only [TangentBundle.trivializationAt_baseSet] using chartInvD_mem_source hd (hΩ hy)
  have hG : ContDiffOn ℝ ∞ (fun y ↦ chartInvGramMatrix (I := I) p (chartInvD (I := I) hd p y)
      ((finCongr hd).symm i) ((finCongr hd).symm j)) Ω :=
    ((contMDiffOn_chartInvGramMatrix_entry (I := I) (n := ∞) p
      ((finCongr hd).symm i) ((finCongr hd).symm j)).comp hinv hmaps_base).contDiffOn
  simpa only [chartDivCoeffD, Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul] using
    (contDiffOn_chartVolumeDensity_chartInvD hd p hΩ).mul hG

omit [I.Boundaryless] [T2Space M] in
private lemma continuousOn_chartDivCoeffD
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {d : ℕ} (hd : Module.finrank ℝ E = d) (p : M) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MapsTo (basisEquivEuclid hd).symm Ω (extChartAt I p).target) :
    ContinuousOn (chartDivCoeffD (I := I) hd p) Ω :=
  continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦
    (contDiffOn_chartDivCoeffD_entry hd p hΩ i j).continuousOn

omit [I.Boundaryless] [T2Space M] in
private lemma posDef_chartDivCoeffD {d : ℕ} (hd : Module.finrank ℝ E = d) (p : M)
    {y : EuclideanSpace ℝ (Fin d)} (hy : (basisEquivEuclid hd).symm y ∈ (extChartAt I p).target) :
    (chartDivCoeffD (I := I) hd p y).PosDef := by
  have hbase : chartInvD (I := I) hd p y ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using chartInvD_mem_source hd hy
  have hGinv : (chartInvGramMatrix (I := I) p (chartInvD (I := I) hd p y)).PosDef := by
    rw [chartInvGramMatrix_def]; exact (posDef_chartGramMatrix p hbase).inv
  exact (hGinv.submatrix (finCongr hd).symm.injective).smul (chartVolumeDensity_pos p hbase)

omit [I.Boundaryless] [T2Space M] in
private lemma map_volume_restrict_basisEquivEuclid [MeasurableSpace E] [BorelSpace E]
    {d : ℕ} (hd : Module.finrank ℝ E = d) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω).map
        (basisEquivEuclid hd).symm.toHomeomorph.toMeasurableEquiv =
      (Module.finBasis ℝ E).addHaar.restrict ((basisEquivEuclid hd).symm '' (Ω : Set _)) := by
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ E := (basisEquivEuclid hd).symm.toHomeomorph.toMeasurableEquiv
  have he : (e : _ → E) = (basisEquivEuclid hd).symm := rfl
  have h1 := (e.restrict_map (volume : Measure (EuclideanSpace ℝ (Fin d)))
    ((basisEquivEuclid hd).symm '' (Ω : Set _))).symm
  rw [he, (basisEquivEuclid hd).symm.injective.preimage_image] at h1
  rw [he, h1, map_volume_basisEquivEuclid_symm hd]

omit [I.Boundaryless] [T2Space M] in
private lemma setIntegral_riemannianVolume_eq_coordD [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {d : ℕ} (hd : Module.finrank ℝ E = d) (p : M) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MapsTo (basisEquivEuclid hd).symm Ω (extChartAt I p).target) (g : M → ℝ) :
    ∫ x in (extChartAt I p).source ∩
        extChartAt I p ⁻¹' ((basisEquivEuclid hd).symm '' (Ω : Set _)),
        g x ∂riemannianVolume I M =
      ∫ y in Ω, chartVolumeDensity (I := I) p (chartInvD (I := I) hd p y) *
        g (chartInvD (I := I) hd p y) := by
  let _ : MeasurableSpace E := extChartAtMeasurableSpaceE (E := E)
  let _ : BorelSpace E := extChartAtBorelSpaceE (E := E)
  set U : Set E := (basisEquivEuclid hd).symm '' (Ω : Set _)
  have hU_open : IsOpen U := (basisEquivEuclid hd).symm.toHomeomorph.isOpenMap _ Ω.isOpen
  have hUt : U ⊆ (extChartAt I p).target := by rintro _ ⟨y, hy, rfl⟩; exact hΩ hy
  set V : Set M := (extChartAt I p).source ∩ extChartAt I p ⁻¹' U
  have hV_sub : V ⊆ (chartAt H p).source := by
    rw [← extChartAt_source (I := I)]; exact inter_subset_left
  have hV_img : extChartAt I p '' V = U := by
    rw [PartialEquiv.image_source_inter_eq', PartialEquiv.target_inter_inv_preimage_preimage,
      inter_eq_right.2 hUt]
  rw [setIntegral_riemannianVolume_of_subset hV_sub
    (isOpen_extChartAt_preimage' p hU_open).measurableSet, hV_img]
  have hchg := integral_map_equiv (basisEquivEuclid hd).symm.toHomeomorph.toMeasurableEquiv
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω)
    (fun z : E ↦ chartVolumeDensity (I := I) p ((extChartAt I p).symm z) *
      g ((extChartAt I p).symm z))
  rw [map_volume_restrict_basisEquivEuclid hd Ω] at hchg
  exact hchg

omit [I.Boundaryless] [T2Space M] in
private lemma setLIntegral_riemannianVolume_eq_coordD [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {d : ℕ} (hd : Module.finrank ℝ E = d) (p : M) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MapsTo (basisEquivEuclid hd).symm Ω (extChartAt I p).target) (g : M → ENNReal) :
    ∫⁻ x in (extChartAt I p).source ∩
        extChartAt I p ⁻¹' ((basisEquivEuclid hd).symm '' (Ω : Set _)),
        g x ∂riemannianVolume I M =
      ∫⁻ y in Ω, ENNReal.ofReal (chartVolumeDensity (I := I) p (chartInvD (I := I) hd p y)) *
        g (chartInvD (I := I) hd p y) := by
  let _ : MeasurableSpace E := extChartAtMeasurableSpaceE (E := E)
  let _ : BorelSpace E := extChartAtBorelSpaceE (E := E)
  set U : Set E := (basisEquivEuclid hd).symm '' (Ω : Set _)
  have hU_open : IsOpen U := (basisEquivEuclid hd).symm.toHomeomorph.isOpenMap _ Ω.isOpen
  have hUt : U ⊆ (extChartAt I p).target := by rintro _ ⟨y, hy, rfl⟩; exact hΩ hy
  rw [setLIntegral_riemannianVolume_inter_preimage p hU_open hUt]
  have hchg := lintegral_map_equiv
    (fun z : E ↦ ENNReal.ofReal (chartVolumeDensity (I := I) p ((extChartAt I p).symm z)) *
      g ((extChartAt I p).symm z))
    (basisEquivEuclid hd).symm.toHomeomorph.toMeasurableEquiv
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω)
  rw [map_volume_restrict_basisEquivEuclid hd Ω] at hchg
  exact hchg

omit [I.Boundaryless] [T2Space M] in
private lemma integral_riemannianVolume_eq_coordD [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {d : ℕ} (hd : Module.finrank ℝ E = d) (p : M) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MapsTo (basisEquivEuclid hd).symm Ω (extChartAt I p).target) {g : M → ℝ}
    (hg_supp : Function.support g ⊆
      (extChartAt I p).source ∩
        extChartAt I p ⁻¹' ((basisEquivEuclid hd).symm '' (Ω : Set _))) :
    ∫ x, g x ∂riemannianVolume I M =
      ∫ y in Ω, chartVolumeDensity (I := I) p (chartInvD (I := I) hd p y) *
        g (chartInvD (I := I) hd p y) := by
  rw [(setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
    Function.notMem_support.1 fun h ↦ hx (hg_supp h)).symm]
  exact setIntegral_riemannianVolume_eq_coordD hd p hΩ g

omit [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
private lemma exists_smooth_lift_testFunctionD {d : ℕ} (hd : Module.finrank ℝ E = d) (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MapsTo (basisEquivEuclid hd).symm Ω (extChartAt I p).target) (φ : 𝓓(Ω, ℝ)) :
    ∃ ψ : C^∞⟮I, M; ℝ⟯,
      tsupport (ψ : M → ℝ) ⊆
        (extChartAt I p).source ∩
          extChartAt I p ⁻¹' ((basisEquivEuclid hd).symm '' (Ω : Set _)) ∧
      (∀ y ∈ Ω, ψ (chartInvD (I := I) hd p y) = φ y) ∧
      (∀ y ∈ Ω, ∇ (ψ ∘ chartInvD (I := I) hd p) y = ∇ (φ : _ → ℝ) y) := by
  let L := basisEquivEuclid hd
  set w : E → ℝ := fun z ↦ φ (L z)
  have hw_tsupp : tsupport w ⊆ L.symm '' tsupport (φ : _ → ℝ) := by
    have hsupp : Function.support w = L.symm '' Function.support (φ : _ → ℝ) := by
      ext z; simp only [Function.mem_support, w, mem_image]
      exact ⟨fun hz ↦ ⟨L z, hz, L.symm_apply_apply z⟩, fun ⟨y, hy, hyz⟩ ↦ by simpa [← hyz] using hy⟩
    have hL : (L.symm : _ → E) = L.symm.toHomeomorph := rfl
    rw [tsupport, hsupp, hL, ← L.symm.toHomeomorph.image_closure]; rfl
  have hw_comp : HasCompactSupport w := by
    rw [hasCompactSupport_def]
    exact (φ.hasCompactSupport.isCompact.image L.symm.continuous).of_isClosed_subset
      (isClosed_tsupport w) hw_tsupp
  have hw_sub : tsupport w ⊆ (extChartAt I p).target := fun z hz ↦ by
    obtain ⟨y, hy, rfl⟩ := hw_tsupp hz; exact hΩ (φ.tsupport_subset hy)
  obtain ⟨u, hu_smooth, _, hu_tsupp, hu_eq⟩ :=
    exists_contMDiff_comp_extChartAt_symm_eq (I := I) (n := ∞)
      (φ.contDiff.comp L.contDiff) hw_comp hw_sub
  refine ⟨⟨u, hu_smooth⟩, ?_, ?_, ?_⟩
  · intro x hxt
    obtain ⟨z, hz, rfl⟩ := hu_tsupp hxt
    obtain ⟨y, hy, rfl⟩ := hw_tsupp hz
    have hyt : L.symm y ∈ (extChartAt I p).target := hΩ (φ.tsupport_subset hy)
    refine ⟨(extChartAt I p).map_target hyt, ?_⟩
    rw [mem_preimage, (extChartAt I p).right_inv hyt]; exact ⟨y, φ.tsupport_subset hy, rfl⟩
  · intro y hy
    change u ((extChartAt I p).symm (L.symm y)) = φ y
    rw [hu_eq (L.symm y) (hΩ hy)]; exact congrArg φ (L.apply_symm_apply y)
  · intro y hy
    have hev : (fun z ↦ u (chartInvD (I := I) hd p z)) =ᶠ[𝓝 y] (φ : _ → ℝ) := by
      filter_upwards [Ω.isOpen.mem_nhds hy] with z hz
      change u ((extChartAt I p).symm (L.symm z)) = φ z
      rw [hu_eq (L.symm z) (hΩ hz)]; exact congrArg φ (L.apply_symm_apply z)
    exact hev.gradient_eq

omit [T2Space M] in
private lemma integral_inner_mgradient_eq_energyFormH1D [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {d : ℕ} (hd : Module.finrank ℝ E = d) (p : M) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MapsTo (basisEquivEuclid hd).symm Ω (extChartAt I p).target)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u) (U : TauCeti.W1p volume Ω 2)
    (hUg : TauCeti.W1p.gradient U =ᵐ[volume.restrict (Ω : Set _)] ∇ (u ∘ chartInvD (I := I) hd p))
    (φ : 𝓓(Ω, ℝ)) (ψ : C^∞⟮I, M; ℝ⟯)
    (hψ_tsupp : tsupport (ψ : M → ℝ) ⊆
      (extChartAt I p).source ∩
        extChartAt I p ⁻¹' ((basisEquivEuclid hd).symm '' (Ω : Set _)))
    (hψ_grad : ∀ y ∈ Ω, ∇ (ψ ∘ chartInvD (I := I) hd p) y = ∇ (φ : _ → ℝ) y) :
    ∫ x, inner ℝ (mgradient I u x) (mgradient I ψ x) ∂riemannianVolume I M =
      TauCeti.PDE.energyFormH1 (chartDivCoeffD (I := I) hd p) 0 0 U
        (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) := by
  have hsupp : Function.support (fun x ↦ inner ℝ (mgradient I u x) (mgradient I ψ x)) ⊆
      (extChartAt I p).source ∩
        extChartAt I p ⁻¹' ((basisEquivEuclid hd).symm '' (Ω : Set _)) := by
    intro x hx
    have hgrad_ne : mgradient I ψ x ≠ 0 := fun h0 ↦ hx (by simp [h0])
    have hts : x ∈ tsupport (ψ : M → ℝ) := by
      by_contra hnt
      exact hgrad_ne (mgradient_eq_zero_iff.2
        ((notMem_tsupport_iff_eventuallyEq.1 hnt).mvfderiv_eq.trans mvfderiv_zero))
    exact hψ_tsupp hts
  rw [integral_riemannianVolume_eq_coordD hd p hΩ hsupp,
    TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
  refine integral_congr_ae ?_
  filter_upwards [hUg, TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ,
    ae_restrict_mem Ω.isOpen.measurableSet] with y hUy hφy hy
  rw [TauCeti.W1p.gradient_ofTestFunctionₗ, hUy, hφy, ← hψ_grad y hy,
    inner_mgradient_eq_matrixBilinearFormD hd (hΩ hy)
      (hu.mdifferentiable one_ne_zero _)
      ((ψ.contMDiff.of_le (natCast_le_infty 1)).mdifferentiable one_ne_zero _)]
  simp only [chartDivCoeffD, TauCeti.PDE.matrixBilinearForm_apply, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]

end ChartBridge

/-! ### Part 3: Smooth Classical Poisson Solver -/

section SmoothPoisson

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] [ConnectedSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma dirichletForm_eq_energyFormH1_chartD
    {d : ℕ} (hd : Module.finrank ℝ E = d) (p : M)
    {Ω B : Opens (EuclideanSpace ℝ (Fin d))} (hB_le : B ≤ Ω)
    (hΩt : MapsTo (basisEquivEuclid hd).symm Ω (extChartAt I p).target)
    (T : SobolevH1 I M →L[ℝ] TauCeti.W1p volume Ω 2)
    (hTsmooth : ∀ u : C^∞⟮I, M; ℝ⟯,
      TauCeti.W1p.value (T (SobolevH1.ofSmooth u)) =ᵐ[volume.restrict (Ω : Set _)]
        (u ∘ chartInvD (I := I) hd p) ∧
      TauCeti.W1p.gradient (T (SobolevH1.ofSmooth u)) =ᵐ[volume.restrict (Ω : Set _)]
        ∇ (u ∘ chartInvD (I := I) hd p))
    (hcoeffB : MemLp (fun y ↦ TauCeti.PDE.energyIntegrand (chartDivCoeffD (I := I) hd p y) 0 0)
      ⊤ (volume.restrict (B : Set _)))
    (φ : 𝓓(B, ℝ)) (ψ : C^∞⟮I, M; ℝ⟯)
    (hψ_tsupp : tsupport (ψ : M → ℝ) ⊆
      (extChartAt I p).source ∩
        extChartAt I p ⁻¹' ((basisEquivEuclid hd).symm '' (B : Set _)))
    (hψ_grad : ∀ y ∈ B, ∇ (ψ ∘ chartInvD (I := I) hd p) y = ∇ (φ : _ → ℝ) y)
    (u : SobolevH1 I M) :
    SobolevH1.dirichletForm u (SobolevH1.ofSmooth ψ) =
      TauCeti.PDE.energyFormH1 (chartDivCoeffD (I := I) hd p) 0 0
        ((TauCeti.W1p.restrictL hB_le).comp T u)
        (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ) := by
  let TB : SobolevH1 I M →L[ℝ] TauCeti.W1p volume B 2 := (TauCeti.W1p.restrictL hB_le).comp T
  induction u using SobolevH1.induction_on with
  | hp =>
    have hcont1 : Continuous (fun z : SobolevH1 I M ↦
        SobolevH1.dirichletForm z (SobolevH1.ofSmooth ψ)) :=
      (SobolevH1.dirichletForm.flip (SobolevH1.ofSmooth ψ)).continuous
    have hcont2 : Continuous (fun z : SobolevH1 I M ↦
        TauCeti.PDE.energyFormH1 (chartDivCoeffD (I := I) hd p) 0 0 (TB z)
          (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ)) := by
      have heq : (fun z : SobolevH1 I M ↦
          TauCeti.PDE.energyFormH1 (chartDivCoeffD (I := I) hd p) 0 0 (TB z)
            (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ)) =
          fun z ↦ TauCeti.PDE.energyFormH1L hcoeffB (TB z)
            (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ) := by
        ext z; exact (TauCeti.PDE.energyFormH1L_apply hcoeffB _ _).symm
      rw [heq]
      exact ((TauCeti.PDE.energyFormH1L hcoeffB).flip
        (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ)).continuous.comp TB.continuous
    exact isClosed_eq hcont1 hcont2
  | h u =>
    rw [SobolevH1.dirichletForm_ofSmooth]
    have hUg : TauCeti.W1p.gradient (TB (SobolevH1.ofSmooth u)) =ᵐ[volume.restrict (B : Set _)]
        ∇ ((u : M → ℝ) ∘ chartInvD (I := I) hd p) := by
      filter_upwards [TauCeti.W1p.gradient_restrictL_ae hB_le (T (SobolevH1.ofSmooth u)),
        ae_restrict_of_ae_restrict_of_subset hB_le (hTsmooth u).2] with y h1 h2
      exact h1.trans h2
    exact integral_inner_mgradient_eq_energyFormH1D hd p
      (fun y hy ↦ hΩt (hB_le hy)) (u.contMDiff.of_le (natCast_le_infty 1))
      (TB (SobolevH1.ofSmooth u)) hUg φ ψ hψ_tsupp hψ_grad

omit [ConnectedSpace M] in
private lemma exists_chart_smooth_rep_on_ball
    (g : C^∞⟮I, M; ℝ⟯) (w : SobolevH1 I M)
    (hw_eq : ∀ v : SobolevH1 I M, SobolevH1.dirichletForm w v =
      ∫ x, g x * SobolevH1.toLp v x ∂riemannianVolume I M)
    (p : M) (Ω B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hB_le : B ≤ Ω) (K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hK_comp : IsCompact K) (hBK : (B : Set _) ⊆ K) (hKΩ : K ⊆ Ω)
    (hΩt : MapsTo (basisEquivEuclid (rfl : Module.finrank ℝ E = _)).symm Ω (extChartAt I p).target)
    (T : SobolevH1 I M →L[ℝ] TauCeti.W1p volume Ω 2)
    (hTsmooth : ∀ u : C^∞⟮I, M; ℝ⟯,
      TauCeti.W1p.value (T (SobolevH1.ofSmooth u)) =ᵐ[volume.restrict (Ω : Set _)]
        (u ∘ chartInvD (I := I) rfl p) ∧
      TauCeti.W1p.gradient (T (SobolevH1.ofSmooth u)) =ᵐ[volume.restrict (Ω : Set _)]
        ∇ (u ∘ chartInvD (I := I) rfl p)) :
    ∃ g_loc : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ, ContDiffOn ℝ ∞ g_loc B ∧
      (TauCeti.W1p.value (TauCeti.W1p.restrictL (le_refl B)
        ((TauCeti.W1p.restrictL hB_le).comp T w)) : _ → ℝ) =ᵐ[volume.restrict (B : Set _)]
        g_loc := by
  let hd : Module.finrank ℝ E = Module.finrank ℝ E := rfl
  let L := basisEquivEuclid hd
  have hKt : MapsTo L.symm K (extChartAt I p).target := fun y hy ↦ hΩt (hKΩ hy)
  have hcl_sub : closure (B : Set _) ⊆ K := closure_minimal hBK hK_comp.isClosed
  have hcoeffB : MemLp (fun y ↦ TauCeti.PDE.energyIntegrand (chartDivCoeffD (I := I) hd p y) 0 0)
      ⊤ (volume.restrict (B : Set _)) :=
    TauCeti.PDE.memLp_energyIntegrand_of_continuousOn
      (hK_comp.of_isClosed_subset isClosed_closure hcl_sub)
      ((continuousOn_chartDivCoeffD hd p hKt).mono hcl_sub) continuousOn_const continuousOn_const
  obtain ⟨lam, Lam, hell_cl⟩ := exists_uniformlyEllipticOn_of_continuousOn_posDef
    hK_comp (continuousOn_chartDivCoeffD hd p hKt) fun y hy ↦ posDef_chartDivCoeffD hd p (hKt hy)
  have hell := hell_cl.mono_set hBK
  let fB : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    fun y ↦ chartVolumeDensity (I := I) p (chartInvD (I := I) hd p y) *
      g (chartInvD (I := I) hd p y)
  have hfB_smooth : ContDiffOn ℝ ∞ fB Ω :=
    (contDiffOn_chartVolumeDensity_chartInvD hd p hΩt).mul
      (g.contMDiff.comp_contMDiffOn ((contMDiffOn_extChartAt_symm (I := I) p).comp
        L.symm.contDiff.contMDiff.contMDiffOn hΩt)).contDiffOn
  have htest : ∀ φ : 𝓓(B, ℝ),
      TauCeti.PDE.energyFormH1 (chartDivCoeffD (I := I) hd p) 0 0
        ((TauCeti.W1p.restrictL hB_le).comp T w)
        (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ) = ∫ y in B, fB y * φ y := by
    intro φ
    obtain ⟨ψ, hψ_tsupp, hψ_eq, hψ_grad⟩ :=
      exists_smooth_lift_testFunctionD hd p (fun y hy ↦ hΩt (hB_le hy)) φ
    rw [← dirichletForm_eq_energyFormH1_chartD hd p hB_le hΩt T hTsmooth hcoeffB φ ψ
        hψ_tsupp hψ_grad w, hw_eq (SobolevH1.ofSmooth ψ),
      integral_congr_ae ((SobolevH1.toLp_ofSmooth_ae_eq ψ).mono fun x hx ↦ congrArg (g x * ·) hx)]
    have hsupp : Function.support (fun x ↦ g x * ψ x) ⊆
        (extChartAt I p).source ∩ extChartAt I p ⁻¹' (L.symm '' (B : Set _)) := fun x hx ↦
      hψ_tsupp (subset_tsupport (ψ : M → ℝ) fun h0 ↦ hx (by simp [h0]))
    rw [integral_riemannianVolume_eq_coordD hd p (fun y hy ↦ hΩt (hB_le hy)) hsupp]
    exact setIntegral_congr_fun B.isOpen.measurableSet fun y hy ↦ by
      simp only [fB, hψ_eq y hy]; ring
  have hfB_mem : MemLp fB 2 (volume.restrict (B : Set _)) :=
    (hfB_smooth.continuousOn.mono hKΩ).memLp_restrict_of_subset_isCompact
      hK_comp B.isOpen.measurableSet hBK 2
  exact hell.exists_contDiffOn_ae_eq_of_contDiffOn
    (fun i j ↦ contDiffOn_chartDivCoeffD_entry hd p (fun y hy ↦ hΩt (hB_le hy)) i j)
    contDiffOn_const contDiffOn_const
    (fun y hy ↦ ⟨B, hy, fun k ↦ TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact k Ω.isOpen
      (hfB_smooth.of_le (natCast_le_infty k)) hK_comp hBK hKΩ⟩)
    (fun v ↦ TauCeti.PDE.forall_energyFormH1_restrictL_eq_setIntegral (le_refl B) hcoeffB
      htest hfB_mem v)

omit [I.Boundaryless] [T2Space M] [ConnectedSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma exists_smooth_rep_on_preimage_of_chart_rep
    (p : M) {B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hpB : basisEquivEuclid (rfl : Module.finrank ℝ E = _) (extChartAt I p p) ∈ B)
    (hBt : MapsTo (basisEquivEuclid (rfl : Module.finrank ℝ E = _)).symm B (extChartAt I p).target)
    (w : SobolevH1 I M) (g_loc : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ)
    (hg_smooth : ContDiffOn ℝ ∞ g_loc B)
    (hae_B : (fun y ↦ SobolevH1.toLp w (chartInvD (I := I) rfl p y)) =ᵐ[volume.restrict (B : Set _)]
      g_loc) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ f_loc : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ f_loc U ∧
      SobolevH1.toLp w =ᵐ[(riemannianVolume I M).restrict U] f_loc := by
  let hd : Module.finrank ℝ E = Module.finrank ℝ E := rfl
  let L := basisEquivEuclid hd
  set U : Set M := (extChartAt I p).source ∩ extChartAt I p ⁻¹' (L.symm '' (B : Set _))
  have hU_open : IsOpen U :=
    isOpen_extChartAt_preimage' p (L.symm.toHomeomorph.isOpenMap _ B.isOpen)
  have hpU : p ∈ U := ⟨mem_extChartAt_source p, ⟨_, hpB, L.symm_apply_apply _⟩⟩
  set f_loc : M → ℝ := fun x ↦ g_loc (L (extChartAt I p x))
  have hf_smooth : ContMDiffOn I 𝓘(ℝ) ∞ f_loc U := by
    have hmap : MapsTo (fun x ↦ L (extChartAt I p x)) U (B : Set _) := by
      rintro x ⟨_, y, hyB, hyx⟩
      change L (extChartAt I p x) ∈ (B : Set _)
      rw [← hyx, L.apply_symm_apply]; exact hyB
    have hU_src : U ⊆ (chartAt H p).source := by
      rw [← extChartAt_source (I := I)]; exact inter_subset_left
    exact hg_smooth.contMDiffOn.comp
      (L.contDiff.contMDiff.comp_contMDiffOn ((contMDiffOn_extChartAt (I := I)).mono hU_src)) hmap
  refine ⟨U, hU_open, hpU, f_loc, hf_smooth, ?_⟩
  have hnull : ∫⁻ x in U, edist (SobolevH1.toLp w x) (f_loc x) ∂riemannianVolume I M = 0 := by
    rw [setLIntegral_riemannianVolume_eq_coordD hd p hBt]
    have hzero : (fun y ↦ ENNReal.ofReal (chartVolumeDensity (I := I) p (chartInvD (I := I) hd p y))
        * edist (SobolevH1.toLp w (chartInvD (I := I) hd p y))
            (f_loc (chartInvD (I := I) hd p y))) =ᵐ[volume.restrict (B : Set _)]
        fun _ ↦ (0 : ENNReal) := by
      filter_upwards [hae_B, ae_restrict_mem B.isOpen.measurableSet] with y hyB hy
      have hfloc_y : f_loc (chartInvD (I := I) hd p y) = g_loc y := by
        change g_loc (L (extChartAt I p ((extChartAt I p).symm (L.symm y)))) = g_loc y
        rw [(extChartAt I p).right_inv (hBt hy), L.apply_symm_apply]
      rw [hfloc_y, hyB, edist_self, mul_zero]
    rw [lintegral_congr_ae hzero, lintegral_zero]
  have hmeas : AEMeasurable (fun x ↦ edist (SobolevH1.toLp w x) (f_loc x))
      ((riemannianVolume I M).restrict U) :=
    ((Lp.aestronglyMeasurable _).aemeasurable.restrict).edist
      (hf_smooth.continuousOn.aemeasurable hU_open.measurableSet)
  exact ((lintegral_eq_zero_iff' hmeas).1 hnull).mono fun x hx ↦ edist_eq_zero.1 hx

omit [ConnectedSpace M] in
private lemma exists_local_smooth_rep_of_weak_poisson
    (g : C^∞⟮I, M; ℝ⟯) (w : SobolevH1 I M)
    (hw_eq : ∀ v : SobolevH1 I M, SobolevH1.dirichletForm w v =
      ∫ x, g x * SobolevH1.toLp v x ∂riemannianVolume I M) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ f_loc : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ f_loc U ∧
      SobolevH1.toLp w =ᵐ[(riemannianVolume I M).restrict U] f_loc := by
  let L := basisEquivEuclid (rfl : Module.finrank ℝ E = _)
  obtain ⟨Ω, hpΩ, hΩt, T, hTsmooth, hTval⟩ :=
    SobolevH1.exists_continuousLinearMap_w1p_extChartAt (I := I) (M := M) p L
  obtain ⟨r, hr_pos, hclB_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hpΩ)
  let y₀ := L (extChartAt I p p)
  let B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := ⟨ball y₀ r, isOpen_ball⟩
  have hB_le : B ≤ Ω := ball_subset_closedBall.trans hclB_sub
  obtain ⟨g_loc, hg_smooth, hg_ae⟩ := exists_chart_smooth_rep_on_ball g w hw_eq p Ω B hB_le
    (closedBall y₀ r) (isCompact_closedBall y₀ r) ball_subset_closedBall hclB_sub hΩt T hTsmooth
  have hae_B : (fun y ↦ SobolevH1.toLp w (chartInvD (I := I) rfl p y)) =ᵐ[
      volume.restrict (B : Set _)] g_loc := by
    filter_upwards [hg_ae,
      TauCeti.W1p.value_restrictL_ae (le_refl B) ((TauCeti.W1p.restrictL hB_le).comp T w),
      TauCeti.W1p.value_restrictL_ae hB_le (T w),
      ae_restrict_of_ae_restrict_of_subset hB_le (hTval w)] with y h1 h2 h3 h4
    rw [ContinuousLinearMap.comp_apply] at h1 h2
    rw [chartInvD, ← h4, ← h3, ← h2, h1]
  exact exists_smooth_rep_on_preimage_of_chart_rep p (mem_ball_self hr_pos)
    (fun y hy ↦ hΩt (hB_le hy)) w g_loc hg_smooth hae_B

/-- **Smooth classical Poisson solver on a closed connected Riemannian manifold**: for every smooth
zero-mean function `h : M → ℝ`, there exists a unique smooth zero-mean function `f : M → ℝ` solving
`laplaceBeltrami I f = h`. -/
theorem exists_unique_zeroMean_poisson_smooth {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ) ∞ h) (hh_mean : ∫ x, h x ∂riemannianVolume I M = 0) :
    ∃! f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧
      ∫ x, f x ∂riemannianVolume I M = 0 ∧ ∀ x : M, laplaceBeltrami I f x = h x := by
  let fC : C^∞⟮I, M; ℝ⟯ := ⟨h, hh⟩
  let g : C^∞⟮I, M; ℝ⟯ := -fC
  have hg_zero : ∫ x, g x ∂riemannianVolume I M = 0 := by
    change ∫ x, -(h x) ∂riemannianVolume I M = 0; rw [integral_neg, hh_mean, neg_zero]
  let gC : C(M, ℝ) := ⟨g, g.contMDiff.continuous⟩
  let gLp : Lp ℝ 2 (riemannianVolume I M) :=
    ContinuousMap.toLp 2 (riemannianVolume I M) ℝ gC
  have hgLp_ae : (gLp : M → ℝ) =ᵐ[riemannianVolume I M] g :=
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (riemannianVolume I M) gC
  obtain ⟨w, ⟨hw0, hw_eq⟩, _⟩ := SobolevH1.existsUnique_dirichletForm_eq gLp
    (by rw [integral_congr_ae hgLp_ae, hg_zero])
  have hw_eq' : ∀ v : SobolevH1 I M, SobolevH1.dirichletForm w v =
      ∫ x, g x * SobolevH1.toLp v x ∂riemannianVolume I M := fun v ↦ by
    rw [hw_eq v]; exact integral_congr_ae (hgLp_ae.mono fun x hx ↦ congrArg (· * _) hx)
  choose U hU_open hpU floc hfloc_smooth hfloc_ae using
    exists_local_smooth_rep_of_weak_poisson (I := I) g w hw_eq'
  have hoverlap : ∀ p q : M, ∀ x ∈ U p ∩ U q, floc p x = floc q x := fun p q x hx ↦ by
    have hae1 : SobolevH1.toLp w =ᵐ[(riemannianVolume I M).restrict (U p ∩ U q)] floc p :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hfloc_ae p)
    have hae2 : SobolevH1.toLp w =ᵐ[(riemannianVolume I M).restrict (U p ∩ U q)] floc q :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hfloc_ae q)
    exact Measure.eqOn_open_of_ae_eq (hae1.symm.trans hae2) ((hU_open p).inter (hU_open q))
      ((hfloc_smooth p).continuousOn.mono inter_subset_left)
      ((hfloc_smooth q).continuousOn.mono inter_subset_right) hx
  set Wfun : M → ℝ := fun x ↦ floc x x
  have hW_eqOn : ∀ p : M, EqOn Wfun (floc p) (U p) := fun p x hx ↦ hoverlap x p x ⟨hpU x, hx⟩
  have hW_smooth : ContMDiff I 𝓘(ℝ) ∞ Wfun := fun p ↦
    ((hfloc_smooth p).congr (hW_eqOn p)).contMDiffAt ((hU_open p).mem_nhds (hpU p))
  set W : C^∞⟮I, M; ℝ⟯ := ⟨Wfun, hW_smooth⟩
  have hW_ae : SobolevH1.toLp w =ᵐ[riemannianVolume I M] W := by
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open
      (fun x _ ↦ mem_iUnion.2 ⟨x, hpU x⟩)
    rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
    refine measure_mono_null (t := ⋃ p ∈ s, ({x | SobolevH1.toLp w x ≠ W x} ∩ U p))
      (fun x hx ↦ by obtain ⟨p, hp, hxU⟩ :=
        mem_iUnion₂.1 (hs (mem_univ x)); exact mem_iUnion₂.2 ⟨p, hp, hx, hxU⟩)
      ((measure_biUnion_null_iff (Finset.countable_toSet s)).2 fun p _ ↦ ?_)
    have hae_p : SobolevH1.toLp w =ᵐ[(riemannianVolume I M).restrict (U p)] W := by
      filter_upwards [hfloc_ae p, ae_restrict_mem (hU_open p).measurableSet] with x hx hxU
      exact hx.trans (hW_eqOn p hxU).symm
    have h1 : (riemannianVolume I M).restrict (U p) {x | SobolevH1.toLp w x ≠ W x} = 0 := by
      simpa [Filter.EventuallyEq, MeasureTheory.ae_iff] using hae_p
    rwa [Measure.restrict_apply' (hU_open p).measurableSet] at h1
  have hW_eq_w : SobolevH1.ofSmooth W = w :=
    SobolevH1.toLp_injective (Lp.ext ((SobolevH1.toLp_ofSmooth_ae_eq W).trans hW_ae.symm))
  have hW_int : ∫ x, W x ∂riemannianVolume I M = 0 := by rw [← integral_congr_ae hW_ae, hw0]
  have hΔW_smooth : ContMDiff I 𝓘(ℝ) ∞ (laplaceBeltrami I W) := by
    have h2 : (∞ : WithTop ℕ∞) + 2 = ∞ := by norm_cast
    let _ : IsManifold I ((∞ : WithTop ℕ∞) + 2) M := by
      simpa only [h2] using (inferInstance : IsManifold I ∞ M)
    exact contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) le_rfl le_rfl
      (by simpa only [h2] using W.contMDiff)
  have hW_pde : ∀ x : M, laplaceBeltrami I W x = h x := by
    set err : C^∞⟮I, M; ℝ⟯ := ⟨fun x ↦ laplaceBeltrami I W x - h x, hΔW_smooth.sub hh⟩
    have herr_sq : ∫ x, (laplaceBeltrami I W x - h x) ^ 2 ∂riemannianVolume I M = 0 := by
      have h1 := hw_eq' (SobolevH1.ofSmooth err)
      rw [← hW_eq_w, SobolevH1.dirichletForm_ofSmooth,
        integral_congr_ae ((SobolevH1.toLp_ofSmooth_ae_eq err).mono
          fun x hx ↦ congrArg (g x * ·) hx)] at h1
      have hgreen := integral_mul_laplaceBeltrami (err.contMDiff.of_le (natCast_le_infty 1))
        (HasCompactSupport.of_compactSpace _) (W.contMDiff.of_le (natCast_le_infty 2))
      have hswap : ∫ x, inner ℝ (mgradient I W x) (mgradient I err x) ∂riemannianVolume I M =
          ∫ x, inner ℝ (mgradient I err x) (mgradient I W x) ∂riemannianVolume I M :=
        integral_congr_ae (.of_forall fun x ↦ real_inner_comm _ _)
      rw [hswap] at h1
      have hneg1 : ∫ x, err x * laplaceBeltrami I W x ∂riemannianVolume I M =
          ∫ x, laplaceBeltrami I W x * err x ∂riemannianVolume I M :=
        integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)
      have hneg2 : ∫ x, g x * err x ∂riemannianVolume I M =
          -(∫ x, h x * err x ∂riemannianVolume I M) := by
        rw [← integral_neg]
        exact integral_congr_ae (.of_forall fun x ↦ by change (-h x) * err x = _; ring)
      have hsub := integral_sub
        (f := fun x ↦ laplaceBeltrami I W x * err x) (g := fun x ↦ h x * err x)
        ((hΔW_smooth.continuous.mul err.contMDiff.continuous).integrable_of_hasCompactSupport
          (μ := riemannianVolume I M) (HasCompactSupport.of_compactSpace _))
        ((hh.continuous.mul err.contMDiff.continuous).integrable_of_hasCompactSupport
          (μ := riemannianVolume I M) (HasCompactSupport.of_compactSpace _))
      have hsq : (fun x ↦ (laplaceBeltrami I W x - h x) ^ 2) =
          fun x ↦ laplaceBeltrami I W x * err x - h x * err x :=
        funext fun x ↦ by
          change _ = laplaceBeltrami I W x * (laplaceBeltrami I W x - h x) -
            h x * (laplaceBeltrami I W x - h x)
          ring
      rw [hsq, hsub]; linarith
    have hsq_cont : Continuous (fun x ↦ (laplaceBeltrami I W x - h x) ^ 2) :=
      (hΔW_smooth.continuous.sub hh.continuous).pow 2
    have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _)
      (hsq_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1 herr_sq
    exact fun x ↦ sub_eq_zero.1 (sq_eq_zero_iff.1
      (congrFun ((hsq_cont.ae_eq_iff_eq _ continuous_zero).1 hae) x))
  refine ⟨Wfun, ⟨hW_smooth, hW_int, hW_pde⟩, fun f' ⟨hf'_sm, hf'_int, hf'_pde⟩ ↦ funext fun x ↦ ?_⟩
  exact eq_of_laplaceBeltrami_eq_of_integral_eq
    (hf'_sm.of_le (natCast_le_infty 2)) (hW_smooth.of_le (natCast_le_infty 2))
    (fun y ↦ (hf'_pde y).trans (hW_pde y).symm) (hf'_int.trans hW_int.symm) x

end SmoothPoisson

/-! ### Part 4: Global A Priori Gradient Estimate -/

section GradientBound

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Global `H¹` a priori bound `‖u‖_{H¹} ≤ C_H1 * sup |Δu|` for smooth zero-mean functions. -/
private lemma exists_norm_sobolevH1_le_of_laplaceBeltrami_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : C^∞⟮I, M; ℝ⟯) {M₀ : ℝ}, 0 ≤ M₀ →
      ∫ x, u x ∂riemannianVolume I M = 0 →
      (∀ x, |laplaceBeltrami I u x| ≤ M₀) → ‖SobolevH1.ofSmooth u‖ ≤ C * M₀ := by
  let μ := riemannianVolume I M
  have hci : ∀ {g : M → ℝ}, Continuous g → Integrable g μ := fun hg ↦
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨C_P, hC_P, hPoin⟩ := SobolevH1.exists_norm_toLp_sq_le (I := I) (M := M)
  refine ⟨(C_P + 1) * √(μ.real univ), by positivity, fun u {M₀} hM₀ hint hΔ ↦ ?_⟩
  let w := SobolevH1.ofSmooth u
  have hw_int : ∫ x, SobolevH1.toLp w x ∂μ = 0 := by
    rw [integral_congr_ae (SobolevH1.toLp_ofSmooth_ae_eq u), hint]
  have hL2_le : ‖SobolevH1.toLp w‖ ^ 2 ≤ C_P * SobolevH1.dirichletForm w w := by
    have hP := hPoin w
    change ‖SobolevH1.toLp w‖ ^ 2 ≤
      C_P * SobolevH1.dirichletForm w w + (μ.real univ)⁻¹ * (∫ x, SobolevH1.toLp w x ∂μ) ^ 2 at hP
    simpa [hw_int] using hP
  have hL2_eq : ‖SobolevH1.toLp w‖ ^ 2 = ∫ x, u x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, SobolevH1.inner_toLp_ofSmooth]
    exact integral_congr_ae (.of_forall fun x ↦ (sq _).symm)
  have hdir_eq : SobolevH1.dirichletForm w w = -∫ x, u x * laplaceBeltrami I u x ∂μ := by
    rw [SobolevH1.dirichletForm_ofSmooth, ← neg_neg (∫ x, ⟪mgradient I u x, mgradient I u x⟫_ℝ ∂μ),
      ← integral_mul_laplaceBeltrami (u.contMDiff.of_le (natCast_le_infty 1))
        (HasCompactSupport.of_compactSpace _) (u.contMDiff.of_le (natCast_le_infty 2))]
  have hΔ_cont : Continuous (laplaceBeltrami I u) :=
    continuous_laplaceBeltrami (u.contMDiff.of_le (natCast_le_infty 2))
  have hAM : ∫ x, -(u x * laplaceBeltrami I u x) ∂μ ≤
      ∫ x, ((C_P + 1) / 2 * M₀ ^ 2 + (2 * (C_P + 1))⁻¹ * u x ^ 2) ∂μ := by
    refine integral_mono (hci (u.contMDiff.continuous.mul hΔ_cont).neg)
      (hci (continuous_const.add (continuous_const.mul (u.contMDiff.continuous.pow 2)))) fun x ↦ ?_
    have h1 : -(u x * laplaceBeltrami I u x) ≤ |u x| * M₀ := by
      calc -(u x * laplaceBeltrami I u x) ≤ |u x * laplaceBeltrami I u x| := neg_le_abs _
        _ = |u x| * |laplaceBeltrami I u x| := abs_mul _ _
        _ ≤ |u x| * M₀ := mul_le_mul_of_nonneg_left (hΔ x) (abs_nonneg _)
    have hpos : 0 < C_P + 1 := by linarith
    have h2 : |u x| * M₀ ≤ (C_P + 1) / 2 * M₀ ^ 2 + (2 * (C_P + 1))⁻¹ * u x ^ 2 := by
      have hsq : 0 ≤ ((C_P + 1) * M₀ - |u x|) ^ 2 := sq_nonneg _
      rw [sub_sq, mul_pow, sq_abs] at hsq
      have hdiv := div_nonneg hsq (show (0 : ℝ) ≤ 2 * (C_P + 1) by linarith)
      have hEq : ((C_P + 1) ^ 2 * M₀ ^ 2 - 2 * ((C_P + 1) * M₀) * |u x| + u x ^ 2) /
          (2 * (C_P + 1)) =
          (C_P + 1) / 2 * M₀ ^ 2 + (2 * (C_P + 1))⁻¹ * u x ^ 2 - |u x| * M₀ := by
        field_simp [hpos.ne']; ring
      linarith
    exact h1.trans h2
  have hAM' : SobolevH1.dirichletForm w w ≤
      (C_P + 1) / 2 * M₀ ^ 2 * μ.real univ + (2 * (C_P + 1))⁻¹ * ‖SobolevH1.toLp w‖ ^ 2 := by
    rw [hdir_eq, ← integral_neg]
    refine hAM.trans_eq ?_
    rw [integral_add (hci (g := fun _ ↦ (C_P + 1) / 2 * M₀ ^ 2) continuous_const)
      (hci (g := fun x ↦ (2 * (C_P + 1))⁻¹ * u x ^ 2)
        (continuous_const.mul (u.contMDiff.continuous.pow 2))),
      integral_const, integral_const_mul, smul_eq_mul, mul_comm (μ.real univ), ← hL2_eq]
  have hfrac : (2 * (C_P + 1))⁻¹ * C_P ≤ (2 : ℝ)⁻¹ := by
    rw [mul_inv, mul_comm (2 : ℝ)⁻¹, mul_assoc, mul_comm (C_P + 1)⁻¹]
    have hle : C_P * (C_P + 1)⁻¹ ≤ 1 :=
      (mul_inv_le_iff₀ (by linarith : (0 : ℝ) < C_P + 1)).2 (by linarith)
    nlinarith
  have hdir_le : SobolevH1.dirichletForm w w ≤ (C_P + 1) * μ.real univ * M₀ ^ 2 := by
    have hdir_nn := SobolevH1.dirichletForm_self_nonneg w
    have hstep : (2 * (C_P + 1))⁻¹ * ‖SobolevH1.toLp w‖ ^ 2 ≤
        (2 : ℝ)⁻¹ * SobolevH1.dirichletForm w w := by
      calc (2 * (C_P + 1))⁻¹ * ‖SobolevH1.toLp w‖ ^ 2
          ≤ (2 * (C_P + 1))⁻¹ * (C_P * SobolevH1.dirichletForm w w) := by gcongr
        _ = (2 * (C_P + 1))⁻¹ * C_P * SobolevH1.dirichletForm w w := by ring
        _ ≤ (2 : ℝ)⁻¹ * SobolevH1.dirichletForm w w := by gcongr
    linarith
  have hnorm_sq : ‖w‖ ^ 2 ≤ ((C_P + 1) * √(μ.real univ) * M₀) ^ 2 := by
    rw [SobolevH1.norm_sq_eq_dirichletForm_add, mul_pow, mul_pow,
      Real.sq_sqrt measureReal_nonneg]
    nlinarith [SobolevH1.dirichletForm_self_nonneg w]
  exact le_of_sq_le_sq hnorm_sq (by positivity)

/-- Turn a `β`-Hölder bound and an `L²` bound on `closedBall y₀ r` into a pointwise `L^∞` bound on
`closedBall y₀ r`. -/
private lemma norm_le_of_holderOnWith_and_l2 {n : ℕ} {g : EuclideanSpace ℝ (Fin (n + 1)) →
    EuclideanSpace ℝ (Fin (n + 1))} {y₀ : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ} (hr : 0 < r)
    {β : ℝ≥0} {K_H L₂ : ℝ} (hKH : 0 ≤ K_H) (hL₂ : 0 ≤ L₂)
    (hg_cont : ContinuousOn g (closedBall y₀ r))
    (hhol : HolderOnWith K_H.toNNReal β g (closedBall y₀ r))
    (hl2 : ∫ w in closedBall y₀ r, ‖g w‖ ^ 2 ≤ L₂ ^ 2) {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∈ closedBall y₀ r) :
    ‖g z‖ ≤ √(2 / volume.real (closedBall y₀ r)) * L₂ + √2 * (K_H * (2 * r) ^ (β : ℝ)) := by
  set S : Set (EuclideanSpace ℝ (Fin (n + 1))) := closedBall y₀ r
  set B : ℝ := K_H * (2 * r) ^ (β : ℝ)
  have hv_pos : 0 < volume.real S :=
    ENNReal.toReal_pos ((isOpen_ball.measure_pos _ ⟨y₀, mem_ball_self hr⟩).trans_le
      (measure_mono ball_subset_closedBall)).ne' measure_closedBall_lt_top.ne
  have hpt : ∀ w ∈ S, ‖g z‖ ^ 2 ≤ 2 * ‖g w‖ ^ 2 + 2 * B ^ 2 := fun w hw ↦ by
    have hdist : dist z w ≤ 2 * r := by
      calc dist z w ≤ dist z y₀ + dist y₀ w := dist_triangle z y₀ w
        _ ≤ r + r := add_le_add (mem_closedBall.1 hz)
          (by simpa [dist_comm] using mem_closedBall.1 hw)
        _ = 2 * r := by ring
    have hgw : ‖g z - g w‖ ≤ B := by
      have h1 := hhol.dist_le hz hw
      rw [dist_eq_norm, Real.coe_toNNReal K_H hKH] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg hdist β.coe_nonneg) hKH)
    have htri : ‖g z‖ ≤ ‖g w‖ + B := by
      calc ‖g z‖ = ‖g w + (g z - g w)‖ := by abel_nf
        _ ≤ ‖g w‖ + ‖g z - g w‖ := norm_add_le _ _
        _ ≤ ‖g w‖ + B := by linarith
    nlinarith [sq_nonneg (‖g w‖ - B), norm_nonneg (g z), norm_nonneg (g w)]
  have hint_g : IntegrableOn (fun w ↦ ‖g w‖ ^ 2) S volume :=
    (hg_cont.norm.pow 2).integrableOn_compact (isCompact_closedBall y₀ r)
  have hint_const : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖g z‖ ^ 2) S volume :=
    integrableOn_const (by exact measure_closedBall_lt_top.ne)
  have hint_rhs : IntegrableOn (fun w ↦ 2 * ‖g w‖ ^ 2 + 2 * B ^ 2) S volume :=
    (hint_g.const_mul 2).add (integrableOn_const measure_closedBall_lt_top.ne)
  have hI := setIntegral_mono_on hint_const hint_rhs measurableSet_closedBall hpt
  rw [setIntegral_const, smul_eq_mul, integral_add (hint_g.const_mul 2)
    (integrableOn_const measure_closedBall_lt_top.ne), integral_const_mul, setIntegral_const,
    smul_eq_mul] at hI
  have hsq_le : ‖g z‖ ^ 2 ≤ (2 / volume.real S) * L₂ ^ 2 + 2 * B ^ 2 := by
    have h1 : volume.real S * ‖g z‖ ^ 2 ≤ 2 * L₂ ^ 2 + volume.real S * (2 * B ^ 2) := by linarith
    have h2 : ‖g z‖ ^ 2 ≤ (2 * L₂ ^ 2 + volume.real S * (2 * B ^ 2)) / volume.real S :=
      (le_div_iff₀' hv_pos).2 h1
    exact h2.trans_eq (by field_simp [hv_pos.ne'])
  have hsq2 : ‖g z‖ ^ 2 ≤ (√(2 / volume.real S) * L₂ + √2 * B) ^ 2 := by
    calc ‖g z‖ ^ 2 ≤ (2 / volume.real S) * L₂ ^ 2 + 2 * B ^ 2 := hsq_le
      _ = (√(2 / volume.real S) * L₂) ^ 2 + (√2 * B) ^ 2 := by
          rw [mul_pow (√(2 / volume.real S)), mul_pow (√2), Real.sq_sqrt (by positivity),
            Real.sq_sqrt (by norm_num)]
      _ ≤ (√(2 / volume.real S) * L₂ + √2 * B) ^ 2 := by
          rw [add_sq]; linarith [mul_nonneg (show 0 ≤ 2 * (√(2 / volume.real S) * L₂) by positivity)
            (show 0 ≤ √2 * B by positivity)]
  exact le_of_sq_le_sq hsq2 (by positivity)

omit [ConnectedSpace M] in
/-- Chart weak Poisson identity for any smooth function `u` in local Euclidean coordinates. -/
private lemma weak_poisson_energyFormH1_chart {n : ℕ} (hd : Module.finrank ℝ E = n + 1) (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩt : MapsTo (basisEquivEuclid hd).symm Ω (extChartAt I p).target)
    (u : C^∞⟮I, M; ℝ⟯) (Uu : TauCeti.W1p volume Ω 2)
    (hUg : TauCeti.W1p.gradient Uu =ᵐ[volume.restrict (Ω : Set _)] ∇ (u ∘ chartInvD (I := I) hd p))
    (φ : 𝓓(Ω, ℝ)) :
    TauCeti.PDE.energyFormH1 (chartDivCoeffD (I := I) hd p) 0 0 Uu
        (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) =
      (∫ y in Ω, ⟪(0 : EuclideanSpace ℝ (Fin (n + 1))), ∇ (φ : _ → ℝ) y⟫_ℝ) +
        ∫ y in Ω, -(chartVolumeDensity (I := I) p (chartInvD (I := I) hd p y) *
          laplaceBeltrami I u (chartInvD (I := I) hd p y)) * φ y := by
  simp only [inner_zero_left, integral_zero, zero_add]
  obtain ⟨ψ, hψ_tsupp, hψ_eq, hψ_grad⟩ := exists_smooth_lift_testFunctionD hd p hΩt φ
  rw [← integral_inner_mgradient_eq_energyFormH1D hd p hΩt
      (u.contMDiff.of_le (natCast_le_infty 1)) Uu hUg φ ψ hψ_tsupp hψ_grad]
  have hswap : ∫ z, inner ℝ (mgradient I u z) (mgradient I ψ z) ∂riemannianVolume I M =
      ∫ z, inner ℝ (mgradient I ψ z) (mgradient I u z) ∂riemannianVolume I M :=
    integral_congr_ae (.of_forall fun z ↦ real_inner_comm _ _)
  rw [hswap, ← neg_neg (∫ z, inner ℝ (mgradient I ψ z) (mgradient I u z) ∂riemannianVolume I M),
    ← integral_mul_laplaceBeltrami (ψ.contMDiff.of_le (natCast_le_infty 1))
      (HasCompactSupport.of_compactSpace _) (u.contMDiff.of_le (natCast_le_infty 2)),
    ← integral_neg]
  have hsupp : Function.support (fun z ↦ -(ψ z * laplaceBeltrami I u z)) ⊆
      (extChartAt I p).source ∩ extChartAt I p ⁻¹' ((basisEquivEuclid hd).symm '' (Ω : Set _)) :=
    fun z hz ↦ hψ_tsupp (subset_tsupport (ψ : M → ℝ) fun h0 ↦ hz (by simp [h0]))
  rw [integral_riemannianVolume_eq_coordD hd p hΩt hsupp]
  exact setIntegral_congr_fun Ω.isOpen.measurableSet fun y hy ↦ by rw [hψ_eq y hy]; ring

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Bound the chart Fréchet derivative norm by the Euclidean coordinate gradient norm. -/
private lemma norm_fderiv_extChartAt_symm_le_norm_gradient {n : ℕ}
    (hd : Module.finrank ℝ E = n + 1) (p : M) (u : M → ℝ) (x : M) :
    ‖fderiv ℝ (u ∘ (extChartAt I p).symm) (extChartAt I p x)‖ ≤
      ‖(basisEquivEuclid hd).toContinuousLinearMap‖ *
        ‖∇ (u ∘ chartInvD (I := I) hd p) (basisEquivEuclid hd (extChartAt I p x))‖ := by
  let L := basisEquivEuclid hd
  have hfun : u ∘ (extChartAt I p).symm = (u ∘ chartInvD (I := I) hd p) ∘ L := by
    ext v; simp [chartInvD, L]
  rw [hfun, L.comp_right_fderiv]
  calc ‖(fderiv ℝ (u ∘ chartInvD (I := I) hd p) (L (extChartAt I p x))).comp
        L.toContinuousLinearMap‖
      ≤ ‖fderiv ℝ (u ∘ chartInvD (I := I) hd p) (L (extChartAt I p x))‖ *
          ‖L.toContinuousLinearMap‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖∇ (u ∘ chartInvD (I := I) hd p) (L (extChartAt I p x))‖ *
          ‖L.toContinuousLinearMap‖ := by rw [gradient, LinearIsometryEquiv.norm_map]
    _ = ‖L.toContinuousLinearMap‖ *
          ‖∇ (u ∘ chartInvD (I := I) hd p) (L (extChartAt I p x))‖ := mul_comm _ _

/-- Combine the Schauder Hölder estimate on `preciseRepresentative` with the `L²` bound on `S`
to obtain a pointwise gradient bound on `S = closedBall y₀ r`. -/
private lemma norm_chart_gradient_le_of_schauder {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {y₀ : EuclideanSpace ℝ (Fin (n + 1))}
    {r : ℝ} (hr : 0 < r) (hSΩ : closedBall y₀ r ⊆ Ω)
    {g : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1))} (hg_cont : ContinuousOn g Ω)
    {Uu : TauCeti.W1p volume Ω 2} (hUg : TauCeti.W1p.gradient Uu =ᵐ[volume.restrict (Ω : Set _)] g)
    {K_H L₂ : ℝ} (hKH : 0 ≤ K_H) (hL₂ : 0 ≤ L₂)
    (hhol_pr : HolderOnWith K_H.toNNReal 2⁻¹
      (TauCeti.MeasureTheory.preciseRepresentative volume (TauCeti.W1p.gradient Uu))
      (closedBall y₀ r))
    (hUu_grad : ‖TauCeti.W1p.gradient Uu‖ ≤ L₂) {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∈ closedBall y₀ r) :
    ‖g z‖ ≤ √(2 / volume.real (closedBall y₀ r)) * L₂ +
      √2 * (K_H * (2 * r) ^ ((2⁻¹ : ℝ≥0) : ℝ)) := by
  have hloc : LocallyIntegrableOn (TauCeti.W1p.gradient Uu) Ω volume := fun w hw ↦ by
    obtain ⟨t, ht, hti⟩ := (hg_cont.locallyIntegrableOn (μ := volume) Ω.isOpen.measurableSet) w hw
    exact ⟨t ∩ Ω, inter_mem ht self_mem_nhdsWithin, (hti.mono_set inter_subset_left).congr
      (ae_restrict_of_ae_restrict_of_subset inter_subset_right hUg.symm)⟩
  have hpr_eq := TauCeti.MeasureTheory.eqOn_preciseRepresentative_of_continuousOn Ω.isOpen
    hloc hUg hg_cont
  have hl2_S : ∫ w in closedBall y₀ r, ‖g w‖ ^ 2 ≤ L₂ ^ 2 := by
    rw [integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hSΩ hUg).mono fun w hw ↦ by
      rw [← hw])]
    have hΩ_sq : ∫ w in Ω, ‖TauCeti.W1p.gradient Uu w‖ ^ 2 = ‖TauCeti.W1p.gradient Uu‖ ^ 2 := by
      simpa only [real_inner_self_eq_norm_sq] using
        (MeasureTheory.L2.inner_def (𝕜 := ℝ)
          (TauCeti.W1p.gradient Uu) (TauCeti.W1p.gradient Uu)).symm
    have hmono : ∫ w in closedBall y₀ r, ‖TauCeti.W1p.gradient Uu w‖ ^ 2 ≤
        ∫ w in Ω, ‖TauCeti.W1p.gradient Uu w‖ ^ 2 :=
      setIntegral_mono_set
        ((MeasureTheory.L2.integrable_inner (TauCeti.W1p.gradient Uu)
          (TauCeti.W1p.gradient Uu)).congr (.of_forall fun w ↦ real_inner_self_eq_norm_sq _))
        (.of_forall fun _ ↦ sq_nonneg _) (Filter.Eventually.of_forall hSΩ)
    exact (hmono.trans_eq hΩ_sq).trans (pow_le_pow_left₀ (norm_nonneg _) hUu_grad 2)
  exact norm_le_of_holderOnWith_and_l2 hr hKH hL₂ (hg_cont.mono hSΩ)
    (hhol_pr.congr (hpr_eq.mono hSΩ)) hl2_S hz

open TauCeti.PDE in
/-- Local uniform gradient estimate in positive dimension: every `p : M` has an open neighborhood
`U` and constant `C_p ≥ 0` such that `‖∇u‖ ≤ C_p * sup |Δu|` on `U` for smooth zero-mean `u`. -/
private lemma exists_local_norm_mgradient_le_of_finrank_succ {n : ℕ}
    (hd : Module.finrank ℝ E = n + 1) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : C^∞⟮I, M; ℝ⟯) {M₀ : ℝ}, 0 ≤ M₀ →
        ∫ x, u x ∂riemannianVolume I M = 0 →
        (∀ y, |laplaceBeltrami I u y| ≤ M₀) → ∀ x ∈ U, ‖mgradient I u x‖ ≤ C * M₀ := by
  obtain ⟨C_H1, hC_H1, hH1⟩ := exists_norm_sobolevH1_le_of_laplaceBeltrami_le (I := I) (M := M)
  let L := basisEquivEuclid hd
  let Lc := L.toContinuousLinearMap
  obtain ⟨Ω, hpΩ, hΩt, T, hTsmooth, _⟩ :=
    SobolevH1.exists_continuousLinearMap_w1p_extChartAt (I := I) (M := M) p L
  obtain ⟨r3, hr3, hcl3⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hpΩ)
  let y₀ := L (extChartAt I p p)
  let r : ℝ := r3 / 3
  have hr : 0 < r := by positivity
  let S : Set (EuclideanSpace ℝ (Fin (n + 1))) := closedBall y₀ r
  let K : Set (EuclideanSpace ℝ (Fin (n + 1))) := closedBall y₀ (2 * r)
  have hthick_K : thickening r S ⊆ K := fun z hz ↦ by
    obtain ⟨w, hw, hzw⟩ := mem_thickening_iff.1 hz
    rw [mem_closedBall] at hw ⊢; linarith [dist_triangle z w y₀]
  have hKΩ : K ⊆ Ω := (closedBall_subset_closedBall (by dsimp [r]; linarith)).trans hcl3
  have hKt : MapsTo L.symm K (extChartAt I p).target := fun y hy ↦ hΩt (hKΩ hy)
  obtain ⟨lam, Lam, hell_K⟩ := exists_uniformlyEllipticOn_of_continuousOn_posDef
    (isCompact_closedBall y₀ (2 * r)) (continuousOn_chartDivCoeffD hd p hKt)
    fun y hy ↦ posDef_chartDivCoeffD hd p (hKt hy)
  obtain ⟨Ka, hKa⟩ := ((TauCeti.PDE.locallyLipschitzOn_matrixBilinearForm_of_contDiffOn
    Ω.isOpen fun i j ↦
    (contDiffOn_chartDivCoeffD_entry hd p hΩt i j).of_le (natCast_le_infty 1)).mono
    hKΩ).exists_lipschitzOnWith_of_compact (isCompact_closedBall y₀ (2 * r))
  obtain ⟨C_S, hC_S, hSch⟩ :=
    exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm_of_memLp
      (n := n) (α := 1) (β := 2⁻¹) (by norm_num) (by norm_num) (by norm_num) (q := ⊤)
      le_top (by simp; norm_num) (lam := lam) (Lam := Lam) (M := (Ka : ℝ) * r ^ (1 : ℝ))
  have hρ_cont := (contDiffOn_chartVolumeDensity_chartInvD hd p hKt).continuousOn
  obtain ⟨C_ρ0, hC_ρ0⟩ := (isCompact_closedBall y₀ (2 * r)).exists_bound_of_continuousOn hρ_cont
  let C_ρ : ℝ := max C_ρ0 0
  have hC_ρ : 0 ≤ C_ρ := le_max_right _ _
  obtain ⟨V₀, hV₀_sub, hV₀_open, hpV₀⟩ := mem_nhds_iff.1
    (eventually_norm_mgradient_le_mul_norm_fderiv_comp_extChartAt_symm (I := I) p one_lt_two)
  set U₁ : Set M := (extChartAt I p).source ∩ extChartAt I p ⁻¹' (L.symm '' ball y₀ r)
  set U : Set M := V₀ ∩ U₁
  have hpU : p ∈ U := ⟨hpV₀, mem_extChartAt_source p, ⟨y₀, mem_ball_self hr, L.symm_apply_apply _⟩⟩
  let e_p := (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p
  let e₁ : ℝ := 1 - ((n : ℝ) + 1) / (⊤ : ENNReal).toReal - (2⁻¹ : ℝ≥0)
  let e₂ : ℝ := -(((n : ℝ) + 1) / 2 + (2⁻¹ : ℝ≥0))
  let A_H : ℝ := C_S * (r ^ e₁ * C_ρ + r ^ e₂ * (‖T‖ * C_H1))
  let C_grad : ℝ := √(2 / volume.real S) * (‖T‖ * C_H1) +
    √2 * (A_H * (2 * r) ^ ((2⁻¹ : ℝ≥0) : ℝ))
  refine ⟨U, hV₀_open.inter (isOpen_extChartAt_preimage' p
    (L.symm.toHomeomorph.isOpenMap _ isOpen_ball)), hpU, 2 * ‖e_p‖ * ‖Lc‖ * C_grad,
    by positivity, ?_⟩
  intro u M₀ hM₀ hint hΔ x hx
  let Uu : TauCeti.W1p volume Ω 2 := T (SobolevH1.ofSmooth u)
  have hUu_grad : ‖TauCeti.W1p.gradient Uu‖ ≤ ‖T‖ * C_H1 * M₀ := by
    calc ‖TauCeti.W1p.gradient Uu‖ ≤ ‖Uu‖ := TauCeti.W1p.norm_gradient_le Uu
      _ ≤ ‖T‖ * ‖SobolevH1.ofSmooth u‖ := T.le_opNorm _
      _ ≤ ‖T‖ * (C_H1 * M₀) := mul_le_mul_of_nonneg_left (hH1 u hM₀ hint hΔ) (norm_nonneg T)
      _ = ‖T‖ * C_H1 * M₀ := by ring
  let fu : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun y ↦ -(chartVolumeDensity (I := I) p (chartInvD (I := I) hd p y) *
      laplaceBeltrami I u (chartInvD (I := I) hd p y))
  have hfu_cont : ContinuousOn fu K := (hρ_cont.mul ((continuous_laplaceBeltrami
    (u.contMDiff.of_le (natCast_le_infty 2))).comp_continuousOn
      ((continuousOn_extChartAt_symm p).comp L.symm.continuous.continuousOn hKt))).neg
  have hfu_bd : ∀ y ∈ thickening r S, ‖fu y‖ ≤ C_ρ * M₀ := fun y hy ↦ by
    have h1 := (hC_ρ0 y (hthick_K hy)).trans (le_max_left C_ρ0 0)
    rw [Real.norm_eq_abs, abs_neg, abs_mul]
    exact mul_le_mul (by rwa [Real.norm_eq_abs] at h1) (hΔ _) (abs_nonneg _) hC_ρ
  have hfu_mem : MemLp fu ⊤ (volume.restrict (thickening r S)) :=
    memLp_top_of_bound
      ((hfu_cont.mono hthick_K).aestronglyMeasurable isOpen_thickening.measurableSet)
      (C_ρ * M₀) ((ae_restrict_mem isOpen_thickening.measurableSet).mono hfu_bd)
  have hfu_norm : (eLpNorm fu ⊤ (volume.restrict (thickening r S))).toReal ≤ C_ρ * M₀ := by
    have hle : eLpNorm fu ⊤ (volume.restrict (thickening r S)) ≤ ENNReal.ofReal (C_ρ * M₀) := by
      rw [eLpNorm_exponent_top hfu_mem.aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_bound
        ((ae_restrict_mem isOpen_thickening.measurableSet).mono hfu_bd)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have h0_hol : HolderOnWith 0 1 (fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦
      (0 : EuclideanSpace ℝ (Fin (n + 1)))) (thickening r S) := fun _ _ _ _ ↦ by simp
  have hhol_pr := hSch (hell_K.mono_set (closedBall_subset_closedBall (by linarith)))
    (hKa.holderOnWith.mono hthick_K) h0_hol le_rfl hfu_mem
    (weak_poisson_energyFormH1_chart hd p hΩt u Uu (hTsmooth u).2) hr (hthick_K.trans hKΩ)
  have hKH_le : C_S * ((0 : ℝ≥0) * r ^ ((1 : ℝ≥0) - (2⁻¹ : ℝ≥0) : ℝ) +
      r ^ e₁ * (eLpNorm fu ⊤ (volume.restrict (thickening r S))).toReal +
      r ^ e₂ * ‖TauCeti.W1p.gradient Uu‖) ≤ A_H * M₀ := by
    simp only [NNReal.coe_zero, zero_mul, zero_add]
    have h1 := mul_le_mul_of_nonneg_left hfu_norm (Real.rpow_nonneg hr.le e₁)
    have h2 := mul_le_mul_of_nonneg_left hUu_grad (Real.rpow_nonneg hr.le e₂)
    exact (mul_le_mul_of_nonneg_left (show r ^ e₁ * _ + r ^ e₂ * _ ≤
      (r ^ e₁ * C_ρ + r ^ e₂ * (‖T‖ * C_H1)) * M₀ by linarith) hC_S).trans_eq
      (by dsimp [A_H]; ring)
  have hg_cont : ContinuousOn (∇ (u ∘ chartInvD (I := I) hd p)) Ω :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
      ((((u.contMDiff.comp_contMDiffOn ((contMDiffOn_extChartAt_symm (I := I) p).comp
        L.symm.contDiff.contMDiff.contMDiffOn hΩt)).of_le (natCast_le_infty 2)).contDiffOn
        ).continuousOn_fderiv_of_isOpen Ω.isOpen (by norm_num))
  have hx_S : L (extChartAt I p x) ∈ S := by
    obtain ⟨_, z, hz, hzx⟩ := hx.2
    exact (show L (extChartAt I p x) = z by rw [← hzx, L.apply_symm_apply]) ▸
      ball_subset_closedBall hz
  have hgrad_pt : ‖∇ (u ∘ chartInvD (I := I) hd p) (L (extChartAt I p x))‖ ≤ C_grad * M₀ :=
    (norm_chart_gradient_le_of_schauder hr ((closedBall_subset_closedBall (by linarith)).trans hKΩ)
      hg_cont (hTsmooth u).2 (by positivity) (by positivity)
      (hhol_pr.mono_const (Real.toNNReal_le_toNNReal hKH_le)) hUu_grad hx_S).trans_eq
      (by dsimp [C_grad]; ring)
  have hdiff_x : DifferentiableAt ℝ (u ∘ (extChartAt I p).symm) (extChartAt I p x) :=
    (((u.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := I) p)).of_le
      (natCast_le_infty 1)).contDiffOn.contDiffAt ((isOpen_extChartAt_target p).mem_nhds
      ((extChartAt I p).map_source hx.2.1))).differentiableAt one_ne_zero
  have hfd_bd : ‖fderiv ℝ (u ∘ (extChartAt I p).symm) (extChartAt I p x)‖ ≤
      ‖Lc‖ * (C_grad * M₀) :=
    (norm_fderiv_extChartAt_symm_le_norm_gradient hd p u x).trans
      (mul_le_mul_of_nonneg_left hgrad_pt (norm_nonneg Lc))
  calc ‖mgradient I u x‖
      ≤ 2 * ‖(fderiv ℝ (u ∘ (extChartAt I p).symm) (extChartAt I p x)).comp e_p‖ :=
        hV₀_sub hx.1 u hdiff_x
    _ ≤ 2 * (‖fderiv ℝ (u ∘ (extChartAt I p).symm) (extChartAt I p x)‖ * ‖e_p‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by norm_num)
    _ ≤ 2 * (‖Lc‖ * (C_grad * M₀) * ‖e_p‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfd_bd (norm_nonneg e_p))
          (by norm_num)
    _ = 2 * ‖e_p‖ * ‖Lc‖ * C_grad * M₀ := by ring

/-- Global uniform gradient estimate `‖∇u‖_{L^∞} ≤ C * sup |Δu|` for smooth zero-mean functions. -/
private lemma exists_global_norm_mgradient_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : C^∞⟮I, M; ℝ⟯) {M₀ : ℝ}, 0 ≤ M₀ →
      ∫ x, u x ∂riemannianVolume I M = 0 →
      (∀ y, |laplaceBeltrami I u y| ≤ M₀) → ∀ x : M, ‖mgradient I u x‖ ≤ C * M₀ := by
  cases hd : Module.finrank ℝ E with
  | zero =>
    have hsub : Subsingleton E := Module.finrank_zero_iff.1 hd
    refine ⟨0, le_rfl, fun u {M₀} _ _ _ x ↦ ?_⟩
    let _ : Subsingleton (TangentSpace I x) := hsub
    have h0 : mgradient I u x = 0 := Subsingleton.elim _ _
    simp [h0]
  | succ n =>
    choose U hU_open hpU C_loc hC_loc hbd using
      exists_local_norm_mgradient_le_of_finrank_succ (I := I) (M := M) hd
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open
      (fun x _ ↦ mem_iUnion.2 ⟨x, hpU x⟩)
    refine ⟨∑ p ∈ s, C_loc p, Finset.sum_nonneg fun p _ ↦ hC_loc p,
      fun u {M₀} hM₀ hint hΔ x ↦ ?_⟩
    obtain ⟨p, hp, hxU⟩ := mem_iUnion₂.1 (hs (mem_univ x))
    calc ‖mgradient I u x‖ ≤ C_loc p * M₀ := hbd p u hM₀ hint hΔ x hxU
      _ ≤ (∑ q ∈ s, C_loc q) * M₀ :=
          mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun q _ ↦ hC_loc q) hp) hM₀

end GradientBound

/-! ### Part 5: Smooth Parameter Dependence of Poisson Solutions -/

section ParametricFamily

private lemma exists_nhds_forall_abs_sub_le {M : Type*} [TopologicalSpace M] [CompactSpace M]
    {b : ℝ} {h : ℝ → M → ℝ} (hh_cont : ContinuousOn (Function.uncurry h) (Icc 0 b ×ˢ univ))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 b) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 t₀, ∀ s ∈ U ∩ Icc 0 b, ∀ x : M, |h s x - h t₀ x| ≤ ε := by
  have hloc : ∀ y : M, ∃ U ∈ 𝓝 t₀, ∃ V : Set M, IsOpen V ∧ y ∈ V ∧
      ∀ s ∈ U ∩ Icc 0 b, ∀ x ∈ V, |h s x - h t₀ x| ≤ ε := by
    intro y
    have hW_nhds : {q : ℝ × M | dist (Function.uncurry h q) (h t₀ y) < ε / 2} ∈
        𝓝[Icc 0 b ×ˢ univ] (t₀, y) :=
      (Metric.tendsto_nhds.1 (hh_cont (t₀, y) ⟨ht₀, mem_univ y⟩).tendsto) (ε / 2) (half_pos hε)
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hW_nhds
    obtain ⟨W₀, hW₀, hW_sub⟩ := hW_nhds
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hW₀
    obtain ⟨U, hU, V₀, hV₀, hUV⟩ := hW₀
    obtain ⟨V, hV_sub, hV_open, hyV⟩ := mem_nhds_iff.1 hV₀
    refine ⟨U, hU, V, hV_open, hyV, fun s hs x hx ↦ ?_⟩
    have h1 : |h s x - h t₀ y| < ε / 2 := by
      simpa [Real.dist_eq] using hW_sub (a := (s, x)) ⟨hUV ⟨hs.1, hV_sub hx⟩, hs.2, mem_univ x⟩
    have h2 : |h t₀ x - h t₀ y| < ε / 2 := by
      simpa [Real.dist_eq] using
        hW_sub (a := (t₀, x)) ⟨hUV ⟨mem_of_mem_nhds hU, hV_sub hx⟩, ht₀, mem_univ x⟩
    linarith [abs_sub_le (h s x) (h t₀ y) (h t₀ x), abs_sub_comm (h t₀ x) (h t₀ y)]
  choose U hU V hV_open hyV hbd using hloc
  obtain ⟨s, hs⟩ :=
    isCompact_univ.elim_finite_subcover V hV_open (fun x _ ↦ mem_iUnion.2 ⟨x, hyV x⟩)
  refine ⟨⋂ y ∈ s, U y, (Filter.biInter_finset_mem s).2 fun y _ ↦ hU y, fun t ht x ↦ ?_⟩
  obtain ⟨y, hy, hxV⟩ := mem_iUnion₂.1 (hs (mem_univ x))
  exact hbd y t ⟨mem_iInter₂.1 ht.1 y hy, ht.2⟩ x hxV

private lemma exists_ball_forall_slope_sub_le {M : Type*} [TopologicalSpace M] [CompactSpace M]
    {b : ℝ} {h h' : ℝ → M → ℝ}
    (hh'_cont : ContinuousOn (Function.uncurry h') (Ioo 0 b ×ˢ univ))
    (hh_deriv : ∀ t ∈ Ioo 0 b, ∀ x : M, HasDerivAt (fun τ ↦ h τ x) (h' t x) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 b) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ball t₀ δ ⊆ Ioo 0 b ∧
      ∀ s ∈ ball t₀ δ, s ≠ t₀ → ∀ x : M, |(s - t₀)⁻¹ * (h s x - h t₀ x) - h' t₀ x| ≤ ε := by
  have hloc : ∀ y : M, ∃ δ > 0, ball t₀ δ ⊆ Ioo 0 b ∧ ∃ V : Set M, IsOpen V ∧ y ∈ V ∧
      ∀ τ ∈ ball t₀ δ, ∀ x ∈ V, |h' τ x - h' t₀ x| ≤ ε := by
    intro y
    have hW_nhds : {q : ℝ × M | dist (Function.uncurry h' q) (h' t₀ y) < ε / 2} ∈ 𝓝 (t₀, y) :=
      (Metric.tendsto_nhds.1 (hh'_cont.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        (show (t₀, y) ∈ Ioo 0 b ×ˢ univ from ⟨ht₀, mem_univ y⟩))).tendsto)
        (ε / 2) (half_pos hε)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hW_nhds
    obtain ⟨U, hU, V₀, hV₀, hUV⟩ := hW_nhds
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU (isOpen_Ioo.mem_nhds ht₀))
    obtain ⟨V, hV_sub, hV_open, hyV⟩ := mem_nhds_iff.1 hV₀
    refine ⟨δ, hδ, fun τ hτ ↦ (hball hτ).2, V, hV_open, hyV, fun τ hτ x hx ↦ ?_⟩
    have h1 : |h' τ x - h' t₀ y| < ε / 2 := by
      simpa [Real.dist_eq] using hUV (a := (τ, x)) ⟨(hball hτ).1, hV_sub hx⟩
    have h2 : |h' t₀ x - h' t₀ y| < ε / 2 := by
      simpa [Real.dist_eq] using hUV (a := (t₀, x)) ⟨(hball (mem_ball_self hδ)).1, hV_sub hx⟩
    linarith [abs_sub_le (h' τ x) (h' t₀ y) (h' t₀ x), abs_sub_comm (h' t₀ x) (h' t₀ y)]
  choose δ hδ _ V hV_open hyV hbd using hloc
  obtain ⟨s, hs⟩ :=
    isCompact_univ.elim_finite_subcover V hV_open (fun x _ ↦ mem_iUnion.2 ⟨x, hyV x⟩)
  obtain ⟨δ₀, hδ₀, hδ₀_sub, hδ₀_le⟩ :
      ∃ δ₀ > 0, ball t₀ δ₀ ⊆ Ioo 0 b ∧ ∀ y ∈ s, δ₀ ≤ δ y := by
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.1 isOpen_Ioo t₀ ht₀
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · exact ⟨δ₁, hδ₁, hball₁, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    · refine ⟨(s.inf' hs_ne δ) ⊓ δ₁, lt_min ((Finset.lt_inf'_iff hs_ne).2 fun y _ ↦ hδ y) hδ₁,
        (ball_subset_ball (min_le_right _ _)).trans hball₁,
        fun y hy ↦ (min_le_left _ _).trans (Finset.inf'_le δ hy)⟩
  refine ⟨δ₀, hδ₀, hδ₀_sub, fun t ht hne x ↦ ?_⟩
  let φ : ℝ → ℝ := fun τ ↦ h τ x - τ * h' t₀ x
  have hφ_deriv : ∀ τ ∈ ball t₀ δ₀, HasDerivAt φ (h' τ x - h' t₀ x) τ := fun τ hτ ↦ by
    simpa only [one_mul] using
      (hh_deriv τ (hδ₀_sub hτ) x).fun_sub ((hasDerivAt_id' τ).mul_const (h' t₀ x))
  have hφ_bd : ∀ τ ∈ ball t₀ δ₀, ‖h' τ x - h' t₀ x‖ ≤ ε := fun τ hτ ↦ by
    obtain ⟨y, hy, hxV⟩ := mem_iUnion₂.1 (hs (mem_univ x))
    rw [Real.norm_eq_abs]; exact hbd y τ (ball_subset_ball (hδ₀_le y hy) hτ) x hxV
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun τ hτ ↦ (hφ_deriv τ hτ).hasDerivWithinAt) hφ_bd (convex_ball t₀ δ₀) (mem_ball_self hδ₀) ht
  have hphi_sub : φ t - φ t₀ = h t x - h t₀ x - (t - t₀) * h' t₀ x := by dsimp [φ]; ring
  rw [hphi_sub, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hdiv : |(t - t₀)⁻¹ * (h t x - h t₀ x) - h' t₀ x| =
      |h t x - h t₀ x - (t - t₀) * h' t₀ x| / |t - t₀| := by
    rw [← abs_div]; congr 1; field_simp [sub_ne_zero.2 hne]
  rw [hdiv, div_le_iff₀ (abs_pos.2 (sub_ne_zero.2 hne))]; linarith

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Smooth parameter dependence for the Poisson equation on a closed Riemannian manifold.**
Given a smooth one-parameter family of zero-mean functions `h : ℝ → M → ℝ` on `[0, b]` with time
derivative `h'` on `(0, b)`, there exists a family `f : ℝ → M → ℝ` of smooth zero-mean solutions to
`laplaceBeltrami I (f t) = h t` for all `t ∈ [0, b]` such that `(t, x) ↦ ‖mgradient I (f t) x‖ ^ 2`
is jointly continuous on `[0, b] × M` and has time derivative
`2 ⟪mgradient I (f t) x, mgradient I ψ x⟫` at every `(t, x) ∈ (0, b) × M` whenever `ψ` is smooth
and solves `laplaceBeltrami I ψ = h' t`. -/
theorem exists_parametric_poisson_family {b : ℝ} {h h' : ℝ → M → ℝ}
    (hh_cont : ContinuousOn (Function.uncurry h) (Icc 0 b ×ˢ Set.univ))
    (hh_slice : ∀ t ∈ Icc 0 b, ContMDiff I 𝓘(ℝ) ∞ (h t))
    (hh'_cont : ContinuousOn (Function.uncurry h') (Ioo 0 b ×ˢ Set.univ))
    (hh_deriv : ∀ t ∈ Ioo 0 b, ∀ x : M, HasDerivAt (fun τ ↦ h τ x) (h' t x) t)
    (hh_mean : ∀ t ∈ Icc 0 b, ∫ x, h t x ∂riemannianVolume I M = 0) :
    ∃ f : ℝ → M → ℝ,
      (∀ t ∈ Icc 0 b, ContMDiff I 𝓘(ℝ) ∞ (f t)) ∧
      (∀ t ∈ Icc 0 b, ∫ x, f t x ∂riemannianVolume I M = 0) ∧
      (∀ t ∈ Icc 0 b, ∀ x : M, laplaceBeltrami I (f t) x = h t x) ∧
      ContinuousOn (fun q : ℝ × M ↦ ‖mgradient I (f q.1) q.2‖ ^ 2) (Icc 0 b ×ˢ Set.univ) ∧
      (∀ t ∈ Ioo 0 b, ∀ (ψ : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ ψ →
        (∀ x : M, laplaceBeltrami I ψ x = h' t x) → ∀ x : M,
          HasDerivAt (fun τ ↦ ‖mgradient I (f τ) x‖ ^ 2)
            (2 * inner ℝ (mgradient I (f t) x) (mgradient I ψ x)) t) := by
  classical
  let f : ℝ → M → ℝ := fun t ↦
    if ht : t ∈ Icc 0 b then
      (exists_unique_zeroMean_poisson_smooth (I := I) (hh_slice t ht) (hh_mean t ht)).choose
    else 0
  have hf_spec : ∀ t ∈ Icc 0 b, ContMDiff I 𝓘(ℝ) ∞ (f t) ∧
      ∫ x, f t x ∂riemannianVolume I M = 0 ∧ ∀ x, laplaceBeltrami I (f t) x = h t x := by
    intro t ht
    have hft : f t =
        (exists_unique_zeroMean_poisson_smooth (I := I) (hh_slice t ht) (hh_mean t ht)).choose := by
      simp only [f, ht, ↓reduceDIte]
    rw [hft]
    exact (exists_unique_zeroMean_poisson_smooth (I := I) (hh_slice t ht)
      (hh_mean t ht)).choose_spec.1
  obtain ⟨C, hC, hgrad_bd⟩ := exists_global_norm_mgradient_le (I := I) (M := M)
  have hci : ∀ {g : M → ℝ}, Continuous g → Integrable g (riemannianVolume I M) := fun hg ↦
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨f, fun t ht ↦ (hf_spec t ht).1, fun t ht ↦ (hf_spec t ht).2.1,
    fun t ht ↦ (hf_spec t ht).2.2, ?_, ?_⟩
  · have hcont_norm : ContinuousOn (fun q : ℝ × M ↦ ‖mgradient I (f q.1) q.2‖)
        (Icc 0 b ×ˢ univ) := by
      intro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
      rw [ContinuousWithinAt, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨U, hU, hU_bd⟩ := exists_nhds_forall_abs_sub_le hh_cont ht₀
        (show 0 < ε / (2 * (C + 1)) by positivity)
      have hx₀_cont : ContinuousAt (fun x : M ↦ ‖mgradient I (f t₀) x‖) x₀ :=
        (continuous_norm_mgradient ((hf_spec t₀ ht₀).1.of_le (natCast_le_infty 1))).continuousAt
      obtain ⟨V, hV_sub, hV_open, hx₀V⟩ := mem_nhds_iff.1
        ((Metric.tendsto_nhds.1 hx₀_cont.tendsto) (ε / 2) (half_pos hε))
      refine Filter.mem_of_superset
        (inter_mem_nhdsWithin (Icc 0 b ×ˢ univ) (prod_mem_nhds hU (hV_open.mem_nhds hx₀V))) ?_
      rintro ⟨s, x⟩ ⟨⟨hs, _⟩, hsU, hxV⟩
      let u : C^∞⟮I, M; ℝ⟯ := ⟨fun y ↦ f s y - f t₀ y, (hf_spec s hs).1.sub (hf_spec t₀ ht₀).1⟩
      have hu_int : ∫ y, u y ∂riemannianVolume I M = 0 := by
        change ∫ y, (f s y - f t₀ y) ∂riemannianVolume I M = 0
        rw [integral_sub (hci (hf_spec s hs).1.continuous) (hci (hf_spec t₀ ht₀).1.continuous),
          (hf_spec s hs).2.1, (hf_spec t₀ ht₀).2.1, sub_self]
      have hu_Δ : ∀ y, |laplaceBeltrami I u y| ≤ ε / (2 * (C + 1)) := fun y ↦ by
        change |laplaceBeltrami I (f s - f t₀) y| ≤ _
        rw [laplaceBeltrami_sub I ((hf_spec s hs).1.of_le (natCast_le_infty 2))
          ((hf_spec t₀ ht₀).1.of_le (natCast_le_infty 2)),
          (hf_spec s hs).2.2 y, (hf_spec t₀ ht₀).2.2 y]
        exact hU_bd s ⟨hsU, hs⟩ y
      have hdiff_grad : ‖mgradient I (f s) x - mgradient I (f t₀) x‖ ≤ C * (ε / (2 * (C + 1))) := by
        have hu_fun : (u : M → ℝ) = f s + -f t₀ := funext fun y ↦ sub_eq_add_neg _ _
        have hneg : MDifferentiable I 𝓘(ℝ) (-f t₀) :=
          (hf_spec t₀ ht₀).1.neg.mdifferentiable (by simp)
        have hsub_g : mgradient I u x = mgradient I (f s) x - mgradient I (f t₀) x := by
          rw [hu_fun, mgradient_add (I := I) (g := -f t₀)
            ((hf_spec s hs).1.mdifferentiable (by simp)) hneg, Pi.add_apply, mgradient_neg,
            sub_eq_add_neg]
        rw [← hsub_g]
        exact hgrad_bd u (by positivity) hu_int hu_Δ x
      have h1 : |‖mgradient I (f s) x‖ - ‖mgradient I (f t₀) x‖| ≤ C * (ε / (2 * (C + 1))) :=
        (abs_norm_sub_norm_le _ _).trans hdiff_grad
      have h2 : |‖mgradient I (f t₀) x‖ - ‖mgradient I (f t₀) x₀‖| < ε / 2 := by
        simpa [Real.dist_eq] using hV_sub hxV
      have hC_lt : C * (ε / (2 * (C + 1))) < ε / 2 := by
        have hposC : (0 : ℝ) < C + 1 := by linarith
        have hlt1 : C / (C + 1) < 1 := (div_lt_one hposC).2 (by linarith)
        calc C * (ε / (2 * (C + 1))) = (C / (C + 1)) * (ε / 2) := by field_simp [hposC.ne']
          _ < 1 * (ε / 2) := mul_lt_mul_of_pos_right hlt1 (half_pos hε)
          _ = ε / 2 := one_mul _
      change dist ‖mgradient I (f s) x‖ ‖mgradient I (f t₀) x₀‖ < ε
      rw [Real.dist_eq]
      linarith [abs_sub_le ‖mgradient I (f s) x‖ ‖mgradient I (f t₀) x‖ ‖mgradient I (f t₀) x₀‖]
    exact hcont_norm.pow 2
  · intro t ht ψ hψ hψΔ x
    have hvol_pos : 0 < (riemannianVolume I M).real univ :=
      ENNReal.toReal_pos (isOpen_univ.measure_pos _ ⟨x, mem_univ x⟩).ne' (measure_ne_top _ _)
    let cψ : ℝ := ((riemannianVolume I M).real univ)⁻¹ * ∫ y, ψ y ∂riemannianVolume I M
    let ψ₀ : M → ℝ := fun y ↦ ψ y - cψ
    have hψ₀_sm : ContMDiff I 𝓘(ℝ) ∞ ψ₀ := hψ.sub contMDiff_const
    have hψ₀_int : ∫ y, ψ₀ y ∂riemannianVolume I M = 0 := by
      rw [integral_sub (hci hψ.continuous) (hci continuous_const), integral_const, smul_eq_mul]
      dsimp [cψ]; field_simp [hvol_pos.ne']; ring
    have hψ₀_Δ : ∀ y, laplaceBeltrami I ψ₀ y = h' t y := fun y ↦ by
      change laplaceBeltrami I (ψ - fun _ ↦ cψ) y = h' t y
      rw [laplaceBeltrami_sub I (hψ.of_le (natCast_le_infty 2)) contMDiff_const y,
        laplaceBeltrami_const, sub_zero, hψΔ y]
    have hψ₀_grad : mgradient I ψ₀ x = mgradient I ψ x := by
      have hfun : ψ₀ = ψ + fun _ ↦ -cψ := funext fun y ↦ sub_eq_add_neg _ _
      rw [hfun, mgradient_add (I := I) (hψ.mdifferentiable (by simp))
        ((contMDiff_const (n := ∞)).mdifferentiable (by simp)), Pi.add_apply, mgradient_const,
        Pi.zero_apply, add_zero]
    have hgrad_deriv : HasDerivAt (fun τ ↦ mgradient I (f τ) x) (mgradient I ψ₀ x) t := by
      rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hball_sub, hslope_bd⟩ := exists_ball_forall_slope_sub_le hh'_cont
        hh_deriv ht (show 0 < ε / (C + 1) by positivity)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      refine ⟨δ, hδ, fun s hs hne ↦ ?_⟩
      have hs_Ioo : s ∈ Ioo 0 b := hball_sub hs
      have hs_Icc : s ∈ Icc 0 b := Ioo_subset_Icc_self hs_Ioo
      have ht_Icc : t ∈ Icc 0 b := Ioo_subset_Icc_self ht
      let w : C^∞⟮I, M; ℝ⟯ :=
        ⟨fun y ↦ (s - t)⁻¹ * (f s y - f t y) - ψ₀ y,
          (contMDiff_const.mul ((hf_spec s hs_Icc).1.sub (hf_spec t ht_Icc).1)).sub hψ₀_sm⟩
      have hw_int : ∫ y, w y ∂riemannianVolume I M = 0 := by
        change ∫ y, ((s - t)⁻¹ * (f s y - f t y) - ψ₀ y) ∂riemannianVolume I M = 0
        rw [integral_sub (hci (g := fun y ↦ (s - t)⁻¹ * (f s y - f t y))
            (continuous_const.mul ((hf_spec s hs_Icc).1.continuous.sub
              (hf_spec t ht_Icc).1.continuous))) (hci hψ₀_sm.continuous),
          integral_const_mul,
          integral_sub (hci (hf_spec s hs_Icc).1.continuous) (hci (hf_spec t ht_Icc).1.continuous),
          (hf_spec s hs_Icc).2.1, (hf_spec t ht_Icc).2.1, hψ₀_int]; ring
      have hw_Δ : ∀ y, |laplaceBeltrami I w y| ≤ ε / (C + 1) := fun y ↦ by
        have h1 : laplaceBeltrami I w y = (s - t)⁻¹ * (h s y - h t y) - h' t y := by
          have hsub : (w : M → ℝ) = ((s - t)⁻¹ • (f s - f t)) - ψ₀ := rfl
          have hsm : ContMDiff I 𝓘(ℝ) 2 ((s - t)⁻¹ • (f s - f t)) :=
            (contMDiff_const.mul ((hf_spec s hs_Icc).1.sub (hf_spec t ht_Icc).1)).of_le
              (natCast_le_infty 2)
          have hfd2 : ContMDiff I 𝓘(ℝ) 2 (f s - f t) :=
            ((hf_spec s hs_Icc).1.sub (hf_spec t ht_Icc).1).of_le (natCast_le_infty 2)
          rw [hsub, laplaceBeltrami_sub I hsm (hψ₀_sm.of_le (natCast_le_infty 2)) y,
            laplaceBeltrami_smul I (s - t)⁻¹ (f := f s - f t) hfd2 y,
            laplaceBeltrami_sub I ((hf_spec s hs_Icc).1.of_le (natCast_le_infty 2))
              ((hf_spec t ht_Icc).1.of_le (natCast_le_infty 2)) y,
            (hf_spec s hs_Icc).2.2 y, (hf_spec t ht_Icc).2.2 y, hψ₀_Δ y]
        rw [h1]; exact hslope_bd s hs hne y
      have hw_grad : mgradient I w x =
          slope (fun τ ↦ mgradient I (f τ) x) t s - mgradient I ψ₀ x := by
        have hsub : (w : M → ℝ) = ((s - t)⁻¹ • (f s + -f t)) + -ψ₀ := funext fun y ↦ by
          change (s - t)⁻¹ * (f s y - f t y) - ψ₀ y = (s - t)⁻¹ * (f s y + -f t y) + -ψ₀ y; ring
        have hsm : MDifferentiable I 𝓘(ℝ) ((s - t)⁻¹ • (f s + -f t)) :=
          (contMDiff_const.mul ((hf_spec s hs_Icc).1.add (hf_spec t ht_Icc).1.neg)).mdifferentiable
            (by simp)
        have hneg_ψ₀ : MDifferentiable I 𝓘(ℝ) (-ψ₀) := hψ₀_sm.neg.mdifferentiable (by simp)
        have hneg_ft : MDifferentiable I 𝓘(ℝ) (-f t) :=
          (hf_spec t ht_Icc).1.neg.mdifferentiable (by simp)
        rw [hsub, mgradient_add (I := I) (g := -ψ₀) hsm hneg_ψ₀, Pi.add_apply,
          mgradient_smul (I := I) (f := f s + -f t), Pi.smul_apply,
          mgradient_add (I := I) (g := -f t) ((hf_spec s hs_Icc).1.mdifferentiable (by simp))
            hneg_ft, Pi.add_apply, mgradient_neg, mgradient_neg, slope_def_module]
        simp only [sub_eq_add_neg]
      rw [dist_eq_norm, ← hw_grad]
      calc ‖mgradient I w x‖ ≤ C * (ε / (C + 1)) := hgrad_bd w (by positivity) hw_int hw_Δ x
        _ < ε := by
          have h1 : 0 < C + 1 := by linarith
          rw [mul_div_assoc', div_lt_iff₀ h1]; nlinarith
    have hinner := hgrad_deriv.inner ℝ hgrad_deriv
    have heq_fun : (fun τ ↦ ⟪mgradient I (f τ) x, mgradient I (f τ) x⟫_ℝ) =
        fun τ ↦ ‖mgradient I (f τ) x‖ ^ 2 := funext fun _ ↦ real_inner_self_eq_norm_sq _
    have heq_val : ⟪mgradient I (f t) x, mgradient I ψ₀ x⟫_ℝ +
        ⟪mgradient I ψ₀ x, mgradient I (f t) x⟫_ℝ =
        2 * ⟪mgradient I (f t) x, mgradient I ψ x⟫_ℝ := by
      rw [hψ₀_grad, real_inner_comm (mgradient I ψ x), two_mul]
    rwa [heq_fun, heq_val] at hinner
end ParametricFamily
end PaperLib.Manifold
