module

public import PaperLib.Analysis.PDE.HomogeneousNavierStokes

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder

/-!
# Weak Stationary Navier–Stokes Equations, Convective Skew-Symmetry, and the Liouville Conjecture

This module develops the weak solenoidal formulation of the unforced three-dimensional stationary
incompressible Navier–Stokes equations, the almost-everywhere vanishing trace of weak Fréchet
derivatives of weakly divergence-free fields, the equivalence of advective and conservative weak
convection under critical $L^6 \cap \dot{H}^1$ regularity, the consistency of classical and weak
stationary solutions, the canonical three-dimensional stationary Navier–Stokes Liouville
conjecture in $\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$, and the planar Couette shear sharpness
witness under standard Lean axioms.

## Main declarations

* `IncompressibleNavierStokes.IsWeakStationaryNavierStokes3D`,
  `IncompressibleNavierStokes.isWeakStationaryNavierStokes3D_zero`: weak solenoidal formulation of
  the unforced three-dimensional stationary Navier–Stokes system and trivial solution.
* `IncompressibleNavierStokes.ae_trace_eq_zero_of_isSolenoidalOn`: almost-everywhere
  vanishing trace $\mathrm{tr}(D v(x)) = 0$ for weakly solenoidal vector fields on
  $\mathbb{R}^3$.
* `IncompressibleNavierStokes.integral_weakConvection_eq_neg_fderiv_test`,
  `IncompressibleNavierStokes.IsClassicalStationaryNavierStokes3D.isWeakStationaryNavierStokes3D`:
  convective integration by parts in $L^6 \cap \dot{H}^1$ and classical–weak consistency.
* `IncompressibleNavierStokes.StationaryNavierStokesLiouvilleConjecture`,
  `IncompressibleNavierStokes.StationaryNavierStokesLiouvilleConjecture.eq_zero`: the open
  three-dimensional stationary Navier–Stokes Liouville conjecture in
  $\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$.
* `IncompressibleNavierStokes.shearFlow3D`,
  `IncompressibleNavierStokes.isClassicalStationaryNavierStokes3D_shearFlow3D`,
  `IncompressibleNavierStokes.isWeakStationaryNavierStokes3D_shearFlow3D`,
  `IncompressibleNavierStokes.not_memDotH1Vec3_shearFlow3D`: linear planar Couette shear sharpness
  witness solving the stationary system while failing $\dot{H}^1$ integrability and cocompact decay.

## References

* Raúl Fierro, Gastón Vergara-Hermosilla, *Remarks on a Liouville-type theorem by Chae and Wolf
  for stationary Navier-Stokes equations*, arXiv:2609.06013 (2026) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

namespace IncompressibleNavierStokes

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

local notation "Euc3" => EuclideanSpace ℝ (Fin 3)

private lemma volume_restrict_top_euc3 :
    (volume : Measure Euc3).restrict (⊤ : Opens Euc3) = volume :=
  Measure.restrict_univ

private lemma euc3_eq_sum_single (y : Euc3) :
    y = ∑ i : Fin 3, (y i) • EuclideanSpace.single i (1 : ℝ) := by
  simpa [EuclideanSpace.basisFun_apply] using ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr y).symm

private lemma integrable_fin3_sum {f : Fin 3 → Euc3 → ℝ}
    (hf : ∀ i, Integrable (f i) volume) : Integrable (fun x ↦ ∑ i : Fin 3, f i x) volume := by
  have h : (fun x ↦ ∑ i : Fin 3, f i x) = f 0 + f 1 + f 2 := by ext x; simp [Fin.sum_univ_three]
  exact h ▸ ((hf 0).add (hf 1)).add (hf 2)

private lemma integral_fin3_sum {f : Fin 3 → Euc3 → ℝ}
    (hf : ∀ i, Integrable (f i) volume) :
    ∫ x, (∑ i : Fin 3, f i x) = ∑ i : Fin 3, ∫ x, f i x := by
  have h01 : Integrable (fun x ↦ f 0 x + f 1 x) volume :=
    (show (fun x ↦ f 0 x + f 1 x) = f 0 + f 1 by ext x; simp) ▸ (hf 0).add (hf 1)
  simp only [Fin.sum_univ_three]
  rw [integral_add h01 (hf 2), integral_add (hf 0) (hf 1)]

/-! ### Weak stationary Navier–Stokes solutions and convective skew-symmetry -/

section WeakStationary

/-- Weak solenoidal solutions $v \in L^2_{\mathrm{loc}}(\mathbb{R}^3; \mathbb{R}^3)$ of the
unforced three-dimensional stationary Navier–Stokes system tested against classically
divergence-free smooth compactly supported vector fields
$\varphi \in \mathcal{D}(\mathbb{R}^3, \mathbb{R}^3)$. -/
def IsWeakStationaryNavierStokes3D
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  TauCeti.IsSolenoidalOn volume ⊤ v ∧
  LocallyIntegrable (fun x ↦ ‖v x‖ ^ 2) volume ∧
  ∃ Dv : EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
    TauCeti.HasWeakFDerivOn volume ⊤ v Dv ∧
    LocallyIntegrable Dv volume ∧
    ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), EuclideanSpace ℝ (Fin 3)),
      TauCeti.PDE.IsClassicalDivergenceFreeOn Set.univ (φ : _ → _) →
      (∫ x, ∑ i : Fin 3, ∑ j : Fin 3,
          (Dv x (EuclideanSpace.single j 1) i) *
            (fderiv ℝ (φ : _ → _) x (EuclideanSpace.single j 1) i)) -
        (∫ x, ⟪fderiv ℝ (φ : _ → _) x (v x), v x⟫_ℝ) = 0

theorem isWeakStationaryNavierStokes3D_def
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsWeakStationaryNavierStokes3D v =
      (TauCeti.IsSolenoidalOn volume ⊤ v ∧
        LocallyIntegrable (fun x ↦ ‖v x‖ ^ 2) volume ∧
        ∃ Dv : EuclideanSpace ℝ (Fin 3) →
            (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
          TauCeti.HasWeakFDerivOn volume ⊤ v Dv ∧
          LocallyIntegrable Dv volume ∧
          ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), EuclideanSpace ℝ (Fin 3)),
            TauCeti.PDE.IsClassicalDivergenceFreeOn Set.univ (φ : _ → _) →
            (∫ x, ∑ i : Fin 3, ∑ j : Fin 3,
                (Dv x (EuclideanSpace.single j 1) i) *
                  (fderiv ℝ (φ : _ → _) x (EuclideanSpace.single j 1) i)) -
              (∫ x, ⟪fderiv ℝ (φ : _ → _) x (v x), v x⟫_ℝ) = 0) := by rfl

@[simp, grind =]
theorem isWeakStationaryNavierStokes3D_iff
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} :
    IsWeakStationaryNavierStokes3D v ↔
      TauCeti.IsSolenoidalOn volume ⊤ v ∧
        LocallyIntegrable (fun x ↦ ‖v x‖ ^ 2) volume ∧
        ∃ Dv : EuclideanSpace ℝ (Fin 3) →
            (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
          TauCeti.HasWeakFDerivOn volume ⊤ v Dv ∧
          LocallyIntegrable Dv volume ∧
          ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), EuclideanSpace ℝ (Fin 3)),
            TauCeti.PDE.IsClassicalDivergenceFreeOn Set.univ (φ : _ → _) →
            (∫ x, ∑ i : Fin 3, ∑ j : Fin 3,
                (Dv x (EuclideanSpace.single j 1) i) *
                  (fderiv ℝ (φ : _ → _) x (EuclideanSpace.single j 1) i)) -
              (∫ x, ⟪fderiv ℝ (φ : _ → _) x (v x), v x⟫_ℝ) = 0 := by rfl

/-- The zero vector field is a weak stationary Navier–Stokes solution on $\mathbb{R}^3$. -/
theorem isWeakStationaryNavierStokes3D_zero :
    IsWeakStationaryNavierStokes3D 0 := by
  refine ⟨TauCeti.IsSolenoidalOn.zero, ?_, 0, TauCeti.hasWeakFDerivOn_zero,
    locallyIntegrable_const 0, fun _ _ ↦ by simp⟩
  simpa using (locallyIntegrable_const (0 : ℝ))

private lemma memLp_of_continuous_isCompact {F : Type*} [NormedAddCommGroup F]
    {f : Euc3 → F} (hf : Continuous f) {K : Set Euc3} (hK : IsCompact K) (p : ℝ≥0∞) :
    MemLp f p (volume.restrict K) := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK.measure_lt_top]⟩
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx using hM x hx

private lemma memLp_bilin_of_continuous_right
    {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : F →L[ℝ] G →L[ℝ] H) {f : Euc3 → F} {g : Euc3 → G} {K : Set Euc3}
    (hK : IsCompact K) {p : ℝ≥0∞} (hf : MemLp f p (volume.restrict K)) (hg : Continuous g) :
    MemLp (fun x ↦ B (f x) (g x)) p (volume.restrict K) := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine MemLp.mono' (hf.norm.const_mul (‖B‖ * max M 0))
    (B.continuous₂.comp_aestronglyMeasurable₂ hf.aestronglyMeasurable hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  calc ‖B (f x) (g x)‖ ≤ ‖B‖ * ‖f x‖ * ‖g x‖ := B.le_opNorm₂ (f x) (g x)
    _ ≤ ‖B‖ * ‖f x‖ * max M 0 :=
        mul_le_mul_of_nonneg_left ((hM x hx).trans (le_max_left _ _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (‖B‖ * max M 0) * ‖f x‖ := by ring

private lemma ennreal_inv_six_two_le :
    (6 : ℝ≥0∞)⁻¹ + (6 : ℝ≥0∞)⁻¹ ≤ 1 ∧
      (2 : ℝ≥0∞)⁻¹ + (6 : ℝ≥0∞)⁻¹ ≤ 1 ∧
      (6 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ ≤ 1 := by
  have h6 : (6 : ℝ≥0∞) = ((6 : ℝ≥0) : ℝ≥0∞) := rfl
  have h2 : (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) := rfl
  have h1 : (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) := rfl
  rw [h6, h2, h1, ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num)]
  simp only [← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast; norm_num

/-- Every weakly solenoidal vector field on $\mathbb{R}^3$ admitting a weak Fréchet derivative
$D v$ has vanishing operator trace $\mathrm{tr}(D v(x)) = 0$ almost everywhere. -/
theorem ae_trace_eq_zero_of_isSolenoidalOn
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Dv : EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))}
    (hdiv : TauCeti.IsSolenoidalOn volume ⊤ v)
    (hDv : TauCeti.HasWeakFDerivOn volume ⊤ v Dv) :
    ∀ᵐ x ∂volume,
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
        (Dv x : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 0 := by
  have h := hDv.hasWeakDivergenceOn.ae_eq (TauCeti.isSolenoidalOn_iff_hasWeakDivergenceOn.mp hdiv)
  rw [volume_restrict_top_euc3] at h
  filter_upwards [h] with x hx
  exact hx

private lemma integral_weakConvection_eq_neg_of_memLp_compact
    {v : Euc3 → Euc3} {Dv : Euc3 → (Euc3 →L[ℝ] Euc3)}
    (hdiv : TauCeti.IsSolenoidalOn volume ⊤ v)
    (hDv : TauCeti.HasWeakFDerivOn volume ⊤ v Dv)
    (hv_loc : ∀ K : Set Euc3, IsCompact K → MemLp v 6 (volume.restrict K))
    (hDv_loc : ∀ K : Set Euc3, IsCompact K → MemLp Dv 2 (volume.restrict K))
    (φ : 𝓓((⊤ : Opens Euc3), Euc3)) :
    ∫ x, ⟪Dv x (v x), (φ : Euc3 → Euc3) x⟫_ℝ =
      -∫ x, ⟪fderiv ℝ (φ : Euc3 → Euc3) x (v x), v x⟫_ℝ := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩
  have hφ_cd : ContDiff ℝ ∞ (φ : Euc3 → Euc3) := φ.contDiff
  have hDφ_cont : Continuous (fderiv ℝ (φ : Euc3 → Euc3)) := hφ_cd.continuous_fderiv (by simp)
  have hφ_weak : TauCeti.HasWeakFDerivOn volume ⊤ (φ : Euc3 → Euc3)
      (fderiv ℝ (φ : Euc3 → Euc3)) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn
      (hDφ_cont.locallyIntegrable.locallyIntegrableOn (⊤ : Opens Euc3))
      fun x _ ↦ hφ_cd.differentiable (by simp) x
  let B₁ : Euc3 →L[ℝ] Euc3 →L[ℝ] ℝ := innerSL ℝ
  have hψ_weak := hDv.bilin_of_memLp B₁ (p := 6) (p' := 2) (q := 6) (q' := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ennreal_inv_six_two_le.1 ennreal_inv_six_two_le.2.1 ennreal_inv_six_two_le.1 hφ_weak
    (fun K hK _ ↦ hv_loc K hK) (fun K hK _ ↦ hDv_loc K hK)
    (fun K hK _ ↦ memLp_of_continuous_isCompact φ.continuous hK 6)
    (fun K hK _ ↦ memLp_of_continuous_isCompact hDφ_cont hK 6)
  set ψ : Euc3 → ℝ := fun x ↦ B₁ (v x) ((φ : Euc3 → Euc3) x)
  set Dψ : Euc3 → (Euc3 →L[ℝ] ℝ) := fun x ↦
    B₁.precompL Euc3 (Dv x) ((φ : Euc3 → Euc3) x) +
      B₁.precompR Euc3 (v x) (fderiv ℝ (φ : Euc3 → Euc3) x)
  have hψ_lp : ∀ K : Set Euc3, IsCompact K → K ⊆ (⊤ : Opens Euc3) →
      MemLp ψ 6 (volume.restrict K) := fun K hK _ ↦
    memLp_bilin_of_continuous_right B₁ hK (hv_loc K hK) φ.continuous
  have hDψ_lp : ∀ K : Set Euc3, IsCompact K → K ⊆ (⊤ : Opens Euc3) →
      MemLp Dψ 2 (volume.restrict K) := by
    intro K hK _
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK.measure_lt_top]⟩
    have hv2 : MemLp v 2 (volume.restrict K) := (hv_loc K hK).mono_exponent (by norm_num)
    exact (memLp_bilin_of_continuous_right (B₁.precompL Euc3) hK (hDv_loc K hK) φ.continuous).add
      (memLp_bilin_of_continuous_right (B₁.precompR Euc3) hK hv2 hDφ_cont)
  let B₂ : ℝ →L[ℝ] Euc3 →L[ℝ] Euc3 := ContinuousLinearMap.lsmul ℝ ℝ
  have hw_weak := hψ_weak.bilin_of_memLp B₂ (p := 6) (p' := 2) (q := 6) (q' := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ennreal_inv_six_two_le.1 ennreal_inv_six_two_le.2.1 ennreal_inv_six_two_le.2.2 hDv
    hψ_lp hDψ_lp (fun K hK _ ↦ hv_loc K hK) (fun K hK _ ↦ hDv_loc K hK)
  set w : Euc3 → Euc3 := fun x ↦ B₂ (ψ x) (v x)
  set Dw : Euc3 → (Euc3 →L[ℝ] Euc3) := fun x ↦
    B₂.precompL Euc3 (Dψ x) (v x) + B₂.precompR Euc3 (ψ x) (Dv x)
  let Kφ : Set Euc3 := tsupport (φ : Euc3 → Euc3)
  have hKφ_compact : IsCompact Kφ := φ.hasCompactSupport.isCompact
  obtain ⟨R, hR_sub⟩ := hKφ_compact.isBounded.subset_ball (0 : Euc3)
  let r₁ : ℝ := max R 1
  let χb : ContDiffBump (0 : Euc3) :=
    ⟨r₁, r₁ + 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), lt_add_one r₁⟩
  let χ : 𝓓((⊤ : Opens Euc3), ℝ) := ⟨χb, χb.contDiff, χb.hasCompactSupport, subset_univ _⟩
  have hKφ_ball : Kφ ⊆ Metric.ball 0 r₁ :=
    hR_sub.trans (Metric.ball_subset_ball (le_max_left _ _))
  have hw_zero_outside : ∀ x ∉ Kφ, w x = 0 := fun x hx ↦ by
    simp [w, ψ, B₁, B₂, image_eq_zero_of_notMem_tsupport hx]
  have hgradχ_zero_on : ∀ x ∈ Kφ, ∇ (χ : Euc3 → ℝ) x = 0 := by
    intro x hx
    have heq : (χ : Euc3 → ℝ) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (hKφ_ball hx)] with y hy
      exact χb.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    apply ext_inner_right ℝ
    intro u
    rw [inner_gradient_left, heq.fderiv_eq]
    simp
  have hDw_zero_outside : ∀ᵐ x ∂volume, x ∉ Kφ → Dw x = 0 := by
    have hall : ∀ y : Euc3, ∀ᵐ x ∂(volume : Measure Euc3).restrict (⊤ : Opens Euc3),
        x ∈ Kφᶜ → Dw x y = 0 := fun y ↦
      (hw_weak.hasWeakLineDerivOn y).ae_eq_zero_of_isOpen (isClosed_tsupport _).isOpen_compl
        (Eventually.of_forall fun x hx ↦ hw_zero_outside x hx)
    have hall3 : ∀ᵐ x ∂volume, ∀ j : Fin 3, x ∉ Kφ → Dw x (EuclideanSpace.single j 1) = 0 := by
      rw [eventually_all]
      intro j
      simpa [volume_restrict_top_euc3] using hall (EuclideanSpace.single j 1)
    filter_upwards [hall3] with x hx hxK
    ext y
    rw [euc3_eq_sum_single y, map_sum]
    simp [map_smul, hx _ hxK]
  have hibp := hw_weak.integral_inner_gradient_eq_neg_integral_smul_trace χ
  have hlhs0 : ∫ x, ⟪∇ (χ : Euc3 → ℝ) x, w x⟫_ℝ = 0 := by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Kφ
    · simp [hgradχ_zero_on x hx]
    · simp [hw_zero_outside x hx]
  rw [hlhs0] at hibp
  have htr_Dw : ∀ᵐ x ∂volume,
      (χ : Euc3 → ℝ) x • LinearMap.trace ℝ Euc3 (Dw x : Euc3 →ₗ[ℝ] Euc3) =
        ⟪Dv x (v x), (φ : Euc3 → Euc3) x⟫_ℝ +
          ⟪fderiv ℝ (φ : Euc3 → Euc3) x (v x), v x⟫_ℝ := by
    filter_upwards [hDw_zero_outside, ae_trace_eq_zero_of_isSolenoidalOn hdiv hDv] with
      x hxDw hxtr
    by_cases hx : x ∈ Kφ
    · have hχ1 : (χ : Euc3 → ℝ) x = 1 :=
        χb.one_of_mem_closedBall (Metric.ball_subset_closedBall (hKφ_ball hx))
      have htr_calc : LinearMap.trace ℝ Euc3 (Dw x : Euc3 →ₗ[ℝ] Euc3) =
          Dψ x (v x) + ψ x * LinearMap.trace ℝ Euc3 (Dv x : Euc3 →ₗ[ℝ] Euc3) := by
        rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ),
          LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
        have hv_sum : Dψ x (v x) =
            ∑ i : Fin 3, Dψ x (EuclideanSpace.single i 1) * (v x i) := by
          conv_lhs => rw [euc3_eq_sum_single (v x), map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
        rw [hv_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Dw, B₂, EuclideanSpace.basisFun_apply, inner_add_right,
          EuclideanSpace.inner_single_left]
      rw [hχ1, one_smul, htr_calc, hxtr, mul_zero, add_zero]
      dsimp only [Dψ, B₁]
      simp only [add_apply, ContinuousLinearMap.precompL_apply, ContinuousLinearMap.precompR_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply]
      rw [real_inner_comm (v x)]; rfl
    · have hφx : (φ : Euc3 → Euc3) x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hDφx : fderiv ℝ (φ : Euc3 → Euc3) x = 0 := by
        have heq : (φ : Euc3 → Euc3) =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        simpa using heq.fderiv_eq
      simp [hxDw hx, hφx, hDφx]
  have hsum_zero : ∫ x, (⟪Dv x (v x), (φ : Euc3 → Euc3) x⟫_ℝ +
      ⟪fderiv ℝ (φ : Euc3 → Euc3) x (v x), v x⟫_ℝ) = 0 := by
    rw [← integral_congr_ae htr_Dw]
    exact neg_eq_zero.mp hibp.symm
  have : IsFiniteMeasure (volume.restrict Kφ) := ⟨by simp [hKφ_compact.measure_lt_top]⟩
  have hv2 : MemLp v 2 (volume.restrict Kφ) :=
    (hv_loc Kφ hKφ_compact).mono_exponent (by norm_num)
  have hint1 : Integrable (fun x ↦ ⟪Dv x (v x), (φ : Euc3 → Euc3) x⟫_ℝ) volume := by
    have honK : IntegrableOn (fun x ↦ ⟪Dv x (v x), (φ : Euc3 → Euc3) x⟫_ℝ) Kφ volume := by
      obtain ⟨M, hM⟩ := hKφ_compact.exists_bound_of_continuousOn φ.continuous.continuousOn
      have hprod : Integrable (fun x ↦ ‖Dv x‖ * ‖v x‖) (volume.restrict Kφ) :=
        (hDv_loc Kφ hKφ_compact).norm.integrable_mul hv2.norm
      refine Integrable.mono' (hprod.const_mul (max M 0))
        ((((ContinuousLinearMap.apply ℝ Euc3).flip).continuous₂.comp_aestronglyMeasurable₂
          (hDv_loc Kφ hKφ_compact).aestronglyMeasurable
          hv2.aestronglyMeasurable).inner φ.continuous.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hKφ_compact.measurableSet] with x hx
      calc ‖⟪Dv x (v x), (φ : Euc3 → Euc3) x⟫_ℝ‖
          ≤ ‖Dv x (v x)‖ * ‖(φ : Euc3 → Euc3) x‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖Dv x‖ * ‖v x‖) * max M 0 :=
            mul_le_mul ((Dv x).le_opNorm (v x)) ((hM x hx).trans (le_max_left _ _))
              (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = max M 0 * (‖Dv x‖ * ‖v x‖) := by ring
    refine (integrableOn_iff_integrable_of_support_subset fun x hx ↦ ?_).mp honK
    by_contra hxK; exact hx (by simp [image_eq_zero_of_notMem_tsupport hxK])
  have hint2 : Integrable (fun x ↦ ⟪fderiv ℝ (φ : Euc3 → Euc3) x (v x), v x⟫_ℝ) volume := by
    have honK : IntegrableOn (fun x ↦ ⟪fderiv ℝ (φ : Euc3 → Euc3) x (v x), v x⟫_ℝ)
        Kφ volume := by
      obtain ⟨M, hM⟩ := hKφ_compact.exists_bound_of_continuousOn hDφ_cont.continuousOn
      refine Integrable.mono' ((hv2.integrable_norm_pow (by norm_num)).const_mul (max M 0))
        ((((ContinuousLinearMap.apply ℝ Euc3).flip).continuous₂.comp_aestronglyMeasurable₂
          hDφ_cont.aestronglyMeasurable hv2.aestronglyMeasurable).inner
          hv2.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hKφ_compact.measurableSet] with x hx
      calc ‖⟪fderiv ℝ (φ : Euc3 → Euc3) x (v x), v x⟫_ℝ‖
          ≤ ‖fderiv ℝ (φ : Euc3 → Euc3) x (v x)‖ * ‖v x‖ := abs_real_inner_le_norm _ _
        _ ≤ (max M 0 * ‖v x‖) * ‖v x‖ :=
            mul_le_mul_of_nonneg_right (((fderiv ℝ (φ : Euc3 → Euc3) x).le_opNorm (v x)).trans
              (mul_le_mul_of_nonneg_right ((hM x hx).trans (le_max_left _ _)) (norm_nonneg _)))
              (norm_nonneg _)
        _ = max M 0 * ‖v x‖ ^ 2 := by ring
    refine (integrableOn_iff_integrable_of_support_subset fun x hx ↦ ?_).mp honK
    by_contra hxK
    have heq : (φ : Euc3 → Euc3) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hxK] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hD0 : fderiv ℝ (φ : Euc3 → Euc3) x = 0 := by simpa using heq.fderiv_eq
    exact hx (by simp [hD0])
  rw [integral_add hint1 hint2] at hsum_zero
  linarith

/-- **Equivalence of advective and conservative weak convection in $L^6 \cap \dot{H}^1$.**
For every weakly divergence-free field $v \in L^6(\mathbb{R}^3; \mathbb{R}^3)$ with weak Fréchet
derivative $D v \in L^2(\mathbb{R}^3)$ and every test vector field
$\varphi \in \mathcal{D}(\mathbb{R}^3, \mathbb{R}^3)$,
$\int \langle D v(x)(v(x)), \varphi(x) \rangle\,dx =
-\int \langle D\varphi(x)(v(x)), v(x) \rangle\,dx$. -/
theorem integral_weakConvection_eq_neg_fderiv_test
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Dv : EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))}
    (hv : MemLp v 6 volume) (hDv : TauCeti.HasWeakFDerivOn volume ⊤ v Dv)
    (hDv_lp : MemLp Dv 2 volume) (hdiv : TauCeti.IsSolenoidalOn volume ⊤ v)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), EuclideanSpace ℝ (Fin 3))) :
    ∫ x, ⟪Dv x (v x), (φ : _ → _) x⟫_ℝ =
      -∫ x, ⟪fderiv ℝ (φ : _ → _) x (v x), v x⟫_ℝ :=
  integral_weakConvection_eq_neg_of_memLp_compact hdiv hDv
    (fun K _ ↦ hv.restrict K) (fun K _ ↦ hDv_lp.restrict K) φ

private lemma integrable_inner_testFunction_of_continuous {f : Euc3 → Euc3}
    (hf : Continuous f) (φ : 𝓓((⊤ : Opens Euc3), Euc3)) :
    Integrable (fun x ↦ ⟪f x, (φ : Euc3 → Euc3) x⟫_ℝ) volume := by
  refine (hf.inner φ.continuous).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact fun x hx ↦ ?_
  by_contra hxK; exact hx (by simp [image_eq_zero_of_notMem_tsupport hxK])

/-- Every classical unforced whole-space stationary Navier–Stokes solution $(v, P)$ on
$\mathbb{R}^3$ is a weak stationary Navier–Stokes solution. -/
theorem IsClassicalStationaryNavierStokes3D.isWeakStationaryNavierStokes3D
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {P : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsClassicalStationaryNavierStokes3D v P) :
    IsWeakStationaryNavierStokes3D v := by
  rcases isClassicalStationaryNavierStokes3D_iff.mp h with ⟨hv_cd, hdiv_cl, hP_d, hmom_u⟩
  have hv2 : ContDiff ℝ 2 v := contDiffOn_univ.mp hv_cd
  have hv1 : ContDiff ℝ 1 v := hv2.of_le one_le_two
  have hv_cont : Continuous v := hv2.continuous
  have hDv_cont : Continuous (fderiv ℝ v) := hv2.continuous_fderiv two_ne_zero
  have hdiv_wk : TauCeti.IsSolenoidalOn volume ⊤ v :=
    hdiv_cl.isSolenoidalOn (Ω := (⊤ : Opens Euc3)) hv1.contDiffOn
  have hDv_wk : TauCeti.HasWeakFDerivOn volume ⊤ v (fderiv ℝ v) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn
      (hDv_cont.locallyIntegrable.locallyIntegrableOn (⊤ : Opens Euc3))
      fun x _ ↦ hv2.differentiable two_ne_zero x
  refine ⟨hdiv_wk, (hv_cont.norm.pow 2).locallyIntegrable, fderiv ℝ v, hDv_wk,
    hDv_cont.locallyIntegrable, fun φ hφ_div ↦ ?_⟩
  have hP_diff : Differentiable ℝ P := differentiableOn_univ.mp hP_d
  have hmom : ∀ x : Euc3, -Δ v x + TauCeti.PDE.directionalConvection v v x + ∇ P x = 0 :=
    fun x ↦ by simpa [one_smul] using hmom_u x (mem_univ x)
  have hlap_cont : Continuous (Δ v) :=
    (hv2.laplacian (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous
  have hconv_cont : Continuous (TauCeti.PDE.directionalConvection v v) :=
    hDv_cont.clm_apply hv_cont
  have hgradP_cont : Continuous (∇ P) := by
    have hgradP_eq : ∇ P = fun x ↦ Δ v x - TauCeti.PDE.directionalConvection v v x := by
      ext x i
      have hx := congrArg (fun y : Euc3 ↦ y i) (hmom x)
      simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply, PiLp.zero_apply] at hx ⊢
      linarith
    rw [hgradP_eq]; exact hlap_cont.sub hconv_cont
  have hDP_cont : Continuous (fderiv ℝ P) := by
    have hDP_eq : fderiv ℝ P = fun x ↦ innerSL ℝ (∇ P x) := by
      ext x w; simp [inner_gradient_left]
    rw [hDP_eq]; exact (innerSL ℝ).continuous.comp hgradP_cont
  have hP_wk : TauCeti.HasWeakFDerivOn volume ⊤ P (fderiv ℝ P) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn
      (hDP_cont.locallyIntegrable.locallyIntegrableOn (⊤ : Opens Euc3))
      fun x _ ↦ hP_diff x
  have hint_P_zero : ∫ x, ⟪∇ P x, (φ : Euc3 → Euc3) x⟫_ℝ = 0 := by
    have hibp := hP_wk.integral_divergenceCLM_smul_eq_neg_integral φ
    have hdivφ0 : ∀ x : Euc3, TestFunction.divergenceCLM φ x = 0 := fun x ↦ by
      rw [TestFunction.divergenceCLM_apply]; exact hφ_div.2 x (mem_univ x)
    simp only [hdivφ0, zero_smul, integral_zero] at hibp
    have hcongr : ∫ x, fderiv ℝ P x ((φ : Euc3 → Euc3) x) =
        ∫ x, ⟪∇ P x, (φ : Euc3 → Euc3) x⟫_ℝ :=
      integral_congr_ae (Eventually.of_forall fun x ↦ (inner_gradient_left).symm)
    linarith [hibp, hcongr]
  have hint_conv : ∫ x, ⟪TauCeti.PDE.directionalConvection v v x, (φ : Euc3 → Euc3) x⟫_ℝ =
      -∫ x, ⟪fderiv ℝ (φ : Euc3 → Euc3) x (v x), v x⟫_ℝ :=
    integral_weakConvection_eq_neg_of_memLp_compact hdiv_wk hDv_wk
      (fun K hK ↦ memLp_of_continuous_isCompact hv_cont hK 6)
      (fun K hK ↦ memLp_of_continuous_isCompact hDv_cont hK 2) φ
  have hint_visc : -∫ x, ⟪Δ v x, (φ : Euc3 → Euc3) x⟫_ℝ =
      ∫ x, ∑ i : Fin 3, ∑ j : Fin 3,
        (fderiv ℝ v x (EuclideanSpace.single j 1) i) *
          (fderiv ℝ (φ : Euc3 → Euc3) x (EuclideanSpace.single j 1) i) := by
    let e : Fin 3 → Euc3 := fun j ↦ EuclideanSpace.single j 1
    let projCLM : Fin 3 → (Euc3 →L[ℝ] ℝ) := fun i ↦ EuclideanSpace.proj i
    let φc : Fin 3 → 𝓓((⊤ : Opens Euc3), ℝ) := fun i ↦
      TestFunction.postcompCLM (𝕜 := ℝ) (projCLM i) φ
    have hDv_c1 : ContDiff ℝ 1 (fderiv ℝ v) := hv2.fderiv_right (m := 1) (by norm_num)
    let g : Fin 3 → Fin 3 → Euc3 → ℝ := fun i j y ↦ (projCLM i) (fderiv ℝ v y (e j))
    have hg_cd : ∀ (i j : Fin 3), ContDiff ℝ 1 (g i j) := fun i j ↦
      (projCLM i).contDiff.comp (hDv_c1.clm_apply contDiff_const)
    have hlap_pt : ∀ x : Euc3, ⟪Δ v x, (φ : Euc3 → Euc3) x⟫_ℝ =
        ∑ i : Fin 3, ∑ j : Fin 3, (φc i : Euc3 → ℝ) x * fderiv ℝ (g i j) x (e j) := by
      intro x
      have hDv_diff : DifferentiableAt ℝ (fderiv ℝ v) x := hDv_c1.differentiable one_ne_zero x
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ)
        hDv_diff, PiLp.inner_apply]
      simp only [EuclideanSpace.basisFun_apply, RCLike.inner_apply, conj_trivial,
        WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hd : DifferentiableAt ℝ (fun y ↦ fderiv ℝ v y (e j)) x :=
        hDv_diff.clm_apply (differentiableAt_const _)
      have hc := ((projCLM i).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
      change (φ : Euc3 → Euc3) x i *
        (projCLM i) (fderiv ℝ (fun y ↦ fderiv ℝ v y (e j)) x (e j)) =
        (φ : Euc3 → Euc3) x i * fderiv ℝ ((projCLM i) ∘ fun y ↦ fderiv ℝ v y (e j)) x (e j)
      rw [hc, ContinuousLinearMap.comp_apply]
    have hterm_ibp : ∀ (i j : Fin 3),
        ∫ x, (φc i : Euc3 → ℝ) x * fderiv ℝ (g i j) x (e j) =
          -∫ x, (fderiv ℝ v x (e j) i) * (fderiv ℝ (φ : Euc3 → Euc3) x (e j) i) := by
      intro i j
      have hg_wk : TauCeti.HasWeakLineDerivOn volume ⊤ (g i j)
          (fun x ↦ fderiv ℝ (g i j) x (e j)) (e j) :=
        (TauCeti.hasWeakFDerivOn_of_differentiableOn
          (((hg_cd i j).continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn
            (⊤ : Opens Euc3))
          fun x _ ↦ (hg_cd i j).differentiable one_ne_zero x).hasWeakLineDerivOn (e j)
      have hibp := hg_wk.integral_lineDeriv_smul_eq_neg_integral_smul (φc i)
      have hlhs : ∫ x, lineDeriv ℝ (φc i : Euc3 → ℝ) x (e j) • g i j x =
          ∫ x, (fderiv ℝ v x (e j) i) * (fderiv ℝ (φ : Euc3 → Euc3) x (e j) i) := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        have hdφ : DifferentiableAt ℝ (φ : Euc3 → Euc3) x := φ.contDiff.differentiable (by simp) x
        have hdφi : DifferentiableAt ℝ (φc i : Euc3 → ℝ) x :=
          (φc i).contDiff.differentiable (by simp) x
        change lineDeriv ℝ (φc i : Euc3 → ℝ) x (e j) * (fderiv ℝ v x (e j) i) = _
        rw [(hdφi.hasFDerivAt.hasLineDerivAt (e j)).lineDeriv, mul_comm]
        congr 1
        have hc := ((projCLM i).hasFDerivAt.comp x hdφ.hasFDerivAt).fderiv
        change fderiv ℝ ((projCLM i) ∘ (φ : Euc3 → Euc3)) x (e j) = _
        rw [hc, ContinuousLinearMap.comp_apply]; rfl
      rw [hlhs] at hibp
      simpa [smul_eq_mul] using neg_eq_iff_eq_neg.mp hibp.symm
    have hint_ij_lhs : ∀ (i j : Fin 3),
        Integrable (fun x ↦ (φc i : Euc3 → ℝ) x * fderiv ℝ (g i j) x (e j)) volume := fun i j ↦ by
      have hc : Continuous (fun x ↦ (φc i : Euc3 → ℝ) x * fderiv ℝ (g i j) x (e j)) :=
        (φc i).continuous.mul (((hg_cd i j).continuous_fderiv one_ne_zero).clm_apply
          continuous_const)
      refine hc.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (φc i).hasCompactSupport.isCompact ?_)
      intro x hx; by_contra hxK; exact hx (by simp [image_eq_zero_of_notMem_tsupport hxK])
    have hint_ij_rhs : ∀ (i j : Fin 3), Integrable
        (fun x ↦ (fderiv ℝ v x (e j) i) *
          (fderiv ℝ (φ : Euc3 → Euc3) x (e j) i)) volume := by
      intro i j
      have hc : Continuous (fun x ↦ (fderiv ℝ v x (e j) i) *
          (fderiv ℝ (φ : Euc3 → Euc3) x (e j) i)) :=
        ((projCLM i).continuous.comp (hDv_cont.clm_apply continuous_const)).mul
          ((projCLM i).continuous.comp
            ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const))
      refine hc.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact ?_)
      intro x hx; by_contra hxK
      have heq : (φ : Euc3 → Euc3) =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hxK] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hD0 : fderiv ℝ (φ : Euc3 → Euc3) x = 0 := by simpa using heq.fderiv_eq
      exact hx (by simp [hD0])
    rw [integral_congr_ae (Eventually.of_forall hlap_pt),
      integral_fin3_sum fun i ↦ integrable_fin3_sum (hint_ij_lhs i)]
    simp_rw [integral_fin3_sum (hint_ij_lhs _), hterm_ibp, Finset.sum_neg_distrib, neg_neg]
    rw [integral_fin3_sum fun i ↦ integrable_fin3_sum (hint_ij_rhs i)]
    exact Finset.sum_congr rfl fun i _ ↦ (integral_fin3_sum (hint_ij_rhs i)).symm
  have hint_lap := integrable_inner_testFunction_of_continuous hlap_cont φ
  have hint_c := integrable_inner_testFunction_of_continuous hconv_cont φ
  have hint_p := integrable_inner_testFunction_of_continuous hgradP_cont φ
  have hsplit1 : ∫ x, (-⟪Δ v x, (φ : Euc3 → Euc3) x⟫_ℝ +
      ⟪TauCeti.PDE.directionalConvection v v x, (φ : Euc3 → Euc3) x⟫_ℝ +
      ⟪∇ P x, (φ : Euc3 → Euc3) x⟫_ℝ) =
      (∫ x, (-⟪Δ v x, (φ : Euc3 → Euc3) x⟫_ℝ +
        ⟪TauCeti.PDE.directionalConvection v v x, (φ : Euc3 → Euc3) x⟫_ℝ)) +
      ∫ x, ⟪∇ P x, (φ : Euc3 → Euc3) x⟫_ℝ :=
    integral_add (f := fun x ↦ -⟪Δ v x, (φ : Euc3 → Euc3) x⟫_ℝ +
      ⟪TauCeti.PDE.directionalConvection v v x, (φ : Euc3 → Euc3) x⟫_ℝ)
      (g := fun x ↦ ⟪∇ P x, (φ : Euc3 → Euc3) x⟫_ℝ) (hint_lap.neg.add hint_c) hint_p
  have hsplit2 : ∫ x, (-⟪Δ v x, (φ : Euc3 → Euc3) x⟫_ℝ +
      ⟪TauCeti.PDE.directionalConvection v v x, (φ : Euc3 → Euc3) x⟫_ℝ) =
      (-∫ x, ⟪Δ v x, (φ : Euc3 → Euc3) x⟫_ℝ) +
      ∫ x, ⟪TauCeti.PDE.directionalConvection v v x, (φ : Euc3 → Euc3) x⟫_ℝ := by
    rw [integral_add (f := fun x ↦ -⟪Δ v x, (φ : Euc3 → Euc3) x⟫_ℝ)
      (g := fun x ↦ ⟪TauCeti.PDE.directionalConvection v v x, (φ : Euc3 → Euc3) x⟫_ℝ)
      hint_lap.neg hint_c, integral_neg]
  have htotal : ∫ x, (-⟪Δ v x, (φ : Euc3 → Euc3) x⟫_ℝ +
      ⟪TauCeti.PDE.directionalConvection v v x, (φ : Euc3 → Euc3) x⟫_ℝ +
      ⟪∇ P x, (φ : Euc3 → Euc3) x⟫_ℝ) = 0 := by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
    simpa [inner_add_left, inner_neg_left] using
      congrArg (fun y ↦ ⟪y, (φ : Euc3 → Euc3) x⟫_ℝ) (hmom x)
  linarith [htotal, hsplit1, hsplit2, hint_visc, hint_conv, hint_P_zero]

end WeakStationary

/-! ### Stationary Navier–Stokes Liouville conjecture and Couette shear witness -/

section LiouvilleAndShear

/-- **Three-dimensional stationary Navier–Stokes Liouville conjecture.** Every classical unforced
whole-space stationary Navier–Stokes solution $(u, P)$ on $\mathbb{R}^3$ with finite homogeneous
Dirichlet energy $u \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ and vanishing velocity at spatial
infinity $u(x) \to 0$ along the cocompact filter vanishes identically. -/
def StationaryNavierStokesLiouvilleConjecture : Prop :=
  ∀ (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (P : EuclideanSpace ℝ (Fin 3) → ℝ),
    IsClassicalStationaryNavierStokes3D u P →
    MemDotH1Vec3 u →
    Filter.Tendsto u (Filter.cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) →
    u = 0

theorem stationaryNavierStokesLiouvilleConjecture_def :
    StationaryNavierStokesLiouvilleConjecture =
      (∀ (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (P : EuclideanSpace ℝ (Fin 3) → ℝ),
        IsClassicalStationaryNavierStokes3D u P →
        MemDotH1Vec3 u →
        Filter.Tendsto u (Filter.cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) →
        u = 0) := by rfl

@[simp, grind =]
theorem stationaryNavierStokesLiouvilleConjecture_iff :
    StationaryNavierStokesLiouvilleConjecture ↔
      ∀ (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (P : EuclideanSpace ℝ (Fin 3) → ℝ),
        IsClassicalStationaryNavierStokes3D u P →
        MemDotH1Vec3 u →
        Filter.Tendsto u (Filter.cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) →
        u = 0 := by rfl

/-- Conditional specialization of the three-dimensional stationary Navier–Stokes Liouville
conjecture to a given classical solution $(u, P)$. -/
theorem StationaryNavierStokesLiouvilleConjecture.eq_zero
    (hconj : StationaryNavierStokesLiouvilleConjecture)
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {P : EuclideanSpace ℝ (Fin 3) → ℝ}
    (huP : IsClassicalStationaryNavierStokes3D u P)
    (hH1 : MemDotH1Vec3 u)
    (htend : Filter.Tendsto u (Filter.cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0)) :
    u = 0 :=
  hconj u P huP hH1 htend

/-- Three-dimensional linear planar Couette shear flow
$u_{\mathrm{sh}}(x_0, x_1, x_2) = (x_1, 0, 0)$. -/
def shearFlow3D (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  x 1 • EuclideanSpace.single 0 1

theorem shearFlow3D_def :
    shearFlow3D = fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1 • EuclideanSpace.single 0 1 := by rfl

@[simp, grind =]
theorem shearFlow3D_apply (x : EuclideanSpace ℝ (Fin 3)) :
    shearFlow3D x = x 1 • EuclideanSpace.single 0 1 := by rfl

private def shearFlow3DCLM : Euc3 →L[ℝ] Euc3 :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 (1 : ℝ))).comp
    (EuclideanSpace.proj (1 : Fin 3))

private lemma shearFlow3D_eq_clm : shearFlow3D = shearFlow3DCLM := by rfl

/-- The Couette shear flow `shearFlow3D` is smooth of class $C^\infty$ on $\mathbb{R}^3$. -/
theorem contDiff_shearFlow3D : ContDiff ℝ ∞ shearFlow3D :=
  shearFlow3D_eq_clm ▸ shearFlow3DCLM.contDiff

/-- Linear Couette shear flow $(x_1, 0, 0)$ with zero pressure solves the classical whole-space
three-dimensional stationary Navier–Stokes equations. -/
theorem isClassicalStationaryNavierStokes3D_shearFlow3D :
    IsClassicalStationaryNavierStokes3D shearFlow3D 0 := by
  have hfderiv : fderiv ℝ shearFlow3D = fun _ ↦ shearFlow3DCLM := by
    ext x y; rw [shearFlow3D_eq_clm, shearFlow3DCLM.fderiv]
  refine isClassicalStationaryNavierStokes3D_iff.mpr
    ⟨(contDiff_shearFlow3D.of_le (by simp)).contDiffOn,
      ⟨(shearFlow3D_eq_clm ▸ shearFlow3DCLM.differentiable).differentiableOn, fun x _ ↦ ?_⟩,
      differentiableOn_const 0, fun x _ ↦ ?_⟩
  · rw [TauCeti.PDE.pointwiseDiv_apply, hfderiv,
      LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ), Fin.sum_univ_three]
    simp [shearFlow3DCLM, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
  · have hlap : Δ shearFlow3D x = 0 := by
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ)
        (by rw [hfderiv]; exact differentiableAt_const _)]
      simp [hfderiv]
    have hconv : TauCeti.PDE.directionalConvection shearFlow3D shearFlow3D x = 0 := by
      rw [TauCeti.PDE.directionalConvection_apply, hfderiv]
      simp [shearFlow3DCLM, shearFlow3D_apply]
    rw [one_smul, hlap, hconv]; simp

/-- Linear Couette shear flow $(x_1, 0, 0)$ is a weak stationary Navier–Stokes solution on
$\mathbb{R}^3$. -/
theorem isWeakStationaryNavierStokes3D_shearFlow3D :
    IsWeakStationaryNavierStokes3D shearFlow3D :=
  isClassicalStationaryNavierStokes3D_shearFlow3D.isWeakStationaryNavierStokes3D

/-- The Couette shear flow `shearFlow3D` is nonzero. -/
theorem shearFlow3D_ne_zero : shearFlow3D ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : Euc3 → Euc3 ↦ f (EuclideanSpace.single 1 1) 0) h
  simp at h1

/-- Linear Couette shear flow does not belong to $\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$, showing
that finite homogeneous Dirichlet energy cannot be omitted from the Liouville conjecture. -/
theorem not_memDotH1Vec3_shearFlow3D : ¬ MemDotH1Vec3 shearFlow3D := by
  intro hmem
  have hint : Integrable (fun x : Euc3 ↦ ‖shearFlow3D x‖ ^ 6) volume :=
    hmem.integrable_norm_pow_six
  let c : ℕ → Euc3 := fun n ↦
    EuclideanSpace.single 1 (2 : ℝ) + (2 * (n : ℝ)) • EuclideanSpace.single 0 (1 : ℝ)
  let B : ℕ → Set Euc3 := fun n ↦ Metric.ball (c n) (1 / 2)
  have hdisj : Pairwise (Function.onFun Disjoint B) := by
    intro m n hmn
    refine Metric.ball_disjoint_ball ?_
    have h0 : |(c m - c n) 0| ≤ ‖c m - c n‖ := PiLp.norm_apply_le (c m - c n) 0
    have hsub0 : (c m - c n) 0 = 2 * ((m : ℝ) - (n : ℝ)) := by simp [c]; ring
    have hge1 : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_pos (by linarith)]; linarith
    rw [dist_eq_norm]
    rw [hsub0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h0
    linarith
  have hge_one : ∀ (n : ℕ), ∀ x ∈ B n, (1 : ℝ) ≤ ‖shearFlow3D x‖ ^ 6 := by
    intro n x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hx1_dist : |x 1 - 2| < 1 / 2 := by
      have hle : |(x - c n) 1| ≤ ‖x - c n‖ := PiLp.norm_apply_le (x - c n) 1
      have hcn1 : c n 1 = 2 := by simp [c]
      simpa [hcn1] using lt_of_le_of_lt hle hx
    have hx1_gt : 1 ≤ |x 1| := by
      rw [abs_lt] at hx1_dist; exact le_trans (by linarith) (le_abs_self (x 1))
    have hnorm : ‖shearFlow3D x‖ = |x 1| := by simp [shearFlow3D_apply, norm_smul]
    rw [hnorm]; exact one_le_pow₀ hx1_gt
  have hvol_pos : 0 < (volume (B 0)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (c 0) (by norm_num)).ne'
      measure_ball_lt_top.ne
  have hvol_eq : ∀ n : ℕ, (volume (B n)).toReal = (volume (B 0)).toReal := fun n ↦ by
    simp [B, Measure.addHaar_ball_center]
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫ x, ‖shearFlow3D x‖ ^ 6) / (volume (B 0)).toReal)
  have hsum_le : (N : ℝ) * (volume (B 0)).toReal ≤ ∫ x, ‖shearFlow3D x‖ ^ 6 := by
    calc (N : ℝ) * (volume (B 0)).toReal
        = ∑ n ∈ Finset.range N, (volume (B n)).toReal := by simp [hvol_eq]
      _ ≤ ∑ n ∈ Finset.range N, ∫ x in B n, ‖shearFlow3D x‖ ^ 6 := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            have hconst : (volume (B n)).toReal = ∫ _ in B n, (1 : ℝ) := by simp [Measure.real]
            rw [hconst]
            exact setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
              hint.integrableOn Metric.isOpen_ball.measurableSet (hge_one n)
      _ = ∫ x in (⋃ n ∈ Finset.range N, B n), ‖shearFlow3D x‖ ^ 6 := by
            rw [integral_biUnion_finset (Finset.range N)
              (fun _ _ ↦ Metric.isOpen_ball.measurableSet)
              (hdisj.set_pairwise _) (fun _ _ ↦ hint.integrableOn)]
      _ ≤ ∫ x, ‖shearFlow3D x‖ ^ 6 :=
            setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) 6)
  linarith [(div_lt_iff₀ hvol_pos).mp hN]

/-- Linear Couette shear flow does not decay to zero along the cocompact filter on
$\mathbb{R}^3$. -/
theorem not_tendsto_shearFlow3D_cocompact :
    ¬ Filter.Tendsto shearFlow3D (Filter.cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) := by
  intro htend
  let z : ℕ → Euc3 := fun n ↦
    (n : ℝ) • EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)
  have hz_cocompact : Filter.Tendsto z Filter.atTop (Filter.cocompact Euc3) := by
    rw [Filter.tendsto_def]; intro s hs
    obtain ⟨K, hK, hKs⟩ := Filter.mem_cocompact.mp hs
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : Euc3)
    obtain ⟨N, hN⟩ := exists_nat_gt (max R 0)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    refine hKs fun hxK ↦ ?_
    have hlt : ‖z n‖ < R := by simpa [mem_ball_zero_iff] using hR hxK
    have hge : (n : ℝ) ≤ ‖z n‖ := by
      calc (n : ℝ) = |(z n) 0| := by simp [z]
        _ ≤ ‖z n‖ := PiLp.norm_apply_le (z n) 0
    have hNR : R < (n : ℝ) :=
      lt_of_le_of_lt (le_max_left R 0) (lt_of_lt_of_le hN (by exact_mod_cast hn))
    linarith
  have hlim := htend.comp hz_cocompact
  have hconst : shearFlow3D ∘ z = fun _ : ℕ ↦ EuclideanSpace.single 0 (1 : ℝ) := by
    ext n i; simp [z]
  rw [hconst] at hlim
  have h0 := congrArg (fun y : Euc3 ↦ y 0) (tendsto_nhds_unique tendsto_const_nhds hlim)
  simp at h0

end LiouvilleAndShear

end IncompressibleNavierStokes
