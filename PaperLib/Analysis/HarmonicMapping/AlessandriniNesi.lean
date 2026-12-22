module

public import PaperLib.Analysis.HarmonicMapping.Lewy

import PaperLib.Geometry.MeanCurvatureBernstein.HopfUmlaufsatz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Complex.Conformal.Jordan.Domain
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Conformal
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Contour.Argument.Divisor
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Topology.Covering.Convex
import TauCeti.Topology.Covering.Proper

/-!
# The Alessandrini–Nesi Closed-Disk Harmonic Diffeomorphism Theorem

Formalizes the $C^1$ closed-disk harmonic diffeomorphism theorem of G. Alessandrini and V. Nesi,
*Invertible harmonic mappings, beyond Kneser*, Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) 8 (2009),
451–468 (see also P. Duren, *Harmonic Mappings in the Plane*, Cambridge Univ. Press, 2004).

## Main declarations
* `Complex.closedBallJacobianDet`, `Complex.IsClosedBallC1DiffeomorphOn`,
  `Complex.IsSensePreservingClosedBallC1DiffeomorphOn`.
* `Complex.alessandrini_nesi_closedBall_diffeomorph`,
  `Complex.isSensePreservingClosedBallC1DiffeomorphOn_iff_det_pos_sphere`,
  `Complex.isClosedBallC1DiffeomorphOn_iff_det_ne_zero_sphere`.
* `Complex.isSensePreservingClosedBallC1DiffeomorphOn_id`,
  `Complex.isClosedBallC1DiffeomorphOn_conj_and_not_sensePreserving`.

## References

* Roua Rouatbi, Juan-Esteban Suarez Cardona, Ivo F. Sbalzarini, *The Push-Forward Transform for
  Continuous and Robust Comparison of Dynamic Shapes*, arXiv:2608.02306 (2026) (source licensed
  under CC BY 4.0).
-/
namespace Complex
public section
open Filter InnerProductSpace MeasureTheory Metric Real Set Topology
open scoped ComplexConjugate
local notation "oBall" => Metric.ball (0 : ℂ) 1
local notation "cBall" => Metric.closedBall (0 : ℂ) 1
local notation "uSph" => Metric.sphere (0 : ℂ) 1

/-! ### Closed-disk Jacobian determinant and $C^1$ diffeomorphism predicates -/
/-- Real Jacobian determinant of `U : ℂ → ℂ` relative to `Metric.closedBall (0 : ℂ) 1` at `z`. -/
noncomputable def closedBallJacobianDet (U : ℂ → ℂ) (z : ℂ) : ℝ :=
  LinearMap.det (fderivWithin ℝ U (Metric.closedBall (0 : ℂ) 1) z).toLinearMap

/-- Function-level unfolding of `Complex.closedBallJacobianDet`. -/
lemma closedBallJacobianDet_def (U : ℂ → ℂ) : closedBallJacobianDet U =
    fun z ↦ LinearMap.det (fderivWithin ℝ U (Metric.closedBall (0 : ℂ) 1) z).toLinearMap := by rfl

/-- Pointwise evaluation of `Complex.closedBallJacobianDet`. -/
@[grind =] lemma closedBallJacobianDet_apply (U : ℂ → ℂ) (z : ℂ) : closedBallJacobianDet U z =
    LinearMap.det (fderivWithin ℝ U (Metric.closedBall (0 : ℂ) 1) z).toLinearMap := by rfl

private lemma eq_planarRealLinear (L : ℂ →L[ℝ] ℂ) :
    L = planarRealLinear ((L 1 - I * L I) / 2) ((L 1 + I * L I) / 2) := by
  ext v; have hv : v = v.re • (1 : ℂ) + v.im • I := by
    simp only [Complex.real_smul, mul_one]; exact (re_add_im v).symm
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  simp only [planarRealLinear_apply, Complex.real_smul, map_one, mul_one, conj_I, mul_neg]
  ring_nf; simp only [I_sq]; ring

private lemma det_clm_eq_norm_sq_sub (L : ℂ →L[ℝ] ℂ) :
    LinearMap.det L.toLinearMap = ‖(L 1 - I * L I) / 2‖ ^ 2 - ‖(L 1 + I * L I) / 2‖ ^ 2 := by
  conv_lhs => rw [eq_planarRealLinear L]
  exact det_planarRealLinear _ _

/-- On `Metric.ball (0 : ℂ) 1`, `closedBallJacobianDet` agrees with `complexJacobian`. -/
theorem closedBallJacobianDet_eq_complexJacobian_of_mem_ball {U : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : closedBallJacobianDet U z = complexJacobian U z := by
  rw [closedBallJacobianDet_apply, fderivWithin_of_mem_nhds (Filter.mem_of_superset
    (isOpen_ball.mem_nhds hz) ball_subset_closedBall), det_clm_eq_norm_sq_sub,
    complexJacobian_apply, planarWirtingerDeriv_eq_fderiv, planarWirtingerDerivBar_eq_fderiv,
    div_eq_inv_mul, div_eq_inv_mul]

/-- Closed-disk `C^1` diffeomorphism from `Metric.closedBall (0 : ℂ) 1` onto `closure S`. -/
def IsClosedBallC1DiffeomorphOn (U : ℂ → ℂ) (S : Set ℂ) : Prop :=
  Set.BijOn U (Metric.closedBall (0 : ℂ) 1) (closure S) ∧
    ContDiffOn ℝ 1 U (Metric.closedBall (0 : ℂ) 1) ∧
    ContDiffOn ℝ 1 (Function.invFunOn U (Metric.closedBall (0 : ℂ) 1)) (closure S)

/-- Definitional unfolding of `Complex.IsClosedBallC1DiffeomorphOn`. -/
lemma isClosedBallC1DiffeomorphOn_def (U : ℂ → ℂ) (S : Set ℂ) :
    IsClosedBallC1DiffeomorphOn U S = (Set.BijOn U (Metric.closedBall (0 : ℂ) 1) (closure S) ∧
      ContDiffOn ℝ 1 U (Metric.closedBall (0 : ℂ) 1) ∧
      ContDiffOn ℝ 1 (Function.invFunOn U (Metric.closedBall (0 : ℂ) 1)) (closure S)) := by rfl

/-- Logical characterization of `Complex.IsClosedBallC1DiffeomorphOn`. -/
@[simp, grind =] lemma isClosedBallC1DiffeomorphOn_iff {U : ℂ → ℂ} {S : Set ℂ} :
    IsClosedBallC1DiffeomorphOn U S ↔ Set.BijOn U (Metric.closedBall (0 : ℂ) 1) (closure S) ∧
      ContDiffOn ℝ 1 U (Metric.closedBall (0 : ℂ) 1) ∧
      ContDiffOn ℝ 1 (Function.invFunOn U (Metric.closedBall (0 : ℂ) 1)) (closure S) := by rfl

/-- Sense-preserving `C^1` diffeomorphism from `Metric.closedBall (0 : ℂ) 1` onto `closure S`. -/
def IsSensePreservingClosedBallC1DiffeomorphOn (U : ℂ → ℂ) (S : Set ℂ) : Prop :=
  IsClosedBallC1DiffeomorphOn U S ∧ IsSensePreservingOn U (Metric.ball (0 : ℂ) 1)

/-- Definitional unfolding of `Complex.IsSensePreservingClosedBallC1DiffeomorphOn`. -/
lemma isSensePreservingClosedBallC1DiffeomorphOn_def (U : ℂ → ℂ) (S : Set ℂ) :
    IsSensePreservingClosedBallC1DiffeomorphOn U S =
      (IsClosedBallC1DiffeomorphOn U S ∧ IsSensePreservingOn U (Metric.ball (0 : ℂ) 1)) := by rfl

/-- Logical characterization of `Complex.IsSensePreservingClosedBallC1DiffeomorphOn`. -/
@[simp, grind =] lemma isSensePreservingClosedBallC1DiffeomorphOn_iff {U : ℂ → ℂ} {S : Set ℂ} :
    IsSensePreservingClosedBallC1DiffeomorphOn U S ↔
      IsClosedBallC1DiffeomorphOn U S ∧ IsSensePreservingOn U (Metric.ball (0 : ℂ) 1) := by rfl

/-! ### Closed-disk Wirtinger derivatives, local injectivity, and concentric circles -/

private lemma uniqueDiffOn_cBall : UniqueDiffOn ℝ cBall :=
  uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1)
    ⟨0, interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self zero_lt_one)⟩

private noncomputable def cbWirt (U : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderivWithin ℝ U cBall z 1 - I * fderivWithin ℝ U cBall z I) / 2

private noncomputable def cbWirtBar (U : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderivWithin ℝ U cBall z 1 + I * fderivWithin ℝ U cBall z I) / 2

private lemma closedBallJacobianDet_eq_cbWirt (U : ℂ → ℂ) (z : ℂ) :
    closedBallJacobianDet U z = ‖cbWirt U z‖ ^ 2 - ‖cbWirtBar U z‖ ^ 2 := by
  rw [closedBallJacobianDet_apply, det_clm_eq_norm_sq_sub]; rfl

private lemma continuousOn_cbWirt_and_bar {U : ℂ → ℂ} (hU : ContDiffOn ℝ 1 U cBall) :
    ContinuousOn (cbWirt U) cBall ∧ ContinuousOn (cbWirtBar U) cBall := by
  have hf := hU.continuousOn_fderivWithin uniqueDiffOn_cBall le_rfl
  have h1 := hf.clm_apply (continuousOn_const (c := (1 : ℂ)))
  have hI := (continuousOn_const (c := I)).mul (hf.clm_apply (continuousOn_const (c := I)))
  exact ⟨(h1.sub hI).div_const 2, (h1.add hI).div_const 2⟩

private lemma continuousOn_closedBallJacobianDet {U : ℂ → ℂ} (hU : ContDiffOn ℝ 1 U cBall) :
    ContinuousOn (closedBallJacobianDet U) cBall := by
  rw [funext (closedBallJacobianDet_eq_cbWirt U)]; exact
    ((continuousOn_cbWirt_and_bar hU).1.norm.pow 2).sub
      ((continuousOn_cbWirt_and_bar hU).2.norm.pow 2)

private lemma exists_ball_mvt_equiv {U : ℂ → ℂ} (hU : ContDiffOn ℝ 1 U cBall) {z₀ : ℂ}
    (hz₀ : z₀ ∈ cBall) (e : ℂ ≃L[ℝ] ℂ) (hf_z₀ : fderivWithin ℝ U cBall z₀ = (e : ℂ →L[ℝ] ℂ))
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0,
      (∀ x ∈ cBall ∩ ball z₀ δ, ∀ y ∈ cBall ∩ ball z₀ δ, U x = U y → x = y) ∧
        ∀ z ∈ cBall ∩ ball z₀ δ, ‖z - z₀ - e.symm (U z - U z₀)‖ ≤ ε * ‖U z - U z₀‖ := by
  let M : ℝ := max ‖(e.symm : ℂ →L[ℝ] ℂ)‖ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C : ℝ := min ((2 * M)⁻¹) (ε / (2 * M ^ 2))
  have hC_pos : 0 < C := lt_min (by positivity) (by positivity)
  have h0 : ‖fderivWithin ℝ U cBall z₀ - (e : ℂ →L[ℝ] ℂ)‖ < C := by simpa [hf_z₀] using hC_pos
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp <|
    (((hU.continuousOn_fderivWithin uniqueDiffOn_cBall le_rfl) z₀ hz₀).sub
      continuousWithinAt_const).norm.eventually (gt_mem_nhds h0)
  have hmvt : ∀ x ∈ cBall ∩ ball z₀ δ, ∀ y ∈ cBall ∩ ball z₀ δ,
      ‖U y - U x - e (y - x)‖ ≤ C * ‖y - x‖ := fun x hx y hy ↦
    Convex.norm_image_sub_le_of_norm_fderivWithin_le' (φ := (e : ℂ →L[ℝ] ℂ)) (C := C)
      ((hU.differentiableOn one_ne_zero).mono inter_subset_left)
      (fun w hw ↦ by
        rw [fderivWithin_inter (isOpen_ball.mem_nhds hw.2)]; exact (hsub ⟨hw.2, hw.1⟩).le)
      ((convex_closedBall 0 1).inter (convex_ball z₀ δ)) hx hy
  have hlower : ∀ x ∈ cBall ∩ ball z₀ δ, ∀ y ∈ cBall ∩ ball z₀ δ,
      ‖y - x‖ ≤ 2 * M * ‖U y - U x‖ := fun x hx y hy ↦ by
    have h2 := (hmvt x hx y hy).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
    have h3 : ‖y - x‖ ≤ M * ‖e (y - x)‖ :=
      (congrArg norm (e.symm_apply_apply (y - x)).symm).trans_le <|
        ((e.symm : ℂ →L[ℝ] ℂ).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have htri := norm_sub_norm_le (e (y - x)) (e (y - x) - (U y - U x))
    rw [sub_sub_cancel, norm_sub_rev] at htri
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : ‖e (y - x)‖ ≤ ‖U y - U x‖ + (2 * M)⁻¹ * ‖y - x‖) hM_pos.le
    rw [mul_add, ← mul_assoc, show M * (2 * M)⁻¹ = 1 / 2 by field_simp [hM_pos.ne']] at hmul
    linarith
  refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_, fun z hz ↦ ?_⟩
  · have h0' := hlower y hy x hx; rw [hxy, sub_self, norm_zero, mul_zero] at h0'
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0')
  · have hz₀_m : z₀ ∈ cBall ∩ ball z₀ δ := ⟨hz₀, mem_ball_self hδ⟩
    rw [show z - z₀ - e.symm (U z - U z₀) = -e.symm (U z - U z₀ - e (z - z₀)) by
      simp only [map_sub, e.symm_apply_apply]; abel, norm_neg]
    have h1 := ((e.symm : ℂ →L[ℝ] ℂ).le_opNorm _).trans
      (mul_le_mul (le_max_left _ _) (hmvt z₀ hz₀_m z hz) (norm_nonneg _) hM_pos.le)
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hlower z₀ hz₀_m z hz) hC_pos.le) hM_pos.le
    have hMC : 2 * M ^ 2 * (ε / (2 * M ^ 2)) = ε := by field_simp [hM_pos.ne']
    have hcoef : M * (C * (2 * M)) ≤ ε := by
      nlinarith [min_le_right (2 * M)⁻¹ (ε / (2 * M ^ 2)), sq_pos_of_pos hM_pos]
    exact (h1.trans h2).trans <| (by ring : M * (C * (2 * M * ‖U z - U z₀‖)) =
      (M * (C * (2 * M))) * ‖U z - U z₀‖).trans_le
      (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))

private lemma exists_radius_lt_one_of_isCompact {α : Type*} [TopologicalSpace α] {K : Set α}
    {f : α → ℝ} (hK : IsCompact K) (hf : ContinuousOn f K) (h0 : ∀ x ∈ K, 0 ≤ f x)
    (h1 : ∀ x ∈ K, f x < 1) : ∃ r ∈ Ico (0 : ℝ) 1, ∀ x ∈ K, f x ≤ r :=
  K.eq_empty_or_nonempty.elim
    (fun he ↦ ⟨0, ⟨le_rfl, zero_lt_one⟩, fun x hx ↦ False.elim (Set.notMem_empty x (he ▸ hx))⟩)
    fun hne ↦ let ⟨x₀, hx₀, hm⟩ := hK.exists_isMaxOn hne hf
      ⟨f x₀, ⟨h0 x₀ hx₀, h1 x₀ hx₀⟩, fun _ hx ↦ hm hx⟩

private lemma exists_radius_det_pos_and_injOn_sphere {U : ℂ → ℂ} (hU_c1 : ContDiffOn ℝ 1 U cBall)
    (hU_inj : Set.InjOn U uSph) (hdet_sph : ∀ z ∈ uSph, 0 < closedBallJacobianDet U z) :
    ∃ r₁ ∈ Ico (0 : ℝ) 1, (∀ z ∈ cBall, r₁ < ‖z‖ → 0 < closedBallJacobianDet U z) ∧
      ∀ r ∈ Ioo r₁ 1, Set.InjOn U (sphere (0 : ℂ) r) := by
  have hK₀_comp : IsCompact (cBall ∩ closedBallJacobianDet U ⁻¹' Iic 0) :=
    (isCompact_closedBall 0 1).of_isClosed_subset
      ((continuousOn_closedBallJacobianDet hU_c1).preimage_isClosed_of_isClosed isClosed_closedBall
        isClosed_Iic) inter_subset_left
  obtain ⟨r₀, hr₀_mem, hr₀_le⟩ := exists_radius_lt_one_of_isCompact hK₀_comp
    continuous_norm.continuousOn (fun _ _ ↦ norm_nonneg _) fun z hz ↦
      lt_of_le_of_ne (mem_closedBall_zero_iff.mp hz.1) fun h1 ↦
        (not_lt_of_ge hz.2) (hdet_sph z (mem_sphere_zero_iff_norm.mpr h1))
  have hloc : ∀ ζ : uSph, ∃ δ > 0,
      ∀ x ∈ cBall ∩ ball ζ.val δ, ∀ y ∈ cBall ∩ ball ζ.val δ, U x = U y → x = y := fun ⟨ζ, hζ⟩ ↦ by
    have hdet' : ‖cbWirt U ζ‖ ^ 2 - ‖cbWirtBar U ζ‖ ^ 2 ≠ 0 :=
      closedBallJacobianDet_eq_cbWirt U ζ ▸ (hdet_sph ζ hζ).ne'
    obtain ⟨δ, hδ, hinj, -⟩ := exists_ball_mvt_equiv hU_c1 (sphere_subset_closedBall hζ)
      (planarRealLinearEquiv _ _ hdet') (eq_planarRealLinear _) zero_lt_one
    exact ⟨δ, hδ, hinj⟩
  choose δ hδ_pos hδ_inj using hloc
  let V : Set (ℂ × ℂ) := ⋃ ζ : uSph, ball ζ.val (δ ζ) ×ˢ ball ζ.val (δ ζ)
  let g : ℂ × ℂ → ℝ × ℂ := fun p ↦ (‖p.1‖ - ‖p.2‖, U p.1 - U p.2)
  have hg_cont : ContinuousOn g (cBall ×ˢ cBall) :=
    (continuous_fst.norm.sub continuous_snd.norm).continuousOn.prodMk
      ((continuous_fst.sub continuous_snd).comp_continuousOn
        (hU_c1.continuousOn.prodMap hU_c1.continuousOn))
  have hK₁_comp : IsCompact (((cBall ×ˢ cBall) ∩ g ⁻¹' {(0, 0)}) \ V) :=
    ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1)).of_isClosed_subset
      ((hg_cont.preimage_isClosed_of_isClosed (isClosed_closedBall.prod isClosed_closedBall)
        isClosed_singleton).sdiff (isOpen_iUnion fun ζ ↦ isOpen_ball.prod isOpen_ball))
      (sdiff_subset.trans inter_subset_left)
  obtain ⟨r₁, hr₁_mem, hr₁_le⟩ := exists_radius_lt_one_of_isCompact hK₁_comp
    continuous_fst.norm.continuousOn (fun _ _ ↦ norm_nonneg _) fun p hp ↦
      lt_of_le_of_ne (mem_closedBall_zero_iff.mp hp.1.1.1) fun h1 ↦ by
        have hg0 : g p = (0, 0) := mem_singleton_iff.mp hp.1.2
        have h2 : ‖p.2‖ = 1 := by linarith [congrArg Prod.fst hg0]
        have hp_eq : p.1 = p.2 := hU_inj (mem_sphere_zero_iff_norm.mpr h1)
          (mem_sphere_zero_iff_norm.mpr h2) (sub_eq_zero.mp (congrArg Prod.snd hg0))
        let ζ : uSph := ⟨p.1, mem_sphere_zero_iff_norm.mpr h1⟩
        exact hp.2 (mem_iUnion.mpr ⟨ζ, mem_ball_self (hδ_pos ζ), hp_eq ▸ mem_ball_self (hδ_pos ζ)⟩)
  refine ⟨max r₀ r₁, ⟨le_max_of_le_left hr₀_mem.1, max_lt hr₀_mem.2 hr₁_mem.2⟩,
    fun z hz hgt ↦ by_contra fun hle ↦
      ((le_max_left r₀ r₁).trans_lt hgt).not_ge (hr₀_le z ⟨hz, not_lt.mp hle⟩),
    fun r hr z₁ hz₁ z₂ hz₂ hUeq ↦ ?_⟩
  have hcb₁ := mem_closedBall_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hz₁).trans_le hr.2.le)
  have hcb₂ := mem_closedBall_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hz₂).trans_le hr.2.le)
  have hV : (z₁, z₂) ∈ V := by_contra fun hnV ↦ by
    have hle := hr₁_le (z₁, z₂) ⟨⟨⟨hcb₁, hcb₂⟩, mem_singleton_iff.mpr <| Prod.ext
      (by dsimp only [g]; rw [mem_sphere_zero_iff_norm.mp hz₁, mem_sphere_zero_iff_norm.mp hz₂,
        sub_self]) (sub_eq_zero.mpr hUeq)⟩, hnV⟩
    linarith [mem_sphere_zero_iff_norm.mp hz₁, le_max_right r₀ r₁, hr.1]
  obtain ⟨ζ, h₁, h₂⟩ := mem_iUnion.mp hV; exact hδ_inj ζ z₁ ⟨hcb₁, h₁⟩ z₂ ⟨hcb₂, h₂⟩ hUeq

/-! ### Turning-angle homotopy, argument principle, and interior Jacobian positivity -/

private lemma im_conj_mul_div_norm_sq {z w : ℂ} (hz : z ≠ 0) :
    (conj z * w).im / ‖z‖ ^ 2 = (w / z).im := by
  have hzz : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [mul_conj, normSq_eq_norm_sq]
  have hnz : ((‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
  rw [show w / z = (conj z * w) / ((‖z‖ ^ 2 : ℝ) : ℂ) by rw [div_eq_div_iff hz hnz, ← hzz]; ring]
  exact (div_ofReal_im _ _).symm

private lemma integral_angleDeriv_circleMap_analytic {H : ℂ → ℂ} {r : ℝ} (hr_pos : 0 < r)
    (hr_lt : r < 1) (hH_an : AnalyticOnNhd ℂ H oBall) (hH_ne : ∀ z ∈ sphere (0 : ℂ) r, H z ≠ 0) :
    ∃ N : ℤ, 0 ≤ N ∧ (N = 0 → ∀ z ∈ ball (0 : ℂ) r, H z ≠ 0) ∧ (∫ t in (0 : ℝ)..(2 * π),
      TauCeti.angleDeriv (fun s ↦ I * circleMap 0 r s * H (circleMap 0 r s)) t) =
        2 * π * (1 + (N : ℝ)) := by
  let w₀ : ℝ → ℂ := fun s ↦ I * circleMap 0 r s * H (circleMap 0 r s)
  have hζ_mem : ∀ t : ℝ, circleMap 0 r t ∈ sphere (0 : ℂ) r := circleMap_mem_sphere 0 hr_pos.le
  have hζ_ball : ∀ t : ℝ, circleMap 0 r t ∈ oBall :=
    fun t ↦ closedBall_subset_ball hr_lt (sphere_subset_closedBall (hζ_mem t))
  have hζ_ne : ∀ t : ℝ, circleMap 0 r t ≠ 0 := fun t h0 ↦ by
    have := mem_sphere_zero_iff_norm.mp (hζ_mem t); rw [h0, norm_zero] at this; linarith
  have hang_eq : ∀ t : ℝ, TauCeti.angleDeriv w₀ t =
      1 + (deriv (circleMap 0 r) t * logDeriv H (circleMap 0 r t)).im := fun t ↦ by
    let ζ := circleMap 0 r t; have hζ0 : ζ ≠ 0 := hζ_ne t; have hHζ : H ζ ≠ 0 := hH_ne ζ (hζ_mem t)
    have hdw₀ : deriv w₀ t = I * (ζ * I) * H ζ + I * ζ * (deriv H ζ * (ζ * I)) :=
      (((hasDerivAt_circleMap 0 r t).const_mul I).mul
        ((hH_an ζ (hζ_ball t)).differentiableAt.hasDerivAt.comp t
          (hasDerivAt_circleMap 0 r t))).deriv
    rw [TauCeti.angleDeriv_apply, im_conj_mul_div_norm_sq
      (mul_ne_zero (mul_ne_zero I_ne_zero hζ0) hHζ), hdw₀]
    have hquot : (I * (ζ * I) * H ζ + I * ζ * (deriv H ζ * (ζ * I))) / (I * ζ * H ζ) =
        I + (ζ * I) * (deriv H ζ / H ζ) := by field_simp [I_ne_zero, hζ0, hHζ]
    change ((I * (ζ * I) * H ζ + I * ζ * (deriv H ζ * (ζ * I))) / (I * ζ * H ζ)).im =
      1 + (deriv (circleMap 0 r) t * logDeriv H ζ).im
    rw [hquot, deriv_circleMap 0 r t, logDeriv_apply, add_im, I_im]
  have hint_log :
      Continuous (fun t : ℝ ↦ deriv (circleMap 0 r) t * logDeriv H (circleMap 0 r t)) := by
    have hd_c : Continuous (deriv (circleMap 0 r)) := by rw [funext (deriv_circleMap 0 r)]; fun_prop
    have hcm : Continuous (circleMap 0 r) := by fun_prop
    rw [funext fun t ↦ congrArg (deriv (circleMap 0 r) t * ·) (logDeriv_apply H (circleMap 0 r t))]
    exact hd_c.mul ((hH_an.deriv.continuousOn.comp_continuous hcm hζ_ball).div
      (hH_an.continuousOn.comp_continuous hcm hζ_ball) fun t ↦ hH_ne _ (hζ_mem t))
  have hH_cb := hH_an.mono (closedBall_subset_ball hr_lt); have hH_mero := hH_cb.meromorphicOn
  have hord_sph : ∀ z ∈ sphere (0 : ℂ) r, meromorphicOrderAt H z = 0 := fun z hz ↦ by
    rw [(hH_cb z (sphere_subset_closedBall hz)).meromorphicOrderAt_eq]
    simp [(hH_cb z (sphere_subset_closedBall hz)).analyticOrderAt_eq_zero.mpr (hH_ne z hz)]
  let S_div := (MeromorphicOn.divisor_ball_support_finite hH_mero).toFinset
  let N : ℤ := ∑ z ∈ S_div, MeromorphicOn.divisor H (ball (0 : ℂ) r) z
  have hfinsum : (∑ᶠ z, ((MeromorphicOn.divisor H (ball (0 : ℂ) r) z : ℤ) : ℂ)) = (N : ℂ) := by
    rw [finsum_eq_finsetSum_of_support_subset _ (s := S_div) fun z hz ↦ by simpa [S_div] using hz]
    push_cast [N]; rfl
  have hH_ball : AnalyticOnNhd ℂ H (ball (0 : ℂ) r) := hH_cb.mono ball_subset_closedBall
  have hdiv_nonneg := MeromorphicOn.AnalyticOnNhd.divisor_nonneg hH_ball
  refine ⟨N, Finset.sum_nonneg fun z _ ↦ hdiv_nonneg z, fun hN0 z hz hHz0 ↦ ?_, ?_⟩
  · have hsum0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ hdiv_nonneg w).mp hN0
    have hdivz0 : MeromorphicOn.divisor H (ball (0 : ℂ) r) z = 0 :=
      if hzS : z ∈ S_div then hsum0 z hzS else by simpa [S_div] using hzS
    have hr_sph : (r : ℂ) ∈ sphere (0 : ℂ) r := by simp [abs_of_pos hr_pos]
    have htop := hH_mero.meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_closedBall 0 r).isPreconnected (sphere_subset_closedBall hr_sph)
      (ball_subset_closedBall hz) (by simp [hord_sph _ hr_sph])
    rw [MeromorphicOn.divisor_apply hH_ball.meromorphicOn hz, WithTop.untop₀_eq_zero] at hdivz0
    have hord0 : meromorphicOrderAt H z = 0 := hdivz0.resolve_right htop
    rw [(hH_ball z hz).meromorphicOrderAt_eq] at hord0
    cases ha : analyticOrderAt H z with
    | top => simp [ha] at hord0
    | coe n =>
      simp only [ha, ENat.map_natCast, Nat.cast_eq_zero, WithTop.coe_eq_zero] at hord0
      exact ((hH_ball z hz).analyticOrderAt_eq_zero.mp (by simp [ha, hord0])) hHz0
  · have hint_im : (∫ t in (0 : ℝ)..(2 * π),
        (deriv (circleMap 0 r) t * logDeriv H (circleMap 0 r t)).im) =
          (circleIntegral (logDeriv H) 0 r).im := by
      simpa only [imCLM_apply, circleIntegral, smul_eq_mul] using
        Complex.imCLM.intervalIntegral_comp_comm (hint_log.intervalIntegrable 0 (2 * π))
    have hint_eq : (∫ t in (0 : ℝ)..(2 * π), TauCeti.angleDeriv w₀ t) =
        (∫ _ in (0 : ℝ)..(2 * π), (1 : ℝ)) + ∫ t in (0 : ℝ)..(2 * π),
          (deriv (circleMap 0 r) t * logDeriv H (circleMap 0 r t)).im := by
      simp_rw [hang_eq]; exact intervalIntegral.integral_add intervalIntegrable_const
        ((Complex.continuous_im.comp hint_log).intervalIntegrable 0 (2 * π))
    rw [hint_eq, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, hint_im,
      TauCeti.Contour.argumentPrinciple_divisor hr_pos.le hH_mero hord_sph, hfinsum,
      show 2 * (π : ℂ) * I * (N : ℂ) = (((2 * π * (N : ℝ)) : ℝ) : ℂ) * I by push_cast; ring,
      mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring

private lemma det_pos_closedBall_of_det_pos_sphere {U : ℂ → ℂ} (hU_harm : HarmonicOnNhd U oBall)
    (hU_c1 : ContDiffOn ℝ 1 U cBall) (hU_inj : Set.InjOn U uSph)
    (hdet_sph : ∀ z ∈ uSph, 0 < closedBallJacobianDet U z) :
    ∀ z ∈ cBall, 0 < closedBallJacobianDet U z := by
  obtain ⟨h, g, hh, hg, -, hfg⟩ := exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hU_harm
  have hFG : ∀ z ∈ oBall, cbWirt U z = deriv h z ∧ conj (cbWirtBar U z) = deriv g z := fun z hz ↦ by
    have hnhds := Filter.mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
    have hfeq : U =ᶠ[𝓝 z] fun w ↦ h w + conj (g w) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hfg
    exact ⟨by rw [cbWirt, fderivWithin_of_mem_nhds hnhds, div_eq_inv_mul,
        ← planarWirtingerDeriv_eq_fderiv, hfeq.planarWirtingerDeriv,
        planarWirtingerDeriv_add_conj (hh z hz).differentiableAt (hg z hz).differentiableAt],
      by rw [cbWirtBar, fderivWithin_of_mem_nhds hnhds, div_eq_inv_mul,
        ← planarWirtingerDerivBar_eq_fderiv, hfeq.planarWirtingerDerivBar,
        planarWirtingerDerivBar_add_conj (hh z hz).differentiableAt (hg z hz).differentiableAt,
        conj_conj]⟩
  obtain ⟨r₁, hr₁_mem, hr₁_det, hr₁_inj⟩ :=
    exists_radius_det_pos_and_injOn_sphere hU_c1 hU_inj hdet_sph
  have hdh_an := hh.deriv; have hdg_an := hg.deriv
  have hF_ne_ball : ∀ z₀ ∈ oBall, deriv h z₀ ≠ 0 := fun z₀ hz₀ ↦ by
    let r : ℝ := (max r₁ ‖z₀‖ + 1) / 2; have hmax_lt := max_lt hr₁_mem.2 (mem_ball_zero_iff.mp hz₀)
    have hr_gt_r₁ : r₁ < r := by dsimp only [r]; linarith [le_max_left r₁ ‖z₀‖]
    have hr_gt_z₀ : ‖z₀‖ < r := by dsimp only [r]; linarith [le_max_right r₁ ‖z₀‖]
    have hr_lt : r < 1 := by dsimp only [r]; linarith
    have hr_pos : 0 < r := lt_of_le_of_lt hr₁_mem.1 hr_gt_r₁
    have hζ_mem : ∀ t : ℝ, circleMap 0 r t ∈ sphere (0 : ℂ) r := circleMap_mem_sphere 0 hr_pos.le
    have hζ_ball : ∀ t : ℝ, circleMap 0 r t ∈ oBall :=
      fun t ↦ closedBall_subset_ball hr_lt (sphere_subset_closedBall (hζ_mem t))
    have hnorm_lt_sph : ∀ z ∈ sphere (0 : ℂ) r, ‖deriv g z‖ < ‖deriv h z‖ := fun z hz ↦ by
      have hz_b := closedBall_subset_ball hr_lt (sphere_subset_closedBall hz)
      have hpos := hr₁_det z (ball_subset_closedBall hz_b)
        (by rw [mem_sphere_zero_iff_norm.mp hz]; exact hr_gt_r₁)
      rwa [closedBallJacobianDet_eq_cbWirt, (hFG z hz_b).1, ← norm_conj (cbWirtBar U z),
        (hFG z hz_b).2, sub_pos, sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)] at hpos
    have hcm_cd : ∀ {n : ℕ}, ContDiff ℝ n (circleMap 0 r) := fun {n} ↦ by
      rw [show circleMap 0 r = fun t : ℝ ↦ (r : ℂ) * exp ((ofRealCLM t) * I) by
        ext t; simp [circleMap, ofRealCLM_apply]]
      exact contDiff_const.mul ((ofRealCLM.contDiff.mul contDiff_const).cexp)
    have hc_an : ∀ {f : ℂ → ℂ} {n : ℕ},
        AnalyticOnNhd ℂ f oBall → ContDiff ℝ n (fun t ↦ f (circleMap 0 r t)) := fun hf ↦
      contDiff_iff_contDiffAt.mpr fun t ↦
        ((hf _ (hζ_ball t)).contDiffAt.restrict_scalars ℝ).of_le le_top |>.comp t hcm_cd.contDiffAt
    let γ : ℝ → ℂ := fun t ↦ h (circleMap 0 r t) + conj (g (circleMap 0 r t))
    have hγ_cd : ContDiff ℝ 2 γ := (hc_an hh).add (conjCLE.contDiff.comp (hc_an hg))
    have hγ_per : Function.Periodic γ (2 * π) := fun t ↦ by simp only [γ, periodic_circleMap 0 r t]
    let u : ℝ → ℂ := fun t ↦ I * circleMap 0 r t * deriv h (circleMap 0 r t)
    let v : ℝ → ℂ := fun t ↦ I * conj (circleMap 0 r t) * conj (deriv g (circleMap 0 r t))
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (u t - v t) t := fun t ↦ by
      refine (((hh _ (hζ_ball t)).differentiableAt.hasDerivAt.comp t
        (hasDerivAt_circleMap 0 r t)).add (conjCLE.hasFDerivAt.comp_hasDerivAt t
          ((hg _ (hζ_ball t)).differentiableAt.hasDerivAt.comp t
            (hasDerivAt_circleMap 0 r t)))).congr_deriv ?_
      simp only [u, v, ContinuousLinearEquiv.coe_coe, conjCLE_apply, map_mul, conj_I]; ring
    have hγ_reg : ∀ t : ℝ, deriv γ t ≠ 0 := fun t h0 ↦ by
      have hn := congrArg norm (sub_eq_zero.mp ((hγ_deriv t).deriv ▸ h0))
      simp only [u, v, norm_mul, norm_I, one_mul, norm_conj,
        mem_sphere_zero_iff_norm.mp (hζ_mem t)] at hn
      linarith [mul_lt_mul_of_pos_left (hnorm_lt_sph _ (hζ_mem t)) hr_pos]
    have hγ_inj : InjOn γ (Ico 0 (2 * π)) := fun t₁ ht₁ t₂ ht₂ heq ↦
      injOn_circleMap_of_abs_sub_le' hr_pos.ne' (by linarith) ht₁ ht₂ <|
        hr₁_inj r ⟨hr_gt_r₁, hr_lt⟩ (hζ_mem t₁) (hζ_mem t₂)
          (by rwa [hfg _ (hζ_ball t₁), hfg _ (hζ_ball t₂)])
    have hturn := TauCeti.turningIntegral_eq_two_pi_mul_jordanSign
      Real.two_pi_pos hγ_cd hγ_per hγ_reg hγ_inj
    have hu_cd : ContDiff ℝ 1 u := (contDiff_const.mul hcm_cd).mul (hc_an hdh_an)
    have hv_cd : ContDiff ℝ 1 v :=
      (contDiff_const.mul (conjCLE.contDiff.comp hcm_cd)).mul (conjCLE.contDiff.comp (hc_an hdg_an))
    have := hu_cd.continuous; have := hv_cd.continuous
    have := hu_cd.continuous_deriv_one; have := hv_cd.continuous_deriv_one
    let W : ℝ → ℝ → ℂ := fun lam t ↦ u t - lam • v t
    let W_t : ℝ → ℝ → ℂ := fun lam t ↦ deriv u t - lam • deriv v t
    have hW_ne : ∀ lam ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 (2 * π), W lam t ≠ 0 := fun lam hlam t _ h0 ↦ by
      have hn := congrArg norm (sub_eq_zero.mp h0)
      simp only [u, v, norm_smul, norm_mul, norm_I, one_mul, norm_conj, Real.norm_eq_abs,
        abs_of_nonneg hlam.1, mem_sphere_zero_iff_norm.mp (hζ_mem t)] at hn
      nlinarith [hnorm_lt_sph _ (hζ_mem t), mul_le_mul_of_nonneg_right hlam.2
        (show 0 ≤ r * ‖deriv g (circleMap 0 r t)‖ by positivity)]
    have hW_deriv : ∀ lam ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 (2 * π), HasDerivAt (W lam) (W_t lam t) t :=
      fun lam _ t _ ↦ (hu_cd.differentiable one_ne_zero t).hasDerivAt.sub
        ((hv_cd.differentiable one_ne_zero t).hasDerivAt.const_smul lam)
    have hW_closed : ∀ lam ∈ Icc (0 : ℝ) 1,
        (‖W lam 0‖⁻¹ : ℝ) • W lam 0 = (‖W lam (2 * π)‖⁻¹ : ℝ) • W lam (2 * π) := fun lam _ ↦ by
      rw [show W lam (2 * π) = W lam 0 from by
        simpa [W, u, v] using congrArg
          (fun z ↦ I * z * deriv h z - lam • (I * conj z * conj (deriv g z)))
          (periodic_circleMap 0 r 0)]
    have hhom := TauCeti.integral_angleDeriv_homotopy Real.two_pi_pos.le
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ W p.1 p.2).continuousOn
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ W_t p.1 p.2).continuousOn hW_ne hW_deriv hW_closed
    obtain ⟨N, hN_nonneg, hN_zero, hint0⟩ := integral_angleDeriv_circleMap_analytic hr_pos hr_lt
      hdh_an fun z hz ↦ norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) (hnorm_lt_sph z hz))
    rw [show W 1 = deriv γ from funext fun t ↦ by rw [(hγ_deriv t).deriv]; simp [W],
      ← TauCeti.turningIntegral_def, show W 0 = u from funext fun s ↦ by simp [W], hint0, hturn]
      at hhom
    have hlin : 1 + N = TauCeti.Contour.jordanSign γ 0 (2 * π) := by
      exact_mod_cast mul_left_cancel₀ Real.two_pi_pos.ne' hhom
    have := (abs_le.mp (TauCeti.Contour.abs_jordanSign_le_one γ 0 (2 * π))).2
    exact hN_zero (by omega) z₀ (mem_ball_zero_iff.mpr hr_gt_z₀)
  have hF_ne_cb : ∀ z ∈ cBall, cbWirt U z ≠ 0 := fun z hz ↦
    (eq_or_lt_of_le (mem_closedBall_zero_iff.mp hz)).elim
      (fun h1 h0 ↦ by
        have hpos := hdet_sph z (mem_sphere_zero_iff_norm.mpr h1)
        rw [closedBallJacobianDet_eq_cbWirt, h0, norm_zero, zero_pow two_ne_zero] at hpos
        nlinarith [sq_nonneg ‖cbWirtBar U z‖])
      fun hlt ↦ (hFG z (mem_ball_zero_iff.mpr hlt)).1 ▸ hF_ne_ball z (mem_ball_zero_iff.mpr hlt)
  let q : ℂ → ℂ := fun z ↦ conj (cbWirtBar U z) / cbWirt U z
  have hq_cont : ContinuousOn q cBall :=
    (continuous_conj.comp_continuousOn (continuousOn_cbWirt_and_bar hU_c1).2).div
      (continuousOn_cbWirt_and_bar hU_c1).1 hF_ne_cb
  have hq_dc : DiffContOnCl ℂ q oBall :=
    ⟨(hdg_an.differentiableOn.div hdh_an.differentiableOn hF_ne_ball).congr fun z hz ↦ by
      dsimp only [q, Pi.div_apply]; rw [(hFG z hz).2, (hFG z hz).1],
      by rwa [closure_ball (0 : ℂ) one_ne_zero]⟩
  obtain ⟨ζ₀, hζ₀_sph, hζ₀_max⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn ⟨1, by simp⟩
    (hq_cont.norm.mono sphere_subset_closedBall)
  have hC_lt : ‖q ζ₀‖ < 1 := by
    dsimp only [q]; rw [norm_div, norm_conj,
      div_lt_one (norm_pos_iff.mpr (hF_ne_cb ζ₀ (sphere_subset_closedBall hζ₀_sph)))]
    have hpos := hdet_sph ζ₀ hζ₀_sph
    rwa [closedBallJacobianDet_eq_cbWirt, sub_pos, sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
      at hpos
  intro z hz; have hlt1 : ‖q z‖ < 1 := (norm_le_of_forall_mem_frontier_norm_le isBounded_ball hq_dc
    (fun w hw ↦ hζ₀_max (by rwa [frontier_ball (0 : ℂ) one_ne_zero] at hw))
    (by rwa [closure_ball (0 : ℂ) one_ne_zero])).trans_lt hC_lt
  dsimp only [q] at hlt1; rw [norm_div, norm_conj,
    div_lt_one (norm_pos_iff.mpr (hF_ne_cb z hz))] at hlt1
  rwa [closedBallJacobianDet_eq_cbWirt, sub_pos, sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]

/-! ### Jordan domain image inclusion, covering bijection, and $C^1$ inverse -/

private lemma isLocalHomeomorph_ball_comp {U : ℂ → ℂ}
    (hU_harm : HarmonicOnNhd U oBall) (hdet : ∀ z ∈ oBall, complexJacobian U z ≠ 0) :
    IsLocalHomeomorph (U ∘ (Subtype.val : oBall → ℂ)) := by
  have hU_loc : IsLocalHomeomorphOn U oBall := fun z₀ hz₀ ↦ by
    have hdet₀ : ‖planarWirtingerDeriv U z₀‖ ^ 2 - ‖planarWirtingerDerivBar U z₀‖ ^ 2 ≠ 0 := by
      simpa only [complexJacobian_apply] using hdet z₀ hz₀
    let e := planarRealLinearEquiv (planarWirtingerDeriv U z₀) (planarWirtingerDerivBar U z₀) hdet₀
    have hf' : HasStrictFDerivAt U (e : ℂ →L[ℝ] ℂ) z₀ :=
      (by ext v; rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar U z₀ v,
        ContinuousLinearEquiv.coe_coe, planarRealLinearEquiv_apply] :
          fderiv ℝ U z₀ = (e : ℂ →L[ℝ] ℂ)) ▸ (hU_harm z₀ hz₀).analyticAt.hasStrictFDerivAt
    exact ⟨hf'.toOpenPartialHomeomorph U, hf'.mem_toOpenPartialHomeomorph_source,
      (hf'.toOpenPartialHomeomorph_coe).symm⟩
  exact isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr <|
    hU_loc.comp isOpen_ball.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
      fun z _ ↦ z.property

private lemma image_ball_subset_jordan_inside {U : ℂ → ℂ} {S : Set ℂ}
    (hS_open : IsOpen S) (hS_bdd : Bornology.IsBounded S) (hU_cont : ContinuousOn U cBall)
    (hU_open_img : IsOpen (U '' oBall)) (hU_bdry : Set.BijOn U uSph (frontier S)) :
    TauCeti.IsJordanDomain S ∧ U '' oBall ⊆ S := by
  have hJC : TauCeti.IsJordanCurve (frontier S) :=
    hU_bdry.image_eq ▸ (TauCeti.isJordanCurve_sphere (0 : ℂ) zero_lt_one).image
      (hU_cont.mono sphere_subset_closedBall) hU_bdry.injOn
  have hS_eq : S = TauCeti.filledHull (frontier S) \ frontier S :=
    hJC.eq_filledHull_sdiff_of_isOpen_of_isBounded hS_open hS_bdd
  have hH_eq : TauCeti.filledHull (frontier S) = closure S := by
    conv_rhs => rw [hS_eq, hJC.closure_filledHull_sdiff]
  let H := TauCeti.filledHull (frontier S); let W := U '' oBall
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num
  have hK_comp : IsCompact (U '' cBall) := (isCompact_closedBall 0 1).image_of_continuousOn hU_cont
  have hclW_sub : closure W ⊆ W ∪ frontier S := by
    refine (closure_minimal (image_mono ball_subset_closedBall) hK_comp.isClosed).trans ?_
    rw [← ball_union_sphere, image_union, hU_bdry.image_eq]
  have hE_or := (TauCeti.isConnected_compl_filledHull hrank
    (hS_bdd.closure.subset frontier_subset_closure)).isPreconnected.subset_or_subset
    hU_open_img isClosed_closure.isOpen_compl
    (disjoint_iff_inter_eq_empty.mpr <| eq_empty_iff_forall_notMem.mpr
      fun w ⟨hwW, hwncl⟩ ↦ hwncl (subset_closure hwW))
    fun w hwE ↦ by
      by_cases hwW : w ∈ W; · exact Or.inl hwW
      exact Or.inr fun hwcl ↦ (hclW_sub hwcl).elim hwW
        fun hwC ↦ hwE (hH_eq.symm ▸ frontier_subset_closure hwC)
  have hnot_sub : ¬ Hᶜ ⊆ W := fun hsub ↦ by
    obtain ⟨R, hR⟩ := ((hH_eq ▸ hS_bdd.closure).union
      (hK_comp.isBounded.subset (hsub.trans (image_mono ball_subset_closedBall)))).subset_ball 0
    have hmem := hR ((union_compl_self H).symm ▸ mem_univ ((max R 0 + 1 : ℝ) : ℂ))
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith [le_max_right R 0])] at hmem; linarith [le_max_left R 0]
  exact ⟨hS_eq ▸ hJC.isJordanDomain_filledHull_sdiff, by
    rw [hS_eq, ← hJC.interior_filledHull]; exact interior_maximal (fun w hwW ↦
      by_contra fun hwE ↦ hE_or.resolve_left hnot_sub hwE (subset_closure hwW)) hU_open_img⟩

private lemma bijOn_ball_of_localHomeomorph_jordan {U : ℂ → ℂ} {S : Set ℂ}
    (hS_open : IsOpen S) (hJD : TauCeti.IsJordanDomain S) (hU_cont : ContinuousOn U cBall)
    (hUiB_loc : IsLocalHomeomorph (U ∘ (Subtype.val : oBall → ℂ))) (hU_maps : MapsTo U oBall S)
    (hU_sph_not_S : ∀ z ∈ uSph, U z ∉ S) : Set.BijOn U oBall S := by
  obtain ⟨e_rm, he_src, he_tgt, -⟩ :=
    TauCeti.riemannMapping_openPartialHomeomorph hS_open hJD.isSimplyConnected hJD.ne_univ
  let ψ : S ≃ₜ oBall := (Homeomorph.setCongr he_src.symm).trans
    (e_rm.toHomeomorphSourceTarget.trans (Homeomorph.setCongr he_tgt))
  let fS : oBall → S := fun z ↦ ⟨U z.val, hU_maps z.property⟩; let fD : oBall → oBall := ψ ∘ fS
  have hfS_cont : Continuous fS := continuous_induced_rng.mpr hUiB_loc.continuous
  have hfD_loc : IsLocalHomeomorph fD := ψ.isLocalHomeomorph.comp <|
    (show IsLocalHomeomorph ((Subtype.val : S → ℂ) ∘ fS) from hUiB_loc).of_comp
      hS_open.isOpenEmbedding_subtypeVal.isLocalHomeomorph hfS_cont
  have hcompact_pre : ∀ K : Set oBall, IsCompact K → IsCompact (fD ⁻¹' K) := fun K hK ↦ by
    let K' : Set ℂ := Subtype.val '' (ψ.symm '' K)
    have hpre_eq : (Subtype.val : oBall → ℂ) '' (fD ⁻¹' K) = cBall ∩ U ⁻¹' K' := by
      ext z; refine ⟨by rintro ⟨⟨w, hwB⟩, hwK, rfl⟩; exact ⟨ball_subset_closedBall hwB, fS ⟨w, hwB⟩,
        ⟨fD ⟨w, hwB⟩, hwK, ψ.symm_apply_apply _⟩, rfl⟩, ?_⟩
      rintro ⟨hzCl, ⟨w, ⟨y, hyK, rfl⟩, hUw⟩⟩
      have hzD : z ∈ oBall := (eq_or_lt_of_le (mem_closedBall.mp hzCl)).elim
        (fun hd ↦ False.elim (hU_sph_not_S z (mem_sphere.mpr hd) (hUw ▸
            (ψ.symm y).property))) mem_ball.mpr
      have hfSz : fS ⟨z, hzD⟩ = ψ.symm y := Subtype.ext hUw.symm; refine ⟨⟨z, hzD⟩, ?_, rfl⟩
      change ψ (fS ⟨z, hzD⟩) ∈ K; rwa [hfSz, ψ.apply_symm_apply]
    rw [IsEmbedding.subtypeVal.isCompact_iff, hpre_eq]
    exact (isCompact_closedBall 0 1).of_isClosed_subset
      (hU_cont.preimage_isClosed_of_isClosed isClosed_closedBall
        ((hK.image ψ.symm.continuous).image continuous_subtypeVal).isClosed) inter_subset_left
  have : LocallyCompactSpace oBall := isOpen_ball.locallyCompactSpace
  have hfD_cov : IsCoveringMap fD := isCoveringMap_iff_isCoveringMapOn_univ.mpr
    (IsCoveringMapOn.of_isLocalHomeomorph_of_isCompact_preimage isOpen_univ
      (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mp hfD_loc) fun K _ hK ↦ hcompact_pre K hK)
  let z₀ : oBall := ⟨0, mem_ball_self zero_lt_one⟩
  obtain ⟨F, ⟨hFz₀, hFsec⟩, _⟩ := hfD_cov.existsUnique_continuousMap_lifts_of_convex
    (convex_ball 0 1) (ContinuousMap.id oBall) (fD z₀) z₀ rfl
  let fD_cm : C(oBall, oBall) := ⟨fD, ψ.continuous.comp hfS_cont⟩
  obtain ⟨_, _, huniq⟩ := hfD_cov.existsUnique_continuousMap_lifts_of_convex
    (convex_ball 0 1) fD_cm z₀ z₀ rfl
  have hG_eq : F.comp fD_cm = ContinuousMap.id oBall :=
    (huniq (F.comp fD_cm) ⟨hFz₀, funext fun x ↦ congrFun hFsec (fD x)⟩).trans
      (huniq (ContinuousMap.id _) ⟨rfl, rfl⟩).symm
  have hfD_bij : Function.Bijective fD :=
    Function.bijective_iff_has_inverse.mpr ⟨F, DFunLike.congr_fun hG_eq, congrFun hFsec⟩
  refine ⟨hU_maps, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun w hw ↦ ?_⟩
  · have heq' : fS ⟨z₁, hz₁⟩ = fS ⟨z₂, hz₂⟩ := Subtype.ext heq
    exact congrArg Subtype.val (hfD_bij.1 (congrArg ψ heq'))
  · obtain ⟨z, hz⟩ :=
      hfD_bij.2 (ψ ⟨w, hw⟩); exact ⟨z.val, z.property, congrArg Subtype.val (ψ.injective hz)⟩

private lemma contDiffOn_invFunOn_closure_of_bijOn_det_ne_zero {U : ℂ → ℂ} {S : Set ℂ}
    (hU_c1 : ContDiffOn ℝ 1 U cBall) (hbij : Set.BijOn U cBall (closure S))
    (hdet : ∀ z ∈ cBall, closedBallJacobianDet U z ≠ 0) :
    ContDiffOn ℝ 1 (Function.invFunOn U cBall) (closure S) := by
  let Φ := Function.invFunOn U cBall
  have : CompactSpace cBall := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  let e_homeo : cBall ≃ₜ closure S := (continuous_induced_rng.mpr
    (hU_c1.continuousOn.comp_continuous continuous_subtypeVal Subtype.prop) :
      Continuous hbij.equiv).homeoOfEquivCompactToT2
  have hΦ_cont : ContinuousOn Φ (closure S) := by
    rw [continuousOn_iff_continuous_domRestrict,
      show (closure S).domRestrict Φ = fun w : closure S ↦ (e_homeo.symm w : ℂ) from funext fun w ↦
        hbij.injOn (hbij.surjOn.mapsTo_invFunOn w.property) (e_homeo.symm w).property
          ((hbij.invOn_invFunOn.2 w.property).trans
            (congrArg Subtype.val (e_homeo.apply_symm_apply w)).symm)]
    exact continuous_subtypeVal.comp e_homeo.symm.continuous
  let c₁ : ℂ → ℂ := fun z ↦ conj (cbWirt U z) / ((closedBallJacobianDet U z : ℝ) : ℂ)
  let c₂ : ℂ → ℂ := fun z ↦ -cbWirtBar U z / ((closedBallJacobianDet U z : ℝ) : ℂ)
  let f' : ℂ → ℂ →L[ℝ] ℂ :=
    fun w ↦ c₁ (Φ w) • ContinuousLinearMap.id ℝ ℂ + c₂ (Φ w) • (conjCLE : ℂ →L[ℝ] ℂ)
  have hJ_c :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_closedBallJacobianDet hU_c1)
  have hJ_ne := fun z hz ↦ ofReal_ne_zero.mpr (hdet z hz)
  have hc₁_c := (continuous_conj.comp_continuousOn (continuousOn_cbWirt_and_bar hU_c1).1).div
    hJ_c hJ_ne
  have hc₂_c := (continuousOn_cbWirt_and_bar hU_c1).2.neg.div hJ_c hJ_ne
  have hf'_cont : ContinuousOn f' (closure S) :=
    ((hc₁_c.comp hΦ_cont hbij.surjOn.mapsTo_invFunOn).smul continuousOn_const).add
      ((hc₂_c.comp hΦ_cont hbij.surjOn.mapsTo_invFunOn).smul continuousOn_const)
  have hf'_deriv : ∀ w₀ ∈ closure S, HasFDerivWithinAt Φ (f' w₀) (closure S) w₀ := fun w₀ hw₀ ↦ by
    let z₀ := Φ w₀; have hz₀ : z₀ ∈ cBall := hbij.surjOn.mapsTo_invFunOn hw₀
    have hUz₀ : U z₀ = w₀ := hbij.invOn_invFunOn.2 hw₀
    have hdet' : ‖cbWirt U z₀‖ ^ 2 - ‖cbWirtBar U z₀‖ ^ 2 ≠ 0 :=
      closedBallJacobianDet_eq_cbWirt U z₀ ▸ hdet z₀ hz₀
    let e := planarRealLinearEquiv (cbWirt U z₀) (cbWirtBar U z₀) hdet'
    have hf'_eq : f' w₀ = (e.symm : ℂ →L[ℝ] ℂ) := by
      ext v; simp only [f', z₀, c₁, c₂, e, add_apply, smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearEquiv.coe_coe, conjCLE_apply, planarRealLinearEquiv_symm_apply,
        smul_eq_mul, closedBallJacobianDet_eq_cbWirt]; ring
    rw [hf'_eq, hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
    obtain ⟨δ, hδ, -, herr⟩ := exists_ball_mvt_equiv hU_c1 hz₀ e (eq_planarRealLinear _) hε
    filter_upwards [self_mem_nhdsWithin, (hΦ_cont w₀ hw₀).eventually (ball_mem_nhds z₀ hδ)]
      with w hwCl hw_ball
    simpa only [Φ, z₀, hbij.invOn_invFunOn.2 hwCl, hUz₀, ContinuousLinearEquiv.coe_coe] using
      herr (Φ w) ⟨hbij.surjOn.mapsTo_invFunOn hwCl, hw_ball⟩
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by norm_num,
    contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
  exact fun w hw ↦ ⟨closure S, by rw [insert_eq_of_mem hw]; exact self_mem_nhdsWithin,
    by simp, f', hf'_deriv, contDiffOn_zero.mpr hf'_cont⟩

/-! ### Main theorems: Alessandrini–Nesi diffeomorphism theorem and equivalences -/

/-- **Alessandrini–Nesi closed-disk harmonic diffeomorphism theorem** (sufficiency). -/
theorem alessandrini_nesi_closedBall_diffeomorph {U : ℂ → ℂ} {S : Set ℂ} (hS_open : IsOpen S)
    (hS_bdd : Bornology.IsBounded S) (hU_harm : HarmonicOnNhd U (Metric.ball (0 : ℂ) 1))
    (hU_c1 : ContDiffOn ℝ 1 U (Metric.closedBall (0 : ℂ) 1))
    (hU_bdry : Set.BijOn U (Metric.sphere (0 : ℂ) 1) (frontier S))
    (hdet_sph : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < closedBallJacobianDet U z) :
    (∀ z ∈ Metric.closedBall (0 : ℂ) 1, 0 < closedBallJacobianDet U z) ∧
      Set.BijOn U (Metric.ball (0 : ℂ) 1) S ∧ IsSensePreservingClosedBallC1DiffeomorphOn U S ∧
      IsHarmonicDiffeomorphOn U (Metric.ball (0 : ℂ) 1) S := by
  have hdet_cb := det_pos_closedBall_of_det_pos_sphere hU_harm hU_c1 hU_bdry.injOn hdet_sph
  have hJ_pos_ball : ∀ z ∈ oBall, 0 < complexJacobian U z := fun z hz ↦
    closedBallJacobianDet_eq_complexJacobian_of_mem_ball hz ▸ hdet_cb z (ball_subset_closedBall hz)
  have hUiB_loc := isLocalHomeomorph_ball_comp hU_harm fun z hz ↦ (hJ_pos_ball z hz).ne'
  obtain ⟨hJD, hsub_S⟩ := image_ball_subset_jordan_inside hS_open hS_bdd hU_c1.continuousOn
    (image_eq_range U oBall ▸ hUiB_loc.isOpenMap.isOpen_range) hU_bdry
  have hsph_not_S : ∀ z ∈ uSph, U z ∉ S := fun z hz hUS ↦
    (hS_open.frontier_eq ▸ hU_bdry.mapsTo hz).2 hUS
  have hbij_ball := bijOn_ball_of_localHomeomorph_jordan hS_open hJD hU_c1.continuousOn hUiB_loc
    (mapsTo_iff_image_subset.mpr hsub_S) hsph_not_S
  have hbij_cb : Set.BijOn U cBall (closure S) := by
    rw [← ball_union_sphere, show closure S = S ∪ frontier S by
      rw [hS_open.frontier_eq, union_sdiff_cancel subset_closure]]
    refine ⟨hbij_ball.mapsTo.union_union hU_bdry.mapsTo, fun z₁ hz₁ z₂ hz₂ heq ↦
      hz₁.elim (fun h₁ ↦ hz₂.elim (fun h₂ ↦ hbij_ball.injOn h₁ h₂ heq)
        fun h₂ ↦ False.elim (hsph_not_S z₂ h₂ (heq ▸ hbij_ball.mapsTo h₁)))
        fun h₁ ↦ hz₂.elim (fun h₂ ↦ False.elim (hsph_not_S z₁ h₁ (heq.symm ▸ hbij_ball.mapsTo h₂)))
          fun h₂ ↦ hU_bdry.injOn h₁ h₂ heq, hbij_ball.surjOn.union_union hU_bdry.surjOn⟩
  exact ⟨hdet_cb, hbij_ball,
    ⟨⟨hbij_cb, hU_c1, contDiffOn_invFunOn_closure_of_bijOn_det_ne_zero hU_c1 hbij_cb
      fun z hz ↦ (hdet_cb z hz).ne'⟩, isSensePreservingOn_iff_complexJacobian_pos.mpr hJ_pos_ball⟩,
    isHarmonicDiffeomorphOn_of_bijOn isOpen_ball hS_open hU_harm hbij_ball⟩

/-- Any closed-disk `C^1` diffeomorphism has nonvanishing closed-disk Jacobian determinant. -/
theorem closedBallJacobianDet_ne_zero_of_isClosedBallC1DiffeomorphOn {U : ℂ → ℂ} {S : Set ℂ}
    (h : IsClosedBallC1DiffeomorphOn U S) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    closedBallJacobianDet U z ≠ 0 := by
  let Φ := Function.invFunOn U cBall
  have hUz := (h.2.1.differentiableOn one_ne_zero z hz).hasFDerivWithinAt
  have hΦw := (h.2.2.differentiableOn one_ne_zero (U z) (h.1.mapsTo hz)).hasFDerivWithinAt
  have hid : HasFDerivWithinAt (Φ ∘ U) (ContinuousLinearMap.id ℝ ℂ) cBall z :=
    (hasFDerivWithinAt_id z cBall).congr
      (fun x hx ↦ h.1.invOn_invFunOn.1 hx) (h.1.invOn_invFunOn.1 hz)
  have hdet := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ LinearMap.det L.toLinearMap)
    ((uniqueDiffOn_cBall z hz).eq (hΦw.comp z hUz h.1.mapsTo) hid)
  change LinearMap.det ((fderivWithin ℝ Φ (closure S) (U z)).toLinearMap.comp
    (fderivWithin ℝ U cBall z).toLinearMap) =
      LinearMap.det (ContinuousLinearMap.id ℝ ℂ).toLinearMap at hdet
  rw [LinearMap.det_comp, ContinuousLinearMap.coe_id, LinearMap.det_id,
    ← closedBallJacobianDet_apply] at hdet; exact right_ne_zero_of_mul_eq_one hdet

/-- **Sense-preserving Alessandrini–Nesi equivalence**. -/
theorem isSensePreservingClosedBallC1DiffeomorphOn_iff_det_pos_sphere {U : ℂ → ℂ} {S : Set ℂ}
    (hS_open : IsOpen S) (hS_bdd : Bornology.IsBounded S)
    (hU_harm : HarmonicOnNhd U (Metric.ball (0 : ℂ) 1))
    (hU_c1 : ContDiffOn ℝ 1 U (Metric.closedBall (0 : ℂ) 1))
    (hU_bdry : Set.BijOn U (Metric.sphere (0 : ℂ) 1) (frontier S)) :
    IsSensePreservingClosedBallC1DiffeomorphOn U S ↔
      ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < closedBallJacobianDet U z := by
  refine ⟨fun h z hz ↦ by_contra fun hle ↦ ?_, fun hdet ↦
    (alessandrini_nesi_closedBall_diffeomorph hS_open hS_bdd hU_harm hU_c1 hU_bdry hdet).2.2.1⟩
  have hne : ∀ {w}, w ∈ cBall → closedBallJacobianDet U w ≠ 0 :=
    fun hw ↦ closedBallJacobianDet_ne_zero_of_isClosedBallC1DiffeomorphOn h.1 hw
  have h0_pos : 0 < closedBallJacobianDet U 0 :=
    closedBallJacobianDet_eq_complexJacobian_of_mem_ball (mem_ball_self zero_lt_one) ▸
      isSensePreservingOn_iff_complexJacobian_pos.mp h.2 0 (mem_ball_self zero_lt_one)
  obtain ⟨w, hw, hw0⟩ := (convex_closedBall 0 1).isPreconnected.intermediate_value
    (sphere_subset_closedBall hz) (mem_closedBall_self zero_le_one)
    (continuousOn_closedBallJacobianDet hU_c1)
    ⟨(lt_of_le_of_ne (not_lt.mp hle) (hne (sphere_subset_closedBall hz))).le, h0_pos.le⟩
  exact hne hw hw0

private lemma closedBallJacobianDet_conj_comp {U : ℂ → ℂ} (hU_c1 : ContDiffOn ℝ 1 U cBall) {z : ℂ}
    (hz : z ∈ cBall) : closedBallJacobianDet (conj ∘ U) z = -closedBallJacobianDet U z := by
  have hUz := (hU_c1.differentiableOn one_ne_zero z hz).hasFDerivWithinAt
  have hconj : HasFDerivWithinAt (conj : ℂ → ℂ) (planarRealLinear 0 1) univ (U z) := by
    rw [show (conj : ℂ → ℂ) = ⇑(planarRealLinear 0 1) by ext w; simp]
    exact (planarRealLinear 0 1).hasFDerivAt.hasFDerivWithinAt
  rw [closedBallJacobianDet_apply,
    (hconj.comp z hUz (mapsTo_univ _ _)).fderivWithin (uniqueDiffOn_cBall z hz)]
  change LinearMap.det ((planarRealLinear 0 1).toLinearMap.comp
    (fderivWithin ℝ U cBall z).toLinearMap) = -closedBallJacobianDet U z
  rw [LinearMap.det_comp, det_planarRealLinear, closedBallJacobianDet_apply]; norm_num

private lemma det_pos_or_neg_sphere_of_ne_zero {U : ℂ → ℂ} (hU_c1 : ContDiffOn ℝ 1 U cBall)
    (hne : ∀ z ∈ uSph, closedBallJacobianDet U z ≠ 0) :
    (∀ z ∈ uSph, 0 < closedBallJacobianDet U z) ∨ (∀ z ∈ uSph, closedBallJacobianDet U z < 0) := by
  by_contra! h; obtain ⟨⟨z₁, hz₁, hle₁⟩, ⟨z₂, hz₂, hge₂⟩⟩ := h
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num
  obtain ⟨w, hw, hw0⟩ := (isConnected_sphere hrank (0 : ℂ) zero_le_one).isPreconnected
    |>.intermediate_value hz₁ hz₂
    ((continuousOn_closedBallJacobianDet hU_c1).mono sphere_subset_closedBall)
    ⟨(lt_of_le_of_ne hle₁ (hne z₁ hz₁)).le, (lt_of_le_of_ne hge₂ (hne z₂ hz₂).symm).le⟩
  exact hne w hw hw0

/-- **Unoriented closed-disk diffeomorphism dichotomy**. -/
theorem isClosedBallC1DiffeomorphOn_iff_det_pos_or_neg_sphere {U : ℂ → ℂ} {S : Set ℂ}
    (hS_open : IsOpen S) (hS_bdd : Bornology.IsBounded S)
    (hU_harm : HarmonicOnNhd U (Metric.ball (0 : ℂ) 1))
    (hU_c1 : ContDiffOn ℝ 1 U (Metric.closedBall (0 : ℂ) 1))
    (hU_bdry : Set.BijOn U (Metric.sphere (0 : ℂ) 1) (frontier S)) :
    IsClosedBallC1DiffeomorphOn U S ↔
      (∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < closedBallJacobianDet U z) ∨
        (∀ z ∈ Metric.sphere (0 : ℂ) 1, closedBallJacobianDet U z < 0) := by
  refine ⟨fun h ↦ det_pos_or_neg_sphere_of_ne_zero hU_c1 fun z hz ↦
    closedBallJacobianDet_ne_zero_of_isClosedBallC1DiffeomorphOn h
      (sphere_subset_closedBall hz), ?_⟩
  rintro (hpos | hneg)
  · exact
      (alessandrini_nesi_closedBall_diffeomorph hS_open hS_bdd hU_harm hU_c1 hU_bdry hpos).2.2.1.1
  · let S' : Set ℂ := conj '' S
    have hS'_open : IsOpen S' := conjCLE.toHomeomorph.isOpenMap S hS_open
    have hS'_bdd : Bornology.IsBounded S' :=
      (conjCLE : ℂ →L[ℝ] ℂ).lipschitzWith.isBounded_image hS_bdd
    have hV_harm : HarmonicOnNhd (conj ∘ U) oBall := by
      rw [show (conj ∘ U) = fun z ↦ planarRealLinear 0 1 (U z) by ext z; simp]
      exact harmonicOnNhd_planarRealLinear_comp 0 1 hU_harm
    have hV_bdry : Set.BijOn (conj ∘ U) uSph (frontier S') := by
      rw [show frontier S' = conj '' frontier S from (conjCLE.toHomeomorph.image_frontier S).symm]
      exact (starRingEnd ℂ).injective.injOn.bijOn_image.comp hU_bdry
    have hV_det : ∀ z ∈ uSph, 0 < closedBallJacobianDet (conj ∘ U) z := fun z hz ↦ by
      rw [closedBallJacobianDet_conj_comp hU_c1 (sphere_subset_closedBall hz)]; linarith [hneg z hz]
    have hV_diffeo := (alessandrini_nesi_closedBall_diffeomorph hS'_open hS'_bdd hV_harm
      (conjCLE.contDiff.comp_contDiffOn hU_c1) hV_bdry hV_det).2.2.1.1
    have hcl_S' : closure S' = conj '' closure S := (conjCLE.toHomeomorph.image_closure S).symm
    have hbij_U : Set.BijOn U cBall (closure S) := by
      have h1 := (starRingEnd ℂ).injective.injOn.bijOn_image.comp hV_diffeo.1
      rwa [hcl_S', ← image_comp, show (conj : ℂ → ℂ) ∘ conj = id from funext conj_conj, image_id,
        show (conj : ℂ → ℂ) ∘ (conj ∘ U) = U from funext fun z ↦ conj_conj (U z)] at h1
    refine ⟨hbij_U, hU_c1, (hV_diffeo.2.2.comp conjCLE.contDiff.contDiffOn
      fun w hw ↦ hcl_S' ▸ ⟨w, hw, rfl⟩).congr fun w hw ↦ ?_⟩
    have hcw : conj w ∈ closure S' := hcl_S' ▸ ⟨w, hw, rfl⟩
    exact (hbij_U.injOn (hV_diffeo.1.surjOn.mapsTo_invFunOn hcw)
      (hbij_U.surjOn.mapsTo_invFunOn hw)
      ((conjCLE.injective (hV_diffeo.1.invOn_invFunOn.2 hcw)).trans
        (hbij_U.invOn_invFunOn.2 hw).symm)).symm

/-- **Unoriented Alessandrini–Nesi equivalence**. -/
theorem isClosedBallC1DiffeomorphOn_iff_det_ne_zero_sphere {U : ℂ → ℂ} {S : Set ℂ}
    (hS_open : IsOpen S) (hS_bdd : Bornology.IsBounded S)
    (hU_harm : HarmonicOnNhd U (Metric.ball (0 : ℂ) 1))
    (hU_c1 : ContDiffOn ℝ 1 U (Metric.closedBall (0 : ℂ) 1))
    (hU_bdry : Set.BijOn U (Metric.sphere (0 : ℂ) 1) (frontier S)) :
    IsClosedBallC1DiffeomorphOn U S ↔
      ∀ z ∈ Metric.sphere (0 : ℂ) 1, closedBallJacobianDet U z ≠ 0 := by
  rw [isClosedBallC1DiffeomorphOn_iff_det_pos_or_neg_sphere hS_open hS_bdd hU_harm hU_c1 hU_bdry]
  exact ⟨fun h z hz ↦ h.elim (fun hp ↦ (hp z hz).ne') (fun hn ↦ (hn z hz).ne),
    det_pos_or_neg_sphere_of_ne_zero hU_c1⟩

/-- Closed-disk Jacobian determinant of `id : ℂ → ℂ` equals `1` on `Metric.closedBall (0 : ℂ) 1`. -/
theorem closedBallJacobianDet_id {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    closedBallJacobianDet id z = 1 := by
  rw [closedBallJacobianDet_apply, fderivWithin_id (uniqueDiffOn_cBall z hz),
    ContinuousLinearMap.coe_id, LinearMap.det_id]

/-- Positive witness: `id : ℂ → ℂ` is a sense-preserving `C^1` closed-disk harmonic diffeomorphism
onto `closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall (0 : ℂ) 1`. -/
theorem isSensePreservingClosedBallC1DiffeomorphOn_id :
    IsSensePreservingClosedBallC1DiffeomorphOn id (Metric.ball (0 : ℂ) 1) :=
  (isSensePreservingClosedBallC1DiffeomorphOn_iff_det_pos_sphere isOpen_ball isBounded_ball
    (fun _ _ ↦ analyticAt_id.harmonicAt) contDiffOn_id
    (frontier_ball (0 : ℂ) one_ne_zero ▸ bijOn_id _)).mpr fun _ hz ↦ by
    rw [closedBallJacobianDet_id (sphere_subset_closedBall hz)]; exact zero_lt_one

/-- Closed-disk Jacobian determinant of `conj : ℂ → ℂ` equals `-1` on `closedBall 0 1`. -/
theorem closedBallJacobianDet_conj {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    closedBallJacobianDet conj z = -1 := by
  change closedBallJacobianDet (conj ∘ id) z = -1
  rw [closedBallJacobianDet_conj_comp contDiffOn_id hz, closedBallJacobianDet_id hz]

/-- Sharpness witness: `conj : ℂ → ℂ` is an unoriented `C^1` closed-disk diffeomorphism on
`Metric.ball (0 : ℂ) 1` with boundary Jacobian determinant `-1`, and is not sense-preserving. -/
theorem isClosedBallC1DiffeomorphOn_conj_and_not_sensePreserving :
    IsClosedBallC1DiffeomorphOn conj (Metric.ball (0 : ℂ) 1) ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) 1, closedBallJacobianDet conj z = -1) ∧
      ¬ IsSensePreservingClosedBallC1DiffeomorphOn conj (Metric.ball (0 : ℂ) 1) := by
  have hbdry : Set.BijOn (conj : ℂ → ℂ) uSph (frontier oBall) := by
    rw [frontier_ball (0 : ℂ) one_ne_zero]; exact ⟨fun z hz ↦ by simpa using hz,
      conjCLE.injective.injOn, fun z hz ↦ ⟨conj z, by simpa using hz, conj_conj z⟩⟩
  have hharm : HarmonicOnNhd (conj : ℂ → ℂ) oBall := by
    rw [show (conj : ℂ → ℂ) = fun z ↦ planarRealLinear 0 1 (id z) by ext z; simp]
    exact harmonicOnNhd_planarRealLinear_comp 0 1 fun _ _ ↦ analyticAt_id.harmonicAt
  refine ⟨(isClosedBallC1DiffeomorphOn_iff_det_ne_zero_sphere isOpen_ball isBounded_ball hharm
    conjCLE.contDiff.contDiffOn hbdry).mpr fun _ hz ↦ by
      rw [closedBallJacobianDet_conj (sphere_subset_closedBall hz)]; norm_num,
    fun _ hz ↦ closedBallJacobianDet_conj (sphere_subset_closedBall hz),
    fun hsp ↦ not_isSensePreservingOn_conj (nonempty_ball.mpr zero_lt_one) hsp.2⟩
end
end Complex
