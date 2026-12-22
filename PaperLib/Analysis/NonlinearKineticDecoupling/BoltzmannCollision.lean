module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Boltzmann Collision Geometry, Symmetrization, and Renormalized Kinetic Formulation

Elastic two-particle collision geometry on $\mathbb{R}^d \times \mathbb{R}^d$, angularly
integrable mild-growth Boltzmann collision kernels, gain and loss operators, DiPerna–Lions
admissible renormalizers, global Maxwellian equilibria, Darrozès–Guiraud four-fold weak
collisional symmetrization, conservation of mass, momentum, and kinetic energy, and Boltzmann's
$H$-theorem entropy production inequality.

## Main declarations

- Geometry: `MeasureTheory.puncturedUnitBall`, `MeasureTheory.sphereSurfaceMeasure`,
  `MeasureTheory.elasticPostVel`, `MeasureTheory.elasticPostVelStar`,
  `MeasureTheory.elasticCollisionLinearMap`, `MeasureTheory.elasticCollisionEquiv`,
  `MeasureTheory.measurePreserving_elasticCollisionEquiv`,
  `MeasureTheory.integral_elasticPostVel_eq`.
- Kernels & operators: `MeasureTheory.boltzmannAngularIntegral`,
  `MeasureTheory.IsBoltzmannCollisionKernel`, `MeasureTheory.constBoltzmannKernel`,
  `MeasureTheory.boltzmannGainInnerIntegrand`, `MeasureTheory.boltzmannGainOp`,
  `MeasureTheory.boltzmannLossInnerIntegrand`, `MeasureTheory.boltzmannLossOp`,
  `MeasureTheory.boltzmannCollisionOp`.
- Renormalizers & Maxwellians: `MeasureTheory.dipernaLionsCutoff`,
  `MeasureTheory.IsAdmissibleRenormalizer`,
  `MeasureTheory.isAdmissibleRenormalizer_dipernaLionsCutoff`,
  `MeasureTheory.globalMaxwellian`, `MeasureTheory.standardMaxwellian`,
  `MeasureTheory.integrable_standardMaxwellian`,
  `MeasureTheory.boltzmannCollisionOp_globalMaxwellian`.
- Entropy & symmetrization: `MeasureTheory.phaseBoltzmannHFunctional`,
  `MeasureTheory.boltzmannInitialBound`, `MeasureTheory.boltzmannEntropyDissipation`,
  `MeasureTheory.phaseBoltzmannEntropyDissipation`,
  `MeasureTheory.boltzmannEntropyDissipation_nonneg`,
  `MeasureTheory.boltzmannEntropyDissipation_eq_zero_iff`, `MeasureTheory.boltzmannGainIntegrand`,
  `MeasureTheory.boltzmannLossIntegrand`, `MeasureTheory.boltzmannSymIntegrand`,
  `MeasureTheory.integral_boltzmannCollisionOp_mul_eq`,
  `MeasureTheory.integral_boltzmannCollisionOp_mul_const`,
  `MeasureTheory.integral_boltzmannCollisionOp_mul_coord`,
  `MeasureTheory.integral_boltzmannCollisionOp_mul_norm_sq`,
  `MeasureTheory.neg_integral_boltzmannCollisionOp_mul_log_eq`,
  `MeasureTheory.integral_boltzmannCollisionOp_mul_log_nonpos`,
  `MeasureTheory.integral_boltzmannCollisionOp_schwartz_mul_eq`,
  `MeasureTheory.integral_boltzmannCollisionOp_schwartz_mul_const`,
  `MeasureTheory.integral_boltzmannCollisionOp_schwartz_mul_coord`,
  `MeasureTheory.integral_boltzmannCollisionOp_schwartz_mul_norm_sq`,
  `MeasureTheory.integral_boltzmannCollisionOp_schwartz_mul_log_nonpos`.

## Source correspondence

- (with
 ): `MeasureTheory.puncturedUnitBall`,
  `MeasureTheory.sphereSurfaceMeasure`, `MeasureTheory.elasticPostVel`,
  `MeasureTheory.elasticPostVelStar`, `MeasureTheory.elasticCollisionLinearMap`,
  `MeasureTheory.elasticCollisionEquiv`, `MeasureTheory.boltzmannAngularIntegral`,
  `MeasureTheory.IsBoltzmannCollisionKernel`, `MeasureTheory.constBoltzmannKernel`,
  `MeasureTheory.boltzmannGainInnerIntegrand`, `MeasureTheory.boltzmannGainOp`,
  `MeasureTheory.boltzmannLossInnerIntegrand`, `MeasureTheory.boltzmannLossOp`,
  `MeasureTheory.boltzmannCollisionOp`, `MeasureTheory.dipernaLionsCutoff`,
  `MeasureTheory.IsAdmissibleRenormalizer`.
- (with ):
  `MeasureTheory.integral_boltzmannCollisionOp_mul_eq`, `_mul_const`, `_mul_coord`, `_mul_norm_sq`,
  `MeasureTheory.neg_integral_boltzmannCollisionOp_mul_log_eq`, `_mul_log_nonpos`,
  `MeasureTheory.integral_boltzmannCollisionOp_schwartz_mul_eq`, `_schwartz_mul_const`,
  `_schwartz_mul_coord`, `_schwartz_mul_norm_sq`, `_schwartz_mul_log_nonpos`,
  `MeasureTheory.boltzmannEntropyDissipation_nonneg`,
  `MeasureTheory.boltzmannEntropyDissipation_eq_zero_iff`.

## References

* Thomas Borsoni, Marzia Bisi, Maria Groppi, *A general framework for the kinetic modeling of
  polyatomic gases*, arXiv:2107.11432 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Real
open scoped ENNReal RealInnerProductSpace

namespace MeasureTheory

/-! ### Section 1: Unit-Sphere Surface Measure and Elastic Collision Geometry -/

section ElasticCollisionGeometry

/-- Punctured open unit ball $B(0, 1) \setminus \{0\} \subset \mathbb{R}^d$. -/
noncomputable def puncturedUnitBall (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.ball 0 1 \ {0}

/-- Unfolding identity for `puncturedUnitBall`. -/
theorem puncturedUnitBall_def (d : ℕ) : puncturedUnitBall d = Metric.ball 0 1 \ {0} := rfl

@[simp, grind =]
lemma mem_puncturedUnitBall {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ puncturedUnitBall d ↔ ‖x‖ < 1 ∧ x ≠ 0 := by
  simp [puncturedUnitBall, Metric.mem_ball]

private lemma measurable_radialProj {d : ℕ} :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖⁻¹ • x) :=
  continuous_norm.measurable.inv.smul measurable_id

/-- Canonical unnormalized surface measure $d\omega$ on the unit sphere
$\mathbb{S}^{d-1} \subset \mathbb{R}^d$, realized via polar disintegration
$d \cdot \pi_*(\mathrm{vol}|_{B(0, 1) \setminus \{0\}})$ under $\pi(x) = x / \lVert x \rVert$. -/
noncomputable def sphereSurfaceMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ENNReal.ofReal (d : ℝ) •
    ((volume.restrict (puncturedUnitBall d)).map (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖⁻¹ • x))

/-- Unfolding identity for `sphereSurfaceMeasure`. -/
theorem sphereSurfaceMeasure_def (d : ℕ) :
    sphereSurfaceMeasure d = ENNReal.ofReal (d : ℝ) •
      ((volume.restrict (puncturedUnitBall d)).map
        (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖⁻¹ • x)) := rfl

/-- For every dimension $d \in \mathbb{N}$, `sphereSurfaceMeasure d` is a finite Borel measure. -/
instance instIsFiniteMeasureSphereSurfaceMeasure (d : ℕ) :
    IsFiniteMeasure (sphereSurfaceMeasure d) := by
  refine ⟨?_⟩
  simp only [sphereSurfaceMeasure, smul_apply, smul_eq_mul,
    Measure.map_apply measurable_radialProj MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_ball_lt_top)

/-- `sphereSurfaceMeasure d` is concentrated on the unit sphere $\lVert \omega \rVert = 1$. -/
lemma ae_norm_eq_one_sphereSurfaceMeasure {d : ℕ} :
    ∀ᵐ ω ∂sphereSurfaceMeasure d, ‖ω‖ = 1 := by
  rw [ae_iff]
  refine measure_mono_null (t := (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ)
    (fun ω hω ↦ by simpa [Metric.mem_sphere] using hω) ?_
  simp only [sphereSurfaceMeasure, smul_apply, smul_eq_mul, mul_eq_zero]; right
  rw [Measure.map_apply measurable_radialProj Metric.isClosed_sphere.isOpen_compl.measurableSet,
    puncturedUnitBall, Measure.restrict_apply'
      (Metric.isOpen_ball.sdiff isClosed_singleton).measurableSet]
  convert measure_empty (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Metric.mem_sphere,
    dist_zero_right, Set.mem_sdiff, Metric.mem_ball, Set.mem_singleton_iff,
    Set.mem_empty_iff_false, iff_false, not_and, not_not]
  intro hnorm _; by_contra hx0
  exact hnorm (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)])

/-- In every positive dimension $d > 0$, `sphereSurfaceMeasure d` has strictly positive mass. -/
lemma sphereSurfaceMeasure_univ_pos {d : ℕ} (hd : 0 < d) :
    0 < sphereSurfaceMeasure d Set.univ := by
  simp only [sphereSurfaceMeasure, smul_apply, smul_eq_mul,
    Measure.map_apply measurable_radialProj MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply_univ]
  have hpos : 0 < volume (puncturedUnitBall d) := by
    have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    rw [puncturedUnitBall, measure_sdiff_null (measure_singleton 0)]
    exact Metric.measure_ball_pos volume 0 zero_lt_one
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Nat.cast_pos.mpr hd)).ne' hpos.ne'

variable {d : ℕ}

/-- First elastic post-collisional velocity
$v' = v - \langle v - v_*, \omega \rangle \omega \in \mathbb{R}^d$ in $\omega$-representation. -/
noncomputable def elasticPostVel (v vStar ω : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  v - inner ℝ (v - vStar) ω • ω

@[simp, grind =]
lemma elasticPostVel_apply (v vStar ω : EuclideanSpace ℝ (Fin d)) :
    elasticPostVel v vStar ω = v - inner ℝ (v - vStar) ω • ω := rfl

/-- Second elastic post-collisional velocity
$v_*' = v_* + \langle v - v_*, \omega \rangle \omega \in \mathbb{R}^d$ in
$\omega$-representation. -/
noncomputable def elasticPostVelStar (v vStar ω : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  vStar + inner ℝ (v - vStar) ω • ω

@[simp, grind =]
lemma elasticPostVelStar_apply (v vStar ω : EuclideanSpace ℝ (Fin d)) :
    elasticPostVelStar v vStar ω = vStar + inner ℝ (v - vStar) ω • ω := rfl

/-- Conservation of total momentum $v' + v_*' = v + v_*$ in an elastic collision. -/
lemma elasticPostVel_add_elasticPostVelStar (v vStar ω : EuclideanSpace ℝ (Fin d)) :
    elasticPostVel v vStar ω + elasticPostVelStar v vStar ω = v + vStar := by
  simp only [elasticPostVel, elasticPostVelStar]; abel

/-- Swapping pre-collisional velocities turns $v'$ into $v_*'$. -/
lemma elasticPostVel_swap (v vStar ω : EuclideanSpace ℝ (Fin d)) :
    elasticPostVel vStar v ω = elasticPostVelStar v vStar ω := by
  simp only [elasticPostVel, elasticPostVelStar]
  rw [← neg_sub v vStar, inner_neg_left, neg_smul, sub_neg_eq_add]

/-- Swapping pre-collisional velocities turns $v_*'$ into $v'$. -/
lemma elasticPostVelStar_swap (v vStar ω : EuclideanSpace ℝ (Fin d)) :
    elasticPostVelStar vStar v ω = elasticPostVel v vStar ω := by
  simp only [elasticPostVel, elasticPostVelStar]
  rw [← neg_sub v vStar, inner_neg_left, neg_smul, ← sub_eq_add_neg]

/-- Reflection of $\langle v - v_*, \omega \rangle$ under collision for unit $\omega$. -/
lemma inner_elasticPostVel_sub_eq_neg (v vStar : EuclideanSpace ℝ (Fin d))
    {ω : EuclideanSpace ℝ (Fin d)} (hω : ‖ω‖ = 1) :
    inner ℝ (elasticPostVel v vStar ω - elasticPostVelStar v vStar ω) ω =
      -inner ℝ (v - vStar) ω := by
  have hsub : elasticPostVel v vStar ω - elasticPostVelStar v vStar ω =
      (v - vStar) - (2 * inner ℝ (v - vStar) ω) • ω := by
    simp only [elasticPostVel, elasticPostVelStar, two_mul, add_smul]; abel
  rw [hsub, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hω]
  simp only [conj_trivial, one_pow, mul_one]; ring

/-- Preservation of relative speed $\lVert v' - v_*' \rVert = \lVert v - v_* \rVert$. -/
lemma norm_elasticPostVel_sub_eq (v vStar : EuclideanSpace ℝ (Fin d))
    {ω : EuclideanSpace ℝ (Fin d)} (hω : ‖ω‖ = 1) :
    ‖elasticPostVel v vStar ω - elasticPostVelStar v vStar ω‖ = ‖v - vStar‖ := by
  have hsub : elasticPostVel v vStar ω - elasticPostVelStar v vStar ω =
      (v - vStar) - (2 * inner ℝ (v - vStar) ω) • ω := by
    simp only [elasticPostVel, elasticPostVelStar, two_mul, add_smul]; abel
  have hsq : ‖elasticPostVel v vStar ω - elasticPostVelStar v vStar ω‖ ^ 2 = ‖v - vStar‖ ^ 2 := by
    rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hω, mul_one, sq_abs, inner_smul_right]
    ring
  nlinarith [norm_nonneg (elasticPostVel v vStar ω - elasticPostVelStar v vStar ω),
    norm_nonneg (v - vStar)]

/-- Conservation of total kinetic energy $\lVert v' \rVert^2 + \lVert v_*' \rVert^2 =
\lVert v \rVert^2 + \lVert v_* \rVert^2$ for every unit deflection vector $\omega$. -/
lemma norm_sq_elasticPostVel_add_norm_sq (v vStar : EuclideanSpace ℝ (Fin d))
    {ω : EuclideanSpace ℝ (Fin d)} (hω : ‖ω‖ = 1) :
    ‖elasticPostVel v vStar ω‖ ^ 2 + ‖elasticPostVelStar v vStar ω‖ ^ 2 =
      ‖v‖ ^ 2 + ‖vStar‖ ^ 2 := by
  have hpara : ∀ x y : EuclideanSpace ℝ (Fin d),
      2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) = ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 := fun x y ↦ by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  have h1 := hpara (elasticPostVel v vStar ω) (elasticPostVelStar v vStar ω)
  rw [elasticPostVel_add_elasticPostVelStar, norm_elasticPostVel_sub_eq v vStar hω] at h1
  linarith [hpara v vStar]

/-- Involutivity of the first elastic post-collisional velocity for unit $\omega$. -/
lemma elasticPostVel_involutive (v vStar : EuclideanSpace ℝ (Fin d))
    {ω : EuclideanSpace ℝ (Fin d)} (hω : ‖ω‖ = 1) :
    elasticPostVel (elasticPostVel v vStar ω) (elasticPostVelStar v vStar ω) ω = v := by
  conv_lhs => rw [elasticPostVel_apply]
  rw [inner_elasticPostVel_sub_eq_neg v vStar hω, neg_smul, elasticPostVel_apply]; abel

/-- Involutivity of the second elastic post-collisional velocity for unit $\omega$. -/
lemma elasticPostVelStar_involutive (v vStar : EuclideanSpace ℝ (Fin d))
    {ω : EuclideanSpace ℝ (Fin d)} (hω : ‖ω‖ = 1) :
    elasticPostVelStar (elasticPostVel v vStar ω) (elasticPostVelStar v vStar ω) ω = vStar := by
  conv_lhs => rw [elasticPostVelStar_apply]
  rw [inner_elasticPostVel_sub_eq_neg v vStar hω, neg_smul, elasticPostVelStar_apply]; abel

/-- Two-particle $\mathbb{R}$-linear elastic collision map
$T_\omega(v, v_*) = (v', v_*')$ on $\mathbb{R}^d \times \mathbb{R}^d$. -/
noncomputable def elasticCollisionLinearMap (ω : EuclideanSpace ℝ (Fin d)) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) where
  toFun p := (elasticPostVel p.1 p.2 ω, elasticPostVelStar p.1 p.2 ω)
  map_add' p q := Prod.ext
    (by simp only [elasticPostVel_apply, Prod.fst_add, Prod.snd_add]
        rw [add_sub_add_comm, inner_add_left, add_smul]; abel)
    (by simp only [elasticPostVelStar_apply, Prod.fst_add, Prod.snd_add]
        rw [add_sub_add_comm, inner_add_left, add_smul]; abel)
  map_smul' c p := Prod.ext
    (by simp only [elasticPostVel_apply, RingHom.id_apply, Prod.smul_fst, Prod.smul_snd]
        rw [← smul_sub, inner_smul_left, conj_trivial, mul_smul, smul_sub])
    (by simp only [elasticPostVelStar_apply, RingHom.id_apply, Prod.smul_fst, Prod.smul_snd]
        rw [← smul_sub, inner_smul_left, conj_trivial, mul_smul, smul_add])

@[simp, grind =]
lemma elasticCollisionLinearMap_apply (ω : EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    elasticCollisionLinearMap ω p = (elasticPostVel p.1 p.2 ω, elasticPostVelStar p.1 p.2 ω) := rfl

/-- Involutive continuous $\mathbb{R}$-linear equivalence
$T_\omega : \mathbb{R}^d \times \mathbb{R}^d \simeq_L \mathbb{R}^d \times \mathbb{R}^d$ sending
$(v, v_*)$ to $(v', v_*')$ for unit vector $\omega \in \mathbb{S}^{d-1}$. -/
noncomputable def elasticCollisionEquiv (ω : EuclideanSpace ℝ (Fin d)) (hω : ‖ω‖ = 1) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  (LinearEquiv.ofInvolutive (elasticCollisionLinearMap ω) fun p ↦
    Prod.ext (elasticPostVel_involutive p.1 p.2 hω)
      (elasticPostVelStar_involutive p.1 p.2 hω)).toContinuousLinearEquiv

@[simp, grind =]
lemma elasticCollisionEquiv_apply (ω : EuclideanSpace ℝ (Fin d)) (hω : ‖ω‖ = 1)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    elasticCollisionEquiv ω hω p = (elasticPostVel p.1 p.2 ω, elasticPostVelStar p.1 p.2 ω) := rfl

@[simp, grind =]
lemma elasticCollisionEquiv_symm_apply (ω : EuclideanSpace ℝ (Fin d)) (hω : ‖ω‖ = 1)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (elasticCollisionEquiv ω hω).symm p =
      (elasticPostVel p.1 p.2 ω, elasticPostVelStar p.1 p.2 ω) := rfl

/-- For every unit deflection vector $\omega \in \mathbb{S}^{d-1}$, the involutive elastic
collision map $T_\omega$ preserves Lebesgue measure on $\mathbb{R}^d \times \mathbb{R}^d$. -/
theorem measurePreserving_elasticCollisionEquiv (ω : EuclideanSpace ℝ (Fin d)) (hω : ‖ω‖ = 1) :
    MeasurePreserving (elasticCollisionEquiv ω hω) volume volume := by
  let f := LinearEquiv.ofInvolutive (elasticCollisionLinearMap ω) fun p ↦
    Prod.ext (elasticPostVel_involutive p.1 p.2 hω) (elasticPostVelStar_involutive p.1 p.2 hω)
  have : (volume : Measure (EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
  have hinv : ∀ p, f (f p) = p := fun p ↦
    Prod.ext (elasticPostVel_involutive p.1 p.2 hω) (elasticPostVelStar_involutive p.1 p.2 hω)
  have hdet_sq : LinearMap.det f.toLinearMap * LinearMap.det f.toLinearMap = 1 := by
    rw [← LinearMap.det_comp, show f.toLinearMap.comp f.toLinearMap = LinearMap.id from
      LinearMap.ext hinv, LinearMap.det_id]
  have habs : |LinearMap.det f.toLinearMap| = 1 := by
    nlinarith [abs_nonneg (LinearMap.det f.toLinearMap),
      show |LinearMap.det f.toLinearMap| * |LinearMap.det f.toLinearMap| = 1 by
        rw [← abs_mul, hdet_sq, abs_one]]
  have hsymm : f.symm = f := LinearEquiv.ext fun p ↦ f.symm_apply_eq.mpr (hinv p).symm
  have hmeas : Measurable (elasticCollisionEquiv ω hω) :=
    (elasticCollisionEquiv ω hω).continuous.measurable
  refine ⟨hmeas, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hmeas hs, show ⇑(elasticCollisionEquiv ω hω) = ⇑f from rfl,
    Measure.addHaar_preimage_linearEquiv volume f, hsymm, habs, ENNReal.ofReal_one, one_mul]

/-- Change of variables under the involutive elastic collision map $(v, v_*) \mapsto (v', v_*')$
for any Bochner integral on $\mathbb{R}^d \times \mathbb{R}^d$. -/
theorem integral_elasticPostVel_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ω : EuclideanSpace ℝ (Fin d)} (hω : ‖ω‖ = 1)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → E) :
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        F (elasticPostVel p.1 p.2 ω) (elasticPostVelStar p.1 p.2 ω)) =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), F p.1 p.2 := by
  simpa [Function.comp_def] using (measurePreserving_elasticCollisionEquiv ω hω).integral_comp
    (elasticCollisionEquiv ω hω).toHomeomorph.measurableEmbedding
    (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ F p.1 p.2)

end ElasticCollisionGeometry

/-! ### Section 2: Boltzmann Collision Kernels and Gain/Loss Operators -/

section BoltzmannOperators

/-- Angular collision cross-section $A(z) = \int_{\mathbb{S}^{d-1}} B(z, \omega) \, d\omega$
integrated over `sphereSurfaceMeasure`. -/
noncomputable def boltzmannAngularIntegral {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ω, B z ω ∂sphereSurfaceMeasure d

@[simp, grind =]
lemma boltzmannAngularIntegral_apply {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    boltzmannAngularIntegral B z = ∫ ω, B z ω ∂sphereSurfaceMeasure d := rfl

/-- An angularly integrable mild-growth Boltzmann collision kernel
$B : \mathbb{R}^d \times \mathbb{R}^d \to [0, \infty)$ is jointly measurable, pointwise
non-negative, invariant on $\mathbb{R}^d \times \mathbb{S}^{d-1}$ under transformations preserving
$\lVert z \rVert$ and $\lvert \langle z, \omega \rangle \rvert$, has locally integrable angular
cross-section $A(z)$, and satisfies the DiPerna–Lions subquadratic local-average decay
$\lim_{\lVert z \rVert \to \infty} (1 + \lVert z \rVert^2)^{-1} \int_{\overline{B}(z, R)} A(w) \,
dw = 0$ for every $R > 0$. -/
def IsBoltzmannCollisionKernel {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Measurable (Function.uncurry B) ∧
    (∀ z ω, 0 ≤ B z ω) ∧
    (∀ z₁ z₂ ω₁ ω₂, ‖ω₁‖ = 1 → ‖ω₂‖ = 1 → ‖z₁‖ = ‖z₂‖ →
      |inner ℝ z₁ ω₁| = |inner ℝ z₂ ω₂| → B z₁ ω₁ = B z₂ ω₂) ∧
    (∀ᵐ z ∂volume, Integrable (B z) (sphereSurfaceMeasure d)) ∧
    LocallyIntegrable (boltzmannAngularIntegral B) volume ∧
    ∀ R : ℝ, 0 < R →
      Filter.Tendsto
        (fun z : EuclideanSpace ℝ (Fin d) ↦
          (1 + ‖z‖ ^ 2)⁻¹ * ∫ w in Metric.closedBall z R, boltzmannAngularIntegral B w)
        (Bornology.cobounded (EuclideanSpace ℝ (Fin d))) (nhds 0)

section KernelProps

variable {d : ℕ} {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

@[simp, grind =]
lemma isBoltzmannCollisionKernel_iff :
    IsBoltzmannCollisionKernel B ↔
      Measurable (Function.uncurry B) ∧
        (∀ z ω, 0 ≤ B z ω) ∧
        (∀ z₁ z₂ ω₁ ω₂, ‖ω₁‖ = 1 → ‖ω₂‖ = 1 → ‖z₁‖ = ‖z₂‖ →
          |inner ℝ z₁ ω₁| = |inner ℝ z₂ ω₂| → B z₁ ω₁ = B z₂ ω₂) ∧
        (∀ᵐ z ∂volume, Integrable (B z) (sphereSurfaceMeasure d)) ∧
        LocallyIntegrable (boltzmannAngularIntegral B) volume ∧
        ∀ R : ℝ, 0 < R →
          Filter.Tendsto
            (fun z : EuclideanSpace ℝ (Fin d) ↦
              (1 + ‖z‖ ^ 2)⁻¹ * ∫ w in Metric.closedBall z R, boltzmannAngularIntegral B w)
            (Bornology.cobounded (EuclideanSpace ℝ (Fin d))) (nhds 0) := Iff.rfl

/-- A Boltzmann collision kernel is jointly Borel measurable. -/
lemma IsBoltzmannCollisionKernel.measurable (hB : IsBoltzmannCollisionKernel B) :
    Measurable (Function.uncurry B) := hB.1

/-- A Boltzmann collision kernel is pointwise non-negative. -/
lemma IsBoltzmannCollisionKernel.nonneg :
    IsBoltzmannCollisionKernel B → ∀ z ω : EuclideanSpace ℝ (Fin d), 0 ≤ B z ω
  | ⟨_, h, _⟩ => h

/-- A Boltzmann collision kernel depends on $(z, \omega) \in \mathbb{R}^d \times \mathbb{S}^{d-1}$
only through $\lVert z \rVert$ and $\lvert \langle z, \omega \rangle \rvert$. -/
lemma IsBoltzmannCollisionKernel.apply_eq_of_norm_eq :
    IsBoltzmannCollisionKernel B → ∀ z₁ z₂ ω₁ ω₂ : EuclideanSpace ℝ (Fin d),
      ‖ω₁‖ = 1 → ‖ω₂‖ = 1 → ‖z₁‖ = ‖z₂‖ → |inner ℝ z₁ ω₁| = |inner ℝ z₂ ω₂| →
        B z₁ ω₁ = B z₂ ω₂
  | ⟨_, _, h, _⟩ => h

/-- A Boltzmann collision kernel is integrable over $\mathbb{S}^{d-1}$ for almost every $z$. -/
lemma IsBoltzmannCollisionKernel.ae_integrable :
    IsBoltzmannCollisionKernel B → ∀ᵐ z ∂volume, Integrable (B z) (sphereSurfaceMeasure d)
  | ⟨_, _, _, h, _⟩ => h

/-- The angular cross-section of a Boltzmann collision kernel is locally integrable. -/
lemma IsBoltzmannCollisionKernel.locallyIntegrable_angularIntegral :
    IsBoltzmannCollisionKernel B → LocallyIntegrable (boltzmannAngularIntegral B) volume
  | ⟨_, _, _, _, h, _⟩ => h

/-- Subquadratic local-average decay at infinity of the angular cross-section $A(z)$. -/
lemma IsBoltzmannCollisionKernel.tendsto_angularIntegral_cobounded :
    IsBoltzmannCollisionKernel B → ∀ R : ℝ, 0 < R →
      Filter.Tendsto (fun z : EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖z‖ ^ 2)⁻¹ * ∫ w in Metric.closedBall z R, boltzmannAngularIntegral B w)
      (Bornology.cobounded (EuclideanSpace ℝ (Fin d))) (nhds 0)
  | ⟨_, _, _, _, _, h⟩ => h

/-- Evenness $B(-z, \omega) = B(z, \omega)$ of a collision kernel for unit $\omega$. -/
lemma IsBoltzmannCollisionKernel.neg_left (hB : IsBoltzmannCollisionKernel B)
    (z : EuclideanSpace ℝ (Fin d)) {ω : EuclideanSpace ℝ (Fin d)} (hω : ‖ω‖ = 1) :
    B (-z) ω = B z ω :=
  hB.apply_eq_of_norm_eq (-z) z ω ω hω hω (norm_neg z) (by rw [inner_neg_left, abs_neg])

/-- Evenness $B(z, -\omega) = B(z, \omega)$ of a collision kernel for unit $\omega$. -/
lemma IsBoltzmannCollisionKernel.neg_right (hB : IsBoltzmannCollisionKernel B)
    (z : EuclideanSpace ℝ (Fin d)) {ω : EuclideanSpace ℝ (Fin d)} (hω : ‖ω‖ = 1) :
    B z (-ω) = B z ω :=
  hB.apply_eq_of_norm_eq z z (-ω) ω ((norm_neg ω).trans hω) hω rfl
    (by rw [inner_neg_right, abs_neg])

/-- Collisional invariance $B(v' - v_*', \omega) = B(v - v_*, \omega)$ for unit $\omega$. -/
lemma IsBoltzmannCollisionKernel.elasticPostVel_sub (hB : IsBoltzmannCollisionKernel B)
    (v vStar : EuclideanSpace ℝ (Fin d)) {ω : EuclideanSpace ℝ (Fin d)} (hω : ‖ω‖ = 1) :
    B (elasticPostVel v vStar ω - elasticPostVelStar v vStar ω) ω = B (v - vStar) ω :=
  hB.apply_eq_of_norm_eq _ _ ω ω hω hω (norm_elasticPostVel_sub_eq v vStar hω)
    (by rw [inner_elasticPostVel_sub_eq_neg v vStar hω, abs_neg])

/-- Non-negativity of the angular cross-section $A(z) \ge 0$ of a collision kernel. -/
lemma IsBoltzmannCollisionKernel.angularIntegral_nonneg (hB : IsBoltzmannCollisionKernel B)
    (z : EuclideanSpace ℝ (Fin d)) : 0 ≤ boltzmannAngularIntegral B z :=
  integral_nonneg fun ω ↦ hB.nonneg z ω

end KernelProps

/-- Constant Maxwell-molecules collision kernel $B(z, \omega) = 1$. -/
def constBoltzmannKernel (d : ℕ) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
  fun _ _ ↦ 1

@[simp, grind =]
lemma constBoltzmannKernel_apply (d : ℕ) (z ω : EuclideanSpace ℝ (Fin d)) :
    constBoltzmannKernel d z ω = 1 := rfl

/-- The constant Maxwell-molecules kernel $B \equiv 1$ satisfies `IsBoltzmannCollisionKernel`. -/
theorem isBoltzmannCollisionKernel_constBoltzmannKernel (d : ℕ) :
    IsBoltzmannCollisionKernel (constBoltzmannKernel d) := by
  have hA : boltzmannAngularIntegral (constBoltzmannKernel d) =
      fun _ ↦ (sphereSurfaceMeasure d).real Set.univ := by
    ext z; simp [boltzmannAngularIntegral, constBoltzmannKernel]
  refine ⟨measurable_const, fun _ _ ↦ zero_le_one, fun _ _ _ _ _ _ _ _ ↦ rfl,
    Filter.Eventually.of_forall fun _ ↦ integrable_const 1,
    by rw [hA]; exact locallyIntegrable_const _, fun R _ ↦ ?_⟩
  have hconst : ∀ z : EuclideanSpace ℝ (Fin d),
      (∫ w in Metric.closedBall z R, boltzmannAngularIntegral (constBoltzmannKernel d) w) =
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) *
          (sphereSurfaceMeasure d).real Set.univ := fun z ↦ by
    rw [hA, integral_const, smul_eq_mul]; congr 1
    have hpre : Metric.closedBall z R =
        (fun w ↦ w + (-z)) ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
      ext w; simp [Metric.mem_closedBall, dist_eq_norm, sub_eq_add_neg]
    simp only [Measure.real, Measure.restrict_apply_univ, hpre, measure_preimage_add_right]
  simp_rw [hconst]
  simpa using (tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_left _ 1
    ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      tendsto_norm_cobounded_atTop))).mul_const _

/-- Non-vacuity witness: there exists a nontrivial Boltzmann collision kernel on $\mathbb{R}^3$. -/
theorem exists_isBoltzmannCollisionKernel :
    ∃ B : {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ //
        boltzmannAngularIntegral B 0 ≠ 0},
      IsBoltzmannCollisionKernel B.val := by
  refine ⟨⟨constBoltzmannKernel 3, ?_⟩, isBoltzmannCollisionKernel_constBoltzmannKernel 3⟩
  simp only [boltzmannAngularIntegral_apply, constBoltzmannKernel_apply, integral_const,
    smul_eq_mul, mul_one, Measure.real_def]
  exact (ENNReal.toReal_pos (sphereSurfaceMeasure_univ_pos (by norm_num : 0 < 3)).ne'
    (measure_ne_top _ _)).ne'

/-- Non-tautology witness: the constant negative kernel fails `IsBoltzmannCollisionKernel`. -/
theorem exists_not_isBoltzmannCollisionKernel :
    ∃ B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ,
      ¬ IsBoltzmannCollisionKernel B :=
  ⟨fun _ _ ↦ -1, fun h ↦ by linarith [h.nonneg 0 0]⟩

section OperatorDefs

variable {d : ℕ} (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  (f : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d))

/-- Pointwise inner gain integrand $(v_*, \omega) \mapsto B(v - v_*, \omega) f(v') f(v_*')$. -/
noncomputable def boltzmannGainInnerIntegrand
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  B (v - p.1) p.2 * f (elasticPostVel v p.1 p.2) * f (elasticPostVelStar v p.1 p.2)

@[simp, grind =]
lemma boltzmannGainInnerIntegrand_apply
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    boltzmannGainInnerIntegrand B f v p =
      B (v - p.1) p.2 * f (elasticPostVel v p.1 p.2) * f (elasticPostVelStar v p.1 p.2) := rfl

/-- Boltzmann collisional gain operator
$Q^+(f, f)(v) = \int_{\mathbb{R}^d} \int_{\mathbb{S}^{d-1}} B(v - v_*, \omega) f(v') f(v_*') \,
d\omega \, dv_*$. -/
noncomputable def boltzmannGainOp : ℝ :=
  ∫ vStar, ∫ ω, B (v - vStar) ω * f (elasticPostVel v vStar ω) *
    f (elasticPostVelStar v vStar ω) ∂sphereSurfaceMeasure d

@[simp, grind =]
lemma boltzmannGainOp_apply :
    boltzmannGainOp B f v =
      ∫ vStar, ∫ ω, B (v - vStar) ω * f (elasticPostVel v vStar ω) *
        f (elasticPostVelStar v vStar ω) ∂sphereSurfaceMeasure d := rfl

/-- Pointwise inner loss integrand $v_* \mapsto A(v - v_*) f(v_*)$. -/
noncomputable def boltzmannLossInnerIntegrand (vStar : EuclideanSpace ℝ (Fin d)) : ℝ :=
  boltzmannAngularIntegral B (v - vStar) * f vStar

@[simp, grind =]
lemma boltzmannLossInnerIntegrand_apply (vStar : EuclideanSpace ℝ (Fin d)) :
    boltzmannLossInnerIntegrand B f v vStar =
      boltzmannAngularIntegral B (v - vStar) * f vStar := rfl

/-- Boltzmann collisional loss operator
$Q^-(f, f)(v) = f(v) \int_{\mathbb{R}^d} A(v - v_*) f(v_*) \, dv_*$. -/
noncomputable def boltzmannLossOp : ℝ :=
  f v * ∫ vStar, boltzmannAngularIntegral B (v - vStar) * f vStar

@[simp, grind =]
lemma boltzmannLossOp_apply :
    boltzmannLossOp B f v =
      f v * ∫ vStar, boltzmannAngularIntegral B (v - vStar) * f vStar := rfl

/-- Full nonlinear Boltzmann collision operator $Q(f, f)(v) = Q^+(f, f)(v) - Q^-(f, f)(v)$. -/
noncomputable def boltzmannCollisionOp : ℝ := boltzmannGainOp B f v - boltzmannLossOp B f v

@[simp, grind =]
lemma boltzmannCollisionOp_apply :
    boltzmannCollisionOp B f v = boltzmannGainOp B f v - boltzmannLossOp B f v := rfl

end OperatorDefs

end BoltzmannOperators

/-! ### Section 3: DiPerna–Lions Admissible Renormalizers and Global Maxwellians -/

section RenormalizersAndMaxwellians

/-- Canonical DiPerna–Lions rational renormalization cutoff $\beta_\delta(s) = s / (1 + \delta s)$
taming large phase-space densities at parameter $\delta > 0$. -/
noncomputable def dipernaLionsCutoff (δ s : ℝ) : ℝ := s / (1 + δ * s)

@[simp, grind =]
lemma dipernaLionsCutoff_apply (δ s : ℝ) : dipernaLionsCutoff δ s = s / (1 + δ * s) := rfl

/-- An admissible DiPerna–Lions renormalizer $\beta : \mathbb{R} \to \mathbb{R}$ is $C^1$ on
$[0, \infty)$ and satisfies $\sup_{s \ge 0} (1 + s) \lvert \beta'(s) \rvert < \infty$. -/
def IsAdmissibleRenormalizer (β : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 β (Set.Ici 0) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → (1 + s) * |derivWithin β (Set.Ici 0) s| ≤ C

@[simp, grind =]
lemma isAdmissibleRenormalizer_iff {β : ℝ → ℝ} :
    IsAdmissibleRenormalizer β ↔
      ContDiffOn ℝ 1 β (Set.Ici 0) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → (1 + s) * |derivWithin β (Set.Ici 0) s| ≤ C := Iff.rfl

/-- An admissible renormalizer is $C^1$ on $[0, \infty)$. -/
lemma IsAdmissibleRenormalizer.contDiffOn {β : ℝ → ℝ} (hβ : IsAdmissibleRenormalizer β) :
    ContDiffOn ℝ 1 β (Set.Ici 0) := hβ.1

/-- An admissible renormalizer has uniformly bounded $(1 + s) \lvert \beta'(s) \rvert$ on
$[0, \infty)$. -/
lemma IsAdmissibleRenormalizer.exists_derivWithin_bound {β : ℝ → ℝ}
    (hβ : IsAdmissibleRenormalizer β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → (1 + s) * |derivWithin β (Set.Ici 0) s| ≤ C := hβ.2

/-- Derivative $(1 + \delta s)^{-2}$ of `dipernaLionsCutoff` on $[0, \infty)$. -/
lemma hasDerivWithinAt_dipernaLionsCutoff {δ s : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) :
    HasDerivWithinAt (dipernaLionsCutoff δ) ((1 + δ * s) ^ 2)⁻¹ (Set.Ici 0) s := by
  have hd : HasDerivAt (dipernaLionsCutoff δ)
      ((1 * (1 + δ * s) - s * (0 + δ * 1)) / (1 + δ * s) ^ 2) s := (hasDerivAt_id s).div
    ((hasDerivAt_const s 1).add ((hasDerivAt_id s).const_mul δ)) (by nlinarith)
  convert hd.hasDerivWithinAt using 1; ring

/-- For every $\delta > 0$, the DiPerna–Lions rational cutoff $\beta_\delta(s) = s / (1 + \delta s)$
is an admissible renormalizer. -/
theorem isAdmissibleRenormalizer_dipernaLionsCutoff {δ : ℝ} (hδ : 0 < δ) :
    IsAdmissibleRenormalizer (dipernaLionsCutoff δ) := by
  refine ⟨contDiffOn_id.div (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id))
    fun x (hx : 0 ≤ x) ↦ by nlinarith, max 1 δ⁻¹, by positivity, fun s hs ↦ ?_⟩
  have hδs : 0 ≤ δ * s := mul_nonneg hδ.le hs
  have hden_pos : 0 < (1 + δ * s) ^ 2 := by positivity
  rw [(hasDerivWithinAt_dipernaLionsCutoff hδ hs).derivWithin (uniqueDiffOn_Ici 0 s hs),
    abs_of_nonneg (by positivity), ← div_eq_mul_inv, div_le_iff₀ hden_pos]
  rcases le_total 1 δ with h1δ | hδ1
  · exact (by nlinarith [mul_le_mul_of_nonneg_right h1δ hs, sq_nonneg (δ * s)] :
      1 + s ≤ (1 + δ * s) ^ 2).trans (le_mul_of_one_le_left hden_pos.le (le_max_left 1 δ⁻¹))
  · exact ((le_inv_mul_iff₀ hδ).mpr (by nlinarith [hδs, sq_nonneg (δ * s)])).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 δ⁻¹) hden_pos.le)

/-- Non-vacuity witness: there exists a nontrivial admissible renormalizer. -/
theorem exists_isAdmissibleRenormalizer :
    ∃ β : {β : ℝ → ℝ // β 1 ≠ 0}, IsAdmissibleRenormalizer β.val :=
  ⟨⟨dipernaLionsCutoff 1, by norm_num [dipernaLionsCutoff]⟩,
    isAdmissibleRenormalizer_dipernaLionsCutoff zero_lt_one⟩

/-- Non-tautology witness: $s \mapsto s^2$ is not an admissible renormalizer. -/
theorem exists_not_isAdmissibleRenormalizer :
    ∃ β : ℝ → ℝ, ¬ IsAdmissibleRenormalizer β := by
  refine ⟨fun s ↦ s ^ 2, fun ⟨_, C, _, hC⟩ ↦ ?_⟩
  have hs0 : (0 : ℝ) ≤ max 1 C := le_trans zero_le_one (le_max_left 1 C)
  have hd : HasDerivWithinAt (fun s : ℝ ↦ s ^ 2) (2 * max 1 C) (Set.Ici 0) (max 1 C) := by
    simpa using (hasDerivAt_pow 2 (max 1 C)).hasDerivWithinAt
  have hval := hC (max 1 C) hs0
  rw [hd.derivWithin (uniqueDiffOn_Ici 0 _ hs0), abs_of_nonneg (by positivity)] at hval
  nlinarith [le_max_left 1 C, le_max_right 1 C]

/-- Global Maxwellian velocity equilibrium
$M_{\rho, u, T}(v) = \rho (2 \pi T)^{-d / 2} \exp(-\lVert v - u \rVert^2 / (2 T))$ with density
$\rho \in \mathbb{R}$, bulk velocity $u \in \mathbb{R}^d$, and temperature $T \in \mathbb{R}$. -/
noncomputable def globalMaxwellian {d : ℕ} (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ρ * (2 * Real.pi * T) ^ (-(d : ℝ) / 2) * Real.exp (-‖v - u‖ ^ 2 / (2 * T))

@[simp, grind =]
lemma globalMaxwellian_apply {d : ℕ} (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    globalMaxwellian ρ u T v =
      ρ * (2 * Real.pi * T) ^ (-(d : ℝ) / 2) * Real.exp (-‖v - u‖ ^ 2 / (2 * T)) := rfl

/-- Normalized standard global Maxwellian
$\mathcal{M}(v) = (2\pi)^{-d/2} e^{-\lVert v \rVert^2 / 2}$ on $\mathbb{R}^d$. -/
noncomputable def standardMaxwellian (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  globalMaxwellian 1 0 1 v

@[simp, grind =]
lemma standardMaxwellian_apply (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    standardMaxwellian d v = globalMaxwellian 1 0 1 v := rfl

/-- Positivity of `globalMaxwellian` for positive density $\rho > 0$ and temperature $T > 0$. -/
lemma globalMaxwellian_pos {d : ℕ} {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T)
    (u v : EuclideanSpace ℝ (Fin d)) :
    0 < globalMaxwellian ρ u T v := by
  unfold globalMaxwellian; positivity

/-- The unit-density, zero-drift, unit-temperature Gaussian `standardMaxwellian` is integrable
with respect to Lebesgue measure on $\mathbb{R}^d$ in every velocity dimension $d$. -/
theorem integrable_standardMaxwellian (d : ℕ) :
    Integrable (standardMaxwellian d) volume := by
  have hv1 := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin d)) (b := (1 / 2 : ℝ)) (by norm_num) 0 0
  have h1 : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖v‖ ^ 2 / 2)) volume :=
    hv1.norm.congr (Filter.Eventually.of_forall fun v ↦ by
      dsimp only; rw [zero_mul, add_zero, Complex.norm_exp]; congr 1
      simp only [sq, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_mul, neg_zero, sub_zero]; ring)
  exact (h1.const_mul ((2 * Real.pi) ^ (-(d : ℝ) / 2))).congr
    (Filter.Eventually.of_forall fun v ↦ by simp)

/-- Detailed balance $M(v') M(v_*') = M(v) M(v_*)$ for a global Maxwellian and unit $\omega$. -/
lemma globalMaxwellian_mul_elasticPostVel {d : ℕ} (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (v vStar : EuclideanSpace ℝ (Fin d)) {ω : EuclideanSpace ℝ (Fin d)} (hω : ‖ω‖ = 1) :
    globalMaxwellian ρ u T (elasticPostVel v vStar ω) *
        globalMaxwellian ρ u T (elasticPostVelStar v vStar ω) =
      globalMaxwellian ρ u T v * globalMaxwellian ρ u T vStar := by
  have hsq : ‖elasticPostVel v vStar ω - u‖ ^ 2 + ‖elasticPostVelStar v vStar ω - u‖ ^ 2 =
      ‖v - u‖ ^ 2 + ‖vStar - u‖ ^ 2 := by
    rw [show elasticPostVel v vStar ω - u = elasticPostVel (v - u) (vStar - u) ω by
          simp only [elasticPostVel_apply, sub_sub_sub_cancel_right]; abel,
        show elasticPostVelStar v vStar ω - u = elasticPostVelStar (v - u) (vStar - u) ω by
          simp only [elasticPostVelStar_apply, sub_sub_sub_cancel_right]; abel]
    exact norm_sq_elasticPostVel_add_norm_sq (v - u) (vStar - u) hω
  have hexp : Real.exp (-‖elasticPostVel v vStar ω - u‖ ^ 2 / (2 * T)) *
        Real.exp (-‖elasticPostVelStar v vStar ω - u‖ ^ 2 / (2 * T)) =
      Real.exp (-‖v - u‖ ^ 2 / (2 * T)) * Real.exp (-‖vStar - u‖ ^ 2 / (2 * T)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    rw [show -‖elasticPostVel v vStar ω - u‖ ^ 2 / (2 * T) +
          -‖elasticPostVelStar v vStar ω - u‖ ^ 2 / (2 * T) =
        -(‖elasticPostVel v vStar ω - u‖ ^ 2 +
          ‖elasticPostVelStar v vStar ω - u‖ ^ 2) / (2 * T) by ring, hsq]; ring
  simp only [globalMaxwellian_apply]
  linear_combination (ρ * (2 * Real.pi * T) ^ (-(d : ℝ) / 2)) ^ 2 * hexp

/-- Every global Maxwellian $\mathcal{M}_{\rho, u, T}$ is a pointwise stationary equilibrium of
the Boltzmann collision operator: $Q(\mathcal{M}_{\rho, u, T}, \mathcal{M}_{\rho, u, T})(v) = 0$. -/
theorem boltzmannCollisionOp_globalMaxwellian {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    boltzmannCollisionOp B (globalMaxwellian ρ u T) v = 0 := by
  simp only [boltzmannCollisionOp_apply, boltzmannGainOp_apply, boltzmannLossOp_apply,
    boltzmannAngularIntegral_apply]
  have hinner : ∀ vStar : EuclideanSpace ℝ (Fin d),
      (∫ ω, B (v - vStar) ω * globalMaxwellian ρ u T (elasticPostVel v vStar ω) *
          globalMaxwellian ρ u T (elasticPostVelStar v vStar ω) ∂sphereSurfaceMeasure d) =
        globalMaxwellian ρ u T v *
          ((∫ ω, B (v - vStar) ω ∂sphereSurfaceMeasure d) * globalMaxwellian ρ u T vStar) :=
    fun vStar ↦ by
      have hae : (fun ω ↦ B (v - vStar) ω * globalMaxwellian ρ u T (elasticPostVel v vStar ω) *
            globalMaxwellian ρ u T (elasticPostVelStar v vStar ω)) =ᵐ[sphereSurfaceMeasure d]
          fun ω ↦ globalMaxwellian ρ u T v * (B (v - vStar) ω * globalMaxwellian ρ u T vStar) := by
        filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := d)] with ω hω
        rw [mul_assoc, globalMaxwellian_mul_elasticPostVel ρ u T v vStar hω]; ring
      rw [integral_congr_ae hae, integral_const_mul, integral_mul_const]
  simp_rw [hinner, integral_const_mul, sub_self]

end RenormalizersAndMaxwellians

/-! ### Section 4: Boltzmann $H$-Functional and Entropy Production -/

section EntropyDissipation

variable {d : ℕ}

/-- Phase-space Boltzmann $H$-functional
$\mathcal{H}_{\mathrm{Boltz}}(f) = \iint_{\mathbb{R}^d \times \mathbb{R}^d} f(x, v) \log f(x, v) \,
dx \, dv$. -/
noncomputable def phaseBoltzmannHFunctional
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f p.1 p.2 * Real.log (f p.1 p.2)

/-- Unfolding identity for `phaseBoltzmannHFunctional`. -/
theorem phaseBoltzmannHFunctional_def
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    phaseBoltzmannHFunctional f =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        f p.1 p.2 * Real.log (f p.1 p.2) := rfl

/-- DiPerna–Lions initial mass-moment-entropy functional
$\mathcal{E}_0(f_0) = \iint_{\mathbb{R}^d \times \mathbb{R}^d} f_0(x, v)
(1 + \lVert x \rVert^2 + \lVert v \rVert^2 + \lvert \log f_0(x, v) \rvert) \, dx \, dv$. -/
noncomputable def boltzmannInitialBound
    (f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
    ENNReal.ofReal (f₀ p.1 p.2 * (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 + |Real.log (f₀ p.1 p.2)|))

/-- Unfolding identity for `boltzmannInitialBound`. -/
theorem boltzmannInitialBound_def
    (f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    boltzmannInitialBound f₀ =
      ∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (f₀ p.1 p.2 * (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 + |Real.log (f₀ p.1 p.2)|)) := rfl

/-- Velocity-space Boltzmann entropy production rate
$D_{\mathrm{vel}}(f) = \frac{1}{4} \iint_{\mathbb{R}^{2d}} \int_{\mathbb{S}^{d-1}} B(v - v_*,
\omega) (f(v') f(v_*') - f(v) f(v_*)) \log \frac{f(v') f(v_*')}{f(v) f(v_*)} \, d\omega \, dv_* \,
dv$. -/
noncomputable def boltzmannEntropyDissipation
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
    ∫ ω, B (p.1 - p.2) ω *
      (f (elasticPostVel p.1 p.2 ω) * f (elasticPostVelStar p.1 p.2 ω) - f p.1 * f p.2) *
      Real.log ((f (elasticPostVel p.1 p.2 ω) * f (elasticPostVelStar p.1 p.2 ω)) /
        (f p.1 * f p.2)) ∂sphereSurfaceMeasure d

/-- Unfolding identity for `boltzmannEntropyDissipation`. -/
theorem boltzmannEntropyDissipation_def
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    boltzmannEntropyDissipation B f =
      (1 / 4 : ℝ) * ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ∫ ω, B (p.1 - p.2) ω *
          (f (elasticPostVel p.1 p.2 ω) * f (elasticPostVelStar p.1 p.2 ω) - f p.1 * f p.2) *
          Real.log ((f (elasticPostVel p.1 p.2 ω) * f (elasticPostVelStar p.1 p.2 ω)) /
            (f p.1 * f p.2)) ∂sphereSurfaceMeasure d := rfl

/-- Spatial integral $D(f) = \int_{\mathbb{R}^d_x} D_{\mathrm{vel}}(f(x, \cdot)) \, dx$ of the
Boltzmann entropy production rate over phase space $\mathbb{R}^d_x \times \mathbb{R}^d_v$. -/
noncomputable def phaseBoltzmannEntropyDissipation
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin d), boltzmannEntropyDissipation B (f x)

/-- Unfolding identity for `phaseBoltzmannEntropyDissipation`. -/
theorem phaseBoltzmannEntropyDissipation_def
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    phaseBoltzmannEntropyDissipation B f =
      ∫ x : EuclideanSpace ℝ (Fin d), boltzmannEntropyDissipation B (f x) := rfl

private lemma sub_mul_log_div_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (a - b) * Real.log (a / b) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have := Real.log_neg (div_pos ha hb) ((div_lt_one hb).mpr hab); nlinarith
  · simp
  · have := Real.log_pos ((one_lt_div hb).mpr hba); nlinarith

private lemma sub_mul_log_div_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a - b) * Real.log (a / b) = 0 ↔ a = b := by
  constructor
  · intro h
    rcases lt_trichotomy a b with hab | rfl | hba
    · exfalso; have := Real.log_neg (div_pos ha hb) ((div_lt_one hb).mpr hab); nlinarith
    · rfl
    · exfalso; have := Real.log_pos ((one_lt_div hb).mpr hba); nlinarith
  · rintro rfl; simp

/-- Non-negativity $D_{\mathrm{vel}}(f) \ge 0$ of Boltzmann entropy production for any non-negative
collision kernel $B$ and strictly positive velocity distribution $f > 0$. -/
theorem boltzmannEntropyDissipation_nonneg
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : ∀ z ω, 0 ≤ B z ω) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ v, 0 < f v) :
    0 ≤ boltzmannEntropyDissipation B f := by
  unfold boltzmannEntropyDissipation
  refine mul_nonneg (by positivity) (integral_nonneg fun p ↦ integral_nonneg fun ω ↦ ?_)
  rw [mul_assoc]
  exact mul_nonneg (hB _ _)
    (sub_mul_log_div_nonneg (mul_pos (hf _) (hf _)) (mul_pos (hf _) (hf _)))

/-- Vanishing of Boltzmann entropy production characterizes collisional detailed balance
$f(v') f(v_*') = f(v) f(v_*)$ almost everywhere on $\{B(v - v_*, \omega) > 0\}$. -/
theorem boltzmannEntropyDissipation_eq_zero_iff
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hB : ∀ z ω, 0 ≤ B z ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ v, 0 < f v)
    (hint : Integrable
      (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        B (q.1.1 - q.1.2) q.2 *
          (f (elasticPostVel q.1.1 q.1.2 q.2) * f (elasticPostVelStar q.1.1 q.1.2 q.2) -
            f q.1.1 * f q.1.2) *
          Real.log ((f (elasticPostVel q.1.1 q.1.2 q.2) *
            f (elasticPostVelStar q.1.1 q.1.2 q.2)) / (f q.1.1 * f q.1.2)))
      ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    boltzmannEntropyDissipation B f = 0 ↔
      ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
        0 < B (q.1.1 - q.1.2) q.2 →
          f (elasticPostVel q.1.1 q.1.2 q.2) * f (elasticPostVelStar q.1.1 q.1.2 q.2) =
            f q.1.1 * f q.1.2 := by
  unfold boltzmannEntropyDissipation
  have hprod := (integral_prod _ hint).symm; dsimp only at hprod
  rw [Measure.volume_eq_prod, hprod, mul_eq_zero, or_iff_right (by norm_num : (1 / 4 : ℝ) ≠ 0),
    integral_eq_zero_iff_of_nonneg (fun q ↦ by
      rw [mul_assoc]
      exact mul_nonneg (hB _ _)
        (sub_mul_log_div_nonneg (mul_pos (hf _) (hf _)) (mul_pos (hf _) (hf _)))) hint]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun q ↦ ?_)
  simp only [Pi.zero_apply, mul_assoc, mul_eq_zero,
    sub_mul_log_div_eq_zero_iff (mul_pos (hf _) (hf _)) (mul_pos (hf _) (hf _))]
  exact ⟨fun h hpos ↦ h.resolve_left hpos.ne', fun h ↦
    (eq_or_lt_of_le (hB _ _)).elim (fun h0 ↦ Or.inl h0.symm) (fun hpos ↦ Or.inr (h hpos))⟩

end EntropyDissipation

/-! ### Section 5: Darrozès–Guiraud Symmetrization, Conservation Laws, and $H$-Theorem -/

section CollisionalSymmetrization

section IntegrandDefs

variable {d : ℕ} (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  (f φ : EuclideanSpace ℝ (Fin d) → ℝ)
  (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d))

/-- Two-particle gain collision integrand $B(v - v_*, \omega) f(v') f(v_*') \varphi(v)$ on
$(\mathbb{R}^d \times \mathbb{R}^d) \times \mathbb{S}^{d-1}$. -/
noncomputable def boltzmannGainIntegrand : ℝ :=
  B (q.1.1 - q.1.2) q.2 *
    f (elasticPostVel q.1.1 q.1.2 q.2) * f (elasticPostVelStar q.1.1 q.1.2 q.2) * φ q.1.1

@[simp, grind =]
lemma boltzmannGainIntegrand_apply :
    boltzmannGainIntegrand B f φ q =
      B (q.1.1 - q.1.2) q.2 *
        f (elasticPostVel q.1.1 q.1.2 q.2) * f (elasticPostVelStar q.1.1 q.1.2 q.2) * φ q.1.1 :=
  rfl

/-- Two-particle loss collision integrand $B(v - v_*, \omega) f(v) f(v_*) \varphi(v)$ on
$(\mathbb{R}^d \times \mathbb{R}^d) \times \mathbb{S}^{d-1}$. -/
def boltzmannLossIntegrand : ℝ := B (q.1.1 - q.1.2) q.2 * f q.1.1 * f q.1.2 * φ q.1.1

@[simp, grind =]
lemma boltzmannLossIntegrand_apply :
    boltzmannLossIntegrand B f φ q = B (q.1.1 - q.1.2) q.2 * f q.1.1 * f q.1.2 * φ q.1.1 := rfl

/-- Four-fold symmetrized Darrozès–Guiraud collision integrand
$B(v - v_*, \omega) (f(v') f(v_*') - f(v) f(v_*)) (\varphi(v) + \varphi(v_*) - \varphi(v') -
\varphi(v_*'))$. -/
noncomputable def boltzmannSymIntegrand : ℝ :=
  B (q.1.1 - q.1.2) q.2 *
    (f (elasticPostVel q.1.1 q.1.2 q.2) * f (elasticPostVelStar q.1.1 q.1.2 q.2) -
      f q.1.1 * f q.1.2) *
    (φ q.1.1 + φ q.1.2 -
      φ (elasticPostVel q.1.1 q.1.2 q.2) - φ (elasticPostVelStar q.1.1 q.1.2 q.2))

@[simp, grind =]
lemma boltzmannSymIntegrand_apply :
    boltzmannSymIntegrand B f φ q =
      B (q.1.1 - q.1.2) q.2 *
        (f (elasticPostVel q.1.1 q.1.2 q.2) * f (elasticPostVelStar q.1.1 q.1.2 q.2) -
          f q.1.1 * f q.1.2) *
        (φ q.1.1 + φ q.1.2 -
          φ (elasticPostVel q.1.1 q.1.2 q.2) - φ (elasticPostVelStar q.1.1 q.1.2 q.2)) := rfl

end IntegrandDefs

variable {d : ℕ}

private lemma measurable_elasticPostPair :
    Measurable
      (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        ((elasticPostVel q.1.1 q.1.2 q.2, elasticPostVelStar q.1.1 q.1.2 q.2), q.2)) := by
  refine Measurable.prod ?_ measurable_snd
  have hc1 : Continuous (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦ elasticPostVel q.1.1 q.1.2 q.2) := by
    simp only [elasticPostVel_apply]; fun_prop
  have hc2 : Continuous (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦ elasticPostVelStar q.1.1 q.1.2 q.2) := by
    simp only [elasticPostVelStar_apply]; fun_prop
  exact hc1.measurable.prodMk hc2.measurable

section OrbitSymmetry

variable {K : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) → ℝ}

private lemma integrable_swap_boltzmann
    (hK : Integrable K ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    Integrable (fun q ↦ K (q.1.swap, q.2)) ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
  (((⟨measurable_swap, Measure.prod_swap⟩ :
    MeasurePreserving Prod.swap (volume.prod volume) (volume.prod volume)).prod
      (MeasurePreserving.id (sphereSurfaceMeasure d))).integrable_comp_emb
    ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl _)).measurableEmbedding)).mpr hK

private lemma integral_swap_boltzmann :
    (∫ q, K (q.1.swap, q.2) ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) =
      ∫ q, K q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
  ((⟨measurable_swap, Measure.prod_swap⟩ :
    MeasurePreserving Prod.swap (volume.prod volume) (volume.prod volume)).prod
      (MeasurePreserving.id (sphereSurfaceMeasure d))).integral_comp
    ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl _)).measurableEmbedding) K

private lemma integrable_elasticPostVel_boltzmann (hK_meas : Measurable K)
    (hK : Integrable K ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    Integrable
      (fun q ↦ K ((elasticPostVel q.1.1 q.1.2 q.2, elasticPostVelStar q.1.1 q.1.2 q.2), q.2))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  have hm : Measurable
      (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        K ((elasticPostVel q.1.1 q.1.2 q.2, elasticPostVelStar q.1.1 q.1.2 q.2), q.2)) :=
    hK_meas.comp measurable_elasticPostPair
  have hK' := (integrable_prod_iff' hK_meas.aestronglyMeasurable).mp hK
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  refine ⟨?_, hK'.2.congr ?_⟩
  · filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := d), hK'.1] with ω hω hω_int
    exact ((measurePreserving_elasticCollisionEquiv ω hω).integrable_comp_emb
      (elasticCollisionEquiv ω hω).toHomeomorph.measurableEmbedding).mpr hω_int
  · filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := d)] with ω hω
    exact (integral_elasticPostVel_eq hω (fun u uStar ↦ ‖K ((u, uStar), ω)‖)).symm

private lemma integral_elasticPostVel_boltzmann (hK_meas : Measurable K)
    (hK : Integrable K ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    (∫ q, K ((elasticPostVel q.1.1 q.1.2 q.2, elasticPostVelStar q.1.1 q.1.2 q.2), q.2)
        ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) =
      ∫ q, K q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  rw [integral_prod_symm _ (integrable_elasticPostVel_boltzmann hK_meas hK),
    integral_prod_symm _ hK]
  refine integral_congr_ae ?_
  filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := d)] with ω hω
  exact integral_elasticPostVel_eq hω (fun u uStar ↦ K ((u, uStar), ω))

private noncomputable def boltzmannFourFoldSum
    (K : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) → ℝ)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  (K q + K (q.1.swap, q.2)) +
    (K ((elasticPostVel q.1.1 q.1.2 q.2, elasticPostVelStar q.1.1 q.1.2 q.2), q.2) +
      K ((elasticPostVel q.1.2 q.1.1 q.2, elasticPostVelStar q.1.2 q.1.1 q.2), q.2))

private lemma integrable_boltzmannFourFoldSum (hK_meas : Measurable K)
    (hK : Integrable K ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    Integrable (boltzmannFourFoldSum K) ((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  have h2 := integrable_elasticPostVel_boltzmann hK_meas hK
  exact (hK.add (integrable_swap_boltzmann hK)).add (h2.add (integrable_swap_boltzmann h2))

private lemma integral_boltzmannFourFoldSum (hK_meas : Measurable K)
    (hK : Integrable K ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    (∫ q, boltzmannFourFoldSum K q ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) =
      4 * ∫ q, K q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  have h1 := integrable_swap_boltzmann hK
  have h2 := integrable_elasticPostVel_boltzmann hK_meas hK
  have h3 := integrable_swap_boltzmann h2
  have h3_eq := integral_swap_boltzmann
    (K := fun q ↦ K ((elasticPostVel q.1.1 q.1.2 q.2, elasticPostVelStar q.1.1 q.1.2 q.2), q.2))
  dsimp only [Prod.fst_swap, Prod.snd_swap] at h3 h3_eq
  have h12 : Integrable (fun q ↦ K q + K (q.1.swap, q.2))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) := hK.add h1
  have h34 : Integrable
      (fun q ↦ K ((elasticPostVel q.1.1 q.1.2 q.2, elasticPostVelStar q.1.1 q.1.2 q.2), q.2) +
        K ((elasticPostVel q.1.2 q.1.1 q.2, elasticPostVelStar q.1.2 q.1.1 q.2), q.2))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) := h2.add h3
  unfold boltzmannFourFoldSum
  rw [integral_add h12 h34, integral_add hK h1, integral_add h2 h3,
    integral_swap_boltzmann (K := K), h3_eq, integral_elasticPostVel_boltzmann hK_meas hK]; ring

end OrbitSymmetry

variable {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Joint Borel measurability of `boltzmannGainIntegrand`. -/
lemma measurable_boltzmannGainIntegrand (hB : Measurable (Function.uncurry B))
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (hφ : Measurable φ) :
    Measurable (boltzmannGainIntegrand B f φ) := by
  unfold boltzmannGainIntegrand
  have hB' := hB.comp ((measurable_fst.fst.sub measurable_fst.snd).prodMk measurable_snd)
  exact ((hB'.mul (hf.comp measurable_elasticPostPair.fst.fst)).mul
    (hf.comp measurable_elasticPostPair.fst.snd)).mul (hφ.comp measurable_fst.fst)

/-- Joint Borel measurability of `boltzmannLossIntegrand`. -/
lemma measurable_boltzmannLossIntegrand (hB : Measurable (Function.uncurry B))
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (hφ : Measurable φ) :
    Measurable (boltzmannLossIntegrand B f φ) := by
  unfold boltzmannLossIntegrand
  have hB' := hB.comp ((measurable_fst.fst.sub measurable_fst.snd).prodMk measurable_snd)
  exact ((hB'.mul (hf.comp measurable_fst.fst)).mul (hf.comp measurable_fst.snd)).mul
    (hφ.comp measurable_fst.fst)

/-- Four-fold Darrozès–Guiraud weak symmetrization identity for the Boltzmann collision operator:
under joint integrability of the gain and loss collision integrands,
$\int_{\mathbb{R}^d} Q(f, f)(v) \varphi(v) \, dv = \frac{1}{4} \iint_{\mathbb{R}^{2d}}
\int_{\mathbb{S}^{d-1}} B(v - v_*, \omega) (f(v') f(v_*') - f(v) f(v_*)) (\varphi(v) +
\varphi(v_*) - \varphi(v') - \varphi(v_*')) \, d\omega \, d(v, v_*)$. -/
theorem integral_boltzmannCollisionOp_mul_eq (hB : IsBoltzmannCollisionKernel B)
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (hφ : Measurable φ)
    (hGain : Integrable (boltzmannGainIntegrand B f φ)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hLoss : Integrable (boltzmannLossIntegrand B f φ)
      ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    (∫ v, boltzmannCollisionOp B f v * φ v) =
      (1 / 4 : ℝ) * ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ∫ ω, B (p.1 - p.2) ω *
          (f (elasticPostVel p.1 p.2 ω) * f (elasticPostVelStar p.1 p.2 ω) - f p.1 * f p.2) *
          (φ p.1 + φ p.2 -
            φ (elasticPostVel p.1 p.2 ω) - φ (elasticPostVelStar p.1 p.2 ω))
          ∂sphereSurfaceMeasure d := by
  let μ : Measure ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d)) := (volume.prod volume).prod (sphereSurfaceMeasure d)
  have hGm := measurable_boltzmannGainIntegrand hB.measurable hf hφ
  have hLm := measurable_boltzmannLossIntegrand hB.measurable hf hφ
  have hG4_int := integrable_boltzmannFourFoldSum hGm hGain
  have hL4_int := integrable_boltzmannFourFoldSum hLm hLoss
  have hae_eq : (fun q ↦ boltzmannFourFoldSum (boltzmannGainIntegrand B f φ) q -
        boltzmannFourFoldSum (boltzmannLossIntegrand B f φ) q) =ᵐ[μ]
      boltzmannSymIntegrand B f φ := by
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (ae_norm_eq_one_sphereSurfaceMeasure (d := d))] with q hω
    have hB_swap : B (q.1.2 - q.1.1) q.2 = B (q.1.1 - q.1.2) q.2 := by
      rw [show q.1.2 - q.1.1 = -(q.1.1 - q.1.2) by abel, hB.neg_left _ hω]
    dsimp only [boltzmannFourFoldSum, boltzmannGainIntegrand, boltzmannLossIntegrand,
      boltzmannSymIntegrand, Prod.fst_swap, Prod.snd_swap]
    rw [hB.elasticPostVel_sub q.1.1 q.1.2 hω, (hB.elasticPostVel_sub q.1.2 q.1.1 hω).trans hB_swap,
      hB_swap, elasticPostVel_involutive q.1.1 q.1.2 hω,
      elasticPostVelStar_involutive q.1.1 q.1.2 hω, elasticPostVel_involutive q.1.2 q.1.1 hω,
      elasticPostVelStar_involutive q.1.2 q.1.1 hω, elasticPostVel_swap q.1.1 q.1.2 q.2,
      elasticPostVelStar_swap q.1.1 q.1.2 q.2]; ring
  have hSym_int : Integrable (boltzmannSymIntegrand B f φ) μ := (hG4_int.sub hL4_int).congr hae_eq
  have hSym_val : (∫ q, boltzmannSymIntegrand B f φ q ∂μ) =
      4 * ((∫ q, boltzmannGainIntegrand B f φ q ∂μ) - ∫ q, boltzmannLossIntegrand B f φ q ∂μ) := by
    rw [← integral_congr_ae hae_eq, integral_sub hG4_int hL4_int,
      integral_boltzmannFourFoldSum hGm hGain, integral_boltzmannFourFoldSum hLm hLoss]; ring
  have hGain_pt : ∀ v, (∫ vStar, ∫ ω, boltzmannGainIntegrand B f φ ((v, vStar), ω)
      ∂sphereSurfaceMeasure d) = boltzmannGainOp B f v * φ v := fun v ↦ by
    simp only [boltzmannGainOp_apply, boltzmannGainIntegrand]; rw [← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ integral_mul_const (φ v) _)
  have hLoss_pt : ∀ v, (∫ vStar, ∫ ω, boltzmannLossIntegrand B f φ ((v, vStar), ω)
      ∂sphereSurfaceMeasure d) = boltzmannLossOp B f v * φ v := fun v ↦ by
    simp only [boltzmannLossOp_apply, boltzmannAngularIntegral_apply, boltzmannLossIntegrand]
    have h1 : ∀ vStar : EuclideanSpace ℝ (Fin d),
        (∫ ω, B (v - vStar) ω * f v * f vStar * φ v ∂sphereSurfaceMeasure d) =
          f v * ((∫ ω, B (v - vStar) ω ∂sphereSurfaceMeasure d) * f vStar) * φ v := fun vStar ↦ by
      rw [show (fun ω ↦ B (v - vStar) ω * f v * f vStar * φ v) =
        fun ω ↦ B (v - vStar) ω * (f v * f vStar * φ v) by ext ω; ring, integral_mul_const]; ring
    simp_rw [h1, integral_mul_const, integral_const_mul]
  have hGain_iter : (∫ q, boltzmannGainIntegrand B f φ q ∂μ) =
      ∫ v, boltzmannGainOp B f v * φ v := by
    rw [integral_prod _ hGain, integral_prod _ hGain.integral_prod_left]; simp_rw [hGain_pt]
  have hLoss_iter : (∫ q, boltzmannLossIntegrand B f φ q ∂μ) =
      ∫ v, boltzmannLossOp B f v * φ v := by
    rw [integral_prod _ hLoss, integral_prod _ hLoss.integral_prod_left]; simp_rw [hLoss_pt]
  have hLHS : (∫ v, boltzmannCollisionOp B f v * φ v) =
      (∫ v, boltzmannGainOp B f v * φ v) - ∫ v, boltzmannLossOp B f v * φ v := by
    simp_rw [boltzmannCollisionOp_apply, sub_mul]
    exact integral_sub
      (hGain.integral_prod_left.integral_prod_left.congr (Filter.Eventually.of_forall hGain_pt))
      (hLoss.integral_prod_left.integral_prod_left.congr (Filter.Eventually.of_forall hLoss_pt))
  have hRHS := (integral_prod _ hSym_int).symm
  dsimp only [boltzmannSymIntegrand] at hRHS hSym_val
  rw [hLHS, ← hGain_iter, ← hLoss_iter, Measure.volume_eq_prod, hRHS, hSym_val]; ring

/-- Collisional conservation of mass: $\int_{\mathbb{R}^d} Q(f, f)(v) \cdot c \, dv = 0$ for every
constant $c \in \mathbb{R}$. -/
theorem integral_boltzmannCollisionOp_mul_const (hB : IsBoltzmannCollisionKernel B)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (c : ℝ)
    (hGain : Integrable (boltzmannGainIntegrand B f (fun _ ↦ c))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hLoss : Integrable (boltzmannLossIntegrand B f (fun _ ↦ c))
      ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    (∫ v, boltzmannCollisionOp B f v * c) = 0 := by
  rw [integral_boltzmannCollisionOp_mul_eq hB hf measurable_const hGain hLoss]; simp [sub_self]

/-- Collisional conservation of momentum: $\int_{\mathbb{R}^d} Q(f, f)(v) v_i \, dv = 0$ for every
coordinate $i \in \{1, \dots, d\}$. -/
theorem integral_boltzmannCollisionOp_mul_coord (hB : IsBoltzmannCollisionKernel B)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (i : Fin d)
    (hGain : Integrable (boltzmannGainIntegrand B f (fun v ↦ v i))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hLoss : Integrable (boltzmannLossIntegrand B f (fun v ↦ v i))
      ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    (∫ v, boltzmannCollisionOp B f v * v i) = 0 := by
  rw [integral_boltzmannCollisionOp_mul_eq hB hf (by fun_prop) hGain hLoss]
  have hzero : ∀ (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
      (ω : EuclideanSpace ℝ (Fin d)),
      p.1 i + p.2 i - elasticPostVel p.1 p.2 ω i - elasticPostVelStar p.1 p.2 ω i = 0 :=
    fun p ω ↦ by
      have hsum := congr_arg (· i) (elasticPostVel_add_elasticPostVelStar p.1 p.2 ω)
      simp only [PiLp.add_apply] at hsum; linarith
  simp_rw [hzero, mul_zero, integral_zero, mul_zero]

/-- Collisional conservation of kinetic energy:
$\int_{\mathbb{R}^d} Q(f, f)(v) \lVert v \rVert^2 \, dv = 0$. -/
theorem integral_boltzmannCollisionOp_mul_norm_sq (hB : IsBoltzmannCollisionKernel B)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    (hGain : Integrable (boltzmannGainIntegrand B f (fun v ↦ ‖v‖ ^ 2))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hLoss : Integrable (boltzmannLossIntegrand B f (fun v ↦ ‖v‖ ^ 2))
      ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    (∫ v, boltzmannCollisionOp B f v * ‖v‖ ^ 2) = 0 := by
  have hφ : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2) :=
    (continuous_norm.pow 2).measurable
  rw [integral_boltzmannCollisionOp_mul_eq hB hf hφ hGain hLoss]
  have hinner : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (∫ ω, B (p.1 - p.2) ω *
        (f (elasticPostVel p.1 p.2 ω) * f (elasticPostVelStar p.1 p.2 ω) - f p.1 * f p.2) *
        (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 -
          ‖elasticPostVel p.1 p.2 ω‖ ^ 2 - ‖elasticPostVelStar p.1 p.2 ω‖ ^ 2)
        ∂sphereSurfaceMeasure d) = 0 := fun p ↦ by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := d)] with ω hω
    rw [show ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 - ‖elasticPostVel p.1 p.2 ω‖ ^ 2 -
      ‖elasticPostVelStar p.1 p.2 ω‖ ^ 2 = 0 by
        linarith [norm_sq_elasticPostVel_add_norm_sq p.1 p.2 hω], mul_zero]; rfl
  simp_rw [hinner, integral_zero, mul_zero]

/-- Boltzmann's $H$-theorem entropy production identity: for strictly positive $f > 0$,
$-\int_{\mathbb{R}^d} Q(f, f)(v) \log f(v) \, dv = D_{\mathrm{vel}}(f)$. -/
theorem neg_integral_boltzmannCollisionOp_mul_log_eq (hB : IsBoltzmannCollisionKernel B)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (hf_pos : ∀ v, 0 < f v)
    (hGain : Integrable (boltzmannGainIntegrand B f (fun v ↦ Real.log (f v)))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hLoss : Integrable (boltzmannLossIntegrand B f (fun v ↦ Real.log (f v)))
      ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    -(∫ v, boltzmannCollisionOp B f v * Real.log (f v)) = boltzmannEntropyDissipation B f := by
  rw [integral_boltzmannCollisionOp_mul_eq hB hf hf.log hGain hLoss]
  unfold boltzmannEntropyDissipation; rw [← mul_neg, ← integral_neg]; congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only; rw [← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Real.log_div (mul_pos (hf_pos _) (hf_pos _)).ne' (mul_pos (hf_pos _) (hf_pos _)).ne',
    Real.log_mul (hf_pos _).ne' (hf_pos _).ne', Real.log_mul (hf_pos _).ne' (hf_pos _).ne']; ring

/-- Boltzmann's $H$-theorem inequality: $\int_{\mathbb{R}^d} Q(f, f)(v) \log f(v) \, dv \le 0$ for
every strictly positive velocity distribution $f > 0$. -/
theorem integral_boltzmannCollisionOp_mul_log_nonpos (hB : IsBoltzmannCollisionKernel B)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (hf_pos : ∀ v, 0 < f v)
    (hGain : Integrable (boltzmannGainIntegrand B f (fun v ↦ Real.log (f v)))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hLoss : Integrable (boltzmannLossIntegrand B f (fun v ↦ Real.log (f v)))
      ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    (∫ v, boltzmannCollisionOp B f v * Real.log (f v)) ≤ 0 := by
  linarith [neg_integral_boltzmannCollisionOp_mul_log_eq hB hf hf_pos hGain hLoss,
    boltzmannEntropyDissipation_nonneg hB.nonneg hf_pos]

end CollisionalSymmetrization

/-! ### Section 6: Unconditional Schwartz Symmetrization, Invariants, and $H$-Theorem -/

section SchwartzBoltzmann

private lemma one_add_rpow_le_two_mul_one_add_pow {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) :
    1 + x ^ r ≤ 2 * (1 + x) ^ ⌈r⌉₊ := by
  have hpow_ge : 1 ≤ (1 + x) ^ ⌈r⌉₊ := one_le_pow₀ (by linarith)
  rcases le_or_gt x 1 with hx1 | hx1
  · linarith [Real.rpow_le_one hx hx1 hr]
  · have h1 := Real.rpow_le_rpow_of_exponent_le hx1.le (Nat.le_ceil r)
    rw [Real.rpow_natCast] at h1
    linarith [pow_le_pow_left₀ hx (by linarith : x ≤ 1 + x) ⌈r⌉₊]

variable {d : ℕ}

private lemma integrable_one_add_norm_pow_mul_schwartz
    (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℝ) (k : ℕ) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖v‖) ^ k * |f v|) volume := by
  have hdom : Integrable
      (fun v : EuclideanSpace ℝ (Fin d) ↦ (2 : ℝ) ^ k * (‖f v‖ + ‖v‖ ^ k * ‖f v‖)) volume :=
    ((f.integrable.norm).add (f.integrable_pow_mul volume k)).const_mul _
  refine hdom.mono' (((continuous_const.add continuous_norm).pow k).mul
      f.continuous.abs).aestronglyMeasurable (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by positivity) _) (abs_nonneg _)),
    ← Real.norm_eq_abs]
  have hbound : (1 + ‖v‖) ^ k ≤ (2 : ℝ) ^ k * (1 + ‖v‖ ^ k) := by
    rcases le_or_gt ‖v‖ 1 with hv | hv
    · exact (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
        (le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (norm_nonneg v) k]))
    · calc (1 + ‖v‖) ^ k ≤ (2 * ‖v‖) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = (2 : ℝ) ^ k * ‖v‖ ^ k := mul_pow 2 ‖v‖ k
        _ ≤ (2 : ℝ) ^ k * (1 + ‖v‖ ^ k) := by gcongr; linarith
  exact (mul_le_mul_of_nonneg_right hbound (norm_nonneg _)).trans_eq (by ring)

variable {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma measurable_boltzmannTwoParticleBound (hB : Measurable (Function.uncurry B))
    (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℝ) (M : ℕ) :
    Measurable
      (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        B (q.1.1 - q.1.2) q.2 * |f q.1.1| * |f q.1.2| *
          ((1 + ‖q.1.1‖) ^ M * (1 + ‖q.1.2‖) ^ M)) :=
  (((hB.comp ((measurable_fst.fst.sub measurable_fst.snd).prodMk measurable_snd)).mul
    (f.continuous.abs.measurable.comp measurable_fst.fst)).mul
    (f.continuous.abs.measurable.comp measurable_fst.snd)).mul
    ((((continuous_const.add continuous_norm).pow M).measurable.comp measurable_fst.fst).mul
      (((continuous_const.add continuous_norm).pow M).measurable.comp measurable_fst.snd))

section SchwartzPolyGrowth

variable (hB : IsBoltzmannCollisionKernel B) (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℝ)
  {C₀ γ : ℝ} (hC₀ : 0 ≤ C₀) (hγ : 0 ≤ γ)
  (hA : ∀ z, boltzmannAngularIntegral B z ≤ C₀ * (1 + ‖z‖ ^ γ))

include hB hC₀ hγ hA

private lemma integrable_boltzmannTwoParticleBound (M : ℕ) :
    Integrable
      (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        B (q.1.1 - q.1.2) q.2 * |f q.1.1| * |f q.1.2| * ((1 + ‖q.1.1‖) ^ M * (1 + ‖q.1.2‖) ^ M))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  have hm := measurable_boltzmannTwoParticleBound hB.measurable f M
  have hqmp : QuasiMeasurePreserving
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 - p.2)
      (volume.prod volume) volume := by
    have hms : Measurable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 - p.2) :=
      measurable_fst.sub measurable_snd
    refine ⟨hms.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
    rw [Measure.map_apply hms hs, Measure.prod_apply (hms hs)]
    have hslice : ∀ v : EuclideanSpace ℝ (Fin d), volume ((fun w ↦ v - w) ⁻¹' s) = 0 := fun v ↦ by
      rw [show (fun w ↦ v - w) ⁻¹' s = (fun w ↦ w + (-v)) ⁻¹' ((- ·) ⁻¹' s) by
            ext w; simp [sub_eq_add_neg],
          measure_preimage_add_right, ← Measure.map_apply measurable_neg hs,
          Measure.map_neg_eq_self, h0]
    simp_rw [Set.preimage_preimage, hslice, lintegral_zero]
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [hqmp.ae hB.ae_integrable] with p hp
    simpa only [mul_assoc] using hp.mul_const _
  · let N := ⌈γ⌉₊
    refine (((integrable_one_add_norm_pow_mul_schwartz f (N + M)).const_mul (2 * C₀)).mul_prod
      (integrable_one_add_norm_pow_mul_schwartz f (N + M))).mono'
      hm.aestronglyMeasurable.norm.integral_prod_right' (Filter.Eventually.of_forall fun p ↦ ?_)
    have hnonneg : ∀ ω, 0 ≤ B (p.1 - p.2) ω * |f p.1| * |f p.2| *
        ((1 + ‖p.1‖) ^ M * (1 + ‖p.2‖) ^ M) := fun ω ↦
      mul_nonneg (mul_nonneg (mul_nonneg (hB.nonneg _ _) (abs_nonneg _)) (abs_nonneg _))
        (by positivity)
    have hint_eq : (∫ ω, ‖B (p.1 - p.2) ω * |f p.1| * |f p.2| *
          ((1 + ‖p.1‖) ^ M * (1 + ‖p.2‖) ^ M)‖ ∂sphereSurfaceMeasure d) =
        boltzmannAngularIntegral B (p.1 - p.2) *
          (|f p.1| * |f p.2| * ((1 + ‖p.1‖) ^ M * (1 + ‖p.2‖) ^ M)) := by
      simp_rw [Real.norm_of_nonneg (hnonneg _), mul_assoc]; exact integral_mul_const _ _
    rw [hint_eq, Real.norm_of_nonneg (mul_nonneg (hB.angularIntegral_nonneg _) (by positivity))]
    have hsub_le : 1 + ‖p.1 - p.2‖ ≤ (1 + ‖p.1‖) * (1 + ‖p.2‖) := by
      nlinarith [norm_sub_le p.1 p.2, norm_nonneg p.1, norm_nonneg p.2]
    have hA_le : boltzmannAngularIntegral B (p.1 - p.2) ≤
        2 * C₀ * ((1 + ‖p.1‖) ^ N * (1 + ‖p.2‖) ^ N) :=
      (hA _).trans ((mul_le_mul_of_nonneg_left
        ((one_add_rpow_le_two_mul_one_add_pow (norm_nonneg _) hγ).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsub_le N)
            (by positivity))) hC₀).trans_eq (by rw [mul_pow]; ring))
    exact (mul_le_mul_of_nonneg_right hA_le (by positivity)).trans_eq
      (by rw [pow_add, pow_add]; ring)

/-- Joint integrability of the Boltzmann loss integrand for Schwartz distributions $f$ under
polynomial angular cross-section growth and polynomial observable growth. -/
lemma integrable_boltzmannLossIntegrand_of_schwartz
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_meas : Measurable φ)
    {Cφ m : ℝ} (hCφ : 0 ≤ Cφ) (hm : 0 ≤ m) (hφ : ∀ v, |φ v| ≤ Cφ * (1 + ‖v‖ ^ m)) :
    Integrable (boltzmannLossIntegrand B f φ)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  let M := ⌈m⌉₊
  refine ((integrable_boltzmannTwoParticleBound hB f hC₀ hγ hA M).const_mul (2 * Cφ)).mono'
    (measurable_boltzmannLossIntegrand hB.measurable f.continuous.measurable
      hφ_meas).aestronglyMeasurable (Filter.Eventually.of_forall fun q ↦ ?_)
  simp only [boltzmannLossIntegrand, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hB.nonneg _ _)]
  have h1 : |φ q.1.1| ≤ 2 * Cφ * ((1 + ‖q.1.1‖) ^ M * (1 + ‖q.1.2‖) ^ M) := by
    have hpow2 : 1 ≤ (1 + ‖q.1.2‖) ^ M := one_le_pow₀ (by linarith [norm_nonneg q.1.2])
    exact ((hφ _).trans (mul_le_mul_of_nonneg_left
      (one_add_rpow_le_two_mul_one_add_pow (norm_nonneg _) hm) hCφ)).trans
      (by rw [show Cφ * (2 * (1 + ‖q.1.1‖) ^ M) = 2 * Cφ * (1 + ‖q.1.1‖) ^ M * 1 by ring,
            ← mul_assoc]; exact mul_le_mul_of_nonneg_left hpow2 (by positivity))
  have hb0 : 0 ≤ B (q.1.1 - q.1.2) q.2 * |f q.1.1| * |f q.1.2| :=
    mul_nonneg (mul_nonneg (hB.nonneg _ _) (abs_nonneg _)) (abs_nonneg _)
  exact (mul_le_mul_of_nonneg_left h1 hb0).trans_eq (by ring)

/-- Joint integrability of the Boltzmann gain integrand for Schwartz distributions $f$ under
polynomial angular cross-section growth and polynomial observable growth. -/
lemma integrable_boltzmannGainIntegrand_of_schwartz
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_meas : Measurable φ)
    {Cφ m : ℝ} (hCφ : 0 ≤ Cφ) (hm : 0 ≤ m) (hφ : ∀ v, |φ v| ≤ Cφ * (1 + ‖v‖ ^ m)) :
    Integrable (boltzmannGainIntegrand B f φ)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  let M := ⌈m⌉₊
  have hK₀_meas : Measurable
      (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        2 * Cφ * (B (q.1.1 - q.1.2) q.2 * |f q.1.1| * |f q.1.2| *
          ((1 + ‖q.1.1‖) ^ M * (1 + ‖q.1.2‖) ^ M))) :=
    measurable_const.mul (measurable_boltzmannTwoParticleBound hB.measurable f M)
  have hdom := integrable_elasticPostVel_boltzmann hK₀_meas
    ((integrable_boltzmannTwoParticleBound hB f hC₀ hγ hA M).const_mul (2 * Cφ))
  refine hdom.mono' (measurable_boltzmannGainIntegrand hB.measurable f.continuous.measurable
      hφ_meas).aestronglyMeasurable ?_
  filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
    (ae_norm_eq_one_sphereSurfaceMeasure (d := d))] with q hω
  dsimp only [boltzmannGainIntegrand]
  rw [hB.elasticPostVel_sub q.1.1 q.1.2 hω, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (hB.nonneg _ _)]
  have hnorm_le : 1 + ‖q.1.1‖ ≤
      (1 + ‖elasticPostVel q.1.1 q.1.2 q.2‖) * (1 + ‖elasticPostVelStar q.1.1 q.1.2 q.2‖) := by
    have hsq := norm_sq_elasticPostVel_add_norm_sq q.1.1 q.1.2 hω
    have hle : ‖q.1.1‖ ≤
        ‖elasticPostVel q.1.1 q.1.2 q.2‖ + ‖elasticPostVelStar q.1.1 q.1.2 q.2‖ := by
      nlinarith [sq_nonneg ‖q.1.2‖, norm_nonneg q.1.1, norm_nonneg (elasticPostVel q.1.1 q.1.2 q.2),
        norm_nonneg (elasticPostVelStar q.1.1 q.1.2 q.2)]
    nlinarith [norm_nonneg (elasticPostVel q.1.1 q.1.2 q.2),
      norm_nonneg (elasticPostVelStar q.1.1 q.1.2 q.2)]
  have hφ_le : |φ q.1.1| ≤ 2 * Cφ *
      ((1 + ‖elasticPostVel q.1.1 q.1.2 q.2‖) ^ M *
        (1 + ‖elasticPostVelStar q.1.1 q.1.2 q.2‖) ^ M) :=
    ((hφ _).trans (mul_le_mul_of_nonneg_left
      ((one_add_rpow_le_two_mul_one_add_pow (norm_nonneg _) hm).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnorm_le M)
          (by positivity))) hCφ)).trans_eq (by rw [mul_pow]; ring)
  have hb0 : 0 ≤ B (q.1.1 - q.1.2) q.2 * |f (elasticPostVel q.1.1 q.1.2 q.2)| *
      |f (elasticPostVelStar q.1.1 q.1.2 q.2)| :=
    mul_nonneg (mul_nonneg (hB.nonneg _ _) (abs_nonneg _)) (abs_nonneg _)
  exact (mul_le_mul_of_nonneg_left hφ_le hb0).trans_eq (by ring)

/-- Unconditional Darrozès–Guiraud weak symmetrization identity for Schwartz velocity distributions
$f \in \mathcal{S}(\mathbb{R}^d)$ under polynomial angular cross-section growth
$A(z) \le C_0 (1 + \lVert z \rVert^\gamma)$ and polynomial observable growth
$\lvert \varphi(v) \rvert \le C_\varphi (1 + \lVert v \rVert^m)$. -/
theorem integral_boltzmannCollisionOp_schwartz_mul_eq
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_meas : Measurable φ)
    {Cφ m : ℝ} (hCφ : 0 ≤ Cφ) (hm : 0 ≤ m) (hφ : ∀ v, |φ v| ≤ Cφ * (1 + ‖v‖ ^ m)) :
    (∫ v, boltzmannCollisionOp B f v * φ v) =
      (1 / 4 : ℝ) * ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ∫ ω, B (p.1 - p.2) ω *
          (f (elasticPostVel p.1 p.2 ω) * f (elasticPostVelStar p.1 p.2 ω) - f p.1 * f p.2) *
          (φ p.1 + φ p.2 -
            φ (elasticPostVel p.1 p.2 ω) - φ (elasticPostVelStar p.1 p.2 ω))
          ∂sphereSurfaceMeasure d :=
  integral_boltzmannCollisionOp_mul_eq hB f.continuous.measurable hφ_meas
    (integrable_boltzmannGainIntegrand_of_schwartz hB f hC₀ hγ hA hφ_meas hCφ hm hφ)
    (integrable_boltzmannLossIntegrand_of_schwartz hB f hC₀ hγ hA hφ_meas hCφ hm hφ)

/-- Unconditional collisional conservation of mass $\int_{\mathbb{R}^d} Q(f, f)(v) \cdot c \, dv =
0$ for Schwartz velocity distributions $f \in \mathcal{S}(\mathbb{R}^d)$ under polynomial angular
cross-section growth $A(z) \le C_0 (1 + \lVert z \rVert^\gamma)$. -/
theorem integral_boltzmannCollisionOp_schwartz_mul_const (c : ℝ) :
    (∫ v, boltzmannCollisionOp B f v * c) = 0 :=
  have hbound : ∀ v : EuclideanSpace ℝ (Fin d), |c| ≤ |c| * (1 + ‖v‖ ^ (0 : ℝ)) := fun v ↦ by
    rw [Real.rpow_zero]; linarith [abs_nonneg c]
  integral_boltzmannCollisionOp_mul_const hB f.continuous.measurable c
    (integrable_boltzmannGainIntegrand_of_schwartz hB f hC₀ hγ hA measurable_const (abs_nonneg c)
      le_rfl hbound)
    (integrable_boltzmannLossIntegrand_of_schwartz hB f hC₀ hγ hA measurable_const (abs_nonneg c)
      le_rfl hbound)

/-- Unconditional collisional conservation of momentum
$\int_{\mathbb{R}^d} Q(f, f)(v) v_i \, dv = 0$ for Schwartz velocity distributions
$f \in \mathcal{S}(\mathbb{R}^d)$ under polynomial cross-section growth. -/
theorem integral_boltzmannCollisionOp_schwartz_mul_coord (i : Fin d) :
    (∫ v, boltzmannCollisionOp B f v * v i) = 0 :=
  have hφ : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) := by fun_prop
  have hbound : ∀ v : EuclideanSpace ℝ (Fin d), |v i| ≤ 1 * (1 + ‖v‖ ^ (1 : ℝ)) := fun v ↦ by
    rw [Real.rpow_one, one_mul]; linarith [PiLp.norm_apply_le v i, Real.norm_eq_abs (v i)]
  integral_boltzmannCollisionOp_mul_coord hB f.continuous.measurable i
    (integrable_boltzmannGainIntegrand_of_schwartz hB f hC₀ hγ hA hφ zero_le_one zero_le_one
      hbound)
    (integrable_boltzmannLossIntegrand_of_schwartz hB f hC₀ hγ hA hφ zero_le_one zero_le_one
      hbound)

/-- Unconditional collisional conservation of kinetic energy
$\int_{\mathbb{R}^d} Q(f, f)(v) \lVert v \rVert^2 \, dv = 0$ for Schwartz velocity distributions
$f \in \mathcal{S}(\mathbb{R}^d)$ under polynomial cross-section growth. -/
theorem integral_boltzmannCollisionOp_schwartz_mul_norm_sq :
    (∫ v, boltzmannCollisionOp B f v * ‖v‖ ^ 2) = 0 :=
  have hφ : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2) :=
    (continuous_norm.pow 2).measurable
  have hbound : ∀ v : EuclideanSpace ℝ (Fin d), |‖v‖ ^ 2| ≤ 1 * (1 + ‖v‖ ^ (2 : ℝ)) := fun v ↦ by
    rw [Real.rpow_two, abs_of_nonneg (sq_nonneg _), one_mul]; linarith
  integral_boltzmannCollisionOp_mul_norm_sq hB f.continuous.measurable
    (integrable_boltzmannGainIntegrand_of_schwartz hB f hC₀ hγ hA hφ zero_le_one
      (by positivity) hbound)
    (integrable_boltzmannLossIntegrand_of_schwartz hB f hC₀ hγ hA hφ zero_le_one
      (by positivity) hbound)

end SchwartzPolyGrowth

/-- Unconditional Boltzmann $H$-theorem inequality
$\int_{\mathbb{R}^d} Q(f, f)(v) \log f(v) \, dv \le 0$ for Schwartz velocity distributions
$f \in \mathcal{S}(\mathbb{R}^d)$ satisfying Gaussian lower bound
$f(v) \ge c_1 e^{-c_2 \lVert v \rVert^2}$ ($c_1, c_2 > 0$) and polynomial cross-section growth
$A(z) \le C_0 (1 + \lVert z \rVert^\gamma)$. -/
theorem integral_boltzmannCollisionOp_schwartz_mul_log_nonpos (hB : IsBoltzmannCollisionKernel B)
    (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℝ)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hf_lower : ∀ v, c₁ * Real.exp (-c₂ * ‖v‖ ^ 2) ≤ f v)
    {C₀ γ : ℝ} (hC₀ : 0 ≤ C₀) (hγ : 0 ≤ γ)
    (hA : ∀ z, boltzmannAngularIntegral B z ≤ C₀ * (1 + ‖z‖ ^ γ)) :
    (∫ v, boltzmannCollisionOp B f v * Real.log (f v)) ≤ 0 := by
  have hf_pos : ∀ v, 0 < f v := fun v ↦
    lt_of_lt_of_le (mul_pos hc₁ (Real.exp_pos _)) (hf_lower v)
  obtain ⟨C, _, hC⟩ := f.decay 0 0
  let Cφ := |Real.log c₁| + |Real.log C| + c₂
  have hCφ : 0 ≤ Cφ := by positivity
  have hlog_bound : ∀ v, |Real.log (f v)| ≤ Cφ * (1 + ‖v‖ ^ (2 : ℝ)) := fun v ↦ by
    have hfv_hi : f v ≤ C := le_of_abs_le (by
      simpa [pow_zero, one_mul, iteratedFDeriv_zero_eq_comp] using hC v)
    have hlo : Real.log c₁ - c₂ * ‖v‖ ^ 2 ≤ Real.log (f v) := by
      have h1 := Real.log_le_log (mul_pos hc₁ (Real.exp_pos _)) (hf_lower v)
      rw [Real.log_mul hc₁.ne' (Real.exp_pos _).ne', Real.log_exp] at h1; linarith
    have hhi : Real.log (f v) ≤ Real.log C := Real.log_le_log (hf_pos v) hfv_hi
    rw [Real.rpow_two, abs_le]; dsimp only [Cφ]
    exact ⟨by nlinarith [sq_nonneg ‖v‖, neg_abs_le (Real.log c₁), abs_nonneg (Real.log c₁),
      abs_nonneg (Real.log C)],
      by nlinarith [sq_nonneg ‖v‖, le_abs_self (Real.log C), abs_nonneg (Real.log c₁), hc₂]⟩
  exact integral_boltzmannCollisionOp_mul_log_nonpos hB f.continuous.measurable hf_pos
    (integrable_boltzmannGainIntegrand_of_schwartz hB f hC₀ hγ hA f.continuous.measurable.log hCφ
      (by positivity) hlog_bound)
    (integrable_boltzmannLossIntegrand_of_schwartz hB f hC₀ hγ hA f.continuous.measurable.log hCφ
      (by positivity) hlog_bound)

end SchwartzBoltzmann

end MeasureTheory
