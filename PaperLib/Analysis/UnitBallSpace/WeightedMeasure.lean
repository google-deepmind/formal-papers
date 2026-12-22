module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Weighted Bergman Measures and Monomial Moments on the Complex Unit Ball

Constructs the normalized Euclidean volume probability measure `Complex.normalizedBallVolume n` and
the standard weighted Bergman measure
$\mathrm{d}v_s(z) = (1 - \|z\|^2)^s\,\mathrm{d}v(z)$ (`Complex.weightedBallMeasure n s`, $s > -1$)
on `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1`. Establishes exact monomial moments
`Complex.monomialWeight n s α` via dimension induction and the Euler Beta--Gamma identity, deduces
the exact Euclidean ball volume $\pi^n / n!$, finiteness for $s > -1$, unitary invariance, and
monomial orthogonality under unitary coordinate rotations.

## Main declarations

* `Complex.normalizedBallVolume`, `Complex.normalizedBallVolume_def`,
  `Complex.volume_euclideanComplex_ball_eq`, `Complex.isProbabilityMeasure_normalizedBallVolume`,
  `Complex.instIsProbabilityMeasureNormalizedBallVolume`,
  `Complex.ae_mem_ball_normalizedBallVolume`: normalized volume probability measure on the unit ball
  in $\mathbb{C}^n$.
* `Complex.weightedBallMeasure`, `Complex.weightedBallMeasure_def`,
  `Complex.weightedBallMeasure_zero`, `Complex.ae_mem_ball_weightedBallMeasure`,
  `Complex.lintegral_weightedBallMeasure_eq`, `Complex.integral_weightedBallMeasure_eq`,
  `Complex.weightedBallMeasure_univ`, `Complex.isFiniteMeasure_weightedBallMeasure`,
  `Complex.instIsFiniteMeasureWeightedBallMeasure`,
  `Complex.aestronglyMeasurable_weightedBallMeasure_of_continuousOn`,
  `Complex.measurePreserving_normalizedBallVolume_of_linearIsometryEquiv`,
  `Complex.measurePreserving_weightedBallMeasure_of_linearIsometryEquiv`: weighted Bergman measure
  on the unit ball, density reduction formulas, finiteness for $s > -1$, and unitary invariance.
* `Complex.monomialWeight`, `Complex.monomialWeight_def`, `Complex.monomialWeight_pos`,
  `Complex.monomialWeight_zero_alpha`, `Complex.lintegral_norm_monomial_sq_volume_ball`,
  `Complex.lintegral_norm_monomial_sq_weightedBallMeasure`,
  `Complex.memLp_monomial_weightedBallMeasure`,
  `Complex.integrable_norm_monomial_sq_weightedBallMeasure`,
  `Complex.integral_norm_monomial_sq_weightedBallMeasure`,
  `Complex.integrable_monomial_mul_conj_weightedBallMeasure`,
  `Complex.integral_monomial_mul_conj_ball_eq_zero`,
  `Complex.integral_monomial_mul_conj_weightedBallMeasure_eq_zero`: exact monomial moments and
  orthogonality.

## References

* Jingbo Xia, Congquan Yan, Danjun Zhao, Jingming Zhu, *Roots and Logarithms of Multipliers*,
  arXiv:2405.14401 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace Complex

/-! ### Normalized Volume and Weighted Bergman Measures on the Unit Ball -/

section MeasureDefs

/-- Normalized Euclidean volume measure on `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1`. -/
noncomputable def normalizedBallVolume (n : ℕ) : Measure (EuclideanSpace ℂ (Fin n)) :=
  (volume (ball (0 : EuclideanSpace ℂ (Fin n)) 1))⁻¹ • volume.restrict (ball 0 1)

/-- Definitional unfolding of `Complex.normalizedBallVolume`. -/
theorem normalizedBallVolume_def (n : ℕ) :
    normalizedBallVolume n =
      (volume (ball (0 : EuclideanSpace ℂ (Fin n)) 1))⁻¹ • volume.restrict (ball 0 1) := by
  rw [normalizedBallVolume]

/-- Standard weighted Bergman measure $\mathrm{d}v_s(z) = (1 - \|z\|^2)^s\,\mathrm{d}v(z)$ on
`Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1`. -/
noncomputable def weightedBallMeasure (n : ℕ) (s : ℝ) : Measure (EuclideanSpace ℂ (Fin n)) :=
  (normalizedBallVolume n).withDensity (fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ s))

/-- Definitional unfolding of `Complex.weightedBallMeasure`. -/
theorem weightedBallMeasure_def (n : ℕ) (s : ℝ) :
    weightedBallMeasure n s =
      (normalizedBallVolume n).withDensity (fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ s)) := by
  rw [weightedBallMeasure]

/-- At weight `s = 0`, `Complex.weightedBallMeasure n 0` equals `Complex.normalizedBallVolume n`. -/
@[simp, grind =]
theorem weightedBallMeasure_zero (n : ℕ) : weightedBallMeasure n 0 = normalizedBallVolume n := by
  rw [weightedBallMeasure_def]; simp

private lemma measurable_ballWeight (n : ℕ) (s : ℝ) :
    Measurable (fun z : EuclideanSpace ℂ (Fin n) ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ s)) :=
  ((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const s).ennreal_ofReal

private lemma one_sub_norm_sq_pos {n : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  have := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]

/-- Almost every point with respect to `Complex.normalizedBallVolume n` lies in `ball 0 1`. -/
theorem ae_mem_ball_normalizedBallVolume (n : ℕ) :
    ∀ᵐ z ∂normalizedBallVolume n, z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
  rw [normalizedBallVolume_def]
  exact Measure.ae_mono' Measure.smul_absolutelyContinuous (ae_restrict_mem measurableSet_ball)

/-- Almost every point with respect to `Complex.weightedBallMeasure n s` lies in `ball 0 1`. -/
theorem ae_mem_ball_weightedBallMeasure (n : ℕ) (s : ℝ) :
    ∀ᵐ z ∂weightedBallMeasure n s, z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
  rw [weightedBallMeasure_def]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_mem_ball_normalizedBallVolume n)

/-- Lebesgue integration against `Complex.weightedBallMeasure n s` equals weighted integration
against `Complex.normalizedBallVolume n`. -/
theorem lintegral_weightedBallMeasure_eq (n : ℕ) (s : ℝ) (f : EuclideanSpace ℂ (Fin n) → ℝ≥0∞) :
    ∫⁻ z, f z ∂weightedBallMeasure n s =
      ∫⁻ z, ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ s) * f z ∂normalizedBallVolume n := by
  rw [weightedBallMeasure_def]
  exact lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_ballWeight n s)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) f

/-- Bochner integration against `Complex.weightedBallMeasure n s` equals weighted integration
against `Complex.normalizedBallVolume n`. -/
theorem integral_weightedBallMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (s : ℝ) (g : EuclideanSpace ℂ (Fin n) → E) :
    ∫ z, g z ∂weightedBallMeasure n s =
      ∫ z, ((1 - ‖z‖ ^ 2) ^ s) • g z ∂normalizedBallVolume n := by
  rw [weightedBallMeasure_def,
    integral_withDensity_eq_integral_toReal_smul (measurable_ballWeight n s)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ((ae_mem_ball_normalizedBallVolume n).mono fun z hz ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (one_sub_norm_sq_pos hz).le _)]

/-- Any continuous function on `ball 0 1` is `AEStronglyMeasurable` w.r.t.
`Complex.weightedBallMeasure n s`. -/
theorem aestronglyMeasurable_weightedBallMeasure_of_continuousOn {E : Type*}
    [NormedAddCommGroup E] {n : ℕ} {s : ℝ} {g : EuclideanSpace ℂ (Fin n) → E}
    (hg : ContinuousOn g (ball (0 : EuclideanSpace ℂ (Fin n)) 1)) :
    AEStronglyMeasurable g (weightedBallMeasure n s) := by
  have hrest : (weightedBallMeasure n s).restrict (ball 0 1) = weightedBallMeasure n s :=
    Measure.restrict_eq_self_of_ae_mem (ae_mem_ball_weightedBallMeasure n s)
  rw [← hrest]; exact hg.aestronglyMeasurable measurableSet_ball

/-- Every `ℝ`-linear isometry equivalence of `EuclideanSpace ℂ (Fin n)` preserves
`Complex.normalizedBallVolume n`. -/
theorem measurePreserving_normalizedBallVolume_of_linearIsometryEquiv {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n)) :
    MeasurePreserving U (normalizedBallVolume n) (normalizedBallVolume n) := by
  refine ⟨U.continuous.measurable, ?_⟩
  rw [normalizedBallVolume_def, Measure.map_smul _ U.continuous.measurable.aemeasurable]
  congr 1; ext t ht
  rw [Measure.map_apply U.continuous.measurable ht,
    Measure.restrict_apply (U.continuous.measurable ht), Measure.restrict_apply ht]
  have hpre : U ⁻¹' (t ∩ ball 0 1) = U ⁻¹' t ∩ ball 0 1 := by ext z; simp
  rw [← hpre, U.measurePreserving.measure_preimage (ht.inter measurableSet_ball).nullMeasurableSet]

/-- Every `ℝ`-linear isometry equivalence of `EuclideanSpace ℂ (Fin n)` preserves
`Complex.weightedBallMeasure n s`. -/
theorem measurePreserving_weightedBallMeasure_of_linearIsometryEquiv {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n)) (s : ℝ) :
    MeasurePreserving U (weightedBallMeasure n s) (weightedBallMeasure n s) := by
  refine ⟨U.continuous.measurable, ?_⟩
  ext t ht
  rw [Measure.map_apply U.continuous.measurable ht, weightedBallMeasure_def,
    withDensity_apply _ (U.continuous.measurable ht), withDensity_apply _ ht,
    ← lintegral_indicator (U.continuous.measurable ht), ← lintegral_indicator ht,
    ← (measurePreserving_normalizedBallVolume_of_linearIsometryEquiv U).lintegral_comp_emb
      U.toHomeomorph.measurableEmbedding
      (t.indicator fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ s))]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : U z ∈ t
  · rw [indicator_of_mem hz, indicator_of_mem (mem_preimage.mpr hz), U.norm_map]
  · rw [indicator_of_notMem hz, indicator_of_notMem (mem_preimage.not.mpr hz)]

end MeasureDefs

/-! ### Exact Monomial Integrals, Ball Volume, and Orthogonality -/

section MonomialIntegrals

/-- Exact weighted $L^2$-norm squared of $z^\alpha$ under `Complex.weightedBallMeasure n s`:
`monomialWeight n s α = n! * (∏ j, (α j)!) * Γ(s + 1) / Γ(n + |α| + s + 1)`. -/
noncomputable def monomialWeight (n : ℕ) (s : ℝ) (α : Fin n → ℕ) : ℝ :=
  (n.factorial : ℝ) * (∏ j, (α j).factorial : ℝ) * Real.Gamma (s + 1) /
    Real.Gamma ((n : ℝ) + (∑ j, α j : ℕ) + s + 1)

/-- Definitional unfolding of `Complex.monomialWeight`. -/
theorem monomialWeight_def (n : ℕ) (s : ℝ) (α : Fin n → ℕ) :
    monomialWeight n s α =
      (n.factorial : ℝ) * (∏ j, (α j).factorial : ℝ) * Real.Gamma (s + 1) /
        Real.Gamma ((n : ℝ) + (∑ j, α j : ℕ) + s + 1) := by
  rw [monomialWeight]

/-- For `-1 < s`, `Complex.monomialWeight n s α` is strictly positive. -/
theorem monomialWeight_pos {n : ℕ} {s : ℝ} (hs : -1 < s) (α : Fin n → ℕ) :
    0 < monomialWeight n s α := by
  rw [monomialWeight_def]
  have h1 : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h2 : 0 < (∏ j : Fin n, (α j).factorial : ℝ) :=
    Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos (α j))
  have h3 : 0 < Real.Gamma (s + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h4 : 0 < Real.Gamma ((n : ℝ) + (∑ j, α j : ℕ) + s + 1) := Real.Gamma_pos_of_pos
    (by linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) (∑ j, α j)])
  positivity

/-- At `α = 0`, `monomialWeight n s 0 = n! * Γ(s + 1) / Γ(n + s + 1)`. -/
@[simp, grind =]
theorem monomialWeight_zero_alpha (n : ℕ) (s : ℝ) :
    monomialWeight n s 0 =
      (n.factorial : ℝ) * Real.Gamma (s + 1) / Real.Gamma ((n : ℝ) + s + 1) := by
  rw [monomialWeight_def]; simp

private lemma lintegral_ball_oneDim_pow_weight (k : ℕ) {a : ℝ} (ha : -1 < a) :
    ∫⁻ z in ball (0 : ℂ) 1, ‖z‖ₑ ^ (2 * k) * ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ a) ∂volume =
      ENNReal.ofReal (Real.pi * (k.factorial : ℝ) * Real.Gamma (a + 1) /
        Real.Gamma ((k : ℝ) + a + 2)) := by
  have ha1 : 0 < a + 1 := by linarith
  have hk1 : 0 < (k : ℝ) + 1 := by positivity
  rw [← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm,
    polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
  swap
  · refine ((continuous_fst.measurable.ennreal_ofReal).mul ?_).aemeasurable
    have hmeas : Measurable (fun z : ℂ ↦ ‖z‖ₑ ^ (2 * k) * ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ a)) :=
      (continuous_eNorm.measurable.pow_const (2 * k)).mul
        (((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const a).ennreal_ofReal)
    exact (hmeas.indicator measurableSet_ball).comp
      (Complex.equivRealProdCLM.symm.continuous.comp continuous_polarCoord_symm).measurable
  have hinner : ∀ r ∈ Ioi (0 : ℝ),
      ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal r • (ball (0 : ℂ) 1).indicator
            (fun z ↦ ‖z‖ₑ ^ (2 * k) * ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ a))
            (Complex.polarCoord.symm (r, θ)) =
        (Ioo (0 : ℝ) 1).indicator (fun r ↦ ENNReal.ofReal Real.pi *
          (ENNReal.ofReal (2 * r) * ENNReal.ofReal ((r ^ 2) ^ k * (1 - r ^ 2) ^ a))) r := by
    intro r hr
    have hr0 : 0 < r := hr
    have hnorm : ∀ θ : ℝ, ‖Complex.polarCoord.symm (r, θ)‖ = r := fun θ ↦ by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr0]
    by_cases hr1 : r < 1
    · have hcongr : ∀ θ : ℝ,
          ENNReal.ofReal r • (ball (0 : ℂ) 1).indicator
            (fun z ↦ ‖z‖ₑ ^ (2 * k) * ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ a))
            (Complex.polarCoord.symm (r, θ)) =
            ENNReal.ofReal (r * ((r ^ 2) ^ k * (1 - r ^ 2) ^ a)) := fun θ ↦ by
        rw [smul_eq_mul, indicator_of_mem (by rw [mem_ball_zero_iff, hnorm]; exact hr1),
          ← ofReal_norm, hnorm, ← ENNReal.ofReal_pow hr0.le,
          ← ENNReal.ofReal_mul (pow_nonneg hr0.le _), ← ENNReal.ofReal_mul hr0.le, pow_mul]
      simp_rw [hcongr, setLIntegral_const, Real.volume_Ioo,
        show Real.pi - -Real.pi = 2 * Real.pi by ring]
      rw [indicator_of_mem (mem_Ioo.mpr ⟨hr0, hr1⟩),
        ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * r),
        ← ENNReal.ofReal_mul Real.pi_pos.le,
        ← ENNReal.ofReal_mul (mul_nonneg hr0.le (mul_nonneg (pow_nonneg (sq_nonneg r) k)
          (Real.rpow_nonneg (by nlinarith) a)))]
      congr 1; ring
    · have hnot : ∀ θ : ℝ, Complex.polarCoord.symm (r, θ) ∉ ball (0 : ℂ) 1 := fun θ h ↦ by
        rw [mem_ball_zero_iff, hnorm θ] at h; exact hr1 h
      have hz : ∀ θ : ℝ, ENNReal.ofReal r • (ball (0 : ℂ) 1).indicator
          (fun z ↦ ‖z‖ₑ ^ (2 * k) * ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ a))
          (Complex.polarCoord.symm (r, θ)) = 0 := fun θ ↦ by
        rw [indicator_of_notMem (hnot θ), smul_zero]
      simp_rw [hz, lintegral_zero, indicator_of_notMem (fun h : r ∈ Ioo (0 : ℝ) 1 ↦ hr1 h.2)]
  have hmr : Measurable (fun r : ℝ ↦
      ENNReal.ofReal (2 * r) * ENNReal.ofReal ((r ^ 2) ^ k * (1 - r ^ 2) ^ a)) :=
    ((continuous_const.mul continuous_id).measurable.ennreal_ofReal).mul
      ((((continuous_pow 2).pow k).measurable.mul
        ((continuous_const.sub (continuous_pow 2)).measurable.pow_const a)).ennreal_ofReal)
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner, lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self, lintegral_const_mul _ hmr]
  have himg : (fun r : ℝ ↦ r ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext t; constructor
    · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩; exact ⟨sq_pos_of_pos hr0, by nlinarith⟩
    · rintro ⟨ht0, ht1⟩
      exact ⟨Real.sqrt t, ⟨Real.sqrt_pos.mpr ht0,
        Real.sqrt_one ▸ Real.sqrt_lt_sqrt ht0.le ht1⟩, Real.sq_sqrt ht0.le⟩
  have hsub : ∫⁻ r in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (2 * r) * ENNReal.ofReal ((r ^ 2) ^ k * (1 - r ^ 2) ^ a) =
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ k * (1 - t) ^ a) := by
    have hinj : InjOn (fun r : ℝ ↦ r ^ 2) (Ioo (0 : ℝ) 1) := fun x hx y hy hxy ↦ by
      dsimp at hxy; nlinarith [hx.1, hy.1]
    have hch := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
      (fun r _ ↦ (by simpa using hasDerivAt_pow 2 r :
        HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r).hasDerivWithinAt)
      hinj (fun t ↦ ENNReal.ofReal (t ^ k * (1 - t) ^ a))
    rw [himg] at hch; rw [hch]
    exact setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
      rw [abs_of_pos (by linarith [hr.1])]
  rw [hsub]
  let u : ℂ := ((k : ℝ) + 1 : ℝ); let v : ℂ := (a + 1 : ℝ)
  have hu : 0 < u.re := by simpa [u] using hk1
  have hv : 0 < v.re := by simpa [v] using ha1
  have hconv : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (u - 1) * (1 - (t : ℂ)) ^ (v - 1))
      (Ioo (0 : ℝ) 1) volume := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact Complex.betaIntegral_convergent hu hv
  have hre_eq : ∀ t ∈ Ioo (0 : ℝ) 1,
      ((t : ℂ) ^ (u - 1) * (1 - (t : ℂ)) ^ (v - 1)).re = t ^ k * (1 - t) ^ a := by
    rintro t ⟨ht0, ht1⟩
    rw [show u - 1 = ((k : ℝ) : ℂ) by simp [u], show v - 1 = (a : ℂ) by simp [v],
      ← Complex.ofReal_cpow ht0.le, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_cpow (sub_pos.mpr ht1).le, ← Complex.ofReal_mul, Complex.ofReal_re,
      Real.rpow_natCast]
  have hint_real : IntegrableOn (fun t : ℝ ↦ t ^ k * (1 - t) ^ a) (Ioo (0 : ℝ) 1) volume :=
    (Complex.reCLM.integrable_comp hconv).congr
      (ae_restrict_of_forall_mem measurableSet_Ioo hre_eq)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_real
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ⟨ht0, ht1⟩ ↦
        mul_nonneg (pow_nonneg ht0.le k) (Real.rpow_nonneg (sub_pos.mpr ht1).le a))]
  have hint_eq : ∫ t in Ioo (0 : ℝ) 1, t ^ k * (1 - t) ^ a = (Complex.betaIntegral u v).re := by
    rw [Complex.betaIntegral, ← Complex.reCLM_apply,
      ← Complex.reCLM.intervalIntegral_comp_comm (Complex.betaIntegral_convergent hu hv),
      intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact (setIntegral_congr_fun measurableSet_Ioo hre_eq).symm
  rw [hint_eq, Complex.betaIntegral_eq_Gamma_mul_div u v hu hv,
    show u + v = (((k : ℝ) + a + 2 : ℝ) : ℂ) by simp [u, v]; ring,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_div, Complex.ofReal_re, Real.Gamma_nat_eq_factorial,
    ← ENNReal.ofReal_mul Real.pi_pos.le]
  congr 1; ring

private lemma volume_euclideanComplex_fin_zero :
    (volume : Measure (EuclideanSpace ℂ (Fin 0))) = Measure.dirac 0 := by
  let e : EuclideanSpace ℂ (Fin 0) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 0) :=
    { toFun := fun _ ↦ 0, invFun := fun _ ↦ 0, map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp, left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _
      norm_map' := fun x ↦ by
        change ‖(0 : EuclideanSpace ℝ (Fin 0))‖ = ‖x‖
        rw [Subsingleton.elim x 0, norm_zero, norm_zero] }
  rw [← e.symm.measurePreserving.map_eq, volume_euclideanSpace_eq_dirac,
    Measure.map_dirac' e.symm.continuous.measurable]
  rfl

private noncomputable def splitEuclideanComplex (n : ℕ) :
    EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℂ × EuclideanSpace ℂ (Fin n)) where
  toFun z := WithLp.toLp 2 (z 0, WithLp.toLp 2 (fun i : Fin n ↦ z i.succ))
  invFun p := WithLp.toLp 2 (Fin.cons p.ofLp.1 (fun i : Fin n ↦ p.ofLp.2 i))
  map_add' _ _ := WithLp.ofLp_injective 2 (by ext <;> rfl)
  map_smul' _ _ := WithLp.ofLp_injective 2 (by ext <;> rfl)
  left_inv z := by ext j; refine Fin.cases ?_ ?_ j <;> simp
  right_inv _ := WithLp.ofLp_injective 2 (by ext i <;> simp)
  norm_map' z := by
    change ‖WithLp.toLp 2 (z 0, WithLp.toLp 2 (fun i : Fin n ↦ z i.succ))‖ = ‖z‖
    have hsq : ‖WithLp.toLp 2 (z 0, WithLp.toLp 2 (fun i : Fin n ↦ z i.succ))‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_succ]; rfl
    nlinarith [norm_nonneg z,
      norm_nonneg (WithLp.toLp 2 (z 0, WithLp.toLp 2 (fun i : Fin n ↦ z i.succ)))]

private lemma finrank_real_euclideanComplex (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
  have h := Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n))
  rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin] at h; exact h.symm

private lemma continuous_ball_monomial {n : ℕ} (α : Fin n → ℕ) :
    Continuous (fun z : EuclideanSpace ℂ (Fin n) ↦ ∏ j, z j ^ α j) := by
  fun_prop

/-- **Exact monomial weighted volume integral on the complex unit ball.** -/
theorem lintegral_norm_monomial_sq_volume_ball (n : ℕ) {s : ℝ} (hs : -1 < s) (α : Fin n → ℕ) :
    ∫⁻ z in ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        ‖∏ j, z j ^ α j‖ₑ ^ 2 * ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ s) ∂volume =
      ENNReal.ofReal (Real.pi ^ n * (∏ j, (α j).factorial : ℝ) * Real.Gamma (s + 1) /
        Real.Gamma ((n : ℝ) + (∑ j, α j : ℕ) + s + 1)) := by
  induction n generalizing s with
  | zero =>
    have hm0 : Measurable ((ball (0 : EuclideanSpace ℂ (Fin 0)) 1).indicator
        (fun z ↦ ‖∏ j, z j ^ α j‖ₑ ^ 2 * ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ s))) :=
      (((continuous_ball_monomial α).eNorm.measurable.pow_const 2).mul
        (measurable_ballWeight 0 s)).indicator measurableSet_ball
    rw [volume_euclideanComplex_fin_zero, ← lintegral_indicator measurableSet_ball,
      lintegral_dirac' _ hm0, indicator_of_mem (mem_ball_self zero_lt_one)]
    have hGs : Real.Gamma (s + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    simp [div_self hGs]
  | succ n ih =>
    let k : ℕ := α 0
    let β : Fin n → ℕ := fun i ↦ α i.succ
    let φ : EuclideanSpace ℂ (Fin (n + 1)) ≃ᵐ ℂ × EuclideanSpace ℂ (Fin n) :=
      (splitEuclideanComplex n).toMeasurableEquiv.trans
        (MeasurableEquiv.toLp 2 (ℂ × EuclideanSpace ℂ (Fin n))).symm
    have hφ_mp : MeasurePreserving φ volume volume :=
      (splitEuclideanComplex n).measurePreserving.trans
        (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℂ (EuclideanSpace ℂ (Fin n)))
    have hnorm_symm : ∀ (z₀ : ℂ) (w : EuclideanSpace ℂ (Fin n)),
        ‖φ.symm (z₀, w)‖ ^ 2 = ‖z₀‖ ^ 2 + ‖w‖ ^ 2 := fun z₀ w ↦ by
      have h1 : ‖φ.symm (z₀, w)‖ = ‖WithLp.toLp 2 (z₀, w)‖ := by simp [φ]
      rw [h1, WithLp.prod_norm_sq_eq_of_L2]; rfl
    let F : EuclideanSpace ℂ (Fin (n + 1)) → ℝ≥0∞ := (ball 0 1).indicator
      (fun z ↦ ‖∏ j, z j ^ α j‖ₑ ^ 2 * ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ s))
    have hF_meas : Measurable F :=
      (((continuous_ball_monomial α).eNorm.measurable.pow_const 2).mul
        (measurable_ballWeight (n + 1) s)).indicator measurableSet_ball
    rw [← lintegral_indicator measurableSet_ball,
      ← hφ_mp.symm.lintegral_comp_emb φ.symm.measurableEmbedding]
    change ∫⁻ p : ℂ × EuclideanSpace ℂ (Fin n), (F ∘ φ.symm) p ∂(volume.prod volume) = _
    rw [lintegral_prod _ (hF_meas.comp φ.symm.measurable).aemeasurable]
    let a : ℝ := (n : ℝ) + (∑ i, β i : ℕ) + s
    have ha : -1 < a := by
      dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) (∑ i, β i)]
    let I_n : ℝ≥0∞ := ENNReal.ofReal (Real.pi ^ n * (∏ i, (β i).factorial : ℝ) *
      Real.Gamma (s + 1) / Real.Gamma ((n : ℝ) + (∑ i, β i : ℕ) + s + 1))
    have hinner : ∀ z₀ : ℂ, ∫⁻ w : EuclideanSpace ℂ (Fin n), (F ∘ φ.symm) (z₀, w) ∂volume =
        (ball (0 : ℂ) 1).indicator
          (fun z₀ ↦ (‖z₀‖ₑ ^ (2 * k) * ENNReal.ofReal ((1 - ‖z₀‖ ^ 2) ^ a)) * I_n) z₀ := by
      intro z₀; by_cases hz₀ : z₀ ∈ ball (0 : ℂ) 1
      · rw [indicator_of_mem hz₀]
        have h1z : 0 < 1 - ‖z₀‖ ^ 2 := by
          have := mem_ball_zero_iff.mp hz₀; nlinarith [norm_nonneg z₀]
        let ρ : ℝ := Real.sqrt (1 - ‖z₀‖ ^ 2)
        have hρ0 : 0 < ρ := Real.sqrt_pos.mpr h1z
        have hρ2 : ρ ^ 2 = 1 - ‖z₀‖ ^ 2 := Real.sq_sqrt h1z.le
        have hscale : ∫⁻ w, (F ∘ φ.symm) (z₀, w) ∂volume =
            ENNReal.ofReal (ρ ^ (2 * n)) * ∫⁻ u, (F ∘ φ.symm) (z₀, ρ • u) ∂volume := by
          have hsmul :=
            Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℂ (Fin n))) hρ0.ne'
          rw [finrank_real_euclideanComplex n, abs_of_pos (inv_pos.mpr (pow_pos hρ0 _))] at hsmul
          rw [show (∫⁻ u, (F ∘ φ.symm) (z₀, ρ • u) ∂volume) =
              ∫⁻ w, (F ∘ φ.symm) (z₀, w) ∂Measure.map (ρ • ·) volume from
              (lintegral_map (hF_meas.comp (φ.symm.measurable.comp measurable_prodMk_left))
                (measurable_const_smul ρ)).symm,
            hsmul, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
            ← ENNReal.ofReal_mul (pow_nonneg hρ0.le _), mul_inv_cancel₀ (pow_ne_zero _ hρ0.ne'),
            ENNReal.ofReal_one, one_mul]
        rw [hscale]
        have hpt : ∀ u : EuclideanSpace ℂ (Fin n), (F ∘ φ.symm) (z₀, ρ • u) =
            (‖z₀‖ₑ ^ (2 * k) * ENNReal.ofReal ((1 - ‖z₀‖ ^ 2) ^ ((∑ i, β i : ℕ) + s))) *
              (ball (0 : EuclideanSpace ℂ (Fin n)) 1).indicator
                (fun u ↦ ‖∏ i, u i ^ β i‖ₑ ^ 2 * ENNReal.ofReal ((1 - ‖u‖ ^ 2) ^ s)) u := by
          intro u
          have hsub_u : 1 - ‖φ.symm (z₀, ρ • u)‖ ^ 2 = (1 - ‖z₀‖ ^ 2) * (1 - ‖u‖ ^ 2) := by
            rw [hnorm_symm, norm_smul, Real.norm_of_nonneg hρ0.le, mul_pow, hρ2]; ring
          have hmem : φ.symm (z₀, ρ • u) ∈ ball 0 1 ↔ u ∈ ball 0 1 := by
            simp only [mem_ball_zero_iff]; constructor <;> intro h
            · have : 0 < (1 - ‖z₀‖ ^ 2) * (1 - ‖u‖ ^ 2) := by
                rw [← hsub_u]; nlinarith [norm_nonneg (φ.symm (z₀, ρ • u))]
              have : 0 < 1 - ‖u‖ ^ 2 := pos_of_mul_pos_right this h1z.le
              nlinarith [norm_nonneg u]
            · have : 0 < 1 - ‖φ.symm (z₀, ρ • u)‖ ^ 2 := by
                rw [hsub_u]; exact mul_pos h1z (by nlinarith [norm_nonneg u])
              nlinarith [norm_nonneg (φ.symm (z₀, ρ • u))]
          by_cases hu : u ∈ ball 0 1
          · have h1u := one_sub_norm_sq_pos hu
            dsimp only [F, Function.comp_apply]
            rw [indicator_of_mem (hmem.mpr hu), indicator_of_mem hu, hsub_u,
              Real.mul_rpow h1z.le h1u.le, ENNReal.ofReal_mul (Real.rpow_nonneg h1z.le _)]
            have hpr : (∏ j : Fin (n + 1), (φ.symm (z₀, ρ • u)) j ^ α j) =
                z₀ ^ k * ((ρ : ℂ) ^ (∑ i, β i) * ∏ i : Fin n, u i ^ β i) := by
              rw [Fin.prod_univ_succ]; congr 1
              change (∏ i : Fin n, ((ρ : ℂ) * u i) ^ β i) = _
              simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
            have hρ_enorm : ‖(ρ : ℂ)‖ₑ ^ ((∑ i, β i) * 2) =
                ENNReal.ofReal ((1 - ‖z₀‖ ^ 2) ^ (∑ i, β i)) := by
              rw [← ofReal_norm, Complex.norm_of_nonneg hρ0.le, ← ENNReal.ofReal_pow hρ0.le,
                mul_comm, pow_mul, hρ2]
            rw [hpr, eNorm_mul, eNorm_mul, mul_pow, mul_pow, eNorm_pow, eNorm_pow, ← pow_mul,
              ← pow_mul, hρ_enorm, Real.rpow_add h1z, Real.rpow_natCast,
              ENNReal.ofReal_mul (pow_nonneg h1z.le _), mul_comm k 2]
            ring
          · dsimp only [F, Function.comp_apply]
            rw [indicator_of_notMem (mt hmem.mp hu), indicator_of_notMem hu, mul_zero]
        simp_rw [hpt]
        have hmβ : Measurable ((ball (0 : EuclideanSpace ℂ (Fin n)) 1).indicator
            (fun u ↦ ‖∏ i, u i ^ β i‖ₑ ^ 2 * ENNReal.ofReal ((1 - ‖u‖ ^ 2) ^ s))) :=
          (((continuous_ball_monomial β).eNorm.measurable.pow_const 2).mul
            (measurable_ballWeight n s)).indicator measurableSet_ball
        rw [lintegral_const_mul _ hmβ, lintegral_indicator measurableSet_ball, ih hs β, ← mul_assoc]
        congr 1
        rw [pow_mul, hρ2, mul_left_comm, ← ENNReal.ofReal_mul (pow_nonneg h1z.le _),
          show (1 - ‖z₀‖ ^ 2) ^ n * (1 - ‖z₀‖ ^ 2) ^ ((∑ i, β i : ℕ) + s) = (1 - ‖z₀‖ ^ 2) ^ a by
            dsimp [a]; rw [← Real.rpow_natCast (1 - ‖z₀‖ ^ 2) n, ← Real.rpow_add h1z, add_assoc]]
      · rw [indicator_of_notMem hz₀]
        have hzero : ∀ w, (F ∘ φ.symm) (z₀, w) = 0 := fun w ↦ by
          dsimp [F]; refine indicator_of_notMem (fun hm ↦ hz₀ ?_) _
          rw [mem_ball_zero_iff] at hm ⊢
          have : ‖z₀‖ ^ 2 + ‖w‖ ^ 2 < 1 := by
            rw [← hnorm_symm]; nlinarith [norm_nonneg (φ.symm (z₀, w))]
          nlinarith [norm_nonneg z₀, sq_nonneg ‖w‖]
        simp_rw [hzero]; simp
    simp_rw [hinner]
    have hma : Measurable (fun z₀ : ℂ ↦ ‖z₀‖ₑ ^ (2 * k) * ENNReal.ofReal ((1 - ‖z₀‖ ^ 2) ^ a)) :=
      (continuous_eNorm.measurable.pow_const (2 * k)).mul
        (((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const a).ennreal_ofReal)
    rw [lintegral_indicator measurableSet_ball, lintegral_mul_const _ hma,
      lintegral_ball_oneDim_pow_weight k ha]
    have hGa : 0 < Real.Gamma (a + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hGka : 0 < Real.Gamma ((k : ℝ) + a + 2) :=
      Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hsum : ((n + 1 : ℕ) : ℝ) + (∑ j : Fin (n + 1), α j : ℕ) + s + 1 = (k : ℝ) + a + 2 := by
      rw [Fin.sum_univ_succ]; dsimp [a, k, β]; push_cast; ring
    have hprod : (∏ j : Fin (n + 1), (α j).factorial : ℝ) =
        (k.factorial : ℝ) * (∏ i : Fin n, (β i).factorial : ℝ) := by
      rw [Fin.prod_univ_succ]
    rw [show (n : ℝ) + (∑ i, β i : ℕ) + s + 1 = a + 1 from rfl, hsum, hprod, pow_succ']
    field_simp [hGa.ne']

/-- **Exact Euclidean volume of the unit ball in $\mathbb{C}^n$**: `π^n / n!`. -/
theorem volume_euclideanComplex_ball_eq (n : ℕ) :
    volume (ball (0 : EuclideanSpace ℂ (Fin n)) 1) =
      ENNReal.ofReal (Real.pi ^ n / (n.factorial : ℝ)) := by
  have h := lintegral_norm_monomial_sq_volume_ball n (s := 0) (by norm_num) (0 : Fin n → ℕ)
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, eNorm_one, one_pow, Real.rpow_zero,
    ENNReal.ofReal_one, mul_one, setLIntegral_one, Nat.factorial_zero, Nat.cast_one,
    Finset.sum_const_zero, Nat.cast_zero, add_zero, zero_add, Real.Gamma_one,
    Real.Gamma_nat_eq_factorial] at h
  exact h

/-- `Complex.normalizedBallVolume n` is a probability measure on `EuclideanSpace ℂ (Fin n)`. -/
theorem isProbabilityMeasure_normalizedBallVolume (n : ℕ) :
    IsProbabilityMeasure (normalizedBallVolume n) := by
  refine ⟨?_⟩
  rw [normalizedBallVolume_def, _root_.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    volume_euclideanComplex_ball_eq]
  have hpos : 0 < Real.pi ^ n / (n.factorial : ℝ) :=
    div_pos (pow_pos Real.pi_pos n) (Nat.cast_pos.mpr (Nat.factorial_pos n))
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top

/-- Typeclass instance witnessing that `Complex.normalizedBallVolume n` is a probability measure. -/
instance instIsProbabilityMeasureNormalizedBallVolume (n : ℕ) :
    IsProbabilityMeasure (normalizedBallVolume n) :=
  isProbabilityMeasure_normalizedBallVolume n

/-- **Exact monomial $L^2$-moment against `Complex.weightedBallMeasure n s`**:
`∫⁻ z, ‖∏ j, z j ^ α j‖ₑ ^ 2 ∂weightedBallMeasure n s = ENNReal.ofReal (monomialWeight n s α)`. -/
theorem lintegral_norm_monomial_sq_weightedBallMeasure (n : ℕ) {s : ℝ} (hs : -1 < s)
    (α : Fin n → ℕ) :
    ∫⁻ z, ‖∏ j, z j ^ α j‖ₑ ^ 2 ∂weightedBallMeasure n s =
      ENNReal.ofReal (monomialWeight n s α) := by
  rw [lintegral_weightedBallMeasure_eq, normalizedBallVolume_def, lintegral_smul_measure,
    smul_eq_mul, setLIntegral_congr_fun measurableSet_ball (fun _ _ ↦ mul_comm _ _),
    lintegral_norm_monomial_sq_volume_ball n hs α, volume_euclideanComplex_ball_eq]
  have hvol : 0 < Real.pi ^ n / (n.factorial : ℝ) :=
    div_pos (pow_pos Real.pi_pos n) (Nat.cast_pos.mpr (Nat.factorial_pos n))
  rw [← ENNReal.ofReal_inv_of_pos hvol, ← ENNReal.ofReal_mul (inv_nonneg.mpr hvol.le),
    monomialWeight_def]
  congr 1
  field_simp [(pow_pos Real.pi_pos n).ne', (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne']

/-- Total mass of `Complex.weightedBallMeasure n s` for `-1 < s`. -/
theorem weightedBallMeasure_univ {n : ℕ} {s : ℝ} (hs : -1 < s) :
    weightedBallMeasure n s Set.univ = ENNReal.ofReal (monomialWeight n s 0) := by
  simpa using lintegral_norm_monomial_sq_weightedBallMeasure n hs (0 : Fin n → ℕ)

/-- `Complex.weightedBallMeasure n s` is a finite measure whenever `-1 < s`. -/
theorem isFiniteMeasure_weightedBallMeasure {n : ℕ} {s : ℝ} (hs : -1 < s) :
    IsFiniteMeasure (weightedBallMeasure n s) :=
  ⟨by rw [weightedBallMeasure_univ hs]; exact ENNReal.ofReal_lt_top⟩

/-- Typeclass instance witnessing that `Complex.weightedBallMeasure n s` is finite for
`[Fact (-1 < s)]`. -/
instance instIsFiniteMeasureWeightedBallMeasure (n : ℕ) (s : ℝ) [Fact (-1 < s)] :
    IsFiniteMeasure (weightedBallMeasure n s) :=
  isFiniteMeasure_weightedBallMeasure Fact.out

/-- Every monomial `z ↦ ∏ j, z j ^ α j` belongs to `L²(weightedBallMeasure n s)` for `-1 < s`. -/
theorem memLp_monomial_weightedBallMeasure {n : ℕ} {s : ℝ} (hs : -1 < s) (α : Fin n → ℕ) :
    MemLp (fun z : EuclideanSpace ℂ (Fin n) ↦ ∏ j, z j ^ α j) 2 (weightedBallMeasure n s) := by
  have : IsFiniteMeasure (weightedBallMeasure n s) := isFiniteMeasure_weightedBallMeasure hs
  refine MemLp.of_bound (continuous_ball_monomial α).aestronglyMeasurable 1 ?_
  filter_upwards [ae_mem_ball_weightedBallMeasure n s] with z hz
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) ((PiLp.norm_apply_le z j).trans (mem_ball_zero_iff.mp hz).le)

/-- For `-1 < s`, `z ↦ ‖∏ j, z j ^ α j‖ ^ 2` is integrable against `weightedBallMeasure n s`. -/
theorem integrable_norm_monomial_sq_weightedBallMeasure {n : ℕ} {s : ℝ} (hs : -1 < s)
    (α : Fin n → ℕ) :
    Integrable (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖∏ j, z j ^ α j‖ ^ 2)
      (weightedBallMeasure n s) :=
  (memLp_monomial_weightedBallMeasure hs α).integrable_norm_pow (by norm_num)

/-- Exact Bochner $L^2$-moment of a monomial against `Complex.weightedBallMeasure n s`. -/
theorem integral_norm_monomial_sq_weightedBallMeasure (n : ℕ) {s : ℝ} (hs : -1 < s)
    (α : Fin n → ℕ) :
    ∫ z : EuclideanSpace ℂ (Fin n), ‖∏ j, z j ^ α j‖ ^ 2 ∂weightedBallMeasure n s =
      monomialWeight n s α := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (integrable_norm_monomial_sq_weightedBallMeasure hs α).aestronglyMeasurable,
    show (∫⁻ z, ENNReal.ofReal (‖∏ j, z j ^ α j‖ ^ 2) ∂weightedBallMeasure n s) =
      ∫⁻ z, ‖∏ j, z j ^ α j‖ₑ ^ 2 ∂weightedBallMeasure n s from
      lintegral_congr fun z ↦ by rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)],
    lintegral_norm_monomial_sq_weightedBallMeasure n hs α,
    ENNReal.toReal_ofReal (monomialWeight_pos hs α).le]

/-- For `-1 < s`, `(∏ j, z j ^ α j) * conj (∏ j, z j ^ β j)` is integrable against
`Complex.weightedBallMeasure n s`. -/
theorem integrable_monomial_mul_conj_weightedBallMeasure {n : ℕ} {s : ℝ} (hs : -1 < s)
    (α β : Fin n → ℕ) :
    Integrable (fun z : EuclideanSpace ℂ (Fin n) ↦
      (∏ j, z j ^ α j) * (starRingEnd ℂ) (∏ j, z j ^ β j)) (weightedBallMeasure n s) := by
  have h1 := memLp_monomial_weightedBallMeasure hs α
  have h2 := memLp_monomial_weightedBallMeasure hs β
  exact h1.integrable_mul <| MemLp.of_le_mul h2 (c := 1)
    (Complex.continuous_conj.comp_aestronglyMeasurable h2.aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ by simp)

private noncomputable def coordRotation {n : ℕ} (j₀ : Fin n) (θ : ℝ) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) where
  toFun z := WithLp.toLp 2 (fun j ↦
    if j = j₀ then Complex.exp ((θ : ℂ) * Complex.I) * z j else z j)
  invFun z := WithLp.toLp 2 (fun j ↦
    if j = j₀ then Complex.exp ((-(θ : ℂ)) * Complex.I) * z j else z j)
  map_add' x y := by ext j; by_cases h : j = j₀ <;> simp [h, mul_add]
  map_smul' r x := by ext j; by_cases h : j = j₀ <;> simp [h, Complex.real_smul]; ring
  left_inv z := by
    ext j; by_cases h : j = j₀
    · simp only [h, ↓reduceIte, ← mul_assoc, ← Complex.exp_add]
      rw [show (-(θ : ℂ)) * Complex.I + (θ : ℂ) * Complex.I = 0 by ring, Complex.exp_zero, one_mul]
    · simp [h]
  right_inv z := by
    ext j; by_cases h : j = j₀
    · simp only [h, ↓reduceIte, ← mul_assoc, ← Complex.exp_add]
      rw [show (θ : ℂ) * Complex.I + (-(θ : ℂ)) * Complex.I = 0 by ring, Complex.exp_zero, one_mul]
    · simp [h]
  norm_map' z := by
    let w : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun j ↦
      if j = j₀ then Complex.exp ((θ : ℂ) * Complex.I) * z j else z j)
    change ‖w‖ = ‖z‖
    have hsq : ‖w‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : j = j₀ <;> simp [w, h, Complex.norm_exp_ofReal_mul_I]
    nlinarith [norm_nonneg z, norm_nonneg w]

/-- **Monomial orthogonality on any ball `ball 0 r` (`α ≠ β`)**. -/
theorem integral_monomial_mul_conj_ball_eq_zero {n : ℕ} (s r : ℝ) {α β : Fin n → ℕ}
    (hαβ : α ≠ β) :
    ∫ z in ball (0 : EuclideanSpace ℂ (Fin n)) r,
        (∏ j, z j ^ α j) * (starRingEnd ℂ) (∏ j, z j ^ β j) ∂weightedBallMeasure n s = 0 := by
  classical
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, α j₀ ≠ β j₀ := Function.ne_iff.mp hαβ
  let d : ℝ := (α j₀ : ℝ) - (β j₀ : ℝ)
  have hd : d ≠ 0 := fun h ↦ hj₀ (by exact_mod_cast sub_eq_zero.mp h)
  let θ : ℝ := Real.pi / d
  let U := coordRotation j₀ θ
  let f : EuclideanSpace ℂ (Fin n) → ℂ := fun z ↦
    (∏ j, z j ^ α j) * (starRingEnd ℂ) (∏ j, z j ^ β j)
  have hpre : U ⁻¹' ball 0 r = ball 0 r := by ext z; simp
  have hcomp : ∫ z in ball 0 r, f (U z) ∂weightedBallMeasure n s =
      ∫ z in ball 0 r, f z ∂weightedBallMeasure n s := by
    nth_rw 1 [← hpre]
    have hmp := measurePreserving_weightedBallMeasure_of_linearIsometryEquiv U s
    exact hmp.setIntegral_preimage_emb U.toHomeomorph.measurableEmbedding f (ball 0 r)
  have hprod : ∀ (z : EuclideanSpace ℂ (Fin n)) (γ : Fin n → ℕ),
      (∏ j, (U z) j ^ γ j) =
        Complex.exp (((γ j₀ : ℝ) * θ : ℝ) * Complex.I) * ∏ j, z j ^ γ j := fun z γ ↦ by
    have h1 : ∀ j : Fin n, (U z) j ^ γ j =
        (if j = j₀ then Complex.exp ((θ : ℂ) * Complex.I) ^ γ j₀ else 1) * z j ^ γ j := fun j ↦ by
      by_cases h : j = j₀
      · subst h; simp [U, coordRotation, mul_pow]
      · simp [U, coordRotation, h]
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, ← exp_natCast_mul]
    congr 2; push_cast; ring
  have hneg : ∀ z, f (U z) = -f z := fun z ↦ by
    dsimp only [f]
    rw [hprod z α, hprod z β, map_mul, ← Complex.exp_conj]
    have hcj : (starRingEnd ℂ) (((β j₀ : ℝ) * θ : ℝ) * Complex.I) =
        -((β j₀ : ℝ) * θ : ℝ) * Complex.I := by simp [Complex.conj_ofReal]
    rw [hcj]
    have hpi : ((α j₀ : ℝ) * θ : ℝ) - ((β j₀ : ℝ) * θ : ℝ) = Real.pi := by
      have : d * θ = Real.pi := mul_div_cancel₀ Real.pi hd
      linarith [show d * θ = (α j₀ : ℝ) * θ - (β j₀ : ℝ) * θ by dsimp [d]; ring]
    calc
      Complex.exp (((α j₀ : ℝ) * θ : ℝ) * Complex.I) * (∏ j, z j ^ α j) *
          (Complex.exp (-((β j₀ : ℝ) * θ : ℝ) * Complex.I) * (starRingEnd ℂ) (∏ j, z j ^ β j))
          = Complex.exp ((((α j₀ : ℝ) * θ - (β j₀ : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
              ((∏ j, z j ^ α j) * (starRingEnd ℂ) (∏ j, z j ^ β j)) := by
            rw [show ((((α j₀ : ℝ) * θ - (β j₀ : ℝ) * θ : ℝ) : ℂ) * Complex.I) =
              (((α j₀ : ℝ) * θ : ℝ) * Complex.I) + (-((β j₀ : ℝ) * θ : ℝ) * Complex.I) by
                push_cast; ring, Complex.exp_add]; ring
      _ = -((∏ j, z j ^ α j) * (starRingEnd ℂ) (∏ j, z j ^ β j)) := by
            rw [hpi, Complex.exp_pi_mul_I, neg_one_mul]
  have heq : (∫ z in ball 0 r, f z ∂weightedBallMeasure n s) =
      -(∫ z in ball 0 r, f z ∂weightedBallMeasure n s) := by
    calc ∫ z in ball 0 r, f z ∂weightedBallMeasure n s
        = ∫ z in ball 0 r, f (U z) ∂weightedBallMeasure n s := hcomp.symm
      _ = ∫ z in ball 0 r, -f z ∂weightedBallMeasure n s := by simp_rw [hneg]
      _ = -(∫ z in ball 0 r, f z ∂weightedBallMeasure n s) := integral_neg _
  have h2 : (2 : ℂ) * (∫ z in ball 0 r, f z ∂weightedBallMeasure n s) = 0 := by
    linear_combination heq
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Monomial orthogonality against `Complex.weightedBallMeasure n s` (`α ≠ β`)**. -/
theorem integral_monomial_mul_conj_weightedBallMeasure_eq_zero {n : ℕ} (s : ℝ)
    {α β : Fin n → ℕ} (hαβ : α ≠ β) :
    ∫ z : EuclideanSpace ℂ (Fin n),
        (∏ j, z j ^ α j) * (starRingEnd ℂ) (∏ j, z j ^ β j) ∂weightedBallMeasure n s = 0 := by
  have hrest : (weightedBallMeasure n s).restrict (ball 0 1) = weightedBallMeasure n s :=
    Measure.restrict_eq_self_of_ae_mem (ae_mem_ball_weightedBallMeasure n s)
  simpa only [hrest] using integral_monomial_mul_conj_ball_eq_zero s 1 hαβ

end MonomialIntegrals

end Complex

