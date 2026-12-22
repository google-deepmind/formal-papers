module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.RepresentationTheory.Compact.Haar

import PaperLib.Analysis.MvPolynomial.SchurOrthogonality
import PaperLib.Probability.Concentration.JohnsonLindenstrauss
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Probability.Concentration.SubgaussianTail
import TauCeti.Probability.Moments.SubGaussian.Gaussian.Real

/-!
# Schechtman–Zinn Supremum-Norm Concentration on the Euclidean Sphere

This module proves the Schechtman–Zinn supremum-norm tail bound for the uniform law
`TauCeti.Probability.uniformSphereMeasure` on the Euclidean unit sphere `S^{n-1} ⊆ ℝⁿ`, an
expected-maximum `L_∞^n` bound for collections of (not necessarily independent) uniform random
vectors on `S^{n-1}`, and the pushforward identity identifying a random orthogonal rotation
`g ↦ g v` under `TauCeti.haarProb (Matrix.orthogonalGroup (Fin n) ℝ)` with `uniformSphereMeasure`.

## Main declarations

* `ProbabilityTheory.hasLaw_eval_stdGaussian`,
  `ProbabilityTheory.measureReal_abs_eval_ge_le_stdGaussian`,
  `ProbabilityTheory.measureReal_norm_lt_stdGaussian_le`,
  `ProbabilityTheory.one_half_le_measureReal_norm_ge_stdGaussian`: coordinate marginals and
  Euclidean radius concentration for `stdGaussian (EuclideanSpace ℝ (Fin n))`.
* `ProbabilityTheory.one_le_linfty_sphere`,
  `ProbabilityTheory.linfty_sphere_le_sqrt`,
  `ProbabilityTheory.measureReal_uniformSphere_linfty_ge_le`: deterministic bounds and the
  Schechtman–Zinn supremum-norm tail estimate on `S^{n-1}` (`n ≥ 12`).
* `ProbabilityTheory.integral_sup'_linfty_le_of_hasLaw_uniformSphere`,
  `ProbabilityTheory.integral_iSup_linfty_le_of_hasLaw_uniformSphere`,
  `ProbabilityTheory.integral_iSup_linfty_le_of_hasLaw_uniformSphere_self`,
  `ProbabilityTheory.integral_iSup_linfty_le_of_hasLaw_uniformSphere_of_le`: expected-maximum
  `L_∞^n` bound `5 * √(log (max n m))` for uniform sphere vectors (`n ≥ 2`).
* `ProbabilityTheory.hasLaw_toLinearIsometryEquiv_haarProb_sphere`,
  `ProbabilityTheory.integral_iSup_linfty_haarProb_le`,
  `ProbabilityTheory.exists_orthogonalGroup_linfty_le`: Haar-random orthogonal rotation pushforward
  to `uniformSphereMeasure` and deterministic rotation existence bound.
* `ProbabilityTheory.sphere_linfty_witness_sixteen`,
  `ProbabilityTheory.orthogonalGroup_linfty_witness_sixteen`,
  `ProbabilityTheory.deterministic_sphere_linfty_sharpness_two`: non-degenerate positive
  expectation witnesses and `n = 2` deterministic sharpness check.

## References

* Alexandros Eskenazis, *$\varepsilon$-isometric dimension reduction for incompressible subsets
  of $\ell_p$*, arXiv:2109.06602 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Standard Gaussian coordinates and Euclidean radius concentration -/

section StdGaussianCoordsAndNorm

/-- Each coordinate evaluation `x ↦ x i` on `EuclideanSpace ℝ ι` has law `gaussianReal 0 1`
under `stdGaussian (EuclideanSpace ℝ ι)`. -/
theorem hasLaw_eval_stdGaussian {ι : Type*} [Fintype ι] (i : ι) :
    HasLaw (fun x : EuclideanSpace ℝ ι ↦ x i) (gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  refine ⟨by fun_prop, ?_⟩
  rw [← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (PiLp.continuous_toLp 2 _).measurable]
  exact (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).map_eq

/-- Coordinate two-sided tail bound under `stdGaussian (EuclideanSpace ℝ ι)`: for `0 ≤ t`,
`(stdGaussian (EuclideanSpace ℝ ι)).real {x | t ≤ |x i|} ≤ 2 * exp (-t ^ 2 / 2)`. -/
theorem measureReal_abs_eval_ge_le_stdGaussian {ι : Type*} [Fintype ι] (i : ι) {t : ℝ}
    (ht : 0 ≤ t) :
    (stdGaussian (EuclideanSpace ℝ ι)).real {x | t ≤ |x i|} ≤ 2 * Real.exp (-t ^ 2 / 2) := by
  simpa using (hasLaw_eval_stdGaussian i).hasSubgaussianMGF.measureReal_abs_ge_le ht

/-- Lower tail bound on the Euclidean norm of a standard Gaussian vector in `ℝⁿ`:
`(stdGaussian (EuclideanSpace ℝ (Fin n))).real {x | ‖x‖ < √(n / 2)} ≤ exp (-n / 16)`. -/
theorem measureReal_norm_lt_stdGaussian_le (n : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real {x | ‖x‖ < √((n : ℝ) / 2)} ≤
      Real.exp (-(n : ℝ) / 16) := by
  have hlaw : HasLaw (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2)
      (chiSquaredMeasure n) (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    simpa [finrank_euclideanSpace_fin] using
      (HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))).norm_sq_stdGaussian
  have hsub : {x : EuclideanSpace ℝ (Fin n) | ‖x‖ < √((n : ℝ) / 2)} ⊆
      {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ^ 2 ≤ (1 - 1 / 2) * (n : ℝ)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have hsq_pos : 0 < √((n : ℝ) / 2) := (norm_nonneg x).trans_lt hx
    have hn_pos : (0 : ℝ) < (n : ℝ) / 2 := Real.sqrt_pos.mp hsq_pos
    have hpow : ‖x‖ ^ 2 < (√((n : ℝ) / 2)) ^ 2 :=
      pow_lt_pow_left₀ hx (norm_nonneg x) two_ne_zero
    rw [Real.sq_sqrt hn_pos.le] at hpow
    linarith
  refine (measureReal_mono hsub).trans ?_
  have hpre : {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ^ 2 ≤ (1 - 1 / 2) * (n : ℝ)} =
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) ⁻¹' Iic ((1 - 1 / 2) * (n : ℝ)) := rfl
  rw [hpre, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iic, hlaw.map_eq]
  refine (chiSquaredMeasure_le_le_exp_sq
    (Nat.cast_nonneg n) (by norm_num) (by norm_num)).trans_eq ?_
  congr 1
  ring

/-- For `n ≥ 12`, at least half of the standard Gaussian mass in `ℝⁿ` has Euclidean norm
at least `√(n / 2)`. -/
theorem one_half_le_measureReal_norm_ge_stdGaussian {n : ℕ} (hn : 12 ≤ n) :
    (1 / 2 : ℝ) ≤ (stdGaussian (EuclideanSpace ℝ (Fin n))).real {x | √((n : ℝ) / 2) ≤ ‖x‖} := by
  have hexp_lt : Real.exp (-(n : ℝ) / 16) < 1 / 2 := by
    have hn12 : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog : -(n : ℝ) / 16 < Real.log (1 / 2) := by
      rw [one_div, Real.log_inv]
      linarith [Real.log_two_lt_d9]
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mp hlog
  have hcompl : {x : EuclideanSpace ℝ (Fin n) | √((n : ℝ) / 2) ≤ ‖x‖}ᶜ =
      {x : EuclideanSpace ℝ (Fin n) | ‖x‖ < √((n : ℝ) / 2)} := by
    ext x
    simp [not_le]
  have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | √((n : ℝ) / 2) ≤ ‖x‖} :=
    measurableSet_le measurable_const measurable_norm
  have hmc := measureReal_compl (μ := stdGaussian (EuclideanSpace ℝ (Fin n))) hm
  rw [probReal_univ, hcompl] at hmc
  linarith [measureReal_norm_lt_stdGaussian_le n]

end StdGaussianCoordsAndNorm

end ProbabilityTheory

/-! ### 3. Schechtman–Zinn supremum-norm tail bound on the Euclidean sphere -/

namespace ProbabilityTheory

section SphereSupTail

/-- Universal lower bound on the normalized `ℓ_∞` norm on `S^{n-1}`: for `1 ≤ n` and any
`u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1`, `1 ≤ √n * ‖WithLp.toLp ∞ u.1.ofLp‖`. -/
theorem one_le_linfty_sphere {n : ℕ} (hn : 1 ≤ n)
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    1 ≤ √(n : ℝ) * ‖WithLp.toLp ∞ (u : EuclideanSpace ℝ (Fin n)).ofLp‖ := by
  have hnorm_u : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := norm_eq_of_mem_sphere u
  have hsq : (1 : ℝ) ≤ (√(n : ℝ) * ‖WithLp.toLp ∞ (u : EuclideanSpace ℝ (Fin n)).ofLp‖) ^ 2 := by
    have hsum : ∑ _i : Fin n, ‖WithLp.toLp ∞ (u : EuclideanSpace ℝ (Fin n)).ofLp‖ ^ 2 =
        (n : ℝ) * ‖WithLp.toLp ∞ (u : EuclideanSpace ℝ (Fin n)).ofLp‖ ^ 2 := by
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc
      (1 : ℝ) = ‖(u : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by rw [hnorm_u, one_pow]
      _ = ∑ i : Fin n, ‖(u : EuclideanSpace ℝ (Fin n)) i‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 _ _
      _ ≤ ∑ _i : Fin n, ‖WithLp.toLp ∞ (u : EuclideanSpace ℝ (Fin n)).ofLp‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi : ‖(u : EuclideanSpace ℝ (Fin n)).ofLp i‖ ≤
              ‖(u : EuclideanSpace ℝ (Fin n)).ofLp‖ := norm_le_pi_norm _ i
          rw [PiLp.norm_toLp]
          exact pow_le_pow_left₀ (norm_nonneg _) hi 2
      _ = (√(n : ℝ) * ‖WithLp.toLp ∞ (u : EuclideanSpace ℝ (Fin n)).ofLp‖) ^ 2 := by
          rw [hsum, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact (sq_le_sq₀ zero_le_one (by positivity)).mp (by simpa only [one_pow] using hsq)

/-- Universal upper bound on the normalized `ℓ_∞` norm on `S^{n-1}`: for any `n : ℕ` and
`u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1`, `√n * ‖WithLp.toLp ∞ u.1.ofLp‖ ≤ √n`. -/
theorem linfty_sphere_le_sqrt {n : ℕ} (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    √(n : ℝ) * ‖WithLp.toLp ∞ (u : EuclideanSpace ℝ (Fin n)).ofLp‖ ≤ √(n : ℝ) := by
  have hinf : ‖WithLp.toLp ∞ (u : EuclideanSpace ℝ (Fin n)).ofLp‖ ≤ 1 := by
    rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    exact (PiLp.norm_apply_le (u : EuclideanSpace ℝ (Fin n)) i).trans_eq
      (norm_eq_of_mem_sphere u)
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hinf

/-- **Schechtman–Zinn `ℓ_∞` tail bound on `S^{n-1}`**: for `n ≥ 12` and `t ≥ 0`,
`(uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
  {u | t ≤ √n * ‖WithLp.toLp ∞ (u : EuclideanSpace ℝ (Fin n)).ofLp‖} ≤ 4 * n * exp (-t ^ 2 / 4)`.
-/
theorem measureReal_uniformSphere_linfty_ge_le {n : ℕ} (hn : 12 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
        {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          t ≤ √(n : ℝ) * ‖WithLp.toLp ∞ (u : EuclideanSpace ℝ (Fin n)).ofLp‖} ≤
      4 * (n : ℝ) * Real.exp (-t ^ 2 / 4) := by
  have hn_pos : 0 < n := by omega
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    infer_instance
  rcases ht.eq_or_lt with rfl | ht_pos
  · refine measureReal_le_one.trans ?_
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero, mul_one]
    have hn12 : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  · let e : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨EuclideanSpace.single ⟨0, hn_pos⟩ 1, by simp⟩
    let P : Measure (EuclideanSpace ℝ (Fin n)) := stdGaussian (EuclideanSpace ℝ (Fin n))
    let S : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      {u | t ≤ √(n : ℝ) * ‖WithLp.toLp ∞ (u : EuclideanSpace ℝ (Fin n)).ofLp‖}
    let T : Set ℝ := Ici (√((n : ℝ) / 2))
    have hcont_linf : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        √(n : ℝ) * ‖WithLp.toLp ∞ (u : EuclideanSpace ℝ (Fin n)).ofLp‖ :=
      continuous_const.mul
        ((PiLp.continuous_toLp ∞ _).comp
          ((PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal)).norm
    have hS : MeasurableSet S := measurableSet_le measurable_const hcont_linf.measurable
    have hT : MeasurableSet T := measurableSet_Ici
    have hindep : IndepFun (sphereDirection e) (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) P :=
      (HasLaw.id (μ := P)).indepFun_sphereDirection_norm_stdGaussian e
    have hinter := hindep.measure_inter_preimage_eq_mul S T hS hT
    have hinter_real : P.real (sphereDirection e ⁻¹' S ∩ (fun x ↦ ‖x‖) ⁻¹' T) =
        P.real (sphereDirection e ⁻¹' S) * P.real ((fun x ↦ ‖x‖) ⁻¹' T) := by
      rw [measureReal_def, hinter, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    have hlaw_dir :
        HasLaw (sphereDirection e) (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) P :=
      (HasLaw.id (μ := P)).sphereDirection_stdGaussian e
    have hdir_real : P.real (sphereDirection e ⁻¹' S) =
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real S := by
      rw [measureReal_def, ← Measure.map_apply_of_aemeasurable hlaw_dir.aemeasurable hS,
        hlaw_dir.map_eq, ← measureReal_def]
    have hnorm_real : (1 / 2 : ℝ) ≤ P.real ((fun x ↦ ‖x‖) ⁻¹' T) :=
      one_half_le_measureReal_norm_ge_stdGaussian hn
    have hsub : sphereDirection e ⁻¹' S ∩ (fun x ↦ ‖x‖) ⁻¹' T ⊆
        ⋃ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | t / √2 ≤ |x i|} := by
      intro x hx
      rcases hx with ⟨hxS, hxT⟩
      have hxT' : √((n : ℝ) / 2) ≤ ‖x‖ := hxT
      have hsq_pos : 0 < √((n : ℝ) / 2) := Real.sqrt_pos.mpr (by positivity)
      have hx_norm_pos : 0 < ‖x‖ := hsq_pos.trans_le hxT'
      have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_norm_pos
      have hdir_x : (sphereDirection e x : EuclideanSpace ℝ (Fin n)) = ‖x‖⁻¹ • x := by
        rw [coe_sphereDirection_of_ne_zero e hx_ne, NormedSpace.normalize]
      have hxS' : t ≤ √(n : ℝ) * ‖WithLp.toLp ∞ (‖x‖⁻¹ • x).ofLp‖ := by
        simpa only [S, mem_preimage, Set.mem_ofPred_eq, hdir_x] using hxS
      have hscale : ‖WithLp.toLp ∞ (‖x‖⁻¹ • x).ofLp‖ = ‖x‖⁻¹ * ‖WithLp.toLp ∞ x.ofLp‖ := by
        rw [PiLp.norm_toLp, PiLp.norm_toLp]
        change ‖‖x‖⁻¹ • x.ofLp‖ = _
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
      rw [hscale] at hxS'
      have hlinf_ge : t / √2 ≤ ‖x.ofLp‖ := by
        have hsqrt_div : √(n : ℝ) / √2 = √((n : ℝ) / 2) := (Real.sqrt_div hn_real.le 2).symm
        have h1 : t * ‖x‖ ≤ √(n : ℝ) * ‖WithLp.toLp ∞ x.ofLp‖ := by
          have := mul_le_mul_of_nonneg_right hxS' hx_norm_pos.le
          calc
            t * ‖x‖ ≤ √(n : ℝ) * (‖x‖⁻¹ * ‖WithLp.toLp ∞ x.ofLp‖) * ‖x‖ := this
            _ = √(n : ℝ) * ‖WithLp.toLp ∞ x.ofLp‖ * (‖x‖⁻¹ * ‖x‖) := by ring
            _ = √(n : ℝ) * ‖WithLp.toLp ∞ x.ofLp‖ := by
                rw [inv_mul_cancel₀ hx_norm_pos.ne', mul_one]
        have h2 : t * √((n : ℝ) / 2) ≤ t * ‖x‖ := mul_le_mul_of_nonneg_left hxT' ht_pos.le
        have h3 : (t / √2) * √(n : ℝ) ≤ √(n : ℝ) * ‖x.ofLp‖ := by
          rw [← PiLp.norm_toLp x.ofLp]
          calc
            (t / √2) * √(n : ℝ) = t * (√(n : ℝ) / √2) := by ring
            _ = t * √((n : ℝ) / 2) := by rw [hsqrt_div]
            _ ≤ √(n : ℝ) * ‖WithLp.toLp ∞ x.ofLp‖ := h2.trans h1
        exact le_of_mul_le_mul_left
          (by simpa only [mul_comm (t / √2) (√(n : ℝ))] using h3) (Real.sqrt_pos.mpr hn_real)
      have hnot : ¬ ∀ i : Fin n, ‖x.ofLp i‖ < t / √2 := by
        intro hall
        have hlt := (pi_norm_lt_iff (div_pos ht_pos (Real.sqrt_pos.mpr two_pos))).mpr hall
        exact not_lt_of_ge hlinf_ge hlt
      push Not at hnot
      rcases hnot with ⟨i, hi⟩
      exact mem_iUnion.mpr ⟨i, by simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs] using hi⟩
    have hunion : P.real (⋃ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | t / √2 ≤ |x i|}) ≤
        ∑ i : Fin n, P.real {x : EuclideanSpace ℝ (Fin n) | t / √2 ≤ |x i|} := by
      simpa only [iUnion_coe_set] using
        measureReal_iUnion_fintype_le (μ := P)
          (fun i : Fin n ↦ {x : EuclideanSpace ℝ (Fin n) | t / √2 ≤ |x i|})
    have hcoord_sum : ∑ i : Fin n, P.real {x : EuclideanSpace ℝ (Fin n) | t / √2 ≤ |x i|} ≤
        2 * (n : ℝ) * Real.exp (-t ^ 2 / 4) := by
      have hterm : ∀ i : Fin n, P.real {x : EuclideanSpace ℝ (Fin n) | t / √2 ≤ |x i|} ≤
          2 * Real.exp (-t ^ 2 / 4) := by
        intro i
        have hb := measureReal_abs_eval_ge_le_stdGaussian i
          (div_nonneg ht_pos.le (Real.sqrt_nonneg 2))
        refine hb.trans_eq ?_
        congr 2
        rw [div_pow, Real.sq_sqrt (by norm_num)]
        ring
      calc
        ∑ i : Fin n, P.real {x : EuclideanSpace ℝ (Fin n) | t / √2 ≤ |x i|}
            ≤ ∑ _i : Fin n, (2 * Real.exp (-t ^ 2 / 4)) := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = 2 * (n : ℝ) * Real.exp (-t ^ 2 / 4) := by
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    have hprod_le : (1 / 2 : ℝ) * (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real S ≤
        2 * (n : ℝ) * Real.exp (-t ^ 2 / 4) := by
      calc
        (1 / 2 : ℝ) * (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real S
            ≤ P.real ((fun x ↦ ‖x‖) ⁻¹' T) * P.real (sphereDirection e ⁻¹' S) := by
              rw [hdir_real]
              exact mul_le_mul_of_nonneg_right hnorm_real measureReal_nonneg
        _ = P.real (sphereDirection e ⁻¹' S ∩ (fun x ↦ ‖x‖) ⁻¹' T) := by
            rw [mul_comm, hinter_real]
        _ ≤ P.real (⋃ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | t / √2 ≤ |x i|}) :=
            measureReal_mono hsub
        _ ≤ 2 * (n : ℝ) * Real.exp (-t ^ 2 / 4) := hunion.trans hcoord_sum
    linarith

end SphereSupTail

end ProbabilityTheory

/-! ### 4. Expected maximum `L_∞^n` norm of uniform sphere random vectors -/

namespace ProbabilityTheory

section ExpectedMax

/-- **Expected maximum `L_∞^n` norm of uniform sphere random vectors (general finite index)**:
for `n ≥ 2`, any nonempty finite index type `ι`, and random vectors `X i` each marginally
distributed as `uniformSphereMeasure (EuclideanSpace ℝ (Fin n))` (no independence assumed),
`∫ ω, sup_{i ∈ ι} √n * ‖WithLp.toLp ∞ (X i ω).ofLp‖ ∂P ≤ 5 * √(log (max n (Fintype.card ι)))`.
-/
theorem integral_sup'_linfty_le_of_hasLaw_uniformSphere {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n)
    {X : ι → Ω → sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hX : ∀ i, HasLaw (X i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) P) :
    ∫ ω, Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ √(n : ℝ) * ‖WithLp.toLp ∞ (X i ω : EuclideanSpace ℝ (Fin n)).ofLp‖) ∂P ≤
      5 * √(Real.log (max n (Fintype.card ι))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    infer_instance
  let _ : IsProbabilityMeasure P := (hX (Classical.arbitrary ι)).isProbabilityMeasure
  let f : ι → Ω → ℝ := fun i ω ↦
    √(n : ℝ) * ‖WithLp.toLp ∞ (X i ω : EuclideanSpace ℝ (Fin n)).ofLp‖
  let W : Ω → ℝ := fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i ω)
  have hcont_linf : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      √(n : ℝ) * ‖WithLp.toLp ∞ (u : EuclideanSpace ℝ (Fin n)).ofLp‖ :=
    continuous_const.mul
      ((PiLp.continuous_toLp ∞ _).comp
        ((PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal)).norm
  have hf_meas : ∀ i, AEMeasurable (f i) P := fun i ↦
    hcont_linf.measurable.comp_aemeasurable (hX i).aemeasurable
  have hW_meas : AEMeasurable W P := by
    have hs : ∀ s : Finset ι, ∀ hs : s.Nonempty,
        AEMeasurable (fun ω ↦ s.sup' hs (fun i ↦ f i ω)) P := by
      intro s
      induction s using Finset.cons_induction with
      | empty => intro h; exact False.elim (Finset.not_nonempty_empty h)
      | cons i s hi ih =>
        intro h
        by_cases hs0 : s.Nonempty
        · have h_eq : (fun ω ↦ (Finset.cons i s hi).sup' h (fun j ↦ f j ω)) =
              fun ω ↦ max (f i ω) (s.sup' hs0 (fun j ↦ f j ω)) := by
            ext ω
            rw [Finset.sup'_cons]
          rw [h_eq]
          exact (hf_meas i).sup (ih hs0)
        · rw [Finset.not_nonempty_iff_eq_empty] at hs0
          subst hs0
          simpa using hf_meas i
    exact hs Finset.univ Finset.univ_nonempty
  have hW_nonneg : ∀ ω, 0 ≤ W ω := fun ω ↦ by
    have h0 : 0 ≤ f (Classical.arbitrary ι) ω := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    exact h0.trans (Finset.le_sup' (fun i ↦ f i ω) (Finset.mem_univ _))
  have hW_le : ∀ ω, W ω ≤ √(n : ℝ) := fun ω ↦ by
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    exact linfty_sphere_le_sqrt (X i ω)
  have hW_int : Integrable W P :=
    Integrable.of_mem_Icc 0 (√(n : ℝ)) hW_meas
      (ae_of_all _ fun ω ↦ ⟨hW_nonneg ω, hW_le ω⟩)
  by_cases hn12 : n < 12
  · have hmax_ge : (2 : ℝ) ≤ (max n (Fintype.card ι) : ℕ) := by
      exact_mod_cast (le_trans hn (le_max_left n (Fintype.card ι)))
    have hlog_ge : Real.log 2 ≤ Real.log ((max n (Fintype.card ι) : ℕ) : ℝ) :=
      Real.log_le_log two_pos hmax_ge
    have hsq_lt : (n : ℝ) ≤ 25 * Real.log ((max n (Fintype.card ι) : ℕ) : ℝ) := by
      have hn11 : (n : ℝ) ≤ 11 := by exact_mod_cast Nat.le_pred_of_lt hn12
      linarith [Real.log_two_gt_d9, hlog_ge]
    have hsqrt_le : √(n : ℝ) ≤ 5 * √(Real.log (max n (Fintype.card ι))) := by
      have hlog_nn : 0 ≤ Real.log ((max n (Fintype.card ι) : ℕ) : ℝ) :=
        (Real.log_nonneg (by linarith)).trans hlog_ge
      calc
        √(n : ℝ) ≤ √(25 * Real.log ((max n (Fintype.card ι) : ℕ) : ℝ)) :=
          Real.sqrt_le_sqrt hsq_lt
        _ = √(5 ^ 2 * Real.log ((max n (Fintype.card ι) : ℕ) : ℝ)) := by norm_num
        _ = 5 * √(Real.log ((max n (Fintype.card ι) : ℕ) : ℝ)) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        _ = 5 * √(Real.log (max n (Fintype.card ι))) := by simp [Nat.cast_max]
    have hint_le : ∫ ω, W ω ∂P ≤ ∫ _ω : Ω, √(n : ℝ) ∂P :=
      integral_mono hW_int (integrable_const _) hW_le
    rw [integral_const, probReal_univ, one_smul] at hint_le
    exact hint_le.trans hsqrt_le
  · push Not at hn12
    let m : ℕ := Fintype.card ι
    let M : ℝ := max (n : ℝ) (m : ℝ)
    have hnM : (n : ℝ) ≤ M := le_max_left _ _
    have hmM : (m : ℝ) ≤ M := le_max_right _ _
    have hM12 : (12 : ℝ) ≤ M := le_trans (by exact_mod_cast hn12) hnM
    have hlog3 : Real.log 3 ≤ Real.log M := Real.log_le_log (by norm_num) (by linarith)
    have hlog_gt_one : 1 < Real.log M :=
      (Real.log_three_gt_d9.trans_le' (by norm_num)).trans_le hlog3
    have hlog_pos : 0 < Real.log M := zero_lt_one.trans hlog_gt_one
    have hsqrt_gt_one : 1 < √(Real.log M) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one hlog_gt_one
    have hsqrt_pos : 0 < √(Real.log M) := zero_lt_one.trans hsqrt_gt_one
    let T₀ : ℝ := 4 * √(Real.log M)
    have hT₀_pos : 0 < T₀ := by positivity
    have hlayer := hW_int.integral_eq_integral_meas_le (ae_of_all _ hW_nonneg)
    let tail : ℝ → ℝ := fun t ↦ P.real {ω | t ≤ W ω}
    have htail_meas : Measurable tail :=
      (Antitone.measurable fun s t hst ↦ measureReal_mono fun ω hω ↦ hst.trans hω)
    have htail_tail_bound : ∀ t ∈ Ioi T₀, tail t ≤ 4 * M ^ 2 * Real.exp (-t ^ 2 / 4) := by
      intro t ht
      have ht_gt : T₀ < t := mem_Ioi.mp ht
      have ht_nn : 0 ≤ t := (hT₀_pos.trans ht_gt).le
      have hsub : {ω | t ≤ W ω} ⊆ ⋃ i : ι, {ω | t ≤ f i ω} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω
        obtain ⟨i, _, hi⟩ := (Finset.le_sup'_iff Finset.univ_nonempty).mp hω
        exact mem_iUnion.mpr ⟨i, hi⟩
      have hunion : P.real (⋃ i : ι, {ω | t ≤ f i ω}) ≤
          ∑ i : ι, P.real {ω | t ≤ f i ω} :=
        measureReal_iUnion_fintype_le (μ := P) fun i ↦ {ω | t ≤ f i ω}
      have hterm : ∀ i : ι, P.real {ω | t ≤ f i ω} ≤ 4 * (n : ℝ) * Real.exp (-t ^ 2 / 4) := by
        intro i
        let S : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
          {u | t ≤ √(n : ℝ) * ‖WithLp.toLp ∞ (u : EuclideanSpace ℝ (Fin n)).ofLp‖}
        have hS : MeasurableSet S := measurableSet_le measurable_const hcont_linf.measurable
        have hpre : {ω | t ≤ f i ω} = (X i) ⁻¹' S := rfl
        rw [hpre, measureReal_def,
          ← Measure.map_apply_of_aemeasurable (hX i).aemeasurable hS, (hX i).map_eq,
          ← measureReal_def]
        exact measureReal_uniformSphere_linfty_ge_le hn12 ht_nn
      calc
        tail t ≤ ∑ i : ι, P.real {ω | t ≤ f i ω} := (measureReal_mono hsub).trans hunion
        _ ≤ ∑ _i : ι, (4 * (n : ℝ) * Real.exp (-t ^ 2 / 4)) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (m : ℝ) * (4 * (n : ℝ) * Real.exp (-t ^ 2 / 4)) := by
            simp [m, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ M * (4 * M * Real.exp (-t ^ 2 / 4)) := by
            gcongr
        _ = 4 * M ^ 2 * Real.exp (-t ^ 2 / 4) := by ring
    have htail_exp_bound : ∀ t ∈ Ioi T₀,
        tail t ≤ 4 * M ^ 2 * Real.exp (-(T₀ / 4) * t) := by
      intro t ht
      have ht_gt : T₀ < t := mem_Ioi.mp ht
      have hsq : (T₀ / 4) * t ≤ t ^ 2 / 4 := by
        have hmul : T₀ * t ≤ t * t := mul_le_mul_of_nonneg_right ht_gt.le (hT₀_pos.trans ht_gt).le
        linarith [show t * t = t ^ 2 by ring]
      refine (htail_tail_bound t ht).trans ?_
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    have hint_Ioc : IntegrableOn tail (Ioc 0 T₀) := by
      refine IntegrableOn.of_bound measure_Ioc_lt_top htail_meas.aestronglyMeasurable 1 ?_
      filter_upwards with t
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    have hint_exp : IntegrableOn (fun t ↦ 4 * M ^ 2 * Real.exp (-(T₀ / 4) * t)) (Ioi T₀) :=
      (integrableOn_exp_mul_Ioi (a := -(T₀ / 4)) (by linarith) T₀).const_mul (4 * M ^ 2)
    have hint_Ioi : IntegrableOn tail (Ioi T₀) := by
      refine hint_exp.mono' htail_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact htail_exp_bound t ht
    have hsplit : ∫ t in Ioi 0, tail t =
        (∫ t in Ioc 0 T₀, tail t) + (∫ t in Ioi T₀, tail t) := by
      rw [← Ioc_union_Ioi_eq_Ioi hT₀_pos.le]
      exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint_Ioc hint_Ioi
    have hpart1 : ∫ t in Ioc 0 T₀, tail t ≤ T₀ := by
      calc
        ∫ t in Ioc 0 T₀, tail t ≤ ∫ _t in Ioc 0 T₀, (1 : ℝ) := by
          refine setIntegral_mono_on hint_Ioc (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            measurableSet_Ioc fun t _ ↦ measureReal_le_one
        _ = T₀ := by
            rw [setIntegral_const, smul_eq_mul, mul_one,
              Real.volume_real_Ioc_of_le hT₀_pos.le, sub_zero]
    have hpart2 : ∫ t in Ioi T₀, tail t ≤ √(Real.log M) := by
      have hle_exp : ∫ t in Ioi T₀, tail t ≤
          ∫ t in Ioi T₀, 4 * M ^ 2 * Real.exp (-(T₀ / 4) * t) := by
        refine setIntegral_mono_ae_restrict hint_Ioi hint_exp ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using htail_exp_bound t ht
      have heval : ∫ t in Ioi T₀, 4 * M ^ 2 * Real.exp (-(T₀ / 4) * t) =
          4 / (M ^ 2 * √(Real.log M)) := by
        have hI := integral_exp_mul_Ioi (a := -(T₀ / 4)) (by linarith) T₀
        have hexp_val : Real.exp (-(T₀ / 4) * T₀) = (M ^ 4)⁻¹ := by
          have hpow : -(T₀ / 4) * T₀ = -(((4 : ℕ) : ℝ) * Real.log M) := by
            dsimp [T₀]
            have hsq_log : √(Real.log M) * √(Real.log M) = Real.log M :=
              Real.mul_self_sqrt hlog_pos.le
            calc
              -(4 * √(Real.log M) / 4) * (4 * √(Real.log M)) =
                  -4 * (√(Real.log M) * √(Real.log M)) := by ring
              _ = -(((4 : ℕ) : ℝ) * Real.log M) := by rw [hsq_log]; norm_num
          rw [hpow, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (by linarith)]
        rw [integral_const_mul, hI, hexp_val]
        have hT₀_div : T₀ / 4 = √(Real.log M) := by dsimp [T₀]; ring
        rw [show -(T₀ / 4) = -(√(Real.log M)) by rw [hT₀_div], neg_div_neg_eq]
        have hM0 : M ≠ 0 := by linarith
        have hs0 : √(Real.log M) ≠ 0 := hsqrt_pos.ne'
        field_simp
      have hsmall : 4 / (M ^ 2 * √(Real.log M)) ≤ √(Real.log M) := by
        have hM2 : (144 : ℝ) ≤ M ^ 2 := by nlinarith
        have hden : (144 : ℝ) ≤ M ^ 2 * √(Real.log M) := by nlinarith
        have h1 : 4 / (M ^ 2 * √(Real.log M)) ≤ 4 / 144 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
        linarith [hsqrt_gt_one]
      exact hle_exp.trans (heval.le.trans hsmall)
    calc
      ∫ ω, W ω ∂P = ∫ t in Ioi 0, tail t := hlayer
      _ = (∫ t in Ioc 0 T₀, tail t) + (∫ t in Ioi T₀, tail t) := hsplit
      _ ≤ T₀ + √(Real.log M) := add_le_add hpart1 hpart2
      _ = 5 * √(Real.log (max n (Fintype.card ι))) := by
          dsimp [T₀, M, m]
          ring

/-- **Expected maximum `L_∞^n` norm of `m` uniform sphere random vectors**:
for `n ≥ 2`, `m ≥ 1`, and random vectors `X i` (`i : Fin m`) each marginally distributed as
`uniformSphereMeasure (EuclideanSpace ℝ (Fin n))`,
`∫ ω, sup_i √n * ‖WithLp.toLp ∞ (X i ω).ofLp‖ ∂P ≤ 5 * √(log (max n m))`. -/
theorem integral_iSup_linfty_le_of_hasLaw_uniformSphere {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    {X : Fin m → Ω → sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hX : ∀ i, HasLaw (X i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) P) :
    ∫ ω, Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))
        (fun i ↦ √(n : ℝ) * ‖WithLp.toLp ∞ (X i ω : EuclideanSpace ℝ (Fin n)).ofLp‖) ∂P ≤
      5 * √(Real.log (max n m)) := by
  let _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  simpa only [Fintype.card_fin] using
    integral_sup'_linfty_le_of_hasLaw_uniformSphere hn hX

/-- Convenience specialization of `integral_iSup_linfty_le_of_hasLaw_uniformSphere` when `m ≤ n`:
for `n ≥ 2` and `1 ≤ m ≤ n`, the expected maximum `L_∞^n` norm is at most `5 * √(log n)`. -/
theorem integral_iSup_linfty_le_of_hasLaw_uniformSphere_of_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n)
    {X : Fin m → Ω → sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hX : ∀ i, HasLaw (X i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) P) :
    ∫ ω, Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))
        (fun i ↦ √(n : ℝ) * ‖WithLp.toLp ∞ (X i ω : EuclideanSpace ℝ (Fin n)).ofLp‖) ∂P ≤
      5 * √(Real.log n) := by
  simpa only [max_eq_left (Nat.cast_le.mpr hmn)] using
    integral_iSup_linfty_le_of_hasLaw_uniformSphere hn hm hX

/-- Convenience specialization `m = n` of `integral_iSup_linfty_le_of_hasLaw_uniformSphere`:
for `n ≥ 2` and `n` uniform random vectors on `S^{n-1}`, the expected maximum `L_∞^n` norm is at
most `5 * √(log n)`. -/
theorem integral_iSup_linfty_le_of_hasLaw_uniformSphere_self {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n)
    {X : Fin n → Ω → sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hX : ∀ i, HasLaw (X i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) P) :
    ∫ ω, Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
        (fun i ↦ √(n : ℝ) * ‖WithLp.toLp ∞ (X i ω : EuclideanSpace ℝ (Fin n)).ofLp‖) ∂P ≤
      5 * √(Real.log n) :=
  integral_iSup_linfty_le_of_hasLaw_uniformSphere_of_le hn (by omega) le_rfl hX

end ExpectedMax

end ProbabilityTheory

/-! ### 4. Random orthogonal rotation pushforward and non-degenerate witnesses -/

namespace ProbabilityTheory

section OrthogonalRotation

/-- For `n ≥ 1` (`[NeZero n]`) and any fixed unit vector
`v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1`, evaluating a Haar-random orthogonal matrix
`g ∼ TauCeti.haarProb (Matrix.orthogonalGroup (Fin n) ℝ)` at `v` yields a random vector
distributed as `uniformSphereMeasure (EuclideanSpace ℝ (Fin n))`. -/
theorem hasLaw_toLinearIsometryEquiv_haarProb_sphere {n : ℕ} [NeZero n]
    (v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    HasLaw
      (fun g : Matrix.orthogonalGroup (Fin n) ℝ ↦
        (⟨Matrix.UnitaryGroup.toLinearIsometryEquiv g (v : EuclideanSpace ℝ (Fin n)), by
          rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]⟩ :
          sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
      (TauCeti.haarProb (Matrix.orthogonalGroup (Fin n) ℝ)) := by
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := NeZero.pos n; omega⟩
  subst hk
  obtain ⟨h, hh⟩ := TauCeti.orthogonalGroupLastColumn_surjective k v
  have hact (g : Matrix.orthogonalGroup (Fin (k + 1)) ℝ) :
      (⟨Matrix.UnitaryGroup.toLinearIsometryEquiv g (v : EuclideanSpace ℝ (Fin (k + 1))), by
          rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]⟩ :
        sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) =
        TauCeti.orthogonalGroupLastColumn k (g * h) := by
    apply Subtype.ext
    rw [TauCeti.coe_orthogonalGroupLastColumn, Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply,
      ← TauCeti.coe_orthogonalGroupLastColumn, hh]
  have hfun : (fun g : Matrix.orthogonalGroup (Fin (k + 1)) ℝ ↦
      (⟨Matrix.UnitaryGroup.toLinearIsometryEquiv g (v : EuclideanSpace ℝ (Fin (k + 1))), by
          rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]⟩ :
        sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) =
      (TauCeti.orthogonalGroupLastColumn k) ∘ (· * h) :=
    funext hact
  have hm : Measurable (fun g : Matrix.orthogonalGroup (Fin (k + 1)) ℝ ↦
      (⟨Matrix.UnitaryGroup.toLinearIsometryEquiv g (v : EuclideanSpace ℝ (Fin (k + 1))), by
          rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]⟩ :
        sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) := by
    rw [hfun]
    exact ((TauCeti.continuous_orthogonalGroupLastColumn k).comp
      (continuous_mul_const h)).measurable
  refine ⟨hm.aemeasurable, ?_⟩
  rw [hfun, ← Measure.map_map (TauCeti.continuous_orthogonalGroupLastColumn k).measurable
    (continuous_mul_const h).measurable, map_mul_right_eq_self,
    MvPolynomial.map_orthogonalGroupLastColumn_haarProb]

private lemma continuous_toLinearIsometryEquiv_sup {n m : ℕ} (hm : 1 ≤ m)
    (v : Fin m → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Continuous fun g : Matrix.orthogonalGroup (Fin n) ℝ ↦
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))
        (fun i ↦ √(n : ℝ) *
          ‖WithLp.toLp ∞ (Matrix.UnitaryGroup.toLinearIsometryEquiv g
            (v i : EuclideanSpace ℝ (Fin n))).ofLp‖) := by
  let _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  refine Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ ?_
  refine continuous_const.mul ?_
  have hc : Continuous fun g : Matrix.orthogonalGroup (Fin n) ℝ ↦
      (Matrix.UnitaryGroup.toLinearIsometryEquiv g (v i : EuclideanSpace ℝ (Fin n))).ofLp := by
    refine (PiLp.continuous_ofLp 2 _).comp ?_
    have hmat : (fun g : Matrix.orthogonalGroup (Fin n) ℝ ↦
        Matrix.UnitaryGroup.toLinearIsometryEquiv g (v i : EuclideanSpace ℝ (Fin n))) =
        fun (g : Matrix.orthogonalGroup (Fin n) ℝ) ↦
          WithLp.toLp 2 (g.val.mulVec (v i : EuclideanSpace ℝ (Fin n)).ofLp) := by
      funext g
      simp [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    rw [hmat]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_subtypeVal.matrix_mulVec continuous_const)
  exact ((PiLp.continuous_toLp ∞ _).comp hc).norm

/-- Expected maximum `L_∞^n` norm of `m` unit vectors under a single Haar-random orthogonal
rotation `g ∼ TauCeti.haarProb (Matrix.orthogonalGroup (Fin n) ℝ)`:
`∫ g, sup_i √n * ‖WithLp.toLp ∞ (U_g (v i)).ofLp‖ ∂(TauCeti.haarProb _)`
is at most `5 * √(log (max n m))`. -/
theorem integral_iSup_linfty_haarProb_le {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (v : Fin m → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∫ g : Matrix.orthogonalGroup (Fin n) ℝ,
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))
          (fun i ↦ √(n : ℝ) *
            ‖WithLp.toLp ∞ (Matrix.UnitaryGroup.toLinearIsometryEquiv g
              (v i : EuclideanSpace ℝ (Fin n))).ofLp‖)
        ∂TauCeti.haarProb (Matrix.orthogonalGroup (Fin n) ℝ) ≤
      5 * √(Real.log (max n m)) := by
  have : NeZero n := ⟨by omega⟩
  let X : Fin m → Matrix.orthogonalGroup (Fin n) ℝ →
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    fun i g ↦ ⟨Matrix.UnitaryGroup.toLinearIsometryEquiv g
      (v i : EuclideanSpace ℝ (Fin n)), by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]⟩
  have hlaw : ∀ i, HasLaw (X i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
      (TauCeti.haarProb (Matrix.orthogonalGroup (Fin n) ℝ)) :=
    fun i ↦ hasLaw_toLinearIsometryEquiv_haarProb_sphere (v i)
  exact integral_iSup_linfty_le_of_hasLaw_uniformSphere (X := X) hn hm hlaw

/-- Deterministic existence of an orthogonal transformation `g ∈ O(n)` flattening `m` vectors
`x i` with `‖x i‖ ≤ √n` (i.e., in the unit ball of `L_2^n`) to
`‖WithLp.toLp ∞ (U_g (x i)).ofLp‖ ≤ 5 * √(log (max n m))`. -/
theorem exists_orthogonalGroup_linfty_le {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (hx : ∀ i, ‖x i‖ ≤ √(n : ℝ)) :
    ∃ g : Matrix.orthogonalGroup (Fin n) ℝ,
      ∀ i, ‖WithLp.toLp ∞ (Matrix.UnitaryGroup.toLinearIsometryEquiv g (x i)).ofLp‖ ≤
        5 * √(Real.log (max n m)) := by
  have hn_pos : 0 < n := by omega
  let e : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨EuclideanSpace.single ⟨0, hn_pos⟩ 1, by simp⟩
  let v : Fin m → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun i ↦ sphereDirection e (x i)
  let F : Matrix.orthogonalGroup (Fin n) ℝ → ℝ := fun g ↦
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))
      (fun i ↦ √(n : ℝ) *
        ‖WithLp.toLp ∞ (Matrix.UnitaryGroup.toLinearIsometryEquiv g
          (v i : EuclideanSpace ℝ (Fin n))).ofLp‖)
  have hcont_F : Continuous F := continuous_toLinearIsometryEquiv_sup hm v
  have hint_F : Integrable F (TauCeti.haarProb (Matrix.orthogonalGroup (Fin n) ℝ)) :=
    hcont_F.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hle_int : ∫ g, F g ∂TauCeti.haarProb (Matrix.orthogonalGroup (Fin n) ℝ) ≤
      5 * √(Real.log (max n m)) :=
    integral_iSup_linfty_haarProb_le hn hm v
  obtain ⟨g₀, -, hg₀⟩ := isCompact_univ.exists_isMinOn ⟨1, mem_univ 1⟩ hcont_F.continuousOn
  have hg₀_le : F g₀ ≤ 5 * √(Real.log (max n m)) := by
    have hconst : ∫ _g : Matrix.orthogonalGroup (Fin n) ℝ, F g₀
        ∂TauCeti.haarProb (Matrix.orthogonalGroup (Fin n) ℝ) = F g₀ := by
      rw [integral_const, probReal_univ, one_smul]
    have hmono : F g₀ ≤ ∫ g, F g ∂TauCeti.haarProb (Matrix.orthogonalGroup (Fin n) ℝ) := by
      rw [← hconst]
      exact integral_mono (integrable_const _) hint_F fun g ↦ hg₀ (mem_univ g)
    exact hmono.trans hle_int
  refine ⟨g₀, fun i ↦ ?_⟩
  have hdecomp : x i = ‖x i‖ • (v i : EuclideanSpace ℝ (Fin n)) :=
    (TauCeti.norm_smul_sphereDirection e (x i)).symm
  have hnorm_xi : ‖WithLp.toLp ∞ (Matrix.UnitaryGroup.toLinearIsometryEquiv g₀ (x i)).ofLp‖ =
      ‖x i‖ * ‖WithLp.toLp ∞ (Matrix.UnitaryGroup.toLinearIsometryEquiv g₀
        (v i : EuclideanSpace ℝ (Fin n))).ofLp‖ := by
    conv_lhs => rw [hdecomp, map_smul]
    rw [PiLp.norm_toLp, PiLp.norm_toLp]
    change ‖‖x i‖ • (Matrix.UnitaryGroup.toLinearIsometryEquiv g₀
      (v i : EuclideanSpace ℝ (Fin n))).ofLp‖ = _
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
  have hsup_i : √(n : ℝ) * ‖WithLp.toLp ∞ (Matrix.UnitaryGroup.toLinearIsometryEquiv g₀
      (v i : EuclideanSpace ℝ (Fin n))).ofLp‖ ≤ F g₀ :=
    Finset.le_sup' (fun j ↦ √(n : ℝ) *
      ‖WithLp.toLp ∞ (Matrix.UnitaryGroup.toLinearIsometryEquiv g₀
        (v j : EuclideanSpace ℝ (Fin n))).ofLp‖) (Finset.mem_univ i)
  calc
    ‖WithLp.toLp ∞ (Matrix.UnitaryGroup.toLinearIsometryEquiv g₀ (x i)).ofLp‖
        = ‖x i‖ * ‖WithLp.toLp ∞ (Matrix.UnitaryGroup.toLinearIsometryEquiv g₀
            (v i : EuclideanSpace ℝ (Fin n))).ofLp‖ := hnorm_xi
    _ ≤ √(n : ℝ) * ‖WithLp.toLp ∞ (Matrix.UnitaryGroup.toLinearIsometryEquiv g₀
          (v i : EuclideanSpace ℝ (Fin n))).ofLp‖ :=
        mul_le_mul_of_nonneg_right (hx i) (norm_nonneg _)
    _ ≤ F g₀ := hsup_i
    _ ≤ 5 * √(Real.log (max n m)) := hg₀_le

end OrthogonalRotation

end ProbabilityTheory

/-! ### 5. Non-degenerate witnesses and deterministic sharpness check -/

section Witnesses

namespace ProbabilityTheory

/-- Positive concrete witness (`n = 16`, `m = 16`) for `O(16)` rotation: the expected maximum
`L_∞^{16}` norm of rotated coordinate basis vectors satisfies `1 ≤ 𝔼[W] ≤ 5 * √(log 16)`. -/
theorem orthogonalGroup_linfty_witness_sixteen :
    let v : Fin 16 → sphere (0 : EuclideanSpace ℝ (Fin 16)) 1 :=
      fun i ↦ ⟨EuclideanSpace.single i 1, by simp⟩
    ((1 : ℝ) ≤ ∫ g : Matrix.orthogonalGroup (Fin 16) ℝ,
        Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ √(16 : ℝ) *
            ‖WithLp.toLp ∞ (Matrix.UnitaryGroup.toLinearIsometryEquiv g
              (v i : EuclideanSpace ℝ (Fin 16))).ofLp‖)
        ∂TauCeti.haarProb (Matrix.orthogonalGroup (Fin 16) ℝ)) ∧
    (∫ g : Matrix.orthogonalGroup (Fin 16) ℝ,
        Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ √(16 : ℝ) *
            ‖WithLp.toLp ∞ (Matrix.UnitaryGroup.toLinearIsometryEquiv g
              (v i : EuclideanSpace ℝ (Fin 16))).ofLp‖)
        ∂TauCeti.haarProb (Matrix.orthogonalGroup (Fin 16) ℝ) ≤ 5 * √(Real.log 16)) := by
  intro v
  have hup := integral_iSup_linfty_haarProb_le (n := 16) (m := 16)
    (by norm_num) (by norm_num) v
  simp only [max_self] at hup
  have hcont : Continuous fun g : Matrix.orthogonalGroup (Fin 16) ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ √(16 : ℝ) *
          ‖WithLp.toLp ∞ (Matrix.UnitaryGroup.toLinearIsometryEquiv g
            (v i : EuclideanSpace ℝ (Fin 16))).ofLp‖) :=
    continuous_toLinearIsometryEquiv_sup (n := 16) (m := 16) (by norm_num) v
  have hint : Integrable _ (TauCeti.haarProb (Matrix.orthogonalGroup (Fin 16) ℝ)) :=
    hcont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hlow : (1 : ℝ) ≤ ∫ g : Matrix.orthogonalGroup (Fin 16) ℝ,
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ √(16 : ℝ) *
          ‖WithLp.toLp ∞ (Matrix.UnitaryGroup.toLinearIsometryEquiv g
            (v i : EuclideanSpace ℝ (Fin 16))).ofLp‖)
      ∂TauCeti.haarProb (Matrix.orthogonalGroup (Fin 16) ℝ) := by
    have hpt : ∀ g : Matrix.orthogonalGroup (Fin 16) ℝ,
        (1 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ √(16 : ℝ) *
            ‖WithLp.toLp ∞ (Matrix.UnitaryGroup.toLinearIsometryEquiv g
              (v i : EuclideanSpace ℝ (Fin 16))).ofLp‖) := by
      intro g
      let u0 : sphere (0 : EuclideanSpace ℝ (Fin 16)) 1 :=
        ⟨Matrix.UnitaryGroup.toLinearIsometryEquiv g (v 0 : EuclideanSpace ℝ (Fin 16)), by
          rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]⟩
      exact (one_le_linfty_sphere (n := 16) (by norm_num) u0).trans
        (Finset.le_sup' (fun i ↦ √(16 : ℝ) *
          ‖WithLp.toLp ∞ (Matrix.UnitaryGroup.toLinearIsometryEquiv g
            (v i : EuclideanSpace ℝ (Fin 16))).ofLp‖) (Finset.mem_univ (0 : Fin 16)))
    have hconst : (1 : ℝ) = ∫ _g : Matrix.orthogonalGroup (Fin 16) ℝ, (1 : ℝ)
        ∂TauCeti.haarProb (Matrix.orthogonalGroup (Fin 16) ℝ) := by
      rw [integral_const, probReal_univ, one_smul]
    exact hconst.trans_le (integral_mono (integrable_const _) hint hpt)
  exact ⟨hlow, hup⟩

/-- Positive concrete `HasLaw` expectation witness (`n = 16`, `m = 16`): for the pushforward
coordinate vectors under `TauCeti.haarProb (Matrix.orthogonalGroup (Fin 16) ℝ)`, the expected
supremum lies strictly in `[1, 5 * √(log 16)]` with `0 < 5 * √(log 16)`. -/
theorem sphere_linfty_witness_sixteen :
    let v : Fin 16 → sphere (0 : EuclideanSpace ℝ (Fin 16)) 1 :=
      fun i ↦ ⟨EuclideanSpace.single i 1, by simp⟩
    let X : Fin 16 → Matrix.orthogonalGroup (Fin 16) ℝ →
        sphere (0 : EuclideanSpace ℝ (Fin 16)) 1 :=
      fun i g ↦ ⟨Matrix.UnitaryGroup.toLinearIsometryEquiv g
          (v i : EuclideanSpace ℝ (Fin 16)), by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]⟩
    (∀ i, HasLaw (X i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin 16)))
        (TauCeti.haarProb (Matrix.orthogonalGroup (Fin 16) ℝ))) ∧
    ((1 : ℝ) ≤ ∫ g, Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ √(16 : ℝ) * ‖WithLp.toLp ∞ (X i g : EuclideanSpace ℝ (Fin 16)).ofLp‖)
        ∂TauCeti.haarProb (Matrix.orthogonalGroup (Fin 16) ℝ)) ∧
    (∫ g, Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ √(16 : ℝ) * ‖WithLp.toLp ∞ (X i g : EuclideanSpace ℝ (Fin 16)).ofLp‖)
        ∂TauCeti.haarProb (Matrix.orthogonalGroup (Fin 16) ℝ) ≤ 5 * √(Real.log 16)) ∧
    (0 < 5 * √(Real.log 16)) := by
  intro v X
  have hlaw : ∀ i, HasLaw (X i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin 16)))
      (TauCeti.haarProb (Matrix.orthogonalGroup (Fin 16) ℝ)) :=
    fun i ↦ hasLaw_toLinearIsometryEquiv_haarProb_sphere (v i)
  have hw := orthogonalGroup_linfty_witness_sixteen
  have hlog_pos : 0 < 5 * √(Real.log 16) := by
    have : (1 : ℝ) < 16 := by norm_num
    have hlp : 0 < Real.log 16 := Real.log_pos this
    positivity
  exact ⟨hlaw, hw.1, hw.2, hlog_pos⟩

/-- Deterministic `n = 2` sharpness check on `S¹ ⊆ EuclideanSpace ℝ (Fin 2)`:
the balanced diagonal unit vector `u₀ = (1/√2, 1/√2)` attains the universal lower bound `1`, while
the standard basis vector `e₀ = (1, 0)` attains the upper bound `√2 < 5 * √(log 2)`. -/
theorem deterministic_sphere_linfty_sharpness_two :
    ∃ u₀ e₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      √(2 : ℝ) * ‖WithLp.toLp ∞ (u₀ : EuclideanSpace ℝ (Fin 2)).ofLp‖ = 1 ∧
      √(2 : ℝ) * ‖WithLp.toLp ∞ (e₀ : EuclideanSpace ℝ (Fin 2)).ofLp‖ = √2 ∧
      √2 < 5 * √(Real.log 2) := by
  let u₀vec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / √2, 1 / √2]
  have hu₀ : u₀vec ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖u₀vec‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [u₀vec, Fin.sum_univ_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    nlinarith [norm_nonneg u₀vec]
  let e₀vec : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : e₀vec ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp [e₀vec]
  refine ⟨⟨u₀vec, hu₀⟩, ⟨e₀vec, he₀⟩, ?_, ?_, ?_⟩
  · rw [PiLp.norm_toLp]
    have hnorm : ‖u₀vec.ofLp‖ = 1 / √2 := by
      refine le_antisymm ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro i
        fin_cases i <;>
          simp [u₀vec, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]
      · have h0 := norm_le_pi_norm u₀vec.ofLp 0
        simpa [u₀vec, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))] using h0
    rw [hnorm]
    field_simp
  · rw [PiLp.norm_toLp]
    have hnorm : ‖e₀vec.ofLp‖ = 1 := by
      refine le_antisymm ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        fin_cases i <;> simp [e₀vec]
      · have h0 := norm_le_pi_norm e₀vec.ofLp 0
        simpa [e₀vec] using h0
    rw [hnorm, mul_one]
  · have hlt : (2 : ℝ) < 25 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hs := Real.sqrt_lt_sqrt (by norm_num) hlt
    have h5 : √(25 * Real.log 2) = 5 * √(Real.log 2) := by
      rw [show (25 : ℝ) * Real.log 2 = 5 ^ 2 * Real.log 2 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rwa [h5] at hs

end ProbabilityTheory

end Witnesses

end
