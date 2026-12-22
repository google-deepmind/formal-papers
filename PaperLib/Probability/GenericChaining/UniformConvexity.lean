/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.GenericChaining.Defs
public import PaperLib.Probability.GenericChaining.DualSudakov
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.Uniform.Modulus

import PaperLib.Probability.GenericChaining.GrowthFunctional
import Mathlib.Analysis.Convex.Hull
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Uniform $p$-Convexity, Talagrand's $\ell_2$ Entropy Chaining, and Euclidean Ball Bounds

Develops Talagrand's uniform-convexity generic chaining bound, volumetric and dual Sudakov dyadic
entropy estimates on Euclidean balls, and Gaussian / $\gamma_2$ bounds for $\ell_2 \to \ell_\infty$
operator seminorms:

1. **Quantitative uniform $p$-convexity**: `IsUniformlyPConvex`, equivalence with
   `TauCeti.modulusOfConvexity`, homogeneous radius-`R` contraction, `UniformConvexSpace`, and
   `2`-uniform convexity of real inner product spaces (`η = 1 / 8`).
2. **Talagrand's $\ell_2$ dyadic entropy bound (`thm:unif-convex` / Talagrand Thm. 4.1.11)**:
   `ennrealGamma2_subset_closedBall_le_sqrt_tsum_entropy` (factor `19400 + 9600 / √η`) and its
   inner-product specialization
   `ennrealGamma2_subset_closedBall_innerProductSpace_le_sqrt_tsum_entropy`
   (exact parallelogram constant `c_uc = 1 / 4`, factor `6600`), plus `ℝ` forms.
3. **Euclidean unit-ball chaining (`cor:gamma2-ball`)**: volumetric covering
   (`exists_finset_cover_euclideanClosedBall`, `entropyNumber_euclideanClosedBall_seminorm_le`),
   dual Sudakov (`entropyNumber_closedBall_le_dualSudakov`), and dyadic entropy splitting
   (`ennrealGamma2_euclideanClosedBall_le_add_sqrt_log_sSup`,
   `gamma2_euclideanClosedBall_le_dualSudakov`, `gamma2_euclideanClosedBall_le_dualSudakov_max`).
4. **Operator $\ell_2 \to \ell_\infty$ seminorms (`lem:cov1`)**: `opLinftySeminorm`, `opRow`,
   `norm_eq_sup_norm_opRow`, Gaussian maxima (`integral_opLinftySeminorm_stdGaussian_le*`), dyadic
   entropy (`entropyNumber_opLinftySeminorm_closedBall_le*`), and `gamma2` bounds
   (`gamma2_closedBall_opLinftySeminorm_le*`, factor `396000`).
5. **Witnesses**: `exists_nontrivial_uniformlyTwoConvex_gamma2_witness`,
   `not_isUniformlyPConvex_pi_fin_two`, `not_forall_entropyNumber_opLinftySeminorm_le_mul_sqrt_log`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Quantitative Uniform $p$-Convexity and Hilbert Space Contraction -/

section UniformPConvexity

/-- A real seminormed space `E` is quantitatively uniformly `p`-convex with constant `η` if every
pair of vectors in the closed unit ball satisfies
`‖(1 / 2 : ℝ) • (x + y)‖ ≤ 1 - η * ‖x - y‖ ^ p`. -/
def IsUniformlyPConvex (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (p η : ℝ) : Prop :=
  ∀ x y : E, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖(1 / 2 : ℝ) • (x + y)‖ ≤ 1 - η * ‖x - y‖ ^ p

lemma isUniformlyPConvex_def (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] (p η : ℝ) :
    IsUniformlyPConvex E p η =
      (∀ x y : E, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖(1 / 2 : ℝ) • (x + y)‖ ≤ 1 - η * ‖x - y‖ ^ p) := rfl

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

@[simp, grind =] theorem isUniformlyPConvex_iff {p η : ℝ} :
    IsUniformlyPConvex E p η ↔
      ∀ x y : E, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖(1 / 2 : ℝ) • (x + y)‖ ≤ 1 - η * ‖x - y‖ ^ p := Iff.rfl

private lemma norm_half_smul_add (x y : E) : ‖(1 / 2 : ℝ) • (x + y)‖ = ‖x + y‖ / 2 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring

/-- Monotonicity of `IsUniformlyPConvex` in the constant `η`. -/
theorem IsUniformlyPConvex.mono_eta {p η₁ η₂ : ℝ} (h : IsUniformlyPConvex E p η₂) (hη : η₁ ≤ η₂) :
    IsUniformlyPConvex E p η₁ := fun x y hx hy ↦
  (h x y hx hy).trans <| sub_le_sub_left
    (mul_le_mul_of_nonneg_right hη (Real.rpow_nonneg (norm_nonneg _) p)) 1

/-- In a space with nontrivial topology, `IsUniformlyPConvex E p η` forces `η * 2 ^ p ≤ 1`. -/
theorem IsUniformlyPConvex.eta_mul_two_rpow_le_one [NontrivialTopology E] {p η : ℝ}
    (h : IsUniformlyPConvex E p η) : η * (2 : ℝ) ^ p ≤ 1 := by
  obtain ⟨x, hx⟩ := exists_norm_eq E zero_le_one
  have hmid := h x (-x) hx.le (by simpa using hx.le)
  have hdiff : ‖x - -x‖ = 2 := by
    rw [sub_neg_eq_add, ← two_smul ℝ x, norm_smul, Real.norm_of_nonneg zero_le_two, hx, mul_one]
  simp only [add_neg_cancel, smul_zero, norm_zero, hdiff] at hmid
  linarith

/-- Forward lower bound on `TauCeti.modulusOfConvexity` from `IsUniformlyPConvex`. -/
theorem IsUniformlyPConvex.le_modulusOfConvexity {p η : ℝ} (hp : 0 ≤ p) (hη : 0 ≤ η)
    (hcap : η * (2 : ℝ) ^ p ≤ 1) (h : IsUniformlyPConvex E p η) {ε : ℝ}
    (hε : ε ∈ Set.Icc (0 : ℝ) 2) :
    η * ε ^ p ≤ TauCeti.modulusOfConvexity E ε := by
  rw [TauCeti.le_modulusOfConvexity_iff]
  refine ⟨(mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε.1 hε.2 hp) hη).trans hcap,
    fun x y hx hy hxy ↦ ?_⟩
  have hmid := h x y hx hy
  rw [norm_half_smul_add] at hmid
  linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε.1 hxy hp) hη]

/-- Exact characterization of `IsUniformlyPConvex E p η` (`0 ≤ p`, `0 ≤ η`) via
`TauCeti.modulusOfConvexity` on `[0, 2]` in any space with nontrivial topology. -/
theorem isUniformlyPConvex_iff_modulusOfConvexity [NontrivialTopology E] {p η : ℝ}
    (hp : 0 ≤ p) (hη : 0 ≤ η) :
    IsUniformlyPConvex E p η ↔
      ∀ ε ∈ Set.Icc (0 : ℝ) 2, η * ε ^ p ≤ TauCeti.modulusOfConvexity E ε := by
  refine ⟨fun h ε hε ↦ h.le_modulusOfConvexity hp hη h.eta_mul_two_rpow_le_one hε,
    fun h x y hx hy ↦ ?_⟩
  have hmod := (h ‖x - y‖ ⟨norm_nonneg _, (norm_sub_le x y).trans (by linarith)⟩).trans
    (TauCeti.modulusOfConvexity_le E hx hy le_rfl)
  rw [norm_half_smul_add]; linarith

/-- Homogeneous radius-`R` midpoint contraction for `IsUniformlyPConvex E p η` (`1 ≤ p`, `0 ≤ R`).
-/
theorem IsUniformlyPConvex.norm_midpoint_le_of_le {p η R : ℝ} (hp : 1 ≤ p)
    (h : IsUniformlyPConvex E p η) {x y : E} (hR : 0 ≤ R) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    R ^ (p - 1) * ‖(1 / 2 : ℝ) • (x + y)‖ ≤ R ^ p - η * ‖x - y‖ ^ p := by
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · have hx0 : ‖x‖ = 0 := le_antisymm hx (norm_nonneg x)
    have hy0 : ‖y‖ = 0 := le_antisymm hy (norm_nonneg y)
    have hxy0 : ‖x - y‖ = 0 := le_antisymm ((norm_sub_le x y).trans (by linarith)) (norm_nonneg _)
    have hmid0 : ‖(1 / 2 : ℝ) • (x + y)‖ = 0 :=
      le_antisymm ((norm_half_smul_add x y).trans_le (by linarith [norm_add_le x y]))
        (norm_nonneg _)
    rw [hmid0, hxy0, mul_zero, Real.zero_rpow (by linarith), mul_zero, sub_zero]
  · have hinv : 0 ≤ R⁻¹ := inv_nonneg.mpr hRpos.le
    have hunit := h (R⁻¹ • x) (R⁻¹ • y)
      (by rw [norm_smul, Real.norm_of_nonneg hinv]; exact inv_mul_le_one_of_le₀ hx hRpos.le)
      (by rw [norm_smul, Real.norm_of_nonneg hinv]; exact inv_mul_le_one_of_le₀ hy hRpos.le)
    rw [show (1 / 2 : ℝ) • (R⁻¹ • x + R⁻¹ • y) = R⁻¹ • ((1 / 2 : ℝ) • (x + y)) by
          rw [← smul_add, smul_comm],
      norm_smul, Real.norm_of_nonneg hinv,
      show ‖R⁻¹ • x - R⁻¹ • y‖ ^ p = R⁻¹ ^ p * ‖x - y‖ ^ p by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hinv, Real.mul_rpow hinv (norm_nonneg _)]]
      at hunit
    have hmul := mul_le_mul_of_nonneg_left hunit (Real.rpow_pos_of_pos hRpos p).le
    have hR1 : R ^ p * R⁻¹ = R ^ (p - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hRpos, sub_eq_add_neg]
    have hR2 : R ^ p * R⁻¹ ^ p = 1 := by
      rw [← Real.mul_rpow hRpos.le hinv, mul_inv_cancel₀ hRpos.ne', Real.one_rpow]
    linarith [show R ^ p * (R⁻¹ * ‖(1 / 2 : ℝ) • (x + y)‖) = R ^ (p - 1) * ‖(1 / 2 : ℝ) • (x + y)‖
        by rw [← mul_assoc, hR1],
      show R ^ p * (1 - η * (R⁻¹ ^ p * ‖x - y‖ ^ p)) = R ^ p - η * ‖x - y‖ ^ p by
        calc R ^ p * (1 - η * (R⁻¹ ^ p * ‖x - y‖ ^ p))
          _ = R ^ p - η * ((R ^ p * R⁻¹ ^ p) * ‖x - y‖ ^ p) := by ring
          _ = R ^ p - η * ‖x - y‖ ^ p := by rw [hR2, one_mul]]

/-- Quantitative `p`-uniform convexity (`0 < p`, `0 < η`) implies `UniformConvexSpace E`. -/
theorem IsUniformlyPConvex.uniformConvexSpace {p η : ℝ} (hp : 0 < p) (hη : 0 < η)
    (h : IsUniformlyPConvex E p η) : UniformConvexSpace E := by
  refine ⟨fun ε hε ↦ ⟨2 * η * ε ^ p, by positivity, fun x hx y hy hxy ↦ ?_⟩⟩
  have hmid := h x y hx.le hy.le
  rw [norm_half_smul_add] at hmid
  linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε.le hxy hp.le) hη.le]

end UniformPConvexity

section HilbertUniformConvexity

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Exact Hilbert-space midpoint identity on a ball of radius `R`**: if `‖x‖ ≤ R` and `‖y‖ ≤ R`,
then `‖(1 / 2 : ℝ) • (x + y)‖ ^ 2 + ‖x - y‖ ^ 2 / 4 ≤ R ^ 2`. -/
theorem norm_midpoint_sq_add_quarter_norm_sub_sq_le {R : ℝ} {x y : E}
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖(1 / 2 : ℝ) • (x + y)‖ ^ 2 + ‖x - y‖ ^ 2 / 4 ≤ R ^ 2 := by
  have hmid : ‖(1 / 2 : ℝ) • (x + y)‖ ^ 2 = ‖x + y‖ ^ 2 / 4 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
  linarith [parallelogram_law_with_norm ℝ x y,
    pow_le_pow_left₀ (norm_nonneg x) hx 2, pow_le_pow_left₀ (norm_nonneg y) hy 2]

/-- **Every real inner product space is quantitatively `2`-uniformly convex with `η = 1 / 8`**. -/
theorem isUniformlyPConvex_innerProductSpace : IsUniformlyPConvex E 2 (1 / 8) := by
  intro x y hx hy
  have hsq := norm_midpoint_sq_add_quarter_norm_sub_sq_le hx hy
  have hdiff2 : ‖x - y‖ ≤ 2 := (norm_sub_le x y).trans (by linarith)
  have hdiff_sq : ‖x - y‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (x - y)]
  have hgoal_sq : ‖(1 / 2 : ℝ) • (x + y)‖ ^ 2 ≤ (1 - (1 / 8 : ℝ) * ‖x - y‖ ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (‖x - y‖ ^ 2)]
  rw [Real.rpow_two]
  nlinarith [Real.sqrt_le_sqrt hgoal_sq, Real.sqrt_sq (norm_nonneg ((1 / 2 : ℝ) • (x + y))),
    Real.sqrt_sq (show 0 ≤ 1 - (1 / 8 : ℝ) * ‖x - y‖ ^ 2 by linarith)]

/-- Lower bound `ε ^ 2 / 8 ≤ TauCeti.modulusOfConvexity E ε` on `[0, 2]` for any real inner
product space `E`. -/
theorem modulusOfConvexity_innerProductSpace_ge {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 2) :
    (1 / 8 : ℝ) * ε ^ 2 ≤ TauCeti.modulusOfConvexity E ε := by
  simpa only [Real.rpow_two] using
    (isUniformlyPConvex_innerProductSpace (E := E)).le_modulusOfConvexity
      (by norm_num) (by norm_num) (by norm_num) hε

end HilbertUniformConvexity

/-! ### 2. Talagrand's $\ell_2$ Dyadic Entropy Bound on Uniformly $2$-Convex Balls -/

section TalagrandUniformConvexity

/-- **Exact `2`-uniform convexity of the squared norm**: if `IsUniformlyPConvex E 2 η` (`0 < η`),
then for all `x, y : E`,
`‖(1 / 2 : ℝ) • (x + y)‖ ^ 2 ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 - min (1 / 36) (η / 9) * ‖x - y‖ ^ 2`. -/
theorem IsUniformlyPConvex.norm_midpoint_sq_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {η : ℝ} (hη : 0 < η) (huc : IsUniformlyPConvex E 2 η) (x y : E) :
    ‖(1 / 2 : ℝ) • (x + y)‖ ^ 2 ≤
      (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 - min (1 / 36) (η / 9) * ‖x - y‖ ^ 2 := by
  set c : ℝ := min (1 / 36) (η / 9)
  have hc_36 : c ≤ 1 / 36 := min_le_left _ _
  have hc_eta : c ≤ η / 9 := min_le_right _ _
  suffices hkey : ∀ a b : E, ‖b‖ ≤ ‖a‖ →
      ‖(1 / 2 : ℝ) • (a + b)‖ ^ 2 ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 - c * ‖a - b‖ ^ 2 by
    rcases le_total ‖y‖ ‖x‖ with hxy | hyx
    · exact hkey x y hxy
    · simpa only [add_comm y x, norm_sub_rev y x, add_comm (‖y‖ ^ 2) (‖x‖ ^ 2)] using hkey y x hyx
  intro a b hba
  rcases eq_or_lt_of_le (norm_nonneg a) with ha0 | hapos
  · have hb0 : ‖b‖ = 0 := le_antisymm (hba.trans_eq ha0.symm) (norm_nonneg b)
    have hsum0 : ‖(1 / 2 : ℝ) • (a + b)‖ = 0 :=
      le_antisymm ((norm_half_smul_add a b).trans_le (by linarith [norm_add_le a b]))
        (norm_nonneg _)
    have hsub0 : ‖a - b‖ = 0 := le_antisymm ((norm_sub_le a b).trans (by linarith)) (norm_nonneg _)
    rw [hsum0, hsub0, ← ha0, hb0]; norm_num
  · set R : ℝ := ‖a‖; have hinv : 0 ≤ R⁻¹ := inv_nonneg.mpr hapos.le
    set u : E := R⁻¹ • a; set v : E := R⁻¹ • b
    have hu1 : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg hinv, inv_mul_cancel₀ hapos.ne']
    have hv1 : ‖v‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hinv]; exact inv_mul_le_one_of_le₀ hba hapos.le
    suffices hunit : ‖(1 / 2 : ℝ) • (u + v)‖ ^ 2 ≤ (1 + ‖v‖ ^ 2) / 2 - c * ‖u - v‖ ^ 2 by
      have hsc : ∀ z : E, R ^ 2 * ‖R⁻¹ • z‖ ^ 2 = ‖z‖ ^ 2 := fun z ↦ by
        rw [norm_smul, Real.norm_of_nonneg hinv, mul_pow, ← mul_assoc, ← mul_pow,
          mul_inv_cancel₀ hapos.ne', one_pow, one_mul]
      have hmid_uv : ‖(1 / 2 : ℝ) • (a + b)‖ = R * ‖(1 / 2 : ℝ) • (u + v)‖ := by
        rw [show a + b = R • (u + v) by
          rw [smul_add, smul_inv_smul₀ hapos.ne', smul_inv_smul₀ hapos.ne'],
          smul_comm, norm_smul, Real.norm_of_nonneg hapos.le]
      rw [hmid_uv, mul_pow]
      refine (mul_le_mul_of_nonneg_left hunit (sq_nonneg R)).trans_eq ?_
      have hdiff_sq : R ^ 2 * ‖u - v‖ ^ 2 = ‖a - b‖ ^ 2 := by
        rw [show u - v = R⁻¹ • (a - b) by rw [smul_sub]]; exact hsc (a - b)
      rw [show R ^ 2 * ((1 + ‖v‖ ^ 2) / 2 - c * ‖u - v‖ ^ 2) =
        (R ^ 2 + R ^ 2 * ‖v‖ ^ 2) / 2 - c * (R ^ 2 * ‖u - v‖ ^ 2) by ring, hsc b, hdiff_sq]
    by_cases hv_third : 1 - ‖v‖ ≥ ‖u - v‖ / 3
    · have htri : ‖(1 / 2 : ℝ) • (u + v)‖ ≤ (1 + ‖v‖) / 2 := by
        rw [norm_half_smul_add]; linarith [norm_add_le u v, hu1]
      linarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
        pow_le_pow_left₀ (by positivity : 0 ≤ ‖u - v‖ / 3) hv_third 2,
        show (1 + ‖v‖ ^ 2) / 2 - ((1 + ‖v‖) / 2) ^ 2 = (1 - ‖v‖) ^ 2 / 4 by ring,
        mul_le_mul_of_nonneg_right hc_36 (sq_nonneg ‖u - v‖)]
    · push Not at hv_third
      have huv_le : ‖u - v‖ ≤ 1 + ‖v‖ := by have h := norm_sub_le u v; rwa [hu1] at h
      have hv_ge : (1 / 4 : ℝ) ≤ ‖v‖ := by linarith
      have hv_pos : 0 < ‖v‖ := by linarith
      set v' : E := ‖v‖⁻¹ • v
      have hv'1 : ‖v'‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
      have hvv' : ‖v' - v‖ = 1 - ‖v‖ := by
        rw [show v' - v = (1 - ‖v‖) • v' by rw [sub_smul, one_smul, smul_inv_smul₀ hv_pos.ne'],
          norm_smul, Real.norm_of_nonneg (by linarith), hv'1, mul_one]
      have huv' : (2 / 3 : ℝ) * ‖u - v‖ ≤ ‖u - v'‖ := by
        linarith [show ‖u - v‖ ≤ ‖u - v'‖ + ‖v' - v‖ by
          simpa [sub_add_sub_cancel] using norm_add_le (u - v') (v' - v)]
      have huv'_sq : (4 / 9 : ℝ) * ‖u - v‖ ^ 2 ≤ ‖u - v'‖ ^ 2 := by
        linarith [pow_le_pow_left₀ (by positivity) huv' 2]
      have huc_uv' := huc u v' hu1.le hv'1.le; rw [Real.rpow_two] at huc_uv'
      have hmid_bound : ‖(1 / 2 : ℝ) • (u + v)‖ ≤ (1 + ‖v‖) / 2 - ‖v‖ * η * ‖u - v'‖ ^ 2 := by
        have hdecomp : (1 / 2 : ℝ) • (u + v) =
            ‖v‖ • ((1 / 2 : ℝ) • (u + v')) + ((1 - ‖v‖) / 2) • u := by
          rw [show u + v = ‖v‖ • (u + v') + (1 - ‖v‖) • u by
                rw [smul_add, smul_inv_smul₀ hv_pos.ne', sub_smul, one_smul]; abel,
            smul_add, smul_comm (1 / 2 : ℝ) ‖v‖, smul_smul (1 / 2 : ℝ) (1 - ‖v‖) u,
            show (1 / 2 : ℝ) * (1 - ‖v‖) = (1 - ‖v‖) / 2 by ring]
        rw [hdecomp]
        have hnu : ‖((1 - ‖v‖) / 2) • u‖ = (1 - ‖v‖) / 2 := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), hu1, mul_one]
        have hnv : ‖‖v‖ • ((1 / 2 : ℝ) • (u + v'))‖ = ‖v‖ * ‖(1 / 2 : ℝ) • (u + v')‖ := by
          rw [norm_smul, Real.norm_of_nonneg hv_pos.le]
        linarith [norm_add_le (‖v‖ • ((1 / 2 : ℝ) • (u + v'))) (((1 - ‖v‖) / 2) • u),
          mul_le_mul_of_nonneg_left huc_uv' hv_pos.le]
      set D : ℝ := c * ‖u - v‖ ^ 2
      have hD_nn : 0 ≤ D := mul_nonneg (lt_min (by norm_num) (by positivity)).le (sq_nonneg _)
      have hD_le : D ≤ ‖v‖ * η * ‖u - v'‖ ^ 2 :=
        ((mul_le_mul_of_nonneg_right hc_eta (sq_nonneg _)).trans_eq (by ring)).trans
          (mul_le_mul (mul_le_mul_of_nonneg_right hv_ge hη.le) huv'_sq (by positivity)
            (by positivity))
      have hD_quarter : D ≤ 1 / 9 := by
        have huv4 : ‖u - v‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (u - v)]
        nlinarith [sq_nonneg ‖u - v‖]
      have hsq_D := pow_le_pow_left₀ (norm_nonneg _) (by linarith :
        ‖(1 / 2 : ℝ) • (u + v)‖ ≤ (1 + ‖v‖) / 2 - D) 2
      linarith [show (1 + ‖v‖ ^ 2) / 2 - ((1 + ‖v‖) / 2) ^ 2 = (1 - ‖v‖) ^ 2 / 4 by ring,
        show ((1 + ‖v‖) / 2 - D) ^ 2 = ((1 + ‖v‖) / 2) ^ 2 - D * (1 + ‖v‖ - D) by ring,
        le_mul_of_one_le_right hD_nn (by linarith : 1 ≤ 1 + ‖v‖ - D), sq_nonneg (1 - ‖v‖)]

private noncomputable def convMinNormSq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Set E) : ℝ :=
  sInf ((fun x : E ↦ ‖x‖ ^ 2) '' convexHull ℝ A)

private lemma convMinNormSq_nonneg {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Set E) : 0 ≤ convMinNormSq A :=
  Real.sInf_nonneg (by rintro _ ⟨x, _, rfl⟩; exact sq_nonneg _)

private lemma convMinNormSq_le_norm_sq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} {x : E} (hx : x ∈ convexHull ℝ A) : convMinNormSq A ≤ ‖x‖ ^ 2 :=
  csInf_le ⟨0, by rintro _ ⟨y, _, rfl⟩; exact sq_nonneg _⟩ ⟨x, hx, rfl⟩

private lemma convMinNormSq_le_one {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} (hA : A.Nonempty) (hball : A ⊆ Metric.closedBall (0 : E) 1) :
    convMinNormSq A ≤ 1 := by
  obtain ⟨x, hx⟩ := hA
  have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hball hx
  exact (convMinNormSq_le_norm_sq (subset_convexHull ℝ A hx)).trans
    ((pow_le_pow_left₀ (norm_nonneg x) hx1 2).trans_eq (one_pow 2))

private lemma convMinNormSq_anti {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Set E} (hA : A.Nonempty) (hAB : A ⊆ B) : convMinNormSq B ≤ convMinNormSq A :=
  csInf_le_csInf ⟨0, by rintro _ ⟨y, _, rfl⟩; exact sq_nonneg _⟩
    ((hA.mono (subset_convexHull ℝ A)).image _) (image_mono (convexHull_mono hAB))

private lemma exists_mem_convexHull_norm_sq_lt {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {A : Set E} (hA : A.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z ∈ convexHull ℝ A, ‖z‖ ^ 2 < convMinNormSq A + δ := by
  obtain ⟨_, ⟨z, hz, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
    ((hA.mono (subset_convexHull ℝ A)).image _) (lt_add_of_pos_right (convMinNormSq A) hδ)
  exact ⟨z, hz, hlt⟩

private lemma convex_seminorm_ball {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Seminorm ℝ E) (x₀ : E) (r : ℝ) : Convex ℝ {w : E | p (w - x₀) ≤ r} := by
  intro u hu v hv a b ha hb hab
  have hrew : (a • u + b • v) - x₀ = a • (u - x₀) + b • (v - x₀) := by
    rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
  rw [mem_ofPred_eq, hrew]
  calc p (a • (u - x₀) + b • (v - x₀))
    _ ≤ p (a • (u - x₀)) + p (b • (v - x₀)) := map_add_le_add p _ _
    _ = a * p (u - x₀) + b * p (v - x₀) := by
        rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left hu ha)
        (mul_le_mul_of_nonneg_left hv hb)
    _ = r := by rw [← add_mul, hab, one_mul]

/-- Core Talagrand `2`-uniform-convexity growth step: given `m` nonempty subsets
`H i ⊆ B_p(x i, a / 4)` around `a`-separated centers (`a > 0`) and an internal `p`-cover of the
unit ball of size `< m` and radius `e_r > 0`, some piece `H i` satisfies
`convMinNormSq (⋃ j, H j) + (c_uc / 8) * (a / e_r) ^ 2 ≤ convMinNormSq (H i)`. -/
private lemma talagrand_uc_growth_step {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {c_uc : ℝ} (hc_pos : 0 < c_uc)
    (hsq_uc : ∀ x y : E,
      ‖(1 / 2 : ℝ) • (x + y)‖ ^ 2 ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 - c_uc * ‖x - y‖ ^ 2)
    (p : Seminorm ℝ E) {m : ℕ} {a e_r : ℝ} (ha : 0 < a) (he_pos : 0 < e_r)
    (hcov : HasQuasiCover (Metric.closedBall (0 : E) 1) (fun x y ↦ p (x - y)) (m - 1) e_r)
    (hm_ge : 2 ≤ m) {H : Fin m → Set E} (hH_ne : ∀ i, (H i).Nonempty)
    {x : Fin m → E} (hx_sep : ∀ i j, i ≠ j → a ≤ p (x i - x j))
    (hH_ball : ∀ i, ∀ y ∈ H i, p (x i - y) ≤ a / 4) :
    ∃ i : Fin m, convMinNormSq (⋃ j, H j) + (c_uc / 8) * (a / e_r) ^ 2 ≤ convMinNormSq (H i) := by
  classical
  obtain ⟨F, hF_card, _, hF_cov⟩ := hcov
  have hF_lt : F.card < m := Nat.lt_of_le_of_lt hF_card (Nat.sub_lt (by omega) one_pos)
  set U : Set E := ⋃ j, H j
  have hU_ne : U.Nonempty := (hH_ne ⟨0, by omega⟩).mono (subset_iUnion H _)
  have hsep_conv : ∀ i j : Fin m, i ≠ j → ∀ z₁ ∈ convexHull ℝ (H i), ∀ z₂ ∈ convexHull ℝ (H j),
      a / 2 ≤ p (z₁ - z₂) := by
    intro i j hij z₁ hz₁ z₂ hz₂
    have hball_conv : ∀ k : Fin m, convexHull ℝ (H k) ⊆ {w : E | p (w - x k) ≤ a / 4} := fun k ↦
      convexHull_min (fun y hy ↦ by
        rw [mem_ofPred_eq, ← map_neg_eq_map, neg_sub]; exact hH_ball k y hy)
        (convex_seminorm_ball p (x k) (a / 4))
    have h1 : p (x i - z₁) ≤ a / 4 := by rw [← map_neg_eq_map, neg_sub]; exact hball_conv i hz₁
    have h2 : p (z₂ - x j) ≤ a / 4 := hball_conv j hz₂
    have htri : p (x i - x j) ≤ p (x i - z₁) + p (z₁ - z₂) + p (z₂ - x j) := by
      rw [show x i - x j = (x i - z₁) + (z₁ - z₂) + (z₂ - x j) by abel]
      exact (map_add_le_add p _ _).trans (add_le_add_left (map_add_le_add p _ _) _)
    linarith [hx_sep i j hij]
  by_contra hall; push Not at hall
  have hne_fin : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  set M : ℝ := Finset.univ.sup' hne_fin (fun i : Fin m ↦ convMinNormSq (H i))
  have hM_lt : M < convMinNormSq U + (c_uc / 8) * (a / e_r) ^ 2 :=
    (Finset.sup'_lt_iff hne_fin).mpr fun i _ ↦ hall i
  set gap : ℝ := convMinNormSq U + (c_uc / 8) * (a / e_r) ^ 2 - M
  have hδ_pos : 0 < gap / 2 := by have : 0 < gap := sub_pos.mpr hM_lt; positivity
  obtain ⟨z₀, hz₀_mem, hz₀_lt⟩ := exists_mem_convexHull_norm_sq_lt hU_ne hδ_pos
  choose z hz_mem hz_lt using fun i : Fin m ↦ exists_mem_convexHull_norm_sq_lt (hH_ne i) hδ_pos
  set ρ : ℝ := a / (4 * e_r)
  have hρ_pos : 0 < ρ := by positivity
  have hnorm_lt : ∀ i : Fin m, ‖z i - z₀‖ < ρ := fun i ↦ by
    have hmid_U : (1 / 2 : ℝ) • (z i + z₀) ∈ convexHull ℝ U := by
      simpa [smul_add] using (convex_convexHull ℝ U)
        (convexHull_mono (subset_iUnion H i) (hz_mem i)) hz₀_mem
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have huc_step := (convMinNormSq_le_norm_sq hmid_U).trans (hsq_uc (z i) z₀)
    have hi_le_M : convMinNormSq (H i) ≤ M :=
      Finset.le_sup' (fun j : Fin m ↦ convMinNormSq (H j)) (Finset.mem_univ i)
    have hsq_lt : c_uc * ‖z i - z₀‖ ^ 2 < c_uc * ρ ^ 2 := by
      have hρ_sq : c_uc * ρ ^ 2 = (c_uc / 16) * (a / e_r) ^ 2 := by dsimp only [ρ]; ring
      have h2 : (M - convMinNormSq U) / 2 + gap / 2 = (c_uc / 16) * (a / e_r) ^ 2 := by
        dsimp only [gap]; ring
      linarith [hz_lt i]
    nlinarith [lt_of_mul_lt_mul_left hsq_lt hc_pos.le, norm_nonneg (z i - z₀)]
  set supD : ℝ := Finset.univ.sup' hne_fin (fun k : Fin m ↦ ‖z k - z₀‖)
  have hmax_lt : supD < ρ := (Finset.sup'_lt_iff hne_fin).mpr fun k _ ↦ hnorm_lt k
  have hsupD_nn : 0 ≤ supD := le_trans (norm_nonneg _)
    (Finset.le_sup' (fun k : Fin m ↦ ‖z k - z₀‖) (Finset.mem_univ ⟨0, by omega⟩))
  set ρ' : ℝ := (supD + ρ) / 2 with hρ'_def
  have hρ'_pos : 0 < ρ' := by linarith
  have hscaled'_mem : ∀ k : Fin m, ρ'⁻¹ • (z k - z₀) ∈ Metric.closedBall (0 : E) 1 := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hρ'_pos.le)]
    have hk_le : ‖z k - z₀‖ ≤ supD :=
      Finset.le_sup' (fun j : Fin m ↦ ‖z j - z₀‖) (Finset.mem_univ k)
    exact inv_mul_le_one_of_le₀ (hk_le.trans (by linarith)) hρ'_pos.le
  choose c hcF hcp using fun k : Fin m ↦ hF_cov _ (hscaled'_mem k)
  obtain ⟨i, j, hij, hceq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin m ↦ (⟨c k, hcF k⟩ : F)) (by rw [Fintype.card_coe, Fintype.card_fin]; exact hF_lt)
  have htri_sc : p (ρ'⁻¹ • (z i - z j)) ≤ 2 * e_r := by
    rw [show ρ'⁻¹ • (z i - z j) = (ρ'⁻¹ • (z i - z₀) - c i) + (c j - ρ'⁻¹ • (z j - z₀)) by
          rw [Subtype.mk.inj hceq]; simp only [smul_sub]; abel]
    have hsym : p (c j - ρ'⁻¹ • (z j - z₀)) = p (ρ'⁻¹ • (z j - z₀) - c j) := by
      rw [← map_neg_eq_map, neg_sub]
    linarith [map_add_le_add p (ρ'⁻¹ • (z i - z₀) - c i) (c j - ρ'⁻¹ • (z j - z₀)), hcp i, hcp j]
  rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hρ'_pos.le)] at htri_sc
  have hp_le : p (z i - z j) ≤ ρ' * (2 * e_r) := by
    have h := mul_le_mul_of_nonneg_left htri_sc hρ'_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hρ'_pos.ne', one_mul] at h
  have hstrict : ρ' * (2 * e_r) < a / 2 := by
    rw [← show ρ * (2 * e_r) = a / 2 by dsimp only [ρ]; field_simp [he_pos.ne']; ring]
    exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
  linarith [hsep_conv i j hij (z i) (hz_mem i) (z j) (hz_mem j)]

/-- Master Talagrand `2`-uniform-convexity $\ell_2$ dyadic entropy bound (`ℝ≥0∞` form) from any
squared-norm uniform convexity inequality with constant `c_uc > 0`. -/
private theorem ennrealGamma2_subset_closedBall_le_of_norm_midpoint_sq {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {c_uc : ℝ} (hc_pos : 0 < c_uc)
    (hsq_uc : ∀ x y : E,
      ‖(1 / 2 : ℝ) • (x + y)‖ ^ 2 ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 - c_uc * ‖x - y‖ ^ 2)
    (p : Seminorm ℝ E) {T : Set E} (hT : T ⊆ Metric.closedBall (0 : E) 1)
    (hfin : ∀ h : ℕ, ennrealEntropyNumber (Metric.closedBall (0 : E) 1)
      (fun x y ↦ p (x - y)) (2 ^ (2 ^ h)) ≠ ⊤)
    (hsum : Summable fun h : ℕ ↦ ((2 : ℝ) ^ ((h : ℝ) / 2) *
      entropyNumber (Metric.closedBall (0 : E) 1) (fun x y ↦ p (x - y)) (2 ^ (2 ^ h))) ^ 2) :
    ennrealGamma2 T (fun x y ↦ p (x - y)) ≤
      ENNReal.ofReal ((200 + 3200 / Real.sqrt c_uc) *
        Real.sqrt (∑' h : ℕ, ((2 : ℝ) ^ ((h : ℝ) / 2) *
          entropyNumber (Metric.closedBall (0 : E) 1)
            (fun x y ↦ p (x - y)) (2 ^ (2 ^ h))) ^ 2)) := by
  let B : Set E := Metric.closedBall (0 : E) 1; let dp : E → E → ℝ := fun x y ↦ p (x - y)
  let e : ℕ → ℝ := fun h ↦ entropyNumber B dp (2 ^ (2 ^ h))
  let S : ℝ := Real.sqrt (∑' h : ℕ, ((2 : ℝ) ^ ((h : ℝ) / 2) * e h) ^ 2)
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  have htsum_nn : 0 ≤ ∑' h : ℕ, ((2 : ℝ) ^ ((h : ℝ) / 2) * e h) ^ 2 :=
    tsum_nonneg fun _ ↦ sq_nonneg _
  have hdiam_le : quasiEDiam dp T ≤ ENNReal.ofReal (4 * S) := by
    have he0_le : e 0 ≤ S := by
      have h0 : ((2 : ℝ) ^ (((0 : ℕ) : ℝ) / 2) * e 0) ^ 2 ≤
          ∑' h : ℕ, ((2 : ℝ) ^ ((h : ℝ) / 2) * e h) ^ 2 :=
        hsum.le_tsum 0 fun _ _ ↦ sq_nonneg _
      have h0' : e 0 ^ 2 ≤ ∑' h : ℕ, ((2 : ℝ) ^ ((h : ℝ) / 2) * e h) ^ 2 := by
        simpa only [Nat.cast_zero, zero_div, Real.rpow_zero, one_mul] using h0
      exact (Real.sqrt_sq (entropyNumber_nonneg B dp (2 ^ (2 ^ (0 : ℕ))))).symm.trans_le
        (Real.sqrt_le_sqrt h0')
    have h4 : quasiEDiam dp B ≤ ENNReal.ofReal (4 * e 0) := by
      have h' : quasiEDiam dp B ≤
          ENNReal.ofReal 4 * ennrealEntropyNumber B dp (2 ^ (2 ^ (0 : ℕ))) := by
        simpa only [show (2 : ℕ) ^ (2 ^ (0 : ℕ)) = 2 by decide] using
          quasiEDiam_seminorm_le_four_mul_entropyNumber_two p
            (Metric.mem_closedBall_self zero_le_one) fun _ hx ↦ by
              simpa [Metric.mem_closedBall, dist_zero_right] using hx
      rwa [← ENNReal.ofReal_toReal (hfin 0), ← entropyNumber_def,
        ← ENNReal.ofReal_mul (by norm_num)] at h'
    exact (quasiEDiam_mono hT).trans (h4.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · have hdiam0 : quasiEDiam dp T = 0 :=
      le_antisymm (hdiam_le.trans (by rw [← hS0, mul_zero, ENNReal.ofReal_zero])) bot_le
    rcases T.eq_empty_or_nonempty with rfl | _
    · simp
    · refine le_of_eq_of_le (le_antisymm (ennrealGamma2_le_of_forall
        (isAdmissiblePartitionSeq_const T) fun x hx ↦ ?_) bot_le) bot_le
      have hc : ∀ h, cellOf (fun _ ↦ {T}) h x = T := fun _ ↦
        (isAdmissiblePartitionSeq_const T).cellOf_eq_of_mem (Finset.mem_singleton_self T) hx
      simp [ennrealCellCost_def, hc, show quasiEDiam (fun x y ↦ p (x - y)) T = 0 from hdiam0]
  · suffices h_eps : ∀ ε : ℝ, 0 < ε →
        ennrealGamma2 T dp ≤ ENNReal.ofReal ((200 + 3200 / Real.sqrt c_uc) * (S + 2 * ε)) by
      refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
      have hC_pos : 0 < 200 + 3200 / Real.sqrt c_uc := by positivity
      set ε : ℝ := (η : ℝ) / (2 * (200 + 3200 / Real.sqrt c_uc))
      refine (h_eps ε (div_pos (by exact_mod_cast hη) (by positivity))).trans_eq ?_
      rw [show (200 + 3200 / Real.sqrt c_uc) * (S + 2 * ε) =
            (200 + 3200 / Real.sqrt c_uc) * S + (η : ℝ) by dsimp only [ε]; field_simp [hC_pos.ne'],
        ENNReal.ofReal_add (by positivity) (NNReal.coe_nonneg η), ENNReal.ofReal_coe_nnreal]
    intro ε hε_pos
    let δ : ℕ → ℝ := fun h ↦ ε * (2 : ℝ) ^ (-(h : ℝ))
    let er : ℕ → ℝ := fun h ↦ e h + δ h
    have her_pos : ∀ h : ℕ, 0 < er h := fun h ↦
      add_pos_of_nonneg_of_pos (entropyNumber_nonneg _ _ _) (by positivity)
    have hcov_er : ∀ h : ℕ, HasQuasiCover B dp (2 ^ (2 ^ h)) (er h) := fun h ↦
      hasQuasiCover_of_ennrealEntropyNumber_lt <| by
        rw [← ENNReal.ofReal_toReal (hfin h)]
        exact (ENNReal.ofReal_lt_ofReal_iff (her_pos h)).mpr (lt_add_of_pos_right _ (by positivity))
    let w : ℕ → ℝ := fun h ↦ ((2 : ℝ) ^ ((h : ℝ) / 2) * er h) ^ 2
    have hb_sq : ∀ h : ℕ, ((2 : ℝ) ^ ((h : ℝ) / 2) * δ h) ^ 2 = ε ^ 2 * (1 / 2 : ℝ) ^ h :=
      fun h ↦ by
        dsimp only [δ]
        rw [show (2 : ℝ) ^ ((h : ℝ) / 2) * (ε * (2 : ℝ) ^ (-(h : ℝ))) =
              ε * (2 : ℝ) ^ (-(h : ℝ) / 2) by
              rw [mul_left_comm, ← Real.rpow_add zero_lt_two,
                show (h : ℝ) / 2 + -(h : ℝ) = -(h : ℝ) / 2 by ring],
          mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-(h : ℝ) / 2)) 2, ← Real.rpow_mul zero_le_two,
          show -(h : ℝ) / 2 * ((2 : ℕ) : ℝ) = -(h : ℝ) by push_cast; ring,
          Real.rpow_neg zero_le_two, Real.rpow_natCast, ← inv_pow, one_div]
    have hsum_b : Summable fun h : ℕ ↦ ((2 : ℝ) ^ ((h : ℝ) / 2) * δ h) ^ 2 := by
      simp_rw [hb_sq]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (ε ^ 2)
    have htsum_b : (∑' h : ℕ, ((2 : ℝ) ^ ((h : ℝ) / 2) * δ h) ^ 2) = 2 * ε ^ 2 := by
      simp_rw [hb_sq]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    have hsum_w : Summable w := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun h ↦ by
        dsimp only [w, er]
        nlinarith [sq_nonneg ((2 : ℝ) ^ ((h : ℝ) / 2) * e h - (2 : ℝ) ^ ((h : ℝ) / 2) * δ h)])
      ((hsum.mul_left 2).add (hsum_b.mul_left 2))
    let Sε : ℝ := Real.sqrt (∑' h : ℕ, w h)
    have hw_pos : 0 < ∑' h : ℕ, w h := lt_of_lt_of_le
      (sq_pos_of_pos (mul_pos (by positivity) (her_pos 0))) (hsum_w.le_tsum 0 fun _ _ ↦ sq_nonneg _)
    have hSε_pos : 0 < Sε := Real.sqrt_pos.mpr hw_pos
    have hSε_bound : Sε ≤ S + 2 * ε := by
      refine (Real.sqrt_le_sqrt (hsum_w.tsum_le_of_sum_range_le fun N ↦ ?_)).trans_eq
        (Real.sqrt_sq (by positivity))
      let a : ℕ → ℝ := fun h ↦ (2 : ℝ) ^ ((h : ℝ) / 2) * e h
      let b : ℕ → ℝ := fun h ↦ (2 : ℝ) ^ ((h : ℝ) / 2) * δ h
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range N) a b
      have hSa : (∑ h ∈ Finset.range N, a h ^ 2) ≤ S ^ 2 := by
        rw [Real.sq_sqrt htsum_nn]; exact hsum.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
      have hSb : (∑ h ∈ Finset.range N, b h ^ 2) ≤ 2 * ε ^ 2 := by
        rw [← htsum_b]; exact hsum_b.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
      have hsqrt_a := (Real.sqrt_le_sqrt hSa).trans_eq (Real.sqrt_sq hS_nn)
      have hsqrt_b :=
        (Real.sqrt_le_sqrt (hSb.trans (by nlinarith : 2 * ε ^ 2 ≤ (2 * ε) ^ 2))).trans_eq
          (Real.sqrt_sq (by positivity))
      have hexp : ∑ h ∈ Finset.range N, w h = (∑ h ∈ Finset.range N, a h ^ 2) +
          2 * (∑ h ∈ Finset.range N, a h * b h) + ∑ h ∈ Finset.range N, b h ^ 2 := by
        simp_rw [show ∀ h, w h = a h ^ 2 + 2 * (a h * b h) + b h ^ 2 from fun h ↦ by
          dsimp only [w, a, b, er]; ring, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hexp]
      nlinarith [mul_le_mul hsqrt_a hsqrt_b (Real.sqrt_nonneg _) hS_nn, sq_nonneg ε]
    let tail : ℕ → ℝ := fun h ↦ ∑' k : ℕ, w (h + k)
    have htail_step : ∀ h, tail h = w h + tail (h + 1) := fun h ↦ by
      have hs : Summable fun k : ℕ ↦ w (h + k) := by
        simpa only [add_comm] using (summable_nat_add_iff h).mpr hsum_w
      dsimp only [tail]; rw [hs.tsum_eq_zero_add, add_zero]
      exact congrArg (w h + ·) (tsum_congr fun k ↦ by congr 1; omega)
    let F : ℕ → Set E → ℝ := fun h A ↦ (1 - convMinNormSq A) + tail h / Sε ^ 2
    let c_star : ℝ := Real.sqrt c_uc / (2 * Sε)
    have hF_growth : SatisfiesGrowthCondition dp T 4 c_star F := by
      refine ⟨le_rfl, by positivity, ?_, ?_, ?_, ?_⟩
      · intro h A hAne hAT
        exact add_nonneg (sub_nonneg.mpr (convMinNormSq_le_one hAne (hAT.trans hT)))
          (div_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg Sε))
      · intro h A₁ A₂ hA₁ne hA₁₂ _; dsimp only [F]; linarith [convMinNormSq_anti hA₁ne hA₁₂]
      · intro h A _ _; dsimp only [F]
        linarith [div_le_div_of_nonneg_right
          (by linarith [htail_step h, sq_nonneg ((2 : ℝ) ^ ((h : ℝ) / 2) * er h)] :
            tail (h + 1) ≤ tail h) (sq_nonneg Sε)]
      · intro h a ha H hH_ne hsep
        obtain ⟨x, _, hx_sep, hH_ball⟩ := hsep
        have hm_ge : 2 ≤ admissibleCard (h + 1) := by
          rw [admissibleCard_succ]
          exact (by decide : 2 ≤ 2 ^ 2 ^ 1).trans (Nat.pow_le_pow_right two_pos
            (Nat.pow_le_pow_right two_pos (Nat.succ_le_succ h.zero_le)))
        have hcov_h : HasQuasiCover B dp (admissibleCard (h + 1) - 1) (er h) := by
          refine (hcov_er h).mono_card ?_; rw [admissibleCard_succ]
          have hpos : 2 ≤ 2 ^ (2 ^ h) :=
            (pow_one 2).symm.trans_le (Nat.pow_le_pow_right two_pos Nat.one_le_two_pow)
          have hmul : 2 ^ (2 ^ h) * 2 ^ (2 ^ h) = 2 ^ (2 ^ (h + 1)) := by
            rw [← pow_add, ← two_mul, ← pow_succ']
          have hlt : 2 ^ (2 ^ h) < 2 ^ (2 ^ (h + 1)) := by nlinarith
          omega
        obtain ⟨i, hi_drop⟩ := talagrand_uc_growth_step hc_pos hsq_uc p ha (her_pos h) hcov_h
          hm_ge hH_ne hx_sep (fun k y hy ↦ (hH_ball k hy).2)
        refine ⟨i, ?_⟩
        have hdiff_F : F h (⋃ j, H j) - F (h + 1) (H i) =
            (convMinNormSq (H i) - convMinNormSq (⋃ j, H j)) + w h / Sε ^ 2 := by
          dsimp only [F]; rw [htail_step h, add_div]; ring
        have hamgm : c_star * a * (2 : ℝ) ^ ((h : ℝ) / 2) ≤
            (c_uc / 8) * (a / er h) ^ 2 + w h / Sε ^ 2 := by
          set X : ℝ := Real.sqrt (c_uc / 8) * (a / er h)
          set Y : ℝ := ((2 : ℝ) ^ ((h : ℝ) / 2) * er h) / Sε
          have hX2 : X ^ 2 = (c_uc / 8) * (a / er h) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
          have hY2 : Y ^ 2 = w h / Sε ^ 2 := by dsimp only [Y, w]; rw [div_pow]
          have hXY : 2 * X * Y =
              (2 * Real.sqrt (c_uc / 8) / Sε) * a * (2 : ℝ) ^ ((h : ℝ) / 2) := by
            dsimp only [X, Y]; field_simp [(her_pos h).ne', hSε_pos.ne']
          have hc_cmp : c_star ≤ 2 * Real.sqrt (c_uc / 8) / Sε := by
            rw [show c_star = (Real.sqrt c_uc / 2) / Sε by dsimp only [c_star]; ring]
            refine div_le_div_of_nonneg_right ?_ hSε_pos.le
            have hsq_le : (Real.sqrt c_uc / 2) ^ 2 ≤ (2 * Real.sqrt (c_uc / 8)) ^ 2 := by
              rw [div_pow, mul_pow, Real.sq_sqrt hc_pos.le, Real.sq_sqrt (by positivity)]; linarith
            nlinarith [Real.sqrt_le_sqrt hsq_le,
              Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt c_uc / 2),
              Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt (c_uc / 8))]
          have hmul_cmp : c_star * a * (2 : ℝ) ^ ((h : ℝ) / 2) ≤ 2 * X * Y := by
            rw [hXY]; exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hc_cmp ha.le) (by positivity)
          nlinarith [sq_nonneg (X - Y), hX2, hY2]
        linarith
    have hF0_le : F 0 T ≤ 2 := by
      dsimp only [F, tail, Sε]; simp only [zero_add]
      rw [Real.sq_sqrt hw_pos.le, div_self hw_pos.ne']; linarith [convMinNormSq_nonneg T]
    have h1 : 200 * ((1 : ℝ) ^ 2 * 4 / c_star) * F 0 T ≤
        (3200 / Real.sqrt c_uc) * (S + 2 * ε) := by
      rw [show 200 * ((1 : ℝ) ^ 2 * 4 / c_star) = 1600 * Sε / Real.sqrt c_uc by
        dsimp only [c_star]; field_simp [(Real.sqrt_pos.mpr hc_pos).ne', hSε_pos.ne']; ring]
      have h2 : 1600 * Sε / Real.sqrt c_uc * F 0 T ≤ (3200 / Real.sqrt c_uc) * Sε := by
        linarith [mul_le_mul_of_nonneg_left hF0_le (by positivity : 0 ≤ 1600 * Sε / Real.sqrt c_uc),
          show 1600 * Sε / Real.sqrt c_uc * 2 = (3200 / Real.sqrt c_uc) * Sε by ring]
      exact h2.trans (mul_le_mul_of_nonneg_left hSε_bound (by positivity))
    have h2 : ENNReal.ofReal (50 * 1) * quasiEDiam dp T ≤ ENNReal.ofReal (200 * (S + 2 * ε)) := by
      refine (mul_le_mul_right hdiam_le _).trans ?_
      rw [← ENNReal.ofReal_mul (by norm_num)]; exact ENNReal.ofReal_le_ofReal (by linarith)
    refine ((isPseudoQuasiMetric_seminorm p).ennrealGamma2_le_of_growth hF_growth).trans
      ((add_le_add (ENNReal.ofReal_le_ofReal h1) h2).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)

/-- **Talagrand's $\ell_2$ dyadic entropy bound on `2`-uniformly convex balls (`ℝ≥0∞` form)**:
for any `2`-uniformly convex space (`IsUniformlyPConvex E 2 η`, `0 < η`), seminorm `p`, and
`T ⊆ Metric.closedBall 0 1`, bounds `ennrealGamma2 T d_p` by the $\ell_2$ sum of dyadic entropy
numbers with explicit factor `19400 + 9600 / √η`. -/
theorem ennrealGamma2_subset_closedBall_le_sqrt_tsum_entropy {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {η : ℝ} (hη : 0 < η)
    (huc : IsUniformlyPConvex E 2 η) (p : Seminorm ℝ E) {T : Set E}
    (hT : T ⊆ Metric.closedBall (0 : E) 1)
    (hfin : ∀ h : ℕ, ennrealEntropyNumber (Metric.closedBall (0 : E) 1)
      (fun x y ↦ p (x - y)) (2 ^ (2 ^ h)) ≠ ⊤)
    (hsum : Summable fun h : ℕ ↦ ((2 : ℝ) ^ ((h : ℝ) / 2) *
      entropyNumber (Metric.closedBall (0 : E) 1) (fun x y ↦ p (x - y)) (2 ^ (2 ^ h))) ^ 2) :
    ennrealGamma2 T (fun x y ↦ p (x - y)) ≤
      ENNReal.ofReal ((19400 + 9600 / Real.sqrt η) *
        Real.sqrt (∑' h : ℕ, ((2 : ℝ) ^ ((h : ℝ) / 2) *
          entropyNumber (Metric.closedBall (0 : E) 1)
            (fun x y ↦ p (x - y)) (2 ^ (2 ^ h))) ^ 2)) := by
  have hc_pos : 0 < min (1 / 36 : ℝ) (η / 9) := lt_min (by norm_num) (by positivity)
  refine (ennrealGamma2_subset_closedBall_le_of_norm_midpoint_sq hc_pos
    (huc.norm_midpoint_sq_le hη) p hT hfin hsum).trans (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  rcases le_total (1 / 36 : ℝ) (η / 9) with hle | hle
  · rw [min_eq_left hle, show Real.sqrt (1 / 36 : ℝ) = 1 / 6 by
      rw [show (1 / 36 : ℝ) = (1 / 6) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    linarith [show 0 ≤ 9600 / Real.sqrt η by positivity]
  · rw [min_eq_right hle, Real.sqrt_div hη.le, show Real.sqrt 9 = 3 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    linarith [show 3200 / (Real.sqrt η / 3) = 9600 / Real.sqrt η by ring]

/-- **Talagrand's $\ell_2$ dyadic entropy bound on `2`-uniformly convex balls (`ℝ` form)**. -/
theorem gamma2_subset_closedBall_le_sqrt_tsum_entropy {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {η : ℝ} (hη : 0 < η)
    (huc : IsUniformlyPConvex E 2 η) (p : Seminorm ℝ E) {T : Set E}
    (hT : T ⊆ Metric.closedBall (0 : E) 1)
    (hfin : ∀ h : ℕ, ennrealEntropyNumber (Metric.closedBall (0 : E) 1)
      (fun x y ↦ p (x - y)) (2 ^ (2 ^ h)) ≠ ⊤)
    (hsum : Summable fun h : ℕ ↦ ((2 : ℝ) ^ ((h : ℝ) / 2) *
      entropyNumber (Metric.closedBall (0 : E) 1) (fun x y ↦ p (x - y)) (2 ^ (2 ^ h))) ^ 2) :
    gamma2 T (fun x y ↦ p (x - y)) ≤
      (19400 + 9600 / Real.sqrt η) *
        Real.sqrt (∑' h : ℕ, ((2 : ℝ) ^ ((h : ℝ) / 2) *
          entropyNumber (Metric.closedBall (0 : E) 1) (fun x y ↦ p (x - y)) (2 ^ (2 ^ h))) ^ 2) :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (ennrealGamma2_subset_closedBall_le_sqrt_tsum_entropy hη huc p hT hfin hsum)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- **Talagrand's $\ell_2$ dyadic entropy bound on any real inner product space (`ℝ≥0∞` form,
exact parallelogram constant `c_uc = 1 / 4`, factor `6600`)**. -/
theorem ennrealGamma2_subset_closedBall_innerProductSpace_le_sqrt_tsum_entropy {E : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Seminorm ℝ E) {T : Set E}
    (hT : T ⊆ Metric.closedBall (0 : E) 1)
    (hfin : ∀ h : ℕ, ennrealEntropyNumber (Metric.closedBall (0 : E) 1)
      (fun x y ↦ p (x - y)) (2 ^ (2 ^ h)) ≠ ⊤)
    (hsum : Summable fun h : ℕ ↦ ((2 : ℝ) ^ ((h : ℝ) / 2) *
      entropyNumber (Metric.closedBall (0 : E) 1) (fun x y ↦ p (x - y)) (2 ^ (2 ^ h))) ^ 2) :
    ennrealGamma2 T (fun x y ↦ p (x - y)) ≤
      ENNReal.ofReal (6600 * Real.sqrt (∑' h : ℕ, ((2 : ℝ) ^ ((h : ℝ) / 2) *
        entropyNumber (Metric.closedBall (0 : E) 1) (fun x y ↦ p (x - y)) (2 ^ (2 ^ h))) ^ 2)) := by
  have hsq_hilb : ∀ x y : E,
      ‖(1 / 2 : ℝ) • (x + y)‖ ^ 2 ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 - (1 / 4 : ℝ) * ‖x - y‖ ^ 2 :=
    fun x y ↦ by
      have hmid : ‖(1 / 2 : ℝ) • (x + y)‖ ^ 2 = ‖x + y‖ ^ 2 / 4 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
      linarith [parallelogram_law_with_norm ℝ x y]
  refine (ennrealGamma2_subset_closedBall_le_of_norm_midpoint_sq (by norm_num : (0 : ℝ) < 1 / 4)
    hsq_hilb p hT hfin hsum).trans_eq ?_
  congr 2; rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

/-- **Talagrand's $\ell_2$ dyadic entropy bound on any real inner product space (`ℝ` form,
factor `6600`)**. -/
theorem gamma2_subset_closedBall_innerProductSpace_le_sqrt_tsum_entropy {E : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Seminorm ℝ E) {T : Set E}
    (hT : T ⊆ Metric.closedBall (0 : E) 1)
    (hfin : ∀ h : ℕ, ennrealEntropyNumber (Metric.closedBall (0 : E) 1)
      (fun x y ↦ p (x - y)) (2 ^ (2 ^ h)) ≠ ⊤)
    (hsum : Summable fun h : ℕ ↦ ((2 : ℝ) ^ ((h : ℝ) / 2) *
      entropyNumber (Metric.closedBall (0 : E) 1) (fun x y ↦ p (x - y)) (2 ^ (2 ^ h))) ^ 2) :
    gamma2 T (fun x y ↦ p (x - y)) ≤
      6600 * Real.sqrt (∑' h : ℕ, ((2 : ℝ) ^ ((h : ℝ) / 2) *
        entropyNumber (Metric.closedBall (0 : E) 1) (fun x y ↦ p (x - y)) (2 ^ (2 ^ h))) ^ 2) :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (ennrealGamma2_subset_closedBall_innerProductSpace_le_sqrt_tsum_entropy
      p hT hfin hsum)).trans_eq (ENNReal.toReal_ofReal (by positivity))

end TalagrandUniformConvexity

/-! ### 3. Volumetric Covering, Dual Sudakov Entropy, and Euclidean Unit-Ball Chaining -/

section VolumetricAndDualSudakov

/-- **Dual Sudakov entropy bound at dyadic level `2 ^ (2 ^ h)`** (`ℝ≥0∞` form). -/
theorem ennrealEntropyNumber_closedBall_le_dualSudakov {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (p : Seminorm ℝ E) (h : ℕ) :
    ennrealEntropyNumber (Metric.closedBall (0 : E) 1) (fun x y ↦ p (x - y)) (2 ^ (2 ^ h)) ≤
      ENNReal.ofReal (2 * Real.sqrt 6 * (2 : ℝ) ^ (-(h : ℝ) / 2) * ∫ g, p g ∂stdGaussian E) := by
  obtain ⟨F, _, hsub, hcard, hcov⟩ := dual_sudakov_exists_cover p h
  exact ennrealEntropyNumber_le_of_hasQuasiCover
    (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ apply_nonneg p _)) ⟨F, hcard, hsub, hcov⟩

/-- **Dual Sudakov entropy bound at dyadic level `2 ^ (2 ^ h)`** (`ℝ` form). -/
theorem entropyNumber_closedBall_le_dualSudakov {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (p : Seminorm ℝ E) (h : ℕ) :
    entropyNumber (Metric.closedBall (0 : E) 1) (fun x y ↦ p (x - y)) (2 ^ (2 ^ h)) ≤
      2 * Real.sqrt 6 * (2 : ℝ) ^ (-(h : ℝ) / 2) * ∫ g, p g ∂stdGaussian E :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (ennrealEntropyNumber_closedBall_le_dualSudakov p h)).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ apply_nonneg p _)))

/-- **Volumetric internal cover of the unit Euclidean ball**: for any `[Fintype ι]` and any
`ε ∈ (0, 1]`, `Metric.closedBall (0 : EuclideanSpace ℝ ι) 1` has an internal Euclidean `ε`-cover of
cardinality at most `(3 / ε) ^ Fintype.card ι`. -/
theorem exists_finset_cover_euclideanClosedBall {ι : Type*} [Fintype ι] {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ F : Finset (EuclideanSpace ℝ ι),
      (F : Set (EuclideanSpace ℝ ι)) ⊆ Metric.closedBall 0 1 ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) 1, ∃ y ∈ F, ‖x - y‖ ≤ ε) ∧
      (F.card : ℝ) ≤ (3 / ε) ^ Fintype.card ι := by
  obtain ⟨F, hF_sub, hF_card, hF_cov⟩ :=
    TauCeti.exists_finset_subset_closedBall_forall_dist_le (E := EuclideanSpace ℝ ι)
      (y := 0) (R := 1) (δ := ε) zero_le_one hε0
  rw [finrank_euclideanSpace] at hF_card
  refine ⟨F, hF_sub, fun x hx ↦ ?_, hF_card.trans (pow_le_pow_left₀ (by positivity) ?_ _)⟩
  · obtain ⟨y, hyF, hxy⟩ := hF_cov x hx
    exact ⟨y, hyF, by rwa [← dist_eq_norm]⟩
  · rw [mul_one, le_div_iff₀ hε0, add_mul, div_mul_cancel₀ 2 hε0.ne']; linarith

private lemma ennrealEntropyNumber_closedBall_eq_zero_of_isEmpty {ι : Type*} [Fintype ι]
    [IsEmpty ι] (p : Seminorm ℝ (EuclideanSpace ℝ ι)) (h : ℕ) :
    ennrealEntropyNumber (Metric.closedBall (0 : EuclideanSpace ℝ ι) 1)
      (fun x y ↦ p (x - y)) (2 ^ (2 ^ h)) = 0 :=
  le_antisymm ((ennrealEntropyNumber_le_of_hasQuasiCover (r := 0) le_rfl
    ⟨{0}, Nat.one_le_pow _ _ two_pos, by simp [zero_le_one], fun x _ ↦
      ⟨0, by simp, by rw [Subsingleton.elim x 0, sub_self, map_zero]⟩⟩).trans_eq
    ENNReal.ofReal_zero) bot_le

/-- **Volumetric dyadic entropy bound on `EuclideanSpace ℝ ι`** (`ℝ≥0∞` form). -/
theorem ennrealEntropyNumber_euclideanClosedBall_seminorm_le {ι : Type*} [Fintype ι]
    (p : Seminorm ℝ (EuclideanSpace ℝ ι)) {L : ℝ} (hL : 0 ≤ L)
    (hp : ∀ x : EuclideanSpace ℝ ι, ‖x‖ ≤ 1 → p x ≤ L) (h : ℕ) :
    ennrealEntropyNumber (Metric.closedBall (0 : EuclideanSpace ℝ ι) 1) (fun x y ↦ p (x - y))
        (2 ^ (2 ^ h)) ≤
      ENNReal.ofReal (3 * L * (2 : ℝ) ^ (-((2 : ℝ) ^ h) / (Fintype.card ι : ℝ))) := by
  have hp_norm : ∀ z : EuclideanSpace ℝ ι, p z ≤ L * ‖z‖ := fun z ↦ by
    rcases eq_or_lt_of_le (norm_nonneg z) with hz0 | hzpos
    · rw [norm_eq_zero.mp hz0.symm, map_zero, norm_zero, mul_zero]
    · have h1 := hp (‖z‖⁻¹ • z) (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzpos.le), inv_mul_cancel₀ hzpos.ne'])
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hzpos.le),
        inv_mul_le_iff₀ hzpos, mul_comm] at h1
      exact h1
  by_cases hι : Nonempty ι
  · set n : ℕ := Fintype.card ι
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Fintype.card_pos
    set r₀ : ℝ := 3 * (2 : ℝ) ^ (-((2 : ℝ) ^ h) / (n : ℝ))
    have hr₀_pos : 0 < r₀ := by positivity
    by_cases hr1 : 1 < r₀
    · refine (ennrealEntropyNumber_le_of_hasQuasiCover hL
        ⟨{0}, Nat.one_le_pow _ _ two_pos, by simp [zero_le_one], fun x hx ↦ ⟨0, by simp, ?_⟩⟩).trans
        (ENNReal.ofReal_le_ofReal ?_)
      · rw [sub_zero]; exact hp x (by simpa [Metric.mem_closedBall] using hx)
      · exact (le_mul_of_one_le_left hL hr1.le).trans_eq (by dsimp only [r₀]; ring)
    · push Not at hr1
      obtain ⟨F, hF_sub, hF_cov, hF_card⟩ :=
        exists_finset_cover_euclideanClosedBall (ι := ι) hr₀_pos hr1
      have hcard_nat : F.card ≤ 2 ^ (2 ^ h) := by
        have hratio : 3 / r₀ = (2 : ℝ) ^ (((2 : ℝ) ^ h) / (n : ℝ)) := by
          dsimp only [r₀]
          rw [div_mul_eq_div_div, div_self (by norm_num), one_div, ← Real.rpow_neg zero_le_two,
            neg_div, neg_neg]
        have hpow : (3 / r₀) ^ n = (2 : ℝ) ^ (2 ^ h) := by
          rw [hratio, ← Real.rpow_natCast _ n, ← Real.rpow_mul zero_le_two,
            div_mul_cancel₀ _ hn_pos.ne', ← Real.rpow_natCast 2 (2 ^ h)]
          norm_cast
        rw [hpow] at hF_card; exact_mod_cast hF_card
      refine (ennrealEntropyNumber_le_of_hasQuasiCover (mul_nonneg hL hr₀_pos.le)
        ⟨F, hcard_nat, hF_sub, fun x hx ↦ ?_⟩).trans_eq (by congr 1; dsimp only [r₀]; ring)
      obtain ⟨y, hyF, hxy⟩ := hF_cov x hx
      exact ⟨y, hyF, (hp_norm (x - y)).trans (mul_le_mul_of_nonneg_left hxy hL)⟩
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    rw [ennrealEntropyNumber_closedBall_eq_zero_of_isEmpty]; exact bot_le

/-- **Volumetric dyadic entropy bound on `EuclideanSpace ℝ ι`** (`ℝ` form). -/
theorem entropyNumber_euclideanClosedBall_seminorm_le {ι : Type*} [Fintype ι]
    (p : Seminorm ℝ (EuclideanSpace ℝ ι)) {L : ℝ} (hL : 0 ≤ L)
    (hp : ∀ x : EuclideanSpace ℝ ι, ‖x‖ ≤ 1 → p x ≤ L) (h : ℕ) :
    entropyNumber (Metric.closedBall (0 : EuclideanSpace ℝ ι) 1) (fun x y ↦ p (x - y))
        (2 ^ (2 ^ h)) ≤
      3 * L * (2 : ℝ) ^ (-((2 : ℝ) ^ h) / (Fintype.card ι : ℝ)) :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (ennrealEntropyNumber_euclideanClosedBall_seminorm_le p hL hp h)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private lemma sq_two_rpow_mul_entropyNumber_euclideanClosedBall_le {ι : Type*} [Fintype ι]
    (p : Seminorm ℝ (EuclideanSpace ℝ ι)) {L : ℝ} (hL : 0 ≤ L)
    (hp : ∀ x : EuclideanSpace ℝ ι, ‖x‖ ≤ 1 → p x ≤ L) (h : ℕ) {c : ℝ}
    (hc : (h : ℝ) / 2 - (2 : ℝ) ^ h / (Fintype.card ι : ℝ) ≤ c) :
    ((2 : ℝ) ^ ((h : ℝ) / 2) *
        entropyNumber (Metric.closedBall (0 : EuclideanSpace ℝ ι) 1)
          (fun x y ↦ p (x - y)) (2 ^ (2 ^ h))) ^ 2 ≤
      9 * L ^ 2 * (2 : ℝ) ^ (2 * c) := by
  have h1 : (2 : ℝ) ^ ((h : ℝ) / 2) *
      entropyNumber (Metric.closedBall (0 : EuclideanSpace ℝ ι) 1)
        (fun x y ↦ p (x - y)) (2 ^ (2 ^ h)) ≤ 3 * L * (2 : ℝ) ^ c := by
    refine ((mul_le_mul_of_nonneg_left (entropyNumber_euclideanClosedBall_seminorm_le p hL hp h)
      (by positivity)).trans_eq ?_).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two hc) (by positivity))
    rw [show -((2 : ℝ) ^ h) / (Fintype.card ι : ℝ) = -((2 : ℝ) ^ h / (Fintype.card ι : ℝ)) by ring,
      sub_eq_add_neg, Real.rpow_add two_pos]; ring
  refine (pow_le_pow_left₀ (mul_nonneg (by positivity) (entropyNumber_nonneg _ _ _))
    h1 2).trans_eq ?_
  rw [mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ c) 2, ← Real.rpow_mul zero_le_two,
    mul_comm c]; norm_num

private lemma sq_two_rpow_mul_entropyNumber_tail_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : Seminorm ℝ (EuclideanSpace ℝ ι)) {L : ℝ} (hL : 0 ≤ L)
    (hp : ∀ x : EuclideanSpace ℝ ι, ‖x‖ ≤ 1 → p x ≤ L) (k : ℕ) :
    ((2 : ℝ) ^ (((k + (2 * Nat.clog 2 (Fintype.card ι) + 6) : ℕ) : ℝ) / 2) *
        entropyNumber (Metric.closedBall (0 : EuclideanSpace ℝ ι) 1)
          (fun x y ↦ p (x - y)) (2 ^ (2 ^ (k + (2 * Nat.clog 2 (Fintype.card ι) + 6))))) ^ 2 ≤
      9 * L ^ 2 * (1 / 2 : ℝ) ^ k := by
  set n : ℕ := Fintype.card ι
  set h₀ : ℕ := 2 * Nat.clog 2 n + 6
  have hn1 : 1 ≤ n := Fintype.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_le : n ≤ 2 ^ Nat.clog 2 n := (Nat.clog_le_iff_le_pow one_lt_two).mp le_rfl
  have hm_le : Nat.clog 2 n ≤ n := (Nat.clog_le_iff_le_pow one_lt_two).mpr Nat.lt_two_pow_self.le
  have hpow_h₀ : 64 * n ^ 2 ≤ 2 ^ h₀ :=
    (by gcongr : 64 * n ^ 2 ≤ 64 * (2 ^ Nat.clog 2 n) ^ 2).trans_eq (by dsimp only [h₀]; ring)
  have hnat : 64 * 2 ^ k * n ^ 2 ≤ 2 ^ (k + h₀) := by
    rw [pow_add, mul_comm 64 (2 ^ k), mul_assoc]; exact Nat.mul_le_mul_left _ hpow_h₀
  have hdiv : 64 * (2 : ℝ) ^ k * (n : ℝ) ≤ (2 : ℝ) ^ (k + h₀) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos, mul_assoc, ← sq]; exact_mod_cast hnat
  have hc : ((k + h₀ : ℕ) : ℝ) / 2 - (2 : ℝ) ^ (k + h₀) / (n : ℝ) ≤ -(k : ℝ) / 2 := by
    have hk2 : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast k.lt_two_pow_self
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.one_le_two_pow (n := k))
    have hh₀_n : (h₀ : ℝ) ≤ 8 * (n : ℝ) := by exact_mod_cast (by omega : h₀ ≤ 8 * n)
    have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    push_cast
    linarith [le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k) hn1_r,
      mul_le_mul_of_nonneg_right h1 hn_pos.le]
  refine (sq_two_rpow_mul_entropyNumber_euclideanClosedBall_le p hL hp (k + h₀) hc).trans_eq ?_
  rw [show 2 * (-(k : ℝ) / 2) = -(k : ℝ) by ring, Real.rpow_neg zero_le_two,
    Real.rpow_natCast, ← inv_pow, one_div]

private lemma summable_sq_two_rpow_mul_entropyNumber_euclideanClosedBall {ι : Type*} [Fintype ι]
    (p : Seminorm ℝ (EuclideanSpace ℝ ι)) {L : ℝ} (hL : 0 ≤ L)
    (hp : ∀ x : EuclideanSpace ℝ ι, ‖x‖ ≤ 1 → p x ≤ L) :
    Summable fun h : ℕ ↦ ((2 : ℝ) ^ ((h : ℝ) / 2) *
      entropyNumber (Metric.closedBall (0 : EuclideanSpace ℝ ι) 1)
        (fun x y ↦ p (x - y)) (2 ^ (2 ^ h))) ^ 2 := by
  by_cases hι : Nonempty ι
  · rw [← summable_nat_add_iff (2 * Nat.clog 2 (Fintype.card ι) + 6)]
    exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (sq_two_rpow_mul_entropyNumber_tail_le p hL hp)
      ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
        (9 * L ^ 2))
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    have h0 : ∀ h : ℕ, ((2 : ℝ) ^ ((h : ℝ) / 2) *
        entropyNumber (Metric.closedBall (0 : EuclideanSpace ℝ ι) 1)
          (fun x y ↦ p (x - y)) (2 ^ (2 ^ h))) ^ 2 = 0 := fun h ↦ by
      simp [entropyNumber_def, ennrealEntropyNumber_closedBall_eq_zero_of_isEmpty]
    simp_rw [h0]; exact summable_zero

/-- **Euclidean unit-ball $\gamma_2$ bound by dyadic entropy splitting**: for any `[Fintype ι]`
(including `|ι| ≤ 1`) and any seminorm `p` with `p x ≤ L` on `Metric.closedBall 0 1` (`0 ≤ L`),
`ennrealGamma2 B_2^ι d_p ≤ ENNReal.ofReal (33000 * L + 33000 * √(log |ι|) * S)`. -/
theorem ennrealGamma2_euclideanClosedBall_le_add_sqrt_log_sSup {ι : Type*} [Fintype ι]
    (p : Seminorm ℝ (EuclideanSpace ℝ ι)) {L : ℝ} (hL : 0 ≤ L)
    (hp : ∀ x : EuclideanSpace ℝ ι, ‖x‖ ≤ 1 → p x ≤ L) :
    ennrealGamma2 (Metric.closedBall (0 : EuclideanSpace ℝ ι) 1) (fun x y ↦ p (x - y)) ≤
      ENNReal.ofReal (33000 * L + 33000 * Real.sqrt (Real.log (Fintype.card ι : ℝ)) *
        sSup (Set.range fun h : ℕ ↦ (2 : ℝ) ^ ((h : ℝ) / 2) *
          entropyNumber (Metric.closedBall (0 : EuclideanSpace ℝ ι) 1)
            (fun x y ↦ p (x - y)) (2 ^ (2 ^ h)))) := by
  let B : Set (EuclideanSpace ℝ ι) := Metric.closedBall 0 1
  let dp : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ := fun x y ↦ p (x - y)
  let g : ℕ → ℝ := fun h ↦ (2 : ℝ) ^ ((h : ℝ) / 2) * entropyNumber B dp (2 ^ (2 ^ h))
  let f : ℕ → ℝ := fun h ↦ g h ^ 2
  let S : ℝ := sSup (Set.range g)
  have hfin : ∀ h : ℕ, ennrealEntropyNumber B dp (2 ^ (2 ^ h)) ≠ ⊤ := fun h ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (ennrealEntropyNumber_euclideanClosedBall_seminorm_le p hL hp h)
  have hsum : Summable f := summable_sq_two_rpow_mul_entropyNumber_euclideanClosedBall p hL hp
  have hg_nn : ∀ h, 0 ≤ g h := fun h ↦ mul_nonneg (by positivity) (entropyNumber_nonneg _ _ _)
  have hbdd : BddAbove (Set.range g) := ⟨Real.sqrt (∑' k : ℕ, f k), by
    rintro _ ⟨h, rfl⟩
    exact (Real.sqrt_sq (hg_nn h)).symm.trans_le
      (Real.sqrt_le_sqrt (hsum.le_tsum h fun _ _ ↦ sq_nonneg _))⟩
  have hS_nn : 0 ≤ S := (hg_nn 0).trans (le_csSup hbdd ⟨0, rfl⟩)
  have hsqrt_bound : Real.sqrt (∑' h : ℕ, f h) ≤
      5 * L + 5 * Real.sqrt (Real.log (Fintype.card ι : ℝ)) * S := by
    by_cases hι2 : 2 ≤ Fintype.card ι
    · set n : ℕ := Fintype.card ι
      have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hι2
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2⁻¹), Real.log_inv 2]
      have hlog_n : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := hlog2.trans (Real.log_le_log zero_lt_two hn2)
      let m : ℕ := Nat.clog 2 n
      have hm_pos : 1 ≤ m := Nat.clog_pos one_lt_two (by omega)
      have hpow_lt_n : 2 ^ (m - 1) < n := by
        by_contra! hle; exact absurd ((Nat.clog_le_iff_le_pow one_lt_two).mpr hle) (by omega)
      let h₀ : ℕ := 2 * m + 6
      have hh₀_le : (h₀ : ℝ) ≤ 20 * Real.log (n : ℝ) := by
        have hl := Real.log_le_log (by positivity)
          (by exact_mod_cast hpow_lt_n.le : (2 : ℝ) ^ (m - 1) ≤ n)
        rw [Real.log_pow, show ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 by
          simpa using Nat.cast_sub (R := ℝ) hm_pos] at hl
        have hh₀_cast : (h₀ : ℝ) = 2 * (m : ℝ) + 6 := by dsimp only [h₀]; push_cast; ring
        nlinarith
      have h_pref : ∑ h ∈ Finset.range h₀, f h ≤ (5 * Real.sqrt (Real.log (n : ℝ)) * S) ^ 2 := by
        calc ∑ h ∈ Finset.range h₀, f h
          _ ≤ ∑ _ ∈ Finset.range h₀, S ^ 2 :=
              Finset.sum_le_sum fun h _ ↦ pow_le_pow_left₀ (hg_nn h) (le_csSup hbdd ⟨h, rfl⟩) 2
          _ = (h₀ : ℝ) * S ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 20 * Real.log (n : ℝ) * S ^ 2 := mul_le_mul_of_nonneg_right hh₀_le (sq_nonneg S)
          _ ≤ (5 * Real.sqrt (Real.log (n : ℝ)) * S) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; nlinarith [sq_nonneg S]
      have h_tail : (∑' k : ℕ, f (k + h₀)) ≤ (5 * L) ^ 2 := by
        calc (∑' k : ℕ, f (k + h₀))
          _ ≤ ∑' k : ℕ, 9 * L ^ 2 * (1 / 2 : ℝ) ^ k :=
              ((summable_nat_add_iff h₀).mpr hsum).tsum_le_tsum
                (sq_two_rpow_mul_entropyNumber_tail_le p hL hp)
                ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
          _ = 18 * L ^ 2 := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
          _ ≤ (5 * L) ^ 2 := by nlinarith [sq_nonneg L]
      have h_tot : ∑' h : ℕ, f h ≤ (5 * L + 5 * Real.sqrt (Real.log (n : ℝ)) * S) ^ 2 := by
        rw [← hsum.sum_add_tsum_nat_add h₀]
        nlinarith [h_pref, h_tail, show 0 ≤ 5 * L by positivity,
          show 0 ≤ 5 * Real.sqrt (Real.log (n : ℝ)) * S by positivity]
      exact (Real.sqrt_le_sqrt h_tot).trans_eq (Real.sqrt_sq (by positivity))
    · interval_cases hcard : Fintype.card ι
      · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
        have hf0 : ∀ h, f h = 0 := fun h ↦ by
          simp [f, g, B, dp, entropyNumber_def, ennrealEntropyNumber_closedBall_eq_zero_of_isEmpty]
        simp_rw [hf0, tsum_zero, Real.sqrt_zero]; positivity
      · have h_le : ∀ h : ℕ, f h ≤ (9 / 4 : ℝ) * L ^ 2 * (1 / 2 : ℝ) ^ h := fun h ↦ by
          have hc : (h : ℝ) / 2 - (2 : ℝ) ^ h / (Fintype.card ι : ℝ) ≤ -1 - (h : ℝ) / 2 := by
            have hh1 : (h : ℝ) + 1 ≤ (2 : ℝ) ^ h := by exact_mod_cast h.lt_two_pow_self
            rw [hcard, Nat.cast_one, div_one]; linarith
          refine (sq_two_rpow_mul_entropyNumber_euclideanClosedBall_le p hL hp h hc).trans_eq ?_
          rw [show 2 * (-1 - (h : ℝ) / 2) = -(2 : ℝ) + -(h : ℝ) by ring,
            Real.rpow_add zero_lt_two, show (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 by norm_num,
            Real.rpow_neg zero_le_two, Real.rpow_natCast, ← inv_pow, ← one_div]; ring
        have htsum : ∑' h : ℕ, f h ≤ (5 * L) ^ 2 := by
          calc ∑' h : ℕ, f h
            _ ≤ ∑' h : ℕ, (9 / 4 : ℝ) * L ^ 2 * (1 / 2 : ℝ) ^ h :=
                hsum.tsum_le_tsum h_le
                  ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
            _ = (9 / 2 : ℝ) * L ^ 2 := by
                rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
            _ ≤ (5 * L) ^ 2 := by nlinarith [sq_nonneg L]
        exact ((Real.sqrt_le_sqrt htsum).trans_eq (Real.sqrt_sq (by positivity))).trans
          (le_add_of_nonneg_right (by positivity))
  refine (ennrealGamma2_subset_closedBall_innerProductSpace_le_sqrt_tsum_entropy p Subset.rfl
    hfin hsum).trans (ENNReal.ofReal_le_ofReal ?_)
  dsimp only [f, g, S, B, dp] at hsqrt_bound; linarith

/-- **Euclidean unit-ball $\gamma_2$ bound via dual Sudakov (`ℝ≥0∞` form)**:
`ennrealGamma2 B_2^ι d_p ≤ ENNReal.ofReal (33000 * L + 165000 * √(log |ι|) * 𝔼[p(g)])`. -/
theorem ennrealGamma2_euclideanClosedBall_le_dualSudakov {ι : Type*} [Fintype ι]
    (p : Seminorm ℝ (EuclideanSpace ℝ ι)) {L : ℝ} (hL : 0 ≤ L)
    (hp : ∀ x : EuclideanSpace ℝ ι, ‖x‖ ≤ 1 → p x ≤ L) :
    ennrealGamma2 (Metric.closedBall (0 : EuclideanSpace ℝ ι) 1) (fun x y ↦ p (x - y)) ≤
      ENNReal.ofReal (33000 * L + 165000 * Real.sqrt (Real.log (Fintype.card ι : ℝ)) *
        ∫ g, p g ∂stdGaussian (EuclideanSpace ℝ ι)) := by
  refine (ennrealGamma2_euclideanClosedBall_le_add_sqrt_log_sSup p hL hp).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hEg_nn : 0 ≤ ∫ g, p g ∂stdGaussian (EuclideanSpace ℝ ι) :=
    integral_nonneg fun _ ↦ apply_nonneg p _
  have hS_le : sSup (Set.range fun h : ℕ ↦ (2 : ℝ) ^ ((h : ℝ) / 2) *
      entropyNumber (Metric.closedBall (0 : EuclideanSpace ℝ ι) 1)
        (fun x y ↦ p (x - y)) (2 ^ (2 ^ h))) ≤
      5 * ∫ g, p g ∂stdGaussian (EuclideanSpace ℝ ι) := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨h, rfl⟩
    have hmul := mul_le_mul_of_nonneg_left (entropyNumber_closedBall_le_dualSudakov p h)
      (by positivity : 0 ≤ (2 : ℝ) ^ ((h : ℝ) / 2))
    have hcancel : (2 : ℝ) ^ ((h : ℝ) / 2) * (2 : ℝ) ^ (-(h : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add two_pos, show (h : ℝ) / 2 + -(h : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    have h2s6 : 2 * Real.sqrt 6 ≤ 5 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_nonneg 6]
    exact hmul.trans <| (by
      rw [show (2 : ℝ) ^ ((h : ℝ) / 2) * (2 * Real.sqrt 6 * (2 : ℝ) ^ (-(h : ℝ) / 2) *
            ∫ g, p g ∂stdGaussian (EuclideanSpace ℝ ι)) =
          (2 * Real.sqrt 6) * ((2 : ℝ) ^ ((h : ℝ) / 2) * (2 : ℝ) ^ (-(h : ℝ) / 2)) *
            ∫ g, p g ∂stdGaussian (EuclideanSpace ℝ ι) by ring, hcancel, mul_one]
      exact mul_le_mul_of_nonneg_right h2s6 hEg_nn)
  linarith [mul_le_mul_of_nonneg_left hS_le
    (by positivity : 0 ≤ 33000 * Real.sqrt (Real.log (Fintype.card ι : ℝ)))]

/-- **Euclidean unit-ball $\gamma_2$ bound via dual Sudakov (`ℝ` form)**. -/
theorem gamma2_euclideanClosedBall_le_dualSudakov {ι : Type*} [Fintype ι]
    (p : Seminorm ℝ (EuclideanSpace ℝ ι)) {L : ℝ} (hL : 0 ≤ L)
    (hp : ∀ x : EuclideanSpace ℝ ι, ‖x‖ ≤ 1 → p x ≤ L) :
    gamma2 (Metric.closedBall (0 : EuclideanSpace ℝ ι) 1) (fun x y ↦ p (x - y)) ≤
      33000 * L + 165000 * Real.sqrt (Real.log (Fintype.card ι : ℝ)) *
        ∫ g, p g ∂stdGaussian (EuclideanSpace ℝ ι) := by
  have hEg_nn : 0 ≤ ∫ g, p g ∂stdGaussian (EuclideanSpace ℝ ι) :=
    integral_nonneg fun _ ↦ apply_nonneg p _
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (ennrealGamma2_euclideanClosedBall_le_dualSudakov p hL hp)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Euclidean unit-ball $\gamma_2$ bound via dual Sudakov with `max |ι| 2` inside the logarithm. -/
theorem gamma2_euclideanClosedBall_le_dualSudakov_max {ι : Type*} [Fintype ι]
    (p : Seminorm ℝ (EuclideanSpace ℝ ι)) {L : ℝ} (hL : 0 ≤ L)
    (hp : ∀ x : EuclideanSpace ℝ ι, ‖x‖ ≤ 1 → p x ≤ L) :
    gamma2 (Metric.closedBall (0 : EuclideanSpace ℝ ι) 1) (fun x y ↦ p (x - y)) ≤
      33000 * L + 165000 * Real.sqrt (Real.log (max (Fintype.card ι : ℝ) 2)) *
        ∫ g, p g ∂stdGaussian (EuclideanSpace ℝ ι) := by
  refine (gamma2_euclideanClosedBall_le_dualSudakov p hL hp).trans ?_
  have hEg_nn : 0 ≤ ∫ g, p g ∂stdGaussian (EuclideanSpace ℝ ι) :=
    integral_nonneg fun _ ↦ apply_nonneg p _
  have hsqrt_le : Real.sqrt (Real.log (Fintype.card ι : ℝ)) ≤
      Real.sqrt (Real.log (max (Fintype.card ι : ℝ) 2)) := by
    by_cases h0 : Fintype.card ι = 0
    · rw [h0, Nat.cast_zero, Real.log_zero, Real.sqrt_zero]; exact Real.sqrt_nonneg _
    · exact Real.sqrt_le_sqrt
        (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)) (le_max_left _ _))
  nlinarith

end VolumetricAndDualSudakov

/-! ### 4. Operator $\ell_2 \to \ell_\infty$ Seminorms -/

section OperatorLinfty

/-- Operator $\ell_\infty$ seminorm `‖x‖_A := ‖A x‖_∞` induced by `A`. -/
def opLinftySeminorm {ι κ : Type*} [Fintype κ] (A : EuclideanSpace ℝ ι →L[ℝ] (κ → ℝ)) :
    Seminorm ℝ (EuclideanSpace ℝ ι) :=
  (normSeminorm ℝ (κ → ℝ)).comp A.toLinearMap

lemma opLinftySeminorm_def {ι κ : Type*} [Fintype κ] (A : EuclideanSpace ℝ ι →L[ℝ] (κ → ℝ)) :
    opLinftySeminorm A = (normSeminorm ℝ (κ → ℝ)).comp A.toLinearMap := rfl

@[simp, grind =] theorem opLinftySeminorm_apply {ι κ : Type*} [Fintype κ]
    (A : EuclideanSpace ℝ ι →L[ℝ] (κ → ℝ)) (x : EuclideanSpace ℝ ι) :
    opLinftySeminorm A x = ‖A x‖ := rfl

variable {ι κ : Type*} [Fintype ι]

/-- Operator-norm upper bound `opLinftySeminorm A x ≤ ‖A‖ * ‖x‖`. -/
theorem opLinftySeminorm_le_opNorm_mul_norm [Fintype κ]
    (A : EuclideanSpace ℝ ι →L[ℝ] (κ → ℝ)) (x : EuclideanSpace ℝ ι) :
    opLinftySeminorm A x ≤ ‖A‖ * ‖x‖ := A.le_opNorm x

/-- The `j`-th row vector of `A : EuclideanSpace ℝ ι →L[ℝ] (κ → ℝ)` in `EuclideanSpace ℝ ι`,
characterized by `⟪opRow A j, x⟫_ℝ = A x j`. -/
def opRow (A : EuclideanSpace ℝ ι →L[ℝ] (κ → ℝ)) (j : κ) : EuclideanSpace ℝ ι :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm ((ContinuousLinearMap.proj j).comp A)

lemma opRow_def (A : EuclideanSpace ℝ ι →L[ℝ] (κ → ℝ)) (j : κ) :
    opRow A j = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm
      ((ContinuousLinearMap.proj j).comp A) := rfl

@[simp, grind =] theorem inner_opRow_left (A : EuclideanSpace ℝ ι →L[ℝ] (κ → ℝ)) (j : κ)
    (x : EuclideanSpace ℝ ι) :
    inner ℝ (opRow A j) x = A x j := by simp [opRow_def]

@[simp, grind =] theorem inner_opRow_right (A : EuclideanSpace ℝ ι →L[ℝ] (κ → ℝ))
    (x : EuclideanSpace ℝ ι) (j : κ) :
    inner ℝ x (opRow A j) = A x j := by rw [real_inner_comm, inner_opRow_left]

/-- Every row of `A` has Euclidean norm at most the operator norm `‖A‖`. -/
theorem norm_opRow_le (A : EuclideanSpace ℝ ι →L[ℝ] (κ → ℝ)) [Fintype κ] (j : κ) :
    ‖opRow A j‖ ≤ ‖A‖ := by
  rw [opRow_def, LinearIsometryEquiv.norm_map]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ by
    simpa using (norm_le_pi_norm (A x) j).trans (A.le_opNorm x)

/-- **$\ell_2 \to \ell_\infty$ row-norm duality**: `‖A‖ = sup_{j : κ} ‖opRow A j‖`. -/
theorem norm_eq_sup_norm_opRow [Fintype κ] [Nonempty κ]
    (A : EuclideanSpace ℝ ι →L[ℝ] (κ → ℝ)) :
    ‖A‖ = Finset.univ.sup' Finset.univ_nonempty (fun j : κ ↦ ‖opRow A j‖) := by
  have hnn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun j : κ ↦ ‖opRow A j‖) :=
    le_trans (norm_nonneg _)
      (Finset.le_sup' (fun j : κ ↦ ‖opRow A j‖) (Finset.mem_univ (Classical.arbitrary κ)))
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound A hnn fun x ↦
    (pi_norm_le_iff_of_nonneg (mul_nonneg hnn (norm_nonneg x))).mpr fun j ↦ ?_)
    (Finset.sup'_le _ _ fun j _ ↦ norm_opRow_le A j)
  rw [Real.norm_eq_abs, ← inner_opRow_left]
  exact (abs_real_inner_le_norm (opRow A j) x).trans (mul_le_mul_of_nonneg_right
    (Finset.le_sup' (fun k : κ ↦ ‖opRow A k‖) (Finset.mem_univ j)) (norm_nonneg x))

private lemma opLinftySeminorm_eq_sup'_abs_inner [Fintype κ] [Nonempty κ]
    (A : EuclideanSpace ℝ ι →L[ℝ] (κ → ℝ)) (g : EuclideanSpace ℝ ι) :
    opLinftySeminorm A g =
      Finset.univ.sup' Finset.univ_nonempty (fun j : κ ↦ |inner ℝ (opRow A j) g|) := by
  rw [opLinftySeminorm_apply]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg _)
      (Finset.le_sup' (fun j : κ ↦ |inner ℝ (opRow A j) g|)
        (Finset.mem_univ (Classical.arbitrary κ))))).mpr fun j ↦ ?_)
    (Finset.sup'_le _ _ fun j _ ↦ ?_)
  · simpa [Real.norm_eq_abs, inner_opRow_left] using
      Finset.le_sup' (fun k : κ ↦ |inner ℝ (opRow A k) g|) (Finset.mem_univ j)
  · simpa [Real.norm_eq_abs, inner_opRow_left] using norm_le_pi_norm (A g) j

/-- **Unconditional Gaussian expectation bound**: `𝔼[‖A g‖_∞] ≤ √(2 log (2 |κ|)) * ‖A‖`. -/
theorem integral_opLinftySeminorm_stdGaussian_le [Fintype κ]
    (A : EuclideanSpace ℝ ι →L[ℝ] (κ → ℝ)) :
    ∫ g, opLinftySeminorm A g ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      Real.sqrt (2 * Real.log (2 * (Fintype.card κ : ℝ))) * ‖A‖ := by
  by_cases hκ : Nonempty κ
  · simp_rw [opLinftySeminorm_eq_sup'_abs_inner]
    simpa only [Finset.card_univ] using integral_sup'_abs_inner_indexed_le (E := EuclideanSpace ℝ ι)
      Finset.univ_nonempty (opRow A) (fun j _ ↦ norm_opRow_le A j)
  · have : IsEmpty κ := not_nonempty_iff.mp hκ
    have h0 : ∀ g, opLinftySeminorm A g = 0 := fun g ↦ by
      rw [opLinftySeminorm_apply, Subsingleton.elim (A g) 0, norm_zero]
    simp_rw [h0, integral_zero]; positivity

/-- **Sharp `2 ≤ |κ|` Gaussian expectation bound**: `𝔼[‖A g‖_∞] ≤ 2 √(log |κ|) * ‖A‖`. -/
theorem integral_opLinftySeminorm_stdGaussian_le_of_two_le_card [Fintype κ]
    (A : EuclideanSpace ℝ ι →L[ℝ] (κ → ℝ)) (hκ : 2 ≤ Fintype.card κ) :
    ∫ g, opLinftySeminorm A g ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      2 * Real.sqrt (Real.log (Fintype.card κ : ℝ)) * ‖A‖ := by
  have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  simp_rw [opLinftySeminorm_eq_sup'_abs_inner]
  simpa only [Finset.card_univ] using integral_sup'_abs_inner_indexed_le_of_two_le_card
    (E := EuclideanSpace ℝ ι) Finset.univ_nonempty (by simpa using hκ)
    (opRow A) (fun j _ ↦ norm_opRow_le A j)

/-- **Unconditional dyadic entropy bound for `opLinftySeminorm A`**. -/
theorem entropyNumber_opLinftySeminorm_closedBall_le [Fintype κ]
    (A : EuclideanSpace ℝ ι →L[ℝ] (κ → ℝ)) (h : ℕ) :
    entropyNumber (Metric.closedBall (0 : EuclideanSpace ℝ ι) 1)
        (fun x y ↦ opLinftySeminorm A (x - y)) (2 ^ (2 ^ h)) ≤
      2 * Real.sqrt 6 * (2 : ℝ) ^ (-(h : ℝ) / 2) *
        Real.sqrt (2 * Real.log (2 * (Fintype.card κ : ℝ))) * ‖A‖ := by
  refine (entropyNumber_closedBall_le_dualSudakov (opLinftySeminorm A) h).trans ?_
  rw [mul_assoc (2 * Real.sqrt 6 * (2 : ℝ) ^ (-(h : ℝ) / 2))]
  exact mul_le_mul_of_nonneg_left (integral_opLinftySeminorm_stdGaussian_le A) (by positivity)

/-- **Sharp `2 ≤ |κ|` dyadic entropy bound for `opLinftySeminorm A`**. -/
theorem entropyNumber_opLinftySeminorm_closedBall_le_of_two_le_card [Fintype κ]
    (A : EuclideanSpace ℝ ι →L[ℝ] (κ → ℝ)) (hκ : 2 ≤ Fintype.card κ) (h : ℕ) :
    entropyNumber (Metric.closedBall (0 : EuclideanSpace ℝ ι) 1)
        (fun x y ↦ opLinftySeminorm A (x - y)) (2 ^ (2 ^ h)) ≤
      4 * Real.sqrt 6 * (2 : ℝ) ^ (-(h : ℝ) / 2) *
        Real.sqrt (Real.log (Fintype.card κ : ℝ)) * ‖A‖ :=
  (entropyNumber_closedBall_le_dualSudakov (opLinftySeminorm A) h).trans
    ((mul_le_mul_of_nonneg_left (integral_opLinftySeminorm_stdGaussian_le_of_two_le_card A hκ)
      (by positivity)).trans_eq (by ring))

/-- Finiteness of `ennrealGamma2` for `opLinftySeminorm A` on the unit Euclidean ball. -/
theorem ennrealGamma2_closedBall_opLinftySeminorm_ne_top [Fintype κ]
    (A : EuclideanSpace ℝ ι →L[ℝ] (κ → ℝ)) :
    ennrealGamma2 (Metric.closedBall (0 : EuclideanSpace ℝ ι) 1)
      (fun x y ↦ opLinftySeminorm A (x - y)) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (ennrealGamma2_euclideanClosedBall_le_dualSudakov (opLinftySeminorm A) (norm_nonneg A)
      fun x hx ↦ (opLinftySeminorm_le_opNorm_mul_norm A x).trans
        ((mul_le_mul_of_nonneg_left hx (norm_nonneg A)).trans_eq (mul_one _)))

private lemma gamma2_closedBall_opLinftySeminorm_le_of_two_le [Fintype κ]
    (A : EuclideanSpace ℝ ι →L[ℝ] (κ → ℝ)) {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hι_pos : 0 < (Fintype.card ι : ℝ)) (hι_le : (Fintype.card ι : ℝ) ≤ b)
    (hexp : ∫ g, opLinftySeminorm A g ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      2 * Real.sqrt (Real.log a) * ‖A‖) :
    gamma2 (Metric.closedBall (0 : EuclideanSpace ℝ ι) 1)
        (fun x y ↦ opLinftySeminorm A (x - y)) ≤
      396000 * Real.sqrt (Real.log a * Real.log b) * ‖A‖ := by
  have hg := gamma2_euclideanClosedBall_le_dualSudakov (opLinftySeminorm A) (norm_nonneg A)
    fun x hx ↦ (opLinftySeminorm_le_opNorm_mul_norm A x).trans
      ((mul_le_mul_of_nonneg_left hx (norm_nonneg A)).trans_eq (mul_one _))
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2⁻¹), Real.log_inv 2]
  have hlog_a : (1 / 2 : ℝ) ≤ Real.log a := hlog2.trans (Real.log_le_log zero_lt_two ha)
  have hlog_b : (1 / 2 : ℝ) ≤ Real.log b := hlog2.trans (Real.log_le_log zero_lt_two hb)
  have hsqrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (Real.log a * Real.log b) :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm.trans_le
      (Real.sqrt_le_sqrt (by nlinarith))
  have h1 : ‖A‖ ≤ 2 * Real.sqrt (Real.log a * Real.log b) * ‖A‖ := by nlinarith [norm_nonneg A]
  have h2 : Real.sqrt (Real.log (Fintype.card ι : ℝ)) *
      ∫ g, opLinftySeminorm A g ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      2 * Real.sqrt (Real.log a * Real.log b) * ‖A‖ := by
    refine (mul_le_mul (Real.sqrt_le_sqrt (Real.log_le_log hι_pos hι_le)) hexp
      (integral_nonneg fun _ ↦ apply_nonneg _ _) (Real.sqrt_nonneg _)).trans_eq ?_
    rw [show Real.sqrt (Real.log b) * (2 * Real.sqrt (Real.log a) * ‖A‖) =
          2 * (Real.sqrt (Real.log a) * Real.sqrt (Real.log b)) * ‖A‖ by ring,
      ← Real.sqrt_mul (by linarith)]
  linarith

/-- **Sharp `2 ≤ |κ|, 2 ≤ |ι|` $\gamma_2$ bound for `opLinftySeminorm A`**:
`gamma2 B_2^ι d_A ≤ 396000 * √(log |κ| * log |ι|) * ‖A‖`. -/
theorem gamma2_closedBall_opLinftySeminorm_le_of_two_le_card [Fintype κ]
    (A : EuclideanSpace ℝ ι →L[ℝ] (κ → ℝ)) (hκ : 2 ≤ Fintype.card κ) (hι : 2 ≤ Fintype.card ι) :
    gamma2 (Metric.closedBall (0 : EuclideanSpace ℝ ι) 1)
        (fun x y ↦ opLinftySeminorm A (x - y)) ≤
      396000 * Real.sqrt (Real.log (Fintype.card κ : ℝ) * Real.log (Fintype.card ι : ℝ)) * ‖A‖ :=
  gamma2_closedBall_opLinftySeminorm_le_of_two_le A (by exact_mod_cast hκ) (by exact_mod_cast hι)
    (Nat.cast_pos.mpr (by omega)) le_rfl
    (integral_opLinftySeminorm_stdGaussian_le_of_two_le_card A hκ)

/-- **Unconditional $\gamma_2$ bound for `opLinftySeminorm A`** (valid for all `[Fintype ι]` and
`[Fintype κ]`, including `|ι| ≤ 1` or `|κ| ≤ 1`):
`gamma2 B_2^ι d_A ≤ 396000 * √(log (2 |κ|) * log (2 |ι|)) * ‖A‖`. -/
theorem gamma2_closedBall_opLinftySeminorm_le [Fintype κ]
    (A : EuclideanSpace ℝ ι →L[ℝ] (κ → ℝ)) :
    gamma2 (Metric.closedBall (0 : EuclideanSpace ℝ ι) 1)
        (fun x y ↦ opLinftySeminorm A (x - y)) ≤
      396000 *
        Real.sqrt (Real.log (2 * (Fintype.card κ : ℝ)) * Real.log (2 * (Fintype.card ι : ℝ))) *
          ‖A‖ := by
  by_cases hne : Nonempty ι ∧ Nonempty κ
  · rcases hne with ⟨hι, hκ⟩
    have hκ_pos : (1 : ℝ) ≤ (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos
    have hι_pos : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
    refine gamma2_closedBall_opLinftySeminorm_le_of_two_le A (by linarith) (by linarith)
      (by linarith) (by linarith) ((integral_opLinftySeminorm_stdGaussian_le A).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg A)))
    have hlog_nn : 0 ≤ Real.log (2 * (Fintype.card κ : ℝ)) := Real.log_nonneg (by linarith)
    exact (Real.sqrt_le_sqrt (by linarith : 2 * Real.log (2 * (Fintype.card κ : ℝ)) ≤
      2 ^ 2 * Real.log (2 * (Fintype.card κ : ℝ)))).trans_eq
      (by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two])
  · have hzero : ∀ x y : EuclideanSpace ℝ ι, opLinftySeminorm A (x - y) = 0 := fun x y ↦ by
      rw [opLinftySeminorm_apply]
      by_cases hι : Nonempty ι
      · have : IsEmpty κ := not_nonempty_iff.mp fun hk ↦ hne ⟨hι, hk⟩
        simp [Subsingleton.elim (A (x - y)) 0]
      · have : IsEmpty ι := not_nonempty_iff.mp hι
        simp [Subsingleton.elim (x - y) 0]
    have hle := gamma2_le_of_lipschitz (T := Metric.closedBall (0 : EuclideanSpace ℝ ι) 1)
      (f := id) (d := fun x y ↦ opLinftySeminorm A (x - y))
      (d' := fun x y ↦ opLinftySeminorm A (x - y)) le_rfl (fun x _ y _ ↦ by simp [hzero x y])
      (ennrealGamma2_closedBall_opLinftySeminorm_ne_top A)
    rw [image_id, zero_mul] at hle; exact hle.trans (by positivity)

end OperatorLinfty

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma norm_basis0_fin2 : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [Fin.sum_univ_two]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))]

/-- Active witness on `EuclideanSpace ℝ (Fin 2)`: `2`-uniform convexity holds with `η = 1 / 8`,
and the unit ball has strictly positive `gamma2` under the Euclidean norm. -/
theorem exists_nontrivial_uniformlyTwoConvex_gamma2_witness :
    IsUniformlyPConvex (EuclideanSpace ℝ (Fin 2)) 2 (1 / 8) ∧
      0 < gamma2 (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (fun x y ↦ normSeminorm ℝ (EuclideanSpace ℝ (Fin 2)) (x - y)) := by
  refine ⟨isUniformlyPConvex_innerProductSpace, ?_⟩
  let p : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)) := normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀_mem : e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_basis0_fin2]
  have hfin : ennrealGamma2 (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (fun x y ↦ p (x - y)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (ennrealGamma2_euclideanClosedBall_le_dualSudakov p zero_le_one fun _ hx ↦ hx)
  have hle : ENNReal.ofReal 1 ≤
      quasiEDiam (fun x y ↦ p (x - y)) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    have hval : p (e₀ - 0) = 1 := by rw [sub_zero]; exact norm_basis0_fin2
    exact le_of_eq_of_le (congrArg ENNReal.ofReal hval.symm)
      (ofReal_le_quasiEDiam (d := fun x y ↦ p (x - y)) he₀_mem
        (Metric.mem_closedBall_self zero_le_one))
  have hdiam : (1 : ℝ) ≤ quasiDiam (fun x y ↦ p (x - y))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (ENNReal.toReal_ofReal zero_le_one).symm.trans_le
      (ENNReal.toReal_mono (ne_top_of_le_ne_top hfin (quasiEDiam_le_ennrealGamma2 _ _)) hle)
  linarith [quasiDiam_le_gamma2 hfin]

/-- Negative sharpness witness: `Fin 2 → ℝ` ($\ell_\infty$) fails `IsUniformlyPConvex` for every
`p : ℝ` and `η > 0`, witnessed by `x = ![1, 1]` and `y = ![1, -1]`. -/
theorem not_isUniformlyPConvex_pi_fin_two {p η : ℝ} (hη : 0 < η) :
    ¬ IsUniformlyPConvex (Fin 2 → ℝ) p η := by
  intro huc
  let x : Fin 2 → ℝ := ![1, 1]; let y : Fin 2 → ℝ := ![1, -1]
  have hx : ‖x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
    fin_cases i <;> simp [x]
  have hy : ‖y‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
    fin_cases i <;> simp [y]
  have hmid : (1 : ℝ) ≤ ‖(1 / 2 : ℝ) • (x + y)‖ := by
    have h0 := norm_le_pi_norm ((1 / 2 : ℝ) • (x + y)) 0
    have hval : ((1 / 2 : ℝ) • (x + y)) 0 = 1 := by simp [x, y]; norm_num
    rwa [hval, Real.norm_eq_abs, abs_one] at h0
  have hdiff : ‖x - y‖ = 2 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_two).mpr fun i ↦ by
      fin_cases i <;> norm_num [x, y]) ?_
    have h1 := norm_le_pi_norm (x - y) 1
    have hval : (x - y) 1 = 2 := by simp [x, y]; norm_num
    rwa [hval, Real.norm_eq_abs, abs_of_pos zero_lt_two] at h1
  have hbad := huc x y hx hy; rw [hdiff] at hbad
  linarith [mul_pos hη (Real.rpow_pos_of_pos zero_lt_two p)]

/-- Sharpness counterexample at `|κ| = 1`: on `EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 1 → ℝ)`, the
first-coordinate projection `A` has `‖A‖ = 1` and `e_0(B_2^2, ‖·‖_A) ≥ 1 / 4`, while
`√(log 1) = 0`. -/
theorem not_forall_entropyNumber_opLinftySeminorm_le_mul_sqrt_log :
    ¬ ∃ C > 0, ∀ (n m : ℕ), 2 ≤ n → 1 ≤ m →
      ∀ (A : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin m → ℝ)) (h : ℕ),
        entropyNumber (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
            (fun x y ↦ opLinftySeminorm A (x - y)) (2 ^ (2 ^ h)) ≤
          C * (2 : ℝ) ^ (-(h : ℝ) / 2) *
            Real.sqrt (Real.log (Fintype.card (Fin m) : ℝ)) * ‖A‖ := by
  rintro ⟨C, _, hbound⟩
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 1 → ℝ) :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).smulRight (fun _ : Fin 1 ↦ (1 : ℝ))
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀_mem : e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_basis0_fin2]
  have hAe₀ : opLinftySeminorm A (e₀ - 0) = 1 := by
    rw [sub_zero, opLinftySeminorm_apply]
    have hval : A e₀ = fun _ : Fin 1 ↦ (1 : ℝ) := by ext i; simp [A, e₀]
    rw [hval, Pi.norm_def]; simp
  have hdiam_ge : ENNReal.ofReal 1 ≤ quasiEDiam (fun x y ↦ opLinftySeminorm A (x - y))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    le_of_eq_of_le (congrArg ENNReal.ofReal hAe₀.symm)
      (ofReal_le_quasiEDiam (d := fun x y ↦ opLinftySeminorm A (x - y)) he₀_mem
        (Metric.mem_closedBall_self zero_le_one))
  have hdiam_le : quasiEDiam (fun x y ↦ opLinftySeminorm A (x - y))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ≤
      ENNReal.ofReal 4 * ennrealEntropyNumber (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (fun x y ↦ opLinftySeminorm A (x - y)) (2 ^ (2 ^ (0 : ℕ))) := by
    simpa only [show (2 : ℕ) ^ (2 ^ (0 : ℕ)) = 2 by decide] using
      quasiEDiam_seminorm_le_four_mul_entropyNumber_two (opLinftySeminorm A)
        (Metric.mem_closedBall_self zero_le_one) fun _ hx ↦ by
          simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hfin0 : ennrealEntropyNumber (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (fun x y ↦ opLinftySeminorm A (x - y)) (2 ^ (2 ^ (0 : ℕ))) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (ennrealEntropyNumber_euclideanClosedBall_seminorm_le (opLinftySeminorm A) (norm_nonneg A)
        (fun x hx ↦ (opLinftySeminorm_le_opNorm_mul_norm A x).trans
          ((mul_le_mul_of_nonneg_left hx (norm_nonneg A)).trans_eq (mul_one _))) 0)
  have he0_ge : (1 : ℝ) ≤ 4 * entropyNumber (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (fun x y ↦ opLinftySeminorm A (x - y)) (2 ^ (2 ^ (0 : ℕ))) := by
    have htot := hdiam_ge.trans hdiam_le
    rwa [← ENNReal.ofReal_toReal hfin0, ← entropyNumber_def, ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) (entropyNumber_nonneg _ _ _))] at htot
  have hbad := hbound 2 1 le_rfl le_rfl A 0
  simp only [Fintype.card_fin, Nat.cast_one, Real.log_one, Real.sqrt_zero, mul_zero,
    zero_mul] at hbad
  linarith

end Witnesses

end ProbabilityTheory

end
