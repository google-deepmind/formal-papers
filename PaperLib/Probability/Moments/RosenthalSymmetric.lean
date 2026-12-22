module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Concentration.Bennett
import PaperLib.Probability.Moments.Rosenthal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Moments.Basic

/-!
# Sharp Symmetric Rosenthal Inequality and Orthogonal Projection `Lᵖ` Bounds

This module proves the sharp-constant Johnson–Schechtman–Zinn symmetric Rosenthal inequality for
mutually independent symmetric real-valued random variables (`p ≥ 2`), the matching constant-`1`
lower Rosenthal bound and two-sided norm equivalence, the dual constant-`1` symmetric `L^q` upper
bound (`1 ≤ q ≤ 2`), and Rosenthal's `Lᵖ`-boundedness theorem for orthogonal projections onto
independent symmetric `{-1, 0, 1}`-valued families, plus a concrete witness on `Fin 2 → Bool`.

## Main declarations

- `ProbabilityTheory.rosenthalSymmetricConst`, `ProbabilityTheory.rosenthalSymmetricConst_def`,
  `ProbabilityTheory.rosenthalSymmetricConst_pos`,
  `ProbabilityTheory.rosenthalSymmetricConst_nonneg`,
  `ProbabilityTheory.rosenthalSymmetricConst_exp_one`.
- `ProbabilityTheory.orthogProjFinset`, `ProbabilityTheory.orthogProjFinset_def`,
  `ProbabilityTheory.orthogProjFinset_empty`, `ProbabilityTheory.orthogProjFinset_zero`,
  `ProbabilityTheory.orthogProjFinset_const_mul`, `ProbabilityTheory.orthogProjFinset_add`.
- `ProbabilityTheory.eLpNorm_sum_le_rosenthal_symmetric`,
  `ProbabilityTheory.sum_integral_abs_rpow_le_integral_sum_symmetric`,
  `ProbabilityTheory.lp_sum_le_eLpNorm_sum_symmetric`,
  `ProbabilityTheory.max_eLpNorm_two_lp_le_eLpNorm_sum_symmetric`,
  `ProbabilityTheory.eLpNorm_sum_two_sided_rosenthal_symmetric`.
- `ProbabilityTheory.integral_abs_sum_rpow_le_sum_symmetric`,
  `ProbabilityTheory.eLpNorm_sum_le_lp_symmetric_of_le_two`.
- `ProbabilityTheory.eLpNorm_two_orthogProj_indep_symm_le`,
  `ProbabilityTheory.eLpNorm_orthogProj_indep_threeValued_le`,
  `ProbabilityTheory.exists_nontrivial_rosenthal_symmetric_witness`.

## References

* Konstantinos Konstantos, Pavlos Motakis, *Orthogonal factors of operators on the Rosenthal
  X_{p,w} spaces and the Bourgain-Rosenthal-Schechtman R_ω^p space*, arXiv:2401.09583 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Real Set Filter
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

/-! ### Sharp symmetric Rosenthal constant and finite-rank orthogonal projection -/

section Definitions

/-- Sharp explicit constant `7.35 * (p / log p) = (735 / 100) * (p / log p)` in the symmetric
Rosenthal inequality and orthogonal projection `Lᵖ` bound for `p ≥ 2`. -/
noncomputable def rosenthalSymmetricConst (p : ℝ) : ℝ := (735 / 100 : ℝ) * (p / Real.log p)

/-- Definitional unfolding of `rosenthalSymmetricConst`. -/
theorem rosenthalSymmetricConst_def (p : ℝ) :
    rosenthalSymmetricConst p = (735 / 100 : ℝ) * (p / Real.log p) := by rfl

/-- `rosenthalSymmetricConst p` is strictly positive for all `p ≥ 2`. -/
theorem rosenthalSymmetricConst_pos {p : ℝ} (hp : 2 ≤ p) : 0 < rosenthalSymmetricConst p := by
  rw [rosenthalSymmetricConst_def]; have hlog : 0 < Real.log p := Real.log_pos (by linarith)
  positivity

/-- `rosenthalSymmetricConst p` is nonnegative for all `p ≥ 2`. -/
theorem rosenthalSymmetricConst_nonneg {p : ℝ} (hp : 2 ≤ p) : 0 ≤ rosenthalSymmetricConst p :=
  (rosenthalSymmetricConst_pos hp).le

/-- Evaluation of `rosenthalSymmetricConst` at `p = e`. -/
@[simp, grind =]
theorem rosenthalSymmetricConst_exp_one :
    rosenthalSymmetricConst (Real.exp 1) = (735 / 100 : ℝ) * Real.exp 1 := by
  rw [rosenthalSymmetricConst_def, Real.log_exp, div_one]

/-- Finite-rank orthogonal projection of `g : Ω → ℝ` onto the linear span of `(f i)_{i ∈ s}` in
`L²(μ)`, given by `∑ i ∈ s, ((∫ x, f i x * g x ∂μ) / (∫ x, (f i x) ^ 2 ∂μ)) * f i ω`. -/
noncomputable def orthogProjFinset {Ω ι : Type*} [MeasurableSpace Ω]
    (f : ι → Ω → ℝ) (s : Finset ι) (μ : Measure Ω) (g : Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ s, ((∫ x, f i x * g x ∂μ) / (∫ x, (f i x) ^ 2 ∂μ)) * f i ω

/-- Definitional unfolding of `orthogProjFinset`. -/
theorem orthogProjFinset_def {Ω ι : Type*} [MeasurableSpace Ω]
    (f : ι → Ω → ℝ) (s : Finset ι) (μ : Measure Ω) (g : Ω → ℝ) (ω : Ω) :
    orthogProjFinset f s μ g ω =
      ∑ i ∈ s, ((∫ x, f i x * g x ∂μ) / (∫ x, (f i x) ^ 2 ∂μ)) * f i ω := by rfl

/-- The orthogonal projection over the empty index set vanishes identically. -/
@[simp, grind =]
theorem orthogProjFinset_empty {Ω ι : Type*} [MeasurableSpace Ω]
    (f : ι → Ω → ℝ) (μ : Measure Ω) (g : Ω → ℝ) (ω : Ω) :
    orthogProjFinset f ∅ μ g ω = 0 := by simp [orthogProjFinset_def]

/-- The orthogonal projection of the zero function vanishes identically. -/
@[simp, grind =]
theorem orthogProjFinset_zero {Ω ι : Type*} [MeasurableSpace Ω]
    (f : ι → Ω → ℝ) (s : Finset ι) (μ : Measure Ω) (ω : Ω) :
    orthogProjFinset f s μ 0 ω = 0 := by simp [orthogProjFinset_def]

/-- Scalar homogeneity of `orthogProjFinset` in the projected function. -/
theorem orthogProjFinset_const_mul {Ω ι : Type*} [MeasurableSpace Ω]
    (f : ι → Ω → ℝ) (s : Finset ι) (μ : Measure Ω) (c : ℝ) (g : Ω → ℝ) (ω : Ω) :
    orthogProjFinset f s μ (fun x ↦ c * g x) ω = c * orthogProjFinset f s μ g ω := by
  simp only [orthogProjFinset_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun x ↦ f i x * (c * g x)) = fun x ↦ c * (f i x * g x) by ext x; ring,
    integral_const_mul]; ring

/-- Additivity of `orthogProjFinset` on pairs of functions with integrable products against each
basis element `f i` (`i ∈ s`). -/
theorem orthogProjFinset_add {Ω ι : Type*} [MeasurableSpace Ω]
    {f : ι → Ω → ℝ} {s : Finset ι} {μ : Measure Ω} {g₁ g₂ : Ω → ℝ}
    (hg₁ : ∀ i ∈ s, Integrable (fun x ↦ f i x * g₁ x) μ)
    (hg₂ : ∀ i ∈ s, Integrable (fun x ↦ f i x * g₂ x) μ) (ω : Ω) :
    orthogProjFinset f s μ (fun x ↦ g₁ x + g₂ x) ω =
      orthogProjFinset f s μ g₁ ω + orthogProjFinset f s μ g₂ ω := by
  simp only [orthogProjFinset_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [show (fun x ↦ f i x * (g₁ x + g₂ x)) = fun x ↦ f i x * g₁ x + f i x * g₂ x by ext x; ring,
    integral_add (hg₁ i hi) (hg₂ i hi)]; ring

end Definitions

/-! ### Elementary analytic inequalities and sharp Poissonian tail-to-moment bound -/

section SharpTailToMoment

private lemma exp_one_gt_27 : (27 / 10 : ℝ) < Real.exp 1 :=
  lt_trans (by norm_num) Real.exp_one_gt_d9

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)]
  have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← exp_natCast_mul]; norm_num
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]

private lemma exp_one_le_div_log {p : ℝ} (hp : 1 < p) : Real.exp 1 ≤ p / Real.log p := by
  have hp_pos : 0 < p := by linarith
  have hle := Real.log_le_sub_one_of_pos (by positivity : 0 < p / Real.exp 1)
  rw [Real.log_div hp_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hle
  rw [le_div_iff₀ (Real.log_pos hp), mul_comm]
  exact (le_div_iff₀ (Real.exp_pos 1)).mp (by linarith)

private lemma bennettRate_le_mul_bennettRate_div {v a : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1)
    (ha : 0 ≤ a) : bennettRate a ≤ v * bennettRate (a / v) := by
  let s : ℝ := Real.log (1 + a)
  have h1 : bennettRate a = s * a - bennettPhi s :=
    (mul_sub_bennettPhi_log_one_add (u := a) (by linarith)).symm
  have h2 : s * a - bennettPhi s ≤ v * (s * (a / v) - bennettPhi s) := by
    have : v * (s * (a / v) - bennettPhi s) = s * a - v * bennettPhi s := by field_simp [hv0.ne']
    nlinarith [bennettPhi_nonneg s]
  exact h1.le.trans (h2.trans (mul_le_mul_of_nonneg_left
    (mul_sub_bennettPhi_le_bennettRate (div_nonneg ha hv0.le) s) hv0.le))

private lemma rpow_sum_le_sum_rpow_mul_one_add_card {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (v : ι → ℝ) {p : ℝ} (hp : 1 ≤ p) (hv : ∀ i ∈ s, 0 ≤ v i) :
    (∑ i ∈ s, v i) ^ p ≤
      ∑ i ∈ s, v i ^ p *
        (1 + ∑ j ∈ s.erase i, if 0 < v j then (1 : ℝ) else 0) ^ (p - 1) := by
  let t : Finset ι := s.filter fun i ↦ 0 < v i
  have hsum_eq : ∑ i ∈ s, v i = ∑ i ∈ t, v i := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ s) fun i his hit ↦ ?_
    simp only [t, Finset.mem_filter, his, true_and, not_lt] at hit
    exact le_antisymm hit (hv i his)
  have hcard : ∀ i ∈ t,
      (t.card : ℝ) = 1 + ∑ j ∈ s.erase i, if 0 < v j then (1 : ℝ) else 0 := fun i hit ↦ by
    have htot : (t.card : ℝ) = ∑ j ∈ s, if 0 < v j then (1 : ℝ) else 0 := by
      simp [t, Finset.sum_boole]
    rw [htot, ← Finset.add_sum_erase s _ (Finset.mem_filter.mp hit).1,
      ite_eq_left (Finset.mem_filter.mp hit).2]
  rw [hsum_eq]
  calc (∑ i ∈ t, v i) ^ p
      ≤ (t.card : ℝ) ^ (p - 1) * ∑ i ∈ t, v i ^ p :=
        Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg t hp fun i hi ↦ (Finset.mem_filter.mp hi).2.le
    _ = ∑ i ∈ t, v i ^ p *
          (1 + ∑ j ∈ s.erase i, if 0 < v j then (1 : ℝ) else 0) ^ (p - 1) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ by rw [mul_comm, hcard i hi]
    _ ≤ ∑ i ∈ s, v i ^ p *
          (1 + ∑ j ∈ s.erase i, if 0 < v j then (1 : ℝ) else 0) ^ (p - 1) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ s) fun i his _ ↦ ?_
        have hnn : 0 ≤ ∑ j ∈ s.erase i, if 0 < v j then (1 : ℝ) else 0 :=
          Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
        exact mul_nonneg (Real.rpow_nonneg (hv i his) p) (Real.rpow_nonneg (by linarith) (p - 1))

private lemma sharp_tail_integrand_le {p t : ℝ} (hp : 2 ≤ p) (ht : 3 * (p / Real.log p) < t) :
    t ^ (p - 1) * Real.exp (-(t * Real.log t - t)) ≤
      (3 * (p / Real.log p)) ^ (p - 1) * Real.exp (-(p - 1)) * Real.exp (-Real.log 2 * t) := by
  have hp_pos : 0 < p := by linarith
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by linarith)
  set t₀ : ℝ := 3 * (p / Real.log p)
  have ht₀_pos : 0 < t₀ := by positivity
  have ht_pos : 0 < t := ht₀_pos.trans ht
  have hmargin : Real.log 2 ≤ Real.log t₀ - 1 - p / t₀ := by
    have hlogt₀ : Real.log t₀ = Real.log 3 + Real.log p - Real.log (Real.log p) := by
      dsimp only [t₀]
      rw [Real.log_mul (by norm_num) (div_ne_zero hp_pos.ne' hlogp_pos.ne'),
        Real.log_div hp_pos.ne' hlogp_pos.ne']; ring
    have hpt₀ : p / t₀ = Real.log p / 3 := by
      dsimp only [t₀]; field_simp [hp_pos.ne', hlogp_pos.ne']
    have hineq := Real.log_le_sub_one_of_pos (by positivity : 0 < (2 / 3 : ℝ) * Real.log p)
    rw [Real.log_mul (by norm_num) hlogp_pos.ne', Real.log_div (by norm_num) (by norm_num)] at hineq
    linarith
  have hsplit : t ^ (p - 1) = t₀ ^ (p - 1) * (t / t₀) ^ (p - 1) := by
    rw [← Real.mul_rpow ht₀_pos.le (div_nonneg ht_pos.le ht₀_pos.le), mul_div_cancel₀ t ht₀_pos.ne']
  have hexp_pow : (t / t₀) ^ (p - 1) ≤ Real.exp ((p - 1) * (t / t₀ - 1)) := by
    rw [Real.rpow_def_of_pos (div_pos ht_pos ht₀_pos)]
    exact Real.exp_le_exp.mpr
      (by nlinarith [Real.log_le_sub_one_of_pos (div_pos ht_pos ht₀_pos)])
  have hlog_mono : Real.log t₀ ≤ Real.log t := Real.log_le_log ht₀_pos ht.le
  have hcomb : (p - 1) * (t / t₀ - 1) + -(t * Real.log t - t) ≤ -(p - 1) + -Real.log 2 * t := by
    have hpt_le : (p - 1) / t₀ ≤ p / t₀ := div_le_div_of_nonneg_right (by linarith) ht₀_pos.le
    have hrew : (p - 1) * (t / t₀ - 1) = -(p - 1) + ((p - 1) / t₀) * t := by
      field_simp [ht₀_pos.ne']; ring
    nlinarith
  calc t ^ (p - 1) * Real.exp (-(t * Real.log t - t))
      = t₀ ^ (p - 1) * ((t / t₀) ^ (p - 1) * Real.exp (-(t * Real.log t - t))) := by
        rw [hsplit, mul_assoc]
    _ ≤ t₀ ^ (p - 1) * Real.exp ((p - 1) * (t / t₀ - 1) + -(t * Real.log t - t)) := by
        rw [Real.exp_add]; gcongr
    _ ≤ t₀ ^ (p - 1) * Real.exp (-(p - 1)) * Real.exp (-Real.log 2 * t) := by
        rw [mul_assoc, ← Real.exp_add]; gcongr

private lemma sharp_tail_upper_coeff_le {p : ℝ} (hp : 2 ≤ p) :
    let t₀ : ℝ := 3 * (p / Real.log p)
    p * (2 * t₀ ^ (p - 1) * Real.exp (-(p - 1)) *
      (Real.exp (-Real.log 2 * t₀) / Real.log 2)) ≤ (1 / 12 : ℝ) * t₀ ^ p := by
  intro t₀
  have hp_pos : 0 < p := by linarith
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht₀_ge8 : 8 ≤ t₀ := by
    have := exp_one_gt_27.le.trans (exp_one_le_div_log (p := p) (by linarith))
    dsimp only [t₀]; nlinarith
  have ht₀_pos : 0 < t₀ := by linarith
  have hlog_exp : Real.log p * Real.exp (-(p - 1)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    refine (div_le_one (Real.exp_pos _)).mpr ?_
    linarith [Real.log_le_sub_one_of_pos hp_pos, Real.add_one_le_exp (p - 1)]
  have hexp_t0 : Real.exp (-Real.log 2 * t₀) ≤ 1 / 16 := by
    have h4 : (4 : ℝ) ≤ Real.log 2 * t₀ := by nlinarith [half_lt_log_two]
    have he4 : (16 : ℝ) ≤ Real.exp 4 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [exp_one_gt_27]
      rw [show Real.exp 4 = Real.exp 1 ^ 4 by rw [← exp_natCast_mul]; norm_num]
      nlinarith [sq_nonneg (Real.exp 1 - 2), sq_nonneg (Real.exp 1 ^ 2 - 4)]
    calc Real.exp (-Real.log 2 * t₀) ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 4)⁻¹ := Real.exp_neg 4
      _ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he4
      _ = 1 / 16 := by norm_num
  have hdiv_log2 : (Real.log 2)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hlog2_pos (by norm_num)]; linarith [half_lt_log_two]
  have hcoeff :
      (2 / 3 : ℝ) * (Real.log p * Real.exp (-(p - 1))) *
        (Real.exp (-Real.log 2 * t₀) * (Real.log 2)⁻¹) ≤ 1 / 12 := by
    have hprod1 : Real.exp (-Real.log 2 * t₀) * (Real.log 2)⁻¹ ≤ (1 / 16 : ℝ) * 2 :=
      mul_le_mul hexp_t0 hdiv_log2 (inv_nonneg.mpr hlog2_pos.le) (by norm_num)
    have hprod2 : (Real.log p * Real.exp (-(p - 1))) *
        (Real.exp (-Real.log 2 * t₀) * (Real.log 2)⁻¹) ≤ 1 * ((1 / 16 : ℝ) * 2) :=
      mul_le_mul hlog_exp hprod1 (by positivity) (by norm_num)
    nlinarith
  have hrew :
      p * (2 * t₀ ^ (p - 1) * Real.exp (-(p - 1)) * (Real.exp (-Real.log 2 * t₀) / Real.log 2)) =
      t₀ ^ p * ((2 / 3 : ℝ) * (Real.log p * Real.exp (-(p - 1))) *
        (Real.exp (-Real.log 2 * t₀) * (Real.log 2)⁻¹)) := by
    have hpt : p * (2 * t₀ ^ (p - 1)) = t₀ ^ p * ((2 / 3 : ℝ) * Real.log p) := by
      have hpow : t₀ ^ p = t₀ ^ (p - 1) * t₀ := by rw [← Real.rpow_add_one ht₀_pos.ne']; ring_nf
      have hp_eq : p = t₀ * (Real.log p / 3) := by dsimp only [t₀]; field_simp [hlogp_pos.ne']
      rw [hpow]; conv_lhs => arg 1; rw [hp_eq]
      ring
    rw [div_eq_mul_inv, show p * (2 * t₀ ^ (p - 1) * Real.exp (-(p - 1)) *
        (Real.exp (-Real.log 2 * t₀) * (Real.log 2)⁻¹)) =
      (p * (2 * t₀ ^ (p - 1))) * Real.exp (-(p - 1)) *
        (Real.exp (-Real.log 2 * t₀) * (Real.log 2)⁻¹) by ring, hpt]; ring
  rw [hrew]; nlinarith [Real.rpow_nonneg ht₀_pos.le p]

private lemma eLpNorm_le_of_sharp_poissonian_tail {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ} {p : ℝ}
    (hp : 2 ≤ p) (hZ_nn : 0 ≤ᵐ[μ] Z) (hZ_meas : AEMeasurable Z μ)
    (htail : ∀ t : ℝ, 1 ≤ t →
      μ.real {ω | t ≤ Z ω} ≤ 2 * Real.exp (-(t * Real.log t - t))) :
    eLpNorm Z (ENNReal.ofReal p) μ ≤ ENNReal.ofReal ((16 / 5 : ℝ) * (p / Real.log p)) := by
  have hp_pos : 0 < p := by linarith
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set t₀ : ℝ := 3 * (p / Real.log p)
  have ht₀_ge8 : 8 ≤ t₀ := by
    have := exp_one_gt_27.le.trans (exp_one_le_div_log (p := p) (by linarith))
    dsimp only [t₀]; nlinarith
  have ht₀_pos : 0 < t₀ := by linarith
  have hI1 : ENNReal.ofReal p *
      ∫⁻ t in Ioc (0 : ℝ) t₀, μ {ω | t ≤ Z ω} * ENNReal.ofReal (t ^ (p - 1)) ≤
        ENNReal.ofReal (t₀ ^ p) := by
    have hcalc : ∫⁻ t in Ioc (0 : ℝ) t₀, ENNReal.ofReal (t ^ (p - 1)) =
        ENNReal.ofReal (t₀ ^ p / p) := by
      have hint := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := t₀)
        (r := p - 1) (by linarith)
      have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) t₀)] fun t : ℝ ↦ t ^ (p - 1) :=
        (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ Real.rpow_nonneg ht.1.le (p - 1)
      rw [← ofReal_integral_eq_lintegral_ofReal hint.1 hnn,
        ← intervalIntegral.integral_of_le ht₀_pos.le,
        integral_rpow (Or.inl (by linarith : -1 < p - 1))]
      simp [Real.zero_rpow hp_pos.ne']
    calc ENNReal.ofReal p *
          ∫⁻ t in Ioc (0 : ℝ) t₀, μ {ω | t ≤ Z ω} * ENNReal.ofReal (t ^ (p - 1))
        ≤ ENNReal.ofReal p * ∫⁻ t in Ioc (0 : ℝ) t₀, ENNReal.ofReal (t ^ (p - 1)) := by
          gcongr; exact (mul_le_mul_of_nonneg_right prob_le_one bot_le).trans_eq (one_mul _)
      _ = ENNReal.ofReal (t₀ ^ p) := by
          rw [hcalc, ← ENNReal.ofReal_mul hp_pos.le, mul_div_cancel₀ _ hp_pos.ne']
  have hI2 : ENNReal.ofReal p *
      ∫⁻ t in Ioi t₀, μ {ω | t ≤ Z ω} * ENNReal.ofReal (t ^ (p - 1)) ≤
        ENNReal.ofReal ((1 / 12 : ℝ) * t₀ ^ p) := by
    have hexp_int : ∫⁻ t in Ioi t₀, ENNReal.ofReal (Real.exp (-Real.log 2 * t)) =
        ENNReal.ofReal (Real.exp (-Real.log 2 * t₀) / Real.log 2) := by
      have hneg : -Real.log 2 < 0 := neg_lt_zero.mpr hlog2_pos
      rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi hneg t₀)
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
        integral_exp_mul_Ioi hneg t₀, neg_div_neg_eq]
    have hstep : ∫⁻ t in Ioi t₀, μ {ω | t ≤ Z ω} * ENNReal.ofReal (t ^ (p - 1)) ≤
        ENNReal.ofReal (2 * t₀ ^ (p - 1) * Real.exp (-(p - 1)) *
          (Real.exp (-Real.log 2 * t₀) / Real.log 2)) := by
      calc ∫⁻ t in Ioi t₀, μ {ω | t ≤ Z ω} * ENNReal.ofReal (t ^ (p - 1))
          ≤ ∫⁻ t in Ioi t₀,
              ENNReal.ofReal (2 * t₀ ^ (p - 1) * Real.exp (-(p - 1))) *
                ENNReal.ofReal (Real.exp (-Real.log 2 * t)) := by
            refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
            have hmeas : μ {ω | t ≤ Z ω} ≤
                ENNReal.ofReal (2 * Real.exp (-(t * Real.log t - t))) := by
              rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
              exact ENNReal.ofReal_le_ofReal (htail t (by linarith [ht.out] : 1 ≤ t))
            calc μ {ω | t ≤ Z ω} * ENNReal.ofReal (t ^ (p - 1))
                ≤ ENNReal.ofReal (2 * (t ^ (p - 1) * Real.exp (-(t * Real.log t - t)))) := by
                  refine (mul_le_mul_of_nonneg_right hmeas bot_le).trans_eq ?_
                  rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
              _ ≤ ENNReal.ofReal (2 * (t₀ ^ (p - 1) * Real.exp (-(p - 1)) *
                    Real.exp (-Real.log 2 * t))) :=
                  ENNReal.ofReal_le_ofReal
                    (mul_le_mul_of_nonneg_left (sharp_tail_integrand_le hp ht) (by norm_num))
              _ = ENNReal.ofReal (2 * t₀ ^ (p - 1) * Real.exp (-(p - 1))) *
                    ENNReal.ofReal (Real.exp (-Real.log 2 * t)) := by
                  rw [← mul_assoc, ← mul_assoc, ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (2 * t₀ ^ (p - 1) * Real.exp (-(p - 1)) *
              (Real.exp (-Real.log 2 * t₀) / Real.log 2)) := by
            rw [lintegral_const_mul _ (by fun_prop), hexp_int, ← ENNReal.ofReal_mul (by positivity)]
    calc ENNReal.ofReal p * ∫⁻ t in Ioi t₀, μ {ω | t ≤ Z ω} * ENNReal.ofReal (t ^ (p - 1))
        ≤ ENNReal.ofReal p * ENNReal.ofReal (2 * t₀ ^ (p - 1) * Real.exp (-(p - 1)) *
              (Real.exp (-Real.log 2 * t₀) / Real.log 2)) := by gcongr
      _ = ENNReal.ofReal (p * (2 * t₀ ^ (p - 1) * Real.exp (-(p - 1)) *
            (Real.exp (-Real.log 2 * t₀) / Real.log 2))) := (ENNReal.ofReal_mul hp_pos.le).symm
      _ ≤ ENNReal.ofReal ((1 / 12 : ℝ) * t₀ ^ p) :=
          ENNReal.ofReal_le_ofReal (sharp_tail_upper_coeff_le hp)
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (Z ω ^ p) ∂μ ≤
      ENNReal.ofReal (((16 / 15 : ℝ) * t₀) ^ p) := by
    have h13 : (13 / 12 : ℝ) * t₀ ^ p ≤ ((16 / 15 : ℝ) * t₀) ^ p := by
      rw [Real.mul_rpow (by norm_num) ht₀_pos.le]
      have hpow2 : (13 / 12 : ℝ) ≤ (16 / 15 : ℝ) ^ p :=
        (by norm_num : (13 / 12 : ℝ) ≤ (16 / 15 : ℝ) ^ (2 : ℝ)).trans
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp)
      exact mul_le_mul_of_nonneg_right hpow2 (Real.rpow_nonneg ht₀_pos.le p)
    calc ∫⁻ ω, ENNReal.ofReal (Z ω ^ p) ∂μ
        = (ENNReal.ofReal p *
            ∫⁻ t in Ioc (0 : ℝ) t₀, μ {ω | t ≤ Z ω} * ENNReal.ofReal (t ^ (p - 1))) +
          (ENNReal.ofReal p *
            ∫⁻ t in Ioi t₀, μ {ω | t ≤ Z ω} * ENNReal.ofReal (t ^ (p - 1))) := by
          rw [lintegral_rpow_eq_lintegral_meas_le_mul μ hZ_nn hZ_meas hp_pos,
            ← Ioc_union_Ioi_eq_Ioi ht₀_pos.le,
            lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl), mul_add]
      _ ≤ ENNReal.ofReal (t₀ ^ p) + ENNReal.ofReal ((1 / 12 : ℝ) * t₀ ^ p) := add_le_add hI1 hI2
      _ = ENNReal.ofReal ((13 / 12 : ℝ) * t₀ ^ p) := by
          rw [← ENNReal.ofReal_add (Real.rpow_nonneg ht₀_pos.le p) (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal (((16 / 15 : ℝ) * t₀) ^ p) := ENNReal.ofReal_le_ofReal h13
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp_pos]
  rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top hZ_meas.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp_pos.le]
  have hcongr : (∫⁻ ω, ‖Z ω‖ₑ ^ p ∂μ) = ∫⁻ ω, ENNReal.ofReal (Z ω ^ p) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hZ_nn] with ω hω
    rw [Real.eNorm_eq_ofReal hω, ENNReal.ofReal_rpow_of_nonneg hω hp_pos.le]
  rw [hcongr]
  calc (∫⁻ ω, ENNReal.ofReal (Z ω ^ p) ∂μ) ^ (1 / p)
      ≤ (ENNReal.ofReal (((16 / 15 : ℝ) * t₀) ^ p)) ^ (1 / p) := by gcongr
    _ = ENNReal.ofReal ((16 / 5 : ℝ) * (p / Real.log p)) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le,
          ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
        dsimp only [t₀]; congr 1; ring

end SharpTailToMoment

/-! ### Sharp-constant symmetric Rosenthal upper bound (`p ≥ 2`) -/

section SymmetricUpper

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private lemma integral_eq_zero_of_identDistrib_neg {X : Ω → ℝ}
    (hsym : IdentDistrib X (-X) μ μ) : ∫ ω, X ω ∂μ = 0 := by
  have h := hsym.integral_eq
  change ∫ ω, X ω ∂μ = ∫ ω, -(X ω) ∂μ at h
  rw [integral_neg] at h; linarith

private lemma identDistrib_neg_const_mul {X : Ω → ℝ} (c : ℝ) (hsym : IdentDistrib X (-X) μ μ) :
    IdentDistrib (fun ω ↦ c * X ω) (-(fun ω ↦ c * X ω)) μ μ := by
  convert hsym.const_mul c using 1; ext ω; simp [mul_neg]

private lemma identDistrib_neg_trunc_le_one {X : Ω → ℝ} (hsym : IdentDistrib X (-X) μ μ) :
    IdentDistrib (fun ω ↦ if |X ω| ≤ 1 then X ω else 0)
      (-(fun ω ↦ if |X ω| ≤ 1 then X ω else 0)) μ μ := by
  let T : ℝ → ℝ := fun x ↦ if |x| ≤ 1 then x else 0
  have hT_m : Measurable T :=
    Measurable.ite (measurableSet_le measurable_norm measurable_const)
      measurable_id measurable_const
  have hneg : -(fun ω ↦ if |X ω| ≤ 1 then X ω else 0) = T ∘ (-X) := by
    ext ω; dsimp only [Pi.neg_apply, Function.comp_apply, T]
    by_cases h : |X ω| ≤ 1 <;> simp [h]
  rw [hneg]; exact hsym.comp hT_m

private lemma eLpNorm_sq_eq_ofReal_integral_sq {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ) ^ (2 : ℝ) = ENNReal.ofReal (∫ ω, f ω ^ 2 ∂μ) := by
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hf.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
    ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  refine lintegral_congr fun ω ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
  congr 1; norm_cast; exact sq_abs _

private lemma sum_integral_sq_le_one_of_symm [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    {s : Finset ι} (h_indep : iIndepFun X μ)
    (hsym : ∀ i ∈ s, IdentDistrib (X i) (-X i) μ μ) (hL2 : ∀ i ∈ s, MemLp (X i) 2 μ)
    (hnorm : eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) 2 μ ≤ 1) :
    ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ 1 := by
  have hmean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0 :=
    fun i hi ↦ integral_eq_zero_of_identDistrib_neg (hsym i hi)
  have hsum_sq := ENNReal.rpow_le_rpow hnorm (by norm_num : (0 : ℝ) ≤ 2)
  rw [h_indep.eLpNorm_sum_two_eq hmean hL2, ← ENNReal.rpow_mul,
    one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one, ENNReal.one_rpow] at hsum_sq
  refine (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _,
    ENNReal.ofReal_one]
  exact (Finset.sum_le_sum fun i hi ↦ (eLpNorm_sq_eq_ofReal_integral_sq (hL2 i hi)).symm.le).trans
    hsum_sq

private lemma eLpNorm_symm_bounded_truncation_le [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    {s : Finset ι} {p : ℝ} (hp : 2 ≤ p) (h_indep : iIndepFun X μ)
    (hsym : ∀ i ∈ s, IdentDistrib (X i) (-X i) μ μ)
    (hLp : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal p) μ)
    (hL2_sum : eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) 2 μ ≤ 1) :
    let U : ι → Ω → ℝ := fun i ω ↦ if |X i ω| ≤ 1 then X i ω else 0
    eLpNorm (fun ω ↦ ∑ i ∈ s, U i ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((16 / 5 : ℝ) * (p / Real.log p)) := by
  intro U
  have hL2 : ∀ i ∈ s, MemLp (X i) 2 μ :=
    fun i hi ↦ (hLp i hi).mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hp)
  have hvX := sum_integral_sq_le_one_of_symm h_indep hsym hL2 hL2_sum
  have hT_m : Measurable (fun x : ℝ ↦ if |x| ≤ 1 then x else 0) :=
    Measurable.ite (measurableSet_le measurable_norm measurable_const)
      measurable_id measurable_const
  have hU_indep : iIndepFun U μ := h_indep.comp (fun _ x ↦ if |x| ≤ 1 then x else 0) fun _ ↦ hT_m
  have hU_ae : ∀ i ∈ s, AEMeasurable (U i) μ :=
    fun i hi ↦ hT_m.comp_aemeasurable (hL2 i hi).aemeasurable
  have hU_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, |U i ω| ≤ 1 := fun i _ ↦ Eventually.of_forall fun ω ↦ by
    dsimp only [U]; split_ifs with h <;> [exact h; simp]
  have hU_mean : ∀ i ∈ s, ∫ ω, U i ω ∂μ = 0 := fun i hi ↦
    integral_eq_zero_of_identDistrib_neg (identDistrib_neg_trunc_le_one (hsym i hi))
  have hU_L2 : ∀ i ∈ s, MemLp (U i) 2 μ := fun i hi ↦
    MemLp.of_bound (hU_ae i hi).aestronglyMeasurable 1 (by simpa using hU_bdd i hi)
  have hU_var_le : ∑ i ∈ s, ∫ ω, U i ω ^ 2 ∂μ ≤ 1 := by
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans hvX
    exact integral_mono (hU_L2 i hi).integrable_sq (hL2 i hi).integrable_sq fun ω ↦ by
      dsimp only [U]; split_ifs <;> [exact le_rfl; simpa using sq_nonneg (X i ω)]
  have hS_ae : AEMeasurable (fun ω ↦ ∑ i ∈ s, U i ω) μ := Finset.aemeasurable_fun_sum s hU_ae
  have htail : ∀ t : ℝ, 1 ≤ t →
      μ.real {ω | t ≤ |∑ i ∈ s, U i ω|} ≤ 2 * Real.exp (-(t * Real.log t - t)) := by
    intro t ht
    set v : ℝ := ∑ i ∈ s, ∫ ω, U i ω ^ 2 ∂μ
    rcases (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _ : 0 ≤ v).eq_or_lt
      with hv0 | hv_pos
    · have hup := hU_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero hU_L2 hv0.symm
        (by linarith : 0 < t)
      have hneg : iIndepFun (fun i ω ↦ -U i ω) μ :=
        hU_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
      have hlo := hneg.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero
        (fun i hi ↦ (hU_L2 i hi).neg) (by simpa [neg_sq] using hv0.symm) (by linarith : 0 < t)
      simp only [Finset.sum_neg_distrib] at hlo
      exact (TauCeti.measureReal_le_abs_le_add.trans_eq (by rw [hup, hlo, add_zero])).trans
        (by positivity)
    · have hben := hU_indep.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate hU_ae hU_mean
        hU_bdd zero_lt_one hv_pos (by linarith : 0 ≤ t)
      have hrate1 := bennettRate_le_mul_bennettRate_div hv_pos hU_var_le (by linarith : 0 ≤ t)
      have hrate2 : t * Real.log t - t ≤ bennettRate t := by
        rw [bennettRate_def]
        have hlog_le := Real.log_le_log (by linarith : 0 < t) (by linarith : t ≤ 1 + t)
        have hmul : t * Real.log t ≤ (1 + t) * Real.log (1 + t) :=
          (mul_le_mul_of_nonneg_left hlog_le (by linarith)).trans
            (mul_le_mul_of_nonneg_right (by linarith) ((Real.log_nonneg ht).trans hlog_le))
        linarith
      refine hben.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
      rw [show -(v / 1 ^ 2) * bennettRate (1 * t / v) = -(v * bennettRate (t / v)) by simp]
      linarith
  rw [eLpNorm_congr_norm_ae hS_ae.aestronglyMeasurable hS_ae.norm.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by simp)]
  exact eLpNorm_le_of_sharp_poissonian_tail hp (Eventually.of_forall fun _ ↦ abs_nonneg _)
    hS_ae.norm htail

private lemma eLpNorm_symm_bernoulli_sum_le [IsProbabilityMeasure μ] {I : ι → Ω → ℝ}
    {t : Finset ι} {p : ℝ} (hp : 2 ≤ p) (hI_indep : iIndepFun I μ)
    (hI_meas : ∀ j ∈ t, AEMeasurable (I j) μ) (hI_val : ∀ j ∈ t, ∀ ω, I j ω = 0 ∨ I j ω = 1)
    (hsum_le : ∑ j ∈ t, ∫ ω, I j ω ∂μ ≤ 1) :
    eLpNorm (fun ω ↦ ∑ j ∈ t, I j ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((16 / 5 : ℝ) * (p / Real.log p)) := by
  have hI_nn : ∀ j ∈ t, ∀ ω, 0 ≤ I j ω := fun j hj ω ↦ by
    rcases hI_val j hj ω with h | h <;> linarith
  have hI_le1 : ∀ j ∈ t, ∀ ω, I j ω ≤ 1 := fun j hj ω ↦ by
    rcases hI_val j hj ω with h | h <;> linarith
  have hI_int : ∀ j ∈ t, Integrable (I j) μ := fun j hj ↦
    Integrable.of_bound (hI_meas j hj).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hI_nn j hj ω)]; exact hI_le1 j hj ω)
  have hN_meas : AEMeasurable (fun ω ↦ ∑ j ∈ t, I j ω) μ := Finset.aemeasurable_fun_sum t hI_meas
  refine eLpNorm_le_of_sharp_poissonian_tail hp
    (Eventually.of_forall fun ω ↦ Finset.sum_nonneg fun j hj ↦ hI_nn j hj ω) hN_meas fun u hu ↦ ?_
  set lam : ℝ := Real.log u
  have hlam : 0 ≤ lam := Real.log_nonneg hu
  have hN_bdd : ∀ᵐ ω ∂μ, ∑ j ∈ t, I j ω ≤ t.card := Eventually.of_forall fun ω ↦ by
    simpa using Finset.sum_le_card_nsmul t (fun j ↦ I j ω) (1 : ℝ) fun j hj ↦ hI_le1 j hj ω
  have hchernoff := measure_ge_le_exp_mul_mgf u hlam
    (integrable_exp_mul_of_le lam (t.card : ℝ) hlam hN_meas hN_bdd)
  have hmgf_sum : mgf (fun ω ↦ ∑ j ∈ t, I j ω) μ lam ≤ Real.exp (Real.exp lam - 1) := by
    rw [hI_indep.mgf_sum_of_aemeasurable hI_meas]
    calc ∏ j ∈ t, mgf (I j) μ lam
        ≤ ∏ j ∈ t, Real.exp ((Real.exp lam - 1) * ∫ ω, I j ω ∂μ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun j hj ↦ by
            have hpt : (fun ω ↦ Real.exp (lam * I j ω)) =
                fun ω ↦ 1 + (Real.exp lam - 1) * I j ω := by
              ext ω; rcases hI_val j hj ω with h | h <;> simp [h]
            rw [mgf, hpt, integral_add (integrable_const 1) ((hI_int j hj).const_mul _),
              integral_const_mul, integral_const, probReal_univ, one_smul]
            linarith [Real.add_one_le_exp ((Real.exp lam - 1) * ∫ ω, I j ω ∂μ)]
      _ = Real.exp ((Real.exp lam - 1) * ∑ j ∈ t, ∫ ω, I j ω ∂μ) := by
          rw [← Real.exp_sum, ← Finset.mul_sum]
      _ ≤ Real.exp (Real.exp lam - 1) := by
          have : 0 ≤ Real.exp lam - 1 := sub_nonneg.mpr (Real.one_le_exp hlam)
          exact Real.exp_le_exp.mpr (by nlinarith)
  have hbound1 : Real.exp (-lam * u) * Real.exp (Real.exp lam - 1) =
      Real.exp (-(u * Real.log u - u + 1)) := by
    rw [← Real.exp_add]; congr 1; dsimp only [lam]; rw [Real.exp_log (by linarith)]; ring
  calc μ.real {ω | u ≤ ∑ j ∈ t, I j ω}
      ≤ Real.exp (-(u * Real.log u - u + 1)) :=
        (hchernoff.trans (mul_le_mul_of_nonneg_left hmgf_sum (Real.exp_pos _).le)).trans_eq hbound1
    _ ≤ Real.exp (-(u * Real.log u - u)) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ 2 * Real.exp (-(u * Real.log u - u)) := by linarith [Real.exp_pos (-(u * Real.log u - u))]

private lemma lintegral_one_add_bernoulli_rpow_le_sharp [IsProbabilityMeasure μ] {I : ι → Ω → ℝ}
    {t : Finset ι} {p : ℝ} (hp : 2 ≤ p) (hI_indep : iIndepFun I μ)
    (hI_meas : ∀ j ∈ t, AEMeasurable (I j) μ) (hI_val : ∀ j ∈ t, ∀ ω, I j ω = 0 ∨ I j ω = 1)
    (hsum_le : ∑ j ∈ t, ∫ ω, I j ω ∂μ ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal ((1 + ∑ j ∈ t, I j ω) ^ (p - 1)) ∂μ ≤
      ENNReal.ofReal (((18 / 5 : ℝ) * (p / Real.log p)) ^ p) := by
  have hp_pos : 0 < p := by linarith
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by linarith)
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp_pos]
  have h1le_p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ p)
  have h1_le : (1 : ℝ) ≤ (2 / 5 : ℝ) * (p / Real.log p) := by
    have := exp_one_gt_27.le.trans (exp_one_le_div_log (p := p) (by linarith)); linarith
  let N : Ω → ℝ := fun ω ↦ ∑ j ∈ t, I j ω
  have h1N_Lp : eLpNorm (fun ω ↦ 1 + N ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((18 / 5 : ℝ) * (p / Real.log p)) := by
    have h1norm : eLpNorm (fun _ : Ω ↦ (1 : ℝ)) (ENNReal.ofReal p) μ = 1 := by
      rw [eLpNorm_const (1 : ℝ) hp0 (NeZero.ne μ)]; simp
    have hN_Lp := eLpNorm_symm_bernoulli_sum_le hp hI_indep hI_meas hI_val hsum_le
    calc eLpNorm (fun ω ↦ 1 + N ω) (ENNReal.ofReal p) μ
        ≤ eLpNorm (fun _ : Ω ↦ (1 : ℝ)) (ENNReal.ofReal p) μ +
            eLpNorm N (ENNReal.ofReal p) μ := eLpNorm_add_le h1le_p
      _ ≤ ENNReal.ofReal (1 + (16 / 5 : ℝ) * (p / Real.log p)) := by
          rw [h1norm, ← ENNReal.ofReal_one, ENNReal.ofReal_add zero_le_one (by positivity)]
          gcongr
      _ ≤ ENNReal.ofReal ((18 / 5 : ℝ) * (p / Real.log p)) := ENNReal.ofReal_le_ofReal (by linarith)
  have h1N_aesm : AEStronglyMeasurable (fun ω ↦ 1 + N ω) μ :=
    aestronglyMeasurable_const.add (Finset.aemeasurable_fun_sum t hI_meas).aestronglyMeasurable
  have h1N_pow := ENNReal.rpow_le_rpow h1N_Lp hp_pos.le
  rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top h1N_aesm, eLpNorm'_eq_lintegral_eNorm,
    ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne',
    ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le] at h1N_pow
  refine (lintegral_mono fun ω ↦ ?_).trans h1N_pow
  have hN_nn : 0 ≤ N ω := Finset.sum_nonneg fun j hj ↦ by
    rcases hI_val j hj ω with h | h <;> linarith
  rw [Real.eNorm_eq_ofReal (by linarith), ENNReal.ofReal_rpow_of_nonneg (by linarith) hp_pos.le]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))

private lemma indep_lintegral_heavy_term [DecidableEq ι] {X : ι → Ω → ℝ}
    {s : Finset ι} {p : ℝ} (h_indep : iIndepFun X μ)
    (hLp : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal p) μ) (i : ι) (hi : i ∈ s) :
    let V : ι → Ω → ℝ := fun j ω ↦ if 1 < |X j ω| then |X j ω| else 0
    let I : ι → Ω → ℝ := fun j ω ↦ if 1 < |X j ω| then 1 else 0
    ∫⁻ ω, ENNReal.ofReal (V i ω ^ p) *
        ENNReal.ofReal ((1 + ∑ j ∈ s.erase i, I j ω) ^ (p - 1)) ∂μ =
      (∫⁻ ω, ENNReal.ofReal (V i ω ^ p) ∂μ) *
        (∫⁻ ω, ENNReal.ofReal ((1 + ∑ j ∈ s.erase i, I j ω) ^ (p - 1)) ∂μ) := by
  intro V I
  have hset_m : MeasurableSet {x : ℝ | 1 < |x|} := measurableSet_lt measurable_const measurable_norm
  have hV_m : Measurable (fun x : ℝ ↦ if 1 < |x| then |x| else 0) :=
    Measurable.ite hset_m measurable_norm measurable_const
  have hI_m : Measurable (fun x : ℝ ↦ if 1 < |x| then (1 : ℝ) else 0) :=
    Measurable.ite hset_m measurable_const measurable_const
  let g : s → ℝ → ℝ := fun j x ↦
    if j.val = i then (if 1 < |x| then |x| else 0) else (if 1 < |x| then 1 else 0)
  have hg_m : ∀ j : s, Measurable (g j) := fun j ↦ by
    dsimp only [g]; split_ifs <;> [exact hV_m; exact hI_m]
  have hg_ae : ∀ j : s, AEMeasurable (g j ∘ X j.val) μ :=
    fun j ↦ (hg_m j).comp_aemeasurable (hLp j.val j.property).aemeasurable
  have hind_raw := ((h_indep.precomp Subtype.val_injective).comp g
    hg_m).indepFun_finsetSum_of_notMem₀ hg_ae (Finset.notMem_erase (⟨i, hi⟩ : s) Finset.univ)
  have hsum_eq : (∑ j ∈ Finset.univ.erase (⟨i, hi⟩ : s), g j ∘ X j.val) =
      fun ω ↦ ∑ j ∈ s.erase i, I j ω := by
    ext ω; simp only [Finset.sum_apply, Function.comp_apply]
    refine Finset.sum_nbij Subtype.val
      (fun j hj ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext h), j.property⟩)
      (fun _ _ _ _ hab ↦ Subtype.ext hab)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).2⟩,
        by simp [Subtype.ext_iff, (Finset.mem_erase.mp hj).1], rfl⟩)
      (fun j hj ↦ by
        have hne : j.val ≠ i := fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext h)
        simp [g, I, hne])
  have hV_eq : g ⟨i, hi⟩ ∘ X (⟨i, hi⟩ : s).val = V i := by ext ω; simp [g, V]
  rw [hsum_eq, hV_eq] at hind_raw
  have hφ1 : Measurable (fun x : ℝ ↦ ENNReal.ofReal (x ^ p)) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const p)
  have hφ2 : Measurable (fun y : ℝ ↦ ENNReal.ofReal ((1 + y) ^ (p - 1))) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.add measurable_id).pow_const (p - 1))
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'
    (hφ1.comp_aemeasurable (hV_m.comp_aemeasurable (hLp i hi).aemeasurable))
    (hφ2.comp_aemeasurable (Finset.aemeasurable_fun_sum (s.erase i)
      fun j hj ↦ hI_m.comp_aemeasurable (hLp j (Finset.mem_of_mem_erase hj)).aemeasurable))
    (hind_raw.symm.comp hφ1 hφ2)

private lemma eLpNorm_symm_heavy_truncation_le [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    {s : Finset ι} {p : ℝ} (hp : 2 ≤ p) (h_indep : iIndepFun X μ)
    (hLp : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal p) μ)
    (hLp_sum : (∑ i ∈ s, (eLpNorm (X i) (ENNReal.ofReal p) μ) ^ p) ^ (1 / p) ≤ 1) :
    let W : ι → Ω → ℝ := fun i ω ↦ if 1 < |X i ω| then X i ω else 0
    eLpNorm (fun ω ↦ ∑ i ∈ s, W i ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((18 / 5 : ℝ) * (p / Real.log p)) := by
  classical
  intro W
  have hp_pos : 0 < p := by linarith
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by linarith)
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp_pos]
  have hsum_rpow_le : ∑ i ∈ s, ∫⁻ ω, ENNReal.ofReal (|X i ω| ^ p) ∂μ ≤ 1 := by
    have hpow := ENNReal.rpow_le_rpow hLp_sum hp_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
      ENNReal.one_rpow] at hpow
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans hpow
    rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top (hLp i hi).aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    exact lintegral_mono fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
  let V : ι → Ω → ℝ := fun i ω ↦ if 1 < |X i ω| then |X i ω| else 0
  let I : ι → Ω → ℝ := fun i ω ↦ if 1 < |X i ω| then 1 else 0
  have hset_m : MeasurableSet {x : ℝ | 1 < |x|} := measurableSet_lt measurable_const measurable_norm
  have hW_ae : ∀ i ∈ s, AEMeasurable (W i) μ := fun i hi ↦
    (Measurable.ite hset_m measurable_id measurable_const).comp_aemeasurable (hLp i hi).aemeasurable
  have hV_ae : ∀ i ∈ s, AEMeasurable (V i) μ := fun i hi ↦
    (Measurable.ite hset_m measurable_norm measurable_const).comp_aemeasurable
      (hLp i hi).aemeasurable
  have hI_m : Measurable (fun x : ℝ ↦ if 1 < |x| then (1 : ℝ) else 0) :=
    Measurable.ite hset_m measurable_const measurable_const
  have hI_ae : ∀ i ∈ s, AEMeasurable (I i) μ :=
    fun i hi ↦ hI_m.comp_aemeasurable (hLp i hi).aemeasurable
  have hI_nn : ∀ j ω, 0 ≤ I j ω := fun j ω ↦ by dsimp only [I]; split_ifs <;> norm_num
  have hV_nn : ∀ j ω, 0 ≤ V j ω := fun j ω ↦ by dsimp only [V]; split_ifs <;> positivity
  have hI_int_sum : ∑ j ∈ s, ∫ ω, I j ω ∂μ ≤ 1 := by
    have hI_int : ∀ j ∈ s, Integrable (I j) μ := fun j hj ↦
      Integrable.of_bound (hI_ae j hj).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by dsimp only [I]; split_ifs <;> norm_num)
    refine (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ integral_nonneg (hI_nn j), ENNReal.ofReal_one]
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans hsum_rpow_le
    rw [ofReal_integral_eq_lintegral_ofReal (hI_int j hj) (Eventually.of_forall (hI_nn j))]
    refine lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_
    dsimp only [I]; split_ifs with h
    · exact Real.one_le_rpow h.le hp_pos.le
    · exact Real.rpow_nonneg (abs_nonneg _) p
  have hN_moment : ∀ i ∈ s,
      ∫⁻ ω, ENNReal.ofReal ((1 + ∑ j ∈ s.erase i, I j ω) ^ (p - 1)) ∂μ ≤
        ENNReal.ofReal (((18 / 5 : ℝ) * (p / Real.log p)) ^ p) := fun i _ ↦
    lintegral_one_add_bernoulli_rpow_le_sharp hp
      (h_indep.comp (fun _ x ↦ if 1 < |x| then 1 else 0) fun _ ↦ hI_m)
      (fun j hj ↦ hI_ae j (Finset.mem_of_mem_erase hj))
      (fun j _ ω ↦ by dsimp only [I]; split_ifs <;> simp)
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i s)
        fun j _ _ ↦ integral_nonneg (hI_nn j)).trans hI_int_sum)
  have hφ1 : Measurable (fun x : ℝ ↦ ENNReal.ofReal (x ^ p)) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const p)
  have hφ2 : Measurable (fun y : ℝ ↦ ENNReal.ofReal ((1 + y) ^ (p - 1))) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.add measurable_id).pow_const (p - 1))
  have hV_lint : ∫⁻ ω, ENNReal.ofReal ((∑ i ∈ s, V i ω) ^ p) ∂μ ≤
      ENNReal.ofReal (((18 / 5 : ℝ) * (p / Real.log p)) ^ p) := by
    have hpt : ∀ ω, ENNReal.ofReal ((∑ i ∈ s, V i ω) ^ p) ≤
        ∑ i ∈ s, ENNReal.ofReal (V i ω ^ p) *
          ENNReal.ofReal ((1 + ∑ j ∈ s.erase i, I j ω) ^ (p - 1)) := fun ω ↦ by
      have hineq := rpow_sum_le_sum_rpow_mul_one_add_card s (fun i ↦ V i ω) (p := p)
        (by linarith) fun i _ ↦ hV_nn i ω
      have hI_eq : ∀ j, (if 0 < V j ω then (1 : ℝ) else 0) = I j ω := fun j ↦ by
        by_cases h : 1 < |X j ω| <;> simp [V, I, h, lt_trans zero_lt_one]
      simp only [hI_eq] at hineq
      refine (ENNReal.ofReal_le_ofReal hineq).trans_eq ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (Real.rpow_nonneg (hV_nn i ω) p)
        (Real.rpow_nonneg
          (add_nonneg zero_le_one (Finset.sum_nonneg fun j _ ↦ hI_nn j ω)) (p - 1))]
      exact Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_mul (Real.rpow_nonneg (hV_nn i ω) p)
    calc ∫⁻ ω, ENNReal.ofReal ((∑ i ∈ s, V i ω) ^ p) ∂μ
        ≤ ∫⁻ ω, ∑ i ∈ s, ENNReal.ofReal (V i ω ^ p) *
            ENNReal.ofReal ((1 + ∑ j ∈ s.erase i, I j ω) ^ (p - 1)) ∂μ := lintegral_mono hpt
      _ = ∑ i ∈ s, (∫⁻ ω, ENNReal.ofReal (V i ω ^ p) ∂μ) *
            (∫⁻ ω, ENNReal.ofReal ((1 + ∑ j ∈ s.erase i, I j ω) ^ (p - 1)) ∂μ) := by
          rw [lintegral_finsetSum' s (f := fun i ω ↦ ENNReal.ofReal (V i ω ^ p) *
              ENNReal.ofReal ((1 + ∑ j ∈ s.erase i, I j ω) ^ (p - 1))) fun i hi ↦
            (hφ1.comp_aemeasurable (hV_ae i hi)).mul
              (hφ2.comp_aemeasurable (Finset.aemeasurable_fun_sum (s.erase i)
                fun j hj ↦ hI_ae j (Finset.mem_of_mem_erase hj)))]
          exact Finset.sum_congr rfl fun i hi ↦ indep_lintegral_heavy_term h_indep hLp i hi
      _ ≤ (∑ i ∈ s, ∫⁻ ω, ENNReal.ofReal (|X i ω| ^ p) ∂μ) *
            ENNReal.ofReal (((18 / 5 : ℝ) * (p / Real.log p)) ^ p) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun i hi ↦ mul_le_mul' ?_ (hN_moment i hi)
          refine lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_
          dsimp only [V]; split_ifs
          · exact le_rfl
          · rw [Real.zero_rpow hp_pos.ne']; exact Real.rpow_nonneg (abs_nonneg _) p
      _ ≤ ENNReal.ofReal (((18 / 5 : ℝ) * (p / Real.log p)) ^ p) := by
          calc _ ≤ 1 * ENNReal.ofReal (((18 / 5 : ℝ) * (p / Real.log p)) ^ p) := by gcongr
            _ = _ := one_mul _
  have hW_le_V : eLpNorm (fun ω ↦ ∑ i ∈ s, W i ω) (ENNReal.ofReal p) μ ≤
      eLpNorm (fun ω ↦ ∑ i ∈ s, V i ω) (ENNReal.ofReal p) μ :=
    eLpNorm_mono_real (Finset.aemeasurable_fun_sum s hW_ae).aestronglyMeasurable fun ω ↦
      (Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun i _ ↦ by dsimp only [W, V]; split_ifs <;> simp)
  refine hW_le_V.trans ?_
  rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top
      (Finset.aemeasurable_fun_sum s hV_ae).aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp_pos.le]
  have hcongr : (∫⁻ ω, ‖∑ i ∈ s, V i ω‖ₑ ^ p ∂μ) =
      ∫⁻ ω, ENNReal.ofReal ((∑ i ∈ s, V i ω) ^ p) ∂μ := lintegral_congr fun ω ↦ by
    have hnn : 0 ≤ ∑ i ∈ s, V i ω := Finset.sum_nonneg fun i _ ↦ hV_nn i ω
    rw [Real.eNorm_eq_ofReal hnn, ENNReal.ofReal_rpow_of_nonneg hnn hp_pos.le]
  rw [hcongr]
  calc (∫⁻ ω, ENNReal.ofReal ((∑ i ∈ s, V i ω) ^ p) ∂μ) ^ (1 / p)
      ≤ (ENNReal.ofReal (((18 / 5 : ℝ) * (p / Real.log p)) ^ p)) ^ (1 / p) := by gcongr
    _ = ENNReal.ofReal ((18 / 5 : ℝ) * (p / Real.log p)) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le,
          ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

/-- **Sharp-constant symmetric Rosenthal upper bound (`p ≥ 2`)**: for any finite family of
mutually independent symmetric `Lᵖ` random variables `(X i)_{i ∈ s}` on a probability space
`(Ω, μ)`,
`‖∑ i ∈ s, X i‖_p ≤ 7.35 * (p / log p) *
  max ‖∑ i ∈ s, X i‖₂ ((∑ i ∈ s, ‖X i‖_p ^ p) ^ (1 / p))`. -/
theorem eLpNorm_sum_le_rosenthal_symmetric [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    {s : Finset ι} {p : ℝ} (hp : 2 ≤ p) (h_indep : iIndepFun X μ)
    (hsym : ∀ i ∈ s, IdentDistrib (X i) (-X i) μ μ)
    (hLp : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal p) μ) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (rosenthalSymmetricConst p) *
        max (eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) 2 μ)
            ((∑ i ∈ s, (eLpNorm (X i) (ENNReal.ofReal p) μ) ^ p) ^ (1 / p)) := by
  have hp_pos : 0 < p := by linarith
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by linarith)
  have h1le_p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ p)
  have h2le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  set M : ℝ≥0∞ := max (eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) 2 μ)
    ((∑ i ∈ s, (eLpNorm (X i) (ENNReal.ofReal p) μ) ^ p) ^ (1 / p))
  have hM_lt_top : M < ⊤ :=
    max_lt (memLp_finsetSum s fun i hi ↦ (hLp i hi).mono_exponent h2le).eLpNorm_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) (ENNReal.sum_lt_top.mpr fun i hi ↦
        ENNReal.rpow_lt_top_of_nonneg hp_pos.le (hLp i hi).eLpNorm_lt_top.ne).ne)
  by_cases hM0 : M = 0
  · have h2 : eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) 2 μ = 0 :=
      le_antisymm ((le_max_left _ _).trans hM0.le) bot_le
    rw [eLpNorm_congr_ae ((eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp h2),
      eLpNorm_zero]; exact bot_le
  · set c : ℝ := M.toReal
    have hc_pos : 0 < c := ENNReal.toReal_pos hM0 hM_lt_top.ne
    have hM_eq : M = ENNReal.ofReal c := (ENNReal.ofReal_toReal hM_lt_top.ne).symm
    let X' : ι → Ω → ℝ := fun i ω ↦ c⁻¹ * X i ω
    have hX'_indep : iIndepFun X' μ :=
      h_indep.comp (fun _ x ↦ c⁻¹ * x) fun _ ↦ measurable_const.mul measurable_id
    have hX'_sym : ∀ i ∈ s, IdentDistrib (X' i) (-X' i) μ μ := fun i hi ↦ by
      have h := (hsym i hi).const_mul c⁻¹; convert h using 1; ext ω; simp [X', mul_neg]
    have hX'_Lp : ∀ i ∈ s, MemLp (X' i) (ENNReal.ofReal p) μ := fun i hi ↦ (hLp i hi).const_mul c⁻¹
    have hinv_M : ENNReal.ofReal c⁻¹ * M = 1 := by
      rw [hM_eq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le), inv_mul_cancel₀ hc_pos.ne',
        ENNReal.ofReal_one]
    have hX'_L2 : eLpNorm (fun ω ↦ ∑ i ∈ s, X' i ω) 2 μ ≤ 1 := by
      rw [show (fun ω ↦ ∑ i ∈ s, X' i ω) = c⁻¹ • fun ω ↦ ∑ i ∈ s, X i ω by
        ext ω; simp [X', Finset.mul_sum], eLpNorm_const_smul,
        Real.eNorm_eq_ofReal (inv_nonneg.mpr hc_pos.le)]
      exact (mul_le_mul_of_nonneg_left (le_max_left _ _) bot_le).trans_eq hinv_M
    have hX'_Lp_sum : (∑ i ∈ s, (eLpNorm (X' i) (ENNReal.ofReal p) μ) ^ p) ^ (1 / p) ≤ 1 := by
      have hterm : ∀ i ∈ s, (eLpNorm (X' i) (ENNReal.ofReal p) μ) ^ p =
          ENNReal.ofReal c⁻¹ ^ p * (eLpNorm (X i) (ENNReal.ofReal p) μ) ^ p := fun i _ ↦ by
        rw [show X' i = c⁻¹ • X i from rfl, eLpNorm_const_smul,
          Real.eNorm_eq_ofReal (inv_nonneg.mpr hc_pos.le), ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
      exact (mul_le_mul_of_nonneg_left (le_max_right _ _) bot_le).trans_eq hinv_M
    let U : ι → Ω → ℝ := fun i ω ↦ if |X' i ω| ≤ 1 then X' i ω else 0
    let W : ι → Ω → ℝ := fun i ω ↦ if 1 < |X' i ω| then X' i ω else 0
    have hsplit : (fun ω ↦ ∑ i ∈ s, X' i ω) =
        (fun ω ↦ ∑ i ∈ s, U i ω) + fun ω ↦ ∑ i ∈ s, W i ω := by
      ext ω; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [U, W]
      by_cases h : |X' i ω| ≤ 1 <;> [simp [h, not_lt.mpr h]; simp [h, lt_of_not_ge h]]
    have hX'_bound : eLpNorm (fun ω ↦ ∑ i ∈ s, X' i ω) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (rosenthalSymmetricConst p) := by
      calc eLpNorm (fun ω ↦ ∑ i ∈ s, X' i ω) (ENNReal.ofReal p) μ
          ≤ eLpNorm (fun ω ↦ ∑ i ∈ s, U i ω) (ENNReal.ofReal p) μ +
              eLpNorm (fun ω ↦ ∑ i ∈ s, W i ω) (ENNReal.ofReal p) μ :=
            hsplit ▸ eLpNorm_add_le h1le_p
        _ ≤ ENNReal.ofReal ((16 / 5 : ℝ) * (p / Real.log p)) +
              ENNReal.ofReal ((18 / 5 : ℝ) * (p / Real.log p)) :=
            add_le_add (eLpNorm_symm_bounded_truncation_le hp hX'_indep hX'_sym hX'_Lp hX'_L2)
              (eLpNorm_symm_heavy_truncation_le hp hX'_indep hX'_Lp hX'_Lp_sum)
        _ = ENNReal.ofReal ((34 / 5 : ℝ) * (p / Real.log p)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
        _ ≤ ENNReal.ofReal (rosenthalSymmetricConst p) := ENNReal.ofReal_le_ofReal <| by
            rw [rosenthalSymmetricConst_def]
            exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    rw [show (fun ω ↦ ∑ i ∈ s, X i ω) = c • fun ω ↦ ∑ i ∈ s, X' i ω by
        ext ω; simp [X', Finset.mul_sum, mul_inv_cancel_left₀ hc_pos.ne'],
      eLpNorm_const_smul, Real.eNorm_eq_ofReal hc_pos.le, ← hM_eq, mul_comm]
    gcongr

end SymmetricUpper

/-! ### Sharp lower bound (`p ≥ 2`), two-sided equivalence, and dual `L^q` bound (`1 ≤ q ≤ 2`) -/

section LowerAndDualLq

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private lemma identDistrib_add_sub_of_indepFun_symm [IsProbabilityMeasure μ] {A B : Ω → ℝ}
    (h_indep : A ⟂ᵢ[μ] B) (hA : AEMeasurable A μ) (hB_sym : IdentDistrib B (-B) μ μ) :
    IdentDistrib (fun ω ↦ A ω + B ω) (fun ω ↦ A ω - B ω) μ μ := by
  have hB : AEMeasurable B μ := hB_sym.aemeasurable_fst
  have hnegB : AEMeasurable (-B) μ := hB_sym.aemeasurable_snd
  have h_indep_neg : A ⟂ᵢ[μ] (-B) := h_indep.comp measurable_id measurable_neg
  have hpair : IdentDistrib (fun ω ↦ (A ω, B ω)) (fun ω ↦ (A ω, (-B) ω)) μ μ :=
    { aemeasurable_fst := hA.prodMk hB
      aemeasurable_snd := hA.prodMk hnegB
      map_eq := by
        rw [h_indep.map_prod_eq_prod_map_map hA hB,
          h_indep_neg.map_prod_eq_prod_map_map hA hnegB, hB_sym.map_eq] }
  have hadd : Measurable (fun q : ℝ × ℝ ↦ q.1 + q.2) := measurable_fst.add measurable_snd
  simpa [Function.comp_def, sub_eq_add_neg] using hpair.comp hadd

private lemma sq_rpow_half_eq_abs_rpow (x r : ℝ) : (x ^ 2) ^ (r / 2) = |x| ^ r := by
  rw [← sq_abs x, ← Real.rpow_natCast |x| 2, ← Real.rpow_mul (abs_nonneg x)]
  congr 1; push_cast; ring

private lemma add_rpow_le_rpow_add {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 1 ≤ r) :
    x ^ r + y ^ r ≤ (x + y) ^ r := by
  rcases (add_nonneg hx hy).eq_or_lt with h0 | hpos
  · simp [show x = 0 by linarith, show y = 0 by linarith, Real.zero_rpow (by linarith : r ≠ 0)]
  · have hbound : ∀ {z : ℝ}, 0 ≤ z → z ≤ x + y → (z / (x + y)) ^ r ≤ z / (x + y) := fun hz hle ↦ by
      rcases hz.eq_or_lt with rfl | hz_pos
      · simp [Real.zero_rpow (by linarith : r ≠ 0)]
      · simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hz_pos hpos)
          ((div_le_one hpos).mpr hle) hr
    have hsum : (x / (x + y)) ^ r + (y / (x + y)) ^ r ≤ 1 := by
      have : x / (x + y) + y / (x + y) = 1 := by field_simp [hpos.ne']
      linarith [hbound hx (by linarith), hbound hy (by linarith)]
    rw [Real.div_rpow hx hpos.le, Real.div_rpow hy hpos.le, ← add_div] at hsum
    exact (div_le_one (Real.rpow_pos_of_pos hpos r)).mp hsum

private lemma rpow_add_le_add_rpow {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr0 : 0 < r) (hr1 : r ≤ 1) : (x + y) ^ r ≤ x ^ r + y ^ r := by
  rcases (add_nonneg hx hy).eq_or_lt with h0 | hpos
  · simp [show x = 0 by linarith, show y = 0 by linarith, Real.zero_rpow hr0.ne']
  · have hbound : ∀ {z : ℝ}, 0 ≤ z → z ≤ x + y → z / (x + y) ≤ (z / (x + y)) ^ r := fun hz hle ↦ by
      rcases hz.eq_or_lt with rfl | hz_pos
      · simp [Real.zero_rpow hr0.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hz_pos hpos)
          ((div_le_one hpos).mpr hle) hr1
    have hsum : 1 ≤ (x / (x + y)) ^ r + (y / (x + y)) ^ r := by
      have : x / (x + y) + y / (x + y) = 1 := by field_simp [hpos.ne']
      linarith [hbound hx (by linarith), hbound hy (by linarith)]
    rw [Real.div_rpow hx hpos.le, Real.div_rpow hy hpos.le, ← add_div] at hsum
    exact (one_le_div (Real.rpow_pos_of_pos hpos r)).mp hsum

private lemma two_mul_add_rpow_le_add_sub_rpow {p : ℝ} (hp : 2 ≤ p) (a b : ℝ) :
    2 * (|a| ^ p + |b| ^ p) ≤ |a + b| ^ p + |a - b| ^ p := by
  have hconv := (convexOn_rpow (p := p / 2) (by linarith)).2
    (sq_nonneg (a + b)) (sq_nonneg (a - b)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  rw [show (1 / 2 : ℝ) * (a + b) ^ 2 + (1 / 2 : ℝ) * (a - b) ^ 2 = a ^ 2 + b ^ 2 by ring,
    sq_rpow_half_eq_abs_rpow (a + b) p, sq_rpow_half_eq_abs_rpow (a - b) p] at hconv
  have hadd : |a| ^ p + |b| ^ p ≤ (a ^ 2 + b ^ 2) ^ (p / 2) := by
    rw [← sq_rpow_half_eq_abs_rpow a p, ← sq_rpow_half_eq_abs_rpow b p]
    exact add_rpow_le_rpow_add (sq_nonneg a) (sq_nonneg b) (by linarith)
  linarith

private lemma add_sub_rpow_le_two_mul_add_rpow {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (a b : ℝ) :
    |a + b| ^ q + |a - b| ^ q ≤ 2 * (|a| ^ q + |b| ^ q) := by
  have hconc := (Real.concaveOn_rpow (p := q / 2) (by linarith) (by linarith)).2
    (sq_nonneg (a + b)) (sq_nonneg (a - b)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconc
  rw [show (1 / 2 : ℝ) * (a + b) ^ 2 + (1 / 2 : ℝ) * (a - b) ^ 2 = a ^ 2 + b ^ 2 by ring,
    sq_rpow_half_eq_abs_rpow (a + b) q, sq_rpow_half_eq_abs_rpow (a - b) q] at hconc
  have hadd : (a ^ 2 + b ^ 2) ^ (q / 2) ≤ |a| ^ q + |b| ^ q := by
    rw [← sq_rpow_half_eq_abs_rpow a q, ← sq_rpow_half_eq_abs_rpow b q]
    exact rpow_add_le_add_rpow (sq_nonneg a) (sq_nonneg b) (by linarith) (by linarith)
  linarith

private lemma integrable_abs_rpow_of_memLp {f : Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : MemLp f (ENNReal.ofReal r) μ) : Integrable (fun ω ↦ |f ω| ^ r) μ := by
  simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le] using
    hf.integrable_norm_rpow (by simp [hr]) ENNReal.ofReal_ne_top

private lemma eLpNorm_rpow_eq_ofReal_integral_abs_rpow {f : Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : MemLp f (ENNReal.ofReal r) μ) :
    (eLpNorm f (ENNReal.ofReal r) μ) ^ r = ENNReal.ofReal (∫ ω, |f ω| ^ r ∂μ) := by
  have hr0 : ENNReal.ofReal r ≠ 0 := by simp [hr]
  rw [eLpNorm_eq_eLpNorm' hr0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hr.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hr.ne', ENNReal.rpow_one,
    ofReal_integral_eq_lintegral_ofReal (integrable_abs_rpow_of_memLp hr hf)
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r)]
  refine lintegral_congr fun ω ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le]

private lemma indep_symm_pair_integral_eq [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    {s : Finset ι} {r : ℝ} (h_indep : iIndepFun X μ)
    (hsym : ∀ i ∈ s, IdentDistrib (X i) (-X i) μ μ)
    (hLr : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal r) μ) {t : Finset s} {a : s} (ha : a ∉ t) :
    ∫ ω, |(∑ j ∈ t, X j.val ω) + X a.val ω| ^ r ∂μ =
      ∫ ω, |(∑ j ∈ t, X j.val ω) - X a.val ω| ^ r ∂μ := by
  let A : Ω → ℝ := fun ω ↦ ∑ j ∈ t, X j.val ω
  have hind_pair : A ⟂ᵢ[μ] X a.val := by
    have h := (h_indep.precomp Subtype.val_injective).indepFun_finsetSum_of_notMem₀
      (fun j ↦ (hLr j.val j.property).aemeasurable) ha
    have hsum_fn : (∑ j ∈ t, fun ω ↦ X j.val ω) = A := by ext ω; simp [A]
    rwa [hsum_fn] at h
  exact ((identDistrib_add_sub_of_indepFun_symm hind_pair
    (memLp_finsetSum t fun j _ ↦ hLr j.val j.property).aemeasurable (hsym a.val a.property)).comp
    (measurable_norm.pow_const r)).integral_eq

private lemma integral_symm_sum_ineq [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    {s : Finset ι} {r σ : ℝ} (hr : 0 < r) (h_indep : iIndepFun X μ)
    (hsym : ∀ i ∈ s, IdentDistrib (X i) (-X i) μ μ)
    (hLr : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal r) μ)
    (hpt : ∀ a b : ℝ, σ * (|a + b| ^ r + |a - b| ^ r) ≤ σ * (2 * (|a| ^ r + |b| ^ r))) :
    σ * ∫ ω, |∑ i ∈ s, X i ω| ^ r ∂μ ≤ σ * ∑ i ∈ s, ∫ ω, |X i ω| ^ r ∂μ := by
  classical
  have hsub : ∀ t : Finset s,
      σ * ∫ ω, |∑ j ∈ t, X j.val ω| ^ r ∂μ ≤ σ * ∑ j ∈ t, ∫ ω, |X j.val ω| ^ r ∂μ := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [Real.zero_rpow hr.ne']
    | @insert a t ha ih =>
      let A : Ω → ℝ := fun ω ↦ ∑ j ∈ t, X j.val ω
      have hA : MemLp A (ENNReal.ofReal r) μ := memLp_finsetSum t fun j _ ↦ hLr j.val j.property
      have hB : MemLp (X a.val) (ENNReal.ofReal r) μ := hLr a.val a.property
      have heq := indep_symm_pair_integral_eq h_indep hsym hLr ha
      have hI_add : Integrable (fun ω ↦ |A ω + X a.val ω| ^ r) μ :=
        integrable_abs_rpow_of_memLp hr (hA.add hB)
      have hI_sub : Integrable (fun ω ↦ |A ω - X a.val ω| ^ r) μ :=
        integrable_abs_rpow_of_memLp hr (hA.sub hB)
      have hI_A : Integrable (fun ω ↦ |A ω| ^ r) μ := integrable_abs_rpow_of_memLp hr hA
      have hI_B : Integrable (fun ω ↦ |X a.val ω| ^ r) μ := integrable_abs_rpow_of_memLp hr hB
      have hstep :
          σ * ((∫ ω, |A ω + X a.val ω| ^ r ∂μ) + ∫ ω, |A ω - X a.val ω| ^ r ∂μ) ≤
            σ * (2 * ((∫ ω, |A ω| ^ r ∂μ) + ∫ ω, |X a.val ω| ^ r ∂μ)) := by
        rw [← integral_add hI_add hI_sub, ← integral_const_mul,
          ← integral_add hI_A hI_B, ← integral_const_mul, ← integral_const_mul]
        exact integral_mono ((hI_add.add hI_sub).const_mul σ)
          (((hI_A.add hI_B).const_mul 2).const_mul σ) fun ω ↦ hpt (A ω) (X a.val ω)
      have h2 : 2 * (σ * ∫ ω, |A ω + X a.val ω| ^ r ∂μ) ≤
          2 * (σ * (∫ ω, |A ω| ^ r ∂μ) + σ * ∫ ω, |X a.val ω| ^ r ∂μ) := by
        have hEq : ∫ ω, |A ω + X a.val ω| ^ r ∂μ = ∫ ω, |A ω - X a.val ω| ^ r ∂μ := heq
        rw [← hEq] at hstep; nlinarith
      rw [Finset.sum_insert ha,
        show (fun ω ↦ |∑ j ∈ insert a t, X j.val ω| ^ r) = fun ω ↦ |A ω + X a.val ω| ^ r by
          ext ω; rw [Finset.sum_insert ha, add_comm]]
      linarith
  have h1 := hsub Finset.univ
  have hsum : ∑ j : s, ∫ ω, |X j.val ω| ^ r ∂μ = ∑ i ∈ s, ∫ ω, |X i ω| ^ r ∂μ :=
    Finset.sum_attach s fun i ↦ ∫ ω, |X i ω| ^ r ∂μ
  have hfun : (fun ω ↦ |∑ j : s, X j.val ω| ^ r) = fun ω ↦ |∑ i ∈ s, X i ω| ^ r := by
    ext ω; exact congrArg (fun x : ℝ ↦ |x| ^ r) (Finset.sum_attach s fun i ↦ X i ω)
  rwa [hsum, hfun] at h1

/-- **Sharp lower `Lᵖ` moment bound for independent symmetric sums (`p ≥ 2`)**:
`∑ i ∈ s, ∫ |X i|^p ≤ ∫ |∑ i ∈ s, X i|^p`. -/
theorem sum_integral_abs_rpow_le_integral_sum_symmetric [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    {s : Finset ι} {p : ℝ} (hp : 2 ≤ p) (h_indep : iIndepFun X μ)
    (hsym : ∀ i ∈ s, IdentDistrib (X i) (-X i) μ μ)
    (hLp : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal p) μ) :
    ∑ i ∈ s, ∫ ω, |X i ω| ^ p ∂μ ≤ ∫ ω, |∑ i ∈ s, X i ω| ^ p ∂μ := by
  have h := integral_symm_sum_ineq (σ := -1) (by linarith) h_indep hsym hLp
    fun a b ↦ by linarith [two_mul_add_rpow_le_add_sub_rpow hp a b]
  linarith

/-- **Sharp `ℓᵖ`-sum lower bound for independent symmetric sums (`p ≥ 2`)**:
`(∑ i ∈ s, ‖X i‖_p ^ p) ^ (1 / p) ≤ ‖∑ i ∈ s, X i‖_p`. -/
theorem lp_sum_le_eLpNorm_sum_symmetric [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    {s : Finset ι} {p : ℝ} (hp : 2 ≤ p) (h_indep : iIndepFun X μ)
    (hsym : ∀ i ∈ s, IdentDistrib (X i) (-X i) μ μ)
    (hLp : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal p) μ) :
    (∑ i ∈ s, (eLpNorm (X i) (ENNReal.ofReal p) μ) ^ p) ^ (1 / p) ≤
      eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) (ENNReal.ofReal p) μ := by
  have hp_pos : 0 < p := by linarith
  have hpow_le : ∑ i ∈ s, (eLpNorm (X i) (ENNReal.ofReal p) μ) ^ p ≤
      (eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) (ENNReal.ofReal p) μ) ^ p := by
    rw [Finset.sum_congr rfl fun i hi ↦ eLpNorm_rpow_eq_ofReal_integral_abs_rpow hp_pos (hLp i hi),
      ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p,
      eLpNorm_rpow_eq_ofReal_integral_abs_rpow hp_pos (memLp_finsetSum s hLp)]
    exact ENNReal.ofReal_le_ofReal
      (sum_integral_abs_rpow_le_integral_sum_symmetric hp h_indep hsym hLp)
  calc (∑ i ∈ s, (eLpNorm (X i) (ENNReal.ofReal p) μ) ^ p) ^ (1 / p)
      ≤ ((eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) (ENNReal.ofReal p) μ) ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hpow_le (by positivity)
    _ = eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) (ENNReal.ofReal p) μ := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

/-- **Sharp constant-`1` lower Rosenthal bound for independent symmetric sums (`p ≥ 2`)**:
`max ‖∑ i ∈ s, X i‖₂ ((∑ i ∈ s, ‖X i‖_p ^ p) ^ (1 / p)) ≤ ‖∑ i ∈ s, X i‖_p`. -/
theorem max_eLpNorm_two_lp_le_eLpNorm_sum_symmetric [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    {s : Finset ι} {p : ℝ} (hp : 2 ≤ p) (h_indep : iIndepFun X μ)
    (hsym : ∀ i ∈ s, IdentDistrib (X i) (-X i) μ μ)
    (hLp : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal p) μ) :
    max (eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) 2 μ)
        ((∑ i ∈ s, (eLpNorm (X i) (ENNReal.ofReal p) μ) ^ p) ^ (1 / p)) ≤
      eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) (ENNReal.ofReal p) μ :=
  max_le (eLpNorm_le_eLpNorm_of_exponent_le (by simpa using ENNReal.ofReal_le_ofReal hp))
    (lp_sum_le_eLpNorm_sum_symmetric hp h_indep hsym hLp)

/-- **Two-sided sharp symmetric Rosenthal norm equivalence (`p ≥ 2`)**: for any finite family of
mutually independent symmetric `Lᵖ` random variables on a probability space `(Ω, μ)`,
`M ≤ ‖∑ i ∈ s, X i‖_p ≤ 7.35 * (p / log p) * M`, where
`M = max ‖∑ i ∈ s, X i‖₂ ((∑ i ∈ s, ‖X i‖_p ^ p) ^ (1 / p))`. -/
theorem eLpNorm_sum_two_sided_rosenthal_symmetric [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    {s : Finset ι} {p : ℝ} (hp : 2 ≤ p) (h_indep : iIndepFun X μ)
    (hsym : ∀ i ∈ s, IdentDistrib (X i) (-X i) μ μ)
    (hLp : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal p) μ) :
    max (eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) 2 μ)
        ((∑ i ∈ s, (eLpNorm (X i) (ENNReal.ofReal p) μ) ^ p) ^ (1 / p)) ≤
      eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) (ENNReal.ofReal p) μ ∧
    eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (rosenthalSymmetricConst p) *
        max (eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) 2 μ)
            ((∑ i ∈ s, (eLpNorm (X i) (ENNReal.ofReal p) μ) ^ p) ^ (1 / p)) :=
  ⟨max_eLpNorm_two_lp_le_eLpNorm_sum_symmetric hp h_indep hsym hLp,
    eLpNorm_sum_le_rosenthal_symmetric hp h_indep hsym hLp⟩

/-- **Sharp constant-`1` symmetric `L^q` moment upper bound (`1 ≤ q ≤ 2`)**: for mutually
independent symmetric `L^q` random variables `(X i)_{i ∈ s}` on a probability space `(Ω, μ)`,
`∫ |∑ i ∈ s, X i|^q ≤ ∑ i ∈ s, ∫ |X i|^q`. -/
theorem integral_abs_sum_rpow_le_sum_symmetric [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    {s : Finset ι} {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (h_indep : iIndepFun X μ)
    (hsym : ∀ i ∈ s, IdentDistrib (X i) (-X i) μ μ)
    (hLq : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal q) μ) :
    ∫ ω, |∑ i ∈ s, X i ω| ^ q ∂μ ≤ ∑ i ∈ s, ∫ ω, |X i ω| ^ q ∂μ := by
  simpa using integral_symm_sum_ineq (σ := 1) (by linarith) h_indep hsym hLq
    fun a b ↦ by simpa using add_sub_rpow_le_two_mul_add_rpow hq1 hq2 a b

/-- **Sharp constant-`1` symmetric `L^q` norm upper bound (`1 ≤ q ≤ 2`)**: for mutually
independent symmetric `L^q` random variables `(X i)_{i ∈ s}` on a probability space `(Ω, μ)`,
`‖∑ i ∈ s, X i‖_q ≤ (∑ i ∈ s, ‖X i‖_q ^ q) ^ (1 / q)`. -/
theorem eLpNorm_sum_le_lp_symmetric_of_le_two [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    {s : Finset ι} {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (h_indep : iIndepFun X μ)
    (hsym : ∀ i ∈ s, IdentDistrib (X i) (-X i) μ μ)
    (hLq : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal q) μ) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) (ENNReal.ofReal q) μ ≤
      (∑ i ∈ s, (eLpNorm (X i) (ENNReal.ofReal q) μ) ^ q) ^ (1 / q) := by
  have hq_pos : 0 < q := by linarith
  have hpow_le : (eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) (ENNReal.ofReal q) μ) ^ q ≤
      ∑ i ∈ s, (eLpNorm (X i) (ENNReal.ofReal q) μ) ^ q := by
    rw [eLpNorm_rpow_eq_ofReal_integral_abs_rpow hq_pos (memLp_finsetSum s hLq),
      Finset.sum_congr rfl fun i hi ↦ eLpNorm_rpow_eq_ofReal_integral_abs_rpow hq_pos (hLq i hi),
      ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q]
    exact ENNReal.ofReal_le_ofReal
      (integral_abs_sum_rpow_le_sum_symmetric hq1 hq2 h_indep hsym hLq)
  calc eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) (ENNReal.ofReal q) μ
      = ((eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) (ENNReal.ofReal q) μ) ^ q) ^ (1 / q) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
    _ ≤ (∑ i ∈ s, (eLpNorm (X i) (ENNReal.ofReal q) μ) ^ q) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hpow_le (by positivity)

end LowerAndDualLq

/-! ### Rosenthal's orthogonal projection `Lᵖ`-boundedness theorem -/

section OrthogonalProjection

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Bessel `L²` contraction for orthogonal projections onto independent symmetric variables**:
if `(f i)_{i ∈ s}` are mutually independent symmetric `L²(μ)` variables with strictly positive
second moments, then `‖orthogProjFinset f s μ g‖₂ ≤ ‖g‖₂` for every `g ∈ L²(μ)`. -/
theorem eLpNorm_two_orthogProj_indep_symm_le [IsProbabilityMeasure μ] {f : ι → Ω → ℝ}
    {s : Finset ι} {g : Ω → ℝ} (h_indep : iIndepFun f μ)
    (hsym : ∀ i ∈ s, IdentDistrib (f i) (-f i) μ μ) (hfL2 : ∀ i ∈ s, MemLp (f i) 2 μ)
    (hpos : ∀ i ∈ s, 0 < ∫ ω, (f i ω) ^ 2 ∂μ) (hg : MemLp g 2 μ) :
    eLpNorm (orthogProjFinset f s μ g) 2 μ ≤ eLpNorm g 2 μ := by
  let c : ι → ℝ := fun i ↦ (∫ x, f i x * g x ∂μ) / (∫ x, (f i x) ^ 2 ∂μ)
  let X : ι → Ω → ℝ := fun i ω ↦ c i * f i ω
  have hP_eq : orthogProjFinset f s μ g = fun ω ↦ ∑ i ∈ s, X i ω := by
    ext ω; simp [orthogProjFinset_def, X, c]
  have hX_indep : iIndepFun X μ :=
    h_indep.comp (fun i x ↦ c i * x) fun _ ↦ measurable_const.mul measurable_id
  have hX_mean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0 := fun i hi ↦ by
    dsimp only [X]
    rw [integral_const_mul, integral_eq_zero_of_identDistrib_neg (hsym i hi), mul_zero]
  have hX_L2 : ∀ i ∈ s, MemLp (X i) 2 μ := fun i hi ↦ (hfL2 i hi).const_mul (c i)
  have hP_L2 : MemLp (orthogProjFinset f s μ g) 2 μ := hP_eq ▸ memLp_finsetSum s hX_L2
  have hP_sq : ∫ ω, (orthogProjFinset f s μ g ω) ^ 2 ∂μ =
      ∑ i ∈ s, c i ^ 2 * ∫ ω, (f i ω) ^ 2 ∂μ := by
    have hsq := congrArg (fun x : ℝ≥0∞ ↦ x ^ (2 : ℝ)) (hX_indep.eLpNorm_sum_two_eq hX_mean hX_L2)
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
      ← hP_eq, eLpNorm_sq_eq_ofReal_integral_sq hP_L2] at hsq
    have hsum : ∑ i ∈ s, (eLpNorm (X i) 2 μ) ^ (2 : ℝ) =
        ENNReal.ofReal (∑ i ∈ s, c i ^ 2 * ∫ ω, (f i ω) ^ 2 ∂μ) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [eLpNorm_sq_eq_ofReal_integral_sq (hX_L2 i hi)]
      congr 1; rw [show (fun ω ↦ X i ω ^ 2) = fun ω ↦ c i ^ 2 * f i ω ^ 2 by ext ω; dsimp [X]; ring,
        integral_const_mul]
    rw [hsum] at hsq
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))).mp hsq
  have hPg : ∫ ω, orthogProjFinset f s μ g ω * g ω ∂μ =
      ∫ ω, (orthogProjFinset f s μ g ω) ^ 2 ∂μ := by
    rw [hP_sq, hP_eq]
    have hrew : (fun ω ↦ (∑ i ∈ s, X i ω) * g ω) = fun ω ↦ ∑ i ∈ s, c i * (f i ω * g ω) := by
      ext ω; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp [X]; ring
    have hint_term : ∀ i ∈ s, Integrable (fun ω ↦ c i * (f i ω * g ω)) μ := fun i hi ↦
      ((hfL2 i hi).integrable_mul hg).const_mul (c i)
    rw [hrew, integral_finsetSum s hint_term]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [integral_const_mul]
    have hcm : c i * ∫ x, (f i x) ^ 2 ∂μ = ∫ x, f i x * g x ∂μ :=
      div_mul_cancel₀ _ (hpos i hi).ne'
    rw [← hcm]; ring
  have hle_int : ∫ ω, (orthogProjFinset f s μ g ω) ^ 2 ∂μ ≤ ∫ ω, g ω ^ 2 ∂μ := by
    have hnn : 0 ≤ ∫ ω, (g ω - orthogProjFinset f s μ g ω) ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hPg_int : Integrable (fun ω ↦ 2 * (orthogProjFinset f s μ g ω * g ω)) μ :=
      (hP_L2.integrable_mul hg).const_mul 2
    have h1_int : Integrable (fun ω ↦ g ω ^ 2 - 2 * (orthogProjFinset f s μ g ω * g ω)) μ :=
      hg.integrable_sq.sub hPg_int
    have hexp : ∫ ω, (g ω - orthogProjFinset f s μ g ω) ^ 2 ∂μ =
        (∫ ω, g ω ^ 2 ∂μ) - 2 * (∫ ω, orthogProjFinset f s μ g ω * g ω ∂μ) +
          ∫ ω, (orthogProjFinset f s μ g ω) ^ 2 ∂μ := by
      rw [show (fun ω ↦ (g ω - orthogProjFinset f s μ g ω) ^ 2) =
          fun ω ↦ (g ω ^ 2 - 2 * (orthogProjFinset f s μ g ω * g ω)) +
            (orthogProjFinset f s μ g ω) ^ 2 by ext ω; ring,
        integral_add h1_int hP_L2.integrable_sq, integral_sub hg.integrable_sq hPg_int,
        integral_const_mul]
    linarith
  have hpow : (eLpNorm (orthogProjFinset f s μ g) 2 μ) ^ (2 : ℝ) ≤ (eLpNorm g 2 μ) ^ (2 : ℝ) := by
    rw [eLpNorm_sq_eq_ofReal_integral_sq hP_L2, eLpNorm_sq_eq_ofReal_integral_sq hg]
    exact ENNReal.ofReal_le_ofReal hle_int
  calc eLpNorm (orthogProjFinset f s μ g) 2 μ
      = ((eLpNorm (orthogProjFinset f s μ g) 2 μ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_mul]; norm_num
    _ ≤ ((eLpNorm g 2 μ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hpow (by norm_num)
    _ = eLpNorm g 2 μ := by rw [← ENNReal.rpow_mul]; norm_num

private lemma memLp_of_threeValued [IsProbabilityMeasure μ] {f : ι → Ω → ℝ} {s : Finset ι}
    (hsym : ∀ i ∈ s, IdentDistrib (f i) (-f i) μ μ)
    (hval : ∀ i ∈ s, ∀ ω, f i ω = -1 ∨ f i ω = 0 ∨ f i ω = 1) (r : ℝ≥0∞) {i : ι} (hi : i ∈ s) :
    MemLp (f i) r μ :=
  MemLp.of_bound (hsym i hi).aemeasurable_fst.aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by rcases hval i hi ω with h | h | h <;> simp [h])

private lemma dual_lp_coeff_sum_le [IsProbabilityMeasure μ] {f : ι → Ω → ℝ}
    {s : Finset ι} {p : ℝ} {g : Ω → ℝ} (hp : 2 ≤ p) (h_indep : iIndepFun f μ)
    (hsym : ∀ i ∈ s, IdentDistrib (f i) (-f i) μ μ)
    (hval : ∀ i ∈ s, ∀ ω, f i ω = -1 ∨ f i ω = 0 ∨ f i ω = 1)
    (hpos : ∀ i ∈ s, 0 < ∫ ω, (f i ω) ^ 2 ∂μ) (hg : MemLp g (ENNReal.ofReal p) μ) :
    let c : ι → ℝ := fun i ↦ (∫ x, f i x * g x ∂μ) / (∫ x, (f i x) ^ 2 ∂μ)
    (∑ i ∈ s, |c i| ^ p * ∫ ω, (f i ω) ^ 2 ∂μ) ^ (1 / p) ≤ (∫ ω, |g ω| ^ p ∂μ) ^ (1 / p) := by
  intro c
  have hp_pos : 0 < p := by linarith
  have h2le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  set q : ℝ := p / (p - 1)
  have hq1 : 1 < q := by dsimp only [q]; rw [one_lt_div (by linarith : 0 < p - 1)]; linarith
  have hq2 : q ≤ 2 := by dsimp only [q]; rw [div_le_iff₀ (by linarith : 0 < p - 1)]; linarith
  have hq_pos : 0 < q := by linarith
  have hconj : q.HolderConjugate p := Real.holderConjugate_iff.mpr ⟨hq1, by
    dsimp only [q]; field_simp [show p - 1 ≠ 0 by linarith, hp_pos.ne']; ring⟩
  set S : ℝ := ∑ i ∈ s, |c i| ^ p * ∫ ω, (f i ω) ^ 2 ∂μ
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i hi ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (hpos i hi).le
  rcases hS_nn.eq_or_lt with hS0 | hS_pos
  · rw [← hS0, Real.zero_rpow (by positivity)]
    exact Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _
  · let a : ι → ℝ := fun i ↦ if 0 ≤ c i then |c i| ^ (p - 1) else -(|c i| ^ (p - 1))
    have hca : ∀ i, c i * a i = |c i| ^ p := fun i ↦ by
      dsimp only [a]; split_ifs with h
      · rw [abs_of_nonneg h]
        rcases h.eq_or_lt with h0 | _
        · simp [← h0, Real.zero_rpow hp_pos.ne']
        · rw [← Real.rpow_one_add' h (by linarith)]; ring_nf
      · rw [mul_neg, ← neg_mul, abs_of_neg (lt_of_not_ge h),
          ← Real.rpow_one_add' (by linarith [lt_of_not_ge h]) (by linarith)]; ring_nf
    have ha_pow : ∀ i, |a i| ^ q = |c i| ^ p := fun i ↦ by
      have habs_a : |a i| = |c i| ^ (p - 1) := by
        dsimp only [a]; split_ifs <;> simp [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) (p - 1))]
      rw [habs_a, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; dsimp only [q]; field_simp [show p - 1 ≠ 0 by linarith]
    let Y : ι → Ω → ℝ := fun i ω ↦ a i * f i ω
    have hY_indep : iIndepFun Y μ :=
      h_indep.comp (fun i x ↦ a i * x) fun _ ↦ measurable_const.mul measurable_id
    have hY_Lq : ∀ i ∈ s, MemLp (Y i) (ENNReal.ofReal q) μ :=
      fun i hi ↦ (memLp_of_threeValued hsym hval (ENNReal.ofReal q) hi).const_mul (a i)
    let h : Ω → ℝ := fun ω ↦ ∑ i ∈ s, Y i ω
    have hint_term : ∀ i ∈ s, Integrable (fun ω ↦ a i * (f i ω * g ω)) μ := fun i hi ↦
      ((memLp_of_threeValued hsym hval 2 hi).integrable_mul (hg.mono_exponent h2le)).const_mul (a i)
    have hrew : (fun ω ↦ h ω * g ω) = fun ω ↦ ∑ i ∈ s, a i * (f i ω * g ω) := by
      ext ω; dsimp only [h, Y]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hhg_int : Integrable (fun ω ↦ h ω * g ω) μ := hrew ▸ integrable_finsetSum s hint_term
    have hS_int : S = ∫ ω, h ω * g ω ∂μ := by
      rw [hrew, integral_finsetSum s hint_term]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [integral_const_mul, ← div_mul_cancel₀ (∫ x, f i x * g x ∂μ) (hpos i hi).ne',
        ← mul_assoc, mul_comm (a i) (c i), hca i]
    have hh_q_le : ∫ ω, |h ω| ^ q ∂μ ≤ S :=
      (integral_abs_sum_rpow_le_sum_symmetric hq1.le hq2 hY_indep
        (fun i hi ↦ identDistrib_neg_const_mul (a i) (hsym i hi)) hY_Lq).trans_eq
        (Finset.sum_congr rfl fun i hi ↦ by
          rw [show (fun ω ↦ |Y i ω| ^ q) = fun ω ↦ |c i| ^ p * (f i ω) ^ 2 by
              ext ω; dsimp only [Y]
              rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ha_pow i]
              rcases hval i hi ω with h | h | h <;> simp [h, Real.zero_rpow hq_pos.ne'],
            integral_const_mul])
    have hholder : S ≤ S ^ (1 / q) * (∫ ω, |g ω| ^ p ∂μ) ^ (1 / p) := by
      calc S = ∫ ω, h ω * g ω ∂μ := hS_int
        _ ≤ ∫ ω, ‖h ω‖ * ‖g ω‖ ∂μ :=
            integral_mono hhg_int (hhg_int.norm.congr (Eventually.of_forall fun ω ↦ by simp))
              fun ω ↦ by rw [Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul]; exact le_abs_self _
        _ ≤ (∫ ω, |h ω| ^ q ∂μ) ^ (1 / q) * (∫ ω, |g ω| ^ p ∂μ) ^ (1 / p) := by
            simpa only [Real.norm_eq_abs] using
              integral_mul_norm_le_Lp_mul_Lq hconj (memLp_finsetSum s hY_Lq) hg
        _ ≤ S ^ (1 / q) * (∫ ω, |g ω| ^ p ∂μ) ^ (1 / p) := by gcongr
    have hdiv := (div_le_iff₀' (Real.rpow_pos_of_pos hS_pos (1 / q))).mpr hholder
    have hexp_eq : S / S ^ (1 / q) = S ^ (1 / p) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hS_pos.le,
        ← Real.rpow_one_add' hS_pos.le (by linarith [(div_lt_one hq_pos).mpr hq1])]
      congr 1; dsimp only [q]; field_simp [show p - 1 ≠ 0 by linarith, hp_pos.ne']; ring
    rwa [hexp_eq] at hdiv

/-- **Rosenthal's orthogonal projection `Lᵖ`-boundedness theorem (`p ≥ 2`)**: if `(f i)_{i ∈ s}`
are mutually independent symmetric `{-1, 0, 1}`-valued random variables on a probability space
`(Ω, μ)` with strictly positive second moments `∫ (f i) ^ 2 > 0`, then for every `g ∈ Lᵖ(μ)`,
`‖orthogProjFinset f s μ g‖_p ≤ 7.35 * (p / log p) * ‖g‖_p`. -/
theorem eLpNorm_orthogProj_indep_threeValued_le [IsProbabilityMeasure μ] {f : ι → Ω → ℝ}
    {s : Finset ι} {p : ℝ} {g : Ω → ℝ} (hp : 2 ≤ p) (h_indep : iIndepFun f μ)
    (hsym : ∀ i ∈ s, IdentDistrib (f i) (-f i) μ μ)
    (hval : ∀ i ∈ s, ∀ ω, f i ω = -1 ∨ f i ω = 0 ∨ f i ω = 1)
    (hpos : ∀ i ∈ s, 0 < ∫ ω, (f i ω) ^ 2 ∂μ) (hg : MemLp g (ENNReal.ofReal p) μ) :
    eLpNorm (orthogProjFinset f s μ g) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (rosenthalSymmetricConst p) * eLpNorm g (ENNReal.ofReal p) μ := by
  have hp_pos : 0 < p := by linarith
  have h2le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  let c : ι → ℝ := fun i ↦ (∫ x, f i x * g x ∂μ) / (∫ x, (f i x) ^ 2 ∂μ)
  let X : ι → Ω → ℝ := fun i ω ↦ c i * f i ω
  have hP_eq : orthogProjFinset f s μ g = fun ω ↦ ∑ i ∈ s, X i ω := by
    ext ω; simp [orthogProjFinset_def, X, c]
  have hX_indep : iIndepFun X μ :=
    h_indep.comp (fun i x ↦ c i * x) fun _ ↦ measurable_const.mul measurable_id
  have hX_Lp : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal p) μ :=
    fun i hi ↦ (memLp_of_threeValued hsym hval (ENNReal.ofReal p) hi).const_mul (c i)
  have hL2_bound : eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) 2 μ ≤ eLpNorm g (ENNReal.ofReal p) μ := by
    rw [← hP_eq]
    exact (eLpNorm_two_orthogProj_indep_symm_le h_indep hsym
      (fun i hi ↦ memLp_of_threeValued hsym hval 2 hi) hpos
      (hg.mono_exponent h2le)).trans (eLpNorm_le_eLpNorm_of_exponent_le h2le)
  have hLp_bound :
      (∑ i ∈ s, (eLpNorm (X i) (ENNReal.ofReal p) μ) ^ p) ^ (1 / p) ≤
        eLpNorm g (ENNReal.ofReal p) μ := by
    have hsum_eq : ∑ i ∈ s, (eLpNorm (X i) (ENNReal.ofReal p) μ) ^ p =
        ENNReal.ofReal (∑ i ∈ s, |c i| ^ p * ∫ ω, (f i ω) ^ 2 ∂μ) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i hi ↦
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (hpos i hi).le]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [eLpNorm_rpow_eq_ofReal_integral_abs_rpow hp_pos (hX_Lp i hi)]
      congr 1
      rw [show (fun ω ↦ |X i ω| ^ p) = fun ω ↦ |c i| ^ p * (f i ω) ^ 2 by
          ext ω; dsimp only [X]
          rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
          rcases hval i hi ω with h | h | h <;> simp [h, Real.zero_rpow hp_pos.ne'],
        integral_const_mul]
    have hg_eq : eLpNorm g (ENNReal.ofReal p) μ =
        ENNReal.ofReal ((∫ ω, |g ω| ^ p ∂μ) ^ (1 / p)) := by
      calc eLpNorm g (ENNReal.ofReal p) μ
          = ((eLpNorm g (ENNReal.ofReal p) μ) ^ p) ^ (1 / p) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
        _ = ENNReal.ofReal ((∫ ω, |g ω| ^ p ∂μ) ^ (1 / p)) := by
            rw [eLpNorm_rpow_eq_ofReal_integral_abs_rpow hp_pos hg,
              ENNReal.ofReal_rpow_of_nonneg
                (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (by positivity)]
    rw [hsum_eq, ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun i hi ↦
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (hpos i hi).le) (by positivity), hg_eq]
    exact ENNReal.ofReal_le_ofReal (dual_lp_coeff_sum_le hp h_indep hsym hval hpos hg)
  rw [hP_eq]
  exact (eLpNorm_sum_le_rosenthal_symmetric hp hX_indep
      (fun i hi ↦ identDistrib_neg_const_mul (c i) (hsym i hi)) hX_Lp).trans
    (mul_le_mul_of_nonneg_left (max_le hL2_bound hLp_bound) bot_le)

end OrthogonalProjection

/-! ### Concrete finite-space non-vacuity witness -/

section Witness

/-- **Concrete finite-space non-vacuity witness** on `Fin 2 → Bool` equipped with the uniform
product probability measure: the two independent symmetric Rademacher coordinate variables
`f i ω = if ω i then 1 else -1` (`i : Fin 2`) are `{-1, 0, 1}`-valued with unit second moments and
satisfy for every `p ≥ 2` and `1 ≤ q ≤ 2` the two-sided sharp symmetric Rosenthal equivalence, the
symmetric `L^q` upper bound, and the nontrivial orthogonal projection `Lᵖ` bound on
`g ω = f 0 ω + 2 * f 1 ω + f 0 ω * f 1 ω` (for which `orthogProjFinset f univ μ g ≠ g` and
`0 < ‖orthogProjFinset f univ μ g‖_p`). -/
theorem exists_nontrivial_rosenthal_symmetric_witness :
    ∃ (μ : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure μ)
      (f : Fin 2 → (Fin 2 → Bool) → ℝ) (g : (Fin 2 → Bool) → ℝ),
      iIndepFun f μ ∧
      (∀ i, IdentDistrib (f i) (-f i) μ μ) ∧
      (∀ i ω, f i ω = -1 ∨ f i ω = 0 ∨ f i ω = 1) ∧
      (∀ i, 0 < ∫ ω, (f i ω) ^ 2 ∂μ) ∧
      orthogProjFinset f Finset.univ μ g ≠ g ∧
      (∀ q : ℝ, 1 ≤ q → q ≤ 2 →
        eLpNorm (fun ω ↦ ∑ i, f i ω) (ENNReal.ofReal q) μ ≤
          (∑ i, (eLpNorm (f i) (ENNReal.ofReal q) μ) ^ q) ^ (1 / q)) ∧
      (∀ p : ℝ, 2 ≤ p →
        0 < eLpNorm (fun ω ↦ ∑ i, f i ω) (ENNReal.ofReal p) μ ∧
        0 < eLpNorm (orthogProjFinset f Finset.univ μ g) (ENNReal.ofReal p) μ ∧
        max (eLpNorm (fun ω ↦ ∑ i, f i ω) 2 μ)
            ((∑ i, (eLpNorm (f i) (ENNReal.ofReal p) μ) ^ p) ^ (1 / p)) ≤
          eLpNorm (fun ω ↦ ∑ i, f i ω) (ENNReal.ofReal p) μ ∧
        eLpNorm (fun ω ↦ ∑ i, f i ω) (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal (rosenthalSymmetricConst p) *
            max (eLpNorm (fun ω ↦ ∑ i, f i ω) 2 μ)
                ((∑ i, (eLpNorm (f i) (ENNReal.ofReal p) μ) ^ p) ^ (1 / p)) ∧
        eLpNorm (orthogProjFinset f Finset.univ μ g) (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal (rosenthalSymmetricConst p) * eLpNorm g (ENNReal.ofReal p) μ) := by
  let ν : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.add_halves 1⟩
  let μ : Measure (Fin 2 → Bool) := Measure.pi (fun _ : Fin 2 ↦ ν)
  let σ : Bool → ℝ := fun b ↦ if b then 1 else -1
  let f : Fin 2 → (Fin 2 → Bool) → ℝ := fun i ω ↦ σ (ω i)
  let g : (Fin 2 → Bool) → ℝ := fun ω ↦ f 0 ω + 2 * f 1 ω + f 0 ω * f 1 ω
  have hσ_m : Measurable σ := measurable_of_finite σ
  have hf_indep : iIndepFun f μ :=
    (iIndepFun_pi fun _ ↦ aemeasurable_id).comp (fun _ ↦ σ) (fun _ ↦ hσ_m)
  have hf_m : ∀ i : Fin 2, Measurable (f i) := fun i ↦ hσ_m.comp (measurable_pi_apply i)
  have hν_not : ν.map Bool.not = ν := by
    classical
    ext s hs; rw [Measure.map_apply (measurable_of_finite _) hs]
    simp only [ν, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (measurable_of_finite _ hs)]
    rw [Set.indicator_apply, Set.indicator_apply, Set.indicator_apply, Set.indicator_apply,
      add_comm]; rfl
  have hf_sym : ∀ i : Fin 2, IdentDistrib (f i) (-f i) μ μ := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ ν) i
    refine ⟨(hf_m i).aemeasurable, (hf_m i).neg.aemeasurable, ?_⟩
    have hneg_σ : (-σ) = σ ∘ Bool.not := by ext b; cases b <;> simp [σ]
    change μ.map (σ ∘ Function.eval i) = μ.map ((-σ) ∘ Function.eval i)
    rw [← Measure.map_map hσ_m (measurable_pi_apply i),
      ← Measure.map_map hσ_m.neg (measurable_pi_apply i), hmp.map_eq, hneg_σ,
      ← Measure.map_map hσ_m (measurable_of_finite _), hν_not]
  have hf_val : ∀ i ω, f i ω = -1 ∨ f i ω = 0 ∨ f i ω = 1 := fun i ω ↦ by
    dsimp only [f, σ]; cases ω i <;> simp
  have hf_sq : ∀ i ω, (f i ω) ^ 2 = 1 := fun i ω ↦ by dsimp only [f, σ]; cases ω i <;> norm_num
  have hf_int_sq : ∀ i : Fin 2, ∫ ω, (f i ω) ^ 2 ∂μ = 1 := fun i ↦ by simp [hf_sq i]
  have hf_mean : ∀ i : Fin 2, ∫ ω, f i ω ∂μ = 0 :=
    fun i ↦ integral_eq_zero_of_identDistrib_neg (hf_sym i)
  have hf_Lp : ∀ (r : ℝ≥0∞) (i : Fin 2), MemLp (f i) r μ := fun r i ↦
    MemLp.of_bound (hf_m i).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by dsimp only [f, σ]; cases ω i <;> simp)
  have hf01_int : Integrable (fun ω ↦ f 0 ω * f 1 ω) μ := (hf_Lp 2 0).integrable_mul (hf_Lp 2 1)
  have hprod_int : ∫ ω, f 0 ω * f 1 ω ∂μ = 0 := by
    rw [(hf_indep.indepFun (by decide : (0 : Fin 2) ≠ 1)).integral_fun_mul_eq_mul_integral
      (hf_m 0).aestronglyMeasurable (hf_m 1).aestronglyMeasurable, hf_mean 0, zero_mul]
  have hfg : ∫ ω, f 0 ω * g ω ∂μ = 1 ∧ ∫ ω, f 1 ω * g ω ∂μ = 2 := by
    have h0 : Integrable (fun ω ↦ (f 0 ω) ^ 2 + 2 * (f 0 ω * f 1 ω)) μ :=
      (hf_Lp 2 0).integrable_sq.add (hf01_int.const_mul 2)
    have h1 : Integrable (fun ω ↦ f 0 ω * f 1 ω + 2 * (f 1 ω) ^ 2) μ :=
      hf01_int.add ((hf_Lp 2 1).integrable_sq.const_mul 2)
    refine ⟨?_, ?_⟩
    · rw [show (fun ω ↦ f 0 ω * g ω) = fun ω ↦ ((f 0 ω) ^ 2 + 2 * (f 0 ω * f 1 ω)) + f 1 ω by
          ext ω; dsimp only [g, f, σ]; cases ω 0 <;> cases ω 1 <;> norm_num,
        integral_add h0 ((hf_Lp 2 1).integrable one_le_two),
        integral_add (hf_Lp 2 0).integrable_sq (hf01_int.const_mul 2),
        integral_const_mul, hf_int_sq 0, hprod_int, hf_mean 1]; ring
    · rw [show (fun ω ↦ f 1 ω * g ω) = fun ω ↦ (f 0 ω * f 1 ω + 2 * (f 1 ω) ^ 2) + f 0 ω by
          ext ω; dsimp only [g, f, σ]; cases ω 0 <;> cases ω 1 <;> norm_num,
        integral_add h1 ((hf_Lp 2 0).integrable one_le_two),
        integral_add hf01_int ((hf_Lp 2 1).integrable_sq.const_mul 2),
        integral_const_mul, hf_int_sq 1, hprod_int, hf_mean 0]; ring
  have hPg_eq : ∀ ω, orthogProjFinset f Finset.univ μ g ω = f 0 ω + 2 * f 1 ω := fun ω ↦ by
    rw [orthogProjFinset_def, Fin.sum_univ_two, hfg.1, hfg.2, hf_int_sq 0, hf_int_sq 1]; ring
  have hPg_ne : orthogProjFinset f Finset.univ μ g ≠ g := fun h ↦ by
    have h0 := congrFun h (fun _ ↦ true)
    rw [hPg_eq] at h0; dsimp only [g, f, σ] at h0; norm_num at h0
  have hg_Lp : ∀ r : ℝ≥0∞, MemLp g r μ := fun r ↦
    ((hf_Lp r 0).add ((hf_Lp r 1).const_mul 2)).add
      (MemLp.of_bound ((hf_m 0).mul (hf_m 1)).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by dsimp only [f, σ]; cases ω 0 <;> cases ω 1 <;> norm_num))
  refine ⟨μ, inferInstance, f, g, hf_indep, hf_sym, hf_val, fun i ↦ by rw [hf_int_sq i]; norm_num,
    hPg_ne, fun q hq1 hq2 ↦ eLpNorm_sum_le_lp_symmetric_of_le_two hq1 hq2 hf_indep
      (fun i _ ↦ hf_sym i) (fun i _ ↦ hf_Lp (ENNReal.ofReal q) i), fun p hp ↦ ?_⟩
  have h2le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hf_eLp2 : ∀ i : Fin 2, eLpNorm (f i) 2 μ = 1 := fun i ↦ by
    have hsq := eLpNorm_sq_eq_ofReal_integral_sq (hf_Lp 2 i)
    rw [hf_int_sq i, ENNReal.ofReal_one] at hsq
    calc eLpNorm (f i) 2 μ = ((eLpNorm (f i) 2 μ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_mul]; norm_num
      _ = 1 := by rw [hsq, ENNReal.one_rpow]
  have hsum_pos : 0 < eLpNorm (fun ω ↦ ∑ i, f i ω) (ENNReal.ofReal p) μ := by
    refine lt_of_lt_of_le ?_ (eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) h2le)
    rw [hf_indep.eLpNorm_sum_two_eq (s := Finset.univ) (fun i _ ↦ hf_mean i) (fun i _ ↦ hf_Lp 2 i)]
    simp only [hf_eLp2, ENNReal.one_rpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_ofNat]
    exact ENNReal.rpow_pos (by norm_num) (by norm_num)
  have hPg_pos : 0 < eLpNorm (orthogProjFinset f Finset.univ μ g) (ENNReal.ofReal p) μ := by
    refine lt_of_lt_of_le ?_ (eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) h2le)
    have hP_sq : ∫ ω, (orthogProjFinset f Finset.univ μ g ω) ^ 2 ∂μ = 5 := by
      have h1 : Integrable (fun ω ↦ (f 0 ω) ^ 2 + 4 * (f 0 ω * f 1 ω)) μ :=
        (hf_Lp 2 0).integrable_sq.add (hf01_int.const_mul 4)
      rw [show (fun ω ↦ (orthogProjFinset f Finset.univ μ g ω) ^ 2) =
          fun ω ↦ ((f 0 ω) ^ 2 + 4 * (f 0 ω * f 1 ω)) + 4 * (f 1 ω) ^ 2 by
            ext ω; rw [hPg_eq ω]; ring,
        integral_add h1 ((hf_Lp 2 1).integrable_sq.const_mul 4),
        integral_add (hf_Lp 2 0).integrable_sq (hf01_int.const_mul 4),
        integral_const_mul, integral_const_mul, hf_int_sq 0, hf_int_sq 1, hprod_int]; ring
    have hP_L2 : MemLp (orthogProjFinset f Finset.univ μ g) 2 μ :=
      ((hf_Lp 2 0).add ((hf_Lp 2 1).const_mul 2)).ae_eq
        (Eventually.of_forall fun ω ↦ (hPg_eq ω).symm)
    have hsq := eLpNorm_sq_eq_ofReal_integral_sq hP_L2
    rw [hP_sq] at hsq
    exact pos_iff_ne_zero.mpr fun h0 ↦ by
      rw [h0, ENNReal.zero_rpow_of_pos (by norm_num)] at hsq
      exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne hsq
  have htwo := eLpNorm_sum_two_sided_rosenthal_symmetric (s := Finset.univ) hp hf_indep
    (fun i _ ↦ hf_sym i) (fun i _ ↦ hf_Lp (ENNReal.ofReal p) i)
  exact ⟨hsum_pos, hPg_pos, htwo.1, htwo.2,
    eLpNorm_orthogProj_indep_threeValued_le hp hf_indep (fun i _ ↦ hf_sym i)
      (fun i _ ω ↦ hf_val i ω) (fun i _ ↦ by rw [hf_int_sq i]; norm_num)
      (hg_Lp (ENNReal.ofReal p))⟩

end Witness

end ProbabilityTheory
