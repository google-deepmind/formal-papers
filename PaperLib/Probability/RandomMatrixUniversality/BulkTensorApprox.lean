module

public import PaperLib.Probability.RandomMatrixUniversality.BulkCorrelation

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Bulk Poisson Kernel Approximation and Tensor-Product Reduction

Under standard Lean axioms, analytic and algebraic approximation tools for bulk random matrix
universality:

1. **Cauchy--Poisson kernel**: `poissonKernel`, positivity, continuity, integrability, and unit
   mass `∫ poissonKernel η t = 1`.
2. **Quantitative `1 / (1 + u²)`-weighted Poisson approximation**:
   `exists_poisson_approx_of_hasCompactSupport`.
3. **Exact algebraic expansion of `k`-point empirical correlation sums** of tensor products into
   integer linear combinations of products of `bulkLinearStat`:
   `exists_linearComb_bulkLinearStat_eq_empiricalCorrelationSum`.
4. **Stone--Weierstrass bump approximation on `ℝ^k`**:
   `exists_bump_and_tensorSum_approx` and `exists_tensorSum_approx_of_hasCompactSupport`.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### List sum helper lemmas -/

private lemma list_mul_sum {α : Type*} (c : ℝ) (L : List α) (f : α → ℝ) :
    c * (L.map f).sum = (L.map fun a ↦ c * f a).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

private lemma list_sum_mul {α : Type*} (L : List α) (f : α → ℝ) (c : ℝ) :
    (L.map f).sum * c = (L.map fun a ↦ f a * c).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, add_mul, ih]

private lemma list_sum_map_neg {α : Type*} (L : List α) (f : α → ℝ) :
    (L.map fun a ↦ -f a).sum = -(L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_flatMap {α β : Type*} (L : List α) (g : α → List β) (f : β → ℝ) :
    ((L.flatMap g).map f).sum = (L.map fun a ↦ ((g a).map f).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih]

/-! ### Cauchy--Poisson kernel -/

/-- The Cauchy--Poisson kernel `P_η(t) = (η / π) / (t² + η²)`. -/
def poissonKernel (η t : ℝ) : ℝ := (η / Real.pi) / (t ^ 2 + η ^ 2)

/-- Definitional expansion of `ProbabilityTheory.poissonKernel`. -/
theorem poissonKernel_def (η t : ℝ) :
    poissonKernel η t = (η / Real.pi) / (t ^ 2 + η ^ 2) :=
  (rfl)

/-- The Poisson kernel is even in its spatial variable. -/
@[simp] theorem poissonKernel_neg (η t : ℝ) : poissonKernel η (-t) = poissonKernel η t := by
  simp [poissonKernel_def]

/-- The Poisson kernel is nonnegative whenever `0 ≤ η`. -/
theorem poissonKernel_nonneg {η : ℝ} (hη : 0 ≤ η) (t : ℝ) : 0 ≤ poissonKernel η t := by
  rw [poissonKernel_def]; positivity

/-- The Poisson kernel is strictly positive whenever `0 < η`. -/
theorem poissonKernel_pos {η : ℝ} (hη : 0 < η) (t : ℝ) : 0 < poissonKernel η t := by
  rw [poissonKernel_def]; positivity

/-- For every `η > 0`, `poissonKernel η` is continuous on `ℝ`. -/
@[fun_prop] theorem continuous_poissonKernel {η : ℝ} (hη : 0 < η) :
    Continuous (poissonKernel η) := by
  have heq : poissonKernel η = fun t ↦ (η / Real.pi) / (t ^ 2 + η ^ 2) :=
    funext (poissonKernel_def η)
  rw [heq]
  exact continuous_const.div ((continuous_pow 2).add continuous_const) fun t ↦ by positivity

private lemma poissonKernel_eq_mul_inv {η : ℝ} (hη : 0 < η) (t : ℝ) :
    poissonKernel η t = (Real.pi * η)⁻¹ * (1 + (η⁻¹ * t) ^ 2)⁻¹ := by
  rw [poissonKernel_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hη0 : η ≠ 0 := hη.ne'
  have hden1 : t ^ 2 + η ^ 2 ≠ 0 := by positivity
  have hden2 : 1 + (η⁻¹ * t) ^ 2 ≠ 0 := by positivity
  field_simp [hpi, hη0, hden1, hden2]; ring

/-- For every `η > 0`, `poissonKernel η` is Lebesgue integrable on `ℝ`. -/
theorem integrable_poissonKernel {η : ℝ} (hη : 0 < η) :
    Integrable (poissonKernel η) volume := by
  have heq : poissonKernel η = fun t ↦ (Real.pi * η)⁻¹ * (1 + (η⁻¹ * t) ^ 2)⁻¹ :=
    funext (poissonKernel_eq_mul_inv hη)
  rw [heq]
  exact (integrable_inv_one_add_mul_sq (inv_ne_zero hη.ne')).const_mul (Real.pi * η)⁻¹

/-- For every `η > 0`, `poissonKernel η` has unit integral over `ℝ`. -/
theorem integral_poissonKernel_eq_one {η : ℝ} (hη : 0 < η) :
    ∫ t : ℝ, poissonKernel η t = 1 := by
  have heq : poissonKernel η = fun t ↦ (Real.pi * η)⁻¹ * (1 + (η⁻¹ * t) ^ 2)⁻¹ :=
    funext (poissonKernel_eq_mul_inv hη)
  rw [heq, integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos (inv_pos.mpr hη)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hη0 : η ≠ 0 := hη.ne'
  field_simp [hpi, hη0]

/-! ### Pointwise Poisson approximation with `1 / (1 + u²)` decay -/

private lemma tail_integral_poissonKernel_le {η r : ℝ} (hη : 0 < η) (hr : 0 < r) :
    ∫ s in (Set.Ioo (-r) r)ᶜ, poissonKernel η s ≤ 2 * η / (Real.pi * r) := by
  have hcompl : (Set.Ioo (-r) r)ᶜ = Set.Iic (-r) ∪ Set.Ici r := by
    ext s; simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt, Set.mem_union,
      Set.mem_Iic, Set.mem_Ici]
  have hdisj : Disjoint (Set.Iic (-r)) (Set.Ici r) :=
    Set.disjoint_left.mpr fun s hs1 hs2 ↦ by
      simp only [Set.mem_Iic, Set.mem_Ici] at hs1 hs2
      linarith
  have hint := integrable_poissonKernel hη
  rw [hcompl, setIntegral_union hdisj measurableSet_Ici hint.integrableOn hint.integrableOn]
  have hneg : ∫ s in Set.Iic (-r), poissonKernel η s = ∫ s in Set.Ioi r, poissonKernel η s := by
    have hcomp := integral_comp_neg_Iic (-r) (poissonKernel η)
    simp only [neg_neg, poissonKernel_neg] at hcomp
    exact hcomp
  rw [hneg, integral_Ici_eq_integral_Ioi]
  have hmono : ∫ s in Set.Ioi r, poissonKernel η s ≤
      ∫ s in Set.Ioi r, (η / Real.pi) * s ^ (-2 : ℝ) := by
    refine setIntegral_mono_on hint.integrableOn
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hr).const_mul (η / Real.pi))
      measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : 0 < s := lt_trans hr hs
    rw [poissonKernel_def, show s ^ (-2 : ℝ) = (s ^ 2)⁻¹ by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs0.le, Real.rpow_natCast],
      ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have hrpow : ∫ s in Set.Ioi r, (η / Real.pi) * s ^ (-2 : ℝ) = η / (Real.pi * r) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hr,
      show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hr0 : r ≠ 0 := hr.ne'
    field_simp [hpi, hr0]
  rw [show 2 * η / (Real.pi * r) = η / (Real.pi * r) + η / (Real.pi * r) by ring]
  linarith

private lemma integrable_mul_poissonKernel {φ : ℝ → ℝ} {M η : ℝ} (hφ_cont : Continuous φ)
    (hη : 0 < η) (hbound : ∀ x, |φ x| ≤ M) (u : ℝ) :
    Integrable (fun x : ℝ ↦ φ x * poissonKernel η (x - u)) volume := by
  have hc : Continuous (fun x : ℝ ↦ φ x * poissonKernel η (x - u)) :=
    hφ_cont.mul ((continuous_poissonKernel hη).comp (continuous_id.sub continuous_const))
  refine (((integrable_poissonKernel hη).comp_sub_right u).const_mul M).mono'
    hc.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (poissonKernel_pos hη _)]
  exact mul_le_mul_of_nonneg_right (hbound x) (poissonKernel_nonneg hη.le _)

private lemma abs_integral_mul_poissonKernel_far_le {φ : ℝ → ℝ} {R M η u : ℝ}
    (hφ_cont : Continuous φ) (hR : 1 ≤ R) (hM : 0 ≤ M) (hη : 0 < η)
    (hsupp : ∀ x, R < |x| → φ x = 0) (hbound : ∀ x, |φ x| ≤ M) (hu : 2 * R < |u|) :
    |∫ x : ℝ, φ x * poissonKernel η (x - u)| ≤ (10 * R * M / Real.pi * η) / (1 + u ^ 2) := by
  have hint_prod := integrable_mul_poissonKernel hφ_cont hη hbound u
  have h1u : 0 < 1 + u ^ 2 := by positivity
  have hu2 : 2 ≤ |u| := by linarith
  have hsq_u : 4 ≤ u ^ 2 := by
    have h1 : (2 : ℝ) ^ 2 ≤ |u| ^ 2 := by nlinarith
    rw [sq_abs] at h1
    linarith
  have hdom : ∀ x : ℝ, |φ x * poissonKernel η (x - u)| ≤
      (Set.Icc (-R) R).indicator (fun _ ↦ M * ((5 * η / Real.pi) / (1 + u ^ 2))) x := by
    intro x
    by_cases hx : x ∈ Set.Icc (-R) R
    · rw [Set.indicator_of_mem hx, abs_mul, abs_of_pos (poissonKernel_pos hη _)]
      have hxabs : |x| ≤ R := abs_le.mpr hx
      have hdist : |u| / 2 ≤ |x - u| := by
        have htri : |u| - |x| ≤ |u - x| := abs_sub_abs_le_abs_sub u x
        rw [abs_sub_comm] at htri
        linarith
      have hden : (1 + u ^ 2) / 5 ≤ (x - u) ^ 2 + η ^ 2 := by
        have h1 : (|u| / 2) ^ 2 ≤ |x - u| ^ 2 := by nlinarith [abs_nonneg u, abs_nonneg (x - u)]
        rw [sq_abs, div_pow, sq_abs] at h1
        nlinarith [sq_nonneg η]
      have hP : poissonKernel η (x - u) ≤ (5 * η / Real.pi) / (1 + u ^ 2) := by
        rw [poissonKernel_def]
        have hstep : (η / Real.pi) / ((x - u) ^ 2 + η ^ 2) ≤ (η / Real.pi) / ((1 + u ^ 2) / 5) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        refine hstep.trans_eq ?_
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have h1u0 : 1 + u ^ 2 ≠ 0 := h1u.ne'
        field_simp [hpi, h1u0]
      exact mul_le_mul (hbound x) hP (poissonKernel_nonneg hη.le _) hM
    · have hxgt : R < |x| := not_le.mp fun h ↦ hx (abs_le.mp h)
      rw [Set.indicator_of_notMem hx, hsupp x hxgt, zero_mul, abs_zero]
  have hint_ind : Integrable
      ((Set.Icc (-R) R).indicator (fun _ : ℝ ↦ M * ((5 * η / Real.pi) / (1 + u ^ 2)))) volume :=
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  calc |∫ x : ℝ, φ x * poissonKernel η (x - u)|
      ≤ ∫ x : ℝ, |φ x * poissonKernel η (x - u)| := abs_integral_le_integral_abs
    _ ≤ ∫ x : ℝ, (Set.Icc (-R) R).indicator
          (fun _ ↦ M * ((5 * η / Real.pi) / (1 + u ^ 2))) x :=
        integral_mono hint_prod.abs hint_ind hdom
    _ = (volume (Set.Icc (-R) R)).toReal * (M * ((5 * η / Real.pi) / (1 + u ^ 2))) := by
        rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, Measure.real]
    _ = (10 * R * M / Real.pi * η) / (1 + u ^ 2) := by
        rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have h1u0 : 1 + u ^ 2 ≠ 0 := h1u.ne'
        field_simp [hpi, h1u0]; ring

/-- Pointwise Poisson convolution approximation for `φ ∈ C_c(ℝ)` with uniform `1 / (1 + u²)`
envelope and error decay. -/
theorem exists_poisson_approx_of_hasCompactSupport {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_supp : HasCompactSupport φ) :
    ∃ C > (0 : ℝ),
      (∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ u : ℝ,
        |∫ x : ℝ, φ x * poissonKernel η (x - u)| ≤ C / (1 + u ^ 2)) ∧
      (∀ u : ℝ, |φ u| ≤ C / (1 + u ^ 2)) ∧
      ∀ ε > (0 : ℝ), ∃ η₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ η ∈ Set.Ioc (0 : ℝ) η₀, ∀ u : ℝ,
        |(∫ x : ℝ, φ x * poissonKernel η (x - u)) - φ u| ≤ ε / (1 + u ^ 2) := by
  obtain ⟨R₀, hR₀⟩ := hφ_supp.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨M₀, hM₀⟩ := hφ_cont.bounded_above_of_compact_support hφ_supp
  set R : ℝ := max 1 R₀
  set M : ℝ := max 1 M₀
  have hR : 1 ≤ R := le_max_left 1 R₀
  have hR_pos : 0 < R := by linarith
  have hM : 1 ≤ M := le_max_left 1 M₀
  have hM_pos : 0 < M := by linarith
  have hsupp : ∀ x : ℝ, R < |x| → φ x = 0 := fun x hx ↦ by
    by_contra hne
    have hmem : x ∈ Metric.closedBall (0 : ℝ) R₀ := hR₀ (subset_tsupport φ hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    linarith [le_max_right (1 : ℝ) R₀]
  have hbound : ∀ x : ℝ, |φ x| ≤ M := fun x ↦
    (by simpa [Real.norm_eq_abs] using hM₀ x : |φ x| ≤ M₀).trans (le_max_right 1 M₀)
  set C : ℝ := max (M * (1 + 4 * R ^ 2)) (10 * R * M / Real.pi)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, ?_, ?_, ?_⟩
  · intro η hη u
    have hη_pos : 0 < η := hη.1
    have hη_le : η ≤ 1 := hη.2
    by_cases hu : |u| ≤ 2 * R
    · have h1u : 1 + u ^ 2 ≤ 1 + 4 * R ^ 2 := by
        have : u ^ 2 ≤ (2 * R) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
        linarith
      have hint_prod := integrable_mul_poissonKernel hφ_cont hη_pos hbound u
      have hle_M : |∫ x : ℝ, φ x * poissonKernel η (x - u)| ≤ M := by
        calc |∫ x : ℝ, φ x * poissonKernel η (x - u)|
            ≤ ∫ x : ℝ, |φ x * poissonKernel η (x - u)| := abs_integral_le_integral_abs
          _ ≤ ∫ x : ℝ, M * poissonKernel η (x - u) :=
              integral_mono hint_prod.abs
                (((integrable_poissonKernel hη_pos).comp_sub_right u).const_mul M) fun x ↦ by
                  rw [abs_mul, abs_of_pos (poissonKernel_pos hη_pos _)]
                  exact mul_le_mul_of_nonneg_right (hbound x) (poissonKernel_nonneg hη_pos.le _)
          _ = M := by
              rw [integral_const_mul, integral_sub_right_eq_self (poissonKernel η) u,
                integral_poissonKernel_eq_one hη_pos, mul_one]
      have hM_le : M ≤ M * (1 + 4 * R ^ 2) / (1 + u ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left h1u hM_pos.le
      exact hle_M.trans (hM_le.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)))
    · have hfar := abs_integral_mul_poissonKernel_far_le hφ_cont hR hM_pos.le hη_pos hsupp hbound
        (not_le.mp hu)
      have h1 : 10 * R * M / Real.pi * η ≤ 10 * R * M / Real.pi :=
        mul_le_of_le_one_right (by positivity) hη_le
      exact hfar.trans (div_le_div_of_nonneg_right (h1.trans (le_max_right _ _)) (by positivity))
  · intro u
    by_cases hu : |u| ≤ R
    · have h1u : 1 + u ^ 2 ≤ 1 + 4 * R ^ 2 := by
        have : u ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
        nlinarith
      have hM_le : M ≤ M * (1 + 4 * R ^ 2) / (1 + u ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left h1u hM_pos.le
      exact (hbound u).trans
        (hM_le.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)))
    · rw [hsupp u (not_le.mp hu), abs_zero]; positivity
  · intro ε hε
    set ε₁ : ℝ := ε / (2 * (1 + 4 * R ^ 2))
    have hε₁ : 0 < ε₁ := by positivity
    have huc := hφ_supp.uniformContinuous_of_continuous hφ_cont
    rw [Metric.uniformContinuous_iff] at huc
    obtain ⟨r, hr_pos, hr⟩ := huc ε₁ hε₁
    set η₀ : ℝ := min 1 (min (ε * Real.pi / (10 * R * M)) (ε₁ * Real.pi * r / (4 * M)))
    have hη₀_pos : 0 < η₀ := by
      refine lt_min zero_lt_one (lt_min ?_ ?_) <;> positivity
    refine ⟨η₀, ⟨hη₀_pos, min_le_left _ _⟩, fun η hη u ↦ ?_⟩
    have hη_pos : 0 < η := hη.1
    have hη_far : η ≤ ε * Real.pi / (10 * R * M) :=
      hη.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hη_tail : η ≤ ε₁ * Real.pi * r / (4 * M) :=
      hη.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    by_cases hu : |u| ≤ 2 * R
    · have h1u : 1 + u ^ 2 ≤ 1 + 4 * R ^ 2 := by
        have : u ^ 2 ≤ (2 * R) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
        linarith
      have hshift : ∫ x : ℝ, φ x * poissonKernel η (x - u) =
          ∫ s : ℝ, φ (s + u) * poissonKernel η s := by
        simpa only [add_sub_cancel_right] using
          (integral_add_right_eq_self (fun x : ℝ ↦ φ x * poissonKernel η (x - u)) u).symm
      have hconst : φ u = ∫ s : ℝ, φ u * poissonKernel η s := by
        rw [integral_const_mul, integral_poissonKernel_eq_one hη_pos, mul_one]
      have hint1 : Integrable (fun s : ℝ ↦ φ (s + u) * poissonKernel η s) volume := by
        have hc : Continuous (fun s : ℝ ↦ φ (s + u) * poissonKernel η s) :=
          (hφ_cont.comp (continuous_id.add continuous_const)).mul (continuous_poissonKernel hη_pos)
        refine ((integrable_poissonKernel hη_pos).const_mul M).mono'
          hc.aestronglyMeasurable (.of_forall fun s ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (poissonKernel_pos hη_pos _)]
        exact mul_le_mul_of_nonneg_right (hbound _) (poissonKernel_nonneg hη_pos.le _)
      have hint2 : Integrable (fun s : ℝ ↦ φ u * poissonKernel η s) volume :=
        (integrable_poissonKernel hη_pos).const_mul (φ u)
      have hdiff_eq : (∫ x : ℝ, φ x * poissonKernel η (x - u)) - φ u =
          ∫ s : ℝ, (φ (s + u) - φ u) * poissonKernel η s := by
        calc (∫ x : ℝ, φ x * poissonKernel η (x - u)) - φ u
            = (∫ s : ℝ, φ (s + u) * poissonKernel η s) - ∫ s : ℝ, φ u * poissonKernel η s := by
                rw [hshift, ← hconst]
          _ = ∫ s : ℝ, (φ (s + u) * poissonKernel η s - φ u * poissonKernel η s) :=
                (integral_sub hint1 hint2).symm
          _ = ∫ s : ℝ, (φ (s + u) - φ u) * poissonKernel η s :=
                integral_congr_ae (.of_forall fun s ↦ by ring)
      have hint_abs : Integrable (fun s : ℝ ↦ |φ (s + u) - φ u| * poissonKernel η s) volume := by
        have hc : Continuous (fun s : ℝ ↦ |φ (s + u) - φ u| * poissonKernel η s) :=
          (((hφ_cont.comp (continuous_id.add continuous_const)).sub continuous_const).abs).mul
            (continuous_poissonKernel hη_pos)
        refine ((integrable_poissonKernel hη_pos).const_mul (2 * M)).mono'
          hc.aestronglyMeasurable (.of_forall fun s ↦ ?_)
        rw [Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (abs_nonneg _) (poissonKernel_nonneg hη_pos.le _))]
        have hsub : |φ (s + u) - φ u| ≤ 2 * M :=
          (abs_sub _ _).trans (by linarith [hbound (s + u), hbound u])
        exact mul_le_mul_of_nonneg_right hsub (poissonKernel_nonneg hη_pos.le _)
      have hsplit : ∫ s : ℝ, |φ (s + u) - φ u| * poissonKernel η s =
          (∫ s in Set.Ioo (-r) r, |φ (s + u) - φ u| * poissonKernel η s) +
          (∫ s in (Set.Ioo (-r) r)ᶜ, |φ (s + u) - φ u| * poissonKernel η s) :=
        (integral_add_compl measurableSet_Ioo hint_abs).symm
      have hnear : ∫ s in Set.Ioo (-r) r, |φ (s + u) - φ u| * poissonKernel η s ≤ ε₁ := by
        calc ∫ s in Set.Ioo (-r) r, |φ (s + u) - φ u| * poissonKernel η s
            ≤ ∫ s in Set.Ioo (-r) r, ε₁ * poissonKernel η s := by
              refine setIntegral_mono_on hint_abs.integrableOn
                ((integrable_poissonKernel hη_pos).const_mul ε₁).integrableOn measurableSet_Ioo
                fun s hs ↦ ?_
              have hdist : dist (s + u) u < r := by
                rw [Real.dist_eq, add_sub_cancel_right]
                exact abs_lt.mpr hs
              have hφd := hr hdist
              rw [Real.dist_eq] at hφd
              exact mul_le_mul_of_nonneg_right hφd.le (poissonKernel_nonneg hη_pos.le _)
          _ = ε₁ * ∫ s in Set.Ioo (-r) r, poissonKernel η s := integral_const_mul _ _
          _ ≤ ε₁ * ∫ s : ℝ, poissonKernel η s :=
              mul_le_mul_of_nonneg_left
                (setIntegral_le_integral (integrable_poissonKernel hη_pos)
                  (.of_forall fun _ ↦ poissonKernel_nonneg hη_pos.le _)) hε₁.le
          _ = ε₁ := by rw [integral_poissonKernel_eq_one hη_pos, mul_one]
      have hfar_s : ∫ s in (Set.Ioo (-r) r)ᶜ, |φ (s + u) - φ u| * poissonKernel η s ≤ ε₁ := by
        calc ∫ s in (Set.Ioo (-r) r)ᶜ, |φ (s + u) - φ u| * poissonKernel η s
            ≤ ∫ s in (Set.Ioo (-r) r)ᶜ, (2 * M) * poissonKernel η s := by
              refine setIntegral_mono_on hint_abs.integrableOn
                ((integrable_poissonKernel hη_pos).const_mul (2 * M)).integrableOn
                measurableSet_Ioo.compl fun s _ ↦ ?_
              have hsub : |φ (s + u) - φ u| ≤ 2 * M :=
                (abs_sub _ _).trans (by linarith [hbound (s + u), hbound u])
              exact mul_le_mul_of_nonneg_right hsub (poissonKernel_nonneg hη_pos.le _)
          _ = (2 * M) * ∫ s in (Set.Ioo (-r) r)ᶜ, poissonKernel η s := integral_const_mul _ _
          _ ≤ (2 * M) * (2 * η / (Real.pi * r)) :=
              mul_le_mul_of_nonneg_left (tail_integral_poissonKernel_le hη_pos hr_pos)
                (by positivity)
          _ ≤ ε₁ := by
              have hmul : 4 * M * η ≤ ε₁ * Real.pi * r := by
                have := mul_le_mul_of_nonneg_left hη_tail (by positivity : (0 : ℝ) ≤ 4 * M)
                have h4M : (4 * M : ℝ) ≠ 0 := by positivity
                rwa [mul_div_cancel₀ _ h4M] at this
              have hden : 0 < Real.pi * r := by positivity
              rw [show 2 * M * (2 * η / (Real.pi * r)) = (4 * M * η) / (Real.pi * r) by ring,
                div_le_iff₀ hden]
              linarith
      have htotal : |(∫ x : ℝ, φ x * poissonKernel η (x - u)) - φ u| ≤ 2 * ε₁ := by
        rw [hdiff_eq]
        calc |∫ s : ℝ, (φ (s + u) - φ u) * poissonKernel η s|
            ≤ ∫ s : ℝ, |(φ (s + u) - φ u) * poissonKernel η s| := abs_integral_le_integral_abs
          _ = ∫ s : ℝ, |φ (s + u) - φ u| * poissonKernel η s :=
              integral_congr_ae (.of_forall fun s ↦ by
                dsimp only; rw [abs_mul, abs_of_pos (poissonKernel_pos hη_pos _)])
          _ ≤ ε₁ + ε₁ := by rw [hsplit]; linarith
          _ = 2 * ε₁ := by ring
      have h2ε₁ : 2 * ε₁ = ε / (1 + 4 * R ^ 2) := by
        dsimp only [ε₁]; field_simp [show (1 + 4 * R ^ 2 : ℝ) ≠ 0 by positivity]
      exact htotal.trans (h2ε₁ ▸ div_le_div_of_nonneg_left hε.le (by positivity) h1u)
    · have hgt : 2 * R < |u| := not_le.mp hu
      have hRgt : R < |u| := by linarith
      rw [hsupp u hRgt, sub_zero]
      have hfar := abs_integral_mul_poissonKernel_far_le hφ_cont hR hM_pos.le hη_pos hsupp
        hbound hgt
      refine hfar.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      have h10 : 0 < 10 * R * M / Real.pi := by positivity
      have := mul_le_mul_of_nonneg_left hη_far h10.le
      refine this.trans_eq ?_
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hRM : 10 * R * M ≠ 0 := by positivity
      field_simp [hpi, hRM]

/-! ### Exact algebraic expansion of `empiricalCorrelationSum` of tensor products -/

/-- Microscopic bulk linear eigenvalue statistic `∑ j : Fin N, f (N * ρ * (λ_j - E))`. -/
def bulkLinearStat {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (E ρ : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ j : Fin N, f ((N : ℝ) * ρ * (hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - E))

/-- Definitional expansion of `ProbabilityTheory.bulkLinearStat`. -/
theorem bulkLinearStat_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (E ρ : ℝ) (f : ℝ → ℝ) :
    bulkLinearStat A hA E ρ f =
      ∑ j : Fin N, f ((N : ℝ) * ρ * (hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - E)) :=
  (rfl)

private lemma empiricalCorrelationSum_succ_prod {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : A.IsHermitian) (k : ℕ) (E ρ : ℝ) (φ : Fin (k + 1) → ℝ → ℝ) :
    empiricalCorrelationSum A hA (k + 1) E ρ (fun x ↦ ∏ r, φ r (x r)) =
      empiricalCorrelationSum A hA k E ρ (fun x ↦ ∏ r, φ r.castSucc (x r)) *
          bulkLinearStat A hA E ρ (φ (Fin.last k)) -
        ∑ r₀ : Fin k,
          empiricalCorrelationSum A hA k E ρ
            (fun x ↦ ∏ r, (if r = r₀ then fun u ↦ φ r₀.castSucc u * φ (Fin.last k) u
              else φ r.castSucc) (x r)) := by
  let u : Fin N → ℝ := fun j ↦
    (N : ℝ) * ρ * (hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - E)
  let e : (Fin (k + 1) ↪ Fin N) ≃
      {p : (Fin k ↪ Fin N) × Fin N // p.2 ∉ Finset.univ.image p.1} :=
    { toFun := fun f ↦
        ⟨(Fin.castSuccEmb.trans f, f (Fin.last k)), by
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
            Fin.castSuccEmb_apply, not_exists]
          intro r hr
          exact Fin.castSucc_ne_last r (f.injective hr)⟩
      invFun := fun p ↦
        ⟨Fin.snoc (α := fun _ ↦ Fin N) p.val.1 p.val.2, by
          intro a b
          refine Fin.lastCases ?_ (fun r ↦ ?_) a
          · refine Fin.lastCases (fun _ ↦ rfl) (fun s hs ↦ ?_) b
            exfalso
            rw [Fin.snoc_last, Fin.snoc_castSucc] at hs
            exact p.property (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, hs.symm⟩)
          · refine Fin.lastCases (fun hs ↦ ?_) (fun s hs ↦ ?_) b
            · exfalso
              rw [Fin.snoc_castSucc, Fin.snoc_last] at hs
              exact p.property (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hs⟩)
            · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hs
              exact congrArg Fin.castSucc (p.val.1.injective hs)⟩
      left_inv := fun f ↦ by
        ext a
        refine Fin.lastCases ?_ (fun r ↦ ?_) a
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc]
      right_inv := fun ⟨⟨g, j⟩, hj⟩ ↦ by
        apply Subtype.ext
        apply Prod.ext
        · exact Function.Embedding.ext fun r ↦ by
            change Fin.snoc (α := fun _ ↦ Fin N) g j r.castSucc = g r
            simp
        · change Fin.snoc (α := fun _ ↦ Fin N) g j (Fin.last k) = j
          simp }
  let F : (Fin k ↪ Fin N) × Fin N → ℝ := fun p ↦
    (∏ r : Fin k, φ r.castSucc (u (p.1 r))) * φ (Fin.last k) (u p.2)
  have h1 : empiricalCorrelationSum A hA (k + 1) E ρ (fun x ↦ ∏ r, φ r (x r)) =
      ∑ g : Fin k ↪ Fin N, ∑ j ∈ Finset.univ \ Finset.univ.image g,
        (∏ r : Fin k, φ r.castSucc (u (g r))) * φ (Fin.last k) (u j) := by
    rw [empiricalCorrelationSum_def,
      Fintype.sum_equiv e _ (fun p ↦ F p.val) fun f ↦ by
        dsimp only [e, F, u, Function.Embedding.trans_apply, Fin.castSuccEmb_apply]
        exact Fin.prod_univ_castSucc (fun r ↦ φ r (u (f r))),
      ← Finset.sum_subtype (Finset.univ.filter fun p : (Fin k ↪ Fin N) × Fin N ↦
        p.2 ∉ Finset.univ.image p.1) (fun _ ↦ by simp),
      Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
  rw [h1]
  have h2 : ∀ g : Fin k ↪ Fin N,
      ∑ j ∈ Finset.univ \ Finset.univ.image g,
          (∏ r : Fin k, φ r.castSucc (u (g r))) * φ (Fin.last k) (u j) =
        (∏ r : Fin k, φ r.castSucc (u (g r))) * (∑ j : Fin N, φ (Fin.last k) (u j)) -
          ∑ r₀ : Fin k,
            ∏ r : Fin k, (if r = r₀ then fun v ↦ φ r₀.castSucc v * φ (Fin.last k) v
              else φ r.castSucc) (u (g r)) := by
    intro g
    rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ _), ← Finset.mul_sum,
      Finset.sum_image (fun a _ b _ hab ↦ g.injective hab)]
    congr 1
    refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun r : Fin k ↦ φ r.castSucc (u (g r)))
        (Finset.mem_univ r₀),
      ← Finset.mul_prod_erase Finset.univ
        (fun r : Fin k ↦ (if r = r₀ then fun v ↦ φ r₀.castSucc v * φ (Fin.last k) v
          else φ r.castSucc) (u (g r)))
        (Finset.mem_univ r₀)]
    simp only [ite_true]
    have hrest :
        ∏ r ∈ Finset.univ.erase r₀,
          (if r = r₀ then fun v ↦ φ r₀.castSucc v * φ (Fin.last k) v
            else φ r.castSucc) (u (g r)) =
        ∏ r ∈ Finset.univ.erase r₀, φ r.castSucc (u (g r)) :=
      Finset.prod_congr rfl fun r hr ↦ by simp [Finset.ne_of_mem_erase hr]
    rw [hrest]; ring
  simp_rw [h2]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_comm]
  simp_rw [empiricalCorrelationSum_def, bulkLinearStat_def, u]

/-- Every `k`-point empirical correlation sum (`k ≥ 1`) of a tensor product of functions in `C_c(ℝ)`
is an exact `ℤ`-linear combination of products of `bulkLinearStat` of functions in `C_c(ℝ)`,
with coefficients and test functions independent of `N`, `A`, `E`, `ρ`. -/
theorem exists_linearComb_bulkLinearStat_eq_empiricalCorrelationSum :
    ∀ (k : ℕ), 1 ≤ k → ∀ (φ : Fin k → ℝ → ℝ),
      (∀ r, Continuous (φ r)) → (∀ r, HasCompactSupport (φ r)) →
      ∃ T : List (ℤ × Σ m : ℕ, (Fin m → ℝ → ℝ)),
        (∀ t ∈ T, 1 ≤ t.2.1 ∧ (∀ a, Continuous (t.2.2 a)) ∧ (∀ a, HasCompactSupport (t.2.2 a))) ∧
        ∀ {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) (E ρ : ℝ),
          empiricalCorrelationSum A hA k E ρ (fun x ↦ ∏ r, φ r (x r)) =
            (T.map fun t ↦
              (t.1 : ℝ) * ∏ a : Fin t.2.1, bulkLinearStat A hA E ρ (t.2.2 a)).sum := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro φ hφ_cont hφ_supp
    refine ⟨[(1, ⟨1, fun _ ↦ φ 0⟩)], ?_, ?_⟩
    · intro t ht
      simp only [List.mem_singleton] at ht
      subst ht
      exact ⟨le_rfl, fun _ ↦ hφ_cont 0, fun _ ↦ hφ_supp 0⟩
    · intro N A hA E ρ
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one,
        one_mul, Fin.prod_univ_one]
      rw [empiricalCorrelationSum_one, bulkLinearStat_def]
  | succ k hk ih =>
    intro φ hφ_cont hφ_supp
    obtain ⟨T₀, hT₀_prop, hT₀_eq⟩ :=
      ih (fun r ↦ φ r.castSucc) (fun r ↦ hφ_cont r.castSucc) (fun r ↦ hφ_supp r.castSucc)
    have hsub_ex : ∀ r₀ : Fin k,
        ∃ T : List (ℤ × Σ m : ℕ, (Fin m → ℝ → ℝ)),
          (∀ t ∈ T, 1 ≤ t.2.1 ∧ (∀ a, Continuous (t.2.2 a)) ∧
            (∀ a, HasCompactSupport (t.2.2 a))) ∧
          ∀ {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) (E ρ : ℝ),
            empiricalCorrelationSum A hA k E ρ
                (fun x ↦ ∏ r, (if r = r₀ then fun u ↦ φ r₀.castSucc u * φ (Fin.last k) u
                  else φ r.castSucc) (x r)) =
              (T.map fun t ↦
                (t.1 : ℝ) * ∏ a : Fin t.2.1, bulkLinearStat A hA E ρ (t.2.2 a)).sum := by
      intro r₀
      refine ih (fun r ↦ if r = r₀ then fun u ↦ φ r₀.castSucc u * φ (Fin.last k) u
        else φ r.castSucc) (fun r ↦ ?_) (fun r ↦ ?_)
      · split_ifs
        · exact (hφ_cont r₀.castSucc).mul (hφ_cont (Fin.last k))
        · exact hφ_cont r.castSucc
      · split_ifs
        · exact (hφ_supp r₀.castSucc).mul_right
        · exact hφ_supp r.castSucc
    choose Tsub hTsub_prop hTsub_eq using hsub_ex
    let Tmain : List (ℤ × Σ m : ℕ, (Fin m → ℝ → ℝ)) :=
      T₀.map fun t ↦ (t.1, ⟨t.2.1 + 1, Fin.snoc (α := fun _ ↦ ℝ → ℝ) t.2.2 (φ (Fin.last k))⟩)
    let Tneg : List (ℤ × Σ m : ℕ, (Fin m → ℝ → ℝ)) :=
      (List.finRange k).flatMap fun r₀ ↦ (Tsub r₀).map fun t ↦ (-t.1, t.2)
    refine ⟨Tmain ++ Tneg, ?_, ?_⟩
    · intro t ht
      rw [List.mem_append] at ht
      rcases ht with hm | hn
      · rw [List.mem_map] at hm
        obtain ⟨s, hs, rfl⟩ := hm
        obtain ⟨hm_ge, hc, hsp⟩ := hT₀_prop s hs
        refine ⟨Nat.le_succ_of_le hm_ge, fun a ↦ ?_, fun a ↦ ?_⟩
        · refine Fin.lastCases ?_ (fun r ↦ ?_) a
          · simpa [Fin.snoc_last] using hφ_cont (Fin.last k)
          · simpa [Fin.snoc_castSucc] using hc r
        · refine Fin.lastCases ?_ (fun r ↦ ?_) a
          · simpa [Fin.snoc_last] using hφ_supp (Fin.last k)
          · simpa [Fin.snoc_castSucc] using hsp r
      · rw [List.mem_flatMap] at hn
        obtain ⟨r₀, _, ht'⟩ := hn
        rw [List.mem_map] at ht'
        obtain ⟨s, hs, rfl⟩ := ht'
        exact hTsub_prop r₀ s hs
    · intro N A hA E ρ
      rw [empiricalCorrelationSum_succ_prod, List.map_append, List.sum_append]
      let ev : (ℤ × Σ m : ℕ, (Fin m → ℝ → ℝ)) → ℝ := fun t ↦
        (t.1 : ℝ) * ∏ a : Fin t.2.1, bulkLinearStat A hA E ρ (t.2.2 a)
      have hmain_sum : (Tmain.map ev).sum =
          empiricalCorrelationSum A hA k E ρ (fun x ↦ ∏ r, φ r.castSucc (x r)) *
            bulkLinearStat A hA E ρ (φ (Fin.last k)) := by
        rw [hT₀_eq, list_sum_mul, List.map_map]
        congr 1
        refine List.map_congr_left fun t _ ↦ ?_
        dsimp only [Function.comp_def, ev]
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_assoc]
      have hneg_sum : (Tneg.map ev).sum =
          -∑ r₀ : Fin k,
            empiricalCorrelationSum A hA k E ρ
              (fun x ↦ ∏ r, (if r = r₀ then fun u ↦ φ r₀.castSucc u * φ (Fin.last k) u
                else φ r.castSucc) (x r)) := by
        dsimp only [Tneg]
        rw [list_sum_flatMap]
        have hinner : ∀ r₀ : Fin k,
            (((Tsub r₀).map fun t ↦ (-t.1, t.2)).map ev).sum =
            -empiricalCorrelationSum A hA k E ρ
              (fun x ↦ ∏ r, (if r = r₀ then fun u ↦ φ r₀.castSucc u * φ (Fin.last k) u
                else φ r.castSucc) (x r)) := by
          intro r₀
          rw [hTsub_eq r₀, ← list_sum_map_neg, List.map_map]
          congr 1
          refine List.map_congr_left fun t _ ↦ ?_
          simp only [Function.comp_def, ev, Int.cast_neg, neg_mul]
        rw [List.map_congr_left fun r₀ _ ↦ hinner r₀, ← Fin.sum_univ_def, Finset.sum_neg_distrib]
      change _ = (Tmain.map ev).sum + (Tneg.map ev).sum
      rw [hmain_sum, hneg_sum, sub_eq_add_neg]

/-! ### Stone--Weierstrass bump approximation on `ℝ^k` -/

private lemma exists_tensor_list_of_mem_adjoin_coord {k : ℕ}
    {g : C(Fin k → ℝ, ℝ)}
    (hg : g ∈ Algebra.adjoin ℝ (Set.range fun r : Fin k ↦
      (⟨fun x : Fin k → ℝ ↦ x r, continuous_apply r⟩ : C(Fin k → ℝ, ℝ)))) :
    ∃ L : List (ℝ × (Fin k → ℝ → ℝ)),
      (∀ t ∈ L, ∀ r, Continuous (t.2 r)) ∧
      ∀ x : Fin k → ℝ, g x = (L.map fun t ↦ t.1 * ∏ r : Fin k, t.2 r (x r)).sum := by
  induction hg using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨r₀, rfl⟩ := hf
    refine ⟨[(1, fun r u ↦ if r = r₀ then u else 1)], ?_, ?_⟩
    · intro t ht r
      simp only [List.mem_singleton] at ht
      subst ht
      by_cases hr : r = r₀
      · simp only [hr, ite_true]; exact continuous_id
      · simp only [hr, ite_false]; exact continuous_const
    · intro x
      simp only [ContinuousMap.coe_mk, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, one_mul]
      rw [Finset.prod_eq_single r₀]
      · simp
      · intro r _ hr; simp [hr]
      · intro h; exact absurd (Finset.mem_univ r₀) h
  | algebraMap c =>
    refine ⟨[(c, fun _ _ ↦ 1)], ?_, ?_⟩
    · intro t ht r
      simp only [List.mem_singleton] at ht
      subst ht
      exact continuous_const
    · intro x
      simp [Algebra.algebraMap_eq_smul_one]
  | add f₁ f₂ _ _ ih₁ ih₂ =>
    obtain ⟨L₁, hL₁c, hL₁e⟩ := ih₁
    obtain ⟨L₂, hL₂c, hL₂e⟩ := ih₂
    refine ⟨L₁ ++ L₂, ?_, ?_⟩
    · intro t ht r
      rw [List.mem_append] at ht
      exact ht.elim (fun h ↦ hL₁c t h r) (fun h ↦ hL₂c t h r)
    · intro x
      rw [add_apply, hL₁e x, hL₂e x, List.map_append, List.sum_append]
  | mul f₁ f₂ _ _ ih₁ ih₂ =>
    obtain ⟨L₁, hL₁c, hL₁e⟩ := ih₁
    obtain ⟨L₂, hL₂c, hL₂e⟩ := ih₂
    refine ⟨L₁.flatMap fun t₁ ↦ L₂.map fun t₂ ↦ (t₁.1 * t₂.1, fun r u ↦ t₁.2 r u * t₂.2 r u),
      ?_, ?_⟩
    · intro t ht r
      rw [List.mem_flatMap] at ht
      obtain ⟨t₁, ht₁, ht'⟩ := ht
      rw [List.mem_map] at ht'
      obtain ⟨t₂, ht₂, rfl⟩ := ht'
      exact (hL₁c t₁ ht₁ r).mul (hL₂c t₂ ht₂ r)
    · intro x
      rw [mul_apply, hL₁e x, hL₂e x, list_sum_mul, list_sum_flatMap]
      congr 1
      refine List.map_congr_left fun t₁ _ ↦ ?_
      rw [list_mul_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun t₂ _ ↦ ?_
      simp only [Function.comp_def, Finset.prod_mul_distrib]
      ring

/-- Existence of a fixed nonnegative bump `χ ∈ C_c(ℝ)` for `O ∈ C_c(ℝ^k)` such that for every
`ε > 0`, `O` is approximated by a finite linear combination of compactly supported tensor products
within `ε * ∏ r, χ (x r)`. -/
theorem exists_bump_and_tensorSum_approx {k : ℕ} {O : (Fin k → ℝ) → ℝ}
    (hO_cont : Continuous O) (hO_supp : HasCompactSupport O) :
    ∃ χ : ℝ → ℝ,
      Continuous χ ∧ HasCompactSupport χ ∧ (∀ u, 0 ≤ χ u) ∧
      ∀ {ε : ℝ}, 0 < ε →
        ∃ L : List (ℝ × (Fin k → ℝ → ℝ)),
          (∀ t ∈ L, ∀ r, Continuous (t.2 r) ∧ HasCompactSupport (t.2 r)) ∧
          ∀ x : Fin k → ℝ,
            |O x - (L.map fun t ↦ t.1 * ∏ r : Fin k, t.2 r (x r)).sum| ≤
              ε * ∏ r : Fin k, χ (x r) := by
  obtain ⟨R₀, hR₀⟩ := hO_supp.isBounded.subset_closedBall (0 : Fin k → ℝ)
  set R : ℝ := max 1 R₀
  have hR : 1 ≤ R := le_max_left 1 R₀
  let χ : ℝ → ℝ := fun u ↦ max 0 (min 1 (R + 1 - |u|))
  have hχ_cont : Continuous χ := by
    dsimp only [χ]; fun_prop
  have hχ_nonneg : ∀ u, 0 ≤ χ u := fun u ↦ le_max_left 0 _
  have hχ_one : ∀ u, |u| ≤ R → χ u = 1 := fun u hu ↦ by
    dsimp only [χ]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hχ_zero : ∀ u, R + 1 ≤ |u| → χ u = 0 := fun u hu ↦ by
    dsimp only [χ]
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  have hχ_supp : HasCompactSupport χ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(R + 1)) (b := R + 1)) fun u hu ↦ ?_
    by_contra hnot
    exact hu (hχ_zero u (le_of_lt (not_le.mp fun h ↦ hnot (abs_le.mp h))))
  refine ⟨χ, hχ_cont, hχ_supp, hχ_nonneg, fun {ε} hε ↦ ?_⟩
  let A : Subalgebra ℝ C(Fin k → ℝ, ℝ) :=
    Algebra.adjoin ℝ (Set.range fun r : Fin k ↦
      (⟨fun x : Fin k → ℝ ↦ x r, continuous_apply r⟩ : C(Fin k → ℝ, ℝ)))
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hne : ∃ r : Fin k, x r ≠ y r := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    obtain ⟨r, hr⟩ := hne
    refine ⟨fun z ↦ z r, ⟨⟨fun z ↦ z r, continuous_apply r⟩,
      Algebra.subset_adjoin ⟨r, rfl⟩, rfl⟩, hr⟩
  let K : Set (Fin k → ℝ) := Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (-(R + 1)) (R + 1)
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨g, hgA, hg_approx⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      hsep ⟨O, hO_cont⟩ hK_compact hε
  obtain ⟨L₀, hL₀_cont, hL₀_eq⟩ := exists_tensor_list_of_mem_adjoin_coord hgA
  let L : List (ℝ × (Fin k → ℝ → ℝ)) := L₀.map fun t ↦ (t.1, fun r u ↦ χ u * t.2 r u)
  refine ⟨L, ?_, ?_⟩
  · intro t ht r
    rw [List.mem_map] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    exact ⟨hχ_cont.mul (hL₀_cont s hs r), hχ_supp.mul_right⟩
  · intro x
    have hL_eval : (L.map fun t ↦ t.1 * ∏ r : Fin k, t.2 r (x r)).sum =
        (∏ r : Fin k, χ (x r)) * g x := by
      rw [hL₀_eq x, list_mul_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun t _ ↦ ?_
      simp only [Function.comp_def, Finset.prod_mul_distrib]
      ring
    have hO_mul : O x = (∏ r : Fin k, χ (x r)) * O x := by
      by_cases hx : ∀ r : Fin k, |x r| ≤ R
      · have hprod : ∏ r : Fin k, χ (x r) = 1 :=
          Finset.prod_eq_one fun r _ ↦ hχ_one (x r) (hx r)
        rw [hprod, one_mul]
      · push Not at hx
        obtain ⟨r, hr⟩ := hx
        have hOx : O x = 0 := by
          by_contra hne
          have hmem : x ∈ Metric.closedBall (0 : Fin k → ℝ) R₀ := hR₀ (subset_tsupport O hne)
          rw [Metric.mem_closedBall, dist_zero_right] at hmem
          have hle : |x r| ≤ R₀ := by
            have := norm_le_pi_norm x r
            rw [Real.norm_eq_abs] at this
            exact this.trans hmem
          linarith [le_max_right (1 : ℝ) R₀]
        rw [hOx, mul_zero]
    rw [hL_eval]
    by_cases hxK : x ∈ K
    · have happrox : |O x - g x| ≤ ε := by
        have h := hg_approx x hxK
        rw [Real.norm_eq_abs, abs_sub_comm] at h
        exact h.le
      have hprod_nonneg : 0 ≤ ∏ r : Fin k, χ (x r) :=
        Finset.prod_nonneg fun r _ ↦ hχ_nonneg (x r)
      conv_lhs => rw [hO_mul]
      rw [← mul_sub, abs_mul, abs_of_nonneg hprod_nonneg, mul_comm ε]
      exact mul_le_mul_of_nonneg_left happrox hprod_nonneg
    · have hex : ∃ r : Fin k, R + 1 < |x r| := by
        by_contra hall
        push Not at hall
        exact hxK fun r _ ↦ abs_le.mp (hall r)
      obtain ⟨r, hr⟩ := hex
      have hprod_zero : ∏ s : Fin k, χ (x s) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r) (hχ_zero (x r) hr.le)
      have hOx : O x = 0 := by rw [hO_mul, hprod_zero, zero_mul]
      rw [hOx, hprod_zero, zero_mul, sub_zero, abs_zero, mul_zero]

/-- Stone--Weierstrass bump approximation: every `O ∈ C_c(ℝ^k)` (`k ≥ 1`) is uniformly approximated
by a finite linear combination of compactly supported tensor products with pointwise error bounded
by `ε * ∏ r, χ (x r)` for a nonnegative bump `χ ∈ C_c(ℝ)`. -/
theorem exists_tensorSum_approx_of_hasCompactSupport {k : ℕ} (hk : 1 ≤ k) {O : (Fin k → ℝ) → ℝ}
    (hO_cont : Continuous O) (hO_supp : HasCompactSupport O) {ε : ℝ} (hε : 0 < ε) :
    ∃ (χ : ℝ → ℝ) (L : List (ℝ × (Fin k → ℝ → ℝ))),
      Continuous χ ∧ HasCompactSupport χ ∧ (∀ u, 0 ≤ χ u) ∧
      (∀ t ∈ L, ∀ r, Continuous (t.2 r) ∧ HasCompactSupport (t.2 r)) ∧
      ∀ x : Fin k → ℝ,
        |O x - (L.map fun t ↦ t.1 * ∏ r : Fin k, t.2 r (x r)).sum| ≤
          ε * ∏ r : Fin k, χ (x r) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨χ, hχ_cont, hχ_supp, hχ_nonneg, happrox⟩ :=
    exists_bump_and_tensorSum_approx hO_cont hO_supp
  obtain ⟨L, hL_prop, hL_bound⟩ := happrox hε
  exact ⟨χ, L, hχ_cont, hχ_supp, hχ_nonneg, hL_prop, hL_bound⟩

end ProbabilityTheory
