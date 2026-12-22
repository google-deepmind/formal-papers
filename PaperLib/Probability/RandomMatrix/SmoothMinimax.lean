module

public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Smooth Log-Sum-Exp Minimax Approximations and Gaussian Integration by Parts

Smooth log-sum-exp approximations (`lseMax`, `softmin`, `smoothMinimax`) to finite minimax
values `inf'_i sup'_j Z_{i,j}`, their Gibbs probability weights, uniform approximation error
bounds, first-order derivatives, Hessian-weight algebraic identities, and a multivariate Gaussian
integration-by-parts identity for exponential tilts of `smoothMinimax`.

## Main declarations

* `ProbabilityTheory.lseMax`, `ProbabilityTheory.lseMaxWeight`:
  smooth log-sum-exp maximum and its Gibbs weights.
* `ProbabilityTheory.softmin`, `ProbabilityTheory.softminWeight`:
  smooth log-sum-exp minimum and its Gibbs weights.
* `ProbabilityTheory.smoothMinimax`, `ProbabilityTheory.smoothMinimaxWeight`:
  nested smooth minimax approximation and product Gibbs weights.
* `ProbabilityTheory.abs_smoothMinimax_sub_inf'_sup'_le`:
  uniform `α⁻¹ log |I| + β⁻¹ log |J|` approximation bound.
* `ProbabilityTheory.integral_smoothMinimax_exp_ibp_factor`:
  Gaussian integration-by-parts identity for `exp (-c * smoothMinimax α β (Z g))`.

## References

* Mihailo Stojnic, *Deep ReLU networks -- injectivity capacity upper bounds*, arXiv:2412.19677
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open TauCeti (measurePreserving_update_prod_pi)
open TauCeti.Probability
  (integrable_abs_gaussianReal integral_mul_eq_integral_deriv_gaussianReal)
open scoped BigOperators NNReal

namespace ProbabilityTheory

/-! ### 1. Smooth log-sum-exp maximum, softmin, and minimax -/

section SmoothMinimax

/-- Smooth log-sum-exp upper approximation to the finite maximum `sup'`. -/
def lseMax {J : Type*} [Fintype J] (β : ℝ) (g : J → ℝ) : ℝ :=
  β⁻¹ * Real.log (∑ j : J, Real.exp (β * g j))

/-- Definitional unfolding of `lseMax`. -/
theorem lseMax_def {J : Type*} [Fintype J] (β : ℝ) (g : J → ℝ) :
    lseMax β g = β⁻¹ * Real.log (∑ j : J, Real.exp (β * g j)) := by rfl

/-- Gibbs softmax probability weights associated with `lseMax`. -/
def lseMaxWeight {J : Type*} [Fintype J] (β : ℝ) (g : J → ℝ) (j : J) : ℝ :=
  Real.exp (β * g j) / ∑ l : J, Real.exp (β * g l)

/-- Definitional unfolding of `lseMaxWeight`. -/
theorem lseMaxWeight_def {J : Type*} [Fintype J] (β : ℝ) (g : J → ℝ) (j : J) :
    lseMaxWeight β g j = Real.exp (β * g j) / ∑ l : J, Real.exp (β * g l) := by rfl

private lemma lseMax_sum_pos {J : Type*} [Fintype J] [Nonempty J] (β : ℝ) (g : J → ℝ) :
    0 < ∑ j : J, Real.exp (β * g j) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- `lseMaxWeight` is nonnegative. -/
@[simp] theorem lseMaxWeight_nonneg {J : Type*} [Fintype J] [Nonempty J] (β : ℝ) (g : J → ℝ)
    (j : J) : 0 ≤ lseMaxWeight β g j :=
  div_nonneg (Real.exp_pos _).le (lseMax_sum_pos β g).le

/-- `lseMaxWeight` is at most `1`. -/
theorem lseMaxWeight_le_one {J : Type*} [Fintype J] [Nonempty J] (β : ℝ) (g : J → ℝ)
    (j : J) : lseMaxWeight β g j ≤ 1 :=
  (div_le_one (lseMax_sum_pos β g)).mpr
    (Finset.single_le_sum (f := fun l ↦ Real.exp (β * g l))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j))

/-- `lseMaxWeight` sums to `1`. -/
@[simp] theorem sum_lseMaxWeight {J : Type*} [Fintype J] [Nonempty J] (β : ℝ) (g : J → ℝ) :
    ∑ j : J, lseMaxWeight β g j = 1 := by
  simp only [lseMaxWeight_def, ← Finset.sum_div]; exact div_self (lseMax_sum_pos β g).ne'

lemma sup'_le_lseMax {J : Type*} [Fintype J] [Nonempty J] {β : ℝ} (hβ : 0 < β)
    (g : J → ℝ) : Finset.univ.sup' Finset.univ_nonempty g ≤ lseMax β g := by
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
  have hlog : β * g j₀ ≤ Real.log (∑ j : J, Real.exp (β * g j)) := by
    rw [← Real.log_exp (β * g j₀)]
    exact Real.log_le_log (Real.exp_pos _)
      (Finset.single_le_sum (f := fun l ↦ Real.exp (β * g l))
        (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j₀))
  rw [hj₀, lseMax_def, mul_comm β⁻¹]; exact (le_mul_inv_iff₀ hβ).mpr (by linarith)

lemma lseMax_le_sup'_add {J : Type*} [Fintype J] [Nonempty J] {β : ℝ} (hβ : 0 < β)
    (g : J → ℝ) :
    lseMax β g ≤
      Finset.univ.sup' Finset.univ_nonempty g + β⁻¹ * Real.log (Fintype.card J) := by
  set M := Finset.univ.sup' Finset.univ_nonempty g
  have hsum : ∑ j : J, Real.exp (β * g j) ≤ (Fintype.card J : ℝ) * Real.exp (β * M) := by
    calc ∑ j : J, Real.exp (β * g j)
        ≤ ∑ _j : J, Real.exp (β * M) := Finset.sum_le_sum fun j _ ↦
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.le_sup' g (Finset.mem_univ j))
            hβ.le)
      _ = (Fintype.card J : ℝ) * Real.exp (β * M) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (0 : ℝ) < Fintype.card J := Nat.cast_pos.mpr Fintype.card_pos
  have hlog : Real.log (∑ j : J, Real.exp (β * g j)) ≤ Real.log (Fintype.card J) + β * M :=
    (Real.log_le_log (lseMax_sum_pos β g) hsum).trans_eq <| by
      rw [Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [lseMax_def]
  calc β⁻¹ * Real.log (∑ j : J, Real.exp (β * g j))
      ≤ β⁻¹ * (Real.log (Fintype.card J) + β * M) :=
        mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hβ.le)
    _ = M + β⁻¹ * Real.log (Fintype.card J) := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul, add_comm]

/-- First-order derivative of `t ↦ lseMax β (fun j ↦ g j t)`. -/
theorem hasDerivAt_lseMax {J : Type*} [Fintype J] [Nonempty J] {β : ℝ} (hβ : 0 < β)
    {g : J → ℝ → ℝ} {g' : J → ℝ} {t : ℝ} (hg : ∀ j, HasDerivAt (g j) (g' j) t) :
    HasDerivAt (fun s ↦ lseMax β fun j ↦ g j s)
      (∑ j : J, lseMaxWeight β (fun l ↦ g l t) j * g' j) t := by
  have hsum : HasDerivAt (fun s ↦ ∑ j : J, Real.exp (β * g j s))
      (∑ j : J, Real.exp (β * g j t) * (β * g' j)) t :=
    HasDerivAt.fun_sum fun j _ ↦ (Real.hasDerivAt_exp _).comp t ((hg j).const_mul β)
  have hlog := (hsum.log (lseMax_sum_pos β (fun l ↦ g l t)).ne').const_mul β⁻¹
  have hval : β⁻¹ * ((∑ j : J, Real.exp (β * g j t) * (β * g' j)) /
        ∑ j : J, Real.exp (β * g j t)) =
      ∑ j : J, lseMaxWeight β (fun l ↦ g l t) j * g' j := by
    simp only [lseMaxWeight_def, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; have hβne : β ≠ 0 := hβ.ne'; field_simp
  exact hval ▸ hlog

/-- First-order derivative of `t ↦ lseMaxWeight β (fun l ↦ g l t) j`. -/
theorem hasDerivAt_lseMaxWeight {J : Type*} [Fintype J] [Nonempty J] (β : ℝ)
    {g : J → ℝ → ℝ} {g' : J → ℝ} {t : ℝ} (hg : ∀ l, HasDerivAt (g l) (g' l) t) (j : J) :
    HasDerivAt (fun s ↦ lseMaxWeight β (fun l ↦ g l s) j)
      (β * lseMaxWeight β (fun l ↦ g l t) j *
        (g' j - ∑ l : J, lseMaxWeight β (fun k ↦ g k t) l * g' l)) t := by
  have hnum : HasDerivAt (fun s ↦ Real.exp (β * g j s))
      (Real.exp (β * g j t) * (β * g' j)) t :=
    (Real.hasDerivAt_exp _).comp t ((hg j).const_mul β)
  have hden : HasDerivAt (fun s ↦ ∑ l : J, Real.exp (β * g l s))
      (∑ l : J, Real.exp (β * g l t) * (β * g' l)) t :=
    HasDerivAt.fun_sum fun l _ ↦ (Real.hasDerivAt_exp _).comp t ((hg l).const_mul β)
  set S : ℝ := ∑ l : J, Real.exp (β * g l t)
  set T : ℝ := ∑ l : J, Real.exp (β * g l t) * g' l
  have hS : S ≠ 0 := (lseMax_sum_pos β (fun l ↦ g l t)).ne'
  have hden_eq : ∑ l : J, Real.exp (β * g l t) * (β * g' l) = β * T := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hw_eq : ∑ l : J, lseMaxWeight β (fun k ↦ g k t) l * g' l = T / S := by
    simp only [lseMaxWeight_def, div_mul_eq_mul_div, ← Finset.sum_div, T, S]
  have hval : (Real.exp (β * g j t) * (β * g' j) * S -
        Real.exp (β * g j t) * ∑ l : J, Real.exp (β * g l t) * (β * g' l)) / S ^ 2 =
      β * lseMaxWeight β (fun l ↦ g l t) j *
        (g' j - ∑ l : J, lseMaxWeight β (fun k ↦ g k t) l * g' l) := by
    rw [hden_eq, hw_eq, lseMaxWeight_def]; change (Real.exp (β * g j t) * (β * g' j) * S -
      Real.exp (β * g j t) * (β * T)) / S ^ 2 =
      β * (Real.exp (β * g j t) / S) * (g' j - T / S)
    field_simp
  exact hval ▸ hnum.fun_div hden hS

/-- Smooth log-sum-exp lower approximation to the finite minimum `inf'`. -/
def softmin (α : ℝ) {I : Type*} [Fintype I] (f : I → ℝ) : ℝ :=
  -α⁻¹ * Real.log (∑ i : I, Real.exp (-α * f i))

/-- Definitional unfolding of `softmin`. -/
theorem softmin_def (α : ℝ) {I : Type*} [Fintype I] (f : I → ℝ) :
    softmin α f = -α⁻¹ * Real.log (∑ i : I, Real.exp (-α * f i)) := by rfl

lemma softmin_eq_neg_lseMax (α : ℝ) {I : Type*} [Fintype I] (f : I → ℝ) :
    softmin α f = -lseMax α (fun i ↦ -f i) := by
  simp [softmin_def, lseMax_def]

/-- Gibbs soft-minimum probability weights associated with `softmin`. -/
def softminWeight (α : ℝ) {I : Type*} [Fintype I] (f : I → ℝ) (i : I) : ℝ :=
  Real.exp (-α * f i) / ∑ k : I, Real.exp (-α * f k)

/-- Definitional unfolding of `softminWeight`. -/
theorem softminWeight_def (α : ℝ) {I : Type*} [Fintype I] (f : I → ℝ) (i : I) :
    softminWeight α f i = Real.exp (-α * f i) / ∑ k : I, Real.exp (-α * f k) := by rfl

lemma softminWeight_eq_lseMaxWeight (α : ℝ) {I : Type*} [Fintype I] (f : I → ℝ) (i : I) :
    softminWeight α f i = lseMaxWeight α (fun k ↦ -f k) i := by
  simp [softminWeight_def, lseMaxWeight_def]

/-- `softmin` weights are nonnegative. -/
@[simp] theorem softminWeight_nonneg (α : ℝ) {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ)
    (i : I) : 0 ≤ softminWeight α f i := by
  rw [softminWeight_eq_lseMaxWeight]; exact lseMaxWeight_nonneg α _ i

/-- `softmin` weights are at most `1`. -/
theorem softminWeight_le_one (α : ℝ) {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ)
    (i : I) : softminWeight α f i ≤ 1 := by
  rw [softminWeight_eq_lseMaxWeight]; exact lseMaxWeight_le_one α _ i

/-- `softmin` weights sum to `1`. -/
@[simp] theorem sum_softminWeight (α : ℝ) {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) :
    ∑ i : I, softminWeight α f i = 1 := by
  simp_rw [softminWeight_eq_lseMaxWeight]; exact sum_lseMaxWeight α _

private lemma neg_sup'_neg_eq_inf' {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) :
    -Finset.univ.sup' Finset.univ_nonempty (fun i ↦ -f i) =
      Finset.univ.inf' Finset.univ_nonempty f := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  refine le_antisymm ?_ ?_
  · rw [neg_le, hi₀]; exact Finset.le_sup' (fun i ↦ -f i) (Finset.mem_univ i₀)
  · rw [le_neg]
    exact Finset.sup'_le _ _ fun i _ ↦ neg_le_neg (Finset.inf'_le f (Finset.mem_univ i))

/-- `softmin` is bounded above by the exact minimum `inf'`. -/
theorem softmin_le_inf' {α : ℝ} (hα : 0 < α) {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) :
    softmin α f ≤ Finset.univ.inf' Finset.univ_nonempty f := by
  rw [softmin_eq_neg_lseMax, ← neg_sup'_neg_eq_inf']; exact neg_le_neg (sup'_le_lseMax hα _)

/-- `softmin` approximates the exact minimum `inf'` within `α⁻¹ * log |I|`. -/
theorem inf'_sub_le_softmin {α : ℝ} (hα : 0 < α) {I : Type*} [Fintype I] [Nonempty I]
    (f : I → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f - α⁻¹ * Real.log (Fintype.card I) ≤ softmin α f := by
  rw [softmin_eq_neg_lseMax, ← neg_sup'_neg_eq_inf']
  linarith [lseMax_le_sup'_add hα (fun i ↦ -f i)]

/-- Nested smooth log-sum-exp minimax approximation to `inf'_i sup'_j Z i j`. -/
def smoothMinimax (α β : ℝ) {I J : Type*} [Fintype I] [Fintype J] (Z : I → J → ℝ) : ℝ :=
  softmin α fun i ↦ lseMax β (Z i)

/-- Definitional unfolding of `smoothMinimax`. -/
theorem smoothMinimax_def (α β : ℝ) {I J : Type*} [Fintype I] [Fintype J] (Z : I → J → ℝ) :
    smoothMinimax α β Z = softmin α fun i ↦ lseMax β (Z i) := by rfl

/-- Product Gibbs minimax weights `u_i * q_{j|i}` associated with `smoothMinimax`. -/
def smoothMinimaxWeight (α β : ℝ) {I J : Type*} [Fintype I] [Fintype J]
    (Z : I → J → ℝ) (i : I) (j : J) : ℝ :=
  softminWeight α (fun i' ↦ lseMax β (Z i')) i * lseMaxWeight β (Z i) j

/-- Definitional unfolding of `smoothMinimaxWeight`. -/
theorem smoothMinimaxWeight_def (α β : ℝ) {I J : Type*} [Fintype I] [Fintype J]
    (Z : I → J → ℝ) (i : I) (j : J) :
    smoothMinimaxWeight α β Z i j =
      softminWeight α (fun i' ↦ lseMax β (Z i')) i * lseMaxWeight β (Z i) j := by rfl

/-- `smoothMinimaxWeight` is nonnegative. -/
@[simp] theorem smoothMinimaxWeight_nonneg (α β : ℝ) {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (Z : I → J → ℝ) (i : I) (j : J) :
    0 ≤ smoothMinimaxWeight α β Z i j :=
  mul_nonneg (softminWeight_nonneg α _ i) (lseMaxWeight_nonneg β (Z i) j)

/-- `smoothMinimaxWeight` is at most `1`. -/
theorem smoothMinimaxWeight_le_one (α β : ℝ) {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (Z : I → J → ℝ) (i : I) (j : J) :
    smoothMinimaxWeight α β Z i j ≤ 1 := by
  have hu : softminWeight α (fun i' ↦ lseMax β (Z i')) i ≤ 1 := by
    rw [softminWeight_eq_lseMaxWeight]; exact lseMaxWeight_le_one α _ i
  calc smoothMinimaxWeight α β Z i j
      = softminWeight α (fun i' ↦ lseMax β (Z i')) i * lseMaxWeight β (Z i) j := rfl
    _ ≤ 1 * 1 := mul_le_mul hu (lseMaxWeight_le_one β (Z i) j)
        (lseMaxWeight_nonneg β (Z i) j) zero_le_one
    _ = 1 := one_mul 1

/-- `smoothMinimaxWeight` sums to `1` over `I × J`. -/
@[simp] theorem sum_smoothMinimaxWeight (α β : ℝ) {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (Z : I → J → ℝ) :
    ∑ i : I, ∑ j : J, smoothMinimaxWeight α β Z i j = 1 := by
  simp only [smoothMinimaxWeight_def, ← Finset.mul_sum, sum_lseMaxWeight, mul_one,
    sum_softminWeight]

/-- Uniform error bound
`|smoothMinimax α β Z - inf'_i sup'_j Z i j| ≤ α⁻¹ log |I| + β⁻¹ log |J|`. -/
theorem abs_smoothMinimax_sub_inf'_sup'_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] (Z : I → J → ℝ) :
    |smoothMinimax α β Z - Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ Finset.univ.sup' Finset.univ_nonempty (Z i))| ≤
      α⁻¹ * Real.log (Fintype.card I) + β⁻¹ * Real.log (Fintype.card J) := by
  set M := Finset.univ.inf' Finset.univ_nonempty
    (fun i ↦ Finset.univ.sup' Finset.univ_nonempty (Z i))
  have h1 : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ lseMax β (Z i)) -
      α⁻¹ * Real.log (Fintype.card I) ≤ smoothMinimax α β Z := inf'_sub_le_softmin hα _
  have h2 : M ≤ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ lseMax β (Z i)) :=
    Finset.le_inf' _ _ fun i _ ↦ (sup'_le_lseMax hβ (Z i)).trans'
      (Finset.inf'_le (fun k ↦ Finset.univ.sup' Finset.univ_nonempty (Z k)) (Finset.mem_univ i))
  have h3 : smoothMinimax α β Z ≤ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ lseMax β (Z i)) :=
    softmin_le_inf' hα _
  have h4 : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ lseMax β (Z i)) ≤
      M + β⁻¹ * Real.log (Fintype.card J) := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i ↦ Finset.univ.sup' Finset.univ_nonempty (Z i))
    refine (Finset.inf'_le (fun i ↦ lseMax β (Z i)) (Finset.mem_univ i₀)).trans ?_
    rw [show M = Finset.univ.sup' Finset.univ_nonempty (Z i₀) from hi₀]
    exact lseMax_le_sup'_add hβ (Z i₀)
  have hca : 0 ≤ α⁻¹ * Real.log (Fintype.card I) := mul_nonneg (inv_nonneg.mpr hα.le)
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I)))
  have hcb : 0 ≤ β⁻¹ * Real.log (Fintype.card J) := mul_nonneg (inv_nonneg.mpr hβ.le)
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := J)))
  rw [abs_le]; constructor <;> linarith

/-- Lower bound `inf'_i sup'_j Z i j - (α⁻¹ log |I| + β⁻¹ log |J|) ≤ smoothMinimax α β Z`. -/
theorem inf'_sub_le_smoothMinimax {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] (Z : I → J → ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
        Finset.univ.sup' Finset.univ_nonempty (Z i)) -
      (α⁻¹ * Real.log (Fintype.card I) + β⁻¹ * Real.log (Fintype.card J)) ≤
      smoothMinimax α β Z := by
  have h := (abs_le.mp (abs_smoothMinimax_sub_inf'_sup'_le hα hβ Z)).1
  linarith

/-- Upper bound `smoothMinimax α β Z ≤ inf'_i sup'_j Z i j + β⁻¹ * log |J|`. -/
theorem smoothMinimax_le_inf'_add {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] (Z : I → J → ℝ) :
    smoothMinimax α β Z ≤
      (Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
        Finset.univ.sup' Finset.univ_nonempty (Z i)) + β⁻¹ * Real.log (Fintype.card J) := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : I ↦ Finset.univ.sup' Finset.univ_nonempty (Z i))
  refine (softmin_le_inf' hα _).trans <|
    (Finset.inf'_le (fun i : I ↦ lseMax β (Z i)) (Finset.mem_univ i₀)).trans ?_
  rw [hi₀]
  exact lseMax_le_sup'_add hβ (Z i₀)

end SmoothMinimax

/-! ### 2. Continuity, derivatives, and Gaussian integration by parts -/

section SmoothMinimaxCalculus

lemma continuous_lseMax {J X : Type*} [Fintype J] [Nonempty J] [TopologicalSpace X]
    (β : ℝ) {Z : X → J → ℝ} (hZ : ∀ j, Continuous (fun x ↦ Z x j)) :
    Continuous (fun x ↦ lseMax β (Z x)) := by
  simp only [lseMax_def]; fun_prop (disch := intro x; exact (lseMax_sum_pos β (Z x)).ne')

lemma continuous_lseMaxWeight {J X : Type*} [Fintype J] [Nonempty J] [TopologicalSpace X]
    (β : ℝ) {Z : X → J → ℝ} (hZ : ∀ j, Continuous (fun x ↦ Z x j)) (j : J) :
    Continuous (fun x ↦ lseMaxWeight β (Z x) j) := by
  simp only [lseMaxWeight_def]; fun_prop (disch := intro x; exact (lseMax_sum_pos β (Z x)).ne')

lemma continuous_softminWeight {I J X : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] [TopologicalSpace X]
    (α β : ℝ) {Z : X → I → J → ℝ} (hZ : ∀ i j, Continuous (fun x ↦ Z x i j)) (i : I) :
    Continuous (fun x ↦ softminWeight α (fun i' ↦ lseMax β (Z x i')) i) := by
  simp_rw [softminWeight_eq_lseMaxWeight]
  exact continuous_lseMaxWeight α (fun i' ↦ (continuous_lseMax β (hZ i')).neg) i

lemma continuous_smoothMinimax {I J X : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] [TopologicalSpace X]
    (α β : ℝ) {Z : X → I → J → ℝ} (hZ : ∀ i j, Continuous (fun x ↦ Z x i j)) :
    Continuous (fun x ↦ smoothMinimax α β (Z x)) := by
  simp_rw [smoothMinimax_def, softmin_eq_neg_lseMax]
  exact (continuous_lseMax α fun i ↦ (continuous_lseMax β (hZ i)).neg).neg

lemma continuous_smoothMinimaxWeight {I J X : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] [TopologicalSpace X]
    (α β : ℝ) {Z : X → I → J → ℝ} (hZ : ∀ i j, Continuous (fun x ↦ Z x i j)) (i : I) (j : J) :
    Continuous (fun x ↦ smoothMinimaxWeight α β (Z x) i j) :=
  (continuous_softminWeight α β hZ i).mul (continuous_lseMaxWeight β (hZ i) j)

/-- First-order derivative of `t ↦ softminWeight α (fun i' ↦ f i' t) i`. -/
theorem hasDerivAt_softminWeight (α : ℝ) {I : Type*} [Fintype I] [Nonempty I]
    {f : I → ℝ → ℝ} {f' : I → ℝ} {t : ℝ} (hf : ∀ i', HasDerivAt (f i') (f' i') t) (i : I) :
    HasDerivAt (fun s ↦ softminWeight α (fun i' ↦ f i' s) i)
      (-α * softminWeight α (fun i' ↦ f i' t) i *
        (f' i - ∑ i' : I, softminWeight α (fun k ↦ f k t) i' * f' i')) t := by
  have hwt := hasDerivAt_lseMaxWeight α (fun i' ↦ (hf i').neg) i
  have heq : (fun s ↦ softminWeight α (fun i' ↦ f i' s) i) =
      fun s ↦ lseMaxWeight α (fun i' ↦ (-f i') s) i := by
    funext s; exact softminWeight_eq_lseMaxWeight α (fun i' ↦ f i' s) i
  rw [heq]
  convert hwt using 1
  simp only [softminWeight_eq_lseMaxWeight, Pi.neg_apply, Finset.sum_neg_distrib,
    mul_neg, neg_mul]
  ring

lemma hasDerivAt_smoothMinimax {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {Z : ℝ → I → J → ℝ} {Z' : I → J → ℝ} {t : ℝ}
    (hZ : ∀ i j, HasDerivAt (fun s ↦ Z s i j) (Z' i j) t) :
    HasDerivAt (fun s ↦ smoothMinimax α β (Z s))
      (∑ i : I, ∑ j : J, smoothMinimaxWeight α β (Z t) i j * Z' i j) t := by
  have hS : ∀ i : I, HasDerivAt (fun s ↦ lseMax β (Z s i))
      (∑ j : J, lseMaxWeight β (Z t i) j * Z' i j) t :=
    fun i ↦ hasDerivAt_lseMax hβ (hZ i)
  have hneg : HasDerivAt (fun s ↦ lseMax α fun i ↦ -lseMax β (Z s i))
      (∑ i : I, lseMaxWeight α (fun k ↦ -lseMax β (Z t k)) i *
        (-(∑ j : J, lseMaxWeight β (Z t i) j * Z' i j))) t :=
    hasDerivAt_lseMax hα fun i ↦ (hS i).neg
  convert hneg.neg using 1
  · funext s; exact softmin_eq_neg_lseMax α _
  · simp only [← Finset.sum_neg_distrib, smoothMinimaxWeight_def,
      softminWeight_eq_lseMaxWeight, Finset.mul_sum, mul_neg, neg_neg, mul_assoc]

/-- First-order derivative of `t ↦ smoothMinimaxWeight α β (Z t) i j`. -/
theorem hasDerivAt_smoothMinimaxWeight {α β : ℝ} (hβ : 0 < β)
    {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {Z : ℝ → I → J → ℝ} {Z' : I → J → ℝ} {t : ℝ}
    (hZ : ∀ i j, HasDerivAt (fun s ↦ Z s i j) (Z' i j) t) (i : I) (j : J) :
    HasDerivAt (fun s ↦ smoothMinimaxWeight α β (Z s) i j)
      (β * smoothMinimaxWeight α β (Z t) i j *
          (Z' i j - ∑ j' : J, lseMaxWeight β (Z t i) j' * Z' i j') +
        α * smoothMinimaxWeight α β (Z t) i j *
          ((∑ i' : I, ∑ j' : J, smoothMinimaxWeight α β (Z t) i' j' * Z' i' j') -
            ∑ j' : J, lseMaxWeight β (Z t i) j' * Z' i j')) t := by
  have hS : ∀ i' : I, HasDerivAt (fun s ↦ lseMax β (Z s i'))
      (∑ j' : J, lseMaxWeight β (Z t i') j' * Z' i' j') t :=
    fun i' ↦ hasDerivAt_lseMax hβ (hZ i')
  have hu : HasDerivAt (fun s ↦ softminWeight α (fun i' ↦ lseMax β (Z s i')) i)
      (α * softminWeight α (fun i' ↦ lseMax β (Z t i')) i *
        ((-∑ j' : J, lseMaxWeight β (Z t i) j' * Z' i j') -
          ∑ i' : I, softminWeight α (fun k ↦ lseMax β (Z t k)) i' *
            (-∑ j' : J, lseMaxWeight β (Z t i') j' * Z' i' j'))) t := by
    have h := hasDerivAt_lseMaxWeight α (fun i' ↦ (hS i').neg) i
    change HasDerivAt (fun s ↦ lseMaxWeight α (fun l ↦ -lseMax β (Z s l)) i)
      (α * lseMaxWeight α (fun l ↦ -lseMax β (Z t l)) i *
        ((-∑ j' : J, lseMaxWeight β (Z t i) j' * Z' i j') -
          ∑ i' : I, lseMaxWeight α (fun k ↦ -lseMax β (Z t k)) i' *
            (-∑ j' : J, lseMaxWeight β (Z t i') j' * Z' i' j'))) t at h
    simp_rw [← softminWeight_eq_lseMaxWeight] at h
    exact h
  have hq : HasDerivAt (fun s ↦ lseMaxWeight β (Z s i) j)
      (β * lseMaxWeight β (Z t i) j *
        (Z' i j - ∑ j' : J, lseMaxWeight β (Z t i) j' * Z' i j')) t :=
    hasDerivAt_lseMaxWeight β (hZ i) j
  have hs1 : ∑ x : I, softminWeight α (fun k ↦ lseMax β (Z t k)) x *
      (-∑ j' : J, lseMaxWeight β (Z t x) j' * Z' x j') =
      -∑ x : I, ∑ j' : J, smoothMinimaxWeight α β (Z t) x j' * Z' x j' := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_neg, neg_inj, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j' _ ↦ by simp only [smoothMinimaxWeight_def]; ring
  have hfn : (fun s ↦ smoothMinimaxWeight α β (Z s) i j) =
      fun s ↦ softminWeight α (fun i' ↦ lseMax β (Z s i')) i * lseMaxWeight β (Z s i) j := rfl
  rw [hfn]; convert hu.mul hq using 1
  rw [hs1]; simp only [smoothMinimaxWeight_def]; ring

private lemma sum_mul_sq_sub {κ : Type*} [Fintype κ] (p : κ → ℝ) (hp : ∑ k : κ, p k = 1)
    (f : κ → ℝ) :
    ∑ k : κ, p k * f k ^ 2 - (∑ k : κ, p k * f k) ^ 2 =
      (1 / 2) * ∑ k : κ, ∑ k' : κ, p k * p k' * (f k - f k') ^ 2 := by
  have hexp (k k' : κ) : p k * p k' * (f k - f k') ^ 2 =
      (p k * p k' * f k ^ 2 + p k * p k' * f k' ^ 2) - 2 * ((p k * f k) * (p k' * f k')) := by ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ k : κ, ∑ k' : κ, p k * p k' * f k ^ 2 = ∑ k : κ, p k * f k ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [show ∑ k' : κ, p k * p k' * f k ^ 2 = p k * f k ^ 2 * ∑ k' : κ, p k' by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hp, mul_one]
  have h2 : ∑ k : κ, ∑ k' : κ, p k * p k' * f k' ^ 2 = ∑ k' : κ, p k' * f k' ^ 2 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k' _ ↦ by
      rw [show ∑ k : κ, p k * p k' * f k' ^ 2 = p k' * f k' ^ 2 * ∑ k : κ, p k by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hp, mul_one]
  have h3 : ∑ k : κ, ∑ k' : κ, 2 * ((p k * f k) * (p k' * f k')) =
      2 * (∑ k : κ, p k * f k) ^ 2 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
  rw [h1, h2, h3]; ring

private lemma sum_weighted_inner_identity {I J ι : Type*} [Fintype I] [Fintype J] [Fintype ι]
    (w : I → J → ℝ) (C : I → J → ι → ℝ) :
    ∑ a : ι, ∑ i : I, ∑ j : J, C i j a *
        (w i j * ∑ i' : I, ∑ j' : J, w i' j' * C i' j' a) =
      ∑ i : I, ∑ i' : I, ∑ j : J, ∑ j' : J,
        w i j * w i' j' * ∑ a : ι, C i j a * C i' j' a := by
  have hL : ∑ a : ι, ∑ i : I, ∑ j : J, C i j a *
        (w i j * ∑ i' : I, ∑ j' : J, w i' j' * C i' j' a) =
      ∑ a : ι, ∑ i : I, ∑ i' : I, ∑ j : J, ∑ j' : J,
        w i j * w i' j' * (C i j a * C i' j' a) := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    trans ∑ j : J, ∑ i' : I, ∑ j' : J, w i j * w i' j' * (C i j a * C i' j' a)
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j' _ ↦ by ring
    · exact Finset.sum_comm
  rw [hL, Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j' _ ↦ ?_
  exact (Finset.mul_sum Finset.univ (fun a ↦ C i j a * C i' j' a) (w i j * w i' j')).symm

private lemma sum_minimax_hessian_identity {I J ι : Type*} [Fintype I] [Fintype J] [Fintype ι]
    (u : I → ℝ) (hu : ∑ i : I, u i = 1)
    (q : I → J → ℝ) (hq : ∀ i : I, ∑ j : J, q i j = 1)
    (C : I → J → ι → ℝ) (α β : ℝ) :
    let w : I → J → ℝ := fun i j ↦ u i * q i j
    ∑ a : ι, ∑ i : I, ∑ j : J, C i j a *
        (β * w i j * (C i j a - ∑ j' : J, q i j' * C i j' a) +
          α * w i j * ((∑ i' : I, ∑ j' : J, w i' j' * C i' j' a) -
            ∑ j' : J, q i j' * C i j' a)) =
      ((α + β) / 2) * ∑ i : I, u i * ∑ j : J, ∑ j' : J, q i j * q i j' *
          ∑ a : ι, (C i j a - C i j' a) ^ 2 -
        (α / 2) * ∑ i : I, ∑ i' : I, ∑ j : J, ∑ j' : J, w i j * w i' j' *
          ∑ a : ι, (C i j a - C i' j' a) ^ 2 := by
  intro w
  let M : I → ι → ℝ := fun i a ↦ ∑ j : J, q i j * C i j a
  have hcross_a (a : ι) :
      (1 / 2) * ∑ i : I, ∑ i' : I, ∑ j : J, ∑ j' : J,
          w i j * w i' j' * (C i j a - C i' j' a) ^ 2 =
        ∑ i : I, u i * ∑ j : J, q i j * C i j a ^ 2 - (∑ i : I, u i * M i a) ^ 2 := by
    have hw_sum : ∑ p : I × J, w p.1 p.2 = 1 := by
      rw [Fintype.sum_prod_type]; simp only [w, ← Finset.mul_sum, hq, mul_one, hu]
    have hvar := sum_mul_sq_sub (fun p : I × J ↦ w p.1 p.2) hw_sum (fun p : I × J ↦ C p.1 p.2 a)
    simp only [Fintype.sum_prod_type] at hvar
    have hA : ∑ i : I, ∑ j : J, w i j * C i j a ^ 2 =
        ∑ i : I, u i * ∑ j : J, q i j * C i j a ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [w, mul_assoc]
    have hB : ∑ i : I, ∑ j : J, w i j * C i j a = ∑ i : I, u i * M i a :=
      Finset.sum_congr rfl fun i _ ↦ by simp [w, M, Finset.mul_sum, mul_assoc]
    have hC : ∑ i : I, ∑ j : J, ∑ i' : I, ∑ j' : J,
          w i j * w i' j' * (C i j a - C i' j' a) ^ 2 =
        ∑ i : I, ∑ i' : I, ∑ j : J, ∑ j' : J,
          w i j * w i' j' * (C i j a - C i' j' a) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    simpa only [hA, hB, hC] using hvar.symm
  have hLHS_a (a : ι) :
      ∑ i : I, ∑ j : J, C i j a *
          (β * w i j * (C i j a - M i a) +
            α * w i j * ((∑ i' : I, ∑ j' : J, w i' j' * C i' j' a) - M i a)) =
        ((α + β) / 2) * ∑ i : I, u i * ∑ j : J, ∑ j' : J,
            q i j * q i j' * (C i j a - C i j' a) ^ 2 -
          (α / 2) * ∑ i : I, ∑ i' : I, ∑ j : J, ∑ j' : J,
            w i j * w i' j' * (C i j a - C i' j' a) ^ 2 := by
    have hmean : ∑ i' : I, ∑ j' : J, w i' j' * C i' j' a = ∑ i' : I, u i' * M i' a :=
      Finset.sum_congr rfl fun i' _ ↦ by simp only [w, M, Finset.mul_sum, mul_assoc]
    rw [hmean]
    have hb : ∑ i : I, ∑ j : J, C i j a * (β * w i j * (C i j a - M i a)) =
        β * ∑ i : I, u i * (∑ j : J, q i j * C i j a ^ 2 - M i a ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc ∑ j : J, C i j a * (β * (u i * q i j) * (C i j a - M i a))
          = β * u i * ∑ j : J, (q i j * C i j a ^ 2 - q i j * C i j a * M i a) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = β * (u i * (∑ j : J, q i j * C i j a ^ 2 - M i a ^ 2)) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul]; simp only [M, sq, mul_assoc]
    have ha : ∑ i : I, ∑ j : J, C i j a * (α * w i j * ((∑ i' : I, u i' * M i' a) - M i a)) =
        α * ((∑ i : I, u i * M i a) ^ 2 - ∑ i : I, u i * M i a ^ 2) := by
      have hi (i : I) :
          ∑ j : J, C i j a * (α * w i j * ((∑ i' : I, u i' * M i' a) - M i a)) =
            α * (u i * M i a * (∑ i' : I, u i' * M i' a) - u i * M i a ^ 2) := by
        have hterm (j : J) :
            C i j a * (α * (u i * q i j) * ((∑ i' : I, u i' * M i' a) - M i a)) =
              (α * u i * ((∑ i' : I, u i' * M i' a) - M i a)) * (q i j * C i j a) := by ring
        simp_rw [w, hterm, ← Finset.mul_sum]
        dsimp only [M]; ring
      simp_rw [hi, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]
    have hsplit : ∑ i : I, ∑ j : J, C i j a *
          (β * w i j * (C i j a - M i a) + α * w i j * ((∑ i' : I, u i' * M i' a) - M i a)) =
        β * ∑ i : I, u i * (∑ j : J, q i j * C i j a ^ 2 - M i a ^ 2) +
          α * ((∑ i : I, u i * M i a) ^ 2 - ∑ i : I, u i * M i a ^ 2) := by
      rw [← hb, ← ha, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : ∑ i : I, u i * (∑ j : J, q i j * C i j a ^ 2 - M i a ^ 2) =
        (1 / 2) * ∑ i : I, u i * ∑ j : J, ∑ j' : J, q i j * q i j' * (C i j a - C i j' a) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [sum_mul_sq_sub (q i) (hq i) (fun j ↦ C i j a)]; ring
    have hsub : ∑ i : I, u i * (∑ j : J, q i j * C i j a ^ 2 - M i a ^ 2) =
        (∑ i : I, u i * ∑ j : J, q i j * C i j a ^ 2) - ∑ i : I, u i * M i a ^ 2 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hdiff : (∑ i : I, u i * M i a) ^ 2 - ∑ i : I, u i * M i a ^ 2 =
        (1 / 2) * ∑ i : I, u i * ∑ j : J, ∑ j' : J, q i j * q i j' * (C i j a - C i j' a) ^ 2 -
          (1 / 2) * ∑ i : I, ∑ i' : I, ∑ j : J, ∑ j' : J,
            w i j * w i' j' * (C i j a - C i' j' a) ^ 2 := by
      linarith [h2, hsub, hcross_a a]
    rw [hsplit, h2, hdiff]; ring
  have hsum : ∑ a : ι, ∑ i : I, ∑ j : J, C i j a *
        (β * w i j * (C i j a - M i a) +
          α * w i j * ((∑ i' : I, ∑ j' : J, w i' j' * C i' j' a) - M i a)) =
      ∑ a : ι, (((α + β) / 2) * ∑ i : I, u i * ∑ j : J, ∑ j' : J,
          q i j * q i j' * (C i j a - C i j' a) ^ 2 -
        (α / 2) * ∑ i : I, ∑ i' : I, ∑ j : J, ∑ j' : J,
          w i j * w i' j' * (C i j a - C i' j' a) ^ 2) :=
    Finset.sum_congr rfl fun a _ ↦ hLHS_a a
  rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  · refine congrArg (((α + β) / 2) * ·) ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum]; refine congrArg (u i * ·) ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j' _ ↦ ?_
    exact (Finset.mul_sum Finset.univ (fun a ↦ (C i j a - C i j' a) ^ 2) (q i j * q i j')).symm
  · refine congrArg ((α / 2) * ·) ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j' _ ↦ ?_
    exact (Finset.mul_sum Finset.univ (fun a ↦ (C i j a - C i' j' a) ^ 2) (w i j * w i' j')).symm

/-- Rewrites the coordinate-summed minimax Hessian quadratic form in terms of row-mean
differences `(M i a - M i' a)^2` and inner differences `(C i j a - C i j' a)^2`. -/
theorem smoothMinimax_hessian_eq_row_mean {I J ι : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] [Fintype ι]
    (α β : ℝ) (Z : I → J → ℝ) (C : I → J → ι → ℝ) :
    let u := softminWeight α fun i ↦ lseMax β (Z i)
    let q := fun i : I ↦ lseMaxWeight β (Z i)
    let w := smoothMinimaxWeight α β Z
    let M := fun i : I ↦ fun a : ι ↦ ∑ j : J, q i j * C i j a
    ((α + β) / 2) * ∑ i : I, u i * ∑ j : J, ∑ j' : J, q i j * q i j' *
        ∑ a : ι, (C i j a - C i j' a) ^ 2 -
      (α / 2) * ∑ i : I, ∑ i' : I, ∑ j : J, ∑ j' : J, w i j * w i' j' *
        ∑ a : ι, (C i j a - C i' j' a) ^ 2 =
    (1 / 2 : ℝ) * ∑ a : ι,
      (-(α * ∑ i : I, ∑ i' : I, u i * u i' * (M i a - M i' a) ^ 2) +
        β * ∑ i : I, u i * ∑ j : J, ∑ j' : J, q i j * q i j' * (C i j a - C i j' a) ^ 2) := by
  intro u q w M
  have hu : ∑ i : I, u i = 1 := sum_softminWeight α _
  have hq (i : I) : ∑ j : J, q i j = 1 := sum_lseMaxWeight β (Z i)
  have hw_sum : ∑ p : I × J, w p.1 p.2 = 1 := by
    rw [Fintype.sum_prod_type]; exact sum_smoothMinimaxWeight α β Z
  have ha_id (a : ι) :
      ((α + β) / 2) * ∑ i : I, u i * ∑ j : J, ∑ j' : J,
          q i j * q i j' * (C i j a - C i j' a) ^ 2 -
        (α / 2) * ∑ i : I, ∑ i' : I, ∑ j : J, ∑ j' : J,
          w i j * w i' j' * (C i j a - C i' j' a) ^ 2 =
      (1 / 2 : ℝ) *
        (-(α * ∑ i : I, ∑ i' : I, u i * u i' * (M i a - M i' a) ^ 2) +
          β * ∑ i : I, u i * ∑ j : J, ∑ j' : J, q i j * q i j' * (C i j a - C i j' a) ^ 2) := by
    have hcross : (1 / 2) * ∑ i : I, ∑ i' : I, ∑ j : J, ∑ j' : J,
          w i j * w i' j' * (C i j a - C i' j' a) ^ 2 =
        ∑ i : I, u i * ∑ j : J, q i j * C i j a ^ 2 - (∑ i : I, u i * M i a) ^ 2 := by
      have hvar := sum_mul_sq_sub (fun p : I × J ↦ w p.1 p.2) hw_sum (fun p : I × J ↦ C p.1 p.2 a)
      simp only [Fintype.sum_prod_type] at hvar
      have hA : ∑ i : I, ∑ j : J, w i j * C i j a ^ 2 =
          ∑ i : I, u i * ∑ j : J, q i j * C i j a ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
            simp [w, smoothMinimaxWeight_def, u, q, mul_assoc]
      have hB : ∑ i : I, ∑ j : J, w i j * C i j a = ∑ i : I, u i * M i a :=
        Finset.sum_congr rfl fun i _ ↦ by
          simp [w, smoothMinimaxWeight_def, u, q, M, Finset.mul_sum, mul_assoc]
      have hC : ∑ i : I, ∑ j : J, ∑ i' : I, ∑ j' : J,
            w i j * w i' j' * (C i j a - C i' j' a) ^ 2 =
          ∑ i : I, ∑ i' : I, ∑ j : J, ∑ j' : J,
            w i j * w i' j' * (C i j a - C i' j' a) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      simpa only [hA, hB, hC] using hvar.symm
    have hrow : (1 / 2) * ∑ i : I, u i * ∑ j : J, ∑ j' : J,
          q i j * q i j' * (C i j a - C i j' a) ^ 2 =
        (∑ i : I, u i * ∑ j : J, q i j * C i j a ^ 2) - ∑ i : I, u i * M i a ^ 2 := by
      have hi (i : I) : u i * (∑ j : J, q i j * C i j a ^ 2 - M i a ^ 2) =
          (1 / 2) * (u i * ∑ j : J, ∑ j' : J, q i j * q i j' * (C i j a - C i j' a) ^ 2) := by
        rw [sum_mul_sq_sub (q i) (hq i) (fun j ↦ C i j a)]; ring
      have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hi i
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
      exact hsum.symm
    have hM : (1 / 2) * ∑ i : I, ∑ i' : I, u i * u i' * (M i a - M i' a) ^ 2 =
        ∑ i : I, u i * M i a ^ 2 - (∑ i : I, u i * M i a) ^ 2 :=
      (sum_mul_sq_sub u hu (fun i ↦ M i a)).symm
    have hdiff : (∑ i : I, u i * ∑ j : J, ∑ j' : J,
          q i j * q i j' * (C i j a - C i j' a) ^ 2) -
        (∑ i : I, ∑ i' : I, ∑ j : J, ∑ j' : J,
          w i j * w i' j' * (C i j a - C i' j' a) ^ 2) =
        -(∑ i : I, ∑ i' : I, u i * u i' * (M i a - M i' a) ^ 2) := by linarith
    have hcomb : ((α + β) / 2) * (∑ i : I, u i * ∑ j : J, ∑ j' : J,
          q i j * q i j' * (C i j a - C i j' a) ^ 2) -
        (α / 2) * (∑ i : I, ∑ i' : I, ∑ j : J, ∑ j' : J,
          w i j * w i' j' * (C i j a - C i' j' a) ^ 2) =
      (α / 2) * ((∑ i : I, u i * ∑ j : J, ∑ j' : J,
          q i j * q i j' * (C i j a - C i j' a) ^ 2) -
        (∑ i : I, ∑ i' : I, ∑ j : J, ∑ j' : J,
          w i j * w i' j' * (C i j a - C i' j' a) ^ 2)) +
      (β / 2) * ∑ i : I, u i * ∑ j : J, ∑ j' : J,
          q i j * q i j' * (C i j a - C i j' a) ^ 2 := by ring
    rw [hcomb, hdiff]; ring
  have hL1 : ∑ i : I, u i * ∑ j : J, ∑ j' : J, q i j * q i j' *
        ∑ a : ι, (C i j a - C i j' a) ^ 2 =
      ∑ a : ι, ∑ i : I, u i * ∑ j : J, ∑ j' : J, q i j * q i j' * (C i j a - C i j' a) ^ 2 := by
    calc ∑ i : I, u i * ∑ j : J, ∑ j' : J, q i j * q i j' *
            ∑ a : ι, (C i j a - C i j' a) ^ 2
        = ∑ i : I, u i * ∑ j : J, ∑ a : ι, ∑ j' : J,
            q i j * q i j' * (C i j a - C i j' a) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ congrArg (u i * ·) ?_
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ i : I, ∑ a : ι, u i * ∑ j : J, ∑ j' : J,
            q i j * q i j' * (C i j a - C i j' a) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm, Finset.mul_sum]
      _ = _ := Finset.sum_comm
  have hL2 : ∑ i : I, ∑ i' : I, ∑ j : J, ∑ j' : J, w i j * w i' j' *
        ∑ a : ι, (C i j a - C i' j' a) ^ 2 =
      ∑ a : ι, ∑ i : I, ∑ i' : I, ∑ j : J, ∑ j' : J,
        w i j * w i' j' * (C i j a - C i' j' a) ^ 2 := by
    calc ∑ i : I, ∑ i' : I, ∑ j : J, ∑ j' : J, w i j * w i' j' *
            ∑ a : ι, (C i j a - C i' j' a) ^ 2
        = ∑ i : I, ∑ i' : I, ∑ j : J, ∑ a : ι, ∑ j' : J,
            w i j * w i' j' * (C i j a - C i' j' a) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦
            Finset.sum_congr rfl fun j _ ↦ ?_
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ i : I, ∑ i' : I, ∑ a : ι, ∑ j : J, ∑ j' : J,
            w i j * w i' j' * (C i j a - C i' j' a) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ Finset.sum_comm
      _ = ∑ i : I, ∑ a : ι, ∑ i' : I, ∑ j : J, ∑ j' : J,
            w i j * w i' j' * (C i j a - C i' j' a) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hL1, hL2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ ha_id a

/-- Bilinear symmetry identity rewriting the Gaussian integration-by-parts gradient form in
terms of squared differences `(M i - M i')^2` and `(C i j - C i j')^2`. -/
theorem smoothMinimax_ibp_bilinear_identity {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (α β : ℝ) (Z : I → J → ℝ) (C : I → J → ℝ) :
    let u := softminWeight α fun i ↦ lseMax β (Z i)
    let q := fun i : I ↦ lseMaxWeight β (Z i)
    let M := fun i : I ↦ ∑ j : J, q i j * C i j
    let Mbar := ∑ i : I, u i * M i
    ∑ i : I, ∑ j : J, C i j *
      ((-α * u i * (M i - Mbar)) * q i j + u i * (β * q i j * (C i j - M i))) =
    (1 / 2 : ℝ) *
      (-(α * ∑ i : I, ∑ i' : I, u i * u i' * (M i - M i') ^ 2) +
        β * ∑ i : I, u i * ∑ j : J, ∑ j' : J, q i j * q i j' * (C i j - C i j') ^ 2) := by
  intro u q M Mbar
  have hid := sum_minimax_hessian_identity u (sum_softminWeight α _)
    q (fun i ↦ sum_lseMaxWeight β _) (fun i j (_ : Unit) ↦ C i j) α β
  have hrow := smoothMinimax_hessian_eq_row_mean α β Z (fun i j (_ : Unit) ↦ C i j)
  dsimp only at hid hrow
  simp only [Fintype.sum_unique] at hid hrow
  rw [← hrow]
  refine Eq.trans ?_ hid
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hM : ∑ i' : I, ∑ j' : J, (u i' * q i' j') * C i' j' = Mbar := by
    dsimp only [Mbar, M]; refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j' _ ↦ mul_assoc _ _ _
  rw [hM]; dsimp only [M, smoothMinimaxWeight_def, u, q]; ring

private lemma gordon_pair_sq_expand {I J ι : Type*} [Fintype J] [Fintype ι]
    (p : I → J → ℝ) (C : I → J → ι → ℝ) (u u' : I) :
    ∑ c : ι, (∑ v : J, p u v * C u v c - ∑ v' : J, p u' v' * C u' v' c) ^ 2 =
      (∑ v : J, ∑ v' : J, p u v * p u v' * ∑ c : ι, C u v c * C u v' c) +
      (∑ v : J, ∑ v' : J, p u' v * p u' v' * ∑ c : ι, C u' v c * C u' v' c) -
      2 * ∑ v : J, ∑ v' : J, p u v * p u' v' * ∑ c : ι, C u v c * C u' v' c := by
  have hsq_c (c : ι) :
      (∑ v : J, p u v * C u v c - ∑ v' : J, p u' v' * C u' v' c) ^ 2 =
      (∑ v : J, p u v * C u v c) ^ 2 + (∑ v' : J, p u' v' * C u' v' c) ^ 2 -
        2 * ((∑ v : J, p u v * C u v c) * (∑ v' : J, p u' v' * C u' v' c)) := by ring
  have hprod (w w' : I) (c : ι) :
      (∑ v : J, p w v * C w v c) * (∑ v' : J, p w' v' * C w' v' c) =
      ∑ v : J, ∑ v' : J, p w v * p w' v' * (C w v c * C w' v' c) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v' _ ↦ by ring
  have hsq_prod (w : I) (c : ι) :
      (∑ v : J, p w v * C w v c) ^ 2 =
      ∑ v : J, ∑ v' : J, p w v * p w v' * (C w v c * C w v' c) := by rw [sq, hprod]
  have hswap_sum (w w' : I) :
      (∑ c : ι, ∑ v : J, ∑ v' : J, p w v * p w' v' * (C w v c * C w' v' c)) =
      ∑ v : J, ∑ v' : J, p w v * p w' v' * ∑ c : ι, C w v c * C w' v' c := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v' _ ↦ ?_
    rw [Finset.mul_sum]
  simp_rw [hsq_c, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hsq_prod, hprod, hswap_sum]

/-- Quadratic form comparison under Gordon's variance and increment inequalities. -/
theorem smoothMinimax_quadratic_comparison {I J ι₁ ι₂ : Type*} [Fintype I] [Fintype J]
    [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ)
    (hdiag : ∀ u v, ∑ a : ι₁, A u v a ^ 2 = ∑ b : ι₂, B u v b ^ 2)
    (hsame : ∀ u v₁ v₂, ∑ b : ι₂, (B u v₁ b - B u v₂ b) ^ 2 ≤
      ∑ a : ι₁, (A u v₁ a - A u v₂ a) ^ 2)
    (hdiff : ∀ u₁ u₂ v₁ v₂, u₁ ≠ u₂ →
      ∑ a : ι₁, (A u₁ v₁ a - A u₂ v₂ a) ^ 2 ≤ ∑ b : ι₂, (B u₁ v₁ b - B u₂ v₂ b) ^ 2)
    (q : I → ℝ) (hq : ∀ u, 0 ≤ q u) (p : I → J → ℝ) (hp : ∀ u v, 0 ≤ p u v) :
    (∑ a : ι₁, ∑ u : I, ∑ u' : I,
        q u * q u' * (∑ v : J, p u v * A u v a - ∑ v' : J, p u' v' * A u' v' a) ^ 2) ≤
      (∑ b : ι₂, ∑ u : I, ∑ u' : I,
        q u * q u' * (∑ v : J, p u v * B u v b - ∑ v' : J, p u' v' * B u' v' b) ^ 2) ∧
    (∀ u : I,
      (∑ b : ι₂, ∑ v : J, ∑ v' : J, p u v * p u v' * (B u v b - B u v' b) ^ 2) ≤
        (∑ a : ι₁, ∑ v : J, ∑ v' : J, p u v * p u v' * (A u v a - A u v' a) ^ 2)) := by
  refine ⟨?_, ?_⟩
  · have hinner_same (u : I) (v v' : J) :
        ∑ a : ι₁, A u v a * A u v' a ≤ ∑ b : ι₂, B u v b * B u v' b := by
      have hd1 := hdiag u v; have hd2 := hdiag u v'; have hsub := hsame u v v'
      have hexpA : ∑ a : ι₁, (A u v a - A u v' a) ^ 2 =
          ∑ a : ι₁, A u v a ^ 2 + ∑ a : ι₁, A u v' a ^ 2 -
            2 * ∑ a : ι₁, A u v a * A u v' a := by
        have ht (a : ι₁) : (A u v a - A u v' a) ^ 2 =
            A u v a ^ 2 + A u v' a ^ 2 - 2 * (A u v a * A u v' a) := by ring
        simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hexpB : ∑ b : ι₂, (B u v b - B u v' b) ^ 2 =
          ∑ b : ι₂, B u v b ^ 2 + ∑ b : ι₂, B u v' b ^ 2 -
            2 * ∑ b : ι₂, B u v b * B u v' b := by
        have ht (b : ι₂) : (B u v b - B u v' b) ^ 2 =
            B u v b ^ 2 + B u v' b ^ 2 - 2 * (B u v b * B u v' b) := by ring
        simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith
    have hinner_diff {u u' : I} (hu : u ≠ u') (v v' : J) :
        ∑ b : ι₂, B u v b * B u' v' b ≤ ∑ a : ι₁, A u v a * A u' v' a := by
      have hd1 := hdiag u v; have hd2 := hdiag u' v'; have hsub := hdiff u u' v v' hu
      have hexpA : ∑ a : ι₁, (A u v a - A u' v' a) ^ 2 =
          ∑ a : ι₁, A u v a ^ 2 + ∑ a : ι₁, A u' v' a ^ 2 -
            2 * ∑ a : ι₁, A u v a * A u' v' a := by
        have ht (a : ι₁) : (A u v a - A u' v' a) ^ 2 =
            A u v a ^ 2 + A u' v' a ^ 2 - 2 * (A u v a * A u' v' a) := by ring
        simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hexpB : ∑ b : ι₂, (B u v b - B u' v' b) ^ 2 =
          ∑ b : ι₂, B u v b ^ 2 + ∑ b : ι₂, B u' v' b ^ 2 -
            2 * ∑ b : ι₂, B u v b * B u' v' b := by
        have ht (b : ι₂) : (B u v b - B u' v' b) ^ 2 =
            B u v b ^ 2 + B u' v' b ^ 2 - 2 * (B u v b * B u' v' b) := by ring
        simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith
    have hswapA :
        (∑ a : ι₁, ∑ u : I, ∑ u' : I,
          q u * q u' * (∑ v : J, p u v * A u v a - ∑ v' : J, p u' v' * A u' v' a) ^ 2) =
        ∑ u : I, ∑ u' : I, q u * q u' *
          ∑ a : ι₁, (∑ v : J, p u v * A u v a - ∑ v' : J, p u' v' * A u' v' a) ^ 2 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u' _ ↦ ?_; rw [Finset.mul_sum]
    have hswapB :
        (∑ b : ι₂, ∑ u : I, ∑ u' : I,
          q u * q u' * (∑ v : J, p u v * B u v b - ∑ v' : J, p u' v' * B u' v' b) ^ 2) =
        ∑ u : I, ∑ u' : I, q u * q u' *
          ∑ b : ι₂, (∑ v : J, p u v * B u v b - ∑ v' : J, p u' v' * B u' v' b) ^ 2 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u' _ ↦ ?_; rw [Finset.mul_sum]
    rw [hswapA, hswapB]
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun u' _ ↦ ?_
    by_cases hu : u = u'
    · subst hu; simp
    · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hq u) (hq u'))
      rw [gordon_pair_sq_expand p A u u', gordon_pair_sq_expand p B u u']
      have h1 : (∑ v : J, ∑ v' : J, p u v * p u v' * ∑ a : ι₁, A u v a * A u v' a) ≤
          ∑ v : J, ∑ v' : J, p u v * p u v' * ∑ b : ι₂, B u v b * B u v' b :=
        Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun v' _ ↦
          mul_le_mul_of_nonneg_left (hinner_same u v v') (mul_nonneg (hp u v) (hp u v'))
      have h2 : (∑ v : J, ∑ v' : J, p u' v * p u' v' * ∑ a : ι₁, A u' v a * A u' v' a) ≤
          ∑ v : J, ∑ v' : J, p u' v * p u' v' * ∑ b : ι₂, B u' v b * B u' v' b :=
        Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun v' _ ↦
          mul_le_mul_of_nonneg_left (hinner_same u' v v') (mul_nonneg (hp u' v) (hp u' v'))
      have h3 : (∑ v : J, ∑ v' : J, p u v * p u' v' * ∑ b : ι₂, B u v b * B u' v' b) ≤
          ∑ v : J, ∑ v' : J, p u v * p u' v' * ∑ a : ι₁, A u v a * A u' v' a :=
        Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun v' _ ↦
          mul_le_mul_of_nonneg_left (hinner_diff hu v v') (mul_nonneg (hp u v) (hp u' v'))
      linarith
  · intro u
    have hswapB :
        (∑ b : ι₂, ∑ v : J, ∑ v' : J, p u v * p u v' * (B u v b - B u v' b) ^ 2) =
        ∑ v : J, ∑ v' : J, p u v * p u v' * ∑ b : ι₂, (B u v b - B u v' b) ^ 2 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v' _ ↦ ?_; rw [Finset.mul_sum]
    have hswapA :
        (∑ a : ι₁, ∑ v : J, ∑ v' : J, p u v * p u v' * (A u v a - A u v' a) ^ 2) =
        ∑ v : J, ∑ v' : J, p u v * p u v' * ∑ a : ι₁, (A u v a - A u v' a) ^ 2 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v' _ ↦ ?_; rw [Finset.mul_sum]
    rw [hswapA, hswapB]
    exact Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun v' _ ↦
      mul_le_mul_of_nonneg_left (hsame u v v') (mul_nonneg (hp u v) (hp u v'))

private lemma integrable_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (a : ι) :
    Integrable (fun x : ι → ℝ ↦ |x a|) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  ((measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a).integrable_comp
    (integrable_abs_gaussianReal 0 1).aestronglyMeasurable).mpr (integrable_abs_gaussianReal 0 1)

lemma integrable_linear_pi_gaussianReal {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    Integrable (fun x : ι → ℝ ↦ |∑ a : ι, c a * x a|)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  refine (integrable_finsetSum Finset.univ fun a _ ↦
      (integrable_eval_pi_gaussianReal a).const_mul |c a|).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)

lemma integrable_exp_sum_abs_pi_gaussianReal {ι : Type*} [Fintype ι] (K : ℝ) :
    Integrable (fun x : ι → ℝ ↦ Real.exp (K * ∑ a : ι, |x a|))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have h1 : Integrable (fun t : ℝ ↦ Real.exp (K * |t|)) (gaussianReal 0 1) := by
    refine ((integrable_exp_mul_gaussianReal K).add (integrable_exp_mul_gaussianReal (-K))).mono'
      (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]; exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos ht]; simp only [mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hprod := Integrable.fintype_prod (μ := fun _ : ι ↦ gaussianReal 0 1) (fun _ ↦ h1)
  refine hprod.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [Finset.mul_sum, Real.exp_sum]

lemma abs_sum_smoothMinimaxWeight_le {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (α β : ℝ) (Z : I → J → ℝ) (f : I → J → ℝ) :
    |∑ i : I, ∑ j : J, smoothMinimaxWeight α β Z i j * f i j| ≤ ∑ i : I, ∑ j : J, |f i j| :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul, abs_of_nonneg (smoothMinimaxWeight_nonneg _ _ _ _ _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (smoothMinimaxWeight_le_one _ _ _ _ _)

private lemma abs_add_abs_sub_le (a b : ℝ) : |a| ≤ |a - b| + |b| := by
  calc |a| = |(a - b) + b| := by ring_nf
    _ ≤ |a - b| + |b| := abs_add_le _ _

private lemma abs_coord_le_exp_sum_abs {ι : Type*} [Fintype ι] (x : ι → ℝ) (a : ι) :
    |x a| ≤ Real.exp (1 * ∑ a' : ι, |x a'|) := by
  rw [one_mul]
  exact (le_add_of_nonneg_right zero_le_one).trans <| (Real.add_one_le_exp |x a|).trans <|
    Real.exp_le_exp.mpr (Finset.single_le_sum (f := fun a' ↦ |x a'|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a))

private lemma hasDerivAt_linear_update {I J ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : I → J → ι → ℝ) (y : I → J → ℝ) (s : ℝ) (g : ι → ℝ) (a : ι) (t : ℝ) (i' : I) (j' : J) :
    HasDerivAt (fun (v : ℝ) ↦ s * (∑ a' : ι, C i' j' a' * Function.update g a v a') + y i' j')
      (s * C i' j' a) t := by
  classical
  have hdecomp (v : ℝ) : ∑ a' : ι, C i' j' a' * Function.update g a v a' =
      C i' j' a * v + ∑ a' ∈ Finset.univ.erase a, C i' j' a' * g a' := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Function.update_self]
    exact congrArg _ (Finset.sum_congr rfl fun a' ha' ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase ha')])
  have hsum : HasDerivAt (fun (v : ℝ) ↦ ∑ a' : ι, C i' j' a' * Function.update g a v a')
      (C i' j' a) t := by
    simp_rw [hdecomp]
    simpa using ((hasDerivAt_id t).const_mul (C i' j' a)).add_const
      (∑ a' ∈ Finset.univ.erase a, C i' j' a' * g a')
  exact (hsum.const_mul s).add_const (y i' j')

private def minimaxIbpDeriv {I J ι : Type*} [Fintype I] [Fintype J] [Fintype ι]
    (C : I → J → ι → ℝ) (y : I → J → ℝ) (s α β c : ℝ) (g : ι → ℝ) (i : I) (j : J) (a : ι) : ℝ :=
  let Z : I → J → ℝ := fun i' j' ↦ s * (∑ a' : ι, C i' j' a' * g a') + y i' j'
  let w := smoothMinimaxWeight α β Z
  Real.exp (-c * smoothMinimax α β Z) * s *
    (β * w i j * (C i j a - ∑ j' : J, lseMaxWeight β (Z i) j' * C i j' a) +
      α * w i j * ((∑ i' : I, ∑ j' : J, w i' j' * C i' j' a) -
        ∑ j' : J, lseMaxWeight β (Z i) j' * C i j' a) -
      c * w i j * ∑ i' : I, ∑ j' : J, w i' j' * C i' j' a)

/-- Gaussian integration-by-parts identity for exponential tilts of `smoothMinimax`. -/
theorem integral_smoothMinimax_exp_ibp_factor {I J ι : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] [Fintype ι]
    (C : I → J → ι → ℝ) (y : I → J → ℝ) (s α β c : ℝ) (hα : 0 < α) (hβ : 0 < β) (hc : 0 ≤ c) :
    let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
    let Z : (ι → ℝ) → I → J → ℝ := fun g i j ↦ s * (∑ a : ι, C i j a * g a) + y i j
    ∫ g, Real.exp (-c * smoothMinimax α β (Z g)) *
        (∑ i : I, ∑ j : J, ∑ a : ι, C i j a * (g a * smoothMinimaxWeight α β (Z g) i j)) ∂μ =
      ∫ g, Real.exp (-c * smoothMinimax α β (Z g)) * s * (
        ((α + β) / 2) * ∑ i : I, softminWeight α (fun i' ↦ lseMax β (Z g i')) i *
          ∑ j : J, ∑ j' : J, lseMaxWeight β (Z g i) j * lseMaxWeight β (Z g i) j' *
            ∑ a : ι, (C i j a - C i j' a) ^ 2 -
        (α / 2) * ∑ i : I, ∑ i' : I, ∑ j : J, ∑ j' : J,
          smoothMinimaxWeight α β (Z g) i j * smoothMinimaxWeight α β (Z g) i' j' *
            ∑ a : ι, (C i j a - C i' j' a) ^ 2 -
        c * ∑ i : I, ∑ i' : I, ∑ j : J, ∑ j' : J,
          smoothMinimaxWeight α β (Z g) i j * smoothMinimaxWeight α β (Z g) i' j' *
            ∑ a : ι, C i j a * C i' j' a) ∂μ := by
  classical
  intro μ Z
  have hZ_cont (i : I) (j : J) : Continuous (fun g : ι → ℝ ↦ Z g i j) := by dsimp [Z]; fun_prop
  let q : (ι → ℝ) → I → J → ℝ := fun g i j ↦ lseMaxWeight β (Z g i) j
  let w : (ι → ℝ) → I → J → ℝ := fun g i j ↦ smoothMinimaxWeight α β (Z g) i j
  let E : (ι → ℝ) → ℝ := fun g ↦ Real.exp (-c * smoothMinimax α β (Z g))
  have hq_cont := fun i j ↦ continuous_lseMaxWeight β (hZ_cont i) j
  have hw_cont := fun i j ↦ continuous_smoothMinimaxWeight α β hZ_cont i j
  have hE_cont : Continuous E :=
    continuous_exp.comp (continuous_const.mul (continuous_smoothMinimax α β hZ_cont))
  let C₀ : ℝ := α⁻¹ * Real.log (Fintype.card I) + β⁻¹ * Real.log (Fintype.card J)
  let M_C : ℝ := ∑ i : I, ∑ j : J, ∑ a : ι, |C i j a|
  let M_y : ℝ := ∑ i : I, ∑ j : J, |y i j|
  have hZ_bdd (g : ι → ℝ) :
      ∑ i : I, ∑ j : J, |Z g i j| ≤ |s| * M_C * (∑ a : ι, |g a|) + M_y := by
    calc ∑ i : I, ∑ j : J, |Z g i j|
        ≤ ∑ i : I, ∑ j : J, (|s| * (∑ a : ι, |C i j a| * |g a|) + |y i j|) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl); rw [abs_mul]
            exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq
              (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)) (abs_nonneg _)
      _ = |s| * (∑ i : I, ∑ j : J, ∑ a : ι, |C i j a| * |g a|) + M_y := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, M_y]
      _ ≤ |s| * (M_C * ∑ a' : ι, |g a'|) + M_y := by
          gcongr
          calc ∑ i : I, ∑ j : J, ∑ a : ι, |C i j a| * |g a|
              ≤ ∑ i : I, ∑ j : J, ∑ a : ι, |C i j a| * (∑ a' : ι, |g a'|) :=
                Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
                  Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
                    (Finset.single_le_sum (f := fun a' ↦ |g a'|)
                      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)) (abs_nonneg _)
            _ = M_C * ∑ a' : ι, |g a'| := by simp only [← Finset.sum_mul, M_C]
      _ = |s| * M_C * (∑ a : ι, |g a|) + M_y := by ring
  have hE_bdd (g : ι → ℝ) :
      E g ≤ Real.exp (c * (C₀ + M_y)) * Real.exp ((c * |s| * M_C) * ∑ a : ι, |g a|) := by
    have hsm : |smoothMinimax α β (Z g)| ≤ C₀ + ∑ i : I, ∑ j : J, |Z g i j| := by
      set M := Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ Finset.univ.sup' Finset.univ_nonempty (Z g i))
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun i ↦ Finset.univ.sup' Finset.univ_nonempty (Z g i))
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (Z g i₀)
      have hM : |M| ≤ ∑ i : I, ∑ j : J, |Z g i j| := by
        rw [show M = Z g i₀ j₀ from hi₀.trans hj₀]
        exact (Finset.single_le_sum (f := fun j ↦ |Z g i₀ j|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ j₀)).trans (Finset.single_le_sum (f := fun i ↦ ∑ j : J, |Z g i j|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀))
      exact (abs_add_abs_sub_le _ M).trans
        (add_le_add (abs_smoothMinimax_sub_inf'_sup'_le hα hβ (Z g)) hM)
    have hexp_le :
        -c * smoothMinimax α β (Z g) ≤ c * (C₀ + M_y) + (c * |s| * M_C) * ∑ a : ι, |g a| := by
      have hneg : -smoothMinimax α β (Z g) ≤ |smoothMinimax α β (Z g)| := neg_le_abs _
      nlinarith [hZ_bdd g]
    exact (Real.exp_le_exp.mpr hexp_le).trans_eq (Real.exp_add _ _)
  have hD_cont (i : I) (j : J) (a : ι) :
      Continuous (fun g : ι → ℝ ↦ minimaxIbpDeriv C y s α β c g i j a) := by
    simp only [minimaxIbpDeriv]
    have h1 := hE_cont
    have h2 := hw_cont
    have h3 := hq_cont
    change Continuous (fun g : ι → ℝ ↦ E g * s *
      (β * w g i j * (C i j a - ∑ j' : J, q g i j' * C i j' a) +
        α * w g i j * ((∑ i' : I, ∑ j' : J, w g i' j' * C i' j' a) -
          ∑ j' : J, q g i j' * C i j' a) -
        c * w g i j * ∑ i' : I, ∑ j' : J, w g i' j' * C i' j' a))
    fun_prop
  have hD_bdd (i : I) (j : J) (a : ι) (g : ι → ℝ) :
      |minimaxIbpDeriv C y s α β c g i j a| ≤ E g * |s| * ((|β| + |α| + c) * (2 * M_C)) := by
    simp only [minimaxIbpDeriv]
    have hw1 : |w g i j| ≤ 1 := by
      rw [abs_of_nonneg (smoothMinimaxWeight_nonneg _ _ _ _ _)]
      exact smoothMinimaxWeight_le_one _ _ _ _ _
    have hq_sum : |∑ j' : J, q g i j' * C i j' a| ≤ M_C :=
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j' _ ↦ by
        rw [abs_mul, abs_of_nonneg (lseMaxWeight_nonneg _ _ _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (lseMaxWeight_le_one _ _ _))).trans
        ((Finset.single_le_sum (f := fun i' ↦ ∑ j' : J, |C i' j' a|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans
          (Finset.sum_le_sum fun i' _ ↦ Finset.sum_le_sum fun j' _ ↦
            Finset.single_le_sum (f := fun a' ↦ |C i' j' a'|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)))
    have hw_sum : |∑ i' : I, ∑ j' : J, w g i' j' * C i' j' a| ≤ M_C :=
      (abs_sum_smoothMinimaxWeight_le α β (Z g) (fun i' j' ↦ C i' j' a)).trans
        (Finset.sum_le_sum fun i' _ ↦ Finset.sum_le_sum fun j' _ ↦
          Finset.single_le_sum (f := fun a' ↦ |C i' j' a'|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a))
    have hca : |C i j a| ≤ M_C :=
      (Finset.single_le_sum (f := fun a' ↦ |C i j a'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)).trans
        ((Finset.single_le_sum (f := fun j' ↦ ∑ a' : ι, |C i j' a'|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun i' ↦ ∑ j' : J, ∑ a' : ι, |C i' j' a'|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ i)))
    have hMC0 : 0 ≤ M_C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h1 : |C i j a - ∑ j' : J, q g i j' * C i j' a| ≤ 2 * M_C := by
      linarith [abs_sub (C i j a) (∑ j' : J, q g i j' * C i j' a)]
    have h2 : |(∑ i' : I, ∑ j' : J, w g i' j' * C i' j' a) -
        ∑ j' : J, q g i j' * C i j' a| ≤ 2 * M_C := by
      linarith [abs_sub (∑ i' : I, ∑ j' : J, w g i' j' * C i' j' a)
        (∑ j' : J, q g i j' * C i j' a)]
    have h3 : |∑ i' : I, ∑ j' : J, w g i' j' * C i' j' a| ≤ 2 * M_C := by linarith
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
    have term1 : |β * w g i j * (C i j a - ∑ j' : J, q g i j' * C i j' a)| ≤ |β| * (2 * M_C) := by
      rw [abs_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) hw1) (by positivity))
    have term2 : |α * w g i j * ((∑ i' : I, ∑ j' : J, w g i' j' * C i' j' a) -
        ∑ j' : J, q g i j' * C i j' a)| ≤ |α| * (2 * M_C) := by
      rw [abs_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) hw1) (by positivity))
    have term3 : |c * w g i j * ∑ i' : I, ∑ j' : J, w g i' j' * C i' j' a| ≤ c * (2 * M_C) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hc]
      exact (mul_le_mul_of_nonneg_left h3 (mul_nonneg hc (abs_nonneg _))).trans
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc hw1) (by positivity))
    calc |β * w g i j * (C i j a - ∑ j' : J, q g i j' * C i j' a) +
          α * w g i j * ((∑ i' : I, ∑ j' : J, w g i' j' * C i' j' a) -
            ∑ j' : J, q g i j' * C i j' a) -
          c * w g i j * ∑ i' : I, ∑ j' : J, w g i' j' * C i' j' a|
        ≤ |β * w g i j * (C i j a - ∑ j' : J, q g i j' * C i j' a) +
          α * w g i j * ((∑ i' : I, ∑ j' : J, w g i' j' * C i' j' a) -
            ∑ j' : J, q g i j' * C i j' a)| +
          |c * w g i j * ∑ i' : I, ∑ j' : J, w g i' j' * C i' j' a| := abs_sub _ _
      _ ≤ (|β| * (2 * M_C) + |α| * (2 * M_C)) + c * (2 * M_C) :=
          add_le_add ((abs_add_le _ _).trans (add_le_add term1 term2)) term3
      _ = (|β| + |α| + c) * (2 * M_C) := by ring
  have hE_int (K : ℝ) : Integrable (fun g : ι → ℝ ↦ E g * Real.exp (K * ∑ a : ι, |g a|)) μ := by
    refine ((integrable_exp_sum_abs_pi_gaussianReal (c * |s| * M_C + K)).const_mul
      (Real.exp (c * (C₀ + M_y)))).mono'
      (hE_cont.mul (by fun_prop : Continuous _)).aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    calc E g * Real.exp (K * ∑ a : ι, |g a|)
        ≤ (Real.exp (c * (C₀ + M_y)) * Real.exp ((c * |s| * M_C) * ∑ a : ι, |g a|)) *
            Real.exp (K * ∑ a : ι, |g a|) :=
          mul_le_mul_of_nonneg_right (hE_bdd g) (Real.exp_pos _).le
      _ = Real.exp (c * (C₀ + M_y)) * Real.exp ((c * |s| * M_C + K) * ∑ a : ι, |g a|) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hD_int (i : I) (j : J) (a : ι) :
      Integrable (fun g : ι → ℝ ↦ minimaxIbpDeriv C y s α β c g i j a) μ := by
    refine ((hE_int 0).const_mul (|s| * ((|β| + |α| + c) * (2 * M_C)))).mono'
      (hD_cont i j a).aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_eq_abs, zero_mul, Real.exp_zero, mul_one]
    exact (hD_bdd i j a g).trans_eq (by ring)
  have hfib (i : I) (j : J) (a : ι) :
      Integrable (fun g : ι → ℝ ↦ g a * (E g * w g i j)) μ := by
    refine (hE_int 1).mono'
      ((continuous_apply a).mul (hE_cont.mul (hw_cont i j))).aestronglyMeasurable
      (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (smoothMinimaxWeight_nonneg _ _ _ _ _)]
    calc |g a| * (E g * w g i j) ≤ |g a| * (E g * 1) := by
          gcongr; exact smoothMinimaxWeight_le_one _ _ _ _ _
      _ = E g * |g a| := by ring
      _ ≤ E g * Real.exp (1 * ∑ a' : ι, |g a'|) :=
          mul_le_mul_of_nonneg_left (abs_coord_le_exp_sum_abs g a) (Real.exp_pos _).le
  have hfib_c (i : I) (j : J) (a : ι) := (hfib i j a).const_mul (C i j a)
  have hD_c (i : I) (j : J) (a : ι) := (hD_int i j a).const_mul (C i j a)
  have hIBP (i : I) (j : J) (a : ι) :
      ∫ g, g a * (E g * w g i j) ∂μ =
        ∫ g, minimaxIbpDeriv C y s α β c g i j a ∂μ := by
    let F : (ι → ℝ) → ℝ := fun g ↦ E g * w g i j
    have hF_cont : Continuous F := hE_cont.mul (hw_cont i j)
    have hderiv (g : ι → ℝ) (v : ℝ) : HasDerivAt (fun t ↦ F (Function.update g a t))
        (minimaxIbpDeriv C y s α β c (Function.update g a v) i j a) v := by
      set u0 : ι → ℝ := Function.update g a v
      have hZ_der : ∀ i' j',
          HasDerivAt (fun t ↦ Z (Function.update g a t) i' j') (s * C i' j' a) v :=
        fun i' j' ↦ hasDerivAt_linear_update C y s g a v i' j'
      have hE_der : HasDerivAt (fun t ↦ E (Function.update g a t))
          (E u0 * (-c * ∑ i' : I, ∑ j' : J, w u0 i' j' * (s * C i' j' a))) v :=
        (Real.hasDerivAt_exp _).comp v ((hasDerivAt_smoothMinimax hα hβ hZ_der).const_mul (-c))
      have hw_der := hasDerivAt_smoothMinimaxWeight (α := α) hβ hZ_der i j
      have hexpr : E u0 * (-c * ∑ i' : I, ∑ j' : J, w u0 i' j' * (s * C i' j' a)) * w u0 i j +
          E u0 * (β * w u0 i j * (s * C i j a - ∑ j' : J, q u0 i j' * (s * C i j' a)) +
            α * w u0 i j * ((∑ i' : I, ∑ j' : J, w u0 i' j' * (s * C i' j' a)) -
              ∑ j' : J, q u0 i j' * (s * C i j' a))) =
          minimaxIbpDeriv C y s α β c u0 i j a := by
        simp only [minimaxIbpDeriv, Z, w, q]
        have hs1 : ∑ i' : I, ∑ j' : J, smoothMinimaxWeight α β (Z u0) i' j' * (s * C i' j' a) =
            s * ∑ i' : I, ∑ j' : J, smoothMinimaxWeight α β (Z u0) i' j' * C i' j' a := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i' _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j' _ ↦ by ring
        have hs2 : ∑ j' : J, lseMaxWeight β (Z u0 i) j' * (s * C i j' a) =
            s * ∑ j' : J, lseMaxWeight β (Z u0 i) j' * C i j' a := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j' _ ↦ by ring
        simp only [Z] at hs1 hs2; rw [hs1, hs2]; ring
      exact hexpr ▸ hE_der.mul hw_der
    have hmp := measurePreserving_update_prod_pi (fun _ : ι ↦ gaussianReal 0 1) a
    have hprod1 : Integrable (fun q : (ι → ℝ) × ℝ ↦ q.2 * F (Function.update q.1 a q.2))
        (μ.prod (gaussianReal 0 1)) := by
      have h := (hmp.integrable_comp
        ((continuous_apply a).mul hF_cont).aestronglyMeasurable).mpr (hfib i j a)
      refine h.congr (ae_of_all _ fun ⟨g, v⟩ ↦ by simp [F])
    have hprod2 : Integrable
        (fun q : (ι → ℝ) × ℝ ↦ minimaxIbpDeriv C y s α β c (Function.update q.1 a q.2) i j a)
        (μ.prod (gaussianReal 0 1)) :=
      (hmp.integrable_comp (hD_cont i j a).aestronglyMeasurable).mpr (hD_int i j a)
    have hcomp1 : ∫ q : (ι → ℝ) × ℝ,
          (Function.update q.1 a q.2) a * F (Function.update q.1 a q.2)
          ∂(μ.prod (gaussianReal 0 1)) =
        ∫ g, g a * F g ∂μ :=
      hmp.hasLaw.integral_comp ((continuous_apply a).mul hF_cont).aestronglyMeasurable
    have hcomp2 : ∫ q : (ι → ℝ) × ℝ,
          minimaxIbpDeriv C y s α β c (Function.update q.1 a q.2) i j a
          ∂(μ.prod (gaussianReal 0 1)) =
        ∫ g, minimaxIbpDeriv C y s α β c g i j a ∂μ :=
      hmp.hasLaw.integral_comp (hD_cont i j a).aestronglyMeasurable
    calc ∫ g, g a * F g ∂μ
        = ∫ q : (ι → ℝ) × ℝ, (Function.update q.1 a q.2) a * F (Function.update q.1 a q.2)
            ∂(μ.prod (gaussianReal 0 1)) := hcomp1.symm
      _ = ∫ g, (∫ v, v * F (Function.update g a v) ∂gaussianReal 0 1) ∂μ := by
          simp_rw [Function.update_self]; exact integral_prod _ hprod1
      _ = ∫ g, (∫ v, minimaxIbpDeriv C y s α β c (Function.update g a v) i j a
            ∂gaussianReal 0 1) ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hprod1.prod_right_ae, hprod2.prod_right_ae] with g hg1 hg2
          rw [integral_mul_eq_integral_deriv_gaussianReal (fun v ↦ F (Function.update g a v))
            (fun v ↦ (hderiv g v).differentiableAt) hg1
            (hg2.congr (ae_of_all _ fun v ↦ (hderiv g v).deriv.symm))]
          exact integral_congr_ae (ae_of_all _ fun v ↦ (hderiv g v).deriv)
      _ = ∫ q : (ι → ℝ) × ℝ,
            minimaxIbpDeriv C y s α β c (Function.update q.1 a q.2) i j a
            ∂(μ.prod (gaussianReal 0 1)) :=
          (integral_prod _ hprod2).symm
      _ = ∫ g, minimaxIbpDeriv C y s α β c g i j a ∂μ := hcomp2
  calc ∫ g, E g * (∑ i : I, ∑ j : J, ∑ a : ι, C i j a * (g a * w g i j)) ∂μ
      = ∫ g, ∑ i : I, ∑ j : J, ∑ a : ι, C i j a * (g a * (E g * w g i j)) ∂μ :=
        integral_congr_ae (ae_of_all _ fun g ↦ by
          simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring)
    _ = ∑ i : I, ∑ j : J, ∑ a : ι,
          ∫ g, C i j a * minimaxIbpDeriv C y s α β c g i j a ∂μ := by
        rw [integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦
            integrable_finsetSum Finset.univ fun a _ ↦ hfib_c i j a]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun j _ ↦
          integrable_finsetSum Finset.univ fun a _ ↦ hfib_c i j a]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun a _ ↦ hfib_c i j a]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [integral_const_mul, hIBP i j a, ← integral_const_mul]
    _ = ∫ g, ∑ i : I, ∑ j : J, ∑ a : ι,
          C i j a * minimaxIbpDeriv C y s α β c g i j a ∂μ := by
        rw [integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦
            integrable_finsetSum Finset.univ fun a _ ↦ hD_c i j a]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun j _ ↦
          integrable_finsetSum Finset.univ fun a _ ↦ hD_c i j a]
        exact Finset.sum_congr rfl fun j _ ↦
          (integral_finsetSum Finset.univ fun a _ ↦ hD_c i j a).symm
    _ = _ := integral_congr_ae (ae_of_all _ fun g ↦ by
        dsimp only
        have hswap : ∑ i : I, ∑ j : J, ∑ a : ι,
              C i j a * minimaxIbpDeriv C y s α β c g i j a =
            ∑ a : ι, ∑ i : I, ∑ j : J,
              C i j a * minimaxIbpDeriv C y s α β c g i j a :=
          (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans Finset.sum_comm
        have hsplit : ∑ a : ι, ∑ i : I, ∑ j : J,
              C i j a * minimaxIbpDeriv C y s α β c g i j a =
            (E g * s) * (∑ a : ι, ∑ i : I, ∑ j : J, C i j a *
              (β * w g i j * (C i j a - ∑ j' : J, q g i j' * C i j' a) +
                α * w g i j * ((∑ i' : I, ∑ j' : J, w g i' j' * C i' j' a) -
                  ∑ j' : J, q g i j' * C i j' a)) -
              c * ∑ a : ι, ∑ i : I, ∑ j : J, C i j a *
                (w g i j * ∑ i' : I, ∑ j' : J, w g i' j' * C i' j' a)) := by
          have h1 : (E g * s) * ∑ a : ι, ∑ i : I, ∑ j : J, C i j a *
                (β * w g i j * (C i j a - ∑ j' : J, q g i j' * C i j' a) +
                  α * w g i j * ((∑ i' : I, ∑ j' : J, w g i' j' * C i' j' a) -
                    ∑ j' : J, q g i j' * C i j' a)) =
              ∑ a : ι, ∑ i : I, ∑ j : J, (E g * s) * (C i j a *
                (β * w g i j * (C i j a - ∑ j' : J, q g i j' * C i j' a) +
                  α * w g i j * ((∑ i' : I, ∑ j' : J, w g i' j' * C i' j' a) -
                    ∑ j' : J, q g i j' * C i j' a))) := by
            simp_rw [Finset.mul_sum]
          have h2 : (E g * s) * (c * ∑ a : ι, ∑ i : I, ∑ j : J, C i j a *
                (w g i j * ∑ i' : I, ∑ j' : J, w g i' j' * C i' j' a)) =
              ∑ a : ι, ∑ i : I, ∑ j : J, (E g * s) * (c * (C i j a *
                (w g i j * ∑ i' : I, ∑ j' : J, w g i' j' * C i' j' a))) := by
            rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
          rw [mul_sub (E g * s), h1, h2, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [minimaxIbpDeriv, Z, w, q, E]; ring
        rw [hswap, hsplit]
        simp only [w, q, smoothMinimaxWeight_def]
        rw [sum_minimax_hessian_identity
          (fun i ↦ softminWeight α (fun i' ↦ lseMax β (Z g i')) i) (sum_softminWeight _ _)
          (fun i j ↦ lseMaxWeight β (Z g i) j) (fun i ↦ sum_lseMaxWeight _ _) C α β]
        simp only [← smoothMinimaxWeight_def]
        rw [sum_weighted_inner_identity (fun i j ↦ smoothMinimaxWeight α β (Z g) i j) C])

end SmoothMinimaxCalculus

end ProbabilityTheory
