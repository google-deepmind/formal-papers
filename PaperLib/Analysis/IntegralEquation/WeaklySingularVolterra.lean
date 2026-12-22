module

public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Compactness of Weakly Singular Volterra Operators and Fredholm Alternative

Develops the operator-theoretic and compactness theory of weakly singular Volterra integral
operators on $C([a, b], \mathbb{R})$ with $0 \le \alpha < 1$, together with their regular
($\alpha = 0$) specialization, finite sums, and unique solvability via the Fredholm alternative:

1. **Weakly singular Volterra integral operators**: for $a \le b$, $0 \le \alpha < 1$, and
   $g \in C([a, b], \mathbb{R})$, `MeasureTheory.weaklySingularVolterraCLM` defines the bounded
   linear operator
   $$(K_{\alpha, g} \phi)(t) = g(t) \int_a^t (t - s)^{-\alpha} \phi(s)\,\mathrm{d}s$$
   on $C([a, b], \mathbb{R})$, proved via a unified H\"older-type difference estimate
   `MeasureTheory.abs_weaklySingularVolterra_sub_le` yielding both continuity of $K_{\alpha, g}\phi$
   and equicontinuity on bounded sets, together with the operator norm bound
   $\|K_{\alpha, g}\| \le \|g\| (b - a)^{1 - \alpha} / (1 - \alpha)$.
2. **Compactness via Arzel\`a--Ascoli**: `MeasureTheory.isCompactOperator_weaklySingularVolterraCLM`
   establishes compactness of `weaklySingularVolterraCLM` by applying
   `BoundedContinuousFunction.arzela_ascoli` to the image of the closed unit ball, and specializes
   to the regular integral operator `MeasureTheory.regularVolterraCLM` ($\alpha = 0$) and to finite
   sums `MeasureTheory.isCompactOperator_sum_weaklySingularVolterraCLM`.
3. **Fredholm alternative unique solvability**: on any Banach space $E$ over a nontrivially normed
   field, `MeasureTheory.isUnit_one_add_of_isCompactOperator_of_ker_eq_bot` deduces $-1 \in
   \rho(K)$, `IsUnit (1 + K)`, and unique solvability $\forall f, \exists! x, (1 + K) x = f$ from
   injectivity of $1 + K$ and compactness of $K$. This specializes to finite sums of weakly
   singular Volterra operators on $C([a, b], \mathbb{R})$, and a subinterval contraction argument
   proves unconditional homogeneous uniqueness and unique solvability.
4. **Infinite-dimensionality and nontrivial witnesses**: `C([a, b], ℝ)` is infinite-dimensional for
   $a < b$, so `ContinuousLinearMap.id ℝ C(Set.Icc a b, ℝ)` is not compact, whereas the concrete
   Abel operator ($[0, 1]$, $\alpha = 1/2$, $g = 1$) is nonzero, compact, and uniquely invertible
   for `1 + K`; a rank-one evaluation operator witnesses sharpness of the injectivity hypothesis.

## Main declarations

* `MeasureTheory.intervalIntegrable_weaklySingularKernel_mul`,
  `MeasureTheory.abs_integral_weaklySingularKernel_le`,
  `MeasureTheory.abs_integral_weaklySingularKernel_sub_le`,
  `MeasureTheory.abs_weaklySingularVolterra_sub_le`,
  `MeasureTheory.continuous_weaklySingularVolterra`, `MeasureTheory.weaklySingularVolterraCLM`,
  `MeasureTheory.weaklySingularVolterraCLM_def`, `MeasureTheory.weaklySingularVolterraCLM_apply`,
  `MeasureTheory.weaklySingularVolterraCLM_left_apply`,
  `MeasureTheory.opNorm_weaklySingularVolterraCLM_le`,
  `MeasureTheory.norm_weaklySingularVolterraCLM_apply_le`,
  `MeasureTheory.weaklySingularVolterraCLM_zero`, `MeasureTheory.weaklySingularVolterraCLM_neg`,
  `MeasureTheory.weaklySingularVolterraCLM_add`, `MeasureTheory.weaklySingularVolterraCLM_smul`.
* `MeasureTheory.isCompactOperator_weaklySingularVolterraCLM`, `MeasureTheory.regularVolterraCLM`,
  `MeasureTheory.regularVolterraCLM_def`, `MeasureTheory.regularVolterraCLM_apply`,
  `MeasureTheory.opNorm_regularVolterraCLM_le`,
  `MeasureTheory.isCompactOperator_regularVolterraCLM`,
  `MeasureTheory.isCompactOperator_sum_weaklySingularVolterraCLM`.
* `MeasureTheory.neg_one_mem_resolventSet_of_isCompactOperator_of_ker_eq_bot`,
  `MeasureTheory.isUnit_one_add_of_isCompactOperator_of_ker_eq_bot`,
  `MeasureTheory.bijective_one_add_of_isCompactOperator_of_ker_eq_bot`,
  `MeasureTheory.existsUnique_one_add_eq_of_isCompactOperator_of_ker_eq_bot`,
  `MeasureTheory.isUnit_one_add_sum_weaklySingularVolterraCLM`,
  `MeasureTheory.existsUnique_add_sum_weaklySingularVolterra_eq`,
  `MeasureTheory.eq_zero_of_add_sum_weaklySingularVolterraCLM_eq_zero`,
  `MeasureTheory.existsUnique_add_sum_weaklySingularVolterra_eq_unconditional`.
* `MeasureTheory.not_finiteDimensional_continuousMap_Icc`,
  `MeasureTheory.not_isCompactOperator_id_continuousMap_Icc`,
  `MeasureTheory.unitInvSqrtVolterraCLM`, `MeasureTheory.unitInvSqrtVolterraCLM_def`,
  `MeasureTheory.unitInvSqrtVolterraCLM_apply`,
  `MeasureTheory.isCompactOperator_unitInvSqrtVolterraCLM`,
  `MeasureTheory.unitInvSqrtVolterraCLM_one_at_one`, `MeasureTheory.unitInvSqrtVolterraCLM_ne_zero`,
  `MeasureTheory.eq_zero_of_one_add_unitInvSqrtVolterraCLM_eq_zero`,
  `MeasureTheory.isUnit_one_add_unitInvSqrtVolterraCLM`,
  `MeasureTheory.existsUnique_one_add_unitInvSqrtVolterraCLM_eq`,
  `MeasureTheory.exists_nonzero_compact_volterra_and_not_compact_id_unitIcc`,
  `MeasureTheory.exists_compact_one_add_not_isUnit_unitIcc`.

## References

* Natalia Kopteva, Martin Stynes, *A posteriori error analysis for variable-coefficient
  multiterm time-fractional subdiffusion equations*, arXiv:2202.13357 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped BoundedContinuousFunction

namespace MeasureTheory

/-! ### Section 1: Weakly singular Volterra kernel estimates and operator construction -/

section WeaklySingularVolterraEstimates

private lemma intervalIntegrable_sub_rpow_neg {α a t : ℝ} (hα1 : α < 1) :
    IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-α)) volume a t := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-α)) volume 0 (t - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  simpa [sub_self] using (h0.comp_sub_left t).symm

private lemma integral_sub_rpow_neg {α a t : ℝ} (hα1 : α < 1) :
    ∫ s in a..t, (t - s) ^ (-α) = (t - a) ^ (1 - α) / (1 - α) := by
  have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-α)) t (a := a) (b := t)
  simp only [sub_self] at hsub
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  rw [hsub, integral_rpow (Or.inl (by linarith)), show -α + 1 = 1 - α by ring,
    Real.zero_rpow h1α.ne', sub_zero]

/-- For `a ≤ b`, `α < 1`, and `ϕ : C(Set.Icc a b, ℝ)`, the weakly singular kernel integrand
`s ↦ (t - s) ^ (-α) * ϕ (Set.projIcc a b hab s)` is interval-integrable on `c..t` for any `c`. -/
theorem intervalIntegrable_weaklySingularKernel_mul {a b α : ℝ} (hab : a ≤ b) (hα1 : α < 1)
    (ϕ : C(Set.Icc a b, ℝ)) (c t : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-α) * ϕ (Set.projIcc a b hab s)) volume c t := by
  have hker : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-α)) volume c t := by
    have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-α)) volume (t - t) (t - c) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    simpa [sub_self] using (h0.comp_sub_left t).symm
  have hcont : Continuous (fun s : ℝ ↦ ϕ (Set.projIcc a b hab s)) :=
    ϕ.continuous.comp continuous_projIcc
  exact hker.mul_continuousOn hcont.continuousOn

private lemma abs_integral_sub_rpow_neg_mul_le_of_bound {a b α c t M : ℝ} (hab : a ≤ b)
    (hα1 : α < 1) (ϕ : C(Set.Icc a b, ℝ)) (hct : c ≤ t)
    (hM : ∀ s ∈ Set.Icc c t, |ϕ (Set.projIcc a b hab s)| ≤ M) :
    |∫ s in c..t, (t - s) ^ (-α) * ϕ (Set.projIcc a b hab s)| ≤
      M * (t - c) ^ (1 - α) / (1 - α) := by
  have hint_lhs :
      IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-α) * ϕ (Set.projIcc a b hab s)) volume c t :=
    intervalIntegrable_weaklySingularKernel_mul hab hα1 ϕ c t
  have hint_rhs : IntervalIntegrable (fun s : ℝ ↦ M * (t - s) ^ (-α)) volume c t :=
    (intervalIntegrable_sub_rpow_neg hα1).const_mul M
  calc |∫ s in c..t, (t - s) ^ (-α) * ϕ (Set.projIcc a b hab s)|
      = ‖∫ s in c..t, (t - s) ^ (-α) * ϕ (Set.projIcc a b hab s)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ s in c..t, ‖(t - s) ^ (-α) * ϕ (Set.projIcc a b hab s)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hct
    _ ≤ ∫ s in c..t, M * (t - s) ^ (-α) := by
        refine intervalIntegral.integral_mono_on hct hint_lhs.norm hint_rhs fun s hs ↦ ?_
        rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _),
          Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hM s hs) (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
    _ = M * (t - c) ^ (1 - α) / (1 - α) := by
        rw [intervalIntegral.integral_const_mul, integral_sub_rpow_neg hα1]
        ring

/-- Pointwise bound on the weakly singular Volterra integral on `[a, t]` for `t : Set.Icc a b`. -/
theorem abs_integral_weaklySingularKernel_le {a b α : ℝ} (hab : a ≤ b) (hα1 : α < 1)
    (ϕ : C(Set.Icc a b, ℝ)) (t : Set.Icc a b) :
    |∫ s in a..t.val, (t.val - s) ^ (-α) * ϕ (Set.projIcc a b hab s)| ≤
      ‖ϕ‖ * (t.val - a) ^ (1 - α) / (1 - α) :=
  abs_integral_sub_rpow_neg_mul_le_of_bound hab hα1 ϕ t.property.1
    fun s _ ↦ by simpa [Real.norm_eq_abs] using ϕ.norm_coe_le_norm _

private lemma abs_integral_weaklySingularKernel_sub_le_of_le {a b α : ℝ} (hab : a ≤ b)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (ϕ : C(Set.Icc a b, ℝ)) {t₁ t₂ : ℝ}
    (ha1 : a ≤ t₁) (h12 : t₁ ≤ t₂) :
    |(∫ s in a..t₂, (t₂ - s) ^ (-α) * ϕ (Set.projIcc a b hab s)) -
        (∫ s in a..t₁, (t₁ - s) ^ (-α) * ϕ (Set.projIcc a b hab s))| ≤
      2 * ‖ϕ‖ * (t₂ - t₁) ^ (1 - α) / (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let ψ : ℝ → ℝ := fun s ↦ ϕ (Set.projIcc a b hab s)
  have hint₂ : IntervalIntegrable (fun s : ℝ ↦ (t₂ - s) ^ (-α) * ψ s) volume a t₂ :=
    intervalIntegrable_weaklySingularKernel_mul hab hα1 ϕ a t₂
  have hint₂_left : IntervalIntegrable (fun s : ℝ ↦ (t₂ - s) ^ (-α) * ψ s) volume a t₁ :=
    hint₂.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ha1 h12))
  have hint₂_right : IntervalIntegrable (fun s : ℝ ↦ (t₂ - s) ^ (-α) * ψ s) volume t₁ t₂ :=
    hint₂.mono_set (uIcc_subset_uIcc_right (Set.mem_uIcc_of_le ha1 h12))
  have hint₁ : IntervalIntegrable (fun s : ℝ ↦ (t₁ - s) ^ (-α) * ψ s) volume a t₁ :=
    intervalIntegrable_weaklySingularKernel_mul hab hα1 ϕ a t₁
  have hsplit :
      (∫ s in a..t₂, (t₂ - s) ^ (-α) * ψ s) - (∫ s in a..t₁, (t₁ - s) ^ (-α) * ψ s) =
        (∫ s in a..t₁, ((t₂ - s) ^ (-α) - (t₁ - s) ^ (-α)) * ψ s) +
          ∫ s in t₁..t₂, (t₂ - s) ^ (-α) * ψ s := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint₂_left hint₂_right
    rw [← hadd, add_comm, add_sub_assoc, add_comm]
    congr 1
    rw [← intervalIntegral.integral_sub hint₂_left hint₁]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  have hk₂_all : IntervalIntegrable (fun s : ℝ ↦ (t₂ - s) ^ (-α)) volume a t₂ :=
    intervalIntegrable_sub_rpow_neg hα1
  have hk₂_left : IntervalIntegrable (fun s : ℝ ↦ (t₂ - s) ^ (-α)) volume a t₁ :=
    hk₂_all.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ha1 h12))
  have hk₂_right : IntervalIntegrable (fun s : ℝ ↦ (t₂ - s) ^ (-α)) volume t₁ t₂ :=
    hk₂_all.mono_set (uIcc_subset_uIcc_right (Set.mem_uIcc_of_le ha1 h12))
  have hk₁_left : IntervalIntegrable (fun s : ℝ ↦ (t₁ - s) ^ (-α)) volume a t₁ :=
    intervalIntegrable_sub_rpow_neg hα1
  have hI1 :
      |∫ s in a..t₁, ((t₂ - s) ^ (-α) - (t₁ - s) ^ (-α)) * ψ s| ≤
        ‖ϕ‖ * ((∫ s in a..t₁, (t₁ - s) ^ (-α)) - ∫ s in a..t₁, (t₂ - s) ^ (-α)) := by
    have hdiff_int :
        IntervalIntegrable (fun s : ℝ ↦ ((t₂ - s) ^ (-α) - (t₁ - s) ^ (-α)) * ψ s) volume a t₁ :=
      (hint₂_left.sub hint₁).congr (fun s _ ↦ by ring)
    have hrhs_int :
        IntervalIntegrable (fun s : ℝ ↦ ‖ϕ‖ * ((t₁ - s) ^ (-α) - (t₂ - s) ^ (-α))) volume a t₁ :=
      (hk₁_left.sub hk₂_left).const_mul ‖ϕ‖
    calc |∫ s in a..t₁, ((t₂ - s) ^ (-α) - (t₁ - s) ^ (-α)) * ψ s|
        = ‖∫ s in a..t₁, ((t₂ - s) ^ (-α) - (t₁ - s) ^ (-α)) * ψ s‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ s in a..t₁, ‖((t₂ - s) ^ (-α) - (t₁ - s) ^ (-α)) * ψ s‖ :=
          intervalIntegral.norm_integral_le_integral_norm ha1
      _ = ∫ s in Ioo a t₁, ‖((t₂ - s) ^ (-α) - (t₁ - s) ^ (-α)) * ψ s‖ := by
          rw [intervalIntegral.integral_of_le ha1, integral_Ioc_eq_integral_Ioo]
      _ ≤ ∫ s in Ioo a t₁, ‖ϕ‖ * ((t₁ - s) ^ (-α) - (t₂ - s) ^ (-α)) := by
          refine setIntegral_mono_on
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le ha1).mp hdiff_int.norm)
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le ha1).mp hrhs_int)
            measurableSet_Ioo fun s hs ↦ ?_
          have hts : 0 < t₁ - s := sub_pos.mpr hs.2
          have hanti : (t₂ - s) ^ (-α) ≤ (t₁ - s) ^ (-α) :=
            Real.rpow_le_rpow_of_nonpos hts (by linarith) (neg_nonpos.mpr hα0)
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hanti), neg_sub, mul_comm]
          exact mul_le_mul_of_nonneg_right (ϕ.norm_coe_le_norm _) (sub_nonneg.mpr hanti)
      _ = ‖ϕ‖ * ((∫ s in a..t₁, (t₁ - s) ^ (-α)) - ∫ s in a..t₁, (t₂ - s) ^ (-α)) := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha1,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hk₁_left hk₂_left]
  have hI2 :
      |∫ s in t₁..t₂, (t₂ - s) ^ (-α) * ψ s| ≤ ‖ϕ‖ * ∫ s in t₁..t₂, (t₂ - s) ^ (-α) := by
    rw [integral_sub_rpow_neg hα1, mul_div_assoc']
    exact abs_integral_sub_rpow_neg_mul_le_of_bound hab hα1 ϕ h12
      fun s _ ↦ by simpa [Real.norm_eq_abs] using ϕ.norm_coe_le_norm _
  have hker_sum :
      ((∫ s in a..t₁, (t₁ - s) ^ (-α)) - (∫ s in a..t₁, (t₂ - s) ^ (-α))) +
          (∫ s in t₁..t₂, (t₂ - s) ^ (-α)) =
        ((t₁ - a) ^ (1 - α) - (t₂ - a) ^ (1 - α) + 2 * (t₂ - t₁) ^ (1 - α)) / (1 - α) := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals hk₂_left hk₂_right
    have hsub2 : (∫ s in a..t₁, (t₂ - s) ^ (-α)) =
        (∫ s in a..t₂, (t₂ - s) ^ (-α)) - (∫ s in t₁..t₂, (t₂ - s) ^ (-α)) :=
      eq_sub_of_add_eq hadd
    rw [hsub2, integral_sub_rpow_neg hα1, integral_sub_rpow_neg hα1,
      integral_sub_rpow_neg hα1]
    ring
  have hnonpos : (t₁ - a) ^ (1 - α) - (t₂ - a) ^ (1 - α) ≤ 0 :=
    sub_nonpos.mpr (Real.rpow_le_rpow (sub_nonneg.mpr ha1) (by linarith) h1α.le)
  calc |(∫ s in a..t₂, (t₂ - s) ^ (-α) * ψ s) - (∫ s in a..t₁, (t₁ - s) ^ (-α) * ψ s)|
      = |(∫ s in a..t₁, ((t₂ - s) ^ (-α) - (t₁ - s) ^ (-α)) * ψ s) +
          (∫ s in t₁..t₂, (t₂ - s) ^ (-α) * ψ s)| := by rw [hsplit]
    _ ≤ |∫ s in a..t₁, ((t₂ - s) ^ (-α) - (t₁ - s) ^ (-α)) * ψ s| +
          |∫ s in t₁..t₂, (t₂ - s) ^ (-α) * ψ s| := abs_add_le _ _
    _ ≤ ‖ϕ‖ * ((∫ s in a..t₁, (t₁ - s) ^ (-α)) - (∫ s in a..t₁, (t₂ - s) ^ (-α))) +
          ‖ϕ‖ * (∫ s in t₁..t₂, (t₂ - s) ^ (-α)) := add_le_add hI1 hI2
    _ = ‖ϕ‖ * (((∫ s in a..t₁, (t₁ - s) ^ (-α)) - (∫ s in a..t₁, (t₂ - s) ^ (-α))) +
          (∫ s in t₁..t₂, (t₂ - s) ^ (-α))) := by ring
    _ = ‖ϕ‖ * (((t₁ - a) ^ (1 - α) - (t₂ - a) ^ (1 - α) + 2 * (t₂ - t₁) ^ (1 - α)) /
          (1 - α)) := by rw [hker_sum]
    _ ≤ ‖ϕ‖ * ((2 * (t₂ - t₁) ^ (1 - α)) / (1 - α)) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg ϕ)
        exact div_le_div_of_nonneg_right (by linarith) h1α.le
    _ = 2 * ‖ϕ‖ * (t₂ - t₁) ^ (1 - α) / (1 - α) := by ring

/-- Symmetric Hölder modulus bound for the weakly singular integral operator kernel. -/
theorem abs_integral_weaklySingularKernel_sub_le {a b α : ℝ} (hab : a ≤ b) (hα0 : 0 ≤ α)
    (hα1 : α < 1) (ϕ : C(Set.Icc a b, ℝ)) (t₁ t₂ : Set.Icc a b) :
    |(∫ s in a..t₂.val, (t₂.val - s) ^ (-α) * ϕ (Set.projIcc a b hab s)) -
        (∫ s in a..t₁.val, (t₁.val - s) ^ (-α) * ϕ (Set.projIcc a b hab s))| ≤
      2 * ‖ϕ‖ * dist t₂ t₁ ^ (1 - α) / (1 - α) := by
  have hdist : dist t₂ t₁ = |t₂.val - t₁.val| := Real.dist_eq t₂.val t₁.val
  rw [hdist]
  rcases le_total t₁.val t₂.val with h12 | h21
  · rw [abs_of_nonneg (sub_nonneg.mpr h12)]
    exact abs_integral_weaklySingularKernel_sub_le_of_le hab hα0 hα1 ϕ t₁.property.1 h12
  · rw [abs_sub_comm (∫ s in a..t₂.val, _), abs_of_nonpos (sub_nonpos.mpr h21), neg_sub]
    exact abs_integral_weaklySingularKernel_sub_le_of_le hab hα0 hα1 ϕ t₂.property.1 h21

/-- Explicit uniform modulus estimate for `t ↦ g t * ∫ s in a..t.1, (t.1 - s) ^ (-α) * ϕ s`. -/
theorem abs_weaklySingularVolterra_sub_le {a b α : ℝ} (hab : a ≤ b) (hα0 : 0 ≤ α)
    (hα1 : α < 1) (g ϕ : C(Set.Icc a b, ℝ)) (t₁ t₂ : Set.Icc a b) :
    |(g t₂ * ∫ s in a..t₂.val, (t₂.val - s) ^ (-α) * ϕ (Set.projIcc a b hab s)) -
        (g t₁ * ∫ s in a..t₁.val, (t₁.val - s) ^ (-α) * ϕ (Set.projIcc a b hab s))| ≤
      ‖g‖ * (2 * ‖ϕ‖ * dist t₂ t₁ ^ (1 - α) / (1 - α)) +
        |g t₂ - g t₁| * (‖ϕ‖ * (b - a) ^ (1 - α) / (1 - α)) := by
  let I : Set.Icc a b → ℝ := fun t ↦ ∫ s in a..t.val, (t.val - s) ^ (-α) * ϕ (Set.projIcc a b hab s)
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hsplit : g t₂ * I t₂ - g t₁ * I t₁ = g t₂ * (I t₂ - I t₁) + (g t₂ - g t₁) * I t₁ := by
    ring
  have hg_le : |g t₂| ≤ ‖g‖ := by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm t₂
  have hI1_le : |I t₁| ≤ ‖ϕ‖ * (b - a) ^ (1 - α) / (1 - α) := by
    refine (abs_integral_weaklySingularKernel_le hab hα1 ϕ t₁).trans ?_
    have hpow : (t₁.val - a) ^ (1 - α) ≤ (b - a) ^ (1 - α) :=
      Real.rpow_le_rpow (sub_nonneg.mpr t₁.property.1) (sub_le_sub_right t₁.property.2 a) h1α.le
    gcongr
  change |g t₂ * I t₂ - g t₁ * I t₁| ≤ _
  calc |g t₂ * I t₂ - g t₁ * I t₁|
      = |g t₂ * (I t₂ - I t₁) + (g t₂ - g t₁) * I t₁| := by rw [hsplit]
    _ ≤ |g t₂ * (I t₂ - I t₁)| + |(g t₂ - g t₁) * I t₁| := abs_add_le _ _
    _ = |g t₂| * |I t₂ - I t₁| + |g t₂ - g t₁| * |I t₁| := by rw [abs_mul, abs_mul]
    _ ≤ ‖g‖ * (2 * ‖ϕ‖ * dist t₂ t₁ ^ (1 - α) / (1 - α)) +
          |g t₂ - g t₁| * (‖ϕ‖ * (b - a) ^ (1 - α) / (1 - α)) :=
        add_le_add
          (mul_le_mul hg_le (abs_integral_weaklySingularKernel_sub_le hab hα0 hα1 ϕ t₁ t₂)
            (abs_nonneg _) (norm_nonneg g))
          (mul_le_mul_of_nonneg_left hI1_le (abs_nonneg _))

/-- Continuity on `Set.Icc a b` of the weakly singular Volterra transform. -/
theorem continuous_weaklySingularVolterra {a b α : ℝ} (hab : a ≤ b) (hα0 : 0 ≤ α)
    (hα1 : α < 1) (g ϕ : C(Set.Icc a b, ℝ)) :
    Continuous fun t : Set.Icc a b ↦
      g t * ∫ s in a..t.val, (t.val - s) ^ (-α) * ϕ (Set.projIcc a b hab s) := by
  rw [continuous_iff_continuousAt]
  intro t₁
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have ht1 : Tendsto (fun t₂ : Set.Icc a b ↦ dist t₂ t₁ ^ (1 - α)) (𝓝 t₁) (𝓝 0) := by
    have hcont : Continuous (fun t₂ : Set.Icc a b ↦ dist t₂ t₁ ^ (1 - α)) :=
      (continuous_id.dist continuous_const).rpow_const fun _ ↦ Or.inr h1α.le
    simpa [dist_self, Real.zero_rpow h1α.ne'] using (hcont.continuousAt (x := t₁)).tendsto
  have ht2 : Tendsto (fun t₂ : Set.Icc a b ↦ |g t₂ - g t₁|) (𝓝 t₁) (𝓝 0) := by
    have hcont : Continuous (fun t₂ : Set.Icc a b ↦ |g t₂ - g t₁|) := by fun_prop
    simpa [sub_self, abs_zero] using (hcont.continuousAt (x := t₁)).tendsto
  have hmod_tend :
      Tendsto (fun t₂ : Set.Icc a b ↦
          ‖g‖ * (2 * ‖ϕ‖ * dist t₂ t₁ ^ (1 - α) / (1 - α)) +
            |g t₂ - g t₁| * (‖ϕ‖ * (b - a) ^ (1 - α) / (1 - α)))
        (𝓝 t₁) (𝓝 0) := by
    have hsum := ((ht1.const_mul (2 * ‖ϕ‖)).div_const (1 - α)).const_mul ‖g‖ |>.add
      (ht2.mul_const (‖ϕ‖ * (b - a) ^ (1 - α) / (1 - α)))
    simpa [mul_zero, zero_div, add_zero] using hsum
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    ((Metric.tendsto_nhds.mp hmod_tend) ε hε)
  refine ⟨δ, hδ, fun {t₂} ht₂ ↦ ?_⟩
  have ht₂' := hball ht₂
  rw [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at ht₂'
  have hnonneg :
      0 ≤ ‖g‖ * (2 * ‖ϕ‖ * dist t₂ t₁ ^ (1 - α) / (1 - α)) +
        |g t₂ - g t₁| * (‖ϕ‖ * (b - a) ^ (1 - α) / (1 - α)) := by
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    positivity
  rw [abs_of_nonneg hnonneg] at ht₂'
  rw [Real.dist_eq]
  exact (abs_weaklySingularVolterra_sub_le hab hα0 hα1 g ϕ t₁ t₂).trans_lt ht₂'

end WeaklySingularVolterraEstimates

section WeaklySingularVolterraCLMDef

variable {a b α : ℝ}

/-- Weakly singular Volterra integral operator on `C(Set.Icc a b, ℝ)` with kernel weight `g`
and singularity exponent `0 ≤ α < 1`, mapping `ϕ` to
`t ↦ g t * ∫ s in a..t.1, (t.1 - s) ^ (-α) * ϕ (Set.projIcc a b hab s)`. -/
def weaklySingularVolterraCLM (hab : a ≤ b) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (g : C(Set.Icc a b, ℝ)) : C(Set.Icc a b, ℝ) →L[ℝ] C(Set.Icc a b, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun ϕ ↦
        ⟨fun t ↦ g t * ∫ s in a..t.val, (t.val - s) ^ (-α) * ϕ (Set.projIcc a b hab s),
          continuous_weaklySingularVolterra hab hα0 hα1 g ϕ⟩
      map_add' := fun ϕ₁ ϕ₂ ↦ by
        ext t
        simp only [ContinuousMap.coe_mk, add_apply, mul_add]
        rw [intervalIntegral.integral_add
          (intervalIntegrable_weaklySingularKernel_mul hab hα1 ϕ₁ a t.val)
          (intervalIntegrable_weaklySingularKernel_mul hab hα1 ϕ₂ a t.val), mul_add]
      map_smul' := fun c ϕ ↦ by
        ext t
        simp only [ContinuousMap.coe_mk, smul_apply, smul_eq_mul,
          RingHom.id_apply, mul_left_comm ((t.val - _) ^ (-α)) c]
        rw [intervalIntegral.integral_const_mul]
        ring }
    (‖g‖ * (b - a) ^ (1 - α) / (1 - α))
    (fun ϕ ↦ by
      have h1α : 0 < 1 - α := sub_pos.mpr hα1
      have hba : 0 ≤ b - a := sub_nonneg.mpr hab
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
      rw [Real.norm_eq_abs]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk]
      rw [abs_mul]
      have hg_le : |g t| ≤ ‖g‖ := by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm t
      have hI_le :
          |∫ s in a..t.val, (t.val - s) ^ (-α) * ϕ (Set.projIcc a b hab s)| ≤
            ‖ϕ‖ * (b - a) ^ (1 - α) / (1 - α) := by
        refine (abs_integral_weaklySingularKernel_le hab hα1 ϕ t).trans ?_
        have hpow : (t.val - a) ^ (1 - α) ≤ (b - a) ^ (1 - α) :=
          Real.rpow_le_rpow (sub_nonneg.mpr t.property.1) (sub_le_sub_right t.property.2 a) h1α.le
        gcongr
      calc |g t| * |∫ s in a..t.val, (t.val - s) ^ (-α) * ϕ (Set.projIcc a b hab s)|
          ≤ ‖g‖ * (‖ϕ‖ * (b - a) ^ (1 - α) / (1 - α)) :=
            mul_le_mul hg_le hI_le (abs_nonneg _) (norm_nonneg g)
        _ = ‖g‖ * (b - a) ^ (1 - α) / (1 - α) * ‖ϕ‖ := by ring)

/-- Definitional formula for `MeasureTheory.weaklySingularVolterraCLM`. -/
theorem weaklySingularVolterraCLM_def (hab : a ≤ b) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (g ϕ : C(Set.Icc a b, ℝ)) :
    (weaklySingularVolterraCLM hab hα0 hα1 g ϕ : Set.Icc a b → ℝ) =
      fun t ↦ g t * ∫ s in a..t.val, (t.val - s) ^ (-α) * ϕ (Set.projIcc a b hab s) := rfl

@[simp, grind =]
theorem weaklySingularVolterraCLM_apply (hab : a ≤ b) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (g ϕ : C(Set.Icc a b, ℝ)) (t : Set.Icc a b) :
    weaklySingularVolterraCLM hab hα0 hα1 g ϕ t =
      g t * ∫ s in a..t.val, (t.val - s) ^ (-α) * ϕ (Set.projIcc a b hab s) := rfl

/-- At the left endpoint `a`, `weaklySingularVolterraCLM` vanishes for every input `ϕ`. -/
theorem weaklySingularVolterraCLM_left_apply (hab : a ≤ b) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (g ϕ : C(Set.Icc a b, ℝ)) :
    weaklySingularVolterraCLM hab hα0 hα1 g ϕ ⟨a, Set.left_mem_Icc.mpr hab⟩ = 0 := by
  simp

/-- Operator norm bound for `MeasureTheory.weaklySingularVolterraCLM`. -/
theorem opNorm_weaklySingularVolterraCLM_le (hab : a ≤ b) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (g : C(Set.Icc a b, ℝ)) :
    ‖weaklySingularVolterraCLM hab hα0 hα1 g‖ ≤ ‖g‖ * (b - a) ^ (1 - α) / (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Pointwise norm bound for `MeasureTheory.weaklySingularVolterraCLM`. -/
theorem norm_weaklySingularVolterraCLM_apply_le (hab : a ≤ b) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (g ϕ : C(Set.Icc a b, ℝ)) :
    ‖weaklySingularVolterraCLM hab hα0 hα1 g ϕ‖ ≤
      ‖g‖ * (b - a) ^ (1 - α) / (1 - α) * ‖ϕ‖ :=
  (ContinuousLinearMap.le_opNorm _ ϕ).trans
    (mul_le_mul_of_nonneg_right (opNorm_weaklySingularVolterraCLM_le hab hα0 hα1 g)
      (norm_nonneg ϕ))

/-- The zero weight induces the zero Volterra operator. -/
theorem weaklySingularVolterraCLM_zero (hab : a ≤ b) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    weaklySingularVolterraCLM hab hα0 hα1 (0 : C(Set.Icc a b, ℝ)) = 0 := by
  ext ϕ t
  simp

/-- Negation in the weight `g`. -/
theorem weaklySingularVolterraCLM_neg (hab : a ≤ b) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (g : C(Set.Icc a b, ℝ)) :
    weaklySingularVolterraCLM hab hα0 hα1 (-g) = -weaklySingularVolterraCLM hab hα0 hα1 g := by
  ext ϕ t
  simp

/-- Additivity in the weight `g`. -/
theorem weaklySingularVolterraCLM_add (hab : a ≤ b) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (g₁ g₂ : C(Set.Icc a b, ℝ)) :
    weaklySingularVolterraCLM hab hα0 hα1 (g₁ + g₂) =
      weaklySingularVolterraCLM hab hα0 hα1 g₁ + weaklySingularVolterraCLM hab hα0 hα1 g₂ := by
  ext ϕ t
  simp [add_mul]

/-- Scalar homogeneity in the weight `g`. -/
theorem weaklySingularVolterraCLM_smul (hab : a ≤ b) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (c : ℝ) (g : C(Set.Icc a b, ℝ)) :
    weaklySingularVolterraCLM hab hα0 hα1 (c • g) =
      c • weaklySingularVolterraCLM hab hα0 hα1 g := by
  ext ϕ t
  simp [mul_assoc]

end WeaklySingularVolterraCLMDef

/-! ### Section 2: Compactness via Arzelà–Ascoli, regular specialization, and finite sums -/

section Compactness

/-- **Compactness of weakly singular Volterra operators**: for `a ≤ b`, `0 ≤ α < 1`, and
`g : C(Set.Icc a b, ℝ)`, `MeasureTheory.weaklySingularVolterraCLM hab hα0 hα1 g` is a compact
linear operator on `C(Set.Icc a b, ℝ)` (by Arzelà–Ascoli). -/
theorem isCompactOperator_weaklySingularVolterraCLM {a b α : ℝ} (hab : a ≤ b) (hα0 : 0 ≤ α)
    (hα1 : α < 1) (g : C(Set.Icc a b, ℝ)) :
    IsCompactOperator (weaklySingularVolterraCLM hab hα0 hα1 g) := by
  let K : C(Set.Icc a b, ℝ) →L[ℝ] C(Set.Icc a b, ℝ) :=
    weaklySingularVolterraCLM hab hα0 hα1 g
  change IsCompactOperator (K : C(Set.Icc a b, ℝ) →ₗ[ℝ] C(Set.Icc a b, ℝ))
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall
    (K : C(Set.Icc a b, ℝ) →ₗ[ℝ] C(Set.Icc a b, ℝ)) zero_lt_one]
  let e : C(Set.Icc a b, ℝ) ≃ₜ (Set.Icc a b →ᵇ ℝ) :=
    (ContinuousMap.linearIsometryBoundedOfCompact (Set.Icc a b) ℝ ℝ).toHomeomorph
  rw [← e.isCompact_image, e.image_closure]
  let M : ℝ := ‖g‖ * (b - a) ^ (1 - α) / (1 - α)
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hM_nn : 0 ≤ M := by positivity
  refine BoundedContinuousFunction.arzela_ascoli (Set.Icc (-M) M) isCompact_Icc _ ?_ ?_
  · rintro _ t ⟨_, ⟨ϕ, hϕ, rfl⟩, rfl⟩
    have hϕ_norm : ‖ϕ‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hϕ
    have hK_norm : ‖K ϕ‖ ≤ M :=
      (norm_weaklySingularVolterraCLM_apply_le hab hα0 hα1 g ϕ).trans
        ((mul_le_mul_of_nonneg_left hϕ_norm hM_nn).trans_eq (mul_one M))
    exact abs_le.mp <| by
      simpa [e, Real.norm_eq_abs] using (ContinuousMap.norm_coe_le_norm (K ϕ) t).trans hK_norm
  · intro t₁
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    let B : ℝ → ℝ := fun r ↦ ‖g‖ * (2 * max r 0 ^ (1 - α) / (1 - α))
    have hB_cont : Continuous B := by
      refine continuous_const.mul ((continuous_const.mul ?_).div_const _)
      exact (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr h1α.le
    have hB0 : B 0 = 0 := by simp [B, Real.zero_rpow h1α.ne']
    have hB_tend : Tendsto B (𝓝 0) (𝓝 0) := by
      simpa [hB0] using (hB_cont.continuousAt (x := 0)).tendsto
    have hB_nhds : ∀ᶠ x in 𝓝 (0 : ℝ), B x < ε / 2 :=
      hB_tend (Iio_mem_nhds (half_pos hε))
    obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ := Metric.mem_nhds_iff.mp hB_nhds
    let Cg : ℝ := (b - a) ^ (1 - α) / (1 - α) + 1
    have hCg_pos : 0 < Cg := by positivity
    obtain ⟨δ₂, hδ₂, hg_unif⟩ := Metric.continuous_iff.mp g.continuous t₁
      (ε / (2 * Cg)) (div_pos hε (by positivity))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t₂ ht₂ ⟨_, ⟨_, ⟨ϕ, hϕ, rfl⟩, rfl⟩⟩ ↦ ?_⟩
    have hϕ_norm : ‖ϕ‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hϕ
    have hdist_eq : dist (e (K ϕ) t₁) (e (K ϕ) t₂) = |K ϕ t₂ - K ϕ t₁| := by
      rw [dist_comm]; simp [e, Real.dist_eq]
    change dist (e (K ϕ) t₁) (e (K ϕ) t₂) < ε
    rw [hdist_eq]
    have hterm1 : ‖g‖ * (2 * ‖ϕ‖ * dist t₂ t₁ ^ (1 - α) / (1 - α)) < ε / 2 := by
      have hB_lt : B (dist t₂ t₁) < ε / 2 := hδ₁_bound <| by
        simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using ht₂.trans_le (min_le_left _ _)
      refine lt_of_le_of_lt ?_ hB_lt
      dsimp only [B]
      rw [max_eq_left dist_nonneg]
      calc ‖g‖ * (2 * ‖ϕ‖ * dist t₂ t₁ ^ (1 - α) / (1 - α))
          ≤ ‖g‖ * (2 * 1 * dist t₂ t₁ ^ (1 - α) / (1 - α)) := by gcongr
        _ = ‖g‖ * (2 * dist t₂ t₁ ^ (1 - α) / (1 - α)) := by ring
    have hterm2 : |g t₂ - g t₁| * (‖ϕ‖ * (b - a) ^ (1 - α) / (1 - α)) < ε / 2 := by
      have hg_lt : |g t₂ - g t₁| < ε / (2 * Cg) := by
        simpa [Real.dist_eq] using hg_unif t₂ (ht₂.trans_le (min_le_right _ _))
      calc |g t₂ - g t₁| * (‖ϕ‖ * (b - a) ^ (1 - α) / (1 - α))
          ≤ |g t₂ - g t₁| * (1 * (b - a) ^ (1 - α) / (1 - α)) := by gcongr
        _ ≤ (ε / (2 * Cg)) * ((b - a) ^ (1 - α) / (1 - α)) := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_right hg_lt.le (by positivity)
        _ < (ε / (2 * Cg)) * Cg :=
            mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hε (by positivity))
        _ = ε / 2 := by field_simp [hCg_pos.ne']
    have hmain := abs_weaklySingularVolterra_sub_le hab hα0 hα1 g ϕ t₁ t₂
    change |(g t₂ * ∫ s in a..t₂.val, (t₂.val - s) ^ (-α) * ϕ (Set.projIcc a b hab s)) -
        (g t₁ * ∫ s in a..t₁.val, (t₁.val - s) ^ (-α) * ϕ (Set.projIcc a b hab s))| < ε
    linarith

/-- Regular Volterra integral operator (`α = 0` specialization of
`MeasureTheory.weaklySingularVolterraCLM`), mapping `ϕ` to
`t ↦ g t * ∫ s in a..t.1, ϕ (Set.projIcc a b hab s)`. -/
def regularVolterraCLM {a b : ℝ} (hab : a ≤ b) (g : C(Set.Icc a b, ℝ)) :
    C(Set.Icc a b, ℝ) →L[ℝ] C(Set.Icc a b, ℝ) :=
  weaklySingularVolterraCLM hab le_rfl zero_lt_one g

/-- Definitional formula for `MeasureTheory.regularVolterraCLM`. -/
theorem regularVolterraCLM_def {a b : ℝ} (hab : a ≤ b) (g : C(Set.Icc a b, ℝ)) :
    regularVolterraCLM hab g = weaklySingularVolterraCLM hab le_rfl zero_lt_one g := rfl

@[simp, grind =]
theorem regularVolterraCLM_apply {a b : ℝ} (hab : a ≤ b) (g ϕ : C(Set.Icc a b, ℝ))
    (t : Set.Icc a b) :
    regularVolterraCLM hab g ϕ t = g t * ∫ s in a..t.val, ϕ (Set.projIcc a b hab s) := by
  rw [regularVolterraCLM_def, weaklySingularVolterraCLM_apply]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp

/-- Operator norm bound for `MeasureTheory.regularVolterraCLM`. -/
theorem opNorm_regularVolterraCLM_le {a b : ℝ} (hab : a ≤ b) (g : C(Set.Icc a b, ℝ)) :
    ‖regularVolterraCLM hab g‖ ≤ ‖g‖ * (b - a) := by
  simpa [regularVolterraCLM] using
    opNorm_weaklySingularVolterraCLM_le (α := 0) hab le_rfl zero_lt_one g

/-- Compactness of the regular Volterra integral operator (`α = 0`). -/
theorem isCompactOperator_regularVolterraCLM {a b : ℝ} (hab : a ≤ b) (g : C(Set.Icc a b, ℝ)) :
    IsCompactOperator (regularVolterraCLM hab g) :=
  isCompactOperator_weaklySingularVolterraCLM hab le_rfl zero_lt_one g

/-- Compactness of any finite sum of weakly singular Volterra operators on `C(Set.Icc a b, ℝ)`. -/
theorem isCompactOperator_sum_weaklySingularVolterraCLM {a b : ℝ} (hab : a ≤ b) {m : ℕ}
    {α : Fin m → ℝ} (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∀ i, α i < 1)
    (g : Fin m → C(Set.Icc a b, ℝ)) :
    IsCompactOperator ⇑(∑ i : Fin m, weaklySingularVolterraCLM hab (hα0 i) (hα1 i) (g i)) :=
  (compactOperator (RingHom.id ℝ) C(Set.Icc a b, ℝ) C(Set.Icc a b, ℝ)).sum_mem
    fun i _ ↦ isCompactOperator_weaklySingularVolterraCLM hab (hα0 i) (hα1 i) (g i)

end Compactness

/-! ### Section 3: Fredholm alternative unique solvability -/

section FredholmAlternative

/-- **Resolvent membership via Fredholm alternative**: if `K : E →L[𝕜] E` is a compact operator
on a Banach space `E` and `1 + K` has trivial kernel, then `-1 ∈ resolventSet 𝕜 K`. -/
theorem neg_one_mem_resolventSet_of_isCompactOperator_of_ker_eq_bot
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] {K : E →L[𝕜] E} (hK : IsCompactOperator K)
    (hinj : ∀ x : E, (1 + K) x = 0 → x = 0) :
    (-1 : 𝕜) ∈ resolventSet 𝕜 K := by
  refine (hK.hasEigenvalue_or_mem_resolventSet (neg_ne_zero.mpr one_ne_zero)).resolve_left ?_
  intro heig
  obtain ⟨x, hx⟩ := heig.exists_hasEigenvector
  have hKx : K x = (-1 : 𝕜) • x := by simpa using hx.apply_eq_smul
  have h1K : (1 + K) x = 0 := by
    rw [add_apply, one_apply_eq_self, hKx, neg_one_smul, add_neg_cancel]
  exact hx.2 (hinj x h1K)

/-- **Fredholm alternative invertibility**: if `K : E →L[𝕜] E` is compact on a Banach space `E`
and `1 + K` is injective, then `1 + K` is a unit in `E →L[𝕜] E`. -/
theorem isUnit_one_add_of_isCompactOperator_of_ker_eq_bot
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] {K : E →L[𝕜] E} (hK : IsCompactOperator K)
    (hinj : ∀ x : E, (1 + K) x = 0 → x = 0) :
    IsUnit (1 + K) := by
  have hres : (-1 : 𝕜) ∈ resolventSet 𝕜 K :=
    neg_one_mem_resolventSet_of_isCompactOperator_of_ker_eq_bot hK hinj
  rw [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one, neg_one_smul,
    ← neg_add', IsUnit.neg_iff] at hres
  exact hres

/-- Bijectivity of `1 + K` for an injective compact perturbation of the identity on a Banach
space. -/
theorem bijective_one_add_of_isCompactOperator_of_ker_eq_bot
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] {K : E →L[𝕜] E} (hK : IsCompactOperator K)
    (hinj : ∀ x : E, (1 + K) x = 0 → x = 0) :
    Function.Bijective ⇑(1 + K) :=
  ContinuousLinearMap.isUnit_iff_bijective.mp
    (isUnit_one_add_of_isCompactOperator_of_ker_eq_bot hK hinj)

/-- **Fredholm alternative unique solvability**: if `K : E →L[𝕜] E` is a compact operator on a
Banach space `E` and `(1 + K) x = 0 → x = 0`, then `(1 + K) x = f` has a unique solution for every
`f : E`. -/
theorem existsUnique_one_add_eq_of_isCompactOperator_of_ker_eq_bot
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] {K : E →L[𝕜] E} (hK : IsCompactOperator K)
    (hinj : ∀ x : E, (1 + K) x = 0 → x = 0) (f : E) :
    ∃! x : E, (1 + K) x = f :=
  (bijective_one_add_of_isCompactOperator_of_ker_eq_bot hK hinj).existsUnique f

/-- Specialization of `MeasureTheory.isUnit_one_add_of_isCompactOperator_of_ker_eq_bot` to finite
sums of weakly singular Volterra operators on `C(Set.Icc a b, ℝ)`. -/
theorem isUnit_one_add_sum_weaklySingularVolterraCLM {a b : ℝ} (hab : a ≤ b) {m : ℕ}
    {α : Fin m → ℝ} (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∀ i, α i < 1)
    (g : Fin m → C(Set.Icc a b, ℝ))
    (hinj : ∀ ϕ : C(Set.Icc a b, ℝ),
      (1 + ∑ i : Fin m, weaklySingularVolterraCLM hab (hα0 i) (hα1 i) (g i)) ϕ = 0 → ϕ = 0) :
    IsUnit (1 + ∑ i : Fin m, weaklySingularVolterraCLM hab (hα0 i) (hα1 i) (g i)) :=
  isUnit_one_add_of_isCompactOperator_of_ker_eq_bot
    (isCompactOperator_sum_weaklySingularVolterraCLM hab hα0 hα1 g) hinj

/-- **Fredholm-alternative unique solvability for finite sums of weakly singular Volterra
equations**: if the homogeneous equation
`ϕ(t) + ∑ i, gᵢ(t) ∫_a^t (t - s)^{-αᵢ} ϕ(s) ds = 0` on `[a, b]` has only the zero solution
`ϕ = 0`, then for every `rhs : C(Set.Icc a b, ℝ)` there exists a unique `ϕ : C(Set.Icc a b, ℝ)`
solving `ϕ(t) + ∑ i, gᵢ(t) ∫_a^t (t - s)^{-αᵢ} ϕ(s) ds = rhs(t)`. -/
theorem existsUnique_add_sum_weaklySingularVolterra_eq {a b : ℝ} (hab : a ≤ b) {m : ℕ}
    {α : Fin m → ℝ} (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∀ i, α i < 1)
    (g : Fin m → C(Set.Icc a b, ℝ))
    (hinj : ∀ ϕ : C(Set.Icc a b, ℝ),
      (∀ t : Set.Icc a b,
        ϕ t + ∑ i : Fin m, g i t *
          ∫ s in a..t.val, (t.val - s) ^ (-α i) * ϕ (Set.projIcc a b hab s) = 0) →
      ϕ = 0)
    (rhs : C(Set.Icc a b, ℝ)) :
    ∃! ϕ : C(Set.Icc a b, ℝ), ∀ t : Set.Icc a b,
      ϕ t + ∑ i : Fin m, g i t *
        ∫ s in a..t.val, (t.val - s) ^ (-α i) * ϕ (Set.projIcc a b hab s) = rhs t := by
  let K : C(Set.Icc a b, ℝ) →L[ℝ] C(Set.Icc a b, ℝ) :=
    ∑ i : Fin m, weaklySingularVolterraCLM hab (hα0 i) (hα1 i) (g i)
  have hK : IsCompactOperator ⇑K := isCompactOperator_sum_weaklySingularVolterraCLM hab hα0 hα1 g
  have heq : ∀ ϕ f : C(Set.Icc a b, ℝ),
      (1 + K) ϕ = f ↔
        ∀ t : Set.Icc a b,
          ϕ t + ∑ i : Fin m, g i t *
            ∫ s in a..t.val, (t.val - s) ^ (-α i) * ϕ (Set.projIcc a b hab s) = f t := by
    intro ϕ f
    rw [ContinuousMap.ext_iff]
    refine forall_congr' fun t ↦ ?_
    simp [K, weaklySingularVolterraCLM_apply]
  have hinj' : ∀ ϕ : C(Set.Icc a b, ℝ), (1 + K) ϕ = 0 → ϕ = 0 := fun ϕ hϕ ↦
    hinj ϕ ((heq ϕ 0).mp hϕ)
  obtain ⟨ϕ, hϕ, huniq⟩ := existsUnique_one_add_eq_of_isCompactOperator_of_ker_eq_bot hK hinj' rhs
  exact ⟨ϕ, (heq ϕ rhs).mp hϕ, fun ψ hψ ↦ huniq ψ ((heq ψ rhs).mpr hψ)⟩

private lemma eq_zero_of_add_sum_step {a b : ℝ} (hab : a ≤ b) {m : ℕ} {α : Fin m → ℝ}
    (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∀ i, α i < 1) (g : Fin m → C(Set.Icc a b, ℝ))
    {ϕ : C(Set.Icc a b, ℝ)}
    (hϕ : (1 + ∑ i : Fin m, weaklySingularVolterraCLM hab (hα0 i) (hα1 i) (g i)) ϕ = 0)
    {η : ℝ} (hη_pos : 0 < η)
    (hsum_step : ∑ i : Fin m, ‖g i‖ * η ^ (1 - α i) / (1 - α i) ≤ 1 / 2)
    (k : ℕ) (ih : ∀ t : Set.Icc a b, t.val ≤ a + (k : ℝ) * η → ϕ t = 0) :
    ∀ t : Set.Icc a b, t.val ≤ a + ((k + 1 : ℕ) : ℝ) * η → ϕ t = 0 := by
  let S : Set (Set.Icc a b) := {t : Set.Icc a b | t.val ≤ a + ((k + 1 : ℕ) : ℝ) * η}
  have hS_compact : IsCompact S := (isClosed_le continuous_subtypeVal continuous_const).isCompact
  have hS_ne : S.Nonempty := ⟨⟨a, Set.left_mem_Icc.mpr hab⟩, by
    change a ≤ a + ((k + 1 : ℕ) : ℝ) * η
    exact le_add_of_nonneg_right (by positivity)⟩
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := hS_compact.exists_isMaxOn hS_ne ϕ.continuous.abs.continuousOn
  set M : ℝ := |ϕ t₀|
  have hM_nn : 0 ≤ M := abs_nonneg _
  have hM_le : M ≤ (1 / 2 : ℝ) * M := by
    by_cases hle : t₀.val ≤ a + (k : ℝ) * η
    · simp [M, ih t₀ hle]
    · push Not at hle
      let c : ℝ := a + (k : ℝ) * η
      have hac : a ≤ c := le_add_of_nonneg_right (by positivity)
      have hct₀ : c ≤ t₀.val := hle.le
      have ht₀c_le : t₀.val - c ≤ η := by
        have hmem : t₀.val ≤ a + ((k + 1 : ℕ) : ℝ) * η := ht₀_mem
        dsimp [c]
        push_cast at hmem
        linarith
      have hev := congrArg (fun f : C(Set.Icc a b, ℝ) ↦ f t₀) hϕ
      simp only [FunLike.coe_zero, Pi.zero_apply, add_apply, one_apply_eq_self, sum_apply,
        weaklySingularVolterraCLM_apply] at hev
      have hϕt₀ : ϕ t₀ = -∑ i : Fin m, g i t₀ *
          ∫ s in a..t₀.val, (t₀.val - s) ^ (-α i) * ϕ (Set.projIcc a b hab s) :=
        eq_neg_of_add_eq_zero_left hev
      have hterm_bound : ∀ i : Fin m,
          |g i t₀ * ∫ s in a..t₀.val, (t₀.val - s) ^ (-α i) * ϕ (Set.projIcc a b hab s)| ≤
            (‖g i‖ * η ^ (1 - α i) / (1 - α i)) * M := fun i ↦ by
        have h1α : 0 < 1 - α i := sub_pos.mpr (hα1 i)
        have hint_all := intervalIntegrable_weaklySingularKernel_mul hab (hα1 i) ϕ a t₀.val
        have hint_ac : IntervalIntegrable
            (fun s ↦ (t₀.val - s) ^ (-α i) * ϕ (Set.projIcc a b hab s)) volume a c :=
          hint_all.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hac hct₀))
        have hint_ct : IntervalIntegrable
            (fun s ↦ (t₀.val - s) ^ (-α i) * ϕ (Set.projIcc a b hab s)) volume c t₀.val :=
          hint_all.mono_set (uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hac hct₀))
        have hzero_ac : ∫ s in a..c, (t₀.val - s) ^ (-α i) * ϕ (Set.projIcc a b hab s) = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_,
            intervalIntegral.integral_zero]
          rw [uIcc_of_le hac] at hs
          have hs_ab : s ∈ Set.Icc a b := ⟨hs.1, hs.2.trans (hct₀.trans t₀.property.2)⟩
          rw [Set.projIcc_of_mem hab hs_ab, ih ⟨s, hs_ab⟩ hs.2, mul_zero]
        have hsplit_int :
            ∫ s in a..t₀.val, (t₀.val - s) ^ (-α i) * ϕ (Set.projIcc a b hab s) =
              ∫ s in c..t₀.val, (t₀.val - s) ^ (-α i) * ϕ (Set.projIcc a b hab s) := by
          rw [← intervalIntegral.integral_add_adjacent_intervals hint_ac hint_ct,
            hzero_ac, zero_add]
        have hI_le := abs_integral_sub_rpow_neg_mul_le_of_bound hab (hα1 i) ϕ hct₀
          fun s hs ↦ by
            have hs_ab : s ∈ Set.Icc a b := ⟨hac.trans hs.1, hs.2.trans t₀.property.2⟩
            rw [Set.projIcc_of_mem hab hs_ab]
            exact ht₀_max (hs.2.trans ht₀_mem)
        have hpow_le : (t₀.val - c) ^ (1 - α i) ≤ η ^ (1 - α i) :=
          Real.rpow_le_rpow (sub_nonneg.mpr hct₀) ht₀c_le h1α.le
        have hg_le : |g i t₀| ≤ ‖g i‖ := by
          simpa [Real.norm_eq_abs] using (g i).norm_coe_le_norm t₀
        rw [abs_mul, hsplit_int]
        calc |g i t₀| * |∫ s in c..t₀.val, (t₀.val - s) ^ (-α i) * ϕ (Set.projIcc a b hab s)|
            ≤ ‖g i‖ * (M * (t₀.val - c) ^ (1 - α i) / (1 - α i)) :=
              mul_le_mul hg_le hI_le (abs_nonneg _) (norm_nonneg _)
          _ ≤ ‖g i‖ * (M * η ^ (1 - α i) / (1 - α i)) := by gcongr
          _ = (‖g i‖ * η ^ (1 - α i) / (1 - α i)) * M := by ring
      calc M = |ϕ t₀| := rfl
        _ = |∑ i : Fin m, g i t₀ *
              ∫ s in a..t₀.val, (t₀.val - s) ^ (-α i) * ϕ (Set.projIcc a b hab s)| := by
            rw [hϕt₀, abs_neg]
        _ ≤ ∑ i : Fin m, |g i t₀ *
              ∫ s in a..t₀.val, (t₀.val - s) ^ (-α i) * ϕ (Set.projIcc a b hab s)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin m, (‖g i‖ * η ^ (1 - α i) / (1 - α i)) * M :=
            Finset.sum_le_sum fun i _ ↦ hterm_bound i
        _ = (∑ i : Fin m, ‖g i‖ * η ^ (1 - α i) / (1 - α i)) * M :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (1 / 2 : ℝ) * M := mul_le_mul_of_nonneg_right hsum_step hM_nn
  have hM0 : M = 0 := le_antisymm (by linarith) hM_nn
  intro t ht
  exact abs_nonpos_iff.mp (hM0 ▸ ht₀_max ht)

/-- **Unconditional homogeneous uniqueness** for finite sums of weakly singular Volterra equations
via subinterval contraction: every continuous solution of
`ϕ(t) + ∑ i, gᵢ(t) ∫_a^t (t - s)^{-αᵢ} ϕ(s) ds = 0` on `[a, b]` vanishes identically. -/
theorem eq_zero_of_add_sum_weaklySingularVolterraCLM_eq_zero {a b : ℝ} (hab : a ≤ b) {m : ℕ}
    {α : Fin m → ℝ} (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∀ i, α i < 1)
    (g : Fin m → C(Set.Icc a b, ℝ)) {ϕ : C(Set.Icc a b, ℝ)}
    (hϕ : (1 + ∑ i : Fin m, weaklySingularVolterraCLM hab (hα0 i) (hα1 i) (g i)) ϕ = 0) :
    ϕ = 0 := by
  let F : ℝ → ℝ := fun δ ↦ ∑ i : Fin m, ‖g i‖ * max δ 0 ^ (1 - α i) / (1 - α i)
  have hF_cont : Continuous F := by
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    have h1α : 0 ≤ 1 - α i := (sub_pos.mpr (hα1 i)).le
    exact (continuous_const.mul ((continuous_id.max continuous_const).rpow_const
      fun _ ↦ Or.inr h1α)).div_const _
  have hF0 : F 0 = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h1α : 1 - α i ≠ 0 := (sub_pos.mpr (hα1 i)).ne'
    simp [Real.zero_rpow h1α]
  have hF_tend : Tendsto F (𝓝 0) (𝓝 0) := by
    simpa [hF0] using (hF_cont.continuousAt (x := 0)).tendsto
  have hF_nhds : ∀ᶠ δ in 𝓝 (0 : ℝ), F δ < 1 / 2 := hF_tend (Iio_mem_nhds (by norm_num))
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.mem_nhds_iff.mp hF_nhds
  set η : ℝ := δ / 2
  have hη_pos : 0 < η := half_pos hδ_pos
  have hδ : F η ≤ 1 / 2 := (hδ_lt (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη_pos]
    exact half_lt_self hδ_pos)).le
  have hsum_step : ∑ i : Fin m, ‖g i‖ * η ^ (1 - α i) / (1 - α i) ≤ 1 / 2 := by
    simpa [F, max_eq_left hη_pos.le] using hδ
  have h_ind : ∀ k : ℕ, ∀ t : Set.Icc a b, t.val ≤ a + (k : ℝ) * η → ϕ t = 0 := by
    intro k
    induction k with
    | zero =>
      intro t ht
      have hta : t.val = a := le_antisymm (by simpa using ht) t.property.1
      have ht_eq : t = ⟨a, Set.left_mem_Icc.mpr hab⟩ := Subtype.ext hta
      have hev := congrArg (fun f : C(Set.Icc a b, ℝ) ↦ f t) hϕ
      rw [ht_eq] at hev ⊢
      simpa [weaklySingularVolterraCLM_left_apply] using hev
    | succ k ih =>
      exact eq_zero_of_add_sum_step hab hα0 hα1 g hϕ hη_pos hsum_step k ih
  obtain ⟨K, hK⟩ := exists_nat_gt ((b - a) / η)
  have hba_le : b - a ≤ (K : ℝ) * η := (div_lt_iff₀ hη_pos).mp hK |>.le
  ext t
  exact h_ind K t (by linarith [t.property.2])

/-- **Unconditional unique solvability** for finite sums of weakly singular Volterra integral
equations on `C(Set.Icc a b, ℝ)`. -/
theorem existsUnique_add_sum_weaklySingularVolterra_eq_unconditional {a b : ℝ} (hab : a ≤ b)
    {m : ℕ} {α : Fin m → ℝ} (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∀ i, α i < 1)
    (g : Fin m → C(Set.Icc a b, ℝ)) (rhs : C(Set.Icc a b, ℝ)) :
    ∃! ϕ : C(Set.Icc a b, ℝ), ∀ t : Set.Icc a b,
      ϕ t + ∑ i : Fin m, g i t *
        ∫ s in a..t.val, (t.val - s) ^ (-α i) * ϕ (Set.projIcc a b hab s) = rhs t := by
  refine existsUnique_add_sum_weaklySingularVolterra_eq hab hα0 hα1 g (fun ϕ hhom ↦ ?_) rhs
  refine eq_zero_of_add_sum_weaklySingularVolterraCLM_eq_zero hab hα0 hα1 g ?_
  ext t
  simpa [weaklySingularVolterraCLM_apply] using hhom t

end FredholmAlternative

/-! ### Section 4: Non-compactness of the identity and nontrivial witnesses -/

section Witnesses

/-- For `a < b`, the Banach space `C(Set.Icc a b, ℝ)` is infinite-dimensional. -/
theorem not_finiteDimensional_continuousMap_Icc {a b : ℝ} (hab : a < b) :
    ¬ FiniteDimensional ℝ C(Set.Icc a b, ℝ) := by
  intro hfin
  set N : ℕ := Module.finrank ℝ C(Set.Icc a b, ℝ) + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let h : ℝ := (b - a) / (N : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) hN_pos
  let x : Fin N → ℝ := fun k ↦ a + (k : ℝ) * h
  have hx_mem : ∀ k : Fin N, x k ∈ Set.Icc a b := fun k ↦ by
    refine ⟨by dsimp [x]; exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hh_pos.le),
      ?_⟩
    have hk_le : (k : ℝ) ≤ (N : ℝ) := (Nat.cast_le.mpr k.isLt.le)
    calc a + (k : ℝ) * h ≤ a + (N : ℝ) * h := by gcongr
      _ = b := by dsimp [h]; field_simp [hN_pos.ne']; ring
  let φ : Fin N → C(Set.Icc a b, ℝ) := fun k ↦
    ⟨fun t ↦ max 0 (1 - |t.val - x k| / h), by fun_prop⟩
  have hli : LinearIndependent ℝ φ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have heval := congrArg (fun f : C(Set.Icc a b, ℝ) ↦ f ⟨x j, hx_mem j⟩) hc
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      FunLike.coe_zero, Pi.zero_apply] at heval
    have hdiag : φ j ⟨x j, hx_mem j⟩ = 1 := by simp [φ, sub_self, abs_zero]
    have hoff : ∀ k : Fin N, k ≠ j → φ k ⟨x j, hx_mem j⟩ = 0 := fun k hkj ↦ by
      simp only [φ, ContinuousMap.coe_mk, max_eq_left_iff, sub_nonpos, le_div_iff₀ hh_pos, one_mul]
      have hne : (j : ℕ) ≠ (k : ℕ) := Fin.val_injective.ne hkj.symm
      have hnat : 1 ≤ |(j : ℝ) - (k : ℝ)| := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have h1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      calc h = 1 * h := (one_mul h).symm
        _ ≤ |(j : ℝ) - (k : ℝ)| * h := mul_le_mul_of_nonneg_right hnat hh_pos.le
        _ = |((j : ℝ) - (k : ℝ)) * h| := by rw [abs_mul, abs_of_pos hh_pos]
        _ = |x j - x k| := by dsimp [x]; ring_nf
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by rw [hoff k hkj, mul_zero])
      (fun hmem ↦ (hmem (Finset.mem_univ j)).elim), hdiag, mul_one] at heval
    exact heval
  have hcard := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hcard
  omega

/-- For `a < b`, the identity operator on `C(Set.Icc a b, ℝ)` is not compact. -/
theorem not_isCompactOperator_id_continuousMap_Icc {a b : ℝ} (hab : a < b) :
    ¬ IsCompactOperator (ContinuousLinearMap.id ℝ C(Set.Icc a b, ℝ)) := fun h ↦
  not_finiteDimensional_continuousMap_Icc hab (FiniteDimensional.of_isCompactOperator_id h)

/-- Canonical Abel-kernel weakly singular Volterra operator on `C(Set.Icc (0 : ℝ) 1, ℝ)` with
exponent `α = 1 / 2` and constant weight `g = 1`. -/
def unitInvSqrtVolterraCLM : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
  weaklySingularVolterraCLM (α := 1 / 2) zero_le_one (by norm_num) (by norm_num) 1

/-- Definitional formula for `MeasureTheory.unitInvSqrtVolterraCLM`. -/
theorem unitInvSqrtVolterraCLM_def :
    unitInvSqrtVolterraCLM =
      weaklySingularVolterraCLM (α := 1 / 2) zero_le_one (by norm_num) (by norm_num) 1 := rfl

@[simp, grind =]
theorem unitInvSqrtVolterraCLM_apply (ϕ : C(Set.Icc (0 : ℝ) 1, ℝ)) (t : Set.Icc (0 : ℝ) 1) :
    unitInvSqrtVolterraCLM ϕ t =
      ∫ s in (0 : ℝ)..t.val, (t.val - s) ^ (-(1 / 2 : ℝ)) *
        ϕ (Set.projIcc (0 : ℝ) 1 zero_le_one s) := by
  simp [unitInvSqrtVolterraCLM]

/-- `MeasureTheory.unitInvSqrtVolterraCLM` is a compact operator. -/
theorem isCompactOperator_unitInvSqrtVolterraCLM :
    IsCompactOperator unitInvSqrtVolterraCLM :=
  isCompactOperator_weaklySingularVolterraCLM (α := 1 / 2) zero_le_one (by norm_num) (by norm_num) 1

/-- Exact evaluation `unitInvSqrtVolterraCLM 1 ⟨1, _⟩ = 2`. -/
theorem unitInvSqrtVolterraCLM_one_at_one : unitInvSqrtVolterraCLM 1 ⟨1, by norm_num⟩ = 2 := by
  rw [unitInvSqrtVolterraCLM_apply]
  simp only [one_apply, mul_one]
  rw [integral_sub_rpow_neg (by norm_num)]
  norm_num

/-- `MeasureTheory.unitInvSqrtVolterraCLM` is nonzero. -/
theorem unitInvSqrtVolterraCLM_ne_zero : unitInvSqrtVolterraCLM ≠ 0 := by
  intro h0
  have hval := congrArg (fun T : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) ↦
    T 1 ⟨1, by norm_num⟩) h0
  rw [unitInvSqrtVolterraCLM_one_at_one] at hval; simp at hval

/-- Kernel uniqueness for `1 + unitInvSqrtVolterraCLM`. -/
theorem eq_zero_of_one_add_unitInvSqrtVolterraCLM_eq_zero {ϕ : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hϕ : (1 + unitInvSqrtVolterraCLM) ϕ = 0) : ϕ = 0 := by
  let αf : Fin 1 → ℝ := fun _ ↦ 1 / 2
  have hsum : (1 + ∑ i : Fin 1, weaklySingularVolterraCLM (a := (0 : ℝ)) (b := 1)
      (α := αf i) zero_le_one (by norm_num) (by norm_num) 1) ϕ = 0 := by
    simpa [unitInvSqrtVolterraCLM, αf] using hϕ
  exact eq_zero_of_add_sum_weaklySingularVolterraCLM_eq_zero zero_le_one (α := αf)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ 1) hsum

/-- `1 + unitInvSqrtVolterraCLM` is a unit via the Fredholm alternative. -/
theorem isUnit_one_add_unitInvSqrtVolterraCLM : IsUnit (1 + unitInvSqrtVolterraCLM) :=
  isUnit_one_add_of_isCompactOperator_of_ker_eq_bot isCompactOperator_unitInvSqrtVolterraCLM
    fun _ hϕ ↦ eq_zero_of_one_add_unitInvSqrtVolterraCLM_eq_zero hϕ

/-- Every continuous forcing on `[0, 1]` admits a unique continuous solution to
`(1 + unitInvSqrtVolterraCLM) ϕ = rhs`. -/
theorem existsUnique_one_add_unitInvSqrtVolterraCLM_eq (rhs : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ∃! ϕ : C(Set.Icc (0 : ℝ) 1, ℝ), (1 + unitInvSqrtVolterraCLM) ϕ = rhs :=
  existsUnique_one_add_eq_of_isCompactOperator_of_ker_eq_bot
    isCompactOperator_unitInvSqrtVolterraCLM
    (fun _ hϕ ↦ eq_zero_of_one_add_unitInvSqrtVolterraCLM_eq_zero hϕ) rhs

/-- **Bundled positive and negative compactness witness on `C([0, 1], ℝ)`**:
`unitInvSqrtVolterraCLM` is nonzero, compact, and uniquely invertible as `1 + K`, whereas the
identity operator on `C([0, 1], ℝ)` is not compact. -/
theorem exists_nonzero_compact_volterra_and_not_compact_id_unitIcc :
    ∃ K : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ),
      K ≠ 0 ∧ IsCompactOperator K ∧ IsUnit (1 + K) ∧
        ¬ IsCompactOperator (ContinuousLinearMap.id ℝ C(Set.Icc (0 : ℝ) 1, ℝ)) :=
  ⟨unitInvSqrtVolterraCLM, unitInvSqrtVolterraCLM_ne_zero,
    isCompactOperator_unitInvSqrtVolterraCLM, isUnit_one_add_unitInvSqrtVolterraCLM,
    not_isCompactOperator_id_continuousMap_Icc zero_lt_one⟩

/-- **Sharpness witness for the Fredholm kernel hypothesis**: on `C([0, 1], ℝ)`, the rank-one
operator `ϕ ↦ (-ϕ 0) • 1` is compact, yet `1 + K₀` annihilates `1 ≠ 0` and fails to be a unit. -/
theorem exists_compact_one_add_not_isUnit_unitIcc :
    ∃ K₀ : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ),
      IsCompactOperator K₀ ∧ (1 + K₀) 1 = 0 ∧ ¬ IsUnit (1 + K₀) := by
  let S : ℝ →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
    (-1 : ℝ) • (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) 1)
  let ev0 : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] ℝ :=
    ContinuousMap.evalCLM ℝ ⟨0, by norm_num⟩
  let K₀ : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) := S.comp ev0
  have hK₀ : IsCompactOperator K₀ :=
    (isCompactOperator_of_locallyCompactSpace_rng S).comp_clm ev0
  have h1K₀ : (1 + K₀) 1 = 0 := by
    ext t
    simp [K₀, S, ev0]
  have hnot : ¬ IsUnit (1 + K₀) := by
    intro hu
    have h10 : (1 : C(Set.Icc (0 : ℝ) 1, ℝ)) = 0 :=
      (ContinuousLinearMap.isUnit_iff_bijective.mp hu).1 (by simpa [map_zero] using h1K₀)
    have hval := congrArg (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ f ⟨0, by norm_num⟩) h10
    simp at hval
  exact ⟨K₀, hK₀, h1K₀, hnot⟩

end Witnesses

end MeasureTheory
