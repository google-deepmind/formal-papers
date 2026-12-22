module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Contracting

import PaperLib.Topology.FixedPoint.Maia
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Suzuki's Generalized Banach Contraction Principle

Suzuki's three-branch control function $\theta : [0, 1) \to (1/2, 1]$, analytical range,
antitonicity, continuity, and quadratic threshold properties of $\theta$, $r$-Suzuki contractions
(`Metric.IsSuzukiContractionWith`) and Suzuki contractions (`Metric.IsSuzukiContraction`) on
pseudometric and metric spaces, Suzuki's fixed-point theorem on nonempty complete metric spaces
with geometric Picard orbit convergence, and discontinuous separating and fixed-point-free
witnesses on $\mathbb{R}$.

## Main declarations

- `Metric.suzukiTheta`, `Metric.suzukiTheta_le_one`, `Metric.half_lt_suzukiTheta`,
  `Metric.antitoneOn_suzukiTheta`, `Metric.continuousOn_suzukiTheta`,
  `Metric.suzukiTheta_mul_sq_add_le_one`: Suzuki's piecewise control function $\theta$ and its
  order, topological, and algebraic threshold properties on $[0, 1)$.
- `Metric.IsSuzukiContractionWith`, `Metric.IsSuzukiContraction`,
  `ContractingWith.isSuzukiContractionWith`, `ContractingWith.isSuzukiContraction`: Suzuki
  contractions on pseudometric spaces and bridges from Banach contractions.
- `Metric.IsSuzukiContractionWith.cauchySeq_iterate`,
  `Metric.IsSuzukiContractionWith.dist_limit_apply_le_of_ne`,
  `Metric.IsSuzukiContractionWith.isFixedPt_of_tendsto_iterate`,
  `Metric.IsSuzukiContractionWith.existsUnique_fixedPt`,
  `Metric.IsSuzukiContractionWith.fixedPoint`,
  `Metric.IsSuzukiContractionWith.dist_iterate_le_pow_mul`,
  `Metric.IsSuzukiContractionWith.tendsto_iterate`,
  `Metric.IsSuzukiContraction.existsUnique_fixedPt`,
  `Metric.IsSuzukiContraction.exists_unique_fixedPt_and_tendsto_iterate`: Suzuki's fixed-point and
  Picard convergence theorems.
- `Metric.suzukiDiscontinuousMap`, `Metric.isSuzukiContractionWith_suzukiDiscontinuousMap`,
  `Metric.not_continuous_suzukiDiscontinuousMap`,
  `Metric.not_contractingWith_suzukiDiscontinuousMap`,
  `Metric.not_isSuzukiContraction_id_real`, `Metric.not_isSuzukiContraction_add_one_real`:
  discontinuous $(1/2)$-Suzuki contraction separating Suzuki contractions from Banach contractions,
  and non-examples on $\mathbb{R}$.

## References

* Farshid Khojasteh, *On the $(s,r)$-contractive multi-valued operator and affirmative answer to
  an open question*, arXiv:2209.03404 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set
open scoped NNReal Topology

/-! ### Suzuki's Control Function $\theta$ -/

namespace Metric

section SuzukiTheta

/-- Suzuki's piecewise control function $\theta : \mathbb{R} \to \mathbb{R}$, given by
$\theta(r) = 1$ for $r < (\sqrt{5} - 1)/2$, $\theta(r) = (1 - r)/r^2$ for
$(\sqrt{5} - 1)/2 \le r < 1/\sqrt{2}$, and $\theta(r) = 1/(1 + r)$ for $r \ge 1/\sqrt{2}$. -/
noncomputable def suzukiTheta (r : ℝ) : ℝ :=
  if r < (Real.sqrt 5 - 1) / 2 then 1
  else if r < 1 / Real.sqrt 2 then (1 - r) / r ^ 2
  else 1 / (1 + r)

/-- Definitional unfolding of `Metric.suzukiTheta`. -/
lemma suzukiTheta_def (r : ℝ) :
    suzukiTheta r =
      if r < (Real.sqrt 5 - 1) / 2 then 1
      else if r < 1 / Real.sqrt 2 then (1 - r) / r ^ 2
      else 1 / (1 + r) :=
  rfl

private lemma two_lt_sqrt_five : 2 < Real.sqrt 5 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

private lemma zero_lt_suzukiThreshold₁ : 0 < (Real.sqrt 5 - 1) / 2 := by
  linarith [two_lt_sqrt_five]

private lemma half_lt_suzukiThreshold₁ : 1 / 2 < (Real.sqrt 5 - 1) / 2 := by
  linarith [two_lt_sqrt_five]

private lemma sqrt_two_pos : 0 < Real.sqrt 2 :=
  Real.sqrt_pos.mpr (by norm_num)

private lemma one_lt_sqrt_two : 1 < Real.sqrt 2 := by
  rw [Real.lt_sqrt zero_le_one]
  norm_num

private lemma sqrt_two_lt_three_halves : Real.sqrt 2 < 3 / 2 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private lemma suzukiThreshold₁_lt_suzukiThreshold₂ :
    (Real.sqrt 5 - 1) / 2 < 1 / Real.sqrt 2 := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 < Real.sqrt 2 + 1 := by
    rw [Real.sqrt_lt' (by linarith [one_lt_sqrt_two])]
    nlinarith [one_lt_sqrt_two]
  have hdiv : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    rw [div_eq_div_iff sqrt_two_pos.ne' two_ne_zero]
    nlinarith
  linarith

private lemma suzukiThreshold₁_sq_eq :
    ((Real.sqrt 5 - 1) / 2) ^ 2 = 1 - (Real.sqrt 5 - 1) / 2 := by
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma suzukiThreshold₂_sq_eq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]

/-- First-branch evaluation of `Metric.suzukiTheta` for $r < (\sqrt{5} - 1)/2$. -/
lemma suzukiTheta_of_lt {r : ℝ} (hr : r < (Real.sqrt 5 - 1) / 2) : suzukiTheta r = 1 := by
  rw [suzukiTheta_def]
  split_ifs
  rfl

/-- Middle-branch evaluation of `Metric.suzukiTheta` on $[(\sqrt{5} - 1)/2, 1/\sqrt{2})$. -/
lemma suzukiTheta_of_mem_Ico {r : ℝ} (hr₁ : (Real.sqrt 5 - 1) / 2 ≤ r)
    (hr₂ : r < 1 / Real.sqrt 2) : suzukiTheta r = (1 - r) / r ^ 2 := by
  rw [suzukiTheta_def]
  split_ifs with h₁
  · linarith
  · rfl

/-- Upper-branch evaluation of `Metric.suzukiTheta` for $r \ge 1/\sqrt{2}$. -/
lemma suzukiTheta_of_le {r : ℝ} (hr : 1 / Real.sqrt 2 ≤ r) : suzukiTheta r = 1 / (1 + r) := by
  have hlt := suzukiThreshold₁_lt_suzukiThreshold₂
  rw [suzukiTheta_def]
  split_ifs with h₁ h₂
  · linarith
  · linarith
  · rfl

/-- At $r = 0$, Suzuki's control function evaluates to $1$. -/
@[simp]
theorem suzukiTheta_zero : suzukiTheta 0 = 1 :=
  suzukiTheta_of_lt zero_lt_suzukiThreshold₁

/-- At the first transition threshold $r = (\sqrt{5} - 1)/2$, Suzuki's control function evaluates
to $1$. -/
theorem suzukiTheta_sqrt_five_sub_one_div_two : suzukiTheta ((Real.sqrt 5 - 1) / 2) = 1 := by
  rw [suzukiTheta_of_mem_Ico le_rfl suzukiThreshold₁_lt_suzukiThreshold₂,
    ← suzukiThreshold₁_sq_eq, div_self (pow_ne_zero 2 zero_lt_suzukiThreshold₁.ne')]

/-- At the second transition threshold $r = 1/\sqrt{2}$, Suzuki's control function evaluates to
$2 - \sqrt{2}$. -/
theorem suzukiTheta_one_div_sqrt_two : suzukiTheta (1 / Real.sqrt 2) = 2 - Real.sqrt 2 := by
  rw [suzukiTheta_of_le le_rfl]
  have hpos : 0 < 1 + 1 / Real.sqrt 2 := by positivity
  rw [div_eq_iff hpos.ne']
  have hmul : (1 / Real.sqrt 2) * Real.sqrt 2 = 1 := one_div_mul_cancel sqrt_two_pos.ne'
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  nlinarith

/-- Ordering of Suzuki's transition thresholds $0 < (\sqrt{5} - 1)/2 < 1/\sqrt{2} < 1$ together
with the boundary evaluations $\theta(0) = 1$, $\theta((\sqrt{5} - 1)/2) = 1$, and
$\theta(1/\sqrt{2}) = 1/(1 + 1/\sqrt{2}) = 2 - \sqrt{2}$. -/
theorem suzukiTheta_thresholds_and_values :
    (0 < (Real.sqrt 5 - 1) / 2 ∧ (Real.sqrt 5 - 1) / 2 < 1 / Real.sqrt 2 ∧ 1 / Real.sqrt 2 < 1) ∧
      suzukiTheta 0 = 1 ∧ suzukiTheta ((Real.sqrt 5 - 1) / 2) = 1 ∧
      suzukiTheta (1 / Real.sqrt 2) = 1 / (1 + 1 / Real.sqrt 2) ∧
      suzukiTheta (1 / Real.sqrt 2) = 2 - Real.sqrt 2 :=
  ⟨⟨zero_lt_suzukiThreshold₁, suzukiThreshold₁_lt_suzukiThreshold₂,
      (div_lt_one sqrt_two_pos).mpr one_lt_sqrt_two⟩,
    suzukiTheta_zero, suzukiTheta_sqrt_five_sub_one_div_two, suzukiTheta_of_le le_rfl,
    suzukiTheta_one_div_sqrt_two⟩

private lemma suzukiTheta_suzukiThreshold₂_eq :
    suzukiTheta (1 / Real.sqrt 2) = (1 - 1 / Real.sqrt 2) / (1 / Real.sqrt 2) ^ 2 := by
  rw [suzukiTheta_of_le le_rfl, suzukiThreshold₂_sq_eq]
  have hpos : 0 < 1 + 1 / Real.sqrt 2 := by positivity
  rw [div_eq_div_iff hpos.ne' (by norm_num)]
  nlinarith [suzukiThreshold₂_sq_eq]

/-- For every $r \ge 0$, Suzuki's control function satisfies $\theta(r) \le 1$. -/
theorem suzukiTheta_le_one {r : ℝ} (hr : 0 ≤ r) : suzukiTheta r ≤ 1 := by
  rcases lt_or_ge r ((Real.sqrt 5 - 1) / 2) with hr₁ | hr₁
  · exact (suzukiTheta_of_lt hr₁).le
  · rcases lt_or_ge r (1 / Real.sqrt 2) with hr₂ | hr₂
    · rw [suzukiTheta_of_mem_Ico hr₁ hr₂]
      have hr_pos : 0 < r := zero_lt_suzukiThreshold₁.trans_le hr₁
      rw [div_le_one (pow_pos hr_pos 2)]
      have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have h2r : Real.sqrt 5 ≤ 2 * r + 1 := by linarith
      nlinarith [two_lt_sqrt_five]
    · rw [suzukiTheta_of_le hr₂]
      exact div_le_one_of_le₀ (by linarith [hr]) (by linarith [hr])

/-- For every $r \in [0, 1)$, Suzuki's control function satisfies $1/2 < \theta(r)$. -/
theorem half_lt_suzukiTheta {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) : 1 / 2 < suzukiTheta r := by
  rcases lt_or_ge r ((Real.sqrt 5 - 1) / 2) with h₁ | h₁
  · rw [suzukiTheta_of_lt h₁]
    norm_num
  · rcases lt_or_ge r (1 / Real.sqrt 2) with h₂ | h₂
    · rw [suzukiTheta_of_mem_Ico h₁ h₂]
      have hr_pos : 0 < r := zero_lt_suzukiThreshold₁.trans_le h₁
      rw [div_lt_div_iff₀ (by norm_num) (pow_pos hr_pos 2)]
      have hsq : r ^ 2 < 1 / 2 := by
        rw [← suzukiThreshold₂_sq_eq]
        exact sq_lt_sq.mpr (by rwa [abs_of_nonneg hr₀, abs_of_pos (by positivity)])
      have h2r : 2 * r < 3 / 2 := by
        have hmul : 2 * r < 2 * (1 / Real.sqrt 2) := by linarith
        have heq : 2 * (1 / Real.sqrt 2) = Real.sqrt 2 := by
          rw [mul_one_div, div_eq_iff sqrt_two_pos.ne']
          exact (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm
        linarith [sqrt_two_lt_three_halves]
      linarith
    · rw [suzukiTheta_of_le h₂, div_lt_div_iff₀ (by norm_num) (by linarith [hr₀])]
      linarith [hr₁]

/-- For every $r \in [0, 1)$, Suzuki's control function is strictly positive. -/
theorem suzukiTheta_pos {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) : 0 < suzukiTheta r := by
  linarith [half_lt_suzukiTheta hr₀ hr₁]

/-- Suzuki's control function maps $[0, 1)$ into $(1/2, 1]$. -/
theorem suzukiTheta_mem_Ioc {r : ℝ} (hr : r ∈ Set.Ico 0 1) :
    suzukiTheta r ∈ Set.Ioc (1 / 2) 1 :=
  ⟨half_lt_suzukiTheta hr.1 hr.2, suzukiTheta_le_one hr.1⟩

private lemma eqOn_suzukiTheta_Iic :
    Set.EqOn suzukiTheta (fun _ ↦ (1 : ℝ)) (Set.Iic ((Real.sqrt 5 - 1) / 2)) := by
  intro r hr
  rcases lt_or_eq_of_le hr with hlt | rfl
  · exact suzukiTheta_of_lt hlt
  · exact suzukiTheta_sqrt_five_sub_one_div_two

private lemma eqOn_suzukiTheta_Icc :
    Set.EqOn suzukiTheta (fun r ↦ (1 - r) / r ^ 2)
      (Set.Icc ((Real.sqrt 5 - 1) / 2) (1 / Real.sqrt 2)) := by
  rintro r ⟨hr₁, hr₂⟩
  rcases lt_or_eq_of_le hr₂ with hlt | rfl
  · exact suzukiTheta_of_mem_Ico hr₁ hlt
  · exact suzukiTheta_suzukiThreshold₂_eq

private lemma eqOn_suzukiTheta_Ici :
    Set.EqOn suzukiTheta (fun r ↦ 1 / (1 + r)) (Set.Ici (1 / Real.sqrt 2)) :=
  fun _ hr ↦ suzukiTheta_of_le hr

/-- Suzuki's control function $\theta$ is antitone (nonincreasing) on $[0, 1)$. -/
theorem antitoneOn_suzukiTheta : AntitoneOn suzukiTheta (Set.Ico 0 1) := by
  have h₁ : AntitoneOn suzukiTheta (Set.Iic ((Real.sqrt 5 - 1) / 2)) :=
    fun u hu v hv _ ↦ by rw [eqOn_suzukiTheta_Iic hu, eqOn_suzukiTheta_Iic hv]
  have h₂ : AntitoneOn suzukiTheta (Set.Icc ((Real.sqrt 5 - 1) / 2) (1 / Real.sqrt 2)) := by
    intro u hu v hv huv
    rw [eqOn_suzukiTheta_Icc hu, eqOn_suzukiTheta_Icc hv]
    have hu_pos : 0 < u := zero_lt_suzukiThreshold₁.trans_le hu.1
    have hv_pos : 0 < v := hu_pos.trans_le huv
    have hv_lt_one : v < 1 :=
      hv.2.trans_lt ((div_lt_one sqrt_two_pos).mpr one_lt_sqrt_two)
    rw [div_le_div_iff₀ (pow_pos hv_pos 2) (pow_pos hu_pos 2)]
    have hdiff : (1 - v) * u ^ 2 ≤ (1 - u) * v ^ 2 := by
      have hpos : 0 ≤ (v - u) * (u * (1 - v) + v) :=
        mul_nonneg (sub_nonneg.mpr huv)
          (add_nonneg (mul_nonneg hu_pos.le (sub_pos.mpr hv_lt_one).le) hv_pos.le)
      nlinarith
    exact hdiff
  have h₁₂ : AntitoneOn suzukiTheta (Set.Iic (1 / Real.sqrt 2)) := by
    intro u hu v hv huv
    rcases le_total v ((Real.sqrt 5 - 1) / 2) with hv₁ | hv₁
    · exact h₁ (huv.trans hv₁) hv₁ huv
    · rcases le_total ((Real.sqrt 5 - 1) / 2) u with hu₁ | hu₁
      · exact h₂ ⟨hu₁, hu⟩ ⟨hv₁, hv⟩ huv
      · exact (h₂ ⟨le_rfl, suzukiThreshold₁_lt_suzukiThreshold₂.le⟩
          ⟨hv₁, hv⟩ hv₁).trans (h₁ hu₁ le_rfl hu₁)
  have h₃ : AntitoneOn suzukiTheta (Set.Ici (1 / Real.sqrt 2)) := by
    intro u hu v hv huv
    rw [eqOn_suzukiTheta_Ici hu, eqOn_suzukiTheta_Ici hv]
    have hu_pos : 0 < 1 + u := by linarith [zero_lt_suzukiThreshold₁,
      suzukiThreshold₁_lt_suzukiThreshold₂, show 1 / Real.sqrt 2 ≤ u from hu]
    exact one_div_le_one_div_of_le hu_pos (by linarith)
  intro u _ v _ huv
  rcases le_total v (1 / Real.sqrt 2) with hv₂ | hv₂
  · exact h₁₂ (huv.trans hv₂) hv₂ huv
  · rcases le_total (1 / Real.sqrt 2) u with hu₂ | hu₂
    · exact h₃ hu₂ hv₂ huv
    · exact (h₃ (le_rfl : 1 / Real.sqrt 2 ≤ 1 / Real.sqrt 2) hv₂ hv₂).trans
        (h₁₂ hu₂ le_rfl hu₂)

/-- Suzuki's control function $\theta$ is continuous on $[0, 1)$. -/
theorem continuousOn_suzukiTheta : ContinuousOn suzukiTheta (Set.Ico 0 1) := by
  have h₁ : ContinuousOn suzukiTheta (Set.Iic ((Real.sqrt 5 - 1) / 2)) :=
    continuousOn_const.congr eqOn_suzukiTheta_Iic
  have h₂ : ContinuousOn suzukiTheta (Set.Icc ((Real.sqrt 5 - 1) / 2) (1 / Real.sqrt 2)) := by
    refine (ContinuousOn.div (by fun_prop) (by fun_prop) ?_).congr eqOn_suzukiTheta_Icc
    intro r hr
    exact pow_ne_zero 2 (zero_lt_suzukiThreshold₁.trans_le hr.1).ne'
  have h₃ : ContinuousOn suzukiTheta (Set.Ici (1 / Real.sqrt 2)) := by
    refine (ContinuousOn.div continuousOn_const (by fun_prop) ?_).congr eqOn_suzukiTheta_Ici
    intro r hr
    have hr_pos : 0 < r :=
      (zero_lt_suzukiThreshold₁.trans suzukiThreshold₁_lt_suzukiThreshold₂).trans_le hr
    linarith
  have h₁₂ : ContinuousOn suzukiTheta (Set.Iic (1 / Real.sqrt 2)) := by
    have hunion :
        Set.Iic ((Real.sqrt 5 - 1) / 2) ∪
          Set.Icc ((Real.sqrt 5 - 1) / 2) (1 / Real.sqrt 2) =
          Set.Iic (1 / Real.sqrt 2) :=
      Iic_union_Icc_eq_Iic suzukiThreshold₁_lt_suzukiThreshold₂.le
    rw [← hunion]
    exact h₁.union_of_isClosed h₂ isClosed_Iic isClosed_Icc
  have hall : ContinuousOn suzukiTheta Set.univ := by
    rw [← Iic_union_Ici (a := 1 / Real.sqrt 2)]
    exact h₁₂.union_of_isClosed h₃ isClosed_Iic isClosed_Ici
  exact hall.mono (Set.subset_univ _)

/-- Quadratic threshold inequality $\theta(r) r^2 + r \le 1$ on $[0, 1/\sqrt{2})$. -/
theorem suzukiTheta_mul_sq_add_le_one {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1 / Real.sqrt 2) :
    suzukiTheta r * r ^ 2 + r ≤ 1 := by
  rcases lt_or_ge r ((Real.sqrt 5 - 1) / 2) with hlt | hge
  · rw [suzukiTheta_of_lt hlt, one_mul]
    have h2r : 2 * r + 1 < Real.sqrt 5 := by linarith
    have hsq : (2 * r + 1) ^ 2 < (Real.sqrt 5) ^ 2 :=
      sq_lt_sq.mpr (by rwa [abs_of_nonneg (by linarith [hr₀]), abs_of_pos (by positivity)])
    rw [Real.sq_sqrt (by norm_num)] at hsq
    nlinarith
  · rw [suzukiTheta_of_mem_Ico hge hr₁]
    have hr_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 (zero_lt_suzukiThreshold₁.trans_le hge).ne'
    rw [div_mul_cancel₀ _ hr_ne]
    linarith

end SuzukiTheta

/-! ### Suzuki Contractions and Hierarchy Bridges -/

section Defs

variable {X : Type*} [PseudoMetricSpace X]

/-- A self-mapping $T : X \to X$ on a pseudometric space is an *$r$-Suzuki contraction* if
$r \in [0, 1)$ and $\theta(r) \, d(x, Tx) \le d(x, y)$ implies $d(Tx, Ty) \le r \, d(x, y)$ for
all $x, y \in X$. -/
def IsSuzukiContractionWith (r : ℝ) (T : X → X) : Prop :=
  0 ≤ r ∧ r < 1 ∧
    ∀ x y : X, suzukiTheta r * dist x (T x) ≤ dist x y → dist (T x) (T y) ≤ r * dist x y

/-- Definitional unfolding of `Metric.IsSuzukiContractionWith`. -/
lemma isSuzukiContractionWith_def (r : ℝ) (T : X → X) :
    IsSuzukiContractionWith r T =
      (0 ≤ r ∧ r < 1 ∧
        ∀ x y : X, suzukiTheta r * dist x (T x) ≤ dist x y → dist (T x) (T y) ≤ r * dist x y) :=
  rfl

/-- Unfolding characterization of `Metric.IsSuzukiContractionWith`. -/
@[grind =]
lemma isSuzukiContractionWith_iff {r : ℝ} {T : X → X} :
    IsSuzukiContractionWith r T ↔
      0 ≤ r ∧ r < 1 ∧
        ∀ x y : X, suzukiTheta r * dist x (T x) ≤ dist x y → dist (T x) (T y) ≤ r * dist x y :=
  Iff.rfl

/-- The contraction parameter $r$ of an $r$-Suzuki contraction is nonnegative. -/
lemma IsSuzukiContractionWith.nonneg {r : ℝ} {T : X → X} (h : IsSuzukiContractionWith r T) :
    0 ≤ r :=
  h.1

/-- The contraction parameter $r$ of an $r$-Suzuki contraction is strictly less than $1$. -/
lemma IsSuzukiContractionWith.lt_one {r : ℝ} {T : X → X} (h : IsSuzukiContractionWith r T) :
    r < 1 :=
  h.2.1

/-- Conditional distance contraction inequality for an $r$-Suzuki contraction. -/
lemma IsSuzukiContractionWith.dist_le_mul {r : ℝ} {T : X → X} (h : IsSuzukiContractionWith r T)
    {x y : X} (hxy : suzukiTheta r * dist x (T x) ≤ dist x y) :
    dist (T x) (T y) ≤ r * dist x y :=
  h.2.2 x y hxy

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *Suzuki contraction* if it is an
$r$-Suzuki contraction for some $r \in [0, 1)$. -/
def IsSuzukiContraction (T : X → X) : Prop :=
  ∃ r, IsSuzukiContractionWith r T

/-- Definitional unfolding of `Metric.IsSuzukiContraction`. -/
lemma isSuzukiContraction_def (T : X → X) :
    IsSuzukiContraction T = (∃ r, IsSuzukiContractionWith r T) :=
  rfl

/-- Unfolding characterization of `Metric.IsSuzukiContraction`. -/
@[grind =]
lemma isSuzukiContraction_iff {T : X → X} :
    IsSuzukiContraction T ↔ ∃ r, IsSuzukiContractionWith r T :=
  Iff.rfl

/-- Every $r$-Suzuki contraction is a Suzuki contraction. -/
lemma IsSuzukiContractionWith.isSuzukiContraction {r : ℝ} {T : X → X}
    (h : IsSuzukiContractionWith r T) : IsSuzukiContraction T :=
  ⟨r, h⟩

end Defs

end Metric

namespace ContractingWith

/-- Every Banach `ContractingWith K` self-map on a metric space is a $K$-Suzuki contraction. -/
theorem isSuzukiContractionWith {X : Type*} [MetricSpace X] {K : ℝ≥0} {T : X → X}
    (hT : ContractingWith K T) : Metric.IsSuzukiContractionWith (K : ℝ) T :=
  ⟨K.coe_nonneg, NNReal.coe_lt_one.mpr hT.1, fun x y _ ↦ hT.dist_le_mul x y⟩

/-- Every Banach `ContractingWith K` self-map on a metric space is a Suzuki contraction. -/
theorem isSuzukiContraction {X : Type*} [MetricSpace X] {K : ℝ≥0} {T : X → X}
    (hT : ContractingWith K T) : Metric.IsSuzukiContraction T :=
  hT.isSuzukiContractionWith.isSuzukiContraction

end ContractingWith

/-! ### Orbit Decay and Suzuki's Fixed-Point Theorem -/

namespace Metric

section PseudoMetricOrbit

variable {X : Type*} [PseudoMetricSpace X] {r : ℝ} {T : X → X}

/-- Graphic step-contraction inequality $d(Tx, T^2 x) \le r \, d(x, Tx)$ for an $r$-Suzuki
contraction on a pseudometric space. -/
theorem IsSuzukiContractionWith.step_dist_le (h : IsSuzukiContractionWith r T) (x : X) :
    dist (T x) (T (T x)) ≤ r * dist x (T x) := by
  refine h.dist_le_mul ?_
  calc suzukiTheta r * dist x (T x)
      ≤ 1 * dist x (T x) :=
        mul_le_mul_of_nonneg_right (suzukiTheta_le_one h.nonneg) dist_nonneg
    _ = dist x (T x) := one_mul _

/-- Consecutive Picard iterate decay $d(T^{[n]} x, T^{[n+1]} x) \le r^n d(x, Tx)$ for an
$r$-Suzuki contraction on a pseudometric space. -/
theorem IsSuzukiContractionWith.dist_iterate_succ_le (h : IsSuzukiContractionWith r T) (x : X)
    (n : ℕ) : dist (T^[n] x) (T^[n + 1] x) ≤ r ^ n * dist x (T x) := by
  induction n with
  | zero => simp
  | succ k ih =>
    calc dist (T^[k + 1] x) (T^[k + 1 + 1] x)
        = dist (T (T^[k] x)) (T (T (T^[k] x))) := by
          rw [iterate_succ_apply', iterate_succ_apply', iterate_succ_apply']
      _ ≤ r * dist (T^[k] x) (T (T^[k] x)) := h.step_dist_le (T^[k] x)
      _ = r * dist (T^[k] x) (T^[k + 1] x) := by rw [← iterate_succ_apply' T k x]
      _ ≤ r * (r ^ k * dist x (T x)) := mul_le_mul_of_nonneg_left ih h.nonneg
      _ = r ^ (k + 1) * dist x (T x) := by rw [pow_succ', mul_assoc]

/-- Every Picard orbit $(T^{[n]} x_0)_{n \ge 0}$ of an $r$-Suzuki contraction on a pseudometric
space is a Cauchy sequence. -/
theorem IsSuzukiContractionWith.cauchySeq_iterate (h : IsSuzukiContractionWith r T) (x₀ : X) :
    CauchySeq (fun n ↦ T^[n] x₀) := by
  refine cauchySeq_of_le_geometric r (dist x₀ (T x₀)) h.lt_one fun n ↦ ?_
  simpa only [mul_comm] using h.dist_iterate_succ_le x₀ n

end PseudoMetricOrbit

section MetricFixedPoint

variable {X : Type*} [MetricSpace X] {r : ℝ} {T : X → X}

/-- Off-limit contraction: if a Picard orbit $(T^{[n]} x_0)_{n \ge 0}$ of an $r$-Suzuki
contraction on a metric space converges to $z$, then $d(z, Tx) \le r \, d(z, x)$ for every
$x \ne z$. -/
theorem IsSuzukiContractionWith.dist_limit_apply_le_of_ne {x₀ z : X}
    (h : IsSuzukiContractionWith r T) (hz : Filter.Tendsto (fun n ↦ T^[n] x₀) Filter.atTop (nhds z))
    {x : X} (hne : x ≠ z) : dist z (T x) ≤ r * dist z x := by
  have hz_succ : Tendsto (fun n ↦ T^[n + 1] x₀) atTop (𝓝 z) :=
    (tendsto_add_atTop_iff_nat 1).mpr hz
  have hdist_z : Tendsto (fun n ↦ dist (T^[n] x₀) z) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hz
  have hdist_step : Tendsto (fun n ↦ dist (T^[n] x₀) (T^[n + 1] x₀)) atTop (𝓝 0) := by
    simpa only [dist_self] using hz.dist hz_succ
  have hpos : 0 < dist z x / 3 := div_pos (dist_pos.mpr hne.symm) (by norm_num)
  have hev₁ : ∀ᶠ n in atTop, dist (T^[n] x₀) z < dist z x / 3 :=
    (tendsto_order.mp hdist_z).2 _ hpos
  have hev₂ : ∀ᶠ n in atTop, dist (T^[n] x₀) (T^[n + 1] x₀) < dist z x / 3 :=
    (tendsto_order.mp hdist_step).2 _ hpos
  have hev : ∀ᶠ n in atTop, dist (T^[n + 1] x₀) (T x) ≤ r * dist (T^[n] x₀) x := by
    filter_upwards [hev₁, hev₂] with n hn₁ hn₂
    rw [iterate_succ_apply']
    refine h.dist_le_mul ?_
    have hθ : suzukiTheta r * dist (T^[n] x₀) (T (T^[n] x₀)) ≤ dist (T^[n] x₀) (T (T^[n] x₀)) := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (suzukiTheta_le_one h.nonneg) dist_nonneg
    rw [iterate_succ_apply'] at hn₂
    have htri : dist z x ≤ dist z (T^[n] x₀) + dist (T^[n] x₀) x := dist_triangle z (T^[n] x₀) x
    rw [dist_comm z (T^[n] x₀)] at htri
    linarith
  have hlim_lhs : Tendsto (fun n ↦ dist (T^[n + 1] x₀) (T x)) atTop (𝓝 (dist z (T x))) :=
    hz_succ.dist tendsto_const_nhds
  have hlim_rhs : Tendsto (fun n ↦ r * dist (T^[n] x₀) x) atTop (𝓝 (r * dist z x)) :=
    tendsto_const_nhds.mul (hz.dist tendsto_const_nhds)
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev

/-- Fixed-point preservation: if a Picard orbit $(T^{[n]} x_0)_{n \ge 0}$ of an $r$-Suzuki
contraction on a metric space converges to $z$, then $Tz = z$. -/
theorem IsSuzukiContractionWith.isFixedPt_of_tendsto_iterate {x₀ z : X}
    (h : IsSuzukiContractionWith r T)
    (hz : Filter.Tendsto (fun n ↦ T^[n] x₀) Filter.atTop (nhds z)) :
    Function.IsFixedPt T z := by
  rcases le_or_gt (1 / Real.sqrt 2) r with hr₂ | hr₂
  · have hθ_eq : suzukiTheta r = 1 / (1 + r) := suzukiTheta_of_le hr₂
    have h1r : 0 < 1 + r := by linarith [h.nonneg]
    have hθ_mul : suzukiTheta r * (1 + r) = 1 := by
      rw [hθ_eq, one_div_mul_cancel h1r.ne']
    have hbound : ∀ n : ℕ,
        dist z (T z) ≤
          max (dist z (T^[n + 1] x₀) + r * dist (T^[n] x₀) z)
            (dist z (T^[n + 2] x₀) + r * dist (T^[n + 1] x₀) z) := by
      intro n
      by_cases hn : suzukiTheta r * dist (T^[n] x₀) (T (T^[n] x₀)) ≤ dist (T^[n] x₀) z
      · refine le_max_of_le_left ?_
        calc dist z (T z)
            ≤ dist z (T^[n + 1] x₀) + dist (T^[n + 1] x₀) (T z) := dist_triangle _ _ _
          _ ≤ dist z (T^[n + 1] x₀) + r * dist (T^[n] x₀) z := by
              rw [iterate_succ_apply']
              gcongr
              exact h.dist_le_mul hn
      · have hn' : suzukiTheta r * dist (T^[n + 1] x₀) (T (T^[n + 1] x₀)) ≤
            dist (T^[n + 1] x₀) z := by
          by_contra hneg
          push Not at hn hneg
          have hstep : dist (T^[n + 1] x₀) (T (T^[n + 1] x₀)) ≤
              r * dist (T^[n] x₀) (T (T^[n] x₀)) := by
            simpa only [iterate_succ_apply'] using h.step_dist_le (T^[n] x₀)
          have htri : dist (T^[n] x₀) (T (T^[n] x₀)) ≤
              dist (T^[n] x₀) z + dist (T^[n + 1] x₀) z := by
            rw [iterate_succ_apply']
            simpa only [dist_comm z] using dist_triangle (T^[n] x₀) z (T (T^[n] x₀))
          have hθ_pos : 0 < suzukiTheta r := suzukiTheta_pos h.nonneg h.lt_one
          have hmul :
              suzukiTheta r * dist (T^[n] x₀) (T (T^[n] x₀)) +
                  suzukiTheta r * dist (T^[n + 1] x₀) (T (T^[n + 1] x₀)) ≤
                dist (T^[n] x₀) (T (T^[n] x₀)) := by
            calc suzukiTheta r * dist (T^[n] x₀) (T (T^[n] x₀)) +
                    suzukiTheta r * dist (T^[n + 1] x₀) (T (T^[n + 1] x₀))
                ≤ suzukiTheta r * dist (T^[n] x₀) (T (T^[n] x₀)) +
                    suzukiTheta r * (r * dist (T^[n] x₀) (T (T^[n] x₀))) := by gcongr
              _ = (suzukiTheta r * (1 + r)) * dist (T^[n] x₀) (T (T^[n] x₀)) := by ring
              _ = dist (T^[n] x₀) (T (T^[n] x₀)) := by rw [hθ_mul, one_mul]
          linarith
        refine le_max_of_le_right ?_
        calc dist z (T z)
            ≤ dist z (T^[n + 2] x₀) + dist (T^[n + 2] x₀) (T z) := dist_triangle _ _ _
          _ ≤ dist z (T^[n + 2] x₀) + r * dist (T^[n + 1] x₀) z := by
              rw [show n + 2 = (n + 1) + 1 by rfl, iterate_succ_apply']
              gcongr
              exact h.dist_le_mul hn'
    have hz₁ : Tendsto (fun n ↦ T^[n + 1] x₀) atTop (𝓝 z) :=
      (tendsto_add_atTop_iff_nat 1).mpr hz
    have hz₂ : Tendsto (fun n ↦ T^[n + 2] x₀) atTop (𝓝 z) :=
      (tendsto_add_atTop_iff_nat 2).mpr hz
    have hlim₁ : Tendsto (fun n ↦ dist z (T^[n + 1] x₀) + r * dist (T^[n] x₀) z) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := z)).dist hz₁).add
        ((tendsto_const_nhds (x := r)).mul (hz.dist (tendsto_const_nhds (x := z))))
    have hlim₂ :
        Tendsto (fun n ↦ dist z (T^[n + 2] x₀) + r * dist (T^[n + 1] x₀) z) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := z)).dist hz₂).add
        ((tendsto_const_nhds (x := r)).mul (hz₁.dist (tendsto_const_nhds (x := z))))
    have hlim : Tendsto (fun n ↦
        max (dist z (T^[n + 1] x₀) + r * dist (T^[n] x₀) z)
          (dist z (T^[n + 2] x₀) + r * dist (T^[n + 1] x₀) z)) atTop (𝓝 0) := by
      simpa using hlim₁.max hlim₂
    have hzero : dist z (T z) = 0 :=
      le_antisymm (ge_of_tendsto hlim (Eventually.of_forall hbound)) dist_nonneg
    exact (dist_eq_zero.mp hzero).symm
  · by_contra hne
    have hTz_ne : T z ≠ z := hne
    have hd_pos : 0 < dist z (T z) := dist_pos.mpr hTz_ne.symm
    have hz_T2 : dist z (T (T z)) ≤ r * dist z (T z) :=
      h.dist_limit_apply_le_of_ne hz hTz_ne
    have hstep₁ : dist (T z) (T (T z)) ≤ r * dist z (T z) := h.step_dist_le z
    have hstep₂ : dist (T (T z)) (T (T (T z))) ≤ r ^ 2 * dist z (T z) := by
      calc dist (T (T z)) (T (T (T z)))
          ≤ r * dist (T z) (T (T z)) := h.step_dist_le (T z)
        _ ≤ r * (r * dist z (T z)) := mul_le_mul_of_nonneg_left hstep₁ h.nonneg
        _ = r ^ 2 * dist z (T z) := by ring
    have hθ_pos : 0 < suzukiTheta r := suzukiTheta_pos h.nonneg h.lt_one
    have hquad : suzukiTheta r * r ^ 2 + r ≤ 1 := suzukiTheta_mul_sq_add_le_one h.nonneg hr₂
    have hcond : suzukiTheta r * dist (T (T z)) (T (T (T z))) ≤ dist (T (T z)) z := by
      by_contra hlt
      push Not at hlt
      have htri : dist z (T z) ≤ dist z (T (T z)) + dist (T z) (T (T z)) := by
        simpa only [dist_comm (T (T z)) (T z)] using dist_triangle z (T (T z)) (T z)
      rw [dist_comm (T (T z)) z] at hlt
      have hmul₁ : suzukiTheta r * dist (T (T z)) (T (T (T z))) ≤
          suzukiTheta r * r ^ 2 * dist z (T z) := by
        calc suzukiTheta r * dist (T (T z)) (T (T (T z)))
            ≤ suzukiTheta r * (r ^ 2 * dist z (T z)) :=
              mul_le_mul_of_nonneg_left hstep₂ hθ_pos.le
          _ = suzukiTheta r * r ^ 2 * dist z (T z) := by ring
      have hsum : (suzukiTheta r * r ^ 2 + r) * dist z (T z) ≤ dist z (T z) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hquad hd_pos.le
      linarith
    have hT2_ne : T (T z) ≠ z := by
      intro heq
      rw [heq, dist_self] at hcond
      nlinarith [mul_pos hθ_pos hd_pos]
    have hT3_Tz : dist (T (T (T z))) (T z) ≤ r ^ 2 * dist z (T z) := by
      calc dist (T (T (T z))) (T z)
          ≤ r * dist (T (T z)) z := h.dist_le_mul hcond
        _ = r * dist z (T (T z)) := by rw [dist_comm]
        _ ≤ r * (r * dist z (T z)) := mul_le_mul_of_nonneg_left hz_T2 h.nonneg
        _ = r ^ 2 * dist z (T z) := by ring
    have hz_T3 : dist z (T (T (T z))) ≤ r ^ 2 * dist z (T z) := by
      calc dist z (T (T (T z)))
          ≤ r * dist z (T (T z)) := h.dist_limit_apply_le_of_ne hz hT2_ne
        _ ≤ r * (r * dist z (T z)) := mul_le_mul_of_nonneg_left hz_T2 h.nonneg
        _ = r ^ 2 * dist z (T z) := by ring
    have hr_sq : r ^ 2 < 1 / 2 := by
      rw [← suzukiThreshold₂_sq_eq]
      exact sq_lt_sq.mpr (by rwa [abs_of_nonneg h.nonneg, abs_of_pos (by positivity)])
    have htri₃ : dist z (T z) ≤ dist z (T (T (T z))) + dist (T (T (T z))) (T z) :=
      dist_triangle z (T (T (T z))) (T z)
    nlinarith

/-- Contraction around a fixed point: if $Tz = z$, then $d(Tx, z) \le r \, d(x, z)$ for every
$x \in X$. -/
theorem IsSuzukiContractionWith.dist_apply_le_of_isFixedPt {z : X}
    (h : IsSuzukiContractionWith r T) (hz : Function.IsFixedPt T z) (x : X) :
    dist (T x) z ≤ r * dist x z := by
  have hcond : suzukiTheta r * dist z (T z) ≤ dist z x := by
    rw [hz.eq, dist_self, mul_zero]
    exact dist_nonneg
  calc dist (T x) z
      = dist (T z) (T x) := by rw [hz.eq, dist_comm]
    _ ≤ r * dist z x := h.dist_le_mul hcond
    _ = r * dist x z := by rw [dist_comm]

/-- Uniqueness of fixed points for an $r$-Suzuki contraction on a metric space. -/
theorem IsSuzukiContractionWith.eq_of_isFixedPt {p q : X} (h : IsSuzukiContractionWith r T)
    (hp : Function.IsFixedPt T p) (hq : Function.IsFixedPt T q) : p = q := by
  have hle : dist p q ≤ r * dist p q := by
    simpa only [hp.eq] using h.dist_apply_le_of_isFixedPt hq p
  have hlt := h.lt_one
  exact dist_le_zero.mp (by nlinarith [dist_nonneg (x := p) (y := q)])

/-- Uniqueness of fixed points for a Suzuki contraction on a metric space. -/
theorem IsSuzukiContraction.eq_of_isFixedPt {p q : X} (h : IsSuzukiContraction T)
    (hp : Function.IsFixedPt T p) (hq : Function.IsFixedPt T q) : p = q :=
  let ⟨_, hr⟩ := h
  hr.eq_of_isFixedPt hp hq

variable [CompleteSpace X] [Nonempty X]

/-- **Suzuki's Fixed-Point Theorem** (explicit constant form): every $r$-Suzuki contraction on a
nonempty complete metric space admits a unique fixed point. -/
theorem IsSuzukiContractionWith.existsUnique_fixedPt (h : IsSuzukiContractionWith r T) :
    ∃! z : X, Function.IsFixedPt T z := by
  classical
  let x₀ : X := Classical.arbitrary X
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (h.cauchySeq_iterate x₀)
  have hfix : IsFixedPt T z := h.isFixedPt_of_tendsto_iterate hz
  exact ⟨z, hfix, fun w hw ↦ h.eq_of_isFixedPt hw hfix⟩

/-- Distinguished unique fixed point of an $r$-Suzuki contraction on a nonempty complete metric
space. -/
noncomputable def IsSuzukiContractionWith.fixedPoint (h : IsSuzukiContractionWith r T) : X :=
  h.existsUnique_fixedPt.choose

/-- Explicit definition of `Metric.IsSuzukiContractionWith.fixedPoint`. -/
lemma IsSuzukiContractionWith.fixedPoint_def (h : IsSuzukiContractionWith r T) :
    h.fixedPoint = h.existsUnique_fixedPt.choose :=
  rfl

/-- `Metric.IsSuzukiContractionWith.fixedPoint` is a fixed point of $T$. -/
theorem IsSuzukiContractionWith.isFixedPt_fixedPoint (h : IsSuzukiContractionWith r T) :
    Function.IsFixedPt T h.fixedPoint :=
  h.existsUnique_fixedPt.choose_spec.1

/-- Uniqueness characterization of `Metric.IsSuzukiContractionWith.fixedPoint`. -/
theorem IsSuzukiContractionWith.eq_fixedPoint_of_isFixedPt (h : IsSuzukiContractionWith r T)
    {z : X} (hz : Function.IsFixedPt T z) : z = h.fixedPoint :=
  h.existsUnique_fixedPt.choose_spec.2 z hz

/-- The fixed-point set of an $r$-Suzuki contraction on a nonempty complete metric space is the
singleton `{h.fixedPoint}`. -/
theorem IsSuzukiContractionWith.fixedPoints_eq_singleton (h : IsSuzukiContractionWith r T) :
    Function.fixedPoints T = {h.fixedPoint} := by
  ext z
  exact ⟨fun hz ↦ mem_singleton_iff.mpr (h.eq_fixedPoint_of_isFixedPt hz),
    fun hz ↦ (mem_singleton_iff.mp hz) ▸ h.isFixedPt_fixedPoint⟩

/-- Geometric convergence rate $d(T^{[n]} x, z) \le r^n d(x, z)$ to the unique fixed point of an
$r$-Suzuki contraction on a nonempty complete metric space. -/
theorem IsSuzukiContractionWith.dist_iterate_le_pow_mul (h : IsSuzukiContractionWith r T) (x : X)
    (n : ℕ) : dist (T^[n] x) h.fixedPoint ≤ r ^ n * dist x h.fixedPoint := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', pow_succ', mul_assoc]
    exact (h.dist_apply_le_of_isFixedPt h.isFixedPt_fixedPoint (T^[k] x)).trans
      (mul_le_mul_of_nonneg_left ih h.nonneg)

/-- Every Picard orbit $(T^{[n]} x)_{n \ge 0}$ of an $r$-Suzuki contraction on a nonempty complete
metric space converges to `h.fixedPoint`. -/
theorem IsSuzukiContractionWith.tendsto_iterate (h : IsSuzukiContractionWith r T) (x : X) :
    Filter.Tendsto (fun n ↦ T^[n] x) Filter.atTop (nhds h.fixedPoint) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (h.dist_iterate_le_pow_mul x) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h.nonneg h.lt_one).mul_const
    (dist x h.fixedPoint)

/-- **Suzuki's Fixed-Point Theorem**: every Suzuki contraction on a nonempty complete metric space
admits a unique fixed point. -/
theorem IsSuzukiContraction.existsUnique_fixedPt (h : IsSuzukiContraction T) :
    ∃! z : X, Function.IsFixedPt T z :=
  let ⟨_, hr⟩ := h
  hr.existsUnique_fixedPt

/-- **Suzuki's Fixed-Point and Convergence Theorem**: every Suzuki contraction on a nonempty
complete metric space admits a unique fixed point $z$ to which every Picard orbit converges. -/
theorem IsSuzukiContraction.exists_unique_fixedPt_and_tendsto_iterate (h : IsSuzukiContraction T) :
    ∃ z : X, Function.IsFixedPt T z ∧ (∀ w : X, Function.IsFixedPt T w → w = z) ∧
      ∀ x : X, Filter.Tendsto (fun n ↦ T^[n] x) Filter.atTop (nhds z) := by
  obtain ⟨r, hr⟩ := h
  exact ⟨hr.fixedPoint, hr.isFixedPt_fixedPoint,
    fun _ hw ↦ hr.eq_fixedPoint_of_isFixedPt hw, hr.tendsto_iterate⟩

end MetricFixedPoint

/-! ### Separating Discontinuous Witness and Counterexamples on $\mathbb{R}$ -/

section Witnesses

/-- Discontinuous $(1/2)$-Suzuki contraction $T_{\mathrm{S}} : \mathbb{R} \to \mathbb{R}$ defined
by $T_{\mathrm{S}}(x) = 0$ for $x \le 2$ and $T_{\mathrm{S}}(x) = -1/4$ for $x > 2$. -/
noncomputable def suzukiDiscontinuousMap (x : ℝ) : ℝ :=
  if x ≤ 2 then 0 else -1 / 4

/-- Explicit unfolding formula for `Metric.suzukiDiscontinuousMap`. -/
lemma suzukiDiscontinuousMap_def :
    suzukiDiscontinuousMap = fun x : ℝ ↦ if x ≤ 2 then 0 else -1 / 4 :=
  rfl

/-- Pointwise evaluation formula for `Metric.suzukiDiscontinuousMap`. -/
@[simp, grind =]
lemma suzukiDiscontinuousMap_apply (x : ℝ) :
    suzukiDiscontinuousMap x = if x ≤ 2 then 0 else -1 / 4 :=
  rfl

/-- `Metric.suzukiDiscontinuousMap` is a $(1/2)$-Suzuki contraction on $\mathbb{R}$. -/
theorem isSuzukiContractionWith_suzukiDiscontinuousMap :
    IsSuzukiContractionWith (1 / 2) suzukiDiscontinuousMap := by
  have hθ : suzukiTheta (1 / 2) = 1 := suzukiTheta_of_lt half_lt_suzukiThreshold₁
  refine ⟨by norm_num, by norm_num, fun x y hxy ↦ ?_⟩
  rw [hθ, one_mul] at hxy
  simp only [Real.dist_eq, suzukiDiscontinuousMap_apply] at hxy ⊢
  split_ifs at hxy ⊢ with hx hy hy
  · rw [sub_self, abs_zero]
    positivity
  · rw [sub_zero] at hxy
    have hsub : |(0 : ℝ) - (-1 / 4)| = 1 / 4 := by norm_num
    rw [hsub]
    linarith [le_abs_self x, neg_le_abs (x - y)]
  · have hsub : |(-1 / 4 : ℝ) - 0| = 1 / 4 := by norm_num
    rw [hsub]
    linarith [le_abs_self (x - (-1 / 4))]
  · rw [sub_self, abs_zero]
    positivity

/-- `Metric.suzukiDiscontinuousMap` is a Suzuki contraction on $\mathbb{R}$. -/
theorem isSuzukiContraction_suzukiDiscontinuousMap :
    IsSuzukiContraction suzukiDiscontinuousMap :=
  isSuzukiContractionWith_suzukiDiscontinuousMap.isSuzukiContraction

/-- `Metric.suzukiDiscontinuousMap` is discontinuous on $\mathbb{R}$. -/
theorem not_continuous_suzukiDiscontinuousMap : ¬ Continuous suzukiDiscontinuousMap :=
  not_continuous_of_right_seq_eq (x₀ := 2) (y := -1 / 4)
    (fun n ↦ by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp only [suzukiDiscontinuousMap_apply]
      split_ifs <;> [linarith; rfl])
    (by norm_num [suzukiDiscontinuousMap_apply])

/-- `Metric.suzukiDiscontinuousMap` is not a Banach contraction (`ContractingWith K`) for any
$K \in \mathbb{R}_{\ge 0}$. -/
theorem not_contractingWith_suzukiDiscontinuousMap (K : NNReal) :
    ¬ ContractingWith K suzukiDiscontinuousMap :=
  fun hK ↦ not_continuous_suzukiDiscontinuousMap hK.2.continuous

/-- Non-vacuity witness: there exists a `Nontrivial` complete metric space and a discontinuous
$(1/2)$-Suzuki contraction on it. -/
theorem exists_nontrivial_isSuzukiContraction :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X),
      Nontrivial X ∧ @CompleteSpace X m.toUniformSpace ∧
        ¬ Continuous[m.toUniformSpace.toTopologicalSpace, m.toUniformSpace.toTopologicalSpace] T ∧
        @IsSuzukiContractionWith X m.toPseudoMetricSpace (1 / 2) T :=
  ⟨ℝ, inferInstance, suzukiDiscontinuousMap, inferInstance, inferInstance,
    not_continuous_suzukiDiscontinuousMap, isSuzukiContractionWith_suzukiDiscontinuousMap⟩

/-- The identity map on $\mathbb{R}$ is not a Suzuki contraction. -/
theorem not_isSuzukiContraction_id_real : ¬ IsSuzukiContraction (id : ℝ → ℝ) :=
  fun h ↦ zero_ne_one (h.eq_of_isFixedPt (isFixedPt_id 0) (isFixedPt_id 1))

/-- The unit translation $x \mapsto x + 1$ on $\mathbb{R}$ is not a Suzuki contraction. -/
theorem not_isSuzukiContraction_add_one_real : ¬ IsSuzukiContraction (fun x : ℝ ↦ x + 1) := by
  intro h
  obtain ⟨z, hz, -⟩ := h.existsUnique_fixedPt
  have heq : z + 1 = z := hz
  linarith

end Witnesses

end Metric
