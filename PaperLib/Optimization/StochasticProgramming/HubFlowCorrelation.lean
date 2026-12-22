module

public import PaperLib.Optimization.Combinatorial.SubmodularSampling
public import PaperLib.Optimization.StochasticProgramming.PriceOfCorrelation

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Price of Correlation Lower Bounds for Hub-Capacity Flow and Submodular Cost Minimization

Canonical two-stage stochastic combinatorial optimization models over correlated Boolean demand
distributions and lower bounds on their Price of Correlation (Agrawal, Ding, Saberi, and Ye,
*Operations Research* 60(1):150–162, 2012, Examples 1 and 3):

* **Two-stage hub-capacity minimum cost flow**: `Optimization.twoStageMinCostFlowLoss` models
  first-stage hub capacity reservation `z : ℕ` at cost `c1 z` and second-stage overflow routing of
  unmet demand `|{i | y i = true}| - z` at cost `c2`, with exponential `(1 / 4) * 2 ^ d` Price of
  Correlation (`Optimization.exists_twoStageMinCostFlow_exp_gap`).
* **Two-stage stochastic monotone submodular cost minimization**:
  `Optimization.twoStageSubmodularMinLoss` compares set cost `c {i | y i = true}` (`z = true`)
  against fallback penalty `C` (`z = false`), achieving Price of Correlation `1 / C → e / (e - 1)`
  (`Optimization.exists_submodularMin_gap`, `Optimization.tendsto_submodularMin_gap`).

All results in this module rely only on standard Lean axioms.

## References

* Chris Cameron, Jason Hartford, Taylor Lundy, Kevin Leyton-Brown, *The Perils of Learning
  Before Optimizing*, arXiv:2106.10349 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal

namespace Optimization

section PrivateHelpers

private lemma pmf_sum_toReal {α : Type*} [Fintype α] (μ : PMF α) :
    (∑ x : α, (μ x).toReal) = 1 := by
  simp_rw [← PMF.toProbDist_apply]; exact μ.isProbDist_toProbDist.sum_eq_one

private lemma sum_pmf_const {α : Type*} [Fintype α] (μ : PMF α) (c : ℝ) :
    (∑ x : α, (μ x).toReal * c) = c := by rw [← Finset.sum_mul, pmf_sum_toReal, one_mul]

private lemma prodMarginal_eq_const {n : ℕ} (μ : PMF (Fin n → Bool)) (q : ℝ)
    (hq : ∀ i, boolMarginal μ i = q) (y : Fin n → Bool) :
    (prodMarginalPMF μ y).toReal = ∏ i : Fin n, if y i then q else 1 - q := by
  rw [prodMarginalPMF_apply]; exact Finset.prod_congr rfl fun i _ ↦ by rw [hq i]

private noncomputable def twoPointPMF {α : Type*} (y₁ y₀ : α) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : PMF α :=
  (bernoulliPMF q hq0 hq1).map (fun b : Bool ↦ if b then y₁ else y₀)

private lemma pmfExpect_twoPointPMF {α : Type*} (y₁ y₀ : α) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (g : α → ℝ) :
    pmfExpect (twoPointPMF y₁ y₀ q hq0 hq1) g = q * g y₁ + (1 - q) * g y₀ := by
  rw [twoPointPMF, pmfExpect_map_of_finite_support (Set.toFinite _), pmfExpect_eq_sum,
    Fintype.sum_bool, bernoulliPMF_apply, bernoulliPMF_apply]
  simp only [↓reduceIte, Bool.false_eq_true]

private noncomputable def uniformFinPMF {k : ℕ} (hk : 0 < k) : PMF (Fin k) :=
  PMF.ofFintype (fun _ ↦ ENNReal.ofReal (1 / (k : ℝ))) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul,
      nsmul_eq_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr hk.ne'), ENNReal.ofReal_one])

private lemma pmfExpect_map_uniformFinPMF {k : ℕ} {α : Type*} (hk : 0 < k) (f : Fin k → α)
    (g : α → ℝ) :
    pmfExpect ((uniformFinPMF hk).map f) g = (1 / (k : ℝ)) * ∑ i : Fin k, g (f i) := by
  rw [pmfExpect_map_of_finite_support (Set.toFinite _), pmfExpect_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [uniformFinPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by positivity)]

end PrivateHelpers

/-! ### 1. Two-Stage Hub-Capacity Minimum Cost Flow -/

section TwoStageMinCostFlow

/-- Two-stage hub-capacity minimum cost flow objective `c1 z + c2 (|{i | y i = true}| - z)`. -/
def twoStageMinCostFlowLoss {n : ℕ} (c1 c2 : ℕ → ℝ) (y : Fin n → Bool) (z : ℕ) : ℝ :=
  c1 z + c2 ((Finset.univ.filter (fun i ↦ y i)).card - z)

/-- Definitional formula for `Optimization.twoStageMinCostFlowLoss`. -/
theorem twoStageMinCostFlowLoss_def {n : ℕ} (c1 c2 : ℕ → ℝ) :
    twoStageMinCostFlowLoss c1 c2 = fun (y : Fin n → Bool) (z : ℕ) ↦
      c1 z + c2 ((Finset.univ.filter (fun i ↦ y i)).card - z) := by rfl

/-- Pointwise evaluation of `Optimization.twoStageMinCostFlowLoss`. -/
@[simp, grind =]
theorem twoStageMinCostFlowLoss_apply {n : ℕ} (c1 c2 : ℕ → ℝ) (y : Fin n → Bool) (z : ℕ) :
    twoStageMinCostFlowLoss c1 c2 y z =
      c1 z + c2 ((Finset.univ.filter (fun i ↦ y i)).card - z) := by rfl

/-- When `z` covers all active demands in `y`, `twoStageMinCostFlowLoss` equals `c1 z + c2 0`. -/
theorem twoStageMinCostFlowLoss_of_card_le {n : ℕ} (c1 c2 : ℕ → ℝ) (y : Fin n → Bool) {z : ℕ}
    (hz : (Finset.univ.filter (fun i ↦ y i)).card ≤ z) :
    twoStageMinCostFlowLoss c1 c2 y z = c1 z + c2 0 := by
  rw [twoStageMinCostFlowLoss_apply, Nat.sub_eq_zero_of_le hz]

/-- Reserving full hub capacity `z = n` yields loss `c1 n` whenever `c2 0 = 0`. -/
theorem twoStageMinCostFlowLoss_self {n : ℕ} {c1 c2 : ℕ → ℝ} (hc2 : c2 0 = 0)
    (y : Fin n → Bool) : twoStageMinCostFlowLoss c1 c2 y n = c1 n := by
  have hle := (Finset.card_filter_le Finset.univ (fun i : Fin n ↦ y i)).trans_eq
    (Fintype.card_fin n)
  rw [twoStageMinCostFlowLoss_of_card_le c1 c2 y hle, hc2, add_zero]

/-- Nonnegativity of `Optimization.twoStageMinCostFlowLoss` under nonnegative stage costs. -/
theorem twoStageMinCostFlowLoss_nonneg {n : ℕ} {c1 c2 : ℕ → ℝ} (hc1 : ∀ k, 0 ≤ c1 k)
    (hc2 : ∀ k, 0 ≤ c2 k) (y : Fin n → Bool) (z : ℕ) : 0 ≤ twoStageMinCostFlowLoss c1 c2 y z :=
  add_nonneg (hc1 z) (hc2 _)

/-- Under any `μ : PMF (Fin n → Bool)` with `c2 0 = 0`, expected loss at `z = n` is `c1 n`. -/
theorem stochasticLoss_twoStageMinCostFlowLoss_self {n : ℕ} (μ : PMF (Fin n → Bool))
    {c1 c2 : ℕ → ℝ} (hc2 : c2 0 = 0) :
    stochasticLoss μ (twoStageMinCostFlowLoss c1 c2) n = c1 n := by
  rw [stochasticLoss_apply]; simp_rw [twoStageMinCostFlowLoss_self hc2]; exact pmfExpect_const μ _

private lemma three_pow_ge_two_pow_succ {m : ℕ} (hm : 1 ≤ m) : 2 ^ (m + 2) ≤ 3 ^ (m + 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    calc 2 ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by ring
      _ ≤ 2 * 3 ^ (k + 1) := Nat.mul_le_mul_left 2 ih
      _ ≤ 3 * 3 ^ (k + 1) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 3 ^ (k + 1 + 1) := by ring

private lemma minCostFlow_surr_gt (d : ℕ) (hd2 : 2 ≤ d) (μ : PMF (Fin d → Bool))
    (hmarg : ∀ i : Fin d, boolMarginal μ i = 1 / (d : ℝ)) {z : ℕ} (hz : z ≤ d) (hne : z ≠ d - 1) :
    let c1 : ℕ → ℝ := fun w ↦ (w : ℝ)
    let c2 : ℕ → ℝ := fun x ↦ (3 / 4 : ℝ) * (d : ℝ) ^ d * (x : ℝ)
    (∑ y : Fin d → Bool, (prodMarginalPMF μ y).toReal * twoStageMinCostFlowLoss c1 c2 y (d - 1)) <
      ∑ y : Fin d → Bool, (prodMarginalPMF μ y).toReal * twoStageMinCostFlowLoss c1 c2 y z := by
  intro c1 c2; have hd : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1_real : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_sub1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd, Nat.cast_one]
  have hdd1 : (d : ℝ) ^ d = (d : ℝ) * (d : ℝ) ^ (d - 1) := by
    conv_lhs => arg 2; rw [← Nat.sub_add_cancel hd]
    rw [pow_succ']
  have hprod_mass := prodMarginal_eq_const μ (1 / (d : ℝ)) hmarg
  let allTrue : Fin d → Bool := fun _ ↦ true
  have hcnt_T : (Finset.univ.filter (fun i : Fin d ↦ allTrue i)).card = d := by simp [allTrue]
  have hprod_T : (prodMarginalPMF μ allTrue).toReal = (1 / (d : ℝ)) ^ d := by
    rw [hprod_mass]; simp [allTrue]
  have hL_prev : (∑ y : Fin d → Bool, (prodMarginalPMF μ y).toReal *
      twoStageMinCostFlowLoss c1 c2 y (d - 1)) = (d : ℝ) - 1 / 4 := by
    have hterm : ∀ y : Fin d → Bool,
        (prodMarginalPMF μ y).toReal * twoStageMinCostFlowLoss c1 c2 y (d - 1) =
          (prodMarginalPMF μ y).toReal * ((d - 1 : ℕ) : ℝ) +
            if y = allTrue then (3 / 4 : ℝ) else 0 := fun y ↦ by
      rw [twoStageMinCostFlowLoss_apply]
      by_cases hy : y = allTrue
      · subst hy; simp only [ite_true, hcnt_T, Nat.sub_sub_self hd]; dsimp only [c1, c2]
        simp only [Nat.cast_one, mul_one]; rw [mul_add, hprod_T, one_div_pow]
        have hcancel : (1 / (d : ℝ) ^ d) * ((3 / 4 : ℝ) * (d : ℝ) ^ d) = 3 / 4 := by
          field_simp [ne_of_gt hd_pos]
        rw [hcancel]
      · simp only [hy, ite_false]
        obtain ⟨i₁, hi₁⟩ : ∃ i : Fin d, y i = false := by
          by_contra! hall; exact hy (funext fun i ↦ Bool.eq_true_of_not_eq_false (hall i))
        have hcard_er : (Finset.univ.erase i₁).card = d - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ, Fintype.card_fin]
        have hle : (Finset.univ.filter (fun i : Fin d ↦ y i)).card ≤ d - 1 :=
          (Finset.card_le_card (t := Finset.univ.erase i₁) fun i hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_erase.mpr
              ⟨fun heq ↦ by subst heq; simp [hi₁] at hi, Finset.mem_univ i⟩).trans_eq hcard_er
        rw [Nat.sub_eq_zero_of_le hle]; simp [c1, c2]
    simp_rw [hterm, Finset.sum_add_distrib, sum_pmf_const, Finset.sum_ite_eq']
    simp [hd_sub1]; ring
  rw [hL_prev]
  by_cases hzd : z = d
  · subst z
    have hL_d : (∑ y : Fin d → Bool,
        (prodMarginalPMF μ y).toReal * twoStageMinCostFlowLoss c1 c2 y d) = d := by
      rw [← stochasticLoss_eq_sum,
        stochasticLoss_twoStageMinCostFlowLoss_self (prodMarginalPMF μ) (by simp [c2])]
    rw [hL_d]; linarith
  · have hz_le : z ≤ d - 2 := by omega
    let almostT : Fin d → Fin d → Bool := fun j i ↦ decide (i ≠ j)
    have hinj : Function.Injective almostT := fun j₁ j₂ h ↦ by simpa [almostT] using congrFun h j₁
    have hnot_mem : allTrue ∉ Finset.univ.image almostT := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro j hj; have hjj := congrFun hj j; simp [allTrue, almostT] at hjj
    have hcnt_A : ∀ j : Fin d,
        (Finset.univ.filter (fun i : Fin d ↦ almostT j i)).card = d - 1 := fun j ↦ by
      rw [show Finset.univ.filter (fun i : Fin d ↦ almostT j i) = Finset.univ.erase j from by
        ext i; simp [almostT, Finset.mem_erase],
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    have hprod_A : ∀ j : Fin d, (prodMarginalPMF μ (almostT j)).toReal =
        (1 - 1 / (d : ℝ)) * (1 / (d : ℝ)) ^ (d - 1) := fun j ↦ by
      rw [hprod_mass, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        show (if almostT j j then (1 / (d : ℝ)) else 1 - 1 / (d : ℝ)) = 1 - 1 / (d : ℝ) from by
          simp [almostT],
        show (∏ i ∈ Finset.univ.erase j,
            if almostT j i then (1 / (d : ℝ)) else 1 - 1 / (d : ℝ)) =
          ∏ _i ∈ Finset.univ.erase j, (1 / (d : ℝ)) from Finset.prod_congr rfl fun i hi ↦ by
            simp only [almostT, (Finset.mem_erase.mp hi).1, ne_eq, not_false_eq_true, decide_true,
              ite_true],
        Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin]
    let S : Finset (Fin d → Bool) := insert allTrue (Finset.univ.image almostT)
    have hsum_split : (∑ y : Fin d → Bool,
        (prodMarginalPMF μ y).toReal * twoStageMinCostFlowLoss c1 c2 y z) = (z : ℝ) +
          ∑ y : Fin d → Bool, (prodMarginalPMF μ y).toReal *
            c2 ((Finset.univ.filter (fun i : Fin d ↦ y i)).card - z) := by
      rw [show (∑ y : Fin d → Bool,
          (prodMarginalPMF μ y).toReal * twoStageMinCostFlowLoss c1 c2 y z) =
        ∑ y : Fin d → Bool, ((prodMarginalPMF μ y).toReal * (z : ℝ) +
          (prodMarginalPMF μ y).toReal * c2 ((Finset.univ.filter (fun i : Fin d ↦ y i)).card - z))
        from Finset.sum_congr rfl fun y _ ↦ by
          rw [twoStageMinCostFlowLoss_apply]; dsimp only [c1]; rw [mul_add],
        Finset.sum_add_distrib, sum_pmf_const]
    have hS_le : (∑ y ∈ S, (prodMarginalPMF μ y).toReal *
        c2 ((Finset.univ.filter (fun i : Fin d ↦ y i)).card - z)) ≤
          ∑ y : Fin d → Bool, (prodMarginalPMF μ y).toReal *
            c2 ((Finset.univ.filter (fun i : Fin d ↦ y i)).card - z) :=
      Finset.sum_le_univ_sum_of_nonneg fun y ↦
        mul_nonneg ENNReal.toReal_nonneg (by dsimp only [c2]; positivity)
    have hS_val : (∑ y ∈ S, (prodMarginalPMF μ y).toReal *
        c2 ((Finset.univ.filter (fun i : Fin d ↦ y i)).card - z)) =
          (3 / 4 : ℝ) * ((d : ℝ) - (z : ℝ)) +
            (d : ℝ) * ((3 / 4 : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 1 - (z : ℝ))) := by
      rw [Finset.sum_insert hnot_mem, Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
      have hT : (prodMarginalPMF μ allTrue).toReal *
          c2 ((Finset.univ.filter (fun i : Fin d ↦ allTrue i)).card - z) =
            (3 / 4 : ℝ) * ((d : ℝ) - (z : ℝ)) := by
        rw [hprod_T, hcnt_T, one_div_pow]; dsimp only [c2]; rw [Nat.cast_sub hz]
        field_simp [ne_of_gt hd_pos]
      have hA : ∀ j : Fin d, (prodMarginalPMF μ (almostT j)).toReal *
          c2 ((Finset.univ.filter (fun i : Fin d ↦ almostT j i)).card - z) =
            (3 / 4 : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 1 - (z : ℝ)) := fun j ↦ by
        rw [hprod_A j, hcnt_A j, one_div_pow]; dsimp only [c2]
        rw [Nat.cast_sub (by omega : z ≤ d - 1), hd_sub1, hdd1]; field_simp [ne_of_gt hd_pos]
      simp_rw [hA, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hT]
    have hrem_nn : 0 ≤ (3 / 4 : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 1 - (z : ℝ)) := by
      have : (z : ℝ) + 1 ≤ d := by exact_mod_cast (by omega : z + 1 ≤ d)
      nlinarith
    have hmul_ge := mul_le_mul_of_nonneg_right hd1_real hrem_nn
    have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    have hdz2 : (1 : ℝ) ≤ (d : ℝ) - 1 - (z : ℝ) := by
      have : (z : ℝ) + 2 ≤ d := by exact_mod_cast (by omega : z + 2 ≤ d)
      linarith
    have hcore : (1 / 2 : ℝ) ≤ ((3 / 4 : ℝ) * (d : ℝ) - 1) * ((d : ℝ) - 1 - (z : ℝ)) := by
      nlinarith
    linarith

/-- **Exponential $\Omega(2^d)$ Price of Correlation for hub-capacity minimum cost flow**: for
every `d ≥ 1`, there exists `μ : PMF (Fin d → Bool)` with marginals `1 / d` where `z = d` uniquely
minimizes `stochasticLoss μ` on `Set.Iic d` (`= d`), `prodMarginalPMF μ` uniquely selects
`zTwoStage` on `Set.Iic d`, and `priceOfCorrelation ≥ (1 / 4) * 2 ^ d`. -/
theorem exists_twoStageMinCostFlow_exp_gap (d : ℕ) (hd : 1 ≤ d) :
    let c1 : ℕ → ℝ := fun z ↦ (z : ℝ)
    let c2 : ℕ → ℝ := fun x ↦
      if d = 1 then 2 * (x : ℝ) else (3 / 4 : ℝ) * (d : ℝ) ^ d * (x : ℝ)
    let zTwoStage : ℕ := if d = 1 then 1 else d - 1
    ∃ μ : PMF (Fin d → Bool),
      c2 0 = 0 ∧ (∀ k, 0 < k → c1 k < c2 k) ∧
      (∀ i : Fin d, boolMarginal μ i = 1 / (d : ℝ)) ∧
      (∀ z ∈ Set.Iic d, z ≠ d →
        stochasticLoss μ (twoStageMinCostFlowLoss c1 c2) d <
          stochasticLoss μ (twoStageMinCostFlowLoss c1 c2) z) ∧
      stochasticLoss μ (twoStageMinCostFlowLoss c1 c2) d = d ∧
      zTwoStage ∈ Set.Iic d ∧
      (∀ z ∈ Set.Iic d, z ≠ zTwoStage →
        stochasticLoss (prodMarginalPMF μ) (twoStageMinCostFlowLoss c1 c2) zTwoStage <
          stochasticLoss (prodMarginalPMF μ) (twoStageMinCostFlowLoss c1 c2) z) ∧
      (1 / 4 : ℝ) * (2 : ℝ) ^ d ≤
        priceOfCorrelation μ (twoStageMinCostFlowLoss c1 c2) zTwoStage d := by
  intro c1 c2 zTwoStage
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1_real : (1 : ℝ) ≤ d := by exact_mod_cast hd
  let allTrue : Fin d → Bool := fun _ ↦ true; let allFalse : Fin d → Bool := fun _ ↦ false
  let μ := twoPointPMF allTrue allFalse (1 / (d : ℝ))
    (by positivity) (div_le_one_of_le₀ hd1_real (le_of_lt hd_pos))
  have hc2_zero : c2 0 = 0 := by dsimp only [c2]; split_ifs <;> simp
  have hc1_lt_c2 : ∀ k, 0 < k → c1 k < c2 k := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    dsimp only [c1, c2]; split_ifs with hd1
    · linarith
    · have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast (by omega : 2 ≤ d)
      have hdd : (2 : ℝ) ≤ (d : ℝ) ^ d := by
        linarith [pow_le_pow_right₀ hd1_real hd, pow_one (d : ℝ)]
      nlinarith
  have hcnt_T : (Finset.univ.filter (fun i : Fin d ↦ allTrue i)).card = d := by simp [allTrue]
  have hcnt_F : (Finset.univ.filter (fun i : Fin d ↦ allFalse i)).card = 0 := by simp [allFalse]
  have htrue_loss : ∀ z ≤ d, stochasticLoss μ (twoStageMinCostFlowLoss c1 c2) z =
      c1 z + (1 / (d : ℝ)) * c2 (d - z) := fun z _ ↦ by
    rw [stochasticLoss_apply, pmfExpect_twoPointPMF]
    simp only [twoStageMinCostFlowLoss_apply, hcnt_T, hcnt_F, Nat.zero_sub, hc2_zero, add_zero]
    ring
  have htrue_d : stochasticLoss μ (twoStageMinCostFlowLoss c1 c2) d = d :=
    stochasticLoss_twoStageMinCostFlowLoss_self μ hc2_zero
  have htrue_uniq : ∀ z ∈ Set.Iic d, z ≠ d →
      stochasticLoss μ (twoStageMinCostFlowLoss c1 c2) d <
        stochasticLoss μ (twoStageMinCostFlowLoss c1 c2) z := fun z hz hne ↦ by
    rw [Set.mem_Iic] at hz; rw [htrue_d, htrue_loss z hz]
    have hlt : z < d := lt_of_le_of_ne hz hne
    by_cases hd1 : d = 1
    · subst hd1; obtain rfl : z = 0 := by omega
      dsimp only [c1, c2]; norm_num
    · have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast (by omega : 2 ≤ d)
      have hdz : (1 : ℝ) ≤ ((d - z : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hlt
      have hdd1 : (d : ℝ) ^ d = (d : ℝ) * (d : ℝ) ^ (d - 1) := by
        conv_lhs => arg 2; rw [← Nat.sub_add_cancel hd]
        rw [pow_succ']
      have hpow1 : (2 : ℝ) ≤ (d : ℝ) ^ (d - 1) := by
        linarith [pow_le_pow_right₀ hd1_real (by omega : 1 ≤ d - 1), pow_one (d : ℝ)]
      have hcoef : (1 : ℝ) < (1 / (d : ℝ)) * ((3 / 4 : ℝ) * (d : ℝ) ^ d) := by
        have hcancel : (1 / (d : ℝ)) * ((3 / 4 : ℝ) * (d : ℝ) ^ d) =
            (3 / 4 : ℝ) * (d : ℝ) ^ (d - 1) := by rw [hdd1]; field_simp [ne_of_gt hd_pos]
        linarith
      have hcast : (z : ℝ) + ((d - z : ℕ) : ℝ) = d := by exact_mod_cast Nat.add_sub_of_le hz
      dsimp only [c1, c2]; simp only [hd1, ite_false]; nlinarith
  have hmarg : ∀ i : Fin d, boolMarginal μ i = 1 / (d : ℝ) := fun i ↦ by
    rw [← pmfVecExpect_boolVecToReal_eq_boolMarginal, pmfVecExpect_pi_apply,
      pmfExpect_twoPointPMF]; simp [allTrue, allFalse]
  refine ⟨μ, hc2_zero, hc1_lt_c2, hmarg, htrue_uniq, htrue_d, ?_, ?_, ?_⟩
  · rw [Set.mem_Iic]; dsimp only [zTwoStage]; split_ifs <;> omega
  · intro z hz hne; rw [Set.mem_Iic] at hz
    by_cases hd1 : d = 1
    · subst hd1; obtain rfl : z = 0 := by have : zTwoStage = 1 := rfl; omega
      have h1 : stochasticLoss (prodMarginalPMF μ) (twoStageMinCostFlowLoss c1 c2) 1 = 1 := by
        rw [stochasticLoss_twoStageMinCostFlowLoss_self (prodMarginalPMF μ) hc2_zero]
        dsimp only [c1]; norm_num
      have hm1 : (prodMarginalPMF μ allTrue).toReal = 1 := by
        rw [prodMarginal_eq_const μ _ hmarg]; norm_num [allTrue]
      have h2 : (2 : ℝ) ≤
          stochasticLoss (prodMarginalPMF μ) (twoStageMinCostFlowLoss c1 c2) 0 := by
        rw [stochasticLoss_eq_sum]
        refine (show (2 : ℝ) = (prodMarginalPMF μ allTrue).toReal *
            twoStageMinCostFlowLoss c1 c2 allTrue 0 from by
          rw [hm1, twoStageMinCostFlowLoss_apply, hcnt_T]; dsimp only [c1, c2]; norm_num) ▸
          Finset.single_le_sum (fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg
            (twoStageMinCostFlowLoss_nonneg (fun _ ↦ by dsimp [c1]; positivity)
              (fun _ ↦ by dsimp [c2]; positivity) y 0)) (Finset.mem_univ allTrue)
      change stochasticLoss (prodMarginalPMF μ) (twoStageMinCostFlowLoss c1 c2) 1 <
        stochasticLoss (prodMarginalPMF μ) (twoStageMinCostFlowLoss c1 c2) 0; linarith
    · rw [stochasticLoss_eq_sum, stochasticLoss_eq_sum]
      have hzTwo : zTwoStage = d - 1 := by simp [zTwoStage, hd1]
      have hce : ∀ w, c2 w = (3 / 4 : ℝ) * (d : ℝ) ^ d * (w : ℝ) := fun w ↦ by
        dsimp only [c2]; simp [hd1]
      have hgoal := minCostFlow_surr_gt d (by omega) μ hmarg hz (by rwa [hzTwo] at hne)
      dsimp only at hgoal; rw [hzTwo]; simp_rw [twoStageMinCostFlowLoss_apply, hce]; exact hgoal
  · rw [priceOfCorrelation_apply, htrue_d]
    by_cases hd1 : d = 1
    · subst hd1; have hzTwo : zTwoStage = 1 := rfl; rw [hzTwo, htrue_d]; norm_num
    · have hzTwo : zTwoStage = d - 1 := by simp [zTwoStage, hd1]
      rw [hzTwo, htrue_loss (d - 1) (Nat.sub_le d 1), Nat.sub_sub_self hd]
      have hd_sub1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd, Nat.cast_one]
      have hdd1 : (d : ℝ) ^ d = (d : ℝ) * (d : ℝ) ^ (d - 1) := by
        conv_lhs => arg 2; rw [← Nat.sub_add_cancel hd]
        rw [pow_succ']
      have hloss_num : c1 (d - 1) + (1 / (d : ℝ)) * c2 1 =
          (d : ℝ) - 1 + (3 / 4 : ℝ) * (d : ℝ) ^ (d - 1) := by
        dsimp only [c1, c2]; simp only [hd1, ite_false, hd_sub1, Nat.cast_one, mul_one, hdd1]
        field_simp [ne_of_gt hd_pos]
      rw [hloss_num, le_div_iff₀ hd_pos]
      have hpoly : (d : ℝ) * (2 : ℝ) ^ d ≤ 4 * (d : ℝ) - 4 + 3 * (d : ℝ) ^ (d - 1) := by
        by_cases hd2_eq : d = 2
        · subst hd2_eq; norm_num
        · have hd3 : 3 ≤ d := by omega
          obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
          have hpow_real : (2 : ℝ) ^ (m + 2) ≤ (3 : ℝ) ^ (m + 1) := by
            exact_mod_cast three_pow_ge_two_pow_succ (by omega : 1 ≤ m)
          have hm_le : (3 : ℝ) ^ m ≤ ((m + 2 : ℕ) : ℝ) ^ m :=
            pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hd3) m
          have h1 : ((m + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 2) ≤
              3 * ((m + 2 : ℕ) : ℝ) ^ (m + 1) := by
            calc ((m + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 2) ≤
                  ((m + 2 : ℕ) : ℝ) * (3 : ℝ) ^ (m + 1) :=
                mul_le_mul_of_nonneg_left hpow_real (by positivity)
              _ = 3 * (((m + 2 : ℕ) : ℝ) * (3 : ℝ) ^ m) := by ring
              _ ≤ 3 * (((m + 2 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) ^ m) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hm_le (by positivity)) (by norm_num)
              _ = 3 * ((m + 2 : ℕ) : ℝ) ^ (m + 1) := by ring
          have hm_pos : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
          have hcast_m2 : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
          rw [show m + 2 - 1 = m + 1 by omega]; rw [hcast_m2] at h1 ⊢; linarith
      linarith

end TwoStageMinCostFlow

/-! ### 2. Stochastic Monotone Submodular Cost Minimization -/

section StochasticSubmodularMin

/-- Two-stage stochastic submodular cost minimization objective (`z = true` vs fallback `C`). -/
def twoStageSubmodularMinLoss {n : ℕ} (c : Finset (Fin n) → ℝ) (C : ℝ) (y : Fin n → Bool)
    (z : Bool) : ℝ := if z then c (Finset.univ.filter (fun i ↦ y i)) else C

/-- Definitional formula for `Optimization.twoStageSubmodularMinLoss`. -/
theorem twoStageSubmodularMinLoss_def {n : ℕ} (c : Finset (Fin n) → ℝ) (C : ℝ) :
    twoStageSubmodularMinLoss c C = fun (y : Fin n → Bool) (z : Bool) ↦
      if z then c (Finset.univ.filter (fun i ↦ y i)) else C := by rfl

/-- Pointwise evaluation of `Optimization.twoStageSubmodularMinLoss`. -/
@[simp low, grind =]
theorem twoStageSubmodularMinLoss_apply {n : ℕ} (c : Finset (Fin n) → ℝ) (C : ℝ)
    (y : Fin n → Bool) (z : Bool) :
    twoStageSubmodularMinLoss c C y z =
      if z then c (Finset.univ.filter (fun i ↦ y i)) else C := by rfl

/-- Evaluating `Optimization.twoStageSubmodularMinLoss` at `z = true`. -/
@[simp]
theorem twoStageSubmodularMinLoss_true {n : ℕ} (c : Finset (Fin n) → ℝ) (C : ℝ)
    (y : Fin n → Bool) :
    twoStageSubmodularMinLoss c C y true = c (Finset.univ.filter (fun i ↦ y i)) := by rfl

/-- Evaluating `Optimization.twoStageSubmodularMinLoss` at `z = false`. -/
@[simp]
theorem twoStageSubmodularMinLoss_false {n : ℕ} (c : Finset (Fin n) → ℝ) (C : ℝ)
    (y : Fin n → Bool) : twoStageSubmodularMinLoss c C y false = C := by rfl

/-- Under any `μ : PMF (Fin n → Bool)`, the fallback decision `z = false` incurs loss `C`. -/
theorem stochasticLoss_twoStageSubmodularMinLoss_false {n : ℕ} (μ : PMF (Fin n → Bool))
    (c : Finset (Fin n) → ℝ) (C : ℝ) :
    stochasticLoss μ (twoStageSubmodularMinLoss c C) false = C := by
  rw [stochasticLoss_apply]; simp_rw [twoStageSubmodularMinLoss_false]; exact pmfExpect_const μ C

/-- Under any `μ`, `z = true` incurs expected set cost `∑ y, (μ y).toReal * c S(y)`. -/
theorem stochasticLoss_twoStageSubmodularMinLoss_true {n : ℕ} (μ : PMF (Fin n → Bool))
    (c : Finset (Fin n) → ℝ) (C : ℝ) :
    stochasticLoss μ (twoStageSubmodularMinLoss c C) true =
      ∑ y : Fin n → Bool, (μ y).toReal * c (Finset.univ.filter (fun i ↦ y i)) := by
  rw [stochasticLoss_eq_sum]; simp_rw [twoStageSubmodularMinLoss_true]

/-- **Asymptotic $e / (e - 1)$ limit for stochastic monotone submodular cost minimization**. -/
theorem tendsto_submodularMin_gap :
    Filter.Tendsto
      (fun d : ℕ ↦
        (1 : ℝ) / (1 - (1 - 1 / (d : ℝ)) ^ d + (1 / (d : ℝ)) * (1 - 1 / (d : ℝ)) ^ d))
      Filter.atTop (nhds (Real.exp 1 / (Real.exp 1 - 1))) := by
  have hpow : Filter.Tendsto (fun d : ℕ ↦ (1 - 1 / (d : ℝ)) ^ d)
      Filter.atTop (nhds (Real.exp (-1))) :=
    (Real.tendsto_one_add_div_pow_exp (-1)).congr fun d ↦ by ring
  have hinv : Filter.Tendsto (fun d : ℕ ↦ (1 : ℝ) / (d : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hden : Filter.Tendsto
      (fun d : ℕ ↦ 1 - (1 - 1 / (d : ℝ)) ^ d + (1 / (d : ℝ)) * (1 - 1 / (d : ℝ)) ^ d)
      Filter.atTop (nhds (1 - (Real.exp 1)⁻¹)) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).add (hinv.mul hpow)
    rwa [show 1 - Real.exp (-1) + 0 * Real.exp (-1) = 1 - (Real.exp 1)⁻¹ by
      rw [Real.exp_neg]; ring] at h
  have hne0 : 1 - (Real.exp 1)⁻¹ ≠ 0 := by
    linarith [inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr zero_lt_one)]
  have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div hden hne0
  exact (show (1 : ℝ) / (1 - (Real.exp 1)⁻¹) = Real.exp 1 / (Real.exp 1 - 1) from by
    field_simp [ne_of_gt (Real.exp_pos 1)]) ▸ hdiv

/-- **Price of Correlation for stochastic monotone submodular cost minimization**: for `d ≥ 2`,
`c S := if S.Nonempty then 1 else 0` is monotone and submodular (`TauCeti.IsSubmodular`), and
under uniform singleton demand `μ` with marginals `1 / d`, `z = false` strictly minimizes the true
expected loss (`= C < 1`), `z = true` strictly minimizes `prodMarginalPMF μ` (true loss `= 1`),
and `priceOfCorrelation μ (twoStageSubmodularMinLoss c C) true false = 1 / C → e / (e - 1)`. -/
theorem exists_submodularMin_gap (d : ℕ) (hd : 2 ≤ d) :
    let c : Finset (Fin d) → ℝ := fun S ↦ if S.Nonempty then 1 else 0
    let C : ℝ := 1 - (1 - 1 / (d : ℝ)) ^ d + (1 / (d : ℝ)) * (1 - 1 / (d : ℝ)) ^ d
    Monotone c ∧ TauCeti.IsSubmodular c ∧
    (∃ μ : PMF (Fin d → Bool),
      (∀ i : Fin d, boolMarginal μ i = 1 / (d : ℝ)) ∧
      stochasticLoss μ (twoStageSubmodularMinLoss c C) false <
        stochasticLoss μ (twoStageSubmodularMinLoss c C) true ∧
      stochasticLoss μ (twoStageSubmodularMinLoss c C) false = C ∧
      stochasticLoss (prodMarginalPMF μ) (twoStageSubmodularMinLoss c C) true <
        stochasticLoss (prodMarginalPMF μ) (twoStageSubmodularMinLoss c C) false ∧
      stochasticLoss μ (twoStageSubmodularMinLoss c C) true = 1 ∧
      priceOfCorrelation μ (twoStageSubmodularMinLoss c C) true false = 1 / C) ∧
    Filter.Tendsto
      (fun n : ℕ ↦
        (1 : ℝ) / (1 - (1 - 1 / (n : ℝ)) ^ n + (1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) ^ n))
      Filter.atTop (nhds (Real.exp 1 / (Real.exp 1 - 1))) := by
  intro c C
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hc_mono : Monotone c := fun S T hST ↦ by
    dsimp only [c]; split_ifs with hS hT
    exacts [le_rfl, absurd (hS.mono hST) hT, zero_le_one, le_rfl]
  have hc_sub : TauCeti.IsSubmodular c := by
    rw [TauCeti.isSubmodular_def]; intro S T; dsimp only [c]
    by_cases hS : S.Nonempty <;> by_cases hT : T.Nonempty
    · have h1 : (if (S ∪ T).Nonempty then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      have h2 : (if (S ∩ T).Nonempty then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      simp [hS, hT]; linarith
    · simp [Finset.not_nonempty_iff_eq_empty.mp hT, hS]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hS, hT]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.not_nonempty_iff_eq_empty.mp hT]
  let ySing : Fin d → Fin d → Bool := fun i j ↦ decide (j = i)
  let μ := (uniformFinPMF (by omega : 0 < d)).map ySing
  have hmarg : ∀ j : Fin d, boolMarginal μ j = 1 / (d : ℝ) := fun j ↦ by
    rw [← pmfVecExpect_boolVecToReal_eq_boolMarginal, pmfVecExpect_pi_apply,
      pmfExpect_map_uniformFinPMF]
    have hsum : (∑ i : Fin d, boolVecToReal (ySing i) j) = 1 := by simp [ySing]
    rw [hsum, mul_one]
  have hprod_mass := prodMarginal_eq_const μ (1 / (d : ℝ)) hmarg
  have hfalse_true : stochasticLoss μ (twoStageSubmodularMinLoss c C) false = C :=
    stochasticLoss_twoStageSubmodularMinLoss_false μ c C
  have htrue_true : stochasticLoss μ (twoStageSubmodularMinLoss c C) true = 1 := by
    rw [stochasticLoss_apply]; simp_rw [twoStageSubmodularMinLoss_true]
    rw [pmfExpect_map_uniformFinPMF]
    have hsum : (∑ i : Fin d, c (Finset.univ.filter (fun j ↦ ySing i j))) = d := by
      rw [show (∑ i : Fin d, c (Finset.univ.filter (fun j ↦ ySing i j))) =
          ∑ _i : Fin d, (1 : ℝ) from Finset.sum_congr rfl fun i _ ↦ by
            have hs : Finset.univ.filter (fun j : Fin d ↦ ySing i j) = {i} := by
              ext j; simp [ySing]
            simp [c, hs],
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hsum, one_div_mul_cancel (ne_of_gt hd_pos)]
  have hr_pos : 0 < (1 - 1 / (d : ℝ)) ^ d := by
    have : 1 / (d : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hd_ge2
    exact pow_pos (by linarith) d
  have hC_lt1 : C < 1 := by
    have : 1 / (d : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hd_ge2
    have hprod : 0 < (1 - 1 / (d : ℝ)) * (1 - 1 / (d : ℝ)) ^ d := mul_pos (by linarith) hr_pos
    dsimp only [C]; linarith
  have hsurr_false :
      stochasticLoss (prodMarginalPMF μ) (twoStageSubmodularMinLoss c C) false = C :=
    stochasticLoss_twoStageSubmodularMinLoss_false (prodMarginalPMF μ) c C
  have hsurr_true :
      stochasticLoss (prodMarginalPMF μ) (twoStageSubmodularMinLoss c C) true =
        1 - (1 - 1 / (d : ℝ)) ^ d := by
    rw [stochasticLoss_twoStageSubmodularMinLoss_true]
    let yAllF : Fin d → Bool := fun _ ↦ false
    have hterm : ∀ y : Fin d → Bool,
        (prodMarginalPMF μ y).toReal * c (Finset.univ.filter (fun i ↦ y i)) =
          (prodMarginalPMF μ y).toReal -
            if y = yAllF then (1 - 1 / (d : ℝ)) ^ d else 0 := fun y ↦ by
      by_cases hy : y = yAllF
      · subst hy
        have hempty : Finset.univ.filter (fun i : Fin d ↦ yAllF i) = ∅ := by ext i; simp [yAllF]
        have hw : (prodMarginalPMF μ yAllF).toReal = (1 - 1 / (d : ℝ)) ^ d := by
          rw [hprod_mass]; simp [yAllF]
        rw [hempty]; simp [c, hw]
      · obtain ⟨i, hi⟩ : ∃ i : Fin d, y i = true := by
          by_contra! hall; exact hy (funext fun i ↦ Bool.eq_false_iff.mpr (hall i))
        have hne : (Finset.univ.filter (fun i : Fin d ↦ y i)).Nonempty :=
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        simp [c, hne, hy]
    simp_rw [hterm, Finset.sum_sub_distrib, pmf_sum_toReal, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have hsurr_lt :
      stochasticLoss (prodMarginalPMF μ) (twoStageSubmodularMinLoss c C) true <
        stochasticLoss (prodMarginalPMF μ) (twoStageSubmodularMinLoss c C) false := by
    rw [hsurr_true, hsurr_false]
    have hpos_term : 0 < (1 / (d : ℝ)) * (1 - 1 / (d : ℝ)) ^ d :=
      mul_pos (one_div_pos.mpr hd_pos) hr_pos
    dsimp only [C]; linarith
  have hpoc : priceOfCorrelation μ (twoStageSubmodularMinLoss c C) true false = 1 / C := by
    rw [priceOfCorrelation_apply, htrue_true, hfalse_true]
  refine ⟨hc_mono, hc_sub, ⟨μ, hmarg, ?_, hfalse_true, hsurr_lt, htrue_true, hpoc⟩,
    tendsto_submodularMin_gap⟩
  rw [hfalse_true, htrue_true]; exact hC_lt1

end StochasticSubmodularMin

end Optimization
