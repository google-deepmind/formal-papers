module

public import PaperLib.MeasureTheory.Function.KyFanMetric
public import PaperLib.NumericalAnalysis.NeuralNetwork.NonPolynomialUniversal

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Hornik–Stinchcombe–White Universal Approximation for General Squashing Activations

This module establishes (under standard Lean axioms) the Hornik–Stinchcombe–White (1989) universal
approximation theorem for single-hidden-layer zero-outer-bias feedforward neural networks
(`NeuralNetwork.ANN.singleHiddenLayerZeroBias` and `NeuralNetwork.ANN.singleHiddenLayerMulti`)
with an arbitrary (possibly discontinuous) monotone squashing activation function
`σ : ℝ → ℝ` having finite asymptotic limits `a < b` at `-∞` and `+∞`.

## Main declarations

- **Squashing activations**:
  `NeuralNetwork.IsSquashingOn`, `NeuralNetwork.isSquashingOn_def`,
  `NeuralNetwork.IsSquashing`, `NeuralNetwork.isSquashing_def`,
  `NeuralNetwork.IsSquashingOn.mem_Icc`, `NeuralNetwork.IsSquashingOn.measurable`,
  `NeuralNetwork.IsSquashingOn.not_isPolynomialFun`, `NeuralNetwork.isSquashing_sigmoid`,
  `NeuralNetwork.isSquashing_heaviside`.
- **Global uniform staircase approximation of `Real.sigmoid`**:
  `NeuralNetwork.exists_singleHiddenLayerZeroBias_approx_sigmoid`.
- **Compact uniform universal approximation (Hornik–Stinchcombe–White 1989)**:
  `NeuralNetwork.exists_singleHiddenLayerZeroBias_squashing_approx_compact`,
  `NeuralNetwork.exists_singleHiddenLayerMulti_squashing_approx_compact`.
- **Ky Fan / convergence-in-measure universal approximation (Hornik–Stinchcombe–White 1989)**:
  `NeuralNetwork.exists_singleHiddenLayerZeroBias_squashing_kyFanEDist_lt`,
  `NeuralNetwork.exists_singleHiddenLayerMulti_squashing_sum_kyFanEDist_lt`.
- **Sharpness witness**:
  `NeuralNetwork.not_exists_const_squashing_approx_compact`.

## References

* Avneet Kaur, Kirsten Morris, *State estimator design using Jordan based long short-term memory
  networks*, arXiv:2502.04518 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Topology

namespace NeuralNetwork

/-! ### Squashing Activation Functions -/

section SquashingDefs

/-- A function `σ : ℝ → ℝ` is a squashing (generalized sigmoidal) activation function with range
limits `[a, b]` (`a < b`) if `σ` is monotone non-decreasing, approaches `a` as `z → -∞`, and
approaches `b` as `z → +∞`. Continuity is not required. -/
def IsSquashingOn (a b : ℝ) (σ : ℝ → ℝ) : Prop :=
  a < b ∧ Monotone σ ∧ Tendsto σ atBot (𝓝 a) ∧ Tendsto σ atTop (𝓝 b)

lemma isSquashingOn_def (a b : ℝ) (σ : ℝ → ℝ) :
    IsSquashingOn a b σ ↔
      a < b ∧ Monotone σ ∧ Tendsto σ atBot (𝓝 a) ∧ Tendsto σ atTop (𝓝 b) :=
  Iff.rfl

/-- A standard `[0, 1]`-valued squashing function in the sense of Hornik–Stinchcombe–White (1989):
monotone non-decreasing with `lim_{z → -∞} σ(z) = 0` and `lim_{z → +∞} σ(z) = 1`. -/
def IsSquashing (σ : ℝ → ℝ) : Prop :=
  IsSquashingOn 0 1 σ

lemma isSquashing_def (σ : ℝ → ℝ) :
    IsSquashing σ ↔
      (0 : ℝ) < 1 ∧ Monotone σ ∧ Tendsto σ atBot (𝓝 0) ∧ Tendsto σ atTop (𝓝 1) :=
  Iff.rfl

/-- Every value of a squashing function `IsSquashingOn a b σ` lies in `[a, b]`. -/
theorem IsSquashingOn.mem_Icc {a b : ℝ} {σ : ℝ → ℝ} (hσ : IsSquashingOn a b σ) (z : ℝ) :
    σ z ∈ Icc a b := by
  rcases hσ with ⟨_, hmono, hbot, htop⟩
  refine ⟨?_, ?_⟩
  · exact le_of_tendsto hbot (eventually_atBot.mpr ⟨z, fun y hy ↦ hmono hy⟩)
  · exact ge_of_tendsto htop (eventually_atTop.mpr ⟨z, fun y hy ↦ hmono hy⟩)

/-- Every squashing function is Borel measurable (as a monotone real function). -/
theorem IsSquashingOn.measurable {a b : ℝ} {σ : ℝ → ℝ} (hσ : IsSquashingOn a b σ) :
    Measurable σ :=
  hσ.2.1.measurable

/-- No squashing function `IsSquashingOn a b σ` (`a < b`) is a polynomial function on `ℝ`:
every non-constant polynomial is unbounded, whereas a squashing function is bounded and
non-constant. -/
theorem IsSquashingOn.not_isPolynomialFun {a b : ℝ} {σ : ℝ → ℝ} (hσ : IsSquashingOn a b σ) :
    ¬ IsPolynomialFun σ := by
  rintro ⟨p, hp⟩
  have hten : Tendsto (fun x : ℝ ↦ p.eval x) atTop (𝓝 b) :=
    hσ.2.2.2.congr fun x ↦ (hp x).symm
  have hpC : p = Polynomial.C b := Polynomial.tendsto_atTop_nhds_iff.mp hten
  have hconst : ∀ x y : ℝ, σ x = σ y := fun x y ↦ by
    rw [← hp x, ← hp y, hpC]
    simp
  have ha : σ 0 = a := tendsto_nhds_unique
    ((tendsto_const_nhds (x := σ 0)).congr fun x ↦ hconst 0 x) hσ.2.2.1
  have hb : σ 0 = b := tendsto_nhds_unique
    ((tendsto_const_nhds (x := σ 0)).congr fun x ↦ hconst 0 x) hσ.2.2.2
  linarith [hσ.1]

/-- The logistic sigmoid `Real.sigmoid` is a standard `[0, 1]`-valued squashing function. -/
theorem isSquashing_sigmoid : IsSquashing Real.sigmoid := by
  refine ⟨zero_lt_one, Real.sigmoid_strictMono.monotone, ?_, ?_⟩
  · exact Real.tendsto_sigmoid_atBot
  · exact Real.tendsto_sigmoid_atTop

/-- The Heaviside step function `fun z ↦ if 0 ≤ z then 1 else 0` is a discontinuous `[0, 1]`-valued
squashing function. -/
theorem isSquashing_heaviside : IsSquashing (fun z : ℝ ↦ if 0 ≤ z then (1 : ℝ) else 0) := by
  refine ⟨zero_lt_one, ?_, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : 0 ≤ x
    · have hy : 0 ≤ y := hx.trans hxy
      simp [hx, hy]
    · by_cases hy : 0 ≤ y <;> simp [hx, hy]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with z hz
    simp [not_le.mpr hz]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    simp [hz]

end SquashingDefs

/-! ### Global Uniform Staircase Approximation of `Real.sigmoid` -/

section StaircaseSigmoid

private lemma exists_nonzero_of_isSquashingOn {a b : ℝ} {σ : ℝ → ℝ} (hσ : IsSquashingOn a b σ) :
    ∃ c : ℝ, σ c ≠ 0 := by
  by_contra hall
  push Not at hall
  have ha : a = 0 := tendsto_nhds_unique hσ.2.2.1
    (tendsto_const_nhds.congr fun x ↦ (hall x).symm)
  have hb : b = 0 := tendsto_nhds_unique hσ.2.2.2
    (tendsto_const_nhds.congr fun x ↦ (hall x).symm)
  linarith [hσ.1]

private lemma sigmoid_sub_le_sub {x y : ℝ} (hxy : x ≤ y) :
    Real.sigmoid y - Real.sigmoid x ≤ y - x := by
  dsimp [Real.sigmoid]
  have h1 : 0 < 1 + Real.exp (-x) := by positivity
  have h2 : 0 < 1 + Real.exp (-y) := by positivity
  have hnum : (1 + Real.exp (-y))⁻¹ - (1 + Real.exp (-x))⁻¹ =
      (1 - Real.exp (-(y - x))) / ((1 + Real.exp x) * (1 + Real.exp (-y))) := by
    have hexp : Real.exp x * Real.exp (-y) = Real.exp (-(y - x)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp0 : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h1x : 0 < 1 + Real.exp x := by positivity
    field_simp [h1.ne', h2.ne', h1x.ne']
    nlinarith [hexp, hexp0]
  rw [hnum]
  have hden : 1 ≤ (1 + Real.exp x) * (1 + Real.exp (-y)) := by
    nlinarith [Real.exp_pos x, Real.exp_pos (-y)]
  have hnonneg : 0 ≤ 1 - Real.exp (-(y - x)) := by
    have : Real.exp (-(y - x)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hdiv : (1 - Real.exp (-(y - x))) / ((1 + Real.exp x) * (1 + Real.exp (-y))) ≤
      1 - Real.exp (-(y - x)) := div_le_self hnonneg hden
  have hexp_lb : -(y - x) + 1 ≤ Real.exp (-(y - x)) := Real.add_one_le_exp (-(y - x))
  linarith

private lemma exists_staircase_approx_sigmoid_unit {σ : ℝ → ℝ} (hσ : IsSquashing σ)
    {η : ℝ} (hη : 0 < η) :
    ∃ (N : ℕ) (w b c : Fin N → ℝ),
      ∀ z : ℝ, |∑ k : Fin N, c k * σ (w k * z + b k) - Real.sigmoid z| < η := by
  obtain ⟨N, hN⟩ := exists_nat_gt (6 / η)
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    rw [hN0] at hN
    have : (0 : ℝ) < 6 / η := by positivity
    linarith
  have hNreal : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hinvN : 3 / (N : ℝ) < η / 2 := by
    rw [div_lt_iff₀ hNreal]
    have h1 : 6 < (N : ℝ) * η := (div_lt_iff₀ hη).mp hN
    linarith
  let y : Fin N → ℝ := fun k ↦ ((k : ℝ) + 1 / 2) / (N : ℝ)
  have hy_pos : ∀ k : Fin N, 0 < y k := fun k ↦ by
    dsimp [y]
    positivity
  have hy_lt_one : ∀ k : Fin N, y k < 1 := fun k ↦ by
    dsimp [y]
    rw [div_lt_one hNreal]
    have hk : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
    linarith
  let t : Fin N → ℝ := fun k ↦ Real.log (y k / (1 - y k))
  have hsig_t : ∀ k : Fin N, Real.sigmoid (t k) = y k := fun k ↦ by
    have h1 : 0 < y k := hy_pos k
    have h2 : 0 < 1 - y k := sub_pos.mpr (hy_lt_one k)
    have hratio : 0 < y k / (1 - y k) := div_pos h1 h2
    dsimp [t, Real.sigmoid]
    rw [Real.exp_neg, Real.exp_log hratio]
    field_simp [h1.ne', h2.ne']
    ring
  have ht_strictMono : StrictMono t := fun j k hjk ↦ by
    have hy_lt : y j < y k := by
      dsimp [y]
      exact div_lt_div_of_pos_right (by linarith [Nat.cast_lt (α := ℝ).mpr hjk]) hNreal
    have h1j : 0 < 1 - y j := sub_pos.mpr (hy_lt_one j)
    have h1k : 0 < 1 - y k := sub_pos.mpr (hy_lt_one k)
    apply Real.log_lt_log (div_pos (hy_pos j) h1j)
    rw [div_lt_div_iff₀ h1j h1k]
    nlinarith
  let η' : ℝ := η / 2
  have hη' : 0 < η' := half_pos hη
  have hbot_ev : ∀ᶠ u in atBot, |σ u - 0| < η' :=
    (Metric.tendsto_nhds.mp hσ.2.2.1) η' hη'
  have htop_ev : ∀ᶠ u in atTop, |σ u - 1| < η' :=
    (Metric.tendsto_nhds.mp hσ.2.2.2) η' hη'
  obtain ⟨M₁, hM₁⟩ := eventually_atBot.mp hbot_ev
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp htop_ev
  let M : ℝ := max (max (-M₁) M₂) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hσ_low : ∀ u : ℝ, u ≤ -M → σ u < η' := fun u hu ↦ by
    have hu1 : u ≤ M₁ := by
      have : -M₁ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
      linarith
    have h := hM₁ u hu1
    have h0 : 0 ≤ σ u := (hσ.mem_Icc u).1
    rw [sub_zero, abs_of_nonneg h0] at h
    exact h
  have hσ_high : ∀ u : ℝ, M ≤ u → 1 - σ u < η' := fun u hu ↦ by
    have hu2 : M₂ ≤ u := by
      have : M₂ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
      linarith
    have h := hM₂ u hu2
    have h1 : σ u ≤ 1 := (hσ.mem_Icc u).2
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)] at h
    exact h
  let δ : ℝ := 1 / (N : ℝ)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : ∀ j k : Fin N, j < k → δ ≤ t k - t j := fun j k hjk ↦ by
    have hjk_cast : (1 : ℝ) ≤ (k : ℝ) - (j : ℝ) := by
      have : (j : ℕ) + 1 ≤ (k : ℕ) := Nat.succ_le_of_lt hjk
      have hcast : ((j : ℕ) : ℝ) + 1 ≤ ((k : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hy_diff : δ ≤ y k - y j := by
      dsimp [δ, y]
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) hNreal.le
    have hsig_diff : y k - y j ≤ t k - t j := by
      rw [← hsig_t k, ← hsig_t j]
      exact sigmoid_sub_le_sub (ht_strictMono.monotone hjk.le)
    exact hy_diff.trans hsig_diff
  let L : ℝ := 3 * M / δ
  have hL_pos : 0 < L := by positivity
  refine ⟨N, fun _ ↦ L, fun k ↦ -(L * t k), fun _ ↦ (1 : ℝ) / (N : ℝ), fun z ↦ ?_⟩
  let ind : Fin N → ℝ := fun k ↦ if t k ≤ z then 1 else 0
  have hind_sig : |(∑ k : Fin N, (1 / (N : ℝ)) * ind k) - Real.sigmoid z| ≤ 1 / (N : ℝ) := by
    let S : Finset (Fin N) := Finset.univ.filter fun k ↦ t k ≤ z
    have hsum : ∑ k : Fin N, (1 / (N : ℝ)) * ind k = (S.card : ℝ) / (N : ℝ) := by
      rw [← Finset.mul_sum]
      have h1 : ∑ k : Fin N, ind k = (S.card : ℝ) := by
        simp [ind, S, Finset.sum_boole]
      rw [h1, one_div, div_eq_inv_mul]
    rw [hsum]
    have hsig01 : Real.sigmoid z ∈ Ioo (0 : ℝ) 1 :=
      ⟨Real.sigmoid_pos z, Real.sigmoid_lt_one z⟩
    have hcard_upper : (S.card : ℝ) / (N : ℝ) ≤ Real.sigmoid z + 1 / (N : ℝ) := by
      rcases S.eq_empty_or_nonempty with hS | hSne
      · rw [hS, Finset.card_empty, Nat.cast_zero, zero_div]
        linarith [hsig01.1, div_pos zero_lt_one hNreal]
      · let kmax : Fin N := S.max' hSne
        have hkmax_mem : kmax ∈ S := Finset.max'_mem S hSne
        have ht_le : t kmax ≤ z := (Finset.mem_filter.mp hkmax_mem).2
        have hsig_ge : y kmax ≤ Real.sigmoid z := by
          rw [← hsig_t kmax]
          exact Real.sigmoid_strictMono.monotone ht_le
        have hsub : S ⊆ Finset.Iic kmax := fun k hk ↦
          Finset.mem_Iic.mpr (Finset.le_max' S k hk)
        have hcard_le : S.card ≤ (kmax : ℕ) + 1 := by
          calc S.card ≤ (Finset.Iic kmax).card := Finset.card_le_card hsub
            _ = (kmax : ℕ) + 1 := by simp [Fin.card_Iic]
        have hcard_cast : (S.card : ℝ) ≤ (kmax : ℝ) + 1 := by exact_mod_cast hcard_le
        have hdiv : (S.card : ℝ) / (N : ℝ) ≤ ((kmax : ℝ) + 1) / (N : ℝ) :=
          div_le_div_of_nonneg_right hcard_cast hNreal.le
        dsimp [y] at hsig_ge
        have hdiff : ((kmax : ℝ) + 1) / (N : ℝ) =
            ((kmax : ℝ) + 1 / 2) / (N : ℝ) + (1 / 2) / (N : ℝ) := by ring
        have hhalf : (1 / 2 : ℝ) / (N : ℝ) ≤ 1 / (N : ℝ) :=
          div_le_div_of_nonneg_right (by norm_num) hNreal.le
        linarith
    have hcard_lower : Real.sigmoid z - 1 / (N : ℝ) ≤ (S.card : ℝ) / (N : ℝ) := by
      let T : Finset (Fin N) := Finset.univ.filter fun k ↦ z < t k
      rcases T.eq_empty_or_nonempty with hT | hTne
      · have hS_univ : S = Finset.univ := by
          ext k
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          by_contra hlt
          have : k ∈ T := by simp [T, lt_of_not_ge hlt]
          rw [hT] at this
          exact Finset.notMem_empty k this
        rw [hS_univ, Finset.card_univ, Fintype.card_fin, div_self hNreal.ne']
        linarith [hsig01.2, div_pos zero_lt_one hNreal]
      · let kmin : Fin N := T.min' hTne
        have hkmin_mem : kmin ∈ T := Finset.min'_mem T hTne
        have ht_gt : z < t kmin := (Finset.mem_filter.mp hkmin_mem).2
        have hsig_le : Real.sigmoid z ≤ y kmin := by
          rw [← hsig_t kmin]
          exact Real.sigmoid_strictMono.monotone ht_gt.le
        have hsub : Finset.Iio kmin ⊆ S := fun k hk ↦ by
          rw [Finset.mem_Iio] at hk
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          by_contra hgt
          have hmemT : k ∈ T := by simp [T, lt_of_not_ge hgt]
          have hle := Finset.min'_le T k hmemT
          exact (not_le_of_gt hk) hle
        have hcard_ge : (kmin : ℕ) ≤ S.card := by
          calc (kmin : ℕ) = (Finset.Iio kmin).card := by simp [Fin.card_Iio]
            _ ≤ S.card := Finset.card_le_card hsub
        have hcard_cast : (kmin : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard_ge
        have hdiv : (kmin : ℝ) / (N : ℝ) ≤ (S.card : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right hcard_cast hNreal.le
        dsimp [y] at hsig_le
        have hdiff : ((kmin : ℝ) + 1 / 2) / (N : ℝ) =
            (kmin : ℝ) / (N : ℝ) + (1 / 2) / (N : ℝ) := by ring
        have hhalf : (1 / 2 : ℝ) / (N : ℝ) ≤ 1 / (N : ℝ) :=
          div_le_div_of_nonneg_right (by norm_num) hNreal.le
        linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let bad : Finset (Fin N) := Finset.univ.filter fun k ↦ |L * z + -(L * t k)| < M
  have hbad_card : bad.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun j hj k hk ↦ ?_
    by_contra hne
    have hlt_or_gt : j < k ∨ k < j := lt_or_gt_of_ne hne
    have hdist : δ ≤ |t j - t k| := by
      rcases hlt_or_gt with hjk | hkj
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ht_strictMono.monotone hjk.le))]
        exact hδ_le j k hjk
      · rw [abs_of_nonneg (sub_nonneg.mpr (ht_strictMono.monotone hkj.le))]
        exact hδ_le k j hkj
    have hjM : |L * (z - t j)| < M := by
      have h := (Finset.mem_filter.mp hj).2
      rwa [show L * z + -(L * t j) = L * (z - t j) by ring] at h
    have hkM : |L * (z - t k)| < M := by
      have h := (Finset.mem_filter.mp hk).2
      rwa [show L * z + -(L * t k) = L * (z - t k) by ring] at h
    have hdiff : L * |t j - t k| < 2 * M := by
      calc L * |t j - t k| = |L * (t j - t k)| := by rw [abs_mul, abs_of_pos hL_pos]
        _ = |L * (z - t k) - L * (z - t j)| := by congr 1; ring
        _ ≤ |L * (z - t k)| + |L * (z - t j)| := abs_sub _ _
        _ < M + M := add_lt_add hkM hjM
        _ = 2 * M := by ring
    have h3M : 3 * M ≤ L * |t j - t k| := by
      calc 3 * M = L * δ := by dsimp [L]; field_simp [hδ_pos.ne']
        _ ≤ L * |t j - t k| := mul_le_mul_of_nonneg_left hdist hL_pos.le
    linarith
  have hterm : ∀ k : Fin N,
      |σ (L * z + -(L * t k)) - ind k| ≤ if k ∈ bad then 1 else η' := fun k ↦ by
    by_cases hk : k ∈ bad
    · simp only [hk, ↓reduceIte]
      have hσ01 := hσ.mem_Icc (L * z + -(L * t k))
      dsimp [ind]
      split_ifs <;> exact abs_le.mpr ⟨by linarith [hσ01.1], by linarith [hσ01.2]⟩
    · simp only [hk, ↓reduceIte]
      have hge : M ≤ |L * z + -(L * t k)| := by
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
        exact hk
      have hfactor : L * z + -(L * t k) = L * (z - t k) := by ring
      by_cases htk : t k ≤ z
      · have hpos : 0 ≤ L * z + -(L * t k) := by
          rw [hfactor]
          exact mul_nonneg hL_pos.le (sub_nonneg.mpr htk)
        rw [abs_of_nonneg hpos] at hge
        have hhi := hσ_high (L * z + -(L * t k)) hge
        have hle1 : σ (L * z + -(L * t k)) ≤ 1 := (hσ.mem_Icc _).2
        simp only [ind, htk, ↓reduceIte]
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle1)]
        exact hhi.le
      · have hneg : L * z + -(L * t k) ≤ 0 := by
          rw [hfactor]
          exact mul_nonpos_of_nonneg_of_nonpos hL_pos.le (sub_nonpos.mpr (le_of_not_ge htk))
        rw [abs_of_nonpos hneg] at hge
        have hlo := hσ_low (L * z + -(L * t k)) (by linarith)
        have hge0 : 0 ≤ σ (L * z + -(L * t k)) := (hσ.mem_Icc _).1
        simp only [ind, htk, ↓reduceIte, sub_zero, abs_of_nonneg hge0]
        exact hlo.le
  have hsum_diff :
      |∑ k : Fin N, (1 / (N : ℝ)) * σ (L * z + -(L * t k)) -
        ∑ k : Fin N, (1 / (N : ℝ)) * ind k| ≤ η' + 1 / (N : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ k : Fin N, ((1 / (N : ℝ)) * σ (L * z + -(L * t k)) - (1 / (N : ℝ)) * ind k)|
        ≤ ∑ k : Fin N, |(1 / (N : ℝ)) * σ (L * z + -(L * t k)) - (1 / (N : ℝ)) * ind k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin N, (1 / (N : ℝ)) * |σ (L * z + -(L * t k)) - ind k| := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← mul_sub, abs_mul, abs_of_pos (div_pos zero_lt_one hNreal)]
      _ ≤ ∑ k : Fin N, (1 / (N : ℝ)) * (if k ∈ bad then 1 else η') := by
          refine Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (hterm k) (by positivity)
      _ ≤ ∑ k : Fin N, (1 / (N : ℝ)) * (η' + if k ∈ bad then 1 else 0) := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          split_ifs <;> linarith [hη']
      _ = η' + (bad.card : ℝ) / (N : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Finset.sum_boole, Finset.filter_mem_eq_inter,
            Finset.univ_inter, mul_add]
          have h1 : (1 / (N : ℝ)) * ((N : ℝ) * η') = η' := by field_simp [hNreal.ne']
          have h2 : (1 / (N : ℝ)) * (bad.card : ℝ) = (bad.card : ℝ) / (N : ℝ) := by ring
          rw [h1, h2]
      _ ≤ η' + 1 / (N : ℝ) := by
          have hbc : (bad.card : ℝ) ≤ 1 := by exact_mod_cast hbad_card
          linarith [div_le_div_of_nonneg_right hbc hNreal.le]
  calc |∑ k : Fin N, (1 / (N : ℝ)) * σ (L * z + -(L * t k)) - Real.sigmoid z|
      ≤ |∑ k : Fin N, (1 / (N : ℝ)) * σ (L * z + -(L * t k)) -
          ∑ k : Fin N, (1 / (N : ℝ)) * ind k| +
        |∑ k : Fin N, (1 / (N : ℝ)) * ind k - Real.sigmoid z| := abs_sub_le _ _ _
    _ ≤ (η' + 1 / (N : ℝ)) + 1 / (N : ℝ) := add_le_add hsum_diff hind_sig
    _ < η := by
        dsimp [η']
        have hadd : 1 / (N : ℝ) + 1 / (N : ℝ) = 2 / (N : ℝ) := by ring
        have hlt : 2 / (N : ℝ) < 3 / (N : ℝ) := div_lt_div_of_pos_right (by norm_num) hNreal
        linarith

/-- **Global Uniform Staircase Approximation of `Real.sigmoid`**: for any (possibly discontinuous)
squashing function `σ : ℝ → ℝ` satisfying `IsSquashingOn a b σ` (`a < b`) and any `η > 0`, there
exists a finite zero-outer-bias linear combination `z ↦ ∑ k, c k * σ (w k * z + b k)` that
approximates `Real.sigmoid` uniformly within `η` on all of `ℝ`. -/
theorem exists_singleHiddenLayerZeroBias_approx_sigmoid {a b : ℝ} {σ : ℝ → ℝ}
    (hσ : IsSquashingOn a b σ) {η : ℝ} (hη : 0 < η) :
    ∃ (N : ℕ) (w b₀ c : Fin N → ℝ),
      ∀ z : ℝ, |∑ k : Fin N, c k * σ (w k * z + b₀ k) - Real.sigmoid z| < η := by
  have hba : 0 < b - a := sub_pos.mpr hσ.1
  let τ : ℝ → ℝ := fun z ↦ (σ z - a) / (b - a)
  have hτ : IsSquashing τ := by
    refine ⟨zero_lt_one, ?_, ?_, ?_⟩
    · intro x y hxy
      exact div_le_div_of_nonneg_right (sub_le_sub_right (hσ.2.1 hxy) a) hba.le
    · have h := (hσ.2.2.1.sub_const a).div_const (b - a)
      simpa [τ] using h
    · have h := (hσ.2.2.2.sub_const a).div_const (b - a)
      simpa [τ, div_self hba.ne'] using h
  obtain ⟨N, w, b₀, c, happrox⟩ := exists_staircase_approx_sigmoid_unit hτ hη
  obtain ⟨z₀, hz₀⟩ := exists_nonzero_of_isSquashingOn hσ
  let w' : Fin (N + 1) → ℝ := Fin.snoc w 0
  let b' : Fin (N + 1) → ℝ := Fin.snoc b₀ z₀
  let c' : Fin (N + 1) → ℝ :=
    Fin.snoc (fun k ↦ c k / (b - a)) (-((∑ k : Fin N, c k) * a / (b - a)) / σ z₀)
  refine ⟨N + 1, w', b', c', fun z ↦ ?_⟩
  have hsum_eq :
      ∑ k : Fin (N + 1), c' k * σ (w' k * z + b' k) =
        ∑ k : Fin N, c k * τ (w k * z + b₀ k) := by
    rw [Fin.sum_univ_castSucc]
    simp only [w', b', c', Fin.snoc_castSucc, Fin.snoc_last, zero_mul, zero_add]
    have hlast : -((∑ k : Fin N, c k) * a / (b - a)) / σ z₀ * σ z₀ =
        -((∑ k : Fin N, c k) * a / (b - a)) := div_mul_cancel₀ _ hz₀
    rw [hlast]
    have hfirst :
        ∑ k : Fin N, c k / (b - a) * σ (w k * z + b₀ k) =
          (∑ k : Fin N, c k * τ (w k * z + b₀ k)) + (∑ k : Fin N, c k) * a / (b - a) := by
      have hterm : ∀ k : Fin N,
          c k / (b - a) * σ (w k * z + b₀ k) =
            c k * τ (w k * z + b₀ k) + c k * a / (b - a) := fun k ↦ by
        dsimp [τ]
        field_simp [hba.ne']
        ring
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib, ← Finset.sum_div,
        ← Finset.sum_mul]
    linarith
  rw [hsum_eq]
  exact happrox z

end StaircaseSigmoid

/-! ### Compact Uniform Universal Approximation for Squashing Activations -/

section CompactUniversal

/-- **Hornik–Stinchcombe–White (1989) Compact Uniform Universal Approximation (Scalar)**:
for any (possibly discontinuous) squashing activation `IsSquashingOn a b σ` (`a < b`), any compact
set `K ⊆ Fin d → ℝ`, any function `f : (Fin d → ℝ) → ℝ` continuous on `K`, and any `ε > 0`, there
exists a single-hidden-layer zero-outer-bias network `ANN.singleHiddenLayerZeroBias W₁ b₁ w₂`
approximating `f` uniformly within `ε` on `K`. -/
theorem exists_singleHiddenLayerZeroBias_squashing_approx_compact {d : ℕ} {a b : ℝ} {σ : ℝ → ℝ}
    (hσ : IsSquashingOn a b σ) {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    {f : (Fin d → ℝ) → ℝ} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ w₂ : Fin N → ℝ),
      ∀ x ∈ K, |(ANN.singleHiddenLayerZeroBias W₁ b₁ w₂).realize σ x 0 - f x| < ε := by
  let toE : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := WithLp.toLp 2
  have htoE_cont : Continuous toE := PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)
  have hofLp_cont : Continuous (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) :=
    PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)
  let K' : Set (EuclideanSpace ℝ (Fin d)) := toE '' K
  have hK' : IsCompact K' := hK.image htoE_cont
  let f' : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ f x.ofLp
  have hf' : ContinuousOn f' K' :=
    hf.comp hofLp_cont.continuousOn (by
      rintro _ ⟨x, hx, rfl⟩
      exact hx)
  obtain ⟨M, W₁s, b₁s, w₂s, hsig_approx⟩ :=
    exists_singleHiddenLayerZeroBias_approx_compact_of_not_polynomial
      (contDiff_sigmoid' (k := 0)).continuous isSquashing_sigmoid.not_isPolynomialFun hK' hf'
      (half_pos hε)
  let Wsum : ℝ := ∑ j : Fin M, |w₂s j|
  have hWsum_nonneg : 0 ≤ Wsum := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let η : ℝ := (ε / 2) / (Wsum + 1)
  have hη : 0 < η := by positivity
  obtain ⟨L, wL, bL, cL, hstair⟩ := exists_singleHiddenLayerZeroBias_approx_sigmoid hσ hη
  let e : Fin (M * L) ≃ Fin M × Fin L := finProdFinEquiv.symm
  let W₁ : Matrix (Fin (M * L)) (Fin d) ℝ :=
    Matrix.of fun idx i ↦ wL (e idx).2 * W₁s (e idx).1 i
  let b₁ : Fin (M * L) → ℝ := fun idx ↦ wL (e idx).2 * b₁s (e idx).1 + bL (e idx).2
  let w₂ : Fin (M * L) → ℝ := fun idx ↦ w₂s (e idx).1 * cL (e idx).2
  refine ⟨M * L, W₁, b₁, w₂, fun x hx ↦ ?_⟩
  have hx' : toE x ∈ K' := Set.mem_image_of_mem toE hx
  have hsig_x :
      |∑ j : Fin M, w₂s j * Real.sigmoid ((W₁s.mulVec x) j + b₁s j) - f x| < ε / 2 := by
    have h := hsig_approx (toE x) hx'
    rw [ANN.realizeEuclidScalar_singleHiddenLayerZeroBias] at h
    exact h
  have hreal :
      (ANN.singleHiddenLayerZeroBias W₁ b₁ w₂).realize σ x 0 =
        ∑ j : Fin M, w₂s j *
          ∑ l : Fin L, cL l * σ (wL l * ((W₁s.mulVec x) j + b₁s j) + bL l) := by
    rw [ANN.realize_singleHiddenLayerZeroBias]
    rw [← Equiv.sum_comp e.symm]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hmul : (W₁.mulVec x) (e.symm (j, l)) = wL l * (W₁s.mulVec x) j := by
      simp only [Matrix.mulVec, dotProduct, W₁, Matrix.of_apply, Equiv.apply_symm_apply,
        Finset.mul_sum, mul_assoc]
    simp only [w₂, b₁, Equiv.apply_symm_apply, hmul]
    ring_nf
  have hdiff_sig :
      |(ANN.singleHiddenLayerZeroBias W₁ b₁ w₂).realize σ x 0 -
        ∑ j : Fin M, w₂s j * Real.sigmoid ((W₁s.mulVec x) j + b₁s j)| < ε / 2 := by
    rw [hreal, ← Finset.sum_sub_distrib]
    calc |∑ j : Fin M,
            (w₂s j * ∑ l : Fin L, cL l * σ (wL l * ((W₁s.mulVec x) j + b₁s j) + bL l) -
              w₂s j * Real.sigmoid ((W₁s.mulVec x) j + b₁s j))|
        ≤ ∑ j : Fin M,
            |w₂s j * ∑ l : Fin L, cL l * σ (wL l * ((W₁s.mulVec x) j + b₁s j) + bL l) -
              w₂s j * Real.sigmoid ((W₁s.mulVec x) j + b₁s j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin M,
            |w₂s j| *
              |∑ l : Fin L, cL l * σ (wL l * ((W₁s.mulVec x) j + b₁s j) + bL l) -
                Real.sigmoid ((W₁s.mulVec x) j + b₁s j)| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← mul_sub, abs_mul]
      _ ≤ ∑ j : Fin M, |w₂s j| * η := by
          refine Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hstair _).le (abs_nonneg _)
      _ = Wsum * η := by rw [← Finset.sum_mul]
      _ < (Wsum + 1) * η := by nlinarith
      _ = ε / 2 := by dsimp [η]; field_simp [(by positivity : Wsum + 1 ≠ 0)]
  calc |(ANN.singleHiddenLayerZeroBias W₁ b₁ w₂).realize σ x 0 - f x|
      ≤ |(ANN.singleHiddenLayerZeroBias W₁ b₁ w₂).realize σ x 0 -
          ∑ j : Fin M, w₂s j * Real.sigmoid ((W₁s.mulVec x) j + b₁s j)| +
        |∑ j : Fin M, w₂s j * Real.sigmoid ((W₁s.mulVec x) j + b₁s j) - f x| :=
        abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdiff_sig hsig_x
    _ = ε := add_halves ε

private lemma exists_blockStackMulti {d ℓ : ℕ} (N : Fin ℓ → ℕ)
    (W₁ : ∀ j : Fin ℓ, Matrix (Fin (N j)) (Fin d) ℝ)
    (b₁ : ∀ j : Fin ℓ, Fin (N j) → ℝ)
    (w₂ : ∀ j : Fin ℓ, Fin (N j) → ℝ) :
    ∃ (M : ℕ) (W₁' : Matrix (Fin M) (Fin d) ℝ) (b₁' : Fin M → ℝ) (W₂' : Matrix (Fin ℓ) (Fin M) ℝ),
      ∀ (σ : ℝ → ℝ) (x : Fin d → ℝ) (j : Fin ℓ),
        (ANN.singleHiddenLayerMulti W₁' b₁' W₂').realize σ x j =
          (ANN.singleHiddenLayerZeroBias (W₁ j) (b₁ j) (w₂ j)).realize σ x 0 := by
  let M : ℕ := Fintype.card (Σ j : Fin ℓ, Fin (N j))
  let e : Fin M ≃ Σ j : Fin ℓ, Fin (N j) := (Fintype.equivFin (Σ j : Fin ℓ, Fin (N j))).symm
  let W₁' : Matrix (Fin M) (Fin d) ℝ := Matrix.of fun k i ↦ W₁ (e k).1 (e k).2 i
  let b₁' : Fin M → ℝ := fun k ↦ b₁ (e k).1 (e k).2
  let W₂' : Matrix (Fin ℓ) (Fin M) ℝ :=
    Matrix.of fun j k ↦ if h : (e k).1 = j then w₂ j (h ▸ (e k).2) else 0
  refine ⟨M, W₁', b₁', W₂', fun σ x j ↦ ?_⟩
  rw [ANN.realize_singleHiddenLayerMulti_apply, ANN.realize_singleHiddenLayerZeroBias]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_sigma]
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    have he : e (e.symm ⟨j, r⟩) = ⟨j, r⟩ := e.apply_symm_apply ⟨j, r⟩
    have hmul : (W₁'.mulVec x) (e.symm ⟨j, r⟩) = ((W₁ j).mulVec x) r := by
      simp only [Matrix.mulVec, dotProduct, W₁', Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      generalize hp : e (e.symm ⟨j, r⟩) = p
      rw [he] at hp
      subst hp
      rfl
    rw [hmul]
    simp only [W₂', b₁', Matrix.of_apply]
    generalize hp : e (e.symm ⟨j, r⟩) = p
    rw [he] at hp
    subst hp
    simp
  · intro i _ hij
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have he : e (e.symm ⟨i, r⟩) = ⟨i, r⟩ := e.apply_symm_apply ⟨i, r⟩
    simp [W₂', he, hij]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- **Hornik–Stinchcombe–White (1989) Compact Uniform Universal Approximation (Vector-Valued)**:
for any (possibly discontinuous) squashing activation `IsSquashingOn a b σ` (`a < b`), compact
`K ⊆ Fin d → ℝ`, continuous `f : (Fin d → ℝ) → (Fin ℓ → ℝ)` on `K`, and `ε > 0`, there exists a
single-hidden-layer multi-output zero-outer-bias network `ANN.singleHiddenLayerMulti W₁ b₁ W₂`
approximating `f` uniformly in coordinatewise (`ℓ^∞`) norm within `ε` on `K`. -/
theorem exists_singleHiddenLayerMulti_squashing_approx_compact {d ℓ : ℕ} {a b : ℝ} {σ : ℝ → ℝ}
    (hσ : IsSquashingOn a b σ) {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    {f : (Fin d → ℝ) → (Fin ℓ → ℝ)} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ : Fin N → ℝ) (W₂ : Matrix (Fin ℓ) (Fin N) ℝ),
      ∀ x ∈ K, ∀ j : Fin ℓ,
        |(ANN.singleHiddenLayerMulti W₁ b₁ W₂).realize σ x j - f x j| < ε := by
  have hcoord : ∀ j : Fin ℓ,
      ∃ (Nj : ℕ) (W₁j : Matrix (Fin Nj) (Fin d) ℝ) (b₁j w₂j : Fin Nj → ℝ),
        ∀ x ∈ K, |(ANN.singleHiddenLayerZeroBias W₁j b₁j w₂j).realize σ x 0 - f x j| < ε :=
    fun j ↦ exists_singleHiddenLayerZeroBias_squashing_approx_compact hσ hK
      ((continuous_apply j).continuousOn.comp hf (Set.mapsTo_image _ _)) hε
  choose Nj W₁j b₁j w₂j happrox using hcoord
  obtain ⟨M, W₁', b₁', W₂', hstack⟩ := exists_blockStackMulti Nj W₁j b₁j w₂j
  refine ⟨M, W₁', b₁', W₂', fun x hx j ↦ ?_⟩
  rw [hstack σ x j]
  exact happrox j x hx

end CompactUniversal

/-! ### Ky Fan / Measure-Metric Universal Approximation for Squashing Activations -/

section MeasureUniversal

private lemma exists_closedBall_compl_lt {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ]
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ μ (closedBall (0 : Fin d → ℝ) R)ᶜ < δ := by
  have hmono : Antitone fun n : ℕ ↦ (closedBall (0 : Fin d → ℝ) (n + 1 : ℝ))ᶜ := fun m n hmn ↦
    Set.compl_subset_compl.mpr
      (closedBall_subset_closedBall (by exact_mod_cast Nat.add_le_add_right hmn 1))
  have hinter : ⋂ n : ℕ, (closedBall (0 : Fin d → ℝ) (n + 1 : ℝ))ᶜ = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_compl_iff, mem_closedBall, dist_zero_right,
      Set.mem_empty_iff_false, iff_false, not_forall, not_not]
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact ⟨n, by linarith⟩
  have hten : Tendsto (fun n : ℕ ↦ μ (closedBall (0 : Fin d → ℝ) (n + 1 : ℝ))ᶜ) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop
      (fun n : ℕ ↦ (isClosed_closedBall.measurableSet.compl.nullMeasurableSet))
      hmono ⟨0, measure_ne_top μ _⟩
    rwa [hinter, measure_empty] at h
  obtain ⟨n, hn⟩ := (hten.eventually (gt_mem_nhds hδ)).exists
  exact ⟨(n + 1 : ℝ), by positivity, hn⟩

private lemma exists_truncation_measure_lt {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ]
    {g : (Fin d → ℝ) → ℝ} (hg : Measurable g) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ μ {x | M < |g x|} < δ := by
  have hmono : Antitone fun n : ℕ ↦ {x : Fin d → ℝ | ((n + 1 : ℕ) : ℝ) < |g x|} := by
    intro m n hmn x hx
    have hle : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hmn 1
    exact lt_of_le_of_lt hle hx
  have hinter : ⋂ n : ℕ, {x : Fin d → ℝ | ((n + 1 : ℕ) : ℝ) < |g x|} = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_forall, not_lt]
    obtain ⟨n, hn⟩ := exists_nat_gt |g x|
    exact ⟨n, by push_cast; linarith⟩
  have hten :
      Tendsto (fun n : ℕ ↦ μ {x : Fin d → ℝ | ((n + 1 : ℕ) : ℝ) < |g x|}) atTop (𝓝 0) := by
    have hmeas : ∀ n : ℕ, NullMeasurableSet {x : Fin d → ℝ | ((n + 1 : ℕ) : ℝ) < |g x|} μ :=
      fun n ↦ (measurableSet_lt measurable_const
        (continuous_abs.measurable.comp hg)).nullMeasurableSet
    have h := tendsto_measure_iInter_atTop hmeas hmono ⟨0, measure_ne_top μ _⟩
    rwa [hinter, measure_empty] at h
  obtain ⟨n, hn⟩ := (hten.eventually (gt_mem_nhds hδ)).exists
  exact ⟨((n + 1 : ℕ) : ℝ), by positivity, hn⟩

/-- **Hornik–Stinchcombe–White (1989) Measure-Metric (`kyFanEDist`) Universal Approximation
(Scalar)**: for any (possibly discontinuous) squashing activation `IsSquashingOn a b σ` (`a < b`),
any finite Borel measure `μ` on `Fin d → ℝ`, any Borel-measurable function `g : (Fin d → ℝ) → ℝ`,
and any `ε > 0`, there exists a single-hidden-layer zero-outer-bias network
`ANN.singleHiddenLayerZeroBias W₁ b₁ w₂` within `ε` of `g` in the Ky Fan metric
`MeasureTheory.kyFanEDist μ`. -/
theorem exists_singleHiddenLayerZeroBias_squashing_kyFanEDist_lt {d : ℕ} {a b : ℝ} {σ : ℝ → ℝ}
    (hσ : IsSquashingOn a b σ) (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ]
    {g : (Fin d → ℝ) → ℝ} (hg : Measurable g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ w₂ : Fin N → ℝ),
      kyFanEDist μ ((ANN.singleHiddenLayerZeroBias W₁ b₁ w₂).realize σ · 0) g <
        ENNReal.ofReal ε := by
  let δ : ℝ := ε / 4
  have hδ_pos : 0 < δ := by positivity
  have hδ_e_pos : (0 : ℝ≥0∞) < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ_pos
  obtain ⟨M, hM_pos, hM_meas⟩ := exists_truncation_measure_lt μ hg hδ_e_pos
  let gM : (Fin d → ℝ) → ℝ := fun x ↦ max (-M) (min M (g x))
  have hgM_meas : Measurable gM :=
    measurable_const.max (measurable_const.min hg)
  have hgM_bound : ∀ x, ‖gM x‖ ≤ M := fun x ↦ by
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hgM_memLp : MemLp gM 1 μ :=
    MemLp.of_bound hgM_meas.aestronglyMeasurable M (Eventually.of_forall hgM_bound)
  have hky1 : kyFanEDist μ gM g ≤ ENNReal.ofReal δ := by
    rw [kyFanEDist_le_iff]
    refine le_trans (measure_mono ?_) hM_meas.le
    intro x hx
    by_contra hnot
    simp only [Set.mem_ofPred_eq, not_lt] at hnot
    have heq : gM x = g x := by
      have h1 : g x ≤ M := (abs_le.mp hnot).2
      have h2 : -M ≤ g x := (abs_le.mp hnot).1
      simp [gM, min_eq_right h1, max_eq_right h2]
    simp only [Set.mem_ofPred_eq, heq, edist_self, not_lt_zero] at hx
  have hδsq_ne : ENNReal.ofReal (δ ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hδ_pos)).ne'
  obtain ⟨c, hc_lp, _⟩ :=
    hgM_memLp.exists_boundedContinuous_eLpNorm_sub_le ENNReal.one_ne_top hδsq_ne
  have hky2 : kyFanEDist μ (c : (Fin d → ℝ) → ℝ) gM ≤ ENNReal.ofReal δ := by
    rw [kyFanEDist_comm]
    have hle := kyFanEDist_le_eLpNorm_rpow_div_add_one (μ := μ) (f := gM) (g := c)
      one_ne_zero ENNReal.one_ne_top
    simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hle
    have hpow : (eLpNorm (gM - (c : (Fin d → ℝ) → ℝ)) 1 μ) ^ ((1 : ℝ) / (1 + 1)) ≤
        (ENNReal.ofReal (δ ^ 2)) ^ ((1 : ℝ) / 2) := by
      have hhalf : (1 : ℝ) / (1 + 1) = (1 : ℝ) / 2 := by norm_num
      rw [hhalf]
      exact ENNReal.rpow_le_rpow hc_lp (by norm_num)
    have hsimp : (ENNReal.ofReal (δ ^ 2)) ^ ((1 : ℝ) / 2) = ENNReal.ofReal δ := by
      have hhalf0 : (0 : ℝ) ≤ (1 : ℝ) / 2 := by norm_num
      rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg δ) hhalf0]
      congr 1
      rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ_pos.le]
      norm_num
    exact hle.trans (hpow.trans_eq hsimp)
  obtain ⟨R, _, hR_meas⟩ := exists_closedBall_compl_lt μ hδ_e_pos
  have hK : IsCompact (closedBall (0 : Fin d → ℝ) R) := isCompact_closedBall 0 R
  obtain ⟨N, W₁, b₁, w₂, happrox⟩ :=
    exists_singleHiddenLayerZeroBias_squashing_approx_compact hσ hK c.continuous.continuousOn hδ_pos
  have hky3 :
      kyFanEDist μ ((ANN.singleHiddenLayerZeroBias W₁ b₁ w₂).realize σ · 0)
        (c : (Fin d → ℝ) → ℝ) ≤ ENNReal.ofReal δ := by
    rw [kyFanEDist_le_iff]
    refine le_trans (measure_mono ?_) hR_meas.le
    intro x hx
    simp only [Set.mem_compl_iff]
    intro hxK
    have hlt : |(ANN.singleHiddenLayerZeroBias W₁ b₁ w₂).realize σ x 0 - c x| < δ :=
      happrox x hxK
    have hed : edist ((ANN.singleHiddenLayerZeroBias W₁ b₁ w₂).realize σ x 0) (c x) <
        ENNReal.ofReal δ := by
      rw [edist_dist, Real.dist_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr hlt
    exact (not_lt_of_gt hed) hx
  refine ⟨N, W₁, b₁, w₂, ?_⟩
  have htri :
      kyFanEDist μ ((ANN.singleHiddenLayerZeroBias W₁ b₁ w₂).realize σ · 0) g ≤
        ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ :=
    (kyFanEDist_triangle μ _ c g).trans
      (add_le_add hky3 ((kyFanEDist_triangle μ c gM g).trans (add_le_add hky2 hky1))) |>.trans
      (by rw [add_assoc])
  have hsum_lt : ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ < ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add hδ_pos.le hδ_pos.le,
      ← ENNReal.ofReal_add (by positivity) hδ_pos.le]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by dsimp [δ]; linarith)
  exact lt_of_le_of_lt htri hsum_lt

/-- **Hornik–Stinchcombe–White (1989) Measure-Metric Universal Approximation (Vector-Valued)**:
for any (possibly discontinuous) squashing activation `IsSquashingOn a b σ` (`a < b`), finite
Borel measure `μ` on `Fin d → ℝ`, Borel-measurable `g : (Fin d → ℝ) → (Fin ℓ → ℝ)`, and `ε > 0`,
there exists a single-hidden-layer multi-output zero-outer-bias network
`ANN.singleHiddenLayerMulti W₁ b₁ W₂` whose sum of coordinatewise Ky Fan distances to `g` is
strictly less than `ε`. -/
theorem exists_singleHiddenLayerMulti_squashing_sum_kyFanEDist_lt {d ℓ : ℕ} {a b : ℝ} {σ : ℝ → ℝ}
    (hσ : IsSquashingOn a b σ) (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ]
    {g : (Fin d → ℝ) → (Fin ℓ → ℝ)} (hg : Measurable g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ : Fin N → ℝ) (W₂ : Matrix (Fin ℓ) (Fin N) ℝ),
      ∑ j : Fin ℓ,
        kyFanEDist μ (fun x ↦ (ANN.singleHiddenLayerMulti W₁ b₁ W₂).realize σ x j)
          (fun x ↦ g x j) < ENNReal.ofReal ε := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · refine ⟨0, 0, 0, 0, ?_⟩
    simp [ENNReal.ofReal_pos.mpr hε]
  · have hℓreal : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
    let ε' : ℝ := ε / (ℓ : ℝ)
    have hε' : 0 < ε' := div_pos hε hℓreal
    have hcoord : ∀ j : Fin ℓ,
        ∃ (Nj : ℕ) (W₁j : Matrix (Fin Nj) (Fin d) ℝ) (b₁j w₂j : Fin Nj → ℝ),
          kyFanEDist μ ((ANN.singleHiddenLayerZeroBias W₁j b₁j w₂j).realize σ · 0)
            (fun x ↦ g x j) < ENNReal.ofReal ε' :=
      fun j ↦ exists_singleHiddenLayerZeroBias_squashing_kyFanEDist_lt hσ μ
        ((measurable_pi_apply j).comp hg) hε'
    choose Nj W₁j b₁j w₂j happrox using hcoord
    obtain ⟨M, W₁', b₁', W₂', hstack⟩ := exists_blockStackMulti Nj W₁j b₁j w₂j
    refine ⟨M, W₁', b₁', W₂', ?_⟩
    have hsum_eq :
        ∑ j : Fin ℓ,
          kyFanEDist μ (fun x ↦ (ANN.singleHiddenLayerMulti W₁' b₁' W₂').realize σ x j)
            (fun x ↦ g x j) =
        ∑ j : Fin ℓ,
          kyFanEDist μ ((ANN.singleHiddenLayerZeroBias (W₁j j) (b₁j j) (w₂j j)).realize σ · 0)
            (fun x ↦ g x j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      ext x
      exact hstack σ x j
    rw [hsum_eq]
    have hne : (Finset.univ : Finset (Fin ℓ)).Nonempty :=
      ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
    calc ∑ j : Fin ℓ,
            kyFanEDist μ ((ANN.singleHiddenLayerZeroBias (W₁j j) (b₁j j) (w₂j j)).realize σ · 0)
              (fun x ↦ g x j)
        < ∑ _j : Fin ℓ, ENNReal.ofReal ε' :=
          ENNReal.sum_lt_sum_of_nonempty hne fun j _ ↦ happrox j
      _ = (ℓ : ℝ≥0∞) * ENNReal.ofReal ε' := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_natCast ℓ, ← ENNReal.ofReal_mul (Nat.cast_nonneg ℓ)]
          congr 1
          dsimp [ε']
          field_simp [hℓreal.ne']

end MeasureUniversal

/-! ### Sharpness Obstruction for Degenerate (Constant) Activations -/

section Sharpness

/-- **Sharpness of `a < b`**: if `σ : ℝ → ℝ` is constant (`σ z = c`), then no single-hidden-layer
zero-outer-bias `σ`-network can uniformly approximate `x ↦ x 0` on `[0, 1]` within `1 / 2`. -/
theorem not_exists_const_squashing_approx_compact (c : ℝ) :
    ¬ ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin 1) ℝ) (b₁ w₂ : Fin N → ℝ),
        ∀ x ∈ Set.pi Set.univ (fun _ : Fin 1 ↦ Icc (0 : ℝ) 1),
          |(ANN.singleHiddenLayerZeroBias W₁ b₁ w₂).realize (fun _ ↦ c) x 0 - x 0| < 1 / 2 := by
  rintro ⟨N, W₁, b₁, w₂, h⟩
  let x₀ : Fin 1 → ℝ := fun _ ↦ 0
  let x₁ : Fin 1 → ℝ := fun _ ↦ 1
  have hx₀ : x₀ ∈ Set.pi Set.univ (fun _ : Fin 1 ↦ Icc (0 : ℝ) 1) := by
    intro i _; exact ⟨le_rfl, zero_le_one⟩
  have hx₁ : x₁ ∈ Set.pi Set.univ (fun _ : Fin 1 ↦ Icc (0 : ℝ) 1) := by
    intro i _; exact ⟨zero_le_one, le_rfl⟩
  have h0 := h x₀ hx₀
  have h1 := h x₁ hx₁
  rw [ANN.realize_singleHiddenLayerZeroBias] at h0 h1
  have hconst : (∑ k : Fin N, w₂ k * c) = ∑ k : Fin N, w₂ k * c := rfl
  simp only [x₀, x₁, sub_zero] at h0 h1
  have htri : |(1 : ℝ) - 0| ≤ |∑ k : Fin N, w₂ k * c| + |∑ k : Fin N, w₂ k * c - 1| := by
    have := abs_sub_le (0 : ℝ) (∑ k : Fin N, w₂ k * c) 1
    rw [abs_sub_comm 0 (∑ k : Fin N, w₂ k * c), sub_zero, abs_sub_comm 0 1] at this
    exact this
  norm_num at htri
  linarith

end Sharpness

end NeuralNetwork
