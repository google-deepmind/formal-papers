module

public import PaperLib.Probability.Decision.OnlineRegret.Hedge

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FinCases
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Adaptive Exponentially Weighted Forecaster (AdaHedge), Mixability Gap, and Regret Bounds

This module formalizes the horizon-free and scale-free adaptive exponentially weighted forecaster
(AdaHedge) of S. de Rooij, T. van Erven, P. D. Grünwald, and W. M. Koolen, "Follow the Leader If
You Can, Hedge If You Must", *Journal of Machine Learning Research* 15:1281–1316, 2014, proved
under standard Lean axioms on top of `PaperLib.Probability.Decision.OnlineRegret.Hedge`.

## Main declarations

- `ProbabilityTheory.adaHedgeLeaders`, `ProbabilityTheory.adaHedgeWeight`,
  `ProbabilityTheory.adaHedgeDist`: cumulative-loss leaders, adaptive weights, and forecast `PMF`.
- `ProbabilityTheory.adaHedgeHedgeLoss`, `ProbabilityTheory.adaHedgeMixLoss`,
  `ProbabilityTheory.adaHedgeMixGap`, `ProbabilityTheory.adaHedgeCumGap`,
  `ProbabilityTheory.adaHedgeForecaster`, `ProbabilityTheory.adaHedgePotential`: expected loss, mix
  loss, instantaneous/cumulative mixability gaps, AdaHedge forecaster, and log-sum-exp potential.
- `ProbabilityTheory.adaHedgeMixGap_nonneg`, `ProbabilityTheory.adaHedgeMixGap_le_sub`,
  `ProbabilityTheory.adaHedgeMixGap_le_of_pos`, `ProbabilityTheory.two_mul_mul_adaHedgeMixGap_le`:
  nonnegativity, range bound, and Hoeffding bound for the one-round mixability gap.
- `ProbabilityTheory.adaHedgePotential_mono`, `ProbabilityTheory.adaHedgePotential_sub_le`,
  `ProbabilityTheory.adaHedgeMixLoss_step_eq_potential_sub`: scale monotonicity, $1$-Lipschitz
  scale bound, and exact trajectory potential increment.
- `ProbabilityTheory.cumMixGap_adaHedge_le_of_mem_Icc`, `ProbabilityTheory.cumMixGap_adaHedge_le`,
  `ProbabilityTheory.externalRegret_adaHedge_nonneg`,
  `ProbabilityTheory.externalRegret_adaHedge_le_two_mul_cumMixGap`,
  `ProbabilityTheory.externalRegret_adaHedge_le_of_mem_Icc`,
  `ProbabilityTheory.externalRegret_adaHedge_le`,
  `ProbabilityTheory.externalRegret_adaHedge_le_rooij`,
  `ProbabilityTheory.tendsto_div_externalRegret_adaHedge_zero`: cumulative mixability gap bounds,
  regret nonnegativity, horizon-free and scale-free regret bounds, and Hannan consistency.
- `ProbabilityTheory.exists_adaHedge_pos_cumGap_and_regret`,
  `ProbabilityTheory.exists_adaHedge_externalRegret_gt`: two-expert non-vacuity and sharpness.

## References

* Keqin Chen, Jie Bian, Yulian Wu, Vincent Y. F. Tan, *Asymptotically Optimal Best Arm
  Identification with Fixed-Budget under Differential Privacy*, arXiv:2610.04600 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory

namespace ProbabilityTheory

section AdaHedgeDefs

variable {E : Type*}

/-- Subset of cumulative-loss leaders $\{e \in E : \forall e' \in E,\; L(e) \le L(e')\}$. -/
noncomputable def adaHedgeLeaders [Fintype E] (L : E → ℝ) : Finset E :=
  have := Classical.decPred fun e : E ↦ ∀ e' : E, L e ≤ L e'
  Finset.univ.filter (fun e ↦ ∀ e' : E, L e ≤ L e')

lemma adaHedgeLeaders_def [Fintype E] (L : E → ℝ) :
    adaHedgeLeaders L =
      (have := Classical.decPred fun e : E ↦ ∀ e' : E, L e ≤ L e'
       Finset.univ.filter (fun e ↦ ∀ e' : E, L e ≤ L e')) := by rfl

@[simp, grind =]
lemma mem_adaHedgeLeaders_iff [Fintype E] {L : E → ℝ} {e : E} :
    e ∈ adaHedgeLeaders L ↔ ∀ e' : E, L e ≤ L e' := by rw [adaHedgeLeaders_def]; simp

/-- On a finite nonempty expert set, the set of cumulative-loss leaders is nonempty. -/
lemma adaHedgeLeaders_nonempty [Fintype E] [Nonempty E] (L : E → ℝ) :
    (adaHedgeLeaders L).Nonempty := by
  obtain ⟨e₀, _, he₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty L
  exact ⟨e₀, mem_adaHedgeLeaders_iff.mpr fun e' ↦ he₀ ▸ Finset.inf'_le L (Finset.mem_univ e')⟩

@[simp]
lemma adaHedgeLeaders_const [Fintype E] (c : ℝ) :
    adaHedgeLeaders (fun _ : E ↦ c) = Finset.univ := by ext e; simp

@[simp, grind =]
lemma adaHedgeLeaders_zero [Fintype E] : adaHedgeLeaders (0 : E → ℝ) = Finset.univ :=
  adaHedgeLeaders_const 0

private lemma adaHedgeExpSum_pos [Fintype E] [Nonempty E] (η : ℝ) (L : E → ℝ) :
    0 < ∑ b : E, Real.exp (-η * L b) :=
  Finset.sum_pos (fun b _ ↦ Real.exp_pos (-η * L b)) Finset.univ_nonempty

/-- Probability weight assigned to expert $e \in E$ by AdaHedge at cumulative scale
$\Delta \in \mathbb{R}$ and cumulative loss vector $L : E \to \mathbb{R}$: uniform on
`adaHedgeLeaders L` when $\Delta \le 0$, and exponentially weighted with rate
$\eta = (\log |E|) / \Delta$ when $\Delta > 0$. -/
noncomputable def adaHedgeWeight [Fintype E] (Δ : ℝ) (L : E → ℝ) (e : E) : ℝ :=
  have := Classical.decEq E
  if Δ ≤ 0 then
    if e ∈ adaHedgeLeaders L then 1 / ((adaHedgeLeaders L).card : ℝ) else 0
  else
    Real.exp (-(Real.log (Fintype.card E) / Δ) * L e) /
      ∑ b : E, Real.exp (-(Real.log (Fintype.card E) / Δ) * L b)

lemma adaHedgeWeight_def [Fintype E] (Δ : ℝ) (L : E → ℝ) (e : E) :
    adaHedgeWeight Δ L e =
      (have := Classical.decEq E
       if Δ ≤ 0 then
         if e ∈ adaHedgeLeaders L then 1 / ((adaHedgeLeaders L).card : ℝ) else 0
       else
         Real.exp (-(Real.log (Fintype.card E) / Δ) * L e) /
           ∑ b : E, Real.exp (-(Real.log (Fintype.card E) / Δ) * L b)) := by rfl

/-- When $\Delta \le 0$, any leader $e \in \mathrm{adaHedgeLeaders}\,L$ receives uniform leader
weight $|\mathrm{adaHedgeLeaders}\,L|^{-1}$. -/
lemma adaHedgeWeight_of_nonpos_of_mem [Fintype E] {Δ : ℝ} (hΔ : Δ ≤ 0) {L : E → ℝ}
    {e : E} (he : e ∈ adaHedgeLeaders L) :
    adaHedgeWeight Δ L e = 1 / ((adaHedgeLeaders L).card : ℝ) := by
  rw [adaHedgeWeight_def]; dsimp; split_ifs; rfl

/-- When $\Delta \le 0$, any non-leader $e \notin \mathrm{adaHedgeLeaders}\,L$ receives weight
$0$. -/
lemma adaHedgeWeight_of_nonpos_of_notMem [Fintype E] {Δ : ℝ} (hΔ : Δ ≤ 0)
    {L : E → ℝ} {e : E} (he : e ∉ adaHedgeLeaders L) : adaHedgeWeight Δ L e = 0 := by
  rw [adaHedgeWeight_def]; dsimp; split_ifs; rfl

/-- When $\Delta > 0$, `adaHedgeWeight Δ L e` equals the exponentially weighted posterior at
learning rate $\eta = (\log |E|) / \Delta$. -/
lemma adaHedgeWeight_of_pos [Fintype E] {Δ : ℝ} (hΔ : 0 < Δ) (L : E → ℝ) (e : E) :
    adaHedgeWeight Δ L e =
      Real.exp (-(Real.log (Fintype.card E) / Δ) * L e) /
        ∑ b : E, Real.exp (-(Real.log (Fintype.card E) / Δ) * L b) := by
  rw [adaHedgeWeight_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hΔ.not_ge

/-- Every AdaHedge weight is nonnegative. -/
lemma adaHedgeWeight_nonneg [Fintype E] (Δ : ℝ) (L : E → ℝ) (e : E) :
    0 ≤ adaHedgeWeight Δ L e := by
  have : Nonempty E := ⟨e⟩
  rw [adaHedgeWeight_def]; dsimp; split_ifs
  · positivity
  · exact le_rfl
  · exact div_nonneg (Real.exp_pos _).le (adaHedgeExpSum_pos _ L).le

@[simp, grind =]
lemma sum_adaHedgeWeight_eq_one [Fintype E] [Nonempty E] (Δ : ℝ) (L : E → ℝ) :
    ∑ e : E, adaHedgeWeight Δ L e = 1 := by
  classical
  by_cases hΔ : Δ ≤ 0
  · have hite : ∀ e : E, adaHedgeWeight Δ L e =
        if e ∈ adaHedgeLeaders L then 1 / ((adaHedgeLeaders L).card : ℝ) else 0 := fun e ↦ by
      by_cases he : e ∈ adaHedgeLeaders L
      · rw [adaHedgeWeight_of_nonpos_of_mem hΔ he, ite_eq_left_iff.mpr fun h ↦ absurd he h]
      · rw [adaHedgeWeight_of_nonpos_of_notMem hΔ he, ite_eq_right_iff.mpr fun h ↦ absurd h he]
    simp_rw [hite, ← Finset.sum_filter, Finset.filter_univ_mem (adaHedgeLeaders L),
      Finset.sum_const, nsmul_eq_mul]
    exact mul_one_div_cancel (Nat.cast_ne_zero.mpr (adaHedgeLeaders_nonempty L).card_pos.ne')
  · simp_rw [adaHedgeWeight_of_pos (not_le.mp hΔ), ← Finset.sum_div]
    exact div_self (adaHedgeExpSum_pos _ L).ne'

/-- The `ENNReal.ofReal`-lifted AdaHedge weights sum to $1$. -/
lemma sum_ofReal_adaHedgeWeight [Fintype E] [Nonempty E] (Δ : ℝ) (L : E → ℝ) :
    ∑ e : E, ENNReal.ofReal (adaHedgeWeight Δ L e) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun e _ ↦ adaHedgeWeight_nonneg Δ L e,
    sum_adaHedgeWeight_eq_one, ENNReal.ofReal_one]

/-- Probability mass function on $E$ induced by `ProbabilityTheory.adaHedgeWeight`. -/
noncomputable def adaHedgeDist [Fintype E] [Nonempty E] (Δ : ℝ) (L : E → ℝ) : PMF E :=
  PMF.ofFintype (fun e ↦ ENNReal.ofReal (adaHedgeWeight Δ L e)) (sum_ofReal_adaHedgeWeight Δ L)

lemma adaHedgeDist_def [Fintype E] [Nonempty E] (Δ : ℝ) (L : E → ℝ) :
    adaHedgeDist Δ L = PMF.ofFintype (fun e ↦ ENNReal.ofReal (adaHedgeWeight Δ L e))
      (sum_ofReal_adaHedgeWeight Δ L) := by rfl

@[grind =]
lemma adaHedgeDist_apply [Fintype E] [Nonempty E] (Δ : ℝ) (L : E → ℝ) (e : E) :
    adaHedgeDist Δ L e = ENNReal.ofReal (adaHedgeWeight Δ L e) := by
  rw [adaHedgeDist_def, PMF.ofFintype_apply]

@[simp, grind =]
lemma adaHedgeDist_apply_toReal [Fintype E] [Nonempty E] (Δ : ℝ) (L : E → ℝ) (e : E) :
    (adaHedgeDist Δ L e).toReal = adaHedgeWeight Δ L e := by
  rw [adaHedgeDist_apply, ENNReal.toReal_ofReal (adaHedgeWeight_nonneg Δ L e)]

@[simp]
lemma adaHedgeDist_zero_zero [Fintype E] [Nonempty E] :
    adaHedgeDist 0 (0 : E → ℝ) = uniformPMF E := by
  ext e
  rw [adaHedgeDist_apply, uniformPMF_apply,
    adaHedgeWeight_of_nonpos_of_mem le_rfl (by simp : e ∈ adaHedgeLeaders (0 : E → ℝ))]
  simp [one_div, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos)]

/-- Instantaneous expected (Hedge) loss $h = \sum_{e \in E} w(e)\,\ell(e)$. -/
noncomputable def adaHedgeHedgeLoss [Fintype E] (Δ : ℝ) (L ℓ : E → ℝ) : ℝ :=
  ∑ e : E, adaHedgeWeight Δ L e * ℓ e

lemma adaHedgeHedgeLoss_def [Fintype E] (Δ : ℝ) (L ℓ : E → ℝ) :
    adaHedgeHedgeLoss Δ L ℓ = ∑ e : E, adaHedgeWeight Δ L e * ℓ e := by rfl

/-- Instantaneous mix loss $m$: the minimum loss over `adaHedgeLeaders L` when $\Delta \le 0$ or
$|E| \le 1$, and $-\eta^{-1} \log \sum_{e \in E} w(e)\,\exp(-\eta \ell(e))$ with
$\eta = (\log |E|) / \Delta$ when $\Delta > 0$ and $|E| > 1$. -/
noncomputable def adaHedgeMixLoss [Fintype E] [Nonempty E] (Δ : ℝ) (L ℓ : E → ℝ) : ℝ :=
  if Δ ≤ 0 ∨ Fintype.card E ≤ 1 then
    (adaHedgeLeaders L).inf' (adaHedgeLeaders_nonempty L) ℓ
  else
    -(1 / (Real.log (Fintype.card E) / Δ)) *
      Real.log (∑ e : E, adaHedgeWeight Δ L e * Real.exp (-(Real.log (Fintype.card E) / Δ) * ℓ e))

lemma adaHedgeMixLoss_def [Fintype E] [Nonempty E] (Δ : ℝ) (L ℓ : E → ℝ) :
    adaHedgeMixLoss Δ L ℓ =
      if Δ ≤ 0 ∨ Fintype.card E ≤ 1 then
        (adaHedgeLeaders L).inf' (adaHedgeLeaders_nonempty L) ℓ
      else
        -(1 / (Real.log (Fintype.card E) / Δ)) *
          Real.log (∑ e : E, adaHedgeWeight Δ L e *
            Real.exp (-(Real.log (Fintype.card E) / Δ) * ℓ e)) := by rfl

/-- Instantaneous mixability gap $\delta = h - m$ between expected loss and mix loss. -/
noncomputable def adaHedgeMixGap [Fintype E] [Nonempty E] (Δ : ℝ) (L ℓ : E → ℝ) : ℝ :=
  adaHedgeHedgeLoss Δ L ℓ - adaHedgeMixLoss Δ L ℓ

lemma adaHedgeMixGap_def [Fintype E] [Nonempty E] (Δ : ℝ) (L ℓ : E → ℝ) :
    adaHedgeMixGap Δ L ℓ = adaHedgeHedgeLoss Δ L ℓ - adaHedgeMixLoss Δ L ℓ := by rfl

/-- Cumulative mixability gap $\Delta_t = \sum_{s = 0}^{t - 1} \delta_s$ up to round $t$. -/
noncomputable def adaHedgeCumGap [Fintype E] [Nonempty E] (ℓ : ℕ → E → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => adaHedgeCumGap ℓ t + adaHedgeMixGap (adaHedgeCumGap ℓ t) (cumExpertLoss ℓ t) (ℓ t)

@[simp, grind =]
lemma adaHedgeCumGap_zero [Fintype E] [Nonempty E] (ℓ : ℕ → E → ℝ) :
    adaHedgeCumGap ℓ 0 = 0 := by rfl

@[simp, grind =]
lemma adaHedgeCumGap_succ [Fintype E] [Nonempty E] (ℓ : ℕ → E → ℝ) (t : ℕ) :
    adaHedgeCumGap ℓ (t + 1) =
      adaHedgeCumGap ℓ t + adaHedgeMixGap (adaHedgeCumGap ℓ t) (cumExpertLoss ℓ t) (ℓ t) := by rfl

/-- The AdaHedge forecaster $\mathbb{N} \to \mathrm{PMF}\,E$ playing
`adaHedgeDist (adaHedgeCumGap ℓ t) (cumExpertLoss ℓ t)` at round $t \in \mathbb{N}$. -/
noncomputable def adaHedgeForecaster [Fintype E] [Nonempty E] (ℓ : ℕ → E → ℝ) (t : ℕ) : PMF E :=
  adaHedgeDist (adaHedgeCumGap ℓ t) (cumExpertLoss ℓ t)

lemma adaHedgeForecaster_def [Fintype E] [Nonempty E] (ℓ : ℕ → E → ℝ) (t : ℕ) :
    adaHedgeForecaster ℓ t = adaHedgeDist (adaHedgeCumGap ℓ t) (cumExpertLoss ℓ t) := by rfl

@[simp]
lemma adaHedgeForecaster_zero [Fintype E] [Nonempty E] (ℓ : ℕ → E → ℝ) :
    adaHedgeForecaster ℓ 0 = uniformPMF E := by
  rw [adaHedgeForecaster_def, adaHedgeCumGap_zero,
    show cumExpertLoss ℓ 0 = 0 from funext (cumExpertLoss_zero ℓ), adaHedgeDist_zero_zero]

/-- Log-sum-exp potential $M_\Delta(L)$ associated with cumulative mixability scale $\Delta$:
$\min_{e \in E} L(e)$ when $\Delta \le 0$ or $|E| \le 1$, and
$-\eta^{-1} \log\bigl(|E|^{-1} \sum_{e \in E} \exp(-\eta L(e))\bigr)$ with
$\eta = (\log |E|) / \Delta$ when $\Delta > 0$ and $|E| > 1$. -/
noncomputable def adaHedgePotential [Fintype E] [Nonempty E] (Δ : ℝ) (L : E → ℝ) : ℝ :=
  if Δ ≤ 0 ∨ Fintype.card E ≤ 1 then
    Finset.univ.inf' Finset.univ_nonempty L
  else
    -(1 / (Real.log (Fintype.card E) / Δ)) *
      Real.log ((1 / (Fintype.card E : ℝ)) *
        ∑ e : E, Real.exp (-(Real.log (Fintype.card E) / Δ) * L e))

lemma adaHedgePotential_def [Fintype E] [Nonempty E] (Δ : ℝ) (L : E → ℝ) :
    adaHedgePotential Δ L =
      if Δ ≤ 0 ∨ Fintype.card E ≤ 1 then
        Finset.univ.inf' Finset.univ_nonempty L
      else
        -(1 / (Real.log (Fintype.card E) / Δ)) *
          Real.log ((1 / (Fintype.card E : ℝ)) *
            ∑ e : E, Real.exp (-(Real.log (Fintype.card E) / Δ) * L e)) := by rfl

@[simp, grind =]
lemma adaHedgePotential_zero_loss [Fintype E] [Nonempty E] (Δ : ℝ) :
    adaHedgePotential Δ (0 : E → ℝ) = 0 := by
  rw [adaHedgePotential_def]; split_ifs
  · obtain ⟨e₀⟩ := ‹Nonempty E›
    exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ e₀))
      (Finset.le_inf' _ _ fun _ _ ↦ le_rfl)
  · simp [one_div]

end AdaHedgeDefs

section MixGapAndPotential

private lemma inf_eq_of_card_le_one {E : Type*} [Fintype E] (hcard : Fintype.card E ≤ 1)
    (s : Finset E) (hs : s.Nonempty) (f : E → ℝ) (e₀ : E) : s.inf' hs f = f e₀ := by
  have hsub : Subsingleton E := Fintype.card_le_one_iff_subsingleton.mp hcard
  obtain ⟨e₁, he₁⟩ := id hs
  exact le_antisymm (Subsingleton.elim e₁ e₀ ▸ Finset.inf'_le f he₁)
    (Finset.le_inf' hs f fun c _ ↦ (congrArg f (Subsingleton.elim c e₀)).ge)

variable {E : Type*} [Fintype E] [Nonempty E]

private lemma adaHedgeHedgeLoss_of_card_le_one (hcard : Fintype.card E ≤ 1) (Δ : ℝ)
    (L ℓ : E → ℝ) (e₀ : E) : adaHedgeHedgeLoss Δ L ℓ = ℓ e₀ := by
  have hsub : Subsingleton E := Fintype.card_le_one_iff_subsingleton.mp hcard
  have hw := sum_adaHedgeWeight_eq_one Δ L
  rw [Finset.sum_eq_single e₀ (fun b _ hb ↦ absurd (Subsingleton.elim b e₀) hb)
    (fun h ↦ absurd (Finset.mem_univ e₀) h)] at hw
  rw [adaHedgeHedgeLoss_def, Finset.sum_eq_single e₀
    (fun b _ hb ↦ absurd (Subsingleton.elim b e₀) hb) (fun h ↦ absurd (Finset.mem_univ e₀) h),
    hw, one_mul]

private lemma adaHedgeMixEnum_pos (Δ : ℝ) (L ℓ : E → ℝ) (η : ℝ) :
    0 < ∑ e : E, adaHedgeWeight Δ L e * Real.exp (-η * ℓ e) := by
  obtain ⟨e₀, he₀⟩ := (adaHedgeDist Δ L).support_nonempty
  have hw₀ : 0 < adaHedgeWeight Δ L e₀ := by
    rw [← adaHedgeDist_apply_toReal]
    exact ENNReal.toReal_pos ((PMF.mem_support_iff _ e₀).mp he₀) ((adaHedgeDist Δ L).apply_ne_top _)
  exact Finset.sum_pos' (fun e _ ↦ mul_nonneg (adaHedgeWeight_nonneg Δ L e) (Real.exp_pos _).le)
    ⟨e₀, Finset.mem_univ e₀, mul_pos hw₀ (Real.exp_pos _)⟩

/-- **Nonnegativity of the AdaHedge mixability gap**: $0 \le \delta$ for all $\Delta, L, \ell$. -/
theorem adaHedgeMixGap_nonneg (Δ : ℝ) (L ℓ : E → ℝ) : 0 ≤ adaHedgeMixGap Δ L ℓ := by
  rw [adaHedgeMixGap_def, sub_nonneg, adaHedgeMixLoss_def]
  split_ifs with hcond
  · rcases hcond with hΔ | hcard
    · set m := (adaHedgeLeaders L).inf' (adaHedgeLeaders_nonempty L) ℓ
      rw [adaHedgeHedgeLoss_def, show m = ∑ e : E, adaHedgeWeight Δ L e * m by
        rw [← Finset.sum_mul, sum_adaHedgeWeight_eq_one, one_mul]]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      by_cases he : e ∈ adaHedgeLeaders L
      · exact mul_le_mul_of_nonneg_left (Finset.inf'_le ℓ he) (adaHedgeWeight_nonneg Δ L e)
      · rw [adaHedgeWeight_of_nonpos_of_notMem hΔ he, zero_mul, zero_mul]
    · obtain ⟨e₀⟩ := ‹Nonempty E›
      rw [adaHedgeHedgeLoss_of_card_le_one hcard Δ L ℓ e₀, inf_eq_of_card_le_one hcard _ _ ℓ e₀]
  · push Not at hcond; obtain ⟨hΔ, hcard⟩ := hcond
    set η := Real.log (Fintype.card E) / Δ
    have hη : 0 < η := div_pos (Real.log_pos (by exact_mod_cast hcard)) hΔ
    have hjensen := convexOn_exp.map_sum_le (t := Finset.univ) (w := adaHedgeWeight Δ L)
      (p := fun e ↦ -η * ℓ e) (fun e _ ↦ adaHedgeWeight_nonneg Δ L e)
      (sum_adaHedgeWeight_eq_one Δ L) (fun _ _ ↦ Set.mem_univ _)
    have hlog := Real.log_le_log (Real.exp_pos _) hjensen
    have hsum : (∑ i : E, adaHedgeWeight Δ L i • (-η * ℓ i)) = -η * adaHedgeHedgeLoss Δ L ℓ := by
      simp only [adaHedgeHedgeLoss_def, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by ring
    rw [Real.log_exp, hsum] at hlog
    have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (one_div_pos.mpr hη).le)
    simp only [smul_eq_mul] at hmul
    have hlhs : -(1 / η) * (-η * adaHedgeHedgeLoss Δ L ℓ) = adaHedgeHedgeLoss Δ L ℓ := by
      field_simp [hη.ne']
    linarith

/-- Cumulative mixability gap $\Delta_t$ is nonnegative at every round $t \in \mathbb{N}$. -/
lemma adaHedgeCumGap_nonneg (ℓ : ℕ → E → ℝ) (t : ℕ) : 0 ≤ adaHedgeCumGap ℓ t := by
  induction t with
  | zero => simp
  | succ t ih => exact add_nonneg ih (adaHedgeMixGap_nonneg _ _ _)

/-- If $\ell(e) \in [a, b]$ for all $e \in E$, then `adaHedgeHedgeLoss Δ L ℓ ∈ [a, b]`. -/
lemma adaHedgeHedgeLoss_mem_Icc {a b : ℝ} (Δ : ℝ) (L : E → ℝ) {ℓ : E → ℝ}
    (hℓ : ∀ e, ℓ e ∈ Set.Icc a b) : adaHedgeHedgeLoss Δ L ℓ ∈ Set.Icc a b := by
  rw [Set.mem_Icc, adaHedgeHedgeLoss_def]
  refine ⟨?_, ?_⟩
  · rw [show a = ∑ e : E, adaHedgeWeight Δ L e * a by
      rw [← Finset.sum_mul, sum_adaHedgeWeight_eq_one, one_mul]]
    exact Finset.sum_le_sum fun e _ ↦
      mul_le_mul_of_nonneg_left (hℓ e).1 (adaHedgeWeight_nonneg Δ L e)
  · rw [show b = ∑ e : E, adaHedgeWeight Δ L e * b by
      rw [← Finset.sum_mul, sum_adaHedgeWeight_eq_one, one_mul]]
    exact Finset.sum_le_sum fun e _ ↦
      mul_le_mul_of_nonneg_left (hℓ e).2 (adaHedgeWeight_nonneg Δ L e)

/-- If $\ell(e) \in [a, b]$ for all $e \in E$, then `adaHedgeMixLoss Δ L ℓ ∈ [a, b]`. -/
lemma adaHedgeMixLoss_mem_Icc {a b : ℝ} (Δ : ℝ) (L : E → ℝ) {ℓ : E → ℝ}
    (hℓ : ∀ e, ℓ e ∈ Set.Icc a b) : adaHedgeMixLoss Δ L ℓ ∈ Set.Icc a b := by
  refine ⟨?_, (sub_nonneg.mp (adaHedgeMixGap_nonneg Δ L ℓ)).trans
    (adaHedgeHedgeLoss_mem_Icc Δ L hℓ).2⟩
  rw [adaHedgeMixLoss_def]; split_ifs with hcond
  · exact Finset.le_inf' _ _ fun e _ ↦ (hℓ e).1
  · push Not at hcond; obtain ⟨hΔ, hcard⟩ := hcond
    set η := Real.log (Fintype.card E) / Δ
    have hη : 0 < η := div_pos (Real.log_pos (by exact_mod_cast hcard)) hΔ
    have hsum : ∑ e : E, adaHedgeWeight Δ L e * Real.exp (-η * ℓ e) ≤ Real.exp (-η * a) := by
      rw [show Real.exp (-η * a) = ∑ e : E, adaHedgeWeight Δ L e * Real.exp (-η * a) by
        rw [← Finset.sum_mul, sum_adaHedgeWeight_eq_one, one_mul]]
      exact Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [(hℓ e).1])) (adaHedgeWeight_nonneg Δ L e)
    have hlog := Real.log_le_log (adaHedgeMixEnum_pos Δ L ℓ η) hsum
    rw [Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (one_div_pos.mpr hη).le)
    have hrhs : -(1 / η) * (-η * a) = a := by field_simp [hη.ne']
    linarith

/-- **Range bound for the AdaHedge mixability gap**: if $\ell(e) \in [a, b]$ for all $e \in E$,
then $\delta \le b - a$. -/
theorem adaHedgeMixGap_le_sub {a b : ℝ} (Δ : ℝ) (L : E → ℝ) {ℓ : E → ℝ}
    (hℓ : ∀ e, ℓ e ∈ Set.Icc a b) : adaHedgeMixGap Δ L ℓ ≤ b - a :=
  sub_le_sub (adaHedgeHedgeLoss_mem_Icc Δ L hℓ).2 (adaHedgeMixLoss_mem_Icc Δ L hℓ).1

/-- **Hoeffding mixability gap bound**: when $\Delta > 0$, $|E| > 1$, and $\ell(e) \in [a, b]$ for
all $e \in E$, one has $\delta \le \frac{\log |E|}{\Delta} \cdot \frac{(b - a)^2}{8}$. -/
theorem adaHedgeMixGap_le_of_pos {a b : ℝ} {Δ : ℝ} (hΔ : 0 < Δ) (hcard : 1 < Fintype.card E)
    (L : E → ℝ) {ℓ : E → ℝ} (hℓ : ∀ e, ℓ e ∈ Set.Icc a b) :
    adaHedgeMixGap Δ L ℓ ≤ (Real.log (Fintype.card E) / Δ) * (b - a) ^ 2 / 8 := by
  obtain ⟨e₀⟩ := ‹Nonempty E›
  have hab : a ≤ b := (hℓ e₀).1.trans (hℓ e₀).2
  have hcond : ¬(Δ ≤ 0 ∨ Fintype.card E ≤ 1) := by push Not; exact ⟨hΔ, hcard⟩
  rw [adaHedgeMixGap_def, adaHedgeMixLoss_def, ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
  set p := adaHedgeDist Δ L
  set η := Real.log (Fintype.card E) / Δ
  have hη : 0 < η := div_pos (Real.log_pos (by exact_mod_cast hcard)) hΔ
  let _ : MeasurableSpace E := ⊤
  have _ : MeasurableSingletonClass E := ⟨fun _ ↦ trivial⟩
  have hm : AEMeasurable ℓ p.toMeasure := Measurable.aemeasurable fun _ _ ↦ trivial
  have hmgf := (hasSubgaussianMGF_of_mem_Icc hm (ae_of_all _ hℓ)).mgf_le (-η)
  have hmean : ∫ e, ℓ e ∂p.toMeasure = adaHedgeHedgeLoss Δ L ℓ := by
    simpa [p, adaHedgeHedgeLoss_def, smul_eq_mul] using PMF.integral_eq_sum p ℓ
  have hexp_sum : mgf ℓ p.toMeasure (-η) = ∑ e : E, adaHedgeWeight Δ L e * Real.exp (-η * ℓ e) := by
    simpa [mgf, p, smul_eq_mul] using PMF.integral_eq_sum p (fun e ↦ Real.exp (-η * ℓ e))
  have hshift : mgf (fun e ↦ ℓ e - ∫ x, ℓ x ∂p.toMeasure) p.toMeasure (-η) =
      mgf ℓ p.toMeasure (-η) * Real.exp ((-η) * -(∫ x, ℓ x ∂p.toMeasure)) := by
    simpa [sub_eq_add_neg] using
      mgf_add_const (X := ℓ) (μ := p.toMeasure) (t := -η) (-(∫ x, ℓ x ∂p.toMeasure))
  rw [hshift, hexp_sum, hmean] at hmgf
  have hpos := adaHedgeMixEnum_pos Δ L ℓ η
  have hlog := Real.log_le_log (mul_pos hpos (Real.exp_pos _)) hmgf
  have hba : ((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) * (-η) ^ 2 / 2 = η ^ 2 * (b - a) ^ 2 / 8 := by
    push_cast; rw [Real.norm_of_nonneg (sub_nonneg.mpr hab)]; ring
  rw [Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp, hba] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (one_div_pos.mpr hη).le
  have h1 : 1 / η * (Real.log (∑ e : E, adaHedgeWeight Δ L e * Real.exp (-η * ℓ e)) +
      -η * -adaHedgeHedgeLoss Δ L ℓ) =
      adaHedgeHedgeLoss Δ L ℓ -
        -(1 / η) * Real.log (∑ e : E, adaHedgeWeight Δ L e * Real.exp (-η * ℓ e)) := by
    field_simp [hη.ne']; ring
  have h2 : 1 / η * (η ^ 2 * (b - a) ^ 2 / 8) = η * (b - a) ^ 2 / 8 := by field_simp [hη.ne']
  linarith

/-- **Scale-multiplied Hoeffding inequality**: for every $\Delta \ge 0$ and $\ell : E \to [a, b]$,
$2 \Delta \delta \le \frac{(b - a)^2 \log |E|}{4}$. -/
theorem two_mul_mul_adaHedgeMixGap_le {a b : ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ) (L : E → ℝ) {ℓ : E → ℝ}
    (hℓ : ∀ e, ℓ e ∈ Set.Icc a b) :
    2 * Δ * adaHedgeMixGap Δ L ℓ ≤ (b - a) ^ 2 * Real.log (Fintype.card E) / 4 := by
  have hlog : 0 ≤ Real.log (Fintype.card E) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  rcases hΔ.eq_or_lt with rfl | hΔ_pos
  · simp only [mul_zero, zero_mul]; positivity
  · by_cases hcard : 1 < Fintype.card E
    · have h := mul_le_mul_of_nonneg_left (adaHedgeMixGap_le_of_pos hΔ_pos hcard L hℓ)
        (by positivity : 0 ≤ 2 * Δ)
      have hrhs : 2 * Δ * ((Real.log (Fintype.card E) / Δ) * (b - a) ^ 2 / 8) =
          (b - a) ^ 2 * Real.log (Fintype.card E) / 4 := by field_simp [hΔ_pos.ne']; ring
      linarith
    · obtain ⟨e₀⟩ := ‹Nonempty E›
      have hle1 : Fintype.card E ≤ 1 := not_lt.mp hcard
      have hgap0 : adaHedgeMixGap Δ L ℓ = 0 := by
        rw [adaHedgeMixGap_def, adaHedgeHedgeLoss_of_card_le_one hle1 Δ L ℓ e₀,
          adaHedgeMixLoss_def, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hle1) h,
          inf_eq_of_card_le_one hle1 _ _ ℓ e₀, sub_self]
      rw [hgap0, mul_zero]; positivity

/-- Whenever $\Delta_t = 0$, all experts share equal cumulative loss up to round $t$. -/
lemma cumExpertLoss_eq_of_adaHedgeCumGap_eq_zero {ℓ : ℕ → E → ℝ} {t : ℕ}
    (h0 : adaHedgeCumGap ℓ t = 0) (e₁ e₂ : E) :
    cumExpertLoss ℓ t e₁ = cumExpertLoss ℓ t e₂ := by
  induction t generalizing e₁ e₂ with
  | zero => simp
  | succ t ih =>
    rw [adaHedgeCumGap_succ] at h0
    have hδ_nn := adaHedgeMixGap_nonneg (adaHedgeCumGap ℓ t) (cumExpertLoss ℓ t) (ℓ t)
    have hΔ_nn := adaHedgeCumGap_nonneg ℓ t
    have hΔ0 : adaHedgeCumGap ℓ t = 0 := by linarith
    have hδ0 : adaHedgeMixGap 0 (cumExpertLoss ℓ t) (ℓ t) = 0 := by rw [← hΔ0]; linarith
    have hlead : adaHedgeLeaders (cumExpertLoss ℓ t) = Finset.univ := by
      rw [show cumExpertLoss ℓ t = fun _ ↦ cumExpertLoss ℓ t e₁ from funext fun e ↦ ih hΔ0 e e₁,
        adaHedgeLeaders_const]
    set m := (adaHedgeLeaders (cumExpertLoss ℓ t)).inf' (adaHedgeLeaders_nonempty _) (ℓ t)
    have hcard_pos : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
    have hw : ∀ e : E, adaHedgeWeight 0 (cumExpertLoss ℓ t) e = 1 / (Fintype.card E : ℝ) := by
      intro e
      rw [adaHedgeWeight_of_nonpos_of_mem le_rfl (hlead ▸ Finset.mem_univ e), hlead,
        Finset.card_univ]
    have hm_eq : adaHedgeMixLoss 0 (cumExpertLoss ℓ t) (ℓ t) = m := by
      rw [adaHedgeMixLoss_def, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl le_rfl) h]
    have hsum_zero : ∑ e : E, (1 / (Fintype.card E : ℝ)) * (ℓ t e - m) = 0 := by
      calc
        ∑ e : E, (1 / (Fintype.card E : ℝ)) * (ℓ t e - m) =
            (∑ e : E, adaHedgeWeight 0 (cumExpertLoss ℓ t) e * ℓ t e) -
              (∑ e : E, adaHedgeWeight 0 (cumExpertLoss ℓ t) e) * m := by
          simp_rw [hw, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
        _ = 0 := by
          rw [sum_adaHedgeWeight_eq_one, one_mul, ← hm_eq, ← adaHedgeHedgeLoss_def,
            ← adaHedgeMixGap_def, hδ0]
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦
      mul_nonneg (by positivity) (sub_nonneg.mpr
        (Finset.inf'_le (ℓ t) (hlead ▸ Finset.mem_univ e)))).mp hsum_zero
    have hℓ_eq : ∀ e : E, ℓ t e = m := fun e ↦ sub_eq_zero.mp
      ((mul_eq_zero.mp (hterm_zero e (Finset.mem_univ e))).resolve_left (by positivity))
    rw [cumExpertLoss_succ, cumExpertLoss_succ, ih hΔ0 e₁ e₂, hℓ_eq e₁, hℓ_eq e₂]

/-- Whenever $\Delta_t = 0$, every expert in $E$ is a cumulative-loss leader at round $t$. -/
lemma adaHedgeLeaders_of_adaHedgeCumGap_eq_zero {ℓ : ℕ → E → ℝ} {t : ℕ}
    (h0 : adaHedgeCumGap ℓ t = 0) : adaHedgeLeaders (cumExpertLoss ℓ t) = Finset.univ := by
  obtain ⟨e₀⟩ := ‹Nonempty E›
  rw [show cumExpertLoss ℓ t = fun _ ↦ cumExpertLoss ℓ t e₀ from
    funext fun e ↦ cumExpertLoss_eq_of_adaHedgeCumGap_eq_zero h0 e e₀, adaHedgeLeaders_const]

/-- For $\Delta > 0$ and $|E| > 1$, $m(\Delta, L, \ell) = M_\Delta(L + \ell) - M_\Delta(L)$. -/
lemma adaHedgeMixLoss_eq_potential_sub_of_pos {Δ : ℝ} (hΔ : 0 < Δ) (hcard : 1 < Fintype.card E)
    (L ℓ : E → ℝ) :
    adaHedgeMixLoss Δ L ℓ = adaHedgePotential Δ (L + ℓ) - adaHedgePotential Δ L := by
  have hcond : ¬(Δ ≤ 0 ∨ Fintype.card E ≤ 1) := by push Not; exact ⟨hΔ, hcard⟩
  rw [adaHedgeMixLoss_def, adaHedgePotential_def, adaHedgePotential_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h hcond, ite_eq_right_iff.mpr fun h ↦ absurd h hcond,
    ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
  set η := Real.log (Fintype.card E) / Δ
  have hcard_pos : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
  have hZ1 := adaHedgeExpSum_pos η (L + ℓ)
  have hZ0 := adaHedgeExpSum_pos η L
  have hratio : ((1 / (Fintype.card E : ℝ)) * ∑ e : E, Real.exp (-η * (L + ℓ) e)) /
      ((1 / (Fintype.card E : ℝ)) * ∑ e : E, Real.exp (-η * L e)) =
      ∑ e : E, adaHedgeWeight Δ L e * Real.exp (-η * ℓ e) := by
    rw [mul_div_mul_left _ _ (by positivity), Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [adaHedgeWeight_of_pos hΔ, Pi.add_apply, mul_add, Real.exp_add, div_mul_eq_mul_div]
  have hlog_sub : Real.log ((1 / (Fintype.card E : ℝ)) * ∑ e : E, Real.exp (-η * (L + ℓ) e)) -
      Real.log ((1 / (Fintype.card E : ℝ)) * ∑ e : E, Real.exp (-η * L e)) =
      Real.log (∑ e : E, adaHedgeWeight Δ L e * Real.exp (-η * ℓ e)) := by
    rw [← Real.log_div (by positivity) (by positivity), hratio]
  rw [← hlog_sub]; ring

/-- Along any AdaHedge trajectory, $m_t = M_{\Delta_t}(L_{t + 1}) - M_{\Delta_t}(L_t)$. -/
lemma adaHedgeMixLoss_step_eq_potential_sub (ℓ : ℕ → E → ℝ) (t : ℕ) :
    adaHedgeMixLoss (adaHedgeCumGap ℓ t) (cumExpertLoss ℓ t) (ℓ t) =
      adaHedgePotential (adaHedgeCumGap ℓ t) (cumExpertLoss ℓ (t + 1)) -
        adaHedgePotential (adaHedgeCumGap ℓ t) (cumExpertLoss ℓ t) := by
  by_cases hcard : Fintype.card E ≤ 1
  · obtain ⟨e₀⟩ := ‹Nonempty E›
    have hcond : adaHedgeCumGap ℓ t ≤ 0 ∨ Fintype.card E ≤ 1 := Or.inr hcard
    rw [adaHedgeMixLoss_def, adaHedgePotential_def, adaHedgePotential_def,
      ite_eq_left_iff.mpr fun h ↦ absurd hcond h, ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
      ite_eq_left_iff.mpr fun h ↦ absurd hcond h, inf_eq_of_card_le_one hcard _ _ _ e₀,
      inf_eq_of_card_le_one hcard _ _ _ e₀, inf_eq_of_card_le_one hcard _ _ _ e₀,
      cumExpertLoss_succ]
    ring
  · rcases (adaHedgeCumGap_nonneg ℓ t).eq_or_lt with hΔ0 | hΔ_pos
    · symm at hΔ0
      obtain ⟨e₀⟩ := ‹Nonempty E›
      have hlead := adaHedgeLeaders_of_adaHedgeCumGap_eq_zero hΔ0
      have hc : ∀ e : E, cumExpertLoss ℓ t e = cumExpertLoss ℓ t e₀ := fun e ↦
        cumExpertLoss_eq_of_adaHedgeCumGap_eq_zero hΔ0 e e₀
      have hcond : (0 : ℝ) ≤ 0 ∨ Fintype.card E ≤ 1 := Or.inl le_rfl
      rw [hΔ0, adaHedgeMixLoss_def, adaHedgePotential_def, adaHedgePotential_def,
        ite_eq_left_iff.mpr fun h ↦ absurd hcond h, ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
        ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      have hinf_t : Finset.univ.inf' Finset.univ_nonempty (cumExpertLoss ℓ t) =
          cumExpertLoss ℓ t e₀ :=
        le_antisymm (Finset.inf'_le _ (Finset.mem_univ e₀))
          (Finset.le_inf' _ _ fun e _ ↦ (hc e).ge)
      have hinf_m : (adaHedgeLeaders (cumExpertLoss ℓ t)).inf'
          (adaHedgeLeaders_nonempty _) (ℓ t) = Finset.univ.inf' Finset.univ_nonempty (ℓ t) := by
        congr 1
      have hinf_s : Finset.univ.inf' Finset.univ_nonempty (cumExpertLoss ℓ (t + 1)) =
          cumExpertLoss ℓ t e₀ + Finset.univ.inf' Finset.univ_nonempty (ℓ t) := by
        refine le_antisymm ?_ (Finset.le_inf' _ _ fun e _ ↦ ?_)
        · obtain ⟨e₁, _, he₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (ℓ t)
          have hle := Finset.inf'_le (cumExpertLoss ℓ (t + 1)) (Finset.mem_univ e₁)
          rw [cumExpertLoss_succ, hc e₁] at hle; linarith
        · rw [cumExpertLoss_succ, hc e]
          linarith [Finset.inf'_le (ℓ t) (Finset.mem_univ e)]
      rw [hinf_m, hinf_t, hinf_s]; ring
    · rw [show cumExpertLoss ℓ (t + 1) = cumExpertLoss ℓ t + ℓ t from
        funext (cumExpertLoss_succ ℓ t)]
      exact adaHedgeMixLoss_eq_potential_sub_of_pos hΔ_pos (not_le.mp hcard) _ _

/-- The AdaHedge potential dominates $\min_{e \in E} L(e)$ for all $\Delta \in \mathbb{R}$. -/
lemma inf_le_adaHedgePotential (Δ : ℝ) (L : E → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty L ≤ adaHedgePotential Δ L := by
  rw [adaHedgePotential_def]; split_ifs with hcond
  · exact le_rfl
  · push Not at hcond; obtain ⟨hΔ, hcard⟩ := hcond
    set η := Real.log (Fintype.card E) / Δ
    set m := Finset.univ.inf' Finset.univ_nonempty L
    have hη : 0 < η := div_pos (Real.log_pos (by exact_mod_cast hcard)) hΔ
    have hcard_pos : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
    have h1 : ∑ e : E, Real.exp (-η * L e) ≤ (Fintype.card E : ℝ) * Real.exp (-η * m) := by
      rw [show (Fintype.card E : ℝ) * Real.exp (-η * m) = ∑ _ : E, Real.exp (-η * m) by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]]
      exact Finset.sum_le_sum fun e _ ↦ Real.exp_le_exp.mpr
        (by nlinarith [Finset.inf'_le L (Finset.mem_univ e)])
    have hsum : (1 / (Fintype.card E : ℝ)) * ∑ e : E, Real.exp (-η * L e) ≤ Real.exp (-η * m) := by
      calc
        (1 / (Fintype.card E : ℝ)) * ∑ e : E, Real.exp (-η * L e) ≤
            (1 / (Fintype.card E : ℝ)) * ((Fintype.card E : ℝ) * Real.exp (-η * m)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = Real.exp (-η * m) := by field_simp [hcard_pos.ne']
    have hlog := Real.log_le_log (mul_pos (by positivity) (adaHedgeExpSum_pos η L)) hsum
    rw [Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (one_div_pos.mpr hη).le)
    have hlhs : -(1 / η) * (-η * m) = m := by field_simp [hη.ne']
    linarith

/-- For $\Delta \ge 0$, $M_\Delta(L) \le \min_{e \in E} L(e) + \Delta$. -/
lemma adaHedgePotential_le_inf_add {Δ : ℝ} (hΔ : 0 ≤ Δ) (L : E → ℝ) :
    adaHedgePotential Δ L ≤ Finset.univ.inf' Finset.univ_nonempty L + Δ := by
  rw [adaHedgePotential_def]; split_ifs with hcond
  · linarith
  · push Not at hcond; obtain ⟨hΔ_pos, hcard⟩ := hcond
    set η := Real.log (Fintype.card E) / Δ
    set m := Finset.univ.inf' Finset.univ_nonempty L
    have hlog_pos : 0 < Real.log (Fintype.card E) := Real.log_pos (by exact_mod_cast hcard)
    have hη : 0 < η := div_pos hlog_pos hΔ_pos
    have hcard_pos : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
    obtain ⟨e₀, _, he₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty L
    have hterm : Real.exp (-η * m) ≤ ∑ e : E, Real.exp (-η * L e) := by
      rw [show m = L e₀ from he₀]
      exact Finset.single_le_sum (f := fun e ↦ Real.exp (-η * L e))
        (fun e _ ↦ (Real.exp_pos _).le) (Finset.mem_univ e₀)
    have hlog := Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left hterm (by positivity : 0 ≤ 1 / (Fintype.card E : ℝ)))
    simp only [one_div] at hlog ⊢
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (inv_pos.mpr hη).le)
    have hrhs : -η⁻¹ * (-Real.log (Fintype.card E) + -η * m) = m + Δ := by
      dsimp only [η]; field_simp [hΔ_pos.ne', hlog_pos.ne']; ring
    linarith

private lemma rpow_sum_le_sum_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (∑ i ∈ s, f i) ^ q ≤ ∑ i ∈ s, f i ^ q := by
  classical
  induction s using Finset.induction with
  | empty => simp [Real.zero_rpow hq0.ne']
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Real.rpow_add_le_add_rpow (hf a (Finset.mem_insert_self a s))
      (Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hq0.le hq1).trans
      (add_le_add_right (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) _)

/-- **Scale monotonicity of the AdaHedge potential**: for $0 \le \Delta_1 \le \Delta_2$,
$M_{\Delta_1}(L) \le M_{\Delta_2}(L)$. -/
theorem adaHedgePotential_mono {Δ₁ Δ₂ : ℝ} (hΔ₁ : 0 ≤ Δ₁) (h12 : Δ₁ ≤ Δ₂) (L : E → ℝ) :
    adaHedgePotential Δ₁ L ≤ adaHedgePotential Δ₂ L := by
  by_cases hcard : Fintype.card E ≤ 1
  · rw [adaHedgePotential_def, adaHedgePotential_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hcard) h,
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hcard) h]
  · rcases hΔ₁.eq_or_lt with rfl | hΔ₁_pos
    · rw [adaHedgePotential_def 0 L, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl le_rfl) h]
      exact inf_le_adaHedgePotential Δ₂ L
    · have hΔ₂_pos : 0 < Δ₂ := hΔ₁_pos.trans_le h12
      have hcard_gt : 1 < Fintype.card E := not_le.mp hcard
      rw [adaHedgePotential_def, adaHedgePotential_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by push Not; exact ⟨hΔ₁_pos, hcard_gt⟩),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by push Not; exact ⟨hΔ₂_pos, hcard_gt⟩)]
      set η₁ := Real.log (Fintype.card E) / Δ₁
      set η₂ := Real.log (Fintype.card E) / Δ₂
      set p := Δ₂ / Δ₁
      have hlog_pos : 0 < Real.log (Fintype.card E) := Real.log_pos (by exact_mod_cast hcard_gt)
      have hη₁ : 0 < η₁ := div_pos hlog_pos hΔ₁_pos
      have hp1 : 1 ≤ p := (one_le_div hΔ₁_pos).mpr h12
      have hcard_pos : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
      have hw_sum : ∑ _ : E, (1 / (Fintype.card E : ℝ)) = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hcard_pos.ne']
      have hjensen := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
        (fun _ : E ↦ 1 / (Fintype.card E : ℝ)) (fun e ↦ Real.exp (-η₂ * L e))
        (fun _ _ ↦ by positivity) hw_sum (fun e _ ↦ (Real.exp_pos _).le) hp1
      have hrhs_eq : (∑ e : E, (1 / (Fintype.card E : ℝ)) * Real.exp (-η₂ * L e) ^ p) =
          (1 / (Fintype.card E : ℝ)) * ∑ e : E, Real.exp (-η₁ * L e) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
        congr 1; rw [← Real.exp_mul]; congr 1
        dsimp only [η₁, η₂, p]; field_simp [hΔ₁_pos.ne', hΔ₂_pos.ne']
      rw [← Finset.mul_sum, hrhs_eq] at hjensen
      have hbase_pos : 0 < (1 / (Fintype.card E : ℝ)) * ∑ e : E, Real.exp (-η₂ * L e) :=
        mul_pos (by positivity) (adaHedgeExpSum_pos η₂ L)
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos hbase_pos p) hjensen
      rw [Real.log_rpow hbase_pos] at hlog
      have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (one_div_pos.mpr hη₁).le)
      have hscale : -(1 / η₁) * (p * Real.log ((1 / (Fintype.card E : ℝ)) *
          ∑ e : E, Real.exp (-η₂ * L e))) =
          -(1 / η₂) * Real.log ((1 / (Fintype.card E : ℝ)) *
            ∑ e : E, Real.exp (-η₂ * L e)) := by
        dsimp only [η₁, η₂, p]; field_simp [hΔ₁_pos.ne', hΔ₂_pos.ne', hlog_pos.ne']
      linarith

/-- **$1$-Lipschitz scale bound for the AdaHedge potential**: for $0 \le \Delta_1 \le \Delta_2$,
$M_{\Delta_2}(L) - M_{\Delta_1}(L) \le \Delta_2 - \Delta_1$. -/
theorem adaHedgePotential_sub_le {Δ₁ Δ₂ : ℝ} (hΔ₁ : 0 ≤ Δ₁) (h12 : Δ₁ ≤ Δ₂) (L : E → ℝ) :
    adaHedgePotential Δ₂ L - adaHedgePotential Δ₁ L ≤ Δ₂ - Δ₁ := by
  by_cases hcard : Fintype.card E ≤ 1
  · rw [adaHedgePotential_def, adaHedgePotential_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hcard) h,
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hcard) h, sub_self]; linarith
  · rcases hΔ₁.eq_or_lt with rfl | hΔ₁_pos
    · rw [adaHedgePotential_def 0 L, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl le_rfl) h, sub_zero]
      linarith [adaHedgePotential_le_inf_add h12 L]
    · have hΔ₂_pos : 0 < Δ₂ := hΔ₁_pos.trans_le h12
      have hcard_gt : 1 < Fintype.card E := not_le.mp hcard
      rw [adaHedgePotential_def, adaHedgePotential_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by push Not; exact ⟨hΔ₂_pos, hcard_gt⟩),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by push Not; exact ⟨hΔ₁_pos, hcard_gt⟩)]
      set η₁ := Real.log (Fintype.card E) / Δ₁
      set η₂ := Real.log (Fintype.card E) / Δ₂
      set q := Δ₁ / Δ₂
      have hlog_pos : 0 < Real.log (Fintype.card E) := Real.log_pos (by exact_mod_cast hcard_gt)
      have hη₂ : 0 < η₂ := div_pos hlog_pos hΔ₂_pos
      have hq0 : 0 < q := div_pos hΔ₁_pos hΔ₂_pos
      have hcard_pos : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
      have hsubadd := rpow_sum_le_sum_rpow Finset.univ (fun e ↦ Real.exp (-η₁ * L e))
        (fun e _ ↦ (Real.exp_pos _).le) hq0 ((div_le_one hΔ₂_pos).mpr h12)
      have hrhs_eq : (∑ e : E, Real.exp (-η₁ * L e) ^ q) = ∑ e : E, Real.exp (-η₂ * L e) := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [← Real.exp_mul]; congr 1
        dsimp only [η₁, η₂, q]; field_simp [hΔ₁_pos.ne', hΔ₂_pos.ne']
      rw [hrhs_eq] at hsubadd
      have hZ1_pos := adaHedgeExpSum_pos η₁ L
      have hlog := Real.log_le_log (mul_pos (by positivity) (Real.rpow_pos_of_pos hZ1_pos q))
        (mul_le_mul_of_nonneg_left hsubadd (by positivity : 0 ≤ (Fintype.card E : ℝ)⁻¹))
      have hZ1_split : Real.log (∑ e : E, Real.exp (-η₁ * L e)) =
          Real.log (Fintype.card E) +
            Real.log ((Fintype.card E : ℝ)⁻¹ * ∑ e : E, Real.exp (-η₁ * L e)) := by
        rw [Real.log_mul (by positivity) hZ1_pos.ne', Real.log_inv]; ring
      rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hZ1_pos q).ne',
        Real.log_rpow hZ1_pos, hZ1_split, Real.log_inv] at hlog
      simp only [one_div]
      have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (inv_pos.mpr hη₂).le)
      have hident : -η₂⁻¹ * (-Real.log (Fintype.card E) +
          q * (Real.log (Fintype.card E) +
            Real.log ((Fintype.card E : ℝ)⁻¹ * ∑ e : E, Real.exp (-η₁ * L e)))) =
          (Δ₂ - Δ₁) + -η₁⁻¹ *
            Real.log ((Fintype.card E : ℝ)⁻¹ * ∑ e : E, Real.exp (-η₁ * L e)) := by
        dsimp only [η₁, η₂, q]; field_simp [hΔ₁_pos.ne', hΔ₂_pos.ne', hlog_pos.ne']; ring
      linarith

end MixGapAndPotential

section AdaHedgeRegret

variable {E : Type*} [Fintype E] [Nonempty E]

/-- **Cumulative mixability gap bound on $[a, b]$**: if $a \le b$ and $\ell_t(e) \in [a, b]$ for
all $t < T$ and $e \in E$, then
$\Delta_T \le (b - a)\bigl(\frac{1}{2}\sqrt{T \log |E|} + 1\bigr)$. -/
theorem cumMixGap_adaHedge_le_of_mem_Icc {T : ℕ} {a b : ℝ} (hab : a ≤ b) {ℓ : ℕ → E → ℝ}
    (hℓ : ∀ t < T, ∀ e, ℓ t e ∈ Set.Icc a b) :
    adaHedgeCumGap ℓ T ≤
      (b - a) * (Real.sqrt (T * Real.log (Fintype.card E)) / 2 + 1) := by
  set s := b - a
  have hs : 0 ≤ s := sub_nonneg.mpr hab
  let Ψ : ℕ → ℝ := fun t ↦ (adaHedgeCumGap ℓ t - s / 2) ^ 2
  have hstep : ∀ t < T, Ψ (t + 1) - Ψ t ≤ s ^ 2 * Real.log (Fintype.card E) / 4 := by
    intro t ht
    set Δ := adaHedgeCumGap ℓ t
    set δ := adaHedgeMixGap Δ (cumExpertLoss ℓ t) (ℓ t)
    have hquad : δ * (δ - s) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (adaHedgeMixGap_nonneg Δ (cumExpertLoss ℓ t) (ℓ t))
      (sub_nonpos.mpr (adaHedgeMixGap_le_sub Δ (cumExpertLoss ℓ t) (hℓ t ht)))
    have h2 := two_mul_mul_adaHedgeMixGap_le (adaHedgeCumGap_nonneg ℓ t) (cumExpertLoss ℓ t)
      (hℓ t ht)
    have hid : Ψ (t + 1) - Ψ t = 2 * Δ * δ + δ * (δ - s) := by
      dsimp only [Ψ]; rw [adaHedgeCumGap_succ]; ring
    linarith
  have htel : Ψ T - Ψ 0 = ∑ t ∈ Finset.range T, (Ψ (t + 1) - Ψ t) :=
    (Finset.sum_range_sub Ψ T).symm
  have hsum := Finset.sum_le_sum fun t ht ↦ hstep t (Finset.mem_range.mp ht)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hΨ0 : Ψ 0 = s ^ 2 / 4 := by dsimp only [Ψ]; rw [adaHedgeCumGap_zero]; ring
  set u := (T : ℝ) * Real.log (Fintype.card E)
  have hu : 0 ≤ u := mul_nonneg (Nat.cast_nonneg T)
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos))
  set R := (s / 2) * (Real.sqrt u + 1)
  have hR_nonneg : 0 ≤ R := by positivity
  have hsq_le : (adaHedgeCumGap ℓ T - s / 2) ^ 2 ≤ R ^ 2 := by
    have hR2 : R ^ 2 = s ^ 2 / 4 + (T : ℝ) * (s ^ 2 * Real.log (Fintype.card E) / 4) +
        (s ^ 2 / 2) * Real.sqrt u := by
      dsimp only [R]; rw [mul_pow, add_sq, Real.sq_sqrt hu]; dsimp only [u]; ring
    have hextra : 0 ≤ (s ^ 2 / 2) * Real.sqrt u := by positivity
    change Ψ T ≤ R ^ 2; linarith
  have hdiff_le : adaHedgeCumGap ℓ T - s / 2 ≤ R := by
    nlinarith [sq_nonneg (adaHedgeCumGap ℓ T - s / 2 + R)]
  dsimp only [R, u, s] at hdiff_le ⊢; linarith

/-- **Cumulative mixability gap bound on $[0, 1]$**: for $[0, 1]$-valued losses over horizon $T$,
$\Delta_T \le \frac{1}{2}\sqrt{T \log |E|} + 1$. -/
theorem cumMixGap_adaHedge_le {T : ℕ} {ℓ : ℕ → E → ℝ}
    (hℓ : ∀ t < T, ∀ e, ℓ t e ∈ Set.Icc (0 : ℝ) 1) :
    adaHedgeCumGap ℓ T ≤ Real.sqrt (T * Real.log (Fintype.card E)) / 2 + 1 := by
  simpa using cumMixGap_adaHedge_le_of_mem_Icc zero_le_one hℓ

private lemma adaHedge_cumLearnerLoss_bounds (ℓ : ℕ → E → ℝ) (T : ℕ) :
    adaHedgePotential (adaHedgeCumGap ℓ T) (cumExpertLoss ℓ T) ≤
        cumLearnerLoss ℓ (adaHedgeForecaster ℓ) T ∧
      cumLearnerLoss ℓ (adaHedgeForecaster ℓ) T ≤
        adaHedgePotential (adaHedgeCumGap ℓ T) (cumExpertLoss ℓ T) + adaHedgeCumGap ℓ T := by
  let Φ : ℕ → ℝ := fun t ↦ adaHedgePotential (adaHedgeCumGap ℓ t) (cumExpertLoss ℓ t)
  have hΦ0 : Φ 0 = 0 := by
    dsimp only [Φ]
    rw [show cumExpertLoss ℓ 0 = 0 from funext (cumExpertLoss_zero ℓ), adaHedgePotential_zero_loss]
  have hstep : ∀ t : ℕ, Φ (t + 1) - Φ t ≤ ∑ e : E, (adaHedgeForecaster ℓ t e).toReal * ℓ t e ∧
      ∑ e : E, (adaHedgeForecaster ℓ t e).toReal * ℓ t e ≤
        (Φ (t + 1) - Φ t) + (adaHedgeCumGap ℓ (t + 1) - adaHedgeCumGap ℓ t) := by
    intro t
    have hm := adaHedgeMixLoss_step_eq_potential_sub ℓ t
    have hδ := adaHedgeMixGap_nonneg (adaHedgeCumGap ℓ t) (cumExpertLoss ℓ t) (ℓ t)
    have hgap : adaHedgeCumGap ℓ t ≤ adaHedgeCumGap ℓ (t + 1) := by
      rw [adaHedgeCumGap_succ]; linarith
    have hlip := adaHedgePotential_sub_le (adaHedgeCumGap_nonneg ℓ t) hgap
      (cumExpertLoss ℓ (t + 1))
    have hmono := adaHedgePotential_mono (adaHedgeCumGap_nonneg ℓ t) hgap
      (cumExpertLoss ℓ (t + 1))
    have hfore : (∑ e : E, (adaHedgeForecaster ℓ t e).toReal * ℓ t e) =
        adaHedgeMixLoss (adaHedgeCumGap ℓ t) (cumExpertLoss ℓ t) (ℓ t) +
          (adaHedgeCumGap ℓ (t + 1) - adaHedgeCumGap ℓ t) := by
      simp only [adaHedgeForecaster_def, adaHedgeDist_apply_toReal, ← adaHedgeHedgeLoss_def,
        adaHedgeCumGap_succ, adaHedgeMixGap_def]; ring
    rw [hfore, hm]; dsimp only [Φ]; constructor <;> linarith
  have hlow := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ (hstep t).1
  have hhigh := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ (hstep t).2
  rw [← cumLearnerLoss_def, Finset.sum_range_sub Φ T, hΦ0, sub_zero] at hlow
  rw [← cumLearnerLoss_def, Finset.sum_add_distrib, Finset.sum_range_sub Φ T,
    Finset.sum_range_sub (adaHedgeCumGap ℓ) T, hΦ0, adaHedgeCumGap_zero] at hhigh
  dsimp only [Φ] at hlow hhigh; exact ⟨hlow, by linarith⟩

/-- **Universal nonnegativity of AdaHedge external regret**: $0 \le R_T$ for every loss sequence
$\ell : \mathbb{N} \to E \to \mathbb{R}$ and horizon $T \in \mathbb{N}$. -/
theorem externalRegret_adaHedge_nonneg (ℓ : ℕ → E → ℝ) (T : ℕ) :
    0 ≤ externalRegret ℓ (adaHedgeForecaster ℓ) T := by
  rw [externalRegret_def]
  linarith [(adaHedge_cumLearnerLoss_bounds ℓ T).1,
    inf_le_adaHedgePotential (adaHedgeCumGap ℓ T) (cumExpertLoss ℓ T)]

/-- **Regret-to-cumulative-mixability-gap bound**: external regret of AdaHedge satisfies
$R_T \le 2 \Delta_T$ for every loss sequence $\ell$ and horizon $T$. -/
theorem externalRegret_adaHedge_le_two_mul_cumMixGap (ℓ : ℕ → E → ℝ) (T : ℕ) :
    externalRegret ℓ (adaHedgeForecaster ℓ) T ≤ 2 * adaHedgeCumGap ℓ T := by
  rw [externalRegret_def]
  linarith [(adaHedge_cumLearnerLoss_bounds ℓ T).2,
    adaHedgePotential_le_inf_add (adaHedgeCumGap_nonneg ℓ T) (cumExpertLoss ℓ T)]

/-- **Scale-free and horizon-free external regret bound on $[a, b]$**: if $a \le b$ and
$\ell_t(e) \in [a, b]$ for all $t < T$ and $e \in E$, AdaHedge achieves external regret at most
$(b - a)\bigl(\sqrt{T \log |E|} + 2\bigr)$. -/
theorem externalRegret_adaHedge_le_of_mem_Icc {T : ℕ} {a b : ℝ} (hab : a ≤ b) {ℓ : ℕ → E → ℝ}
    (hℓ : ∀ t < T, ∀ e, ℓ t e ∈ Set.Icc a b) :
    externalRegret ℓ (adaHedgeForecaster ℓ) T ≤
      (b - a) * (Real.sqrt (T * Real.log (Fintype.card E)) + 2) := by
  linarith [externalRegret_adaHedge_le_two_mul_cumMixGap ℓ T,
    cumMixGap_adaHedge_le_of_mem_Icc hab hℓ]

/-- **External regret bound for AdaHedge on $[0, 1]$**: for $[0, 1]$-valued losses over horizon $T$,
external regret of AdaHedge is at most $\sqrt{T \log |E|} + 2$. -/
theorem externalRegret_adaHedge_le {T : ℕ} {ℓ : ℕ → E → ℝ}
    (hℓ : ∀ t < T, ∀ e, ℓ t e ∈ Set.Icc (0 : ℝ) 1) :
    externalRegret ℓ (adaHedgeForecaster ℓ) T ≤
      Real.sqrt (T * Real.log (Fintype.card E)) + 2 := by
  simpa using externalRegret_adaHedge_le_of_mem_Icc zero_le_one hℓ

/-- **Worst-case $[0, 1]$ external regret bound with $\frac{4}{3} \log |E|$ slack**: for
$[0, 1]$-valued losses over horizon $T$, external regret of AdaHedge is at most
$\sqrt{T \log |E|} + \frac{4}{3} \log |E| + 2$. -/
theorem externalRegret_adaHedge_le_rooij {T : ℕ} {ℓ : ℕ → E → ℝ}
    (hℓ : ∀ t < T, ∀ e, ℓ t e ∈ Set.Icc (0 : ℝ) 1) :
    externalRegret ℓ (adaHedgeForecaster ℓ) T ≤
      Real.sqrt (T * Real.log (Fintype.card E)) + (4 / 3) * Real.log (Fintype.card E) + 2 := by
  have hlog : 0 ≤ Real.log (Fintype.card E) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  linarith [externalRegret_adaHedge_le hℓ]

/-- **Hannan consistency of AdaHedge**: for any uniformly bounded loss sequence
$\ell_t(e) \in [a, b]$, time-averaged external regret converges to $0$ as $T \to \infty$. -/
theorem tendsto_div_externalRegret_adaHedge_zero {a b : ℝ} {ℓ : ℕ → E → ℝ}
    (hℓ : ∀ t e, ℓ t e ∈ Set.Icc a b) :
    Filter.Tendsto (fun T : ℕ ↦ externalRegret ℓ (adaHedgeForecaster ℓ) T / (T : ℝ))
      Filter.atTop (nhds 0) := by
  obtain ⟨e₀⟩ := ‹Nonempty E›
  have hab : a ≤ b := (hℓ 0 e₀).1.trans (hℓ 0 e₀).2
  set L := Real.log (Fintype.card E)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hinv : Filter.Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hL0 : Filter.Tendsto (fun T : ℕ ↦ L * (T : ℝ)⁻¹) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hinv.const_mul L
  have hsqrt : Filter.Tendsto (fun T : ℕ ↦ Real.sqrt (L * (T : ℝ)⁻¹)) Filter.atTop (nhds 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hL0
  have h20 : Filter.Tendsto (fun T : ℕ ↦ 2 * (T : ℝ)⁻¹) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hinv.const_mul 2
  have hupper : Filter.Tendsto
      (fun T : ℕ ↦ (b - a) * (Real.sqrt (L * (T : ℝ)⁻¹) + 2 * (T : ℝ)⁻¹))
      Filter.atTop (nhds 0) := by
    simpa only [add_zero, mul_zero] using (hsqrt.add h20).const_mul (b - a)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Filter.Eventually.of_forall fun T ↦
      div_nonneg (externalRegret_adaHedge_nonneg ℓ T) (Nat.cast_nonneg T)
  · filter_upwards [Filter.eventually_ge_atTop 1] with T hT
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
    have hreg := div_le_div_of_nonneg_right
      (externalRegret_adaHedge_le_of_mem_Icc (T := T) hab fun t _ e ↦ hℓ t e) hT_pos.le
    have hsqrt_id : Real.sqrt ((T : ℝ) * L) / (T : ℝ) = Real.sqrt (L * (T : ℝ)⁻¹) := by
      have hsq : (Real.sqrt ((T : ℝ) * L) / (T : ℝ)) ^ 2 = (Real.sqrt (L * (T : ℝ)⁻¹)) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp [hT_pos.ne']
      nlinarith [sq_nonneg (Real.sqrt ((T : ℝ) * L) / (T : ℝ) - Real.sqrt (L * (T : ℝ)⁻¹)),
        div_nonneg (Real.sqrt_nonneg ((T : ℝ) * L)) hT_pos.le,
        Real.sqrt_nonneg (L * (T : ℝ)⁻¹)]
    have hrhs : (b - a) * (Real.sqrt ((T : ℝ) * L) + 2) / (T : ℝ) =
        (b - a) * (Real.sqrt (L * (T : ℝ)⁻¹) + 2 * (T : ℝ)⁻¹) := by
      rw [mul_div_assoc, add_div, hsqrt_id, div_eq_mul_inv]
    exact hrhs ▸ hreg

end AdaHedgeRegret

section AdaHedgeWitnesses

/-- **Concrete two-expert witness**: on `Fin 2` with constant $[0, 1]$ losses $(0, 1)$, AdaHedge
has $\Delta_1 = 1/2 > 0$ after its uniform-leader round $0$ and transitions to exponential weights
at round $1$, incurring exact two-round external regret $7/10 > 0$. -/
theorem exists_adaHedge_pos_cumGap_and_regret :
    ∃ ℓ : ℕ → Fin 2 → ℝ, (∀ t e, ℓ t e ∈ Set.Icc (0 : ℝ) 1) ∧
      adaHedgeCumGap ℓ 1 = 1 / 2 ∧
      externalRegret ℓ (adaHedgeForecaster ℓ) 2 = 7 / 10 := by
  let ℓ : ℕ → Fin 2 → ℝ := fun _ e ↦ if e = 0 then 0 else 1
  have hΔ1 : adaHedgeCumGap ℓ 1 = 1 / 2 := by
    have hL0 : cumExpertLoss ℓ 0 = 0 := funext (cumExpertLoss_zero ℓ)
    have hm0 : (adaHedgeLeaders (0 : Fin 2 → ℝ)).inf'
        (adaHedgeLeaders_nonempty _) (ℓ 0) = 0 :=
      le_antisymm ((Finset.inf'_le (ℓ 0) (by simp : (0 : Fin 2) ∈ adaHedgeLeaders 0)).trans_eq
          (by simp [ℓ]))
        (Finset.le_inf' _ _ fun e _ ↦ by fin_cases e <;> simp [ℓ])
    rw [adaHedgeCumGap_succ, adaHedgeCumGap_zero, zero_add, hL0, adaHedgeMixGap_def,
      adaHedgeHedgeLoss_def, adaHedgeMixLoss_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl le_rfl) h, hm0, sub_zero, Fin.sum_univ_two,
      adaHedgeWeight_of_nonpos_of_mem le_rfl (by simp),
      adaHedgeWeight_of_nonpos_of_mem le_rfl (by simp), adaHedgeLeaders_zero]
    simp [ℓ]
  refine ⟨ℓ, fun _ e ↦ by fin_cases e <;> simp [ℓ], hΔ1, ?_⟩
  have hexp1 : Real.exp (-(Real.log 2 / (1 / 2 : ℝ))) = 1 / 4 := by
    rw [show -(Real.log 2 / (1 / 2 : ℝ)) = -(Real.log 2 + Real.log 2) by ring,
      Real.exp_neg, Real.exp_add, Real.exp_log zero_lt_two]; norm_num
  have hw1 : adaHedgeWeight (1 / 2) (cumExpertLoss ℓ 1) 1 = 1 / 5 := by
    rw [adaHedgeWeight_of_pos (by norm_num), Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two]
    simp only [cumExpertLoss_one, ℓ, ↓reduceIte, one_ne_zero, mul_zero, mul_one, Real.exp_zero]
    rw [hexp1]; norm_num
  have hmin2 : (Finset.univ : Finset (Fin 2)).inf' Finset.univ_nonempty (cumExpertLoss ℓ 2) = 0 :=
    le_antisymm ((Finset.inf'_le (cumExpertLoss ℓ 2) (Finset.mem_univ (0 : Fin 2))).trans_eq
        (by simp [cumExpertLoss_succ, ℓ]))
      (Finset.le_inf' _ _ fun e _ ↦ by fin_cases e <;> simp [cumExpertLoss_succ, ℓ])
  rw [externalRegret_def, hmin2, sub_zero, cumLearnerLoss_succ, cumLearnerLoss_succ,
    cumLearnerLoss_zero, zero_add, adaHedgeForecaster_zero, adaHedgeForecaster_def, hΔ1]
  simp only [Fin.sum_univ_two, toReal_uniformPMF_apply, Fintype.card_fin, Nat.cast_ofNat,
    adaHedgeDist_apply_toReal, ℓ, ↓reduceIte, one_ne_zero, mul_zero, mul_one, zero_add, hw1]
  norm_num

/-- **Sharpness of loss boundedness**: when boundedness in $[a, b]$ is dropped, for every real
threshold $B$ there exists a nonnegative loss sequence on `Fin 2` whose AdaHedge external regret
at horizon $1$ strictly exceeds $B$. -/
theorem exists_adaHedge_externalRegret_gt (B : ℝ) :
    ∃ ℓ : ℕ → Fin 2 → ℝ, (∀ t e, 0 ≤ ℓ t e) ∧
      B < externalRegret ℓ (adaHedgeForecaster ℓ) 1 := by
  let M : ℝ := max B 0 + 1
  have hM : 0 < M := by positivity
  let ℓ : ℕ → Fin 2 → ℝ := fun _ e ↦ if e = 0 then 0 else 2 * M
  refine ⟨ℓ, fun _ e ↦ by fin_cases e <;> simp [ℓ, hM.le], ?_⟩
  have hmin1 : (Finset.univ : Finset (Fin 2)).inf' Finset.univ_nonempty (cumExpertLoss ℓ 1) = 0 :=
    le_antisymm ((Finset.inf'_le (cumExpertLoss ℓ 1) (Finset.mem_univ (0 : Fin 2))).trans_eq
        (by simp [ℓ]))
      (Finset.le_inf' _ _ fun e _ ↦ by fin_cases e <;> simp [ℓ, hM.le])
  rw [externalRegret_def, hmin1, sub_zero, cumLearnerLoss_succ, cumLearnerLoss_zero, zero_add,
    adaHedgeForecaster_zero]
  simp only [Fin.sum_univ_two, toReal_uniformPMF_apply, Fintype.card_fin, Nat.cast_ofNat, ℓ,
    ↓reduceIte, one_ne_zero, mul_zero, zero_add]
  have hlt : B < M := lt_of_le_of_lt (le_max_left B 0) (lt_add_one _)
  linarith

end AdaHedgeWitnesses

end ProbabilityTheory
