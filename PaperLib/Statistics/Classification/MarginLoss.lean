/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PaperLib.Optimization.SupportVectorMachine.Basic

/-!
# Binary Classification Margin Losses and Fisher Consistency

Given a margin loss $V \colon \mathbb{R} \to \mathbb{R}$ scoring real-valued classifier predictions
$u \in \mathbb{R}$ via $V(y u)$ on binary labels $y \in \{-1, +1\}$, this module develops the
pointwise binary conditional risk $C_V(p, u) = p V(u) + (1 - p) V(-u)$ at positive-class
posterior probability $p \in [0, 1]$, the binary Fisher consistency criterion
`PaperLib.Statistics.IsFisherConsistent` (classification calibration via the
Bartlett--Jordan--McAuliffe infimum-gap condition), upper-truncated margin losses, and canonical
margin losses (hinge loss, $\psi$-loss, exponential loss, and logistic loss) together with their
Lipschitz regularity, Bayes conditional risk minima, margin saturation, and Fisher consistency, as
well as non-consistency counterexamples for constant, linear, and inverted sigmoid losses. All
results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Statistics.binaryConditionalRisk`: pointwise binary conditional risk
  $C_V(p, u) = p V(u) + (1 - p) V(-u)$.
* `PaperLib.Statistics.IsFisherConsistent`: binary Fisher consistency (classification calibration)
  requiring a strict conditional-risk gap over wrong-sign margins for every
  $p \in [0, 1] \setminus \{1 / 2\}$.
* `PaperLib.Statistics.truncMarginLoss`: upper-truncated margin loss $\min(V(u), B)$.
* `PaperLib.Statistics.psiLoss`: truncated hinge ($\psi$) loss $\min(1, \max(0, 1 - u))$ of Shen,
  Tseng, Zhang, and Wong (2003).

## Main results

* `PaperLib.Statistics.binaryConditionalRisk_symm`,
  `PaperLib.Statistics.isFisherConsistent_of_gt_half`,
  `PaperLib.Statistics.IsFisherConsistent.pos_of_gt_half`,
  `PaperLib.Statistics.IsFisherConsistent.neg_of_lt_half`,
  `PaperLib.Statistics.isFisherConsistent_iff_sInf_lt`: label-flip symmetry
  $(p, u) \mapsto (1 - p, -u)$, reduction to $p \in (1 / 2, 1]$, global-minimizer sign consequences,
  and equivalence with the `sInf` gap condition when bounded below.
* `PaperLib.Statistics.lipschitzWith_truncMarginLoss`,
  `PaperLib.Statistics.continuous_truncMarginLoss`: preservation of Lipschitz constants and
  continuity under upper truncation.
* `PaperLib.Statistics.binaryConditionalRisk_hingeLoss_opt`,
  `PaperLib.Statistics.two_mul_min_le_binaryConditionalRisk_hingeLoss`,
  `PaperLib.Statistics.isFisherConsistent_hingeLoss`: exact Bayes conditional risk
  $2 \min(p, 1 - p)$ and Fisher consistency of `Optimization.hingeLoss`.
* `PaperLib.Statistics.lipschitzWith_one_psiLoss`, `PaperLib.Statistics.continuous_psiLoss`,
  `PaperLib.Statistics.binaryConditionalRisk_psiLoss_eq_min_of_one_le`,
  `PaperLib.Statistics.binaryConditionalRisk_psiLoss_eq_min_of_le_neg_one`,
  `PaperLib.Statistics.min_le_binaryConditionalRisk_psiLoss`,
  `PaperLib.Statistics.isFisherConsistent_psiLoss`: $1$-Lipschitz regularity, exact Bayes
  conditional risk $\min(p, 1 - p)$ with margin saturation on $[1, \infty)$ and $(-\infty, -1]$,
  and Fisher consistency of `PaperLib.Statistics.psiLoss`.
* `PaperLib.Statistics.isFisherConsistent_exp`,
  `PaperLib.Statistics.isFisherConsistent_logistic`: Fisher consistency of the exponential and
  logistic losses across all $p \in [0, 1] \setminus \{1 / 2\}$, including $p \in \{0, 1\}$.
* `PaperLib.Statistics.not_isFisherConsistent_const`,
  `PaperLib.Statistics.not_isFisherConsistent_id`,
  `PaperLib.Statistics.not_isFisherConsistent_sigmoid`,
  `PaperLib.Statistics.hingeLoss_and_psiLoss_neg_one`: non-consistency of constant, linear, and
  inverted sigmoid losses, and explicit evaluations separating unbounded hinge loss from bounded
  $\psi$-loss.

## References

* P. L. Bartlett, M. I. Jordan, and J. D. McAuliffe, *Convexity, Classification, and Risk Bounds*,
  Journal of the American Statistical Association 101(473) (2006), 138--156,
  doi:10.1198/016214505000000907.
* X. Shen, G. C. Tseng, X. Zhang, and W. H. Wong, *On $\psi$-Learning*,
  Journal of the American Statistical Association 98(463) (2003), 724--734,
  doi:10.1198/016214503000000639.
* T. Zhang, *Statistical Behavior and Consistency of Classification Methods Based on Convex Risk
  Minimization*, The Annals of Statistics 32(1) (2004), 56--85,
  doi:10.1214/aos/1079120130.
* Ben Dai, Xiaotong Shen, Wei Pan, *Two-level monotonic multistage recommender systems*,
  arXiv:2110.06116 (2021) (source licensed under CC BY 4.0).

## Tags

binary classification, margin loss, conditional risk, Fisher consistency, hinge loss, psi loss
-/

public section

namespace PaperLib.Statistics

/-! ### Binary Conditional Risk and Fisher Consistency -/

/-- Pointwise binary conditional risk $p V(u) + (1 - p) V(-u)$ of a margin loss $V$ at
positive-class posterior probability $p$ and real-valued score $u$. -/
def binaryConditionalRisk (V : ℝ → ℝ) (p u : ℝ) : ℝ :=
  p * V u + (1 - p) * V (-u)

/-- Definitional unfolding of `binaryConditionalRisk`. -/
lemma binaryConditionalRisk_def (V : ℝ → ℝ) (p u : ℝ) :
    binaryConditionalRisk V p u = p * V u + (1 - p) * V (-u) := by rfl

/-- At positive-class probability $p = 0$, the binary conditional risk reduces to $V(-u)$. -/
@[simp]
lemma binaryConditionalRisk_zero_prob (V : ℝ → ℝ) (u : ℝ) :
    binaryConditionalRisk V 0 u = V (-u) := by
  rw [binaryConditionalRisk_def]
  ring

/-- At positive-class probability $p = 1$, the binary conditional risk reduces to $V(u)$. -/
@[simp]
lemma binaryConditionalRisk_one_prob (V : ℝ → ℝ) (u : ℝ) :
    binaryConditionalRisk V 1 u = V u := by
  rw [binaryConditionalRisk_def]
  ring

/-- Label-flip symmetry $C_V(1 - p, -u) = C_V(p, u)$ of binary conditional risk. -/
lemma binaryConditionalRisk_symm (V : ℝ → ℝ) (p u : ℝ) :
    binaryConditionalRisk V (1 - p) (-u) = binaryConditionalRisk V p u := by
  rw [binaryConditionalRisk_def, binaryConditionalRisk_def, neg_neg]
  ring

/-- Nonnegativity of binary conditional risk for $p \in [0, 1]$ and a nonnegative loss $V$. -/
lemma binaryConditionalRisk_nonneg {V : ℝ → ℝ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hV : ∀ x, 0 ≤ V x) (u : ℝ) : 0 ≤ binaryConditionalRisk V p u := by
  rw [binaryConditionalRisk_def]
  exact add_nonneg (mul_nonneg hp₀ (hV u)) (mul_nonneg (sub_nonneg.mpr hp₁) (hV (-u)))

/-- Generic Bayes-risk lower bound: if $V \ge 0$ and $c \le V(u) + V(-u)$, then
$c \min(p, 1 - p) \le C_V(p, u)$ for every $p \in [0, 1]$. -/
private lemma mul_min_le_binaryConditionalRisk {V : ℝ → ℝ} {c p u : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hV : ∀ x, 0 ≤ V x) (hsum : c ≤ V u + V (-u)) :
    c * min p (1 - p) ≤ binaryConditionalRisk V p u := by
  rw [binaryConditionalRisk_def]
  have hq₀ : 0 ≤ min p (1 - p) := le_min hp.1 (sub_nonneg.mpr hp.2)
  have h₁ := mul_nonneg (sub_nonneg.mpr (min_le_left p (1 - p))) (hV u)
  have h₂ := mul_nonneg (sub_nonneg.mpr (min_le_right p (1 - p))) (hV (-u))
  have h₃ := mul_nonneg hq₀ (sub_nonneg.mpr hsum)
  linarith

/-- A margin loss $V \colon \mathbb{R} \to \mathbb{R}$ is Fisher-consistent
(classification-calibrated in the sense of Bartlett, Jordan, and McAuliffe, 2006) if:
- for every $p \in (1 / 2, 1]$, there exist $u_1 \in \mathbb{R}$ and $\delta > 0$ such that
  $C_V(p, u_1) + \delta \le C_V(p, u)$ for all $u \le 0$; and
- for every $p \in [0, 1 / 2)$, there exist $u_1 \in \mathbb{R}$ and $\delta > 0$ such that
  $C_V(p, u_1) + \delta \le C_V(p, u)$ for all $0 \le u$. -/
def IsFisherConsistent (V : ℝ → ℝ) : Prop :=
  (∀ p ∈ Set.Ioc (1 / 2 : ℝ) 1, ∃ u₁ : ℝ, ∃ δ > 0,
    ∀ u ≤ 0, binaryConditionalRisk V p u₁ + δ ≤ binaryConditionalRisk V p u) ∧
  (∀ p ∈ Set.Ico (0 : ℝ) (1 / 2), ∃ u₁ : ℝ, ∃ δ > 0,
    ∀ u : ℝ, 0 ≤ u → binaryConditionalRisk V p u₁ + δ ≤ binaryConditionalRisk V p u)

/-- Characterization of `IsFisherConsistent` via positive-half and negative-half infimum-gap
conditions. -/
lemma isFisherConsistent_iff {V : ℝ → ℝ} :
    IsFisherConsistent V ↔
      (∀ p ∈ Set.Ioc (1 / 2 : ℝ) 1, ∃ u₁ : ℝ, ∃ δ > 0,
        ∀ u ≤ 0, binaryConditionalRisk V p u₁ + δ ≤ binaryConditionalRisk V p u) ∧
      (∀ p ∈ Set.Ico (0 : ℝ) (1 / 2), ∃ u₁ : ℝ, ∃ δ > 0,
        ∀ u : ℝ, 0 ≤ u → binaryConditionalRisk V p u₁ + δ ≤ binaryConditionalRisk V p u) := Iff.rfl

/-- For a Fisher-consistent margin loss $V$ and $p \in (1 / 2, 1]$, any global minimizer of
$C_V(p, \cdot)$ is strictly positive. -/
theorem IsFisherConsistent.pos_of_gt_half {V : ℝ → ℝ} (hV : IsFisherConsistent V) {p u₀ : ℝ}
    (hp : p ∈ Set.Ioc (1 / 2 : ℝ) 1)
    (hmin : ∀ u : ℝ, binaryConditionalRisk V p u₀ ≤ binaryConditionalRisk V p u) : 0 < u₀ := by
  obtain ⟨u₁, δ, hδ, hgap⟩ := hV.1 p hp
  by_contra! hu₀
  have h1 := hgap u₀ hu₀
  have h2 := hmin u₁
  linarith

/-- For a Fisher-consistent margin loss $V$ and $p \in [0, 1 / 2)$, any global minimizer of
$C_V(p, \cdot)$ is strictly negative. -/
theorem IsFisherConsistent.neg_of_lt_half {V : ℝ → ℝ} (hV : IsFisherConsistent V) {p u₀ : ℝ}
    (hp : p ∈ Set.Ico (0 : ℝ) (1 / 2))
    (hmin : ∀ u : ℝ, binaryConditionalRisk V p u₀ ≤ binaryConditionalRisk V p u) : u₀ < 0 := by
  obtain ⟨u₁, δ, hδ, hgap⟩ := hV.2 p hp
  by_contra! hu₀
  have h1 := hgap u₀ hu₀
  have h2 := hmin u₁
  linarith

/-- By $(p, u) \mapsto (1 - p, -u)$ symmetry of `binaryConditionalRisk`, verifying the infimum-gap
criterion for $p \in (1 / 2, 1]$ suffices to establish `IsFisherConsistent V`. -/
theorem isFisherConsistent_of_gt_half {V : ℝ → ℝ}
    (hpos : ∀ p ∈ Set.Ioc (1 / 2 : ℝ) 1, ∃ u₁ : ℝ, ∃ δ > 0,
      ∀ u ≤ 0, binaryConditionalRisk V p u₁ + δ ≤ binaryConditionalRisk V p u) :
    IsFisherConsistent V := by
  refine ⟨hpos, fun p hp ↦ ?_⟩
  have hp' : 1 - p ∈ Set.Ioc (1 / 2 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  obtain ⟨u₁, δ, hδ, hgap⟩ := hpos (1 - p) hp'
  refine ⟨-u₁, δ, hδ, fun u hu ↦ ?_⟩
  have hsym₁ : binaryConditionalRisk V (1 - p) u₁ = binaryConditionalRisk V p (-u₁) := by
    simpa only [neg_neg] using binaryConditionalRisk_symm V p (-u₁)
  have hsym₂ : binaryConditionalRisk V (1 - p) (-u) = binaryConditionalRisk V p u :=
    binaryConditionalRisk_symm V p u
  linarith [hgap (-u) (neg_nonpos.mpr hu)]

/-- When $C_V(p, \cdot)$ is bounded below for $p \in (1 / 2, 1]$, Fisher consistency yields a strict
`sInf` gap $\inf_{u \in \mathbb{R}} C_V(p, u) < \inf_{u \le 0} C_V(p, u)$. -/
theorem IsFisherConsistent.sInf_lt_sInf_nonpos {V : ℝ → ℝ} (hV : IsFisherConsistent V)
    {p : ℝ} (hp : p ∈ Set.Ioc (1 / 2 : ℝ) 1)
    (hbdd : BddBelow (Set.range (binaryConditionalRisk V p))) :
    sInf (Set.range (binaryConditionalRisk V p)) <
      sInf (binaryConditionalRisk V p '' Set.Iic 0) := by
  obtain ⟨u₁, δ, hδ, hgap⟩ := hV.1 p hp
  have hle_inf : sInf (Set.range (binaryConditionalRisk V p)) ≤ binaryConditionalRisk V p u₁ :=
    csInf_le hbdd ⟨u₁, rfl⟩
  have hne : (binaryConditionalRisk V p '' Set.Iic 0).Nonempty :=
    ⟨binaryConditionalRisk V p 0, 0, Set.mem_Iic.mpr le_rfl, rfl⟩
  have hinf_ge : binaryConditionalRisk V p u₁ + δ ≤ sInf (binaryConditionalRisk V p '' Set.Iic 0) :=
    le_csInf hne (fun _ ⟨u, hu, hy⟩ ↦ hy ▸ hgap u hu)
  linarith

/-- When $C_V(p, \cdot)$ is bounded below for $p \in [0, 1 / 2)$, Fisher consistency yields a strict
`sInf` gap $\inf_{u \in \mathbb{R}} C_V(p, u) < \inf_{u \ge 0} C_V(p, u)$. -/
theorem IsFisherConsistent.sInf_lt_sInf_nonneg {V : ℝ → ℝ} (hV : IsFisherConsistent V)
    {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) (1 / 2))
    (hbdd : BddBelow (Set.range (binaryConditionalRisk V p))) :
    sInf (Set.range (binaryConditionalRisk V p)) <
      sInf (binaryConditionalRisk V p '' Set.Ici 0) := by
  obtain ⟨u₁, δ, hδ, hgap⟩ := hV.2 p hp
  have hle_inf : sInf (Set.range (binaryConditionalRisk V p)) ≤ binaryConditionalRisk V p u₁ :=
    csInf_le hbdd ⟨u₁, rfl⟩
  have hne : (binaryConditionalRisk V p '' Set.Ici 0).Nonempty :=
    ⟨binaryConditionalRisk V p 0, 0, Set.mem_Ici.mpr le_rfl, rfl⟩
  have hinf_ge : binaryConditionalRisk V p u₁ + δ ≤ sInf (binaryConditionalRisk V p '' Set.Ici 0) :=
    le_csInf hne (fun _ ⟨u, hu, hy⟩ ↦ hy ▸ hgap u hu)
  linarith

/-- Under lower boundedness of $C_V(p, \cdot)$ on $p \in [0, 1]$, `IsFisherConsistent V` is
equivalent to the Bartlett--Jordan--McAuliffe strict `sInf`-gap characterization. -/
theorem isFisherConsistent_iff_sInf_lt {V : ℝ → ℝ}
    (hbdd : ∀ p ∈ Set.Icc (0 : ℝ) 1, BddBelow (Set.range (binaryConditionalRisk V p))) :
    IsFisherConsistent V ↔
      (∀ p ∈ Set.Ioc (1 / 2 : ℝ) 1,
        sInf (Set.range (binaryConditionalRisk V p)) <
          sInf (binaryConditionalRisk V p '' Set.Iic 0)) ∧
      (∀ p ∈ Set.Ico (0 : ℝ) (1 / 2),
        sInf (Set.range (binaryConditionalRisk V p)) <
          sInf (binaryConditionalRisk V p '' Set.Ici 0)) := by
  refine ⟨fun hV ↦ ⟨fun p hp ↦ hV.sInf_lt_sInf_nonpos hp (hbdd p ⟨by linarith [hp.1], hp.2⟩),
    fun p hp ↦ hV.sInf_lt_sInf_nonneg hp (hbdd p ⟨hp.1, by linarith [hp.2]⟩)⟩, ?_⟩
  rintro ⟨hpos, hneg⟩
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hlt := hpos p hp
    set I := sInf (Set.range (binaryConditionalRisk V p))
    set J := sInf (binaryConditionalRisk V p '' Set.Iic 0)
    have hδ : 0 < (J - I) / 2 := by linarith
    obtain ⟨y, ⟨u₁, rfl⟩, hy⟩ :=
      exists_lt_of_csInf_lt (Set.range_nonempty _) (by linarith : I < I + (J - I) / 2)
    have hbdd_sub : BddBelow (binaryConditionalRisk V p '' Set.Iic 0) :=
      (hbdd p ⟨by linarith [hp.1], hp.2⟩).mono (Set.image_subset_range _ _)
    refine ⟨u₁, (J - I) / 2, hδ, fun u hu ↦ ?_⟩
    have hJ : J ≤ binaryConditionalRisk V p u :=
      csInf_le hbdd_sub ⟨u, Set.mem_Iic.mpr hu, rfl⟩
    linarith
  · have hlt := hneg p hp
    set I := sInf (Set.range (binaryConditionalRisk V p))
    set J := sInf (binaryConditionalRisk V p '' Set.Ici 0)
    have hδ : 0 < (J - I) / 2 := by linarith
    obtain ⟨y, ⟨u₁, rfl⟩, hy⟩ :=
      exists_lt_of_csInf_lt (Set.range_nonempty _) (by linarith : I < I + (J - I) / 2)
    have hbdd_sub : BddBelow (binaryConditionalRisk V p '' Set.Ici 0) :=
      (hbdd p ⟨hp.1, by linarith [hp.2]⟩).mono (Set.image_subset_range _ _)
    refine ⟨u₁, (J - I) / 2, hδ, fun u hu ↦ ?_⟩
    have hJ : J ≤ binaryConditionalRisk V p u :=
      csInf_le hbdd_sub ⟨u, Set.mem_Ici.mpr hu, rfl⟩
    linarith

/-! ### Truncated Margin Loss -/

/-- Upper-truncated margin loss $\min(V(u), B)$ capping a margin loss $V$ at threshold $B$. -/
def truncMarginLoss (V : ℝ → ℝ) (B u : ℝ) : ℝ :=
  min (V u) B

/-- Definitional unfolding of `truncMarginLoss`. -/
lemma truncMarginLoss_def (V : ℝ → ℝ) (B u : ℝ) :
    truncMarginLoss V B u = min (V u) B := by rfl

/-- Upper truncation does not exceed the underlying margin loss $V$. -/
lemma truncMarginLoss_le_self (V : ℝ → ℝ) (B u : ℝ) : truncMarginLoss V B u ≤ V u :=
  min_le_left (V u) B

/-- Upper truncation is bounded above by the threshold $B$. -/
lemma truncMarginLoss_le_bound (V : ℝ → ℝ) (B u : ℝ) : truncMarginLoss V B u ≤ B :=
  min_le_right (V u) B

/-- Nonnegativity of `truncMarginLoss` for a nonnegative threshold $B$ and nonnegative loss $V$. -/
lemma truncMarginLoss_nonneg {V : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hV : ∀ u, 0 ≤ V u) (u : ℝ) :
    0 ≤ truncMarginLoss V B u :=
  le_min (hV u) hB

/-- Where $V(u) \le B$, upper truncation leaves $V(u)$ unchanged. -/
lemma truncMarginLoss_eq_self {V : ℝ → ℝ} {B u : ℝ} (h : V u ≤ B) :
    truncMarginLoss V B u = V u :=
  min_eq_left h

/-- Upper truncation at $B$ preserves any Lipschitz constant $K$ of $V$. -/
theorem lipschitzWith_truncMarginLoss {V : ℝ → ℝ} {K : NNReal} (hV : LipschitzWith K V) (B : ℝ) :
    LipschitzWith K (truncMarginLoss V B) :=
  hV.min_const B

/-- Upper truncation at $B$ preserves continuity of $V$. -/
@[fun_prop]
theorem continuous_truncMarginLoss {V : ℝ → ℝ} (hV : Continuous V) (B : ℝ) :
    Continuous (truncMarginLoss V B) :=
  hV.min continuous_const

/-! ### Hinge Loss Fisher Consistency -/

private lemma two_le_hingeLoss_add_neg (u : ℝ) :
    2 ≤ Optimization.hingeLoss u + Optimization.hingeLoss (-u) := by
  have h₁ : 1 - u ≤ Optimization.hingeLoss u := Optimization.sub_le_hingeLoss u
  have h₂ : 1 - -u ≤ Optimization.hingeLoss (-u) := Optimization.sub_le_hingeLoss (-u)
  linarith

/-- Evaluating `binaryConditionalRisk Optimization.hingeLoss p` at the sign-Bayes margin $1$ (if
$p > 1 / 2$) or $-1$ (if $p \le 1 / 2$) yields $2 \min(p, 1 - p)$. -/
theorem binaryConditionalRisk_hingeLoss_opt (p : ℝ) :
    binaryConditionalRisk Optimization.hingeLoss p (if 1 / 2 < p then 1 else -1) =
      2 * min p (1 - p) := by
  split_ifs with hp'
  · rw [binaryConditionalRisk_def, Optimization.hingeLoss_of_one_le le_rfl,
      Optimization.hingeLoss_of_le_one (by norm_num : (-1 : ℝ) ≤ 1), min_eq_right (by linarith)]
    ring
  · rw [binaryConditionalRisk_def, Optimization.hingeLoss_of_le_one (by norm_num : (-1 : ℝ) ≤ 1),
      neg_neg, Optimization.hingeLoss_of_one_le le_rfl, min_eq_left (by linarith)]
    ring

/-- For $p \in [0, 1]$ and every margin $u \in \mathbb{R}$, the hinge conditional risk satisfies
$2 \min(p, 1 - p) \le C_{\mathrm{hinge}}(p, u)$. -/
theorem two_mul_min_le_binaryConditionalRisk_hingeLoss {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (u : ℝ) : 2 * min p (1 - p) ≤ binaryConditionalRisk Optimization.hingeLoss p u :=
  mul_min_le_binaryConditionalRisk hp Optimization.hingeLoss_nonneg (two_le_hingeLoss_add_neg u)

/-- The canonical hinge loss `Optimization.hingeLoss` is Fisher-consistent for binary
classification. -/
theorem isFisherConsistent_hingeLoss : IsFisherConsistent Optimization.hingeLoss := by
  refine isFisherConsistent_of_gt_half fun p hp ↦ ⟨1, 2 * p - 1, by linarith [hp.1], fun u hu ↦ ?_⟩
  have h1 : binaryConditionalRisk Optimization.hingeLoss p 1 = 2 * (1 - p) := by
    rw [binaryConditionalRisk_def, Optimization.hingeLoss_of_one_le le_rfl,
      Optimization.hingeLoss_of_le_one (by norm_num : (-1 : ℝ) ≤ 1)]
    ring
  have hu' : Optimization.hingeLoss u = 1 - u := Optimization.hingeLoss_of_le_one (by linarith)
  have hpos : 0 ≤ (2 * p - 1) * (Optimization.hingeLoss u - 1) :=
    mul_nonneg (by linarith [hp.1]) (by linarith)
  have hnn : 0 ≤ (1 - p) * (Optimization.hingeLoss u + Optimization.hingeLoss (-u) - 2) :=
    mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr (two_le_hingeLoss_add_neg u))
  rw [h1, binaryConditionalRisk_def]
  linarith

/-! ### Truncated Hinge ($\psi$) Loss -/

/-- The $\psi$-loss $\min(1, \max(0, 1 - u))$ (Shen, Tseng, Zhang, and Wong, 2003), which caps
the hinge loss at $1$ for negative margins. -/
def psiLoss (u : ℝ) : ℝ :=
  min 1 (max 0 (1 - u))

/-- Definitional unfolding of `psiLoss`. -/
lemma psiLoss_def (u : ℝ) : psiLoss u = min 1 (max 0 (1 - u)) := by rfl

/-- Nonnegativity of `psiLoss`. -/
lemma psiLoss_nonneg (u : ℝ) : 0 ≤ psiLoss u :=
  le_min zero_le_one (le_max_left 0 (1 - u))

/-- Unit upper bound for `psiLoss`. -/
lemma psiLoss_le_one (u : ℝ) : psiLoss u ≤ 1 :=
  min_le_left 1 (max 0 (1 - u))

/-- For margins $u \ge 1$, the $\psi$-loss vanishes. -/
@[simp]
lemma psiLoss_of_one_le {u : ℝ} (hu : 1 ≤ u) : psiLoss u = 0 := by
  rw [psiLoss_def, max_eq_left (sub_nonpos.mpr hu), min_eq_right zero_le_one]

/-- For nonpositive margins $u \le 0$, the $\psi$-loss saturates at $1$. -/
@[simp]
lemma psiLoss_of_nonpos {u : ℝ} (hu : u ≤ 0) : psiLoss u = 1 := by
  rw [psiLoss_def, max_eq_right (by linarith), min_eq_left (by linarith)]

/-- On the transition interval $u \in [0, 1]$, the $\psi$-loss equals $1 - u$. -/
lemma psiLoss_of_mem_Icc {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) : psiLoss u = 1 - u := by
  rw [psiLoss_def, max_eq_right (sub_nonneg.mpr hu₁), min_eq_right (by linarith)]

/-- The $\psi$-loss coincides with the hinge loss truncated above at $1$. -/
lemma psiLoss_eq_truncMarginLoss_hingeLoss (u : ℝ) :
    psiLoss u = truncMarginLoss Optimization.hingeLoss 1 u := by
  rw [psiLoss_def, truncMarginLoss_def, Optimization.hingeLoss_def, min_comm]

private lemma one_le_psiLoss_add_neg (u : ℝ) : 1 ≤ psiLoss u + psiLoss (-u) := by
  rcases le_total u 0 with hu | hu
  · linarith [psiLoss_of_nonpos hu, psiLoss_nonneg (-u)]
  · linarith [psiLoss_of_nonpos (neg_nonpos.mpr hu), psiLoss_nonneg u]

/-- The $\psi$-loss $u \mapsto \min(1, \max(0, 1 - u))$ is $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_one_psiLoss : LipschitzWith 1 psiLoss := by
  have heq : psiLoss = truncMarginLoss Optimization.hingeLoss 1 :=
    funext psiLoss_eq_truncMarginLoss_hingeLoss
  rw [heq]
  exact lipschitzWith_truncMarginLoss Optimization.lipschitzWith_hingeLoss 1

/-- The $\psi$-loss is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_psiLoss : Continuous psiLoss :=
  lipschitzWith_one_psiLoss.continuous

/-- Margin saturation at positive margins: for every $u \ge 1$, $C_\psi(p, u) = 1 - p$. -/
theorem binaryConditionalRisk_psiLoss_of_one_le (p : ℝ) {u : ℝ} (hu : 1 ≤ u) :
    binaryConditionalRisk psiLoss p u = 1 - p := by
  rw [binaryConditionalRisk_def, psiLoss_of_one_le hu, psiLoss_of_nonpos (by linarith)]
  ring

/-- Margin saturation at negative margins: for every $u \le -1$, $C_\psi(p, u) = p$. -/
theorem binaryConditionalRisk_psiLoss_of_le_neg_one (p : ℝ) {u : ℝ} (hu : u ≤ -1) :
    binaryConditionalRisk psiLoss p u = p := by
  rw [binaryConditionalRisk_def, psiLoss_of_nonpos (by linarith), psiLoss_of_one_le (by linarith)]
  ring

/-- When $p \ge 1 / 2$, every saturated positive margin $u \ge 1$ attains the Bayes risk
$\min(p, 1 - p)$ under `psiLoss`. -/
theorem binaryConditionalRisk_psiLoss_eq_min_of_one_le {p u : ℝ} (hp : 1 / 2 ≤ p) (hu : 1 ≤ u) :
    binaryConditionalRisk psiLoss p u = min p (1 - p) := by
  rw [binaryConditionalRisk_psiLoss_of_one_le p hu, min_eq_right (by linarith)]

/-- When $p \le 1 / 2$, every saturated negative margin $u \le -1$ attains the Bayes risk
$\min(p, 1 - p)$ under `psiLoss`. -/
theorem binaryConditionalRisk_psiLoss_eq_min_of_le_neg_one {p u : ℝ} (hp : p ≤ 1 / 2)
    (hu : u ≤ -1) : binaryConditionalRisk psiLoss p u = min p (1 - p) := by
  rw [binaryConditionalRisk_psiLoss_of_le_neg_one p hu, min_eq_left (by linarith)]

/-- For $p \in [0, 1]$ and every margin $u \in \mathbb{R}$, the $\psi$-loss conditional risk
satisfies $\min(p, 1 - p) \le C_\psi(p, u)$. -/
theorem min_le_binaryConditionalRisk_psiLoss {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) :
    min p (1 - p) ≤ binaryConditionalRisk psiLoss p u := by
  simpa only [one_mul] using
    mul_min_le_binaryConditionalRisk hp psiLoss_nonneg (one_le_psiLoss_add_neg u)

/-- The $\psi$-loss is Fisher-consistent for binary classification. -/
theorem isFisherConsistent_psiLoss : IsFisherConsistent psiLoss := by
  refine isFisherConsistent_of_gt_half fun p hp ↦ ⟨1, 2 * p - 1, by linarith [hp.1], fun u hu ↦ ?_⟩
  rw [binaryConditionalRisk_psiLoss_of_one_le p le_rfl, binaryConditionalRisk_def,
    psiLoss_of_nonpos hu]
  have hnn : 0 ≤ (1 - p) * psiLoss (-u) :=
    mul_nonneg (sub_nonneg.mpr hp.2) (psiLoss_nonneg (-u))
  linarith

/-! ### Exponential and Logistic Margin Losses -/

/-- The exponential margin loss $u \mapsto e^{-u}$ is Fisher-consistent across all
$p \in [0, 1] \setminus \{1 / 2\}$, including the boundary $p \in \{0, 1\}$ where the
conditional risk has no finite minimizer. -/
theorem isFisherConsistent_exp : IsFisherConsistent (fun u : ℝ ↦ Real.exp (-u)) := by
  refine isFisherConsistent_of_gt_half fun p hp ↦ ?_
  have hnonpos : ∀ u ≤ 0, (1 : ℝ) ≤ binaryConditionalRisk (fun v ↦ Real.exp (-v)) p u := by
    intro u hu
    rw [binaryConditionalRisk_def, neg_neg]
    have h₁ : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    have h₂ : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hp₀ : 0 ≤ p := by linarith [hp.1]
    have hp₁ : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
    have hlin : (1 : ℝ) ≤ p * (1 - u) + (1 - p) * (1 + u) := by
      have hprod : 0 ≤ (2 * p - 1) * (-u) := mul_nonneg (by linarith [hp.1]) (neg_nonneg.mpr hu)
      linarith
    nlinarith
  rcases eq_or_lt_of_le hp.2 with rfl | hp_lt
  · refine ⟨1, 1 - Real.exp (-1), sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)),
      fun u hu ↦ ?_⟩
    have h1 : binaryConditionalRisk (fun v ↦ Real.exp (-v)) 1 1 = Real.exp (-1) := by
      rw [binaryConditionalRisk_one_prob]
    linarith [hnonpos u hu]
  · set u₁ : ℝ := Real.log (p / (1 - p)) / 2
    set r : ℝ := Real.exp u₁
    have hp₀ : 0 < p := by linarith [hp.1]
    have h1p : 0 < 1 - p := sub_pos.mpr hp_lt
    have hr_pos : 0 < r := Real.exp_pos u₁
    have hr_sq : r ^ 2 = p / (1 - p) := by
      rw [sq, ← Real.exp_add]
      have htwo : u₁ + u₁ = Real.log (p / (1 - p)) := by simp [u₁]
      rw [htwo, Real.exp_log (div_pos hp₀ h1p)]
    have hrisk : binaryConditionalRisk (fun v ↦ Real.exp (-v)) p u₁ = 2 * (1 - p) * r := by
      rw [binaryConditionalRisk_def, neg_neg, Real.exp_neg]
      change p * r⁻¹ + (1 - p) * r = 2 * (1 - p) * r
      have hbal : p * r⁻¹ = (1 - p) * r := by
        field_simp [hr_pos.ne']
        nlinarith [hr_sq, mul_div_cancel₀ p h1p.ne']
      linarith
    have hrisk_nn : 0 ≤ binaryConditionalRisk (fun v ↦ Real.exp (-v)) p u₁ := by
      rw [hrisk]
      positivity
    have hrisk_sq : binaryConditionalRisk (fun v ↦ Real.exp (-v)) p u₁ ^ 2 < 1 := by
      rw [hrisk]
      have hcalc : (2 * (1 - p) * r) ^ 2 = 4 * p * (1 - p) := by
        calc
          (2 * (1 - p) * r) ^ 2 = 4 * (1 - p) ^ 2 * r ^ 2 := by ring
          _ = 4 * (1 - p) ^ 2 * (p / (1 - p)) := by rw [hr_sq]
          _ = 4 * p * (1 - p) := by field_simp [h1p.ne']
      rw [hcalc]
      nlinarith [sq_pos_of_pos (by linarith [hp.1] : 0 < 2 * p - 1)]
    have hrisk_lt : binaryConditionalRisk (fun v ↦ Real.exp (-v)) p u₁ < 1 := by
      nlinarith
    refine ⟨u₁, 1 - binaryConditionalRisk (fun v ↦ Real.exp (-v)) p u₁, sub_pos.mpr hrisk_lt,
      fun u hu ↦ ?_⟩
    linarith [hnonpos u hu]

/-- The logistic margin loss $u \mapsto \log(1 + e^{-u})$ is Fisher-consistent across all
$p \in [0, 1] \setminus \{1 / 2\}$, including the boundary $p \in \{0, 1\}$ where the
conditional risk has no finite minimizer. -/
theorem isFisherConsistent_logistic :
    IsFisherConsistent (fun u : ℝ ↦ Real.log (1 + Real.exp (-u))) := by
  refine isFisherConsistent_of_gt_half fun p hp ↦ ?_
  have hnonpos : ∀ u ≤ 0,
      Real.log 2 ≤ binaryConditionalRisk (fun v ↦ Real.log (1 + Real.exp (-v))) p u := by
    intro u hu
    rw [binaryConditionalRisk_def, neg_neg]
    set a := Real.exp (-u)
    set b := Real.exp u
    have ha_ge_one : 1 ≤ a := Real.one_le_exp (neg_nonneg.mpr hu)
    have hb_le_one : b ≤ 1 := Real.exp_le_one_iff.mpr hu
    have ha_pos : 0 < a := Real.exp_pos (-u)
    have hb_pos : 0 < b := Real.exp_pos u
    have hab : a * b = 1 := by simp [a, b, ← Real.exp_add]
    have hsum_ge : 4 ≤ (1 + a) * (1 + b) := by
      have hsq : 0 ≤ (a - 1) ^ 2 := sq_nonneg (a - 1)
      have hab2 : 2 ≤ a + b := by
        nlinarith [hab]
      nlinarith
    have hlog_sum : 2 * Real.log 2 ≤ Real.log (1 + a) + Real.log (1 + b) := by
      have h1a : 0 < 1 + a := by positivity
      have h1b : 0 < 1 + b := by positivity
      have hlog4 : Real.log 4 ≤ Real.log ((1 + a) * (1 + b)) :=
        Real.log_le_log (by norm_num) hsum_ge
      rw [Real.log_mul h1a.ne' h1b.ne'] at hlog4
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h4, Real.log_pow] at hlog4
      simpa using hlog4
    have hlog_mono : Real.log (1 + b) ≤ Real.log (1 + a) :=
      Real.log_le_log (by positivity) (by linarith)
    have hdiff : 0 ≤ (p - 1 / 2) * (Real.log (1 + a) - Real.log (1 + b)) :=
      mul_nonneg (by linarith [hp.1]) (sub_nonneg.mpr hlog_mono)
    linarith
  rcases eq_or_lt_of_le hp.2 with rfl | hp_lt
  · have hlt : Real.log (1 + Real.exp (-1)) < Real.log 2 := by
      refine Real.log_lt_log (by positivity) ?_
      linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
    refine ⟨1, Real.log 2 - Real.log (1 + Real.exp (-1)), sub_pos.mpr hlt, fun u hu ↦ ?_⟩
    have h1 : binaryConditionalRisk (fun v ↦ Real.log (1 + Real.exp (-v))) 1 1 =
        Real.log (1 + Real.exp (-1)) := by
      rw [binaryConditionalRisk_one_prob]
    linarith [hnonpos u hu]
  · set u₁ : ℝ := Real.log (p / (1 - p))
    have hp₀ : 0 < p := by linarith [hp.1]
    have h1p : 0 < 1 - p := sub_pos.mpr hp_lt
    have hexp_pos : Real.exp u₁ = p / (1 - p) := Real.exp_log (div_pos hp₀ h1p)
    have hexp_neg : Real.exp (-u₁) = (1 - p) / p := by
      rw [Real.exp_neg, hexp_pos, inv_div]
    have hrisk :
        binaryConditionalRisk (fun v ↦ Real.log (1 + Real.exp (-v))) p u₁ =
          -(p * Real.log p + (1 - p) * Real.log (1 - p)) := by
      rw [binaryConditionalRisk_def, neg_neg, hexp_neg, hexp_pos]
      have h₁ : 1 + (1 - p) / p = p⁻¹ := by field_simp [hp₀.ne']; ring
      have h₂ : 1 + p / (1 - p) = (1 - p)⁻¹ := by field_simp [h1p.ne']; ring
      rw [h₁, h₂, Real.log_inv, Real.log_inv]
      ring
    have hlt_log2 :
        binaryConditionalRisk (fun v ↦ Real.log (1 + Real.exp (-v))) p u₁ < Real.log 2 := by
      rw [hrisk]
      have h2p : 1 / (2 * p) ≠ 1 := by
        intro heq
        have : 2 * p = 1 := by
          have := congrArg (fun t : ℝ ↦ t⁻¹) heq
          simpa using this
        linarith [hp.1]
      have hlog₁ : Real.log (1 / (2 * p)) < 1 / (2 * p) - 1 :=
        Real.log_lt_sub_one_of_pos (by positivity) h2p
      have hlog₂ : Real.log (1 / (2 * (1 - p))) ≤ 1 / (2 * (1 - p)) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have hl₁ : Real.log (1 / (2 * p)) = -Real.log p - Real.log 2 := by
        rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hp₀.ne']
        ring
      have hl₂ : Real.log (1 / (2 * (1 - p))) = -Real.log (1 - p) - Real.log 2 := by
        rw [one_div, Real.log_inv, Real.log_mul (by norm_num) h1p.ne']
        ring
      have hm₁ : p * Real.log (1 / (2 * p)) < p * (1 / (2 * p) - 1) :=
        mul_lt_mul_of_pos_left hlog₁ hp₀
      have hm₂ : (1 - p) * Real.log (1 / (2 * (1 - p))) ≤
          (1 - p) * (1 / (2 * (1 - p)) - 1) :=
        mul_le_mul_of_nonneg_left hlog₂ h1p.le
      have hrhs₁ : p * (1 / (2 * p) - 1) = 1 / 2 - p := by field_simp [hp₀.ne']
      have hrhs₂ : (1 - p) * (1 / (2 * (1 - p)) - 1) = 1 / 2 - (1 - p) := by
        field_simp [h1p.ne']
      rw [hl₁] at hm₁
      rw [hl₂] at hm₂
      linarith
    refine ⟨u₁, Real.log 2 - binaryConditionalRisk (fun v ↦ Real.log (1 + Real.exp (-v))) p u₁,
      sub_pos.mpr hlt_log2, fun u hu ↦ ?_⟩
    linarith [hnonpos u hu]

/-! ### Sharpness and Concrete Witnesses -/

/-- No constant margin loss $u \mapsto c$ is Fisher-consistent. -/
theorem not_isFisherConsistent_const (c : ℝ) : ¬ IsFisherConsistent (fun _ ↦ c) := by
  intro hc
  obtain ⟨u₁, δ, hδ, hgap⟩ := hc.1 (3 / 4) ⟨by norm_num, by norm_num⟩
  have h := hgap 0 le_rfl
  simp only [binaryConditionalRisk_def] at h
  linarith

/-- The linear loss $u \mapsto u$ is not Fisher-consistent, witnessing that the infimum-gap
criterion rules out unbounded-below non-attaining losses. -/
theorem not_isFisherConsistent_id : ¬ IsFisherConsistent (fun u : ℝ ↦ u) := by
  intro hid
  obtain ⟨u₁, δ, hδ, hgap⟩ := hid.1 (3 / 4) ⟨by norm_num, by norm_num⟩
  have h := hgap (min 0 (u₁ - 2 * δ - 2)) (min_le_left _ _)
  simp only [binaryConditionalRisk_def] at h
  have hle : min 0 (u₁ - 2 * δ - 2) ≤ u₁ - 2 * δ - 2 := min_le_right _ _
  linarith

/-- The inverted strictly increasing bounded loss $u \mapsto (1 + e^{-u})^{-1}$ is not
Fisher-consistent, witnessing that the infimum-gap criterion rules out bounded losses whose
conditional risk decreases in the wrong direction without attaining a minimum. -/
theorem not_isFisherConsistent_sigmoid :
    ¬ IsFisherConsistent (fun u : ℝ ↦ (1 + Real.exp (-u))⁻¹) := by
  intro hsig
  obtain ⟨u₁, δ, hδ, hgap⟩ := hsig.1 (3 / 4) ⟨by norm_num, by norm_num⟩
  set u₀ := min 0 u₁
  have h := hgap u₀ (min_le_left _ _)
  have hsymm : ∀ x : ℝ, (1 + Real.exp (-x))⁻¹ + (1 + Real.exp x)⁻¹ = 1 := fun x ↦ by
    have h1 : 0 < 1 + Real.exp (-x) := by positivity
    have h2 : 0 < 1 + Real.exp x := by positivity
    have hexp : Real.exp (-x) * Real.exp x = 1 := by simp [← Real.exp_add]
    field_simp [h1.ne', h2.ne']
    linarith
  have hmono : (1 + Real.exp (-u₀))⁻¹ ≤ (1 + Real.exp (-u₁))⁻¹ := by
    have hle : u₀ ≤ u₁ := min_le_right _ _
    have hexp : Real.exp (-u₁) ≤ Real.exp (-u₀) := Real.exp_le_exp.mpr (neg_le_neg hle)
    exact inv_anti₀ (by positivity) (by linarith)
  have hr₀ :
      binaryConditionalRisk (fun v ↦ (1 + Real.exp (-v))⁻¹) (3 / 4) u₀ =
        1 / 4 + (1 / 2) * (1 + Real.exp (-u₀))⁻¹ := by
    rw [binaryConditionalRisk_def, neg_neg]
    linarith [hsymm u₀]
  have hr₁ :
      binaryConditionalRisk (fun v ↦ (1 + Real.exp (-v))⁻¹) (3 / 4) u₁ =
        1 / 4 + (1 / 2) * (1 + Real.exp (-u₁))⁻¹ := by
    rw [binaryConditionalRisk_def, neg_neg]
    linarith [hsymm u₁]
  linarith

/-- Concrete evaluations separating unbounded hinge loss from bounded $\psi$-loss at negative
margin $u = -1$ and at posterior probability $p = 3 / 4$, score $u = 1$. -/
theorem hingeLoss_and_psiLoss_neg_one :
    Optimization.hingeLoss (-1) = 2 ∧ psiLoss (-1) = 1 ∧
      binaryConditionalRisk Optimization.hingeLoss (3 / 4) 1 = 1 / 2 ∧
      binaryConditionalRisk psiLoss (3 / 4) 1 = 1 / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Optimization.hingeLoss_of_le_one (by norm_num : (-1 : ℝ) ≤ 1)]
    norm_num
  · exact psiLoss_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)
  · rw [binaryConditionalRisk_def, Optimization.hingeLoss_of_one_le le_rfl,
      Optimization.hingeLoss_of_le_one (by norm_num : (-1 : ℝ) ≤ 1)]
    norm_num
  · rw [binaryConditionalRisk_psiLoss_of_one_le (3 / 4) le_rfl]
    norm_num

end PaperLib.Statistics

end
