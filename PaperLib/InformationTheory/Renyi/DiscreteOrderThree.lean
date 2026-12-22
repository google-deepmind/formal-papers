module

public import PaperLib.InformationTheory.Entropy.InformationSpectrum.Basic
public import PaperLib.InformationTheory.Entropy.Softmax.Majorization
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity

/-!
# Base-2 Discrete Rényi Entropy, Point-Mass Characterization, and Uniform Bounds

Base-2 discrete Rényi entropy $H_\alpha^{\mathrm{bits}}(p) = H_\alpha(p) / \log 2$ on real
probability distributions `ProbabilityTheory.IsProbDist` over finite types, including the
order-$3$ specialization $H_3^{\mathrm{bits}}(p) = -\frac{1}{2} \log_2 \sum_y p(y)^3$, bridges to
extended-nonnegative `PMF` Rényi entropies (`InformationTheory.pmfRenyiEntropy` and
`PaperLib.InformationTheory.pmfRenyiEntropyBits`), nonnegativity and Dirac point-mass zero
characterization for $\alpha > 1$, uniform-distribution values and majorization-based upper bounds
$H_\alpha^{\mathrm{bits}}(p) \le \log_2 |Y|$, normalized $[0, 1]$ range bounds, and pointwise
continuity on the nonnegative orthant away from the origin. All results use standard Lean axioms.

## Main declarations

- `InformationTheory.discreteRenyiEntropyBits`,
  `InformationTheory.discreteRenyiEntropyBits_def`,
  `InformationTheory.discreteRenyiEntropyBits_apply`,
  `InformationTheory.discreteRenyiEntropyBits_three_eq`.
- `InformationTheory.discreteRenyiEntropy_eq_toReal_pmfRenyiEntropy`,
  `InformationTheory.discreteRenyiEntropyBits_eq_toReal_pmfRenyiEntropyBits`.
- `InformationTheory.sum_rpow_eq_one_iff_eq_pi_single`,
  `InformationTheory.discreteRenyiEntropy_nonneg`,
  `InformationTheory.discreteRenyiEntropyBits_nonneg`,
  `InformationTheory.discreteRenyiEntropy_eq_zero_iff`,
  `InformationTheory.discreteRenyiEntropyBits_eq_zero_iff`,
  `InformationTheory.discreteRenyiEntropyBits_pos_iff`,
  `InformationTheory.ne_pi_single_of_card_ge_two_pos`.
- `InformationTheory.discreteRenyiEntropy_uniform`,
  `InformationTheory.discreteRenyiEntropyBits_uniform`,
  `InformationTheory.discreteRenyiEntropy_le_log`,
  `InformationTheory.discreteRenyiEntropyBits_le_logb_card`,
  `InformationTheory.discreteRenyiEntropyBits_div_logb_card_mem_Icc`.
- `InformationTheory.continuousAt_discreteRenyiEntropyBits`.

## Formalization notes

None.

## References

* Manan Mittal, Kanad Sarkar, Ryan M. Corey, John R. Buck, Andrew C. Singer, *Universal
  Short-Time Fourier Transform: Data-Adaptive Window-Length Selection for Time-Frequency
  Analysis*, arXiv:2610.37795 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open Finset ProbabilityTheory

namespace InformationTheory

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-! ### 1. Base-2 Discrete Rényi Entropy and Order-3 Specialization -/

section BaseTwoDefinition

variable {Y : Type*} [Fintype Y]

/-- Base-2 discrete Rényi entropy $H_\alpha^{\mathrm{bits}}(p) = H_\alpha(p) / \log 2$ of real
order $\alpha \in (0, 1) \cup (1, \infty)$ on a finite type $Y$. -/
def discreteRenyiEntropyBits (α : ℝ) (p : Y → ℝ) : ℝ :=
  PaperLib.InformationTheory.discreteRenyiEntropy α p / Real.log 2

/-- Definitional unfolding of `InformationTheory.discreteRenyiEntropyBits`. -/
lemma discreteRenyiEntropyBits_def (α : ℝ) (p : Y → ℝ) :
    discreteRenyiEntropyBits α p =
      PaperLib.InformationTheory.discreteRenyiEntropy α p / Real.log 2 := by
  rfl

/-- Evaluation formula for `InformationTheory.discreteRenyiEntropyBits`. -/
@[simp, grind =]
lemma discreteRenyiEntropyBits_apply (α : ℝ) (p : Y → ℝ) :
    discreteRenyiEntropyBits α p =
      PaperLib.InformationTheory.discreteRenyiEntropy α p / Real.log 2 := by
  rfl

/-- Order-$3$ base-2 discrete Rényi entropy formula:
$H_3^{\mathrm{bits}}(p) = -\frac{1}{2} \log_2 \sum_{y \in Y} p(y)^3$. -/
theorem discreteRenyiEntropyBits_three_eq (p : Y → ℝ) :
    discreteRenyiEntropyBits 3 p = -(1 / 2 : ℝ) * Real.logb 2 (∑ y : Y, p y ^ 3) := by
  rw [discreteRenyiEntropyBits_def, PaperLib.InformationTheory.discreteRenyiEntropy_def, Real.logb]
  have hsum : (∑ y : Y, p y ^ (3 : ℝ)) = ∑ y : Y, p y ^ 3 :=
    Finset.sum_congr rfl fun y _ ↦ by
      rw [← Real.rpow_natCast (p y) 3]
      norm_num
  rw [hsum]
  ring

end BaseTwoDefinition

/-! ### 2. Bridge to `PMF` Rényi Entropies -/

section PMFBridge

private lemma discreteRenyiEntropy_nonneg_of_pos_ne_one {Y : Type*} [Fintype Y]
    {p : Y → ℝ} (hp : ProbabilityTheory.IsProbDist p) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    0 ≤ PaperLib.InformationTheory.discreteRenyiEntropy α p := by
  rw [PaperLib.InformationTheory.discreteRenyiEntropy_def]
  obtain ⟨y₀, hy₀⟩ := hp.exists_pos
  have hsum_pos : 0 < ∑ y : Y, p y ^ α :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hy₀ α)
      (Finset.single_le_sum (fun y _ ↦ Real.rpow_nonneg (hp.nonneg y) α) (Finset.mem_univ y₀))
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · have hsum_ge : 1 ≤ ∑ y : Y, p y ^ α := by
      rw [← hp.sum_eq_one]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      rcases eq_or_lt_of_le (hp.nonneg y) with hy0 | hy_pos
      · simp [← hy0, Real.zero_rpow hα0.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge hy_pos (hp.le_one y) hlt.le
    exact mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hlt).le) (Real.log_nonneg hsum_ge)
  · have hsum_le : ∑ y : Y, p y ^ α ≤ 1 := by
      rw [← hp.sum_eq_one]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      rcases eq_or_lt_of_le (hp.nonneg y) with hy0 | hy_pos
      · simp [← hy0, Real.zero_rpow hα0.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge hy_pos (hp.le_one y) hgt.le
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (sub_nonpos.mpr hgt.le))
      (Real.log_nonpos hsum_pos.le hsum_le)

/-- Bridge between real-valued `PaperLib.InformationTheory.discreteRenyiEntropy` and
`InformationTheory.pmfRenyiEntropy` for $\alpha \in (0, 1) \cup (1, \infty)$. -/
theorem discreteRenyiEntropy_eq_toReal_pmfRenyiEntropy {Y : Type*} [Fintype Y]
    {p : Y → ℝ} (hp : ProbabilityTheory.IsProbDist p) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    PaperLib.InformationTheory.discreteRenyiEntropy α p =
      (pmfRenyiEntropy (ENNReal.ofReal α) hp.toPMF).toReal := by
  have h0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα0).ne'
  have h1 : ENNReal.ofReal α ≠ 1 := fun h ↦
    hα1 (by simpa [ENNReal.ofReal_one, ENNReal.toReal_ofReal hα0.le] using
      congrArg ENNReal.toReal h)
  have htop : ENNReal.ofReal α ≠ ∞ := ENNReal.ofReal_ne_top
  rw [pmfRenyiEntropy_fintype h0 h1 htop, ENNReal.toReal_ofReal hα0.le]
  have hsum : (∑ y : Y, (hp.toPMF y).toReal ^ α) = ∑ y : Y, p y ^ α :=
    Finset.sum_congr rfl fun y _ ↦ by rw [hp.toReal_toPMF_apply]
  rw [hsum, ← PaperLib.InformationTheory.discreteRenyiEntropy_def,
    ENNReal.toReal_ofReal (discreteRenyiEntropy_nonneg_of_pos_ne_one hp hα0 hα1)]

/-- Bridge between base-2 `InformationTheory.discreteRenyiEntropyBits` and
`PaperLib.InformationTheory.pmfRenyiEntropyBits` for $\alpha \in (0, 1) \cup (1, \infty)$. -/
theorem discreteRenyiEntropyBits_eq_toReal_pmfRenyiEntropyBits {Y : Type*} [Fintype Y]
    {p : Y → ℝ} (hp : ProbabilityTheory.IsProbDist p) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    discreteRenyiEntropyBits α p =
      (PaperLib.InformationTheory.pmfRenyiEntropyBits (ENNReal.ofReal α) hp.toPMF).toReal := by
  rw [PaperLib.InformationTheory.pmfRenyiEntropyBits_def, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr log_two_pos.le),
    ← discreteRenyiEntropy_eq_toReal_pmfRenyiEntropy hp hα0 hα1,
    discreteRenyiEntropyBits_def, div_eq_inv_mul]

end PMFBridge

/-! ### 3. Point-Mass Characterization and Nonnegativity for `1 < α` -/

section PointMassCharacterization

/-- For a probability distribution $p$ on a finite type $Y$ and $\alpha > 1$,
$\sum_{y \in Y} p(y)^\alpha = 1$ if and only if $p = \delta_{y_0}$ for some $y_0 \in Y$. -/
theorem sum_rpow_eq_one_iff_eq_pi_single {Y : Type*} [Fintype Y] [DecidableEq Y]
    {p : Y → ℝ} (hp : ProbabilityTheory.IsProbDist p) {α : ℝ} (hα : 1 < α) :
    (∑ y : Y, p y ^ α = 1) ↔ ∃ y₀ : Y, p = Pi.single y₀ (1 : ℝ) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  refine ⟨fun hsum ↦ ?_, ?_⟩
  · have hle : ∀ y : Y, p y ^ α ≤ p y := fun y ↦ by
      rcases eq_or_lt_of_le (hp.nonneg y) with hy0 | hy_pos
      · simp [← hy0, Real.zero_rpow hα0.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge hy_pos (hp.le_one y) hα.le
    have hdiff_sum : ∑ y : Y, (p y - p y ^ α) = 0 := by
      rw [Finset.sum_sub_distrib, hp.sum_eq_one, hsum, sub_self]
    have hdiff_eq : ∀ y ∈ (Finset.univ : Finset Y), p y - p y ^ α = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ sub_nonneg.mpr (hle y)).mp hdiff_sum
    have hzero_or_one : ∀ y : Y, p y = 0 ∨ p y = 1 := fun y ↦ by
      rcases eq_or_lt_of_le (hp.nonneg y) with hy0 | hy_pos
      · exact Or.inl hy0.symm
      · right
        by_contra hy1
        have hy_lt : p y < 1 := lt_of_le_of_ne (hp.le_one y) hy1
        have hlt : p y ^ α < p y := by
          simpa using Real.rpow_lt_rpow_of_exponent_gt hy_pos hy_lt hα
        linarith [hdiff_eq y (Finset.mem_univ y)]
    obtain ⟨y₀, hy₀⟩ := hp.exists_pos
    have hy₀_one : p y₀ = 1 := by
      rcases hzero_or_one y₀ with h0 | h1
      · linarith
      · exact h1
    refine ⟨y₀, funext fun y ↦ ?_⟩
    by_cases hy : y = y₀
    · subst hy; simp [hy₀_one]
    · rw [Pi.single_eq_of_ne hy]
      have hpair : p y₀ + p y ≤ ∑ z : Y, p z :=
        Finset.add_le_sum (fun z _ ↦ hp.nonneg z) (Finset.mem_univ y₀)
          (Finset.mem_univ y) (Ne.symm hy)
      rw [hy₀_one, hp.sum_eq_one] at hpair
      linarith [hp.nonneg y]
  · rintro ⟨y₀, rfl⟩
    refine (Finset.sum_eq_single y₀ (fun y _ hy ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ y₀) h)).trans (by simp)
    simp [Pi.single_eq_of_ne hy, Real.zero_rpow hα0.ne']

/-- Nonnegativity of discrete Rényi entropy $H_\alpha(p) \ge 0$ for $\alpha > 1$. -/
theorem discreteRenyiEntropy_nonneg {Y : Type*} [Fintype Y]
    {p : Y → ℝ} (hp : ProbabilityTheory.IsProbDist p) {α : ℝ} (hα : 1 < α) :
    0 ≤ PaperLib.InformationTheory.discreteRenyiEntropy α p :=
  discreteRenyiEntropy_nonneg_of_pos_ne_one hp (zero_lt_one.trans hα) hα.ne'

/-- Nonnegativity of base-2 discrete Rényi entropy $H_\alpha^{\mathrm{bits}}(p) \ge 0$ for
$\alpha > 1$. -/
theorem discreteRenyiEntropyBits_nonneg {Y : Type*} [Fintype Y]
    {p : Y → ℝ} (hp : ProbabilityTheory.IsProbDist p) {α : ℝ} (hα : 1 < α) :
    0 ≤ discreteRenyiEntropyBits α p :=
  div_nonneg (discreteRenyiEntropy_nonneg hp hα) log_two_pos.le

/-- Zero characterization of discrete Rényi entropy for $\alpha > 1$:
$H_\alpha(p) = 0$ if and only if $p = \delta_{y_0}$ for some $y_0 \in Y$. -/
theorem discreteRenyiEntropy_eq_zero_iff {Y : Type*} [Fintype Y] [DecidableEq Y]
    {p : Y → ℝ} (hp : ProbabilityTheory.IsProbDist p) {α : ℝ} (hα : 1 < α) :
    PaperLib.InformationTheory.discreteRenyiEntropy α p = 0 ↔
      ∃ y₀ : Y, p = Pi.single y₀ (1 : ℝ) := by
  obtain ⟨y₀, hy₀⟩ := hp.exists_pos
  have hsum_pos : 0 < ∑ y : Y, p y ^ α :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hy₀ α)
      (Finset.single_le_sum (fun y _ ↦ Real.rpow_nonneg (hp.nonneg y) α) (Finset.mem_univ y₀))
  have hinv_ne : (1 - α)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hα.ne)
  rw [PaperLib.InformationTheory.discreteRenyiEntropy_def, mul_eq_zero, or_iff_right hinv_ne,
    ← sum_rpow_eq_one_iff_eq_pi_single hp hα]
  exact ⟨fun h ↦ by rw [← Real.exp_log hsum_pos, h, Real.exp_zero],
    fun h ↦ by rw [h, Real.log_one]⟩

/-- Zero characterization of base-2 discrete Rényi entropy for $\alpha > 1$:
$H_\alpha^{\mathrm{bits}}(p) = 0$ if and only if $p = \delta_{y_0}$ for some $y_0 \in Y$. -/
theorem discreteRenyiEntropyBits_eq_zero_iff {Y : Type*} [Fintype Y] [DecidableEq Y]
    {p : Y → ℝ} (hp : ProbabilityTheory.IsProbDist p) {α : ℝ} (hα : 1 < α) :
    discreteRenyiEntropyBits α p = 0 ↔ ∃ y₀ : Y, p = Pi.single y₀ (1 : ℝ) := by
  rw [discreteRenyiEntropyBits_def, div_eq_zero_iff, or_iff_left log_two_pos.ne',
    discreteRenyiEntropy_eq_zero_iff hp hα]

/-- Strict positivity characterization of base-2 discrete Rényi entropy for $\alpha > 1$:
$H_\alpha^{\mathrm{bits}}(p) > 0$ if and only if $p \ne \delta_{y_0}$ for every $y_0 \in Y$. -/
theorem discreteRenyiEntropyBits_pos_iff {Y : Type*} [Fintype Y] [DecidableEq Y]
    {p : Y → ℝ} (hp : ProbabilityTheory.IsProbDist p) {α : ℝ} (hα : 1 < α) :
    0 < discreteRenyiEntropyBits α p ↔ ∀ y₀ : Y, p ≠ Pi.single y₀ (1 : ℝ) := by
  rw [(discreteRenyiEntropyBits_nonneg hp hα).lt_iff_ne', ne_eq,
    discreteRenyiEntropyBits_eq_zero_iff hp hα, not_exists]

/-- Any function $p : Y \to \mathbb{R}$ strictly positive on a subset $s \subseteq Y$ of
cardinality at least $2$ cannot equal a Dirac point mass `Pi.single y₀ 1`. -/
theorem ne_pi_single_of_card_ge_two_pos {Y : Type*} [DecidableEq Y]
    {s : Finset Y} (hs : 2 ≤ s.card) {p : Y → ℝ} (hpos : ∀ y ∈ s, 0 < p y) (y₀ : Y) :
    p ≠ Pi.single y₀ (1 : ℝ) := by
  intro hp_eq
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
  by_cases ha0 : a = y₀
  · have hb0 : b ≠ y₀ := fun h ↦ hab (ha0.trans h.symm)
    have hpb := hpos b hb
    rw [hp_eq, Pi.single_eq_of_ne hb0] at hpb
    exact lt_irrefl 0 hpb
  · have hpa := hpos a ha
    rw [hp_eq, Pi.single_eq_of_ne ha0] at hpa
    exact lt_irrefl 0 hpa

end PointMassCharacterization

/-! ### 4. Uniform-Distribution Values and Maximum Entropy Bounds -/

section UniformBounds

/-- Exact discrete Rényi entropy $\log |Y|$ of the uniform distribution on a nonempty finite
type $Y$ for $\alpha \ne 1$. -/
theorem discreteRenyiEntropy_uniform (Y : Type*) [Fintype Y] [Nonempty Y]
    {α : ℝ} (hα1 : α ≠ 1) :
    PaperLib.InformationTheory.discreteRenyiEntropy α (fun _ : Y ↦ (Fintype.card Y : ℝ)⁻¹) =
      Real.log (Fintype.card Y) := by
  have hn_pos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
  rw [PaperLib.InformationTheory.discreteRenyiEntropy_def, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le]
  conv_lhs =>
    arg 2; arg 1; arg 1
    rw [← Real.rpow_one (Fintype.card Y : ℝ)]
  rw [← Real.rpow_add hn_pos, ← sub_eq_add_neg, Real.log_rpow hn_pos,
    inv_mul_cancel_left₀ h1α]

/-- Exact base-2 discrete Rényi entropy $\log_2 |Y|$ of the uniform distribution on a nonempty
finite type $Y$ for $\alpha \ne 1$. -/
theorem discreteRenyiEntropyBits_uniform (Y : Type*) [Fintype Y] [Nonempty Y]
    {α : ℝ} (hα1 : α ≠ 1) :
    discreteRenyiEntropyBits α (fun _ : Y ↦ (Fintype.card Y : ℝ)⁻¹) =
      Real.logb 2 (Fintype.card Y) := by
  rw [discreteRenyiEntropyBits_def, discreteRenyiEntropy_uniform Y hα1, Real.logb]

/-- Uniform upper bound $H_\alpha(p) \le \log |Y|$ for every probability distribution $p$ on a
nonempty finite type $Y$ and $\alpha \in (0, 1) \cup (1, \infty)$. -/
theorem discreteRenyiEntropy_le_log {Y : Type*} [Fintype Y] [Nonempty Y]
    {p : Y → ℝ} (hp : ProbabilityTheory.IsProbDist p) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    PaperLib.InformationTheory.discreteRenyiEntropy α p ≤ Real.log (Fintype.card Y) := by
  have hn_ne : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set u : Y → ℝ := fun _ ↦ (Fintype.card Y : ℝ)⁻¹
  have hu : ProbabilityTheory.IsProbDist u :=
    ProbabilityTheory.isProbDist_iff.mpr ⟨fun _ ↦ by positivity,
      by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn_ne]⟩
  have hmaj : TauCeti.MajorizedBy (u ∘ (Fintype.equivFin Y).symm)
      (p ∘ (Fintype.equivFin Y).symm) :=
    PaperLib.InformationTheory.majorizedBy_uniform_of_isProbDist
      (hp.comp_equiv (Fintype.equivFin Y).symm)
  exact (PaperLib.InformationTheory.discreteRenyiEntropy_le_of_majorizedBy_equiv
      hu hp hmaj hα0 hα1).trans_eq
    (discreteRenyiEntropy_uniform Y hα1)

/-- Uniform upper bound $H_\alpha^{\mathrm{bits}}(p) \le \log_2 |Y|$ for every probability
distribution $p$ on a nonempty finite type $Y$ and $\alpha \in (0, 1) \cup (1, \infty)$. -/
theorem discreteRenyiEntropyBits_le_logb_card {Y : Type*} [Fintype Y] [Nonempty Y]
    {p : Y → ℝ} (hp : ProbabilityTheory.IsProbDist p) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    discreteRenyiEntropyBits α p ≤ Real.logb 2 (Fintype.card Y) := by
  rw [discreteRenyiEntropyBits_def, Real.logb]
  exact div_le_div_of_nonneg_right (discreteRenyiEntropy_le_log hp hα0 hα1) log_two_pos.le

/-- Normalized base-2 discrete Rényi entropy $H_\alpha^{\mathrm{bits}}(p) / \log_2 |Y|$ lies in
$[0, 1]$ whenever $|Y| \ge 2$ and $\alpha > 1$. -/
theorem discreteRenyiEntropyBits_div_logb_card_mem_Icc {Y : Type*} [Fintype Y]
    (hcard : 2 ≤ Fintype.card Y) {p : Y → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    {α : ℝ} (hα : 1 < α) :
    discreteRenyiEntropyBits α p / Real.logb 2 (Fintype.card Y) ∈ Set.Icc (0 : ℝ) 1 := by
  have _ : Nonempty Y := Fintype.card_pos_iff.mp (by omega)
  have hcard_gt : (1 : ℝ) < Fintype.card Y := by exact_mod_cast (by omega : 1 < Fintype.card Y)
  have hlogb_pos : 0 < Real.logb 2 (Fintype.card Y) :=
    div_pos (Real.log_pos hcard_gt) log_two_pos
  exact ⟨div_nonneg (discreteRenyiEntropyBits_nonneg hp hα) hlogb_pos.le,
    (div_le_one hlogb_pos).mpr (discreteRenyiEntropyBits_le_logb_card hp (zero_lt_one.trans hα)
      hα.ne')⟩

end UniformBounds

/-! ### 5. Continuity on the Nonnegative Orthant -/

section Continuity

/-- Pointwise continuity of $p \mapsto H_\alpha^{\mathrm{bits}}(p)$ for $\alpha \in (0, 1) \cup
(1, \infty)$ at any nonnegative vector $p : Y \to \mathbb{R}$ with $\sum_y p(y)^\alpha \ne 0$. -/
theorem continuousAt_discreteRenyiEntropyBits {Y : Type*} [Fintype Y]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) {p : Y → ℝ}
    (hp_nonneg : ∀ y, 0 ≤ p y) (hp_sum : ∑ y : Y, p y ^ α ≠ 0) :
    ContinuousAt (discreteRenyiEntropyBits α) p := by
  have hsum_pos : 0 < ∑ y : Y, p y ^ α :=
    lt_of_le_of_ne (Finset.sum_nonneg fun y _ ↦ Real.rpow_nonneg (hp_nonneg y) α) hp_sum.symm
  have hcont_sum : Continuous (fun q : Y → ℝ ↦ ∑ y : Y, q y ^ α) := by
    classical
    suffices ∀ s : Finset Y, Continuous (fun q : Y → ℝ ↦ ∑ y ∈ s, q y ^ α) from
      this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((Real.continuous_rpow_const hα0.le).comp (continuous_apply a)).add ih
  have hcont_log : ContinuousAt (fun q : Y → ℝ ↦ Real.log (∑ y : Y, q y ^ α)) p :=
    ContinuousAt.comp (f := fun q : Y → ℝ ↦ ∑ y : Y, q y ^ α)
      (Real.continuousAt_log hsum_pos.ne') hcont_sum.continuousAt
  have hcont_ent :
      ContinuousAt (fun q : Y → ℝ ↦ PaperLib.InformationTheory.discreteRenyiEntropy α q) p := by
    simp only [PaperLib.InformationTheory.discreteRenyiEntropy_def, inv_mul_eq_div]
    exact hcont_log.div continuousAt_const (sub_ne_zero.mpr hα1.symm)
  exact ContinuousAt.div_const hcont_ent (Real.log 2)

end Continuity

end InformationTheory

end
end
