module

public import PaperLib.Probability.ProbabilityMassFunction.SimplexRounding
public import Mathlib.InformationTheory.Hamming
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Approximate Indistinguishability and Measure-Theoretic Differential Privacy

This module develops scalar and measure-theoretic $(\alpha, \beta)$-approximate indistinguishability
together with dataset Hamming adjacency and measure-theoretic differential privacy on arbitrary
measurable outcome spaces:

1. **Scalar $(\alpha, \beta)$-indistinguishability**: symmetry, exact $(0, 0)$-rigidity,
   monotonicity, pure and approximate composition, pointwise absolute-difference bounds, and finite
   $\ell_1$ and normalized discrete total variation (`ProbabilityTheory.finTvDist`) bounds.
2. **Measure-theoretic $(\alpha, \beta)$-indistinguishability**: finiteness projections, exact
   $(0, 0)$-rigidity, monotonicity, pure and approximate transitivity, measurable post-processing,
   pure-indistinguishability bridges to absolute continuity, $P \le e^\alpha Q$, and
   Kullback--Leibler divergence (via `TauCeti.integrable_llr_of_ae_le`), and dimension-free
   `MeasureTheory.tvDist` bounds (via `MeasureTheory.etvDist_le_two_mul_iff`).
3. **Dataset Hamming adjacency and measure-theoretic differential privacy**: single-coordinate
   replacement adjacency on $Z^n$, bridges to `hammingDist`, canonical relation-indexed
   differential privacy (`InformationTheory.IsRelApproxDP`), measure-valued and seed-pushforward
   differential privacy, monotonicity, post-processing invariance, and witnesses.

## Main declarations

- `InformationTheory.ApproxIndistinguishableReal`: scalar $(\alpha, \beta)$-indistinguishability
  $a \le e^\alpha b + \beta \wedge b \le e^\alpha a + \beta$.
- `InformationTheory.ApproxIndistinguishableReal.abs_sub_le_min`,
  `InformationTheory.ApproxIndistinguishableReal.sum_abs_sub_le`,
  `InformationTheory.ApproxIndistinguishableReal.finTvDist_le`: pointwise, $\ell_1$, and
  `ProbabilityTheory.finTvDist` bounds from scalar $(\alpha, \beta)$-indistinguishability.
- `InformationTheory.IsApproxIndistinguishable`: measure-theoretic
  $(\alpha, \beta)$-indistinguishability between finite measures on a measurable space.
- `InformationTheory.IsApproxIndistinguishable.absolutelyContinuous`,
  `InformationTheory.IsApproxIndistinguishable.le_smul`,
  `InformationTheory.IsApproxIndistinguishable.ae_exp_neg_le_rnDeriv_and_le_exp`,
  `InformationTheory.IsApproxIndistinguishable.integrable_llr`,
  `InformationTheory.IsApproxIndistinguishable.klDiv_le`: pure $(\alpha, 0)$-indistinguishability
  implies absolute continuity, $P \le e^\alpha Q$, $\alpha \ge 0$, two-sided almost-everywhere
  Radon--Nikodym bounds, `llr` integrability, and finite and extended KL divergence bounds.
- `InformationTheory.IsApproxIndistinguishable.tvDist_le`,
  `InformationTheory.IsApproxIndistinguishable.sum_abs_measureReal_singleton_sub_le`,
  `InformationTheory.IsApproxIndistinguishable.finTvDist_measureReal_singleton_le`: dimension-free
  `MeasureTheory.tvDist` bound and finite-outcome singleton $\ell_1$ and `finTvDist` bounds.
- `InformationTheory.AdjacentDatasets`, `InformationTheory.HammingDistOne`: at-most-one and exact
  single-coordinate difference relations on $n$-sample datasets $\mathrm{Fin}\,n \to Z$.
- `InformationTheory.IsRelApproxDP`, `InformationTheory.IsRelApproxDP.mono`,
  `InformationTheory.IsRelApproxDP.anti_rel`, `InformationTheory.IsRelApproxDP.map`,
  `InformationTheory.isRelApproxDP_iff_forall_measurableSet`: canonical relation-indexed
  $(\alpha, \beta)$-differential privacy for arbitrary binary adjacency relations.
- `InformationTheory.IsDifferentiallyPrivate`, `InformationTheory.IsSeedDifferentiallyPrivate`,
  `InformationTheory.isDifferentiallyPrivate_iff_isRelApproxDP`:
  measure-valued and seed-pushforward $(\alpha, \beta)$-differential privacy on $Z^n$.

## References

* Jinshuo Dong, Weijie J. Su, Linjun Zhang, *A Central Limit Theorem for Differentially Private
  Query Answering*, arXiv:2103.08721 (2021) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InformationTheory

/-! ### Scalar $(\alpha, \beta)$-approximate indistinguishability and calculus -/

section RealIndistinguishability

/-- Two real numbers $a, b \in \mathbb{R}$ are $(\alpha, \beta)$-indistinguishable, written
$a \approx_{\alpha, \beta} b$, if $a \le e^\alpha b + \beta$ and $b \le e^\alpha a + \beta$. -/
@[expose] def ApproxIndistinguishableReal (α β a b : ℝ) : Prop :=
  a ≤ Real.exp α * b + β ∧ b ≤ Real.exp α * a + β

/-- Unfolding formula for `InformationTheory.ApproxIndistinguishableReal`. -/
lemma approxIndistinguishableReal_def (α β a b : ℝ) :
    ApproxIndistinguishableReal α β a b = (a ≤ Real.exp α * b + β ∧ b ≤ Real.exp α * a + β) := by
  rfl

/-- Characterization of `InformationTheory.ApproxIndistinguishableReal` by its two inequalities. -/
@[grind =] lemma approxIndistinguishableReal_iff (α β a b : ℝ) :
    ApproxIndistinguishableReal α β a b ↔ a ≤ Real.exp α * b + β ∧ b ≤ Real.exp α * a + β := Iff.rfl

/-- First inequality projection of `InformationTheory.ApproxIndistinguishableReal`. -/
lemma ApproxIndistinguishableReal.le_exp_mul_add_left {α β a b : ℝ}
    (h : ApproxIndistinguishableReal α β a b) : a ≤ Real.exp α * b + β := h.1

/-- Second inequality projection of `InformationTheory.ApproxIndistinguishableReal`. -/
lemma ApproxIndistinguishableReal.le_exp_mul_add_right {α β a b : ℝ}
    (h : ApproxIndistinguishableReal α β a b) : b ≤ Real.exp α * a + β := h.2

/-- Symmetry of scalar $(\alpha, \beta)$-indistinguishability. -/
lemma ApproxIndistinguishableReal.symm {α β a b : ℝ}
    (h : ApproxIndistinguishableReal α β a b) : ApproxIndistinguishableReal α β b a := ⟨h.2, h.1⟩

/-- Symmetry equivalence:
$a \approx_{\alpha, \beta} b \leftrightarrow b \approx_{\alpha, \beta} a$. -/
lemma approxIndistinguishableReal_comm (α β a b : ℝ) :
    ApproxIndistinguishableReal α β a b ↔ ApproxIndistinguishableReal α β b a :=
  ⟨ApproxIndistinguishableReal.symm, ApproxIndistinguishableReal.symm⟩

/-- Two real numbers $a, b \in \mathbb{R}$ are $(0, 0)$-indistinguishable if and only if $a = b$. -/
@[simp, grind =] lemma approxIndistinguishableReal_zero_zero_iff (a b : ℝ) :
    ApproxIndistinguishableReal 0 0 a b ↔ a = b := by
  simp only [approxIndistinguishableReal_iff, Real.exp_zero, one_mul, add_zero]
  exact ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ ⟨le_of_eq h, le_of_eq h.symm⟩⟩

/-- Exact $(0, 0)$-indistinguishability holds for every $a \in \mathbb{R}$ with itself. -/
lemma approxIndistinguishableReal_zero_zero_refl (a : ℝ) : ApproxIndistinguishableReal 0 0 a a := by
  simp

/-- Non-tautology witness: $0$ and $1$ are not $(0, 0)$-indistinguishable. -/
lemma not_approxIndistinguishableReal_zero_zero_zero_one : ¬ ApproxIndistinguishableReal 0 0 0 1 :=
  by simp

/-- For $\alpha, \beta \ge 0$ and $a \ge 0$, $a$ is $(\alpha, \beta)$-indistinguishable from
itself. -/
lemma approxIndistinguishableReal_refl {α β a : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (ha : 0 ≤ a) :
    ApproxIndistinguishableReal α β a a := by
  have hle : a ≤ Real.exp α * a + β := by
    calc
      a = 1 * a + 0 := by ring
      _ ≤ Real.exp α * a + β :=
        add_le_add (mul_le_mul_of_nonneg_right (Real.one_le_exp hα) ha) hβ
  exact ⟨hle, hle⟩

/-- Monotonicity: if $a, b \ge 0$ satisfy $a \approx_{\alpha_1, \beta_1} b$ with
$\alpha_1 \le \alpha_2$ and $\beta_1 \le \beta_2$, then $a \approx_{\alpha_2, \beta_2} b$. -/
lemma ApproxIndistinguishableReal.mono {α₁ α₂ β₁ β₂ a b : ℝ}
    (h : ApproxIndistinguishableReal α₁ β₁ a b) (hα : α₁ ≤ α₂) (hβ : β₁ ≤ β₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : ApproxIndistinguishableReal α₂ β₂ a b := by
  have hexp : Real.exp α₁ ≤ Real.exp α₂ := Real.exp_le_exp.mpr hα
  exact ⟨le_trans h.1 (add_le_add (mul_le_mul_of_nonneg_right hexp hb) hβ),
    le_trans h.2 (add_le_add (mul_le_mul_of_nonneg_right hexp ha) hβ)⟩

/-- One-sided approximate transitivity: if $a \le e^{\alpha_1} b + \beta_1$ and
$b \le e^{\alpha_2} c + \beta_2$, then
$a \le e^{\alpha_1 + \alpha_2} c + (e^{\alpha_1} \beta_2 + \beta_1)$. -/
lemma le_exp_add_mul_add_of_le {α₁ α₂ β₁ β₂ a b c : ℝ}
    (hab : a ≤ Real.exp α₁ * b + β₁) (hbc : b ≤ Real.exp α₂ * c + β₂) :
    a ≤ Real.exp (α₁ + α₂) * c + (Real.exp α₁ * β₂ + β₁) := by
  have h1 : a ≤ Real.exp α₁ * (Real.exp α₂ * c + β₂) + β₁ := by nlinarith [Real.exp_pos α₁]
  calc
    a ≤ Real.exp α₁ * (Real.exp α₂ * c + β₂) + β₁ := h1
    _ = (Real.exp α₁ * Real.exp α₂) * c + (Real.exp α₁ * β₂ + β₁) := by ring
    _ = Real.exp (α₁ + α₂) * c + (Real.exp α₁ * β₂ + β₁) := by rw [← Real.exp_add]

/-- Asymmetric one-sided approximate transitivity for
`InformationTheory.ApproxIndistinguishableReal`. -/
lemma ApproxIndistinguishableReal.le_exp_add_mul_add {α₁ α₂ β₁ β₂ a b c : ℝ}
    (hab : ApproxIndistinguishableReal α₁ β₁ a b) (hbc : ApproxIndistinguishableReal α₂ β₂ b c) :
    a ≤ Real.exp (α₁ + α₂) * c + (Real.exp α₁ * β₂ + β₁) :=
  le_exp_add_mul_add_of_le hab.1 hbc.1

/-- Pure transitivity: $a \approx_{\alpha_1, 0} b$ and $b \approx_{\alpha_2, 0} c$ imply
$a \approx_{\alpha_1 + \alpha_2, 0} c$. -/
lemma ApproxIndistinguishableReal.trans_zero {α₁ α₂ a b c : ℝ}
    (hab : ApproxIndistinguishableReal α₁ 0 a b) (hbc : ApproxIndistinguishableReal α₂ 0 b c) :
    ApproxIndistinguishableReal (α₁ + α₂) 0 a c :=
  ⟨by simpa using le_exp_add_mul_add_of_le hab.1 hbc.1,
    by simpa [add_comm α₂ α₁] using le_exp_add_mul_add_of_le hbc.2 hab.2⟩

/-- One-step approximate composition on $\mathbb{R}$ for
$\alpha_1, \alpha_2, \beta_1, \beta_2 \ge 0$:
$a \approx_{\alpha_1, \beta_1} b$ and $b \approx_{\alpha_2, \beta_2} c$ imply
$a \approx_{\alpha_1 + \alpha_2, e^{\alpha_1 + \alpha_2} (\beta_1 + \beta_2)} c$. -/
lemma ApproxIndistinguishableReal.trans_approx {α₁ α₂ β₁ β₂ a b c : ℝ}
    (hab : ApproxIndistinguishableReal α₁ β₁ a b) (hbc : ApproxIndistinguishableReal α₂ β₂ b c)
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) :
    ApproxIndistinguishableReal (α₁ + α₂) (Real.exp (α₁ + α₂) * (β₁ + β₂)) a c := by
  have hle₁ : Real.exp α₁ ≤ Real.exp (α₁ + α₂) := Real.exp_le_exp.mpr (le_add_of_nonneg_right hα₂)
  have hle₂ : Real.exp α₂ ≤ Real.exp (α₁ + α₂) := Real.exp_le_exp.mpr (le_add_of_nonneg_left hα₁)
  have hle₀ : 1 ≤ Real.exp (α₁ + α₂) := Real.one_le_exp (add_nonneg hα₁ hα₂)
  refine ⟨?_, ?_⟩
  · linarith [hab.le_exp_add_mul_add hbc, mul_le_mul_of_nonneg_right hle₁ hβ₂,
      mul_le_mul_of_nonneg_right hle₀ hβ₁]
  · have hstep := hbc.symm.le_exp_add_mul_add hab.symm
    rw [add_comm α₂ α₁] at hstep
    linarith [mul_le_mul_of_nonneg_right hle₂ hβ₁, mul_le_mul_of_nonneg_right hle₀ hβ₂]

/-- Symmetric pointwise bound: $a \approx_{\alpha, \beta} b$ implies
$|a - b| \le (e^\alpha - 1) \min(a, b) + \beta$. -/
theorem ApproxIndistinguishableReal.abs_sub_le_min {α β a b : ℝ}
    (h : ApproxIndistinguishableReal α β a b) :
    |a - b| ≤ (Real.exp α - 1) * min a b + β := by
  rcases h with ⟨hab, hba⟩
  rcases le_total a b with hle | hge
  · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; linarith
  · rw [min_eq_right hge, abs_of_nonneg (sub_nonneg.mpr hge)]; linarith

/-- Asymmetric pointwise bound: for $\alpha \ge 0$, $a \approx_{\alpha, \beta} b$ implies
$|a - b| \le (e^\alpha - 1) a + \beta$. -/
lemma ApproxIndistinguishableReal.abs_sub_le {α β a b : ℝ}
    (h : ApproxIndistinguishableReal α β a b) (hα : 0 ≤ α) :
    |a - b| ≤ (Real.exp α - 1) * a + β :=
  le_trans h.abs_sub_le_min (add_le_add
    (mul_le_mul_of_nonneg_left (min_le_left a b) (sub_nonneg.mpr (Real.one_le_exp hα))) le_rfl)

/-- Positive witness: distinct nonnegative reals that are $(\log 2, 0)$-indistinguishable. -/
lemma exists_approxIndistinguishableReal :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a ≠ b ∧ ApproxIndistinguishableReal (Real.log 2) 0 a b := by
  refine ⟨1, 2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [approxIndistinguishableReal_iff, Real.exp_log (by norm_num)]
  constructor <;> norm_num

/-- Negative witness: for any $\alpha, \beta \in \mathbb{R}$, there exist $a, b \ge 0$ that are not
$(\alpha, \beta)$-indistinguishable. -/
lemma exists_not_approxIndistinguishableReal (α β : ℝ) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ¬ ApproxIndistinguishableReal α β a b := by
  refine ⟨max 0 β + 1, 0, add_nonneg (le_max_left 0 β) zero_le_one, le_rfl, ?_⟩
  rw [approxIndistinguishableReal_iff]
  rintro ⟨h1, _⟩
  linarith [le_max_right 0 β]

/-- Finite $\ell_1$ bound: if $\sum_{y \in Y} P(y) \le 1$ and $P(y) \approx_{\alpha, \beta} Q(y)$
for all $y \in Y$ ($\alpha \ge 0$), then
$\sum_{y \in Y} |P(y) - Q(y)| \le (e^\alpha - 1) + |Y| \beta$. -/
theorem ApproxIndistinguishableReal.sum_abs_sub_le {Y : Type*} [Fintype Y] {α β : ℝ}
    {P Q : Y → ℝ} (hα : 0 ≤ α) (hP_sum : ∑ y : Y, P y ≤ 1)
    (hPQ : ∀ y : Y, ApproxIndistinguishableReal α β (P y) (Q y)) :
    ∑ y : Y, |P y - Q y| ≤ (Real.exp α - 1) + (Fintype.card Y : ℝ) * β := by
  have hsum : ∑ y : Y, |P y - Q y| ≤ ∑ y : Y, ((Real.exp α - 1) * P y + β) :=
    Finset.sum_le_sum fun y _ ↦ (hPQ y).abs_sub_le hα
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  linarith [mul_le_mul_of_nonneg_left hP_sum (sub_nonneg.mpr (Real.one_le_exp hα))]

/-- Normalized discrete total variation bound (`ProbabilityTheory.finTvDist`): if
$\sum_{y \in Y} P(y) \le 1$ and $P(y) \approx_{\alpha, \beta} Q(y)$ for all $y \in Y$
($\alpha \ge 0$), then
$d_{\mathrm{TV}}(P, Q) \le \frac{1}{2}\bigl((e^\alpha - 1) + |Y| \beta\bigr)$. -/
theorem ApproxIndistinguishableReal.finTvDist_le {Y : Type*} [Fintype Y] {α β : ℝ}
    {P Q : Y → ℝ} (hα : 0 ≤ α) (hP_sum : ∑ y : Y, P y ≤ 1)
    (hPQ : ∀ y : Y, ApproxIndistinguishableReal α β (P y) (Q y)) :
    finTvDist P Q ≤ (1 / 2 : ℝ) * ((Real.exp α - 1) + (Fintype.card Y : ℝ) * β) := by
  rw [finTvDist_apply]
  exact mul_le_mul_of_nonneg_left
    (ApproxIndistinguishableReal.sum_abs_sub_le hα hP_sum hPQ) (by norm_num)

end RealIndistinguishability

/-! ### Measure-theoretic $(\alpha, \beta)$-indistinguishability, KL divergence, and TV bounds -/

section MeasureIndistinguishability

section GeneralMeasurableSpace

variable {Y : Type*} [MeasurableSpace Y]

/-- Two measures $P, Q$ on a measurable space $Y$ are $(\alpha, \beta)$-indistinguishable if both
are finite measures and $P(E) \approx_{\alpha, \beta} Q(E)$ for every measurable event $E$. -/
def IsApproxIndistinguishable (α β : ℝ) (P Q : Measure Y) : Prop :=
  P Set.univ ≠ ⊤ ∧ Q Set.univ ≠ ⊤ ∧
    ∀ E : Set Y, MeasurableSet E → ApproxIndistinguishableReal α β (P.real E) (Q.real E)

/-- Unfolding formula for `InformationTheory.IsApproxIndistinguishable`. -/
lemma isApproxIndistinguishable_def (α β : ℝ) (P Q : Measure Y) :
    IsApproxIndistinguishable α β P Q =
      (P Set.univ ≠ ⊤ ∧ Q Set.univ ≠ ⊤ ∧
        ∀ E : Set Y, MeasurableSet E → ApproxIndistinguishableReal α β (P.real E) (Q.real E)) := by
  rfl

/-- Characterization of `InformationTheory.IsApproxIndistinguishable`. -/
@[grind =] lemma isApproxIndistinguishable_iff (α β : ℝ) (P Q : Measure Y) :
    IsApproxIndistinguishable α β P Q ↔
      P Set.univ ≠ ⊤ ∧ Q Set.univ ≠ ⊤ ∧
        ∀ E : Set Y, MeasurableSet E → ApproxIndistinguishableReal α β (P.real E) (Q.real E) :=
  Iff.rfl

/-- Left finiteness projection from `InformationTheory.IsApproxIndistinguishable`. -/
lemma IsApproxIndistinguishable.measure_univ_ne_top_left {α β : ℝ} {P Q : Measure Y}
    (h : IsApproxIndistinguishable α β P Q) : P Set.univ ≠ ⊤ := h.1

/-- Right finiteness projection from `InformationTheory.IsApproxIndistinguishable`. -/
lemma IsApproxIndistinguishable.measure_univ_ne_top_right {α β : ℝ} {P Q : Measure Y}
    (h : IsApproxIndistinguishable α β P Q) : Q Set.univ ≠ ⊤ := h.2.1

/-- Left `IsFiniteMeasure` projection from `InformationTheory.IsApproxIndistinguishable`. -/
lemma IsApproxIndistinguishable.isFiniteMeasure_left {α β : ℝ} {P Q : Measure Y}
    (h : IsApproxIndistinguishable α β P Q) : IsFiniteMeasure P :=
  ⟨h.measure_univ_ne_top_left.lt_top⟩

/-- Right `IsFiniteMeasure` projection from `InformationTheory.IsApproxIndistinguishable`. -/
lemma IsApproxIndistinguishable.isFiniteMeasure_right {α β : ℝ} {P Q : Measure Y}
    (h : IsApproxIndistinguishable α β P Q) : IsFiniteMeasure Q :=
  ⟨h.measure_univ_ne_top_right.lt_top⟩

/-- Eventwise scalar indistinguishability projection from `IsApproxIndistinguishable`. -/
lemma IsApproxIndistinguishable.approxIndistinguishableReal {α β : ℝ} {P Q : Measure Y}
    (h : IsApproxIndistinguishable α β P Q) {E : Set Y} (hE : MeasurableSet E) :
    ApproxIndistinguishableReal α β (P.real E) (Q.real E) := h.2.2 E hE

/-- For finite measures $P, Q$, `IsApproxIndistinguishable` reduces to eventwise scalar
indistinguishability over all measurable sets $E \subseteq Y$. -/
@[grind =] lemma isApproxIndistinguishable_iff_forall (α β : ℝ) (P Q : Measure Y)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    IsApproxIndistinguishable α β P Q ↔
      ∀ E : Set Y, MeasurableSet E → ApproxIndistinguishableReal α β (P.real E) (Q.real E) := by
  simp [isApproxIndistinguishable_iff]

/-- An infinite Dirac atom $(\infty \cdot \delta_{y_0})$ is never
$(\alpha, \beta)$-indistinguishable
from any measure $Q$ (guarding the `Measure.real` totalized zero default at $\infty$). -/
lemma not_isApproxIndistinguishable_top_smul_dirac (α β : ℝ) (y₀ : Y) (Q : Measure Y) :
    ¬ IsApproxIndistinguishable α β ((⊤ : ℝ≥0∞) • Measure.dirac y₀) Q := by
  intro h
  have huniv := h.measure_univ_ne_top_left
  simp at huniv

/-- Symmetry of measure-theoretic $(\alpha, \beta)$-indistinguishability. -/
lemma IsApproxIndistinguishable.symm {α β : ℝ} {P Q : Measure Y}
    (h : IsApproxIndistinguishable α β P Q) : IsApproxIndistinguishable α β Q P :=
  ⟨h.2.1, h.1, fun E hE ↦ (h.2.2 E hE).symm⟩

/-- Symmetry equivalence:
$P \approx_{\alpha, \beta} Q \leftrightarrow Q \approx_{\alpha, \beta} P$. -/
lemma isApproxIndistinguishable_comm (α β : ℝ) (P Q : Measure Y) :
    IsApproxIndistinguishable α β P Q ↔ IsApproxIndistinguishable α β Q P :=
  ⟨IsApproxIndistinguishable.symm, IsApproxIndistinguishable.symm⟩

/-- Every finite measure $P$ on $Y$ is $(0, 0)$-indistinguishable from itself. -/
lemma isApproxIndistinguishable_zero_zero_refl (P : Measure Y) [IsFiniteMeasure P] :
    IsApproxIndistinguishable 0 0 P P :=
  ⟨measure_ne_top P Set.univ, measure_ne_top P Set.univ,
    fun E _ ↦ approxIndistinguishableReal_zero_zero_refl (P.real E)⟩

/-- Any two measures $P, Q$ on $Y$ that are $(0, 0)$-indistinguishable are equal. -/
lemma IsApproxIndistinguishable.eq_of_zero_zero {P Q : Measure Y}
    (h : IsApproxIndistinguishable 0 0 P Q) : P = Q := by
  have : IsFiniteMeasure P := h.isFiniteMeasure_left
  have : IsFiniteMeasure Q := h.isFiniteMeasure_right
  refine Measure.ext fun E hE ↦ ?_
  have hReal : P.real E = Q.real E :=
    (approxIndistinguishableReal_zero_zero_iff _ _).mp (h.approxIndistinguishableReal hE)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P E) (measure_ne_top Q E)).mp hReal

/-- For a finite measure $P$ and any measure $Q$, $P \approx_{0, 0} Q$ if and only if $P = Q$. -/
@[simp, grind =]
lemma isApproxIndistinguishable_zero_zero_iff {P Q : Measure Y} [IsFiniteMeasure P] :
    IsApproxIndistinguishable 0 0 P Q ↔ P = Q :=
  ⟨IsApproxIndistinguishable.eq_of_zero_zero,
    fun h ↦ h ▸ isApproxIndistinguishable_zero_zero_refl P⟩

/-- For any finite measure $P$ and $\alpha, \beta \ge 0$, $P \approx_{\alpha, \beta} P$. -/
lemma isApproxIndistinguishable_refl (P : Measure Y) [IsFiniteMeasure P] {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) : IsApproxIndistinguishable α β P P :=
  ⟨measure_ne_top P Set.univ, measure_ne_top P Set.univ,
    fun _ _ ↦ approxIndistinguishableReal_refl hα hβ measureReal_nonneg⟩

/-- Monotonicity in privacy parameters for `InformationTheory.IsApproxIndistinguishable`. -/
lemma IsApproxIndistinguishable.mono {α₁ α₂ β₁ β₂ : ℝ} {P Q : Measure Y}
    (h : IsApproxIndistinguishable α₁ β₁ P Q) (hα : α₁ ≤ α₂) (hβ : β₁ ≤ β₂) :
    IsApproxIndistinguishable α₂ β₂ P Q :=
  ⟨h.1, h.2.1, fun E hE ↦ (h.2.2 E hE).mono hα hβ measureReal_nonneg measureReal_nonneg⟩

/-- Pure transitivity: $P \approx_{\alpha_1, 0} Q$ and $Q \approx_{\alpha_2, 0} M$ imply
$P \approx_{\alpha_1 + \alpha_2, 0} M$. -/
lemma IsApproxIndistinguishable.trans_zero {α₁ α₂ : ℝ} {P Q M : Measure Y}
    (hPQ : IsApproxIndistinguishable α₁ 0 P Q) (hQM : IsApproxIndistinguishable α₂ 0 Q M) :
    IsApproxIndistinguishable (α₁ + α₂) 0 P M :=
  ⟨hPQ.1, hQM.2.1, fun E hE ↦ (hPQ.2.2 E hE).trans_zero (hQM.2.2 E hE)⟩

/-- One-step approximate transitivity for measures with
$\alpha_1, \alpha_2, \beta_1, \beta_2 \ge 0$. -/
lemma IsApproxIndistinguishable.trans_approx {α₁ α₂ β₁ β₂ : ℝ} {P Q M : Measure Y}
    (hPQ : IsApproxIndistinguishable α₁ β₁ P Q) (hQM : IsApproxIndistinguishable α₂ β₂ Q M)
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) :
    IsApproxIndistinguishable (α₁ + α₂) (Real.exp (α₁ + α₂) * (β₁ + β₂)) P M :=
  ⟨hPQ.1, hQM.2.1, fun E hE ↦ (hPQ.2.2 E hE).trans_approx (hQM.2.2 E hE) hα₁ hα₂ hβ₁ hβ₂⟩

/-- Measurable post-processing invariance: if $P \approx_{\alpha, \beta} Q$ on $Y$ and
$f : Y \to Y'$ is measurable, then $f_* P \approx_{\alpha, \beta} f_* Q$ on $Y'$. -/
lemma IsApproxIndistinguishable.map {Y' : Type*} [MeasurableSpace Y'] {α β : ℝ} {P Q : Measure Y}
    (h : IsApproxIndistinguishable α β P Q) {f : Y → Y'} (hf : Measurable f) :
    IsApproxIndistinguishable α β (P.map f) (Q.map f) := by
  refine ⟨?_, ?_, fun E hE ↦ ?_⟩
  · rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ]
    exact h.measure_univ_ne_top_left
  · rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ]
    exact h.measure_univ_ne_top_right
  · rw [map_measureReal_apply hf hE, map_measureReal_apply hf hE]
    exact h.approxIndistinguishableReal (hf hE)

/-- Positive witness: on any nontrivial measurable space $Y$ with measurable singletons, there exist
two distinct probability measures $P \neq Q$ that are $(\log 2, 0)$-indistinguishable. -/
lemma exists_isApproxIndistinguishable [Nontrivial Y] [MeasurableSingletonClass Y] :
    ∃ P Q : Measure Y, IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ P ≠ Q ∧
      IsApproxIndistinguishable (Real.log 2) 0 P Q := by
  classical
  obtain ⟨y₀, y₁, hy⟩ := exists_pair_ne Y
  let mix (a b : ℝ) : Measure Y :=
    ENNReal.ofReal a • Measure.dirac y₀ + ENNReal.ofReal b • Measure.dirac y₁
  have hprob {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      IsProbabilityMeasure (mix a b) := by
    refine ⟨?_⟩
    simp only [mix, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  have hreal {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {E : Set Y} (hE : MeasurableSet E) :
      (mix a b).real E = (if y₀ ∈ E then a else 0) + (if y₁ ∈ E then b else 0) := by
    rw [measureReal_def, add_apply, smul_apply, smul_apply, Measure.dirac_apply' y₀ hE,
      Measure.dirac_apply' y₁ hE, smul_eq_mul, smul_eq_mul]
    by_cases h0 : y₀ ∈ E <;> by_cases h1 : y₁ ∈ E <;>
      simp [h0, h1, ENNReal.toReal_add, ha, hb]
  have hP : IsProbabilityMeasure (mix (2 / 3) (1 / 3)) :=
    hprob (by norm_num) (by norm_num) (by norm_num)
  have hQ : IsProbabilityMeasure (mix (1 / 3) (2 / 3)) :=
    hprob (by norm_num) (by norm_num) (by norm_num)
  refine ⟨mix (2 / 3) (1 / 3), mix (1 / 3) (2 / 3), hP, hQ, fun hEq ↦ ?_, ?_⟩
  · have hval : (mix (2 / 3) (1 / 3)).real {y₀} = (mix (1 / 3) (2 / 3)).real {y₀} :=
      congrArg (fun μ : Measure Y ↦ μ.real {y₀}) hEq
    rw [hreal (by norm_num) (by norm_num) (MeasurableSet.singleton y₀),
      hreal (by norm_num) (by norm_num) (MeasurableSet.singleton y₀)] at hval
    simp [hy.symm] at hval
    norm_num at hval
  · rw [isApproxIndistinguishable_iff_forall]
    intro E hE
    rw [approxIndistinguishableReal_iff, Real.exp_log (by norm_num),
      hreal (by norm_num) (by norm_num) hE, hreal (by norm_num) (by norm_num) hE]
    by_cases h0 : y₀ ∈ E <;> by_cases h1 : y₁ ∈ E <;>
      simp only [h0, h1, ↓reduceIte] <;> norm_num

/-- Negative witness: on any nontrivial measurable space $Y$ with measurable singletons, for every
$\alpha \in \mathbb{R}$ and $\beta < 1$, there exist two probability measures on $Y$ that are not
$(\alpha, \beta)$-indistinguishable. -/
lemma exists_not_isApproxIndistinguishable [Nontrivial Y] [MeasurableSingletonClass Y]
    (α : ℝ) {β : ℝ} (hβ : β < 1) :
    ∃ P Q : Measure Y, IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      ¬ IsApproxIndistinguishable α β P Q := by
  obtain ⟨y₀, y₁, hy⟩ := exists_pair_ne Y
  refine ⟨Measure.dirac y₀, Measure.dirac y₁, inferInstance, inferInstance, fun h ↦ ?_⟩
  have hE := (h.approxIndistinguishableReal (MeasurableSet.singleton y₀)).1
  simp [hy.symm] at hE
  linarith

/-- Pure $(\alpha, 0)$-indistinguishability implies the measure inequality $P \le e^\alpha Q$. -/
theorem IsApproxIndistinguishable.le_smul {α : ℝ} {P Q : Measure Y}
    (h : IsApproxIndistinguishable α 0 P Q) : P ≤ ENNReal.ofReal (Real.exp α) • Q := by
  have : IsFiniteMeasure P := h.isFiniteMeasure_left
  have : IsFiniteMeasure Q := h.isFiniteMeasure_right
  rw [Measure.le_iff]
  intro E hE
  have hle : P.real E ≤ Real.exp α * Q.real E := by simpa using (h.approxIndistinguishableReal hE).1
  have hofReal := ENNReal.ofReal_le_ofReal hle
  rwa [ofReal_measureReal, ENNReal.ofReal_mul (Real.exp_nonneg α), ofReal_measureReal,
    ← smul_eq_mul, ← smul_apply] at hofReal

/-- Pure $(\alpha, 0)$-indistinguishability implies absolute continuity $P \ll Q$. -/
theorem IsApproxIndistinguishable.absolutelyContinuous {α : ℝ} {P Q : Measure Y}
    (h : IsApproxIndistinguishable α 0 P Q) : P ≪ Q :=
  Measure.AbsolutelyContinuous.mk fun E _ hQE ↦
    nonpos_iff_eq_zero.mp ((h.le_smul E).trans (by simp [hQE]))

/-- Pure $(\alpha, 0)$-indistinguishability between probability measures forces $\alpha \ge 0$. -/
lemma IsApproxIndistinguishable.nonneg_of_zero {α : ℝ} {P Q : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : IsApproxIndistinguishable α 0 P Q) : 0 ≤ α := by
  have huniv := (h.approxIndistinguishableReal MeasurableSet.univ).1
  simp only [probReal_univ, mul_one, add_zero] at huniv
  simpa using Real.log_nonneg huniv

/-- Pure $(\alpha, 0)$-indistinguishability implies the $P$-almost-everywhere Radon--Nikodym
upper bound $\frac{dP}{dQ} \le e^\alpha$ in $[0, \infty]$. -/
theorem IsApproxIndistinguishable.ae_rnDeriv_le_exp {α : ℝ} {P Q : Measure Y}
    (h : IsApproxIndistinguishable α 0 P Q) :
    ∀ᵐ y ∂P, P.rnDeriv Q y ≤ ENNReal.ofReal (Real.exp α) := by
  have : IsFiniteMeasure Q := h.isFiniteMeasure_right
  refine h.absolutelyContinuous.ae_le
    (ae_le_of_forall_setLIntegral_le_of_sigmaFinite (P.measurable_rnDeriv Q) fun s _ _ ↦ ?_)
  calc
    ∫⁻ y in s, P.rnDeriv Q y ∂Q ≤ P s := Measure.setLIntegral_rnDeriv_le s
    _ ≤ (ENNReal.ofReal (Real.exp α) • Q) s := h.le_smul s
    _ = ∫⁻ _ in s, ENNReal.ofReal (Real.exp α) ∂Q := by simp [smul_eq_mul]

/-- Pure $(\alpha, 0)$-indistinguishability implies the $P$-almost-everywhere Radon--Nikodym
lower bound $e^{-\alpha} \le \frac{dP}{dQ}$ in $[0, \infty]$. -/
theorem IsApproxIndistinguishable.ae_exp_neg_le_rnDeriv {α : ℝ} {P Q : Measure Y}
    (h : IsApproxIndistinguishable α 0 P Q) :
    ∀ᵐ y ∂P, ENNReal.ofReal (Real.exp (-α)) ≤ P.rnDeriv Q y := by
  have : IsFiniteMeasure P := h.isFiniteMeasure_left
  have : IsFiniteMeasure Q := h.isFiniteMeasure_right
  filter_upwards [h.absolutelyContinuous h.symm.ae_rnDeriv_le_exp,
    Measure.inv_rnDeriv' h.absolutelyContinuous] with y hy hinv
  rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos α), ← hinv]
  exact ENNReal.inv_le_inv.mpr hy

/-- Pure $(\alpha, 0)$-indistinguishability implies the two-sided $P$-almost-everywhere
Radon--Nikodym derivative bound $e^{-\alpha} \le \frac{dP}{dQ} \le e^\alpha$ in $[0, \infty]$. -/
theorem IsApproxIndistinguishable.ae_exp_neg_le_rnDeriv_and_le_exp {α : ℝ} {P Q : Measure Y}
    (h : IsApproxIndistinguishable α 0 P Q) :
    ∀ᵐ y ∂P, ENNReal.ofReal (Real.exp (-α)) ≤ P.rnDeriv Q y ∧
      P.rnDeriv Q y ≤ ENNReal.ofReal (Real.exp α) :=
  h.ae_exp_neg_le_rnDeriv.and h.ae_rnDeriv_le_exp

/-- Pure $(\alpha, 0)$-indistinguishability implies that the real-valued Radon--Nikodym
derivative satisfies $\frac{dP}{dQ}(y) \in [e^{-\alpha}, e^\alpha]$ for $P$-almost every $y$. -/
theorem IsApproxIndistinguishable.ae_toReal_rnDeriv_mem_Icc {α : ℝ} {P Q : Measure Y}
    (h : IsApproxIndistinguishable α 0 P Q) :
    ∀ᵐ y ∂P, (P.rnDeriv Q y).toReal ∈ Set.Icc (Real.exp (-α)) (Real.exp α) := by
  filter_upwards [h.ae_exp_neg_le_rnDeriv_and_le_exp] with y ⟨hlow, hhigh⟩
  have hne_top : P.rnDeriv Q y ≠ ⊤ := (lt_of_le_of_lt hhigh ENNReal.ofReal_lt_top).ne
  refine ⟨?_, ?_⟩
  · simpa [ENNReal.toReal_ofReal (Real.exp_nonneg (-α))] using ENNReal.toReal_mono hne_top hlow
  · simpa [ENNReal.toReal_ofReal (Real.exp_nonneg α)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hhigh

/-- Pure $(\alpha, 0)$-indistinguishability bounds the log-likelihood ratio by
$\bigl|\ln \frac{dP}{dQ}(y)\bigr| \le \alpha$ for $P$-almost every $y$. -/
lemma IsApproxIndistinguishable.ae_abs_llr_le {α : ℝ} {P Q : Measure Y}
    (h : IsApproxIndistinguishable α 0 P Q) : ∀ᵐ y ∂P, |llr P Q y| ≤ α := by
  filter_upwards [h.ae_toReal_rnDeriv_mem_Icc] with y ⟨hlow, hhigh⟩
  have hpos : 0 < (P.rnDeriv Q y).toReal := (Real.exp_pos (-α)).trans_le hlow
  rw [llr_def, abs_le]
  exact ⟨(Real.log_exp (-α)).symm.trans_le (Real.log_le_log (Real.exp_pos (-α)) hlow),
    (Real.log_le_log hpos hhigh).trans_eq (Real.log_exp α)⟩

/-- Pure $(\alpha, 0)$-indistinguishability implies $P$-integrability of `MeasureTheory.llr P Q`. -/
theorem IsApproxIndistinguishable.integrable_llr {α : ℝ} {P Q : Measure Y}
    (h : IsApproxIndistinguishable α 0 P Q) : Integrable (llr P Q) P := by
  have : IsFiniteMeasure P := h.isFiniteMeasure_left
  have : IsFiniteMeasure Q := h.isFiniteMeasure_right
  exact TauCeti.integrable_llr_of_ae_le h.absolutelyContinuous (integrable_const α)
    (h.ae_abs_llr_le.mono fun _ hy ↦ (abs_le.mp hy).2)

/-- Pure $(\alpha, 0)$-indistinguishability between probability measures $P$ and $Q$ implies
$0 \le \int_Y \ln \frac{dP}{dQ}(y)\, dP(y)$. -/
theorem IsApproxIndistinguishable.integral_llr_nonneg {α : ℝ} {P Q : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : IsApproxIndistinguishable α 0 P Q) : 0 ≤ ∫ y, llr P Q y ∂P := by
  simpa [probReal_univ] using
    integral_llr_add_sub_measure_univ_nonneg h.absolutelyContinuous h.integrable_llr

/-- Pure $(\alpha, 0)$-indistinguishability for a probability measure $P$ bounds the real
Kullback--Leibler integral above by $\int_Y \ln \frac{dP}{dQ}(y)\, dP(y) \le \alpha$. -/
theorem IsApproxIndistinguishable.integral_llr_le {α : ℝ} {P Q : Measure Y}
    [IsProbabilityMeasure P] (h : IsApproxIndistinguishable α 0 P Q) :
    ∫ y, llr P Q y ∂P ≤ α :=
  (integral_mono_ae h.integrable_llr (integrable_const α)
    (h.ae_abs_llr_le.mono fun _ hy ↦ (abs_le.mp hy).2)).trans_eq (by simp)

/-- Pure $(\alpha, 0)$-indistinguishability between probability measures $P$ and $Q$ bounds their
Kullback--Leibler divergence by $\mathrm{KL}(P \Vert Q) \le \alpha$ in $[0, \infty]$. -/
theorem IsApproxIndistinguishable.klDiv_le {α : ℝ} {P Q : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : IsApproxIndistinguishable α 0 P Q) : klDiv P Q ≤ ENNReal.ofReal α := by
  rw [klDiv_of_ac_of_integrable h.absolutelyContinuous h.integrable_llr]
  simp only [probReal_univ, add_sub_cancel_right]
  exact ENNReal.ofReal_le_ofReal h.integral_llr_le

/-- Pure $(\alpha, 0)$-indistinguishability ensures $\mathrm{KL}(P \Vert Q) \neq \infty$. -/
lemma IsApproxIndistinguishable.klDiv_ne_top {α : ℝ} {P Q : Measure Y}
    (h : IsApproxIndistinguishable α 0 P Q) : klDiv P Q ≠ ⊤ :=
  InformationTheory.klDiv_ne_top h.absolutelyContinuous h.integrable_llr

/-- Pure $(\alpha, 0)$-indistinguishability between probability measures $P$ and $Q$ bounds
$(\mathrm{KL}(P \Vert Q)).\mathrm{toReal} \le \alpha$. -/
theorem IsApproxIndistinguishable.toReal_klDiv_le {α : ℝ} {P Q : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : IsApproxIndistinguishable α 0 P Q) : (klDiv P Q).toReal ≤ α := by
  rw [toReal_klDiv_of_measure_eq h.absolutelyContinuous (by simp)]
  exact h.integral_llr_le

/-- Dimension-free total variation bound: if probability measures $P, Q$ on $Y$ satisfy
$P \approx_{\alpha, \beta} Q$ with $\alpha, \beta \ge 0$, then
$\mathrm{tvDist}(P, Q) \le 2 \bigl((e^\alpha - 1) + \beta\bigr)$. -/
theorem IsApproxIndistinguishable.tvDist_le {α β : ℝ} {P Q : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : IsApproxIndistinguishable α β P Q) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    MeasureTheory.tvDist P Q ≤ 2 * ((Real.exp α - 1) + β) := by
  set c : ℝ := (Real.exp α - 1) + β
  have hexp : 0 ≤ Real.exp α - 1 := sub_nonneg.mpr (Real.one_le_exp hα)
  have hc : 0 ≤ c := add_nonneg hexp hβ
  have hetv : etvDist P Q ≤ 2 * ENNReal.ofReal c := by
    rw [etvDist_le_two_mul_iff (by simp)]
    intro A hA
    have hQA : Q.real A ≤ 1 := (measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ
    have hPA : P.real A ≤ Q.real A + c := by
      linarith [(h.approxIndistinguishableReal hA).1, mul_le_mul_of_nonneg_left hQA hexp]
    have hofReal := ENNReal.ofReal_le_ofReal hPA
    rwa [ofReal_measureReal, ENNReal.ofReal_add measureReal_nonneg hc, ofReal_measureReal]
      at hofReal
  have htop : (2 : ℝ≥0∞) * ENNReal.ofReal c ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  calc
    MeasureTheory.tvDist P Q = (etvDist P Q).toReal := rfl
    _ ≤ (2 * ENNReal.ofReal c).toReal := ENNReal.toReal_mono htop hetv
    _ = 2 * c := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hc]

/-- Singleton $\ell_1$ bound on a finite measurable space $Y$ with measurable singletons: for a
probability measure $P$ and $\alpha \ge 0$, $P \approx_{\alpha, \beta} Q$ implies
$\sum_{y \in Y} |P(\{y\}) - Q(\{y\})| \le (e^\alpha - 1) + |Y| \beta$. -/
theorem IsApproxIndistinguishable.sum_abs_measureReal_singleton_sub_le
    [Fintype Y] [MeasurableSingletonClass Y] {α β : ℝ} {P Q : Measure Y} [IsProbabilityMeasure P]
    (hPQ : IsApproxIndistinguishable α β P Q) (hα : 0 ≤ α) :
    ∑ y : Y, |P.real {y} - Q.real {y}| ≤ (Real.exp α - 1) + (Fintype.card Y : ℝ) * β :=
  ApproxIndistinguishableReal.sum_abs_sub_le hα
    (by rw [MeasureTheory.sum_measureReal_singleton, Finset.coe_univ, probReal_univ])
    fun y ↦ hPQ.approxIndistinguishableReal (MeasurableSet.singleton y)

/-- Singleton `ProbabilityTheory.finTvDist` bound on a finite measurable space $Y$ with measurable
singletons: for a probability measure $P$ and $\alpha \ge 0$, $P \approx_{\alpha, \beta} Q$ implies
$d_{\mathrm{TV}}(y \mapsto P(\{y\}), y \mapsto Q(\{y\})) \le
\frac{1}{2}\bigl((e^\alpha - 1) + |Y| \beta\bigr)$. -/
theorem IsApproxIndistinguishable.finTvDist_measureReal_singleton_le
    [Fintype Y] [MeasurableSingletonClass Y] {α β : ℝ} {P Q : Measure Y} [IsProbabilityMeasure P]
    (hPQ : IsApproxIndistinguishable α β P Q) (hα : 0 ≤ α) :
    finTvDist (fun y ↦ P.real {y}) (fun y ↦ Q.real {y}) ≤
      (1 / 2 : ℝ) * ((Real.exp α - 1) + (Fintype.card Y : ℝ) * β) :=
  ApproxIndistinguishableReal.finTvDist_le hα
    (by rw [MeasureTheory.sum_measureReal_singleton, Finset.coe_univ, probReal_univ])
    fun y ↦ hPQ.approxIndistinguishableReal (MeasurableSet.singleton y)

end GeneralMeasurableSpace

/-- Non-tautology witness on `Bool`: $\delta_{\mathrm{true}}$ and $\delta_{\mathrm{false}}$ are not
$(0, 0)$-indistinguishable. -/
lemma not_isApproxIndistinguishable_dirac_bool_zero_zero :
    ¬ IsApproxIndistinguishable 0 0 (Measure.dirac true) (Measure.dirac false) := by
  intro h
  have hE := h.approxIndistinguishableReal (MeasurableSet.singleton true)
  rw [approxIndistinguishableReal_zero_zero_iff] at hE
  simp at hE

end MeasureIndistinguishability

/-! ### Dataset Hamming adjacency and measure-theoretic differential privacy -/

section DatasetAdjacency

section GeneralSampleSize

variable {Z : Type*} {n : ℕ}

/-- Two $n$-sample datasets $S, S' : \mathrm{Fin}\,n \to Z$ are adjacent if they agree on all
coordinates outside a single index $i_0$. -/
def AdjacentDatasets (S S' : Fin n → Z) : Prop :=
  ∃ i₀ : Fin n, ∀ i : Fin n, i ≠ i₀ → S i = S' i

/-- Unfolding formula for `InformationTheory.AdjacentDatasets`. -/
lemma adjacentDatasets_def (S S' : Fin n → Z) :
    AdjacentDatasets S S' = (∃ i₀ : Fin n, ∀ i : Fin n, i ≠ i₀ → S i = S' i) := by rfl

/-- Characterization of `InformationTheory.AdjacentDatasets`. -/
@[simp, grind =] lemma adjacentDatasets_iff (S S' : Fin n → Z) :
    AdjacentDatasets S S' ↔ ∃ i₀ : Fin n, ∀ i : Fin n, i ≠ i₀ → S i = S' i := Iff.rfl

/-- Two $n$-sample datasets $S, S' : \mathrm{Fin}\,n \to Z$ have Hamming distance $1$ if they
differ at a single coordinate $i_0$ and agree on all other coordinates. -/
def HammingDistOne (S S' : Fin n → Z) : Prop :=
  ∃ i₀ : Fin n, S i₀ ≠ S' i₀ ∧ ∀ i : Fin n, i ≠ i₀ → S i = S' i

/-- Unfolding formula for `InformationTheory.HammingDistOne`. -/
lemma hammingDistOne_def (S S' : Fin n → Z) :
    HammingDistOne S S' = (∃ i₀ : Fin n, S i₀ ≠ S' i₀ ∧ ∀ i : Fin n, i ≠ i₀ → S i = S' i) := by rfl

/-- Characterization of `InformationTheory.HammingDistOne`. -/
@[simp, grind =] lemma hammingDistOne_iff (S S' : Fin n → Z) :
    HammingDistOne S S' ↔ ∃ i₀ : Fin n, S i₀ ≠ S' i₀ ∧ ∀ i : Fin n, i ≠ i₀ → S i = S' i := Iff.rfl

/-- Bridge equating `InformationTheory.HammingDistOne` with `hammingDist S S' = 1`. -/
lemma hammingDistOne_iff_hammingDist_eq_one [DecidableEq Z] {S S' : Fin n → Z} :
    HammingDistOne S S' ↔ hammingDist S S' = 1 := by
  simp only [HammingDistOne, hammingDist, Finset.card_eq_one, Finset.eq_singleton_iff_unique_mem,
    Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  refine exists_congr fun i₀ ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  tauto

/-- Any pair of adjacent datasets has Hamming distance at most $1$. -/
lemma hammingDist_le_one_of_adjacentDatasets [DecidableEq Z] {S S' : Fin n → Z}
    (h : AdjacentDatasets S S') : hammingDist S S' ≤ 1 := by
  rcases h with ⟨i₀, hEq⟩
  rw [hammingDist, Finset.card_le_one]
  intro i hi j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  by_contra hij
  by_cases hi₀ : i = i₀
  · subst hi₀; exact hj (hEq j (Ne.symm hij))
  · exact hi (hEq i hi₀)

/-- Bridge equating `AdjacentDatasets` with `hammingDist S S' ≤ 1` when $n > 0$. -/
lemma adjacentDatasets_iff_hammingDist_le_one [DecidableEq Z] [NeZero n] {S S' : Fin n → Z} :
    AdjacentDatasets S S' ↔ hammingDist S S' ≤ 1 := by
  refine ⟨hammingDist_le_one_of_adjacentDatasets, fun h ↦ ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
  · rw [hammingDist_eq_zero] at h0
    subst h0
    exact ⟨0, fun _ _ ↦ rfl⟩
  · obtain ⟨i₀, _, hEq⟩ := hammingDistOne_iff_hammingDist_eq_one.mpr h1
    exact ⟨i₀, hEq⟩

/-- Datasets at Hamming distance $1$ are adjacent. -/
lemma HammingDistOne.adjacentDatasets {S S' : Fin n → Z} (h : HammingDistOne S S') :
    AdjacentDatasets S S' := by
  rcases h with ⟨i₀, _, hEq⟩
  exact ⟨i₀, hEq⟩

/-- Datasets at Hamming distance $1$ are distinct. -/
lemma HammingDistOne.ne {S S' : Fin n → Z} (h : HammingDistOne S S') : S ≠ S' := by
  rcases h with ⟨i₀, hNe, _⟩
  exact fun hEq ↦ hNe (congr_fun hEq i₀)

/-- No dataset has Hamming distance $1$ from itself. -/
lemma not_hammingDistOne_self (S : Fin n → Z) : ¬ HammingDistOne S S := fun h ↦ h.ne rfl

/-- Any two adjacent datasets are either identical or at Hamming distance $1$. -/
lemma AdjacentDatasets.eq_or_hammingDistOne {S S' : Fin n → Z} (h : AdjacentDatasets S S') :
    S = S' ∨ HammingDistOne S S' := by
  rcases h with ⟨i₀, hEq⟩
  by_cases hSame : S i₀ = S' i₀
  · left
    ext i
    by_cases hi : i = i₀
    · exact hi ▸ hSame
    · exact hEq i hi
  · exact Or.inr ⟨i₀, hSame, hEq⟩

/-- Symmetry of `InformationTheory.AdjacentDatasets`. -/
lemma AdjacentDatasets.symm {S S' : Fin n → Z} (h : AdjacentDatasets S S') :
    AdjacentDatasets S' S := by
  rcases h with ⟨i₀, hEq⟩
  exact ⟨i₀, fun i hi ↦ (hEq i hi).symm⟩

/-- Symmetry of `InformationTheory.HammingDistOne`. -/
lemma HammingDistOne.symm {S S' : Fin n → Z} (h : HammingDistOne S S') :
    HammingDistOne S' S := by
  rcases h with ⟨i₀, hNe, hEq⟩
  exact ⟨i₀, hNe.symm, fun i hi ↦ (hEq i hi).symm⟩

/-- Reflexivity of `InformationTheory.AdjacentDatasets` when $n > 0$. -/
lemma adjacentDatasets_refl [NeZero n] (S : Fin n → Z) : AdjacentDatasets S S :=
  ⟨0, fun _ _ ↦ rfl⟩

/-- Updating a dataset at a single coordinate $i_0$ produces an adjacent dataset. -/
lemma adjacentDatasets_update (S : Fin n → Z) (i₀ : Fin n) (z : Z) :
    AdjacentDatasets S (Function.update S i₀ z) := by
  classical
  exact ⟨i₀, fun i hi ↦ (Function.update_of_ne hi z S).symm⟩

/-- Updating a dataset at $i_0$ with $z \neq S(i_0)$ produces a dataset at Hamming distance $1$. -/
lemma hammingDistOne_update {S : Fin n → Z} {i₀ : Fin n} {z : Z} (hz : S i₀ ≠ z) :
    HammingDistOne S (Function.update S i₀ z) := by
  classical
  exact ⟨i₀, by simpa using hz, fun i hi ↦ (Function.update_of_ne hi z S).symm⟩

/-- Non-vacuity witness: on any nontrivial domain $Z$ with $n > 0$, there exist two datasets at
Hamming distance $1$. -/
lemma exists_hammingDistOne [NeZero n] [Nontrivial Z] :
    ∃ S S' : Fin n → Z, HammingDistOne S S' := by
  classical
  obtain ⟨z₁, z₂, hz⟩ := exists_pair_ne Z
  exact ⟨fun _ ↦ z₁, Function.update (fun _ ↦ z₁) 0 z₂, hammingDistOne_update hz⟩

end GeneralSampleSize

/-- Non-tautology witness: on $2$ samples, distinct constant datasets are not adjacent. -/
lemma not_adjacentDatasets_const_of_ne {Z : Type*} {z₁ z₂ : Z} (hz : z₁ ≠ z₂) :
    ¬ AdjacentDatasets (fun (_ : Fin 2) ↦ z₁) (fun (_ : Fin 2) ↦ z₂) := by
  rintro ⟨i₀, hEq⟩
  by_cases h0 : (0 : Fin 2) = i₀
  · have h1 : (1 : Fin 2) ≠ i₀ := by rw [← h0]; decide
    exact hz (hEq 1 h1)
  · exact hz (hEq 0 h0)

end DatasetAdjacency

section MeasureDifferentialPrivacy

section RelApproxDP

variable {D Y : Type*} [MeasurableSpace Y]

/-- A randomized mechanism $M : D \to \mathrm{Measure}\,Y$ is relationally
$(\alpha, \beta)$-differentially private with respect to a binary adjacency relation
$\mathrm{Adj}$ on $D$ if $M(x) \approx_{\alpha, \beta} M(x')$ whenever $\mathrm{Adj}(x, x')$. -/
@[expose] def IsRelApproxDP (Adj : D → D → Prop) (M : D → Measure Y) (α β : ℝ) : Prop :=
  ∀ ⦃x x' : D⦄, Adj x x' → IsApproxIndistinguishable α β (M x) (M x')

/-- Unfolding formula for `InformationTheory.IsRelApproxDP`. -/
lemma isRelApproxDP_def (Adj : D → D → Prop) (M : D → Measure Y) (α β : ℝ) :
    IsRelApproxDP Adj M α β =
      (∀ ⦃x x' : D⦄, Adj x x' → IsApproxIndistinguishable α β (M x) (M x')) := by
  rfl

/-- Characterization of `InformationTheory.IsRelApproxDP`. -/
@[grind =]
lemma isRelApproxDP_iff {Adj : D → D → Prop} {M : D → Measure Y} {α β : ℝ} :
    IsRelApproxDP Adj M α β ↔
      ∀ ⦃x x' : D⦄, Adj x x' → IsApproxIndistinguishable α β (M x) (M x') :=
  Iff.rfl

/-- Monotonicity in privacy parameters for `InformationTheory.IsRelApproxDP`. -/
lemma IsRelApproxDP.mono {Adj : D → D → Prop} {M : D → Measure Y} {α₁ α₂ β₁ β₂ : ℝ}
    (h : IsRelApproxDP Adj M α₁ β₁) (hα : α₁ ≤ α₂) (hβ : β₁ ≤ β₂) :
    IsRelApproxDP Adj M α₂ β₂ :=
  fun _ _ hAdj ↦ (h hAdj).mono hα hβ

/-- Contravariance of `InformationTheory.IsRelApproxDP` in the adjacency relation. -/
lemma IsRelApproxDP.anti_rel {Adj₁ Adj₂ : D → D → Prop} {M : D → Measure Y} {α β : ℝ}
    (h : IsRelApproxDP Adj₂ M α β) (hrel : ∀ ⦃x x' : D⦄, Adj₁ x x' → Adj₂ x x') :
    IsRelApproxDP Adj₁ M α β :=
  fun _ _ hAdj ↦ h (hrel hAdj)

/-- Any input-independent finite-measure mechanism is relationally $(0, 0)$-private. -/
lemma isRelApproxDP_const (Adj : D → D → Prop) (P : Measure Y) [IsFiniteMeasure P] :
    IsRelApproxDP Adj (fun _ ↦ P) 0 0 :=
  fun _ _ _ ↦ isApproxIndistinguishable_zero_zero_refl P

/-- Any input-independent finite-measure mechanism is relationally $(\alpha, \beta)$-private
whenever $\alpha, \beta \ge 0$. -/
lemma isRelApproxDP_const_of_nonneg (Adj : D → D → Prop) (P : Measure Y) [IsFiniteMeasure P]
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    IsRelApproxDP Adj (fun _ ↦ P) α β :=
  (isRelApproxDP_const Adj P).mono hα hβ

/-- Measurable post-processing invariance for `InformationTheory.IsRelApproxDP`. -/
theorem IsRelApproxDP.map {Y' : Type*} [MeasurableSpace Y'] {Adj : D → D → Prop}
    {M : D → Measure Y} {α β : ℝ} (h : IsRelApproxDP Adj M α β) {f : Y → Y'}
    (hf : Measurable f) :
    IsRelApproxDP Adj (fun x ↦ (M x).map f) α β :=
  fun _ _ hAdj ↦ (h hAdj).map hf

/-- Under a symmetric adjacency relation and finite output measures, `IsRelApproxDP` is
equivalent to the one-sided measurable-event inequality
$M(x)(E) \le e^\alpha M(x')(E) + \beta$. -/
theorem isRelApproxDP_iff_forall_measurableSet {Adj : D → D → Prop}
    (hSymm : ∀ ⦃x x' : D⦄, Adj x x' → Adj x' x)
    (M : D → Measure Y) [∀ x, IsFiniteMeasure (M x)] (α β : ℝ) :
    IsRelApproxDP Adj M α β ↔
      ∀ ⦃x x' : D⦄, Adj x x' → ∀ E : Set Y, MeasurableSet E →
        (M x).real E ≤ Real.exp α * (M x').real E + β := by
  refine ⟨fun h _ _ hAdj E hE ↦ ((h hAdj).approxIndistinguishableReal hE).le_exp_mul_add_left,
    fun h x x' hAdj ↦ ?_⟩
  rw [isApproxIndistinguishable_iff_forall]
  exact fun E hE ↦ ⟨h hAdj E hE, h (hSymm hAdj) E hE⟩

end RelApproxDP

section MeasureRule

variable {Z Y : Type*} [MeasurableSpace Y] {n : ℕ}

/-- A learning rule $A : (\mathrm{Fin}\,n \to Z) \to \mathrm{Measure}\,Y$ is
$(\alpha, \beta)$-differentially private if $A(S) \approx_{\alpha, \beta} A(S')$ for all adjacent
datasets $S, S'$. -/
def IsDifferentiallyPrivate (A : (Fin n → Z) → Measure Y) (α β : ℝ) : Prop :=
  ∀ S S' : Fin n → Z, AdjacentDatasets S S' → IsApproxIndistinguishable α β (A S) (A S')

/-- Unfolding formula for `InformationTheory.IsDifferentiallyPrivate`. -/
lemma isDifferentiallyPrivate_def (A : (Fin n → Z) → Measure Y) (α β : ℝ) :
    IsDifferentiallyPrivate A α β =
      (∀ S S' : Fin n → Z, AdjacentDatasets S S' → IsApproxIndistinguishable α β (A S) (A S')) :=
  by rfl

/-- Characterization of `InformationTheory.IsDifferentiallyPrivate`. -/
@[simp, grind =] lemma isDifferentiallyPrivate_iff (A : (Fin n → Z) → Measure Y) (α β : ℝ) :
    IsDifferentiallyPrivate A α β ↔
      ∀ S S' : Fin n → Z, AdjacentDatasets S S' → IsApproxIndistinguishable α β (A S) (A S') :=
  Iff.rfl

/-- Monotonicity in privacy parameters for `InformationTheory.IsDifferentiallyPrivate`. -/
lemma IsDifferentiallyPrivate.mono {A : (Fin n → Z) → Measure Y} {α₁ α₂ β₁ β₂ : ℝ}
    (h : IsDifferentiallyPrivate A α₁ β₁) (hα : α₁ ≤ α₂) (hβ : β₁ ≤ β₂) :
    IsDifferentiallyPrivate A α₂ β₂ :=
  fun S S' hAdj ↦ (h S S' hAdj).mono hα hβ

/-- Any dataset-independent finite-measure learning rule is $(0, 0)$-differentially private. -/
lemma isDifferentiallyPrivate_const (P : Measure Y) [IsFiniteMeasure P] :
    IsDifferentiallyPrivate (fun (_ : Fin n → Z) ↦ P) 0 0 :=
  fun _ _ _ ↦ isApproxIndistinguishable_zero_zero_refl P

/-- Measurable post-processing invariance for `InformationTheory.IsDifferentiallyPrivate`. -/
theorem IsDifferentiallyPrivate.map {Y' : Type*} [MeasurableSpace Y']
    {A : (Fin n → Z) → Measure Y} {α β : ℝ}
    (h : IsDifferentiallyPrivate A α β) {f : Y → Y'} (hf : Measurable f) :
    IsDifferentiallyPrivate (fun S ↦ (A S).map f) α β :=
  fun S S' hAdj ↦ (h S S' hAdj).map hf

/-- On $n$-sample datasets under `AdjacentDatasets`, `IsDifferentiallyPrivate` is equivalent to
`IsRelApproxDP AdjacentDatasets`. -/
lemma isDifferentiallyPrivate_iff_isRelApproxDP (A : (Fin n → Z) → Measure Y) (α β : ℝ) :
    IsDifferentiallyPrivate A α β ↔ IsRelApproxDP AdjacentDatasets A α β :=
  ⟨fun h _ _ hAdj ↦ h _ _ hAdj, fun h _ _ hAdj ↦ h hAdj⟩

end MeasureRule

section SeedRule

variable {Z R Y : Type*} [MeasurableSpace R] [MeasurableSpace Y] {n : ℕ}

/-- A randomized algorithm $A : (\mathrm{Fin}\,n \to Z) \to R \to Y$ under seed measure $\mu_R$ is
$(\alpha, \beta)$-differentially private if $S \mapsto (\mu_R)_*(A(S))$ is
$(\alpha, \beta)$-differentially private. -/
def IsSeedDifferentiallyPrivate (A : (Fin n → Z) → R → Y) (μR : Measure R) (α β : ℝ) : Prop :=
  IsDifferentiallyPrivate (fun S ↦ μR.map (A S)) α β

/-- Unfolding formula for `InformationTheory.IsSeedDifferentiallyPrivate`. -/
lemma isSeedDifferentiallyPrivate_def (A : (Fin n → Z) → R → Y) (μR : Measure R) (α β : ℝ) :
    IsSeedDifferentiallyPrivate A μR α β = IsDifferentiallyPrivate (fun S ↦ μR.map (A S)) α β := by
  rfl

/-- Characterization of `InformationTheory.IsSeedDifferentiallyPrivate`. -/
@[simp, grind =]
lemma isSeedDifferentiallyPrivate_iff (A : (Fin n → Z) → R → Y) (μR : Measure R) (α β : ℝ) :
    IsSeedDifferentiallyPrivate A μR α β ↔ IsDifferentiallyPrivate (fun S ↦ μR.map (A S)) α β :=
  Iff.rfl

/-- Monotonicity in privacy parameters for `InformationTheory.IsSeedDifferentiallyPrivate`. -/
lemma IsSeedDifferentiallyPrivate.mono {A : (Fin n → Z) → R → Y} {μR : Measure R}
    {α₁ α₂ β₁ β₂ : ℝ} (h : IsSeedDifferentiallyPrivate A μR α₁ β₁) (hα : α₁ ≤ α₂)
    (hβ : β₁ ≤ β₂) : IsSeedDifferentiallyPrivate A μR α₂ β₂ :=
  IsDifferentiallyPrivate.mono h hα hβ

/-- Any sample-independent seed-based learning rule under a finite seed measure is
$(0, 0)$-differentially private. -/
lemma isSeedDifferentiallyPrivate_const_sample (f : R → Y) (μR : Measure R) [IsFiniteMeasure μR] :
    IsSeedDifferentiallyPrivate (fun (_ : Fin n → Z) r ↦ f r) μR 0 0 :=
  isDifferentiallyPrivate_const (μR.map f)

/-- Post-processing invariance of seed-based differential privacy under measurable maps. -/
theorem IsSeedDifferentiallyPrivate.map {Y' : Type*} [MeasurableSpace Y']
    {A : (Fin n → Z) → R → Y} {μR : Measure R} {α β : ℝ}
    (h : IsSeedDifferentiallyPrivate A μR α β) (hA : ∀ S, Measurable (A S))
    {f : Y → Y'} (hf : Measurable f) :
    IsSeedDifferentiallyPrivate (fun S r ↦ f (A S r)) μR α β := by
  rw [isSeedDifferentiallyPrivate_iff, isDifferentiallyPrivate_iff]
  intro S S' hAdj
  rw [← Function.comp_def f (A S), ← Measure.map_map hf (hA S),
    ← Function.comp_def f (A S'), ← Measure.map_map hf (hA S')]
  exact (h S S' hAdj).map hf

end SeedRule

/-- Non-tautology witness: on `Bool` with $2$ samples, $S \mapsto \delta_{S(0)}$ is not
$(0, 0)$-differentially private. -/
lemma not_isDifferentiallyPrivate_dirac_eval_zero :
    ¬ IsDifferentiallyPrivate (fun (S : Fin 2 → Bool) ↦ Measure.dirac (S 0)) 0 0 := by
  intro hDP
  let S : Fin 2 → Bool := fun _ ↦ true
  let S' : Fin 2 → Bool := Function.update S 0 false
  have hInd := (hDP S S' (adjacentDatasets_update S 0 false)).approxIndistinguishableReal
    (MeasurableSet.singleton true)
  rw [approxIndistinguishableReal_zero_zero_iff] at hInd
  simp [S, S'] at hInd

/-- Non-tautology witness: on `Bool` with $2$ samples, for any measurable space $R$ and any
probability measure $\mu_R$ on $R$, the deterministic first-coordinate projection
$(S, r) \mapsto S(0)$ is not $(0, 0)$-seed differentially private under $\mu_R$. -/
lemma not_isSeedDifferentiallyPrivate_eval_zero {R : Type*} [MeasurableSpace R]
    (μR : Measure R) [IsProbabilityMeasure μR] :
    ¬ IsSeedDifferentiallyPrivate (fun (S : Fin 2 → Bool) (_ : R) ↦ S 0) μR 0 0 := by
  rw [isSeedDifferentiallyPrivate_iff]
  simpa [Measure.map_const] using not_isDifferentiallyPrivate_dirac_eval_zero

end MeasureDifferentialPrivacy

end InformationTheory
