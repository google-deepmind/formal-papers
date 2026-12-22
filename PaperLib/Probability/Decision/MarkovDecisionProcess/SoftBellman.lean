module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discounted Markov Decision Processes: Entropy-Regularized Soft Bellman Duality

Log-sum-exp soft maximum, Boltzmann–Gibbs action weights and probability mass function,
Gibbs–Shannon Legendre–Fenchel duality with exact KL equality characterization, discrete Shannon
entropy upper bound, and entropy-regularized soft Bellman contraction, fixed-point value vector,
and approximation sandwich bounds relative to `optValue`.

## Main declarations

- `ProbabilityTheory.softMax`, `ProbabilityTheory.gibbsWeight`, `ProbabilityTheory.gibbsPMF`,
  `ProbabilityTheory.softBellmanOp`: log-sum-exp soft maximum, Boltzmann–Gibbs action weights and
  probability mass function, and entropy-regularized soft Bellman operator.
- `ProbabilityTheory.softMax_sub_expectation_add_entropy`,
  `ProbabilityTheory.softMax_sub_expectation_add_entropy_nonneg`,
  `ProbabilityTheory.expectation_add_entropy_le_softMax`,
  `ProbabilityTheory.softMax_sub_expectation_add_entropy_eq_zero_iff`,
  `ProbabilityTheory.sup'_le_softMax`, `ProbabilityTheory.softMax_le_sup'_add_mul_log_card`,
  `ProbabilityTheory.sum_negMulLog_toReal_le_log_card`: Gibbs–Shannon Legendre–Fenchel duality,
  log-sum-exp sandwich bounds, and discrete Shannon entropy upper bound.
- `ProbabilityTheory.softBellmanOp_mono`, `ProbabilityTheory.softBellmanOp_add_const`,
  `ProbabilityTheory.norm_softBellmanOp_sub_le`, `ProbabilityTheory.contractingWith_softBellmanOp`,
  `ProbabilityTheory.softOptValue`, `ProbabilityTheory.softBellmanOp_softOptValue`,
  `ProbabilityTheory.softOptValue_unique`, `ProbabilityTheory.softOptValue_le_of_softBellmanOp_le`,
  `ProbabilityTheory.optValue_le_softOptValue`, `ProbabilityTheory.softOptValue_le_optValue_add`:
  soft Bellman contraction, unique soft optimal value vector, and temperature sandwich bounds.

## References

* Pierre Clavier, Stéphanie Allassonière, Erwan Le Pennec, *Robust Reinforcement Learning with
  Distributional Risk-averse formulation*, arXiv:2206.06841 (2022) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Soft Maximum, Gibbs Weights, and Soft Bellman Operator -/

section SoftDefs
variable {A : Type*} [Fintype A]

/-- Log-sum-exp soft maximum $\tau \log \sum_{a \in A} \exp(q(a) / \tau)$. -/
def softMax (τ : ℝ) (q : A → ℝ) : ℝ := τ * Real.log (∑ a : A, Real.exp (q a / τ))

/-- Definitional unfolding of `ProbabilityTheory.softMax`. -/
lemma softMax_def (τ : ℝ) (q : A → ℝ) :
    softMax τ q = τ * Real.log (∑ a : A, Real.exp (q a / τ)) := (rfl)

/-- At zero temperature $\tau = 0$, `softMax 0 q` evaluates to `0`. -/
@[simp, grind =] lemma softMax_zero_temp (q : A → ℝ) : softMax 0 q = 0 := by simp [softMax]

/-- Boltzmann–Gibbs action weight $\exp(q(a) / \tau) / \sum_{b \in A} \exp(q(b) / \tau)$. -/
def gibbsWeight (τ : ℝ) (q : A → ℝ) (a : A) : ℝ := Real.exp (q a / τ) / ∑ b : A, Real.exp (q b / τ)

/-- Definitional unfolding of `ProbabilityTheory.gibbsWeight`. -/
lemma gibbsWeight_def (τ : ℝ) (q : A → ℝ) (a : A) :
    gibbsWeight τ q a = Real.exp (q a / τ) / ∑ b : A, Real.exp (q b / τ) := (rfl)

/-- Every Gibbs weight on a finite nonempty action space is strictly positive. -/
lemma gibbsWeight_pos [Nonempty A] (τ : ℝ) (q : A → ℝ) (a : A) : 0 < gibbsWeight τ q a :=
  div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)

/-- Every Gibbs weight on a finite action space is nonnegative. -/
lemma gibbsWeight_nonneg (τ : ℝ) (q : A → ℝ) (a : A) : 0 ≤ gibbsWeight τ q a :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)

/-- Gibbs weights on a finite nonempty action space sum to $1$. -/
@[simp, grind =]
lemma sum_gibbsWeight [Nonempty A] (τ : ℝ) (q : A → ℝ) : ∑ a : A, gibbsWeight τ q a = 1 := by
  have hZ : 0 < ∑ b : A, Real.exp (q b / τ) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  simp only [gibbsWeight, ← Finset.sum_div, div_self hZ.ne']

/-- Boltzmann–Gibbs probability mass function on a finite nonempty action space $A$. -/
def gibbsPMF [Nonempty A] (τ : ℝ) (q : A → ℝ) : PMF A :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (gibbsWeight τ q a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ gibbsWeight_nonneg τ q a,
      sum_gibbsWeight, ENNReal.ofReal_one])

/-- Definitional unfolding of `ProbabilityTheory.gibbsPMF`. -/
lemma gibbsPMF_def [Nonempty A] (τ : ℝ) (q : A → ℝ) :
    gibbsPMF τ q = PMF.ofFintype (fun a ↦ ENNReal.ofReal (gibbsWeight τ q a)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ gibbsWeight_nonneg τ q a,
        sum_gibbsWeight, ENNReal.ofReal_one]) := (rfl)

/-- Evaluation formula for `ProbabilityTheory.gibbsPMF` at an action `a`. -/
lemma gibbsPMF_apply [Nonempty A] (τ : ℝ) (q : A → ℝ) (a : A) :
    gibbsPMF τ q a = ENNReal.ofReal (gibbsWeight τ q a) := (rfl)

/-- Converting `gibbsPMF τ q a` to `ℝ` recovers `gibbsWeight τ q a`. -/
@[simp, grind =] lemma toReal_gibbsPMF_apply [Nonempty A] (τ : ℝ) (q : A → ℝ) (a : A) :
    (gibbsPMF τ q a).toReal = gibbsWeight τ q a := ENNReal.toReal_ofReal (gibbsWeight_nonneg τ q a)
end SoftDefs

section SoftBellmanDef
variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- Entropy-regularized soft Bellman operator evaluating `softMax τ` on `bellmanActionVal`. -/
def softBellmanOp (γ τ : ℝ) (v : S → ℝ) : S → ℝ := fun s ↦ softMax τ (bellmanActionVal P r γ v s)

/-- Definitional unfolding of `ProbabilityTheory.softBellmanOp`. -/
lemma softBellmanOp_def (γ τ : ℝ) (v : S → ℝ) :
    softBellmanOp P r γ τ v = fun s ↦ softMax τ (bellmanActionVal P r γ v s) := (rfl)

/-- Evaluation formula for `ProbabilityTheory.softBellmanOp` at a state `s`. -/
@[simp, grind =] lemma softBellmanOp_apply (γ τ : ℝ) (v : S → ℝ) (s : S) :
    softBellmanOp P r γ τ v s = softMax τ (bellmanActionVal P r γ v s) := (rfl)
end SoftBellmanDef

/-! ### Gibbs–Shannon Log-Sum-Exp Duality and Entropy-Regularized Bellman Bounds -/

section GibbsDuality
variable {A : Type*} [Fintype A] [Nonempty A]

/-- Exact Gibbs Legendre–Fenchel identity expressing the gap between `softMax τ q` and the
entropy-regularized expected value as $\tau$ times the Kullback–Leibler divergence relative to
`gibbsWeight τ q`. -/
theorem softMax_sub_expectation_add_entropy {τ : ℝ} (hτ : 0 < τ) (q : A → ℝ) (p : PMF A) :
    softMax τ q - (∑ a : A, (p a).toReal * q a + τ * ∑ a : A, Real.negMulLog (p a).toReal) =
      τ * ∑ a : A, (p a).toReal * Real.log ((p a).toReal / gibbsWeight τ q a) := by
  set Z := ∑ b : A, Real.exp (q b / τ)
  have hZ : 0 < Z := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hterm : ∀ a : A,
      (p a).toReal * Real.log ((p a).toReal / gibbsWeight τ q a) =
        -Real.negMulLog (p a).toReal - (p a).toReal * (q a / τ) +
          (p a).toReal * Real.log Z := fun a ↦ by
    rcases eq_or_ne (p a).toReal 0 with hpa | hpa
    · simp [hpa]
    · rw [Real.log_div hpa (gibbsWeight_pos τ q a).ne', gibbsWeight_def,
        Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp, Real.negMulLog_def]
      ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hsumZ : ∑ a : A, (p a).toReal * Real.log Z = Real.log Z := by
    rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hsumQ : τ * ∑ a : A, (p a).toReal * (q a / τ) = ∑ a : A, (p a).toReal * q a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← mul_assoc, mul_comm τ (p a).toReal, mul_assoc, mul_div_cancel₀ (q a) hτ.ne']
  rw [hsumZ, softMax_def]; linarith [hsumQ]

private lemma gibbs_kl_term_eq_sum_bregman (τ : ℝ) (q : A → ℝ) (p : PMF A) :
    ∑ a : A, (p a).toReal * Real.log ((p a).toReal / gibbsWeight τ q a) =
      ∑ a : A, ((p a).toReal * Real.log ((p a).toReal / gibbsWeight τ q a) -
        ((p a).toReal - gibbsWeight τ q a)) := by
  simp only [Finset.sum_sub_distrib, PMF.sum_toReal_eq_one, sum_gibbsWeight, sub_self, sub_zero]

private lemma gibbs_bregman_nonneg (τ : ℝ) (q : A → ℝ) (p : PMF A) (a : A) :
    0 ≤ (p a).toReal * Real.log ((p a).toReal / gibbsWeight τ q a) -
      ((p a).toReal - gibbsWeight τ q a) := by
  have hg : 0 < gibbsWeight τ q a := gibbsWeight_pos τ q a
  set x := (p a).toReal / gibbsWeight τ q a
  have hx : 0 ≤ x := div_nonneg ENNReal.toReal_nonneg hg.le
  have hmul := mul_le_mul_of_nonneg_left (Real.self_sub_one_le_mul_log hx) hg.le
  have hpa : gibbsWeight τ q a * x = (p a).toReal := mul_div_cancel₀ (p a).toReal hg.ne'
  have hrhs : gibbsWeight τ q a * (x * Real.log x) =
      (p a).toReal * Real.log ((p a).toReal / gibbsWeight τ q a) := by rw [← mul_assoc, hpa]
  linarith

/-- Nonnegativity of the Gibbs Legendre–Fenchel duality gap for $\tau > 0$. -/
theorem softMax_sub_expectation_add_entropy_nonneg {τ : ℝ} (hτ : 0 < τ) (q : A → ℝ) (p : PMF A) :
    0 ≤ softMax τ q -
      (∑ a : A, (p a).toReal * q a + τ * ∑ a : A, Real.negMulLog (p a).toReal) := by
  rw [softMax_sub_expectation_add_entropy hτ q p, gibbs_kl_term_eq_sum_bregman]
  exact mul_nonneg hτ.le (Finset.sum_nonneg fun a _ ↦ gibbs_bregman_nonneg τ q p a)

/-- Variational inequality $\sum_a p(a)\,q(a) + \tau H(p) \le \mathrm{softmax}_\tau(q)$. -/
theorem expectation_add_entropy_le_softMax {τ : ℝ} (hτ : 0 < τ) (q : A → ℝ) (p : PMF A) :
    ∑ a : A, (p a).toReal * q a + τ * ∑ a : A, Real.negMulLog (p a).toReal ≤ softMax τ q :=
  sub_nonneg.mp (softMax_sub_expectation_add_entropy_nonneg hτ q p)

/-- Equality characterization in Gibbs Legendre–Fenchel duality: for $\tau > 0$, the gap vanishes
if and only if $p = \mathrm{gibbsPMF}\,\tau\,q$. -/
theorem softMax_sub_expectation_add_entropy_eq_zero_iff {τ : ℝ} (hτ : 0 < τ) (q : A → ℝ)
    (p : PMF A) :
    softMax τ q - (∑ a : A, (p a).toReal * q a + τ * ∑ a : A, Real.negMulLog (p a).toReal) = 0 ↔
      p = gibbsPMF τ q := by
  rw [softMax_sub_expectation_add_entropy hτ q p, mul_eq_zero, or_iff_right hτ.ne',
    gibbs_kl_term_eq_sum_bregman,
    Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ gibbs_bregman_nonneg τ q p a]
  refine ⟨fun hall ↦ ?_, ?_⟩
  · ext a
    have ha := hall a (Finset.mem_univ a)
    have hg : 0 < gibbsWeight τ q a := gibbsWeight_pos τ q a
    set x := (p a).toReal / gibbsWeight τ q a
    have hx : 0 ≤ x := div_nonneg ENNReal.toReal_nonneg hg.le
    have hx1 : x = 1 := by
      by_contra hne
      have hlt := mul_lt_mul_of_pos_left (Real.self_sub_one_lt_mul_log hx hne) hg
      have hpa : gibbsWeight τ q a * x = (p a).toReal := mul_div_cancel₀ (p a).toReal hg.ne'
      have hrhs : gibbsWeight τ q a * (x * Real.log x) =
          (p a).toReal * Real.log ((p a).toReal / gibbsWeight τ q a) := by rw [← mul_assoc, hpa]
      linarith
    have hreal : (p a).toReal = (gibbsPMF τ q a).toReal := by
      rw [toReal_gibbsPMF_apply]; exact (div_eq_one_iff_eq hg.ne').mp hx1
    exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top a)
      ((gibbsPMF τ q).apply_ne_top a)).mp hreal
  · rintro rfl a -
    rw [toReal_gibbsPMF_apply, div_self (gibbsWeight_pos τ q a).ne', Real.log_one, mul_zero,
      sub_self, sub_zero]

/-- Lower log-sum-exp sandwich bound $\max_{a \in A} q(a) \le \mathrm{softmax}_\tau(q)$. -/
theorem sup'_le_softMax {τ : ℝ} (hτ : 0 < τ) (q : A → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty q ≤ softMax τ q := by
  refine Finset.sup'_le Finset.univ_nonempty q fun a₀ _ ↦ ?_
  have hlog := Real.log_le_log (Real.exp_pos _)
    (Finset.single_le_sum (fun a _ ↦ (Real.exp_pos (q a / τ)).le) (Finset.mem_univ a₀))
  rw [Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hτ.le
  rwa [mul_div_cancel₀ (q a₀) hτ.ne', ← softMax_def] at hmul

/-- Upper log-sum-exp sandwich bound
$\mathrm{softmax}_\tau(q) \le \max_{a \in A} q(a) + \tau \log |A|$ for $\tau > 0$. -/
theorem softMax_le_sup'_add_mul_log_card {τ : ℝ} (hτ : 0 < τ) (q : A → ℝ) :
    softMax τ q ≤ Finset.univ.sup' Finset.univ_nonempty q + τ * Real.log (Fintype.card A) := by
  set M := Finset.univ.sup' Finset.univ_nonempty q
  have hsum_pos : 0 < ∑ a : A, Real.exp (q a / τ) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hcard_pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_le : ∑ a : A, Real.exp (q a / τ) ≤ (Fintype.card A : ℝ) * Real.exp (M / τ) :=
    calc
      ∑ a : A, Real.exp (q a / τ)
        ≤ ∑ _a : A, Real.exp (M / τ) := Finset.sum_le_sum fun a _ ↦ Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (Finset.le_sup' q (Finset.mem_univ a)) hτ.le)
      _ = (Fintype.card A : ℝ) * Real.exp (M / τ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hlog := Real.log_le_log hsum_pos hsum_le
  rw [Real.log_mul hcard_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  rw [softMax_def]
  exact (mul_le_mul_of_nonneg_left hlog hτ.le).trans_eq
    (by rw [mul_add, mul_div_cancel₀ M hτ.ne', add_comm])

/-- Discrete Shannon entropy upper bound $\sum_{a \in A} \mathrm{negMulLog}(p(a)) \le \log |A|$. -/
theorem sum_negMulLog_toReal_le_log_card (p : PMF A) :
    ∑ a : A, Real.negMulLog (p a).toReal ≤ Real.log (Fintype.card A) := by
  have h1 := expectation_add_entropy_le_softMax zero_lt_one (fun _ : A ↦ 0) p
  have h2 := softMax_le_sup'_add_mul_log_card zero_lt_one (fun _ : A ↦ 0)
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun _ : A ↦ (0 : ℝ)) = 0 :=
    le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (fun _ : A ↦ (0 : ℝ)) (Finset.mem_univ (Classical.arbitrary A)))
  simp only [mul_zero, Finset.sum_const_zero, zero_add, one_mul, hsup] at h1 h2
  exact h1.trans h2
end GibbsDuality

section SoftBellmanContraction
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (P : S → A → PMF S) (r : S → A → ℝ)

private lemma norm_op_sub_le_of_mono_add_const {T : (S → ℝ) → (S → ℝ)} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hmono : Monotone T)
    (hshift : ∀ (v : S → ℝ) (c : ℝ), T (v + Function.const S c) = T v + Function.const S (γ * c))
    (v w : S → ℝ) : ‖T v - T w‖ ≤ γ * ‖v - w‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (v - w)))).mpr fun s ↦ ?_
  have hvw : v ≤ w + Function.const S ‖v - w‖ := fun s' ↦ by
    have hn : ‖(v - w) s'‖ ≤ ‖v - w‖ := norm_le_pi_norm (v - w) s'
    rw [Pi.sub_apply, Real.norm_eq_abs] at hn
    rw [Pi.add_apply, Function.const_apply]; linarith [le_abs_self (v s' - w s')]
  have hwv : w ≤ v + Function.const S ‖v - w‖ := fun s' ↦ by
    have hn : ‖(v - w) s'‖ ≤ ‖v - w‖ := norm_le_pi_norm (v - w) s'
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] at hn
    rw [Pi.add_apply, Function.const_apply]; linarith [le_abs_self (w s' - v s')]
  have hup := hmono hvw s
  have hlo := hmono hwv s
  rw [hshift, Pi.add_apply, Function.const_apply] at hup hlo
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Monotonicity of `softMax τ` for $\tau > 0$. -/
lemma softMax_mono {τ : ℝ} (hτ : 0 < τ) : Monotone (softMax τ : (A → ℝ) → ℝ) := fun q₁ q₂ hq ↦ by
  have hpos : 0 < ∑ a : A, Real.exp (q₁ a / τ) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hsum : ∑ a : A, Real.exp (q₁ a / τ) ≤ ∑ a : A, Real.exp (q₂ a / τ) :=
    Finset.sum_le_sum fun a _ ↦ Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hq a) hτ.le)
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hsum) hτ.le

/-- Constant-shift equivariance $\mathrm{softmax}_\tau(q + c) = \mathrm{softmax}_\tau(q) + c$ for
$\tau > 0$. -/
lemma softMax_add_const {τ : ℝ} (hτ : 0 < τ) (q : A → ℝ) (c : ℝ) :
    softMax τ (fun a ↦ q a + c) = softMax τ q + c := by
  have hpos : 0 < ∑ a : A, Real.exp (q a / τ) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hsum : ∑ a : A, Real.exp ((q a + c) / τ) =
      (∑ a : A, Real.exp (q a / τ)) * Real.exp (c / τ) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [add_div, Real.exp_add]
  rw [softMax_def, softMax_def, hsum, Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp,
    mul_add, mul_div_cancel₀ c hτ.ne']

/-- For $\gamma \ge 0$ and $\tau > 0$, the soft Bellman operator $T^*_\tau$ is monotone. -/
theorem softBellmanOp_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) {τ : ℝ} (hτ : 0 < τ) :
    Monotone (softBellmanOp P r γ τ) :=
  fun _ _ hvw s ↦ softMax_mono hτ fun a ↦ bellmanActionVal_mono P r hγ₀ hvw s a

/-- Constant-shift equivariance of `softBellmanOp` for $\tau > 0$:
$T^*_\tau(v + c\,\mathbf{1}_S) = T^*_\tau v + \gamma c\,\mathbf{1}_S$. -/
theorem softBellmanOp_add_const (γ : ℝ) {τ : ℝ} (hτ : 0 < τ) (v : S → ℝ) (c : ℝ) :
    softBellmanOp P r γ τ (v + Function.const S c) =
      softBellmanOp P r γ τ v + Function.const S (γ * c) := by
  ext s
  simp only [softBellmanOp_apply, Pi.add_apply, Function.const_apply]
  have hfun : bellmanActionVal P r γ (v + Function.const S c) s =
      fun a ↦ bellmanActionVal P r γ v s a + γ * c :=
    funext fun a ↦ bellmanActionVal_add_const P r γ v c s a
  rw [hfun, softMax_add_const hτ]

/-- Supremum-norm $\gamma$-Lipschitz bound
$\|T^*_\tau v - T^*_\tau w\|_\infty \le \gamma \|v - w\|_\infty$ for $\gamma \ge 0$, $\tau > 0$. -/
theorem norm_softBellmanOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) {τ : ℝ} (hτ : 0 < τ) (v w : S → ℝ) :
    ‖softBellmanOp P r γ τ v - softBellmanOp P r γ τ w‖ ≤ γ * ‖v - w‖ :=
  norm_op_sub_le_of_mono_add_const hγ₀ (softBellmanOp_mono P r hγ₀ hτ)
    (softBellmanOp_add_const P r γ hτ) v w

/-- For $\gamma \in [0, 1)$ and $\tau > 0$, `softBellmanOp P r γ τ` is a $\gamma$-contraction on
`S → ℝ`. -/
theorem contractingWith_softBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {τ : ℝ}
    (hτ : 0 < τ) : ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (softBellmanOp P r γ τ) := by
  refine ⟨Nonneg.mk_lt_mk.mpr hγ₁, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  change dist (softBellmanOp P r γ τ v) (softBellmanOp P r γ τ w) ≤ γ * dist v w
  simpa only [dist_eq_norm] using norm_softBellmanOp_sub_le P r hγ₀ hτ v w

/-- Unique entropy-regularized soft optimal value vector $v^*_\tau \in \mathbb{R}^S$ for
$\gamma \in [0, 1)$ and $\tau > 0$. -/
def softOptValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {τ : ℝ} (hτ : 0 < τ) : S → ℝ :=
  (contractingWith_softBellmanOp P r hγ₀ hγ₁ hτ).fixedPoint (softBellmanOp P r γ τ)

/-- Definitional unfolding of `ProbabilityTheory.softOptValue`. -/
lemma softOptValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {τ : ℝ} (hτ : 0 < τ) :
    softOptValue P r hγ₀ hγ₁ hτ =
      (contractingWith_softBellmanOp P r hγ₀ hγ₁ hτ).fixedPoint (softBellmanOp P r γ τ) := (rfl)

/-- Soft Bellman optimality equation $T^*_\tau v^*_\tau = v^*_\tau$ for `softOptValue`. -/
@[simp, grind =]
theorem softBellmanOp_softOptValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {τ : ℝ} (hτ : 0 < τ) :
    softBellmanOp P r γ τ (softOptValue P r hγ₀ hγ₁ hτ) = softOptValue P r hγ₀ hγ₁ hτ :=
  (contractingWith_softBellmanOp P r hγ₀ hγ₁ hτ).fixedPoint_isFixedPt

/-- Uniqueness of `softOptValue`: any fixed point of `softBellmanOp P r γ τ` equals
`softOptValue P r hγ₀ hγ₁ hτ`. -/
theorem softOptValue_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {τ : ℝ} (hτ : 0 < τ)
    {v : S → ℝ} (hv : softBellmanOp P r γ τ v = v) : v = softOptValue P r hγ₀ hγ₁ hτ :=
  (contractingWith_softBellmanOp P r hγ₀ hγ₁ hτ).fixedPoint_unique hv

/-- Superharmonic verification principle: if $T^*_\tau v \le v$, then $v^*_\tau \le v$. -/
theorem softOptValue_le_of_softBellmanOp_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {τ : ℝ}
    (hτ : 0 < τ) {v : S → ℝ} (hv : softBellmanOp P r γ τ v ≤ v) :
    softOptValue P r hγ₀ hγ₁ hτ ≤ v := by
  have hmono := softBellmanOp_mono P r hγ₀ hτ
  have hf := contractingWith_softBellmanOp P r hγ₀ hγ₁ hτ
  have hiter : ∀ n : ℕ, (softBellmanOp P r γ τ)^[n] v ≤ v := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      exact Function.iterate_succ_apply' (softBellmanOp P r γ τ) n v ▸ (hmono ih).trans hv
  exact fun s ↦ le_of_tendsto'
    ((continuous_apply s).tendsto _ |>.comp (hf.tendsto_iterate_fixedPoint v)) fun n ↦ hiter n s

/-- Lower error sandwich bound $v^*(s) \le v^*_\tau(s)$ between optimal and soft optimal values. -/
theorem optValue_le_softOptValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {τ : ℝ} (hτ : 0 < τ)
    (s : S) : optValue P r hγ₀ hγ₁ s ≤ softOptValue P r hγ₀ hγ₁ hτ s :=
  optValue_le_of_optBellmanOp_le P r hγ₀ hγ₁ (fun s' ↦ by
    rw [optBellmanOp_apply, ← congr_fun (softBellmanOp_softOptValue P r hγ₀ hγ₁ hτ) s',
      softBellmanOp_apply]
    exact sup'_le_softMax hτ _) s

/-- Upper error sandwich bound $v^*_\tau(s) \le v^*(s) + \frac{\tau \log |A|}{1 - \gamma}$. -/
theorem softOptValue_le_optValue_add {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {τ : ℝ} (hτ : 0 < τ)
    (s : S) :
    softOptValue P r hγ₀ hγ₁ hτ s ≤
      optValue P r hγ₀ hγ₁ s + τ * Real.log (Fintype.card A) / (1 - γ) := by
  let B := τ * Real.log (Fintype.card A)
  let c := B / (1 - γ)
  let u := optValue P r hγ₀ hγ₁ + Function.const S c
  have h1sub : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  have hc : γ * c + B = c := by dsimp [c]; field_simp; ring
  have hsuper : softBellmanOp P r γ τ u ≤ u := fun s' ↦
    calc
      softBellmanOp P r γ τ u s'
        ≤ optBellmanOp P r γ u s' + B := by
          rw [softBellmanOp_apply, optBellmanOp_apply]
          exact softMax_le_sup'_add_mul_log_card hτ (bellmanActionVal P r γ u s')
      _ = optBellmanOp P r γ (optValue P r hγ₀ hγ₁) s' + γ * c + B := by
          rw [congr_fun (optBellmanOp_add_const P r γ (optValue P r hγ₀ hγ₁) c) s',
            Pi.add_apply, Function.const_apply]
      _ = u s' := by rw [optBellmanOp_optValue, add_assoc, hc]; rfl
  exact softOptValue_le_of_softBellmanOp_le P r hγ₀ hγ₁ hτ hsuper s
end SoftBellmanContraction

end ProbabilityTheory

end
end
