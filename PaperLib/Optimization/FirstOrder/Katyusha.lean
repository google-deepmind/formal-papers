/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
import PaperLib.Optimization.FirstOrder.StronglyConvexAPG

/-!
# Variance-Reduced Accelerated Finite-Sum Optimization: Fixed-Epoch Katyusha

Allen-Zhu's fixed-epoch Katyusha algorithm for minimizing a smooth strongly convex finite-sum
objective `F(x) = n⁻¹ ∑_{i < n} f_i(x)` on a real Hilbert space `H`, where each component `f_i` is
convex and `L`-smooth (`HasLipschitzGrad L (f i) (g i)`) and `F` is `μ`-strongly convex with
`0 < μ ≤ L`.

## Main declarations

* `TauCeti.finiteSumObj`, `TauCeti.finiteSumGrad`, `TauCeti.convexOn_finiteSumObj`,
  `TauCeti.hasLipschitzGrad_finiteSumObj`,
  `TauCeti.sub_le_norm_grad_sq_div_two_mul_of_strongConvexOn`,
  `TauCeti.existsUnique_isMinOn_finiteSumObj_of_strongConvexOn`: finite-sum objective, gradient,
  smoothness, Polyak–Łojasiewicz suboptimality bound, and Hilbert-space minimizer uniqueness.
* `TauCeti.katyushaTau1`, `TauCeti.katyushaAlpha`, `TauCeti.katyushaTheta`,
  `TauCeti.katyushaWeightSum`, `TauCeti.katyushaOracleCalls`, `TauCeti.katyushaEpochs`:
  deterministic Katyusha schedule parameters, oracle call counts, and epoch-count formula.
* `TauCeti.katyushaGradEst`, `TauCeti.katyushaStep`, `TauCeti.katyushaInner`,
  `TauCeti.katyushaEpoch`, `TauCeti.katyushaState`, `TauCeti.katyushaSnapshot`,
  `TauCeti.katyushaMeasure`, `TauCeti.katyushaStateEnergy`, `TauCeti.katyushaEnergy`:
  variance-reduced gradient estimator, inner/outer recursions, finite uniform product measure on
  `Fin S → Fin m → Fin n`, and Lyapunov energies.
* `TauCeti.katyushaGradEst_avg_eq`, `TauCeti.katyushaGradEst_variance_le`,
  `TauCeti.katyushaStep_expected_potential_le`, `TauCeti.katyushaEpoch_expected_energy_le`,
  `TauCeti.katyushaEnergy_succ_le`: unbiasedness, Bregman variance reduction, one-step expected
  potential bound, and one-epoch `(1 + τ₁)⁻¹` geometric contraction.
* `TauCeti.katyusha_expected_suboptimality_le`,
  `TauCeti.katyusha_expected_suboptimality_le_grad_sq`,
  `TauCeti.katyusha_grad_tail_prob_le`, `TauCeti.katyusha_grad_tail_prob_le_of_grad_sq`,
  `TauCeti.katyushaOracleCalls_two_mul_le`, `TauCeti.katyushaOracleCalls_two_mul_le_of_exp_le`,
  `TauCeti.exists_nontrivial_katyusha_witness`: `S`-epoch linear convergence, Markov residual tail
  guarantees, `O((n + √(n L / μ)) log(…))` oracle complexity, and concrete `ℝ` quadratic witness.

## References

* Qihao Zhou, Shanshui Niu, *Accelerating Finite-Sum Bilevel Optimization with Fully First-Order
  Oracles*, arXiv:2610.24538 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

/-! ### Finite-sum objectives, gradients, and strongly convex optimality bridges -/

section FiniteSumDefs

/-- Uniform finite-sum objective `F(x) = n⁻¹ * ∑ i : Fin n, f i x`. -/
def finiteSumObj {H : Type*} {n : ℕ} (f : Fin n → H → ℝ) (x : H) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f i x

/-- Defining formula for `TauCeti.finiteSumObj`. -/
theorem finiteSumObj_def {H : Type*} {n : ℕ} (f : Fin n → H → ℝ) (x : H) :
    finiteSumObj f x = (n : ℝ)⁻¹ * ∑ i : Fin n, f i x := rfl

/-- Uniform finite-sum gradient `∇F(x) = n⁻¹ • ∑ i : Fin n, g i x`. -/
def finiteSumGrad {H : Type*} [AddCommMonoid H] [Module ℝ H] {n : ℕ}
    (g : Fin n → H → H) (x : H) : H :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, g i x

/-- Defining formula for `TauCeti.finiteSumGrad`. -/
theorem finiteSumGrad_def {H : Type*} [AddCommMonoid H] [Module ℝ H] {n : ℕ}
    (g : Fin n → H → H) (x : H) :
    finiteSumGrad g x = (n : ℝ)⁻¹ • ∑ i : Fin n, g i x := rfl

end FiniteSumDefs

section FiniteSumSmooth

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Uniform averages of globally convex functions are globally convex. -/
theorem convexOn_finiteSumObj {n : ℕ} {f : Fin n → H → ℝ}
    (hf : ∀ i : Fin n, ConvexOn ℝ univ (f i)) : ConvexOn ℝ univ (finiteSumObj f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [finiteSumObj_def, smul_eq_mul]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    (hf i).2 (mem_univ x) (mem_univ y) ha hb hab
  refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (Nat.cast_nonneg n))).trans_eq ?_
  simp only [smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-- Uniform averages of `L`-smooth component pairs `(f i, g i)` are `L`-smooth when `0 < n`. -/
theorem hasLipschitzGrad_finiteSumObj {n : ℕ} (hn : 0 < n) {L : ℝ}
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, HasLipschitzGrad L (f i) (g i)) :
    HasLipschitzGrad L (finiteSumObj f) (finiteSumGrad g) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine ⟨(hsmooth ⟨0, hn⟩).nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ (hsmooth i).hasFDerivAt x
    refine ((hsum.const_smul (n : ℝ)⁻¹).congr_fderiv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ by simp [finiteSumObj_def])
    ext v; simp [finiteSumGrad_def]
  · rw [finiteSumGrad_def, finiteSumGrad_def, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le)]
    have hsum : ‖∑ i : Fin n, (g i x - g i y)‖ ≤ (n : ℝ) * (L * ‖x - y‖) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ (hsmooth i).lipschitz x y).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul]))
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn_pos.le)).trans_eq
      (by field_simp [hn_pos.ne'])

/-- **Polyak–Łojasiewicz suboptimality bound** for differentiable `μ`-strongly convex functions:
`f x - f xStar ≤ ‖g x‖ ^ 2 / (2 * μ)` for all `x, xStar : H` and `0 < μ`. -/
theorem sub_le_norm_grad_sq_div_two_mul_of_strongConvexOn {μ : ℝ} {f : H → ℝ} {g : H → H}
    (hμ : 0 < μ) (hstrong : StrongConvexOn univ μ f)
    (hd : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x) (x xStar : H) :
    f x - f xStar ≤ ‖g x‖ ^ 2 / (2 * μ) := by
  have htan := hstrong.add_inner_add_half_le_of_hasFDerivAt (hd x) xStar
  have hsq : 0 ≤ ‖g x - μ • (x - xStar)‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hμ.le, mul_pow, real_inner_smul_right,
    show x - xStar = -(xStar - x) by abel, inner_neg_right, norm_neg] at hsq
  have hpl : -(⟪g x, xStar - x⟫) - μ / 2 * ‖xStar - x‖ ^ 2 ≤ ‖g x‖ ^ 2 / (2 * μ) :=
    (le_div_iff₀ (by positivity : 0 < 2 * μ)).2 (by nlinarith)
  linarith

/-- On a real Hilbert space, every `μ`-strongly convex (`0 < μ`) finite sum of `L`-smooth
components with `0 < n` admits a unique global minimizer. -/
theorem existsUnique_isMinOn_finiteSumObj_of_strongConvexOn [CompleteSpace H] {n : ℕ} (hn : 0 < n)
    {L μ : ℝ} {f : Fin n → H → ℝ} {g : Fin n → H → H} (hμ : 0 < μ)
    (hsmooth : ∀ i : Fin n, HasLipschitzGrad L (f i) (g i))
    (hstrong : StrongConvexOn univ μ (finiteSumObj f)) :
    ∃! xStar : H, IsMinOn (finiteSumObj f) univ xStar := by
  have hcont := (hasLipschitzGrad_finiteSumObj hn hsmooth).continuous
  have hψ_prop : IsProper (fun _ : H ↦ (0 : EReal)) :=
    isProper_iff.2 ⟨fun _ ↦ EReal.zero_ne_bot, ⟨0, EReal.zero_ne_top⟩⟩
  have hψ_conv : Convex ℝ {p : H × ℝ | (0 : EReal) ≤ p.2} := by
    rw [show {p : H × ℝ | (0 : EReal) ≤ p.2} = {p : H × ℝ | 0 ≤ p.2} by ext p; simp]
    intro p hp q hq a b ha hb _; exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)
  obtain ⟨xStar, ⟨_, hmin⟩, huniq⟩ := existsUnique_isMinOn_compositeObj_of_strongConvexOn
    (G := finiteSumObj f) (ψ := fun _ : H ↦ (0 : EReal)) isClosed_univ (subset_univ _)
    hψ_prop lowerSemicontinuous_const hψ_conv hμ hstrong hcont.continuousOn.lowerSemicontinuousOn
  have hdom : {x : H | (0 : EReal) ≠ ⊤} = univ := by ext x; simp
  have hobj : compositeObj (finiteSumObj f) (fun _ : H ↦ (0 : EReal)) = finiteSumObj f := by
    ext x; simp [compositeObj_def]
  rw [hdom, hobj] at hmin
  exact ⟨xStar, hmin, fun y hy ↦ huniq y ⟨EReal.zero_ne_top, by rwa [hdom, hobj]⟩⟩

end FiniteSumSmooth

/-! ### Deterministic Katyusha schedule parameters and complexity arithmetic -/

section Parameters

/-- Primary Katyusha momentum weight `τ₁ = min(1 / 2, √(m * μ / (3 * L)))`. -/
def katyushaTau1 (m : ℕ) (L μ : ℝ) : ℝ :=
  min (1 / 2 : ℝ) (Real.sqrt ((m : ℝ) * μ / (3 * L)))

/-- Defining formula for `TauCeti.katyushaTau1`. -/
theorem katyushaTau1_def (m : ℕ) (L μ : ℝ) :
    katyushaTau1 m L μ = min (1 / 2 : ℝ) (Real.sqrt ((m : ℝ) * μ / (3 * L))) := rfl

/-- Mirror-descent step size `α = (3 * τ₁ * L)⁻¹` of fixed-epoch Katyusha. -/
def katyushaAlpha (m : ℕ) (L μ : ℝ) : ℝ := (3 * katyushaTau1 m L μ * L)⁻¹

/-- Defining formula for `TauCeti.katyushaAlpha`. -/
theorem katyushaAlpha_def (m : ℕ) (L μ : ℝ) :
    katyushaAlpha m L μ = (3 * katyushaTau1 m L μ * L)⁻¹ := rfl

/-- Geometric epoch-averaging growth factor `θ = 1 + α * μ`. -/
def katyushaTheta (m : ℕ) (L μ : ℝ) : ℝ := 1 + katyushaAlpha m L μ * μ

/-- Defining formula for `TauCeti.katyushaTheta`. -/
theorem katyushaTheta_def (m : ℕ) (L μ : ℝ) :
    katyushaTheta m L μ = 1 + katyushaAlpha m L μ * μ := rfl

/-- Snapshot weight normalizing sum `W = ∑ j ∈ Finset.range m, θ ^ j`. -/
def katyushaWeightSum (m : ℕ) (L μ : ℝ) : ℝ := ∑ j ∈ Finset.range m, katyushaTheta m L μ ^ j

/-- Defining formula for `TauCeti.katyushaWeightSum`. -/
theorem katyushaWeightSum_def (m : ℕ) (L μ : ℝ) :
    katyushaWeightSum m L μ = ∑ j ∈ Finset.range m, katyushaTheta m L μ ^ j := rfl

/-- Exact component-gradient oracle evaluations `(n + 2 * m) * S` over `S` epochs of length `m`. -/
def katyushaOracleCalls (n m S : ℕ) : ℕ := (n + 2 * m) * S

/-- Defining formula for `TauCeti.katyushaOracleCalls`. -/
theorem katyushaOracleCalls_def (n m S : ℕ) : katyushaOracleCalls n m S = (n + 2 * m) * S := rfl

/-- With standard epoch length `m = 2 * n`, `S` Katyusha epochs use `5 * n * S` oracle calls. -/
@[simp, grind =]
theorem katyushaOracleCalls_two_mul (n S : ℕ) : katyushaOracleCalls n (2 * n) S = 5 * n * S := by
  rw [katyushaOracleCalls_def]; ring

/-- Explicit epoch bound `⌈(1 + τ₁) / τ₁ * log(max 1 (8 * L * M₀ / (p * τ ^ 2)))⌉₊` achieving
residual tail probability `≤ p` at threshold `τ`. -/
def katyushaEpochs (m : ℕ) (L μ M₀ τ p : ℝ) : ℕ :=
  Nat.ceil ((1 + katyushaTau1 m L μ) / katyushaTau1 m L μ *
    Real.log (max 1 (8 * L * M₀ / (p * τ ^ 2))))

/-- Defining formula for `TauCeti.katyushaEpochs`. -/
theorem katyushaEpochs_def (m : ℕ) (L μ M₀ τ p : ℝ) :
    katyushaEpochs m L μ M₀ τ p = Nat.ceil ((1 + katyushaTau1 m L μ) / katyushaTau1 m L μ *
      Real.log (max 1 (8 * L * M₀ / (p * τ ^ 2)))) := rfl

/-- Positivity `0 < katyushaTau1 m L μ` whenever `0 < m`, `0 < μ`, and `0 < L`. -/
theorem katyushaTau1_pos {m : ℕ} {L μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) (hL : 0 < L) :
    0 < katyushaTau1 m L μ := lt_min (by norm_num) (Real.sqrt_pos.2 (by positivity))

/-- Upper bound `katyushaTau1 m L μ ≤ 1 / 2`. -/
theorem katyushaTau1_le_half (m : ℕ) (L μ : ℝ) : katyushaTau1 m L μ ≤ 1 / 2 := min_le_left _ _

/-- Positivity `0 < katyushaAlpha m L μ` whenever `0 < m`, `0 < μ`, and `0 < L`. -/
theorem katyushaAlpha_pos {m : ℕ} {L μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) (hL : 0 < L) :
    0 < katyushaAlpha m L μ := by
  have hτ := katyushaTau1_pos hm hμ hL; rw [katyushaAlpha_def]; positivity

/-- Strict lower bound `1 < katyushaTheta m L μ` whenever `0 < m`, `0 < μ`, and `0 < L`. -/
theorem one_lt_katyushaTheta {m : ℕ} {L μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) (hL : 0 < L) :
    1 < katyushaTheta m L μ := by
  rw [katyushaTheta_def]; linarith [mul_pos (katyushaAlpha_pos hm hμ hL) hμ]

/-- Lower bound `(m : ℝ) ≤ katyushaWeightSum m L μ` whenever `0 < m`, `0 < μ`, and `0 < L`. -/
theorem natCast_le_katyushaWeightSum {m : ℕ} {L μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) (hL : 0 < L) :
    (m : ℝ) ≤ katyushaWeightSum m L μ := by
  rw [katyushaWeightSum_def]
  exact (by simp : (m : ℝ) = ∑ _j ∈ Finset.range m, (1 : ℝ)).trans_le
    (Finset.sum_le_sum fun _ _ ↦ one_le_pow₀ (one_lt_katyushaTheta hm hμ hL).le)

/-- Positivity `0 < katyushaWeightSum m L μ` whenever `0 < m`, `0 < μ`, and `0 < L`. -/
theorem katyushaWeightSum_pos {m : ℕ} {L μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) (hL : 0 < L) :
    0 < katyushaWeightSum m L μ :=
  lt_of_lt_of_le (Nat.cast_pos.2 hm) (natCast_le_katyushaWeightSum hm hμ hL)

/-- Fundamental step-size inequality `τ₁ ≤ m * (α * μ)` for `0 < m`, `0 < μ`, `0 < L`. -/
theorem katyushaTau1_le_mul_alpha_mul {m : ℕ} {L μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) (hL : 0 < L) :
    katyushaTau1 m L μ ≤ (m : ℝ) * (katyushaAlpha m L μ * μ) := by
  set τ₁ := katyushaTau1 m L μ; have hτ : 0 < τ₁ := katyushaTau1_pos hm hμ hL
  have hsq : τ₁ ^ 2 ≤ (m : ℝ) * μ / (3 * L) :=
    (pow_le_pow_left₀ hτ.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
  refine le_of_mul_le_mul_right ?_ hτ
  rw [katyushaAlpha_def, show (m : ℝ) * ((3 * τ₁ * L)⁻¹ * μ) * τ₁ = (m : ℝ) * μ / (3 * L) by
    field_simp [hτ.ne', hL.ne'], ← sq]
  exact hsq

/-- **Bernoulli epoch contraction factor:** `1 + τ₁ ≤ θ ^ m` for all `0 < m`, `0 < μ`, `0 < L`. -/
theorem one_add_katyushaTau1_le_theta_pow {m : ℕ} {L μ : ℝ}
    (hm : 0 < m) (hμ : 0 < μ) (hL : 0 < L) :
    1 + katyushaTau1 m L μ ≤ katyushaTheta m L μ ^ m := by
  have hbern := one_add_mul_le_pow
    (by linarith [mul_pos (katyushaAlpha_pos hm hμ hL) hμ] : -2 ≤ katyushaAlpha m L μ * μ) m
  rw [katyushaTheta_def]; linarith [katyushaTau1_le_mul_alpha_mul hm hμ hL]

private lemma katyusha_inner_coeff_le {m : ℕ} {L μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) (hL : 0 < L) :
    (1 / 2 - katyushaTau1 m L μ) * katyushaTheta m L μ ≤ (1 - katyushaTau1 m L μ) / 2 := by
  set τ₁ := katyushaTau1 m L μ; have hτ : 0 < τ₁ := katyushaTau1_pos hm hμ hL
  have hτ_le : τ₁ ≤ 1 / 2 := katyushaTau1_le_half m L μ
  rcases hτ_le.eq_or_lt with hhalf | hlt
  · rw [hhalf]; norm_num
  · have hsqrt : τ₁ = Real.sqrt ((m : ℝ) * μ / (3 * L)) :=
      min_eq_right (le_of_lt (lt_of_not_ge fun h ↦ by
        rw [show τ₁ = min (1 / 2 : ℝ) (Real.sqrt ((m : ℝ) * μ / (3 * L))) from rfl,
          min_eq_left h] at hlt
        exact lt_irrefl _ hlt))
    have hsq : 3 * L * τ₁ ^ 2 = (m : ℝ) * μ := by
      rw [hsqrt, Real.sq_sqrt (by positivity)]; field_simp [hL.ne']
    have hαμ : katyushaAlpha m L μ * μ ≤ τ₁ := by
      have hm0 : (m : ℝ) ≠ 0 := (Nat.cast_pos.2 hm).ne'
      rw [katyushaAlpha_def, show (3 * τ₁ * L)⁻¹ * μ = τ₁ / (m : ℝ) by
        field_simp [hτ.ne', hL.ne', hm0]; linarith]
      exact div_le_self hτ.le (by exact_mod_cast hm)
    have hθ_le : katyushaTheta m L μ ≤ 1 + τ₁ := by rw [katyushaTheta_def]; linarith
    nlinarith [mul_le_mul_of_nonneg_left hθ_le (by linarith : 0 ≤ 1 / 2 - τ₁), sq_nonneg τ₁]

private lemma katyusha_last_coeff_le {m : ℕ} {L μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) (hL : 0 < L) :
    (1 / 2 - katyushaTau1 m L μ) * (1 + katyushaTau1 m L μ) ≤
      (1 - katyushaTau1 m L μ) / 2 * katyushaTheta m L μ ^ (m - 1) := by
  have hτ_le := katyushaTau1_le_half m L μ
  have hθ_ge : 1 ≤ katyushaTheta m L μ ^ (m - 1) :=
    one_le_pow₀ (one_lt_katyushaTheta hm hμ hL).le
  nlinarith [sq_nonneg (katyushaTau1 m L μ)]

/-- **Explicit component-gradient oracle complexity for `m = 2 * n`:**
`katyushaOracleCalls n (2 * n) (katyushaEpochs (2 * n) L μ M₀ τ p) ≤
15 * (n + √(n * L / μ)) * (log(max 1 (8 * L * M₀ / (p * τ ^ 2))) + 1)`. -/
theorem katyushaOracleCalls_two_mul_le {n : ℕ} {L μ M₀ τ p : ℝ}
    (hn : 0 < n) (hμ : 0 < μ) (hL : 0 < L) :
    (katyushaOracleCalls n (2 * n) (katyushaEpochs (2 * n) L μ M₀ τ p) : ℝ) ≤
      15 * ((n : ℝ) + Real.sqrt ((n : ℝ) * L / μ)) *
        (Real.log (max 1 (8 * L * M₀ / (p * τ ^ 2))) + 1) := by
  have hm : 0 < 2 * n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set τ₁ := katyushaTau1 (2 * n) L μ; have hτ : 0 < τ₁ := katyushaTau1_pos hm hμ hL
  set B : ℝ := Real.log (max 1 (8 * L * M₀ / (p * τ ^ 2)))
  have hB : 0 ≤ B := Real.log_nonneg (le_max_left _ _)
  have hceil : (katyushaEpochs (2 * n) L μ M₀ τ p : ℝ) ≤ (1 + τ₁) / τ₁ * B + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hinv_le : τ₁⁻¹ ≤ 2 + Real.sqrt (3 * L / (2 * (n : ℝ) * μ)) := by
    rw [show τ₁ = min (1 / 2 : ℝ) (Real.sqrt (((2 * n : ℕ) : ℝ) * μ / (3 * L))) from rfl]
    rcases le_total (1 / 2 : ℝ) (Real.sqrt (((2 * n : ℕ) : ℝ) * μ / (3 * L))) with hle | hle
    · rw [min_eq_left hle]; linarith [Real.sqrt_nonneg (3 * L / (2 * (n : ℝ) * μ))]
    · rw [min_eq_right hle, ← Real.sqrt_inv, inv_div,
        show 3 * L / (((2 * n : ℕ) : ℝ) * μ) = 3 * L / (2 * (n : ℝ) * μ) by push_cast; ring]
      linarith
  have hrate : 5 * (n : ℝ) * ((1 + τ₁) / τ₁) ≤ 15 * ((n : ℝ) + Real.sqrt ((n : ℝ) * L / μ)) := by
    rw [show (1 + τ₁) / τ₁ = 1 + τ₁⁻¹ by field_simp [hτ.ne']; ring]
    have hsqrt_prod : (n : ℝ) * Real.sqrt (3 * L / (2 * (n : ℝ) * μ)) =
        Real.sqrt (3 / 2) * Real.sqrt ((n : ℝ) * L / μ) := by
      rw [show (n : ℝ) * Real.sqrt (3 * L / (2 * (n : ℝ) * μ)) =
            Real.sqrt ((n : ℝ) ^ 2 * (3 * L / (2 * (n : ℝ) * μ))) by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn_pos.le],
        ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      congr 1; field_simp [hn_pos.ne', hμ.ne']
    have h32 : Real.sqrt (3 / 2 : ℝ) ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have hmul := mul_le_mul_of_nonneg_left
      (show 1 + τ₁⁻¹ ≤ 3 + Real.sqrt (3 * L / (2 * (n : ℝ) * μ)) by linarith)
      (by positivity : (0 : ℝ) ≤ 5 * n)
    nlinarith [hsqrt_prod, h32, Real.sqrt_nonneg ((n : ℝ) * L / μ)]
  rw [katyushaOracleCalls_two_mul]; push_cast
  nlinarith [mul_le_mul_of_nonneg_left hceil (by positivity : (0 : ℝ) ≤ 5 * n),
    mul_le_mul_of_nonneg_right hrate hB, Real.sqrt_nonneg ((n : ℝ) * L / μ)]

/-- Pure logarithmic oracle complexity bound when `exp 1 ≤ 8 * L * M₀ / (p * τ ^ 2)`:
`katyushaOracleCalls n (2 * n) (katyushaEpochs (2 * n) L μ M₀ τ p) ≤
30 * (n + √(n * L / μ)) * log(8 * L * M₀ / (p * τ ^ 2))`. -/
theorem katyushaOracleCalls_two_mul_le_of_exp_le {n : ℕ} {L μ M₀ τ p : ℝ}
    (hn : 0 < n) (hμ : 0 < μ) (hL : 0 < L) (hexp : Real.exp 1 ≤ 8 * L * M₀ / (p * τ ^ 2)) :
    (katyushaOracleCalls n (2 * n) (katyushaEpochs (2 * n) L μ M₀ τ p) : ℝ) ≤
      30 * ((n : ℝ) + Real.sqrt ((n : ℝ) * L / μ)) * Real.log (8 * L * M₀ / (p * τ ^ 2)) := by
  have h1 : (1 : ℝ) ≤ 8 * L * M₀ / (p * τ ^ 2) :=
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) ≤ Real.exp 1).trans hexp
  have hlog : 1 ≤ Real.log (8 * L * M₀ / (p * τ ^ 2)) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hexp
  have hbase := katyushaOracleCalls_two_mul_le (M₀ := M₀) (τ := τ) (p := p) hn hμ hL
  rw [max_eq_right h1] at hbase
  nlinarith [show (0 : ℝ) ≤ (n : ℝ) + Real.sqrt ((n : ℝ) * L / μ) by positivity]

end Parameters

/-! ### Katyusha recursion, finite uniform probability space, and Lyapunov energy -/

section AlgorithmDefs

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Variance-reduced SVRG/Katyusha stochastic gradient estimator
`g̃_i(x, x̃) = ∇F(x̃) + g_i(x) - g_i(x̃)`. -/
def katyushaGradEst {n : ℕ} (g : Fin n → H → H) (snapshot x : H) (i : Fin n) : H :=
  finiteSumGrad g snapshot + g i x - g i snapshot

/-- Defining formula for `TauCeti.katyushaGradEst`. -/
theorem katyushaGradEst_def {n : ℕ} (g : Fin n → H → H) (snapshot x : H) (i : Fin n) :
    katyushaGradEst g snapshot x i = finiteSumGrad g snapshot + g i x - g i snapshot := rfl

/-- Single inner step of fixed-epoch Katyusha (with `τ₂ = 1 / 2`) updating `(y, z)` to
`(yNext, zNext)` at snapshot `snapshot` and sampled index `i : Fin n`. -/
def katyushaStep {n : ℕ} (g : Fin n → H → H) (m : ℕ) (L μ : ℝ)
    (snapshot : H) (i : Fin n) (y z : H) : H × H :=
  let τ₁ := katyushaTau1 m L μ
  let α := katyushaAlpha m L μ
  let θ := katyushaTheta m L μ
  let x := τ₁ • z + (1 / 2 : ℝ) • snapshot + (1 / 2 - τ₁) • y
  let gTil := katyushaGradEst g snapshot x i
  (x - (3 * L)⁻¹ • gTil, θ⁻¹ • (z + (α * μ) • x - α • gTil))

/-- Defining formula for `TauCeti.katyushaStep`. -/
theorem katyushaStep_def {n : ℕ} (g : Fin n → H → H) (m : ℕ) (L μ : ℝ)
    (snapshot : H) (i : Fin n) (y z : H) :
    katyushaStep g m L μ snapshot i y z =
      let τ₁ := katyushaTau1 m L μ; let α := katyushaAlpha m L μ; let θ := katyushaTheta m L μ
      let x := τ₁ • z + (1 / 2 : ℝ) • snapshot + (1 / 2 - τ₁) • y
      let gTil := katyushaGradEst g snapshot x i
      (x - (3 * L)⁻¹ • gTil, θ⁻¹ • (z + (α * μ) • x - α • gTil)) := rfl

/-- Inner-epoch trajectory `k ↦ (y_k, z_k)` (`k : ℕ`, active for `0 ≤ k ≤ m`) driven by index tape
`σ : Fin m → Fin n` from initial inner state `(y₀, z₀)` at fixed `snapshot`. -/
def katyushaInner {n : ℕ} (g : Fin n → H → H) (m : ℕ) (L μ : ℝ)
    (snapshot : H) (σ : Fin m → Fin n) (y₀ z₀ : H) : ℕ → H × H
  | 0 => (y₀, z₀)
  | k + 1 =>
    let prev := katyushaInner g m L μ snapshot σ y₀ z₀ k
    if h : k < m then katyushaStep g m L μ snapshot (σ ⟨k, h⟩) prev.1 prev.2 else prev

/-- Initial inner state at index `0`. -/
@[simp, grind =]
theorem katyushaInner_zero {n : ℕ} (g : Fin n → H → H) (m : ℕ) (L μ : ℝ)
    (snapshot : H) (σ : Fin m → Fin n) (y₀ z₀ : H) :
    katyushaInner g m L μ snapshot σ y₀ z₀ 0 = (y₀, z₀) := rfl

/-- Inner step recurrence at `k + 1` for `hk : k < m`. -/
@[simp, grind =]
theorem katyushaInner_succ_of_lt {n : ℕ} (g : Fin n → H → H) (m : ℕ) (L μ : ℝ)
    (snapshot : H) (σ : Fin m → Fin n) (y₀ z₀ : H) {k : ℕ} (hk : k < m) :
    katyushaInner g m L μ snapshot σ y₀ z₀ (k + 1) =
      katyushaStep g m L μ snapshot (σ ⟨k, hk⟩)
        (katyushaInner g m L μ snapshot σ y₀ z₀ k).1
        (katyushaInner g m L μ snapshot σ y₀ z₀ k).2 := by
  simp [katyushaInner, hk]

/-- Single Katyusha epoch updating `(snapshot, y₀, z₀)` to `(snapshot', y_m, z_m)` using
geometrically weighted snapshot averaging `snapshot' = W⁻¹ • ∑ j : Fin m, θ ^ j • y_{j+1}`. -/
def katyushaEpoch {n : ℕ} (g : Fin n → H → H) (m : ℕ) (L μ : ℝ)
    (snapshot y₀ z₀ : H) (σ : Fin m → Fin n) : H × H × H :=
  let inner := katyushaInner g m L μ snapshot σ y₀ z₀
  let snapshot' := (katyushaWeightSum m L μ)⁻¹ •
    ∑ j : Fin m, (katyushaTheta m L μ ^ (j : ℕ)) • (inner ((j : ℕ) + 1)).1
  (snapshot', (inner m).1, (inner m).2)

/-- Defining formula for `TauCeti.katyushaEpoch`. -/
theorem katyushaEpoch_def {n : ℕ} (g : Fin n → H → H) (m : ℕ) (L μ : ℝ)
    (snapshot y₀ z₀ : H) (σ : Fin m → Fin n) :
    katyushaEpoch g m L μ snapshot y₀ z₀ σ =
      ((katyushaWeightSum m L μ)⁻¹ •
          ∑ j : Fin m, (katyushaTheta m L μ ^ (j : ℕ)) •
            (katyushaInner g m L μ snapshot σ y₀ z₀ ((j : ℕ) + 1)).1,
        (katyushaInner g m L μ snapshot σ y₀ z₀ m).1,
        (katyushaInner g m L μ snapshot σ y₀ z₀ m).2) := rfl

/-- Outer `S`-epoch Katyusha state `(snapshot_S, y_S, z_S)` driven by epoch-tape
`ω : Fin S → Fin m → Fin n` from initial point `xInit`. -/
def katyushaState {n : ℕ} (g : Fin n → H → H) (m : ℕ) (L μ : ℝ) (xInit : H) :
    (S : ℕ) → (Fin S → Fin m → Fin n) → H × H × H
  | 0, _ => (xInit, xInit, xInit)
  | S + 1, ω =>
    let prev := katyushaState g m L μ xInit S (fun s ↦ ω s.castSucc)
    katyushaEpoch g m L μ prev.1 prev.2.1 prev.2.2 (ω (Fin.last S))

/-- Initial outer state at `S = 0`. -/
@[simp, grind =]
theorem katyushaState_zero {n : ℕ} (g : Fin n → H → H) (m : ℕ) (L μ : ℝ) (xInit : H)
    (ω : Fin 0 → Fin m → Fin n) : katyushaState g m L μ xInit 0 ω = (xInit, xInit, xInit) := rfl

/-- Outer state transition from epoch `S` to epoch `S + 1`. -/
@[simp, grind =]
theorem katyushaState_succ {n : ℕ} (g : Fin n → H → H) (m : ℕ) (L μ : ℝ) (xInit : H)
    (S : ℕ) (ω : Fin (S + 1) → Fin m → Fin n) :
    katyushaState g m L μ xInit (S + 1) ω =
      let prev := katyushaState g m L μ xInit S (fun s ↦ ω s.castSucc)
      katyushaEpoch g m L μ prev.1 prev.2.1 prev.2.2 (ω (Fin.last S)) := rfl

/-- Outer snapshot iterate `x̃_S(ω)` after `S` fixed-length Katyusha epochs. -/
def katyushaSnapshot {n : ℕ} (g : Fin n → H → H) (m : ℕ) (L μ : ℝ) (xInit : H)
    (S : ℕ) (ω : Fin S → Fin m → Fin n) : H := (katyushaState g m L μ xInit S ω).1

/-- Defining formula for `TauCeti.katyushaSnapshot`. -/
theorem katyushaSnapshot_def {n : ℕ} (g : Fin n → H → H) (m : ℕ) (L μ : ℝ) (xInit : H)
    (S : ℕ) (ω : Fin S → Fin m → Fin n) :
    katyushaSnapshot g m L μ xInit S ω = (katyushaState g m L μ xInit S ω).1 := rfl

/-- At `S = 0`, the Katyusha snapshot equals the initial point `xInit`. -/
@[simp, grind =]
theorem katyushaSnapshot_zero {n : ℕ} (g : Fin n → H → H) (m : ℕ) (L μ : ℝ) (xInit : H)
    (ω : Fin 0 → Fin m → Fin n) : katyushaSnapshot g m L μ xInit 0 ω = xInit := rfl

end AlgorithmDefs

section MeasureDefs

/-- Uniform product probability measure on the finite tape space `Fin S → Fin m → Fin n`. -/
def katyushaMeasure (S m n : ℕ) : Measure (Fin S → Fin m → Fin n) :=
  ((Fintype.card (Fin S → Fin m → Fin n) : ℝ≥0∞))⁻¹ • Measure.count

/-- Defining formula for `TauCeti.katyushaMeasure`. -/
theorem katyushaMeasure_def (S m n : ℕ) :
    katyushaMeasure S m n =
      ((Fintype.card (Fin S → Fin m → Fin n) : ℝ≥0∞))⁻¹ • Measure.count := rfl

/-- Point-mass weight of `katyushaMeasure S m n` at every tape `ω`. -/
@[simp, grind =]
theorem katyushaMeasure_singleton (S m n : ℕ) (ω : Fin S → Fin m → Fin n) :
    katyushaMeasure S m n {ω} = ((Fintype.card (Fin S → Fin m → Fin n) : ℝ≥0∞))⁻¹ := by
  rw [katyushaMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.count_singleton, mul_one]

/-- Whenever `0 < n`, `katyushaMeasure S m n` is a probability measure. -/
theorem isProbabilityMeasure_katyushaMeasure (S m : ℕ) {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (katyushaMeasure S m n) := by
  have hcard_pos : 0 < Fintype.card (Fin S → Fin m → Fin n) := by
    simp only [Fintype.card_fun, Fintype.card_fin]; exact pow_pos (pow_pos hn m) S
  refine ⟨?_⟩
  rw [katyushaMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hcard_pos.ne') (ENNReal.natCast_ne_top _)

/-- Bochner integral against `katyushaMeasure S m n` equals the uniform finite average. -/
theorem integral_katyushaMeasure_eq_avg (S m n : ℕ) (φ : (Fin S → Fin m → Fin n) → ℝ) :
    ∫ ω, φ ω ∂katyushaMeasure S m n =
      ((Fintype.card (Fin S → Fin m → Fin n) : ℝ))⁻¹ * ∑ ω : Fin S → Fin m → Fin n, φ ω := by
  rw [katyushaMeasure_def, integral_smul_measure, integral_count, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

end MeasureDefs

section EnergyDefs

variable {H : Type*} [NormedAddCommGroup H]

/-- Pointwise Katyusha Lyapunov energy at state `(snapshot, y, z)` relative to `xStar`. -/
def katyushaStateEnergy {n : ℕ} (f : Fin n → H → ℝ) (m : ℕ) (L μ : ℝ)
    (xStar snapshot y z : H) : ℝ :=
  katyushaWeightSum m L μ / 2 * (finiteSumObj f snapshot - finiteSumObj f xStar) +
    (1 / 2 - katyushaTau1 m L μ) * (finiteSumObj f y - finiteSumObj f xStar) +
    katyushaTau1 m L μ / (2 * katyushaAlpha m L μ) * ‖z - xStar‖ ^ 2

/-- Defining formula for `TauCeti.katyushaStateEnergy`. -/
theorem katyushaStateEnergy_def {n : ℕ} (f : Fin n → H → ℝ) (m : ℕ) (L μ : ℝ)
    (xStar snapshot y z : H) :
    katyushaStateEnergy f m L μ xStar snapshot y z =
      katyushaWeightSum m L μ / 2 * (finiteSumObj f snapshot - finiteSumObj f xStar) +
        (1 / 2 - katyushaTau1 m L μ) * (finiteSumObj f y - finiteSumObj f xStar) +
        katyushaTau1 m L μ / (2 * katyushaAlpha m L μ) * ‖z - xStar‖ ^ 2 := rfl

variable [NormedSpace ℝ H]

/-- Expected Katyusha Lyapunov energy after `S` epochs under `katyushaMeasure S m n`. -/
def katyushaEnergy {n : ℕ} (f : Fin n → H → ℝ) (g : Fin n → H → H) (m : ℕ) (L μ : ℝ)
    (xInit xStar : H) (S : ℕ) : ℝ :=
  ∫ ω, katyushaStateEnergy f m L μ xStar (katyushaState g m L μ xInit S ω).1
    (katyushaState g m L μ xInit S ω).2.1 (katyushaState g m L μ xInit S ω).2.2
    ∂katyushaMeasure S m n

/-- Defining formula for `TauCeti.katyushaEnergy`. -/
theorem katyushaEnergy_def {n : ℕ} (f : Fin n → H → ℝ) (g : Fin n → H → H) (m : ℕ) (L μ : ℝ)
    (xInit xStar : H) (S : ℕ) :
    katyushaEnergy f g m L μ xInit xStar S =
      ∫ ω, katyushaStateEnergy f m L μ xStar (katyushaState g m L μ xInit S ω).1
        (katyushaState g m L μ xInit S ω).2.1 (katyushaState g m L μ xInit S ω).2.2
        ∂katyushaMeasure S m n := rfl

/-- At `S = 0`, `katyushaEnergy` equals the state energy at `(xInit, xInit, xInit)`. -/
theorem katyushaEnergy_zero {n : ℕ} (f : Fin n → H → ℝ) (g : Fin n → H → H) (m : ℕ) (L μ : ℝ)
    (xInit xStar : H) :
    katyushaEnergy f g m L μ xInit xStar 0 =
      katyushaStateEnergy f m L μ xStar xInit xInit xInit := by
  rw [katyushaEnergy_def, integral_katyushaMeasure_eq_avg]
  simp only [katyushaState_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, pow_zero, one_smul, Nat.cast_one, inv_one, one_mul]

/-- Decomposition of `katyushaEnergy` into its three expected Lyapunov terms. -/
theorem katyushaEnergy_eq_weighted_integrals {n : ℕ} (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (m : ℕ) (L μ : ℝ) (xInit xStar : H) (S : ℕ) :
    katyushaEnergy f g m L μ xInit xStar S =
      katyushaWeightSum m L μ / 2 *
          (∫ ω, (finiteSumObj f (katyushaSnapshot g m L μ xInit S ω) - finiteSumObj f xStar)
            ∂katyushaMeasure S m n) +
        (1 / 2 - katyushaTau1 m L μ) *
          (∫ ω, (finiteSumObj f (katyushaState g m L μ xInit S ω).2.1 - finiteSumObj f xStar)
            ∂katyushaMeasure S m n) +
        katyushaTau1 m L μ / (2 * katyushaAlpha m L μ) *
          (∫ ω, ‖(katyushaState g m L μ xInit S ω).2.2 - xStar‖ ^ 2 ∂katyushaMeasure S m n) := by
  simp only [katyushaEnergy_def, katyushaStateEnergy_def, katyushaSnapshot_def,
    integral_katyushaMeasure_eq_avg, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

end EnergyDefs

/-! ### Core convergence theorems: variance reduction, one-step, one-epoch, and `S`-epoch bounds -/

section VarianceAndStep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Unbiasedness of the Katyusha gradient estimator:** for `0 < n`, the uniform average over
`i : Fin n` of `katyushaGradEst g snapshot x i` equals `finiteSumGrad g x`. -/
theorem katyushaGradEst_avg_eq {n : ℕ} (hn : 0 < n) (g : Fin n → H → H) (snapshot x : H) :
    (n : ℝ)⁻¹ • ∑ i : Fin n, katyushaGradEst g snapshot x i = finiteSumGrad g x := by
  have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  simp only [katyushaGradEst_def, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  rw [smul_sub, smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hnR, one_smul]
  simp only [finiteSumGrad_def]; abel

/-- **Variance-reduction inequality for `katyushaGradEst`:** when every component `f i` is convex
and `L`-smooth (`HasLipschitzGrad L (f i) (g i)`),
`n⁻¹ ∑ i, ‖∇F(x) - g̃_i(x, x̃)‖ ^ 2 ≤ 2 * L * (F(x̃) - F(x) - ⟪∇F(x), x̃ - x⟫)`. -/
theorem katyushaGradEst_variance_le {n : ℕ} (hn : 0 < n) {L : ℝ}
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, HasLipschitzGrad L (f i) (g i)) (snapshot x : H) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖finiteSumGrad g x - katyushaGradEst g snapshot x i‖ ^ 2 ≤
      2 * L * (finiteSumObj f snapshot - finiteSumObj f x -
        ⟪finiteSumGrad g x, snapshot - x⟫) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  let v : Fin n → H := fun i ↦ g i snapshot - g i x
  have hv_avg : (n : ℝ)⁻¹ • ∑ j : Fin n, v j = finiteSumGrad g snapshot - finiteSumGrad g x := by
    simp only [v, finiteSumGrad_def, Finset.sum_sub_distrib, smul_sub]
  have hvar_sum : ∑ i : Fin n, ‖finiteSumGrad g x - katyushaGradEst g snapshot x i‖ ^ 2 ≤
      ∑ i : Fin n, ‖g i snapshot - g i x‖ ^ 2 := by
    have hcongr : ∑ i : Fin n, ‖finiteSumGrad g x - katyushaGradEst g snapshot x i‖ ^ 2 =
        ∑ i : Fin n, ‖v i - (n : ℝ)⁻¹ • ∑ j : Fin n, v j‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [hv_avg, katyushaGradEst_def]; dsimp only [v]; congr 2; abel
    rw [hcongr, PaperLib.Optimization.sum_norm_sub_avg_sq v]
    linarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg ‖(n : ℝ)⁻¹ • ∑ j : Fin n, v j‖)]
  have hcomp : ∀ i : Fin n,
      ‖g i snapshot - g i x‖ ^ 2 ≤ 2 * L * (f i snapshot - f i x - ⟪g i x, snapshot - x⟫) := by
    intro i
    let φ : H → ℝ := fun u ↦ f i u - f i x - ⟪g i x, u - x⟫
    let dφ : H → H := fun u ↦ g i u - g i x
    have hφ_smooth : HasLipschitzGrad L φ dφ := by
      refine ⟨(hsmooth i).nonneg, fun u ↦ ?_, fun u w ↦ by
        dsimp only [dφ]; rw [sub_sub_sub_cancel_right]; exact (hsmooth i).lipschitz u w⟩
      have hlin : HasFDerivAt (fun z : H ↦ ⟪g i x, z - x⟫) (innerSL ℝ (g i x)) u := by
        simpa [Function.comp_def] using
          (innerSL ℝ (g i x)).hasFDerivAt.comp u ((hasFDerivAt_id u).sub_const x)
      refine ((((hsmooth i).hasFDerivAt u).sub_const (f i x)).sub hlin).congr_fderiv ?_
      ext w; simp [dφ]
    have hφ_min : IsMinOn φ univ x := fun u _ ↦ by
      change φ x ≤ φ u
      have htan := (hconv i).add_inner_le_of_hasFDerivAt ((hsmooth i).hasFDerivAt x) u
      dsimp only [φ]; rw [sub_self, sub_self, inner_zero_right, sub_zero]; linarith
    simpa [φ, dφ] using hφ_smooth.norm_grad_sq_le_two_mul_sub_of_isMin hφ_min snapshot
  have hsum_le : ∑ i : Fin n, ‖finiteSumGrad g x - katyushaGradEst g snapshot x i‖ ^ 2 ≤
      2 * L * ∑ i : Fin n, (f i snapshot - f i x - ⟪g i x, snapshot - x⟫) :=
    hvar_sum.trans ((Finset.sum_le_sum fun i _ ↦ hcomp i).trans_eq (Finset.mul_sum ..).symm)
  refine (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hn_pos.le)).trans_eq ?_
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← sum_inner, finiteSumObj_def,
    finiteSumObj_def, finiteSumGrad_def, real_inner_smul_left]; ring

private lemma katyushaStep_pointwise_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {L μ : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, HasLipschitzGrad L (f i) (g i)) (snapshot y z xStar : H) (i : Fin n) :
    let τ₁ := katyushaTau1 m L μ; let α := katyushaAlpha m L μ; let θ := katyushaTheta m L μ
    let x := τ₁ • z + (1 / 2 : ℝ) • snapshot + (1 / 2 - τ₁) • y
    (finiteSumObj f (katyushaStep g m L μ snapshot i y z).1 - finiteSumObj f x) +
      τ₁ * θ / (2 * α) * ‖(katyushaStep g m L μ snapshot i y z).2 - xStar‖ ^ 2 ≤
    (4 * L)⁻¹ * ‖finiteSumGrad g x - katyushaGradEst g snapshot x i‖ ^ 2 +
      τ₁ * ⟪katyushaGradEst g snapshot x i, xStar - z⟫ +
      τ₁ / (2 * α) * ‖z - xStar‖ ^ 2 + τ₁ * μ / 2 * ‖x - xStar‖ ^ 2 := by
  have hL : 0 < L := hμ.trans_le hμL
  set F := finiteSumObj f; set G := finiteSumGrad g
  set τ₁ := katyushaTau1 m L μ; set α := katyushaAlpha m L μ; set θ := katyushaTheta m L μ
  have hτ : 0 < τ₁ := katyushaTau1_pos hm hμ hL; have hα : 0 < α := katyushaAlpha_pos hm hμ hL
  have hθ : 1 < θ := one_lt_katyushaTheta hm hμ hL
  have hθ_eq : θ = 1 + α * μ := katyushaTheta_def m L μ
  have h3Lτ : 3 * L / 2 * τ₁ ^ 2 = τ₁ / (2 * α) := by
    simp only [α, katyushaAlpha_def]; change 3 * L / 2 * τ₁ ^ 2 = τ₁ / (2 * (3 * τ₁ * L)⁻¹)
    field_simp [hτ.ne', hL.ne']
  set x : H := τ₁ • z + (1 / 2 : ℝ) • snapshot + (1 / 2 - τ₁) • y
  set gTil : H := katyushaGradEst g snapshot x i
  set yNext : H := x - (3 * L)⁻¹ • gTil; set zNext : H := θ⁻¹ • (z + (α * μ) • x - α • gTil)
  change (F yNext - F x) + τ₁ * θ / (2 * α) * ‖zNext - xStar‖ ^ 2 ≤ _
  have hdesc :=
    (hasLipschitzGrad_finiteSumObj hn hsmooth).apply_le_add_inner_add_div_norm_sq x yNext
  have hyoung : ⟪G x - gTil, yNext - x⟫ ≤ (4 * L)⁻¹ * ‖G x - gTil‖ ^ 2 + L * ‖yNext - x‖ ^ 2 := by
    have hsq : 0 ≤ ‖(2 * L)⁻¹ • (G x - gTil) - (yNext - x)‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      real_inner_smul_left] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq hL.le
    have h1 : L * ((2 * L)⁻¹ ^ 2 * ‖G x - gTil‖ ^ 2) = (4 * L)⁻¹ * ‖G x - gTil‖ ^ 2 := by
      field_simp [hL.ne']; ring
    have h2 : L * (2 * ((2 * L)⁻¹ * ⟪G x - gTil, yNext - x⟫)) = ⟪G x - gTil, yNext - x⟫ := by
      field_simp [hL.ne']
    nlinarith
  have hinner_split : ⟪G x, yNext - x⟫ = ⟪gTil, yNext - x⟫ + ⟪G x - gTil, yNext - x⟫ := by
    rw [inner_sub_left]; ring
  have hy_opt : ⟪gTil, yNext - x⟫ + 3 * L / 2 * ‖yNext - x‖ ^ 2 ≤
      τ₁ * ⟪gTil, zNext - z⟫ + τ₁ / (2 * α) * ‖zNext - z‖ ^ 2 := by
    have hcomp : 0 ≤ 3 * L / 2 * ‖τ₁ • (zNext - z) + (3 * L)⁻¹ • gTil‖ ^ 2 := by positivity
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hτ.le,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (3 * L)⁻¹), mul_pow, mul_pow,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm gTil (zNext - z)] at hcomp
    have hlhs : ⟪gTil, yNext - x⟫ + 3 * L / 2 * ‖yNext - x‖ ^ 2 = -(6 * L)⁻¹ * ‖gTil‖ ^ 2 := by
      rw [show yNext - x = -((3 * L)⁻¹ • gTil) by dsimp only [yNext]; abel, inner_neg_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (3 * L)⁻¹), mul_pow]
      field_simp [hL.ne']; ring
    have hc1 : 3 * L / 2 * (τ₁ ^ 2 * ‖zNext - z‖ ^ 2) = τ₁ / (2 * α) * ‖zNext - z‖ ^ 2 := by
      rw [← mul_assoc, h3Lτ]
    have hc2 : 3 * L / 2 * (2 * (τ₁ * ((3 * L)⁻¹ * ⟪gTil, zNext - z⟫))) =
        τ₁ * ⟪gTil, zNext - z⟫ := by field_simp [hL.ne']
    have hc3 : 3 * L / 2 * ((3 * L)⁻¹ ^ 2 * ‖gTil‖ ^ 2) = (6 * L)⁻¹ * ‖gTil‖ ^ 2 := by
      field_simp [hL.ne']; ring
    rw [hlhs]; nlinarith
  have hz_eq : α • gTil = (z - zNext) + (α * μ) • (x - zNext) := by
    have hθz : (1 + α * μ) • zNext = z + (α * μ) • x - α • gTil := by
      rw [← hθ_eq]; exact smul_inv_smul₀ (by linarith : θ ≠ 0) _
    rw [show (z - zNext) + (α * μ) • (x - zNext) = z + (α * μ) • x - (1 + α * μ) • zNext by
      module, hθz]; abel
  have h3pt_z : 2 * ⟪z - zNext, zNext - xStar⟫ =
      ‖z - xStar‖ ^ 2 - ‖zNext - z‖ ^ 2 - ‖zNext - xStar‖ ^ 2 := by
    have h := norm_add_sq_real (z - zNext) (zNext - xStar)
    rw [sub_add_sub_cancel, norm_sub_rev z zNext] at h; linarith
  have h3pt_x : 2 * ⟪x - zNext, zNext - xStar⟫ ≤ ‖x - xStar‖ ^ 2 - ‖zNext - xStar‖ ^ 2 := by
    have h := norm_add_sq_real (x - zNext) (zNext - xStar)
    rw [sub_add_sub_cancel] at h; linarith [sq_nonneg ‖x - zNext‖]
  have hz_inner : α * ⟪gTil, zNext - xStar⟫ ≤
      (1 / 2 : ℝ) * ‖z - xStar‖ ^ 2 - (1 / 2 : ℝ) * ‖zNext - z‖ ^ 2 -
        θ / 2 * ‖zNext - xStar‖ ^ 2 + α * μ / 2 * ‖x - xStar‖ ^ 2 := by
    have hαg : α * ⟪gTil, zNext - xStar⟫ =
        ⟪z - zNext, zNext - xStar⟫ + (α * μ) * ⟪x - zNext, zNext - xStar⟫ := by
      rw [← real_inner_smul_left, hz_eq, inner_add_left, real_inner_smul_left]
    nlinarith [hαg, h3pt_z, mul_le_mul_of_nonneg_left h3pt_x (by positivity : 0 ≤ α * μ), hθ_eq]
  have hz_scaled : τ₁ * ⟪gTil, zNext - xStar⟫ ≤ τ₁ / (2 * α) * ‖z - xStar‖ ^ 2 -
      τ₁ / (2 * α) * ‖zNext - z‖ ^ 2 - τ₁ * θ / (2 * α) * ‖zNext - xStar‖ ^ 2 +
        τ₁ * μ / 2 * ‖x - xStar‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hz_inner (by positivity : 0 ≤ τ₁ / α)
    have h1 : τ₁ / α * (α * ⟪gTil, zNext - xStar⟫) = τ₁ * ⟪gTil, zNext - xStar⟫ := by
      field_simp [hα.ne']
    have h2 : τ₁ / α * ((1 / 2 : ℝ) * ‖z - xStar‖ ^ 2 - (1 / 2 : ℝ) * ‖zNext - z‖ ^ 2 -
        θ / 2 * ‖zNext - xStar‖ ^ 2 + α * μ / 2 * ‖x - xStar‖ ^ 2) =
        τ₁ / (2 * α) * ‖z - xStar‖ ^ 2 - τ₁ / (2 * α) * ‖zNext - z‖ ^ 2 -
          τ₁ * θ / (2 * α) * ‖zNext - xStar‖ ^ 2 + τ₁ * μ / 2 * ‖x - xStar‖ ^ 2 := by
      field_simp [hα.ne']
    linarith
  have hsplit_g : ⟪gTil, zNext - z⟫ = ⟪gTil, zNext - xStar⟫ + ⟪gTil, xStar - z⟫ := by
    rw [← inner_add_right, sub_add_sub_cancel]
  nlinarith

end VarianceAndStep

section Convergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
  {f : Fin n → H → ℝ} {g : Fin n → H → H}
  (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
  (hsmooth : ∀ i : Fin n, HasLipschitzGrad L (f i) (g i))
  (hstrong : StrongConvexOn univ μ (finiteSumObj f))
include hn hm hμ hμL hconv hsmooth hstrong

/-- **One-step Katyusha expected potential inequality:**
`E_i[F y^+ - F xStar] + (τ₁ * θ / (2 * α)) * E_i[‖z^+ - xStar‖ ^ 2] ≤
(1 / 2 - τ₁) * (F y - F xStar) + (1 / 2) * (F snapshot - F xStar) +
(τ₁ / (2 * α)) * ‖z - xStar‖ ^ 2`. -/
theorem katyushaStep_expected_potential_le (snapshot y z xStar : H) :
    (n : ℝ)⁻¹ * ∑ i : Fin n,
        (finiteSumObj f (katyushaStep g m L μ snapshot i y z).1 - finiteSumObj f xStar) +
      katyushaTau1 m L μ * katyushaTheta m L μ / (2 * katyushaAlpha m L μ) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖(katyushaStep g m L μ snapshot i y z).2 - xStar‖ ^ 2) ≤
      (1 / 2 - katyushaTau1 m L μ) * (finiteSumObj f y - finiteSumObj f xStar) +
        (1 / 2 : ℝ) * (finiteSumObj f snapshot - finiteSumObj f xStar) +
        katyushaTau1 m L μ / (2 * katyushaAlpha m L μ) * ‖z - xStar‖ ^ 2 := by
  have hL : 0 < L := hμ.trans_le hμL; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set F := finiteSumObj f; set G := finiteSumGrad g
  set st := fun i ↦ katyushaStep g m L μ snapshot i y z
  set τ₁ := katyushaTau1 m L μ; set α := katyushaAlpha m L μ; set θ := katyushaTheta m L μ
  have hτ := katyushaTau1_pos hm hμ hL; have hτ_le := katyushaTau1_le_half m L μ
  set x : H := τ₁ • z + (1 / 2 : ℝ) • snapshot + (1 / 2 - τ₁) • y
  have hFsmooth := hasLipschitzGrad_finiteSumObj hn hsmooth
  have havg_const : ∀ c : ℝ, (n : ℝ)⁻¹ * ∑ _i : Fin n, c = c := fun c ↦ by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have havg_pt := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    katyushaStep_pointwise_le hn hm hμ hμL hsmooth snapshot y z xStar i) (inv_nonneg.2 hn_pos.le)
  have havg_unb : (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪katyushaGradEst g snapshot x i, xStar - z⟫ =
      ⟪G x, xStar - z⟫ := by
    rw [← sum_inner, ← real_inner_smul_left, katyushaGradEst_avg_eq hn g snapshot x]
  have hvar_simp : (4 * L)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖G x - katyushaGradEst g snapshot x i‖ ^ 2) ≤
      (1 / 2 : ℝ) * (F snapshot - F x - ⟪G x, snapshot - x⟫) :=
    (mul_le_mul_of_nonneg_left (katyushaGradEst_variance_le hn hconv hsmooth snapshot x)
      (by positivity : (0 : ℝ) ≤ (4 * L)⁻¹)).trans_eq (by field_simp [hL.ne']; ring)
  have hcouple : τ₁ * ⟪G x, xStar - z⟫ - (1 / 2 : ℝ) * ⟪G x, snapshot - x⟫ =
      τ₁ * ⟪G x, xStar - x⟫ + (1 / 2 - τ₁) * ⟪G x, y - x⟫ := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_sub_right,
      ← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
    congr 1; dsimp only [x]; module
  have hsc := hstrong.add_inner_add_half_le_of_hasFDerivAt (hFsmooth.hasFDerivAt x) xStar
  rw [norm_sub_rev xStar x] at hsc
  have hcv := (convexOn_finiteSumObj hconv).add_inner_le_of_hasFDerivAt (hFsmooth.hasFDerivAt x) y
  have hsc_s : τ₁ * ⟪G x, xStar - x⟫ + τ₁ * μ / 2 * ‖x - xStar‖ ^ 2 ≤ τ₁ * (F xStar - F x) := by
    nlinarith [mul_le_mul_of_nonneg_left hsc hτ.le]
  have hcv_s : (1 / 2 - τ₁) * ⟪G x, y - x⟫ ≤ (1 / 2 - τ₁) * (F y - F x) := by
    nlinarith [mul_le_mul_of_nonneg_left hcv (sub_nonneg.2 hτ_le)]
  have hlhs_eq : (n : ℝ)⁻¹ * ∑ i : Fin n,
        ((F (st i).1 - F x) + τ₁ * θ / (2 * α) * ‖(st i).2 - xStar‖ ^ 2) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (F (st i).1 - F xStar) + (F xStar - F x) +
        τ₁ * θ / (2 * α) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖(st i).2 - xStar‖ ^ 2) := by
    have hsplit : ∑ i : Fin n, (F (st i).1 - F x) =
        ∑ i : Fin n, (F (st i).1 - F xStar) + ∑ _i : Fin n, (F xStar - F x) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsplit, mul_add, mul_add, havg_const]; ring
  have hrhs_eq : (n : ℝ)⁻¹ * ∑ i : Fin n,
        ((4 * L)⁻¹ * ‖G x - katyushaGradEst g snapshot x i‖ ^ 2 +
          τ₁ * ⟪katyushaGradEst g snapshot x i, xStar - z⟫ +
          τ₁ / (2 * α) * ‖z - xStar‖ ^ 2 + τ₁ * μ / 2 * ‖x - xStar‖ ^ 2) =
      (4 * L)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖G x - katyushaGradEst g snapshot x i‖ ^ 2) +
        τ₁ * ⟪G x, xStar - z⟫ + τ₁ / (2 * α) * ‖z - xStar‖ ^ 2 + τ₁ * μ / 2 * ‖x - xStar‖ ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, mul_add, mul_add, mul_add, havg_const, havg_const,
      ← havg_unb]; ring
  rw [hlhs_eq, hrhs_eq] at havg_pt; linarith

end Convergence

/-! ### Inner-tape conditional expectation and one-epoch geometric contraction -/

section EpochHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma katyushaInner_update_of_le {n m : ℕ} (g : Fin n → H → H) (L μ : ℝ)
    (snapshot : H) (σ : Fin m → Fin n) (y₀ z₀ : H) (j : Fin m) (i : Fin n) :
    ∀ r : ℕ, r ≤ j.val →
      katyushaInner g m L μ snapshot (Function.update σ j i) y₀ z₀ r =
        katyushaInner g m L μ snapshot σ y₀ z₀ r := by
  intro r; induction r with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hkm : k < m := lt_of_lt_of_le (by omega) j.isLt.le
    have hkj : (⟨k, hkm⟩ : Fin m) ≠ j := fun h ↦ by
      have hval : k = j.val := congrArg Fin.val h; omega
    rw [katyushaInner_succ_of_lt _ _ _ _ _ _ _ _ hkm, katyushaInner_succ_of_lt _ _ _ _ _ _ _ _ hkm,
      Function.update_of_ne hkj, ih (by omega)]

private lemma avg_inner_step_eq {n m : ℕ} (hn : 0 < n) (g : Fin n → H → H) (L μ : ℝ)
    (snapshot y₀ z₀ : H) (j : Fin m) (ψ : H × H → ℝ) :
    ((n ^ m : ℝ))⁻¹ * ∑ σ : Fin m → Fin n,
        ψ (katyushaInner g m L μ snapshot σ y₀ z₀ ((j : ℕ) + 1)) =
      ((n ^ m : ℝ))⁻¹ * ∑ σ : Fin m → Fin n,
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ψ (katyushaStep g m L μ snapshot i
          (katyushaInner g m L μ snapshot σ y₀ z₀ j.val).1
          (katyushaInner g m L μ snapshot σ y₀ z₀ j.val).2)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set inn := fun σ ↦ katyushaInner g m L μ snapshot σ y₀ z₀
  set st := katyushaStep g m L μ snapshot
  have hinv : ∀ p : (Fin m → Fin n) × Fin n,
      (Function.update (Function.update p.1 j p.2) j (p.1 j), Function.update p.1 j p.2 j) = p :=
    fun ⟨σ, i⟩ ↦ Prod.ext (by ext k; by_cases hk : k = j <;> simp [hk]) (by simp)
  let e : (Fin m → Fin n) × Fin n ≃ (Fin m → Fin n) × Fin n :=
    ⟨fun p ↦ (Function.update p.1 j p.2, p.1 j), fun p ↦ (Function.update p.1 j p.2, p.1 j),
      hinv, hinv⟩
  have hsum_eq : ∑ σ : Fin m → Fin n, ∑ i : Fin n, ψ (st i (inn σ j.val).1 (inn σ j.val).2) =
      (n : ℝ) * ∑ σ : Fin m → Fin n, ψ (inn σ ((j : ℕ) + 1)) := calc
    ∑ σ, ∑ i, ψ (st i (inn σ j.val).1 (inn σ j.val).2)
      = ∑ p : (Fin m → Fin n) × Fin n, ψ (st p.2 (inn p.1 j.val).1 (inn p.1 j.val).2) := by
          rw [Fintype.sum_prod_type]
    _ = ∑ p : (Fin m → Fin n) × Fin n,
          ψ (st ((e p).1 j) (inn (e p).1 j.val).1 (inn (e p).1 j.val).2) := by
          refine Finset.sum_congr rfl fun ⟨σ, i⟩ _ ↦ ?_
          have hupd : inn (Function.update σ j i) j.val = inn σ j.val :=
            katyushaInner_update_of_le g L μ snapshot σ y₀ z₀ j i j.val le_rfl
          change ψ (st i (inn σ j.val).1 (inn σ j.val).2) =
            ψ (st (Function.update σ j i j) (inn (Function.update σ j i) j.val).1
              (inn (Function.update σ j i) j.val).2)
          rw [Function.update_self, hupd]
    _ = ∑ p : (Fin m → Fin n) × Fin n, ψ (st (p.1 j) (inn p.1 j.val).1 (inn p.1 j.val).2) :=
          Fintype.sum_equiv e _ _ fun _ ↦ rfl
    _ = ∑ σ : Fin m → Fin n, ∑ _i : Fin n, ψ (inn σ ((j : ℕ) + 1)) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [show inn σ ((j : ℕ) + 1) = st (σ j) (inn σ j.val).1 (inn σ j.val).2 from
            katyushaInner_succ_of_lt _ _ _ _ _ _ _ _ j.isLt]
    _ = (n : ℝ) * ∑ σ : Fin m → Fin n, ψ (inn σ ((j : ℕ) + 1)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum]
  change ((n ^ m : ℝ))⁻¹ * ∑ σ, ψ (inn σ ((j : ℕ) + 1)) =
    ((n ^ m : ℝ))⁻¹ * ∑ σ, ((n : ℝ)⁻¹ * ∑ i, ψ (st i (inn σ j.val).1 (inn σ j.val).2))
  rw [← Finset.mul_sum, hsum_eq]; field_simp [hn_pos.ne']

private lemma katyusha_jensen_snapshot_le {n m : ℕ} (hm : 0 < m) {L μ : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) {f : Fin n → H → ℝ} (g : Fin n → H → H)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i)) (snapshot y₀ z₀ xStar : H) (σ : Fin m → Fin n) :
    katyushaWeightSum m L μ *
        (finiteSumObj f (katyushaEpoch g m L μ snapshot y₀ z₀ σ).1 - finiteSumObj f xStar) ≤
      ∑ j : Fin m, katyushaTheta m L μ ^ (j : ℕ) *
        (finiteSumObj f (katyushaInner g m L μ snapshot σ y₀ z₀ ((j : ℕ) + 1)).1 -
          finiteSumObj f xStar) := by
  set F := finiteSumObj f; set inn := katyushaInner g m L μ snapshot σ y₀ z₀
  set θ := katyushaTheta m L μ; set W := katyushaWeightSum m L μ
  have hθ : 1 < θ := one_lt_katyushaTheta hm hμ hL
  have hW : 0 < W := katyushaWeightSum_pos hm hμ hL
  have hW_eq : ∑ j : Fin m, θ ^ (j : ℕ) = W := by
    dsimp only [W]; rw [katyushaWeightSum_def, ← Fin.sum_univ_eq_sum_range]
  have hconv_sum := (convexOn_finiteSumObj hconv).map_sum_le (t := Finset.univ)
    (w := fun j : Fin m ↦ W⁻¹ * θ ^ (j : ℕ)) (p := fun j : Fin m ↦ (inn ((j : ℕ) + 1)).1)
    (fun j _ ↦ mul_nonneg (inv_nonneg.2 hW.le) (pow_nonneg (by linarith) _))
    (by rw [← Finset.mul_sum, hW_eq, inv_mul_cancel₀ hW.ne']) (fun _ _ ↦ mem_univ _)
  have hsnap_eq : ∑ j : Fin m, (W⁻¹ * θ ^ (j : ℕ)) • (inn ((j : ℕ) + 1)).1 =
      (katyushaEpoch g m L μ snapshot y₀ z₀ σ).1 := by
    rw [katyushaEpoch_def, Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_smul ..
  rw [hsnap_eq] at hconv_sum
  have hmul := mul_le_mul_of_nonneg_left hconv_sum hW.le
  simp only [smul_eq_mul] at hmul
  have hscale : W * ∑ j : Fin m, W⁻¹ * θ ^ (j : ℕ) * F (inn ((j : ℕ) + 1)).1 =
      ∑ j : Fin m, θ ^ (j : ℕ) * F (inn ((j : ℕ) + 1)).1 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hW.ne']
  rw [hscale] at hmul
  have hsub_sum : ∑ j : Fin m, θ ^ (j : ℕ) * (F (inn ((j : ℕ) + 1)).1 - F xStar) =
      (∑ j : Fin m, θ ^ (j : ℕ) * F (inn ((j : ℕ) + 1)).1) - W * F xStar := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hW_eq]
  linarith

private lemma katyusha_telescoping_D_le {m : ℕ} (hm : 0 < m) {L μ : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (D : ℕ → ℝ) (hD_nn : ∀ k, 0 ≤ D k) :
    (1 + katyushaTau1 m L μ) / 2 * (∑ j ∈ Finset.range m, katyushaTheta m L μ ^ j * D (j + 1)) +
      (1 / 2 - katyushaTau1 m L μ) * (1 + katyushaTau1 m L μ) * D m ≤
      (∑ j ∈ Finset.range m, katyushaTheta m L μ ^ j * D (j + 1)) -
        (1 / 2 - katyushaTau1 m L μ) * (∑ j ∈ Finset.range m, katyushaTheta m L μ ^ j * D j) +
        (1 / 2 - katyushaTau1 m L μ) * D 0 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  set τ₁ := katyushaTau1 (m' + 1) L μ; set θ := katyushaTheta (m' + 1) L μ
  have hθ : 1 < θ := one_lt_katyushaTheta hm hμ hL
  have hinner_diff : 0 ≤ ∑ j ∈ Finset.range m',
      θ ^ j * ((1 - τ₁) / 2 - (1 / 2 - τ₁) * θ) * D (j + 1) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _)
      (sub_nonneg.2 (katyusha_inner_coeff_le hm hμ hL))) (hD_nn _)
  have hlast_diff : 0 ≤ ((1 - τ₁) / 2 * θ ^ m' - (1 / 2 - τ₁) * (1 + τ₁)) * D (m' + 1) :=
    mul_nonneg (sub_nonneg.2 (by simpa using katyusha_last_coeff_le hm hμ hL)) (hD_nn _)
  have halg : (∑ j ∈ Finset.range m', θ ^ j * ((1 - τ₁) / 2 - (1 / 2 - τ₁) * θ) * D (j + 1)) +
      ((1 - τ₁) / 2 * θ ^ m' - (1 / 2 - τ₁) * (1 + τ₁)) * D (m' + 1) =
    ((∑ j ∈ Finset.range (m' + 1), θ ^ j * D (j + 1)) -
      (1 / 2 - τ₁) * (∑ j ∈ Finset.range (m' + 1), θ ^ j * D j) + (1 / 2 - τ₁) * D 0) -
    ((1 + τ₁) / 2 * (∑ j ∈ Finset.range (m' + 1), θ ^ j * D (j + 1)) +
      (1 / 2 - τ₁) * (1 + τ₁) * D (m' + 1)) := by
    rw [show ∑ j ∈ Finset.range (m' + 1), θ ^ j * D j =
          D 0 + ∑ j ∈ Finset.range m', θ ^ (j + 1) * D (j + 1) by
            rw [Finset.sum_range_succ']; simp [add_comm],
      Finset.sum_range_succ (fun j ↦ θ ^ j * D (j + 1)) m']
    have hterm : ∀ j : ℕ, θ ^ j * ((1 - τ₁) / 2 - (1 / 2 - τ₁) * θ) * D (j + 1) =
        (1 - τ₁) / 2 * (θ ^ j * D (j + 1)) - (1 / 2 - τ₁) * (θ ^ (j + 1) * D (j + 1)) :=
      fun j ↦ by rw [pow_succ]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  linarith

private lemma integral_katyushaMeasure_succ (S m n : ℕ) (hn : 0 < n)
    (φ : (Fin (S + 1) → Fin m → Fin n) → ℝ) :
    ∫ ω, φ ω ∂katyushaMeasure (S + 1) m n =
      ∫ ω₀, (((n ^ m : ℝ))⁻¹ * ∑ σ : Fin m → Fin n, φ (Fin.snoc ω₀ σ))
        ∂katyushaMeasure S m n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  let e : (Fin S → Fin m → Fin n) × (Fin m → Fin n) ≃ (Fin (S + 1) → Fin m → Fin n) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      invFun := fun ω ↦ (fun s ↦ ω s.castSucc, ω (Fin.last S))
      left_inv := fun ⟨_, _⟩ ↦ by ext s j <;> simp [Fin.snoc_castSucc, Fin.snoc_last]
      right_inv := fun _ ↦ by
        ext s j
        exact Fin.lastCases (by simp [Fin.snoc_last]) (fun _ ↦ by simp [Fin.snoc_castSucc]) s }
  rw [integral_katyushaMeasure_eq_avg, integral_katyushaMeasure_eq_avg]
  have hsum : ∑ ω : Fin (S + 1) → Fin m → Fin n, φ ω =
      ∑ ω₀ : Fin S → Fin m → Fin n, ∑ σ : Fin m → Fin n, φ (Fin.snoc ω₀ σ) := by
    rw [← Fintype.sum_equiv e (fun p ↦ φ (e p)) φ (fun _ ↦ rfl), Fintype.sum_prod_type]; rfl
  rw [hsum, ← Finset.mul_sum]
  simp only [Fintype.card_fun, Fintype.card_fin, pow_succ]; push_cast; field_simp [hn_pos.ne']

private lemma inv_one_add_tau1_pow_le_of_epochs {m S : ℕ} {L μ M₀ τ p : ℝ}
    (hm : 0 < m) (hμ : 0 < μ) (hL : 0 < L) (hS : katyushaEpochs m L μ M₀ τ p ≤ S) :
    (1 + katyushaTau1 m L μ)⁻¹ ^ S ≤ (max 1 (8 * L * M₀ / (p * τ ^ 2)))⁻¹ := by
  set τ₁ := katyushaTau1 m L μ; have hτ : 0 < τ₁ := katyushaTau1_pos hm hμ hL
  set R : ℝ := max 1 (8 * L * M₀ / (p * τ ^ 2))
  have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hS_real : (1 + τ₁) / τ₁ * Real.log R ≤ (S : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hS)
  have hbase : (1 + τ₁)⁻¹ ≤ Real.exp (-(τ₁ / (1 + τ₁))) := by
    rw [show (1 + τ₁)⁻¹ = -(τ₁ / (1 + τ₁)) + 1 by field_simp [show 1 + τ₁ ≠ 0 by linarith]; ring]
    exact Real.add_one_le_exp _
  have hpow := pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) hbase S
  rw [← Real.exp_natCast_mul] at hpow
  have hexp_le : (S : ℝ) * -(τ₁ / (1 + τ₁)) ≤ -Real.log R := by
    have hmul := mul_le_mul_of_nonneg_left hS_real (by positivity : 0 ≤ τ₁ / (1 + τ₁))
    have hcancel : τ₁ / (1 + τ₁) * ((1 + τ₁) / τ₁ * Real.log R) = Real.log R := by
      field_simp [hτ.ne', show 1 + τ₁ ≠ 0 by linarith]
    linarith
  exact (hpow.trans (Real.exp_le_exp.2 hexp_le)).trans_eq
    (by rw [Real.exp_neg, Real.exp_log hR_pos])

end EpochHelpers

section MainTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
  {f : Fin n → H → ℝ} {g : Fin n → H → H}
  (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
  (hsmooth : ∀ i : Fin n, HasLipschitzGrad L (f i) (g i))
  (hstrong : StrongConvexOn univ μ (finiteSumObj f))
include hn hm hμ hμL hconv hsmooth hstrong

/-- **Single-epoch conditional geometric contraction:** starting from `(snapshot, y₀, z₀)`,
the uniform expectation over inner-epoch tapes `σ : Fin m → Fin n` of the post-epoch Lyapunov
energy contracts by at least `(1 + τ₁)⁻¹`. -/
theorem katyushaEpoch_expected_energy_le {xStar : H} (hxStar : IsMinOn (finiteSumObj f) univ xStar)
    (snapshot y₀ z₀ : H) :
    ((n ^ m : ℝ))⁻¹ * ∑ σ : Fin m → Fin n,
        katyushaStateEnergy f m L μ xStar
          (katyushaEpoch g m L μ snapshot y₀ z₀ σ).1
          (katyushaEpoch g m L μ snapshot y₀ z₀ σ).2.1
          (katyushaEpoch g m L μ snapshot y₀ z₀ σ).2.2 ≤
      (1 + katyushaTau1 m L μ)⁻¹ * katyushaStateEnergy f m L μ xStar snapshot y₀ z₀ := by
  have hL : 0 < L := hμ.trans_le hμL
  have hnm_pos : (0 : ℝ) < (n ^ m : ℝ) := pow_pos (Nat.cast_pos.2 hn) m
  set F := finiteSumObj f; set ep := katyushaEpoch g m L μ snapshot y₀ z₀
  set inn := fun σ ↦ katyushaInner g m L μ snapshot σ y₀ z₀
  set τ₁ := katyushaTau1 m L μ; set α := katyushaAlpha m L μ
  set θ := katyushaTheta m L μ; set W := katyushaWeightSum m L μ
  have hτ := katyushaTau1_pos hm hμ hL; have hα := katyushaAlpha_pos hm hμ hL
  have hθ := one_lt_katyushaTheta hm hμ hL
  let D : ℕ → ℝ := fun k ↦ ((n ^ m : ℝ))⁻¹ * ∑ σ : Fin m → Fin n, (F (inn σ k).1 - F xStar)
  let Z : ℕ → ℝ := fun k ↦
    τ₁ / (2 * α) * (((n ^ m : ℝ))⁻¹ * ∑ σ : Fin m → Fin n, ‖(inn σ k).2 - xStar‖ ^ 2)
  set Ssnap : ℝ := ((n ^ m : ℝ))⁻¹ * ∑ σ : Fin m → Fin n, (F (ep σ).1 - F xStar)
  have hD_nn : ∀ k, 0 ≤ D k := fun k ↦ mul_nonneg (inv_nonneg.2 hnm_pos.le)
    (Finset.sum_nonneg fun σ _ ↦ sub_nonneg.2 (hxStar (mem_univ _)))
  have hZ_nn : ∀ k, 0 ≤ Z k := fun k ↦ mul_nonneg (by positivity)
    (mul_nonneg (inv_nonneg.2 hnm_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have havg_const_m : ∀ c : ℝ, ((n ^ m : ℝ))⁻¹ * ∑ _σ : Fin m → Fin n, c = c := fun c ↦ by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]; field_simp [hnm_pos.ne']
  have hD0 : D 0 = F y₀ - F xStar := by
    dsimp only [D, inn]; simp only [katyushaInner_zero]; exact havg_const_m _
  have hZ0 : Z 0 = τ₁ / (2 * α) * ‖z₀ - xStar‖ ^ 2 := by
    dsimp only [Z, inn]; simp only [katyushaInner_zero]; rw [havg_const_m]
  have hstep : ∀ j : Fin m,
      D ((j : ℕ) + 1) + θ * Z ((j : ℕ) + 1) ≤
        (1 / 2 - τ₁) * D j.val + (1 / 2 : ℝ) * (F snapshot - F xStar) + Z j.val := by
    intro j
    have hD_s := avg_inner_step_eq hn g L μ snapshot y₀ z₀ j (fun p ↦ F p.1 - F xStar)
    have hZ_s : θ * Z ((j : ℕ) + 1) = ((n ^ m : ℝ))⁻¹ * ∑ σ : Fin m → Fin n,
        (τ₁ * θ / (2 * α) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖(katyushaStep g m L μ snapshot i (inn σ j.val).1 (inn σ j.val).2).2 - xStar‖ ^ 2)) := by
      dsimp only [Z, inn]
      rw [avg_inner_step_eq hn g L μ snapshot y₀ z₀ j (fun p ↦ ‖p.2 - xStar‖ ^ 2),
        ← mul_assoc, show θ * (τ₁ / (2 * α)) = τ₁ * θ / (2 * α) by ring,
        ← mul_assoc, mul_comm (τ₁ * θ / (2 * α)) ((n ^ m : ℝ))⁻¹, mul_assoc, Finset.mul_sum]
    rw [show D ((j : ℕ) + 1) = _ from hD_s, hZ_s, ← mul_add, ← Finset.sum_add_distrib]
    have hle := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun σ _ ↦
      katyushaStep_expected_potential_le hn hm hμ hμL hconv hsmooth hstrong snapshot
        (inn σ j.val).1 (inn σ j.val).2 xStar) (inv_nonneg.2 hnm_pos.le)
    refine hle.trans_eq ?_
    simp only [Finset.sum_add_distrib, mul_add]
    rw [havg_const_m, ← Finset.mul_sum, ← Finset.mul_sum]; dsimp only [D, Z]; ring
  have hweighted := Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_left (hstep j) (pow_nonneg (by linarith : 0 ≤ θ) (j : ℕ))
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ θ ^ j * (D (j + 1) + θ * Z (j + 1))),
    Fin.sum_univ_eq_sum_range (fun j ↦ θ ^ j * ((1 / 2 - τ₁) * D j +
      (1 / 2 : ℝ) * (F snapshot - F xStar) + Z j))] at hweighted
  have hZ_tele : ∑ j ∈ Finset.range m, θ ^ (j + 1) * Z (j + 1) -
      ∑ j ∈ Finset.range m, θ ^ j * Z j = θ ^ m * Z m - Z 0 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub (fun j ↦ θ ^ j * Z j) m]; simp
  have hD_comb : (1 + τ₁) / 2 * (∑ j ∈ Finset.range m, θ ^ j * D (j + 1)) +
      (1 / 2 - τ₁) * (1 + τ₁) * D m ≤
      (∑ j ∈ Finset.range m, θ ^ j * D (j + 1)) -
        (1 / 2 - τ₁) * (∑ j ∈ Finset.range m, θ ^ j * D j) + (1 / 2 - τ₁) * D 0 :=
    katyusha_telescoping_D_le hm hμ hL D hD_nn
  have hjensen : W * Ssnap ≤ ∑ j ∈ Finset.range m, θ ^ j * D (j + 1) := by
    have havg := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun σ _ ↦
      katyusha_jensen_snapshot_le hm hμ hL g hconv snapshot y₀ z₀ xStar σ)
      (inv_nonneg.2 hnm_pos.le)
    refine (le_of_eq (by dsimp only [Ssnap]; rw [← Finset.mul_sum]; ring)).trans (havg.trans_eq ?_)
    rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range (fun j ↦ θ ^ j * D (j + 1)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [D]; rw [← Finset.mul_sum]; ring
  have hLHS_exp : ∑ j ∈ Finset.range m, θ ^ j * (D (j + 1) + θ * Z (j + 1)) =
      (∑ j ∈ Finset.range m, θ ^ j * D (j + 1)) +
        ∑ j ∈ Finset.range m, θ ^ (j + 1) * Z (j + 1) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
  have hRHS_exp : ∑ j ∈ Finset.range m, θ ^ j * ((1 / 2 - τ₁) * D j +
        (1 / 2 : ℝ) * (F snapshot - F xStar) + Z j) =
      (1 / 2 - τ₁) * (∑ j ∈ Finset.range m, θ ^ j * D j) +
        W / 2 * (F snapshot - F xStar) + ∑ j ∈ Finset.range m, θ ^ j * Z j := by
    have h1 : ∀ j, θ ^ j * ((1 / 2 - τ₁) * D j + (1 / 2 : ℝ) * (F snapshot - F xStar) + Z j) =
        (1 / 2 - τ₁) * (θ ^ j * D j) + θ ^ j * ((1 / 2 : ℝ) * (F snapshot - F xStar)) +
          θ ^ j * Z j := fun _ ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [show ∑ x ∈ Finset.range m, θ ^ x = W from rfl]; ring
  rw [hLHS_exp, hRHS_exp] at hweighted
  have hZ_pow : (1 + τ₁) * Z m ≤ θ ^ m * Z m :=
    mul_le_mul_of_nonneg_right (one_add_katyushaTau1_le_theta_pow hm hμ hL) (hZ_nn _)
  have hpost_eq : ((n ^ m : ℝ))⁻¹ * ∑ σ : Fin m → Fin n,
        katyushaStateEnergy f m L μ xStar (ep σ).1 (ep σ).2.1 (ep σ).2.2 =
      W / 2 * Ssnap + (1 / 2 - τ₁) * D m + Z m := by
    dsimp only [Ssnap, D, Z, W, τ₁, α, F, inn]
    simp only [katyushaStateEnergy_def, ep, katyushaEpoch_def, Finset.sum_add_distrib,
      ← Finset.mul_sum, mul_add]; ring
  have hcombined : (1 + τ₁) * (((n ^ m : ℝ))⁻¹ * ∑ σ : Fin m → Fin n,
        katyushaStateEnergy f m L μ xStar (ep σ).1 (ep σ).2.1 (ep σ).2.2) ≤
      katyushaStateEnergy f m L μ xStar snapshot y₀ z₀ := by
    rw [hpost_eq]
    change (1 + τ₁) * (W / 2 * Ssnap + (1 / 2 - τ₁) * D m + Z m) ≤
      W / 2 * (F snapshot - F xStar) + (1 / 2 - τ₁) * (F y₀ - F xStar) +
        τ₁ / (2 * α) * ‖z₀ - xStar‖ ^ 2
    have hj_s := mul_le_mul_of_nonneg_left hjensen (by positivity : 0 ≤ (1 + τ₁) / 2)
    have hdist : (1 + τ₁) * (W / 2 * Ssnap + (1 / 2 - τ₁) * D m + Z m) =
      (1 + τ₁) / 2 * (W * Ssnap) + (1 / 2 - τ₁) * (1 + τ₁) * D m + (1 + τ₁) * Z m := by ring
    rw [← hD0, ← hZ0]; linarith
  have h1τ : 0 < 1 + τ₁ := by linarith
  have hmul := mul_le_mul_of_nonneg_left hcombined (inv_nonneg.2 h1τ.le)
  rwa [← mul_assoc, inv_mul_cancel₀ h1τ.ne', one_mul] at hmul

/-- **One-epoch Katyusha geometric contraction:** for every `S : ℕ`,
`katyushaEnergy (S + 1) ≤ (1 + τ₁)⁻¹ * katyushaEnergy S`. -/
theorem katyushaEnergy_succ_le {xStar : H} (hxStar : IsMinOn (finiteSumObj f) univ xStar)
    (xInit : H) (S : ℕ) :
    katyushaEnergy f g m L μ xInit xStar (S + 1) ≤
      (1 + katyushaTau1 m L μ)⁻¹ * katyushaEnergy f g m L μ xInit xStar S := by
  rw [katyushaEnergy_def, integral_katyushaMeasure_succ S m n hn]
  have hsnoc : ∀ (ω₀ : Fin S → Fin m → Fin n) (σ : Fin m → Fin n),
      katyushaState g m L μ xInit (S + 1) (Fin.snoc ω₀ σ) =
        katyushaEpoch g m L μ (katyushaState g m L μ xInit S ω₀).1
          (katyushaState g m L μ xInit S ω₀).2.1 (katyushaState g m L μ xInit S ω₀).2.2 σ :=
    fun _ _ ↦ by simp only [katyushaState_succ, Fin.snoc_castSucc, Fin.snoc_last]
  simp_rw [hsnoc]
  rw [integral_katyushaMeasure_eq_avg, katyushaEnergy_def, integral_katyushaMeasure_eq_avg]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun ω₀ _ ↦
    katyushaEpoch_expected_energy_le hn hm hμ hμL hconv hsmooth hstrong hxStar
      (katyushaState g m L μ xInit S ω₀).1 (katyushaState g m L μ xInit S ω₀).2.1
      (katyushaState g m L μ xInit S ω₀).2.2
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (Nat.cast_nonneg _))).trans_eq
    (by rw [← Finset.mul_sum]; ring)

/-- **`S`-epoch Katyusha Lyapunov energy contraction:**
`katyushaEnergy S ≤ (1 + τ₁)⁻¹ ^ S * katyushaEnergy 0`. -/
theorem katyushaEnergy_le_pow_mul {xStar : H} (hxStar : IsMinOn (finiteSumObj f) univ xStar)
    (xInit : H) (S : ℕ) :
    katyushaEnergy f g m L μ xInit xStar S ≤
      (1 + katyushaTau1 m L μ)⁻¹ ^ S * katyushaEnergy f g m L μ xInit xStar 0 := by
  have hτ := katyushaTau1_pos hm hμ (hμ.trans_le hμL)
  induction S with
  | zero => simp
  | succ s ih =>
    exact ((katyushaEnergy_succ_le hn hm hμ hμL hconv hsmooth hstrong hxStar xInit s).trans
      (mul_le_mul_of_nonneg_left ih (inv_nonneg.2 (by linarith)))).trans_eq (by rw [pow_succ]; ring)

omit hn hconv hsmooth in
/-- Initial Lyapunov energy upper bound `katyushaEnergy 0 ≤ 2 * W * (F xInit - F xStar)`. -/
theorem katyushaEnergy_zero_le {xStar : H} (hxStar : IsMinOn (finiteSumObj f) univ xStar)
    (xInit : H) :
    katyushaEnergy f g m L μ xInit xStar 0 ≤
      2 * katyushaWeightSum m L μ * (finiteSumObj f xInit - finiteSumObj f xStar) := by
  have hL : 0 < L := hμ.trans_le hμL
  have hτ := katyushaTau1_pos hm hμ hL; have hα := katyushaAlpha_pos hm hμ hL
  have hW_ge := natCast_le_katyushaWeightSum hm hμ hL
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hgap_nn : 0 ≤ finiteSumObj f xInit - finiteSumObj f xStar :=
    sub_nonneg.2 (hxStar (mem_univ xInit))
  have hdist : katyushaTau1 m L μ / (2 * katyushaAlpha m L μ) * ‖xInit - xStar‖ ^ 2 ≤
      katyushaTau1 m L μ / (katyushaAlpha m L μ * μ) *
        (finiteSumObj f xInit - finiteSumObj f xStar) :=
    (le_of_eq (by field_simp [hα.ne', hμ.ne'])).trans (mul_le_mul_of_nonneg_left
      (hstrong.half_mul_norm_sub_sq_le_of_isMin hxStar xInit)
      (by positivity : 0 ≤ katyushaTau1 m L μ / (katyushaAlpha m L μ * μ)))
  have hratio : katyushaTau1 m L μ / (katyushaAlpha m L μ * μ) ≤ katyushaWeightSum m L μ :=
    ((div_le_iff₀ (mul_pos hα hμ)).2 (katyushaTau1_le_mul_alpha_mul hm hμ hL)).trans hW_ge
  rw [katyushaEnergy_zero, katyushaStateEnergy_def]; nlinarith

/-- **`S`-epoch expected suboptimality linear convergence:**
`∫ ω, (F (katyushaSnapshot S ω) - F xStar) ∂P ≤ 4 * (1 + τ₁)⁻¹ ^ S * (F xInit - F xStar)`. -/
theorem katyusha_expected_suboptimality_le {xStar : H}
    (hxStar : IsMinOn (finiteSumObj f) univ xStar) (xInit : H) (S : ℕ) :
    ∫ ω, (finiteSumObj f (katyushaSnapshot g m L μ xInit S ω) - finiteSumObj f xStar)
        ∂katyushaMeasure S m n ≤
      4 * (1 + katyushaTau1 m L μ)⁻¹ ^ S * (finiteSumObj f xInit - finiteSumObj f xStar) := by
  have hL : 0 < L := hμ.trans_le hμL
  set F := finiteSumObj f; set P := katyushaMeasure S m n
  set snap := katyushaSnapshot g m L μ xInit S
  set W := katyushaWeightSum m L μ; set τ₁ := katyushaTau1 m L μ
  have hW : 0 < W := katyushaWeightSum_pos hm hμ hL
  have hτ : 0 < τ₁ := katyushaTau1_pos hm hμ hL
  have hα := katyushaAlpha_pos hm hμ hL
  have h2_nn : 0 ≤ (1 / 2 - τ₁) *
      ∫ ω, (F (katyushaState g m L μ xInit S ω).2.1 - F xStar) ∂P := by
    rw [integral_katyushaMeasure_eq_avg]
    exact mul_nonneg (sub_nonneg.2 (katyushaTau1_le_half m L μ))
      (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ sub_nonneg.2 (hxStar (mem_univ _))))
  have h3_nn : 0 ≤ τ₁ / (2 * katyushaAlpha m L μ) *
      ∫ ω, ‖(katyushaState g m L μ xInit S ω).2.2 - xStar‖ ^ 2 ∂P := by
    rw [integral_katyushaMeasure_eq_avg]
    exact mul_nonneg (by positivity) (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have henergy : W / 2 * (∫ ω, (F (snap ω) - F xStar) ∂P) ≤
      2 * W * (1 + τ₁)⁻¹ ^ S * (F xInit - F xStar) := by
    have h1 := katyushaEnergy_le_pow_mul hn hm hμ hμL hconv hsmooth hstrong hxStar xInit S
    have h0 := katyushaEnergy_zero_le hm hμ hμL (g := g) hstrong hxStar xInit
    rw [katyushaEnergy_eq_weighted_integrals] at h1
    linarith [h1.trans (mul_le_mul_of_nonneg_left h0 (pow_nonneg (inv_nonneg.2 (by linarith)) S))]
  have hmul := mul_le_mul_of_nonneg_left henergy (by positivity : 0 ≤ 2 / W)
  have hlhs : 2 / W * (W / 2 * ∫ ω, (F (snap ω) - F xStar) ∂P) =
      ∫ ω, (F (snap ω) - F xStar) ∂P := by field_simp [hW.ne']
  have hrhs : 2 / W * (2 * W * (1 + τ₁)⁻¹ ^ S * (F xInit - F xStar)) =
      4 * (1 + τ₁)⁻¹ ^ S * (F xInit - F xStar) := by field_simp [hW.ne']; ring
  linarith

/-- **`S`-epoch expected suboptimality bound in initial gradient norm:**
`∫ ω, (F (katyushaSnapshot S ω) - F xStar) ∂P ≤
4 * (1 + τ₁)⁻¹ ^ S * (‖∇F xInit‖ ^ 2 / (2 * μ))`. -/
theorem katyusha_expected_suboptimality_le_grad_sq {xStar : H}
    (hxStar : IsMinOn (finiteSumObj f) univ xStar) (xInit : H) (S : ℕ) :
    ∫ ω, (finiteSumObj f (katyushaSnapshot g m L μ xInit S ω) - finiteSumObj f xStar)
        ∂katyushaMeasure S m n ≤
      4 * (1 + katyushaTau1 m L μ)⁻¹ ^ S * (‖finiteSumGrad g xInit‖ ^ 2 / (2 * μ)) := by
  have hτ := katyushaTau1_pos hm hμ (hμ.trans_le hμL)
  have hpl := sub_le_norm_grad_sq_div_two_mul_of_strongConvexOn hμ hstrong
    (hasLipschitzGrad_finiteSumObj hn hsmooth).hasFDerivAt xInit xStar
  exact (katyusha_expected_suboptimality_le hn hm hμ hμL hconv hsmooth hstrong hxStar xInit S).trans
    (mul_le_mul_of_nonneg_left hpl (by positivity))

/-- **Residual tail probability guarantee:** whenever `F xInit - F xStar ≤ M₀` and
`S ≥ katyushaEpochs m L μ M₀ τ p`, `P.real {ω | τ < ‖∇F (katyushaSnapshot S ω)‖} ≤ p`. -/
theorem katyusha_grad_tail_prob_le {S : ℕ} {M₀ τ p : ℝ} (hτ : 0 < τ) (hp : 0 < p)
    {xStar : H} (hxStar : IsMinOn (finiteSumObj f) univ xStar) (xInit : H)
    (hM₀ : finiteSumObj f xInit - finiteSumObj f xStar ≤ M₀)
    (hS : katyushaEpochs m L μ M₀ τ p ≤ S) :
    (katyushaMeasure S m n).real
        {ω | τ < ‖finiteSumGrad g (katyushaSnapshot g m L μ xInit S ω)‖} ≤ p := by
  have hL : 0 < L := hμ.trans_le hμL; have hFsmooth := hasLipschitzGrad_finiteSumObj hn hsmooth
  set F := finiteSumObj f; set G := finiteSumGrad g
  set P := katyushaMeasure S m n; set snap := katyushaSnapshot g m L μ xInit S
  have hM₀_nn : 0 ≤ M₀ := (sub_nonneg.2 (hxStar (mem_univ xInit))).trans hM₀
  have hE_grad : ∫ ω, ‖G (snap ω)‖ ^ 2 ∂P ≤ p * τ ^ 2 := by
    have hint_le : ∫ ω, ‖G (snap ω)‖ ^ 2 ∂P ≤ 2 * L * ∫ ω, (F (snap ω) - F xStar) ∂P := by
      rw [integral_katyushaMeasure_eq_avg, integral_katyushaMeasure_eq_avg]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ ↦
        hFsmooth.norm_grad_sq_le_two_mul_sub_of_isMin hxStar _)
        (inv_nonneg.2 (Nat.cast_nonneg _))).trans_eq ?_
      rw [← Finset.mul_sum]; ring
    have hsub :=
      katyusha_expected_suboptimality_le hn hm hμ hμL hconv hsmooth hstrong hxStar xInit S
    set R : ℝ := max 1 (8 * L * M₀ / (p * τ ^ 2))
    have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
    have hle_R : 8 * L * M₀ / (p * τ ^ 2) ≤ R := le_max_right _ _
    have h8_le : 8 * L * M₀ * R⁻¹ ≤ p * τ ^ 2 :=
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < p * τ ^ 2)).1 hle_R)
        (inv_nonneg.2 hR_pos.le)).trans_eq (by field_simp [hR_pos.ne'])
    have hτ1 := katyushaTau1_pos hm hμ hL
    have hchain : 2 * L * (4 * (1 + katyushaTau1 m L μ)⁻¹ ^ S * (F xInit - F xStar)) ≤
        8 * L * M₀ * R⁻¹ :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM₀ (by positivity))
        (by positivity)).trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left
          (inv_one_add_tau1_pow_le_of_epochs hm hμ hL hS) (by positivity)))
    exact (hint_le.trans (mul_le_mul_of_nonneg_left hsub (by positivity))).trans
      (hchain.trans h8_le)
  classical
  set A : Set (Fin S → Fin m → Fin n) := {ω | τ < ‖G (snap ω)‖}
  have hind_le : ∀ ω, A.indicator (fun _ ↦ τ ^ 2) ω ≤ ‖G (snap ω)‖ ^ 2 := fun ω ↦ by
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]; exact pow_le_pow_left₀ hτ.le (le_of_lt hω) 2
    · rw [Set.indicator_of_notMem hω]; exact sq_nonneg _
  have hmarkov : τ ^ 2 * P.real A ≤ ∫ ω, ‖G (snap ω)‖ ^ 2 ∂P := by
    have hLHS : τ ^ 2 * P.real A = ∫ ω, A.indicator (fun _ ↦ τ ^ 2) ω ∂P := by
      rw [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_comm]
    rw [hLHS, integral_katyushaMeasure_eq_avg, integral_katyushaMeasure_eq_avg]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ ↦ hind_le ω)
      (inv_nonneg.2 (Nat.cast_nonneg _))
  exact le_of_mul_le_mul_left (by linarith : τ ^ 2 * P.real A ≤ τ ^ 2 * p) (sq_pos_of_pos hτ)

/-- **Hilbert-space residual tail probability guarantee without explicit minimizer:** on a real
Hilbert space, whenever `‖∇F xInit‖ ^ 2 / (2 * μ) ≤ M₀` and `S ≥ katyushaEpochs m L μ M₀ τ p`,
`P.real {ω | τ < ‖∇F (katyushaSnapshot S ω)‖} ≤ p`. -/
theorem katyusha_grad_tail_prob_le_of_grad_sq [CompleteSpace H] {S : ℕ} {M₀ τ p : ℝ}
    (hτ : 0 < τ) (hp : 0 < p) (xInit : H)
    (hM₀ : ‖finiteSumGrad g xInit‖ ^ 2 / (2 * μ) ≤ M₀)
    (hS : katyushaEpochs m L μ M₀ τ p ≤ S) :
    (katyushaMeasure S m n).real
        {ω | τ < ‖finiteSumGrad g (katyushaSnapshot g m L μ xInit S ω)‖} ≤ p := by
  obtain ⟨xStar, hxStar, _⟩ :=
    existsUnique_isMinOn_finiteSumObj_of_strongConvexOn hn hμ hsmooth hstrong
  have hgap : finiteSumObj f xInit - finiteSumObj f xStar ≤ M₀ :=
    (sub_le_norm_grad_sq_div_two_mul_of_strongConvexOn hμ hstrong
      (hasLipschitzGrad_finiteSumObj hn hsmooth).hasFDerivAt xInit xStar).trans hM₀
  exact katyusha_grad_tail_prob_le hn hm hμ hμL hconv hsmooth hstrong hτ hp hxStar xInit hgap hS

end MainTheorems

/-! ### Non-vacuity witness on `ℝ` -/

section Witness

private lemma quad_convex_smooth (a c L : ℝ) (ha : 0 ≤ a) (haL : 2 * a ≤ L) :
    ConvexOn ℝ univ (fun x : ℝ ↦ a * (x - c) ^ 2) ∧
      HasLipschitzGrad L (fun x : ℝ ↦ a * (x - c) ^ 2) (fun x : ℝ ↦ 2 * a * (x - c)) := by
  refine ⟨⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩,
    ⟨by linarith, fun x ↦ ?_, fun x y ↦ ?_⟩⟩
  · simp only [smul_eq_mul]
    have hdiff : s * (a * (x - c) ^ 2) + t * (a * (y - c) ^ 2) - a * (s * x + t * y - c) ^ 2 =
        a * s * t * (x - y) ^ 2 := by rw [show s = 1 - t by linarith]; ring
    linarith [show 0 ≤ a * s * t * (x - y) ^ 2 by positivity]
  · have h0 : HasDerivAt (fun u : ℝ ↦ u - c) 1 x := (hasDerivAt_id x).sub_const c
    have hd : HasDerivAt (fun u : ℝ ↦ a * (u - c) ^ 2) (2 * a * (x - c)) x := by
      convert (h0.mul h0).const_mul a using 1
      · ext u; simp only [Pi.mul_apply]; ring
      · ring
    refine hd.hasFDerivAt.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v; simp
  · rw [show 2 * a * (x - c) - 2 * a * (y - c) = (2 * a) * (x - y) by ring, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_right haL (abs_nonneg _)

/-- **Concrete non-interpolating quadratic witness on `ℝ`:** with `n = 2`, `m = 4 = 2 * n`,
`L = 6`, `μ = 1`, `f 0 x = (x - 1) ^ 2 / 2`, `f 1 x = 3 * (x + 1) ^ 2`, and `xInit = 1`, all
Katyusha hypotheses hold simultaneously, the accelerated branch `τ₁ < 1 / 2` is active, the initial
gap is strictly positive (`36 / 7 > 0`), and fixed-epoch Katyusha achieves geometric expected
suboptimality decay together with the `O((n + √(n L / μ)) log(…))` oracle complexity bound. -/
theorem exists_nontrivial_katyusha_witness :
    ∃ (f : Fin 2 → ℝ → ℝ) (g : Fin 2 → ℝ → ℝ) (xInit xStar : ℝ),
      (∀ i : Fin 2, ConvexOn ℝ univ (f i)) ∧
      (∀ i : Fin 2, HasLipschitzGrad 6 (f i) (g i)) ∧
      StrongConvexOn univ 1 (finiteSumObj f) ∧
      IsMinOn (finiteSumObj f) univ xStar ∧
      0 < finiteSumObj f xInit - finiteSumObj f xStar ∧
      katyushaTau1 4 6 1 < 1 / 2 ∧
      (∀ S : ℕ, ∫ ω, (finiteSumObj f (katyushaSnapshot g 4 6 1 xInit S ω) - finiteSumObj f xStar)
          ∂katyushaMeasure S 4 2 ≤
        4 * (1 + katyushaTau1 4 6 1)⁻¹ ^ S * (finiteSumObj f xInit - finiteSumObj f xStar)) ∧
      ((katyushaOracleCalls 2 4 (katyushaEpochs 4 6 1 6 1 (1 / 4)) : ℝ) ≤
        15 * (2 + Real.sqrt (2 * 6 / 1)) *
          (Real.log (max 1 (8 * 6 * 6 / ((1 / 4) * 1 ^ 2))) + 1)) := by
  let f : Fin 2 → ℝ → ℝ := fun i x ↦ if i.val = 0 then 1 / 2 * (x - 1) ^ 2 else 3 * (x - (-1)) ^ 2
  let g : Fin 2 → ℝ → ℝ := fun i x ↦ if i.val = 0 then 2 * (1 / 2) * (x - 1) else 2 * 3 * (x - (-1))
  have hq0 := quad_convex_smooth (1 / 2) 1 6 (by norm_num) (by norm_num)
  have hq1 := quad_convex_smooth 3 (-1) 6 (by norm_num) (by norm_num)
  have hf_val : ∀ x : ℝ, finiteSumObj f x = 7 / 4 * x ^ 2 + 5 / 2 * x + 7 / 4 := fun x ↦ by
    simp only [finiteSumObj_def, Fin.sum_univ_two, f]; norm_num; ring
  have hconv : ∀ i : Fin 2, ConvexOn ℝ univ (f i) := fun i ↦ by
    fin_cases i; exacts [hq0.1, hq1.1]
  have hsmooth : ∀ i : Fin 2, HasLipschitzGrad 6 (f i) (g i) := fun i ↦ by
    fin_cases i; exacts [hq0.2, hq1.2]
  have hstrong : StrongConvexOn univ 1 (finiteSumObj f) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [hf_val, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    have hnn : 0 ≤ 5 / 4 * a * b * (x - y) ^ 2 := by positivity
    nlinarith [show a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 by
      rw [show a = 1 - b by linarith]; ring]
  have hmin : IsMinOn (finiteSumObj f) univ (-5 / 7 : ℝ) := fun x _ ↦ by
    change finiteSumObj f (-5 / 7) ≤ finiteSumObj f x
    rw [hf_val, hf_val]; linarith [show 0 ≤ 7 / 4 * (x + 5 / 7) ^ 2 by positivity]
  have hgap_pos : 0 < finiteSumObj f 1 - finiteSumObj f (-5 / 7) := by
    rw [hf_val, hf_val]; norm_num
  have htau1_lt : katyushaTau1 4 6 1 < 1 / 2 := by
    rw [katyushaTau1_def, min_lt_iff]; right; rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨f, g, 1, -5 / 7, hconv, hsmooth, hstrong, hmin, hgap_pos, htau1_lt,
    fun S ↦ katyusha_expected_suboptimality_le (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hconv hsmooth hstrong hmin 1 S, ?_⟩
  simpa using katyushaOracleCalls_two_mul_le (n := 2) (L := 6) (μ := 1) (M₀ := 6) (τ := 1)
    (p := 1 / 4) (by norm_num) (by norm_num) (by norm_num)

end Witness

end TauCeti

end
