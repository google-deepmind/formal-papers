module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.SoftmaxPolicy

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Soft Performance Difference, Non-Uniform Polyak–Łojasiewicz Inequality, and Horizon Scaling

Information-theoretic and global optimization geometry for tabular softmax policies in
finite-state, finite-action entropy-regularized discounted Markov decision processes: discrete
Kullback–Leibler nonnegativity and Pinsker's $\ell_1$ inequality on `PMF`, the exact
entropy-regularized soft performance difference identity and total-variation quadratic growth, the
visitation mismatch ratio (`mdpVisitationRatioSup`) and non-uniform Polyak–Łojasiewicz inequality
(`softmaxPlConst`, `norm_softmaxRegGrad_sq_ge_softmaxPlConst_mul_sub`, Mei, Xiao, Szepesvári, and
Schuurmans, 2020), compactness of row-centered exploration superlevel sets, and sharpness of the
effective-horizon factor $(1 - \gamma)$ on `Fin 2`.

## Source correspondence

Corresponds to `SoftmaxPolyakLojasiewicz.tex`:
- discrete KL nonnegativity and Pinsker bound.
- soft performance difference and quadratic growth.
-
: `mdpVisitationRatioSup`, `softmaxPlConst`, PL inequality.
- superlevel boundedness, compactness, PL dominance.
- `exists_softmaxPlConst_one_sub_sharp_fin_two`.

## References

* Wouter Jongeneel, Daniel Kuhn, Mengmeng Li, *A Large Deviations Perspective on Policy Gradient
  Algorithms*, arXiv:2311.07411 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace

namespace ProbabilityTheory

/-! ### Discrete KL Divergence and Pinsker's Inequality on `PMF` -/

section DiscretePinsker
variable {A : Type*} [Fintype A]

omit [Fintype A] in
private lemma sub_le_toReal_mul_log_div {p q : PMF A} {a : A} (hq : 0 < (q a).toReal) :
    (p a).toReal - (q a).toReal ≤ (p a).toReal * Real.log ((p a).toReal / (q a).toReal) := by
  by_cases hp : (p a).toReal = 0
  · simp [hp, hq.le]
  · have hp_pos : 0 < (p a).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hq hp_pos)
    have hinv : Real.log ((q a).toReal / (p a).toReal) =
        -Real.log ((p a).toReal / (q a).toReal) := by
      rw [Real.log_div hq.ne' hp_pos.ne', Real.log_div hp_pos.ne' hq.ne']; ring
    rw [hinv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
    have hcancel : (p a).toReal * ((q a).toReal / (p a).toReal - 1) =
        (q a).toReal - (p a).toReal := by field_simp [hp_pos.ne']
    linarith

/-- Gibbs' inequality for finite `PMF`s: discrete Kullback–Leibler divergence is nonnegative
whenever the reference distribution has full support. -/
theorem sum_toReal_mul_log_div_nonneg (p q : PMF A) (hq : ∀ a : A, 0 < (q a).toReal) :
    0 ≤ ∑ a : A, (p a).toReal * Real.log ((p a).toReal / (q a).toReal) := by
  calc (0 : ℝ) = ∑ a : A, ((p a).toReal - (q a).toReal) := by
        rw [Finset.sum_sub_distrib, PMF.sum_toReal_eq_one, PMF.sum_toReal_eq_one, sub_self]
    _ ≤ ∑ a : A, (p a).toReal * Real.log ((p a).toReal / (q a).toReal) :=
        Finset.sum_le_sum fun a _ ↦ sub_le_toReal_mul_log_div (hq a)

/-- Discrete Pinsker inequality on a finite `PMF`: the squared $\ell_1$ distance between `p` and
a full-support reference `q` is at most twice $D_{\mathrm{KL}}(p \Vert q)$. -/
theorem sq_sum_abs_toReal_sub_le_two_mul_sum_kl (p q : PMF A) (hq : ∀ a : A, 0 < (q a).toReal) :
    (∑ a : A, |(p a).toReal - (q a).toReal|) ^ 2 ≤
      2 * ∑ a : A, (p a).toReal * Real.log ((p a).toReal / (q a).toReal) := by
  classical
  let _ : MeasurableSpace A := ⊤; have _ : DiscreteMeasurableSpace A := ⟨fun _ ↦ trivial⟩
  let μ : MeasureTheory.Measure A := p.toMeasure; let ν : MeasureTheory.Measure A := q.toMeasure
  have hμ_sing : ∀ a : A, μ.real {a} = (p a).toReal := fun a ↦ by
    simp [μ, MeasureTheory.Measure.real, PMF.toMeasure_apply_singleton a trivial]
  have hν_sing : ∀ a : A, ν.real {a} = (q a).toReal := fun a ↦ by
    simp [ν, MeasureTheory.Measure.real, PMF.toMeasure_apply_singleton a trivial]
  have hν_ne : ∀ a : A, ν {a} ≠ 0 := fun a h0 ↦ by
    have h1 := hq a; rw [← hν_sing a, MeasureTheory.Measure.real, h0] at h1; simp at h1
  have hkl : InformationTheory.klDiv μ ν = ENNReal.ofReal
      (∑ a : A, (p a).toReal * Real.log ((p a).toReal / (q a).toReal)) := by
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hν_ne]
    simp_rw [hμ_sing, hν_sing, MeasureTheory.probReal_univ, add_sub_cancel_right]
  let s : Finset A := Finset.univ.filter fun a ↦ (q a).toReal ≤ (p a).toReal
  have hμ_s : μ.real (s : Set A) = ∑ a ∈ s, (p a).toReal := by
    rw [MeasureTheory.Measure.real, PMF.toMeasure_apply_finset p s,
      ENNReal.toReal_sum (fun a _ ↦ p.apply_ne_top a)]
  have hν_s : ν.real (s : Set A) = ∑ a ∈ s, (q a).toReal := by
    rw [MeasureTheory.Measure.real, PMF.toMeasure_apply_finset q s,
      ENNReal.toReal_sum (fun a _ ↦ q.apply_ne_top a)]
  have htv : ∑ a : A, |(p a).toReal - (q a).toReal| =
      2 * (μ.real (s : Set A) - ν.real (s : Set A)) := by
    rw [hμ_s, hν_s, ← Finset.sum_sub_distrib]
    have hsplit_abs := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun a : A ↦ (q a).toReal ≤ (p a).toReal) (fun a : A ↦ |(p a).toReal - (q a).toReal|)).symm
    have hsplit_diff := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun a : A ↦ (q a).toReal ≤ (p a).toReal) (fun a : A ↦ (p a).toReal - (q a).toReal)).symm
    have htot : ∑ a : A, ((p a).toReal - (q a).toReal) = 0 := by
      rw [Finset.sum_sub_distrib, PMF.sum_toReal_eq_one, PMF.sum_toReal_eq_one, sub_self]
    have hpos : ∑ a ∈ s, |(p a).toReal - (q a).toReal| = ∑ a ∈ s, ((p a).toReal - (q a).toReal) :=
      Finset.sum_congr rfl fun a ha ↦ abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp ha).2)
    have hneg : ∑ a ∈ Finset.univ.filter (fun a ↦ ¬ (q a).toReal ≤ (p a).toReal),
          |(p a).toReal - (q a).toReal| =
        -∑ a ∈ Finset.univ.filter (fun a ↦ ¬ (q a).toReal ≤ (p a).toReal),
          ((p a).toReal - (q a).toReal) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a ha ↦
        abs_of_neg (sub_neg.mpr (not_le.mp (Finset.mem_filter.mp ha).2))
    change ∑ a : A, |(p a).toReal - (q a).toReal| = 2 * ∑ a ∈ s, ((p a).toReal - (q a).toReal)
    rw [hsplit_abs]; change _ = _ at hsplit_diff; linarith
  have hpinsker := TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := μ) (ν := ν)
    (s := (s : Set A)) trivial
  rw [hkl] at hpinsker
  have hreal := (ENNReal.ofReal_le_ofReal_iff (sum_toReal_mul_log_div_nonneg p q hq)).mp hpinsker
  rw [htv]; nlinarith

end DiscretePinsker

/-! ### Entropy-Regularized Soft Performance Difference Identity -/

section SoftPerformanceDifference
variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S) (c : S → A → ℝ)

/-- Entropy-regularized Bellman residual identity for `mdpRegCostVec` between a full-support
policy `π` and any stationary policy `π'` at state `s`. -/
theorem randPolicyBellmanOp_mdpRegCostVec_sub_eq (τ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {π : S → PMF A} (hπ : ∀ s a, 0 < (π s a).toReal) (π' : S → PMF A) (s : S) :
    randPolicyBellmanOp P (fun s₁ a ↦ c s₁ a - τ * mdpStateEntropy π' s₁) γ π'
        (mdpRegCostVec P c τ hγ₀ hγ₁ π) s - mdpRegCostVec P c τ hγ₀ hγ₁ π s =
      ∑ a : A, (π' s a).toReal * mdpRegAdvantage P c τ hγ₀ hγ₁ π s a +
        τ * ∑ a : A, (π' s a).toReal * Real.log ((π' s a).toReal / (π s a).toReal) := by
  let v := mdpRegCostVec P c τ hγ₀ hγ₁ π
  have hbell : randPolicyBellmanOp P (fun s₁ a ↦ c s₁ a - τ * mdpStateEntropy π' s₁) γ π' v s -
        v s = ∑ a : A, ((π' s a).toReal * (mdpRegActionCost P c τ hγ₀ hγ₁ π s a - v s) -
          τ * Real.negMulLog (π' s a).toReal) := by
    rw [randPolicyBellmanOp_apply]
    have hv : v s = ∑ a : A, (π' s a).toReal * v s := by
      rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    have hent : τ * mdpStateEntropy π' s = ∑ a : A, τ * Real.negMulLog (π' s a).toReal := by
      rw [mdpStateEntropy_def, Finset.mul_sum]
    have hsplit : ∑ a : A, (π' s a).toReal * bellmanActionVal P
          (fun s₁ b ↦ c s₁ b - τ * mdpStateEntropy π' s₁) γ v s a =
        ∑ a : A, (π' s a).toReal * mdpRegActionCost P c τ hγ₀ hγ₁ π s a -
          τ * mdpStateEntropy π' s := by
      have hterm : ∀ a : A, (π' s a).toReal * bellmanActionVal P
            (fun s₁ b ↦ c s₁ b - τ * mdpStateEntropy π' s₁) γ v s a =
          (π' s a).toReal * mdpRegActionCost P c τ hγ₀ hγ₁ π s a -
            (π' s a).toReal * (τ * mdpStateEntropy π' s) := fun a ↦ by
        simp only [mdpRegActionCost_def, bellmanActionVal_def]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    rw [hsplit]; conv_lhs => rhs; rw [hv]
    rw [hent, sub_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hbell, Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hp' : (π' s a).toReal = 0
  · simp [hp', Real.negMulLog]
  · rw [mdpRegAdvantage_def, Real.negMulLog_def]; dsimp only
    rw [Real.log_div hp' (hπ s a).ne']; ring

/-- Entropy-regularized performance difference identity between a full-support policy `π` and any
stationary policy `π'`. -/
theorem mdpRegCostValue_sub_eq_sum_visitation (τ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → PMF A} (hπ : ∀ s a, 0 < (π s a).toReal) (π' : S → PMF A) (ρ : PMF S) :
    mdpRegCostValue P c τ hγ₀ hγ₁ π ρ - mdpRegCostValue P c τ hγ₀ hγ₁ π' ρ =
      (1 - γ)⁻¹ * ∑ s : S, mdpStateVisitation P hγ₀ hγ₁ ρ π' s *
        (-∑ a : A, (π' s a).toReal * mdpRegAdvantage P c τ hγ₀ hγ₁ π s a -
          τ * ∑ a : A, (π' s a).toReal * Real.log ((π' s a).toReal / (π s a).toReal)) := by
  let v := mdpRegCostVec P c τ hγ₀ hγ₁ π; let v' := mdpRegCostVec P c τ hγ₀ hγ₁ π'
  let r' : S → A → ℝ := fun s₁ a ↦ c s₁ a - τ * mdpStateEntropy π' s₁
  let rRes : S → A → ℝ := fun s a ↦ bellmanActionVal P r' γ v s a - v s
  let d' := stateOccupancy P hγ₀ hγ₁ (fun s' ↦ (ρ s').toReal) π'
  have hrval : randPolicyValue P rRes hγ₀ hγ₁ π' = v' - v := by
    symm; refine randPolicyValue_unique P rRes hγ₀ hγ₁ π' ?_; ext s
    have hfp := congr_fun (randPolicyBellmanOp_randPolicyValue P r' hγ₀ hγ₁ π') s
    rw [← mdpRegCostVec_def P c τ hγ₀ hγ₁ π'] at hfp
    change randPolicyBellmanOp P r' γ π' v' s = v' s at hfp
    rw [randPolicyBellmanOp_apply] at hfp ⊢; rw [Pi.sub_apply]
    have hv : v s = ∑ a : A, (π' s a).toReal * v s := by
      rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    have hlin : ∑ a : A, (π' s a).toReal * bellmanActionVal P rRes γ (v' - v) s a =
        ∑ a : A, (π' s a).toReal * bellmanActionVal P r' γ v' s a -
          ∑ a : A, (π' s a).toReal * v s := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [bellmanActionVal_def, rRes, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
    rw [hlin, hfp, ← hv]
  have htelescope : ∑ s : S, d' s * (randPolicyBellmanOp P r' γ π' v s - v s) =
      mdpRegCostValue P c τ hγ₀ hγ₁ π' ρ - mdpRegCostValue P c τ hγ₀ hγ₁ π ρ := by
    have hrew := sum_policyOccupancyFlow_mul_reward P rRes hγ₀ hγ₁ (fun s₁ ↦ (ρ s₁).toReal) π'
    rw [hrval] at hrew
    have hlhs : ∑ s : S, ∑ a : A,
          policyOccupancyFlow P hγ₀ hγ₁ (fun s₁ ↦ (ρ s₁).toReal) π' (s, a) * rRes s a =
        ∑ s : S, d' s * (randPolicyBellmanOp P r' γ π' v s - v s) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp_rw [policyOccupancyFlow_apply, rRes, mul_sub, Finset.sum_sub_distrib,
        mul_assoc, ← Finset.mul_sum, ← randPolicyBellmanOp_apply, ← Finset.sum_mul,
        PMF.sum_toReal_eq_one, one_mul]; rfl
    rw [hlhs] at hrew; rw [hrew, mdpRegCostValue_eq_sum_mdpRegCostVec,
      mdpRegCostValue_eq_sum_mdpRegCostVec, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by simp only [Pi.sub_apply, v', v]; ring
  have h1mγ : (1 - γ) ≠ 0 := (sub_pos.mpr hγ₁).ne'
  have hneg : -∑ s : S, d' s * (randPolicyBellmanOp P r' γ π' v s - v s) =
      ∑ s : S, d' s * (-(randPolicyBellmanOp P r' γ π' v s - v s)) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  calc mdpRegCostValue P c τ hγ₀ hγ₁ π ρ - mdpRegCostValue P c τ hγ₀ hγ₁ π' ρ
      = ∑ s : S, d' s * (-(randPolicyBellmanOp P r' γ π' v s - v s)) := by linarith
    _ = (1 - γ)⁻¹ * ∑ s : S, mdpStateVisitation P hγ₀ hγ₁ ρ π' s *
          (-∑ a : A, (π' s a).toReal * mdpRegAdvantage P c τ hγ₀ hγ₁ π s a -
            τ * ∑ a : A, (π' s a).toReal * Real.log ((π' s a).toReal / (π s a).toReal)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [randPolicyBellmanOp_mdpRegCostVec_sub_eq P c τ hγ₀ hγ₁ hπ π' s,
            mdpStateVisitation_def]
          let T := -∑ a : A, (π' s a).toReal * mdpRegAdvantage P c τ hγ₀ hγ₁ π s a -
            τ * ∑ a : A, (π' s a).toReal * Real.log ((π' s a).toReal / (π s a).toReal)
          calc d' s * -(∑ a : A, (π' s a).toReal * mdpRegAdvantage P c τ hγ₀ hγ₁ π s a +
                τ * ∑ a : A, (π' s a).toReal * Real.log ((π' s a).toReal / (π s a).toReal))
              = ((1 - γ)⁻¹ * ((1 - γ) * d' s)) * T := by
                  rw [inv_mul_cancel_left₀ h1mγ]; dsimp only [T]; ring
            _ = (1 - γ)⁻¹ * (((1 - γ) * d' s) * T) := by ring

/-- Exact Kullback–Leibler suboptimality formula around `softmaxOptLogits` for $\tau > 0$. -/
theorem mdpRegCostValue_sub_softmaxOptLogits_eq_sum_kl [Nonempty A] {γ τ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (π : S → PMF A) (ρ : PMF S) :
    mdpRegCostValue P c τ hγ₀ hγ₁ π ρ -
        mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ)) ρ =
      τ * (1 - γ)⁻¹ * ∑ s : S, mdpStateVisitation P hγ₀ hγ₁ ρ π s *
        ∑ a : A, (π s a).toReal * Real.log ((π s a).toReal /
          (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ) s a).toReal) := by
  let πStar := softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ)
  have hdiff := mdpRegCostValue_sub_eq_sum_visitation P c τ hγ₀ hγ₁
    (fun s a ↦ softmaxPolicy_pos (softmaxOptLogits P c hγ₀ hγ₁ hτ) s a) π ρ
  simp_rw [mdpRegAdvantage_softmaxOptLogits_eq_zero P c hγ₀ hγ₁ hτ, mul_zero,
    Finset.sum_const_zero, neg_zero, zero_sub] at hdiff
  have hsum : ∑ s : S, mdpStateVisitation P hγ₀ hγ₁ ρ π s *
        -(τ * ∑ a : A, (π s a).toReal * Real.log ((π s a).toReal / (πStar s a).toReal)) =
      -τ * ∑ s : S, mdpStateVisitation P hγ₀ hγ₁ ρ π s *
        ∑ a : A, (π s a).toReal * Real.log ((π s a).toReal / (πStar s a).toReal) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change mdpRegCostValue P c τ hγ₀ hγ₁ πStar ρ - mdpRegCostValue P c τ hγ₀ hγ₁ π ρ = _ at hdiff
  rw [hsum] at hdiff
  change mdpRegCostValue P c τ hγ₀ hγ₁ π ρ - mdpRegCostValue P c τ hγ₀ hγ₁ πStar ρ = _
  linarith

/-- Policy-space $\ell_1$ quadratic growth around `softmaxOptLogits` with modulus $\tau / 2$. -/
theorem half_temp_mul_sum_sq_tv_le_mdpRegCostValue_sub [Nonempty A] {γ τ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (π : S → PMF A) (ρ : PMF S) :
    (τ / 2) * ∑ s : S, (ρ s).toReal * (∑ a : A, |(π s a).toReal -
        (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ) s a).toReal|) ^ 2 ≤
      mdpRegCostValue P c τ hγ₀ hγ₁ π ρ -
        mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ)) ρ := by
  let πStar := softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ)
  rw [mdpRegCostValue_sub_softmaxOptLogits_eq_sum_kl P c hγ₀ hγ₁ hτ π ρ,
    Finset.mul_sum, Finset.mul_sum]
  have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ₁
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hp := sq_sum_abs_toReal_sub_le_two_mul_sum_kl (π s) (πStar s)
    (fun a ↦ softmaxPolicy_pos _ s a)
  have hkl_nn := sum_toReal_mul_log_div_nonneg (π s) (πStar s) (fun a ↦ softmaxPolicy_pos _ s a)
  have hvis := mul_toReal_le_mdpStateVisitation P hγ₀ hγ₁ ρ π s
  have h1 : (ρ s).toReal * (∑ a : A, |(π s a).toReal - (πStar s a).toReal|) ^ 2 ≤
      2 * (1 - γ)⁻¹ * (mdpStateVisitation P hγ₀ hγ₁ ρ π s *
        ∑ a : A, (π s a).toReal * Real.log ((π s a).toReal / (πStar s a).toReal)) := by
    calc (ρ s).toReal * (∑ a : A, |(π s a).toReal - (πStar s a).toReal|) ^ 2
        ≤ (ρ s).toReal * (2 * ∑ a : A,
            (π s a).toReal * Real.log ((π s a).toReal / (πStar s a).toReal)) :=
          mul_le_mul_of_nonneg_left hp ENNReal.toReal_nonneg
      _ = 2 * ((1 - γ)⁻¹ * ((1 - γ) * (ρ s).toReal)) *
            ∑ a : A, (π s a).toReal * Real.log ((π s a).toReal / (πStar s a).toReal) := by
          rw [inv_mul_cancel_left₀ h1mγ.ne']; ring
      _ ≤ 2 * ((1 - γ)⁻¹ * mdpStateVisitation P hγ₀ hγ₁ ρ π s) *
            ∑ a : A, (π s a).toReal * Real.log ((π s a).toReal / (πStar s a).toReal) := by gcongr
      _ = 2 * (1 - γ)⁻¹ * (mdpStateVisitation P hγ₀ hγ₁ ρ π s *
            ∑ a : A, (π s a).toReal * Real.log ((π s a).toReal / (πStar s a).toReal)) := by ring
  linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ τ / 2)]

end SoftPerformanceDifference

/-! ### State-Visitation Mismatch, Non-Uniform PL Constant, and Global PL Inequality -/

private lemma univ_inf'_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) : 0 ≤ Finset.univ.inf' Finset.univ_nonempty f := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f; exact hi ▸ hf i

private lemma univ_inf'_pos {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → ℝ}
    (hf : ∀ i, 0 < f i) : 0 < Finset.univ.inf' Finset.univ_nonempty f := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f; exact hi ▸ hf i

section VisitationRatio
variable {S A : Type*} [Fintype S] [Nonempty S] (P : S → A → PMF S) [Fintype A]
variable {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)

/-- Worst-case state-visitation mismatch ratio $\max_{s \in S} d^\pi_\rho(s)/\rho(s)$. -/
def mdpVisitationRatioSup (ρ : PMF S) (π : S → PMF A) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun s : S ↦ mdpStateVisitation P hγ₀ hγ₁ ρ π s / (ρ s).toReal)

lemma mdpVisitationRatioSup_def (ρ : PMF S) (π : S → PMF A) :
    mdpVisitationRatioSup P hγ₀ hγ₁ ρ π = Finset.univ.sup' Finset.univ_nonempty
      (fun s : S ↦ mdpStateVisitation P hγ₀ hγ₁ ρ π s / (ρ s).toReal) := (rfl)

/-- Every statewise visitation-to-initial ratio is bounded by `mdpVisitationRatioSup`. -/
theorem div_toReal_le_mdpVisitationRatioSup (ρ : PMF S) (π : S → PMF A) (s : S) :
    mdpStateVisitation P hγ₀ hγ₁ ρ π s / (ρ s).toReal ≤ mdpVisitationRatioSup P hγ₀ hγ₁ ρ π :=
  Finset.le_sup' (fun s' : S ↦ mdpStateVisitation P hγ₀ hγ₁ ρ π s' / (ρ s').toReal)
    (Finset.mem_univ s)

/-- Under full-support $\rho$, `mdpStateVisitation` is at most `mdpVisitationRatioSup * ρ(s)`. -/
theorem mdpStateVisitation_le_mdpVisitationRatioSup_mul {ρ : PMF S}
    (hρ : ∀ s : S, 0 < (ρ s).toReal) (π : S → PMF A) (s : S) :
    mdpStateVisitation P hγ₀ hγ₁ ρ π s ≤ mdpVisitationRatioSup P hγ₀ hγ₁ ρ π * (ρ s).toReal :=
  (div_le_iff₀ (hρ s)).mp (div_toReal_le_mdpVisitationRatioSup P hγ₀ hγ₁ ρ π s)

/-- `mdpVisitationRatioSup` is nonnegative for every initial distribution and policy. -/
theorem mdpVisitationRatioSup_nonneg (ρ : PMF S) (π : S → PMF A) :
    0 ≤ mdpVisitationRatioSup P hγ₀ hγ₁ ρ π := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  exact le_trans (div_nonneg (le_trans (mul_nonneg (sub_pos.mpr hγ₁).le ENNReal.toReal_nonneg)
    (mul_toReal_le_mdpStateVisitation P hγ₀ hγ₁ ρ π s₀)) ENNReal.toReal_nonneg)
    (div_toReal_le_mdpVisitationRatioSup P hγ₀ hγ₁ ρ π s₀)

/-- When $\rho$ has full support, `1 ≤ mdpVisitationRatioSup`. -/
theorem one_le_mdpVisitationRatioSup {ρ : PMF S} (hρ : ∀ s : S, 0 < (ρ s).toReal)
    (π : S → PMF A) : 1 ≤ mdpVisitationRatioSup P hγ₀ hγ₁ ρ π := by
  calc (1 : ℝ) = ∑ s : S, mdpStateVisitation P hγ₀ hγ₁ ρ π s :=
        (sum_mdpStateVisitation P hγ₀ hγ₁ ρ π).symm
    _ ≤ ∑ s : S, mdpVisitationRatioSup P hγ₀ hγ₁ ρ π * (ρ s).toReal :=
        Finset.sum_le_sum fun s _ ↦
          mdpStateVisitation_le_mdpVisitationRatioSup_mul P hγ₀ hγ₁ hρ π s
    _ = mdpVisitationRatioSup P hγ₀ hγ₁ ρ π := by
        rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]

/-- Under a full-support initial law $\rho$, `mdpVisitationRatioSup` is strictly positive. -/
theorem mdpVisitationRatioSup_pos {ρ : PMF S} (hρ : ∀ s : S, 0 < (ρ s).toReal)
    (π : S → PMF A) : 0 < mdpVisitationRatioSup P hγ₀ hγ₁ ρ π :=
  lt_of_lt_of_le zero_lt_one (one_le_mdpVisitationRatioSup P hγ₀ hγ₁ hρ π)

end VisitationRatio

section SoftmaxPolyakLojasiewicz
variable {S A : Type*} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
variable (P : S → A → PMF S) (c : S → A → ℝ) {γ τ : ℝ}
variable (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)

/-- Non-uniform Polyak–Łojasiewicz modulus (Mei, Xiao, Szepesvári, and Schuurmans, 2020). -/
def softmaxPlConst (ρ : PMF S) (θ : EuclideanSpace ℝ (S × A)) : ℝ :=
  2 * τ * (1 - γ) * (Fintype.card S : ℝ)⁻¹ *
    Finset.univ.inf' Finset.univ_nonempty (fun s : S ↦ (ρ s).toReal) *
    Finset.univ.inf' Finset.univ_nonempty
      (fun sa : S × A ↦ (softmaxPolicy θ sa.1 sa.2).toReal ^ 2) *
    (mdpVisitationRatioSup P hγ₀ hγ₁ ρ (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ)))⁻¹

lemma softmaxPlConst_def (ρ : PMF S) (θ : EuclideanSpace ℝ (S × A)) :
    softmaxPlConst P c hγ₀ hγ₁ hτ ρ θ =
      2 * τ * (1 - γ) * (Fintype.card S : ℝ)⁻¹ *
        Finset.univ.inf' Finset.univ_nonempty (fun s : S ↦ (ρ s).toReal) *
        Finset.univ.inf' Finset.univ_nonempty
          (fun sa : S × A ↦ (softmaxPolicy θ sa.1 sa.2).toReal ^ 2) *
        (mdpVisitationRatioSup P hγ₀ hγ₁ ρ
          (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ)))⁻¹ := (rfl)

/-- `softmaxPlConst` is nonnegative for every initial distribution and logit vector. -/
theorem softmaxPlConst_nonneg (ρ : PMF S) (θ : EuclideanSpace ℝ (S × A)) :
    0 ≤ softmaxPlConst P c hγ₀ hγ₁ hτ ρ θ := by
  rw [softmaxPlConst_def]; have h1mγ : 0 ≤ 1 - γ := (sub_pos.mpr hγ₁).le
  have hρ_inf := univ_inf'_nonneg fun s : S ↦ (ENNReal.toReal_nonneg : 0 ≤ (ρ s).toReal)
  have hp_inf := univ_inf'_nonneg fun sa : S × A ↦ sq_nonneg (softmaxPolicy θ sa.1 sa.2).toReal
  have hκ := inv_nonneg.mpr (mdpVisitationRatioSup_nonneg P hγ₀ hγ₁ ρ
    (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ)))
  positivity

/-- Under a full-support initial distribution $\rho$, `softmaxPlConst` is strictly positive. -/
theorem softmaxPlConst_pos {ρ : PMF S} (hρ : ∀ s : S, 0 < (ρ s).toReal)
    (θ : EuclideanSpace ℝ (S × A)) : 0 < softmaxPlConst P c hγ₀ hγ₁ hτ ρ θ := by
  rw [softmaxPlConst_def]; have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hcard : 0 < (Fintype.card S : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hρ_inf := univ_inf'_pos hρ
  have hp_inf := univ_inf'_pos fun sa : S × A ↦ sq_pos_of_pos (softmaxPolicy_pos θ sa.1 sa.2)
  have hκ := inv_pos.mpr (mdpVisitationRatioSup_pos P hγ₀ hγ₁ hρ
    (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ)))
  positivity

/-- Invariance of `softmaxPlConst` under orthogonal row-centering of logits. -/
@[simp]
theorem softmaxPlConst_rowCenterLogits (ρ : PMF S) (θ : EuclideanSpace ℝ (S × A)) :
    softmaxPlConst P c hγ₀ hγ₁ hτ ρ (rowCenterLogits θ) = softmaxPlConst P c hγ₀ hγ₁ hτ ρ θ := by
  simp only [softmaxPlConst_def, softmaxPolicy_rowCenterLogits]

/-- Continuity of `θ ↦ softmaxPlConst P c hγ₀ hγ₁ hτ ρ θ` on `EuclideanSpace ℝ (S × A)`. -/
theorem continuous_softmaxPlConst (ρ : PMF S) :
    Continuous (softmaxPlConst P c hγ₀ hγ₁ hτ ρ) := by
  have hsum_cont : ∀ (s : S) (u : Finset A),
      Continuous (fun θ : EuclideanSpace ℝ (S × A) ↦ ∑ b ∈ u, Real.exp (θ (s, b))) :=
    fun s u ↦ by
      classical
      refine Finset.induction_on u continuous_const fun b t hbt ih ↦ ?_
      simp_rw [Finset.sum_insert hbt]
      exact (Real.continuous_exp.comp (PiLp.continuous_apply 2 (fun _ : S × A ↦ ℝ) (s, b))).add ih
  have hprob : ∀ sa : S × A,
      Continuous (fun θ : EuclideanSpace ℝ (S × A) ↦ (softmaxPolicy θ sa.1 sa.2).toReal ^ 2) :=
    fun sa ↦ by
      simp_rw [toReal_softmaxPolicy_eq_exp_div_sum]
      exact Continuous.pow (Continuous.div
        (Real.continuous_exp.comp (PiLp.continuous_apply 2 (fun _ : S × A ↦ ℝ) sa))
        (hsum_cont sa.1 Finset.univ)
        fun _ ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne') 2
  exact (continuous_const.mul
    (Continuous.finset_inf'_apply Finset.univ_nonempty fun sa _ ↦ hprob sa)).mul continuous_const

/-- Non-uniform Polyak–Łojasiewicz inequality for entropy-regularized tabular softmax MDPs
(Mei, Xiao, Szepesvári, and Schuurmans, 2020). -/
theorem norm_softmaxRegGrad_sq_ge_softmaxPlConst_mul_sub {ρ : PMF S}
    (hρ : ∀ s : S, 0 < (ρ s).toReal) (θ : EuclideanSpace ℝ (S × A)) :
    softmaxPlConst P c hγ₀ hγ₁ hτ ρ θ *
        (mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ) ρ -
          mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ)) ρ) ≤
      ‖softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ‖ ^ 2 := by
  let π := softmaxPolicy θ; let πStar := softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ)
  let Aθ := mdpRegAdvantage P c τ hγ₀ hγ₁ π; let dStar := mdpStateVisitation P hγ₀ hγ₁ ρ πStar
  let occ := stateOccupancy P hγ₀ hγ₁ (fun s' ↦ (ρ s').toReal) π
  let ρMin := Finset.univ.inf' Finset.univ_nonempty (fun s : S ↦ (ρ s).toReal)
  let pSqMin := Finset.univ.inf' Finset.univ_nonempty
    (fun sa : S × A ↦ (π sa.1 sa.2).toReal ^ 2)
  let κ := mdpVisitationRatioSup P hγ₀ hγ₁ ρ πStar
  have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ₁; have hρMin : 0 < ρMin := univ_inf'_pos hρ
  have hpSqMin : 0 < pSqMin :=
    univ_inf'_pos fun sa ↦ sq_pos_of_pos (softmaxPolicy_pos θ sa.1 sa.2)
  have hκ : 0 < κ := mdpVisitationRatioSup_pos P hγ₀ hγ₁ hρ πStar
  have hstate : ∀ s : S, 2 * τ * pSqMin *
        (-∑ a : A, (πStar s a).toReal * Aθ s a -
          τ * ∑ a : A, (πStar s a).toReal * Real.log ((πStar s a).toReal / (π s a).toReal)) ≤
      ∑ a : A, ((π s a).toReal * Aθ s a) ^ 2 := fun s ↦ by
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun a : A ↦ |Aθ s a|)
    let u : ℝ := ∑ a : A, |(πStar s a).toReal - (π s a).toReal|
    have hadv : -∑ a : A, (πStar s a).toReal * Aθ s a ≤ u * M := by
      have hzero := sum_mul_mdpRegAdvantage_eq_zero P c τ hγ₀ hγ₁ π s
      have hdiff : -∑ a : A, (πStar s a).toReal * Aθ s a =
          ∑ a : A, ((π s a).toReal - (πStar s a).toReal) * Aθ s a := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]; change _ = _ at hzero; linarith
      rw [hdiff, Finset.sum_mul]; refine Finset.sum_le_sum fun a _ ↦ ?_
      exact (le_abs_self _).trans ((by rw [abs_mul, abs_sub_comm] : _ = _).trans_le
        (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun b : A ↦ |Aθ s b|) (Finset.mem_univ a))
          (abs_nonneg _)))
    have hpinsker := sq_sum_abs_toReal_sub_le_two_mul_sum_kl (πStar s) (π s)
      (fun a ↦ softmaxPolicy_pos θ s a)
    have hkl : (τ / 2) * u ^ 2 ≤
        τ * ∑ a : A, (πStar s a).toReal * Real.log ((πStar s a).toReal / (π s a).toReal) := by
      have hmul := mul_le_mul_of_nonneg_left hpinsker (by positivity : 0 ≤ τ / 2)
      dsimp only [u]; linarith
    have hsub : -∑ a : A, (πStar s a).toReal * Aθ s a -
        τ * ∑ a : A, (πStar s a).toReal * Real.log ((πStar s a).toReal / (π s a).toReal) ≤
        u * M - (τ / 2) * u ^ 2 := by linarith
    have hterm_le : 2 * τ * (-∑ a : A, (πStar s a).toReal * Aθ s a -
          τ * ∑ a : A, (πStar s a).toReal * Real.log ((πStar s a).toReal / (π s a).toReal)) ≤
        M ^ 2 := le_trans (mul_le_mul_of_nonneg_left hsub (by positivity))
      (by nlinarith [sq_nonneg (M - τ * u)])
    obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a : A ↦ |Aθ s a|)
    have hMsq : pSqMin * M ^ 2 ≤ ∑ a : A, ((π s a).toReal * Aθ s a) ^ 2 := by
      have hsq : M ^ 2 = (Aθ s a₀) ^ 2 := by change M = |Aθ s a₀| at ha₀; rw [ha₀, sq_abs]
      rw [hsq]
      exact (mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ (s, a₀)))
        (sq_nonneg _)).trans ((mul_pow _ _ 2).symm.trans_le (Finset.single_le_sum
          (f := fun a : A ↦ ((π s a).toReal * Aθ s a) ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ a₀)))
    linarith [mul_le_mul_of_nonneg_left hterm_le hpSqMin.le]
  have hw : ∀ s : S, ρMin * κ⁻¹ * dStar s ≤ occ s ^ 2 := fun s ↦ by
    have hd_nn : 0 ≤ dStar s :=
      le_trans (by positivity) (mul_toReal_le_mdpStateVisitation P hγ₀ hγ₁ ρ πStar s)
    have hd_le : κ⁻¹ * dStar s ≤ (ρ s).toReal :=
      (inv_mul_le_iff₀ hκ).mpr (mdpStateVisitation_le_mdpVisitationRatioSup_mul P hγ₀ hγ₁ hρ _ s)
    have hρ_occ : (ρ s).toReal ≤ occ s := by
      have h1 := mul_toReal_le_mdpStateVisitation P hγ₀ hγ₁ ρ π s
      rw [mdpStateVisitation_def] at h1; exact le_of_mul_le_mul_left h1 h1mγ
    calc ρMin * κ⁻¹ * dStar s = ρMin * (κ⁻¹ * dStar s) := by ring
      _ ≤ (ρ s).toReal * (ρ s).toReal :=
          mul_le_mul (Finset.inf'_le _ (Finset.mem_univ s)) hd_le (by positivity) (hρ s).le
      _ ≤ occ s ^ 2 := (mul_le_mul hρ_occ hρ_occ (hρ s).le
          (le_trans (hρ s).le hρ_occ)).trans_eq (sq (occ s)).symm
  have hnorm : ‖softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ‖ ^ 2 =
      ∑ s : S, occ s ^ 2 * ∑ a : A, ((π s a).toReal * Aθ s a) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, softmaxRegGrad_apply_eq_stateOccupancy]; ring
  let Ssum : ℝ := ∑ s : S, dStar s * (-∑ a : A, (πStar s a).toReal * Aθ s a -
    τ * ∑ a : A, (πStar s a).toReal * Real.log ((πStar s a).toReal / (π s a).toReal))
  have hsum_bound : (2 * τ * ρMin * pSqMin * κ⁻¹) * Ssum ≤
      ‖softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ‖ ^ 2 := by
    dsimp only [Ssum]; rw [Finset.mul_sum, hnorm]; refine Finset.sum_le_sum fun s _ ↦ ?_
    have hd_nn : 0 ≤ dStar s :=
      le_trans (by positivity) (mul_toReal_le_mdpStateVisitation P hγ₀ hγ₁ ρ πStar s)
    have h1 := mul_le_mul_of_nonneg_left (hstate s) (show 0 ≤ ρMin * κ⁻¹ * dStar s by positivity)
    have h2 := mul_le_mul_of_nonneg_right (hw s)
      (Finset.sum_nonneg (s := Finset.univ) fun a _ ↦ sq_nonneg ((π s a).toReal * Aθ s a))
    linarith
  have hperf := mdpRegCostValue_sub_eq_sum_visitation P c τ hγ₀ hγ₁
    (fun s a ↦ softmaxPolicy_pos θ s a) πStar ρ
  change mdpRegCostValue P c τ hγ₀ hγ₁ π ρ - mdpRegCostValue P c τ hγ₀ hγ₁ πStar ρ =
    (1 - γ)⁻¹ * Ssum at hperf
  have hsharp : (2 * τ * (1 - γ) * ρMin * pSqMin * κ⁻¹) *
      (mdpRegCostValue P c τ hγ₀ hγ₁ π ρ - mdpRegCostValue P c τ hγ₀ hγ₁ πStar ρ) ≤
      ‖softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ‖ ^ 2 := by
    rw [hperf]
    have hcancel : (2 * τ * (1 - γ) * ρMin * pSqMin * κ⁻¹) * ((1 - γ)⁻¹ * Ssum) =
        (2 * τ * ρMin * pSqMin * κ⁻¹) * Ssum :=
      (by ring : _ = ((1 - γ) * (1 - γ)⁻¹) * ((2 * τ * ρMin * pSqMin * κ⁻¹) * Ssum)).trans
        (by rw [mul_inv_cancel₀ h1mγ.ne', one_mul])
    exact hcancel.le.trans hsum_bound
  have hgap_nn : 0 ≤ mdpRegCostValue P c τ hγ₀ hγ₁ π ρ - mdpRegCostValue P c τ hγ₀ hγ₁ πStar ρ :=
    sub_nonneg.mpr (mdpRegCostValue_softmaxOptLogits_le P c hγ₀ hγ₁ hτ ρ π)
  have hcard_le : (Fintype.card S : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr Fintype.card_pos)
  have hconst_le : softmaxPlConst P c hγ₀ hγ₁ hτ ρ θ ≤ 2 * τ * (1 - γ) * ρMin * pSqMin * κ⁻¹ := by
    rw [softmaxPlConst_def]
    exact (by ring :
      _ = (Fintype.card S : ℝ)⁻¹ * (2 * τ * (1 - γ) * ρMin * pSqMin * κ⁻¹)).le.trans
      ((mul_le_mul_of_nonneg_right hcard_le (by positivity)).trans_eq (one_mul _))
  exact le_trans (mul_le_mul_of_nonneg_right hconst_le hgap_nn) hsharp

/-- Policy-comparator corollary of `norm_softmaxRegGrad_sq_ge_softmaxPlConst_mul_sub` against any
stationary policy `πStar` (including any optimal logit parameter). -/
theorem norm_softmaxRegGrad_sq_ge_softmaxPlConst_mul_sub_policy {ρ : PMF S}
    (hρ : ∀ s : S, 0 < (ρ s).toReal) (θ : EuclideanSpace ℝ (S × A)) (πStar : S → PMF A) :
    softmaxPlConst P c hγ₀ hγ₁ hτ ρ θ *
        (mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ) ρ -
          mdpRegCostValue P c τ hγ₀ hγ₁ πStar ρ) ≤
      ‖softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ‖ ^ 2 := by
  refine le_trans ?_ (norm_softmaxRegGrad_sq_ge_softmaxPlConst_mul_sub P c hγ₀ hγ₁ hτ hρ θ)
  refine mul_le_mul_of_nonneg_left ?_ (softmaxPlConst_nonneg P c hγ₀ hγ₁ hτ ρ θ)
  linarith [mdpRegCostValue_softmaxOptLogits_le P c hγ₀ hγ₁ hτ ρ πStar]

/-- At `softmaxOptLogits`, whenever $|A| \ge 2$, `softmaxPlConst` is bounded above by the local
row-centered Hessian curvature scale $\tau (\min_s \rho(s)) (\min_{s, a}
\pi^\star_\tau(a \mid s))$. -/
theorem softmaxPlConst_softmaxOptLogits_le (hA : 2 ≤ Fintype.card A) (ρ : PMF S) :
    softmaxPlConst P c hγ₀ hγ₁ hτ ρ (softmaxOptLogits P c hγ₀ hγ₁ hτ) ≤
      τ * Finset.univ.inf' Finset.univ_nonempty (fun s : S ↦ (ρ s).toReal) *
        Finset.univ.inf' Finset.univ_nonempty (fun sa : S × A ↦
          (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ) sa.1 sa.2).toReal) := by
  let θStar := softmaxOptLogits P c hγ₀ hγ₁ hτ
  let ρMin := Finset.univ.inf' Finset.univ_nonempty (fun s : S ↦ (ρ s).toReal)
  let pMin := Finset.univ.inf' Finset.univ_nonempty
    (fun sa : S × A ↦ (softmaxPolicy θStar sa.1 sa.2).toReal)
  have hρMin_nn : 0 ≤ ρMin := univ_inf'_nonneg fun _ ↦ ENNReal.toReal_nonneg
  by_cases hρ0 : ρMin = 0
  · rw [softmaxPlConst_def]; change _ * ρMin * _ * _ ≤ τ * ρMin * pMin; rw [hρ0]; simp
  · have hρMin_pos : 0 < ρMin := lt_of_le_of_ne hρMin_nn (Ne.symm hρ0)
    have hρ : ∀ s : S, 0 < (ρ s).toReal := fun s ↦
      lt_of_lt_of_le hρMin_pos (Finset.inf'_le _ (Finset.mem_univ s))
    obtain ⟨s₀⟩ := ‹Nonempty S›
    have hpMin_nn : 0 ≤ pMin := univ_inf'_nonneg fun sa ↦ (softmaxPolicy_pos θStar sa.1 sa.2).le
    have hpMin_half : 2 * pMin ≤ 1 := by
      have hsum : (Fintype.card A : ℝ) * pMin ≤ 1 := by
        calc (Fintype.card A : ℝ) * pMin
            = ∑ _a : A, pMin := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ ∑ a : A, (softmaxPolicy θStar s₀ a).toReal :=
              Finset.sum_le_sum fun a _ ↦ Finset.inf'_le _ (Finset.mem_univ (s₀, a))
          _ = 1 := PMF.sum_toReal_eq_one _
      have hcardA : (2 : ℝ) ≤ Fintype.card A := by exact_mod_cast hA
      nlinarith
    obtain ⟨sa₀, _, hsa₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun sa : S × A ↦ (softmaxPolicy θStar sa.1 sa.2).toReal)
    have hpSq_le : 2 * Finset.univ.inf' Finset.univ_nonempty
        (fun sa : S × A ↦ (softmaxPolicy θStar sa.1 sa.2).toReal ^ 2) ≤ pMin := by
      have h1 : Finset.univ.inf' Finset.univ_nonempty
          (fun sa : S × A ↦ (softmaxPolicy θStar sa.1 sa.2).toReal ^ 2) ≤ pMin ^ 2 :=
        (Finset.inf'_le _ (Finset.mem_univ sa₀)).trans_eq (by rw [← hsa₀])
      nlinarith
    have h1mγ_le : 1 - γ ≤ 1 := by linarith
    have h1mγ_nn : 0 ≤ 1 - γ := (sub_pos.mpr hγ₁).le
    have hcard_le : (Fintype.card S : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr Fintype.card_pos)
    have hκ_le : (mdpVisitationRatioSup P hγ₀ hγ₁ ρ (softmaxPolicy θStar))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_mdpVisitationRatioSup P hγ₀ hγ₁ hρ _)
    have hκ_nn : 0 ≤ (mdpVisitationRatioSup P hγ₀ hγ₁ ρ (softmaxPolicy θStar))⁻¹ :=
      inv_nonneg.mpr (mdpVisitationRatioSup_nonneg P hγ₀ hγ₁ ρ _)
    have hprod1 : (1 - γ) * (Fintype.card S : ℝ)⁻¹ *
        (mdpVisitationRatioSup P hγ₀ hγ₁ ρ (softmaxPolicy θStar))⁻¹ ≤ 1 :=
      (by gcongr : _ ≤ (1 : ℝ) * 1 * 1).trans_eq (by norm_num)
    rw [softmaxPlConst_def]
    calc 2 * τ * (1 - γ) * (Fintype.card S : ℝ)⁻¹ * ρMin *
          Finset.univ.inf' Finset.univ_nonempty
            (fun sa : S × A ↦ (softmaxPolicy θStar sa.1 sa.2).toReal ^ 2) *
          (mdpVisitationRatioSup P hγ₀ hγ₁ ρ (softmaxPolicy θStar))⁻¹
        = (τ * ρMin) * ((2 * Finset.univ.inf' Finset.univ_nonempty
            (fun sa : S × A ↦ (softmaxPolicy θStar sa.1 sa.2).toReal ^ 2)) *
          ((1 - γ) * (Fintype.card S : ℝ)⁻¹ *
            (mdpVisitationRatioSup P hγ₀ hγ₁ ρ (softmaxPolicy θStar))⁻¹)) := by ring
      _ ≤ (τ * ρMin) * (pMin * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hpSq_le hprod1 (by positivity) hpMin_nn)
            (by positivity)
      _ = τ * ρMin * pMin := by ring

/-! ### Boundedness, Compactness, and Gradient Dominance on Exploration Superlevel Sets -/

/-- Row-centered logit norm bound on `softmaxPlConst` superlevel sets for $\mu > 0$. -/
theorem norm_rowCenterLogits_le_of_softmaxPlConst_ge {ρ : PMF S}
    (hρ : ∀ s : S, 0 < (ρ s).toReal) {μ : ℝ} (hμ : 0 < μ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ θ : EuclideanSpace ℝ (S × A),
      μ ≤ softmaxPlConst P c hγ₀ hγ₁ hτ ρ θ → ‖rowCenterLogits θ‖ ≤ R := by
  let C₀ : ℝ := 2 * τ * (1 - γ) * (Fintype.card S : ℝ)⁻¹ *
    Finset.univ.inf' Finset.univ_nonempty (fun s : S ↦ (ρ s).toReal) *
    (mdpVisitationRatioSup P hγ₀ hγ₁ ρ (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ)))⁻¹
  have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hcardS : 0 < (Fintype.card S : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hρMin := univ_inf'_pos hρ
  have hκ := inv_pos.mpr (mdpVisitationRatioSup_pos P hγ₀ hγ₁ hρ
    (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ)))
  have hC₀ : 0 < C₀ := by positivity
  let pMin : ℝ := Real.sqrt (μ / C₀)
  have hpMin_pos : 0 < pMin := Real.sqrt_pos.mpr (div_pos hμ hC₀)
  let L : ℝ := max 0 (-Real.log pMin); have hL_nn : 0 ≤ L := le_max_left 0 _
  refine ⟨Real.sqrt (Fintype.card (S × A) : ℝ) * L, by positivity, fun θ hθ ↦ ?_⟩
  have hp_ge : ∀ s a, pMin ≤ (softmaxPolicy θ s a).toReal := fun s a ↦ by
    have hle : C₀ * Finset.univ.inf' Finset.univ_nonempty
        (fun sa : S × A ↦ (softmaxPolicy θ sa.1 sa.2).toReal ^ 2) =
        softmaxPlConst P c hγ₀ hγ₁ hτ ρ θ := by rw [softmaxPlConst_def]; ring
    have hinf : μ / C₀ ≤ (softmaxPolicy θ s a).toReal ^ 2 :=
      le_trans ((div_le_iff₀ hC₀).mpr (by linarith)) (Finset.inf'_le _ (Finset.mem_univ (s, a)))
    exact (Real.sqrt_le_sqrt hinf).trans_eq (Real.sqrt_sq (softmaxPolicy_pos θ s a).le)
  have hcoord : ∀ sa : S × A, |rowCenterLogits θ sa| ≤ L := fun ⟨s, a⟩ ↦ by
    have hcardA_pos : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hrc : rowCenterLogits θ (s, a) =
        (Fintype.card A : ℝ)⁻¹ * ∑ b : A, (θ (s, a) - θ (s, b)) := by
      rw [rowCenterLogits_apply, rowMeanLogits_apply, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hcardA_pos.ne',
        one_mul]
    have hdiff : ∀ b : A, |θ (s, a) - θ (s, b)| ≤ L := fun b ↦ by
      have hlog_eq : θ (s, a) - θ (s, b) =
          Real.log (softmaxPolicy θ s a).toReal - Real.log (softmaxPolicy θ s b).toReal := by
        rw [log_toReal_softmaxPolicy θ s a, log_toReal_softmaxPolicy θ s b]; ring
      have hla_lo := Real.log_le_log hpMin_pos (hp_ge s a)
      have hla_hi :=
        Real.log_nonpos (softmaxPolicy_pos θ s a).le (softmaxPolicy_toReal_le_one θ s a)
      have hlb_lo := Real.log_le_log hpMin_pos (hp_ge s b)
      have hlb_hi :=
        Real.log_nonpos (softmaxPolicy_pos θ s b).le (softmaxPolicy_toReal_le_one θ s b)
      rw [hlog_eq, abs_le]; constructor <;> linarith [le_max_right 0 (-Real.log pMin)]
    rw [hrc, abs_mul, abs_of_pos (inv_pos.mpr hcardA_pos)]
    calc (Fintype.card A : ℝ)⁻¹ * |∑ b : A, (θ (s, a) - θ (s, b))|
        ≤ (Fintype.card A : ℝ)⁻¹ * ∑ _b : A, L :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun b _ ↦ hdiff b)) (inv_pos.mpr hcardA_pos).le
      _ = L := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hcardA_pos.ne', one_mul]
  have hsq : ‖rowCenterLogits θ‖ ^ 2 ≤ (Real.sqrt (Fintype.card (S × A) : ℝ) * L) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ sa : S × A, ‖rowCenterLogits θ sa‖ ^ 2
        ≤ ∑ _sa : S × A, L ^ 2 := Finset.sum_le_sum fun sa _ ↦ by
          rw [Real.norm_eq_abs]
          exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hL_nn]; exact hcoord sa)
      _ = (Fintype.card (S × A) : ℝ) * L ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Compactness of `{θ | rowCenterLogits θ = θ ∧ μ ≤ softmaxPlConst P c hγ₀ hγ₁ hτ ρ θ}` for
every $\mu > 0$ under a full-support initial distribution $\rho$. -/
theorem isCompact_rowCentered_softmaxPlConst_ge {ρ : PMF S}
    (hρ : ∀ s : S, 0 < (ρ s).toReal) {μ : ℝ} (hμ : 0 < μ) :
    IsCompact {θ : EuclideanSpace ℝ (S × A) |
      rowCenterLogits θ = θ ∧ μ ≤ softmaxPlConst P c hγ₀ hγ₁ hτ ρ θ} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_eq rowCenterLogits.continuous continuous_id).inter
      (isClosed_le continuous_const (continuous_softmaxPlConst P c hγ₀ hγ₁ hτ ρ))
  · obtain ⟨R, _, hR⟩ := norm_rowCenterLogits_le_of_softmaxPlConst_ge P c hγ₀ hγ₁ hτ hρ hμ
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (S × A))) (r := R)).subset
      fun θ ⟨hrc, hpl⟩ ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, ← hrc]; exact hR θ hpl

/-- Uniform Polyak–Łojasiewicz gradient dominance on `{θ | μ ≤ softmaxPlConst ... θ}`. -/
theorem mul_sub_le_norm_softmaxRegGrad_sq_of_softmaxPlConst_ge {ρ : PMF S}
    (hρ : ∀ s : S, 0 < (ρ s).toReal) {μ : ℝ} {θ : EuclideanSpace ℝ (S × A)}
    (hθ : μ ≤ softmaxPlConst P c hγ₀ hγ₁ hτ ρ θ) :
    μ * (mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ) ρ -
        mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ)) ρ) ≤
      ‖softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ‖ ^ 2 := by
  refine le_trans ?_ (norm_softmaxRegGrad_sq_ge_softmaxPlConst_mul_sub P c hγ₀ hγ₁ hτ hρ θ)
  exact mul_le_mul_of_nonneg_right hθ
    (sub_nonneg.mpr (mdpRegCostValue_softmaxOptLogits_le P c hγ₀ hγ₁ hτ ρ (softmaxPolicy θ)))

end SoftmaxPolyakLojasiewicz

/-! ### Sharpness of the $(1 - \gamma)$ Horizon Factor on `Fin 2` -/

section HorizonSharpnessFinTwo

private def sharpKernel : Fin 2 → Fin 2 → PMF (Fin 2)
  | 0, _ => PMF.pure 0 | 1, 0 => PMF.pure 1 | 1, 1 => PMF.pure 0

private def sharpCost : Fin 2 → Fin 2 → ℝ | 0, _ => 0 | 1, 0 => -1 | 1, 1 => 0

private def sharpInit : PMF (Fin 2) :=
  PMF.ofFintype (fun _ : Fin 2 ↦ (2 : ℝ≥0∞)⁻¹)
    (by rw [Fin.sum_univ_two, ENNReal.inv_two_add_inv_two])

private lemma sharpInit_toReal (s : Fin 2) : (sharpInit s).toReal = 1 / 2 := by simp [sharpInit]

private lemma toReal_softmaxPolicy_zero_fin_two (s a : Fin 2) :
    (softmaxPolicy (0 : EuclideanSpace ℝ (Fin 2 × Fin 2)) s a).toReal = 1 / 2 := by
  rw [toReal_softmaxPolicy_eq_exp_div_sum, Fin.sum_univ_two]
  simp only [PiLp.zero_apply, Real.exp_zero]; norm_num

private lemma mdpStateEntropy_zero_fin_two (s : Fin 2) :
    mdpStateEntropy (softmaxPolicy (0 : EuclideanSpace ℝ (Fin 2 × Fin 2))) s = Real.log 2 := by
  rw [mdpStateEntropy_def, Fin.sum_univ_two, toReal_softmaxPolicy_zero_fin_two,
    toReal_softmaxPolicy_zero_fin_two, Real.negMulLog_def]
  dsimp only; rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring

private def sharpVec₀ : Fin 2 → ℝ | 0 => -100 * Real.log 2 | 1 => -100 / 101 - 100 * Real.log 2

private def sharpOcc₀ : Fin 2 → ℝ | 0 => 10000 / 101 | 1 => 100 / 101

private def sharpAdv₀ : Fin 2 → Fin 2 → ℝ | 0, _ => 0 | 1, 0 => -100 / 101 | 1, 1 => 100 / 101

private def sharpTestPol : Fin 2 → PMF (Fin 2)
  | 0 => softmaxPolicy (0 : EuclideanSpace ℝ (Fin 2 × Fin 2)) 0 | 1 => PMF.pure 0

private def sharpVecTest : Fin 2 → ℝ | 0 => -100 * Real.log 2 | 1 => -100

private lemma pure_zero_zero_toReal : ((PMF.pure (0 : Fin 2)) 0).toReal = 1 := by simp

private lemma pure_zero_one_toReal : ((PMF.pure (0 : Fin 2)) 1).toReal = 0 := by simp

private lemma pure_one_zero_toReal : ((PMF.pure (1 : Fin 2)) 0).toReal = 0 := by simp

private lemma pure_one_one_toReal : ((PMF.pure (1 : Fin 2)) 1).toReal = 1 := by simp

/-- Concrete two-state, two-action witness showing that dividing `softmaxPlConst` by
$(1 - \gamma)$ strictly violates the Polyak–Łojasiewicz inequality at $\gamma = 99 / 100$,
$\tau = 1$, and $\theta = 0$. -/
theorem exists_softmaxPlConst_one_sub_sharp_fin_two :
    ∃ (P : Fin 2 → Fin 2 → PMF (Fin 2)) (c : Fin 2 → Fin 2 → ℝ) (ρ : PMF (Fin 2)),
      (∀ s : Fin 2, 0 < (ρ s).toReal) ∧
      let γ : ℝ := 99 / 100; let τ : ℝ := 1
      let hγ₀ : 0 ≤ γ := by norm_num
      let hγ₁ : γ < 1 := by norm_num
      let hτ : 0 < τ := by norm_num
      ‖softmaxRegGrad P c τ hγ₀ hγ₁ ρ 0‖ ^ 2 <
        (softmaxPlConst P c hγ₀ hγ₁ hτ ρ 0 / (1 - γ)) *
          (mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy 0) ρ -
            mdpRegCostValue P c τ hγ₀ hγ₁
              (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ)) ρ) := by
  have hγ₀ : (0 : ℝ) ≤ 99 / 100 := by norm_num
  have hγ₁ : (99 / 100 : ℝ) < 1 := by norm_num
  have hτ : (0 : ℝ) < 1 := by norm_num
  have hρ : ∀ s : Fin 2, 0 < (sharpInit s).toReal := fun s ↦ by rw [sharpInit_toReal]; norm_num
  refine ⟨sharpKernel, sharpCost, sharpInit, hρ, ?_⟩; dsimp only
  have hv₀ : mdpRegCostVec sharpKernel sharpCost 1 hγ₀ hγ₁ (softmaxPolicy 0) = sharpVec₀ := by
    rw [mdpRegCostVec_def]; symm
    refine randPolicyValue_unique sharpKernel _ hγ₀ hγ₁ (softmaxPolicy 0) ?_
    ext s; fin_cases s <;>
      (simp only [randPolicyBellmanOp_apply, bellmanActionVal_def, Fin.sum_univ_two, Fin.isValue,
        toReal_softmaxPolicy_zero_fin_two, mdpStateEntropy_zero_fin_two, sharpKernel, sharpCost,
        sharpVec₀]
       simp_rw [pure_zero_zero_toReal, pure_zero_one_toReal]
       try simp_rw [pure_one_zero_toReal, pure_one_one_toReal]
       ring)
  have hval₀ : mdpRegCostValue sharpKernel sharpCost 1 hγ₀ hγ₁ (softmaxPolicy 0) sharpInit =
      -50 / 101 - 100 * Real.log 2 := by
    rw [mdpRegCostValue_eq_sum_mdpRegCostVec, hv₀, Fin.sum_univ_two, sharpInit_toReal,
      sharpInit_toReal]; dsimp only [sharpVec₀]; ring
  have hocc₀ : stateOccupancy sharpKernel hγ₀ hγ₁ (fun s' ↦ (sharpInit s').toReal)
      (softmaxPolicy 0) = sharpOcc₀ := by
    symm; refine stateOccupancy_unique sharpKernel hγ₀ hγ₁ _ (softmaxPolicy 0) ?_
    ext s; fin_cases s <;>
      (simp only [occupancyAdjointOp_apply, Fin.sum_univ_two, Fin.isValue, sharpInit_toReal,
        toReal_softmaxPolicy_zero_fin_two, sharpKernel, sharpOcc₀]; norm_num)
  have hadv₀ : ∀ s a : Fin 2,
      mdpRegAdvantage sharpKernel sharpCost 1 hγ₀ hγ₁ (softmaxPolicy 0) s a = sharpAdv₀ s a :=
    fun s a ↦ by
      have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
      fin_cases s <;> fin_cases a <;>
        (simp only [mdpRegAdvantage_def, mdpRegActionCost_def, bellmanActionVal_def, hv₀,
          Fin.sum_univ_two, Fin.isValue, toReal_softmaxPolicy_zero_fin_two,
          hlog_half, sharpKernel, sharpCost, sharpVec₀, sharpAdv₀]
         try simp_rw [pure_zero_zero_toReal, pure_zero_one_toReal]
         try simp_rw [pure_one_zero_toReal, pure_one_one_toReal]
         ring)
  have hgrad_sq : ‖softmaxRegGrad sharpKernel sharpCost 1 hγ₀ hγ₁ sharpInit 0‖ ^ 2 =
      50000000 / 104060401 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp_rw [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      softmaxRegGrad_apply_eq_stateOccupancy, hocc₀, toReal_softmaxPolicy_zero_fin_two, hadv₀]
    dsimp only [sharpOcc₀, sharpAdv₀]; norm_num
  have hent_test_zero : mdpStateEntropy sharpTestPol 0 = Real.log 2 := by
    rw [mdpStateEntropy_def, ← mdpStateEntropy_zero_fin_two 0, mdpStateEntropy_def]; rfl
  have hent_test_one : mdpStateEntropy sharpTestPol 1 = 0 := by
    rw [mdpStateEntropy_def, Fin.sum_univ_two]; dsimp only [sharpTestPol]
    rw [pure_zero_zero_toReal, pure_zero_one_toReal, Real.negMulLog_one, Real.negMulLog_zero,
      add_zero]
  have hv_test : mdpRegCostVec sharpKernel sharpCost 1 hγ₀ hγ₁ sharpTestPol = sharpVecTest := by
    rw [mdpRegCostVec_def]; symm
    refine randPolicyValue_unique sharpKernel _ hγ₀ hγ₁ sharpTestPol ?_; ext s; fin_cases s
    · change randPolicyBellmanOp sharpKernel _ (99 / 100) sharpTestPol sharpVecTest 0 =
        sharpVecTest 0
      rw [randPolicyBellmanOp_apply, Fin.sum_univ_two]; dsimp only [sharpTestPol]
      simp only [bellmanActionVal_def, Fin.sum_univ_two, Fin.isValue,
        toReal_softmaxPolicy_zero_fin_two, hent_test_zero, sharpKernel, sharpCost, sharpVecTest]
      simp_rw [pure_zero_zero_toReal, pure_zero_one_toReal]; ring
    · change randPolicyBellmanOp sharpKernel _ (99 / 100) sharpTestPol sharpVecTest 1 =
        sharpVecTest 1
      rw [randPolicyBellmanOp_apply, Fin.sum_univ_two]; dsimp only [sharpTestPol]
      simp only [bellmanActionVal_def, Fin.sum_univ_two, Fin.isValue, hent_test_one, sharpKernel,
        sharpCost, sharpVecTest]
      simp_rw [pure_zero_zero_toReal, pure_zero_one_toReal, pure_one_zero_toReal,
        pure_one_one_toReal]; ring
  have hval_test : mdpRegCostValue sharpKernel sharpCost 1 hγ₀ hγ₁ sharpTestPol sharpInit =
      -50 - 50 * Real.log 2 := by
    rw [mdpRegCostValue_eq_sum_mdpRegCostVec, hv_test, Fin.sum_univ_two, sharpInit_toReal,
      sharpInit_toReal]; dsimp only [sharpVecTest]; ring
  have hlog2 : Real.log 2 ≤ 5 / 6 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
    rw [show (2 : ℝ) = (3 / 2) * (4 / 3) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]; linarith
  let πOpt := softmaxPolicy (softmaxOptLogits sharpKernel sharpCost hγ₀ hγ₁ hτ)
  have hgap : 2375 / 303 ≤ mdpRegCostValue sharpKernel sharpCost 1 hγ₀ hγ₁ (softmaxPolicy 0)
        sharpInit - mdpRegCostValue sharpKernel sharpCost 1 hγ₀ hγ₁ πOpt sharpInit := by
    have hopt := mdpRegCostValue_softmaxOptLogits_le sharpKernel sharpCost hγ₀ hγ₁ hτ
      sharpInit sharpTestPol
    change mdpRegCostValue sharpKernel sharpCost 1 hγ₀ hγ₁ πOpt sharpInit ≤ _ at hopt
    linarith [hval₀, hval_test, hlog2]
  have hκ_le : mdpVisitationRatioSup sharpKernel hγ₀ hγ₁ sharpInit πOpt ≤ 2 := by
    rw [mdpVisitationRatioSup_def]; refine Finset.sup'_le _ _ fun s _ ↦ ?_
    have hs_le : mdpStateVisitation sharpKernel hγ₀ hγ₁ sharpInit πOpt s ≤ 1 :=
      (Finset.single_le_sum (fun s' _ ↦ le_trans (by positivity)
        (mul_toReal_le_mdpStateVisitation sharpKernel hγ₀ hγ₁ sharpInit πOpt s'))
        (Finset.mem_univ s)).trans_eq (sum_mdpStateVisitation sharpKernel hγ₀ hγ₁ sharpInit πOpt)
    rw [sharpInit_toReal]; linarith
  have hκ_pos : 0 < mdpVisitationRatioSup sharpKernel hγ₀ hγ₁ sharpInit πOpt :=
    mdpVisitationRatioSup_pos sharpKernel hγ₀ hγ₁ hρ πOpt
  have hρ_inf : Finset.univ.inf' Finset.univ_nonempty (fun s : Fin 2 ↦ (sharpInit s).toReal) =
      1 / 2 := by
    simp_rw [sharpInit_toReal]; exact Finset.inf'_const Finset.univ_nonempty (1 / 2 : ℝ)
  have hp_inf : Finset.univ.inf' Finset.univ_nonempty (fun sa : Fin 2 × Fin 2 ↦
      (softmaxPolicy (0 : EuclideanSpace ℝ (Fin 2 × Fin 2)) sa.1 sa.2).toReal ^ 2) = 1 / 4 := by
    have hconst : (fun sa : Fin 2 × Fin 2 ↦
        (softmaxPolicy (0 : EuclideanSpace ℝ (Fin 2 × Fin 2)) sa.1 sa.2).toReal ^ 2) =
        fun _ ↦ (1 / 4 : ℝ) := by ext ⟨s, a⟩; rw [toReal_softmaxPolicy_zero_fin_two]; norm_num
    rw [hconst]; exact Finset.inf'_const Finset.univ_nonempty (1 / 4 : ℝ)
  have hpl_ge : 1 / 16 ≤ softmaxPlConst sharpKernel sharpCost hγ₀ hγ₁ hτ sharpInit 0 /
      (1 - (99 / 100 : ℝ)) := by
    rw [softmaxPlConst_def, hρ_inf, hp_inf, show (Fintype.card (Fin 2) : ℝ) = 2 by norm_num]
    have hinv : (2 : ℝ)⁻¹ ≤ (mdpVisitationRatioSup sharpKernel hγ₀ hγ₁ sharpInit πOpt)⁻¹ :=
      (inv_le_inv₀ (by norm_num) hκ_pos).mpr hκ_le
    change 1 / 16 ≤ 2 * 1 * (1 - 99 / 100) * 2⁻¹ * (1 / 2) * (1 / 4) *
      (mdpVisitationRatioSup sharpKernel hγ₀ hγ₁ sharpInit πOpt)⁻¹ / (1 - 99 / 100)
    have hrat : 2 * (1 : ℝ) * (1 - 99 / 100) * 2⁻¹ * (1 / 2) * (1 / 4) *
        (mdpVisitationRatioSup sharpKernel hγ₀ hγ₁ sharpInit πOpt)⁻¹ / (1 - 99 / 100) =
        (1 / 8) * (mdpVisitationRatioSup sharpKernel hγ₀ hγ₁ sharpInit πOpt)⁻¹ := by
      field_simp; ring
    rw [hrat]; linarith
  rw [hgrad_sq]
  have hprod := mul_le_mul hpl_ge hgap (by norm_num : (0 : ℝ) ≤ 2375 / 303) (by linarith)
  linarith

end HorizonSharpnessFinTwo

end ProbabilityTheory

end
end
