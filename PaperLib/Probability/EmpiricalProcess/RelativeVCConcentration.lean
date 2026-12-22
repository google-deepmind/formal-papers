module

public import PaperLib.Probability.EmpiricalProcess.Shattering
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import TauCeti.Probability.Process.EmpiricalMeasure

import PaperLib.Probability.Distributions.BinomialMedian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Continuity
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Relative Vapnik–Chervonenkis Uniform Convergence Bounds

Distribution-free relative Vapnik–Chervonenkis (VC) uniform deviation inequalities via
double-sample Rademacher symmetrization, Rademacher Hoeffding concentration, and Kaas–Buhrman
binomial median rounding (under standard Lean axioms):

1. Polynomial Sauer–Shelah bounds $\sum_{k=0}^d \binom{m}{k} \le m^d$ and
   $\Pi_{\mathcal{C}}(m) \le m^d$ (`m, d ≥ 2`).
2. Rademacher Hoeffding tail $2^{-n} \#\{\sigma : t < \sum_i r_i(\sigma) f_i\} \le \exp(-t^2/(2M))$.
3. Countable-class lower, upper, and two-sided relative-VC bounds with rate
   $4 (\sum_{k=0}^d \binom{2n}{k}) e^{-n\varepsilon^2/4}$ (`n ≥ 1`, `n * ε^2 ≥ 5`), empirical
   measure bridge, and quadratic threshold conversions.
4. Uncountable relative-VC bounds for concentric closed balls in pseudo-metric spaces and closed
   left half-rays on $\mathbb{R}$, with a concrete witness on `([0, 1], volume.restrict [0, 1])`.

## Main declarations

- Growth & Hoeffding: `ProbabilityTheory.sum_choose_le_pow`,
  `ProbabilityTheory.HasVCDimLe.growthFunction_le_pow_of_two_le`,
  `ProbabilityTheory.exp_rademacher_pair_sum_le`.
- Empirical prob & countable bounds: `ProbabilityTheory.empSetProb`,
  `ProbabilityTheory.empSetProb_eq_empiricalMeasureOfFintype`,
  `ProbabilityTheory.HasVCDimLe.measureReal_relative_vc_lower_gt_le`,
  `ProbabilityTheory.HasVCDimLe.measureReal_relative_vc_upper_gt_le`,
  `ProbabilityTheory.HasVCDimLe.measureReal_relative_vc_gt_le`,
  `ProbabilityTheory.le_empSetProb_of_not_relative_lower`,
  `ProbabilityTheory.sub_le_empSetProb_of_not_relative_lower`,
  `ProbabilityTheory.empSetProb_lt_of_not_relative_upper`.
- Uncountable families & witness: `ProbabilityTheory.concentricClosedBalls`,
  `ProbabilityTheory.hasVCDimLe_concentricClosedBalls`,
  `ProbabilityTheory.rationalConcentricClosedBalls`,
  `ProbabilityTheory.measureReal_relative_concentricClosedBalls_gt_le`,
  `ProbabilityTheory.measureReal_relative_closedLeftHalfRays_gt_le`,
  `ProbabilityTheory.exists_nontrivial_relative_vc_witness`.

## References

* Xiaoyi Gu, Leman Akoglu, Alessandro Rinaldo, *Statistical Analysis of Nearest Neighbor Methods
  for Anomaly Detection*, arXiv:1907.03813 (2019) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Polynomial Sauer–Shelah Binomial-Sum Growth Bounds -/

section PolynomialSauerShelah

private lemma two_mul_choose_le_pow {m k : ℕ} (hk : 2 ≤ k) : 2 * m.choose k ≤ m ^ k :=
  ((Nat.mul_le_mul_right _ (by simpa [Nat.factorial_two] using Nat.factorial_le hk)).trans_eq
    (Nat.descFactorial_eq_factorial_mul_choose m k).symm).trans (Nat.descFactorial_le_pow m k)

/-- **Polynomial Sauer–Shelah binomial-sum bound**: for all integers $m \ge 2$ and $d \ge 2$,
$\sum_{k=0}^d \binom{m}{k} \le m^d$. -/
theorem sum_choose_le_pow {m d : ℕ} (hm : 2 ≤ m) (hd : 2 ≤ d) :
    ∑ k ∈ Finset.range (d + 1), m.choose k ≤ m ^ d := by
  induction d, hd using Nat.le_induction with
  | base =>
    have h2 : 2 * m.choose 2 = m * (m - 1) := by
      conv_lhs => arg 1; rw [← Nat.factorial_two]
      rw [← Nat.descFactorial_eq_factorial_mul_choose m 2, Nat.descFactorial_succ,
        Nat.descFactorial_one, Nat.mul_comm]
    have hm_sq : m * (m - 1) + m = m ^ 2 := by
      rw [show m * (m - 1) + m = m * (m - 1 + 1) by ring, Nat.sub_add_cancel (by omega), sq]
    have hmul : 2 * ∑ k ∈ Finset.range 3, m.choose k ≤ 2 * m ^ 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.choose_zero_right, Nat.choose_one_right, mul_add]; nlinarith
    exact Nat.le_of_mul_le_mul_left hmul two_pos
  | succ d _ ih =>
    have hstep : 2 * ∑ k ∈ Finset.range (d + 2), m.choose k ≤ 2 * m ^ (d + 1) := by
      rw [Finset.sum_range_succ, mul_add]
      have h12 := (Nat.mul_le_mul_left 2 ih).trans (Nat.mul_le_mul_right (m ^ d) hm)
      have h3 := two_mul_choose_le_pow (m := m) (by omega : 2 ≤ d + 1)
      linarith [show m * m ^ d + m ^ (d + 1) = 2 * m ^ (d + 1) by rw [pow_succ']; ring]
    exact Nat.le_of_mul_le_mul_left hstep two_pos

/-- **Polynomial VC growth bound**: if `HasVCDimLe 𝒞 d` with $d \ge 2$ and $m \ge 2$, then
$\Pi_{\mathcal{C}}(m) \le m^d$. -/
theorem HasVCDimLe.growthFunction_le_pow_of_two_le {α : Type*} {𝒞 : Set (Set α)} {d m : ℕ}
    (hvc : HasVCDimLe 𝒞 d) (hd : 2 ≤ d) (hm : 2 ≤ m) : growthFunction 𝒞 m ≤ m ^ d :=
  (hvc.growthFunction_le_sum_choose m).trans (sum_choose_le_pow hm hd)

end PolynomialSauerShelah

/-! ### 2. Rademacher Hoeffding Inequality and Coordinate-Swap Discrepancies -/

section RademacherHoeffding

private lemma rademacher_mgf_le {n : ℕ} (f : Fin n → ℝ) (lam : ℝ) :
    (2 : ℝ)⁻¹ ^ n * ∑ σ : Fin n → Bool,
        Real.exp (lam * ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * f i) ≤
      Real.exp (lam ^ 2 * (∑ i : Fin n, f i ^ 2) / 2) := by
  have hsum_prod :
      ∑ σ : Fin n → Bool, Real.exp (lam * ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * f i) =
        ∏ i : Fin n, (Real.exp (lam * f i) + Real.exp (-(lam * f i))) := by
    rw [show (fun σ : Fin n → Bool ↦
        Real.exp (lam * ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * f i)) =
        fun σ ↦ ∏ i : Fin n, Real.exp (lam * ((if σ i then (1 : ℝ) else -1) * f i)) from by
      ext σ; rw [Finset.mul_sum, Real.exp_sum],
      ← Fintype.prod_sum fun (i : Fin n) (b : Bool) ↦
        Real.exp (lam * ((if b then (1 : ℝ) else -1) * f i))]
    exact Finset.prod_congr rfl fun i _ ↦ by simp
  have hcosh : ∀ i : Fin n, (2 : ℝ)⁻¹ * (Real.exp (lam * f i) + Real.exp (-(lam * f i))) ≤
      Real.exp (lam ^ 2 * f i ^ 2 / 2) := fun i ↦ by
    have hle := Real.cosh_le_exp_half_sq (lam * f i)
    rw [Real.cosh_eq, div_eq_inv_mul] at hle; simpa [mul_pow, mul_assoc] using hle
  rw [hsum_prod,
    show (2 : ℝ)⁻¹ ^ n * ∏ i : Fin n, (Real.exp (lam * f i) + Real.exp (-(lam * f i))) =
      ∏ i : Fin n, ((2 : ℝ)⁻¹ * (Real.exp (lam * f i) + Real.exp (-(lam * f i)))) from by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hcosh i).trans_eq ?_
  rw [← Real.exp_sum, ← Finset.sum_div, ← Finset.mul_sum]

/-- **Rademacher Hoeffding tail inequality**: for every coefficient vector `f : Fin n → ℝ` with
$\sum_{i=0}^{n-1} f_i^2 \le M$ and every $t \ge 0$,
$$2^{-n} \#\left\{\sigma \in \{\mathrm{false}, \mathrm{true}\}^n :
  t < \sum_{i=0}^{n-1} r_i(\sigma) f_i\right\} \le \exp\!\left(-\frac{t^2}{2 M}\right).$$ -/
theorem exp_rademacher_pair_sum_le {n : ℕ} (f : Fin n → ℝ) {M t : ℝ}
    (hM : ∑ i : Fin n, f i ^ 2 ≤ M) (ht : 0 ≤ t) :
    (2 : ℝ)⁻¹ ^ n * ({σ : Fin n → Bool |
        t < ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * f i}.ncard : ℝ) ≤
      Real.exp (-t ^ 2 / (2 * M)) := by
  classical
  let S : Set (Fin n → Bool) :=
    {σ : Fin n → Bool | t < ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * f i}
  rcases ((Finset.sum_nonneg fun i _ ↦ sq_nonneg (f i)).trans hM).eq_or_lt with rfl | hM_pos
  · have hzero : ∀ i : Fin n, f i = 0 := fun i ↦ sq_eq_zero_iff.mp (le_antisymm
      ((Finset.single_le_sum (fun j _ ↦ sq_nonneg (f j)) (Finset.mem_univ i)).trans hM)
      (sq_nonneg _))
    have hS0 : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun σ (hσ : _ < _) ↦ by
      simp only [hzero, mul_zero, Finset.sum_const_zero] at hσ; linarith
    change (2 : ℝ)⁻¹ ^ n * (S.ncard : ℝ) ≤ _; rw [hS0, Set.ncard_empty, Nat.cast_zero, mul_zero]
    positivity
  · let lam : ℝ := t / M
    have hmarkov : (S.toFinset.card : ℝ) ≤ Real.exp (-lam * t) * ∑ σ : Fin n → Bool,
        Real.exp (lam * ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * f i) := by
      have hpt : ∀ σ ∈ S.toFinset, (1 : ℝ) ≤ Real.exp (-lam * t) *
          Real.exp (lam * ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * f i) := fun σ hσ ↦ by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        linarith [mul_le_mul_of_nonneg_left (Set.mem_toFinset.mp hσ : t < _).le
          (div_nonneg ht hM_pos.le)]
      refine ((Finset.sum_le_sum hpt).trans' (by simp)).trans
        ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity).trans_eq
          (Finset.mul_sum _ _ _).symm)
    have hexp_le : lam ^ 2 * (∑ i : Fin n, f i ^ 2) / 2 ≤ lam ^ 2 * M / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM (sq_nonneg lam)) zero_le_two
    have hexp_eq : Real.exp (-lam * t) * Real.exp (lam ^ 2 * M / 2) =
        Real.exp (-t ^ 2 / (2 * M)) := by
      rw [← Real.exp_add]; congr 1; dsimp only [lam]; field_simp [hM_pos.ne']; ring
    change (2 : ℝ)⁻¹ ^ n * (S.ncard : ℝ) ≤ _
    rw [show S.ncard = S.toFinset.card by rw [← Set.ncard_coe_finset, Set.coe_toFinset]]
    have h1 := mul_le_mul_of_nonneg_left hmarkov (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n)
    have h2 := mul_le_mul_of_nonneg_left (rademacher_mgf_le f lam) (Real.exp_pos (-lam * t)).le
    have h3 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos (-lam * t)).le
    linarith

private def coordSwap {α : Type*} {n : ℕ} (σ : Fin n → Bool)
    (p : (Fin n → α) × (Fin n → α)) : (Fin n → α) × (Fin n → α) :=
  (fun i ↦ if σ i then p.2 i else p.1 i, fun i ↦ if σ i then p.1 i else p.2 i)

private lemma mp_coordSwap {α : Type*} [MeasurableSpace α] {n : ℕ} (P : Measure α)
    [IsProbabilityMeasure P] (σ : Fin n → Bool) :
    MeasurePreserving (coordSwap (α := α) σ)
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P))
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) := by
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow α α (Fin n)
  let f (i : Fin n) : α × α → α × α := if σ i then Prod.swap else id
  have mp_f : ∀ i : Fin n, MeasurePreserving (f i) (P.prod P) (P.prod P) := fun i ↦ by
    cases h : σ i <;> simpa [f, h] using (by first | exact MeasurePreserving.id (P.prod P) |
      exact Measure.measurePreserving_swap)
  have mp2 := measurePreserving_arrowProdEquivProdArrow α α (Fin n) (fun _ ↦ P) (fun _ ↦ P)
  rw [← show (e1 ∘ (fun (z : Fin n → α × α) i ↦ f i (z i)) ∘ e1.symm) = coordSwap σ by
    ext p i <;> cases h : σ i <;> simp [e1, f, coordSwap, h,
      MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]]
  exact mp2.comp ((measurePreserving_pi _ _ mp_f).comp mp2.symm)

private def traceLeftCount {n : ℕ} (T : Finset (Fin (n + n))) (σ : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ (if σ i then Fin.natAdd n i else Fin.castAdd n i) ∈ T).card

private def traceRightCount {n : ℕ} (T : Finset (Fin (n + n))) (σ : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ (if σ i then Fin.castAdd n i else Fin.natAdd n i) ∈ T).card

private lemma traceLeftCount_add_traceRightCount {n : ℕ} (T : Finset (Fin (n + n)))
    (σ : Fin n → Bool) : traceLeftCount T σ + traceRightCount T σ = T.card := by
  let a : Fin n → ℕ := fun i ↦ if Fin.castAdd n i ∈ T then 1 else 0
  let b : Fin n → ℕ := fun i ↦ if Fin.natAdd n i ∈ T then 1 else 0
  have hsum : traceLeftCount T σ + traceRightCount T σ = ∑ i : Fin n, (a i + b i) := by
    simp only [traceLeftCount, traceRightCount, Finset.card_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by cases σ i <;> simp [a, b, Nat.add_comm]
  have hcard : T.card = ∑ i : Fin n, (a i + b i) := by
    rw [show T.card = ∑ k : Fin (n + n), if k ∈ T then 1 else 0 by simp,
      ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type, Finset.sum_add_distrib]
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]; congr 1
  exact hsum.trans hcard.symm

private lemma traceRightCount_sub_traceLeftCount {n : ℕ} (T : Finset (Fin (n + n)))
    (σ : Fin n → Bool) :
    (traceRightCount T σ : ℝ) - (traceLeftCount T σ : ℝ) =
      ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) *
        ((if Fin.castAdd n i ∈ T then (1 : ℝ) else 0) -
          (if Fin.natAdd n i ∈ T then (1 : ℝ) else 0)) := by
  simp only [traceRightCount, traceLeftCount, Finset.card_filter, Nat.cast_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by cases σ i <;> simp

private lemma ncard_trace_discrepancy_gt_le {n : ℕ} (hn : 1 ≤ n) (T : Finset (Fin (n + n)))
    {ε : ℝ} (hε : 0 < ε) (flip : Bool) :
    ({σ : Fin n → Bool | let u : ℝ := (traceLeftCount T σ : ℝ) / n
      let v : ℝ := (traceRightCount T σ : ℝ) / n
      ε * √((u + v) / 2) < if flip then u - v else v - u}.ncard : ℝ) ≤
      (2 : ℝ) ^ n * Real.exp (-(n : ℝ) * ε ^ 2 / 4) := by
  let E : Set (Fin n → Bool) := {σ : Fin n → Bool |
    let u : ℝ := (traceLeftCount T σ : ℝ) / n; let v : ℝ := (traceRightCount T σ : ℝ) / n
    ε * √((u + v) / 2) < if flip then u - v else v - u}
  change (E.ncard : ℝ) ≤ _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let f : Fin n → ℝ := fun i ↦ (if flip then (-1 : ℝ) else 1) *
    ((if Fin.castAdd n i ∈ T then (1 : ℝ) else 0) -
      (if Fin.natAdd n i ∈ T then (1 : ℝ) else 0))
  have hsq_le : ∑ i : Fin n, f i ^ 2 ≤ (T.card : ℝ) := by
    have hnat := traceLeftCount_add_traceRightCount T (fun _ ↦ false)
    simp only [traceLeftCount, traceRightCount, Bool.false_eq_true, ↓reduceIte,
      Finset.card_filter] at hnat
    refine (Finset.sum_le_sum fun i _ ↦ (by
      dsimp only [f]; split_ifs <;> cases flip <;> norm_num :
      f i ^ 2 ≤ (if Fin.castAdd n i ∈ T then (1 : ℝ) else 0) +
        (if Fin.natAdd n i ∈ T then (1 : ℝ) else 0))).trans_eq ?_
    exact_mod_cast (by simpa [Finset.sum_add_distrib] using hnat :
      (∑ i : Fin n, ((if Fin.castAdd n i ∈ T then 1 else 0) +
        (if Fin.natAdd n i ∈ T then 1 else 0))) = T.card)
  let t : ℝ := (n : ℝ) * ε * √((T.card : ℝ) / (2 * n))
  rcases Nat.eq_zero_or_pos T.card with hT0 | hT_pos
  · have hE0 : E = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun σ (hσ : _ < _) ↦ by
      have hsum0 := (traceLeftCount_add_traceRightCount T σ).trans hT0
      cases flip <;> simp [show traceLeftCount T σ = 0 by omega,
        show traceRightCount T σ = 0 by omega] at hσ
    rw [hE0, Set.ncard_empty, Nat.cast_zero]; positivity
  · have hT_pos' : (0 : ℝ) < T.card := Nat.cast_pos.mpr hT_pos
    have hsub : E ⊆ {σ : Fin n → Bool | t < ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * f i} := by
      intro σ hσ; rw [Set.mem_ofPred_eq] at hσ ⊢
      have hadd : (traceLeftCount T σ : ℝ) / n + (traceRightCount T σ : ℝ) / n =
          (T.card : ℝ) / n := by
        rw [← add_div, ← Nat.cast_add, traceLeftCount_add_traceRightCount]
      have hdiff : (if flip then (traceLeftCount T σ : ℝ) / n - (traceRightCount T σ : ℝ) / n
          else (traceRightCount T σ : ℝ) / n - (traceLeftCount T σ : ℝ) / n) =
          (∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * f i) / n := by
        have hrd := traceRightCount_sub_traceLeftCount T σ
        cases flip
        · simp only [Bool.false_eq_true, ↓reduceIte, f, one_mul]; rw [← sub_div, hrd]
        · simp only [↓reduceIte, f, neg_one_mul]
          rw [← sub_div, ← neg_sub (traceRightCount T σ : ℝ) (traceLeftCount T σ : ℝ), hrd,
            ← Finset.sum_neg_distrib]; simp only [← mul_neg]
      dsimp only [E] at hσ
      rw [hadd, div_div, mul_comm (n : ℝ) 2, hdiff, lt_div_iff₀ hn_pos] at hσ
      linarith [show t = ε * √((T.card : ℝ) / (2 * n)) * n by dsimp only [t]; ring]
    have hhoef := exp_rademacher_pair_sum_le f hsq_le (mul_nonneg (mul_nonneg hn_pos.le hε.le)
      (Real.sqrt_nonneg ((T.card : ℝ) / (2 * n))))
    have hm_exp : -t ^ 2 / (2 * (T.card : ℝ)) = -(n : ℝ) * ε ^ 2 / 4 := by
      have hsq : t ^ 2 = (n : ℝ) ^ 2 * ε ^ 2 * ((T.card : ℝ) / (2 * n)) := by
        dsimp only [t]; rw [mul_pow, mul_pow,
          Real.sq_sqrt (div_nonneg hT_pos'.le (mul_nonneg zero_le_two hn_pos.le))]
      rw [hsq]
      calc -((n : ℝ) ^ 2 * ε ^ 2 * ((T.card : ℝ) / (2 * n))) / (2 * (T.card : ℝ))
          = -(n : ℝ) * ε ^ 2 / 4 * (((n : ℝ) / n) * ((T.card : ℝ) / T.card)) := by ring
        _ = -(n : ℝ) * ε ^ 2 / 4 := by
          rw [div_self hn_pos.ne', div_self hT_pos'.ne', mul_one, mul_one]
    rw [hm_exp] at hhoef
    have hcard_le : (E.ncard : ℝ) ≤
        ({σ : Fin n → Bool | t < ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * f i}.ncard : ℝ) :=
      by exact_mod_cast Set.ncard_le_ncard hsub (Set.toFinite _)
    refine hcard_le.trans ((mul_le_mul_of_nonneg_left hhoef (by positivity :
      (0 : ℝ) ≤ (2 : ℝ) ^ n)).trans_eq' ?_)
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]

end RademacherHoeffding

/-! ### 3. Empirical Set Probability, Binomial Rounding, and Countable Relative-VC Bounds -/

section EmpiricalSetProb

/-- Empirical probability $P_n(C) = n^{-1} \#\{i \in \mathrm{Fin}\,n : S_i \in C\}$ of a set
$C \subseteq \alpha$ on a sample $S : \mathrm{Fin}\,n \to \alpha$. -/
def empSetProb {α : Type*} {n : ℕ} (S : Fin n → α) (C : Set α) : ℝ :=
  let _ := Classical.propDecidable
  ((Finset.univ.filter fun i : Fin n ↦ S i ∈ C).card : ℝ) / n

/-- Definitional expansion of `empSetProb`. -/
lemma empSetProb_def {α : Type*} {n : ℕ} (S : Fin n → α) (C : Set α) :
    let _ := Classical.propDecidable
    empSetProb S C = ((Finset.univ.filter fun i : Fin n ↦ S i ∈ C).card : ℝ) / n := by
  rw [empSetProb]

/-- Cardinality representation of `empSetProb` via `Set.ncard`. -/
theorem empSetProb_eq_div_ncard {α : Type*} {n : ℕ} (S : Fin n → α) (C : Set α) :
    empSetProb S C = ({i : Fin n | S i ∈ C}.ncard : ℝ) / n := by
  classical
  rw [empSetProb_def, show ({i : Fin n | S i ∈ C} : Set (Fin n)) =
    ↑(Finset.univ.filter fun i : Fin n ↦ S i ∈ C) from by ext i; simp, Set.ncard_coe_finset]

/-- Indicator-sum representation of `empSetProb`. -/
theorem empSetProb_eq_sum_indicator {α : Type*} {n : ℕ} (S : Fin n → α) (C : Set α) :
    empSetProb S C = (∑ i : Fin n, C.indicator (1 : α → ℝ) (S i)) / n := by
  classical
  rw [empSetProb_def]; simp [Set.indicator_apply, Finset.sum_boole]

/-- Bridge between `empSetProb` and `TauCeti.Probability.empiricalMeasureOfFintype`. -/
theorem empSetProb_eq_empiricalMeasureOfFintype {α : Type*} [MeasurableSpace α] {n : ℕ}
    [NeZero n] (S : Fin n → α) {C : Set α} (hC : MeasurableSet C) :
    empSetProb S C = (TauCeti.Probability.empiricalMeasureOfFintype S : Measure α).real C := by
  rw [empSetProb_eq_sum_indicator, measureReal_def,
    TauCeti.Probability.empiricalMeasureOfFintype_apply hC, Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun i _ ↦ by by_cases hi : S i ∈ C <;> simp [hi]]
  simp_rw [show ∀ i : Fin n,
      (C.indicator (1 : α → ℝ≥0∞) (S i)).toReal = C.indicator (1 : α → ℝ) (S i) from
    fun i ↦ by by_cases hi : S i ∈ C <;> simp [hi], inv_mul_eq_div]

/-- `empSetProb` of the empty set is `0`. -/
@[simp, grind =] theorem empSetProb_empty {α : Type*} {n : ℕ} (S : Fin n → α) :
    empSetProb S ∅ = 0 := by simp [empSetProb_eq_sum_indicator]

/-- `empSetProb` of `Set.univ` equals `1` whenever $n \ge 1$. -/
theorem empSetProb_univ {α : Type*} {n : ℕ} (hn : 1 ≤ n) (S : Fin n → α) :
    empSetProb S Set.univ = 1 := by simp [empSetProb_eq_sum_indicator, (Nat.cast_pos.mpr hn).ne']

/-- Nonnegativity of `empSetProb`. -/
theorem empSetProb_nonneg {α : Type*} {n : ℕ} (S : Fin n → α) (C : Set α) :
    0 ≤ empSetProb S C := by rw [empSetProb_eq_div_ncard]; positivity

/-- Unit upper bound `empSetProb S C ≤ 1`. -/
theorem empSetProb_le_one {α : Type*} {n : ℕ} (S : Fin n → α) (C : Set α) :
    empSetProb S C ≤ 1 := by
  classical
  rw [empSetProb_def]
  exact div_le_one_of_le₀
    (by exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)) (Nat.cast_nonneg n)

/-- Monotonicity of `empSetProb` with respect to set inclusion. -/
theorem empSetProb_mono {α : Type*} {n : ℕ} (S : Fin n → α) {C D : Set α} (hCD : C ⊆ D) :
    empSetProb S C ≤ empSetProb S D := by
  rw [empSetProb_eq_sum_indicator, empSetProb_eq_sum_indicator]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦
    Set.indicator_le_indicator_of_subset hCD (fun _ ↦ zero_le_one) (S i)) (Nat.cast_nonneg n)

/-- Measurability of `S ↦ empSetProb S C` when `C` is measurable. -/
theorem measurable_empSetProb {α : Type*} [MeasurableSpace α] (n : ℕ) {C : Set α}
    (hC : MeasurableSet C) : Measurable fun S : Fin n → α ↦ empSetProb S C := by
  simp_rw [empSetProb_eq_sum_indicator]
  exact (Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_one.indicator hC).comp (measurable_pi_apply i)).div_const (n : ℝ)

end EmpiricalSetProb

section RelativeVCBounds

private lemma relative_lower_algebra {n : ℕ} {ε q u v : ℝ} (hε : 0 < ε) (h5 : 5 ≤ (n : ℝ) * ε ^ 2)
    (hu : 0 ≤ u) (hq : ε ^ 2 + ε * √u < q - u) (hv : q - 1 / n < v) :
    ε * √((u + v) / 2) < v - u := by
  have hn_pos : (0 : ℝ) < n := lt_of_not_ge fun _ ↦ by nlinarith [sq_nonneg ε]
  have hinv_le : 1 / (n : ℝ) ≤ ε ^ 2 / 5 := (div_le_div_iff₀ hn_pos (by norm_num)).mpr (by linarith)
  set d : ℝ := v - u
  have hd_gt : 4 / 5 * ε ^ 2 + ε * √u < d := by dsimp [d]; linarith
  have hsq_lt : (11 / 20 * ε ^ 2 + ε * √u) ^ 2 < (d - 1 / 4 * ε ^ 2) ^ 2 :=
    sq_lt_sq' (by linarith [mul_nonneg hε.le (Real.sqrt_nonneg u), sq_nonneg ε]) (by linarith)
  have hquad : ε ^ 2 * ((u + v) / 2) < d ^ 2 := by
    have hsqrt_sq : √u ^ 2 = u := Real.sq_sqrt hu
    have hε3_nn : 0 ≤ ε ^ 3 * √u := by positivity
    rw [show (u + v) / 2 = u + d / 2 by dsimp [d]; ring]; nlinarith [sq_pos_of_pos hε]
  exact (lt_div_iff₀' hε).mp
    ((Real.sqrt_lt' (div_pos (lt_of_le_of_lt (by positivity) hd_gt) hε)).mpr
      (by rw [div_pow, lt_div_iff₀ (sq_pos_of_pos hε)]; linarith))

private lemma relative_upper_algebra {n : ℕ} {ε q u v : ℝ} (hε : 0 < ε) (h5 : 5 ≤ (n : ℝ) * ε ^ 2)
    (hq0 : 0 ≤ q) (hu : ε ^ 2 + ε * √q < u - q) (hv : v < q + 1 / n) :
    ε * √((u + v) / 2) < u - v := by
  have hn_pos : (0 : ℝ) < n := lt_of_not_ge fun _ ↦ by nlinarith [sq_nonneg ε]
  have hinv_le : 1 / (n : ℝ) ≤ ε ^ 2 / 5 := (div_le_div_iff₀ hn_pos (by norm_num)).mpr (by linarith)
  set d : ℝ := u - v
  have hd_gt : 4 / 5 * ε ^ 2 + ε * √q < d := by dsimp [d]; linarith
  have hsq_lt : (11 / 20 * ε ^ 2 + ε * √q) ^ 2 < (d - 1 / 4 * ε ^ 2) ^ 2 :=
    sq_lt_sq' (by linarith [mul_nonneg hε.le (Real.sqrt_nonneg q), sq_nonneg ε]) (by linarith)
  have hquad : ε ^ 2 * ((u + v) / 2) < d ^ 2 := by
    have hsqrt_sq : √q ^ 2 = q := Real.sq_sqrt hq0
    have hε3_nn : 0 ≤ ε ^ 3 * √q := by positivity
    have hstep1 := mul_lt_mul_of_pos_left (by dsimp [d]; linarith :
      (u + v) / 2 < q + ε ^ 2 / 5 + d / 2) (sq_pos_of_pos hε)
    nlinarith [sq_pos_of_pos hε]
  exact (lt_div_iff₀' hε).mp
    ((Real.sqrt_lt' (div_pos (lt_of_le_of_lt (by positivity) hd_gt) hε)).mpr
      (by rw [div_pow, lt_div_iff₀ (sq_pos_of_pos hε)]; linarith))

private lemma hasLaw_filter_card_binomial {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] (n : ℕ) {C : Set α} (hC : MeasurableSet C) :
    HasLaw (fun S' : Fin n → α ↦ by
        classical exact (Finset.univ.filter fun j : Fin n ↦ S' j ∈ C).card)
      Bin(n, ⟨P.real C, ⟨measureReal_nonneg, measureReal_le_one⟩⟩)
      (Measure.pi fun _ : Fin n ↦ P) := by
  classical
  let q : unitInterval := ⟨P.real C, ⟨measureReal_nonneg, measureReal_le_one⟩⟩
  let μn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ P
  let X : Fin n → (Fin n → α) → ℕ := fun j S' ↦ C.indicator (1 : α → ℕ) (S' j)
  have hindep : iIndepFun X μn :=
    (iIndepFun_pi fun _ ↦ aemeasurable_id).comp (fun _ ↦ C.indicator (1 : α → ℕ))
      fun _ ↦ Measurable.indicator measurable_const hC
  have hlaw_j : ∀ j : Fin n, HasLaw (X j) Ber((1 : ℕ), 0, q) μn := fun j ↦
    (hasLaw_indicator_one_bernoulliMeasure (M := ℕ) hC.nullMeasurableSet).comp
      (measurePreserving_eval (fun _ : Fin n ↦ P) j).hasLaw
  have hsum_eq : (fun S' : Fin n → α ↦ ∑ j : Fin n, X j S') =
      (fun S' : Fin n → α ↦ (Finset.univ.filter fun j : Fin n ↦ S' j ∈ C).card) := by
    ext S'; simp [X, Set.indicator_apply, Finset.sum_boole]
  simpa [hsum_eq, Fintype.card_fin] using
    TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep hlaw_j

private lemma half_lt_prob_empSetProb_gt_sub_inv {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {C : Set α} (hC : MeasurableSet C) :
    (1 / 2 : ℝ) < (Measure.pi fun _ : Fin n ↦ P).real
      {S' : Fin n → α | P.real C - 1 / n < empSetProb S' C} := by
  classical
  let q : unitInterval := ⟨P.real C, ⟨measureReal_nonneg, measureReal_le_one⟩⟩
  let count : (Fin n → α) → ℕ := fun S' ↦ (Finset.univ.filter fun j : Fin n ↦ S' j ∈ C).card
  have hlaw_ici := (hasLaw_filter_card_binomial P n hC).measureReal_eq
    (p := fun k : ℕ ↦ ⌊(n : ℝ) * (q : ℝ)⌋₊ ≤ k) measurableSet_Ici
  refine (one_half_lt_binomial_real_Ici_floor n q).trans_le
    (hlaw_ici ▸ measureReal_mono fun S' hS' ↦ ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  simpa [empSetProb_def, count] using (lt_div_iff₀ hn_pos).mpr (by
    rw [sub_mul, inv_mul_cancel₀ hn_pos.ne']
    linarith [Nat.sub_one_lt_floor ((n : ℝ) * P.real C), (by exact_mod_cast hS' :
      (⌊(n : ℝ) * P.real C⌋₊ : ℝ) ≤ (count S' : ℝ))])

private lemma half_lt_prob_empSetProb_lt_add_inv {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {C : Set α} (hC : MeasurableSet C) :
    (1 / 2 : ℝ) < (Measure.pi fun _ : Fin n ↦ P).real
      {S' : Fin n → α | empSetProb S' C < P.real C + 1 / n} := by
  classical
  let q : unitInterval := ⟨P.real C, ⟨measureReal_nonneg, measureReal_le_one⟩⟩
  let count : (Fin n → α) → ℕ := fun S' ↦ (Finset.univ.filter fun j : Fin n ↦ S' j ∈ C).card
  have hlaw_iic := (hasLaw_filter_card_binomial P n hC).measureReal_eq
    (p := fun k : ℕ ↦ k ≤ ⌈(n : ℝ) * (q : ℝ)⌉₊) measurableSet_Iic
  refine (one_half_lt_binomial_real_Iic_ceil n q).trans_le
    (hlaw_iic ▸ measureReal_mono fun S' hS' ↦ ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  simpa [empSetProb_def, count] using (div_lt_iff₀ hn_pos).mpr (by
    rw [add_mul, inv_mul_cancel₀ hn_pos.ne']
    linarith [Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg n)
        (measureReal_nonneg : 0 ≤ P.real C)),
      (by exact_mod_cast hS' : (count S' : ℝ) ≤ (⌈(n : ℝ) * P.real C⌉₊ : ℝ))])

private lemma symm_pair_event_card_le {α : Type*} {𝒞 : Set (Set α)} {d n : ℕ} (hn : 1 ≤ n)
    (hvc : HasVCDimLe 𝒞 d) {ε : ℝ} (hε : 0 < ε) (flip : Bool) (S S' : Fin n → α) :
    (2 : ℝ)⁻¹ ^ n * ∑ σ : Fin n → Bool, ({p : (Fin n → α) × (Fin n → α) | ∃ C ∈ 𝒞,
        let u := empSetProb p.1 C; let v := empSetProb p.2 C
        ε * √((u + v) / 2) < if flip then u - v else v - u}).indicator
          (1 : (Fin n → α) × (Fin n → α) → ℝ) (coordSwap σ (S, S')) ≤
      (∑ k ∈ Finset.range (d + 1), ((2 * n).choose k : ℝ)) *
        Real.exp (-(n : ℝ) * ε ^ 2 / 4) := by
  classical
  let A : Set ((Fin n → α) × (Fin n → α)) := {p | ∃ C ∈ 𝒞,
    let u := empSetProb p.1 C; let v := empSetProb p.2 C
    ε * √((u + v) / 2) < if flip then u - v else v - u}
  let u : Fin (n + n) → α := Fin.append S S'
  let good : Set (Fin n → Bool) := {σ : Fin n → Bool | coordSwap σ (S, S') ∈ A}
  have hsum_ind : ∑ σ : Fin n → Bool,
      A.indicator (1 : (Fin n → α) × (Fin n → α) → ℝ) (coordSwap σ (S, S')) = (good.ncard : ℝ) := by
    rw [show good.ncard = good.toFinset.card by rw [← Set.ncard_coe_finset, Set.coe_toFinset]]
    simp only [Set.indicator_apply, Pi.one_apply, Finset.sum_boole, good]
    exact congrArg (fun s : Finset (Fin n → Bool) ↦ (s.card : ℝ)) (Finset.ext fun _ ↦ by simp)
  let badOfTrace (T : Finset (Fin (n + n))) : Set (Fin n → Bool) :=
    {σ : Fin n → Bool | let uσ : ℝ := (traceLeftCount T σ : ℝ) / n
      let vσ : ℝ := (traceRightCount T σ : ℝ) / n
      ε * √((uσ + vσ) / 2) < if flip then uσ - vσ else vσ - uσ}
  have hgood_sub : good ⊆ ⋃ T ∈ tupleTrace 𝒞 u, badOfTrace T := by
    intro σ ⟨C, hC, hC_ineq⟩
    let T : Finset (Fin (n + n)) := Finset.univ.filter fun k : Fin (n + n) ↦ u k ∈ C
    have hu_eq : empSetProb (coordSwap σ (S, S')).1 C = (traceLeftCount T σ : ℝ) / n := by
      rw [empSetProb_def, show (Finset.univ.filter fun i : Fin n ↦ (coordSwap σ (S, S')).1 i ∈ C) =
          Finset.univ.filter fun i ↦ (if σ i then Fin.natAdd n i else Fin.castAdd n i) ∈ T from
        Finset.ext fun i ↦ by cases h : σ i <;> simp only [Finset.mem_filter, Finset.mem_univ,
          true_and, T, coordSwap, h, u, Fin.append_left, Fin.append_right, Bool.false_eq_true,
          ↓reduceIte], traceLeftCount]
    have hv_eq : empSetProb (coordSwap σ (S, S')).2 C = (traceRightCount T σ : ℝ) / n := by
      rw [empSetProb_def, show (Finset.univ.filter fun i : Fin n ↦ (coordSwap σ (S, S')).2 i ∈ C) =
          Finset.univ.filter fun i ↦ (if σ i then Fin.castAdd n i else Fin.natAdd n i) ∈ T from
        Finset.ext fun i ↦ by cases h : σ i <;> simp only [Finset.mem_filter, Finset.mem_univ,
          true_and, T, coordSwap, h, u, Fin.append_left, Fin.append_right, Bool.false_eq_true,
          ↓reduceIte], traceRightCount]
    refine Set.mem_iUnion₂.mpr ⟨T, filter_mem_tupleTrace hC u, ?_⟩
    rw [Set.mem_ofPred_eq]; simpa only [hu_eq, hv_eq] using hC_ineq
  have hcard_good : (good.ncard : ℝ) ≤ ∑ T ∈ tupleTrace 𝒞 u, ((badOfTrace T).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_le_ncard hgood_sub (Set.toFinite _)).trans (by
      rw [show (⋃ T ∈ tupleTrace 𝒞 u, badOfTrace T) =
          ↑((tupleTrace 𝒞 u).biUnion fun T ↦ (badOfTrace T).toFinset) from by ext σ; simp,
        Set.ncard_coe_finset]
      exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun T _ ↦
        (show (badOfTrace T).toFinset.card = (badOfTrace T).ncard by
          rw [← Set.ncard_coe_finset, Set.coe_toFinset]).le))
  have hsum_bound : (good.ncard : ℝ) ≤
      (tupleTrace 𝒞 u).card * ((2 : ℝ) ^ n * Real.exp (-(n : ℝ) * ε ^ 2 / 4)) :=
    hcard_good.trans ((Finset.sum_le_sum fun T _ ↦
      ncard_trace_discrepancy_gt_le hn T hε flip).trans_eq (by simp))
  have htrace_le : ((tupleTrace 𝒞 u).card : ℝ) ≤
      ∑ k ∈ Finset.range (d + 1), ((2 * n).choose k : ℝ) := by
    exact_mod_cast (hvc.card_tupleTrace_fin_le_sum_choose (n + n) u).trans_eq
      (by simp [two_mul] : ∑ k ∈ Finset.range (d + 1), (n + n).choose k =
        ∑ k ∈ Finset.range (d + 1), (2 * n).choose k)
  have hbd : (2 : ℝ)⁻¹ ^ n * (good.ncard : ℝ) ≤
      ((tupleTrace 𝒞 u).card : ℝ) * Real.exp (-(n : ℝ) * ε ^ 2 / 4) := by
    refine (mul_le_mul_of_nonneg_left hsum_bound (by positivity)).trans_eq ?_
    have h2 : (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
    linear_combination ((tupleTrace 𝒞 u).card : ℝ) * Real.exp (-(n : ℝ) * ε ^ 2 / 4) * h2
  rw [hsum_ind]; exact hbd.trans (mul_le_mul_of_nonneg_right htrace_le (by positivity))

private lemma measurableSet_exists_mem {α β : Type*} [MeasurableSpace β] {𝒞 : Set (Set α)}
    (hcount : 𝒞.Countable) {p : Set α → β → Prop}
    (hp : ∀ C ∈ 𝒞, MeasurableSet {x : β | p C x}) :
    MeasurableSet {x : β | ∃ C ∈ 𝒞, p C x} := by
  rw [show {x : β | ∃ C ∈ 𝒞, p C x} = ⋃ C ∈ 𝒞, {x : β | p C x} by ext; simp]
  exact MeasurableSet.biUnion hcount hp

private lemma relative_vc_symm_core {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {𝒞 : Set (Set α)} {d n : ℕ} (hn : 1 ≤ n)
    (hvc : HasVCDimLe 𝒞 d) (hcount : 𝒞.Countable) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C)
    {ε : ℝ} (hε : 0 < ε) (flip : Bool) {E : Set (Fin n → α)} (hE_meas : MeasurableSet E)
    (hE_slice : ∀ S ∈ E, ∃ C ∈ 𝒞, (1 / 2 : ℝ) ≤ (Measure.pi fun _ : Fin n ↦ P).real
        {S' : Fin n → α | let u := empSetProb S C; let v := empSetProb S' C
          ε * √((u + v) / 2) < if flip then u - v else v - u}) :
    (Measure.pi fun _ : Fin n ↦ P).real E ≤
      2 * (∑ k ∈ Finset.range (d + 1), ((2 * n).choose k : ℝ)) *
        Real.exp (-(n : ℝ) * ε ^ 2 / 4) := by
  classical
  let μn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ P
  let A : Set ((Fin n → α) × (Fin n → α)) :=
    {p | ∃ C ∈ 𝒞, let u := empSetProb p.1 C; let v := empSetProb p.2 C
      ε * √((u + v) / 2) < if flip then u - v else v - u}
  have hA_meas : MeasurableSet A := measurableSet_exists_mem hcount fun C hC ↦ by
    have hm := measurable_empSetProb n (hmeas C hC)
    exact measurableSet_lt
      ((((hm.comp measurable_fst).add (hm.comp measurable_snd)).div_const 2).sqrt.const_mul ε)
      (by cases flip <;> first | exact (hm.comp measurable_snd).sub (hm.comp measurable_fst) |
        exact (hm.comp measurable_fst).sub (hm.comp measurable_snd))
  have hA_int : Integrable (A.indicator (1 : (Fin n → α) × (Fin n → α) → ℝ)) (μn.prod μn) :=
    (integrable_const (1 : ℝ)).indicator hA_meas
  have htonelli : (1 / 2 : ℝ) * μn.real E ≤ (μn.prod μn).real A := by
    rw [← integral_indicator_one hE_meas, ← integral_const_mul,
      ← integral_indicator_one hA_meas, integral_prod _ hA_int]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hE_meas |>.const_mul _)
      hA_int.integral_prod_left fun S ↦ ?_
    by_cases hS : S ∈ E
    · obtain ⟨C, hC, hslice_prob⟩ := hE_slice S hS
      rw [show (fun S' ↦ A.indicator (1 : (Fin n → α) × (Fin n → α) → ℝ) (S, S')) =
          ({S' : Fin n → α | (S, S') ∈ A}).indicator (1 : (Fin n → α) → ℝ) from
        funext fun S' ↦ by by_cases h : (S, S') ∈ A <;> simp [h],
        integral_indicator_one (show MeasurableSet {S' : Fin n → α | (S, S') ∈ A} from
          hA_meas.preimage measurable_prodMk_left), Set.indicator_of_mem hS, Pi.one_apply, mul_one]
      exact hslice_prob.trans (measureReal_mono fun S' hS' ↦ ⟨C, hC, hS'⟩)
    · rw [Set.indicator_of_notMem hS, mul_zero]
      exact integral_nonneg fun S' ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hint_σ : ∀ σ : Fin n → Bool, Integrable
      (fun p ↦ A.indicator (1 : (Fin n → α) × (Fin n → α) → ℝ) (coordSwap σ p)) (μn.prod μn) :=
    fun σ ↦ memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr hA_int).comp_measurePreserving (mp_coordSwap P σ))
  have hsymm : (μn.prod μn).real A = ∫ p, (2 : ℝ)⁻¹ ^ n * ∑ σ : Fin n → Bool,
      A.indicator (1 : (Fin n → α) × (Fin n → α) → ℝ) (coordSwap σ p) ∂(μn.prod μn) := by
    have hconst : ∀ σ : Fin n → Bool,
        ∫ p, A.indicator (1 : (Fin n → α) × (Fin n → α) → ℝ) (coordSwap σ p) ∂(μn.prod μn) =
          (μn.prod μn).real A := fun σ ↦ by
      have mp := mp_coordSwap P σ
      rw [← integral_indicator_one hA_meas]; conv_rhs => rw [← mp.map_eq]
      exact (integral_map mp.measurable.aemeasurable
        (measurable_one.indicator hA_meas).aestronglyMeasurable).symm
    rw [integral_const_mul, integral_finsetSum _ fun σ _ ↦ hint_σ σ]
    simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero n two_ne_zero), one_mul]
  have hcomb : (1 / 2 : ℝ) * μn.real E ≤ (∑ k ∈ Finset.range (d + 1), ((2 * n).choose k : ℝ)) *
      Real.exp (-(n : ℝ) * ε ^ 2 / 4) :=
    htonelli.trans (hsymm ▸ (integral_mono
      ((integrable_finsetSum Finset.univ fun σ _ ↦ hint_σ σ).const_mul ((2 : ℝ)⁻¹ ^ n))
      (integrable_const _) fun ⟨S, S'⟩ ↦ symm_pair_event_card_le hn hvc hε flip S S').trans_eq
      (by rw [integral_const, probReal_univ, one_smul]))
  linarith

/-- **Countable-class Lower Relative-VC Inequality**: for any countable family $\mathcal{C}$ of
measurable sets with `HasVCDimLe 𝒞 d`, sample size $n \ge 1$, and $\varepsilon > 0$ satisfying
$n \varepsilon^2 \ge 5$,
$$P^{\otimes n}\!\left(\left\{S : \exists C \in \mathcal{C},\;
  P_{\mathbb{R}}(C) - P_n(C) > \varepsilon^2 + \varepsilon \sqrt{P_n(C)}\right\}\right)
  \le 2 \left(\sum_{k=0}^d \binom{2n}{k}\right) \exp\!\left(-\frac{n \varepsilon^2}{4}\right).$$ -/
theorem HasVCDimLe.measureReal_relative_vc_lower_gt_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {𝒞 : Set (Set α)} {d n : ℕ} (hn : 1 ≤ n)
    (hvc : HasVCDimLe 𝒞 d) (hcount : 𝒞.Countable) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C)
    {ε : ℝ} (hε : 0 < ε) (h5 : 5 ≤ (n : ℝ) * ε ^ 2) :
    (Measure.pi fun _ : Fin n ↦ P).real {S : Fin n → α | ∃ C ∈ 𝒞,
        ε ^ 2 + ε * √(empSetProb S C) < P.real C - empSetProb S C} ≤
      2 * (∑ k ∈ Finset.range (d + 1), ((2 * n).choose k : ℝ)) *
        Real.exp (-(n : ℝ) * ε ^ 2 / 4) := by
  refine relative_vc_symm_core P hn hvc hcount hmeas hε false
    (measurableSet_exists_mem hcount fun C hC ↦ measurableSet_lt
      (((measurable_empSetProb n (hmeas C hC)).sqrt.const_mul ε).const_add _)
      (measurable_const.sub (measurable_empSetProb n (hmeas C hC))))
    fun S ⟨C, hC, hC_ineq⟩ ↦ ?_
  exact ⟨C, hC, ((half_lt_prob_empSetProb_gt_sub_inv P hn (hmeas C hC)).trans_le (measureReal_mono
    fun S' hS' ↦ relative_lower_algebra hε h5 (empSetProb_nonneg S C) hC_ineq hS')).le⟩

/-- **Countable-class Upper Relative-VC Inequality**: for any countable family $\mathcal{C}$ of
measurable sets with `HasVCDimLe 𝒞 d`, sample size $n \ge 1$, and $\varepsilon > 0$ satisfying
$n \varepsilon^2 \ge 5$,
$$P^{\otimes n}\!\left(\left\{S : \exists C \in \mathcal{C},\;
  P_n(C) - P_{\mathbb{R}}(C) > \varepsilon^2 + \varepsilon \sqrt{P_{\mathbb{R}}(C)}\right\}\right)
  \le 2 \left(\sum_{k=0}^d \binom{2n}{k}\right) \exp\!\left(-\frac{n \varepsilon^2}{4}\right).$$ -/
theorem HasVCDimLe.measureReal_relative_vc_upper_gt_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {𝒞 : Set (Set α)} {d n : ℕ} (hn : 1 ≤ n)
    (hvc : HasVCDimLe 𝒞 d) (hcount : 𝒞.Countable) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C)
    {ε : ℝ} (hε : 0 < ε) (h5 : 5 ≤ (n : ℝ) * ε ^ 2) :
    (Measure.pi fun _ : Fin n ↦ P).real {S : Fin n → α | ∃ C ∈ 𝒞,
        ε ^ 2 + ε * √(P.real C) < empSetProb S C - P.real C} ≤
      2 * (∑ k ∈ Finset.range (d + 1), ((2 * n).choose k : ℝ)) *
        Real.exp (-(n : ℝ) * ε ^ 2 / 4) := by
  refine relative_vc_symm_core P hn hvc hcount hmeas hε true
    (measurableSet_exists_mem hcount fun C hC ↦ measurableSet_lt measurable_const
      ((measurable_empSetProb n (hmeas C hC)).sub_const _)) fun S ⟨C, hC, hC_ineq⟩ ↦ ?_
  exact ⟨C, hC, ((half_lt_prob_empSetProb_lt_add_inv P hn (hmeas C hC)).trans_le (measureReal_mono
    fun S' hS' ↦ relative_upper_algebra hε h5 measureReal_nonneg hC_ineq hS')).le⟩

/-- **Countable-class Two-Sided Relative-VC Inequality**: for any countable family $\mathcal{C}$ of
measurable sets with `HasVCDimLe 𝒞 d`, sample size $n \ge 1$, and $\varepsilon > 0$ satisfying
$n \varepsilon^2 \ge 5$, the union of the lower and upper relative-VC bad events has probability at
most $4 \left(\sum_{k=0}^d \binom{2n}{k}\right) \exp(-n \varepsilon^2 / 4)$. -/
theorem HasVCDimLe.measureReal_relative_vc_gt_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {𝒞 : Set (Set α)} {d n : ℕ} (hn : 1 ≤ n)
    (hvc : HasVCDimLe 𝒞 d) (hcount : 𝒞.Countable) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C)
    {ε : ℝ} (hε : 0 < ε) (h5 : 5 ≤ (n : ℝ) * ε ^ 2) :
    (Measure.pi fun _ : Fin n ↦ P).real {S : Fin n → α |
        (∃ C ∈ 𝒞, ε ^ 2 + ε * √(empSetProb S C) < P.real C - empSetProb S C) ∨
        (∃ C ∈ 𝒞, ε ^ 2 + ε * √(P.real C) < empSetProb S C - P.real C)} ≤
      4 * (∑ k ∈ Finset.range (d + 1), ((2 * n).choose k : ℝ)) *
        Real.exp (-(n : ℝ) * ε ^ 2 / 4) := by
  change (Measure.pi fun _ : Fin n ↦ P).real
      ({S | ∃ C ∈ 𝒞, ε ^ 2 + ε * √(empSetProb S C) < P.real C - empSetProb S C} ∪
        {S | ∃ C ∈ 𝒞, ε ^ 2 + ε * √(P.real C) < empSetProb S C - P.real C}) ≤ _
  refine (measureReal_union_le _ _).trans ?_
  linarith [hvc.measureReal_relative_vc_lower_gt_le P hn hcount hmeas hε h5,
    hvc.measureReal_relative_vc_upper_gt_le P hn hcount hmeas hε h5]

end RelativeVCBounds

/-! ### 4. Quadratic Threshold Conversions and Concentric Closed Balls -/

section ThresholdConversionsAndBalls

/-- **Quadratic lower-threshold conversion**: if the lower relative-VC deviation fails at `C`
and $P_{\mathbb{R}}(C) \ge p + \varepsilon^2 + \varepsilon \sqrt{p}$ (with $\varepsilon \ge 0$),
then $p \le \mathrm{empSetProb}\,S\,C$. -/
theorem le_empSetProb_of_not_relative_lower {α : Type*} [MeasurableSpace α]
    {P : Measure α} {n : ℕ} {S : Fin n → α} {C : Set α} {ε p : ℝ} (hε : 0 ≤ ε)
    (hnot : ¬ (ε ^ 2 + ε * √(empSetProb S C) < P.real C - empSetProb S C))
    (hp : p + ε ^ 2 + ε * √p ≤ P.real C) : p ≤ empSetProb S C := by
  by_contra! hlt
  have hmul := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlt.le) hε; exact hnot (by linarith)

/-- **Self-centered lower-threshold conversion**: if the lower relative-VC deviation fails at `C`
(with $\varepsilon \ge 0$), then
$P_{\mathbb{R}}(C) - \varepsilon^2 - \varepsilon \sqrt{P_{\mathbb{R}}(C)} \le
\mathrm{empSetProb}\,S\,C$. -/
theorem sub_le_empSetProb_of_not_relative_lower {α : Type*} [MeasurableSpace α]
    {P : Measure α} {n : ℕ} {S : Fin n → α} {C : Set α} {ε : ℝ} (hε : 0 ≤ ε)
    (hnot : ¬ (ε ^ 2 + ε * √(empSetProb S C) < P.real C - empSetProb S C)) :
    P.real C - ε ^ 2 - ε * √(P.real C) ≤ empSetProb S C := by
  have hle : P.real C - empSetProb S C ≤ ε ^ 2 + ε * √(empSetProb S C) := not_lt.mp hnot
  rcases le_or_gt (P.real C) (empSetProb S C) with h_ge | h_lt
  · linarith [show 0 ≤ ε ^ 2 + ε * √(P.real C) by positivity]
  · linarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h_lt.le) hε]

/-- **Quadratic upper-threshold conversion**: if the upper relative-VC deviation fails at `C`
and $P_{\mathbb{R}}(C) < p - \varepsilon^2 - \varepsilon \sqrt{p}$ (with $\varepsilon \ge 0$),
then $\mathrm{empSetProb}\,S\,C < p$. -/
theorem empSetProb_lt_of_not_relative_upper {α : Type*} [MeasurableSpace α]
    {P : Measure α} {n : ℕ} {S : Fin n → α} {C : Set α} {ε p : ℝ} (hε : 0 ≤ ε)
    (hnot : ¬ (ε ^ 2 + ε * √(P.real C) < empSetProb S C - P.real C))
    (hp : P.real C < p - ε ^ 2 - ε * √p) : empSetProb S C < p := by
  have hle : empSetProb S C - P.real C ≤ ε ^ 2 + ε * √(P.real C) := not_lt.mp hnot
  have hnn : 0 ≤ ε ^ 2 + ε * √p := by positivity
  linarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith : P.real C ≤ p)) hε]

/-- Family of all closed balls centered at `x` in a pseudo-metric space. -/
def concentricClosedBalls {α : Type*} [PseudoMetricSpace α] (x : α) : Set (Set α) :=
  Set.range (Metric.closedBall x)

/-- Definitional expansion of `concentricClosedBalls`. -/
lemma concentricClosedBalls_def {α : Type*} [PseudoMetricSpace α] (x : α) :
    concentricClosedBalls x = Set.range (Metric.closedBall x) := by rw [concentricClosedBalls]

/-- Membership characterization for `concentricClosedBalls`. -/
@[simp, grind =] theorem mem_concentricClosedBalls_iff {α : Type*} [PseudoMetricSpace α] {x : α}
    {C : Set α} : C ∈ concentricClosedBalls x ↔ ∃ r : ℝ, Metric.closedBall x r = C := by
  rw [concentricClosedBalls_def]; rfl

/-- Every closed ball `Metric.closedBall x r` belongs to `concentricClosedBalls x`. -/
theorem closedBall_mem_concentricClosedBalls {α : Type*} [PseudoMetricSpace α] (x : α) (r : ℝ) :
    Metric.closedBall x r ∈ concentricClosedBalls x := mem_concentricClosedBalls_iff.mpr ⟨r, rfl⟩

/-- Every concentric closed-ball family `concentricClosedBalls x` has VC dimension at most `1`. -/
theorem hasVCDimLe_concentricClosedBalls {α : Type*} [PseudoMetricSpace α] (x : α) :
    HasVCDimLe (concentricClosedBalls x) 1 := by
  classical
  intro S hS hshat
  obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp hS
  have hpair : ShattersSet (concentricClosedBalls x) ({a, b} : Set α) := by
    simpa [hSab] using hshat
  have hno : ∀ {u v : α}, u ≠ v → dist u x ≤ dist v x →
      ¬ ShattersSet (concentricClosedBalls x) ({u, v} : Set α) := by
    intro u v huv hle hsh
    obtain ⟨_, hmem, hr⟩ := hsh (show ({v} : Set α) ⊆ {u, v} by simp)
    obtain ⟨r, rfl⟩ := mem_concentricClosedBalls_iff.mp hmem
    have hv_in : v ∈ ({u, v} : Set α) ∩ Metric.closedBall x r := hr.symm ▸ Set.mem_singleton v
    have hu_in : u ∈ ({u, v} : Set α) ∩ Metric.closedBall x r :=
      ⟨by simp, hle.trans (Metric.mem_closedBall.mp hv_in.2)⟩
    rw [hr, Set.mem_singleton_iff] at hu_in; exact huv hu_in
  rcases le_total (dist a x) (dist b x) with hle | hle
  · exact hno hab hle hpair
  · rw [Set.pair_comm] at hpair; exact hno hab.symm hle hpair

/-- Countable subfamily of concentric closed balls centered at `x` with rational radii. -/
def rationalConcentricClosedBalls {α : Type*} [PseudoMetricSpace α] (x : α) : Set (Set α) :=
  Set.range fun q : ℚ ↦ Metric.closedBall x (q : ℝ)

/-- Definitional expansion of `rationalConcentricClosedBalls`. -/
lemma rationalConcentricClosedBalls_def {α : Type*} [PseudoMetricSpace α] (x : α) :
    rationalConcentricClosedBalls x = Set.range fun q : ℚ ↦ Metric.closedBall x (q : ℝ) := by
  rw [rationalConcentricClosedBalls]

/-- Membership characterization for `rationalConcentricClosedBalls`. -/
@[simp, grind =] theorem mem_rationalConcentricClosedBalls_iff {α : Type*} [PseudoMetricSpace α]
    {x : α} {C : Set α} :
    C ∈ rationalConcentricClosedBalls x ↔ ∃ q : ℚ, Metric.closedBall x (q : ℝ) = C := by
  rw [rationalConcentricClosedBalls_def]; rfl

/-- `rationalConcentricClosedBalls x` is contained in `concentricClosedBalls x`. -/
theorem rationalConcentricClosedBalls_subset {α : Type*} [PseudoMetricSpace α] (x : α) :
    rationalConcentricClosedBalls x ⊆ concentricClosedBalls x := by
  rintro C hC; obtain ⟨q, rfl⟩ := mem_rationalConcentricClosedBalls_iff.mp hC
  exact closedBall_mem_concentricClosedBalls x (q : ℝ)

/-- Every rational concentric closed-ball family has VC dimension at most `1`. -/
theorem hasVCDimLe_rationalConcentricClosedBalls {α : Type*} [PseudoMetricSpace α] (x : α) :
    HasVCDimLe (rationalConcentricClosedBalls x) 1 :=
  (hasVCDimLe_concentricClosedBalls x).mono_left (rationalConcentricClosedBalls_subset x)

/-- Countability of `rationalConcentricClosedBalls x`. -/
theorem countable_rationalConcentricClosedBalls {α : Type*} [PseudoMetricSpace α] (x : α) :
    (rationalConcentricClosedBalls x).Countable := by
  rw [rationalConcentricClosedBalls_def]; exact Set.countable_range _

private lemma measureReal_relative_sublevel_gt_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] (f : α → ℝ)
    (hf_meas : ∀ r : ℝ, MeasurableSet {y : α | f y ≤ r}) {n : ℕ} (hn : 1 ≤ n)
    (hvc : HasVCDimLe (Set.range fun q : ℚ ↦ {y : α | f y ≤ (q : ℝ)}) 1)
    {ε : ℝ} (hε : 0 < ε) (h5 : 5 ≤ (n : ℝ) * ε ^ 2) :
    (Measure.pi fun _ : Fin n ↦ P).real {S : Fin n → α |
        (∃ C ∈ Set.range (fun r : ℝ ↦ {y : α | f y ≤ r}),
          ε ^ 2 + ε * √(empSetProb S C) < P.real C - empSetProb S C) ∨
        (∃ C ∈ Set.range (fun r : ℝ ↦ {y : α | f y ≤ r}),
          ε ^ 2 + ε * √(P.real C) < empSetProb S C - P.real C)} ≤
      4 * (2 * (n : ℝ) + 1) * Real.exp (-(n : ℝ) * ε ^ 2 / 4) := by
  let B (r : ℝ) : Set α := {y : α | f y ≤ r}
  have hB_mono : ∀ {r₁ r₂ : ℝ}, r₁ ≤ r₂ → B r₁ ⊆ B r₂ := fun h _ hy ↦ le_trans hy h
  have hB_tend : ∀ r : ℝ,
      Tendsto (fun m : ℕ ↦ P.real (B (r + 1 / ((m : ℝ) + 1)))) atTop (𝓝 (P.real (B r))) := by
    intro r
    have hs_anti : Antitone fun m : ℕ ↦ B (r + 1 / ((m : ℝ) + 1)) :=
      fun m k hmk ↦ hB_mono (by gcongr)
    have hinter : ⋂ m : ℕ, B (r + 1 / ((m : ℝ) + 1)) = B r := by
      ext y; simp only [Set.mem_iInter, Set.mem_ofPred_eq, B]
      refine ⟨fun hy ↦ le_of_forall_pos_le_add fun η hη ↦ ?_, fun hy m ↦ ?_⟩
      · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη; exact (hy m).trans (by linarith)
      · linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
    exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp (hinter ▸
      MeasureTheory.tendsto_measure_iInter_atTop (fun m ↦ (hf_meas _).nullMeasurableSet) hs_anti
        ⟨0, measure_ne_top P _⟩)
  have heq : {S : Fin n → α |
        (∃ C ∈ Set.range B, ε ^ 2 + ε * √(empSetProb S C) < P.real C - empSetProb S C) ∨
        (∃ C ∈ Set.range B, ε ^ 2 + ε * √(P.real C) < empSetProb S C - P.real C)} =
      {S : Fin n → α |
        (∃ C ∈ Set.range (fun q : ℚ ↦ B (q : ℝ)),
          ε ^ 2 + ε * √(empSetProb S C) < P.real C - empSetProb S C) ∨
        (∃ C ∈ Set.range (fun q : ℚ ↦ B (q : ℝ)),
          ε ^ 2 + ε * √(P.real C) < empSetProb S C - P.real C)} := by
    refine Set.Subset.antisymm ?_ (fun S hS ↦ hS.elim
      (fun ⟨_, ⟨q, rfl⟩, h⟩ ↦ Or.inl ⟨B (q : ℝ), ⟨(q : ℝ), rfl⟩, h⟩)
      (fun ⟨_, ⟨q, rfl⟩, h⟩ ↦ Or.inr ⟨B (q : ℝ), ⟨(q : ℝ), rfl⟩, h⟩))
    intro S hS; rcases hS with ⟨_, ⟨r, rfl⟩, hlow⟩ | ⟨_, ⟨r, rfl⟩, hup⟩
    · left
      let gaps := (Finset.univ.image fun i : Fin n ↦ f (S i) - r).filter fun t ↦ 0 < t
      let δ : ℝ := if h : gaps.Nonempty then gaps.min' h else 1
      have hδ_pos : 0 < δ := by
        dsimp only [δ]; split_ifs with h
        · exact (Finset.mem_filter.mp (Finset.min'_mem gaps h)).2
        · exact zero_lt_one
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right r hδ_pos)
      have hemp_eq : empSetProb S (B (q : ℝ)) = empSetProb S (B r) := by
        classical
        rw [empSetProb_def, empSetProb_def]; congr 3; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, B]
        refine ⟨fun hle ↦ by_contra fun hgt ↦ ?_, fun hle ↦ hle.trans hq1.le⟩
        have hm : f (S i) - r ∈ gaps := Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, by linarith [lt_of_not_ge hgt]⟩
        have hmin : δ ≤ f (S i) - r := by
          simpa only [δ, show gaps.Nonempty from ⟨_, hm⟩, ↓reduceDIte] using
            Finset.min'_le gaps _ hm
        linarith
      exact ⟨B (q : ℝ), ⟨q, rfl⟩, by
        have hP_le := measureReal_mono (μ := P) (hB_mono hq1.le); rw [hemp_eq]; linarith⟩
    · right
      let φ : ℝ → ℝ := fun t ↦ t + ε ^ 2 + ε * √t
      have hφ_cont : Continuous φ :=
        (continuous_id.add continuous_const).add (continuous_const.mul continuous_sqrt)
      obtain ⟨m, hm⟩ := (((hφ_cont.continuousAt.tendsto).comp (hB_tend r)).eventually
        (gt_mem_nhds (by dsimp only [φ]; linarith : φ (P.real (B r)) < empSetProb S (B r)))).exists
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right r (by positivity :
        (0 : ℝ) < 1 / ((m : ℝ) + 1)))
      have hP_le := measureReal_mono (μ := P) (hB_mono hq2.le)
      have hmul := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hP_le) hε.le
      have hemp_le := empSetProb_mono S (hB_mono hq1.le)
      exact ⟨B (q : ℝ), ⟨q, rfl⟩, by dsimp only [φ, Function.comp_apply] at hm; linarith⟩
  rw [heq]
  have hbd := hvc.measureReal_relative_vc_gt_le P hn (Set.countable_range _)
    (by rintro _ ⟨q, rfl⟩; exact hf_meas (q : ℝ)) hε h5
  rwa [show (∑ k ∈ Finset.range (1 + 1), ((2 * n).choose k : ℝ)) = 2 * (n : ℝ) + 1 by
    simp [Finset.sum_range_succ]; ring] at hbd

/-- **Uncountable Concentric Closed-Ball Relative-VC Inequality**: in any pseudo-metric space
with Borel-measurable open sets (`[OpensMeasurableSpace α]`), for every center `x : α`,
probability measure `P`, $n \ge 1$, and $\varepsilon > 0$ with $n \varepsilon^2 \ge 5$,
$$P^{\otimes n}\!\left(\left\{S : \exists r \in \mathbb{R},\;
  \text{relative-VC deviation holds on } \overline{B}(x, r)\right\}\right)
  \le 4 (2n + 1) \exp\!\left(-\frac{n \varepsilon^2}{4}\right).$$ -/
theorem measureReal_relative_concentricClosedBalls_gt_le {α : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P]
    (x : α) {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (h5 : 5 ≤ (n : ℝ) * ε ^ 2) :
    (Measure.pi fun _ : Fin n ↦ P).real {S : Fin n → α |
        (∃ C ∈ concentricClosedBalls x,
          ε ^ 2 + ε * √(empSetProb S C) < P.real C - empSetProb S C) ∨
        (∃ C ∈ concentricClosedBalls x,
          ε ^ 2 + ε * √(P.real C) < empSetProb S C - P.real C)} ≤
      4 * (2 * (n : ℝ) + 1) * Real.exp (-(n : ℝ) * ε ^ 2 / 4) := by
  simpa [Metric.closedBall, concentricClosedBalls_def] using measureReal_relative_sublevel_gt_le
    P (fun y ↦ dist y x) (fun r ↦ by simpa [Metric.closedBall] using measurableSet_closedBall)
    hn (by simpa [Metric.closedBall, rationalConcentricClosedBalls_def] using
      hasVCDimLe_rationalConcentricClosedBalls x) hε h5

/-- **Uncountable Closed Left Half-Ray Relative-VC Inequality**: for every probability measure `P`
on $\mathbb{R}$, $n \ge 1$, and $\varepsilon > 0$ with $n \varepsilon^2 \ge 5$,
$$P^{\otimes n}\!\left(\left\{S : \exists C \in \mathcal{H},\;
  \text{relative-VC deviation holds on } C\right\}\right)
  \le 4 (2n + 1) \exp\!\left(-\frac{n \varepsilon^2}{4}\right).$$ -/
theorem measureReal_relative_closedLeftHalfRays_gt_le (P : Measure ℝ) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (h5 : 5 ≤ (n : ℝ) * ε ^ 2) :
    (Measure.pi fun _ : Fin n ↦ P).real {S : Fin n → ℝ |
        (∃ C ∈ closedLeftHalfRays,
          ε ^ 2 + ε * √(empSetProb S C) < P.real C - empSetProb S C) ∨
        (∃ C ∈ closedLeftHalfRays,
          ε ^ 2 + ε * √(P.real C) < empSetProb S C - P.real C)} ≤
      4 * (2 * (n : ℝ) + 1) * Real.exp (-(n : ℝ) * ε ^ 2 / 4) := by
  have hsub : (Set.range fun q : ℚ ↦ {y : ℝ | y ≤ (q : ℝ)}) ⊆ closedLeftHalfRays := by
    rintro _ ⟨q, rfl⟩; exact ⟨(q : ℝ), rfl⟩
  simpa [Set.Iic, closedLeftHalfRays_def] using
    measureReal_relative_sublevel_gt_le P (fun y : ℝ ↦ y) (fun _ ↦ measurableSet_Iic)
      hn (hasVCDimLe_closedLeftHalfRays_one.mono_left hsub) hε h5

end ThresholdConversionsAndBalls

/-! ### 5. Nontrivial Separation and Numerical Relative-VC Witness -/

section Witnesses

/-- `[Nontrivial]` non-vacuity and concrete numerical witness for relative VC concentration on
`([0, 1], volume.restrict [0, 1])` for `closedLeftHalfRays` (`d = 1`):
1. `closedLeftHalfRays` has exact VC dimension $1$ and satisfies the uniform relative-VC tail bound
   $4 (2n + 1) e^{-n \varepsilon^2 / 4}$ for all $n \ge 1$ and $\varepsilon > 0$ with
   $n \varepsilon^2 \ge 5$;
2. At $n = 176$ and $\varepsilon = 1/2$, the bad event has strictly positive probability
   (witnessed on $C_0 = (-\infty, 1/2]$ when all samples fall in $[3/4, 1]$), while the explicit
   relative-VC upper bound is strictly less than $1$. -/
theorem exists_nontrivial_relative_vc_witness :
    Nontrivial ℝ ∧
      let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
      IsProbabilityMeasure P ∧
      (¬ HasVCDimLe closedLeftHalfRays 0 ∧ HasVCDimLe closedLeftHalfRays 1) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ {ε : ℝ}, 0 < ε → 5 ≤ (n : ℝ) * ε ^ 2 →
        (Measure.pi fun _ : Fin n ↦ P).real {S : Fin n → ℝ |
            (∃ C ∈ closedLeftHalfRays,
              ε ^ 2 + ε * √(empSetProb S C) < P.real C - empSetProb S C) ∨
            (∃ C ∈ closedLeftHalfRays,
              ε ^ 2 + ε * √(P.real C) < empSetProb S C - P.real C)} ≤
          4 * (2 * (n : ℝ) + 1) * Real.exp (-(n : ℝ) * ε ^ 2 / 4)) ∧
      (let ε : ℝ := 1 / 2
      let bad : Set (Fin 176 → ℝ) := {S : Fin 176 → ℝ |
        (∃ C ∈ closedLeftHalfRays,
          ε ^ 2 + ε * √(empSetProb S C) < P.real C - empSetProb S C) ∨
        (∃ C ∈ closedLeftHalfRays,
          ε ^ 2 + ε * √(P.real C) < empSetProb S C - P.real C)}
      0 < (Measure.pi fun _ : Fin 176 ↦ P).real bad ∧
        (Measure.pi fun _ : Fin 176 ↦ P).real bad ≤
          4 * (2 * (176 : ℝ) + 1) * Real.exp (-(176 : ℝ) * ε ^ 2 / 4) ∧
        4 * (2 * (176 : ℝ) + 1) * Real.exp (-(176 : ℝ) * ε ^ 2 / 4) < 1) := by
  have hP : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩
  refine ⟨inferInstance, hP,
    ⟨not_hasVCDimLe_closedLeftHalfRays_zero, hasVCDimLe_closedLeftHalfRays_one⟩,
    fun n hn ε hε h5 ↦ measureReal_relative_closedLeftHalfRays_gt_le _ hn hε h5, ?_⟩
  let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let ε : ℝ := 1 / 2
  let bad : Set (Fin 176 → ℝ) := {S : Fin 176 → ℝ |
    (∃ C ∈ closedLeftHalfRays,
      ε ^ 2 + ε * √(empSetProb S C) < P.real C - empSetProb S C) ∨
    (∃ C ∈ closedLeftHalfRays,
      ε ^ 2 + ε * √(P.real C) < empSetProb S C - P.real C)}
  have hbad_le := measureReal_relative_closedLeftHalfRays_gt_le P (n := 176) (by omega)
    (ε := ε) (by norm_num) (by norm_num [ε])
  have hnum_lt : 4 * (2 * (176 : ℝ) + 1) * Real.exp (-(176 : ℝ) * ε ^ 2 / 4) < 1 := by
    have hexp_gt : (2 : ℝ) ^ (11 : ℕ) < Real.exp ((11 : ℕ) : ℝ) :=
      (pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) zero_le_two
        (by norm_num)).trans_eq (by rw [← exp_natCast_mul, mul_one])
    have hinv_lt := inv_strictAnti₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (11 : ℕ)) hexp_gt
    rw [show -(176 : ℝ) * ε ^ 2 / 4 = -((11 : ℕ) : ℝ) by norm_num [ε], Real.exp_neg]; nlinarith
  have hbox_sub : Set.pi Set.univ (fun _ : Fin 176 ↦ Set.Icc (3 / 4 : ℝ) 1) ⊆ bad := by
    intro S hS; left; refine ⟨Set.Iic (1 / 2 : ℝ), ⟨1 / 2, rfl⟩, ?_⟩
    have hemp0 : empSetProb S (Set.Iic (1 / 2 : ℝ)) = 0 := by
      rw [empSetProb_eq_sum_indicator, Finset.sum_eq_zero (fun i _ ↦ Set.indicator_of_notMem
        (by have hi := hS i (Set.mem_univ i); simp only [Set.mem_Iic]; linarith [hi.1]) _),
        zero_div]
    have hP_half : P.real (Set.Iic (1 / 2 : ℝ)) = 1 / 2 := by
      rw [measureReal_def, Measure.restrict_apply measurableSet_Iic, show Set.Iic (1 / 2 : ℝ) ∩
          Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (1 / 2) from by
        ext x; exact ⟨fun hx ↦ ⟨hx.2.1, hx.1⟩, fun hx ↦ ⟨hx.2, hx.1, hx.2.trans (by norm_num)⟩⟩,
        Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; norm_num
    rw [hemp0, hP_half, Real.sqrt_zero, mul_zero, add_zero, sub_zero]; norm_num [ε]
  have hbox_pos : 0 < (Measure.pi fun _ : Fin 176 ↦ P).real
      (Set.pi Set.univ (fun _ : Fin 176 ↦ Set.Icc (3 / 4 : ℝ) 1)) := by
    have hP_box : P (Set.Icc (3 / 4 : ℝ) 1) = ENNReal.ofReal (1 / 4 : ℝ) := by
      rw [Measure.restrict_apply measurableSet_Icc,
        Set.inter_eq_left.mpr (Set.Icc_subset_Icc_left (by norm_num)), Real.volume_Icc]; norm_num
    rw [measureReal_def, Measure.pi_pi (fun _ : Fin 176 ↦ P) _, hP_box, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by norm_num),
      ENNReal.toReal_ofReal (by positivity)]; positivity
  exact ⟨hbox_pos.trans_le (measureReal_mono hbox_sub), hbad_le, hnum_lt⟩

end Witnesses

end ProbabilityTheory
