module

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import TauCeti.Probability.Distributions.PoissonBinomial.Basic

import Mathlib.Tactic.FinCases
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Maximal Bernoulli Coupling and Poisson–Binomial Total-Variation Bounds

Coordinatewise maximal coupling of independent Bernoulli trials (`maxBernoulliWeight`,
`maxBernoulliCouplingPMF`, `prodBernoulliCouplingWeight`, `prodBernoulliCouplingPMF`), finite
Poisson–Binomial probability mass vectors and PMFs (`poissonBinomialVec`, `poissonBinomialPMF`),
permutation-optimized total-variation coupling bounds (`tvDistVec_poissonBinomialVec_le`), and
canonical bridges to `TauCeti.Probability.poissonBinomialMeasure`
(`poissonBinomialMeasure_real_singleton_eq_poissonBinomialVec`,
`map_val_toMeasure_poissonBinomialPMF`, `probTvDist_poissonBinomialMeasure_eq_tvDistVec`,
`probTvDist_poissonBinomialMeasure_le`).

## Main declarations

- `ProbabilityTheory.maxBernoulliWeight`, `ProbabilityTheory.maxBernoulliCouplingPMF`,
  `ProbabilityTheory.prodBernoulliCouplingWeight`, `ProbabilityTheory.prodBernoulliCouplingPMF`.
- `ProbabilityTheory.poissonBinomialVec`, `ProbabilityTheory.poissonBinomialPMF`,
  `ProbabilityTheory.poissonBinomialVec_perm`, `ProbabilityTheory.tvDistVec_poissonBinomialVec_le`.
- `ProbabilityTheory.poissonBinomialMeasure_real_singleton_eq_poissonBinomialVec`,
  `ProbabilityTheory.map_val_toMeasure_poissonBinomialPMF`,
  `ProbabilityTheory.probTvDist_poissonBinomialMeasure_eq_tvDistVec`,
  `ProbabilityTheory.probTvDist_poissonBinomialMeasure_le`.

## References

* Chinonso Onah, Stuart Hadfield, Kristel Michielsen, *Separating Geometry From Interference in
  Constrained Quantum Optimization*, arXiv:2607.13630 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal NNReal unitInterval
open Finset MeasureTheory

namespace ProbabilityTheory

section MaxBernoulliCoupling

/-- Maximal Bernoulli coupling weight on `Bool × Bool` with marginal `true`-probabilities
`p` and `q`. -/
def maxBernoulliWeight (p q : ℝ) : Bool → Bool → ℝ
  | true, true => min p q
  | false, false => min (1 - p) (1 - q)
  | true, false => max (p - q) 0
  | false, true => max (q - p) 0

/-- Unfolding formula for `ProbabilityTheory.maxBernoulliWeight`. -/
lemma maxBernoulliWeight_def (p q : ℝ) (u v : Bool) :
    maxBernoulliWeight p q u v =
      match u, v with
      | true, true => min p q
      | false, false => min (1 - p) (1 - q)
      | true, false => max (p - q) 0
      | false, true => max (q - p) 0 := by rfl

/-- Evaluation of `maxBernoulliWeight` at `(true, true)`. -/
@[simp, grind =]
lemma maxBernoulliWeight_true_true (p q : ℝ) : maxBernoulliWeight p q true true = min p q := by rfl

/-- Evaluation of `maxBernoulliWeight` at `(false, false)`. -/
@[simp, grind =]
lemma maxBernoulliWeight_false_false (p q : ℝ) :
    maxBernoulliWeight p q false false = min (1 - p) (1 - q) := by rfl

/-- Evaluation of `maxBernoulliWeight` at `(true, false)`. -/
@[simp, grind =]
lemma maxBernoulliWeight_true_false (p q : ℝ) :
    maxBernoulliWeight p q true false = max (p - q) 0 := by rfl

/-- Evaluation of `maxBernoulliWeight` at `(false, true)`. -/
@[simp, grind =]
lemma maxBernoulliWeight_false_true (p q : ℝ) :
    maxBernoulliWeight p q false true = max (q - p) 0 := by rfl

/-- For `p, q ∈ [0, 1]`, every weight `maxBernoulliWeight p q u v` is nonnegative. -/
lemma maxBernoulliWeight_nonneg {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (u v : Bool) : 0 ≤ maxBernoulliWeight p q u v := by
  rcases hp with ⟨hp0, hp1⟩
  rcases hq with ⟨hq0, hq1⟩
  cases u <;> cases v <;> simp [le_min, hp0, hq0, sub_nonneg, hp1, hq1]

/-- First marginal of `maxBernoulliWeight p q`: summing over `v : Bool` yields `p` on `true` and
`1 - p` on `false`. -/
lemma sum_maxBernoulliWeight_fst (p q : ℝ) (u : Bool) :
    ∑ v : Bool, maxBernoulliWeight p q u v = if u then p else 1 - p := by
  cases u
  · simp only [Fintype.sum_bool, maxBernoulliWeight_false_true, maxBernoulliWeight_false_false,
      Bool.false_eq_true, ↓reduceIte]
    rcases le_total p q with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right (sub_le_sub_left h 1)]
      ring
    · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left (sub_le_sub_left h 1)]
      ring
  · simp only [Fintype.sum_bool, maxBernoulliWeight_true_true, maxBernoulliWeight_true_false,
      ↓reduceIte]
    rcases le_total p q with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
      ring

/-- Second marginal of `maxBernoulliWeight p q`: summing over `u : Bool` yields `q` on `true` and
`1 - q` on `false`. -/
lemma sum_maxBernoulliWeight_snd (p q : ℝ) (v : Bool) :
    ∑ u : Bool, maxBernoulliWeight p q u v = if v then q else 1 - q := by
  cases v
  · simp only [Fintype.sum_bool, maxBernoulliWeight_true_false, maxBernoulliWeight_false_false,
      Bool.false_eq_true, ↓reduceIte]
    rcases le_total p q with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), min_eq_right (sub_le_sub_left h 1)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h), min_eq_left (sub_le_sub_left h 1)]
      ring
  · simp only [Fintype.sum_bool, maxBernoulliWeight_true_true, maxBernoulliWeight_false_true,
      ↓reduceIte]
    rcases le_total p q with h | h
    · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h)]
      ring

/-- Total mass of `maxBernoulliWeight p q` over `Bool × Bool` equals `1`. -/
lemma sum_maxBernoulliWeight_eq_one (p q : ℝ) :
    ∑ uv : Bool × Bool, maxBernoulliWeight p q uv.1 uv.2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [sum_maxBernoulliWeight_fst]
  simp

/-- Disagreement mass of the maximal Bernoulli coupling equals `|p - q|`. -/
lemma sum_maxBernoulliWeight_ne (p q : ℝ) :
    ∑ uv : Bool × Bool,
      (if uv.1 ≠ uv.2 then maxBernoulliWeight p q uv.1 uv.2 else 0) = |p - q| := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte,
    Bool.true_eq_false, Bool.false_eq_true, maxBernoulliWeight_true_false,
    maxBernoulliWeight_false_true, add_zero, zero_add]
  rcases le_total p q with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
      abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
      abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- The maximal Bernoulli coupling weight function on `Bool × Bool` is a probability
distribution whenever `p, q ∈ [0, 1]`. -/
lemma isProbDist_maxBernoulliWeight {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    IsProbDist (fun uv : Bool × Bool ↦ maxBernoulliWeight p q uv.1 uv.2) :=
  isProbDist_iff.mpr ⟨fun uv ↦ maxBernoulliWeight_nonneg hp hq uv.1 uv.2,
    sum_maxBernoulliWeight_eq_one p q⟩

/-- Maximal coupling of two Bernoulli distributions with parameters `p, q ∈ [0, 1]` as a
probability mass function on `Bool × Bool`. -/
noncomputable def maxBernoulliCouplingPMF (p q : ℝ) (hp : p ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Icc 0 1) : PMF (Bool × Bool) :=
  (isProbDist_maxBernoulliWeight hp hq).toPMF

/-- Unfolding formula for `ProbabilityTheory.maxBernoulliCouplingPMF`. -/
lemma maxBernoulliCouplingPMF_def (p q : ℝ) (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    maxBernoulliCouplingPMF p q hp hq = (isProbDist_maxBernoulliWeight hp hq).toPMF := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.maxBernoulliCouplingPMF`. -/
@[simp, grind =]
lemma maxBernoulliCouplingPMF_apply (p q : ℝ) (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (uv : Bool × Bool) :
    maxBernoulliCouplingPMF p q hp hq uv =
      ENNReal.ofReal (maxBernoulliWeight p q uv.1 uv.2) := by
  rfl

/-- Real-valued point mass of `ProbabilityTheory.maxBernoulliCouplingPMF`. -/
lemma toReal_maxBernoulliCouplingPMF_apply (p q : ℝ) (hp : p ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Icc 0 1) (uv : Bool × Bool) :
    (maxBernoulliCouplingPMF p q hp hq uv).toReal = maxBernoulliWeight p q uv.1 uv.2 :=
  (isProbDist_maxBernoulliWeight hp hq).toReal_toPMF_apply uv

end MaxBernoulliCoupling

/-! ### 2. Coordinatewise Product Bernoulli Coupling -/

section ProdBernoulliCoupling

/-- Coordinatewise independent product of maximal Bernoulli coupling weights on
`(Fin m → Bool) × (Fin m → Bool)`. -/
def prodBernoulliCouplingWeight {m : ℕ} (p q : Fin m → ℝ) (u v : Fin m → Bool) : ℝ :=
  ∏ b : Fin m, maxBernoulliWeight (p b) (q b) (u b) (v b)

/-- Unfolding formula for `ProbabilityTheory.prodBernoulliCouplingWeight`. -/
lemma prodBernoulliCouplingWeight_def {m : ℕ} (p q : Fin m → ℝ) (u v : Fin m → Bool) :
    prodBernoulliCouplingWeight p q u v =
      ∏ b : Fin m, maxBernoulliWeight (p b) (q b) (u b) (v b) := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.prodBernoulliCouplingWeight`. -/
@[simp, grind =]
lemma prodBernoulliCouplingWeight_apply {m : ℕ} (p q : Fin m → ℝ) (u v : Fin m → Bool) :
    prodBernoulliCouplingWeight p q u v =
      ∏ b : Fin m, maxBernoulliWeight (p b) (q b) (u b) (v b) := by
  rfl

/-- Nonnegativity of `prodBernoulliCouplingWeight` when all parameters lie in `[0, 1]`. -/
lemma prodBernoulliCouplingWeight_nonneg {m : ℕ} {p q : Fin m → ℝ}
    (hp : ∀ b, p b ∈ Set.Icc 0 1) (hq : ∀ b, q b ∈ Set.Icc 0 1) (u v : Fin m → Bool) :
    0 ≤ prodBernoulliCouplingWeight p q u v :=
  Finset.prod_nonneg fun b _ ↦ maxBernoulliWeight_nonneg (hp b) (hq b) (u b) (v b)

/-- First marginal of `prodBernoulliCouplingWeight p q`. -/
lemma sum_prodBernoulliCouplingWeight_fst {m : ℕ} (p q : Fin m → ℝ) (u : Fin m → Bool) :
    ∑ v : Fin m → Bool, prodBernoulliCouplingWeight p q u v =
      ∏ b : Fin m, (if u b then p b else 1 - p b) := by
  simp only [prodBernoulliCouplingWeight_apply]
  rw [(Fintype.prod_sum fun b vb ↦ maxBernoulliWeight (p b) (q b) (u b) vb).symm]
  exact Finset.prod_congr rfl fun b _ ↦ sum_maxBernoulliWeight_fst (p b) (q b) (u b)

/-- Second marginal of `prodBernoulliCouplingWeight p q`. -/
lemma sum_prodBernoulliCouplingWeight_snd {m : ℕ} (p q : Fin m → ℝ) (v : Fin m → Bool) :
    ∑ u : Fin m → Bool, prodBernoulliCouplingWeight p q u v =
      ∏ b : Fin m, (if v b then q b else 1 - q b) := by
  simp only [prodBernoulliCouplingWeight_apply]
  rw [(Fintype.prod_sum fun b ub ↦ maxBernoulliWeight (p b) (q b) ub (v b)).symm]
  exact Finset.prod_congr rfl fun b _ ↦ sum_maxBernoulliWeight_snd (p b) (q b) (v b)

/-- Total mass of `prodBernoulliCouplingWeight p q` equals `1`. -/
lemma sum_prodBernoulliCouplingWeight_eq_one {m : ℕ} (p q : Fin m → ℝ) :
    ∑ uv : (Fin m → Bool) × (Fin m → Bool), prodBernoulliCouplingWeight p q uv.1 uv.2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [sum_prodBernoulliCouplingWeight_fst]
  rw [(Fintype.prod_sum fun b ub ↦ if ub = true then p b else 1 - p b).symm]
  simp

/-- The product maximal Bernoulli coupling weight function is a probability distribution when
all coordinates of `p` and `q` lie in `[0, 1]`. -/
lemma isProbDist_prodBernoulliCouplingWeight {m : ℕ} {p q : Fin m → ℝ}
    (hp : ∀ b, p b ∈ Set.Icc 0 1) (hq : ∀ b, q b ∈ Set.Icc 0 1) :
    IsProbDist (fun uv : (Fin m → Bool) × (Fin m → Bool) ↦
      prodBernoulliCouplingWeight p q uv.1 uv.2) :=
  isProbDist_iff.mpr ⟨fun uv ↦ prodBernoulliCouplingWeight_nonneg hp hq uv.1 uv.2,
    sum_prodBernoulliCouplingWeight_eq_one p q⟩

/-- Product of coordinatewise maximal Bernoulli couplings on `(Fin m → Bool) × (Fin m → Bool)`
for parameter vectors `p, q : Fin m → ℝ` in `[0, 1]`. -/
noncomputable def prodBernoulliCouplingPMF {m : ℕ} (p q : Fin m → ℝ)
    (hp : ∀ b, p b ∈ Set.Icc 0 1) (hq : ∀ b, q b ∈ Set.Icc 0 1) :
    PMF ((Fin m → Bool) × (Fin m → Bool)) :=
  (isProbDist_prodBernoulliCouplingWeight hp hq).toPMF

/-- Unfolding formula for `ProbabilityTheory.prodBernoulliCouplingPMF`. -/
lemma prodBernoulliCouplingPMF_def {m : ℕ} (p q : Fin m → ℝ)
    (hp : ∀ b, p b ∈ Set.Icc 0 1) (hq : ∀ b, q b ∈ Set.Icc 0 1) :
    prodBernoulliCouplingPMF p q hp hq =
      (isProbDist_prodBernoulliCouplingWeight hp hq).toPMF := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.prodBernoulliCouplingPMF`. -/
@[simp, grind =]
lemma prodBernoulliCouplingPMF_apply {m : ℕ} (p q : Fin m → ℝ)
    (hp : ∀ b, p b ∈ Set.Icc 0 1) (hq : ∀ b, q b ∈ Set.Icc 0 1)
    (uv : (Fin m → Bool) × (Fin m → Bool)) :
    prodBernoulliCouplingPMF p q hp hq uv =
      ENNReal.ofReal (prodBernoulliCouplingWeight p q uv.1 uv.2) := by
  rfl

/-- Real-valued point mass of `ProbabilityTheory.prodBernoulliCouplingPMF`. -/
lemma toReal_prodBernoulliCouplingPMF_apply {m : ℕ} (p q : Fin m → ℝ)
    (hp : ∀ b, p b ∈ Set.Icc 0 1) (hq : ∀ b, q b ∈ Set.Icc 0 1)
    (uv : (Fin m → Bool) × (Fin m → Bool)) :
    (prodBernoulliCouplingPMF p q hp hq uv).toReal =
      prodBernoulliCouplingWeight p q uv.1 uv.2 :=
  (isProbDist_prodBernoulliCouplingWeight hp hq).toReal_toPMF_apply uv

end ProdBernoulliCoupling

/-! ### 3. Poisson–Binomial Distribution and Total-Variation Coupling Bound -/

section PoissonBinomial

/-- Probability mass vector of the Poisson–Binomial distribution with success probabilities
`p : Fin m → ℝ` at count `r : Fin (m + 1)`. -/
def poissonBinomialVec {m : ℕ} (p : Fin m → ℝ) (r : Fin (m + 1)) : ℝ :=
  ∑ u : Fin m → Bool,
    if (Finset.univ.filter fun b ↦ u b = true).card = r.val then
      ∏ b, (if u b then p b else 1 - p b)
    else 0

/-- Unfolding formula for `ProbabilityTheory.poissonBinomialVec`. -/
lemma poissonBinomialVec_def {m : ℕ} (p : Fin m → ℝ) :
    poissonBinomialVec p = fun r : Fin (m + 1) ↦
      ∑ u : Fin m → Bool,
        if (Finset.univ.filter fun b ↦ u b = true).card = r.val then
          ∏ b, (if u b then p b else 1 - p b)
        else 0 := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.poissonBinomialVec`. -/
lemma poissonBinomialVec_apply {m : ℕ} (p : Fin m → ℝ) (r : Fin (m + 1)) :
    poissonBinomialVec p r =
      ∑ u : Fin m → Bool,
        if (Finset.univ.filter fun b ↦ u b = true).card = r.val then
          ∏ b, (if u b then p b else 1 - p b)
        else 0 := by
  rfl

/-- Nonnegativity of `poissonBinomialVec` when all success probabilities lie in `[0, 1]`. -/
lemma poissonBinomialVec_nonneg {m : ℕ} {p : Fin m → ℝ} (hp : ∀ b, p b ∈ Set.Icc 0 1)
    (r : Fin (m + 1)) : 0 ≤ poissonBinomialVec p r := by
  refine Finset.sum_nonneg fun u _ ↦ ?_
  split_ifs
  · refine Finset.prod_nonneg fun b _ ↦ ?_
    rcases hp b with ⟨hp0, hp1⟩
    cases u b <;> simp [hp0, sub_nonneg, hp1]
  · exact le_rfl

/-- Total mass of `poissonBinomialVec p` over `Fin (m + 1)` equals `1`. -/
@[simp]
lemma sum_poissonBinomialVec_eq_one {m : ℕ} (p : Fin m → ℝ) :
    ∑ r : Fin (m + 1), poissonBinomialVec p r = 1 := by
  simp only [poissonBinomialVec_apply]
  rw [Finset.sum_comm]
  have hinner : ∀ u : Fin m → Bool,
      (∑ r : Fin (m + 1),
        if (Finset.univ.filter fun b ↦ u b = true).card = r.val then
          ∏ b, (if u b then p b else 1 - p b)
        else 0) =
      ∏ b, (if u b then p b else 1 - p b) := by
    intro u
    have hlt : (Finset.univ.filter fun b ↦ u b = true).card < m + 1 :=
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin m))
    let r₀ : Fin (m + 1) := ⟨(Finset.univ.filter fun b ↦ u b = true).card, hlt⟩
    rw [Finset.sum_eq_single r₀]
    · simp [r₀]
    · intro r _ hr
      have hne : (Finset.univ.filter fun b ↦ u b = true).card ≠ r.val :=
        fun h ↦ hr (Fin.ext h.symm)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ r₀) hmem
  simp_rw [hinner]
  rw [(Fintype.prod_sum fun b ub ↦ if ub = true then p b else 1 - p b).symm]
  simp

/-- For `p : Fin m → ℝ` with coordinates in `[0, 1]`, `poissonBinomialVec p` is a probability
distribution on `Fin (m + 1)`. -/
lemma isProbDist_poissonBinomialVec {m : ℕ} {p : Fin m → ℝ} (hp : ∀ b, p b ∈ Set.Icc 0 1) :
    IsProbDist (poissonBinomialVec p) :=
  isProbDist_iff.mpr ⟨poissonBinomialVec_nonneg hp, sum_poissonBinomialVec_eq_one p⟩

/-- The Poisson–Binomial probability mass function on `Fin (m + 1)` for success probabilities
`p : Fin m → ℝ` in `[0, 1]`. -/
noncomputable def poissonBinomialPMF {m : ℕ} (p : Fin m → ℝ) (hp : ∀ b, p b ∈ Set.Icc 0 1) :
    PMF (Fin (m + 1)) :=
  (isProbDist_poissonBinomialVec hp).toPMF

/-- Unfolding formula for `ProbabilityTheory.poissonBinomialPMF`. -/
lemma poissonBinomialPMF_def {m : ℕ} (p : Fin m → ℝ) (hp : ∀ b, p b ∈ Set.Icc 0 1) :
    poissonBinomialPMF p hp = (isProbDist_poissonBinomialVec hp).toPMF := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.poissonBinomialPMF`. -/
@[simp, grind =]
lemma poissonBinomialPMF_apply {m : ℕ} (p : Fin m → ℝ) (hp : ∀ b, p b ∈ Set.Icc 0 1)
    (r : Fin (m + 1)) :
    poissonBinomialPMF p hp r = ENNReal.ofReal (poissonBinomialVec p r) := by
  rfl

/-- Real-valued point mass of `ProbabilityTheory.poissonBinomialPMF`. -/
lemma toReal_poissonBinomialPMF_apply {m : ℕ} (p : Fin m → ℝ) (hp : ∀ b, p b ∈ Set.Icc 0 1)
    (r : Fin (m + 1)) :
    (poissonBinomialPMF p hp r).toReal = poissonBinomialVec p r :=
  (isProbDist_poissonBinomialVec hp).toReal_toPMF_apply r

/-- Permutation invariance of the Poisson–Binomial distribution: permuting the Bernoulli
success probabilities leaves `poissonBinomialVec` unchanged. -/
@[simp]
theorem poissonBinomialVec_perm {m : ℕ} (p : Fin m → ℝ) (e : Equiv.Perm (Fin m)) :
    poissonBinomialVec (p ∘ e) = poissonBinomialVec p := by
  ext r
  simp only [poissonBinomialVec_apply]
  let equivU : (Fin m → Bool) ≃ (Fin m → Bool) :=
    { toFun := fun v ↦ v ∘ e
      invFun := fun u ↦ u ∘ e.symm
      left_inv := fun v ↦ by ext b; simp
      right_inv := fun u ↦ by ext b; simp }
  refine (Equiv.sum_comp equivU _).symm.trans (Finset.sum_congr rfl fun v _ ↦ ?_)
  have hcard : (Finset.univ.filter fun b ↦ equivU v b = true).card =
      (Finset.univ.filter fun b ↦ v b = true).card := by
    simp only [Finset.card_filter]
    exact Equiv.sum_comp (e : Fin m ≃ Fin m) (fun b ↦ if v b = true then 1 else 0)
  have hprod : (∏ b : Fin m, if equivU v b then (p ∘ e) b else 1 - (p ∘ e) b) =
      ∏ b : Fin m, if v b then p b else 1 - p b :=
    Equiv.prod_comp (e : Fin m ≃ Fin m) (fun b ↦ if v b then p b else 1 - p b)
  rw [hcard, hprod]

private def finCount {m : ℕ} (u : Fin m → Bool) : Fin (m + 1) :=
  ⟨(Finset.univ.filter fun b ↦ u b = true).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin m))⟩

private lemma finCount_eq_iff {m : ℕ} (u : Fin m → Bool) (r : Fin (m + 1)) :
    (Finset.univ.filter fun b ↦ u b = true).card = r.val ↔ finCount u = r := by
  rw [Fin.ext_iff]
  rfl

/-- Event-probability discrepancy between two Poisson–Binomial vectors is bounded by the
disagreement probability of `prodBernoulliCouplingPMF`. -/
theorem abs_sum_sub_poissonBinomialVec_le {m : ℕ} {p q : Fin m → ℝ}
    (hp : ∀ b, p b ∈ Set.Icc 0 1) (hq : ∀ b, q b ∈ Set.Icc 0 1) (A : Finset (Fin (m + 1))) :
    |∑ r ∈ A, (poissonBinomialVec p r - poissonBinomialVec q r)| ≤
      ∑ uv : (Fin m → Bool) × (Fin m → Bool),
        if uv.1 ≠ uv.2 then (prodBernoulliCouplingPMF p q hp hq uv).toReal else 0 := by
  have hsum_ite (u : Fin m → Bool) (c : ℝ) :
      (∑ r ∈ A, if finCount u = r then c else 0) = if finCount u ∈ A then c else 0 := by
    split_ifs with hu
    · rw [Finset.sum_eq_single (finCount u)]
      · simp
      · intro r _ hr; simp [hr.symm]
      · intro hmem; exact absurd hu hmem
    · exact Finset.sum_eq_zero fun r hr ↦ by
        have hne : finCount u ≠ r := fun h ↦ hu (h ▸ hr)
        simp [hne]
  have hsum_p : ∑ r ∈ A, poissonBinomialVec p r =
      ∑ u : Fin m → Bool, ∑ v : Fin m → Bool,
        if finCount u ∈ A then (prodBernoulliCouplingPMF p q hp hq (u, v)).toReal else 0 := by
    simp only [poissonBinomialVec_apply, finCount_eq_iff]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hsum_ite, ← sum_prodBernoulliCouplingWeight_fst p q u]
    simp_rw [toReal_prodBernoulliCouplingPMF_apply]
    split_ifs <;> simp
  have hsum_q : ∑ r ∈ A, poissonBinomialVec q r =
      ∑ u : Fin m → Bool, ∑ v : Fin m → Bool,
        if finCount v ∈ A then (prodBernoulliCouplingPMF p q hp hq (u, v)).toReal else 0 := by
    simp only [poissonBinomialVec_apply, finCount_eq_iff]
    rw [Finset.sum_comm]
    have h1 : (∑ v : Fin m → Bool, ∑ r ∈ A,
        if finCount v = r then ∏ b, (if v b then q b else 1 - q b) else 0) =
        ∑ v : Fin m → Bool, ∑ u : Fin m → Bool,
          if finCount v ∈ A then (prodBernoulliCouplingPMF p q hp hq (u, v)).toReal else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hsum_ite, ← sum_prodBernoulliCouplingWeight_snd p q v]
      simp_rw [toReal_prodBernoulliCouplingPMF_apply]
      split_ifs <;> simp
    rw [h1, Finset.sum_comm]
  rw [Finset.sum_sub_distrib, hsum_p, hsum_q, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun u _ ↦ (abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun v _ ↦ ?_
  by_cases huv : u = v
  · subst huv; simp
  · have hw : 0 ≤ (prodBernoulliCouplingPMF p q hp hq (u, v)).toReal := ENNReal.toReal_nonneg
    rw [ite_eq_left_iff.mpr fun h ↦ absurd huv h]
    split_ifs <;> simp

/-- Union bound for the disagreement probability of `prodBernoulliCouplingPMF`:
`P(U ≠ V) ≤ ∑ b, |p b - q b|`. -/
theorem sum_prodBernoulliCouplingPMF_ne_le {m : ℕ} {p q : Fin m → ℝ}
    (hp : ∀ b, p b ∈ Set.Icc 0 1) (hq : ∀ b, q b ∈ Set.Icc 0 1) :
    (∑ uv : (Fin m → Bool) × (Fin m → Bool),
      if uv.1 ≠ uv.2 then (prodBernoulliCouplingPMF p q hp hq uv).toReal else 0) ≤
      ∑ b : Fin m, |p b - q b| := by
  simp_rw [toReal_prodBernoulliCouplingPMF_apply]
  have hpoint : ∀ uv : (Fin m → Bool) × (Fin m → Bool),
      (if uv.1 ≠ uv.2 then prodBernoulliCouplingWeight p q uv.1 uv.2 else 0) ≤
        ∑ b : Fin m,
          if uv.1 b ≠ uv.2 b then prodBernoulliCouplingWeight p q uv.1 uv.2 else 0 := by
    rintro ⟨u, v⟩
    by_cases huv : u = v
    · subst huv; simp
    · obtain ⟨b₀, hb₀⟩ := Function.ne_iff.mp huv
      have hle : (if u b₀ ≠ v b₀ then prodBernoulliCouplingWeight p q u v else 0) ≤
          ∑ b : Fin m, if u b ≠ v b then prodBernoulliCouplingWeight p q u v else 0 :=
        Finset.single_le_sum
          (f := fun b : Fin m ↦ if u b ≠ v b then prodBernoulliCouplingWeight p q u v else 0)
          (fun b _ ↦ by
            split_ifs
            · exact prodBernoulliCouplingWeight_nonneg hp hq u v
            · exact le_rfl)
          (Finset.mem_univ b₀)
      refine (ite_eq_left_iff.mpr fun h ↦ absurd huv h).trans_le ?_
      exact (ite_eq_left_iff.mpr fun h ↦ absurd hb₀ h).symm.trans_le hle
  refine (Finset.sum_le_sum fun uv _ ↦ hpoint uv).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun b _ ↦ le_of_eq ?_
  let eProd : (Fin m → Bool × Bool) ≃ (Fin m → Bool) × (Fin m → Bool) :=
    { toFun := fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2)
      invFun := fun uv i ↦ (uv.1 i, uv.2 i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← eProd.sum_comp]
  let f : Fin m → Bool × Bool → ℝ := fun i x ↦
    if i = b then
      (if x.1 ≠ x.2 then maxBernoulliWeight (p i) (q i) x.1 x.2 else 0)
    else
      maxBernoulliWeight (p i) (q i) x.1 x.2
  have hprod_eq : ∀ w : Fin m → Bool × Bool,
      (if (eProd w).1 b ≠ (eProd w).2 b then
        prodBernoulliCouplingWeight p q (eProd w).1 (eProd w).2
      else 0) =
      ∏ i : Fin m, f i (w i) := by
    intro w
    by_cases hb : (w b).1 ≠ (w b).2
    · simp only [eProd, Equiv.coe_fn_mk, prodBernoulliCouplingWeight_apply]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hb h]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [f]
      split_ifs with hib hwi
      · rfl
      · exact absurd (hib ▸ hb) hwi
      · rfl
    · simp only [eProd, Equiv.coe_fn_mk]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp [f, hb])
  simp_rw [hprod_eq]
  rw [← Fintype.prod_sum]
  have hfac : ∀ i : Fin m,
      (∑ x : Bool × Bool, f i x) = if i = b then |p b - q b| else 1 := by
    intro i
    dsimp only [f]
    split_ifs with hib
    · subst hib
      exact sum_maxBernoulliWeight_ne (p i) (q i)
    · exact sum_maxBernoulliWeight_eq_one (p i) (q i)
  simp_rw [hfac]
  simp

/-- **Poisson–Binomial total-variation coupling bound**: for any two Bernoulli
success-probability vectors `p, q : Fin m → ℝ` in `[0, 1]` and any coordinate permutation
`e : Equiv.Perm (Fin m)`,
`tvDistVec (poissonBinomialVec p) (poissonBinomialVec q) ≤ min 1 (∑ b, |p b - q (e b)|)`. -/
theorem tvDistVec_poissonBinomialVec_le {m : ℕ} {p q : Fin m → ℝ}
    (hp : ∀ b, p b ∈ Set.Icc 0 1) (hq : ∀ b, q b ∈ Set.Icc 0 1) (e : Equiv.Perm (Fin m)) :
    tvDistVec (poissonBinomialVec p) (poissonBinomialVec q) ≤
      min 1 (∑ b : Fin m, |p b - q (e b)|) := by
  refine le_min (tvDistVec_le_one (isProbDist_poissonBinomialVec hp)
    (isProbDist_poissonBinomialVec hq)) ?_
  rw [← poissonBinomialVec_perm q e]
  have hsum_eq : ∑ r : Fin (m + 1), poissonBinomialVec p r =
      ∑ r : Fin (m + 1), poissonBinomialVec (q ∘ e) r := by
    rw [sum_poissonBinomialVec_eq_one, sum_poissonBinomialVec_eq_one]
  rw [tvDistVec_eq_sup' hsum_eq]
  refine Finset.sup'_le _ _ fun A _ ↦ ?_
  have hqe : ∀ b, (q ∘ e) b ∈ Set.Icc 0 1 := fun b ↦ hq (e b)
  exact (abs_sum_sub_poissonBinomialVec_le hp hqe A).trans
    (sum_prodBernoulliCouplingPMF_ne_le hp hqe)

end PoissonBinomial

/-! ### 4. Canonical Bridge to `TauCeti.Probability.poissonBinomialMeasure` -/

section MeasureBridge

/-- Real singleton mass of `TauCeti.Probability.poissonBinomialMeasure p` at `r.1` agrees with
`poissonBinomialVec` at `r : Fin (m + 1)`. -/
theorem poissonBinomialMeasure_real_singleton_eq_poissonBinomialVec {m : ℕ}
    (p : Fin m → unitInterval) (r : Fin (m + 1)) :
    (TauCeti.Probability.poissonBinomialMeasure p).real {r.val} =
      poissonBinomialVec (fun b ↦ (p b : ℝ)) r := by
  rw [TauCeti.Probability.poissonBinomialMeasure_real_singleton, poissonBinomialVec_apply,
    ← Finset.sum_filter]
  refine Finset.sum_nbij (fun s : Finset (Fin m) ↦ fun b : Fin m ↦ decide (b ∈ s)) ?_ ?_ ?_ ?_
  · intro s hs
    have hcard : s.card = r.val := (Finset.mem_powersetCard.mp hs).2
    simp [hcard]
  · intro s₁ _ s₂ _ h
    ext b
    simpa using congrFun h b
  · intro u hu
    have hu' : (Finset.univ.filter fun b : Fin m ↦ u b = true).card = r.val :=
      (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
    refine ⟨Finset.univ.filter (fun b : Fin m ↦ u b = true), ?_, ?_⟩
    · simp [Finset.mem_powersetCard, hu']
    · ext b
      cases hb : u b <;> simp [hb]
  · intro s _
    rw [TauCeti.Probability.poissonBinomialWeight_def, NNReal.coe_mul, NNReal.coe_prod,
      NNReal.coe_prod]
    simp only [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
    symm
    rw [← Finset.prod_mul_prod_compl s
      (fun b : Fin m ↦ if decide (b ∈ s) = true then (p b : ℝ) else 1 - (p b : ℝ))]
    congr 1
    · exact Finset.prod_congr rfl fun b hb ↦ by simp [hb]
    · exact Finset.prod_congr rfl fun b hb ↦ by
        have hnot : b ∉ s := Finset.mem_compl.mp hb
        simp [hnot]

/-- Pushing the induced measure of `poissonBinomialPMF` forward along `Fin.val : Fin (m + 1) → ℕ`
recovers `TauCeti.Probability.poissonBinomialMeasure p`. -/
theorem map_val_toMeasure_poissonBinomialPMF {m : ℕ} (p : Fin m → unitInterval) :
    (poissonBinomialPMF (fun b ↦ (p b : ℝ)) (fun b ↦ (p b).property)).toMeasure.map
      (Fin.val : Fin (m + 1) → ℕ) =
      TauCeti.Probability.poissonBinomialMeasure p := by
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton k)]
  by_cases hk : k < m + 1
  · let r : Fin (m + 1) := ⟨k, hk⟩
    have hpre : (Fin.val : Fin (m + 1) → ℕ) ⁻¹' {k} = {r} := by
      ext x
      simp [r, Fin.ext_iff]
    rw [hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton r),
      poissonBinomialPMF_apply]
    have hne : TauCeti.Probability.poissonBinomialMeasure p {k} ≠ ⊤ :=
      measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hne, ← Measure.real_def]
    exact congrArg ENNReal.ofReal
      (poissonBinomialMeasure_real_singleton_eq_poissonBinomialVec p r).symm
  · have hk' : Fintype.card (Fin m) < k := by
      rw [Fintype.card_fin]
      omega
    have hpre : (Fin.val : Fin (m + 1) → ℕ) ⁻¹' {k} = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      omega
    rw [hpre, measure_empty, TauCeti.Probability.poissonBinomialMeasure_singleton_eq_zero p hk']

/-- Total-variation distance `probTvDist` between two `TauCeti.Probability.poissonBinomialMeasure`
laws equals `tvDistVec` between the corresponding `poissonBinomialVec` probability mass vectors. -/
theorem probTvDist_poissonBinomialMeasure_eq_tvDistVec {m : ℕ}
    (p q : Fin m → unitInterval) :
    probTvDist (TauCeti.Probability.poissonBinomialMeasure p)
      (TauCeti.Probability.poissonBinomialMeasure q) =
      tvDistVec (poissonBinomialVec (fun b ↦ (p b : ℝ)))
        (poissonBinomialVec (fun b ↦ (q b : ℝ))) := by
  rw [probTvDist_def, MeasureTheory.tvDist_eq_tsum_abs_singleton, tvDistVec_apply]
  congr 1
  rw [tsum_eq_sum (s := Finset.range (m + 1))]
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [poissonBinomialMeasure_real_singleton_eq_poissonBinomialVec p r,
      poissonBinomialMeasure_real_singleton_eq_poissonBinomialVec q r]
  · intro k hk
    have hk' : Fintype.card (Fin m) < k := by
      rw [Finset.mem_range, not_lt] at hk
      rw [Fintype.card_fin]
      omega
    simp [Measure.real, TauCeti.Probability.poissonBinomialMeasure_singleton_eq_zero p hk',
      TauCeti.Probability.poissonBinomialMeasure_singleton_eq_zero q hk']

/-- Measure-level permutation-optimized total-variation coupling bound for
`TauCeti.Probability.poissonBinomialMeasure`. -/
theorem probTvDist_poissonBinomialMeasure_le {m : ℕ}
    (p q : Fin m → unitInterval) (e : Equiv.Perm (Fin m)) :
    probTvDist (TauCeti.Probability.poissonBinomialMeasure p)
      (TauCeti.Probability.poissonBinomialMeasure q) ≤
      min 1 (∑ b : Fin m, |(p b : ℝ) - (q (e b) : ℝ)|) := by
  rw [probTvDist_poissonBinomialMeasure_eq_tvDistVec]
  exact tvDistVec_poissonBinomialVec_le (fun b ↦ (p b).property) (fun b ↦ (q b).property) e

end MeasureBridge

/-! ### 5. Non-Vacuity Witness -/

section Witness

/-- Nontrivial witness for `tvDistVec_poissonBinomialVec_le`: permuting `(1, 0)` to `(0, 1)` on
`Fin 2` yields zero total-variation distance. -/
theorem witness_tvDistVec_poissonBinomialVec_fin_two :
    let p : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let q : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    tvDistVec (poissonBinomialVec p) (poissonBinomialVec q) = 0 := by
  intro p q
  have hp : ∀ b, p b ∈ Set.Icc (0 : ℝ) 1 := fun b ↦ by fin_cases b <;> norm_num [p]
  have hq : ∀ b, q b ∈ Set.Icc (0 : ℝ) 1 := fun b ↦ by fin_cases b <;> norm_num [q]
  have hle := tvDistVec_poissonBinomialVec_le hp hq (Equiv.swap 0 1)
  have hsum : (∑ b : Fin 2, |p b - q (Equiv.swap 0 1 b)|) = 0 := by
    simp [Fin.sum_univ_two, p, q]
  rw [hsum, min_eq_right zero_le_one] at hle
  exact le_antisymm hle (tvDistVec_nonneg _ _)

end Witness

end ProbabilityTheory
