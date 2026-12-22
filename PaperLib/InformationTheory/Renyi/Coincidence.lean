module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.InformationTheory.Renyi.Entropy

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Coincidence Entropy, Conditional Rényi-2 Entropy, and Near-Coincidence Information

Discrete coincidence probabilities (Simpson diversity / collision probabilities),
Rényi entropies of order $2$ in bits, Jizba–Arimitsu / Ilić–Stanković additive
conditional coincidence entropies, coincidence mutual information, interaction
information, and distance-based near-coincidence information on `PMF X`.

## Main declarations

- `InformationTheory.pmfCoincidenceProb`, `InformationTheory.pmfCrossCoincidenceProb`,
  `InformationTheory.pmfCoincidenceEntropy`.
- `InformationTheory.renyiTwoWeight`, `InformationTheory.pmfCondCoincidenceProb`,
  `InformationTheory.pmfCondCoincidenceEntropy`.
- `InformationTheory.pmfCoincidenceMutualInfo`,
  `InformationTheory.pmfJointCoincidenceMutualInfo`,
  `InformationTheory.pmfCondCoincidenceMutualInfo`,
  `InformationTheory.pmfCoincidenceInteractionInfo`.
- `InformationTheory.pmfNearCoincidenceProb`, `InformationTheory.pmfNearCoincidenceEntropy`,
  `InformationTheory.pmfCondNearCoincidenceProb`,
  `InformationTheory.pmfCondNearCoincidenceEntropy`,
  `InformationTheory.pmfNearCoincidenceMutualInfo`.

## References

* James Henderson, Yuta Nagano, Martina Milighetti, Andreas Tiffeau-Mayer, *Limits on Inferring
  T-cell Specificity from Partial Information*, arXiv:2404.12565 (2024) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal

namespace InformationTheory

section CoincidenceProb

variable {X Y : Type*}

/-- Coincidence probability (Simpson diversity / collision probability)
$p_C(p) = \sum_{x \in X} p(x)^2$ of a discrete probability mass function `p : PMF X`. -/
def pmfCoincidenceProb (p : PMF X) : ℝ :=
  ∑' x, (p x).toReal ^ 2

/-- Definitional unfolding of `pmfCoincidenceProb p`. -/
lemma pmfCoincidenceProb_def (p : PMF X) :
    pmfCoincidenceProb p = ∑' x, (p x).toReal ^ 2 := rfl

/-- Finite-type sum formula for `pmfCoincidenceProb p`. -/
lemma pmfCoincidenceProb_fintype [Fintype X] (p : PMF X) :
    pmfCoincidenceProb p = ∑ x, (p x).toReal ^ 2 := by
  rw [pmfCoincidenceProb_def, tsum_fintype]

/-- Coincidence probability is always nonnegative. -/
theorem pmfCoincidenceProb_nonneg (p : PMF X) : 0 ≤ pmfCoincidenceProb p := by
  rw [pmfCoincidenceProb_def]
  exact tsum_nonneg fun _ ↦ sq_nonneg _

/-- On a finite type, the coincidence probability of any probability mass function is strictly
positive. -/
theorem pmfCoincidenceProb_pos [Finite X] (p : PMF X) : 0 < pmfCoincidenceProb p := by
  have := Fintype.ofFinite X
  rw [pmfCoincidenceProb_fintype]
  obtain ⟨a, ha⟩ := p.support_nonempty
  have hpa : 0 < (p a).toReal :=
    ENNReal.toReal_pos ((p.mem_support_iff a).mp ha) (p.apply_ne_top a)
  have hle : (p a).toReal ^ 2 ≤ ∑ x : X, (p x).toReal ^ 2 :=
    Finset.single_le_sum (f := fun x ↦ (p x).toReal ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
  exact lt_of_lt_of_le (sq_pos_of_pos hpa) hle

/-- On a finite type, the coincidence probability of any probability mass function is at most
`1`. -/
theorem pmfCoincidenceProb_le_one [Finite X] (p : PMF X) : pmfCoincidenceProb p ≤ 1 := by
  have := Fintype.ofFinite X
  rw [pmfCoincidenceProb_fintype]
  have hsum : ∑ x : X, (p x).toReal = 1 := by
    have h1 := congrArg ENNReal.toReal p.tsum_coe
    rw [tsum_fintype, ENNReal.toReal_sum (fun x _ ↦ p.apply_ne_top x), ENNReal.toReal_one] at h1
    exact h1
  calc
    ∑ x, (p x).toReal ^ 2 ≤ ∑ x, (p x).toReal := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have h0 : 0 ≤ (p x).toReal := ENNReal.toReal_nonneg
      have h1 : (p x).toReal ≤ 1 :=
        ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)
      nlinarith
    _ = 1 := hsum

/-- The coincidence probability of a point mass `PMF.pure a` is `1`. -/
@[simp, grind =]
theorem pmfCoincidenceProb_pure (a : X) : pmfCoincidenceProb (PMF.pure a) = 1 := by
  rw [pmfCoincidenceProb_def, tsum_eq_single a (fun x hx ↦ by simp [hx])]
  simp

/-- Coincidence probability is invariant under reindexing by an equivalence `e : X ≃ Y`. -/
theorem pmfCoincidenceProb_map_equiv (e : X ≃ Y) (p : PMF X) :
    pmfCoincidenceProb (p.map e) = pmfCoincidenceProb p := by
  classical
  have hmap : ∀ y : Y, (p.map e) y = p (e.symm y) := fun y ↦ by
    rw [PMF.map_apply, tsum_eq_single (e.symm y)]
    · simp
    · intro a ha
      have hne : y ≠ e a := fun h ↦ ha ((e.symm_apply_eq.mpr h).symm)
      simp [hne]
  rw [pmfCoincidenceProb_def, pmfCoincidenceProb_def]
  simp_rw [hmap]
  exact e.symm.tsum_eq fun x ↦ (p x).toReal ^ 2

/-- For a uniform distribution over a nonempty finite type `X`, the coincidence probability is
`(Fintype.card X : ℝ)⁻¹`. -/
theorem pmfCoincidenceProb_uniform [Fintype X] [Nonempty X] (p : PMF X)
    (hp : ∀ x, p x = (Fintype.card X : ℝ≥0∞)⁻¹) :
    pmfCoincidenceProb p = (Fintype.card X : ℝ)⁻¹ := by
  rw [pmfCoincidenceProb_fintype]
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [hp, ENNReal.toReal_inv, ENNReal.toReal_natCast, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp [hcard]

/-- Coincidence probability factorizes over independent product distributions `p.prod q`. -/
theorem pmfCoincidenceProb_prod [Finite X] [Finite Y] (p : PMF X) (q : PMF Y) :
    pmfCoincidenceProb (p.prod q) = pmfCoincidenceProb p * pmfCoincidenceProb q := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  rw [pmfCoincidenceProb_fintype, pmfCoincidenceProb_fintype, pmfCoincidenceProb_fintype,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [PMF.prod_apply, ENNReal.toReal_mul]
  ring

/-- By Cauchy–Schwarz, the coincidence probability on a nonempty finite type `X` is bounded below
by `(Fintype.card X : ℝ)⁻¹`. -/
theorem inv_card_le_pmfCoincidenceProb [Fintype X] [Nonempty X] (p : PMF X) :
    (Fintype.card X : ℝ)⁻¹ ≤ pmfCoincidenceProb p := by
  rw [pmfCoincidenceProb_fintype]
  have hsum : ∑ x : X, (p x).toReal = 1 := by
    have h1 := congrArg ENNReal.toReal p.tsum_coe
    rw [tsum_fintype, ENNReal.toReal_sum (fun x _ ↦ p.apply_ne_top x), ENNReal.toReal_one] at h1
    exact h1
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset X) (fun _ ↦ (1 : ℝ))
    (fun x ↦ (p x).toReal)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    hsum] at hcs
  have hpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  rw [inv_le_iff_one_le_mul₀' hpos]
  linarith

/-- Cross-distribution coincidence probability
$p_C(p, q) = \sum_{x \in X} p(x) q(x)$ of two probability mass functions `p, q : PMF X`. -/
def pmfCrossCoincidenceProb (p q : PMF X) : ℝ :=
  ∑' x, (p x).toReal * (q x).toReal

/-- Definitional unfolding of `pmfCrossCoincidenceProb p q`. -/
lemma pmfCrossCoincidenceProb_def (p q : PMF X) :
    pmfCrossCoincidenceProb p q = ∑' x, (p x).toReal * (q x).toReal := rfl

/-- Finite-type sum formula for `pmfCrossCoincidenceProb p q`. -/
lemma pmfCrossCoincidenceProb_fintype [Fintype X] (p q : PMF X) :
    pmfCrossCoincidenceProb p q = ∑ x, (p x).toReal * (q x).toReal := by
  rw [pmfCrossCoincidenceProb_def, tsum_fintype]

/-- Cross-distribution coincidence probability is symmetric. -/
theorem pmfCrossCoincidenceProb_comm (p q : PMF X) :
    pmfCrossCoincidenceProb p q = pmfCrossCoincidenceProb q p := by
  rw [pmfCrossCoincidenceProb_def, pmfCrossCoincidenceProb_def]
  exact tsum_congr fun x ↦ mul_comm _ _

/-- Self cross-coincidence probability equals `pmfCoincidenceProb p`. -/
@[simp, grind =]
theorem pmfCrossCoincidenceProb_self (p : PMF X) :
    pmfCrossCoincidenceProb p p = pmfCoincidenceProb p := by
  rw [pmfCrossCoincidenceProb_def, pmfCoincidenceProb_def]
  exact tsum_congr fun x ↦ (sq (p x).toReal).symm

/-- Cross-distribution coincidence probability is nonnegative. -/
theorem pmfCrossCoincidenceProb_nonneg (p q : PMF X) : 0 ≤ pmfCrossCoincidenceProb p q := by
  rw [pmfCrossCoincidenceProb_def]
  exact tsum_nonneg fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Cauchy–Schwarz upper bound $p_C(p, q)^2 \le p_C(p)\, p_C(q)$ for finite alphabets. -/
theorem pmfCrossCoincidenceProb_sq_le [Finite X] (p q : PMF X) :
    pmfCrossCoincidenceProb p q ^ 2 ≤ pmfCoincidenceProb p * pmfCoincidenceProb q := by
  have := Fintype.ofFinite X
  rw [pmfCrossCoincidenceProb_fintype, pmfCoincidenceProb_fintype, pmfCoincidenceProb_fintype]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal)

end CoincidenceProb

section CoincidenceEntropy

variable {X Y : Type*}

/-- Coincidence entropy (Rényi entropy of order $2$ in bits)
$H_2(p) = -\log_2 p_C(p)$ of a discrete probability mass function `p : PMF X`. -/
def pmfCoincidenceEntropy (p : PMF X) : ℝ :=
  -Real.logb 2 (pmfCoincidenceProb p)

/-- Definitional unfolding of `pmfCoincidenceEntropy p`. -/
lemma pmfCoincidenceEntropy_def (p : PMF X) :
    pmfCoincidenceEntropy p = -Real.logb 2 (pmfCoincidenceProb p) := rfl

/-- On a finite type, coincidence entropy is nonnegative. -/
theorem pmfCoincidenceEntropy_nonneg [Finite X] (p : PMF X) :
    0 ≤ pmfCoincidenceEntropy p := by
  rw [pmfCoincidenceEntropy_def, neg_nonneg]
  exact Real.logb_nonpos (by norm_num) (pmfCoincidenceProb_pos p).le (pmfCoincidenceProb_le_one p)

/-- Coincidence entropy of a point mass `PMF.pure a` is `0`. -/
@[simp, grind =]
theorem pmfCoincidenceEntropy_pure (a : X) :
    pmfCoincidenceEntropy (PMF.pure a) = 0 := by
  simp [pmfCoincidenceEntropy_def]

/-- Coincidence entropy is additive over independent products `p.prod q`. -/
theorem pmfCoincidenceEntropy_prod [Finite X] [Finite Y] (p : PMF X) (q : PMF Y) :
    pmfCoincidenceEntropy (p.prod q) = pmfCoincidenceEntropy p + pmfCoincidenceEntropy q := by
  rw [pmfCoincidenceEntropy_def, pmfCoincidenceEntropy_def, pmfCoincidenceEntropy_def,
    pmfCoincidenceProb_prod,
    Real.logb_mul (pmfCoincidenceProb_pos p).ne' (pmfCoincidenceProb_pos q).ne']
  ring

/-- Coincidence entropy on a nonempty finite type `X` is bounded above by $\log_2 |X|$. -/
theorem pmfCoincidenceEntropy_le_logb_card [Fintype X] [Nonempty X] (p : PMF X) :
    pmfCoincidenceEntropy p ≤ Real.logb 2 (Fintype.card X) := by
  rw [pmfCoincidenceEntropy_def]
  have hinv_pos : 0 < (Fintype.card X : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hle := (Real.logb_le_logb (b := 2) (by norm_num) hinv_pos (pmfCoincidenceProb_pos p)).mpr
    (inv_card_le_pmfCoincidenceProb p)
  rw [Real.logb_inv] at hle
  linarith

/-- Bridge between base-`2` coincidence entropy `pmfCoincidenceEntropy p` and extended-real
Rényi entropy `pmfRenyiEntropy 2 p` in nats. -/
theorem ofReal_pmfCoincidenceEntropy_mul_log_two [Finite X] (p : PMF X) :
    ENNReal.ofReal (pmfCoincidenceEntropy p * Real.log 2) = pmfRenyiEntropy 2 p := by
  have := Fintype.ofFinite X
  have h0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h1 : (2 : ℝ≥0∞) ≠ 1 := by norm_num
  have htop : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  rw [pmfRenyiEntropy_fintype h0 h1 htop p, pmfCoincidenceEntropy_def, pmfCoincidenceProb_fintype,
    Real.logb]
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  congr 1
  have htwo : ((2 : ℝ≥0∞).toReal) = (2 : ℝ) := by norm_num
  rw [htwo]
  have hsum : ∑ x : X, (p x).toReal ^ (2 : ℝ) = ∑ x : X, (p x).toReal ^ (2 : ℕ) := by
    refine Finset.sum_congr rfl fun x _ ↦ Real.rpow_two (p x).toReal
  rw [hsum]
  field_simp [hlog2]
  ring

end CoincidenceEntropy

section ConditionalAndMutualInfo

variable {X Y Z : Type*}

/-- Rényi-2 escort probability weight $\rho_2(y) = p(y)^2 / p_C(p)$ for a discrete distribution
`p : PMF Y`. -/
def renyiTwoWeight (p : PMF Y) (y : Y) : ℝ :=
  (p y).toReal ^ 2 / pmfCoincidenceProb p

/-- Definitional unfolding of `renyiTwoWeight p y`. -/
lemma renyiTwoWeight_def (p : PMF Y) (y : Y) :
    renyiTwoWeight p y = (p y).toReal ^ 2 / pmfCoincidenceProb p := rfl

/-- Rényi-2 escort weights are nonnegative. -/
theorem renyiTwoWeight_nonneg (p : PMF Y) (y : Y) : 0 ≤ renyiTwoWeight p y :=
  div_nonneg (sq_nonneg _) (pmfCoincidenceProb_nonneg p)

/-- On a finite type, Rényi-2 escort weights sum to `1`. -/
theorem sum_renyiTwoWeight [Fintype Y] (p : PMF Y) : ∑ y, renyiTwoWeight p y = 1 := by
  simp only [renyiTwoWeight_def, ← Finset.sum_div, ← pmfCoincidenceProb_fintype]
  exact div_self (pmfCoincidenceProb_pos p).ne'

/-- Conditional coincidence probability
$p_C(X \mid Y) = \sum_{y \in Y} \rho_2(y)\, p_C(X \mid y)$
with Rényi-2 escort weights $\rho_2(y)$. -/
def pmfCondCoincidenceProb (pY : PMF Y) (pXgY : Y → PMF X) : ℝ :=
  ∑' y, renyiTwoWeight pY y * pmfCoincidenceProb (pXgY y)

/-- Definitional unfolding of `pmfCondCoincidenceProb pY pXgY`. -/
lemma pmfCondCoincidenceProb_def (pY : PMF Y) (pXgY : Y → PMF X) :
    pmfCondCoincidenceProb pY pXgY = ∑' y, renyiTwoWeight pY y * pmfCoincidenceProb (pXgY y) := rfl

/-- Finite-type sum formula for `pmfCondCoincidenceProb pY pXgY`. -/
lemma pmfCondCoincidenceProb_fintype [Fintype Y] (pY : PMF Y) (pXgY : Y → PMF X) :
    pmfCondCoincidenceProb pY pXgY = ∑ y, renyiTwoWeight pY y * pmfCoincidenceProb (pXgY y) := by
  rw [pmfCondCoincidenceProb_def, tsum_fintype]

/-- Conditional coincidence probability is strictly positive on finite types. -/
theorem pmfCondCoincidenceProb_pos [Finite X] [Finite Y] (pY : PMF Y) (pXgY : Y → PMF X) :
    0 < pmfCondCoincidenceProb pY pXgY := by
  have := Fintype.ofFinite Y
  rw [pmfCondCoincidenceProb_fintype]
  obtain ⟨y₀, hy₀⟩ := pY.support_nonempty
  have hpy : 0 < (pY y₀).toReal :=
    ENNReal.toReal_pos ((pY.mem_support_iff y₀).mp hy₀) (pY.apply_ne_top y₀)
  have hw : 0 < renyiTwoWeight pY y₀ :=
    div_pos (sq_pos_of_pos hpy) (pmfCoincidenceProb_pos pY)
  have hterm : 0 < renyiTwoWeight pY y₀ * pmfCoincidenceProb (pXgY y₀) :=
    mul_pos hw (pmfCoincidenceProb_pos (pXgY y₀))
  exact lt_of_lt_of_le hterm (Finset.single_le_sum
    (f := fun y ↦ renyiTwoWeight pY y * pmfCoincidenceProb (pXgY y))
    (fun y _ ↦ mul_nonneg (renyiTwoWeight_nonneg pY y) (pmfCoincidenceProb_nonneg (pXgY y)))
    (Finset.mem_univ y₀))

/-- Conditional coincidence probability is at most `1` on finite types. -/
theorem pmfCondCoincidenceProb_le_one [Finite X] [Finite Y] (pY : PMF Y) (pXgY : Y → PMF X) :
    pmfCondCoincidenceProb pY pXgY ≤ 1 := by
  have := Fintype.ofFinite Y
  rw [pmfCondCoincidenceProb_fintype]
  calc
    ∑ y, renyiTwoWeight pY y * pmfCoincidenceProb (pXgY y)
        ≤ ∑ y, renyiTwoWeight pY y * 1 := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (pmfCoincidenceProb_le_one (pXgY y))
            (renyiTwoWeight_nonneg pY y)
    _ = 1 := by simp [sum_renyiTwoWeight]

/-- Conditional coincidence entropy $H_2(X \mid Y) = -\log_2 p_C(X \mid Y)$ in bits. -/
def pmfCondCoincidenceEntropy (pY : PMF Y) (pXgY : Y → PMF X) : ℝ :=
  -Real.logb 2 (pmfCondCoincidenceProb pY pXgY)

/-- Definitional unfolding of `pmfCondCoincidenceEntropy pY pXgY`. -/
lemma pmfCondCoincidenceEntropy_def (pY : PMF Y) (pXgY : Y → PMF X) :
    pmfCondCoincidenceEntropy pY pXgY = -Real.logb 2 (pmfCondCoincidenceProb pY pXgY) := rfl

/-- Conditional coincidence entropy is nonnegative on finite types. -/
theorem pmfCondCoincidenceEntropy_nonneg [Finite X] [Finite Y] (pY : PMF Y) (pXgY : Y → PMF X) :
    0 ≤ pmfCondCoincidenceEntropy pY pXgY := by
  rw [pmfCondCoincidenceEntropy_def, neg_nonneg]
  exact Real.logb_nonpos (by norm_num) (pmfCondCoincidenceProb_pos pY pXgY).le
    (pmfCondCoincidenceProb_le_one pY pXgY)

/-- Chain rule for conditional coincidence probability: for any finite joint distribution
`p : PMF (X × Y)` disintegrated along `Y` via `pXgY`,
$p_C(X \mid Y) = p_C(X, Y) / p_C(Y)$. -/
theorem pmfCondCoincidenceProb_eq_div [Finite X] [Finite Y] (p : PMF (X × Y))
    (pXgY : Y → PMF X)
    (hcond : ∀ x y, (p (x, y)).toReal = (p.map Prod.snd y).toReal * (pXgY y x).toReal) :
    pmfCondCoincidenceProb (p.map Prod.snd) pXgY =
      pmfCoincidenceProb p / pmfCoincidenceProb (p.map Prod.snd) := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  rw [pmfCondCoincidenceProb_fintype, pmfCoincidenceProb_fintype p, Fintype.sum_prod_type]
  have hnum : ∑ y : Y, renyiTwoWeight (p.map Prod.snd) y * pmfCoincidenceProb (pXgY y) =
      (∑ y : Y, ∑ x : X, (p (x, y)).toReal ^ 2) / pmfCoincidenceProb (p.map Prod.snd) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [renyiTwoWeight_def, div_mul_eq_mul_div]
    congr 1
    rw [pmfCoincidenceProb_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hcond x y]
    ring
  rw [hnum, Finset.sum_comm]

/-- Additive chain rule for coincidence entropy:
$H_2(X, Y) = H_2(Y) + H_2(X \mid Y)$. -/
theorem pmfCoincidenceEntropy_eq_add_cond [Finite X] [Finite Y] (p : PMF (X × Y))
    (pXgY : Y → PMF X)
    (hcond : ∀ x y, (p (x, y)).toReal = (p.map Prod.snd y).toReal * (pXgY y x).toReal) :
    pmfCoincidenceEntropy p =
      pmfCoincidenceEntropy (p.map Prod.snd) +
        pmfCondCoincidenceEntropy (p.map Prod.snd) pXgY := by
  rw [pmfCoincidenceEntropy_def, pmfCoincidenceEntropy_def, pmfCondCoincidenceEntropy_def,
    pmfCondCoincidenceProb_eq_div p pXgY hcond,
    Real.logb_div (pmfCoincidenceProb_pos p).ne' (pmfCoincidenceProb_pos (p.map Prod.snd)).ne']
  ring

/-- Bayes' theorem for conditional coincidence probabilities:
$p_C(X \mid Y) = p_C(Y \mid X)\, p_C(X) / p_C(Y)$. -/
theorem pmfCondCoincidenceProb_bayes [Finite X] [Finite Y] (p : PMF (X × Y))
    (pXgY : Y → PMF X) (pYgX : X → PMF Y)
    (hx : ∀ x y, (p (x, y)).toReal = (p.map Prod.snd y).toReal * (pXgY y x).toReal)
    (hy : ∀ x y, (p (x, y)).toReal = (p.map Prod.fst x).toReal * (pYgX x y).toReal) :
    pmfCondCoincidenceProb (p.map Prod.snd) pXgY =
      pmfCondCoincidenceProb (p.map Prod.fst) pYgX *
        pmfCoincidenceProb (p.map Prod.fst) / pmfCoincidenceProb (p.map Prod.snd) := by
  have h1 := pmfCondCoincidenceProb_eq_div p pXgY hx
  have hswap_fst : (p.map Prod.swap).map Prod.snd = p.map Prod.fst := by
    rw [PMF.map_comp]; rfl
  have hswap_coin : pmfCoincidenceProb (p.map Prod.swap) = pmfCoincidenceProb p :=
    pmfCoincidenceProb_map_equiv (Equiv.prodComm X Y) p
  have hswap_at : ∀ y x, (p.map Prod.swap) (y, x) = p (x, y) := fun y x ↦ by
    rw [PMF.map_apply, tsum_eq_single (x, y)]
    · simp
    · rintro ⟨a, b⟩ hab
      have hne : (y, x) ≠ (b, a) := fun h ↦
        hab (Prod.ext (Prod.mk.inj h).2.symm (Prod.mk.inj h).1.symm)
      simp [hne]
  have h2 := pmfCondCoincidenceProb_eq_div (p.map Prod.swap) pYgX (fun y x ↦ by
    rw [hswap_fst, hswap_at y x]
    exact hy x y)
  rw [hswap_fst, hswap_coin] at h2
  have hposX : pmfCoincidenceProb (p.map Prod.fst) ≠ 0 :=
    (pmfCoincidenceProb_pos (p.map Prod.fst)).ne'
  rw [h1, h2, div_mul_cancel₀ _ hposX]

/-- Coincidence mutual information $I_2(X, Y) = \log_2(p_C(X \mid Y) / p_C(X))$ in bits. -/
def pmfCoincidenceMutualInfo (pX : PMF X) (pY : PMF Y) (pXgY : Y → PMF X) : ℝ :=
  Real.logb 2 (pmfCondCoincidenceProb pY pXgY / pmfCoincidenceProb pX)

/-- Definitional unfolding of `pmfCoincidenceMutualInfo pX pY pXgY`. -/
lemma pmfCoincidenceMutualInfo_def (pX : PMF X) (pY : PMF Y) (pXgY : Y → PMF X) :
    pmfCoincidenceMutualInfo pX pY pXgY =
      Real.logb 2 (pmfCondCoincidenceProb pY pXgY / pmfCoincidenceProb pX) := rfl

/-- Coincidence mutual information expressed as the entropy difference
$I_2(X, Y) = H_2(X) - H_2(X \mid Y)$. -/
theorem pmfCoincidenceMutualInfo_eq_sub_entropy [Finite X] [Finite Y]
    (pX : PMF X) (pY : PMF Y) (pXgY : Y → PMF X) :
    pmfCoincidenceMutualInfo pX pY pXgY =
      pmfCoincidenceEntropy pX - pmfCondCoincidenceEntropy pY pXgY := by
  rw [pmfCoincidenceMutualInfo_def, pmfCoincidenceEntropy_def, pmfCondCoincidenceEntropy_def,
    Real.logb_div (pmfCondCoincidenceProb_pos pY pXgY).ne' (pmfCoincidenceProb_pos pX).ne']
  ring

/-- Joint-distribution coincidence mutual information
$I_2(X, Y) = \log_2(p_C(X, Y) / (p_C(X) p_C(Y)))$ for `p : PMF (X × Y)`. -/
def pmfJointCoincidenceMutualInfo (p : PMF (X × Y)) : ℝ :=
  Real.logb 2
    (pmfCoincidenceProb p /
      (pmfCoincidenceProb (p.map Prod.fst) * pmfCoincidenceProb (p.map Prod.snd)))

/-- Definitional unfolding of `pmfJointCoincidenceMutualInfo p`. -/
lemma pmfJointCoincidenceMutualInfo_def (p : PMF (X × Y)) :
    pmfJointCoincidenceMutualInfo p =
      Real.logb 2 (pmfCoincidenceProb p /
        (pmfCoincidenceProb (p.map Prod.fst) * pmfCoincidenceProb (p.map Prod.snd))) := rfl

/-- Agreement between conditional and joint formulations of coincidence mutual information. -/
theorem pmfCoincidenceMutualInfo_eq_joint [Finite X] [Finite Y] (p : PMF (X × Y))
    (pXgY : Y → PMF X)
    (hcond : ∀ x y, (p (x, y)).toReal = (p.map Prod.snd y).toReal * (pXgY y x).toReal) :
    pmfCoincidenceMutualInfo (p.map Prod.fst) (p.map Prod.snd) pXgY =
      pmfJointCoincidenceMutualInfo p := by
  rw [pmfCoincidenceMutualInfo_def, pmfJointCoincidenceMutualInfo_def,
    pmfCondCoincidenceProb_eq_div p pXgY hcond, div_div, mul_comm]

/-- Joint coincidence mutual information expressed via marginal and joint coincidence entropies:
$I_2(X, Y) = H_2(X) + H_2(Y) - H_2(X, Y)$. -/
theorem pmfJointCoincidenceMutualInfo_eq_sub_joint_entropy [Finite X] [Finite Y]
    (p : PMF (X × Y)) :
    pmfJointCoincidenceMutualInfo p =
      pmfCoincidenceEntropy (p.map Prod.fst) +
        pmfCoincidenceEntropy (p.map Prod.snd) - pmfCoincidenceEntropy p := by
  have hpos1 := pmfCoincidenceProb_pos (p.map Prod.fst)
  have hpos2 := pmfCoincidenceProb_pos (p.map Prod.snd)
  have hpos12 := pmfCoincidenceProb_pos p
  rw [pmfJointCoincidenceMutualInfo_def, pmfCoincidenceEntropy_def, pmfCoincidenceEntropy_def,
    pmfCoincidenceEntropy_def, Real.logb_div hpos12.ne' (mul_pos hpos1 hpos2).ne',
    Real.logb_mul hpos1.ne' hpos2.ne']
  ring

/-- Symmetry of coincidence mutual information: $I_2(Y, X) = I_2(X, Y)$. -/
theorem pmfJointCoincidenceMutualInfo_swap (p : PMF (X × Y)) :
    pmfJointCoincidenceMutualInfo (p.map Prod.swap) = pmfJointCoincidenceMutualInfo p := by
  have h1 : (p.map Prod.swap).map Prod.fst = p.map Prod.snd := by rw [PMF.map_comp]; rfl
  have h2 : (p.map Prod.swap).map Prod.snd = p.map Prod.fst := by rw [PMF.map_comp]; rfl
  have h12 : pmfCoincidenceProb (p.map Prod.swap) = pmfCoincidenceProb p :=
    pmfCoincidenceProb_map_equiv (Equiv.prodComm X Y) p
  rw [pmfJointCoincidenceMutualInfo_def, pmfJointCoincidenceMutualInfo_def, h1, h2, h12, mul_comm]

/-- Independent variables have zero coincidence mutual information. -/
theorem pmfJointCoincidenceMutualInfo_prod [Finite X] [Finite Y] (pX : PMF X) (pY : PMF Y) :
    pmfJointCoincidenceMutualInfo (pX.prod pY) = 0 := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have hY : ∑ b : Y, pY b = 1 := by simpa only [tsum_fintype] using pY.tsum_coe
  have hX : ∑ a : X, pX a = 1 := by simpa only [tsum_fintype] using pX.tsum_coe
  have h1 : (pX.prod pY).map Prod.fst = pX := by
    ext x
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    simp only [PMF.prod_apply]
    have hx : ∀ a : X, (∑ b : Y, if x = a then pX a * pY b else 0) =
        if x = a then pX a else 0 := fun a ↦ by
      by_cases hxa : x = a
      · subst hxa; simp only [↓reduceIte, ← Finset.mul_sum, hY, mul_one]
      · simp [hxa]
    simp [hx]
  have h2 : (pX.prod pY).map Prod.snd = pY := by
    ext y
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [PMF.prod_apply]
    have hy : ∀ b : Y, (∑ a : X, if y = b then pX a * pY b else 0) =
        if y = b then pY b else 0 := fun b ↦ by
      by_cases hyb : y = b
      · subst hyb; simp only [↓reduceIte, ← Finset.sum_mul, hX, one_mul]
      · simp [hyb]
    simp [hy]
  rw [pmfJointCoincidenceMutualInfo_def, h1, h2, pmfCoincidenceProb_prod,
    div_self (mul_pos (pmfCoincidenceProb_pos pX) (pmfCoincidenceProb_pos pY)).ne',
    Real.logb_one]

/-- Conditional coincidence mutual information $I_2(X, Y \mid Z) = H_2(X \mid Z) - H_2(X \mid Y, Z)$
for a triple joint distribution `p : PMF (X × Y × Z)`. -/
def pmfCondCoincidenceMutualInfo (p : PMF (X × Y × Z)) : ℝ :=
  (pmfCoincidenceEntropy (p.map (fun t ↦ (t.1, t.2.2))) -
    pmfCoincidenceEntropy (p.map (fun t ↦ t.2.2))) -
  (pmfCoincidenceEntropy p -
    pmfCoincidenceEntropy (p.map (fun t ↦ (t.2.1, t.2.2))))

/-- Definitional unfolding of `pmfCondCoincidenceMutualInfo p`. -/
lemma pmfCondCoincidenceMutualInfo_def (p : PMF (X × Y × Z)) :
    pmfCondCoincidenceMutualInfo p =
      (pmfCoincidenceEntropy (p.map (fun t ↦ (t.1, t.2.2))) -
        pmfCoincidenceEntropy (p.map (fun t ↦ t.2.2))) -
      (pmfCoincidenceEntropy p -
        pmfCoincidenceEntropy (p.map (fun t ↦ (t.2.1, t.2.2)))) := rfl

/-- Coincidence interaction information
$I_{2,\mathrm{int}}(X, Y \mid Z) = I_2((X, Y), Z) - I_2(X, Z) - I_2(Y, Z)$
for a triple joint distribution `p : PMF (X × Y × Z)`. -/
def pmfCoincidenceInteractionInfo (p : PMF (X × Y × Z)) : ℝ :=
  pmfJointCoincidenceMutualInfo (p.map (fun t ↦ ((t.1, t.2.1), t.2.2))) -
    pmfJointCoincidenceMutualInfo (p.map (fun t ↦ (t.1, t.2.2))) -
    pmfJointCoincidenceMutualInfo (p.map (fun t ↦ (t.2.1, t.2.2)))

/-- Definitional unfolding of `pmfCoincidenceInteractionInfo p`. -/
lemma pmfCoincidenceInteractionInfo_def (p : PMF (X × Y × Z)) :
    pmfCoincidenceInteractionInfo p =
      pmfJointCoincidenceMutualInfo (p.map (fun t ↦ ((t.1, t.2.1), t.2.2))) -
        pmfJointCoincidenceMutualInfo (p.map (fun t ↦ (t.1, t.2.2))) -
        pmfJointCoincidenceMutualInfo (p.map (fun t ↦ (t.2.1, t.2.2))) := rfl

private lemma pmfCoincidenceEntropy_map_assoc_prod (p : PMF (X × Y × Z)) :
    pmfCoincidenceEntropy (p.map (fun t ↦ ((t.1, t.2.1), t.2.2))) = pmfCoincidenceEntropy p := by
  let e : (X × Y × Z) ≃ ((X × Y) × Z) := (Equiv.prodAssoc X Y Z).symm
  have hmap : p.map (fun t ↦ ((t.1, t.2.1), t.2.2)) = p.map e := rfl
  rw [hmap, pmfCoincidenceEntropy_def, pmfCoincidenceEntropy_def,
    pmfCoincidenceProb_map_equiv e p]

private lemma pmfCoincidenceEntropy_map_perm_xyz (p : PMF (X × Y × Z)) :
    pmfCoincidenceEntropy (p.map (fun t ↦ (t.1, t.2.2, t.2.1))) = pmfCoincidenceEntropy p := by
  let e : (X × Y × Z) ≃ (X × Z × Y) := Equiv.prodCongr (Equiv.refl X) (Equiv.prodComm Y Z)
  have hmap : p.map (fun t ↦ (t.1, t.2.2, t.2.1)) = p.map e := rfl
  rw [hmap, pmfCoincidenceEntropy_def, pmfCoincidenceEntropy_def,
    pmfCoincidenceProb_map_equiv e p]

private lemma pmfCoincidenceEntropy_map_perm_yzx (p : PMF (X × Y × Z)) :
    pmfCoincidenceEntropy (p.map (fun t ↦ (t.2.1, t.2.2, t.1))) = pmfCoincidenceEntropy p := by
  let e : (X × Y × Z) ≃ (Y × Z × X) :=
    (Equiv.prodComm X (Y × Z)).trans (Equiv.prodAssoc Y Z X)
  have hmap : p.map (fun t ↦ (t.2.1, t.2.2, t.1)) = p.map e := rfl
  rw [hmap, pmfCoincidenceEntropy_def, pmfCoincidenceEntropy_def,
    pmfCoincidenceProb_map_equiv e p]

/-- Interaction information expressed via conditional mutual information given $Y$:
$I_{2,\mathrm{int}}(X, Y \mid Z) = I_2(X, Z \mid Y) - I_2(X, Z)$. -/
theorem pmfCoincidenceInteractionInfo_eq_cond_sub_left [Finite X] [Finite Y] [Finite Z]
    (p : PMF (X × Y × Z)) :
    pmfCoincidenceInteractionInfo p =
      pmfCondCoincidenceMutualInfo (p.map (fun t ↦ (t.1, t.2.2, t.2.1))) -
        pmfJointCoincidenceMutualInfo (p.map (fun t ↦ (t.1, t.2.2))) := by
  rw [pmfCoincidenceInteractionInfo_def, pmfCondCoincidenceMutualInfo_def,
    pmfJointCoincidenceMutualInfo_eq_sub_joint_entropy,
    pmfJointCoincidenceMutualInfo_eq_sub_joint_entropy,
    pmfJointCoincidenceMutualInfo_eq_sub_joint_entropy,
    pmfCoincidenceEntropy_map_assoc_prod, pmfCoincidenceEntropy_map_perm_xyz]
  simp only [PMF.map_comp, Function.comp_def]
  have hzy : pmfCoincidenceEntropy (p.map (fun t ↦ (t.2.2, t.2.1))) =
      pmfCoincidenceEntropy (p.map (fun t ↦ (t.2.1, t.2.2))) := by
    have hswap : p.map (fun t ↦ (t.2.2, t.2.1)) =
        (p.map (fun t ↦ (t.2.1, t.2.2))).map (Equiv.prodComm Y Z) := by
      rw [PMF.map_comp]; rfl
    rw [hswap, pmfCoincidenceEntropy_def, pmfCoincidenceEntropy_def,
      pmfCoincidenceProb_map_equiv]
  rw [hzy]
  ring

/-- Interaction information expressed via conditional mutual information given $X$:
$I_{2,\mathrm{int}}(X, Y \mid Z) = I_2(Y, Z \mid X) - I_2(Y, Z)$. -/
theorem pmfCoincidenceInteractionInfo_eq_cond_sub_right [Finite X] [Finite Y] [Finite Z]
    (p : PMF (X × Y × Z)) :
    pmfCoincidenceInteractionInfo p =
      pmfCondCoincidenceMutualInfo (p.map (fun t ↦ (t.2.1, t.2.2, t.1))) -
        pmfJointCoincidenceMutualInfo (p.map (fun t ↦ (t.2.1, t.2.2))) := by
  rw [pmfCoincidenceInteractionInfo_def, pmfCondCoincidenceMutualInfo_def,
    pmfJointCoincidenceMutualInfo_eq_sub_joint_entropy,
    pmfJointCoincidenceMutualInfo_eq_sub_joint_entropy,
    pmfJointCoincidenceMutualInfo_eq_sub_joint_entropy,
    pmfCoincidenceEntropy_map_assoc_prod, pmfCoincidenceEntropy_map_perm_yzx]
  simp only [PMF.map_comp, Function.comp_def]
  have hyx : pmfCoincidenceEntropy (p.map (fun t ↦ (t.2.1, t.1))) =
      pmfCoincidenceEntropy (p.map (fun t ↦ (t.1, t.2.1))) := by
    have hswap : p.map (fun t ↦ (t.2.1, t.1)) =
        (p.map (fun t ↦ (t.1, t.2.1))).map (Equiv.prodComm X Y) := by
      rw [PMF.map_comp]; rfl
    rw [hswap, pmfCoincidenceEntropy_def, pmfCoincidenceEntropy_def,
      pmfCoincidenceProb_map_equiv]
  have hzx : pmfCoincidenceEntropy (p.map (fun t ↦ (t.2.2, t.1))) =
      pmfCoincidenceEntropy (p.map (fun t ↦ (t.1, t.2.2))) := by
    have hswap : p.map (fun t ↦ (t.2.2, t.1)) =
        (p.map (fun t ↦ (t.1, t.2.2))).map (Equiv.prodComm X Z) := by
      rw [PMF.map_comp]; rfl
    rw [hswap, pmfCoincidenceEntropy_def, pmfCoincidenceEntropy_def,
      pmfCoincidenceProb_map_equiv]
  rw [hyx, hzx]
  ring

/-- Interaction information expressed as the change in mutual information between $X$ and $Y$
when conditioning on $Z$:
$I_{2,\mathrm{int}}(X, Y \mid Z) = I_2(X, Y \mid Z) - I_2(X, Y)$. -/
theorem pmfCoincidenceInteractionInfo_eq_cond_xy_sub_xy [Finite X] [Finite Y] [Finite Z]
    (p : PMF (X × Y × Z)) :
    pmfCoincidenceInteractionInfo p =
      pmfCondCoincidenceMutualInfo p -
        pmfJointCoincidenceMutualInfo (p.map (fun t ↦ (t.1, t.2.1))) := by
  rw [pmfCoincidenceInteractionInfo_def, pmfCondCoincidenceMutualInfo_def,
    pmfJointCoincidenceMutualInfo_eq_sub_joint_entropy,
    pmfJointCoincidenceMutualInfo_eq_sub_joint_entropy,
    pmfJointCoincidenceMutualInfo_eq_sub_joint_entropy,
    pmfJointCoincidenceMutualInfo_eq_sub_joint_entropy,
    pmfCoincidenceEntropy_map_assoc_prod]
  simp only [PMF.map_comp, Function.comp_def]
  ring

end ConditionalAndMutualInfo

section NearCoincidence

variable {X Y D : Type*}

/-- Near-coincidence probability at distance $\Delta$,
$p_C(p; \Delta) = \sum_{x, x'} p(x) p(x') \delta_{d(x, x'), \Delta}$. -/
def pmfNearCoincidenceProb [DecidableEq D] (p : PMF X) (d : X → X → D) (Δ : D) : ℝ :=
  ∑' x, ∑' x', if d x x' = Δ then (p x).toReal * (p x').toReal else 0

/-- Definitional unfolding of `pmfNearCoincidenceProb p d Δ`. -/
lemma pmfNearCoincidenceProb_def [DecidableEq D] (p : PMF X) (d : X → X → D) (Δ : D) :
    pmfNearCoincidenceProb p d Δ =
      ∑' x, ∑' x', if d x x' = Δ then (p x).toReal * (p x').toReal else 0 := rfl

/-- Finite-type sum formula for `pmfNearCoincidenceProb p d Δ`. -/
lemma pmfNearCoincidenceProb_fintype [Fintype X] [DecidableEq D]
    (p : PMF X) (d : X → X → D) (Δ : D) :
    pmfNearCoincidenceProb p d Δ =
      ∑ x, ∑ x', if d x x' = Δ then (p x).toReal * (p x').toReal else 0 := by
  rw [pmfNearCoincidenceProb_def, tsum_fintype]
  exact Finset.sum_congr rfl fun x _ ↦ tsum_fintype _

/-- Near-coincidence probability is nonnegative. -/
theorem pmfNearCoincidenceProb_nonneg [DecidableEq D] (p : PMF X) (d : X → X → D) (Δ : D) :
    0 ≤ pmfNearCoincidenceProb p d Δ := by
  rw [pmfNearCoincidenceProb_def]
  refine tsum_nonneg fun _ ↦ tsum_nonneg fun _ ↦ ?_
  split_ifs
  · exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  · exact le_rfl

/-- At distance $\Delta = 0$, for any distance function separating distinct points
($d(x, x') = 0 \iff x = x'$), near-coincidence probability reduces to exact coincidence
probability $p_C(p)$. -/
theorem pmfNearCoincidenceProb_zero_eq [Finite X] [Zero D] [DecidableEq D]
    (p : PMF X) (d : X → X → D) (hd : ∀ x x', d x x' = 0 ↔ x = x') :
    pmfNearCoincidenceProb p d 0 = pmfCoincidenceProb p := by
  classical
  have := Fintype.ofFinite X
  rw [pmfNearCoincidenceProb_fintype, pmfCoincidenceProb_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hinner : (∑ x' : X, if d x x' = 0 then (p x).toReal * (p x').toReal else 0) =
      ∑ x' : X, if x' = x then (p x).toReal * (p x').toReal else 0 := by
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    have hiff : d x x' = 0 ↔ x' = x := (hd x x').trans eq_comm
    simp [hiff]
  simp [hinner, sq]

/-- Near-coincidence probabilities across a finite distance codomain `D` sum to `1`. -/
theorem sum_pmfNearCoincidenceProb [Finite X] [Fintype D] [DecidableEq D]
    (p : PMF X) (d : X → X → D) :
    ∑ Δ, pmfNearCoincidenceProb p d Δ = 1 := by
  have := Fintype.ofFinite X
  have hsum : ∑ x : X, (p x).toReal = 1 := by
    have h1 := congrArg ENNReal.toReal p.tsum_coe
    rw [tsum_fintype, ENNReal.toReal_sum (fun x _ ↦ p.apply_ne_top x), ENNReal.toReal_one] at h1
    exact h1
  simp only [pmfNearCoincidenceProb_fintype]
  rw [Finset.sum_comm]
  have hswap2 : ∑ x : X, ∑ Δ : D, ∑ x' : X,
      (if d x x' = Δ then (p x).toReal * (p x').toReal else 0) =
      ∑ x : X, ∑ x' : X, ∑ Δ : D,
        (if d x x' = Δ then (p x).toReal * (p x').toReal else 0) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap2]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, hsum, mul_one]

/-- Near-coincidence entropy $H_2(p; \Delta) = -\log_2 p_C(p; \Delta)$ in bits. -/
def pmfNearCoincidenceEntropy [DecidableEq D] (p : PMF X) (d : X → X → D) (Δ : D) : ℝ :=
  -Real.logb 2 (pmfNearCoincidenceProb p d Δ)

/-- Definitional unfolding of `pmfNearCoincidenceEntropy p d Δ`. -/
lemma pmfNearCoincidenceEntropy_def [DecidableEq D] (p : PMF X) (d : X → X → D) (Δ : D) :
    pmfNearCoincidenceEntropy p d Δ = -Real.logb 2 (pmfNearCoincidenceProb p d Δ) := rfl

/-- Conditional near-coincidence probability
$p_C(X \mid Y; \Delta) = \sum_{y \in Y} \rho_2(y)\, p_C(X \mid y; \Delta)$. -/
def pmfCondNearCoincidenceProb [DecidableEq D]
    (pY : PMF Y) (pXgY : Y → PMF X) (d : X → X → D) (Δ : D) : ℝ :=
  ∑' y, renyiTwoWeight pY y * pmfNearCoincidenceProb (pXgY y) d Δ

/-- Definitional unfolding of `pmfCondNearCoincidenceProb pY pXgY d Δ`. -/
lemma pmfCondNearCoincidenceProb_def [DecidableEq D]
    (pY : PMF Y) (pXgY : Y → PMF X) (d : X → X → D) (Δ : D) :
    pmfCondNearCoincidenceProb pY pXgY d Δ =
      ∑' y, renyiTwoWeight pY y * pmfNearCoincidenceProb (pXgY y) d Δ := rfl

/-- Finite-type sum formula for `pmfCondNearCoincidenceProb pY pXgY d Δ`. -/
lemma pmfCondNearCoincidenceProb_fintype [Fintype Y] [DecidableEq D]
    (pY : PMF Y) (pXgY : Y → PMF X) (d : X → X → D) (Δ : D) :
    pmfCondNearCoincidenceProb pY pXgY d Δ =
      ∑ y, renyiTwoWeight pY y * pmfNearCoincidenceProb (pXgY y) d Δ := by
  rw [pmfCondNearCoincidenceProb_def, tsum_fintype]

/-- Conditional near-coincidence entropy
$H_2(X \mid Y; \Delta) = -\log_2 p_C(X \mid Y; \Delta)$ in bits. -/
def pmfCondNearCoincidenceEntropy [DecidableEq D]
    (pY : PMF Y) (pXgY : Y → PMF X) (d : X → X → D) (Δ : D) : ℝ :=
  -Real.logb 2 (pmfCondNearCoincidenceProb pY pXgY d Δ)

/-- Definitional unfolding of `pmfCondNearCoincidenceEntropy pY pXgY d Δ`. -/
lemma pmfCondNearCoincidenceEntropy_def [DecidableEq D]
    (pY : PMF Y) (pXgY : Y → PMF X) (d : X → X → D) (Δ : D) :
    pmfCondNearCoincidenceEntropy pY pXgY d Δ =
      -Real.logb 2 (pmfCondNearCoincidenceProb pY pXgY d Δ) := rfl

/-- Near-coincidence mutual information
$I_2(\Delta_{X, X'}, Y) = H_2(X; \Delta) - H_2(X \mid Y; \Delta)$ in bits. -/
def pmfNearCoincidenceMutualInfo [DecidableEq D]
    (pX : PMF X) (pY : PMF Y) (pXgY : Y → PMF X) (d : X → X → D) (Δ : D) : ℝ :=
  pmfNearCoincidenceEntropy pX d Δ - pmfCondNearCoincidenceEntropy pY pXgY d Δ

/-- Definitional unfolding of `pmfNearCoincidenceMutualInfo pX pY pXgY d Δ`. -/
lemma pmfNearCoincidenceMutualInfo_def [DecidableEq D]
    (pX : PMF X) (pY : PMF Y) (pXgY : Y → PMF X) (d : X → X → D) (Δ : D) :
    pmfNearCoincidenceMutualInfo pX pY pXgY d Δ =
      pmfNearCoincidenceEntropy pX d Δ - pmfCondNearCoincidenceEntropy pY pXgY d Δ := rfl

/-- Log-ratio form of near-coincidence mutual information under positive coincidence
probabilities. -/
theorem pmfNearCoincidenceMutualInfo_eq_logb_div [DecidableEq D]
    (pX : PMF X) (pY : PMF Y) (pXgY : Y → PMF X) (d : X → X → D) (Δ : D)
    (hX : 0 < pmfNearCoincidenceProb pX d Δ) (hXY : 0 < pmfCondNearCoincidenceProb pY pXgY d Δ) :
    pmfNearCoincidenceMutualInfo pX pY pXgY d Δ =
      Real.logb 2 (pmfCondNearCoincidenceProb pY pXgY d Δ / pmfNearCoincidenceProb pX d Δ) := by
  rw [pmfNearCoincidenceMutualInfo_def, pmfNearCoincidenceEntropy_def,
    pmfCondNearCoincidenceEntropy_def, Real.logb_div hXY.ne' hX.ne']
  ring

end NearCoincidence

end InformationTheory
