module

public import PaperLib.Combinatorics.BooleanFunction.ProductMeasure

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# $p$-Biased Conditional Expectations, Cylinder Restrictions, and Discrete Poincaré Inequality

Expectation, variance, and conditional expectation operators under the $p$-biased product measure
$\mu_p$ on finite subsets `Finset X` of a finite ground type $X$, together with discrete Jensen
exponential moment bounds under conditioning, discrete coordinate derivatives, cylinder-event
restrictions to unclaimed coordinate subtypes, exact conditional coordinate gain/loss identities,
and the $p$-biased discrete Poincaré inequality.

## Main declarations

- `BooleanFunction.pBiasedExpect`, `BooleanFunction.pBiasedExpect_def`,
  `BooleanFunction.pBiasedExpect_indicator`, `BooleanFunction.pBiasedExpect_prod`,
  `BooleanFunction.pBiasedExpect_exp_card_inter`
- `BooleanFunction.pBiasedVar`, `BooleanFunction.pBiasedVar_def`,
  `BooleanFunction.pBiasedVar_eq_expect_sq_sub_sq`, `BooleanFunction.pBiasedVar_indicator`
- `BooleanFunction.pBiasedCondExpect`, `BooleanFunction.pBiasedCondExpect_def`,
  `BooleanFunction.pBiasedCondExpect_indicator`, `BooleanFunction.pBiasedCondExpect_le_div`,
  `BooleanFunction.exp_pBiasedCondExpect_le`, `BooleanFunction.pBiasedCondExpect_card_inter_le`
- `BooleanFunction.discreteDeriv`, `BooleanFunction.discreteDeriv_def`,
  `BooleanFunction.discreteDeriv_nonneg_of_isUpperSet`,
  `BooleanFunction.discreteDeriv_eq_indicator_of_isUpperSet`,
  `BooleanFunction.pBiasedExpect_discreteDeriv_eq_pBiasedCoordInf`
- `BooleanFunction.cylinderEvent`, `BooleanFunction.cylinderEvent_def`,
  `BooleanFunction.mem_cylinderEvent_iff`, `BooleanFunction.pBiasedMeasure_cylinderEvent`,
  `BooleanFunction.pBiasedMeasure_inter_cylinderEvent_eq`,
  `BooleanFunction.pBiasedCondExpect_cylinderEvent_indicator_eq_pBiasedMeasure_subtype`
- `BooleanFunction.pBiasedCondExpect_insert_sub_eq`,
  `BooleanFunction.pBiasedMeasure_sub_pBiasedCondExpect_notMem_eq`,
  `BooleanFunction.pBiasedCondExpect_cylinder_insert_sub_eq`,
  `BooleanFunction.pBiasedCondExpect_cylinder_sub_insert_zero_eq`
- `BooleanFunction.pBiasedMeasure_mul_one_sub_le_pBiasedTotalInf`,
  `BooleanFunction.pBiasedVar_indicator_le_pBiasedTotalInf`
- `BooleanFunction.exists_pBiasedPoincare_eq_fin_two`,
  `BooleanFunction.exists_pBiasedPoincare_strict_fin_two`,
  `BooleanFunction.exists_mem_cylinderEvent_fin_two`,
  `BooleanFunction.exists_notMem_cylinderEvent_fin_two`

## References

* Rajko Nenadov, *Probabilistic and game thresholds*, arXiv:2610.30730 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section
noncomputable section

namespace BooleanFunction

/-! ### Expectation, Variance, and Conditional Expectation under $\mu_p$ -/

section PBiasedExpectAndVar
variable {X : Type*} [Fintype X]

/-- The $p$-biased expectation $\mathbb{E}_p[g] := \sum_{A \subseteq X} w_p(A)\, g(A)$. -/
def pBiasedExpect (p : ℝ) (g : Finset X → ℝ) : ℝ :=
  ∑ A : Finset X, pBiasedWeight p A * g A

/-- Definitional unfolding of `BooleanFunction.pBiasedExpect`. -/
lemma pBiasedExpect_def (p : ℝ) (g : Finset X → ℝ) :
    pBiasedExpect p g = ∑ A : Finset X, pBiasedWeight p A * g A := rfl

@[simp, grind =] lemma pBiasedExpect_zero (p : ℝ) :
    pBiasedExpect (X := X) p (fun _ ↦ 0) = 0 := by simp [pBiasedExpect_def]

@[simp] lemma pBiasedExpect_const (p c : ℝ) :
    pBiasedExpect (X := X) p (fun _ ↦ c) = c := by
  rw [pBiasedExpect_def, ← Finset.sum_mul, sum_pBiasedWeight_eq_one, one_mul]

/-- Linearity of `BooleanFunction.pBiasedExpect` under addition. -/
lemma pBiasedExpect_add (p : ℝ) (g h : Finset X → ℝ) :
    pBiasedExpect p (fun A ↦ g A + h A) = pBiasedExpect p g + pBiasedExpect p h := by
  simp only [pBiasedExpect_def, mul_add, Finset.sum_add_distrib]

/-- Linearity of `BooleanFunction.pBiasedExpect` under subtraction. -/
lemma pBiasedExpect_sub (p : ℝ) (g h : Finset X → ℝ) :
    pBiasedExpect p (fun A ↦ g A - h A) = pBiasedExpect p g - pBiasedExpect p h := by
  simp only [pBiasedExpect_def, mul_sub, Finset.sum_sub_distrib]

/-- Homogeneity of `BooleanFunction.pBiasedExpect` under left scalar multiplication. -/
lemma pBiasedExpect_mul_left (p c : ℝ) (g : Finset X → ℝ) :
    pBiasedExpect p (fun A ↦ c * g A) = c * pBiasedExpect p g := by
  simp only [pBiasedExpect_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Linearity of `BooleanFunction.pBiasedExpect` over finite sums. -/
lemma pBiasedExpect_sum {ι : Type*} (s : Finset ι) (p : ℝ) (f : ι → Finset X → ℝ) :
    pBiasedExpect p (fun A ↦ ∑ i ∈ s, f i A) = ∑ i ∈ s, pBiasedExpect p (f i) := by
  simp only [pBiasedExpect_def, Finset.mul_sum]; exact Finset.sum_comm

/-- Congruence of `BooleanFunction.pBiasedExpect` for pointwise equal functions. -/
lemma pBiasedExpect_congr {p : ℝ} {g h : Finset X → ℝ} (hgh : ∀ A, g A = h A) :
    pBiasedExpect p g = pBiasedExpect p h := Finset.sum_congr rfl fun A _ ↦ by rw [hgh A]

/-- Nonnegativity of `BooleanFunction.pBiasedExpect` for $p \in [0, 1]$ and nonnegative $g$. -/
lemma pBiasedExpect_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {g : Finset X → ℝ}
    (hg : ∀ A, 0 ≤ g A) : 0 ≤ pBiasedExpect p g :=
  Finset.sum_nonneg fun A _ ↦ mul_nonneg (pBiasedWeight_nonneg hp A) (hg A)

/-- Monotonicity of `BooleanFunction.pBiasedExpect` for $p \in [0, 1]$. -/
lemma pBiasedExpect_mono {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {g h : Finset X → ℝ}
    (hgh : ∀ A, g A ≤ h A) : pBiasedExpect p g ≤ pBiasedExpect p h :=
  Finset.sum_le_sum fun A _ ↦ mul_le_mul_of_nonneg_left (hgh A) (pBiasedWeight_nonneg hp A)

/-- Expectation of a set-family indicator equals its $p$-biased measure. -/
lemma pBiasedExpect_indicator (p : ℝ) (ℱ : Set (Finset X)) [DecidablePred (· ∈ ℱ)] :
    pBiasedExpect p (fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0) = pBiasedMeasure p ℱ := by
  rw [pBiasedExpect_def, pBiasedMeasure_def]
  exact Finset.sum_congr rfl fun A _ ↦ by by_cases hA : A ∈ ℱ <;> simp [hA]

private lemma pBiasedWeight_eq_prod [DecidableEq X] (p : ℝ) (A : Finset X) :
    pBiasedWeight p A = ∏ x : X, if x ∈ A then p else 1 - p := by
  rw [pBiasedWeight_def, Finset.prod_ite, Finset.prod_const, Finset.prod_const,
    show Finset.univ.filter (· ∈ A) = A by ext x; simp,
    show Finset.univ.filter (· ∉ A) = Finset.univ \ A by ext x; simp,
    Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]

/-- Product-expectation identity under the $p$-biased product distribution on `Finset X`. -/
theorem pBiasedExpect_prod [DecidableEq X] (p : ℝ) (a b : X → ℝ) :
    pBiasedExpect p (fun A ↦ ∏ x : X, if x ∈ A then a x else b x) =
      ∏ x : X, (p * a x + (1 - p) * b x) := by
  rw [pBiasedExpect_def, Finset.prod_add, ← Finset.powerset_univ]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [pBiasedWeight_eq_prod, ← Finset.prod_mul_distrib,
    show (∏ x : X, (if x ∈ A then p else 1 - p) * (if x ∈ A then a x else b x)) =
        ∏ x : X, if x ∈ A then p * a x else (1 - p) * b x from
      Finset.prod_congr rfl fun x _ ↦ by by_cases hx : x ∈ A <;> simp [hx],
    Finset.prod_ite,
    show Finset.univ.filter (· ∈ A) = A by ext x; simp,
    show Finset.univ.filter (· ∉ A) = Finset.univ \ A by ext x; simp]

/-- Exponential moment generating function of $|A \cap C|$ under $\mu_p$:
$\mathbb{E}_p[e^{|A \cap C|}] = (1 + (e - 1) p)^{|C|}$. -/
theorem pBiasedExpect_exp_card_inter [DecidableEq X] (p : ℝ) (C : Finset X) :
    pBiasedExpect p (fun A ↦ Real.exp ((A ∩ C).card : ℝ)) =
      (1 + (Real.exp 1 - 1) * p) ^ C.card := by
  have hPt : ∀ A : Finset X, Real.exp ((A ∩ C).card : ℝ) =
      ∏ x : X, if x ∈ A then (if x ∈ C then Real.exp 1 else 1) else 1 := fun A ↦ by
    rw [show Real.exp ((A ∩ C).card : ℝ) = ∏ _x ∈ A ∩ C, Real.exp 1 by
        rw [Finset.prod_const, ← Real.exp_natCast_mul, mul_one],
      show (∏ x : X, if x ∈ A then (if x ∈ C then Real.exp 1 else 1) else 1) =
          ∏ x : X, if x ∈ A ∧ x ∈ C then Real.exp 1 else 1 from
        Finset.prod_congr rfl fun x _ ↦ by
          by_cases hxA : x ∈ A <;> by_cases hxC : x ∈ C <;> simp [hxA, hxC],
      Finset.prod_ite, Finset.prod_const_one, mul_one,
      show (Finset.univ.filter fun x : X ↦ x ∈ A ∧ x ∈ C) = A ∩ C by ext x; simp]
  rw [pBiasedExpect_congr hPt, pBiasedExpect_prod,
    show (∏ x : X, (p * (if x ∈ C then Real.exp 1 else 1) + (1 - p) * 1)) =
        ∏ x : X, if x ∈ C then 1 + (Real.exp 1 - 1) * p else 1 from
      Finset.prod_congr rfl fun x _ ↦ by by_cases hxC : x ∈ C <;> simp [hxC]; ring,
    Finset.prod_ite, Finset.prod_const_one, mul_one,
    show Finset.univ.filter (· ∈ C) = C by ext x; simp, Finset.prod_const]

/-- The $p$-biased variance $\mathrm{Var}_p(g) := \mathbb{E}_p[(g - \mathbb{E}_p[g])^2]$. -/
def pBiasedVar (p : ℝ) (g : Finset X → ℝ) : ℝ :=
  pBiasedExpect p (fun A ↦ (g A - pBiasedExpect p g) ^ 2)

/-- Definitional unfolding of `BooleanFunction.pBiasedVar`. -/
lemma pBiasedVar_def (p : ℝ) (g : Finset X → ℝ) :
    pBiasedVar p g = pBiasedExpect p (fun A ↦ (g A - pBiasedExpect p g) ^ 2) := rfl

/-- Variance expansion identity: $\mathrm{Var}_p(g) = \mathbb{E}_p[g^2] - (\mathbb{E}_p[g])^2$. -/
lemma pBiasedVar_eq_expect_sq_sub_sq (p : ℝ) (g : Finset X → ℝ) :
    pBiasedVar p g = pBiasedExpect p (fun A ↦ (g A) ^ 2) - (pBiasedExpect p g) ^ 2 := by
  set μ : ℝ := pBiasedExpect p g
  rw [pBiasedVar_def, pBiasedExpect_congr (fun A ↦ show (g A - μ) ^ 2 =
      (g A) ^ 2 - 2 * μ * g A + μ ^ 2 by ring),
    pBiasedExpect_add, pBiasedExpect_sub, pBiasedExpect_mul_left, pBiasedExpect_const]; ring

/-- Nonnegativity of `BooleanFunction.pBiasedVar` for $p \in [0, 1]$. -/
lemma pBiasedVar_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (g : Finset X → ℝ) :
    0 ≤ pBiasedVar p g := pBiasedExpect_nonneg hp fun _ ↦ sq_nonneg _

/-- Variance of a set-family indicator:
$\mathrm{Var}_p(\mathbf{1}_{\mathcal{F}}) = \mu_p(\mathcal{F})(1 - \mu_p(\mathcal{F}))$. -/
lemma pBiasedVar_indicator (p : ℝ) (ℱ : Set (Finset X)) [DecidablePred (· ∈ ℱ)] :
    pBiasedVar p (fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0) =
      pBiasedMeasure p ℱ * (1 - pBiasedMeasure p ℱ) := by
  rw [pBiasedVar_eq_expect_sq_sub_sq, pBiasedExpect_indicator,
    show pBiasedExpect p (fun A ↦ (if A ∈ ℱ then (1 : ℝ) else 0) ^ 2) = pBiasedMeasure p ℱ by
      rw [← pBiasedExpect_indicator p ℱ]
      exact pBiasedExpect_congr fun A ↦ by by_cases hA : A ∈ ℱ <;> simp [hA]]; ring

/-- The $p$-biased conditional expectation
$\mathbb{E}_p[g \mid \mathcal{E}] := \mathbb{E}_p[g \cdot \mathbf{1}_{\mathcal{E}}] /
\mu_p(\mathcal{E})$. -/
def pBiasedCondExpect (p : ℝ) (ℰ : Set (Finset X)) (g : Finset X → ℝ) : ℝ :=
  by classical exact pBiasedExpect p (fun A ↦ if A ∈ ℰ then g A else 0) / pBiasedMeasure p ℰ

/-- Definitional unfolding of `BooleanFunction.pBiasedCondExpect` for any decidable predicate on
$\mathcal{E}$. -/
lemma pBiasedCondExpect_def (p : ℝ) (ℰ : Set (Finset X)) [DecidablePred (· ∈ ℰ)]
    (g : Finset X → ℝ) :
    pBiasedCondExpect p ℰ g =
      pBiasedExpect p (fun A ↦ if A ∈ ℰ then g A else 0) / pBiasedMeasure p ℰ := by
  simp only [pBiasedCondExpect]
  exact congrArg (· / _) <| pBiasedExpect_congr fun A ↦ by by_cases hA : A ∈ ℰ <;> simp [hA]

@[simp, grind =] lemma pBiasedCondExpect_zero (p : ℝ) (ℰ : Set (Finset X)) :
    pBiasedCondExpect p ℰ (fun _ ↦ 0) = 0 := by classical rw [pBiasedCondExpect_def]; simp

/-- Conditional expectation of a constant $c$ given a nonzero-measure event $\mathcal{E}$ is $c$. -/
lemma pBiasedCondExpect_const {p : ℝ} {ℰ : Set (Finset X)} (hℰ : pBiasedMeasure p ℰ ≠ 0)
    (c : ℝ) : pBiasedCondExpect p ℰ (fun _ ↦ c) = c := by
  classical
  rw [pBiasedCondExpect_def,
    pBiasedExpect_congr (h := fun A ↦ c * if A ∈ ℰ then (1 : ℝ) else 0)
      (fun A ↦ by by_cases hA : A ∈ ℰ <;> simp [hA]),
    pBiasedExpect_mul_left, pBiasedExpect_indicator, mul_div_cancel_right₀ c hℰ]

/-- Linearity of `BooleanFunction.pBiasedCondExpect` under addition. -/
lemma pBiasedCondExpect_add (p : ℝ) (ℰ : Set (Finset X)) (g h : Finset X → ℝ) :
    pBiasedCondExpect p ℰ (fun A ↦ g A + h A) =
      pBiasedCondExpect p ℰ g + pBiasedCondExpect p ℰ h := by
  classical
  rw [pBiasedCondExpect_def, pBiasedCondExpect_def, pBiasedCondExpect_def, ← add_div,
    ← pBiasedExpect_add]
  exact congrArg (· / _) <| pBiasedExpect_congr fun A ↦ by by_cases hA : A ∈ ℰ <;> simp [hA]

/-- Linearity of `BooleanFunction.pBiasedCondExpect` under subtraction. -/
lemma pBiasedCondExpect_sub (p : ℝ) (ℰ : Set (Finset X)) (g h : Finset X → ℝ) :
    pBiasedCondExpect p ℰ (fun A ↦ g A - h A) =
      pBiasedCondExpect p ℰ g - pBiasedCondExpect p ℰ h := by
  classical
  rw [pBiasedCondExpect_def, pBiasedCondExpect_def, pBiasedCondExpect_def, ← sub_div,
    ← pBiasedExpect_sub]
  exact congrArg (· / _) <| pBiasedExpect_congr fun A ↦ by by_cases hA : A ∈ ℰ <;> simp [hA]

/-- Homogeneity of `BooleanFunction.pBiasedCondExpect` under left scalar multiplication. -/
lemma pBiasedCondExpect_mul_left (p c : ℝ) (ℰ : Set (Finset X)) (g : Finset X → ℝ) :
    pBiasedCondExpect p ℰ (fun A ↦ c * g A) = c * pBiasedCondExpect p ℰ g := by
  classical
  rw [pBiasedCondExpect_def, pBiasedCondExpect_def, ← mul_div_assoc, ← pBiasedExpect_mul_left]
  exact congrArg (· / _) <| pBiasedExpect_congr fun A ↦ by by_cases hA : A ∈ ℰ <;> simp [hA]

/-- Linearity of `BooleanFunction.pBiasedCondExpect` over finite sums. -/
lemma pBiasedCondExpect_sum {ι : Type*} (s : Finset ι) (p : ℝ) (ℰ : Set (Finset X))
    (f : ι → Finset X → ℝ) :
    pBiasedCondExpect p ℰ (fun A ↦ ∑ i ∈ s, f i A) =
      ∑ i ∈ s, pBiasedCondExpect p ℰ (f i) := by
  classical
  rw [pBiasedCondExpect_def,
    show (∑ i ∈ s, pBiasedCondExpect p ℰ (f i)) =
        (∑ i ∈ s, pBiasedExpect p (fun A ↦ if A ∈ ℰ then f i A else 0)) / pBiasedMeasure p ℰ by
      rw [div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [pBiasedCondExpect_def, div_eq_mul_inv],
    ← pBiasedExpect_sum]
  exact congrArg (· / _) <| pBiasedExpect_congr fun A ↦ by by_cases hA : A ∈ ℰ <;> simp [hA]

/-- Congruence of `BooleanFunction.pBiasedCondExpect` for functions agreeing on $\mathcal{E}$. -/
lemma pBiasedCondExpect_congr {p : ℝ} {ℰ : Set (Finset X)} {g h : Finset X → ℝ}
    (hgh : ∀ A ∈ ℰ, g A = h A) : pBiasedCondExpect p ℰ g = pBiasedCondExpect p ℰ h := by
  classical
  rw [pBiasedCondExpect_def, pBiasedCondExpect_def]
  exact congrArg (· / _) <| pBiasedExpect_congr fun A ↦ by by_cases hA : A ∈ ℰ <;> simp [hA, hgh]

/-- Nonnegativity of `BooleanFunction.pBiasedCondExpect` for $p \in [0, 1]$ and nonnegative $g$. -/
lemma pBiasedCondExpect_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {ℰ : Set (Finset X)}
    {g : Finset X → ℝ} (hg : ∀ A ∈ ℰ, 0 ≤ g A) : 0 ≤ pBiasedCondExpect p ℰ g := by
  classical
  rw [pBiasedCondExpect_def]
  exact div_nonneg (pBiasedExpect_nonneg hp fun A ↦ by split_ifs with hA; exacts [hg A hA, le_rfl])
    (pBiasedMeasure_nonneg hp ℰ)

/-- Monotonicity of `BooleanFunction.pBiasedCondExpect` for $p \in [0, 1]$. -/
lemma pBiasedCondExpect_mono {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {ℰ : Set (Finset X)}
    {g h : Finset X → ℝ} (hgh : ∀ A ∈ ℰ, g A ≤ h A) :
    pBiasedCondExpect p ℰ g ≤ pBiasedCondExpect p ℰ h := by
  classical
  rw [pBiasedCondExpect_def, pBiasedCondExpect_def]
  exact div_le_div_of_nonneg_right
    (pBiasedExpect_mono hp fun A ↦ by split_ifs with hA; exacts [hgh A hA, le_rfl])
    (pBiasedMeasure_nonneg hp ℰ)

/-- Conditional expectation of an indicator equals the conditional probability
$\mu_p(\mathcal{F} \cap \mathcal{E}) / \mu_p(\mathcal{E})$. -/
lemma pBiasedCondExpect_indicator (p : ℝ) (ℰ ℱ : Set (Finset X)) [DecidablePred (· ∈ ℱ)] :
    pBiasedCondExpect p ℰ (fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0) =
      pBiasedMeasure p (ℱ ∩ ℰ) / pBiasedMeasure p ℰ := by
  classical
  rw [pBiasedCondExpect_def, ← pBiasedExpect_indicator p (ℱ ∩ ℰ)]
  exact congrArg (· / _) <| pBiasedExpect_congr fun A ↦ by
    by_cases hF : A ∈ ℱ <;> by_cases hE : A ∈ ℰ <;> simp [hF, hE]

/-- Conditioning on `Set.univ` reduces `BooleanFunction.pBiasedCondExpect` to
`BooleanFunction.pBiasedExpect`. -/
@[simp, grind =] lemma pBiasedCondExpect_univ (p : ℝ) (g : Finset X → ℝ) :
    pBiasedCondExpect p Set.univ g = pBiasedExpect p g := by
  classical rw [pBiasedCondExpect_def]; simp

/-- Conditioning upper bound for nonnegative functions:
$\mathbb{E}_p[g \mid \mathcal{E}] \le \mathbb{E}_p[g] / \mu_p(\mathcal{E})$. -/
theorem pBiasedCondExpect_le_div {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {ℰ : Set (Finset X)}
    (hℰ : 0 < pBiasedMeasure p ℰ) {g : Finset X → ℝ} (hg : ∀ A, 0 ≤ g A) :
    pBiasedCondExpect p ℰ g ≤ pBiasedExpect p g / pBiasedMeasure p ℰ := by
  classical
  rw [pBiasedCondExpect_def]
  exact div_le_div_of_nonneg_right
    (pBiasedExpect_mono hp fun A ↦ by by_cases hA : A ∈ ℰ <;> simp [hA, hg A]) hℰ.le

/-- Discrete Jensen's inequality for `Real.exp` under `BooleanFunction.pBiasedCondExpect`. -/
theorem exp_pBiasedCondExpect_le {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {ℰ : Set (Finset X)}
    (hℰ : 0 < pBiasedMeasure p ℰ) (g : Finset X → ℝ) :
    Real.exp (pBiasedCondExpect p ℰ g) ≤ pBiasedCondExpect p ℰ (fun A ↦ Real.exp (g A)) := by
  classical
  let w : Finset X → ℝ := fun A ↦ if A ∈ ℰ then pBiasedWeight p A / pBiasedMeasure p ℰ else 0
  have hw0 : ∀ A ∈ (Finset.univ : Finset (Finset X)), 0 ≤ w A := fun A _ ↦ by
    by_cases hA : A ∈ ℰ
    · simp only [w, hA, ↓reduceIte]; exact div_nonneg (pBiasedWeight_nonneg hp A) hℰ.le
    · simp [w, hA]
  have hw1 : ∑ A : Finset X, w A = 1 := by
    have hSum : (∑ A : Finset X, w A) =
        (∑ A : Finset X, if A ∈ ℰ then pBiasedWeight p A else 0) * (pBiasedMeasure p ℰ)⁻¹ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun A _ ↦ by by_cases hA : A ∈ ℰ <;> simp [w, hA, div_eq_mul_inv]
    rw [hSum, ← pBiasedMeasure_def p ℰ, mul_inv_cancel₀ hℰ.ne']
  have hCond : ∀ h : Finset X → ℝ, ∑ A : Finset X, w A * h A = pBiasedCondExpect p ℰ h := fun h ↦ by
    rw [pBiasedCondExpect_def, pBiasedExpect_def, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun A _ ↦ by
      by_cases hA : A ∈ ℰ
      · simp only [w, hA, ↓reduceIte, div_eq_mul_inv]; ring
      · simp [w, hA]
  simpa only [smul_eq_mul, hCond g, hCond (fun A ↦ Real.exp (g A))] using
    convexOn_exp.map_sum_le (t := Finset.univ) (w := w) (p := g) hw0 hw1 (fun _ _ ↦ Set.mem_univ _)

/-- Exponential-moment conditional subset-size bound: for $p \in [0, 1]$, $C \subseteq X$, and
$\mu_p(\mathcal{E}) > 0$,
$\mathbb{E}_p[|A \cap C| \mid \mathcal{E}] \le \log(1 / \mu_p(\mathcal{E})) + (e - 1)|C|p$. -/
theorem pBiasedCondExpect_card_inter_le [DecidableEq X] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (C : Finset X) {ℰ : Set (Finset X)} (hℰ : 0 < pBiasedMeasure p ℰ) :
    pBiasedCondExpect p ℰ (fun A ↦ ((A ∩ C).card : ℝ)) ≤
      Real.log (1 / pBiasedMeasure p ℰ) + (Real.exp 1 - 1) * (C.card : ℝ) * p := by
  have hExp1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hBasePos : 0 < 1 + (Real.exp 1 - 1) * p := by nlinarith [hp.1]
  have hExpLe : Real.exp (pBiasedCondExpect p ℰ (fun A ↦ ((A ∩ C).card : ℝ))) ≤
      (1 / pBiasedMeasure p ℰ) * (1 + (Real.exp 1 - 1) * p) ^ C.card :=
    calc Real.exp (pBiasedCondExpect p ℰ (fun A ↦ ((A ∩ C).card : ℝ)))
        ≤ pBiasedCondExpect p ℰ (fun A ↦ Real.exp ((A ∩ C).card : ℝ)) :=
          exp_pBiasedCondExpect_le hp hℰ _
      _ ≤ pBiasedExpect p (fun A ↦ Real.exp ((A ∩ C).card : ℝ)) / pBiasedMeasure p ℰ :=
          pBiasedCondExpect_le_div hp hℰ fun _ ↦ (Real.exp_pos _).le
      _ = (1 / pBiasedMeasure p ℰ) * (1 + (Real.exp 1 - 1) * p) ^ C.card := by
          rw [pBiasedExpect_exp_card_inter]; ring
  have hLogLe := Real.log_le_log (Real.exp_pos _) hExpLe
  rw [Real.log_exp, Real.log_mul (one_div_pos.mpr hℰ).ne' (pow_pos hBasePos _).ne',
    Real.log_pow] at hLogLe
  have hLogBound : Real.log (1 + (Real.exp 1 - 1) * p) ≤ (Real.exp 1 - 1) * p := by
    linarith [Real.log_le_sub_one_of_pos hBasePos]
  have hCardMul := mul_le_mul_of_nonneg_left hLogBound (Nat.cast_nonneg C.card)
  linarith
end PBiasedExpectAndVar

/-! ### Discrete Derivatives, Cylinder Events, and Coordinate-Conditioning Identities -/

section DiscreteDerivAndCylinder
variable {X : Type*}

/-- The discrete coordinate derivative
$(D_x \mathcal{F})(A) := \mathbf{1}_{A \cup \{x\} \in \mathcal{F}} -
\mathbf{1}_{A \setminus \{x\} \in \mathcal{F}}$. -/
def discreteDeriv (x : X) (ℱ : Set (Finset X)) (A : Finset X) : ℝ :=
  by classical exact (if insert x A ∈ ℱ then (1 : ℝ) else 0) -
    (if A.erase x ∈ ℱ then (1 : ℝ) else 0)

/-- Definitional unfolding of `BooleanFunction.discreteDeriv`. -/
lemma discreteDeriv_def [DecidableEq X] (x : X) (ℱ : Set (Finset X)) [DecidablePred (· ∈ ℱ)]
    (A : Finset X) :
    discreteDeriv x ℱ A =
      (if insert x A ∈ ℱ then (1 : ℝ) else 0) - (if A.erase x ∈ ℱ then (1 : ℝ) else 0) := by
  simp only [discreteDeriv]; congr 1 <;> convert rfl

/-- The discrete derivative of an upper set is everywhere nonnegative. -/
lemma discreteDeriv_nonneg_of_isUpperSet {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ)
    (x : X) (A : Finset X) : 0 ≤ discreteDeriv x ℱ A := by
  classical
  rw [discreteDeriv_def]
  by_cases hE : A.erase x ∈ ℱ
  · simp [hE, hℱ ((Finset.erase_subset x A).trans (Finset.subset_insert x A)) hE]
  · by_cases hI : insert x A ∈ ℱ <;> simp [hE, hI]

/-- For an upper set $\mathcal{F}$, the discrete derivative equals the indicator of pivotality at
coordinate $x$. -/
lemma discreteDeriv_eq_indicator_of_isUpperSet [DecidableEq X] {ℱ : Set (Finset X)}
    (hℱ : IsUpperSet ℱ) (x : X) [DecidablePred (· ∈ ℱ)] (A : Finset X) :
    discreteDeriv x ℱ A = if insert x A ∈ ℱ ∧ A.erase x ∉ ℱ then (1 : ℝ) else 0 := by
  rw [discreteDeriv_def]
  by_cases hE : A.erase x ∈ ℱ
  · simp [hE, hℱ ((Finset.erase_subset x A).trans (Finset.subset_insert x A)) hE]
  · by_cases hI : insert x A ∈ ℱ <;> simp [hE, hI]

/-- For an upper set $\mathcal{F}$, $\mathbb{E}_p[D_x \mathcal{F}] =
\mathrm{Inf}_x^{(p)}(\mathcal{F})$. -/
lemma pBiasedExpect_discreteDeriv_eq_pBiasedCoordInf [Fintype X] {ℱ : Set (Finset X)}
    (hℱ : IsUpperSet ℱ) (p : ℝ) (x : X) :
    pBiasedExpect p (discreteDeriv x ℱ) = pBiasedCoordInf p x ℱ := by
  classical
  rw [pBiasedCoordInf_upperSet_eq hℱ, ← pBiasedExpect_indicator]
  exact pBiasedExpect_congr fun A ↦ discreteDeriv_eq_indicator_of_isUpperSet hℱ x A

/-- The cylinder event $\{A \subseteq X \mid S \subseteq A \text{ and } \mathrm{Disjoint}\ D\ A\}$
fixing coordinates in $S$ to $1$ and coordinates in $D$ to $0$. -/
def cylinderEvent (S D : Finset X) : Set (Finset X) := {A : Finset X | S ⊆ A ∧ Disjoint D A}

/-- Definitional unfolding of `BooleanFunction.cylinderEvent`. -/
lemma cylinderEvent_def (S D : Finset X) :
    cylinderEvent S D = {A : Finset X | S ⊆ A ∧ Disjoint D A} := rfl

@[simp, grind =] lemma mem_cylinderEvent_iff {S D A : Finset X} :
    A ∈ cylinderEvent S D ↔ S ⊆ A ∧ Disjoint D A := Iff.rfl

@[simp, grind =] lemma cylinderEvent_empty_empty :
    cylinderEvent (∅ : Finset X) ∅ = Set.univ := by ext A; simp

private def cylinderSubtypeEquiv [DecidableEq X] {S D : Finset X} (hSD : Disjoint S D) :
    Finset {x : X // x ∉ S ∪ D} ≃ {A : Finset X // A ∈ cylinderEvent S D} where
  toFun T := ⟨S ∪ T.map (Function.Embedding.subtype _), by
    refine ⟨Finset.subset_union_left, Finset.disjoint_union_right.mpr ⟨hSD.symm, ?_⟩⟩
    rw [Finset.disjoint_left]
    intro x hxD hxT
    obtain ⟨⟨_, hy⟩, _, rfl⟩ := Finset.mem_map.mp hxT
    exact hy (Finset.mem_union_right S hxD)⟩
  invFun A := A.val.subtype (fun x : X ↦ x ∉ S ∪ D)
  left_inv T := by
    ext ⟨x, hx⟩
    simp [show x ∉ S from fun h ↦ hx (Finset.mem_union_left D h),
      show x ∉ D from fun h ↦ hx (Finset.mem_union_right S h)]
  right_inv A := by
    apply Subtype.ext; ext x
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_subtype,
      Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right]
    by_cases hxS : x ∈ S
    · simp [hxS, A.property.1 hxS]
    · by_cases hxD : x ∈ D
      · simp [hxS, hxD, Finset.disjoint_left.mp A.property.2 hxD]
      · simp [hxS, hxD]

private lemma pBiasedWeight_union_subtype [Fintype X] [DecidableEq X] (p : ℝ)
    {S D : Finset X} (hSD : Disjoint S D) (T : Finset {x : X // x ∉ S ∪ D}) :
    pBiasedWeight p (S ∪ T.map (Function.Embedding.subtype _)) =
      p ^ S.card * (1 - p) ^ D.card * pBiasedWeight p T := by
  have hDisjST : Disjoint S (T.map (Function.Embedding.subtype _)) := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    obtain ⟨⟨_, hy⟩, _, rfl⟩ := Finset.mem_map.mp hxT
    exact hy (Finset.mem_union_left D hxS)
  have hCardUnion : (S ∪ T.map (Function.Embedding.subtype _)).card = S.card + T.card := by
    rw [Finset.card_union_of_disjoint hDisjST, Finset.card_map]
  have hCardSub : Fintype.card {x : X // x ∉ S ∪ D} + (S.card + D.card) = Fintype.card X := by
    have h1 := Fintype.card_subtype (fun x : X ↦ x ∉ S ∪ D)
    have h2 : (Finset.univ.filter (· ∈ S ∪ D)).card = (S ∪ D).card := by
      rw [show Finset.univ.filter (· ∈ S ∪ D) = S ∪ D by ext x; simp]
    have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset X))
      (p := (· ∈ S ∪ D))
    rw [Finset.card_univ, h2, Finset.card_union_of_disjoint hSD] at h3; omega
  have hTle : T.card ≤ Fintype.card {x : X // x ∉ S ∪ D} := Finset.card_le_univ T
  have hCardRem : Fintype.card X - (S.card + T.card) =
      D.card + (Fintype.card {x : X // x ∉ S ∪ D} - T.card) := by omega
  rw [pBiasedWeight_def, pBiasedWeight_def, hCardUnion, hCardRem, pow_add, pow_add]; ring

/-- Factorization of expectation on a cylinder event into the cylinder weight times an expectation
over the unclaimed coordinate subtype `{x : X // x ∉ S ∪ D}`. -/
theorem pBiasedExpect_inter_cylinderEvent_eq [Fintype X] [DecidableEq X] (p : ℝ)
    {S D : Finset X} (hSD : Disjoint S D) [DecidablePred (· ∈ cylinderEvent S D)]
    (g : Finset X → ℝ) :
    pBiasedExpect p (fun A ↦ if A ∈ cylinderEvent S D then g A else 0) =
      p ^ S.card * (1 - p) ^ D.card *
        pBiasedExpect p (fun T : Finset {x : X // x ∉ S ∪ D} ↦
          g (S ∪ T.map (Function.Embedding.subtype _))) := by
  classical
  rw [pBiasedExpect_def, pBiasedExpect_def, Finset.mul_sum]
  have hFilt : (∑ A : Finset X, pBiasedWeight p A * (if A ∈ cylinderEvent S D then g A else 0)) =
      ∑ A : {A : Finset X // A ∈ cylinderEvent S D}, pBiasedWeight p A.val * g A.val := by
    rw [show (∑ A : Finset X, pBiasedWeight p A * (if A ∈ cylinderEvent S D then g A else 0)) =
        ∑ A : Finset X, if A ∈ cylinderEvent S D then pBiasedWeight p A * g A else 0 from
      Finset.sum_congr rfl fun A _ ↦ by by_cases hA : A ∈ cylinderEvent S D <;> simp [hA],
      ← Finset.sum_filter]
    exact Finset.sum_subtype (Finset.univ.filter (· ∈ cylinderEvent S D))
      (p := (· ∈ cylinderEvent S D)) (fun A ↦ by simp) (fun A ↦ pBiasedWeight p A * g A)
  rw [hFilt]; symm
  refine Fintype.sum_equiv (cylinderSubtypeEquiv hSD) _ _ fun T ↦ ?_
  change p ^ S.card * (1 - p) ^ D.card *
      (pBiasedWeight p T * g (S ∪ T.map (Function.Embedding.subtype _))) =
    pBiasedWeight p (S ∪ T.map (Function.Embedding.subtype _)) *
      g (S ∪ T.map (Function.Embedding.subtype _))
  rw [pBiasedWeight_union_subtype p hSD T]; ring

/-- Exact $p$-biased measure of a cylinder event for disjoint $S$ and $D$:
$\mu_p(\mathcal{C}_{S, D}) = p^{|S|}(1 - p)^{|D|}$. -/
theorem pBiasedMeasure_cylinderEvent [Fintype X] (p : ℝ) {S D : Finset X} (hSD : Disjoint S D) :
    pBiasedMeasure p (cylinderEvent S D) = p ^ S.card * (1 - p) ^ D.card := by
  classical
  rw [← pBiasedExpect_indicator]
  simpa using pBiasedExpect_inter_cylinderEvent_eq p hSD (fun _ ↦ (1 : ℝ))

/-- Restricted-board factorization of $\mu_p(\mathcal{F} \cap \mathcal{C}_{S, D})$ for disjoint
$S$ and $D$. -/
theorem pBiasedMeasure_inter_cylinderEvent_eq [Fintype X] [DecidableEq X] (p : ℝ)
    (ℱ : Set (Finset X)) {S D : Finset X} (hSD : Disjoint S D) :
    pBiasedMeasure p (ℱ ∩ cylinderEvent S D) =
      p ^ S.card * (1 - p) ^ D.card *
        pBiasedMeasure p {T : Finset {x : X // x ∉ S ∪ D} |
          S ∪ T.map (Function.Embedding.subtype _) ∈ ℱ} := by
  classical
  rw [← pBiasedExpect_indicator p (ℱ ∩ cylinderEvent S D),
    ← pBiasedExpect_indicator p {T : Finset {x : X // x ∉ S ∪ D} |
      S ∪ T.map (Function.Embedding.subtype _) ∈ ℱ},
    show pBiasedExpect p (fun A ↦ if A ∈ ℱ ∩ cylinderEvent S D then (1 : ℝ) else 0) =
        pBiasedExpect p (fun A ↦ if A ∈ cylinderEvent S D then
          (if A ∈ ℱ then (1 : ℝ) else 0) else 0) from
      pBiasedExpect_congr fun A ↦ by
        by_cases hF : A ∈ ℱ <;> by_cases hC : A ∈ cylinderEvent S D <;> simp [hF, hC],
    pBiasedExpect_inter_cylinderEvent_eq p hSD]
  rfl

/-- Restricted-board conditional expectation identity: for $p \in (0, 1)$ and disjoint $S, D$,
conditioning on `cylinderEvent S D` reduces to the product measure on unclaimed coordinates
`{x : X // x ∉ S ∪ D}`. -/
theorem pBiasedCondExpect_cylinderEvent_eq_expect_subtype [Fintype X] [DecidableEq X] {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {S D : Finset X} (hSD : Disjoint S D) (g : Finset X → ℝ) :
    pBiasedCondExpect p (cylinderEvent S D) g =
      pBiasedExpect p (fun T : Finset {x : X // x ∉ S ∪ D} ↦
        g (S ∪ T.map (Function.Embedding.subtype _))) := by
  classical
  have hNe : p ^ S.card * (1 - p) ^ D.card ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hp.1.ne') (pow_ne_zero _ (sub_pos.mpr hp.2).ne')
  rw [pBiasedCondExpect_def, pBiasedExpect_inter_cylinderEvent_eq p hSD g,
    pBiasedMeasure_cylinderEvent p hSD, mul_div_cancel_left₀ _ hNe]

/-- Restricted-board conditional probability identity for a set family $\mathcal{F}$ conditioned on
`cylinderEvent S D` when $p \in (0, 1)$ and `Disjoint S D`. -/
theorem pBiasedCondExpect_cylinderEvent_indicator_eq_pBiasedMeasure_subtype [Fintype X]
    [DecidableEq X] {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (ℱ : Set (Finset X))
    [DecidablePred (· ∈ ℱ)] {S D : Finset X} (hSD : Disjoint S D) :
    pBiasedCondExpect p (cylinderEvent S D) (fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0) =
      pBiasedMeasure p {T : Finset {x : X // x ∉ S ∪ D} |
        S ∪ T.map (Function.Embedding.subtype _) ∈ ℱ} := by
  classical
  rw [pBiasedCondExpect_cylinderEvent_eq_expect_subtype hp hSD, ← pBiasedExpect_indicator]
  rfl

private lemma sum_finset_split_coord [Fintype X] [DecidableEq X] (x : X) (h : Finset X → ℝ) :
    ∑ A : Finset X, h A = ∑ A ∈ Finset.univ.filter (x ∉ ·), (h (insert x A) + h A) := by
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := (x ∈ ·)) h,
    Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_nbij (fun A ↦ A.erase x) (fun _ _ ↦ by simp) ?_ ?_ (fun A hA ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA; rw [Finset.insert_erase hA])
  · intro A₁ hA₁ A₂ hA₂ hEq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hA₁ hA₂
    dsimp only at hEq; rw [← Finset.insert_erase hA₁, ← Finset.insert_erase hA₂, hEq]
  · intro A hA
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hA
    exact ⟨insert x A, by simp, Finset.erase_insert hA⟩

private lemma pBiasedWeight_insert_of_notMem [Fintype X] [DecidableEq X] (p : ℝ)
    {x : X} {A : Finset X} (hx : x ∉ A) :
    let w₀ : ℝ := p ^ A.card * (1 - p) ^ (Fintype.card X - (A.card + 1))
    pBiasedWeight p (insert x A) = p * w₀ ∧ pBiasedWeight p A = (1 - p) * w₀ := by
  dsimp only
  have hLt : A.card < Fintype.card X := by
    simpa [Finset.card_univ] using Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ A, fun hEq ↦ hx (hEq ▸ Finset.mem_univ x)⟩)
  have hSubEq : Fintype.card X - A.card = (Fintype.card X - (A.card + 1)) + 1 := by omega
  exact ⟨by rw [pBiasedWeight_def, Finset.card_insert_of_notMem hx, pow_succ']; ring,
    by rw [pBiasedWeight_def, hSubEq, pow_succ']; ring⟩

/-- Coordinate-splitting (law of total expectation) identity for `BooleanFunction.pBiasedExpect`. -/
theorem pBiasedExpect_split_coord [Fintype X] [DecidableEq X] (p : ℝ) (x : X)
    (g : Finset X → ℝ) :
    pBiasedExpect p g =
      p * pBiasedExpect p (fun A ↦ g (insert x A)) +
      (1 - p) * pBiasedExpect p (fun A ↦ g (A.erase x)) := by
  simp only [pBiasedExpect_def, sum_finset_split_coord x, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hx : x ∉ A := (Finset.mem_filter.mp hA).2
  obtain ⟨h1, h2⟩ := pBiasedWeight_insert_of_notMem p hx
  simp only [Finset.insert_idem, Finset.erase_insert hx, Finset.erase_eq_of_notMem hx]
  rw [h1, h2]; ring

/-- Conditioning on $x \in A$ evaluates expectation on `insert x A`. -/
lemma pBiasedExpect_mem_coord [Fintype X] [DecidableEq X] (p : ℝ) (x : X) (g : Finset X → ℝ) :
    pBiasedExpect p (fun A ↦ if x ∈ A then g A else 0) =
      p * pBiasedExpect p (fun A ↦ g (insert x A)) := by
  rw [pBiasedExpect_split_coord p x,
    pBiasedExpect_congr (g := fun A ↦ if x ∈ insert x A then g (insert x A) else 0)
      (h := fun A ↦ g (insert x A)) (fun _ ↦ by simp),
    pBiasedExpect_congr (g := fun A ↦ if x ∈ A.erase x then g (A.erase x) else 0)
      (h := fun _ ↦ 0) (fun _ ↦ by simp), pBiasedExpect_zero]; ring

/-- Conditioning on $x \notin A$ evaluates expectation on `A.erase x`. -/
lemma pBiasedExpect_notMem_coord [Fintype X] [DecidableEq X] (p : ℝ) (x : X) (g : Finset X → ℝ) :
    pBiasedExpect p (fun A ↦ if x ∉ A then g A else 0) =
      (1 - p) * pBiasedExpect p (fun A ↦ g (A.erase x)) := by
  rw [pBiasedExpect_split_coord p x,
    pBiasedExpect_congr (g := fun A ↦ if x ∉ insert x A then g (insert x A) else 0)
      (h := fun _ ↦ 0) (fun _ ↦ by simp),
    pBiasedExpect_congr (g := fun A ↦ if x ∉ A.erase x then g (A.erase x) else 0)
      (h := fun A ↦ g (A.erase x)) (fun _ ↦ by simp), pBiasedExpect_zero]; ring

private lemma pBiasedMeasure_and_coordInf_split [Fintype X] [DecidableEq X]
    {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ) (p : ℝ) (x : X) [DecidablePred (· ∈ ℱ)] :
    pBiasedMeasure p ℱ =
      p * pBiasedExpect p (fun A ↦ if insert x A ∈ ℱ then (1 : ℝ) else 0) +
      (1 - p) * pBiasedExpect p (fun A ↦ if A.erase x ∈ ℱ then (1 : ℝ) else 0) ∧
    pBiasedCoordInf p x ℱ =
      pBiasedExpect p (fun A ↦ if insert x A ∈ ℱ then (1 : ℝ) else 0) -
      pBiasedExpect p (fun A ↦ if A.erase x ∈ ℱ then (1 : ℝ) else 0) :=
  ⟨by rw [← pBiasedExpect_indicator p ℱ, pBiasedExpect_split_coord p x],
   by rw [← pBiasedExpect_discreteDeriv_eq_pBiasedCoordInf hℱ p x, ← pBiasedExpect_sub]
      exact pBiasedExpect_congr fun A ↦ discreteDeriv_def x ℱ A⟩

/-- Conditional coordinate gain identity: for an upper set $\mathcal{F}$ and $p \in (0, 1)$,
$\mathbb{E}_p[\mathbf{1}_{\mathcal{F}} \mid x \in A] - \mu_p(\mathcal{F}) =
(1 - p)\,\mathrm{Inf}_x^{(p)}(\mathcal{F})$. -/
theorem pBiasedCondExpect_insert_sub_eq [Fintype X] {ℱ : Set (Finset X)}
    (hℱ : IsUpperSet ℱ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (x : X) [DecidablePred (· ∈ ℱ)] :
    pBiasedCondExpect p {A : Finset X | x ∈ A} (fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0) -
      pBiasedMeasure p ℱ = (1 - p) * pBiasedCoordInf p x ℱ := by
  classical
  have hMeas : pBiasedMeasure p {A : Finset X | x ∈ A} = p := by
    rw [show {A : Finset X | x ∈ A} = principalUpper {x} by ext A; simp,
      pBiasedMeasure_principalUpper, Finset.card_singleton, pow_one]
  obtain ⟨hSplit, hDeriv⟩ := pBiasedMeasure_and_coordInf_split hℱ p x
  rw [pBiasedCondExpect_def, hMeas,
    pBiasedExpect_congr (h := fun A ↦ if x ∈ A then (if A ∈ ℱ then (1 : ℝ) else 0) else 0)
      (fun _ ↦ by simp),
    pBiasedExpect_mem_coord, mul_div_cancel_left₀ _ hp.1.ne', hSplit, hDeriv]; ring

/-- Conditional coordinate loss identity: for an upper set $\mathcal{F}$ and $p \in (0, 1)$,
$\mu_p(\mathcal{F}) - \mathbb{E}_p[\mathbf{1}_{\mathcal{F}} \mid x \notin A] =
p\,\mathrm{Inf}_x^{(p)}(\mathcal{F})$. -/
theorem pBiasedMeasure_sub_pBiasedCondExpect_notMem_eq [Fintype X] {ℱ : Set (Finset X)}
    (hℱ : IsUpperSet ℱ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (x : X) [DecidablePred (· ∈ ℱ)] :
    pBiasedMeasure p ℱ -
      pBiasedCondExpect p {A : Finset X | x ∉ A} (fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0) =
      p * pBiasedCoordInf p x ℱ := by
  classical
  have hMeas : pBiasedMeasure p {A : Finset X | x ∉ A} = 1 - p := by
    rw [show {A : Finset X | x ∉ A} = {A : Finset X | Disjoint A {x}} by ext A; simp,
      pBiasedMeasure_disjoint_from, Finset.card_singleton, pow_one]
  obtain ⟨hSplit, hDeriv⟩ := pBiasedMeasure_and_coordInf_split hℱ p x
  rw [pBiasedCondExpect_def, hMeas,
    pBiasedExpect_congr (h := fun A ↦ if x ∉ A then (if A ∈ ℱ then (1 : ℝ) else 0) else 0)
      (fun _ ↦ by simp),
    pBiasedExpect_notMem_coord, mul_div_cancel_left₀ _ (sub_pos.mpr hp.2).ne', hSplit, hDeriv]; ring

private lemma map_subtype_erase [DecidableEq X] {P : X → Prop}
    (T : Finset {x : X // P x}) (i : {x : X // P x}) :
    (T.map (Function.Embedding.subtype P)).erase i.val =
      (T.erase i).map (Function.Embedding.subtype P) := by
  ext x; simp only [Finset.mem_erase, Finset.mem_map, Function.Embedding.coe_subtype,
    Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨hxi, hx, hxT⟩ ↦ ⟨hx, fun hEq ↦ hxi (congrArg Subtype.val hEq), hxT⟩,
    fun ⟨hx, hne, hxT⟩ ↦ ⟨fun hEq ↦ hne (Subtype.ext hEq), hx, hxT⟩⟩

private lemma isUpperSet_restrict_empty [DecidableEq X] {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ)
    (Q' : Finset X) :
    IsUpperSet {T : Finset {x : X // x ∉ (∅ : Finset X) ∪ Q'} |
      ∅ ∪ T.map (Function.Embedding.subtype _) ∈ ℱ} := fun _ _ hSub hT₁ ↦ by
  simp only [Set.mem_ofPred_eq, Finset.empty_union] at hT₁ ⊢
  exact hℱ (Finset.map_subset_map.mpr hSub) hT₁

private lemma pBiasedCondExpect_cylinder_discreteDeriv_eq [Fintype X] [DecidableEq X]
    {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {j : X} {Q' : Finset X} (hj : j ∉ Q') :
    let U := {x : X // x ∉ (∅ : Finset X) ∪ Q'}
    let ℱ' : Set (Finset U) := {T : Finset U | ∅ ∪ T.map (Function.Embedding.subtype _) ∈ ℱ}
    let j' : U := ⟨j, by simp [hj]⟩
    pBiasedCondExpect p (cylinderEvent ∅ Q') (discreteDeriv j ℱ) = pBiasedCoordInf p j' ℱ' := by
  classical
  intro U ℱ' j'
  rw [pBiasedCondExpect_cylinderEvent_eq_expect_subtype hp (Finset.disjoint_empty_left Q'),
    ← pBiasedExpect_discreteDeriv_eq_pBiasedCoordInf (isUpperSet_restrict_empty hℱ Q') p j']
  refine pBiasedExpect_congr fun T ↦ ?_
  rw [discreteDeriv_def, discreteDeriv_def]
  have hMapIns : insert j (∅ ∪ T.map (Function.Embedding.subtype _)) =
      ∅ ∪ (insert j' T).map (Function.Embedding.subtype _) := by ext x; simp [j']
  have hMapEr : (∅ ∪ T.map (Function.Embedding.subtype _)).erase j =
      ∅ ∪ (T.erase j').map (Function.Embedding.subtype _) := by
    simp only [Finset.empty_union]; exact map_subtype_erase T j'
  simp only [Set.mem_ofPred_eq, hMapIns, hMapEr]

private lemma pBiasedCondExpect_cylinder_cond_eq [Fintype X] [DecidableEq X]
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {j : X} {Q' : Finset X} (hj : j ∉ Q')
    (ℱ : Set (Finset X)) [DecidablePred (· ∈ ℱ)] :
    let U := {x : X // x ∉ (∅ : Finset X) ∪ Q'}
    let ℱ' : Set (Finset U) := {T : Finset U | ∅ ∪ T.map (Function.Embedding.subtype _) ∈ ℱ}
    let j' : U := ⟨j, by simp [hj]⟩
    pBiasedCondExpect p (cylinderEvent {j} Q') (fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0) =
      pBiasedCondExpect p {T : Finset U | j' ∈ T} (fun T ↦ if T ∈ ℱ' then (1 : ℝ) else 0) ∧
    pBiasedCondExpect p (cylinderEvent ∅ (insert j Q'))
      (fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0) =
      pBiasedCondExpect p {T : Finset U | j' ∉ T} (fun T ↦ if T ∈ ℱ' then (1 : ℝ) else 0) := by
  classical
  intro U ℱ' j'
  have hDisj0 : Disjoint (∅ : Finset X) Q' := Finset.disjoint_empty_left Q'
  have h1pNe : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
  have hQNe : (1 - p) ^ Q'.card ≠ 0 := pow_ne_zero _ h1pNe
  have hMem : ∀ T : Finset U, j ∈ (∅ : Finset X) ∪ T.map (Function.Embedding.subtype _) ↔
      j' ∈ T := fun T ↦ by
    simp only [Finset.empty_union, Finset.mem_map, Function.Embedding.coe_subtype,
      Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by simp [hj], h⟩⟩
  have hRed : ∀ (ℰ : Set (Finset X)) (ℰ' : Set (Finset U)) (P : Finset X → Prop)
      [DecidablePred P] (c : ℝ), c ≠ 0 →
      pBiasedMeasure p ℰ = c * (1 - p) ^ Q'.card → pBiasedMeasure p ℰ' = c →
      (∀ A, A ∈ ℰ ↔ A ∈ cylinderEvent ∅ Q' ∧ P A) →
      (∀ T : Finset U, P (∅ ∪ T.map (Function.Embedding.subtype _)) ↔ T ∈ ℰ') →
      pBiasedCondExpect p ℰ (fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0) =
        pBiasedCondExpect p ℰ' (fun T ↦ if T ∈ ℱ' then (1 : ℝ) else 0) := by
    intro ℰ ℰ' P _ c hc hM hM' hEq hPull
    rw [pBiasedCondExpect_def, pBiasedCondExpect_def, hM, hM',
      show (fun A : Finset X ↦ if A ∈ ℰ then (if A ∈ ℱ then (1 : ℝ) else 0) else 0) =
        fun A : Finset X ↦ if A ∈ cylinderEvent ∅ Q' then
          (if P A then (if A ∈ ℱ then (1 : ℝ) else 0) else 0) else 0 from funext fun A ↦ by
        by_cases hC : A ∈ cylinderEvent ∅ Q' <;> by_cases hP : P A <;> by_cases hF : A ∈ ℱ <;>
          simp [hEq A, hC, hP, hF],
      pBiasedExpect_inter_cylinderEvent_eq p hDisj0, Finset.card_empty, pow_zero, one_mul,
      pBiasedExpect_congr (h := fun T : Finset U ↦
          if T ∈ ℰ' then (if T ∈ ℱ' then (1 : ℝ) else 0) else 0)
        fun T ↦ by simp only [hPull T, ℱ', Set.mem_ofPred_eq]]
    field_simp [hc, hQNe]
  refine ⟨hRed _ _ (j ∈ ·) p hp.1.ne' ?_ ?_ ?_ (fun T ↦ hMem T),
    hRed _ _ (j ∉ ·) (1 - p) h1pNe ?_ ?_ ?_ (fun T ↦ not_congr (hMem T))⟩
  · rw [pBiasedMeasure_cylinderEvent p (Finset.disjoint_singleton_left.mpr hj),
      Finset.card_singleton, pow_one]
  · rw [show {T : Finset U | j' ∈ T} = principalUpper {j'} by ext T; simp,
      pBiasedMeasure_principalUpper, Finset.card_singleton, pow_one]
  · intro A; simp [cylinderEvent_def, and_comm]
  · rw [pBiasedMeasure_cylinderEvent p (Finset.disjoint_empty_left _), Finset.card_empty,
      pow_zero, one_mul, Finset.card_insert_of_notMem hj, pow_succ']
  · rw [show {T : Finset U | j' ∉ T} = {T : Finset U | Disjoint T {j'}} by ext T; simp,
      pBiasedMeasure_disjoint_from, Finset.card_singleton, pow_one]
  · intro A; simp [cylinderEvent_def, Finset.disjoint_insert_left, and_comm]

/-- Cylinder-conditioned coordinate gain identity: for an upper set $\mathcal{F}$,
$p \in (0, 1)$, and $j \notin Q'$,
$\mathbb{E}_p[\mathbf{1}_{\mathcal{F}} \mid j \in A,\, Q' \cap A = \emptyset] -
\mathbb{E}_p[\mathbf{1}_{\mathcal{F}} \mid Q' \cap A = \emptyset] =
(1 - p)\,\mathbb{E}_p[D_j \mathcal{F} \mid Q' \cap A = \emptyset]$. -/
theorem pBiasedCondExpect_cylinder_insert_sub_eq [Fintype X] {ℱ : Set (Finset X)}
    (hℱ : IsUpperSet ℱ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {j : X} {Q' : Finset X}
    (hj : j ∉ Q') [DecidablePred (· ∈ ℱ)] :
    pBiasedCondExpect p (cylinderEvent {j} Q') (fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0) -
      pBiasedCondExpect p (cylinderEvent ∅ Q') (fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0) =
      (1 - p) * pBiasedCondExpect p (cylinderEvent ∅ Q') (discreteDeriv j ℱ) := by
  classical
  rw [(pBiasedCondExpect_cylinder_cond_eq hp hj ℱ).1,
    pBiasedCondExpect_cylinderEvent_indicator_eq_pBiasedMeasure_subtype hp ℱ
      (Finset.disjoint_empty_left Q'),
    pBiasedCondExpect_cylinder_discreteDeriv_eq hℱ hp hj]
  exact pBiasedCondExpect_insert_sub_eq (isUpperSet_restrict_empty hℱ Q') hp ⟨j, by simp [hj]⟩

/-- Cylinder-conditioned coordinate loss identity: for an upper set $\mathcal{F}$,
$p \in (0, 1)$, and $j \notin Q'$,
$\mathbb{E}_p[\mathbf{1}_{\mathcal{F}} \mid Q' \cap A = \emptyset] -
\mathbb{E}_p[\mathbf{1}_{\mathcal{F}} \mid (\{j\} \cup Q') \cap A = \emptyset] =
p\,\mathbb{E}_p[D_j \mathcal{F} \mid Q' \cap A = \emptyset]$. -/
theorem pBiasedCondExpect_cylinder_sub_insert_zero_eq [Fintype X] [DecidableEq X]
    {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {j : X} {Q' : Finset X} (hj : j ∉ Q') [DecidablePred (· ∈ ℱ)] :
    pBiasedCondExpect p (cylinderEvent ∅ Q') (fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0) -
      pBiasedCondExpect p (cylinderEvent ∅ (insert j Q'))
        (fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0) =
      p * pBiasedCondExpect p (cylinderEvent ∅ Q') (discreteDeriv j ℱ) := by
  classical
  rw [pBiasedCondExpect_cylinderEvent_indicator_eq_pBiasedMeasure_subtype hp ℱ
      (Finset.disjoint_empty_left Q'),
    (pBiasedCondExpect_cylinder_cond_eq hp hj ℱ).2,
    pBiasedCondExpect_cylinder_discreteDeriv_eq hℱ hp hj]
  exact pBiasedMeasure_sub_pBiasedCondExpect_notMem_eq (isUpperSet_restrict_empty hℱ Q') hp
    ⟨j, by simp [hj]⟩

end DiscreteDerivAndCylinder

/-! ### $p$-Biased Discrete Poincaré Inequality -/

section DiscretePoincare

private lemma pBiasedMeasure_coord_decomp {X : Type*} [Fintype X] [DecidableEq X] (p : ℝ)
    (q : X) (ℱ : Set (Finset X)) :
    let ℱ₀ : Set (Finset {x : X // x ≠ q}) := {T | T.map (Function.Embedding.subtype _) ∈ ℱ}
    let ℱ₁ : Set (Finset {x : X // x ≠ q}) :=
      {T | insert q (T.map (Function.Embedding.subtype _)) ∈ ℱ}
    pBiasedMeasure p ℱ = p * pBiasedMeasure p ℱ₁ + (1 - p) * pBiasedMeasure p ℱ₀ := by
  classical
  intro ℱ₀ ℱ₁
  rw [pBiasedMeasure_def, sum_finset_split_coord q, pBiasedMeasure_def, pBiasedMeasure_def,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  symm
  refine Finset.sum_nbij (fun T : Finset {x : X // x ≠ q} ↦ T.map (Function.Embedding.subtype _))
    (fun _ _ ↦ by simp)
    (fun _ _ _ _ hEq ↦ Finset.map_injective _ hEq)
    (fun A hA ↦ ⟨A.subtype (· ≠ q), Finset.mem_univ _, by
      ext x; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hA
      simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype,
        Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hxA⟩ ↦ hxA, fun hxA ↦ ⟨fun hEq ↦ hA (hEq ▸ hxA), hxA⟩⟩⟩)
    fun T _ ↦ ?_
  have hqNot : q ∉ T.map (Function.Embedding.subtype (· ≠ q)) := by simp
  obtain ⟨h1, h2⟩ := pBiasedWeight_insert_of_notMem p hqNot
  have hW : p ^ (T.map (Function.Embedding.subtype (· ≠ q))).card *
      (1 - p) ^ (Fintype.card X - ((T.map (Function.Embedding.subtype (· ≠ q))).card + 1)) =
      pBiasedWeight p T := by
    have hCard : Fintype.card {x : X // x ≠ q} = Fintype.card X - 1 := by simp
    rw [pBiasedWeight_def, Finset.card_map, hCard, Nat.sub_sub, add_comm 1 T.card]
  rw [hW] at h1 h2
  dsimp only [ℱ₁, ℱ₀]
  by_cases hI : insert q (T.map (Function.Embedding.subtype (· ≠ q))) ∈ ℱ <;>
    by_cases hO : T.map (Function.Embedding.subtype (· ≠ q)) ∈ ℱ <;>
    simp [hI, hO, h1, h2]

private lemma pBiasedCoordInf_other_decomp {X : Type*} [Fintype X] [DecidableEq X] (p : ℝ)
    (q : X) (ℱ : Set (Finset X)) (i : {x : X // x ≠ q}) :
    let ℱ₀ : Set (Finset {x : X // x ≠ q}) := {T | T.map (Function.Embedding.subtype _) ∈ ℱ}
    let ℱ₁ : Set (Finset {x : X // x ≠ q}) :=
      {T | insert q (T.map (Function.Embedding.subtype _)) ∈ ℱ}
    pBiasedCoordInf p i.val ℱ =
      p * pBiasedCoordInf p i ℱ₁ + (1 - p) * pBiasedCoordInf p i ℱ₀ := by
  classical
  intro ℱ₀ ℱ₁
  let 𝒢 : Set (Finset X) := {A : Finset X | (insert i.val A ∈ ℱ) ≠ (A.erase i.val ∈ ℱ)}
  rw [pBiasedCoordInf_def, pBiasedMeasure_coord_decomp p q 𝒢]
  congr 1
  · congr 1; rw [pBiasedCoordInf_def]; congr 1; ext T
    simp only [𝒢, ℱ₁, Set.mem_ofPred_eq, ne_eq, eq_iff_iff]
    rw [show insert i.val (insert q (T.map (Function.Embedding.subtype _))) =
          insert q ((insert i T).map (Function.Embedding.subtype _)) by
        ext x; simp [Finset.insert_comm],
      Finset.erase_insert_of_ne i.property.symm, map_subtype_erase]
  · congr 1; rw [pBiasedCoordInf_def]; congr 1; ext T
    simp only [𝒢, ℱ₀, Set.mem_ofPred_eq, ne_eq, eq_iff_iff]
    rw [show insert i.val (T.map (Function.Embedding.subtype _)) =
          (insert i T).map (Function.Embedding.subtype _) by ext x; simp,
      map_subtype_erase]

private lemma abs_sub_pBiasedMeasure_le_pBiasedCoordInf {X : Type*} [Fintype X] [DecidableEq X]
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (q : X) (ℱ : Set (Finset X)) :
    let ℱ₀ : Set (Finset {x : X // x ≠ q}) := {T | T.map (Function.Embedding.subtype _) ∈ ℱ}
    let ℱ₁ : Set (Finset {x : X // x ≠ q}) :=
      {T | insert q (T.map (Function.Embedding.subtype _)) ∈ ℱ}
    |pBiasedMeasure p ℱ₁ - pBiasedMeasure p ℱ₀| ≤ pBiasedCoordInf p q ℱ := by
  classical
  intro ℱ₀ ℱ₁
  have hDiff : pBiasedMeasure p ℱ₁ - pBiasedMeasure p ℱ₀ =
      pBiasedExpect p (fun T : Finset {x : X // x ≠ q} ↦
        (if T ∈ ℱ₁ then (1 : ℝ) else 0) - (if T ∈ ℱ₀ then (1 : ℝ) else 0)) := by
    rw [pBiasedExpect_sub, pBiasedExpect_indicator, pBiasedExpect_indicator]
  have hInf : pBiasedCoordInf p q ℱ =
      pBiasedExpect p (fun T : Finset {x : X // x ≠ q} ↦
        |(if T ∈ ℱ₁ then (1 : ℝ) else 0) - (if T ∈ ℱ₀ then (1 : ℝ) else 0)|) := by
    let 𝒢 : Set (Finset X) := {A : Finset X | (insert q A ∈ ℱ) ≠ (A.erase q ∈ ℱ)}
    have hqNot : ∀ T : Finset {x : X // x ≠ q}, q ∉ T.map (Function.Embedding.subtype _) :=
      fun _ ↦ by simp
    rw [pBiasedCoordInf_def, pBiasedMeasure_coord_decomp p q 𝒢,
      show {T : Finset {x : X // x ≠ q} | insert q (T.map (Function.Embedding.subtype _)) ∈ 𝒢} =
          {T | (T ∈ ℱ₁) ≠ (T ∈ ℱ₀)} by
        ext T; simp only [𝒢, ℱ₁, ℱ₀, Set.mem_ofPred_eq, Finset.insert_idem,
          Finset.erase_insert (hqNot T)],
      show {T : Finset {x : X // x ≠ q} | T.map (Function.Embedding.subtype _) ∈ 𝒢} =
          {T | (T ∈ ℱ₁) ≠ (T ∈ ℱ₀)} by
        ext T; simp only [𝒢, ℱ₁, ℱ₀, Set.mem_ofPred_eq, Finset.erase_eq_of_notMem (hqNot T)],
      show p * pBiasedMeasure p {T : Finset {x : X // x ≠ q} | (T ∈ ℱ₁) ≠ (T ∈ ℱ₀)} +
          (1 - p) * pBiasedMeasure p {T | (T ∈ ℱ₁) ≠ (T ∈ ℱ₀)} =
          pBiasedMeasure p {T | (T ∈ ℱ₁) ≠ (T ∈ ℱ₀)} by ring,
      ← pBiasedExpect_indicator]
    exact pBiasedExpect_congr fun T ↦ by by_cases h1 : T ∈ ℱ₁ <;> by_cases h0 : T ∈ ℱ₀ <;>
      simp [h1, h0]
  rw [hDiff, hInf, pBiasedExpect_def, pBiasedExpect_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq <| Finset.sum_congr rfl fun T _ ↦ ?_
  rw [abs_mul, abs_of_nonneg (pBiasedWeight_nonneg hp T)]

/-- **$p$-biased discrete Poincaré inequality** (measure form): for every finite ground type $X$,
every set family $\mathcal{F} \subseteq 2^X$ (not necessarily monotone), and every $p \in [0, 1]$,
$\mu_p(\mathcal{F})(1 - \mu_p(\mathcal{F})) \le p(1 - p)\, I_p(\mathcal{F})$. -/
theorem pBiasedMeasure_mul_one_sub_le_pBiasedTotalInf {X : Type*} [Fintype X]
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (ℱ : Set (Finset X)) :
    pBiasedMeasure p ℱ * (1 - pBiasedMeasure p ℱ) ≤ p * (1 - p) * pBiasedTotalInf p ℱ := by
  classical
  suffices h : ∀ (n : ℕ) (Y : Type _) [Fintype Y], Fintype.card Y = n → ∀ (𝒢 : Set (Finset Y)),
      pBiasedMeasure p 𝒢 * (1 - pBiasedMeasure p 𝒢) ≤ p * (1 - p) * pBiasedTotalInf p 𝒢 from
    h (Fintype.card X) X rfl ℱ
  intro n; induction n with
  | zero =>
    intro Y _ hCard 𝒢
    have hE : IsEmpty Y := Fintype.card_eq_zero_iff.mp hCard
    have hM : pBiasedMeasure p 𝒢 = if ∅ ∈ 𝒢 then 1 else 0 := by
      rw [pBiasedMeasure_def, Finset.sum_eq_single ∅]
      · simp [pBiasedWeight_def]
      · exact fun A _ hNe ↦ absurd (Finset.eq_empty_of_isEmpty A) hNe
      · exact fun hAbs ↦ absurd (Finset.mem_univ ∅) hAbs
    have hInf : pBiasedTotalInf p 𝒢 = 0 := by
      rw [pBiasedTotalInf_def]; exact Finset.sum_eq_zero fun x _ ↦ hE.elim x
    rw [hM, hInf]; split_ifs <;> norm_num
  | succ m ih =>
    intro Y _ hCard 𝒢; classical
    obtain ⟨q⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card Y by omega)
    let Y' := {x : Y // x ≠ q}
    have hCard' : Fintype.card Y' = m := by
      have h : Fintype.card Y' = Fintype.card Y - 1 := by simp [Y']
      omega
    let 𝒢₀ : Set (Finset Y') := {T | T.map (Function.Embedding.subtype _) ∈ 𝒢}
    let 𝒢₁ : Set (Finset Y') := {T | insert q (T.map (Function.Embedding.subtype _)) ∈ 𝒢}
    set μ₀ : ℝ := pBiasedMeasure p 𝒢₀; set μ₁ : ℝ := pBiasedMeasure p 𝒢₁
    have hVarSplit : pBiasedMeasure p 𝒢 * (1 - pBiasedMeasure p 𝒢) =
        p * (μ₁ * (1 - μ₁)) + (1 - p) * (μ₀ * (1 - μ₀)) + p * (1 - p) * (μ₁ - μ₀) ^ 2 := by
      rw [pBiasedMeasure_coord_decomp p q 𝒢]; ring
    have hIH₀ := ih Y' hCard' 𝒢₀; have hIH₁ := ih Y' hCard' 𝒢₁
    have hSq : (μ₁ - μ₀) ^ 2 ≤ pBiasedCoordInf p q 𝒢 := by
      have h1 : (μ₁ - μ₀) ^ 2 ≤ (pBiasedCoordInf p q 𝒢) ^ 2 := by
        rw [← sq_abs (μ₁ - μ₀)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_sub_pBiasedMeasure_le_pBiasedCoordInf hp q 𝒢) 2
      nlinarith [pBiasedCoordInf_le_one hp q 𝒢, pBiasedCoordInf_nonneg hp q 𝒢]
    have hInfSplit : pBiasedTotalInf p 𝒢 = pBiasedCoordInf p q 𝒢 +
        p * pBiasedTotalInf p 𝒢₁ + (1 - p) * pBiasedTotalInf p 𝒢₀ := by
      rw [pBiasedTotalInf_def, pBiasedTotalInf_def, pBiasedTotalInf_def,
        ← Finset.add_sum_erase Finset.univ (fun x ↦ pBiasedCoordInf p x 𝒢) (Finset.mem_univ q),
        Finset.sum_subtype (Finset.univ.erase q) (p := (· ≠ q)) (fun x ↦ by simp)
          (fun x ↦ pBiasedCoordInf p x 𝒢),
        Finset.sum_congr rfl fun i _ ↦ pBiasedCoordInf_other_decomp p q 𝒢 i,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    have hp0 : 0 ≤ p := hp.1; have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
    have hp1p0 : 0 ≤ p * (1 - p) := mul_nonneg hp0 h1p0
    calc pBiasedMeasure p 𝒢 * (1 - pBiasedMeasure p 𝒢)
        = p * (μ₁ * (1 - μ₁)) + (1 - p) * (μ₀ * (1 - μ₀)) + p * (1 - p) * (μ₁ - μ₀) ^ 2 :=
          hVarSplit
      _ ≤ p * (p * (1 - p) * pBiasedTotalInf p 𝒢₁) +
          (1 - p) * (p * (1 - p) * pBiasedTotalInf p 𝒢₀) +
          p * (1 - p) * pBiasedCoordInf p q 𝒢 := by gcongr
      _ = p * (1 - p) * pBiasedTotalInf p 𝒢 := by rw [hInfSplit]; ring

/-- **$p$-biased discrete Poincaré inequality** (variance form): for every finite ground type $X$,
every set family $\mathcal{F} \subseteq 2^X$, and every $p \in [0, 1]$,
$\mathrm{Var}_p(\mathbf{1}_{\mathcal{F}}) \le p(1 - p)\, I_p(\mathcal{F})$. -/
theorem pBiasedVar_indicator_le_pBiasedTotalInf {X : Type*} [Fintype X]
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (ℱ : Set (Finset X)) [DecidablePred (· ∈ ℱ)] :
    pBiasedVar p (fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0) ≤
      p * (1 - p) * pBiasedTotalInf p ℱ := by
  rw [pBiasedVar_indicator]; exact pBiasedMeasure_mul_one_sub_le_pBiasedTotalInf hp ℱ
end DiscretePoincare

/-! ### Sharpness and Non-Vacuity Witnesses on `Fin 2` -/

section Witnesses
/-- Equality witness for the $p$-biased discrete Poincaré inequality on `Fin 2`: a dictator
`principalUpper {0}` attains equality for every $p \in \mathbb{R}$. -/
theorem exists_pBiasedPoincare_eq_fin_two (p : ℝ) :
    ∃ ℱ : Set (Finset (Fin 2)), IsNontrivialUpperSet ℱ ∧
      pBiasedMeasure p ℱ * (1 - pBiasedMeasure p ℱ) = p * (1 - p) * pBiasedTotalInf p ℱ := by
  refine ⟨principalUpper {(0 : Fin 2)},
    isNontrivialUpperSet_principalUpper (Finset.singleton_nonempty 0), ?_⟩
  rw [pBiasedMeasure_principalUpper, pBiasedTotalInf_principalUpper]; simp

/-- Strict-inequality witness for the $p$-biased discrete Poincaré inequality on `Fin 2`:
`principalUpper Finset.univ` (the $2$-variable AND) satisfies strict inequality at $p = 1/2$. -/
theorem exists_pBiasedPoincare_strict_fin_two :
    ∃ ℱ : Set (Finset (Fin 2)), IsNontrivialUpperSet ℱ ∧
      pBiasedMeasure (1 / 2 : ℝ) ℱ * (1 - pBiasedMeasure (1 / 2 : ℝ) ℱ) <
        (1 / 2 : ℝ) * (1 - 1 / 2) * pBiasedTotalInf (1 / 2 : ℝ) ℱ := by
  refine ⟨principalUpper (Finset.univ : Finset (Fin 2)),
    isNontrivialUpperSet_principalUpper Finset.univ_nonempty, ?_⟩
  rw [pBiasedMeasure_principalUpper, pBiasedTotalInf_principalUpper]; norm_num

/-- Positive cylinder-event witness on `Fin 2`. -/
lemma exists_mem_cylinderEvent_fin_two :
    ∃ A : Finset (Fin 2), A ∈ cylinderEvent {(0 : Fin 2)} {(1 : Fin 2)} := ⟨{(0 : Fin 2)}, by simp⟩

/-- Negative cylinder-event separation witness on `Fin 2`. -/
lemma exists_notMem_cylinderEvent_fin_two :
    ∃ A : Finset (Fin 2), A ∉ cylinderEvent {(0 : Fin 2)} {(1 : Fin 2)} := ⟨{(1 : Fin 2)}, by simp⟩
end Witnesses

end BooleanFunction
