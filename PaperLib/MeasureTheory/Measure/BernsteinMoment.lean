module

public import PaperLib.Analysis.CompletelyMonotone.HausdorffMoment
public import PaperLib.Analysis.Polynomial.MultivariateBernstein
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.RingTheory.Polynomial.Bernstein

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Riesz Polynomial Moment Functionals and Bernstein $L^1$ Moment Variation

Develops under standard Lean axioms the multivariate Riesz polynomial moment functional
(`MeasureTheory.mvRieszFunctional`), supplementary support, linearity, integral-representation,
and dimension-one bridge API for `TauCeti.hausdorffPolyFunctional`
(`PaperLib.Analysis.CompletelyMonotone.HausdorffMoment`), the tensor-product multivariate
Bernstein polynomials (`MeasureTheory.mvBernsteinPoly`), and the multivariate and univariate
Bernstein $L^1$ moment variation sums (`MeasureTheory.mvBernsteinL1Sum` and
`MeasureTheory.bernsteinL1Sum`), together with their linearity, Bochner integral representation,
monomial-to-Bernstein conversion, and $n = 1$ dimensional specialization bridges.

## Main declarations

- **Multivariate Riesz polynomial moment functional**: `MeasureTheory.mvRieszFunctional`,
  `MeasureTheory.mvRieszFunctional_def`, `MeasureTheory.mvRieszFunctional_monomial`,
  `MeasureTheory.mvRieszFunctional_C`, `MeasureTheory.mvRieszFunctional_one`,
  `MeasureTheory.mvRieszFunctional_X`, `MeasureTheory.mvRieszFunctional_prod_X_pow`,
  `MeasureTheory.mvRieszFunctional_eq_sum_support`, `MeasureTheory.mvRieszFunctional_add_seq`,
  `MeasureTheory.mvRieszFunctional_smul_seq`, `MeasureTheory.mvRieszFunctional_sub_seq`,
  `MeasureTheory.mvRieszFunctional_integral_eq`.
- **Supplementary API for `TauCeti.hausdorffPolyFunctional`**:
  `MeasureTheory.hausdorffPolyFunctional_eq_sum_support`,
  `MeasureTheory.hausdorffPolyFunctional_add_seq`,
  `MeasureTheory.hausdorffPolyFunctional_smul_seq`,
  `MeasureTheory.hausdorffPolyFunctional_sub_seq`,
  `MeasureTheory.hausdorffPolyFunctional_eq_mvRieszFunctional_fin1`,
  `MeasureTheory.mvRieszFunctional_fin1_eq_hausdorffPolyFunctional`,
  `MeasureTheory.hausdorffPolyFunctional_integral_eq`.
- **Bernstein polynomials and $L^1$ variation sums**: `MeasureTheory.mvBernsteinPoly`,
  `MeasureTheory.mvBernsteinPoly_def`, `MeasureTheory.eval_mvBernsteinPoly`,
  `MeasureTheory.mvBernsteinPoly_eq_C_prod_choose_mul`, `MeasureTheory.sum_mvBernsteinPoly`,
  `MeasureTheory.sum_monomial_eq_sum_mvBernsteinPoly`, `MeasureTheory.mvBernsteinL1Sum`,
  `MeasureTheory.mvBernsteinL1Sum_def`, `MeasureTheory.mvBernsteinL1Sum_nonneg`,
  `MeasureTheory.mvBernsteinL1Sum_eq_sum_choose_mul_abs`, `MeasureTheory.mvBernsteinL1Sum_add_le`,
  `MeasureTheory.bernsteinL1Sum`, `MeasureTheory.bernsteinL1Sum_def`,
  `MeasureTheory.bernsteinL1Sum_nonneg`, `MeasureTheory.bernsteinL1Sum_eq_sum_bernsteinPolynomial`,
  `MeasureTheory.bernsteinL1Sum_eq_mvBernsteinL1Sum_fin1`,
  `MeasureTheory.mvBernsteinL1Sum_fin1_eq_bernsteinL1Sum`.

## References

* Philipp J. di Dio, *Absolutely Continuous Representing Measures of Moment Sequences with an
  Emphasis on the Regularity of the Densities*, arXiv:2411.03145 (2024) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open scoped Polynomial

namespace MeasureTheory

/-! ### 1. Multivariate and univariate Riesz polynomial moment functionals -/

section RieszFunctionals

/-- The multivariate Riesz linear functional `L_s : ℝ[X_0, …, X_{n-1}] →ₗ[ℝ] ℝ` associated to a
multi-indexed real sequence `s : (Fin n → ℕ) → ℝ`, sending `monomial α c ↦ c * s (fun j ↦ α j)`. -/
def mvRieszFunctional {n : ℕ} (s : (Fin n → ℕ) → ℝ) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun α : Fin n →₀ ℕ ↦ s (fun j ↦ α j)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

/-- Definitional unfolding of `MeasureTheory.mvRieszFunctional`. -/
theorem mvRieszFunctional_def {n : ℕ} (s : (Fin n → ℕ) → ℝ) :
    mvRieszFunctional s =
      Finsupp.linearCombination ℝ (fun α : Fin n →₀ ℕ ↦ s (fun j ↦ α j)) ∘ₗ
        (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap := id rfl

/-- `mvRieszFunctional s` evaluates `MvPolynomial.monomial α c` to `c * s (fun j ↦ α j)`. -/
@[simp, grind =]
theorem mvRieszFunctional_monomial {n : ℕ} (s : (Fin n → ℕ) → ℝ) (α : Fin n →₀ ℕ) (c : ℝ) :
    mvRieszFunctional s (MvPolynomial.monomial α c) = c * s (fun j ↦ α j) := by
  rw [mvRieszFunctional_def, LinearMap.comp_apply]
  change Finsupp.linearCombination ℝ (fun β : Fin n →₀ ℕ ↦ s (fun j ↦ β j))
    (Finsupp.single α c) = c * s (fun j ↦ α j)
  simp

/-- `mvRieszFunctional s` evaluates a constant polynomial `C c` to `c * s 0`. -/
@[simp, grind =]
theorem mvRieszFunctional_C {n : ℕ} (s : (Fin n → ℕ) → ℝ) (c : ℝ) :
    mvRieszFunctional s (MvPolynomial.C c) = c * s 0 := by
  rw [MvPolynomial.C_apply, mvRieszFunctional_monomial]; rfl

/-- `mvRieszFunctional s` evaluates `1` to `s 0`. -/
@[simp, grind =]
theorem mvRieszFunctional_one {n : ℕ} (s : (Fin n → ℕ) → ℝ) : mvRieszFunctional s 1 = s 0 := by
  rw [← MvPolynomial.C_1, mvRieszFunctional_C, one_mul]

/-- `mvRieszFunctional s` evaluates the `j`-th indeterminate `X j` at the unit multi-index. -/
@[simp, grind =]
theorem mvRieszFunctional_X {n : ℕ} (s : (Fin n → ℕ) → ℝ) (j : Fin n) :
    mvRieszFunctional s (MvPolynomial.X j) = s (fun i ↦ Finsupp.single j 1 i) := by
  rw [MvPolynomial.X, mvRieszFunctional_monomial, one_mul]

/-- `mvRieszFunctional s` sends each mixed monomial `∏ j, X j ^ α j` to `s α`. -/
@[simp]
theorem mvRieszFunctional_prod_X_pow {n : ℕ} (s : (Fin n → ℕ) → ℝ) (α : Fin n → ℕ) :
    mvRieszFunctional s (∏ j : Fin n, MvPolynomial.X j ^ α j) = s α := by
  rw [MvPolynomial.prod_X_pow, mvRieszFunctional_monomial, one_mul]
  congr 1; ext j; simp [Finsupp.indicator]

/-- Explicit expansion of `mvRieszFunctional s p` over the support of `p`. -/
theorem mvRieszFunctional_eq_sum_support {n : ℕ} (s : (Fin n → ℕ) → ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    mvRieszFunctional s p = ∑ α ∈ p.support, p.coeff α * s (fun j ↦ α j) := by
  conv_lhs => rw [p.as_sum]; rw [map_sum]
  exact Finset.sum_congr rfl fun α _ ↦ mvRieszFunctional_monomial s α (p.coeff α)

/-- Additivity of `mvRieszFunctional` in the moment sequence `s`. -/
theorem mvRieszFunctional_add_seq {n : ℕ} (s₁ s₂ : (Fin n → ℕ) → ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    mvRieszFunctional (s₁ + s₂) p = mvRieszFunctional s₁ p + mvRieszFunctional s₂ p := by
  induction p using MvPolynomial.induction_on' with
  | monomial α c => simp [Pi.add_apply, mul_add]
  | add p q hp hq => simp only [map_add, hp, hq]; ring

/-- Scalar homogeneity of `mvRieszFunctional` in the moment sequence `s`. -/
theorem mvRieszFunctional_smul_seq {n : ℕ} (c : ℝ) (s : (Fin n → ℕ) → ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    mvRieszFunctional (c • s) p = c * mvRieszFunctional s p := by
  induction p using MvPolynomial.induction_on' with
  | monomial α a => simp only [mvRieszFunctional_monomial, Pi.smul_apply, smul_eq_mul]; ring
  | add p q hp hq => simp only [map_add, hp, hq]; ring

/-- Compatibility of `mvRieszFunctional` with subtraction of moment sequences. -/
theorem mvRieszFunctional_sub_seq {n : ℕ} (s₁ s₂ : (Fin n → ℕ) → ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    mvRieszFunctional (s₁ - s₂) p = mvRieszFunctional s₁ p - mvRieszFunctional s₂ p := by
  rw [sub_eq_add_neg, mvRieszFunctional_add_seq, show -s₂ = (-1 : ℝ) • s₂ by ext; simp,
    mvRieszFunctional_smul_seq]; ring

/-- Integral formula for `mvRieszFunctional`: when `s α = ∫ x, (∏ j, f x j ^ α j) ∂μ` with every
mixed monomial integrable, `mvRieszFunctional s p = ∫ x, MvPolynomial.eval (f x) p ∂μ`. -/
theorem mvRieszFunctional_integral_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    {f : α → Fin n → ℝ} {s : (Fin n → ℕ) → ℝ}
    (hint : ∀ β : Fin n → ℕ, Integrable (fun x ↦ ∏ j : Fin n, f x j ^ β j) μ)
    (hs : ∀ β : Fin n → ℕ, s β = ∫ x, (∏ j : Fin n, f x j ^ β j) ∂μ)
    (p : MvPolynomial (Fin n) ℝ) :
    mvRieszFunctional s p = ∫ x, MvPolynomial.eval (f x) p ∂μ := by
  have hfn (β : Fin n →₀ ℕ) (c : ℝ) :
      (fun x ↦ MvPolynomial.eval (f x) (MvPolynomial.monomial β c)) =
        fun x ↦ c * ∏ j : Fin n, f x j ^ β j := by
    funext x; rw [MvPolynomial.eval_monomial, Finsupp.prod]; congr 1
    exact Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ by
      rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
  have hint_eval (q : MvPolynomial (Fin n) ℝ) :
      Integrable (fun x ↦ MvPolynomial.eval (f x) q) μ := by
    induction q using MvPolynomial.induction_on' with
    | monomial β c => rw [hfn]; exact (hint fun j ↦ β j).const_mul c
    | add q₁ q₂ h₁ h₂ => simp_rw [map_add]; exact h₁.add h₂
  induction p using MvPolynomial.induction_on' with
  | monomial β c => rw [mvRieszFunctional_monomial, hfn, integral_const_mul, hs]
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add]; rw [integral_add (hint_eval p₁) (hint_eval p₂), hp₁, hp₂]

/-- Explicit expansion of `TauCeti.hausdorffPolyFunctional s p` over `p.support`. -/
theorem hausdorffPolyFunctional_eq_sum_support (s : ℕ → ℝ) (p : ℝ[X]) :
    TauCeti.hausdorffPolyFunctional s p = ∑ k ∈ p.support, p.coeff k * s k := by
  rw [TauCeti.hausdorffPolyFunctional_apply, Polynomial.sum_def]

/-- Additivity of `TauCeti.hausdorffPolyFunctional` in the sequence `s`. -/
theorem hausdorffPolyFunctional_add_seq (s₁ s₂ : ℕ → ℝ) (p : ℝ[X]) :
    TauCeti.hausdorffPolyFunctional (s₁ + s₂) p =
      TauCeti.hausdorffPolyFunctional s₁ p + TauCeti.hausdorffPolyFunctional s₂ p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | monomial k c => simp [Pi.add_apply, mul_add]

/-- Scalar homogeneity of `TauCeti.hausdorffPolyFunctional` in the sequence `s`. -/
theorem hausdorffPolyFunctional_smul_seq (c : ℝ) (s : ℕ → ℝ) (p : ℝ[X]) :
    TauCeti.hausdorffPolyFunctional (c • s) p = c * TauCeti.hausdorffPolyFunctional s p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | monomial k a =>
    simp only [TauCeti.hausdorffPolyFunctional_monomial, Pi.smul_apply, smul_eq_mul]; ring

/-- Compatibility of `TauCeti.hausdorffPolyFunctional` with subtraction of sequences. -/
theorem hausdorffPolyFunctional_sub_seq (s₁ s₂ : ℕ → ℝ) (p : ℝ[X]) :
    TauCeti.hausdorffPolyFunctional (s₁ - s₂) p =
      TauCeti.hausdorffPolyFunctional s₁ p - TauCeti.hausdorffPolyFunctional s₂ p := by
  rw [sub_eq_add_neg, hausdorffPolyFunctional_add_seq, show -s₂ = (-1 : ℝ) • s₂ by ext; simp,
    hausdorffPolyFunctional_smul_seq]; ring

/-- Bridge from `TauCeti.hausdorffPolyFunctional` to `mvRieszFunctional` at dimension `n = 1`. -/
theorem hausdorffPolyFunctional_eq_mvRieszFunctional_fin1 (s : ℕ → ℝ) (p : ℝ[X]) :
    TauCeti.hausdorffPolyFunctional s p =
      mvRieszFunctional (fun α : Fin 1 → ℕ ↦ s (α 0))
        ((MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).symm p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial k c =>
    have hd : k = (Finsupp.single (0 : Fin 1) k) default := by simp
    rw [TauCeti.hausdorffPolyFunctional_monomial, hd, MvPolynomial.uniqueAlgEquiv_symm_monomial,
      mvRieszFunctional_monomial]; rfl

/-- Bridge from `mvRieszFunctional` at dimension `n = 1` to `TauCeti.hausdorffPolyFunctional`. -/
theorem mvRieszFunctional_fin1_eq_hausdorffPolyFunctional (s : (Fin 1 → ℕ) → ℝ)
    (p : MvPolynomial (Fin 1) ℝ) :
    mvRieszFunctional s p =
      TauCeti.hausdorffPolyFunctional (fun k ↦ s (fun _ ↦ k))
        (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1) p) := by
  rw [hausdorffPolyFunctional_eq_mvRieszFunctional_fin1, AlgEquiv.symm_apply_apply]
  have hs : s = fun α : Fin 1 → ℕ ↦ s (fun _ ↦ α 0) := by
    funext α; congr 1; funext j; rw [Subsingleton.elim j 0]
  conv_lhs => rw [hs]

/-- Integral formula for `TauCeti.hausdorffPolyFunctional`: when `s k = ∫ x, f x ^ k ∂μ` with every
power integrable, `TauCeti.hausdorffPolyFunctional s p = ∫ x, p.eval (f x) ∂μ`. -/
theorem hausdorffPolyFunctional_integral_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {s : ℕ → ℝ} (hint : ∀ k : ℕ, Integrable (fun x ↦ f x ^ k) μ)
    (hs : ∀ k : ℕ, s k = ∫ x, f x ^ k ∂μ) (p : ℝ[X]) :
    TauCeti.hausdorffPolyFunctional s p = ∫ x, p.eval (f x) ∂μ := by
  have hint_eval (q : ℝ[X]) : Integrable (fun x ↦ q.eval (f x)) μ := by
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ => simp_rw [Polynomial.eval_add]; exact h₁.add h₂
    | monomial k c => simpa only [Polynomial.eval_monomial] using (hint k).const_mul c
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add, Polynomial.eval_add]
    rw [integral_add (hint_eval p₁) (hint_eval p₂), hp₁, hp₂]
  | monomial k c =>
    simp only [TauCeti.hausdorffPolyFunctional_monomial, Polynomial.eval_monomial]
    rw [integral_const_mul, hs]

end RieszFunctionals

/-! ### 2. Multivariate and univariate Bernstein $L^1$ variation sums -/

section BernsteinL1

/-- Tensor-product multivariate Bernstein basis polynomial in `MvPolynomial (Fin n) ℝ` of
multi-degree `d : Fin n → ℕ` and multi-index `k : (j : Fin n) → Fin (d j + 1)`. -/
def mvBernsteinPoly {n : ℕ} (d : Fin n → ℕ) (k : (j : Fin n) → Fin (d j + 1)) :
    MvPolynomial (Fin n) ℝ :=
  ∏ j : Fin n, MvPolynomial.C ((d j).choose (k j) : ℝ) *
    MvPolynomial.X j ^ (k j : ℕ) * (1 - MvPolynomial.X j) ^ (d j - (k j : ℕ))

/-- Definitional unfolding of `MeasureTheory.mvBernsteinPoly`. -/
theorem mvBernsteinPoly_def {n : ℕ} (d : Fin n → ℕ) (k : (j : Fin n) → Fin (d j + 1)) :
    mvBernsteinPoly d k =
      ∏ j : Fin n, MvPolynomial.C ((d j).choose (k j) : ℝ) *
        MvPolynomial.X j ^ (k j : ℕ) * (1 - MvPolynomial.X j) ^ (d j - (k j : ℕ)) := id rfl

/-- Evaluating `mvBernsteinPoly d k` at `ζ : Fin n → ℝ` recovers `Polynomial.mvBernsteinBasis`. -/
@[simp, grind =]
theorem eval_mvBernsteinPoly {n : ℕ} (d : Fin n → ℕ) (k : (j : Fin n) → Fin (d j + 1))
    (ζ : Fin n → ℝ) :
    MvPolynomial.eval ζ (mvBernsteinPoly d k) = Polynomial.mvBernsteinBasis d k ζ := by
  rw [mvBernsteinPoly_def, Polynomial.mvBernsteinBasis_def, map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by simp

/-- Factorization of `mvBernsteinPoly d k` into its product of binomial coefficients times the
unweighted Bernstein monomial `∏ j, X j ^ k j * (1 - X j) ^ (d j - k j)`. -/
theorem mvBernsteinPoly_eq_C_prod_choose_mul {n : ℕ} (d : Fin n → ℕ)
    (k : (j : Fin n) → Fin (d j + 1)) :
    mvBernsteinPoly d k =
      MvPolynomial.C (∏ j : Fin n, ((d j).choose (k j) : ℝ)) *
        ∏ j : Fin n, MvPolynomial.X j ^ (k j : ℕ) *
          (1 - MvPolynomial.X j) ^ (d j - (k j : ℕ)) := by
  rw [mvBernsteinPoly_def, map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- Partition-of-unity identity `∑ k, mvBernsteinPoly d k = 1` in `MvPolynomial (Fin n) ℝ`. -/
theorem sum_mvBernsteinPoly {n : ℕ} (d : Fin n → ℕ) :
    ∑ k : (j : Fin n) → Fin (d j + 1), mvBernsteinPoly d k = 1 := by
  apply MvPolynomial.funext; intro ζ
  rw [map_sum]; simp_rw [eval_mvBernsteinPoly]; rw [Polynomial.sum_mvBernsteinBasis, map_one]

/-- Monomial-to-Bernstein conversion identity directly in `MvPolynomial (Fin n) ℝ`. -/
theorem sum_monomial_eq_sum_mvBernsteinPoly {n : ℕ} (d : Fin n → ℕ)
    (a : ((j : Fin n) → Fin (d j + 1)) → ℝ) :
    ∑ ν : (j : Fin n) → Fin (d j + 1),
        MvPolynomial.C (a ν) * ∏ j : Fin n, MvPolynomial.X j ^ (ν j : ℕ) =
      ∑ i : (j : Fin n) → Fin (d j + 1),
        MvPolynomial.C (∑ ν ∈ Finset.univ.filter (· ≤ i),
          a ν * ∏ j : Fin n,
            (((i j : ℕ).choose (ν j : ℕ) : ℝ) / ((d j).choose (ν j : ℕ) : ℝ))) *
          mvBernsteinPoly d i := by
  apply MvPolynomial.funext; intro ζ
  simp only [map_sum, map_mul, MvPolynomial.eval_C, map_prod, map_pow, MvPolynomial.eval_X,
    eval_mvBernsteinPoly]
  exact Polynomial.sum_monomial_eq_sum_mvBernsteinBasis d a ζ

/-- Multivariate Bernstein $L^1$ variation sum of multi-degree `d : Fin n → ℕ` for a sequence
`s : (Fin n → ℕ) → ℝ`. -/
def mvBernsteinL1Sum {n : ℕ} (s : (Fin n → ℕ) → ℝ) (d : Fin n → ℕ) : ℝ :=
  ∑ k : (j : Fin n) → Fin (d j + 1), |mvRieszFunctional s (mvBernsteinPoly d k)|

/-- Definitional unfolding of `MeasureTheory.mvBernsteinL1Sum`. -/
theorem mvBernsteinL1Sum_def {n : ℕ} (s : (Fin n → ℕ) → ℝ) (d : Fin n → ℕ) :
    mvBernsteinL1Sum s d =
      ∑ k : (j : Fin n) → Fin (d j + 1), |mvRieszFunctional s (mvBernsteinPoly d k)| := id rfl

/-- `mvBernsteinL1Sum s d` is nonnegative for every `s` and `d`. -/
theorem mvBernsteinL1Sum_nonneg {n : ℕ} (s : (Fin n → ℕ) → ℝ) (d : Fin n → ℕ) :
    0 ≤ mvBernsteinL1Sum s d :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Equivalent formulation of `mvBernsteinL1Sum s d` with the nonnegative binomial product factored
outside `|·|`. -/
theorem mvBernsteinL1Sum_eq_sum_choose_mul_abs {n : ℕ} (s : (Fin n → ℕ) → ℝ) (d : Fin n → ℕ) :
    mvBernsteinL1Sum s d =
      ∑ k : (j : Fin n) → Fin (d j + 1),
        (∏ j : Fin n, ((d j).choose (k j) : ℝ)) *
          |mvRieszFunctional s
            (∏ j : Fin n, MvPolynomial.X j ^ (k j : ℕ) *
              (1 - MvPolynomial.X j) ^ (d j - (k j : ℕ)))| := by
  rw [mvBernsteinL1Sum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hnn : 0 ≤ ∏ j : Fin n, ((d j).choose (k j) : ℝ) :=
    Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  rw [mvBernsteinPoly_eq_C_prod_choose_mul, ← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul,
    abs_mul, abs_of_nonneg hnn]

/-- Triangle inequality for `mvBernsteinL1Sum` under addition of sequences. -/
theorem mvBernsteinL1Sum_add_le {n : ℕ} (s₁ s₂ : (Fin n → ℕ) → ℝ) (d : Fin n → ℕ) :
    mvBernsteinL1Sum (s₁ + s₂) d ≤ mvBernsteinL1Sum s₁ d + mvBernsteinL1Sum s₂ d := by
  rw [mvBernsteinL1Sum_def, mvBernsteinL1Sum_def, mvBernsteinL1Sum_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [mvRieszFunctional_add_seq]; exact abs_add_le _ _

/-- Univariate Bernstein $L^1$ variation sum of degree `d : ℕ` for a sequence `s : ℕ → ℝ`. -/
def bernsteinL1Sum (s : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (d + 1),
    (d.choose k : ℝ) *
      |TauCeti.hausdorffPolyFunctional s (Polynomial.X ^ k * (1 - Polynomial.X) ^ (d - k))|

/-- Definitional unfolding of `MeasureTheory.bernsteinL1Sum`. -/
theorem bernsteinL1Sum_def (s : ℕ → ℝ) (d : ℕ) :
    bernsteinL1Sum s d =
      ∑ k ∈ Finset.range (d + 1), (d.choose k : ℝ) *
        |TauCeti.hausdorffPolyFunctional s
          (Polynomial.X ^ k * (1 - Polynomial.X) ^ (d - k))| := id rfl

/-- `bernsteinL1Sum s d` is nonnegative for every `s` and `d`. -/
theorem bernsteinL1Sum_nonneg (s : ℕ → ℝ) (d : ℕ) : 0 ≤ bernsteinL1Sum s d :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)

/-- Equivalent formulation of `bernsteinL1Sum` in terms of `bernsteinPolynomial ℝ d k`. -/
theorem bernsteinL1Sum_eq_sum_bernsteinPolynomial (s : ℕ → ℝ) (d : ℕ) :
    bernsteinL1Sum s d =
      ∑ k ∈ Finset.range (d + 1),
        |TauCeti.hausdorffPolyFunctional s (bernsteinPolynomial ℝ d k)| := by
  rw [bernsteinL1Sum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpoly : bernsteinPolynomial ℝ d k =
      (d.choose k : ℝ) • (Polynomial.X ^ k * (1 - Polynomial.X) ^ (d - k)) := by
    rw [bernsteinPolynomial, Polynomial.smul_eq_C_mul, map_natCast, mul_assoc]
  exact (by rw [hpoly, map_smul, smul_eq_mul, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (d.choose k))] :
      |TauCeti.hausdorffPolyFunctional s _| = _).symm

/-- Bridge from `bernsteinL1Sum` to `mvBernsteinL1Sum` at dimension `n = 1`. -/
theorem bernsteinL1Sum_eq_mvBernsteinL1Sum_fin1 (s : ℕ → ℝ) (d : ℕ) :
    bernsteinL1Sum s d =
      mvBernsteinL1Sum (fun α : Fin 1 → ℕ ↦ s (α 0)) (fun _ : Fin 1 ↦ d) := by
  rw [bernsteinL1Sum_def, mvBernsteinL1Sum_eq_sum_choose_mul_abs,
    ← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (d.choose k : ℝ) *
      |TauCeti.hausdorffPolyFunctional s
        (Polynomial.X ^ k * (1 - Polynomial.X) ^ (d - k))|)]
  let e : Fin (d + 1) ≃ ((_ : Fin 1) → Fin (d + 1)) :=
    (Equiv.funUnique (Fin 1) (Fin (d + 1))).symm
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk0 : (e k 0 : ℕ) = (k : ℕ) := rfl
  simp only [Fin.prod_univ_one, hk0]
  congr 2; rw [hausdorffPolyFunctional_eq_mvRieszFunctional_fin1]; congr 1
  simp only [map_mul, map_pow, map_sub, map_one]
  have hX : (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).symm Polynomial.X = MvPolynomial.X 0 := by
    simp [MvPolynomial.uniqueAlgEquiv_symm_apply]
  rw [hX]

/-- Bridge from `mvBernsteinL1Sum` at dimension `n = 1` to `bernsteinL1Sum`. -/
theorem mvBernsteinL1Sum_fin1_eq_bernsteinL1Sum (s : (Fin 1 → ℕ) → ℝ) (d : Fin 1 → ℕ) :
    mvBernsteinL1Sum s d = bernsteinL1Sum (fun k ↦ s (fun _ ↦ k)) (d 0) := by
  rw [bernsteinL1Sum_eq_mvBernsteinL1Sum_fin1]
  have hs : s = fun α : Fin 1 → ℕ ↦ s (fun _ ↦ α 0) := by
    funext α; congr 1; funext j; rw [Subsingleton.elim j 0]
  have hd : d = fun _ : Fin 1 ↦ d 0 := by funext j; rw [Subsingleton.elim j 0]
  conv_lhs => rw [hs, hd]

end BernsteinL1

end MeasureTheory
