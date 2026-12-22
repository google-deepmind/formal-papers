module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import TauCeti.Analysis.Complex.FiniteOrder

import PaperLib.Analysis.SeveralComplexVariables.BorelUnitSum
import PaperLib.Analysis.SeveralComplexVariables.LinePolynomiality
import PaperLib.Analysis.SeveralComplexVariables.PolydiscDivision
import PaperLib.Analysis.SeveralComplexVariables.SliceFactorization
import PaperLib.Analysis.SeveralComplexVariables.SliceRootBounds
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Meromorphic.NormalForm
import TauCeti.Analysis.Complex.DivisorFactorization
import TauCeti.Analysis.Complex.GrowthOrder.Exponential
import TauCeti.Analysis.Complex.Liouville
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.Meromorphic.Divisor
import TauCeti.Analysis.Meromorphic.Order

/-!
# Finite-Order Entire Functions and Polynomial-Exponential Divisor Factorization

This module develops multivariate growth-order and transcendence predicates on $\mathbb{C}^\iota$
together with univariate and multivariate polynomial-exponential divisor factorization theorems
for entire functions of finite order.

## Main declarations

* `Complex.MvOrderLE`, `Complex.IsFiniteMvOrder`, `Complex.IsTranscendentalMvEntire`:
  growth-order upper bounds (`f = O(exp ‖z‖ ^ A')` for all `A' > A`), finite-order membership,
  and multivariate transcendence on `(ι → ℂ) → ℂ` for `[Fintype ι]`, closed under ring operations,
  translations, and complex-line pullbacks into `TauCeti.OrderLE` and `TauCeti.IsFiniteOrder`.
* `Complex.exists_polynomial_mul_exp_of_mul_eq_polynomial`: univariate finite-order Hadamard
  divisor factorization for factors of nonzero polynomials.
* `Complex.exists_poly_eq_exp_of_ne_zero`,
  `Complex.exists_poly_mul_exp_of_mul_eq_poly`,
  `Complex.exists_poly_mul_exp_of_mul_eq_poly_mul_exp`: multivariate finite-order Hadamard
  factorizations on `Fin n → ℂ` for zero-free entire functions and factors of `Q` or `Q * exp g`.
* `Complex.not_isFiniteMvOrder_cexp_comp_cexp`, `Complex.not_exists_poly_mul_exp_sin`:
  base-case and sharpness witnesses showing that finite order is essential and that transcendental
  finite-order entire functions need not admit a `Q * exp P` factorization.

## References

* Molla Basir Ahamed, Sanju Mandal, *Characterization of solutions of refined Fermat-type
  functional equations in $ \mathbb{C}^n $*, arXiv:2307.05549 (2023) (source licensed under CC
  BY 4.0).
-/

public section

open Filter Asymptotics Bornology Topology Metric Set

namespace Complex

/-! ### Multivariate growth order and transcendence -/

section MultivariateOrder

variable {ι : Type*} [Fintype ι] {f g : (ι → ℂ) → ℂ} {A B : ℝ}

/-- `f : (ι → ℂ) → ℂ` has multivariate growth order at most `A` if for every `A' > A`,
`f z = O(exp ‖z‖ ^ A')` as `‖z‖ → ∞` in the sup-norm on `ι → ℂ`. -/
def MvOrderLE (f : (ι → ℂ) → ℂ) (A : ℝ) : Prop :=
  ∀ A' > A, f =O[cobounded (ι → ℂ)] fun z ↦ Real.exp (‖z‖ ^ A')

/-- Defining characterization of `MvOrderLE`. -/
theorem mvOrderLE_def :
    MvOrderLE f A ↔ ∀ A' > A, f =O[cobounded (ι → ℂ)] fun z ↦ Real.exp (‖z‖ ^ A') :=
  Iff.rfl

/-- Explicit constant-radius characterization of `MvOrderLE`. -/
theorem mvOrderLE_iff :
    MvOrderLE f A ↔
      ∀ A' > A, ∃ C > 0, ∃ R : ℝ, ∀ z : ι → ℂ, R ≤ ‖z‖ → ‖f z‖ ≤ C * Real.exp (‖z‖ ^ A') := by
  refine forall₂_congr fun A' _ ↦ ⟨fun h ↦ ?_, fun ⟨C, _, R, hCR⟩ ↦ ?_⟩
  · obtain ⟨C, hC, hb⟩ := h.exists_pos
    obtain ⟨R, _, hR⟩ := hasBasis_cobounded_norm.mem_iff.mp hb.bound
    refine ⟨C, hC, R, fun z hz ↦ ?_⟩
    simpa only [mem_ofPred_eq, Real.norm_eq_abs, Real.abs_exp] using hR hz
  · refine IsBigO.of_bound C ?_
    filter_upwards [eventually_cobounded_le_norm R] with z hz
    simpa only [Real.norm_eq_abs, Real.abs_exp] using hCR z hz

/-- Multivariate order at most `A` implies order at most every `B ≥ A`. -/
theorem MvOrderLE.mono (h : MvOrderLE f A) (hAB : A ≤ B) : MvOrderLE f B :=
  fun A' hA' ↦ h A' (hAB.trans_lt hA')

/-- A sum of two functions of multivariate order at most `A` has order at most `A`. -/
theorem MvOrderLE.add (hf : MvOrderLE f A) (hg : MvOrderLE g A) :
    MvOrderLE (fun z ↦ f z + g z) A :=
  fun A' hA' ↦ (hf A' hA').add (hg A' hA')

/-- A difference of two functions of multivariate order at most `A` has order at most `A`. -/
theorem MvOrderLE.sub (hf : MvOrderLE f A) (hg : MvOrderLE g A) :
    MvOrderLE (fun z ↦ f z - g z) A :=
  fun A' hA' ↦ (hf A' hA').sub (hg A' hA')

/-- The negation of a function of multivariate order at most `A` has order at most `A`. -/
theorem MvOrderLE.neg (hf : MvOrderLE f A) : MvOrderLE (fun z ↦ -f z) A :=
  fun A' hA' ↦ (hf A' hA').neg_left

/-- A product of two functions of multivariate order at most `A` has order at most `A`. -/
theorem MvOrderLE.mul (hf : MvOrderLE f A) (hg : MvOrderLE g A) :
    MvOrderLE (fun z ↦ f z * g z) A := by
  intro A' hA'
  have h₁ : A < (A + A') / 2 := by linarith
  have h₂ : (A + A') / 2 < A' := by linarith
  refine ((hf _ h₁).mul (hg _ h₁)).trans <|
    (TauCeti.isBigO_exp_mul_norm_rpow (E := ι → ℂ) 2 h₂).congr_left fun z ↦ ?_
  rw [← Real.exp_add, two_mul]

/-- Constant functions have multivariate order at most `A` for every `A : ℝ`. -/
@[simp]
theorem mvOrderLE_const (c : ℂ) (A : ℝ) : MvOrderLE (fun _ : ι → ℂ ↦ c) A := fun A' _ ↦
  (isBigO_const_one ℝ c _).trans <| isBigO_of_le _ fun z ↦ by
    simpa using Real.one_le_exp (Real.rpow_nonneg (norm_nonneg z) A')

/-- Every multivariate polynomial evaluation has multivariate growth order at most `0`. -/
theorem mvOrderLE_mvPolynomial_eval (P : MvPolynomial ι ℂ) :
    MvOrderLE (fun z ↦ MvPolynomial.eval z P) 0 := by
  intro A' hA'
  obtain ⟨C, _, hC⟩ := norm_mvPolynomial_eval_le P
  refine (IsBigO.of_bound (C * 2 ^ P.totalDegree) ?_).trans
    (TauCeti.isBigO_norm_pow_exp_norm_rpow (E := ι → ℂ) P.totalDegree hA')
  filter_upwards [eventually_cobounded_le_norm (1 : ℝ)] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg z) _)]
  calc ‖MvPolynomial.eval z P‖ ≤ C * (1 + ‖z‖) ^ P.totalDegree := hC z
    _ ≤ C * (2 * ‖z‖) ^ P.totalDegree := by gcongr; linarith
    _ = C * 2 ^ P.totalDegree * ‖z‖ ^ P.totalDegree := by rw [mul_pow]; ring

/-- `z ↦ exp (P(z))` has multivariate growth order at most `P.totalDegree`. -/
theorem mvOrderLE_cexp_mvPolynomial_eval (P : MvPolynomial ι ℂ) :
    MvOrderLE (fun z ↦ Complex.exp (MvPolynomial.eval z P)) (P.totalDegree : ℝ) := by
  intro A' hA'
  obtain ⟨C, _, hC⟩ := norm_mvPolynomial_eval_le P
  refine (IsBigO.of_bound 1 ?_).trans
    (TauCeti.isBigO_exp_mul_norm_rpow (E := ι → ℂ) (C * 2 ^ P.totalDegree) hA')
  filter_upwards [eventually_cobounded_le_norm (1 : ℝ)] with z hz
  simp only [norm_exp, Real.norm_eq_abs, Real.abs_exp, one_mul, Real.exp_le_exp, Real.rpow_natCast]
  calc (MvPolynomial.eval z P).re ≤ ‖MvPolynomial.eval z P‖ := re_le_norm _
    _ ≤ C * (1 + ‖z‖) ^ P.totalDegree := hC z
    _ ≤ C * (2 * ‖z‖) ^ P.totalDegree := by gcongr; linarith
    _ = C * 2 ^ P.totalDegree * ‖z‖ ^ P.totalDegree := by rw [mul_pow]; ring

/-- Translation preserves multivariate growth order upper bounds. -/
theorem MvOrderLE.comp_add (hf : MvOrderLE f A) (z₀ : ι → ℂ) :
    MvOrderLE (fun z ↦ f (z₀ + z)) A := by
  intro A' hA'
  have h₁ : A < (A + A') / 2 := by linarith
  have h₂ : (A + A') / 2 < A' := by linarith
  have ht : Tendsto (fun z : ι → ℂ ↦ z₀ + z) (cobounded (ι → ℂ)) (cobounded (ι → ℂ)) :=
    tendsto_const_add_cobounded z₀
  refine ((hf _ h₁).comp_tendsto ht).trans ?_
  rcases le_or_gt ((A + A') / 2) 0 with h₀ | h₀
  · refine IsBigO.of_bound (Real.exp 1) ?_
    filter_upwards [ht.eventually (eventually_cobounded_le_norm 1)] with z hz
    have h₃ : 1 ≤ Real.exp (‖z‖ ^ A') := Real.one_le_exp (Real.rpow_nonneg (norm_nonneg z) _)
    have h₄ : ‖z₀ + z‖ ^ ((A + A') / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hz h₀
    simp only [Function.comp_apply, Real.norm_eq_abs, Real.abs_exp]
    calc Real.exp (‖z₀ + z‖ ^ ((A + A') / 2)) ≤ Real.exp 1 := Real.exp_le_exp.2 h₄
      _ ≤ Real.exp 1 * Real.exp (‖z‖ ^ A') := le_mul_of_one_le_right (Real.exp_pos 1).le h₃
  · refine (IsBigO.of_bound 1 ?_).trans
      (TauCeti.isBigO_exp_mul_norm_rpow (E := ι → ℂ) ((‖z₀‖ + 1) ^ ((A + A') / 2)) h₂)
    filter_upwards [eventually_cobounded_le_norm 1] with z hz
    simp only [Function.comp_apply, Real.norm_eq_abs, Real.abs_exp, one_mul, Real.exp_le_exp]
    rw [← Real.mul_rpow (by positivity) (norm_nonneg z)]
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ h₀.le
    calc ‖z₀ + z‖ ≤ ‖z₀‖ * 1 + ‖z‖ := by rw [mul_one]; exact norm_add_le _ _
      _ ≤ ‖z₀‖ * ‖z‖ + ‖z‖ := by gcongr
      _ = (‖z₀‖ + 1) * ‖z‖ := by ring

/-- Restricting to any complex affine line `t ↦ z₀ + t • v` preserves growth order bounds. -/
theorem MvOrderLE.comp_line (hf : MvOrderLE f A) (z₀ v : ι → ℂ) :
    TauCeti.OrderLE (fun t : ℂ ↦ f (z₀ + t • v)) A := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [smul_zero, add_zero]
    exact TauCeti.orderLE_const (f z₀) A
  refine TauCeti.orderLE_def.mpr fun A' hA' ↦ ?_
  have h₁ : A < (A + A') / 2 := by linarith
  have h₂ : (A + A') / 2 < A' := by linarith
  have ht : Tendsto (fun t : ℂ ↦ z₀ + t • v) (cobounded ℂ) (cobounded (ι → ℂ)) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    have hnorm0 : Tendsto (fun t : ℂ ↦ ‖t‖) (cobounded ℂ) atTop :=
      tendsto_norm_atTop_iff_cobounded.2 tendsto_id
    have hnorm : Tendsto (fun t : ℂ ↦ ‖t‖ * ‖v‖ - ‖z₀‖) (cobounded ℂ) atTop :=
      Filter.Tendsto.atTop_add (hnorm0.atTop_mul_const (norm_pos_iff.2 hv)) tendsto_const_nhds
    refine tendsto_atTop_mono (fun t ↦ ?_) hnorm
    calc ‖t‖ * ‖v‖ - ‖z₀‖ = ‖t • v‖ - ‖z₀‖ := by rw [norm_smul]
      _ ≤ ‖z₀ + t • v‖ := by
        have htri := norm_sub_norm_le (t • v) (-z₀)
        rw [norm_neg, sub_neg_eq_add, add_comm] at htri
        exact htri
  refine ((hf _ h₁).comp_tendsto ht).trans ?_
  rcases le_or_gt ((A + A') / 2) 0 with h₀ | h₀
  · refine IsBigO.of_bound (Real.exp 1) ?_
    filter_upwards [ht.eventually (eventually_cobounded_le_norm 1)] with t ht1
    have h₃ : 1 ≤ Real.exp (‖t‖ ^ A') := Real.one_le_exp (Real.rpow_nonneg (norm_nonneg t) _)
    have h₄ : ‖z₀ + t • v‖ ^ ((A + A') / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 h₀
    simp only [Function.comp_apply, Real.norm_eq_abs, Real.abs_exp]
    calc Real.exp (‖z₀ + t • v‖ ^ ((A + A') / 2)) ≤ Real.exp 1 := Real.exp_le_exp.2 h₄
      _ ≤ Real.exp 1 * Real.exp (‖t‖ ^ A') := le_mul_of_one_le_right (Real.exp_pos 1).le h₃
  · refine (IsBigO.of_bound 1 ?_).trans
      (TauCeti.isBigO_exp_mul_norm_rpow (E := ℂ) ((‖z₀‖ + ‖v‖) ^ ((A + A') / 2)) h₂)
    filter_upwards [eventually_cobounded_le_norm 1] with t ht1
    simp only [Function.comp_apply, Real.norm_eq_abs, Real.abs_exp, one_mul, Real.exp_le_exp]
    rw [← Real.mul_rpow (by positivity) (norm_nonneg t)]
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ h₀.le
    calc ‖z₀ + t • v‖ ≤ ‖z₀‖ * 1 + ‖t‖ * ‖v‖ := by
          rw [mul_one, ← norm_smul]; exact norm_add_le _ _
      _ ≤ ‖z₀‖ * ‖t‖ + ‖t‖ * ‖v‖ := by gcongr
      _ = (‖z₀‖ + ‖v‖) * ‖t‖ := by ring

/-- `f : (ι → ℂ) → ℂ` has finite multivariate order if `MvOrderLE f A` holds for some `A : ℝ`. -/
def IsFiniteMvOrder (f : (ι → ℂ) → ℂ) : Prop :=
  ∃ A : ℝ, MvOrderLE f A

/-- Defining characterization of `IsFiniteMvOrder`. -/
theorem isFiniteMvOrder_def : IsFiniteMvOrder f ↔ ∃ A : ℝ, MvOrderLE f A :=
  Iff.rfl

/-- Finite multivariate order is witnessed by a nonnegative order bound. -/
theorem isFiniteMvOrder_iff : IsFiniteMvOrder f ↔ ∃ A : ℝ, 0 ≤ A ∧ MvOrderLE f A :=
  ⟨fun ⟨A, hA⟩ ↦ ⟨max A 0, le_max_right _ _, hA.mono (le_max_left _ _)⟩,
    fun ⟨A, _, hA⟩ ↦ ⟨A, hA⟩⟩

/-- Every finite-order function admits a nonnegative upper bound on its order. -/
theorem IsFiniteMvOrder.exists_nonneg (h : IsFiniteMvOrder f) :
    ∃ A : ℝ, 0 ≤ A ∧ MvOrderLE f A :=
  isFiniteMvOrder_iff.mp h

/-- The sum of two finite-order functions has finite order. -/
theorem IsFiniteMvOrder.add (hf : IsFiniteMvOrder f) (hg : IsFiniteMvOrder g) :
    IsFiniteMvOrder (fun z ↦ f z + g z) := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  exact ⟨max A B, (hA.mono (le_max_left A B)).add (hB.mono (le_max_right A B))⟩

/-- The difference of two finite-order functions has finite order. -/
theorem IsFiniteMvOrder.sub (hf : IsFiniteMvOrder f) (hg : IsFiniteMvOrder g) :
    IsFiniteMvOrder (fun z ↦ f z - g z) := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  exact ⟨max A B, (hA.mono (le_max_left A B)).sub (hB.mono (le_max_right A B))⟩

/-- The negation of a finite-order function has finite order. -/
theorem IsFiniteMvOrder.neg (hf : IsFiniteMvOrder f) : IsFiniteMvOrder (fun z ↦ -f z) := by
  obtain ⟨A, hA⟩ := hf
  exact ⟨A, hA.neg⟩

/-- The product of two finite-order functions has finite order. -/
theorem IsFiniteMvOrder.mul (hf : IsFiniteMvOrder f) (hg : IsFiniteMvOrder g) :
    IsFiniteMvOrder (fun z ↦ f z * g z) := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  exact ⟨max A B, (hA.mono (le_max_left A B)).mul (hB.mono (le_max_right A B))⟩

/-- Constant functions have finite multivariate order. -/
@[simp]
theorem isFiniteMvOrder_const (c : ℂ) : IsFiniteMvOrder (fun _ : ι → ℂ ↦ c) :=
  ⟨0, mvOrderLE_const c 0⟩

/-- Multivariate polynomials have finite growth order. -/
theorem isFiniteMvOrder_mvPolynomial_eval (P : MvPolynomial ι ℂ) :
    IsFiniteMvOrder (fun z ↦ MvPolynomial.eval z P) :=
  ⟨0, mvOrderLE_mvPolynomial_eval P⟩

/-- Exponentials of multivariate polynomials have finite growth order. -/
theorem isFiniteMvOrder_cexp_mvPolynomial_eval (P : MvPolynomial ι ℂ) :
    IsFiniteMvOrder (fun z ↦ Complex.exp (MvPolynomial.eval z P)) :=
  ⟨(P.totalDegree : ℝ), mvOrderLE_cexp_mvPolynomial_eval P⟩

/-- Translation preserves finite multivariate order. -/
theorem IsFiniteMvOrder.comp_add (hf : IsFiniteMvOrder f) (z₀ : ι → ℂ) :
    IsFiniteMvOrder (fun z ↦ f (z₀ + z)) := by
  obtain ⟨A, hA⟩ := hf
  exact ⟨A, hA.comp_add z₀⟩

/-- Restriction to any complex affine line preserves finite growth order. -/
theorem IsFiniteMvOrder.comp_line (hf : IsFiniteMvOrder f) (z₀ v : ι → ℂ) :
    TauCeti.IsFiniteOrder (fun t : ℂ ↦ f (z₀ + t • v)) := by
  obtain ⟨A, hA⟩ := hf
  exact TauCeti.isFiniteOrder_def.mpr ⟨A, hA.comp_line z₀ v⟩

/-- For a continuous function on `ι → ℂ` (`[Fintype ι]`), finite multivariate order is equivalent
to a global bound `‖f z‖ ≤ C * exp (‖z‖ ^ A)` with positive constants. -/
theorem isFiniteMvOrder_iff_exists_bound (hf : Continuous f) :
    IsFiniteMvOrder f ↔
      ∃ A : ℝ, 0 < A ∧ ∃ C > 0, ∀ z : ι → ℂ, ‖f z‖ ≤ C * Real.exp (‖z‖ ^ A) := by
  constructor
  · intro h
    obtain ⟨A, hA0, hA⟩ := h.exists_nonneg
    let B := A + 1
    have hB : A < B := by dsimp [B]; linarith
    have hB0 : 0 < B := by dsimp [B]; linarith
    let g : (ι → ℂ) → ℝ := fun z ↦ Real.exp (‖z‖ ^ B)
    have hg : Continuous g :=
      Real.continuous_exp.comp (continuous_norm.rpow_const fun _ ↦ Or.inr hB0.le)
    have hq : Continuous (fun z ↦ ‖f z‖ / g z) :=
      hf.norm.div hg (fun _ ↦ Real.exp_ne_zero _)
    have hO : (fun z ↦ ‖f z‖ / g z) =O[cocompact (ι → ℂ)] (1 : (ι → ℂ) → ℝ) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact (div_isBoundedUnder_of_isBigO (hA B hB).norm_left).isBigO_const one_ne_zero
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hq.isBounded_range_iff_isBigO.mpr hO)
    refine ⟨B, hB0, max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun z ↦ ?_⟩
    apply (div_le_iff₀ (Real.exp_pos _)).mp
    exact (le_abs_self _).trans ((hC _ (Set.mem_range_self z)).trans (le_max_left _ _))
  · rintro ⟨A, _, C, _, hC⟩
    refine ⟨A, mvOrderLE_def.mpr fun B hB ↦ ?_⟩
    have hO : f =O[cobounded (ι → ℂ)] (fun z ↦ Real.exp (‖z‖ ^ A)) :=
      IsBigO.of_bound C (Eventually.of_forall fun z ↦ by simpa using hC z)
    exact hO.trans (by simpa using TauCeti.isBigO_exp_mul_norm_rpow (E := ι → ℂ) 1 hB)

omit [Fintype ι] in
/-- `f : (ι → ℂ) → ℂ` is a transcendental multivariate entire function if it is entire and does
not coincide with the evaluation of any multivariate polynomial. -/
def IsTranscendentalMvEntire (f : (ι → ℂ) → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∀ P : MvPolynomial ι ℂ, f ≠ fun z ↦ MvPolynomial.eval z P

omit [Fintype ι] in
/-- Defining characterization of `IsTranscendentalMvEntire`. -/
theorem isTranscendentalMvEntire_def :
    IsTranscendentalMvEntire f ↔
      Differentiable ℂ f ∧ ∀ P : MvPolynomial ι ℂ, f ≠ fun z ↦ MvPolynomial.eval z P :=
  Iff.rfl

omit [Fintype ι] in
/-- Pointwise non-polynomial characterization of `IsTranscendentalMvEntire`. -/
theorem isTranscendentalMvEntire_iff :
    IsTranscendentalMvEntire f ↔
      Differentiable ℂ f ∧ ¬ ∃ P : MvPolynomial ι ℂ, ∀ z, f z = MvPolynomial.eval z P :=
  and_congr_right fun _ ↦ ⟨fun h ⟨P, hP⟩ ↦ h P (funext hP), fun h P hP ↦ h ⟨P, congrFun hP⟩⟩

end MultivariateOrder

/-! ### Univariate finite-order polynomial-exponential divisor factorization -/

section UnivariateFactorization

private lemma divisor_linear_pow_eval (w : ℂ) (m : ℕ) (z : ℂ) :
    MeromorphicOn.divisor (fun x : ℂ ↦ (Polynomial.X - Polynomial.C w).eval x ^ m) univ z =
      if z = w then (m : ℤ) else 0 := by
  have hana : AnalyticOnNhd ℂ (fun x : ℂ ↦ (Polynomial.X - Polynomial.C w).eval x ^ m) univ :=
    fun x _ ↦ (((Polynomial.X - Polynomial.C w).differentiable.analyticAt x).pow m)
  rw [MeromorphicOn.divisor_eq_analyticOrderNatAt hana.meromorphicOn (hana z trivial) trivial]
  by_cases hzw : z = w
  · subst hzw
    let f : ℂ → ℂ := id - fun _ ↦ z
    have hf : AnalyticAt ℂ f z := analyticAt_id.sub analyticAt_const
    have h1 : analyticOrderAt f z = 1 := by
      have h1m : ENat.map (Nat.cast : ℕ → ℤ) (analyticOrderAt (fun x : ℂ ↦ x - z) z) =
          ENat.map (Nat.cast : ℕ → ℤ) (1 : ℕ) := by
        have hf_eq : (fun x : ℂ ↦ x - z) = f := rfl
        rw [hf_eq, ← hf.meromorphicOrderAt_eq]
        exact meromorphicOrderAt_id_sub_const
      exact WithTop.map_injective Nat.cast_injective h1m
    have hpow : analyticOrderAt (fun x : ℂ ↦ (Polynomial.X - Polynomial.C z).eval x ^ m) z = m := by
      have heq : (fun x : ℂ ↦ (Polynomial.X - Polynomial.C z).eval x ^ m) = f ^ m := by
        ext x; simp [f]
      rw [heq, analyticOrderAt_pow hf, h1, nsmul_eq_mul, mul_one]
    simp [analyticOrderNatAt, hpow, -Polynomial.eval_sub]
  · have hne : (Polynomial.X - Polynomial.C w).eval z ^ m ≠ 0 := by
      simp [sub_ne_zero.mpr hzw]
    simp only [analyticOrderNatAt, (hana z trivial).analyticOrderAt_eq_zero.mpr hne,
      ENat.toNat_zero, Nat.cast_zero, hzw, ↓reduceIte]

/-- If the product of two univariate entire functions (with the first of finite order) is a nonzero
polynomial `q`, then `u = q₁ * exp p` and `v = q₂ * exp (-p)` for polynomials `q₁, q₂, p` with
`q₁ * q₂ = q`. -/
theorem exists_polynomial_mul_exp_of_mul_eq_polynomial {u v : ℂ → ℂ}
    (hu : Differentiable ℂ u) (hv : Differentiable ℂ v)
    (hfu : TauCeti.IsFiniteOrder u)
    {q : Polynomial ℂ} (hq : q ≠ 0) (huv : ∀ z, u z * v z = q.eval z) :
    ∃ (q₁ q₂ p : Polynomial ℂ),
      q₁ * q₂ = q ∧
      (∀ z, u z = q₁.eval z * Complex.exp (p.eval z)) ∧
      (∀ z, v z = q₂.eval z * Complex.exp (-p.eval z)) := by
  have hz₀ : ∃ z₀ : ℂ, q.eval z₀ ≠ 0 := by
    by_contra! hall
    exact hq (Polynomial.funext fun z ↦ by simp [hall z])
  obtain ⟨z₀, hqz₀⟩ := hz₀
  have huz₀ : u z₀ ≠ 0 := left_ne_zero_of_mul (by rw [huv z₀]; exact hqz₀)
  have hvz₀ : v z₀ ≠ 0 := right_ne_zero_of_mul (by rw [huv z₀]; exact hqz₀)
  have huA : AnalyticOnNhd ℂ u univ := fun z _ ↦ hu.analyticAt z
  have hvA : AnalyticOnNhd ℂ v univ := fun z _ ↦ hv.analyticAt z
  have hqA : AnalyticOnNhd ℂ q.eval univ := fun z _ ↦ q.differentiable.analyticAt z
  have hdiv_nonneg : ∀ z, 0 ≤ MeromorphicOn.divisor u univ z := fun z ↦ by
    rw [MeromorphicOn.divisor_eq_analyticOrderNatAt huA.meromorphicOn (huA z trivial) trivial]
    exact Nat.cast_nonneg _
  have hvdiv_nonneg : ∀ z, 0 ≤ MeromorphicOn.divisor v univ z := fun z ↦ by
    rw [MeromorphicOn.divisor_eq_analyticOrderNatAt hvA.meromorphicOn (hvA z trivial) trivial]
    exact Nat.cast_nonneg _
  have hdiv_sum : ∀ z,
      MeromorphicOn.divisor u univ z + MeromorphicOn.divisor v univ z =
        MeromorphicOn.divisor q.eval univ z := by
    intro z
    have hmu := huA.meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
      ⟨z₀, trivial, huz₀⟩ (z := z) trivial
    have hmv := hvA.meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
      ⟨z₀, trivial, hvz₀⟩ (z := z) trivial
    have hmq := hqA.meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
      ⟨z₀, trivial, hqz₀⟩ (z := z) trivial
    rw [MeromorphicOn.divisor_apply huA.meromorphicOn trivial,
      MeromorphicOn.divisor_apply hvA.meromorphicOn trivial,
      MeromorphicOn.divisor_apply hqA.meromorphicOn trivial]
    have hprod : u * v = q.eval := funext huv
    have hord := meromorphicOrderAt_mul (huA z trivial).meromorphicAt (hvA z trivial).meromorphicAt
    rw [hprod] at hord
    lift meromorphicOrderAt u z to ℤ using hmu with a ha
    lift meromorphicOrderAt v z to ℤ using hmv with b hb
    lift meromorphicOrderAt q.eval z to ℤ using hmq with c hc
    rw [← WithTop.coe_add] at hord
    have habc := WithTop.coe_eq_coe.mp hord
    simp [habc]
  have hsupp_sub : (MeromorphicOn.divisor u univ).support ⊆ (q.roots.toFinset : Set ℂ) := by
    intro z hz
    rw [Function.mem_support] at hz
    have hu_pos : 0 < MeromorphicOn.divisor u univ z :=
      lt_of_le_of_ne (hdiv_nonneg z) hz.symm
    have hpos : 0 < MeromorphicOn.divisor q.eval univ z := by
      linarith [hu_pos, hvdiv_nonneg z, hdiv_sum z]
    rw [MeromorphicOn.divisor_eq_analyticOrderNatAt hqA.meromorphicOn (hqA z trivial) trivial]
      at hpos
    have hqz : q.eval z = 0 := by
      by_contra hne
      simp only [analyticOrderNatAt, (hqA z trivial).analyticOrderAt_eq_zero.mpr hne,
        ENat.toNat_zero] at hpos
      exact lt_irrefl 0 hpos
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq]
    exact hqz
  classical
  let S : Finset ℂ := q.roots.toFinset.filter (fun z ↦ MeromorphicOn.divisor u univ z ≠ 0)
  have hmemS : ∀ z, z ∈ S ↔ MeromorphicOn.divisor u univ z ≠ 0 := fun z ↦ by
    simp only [S, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hq,
      and_iff_right_iff_imp]
    intro hne
    have hsub := hsupp_sub (Function.mem_support.mpr hne)
    simpa [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq] using hsub
  let q₁ : Polynomial ℂ :=
    ∏ w ∈ S, (Polynomial.X - Polynomial.C w) ^ (MeromorphicOn.divisor u univ w).toNat
  have hq₁_ne : q₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w _ ↦
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero w)
  have hdiv_eq : MeromorphicOn.divisor u univ = MeromorphicOn.divisor q₁.eval univ := by
    ext z
    have hq₁A : AnalyticOnNhd ℂ q₁.eval univ := fun x _ ↦ q₁.differentiable.analyticAt x
    rw [MeromorphicOn.divisor_apply hq₁A.meromorphicOn trivial]
    have heval : q₁.eval =
        ∏ w ∈ S, fun x : ℂ ↦ (Polynomial.X - Polynomial.C w).eval x ^
          (MeromorphicOn.divisor u univ w).toNat := by
      ext x; simp [q₁, Polynomial.eval_prod]
    rw [heval, meromorphicOrderAt_prod fun w _ ↦
      (((Polynomial.X - Polynomial.C w).differentiable.analyticAt z).pow _).meromorphicAt]
    have hterm : ∀ w ∈ S,
        meromorphicOrderAt (fun x : ℂ ↦ (Polynomial.X - Polynomial.C w).eval x ^
          (MeromorphicOn.divisor u univ w).toNat) z =
        ((if z = w then ((MeromorphicOn.divisor u univ w).toNat : ℤ) else 0 : ℤ) : WithTop ℤ) := by
      intro w _
      have hwA : AnalyticOnNhd ℂ
          (fun x : ℂ ↦ (Polynomial.X - Polynomial.C w).eval x ^
            (MeromorphicOn.divisor u univ w).toNat) univ :=
        fun x _ ↦ (((Polynomial.X - Polynomial.C w).differentiable.analyticAt x).pow _)
      have hfin := hwA.meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
        ⟨w + 1, trivial, by simp [add_sub_cancel_left]⟩ (z := z) trivial
      have hdv := divisor_linear_pow_eval w (MeromorphicOn.divisor u univ w).toNat z
      rw [MeromorphicOn.divisor_apply hwA.meromorphicOn trivial] at hdv
      lift meromorphicOrderAt (fun x : ℂ ↦ (Polynomial.X - Polynomial.C w).eval x ^
          (MeromorphicOn.divisor u univ w).toNat) z to ℤ using hfin with k hk
      simp only [WithTop.untop₀_coe] at hdv
      exact congrArg ((↑) : ℤ → WithTop ℤ) hdv
    rw [Finset.sum_congr rfl hterm, ← WithTop.coe_sum, WithTop.untop₀_coe]
    by_cases hzS : z ∈ S
    · simp only [hzS, Int.ofNat_toNat, Finset.sum_ite_eq, ↓reduceIte]
      exact (max_eq_left (hdiv_nonneg z)).symm
    · simp only [hzS, Finset.sum_ite_eq, ↓reduceIte]
      by_contra hne
      exact hzS ((hmemS z).mpr hne)
  have hUc : IsSimplyConnected (univ : Set ℂ) :=
    convex_univ.isSimplyConnected univ_nonempty
  have hq₁_ex : ∃ w ∈ univ, q₁.eval w ≠ 0 := by
    by_contra! hall
    exact hq₁_ne (Polynomial.funext fun z ↦ by simp [hall z (mem_univ z)])
  obtain ⟨L, hLd, hLeq⟩ := TauCeti.exists_differentiableOn_eqOn_mul_exp_of_divisor_eq
    hUc isOpen_univ huA (fun z _ ↦ q₁.differentiable.analyticAt z)
    ⟨z₀, trivial, huz₀⟩ hq₁_ex hdiv_eq
  have hL : Differentiable ℂ L := differentiableOn_univ.mp hLd
  have hu_factor : ∀ z, u z = q₁.eval z * Complex.exp (L z) := fun z ↦ hLeq (mem_univ z)
  have hfin_exp : TauCeti.IsFiniteOrder (fun z ↦ Complex.exp (L z)) := by
    rw [← TauCeti.isFiniteOrder_polynomial_mul_iff hq₁_ne]
    exact hfu.of_isBigO (isBigO_of_le _ fun z ↦ by rw [hu_factor z])
  obtain ⟨A, hA⟩ := TauCeti.isFiniteOrder_def.mp hfin_exp
  obtain ⟨p, -, hp⟩ := hA.exists_eq_polynomial_eval_of_cexp hL
  have hu_poly_exp : ∀ z, u z = q₁.eval z * Complex.exp (p.eval z) := fun z ↦ by
    rw [hu_factor z, hp]
  let g : ℂ → ℂ := fun z ↦ v z * Complex.exp (p.eval z)
  have hg_diff : Differentiable ℂ g := hv.mul p.differentiable.cexp
  have hq₁g : ∀ z, q₁.eval z * g z = q.eval z := fun z ↦ by
    calc q₁.eval z * (v z * Complex.exp (p.eval z))
        = (q₁.eval z * Complex.exp (p.eval z)) * v z := by ring
      _ = u z * v z := by rw [← hu_poly_exp z]
      _ = q.eval z := huv z
  have hg_bigO : g =O[cobounded ℂ] (fun z : ℂ ↦ z ^ q.natDegree) := by
    have h1q₁ : (fun _ : ℂ ↦ (1 : ℂ)) =O[cobounded ℂ] q₁.eval := by
      simpa using Polynomial.isBigO_cobounded_of_degree_le
        (P := (1 : Polynomial ℂ)) (Q := q₁)
        (by simpa using Polynomial.zero_le_degree_iff.mpr hq₁_ne)
    have hq₁g_O : (fun z ↦ q₁.eval z * g z) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ q.natDegree) :=
      q.isBigO_cobounded_pow_natDegree.congr_left fun z ↦ (hq₁g z).symm
    simpa using (h1q₁.mul (isBigO_refl g (cobounded ℂ))).trans hq₁g_O
  obtain ⟨q₂, -, hq₂⟩ := hg_diff.exists_eq_polynomial_eval_of_isBigO_pow hg_bigO
  refine ⟨q₁, q₂, p, Polynomial.funext fun z ↦ ?_, hu_poly_exp, fun z ↦ ?_⟩
  · rw [Polynomial.eval_mul, ← congrFun hq₂ z, hq₁g z]
  · have hg_eval : v z * Complex.exp (p.eval z) = q₂.eval z := congrFun hq₂ z
    calc v z = (v z * Complex.exp (p.eval z)) * Complex.exp (-p.eval z) := by
          rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      _ = q₂.eval z * Complex.exp (-p.eval z) := by rw [hg_eval]

end UnivariateFactorization

/-! ### Multivariate finite-order polynomial-exponential divisor factorization -/

section MultivariateFactorization

private lemma exists_differentiable_eq_cexp_of_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : E → ℂ} (hu : Differentiable ℂ u) (hne : ∀ z, u z ≠ 0) :
    ∃ H : E → ℂ, Differentiable ℂ H ∧ ∀ z, Complex.exp (H z) = u z := by
  have hUc : IsSimplyConnected (univ : Set E) :=
    convex_univ.isSimplyConnected univ_nonempty
  obtain ⟨H, hHc, hHeq⟩ := Complex.exists_continuousOn_eqOn_exp_comp hUc isOpen_univ
    hu.continuous.continuousOn (by rintro ⟨z, -, hz⟩; exact hne z hz)
  have hHcont : Continuous H := continuousOn_univ.mp hHc
  have hHexp : ∀ z, Complex.exp (H z) = u z := fun z ↦ hHeq (mem_univ z)
  refine ⟨H, fun z₀ ↦ ?_, hHexp⟩
  have hcont0 : ContinuousAt (fun z ↦ H z - H z₀) z₀ :=
    (hHcont.sub continuous_const).continuousAt
  have hlim0 : Tendsto (fun z ↦ (H z - H z₀).im) (𝓝 z₀) (𝓝 0) := by
    have h1 : Tendsto (Complex.im ∘ fun z ↦ H z - H z₀) (𝓝 z₀) (𝓝 (0 : ℂ).im) :=
      Complex.continuous_im.continuousAt.tendsto.comp (by simpa using hcont0.tendsto)
    simpa [Function.comp_def] using h1
  have hev : (fun z ↦ H z₀ + Complex.log (u z / Complex.exp (H z₀))) =ᶠ[𝓝 z₀] H := by
    filter_upwards [hlim0.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)]
      with z hz
    have hexp_sub : u z / Complex.exp (H z₀) = Complex.exp (H z - H z₀) := by
      rw [← hHexp z, Complex.exp_sub]
    rw [hexp_sub, Complex.log_exp hz.1 hz.2.le, add_sub_cancel]
  have hslit : u z₀ / Complex.exp (H z₀) ∈ Complex.slitPlane := by
    rw [← hHexp z₀, div_self (Complex.exp_ne_zero _)]
    exact Complex.one_mem_slitPlane
  have h1 : DifferentiableAt ℂ (fun z : E ↦ u z * (Complex.exp (H z₀))⁻¹) z₀ :=
    (hu z₀).mul_const _
  have h2 : DifferentiableAt ℂ (fun z : E ↦ u z / Complex.exp (H z₀)) z₀ := by
    simpa only [div_eq_mul_inv] using h1
  have h3 : DifferentiableAt ℂ
      (fun z : E ↦ H z₀ + Complex.log (u z / Complex.exp (H z₀))) z₀ :=
    DifferentiableAt.const_add (H z₀) (DifferentiableAt.clog h2 hslit)
  exact h3.congr_of_eventuallyEq hev.symm


/-- A zero-free multivariate entire function of finite order on `Fin n → ℂ` is `exp ∘ P.eval`
for some multivariate polynomial `P : MvPolynomial (Fin n) ℂ`. -/
theorem exists_poly_eq_exp_of_ne_zero {n : ℕ} {u : (Fin n → ℂ) → ℂ}
    (hu : Differentiable ℂ u) (hne : ∀ z, u z ≠ 0) (hfin : IsFiniteMvOrder u) :
    ∃ P : MvPolynomial (Fin n) ℂ, ∀ z, u z = Complex.exp (MvPolynomial.eval z P) := by
  obtain ⟨H, hH, hHexp⟩ := exists_differentiable_eq_cexp_of_ne_zero hu hne
  obtain ⟨A, hA0, hA⟩ := hfin.exists_nonneg
  obtain ⟨P, hP⟩ := exists_mvPolynomial_eval_of_forall_line_poly (d := ⌊A⌋₊) hH fun z₀ v ↦ by
    have hline_H : Differentiable ℂ (fun t : ℂ ↦ H (z₀ + t • v)) :=
      hH.comp (differentiable_const z₀ |>.add (differentiable_id.smul_const v))
    have hline_ord : TauCeti.OrderLE (fun t : ℂ ↦ Complex.exp (H (z₀ + t • v))) A :=
      (isBigO_of_le _ fun t ↦ by rw [hHexp _]).orderLE (hA.comp_line z₀ v)
    obtain ⟨p, hpdeg, hp⟩ := hline_ord.exists_eq_polynomial_eval_of_cexp hline_H
    exact ⟨p, hpdeg, congrFun hp⟩
  exact ⟨P, fun z ↦ by rw [← hHexp z, hP z]⟩


private lemma differentiable_mvPolynomial_eval {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ (fun z : Fin n → ℂ ↦ MvPolynomial.eval z P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    have heq : (fun z : Fin n → ℂ ↦ MvPolynomial.eval z (MvPolynomial.monomial d c)) =
        fun z ↦ c * ∏ i : Fin n, z i ^ d i := by
      ext z; simp [MvPolynomial.eval_monomial]
    rw [heq]
    have hprod :
        Differentiable ℂ (fun z : Fin n → ℂ ↦ ∏ i ∈ (Finset.univ : Finset (Fin n)), z i ^ d i) := by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have heq_ins : (fun z : Fin n → ℂ ↦ ∏ i ∈ insert a s, z i ^ d i) =
            fun z ↦ z a ^ d a * ∏ i ∈ s, z i ^ d i := by
          ext z; rw [Finset.prod_insert ha]
        rw [heq_ins]
        exact ((differentiable_apply a).pow _).mul ih
    exact hprod.const_mul c
  | add P Q hP hQ =>
    convert hP.add hQ using 1
    ext z; simp

/-- If the product of two multivariate finite-order entire functions on `Fin n → ℂ` is a nonzero
multivariate polynomial `Q`, then `u = Q₁ * exp P` and `v = Q₂ * exp (-P)` for multivariate
polynomials `Q₁, Q₂, P` with `Q₁ * Q₂ = Q`. -/
theorem exists_poly_mul_exp_of_mul_eq_poly {n : ℕ} {u v : (Fin n → ℂ) → ℂ}
    (hu : Differentiable ℂ u) (hv : Differentiable ℂ v)
    (hfu : IsFiniteMvOrder u) (hfv : IsFiniteMvOrder v)
    {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0)
    (huv : ∀ z, u z * v z = MvPolynomial.eval z Q) :
    ∃ (Q₁ Q₂ P : MvPolynomial (Fin n) ℂ),
      Q₁ * Q₂ = Q ∧
      (∀ z, u z = MvPolynomial.eval z Q₁ * Complex.exp (MvPolynomial.eval z P)) ∧
      (∀ z, v z = MvPolynomial.eval z Q₂ * Complex.exp (-MvPolynomial.eval z P)) := by
  classical
  -- Step 1: pick `z₀` with `Q(z₀) ≠ 0` and reduce to `Q(0) ≠ 0` by translation.
  have hz₀ : ∃ z₀ : Fin n → ℂ, MvPolynomial.eval z₀ Q ≠ 0 := by
    by_contra! hall
    exact hQ (MvPolynomial.funext hall)
  obtain ⟨z₀, hQz₀⟩ := hz₀
  suffices h0 : ∀ {u' v' : (Fin n → ℂ) → ℂ} {Q' : MvPolynomial (Fin n) ℂ},
      Differentiable ℂ u' → Differentiable ℂ v' → IsFiniteMvOrder u' → IsFiniteMvOrder v' →
      MvPolynomial.eval 0 Q' ≠ 0 → (∀ z, u' z * v' z = MvPolynomial.eval z Q') →
      ∃ (Q₁' Q₂' P' : MvPolynomial (Fin n) ℂ),
        Q₁' * Q₂' = Q' ∧
        (∀ z, u' z = MvPolynomial.eval z Q₁' * Complex.exp (MvPolynomial.eval z P')) ∧
        (∀ z, v' z = MvPolynomial.eval z Q₂' * Complex.exp (-MvPolynomial.eval z P')) by
    let Q' : MvPolynomial (Fin n) ℂ := MvPolynomial.shiftAlgEquiv z₀ Q
    have hQ'0 : MvPolynomial.eval 0 Q' ≠ 0 := by
      simpa only [Q', MvPolynomial.eval_shiftAlgEquiv, zero_add] using hQz₀
    obtain ⟨Q₁', Q₂', P', hmul', hu', hv'⟩ := h0
      (hu.comp (differentiable_const z₀ |>.add differentiable_id))
      (hv.comp (differentiable_const z₀ |>.add differentiable_id))
      (hfu.comp_add z₀) (hfv.comp_add z₀) hQ'0
      (fun z ↦ by
        have h1 := huv (z₀ + z)
        simpa [Q', MvPolynomial.eval_shiftAlgEquiv, add_comm] using h1)
    refine ⟨MvPolynomial.shiftAlgEquiv (-z₀) Q₁', MvPolynomial.shiftAlgEquiv (-z₀) Q₂',
      MvPolynomial.shiftAlgEquiv (-z₀) P', ?_, fun z ↦ ?_, fun z ↦ ?_⟩
    · rw [← map_mul, hmul']
      refine MvPolynomial.funext fun z ↦ ?_
      simp [Q', MvPolynomial.eval_shiftAlgEquiv]
    · have h1 := hu' (z - z₀)
      simpa [MvPolynomial.eval_shiftAlgEquiv, add_sub_cancel, sub_eq_add_neg] using h1
    · have h1 := hv' (z - z₀)
      simpa [MvPolynomial.eval_shiftAlgEquiv, add_sub_cancel, sub_eq_add_neg] using h1
  clear! u v Q z₀
  intro u v Q hu hv hfu hfv hQ0 huv
  obtain ⟨Au, hAu⟩ := hfu
  let D : ℕ := Q.totalDegree
  obtain ⟨Q₁, a_z, b_z, p_z, hab_z, ha0_z, hadeg_z, hQ₁_eval, hu_z, hv_z, ⟨B_r, hBr1, hBr⟩,
      ha_eval_cont⟩ :=
    exists_slice_polynomial_factor_of_mul_eq_poly hu
      (fun z ↦ by
        have heq_u : (fun t : ℂ ↦ u (0 + t • z)) = fun t ↦ u (t • z) :=
          funext fun t ↦ by simp
        rw [← heq_u]
        exact hAu.comp_line 0 z)
      hQ0 huv fun z ↦ by
        let q_z : Polynomial ℂ := MvPolynomial.mvToLine 0 z Q
        have hqz_eval : ∀ t : ℂ, q_z.eval t = MvPolynomial.eval (t • z) Q := fun t ↦ by
          simp [q_z, MvPolynomial.eval_mvToLine]
        have hqz0 : q_z.eval 0 ≠ 0 := by simpa [hqz_eval 0] using hQ0
        have hqz_ne : q_z ≠ 0 := fun h ↦ by simp [h] at hqz0
        have heq_u : (fun t : ℂ ↦ u (0 + t • z)) = (u ∘ fun y : ℂ ↦ y • z) :=
          funext fun t ↦ by simp
        exact exists_polynomial_mul_exp_of_mul_eq_polynomial
          (hu.comp (differentiable_id.smul_const z))
          (hv.comp (differentiable_id.smul_const z))
          (by rw [← heq_u]; exact IsFiniteMvOrder.comp_line ⟨Au, hAu⟩ 0 z)
          hqz_ne (fun t ↦ by rw [hqz_eval t]; exact huv (t • z))
  -- Step 3: Assemble `Q₁`, `Q₂`, and `P`!
  have hQ₁_ne : Q₁ ≠ 0 := fun h0 ↦ by
    have hev := congrArg (MvPolynomial.eval 0) h0
    rw [hQ₁_eval 0, map_zero] at hev
    have hab1 := congrArg (Polynomial.eval 1) (hab_z 0)
    rw [Polynomial.eval_mul, hev, zero_mul, MvPolynomial.eval_mvToLine, smul_zero, add_zero] at hab1
    exact hQ0 hab1.symm
  have hb_eval_bound : ∃ Cb > 0,
      ∀ z : Fin n → ℂ, ‖(b_z z).eval 1‖ ≤ Cb * (1 + ‖z‖) ^ (D * D) := by
    refine ⟨‖MvPolynomial.eval 0 Q‖ * (2 * B_r) ^ D, by positivity, fun z ↦ ?_⟩
    have hb0 : (b_z z).eval 0 = MvPolynomial.eval 0 Q := by
      have h0 := congrArg (Polynomial.eval 0) (hab_z z)
      rw [Polynomial.eval_mul, ha0_z z, one_mul] at h0
      simpa [MvPolynomial.eval_mvToLine] using h0
    have ha_ne : a_z z ≠ 0 := fun h ↦ by have h0 := ha0_z z; simp [h] at h0
    have hb_ne : b_z z ≠ 0 := fun h ↦ by
      have h0 := hb0; rw [h, Polynomial.eval_zero] at h0; exact hQ0 h0.symm
    have hb_deg : (b_z z).natDegree ≤ D := by
      have hdeg : (MvPolynomial.mvToLine 0 z Q).natDegree =
          (a_z z).natDegree + (b_z z).natDegree :=
        (hab_z z).symm ▸ Polynomial.natDegree_mul ha_ne hb_ne
      exact (Nat.le_add_left _ _).trans (hdeg ▸ Complex.natDegree_mvToLine_zero_le z Q)
    have hbsplits : (b_z z).Splits := by
      simpa using IsAlgClosed.splits_domain (f := RingHom.id ℂ) (b_z z)
    have hb_split : b_z z = Polynomial.C (b_z z).leadingCoeff *
        ((b_z z).roots.map fun α ↦ Polynomial.X - Polynomial.C α).prod :=
      hbsplits.eq_prod_roots
    have hb0_eq : MvPolynomial.eval 0 Q =
        (b_z z).leadingCoeff * ((b_z z).roots.map fun α ↦ -α).prod := by
      have h0 := congrArg (Polynomial.eval 0) hb_split
      simpa [hb0, Polynomial.eval_multiset_prod, Multiset.map_map] using h0
    have hb1_eq : (b_z z).eval 1 =
        (b_z z).leadingCoeff * ((b_z z).roots.map fun α ↦ 1 - α).prod := by
      have h1 := congrArg (Polynomial.eval 1) hb_split
      simpa [Polynomial.eval_multiset_prod, Multiset.map_map] using h1
    have hα_ne : ∀ α ∈ (b_z z).roots, α ≠ 0 := fun α hα h0 ↦ by
      have hmem0 : (0 : ℂ) ∈ (b_z z).roots.map fun β ↦ -β :=
        Multiset.mem_map.mpr ⟨α, hα, by simp [h0]⟩
      rw [Multiset.prod_eq_zero hmem0, mul_zero] at hb0_eq
      exact hQ0 hb0_eq
    have hprod_rel : ((b_z z).roots.map fun α ↦ 1 - α).prod =
        ((b_z z).roots.map fun α ↦ -α).prod *
          ((b_z z).roots.map fun α ↦ 1 - α⁻¹).prod := by
      rw [← Multiset.prod_map_mul]
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun α hα ↦ ?_)
      have hne := hα_ne α hα
      field_simp [hne]
      ring
    have hb1_prod : (b_z z).eval 1 =
        MvPolynomial.eval 0 Q * ((b_z z).roots.map fun α ↦ 1 - α⁻¹).prod := by
      rw [hb1_eq, hprod_rel, ← mul_assoc, ← hb0_eq]
    rw [hb1_prod, norm_mul, Multiset.norm_prod, Multiset.map_map, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hcard : Multiset.card (b_z z).roots ≤ D := by
      rw [← hbsplits.natDegree_eq_card_roots]; exact hb_deg
    have hge1 : 1 ≤ B_r * (1 + ‖z‖) ^ D :=
      one_le_mul_of_one_le_of_one_le hBr1 (one_le_pow₀ (by linarith [norm_nonneg z]))
    have hroot_le : ∀ α ∈ (b_z z).roots, ‖1 - α⁻¹‖ ≤ 2 * B_r * (1 + ‖z‖) ^ D := by
      intro α hα
      have hqz_α : (MvPolynomial.mvToLine 0 z Q).eval α = 0 := by
        rw [← hab_z z, Polynomial.eval_mul, (Polynomial.mem_roots hb_ne).mp hα, mul_zero]
      have hinv := hBr z α hqz_α
      calc ‖1 - α⁻¹‖ ≤ ‖(1 : ℂ)‖ + ‖α⁻¹‖ := norm_sub_le _ _
        _ ≤ 1 + B_r * (1 + ‖z‖) ^ D := by simpa using hinv
        _ ≤ 2 * B_r * (1 + ‖z‖) ^ D := by linarith
    have hprod_le : ∀ s : Multiset ℂ, (∀ α ∈ s, ‖1 - α⁻¹‖ ≤ 2 * B_r * (1 + ‖z‖) ^ D) →
        (s.map fun x ↦ ‖1 - x⁻¹‖).prod ≤ (s.map fun _ ↦ 2 * B_r * (1 + ‖z‖) ^ D).prod := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons α t ih =>
        intro hs
        simp only [Multiset.map_cons, Multiset.prod_cons]
        exact mul_le_mul (hs α (Multiset.mem_cons_self _ _))
          (ih fun β hβ ↦ hs β (Multiset.mem_cons_of_mem hβ))
          (Multiset.prod_nonneg fun x hx ↦ by
            obtain ⟨β, _, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg _)
          (by positivity)
    calc (((b_z z).roots.map fun x ↦ ‖1 - x⁻¹‖).prod)
        ≤ (((b_z z).roots.map fun _ ↦ 2 * B_r * (1 + ‖z‖) ^ D).prod) :=
          hprod_le (b_z z).roots hroot_le
      _ = (2 * B_r * (1 + ‖z‖) ^ D) ^ Multiset.card (b_z z).roots := by
          rw [Multiset.map_const', Multiset.prod_replicate]
      _ ≤ (2 * B_r * (1 + ‖z‖) ^ D) ^ D :=
          pow_le_pow_right₀ (by linarith) hcard
      _ = (2 * B_r) ^ D * (1 + ‖z‖) ^ (D * D) := by rw [mul_pow, ← pow_mul]
  obtain ⟨Cb, hCb0, hCb⟩ := hb_eval_bound
  have hQ₁_mul_b : ∀ z : Fin n → ℂ,
      MvPolynomial.eval z Q₁ * (b_z z).eval 1 = MvPolynomial.eval z Q := by
    intro z
    rw [hQ₁_eval z, ← Polynomial.eval_mul, hab_z z, MvPolynomial.eval_mvToLine, zero_add, one_smul]
  obtain ⟨ft₂, hft₂_diff, hft₂_eq⟩ := exists_differentiable_eqOn_of_ne_poly_zero hQ₁_ne
    (f := fun z ↦ (b_z z).eval 1)
    (fun z ↦ ⟨1, zero_lt_one, Cb * (1 + (‖z‖ + 1)) ^ (D * D), by
      rintro _ ⟨w, hw, rfl⟩
      refine (hCb w).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hCb0.le)
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have hw_le : ‖w‖ ≤ ‖z‖ + 1 := by
        calc ‖w‖ = ‖(w - z) + z‖ := by simp
          _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
          _ ≤ 1 + ‖z‖ := by linarith
          _ = ‖z‖ + 1 := add_comm 1 ‖z‖
      linarith⟩)
    (fun z₀ hz₀ ↦ by
      have hQ₁_open : IsOpen {z : Fin n → ℂ | MvPolynomial.eval z Q₁ ≠ 0} :=
        isOpen_ne.preimage (differentiable_mvPolynomial_eval Q₁).continuous
      have hd_quot : DifferentiableAt ℂ
          (fun z : Fin n → ℂ ↦ MvPolynomial.eval z Q / MvPolynomial.eval z Q₁) z₀ :=
        (differentiable_mvPolynomial_eval Q z₀).mul
          ((differentiable_mvPolynomial_eval Q₁ z₀).inv hz₀)
      refine hd_quot.congr_of_eventuallyEq ?_
      filter_upwards [hQ₁_open.mem_nhds hz₀] with z hz
      exact eq_div_of_mul_eq hz (by rw [mul_comm]; exact hQ₁_mul_b z))
  have hft₂_bound : ∀ z : Fin n → ℂ, ‖ft₂ z‖ ≤ Cb * (1 + ‖z‖) ^ (D * D) := by
    intro z
    have hfreq : ∃ᶠ w in 𝓝 z, ‖ft₂ w‖ ≤ Cb * (1 + ‖w‖) ^ (D * D) := by
      rw [Filter.frequently_iff]
      intro W hW
      obtain ⟨w, hwQ₁, hwW⟩ := (dense_ne_mvPolynomial_eval hQ₁_ne).inter_nhds_nonempty hW
      refine ⟨w, hwW, ?_⟩
      rw [hft₂_eq w hwQ₁]
      exact hCb w
    have hcont_rhs : Continuous (fun w : Fin n → ℂ ↦ Cb * (1 + ‖w‖) ^ (D * D)) :=
      continuous_const.mul ((continuous_const.add continuous_norm).pow _)
    exact isClosed_le hft₂_diff.continuous.norm hcont_rhs
      |>.mem_of_frequently_of_tendsto hfreq tendsto_id
  obtain ⟨Q₂, hQ₂⟩ := exists_mvPolynomial_eval_of_poly_bound hft₂_diff hft₂_bound
  have hQ₁Q₂ : Q₁ * Q₂ = Q := by
    refine MvPolynomial.funext fun z ↦ ?_
    have hfreq : ∃ᶠ w in 𝓝 z, MvPolynomial.eval w (Q₁ * Q₂) = MvPolynomial.eval w Q := by
      rw [Filter.frequently_iff]
      intro W hW
      obtain ⟨w, hwQ₁, hwW⟩ := (dense_ne_mvPolynomial_eval hQ₁_ne).inter_nhds_nonempty hW
      refine ⟨w, hwW, ?_⟩
      simp only [map_mul, ← hQ₂ w, hft₂_eq w hwQ₁]
      exact hQ₁_mul_b w
    exact tendsto_nhds_unique_of_frequently_eq
      (differentiable_mvPolynomial_eval (Q₁ * Q₂)).continuous.continuousAt
      (differentiable_mvPolynomial_eval Q).continuous.continuousAt hfreq
  -- Construct entire zero-free `Ut₁` with `u z = MvPolynomial.eval z Q₁ * Ut₁ z`.
  let f_U : (Fin n → ℂ) → ℂ := fun z ↦ Complex.exp ((p_z z).eval 1)
  have hQ₁_mul_U : ∀ z : Fin n → ℂ, MvPolynomial.eval z Q₁ * f_U z = u z := fun z ↦ by
    rw [hQ₁_eval z]
    simpa [f_U] using (hu_z z 1).symm
  obtain ⟨Ut₁, hUt₁_diff, hUt₁_eq⟩ := exists_differentiable_eqOn_of_ne_poly_zero hQ₁_ne
    (f := f_U)
    (fun w₀ ↦ by
      let R : ℝ := 2 + ∑ α ∈ (a_z w₀).roots.toFinset, ‖α‖
      have hR1 : 1 < R := by
        dsimp [R]
        linarith [Finset.sum_nonneg fun α (_ : α ∈ (a_z w₀).roots.toFinset) ↦ norm_nonneg α]
      have hR0 : 0 < R := zero_lt_one.trans hR1
      have ha_w₀_ne : a_z w₀ ≠ 0 := fun h ↦ by have h0 := ha0_z w₀; simp [h] at h0
      have ha_sphere : ∀ t ∈ sphere (0 : ℂ) R, (a_z w₀).eval t ≠ 0 := by
        intro t ht h0
        rw [Metric.mem_sphere, dist_zero_right] at ht
        have hmem : t ∈ (a_z w₀).roots.toFinset := by
          simp [Multiset.mem_toFinset, Polynomial.mem_roots ha_w₀_ne, h0]
        have hle :=
          Finset.single_le_sum (fun α (_ : α ∈ (a_z w₀).roots.toFinset) ↦ norm_nonneg α) hmem
        dsimp [R] at ht; linarith
      obtain ⟨t_min, ht_min, ht_isMin⟩ := (isCompact_sphere (0 : ℂ) R).exists_isMinOn
        (NormedSpace.sphere_nonempty.mpr hR0.le) (a_z w₀).continuous.norm.continuousOn
      let c_low : ℝ := ‖(a_z w₀).eval t_min‖
      have hc_low : 0 < c_low := norm_pos_iff.mpr (ha_sphere t_min ht_min)
      have ha_low_open : IsOpen {p : (Fin n → ℂ) × ℂ | c_low / 2 < ‖(a_z p.1).eval p.2‖} :=
        isOpen_lt continuous_const (ha_eval_cont.norm)
      have hpt : ∀ t : sphere (0 : ℂ) R, ∃ ε > 0,
          ball (w₀, t.val) ε ⊆ {p : (Fin n → ℂ) × ℂ | c_low / 2 < ‖(a_z p.1).eval p.2‖} :=
        fun t ↦ Metric.isOpen_iff.mp ha_low_open (w₀, t.val) (by
          have hle : c_low ≤ ‖(a_z w₀).eval t.val‖ := ht_isMin t.property
          change ‖(a_z w₀).eval t_min‖ / 2 < ‖(a_z w₀).eval t.val‖
          linarith)
      choose ε hε hεsub using hpt
      obtain ⟨T, hT⟩ := (isCompact_sphere (0 : ℂ) R).elim_finite_subcover
        (fun t : sphere (0 : ℂ) R ↦ ball t.val (ε t / 2)) (fun _ ↦ isOpen_ball)
        (fun t ht ↦ mem_iUnion.mpr ⟨⟨t, ht⟩, mem_ball_self (half_pos (hε ⟨t, ht⟩))⟩)
      let δ : ℝ := if hTne : T.Nonempty then
        (T.image fun t ↦ ε t / 2).min' (hTne.image _) else 1
      have hδ : 0 < δ := by
        dsimp [δ]; split_ifs with hTne
        · rw [Finset.lt_min'_iff]
          rintro _ hmem
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hmem
          exact half_pos (hε t)
        · exact zero_lt_one
      obtain ⟨M_u, hMu⟩ := (isCompact_closedBall (0 : Fin n → ℂ) (R * (‖w₀‖ + δ))).bddAbove_image
        hu.continuous.norm.continuousOn
      refine ⟨δ, hδ, max M_u 0 / (c_low / 2), ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have hmax_mod : ‖Complex.exp ((p_z z).eval 1)‖ ≤ max M_u 0 / (c_low / 2) := by
        have h1_mem : (1 : ℂ) ∈ closedBall (0 : ℂ) R := by
          rw [mem_closedBall, dist_zero_right, norm_one]; exact hR1.le
        refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall
          (((p_z z).differentiable.cexp).differentiableOn.diffContOnCl) (fun t ht ↦ ?_)
          (subset_closure h1_mem)
        rw [frontier_closedBall (0 : ℂ) hR0.ne'] at ht
        have ht_mem := hT ht
        rw [mem_iUnion] at ht_mem
        obtain ⟨s, hs_mem⟩ := ht_mem
        rw [mem_iUnion] at hs_mem
        obtain ⟨hsT, hts⟩ := hs_mem
        have ha_low : c_low / 2 < ‖(a_z z).eval t‖ := by
          have hmem_s : (z, t) ∈ {p : (Fin n → ℂ) × ℂ | c_low / 2 < ‖(a_z p.1).eval p.2‖} := by
            refine hεsub s ?_
            rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
            refine ⟨?_, (Metric.mem_ball.mp hts).trans (half_lt_self (hε s))⟩
            have hδ_le : δ ≤ ε s / 2 := by
              dsimp [δ]; rw [dite_eq_left_of_eq_true (eq_true ⟨s, hsT⟩)]
              exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hsT)
            exact (Metric.mem_ball.mp hz).trans_le (hδ_le.trans (half_le_self (hε s).le))
          exact hmem_s
        have htz_mem : t • z ∈ closedBall (0 : Fin n → ℂ) (R * (‖w₀‖ + δ)) := by
          rw [mem_closedBall, dist_zero_right, norm_smul]
          have ht_n : ‖t‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using ht
          have hz_n : ‖z‖ ≤ ‖w₀‖ + δ := by
            rw [Metric.mem_ball, dist_eq_norm] at hz
            calc ‖z‖ = ‖(z - w₀) + w₀‖ := by simp
              _ ≤ ‖z - w₀‖ + ‖w₀‖ := norm_add_le _ _
              _ ≤ δ + ‖w₀‖ := by linarith
              _ = ‖w₀‖ + δ := add_comm _ _
          rw [ht_n]
          exact mul_le_mul_of_nonneg_left hz_n hR0.le
        have hu_le : ‖u (t • z)‖ ≤ max M_u 0 :=
          (hMu ⟨t • z, htz_mem, rfl⟩).trans (le_max_left M_u 0)
        have hnorm_eq : ‖u (t • z)‖ = ‖(a_z z).eval t‖ * ‖Complex.exp ((p_z z).eval t)‖ := by
          rw [hu_z z t, norm_mul]
        rw [le_div_iff₀ (half_pos hc_low)]
        calc ‖Complex.exp ((p_z z).eval t)‖ * (c_low / 2)
            ≤ ‖Complex.exp ((p_z z).eval t)‖ * ‖(a_z z).eval t‖ :=
              mul_le_mul_of_nonneg_left ha_low.le (norm_nonneg _)
          _ = ‖u (t • z)‖ := by rw [mul_comm, hnorm_eq]
          _ ≤ max M_u 0 := hu_le
      exact hmax_mod)
    (fun z₀ hz₀ ↦ by
      have hQ₁_open : IsOpen {z : Fin n → ℂ | MvPolynomial.eval z Q₁ ≠ 0} :=
        isOpen_ne.preimage (differentiable_mvPolynomial_eval Q₁).continuous
      have hd_quot : DifferentiableAt ℂ (fun z : Fin n → ℂ ↦ u z / MvPolynomial.eval z Q₁) z₀ :=
        (hu z₀).mul ((differentiable_mvPolynomial_eval Q₁ z₀).inv hz₀)
      refine hd_quot.congr_of_eventuallyEq ?_
      filter_upwards [hQ₁_open.mem_nhds hz₀] with z hz
      exact eq_div_of_mul_eq hz (by rw [mul_comm]; exact hQ₁_mul_U z))
  have hQ₁_mul_Ut₁ : ∀ z : Fin n → ℂ, MvPolynomial.eval z Q₁ * Ut₁ z = u z := by
    intro z
    have hfreq : ∃ᶠ w in 𝓝 z, MvPolynomial.eval w Q₁ * Ut₁ w = u w := by
      rw [Filter.frequently_iff]
      intro W hW
      obtain ⟨w, hwQ₁, hwW⟩ := (dense_ne_mvPolynomial_eval hQ₁_ne).inter_nhds_nonempty hW
      refine ⟨w, hwW, ?_⟩
      rw [hUt₁_eq w hwQ₁, hQ₁_mul_U w]
    exact tendsto_nhds_unique_of_frequently_eq
      ((differentiable_mvPolynomial_eval Q₁).continuous.continuousAt.mul
        hUt₁_diff.continuous.continuousAt)
      hu.continuous.continuousAt hfreq
  have hQ₁_scale : ∀ (z : Fin n → ℂ) (t : ℂ), MvPolynomial.eval (t • z) Q₁ = (a_z z).eval t := by
    intro z t
    let a_sc : Polynomial ℂ := (a_z z).comp (Polynomial.C t * Polynomial.X)
    let p_sc : Polynomial ℂ := (p_z z).comp (Polynomial.C t * Polynomial.X)
    let toMv1 : Polynomial ℂ → MvPolynomial (Fin 1) ℂ := fun p ↦
      p.eval₂ MvPolynomial.C (MvPolynomial.X 0)
    have htoMv1_eval : ∀ (p : Polynomial ℂ) (s : ℂ),
        MvPolynomial.eval (fun _ : Fin 1 ↦ s) (toMv1 p) = p.eval s := fun p s ↦ by
      simp [toMv1, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
    have ha_sc0 : a_sc.eval 0 = 1 := by simp [a_sc, Polynomial.eval_comp, ha0_z z]
    have htoMv1_ne : toMv1 (a_z (t • z)) ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ (0 : ℂ))) h0
      rw [htoMv1_eval, ha0_z (t • z), map_zero] at h1
      exact one_ne_zero h1
    obtain ⟨c₀, hc₀⟩ := MvPolynomial.exists_eq_C_and_exp_smul_eq_of_eval_mul_exp_eq_eval
      htoMv1_ne (Q₂ := toMv1 a_sc) (D := toMv1 (p_z (t • z)) - toMv1 p_sc) fun x ↦ by
        have hx0 : x = fun _ : Fin 1 ↦ x 0 := by ext i; rw [Subsingleton.elim i 0]
        rw [hx0]
        simp only [map_sub, htoMv1_eval, Complex.exp_sub, div_eq_inv_mul]
        apply mul_right_cancel₀ (Complex.exp_ne_zero (p_sc.eval (x 0)))
        have h1 := hu_z (t • z) (x 0)
        have h2 := hu_z z (t * x 0)
        calc (a_z (t • z)).eval (x 0) *
              ((Complex.exp (p_sc.eval (x 0)))⁻¹ *
                Complex.exp ((p_z (t • z)).eval (x 0))) *
              Complex.exp (p_sc.eval (x 0))
            = (a_z (t • z)).eval (x 0) * Complex.exp ((p_z (t • z)).eval (x 0)) *
                ((Complex.exp (p_sc.eval (x 0)))⁻¹ * Complex.exp (p_sc.eval (x 0))) := by ring
          _ = u ((x 0) • (t • z)) * 1 := by
              rw [← h1, inv_mul_cancel₀ (Complex.exp_ne_zero _)]
          _ = u ((t * x 0) • z) := by rw [mul_one, ← mul_smul, mul_comm (x 0) t]
          _ = (a_z z).eval (t * x 0) * Complex.exp ((p_z z).eval (t * x 0)) := h2
          _ = a_sc.eval (x 0) * Complex.exp (p_sc.eval (x 0)) := by
              simp [a_sc, p_sc, Polynomial.eval_comp]
    have hexp_c0 : Complex.exp c₀ = 1 := by
      have h0 := congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ (0 : ℂ))) hc₀.2
      rw [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C,
        htoMv1_eval, htoMv1_eval, ha0_z (t • z), ha_sc0, mul_one] at h0
      exact h0
    have h1 := congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ (1 : ℂ))) hc₀.2
    rw [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C,
      htoMv1_eval, htoMv1_eval, hexp_c0, one_mul] at h1
    rw [hQ₁_eval (t • z), h1]
    simp [a_sc, Polynomial.eval_comp]
  have hUt₁_ne : ∀ z : Fin n → ℂ, Ut₁ z ≠ 0 := by
    intro z
    have ha_ne : a_z z ≠ 0 := fun h ↦ by have h0 := ha0_z z; simp [h] at h0
    have hfreq : ∃ᶠ t in 𝓝 (1 : ℂ), Ut₁ (t • z) = Complex.exp ((p_z z).eval t) := by
      rw [Filter.frequently_iff]
      intro W hW
      obtain ⟨δ, hδ, hδsub⟩ := Metric.nhds_basis_ball.mem_iff.mp hW
      let S_inf : Set ℂ := Set.range fun k : ℕ ↦ (1 : ℂ) + (δ / ((k : ℂ) + 2))
      have hS_inj : Function.Injective (fun k : ℕ ↦ (1 : ℂ) + (δ / ((k : ℂ) + 2))) := by
        intro k₁ k₂ hk
        have h1 : (δ : ℂ) / ((k₁ : ℂ) + 2) = (δ : ℂ) / ((k₂ : ℂ) + 2) := add_left_cancel hk
        have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
        have hk1_ne : (k₁ : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : k₁ + 2 ≠ 0)
        have hk2_ne : (k₂ : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : k₂ + 2 ≠ 0)
        have h2 : (k₁ : ℂ) + 2 = (k₂ : ℂ) + 2 :=
          mul_left_cancel₀ hδc ((div_eq_div_iff hk1_ne hk2_ne).mp h1).symm
        exact Nat.cast_injective (add_right_cancel h2)
      obtain ⟨t, ⟨k, rfl⟩, ht_not⟩ := (Set.infinite_range_of_injective hS_inj).exists_notMem_finset
        (a_z z).roots.toFinset
      have hat_ne : (a_z z).eval ((1 : ℂ) + (δ / ((k : ℂ) + 2))) ≠ 0 := fun h0 ↦
        ht_not (by simp [Multiset.mem_toFinset, Polynomial.mem_roots ha_ne, h0])
      refine ⟨(1 : ℂ) + (δ / ((k : ℂ) + 2)), hδsub ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_div, Complex.norm_real,
          Real.norm_of_nonneg hδ.le]
        have hden : (1 : ℝ) < ‖((k : ℂ) + 2)‖ := by
          have hk2 : ((k : ℂ) + 2) = ((k + 2 : ℕ) : ℂ) := by push_cast; ring
          rw [hk2, Complex.norm_natCast]
          exact_mod_cast (by omega : 1 < k + 2)
        exact div_lt_self hδ hden
      · have hQ₁t : MvPolynomial.eval (((1 : ℂ) + (δ / ((k : ℂ) + 2))) • z) Q₁ ≠ 0 := by
          rw [hQ₁_scale]; exact hat_ne
        apply mul_left_cancel₀ hQ₁t
        rw [hQ₁_mul_Ut₁, hu_z z, hQ₁_scale]
    have hcont_Ut₁ : Continuous (fun t : ℂ ↦ Ut₁ (t • z)) :=
      hUt₁_diff.continuous.comp (continuous_id.smul continuous_const)
    have heq1 : Ut₁ ((1 : ℂ) • z) = Complex.exp ((p_z z).eval 1) :=
      tendsto_nhds_unique_of_frequently_eq hcont_Ut₁.continuousAt
        ((p_z z).continuous.cexp.continuousAt) hfreq
    rw [one_smul] at heq1
    rw [heq1]
    exact Complex.exp_ne_zero _
  have hUt₁_fin : IsFiniteMvOrder Ut₁ := by
    obtain ⟨A, hA0, Cu, hCu, hu_bdd⟩ :=
      (isFiniteMvOrder_iff_exists_bound hu.continuous).mp ⟨Au, hAu⟩
    obtain ⟨C_div, hC_div, hdiv⟩ :=
      Complex.exists_norm_le_mul_of_forall_mem_closedBall_norm_mvPolynomial_eval_mul_le
        hQ₁_ne zero_lt_one
    have hball : ∀ z : Fin n → ℂ, ‖Ut₁ z‖ ≤ C_div * (Cu * Real.exp ((‖z‖ + 1) ^ A)) := by
      intro z
      refine hdiv Ut₁ hUt₁_diff z (Cu * Real.exp ((‖z‖ + 1) ^ A)) fun w hw ↦ ?_
      rw [hQ₁_mul_Ut₁ w]
      refine (hu_bdd w).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCu.le)
      refine Real.rpow_le_rpow (norm_nonneg w) ?_ hA0.le
      rw [mem_closedBall, dist_eq_norm] at hw
      calc ‖w‖ = ‖(w - z) + z‖ := by simp
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ 1 + ‖z‖ := by linarith
        _ = ‖z‖ + 1 := add_comm 1 ‖z‖
    have hpow_le : ∀ z : Fin n → ℂ, (‖z‖ + 1) ^ A ≤ 2 ^ A * ‖z‖ ^ A + 2 ^ A := by
      intro z
      have hmax : ‖z‖ + 1 ≤ 2 * max ‖z‖ 1 := by
        rcases le_total ‖z‖ 1 with h1 | h1
        · rw [max_eq_right h1]; linarith
        · rw [max_eq_left h1]; linarith
      calc (‖z‖ + 1) ^ A ≤ (2 * max ‖z‖ 1) ^ A := Real.rpow_le_rpow (by positivity) hmax hA0.le
        _ = 2 ^ A * (max ‖z‖ 1) ^ A := Real.mul_rpow zero_le_two (by positivity)
        _ ≤ 2 ^ A * (‖z‖ ^ A + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two A)
            rcases le_total ‖z‖ 1 with h1 | h1
            · rw [max_eq_right h1, Real.one_rpow]
              linarith [Real.rpow_nonneg (norm_nonneg z) A]
            · rw [max_eq_left h1]
              linarith
        _ = 2 ^ A * ‖z‖ ^ A + 2 ^ A := by ring
    refine ⟨A, mvOrderLE_def.mpr fun B hB ↦ ?_⟩
    have hO : Ut₁ =O[cobounded (Fin n → ℂ)] (fun z ↦ Real.exp (2 ^ A * ‖z‖ ^ A)) :=
      IsBigO.of_bound (C_div * Cu * Real.exp (2 ^ A)) (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, Real.abs_exp]
        calc ‖Ut₁ z‖ ≤ C_div * (Cu * Real.exp ((‖z‖ + 1) ^ A)) := hball z
          _ ≤ C_div * (Cu * Real.exp (2 ^ A * ‖z‖ ^ A + 2 ^ A)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (hpow_le z)) hCu.le) hC_div.le
          _ = (C_div * Cu * Real.exp (2 ^ A)) * Real.exp (2 ^ A * ‖z‖ ^ A) := by
              rw [Real.exp_add]; ring)
    exact hO.trans (TauCeti.isBigO_exp_mul_norm_rpow (E := Fin n → ℂ) (2 ^ A) hB)
  obtain ⟨P, hP⟩ := exists_poly_eq_exp_of_ne_zero hUt₁_diff hUt₁_ne hUt₁_fin
  have hv_eq : v = fun z : Fin n → ℂ ↦
      MvPolynomial.eval z Q₂ * Complex.exp (-MvPolynomial.eval z P) := by
    refine Complex.eq_of_forall_mvPolynomial_eval_mul_eq hQ₁_ne hv
      ((differentiable_mvPolynomial_eval Q₂).mul
        (differentiable_mvPolynomial_eval P).neg.cexp) fun z ↦ ?_
    calc MvPolynomial.eval z Q₁ * v z
        = MvPolynomial.eval z Q₁ * (Ut₁ z * Complex.exp (-MvPolynomial.eval z P)) * v z := by
          rw [hP z, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      _ = (MvPolynomial.eval z Q₁ * Ut₁ z * v z) * Complex.exp (-MvPolynomial.eval z P) := by ring
      _ = (u z * v z) * Complex.exp (-MvPolynomial.eval z P) := by rw [hQ₁_mul_Ut₁ z]
      _ = (MvPolynomial.eval z Q * Complex.exp (-MvPolynomial.eval z P)) := by rw [huv z]
      _ = MvPolynomial.eval z Q₁ *
          (MvPolynomial.eval z Q₂ * Complex.exp (-MvPolynomial.eval z P)) := by
          rw [← hQ₁Q₂, map_mul, mul_assoc]
  exact ⟨Q₁, Q₂, P, hQ₁Q₂,
    fun z ↦ by rw [← hQ₁_mul_Ut₁ z, hP z],
    fun z ↦ congrFun hv_eq z⟩

/-- Corollary for `u * v = Q * exp g`. -/
theorem exists_poly_mul_exp_of_mul_eq_poly_mul_exp {n : ℕ} {u v : (Fin n → ℂ) → ℂ}
    (hu : Differentiable ℂ u) (hv : Differentiable ℂ v)
    (hfu : IsFiniteMvOrder u) (hfv : IsFiniteMvOrder v)
    {Q g : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0)
    (huv : ∀ z, u z * v z = MvPolynomial.eval z Q * Complex.exp (MvPolynomial.eval z g)) :
    ∃ (Q₁ Q₂ h₁ h₂ : MvPolynomial (Fin n) ℂ),
      Q₁ * Q₂ = Q ∧
      h₁ + h₂ = g ∧
      (∀ z, u z = MvPolynomial.eval z Q₁ * Complex.exp (MvPolynomial.eval z h₁)) ∧
      (∀ z, v z = MvPolynomial.eval z Q₂ * Complex.exp (MvPolynomial.eval z h₂)) := by
  let v' : (Fin n → ℂ) → ℂ := fun z ↦ v z * Complex.exp (-MvPolynomial.eval z g)
  have hv' : Differentiable ℂ v' :=
    hv.mul ((differentiable_mvPolynomial_eval g).neg.cexp)
  have hfv' : IsFiniteMvOrder v' := by
    have heq : v' = fun z ↦ v z * Complex.exp (MvPolynomial.eval z (-g)) := by
      ext z; simp [v']
    rw [heq]
    exact hfv.mul (isFiniteMvOrder_cexp_mvPolynomial_eval (-g))
  have huv' : ∀ z, u z * v' z = MvPolynomial.eval z Q := fun z ↦ by
    dsimp only [v']
    rw [← mul_assoc, huv z, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  obtain ⟨Q₁, Q₂, P, hQ12, huP, hvP⟩ :=
    exists_poly_mul_exp_of_mul_eq_poly hu hv' hfu hfv' hQ huv'
  refine ⟨Q₁, Q₂, P, g - P, hQ12, add_sub_cancel P g, huP, fun z ↦ ?_⟩
  have hvz := hvP z
  dsimp only [v'] at hvz
  calc v z
      = (v z * Complex.exp (-MvPolynomial.eval z g)) * Complex.exp (MvPolynomial.eval z g) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = MvPolynomial.eval z Q₂ * Complex.exp (MvPolynomial.eval z (g - P)) := by
        rw [hvz, mul_assoc, ← Complex.exp_add, map_sub]
        ring_nf

end MultivariateFactorization

/-! ### Base-case and sharpness witnesses -/

section Witnesses

/-- `z ↦ exp (exp (z 0))` on `Fin 2 → ℂ` is entire and nowhere zero, yet fails to have finite
multivariate growth order. -/
theorem not_isFiniteMvOrder_cexp_comp_cexp :
    ¬ IsFiniteMvOrder (fun z : Fin 2 → ℂ ↦ Complex.exp (Complex.exp (z 0))) := by
  intro hfin
  have hline := hfin.comp_line 0 (Pi.single 0 1)
  have heq : (fun t : ℂ ↦
      Complex.exp (Complex.exp ((0 + t • Pi.single 0 1 : Fin 2 → ℂ) 0))) =
      fun t : ℂ ↦ Complex.exp (Complex.exp t) := by
    ext t; simp
  rw [heq] at hline
  exact TauCeti.not_isFiniteOrder_cexp_cexp hline

/-- `z ↦ sin (z 0)` on `Fin 1 → ℂ` is transcendental and of finite multivariate growth order, yet
cannot be factored as `Q(z) * exp (P(z))` for any polynomials `Q, P : MvPolynomial (Fin 1) ℂ`. -/
theorem not_exists_poly_mul_exp_sin :
    ¬ ∃ (Q P : MvPolynomial (Fin 1) ℂ),
      ∀ z : Fin 1 → ℂ,
        Complex.sin (z 0) = MvPolynomial.eval z Q * Complex.exp (MvPolynomial.eval z P) := by
  rintro ⟨Q, P, hQP⟩
  let q : Polynomial ℂ := MvPolynomial.mvToLine 0 (fun _ : Fin 1 ↦ 1) Q
  have hq_eval : ∀ t : ℂ, q.eval t = MvPolynomial.eval (fun _ : Fin 1 ↦ t) Q := fun t ↦ by
    have ht : (0 : Fin 1 → ℂ) + t • (fun _ : Fin 1 ↦ (1 : ℂ)) = fun _ ↦ t := by
      ext i; simp
    simp [q, MvPolynomial.eval_mvToLine, ht]
  have hroots : ∀ k : ℕ, q.eval ((k : ℂ) * Real.pi) = 0 := by
    intro k
    have h0 := hQP (fun _ : Fin 1 ↦ (k : ℂ) * Real.pi)
    rw [Complex.sin_nat_mul_pi] at h0
    rw [hq_eval]
    exact (mul_eq_zero.mp h0.symm).resolve_right (Complex.exp_ne_zero _)
  have hq0 : q = 0 := by
    by_contra hne
    have hsub : Set.range (fun k : ℕ ↦ (k : ℂ) * Real.pi) ⊆ (q.roots.toFinset : Set ℂ) := by
      rintro _ ⟨k, rfl⟩
      simp [Multiset.mem_toFinset, Polynomial.mem_roots hne, hroots k]
    have hinf : (Set.range fun k : ℕ ↦ (k : ℂ) * Real.pi).Infinite :=
      Set.infinite_range_of_injective fun a b hab ↦ by
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        exact Nat.cast_injective (mul_right_cancel₀ hpi hab)
    exact hinf ((Finset.finite_toSet _).subset hsub)
  have hsin1 := hQP (fun _ : Fin 1 ↦ (Real.pi : ℂ) / 2)
  rw [← hq_eval, hq0] at hsin1
  simp at hsin1

end Witnesses

end Complex
