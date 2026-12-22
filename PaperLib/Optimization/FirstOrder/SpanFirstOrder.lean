/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Horizon-Independent Span-Based First-Order Methods and Gradient Lower Bounds

Horizon-independent span-based first-order iteration (`PaperLib.Optimization.spanFirstOrderIter`)
on real modules and real inner product spaces, the open anytime gradient-norm lower-bound
conjecture of Diakonikolas and Wang (`PaperLib.Optimization.AnytimeSpanGradNormConjecture`), and
an unconditional constant-step quadratic lower bound
(`PaperLib.Optimization.exists_hasLipschitzGrad_const_step_grad_sq_lower_bound`), all proved under
standard Lean axioms.

Given a vector field `g : E → E`, a coefficient array `β : ℕ → ℕ → ℝ`, and an initial point
`x₀ : E`, the horizon-independent span-based first-order iterate sequence is defined recursively
by `x_k = x₀ - ∑ i ∈ Finset.range k, β i k • g x_i`, so each step `x_k - x₀` lies in the linear
span of the previously queried vectors `{g x₀, ..., g x_{k - 1}}` with weights independent of any
future stopping horizon `K`.

## Main declarations

* `PaperLib.Optimization.spanFirstOrderIter`, `PaperLib.Optimization.spanFirstOrderIter_def`,
  `PaperLib.Optimization.spanFirstOrderIter_apply`,
  `PaperLib.Optimization.spanFirstOrderIter_zero`,
  `PaperLib.Optimization.spanFirstOrderIter_one`: horizon-independent span-based first-order
  iteration and its unfolding equations.
* `PaperLib.Optimization.spanFirstOrderIter_congr_le`,
  `PaperLib.Optimization.spanFirstOrderIter_congr`,
  `PaperLib.Optimization.spanFirstOrderIter_sub_mem_span`,
  `PaperLib.Optimization.spanFirstOrderIter_smul_left`: strict lower-triangular coefficient
  congruence, past-gradient span membership, and scalar gradient-weight rescaling.
* `PaperLib.Optimization.spanFirstOrderIter_succ_of_stepSeq`,
  `PaperLib.Optimization.spanFirstOrderIter_succ_of_const`,
  `PaperLib.Optimization.spanFirstOrderIter_eq_iterate_of_const`: specialization to
  variable-stepsize and constant-step gradient descent.
* `PaperLib.Optimization.spanFirstOrderIter_translate`,
  `PaperLib.Optimization.hasLipschitzGrad_comp_add_right`: translation equivariance of span-based
  iterates and translation invariance of `L`-smoothness.
* `PaperLib.Optimization.AnytimeSpanGradNormConjecture`,
  `PaperLib.Optimization.anytimeSpanGradNormConjecture_iff`,
  `PaperLib.Optimization.AnytimeSpanGradNormConjecture.exists_for_init`,
  `PaperLib.Optimization.AnytimeSpanGradNormConjecture.exists_zero_init`: the open anytime
  span-method gradient-norm conjecture of Diakonikolas and Wang (2022, Section 2.3, Conjecture 1)
  and its translation-normalized consequences.
* `PaperLib.Optimization.exists_hasLipschitzGrad_const_step_grad_sq_lower_bound_of_nontrivial`,
  `PaperLib.Optimization.exists_hasLipschitzGrad_const_step_grad_sq_lower_bound`: unconditional
  `(1 / 8) * (L * (f x₀ - f xStar) / K)` squared-gradient lower bound for constant-step span
  methods under standard Lean axioms.

## References

* Y. Nesterov, *Lectures on Convex Optimization*, Springer Optimization and Its Applications,
  vol. 137, Springer, Cham, 2018, `doi:10.1007/978-3-319-91578-4`.
* J. Diakonikolas and P. Wang, *Potential Function-Based Framework for Minimizing Gradients in
  Convex and Min-Max Optimization*, SIAM J. Optim. **32** (2022), no. 3, 1668–1697,
  `doi:10.1137/21m1395302`.
* Y. Carmon, J. C. Duchi, O. Hinder, and A. Sidford, *Lower bounds for finding stationary points
  II: first-order methods*, Math. Program. **185** (2019), 315–355,
  `doi:10.1007/s10107-019-01431-x`.
* Y. Drori and A. Taylor, *On the oracle complexity of smooth strongly convex minimization*,
  J. Complexity **68** (2021), 101590, `doi:10.1016/j.jco.2021.101590`.
* Jelena Diakonikolas, Puqian Wang, *Potential Function-based Framework for Making the Gradients
  Small in Convex and Min-Max Optimization*, arXiv:2101.12101 (2021) (source licensed under CC
  BY 4.0).
-/

public section

open Set
open scoped RealInnerProductSpace

namespace PaperLib.Optimization

/-! ### Horizon-independent span-based first-order iteration -/

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Horizon-independent span-based first-order iteration starting at `x₀` driven by an oracle
`g : E → E` and step-weight matrix `β : ℕ → ℕ → ℝ`, satisfying
`x_k = x₀ - ∑ i ∈ Finset.range k, β i k • g x_i` for all `k : ℕ`. -/
def spanFirstOrderIter (g : E → E) (β : ℕ → ℕ → ℝ) (x₀ : E) (k : ℕ) : E :=
  x₀ - ∑ i ∈ (Finset.range k).attach, β i.val k • g (spanFirstOrderIter g β x₀ i.val)
termination_by k
decreasing_by exact Finset.mem_range.mp i.property

/-- Explicit finite-sum unfolding of `PaperLib.Optimization.spanFirstOrderIter` at iterate `k`. -/
theorem spanFirstOrderIter_apply (g : E → E) (β : ℕ → ℕ → ℝ) (x₀ : E) (k : ℕ) :
    spanFirstOrderIter g β x₀ k =
      x₀ - ∑ i ∈ Finset.range k, β i k • g (spanFirstOrderIter g β x₀ i) := by
  rw [spanFirstOrderIter]
  congr 1
  exact Finset.sum_attach (Finset.range k) (fun i ↦ β i k • g (spanFirstOrderIter g β x₀ i))

/-- Function-level characterization of `PaperLib.Optimization.spanFirstOrderIter`. -/
theorem spanFirstOrderIter_def (g : E → E) (β : ℕ → ℕ → ℝ) (x₀ : E) :
    spanFirstOrderIter g β x₀ =
      fun k ↦ x₀ - ∑ i ∈ Finset.range k, β i k • g (spanFirstOrderIter g β x₀ i) := by
  ext k
  exact spanFirstOrderIter_apply g β x₀ k

/-- At step `0`, `PaperLib.Optimization.spanFirstOrderIter` equals the initial point `x₀`. -/
@[simp, grind =]
theorem spanFirstOrderIter_zero (g : E → E) (β : ℕ → ℕ → ℝ) (x₀ : E) :
    spanFirstOrderIter g β x₀ 0 = x₀ := by
  rw [spanFirstOrderIter_apply]
  simp

/-- At step `1`, `PaperLib.Optimization.spanFirstOrderIter` takes a single `β 0 1`-weighted step
along `g x₀`. -/
@[simp, grind =]
theorem spanFirstOrderIter_one (g : E → E) (β : ℕ → ℕ → ℝ) (x₀ : E) :
    spanFirstOrderIter g β x₀ 1 = x₀ - β 0 1 • g x₀ := by
  rw [spanFirstOrderIter_apply, Finset.sum_range_one, spanFirstOrderIter_zero]

/-- `PaperLib.Optimization.spanFirstOrderIter` up to index `k` depends only on the strict
lower-triangular entries `β i m` with `i < m` and `m ≤ k`. -/
theorem spanFirstOrderIter_congr_le (g : E → E) {β₁ β₂ : ℕ → ℕ → ℝ} (x₀ : E) {k : ℕ}
    (hβ : ∀ i m, i < m → m ≤ k → β₁ i m = β₂ i m) :
    spanFirstOrderIter g β₁ x₀ k = spanFirstOrderIter g β₂ x₀ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [spanFirstOrderIter_apply, spanFirstOrderIter_apply]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i < k := Finset.mem_range.mp hi
    have hi_eq : spanFirstOrderIter g β₁ x₀ i = spanFirstOrderIter g β₂ x₀ i :=
      ih i hik fun j m hjm hmi ↦ hβ j m hjm (hmi.trans hik.le)
    rw [hβ i k hik le_rfl, hi_eq]

/-- `PaperLib.Optimization.spanFirstOrderIter` depends only on the strict lower-triangular
entries `i < m` of the coefficient array `β`. -/
theorem spanFirstOrderIter_congr (g : E → E) {β₁ β₂ : ℕ → ℕ → ℝ} (x₀ : E)
    (hβ : ∀ i m, i < m → β₁ i m = β₂ i m) (k : ℕ) :
    spanFirstOrderIter g β₁ x₀ k = spanFirstOrderIter g β₂ x₀ k :=
  spanFirstOrderIter_congr_le g x₀ fun i m him _ ↦ hβ i m him

/-- Every displacement `spanFirstOrderIter g β x₀ k - x₀` lies in the `ℝ`-submodule spanned by
the past oracle evaluations `{g x_i | i < k}`. -/
theorem spanFirstOrderIter_sub_mem_span (g : E → E) (β : ℕ → ℕ → ℝ) (x₀ : E) (k : ℕ) :
    spanFirstOrderIter g β x₀ k - x₀ ∈
      Submodule.span ℝ
        ((fun i ↦ g (spanFirstOrderIter g β x₀ i)) '' (Finset.range k : Set ℕ)) := by
  rw [spanFirstOrderIter_apply, sub_sub_cancel_left]
  refine neg_mem (Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ (β i k) ?_)
  exact Submodule.subset_span ⟨i, hi, rfl⟩

/-- Scaling the vector field `g` by `a : ℝ` is equivalent to scaling the coefficient matrix `β`
by `a`. -/
theorem spanFirstOrderIter_smul_left (a : ℝ) (g : E → E) (β : ℕ → ℕ → ℝ) (x₀ : E) (k : ℕ) :
    spanFirstOrderIter (fun x ↦ a • g x) β x₀ k =
      spanFirstOrderIter g (fun i m ↦ a * β i m) x₀ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [spanFirstOrderIter_apply, spanFirstOrderIter_apply]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ih i (Finset.mem_range.mp hi), smul_smul, mul_comm]

/-- When the strict lower-triangular entries satisfy `β i m = h i` independently of `m > i`,
`PaperLib.Optimization.spanFirstOrderIter` satisfies the variable-stepsize gradient descent
recurrence `x_{k + 1} = x_k - h k • g x_k`. -/
theorem spanFirstOrderIter_succ_of_stepSeq (g : E → E) {β : ℕ → ℕ → ℝ} {h : ℕ → ℝ}
    (hβ : ∀ i m, i < m → β i m = h i) (x₀ : E) (k : ℕ) :
    spanFirstOrderIter g β x₀ (k + 1) =
      spanFirstOrderIter g β x₀ k - h k • g (spanFirstOrderIter g β x₀ k) := by
  have hk1 := spanFirstOrderIter_apply g β x₀ (k + 1)
  have hk := spanFirstOrderIter_apply g β x₀ k
  have hsum1 :
      ∑ i ∈ Finset.range (k + 1), β i (k + 1) • g (spanFirstOrderIter g β x₀ i) =
        ∑ i ∈ Finset.range (k + 1), h i • g (spanFirstOrderIter g β x₀ i) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hβ i (k + 1) (Finset.mem_range.mp hi)]
  have hsum2 :
      ∑ i ∈ Finset.range k, β i k • g (spanFirstOrderIter g β x₀ i) =
        ∑ i ∈ Finset.range k, h i • g (spanFirstOrderIter g β x₀ i) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hβ i k (Finset.mem_range.mp hi)]
  rw [hk1, hsum1, Finset.sum_range_succ, ← hsum2, sub_add_eq_sub_sub, ← hk]

/-- When all strict lower-triangular entries equal a constant stepsize `η`,
`PaperLib.Optimization.spanFirstOrderIter` satisfies the constant-step gradient descent
recurrence `x_{k + 1} = x_k - η • g x_k`. -/
theorem spanFirstOrderIter_succ_of_const (g : E → E) {β : ℕ → ℕ → ℝ} {η : ℝ}
    (hβ : ∀ i k, i < k → β i k = η) (x₀ : E) (k : ℕ) :
    spanFirstOrderIter g β x₀ (k + 1) =
      spanFirstOrderIter g β x₀ k - η • g (spanFirstOrderIter g β x₀ k) :=
  spanFirstOrderIter_succ_of_stepSeq g (h := fun _ ↦ η) hβ x₀ k

/-- When all strict lower-triangular entries equal `η`, `PaperLib.Optimization.spanFirstOrderIter`
agrees with `k`-fold iteration of the constant-step gradient map `x ↦ x - η • g x`. -/
theorem spanFirstOrderIter_eq_iterate_of_const (g : E → E) {β : ℕ → ℕ → ℝ} {η : ℝ}
    (hβ : ∀ i k, i < k → β i k = η) (x₀ : E) (k : ℕ) :
    spanFirstOrderIter g β x₀ k = (fun x ↦ x - η • g x)^[k] x₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [spanFirstOrderIter_succ_of_const g hβ x₀ k, ih, Function.iterate_succ_apply']

/-- Translation equivariance of `PaperLib.Optimization.spanFirstOrderIter`: shifting the initial
point by `c` and precomposing `g` with `x ↦ x - c` shifts every iterate by `c`. -/
theorem spanFirstOrderIter_translate (g : E → E) (β : ℕ → ℕ → ℝ) (x₀ c : E) (k : ℕ) :
    spanFirstOrderIter (fun x ↦ g (x - c)) β (x₀ + c) k =
      spanFirstOrderIter g β x₀ k + c := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [spanFirstOrderIter_apply, spanFirstOrderIter_apply]
    have hsum :
        ∑ i ∈ Finset.range k,
            β i k • g (spanFirstOrderIter (fun x ↦ g (x - c)) β (x₀ + c) i - c) =
          ∑ i ∈ Finset.range k, β i k • g (spanFirstOrderIter g β x₀ i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [ih i (Finset.mem_range.mp hi), add_sub_cancel_right]
    rw [hsum]
    abel

private lemma convexOn_univ_comp_add_right {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (c : E) :
    ConvexOn ℝ Set.univ (fun x ↦ f (x + c)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only
  have hlin : a • x + b • y + c = a • (x + c) + b • (y + c) := by
    calc
      a • x + b • y + c = a • x + b • y + (a + b) • c := by rw [hab, one_smul]
      _ = a • (x + c) + b • (y + c) := by rw [add_smul, smul_add, smul_add]; abel
  rw [hlin]
  exact hf.2 trivial trivial ha hb hab

end Module

/-! ### Smoothness under translation and the anytime gradient-norm conjecture -/

section SmoothShift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Coordinate-free `L`-smoothness is preserved under right translation `x ↦ x + c`. -/
theorem hasLipschitzGrad_comp_add_right {L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : TauCeti.HasLipschitzGrad L f g) (c : E) :
    TauCeti.HasLipschitzGrad L (fun x ↦ f (x + c)) (fun x ↦ g (x + c)) := by
  refine ⟨hf.nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hd := (hf.hasFDerivAt (x + c)).comp x ((hasFDerivAt_id x).add_const c)
    exact hd.congr_fderiv (by ext v; simp)
  · simpa [add_sub_add_right_eq_sub] using hf.lipschitz (x + c) (y + c)

end SmoothShift

/-- Open anytime gradient-norm lower-bound conjecture for horizon-independent span-based
first-order methods on smooth convex functions (Jelena Diakonikolas and Puqian Wang,
*Potential Function-Based Framework for Minimizing Gradients in Convex and Min-Max
Optimization*, SIAM Journal on Optimization 32(3), 1668–1697, 2022, Section 2.3, Conjecture 1):
there exists an absolute constant `C > 0` such that for every smoothness constant `L > 0`, every
coefficient schedule `β : ℕ → ℕ → ℝ`, and every `K₀ : ℕ`, there exist `K > K₀`, a dimension
`d : ℕ`, and a finite-dimensional `L`-smooth convex objective `f` attaining its global minimum at
`xStar` with `f xStar < f x₀` such that
`C * (L * (f x₀ - f xStar) / K) ≤ ‖g (spanFirstOrderIter g β x₀ K)‖ ^ 2`. -/
def AnytimeSpanGradNormConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℝ), 0 < L →
      ∀ (β : ℕ → ℕ → ℝ) (K₀ : ℕ),
        ∃ K : ℕ, K₀ < K ∧
          ∃ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
            (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
            (x₀ xStar : EuclideanSpace ℝ (Fin d)),
            TauCeti.HasLipschitzGrad L f g ∧
            ConvexOn ℝ Set.univ f ∧
            IsMinOn f Set.univ xStar ∧
            f xStar < f x₀ ∧
            C * (L * (f x₀ - f xStar) / (K : ℝ)) ≤
              ‖g (spanFirstOrderIter g β x₀ K)‖ ^ 2

/-- Characterization of `PaperLib.Optimization.AnytimeSpanGradNormConjecture`. -/
theorem anytimeSpanGradNormConjecture_iff :
    AnytimeSpanGradNormConjecture ↔
      ∃ C : ℝ, 0 < C ∧
        ∀ (L : ℝ), 0 < L →
          ∀ (β : ℕ → ℕ → ℝ) (K₀ : ℕ),
            ∃ K : ℕ, K₀ < K ∧
              ∃ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
                (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
                (x₀ xStar : EuclideanSpace ℝ (Fin d)),
                TauCeti.HasLipschitzGrad L f g ∧
                ConvexOn ℝ Set.univ f ∧
                IsMinOn f Set.univ xStar ∧
                f xStar < f x₀ ∧
                C * (L * (f x₀ - f xStar) / (K : ℝ)) ≤
                  ‖g (spanFirstOrderIter g β x₀ K)‖ ^ 2 :=
  Iff.rfl

/-- Under `PaperLib.Optimization.AnytimeSpanGradNormConjecture`, translation equivariance upgrades
the adversarial initial point `x₀` to any prescribed `xInit : EuclideanSpace ℝ (Fin d)` once
the horizon `K > K₀` and dimension `d` are witnessed. -/
theorem AnytimeSpanGradNormConjecture.exists_for_init (h : AnytimeSpanGradNormConjecture) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℝ), 0 < L →
        ∀ (β : ℕ → ℕ → ℝ) (K₀ : ℕ),
          ∃ K : ℕ, K₀ < K ∧
            ∃ d : ℕ, ∀ xInit : EuclideanSpace ℝ (Fin d),
              ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ)
                (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
                (xStar : EuclideanSpace ℝ (Fin d)),
                TauCeti.HasLipschitzGrad L f g ∧
                ConvexOn ℝ Set.univ f ∧
                IsMinOn f Set.univ xStar ∧
                f xStar < f xInit ∧
                C * (L * (f xInit - f xStar) / (K : ℝ)) ≤
                  ‖g (spanFirstOrderIter g β xInit K)‖ ^ 2 := by
  obtain ⟨C, hC, hConj⟩ := anytimeSpanGradNormConjecture_iff.mp h
  refine ⟨C, hC, fun L hL β K₀ ↦ ?_⟩
  obtain ⟨K, hK, d, f, g, x₀, xStar, hSmooth, hConv, hMin, hLt, hBound⟩ := hConj L hL β K₀
  refine ⟨K, hK, d, fun xInit ↦ ?_⟩
  let c := x₀ - xInit
  refine ⟨fun x ↦ f (x + c), fun x ↦ g (x + c), xStar - c,
    hasLipschitzGrad_comp_add_right hSmooth c,
    convexOn_univ_comp_add_right hConv c,
    fun x _ ↦ by simpa [sub_add_cancel] using hMin (mem_univ (x + c)), ?_, ?_⟩
  · simpa [c, sub_add_cancel, add_sub_cancel] using hLt
  · have htr :
        spanFirstOrderIter (fun x ↦ g (x + c)) β xInit K =
          spanFirstOrderIter g β x₀ K - c := by
      have h1 := spanFirstOrderIter_translate g β x₀ (-c) K
      simpa [c, sub_neg_eq_add, sub_eq_add_neg] using h1
    dsimp only
    rw [htr, sub_add_cancel]
    simpa [c, sub_add_cancel, add_sub_cancel] using hBound

/-- Under `PaperLib.Optimization.AnytimeSpanGradNormConjecture`, for every `L > 0`,
`β : ℕ → ℕ → ℝ`, and `K₀ : ℕ`, there exist `K > K₀`, a dimension `d : ℕ`, and a
finite-dimensional `L`-smooth convex objective initialized at `0` achieving the
`C * (L * (f 0 - f xStar) / K)` squared-gradient lower bound. -/
theorem AnytimeSpanGradNormConjecture.exists_zero_init (h : AnytimeSpanGradNormConjecture) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℝ), 0 < L →
        ∀ (β : ℕ → ℕ → ℝ) (K₀ : ℕ),
          ∃ K : ℕ, K₀ < K ∧
            ∃ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
              (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
              (xStar : EuclideanSpace ℝ (Fin d)),
              TauCeti.HasLipschitzGrad L f g ∧
              ConvexOn ℝ Set.univ f ∧
              IsMinOn f Set.univ xStar ∧
              f xStar < f 0 ∧
              C * (L * (f 0 - f xStar) / (K : ℝ)) ≤
                ‖g (spanFirstOrderIter g β 0 K)‖ ^ 2 := by
  obtain ⟨C, hC, hInit⟩ := h.exists_for_init
  refine ⟨C, hC, fun L hL β K₀ ↦ ?_⟩
  obtain ⟨K, hK, d, hd⟩ := hInit L hL β K₀
  obtain ⟨f, g, xStar, hS, hCv, hM, hLt, hB⟩ := hd 0
  exact ⟨K, hK, d, f, g, xStar, hS, hCv, hM, hLt, hB⟩

/-! ### Unconditional constant-step squared-gradient lower bound -/

section ConstStepLowerBound

private lemma one_sub_mul_le_pow {t : ℝ} (ht1 : t ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * t ≤ (1 - t) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hmul : (1 - (k : ℝ) * t) * (1 - t) ≤ (1 - t) ^ k * (1 - t) :=
      mul_le_mul_of_nonneg_right ih h1t
    have hsq : 0 ≤ (k : ℝ) * t ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg t)
    linarith

private lemma exists_curvature_const_step_lower_bound {L : ℝ} (hL : 0 < L) (η : ℝ)
    {K : ℕ} (hK : 0 < K) :
    ∃ μ : ℝ, 0 < μ ∧ μ ≤ L ∧
      (1 / 8 : ℝ) * (L * (μ / 2) / (K : ℝ)) ≤ μ ^ 2 * ((1 - η * μ) ^ K) ^ 2 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
  by_cases houter : η ≤ 0 ∨ 2 ≤ η * L
  · refine ⟨L, hL, le_rfl, ?_⟩
    have hbase : 1 ≤ (1 - η * L) ^ 2 := by
      rcases houter with hη0 | hη2
      · have hηL : η * L ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hη0 hL.le
        nlinarith [sq_nonneg (η * L)]
      · nlinarith
    have hpow : 1 ≤ ((1 - η * L) ^ K) ^ 2 := by
      rw [pow_right_comm]
      exact one_le_pow₀ hbase
    have hdiv : (1 / 8 : ℝ) * (L * (L / 2) / (K : ℝ)) ≤ L ^ 2 / 16 := by
      rw [show (1 / 8 : ℝ) * (L * (L / 2) / (K : ℝ)) = L ^ 2 / (16 * (K : ℝ)) by ring]
      exact div_le_div_of_nonneg_left (sq_nonneg L) (by positivity) (by linarith)
    nlinarith [sq_nonneg L]
  · push Not at houter
    obtain ⟨hη0, hη2⟩ := houter
    by_cases hsmall : 2 * (K : ℝ) * L * η ≤ 1
    · refine ⟨L, hL, le_rfl, ?_⟩
      have ht0 : 0 ≤ η * L := by positivity
      have hKt : (K : ℝ) * (η * L) ≤ 1 / 2 := by linarith
      have ht1 : η * L ≤ 1 := by
        have h1 : 1 * (η * L) ≤ (K : ℝ) * (η * L) :=
          mul_le_mul_of_nonneg_right hK1 ht0
        linarith
      have hbern : 1 / 2 ≤ (1 - η * L) ^ K := by
        linarith [one_sub_mul_le_pow ht1 K]
      have hpow : (1 / 4 : ℝ) ≤ ((1 - η * L) ^ K) ^ 2 := by
        have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hbern 2
        linarith
      have hdiv : (1 / 8 : ℝ) * (L * (L / 2) / (K : ℝ)) ≤ L ^ 2 / 16 := by
        rw [show (1 / 8 : ℝ) * (L * (L / 2) / (K : ℝ)) = L ^ 2 / (16 * (K : ℝ)) by ring]
        exact div_le_div_of_nonneg_left (sq_nonneg L) (by positivity) (by linarith)
      nlinarith [sq_nonneg L]
    · push Not at hsmall
      let μ : ℝ := 1 / (2 * (K : ℝ) * η)
      have hden : 0 < 2 * (K : ℝ) * η := by positivity
      have hμ0 : 0 < μ := div_pos one_pos hden
      have hμ_eq : 2 * (K : ℝ) * η * μ = 1 := by
        dsimp [μ]
        field_simp [hden.ne']
      have hμL : μ ≤ L := by
        have hlt : 2 * (K : ℝ) * η * μ < 2 * (K : ℝ) * η * L := by linarith
        exact (lt_of_mul_lt_mul_left hlt hden.le).le
      refine ⟨μ, hμ0, hμL, ?_⟩
      have ht_eq : η * μ = 1 / (2 * (K : ℝ)) := by
        dsimp [μ]
        field_simp [hKpos.ne', hη0.ne']
      have ht1 : η * μ ≤ 1 := by
        rw [ht_eq]
        exact div_le_one_of_le₀ (by linarith) (by positivity)
      have hKt : (K : ℝ) * (η * μ) = 1 / 2 := by
        rw [ht_eq]
        field_simp [hKpos.ne']
      have hbern : 1 / 2 ≤ (1 - η * μ) ^ K := by
        linarith [one_sub_mul_le_pow ht1 K]
      have hpow : (1 / 4 : ℝ) ≤ ((1 - η * μ) ^ K) ^ 2 := by
        have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hbern 2
        linarith
      have hL_lt : L < 4 * (K : ℝ) * μ := by
        have hmul : (2 * (K : ℝ) * μ) * (η * L) < (2 * (K : ℝ) * μ) * 2 :=
          mul_lt_mul_of_pos_left hη2 (by positivity)
        nlinarith
      have hlhs : (1 / 8 : ℝ) * (L * (μ / 2) / (K : ℝ)) ≤ μ ^ 2 / 4 := by
        rw [show (1 / 8 : ℝ) * (L * (μ / 2) / (K : ℝ)) = (L * μ) / (16 * (K : ℝ)) by ring,
          div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
        nlinarith
      nlinarith [sq_nonneg μ]

private lemma const_step_shifted_quad_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    {β : ℕ → ℕ → ℝ} {η μ : ℝ} (hβ : ∀ i k, i < k → β i k = η) (x₀ u : E) (k : ℕ) :
    spanFirstOrderIter (fun x ↦ μ • (x - (x₀ - u))) β x₀ k - (x₀ - u) =
      (1 - η * μ) ^ k • u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [spanFirstOrderIter_succ_of_const _ hβ x₀ k]
    have hstep :
        spanFirstOrderIter (fun x ↦ μ • (x - (x₀ - u))) β x₀ k -
            η • (μ • (spanFirstOrderIter (fun x ↦ μ • (x - (x₀ - u))) β x₀ k - (x₀ - u))) -
            (x₀ - u) =
          (1 - η * μ) •
            (spanFirstOrderIter (fun x ↦ μ • (x - (x₀ - u))) β x₀ k - (x₀ - u)) := by
      rw [smul_smul, sub_smul, one_smul]
      abel
    rw [hstep, ih, smul_smul, ← pow_succ']

private lemma convexOn_shifted_quad {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : ℝ} (hμ0 : 0 ≤ μ) (xStar : E) :
    ConvexOn ℝ Set.univ (fun x : E ↦ (μ / 2) * ‖x - xStar‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hsub : (a • x + b • y) - xStar = a • (x - xStar) + b • (y - xStar) := by
    calc
      (a • x + b • y) - xStar = (a • x + b • y) - (a + b) • xStar := by rw [hab, one_smul]
      _ = a • (x - xStar) + b • (y - xStar) := by rw [add_smul, smul_sub, smul_sub]; abel
  have htri : ‖(a • x + b • y) - xStar‖ ≤ a * ‖x - xStar‖ + b * ‖y - xStar‖ := by
    rw [hsub]
    calc
      ‖a • (x - xStar) + b • (y - xStar)‖
          ≤ ‖a • (x - xStar)‖ + ‖b • (y - xStar)‖ := norm_add_le _ _
      _ = a * ‖x - xStar‖ + b * ‖y - xStar‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq1 : ‖(a • x + b • y) - xStar‖ ^ 2 ≤ (a * ‖x - xStar‖ + b * ‖y - xStar‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsq2 : (a * ‖x - xStar‖ + b * ‖y - xStar‖) ^ 2 ≤
      a * ‖x - xStar‖ ^ 2 + b * ‖y - xStar‖ ^ 2 := by
    have hdiff : a * ‖x - xStar‖ ^ 2 + b * ‖y - xStar‖ ^ 2 -
        (a * ‖x - xStar‖ + b * ‖y - xStar‖) ^ 2 =
        a * b * (‖x - xStar‖ - ‖y - xStar‖) ^ 2 := by
      calc
        a * ‖x - xStar‖ ^ 2 + b * ‖y - xStar‖ ^ 2 -
            (a * ‖x - xStar‖ + b * ‖y - xStar‖) ^ 2
            = (a + b) * (a * ‖x - xStar‖ ^ 2 + b * ‖y - xStar‖ ^ 2) -
                (a * ‖x - xStar‖ + b * ‖y - xStar‖) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (‖x - xStar‖ - ‖y - xStar‖) ^ 2 := by ring
    nlinarith [sq_nonneg (‖x - xStar‖ - ‖y - xStar‖), mul_nonneg ha hb]
  have hsq : ‖(a • x + b • y) - xStar‖ ^ 2 ≤ a * ‖x - xStar‖ ^ 2 + b * ‖y - xStar‖ ^ 2 :=
    hsq1.trans hsq2
  have hμ2 : 0 ≤ μ / 2 := div_nonneg hμ0 zero_le_two
  calc
    (μ / 2) * ‖(a • x + b • y) - xStar‖ ^ 2
        ≤ (μ / 2) * (a * ‖x - xStar‖ ^ 2 + b * ‖y - xStar‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsq hμ2
    _ = a * ((μ / 2) * ‖x - xStar‖ ^ 2) + b * ((μ / 2) * ‖y - xStar‖ ^ 2) := by ring

section QuadraticInstance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma hasLipschitzGrad_shifted_quad {L μ : ℝ} (hμ0 : 0 < μ) (hμL : μ ≤ L) (xStar : E) :
    TauCeti.HasLipschitzGrad L (fun x ↦ (μ / 2) * ‖x - xStar‖ ^ 2)
      (fun x ↦ μ • (x - xStar)) := by
  refine ⟨hμ0.le.trans hμL, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hbase := TauCeti.hasLipschitzGrad_half_norm_sq (E := E).hasFDerivAt (x - xStar)
    have hcomp := hbase.comp x ((hasFDerivAt_id x).sub_const xStar)
    have hmul := hcomp.const_smul μ
    have hfun : (fun z : E ↦ (μ / 2) * ‖z - xStar‖ ^ 2) =
        fun z ↦ μ • (‖z - xStar‖ ^ 2 / 2) := by
      ext z; rw [smul_eq_mul]; ring
    rw [hfun]
    refine hmul.congr_fderiv ?_
    ext v
    simp
  · calc
      ‖μ • (x - xStar) - μ • (y - xStar)‖
          = ‖μ • (x - y)‖ := by rw [← smul_sub, sub_sub_sub_cancel_right]
      _ = μ * ‖x - y‖ := by rw [norm_smul, Real.norm_of_nonneg hμ0.le]
      _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_right hμL (norm_nonneg _)

/-- On any nontrivial real inner product space `E`, every constant-step span-based first-order
schedule (`∀ i k, i < k → β i k = η`) incurs a worst-case squared gradient norm of at least
`(1 / 8) * (L * (f x₀ - f xStar) / K)` at step `K > 0` on some `L`-smooth convex quadratic
objective attaining its global minimum at `xStar` with `f xStar < f x₀`. -/
theorem exists_hasLipschitzGrad_const_step_grad_sq_lower_bound_of_nontrivial [Nontrivial E]
    {L : ℝ} (hL : 0 < L) (η : ℝ) {β : ℕ → ℕ → ℝ} (hβ : ∀ i k, i < k → β i k = η)
    {K : ℕ} (hK : 0 < K) (x₀ : E) :
    ∃ (f : E → ℝ) (g : E → E) (xStar : E),
      TauCeti.HasLipschitzGrad L f g ∧
      ConvexOn ℝ Set.univ f ∧
      IsMinOn f Set.univ xStar ∧
      f xStar < f x₀ ∧
      (1 / 8 : ℝ) * (L * (f x₀ - f xStar) / (K : ℝ)) ≤
        ‖g (spanFirstOrderIter g β x₀ K)‖ ^ 2 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : E := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  obtain ⟨μ, hμ0, hμL, hμBound⟩ := exists_curvature_const_step_lower_bound hL η hK
  let xStar : E := x₀ - u
  let f : E → ℝ := fun x ↦ (μ / 2) * ‖x - xStar‖ ^ 2
  let g : E → E := fun x ↦ μ • (x - xStar)
  refine ⟨f, g, xStar,
    hasLipschitzGrad_shifted_quad hμ0 hμL xStar,
    convexOn_shifted_quad hμ0.le xStar,
    fun x _ ↦ ?_, ?_, ?_⟩
  · dsimp [f]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero]
    positivity
  · dsimp [f, xStar]
    rw [sub_self, norm_zero, sub_sub_cancel, hu]
    linarith
  · have hfx0 : f x₀ - f xStar = μ / 2 := by
      dsimp [f, xStar]
      rw [sub_self, norm_zero, sub_sub_cancel, hu]
      ring
    have hiter : g (spanFirstOrderIter g β x₀ K) = (μ * (1 - η * μ) ^ K) • u := by
      dsimp [g, xStar]
      rw [const_step_shifted_quad_sub hβ x₀ u K, smul_smul]
    have hgnorm : ‖g (spanFirstOrderIter g β x₀ K)‖ ^ 2 = μ ^ 2 * ((1 - η * μ) ^ K) ^ 2 := by
      rw [hiter, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
      ring
    rw [hfx0, hgnorm]
    exact hμBound

end QuadraticInstance

/-- Unconditional constant-step squared-gradient lower bound on `EuclideanSpace ℝ (Fin d)` for
`0 < d`: for every `L > 0`, constant stepsize `η : ℝ`, coefficient array `β : ℕ → ℕ → ℝ` with
`∀ i k, i < k → β i k = η`, step `K > 0`, and initial point `x₀`, there exists an `L`-smooth
convex objective `f` with gradient `g` and global minimizer `xStar` satisfying `f xStar < f x₀`
and `(1 / 8) * (L * (f x₀ - f xStar) / K) ≤ ‖g (spanFirstOrderIter g β x₀ K)‖ ^ 2`. -/
theorem exists_hasLipschitzGrad_const_step_grad_sq_lower_bound {d : ℕ} (hd : 0 < d)
    {L : ℝ} (hL : 0 < L) (η : ℝ) {β : ℕ → ℕ → ℝ} (hβ : ∀ i k, i < k → β i k = η)
    {K : ℕ} (hK : 0 < K) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (xStar : EuclideanSpace ℝ (Fin d)),
      TauCeti.HasLipschitzGrad L f g ∧
      ConvexOn ℝ Set.univ f ∧
      IsMinOn f Set.univ xStar ∧
      f xStar < f x₀ ∧
      (1 / 8 : ℝ) * (L * (f x₀ - f xStar) / (K : ℝ)) ≤
        ‖g (spanFirstOrderIter g β x₀ K)‖ ^ 2 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    refine ⟨(EuclideanSpace.equiv (Fin d) ℝ).symm (fun _ ↦ (1 : ℝ)), 0, fun h ↦ ?_⟩
    have h0 := congr_fun (congr_arg (EuclideanSpace.equiv (Fin d) ℝ) h) ⟨0, hd⟩
    simp at h0
  exact exists_hasLipschitzGrad_const_step_grad_sq_lower_bound_of_nontrivial hL η hβ hK x₀

end ConstStepLowerBound

end PaperLib.Optimization

end
