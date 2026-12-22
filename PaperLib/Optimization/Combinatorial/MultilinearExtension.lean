module

public import PaperLib.Optimization.Combinatorial.DRSubmodular
public import PaperLib.Optimization.Combinatorial.SubmodularSampling
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Multilinear Extension of a Set Function

Foundational theory of the product Bernoulli subset distribution (`Optimization.bernoulliSetDist`)
and the multilinear extension (`Optimization.multilinearExtension`) of a real-valued finite set
function $f : 2^\iota \to \mathbb{R}$:

1. **Product Bernoulli subset distribution (`Optimization.bernoulliSetDist`)**: independent subset
   sampling weights $\mu_y(S) = (\prod_{i \in S} y_i) (\prod_{j \notin S} (1 - y_j))$, unit total
   mass over $2^\iota$, probability-distribution membership on $[0, 1]^\iota$,
   $\{0, 1\}$-indicator point masses, coordinate affine decomposition, and recovery of inclusion
   marginals `ProbabilityTheory.setMarginal (bernoulliSetDist y) = y`.
2. **Multilinear extension (`Optimization.multilinearExtension`)**: expected value
   $F(x) = \sum_{S \subseteq \iota} f(S) \mu_x(S)$, linearity in $f$, evaluation on constants,
   cardinality, $\{0, 1\}$-indicator vectors, $0$, and $1$, coordinate affine decomposition along
   `Function.update`, and equivalence of nonnegativity on $[0, 1]^\iota$ with subsetwise
   nonnegativity of $f$.
3. **Smoothness, derivatives, DR-submodularity equivalence, and Lovász lower bound**: $C^\infty$
   smoothness and Fréchet differentiability of $F$, first partial derivatives as discrete
   coordinate differences and expected marginal returns, vanishing diagonal second partial
   derivatives, off-diagonal second partial derivatives as expected second differences, exact
   equivalence between continuous DR-submodularity of $F$ on $[0, 1]^\iota$ and discrete
   submodularity of $f$, the Lovász extension lower bound $\hat{f}(x) + f(\emptyset) \le F(x)$ on
   $[0, 1]^\iota$, and a non-monotone submodular witness on `Fin 2`.

## Main declarations

- `Optimization.bernoulliSetDist`, `Optimization.bernoulliSetDist_def`,
  `Optimization.bernoulliSetDist_apply`, `Optimization.bernoulliSetDist_eq_prod_ite`,
  `Optimization.bernoulliSetDist_nonneg`, `Optimization.sum_bernoulliSetDist`,
  `Optimization.isProbDist_bernoulliSetDist`, `Optimization.bernoulliSetDist_indicator`,
  `Optimization.bernoulliSetDist_eq_affine_update`, `Optimization.setMarginal_bernoulliSetDist`,
  `Optimization.setMarginal_bernoulliSetDist_apply`.
- `Optimization.multilinearExtension`, `Optimization.multilinearExtension_def`,
  `Optimization.multilinearExtension_apply`, `Optimization.multilinearExtension_eq_sum`,
  `Optimization.multilinearExtension_zero`, `Optimization.multilinearExtension_add`,
  `Optimization.multilinearExtension_sub`, `Optimization.multilinearExtension_neg`,
  `Optimization.multilinearExtension_smul`, `Optimization.multilinearExtension_const`,
  `Optimization.multilinearExtension_card`, `Optimization.multilinearExtension_indicator`,
  `Optimization.multilinearExtension_zero_vec`, `Optimization.multilinearExtension_one_vec`,
  `Optimization.multilinearExtension_eq_affine_update`,
  `Optimization.multilinearExtension_update_self_indep`,
  `Optimization.forall_mem_Icc_multilinearExtension_nonneg_iff`.
- `Optimization.contDiff_multilinearExtension`,
  `Optimization.differentiable_multilinearExtension`,
  `Optimization.continuous_multilinearExtension`,
  `Optimization.fderiv_multilinearExtension_single`,
  `Optimization.fderiv_multilinearExtension_apply`,
  `Optimization.fderiv_multilinearExtension_single_eq_sum`,
  `Optimization.contDiff_fderiv_multilinearExtension_single`,
  `Optimization.differentiable_fderiv_multilinearExtension_single`,
  `Optimization.fderiv_fderiv_multilinearExtension_single_self`,
  `Optimization.fderiv_fderiv_multilinearExtension_single_of_ne`,
  `Optimization.fderiv_fderiv_multilinearExtension_single_of_ne_eq_sum`.
- `Optimization.isDRSubmodularOn_Icc_multilinearExtension_iff`,
  `Optimization.lovaszExtension_add_empty_le_multilinearExtension`,
  `Optimization.lovaszExtension_le_multilinearExtension_of_map_empty`,
  `Optimization.exists_nonmonotone_submodular_multilinearExtension_fin_two`.

## References

* Shengminjie Chen, Donglei Du, Wenguo Yang, Dachuan Xu, Suixiang Gao, *Continuous Non-monotone
  DR-submodular Maximization with Down-closed Convex Constraint*, arXiv:2307.09616 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace Optimization

open scoped BigOperators

/-! ### Product Bernoulli subset distribution -/

section BernoulliSetDist

variable {ι : Type*} [Fintype ι]

/-- Product Bernoulli subset weight
$\mu_y(S) = (\prod_{i \in S} y_i) (\prod_{j \notin S} (1 - y_j))$ associated with a coordinate
vector $y \in \mathbb{R}^\iota$. -/
noncomputable def bernoulliSetDist (y : ι → ℝ) (S : Finset ι) : ℝ := by
  classical
  exact (∏ i ∈ S, y i) * (∏ j ∈ Sᶜ, (1 - y j))

/-- Unfolding formula for `Optimization.bernoulliSetDist`. -/
theorem bernoulliSetDist_def [DecidableEq ι] (y : ι → ℝ) :
    bernoulliSetDist y = fun S ↦ (∏ i ∈ S, y i) * (∏ j ∈ Sᶜ, (1 - y j)) := by
  ext S
  dsimp only [bernoulliSetDist]
  obtain rfl : Classical.decEq ι = ‹DecidableEq ι› := Subsingleton.elim _ _
  rfl

/-- Pointwise evaluation of `Optimization.bernoulliSetDist` at `S : Finset ι`. -/
@[grind =]
theorem bernoulliSetDist_apply [DecidableEq ι] (y : ι → ℝ) (S : Finset ι) :
    bernoulliSetDist y S = (∏ i ∈ S, y i) * (∏ j ∈ Sᶜ, (1 - y j)) :=
  congrFun (bernoulliSetDist_def y) S

/-- Full-ground-set product representation of `Optimization.bernoulliSetDist`. -/
theorem bernoulliSetDist_eq_prod_ite [DecidableEq ι] (y : ι → ℝ) (S : Finset ι) :
    bernoulliSetDist y S = ∏ i : ι, if i ∈ S then y i else 1 - y i := by
  rw [bernoulliSetDist_apply]
  have h1 : (∏ i ∈ S, y i) = ∏ i ∈ S, if i ∈ S then y i else 1 - y i :=
    Finset.prod_congr rfl fun i hi ↦ by simp [hi]
  have h2 : (∏ j ∈ Sᶜ, (1 - y j)) = ∏ j ∈ Sᶜ, if j ∈ S then y j else 1 - y j :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Finset.mem_compl.mp hj]
  rw [h1, h2, ← Finset.prod_union disjoint_compl_right, Finset.union_compl]

/-- Every subset weight `bernoulliSetDist y S` is nonnegative when `y ∈ Set.Icc 0 1`. -/
theorem bernoulliSetDist_nonneg {y : ι → ℝ} (hy : y ∈ Set.Icc (0 : ι → ℝ) 1) (S : Finset ι) :
    0 ≤ bernoulliSetDist y S := by
  classical
  rw [bernoulliSetDist_apply]
  exact mul_nonneg (Finset.prod_nonneg fun i _ ↦ hy.1 i)
    (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hy.2 j))

/-- The product Bernoulli subset weights sum to `1` over all subsets `S : Finset ι` for every
vector `y : ι → ℝ`. -/
@[simp]
theorem sum_bernoulliSetDist (y : ι → ℝ) : ∑ S : Finset ι, bernoulliSetDist y S = 1 := by
  classical
  simp_rw [bernoulliSetDist_apply]
  rw [← Fintype.prod_add y (fun i ↦ 1 - y i)]
  exact Finset.prod_eq_one fun i _ ↦ add_sub_cancel (y i) 1

/-- For `y ∈ Set.Icc 0 1`, `bernoulliSetDist y` is a probability distribution on `Finset ι`. -/
theorem isProbDist_bernoulliSetDist {y : ι → ℝ} (hy : y ∈ Set.Icc (0 : ι → ℝ) 1) :
    ProbabilityTheory.IsProbDist (bernoulliSetDist y) :=
  ProbabilityTheory.isProbDist_iff.mpr ⟨bernoulliSetDist_nonneg hy, sum_bernoulliSetDist y⟩

/-- At the `{0, 1}`-indicator vector of `T : Finset ι`, `bernoulliSetDist` is the Dirac point mass
at `T`. -/
@[simp]
theorem bernoulliSetDist_indicator [DecidableEq ι] (T S : Finset ι) :
    bernoulliSetDist (fun i ↦ if i ∈ T then (1 : ℝ) else 0) S = if S = T then 1 else 0 := by
  rw [bernoulliSetDist_eq_prod_ite]
  by_cases hST : S = T
  · subst hST
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases hi : i ∈ S <;> simp [hi]
  · simp only [hST, ↓reduceIte]
    have hne : ∃ i, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
      by_contra hall
      push Not at hall
      exact hST (Finset.ext fun i ↦
        ⟨(hall i).1, fun hiT ↦ by_contra fun hiS ↦ (hall i).2 hiS hiT⟩)
    obtain ⟨i₀, hi₀⟩ := hne
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rcases hi₀ with ⟨hS, hT⟩ | ⟨hS, hT⟩ <;> simp [hS, hT]

private lemma bernoulliSetDist_split_coord [DecidableEq ι] (y : ι → ℝ) (i : ι) (S : Finset ι) :
    bernoulliSetDist y S =
      (if i ∈ S then y i else 1 - y i) *
        ∏ j ∈ Finset.univ.erase i, if j ∈ S then y j else 1 - y j := by
  rw [bernoulliSetDist_eq_prod_ite, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]

private lemma prod_erase_update_ite [DecidableEq ι] (y : ι → ℝ) (i : ι) (c : ℝ) (S : Finset ι) :
    (∏ j ∈ Finset.univ.erase i,
        if j ∈ S then Function.update y i c j else 1 - Function.update y i c j) =
      ∏ j ∈ Finset.univ.erase i, if j ∈ S then y j else 1 - y j :=
  Finset.prod_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Coordinate affine decomposition of `bernoulliSetDist y S` at coordinate `i`. -/
theorem bernoulliSetDist_eq_affine_update [DecidableEq ι] (y : ι → ℝ) (i : ι) (S : Finset ι) :
    bernoulliSetDist y S =
      (1 - y i) * bernoulliSetDist (Function.update y i 0) S +
        y i * bernoulliSetDist (Function.update y i 1) S := by
  rw [bernoulliSetDist_split_coord y i S,
    bernoulliSetDist_split_coord (Function.update y i 0) i S,
    bernoulliSetDist_split_coord (Function.update y i 1) i S,
    prod_erase_update_ite, prod_erase_update_ite]
  by_cases hi : i ∈ S <;> simp [hi]

private lemma ite_mem_bernoulliSetDist_eq_mul_update_one [DecidableEq ι] (y : ι → ℝ) (i : ι)
    (S : Finset ι) :
    (if i ∈ S then bernoulliSetDist y S else 0) =
      y i * bernoulliSetDist (Function.update y i 1) S := by
  rw [bernoulliSetDist_split_coord y i S,
    bernoulliSetDist_split_coord (Function.update y i 1) i S,
    prod_erase_update_ite]
  by_cases hi : i ∈ S <;> simp [hi]

/-- The inclusion marginal vector of `bernoulliSetDist y` equals `y`. -/
@[simp]
theorem setMarginal_bernoulliSetDist (y : ι → ℝ) :
    ProbabilityTheory.setMarginal (bernoulliSetDist y) = y := by
  classical
  ext i
  rw [ProbabilityTheory.setMarginal_apply]
  simp_rw [ite_mem_bernoulliSetDist_eq_mul_update_one y i, ← Finset.mul_sum,
    sum_bernoulliSetDist, mul_one]

/-- Pointwise evaluation of the inclusion marginal of `bernoulliSetDist y` at coordinate `i`. -/
theorem setMarginal_bernoulliSetDist_apply (y : ι → ℝ) (i : ι) :
    ProbabilityTheory.setMarginal (bernoulliSetDist y) i = y i :=
  congrFun (setMarginal_bernoulliSetDist y) i

end BernoulliSetDist

/-! ### Multilinear extension: algebraic, indicator, and coordinate-affine structure -/

section MultilinearExtensionBasic

variable {ι : Type*} [Fintype ι]

/-- The **multilinear extension** $F(x) = \sum_{S \subseteq \iota} f(S) \mu_x(S)$ of a set
function $f : 2^\iota \to \mathbb{R}$ evaluated at $x \in \mathbb{R}^\iota$. -/
noncomputable def multilinearExtension (f : Finset ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ S : Finset ι, f S * bernoulliSetDist x S

/-- Unfolding formula for `Optimization.multilinearExtension`. -/
theorem multilinearExtension_def (f : Finset ι → ℝ) :
    multilinearExtension f = fun x ↦ ∑ S : Finset ι, f S * bernoulliSetDist x S := by
  ext x
  dsimp only [multilinearExtension]

/-- Pointwise evaluation of `Optimization.multilinearExtension` as a sum over `Finset ι`. -/
@[grind =]
theorem multilinearExtension_apply (f : Finset ι → ℝ) (x : ι → ℝ) :
    multilinearExtension f x = ∑ S : Finset ι, f S * bernoulliSetDist x S :=
  congrFun (multilinearExtension_def f) x

/-- Explicit product-monomial expansion of `Optimization.multilinearExtension`. -/
theorem multilinearExtension_eq_sum [DecidableEq ι] (f : Finset ι → ℝ) (x : ι → ℝ) :
    multilinearExtension f x =
      ∑ S : Finset ι, f S * (∏ i ∈ S, x i) * (∏ j ∈ Sᶜ, (1 - x j)) := by
  rw [multilinearExtension_apply]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [bernoulliSetDist_apply, mul_assoc]

/-- The multilinear extension of the identically zero set function is `0`. -/
@[simp]
theorem multilinearExtension_zero (x : ι → ℝ) :
    multilinearExtension (0 : Finset ι → ℝ) x = 0 := by
  simp [multilinearExtension_apply]

/-- Linearity of `multilinearExtension` under pointwise addition of set functions. -/
theorem multilinearExtension_add (f g : Finset ι → ℝ) (x : ι → ℝ) :
    multilinearExtension (fun S ↦ f S + g S) x =
      multilinearExtension f x + multilinearExtension g x := by
  simp only [multilinearExtension_apply, add_mul, Finset.sum_add_distrib]

/-- Linearity of `multilinearExtension` under pointwise subtraction of set functions. -/
theorem multilinearExtension_sub (f g : Finset ι → ℝ) (x : ι → ℝ) :
    multilinearExtension (fun S ↦ f S - g S) x =
      multilinearExtension f x - multilinearExtension g x := by
  simp only [multilinearExtension_apply, sub_mul, Finset.sum_sub_distrib]

/-- Linearity of `multilinearExtension` under pointwise negation of a set function. -/
theorem multilinearExtension_neg (f : Finset ι → ℝ) (x : ι → ℝ) :
    multilinearExtension (fun S ↦ -f S) x = -multilinearExtension f x := by
  simp only [multilinearExtension_apply, neg_mul, Finset.sum_neg_distrib]

/-- Homogeneity of `multilinearExtension` under scalar multiplication of a set function. -/
theorem multilinearExtension_smul (c : ℝ) (f : Finset ι → ℝ) (x : ι → ℝ) :
    multilinearExtension (fun S ↦ c • f S) x = c • multilinearExtension f x := by
  simp only [multilinearExtension_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- The multilinear extension of a constant set function `fun _ ↦ c` is identically `c`. -/
@[simp]
theorem multilinearExtension_const (c : ℝ) (x : ι → ℝ) :
    multilinearExtension (fun _ : Finset ι ↦ c) x = c := by
  rw [multilinearExtension_apply, ← Finset.mul_sum, sum_bernoulliSetDist, mul_one]

/-- The multilinear extension of subset cardinality `S ↦ (S.card : ℝ)` is `∑ i, x i`. -/
theorem multilinearExtension_card (x : ι → ℝ) :
    multilinearExtension (fun S : Finset ι ↦ (S.card : ℝ)) x = ∑ i : ι, x i := by
  classical
  rw [multilinearExtension_apply]
  have hcard : ∀ S : Finset ι,
      (S.card : ℝ) * bernoulliSetDist x S =
        ∑ i : ι, if i ∈ S then bernoulliSetDist x S else 0 := fun S ↦ by
    have hc : (S.card : ℝ) = ∑ i : ι, if i ∈ S then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter]
      simp
    rw [hc, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  simp_rw [hcard]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← ProbabilityTheory.setMarginal_apply, setMarginal_bernoulliSetDist_apply]

/-- Evaluating `multilinearExtension f` at the `{0, 1}`-indicator vector of `T` recovers `f T`. -/
@[simp]
theorem multilinearExtension_indicator [DecidableEq ι] (f : Finset ι → ℝ) (T : Finset ι) :
    multilinearExtension f (fun i ↦ if i ∈ T then (1 : ℝ) else 0) = f T := by
  simp [multilinearExtension_apply]

/-- Evaluating `multilinearExtension f` at `0` recovers `f ∅`. -/
@[simp]
theorem multilinearExtension_zero_vec (f : Finset ι → ℝ) :
    multilinearExtension f 0 = f ∅ := by
  classical
  have h0 : (0 : ι → ℝ) = fun i ↦ if i ∈ (∅ : Finset ι) then (1 : ℝ) else 0 := by ext i; simp
  rw [h0, multilinearExtension_indicator]

/-- Evaluating `multilinearExtension f` at `1` recovers `f Finset.univ`. -/
@[simp]
theorem multilinearExtension_one_vec (f : Finset ι → ℝ) :
    multilinearExtension f 1 = f Finset.univ := by
  classical
  have h1 : (1 : ι → ℝ) = fun i ↦ if i ∈ (Finset.univ : Finset ι) then (1 : ℝ) else 0 := by
    ext i; simp
  rw [h1, multilinearExtension_indicator]

/-- **Coordinate affine decomposition**: along any coordinate `i : ι`, `multilinearExtension f x`
is the affine interpolation `(1 - x i) * F(x[i := 0]) + x i * F(x[i := 1])`. -/
theorem multilinearExtension_eq_affine_update [DecidableEq ι] (f : Finset ι → ℝ) (x : ι → ℝ)
    (i : ι) :
    multilinearExtension f x =
      (1 - x i) * multilinearExtension f (Function.update x i 0) +
        x i * multilinearExtension f (Function.update x i 1) := by
  simp only [multilinearExtension_apply, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [bernoulliSetDist_eq_affine_update x i S]
  ring

/-- Updating the same coordinate `i` twice leaves `multilinearExtension f` independent of the
intermediate value `s`. -/
theorem multilinearExtension_update_self_indep [DecidableEq ι] (f : Finset ι → ℝ) (x : ι → ℝ)
    (i : ι) (s t : ℝ) :
    multilinearExtension f (Function.update (Function.update x i s) i t) =
      multilinearExtension f (Function.update x i t) := by
  rw [Function.update_idem]

/-- `multilinearExtension f` is nonnegative everywhere on `Set.Icc 0 1` if and only if `f` is
nonnegative on every subset `S : Finset ι`. -/
theorem forall_mem_Icc_multilinearExtension_nonneg_iff {f : Finset ι → ℝ} :
    (∀ x ∈ Set.Icc (0 : ι → ℝ) 1, 0 ≤ multilinearExtension f x) ↔ ∀ S : Finset ι, 0 ≤ f S := by
  classical
  refine ⟨fun h S ↦ ?_, fun hf x hx ↦ ?_⟩
  · let ind : ι → ℝ := fun i ↦ if i ∈ S then 1 else 0
    have hind : ind ∈ Set.Icc (0 : ι → ℝ) 1 :=
      ⟨fun i ↦ by dsimp only [ind]; split_ifs <;> norm_num,
       fun i ↦ by dsimp only [ind]; split_ifs <;> norm_num⟩
    simpa only [ind, multilinearExtension_indicator] using h ind hind
  · rw [multilinearExtension_apply]
    exact Finset.sum_nonneg fun S _ ↦ mul_nonneg (hf S) (bernoulliSetDist_nonneg hx S)

end MultilinearExtensionBasic

/-! ### Smoothness, Fréchet derivatives, DR-submodularity, and Lovász lower bound -/

section LineHelpers

private lemma hasDerivAt_line_fderiv {ι : Type*} [Finite ι] {F : (ι → ℝ) → ℝ} {x v : ι → ℝ}
    (hd : DifferentiableAt ℝ F x) :
    HasDerivAt (fun t : ℝ ↦ F (x + t • v)) (fderiv ℝ F x v) 0 := by
  cases nonempty_fintype ι
  have hlin : HasFDerivAt (fun t : ℝ ↦ x + t • v)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight v) 0 :=
    ((hasFDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hd0 : DifferentiableAt ℝ F (x + (0 : ℝ) • v) := by simpa using hd
  have hcomp := (hd0.hasFDerivAt.comp 0 hlin).hasDerivAt
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul,
    zero_smul, add_zero] using hcomp

private lemma add_smul_single_eq_update {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (i : ι) (t : ℝ) :
    x + t • Pi.single i 1 = Function.update x i (x i + t) := by
  ext j
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

private lemma hasDerivAt_affine_zero (a b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a + t * b) b 0 := by
  simpa only [one_mul, zero_add] using ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a

end LineHelpers

section MultilinearExtensionCalculus

variable {ι : Type*} [Fintype ι]

private lemma contDiff_finset_prod {α : Type*} {n : WithTop ℕ∞} (s : Finset α)
    (g : α → (ι → ℝ) → ℝ) (hg : ∀ a ∈ s, ContDiff ℝ n (g a)) :
    ContDiff ℝ n (fun x : ι → ℝ ↦ ∏ a ∈ s, g a x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

/-- The multilinear extension of any finite set function is $C^n$ smooth on `ι → ℝ` for every
smoothness order `n : WithTop ℕ∞` (including `n = ⊤`). -/
theorem contDiff_multilinearExtension (f : Finset ι → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (multilinearExtension f) := by
  classical
  have heq : multilinearExtension f = fun x : ι → ℝ ↦
      ∑ S : Finset ι, f S * ((∏ i ∈ S, x i) * (∏ j ∈ Sᶜ, (1 - x j))) := by
    ext x
    rw [multilinearExtension_eq_sum]
    exact Finset.sum_congr rfl fun S _ ↦ mul_assoc _ _ _
  rw [heq]
  refine ContDiff.sum fun S _ ↦ contDiff_const.mul ?_
  refine (contDiff_finset_prod S (fun i x ↦ x i) fun i _ ↦
    contDiff_apply ℝ (fun _ : ι ↦ ℝ) i).mul ?_
  exact contDiff_finset_prod Sᶜ (fun j x ↦ 1 - x j) fun j _ ↦
    contDiff_const.sub (contDiff_apply ℝ (fun _ : ι ↦ ℝ) j)

/-- The multilinear extension of any finite set function is Fréchet differentiable on `ι → ℝ`. -/
theorem differentiable_multilinearExtension (f : Finset ι → ℝ) :
    Differentiable ℝ (multilinearExtension f) :=
  (contDiff_multilinearExtension (n := 1) f).differentiable_one

/-- The multilinear extension of any finite set function is continuous on `ι → ℝ`. -/
theorem continuous_multilinearExtension (f : Finset ι → ℝ) :
    Continuous (multilinearExtension f) :=
  (contDiff_multilinearExtension (n := 0) f).continuous

/-- **First partial derivative of the multilinear extension**: along the `i`-th basis vector
`Pi.single i 1`, the directional derivative equals the coordinate difference
`F(x[i := 1]) - F(x[i := 0])`. -/
theorem fderiv_multilinearExtension_single [DecidableEq ι] (f : Finset ι → ℝ) (x : ι → ℝ)
    (i : ι) :
    fderiv ℝ (multilinearExtension f) x (Pi.single i 1) =
      multilinearExtension f (Function.update x i 1) -
        multilinearExtension f (Function.update x i 0) := by
  set A : ℝ := multilinearExtension f (Function.update x i 0)
  set B : ℝ := multilinearExtension f (Function.update x i 1)
  have hline : (fun t : ℝ ↦ multilinearExtension f (x + t • Pi.single i 1)) =
      fun t : ℝ ↦ ((1 - x i) * A + x i * B) + t * (B - A) := by
    ext t
    rw [add_smul_single_eq_update, multilinearExtension_eq_affine_update f _ i,
      Function.update_idem, Function.update_idem, Function.update_self]
    ring
  have hd1 := hasDerivAt_line_fderiv (v := Pi.single i 1)
    (differentiable_multilinearExtension f x)
  rw [hline] at hd1
  exact hd1.unique (hasDerivAt_affine_zero ((1 - x i) * A + x i * B) (B - A))

/-- **Fréchet derivative of the multilinear extension**: at `x : ι → ℝ` in direction `v : ι → ℝ`,
`fderiv ℝ (multilinearExtension f) x v` expands as
`∑ i, (F(x[i := 1]) - F(x[i := 0])) * v i`. -/
theorem fderiv_multilinearExtension_apply [DecidableEq ι] (f : Finset ι → ℝ) (x v : ι → ℝ) :
    fderiv ℝ (multilinearExtension f) x v =
      ∑ i : ι,
        (multilinearExtension f (Function.update x i 1) -
          multilinearExtension f (Function.update x i 0)) * v i := by
  have hv : v = ∑ i : ι, v i • Pi.single i 1 := by ext j; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, fderiv_multilinearExtension_single, mul_comm]

private lemma sum_finset_split_notMem [DecidableEq ι] (i : ι) (Φ : Finset ι → ℝ) :
    (∑ T : Finset ι, Φ T) =
      ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (i ∉ ·), (Φ (insert i S) + Φ S) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (i ∈ ·), Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_nbij' (fun T ↦ T.erase i) (fun S ↦ insert i S) ?_ ?_ ?_ ?_ ?_
  · intro T _; simp
  · intro S _; simp
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    exact Finset.insert_erase hT
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact Finset.erase_insert hS
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    rw [Finset.insert_erase hT]

private lemma bernoulliSetDist_update_one_insert_of_notMem [DecidableEq ι] (x : ι → ℝ) {i : ι}
    {S : Finset ι} (hi : i ∉ S) :
    bernoulliSetDist (Function.update x i 1) (insert i S) =
      (∏ a ∈ S, x a) * (∏ b ∈ (insert i S)ᶜ, (1 - x b)) := by
  rw [bernoulliSetDist_apply, Finset.prod_insert hi, Function.update_self, one_mul]
  congr 1
  · refine Finset.prod_congr rfl fun a ha ↦ ?_
    have hai : a ≠ i := by rintro rfl; exact hi ha
    rw [Function.update_of_ne hai]
  · exact Finset.prod_congr rfl fun b hb ↦ by
      have hbi : b ≠ i := by rintro rfl; exact Finset.mem_compl.mp hb (by simp)
      rw [Function.update_of_ne hbi]

private lemma bernoulliSetDist_update_one_of_notMem [DecidableEq ι] (x : ι → ℝ) {i : ι}
    {S : Finset ι} (hi : i ∉ S) :
    bernoulliSetDist (Function.update x i 1) S = 0 := by
  rw [bernoulliSetDist_eq_prod_ite]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp [hi]

private lemma bernoulliSetDist_update_zero_insert [DecidableEq ι] (x : ι → ℝ) (i : ι)
    (S : Finset ι) :
    bernoulliSetDist (Function.update x i 0) (insert i S) = 0 := by
  rw [bernoulliSetDist_eq_prod_ite]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp

private lemma bernoulliSetDist_update_zero_of_notMem [DecidableEq ι] (x : ι → ℝ) {i : ι}
    {S : Finset ι} (hi : i ∉ S) :
    bernoulliSetDist (Function.update x i 0) S =
      (∏ a ∈ S, x a) * (∏ b ∈ (insert i S)ᶜ, (1 - x b)) := by
  rw [bernoulliSetDist_apply]
  have hcompl : Sᶜ = insert i (insert i S)ᶜ := by
    ext b
    by_cases hbi : b = i
    · subst hbi; simp [hi]
    · simp [hbi]
  have hi_not_compl : i ∉ (insert i S)ᶜ := by simp
  congr 1
  · refine Finset.prod_congr rfl fun a ha ↦ ?_
    have hai : a ≠ i := by rintro rfl; exact hi ha
    rw [Function.update_of_ne hai]
  · rw [hcompl, Finset.prod_insert hi_not_compl, Function.update_self, sub_zero, one_mul]
    exact Finset.prod_congr rfl fun b hb ↦ by
      have hbi : b ≠ i := by rintro rfl; exact Finset.mem_compl.mp hb (by simp)
      rw [Function.update_of_ne hbi]

private lemma multilinearExtension_update_one_eq_sum [DecidableEq ι] (f : Finset ι → ℝ)
    (x : ι → ℝ) (i : ι) :
    multilinearExtension f (Function.update x i 1) =
      ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (i ∉ ·),
        f (insert i S) * (∏ a ∈ S, x a) * (∏ b ∈ (insert i S)ᶜ, (1 - x b)) := by
  rw [multilinearExtension_apply, sum_finset_split_notMem i]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  rw [bernoulliSetDist_update_one_insert_of_notMem x hS,
    bernoulliSetDist_update_one_of_notMem x hS, mul_zero, add_zero, mul_assoc]

private lemma multilinearExtension_update_zero_eq_sum [DecidableEq ι] (f : Finset ι → ℝ)
    (x : ι → ℝ) (i : ι) :
    multilinearExtension f (Function.update x i 0) =
      ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (i ∉ ·),
        f S * (∏ a ∈ S, x a) * (∏ b ∈ (insert i S)ᶜ, (1 - x b)) := by
  rw [multilinearExtension_apply, sum_finset_split_notMem i]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  rw [bernoulliSetDist_update_zero_insert x i S,
    bernoulliSetDist_update_zero_of_notMem x hS, mul_zero, zero_add, mul_assoc]

/-- **Expected marginal-return expansion of the partial derivative**: along coordinate `i`,
`fderiv ℝ (multilinearExtension f) x (Pi.single i 1)` equals the weighted sum of marginal returns
`f (insert i S) - f S` over all subsets `S` with `i ∉ S`. -/
theorem fderiv_multilinearExtension_single_eq_sum [DecidableEq ι] (f : Finset ι → ℝ) (x : ι → ℝ)
    (i : ι) :
    fderiv ℝ (multilinearExtension f) x (Pi.single i 1) =
      ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (i ∉ ·),
        (f (insert i S) - f S) * (∏ a ∈ S, x a) * (∏ b ∈ (insert i S)ᶜ, (1 - x b)) := by
  rw [fderiv_multilinearExtension_single, multilinearExtension_update_one_eq_sum,
    multilinearExtension_update_zero_eq_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun S _ ↦ by ring

private lemma contDiff_update_const [DecidableEq ι] {n : WithTop ℕ∞} (i : ι) (c : ℝ) :
    ContDiff ℝ n (fun z : ι → ℝ ↦ Function.update z i c) :=
  contDiff_pi' fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa [Function.update_self] using contDiff_const
    · simpa [Function.update_of_ne hji] using contDiff_apply ℝ (fun _ : ι ↦ ℝ) j

/-- Each coordinate partial-derivative map
`z ↦ fderiv ℝ (multilinearExtension f) z (Pi.single i 1)` is $C^n$ smooth for every
`n : WithTop ℕ∞`. -/
theorem contDiff_fderiv_multilinearExtension_single [DecidableEq ι] (f : Finset ι → ℝ) (i : ι)
    {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun z ↦ fderiv ℝ (multilinearExtension f) z (Pi.single i 1)) := by
  have heq : (fun z ↦ fderiv ℝ (multilinearExtension f) z (Pi.single i 1)) =
      fun z ↦ multilinearExtension f (Function.update z i 1) -
        multilinearExtension f (Function.update z i 0) :=
    funext fun z ↦ fderiv_multilinearExtension_single f z i
  rw [heq]
  exact ((contDiff_multilinearExtension f).comp (contDiff_update_const i 1)).sub
    ((contDiff_multilinearExtension f).comp (contDiff_update_const i 0))

/-- Each coordinate partial-derivative map
`z ↦ fderiv ℝ (multilinearExtension f) z (Pi.single i 1)` is Fréchet differentiable on `ι → ℝ`. -/
theorem differentiable_fderiv_multilinearExtension_single [DecidableEq ι] (f : Finset ι → ℝ)
    (i : ι) :
    Differentiable ℝ (fun z ↦ fderiv ℝ (multilinearExtension f) z (Pi.single i 1)) :=
  (contDiff_fderiv_multilinearExtension_single (n := 1) f i).differentiable_one

/-- **Vanishing diagonal second partial derivatives**: for every coordinate `i : ι`,
$\partial_i \partial_i F(x) = 0$ identically on `ι → ℝ`. -/
theorem fderiv_fderiv_multilinearExtension_single_self [DecidableEq ι] (f : Finset ι → ℝ)
    (x : ι → ℝ) (i : ι) :
    fderiv ℝ (fun z ↦ fderiv ℝ (multilinearExtension f) z (Pi.single i 1)) x (Pi.single i 1) =
      0 := by
  let g : (ι → ℝ) → ℝ := fun z ↦ fderiv ℝ (multilinearExtension f) z (Pi.single i 1)
  have hconst : (fun t : ℝ ↦ g (x + t • Pi.single i 1)) = fun _ : ℝ ↦ g x := by
    ext t
    simp only [g, fderiv_multilinearExtension_single, add_smul_single_eq_update,
      Function.update_idem]
  have hd1 := hasDerivAt_line_fderiv (v := Pi.single i 1)
    (differentiable_fderiv_multilinearExtension_single f i x)
  change HasDerivAt (fun t : ℝ ↦ g (x + t • Pi.single i 1)) _ 0 at hd1
  rw [hconst] at hd1
  exact hd1.unique (hasDerivAt_const 0 (g x))

/-- **Off-diagonal second partial derivatives as discrete second differences**: for `i ≠ j`,
$\partial_j \partial_i F(x)$ equals
`F(x[i := 1, j := 1]) - F(x[i := 1, j := 0]) - F(x[i := 0, j := 1]) + F(x[i := 0, j := 0])`. -/
theorem fderiv_fderiv_multilinearExtension_single_of_ne [DecidableEq ι] (f : Finset ι → ℝ)
    (x : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    fderiv ℝ (fun z ↦ fderiv ℝ (multilinearExtension f) z (Pi.single i 1)) x (Pi.single j 1) =
      multilinearExtension f (Function.update (Function.update x i 1) j 1) -
        multilinearExtension f (Function.update (Function.update x i 1) j 0) -
        multilinearExtension f (Function.update (Function.update x i 0) j 1) +
        multilinearExtension f (Function.update (Function.update x i 0) j 0) := by
  let g : (ι → ℝ) → ℝ := fun z ↦ fderiv ℝ (multilinearExtension f) z (Pi.single i 1)
  have hcomm : ∀ (c t : ℝ),
      Function.update (x + t • Pi.single j 1) i c =
        Function.update x i c + t • Pi.single j 1 := fun c t ↦ by
    ext k
    by_cases hki : k = i
    · subst hki; simp [Pi.single_eq_of_ne hij]
    · simp [hki]
  have hline : (fun t : ℝ ↦ g (x + t • Pi.single j 1)) =
      fun t : ℝ ↦ multilinearExtension f (Function.update x i 1 + t • Pi.single j 1) -
        multilinearExtension f (Function.update x i 0 + t • Pi.single j 1) := by
    ext t
    simp only [g, fderiv_multilinearExtension_single, hcomm]
  have hd1 := hasDerivAt_line_fderiv (v := Pi.single j 1)
    (differentiable_fderiv_multilinearExtension_single f i x)
  change HasDerivAt (fun t : ℝ ↦ g (x + t • Pi.single j 1)) _ 0 at hd1
  rw [hline] at hd1
  have hd2 := (hasDerivAt_line_fderiv (v := Pi.single j 1)
      (differentiable_multilinearExtension f (Function.update x i 1))).sub
    (hasDerivAt_line_fderiv (v := Pi.single j 1)
      (differentiable_multilinearExtension f (Function.update x i 0)))
  rw [fderiv_multilinearExtension_single, fderiv_multilinearExtension_single] at hd2
  linarith [hd1.unique hd2]

private lemma sum_filter_notMem_split [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    (Ψ : Finset ι → ℝ) :
    (∑ T ∈ (Finset.univ : Finset (Finset ι)).filter (j ∉ ·), Ψ T) =
      ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S ↦ i ∉ S ∧ j ∉ S),
        (Ψ (insert i S) + Ψ S) := by
  let Uj := (Finset.univ : Finset (Finset ι)).filter (j ∉ ·)
  change (∑ T ∈ Uj, Ψ T) = _
  rw [← Finset.sum_filter_add_sum_filter_not Uj (i ∈ ·)]
  have hnot : Uj.filter (fun S ↦ i ∉ S) =
      (Finset.univ : Finset (Finset ι)).filter (fun S ↦ i ∉ S ∧ j ∉ S) := by
    ext S; simp [Uj, and_comm]
  rw [hnot, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_nbij' (fun T ↦ T.erase i) (fun S ↦ insert i S) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Uj, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    exact ⟨Finset.notMem_erase i T, fun hj ↦ hT.1 (Finset.mem_of_mem_erase hj)⟩
  · intro S hS
    simp only [Uj, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact ⟨by simp [hij.symm, hS.2], Finset.mem_insert_self i S⟩
  · intro T hT
    simp only [Uj, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    exact Finset.insert_erase hT.2
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact Finset.erase_insert hS.1
  · intro T hT
    simp only [Uj, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    rw [Finset.insert_erase hT.2]

/-- **Subset-sum expansion of off-diagonal second partial derivatives**: for `i ≠ j`,
$\partial_j \partial_i F(x)$ expands over all subsets `S` avoiding both `i` and `j` with
coefficients `f (insert j (insert i S)) + f S - f (insert i S) - f (insert j S)`. -/
theorem fderiv_fderiv_multilinearExtension_single_of_ne_eq_sum [DecidableEq ι] (f : Finset ι → ℝ)
    (x : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    fderiv ℝ (fun z ↦ fderiv ℝ (multilinearExtension f) z (Pi.single i 1)) x (Pi.single j 1) =
      ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S ↦ i ∉ S ∧ j ∉ S),
        (f (insert j (insert i S)) + f S - f (insert i S) - f (insert j S)) *
          (∏ a ∈ S, x a) * (∏ b ∈ (insert j (insert i S))ᶜ, (1 - x b)) := by
  have hrew :
      multilinearExtension f (Function.update (Function.update x i 1) j 1) -
        multilinearExtension f (Function.update (Function.update x i 1) j 0) -
        multilinearExtension f (Function.update (Function.update x i 0) j 1) +
        multilinearExtension f (Function.update (Function.update x i 0) j 0) =
      fderiv ℝ (multilinearExtension f) (Function.update x i 1) (Pi.single j 1) -
        fderiv ℝ (multilinearExtension f) (Function.update x i 0) (Pi.single j 1) := by
    rw [fderiv_multilinearExtension_single, fderiv_multilinearExtension_single]; ring
  rw [fderiv_fderiv_multilinearExtension_single_of_ne f x hij, hrew,
    fderiv_multilinearExtension_single_eq_sum, fderiv_multilinearExtension_single_eq_sum,
    sum_filter_notMem_split hij, sum_filter_notMem_split hij, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  obtain ⟨hiS, _⟩ := hS
  have h1_ins : (∏ a ∈ insert i S, Function.update x i 1 a) = ∏ a ∈ S, x a := by
    rw [Finset.prod_insert hiS, Function.update_self, one_mul]
    refine Finset.prod_congr rfl fun a ha ↦ ?_
    have hai : a ≠ i := by rintro rfl; exact hiS ha
    rw [Function.update_of_ne hai]
  have h1_compl : (∏ b ∈ (insert j (insert i S))ᶜ, (1 - Function.update x i 1 b)) =
      ∏ b ∈ (insert j (insert i S))ᶜ, (1 - x b) :=
    Finset.prod_congr rfl fun b hb ↦ by
      have hbi : b ≠ i := by rintro rfl; exact Finset.mem_compl.mp hb (by simp)
      rw [Function.update_of_ne hbi]
  have h1_S : (∏ b ∈ (insert j S)ᶜ, (1 - Function.update x i 1 b)) = 0 :=
    Finset.prod_eq_zero (i := i) (by simp [hij, hiS]) (by simp)
  have h0_ins : (∏ a ∈ insert i S, Function.update x i 0 a) = 0 := by
    rw [Finset.prod_insert hiS, Function.update_self, zero_mul]
  have h0_S : (∏ a ∈ S, Function.update x i 0 a) = ∏ a ∈ S, x a := by
    refine Finset.prod_congr rfl fun a ha ↦ ?_
    have hai : a ≠ i := by rintro rfl; exact hiS ha
    rw [Function.update_of_ne hai]
  have h0_compl : (∏ b ∈ (insert j S)ᶜ, (1 - Function.update x i 0 b)) =
      ∏ b ∈ (insert j (insert i S))ᶜ, (1 - x b) := by
    have hcompl : (insert j S)ᶜ = insert i (insert j (insert i S))ᶜ := by
      ext b
      by_cases hbi : b = i
      · subst hbi; simp [hij, hiS]
      · simp [hbi]
    have hi_not : i ∉ (insert j (insert i S))ᶜ := by simp
    rw [hcompl, Finset.prod_insert hi_not, Function.update_self, sub_zero, one_mul]
    exact Finset.prod_congr rfl fun b hb ↦ by
      have hbi : b ≠ i := by rintro rfl; exact Finset.mem_compl.mp hb (by simp)
      rw [Function.update_of_ne hbi]
  rw [h1_ins, h1_compl, h1_S, h0_ins, h0_S, h0_compl]
  ring

/-- **Equivalence of continuous DR-submodularity and set submodularity**: the multilinear
extension `multilinearExtension f` is continuous DR-submodular on the unit hypercube `Set.Icc 0 1`
if and only if the set function `f : Finset ι → ℝ` is submodular (`TauCeti.IsSubmodular f`). -/
theorem isDRSubmodularOn_Icc_multilinearExtension_iff [DecidableEq ι] {f : Finset ι → ℝ} :
    IsDRSubmodularOn (Set.Icc (0 : ι → ℝ) 1) (multilinearExtension f) ↔
      TauCeti.IsSubmodular f := by
  constructor
  · intro hdr
    have hsub := hdr.isSubmodularOn_Icc
    rw [TauCeti.isSubmodular_def]
    intro A B
    let ind : Finset ι → (ι → ℝ) := fun S i ↦ if i ∈ S then 1 else 0
    have hind_mem : ∀ S, ind S ∈ Set.Icc (0 : ι → ℝ) 1 := fun S ↦
      ⟨fun i ↦ by dsimp only [ind]; split_ifs <;> norm_num,
       fun i ↦ by dsimp only [ind]; split_ifs <;> norm_num⟩
    have hsup : ind A ⊔ ind B = ind (A ∪ B) := by
      ext i; dsimp only [ind, Pi.sup_apply]
      by_cases hiA : i ∈ A <;> by_cases hiB : i ∈ B <;> simp [hiA, hiB]
    have hinf : ind A ⊓ ind B = ind (A ∩ B) := by
      ext i; dsimp only [ind, Pi.inf_apply]
      by_cases hiA : i ∈ A <;> by_cases hiB : i ∈ B <;> simp [hiA, hiB]
    have h := hsub.apply (hind_mem A) (hind_mem B)
    rw [hsup, hinf] at h
    simpa only [ind, multilinearExtension_indicator] using h
  · intro hf
    rw [isDRSubmodularOn_Icc_iff_secondPartial_nonpos (l := (0 : ι → ℝ)) (u := 1)
      (fun _ ↦ zero_lt_one)
      (fun x _ ↦ differentiable_multilinearExtension f x)
      (fun i x _ ↦ differentiable_fderiv_multilinearExtension_single f i x)]
    intro x hx i j
    by_cases hij : i = j
    · subst hij
      rw [fderiv_fderiv_multilinearExtension_single_self]
    · rw [fderiv_fderiv_multilinearExtension_single_of_ne_eq_sum f x hij]
      refine Finset.sum_nonpos fun S hS ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      obtain ⟨hiS, hjS⟩ := hS
      have hsub := hf.apply (insert i S) (insert j S)
      have hunion : (insert i S) ⊔ (insert j S) = insert j (insert i S) := by
        ext k; simp [or_left_comm]
      have hinter : (insert i S) ⊓ (insert j S) = S := by
        ext k
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hkS, hkj | hkS'⟩
          · exact absurd hkj hij
          · exact hkS'
          · exact hkS
          · exact hkS
        · intro hkS; exact ⟨Or.inr hkS, Or.inr hkS⟩
      rw [hunion, hinter] at hsub
      have hcoef : f (insert j (insert i S)) + f S - f (insert i S) - f (insert j S) ≤ 0 := by
        linarith
      have hp1 : 0 ≤ ∏ a ∈ S, x a := Finset.prod_nonneg fun a _ ↦ hx.1 a
      have hp2 : 0 ≤ ∏ b ∈ (insert j (insert i S))ᶜ, (1 - x b) :=
        Finset.prod_nonneg fun b _ ↦ sub_nonneg.mpr (hx.2 b)
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hcoef hp1) hp2

/-- **Lovász extension lower bound**: for any submodular set function `f : Finset ι → ℝ` and any
fractional point `x ∈ Set.Icc 0 1`, `lovaszExtension f x + f ∅ ≤ multilinearExtension f x`. -/
theorem lovaszExtension_add_empty_le_multilinearExtension [DecidableEq ι] {f : Finset ι → ℝ}
    (hf : TauCeti.IsSubmodular f) {x : ι → ℝ} (hx : x ∈ Set.Icc (0 : ι → ℝ) 1) :
    lovaszExtension f x + f ∅ ≤ multilinearExtension f x := by
  have h := hf.lovaszExtension_setMarginal_add_empty_le_sum (isProbDist_bernoulliSetDist hx)
  rw [setMarginal_bernoulliSetDist] at h
  rw [multilinearExtension_apply]
  exact h.trans_eq (Finset.sum_congr rfl fun S _ ↦ mul_comm _ _)

/-- Normalized Lovász extension lower bound: when `f` is submodular with `f ∅ = 0` and
`x ∈ Set.Icc 0 1`, `lovaszExtension f x ≤ multilinearExtension f x`. -/
theorem lovaszExtension_le_multilinearExtension_of_map_empty [DecidableEq ι] {f : Finset ι → ℝ}
    (hf : TauCeti.IsSubmodular f) (h0 : f ∅ = 0) {x : ι → ℝ} (hx : x ∈ Set.Icc (0 : ι → ℝ) 1) :
    lovaszExtension f x ≤ multilinearExtension f x := by
  simpa only [h0, add_zero] using lovaszExtension_add_empty_le_multilinearExtension hf hx

end MultilinearExtensionCalculus

/-! ### Non-monotone submodular witness on `Fin 2` -/

section Witnesses

/-- Concrete witness on `Fin 2`: the two-vertex cut function (`f ∅ = f Finset.univ = 0`,
`f {0} = f {1} = 1`) is normalized, nonnegative, submodular, and non-monotone; its multilinear
extension `x ↦ x 0 + x 1 - 2 * x 0 * x 1` is continuous DR-submodular and nonnegative on
`Set.Icc 0 1`, strictly decreases from `Pi.single 0 1` to `1`, and strictly exceeds
`lovaszExtension f + f ∅` at `(1/2, 1/2)`. -/
theorem exists_nonmonotone_submodular_multilinearExtension_fin_two :
    ∃ f : Finset (Fin 2) → ℝ,
      f ∅ = 0 ∧
      (∀ S, 0 ≤ f S) ∧
      TauCeti.IsSubmodular f ∧
      ¬ Monotone f ∧
      IsDRSubmodularOn (Set.Icc (0 : Fin 2 → ℝ) 1) (multilinearExtension f) ∧
      (∀ x ∈ Set.Icc (0 : Fin 2 → ℝ) 1, 0 ≤ multilinearExtension f x) ∧
      multilinearExtension f 1 < multilinearExtension f (Pi.single 0 1) ∧
      lovaszExtension f (fun _ ↦ (1 / 2 : ℝ)) + f ∅ <
        multilinearExtension f (fun _ ↦ (1 / 2 : ℝ)) := by
  let f : Finset (Fin 2) → ℝ := fun S ↦ if S.card = 1 then 1 else 0
  have hf0 : f ∅ = 0 := by simp [f]
  have hf_univ : f Finset.univ = 0 := by
    simp [f, show (Finset.univ : Finset (Fin 2)).card = 2 by decide]
  have hf_nonneg : ∀ S : Finset (Fin 2), 0 ≤ f S := fun S ↦ by
    dsimp only [f]; split_ifs <;> norm_num
  have hml_eq : ∀ x : Fin 2 → ℝ,
      multilinearExtension f x = x 0 * (1 - x 1) + (1 - x 0) * x 1 := fun x ↦ by
    rw [multilinearExtension_eq_sum]
    have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, Finset.univ} := by
      decide
    rw [huniv,
      Finset.sum_insert (by decide : (∅ : Finset (Fin 2)) ∉
        ({{0}, {1}, Finset.univ} : Finset (Finset (Fin 2)))),
      Finset.sum_insert (by decide : ({0} : Finset (Fin 2)) ∉
        ({{1}, Finset.univ} : Finset (Finset (Fin 2)))),
      Finset.sum_pair (by decide : ({1} : Finset (Fin 2)) ≠ Finset.univ)]
    have hc0 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
    have hc1 : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
    have hf_s0 : f {0} = 1 := by simp [f]
    have hf_s1 : f {1} = 1 := by simp [f]
    rw [hf0, hf_s0, hf_s1, hf_univ, hc0, hc1, Finset.prod_singleton, Finset.prod_singleton,
      Finset.prod_singleton, Finset.prod_singleton]
    ring
  have hdr : IsDRSubmodularOn (Set.Icc (0 : Fin 2 → ℝ) 1) (multilinearExtension f) := by
    rw [isDRSubmodularOn_iff]
    intro x _ y _ hxy i k hk _ _
    simp only [hml_eq]
    match i with
    | 0 =>
      simp only [Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero]
      nlinarith [hxy 1, hk]
    | 1 =>
      simp only [Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]
      nlinarith [hxy 0, hk]
  have hf_sub : TauCeti.IsSubmodular f :=
    isDRSubmodularOn_Icc_multilinearExtension_iff.mp hdr
  have hf_not_mono : ¬ Monotone f := by
    intro hm
    have h := hm (Finset.subset_univ ({0} : Finset (Fin 2)))
    have h1 : f {0} = 1 := by simp [f]
    linarith
  have hml_nonneg : ∀ x ∈ Set.Icc (0 : Fin 2 → ℝ) 1, 0 ≤ multilinearExtension f x :=
    forall_mem_Icc_multilinearExtension_nonneg_iff.mpr hf_nonneg
  have hlt_one : multilinearExtension f 1 < multilinearExtension f (Pi.single 0 1) := by
    rw [hml_eq, hml_eq]
    simp only [Pi.one_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    norm_num
  have hlov : lovaszExtension f (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = 0 := by
    have hconst : (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = fun e ↦ (0 : Fin 2 → ℝ) e + 1 / 2 := by
      ext e; simp
    rw [hconst, lovaszExtension_add_const, lovaszExtension_zero, hf0, hf_univ]
    norm_num
  refine ⟨f, hf0, hf_nonneg, hf_sub, hf_not_mono, hdr, hml_nonneg, hlt_one, ?_⟩
  rw [hlov, hf0, hml_eq]
  norm_num

end Witnesses

end Optimization
