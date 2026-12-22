/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BoundedDeformation.Basic
public import PaperLib.Analysis.FirstOrderElliptic.Basic

import PaperLib.Analysis.PDE.FirstOrderElliptic.KirchheimKristensen
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Ornstein's Non-Inequality and Kirchheim--Kristensen $L^1$ Factorization

This module formalizes $k$-th order homogeneous variable-coefficient linear differential operators
over $\mathbb{R}^n$, the Kirchheim--Kristensen $L^1$-estimate factorization theorem
(Ornstein 1962; Kirchheim--Kristensen 2016), base cases and sharpness counterexamples, and
the resulting Ornstein non-inequalities for constant-coefficient first-order systems and the
symmetric and trace-free symmetric gradient operators — all proved under standard Lean axioms.

The module is organized into three parts:

1. **Multi-indices and $k$-th order homogeneous operators**: defines `TauCeti.MultiIndex` (with
   `Fintype`, `DecidableEq`, `MultiIndex.zero`, `MultiIndex.single`, `MultiIndex.single_injective`,
   `MultiIndex.eq_single`, and `MultiIndex.singleEquiv`), coordinate and iterated partial
   derivatives (`TauCeti.coordDeriv`, `TauCeti.iteratedPartialDeriv`), $k$-th order operator
   evaluation (`TauCeti.kthOrderApply`), constant-coefficient first-order embedding
   (`TauCeti.constFirstOrderCoeff`), and the global $L^1$ domination and $L^\infty$ factorization
   predicates (`TauCeti.HasL1Estimate`, `TauCeti.HasLInftyFactorization`).
2. **Sufficiency, base cases, sharpness counterexample, and open-set rescaling**:
   * `TauCeti.hasL1Estimate_of_hasLInftyFactorization`: $L^\infty$ coefficient factorization with
     bound $c \ge 0$ implies the $L^1(\mathbb{R}^n)$ estimate with constant $c$ for arbitrary real
     normed spaces $V, W, X$.
   * `TauCeti.zeroOrder_hasL1Estimate_iff_exists_factor` and
     `TauCeti.zeroOrder_hasL1Estimate_iff_hasLInftyFactorization`: direct proof of the $k = 0$
     constant-coefficient case for all dimensions $n \ge 0$ and finite-dimensional $W$.
   * `TauCeti.hasLInftyFactorization_fullGrad_symmGrad_dim_one` and
     `TauCeti.hasL1Estimate_fullGrad_symmGrad_dim_one`: $n = 1$ Korn identity in $L^1$ with
     constant $c = 1$.
   * `TauCeti.zeroSumHyperplaneL1Fin3`, `TauCeti.hasL1Estimate_zeroSumHyperplaneL1Fin3`, and
     `TauCeti.not_hasLInftyFactorization_zeroSumHyperplaneL1Fin3`: Grünbaum-type
     projection-constant counterexample on the zero-sum hyperplane in $\ell_1^3$, proving that
     `HasL1Estimate` with $c = 1$ does *not* imply `HasLInftyFactorization` with the same constant
     $c = 1$ (every linear projection onto $V$ has norm at least $4/3$).
   * `TauCeti.hasL1Estimate_constFirstOrderCoeff_of_open_le`: translation-dilation rescaling from
     any nonempty open subset $\Omega \subseteq \mathbb{R}^n$ to $\mathbb{R}^n$ for
     constant-coefficient first-order symbols.
3. **Kirchheim--Kristensen theorem and Ornstein non-inequality corollaries**: proves
   `TauCeti.kirchheim_kristensen_l1_estimate_iff_factorization` (via
   `PaperLib.kirchheim_kristensen_l1_factorization`) and derives
   `TauCeti.constFirstOrder_hasL1Estimate_iff_exists_factor`,
   `TauCeti.constFirstOrder_open_l1Estimate_iff_exists_factor`,
   `TauCeti.constFirstOrder_open_setIntegral_le_iff_exists_factor`,
   `TauCeti.ornstein_non_inequality_symmGrad`,
   `TauCeti.ornstein_non_inequality_symmGrad_hsNorm`,
   `TauCeti.ornstein_non_inequality_traceFreeSymmGrad`, and
   `TauCeti.ornstein_non_inequality_traceFreeSymmGrad_hsNorm`.

## Main declarations

* `TauCeti.MultiIndex`, `TauCeti.MultiIndex.zero`, `TauCeti.MultiIndex.single`,
  `TauCeti.MultiIndex.single_injective`, `TauCeti.MultiIndex.eq_single`,
  `TauCeti.MultiIndex.singleEquiv`
* `TauCeti.coordDeriv`, `TauCeti.iteratedPartialDeriv`, `TauCeti.kthOrderApply`,
  `TauCeti.constFirstOrderCoeff`, `TauCeti.HasL1Estimate`, `TauCeti.HasLInftyFactorization`
* `TauCeti.hasL1Estimate_of_hasLInftyFactorization`,
  `TauCeti.constFirstOrder_exists_hasLInftyFactorization_iff_exists_factor`,
  `TauCeti.not_hasLInftyFactorization_fullGrad_symmGrad`,
  `TauCeti.not_hasLInftyFactorization_fullGrad_traceFreeSymmGrad`,
  `TauCeti.zeroOrder_hasL1Estimate_iff_exists_factor`,
  `TauCeti.zeroOrder_hasL1Estimate_iff_hasLInftyFactorization`,
  `TauCeti.hasLInftyFactorization_fullGrad_symmGrad_dim_one`,
  `TauCeti.hasL1Estimate_fullGrad_symmGrad_dim_one`,
  `TauCeti.zeroSumHyperplaneL1Fin3`,
  `TauCeti.hasL1Estimate_zeroSumHyperplaneL1Fin3`,
  `TauCeti.not_hasLInftyFactorization_zeroSumHyperplaneL1Fin3_of_lt`,
  `TauCeti.not_hasLInftyFactorization_zeroSumHyperplaneL1Fin3`,
  `TauCeti.hasL1Estimate_constFirstOrderCoeff_of_open_le`
* `TauCeti.kirchheim_kristensen_l1_estimate_iff_factorization`
* `TauCeti.constFirstOrder_hasL1Estimate_iff_exists_factor`,
  `TauCeti.constFirstOrder_open_l1Estimate_iff_exists_factor`,
  `TauCeti.constFirstOrder_open_setIntegral_le_iff_exists_factor`,
  `TauCeti.ornstein_non_inequality_symmGrad`,
  `TauCeti.ornstein_non_inequality_symmGrad_hsNorm`,
  `TauCeti.ornstein_non_inequality_traceFreeSymmGrad`,
  `TauCeti.ornstein_non_inequality_traceFreeSymmGrad_hsNorm`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Real Topology

namespace TauCeti

/-! ### Section 1: Multi-Indices of Fixed Total Order -/

section MultiIndexTheory

/-- Multi-indices `α ∈ ℕⁿ` of total order `|α| = ∑ i, α i = k`. -/
abbrev MultiIndex (n k : ℕ) : Type := {α : Fin n → ℕ // ∑ i, α i = k}

/-- Decidable equality on `MultiIndex n k`. -/
instance instDecidableEqMultiIndex (n k : ℕ) : DecidableEq (MultiIndex n k) :=
  inferInstance

/-- The type of `n`-variable multi-indices of fixed total order `k` is finite. -/
instance instFintypeMultiIndex (n k : ℕ) : Fintype (MultiIndex n k) := by
  have hfin : Finite (MultiIndex n k) :=
    Finite.of_injective
      (f := fun α : MultiIndex n k ↦ fun i : Fin n ↦
        (⟨α.val i, Nat.lt_succ_of_le (by
          have hle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (α.val j)) (Finset.mem_univ i)
          omega)⟩ : Fin (k + 1)))
      fun α β h ↦ by ext i; exact congrArg Fin.val (congrFun h i)
  exact Fintype.ofFinite (MultiIndex n k)

namespace MultiIndex

/-- The unique multi-index of total order `0` in `n` variables. -/
def zero {n : ℕ} : MultiIndex n 0 :=
  ⟨0, by simp⟩

theorem zero_def {n : ℕ} : (zero (n := n)).val = 0 := by rfl

@[simp, grind =]
theorem zero_apply {n : ℕ} (i : Fin n) : (zero (n := n)).val i = 0 := by rfl

/-- Every multi-index of total order `0` equals `MultiIndex.zero`. -/
theorem eq_zero {n : ℕ} (α : MultiIndex n 0) : α = zero := by
  ext i
  exact (Finset.sum_eq_zero_iff.mp α.property) i (Finset.mem_univ i)

/-- `MultiIndex n 0` has `MultiIndex.zero` as its unique inhabitant. -/
instance instUniqueZero (n : ℕ) : Unique (MultiIndex n 0) where
  default := zero
  uniq := eq_zero

/-- The unit multi-index `eᵢ` of total order `1` supported in coordinate `i : Fin n`. -/
def single {n : ℕ} (i : Fin n) : MultiIndex n 1 :=
  ⟨fun j ↦ if j = i then 1 else 0, by simp⟩

theorem single_def {n : ℕ} (i : Fin n) :
    (single i).val = fun j ↦ if j = i then 1 else 0 := by rfl

@[simp, grind =]
theorem single_apply {n : ℕ} (i j : Fin n) :
    (single i).val j = if j = i then 1 else 0 := by rfl

/-- `MultiIndex.single` is injective on `Fin n`. -/
theorem single_injective {n : ℕ} : Function.Injective (single (n := n)) := by
  intro i j hij
  have h := congrFun (congrArg Subtype.val hij) i
  simp only [single_apply, ↓reduceIte] at h
  split_ifs at h with hij'
  exact hij'

private theorem exists_coord_eq_one {n : ℕ} (α : MultiIndex n 1) :
    ∃ i : Fin n, α.val i = 1 := by
  by_contra h; push Not at h
  have h0 : ∀ i : Fin n, α.val i = 0 := fun i ↦ by
    have hle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (α.val j)) (Finset.mem_univ i)
    have hne := h i; omega
  have hsum : ∑ i : Fin n, α.val i = 0 := Finset.sum_eq_zero fun i _ ↦ h0 i
  omega

/-- Every multi-index `α : MultiIndex n 1` of total order `1` equals `MultiIndex.single i` for a
unique coordinate `i : Fin n`. -/
theorem eq_single {n : ℕ} (α : MultiIndex n 1) : ∃! i : Fin n, α = single i := by
  obtain ⟨i, hi⟩ := exists_coord_eq_one α
  have hα : α = single i := by
    ext j; simp only [single_apply]
    by_cases hji : j = i
    · subst hji; simp [hi]
    · simp only [hji, ↓reduceIte]
      have hsum := Finset.add_sum_erase Finset.univ α.val (Finset.mem_univ i)
      rw [α.property, hi] at hsum
      have hrest : ∑ l ∈ Finset.univ.erase i, α.val l = 0 := by omega
      exact (Finset.sum_eq_zero_iff.mp hrest) j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
  exact ⟨i, hα, fun j hj ↦ single_injective (hj.symm.trans hα)⟩

/-- Canonical bijection between coordinates `Fin n` and first-order multi-indices `MultiIndex n 1`.
-/
def singleEquiv (n : ℕ) : Fin n ≃ MultiIndex n 1 where
  toFun := single
  invFun α := (eq_single α).choose
  left_inv i := single_injective ((eq_single (single i)).choose_spec.1).symm
  right_inv α := ((eq_single α).choose_spec.1).symm

@[simp, grind =]
theorem singleEquiv_apply {n : ℕ} (i : Fin n) :
    singleEquiv n i = single i := by rfl

@[simp, grind =]
theorem singleEquiv_symm_single {n : ℕ} (i : Fin n) :
    (singleEquiv n).symm (single i) = i :=
  (singleEquiv n).left_inv i

end MultiIndex

end MultiIndexTheory

/-! ### Section 2: $k$-th Order Homogeneous Operators, $L^1$ Estimates, and Factorization -/

section HigherOrderOperators

variable {n k : ℕ} {V W X : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- First-order coordinate partial derivative in the `i`-th standard Euclidean basis direction. -/
def coordDeriv (i : Fin n) (φ : EuclideanSpace ℝ (Fin n) → V)
    (x : EuclideanSpace ℝ (Fin n)) : V :=
  fderiv ℝ φ x (EuclideanSpace.single i 1)

theorem coordDeriv_def (i : Fin n) (φ : EuclideanSpace ℝ (Fin n) → V)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordDeriv i φ x = fderiv ℝ φ x (EuclideanSpace.single i 1) := by rfl

@[simp, grind =]
theorem coordDeriv_zero (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordDeriv i (0 : EuclideanSpace ℝ (Fin n) → V) x = 0 := by simp [coordDeriv]

@[simp]
theorem coordDeriv_const (i : Fin n) (v : V) (x : EuclideanSpace ℝ (Fin n)) :
    coordDeriv i (fun _ ↦ v) x = 0 := by simp [coordDeriv]

/-- On differentiable functions, `coordDeriv i φ x` agrees with the directional line derivative
along the `i`-th standard basis vector. -/
theorem coordDeriv_eq_lineDeriv {φ : EuclideanSpace ℝ (Fin n) → V}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : DifferentiableAt ℝ φ x) (i : Fin n) :
    coordDeriv i φ x = lineDeriv ℝ φ x (EuclideanSpace.single i 1) :=
  (hφ.lineDeriv_eq_fderiv (v := EuclideanSpace.single i 1)).symm

/-- `coordDeriv i` preserves `C^∞` smoothness. -/
theorem contDiff_coordDeriv {φ : EuclideanSpace ℝ (Fin n) → V} (hφ : ContDiff ℝ ∞ φ) (i : Fin n) :
    ContDiff ℝ ∞ (coordDeriv i φ) :=
  (ContinuousLinearMap.apply ℝ V (EuclideanSpace.single i 1)).contDiff.comp
    (hφ.fderiv_right (by simp))

/-- Iterated partial derivative `∂^α φ` for a multi-index `α : Fin n → ℕ`, obtained by applying
`(coordDeriv i)^[α i]` across coordinates `i = 0, …, n - 1`. -/
def iteratedPartialDeriv (α : Fin n → ℕ) (φ : EuclideanSpace ℝ (Fin n) → V) :
    EuclideanSpace ℝ (Fin n) → V :=
  (List.finRange n).foldr (fun i f ↦ (coordDeriv i)^[α i] f) φ

theorem iteratedPartialDeriv_def (α : Fin n → ℕ) (φ : EuclideanSpace ℝ (Fin n) → V) :
    iteratedPartialDeriv α φ = (List.finRange n).foldr (fun i f ↦ (coordDeriv i)^[α i] f) φ := by
  rfl

private theorem foldr_iter_coordDeriv_zero_index (l : List (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → V) :
    l.foldr (fun i f ↦ (coordDeriv i)^[(0 : Fin n → ℕ) i] f) φ = φ := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.foldr_cons, ih]; rfl

@[simp, grind =]
theorem iteratedPartialDeriv_zero_index (φ : EuclideanSpace ℝ (Fin n) → V) :
    iteratedPartialDeriv (0 : Fin n → ℕ) φ = φ :=
  foldr_iter_coordDeriv_zero_index (List.finRange n) φ

private theorem foldr_iter_coordDeriv_zero_fun (α : Fin n → ℕ) (l : List (Fin n)) :
    l.foldr (fun i f ↦ (coordDeriv i)^[α i] f) (0 : EuclideanSpace ℝ (Fin n) → V) = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.foldr_cons, ih]
    induction (α a) with
    | zero => rfl
    | succ m hm => rw [Function.iterate_succ_apply', hm]; ext x; exact coordDeriv_zero a x

@[simp, grind =]
theorem iteratedPartialDeriv_zero_fun (α : Fin n → ℕ) :
    iteratedPartialDeriv α (0 : EuclideanSpace ℝ (Fin n) → V) = 0 :=
  foldr_iter_coordDeriv_zero_fun α (List.finRange n)

private theorem foldr_iter_coordDeriv_contDiff (α : Fin n → ℕ) (l : List (Fin n))
    {φ : EuclideanSpace ℝ (Fin n) → V} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (l.foldr (fun i f ↦ (coordDeriv i)^[α i] f) φ) := by
  induction l with
  | nil => exact hφ
  | cons a t ih =>
    rw [List.foldr_cons]
    generalize t.foldr (fun i f ↦ (coordDeriv i)^[α i] f) φ = g at ih ⊢
    induction (α a) with
    | zero => exact ih
    | succ m hm => rw [Function.iterate_succ_apply']; exact contDiff_coordDeriv hm a

/-- Iterated partial derivatives preserve `C^∞` smoothness. -/
theorem contDiff_iteratedPartialDeriv (α : Fin n → ℕ)
    {φ : EuclideanSpace ℝ (Fin n) → V} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (iteratedPartialDeriv α φ) :=
  foldr_iter_coordDeriv_contDiff α (List.finRange n) hφ

private theorem foldr_single_notMem (i : Fin n) (l : List (Fin n)) (hl : i ∉ l)
    (φ : EuclideanSpace ℝ (Fin n) → V) :
    l.foldr (fun j f ↦ (coordDeriv j)^[(MultiIndex.single i).val j] f) φ = φ := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha : a ≠ i := fun h ↦ hl (by simp [h])
    have ht : i ∉ t := fun h ↦ hl (by simp [h])
    rw [List.foldr_cons, ih ht]
    simp [MultiIndex.single_apply, ha]

private theorem foldr_single_mem (i : Fin n) (l : List (Fin n))
    (hnd : l.Nodup) (hl : i ∈ l) (φ : EuclideanSpace ℝ (Fin n) → V) :
    l.foldr (fun j f ↦ (coordDeriv j)^[(MultiIndex.single i).val j] f) φ = coordDeriv i φ := by
  induction l with
  | nil => cases hl
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hl with rfl | hmem
    · rw [List.foldr_cons, foldr_single_notMem i t hnd.1 φ]
      simp [MultiIndex.single_apply]
    · have hai : a ≠ i := fun h ↦ hnd.1 (h ▸ hmem)
      rw [List.foldr_cons, ih hnd.2 hmem]
      simp [MultiIndex.single_apply, hai]

@[simp, grind =]
theorem iteratedPartialDeriv_single (i : Fin n) (φ : EuclideanSpace ℝ (Fin n) → V)
    (x : EuclideanSpace ℝ (Fin n)) :
    iteratedPartialDeriv (MultiIndex.single i).val φ x =
      fderiv ℝ φ x (EuclideanSpace.single i 1) :=
  congrFun (foldr_single_mem i (List.finRange n) (List.nodup_finRange n)
    (List.mem_finRange i) φ) x

/-- Application of a `k`-th order homogeneous variable-coefficient linear differential operator
`A(D) φ (x) = ∑_{|α| = k} A_α(x) (∂^α φ(x))`. -/
def kthOrderApply (A : MultiIndex n k → EuclideanSpace ℝ (Fin n) → (V →L[ℝ] W))
    (φ : EuclideanSpace ℝ (Fin n) → V) (x : EuclideanSpace ℝ (Fin n)) : W :=
  ∑ α : MultiIndex n k, A α x (iteratedPartialDeriv α.val φ x)

theorem kthOrderApply_def (A : MultiIndex n k → EuclideanSpace ℝ (Fin n) → (V →L[ℝ] W))
    (φ : EuclideanSpace ℝ (Fin n) → V) (x : EuclideanSpace ℝ (Fin n)) :
    kthOrderApply A φ x = ∑ α : MultiIndex n k, A α x (iteratedPartialDeriv α.val φ x) := by rfl

@[simp, grind =]
theorem kthOrderApply_zero (A : MultiIndex n k → EuclideanSpace ℝ (Fin n) → (V →L[ℝ] W))
    (x : EuclideanSpace ℝ (Fin n)) :
    kthOrderApply A (0 : EuclideanSpace ℝ (Fin n) → V) x = 0 := by simp [kthOrderApply]

@[simp, grind =]
theorem kthOrderApply_zero_order (A : MultiIndex n 0 → EuclideanSpace ℝ (Fin n) → (V →L[ℝ] W))
    (φ : EuclideanSpace ℝ (Fin n) → V) (x : EuclideanSpace ℝ (Fin n)) :
    kthOrderApply A φ x = A MultiIndex.zero x (φ x) := by
  rw [kthOrderApply_def, Finset.sum_eq_single MultiIndex.zero]
  · simp [MultiIndex.zero_def]
  · intro α _ hne; exact absurd (MultiIndex.eq_zero α) hne
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- `kthOrderApply A φ` is a.e. strongly measurable whenever each coefficient `A α` is locally
integrable and `φ` is smooth. -/
theorem aestronglyMeasurable_kthOrderApply
    {A : MultiIndex n k → EuclideanSpace ℝ (Fin n) → (V →L[ℝ] W)}
    (hA : ∀ α, LocallyIntegrable (A α) volume)
    {φ : EuclideanSpace ℝ (Fin n) → V} (hφ : ContDiff ℝ ∞ φ) :
    AEStronglyMeasurable (kthOrderApply A φ) volume := by
  change AEStronglyMeasurable (fun x ↦ ∑ α : MultiIndex n k, A α x (iteratedPartialDeriv α.val φ x))
    volume
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun α _ ↦ ?_
  exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
    ((hA α).aestronglyMeasurable.prodMk
      (contDiff_iteratedPartialDeriv α.val hφ).continuous.aestronglyMeasurable)

/-- Constant-coefficient first-order family `MultiIndex n 1 → ℝⁿ → (V →L[ℝ] W)` associated to a
first-order homogeneous symbol `𝔸 : EuclideanSpace ℝ (Fin n) →L[ℝ] (V →L[ℝ] W)`. -/
def constFirstOrderCoeff (𝔸 : EuclideanSpace ℝ (Fin n) →L[ℝ] (V →L[ℝ] W)) :
    MultiIndex n 1 → EuclideanSpace ℝ (Fin n) → (V →L[ℝ] W) :=
  fun α _ ↦ 𝔸 (EuclideanSpace.single ((MultiIndex.singleEquiv n).symm α) 1)

theorem constFirstOrderCoeff_def (𝔸 : EuclideanSpace ℝ (Fin n) →L[ℝ] (V →L[ℝ] W))
    (α : MultiIndex n 1) (x : EuclideanSpace ℝ (Fin n)) :
    constFirstOrderCoeff 𝔸 α x =
      𝔸 (EuclideanSpace.single ((MultiIndex.singleEquiv n).symm α) 1) := by rfl

@[simp, grind =]
theorem constFirstOrderCoeff_single (𝔸 : EuclideanSpace ℝ (Fin n) →L[ℝ] (V →L[ℝ] W))
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    constFirstOrderCoeff 𝔸 (MultiIndex.single i) x = 𝔸 (EuclideanSpace.single i 1) := by
  simp [constFirstOrderCoeff]

/-- Constant first-order coefficients are locally integrable with respect to Lebesgue measure. -/
theorem locallyIntegrable_constFirstOrderCoeff (𝔸 : EuclideanSpace ℝ (Fin n) →L[ℝ] (V →L[ℝ] W))
    (α : MultiIndex n 1) : LocallyIntegrable (constFirstOrderCoeff 𝔸 α) volume :=
  locallyIntegrable_const _

/-- Evaluating `kthOrderApply` on `constFirstOrderCoeff 𝔸` recovers `firstOrderApply 𝔸`. -/
theorem kthOrderApply_constFirstOrderCoeff (𝔸 : EuclideanSpace ℝ (Fin n) →L[ℝ] (V →L[ℝ] W))
    (φ : EuclideanSpace ℝ (Fin n) → V) (x : EuclideanSpace ℝ (Fin n)) :
    kthOrderApply (constFirstOrderCoeff 𝔸) φ x = firstOrderApply 𝔸 φ x := by
  rw [kthOrderApply_def, firstOrderApply_eq_sum (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Fintype.sum_equiv (MultiIndex.singleEquiv n).symm _ _ fun α ↦ ?_
  have hα : MultiIndex.single ((MultiIndex.singleEquiv n).symm α) = α :=
    (MultiIndex.singleEquiv n).apply_symm_apply α
  rw [constFirstOrderCoeff_def, EuclideanSpace.basisFun_apply]
  congr 1; conv_lhs => rw [← hα]
  exact iteratedPartialDeriv_single ((MultiIndex.singleEquiv n).symm α) φ x

/-- Uniform global $L^1$ domination estimate `‖A₂(D) φ‖_{L¹(ℝⁿ)} ≤ c ‖A₁(D) φ‖_{L¹(ℝⁿ)}` with
constant `c ≥ 0` for all smooth compactly supported test fields
`φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), V)`. -/
def HasL1Estimate
    (A₁ : MultiIndex n k → EuclideanSpace ℝ (Fin n) → (V →L[ℝ] W))
    (A₂ : MultiIndex n k → EuclideanSpace ℝ (Fin n) → (V →L[ℝ] X)) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), V),
    eLpNorm (kthOrderApply A₂ φ) 1 volume ≤
      ENNReal.ofReal c * eLpNorm (kthOrderApply A₁ φ) 1 volume

theorem hasL1Estimate_def (A₁ : MultiIndex n k → EuclideanSpace ℝ (Fin n) → (V →L[ℝ] W))
    (A₂ : MultiIndex n k → EuclideanSpace ℝ (Fin n) → (V →L[ℝ] X)) (c : ℝ) :
    HasL1Estimate A₁ A₂ c =
      (0 ≤ c ∧ ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), V),
        eLpNorm (kthOrderApply A₂ φ) 1 volume ≤
          ENNReal.ofReal c * eLpNorm (kthOrderApply A₁ φ) 1 volume) := by rfl

@[simp, grind =]
theorem hasL1Estimate_iff (A₁ : MultiIndex n k → EuclideanSpace ℝ (Fin n) → (V →L[ℝ] W))
    (A₂ : MultiIndex n k → EuclideanSpace ℝ (Fin n) → (V →L[ℝ] X)) (c : ℝ) :
    HasL1Estimate A₁ A₂ c ↔
      0 ≤ c ∧ ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), V),
        eLpNorm (kthOrderApply A₂ φ) 1 volume ≤
          ENNReal.ofReal c * eLpNorm (kthOrderApply A₁ φ) 1 volume := by rfl

/-- Unbundled characterization of `HasL1Estimate` over smooth compactly supported maps
`φ : EuclideanSpace ℝ (Fin n) → V`. -/
theorem hasL1Estimate_iff_contDiff_hasCompactSupport
    (A₁ : MultiIndex n k → EuclideanSpace ℝ (Fin n) → (V →L[ℝ] W))
    (A₂ : MultiIndex n k → EuclideanSpace ℝ (Fin n) → (V →L[ℝ] X)) (c : ℝ) :
    HasL1Estimate A₁ A₂ c ↔
      0 ≤ c ∧ ∀ φ : EuclideanSpace ℝ (Fin n) → V, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        eLpNorm (kthOrderApply A₂ φ) 1 volume ≤
          ENNReal.ofReal c * eLpNorm (kthOrderApply A₁ φ) 1 volume := by
  refine ⟨fun ⟨hc, h⟩ ↦ ⟨hc, fun φ hφ hsupp ↦ h ⟨φ, hφ, hsupp, subset_univ _⟩⟩,
    fun ⟨hc, h⟩ ↦ ⟨hc, fun φ ↦ h φ φ.contDiff φ.hasCompactSupport⟩⟩

/-- Pointwise a.e. $L^\infty$ coefficient factorization `A₂(α, x) = C(x) ∘ A₁(α, x)` with `0 ≤ c`
and an a.e. strongly measurable operator field `C : ℝⁿ → (W →L[ℝ] X)` satisfying `‖C x‖ ≤ c` a.e.
-/
def HasLInftyFactorization
    (A₁ : MultiIndex n k → EuclideanSpace ℝ (Fin n) → (V →L[ℝ] W))
    (A₂ : MultiIndex n k → EuclideanSpace ℝ (Fin n) → (V →L[ℝ] X)) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∃ C : EuclideanSpace ℝ (Fin n) → (W →L[ℝ] X),
    AEStronglyMeasurable C volume ∧ (∀ᵐ x ∂volume, ‖C x‖ ≤ c) ∧
    ∀ α : MultiIndex n k, ∀ᵐ x ∂volume, A₂ α x = (C x).comp (A₁ α x)

theorem hasLInftyFactorization_def
    (A₁ : MultiIndex n k → EuclideanSpace ℝ (Fin n) → (V →L[ℝ] W))
    (A₂ : MultiIndex n k → EuclideanSpace ℝ (Fin n) → (V →L[ℝ] X)) (c : ℝ) :
    HasLInftyFactorization A₁ A₂ c =
      (0 ≤ c ∧ ∃ C : EuclideanSpace ℝ (Fin n) → (W →L[ℝ] X),
        AEStronglyMeasurable C volume ∧ (∀ᵐ x ∂volume, ‖C x‖ ≤ c) ∧
        ∀ α : MultiIndex n k, ∀ᵐ x ∂volume, A₂ α x = (C x).comp (A₁ α x)) := by rfl

@[simp, grind =]
theorem hasLInftyFactorization_iff
    (A₁ : MultiIndex n k → EuclideanSpace ℝ (Fin n) → (V →L[ℝ] W))
    (A₂ : MultiIndex n k → EuclideanSpace ℝ (Fin n) → (V →L[ℝ] X)) (c : ℝ) :
    HasLInftyFactorization A₁ A₂ c ↔
      0 ≤ c ∧ ∃ C : EuclideanSpace ℝ (Fin n) → (W →L[ℝ] X),
        AEStronglyMeasurable C volume ∧ (∀ᵐ x ∂volume, ‖C x‖ ≤ c) ∧
        ∀ α : MultiIndex n k, ∀ᵐ x ∂volume, A₂ α x = (C x).comp (A₁ α x) := by rfl

/-- **Factorization sufficiency for $L^1$ domination estimates**: for arbitrary real normed spaces
`V, W, X`, an a.e. $L^\infty$ coefficient factorization with norm bound `c` implies the uniform
global $L^1$ domination estimate with constant `c`. -/
theorem hasL1Estimate_of_hasLInftyFactorization
    {A₁ : MultiIndex n k → EuclideanSpace ℝ (Fin n) → (V →L[ℝ] W)}
    {A₂ : MultiIndex n k → EuclideanSpace ℝ (Fin n) → (V →L[ℝ] X)}
    (hA₂ : ∀ α, LocallyIntegrable (A₂ α) volume)
    {c : ℝ} (hfac : HasLInftyFactorization A₁ A₂ c) :
    HasL1Estimate A₁ A₂ c := by
  obtain ⟨hc0, C, _, hC_bd, hC_fac⟩ := hfac
  refine ⟨hc0, fun φ ↦ ?_⟩
  exact eLpNorm_one_le_of_ae_factor volume A₁ A₂
    (fun α x ↦ iteratedPartialDeriv α.val φ x) C c
    (aestronglyMeasurable_kthOrderApply hA₂ φ.contDiff) hC_bd hC_fac

/-- For first-order constant-coefficient symbols between arbitrary real normed spaces `V, W, X`,
existence of an a.e. $L^\infty$ coefficient factorization is equivalent to existence of a constant
continuous linear operator `C : W →L[ℝ] X` factoring `𝔸₂ ξ = C ∘ 𝔸₁ ξ` for every `ξ ∈ ℝⁿ`. -/
theorem constFirstOrder_exists_hasLInftyFactorization_iff_exists_factor
    (𝔸₁ : EuclideanSpace ℝ (Fin n) →L[ℝ] (V →L[ℝ] W))
    (𝔸₂ : EuclideanSpace ℝ (Fin n) →L[ℝ] (V →L[ℝ] X)) :
    (∃ c : ℝ, HasLInftyFactorization (constFirstOrderCoeff 𝔸₁) (constFirstOrderCoeff 𝔸₂) c) ↔
      ∃ C : W →L[ℝ] X, ∀ ξ : EuclideanSpace ℝ (Fin n), 𝔸₂ ξ = C.comp (𝔸₁ ξ) := by
  constructor
  · rintro ⟨c, _, C, _, _, hC_fac⟩
    have hall : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
        ∀ i : Fin n, 𝔸₂ (EuclideanSpace.single i 1) =
          (C x).comp (𝔸₁ (EuclideanSpace.single i 1)) := by
      rw [ae_all_iff]; intro i
      filter_upwards [hC_fac (MultiIndex.single i)] with x hx
      simpa [constFirstOrderCoeff_single] using hx
    obtain ⟨x₀, hx₀⟩ := hall.exists
    refine ⟨C x₀, fun ξ ↦ ?_⟩
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    ext v
    conv_lhs => rw [← b.sum_repr' ξ]
    conv_rhs => rw [← b.sum_repr' ξ]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, ContinuousLinearMap.comp_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.basisFun_apply, hx₀ i, ContinuousLinearMap.comp_apply]
  · rintro ⟨C₀, hC₀⟩
    refine ⟨‖C₀‖, norm_nonneg C₀, fun _ ↦ C₀, aestronglyMeasurable_const,
      .of_forall fun _ ↦ le_rfl, fun α ↦ .of_forall fun x ↦ ?_⟩
    rw [constFirstOrderCoeff_def, constFirstOrderCoeff_def, hC₀]

end HigherOrderOperators

/-! ### Section 3: Standard Lean axioms Non-Factorization, Base Cases, Sharpness, and Open-Set
  Rescaling -/

section StandardLeanAxiomsBaseAndSharpness

/-- For `2 ≤ n` and every `c : ℝ`, the full gradient does not admit an $L^\infty$ factorization
through the symmetric gradient on `ℝⁿ`. -/
theorem not_hasLInftyFactorization_fullGrad_symmGrad {n : ℕ} (hn : 2 ≤ n) (c : ℝ) :
    ¬ HasLInftyFactorization
      (constFirstOrderCoeff (symmGradSymbol (EuclideanSpace ℝ (Fin n))))
      (constFirstOrderCoeff (fullGradSymbol (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n)))) c := fun hfac ↦
  not_exists_factor_fullGrad_through_symmGrad (EuclideanSpace ℝ (Fin n))
    (by simpa [finrank_euclideanSpace_fin] using hn)
    ((constFirstOrder_exists_hasLInftyFactorization_iff_exists_factor _ _).mp ⟨c, hfac⟩)

/-- For `1 ≤ n` and every `c : ℝ`, the full gradient does not admit an $L^\infty$ factorization
through the trace-free symmetric gradient on `ℝⁿ`. -/
theorem not_hasLInftyFactorization_fullGrad_traceFreeSymmGrad {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    ¬ HasLInftyFactorization
      (constFirstOrderCoeff (traceFreeSymmGradSymbol (EuclideanSpace ℝ (Fin n))))
      (constFirstOrderCoeff (fullGradSymbol (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n)))) c := fun hfac ↦
  not_exists_factor_fullGrad_through_traceFreeSymmGrad (EuclideanSpace ℝ (Fin n))
    (by simpa [finrank_euclideanSpace_fin] using hn)
    ((constFirstOrder_exists_hasLInftyFactorization_iff_exists_factor _ _).mp ⟨c, hfac⟩)

/-- **Base case (under standard Lean axioms) 1 (`k = 0` constant-coefficient operator
  factorization)**: for any
dimension `n : ℕ`, real normed spaces `V, W, X` with `W` finite-dimensional, and constant
continuous linear maps `B₁ : V →L[ℝ] W`, `B₂ : V →L[ℝ] X`, a global zero-order $L^1(\mathbb{R}^n)$
domination estimate holds for some constant `c` if and only if `B₂ = C.comp B₁` for some
continuous linear map `C : W →L[ℝ] X`. -/
theorem zeroOrder_hasL1Estimate_iff_exists_factor {n : ℕ} {V W X : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B₁ : V →L[ℝ] W) (B₂ : V →L[ℝ] X) :
    (∃ c : ℝ, HasL1Estimate (n := n) (k := 0) (fun _ _ ↦ B₁) (fun _ _ ↦ B₂) c) ↔
      ∃ C : W →L[ℝ] X, B₂ = C.comp B₁ := by
  constructor
  · rintro ⟨c, _, hEst⟩
    let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
      { rIn := 1, rOut := 2, rIn_pos := zero_lt_one, rIn_lt_rOut := one_lt_two }
    have hχ_cd : ContDiff ℝ ∞ (χ : EuclideanSpace ℝ (Fin n) → ℝ) := χ.contDiff
    have hI_ne_zero : (∫⁻ x : EuclideanSpace ℝ (Fin n), ‖(χ : _ → ℝ) x‖ₑ) ≠ 0 := by
      intro h0
      have hae : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖(χ : _ → ℝ) x‖ₑ) =ᵐ[volume] 0 :=
        (lintegral_eq_zero_iff hχ_cd.continuous.eNorm.measurable).mp h0
      have hopen : IsOpen {x : EuclideanSpace ℝ (Fin n) | (χ : _ → ℝ) x ≠ 0} :=
        isOpen_ne_fun hχ_cd.continuous continuous_const
      have h0mem : (0 : EuclideanSpace ℝ (Fin n)) ∈
          {x : EuclideanSpace ℝ (Fin n) | (χ : _ → ℝ) x ≠ 0} := by
        change χ 0 ≠ 0
        rw [χ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)]
        exact one_ne_zero
      have hpos : 0 < volume {x : EuclideanSpace ℝ (Fin n) | (χ : _ → ℝ) x ≠ 0} :=
        hopen.measure_pos volume ⟨0, h0mem⟩
      refine hpos.ne' (measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae))
      change ¬ ‖(χ : _ → ℝ) x‖ₑ = 0
      simpa using hx
    have hker : LinearMap.ker B₁.toLinearMap ≤ LinearMap.ker B₂.toLinearMap := by
      intro v hv
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv ⊢
      let φv : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), V) :=
        ⟨fun x ↦ χ x • v, hχ_cd.smul contDiff_const, χ.hasCompactSupport.smul_right, subset_univ _⟩
      have hle := hEst φv
      have hA₁ : kthOrderApply (n := n) (k := 0) (fun _ _ ↦ B₁) φv = 0 := by
        ext x; simp [φv, map_smul, hv]
      have hA₂ : kthOrderApply (n := n) (k := 0) (fun _ _ ↦ B₂) φv =
          fun x ↦ χ x • B₂ v := by
        ext x; simp [φv, map_smul]
      rw [hA₁, hA₂, eLpNorm_zero, mul_zero, nonpos_iff_eq_zero,
        eLpNorm_one_eq_lintegral_eNorm (f := fun x : EuclideanSpace ℝ (Fin n) ↦ χ x • B₂ v)
          (hχ_cd.continuous.smul continuous_const).aestronglyMeasurable] at hle
      have hsmul : (∫⁻ x : EuclideanSpace ℝ (Fin n), ‖χ x • B₂ v‖ₑ) =
          ENNReal.ofReal ‖B₂ v‖ * ∫⁻ x : EuclideanSpace ℝ (Fin n), ‖(χ : _ → ℝ) x‖ₑ := by
        have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
            ‖χ x • B₂ v‖ₑ = ENNReal.ofReal ‖B₂ v‖ * ‖(χ : _ → ℝ) x‖ₑ := fun x ↦ by
          rw [eNorm_smul, mul_comm, ofReal_norm]
        simp_rw [hpt]
        exact lintegral_const_mul' (ENNReal.ofReal ‖B₂ v‖) _ ENNReal.ofReal_ne_top
      rw [hsmul, mul_eq_zero] at hle
      rcases hle with hBv | hI
      · exact norm_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hBv) (norm_nonneg _))
      · exact absurd hI hI_ne_zero
    let liftQ : (V ⧸ LinearMap.ker B₁.toLinearMap) →ₗ[ℝ] X :=
      Submodule.liftQ (LinearMap.ker B₁.toLinearMap) B₂.toLinearMap hker
    let C_range : LinearMap.range B₁.toLinearMap →ₗ[ℝ] X :=
      liftQ.comp B₁.toLinearMap.quotKerEquivRange.symm.toLinearMap
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range B₁.toLinearMap)
    let C_lin : W →ₗ[ℝ] X :=
      C_range.comp (Submodule.projectionOnto (LinearMap.range B₁.toLinearMap) Q hQ)
    refine ⟨C_lin.toContinuousLinearMap, ?_⟩
    ext v
    change B₂ v = C_lin (B₁ v)
    have hproj : Submodule.projectionOnto (LinearMap.range B₁.toLinearMap) Q hQ (B₁ v) =
        B₁.toLinearMap.rangeRestrict v :=
      Submodule.projectionOnto_apply_left hQ ⟨B₁ v, v, rfl⟩
    have hquot : B₁.toLinearMap.quotKerEquivRange.symm (B₁.toLinearMap.rangeRestrict v) =
        Submodule.Quotient.mk v := by
      apply B₁.toLinearMap.quotKerEquivRange.injective
      rw [LinearEquiv.apply_symm_apply]
      rfl
    simp [C_lin, C_range, liftQ, hproj, hquot]
  · rintro ⟨C, hC⟩
    refine ⟨‖C‖, hasL1Estimate_of_hasLInftyFactorization (fun _ ↦ locallyIntegrable_const B₂)
      ⟨norm_nonneg C, fun _ ↦ C, aestronglyMeasurable_const, .of_forall fun _ ↦ le_rfl,
        fun _ ↦ .of_forall fun _ ↦ hC⟩⟩

/-- **Zero-order Kirchheim--Kristensen equivalence (`k = 0`, constant coefficients) (under standard
  Lean axioms)**:
for any `n : ℕ`, real normed spaces `V, W, X` with `W` finite-dimensional, and constant operators
`B₁ : V →L[ℝ] W`, `B₂ : V →L[ℝ] X`, existence of a global $L^1(\mathbb{R}^n)$ estimate is
equivalent to existence of an $L^\infty$ factorization. -/
theorem zeroOrder_hasL1Estimate_iff_hasLInftyFactorization {n : ℕ} {V W X : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B₁ : V →L[ℝ] W) (B₂ : V →L[ℝ] X) :
    (∃ c : ℝ, HasL1Estimate (n := n) (k := 0) (fun _ _ ↦ B₁) (fun _ _ ↦ B₂) c) ↔
      (∃ c : ℝ, HasLInftyFactorization (n := n) (k := 0) (fun _ _ ↦ B₁) (fun _ _ ↦ B₂) c) := by
  rw [zeroOrder_hasL1Estimate_iff_exists_factor]
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨‖C‖, norm_nonneg C, fun _ ↦ C, aestronglyMeasurable_const,
      .of_forall fun _ ↦ le_rfl, fun _ ↦ .of_forall fun _ ↦ hC⟩
  · rintro ⟨c, _, C, _, _, hfac⟩
    obtain ⟨x₀, hx₀⟩ := (hfac MultiIndex.zero).exists
    exact ⟨C x₀, hx₀⟩

/-- **Base case (under standard Lean axioms) 2 (`n = 1` symmetric gradient factorization)**: in
  dimension `1`, the
symmetric gradient symbol coincides with the full gradient symbol, so `HasLInftyFactorization`
holds with `C(x) = id` and constant `1`. -/
theorem hasLInftyFactorization_fullGrad_symmGrad_dim_one :
    HasLInftyFactorization
      (constFirstOrderCoeff (symmGradSymbol (EuclideanSpace ℝ (Fin 1))))
      (constFirstOrderCoeff (fullGradSymbol (EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin 1)))) 1 := by
  have hsym : symmGradSymbol (EuclideanSpace ℝ (Fin 1)) =
      fullGradSymbol (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) :=
    symmGradSymbol_eq_fullGradSymbol_of_finrank_eq_one _ (by simp)
  refine ⟨zero_le_one, fun _ ↦ ContinuousLinearMap.id ℝ _, aestronglyMeasurable_const,
    .of_forall fun _ ↦ ContinuousLinearMap.norm_id_le, fun _ ↦ .of_forall fun _ ↦ ?_⟩
  simp [constFirstOrderCoeff_def, hsym]

/-- **Base case (under standard Lean axioms) 2 (`n = 1` $L^1$ Korn inequality)**: in dimension `1`,
  the global $L^1$
domination estimate between the full gradient and the symmetric gradient holds unconditionally with
constant `1`. -/
theorem hasL1Estimate_fullGrad_symmGrad_dim_one :
    HasL1Estimate
      (constFirstOrderCoeff (symmGradSymbol (EuclideanSpace ℝ (Fin 1))))
      (constFirstOrderCoeff (fullGradSymbol (EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin 1)))) 1 :=
  hasL1Estimate_of_hasLInftyFactorization (locallyIntegrable_constFirstOrderCoeff _)
    hasLInftyFactorization_fullGrad_symmGrad_dim_one

/-- The zero-sum hyperplane `{w ∈ ℓ₁³ | w 0 + w 1 + w 2 = 0}` inside
`PiLp 1 (fun _ : Fin 3 ↦ ℝ)`. -/
def zeroSumHyperplaneL1Fin3 : Submodule ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) where
  carrier := {w | w 0 + w 1 + w 2 = 0}
  add_mem' {x y} hx hy := by
    change (x + y) 0 + (x + y) 1 + (x + y) 2 = 0
    simp only [PiLp.add_apply]; linarith [show x 0 + x 1 + x 2 = 0 from hx,
      show y 0 + y 1 + y 2 = 0 from hy]
  zero_mem' := by
    change (0 : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) 0 + (0 : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) 1 +
      (0 : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) 2 = 0
    simp
  smul_mem' r {x} hx := by
    change (r • x) 0 + (r • x) 1 + (r • x) 2 = 0
    simp only [PiLp.smul_apply, smul_eq_mul]
    have hx' : x 0 + x 1 + x 2 = 0 := hx
    calc r * x 0 + r * x 1 + r * x 2 = r * (x 0 + x 1 + x 2) := by ring
      _ = 0 := by rw [hx', mul_zero]

theorem zeroSumHyperplaneL1Fin3_def :
    (zeroSumHyperplaneL1Fin3 : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) =
      {w | w 0 + w 1 + w 2 = 0} := by rfl

@[simp, grind =]
theorem mem_zeroSumHyperplaneL1Fin3_iff {w : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} :
    w ∈ zeroSumHyperplaneL1Fin3 ↔ w 0 + w 1 + w 2 = 0 := by rfl

/-- **Projection-constant sharpness (part 1 — `HasL1Estimate` with `c = 1`) (under standard Lean
  axioms)**: for the
isometric inclusion `B₁ = zeroSumHyperplaneL1Fin3.subtypeL` into `ℓ₁³` and `B₂ = id`, the global
$L^1$ domination estimate holds with constant `c = 1`. -/
theorem hasL1Estimate_zeroSumHyperplaneL1Fin3 :
    HasL1Estimate (n := 1) (k := 0)
      (fun _ _ ↦ zeroSumHyperplaneL1Fin3.subtypeL)
      (fun _ _ ↦ ContinuousLinearMap.id ℝ zeroSumHyperplaneL1Fin3) 1 := by
  refine ⟨zero_le_one, fun φ ↦ ?_⟩
  rw [ENNReal.ofReal_one, one_mul]
  have h1 : kthOrderApply (n := 1) (k := 0)
      (fun _ _ ↦ ContinuousLinearMap.id ℝ zeroSumHyperplaneL1Fin3) φ =
      (φ : EuclideanSpace ℝ (Fin 1) → zeroSumHyperplaneL1Fin3) := by
    ext x; simp
  have h2 : kthOrderApply (n := 1) (k := 0)
      (fun _ _ ↦ zeroSumHyperplaneL1Fin3.subtypeL) φ =
      fun x ↦ (φ x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) := by
    ext x; simp
  rw [h1, h2, eLpNorm_one_eq_lintegral_eNorm φ.continuous.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm
      (f := fun x : EuclideanSpace ℝ (Fin 1) ↦ (φ x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)))
      (zeroSumHyperplaneL1Fin3.subtypeL.continuous.comp φ.continuous).aestronglyMeasurable]
  exact le_of_eq (lintegral_congr fun x ↦ by simp [← ofReal_norm, Submodule.norm_coe])

/-- **Standard Lean axioms projection-constant sharpness (part 2 — failure of
  `HasLInftyFactorization` below
`4 / 3`)**: every continuous linear retraction `C : ℓ₁³ →L[ℝ] zeroSumHyperplaneL1Fin3` has
operator norm at least `4 / 3`, so `HasLInftyFactorization` fails for every constant `c < 4 / 3`.
-/
theorem not_hasLInftyFactorization_zeroSumHyperplaneL1Fin3_of_lt {c : ℝ} (hc : c < 4 / 3) :
    ¬ HasLInftyFactorization (n := 1) (k := 0)
      (fun _ _ ↦ zeroSumHyperplaneL1Fin3.subtypeL)
      (fun _ _ ↦ ContinuousLinearMap.id ℝ zeroSumHyperplaneL1Fin3) c := by
  rintro ⟨_, C_field, _, hC_bd, hC_fac⟩
  obtain ⟨x₀, hx₀_bd, hx₀_fac⟩ := (hC_bd.and (hC_fac MultiIndex.zero)).exists
  set C : PiLp 1 (fun _ : Fin 3 ↦ ℝ) →L[ℝ] zeroSumHyperplaneL1Fin3 := C_field x₀
  let e₀ : PiLp 1 (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp 1 ![1, 0, 0]
  let e₁ : PiLp 1 (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp 1 ![0, 1, 0]
  let e₂ : PiLp 1 (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp 1 ![0, 0, 1]
  have hl1_eq (w : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) : ‖w‖ = |w 0| + |w 1| + |w 2| := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, add_assoc]
  have he₀_norm : ‖e₀‖ = 1 := by rw [hl1_eq]; simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by rw [hl1_eq]; simp [e₁]
  have he₂_norm : ‖e₂‖ = 1 := by rw [hl1_eq]; simp [e₂]
  have hCe_le (u : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (hu : ‖u‖ = 1) :
      ‖(C u : PiLp 1 (fun _ : Fin 3 ↦ ℝ))‖ ≤ c := by
    rw [Submodule.norm_coe]
    calc ‖C u‖ ≤ ‖C‖ * ‖u‖ := C.le_opNorm u
      _ = ‖C‖ := by rw [hu, mul_one]
      _ ≤ c := hx₀_bd
  have hsum_le :
      ‖(C e₀ : PiLp 1 (fun _ : Fin 3 ↦ ℝ))‖ + ‖(C e₁ : PiLp 1 (fun _ : Fin 3 ↦ ℝ))‖ +
        ‖(C e₂ : PiLp 1 (fun _ : Fin 3 ↦ ℝ))‖ ≤ 3 * c := by
    linarith [hCe_le e₀ he₀_norm, hCe_le e₁ he₁_norm, hCe_le e₂ he₂_norm]
  have hv₀_mem : e₀ - e₂ ∈ zeroSumHyperplaneL1Fin3 := by
    rw [mem_zeroSumHyperplaneL1Fin3_iff]; simp [e₀, e₂]
  have hv₁_mem : e₁ - e₂ ∈ zeroSumHyperplaneL1Fin3 := by
    rw [mem_zeroSumHyperplaneL1Fin3_iff]; simp [e₁, e₂]
  have hCe₀ : (C e₀ : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) =
      (C e₂ : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) + (e₀ - e₂) := by
    have hid := congrArg (fun L : zeroSumHyperplaneL1Fin3 →L[ℝ] zeroSumHyperplaneL1Fin3 ↦
      (L ⟨e₀ - e₂, hv₀_mem⟩ : PiLp 1 (fun _ : Fin 3 ↦ ℝ))) hx₀_fac
    simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, map_sub, Submodule.coe_sub] at hid
    ext j; have hj := congrArg (fun w : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ↦ w j) hid
    simp only [PiLp.sub_apply, PiLp.add_apply] at hj ⊢; linarith
  have hCe₁ : (C e₁ : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) =
      (C e₂ : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) + (e₁ - e₂) := by
    have hid := congrArg (fun L : zeroSumHyperplaneL1Fin3 →L[ℝ] zeroSumHyperplaneL1Fin3 ↦
      (L ⟨e₁ - e₂, hv₁_mem⟩ : PiLp 1 (fun _ : Fin 3 ↦ ℝ))) hx₀_fac
    simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, map_sub, Submodule.coe_sub] at hid
    ext j; have hj := congrArg (fun w : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ↦ w j) hid
    simp only [PiLp.sub_apply, PiLp.add_apply] at hj ⊢; linarith
  set t₀ : ℝ := (C e₂ : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) 0
  set t₁ : ℝ := (C e₂ : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) 1
  set t₂ : ℝ := (C e₂ : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) 2
  have htsum : t₀ + t₁ + t₂ = 0 := (C e₂).property
  have hn0 : ‖(C e₀ : PiLp 1 (fun _ : Fin 3 ↦ ℝ))‖ = |t₀ + 1| + |t₁| + |t₂ - 1| := by
    rw [hl1_eq, hCe₀]; simp [t₀, t₁, t₂, e₀, e₂, sub_eq_add_neg]
  have hn1 : ‖(C e₁ : PiLp 1 (fun _ : Fin 3 ↦ ℝ))‖ = |t₀| + |t₁ + 1| + |t₂ - 1| := by
    rw [hl1_eq, hCe₁]; simp [t₀, t₁, t₂, e₁, e₂, sub_eq_add_neg]
  have hn2 : ‖(C e₂ : PiLp 1 (fun _ : Fin 3 ↦ ℝ))‖ = |t₀| + |t₁| + |t₂| := hl1_eq _
  rw [hn0, hn1, hn2] at hsum_le
  linarith [le_abs_self (t₀ + 1), neg_le_abs t₀, le_abs_self (t₁ + 1), neg_le_abs t₁,
    neg_le_abs (t₂ - 1), le_abs_self t₂]

/-- **Projection-constant sharpness (`c = 1` counterexample) (under standard Lean axioms)**: refutes
  the fixed-constant
implication `HasL1Estimate A₁ A₂ c → HasLInftyFactorization A₁ A₂ c` at `c = 1`. -/
theorem not_hasLInftyFactorization_zeroSumHyperplaneL1Fin3 :
    ¬ HasLInftyFactorization (n := 1) (k := 0)
      (fun _ _ ↦ zeroSumHyperplaneL1Fin3.subtypeL)
      (fun _ _ ↦ ContinuousLinearMap.id ℝ zeroSumHyperplaneL1Fin3) 1 :=
  not_hasLInftyFactorization_zeroSumHyperplaneL1Fin3_of_lt (by norm_num)

/-- Helper computing the `L¹` seminorm of a rescaled and translated first-order operator evaluation
on `ℝⁿ` (`s > 0`). -/
private theorem eLpNorm_one_firstOrderApply_rescale {n : ℕ} {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (𝔸 : EuclideanSpace ℝ (Fin n) →L[ℝ] (V →L[ℝ] Y))
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), V))
    (x₀ : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) :
    eLpNorm (firstOrderApply 𝔸 (fun x ↦ ψ (s⁻¹ • (x - x₀)))) 1 volume =
      ENNReal.ofReal (s⁻¹ * s ^ n) * eLpNorm (firstOrderApply 𝔸 ψ) 1 volume := by
  set φ_fn : EuclideanSpace ℝ (Fin n) → V := fun x ↦ ψ (s⁻¹ • (x - x₀))
  have hφ_cd : ContDiff ℝ ∞ φ_fn :=
    ψ.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul s⁻¹)
  have hfd : ∀ x : EuclideanSpace ℝ (Fin n),
      fderiv ℝ φ_fn x = s⁻¹ • fderiv ℝ (ψ : _ → V) (s⁻¹ • (x - x₀)) := fun x ↦ by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ s⁻¹ • (y - x₀))
        (s⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
      ((hasFDerivAt_id x).sub_const x₀).const_smul s⁻¹
    have h2 : HasFDerivAt φ_fn
        ((fderiv ℝ (ψ : _ → V) (s⁻¹ • (x - x₀))).comp
          (s⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) x :=
      (ψ.contDiff.differentiable (by simp) (s⁻¹ • (x - x₀))).hasFDerivAt.comp x h1
    rw [h2.fderiv]; ext v; simp
  have hA_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      firstOrderApply 𝔸 φ_fn x = s⁻¹ • firstOrderApply 𝔸 ψ (s⁻¹ • (x - x₀)) := fun x ↦ by
    simp only [firstOrderApply_def, hfd x, smul_apply, map_smul, Finset.smul_sum]
  rw [eLpNorm_one_eq_lintegral_eNorm
        (contDiff_firstOrderApply 𝔸 hφ_cd).continuous.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm
        (contDiff_firstOrderApply 𝔸 ψ.contDiff).continuous.aestronglyMeasurable]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖firstOrderApply 𝔸 φ_fn x‖ₑ =
        ENNReal.ofReal s⁻¹ * ‖firstOrderApply 𝔸 ψ (s⁻¹ • (x - x₀))‖ₑ := fun x ↦ by
    rw [hA_eq x, eNorm_smul, Real.eNorm_eq_ofReal (inv_nonneg.mpr hs.le)]
  simp_rw [hpt]
  rw [lintegral_const_mul' (ENNReal.ofReal s⁻¹) _ ENNReal.ofReal_ne_top]
  have htrans : (∫⁻ x : EuclideanSpace ℝ (Fin n), ‖firstOrderApply 𝔸 ψ (s⁻¹ • (x - x₀))‖ₑ) =
      ∫⁻ x : EuclideanSpace ℝ (Fin n), ‖firstOrderApply 𝔸 ψ (s⁻¹ • x)‖ₑ :=
    lintegral_sub_right_eq_self (fun x ↦ ‖firstOrderApply 𝔸 ψ (s⁻¹ • x)‖ₑ) x₀
  rw [htrans]
  have hs_inv : s⁻¹ ≠ 0 := inv_ne_zero hs.ne'
  let e : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
    (Homeomorph.smul (Units.mk0 s⁻¹ hs_inv)).toMeasurableEquiv
  have hscale : (∫⁻ x : EuclideanSpace ℝ (Fin n), ‖firstOrderApply 𝔸 ψ (s⁻¹ • x)‖ₑ) =
      ENNReal.ofReal (s ^ n) * ∫⁻ y : EuclideanSpace ℝ (Fin n), ‖firstOrderApply 𝔸 ψ y‖ₑ := by
    calc (∫⁻ x : EuclideanSpace ℝ (Fin n), ‖firstOrderApply 𝔸 ψ (s⁻¹ • x)‖ₑ)
        = ∫⁻ y, ‖firstOrderApply 𝔸 ψ y‖ₑ ∂Measure.map (fun x ↦ s⁻¹ • x) volume :=
          (lintegral_map_equiv (fun y ↦ ‖firstOrderApply 𝔸 ψ y‖ₑ) e).symm
      _ = ENNReal.ofReal (s ^ n) * ∫⁻ y, ‖firstOrderApply 𝔸 ψ y‖ₑ := by
          rw [Measure.map_addHaar_smul volume hs_inv, lintegral_smul_measure,
            finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hs n)]
          rfl
  rw [hscale, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le)]

/-- **Open-set rescaling lemma (under standard Lean axioms)**: for any nonempty open subset `Ω ⊆ ℝⁿ`
  and
constant-coefficient first-order symbols `𝔸₁, 𝔸₂` between arbitrary real normed spaces `V, W, X`,
an $L^1(\Omega)$ domination estimate over `𝓓(Ω, V)` with constant `c ≥ 0` implies the global
whole-space estimate `HasL1Estimate (constFirstOrderCoeff 𝔸₁) (constFirstOrderCoeff 𝔸₂) c`. -/
theorem hasL1Estimate_constFirstOrderCoeff_of_open_le {n : ℕ} {V W X : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {𝔸₁ : EuclideanSpace ℝ (Fin n) →L[ℝ] (V →L[ℝ] W)}
    {𝔸₂ : EuclideanSpace ℝ (Fin n) →L[ℝ] (V →L[ℝ] X)} {c : ℝ} (hc0 : 0 ≤ c)
    (hEst : ∀ φ : 𝓓(Ω, V),
      eLpNorm (firstOrderApply 𝔸₂ φ) 1 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ≤
        ENNReal.ofReal c *
          eLpNorm (firstOrderApply 𝔸₁ φ) 1
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    HasL1Estimate (constFirstOrderCoeff 𝔸₁) (constFirstOrderCoeff 𝔸₂) c := by
  obtain ⟨x₀, hx₀⟩ := hΩ
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  refine ⟨hc0, fun ψ ↦ ?_⟩
  simp_rw [funext (kthOrderApply_constFirstOrderCoeff _ (ψ : _ → V))]
  obtain ⟨R₀, hR₀⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin n))
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hψ_supp : tsupport (ψ : EuclideanSpace ℝ (Fin n) → V) ⊆ Metric.closedBall 0 R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))
  set s : ℝ := (r / 2) / R
  have hs_pos : 0 < s := div_pos (half_pos hr) hR_pos
  let φ_fn : EuclideanSpace ℝ (Fin n) → V := fun x ↦ ψ (s⁻¹ • (x - x₀))
  have hφ_cd : ContDiff ℝ ∞ φ_fn :=
    ψ.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul s⁻¹)
  have hφ_tsupp : tsupport φ_fn ⊆ Metric.closedBall x₀ (r / 2) := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
    have hmem : s⁻¹ • (x - x₀) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R :=
      hψ_supp (subset_tsupport (ψ : _ → V) hx)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs_pos)] at hmem
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hmul := mul_le_mul_of_nonneg_left hmem hs_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul] at hmul
    have hsR : s * R = r / 2 := div_mul_cancel₀ (r / 2) hR_pos.ne'
    linarith
  have hφ_hc : HasCompactSupport φ_fn :=
    (isCompact_closedBall x₀ (r / 2)).of_isClosed_subset (isClosed_tsupport φ_fn) hφ_tsupp
  have hφ_in_Ω : tsupport φ_fn ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    hφ_tsupp.trans ((Metric.closedBall_subset_ball (by linarith)).trans hball)
  let φ : 𝓓(Ω, V) := ⟨φ_fn, hφ_cd, hφ_hc, hφ_in_Ω⟩
  have hsupp_Du : Function.support (fderiv ℝ φ_fn) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    (subset_tsupport _).trans ((tsupport_fderiv_subset ℝ).trans hφ_in_Ω)
  have hbound : eLpNorm (firstOrderApply 𝔸₂ φ_fn) 1
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ≤
      ENNReal.ofReal c * eLpNorm (firstOrderApply 𝔸₁ φ_fn) 1
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := hEst φ
  rw [eLpNorm_restrict_eq_of_support_subset
        (contDiff_firstOrderApply 𝔸₂ hφ_cd).continuous.aestronglyMeasurable
        ((support_firstOrderApply_subset 𝔸₂ φ_fn).trans hsupp_Du),
      eLpNorm_restrict_eq_of_support_subset
        (contDiff_firstOrderApply 𝔸₁ hφ_cd).continuous.aestronglyMeasurable
        ((support_firstOrderApply_subset 𝔸₁ φ_fn).trans hsupp_Du)] at hbound
  change eLpNorm (firstOrderApply 𝔸₂ (fun x ↦ ψ (s⁻¹ • (x - x₀)))) 1 volume ≤
    ENNReal.ofReal c * eLpNorm (firstOrderApply 𝔸₁ (fun x ↦ ψ (s⁻¹ • (x - x₀)))) 1 volume at hbound
  rw [eLpNorm_one_firstOrderApply_rescale 𝔸₂ ψ x₀ hs_pos,
    eLpNorm_one_firstOrderApply_rescale 𝔸₁ ψ x₀ hs_pos,
    ← mul_assoc, mul_comm (ENNReal.ofReal c), mul_assoc] at hbound
  have hfac_pos : 0 < s⁻¹ * s ^ n := mul_pos (inv_pos.mpr hs_pos) (pow_pos hs_pos n)
  have hmul := mul_le_mul_right hbound (ENNReal.ofReal (s⁻¹ * s ^ n)⁻¹)
  have hcancel (u : ℝ≥0∞) :
      ENNReal.ofReal (s⁻¹ * s ^ n)⁻¹ * (ENNReal.ofReal (s⁻¹ * s ^ n) * u) = u := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hfac_pos.le),
      inv_mul_cancel₀ hfac_pos.ne', ENNReal.ofReal_one, one_mul]
  simpa only [mul_comm _ (ENNReal.ofReal (s⁻¹ * s ^ n)⁻¹), hcancel] using hmul

end StandardLeanAxiomsBaseAndSharpness

/-! ### Section 4: Kirchheim--Kristensen Theorem and Ornstein Non-Inequality Corollaries -/

section KirchheimKristensenAndOrnstein

/-- **Kirchheim--Kristensen $L^1$-estimate factorization theorem**: for locally integrable $k$-th
order homogeneous variable-coefficient linear differential operators `A₁(D)` and `A₂(D)` between
finite-dimensional real normed spaces `V, W, X` over `ℝⁿ`, a uniform $L^1(\mathbb{R}^n)$ domination
estimate holds on smooth compactly supported fields if and only if the operator coefficients factor
almost everywhere through an $L^\infty(\mathbb{R}^n; \mathcal{L}(W, X))$ multiplier field. -/
theorem kirchheim_kristensen_l1_estimate_iff_factorization
    {n k : ℕ} {V W X : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {A₁ : MultiIndex n k → EuclideanSpace ℝ (Fin n) → (V →L[ℝ] W)}
    {A₂ : MultiIndex n k → EuclideanSpace ℝ (Fin n) → (V →L[ℝ] X)}
    (hA₁ : ∀ α, LocallyIntegrable (A₁ α) volume)
    (hA₂ : ∀ α, LocallyIntegrable (A₂ α) volume) :
    (∃ c : ℝ, HasL1Estimate A₁ A₂ c) ↔ (∃ c : ℝ, HasLInftyFactorization A₁ A₂ c) := by
  have _ : FiniteDimensional ℝ X := inferInstance
  constructor
  · rintro ⟨c, hc0, hEst⟩
    exact PaperLib.kirchheim_kristensen_l1_factorization hA₁ hA₂ hc0 hEst
  · rintro ⟨c, hfac⟩
    exact ⟨c, hasL1Estimate_of_hasLInftyFactorization hA₂ hfac⟩

/-- **Constant-coefficient first-order $L^1(\mathbb{R}^n)$ symbol factorization**: for
first-order homogeneous constant-coefficient symbols `𝔸₁` and `𝔸₂` between finite-dimensional real
normed spaces `V, W, X`, a global $L^1(\mathbb{R}^n)$ domination estimate holds if and only if
`𝔸₂` factors algebraically through `𝔸₁` via a continuous linear map `C : W →L[ℝ] X`. -/
theorem constFirstOrder_hasL1Estimate_iff_exists_factor
    {n : ℕ} {V W X : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (𝔸₁ : EuclideanSpace ℝ (Fin n) →L[ℝ] (V →L[ℝ] W))
    (𝔸₂ : EuclideanSpace ℝ (Fin n) →L[ℝ] (V →L[ℝ] X)) :
    (∃ c : ℝ, HasL1Estimate (constFirstOrderCoeff 𝔸₁) (constFirstOrderCoeff 𝔸₂) c) ↔
      ∃ C : W →L[ℝ] X, ∀ ξ : EuclideanSpace ℝ (Fin n), 𝔸₂ ξ = C.comp (𝔸₁ ξ) :=
  (kirchheim_kristensen_l1_estimate_iff_factorization
    (locallyIntegrable_constFirstOrderCoeff 𝔸₁)
    (locallyIntegrable_constFirstOrderCoeff 𝔸₂)).trans
    (constFirstOrder_exists_hasLInftyFactorization_iff_exists_factor 𝔸₁ 𝔸₂)

/-- **Open-domain first-order $L^1(\Omega)$ symbol factorization (`eLpNorm` form)**: on any
nonempty open set `Ω ⊆ ℝⁿ`, an $L^1(\Omega)$ domination estimate over `𝓓(Ω, V)` for constant-
coefficient first-order symbols `𝔸₁, 𝔸₂` between finite-dimensional real normed spaces `V, W, X`
holds if and only if `𝔸₂` factors algebraically through `𝔸₁`. -/
theorem constFirstOrder_open_l1Estimate_iff_exists_factor
    {n : ℕ} {V W X : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (𝔸₁ : EuclideanSpace ℝ (Fin n) →L[ℝ] (V →L[ℝ] W))
    (𝔸₂ : EuclideanSpace ℝ (Fin n) →L[ℝ] (V →L[ℝ] X)) :
    (∃ c : ℝ, 0 ≤ c ∧ ∀ φ : 𝓓(Ω, V),
      eLpNorm (firstOrderApply 𝔸₂ φ) 1 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ≤
        ENNReal.ofReal c *
          eLpNorm (firstOrderApply 𝔸₁ φ) 1
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) ↔
      ∃ C : W →L[ℝ] X, ∀ ξ : EuclideanSpace ℝ (Fin n), 𝔸₂ ξ = C.comp (𝔸₁ ξ) := by
  rw [← constFirstOrder_hasL1Estimate_iff_exists_factor 𝔸₁ 𝔸₂]
  constructor
  · rintro ⟨c, hc0, hEst⟩
    exact ⟨c, hasL1Estimate_constFirstOrderCoeff_of_open_le hΩ hc0 hEst⟩
  · rintro ⟨c, hc0, hEst⟩
    refine ⟨c, hc0, fun φ ↦ ?_⟩
    have hsupp_Du : Function.support (fderiv ℝ (φ : _ → V)) ⊆
        (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      (subset_tsupport _).trans ((tsupport_fderiv_subset ℝ).trans φ.tsupport_subset)
    rw [eLpNorm_restrict_eq_of_support_subset
          (contDiff_firstOrderApply 𝔸₂ φ.contDiff).continuous.aestronglyMeasurable
          ((support_firstOrderApply_subset 𝔸₂ φ).trans hsupp_Du),
        eLpNorm_restrict_eq_of_support_subset
          (contDiff_firstOrderApply 𝔸₁ φ.contDiff).continuous.aestronglyMeasurable
          ((support_firstOrderApply_subset 𝔸₁ φ).trans hsupp_Du)]
    let ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), V) :=
      ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_univ _⟩
    have hψ : eLpNorm (kthOrderApply (constFirstOrderCoeff 𝔸₂) (φ : _ → V)) 1 volume ≤
        ENNReal.ofReal c *
          eLpNorm (kthOrderApply (constFirstOrderCoeff 𝔸₁) (φ : _ → V)) 1 volume := hEst ψ
    simpa only [funext (kthOrderApply_constFirstOrderCoeff _ (φ : _ → V))] using hψ

/-- Helper relating `eLpNorm g 1 (volume.restrict Ω)` to the Bochner integral `∫ x in Ω, ‖g x‖`
for any continuous compactly supported map `g`. -/
private theorem eLpNorm_one_restrict_eq_ofReal_setIntegral {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    {g : EuclideanSpace ℝ (Fin n) → Y} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    eLpNorm g 1 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) =
      ENNReal.ofReal (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖g x‖) := by
  have hg_int : Integrable (fun x ↦ ‖g x‖)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (hg_cont.norm.integrable_of_hasCompactSupport
      (hg_supp.comp_left (g := fun y : Y ↦ ‖y‖) norm_zero)).restrict
  rw [eLpNorm_one_eq_lintegral_eNorm hg_cont.aestronglyMeasurable.restrict,
    ofReal_integral_eq_lintegral_ofReal hg_int (.of_forall fun _ ↦ norm_nonneg _)]
  exact lintegral_congr fun _ ↦ (ofReal_norm _).symm

/-- **Open-domain first-order $L^1(\Omega)$ symbol factorization (Bochner integral form)**: on any
nonempty open set `Ω ⊆ ℝⁿ`, existence of a real constant `c` bounding
`∫ x in Ω, ‖firstOrderApply 𝔸₂ φ x‖ ≤ c * ∫ x in Ω, ‖firstOrderApply 𝔸₁ φ x‖` for all `φ : 𝓓(Ω, V)`
is equivalent to algebraic factorization of `𝔸₂` through `𝔸₁`. -/
theorem constFirstOrder_open_setIntegral_le_iff_exists_factor
    {n : ℕ} {V W X : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (𝔸₁ : EuclideanSpace ℝ (Fin n) →L[ℝ] (V →L[ℝ] W))
    (𝔸₂ : EuclideanSpace ℝ (Fin n) →L[ℝ] (V →L[ℝ] X)) :
    (∃ c : ℝ, ∀ φ : 𝓓(Ω, V),
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖firstOrderApply 𝔸₂ φ x‖ ≤
        c * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖firstOrderApply 𝔸₁ φ x‖) ↔
      ∃ C : W →L[ℝ] X, ∀ ξ : EuclideanSpace ℝ (Fin n), 𝔸₂ ξ = C.comp (𝔸₁ ξ) := by
  rw [← constFirstOrder_open_l1Estimate_iff_exists_factor hΩ 𝔸₁ 𝔸₂]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨max c 0, le_max_right c 0, fun φ ↦ ?_⟩
    rw [eLpNorm_one_restrict_eq_ofReal_setIntegral Ω
          (contDiff_firstOrderApply 𝔸₂ φ.contDiff).continuous
          (hasCompactSupport_firstOrderApply 𝔸₂ φ.hasCompactSupport),
        eLpNorm_one_restrict_eq_ofReal_setIntegral Ω
          (contDiff_firstOrderApply 𝔸₁ φ.contDiff).continuous
          (hasCompactSupport_firstOrderApply 𝔸₁ φ.hasCompactSupport),
        ← ENNReal.ofReal_mul (le_max_right c 0)]
    refine ENNReal.ofReal_le_ofReal ((hc φ).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left c 0)
      (integral_nonneg fun _ ↦ norm_nonneg _)
  · rintro ⟨c, hc0, hc⟩
    refine ⟨c, fun φ ↦ ?_⟩
    have hle := hc φ
    rw [eLpNorm_one_restrict_eq_ofReal_setIntegral Ω
          (contDiff_firstOrderApply 𝔸₂ φ.contDiff).continuous
          (hasCompactSupport_firstOrderApply 𝔸₂ φ.hasCompactSupport),
        eLpNorm_one_restrict_eq_ofReal_setIntegral Ω
          (contDiff_firstOrderApply 𝔸₁ φ.contDiff).continuous
          (hasCompactSupport_firstOrderApply 𝔸₁ φ.hasCompactSupport),
        ← ENNReal.ofReal_mul hc0] at hle
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hc0 (integral_nonneg fun _ ↦ norm_nonneg _))).mp hle

/-- Shared helper transferring failure of an operator-norm $L^1(\Omega)$ bound to failure of the
corresponding `hsNorm` $L^1(\Omega)$ bound. -/
private theorem not_exists_setIntegral_le_hsNorm_of_opNorm {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {T : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (hT_cont : Continuous T) (hT_zero : T 0 = 0)
    (hop : ¬ ∃ c : ℝ, ∀ φ : 𝓓(Ω, EuclideanSpace ℝ (Fin n)),
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x‖ ≤
        c * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖T (fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x)‖) :
    ¬ ∃ c : ℝ, ∀ φ : 𝓓(Ω, EuclideanSpace ℝ (Fin n)),
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x‖ ≤
        c * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          hsNorm (T (fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x)) := by
  rintro ⟨c, hc⟩
  refine hop ⟨max c 0 * √(n : ℝ), fun φ ↦ ?_⟩
  have hDφ_cont : Continuous (fderiv ℝ (φ : _ → _)) := φ.contDiff.continuous_fderiv (by simp)
  have hTDφ_cont : Continuous (fun x ↦ T (fderiv ℝ (φ : _ → _) x)) := hT_cont.comp hDφ_cont
  have hTDφ_supp : HasCompactSupport (fun x ↦ T (fderiv ℝ (φ : _ → _) x)) :=
    (φ.hasCompactSupport.fderiv ℝ).comp_left hT_zero
  have hint_hs : IntegrableOn (fun x ↦ hsNorm (T (fderiv ℝ (φ : _ → _) x)))
      (Ω : Set (EuclideanSpace ℝ (Fin n))) volume :=
    ((continuous_hsNorm.comp hTDφ_cont).integrable_of_hasCompactSupport
      (hTDφ_supp.comp_left hsNorm_zero)).integrableOn
  have hint_op : IntegrableOn (fun x ↦ ‖T (fderiv ℝ (φ : _ → _) x)‖)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) volume :=
    (hTDφ_cont.norm.integrable_of_hasCompactSupport
      (hTDφ_supp.comp_left norm_zero)).integrableOn
  have hhs_le : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        hsNorm (T (fderiv ℝ (φ : _ → _) x)) ≤
      √(n : ℝ) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖T (fderiv ℝ (φ : _ → _) x)‖ := by
    rw [← integral_const_mul]
    refine integral_mono hint_hs (hint_op.const_mul _) fun x ↦ ?_
    simpa [finrank_euclideanSpace_fin] using
      hsNorm_le_sqrt_finrank_mul_opNorm (T (fderiv ℝ (φ : _ → _) x))
  calc ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ (φ : _ → _) x‖
      ≤ c * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          hsNorm (T (fderiv ℝ (φ : _ → _) x)) := hc φ
    _ ≤ max c 0 * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          hsNorm (T (fderiv ℝ (φ : _ → _) x)) :=
        mul_le_mul_of_nonneg_right (le_max_left c 0)
          (integral_nonneg fun _ ↦ hsNorm_nonneg _)
    _ ≤ max c 0 * (√(n : ℝ) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖T (fderiv ℝ (φ : _ → _) x)‖) :=
        mul_le_mul_of_nonneg_left hhs_le (le_max_right c 0)
    _ = (max c 0 * √(n : ℝ)) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖T (fderiv ℝ (φ : _ → _) x)‖ := (mul_assoc _ _ _).symm

/-- **Ornstein's non-inequality for the symmetric gradient (operator norm, `2 ≤ n`)**: on every
nonempty open set `Ω ⊆ ℝⁿ` in dimension `n ≥ 2`, there is no constant `c : ℝ` bounding the
$L^1(\Omega)$ full gradient norm by `c` times the $L^1(\Omega)$ symmetric gradient operator norm
across all test vector fields `φ : 𝓓(Ω, ℝⁿ)`. -/
theorem ornstein_non_inequality_symmGrad {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    ¬ ∃ c : ℝ, ∀ φ : 𝓓(Ω, EuclideanSpace ℝ (Fin n)),
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x‖ ≤
        c * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖TauCeti.PDE.symmPartOp
            (fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x)‖ := by
  intro hex
  refine not_exists_factor_fullGrad_through_symmGrad (EuclideanSpace ℝ (Fin n))
    (by simpa [finrank_euclideanSpace_fin] using hn) ?_
  rw [← constFirstOrder_open_setIntegral_le_iff_exists_factor hΩ
    (symmGradSymbol (EuclideanSpace ℝ (Fin n)))
    (fullGradSymbol (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))]
  simpa only [firstOrderApply_fullGradSymbol, firstOrderApply_symmGradSymbol] using hex

/-- **Ornstein's non-inequality for the symmetric gradient (Hilbert--Schmidt norm, `2 ≤ n`)**: on
every nonempty open set `Ω ⊆ ℝⁿ` in dimension `n ≥ 2`, there is no constant `c : ℝ` bounding the
$L^1(\Omega)$ full gradient norm by `c` times the $L^1(\Omega)$ Hilbert--Schmidt norm of the
symmetric gradient across all test vector fields `φ : 𝓓(Ω, ℝⁿ)`. -/
theorem ornstein_non_inequality_symmGrad_hsNorm {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    ¬ ∃ c : ℝ, ∀ φ : 𝓓(Ω, EuclideanSpace ℝ (Fin n)),
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x‖ ≤
        c * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          hsNorm (TauCeti.PDE.symmPartOp
            (fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x)) :=
  not_exists_setIntegral_le_hsNorm_of_opNorm TauCeti.PDE.continuous_symmPartOp
    TauCeti.PDE.symmPartOp_zero (ornstein_non_inequality_symmGrad hn hΩ)

/-- **Ornstein's non-inequality for the trace-free symmetric gradient (operator norm, `1 ≤ n`)**:
on every nonempty open set `Ω ⊆ ℝⁿ` in dimension `n ≥ 1`, there is no constant `c : ℝ` bounding
the $L^1(\Omega)$ full gradient norm by `c` times the $L^1(\Omega)$ trace-free symmetric gradient
operator norm across all test vector fields `φ : 𝓓(Ω, ℝⁿ)`. -/
theorem ornstein_non_inequality_traceFreeSymmGrad {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    ¬ ∃ c : ℝ, ∀ φ : 𝓓(Ω, EuclideanSpace ℝ (Fin n)),
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x‖ ≤
        c * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖traceFreeSymmPartOp
            (fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x)‖ := by
  intro hex
  refine not_exists_factor_fullGrad_through_traceFreeSymmGrad (EuclideanSpace ℝ (Fin n))
    (by simpa [finrank_euclideanSpace_fin] using hn) ?_
  rw [← constFirstOrder_open_setIntegral_le_iff_exists_factor hΩ
    (traceFreeSymmGradSymbol (EuclideanSpace ℝ (Fin n)))
    (fullGradSymbol (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))]
  have htf : ∀ (φ : 𝓓(Ω, EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)),
      firstOrderApply (traceFreeSymmGradSymbol (EuclideanSpace ℝ (Fin n))) φ x =
        traceFreeSymmPartOp (fderiv ℝ (φ : _ → _) x) := fun φ x ↦ by
    rw [firstOrderApply_traceFreeSymmGradSymbol, ← traceFreeSymmPartOp_def]
  simpa only [firstOrderApply_fullGradSymbol, htf] using hex

/-- **Ornstein's non-inequality for the trace-free symmetric gradient (Hilbert--Schmidt norm,
`1 ≤ n`)**: on every nonempty open set `Ω ⊆ ℝⁿ` in dimension `n ≥ 1`, there is no constant `c : ℝ`
bounding the $L^1(\Omega)$ full gradient norm by `c` times the $L^1(\Omega)$ Hilbert--Schmidt norm
of the trace-free symmetric gradient across all test vector fields `φ : 𝓓(Ω, ℝⁿ)`. -/
theorem ornstein_non_inequality_traceFreeSymmGrad_hsNorm {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    ¬ ∃ c : ℝ, ∀ φ : 𝓓(Ω, EuclideanSpace ℝ (Fin n)),
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x‖ ≤
        c * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          hsNorm (traceFreeSymmPartOp
            (fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x)) := by
  have htf_cont : Continuous (traceFreeSymmPartOp
      (E := EuclideanSpace ℝ (Fin n))) := by
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    have htr : Continuous (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) A.toLinearMap) := by
      have hsum : (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) A.toLinearMap) =
          fun A ↦ ∑ i : Fin n, ⟪b i, A (b i)⟫_ℝ :=
        funext fun A ↦ by
          rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
          simp [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
            OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
      rw [hsum]; fun_prop
    have heq : (traceFreeSymmPartOp (E := EuclideanSpace ℝ (Fin n))) =
        fun A ↦ TauCeti.PDE.symmPartOp A -
          (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) A.toLinearMap /
            (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)) •
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) :=
      funext traceFreeSymmPartOp_def
    rw [heq]
    exact TauCeti.PDE.continuous_symmPartOp.sub ((htr.div_const _).smul continuous_const)
  exact not_exists_setIntegral_le_hsNorm_of_opNorm htf_cont traceFreeSymmPartOp_zero
    (ornstein_non_inequality_traceFreeSymmGrad hn hΩ)

end KirchheimKristensenAndOrnstein

end TauCeti
