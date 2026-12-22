/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Concentration.BoundedDifferences
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.OptimalTransport.Coupling

import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Disintegration.Integral
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Moments.Azuma

/-!
# Marton Couplings, Dependent Bounded-Differences Concentration, and Block Martonizability

This module develops Paulin's Marton-coupling framework for dependent finite-dimensional product
measures on `∀ i : Fin n, α i`, proving Paulin's McDiarmid sub-Gaussian concentration inequality,
the induced `L²` variance bound, partition and uniform-block Martonizability bridges, a
`StandardBorelSpace` regular-conditional-kernel constructor, and nontrivial dependent witnesses.

## Main declarations

- `ProbabilityTheory.CoordPrefix`, `ProbabilityTheory.CoordSuffix`,
  `ProbabilityTheory.coordSplitEquiv`, `ProbabilityTheory.coordPartitionEquiv`,
  `ProbabilityTheory.uniformBlockPart`, `ProbabilityTheory.blockBoundSum`: coordinate
  splittings and uniform block partitions.
- `ProbabilityTheory.MartonCoupling`, `ProbabilityTheory.MartonCoupling.ofCondKernelCouplings`,
  `ProbabilityTheory.MartonCoupling.ofPi`, `ProbabilityTheory.IsUniformBlockMartonizable`:
  Marton couplings and `(γ, s)` uniform-block Martonizability.
- `ProbabilityTheory.MartonCoupling.hasSubgaussianMGF_sub_integral`,
  `ProbabilityTheory.MartonCoupling.measureReal_abs_sub_integral_ge_le`,
  `ProbabilityTheory.variance_le_of_isUniformBlockMartonizable`,
  `ProbabilityTheory.measureReal_abs_sub_integral_ge_le_of_isUniformBlockMartonizable`: Paulin's
  McDiarmid concentration inequality and `L²` variance bounds.
- `ProbabilityTheory.isUniformBlockMartonizable_pi_one_one`,
  `ProbabilityTheory.exists_nontrivial_martonCoupling_with_offdiag_pos`,
  `ProbabilityTheory.exists_not_hamming_bounded_differences`: product, dependent, and negative
  witnesses.

## References

* Milind Nakul, Vidya Muthukumar, Ashwin Pananjady, *Next-token functional estimation*,
  arXiv:2609.19529 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators Matrix Topology

noncomputable section

namespace ProbabilityTheory

universe u

/-! ### 1. Prefix, Suffix, and Block-Partition Coordinate Equivalence API -/

section CoordSplitting

variable {n : ℕ} (α : Fin n → Type u)

/-- Coordinates of `∀ i : Fin n, α i` strictly before cut `k : ℕ`. -/
abbrev CoordPrefix (k : ℕ) : Type u := ∀ i : {j : Fin n // j.val < k}, α i.val

/-- Coordinates of `∀ i : Fin n, α i` from cut `k : ℕ` onward. -/
abbrev CoordSuffix (k : ℕ) : Type u := ∀ i : {j : Fin n // k ≤ j.val}, α i.val

private def castByEq {α : Fin n → Type u} {i j : Fin n} (h : i = j) (a : α j) : α i :=
  h ▸ a

@[simp]
private lemma castByEq_rfl {α : Fin n → Type u} {i : Fin n} (h : i = i) (a : α i) :
    castByEq h a = a := rfl

/-- Projection onto the prefix of coordinates with index strictly less than `k`. -/
def splitPrefixProj (k : ℕ) (x : ∀ i, α i) : CoordPrefix α k := fun i ↦ x i.val

@[simp]
lemma splitPrefixProj_apply (k : ℕ) (x : ∀ i, α i) (i : {j : Fin n // j.val < k}) :
    splitPrefixProj α k x i = x i.val := by rfl

/-- Projection onto the suffix of coordinates with index at least `k`. -/
def splitSuffixProj (k : ℕ) (x : ∀ i, α i) : CoordSuffix α k := fun i ↦ x i.val

@[simp]
lemma splitSuffixProj_apply (k : ℕ) (x : ∀ i, α i) (i : {j : Fin n // k ≤ j.val}) :
    splitSuffixProj α k x i = x i.val := by rfl

/-- Gluing a prefix before `k` and a suffix from `k` onward into a full tuple on `Fin n`. -/
def coordJoin (k : ℕ) (p : CoordPrefix α k) (s : CoordSuffix α k) : ∀ i, α i :=
  fun i ↦ if hi : i.val < k then p ⟨i, hi⟩ else s ⟨i, Nat.le_of_not_lt hi⟩

@[simp]
lemma coordJoin_apply_lt {k : ℕ} (p : CoordPrefix α k) (s : CoordSuffix α k)
    {i : Fin n} (hi : i.val < k) : coordJoin α k p s i = p ⟨i, hi⟩ := by
  dsimp [coordJoin]; split_ifs; rfl

@[simp]
lemma coordJoin_apply_ge {k : ℕ} (p : CoordPrefix α k) (s : CoordSuffix α k)
    {i : Fin n} (hi : k ≤ i.val) : coordJoin α k p s i = s ⟨i, hi⟩ := by
  dsimp [coordJoin]; split_ifs <;> first | rfl | omega

/-- Extending a prefix before `k` by the value `a : α k` at coordinate `k`. -/
def coordPrefixSnoc (k : Fin n) (p : CoordPrefix α k.val) (a : α k) : CoordPrefix α (k.val + 1) :=
  fun i ↦ if hi : i.val.val < k.val then p ⟨i.val, hi⟩
    else castByEq (Fin.ext (by have := i.property; omega)) a

@[simp]
lemma coordPrefixSnoc_apply_lt (k : Fin n) (p : CoordPrefix α k.val) (a : α k)
    {j : Fin n} (hj : j.val < k.val) :
    coordPrefixSnoc α k p a ⟨j, Nat.lt_succ_of_lt hj⟩ = p ⟨j, hj⟩ := by
  dsimp [coordPrefixSnoc]; split_ifs; rfl

@[simp]
lemma coordPrefixSnoc_apply_self (k : Fin n) (p : CoordPrefix α k.val) (a : α k) :
    coordPrefixSnoc α k p a ⟨k, Nat.lt_succ_self k.val⟩ = a := by
  simp [coordPrefixSnoc]

variable [∀ i, MeasurableSpace (α i)]

/-- Measurable equivalence splitting `∀ i, α i` at cut `k` into prefix `< k` and suffix `≥ k`. -/
def coordSplitEquiv (k : ℕ) : (∀ i, α i) ≃ᵐ CoordPrefix α k × CoordSuffix α k where
  toFun x := (splitPrefixProj α k x, splitSuffixProj α k x)
  invFun q := coordJoin α k q.1 q.2
  left_inv x := funext fun i ↦ by by_cases hi : i.val < k <;> simp [hi, Nat.le_of_not_lt]
  right_inv q := Prod.ext (funext fun ⟨i, hi⟩ ↦ by simp [hi]) (funext fun ⟨i, hi⟩ ↦ by simp [hi])
  measurable_toFun :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
    change Measurable (fun q : CoordPrefix α k × CoordSuffix α k ↦ coordJoin α k q.1 q.2 i)
    by_cases hi : i.val < k
    · have hfn : (fun q : CoordPrefix α k × CoordSuffix α k ↦ coordJoin α k q.1 q.2 i) =
          fun q ↦ q.1 ⟨i, hi⟩ := funext fun q ↦ coordJoin_apply_lt α q.1 q.2 hi
      rw [hfn]; exact Measurable.comp (measurable_pi_apply _) measurable_fst
    · have hge : k ≤ i.val := Nat.le_of_not_lt hi
      have hfn : (fun q : CoordPrefix α k × CoordSuffix α k ↦ coordJoin α k q.1 q.2 i) =
          fun q ↦ q.2 ⟨i, hge⟩ := funext fun q ↦ coordJoin_apply_ge α q.1 q.2 hge
      rw [hfn]; exact Measurable.comp (measurable_pi_apply _) measurable_snd

@[simp]
lemma coordSplitEquiv_apply (k : ℕ) (x : ∀ i, α i) :
    coordSplitEquiv α k x = (splitPrefixProj α k x, splitSuffixProj α k x) := by rfl

@[simp]
lemma coordSplitEquiv_symm_apply (k : ℕ) (q : CoordPrefix α k × CoordSuffix α k) :
    (coordSplitEquiv α k).symm q = coordJoin α k q.1 q.2 := by rfl

/-- Measurable equivalence identifying `CoordPrefix α (k + 1)` with `CoordPrefix α k × α k`. -/
def coordPrefixSuccEquiv (k : Fin n) : CoordPrefix α (k.val + 1) ≃ᵐ CoordPrefix α k.val × α k where
  toFun q := (fun i ↦ q ⟨i.val, Nat.lt_succ_of_lt i.property⟩, q ⟨k, Nat.lt_succ_self k.val⟩)
  invFun p := coordPrefixSnoc α k p.1 p.2
  left_inv q := funext fun ⟨i, hi⟩ ↦ by
    by_cases h : i.val < k.val
    · simp [h]
    · obtain rfl : i = k := Fin.ext (by omega); simp
  right_inv p := Prod.ext (funext fun ⟨i, hi⟩ ↦ by simp [hi]) (by simp)
  measurable_toFun :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk (measurable_pi_apply _)
  measurable_invFun := measurable_pi_iff.mpr fun ⟨i, hi⟩ ↦ by
    change Measurable (fun p : CoordPrefix α k.val × α k ↦ coordPrefixSnoc α k p.1 p.2 ⟨i, hi⟩)
    by_cases h : i.val < k.val
    · have hfn : (fun p : CoordPrefix α k.val × α k ↦ coordPrefixSnoc α k p.1 p.2 ⟨i, hi⟩) =
          fun p ↦ p.1 ⟨i, h⟩ := funext fun p ↦ coordPrefixSnoc_apply_lt α k p.1 p.2 h
      rw [hfn]; exact Measurable.comp (measurable_pi_apply _) measurable_fst
    · have hik : i = k := Fin.ext (by omega)
      subst hik
      convert measurable_snd using 1
      ext p; exact coordPrefixSnoc_apply_self α _ p.1 p.2

@[simp]
lemma coordPrefixSuccEquiv_symm_apply (k : Fin n) (p : CoordPrefix α k.val) (a : α k) :
    (coordPrefixSuccEquiv α k).symm (p, a) = coordPrefixSnoc α k p a := by rfl

private lemma measurable_coordPrefixSnoc (k : Fin n) :
    Measurable (fun p : CoordPrefix α k.val × α k ↦ coordPrefixSnoc α k p.1 p.2) :=
  (coordPrefixSuccEquiv α k).symm.measurable

section Partition

variable {m : ℕ} (part : Fin n → Fin m)

/-- The slice of `α` restricted to coordinates assigned to block `b : Fin m` by `part`. -/
abbrev BlockSlice (b : Fin m) : Type u := ∀ i : {i : Fin n // part i = b}, α i.val

/-- Canonical measurable equivalence rearranging `∀ i : Fin n, α i` into blocks
`∀ b : Fin m, BlockSlice α part b` along a partition map `part : Fin n → Fin m`. -/
def coordPartitionEquiv : (∀ i, α i) ≃ᵐ ∀ b : Fin m, BlockSlice α part b where
  toFun x b i := x i.val
  invFun u i := u (part i) ⟨i, rfl⟩
  left_inv x := funext fun _ ↦ rfl
  right_inv u := funext fun b ↦ funext fun ⟨i, hi⟩ ↦ by subst hi; rfl
  measurable_toFun := measurable_pi_iff.mpr fun b ↦
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  measurable_invFun := measurable_pi_iff.mpr fun i ↦
    (measurable_pi_apply (⟨i, rfl⟩ : {j : Fin n // part j = part i})).comp
      (measurable_pi_apply (part i))

@[simp]
lemma coordPartitionEquiv_apply (x : ∀ i, α i) (b : Fin m) (i : {i : Fin n // part i = b}) :
    coordPartitionEquiv α part x b i = x i.val := by rfl

@[simp]
lemma coordPartitionEquiv_symm_apply (u : ∀ b : Fin m, BlockSlice α part b) (i : Fin n) :
    (coordPartitionEquiv α part).symm u i = u (part i) ⟨i, rfl⟩ := by rfl

end Partition

end CoordSplitting

section UniformBlock

/-- Number of contiguous blocks `⌈n / s⌉` when partitioning `Fin n` into blocks of size at most
`s` (`0` when `n = 0`). -/
def uniformBlockCount (n s : ℕ) : ℕ := (n + s - 1) / s

lemma uniformBlockCount_def (n s : ℕ) : uniformBlockCount n s = (n + s - 1) / s := by rfl

/-- Partition map sending index `i : Fin n` to its contiguous block `⌊i / s⌋` of size at most
`s`. -/
def uniformBlockPart {n s : ℕ} (hs : 0 < s) (i : Fin n) : Fin (uniformBlockCount n s) :=
  ⟨i.val / s, by
    rw [uniformBlockCount_def, show n + s - 1 = n - 1 + s by have := i.isLt; omega,
      Nat.add_div_right _ hs]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_pred_of_lt i.isLt))⟩

@[simp]
lemma uniformBlockPart_val {n s : ℕ} (hs : 0 < s) (i : Fin n) :
    (uniformBlockPart hs i).val = i.val / s := by rfl

lemma card_fiber_uniformBlockPart_le {n s : ℕ} (hs : 0 < s) (b : Fin (uniformBlockCount n s)) :
    Fintype.card {i : Fin n // uniformBlockPart hs i = b} ≤ s := by
  have hinj : Function.Injective (fun i : {i : Fin n // uniformBlockPart hs i = b} ↦
      (⟨i.val.val % s, Nat.mod_lt _ hs⟩ : Fin s)) := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hmod : i.val % s = j.val % s := congrArg Fin.val hij
    have hdiv : i.val / s = j.val / s := (congrArg Fin.val hi).trans (congrArg Fin.val hj).symm
    exact Subtype.ext (Fin.ext ((Nat.div_add_mod i.val s).symm.trans
      (by rw [hdiv, hmod]; exact Nat.div_add_mod j.val s)))
  simpa using Fintype.card_le_of_injective _ hinj

lemma sum_card_fiber_uniformBlockPart {n s : ℕ} (hs : 0 < s) :
    ∑ b : Fin (uniformBlockCount n s),
        Fintype.card {i : Fin n // uniformBlockPart hs i = b} = n := by
  classical
  simp_rw [Fintype.card_subtype]
  rw [← Finset.card_biUnion (fun a _ b _ hab ↦ Finset.disjoint_filter.mpr
    fun i _ hai hbi ↦ hab (hai.symm.trans hbi))]
  rw [show Finset.univ.biUnion (fun b : Fin (uniformBlockCount n s) ↦
      Finset.univ.filter fun i : Fin n ↦ uniformBlockPart hs i = b) = Finset.univ by ext i; simp,
    Finset.card_univ, Fintype.card_fin]

/-- Block-summed bounded-difference vector `C_b(c) = ∑_{part i = b} c i`. -/
def blockBoundSum {n m : ℕ} (part : Fin n → Fin m) (c : Fin n → ℝ) (b : Fin m) : ℝ :=
  ∑ i : {i : Fin n // part i = b}, c i.val

lemma blockBoundSum_def {n m : ℕ} (part : Fin n → Fin m) (c : Fin n → ℝ) (b : Fin m) :
    blockBoundSum part c b = ∑ i : {i : Fin n // part i = b}, c i.val := by rfl

lemma blockBoundSum_nonneg {n m : ℕ} (part : Fin n → Fin m) {c : Fin n → ℝ}
    (hc : ∀ i, 0 ≤ c i) (b : Fin m) : 0 ≤ blockBoundSum part c b :=
  Finset.sum_nonneg fun i _ ↦ hc i.val

lemma blockBoundSum_const {n m : ℕ} (part : Fin n → Fin m) (a : ℝ) (b : Fin m) :
    blockBoundSum part (fun _ ↦ a) b = (Fintype.card {i : Fin n // part i = b} : ℝ) * a := by
  simp [blockBoundSum]

lemma sum_sq_blockBoundSum_const_le {n s : ℕ} (hs : 0 < s) (hn : 0 < n) (B : ℝ) :
    ∑ b : Fin (uniformBlockCount n s),
        blockBoundSum (uniformBlockPart hs) (fun _ ↦ B / n) b ^ 2 ≤ B ^ 2 * s / n := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hterm (b : Fin (uniformBlockCount n s)) :
      blockBoundSum (uniformBlockPart hs) (fun _ ↦ B / n) b ^ 2 ≤
        (s : ℝ) * (B / n) ^ 2 * Fintype.card {i : Fin n // uniformBlockPart hs i = b} := by
    rw [blockBoundSum_const, mul_pow]
    have hle : (Fintype.card {i : Fin n // uniformBlockPart hs i = b} : ℝ) ≤ s :=
      Nat.cast_le.mpr (card_fiber_uniformBlockPart_le hs b)
    calc ((Fintype.card {i : Fin n // uniformBlockPart hs i = b} : ℝ) ^ 2) * (B / n) ^ 2
        = ((Fintype.card {i : Fin n // uniformBlockPart hs i = b} : ℝ) *
            (Fintype.card {i : Fin n // uniformBlockPart hs i = b} : ℝ)) * (B / n) ^ 2 := by ring
      _ ≤ ((s : ℝ) * Fintype.card {i : Fin n // uniformBlockPart hs i = b}) * (B / n) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))
            (sq_nonneg _)
      _ = (s : ℝ) * (B / n) ^ 2 * Fintype.card {i : Fin n // uniformBlockPart hs i = b} := by ring
  calc ∑ b : Fin (uniformBlockCount n s),
          blockBoundSum (uniformBlockPart hs) (fun _ ↦ B / n) b ^ 2
      ≤ ∑ b : Fin (uniformBlockCount n s),
          (s : ℝ) * (B / n) ^ 2 * Fintype.card {i : Fin n // uniformBlockPart hs i = b} :=
        Finset.sum_le_sum fun b _ ↦ hterm b
    _ = (s : ℝ) * (B / n) ^ 2 * ∑ b, (Fintype.card {i : Fin n // uniformBlockPart hs i = b} : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ = B ^ 2 * s / n := by
        rw [show (∑ b, (Fintype.card {i : Fin n // uniformBlockPart hs i = b} : ℝ)) = n from by
          exact_mod_cast sum_card_fiber_uniformBlockPart hs]
        field_simp [hnpos.ne']

end UniformBlock

/-! ### 2. Marton Couplings, Regular Disintegration, Product Coupling, and Martonizability -/

section MartonDefs

/-- A **Marton coupling** (Paulin 2015, Definition 2.1) for a measure `μ` on a finite product
`∀ i : Fin n, α i`. It specifies Markov conditional suffix kernels `condSuffix k` disintegrating
`μ` at every cut `k : Fin (n + 1)`, an upper-triangular mixing matrix `mixingMatrix` with diagonal
`1` and nonnegative entries, and for each `k : Fin n`, prefix `p`, and pair `(a, b) : α k × α k`,
a coupling of the strict-suffix conditional laws whose disagreement probability at every `j > k`
is bounded by `mixingMatrix k j`. -/
structure MartonCoupling {n : ℕ} {α : Fin n → Type u} [∀ i, MeasurableSpace (α i)]
    (μ : Measure (∀ i, α i)) where
  /-- Regular conditional law of coordinates `≥ k` given coordinates `< k`. -/
  condSuffix : ∀ k : Fin (n + 1), Kernel (CoordPrefix α k.val) (CoordSuffix α k.val)
  /-- Every conditional suffix kernel is a Markov kernel. -/
  isMarkovKernel_condSuffix : ∀ k, IsMarkovKernel (condSuffix k)
  /-- Disintegration identity linking `μ` to the prefix marginal and conditional suffix kernel. -/
  disintegrate : ∀ k : Fin (n + 1),
    μ.map (coordSplitEquiv α k.val) = (μ.map (splitPrefixProj α k.val)) ⊗ₘ (condSuffix k)
  /-- Upper-triangular mixing matrix with unit diagonal. -/
  mixingMatrix : Matrix (Fin n) (Fin n) ℝ
  /-- All entries of `mixingMatrix` are nonnegative. -/
  mixingMatrix_nonneg : ∀ i j, 0 ≤ mixingMatrix i j
  /-- Diagonal entries of `mixingMatrix` equal `1`. -/
  mixingMatrix_diag : ∀ i, mixingMatrix i i = 1
  /-- Strict lower-triangular entries of `mixingMatrix` vanish. -/
  mixingMatrix_lower : ∀ i j, j < i → mixingMatrix i j = 0
  /-- Existence of conditional suffix couplings realizing the matrix bounds `mixingMatrix k j`. -/
  coupling_exists : ∀ (k : Fin n) (p : CoordPrefix α k.val) (a b : α k),
    ∃ ϖ : Measure (CoordSuffix α (k.val + 1) × CoordSuffix α (k.val + 1)),
      TauCeti.IsCoupling ϖ (condSuffix k.succ (coordPrefixSnoc α k p a))
        (condSuffix k.succ (coordPrefixSnoc α k p b)) ∧
      ∀ (j : Fin n) (hkj : k < j),
        ϖ {q | q.1 ⟨j, Nat.succ_le_of_lt hkj⟩ ≠ q.2 ⟨j, Nat.succ_le_of_lt hkj⟩} ≤
          ENNReal.ofReal (mixingMatrix k j)

/-- A probability measure `μ` on `∀ i : Fin n, α i` is **`(γ, s)`-Martonizable** if `1 ≤ γ`,
`0 < s`, and the uniform contiguous block partition of size at most `s` admits a Marton coupling
whose mixing matrix has Euclidean operator norm at most `γ`. -/
def IsUniformBlockMartonizable {n : ℕ} {α : Fin n → Type u} [∀ i, MeasurableSpace (α i)]
    (μ : Measure (∀ i, α i)) (γ : ℝ) (s : ℕ) : Prop :=
  1 ≤ γ ∧ ∃ hs : 0 < s,
    ∃ mc : MartonCoupling (μ.map (coordPartitionEquiv α (uniformBlockPart hs))),
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) mc.mixingMatrix‖ ≤ γ

lemma isUniformBlockMartonizable_def {n : ℕ} {α : Fin n → Type u} [∀ i, MeasurableSpace (α i)]
    (μ : Measure (∀ i, α i)) (γ : ℝ) (s : ℕ) :
    IsUniformBlockMartonizable μ γ s =
      (1 ≤ γ ∧ ∃ hs : 0 < s,
        ∃ mc : MartonCoupling (μ.map (coordPartitionEquiv α (uniformBlockPart hs))),
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) mc.mixingMatrix‖ ≤ γ) := by rfl

lemma IsUniformBlockMartonizable.one_le {n : ℕ} {α : Fin n → Type u} [∀ i, MeasurableSpace (α i)]
    {μ : Measure (∀ i, α i)} {γ : ℝ} {s : ℕ} (h : IsUniformBlockMartonizable μ γ s) : 1 ≤ γ :=
  h.1

lemma IsUniformBlockMartonizable.blockSize_pos {n : ℕ} {α : Fin n → Type u}
    [∀ i, MeasurableSpace (α i)] {μ : Measure (∀ i, α i)} {γ : ℝ} {s : ℕ}
    (h : IsUniformBlockMartonizable μ γ s) : 0 < s :=
  h.2.1

/-- Constructing a `MartonCoupling` on standard Borel spaces solely from couplings of Mathlib's
canonical regular conditional kernels `(μ.map (coordSplitEquiv α k)).condKernel`. -/
def MartonCoupling.ofCondKernelCouplings {n : ℕ} {α : Fin n → Type u}
    [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)]
    (μ : Measure (∀ i, α i)) [IsProbabilityMeasure μ]
    (Γ : Matrix (Fin n) (Fin n) ℝ)
    (hΓ_nonneg : ∀ i j, 0 ≤ Γ i j)
    (hΓ_diag : ∀ i, Γ i i = 1)
    (hΓ_lower : ∀ i j, j < i → Γ i j = 0)
    (hcoup : ∀ (k : Fin n) (p : CoordPrefix α k.val) (a b : α k),
      let _ : Nonempty (CoordSuffix α (k.val + 1)) :=
        ⟨fun i ↦ Classical.choice (nonempty_of_isProbabilityMeasure (μ.map (fun x ↦ x i.val)))⟩
      ∃ ϖ : Measure (CoordSuffix α (k.val + 1) × CoordSuffix α (k.val + 1)),
        TauCeti.IsCoupling ϖ
          ((μ.map (coordSplitEquiv α (k.val + 1))).condKernel (coordPrefixSnoc α k p a))
          ((μ.map (coordSplitEquiv α (k.val + 1))).condKernel (coordPrefixSnoc α k p b)) ∧
        ∀ (j : Fin n) (hkj : k < j),
          ϖ {q | q.1 ⟨j, Nat.succ_le_of_lt hkj⟩ ≠ q.2 ⟨j, Nat.succ_le_of_lt hkj⟩} ≤
            ENNReal.ofReal (Γ k j)) :
    MartonCoupling μ :=
  let hne_coord : ∀ i : Fin n, Nonempty (α i) := fun i ↦
    nonempty_of_isProbabilityMeasure (μ.map fun x ↦ x i)
  let _ : ∀ m : ℕ, Nonempty (CoordSuffix α m) :=
      fun _ ↦ ⟨fun i ↦ Classical.choice (hne_coord i.val)⟩
  { condSuffix := fun k ↦ (μ.map (coordSplitEquiv α k.val)).condKernel
    isMarkovKernel_condSuffix := fun _ ↦ inferInstance
    disintegrate := fun k ↦ by
      have hfst : (μ.map (coordSplitEquiv α k.val)).fst = μ.map (splitPrefixProj α k.val) := by
        rw [Measure.fst, Measure.map_map measurable_fst (coordSplitEquiv α k.val).measurable]; rfl
      rw [← hfst]; exact (Measure.disintegrate _ _).symm
    mixingMatrix := Γ
    mixingMatrix_nonneg := hΓ_nonneg
    mixingMatrix_diag := hΓ_diag
    mixingMatrix_lower := hΓ_lower
    coupling_exists := fun k p a b ↦ hcoup k p a b }

private lemma measure_pi_map_splitEquiv {n : ℕ} {α : Fin n → Type u} [∀ i, MeasurableSpace (α i)]
    (ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)] (k : Fin (n + 1)) :
    (Measure.pi ν).map (coordSplitEquiv α k.val) =
      ((Measure.pi ν).map (splitPrefixProj α k.val)).prod
        (Measure.pi fun j : {i : Fin n // k.val ≤ i.val} ↦ ν j.val) := by
  have mp_split := measurePreserving_piEquivPiSubtypeProd ν (fun i : Fin n ↦ i.val < k.val)
  let e_suf : {i : Fin n // ¬ i.val < k.val} ≃ {i : Fin n // k.val ≤ i.val} :=
    ⟨fun i ↦ ⟨i.val, Nat.le_of_not_lt i.property⟩, fun i ↦ ⟨i.val, not_lt.mpr i.property⟩, fun _ ↦
        rfl, fun _ ↦ rfl⟩
  let φ₁ : (∀ i : {i : Fin n // i.val < k.val}, α i.val) ≃ᵐ CoordPrefix α k.val :=
      MeasurableEquiv.refl _
  let φ₂ : (∀ i : {i : Fin n // ¬ i.val < k.val}, α i.val) ≃ᵐ CoordSuffix α k.val :=
    MeasurableEquiv.piCongrLeft (fun i : {i : Fin n // k.val ≤ i.val} ↦ α i.val) e_suf
  have mp₂ : MeasurePreserving φ₂ (Measure.pi fun i : {i : Fin n // ¬ i.val < k.val} ↦ ν i.val)
      (Measure.pi fun j : {i : Fin n // k.val ≤ i.val} ↦ ν j.val) :=
    measurePreserving_piCongrLeft (fun j : {i : Fin n // k.val ≤ i.val} ↦ ν j.val) e_suf
  have hcomp_eq : (coordSplitEquiv α k.val : (∀ i, α i) →
      CoordPrefix α k.val × CoordSuffix α k.val) =
      (Prod.map φ₁ φ₂) ∘ ⇑(MeasurableEquiv.piEquivPiSubtypeProd α fun i : Fin n ↦ i.val < k.val) :=
    funext fun _ ↦ Prod.ext rfl (funext fun ⟨_, _⟩ ↦ rfl)
  have h_lhs : (Measure.pi ν).map (coordSplitEquiv α k.val) =
      ((Measure.pi fun i : {i : Fin n // i.val < k.val} ↦ ν i.val).prod
        (Measure.pi fun j : {i : Fin n // k.val ≤ i.val} ↦ ν j.val)) := by
    rw [hcomp_eq, ← Measure.map_map (φ₁.measurable.prodMap φ₂.measurable)
      (MeasurableEquiv.piEquivPiSubtypeProd α fun i : Fin n ↦ i.val < k.val).measurable,
      mp_split.map_eq, ← Measure.map_prod_map _ _ φ₁.measurable φ₂.measurable]
    rw [show (φ₁ : _ → _) = id from rfl, Measure.map_id, mp₂.map_eq]
  rw [h_lhs]; congr 1
  have hfst : ((Measure.pi ν).map (coordSplitEquiv α k.val)).fst =
      (Measure.pi ν).map (splitPrefixProj α k.val) := by
    rw [Measure.fst, Measure.map_map measurable_fst (coordSplitEquiv α k.val).measurable]; rfl
  rw [← hfst, h_lhs, Measure.fst_prod]

/-- Every finite independent product measure `Measure.pi ν` on measurable-equality spaces admits a
canonical Marton coupling with identity mixing matrix `1`. -/
def MartonCoupling.ofPi {n : ℕ} {α : Fin n → Type u} [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableEq (α i)] (ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)] :
    MartonCoupling (Measure.pi ν) where
  condSuffix k := Kernel.const _ (Measure.pi fun j : {i : Fin n // k.val ≤ i.val} ↦ ν j.val)
  isMarkovKernel_condSuffix _ := inferInstance
  disintegrate k := by rw [Measure.compProd_const, measure_pi_map_splitEquiv]
  mixingMatrix := 1
  mixingMatrix_nonneg i j := by by_cases h : i = j <;> simp [Matrix.one_apply, h]
  mixingMatrix_diag i := by simp
  mixingMatrix_lower i j hij := by simp [hij.ne']
  coupling_exists k _ _ _ := by
    let μ_suf : Measure (CoordSuffix α (k.val + 1)) :=
      Measure.pi fun j : {i : Fin n // k.val + 1 ≤ i.val} ↦ ν j.val
    refine ⟨μ_suf.diagonalCoupling, ?_, fun j hkj ↦ ?_⟩
    · simpa [Kernel.const_apply] using Measure.isCoupling_diagonalCoupling μ_suf
    · let idx : {i : Fin n // k.val + 1 ≤ i.val} := ⟨j, Nat.succ_le_of_lt hkj⟩
      have hm_set : MeasurableSet {q : CoordSuffix α (k.val + 1) × CoordSuffix α (k.val + 1) |
          q.1 idx ≠ q.2 idx} :=
        (measurableSet_eq_fun (Measurable.comp (measurable_pi_apply _) measurable_fst)
          (Measurable.comp (measurable_pi_apply _) measurable_snd)).compl
      rw [Measure.diagonalCoupling_apply μ_suf hm_set,
        show {s : CoordSuffix α (k.val + 1) | (s, s) ∈ {q | q.1 idx ≠ q.2 idx}} = ∅ by ext s; simp,
        measure_empty]
      exact bot_le

end MartonDefs

/-! ### 3. Paulin's McDiarmid Concentration Inequality and Variance Bound -/

section Concentration

/-- Telescoping Hamming bounded-differences bound: if `h` satisfies `HasBoundedDifferences h c`
and `x` agrees with `y` outside `S : Finset ι`, then `h x - h y ≤ ∑ i ∈ S, c i`. -/
theorem HasBoundedDifferences.sub_le_sum_of_agree {ι : Type*} {α : ι → Type*}
    {h : (∀ i, α i) → ℝ} {c : ι → ℝ} (hbd : HasBoundedDifferences h c)
    (x y : ∀ i, α i) (S : Finset ι) (hagree : ∀ i, i ∉ S → x i = y i) :
    h x - h y ≤ ∑ i ∈ S, c i := by
  classical
  have hbd' := hasBoundedDifferences_iff.mp hbd
  induction S using Finset.induction_on generalizing x with
  | empty => simp [funext fun i ↦ hagree i (Finset.notMem_empty i)]
  | @insert i T hiT ih =>
    let z : ∀ j, α j := Function.update x i (y i)
    have hstep : h x - h z ≤ c i :=
      (le_abs_self _).trans (hbd' i x z fun j hj ↦ (Function.update_of_ne hj (y i) x).symm)
    have hrest : h z - h y ≤ ∑ j ∈ T, c j := ih z fun j hjT ↦ by
      by_cases hji : j = i
      · subst hji; simp [z]
      · dsimp [z]; rw [Function.update_of_ne hji]
        exact hagree j (Finset.mem_insert.not.mpr (not_or.mpr ⟨hji, hjT⟩))
    rw [Finset.sum_insert hiT]; linarith

/-- One-sided indicator-sum form of `HasBoundedDifferences` matching Paulin (2015),
Theorem 2.9. -/
theorem HasBoundedDifferences.abs_sub_le_sum_ite {n : ℕ} {α : Fin n → Type u}
    [∀ i, DecidableEq (α i)] {h : (∀ i, α i) → ℝ} {c : Fin n → ℝ}
    (hbd : HasBoundedDifferences h c) (x y : ∀ i, α i) :
    h x - h y ≤ ∑ i : Fin n, if x i = y i then 0 else c i := by
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ x i ≠ y i
  rw [show (∑ i : Fin n, if x i = y i then (0 : ℝ) else c i) = ∑ i ∈ S, c i from by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hxy : x i = y i <;> simp [hxy]]
  exact hbd.sub_le_sum_of_agree x y S fun i hiS ↦ by
    by_contra hneq; exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hneq⟩)

/-- Transfer of `HasBoundedDifferences` across a coordinate partition `coordPartitionEquiv`,
replacing `c` by its block-wise sum `blockBoundSum part c`. -/
theorem HasBoundedDifferences.coordPartition {n m : ℕ} {α : Fin n → Type u}
    [∀ i, MeasurableSpace (α i)] {part : Fin n → Fin m} {h : (∀ i, α i) → ℝ} {c : Fin n → ℝ}
    (hbd : HasBoundedDifferences h c) :
    HasBoundedDifferences (fun u : ∀ b : Fin m, BlockSlice α part b ↦
      h ((coordPartitionEquiv α part).symm u)) (blockBoundSum part c) := by
  refine hasBoundedDifferences_iff.mpr fun b u v huv ↦ ?_
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ part i = b
  have hagree : ∀ i, i ∉ S →
      (coordPartitionEquiv α part).symm u i = (coordPartitionEquiv α part).symm v i := by
    intro i hiS
    have hne : part i ≠ b := fun heq ↦ hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
    simp [huv (part i) hne]
  have hsum_eq : ∑ i ∈ S, c i = blockBoundSum part c b := by
    rw [Finset.sum_filter, blockBoundSum, ← Finset.sum_subtype S (fun _ ↦ by simp [S]) c,
      Finset.sum_filter]
  exact abs_sub_le_iff.mpr
    ⟨(hbd.sub_le_sum_of_agree _ _ S hagree).trans_eq hsum_eq,
     (hbd.sub_le_sum_of_agree _ _ S fun i hiS ↦ (hagree i hiS).symm).trans_eq hsum_eq⟩

section CoreMarton

variable {n : ℕ} {α : Fin n → Type u} [∀ i, MeasurableSpace (α i)]
variable {μ : Measure (∀ i, α i)} [IsProbabilityMeasure μ]

private lemma disintegrate_step (mc : MartonCoupling μ) (k : Fin n) :
    (μ.map (splitPrefixProj α (k.val + 1))).map (coordPrefixSuccEquiv α k) =
      (μ.map (splitPrefixProj α k.val)) ⊗ₘ
        ((mc.condSuffix k.castSucc).map fun s ↦ s ⟨k, le_rfl⟩) := by
  have := mc.isMarkovKernel_condSuffix k.castSucc
  have hdis := mc.disintegrate k.castSucc
  simp only [Fin.val_castSucc] at hdis
  let g : CoordSuffix α k.val → α k := fun s ↦ s ⟨k, le_rfl⟩
  have hg : Measurable g := measurable_pi_apply _
  have hm_proj : Measurable (splitPrefixProj α (k.val + 1)) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hlhs : ((μ.map (coordSplitEquiv α k.val)).map (Prod.map id g)) =
      (μ.map (splitPrefixProj α (k.val + 1))).map (coordPrefixSuccEquiv α k) := by
    rw [Measure.map_map (measurable_id.prodMap hg) (coordSplitEquiv α k.val).measurable,
      Measure.map_map (coordPrefixSuccEquiv α k).measurable hm_proj]
    congr 1
  rw [← hlhs, hdis, ← Measure.compProd_map hg]; rfl

private def condExpAt (mc : MartonCoupling μ) (h : (∀ i, α i) → ℝ) (k : Fin (n + 1)) :
    CoordPrefix α k.val → ℝ :=
  fun p ↦ ∫ s, h ((coordSplitEquiv α k.val).symm (p, s)) ∂(mc.condSuffix k p)

omit [IsProbabilityMeasure μ] in
private lemma stronglyMeasurable_condExpAt (mc : MartonCoupling μ) {h : (∀ i, α i) → ℝ}
    (hh : Measurable h) (k : Fin (n + 1)) : StronglyMeasurable (condExpAt mc h k) := by
  have := mc.isMarkovKernel_condSuffix k
  exact (hh.comp (coordSplitEquiv α k.val).symm.measurable).stronglyMeasurable
    |>.integral_kernel_prod_right'

omit [IsProbabilityMeasure μ] in
private lemma abs_condExpAt_le (mc : MartonCoupling μ) {h : (∀ i, α i) → ℝ} {M : ℝ}
    (hbd : ∀ x, |h x| ≤ M) (k : Fin (n + 1)) (p : CoordPrefix α k.val) :
    |condExpAt mc h k p| ≤ M := by
  have := (mc.isMarkovKernel_condSuffix k).isProbabilityMeasure p
  calc |condExpAt mc h k p|
      = ‖∫ s, h ((coordSplitEquiv α k.val).symm (p, s)) ∂(mc.condSuffix k p)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ M * (mc.condSuffix k p).real Set.univ := norm_integral_le_of_norm_le_const
        (ae_of_all _ fun s ↦ (Real.norm_eq_abs _).trans_le (hbd _))
    _ = M := by simp

private lemma integrable_condExpAt (mc : MartonCoupling μ) {h : (∀ i, α i) → ℝ}
    (hh : Measurable h) {M : ℝ} (hbd : ∀ x, |h x| ≤ M) (k : Fin (n + 1)) :
    Integrable (condExpAt mc h k) (μ.map (splitPrefixProj α k.val)) :=
  (integrable_const M).mono' (stronglyMeasurable_condExpAt mc hh k).aestronglyMeasurable
    (ae_of_all _ fun p ↦ (Real.norm_eq_abs _).trans_le (abs_condExpAt_le mc hbd k p))

private lemma condExpAt_zero (mc : MartonCoupling μ) {h : (∀ i, α i) → ℝ}
    (hh : Measurable h) {M : ℝ} (hbd : ∀ x, |h x| ≤ M) (p : CoordPrefix α (0 : Fin (n + 1)).val) :
    condExpAt mc h 0 p = ∫ x, h x ∂μ := by
  have := mc.isMarkovKernel_condSuffix 0; have hdis0 := mc.disintegrate 0
  have hint_full : Integrable (fun q : CoordPrefix α (0 : Fin (n + 1)).val ×
      CoordSuffix α (0 : Fin (n + 1)).val ↦ h ((coordSplitEquiv α (0 : Fin (n + 1)).val).symm q))
      (μ.map (coordSplitEquiv α (0 : Fin (n + 1)).val)) :=
    (integrable_const M).mono'
      (hh.comp (coordSplitEquiv α (0 : Fin (n + 1)).val).symm.measurable).aestronglyMeasurable
      (ae_of_all _ fun q ↦ (Real.norm_eq_abs _).trans_le (hbd _))
  rw [hdis0] at hint_full
  have hint_eq := Measure.integral_compProd hint_full
  rw [← hdis0, integral_map (f := fun q : CoordPrefix α (0 : Fin (n + 1)).val ×
      CoordSuffix α (0 : Fin (n + 1)).val ↦ h ((coordSplitEquiv α (0 : Fin (n + 1)).val).symm q))
      (coordSplitEquiv α (0 : Fin (n + 1)).val).measurable.aemeasurable
      (hh.comp (coordSplitEquiv α (0 : Fin (n + 1)).val).symm.measurable).aestronglyMeasurable,
    show (fun x ↦ h ((coordSplitEquiv α (0 : Fin (n + 1)).val).symm
      (coordSplitEquiv α (0 : Fin (n + 1)).val x))) = h from
      funext fun x ↦ congrArg h ((coordSplitEquiv α (0 : Fin (n + 1)).val).left_inv x)] at hint_eq
  have _ : Subsingleton (CoordPrefix α (0 : Fin (n + 1)).val) :=
    ⟨fun _ _ ↦ funext fun ⟨_, hi⟩ ↦ False.elim (Nat.not_lt_zero _ (Fin.val_zero (n := n + 1) ▸ hi))⟩
  have hconst : (fun p' : CoordPrefix α (0 : Fin (n + 1)).val ↦ condExpAt mc h 0 p') =
      fun _ ↦ condExpAt mc h 0 p := funext fun p' ↦ by rw [Subsingleton.elim p' p]
  have hm_proj0 : Measurable (splitPrefixProj α (0 : Fin (n + 1)).val) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have : IsProbabilityMeasure (μ.map (splitPrefixProj α (0 : Fin (n + 1)).val)) :=
    (Measure.isProbabilityMeasure_map_iff hm_proj0.aemeasurable).mpr inferInstance
  change ∫ x, h x ∂μ =
    ∫ p', condExpAt mc h 0 p' ∂(μ.map (splitPrefixProj α (0 : Fin (n + 1)).val)) at hint_eq
  rw [hconst, integral_const, probReal_univ, smul_eq_mul, one_mul] at hint_eq; exact hint_eq.symm

omit [IsProbabilityMeasure μ] in
private lemma condExpAt_last (mc : MartonCoupling μ) (h : (∀ i, α i) → ℝ) (x : ∀ i, α i) :
    condExpAt mc h (Fin.last n) (splitPrefixProj α n x) = h x := by
  have := (mc.isMarkovKernel_condSuffix (Fin.last n)).isProbabilityMeasure (splitPrefixProj α n x)
  have hconst (s : CoordSuffix α n) : (coordSplitEquiv α n).symm (splitPrefixProj α n x, s) = x :=
    funext fun i ↦ by simp [coordJoin, i.isLt]
  simp only [condExpAt, Fin.val_last, hconst, integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma setIntegral_condExpAt (mc : MartonCoupling μ) {h : (∀ i, α i) → ℝ}
    (hh : Measurable h) {M : ℝ} (hbd : ∀ x, |h x| ≤ M) (k : Fin (n + 1))
    {S : Set (CoordPrefix α k.val)} (hS : MeasurableSet S) :
    ∫ p in S, condExpAt mc h k p ∂(μ.map (splitPrefixProj α k.val)) =
      ∫ x in (splitPrefixProj α k.val) ⁻¹' S, h x ∂μ := by
  have := mc.isMarkovKernel_condSuffix k
  have hdis := mc.disintegrate k
  have hint : IntegrableOn (fun q : CoordPrefix α k.val × CoordSuffix α k.val ↦
      h ((coordSplitEquiv α k.val).symm q)) (S ×ˢ Set.univ)
      ((μ.map (splitPrefixProj α k.val)) ⊗ₘ (mc.condSuffix k)) := by
    rw [← hdis]
    exact ((integrable_const M).mono'
      (hh.comp (coordSplitEquiv α k.val).symm.measurable).aestronglyMeasurable
      (ae_of_all _ fun q ↦ (Real.norm_eq_abs _).trans_le (hbd _))).integrableOn
  have hcomp := Measure.setIntegral_compProd hS MeasurableSet.univ hint
  simp only [Measure.restrict_univ] at hcomp
  rw [← hdis, setIntegral_map (f := fun q : CoordPrefix α k.val × CoordSuffix α k.val ↦
    h ((coordSplitEquiv α k.val).symm q)) (hS.prod MeasurableSet.univ)
    (hh.comp (coordSplitEquiv α k.val).symm.measurable).aestronglyMeasurable
    (coordSplitEquiv α k.val).measurable.aemeasurable] at hcomp
  refine hcomp.symm.trans ?_
  rw [show (coordSplitEquiv α k.val) ⁻¹' (S ×ˢ Set.univ) = (splitPrefixProj α k.val) ⁻¹' S from by
    ext x; simp]
  exact setIntegral_congr_fun ((measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _) hS)
    fun x _ ↦ congrArg h ((coordSplitEquiv α k.val).left_inv x)

private lemma condExpAt_tower_ae (mc : MartonCoupling μ) {h : (∀ i, α i) → ℝ}
    (hh : Measurable h) {M : ℝ} (hbd : ∀ x, |h x| ≤ M) (k : Fin n) :
    condExpAt mc h k.castSucc =ᵐ[μ.map (splitPrefixProj α k.val)]
      (fun p ↦ ∫ a, condExpAt mc h k.succ (coordPrefixSnoc α k p a)
        ∂((mc.condSuffix k.castSucc).map (fun s ↦ s ⟨k, le_rfl⟩) p)) := by
  have := mc.isMarkovKernel_condSuffix k.castSucc; have := mc.isMarkovKernel_condSuffix k.succ
  let condStep : Kernel (CoordPrefix α k.val) (α k) :=
    (mc.condSuffix k.castSucc).map fun s ↦ s ⟨k, le_rfl⟩
  have hcondStep : IsMarkovKernel condStep := Kernel.IsMarkovKernel.map _ (measurable_pi_apply _)
  let gR : CoordPrefix α k.val → ℝ :=
    fun p ↦ ∫ a, condExpAt mc h k.succ (coordPrefixSnoc α k p a) ∂(condStep p)
  have hgR_meas : StronglyMeasurable gR :=
    ((stronglyMeasurable_condExpAt mc hh k.succ).comp_measurable
      (measurable_coordPrefixSnoc α k)).integral_kernel_prod_right'
  have hgR_int : Integrable gR (μ.map (splitPrefixProj α k.val)) := by
    refine (integrable_const M).mono' hgR_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    have := hcondStep.isProbabilityMeasure p
    exact (Real.norm_eq_abs _ ▸ (norm_integral_le_of_norm_le_const (ae_of_all _ fun a ↦
      (Real.norm_eq_abs _).trans_le (abs_condExpAt_le mc hbd k.succ _))).trans_eq (by simp))
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ ↦ (integrable_condExpAt mc hh hbd k.castSucc).integrableOn)
    (fun _ _ _ ↦ hgR_int.integrableOn) fun A hA _ ↦ ?_
  let drop : CoordPrefix α (k.val + 1) → CoordPrefix α k.val :=
      fun q i ↦ q ⟨i.val, Nat.lt_succ_of_lt i.property⟩
  have hm_preA : MeasurableSet (drop ⁻¹' A) :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _) hA
  have hLHS := setIntegral_condExpAt mc hh hbd k.castSucc hA
  have hfn_meas := (stronglyMeasurable_condExpAt mc hh k.succ).comp_measurable
    (measurable_coordPrefixSnoc α k)
  have hint1 : IntegrableOn (fun q : CoordPrefix α k.val × α k ↦
      condExpAt mc h k.succ (coordPrefixSnoc α k q.1 q.2)) (A ×ˢ Set.univ)
      ((μ.map (splitPrefixProj α k.val)) ⊗ₘ condStep) :=
    ((integrable_const M).mono' hfn_meas.aestronglyMeasurable (ae_of_all _ fun q ↦
      (Real.norm_eq_abs _).trans_le (abs_condExpAt_le mc hbd k.succ _))).integrableOn
  have hstep1 := Measure.setIntegral_compProd hA MeasurableSet.univ hint1
  simp only [Measure.restrict_univ] at hstep1; rw [← disintegrate_step mc k] at hstep1
  have hpreA : (coordPrefixSuccEquiv α k) ⁻¹' (A ×ˢ Set.univ) = drop ⁻¹' A := by
    ext q; simp [coordPrefixSuccEquiv, drop]
  have hstep2 : ∫ q in A ×ˢ Set.univ, condExpAt mc h k.succ (coordPrefixSnoc α k q.1 q.2)
        ∂((μ.map (splitPrefixProj α (k.val + 1))).map (coordPrefixSuccEquiv α k)) =
      ∫ q in drop ⁻¹' A, condExpAt mc h k.succ q ∂(μ.map (splitPrefixProj α (k.val + 1))) := by
    rw [setIntegral_map (f := fun q : CoordPrefix α k.val × α k ↦
      condExpAt mc h k.succ (coordPrefixSnoc α k q.1 q.2)) (hA.prod MeasurableSet.univ)
      hfn_meas.aestronglyMeasurable (coordPrefixSuccEquiv α k).measurable.aemeasurable, hpreA]
    exact setIntegral_congr_fun hm_preA fun q _ ↦ by
      rw [← coordPrefixSuccEquiv_symm_apply, (coordPrefixSuccEquiv α k).symm_apply_apply q]
  have hstep3 := setIntegral_condExpAt mc hh hbd k.succ hm_preA
  rw [show (splitPrefixProj α k.succ.val) ⁻¹' (drop ⁻¹' A) =
    (splitPrefixProj α k.val) ⁻¹' A from by ext x; rfl] at hstep3
  exact hLHS.trans (hstep3.symm.trans (hstep2.symm.trans hstep1))

private lemma condExpAt_sub_le (mc : MartonCoupling μ) {h : (∀ i, α i) → ℝ}
    {c : Fin n → ℝ} (hbd : HasBoundedDifferences h c)
    (hh : Measurable h) (k : Fin n) (p : CoordPrefix α k.val) (a b : α k) :
    condExpAt mc h k.succ (coordPrefixSnoc α k p a) -
        condExpAt mc h k.succ (coordPrefixSnoc α k p b) ≤
      (mc.mixingMatrix *ᵥ c) k := by
  classical
  have : Nonempty (∀ i, α i) := nonempty_of_isProbabilityMeasure μ
  let M : ℝ := (∑ i : Fin n, c i) + |h (Classical.arbitrary (∀ i, α i))|
  have hM : ∀ x, |h x| ≤ M := hbd.abs_le_sum_add_abs _
  obtain ⟨ϖ, hϖ_coup, hϖ_bound⟩ := mc.coupling_exists k p a b
  have := mc.isMarkovKernel_condSuffix k.succ
  have : IsProbabilityMeasure ϖ := hϖ_coup.isProbabilityMeasure
  let h₁ : CoordSuffix α (k.val + 1) → ℝ := fun s ↦
    h ((coordSplitEquiv α (k.val + 1)).symm (coordPrefixSnoc α k p a, s))
  let h₂ : CoordSuffix α (k.val + 1) → ℝ := fun s ↦
    h ((coordSplitEquiv α (k.val + 1)).symm (coordPrefixSnoc α k p b, s))
  have hh₁ : Measurable h₁ := hh.comp ((coordSplitEquiv α (k.val + 1)).symm.measurable.comp
    (measurable_const.prodMk measurable_id))
  have hh₂ : Measurable h₂ := hh.comp ((coordSplitEquiv α (k.val + 1)).symm.measurable.comp
    (measurable_const.prodMk measurable_id))
  have hint₁ : Integrable (fun q ↦ h₁ q.1) ϖ := (integrable_const M).mono'
    (hh₁.comp measurable_fst).aestronglyMeasurable
    (ae_of_all _ fun q ↦ (Real.norm_eq_abs _).trans_le (hM _))
  have hint₂ : Integrable (fun q ↦ h₂ q.2) ϖ := (integrable_const M).mono'
    (hh₂.comp measurable_snd).aestronglyMeasurable
    (ae_of_all _ fun q ↦ (Real.norm_eq_abs _).trans_le (hM _))
  have heq₁ : condExpAt mc h k.succ (coordPrefixSnoc α k p a) = ∫ q, h₁ q.1 ∂ϖ :=
    (hϖ_coup.integral_comp_fst hh₁.aestronglyMeasurable).symm
  have heq₂ : condExpAt mc h k.succ (coordPrefixSnoc α k p b) = ∫ q, h₂ q.2 ∂ϖ :=
    (hϖ_coup.integral_comp_snd hh₂.aestronglyMeasurable).symm
  let S (j : {j : Fin n // k.val + 1 ≤ j.val}) :
      Set (CoordSuffix α (k.val + 1) × CoordSuffix α (k.val + 1)) := {q | q.1 j ≠ q.2 j}
  choose E hSE hE_meas hE_eq using fun j ↦ MeasureTheory.exists_measurable_superset ϖ (S j)
  let rhs : (CoordSuffix α (k.val + 1) × CoordSuffix α (k.val + 1)) → ℝ := fun q ↦
    c k + ∑ j : {j : Fin n // k.val + 1 ≤ j.val}, (E j).indicator (fun _ ↦ c j.val) q
  have hrhs_int : Integrable rhs ϖ := (integrable_const (c k)).add
    (integrable_finsetSum _ fun j _ ↦ (integrable_const (c j.val)).indicator (hE_meas j))
  have hpt (q : CoordSuffix α (k.val + 1) × CoordSuffix α (k.val + 1)) : h₁ q.1 - h₂ q.2 ≤
      rhs q := by
    let x := coordJoin α (k.val + 1) (coordPrefixSnoc α k p a) q.1
    let y := coordJoin α (k.val + 1) (coordPrefixSnoc α k p b) q.2
    let T' : Finset (Fin n) :=
      Finset.univ.filter fun i : Fin n ↦ ∃ hki : k.val + 1 ≤ i.val, q ∈ E ⟨i, hki⟩
    have hagree : ∀ i, i ∉ insert k T' → x i = y i := by
      intro i hiT; rcases Nat.lt_trichotomy i.val k.val with hlt | heq | hgt
      · simp [x, y, hlt, Nat.lt_succ_of_lt hlt]
      · obtain rfl : i = k := Fin.ext heq; exact absurd (Finset.mem_insert_self _ _) hiT
      · by_contra hneq
        have hqS : q ∈ S ⟨i, hgt⟩ := by simpa [S, x, y, hgt] using hneq
        exact hiT (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, hgt, hSE ⟨i, hgt⟩ hqS⟩))
    refine (hbd.sub_le_sum_of_agree x y (insert k T') hagree).trans ?_
    have hk_not : k ∉ T' := by
      simp only [T', Finset.mem_filter, Finset.mem_univ, true_and, not_exists]; intro hlt; omega
    rw [Finset.sum_insert hk_not]; refine add_le_add le_rfl (le_of_eq ?_)
    refine (Finset.sum_bij (fun (j : {j : Fin n // k.val + 1 ≤ j.val}) _ ↦ j.val)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.property,
          (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun i hi ↦ by
        obtain ⟨hki, hq⟩ := (Finset.mem_filter.mp hi).2
        exact ⟨⟨i, hki⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩)
      (fun _ _ ↦ rfl)).symm.trans ?_
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun j _ ↦ by simp [Set.indicator]
  have hint_le : ∫ q, (h₁ q.1 - h₂ q.2) ∂ϖ ≤ ∫ q, rhs q ∂ϖ :=
    integral_mono (hint₁.sub hint₂) hrhs_int hpt
  rw [integral_sub hint₁ hint₂, ← heq₁, ← heq₂] at hint_le
  have hrhs_val :
      ∫ q, rhs q ∂ϖ = c k + ∑ j : {j : Fin n // k.val + 1 ≤ j.val}, c j.val * ϖ.real (E j) := by
    have hsum_int : Integrable (fun q ↦ ∑ j : {j : Fin n // k.val + 1 ≤ j.val},
        (E j).indicator (fun _ ↦ c j.val) q) ϖ :=
      integrable_finsetSum _ fun j _ ↦ (integrable_const (c j.val)).indicator (hE_meas j)
    change ∫ q, (c k + ∑ j : {j : Fin n // k.val + 1 ≤ j.val},
        (E j).indicator (fun _ ↦ c j.val) q) ∂ϖ = _
    rw [integral_add (integrable_const _) hsum_int, integral_const, probReal_univ, smul_eq_mul,
      one_mul, integral_finsetSum _ fun j _ ↦ (integrable_const (c j.val)).indicator (hE_meas j)]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_indicator (hE_meas j), setIntegral_const, smul_eq_mul, mul_comm]
  have hE_real (j : {j : Fin n // k.val + 1 ≤ j.val}) : ϖ.real (E j) ≤ mc.mixingMatrix k j.val := by
    rw [Measure.real, ← ENNReal.toReal_ofReal (mc.mixingMatrix_nonneg k j.val)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top ((hE_eq j).symm ▸ hϖ_bound j.val j.property)
  have hsum_le : c k + ∑ j : {j : Fin n // k.val + 1 ≤ j.val}, c j.val * ϖ.real (E j) ≤
      (mc.mixingMatrix *ᵥ c) k := by
    have hdiag : c k + ∑ j : {j : Fin n // k.val + 1 ≤ j.val}, c j.val * ϖ.real (E j) ≤
        mc.mixingMatrix k k * c k +
          ∑ j : {j : Fin n // k.val + 1 ≤ j.val}, mc.mixingMatrix k j.val * c j.val := by
      rw [mc.mixingMatrix_diag k, one_mul]
      exact add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦
        (mul_le_mul_of_nonneg_left (hE_real j) (hbd.nonneg j.val)).trans_eq (mul_comm _ _))
    refine hdiag.trans_eq ?_
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    congr 1
    have hfilt : Finset.univ.erase k = (Finset.univ.filter fun j : Fin n ↦ k.val + 1 ≤ j.val) ∪
        (Finset.univ.filter fun j : Fin n ↦ j < k) := by
      ext j; simp only [Finset.mem_erase, Finset.mem_univ, ne_eq, Finset.mem_union,
        Finset.mem_filter, true_and]
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · simp [hlt, hlt.ne, show ¬ k.val + 1 ≤ j.val from by rw [Fin.lt_def] at hlt; omega]
      · simp
      · simp [hgt.ne', show k.val + 1 ≤ j.val from hgt, show ¬ j < k from not_lt.mpr hgt.le]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < k), mc.mixingMatrix k j * c j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [mc.mixingMatrix_lower k j (Finset.mem_filter.mp hj).2, zero_mul]
    rw [hfilt, Finset.sum_union (Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ by
      rw [Fin.lt_def] at h2; omega), hzero, add_zero]
    exact (Finset.sum_subtype (Finset.univ.filter fun j : Fin n ↦ k.val + 1 ≤ j.val)
      (fun _ ↦ by simp) (fun j ↦ mc.mixingMatrix k j * c j)).symm
  exact hint_le.trans (hrhs_val ▸ hsum_le)

private lemma abs_condExpAt_sub_le (mc : MartonCoupling μ) {h : (∀ i, α i) → ℝ}
    {c : Fin n → ℝ} (hbd : HasBoundedDifferences h c)
    (hh : Measurable h) (k : Fin n) (p : CoordPrefix α k.val) (a b : α k) :
    |condExpAt mc h k.succ (coordPrefixSnoc α k p a) -
        condExpAt mc h k.succ (coordPrefixSnoc α k p b)| ≤ (mc.mixingMatrix *ᵥ c) k :=
  abs_sub_le_iff.mpr ⟨condExpAt_sub_le mc hbd hh k p a b, condExpAt_sub_le mc hbd hh k p b a⟩

/-- **Paulin's Marton-coupling sub-Gaussian MGF bound** (Paulin 2015, Theorem 2.9, MGF form):
if `h` satisfies `HasBoundedDifferences h c` and `mc` is a Marton coupling for `μ`, then
`h - ∫ y, h y ∂μ` has sub-Gaussian MGF with variance proxy
`‖WithLp.toLp 2 (mc.mixingMatrix *ᵥ c)‖₊ ^ 2 / 4`. -/
theorem MartonCoupling.hasSubgaussianMGF_sub_integral (mc : MartonCoupling μ)
    {h : (∀ i, α i) → ℝ} (hh : Measurable h) {c : Fin n → ℝ} (hbd : HasBoundedDifferences h c) :
    HasSubgaussianMGF (fun x ↦ h x - ∫ y, h y ∂μ)
      (‖WithLp.toLp 2 (mc.mixingMatrix *ᵥ c)‖₊ ^ 2 / 4) μ := by
  have : Nonempty (∀ i, α i) := nonempty_of_isProbabilityMeasure μ
  let M : ℝ := (∑ i : Fin n, c i) + |h (Classical.arbitrary (∀ i, α i))|
  have hM : ∀ x, |h x| ≤ M := hbd.abs_le_sum_add_abs _
  let I : ℝ := ∫ y, h y ∂μ
  have hI_abs : |I| ≤ M := (Real.norm_eq_abs _).symm ▸ (norm_integral_le_of_norm_le_const
    (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hM x))).trans_eq (by simp)
  have hint_exp (t : ℝ) : Integrable (fun x ↦ Real.exp (t * (h x - I))) μ :=
    integrable_exp_mul_of_mem_Icc (a := -(M + M)) (b := M + M) (hh.sub_const I).aemeasurable
      (ae_of_all _ fun x ↦ abs_le.mp ((abs_sub (h x) I).trans (add_le_add (hM x) hI_abs)))
  have hcoe : (((‖WithLp.toLp 2 (mc.mixingMatrix *ᵥ c)‖₊ ^ 2 / 4 : ℝ≥0) : ℝ)) =
      (∑ k : Fin n, (mc.mixingMatrix *ᵥ c) k ^ 2) / 4 := by
    simp only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat, coe_nnNorm,
      EuclideanSpace.real_norm_sq_eq]
  refine ⟨hint_exp, fun t ↦ ?_⟩
  rw [mgf, hcoe]
  let mgfAt (k : Fin (n + 1)) : ℝ :=
    ∫ p, Real.exp (t * (condExpAt mc h k p - I)) ∂(μ.map (splitPrefixProj α k.val))
  let S_at (m : ℕ) : ℝ := ∑ j : Fin n, if j.val < m then ((mc.mixingMatrix *ᵥ c) j / 2) ^ 2 else 0
  have hmgf_bound : ∀ k : Fin (n + 1), mgfAt k ≤ Real.exp (S_at k.val * t ^ 2 / 2) := by
    intro k; refine Fin.induction ?_ ?_ k
    · have h0 : mgfAt 0 = 1 := by
        dsimp only [mgfAt]
        have heq : (fun p : CoordPrefix α (0 : Fin (n + 1)).val ↦
            Real.exp (t * (condExpAt mc h 0 p - I))) = fun _ ↦ 1 :=
          funext fun p ↦ by rw [condExpAt_zero mc hh hM p]; simp [I]
        have hm0 : Measurable (splitPrefixProj α (0 : Fin (n + 1)).val) :=
          measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
        have : IsProbabilityMeasure (μ.map (splitPrefixProj α (0 : Fin (n + 1)).val)) :=
          (Measure.isProbabilityMeasure_map_iff hm0.aemeasurable).mpr inferInstance
        rw [heq, integral_const, probReal_univ, smul_eq_mul, mul_one]
      rw [h0]; simp [S_at]
    · intro k ih
      let condStep : Kernel (CoordPrefix α k.val) (α k) :=
        (mc.condSuffix k.castSucc).map fun s ↦ s ⟨k, le_rfl⟩
      have := mc.isMarkovKernel_condSuffix k.castSucc
      have : IsMarkovKernel condStep := Kernel.IsMarkovKernel.map _ (measurable_pi_apply _)
      have hHoef (p : CoordPrefix α k.val) :
          ∫ a, Real.exp (t * (condExpAt mc h k.succ (coordPrefixSnoc α k p a) -
              ∫ a', condExpAt mc h k.succ (coordPrefixSnoc α k p a') ∂(condStep p)))
            ∂(condStep p) ≤ Real.exp (((mc.mixingMatrix *ᵥ c) k / 2) ^ 2 * t ^ 2 / 2) :=
        (condStep p).integral_exp_mul_sub_integral_le_of_abs_sub_le
          ((stronglyMeasurable_condExpAt mc hh k.succ).measurable.comp
            ((measurable_coordPrefixSnoc α k).comp
              (measurable_const.prodMk measurable_id))).aemeasurable
          (fun a b ↦ abs_condExpAt_sub_le mc hbd hh k p a b) t
      have hpoint_ae : ∀ᵐ p ∂(μ.map (splitPrefixProj α k.val)),
          ∫ a, Real.exp (t * (condExpAt mc h k.succ (coordPrefixSnoc α k p a) - I)) ∂(condStep p) ≤
            Real.exp (((mc.mixingMatrix *ᵥ c) k / 2) ^ 2 * t ^ 2 / 2) *
              Real.exp (t * (condExpAt mc h k.castSucc p - I)) := by
        filter_upwards [condExpAt_tower_ae mc hh hM k] with p hp
        have hsplit :
            (fun a ↦ Real.exp (t * (condExpAt mc h k.succ (coordPrefixSnoc α k p a) - I))) =
            fun a ↦ Real.exp (t * (condExpAt mc h k.succ (coordPrefixSnoc α k p a) -
              condExpAt mc h k.castSucc p)) * Real.exp (t * (condExpAt mc h k.castSucc p - I)) := by
          funext a; rw [← Real.exp_add]; congr 1; ring
        rw [hsplit, integral_mul_const]
        exact mul_le_mul_of_nonneg_right (hp ▸ hHoef p) (Real.exp_nonneg _)
      have hf_prod_meas : Measurable (fun q : CoordPrefix α k.val × α k ↦
          Real.exp (t * (condExpAt mc h k.succ (coordPrefixSnoc α k q.1 q.2) - I))) :=
        ((((stronglyMeasurable_condExpAt mc hh k.succ).measurable.comp
          (measurable_coordPrefixSnoc α k)).sub_const I).const_mul t).exp
      have hbound_mul (p_val : ℝ) (hp_val : |p_val| ≤ M) :
          Real.exp (t * (p_val - I)) ≤ Real.exp (|t| * (M + M)) :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left
            ((abs_sub _ _).trans (add_le_add hp_val hI_abs)) (abs_nonneg t)))
      have hf_prod_int : Integrable (fun q : CoordPrefix α k.val × α k ↦
          Real.exp (t * (condExpAt mc h k.succ (coordPrefixSnoc α k q.1 q.2) - I)))
          ((μ.map (splitPrefixProj α k.val)) ⊗ₘ condStep) :=
        (integrable_const (Real.exp (|t| * (M + M)))).mono' hf_prod_meas.aestronglyMeasurable
          (ae_of_all _ fun q ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
            exact hbound_mul _ (abs_condExpAt_le mc hM k.succ _))
      have hR_int : Integrable (fun p ↦
          Real.exp (((mc.mixingMatrix *ᵥ c) k / 2) ^ 2 * t ^ 2 / 2) *
            Real.exp (t * (condExpAt mc h k.castSucc p - I))) (μ.map (splitPrefixProj α k.val)) :=
        (integrable_const (Real.exp (((mc.mixingMatrix *ᵥ c) k / 2) ^ 2 * t ^ 2 / 2) *
          Real.exp (|t| * (M + M)))).mono'
          (((((stronglyMeasurable_condExpAt mc hh k.castSucc).measurable.sub_const
            I).const_mul t).exp).const_mul _).aestronglyMeasurable
          (ae_of_all _ fun p ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left
              (hbound_mul _ (abs_condExpAt_le mc hM k.castSucc p)) (Real.exp_nonneg _))
      have hL_int : Integrable (fun p ↦ ∫ a, Real.exp
          (t * (condExpAt mc h k.succ (coordPrefixSnoc α k p a) - I)) ∂(condStep p))
          (μ.map (splitPrefixProj α k.val)) := by
        refine (integrable_const (Real.exp (|t| * (M + M)))).mono'
          hf_prod_meas.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable
          (ae_of_all _ fun p ↦ ?_)
        refine (norm_integral_le_of_norm_le_const (C := Real.exp (|t| * (M + M)))
          (ae_of_all _ fun a ↦ ?_)).trans (by rw [probReal_univ, mul_one])
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact hbound_mul _ (abs_condExpAt_le mc hM k.succ _)
      have hmgf_succ_eq : mgfAt k.succ =
          ∫ p, ∫ a, Real.exp (t * (condExpAt mc h k.succ (coordPrefixSnoc α k p a) - I))
            ∂(condStep p) ∂(μ.map (splitPrefixProj α k.val)) := by
        rw [← Measure.integral_compProd hf_prod_int, ← disintegrate_step mc k,
          integral_map (f := fun q : CoordPrefix α k.val × α k ↦
            Real.exp (t * (condExpAt mc h k.succ (coordPrefixSnoc α k q.1 q.2) - I)))
            (coordPrefixSuccEquiv α k).measurable.aemeasurable hf_prod_meas.aestronglyMeasurable]
        refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
        dsimp only
        rw [← coordPrefixSuccEquiv_symm_apply, (coordPrefixSuccEquiv α k).symm_apply_apply q]
      have hstep_le : mgfAt k.succ ≤
          Real.exp (((mc.mixingMatrix *ᵥ c) k / 2) ^ 2 * t ^ 2 / 2) * mgfAt k.castSucc :=
        hmgf_succ_eq ▸ (integral_mono_ae hL_int hR_int hpoint_ae).trans_eq (integral_const_mul _ _)
      have hsum_succ : S_at k.succ.val =
          ((mc.mixingMatrix *ᵥ c) k / 2) ^ 2 + S_at k.castSucc.val := by
        dsimp only [S_at]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
        simp only [Fin.val_succ, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte,
          Fin.val_castSucc, lt_self_iff_false, zero_add]
        congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : j.val ≠ k.val := Fin.val_ne_of_ne (Finset.mem_erase.mp hj).1
        simp only [Nat.lt_succ_iff_lt_or_eq, hne, or_false]
      calc mgfAt k.succ
          ≤ Real.exp (((mc.mixingMatrix *ᵥ c) k / 2) ^ 2 * t ^ 2 / 2) * mgfAt k.castSucc :=
            hstep_le
        _ ≤ Real.exp (((mc.mixingMatrix *ᵥ c) k / 2) ^ 2 * t ^ 2 / 2) *
              Real.exp (S_at k.castSucc.val * t ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _)
        _ = Real.exp (S_at k.succ.val * t ^ 2 / 2) := by
            rw [← Real.exp_add, hsum_succ]; congr 1; ring
  have hlast := hmgf_bound (Fin.last n)
  have hmgf_eq : mgfAt (Fin.last n) = ∫ x, Real.exp (t * (h x - I)) ∂μ := by
    dsimp only [mgfAt]; simp only [Fin.val_last]
    have hm_proj : Measurable (splitPrefixProj α n) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    rw [integral_map (f := fun p ↦ Real.exp (t * (condExpAt mc h (Fin.last n) p - I)))
      hm_proj.aemeasurable ((((stronglyMeasurable_condExpAt mc hh (Fin.last n)).measurable.sub_const
        I).const_mul t).exp).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [condExpAt_last])
  have hsum_full : S_at (Fin.last n).val = ∑ j : Fin n, ((mc.mixingMatrix *ᵥ c) j / 2) ^ 2 := by
    dsimp only [S_at]; rw [Fin.val_last]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> first | rfl | exact absurd j.isLt ‹_›
  rw [hmgf_eq, hsum_full] at hlast
  exact hlast.trans_eq (by
    congr 1; rw [Finset.sum_div]
    calc (∑ j : Fin n, ((mc.mixingMatrix *ᵥ c) j / 2) ^ 2) * t ^ 2 / 2
        = (∑ j : Fin n, (mc.mixingMatrix *ᵥ c) j ^ 2 / 4) * t ^ 2 / 2 := by
          congr 2; exact Finset.sum_congr rfl fun j _ ↦ by ring)

/-- Explicit centered moment-generating function bound under a Marton coupling:
`∫ x, exp (t * (h x - ∫ y, h y ∂μ)) ∂μ ≤ exp ((t ^ 2 / 8) * ∑ k, (mc.mixingMatrix *ᵥ c) k ^ 2)`. -/
theorem MartonCoupling.integral_exp_mul_sub_integral_le (mc : MartonCoupling μ)
    {h : (∀ i, α i) → ℝ} (hh : Measurable h) {c : Fin n → ℝ} (hbd : HasBoundedDifferences h c)
    (t : ℝ) :
    ∫ x, Real.exp (t * (h x - ∫ y, h y ∂μ)) ∂μ ≤
      Real.exp ((t ^ 2 / 8) * ∑ k : Fin n, (mc.mixingMatrix *ᵥ c) k ^ 2) := by
  have hmgf := (mc.hasSubgaussianMGF_sub_integral hh hbd).mgf_le t
  rw [mgf] at hmgf
  refine hmgf.trans_eq ?_
  congr 1
  simp only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat, coe_nnNorm,
    EuclideanSpace.real_norm_sq_eq]; ring

/-- **Paulin's McDiarmid concentration inequality** (Paulin 2015, Theorem 2.9): for `0 ≤ t`,
`μ.real {x | t ≤ |h x - ∫ y, h y ∂μ|} ≤ 2 * exp (-2 * t ^ 2 / ∑ k, (mc.mixingMatrix *ᵥ c) k ^ 2)`.
-/
theorem MartonCoupling.measureReal_abs_sub_integral_ge_le (mc : MartonCoupling μ)
    {h : (∀ i, α i) → ℝ} (hh : Measurable h) {c : Fin n → ℝ} (hbd : HasBoundedDifferences h c)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {x | t ≤ |h x - ∫ y, h y ∂μ|} ≤
      2 * Real.exp (-2 * t ^ 2 / ∑ k : Fin n, (mc.mixingMatrix *ᵥ c) k ^ 2) := by
  have hsubG := mc.hasSubgaussianMGF_sub_integral hh hbd
  have h1 := hsubG.measure_ge_le ht
  have h2 := hsubG.neg.measure_ge_le ht
  have hnorm : (2 * ((‖WithLp.toLp 2 (mc.mixingMatrix *ᵥ c)‖₊ ^ 2 / 4 : ℝ≥0) : ℝ)) =
      (1 / 2 : ℝ) * ∑ k : Fin n, (mc.mixingMatrix *ᵥ c) k ^ 2 := by
    simp only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat, coe_nnNorm,
      EuclideanSpace.real_norm_sq_eq]; ring
  have hexp_eq : -t ^ 2 / (2 * ((‖WithLp.toLp 2 (mc.mixingMatrix *ᵥ c)‖₊ ^ 2 / 4 : ℝ≥0) : ℝ)) =
      -2 * t ^ 2 / ∑ k : Fin n, (mc.mixingMatrix *ᵥ c) k ^ 2 := by
    rw [hnorm]; by_cases hsum : (∑ k : Fin n, (mc.mixingMatrix *ᵥ c) k ^ 2) = 0
    · simp [hsum]
    · field_simp [hsum]
  rw [hexp_eq] at h1 h2
  exact (TauCeti.measureReal_le_abs_le_add).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Sharp quarter-variance bound under a Marton coupling:
`Var[h; μ] ≤ (1 / 4) * ∑ k, (mc.mixingMatrix *ᵥ c) k ^ 2`. -/
theorem MartonCoupling.variance_le_div_four (mc : MartonCoupling μ)
    {h : (∀ i, α i) → ℝ} (hh : Measurable h) {c : Fin n → ℝ} (hbd : HasBoundedDifferences h c) :
    Var[h; μ] ≤ (1 / 4 : ℝ) * ∑ k : Fin n, (mc.mixingMatrix *ᵥ c) k ^ 2 := by
  have hsubG := mc.hasSubgaussianMGF_sub_integral hh hbd
  have hvar_sub : Var[fun x ↦ h x - ∫ y, h y ∂μ; μ] = Var[h; μ] := by
    rw [variance_eq_integral (hh.sub_const _).aemeasurable, variance_eq_integral hh.aemeasurable]
    have hmean_sub : μ[fun x ↦ h x - ∫ y, h y ∂μ] = 0 := by
      have : Nonempty (∀ i, α i) := nonempty_of_isProbabilityMeasure μ
      have hint : Integrable h μ := (integrable_const _).mono' hh.aestronglyMeasurable
        (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le
          (hbd.abs_le_sum_add_abs (Classical.arbitrary _) x))
      rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
        one_mul, sub_self]
    simp_rw [hmean_sub, sub_zero]
  rw [← hvar_sub]
  refine hsubG.variance_le.trans_eq ?_
  simp only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat, coe_nnNorm,
    EuclideanSpace.real_norm_sq_eq]; ring

/-- `L²` variance bound under a Marton coupling:
`Var[h; μ] ≤ ∑ k, (mc.mixingMatrix *ᵥ c) k ^ 2`. -/
theorem MartonCoupling.variance_le (mc : MartonCoupling μ)
    {h : (∀ i, α i) → ℝ} (hh : Measurable h) {c : Fin n → ℝ} (hbd : HasBoundedDifferences h c) :
    Var[h; μ] ≤ ∑ k : Fin n, (mc.mixingMatrix *ᵥ c) k ^ 2 := by
  have hnn : 0 ≤ ∑ k : Fin n, (mc.mixingMatrix *ᵥ c) k ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  linarith [mc.variance_le_div_four hh hbd]

/-- Partition-based Paulin concentration inequality (Paulin 2015, Definition 2.3 and Theorem 2.9):
given a coordinate partition `part : Fin n → Fin m` and a Marton coupling `mc` on the block-grouped
measure, `h` concentrates with block-summed vector `C = blockBoundSum part c`. -/
theorem MartonCoupling.measureReal_abs_sub_integral_ge_le_partition {m : ℕ} {part : Fin n → Fin m}
    (mc : MartonCoupling (μ.map (coordPartitionEquiv α part)))
    {h : (∀ i, α i) → ℝ} (hh : Measurable h) {c : Fin n → ℝ} (hbd : HasBoundedDifferences h c)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {x | t ≤ |h x - ∫ y, h y ∂μ|} ≤
      2 * Real.exp (-2 * t ^ 2 / ∑ b : Fin m, (mc.mixingMatrix *ᵥ blockBoundSum part c) b ^ 2) := by
  let φ := coordPartitionEquiv α part
  have hm_comp : Measurable (fun u : ∀ b : Fin m, BlockSlice α part b ↦ h (φ.symm u)) :=
    hh.comp φ.symm.measurable
  have htail := mc.measureReal_abs_sub_integral_ge_le hm_comp hbd.coordPartition ht
  have hint_eq : ∫ u, h (φ.symm u) ∂(μ.map φ) = ∫ y, h y ∂μ := by
    rw [integral_map (f := fun u ↦ h (φ.symm u)) φ.measurable.aemeasurable
      hm_comp.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp)
  have hmeas_set : MeasurableSet {u : ∀ b : Fin m, BlockSlice α part b |
      t ≤ |h (φ.symm u) - ∫ u', h (φ.symm u') ∂(μ.map φ)|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hm_comp.sub_const _))
  rw [Measure.real, Measure.map_apply φ.measurable hmeas_set] at htail
  rwa [show φ ⁻¹' {u | t ≤ |h (φ.symm u) - ∫ u', h (φ.symm u') ∂(μ.map φ)|} =
    {x | t ≤ |h x - ∫ y, h y ∂μ|} from by ext x; simp [hint_eq]] at htail

/-- Partition-based `L²` variance bound under a Marton coupling. -/
theorem MartonCoupling.variance_le_partition {m : ℕ} {part : Fin n → Fin m}
    (mc : MartonCoupling (μ.map (coordPartitionEquiv α part)))
    {h : (∀ i, α i) → ℝ} (hh : Measurable h) {c : Fin n → ℝ} (hbd : HasBoundedDifferences h c) :
    Var[h; μ] ≤ ∑ b : Fin m, (mc.mixingMatrix *ᵥ blockBoundSum part c) b ^ 2 := by
  let φ := coordPartitionEquiv α part
  have hm_comp : Measurable (fun u : ∀ b : Fin m, BlockSlice α part b ↦ h (φ.symm u)) :=
    hh.comp φ.symm.measurable
  have hvar := mc.variance_le hm_comp hbd.coordPartition
  have hid_var : Var[fun u ↦ h (φ.symm u); μ.map φ] = Var[h; μ] := by
    rw [variance_eq_integral hm_comp.aemeasurable, variance_eq_integral hh.aemeasurable]
    have hint_eq : (μ.map φ)[fun u ↦ h (φ.symm u)] = μ[h] := by
      rw [integral_map (f := fun u ↦ h (φ.symm u)) φ.measurable.aemeasurable
        hm_comp.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp)
    rw [hint_eq, integral_map (f := fun u ↦ (h (φ.symm u) - μ[h]) ^ 2)
      φ.measurable.aemeasurable ((hm_comp.sub_const _).pow_const 2).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp)
  rw [← hid_var]; exact hvar

omit [IsProbabilityMeasure μ] in
private lemma opNorm_sq_blockBoundSum_le {s : ℕ} (hn : 0 < n) {γ : ℝ} (hγ1 : 1 ≤ γ)
    (hs : 0 < s) (mc : MartonCoupling (μ.map (coordPartitionEquiv α (uniformBlockPart hs))))
    (hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) mc.mixingMatrix‖ ≤ γ) (B : ℝ) :
    ∑ b : Fin (uniformBlockCount n s),
        (mc.mixingMatrix *ᵥ blockBoundSum (uniformBlockPart hs) (fun _ ↦ B / n)) b ^ 2 ≤
      γ ^ 2 * B ^ 2 * s / n := by
  let C : Fin (uniformBlockCount n s) → ℝ := blockBoundSum (uniformBlockPart hs) (fun _ ↦ B / n)
  have hv : ‖WithLp.toLp 2 (mc.mixingMatrix *ᵥ C)‖ ≤ γ * ‖WithLp.toLp 2 C‖ := by
    rw [← Matrix.toEuclideanCLM_toLp]
    exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) mc.mixingMatrix).le_opNorm (WithLp.toLp 2 C)).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))).mpr hv
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hsq
  simp only [Real.norm_eq_abs, sq_abs] at hsq
  exact hsq.trans ((mul_le_mul_of_nonneg_left (sum_sq_blockBoundSum_const_le hs hn B)
    (sq_nonneg _)).trans_eq (by ring))

/-- Variance bound for a `(γ, s)`-Martonizable process on `∀ i : Fin n, α i` with uniform
bounded-differences constant `B / n`: `Var[h; μ] ≤ γ ^ 2 * B ^ 2 * s / n`. -/
theorem variance_le_of_isUniformBlockMartonizable (hn : 0 < n) {γ : ℝ} {s : ℕ}
    (hM : IsUniformBlockMartonizable μ γ s) {h : (∀ i, α i) → ℝ} (hh : Measurable h)
    {B : ℝ} (hbd : HasBoundedDifferences h (fun _ ↦ B / n)) : Var[h; μ] ≤ γ ^ 2 * B ^ 2 * s / n :=
  let ⟨hγ1, hs, mc, hnorm⟩ := hM
  (mc.variance_le_partition hh hbd).trans (opNorm_sq_blockBoundSum_le hn hγ1 hs mc hnorm B)

/-- Tail concentration bound for a `(γ, s)`-Martonizable process with uniform bounded-differences
constant `B / n`. -/
theorem measureReal_abs_sub_integral_ge_le_of_isUniformBlockMartonizable (hn : 0 < n) {γ : ℝ}
    {s : ℕ} (hM : IsUniformBlockMartonizable μ γ s) {h : (∀ i, α i) → ℝ} (hh : Measurable h)
    {B : ℝ} (hbd : HasBoundedDifferences h (fun _ ↦ B / n)) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {x | t ≤ |h x - ∫ y, h y ∂μ|} ≤ 2 * Real.exp (-2 * n * t ^ 2 / (γ ^ 2 * B ^ 2 * s)) := by
  obtain ⟨hγ1, hs, mc, hnorm⟩ := hM
  have : Nonempty (∀ i, α i) := nonempty_of_isProbabilityMeasure μ
  have hB : 0 ≤ B := (div_nonneg_iff.mp (hbd.nonneg ⟨0, hn⟩)).elim (fun h ↦ h.1)
    (fun h ↦ by linarith [show (0 : ℝ) < n from Nat.cast_pos.mpr hn])
  have hpart := mc.measureReal_abs_sub_integral_ge_le_partition hh hbd ht
  have hsum_le := opNorm_sq_blockBoundSum_le hn hγ1 hs mc hnorm B
  let C : Fin (uniformBlockCount n s) → ℝ := blockBoundSum (uniformBlockPart hs) (fun _ ↦ B / n)
  by_cases hB0 : B = 0
  · subst hB0
    have hzero : ∑ b, (mc.mixingMatrix *ᵥ C) b ^ 2 = 0 :=
      le_antisymm (hsum_le.trans_eq (by simp)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    simp only [sq, mul_zero, zero_mul, div_zero, Real.exp_zero, mul_one]
    exact hpart.trans_eq (by rw [hzero, div_zero, Real.exp_zero, mul_one])
  · refine hpart.trans ?_
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    let b₀ : Fin (uniformBlockCount n s) := uniformBlockPart hs ⟨0, hn⟩
    have hC_nn (b : Fin (uniformBlockCount n s)) : 0 ≤ C b :=
      blockBoundSum_nonneg _ (fun _ ↦ by positivity) b
    have hCb0 : B / n ≤ C b₀ := Finset.single_le_sum
      (f := fun _ : {i : Fin n // uniformBlockPart hs i = b₀} ↦ B / n)
      (fun _ _ ↦ by positivity) (Finset.mem_univ ⟨⟨0, hn⟩, rfl⟩)
    have hMC_pos : 0 < (mc.mixingMatrix *ᵥ C) b₀ := by
      have hdiag_le : mc.mixingMatrix b₀ b₀ * C b₀ ≤ (mc.mixingMatrix *ᵥ C) b₀ := by
        rw [Matrix.mulVec, dotProduct]
        exact Finset.single_le_sum (f := fun j ↦ mc.mixingMatrix b₀ j * C j)
          (fun j _ ↦ mul_nonneg (mc.mixingMatrix_nonneg _ _) (hC_nn j)) (Finset.mem_univ b₀)
      rw [mc.mixingMatrix_diag b₀, one_mul] at hdiag_le; linarith [div_pos hBpos hnpos]
    have hvpos : 0 < ∑ b : Fin (uniformBlockCount n s), (mc.mixingMatrix *ᵥ C) b ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_pos hMC_pos) (Finset.single_le_sum
        (f := fun b ↦ (mc.mixingMatrix *ᵥ C) b ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b₀))
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have h1 : -2 * t ^ 2 / ∑ b, (mc.mixingMatrix *ᵥ C) b ^ 2 ≤
        -2 * t ^ 2 * (γ ^ 2 * B ^ 2 * s / n)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_left ((inv_le_inv₀ (by positivity) hvpos).mpr hsum_le)
        (by nlinarith [sq_nonneg t])
    refine h1.trans_eq ?_; field_simp [hnpos.ne']

end CoreMarton
end Concentration

/-! ### 4. Nontrivial Witnesses: Product Measures, Dependent Bool Chain, and Counterexample -/

section Witnesses

private lemma toEuclideanCLM_one_norm_le {m : ℕ} :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin m) (Fin m) ℝ)‖ ≤ 1 := by
  have heq : Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin m) (Fin m) ℝ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) := by ext x i; simp
  rw [heq]; exact ContinuousLinearMap.norm_id_le

/-- Every finite independent product measure `Measure.pi ν` on measurable-equality spaces is
`(1, 1)`-Martonizable. -/
theorem isUniformBlockMartonizable_pi_one_one {n : ℕ} {α : Fin n → Type u}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableEq (α i)]
    (ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)] :
    IsUniformBlockMartonizable (Measure.pi ν) 1 1 := by
  refine ⟨le_rfl, Nat.one_pos, ?_⟩
  let part := uniformBlockPart (n := n) (s := 1) Nat.one_pos
  let φ := coordPartitionEquiv α part
  have hinj : Function.Injective part := fun i j hij ↦
    Fin.ext (by simpa [part] using congrArg Fin.val hij)
  have hsurj : Function.Surjective part := fun b ↦
    ⟨⟨b.val, by simpa [uniformBlockCount] using b.isLt⟩, Fin.ext (by simp [part])⟩
  let e : Fin n ≃ Fin (uniformBlockCount n 1) := Equiv.ofBijective part ⟨hinj, hsurj⟩
  let μ_block : ∀ b : Fin (uniformBlockCount n 1), Measure (BlockSlice α part b) := fun b ↦
    Measure.pi fun i : {i : Fin n // part i = b} ↦ ν i.val
  have : ∀ b, IsProbabilityMeasure (μ_block b) := fun _ ↦ inferInstance
  let ψ (i : Fin n) : α i ≃ᵐ BlockSlice α part (part i) :=
    { toFun := fun a j ↦ castByEq (hinj j.property) a
      invFun := fun u ↦ u ⟨i, rfl⟩
      left_inv := fun a ↦ by simp [castByEq]
      right_inv := fun u ↦ funext fun ⟨j, hj⟩ ↦ by obtain rfl : j = i := hinj hj; rfl
      measurable_toFun := measurable_pi_iff.mpr fun ⟨j, hj⟩ ↦ by
        obtain rfl : j = i := hinj hj; exact measurable_id
      measurable_invFun := measurable_pi_apply _ }
  have hmap_eq : (Measure.pi ν).map φ = Measure.pi μ_block := by
    symm; refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply φ.measurable (MeasurableSet.univ_pi hs)]
    have hpre_eq : φ ⁻¹' Set.univ.pi s = Set.univ.pi (fun i ↦ ψ i ⁻¹' s (part i)) := by
      ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
      refine ⟨fun h i ↦ ?_, fun h b ↦ ?_⟩
      · convert h (part i) using 2; funext ⟨j, hj⟩; obtain rfl : j = i := hinj hj; rfl
      · obtain ⟨i, rfl⟩ := hsurj b
        convert h i using 2; funext ⟨j, hj⟩; obtain rfl : j = i := hinj hj; rfl
    rw [hpre_eq, Measure.pi_pi]
    refine Fintype.prod_equiv e (fun i ↦ ν i (ψ i ⁻¹' s (part i))) (fun b ↦ μ_block b (s b))
      fun i ↦ ?_
    have mp_ψ : MeasurePreserving (ψ i) (ν i) (μ_block (part i)) := by
      refine ⟨(ψ i).measurable, ?_⟩; symm; refine Measure.pi_eq fun t _ ↦ ?_
      rw [Measure.map_apply (ψ i).measurable (MeasurableSet.univ_pi ‹_›)]
      have hpre_t : ψ i ⁻¹' Set.univ.pi t = t ⟨i, rfl⟩ := by
        ext a; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
        refine ⟨fun h ↦ by simpa [ψ, castByEq] using h ⟨i, rfl⟩, fun ha ⟨j, hj⟩ ↦ ?_⟩
        obtain rfl : j = i := hinj hj; simpa [ψ, castByEq] using ha
      let _ : Unique {j : Fin n // part j = part i} :=
        ⟨⟨⟨i, rfl⟩⟩, fun ⟨j, hj⟩ ↦ Subtype.ext (hinj hj)⟩
      rw [hpre_t]
      exact (Fintype.prod_unique fun j : {j : Fin n // part j = part i} ↦ ν j.val (t j)).symm
    change (ν i) (ψ i ⁻¹' s (part i)) = (μ_block (part i)) (s (part i))
    rw [← mp_ψ.map_eq, Measure.map_apply (ψ i).measurable (hs (part i))]
  have : ∀ b : Fin (uniformBlockCount n 1), MeasurableEq (BlockSlice α part b) := fun b ↦
    let i := e.symm b; have hi : part i = b := e.apply_symm_apply b
    { measurableSet_diagonal := by
        have hdiag : Set.diagonal (BlockSlice α part b) =
            {q : BlockSlice α part b × BlockSlice α part b | q.1 ⟨i, hi⟩ = q.2 ⟨i, hi⟩} := by
          ext q; simp only [Set.mem_diagonal_iff, Set.mem_ofPred_eq]
          refine ⟨fun h ↦ congrFun h _, fun h ↦ funext fun ⟨j, hj⟩ ↦ ?_⟩
          obtain rfl : j = i := hinj (hj.trans hi.symm); exact h
        rw [hdiag]
        exact measurableSet_eq_fun (Measurable.comp (measurable_pi_apply _) measurable_fst)
          (Measurable.comp (measurable_pi_apply _) measurable_snd) }
  rw [hmap_eq]; exact ⟨MartonCoupling.ofPi μ_block, toEuclideanCLM_one_norm_le⟩

private def stickyBoolInit : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

private def stickyBoolKernel : Kernel Bool Bool :=
  Kernel.ofFunOfCountable fun a ↦ bernoulliMeasure true false
    (if a then ⟨3 / 4, by norm_num, by norm_num⟩ else ⟨1 / 4, by norm_num, by norm_num⟩)

private instance : IsProbabilityMeasure stickyBoolInit := by dsimp [stickyBoolInit]; infer_instance

private instance : IsMarkovKernel stickyBoolKernel :=
  ⟨fun a ↦ by dsimp [stickyBoolKernel, Kernel.ofFunOfCountable]; split_ifs <;> infer_instance⟩

private lemma stickyBoolKernel_singleton (a x : Bool) :
    stickyBoolKernel a {x} = if a = x then (3 / 4 : ℝ≥0∞) else (1 / 4 : ℝ≥0∞) := by
  have hv (p : unitInterval) (c : ℝ) (hp : (p : ℝ) = c / 4) (q : ℝ≥0∞)
      (hq : ENNReal.ofReal c / 4 = q) : unitInterval.toNNReal p • (1 : ℝ≥0∞) = q := by
    rw [← ENNReal.coe_one, ← ENNReal.coe_smul, smul_eq_mul, mul_one,
      ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, hp,
      ENNReal.ofReal_div_of_pos (by norm_num), show (ENNReal.ofReal 4 : ℝ≥0∞) = 4 by norm_num]
    exact hq
  have hd (y : Bool) : (Measure.dirac y) {x} = if y = x then 1 else 0 := by
    by_cases h : y = x <;> simp [h]
  dsimp [stickyBoolKernel, Kernel.ofFunOfCountable]
  cases a <;> cases x <;>
    simp only [bernoulliMeasure_def, add_apply, smul_apply, hd, Bool.true_eq_false,
      Bool.false_eq_true, ↓reduceIte, smul_zero, add_zero, zero_add]
  · refine hv _ 3 ?_ _ ?_ <;> norm_num [unitInterval.coe_symm_eq]
  · refine hv _ 1 ?_ _ ?_ <;> norm_num [unitInterval.coe_symm_eq]
  · refine hv _ 1 ?_ _ ?_ <;> norm_num [unitInterval.coe_symm_eq]
  · refine hv _ 3 ?_ _ ?_ <;> norm_num [unitInterval.coe_symm_eq]

/-- Two-step sticky symmetric Bernoulli chain on `Fin 2 → Bool` with marginal `1/2`,
transition probabilities `(true ↦ true) = 3/4` and `(false ↦ false) = 3/4`. -/
def stickyBoolTwoMeasure : Measure (Fin 2 → Bool) :=
  (stickyBoolInit ⊗ₘ stickyBoolKernel).map fun p : Bool × Bool ↦ ![p.1, p.2]

private lemma stickyBoolTwoMeasure_prob : IsProbabilityMeasure stickyBoolTwoMeasure :=
  (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).mpr inferInstance

private def stickyBoolCondSuffix :
    ∀ k : Fin 3, Kernel (CoordPrefix (fun _ : Fin 2 ↦ Bool) k.val)
      (CoordSuffix (fun _ : Fin 2 ↦ Bool) k.val)
  | ⟨0, _⟩ => Kernel.const _ (stickyBoolTwoMeasure.map (splitSuffixProj _ 0))
  | ⟨1, _⟩ => (stickyBoolKernel.map fun b _ ↦ b).comap
      (fun p ↦ p ⟨0, Nat.zero_lt_one⟩) (measurable_pi_apply _)
  | ⟨2, _⟩ => Kernel.const _ (stickyBoolTwoMeasure.map (splitSuffixProj _ 2))

private lemma stickyBoolCondSuffix_markov (k : Fin 3) :
    IsMarkovKernel (stickyBoolCondSuffix k) := by
  have := stickyBoolTwoMeasure_prob
  rcases k with ⟨_ | _ | _ | k, hk⟩
  · exact ⟨fun _ ↦ (Measure.isProbabilityMeasure_map_iff
      (Measurable.of_discrete).aemeasurable).mpr inferInstance⟩
  · have : IsMarkovKernel (stickyBoolKernel.map fun (b : Bool) (_ : {j : Fin 2 // 1 ≤
      j.val}) ↦ b) :=
      Kernel.IsMarkovKernel.map _ Measurable.of_discrete
    dsimp [stickyBoolCondSuffix]; exact Kernel.IsMarkovKernel.comap _ _
  · exact ⟨fun _ ↦ (Measure.isProbabilityMeasure_map_iff
      (Measurable.of_discrete).aemeasurable).mpr inferInstance⟩
  · omega

private def stickyBoolPairCoupling (a b : Bool) : Measure (Bool × Bool) :=
  if a = b then (stickyBoolKernel a).diagonalCoupling
  else (1 / 4 : ℝ≥0∞) • Measure.dirac (true, true) + (1 / 4 : ℝ≥0∞) • Measure.dirac (false, false) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (a, b)

private lemma stickyBoolPairCoupling_isCoupling (a b : Bool) :
    TauCeti.IsCoupling (stickyBoolPairCoupling a b) (stickyBoolKernel a) (stickyBoolKernel b) := by
  by_cases hab : a = b
  · subst hab; simp [stickyBoolPairCoupling, Measure.isCoupling_diagonalCoupling]
  · have hq : (4⁻¹ : ℝ≥0∞) + 2⁻¹ = 3 / 4 :=
      (ENNReal.toReal_eq_toReal_iff' (by norm_num) (ENNReal.div_ne_top (by norm_num)
        (by norm_num))).mp (by norm_num [ENNReal.toReal_add, ENNReal.toReal_inv])
    refine ⟨Measure.ext_of_singleton fun x ↦ ?_, Measure.ext_of_singleton fun y ↦ ?_⟩
    · rw [Measure.fst_apply (measurableSet_singleton _), stickyBoolKernel_singleton]
      rcases a with _ | _ <;> rcases b with _ | _ <;> (try exact absurd rfl hab) <;>
        rcases x with _ | _
      · simpa [stickyBoolPairCoupling] using hq
      · simp [stickyBoolPairCoupling]
      · simp [stickyBoolPairCoupling]
      · simpa [stickyBoolPairCoupling] using hq
    · rw [Measure.snd_apply (measurableSet_singleton _), stickyBoolKernel_singleton]
      rcases a with _ | _ <;> rcases b with _ | _ <;> (try exact absurd rfl hab) <;>
        rcases y with _ | _
      · simp [stickyBoolPairCoupling]
      · simpa [stickyBoolPairCoupling] using hq
      · simpa [stickyBoolPairCoupling] using hq
      · simp [stickyBoolPairCoupling]

/-- Nontrivial dependent `MartonCoupling` on `stickyBoolTwoMeasure` with strictly positive
off-diagonal entry `mixingMatrix 0 1 = 1 / 2`. -/
def stickyBoolTwoMartonCoupling : MartonCoupling stickyBoolTwoMeasure where
  condSuffix := stickyBoolCondSuffix
  isMarkovKernel_condSuffix := stickyBoolCondSuffix_markov
  disintegrate k := by
    have := stickyBoolTwoMeasure_prob; have := stickyBoolCondSuffix_markov k
    refine Measure.ext_of_singleton fun ⟨p, s⟩ ↦ ?_
    rw [show ({(p, s)} : Set _) = {p} ×ˢ {s} from by ext ⟨u, v⟩; simp,
      Measure.compProd_apply_prod (measurableSet_singleton p) (measurableSet_singleton s),
      Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac]
    rcases k with ⟨_ | _ | _ | k, hk⟩
    · have _ : Subsingleton (CoordPrefix (fun _ : Fin 2 ↦ Bool) 0) :=
        ⟨fun _ _ ↦ funext fun ⟨_, hi⟩ ↦ False.elim (Nat.not_lt_zero _ hi)⟩
      dsimp [stickyBoolCondSuffix]
      rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
        Measure.map_apply Measurable.of_discrete (measurableSet_singleton p),
        show (splitPrefixProj (fun _ : Fin 2 ↦ Bool) 0) ⁻¹' {p} = Set.univ by
          ext x; simp [Subsingleton.elim (splitPrefixProj _ 0 x) p],
        measure_univ, one_mul, Measure.map_apply Measurable.of_discrete (measurableSet_singleton s)]
      congr 1; ext x; simp [Subsingleton.elim (splitPrefixProj _ 0 x) p]
    · let a := p ⟨0, Nat.zero_lt_one⟩; let b := s ⟨1, le_rfl⟩
      have hfin0 : ∀ (j : Fin 2), j.val < 1 → j = 0 := fun j _ ↦ Fin.ext (by simp; omega)
      have hfin1 : ∀ (j : Fin 2), 1 ≤ j.val → j = 1 :=
        fun j _ ↦ Fin.ext (by have := j.isLt; simp; omega)
      have hpre1 : (coordSplitEquiv (fun _ : Fin 2 ↦ Bool) 1) ⁻¹' ({p} ×ˢ {s}) = {![a, b]} := by
        ext x; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
          coordSplitEquiv_apply, funext_iff, Fin.forall_fin_two]
        exact ⟨fun ⟨hp, hs⟩ ↦ ⟨hp ⟨0, Nat.zero_lt_one⟩, hs ⟨1, le_rfl⟩⟩,
          fun ⟨h0, h1⟩ ↦ ⟨fun ⟨j, hj⟩ ↦ hfin0 j hj ▸ h0, fun ⟨j, hj⟩ ↦ hfin1 j hj ▸ h1⟩⟩
      have hm1 : stickyBoolCondSuffix ⟨1, hk⟩ p {s} = stickyBoolKernel a {b} := by
        dsimp [stickyBoolCondSuffix]
        rw [Kernel.map_apply stickyBoolKernel (Measurable.of_discrete : Measurable fun b _ ↦ b),
          Measure.map_apply (Measurable.of_discrete : Measurable fun b _ ↦ b)
            (measurableSet_singleton s)]
        congr 1; ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
        exact ⟨fun h ↦ h ⟨1, le_rfl⟩, fun hy ⟨j, hj⟩ ↦ hfin1 j hj ▸ hy⟩
      have hm2 : (stickyBoolTwoMeasure.map (splitPrefixProj _ 1)) {p} = stickyBoolInit {a} := by
        rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton p),
          show (splitPrefixProj (fun _ : Fin 2 ↦ Bool) 1) ⁻¹' {p} = {x | x 0 = a} from by
            ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff,
              Set.mem_ofPred_eq, funext_iff]
            exact ⟨fun h ↦ h ⟨0, Nat.zero_lt_one⟩, fun h ⟨j, hj⟩ ↦ hfin0 j hj ▸ h⟩,
          stickyBoolTwoMeasure, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
          show (fun r : Bool × Bool ↦ ![r.1, r.2]) ⁻¹' {x : Fin 2 → Bool | x 0 = a} =
            {a} ×ˢ Set.univ by ext ⟨u, v⟩; simp,
          Measure.compProd_apply_prod (measurableSet_singleton a) MeasurableSet.univ,
          Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, measure_univ,
          smul_eq_mul, mul_one]
      rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, hpre1, hm1, hm2,
        stickyBoolTwoMeasure, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
        show (fun r : Bool × Bool ↦ ![r.1, r.2]) ⁻¹' {![a, b]} = {a} ×ˢ {b} by
          ext ⟨u, v⟩; simp [funext_iff, Fin.forall_fin_two],
        Measure.compProd_apply_prod (measurableSet_singleton a) (measurableSet_singleton b),
        Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm]
    · have _ : Subsingleton (CoordSuffix (fun _ : Fin 2 ↦ Bool) 2) :=
        ⟨fun _ _ ↦ funext fun ⟨j, hj⟩ ↦ False.elim (by have := j.isLt; omega)⟩
      dsimp [stickyBoolCondSuffix]
      rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
        Measure.map_apply Measurable.of_discrete (measurableSet_singleton s),
        show (splitSuffixProj (fun _ : Fin 2 ↦ Bool) 2) ⁻¹' {s} = Set.univ by
          ext x; simp [Subsingleton.elim (splitSuffixProj _ 2 x) s],
        measure_univ, Measure.map_apply Measurable.of_discrete (measurableSet_singleton p), mul_one]
      congr 1; ext x; simp [Subsingleton.elim (splitSuffixProj _ 2 x) s]
    · omega
  mixingMatrix := Matrix.of fun i j : Fin 2 ↦
    if i = j then 1 else if i = 0 ∧ j = 1 then 1 / 2 else 0
  mixingMatrix_nonneg i j := by fin_cases i <;> fin_cases j <;> simp
  mixingMatrix_diag i := by fin_cases i <;> simp
  mixingMatrix_lower i j hij := by fin_cases i <;> fin_cases j <;> simp_all
  coupling_exists k p a b := by
    rcases k with ⟨_ | _ | k, hk⟩
    · let φ₁ : Bool → CoordSuffix (fun _ : Fin 2 ↦ Bool) 1 := fun y _ ↦ y
      let ϖ := (stickyBoolPairCoupling a b).map (Prod.map φ₁ φ₁)
      have hc := stickyBoolPairCoupling_isCoupling a b
      have hcs (x : Bool) : stickyBoolCondSuffix (⟨0, hk⟩ : Fin 2).succ
          (coordPrefixSnoc _ ⟨0, hk⟩ p x) = (stickyBoolKernel x).map φ₁ := by
        dsimp [stickyBoolCondSuffix]
        rw [Kernel.map_apply stickyBoolKernel (Measurable.of_discrete : Measurable fun b _ ↦ b),
          show coordPrefixSnoc (fun _ : Fin 2 ↦ Bool) 0 p x ⟨0, Nat.zero_lt_one⟩ = x by simp]
      refine ⟨ϖ, ⟨?_, ?_⟩, fun j hkj ↦ ?_⟩
      · rw [hcs a, Measure.fst, Measure.map_map measurable_fst Measurable.of_discrete]
        change (stickyBoolPairCoupling a b).map (φ₁ ∘ Prod.fst) = (stickyBoolKernel a).map φ₁
        rw [← Measure.map_map Measurable.of_discrete measurable_fst, ← Measure.fst, hc.fst_eq]
      · rw [hcs b, Measure.snd, Measure.map_map measurable_snd Measurable.of_discrete]
        change (stickyBoolPairCoupling a b).map (φ₁ ∘ Prod.snd) = (stickyBoolKernel b).map φ₁
        rw [← Measure.map_map Measurable.of_discrete measurable_snd, ← Measure.snd, hc.snd_eq]
      · obtain rfl : j = 1 := Fin.ext (by have := j.isLt; omega)
        simp only [ϖ, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
          show (Prod.map φ₁ φ₁) ⁻¹' {q | q.1 ⟨1, le_rfl⟩ ≠ q.2 ⟨1, le_rfl⟩} =
            {r : Bool × Bool | r.1 ≠ r.2} by ext r; simp [φ₁]]
        by_cases hab : a = b
        · simp only [stickyBoolPairCoupling, hab, ↓reduceIte,
            Measure.diagonalCoupling_apply (stickyBoolKernel b) MeasurableSet.of_discrete,
            show {y : Bool | (y, y) ∈ {r : Bool × Bool | r.1 ≠ r.2}} = ∅ by ext y; simp,
            measure_empty]
          exact bot_le
        · simp only [stickyBoolPairCoupling, hab, ↓reduceIte, add_apply, smul_apply,
            Measure.dirac_apply' _ (MeasurableSet.of_discrete : MeasurableSet {r : Bool × Bool |
              r.1 ≠ r.2}), Set.mem_ofPred_eq, ne_eq, not_true_eq_false,
            Set.indicator_of_notMem, smul_eq_mul, mul_zero, zero_add, Set.indicator_of_mem,
            not_false_eq_true, Pi.one_apply, Matrix.of_apply, show (⟨0, hk⟩ : Fin 2) = 0 from rfl,
            Fin.zero_ne_one, and_self]
          exact (ENNReal.toReal_le_toReal (by simp) (by simp)).mp
            (by norm_num [ENNReal.toReal_ofReal])
    · have := (stickyBoolCondSuffix_markov 2).isProbabilityMeasure (coordPrefixSnoc _ ⟨1, hk⟩ p a)
      have := (stickyBoolCondSuffix_markov 2).isProbabilityMeasure (coordPrefixSnoc _ ⟨1, hk⟩ p b)
      refine ⟨(stickyBoolCondSuffix 2 (coordPrefixSnoc _ ⟨1, hk⟩ p a)).prod
          (stickyBoolCondSuffix 2 (coordPrefixSnoc _ ⟨1, hk⟩ p b)),
        ⟨Measure.fst_prod, Measure.snd_prod⟩, fun j hkj ↦ by fin_cases j <;> simp at hkj⟩
    · omega

/-- Positive nontrivial dependent witness: there exists a `MartonCoupling` on a nontrivial
`Fin 2 → Bool` probability measure whose mixing matrix has strictly positive off-diagonal entry
`0 < mc.mixingMatrix 0 1` and operator norm bounded below `2`. -/
theorem exists_nontrivial_martonCoupling_with_offdiag_pos :
    Nontrivial (Fin 2 → Bool) ∧
      ∃ (μ : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure μ) (mc : MartonCoupling μ),
        0 < mc.mixingMatrix 0 1 ∧ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) mc.mixingMatrix‖ ≤ 2 := by
  have : IsProbabilityMeasure stickyBoolTwoMeasure := stickyBoolTwoMeasure_prob
  refine ⟨inferInstance, stickyBoolTwoMeasure, this, stickyBoolTwoMartonCoupling, ?_, ?_⟩
  · dsimp [stickyBoolTwoMartonCoupling]; norm_num
  · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _)), mul_pow,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hM0 : (stickyBoolTwoMartonCoupling.mixingMatrix *ᵥ v.ofLp) 0 =
        v 0 + (1 / 2 : ℝ) * v 1 := by
      dsimp [stickyBoolTwoMartonCoupling]; simp [Matrix.mulVec, dotProduct]
    have hM1 : (stickyBoolTwoMartonCoupling.mixingMatrix *ᵥ v.ofLp) 1 = v 1 := by
      dsimp [stickyBoolTwoMartonCoupling]; simp [Matrix.mulVec, dotProduct]
    simp only [Fin.sum_univ_two, Matrix.ofLp_toEuclideanCLM, Fin.isValue, hM0, hM1]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (2 * v 0 - v 1)]

/-- Negative witness: the unbounded linear sum on `Fin 2 → ℝ` fails `HasBoundedDifferences` for
every constant tuple `c : Fin 2 → ℝ`. -/
theorem exists_not_hamming_bounded_differences :
    Nontrivial (Fin 2 → ℝ) ∧
      ∃ f : (Fin 2 → ℝ) → ℝ, ∀ c : Fin 2 → ℝ, ¬ HasBoundedDifferences f c := by
  refine ⟨inferInstance, fun x ↦ x 0 + x 1, fun c hbd ↦ ?_⟩
  let r : ℝ := |c 0| + 1
  have hdiff := (hasBoundedDifferences_iff.mp hbd) 0 ![r, 0] ![0, 0] fun j hj ↦ by
    fin_cases j <;> simp_all
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    add_zero, sub_zero] at hdiff
  rw [abs_of_nonneg (by positivity : 0 ≤ r)] at hdiff; linarith [le_abs_self (c 0)]

end Witnesses
end ProbabilityTheory
