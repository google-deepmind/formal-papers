/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Data.Finsupp.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.LiminfLimsup

/-!
# `ℓ¹`-Block Stabilization and Dyadic Rademacher Bessel Inequality

This module develops two reusable tools for dual-space sequences in real normed spaces, proved
unconditionally under standard Lean axioms:

- **`ℓ¹`-normalized block sequences** (`PaperLib.NormedSpace.L1BlockSeq`), block composition and
  subsequences, their asymptotic evaluation seminorm (`PaperLib.NormedSpace.L1BlockSeq.asympNorm`),
  and the diagonal stabilization theorem (`PaperLib.NormedSpace.exists_stabilized_l1BlockSeq`)
  producing a block sequence whose asymptotic norm is invariant under passage to further
  `ℓ¹`-normalized block subsequences.
- **Dyadic Rademacher functions** (`PaperLib.NormedSpace.rademacher`), their discrete orthogonality
  on `Finset.range (2 ^ k)` (`PaperLib.NormedSpace.sum_rademacher_mul`), the finite Bessel
  inequality (`PaperLib.NormedSpace.sum_rademacher_avg_sq_le`), and the dyadic Rademacher block
  subsequence (`PaperLib.NormedSpace.radBlockSeq`).

## Main definitions

* `PaperLib.NormedSpace.L1BlockSeq`: `ℓ¹`-normalized sequences of finitely supported real vectors
  with strictly increasing supports.
* `PaperLib.NormedSpace.L1BlockSeq.idBlock`, `PaperLib.NormedSpace.L1BlockSeq.compose`,
  `PaperLib.NormedSpace.L1BlockSeq.shift`: identity block sequence, associative block composition,
  and tail shift of `ℓ¹`-normalized block sequences.
* `PaperLib.NormedSpace.L1BlockSeq.IsSubseq`: block-subsequence preorder via composition.
* `PaperLib.NormedSpace.L1BlockSeq.evalBlock`, `PaperLib.NormedSpace.L1BlockSeq.asympNorm`:
  realized dual block sequence in `StrongDual ℝ E` and its asymptotic unit-ball evaluation norm.
* `PaperLib.NormedSpace.rademacher`, `PaperLib.NormedSpace.radBlockSeq`: dyadic Rademacher
  functions `r_i(t) = (-1)^{bit_i(t)}` and associated dyadic Rademacher block sequences.

## Main results

* `PaperLib.NormedSpace.L1BlockSeq.compose_assoc`,
  `PaperLib.NormedSpace.L1BlockSeq.isSubseq_refl`,
  `PaperLib.NormedSpace.L1BlockSeq.isSubseq_trans`: algebraic laws for block composition and
  subsequences.
* `PaperLib.NormedSpace.L1BlockSeq.norm_evalBlock_le_one`,
  `PaperLib.NormedSpace.L1BlockSeq.evalBlock_compose`,
  `PaperLib.NormedSpace.L1BlockSeq.asympNorm_shift`,
  `PaperLib.NormedSpace.L1BlockSeq.asympNorm_mono`: operator norm bounds, composition law,
  shift invariance, and monotonicity of the asymptotic evaluation norm.
* `PaperLib.NormedSpace.exists_stabilized_l1BlockSeq`: every unit-bounded dual sequence admits an
  `ℓ¹`-normalized block sequence whose asymptotic norm is invariant under all block subsequences.
* `PaperLib.NormedSpace.sum_rademacher_mul`, `PaperLib.NormedSpace.sum_rademacher_avg_sq_le`,
  `PaperLib.NormedSpace.evalBlock_radBlockSeq`: discrete orthogonality, finite Bessel inequality,
  and block-evaluation formula for dyadic Rademacher functions.

## References

* [F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*][Albiac_Kalton_2016] (2016),
  Springer, Ch. 1, Ch. 6, Ch. 10, ISBN 3-319-31557-9.
* [T. Hytönen, J. van Neerven, M. Veraar, and L. Weis, *Analysis in Banach
  spaces*][Hytonen_VanNeerven_Veraar_Wies_2016] (2016), Springer Cham, Ch. 6,
  doi:10.1007/978-3-319-48520-1, ISBN 978-3-319-48520-1.

## Tags

block sequence, asymptotic norm, Rademacher functions, Bessel inequality, normed space
-/

open Filter

universe v

namespace PaperLib.NormedSpace

public section

/-- An `ℓ¹`-normalized block sequence of finitely supported real vectors with strictly increasing
supports. -/
@[ext]
structure L1BlockSeq where
  /-- The `k`-th finitely supported coefficient vector. -/
  coeff : ℕ → (ℕ →₀ ℝ)
  /-- Each block is `ℓ¹`-normalized. -/
  l1_eq_one : ∀ k, (coeff k).support.sum (fun n ↦ |coeff k n|) = 1
  /-- Supports strictly increase from block `k` to block `k + 1`. -/
  supp_lt : ∀ k, ∀ i ∈ (coeff k).support, ∀ j ∈ (coeff (k + 1)).support, i < j

/-- Every block in an `ℓ¹`-normalized block sequence has nonempty support. -/
theorem L1BlockSeq.support_nonempty (b : L1BlockSeq) (k : ℕ) :
    (b.coeff k).support.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h1 := b.l1_eq_one k
  rw [h, Finset.sum_empty] at h1
  norm_num at h1

/-- Supports of blocks in `b` strictly increase along arbitrary pairs `k₁ < k₂`. -/
theorem L1BlockSeq.supp_lt_of_lt (b : L1BlockSeq) {k₁ k₂ : ℕ} (hk : k₁ < k₂) :
    ∀ i ∈ (b.coeff k₁).support, ∀ j ∈ (b.coeff k₂).support, i < j := by
  induction k₂ with
  | zero => omega
  | succ k₂ ih =>
    intro i hi j hj
    by_cases h : k₁ = k₂
    · subst h; exact b.supp_lt k₁ i hi j hj
    · obtain ⟨m, hm⟩ := b.support_nonempty k₂
      exact (ih (by omega) i hi m hm).trans (b.supp_lt k₂ m hm j hj)

/-- Distinct blocks of an `ℓ¹`-normalized block sequence have disjoint supports. -/
theorem L1BlockSeq.disjoint_support (b : L1BlockSeq) {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (b.coeff k₁).support (b.coeff k₂).support := by
  rw [Finset.disjoint_left]
  intro n hn₁ hn₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact lt_irrefl n (b.supp_lt_of_lt hlt n hn₁ n hn₂)
  · exact lt_irrefl n (b.supp_lt_of_lt hgt n hn₂ n hn₁)

/-- Every index in the support of the `k`-th block is at least `k`. -/
theorem L1BlockSeq.le_of_mem_support (b : L1BlockSeq) (k : ℕ) {i : ℕ}
    (hi : i ∈ (b.coeff k).support) : k ≤ i := by
  induction k generalizing i with
  | zero => exact Nat.zero_le i
  | succ k ih =>
    obtain ⟨m, hm⟩ := b.support_nonempty k
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hm) (b.supp_lt k m hm i hi))

/-- The identity `ℓ¹`-normalized block sequence with `k`-th block `Finsupp.single k 1`. -/
noncomputable def L1BlockSeq.idBlock : L1BlockSeq where
  coeff k := Finsupp.single k 1
  l1_eq_one k := by simp
  supp_lt k i hi j hj := by
    rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hi hj
    split_ifs at hi hj <;> first | omega | simp_all

/-- Coefficient formula for `L1BlockSeq.idBlock`. -/
@[simp]
theorem L1BlockSeq.idBlock_coeff (k : ℕ) : L1BlockSeq.idBlock.coeff k = Finsupp.single k 1 := by
  rfl

instance : Nonempty L1BlockSeq := ⟨L1BlockSeq.idBlock⟩

private lemma L1BlockSeq.compose_coeff_apply (b c : L1BlockSeq) (k n : ℕ) :
    ((c.coeff k).support.sum fun j ↦ c.coeff k j • b.coeff j) n =
      (c.coeff k).support.sum fun j ↦ c.coeff k j * b.coeff j n := by
  rw [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [smul_apply, smul_eq_mul]

private lemma L1BlockSeq.compose_sum_eq_mul (b c : L1BlockSeq) {k j n : ℕ}
    (hj : j ∈ (c.coeff k).support) (hn : n ∈ (b.coeff j).support) :
    ((c.coeff k).support.sum fun j' ↦ c.coeff k j' • b.coeff j') n =
      c.coeff k j * b.coeff j n := by
  rw [L1BlockSeq.compose_coeff_apply]
  refine Finset.sum_eq_single j ?_ (fun h ↦ (h hj).elim)
  intro j' _ hne
  have hnot : n ∉ (b.coeff j').support :=
    Finset.disjoint_left.mp (b.disjoint_support hne.symm) hn
  rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]

private lemma L1BlockSeq.compose_support (b c : L1BlockSeq) (k : ℕ) :
    ((c.coeff k).support.sum fun j ↦ c.coeff k j • b.coeff j).support =
      (c.coeff k).support.biUnion fun j ↦ (b.coeff j).support := by
  ext n
  rw [Finsupp.mem_support_iff, Finset.mem_biUnion]
  constructor
  · intro hne
    rw [L1BlockSeq.compose_coeff_apply] at hne
    by_contra hall
    push Not at hall
    apply hne
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have h0 : b.coeff j n = 0 := Finsupp.notMem_support_iff.mp (hall j hj)
    rw [h0, mul_zero]
  · rintro ⟨j, hjc, hjb⟩
    rw [L1BlockSeq.compose_sum_eq_mul b c hjc hjb]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hjc) (Finsupp.mem_support_iff.mp hjb)

/-- Composition of `ℓ¹`-normalized block sequences: forming block combinations `c` of `b`. -/
noncomputable def L1BlockSeq.compose (b c : L1BlockSeq) : L1BlockSeq where
  coeff k := (c.coeff k).support.sum fun j ↦ c.coeff k j • b.coeff j
  l1_eq_one k := by
    rw [L1BlockSeq.compose_support]
    have hdisj : Set.PairwiseDisjoint (↑(c.coeff k).support : Set ℕ)
        (fun j ↦ (b.coeff j).support) :=
      fun j₁ _ j₂ _ hne ↦ b.disjoint_support hne
    rw [Finset.sum_biUnion hdisj]
    have hterm : ∀ j ∈ (c.coeff k).support,
        (b.coeff j).support.sum (fun n ↦
          |((c.coeff k).support.sum fun j' ↦ c.coeff k j' • b.coeff j') n|) = |c.coeff k j| := by
      intro j hj
      have hinner : ∀ n ∈ (b.coeff j).support,
          |((c.coeff k).support.sum fun j' ↦ c.coeff k j' • b.coeff j') n| =
            |c.coeff k j| * |b.coeff j n| := fun n hn ↦ by
        rw [L1BlockSeq.compose_sum_eq_mul b c hj hn, abs_mul]
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, b.l1_eq_one j, mul_one]
    rw [Finset.sum_congr rfl hterm, c.l1_eq_one k]
  supp_lt k i hi j hj := by
    rw [L1BlockSeq.compose_support, Finset.mem_biUnion] at hi hj
    obtain ⟨i', hi'c, hii'⟩ := hi
    obtain ⟨j', hj'c, hjj'⟩ := hj
    exact b.supp_lt_of_lt (c.supp_lt k i' hi'c j' hj'c) i hii' j hjj'

/-- Coefficient formula for the composition `b.compose c`. -/
theorem L1BlockSeq.compose_coeff (b c : L1BlockSeq) (k : ℕ) :
    (b.compose c).coeff k = (c.coeff k).support.sum fun j ↦ c.coeff k j • b.coeff j := by
  rfl

/-- The support of the `k`-th block of `b.compose c` is the disjoint union of the supports of
`b.coeff j` over `j ∈ (c.coeff k).support`. -/
theorem L1BlockSeq.compose_coeff_support (b c : L1BlockSeq) (k : ℕ) :
    ((b.compose c).coeff k).support = (c.coeff k).support.biUnion fun j ↦ (b.coeff j).support :=
  L1BlockSeq.compose_support b c k

/-- On `j ∈ (c.coeff k).support` and `n ∈ (b.coeff j).support`, the `n`-th coordinate of
`(b.compose c).coeff k` factors as `c.coeff k j * b.coeff j n`. -/
theorem L1BlockSeq.compose_coeff_eq_mul (b c : L1BlockSeq) {k j n : ℕ}
    (hj : j ∈ (c.coeff k).support) (hn : n ∈ (b.coeff j).support) :
    (b.compose c).coeff k n = c.coeff k j * b.coeff j n :=
  L1BlockSeq.compose_sum_eq_mul b c hj hn

/-- Associativity of block composition. -/
theorem L1BlockSeq.compose_assoc (b c d : L1BlockSeq) :
    (b.compose c).compose d = b.compose (c.compose d) := by
  ext k n
  change ((d.coeff k).support.sum fun i ↦ d.coeff k i • (b.compose c).coeff i) n =
    (((c.compose d).coeff k).support.sum fun j ↦ (c.compose d).coeff k j • b.coeff j) n
  rw [L1BlockSeq.compose_coeff_apply, L1BlockSeq.compose_coeff_apply]
  change (d.coeff k).support.sum (fun i ↦ d.coeff k i *
      ((c.coeff i).support.sum fun j ↦ c.coeff i j • b.coeff j) n) = _
  simp_rw [L1BlockSeq.compose_coeff_apply, Finset.mul_sum]
  rw [L1BlockSeq.compose_coeff_support c d k,
    Finset.sum_biUnion (fun i₁ _ i₂ _ hne ↦ c.disjoint_support hne)]
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  rw [L1BlockSeq.compose_coeff_eq_mul c d hi hj, mul_assoc]

/-- `b'` is an `ℓ¹`-normalized block subsequence of `b`. -/
def L1BlockSeq.IsSubseq (b' b : L1BlockSeq) : Prop :=
  ∃ c : L1BlockSeq, b' = b.compose c

/-- Definitional characterization of `L1BlockSeq.IsSubseq`. -/
theorem L1BlockSeq.isSubseq_iff {b' b : L1BlockSeq} :
    b'.IsSubseq b ↔ ∃ c : L1BlockSeq, b' = b.compose c := by
  rfl

/-- Reflexivity of the block-subsequence relation. -/
theorem L1BlockSeq.isSubseq_refl (b : L1BlockSeq) : b.IsSubseq b := by
  refine ⟨L1BlockSeq.idBlock, ?_⟩
  ext k
  simp [L1BlockSeq.compose, L1BlockSeq.idBlock]

/-- Transitivity of the block-subsequence relation. -/
theorem L1BlockSeq.isSubseq_trans {b₁ b₂ b₃ : L1BlockSeq}
    (h₁₂ : b₁.IsSubseq b₂) (h₂₃ : b₂.IsSubseq b₃) : b₁.IsSubseq b₃ := by
  rcases h₁₂ with ⟨d, rfl⟩
  rcases h₂₃ with ⟨c, rfl⟩
  exact ⟨c.compose d, L1BlockSeq.compose_assoc b₃ c d⟩

/-- Tail shift of an `ℓ¹`-normalized block sequence by `m` indices. -/
noncomputable def L1BlockSeq.shift (b : L1BlockSeq) (m : ℕ) : L1BlockSeq where
  coeff k := b.coeff (m + k)
  l1_eq_one k := b.l1_eq_one (m + k)
  supp_lt k i hi j hj := b.supp_lt (m + k) i hi j hj

/-- Coefficient formula for `L1BlockSeq.shift`. -/
@[simp]
theorem L1BlockSeq.shift_coeff (b : L1BlockSeq) (m k : ℕ) :
    (b.shift m).coeff k = b.coeff (m + k) := by
  rfl

/-- Shifting preserves the block-subsequence relation. -/
theorem L1BlockSeq.shift_isSubseq_shift {b' b : L1BlockSeq} (h : b'.IsSubseq b) (m : ℕ) :
    (b'.shift m).IsSubseq (b.shift m) := by
  rcases h with ⟨c, rfl⟩
  let c' : ℕ → (ℕ →₀ ℝ) := fun k ↦ (c.coeff (m + k)).comapDomain (fun r ↦ m + r)
    (fun _ _ _ _ h ↦ by dsimp at h; omega)
  have hc'_supp : ∀ k, (c' k).support =
      (c.coeff (m + k)).support.image (fun j ↦ j - m) := by
    intro k
    ext r
    simp only [c', Finsupp.mem_support_iff, Finset.mem_image]
    constructor
    · intro hr
      exact ⟨m + r, hr, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      have hmj : m ≤ j := (Nat.le_add_right m k).trans
        (c.le_of_mem_support (m + k) (Finsupp.mem_support_iff.mpr hj))
      change c.coeff (m + k) (m + (j - m)) ≠ 0
      rwa [Nat.add_sub_cancel' hmj]
  have hc'_inj : ∀ k, Set.InjOn (fun j ↦ j - m) (↑(c.coeff (m + k)).support : Set ℕ) := by
    intro k j₁ hj₁ j₂ hj₂ heq
    dsimp at heq
    have h1 : m ≤ j₁ := (Nat.le_add_right m k).trans (c.le_of_mem_support (m + k) hj₁)
    have h2 : m ≤ j₂ := (Nat.le_add_right m k).trans (c.le_of_mem_support (m + k) hj₂)
    omega
  have hc'_l1 : ∀ k, (c' k).support.sum (fun r ↦ |c' k r|) = 1 := by
    intro k
    rw [hc'_supp k, Finset.sum_image (hc'_inj k)]
    have hcongr : ∀ j ∈ (c.coeff (m + k)).support, |c' k (j - m)| = |c.coeff (m + k) j| := by
      intro j hj
      have hmj : m ≤ j := (Nat.le_add_right m k).trans (c.le_of_mem_support (m + k) hj)
      change |c.coeff (m + k) (m + (j - m))| = _
      rw [Nat.add_sub_cancel' hmj]
    rw [Finset.sum_congr rfl hcongr, c.l1_eq_one (m + k)]
  have hc'_lt : ∀ k, ∀ r₁ ∈ (c' k).support, ∀ r₂ ∈ (c' (k + 1)).support, r₁ < r₂ := by
    intro k r₁ hr₁ r₂ hr₂
    rw [hc'_supp] at hr₁ hr₂
    obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hr₁
    obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp hr₂
    have h1 : m ≤ j₁ := (Nat.le_add_right m k).trans (c.le_of_mem_support (m + k) hj₁)
    have hlt : j₁ < j₂ := c.supp_lt (m + k) j₁ hj₁ j₂ hj₂
    omega
  refine ⟨⟨c', hc'_l1, hc'_lt⟩, ?_⟩
  ext k n
  change ((c.coeff (m + k)).support.sum fun j ↦ c.coeff (m + k) j • b.coeff j) n =
    ((c' k).support.sum fun r ↦ c' k r • b.coeff (m + r)) n
  rw [L1BlockSeq.compose_coeff_apply]
  rw [FunLike.coe_sum, Finset.sum_apply]
  simp only [smul_apply, smul_eq_mul]
  rw [hc'_supp k, Finset.sum_image (hc'_inj k)]
  refine (Finset.sum_congr rfl fun j hj ↦ ?_).symm
  have hmj : m ≤ j := (Nat.le_add_right m k).trans (c.le_of_mem_support (m + k) hj)
  change c.coeff (m + k) (m + (j - m)) * b.coeff (m + (j - m)) n = _
  rw [Nat.add_sub_cancel' hmj]

section EvalAndStabilization

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Realization of an `ℓ¹`-normalized block sequence `b` on a dual sequence `u`. -/
noncomputable def L1BlockSeq.evalBlock
    (u : ℕ → StrongDual ℝ E) (b : L1BlockSeq) (k : ℕ) : StrongDual ℝ E :=
  (b.coeff k).support.sum fun n ↦ b.coeff k n • u n

/-- Evaluation formula for `L1BlockSeq.evalBlock`. -/
theorem L1BlockSeq.evalBlock_apply
    (u : ℕ → StrongDual ℝ E) (b : L1BlockSeq) (k : ℕ) (x : E) :
    b.evalBlock u k x = (b.coeff k).support.sum fun n ↦ b.coeff k n * u n x := by
  simp [L1BlockSeq.evalBlock, smul_eq_mul]

/-- Every block of a unit-bounded dual sequence has operator norm at most `1`. -/
theorem L1BlockSeq.norm_evalBlock_le_one
    {u : ℕ → StrongDual ℝ E} (hu : ∀ n, ‖u n‖ ≤ 1) (b : L1BlockSeq) (k : ℕ) :
    ‖b.evalBlock u k‖ ≤ 1 := by
  calc
    ‖b.evalBlock u k‖ ≤ (b.coeff k).support.sum fun n ↦ ‖b.coeff k n • u n‖ := norm_sum_le _ _
    _ = (b.coeff k).support.sum fun n ↦ |b.coeff k n| * ‖u n‖ := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs]
    _ ≤ (b.coeff k).support.sum fun n ↦ |b.coeff k n| * 1 := by
      refine Finset.sum_le_sum fun n _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (hu n) (abs_nonneg _)
    _ = 1 := by simpa using b.l1_eq_one k

/-- Associativity of block evaluation under block composition. -/
theorem L1BlockSeq.evalBlock_compose
    (u : ℕ → StrongDual ℝ E) (b c : L1BlockSeq) (k : ℕ) :
    (b.compose c).evalBlock u k =
      (c.coeff k).support.sum fun j ↦ c.coeff k j • b.evalBlock u j := by
  ext x
  rw [L1BlockSeq.evalBlock_apply, FunLike.coe_sum, Finset.sum_apply,
    L1BlockSeq.compose_coeff_support b c k,
    Finset.sum_biUnion (fun j₁ _ j₂ _ hne ↦ b.disjoint_support hne)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [smul_apply, smul_eq_mul, L1BlockSeq.evalBlock_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [L1BlockSeq.compose_coeff_eq_mul b c hj hn, mul_assoc]

/-- Asymptotic evaluation norm `sup_{x ∈ B_E} limsup_{k → ∞} |(evalBlock u b k) x|`. -/
noncomputable def L1BlockSeq.asympNorm
    (u : ℕ → StrongDual ℝ E) (b : L1BlockSeq) : ℝ :=
  sSup (Set.range fun x : Metric.closedBall (0 : E) 1 ↦
    Filter.limsup (fun k ↦ |b.evalBlock u k x.val|) atTop)

/-- Definitional unfolding of `L1BlockSeq.asympNorm`. -/
theorem L1BlockSeq.asympNorm_def
    (u : ℕ → StrongDual ℝ E) (b : L1BlockSeq) :
    b.asympNorm u = sSup (Set.range fun x : Metric.closedBall (0 : E) 1 ↦
      Filter.limsup (fun k ↦ |b.evalBlock u k x.val|) atTop) := by
  rfl

/-- Pointwise unit-ball bound for `L1BlockSeq.evalBlock`. -/
theorem L1BlockSeq.abs_evalBlock_le_one
    {u : ℕ → StrongDual ℝ E} (hu : ∀ n, ‖u n‖ ≤ 1) (b : L1BlockSeq) (k : ℕ)
    {x : E} (hx : x ∈ Metric.closedBall (0 : E) 1) :
    |b.evalBlock u k x| ≤ 1 := by
  have hx' : ‖x‖ ≤ 1 := by
    have h := Metric.mem_closedBall.mp hx
    rwa [dist_zero_right] at h
  calc
    |b.evalBlock u k x| = ‖b.evalBlock u k x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖b.evalBlock u k‖ * ‖x‖ := (b.evalBlock u k).le_opNorm x
    _ ≤ 1 * 1 := mul_le_mul (b.norm_evalBlock_le_one hu k) hx' (norm_nonneg x) zero_le_one
    _ = 1 := one_mul 1

/-- Upper bound `limsup |evalBlock u b k x| ≤ 1` on the closed unit ball. -/
theorem L1BlockSeq.limsup_abs_evalBlock_le_one
    {u : ℕ → StrongDual ℝ E} (hu : ∀ n, ‖u n‖ ≤ 1) (b : L1BlockSeq)
    (x : Metric.closedBall (0 : E) 1) :
    Filter.limsup (fun k ↦ |b.evalBlock u k x.val|) atTop ≤ 1 := by
  refine Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_le atTop (fun k ↦ abs_nonneg _))
    (Filter.Eventually.of_forall fun k ↦ b.abs_evalBlock_le_one hu k x.property)

/-- Nonnegativity `0 ≤ limsup |evalBlock u b k x|` on the closed unit ball. -/
theorem L1BlockSeq.limsup_abs_evalBlock_nonneg
    {u : ℕ → StrongDual ℝ E} (hu : ∀ n, ‖u n‖ ≤ 1) (b : L1BlockSeq)
    (x : Metric.closedBall (0 : E) 1) :
    0 ≤ Filter.limsup (fun k ↦ |b.evalBlock u k x.val|) atTop := by
  refine Filter.le_limsup_of_le
    (Filter.isBoundedUnder_of ⟨1, fun k ↦ b.abs_evalBlock_le_one hu k x.property⟩) ?_
  intro b' hb'
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hb'
  exact le_trans (abs_nonneg _) (hN N le_rfl)

/-- Nonnegativity of `L1BlockSeq.asympNorm`. -/
theorem L1BlockSeq.asympNorm_nonneg
    {u : ℕ → StrongDual ℝ E} (hu : ∀ n, ‖u n‖ ≤ 1) (b : L1BlockSeq) :
    0 ≤ b.asympNorm u := by
  have hbdd : BddAbove (Set.range fun x : Metric.closedBall (0 : E) 1 ↦
      Filter.limsup (fun k ↦ |b.evalBlock u k x.val|) atTop) :=
    ⟨1, by rintro _ ⟨x, rfl⟩; exact b.limsup_abs_evalBlock_le_one hu x⟩
  exact le_trans (b.limsup_abs_evalBlock_nonneg hu ⟨0, by simp⟩)
    (le_csSup hbdd ⟨⟨0, by simp⟩, rfl⟩)

/-- Shifting an `ℓ¹`-normalized block sequence leaves its asymptotic evaluation norm unchanged. -/
theorem L1BlockSeq.asympNorm_shift
    (u : ℕ → StrongDual ℝ E) (b : L1BlockSeq) (m : ℕ) :
    (b.shift m).asympNorm u = b.asympNorm u := by
  have hlim_eq : ∀ x : Metric.closedBall (0 : E) 1,
      Filter.limsup (fun k ↦ |(b.shift m).evalBlock u k x.val|) atTop =
        Filter.limsup (fun k ↦ |b.evalBlock u k x.val|) atTop := by
    intro x
    have hfun : (fun k ↦ |(b.shift m).evalBlock u k x.val|) =
        (fun k ↦ |b.evalBlock u (k + m) x.val|) := by
      funext k
      simp [L1BlockSeq.shift, L1BlockSeq.evalBlock, Nat.add_comm]
    rw [hfun]
    exact Filter.limsup_nat_add (f := fun k ↦ |b.evalBlock u k x.val|) m
  unfold L1BlockSeq.asympNorm
  congr 1
  ext y
  simp only [Set.mem_range]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨x, (hlim_eq x).symm⟩
  · rintro ⟨x, rfl⟩; exact ⟨x, hlim_eq x⟩

/-- Passage to an `ℓ¹`-normalized block subsequence does not increase the asymptotic evaluation
norm. -/
theorem L1BlockSeq.asympNorm_mono
    {u : ℕ → StrongDual ℝ E} (hu : ∀ n, ‖u n‖ ≤ 1) {b' b : L1BlockSeq} (h : b'.IsSubseq b) :
    b'.asympNorm u ≤ b.asympNorm u := by
  rcases h with ⟨c, rfl⟩
  have hbdd : BddAbove (Set.range fun x : Metric.closedBall (0 : E) 1 ↦
      Filter.limsup (fun k ↦ |b.evalBlock u k x.val|) atTop) :=
    ⟨1, by rintro _ ⟨x, rfl⟩; exact b.limsup_abs_evalBlock_le_one hu x⟩
  refine csSup_le ⟨_, ⟨⟨0, by simp⟩, rfl⟩⟩ ?_
  rintro _ ⟨x, rfl⟩
  refine le_trans ?_ (le_csSup hbdd ⟨x, rfl⟩)
  set L := Filter.limsup (fun j ↦ |b.evalBlock u j x.val|) atTop
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev : ∀ᶠ j in atTop, |b.evalBlock u j x.val| < L + ε :=
    Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right L hε)
      (Filter.isBoundedUnder_of ⟨1, fun j ↦ b.abs_evalBlock_le_one hu j x.property⟩)
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp hev
  refine Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_le atTop (fun k ↦ abs_nonneg _)) ?_
  rw [Filter.eventually_atTop]
  refine ⟨J, fun k hk ↦ ?_⟩
  rw [L1BlockSeq.evalBlock_compose, FunLike.coe_sum, Finset.sum_apply]
  calc
    |(c.coeff k).support.sum fun j ↦ (c.coeff k j • b.evalBlock u j) x.val|
        ≤ (c.coeff k).support.sum fun j ↦ |(c.coeff k j • b.evalBlock u j) x.val| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = (c.coeff k).support.sum fun j ↦ |c.coeff k j| * |b.evalBlock u j x.val| := by
      refine Finset.sum_congr rfl fun j _ ↦ by simp [abs_mul]
    _ ≤ (c.coeff k).support.sum fun j ↦ |c.coeff k j| * (L + ε) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjJ : J ≤ j := hk.trans (c.le_of_mem_support k hj)
      exact mul_le_mul_of_nonneg_left (hJ j hjJ).le (abs_nonneg _)
    _ = L + ε := by rw [← Finset.sum_mul, c.l1_eq_one k, one_mul]

/-- **Asymptotic-Norm Stabilization Theorem**: every unit-bounded sequence `u` in `StrongDual ℝ E`
admits an `ℓ¹`-normalized block sequence `d` whose asymptotic evaluation norm is invariant under
passage to any further `ℓ¹`-normalized block subsequence `w` of `d`. -/
theorem exists_stabilized_l1BlockSeq
    (u : ℕ → StrongDual ℝ E) (hu : ∀ n, ‖u n‖ ≤ 1) :
    ∃ d : L1BlockSeq, ∀ w : L1BlockSeq, w.IsSubseq d → w.asympNorm u = d.asympNorm u := by
  -- Step 1: Define the infimum `α(b)` over all block subsequences of `b` and inductively pick
  -- near-minimizing block subsequences `bSeq (m + 1) = (bSeq m).compose (stepC m (bSeq m))`.
  let α : L1BlockSeq → ℝ :=
    fun b ↦ sInf {t : ℝ | ∃ b' : L1BlockSeq, b'.IsSubseq b ∧ t = b'.asympNorm u}
  have hα_bdd : ∀ b, BddBelow {t : ℝ | ∃ b' : L1BlockSeq, b'.IsSubseq b ∧ t = b'.asympNorm u} := by
    intro b; refine ⟨0, ?_⟩; rintro _ ⟨b', -, rfl⟩; exact b'.asympNorm_nonneg hu
  have hα_ne : ∀ b, {t : ℝ | ∃ b' : L1BlockSeq, b'.IsSubseq b ∧ t = b'.asympNorm u}.Nonempty :=
    fun b ↦ ⟨b.asympNorm u, b, b.isSubseq_refl, rfl⟩
  have hstep_ex : ∀ (m : ℕ) (b : L1BlockSeq),
      ∃ c : L1BlockSeq, (b.compose c).asympNorm u ≤ α b + 1 / ((m : ℝ) + 1) := by
    intro m b
    have hlt : α b < α b + 1 / ((m : ℝ) + 1) := lt_add_of_pos_right _ (by positivity)
    obtain ⟨t, ⟨b', ⟨c, rfl⟩, rfl⟩, ht⟩ := exists_lt_of_csInf_lt (hα_ne b) hlt
    exact ⟨c, ht.le⟩
  let stepC : ℕ → L1BlockSeq → L1BlockSeq := fun m b ↦ (hstep_ex m b).choose
  have hstepC : ∀ (m : ℕ) (b : L1BlockSeq),
      (b.compose (stepC m b)).asympNorm u ≤ α b + 1 / ((m : ℝ) + 1) :=
    fun m b ↦ (hstep_ex m b).choose_spec
  let bSeq : ℕ → L1BlockSeq := Nat.rec L1BlockSeq.idBlock (fun m prev ↦ prev.compose (stepC m prev))
  have hbSeq_succ : ∀ m, bSeq (m + 1) = (bSeq m).compose (stepC m (bSeq m)) := fun _ ↦ rfl
  -- Step 2: Record the iterated transition compositions `bSeq (m + k) = (bSeq m).compose ...`.
  let compStep : ℕ → ℕ → L1BlockSeq := fun m k ↦
    Nat.rec L1BlockSeq.idBlock (fun r prev ↦ prev.compose (stepC (m + r) (bSeq (m + r)))) k
  have hcompStep : ∀ m k, bSeq (m + k) = (bSeq m).compose (compStep m k) := by
    intro m k
    induction k with
    | zero =>
      simp only [Nat.add_zero, compStep]
      ext j
      simp [L1BlockSeq.compose, L1BlockSeq.idBlock]
    | succ k ih =>
      change bSeq (m + k + 1) =
        (bSeq m).compose ((compStep m k).compose (stepC (m + k) (bSeq (m + k))))
      rw [hbSeq_succ (m + k), ih, L1BlockSeq.compose_assoc]
  -- Step 3: Form the diagonal block sequence `d` and show each tail `d.shift m₀` is a block
  -- subsequence of `bSeq m₀`.
  let d : L1BlockSeq :=
    { coeff := fun m ↦ (bSeq m).coeff m
      l1_eq_one := fun m ↦ (bSeq m).l1_eq_one m
      supp_lt := fun m i hi j hj ↦ by
        rw [hbSeq_succ m, L1BlockSeq.compose_coeff_support, Finset.mem_biUnion] at hj
        obtain ⟨j', hj'c, hjj'⟩ := hj
        have hm_lt : m < j' := lt_of_lt_of_le (Nat.lt_succ_self m)
          ((stepC m (bSeq m)).le_of_mem_support (m + 1) hj'c)
        exact (bSeq m).supp_lt_of_lt hm_lt i hi j hjj' }
  have hd_shift_sub : ∀ m₀, (d.shift m₀).IsSubseq (bSeq m₀) := by
    intro m₀
    let c : ℕ → (ℕ →₀ ℝ) := fun k ↦ (compStep m₀ k).coeff (m₀ + k)
    have hc_l1 : ∀ k, (c k).support.sum (fun j ↦ |c k j|) = 1 :=
      fun k ↦ (compStep m₀ k).l1_eq_one (m₀ + k)
    have hc_lt : ∀ k, ∀ j₁ ∈ (c k).support, ∀ j₂ ∈ (c (k + 1)).support, j₁ < j₂ := by
      intro k j₁ hj₁ j₂ hj₂
      obtain ⟨a₁, ha₁⟩ := (bSeq m₀).support_nonempty j₁
      obtain ⟨a₂, ha₂⟩ := (bSeq m₀).support_nonempty j₂
      have ha₁_d : a₁ ∈ (d.coeff (m₀ + k)).support := by
        change a₁ ∈ ((bSeq (m₀ + k)).coeff (m₀ + k)).support
        rw [hcompStep m₀ k, L1BlockSeq.compose_coeff_support, Finset.mem_biUnion]
        exact ⟨j₁, hj₁, ha₁⟩
      have ha₂_d : a₂ ∈ (d.coeff (m₀ + k + 1)).support := by
        change a₂ ∈ ((bSeq (m₀ + (k + 1))).coeff (m₀ + (k + 1))).support
        rw [hcompStep m₀ (k + 1), L1BlockSeq.compose_coeff_support, Finset.mem_biUnion]
        exact ⟨j₂, hj₂, ha₂⟩
      have hlt_a : a₁ < a₂ := d.supp_lt (m₀ + k) a₁ ha₁_d a₂ ha₂_d
      by_contra hnot
      push Not at hnot
      rcases lt_or_eq_of_le hnot with hgt | heq
      · exact lt_asymm hlt_a ((bSeq m₀).supp_lt_of_lt hgt a₂ ha₂ a₁ ha₁)
      · subst heq
        have hdisj : Disjoint (d.coeff (m₀ + k)).support (d.coeff (m₀ + k + 1)).support :=
          d.disjoint_support (by omega)
        have ha₁_d2 : a₁ ∈ (d.coeff (m₀ + k + 1)).support := by
          change a₁ ∈ ((bSeq (m₀ + (k + 1))).coeff (m₀ + (k + 1))).support
          rw [hcompStep m₀ (k + 1), L1BlockSeq.compose_coeff_support, Finset.mem_biUnion]
          exact ⟨j₂, hj₂, ha₁⟩
        exact Finset.disjoint_left.mp hdisj ha₁_d ha₁_d2
    refine ⟨⟨c, hc_l1, hc_lt⟩, ?_⟩
    refine L1BlockSeq.ext (funext fun k ↦ ?_)
    change (bSeq (m₀ + k)).coeff (m₀ + k) = _
    rw [hcompStep m₀ k]
    rfl
  -- Step 4: Conclude `w.asympNorm u = d.asympNorm u` for every block subsequence `w` of `d`.
  refine ⟨d, fun w hw ↦ le_antisymm (L1BlockSeq.asympNorm_mono hu hw) ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hε
  have h1 : d.asympNorm u ≤ (bSeq (m₀ + 1)).asympNorm u := by
    rw [← L1BlockSeq.asympNorm_shift u d (m₀ + 1)]
    exact L1BlockSeq.asympNorm_mono hu (hd_shift_sub (m₀ + 1))
  have h2 : (bSeq (m₀ + 1)).asympNorm u ≤ α (bSeq m₀) + 1 / ((m₀ : ℝ) + 1) :=
    hstepC m₀ (bSeq m₀)
  have h3 : α (bSeq m₀) ≤ w.asympNorm u := by
    have hw_sub : (w.shift m₀).IsSubseq (bSeq m₀) :=
      L1BlockSeq.isSubseq_trans (L1BlockSeq.shift_isSubseq_shift hw m₀) (hd_shift_sub m₀)
    rw [← L1BlockSeq.asympNorm_shift u w m₀]
    exact csInf_le (hα_bdd (bSeq m₀)) ⟨w.shift m₀, hw_sub, rfl⟩
  linarith

end EvalAndStabilization

/-- The `i`-th dyadic Rademacher function `r_i(t) = (-1)^{bit_i(t)}` on `ℕ`. -/
def rademacher (i t : ℕ) : ℝ :=
  if t.testBit i then -1 else 1

/-- Definitional unfolding of `rademacher`. -/
theorem rademacher_def (i t : ℕ) : rademacher i t = if t.testBit i then -1 else 1 := by
  rfl

/-- Every dyadic Rademacher value squares to `1`. -/
@[simp]
theorem rademacher_mul_self (i t : ℕ) : rademacher i t * rademacher i t = 1 := by
  unfold rademacher; split_ifs <;> norm_num

/-- Every dyadic Rademacher value has absolute value `1`. -/
@[simp]
theorem abs_rademacher (i t : ℕ) : |rademacher i t| = 1 := by
  unfold rademacher; split_ifs <;> norm_num

/-- Discrete orthogonality of dyadic Rademacher functions on `Finset.range (2 ^ k)`. -/
theorem sum_rademacher_mul {i j k : ℕ} (hj : j < k) :
    ∑ t ∈ Finset.range (2 ^ k), rademacher i t * rademacher j t =
      if i = j then (2 ^ k : ℝ) else 0 := by
  split_ifs with hij
  · subst hij
    simp
  · let f : ℕ → ℕ := fun t ↦ t ^^^ (2 ^ j)
    have hf_lt : ∀ t ∈ Finset.range (2 ^ k), f t ∈ Finset.range (2 ^ k) := by
      intro t ht
      rw [Finset.mem_range] at ht ⊢
      exact Nat.xor_lt_two_pow ht (Nat.pow_lt_pow_right (by norm_num) hj)
    have hf_inv : ∀ t ∈ Finset.range (2 ^ k), f (f t) = t := fun t _ ↦ by
      simp [f, Nat.xor_assoc]
    have hneg : ∀ t, rademacher i (f t) * rademacher j (f t) =
        -(rademacher i t * rademacher j t) := by
      intro t
      have hti : (f t).testBit i = t.testBit i := by
        simp [f, Nat.testBit_xor, Ne.symm hij]
      have htj : (f t).testBit j = !(t.testBit j) := by
        simp [f, Nat.testBit_xor]
      unfold rademacher
      rw [hti, htj]
      cases t.testBit i <;> cases t.testBit j <;> norm_num
    have hsum_eq : ∑ t ∈ Finset.range (2 ^ k), rademacher i t * rademacher j t =
        ∑ t ∈ Finset.range (2 ^ k), rademacher i (f t) * rademacher j (f t) := by
      refine (Finset.sum_bij (fun t _ ↦ f t) hf_lt ?_ ?_ (fun _ _ ↦ rfl)).symm
      · intro a ha b hb hab
        have := congrArg f hab
        rwa [hf_inv a ha, hf_inv b hb] at this
      · intro b hb
        exact ⟨f b, hf_lt b hb, hf_inv b hb⟩
    have hsum_neg : ∑ t ∈ Finset.range (2 ^ k), rademacher i (f t) * rademacher j (f t) =
        - ∑ t ∈ Finset.range (2 ^ k), rademacher i t * rademacher j t := by
      simp only [hneg, Finset.sum_neg_distrib]
    linarith

/-- Discrete Bessel inequality for the first `M ≤ k` dyadic Rademacher functions on
`Finset.range (2 ^ k)`. -/
theorem sum_rademacher_avg_sq_le (a : ℕ → ℝ) {M k : ℕ} (hMk : M ≤ k) :
    ∑ i ∈ Finset.range M, ((2 ^ k : ℝ)⁻¹ * ∑ t ∈ Finset.range (2 ^ k), rademacher i t * a t) ^ 2 ≤
      (2 ^ k : ℝ)⁻¹ * ∑ t ∈ Finset.range (2 ^ k), (a t) ^ 2 := by
  let c : ℕ → ℝ := fun i ↦ (2 ^ k : ℝ)⁻¹ * ∑ t ∈ Finset.range (2 ^ k), rademacher i t * a t
  have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  -- Step 1: The mean squared residual of `a` minus its Rademacher projection is nonnegative.
  have hnonneg : 0 ≤ (2 ^ k : ℝ)⁻¹ * ∑ t ∈ Finset.range (2 ^ k),
      (a t - ∑ i ∈ Finset.range M, c i * rademacher i t) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr h2k_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  -- Step 2: Expand the squared residual using discrete Rademacher orthogonality.
  have hexpand : (2 ^ k : ℝ)⁻¹ * ∑ t ∈ Finset.range (2 ^ k),
      (a t - ∑ i ∈ Finset.range M, c i * rademacher i t) ^ 2 =
      (2 ^ k : ℝ)⁻¹ * ∑ t ∈ Finset.range (2 ^ k), (a t) ^ 2 -
        ∑ i ∈ Finset.range M, (c i) ^ 2 := by
    have hsq : ∀ t, (a t - ∑ i ∈ Finset.range M, c i * rademacher i t) ^ 2 =
        (a t) ^ 2 - 2 * (a t * ∑ i ∈ Finset.range M, c i * rademacher i t) +
          (∑ i ∈ Finset.range M, c i * rademacher i t) *
            (∑ j ∈ Finset.range M, c j * rademacher j t) := fun t ↦ by ring
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hcross : (2 ^ k : ℝ)⁻¹ *
        (2 * ∑ t ∈ Finset.range (2 ^ k), a t * ∑ i ∈ Finset.range M, c i * rademacher i t) =
        2 * ∑ i ∈ Finset.range M, (c i) ^ 2 := by
      have hswap : ∑ t ∈ Finset.range (2 ^ k), a t * ∑ i ∈ Finset.range M, c i * rademacher i t =
          ∑ i ∈ Finset.range M, c i * ∑ t ∈ Finset.range (2 ^ k), rademacher i t * a t := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
      rw [hswap]
      calc
        (2 ^ k : ℝ)⁻¹ *
            (2 * ∑ i ∈ Finset.range M, c i * ∑ t ∈ Finset.range (2 ^ k), rademacher i t * a t)
            = 2 * ∑ i ∈ Finset.range M,
                c i * ((2 ^ k : ℝ)⁻¹ * ∑ t ∈ Finset.range (2 ^ k), rademacher i t * a t) := by
              rw [mul_left_comm, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 2 * ∑ i ∈ Finset.range M, (c i) ^ 2 := by
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ by simp [c, sq]
    have hquad : (2 ^ k : ℝ)⁻¹ *
        ∑ t ∈ Finset.range (2 ^ k),
          (∑ i ∈ Finset.range M, c i * rademacher i t) *
            (∑ j ∈ Finset.range M, c j * rademacher j t) =
        ∑ i ∈ Finset.range M, (c i) ^ 2 := by
      have hswap : ∑ t ∈ Finset.range (2 ^ k),
          (∑ i ∈ Finset.range M, c i * rademacher i t) *
            (∑ j ∈ Finset.range M, c j * rademacher j t) =
          ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
            c i * c j * ∑ t ∈ Finset.range (2 ^ k), rademacher i t * rademacher j t := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i < k := lt_of_lt_of_le (Finset.mem_range.mp hi) hMk
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · rw [sum_rademacher_mul hik]
        simp only [↓reduceIte]
        field_simp [h2k_pos.ne']
      · intro j hj hne
        have hjk : j < k := lt_of_lt_of_le (Finset.mem_range.mp hj) hMk
        rw [sum_rademacher_mul hjk]
        simp [hne.symm]
      · intro hni; exact (hni hi).elim
    rw [mul_add, mul_sub, hcross, hquad]
    ring
  linarith

private noncomputable def radCoeff (i k : ℕ) : ℕ →₀ ℝ :=
  (Finset.range (2 ^ k)).sum fun t ↦ Finsupp.single (2 ^ k + t) ((2 ^ k : ℝ)⁻¹ * rademacher i t)

private lemma radCoeff_apply (i k n : ℕ) :
    radCoeff i k n =
      if 2 ^ k ≤ n ∧ n < 2 ^ k + 2 ^ k then (2 ^ k : ℝ)⁻¹ * rademacher i (n - 2 ^ k) else 0 := by
  unfold radCoeff
  rw [FunLike.coe_sum, Finset.sum_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (n - 2 ^ k)]
    · rw [Nat.add_sub_cancel' h.1, Finsupp.single_eq_same]
    · intro t _ hne
      apply Finsupp.single_eq_of_ne
      omega
    · intro hnot
      rw [Finset.mem_range] at hnot
      omega
  · refine Finset.sum_eq_zero fun t ht ↦ ?_
    rw [Finset.mem_range] at ht
    apply Finsupp.single_eq_of_ne
    omega

private lemma radCoeff_support (i k : ℕ) :
    (radCoeff i k).support = (Finset.range (2 ^ k)).image (fun t ↦ 2 ^ k + t) := by
  ext n
  simp only [Finsupp.mem_support_iff, radCoeff_apply, Finset.mem_image, Finset.mem_range]
  constructor
  · intro hne
    split_ifs at hne with h
    · exact ⟨n - 2 ^ k, by omega, by omega⟩
    · exact (hne rfl).elim
  · rintro ⟨t, ht, rfl⟩
    have hcond : 2 ^ k ≤ 2 ^ k + t ∧ 2 ^ k + t < 2 ^ k + 2 ^ k := ⟨Nat.le_add_right _ _, by omega⟩
    simp only [hcond, and_self, ↓reduceIte]
    have h2 : ((2 ^ k : ℝ)⁻¹) ≠ 0 := inv_ne_zero (by positivity)
    have hr : rademacher i ((2 ^ k + t) - 2 ^ k) ≠ 0 := by
      unfold rademacher; split_ifs <;> norm_num
    exact mul_ne_zero h2 hr

private lemma radCoeff_l1 (i k : ℕ) :
    (radCoeff i k).support.sum (fun n ↦ |radCoeff i k n|) = 1 := by
  rw [radCoeff_support, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
  have hterm : ∀ t ∈ Finset.range (2 ^ k), |radCoeff i k (2 ^ k + t)| = (2 ^ k : ℝ)⁻¹ := by
    intro t ht
    rw [Finset.mem_range] at ht
    have hcond : 2 ^ k ≤ 2 ^ k + t ∧ 2 ^ k + t < 2 ^ k + 2 ^ k := ⟨Nat.le_add_right _ _, by omega⟩
    rw [radCoeff_apply]
    simp only [hcond, and_self, ↓reduceIte, abs_mul, abs_rademacher, mul_one]
    exact abs_of_nonneg (by positivity)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  exact mul_inv_cancel₀ (by positivity)

/-- Dyadic Rademacher `ℓ¹`-normalized block sequence supported on `[2^(s m), 2^(s m + 1))`. -/
noncomputable def radBlockSeq (i : ℕ) {s : ℕ → ℕ} (hs : StrictMono s) : L1BlockSeq where
  coeff m := radCoeff i (s m)
  l1_eq_one m := radCoeff_l1 i (s m)
  supp_lt m a ha b hb := by
    rw [radCoeff_support, Finset.mem_image] at ha hb
    obtain ⟨t₁, ht₁, rfl⟩ := ha
    obtain ⟨t₂, ht₂, rfl⟩ := hb
    rw [Finset.mem_range] at ht₁ ht₂
    have hpow : 2 ^ s m + 2 ^ s m ≤ 2 ^ s (m + 1) := by
      have hle : s m + 1 ≤ s (m + 1) := hs (Nat.lt_succ_self m)
      calc
        2 ^ s m + 2 ^ s m = 2 ^ (s m + 1) := by ring
        _ ≤ 2 ^ s (m + 1) := Nat.pow_le_pow_right (by norm_num) hle
    omega

/-- Evaluation formula for a block sequence composed with `radBlockSeq`. -/
theorem evalBlock_radBlockSeq {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℕ → StrongDual ℝ E) (d : L1BlockSeq) (i : ℕ) {s : ℕ → ℕ} (hs : StrictMono s)
    (m : ℕ) (x : E) :
    (d.compose (radBlockSeq i hs)).evalBlock u m x =
      (2 ^ s m : ℝ)⁻¹ * ∑ t ∈ Finset.range (2 ^ s m),
        rademacher i t * d.evalBlock u (2 ^ s m + t) x := by
  rw [L1BlockSeq.evalBlock_compose, FunLike.coe_sum, Finset.sum_apply]
  change (radCoeff i (s m)).support.sum (fun n ↦ (radCoeff i (s m) n • d.evalBlock u n) x) = _
  rw [radCoeff_support, Finset.sum_image (fun _ _ _ _ h ↦ by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Finset.mem_range] at ht
  have hcond : 2 ^ s m ≤ 2 ^ s m + t ∧ 2 ^ s m + t < 2 ^ s m + 2 ^ s m :=
    ⟨Nat.le_add_right _ _, by omega⟩
  rw [smul_apply, smul_eq_mul, radCoeff_apply]
  simp only [hcond, and_self, ↓reduceIte, Nat.add_sub_cancel_left, mul_assoc]

end

end PaperLib.NormedSpace
