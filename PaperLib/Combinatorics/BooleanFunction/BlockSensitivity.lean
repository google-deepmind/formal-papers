module

public import PaperLib.Combinatorics.BooleanFunction.MultilinearDegree
public import PaperLib.Combinatorics.BooleanFunction.Sensitivity

import PaperLib.Combinatorics.BooleanFunction.GotsmanLinial
import PaperLib.Combinatorics.BooleanFunction.NisanSzegedy

/-!
# Block Sensitivity, Composition Amplification, and the Quartic Sensitivity Bound

This module (`PaperLib.Combinatorics.BooleanFunction.BlockSensitivity`) develops block flips $x^S$,
sensitive disjoint block families, pointwise and global block sensitivity $\mathrm{bs}(f, x)$ and
$\mathrm{bs}(f)$, the Minsky--Papert / Nisan--Szegedy coarse polynomial bound
$\mathrm{bs}(f) \le 16\,\deg(f)^2$, Boolean function composition and Tal's sharp amplification
$\mathrm{bs}(f) \le \deg(f)^2$, and Hao Huang's quartic block sensitivity theorem
$\mathrm{bs}(f) \le s(f)^4$. All results are proved under standard Lean axioms inside
`namespace PaperLib`.

## Main declarations

- `PaperLib.BooleanFunction.flipBlock`, `PaperLib.BooleanFunction.flipBlockEquiv`: block negation
  $x^S$ flipping all coordinates in $S \subseteq \iota$.
- `PaperLib.BooleanFunction.IsSensitiveBlockFamily`,
  `PaperLib.BooleanFunction.pointwiseBlockSensitivity`,
  `PaperLib.BooleanFunction.blockSensitivity`: sensitive disjoint block families and local/global
  block sensitivity.
- `PaperLib.BooleanFunction.booleanSensitivity_le_blockSensitivity`,
  `PaperLib.BooleanFunction.blockSensitivity_le_sixteen_mul_realDegree_sq`:
  $s(f) \le \mathrm{bs}(f)$ and the coarse bound $\mathrm{bs}(f) \le 16\,\deg(f)^2$.
- `PaperLib.BooleanFunction.compBoolFun`, `PaperLib.BooleanFunction.realDegree_compBoolFun_le`,
  `PaperLib.BooleanFunction.mul_le_pointwiseBlockSensitivity_compBoolFun_false`: Boolean
  composition degree submultiplicativity and zero-input block-sensitivity supermultiplicativity.
- `PaperLib.BooleanFunction.blockSensitivity_le_realDegree_sq`,
  `PaperLib.BooleanFunction.blockSensitivity_le_two_mul_realDegree_sq`: Tal's bound
  $\mathrm{bs}(f) \le \deg(f)^2$ and Nisan--Szegedy's bound $\mathrm{bs}(f) \le 2\,\deg(f)^2$.
- `PaperLib.BooleanFunction.blockSensitivity_le_booleanSensitivity_pow_four`,
  `PaperLib.BooleanFunction.blockSensitivity_le_booleanSensitivity_pow_four_fin`: Huang's quartic
  block sensitivity bound $\mathrm{bs}(f) \le s(f)^4$.
-/

public section

section BooleanFunctionSection

open _root_.BooleanFunction

namespace PaperLib

namespace BooleanFunction

/-! ### Block Flips on the Boolean Hypercube -/

section FlipBlock

variable {ι : Type*} [DecidableEq ι]

/-- Block coordinate negation $x^S$ on $\iota \to \mathrm{Bool}$, flipping every coordinate in
$S \subseteq \iota$ while leaving coordinates outside $S$ unchanged. -/
def flipBlock (S : Finset ι) (x : ι → Bool) : ι → Bool :=
  fun i ↦ if i ∈ S then !x i else x i

/-- Definitional unfolding of `PaperLib.BooleanFunction.flipBlock`. -/
lemma flipBlock_def (S : Finset ι) (x : ι → Bool) :
    flipBlock S x = fun i ↦ if i ∈ S then !x i else x i := by
  rfl

/-- Coordinatewise evaluation of `PaperLib.BooleanFunction.flipBlock`. -/
@[simp, grind =]
lemma flipBlock_apply (S : Finset ι) (x : ι → Bool) (i : ι) :
    flipBlock S x i = if i ∈ S then !x i else x i := by
  rfl

/-- Evaluating `PaperLib.BooleanFunction.flipBlock` at a coordinate $i \in S$ negates $x_i$. -/
lemma flipBlock_of_mem {S : Finset ι} {i : ι} (x : ι → Bool) (hi : i ∈ S) :
    flipBlock S x i = !x i := by
  simp [hi]

/-- Evaluating `PaperLib.BooleanFunction.flipBlock` at a coordinate $i \notin S$ preserves $x_i$. -/
lemma flipBlock_of_notMem {S : Finset ι} {i : ι} (x : ι → Bool) (hi : i ∉ S) :
    flipBlock S x i = x i := by
  simp [hi]

/-- Flipping the empty block leaves $x$ unchanged. -/
@[simp, grind =]
lemma flipBlock_empty (x : ι → Bool) :
    flipBlock ∅ x = x := by
  ext i
  simp

/-- Flipping a singleton block $\{i\}$ coincides with `BooleanFunction.flipCoord` at $i$. -/
lemma flipBlock_singleton_eq_flipCoord (i : ι) (x : ι → Bool) :
    flipBlock {i} x = flipCoord i x := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h, flipCoord_of_ne x h]

/-- Block negation `PaperLib.BooleanFunction.flipBlock` is an involution: $(x^S)^S = x$. -/
@[simp, grind =]
lemma flipBlock_flipBlock (S : Finset ι) (x : ι → Bool) :
    flipBlock S (flipBlock S x) = x := by
  ext i
  by_cases hi : i ∈ S <;> simp [hi]

/-- Self-inverse equivalence on $\iota \to \mathrm{Bool}$ given by flipping the block $S$. -/
def flipBlockEquiv (S : Finset ι) : (ι → Bool) ≃ (ι → Bool) where
  toFun := flipBlock S
  invFun := flipBlock S
  left_inv := flipBlock_flipBlock S
  right_inv := flipBlock_flipBlock S

/-- Definitional unfolding of `PaperLib.BooleanFunction.flipBlockEquiv`. -/
lemma flipBlockEquiv_def (S : Finset ι) :
    flipBlockEquiv S =
      ⟨flipBlock S, flipBlock S, flipBlock_flipBlock S, flipBlock_flipBlock S⟩ := by
  rfl

/-- Forward application of `PaperLib.BooleanFunction.flipBlockEquiv`. -/
@[simp, grind =]
lemma flipBlockEquiv_apply (S : Finset ι) (x : ι → Bool) :
    flipBlockEquiv S x = flipBlock S x := by
  rfl

/-- Inverse application of `PaperLib.BooleanFunction.flipBlockEquiv`. -/
@[simp, grind =]
lemma flipBlockEquiv_symm_apply (S : Finset ι) (x : ι → Bool) :
    (flipBlockEquiv S).symm x = flipBlock S x := by
  rfl

end FlipBlock

/-! ### Sensitive Block Families and Local / Global Block Sensitivity -/

section BlockSensitivityDefs

/-- A finite family $\mathcal{B}$ of subsets of $\iota$ is a sensitive disjoint block family for
$f : (\iota \to \mathrm{Bool}) \to \alpha$ at $x$ if $f(x) \ne f(x^B)$ for every $B \in \mathcal{B}$
and distinct blocks in $\mathcal{B}$ are disjoint. -/
@[expose]
def IsSensitiveBlockFamily {ι : Type*} [DecidableEq ι] {α : Type*}
    (f : (ι → Bool) → α) (x : ι → Bool) (ℬ : Finset (Finset ι)) : Prop :=
  (∀ B ∈ ℬ, f x ≠ f (flipBlock B x)) ∧ ∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, B₁ ≠ B₂ → Disjoint B₁ B₂

/-- Definitional unfolding of `PaperLib.BooleanFunction.IsSensitiveBlockFamily`. -/
lemma isSensitiveBlockFamily_def {ι : Type*} [DecidableEq ι] {α : Type*}
    (f : (ι → Bool) → α) (x : ι → Bool) (ℬ : Finset (Finset ι)) :
    IsSensitiveBlockFamily f x ℬ =
      ((∀ B ∈ ℬ, f x ≠ f (flipBlock B x)) ∧ ∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, B₁ ≠ B₂ → Disjoint B₁ B₂) :=
  rfl

/-- Logical characterization of `PaperLib.BooleanFunction.IsSensitiveBlockFamily` via
`Set.PairwiseDisjoint`. -/
lemma isSensitiveBlockFamily_iff_pairwiseDisjoint {ι : Type*} [DecidableEq ι] {α : Type*}
    {f : (ι → Bool) → α} {x : ι → Bool} {ℬ : Finset (Finset ι)} :
    IsSensitiveBlockFamily f x ℬ ↔
      (∀ B ∈ ℬ, f x ≠ f (flipBlock B x)) ∧ (ℬ : Set (Finset ι)).PairwiseDisjoint id :=
  Iff.rfl

/-- The empty family of blocks is always a sensitive block family. -/
@[simp]
lemma isSensitiveBlockFamily_empty {ι : Type*} [DecidableEq ι] {α : Type*}
    (f : (ι → Bool) → α) (x : ι → Bool) :
    IsSensitiveBlockFamily f x ∅ := by
  simp [IsSensitiveBlockFamily]

/-- Every block in a sensitive block family is nonempty. -/
lemma nonempty_of_mem_isSensitiveBlockFamily {ι : Type*} [DecidableEq ι] {α : Type*}
    {f : (ι → Bool) → α} {x : ι → Bool} {ℬ : Finset (Finset ι)}
    (hℬ : IsSensitiveBlockFamily f x ℬ) {B : Finset ι} (hB : B ∈ ℬ) :
    B.Nonempty := by
  rw [← Finset.ne_empty_iff_nonempty]
  rintro rfl
  exact hℬ.1 ∅ hB (by simp)

/-- Every sensitive disjoint block family on a finite index set $\iota$ has size at most
$|\iota|$. -/
lemma card_le_card_of_isSensitiveBlockFamily {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}
    {f : (ι → Bool) → α} {x : ι → Bool} {ℬ : Finset (Finset ι)}
    (hℬ : IsSensitiveBlockFamily f x ℬ) :
    ℬ.card ≤ Fintype.card ι := by
  calc
    ℬ.card = ∑ _B ∈ ℬ, 1 := by simp
    _ ≤ ∑ B ∈ ℬ, B.card := Finset.sum_le_sum fun B hB ↦
      Finset.card_pos.mpr (nonempty_of_mem_isSensitiveBlockFamily hℬ hB)
    _ = (ℬ.biUnion id).card := (Finset.card_biUnion hℬ.2).symm
    _ ≤ Fintype.card ι := Finset.card_le_univ _

/-- Decidability of `PaperLib.BooleanFunction.IsSensitiveBlockFamily` when $\iota$ and $\alpha$
have decidable equality. -/
instance instDecidablePredIsSensitiveBlockFamily {ι : Type*} [DecidableEq ι] {α : Type*}
    [DecidableEq α] (f : (ι → Bool) → α) (x : ι → Bool) :
    DecidablePred (IsSensitiveBlockFamily f x) := fun ℬ ↦
  inferInstanceAs (Decidable
    ((∀ B ∈ ℬ, f x ≠ f (flipBlock B x)) ∧ ∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, B₁ ≠ B₂ → Disjoint B₁ B₂))

/-- Pointwise block sensitivity $bs(f, x)$: the maximum cardinality of a pairwise-disjoint family
of blocks $B \subseteq \iota$ satisfying $f(x) \ne f(x^B)$. -/
def pointwiseBlockSensitivity {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [DecidableEq α]
    (f : (ι → Bool) → α) (x : ι → Bool) : ℕ :=
  ((Finset.univ : Finset (Finset ι)).powerset.filter (IsSensitiveBlockFamily f x)).sup Finset.card

/-- Definitional unfolding of `PaperLib.BooleanFunction.pointwiseBlockSensitivity`. -/
lemma pointwiseBlockSensitivity_def {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}
    [DecidableEq α] (f : (ι → Bool) → α) (x : ι → Bool) :
    pointwiseBlockSensitivity f x =
      ((Finset.univ : Finset (Finset ι)).powerset.filter (IsSensitiveBlockFamily f x)).sup
        Finset.card := by
  rfl

/-- Global block sensitivity $bs(f) := \max_{x \in \{0, 1\}^\iota} bs(f, x)$. -/
def blockSensitivity {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [DecidableEq α]
    (f : (ι → Bool) → α) : ℕ :=
  Finset.univ.sup (pointwiseBlockSensitivity f)

/-- Definitional unfolding of `PaperLib.BooleanFunction.blockSensitivity`. -/
lemma blockSensitivity_def {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [DecidableEq α]
    (f : (ι → Bool) → α) :
    blockSensitivity f = Finset.univ.sup (pointwiseBlockSensitivity f) := by
  rfl

/-- Any sensitive disjoint block family at $x$ has cardinality at most
`pointwiseBlockSensitivity f x`. -/
lemma le_pointwiseBlockSensitivity_of_isSensitiveBlockFamily {ι : Type*} [Fintype ι]
    [DecidableEq ι] {α : Type*} [DecidableEq α] {f : (ι → Bool) → α} {x : ι → Bool}
    {ℬ : Finset (Finset ι)} (hℬ : IsSensitiveBlockFamily f x ℬ) :
    ℬ.card ≤ pointwiseBlockSensitivity f x := by
  rw [pointwiseBlockSensitivity_def]
  refine Finset.le_sup (f := Finset.card) ?_
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨Finset.subset_univ ℬ, hℬ⟩

/-- Upper-bound characterization of `PaperLib.BooleanFunction.pointwiseBlockSensitivity`. -/
@[grind =]
lemma pointwiseBlockSensitivity_le_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}
    [DecidableEq α] {f : (ι → Bool) → α} {x : ι → Bool} {k : ℕ} :
    pointwiseBlockSensitivity f x ≤ k ↔
      ∀ ℬ : Finset (Finset ι), IsSensitiveBlockFamily f x ℬ → ℬ.card ≤ k := by
  rw [pointwiseBlockSensitivity_def, Finset.sup_le_iff]
  refine ⟨fun h ℬ hℬ ↦ h ℬ (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ ℬ), hℬ⟩),
    fun h ℬ hmem ↦ h ℬ (Finset.mem_filter.mp hmem).2⟩

/-- There exists a sensitive disjoint block family at $x$ attaining
`pointwiseBlockSensitivity f x`. -/
theorem exists_isSensitiveBlockFamily_card_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}
    [DecidableEq α] (f : (ι → Bool) → α) (x : ι → Bool) :
    ∃ ℬ : Finset (Finset ι),
      IsSensitiveBlockFamily f x ℬ ∧ ℬ.card = pointwiseBlockSensitivity f x := by
  let S := (Finset.univ : Finset (Finset ι)).powerset.filter (IsSensitiveBlockFamily f x)
  have hne : S.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _,
    isSensitiveBlockFamily_empty f x⟩⟩
  obtain ⟨ℬ, hmem, hsup⟩ := Finset.exists_mem_eq_sup S hne Finset.card
  exact ⟨ℬ, (Finset.mem_filter.mp hmem).2, hsup.symm⟩

/-- Pointwise block sensitivity is bounded above by `blockSensitivity`. -/
lemma pointwiseBlockSensitivity_le_blockSensitivity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] (f : (ι → Bool) → α) (x : ι → Bool) :
    pointwiseBlockSensitivity f x ≤ blockSensitivity f := by
  rw [blockSensitivity_def]
  exact Finset.le_sup (f := pointwiseBlockSensitivity f) (Finset.mem_univ x)

/-- Upper-bound characterization of `PaperLib.BooleanFunction.blockSensitivity`. -/
@[grind =]
lemma blockSensitivity_le_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [DecidableEq α]
    {f : (ι → Bool) → α} {k : ℕ} :
    blockSensitivity f ≤ k ↔ ∀ x : ι → Bool, pointwiseBlockSensitivity f x ≤ k := by
  simp [blockSensitivity_def]

/-- There exists a hypercube input $x : \iota \to \mathrm{Bool}$ attaining `blockSensitivity f`. -/
theorem exists_pointwiseBlockSensitivity_eq_blockSensitivity {ι : Type*} [Fintype ι]
    [DecidableEq ι] {α : Type*} [DecidableEq α] (f : (ι → Bool) → α) :
    ∃ x : ι → Bool, pointwiseBlockSensitivity f x = blockSensitivity f := by
  have hne : (Finset.univ : Finset (ι → Bool)).Nonempty :=
    ⟨fun _ ↦ false, Finset.mem_univ _⟩
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup Finset.univ hne (pointwiseBlockSensitivity f)
  exact ⟨x, hx.symm⟩

/-- Pointwise sensitivity is at most pointwise block sensitivity: singleton sensitive coordinates
form a pairwise-disjoint sensitive block family. -/
theorem pointwiseSensitivity_le_pointwiseBlockSensitivity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] (f : (ι → Bool) → α) (x : ι → Bool) :
    pointwiseSensitivity f x ≤ pointwiseBlockSensitivity f x := by
  let ℬ : Finset (Finset ι) := (sensitiveCoords f x).image fun i ↦ ({i} : Finset ι)
  have hinj : Function.Injective (fun i : ι ↦ ({i} : Finset ι)) := fun _ _ h ↦
    Finset.singleton_injective h
  have hcard : ℬ.card = pointwiseSensitivity f x := by
    rw [pointwiseSensitivity_def, Finset.card_image_of_injective _ hinj]
  have hℬ : IsSensitiveBlockFamily f x ℬ := by
    refine ⟨fun B hB ↦ ?_, fun B₁ hB₁ B₂ hB₂ hne ↦ ?_⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hB
      rw [flipBlock_singleton_eq_flipCoord]
      exact mem_sensitiveCoords_iff.mp hi
    · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hB₁
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hB₂
      have hij : i₁ ≠ i₂ := fun h ↦ hne (congrArg _ h)
      exact Finset.disjoint_singleton.mpr hij
  exact hcard ▸ le_pointwiseBlockSensitivity_of_isSensitiveBlockFamily hℬ

/-- **Sensitivity vs. Block Sensitivity**: for every $f : (\iota \to \mathrm{Bool}) \to \alpha$,
$s(f) \le bs(f)$. -/
theorem booleanSensitivity_le_blockSensitivity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] (f : (ι → Bool) → α) :
    booleanSensitivity f ≤ blockSensitivity f := by
  rw [booleanSensitivity_def]
  exact Finset.sup_le fun x _ ↦
    (pointwiseSensitivity_le_pointwiseBlockSensitivity f x).trans
      (pointwiseBlockSensitivity_le_blockSensitivity f x)

/-- Pointwise block sensitivity is at most $|\iota|$. -/
theorem pointwiseBlockSensitivity_le_card {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}
    [DecidableEq α] (f : (ι → Bool) → α) (x : ι → Bool) :
    pointwiseBlockSensitivity f x ≤ Fintype.card ι :=
  pointwiseBlockSensitivity_le_iff.mpr fun _ hℬ ↦ card_le_card_of_isSensitiveBlockFamily hℬ

/-- Global block sensitivity is at most $|\iota|$. -/
theorem blockSensitivity_le_card {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}
    [DecidableEq α] (f : (ι → Bool) → α) :
    blockSensitivity f ≤ Fintype.card ι :=
  blockSensitivity_le_iff.mpr fun x ↦ pointwiseBlockSensitivity_le_card f x

/-- Constant functions have zero pointwise block sensitivity. -/
lemma pointwiseBlockSensitivity_const {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}
    [DecidableEq α] (c : α) (x : ι → Bool) :
    pointwiseBlockSensitivity (fun _ : ι → Bool ↦ c) x = 0 := by
  refine Nat.eq_zero_of_le_zero (pointwiseBlockSensitivity_le_iff.mpr fun ℬ hℬ ↦ ?_)
  by_cases hne : ℬ.Nonempty
  · obtain ⟨B, hB⟩ := hne
    exact (hℬ.1 B hB rfl).elim
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]

/-- Constant functions have zero global block sensitivity. -/
lemma blockSensitivity_const {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [DecidableEq α]
    (c : α) :
    blockSensitivity (fun _ : ι → Bool ↦ c) = 0 := by
  refine Nat.eq_zero_of_le_zero (blockSensitivity_le_iff.mpr fun x ↦ ?_)
  rw [pointwiseBlockSensitivity_const]

/-- The disjunction `orBool` on $\iota \to \mathrm{Bool}$ has block sensitivity $|\iota|$. -/
@[simp, grind =]
theorem blockSensitivity_orBool {ι : Type*} [Fintype ι] [DecidableEq ι] :
    blockSensitivity (orBool : (ι → Bool) → Bool) = Fintype.card ι :=
  le_antisymm (blockSensitivity_le_card orBool)
    (booleanSensitivity_orBool.symm.trans_le (booleanSensitivity_le_blockSensitivity orBool))

/-- Nontrivial positive witness on $(\mathrm{Fin}\,2 \to \mathrm{Bool}) \to \mathrm{Bool}$: a
Boolean function with positive block sensitivity $bs(f) = 2$. -/
theorem exists_blockSensitivity_fin_two_eq_two :
    ∃ f : (Fin 2 → Bool) → Bool, blockSensitivity f = 2 :=
  ⟨orBool, by simp⟩

/-- Nontrivial negative witness on $(\mathrm{Fin}\,2 \to \mathrm{Bool}) \to \mathrm{Bool}$: a
Boolean function with zero block sensitivity. -/
theorem exists_blockSensitivity_fin_two_eq_zero :
    ∃ f : (Fin 2 → Bool) → Bool, blockSensitivity f = 0 :=
  ⟨fun _ ↦ false, blockSensitivity_const false⟩

/-- Nontrivial positive witness for `PaperLib.BooleanFunction.IsSensitiveBlockFamily` on `Fin 2`.
-/
theorem exists_nonempty_isSensitiveBlockFamily_fin_two :
    ∃ ℬ : Finset (Finset (Fin 2)),
      ℬ.Nonempty ∧ IsSensitiveBlockFamily (orBool : (Fin 2 → Bool) → Bool) (fun _ ↦ false) ℬ := by
  refine ⟨{{0}}, Finset.singleton_nonempty _, ?_⟩
  refine ⟨fun B hB ↦ ?_, fun B₁ hB₁ B₂ hB₂ hne ↦ ?_⟩
  · rw [Finset.mem_singleton.mp hB, flipBlock_singleton_eq_flipCoord]
    have h0 : (orBool : (Fin 2 → Bool) → Bool) (fun _ ↦ false) = false := orBool_false
    have h1 : (orBool : (Fin 2 → Bool) → Bool) (flipCoord 0 (fun _ ↦ false)) = true :=
      orBool_eq_true_of_eq_true (i := 0) (by simp)
    rw [h0, h1]
    exact Bool.false_ne_true
  · rw [Finset.mem_singleton.mp hB₁, Finset.mem_singleton.mp hB₂] at hne
    exact (hne rfl).elim

/-- Nontrivial negative witness for `PaperLib.BooleanFunction.IsSensitiveBlockFamily` on `Fin 2`.
-/
theorem exists_not_isSensitiveBlockFamily_fin_two :
    ∃ ℬ : Finset (Finset (Fin 2)),
      ¬ IsSensitiveBlockFamily (orBool : (Fin 2 → Bool) → Bool) (fun _ ↦ false) ℬ :=
  ⟨{∅}, fun h ↦ Finset.not_nonempty_empty
    (nonempty_of_mem_isSensitiveBlockFamily h (Finset.mem_singleton_self ∅))⟩

end BlockSensitivityDefs

/-! ### Degree Submultiplicativity and Coarse Polynomial Upper Bound -/

section CoarseDegreeBound

/-- Negating the output of a Boolean function preserves its real polynomial degree. -/
theorem realDegree_not {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool) :
    realDegree (fun x ↦ !f x) = realDegree f := by
  have hle : ∀ g : (ι → Bool) → Bool, realDegree (fun x ↦ !g x) ≤ realDegree g := fun g ↦ by
    let p : MvPolynomial ι ℝ := interpPoly (fun x ↦ (g x).toReal)
    let q : MvPolynomial ι ℝ := 1 + (-1 : ℝ) • p
    have hq_deg : q.totalDegree ≤ realDegree g := by
      refine (MvPolynomial.totalDegree_add 1 ((-1 : ℝ) • p)).trans ?_
      rw [MvPolynomial.totalDegree_one, zero_max, realDegree_def]
      exact MvPolynomial.totalDegree_smul_le (-1 : ℝ) p
    have hq_ev : ∀ z : ι → Bool, |evalBool q z - (!g z).toReal| ≤ 0 := fun z ↦ by
      rw [evalBool_add, evalBool_one, evalBool_smul, evalBool_interpPoly, Bool.toReal_not]
      have hring : 1 + -1 * (g z).toReal - (1 - (g z).toReal) = 0 := by ring
      rw [hring, abs_zero]
    rw [realDegree_eq_approxDegree_zero]
    exact (approxDegree_le_iff (le_refl (0 : ℝ)) _ _).mpr ⟨q, hq_deg, hq_ev⟩
  refine le_antisymm (hle f) ?_
  have hnot : (fun x : ι → Bool ↦ !(!f x)) = f := funext fun x ↦ Bool.not_not (f x)
  simpa [hnot] using hle (fun x ↦ !f x)

/-- **Degree Submultiplicativity under Coordinate Maps**: if each coordinate of
$\psi : (\sigma \to \mathrm{Bool}) \to (\iota \to \mathrm{Bool})$ has real polynomial degree at most
$B$, then $\deg(f \circ \psi) \le \deg(f) \cdot B$. -/
theorem realDegree_comp_le {ι σ : Type*} [Fintype ι] [Fintype σ]
    (f : (ι → Bool) → Bool) (ψ : (σ → Bool) → (ι → Bool)) {B : ℕ}
    (hψ : ∀ i : ι, realDegree (fun z ↦ ψ z i) ≤ B) :
    realDegree (fun z ↦ f (ψ z)) ≤ realDegree f * B := by
  let p : MvPolynomial ι ℝ := interpPoly (fun x ↦ (f x).toReal)
  let q : ι → MvPolynomial σ ℝ := fun i ↦ interpPoly (fun z ↦ (ψ z i).toReal)
  let R : MvPolynomial σ ℝ := ∑ m ∈ p.support, p.coeff m • ∏ i ∈ m.support, q i
  have hR_deg : R.totalDegree ≤ realDegree f * B := by
    refine MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ ?_
    calc
      (p.coeff m • ∏ i ∈ m.support, q i).totalDegree
        ≤ (∏ i ∈ m.support, q i).totalDegree := MvPolynomial.totalDegree_smul_le _ _
      _ ≤ ∑ i ∈ m.support, (q i).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ _i ∈ m.support, B := Finset.sum_le_sum fun i _ ↦ by
          rw [← realDegree_def]
          exact hψ i
      _ = m.support.card * B := by simp
      _ ≤ realDegree f * B := by
          rw [realDegree_def]
          exact Nat.mul_le_mul_right B (card_support_le_totalDegree hm)
  have hR_ev : ∀ z : σ → Bool, |evalBool R z - (f (ψ z)).toReal| ≤ 0 := fun z ↦ by
    have heq : evalBool R z = (f (ψ z)).toReal := by
      simp only [R, evalBool_sum, evalBool_smul, evalBool_prod, q, evalBool_interpPoly]
      rw [← evalBool_eq_sum_support_prod_toReal p (ψ z), evalBool_interpPoly]
    rw [heq, sub_self, abs_zero]
  rw [realDegree_eq_approxDegree_zero]
  exact (approxDegree_le_iff (le_refl (0 : ℝ)) _ _).mpr ⟨R, hR_deg, hR_ev⟩

/-- Block-projection hypercube map sending $y : \mathrm{Fin}\,k \to \mathrm{Bool}$ to the input
obtained from $x$ by flipping $\bigcup_{r : y_r = \mathrm{true}} B_r$. -/
def blockFlipMap {ι : Type*} [DecidableEq ι] {k : ℕ}
    (B : Fin k → Finset ι) (x : ι → Bool) (y : Fin k → Bool) : ι → Bool :=
  fun i ↦ if ∃ r : Fin k, i ∈ B r ∧ y r = true then !x i else x i

lemma blockFlipMap_def {ι : Type*} [DecidableEq ι] {k : ℕ}
    (B : Fin k → Finset ι) (x : ι → Bool) (y : Fin k → Bool) :
    blockFlipMap B x y = fun i ↦ if ∃ r : Fin k, i ∈ B r ∧ y r = true then !x i else x i := by
  rfl

@[simp, grind =]
lemma blockFlipMap_false {ι : Type*} [DecidableEq ι] {k : ℕ}
    (B : Fin k → Finset ι) (x : ι → Bool) :
    blockFlipMap B x (fun _ ↦ false) = x := by
  ext i
  simp [blockFlipMap]

private lemma blockFlipMap_of_boolSupport_eq_singleton {ι : Type*} [DecidableEq ι] {k : ℕ}
    (B : Fin k → Finset ι) (x : ι → Bool) {y : Fin k → Bool} {r₀ : Fin k}
    (hy : boolSupport y = {r₀}) :
    blockFlipMap B x y = flipBlock (B r₀) x := by
  have hy_iff : ∀ r : Fin k, y r = true ↔ r = r₀ := fun r ↦ by
    rw [← mem_boolSupport_iff, hy, Finset.mem_singleton]
  ext i
  simp [blockFlipMap, flipBlock, hy_iff]

private lemma realDegree_blockFlipMap_coord_le_one {ι : Type*} [DecidableEq ι] {k : ℕ}
    {B : Fin k → Finset ι} (hdisj : Pairwise fun r s ↦ Disjoint (B r) (B s))
    (x : ι → Bool) (i : ι) :
    realDegree (fun y : Fin k → Bool ↦ blockFlipMap B x y i) ≤ 1 := by
  by_cases hex : ∃ r₀ : Fin k, i ∈ B r₀
  · obtain ⟨r₀, hr₀⟩ := hex
    have huniq : ∀ r : Fin k, i ∈ B r → r = r₀ := fun r hr ↦ by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hne) hr hr₀
    have hcoord : (fun y : Fin k → Bool ↦ blockFlipMap B x y i) =
        fun y : Fin k → Bool ↦ if y r₀ then !x i else x i := by
      ext y
      have hiff : (∃ r : Fin k, i ∈ B r ∧ y r = true) ↔ y r₀ = true :=
        ⟨fun ⟨r, hr, hyr⟩ ↦ huniq r hr ▸ hyr, fun hy₀ ↦ ⟨r₀, hr₀, hy₀⟩⟩
      simp [blockFlipMap, hiff]
    rw [hcoord, realDegree_eq_approxDegree_zero]
    let q : MvPolynomial (Fin k) ℝ :=
      MvPolynomial.C (x i).toReal + ((!(x i)).toReal - (x i).toReal) • MvPolynomial.X r₀
    have hq_deg : q.totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1
      · exact (MvPolynomial.totalDegree_smul_le _ _).trans (MvPolynomial.totalDegree_X r₀).le
    have hq_ev : ∀ y : Fin k → Bool,
        |evalBool q y - (if y r₀ then !x i else x i).toReal| ≤ 0 := fun y ↦ by
      simp only [q, evalBool_add, evalBool_C, evalBool_smul, evalBool_X]
      cases y r₀ <;> norm_num
    exact (approxDegree_le_iff (le_refl (0 : ℝ)) _ _).mpr ⟨q, hq_deg, hq_ev⟩
  · have hconst : (fun y : Fin k → Bool ↦ blockFlipMap B x y i) = fun _ ↦ x i := by
      ext y
      have hnot : ¬ ∃ r : Fin k, i ∈ B r ∧ y r = true := fun ⟨r, hr, _⟩ ↦ hex ⟨r, hr⟩
      simp [blockFlipMap, hnot]
    rw [hconst, realDegree_const]
    exact Nat.zero_le 1

private lemma sum_inv_sq_range_le_two (d : ℕ) :
    (∑ v ∈ Finset.range d, (((v + 1 : ℕ) : ℝ) ^ 2)⁻¹) ≤ 2 := by
  suffices (∑ v ∈ Finset.range d, (((v + 1 : ℕ) : ℝ) ^ 2)⁻¹) ≤
      2 * (d : ℝ) / ((d : ℝ) + 1) by
    refine this.trans ?_
    have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hd1]
    linarith
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hdiff :
        2 * ((d + 1 : ℕ) : ℝ) / (((d + 1 : ℕ) : ℝ) + 1) -
          (2 * (d : ℝ) / ((d : ℝ) + 1) + (((d + 1 : ℕ) : ℝ) ^ 2)⁻¹) =
        (d : ℝ) / (((d : ℝ) + 1) ^ 2 * ((d : ℝ) + 2)) := by
      have hne1 : (d : ℝ) + 1 ≠ 0 := hd1.ne'
      have hne2 : (d : ℝ) + 2 ≠ 0 := by positivity
      push_cast; field_simp [hne1, hne2]; ring
    have hnonneg : (0 : ℝ) ≤ (d : ℝ) / (((d : ℝ) + 1) ^ 2 * ((d : ℝ) + 2)) := by positivity
    linarith

private lemma not_sixteen_mul_sq_lt_of_symmetrized_poly {k d : ℕ} {Q : Polynomial ℝ}
    (hdegQ : Q.degree ≤ d) (hQ0 : Q.eval 0 = 0) (hQ1 : Q.eval 1 = 1)
    (hQbdd : ∀ t : ℕ, t ≤ k → |Q.eval (t : ℝ)| ≤ 1)
    (hkd : 1 + 16 * d ^ 2 ≤ k) : False := by
  have hw1_pos : 0 < |nisanWeight d 1| :=
    abs_nisanWeight_pos d (Finset.mem_range.mpr (by omega))
  have hsum0 : (∑ i ∈ Finset.range (d + 2), nisanWeight d i * Q.eval (nisanNode i : ℝ)) = 0 :=
    sum_nisanWeight_mul_eval_eq_zero d hdegQ
  rw [Finset.sum_range_succ' (fun i ↦ nisanWeight d i * Q.eval (nisanNode i : ℝ)),
    Finset.sum_range_succ' (fun r ↦ nisanWeight d (r + 1) * Q.eval (nisanNode (r + 1) : ℝ))]
    at hsum0
  have hn0 : (nisanNode 0 : ℝ) = 0 := by simp
  have hn1 : (nisanNode 1 : ℝ) = 1 := by simp
  rw [hn0, hn1, hQ0, hQ1, mul_zero, add_zero, mul_one] at hsum0
  have hw1_eq : nisanWeight d 1 =
      -(∑ v ∈ Finset.range d, nisanWeight d (v + 2) * Q.eval (nisanNode (v + 2) : ℝ)) := by
    linarith
  have hw1_le_sum : |nisanWeight d 1| ≤ ∑ v ∈ Finset.range d, |nisanWeight d (v + 2)| := by
    calc
      |nisanWeight d 1|
        = |∑ v ∈ Finset.range d, nisanWeight d (v + 2) * Q.eval (nisanNode (v + 2) : ℝ)| := by
          rw [hw1_eq, abs_neg]
      _ ≤ ∑ v ∈ Finset.range d, |nisanWeight d (v + 2) * Q.eval (nisanNode (v + 2) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ Finset.range d, |nisanWeight d (v + 2)| := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          rw [abs_mul]
          have hv_lt : v + 2 < d + 2 := Nat.add_lt_add_right (Finset.mem_range.mp hv) 2
          have hnode_le : nisanNode (v + 2) ≤ k := (nisanNode_le_of_lt hv_lt).trans hkd
          exact mul_le_of_le_one_right (abs_nonneg _) (hQbdd (nisanNode (v + 2)) hnode_le)
  have htail_le : (∑ v ∈ Finset.range d, |nisanWeight d (v + 2)|) ≤ |nisanWeight d 1| / 4 := by
    have hpt : ∀ v ∈ Finset.range d,
        |nisanWeight d (v + 2)| ≤ |nisanWeight d 1| / 8 * (((v + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
      fun v hv ↦ by
      have hr1 : 1 ≤ v + 1 := Nat.succ_pos v
      have hr : v + 1 ≤ d := Nat.succ_le_of_lt (Finset.mem_range.mp hv)
      have hwr_pos : 0 < |nisanWeight d (v + 2)| :=
        abs_nisanWeight_pos d (Finset.mem_range.mpr (by omega))
      have hinv := eight_mul_sq_mul_inv_abs_nisanWeight_one_le (d := d) (r := v + 1) hr1 hr
      have hmul := mul_le_mul_of_nonneg_right hinv (mul_nonneg hw1_pos.le hwr_pos.le)
      have hL : 8 * ((v + 1 : ℕ) : ℝ) ^ 2 * |nisanWeight d 1|⁻¹ *
          (|nisanWeight d 1| * |nisanWeight d (v + 2)|) =
          8 * ((v + 1 : ℕ) : ℝ) ^ 2 * |nisanWeight d (v + 2)| := by
        calc
          8 * ((v + 1 : ℕ) : ℝ) ^ 2 * |nisanWeight d 1|⁻¹ *
              (|nisanWeight d 1| * |nisanWeight d (v + 2)|) =
              8 * ((v + 1 : ℕ) : ℝ) ^ 2 * (|nisanWeight d 1|⁻¹ * |nisanWeight d 1|) *
                |nisanWeight d (v + 2)| := by ring
          _ = 8 * ((v + 1 : ℕ) : ℝ) ^ 2 * |nisanWeight d (v + 2)| := by
              rw [inv_mul_cancel₀ hw1_pos.ne', mul_one]
      have hR : |nisanWeight d (v + 2)|⁻¹ * (|nisanWeight d 1| * |nisanWeight d (v + 2)|) =
          |nisanWeight d 1| := by
        calc
          |nisanWeight d (v + 2)|⁻¹ * (|nisanWeight d 1| * |nisanWeight d (v + 2)|) =
              (|nisanWeight d (v + 2)|⁻¹ * |nisanWeight d (v + 2)|) * |nisanWeight d 1| := by
              ring
          _ = |nisanWeight d 1| := by rw [inv_mul_cancel₀ hwr_pos.ne', one_mul]
      rw [hL, hR] at hmul
      have h8_pos : (0 : ℝ) < 8 * ((v + 1 : ℕ) : ℝ) ^ 2 := by positivity
      have hdiv : |nisanWeight d (v + 2)| ≤ |nisanWeight d 1| / (8 * ((v + 1 : ℕ) : ℝ) ^ 2) :=
        (le_div_iff₀ h8_pos).mpr (by linarith)
      exact hdiv.trans_eq (by ring)
    calc
      (∑ v ∈ Finset.range d, |nisanWeight d (v + 2)|)
        ≤ ∑ v ∈ Finset.range d, (|nisanWeight d 1| / 8 * (((v + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
          Finset.sum_le_sum hpt
      _ = |nisanWeight d 1| / 8 * ∑ v ∈ Finset.range d, (((v + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ |nisanWeight d 1| / 8 * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_range_le_two d) (by positivity)
      _ = |nisanWeight d 1| / 4 := by ring
  linarith

/-- **Minsky--Papert / Nisan--Szegedy Coarse Block Sensitivity Bound**: for every Boolean function
$f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$ on a finite index type $\iota$,
$bs(f) \le 16\,\deg(f)^2$. -/
theorem blockSensitivity_le_sixteen_mul_realDegree_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    blockSensitivity f ≤ 16 * realDegree f ^ 2 := by
  refine blockSensitivity_le_iff.mpr fun x ↦ pointwiseBlockSensitivity_le_iff.mpr fun ℬ hℬ ↦ ?_
  set k := ℬ.card
  set d := realDegree f
  by_contra! hgt
  have hkd : 1 + 16 * d ^ 2 ≤ k := by omega
  let eB : Fin k ≃ ℬ := (Fintype.equivOfCardEq (by simp [k])).symm
  let B : Fin k → Finset ι := fun r ↦ (eB r).val
  have hdisj : Pairwise fun r s ↦ Disjoint (B r) (B s) := fun r s hrs ↦
    hℬ.2 (B r) (eB r).prop (B s) (eB s).prop fun heq ↦ hrs (eB.injective (Subtype.ext heq))
  have hsens : ∀ r : Fin k, f x ≠ f (flipBlock (B r) x) := fun r ↦ hℬ.1 (B r) (eB r).prop
  let g : (Fin k → Bool) → Bool :=
    if f x then fun y ↦ !f (blockFlipMap B x y) else fun y ↦ f (blockFlipMap B x y)
  have hdeg_base : realDegree (fun y ↦ f (blockFlipMap B x y)) ≤ d := by
    simpa using realDegree_comp_le f (blockFlipMap B x)
      (realDegree_blockFlipMap_coord_le_one hdisj x)
  have hdeg_g : realDegree g ≤ d := by
    dsimp only [g]
    split_ifs
    · exact (realDegree_not (fun y ↦ f (blockFlipMap B x y))).trans_le hdeg_base
    · exact hdeg_base
  have hg0 : g (fun _ ↦ false) = false := by
    cases hfx : f x <;> simp [g, hfx]
  have hg1 : ∀ y ∈ hammingSlice k 1, g y = true := fun y hy ↦ by
    obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp (mem_hammingSlice.mp hy)
    have hflip := blockFlipMap_of_boolSupport_eq_singleton B x hr₀
    have hne := hsens r₀
    cases hfx : f x <;> cases hfy : f (flipBlock (B r₀) x) <;> simp_all [g]
  let P : MvPolynomial (Fin k) ℝ := interpPoly (fun y ↦ (g y).toReal)
  let Q : Polynomial ℝ := symmetrizePoly P
  have hdegQ : Q.degree ≤ d := by
    refine (degree_symmetrizePoly_le P).trans (WithBot.coe_le_coe.mpr ?_)
    rw [← realDegree_def g]
    exact hdeg_g
  have hQ0 : Q.eval 0 = 0 := by
    have h := abs_eval_symmetrizePoly_sub_le P (Nat.zero_le k) (c := 0) (α := 0) fun y hy ↦ by
      have hempty : boolSupport y = ∅ := Finset.card_eq_zero.mp (mem_hammingSlice.mp hy)
      have hy0 : y = fun _ ↦ false := by
        ext r
        by_contra hr
        have hmem : r ∈ boolSupport y := mem_boolSupport_iff.mpr (Bool.eq_true_of_not_eq_false hr)
        rw [hempty] at hmem
        exact Finset.notMem_empty r hmem
      simp [P, evalBool_interpPoly, hy0, hg0]
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using h))
  have hQ1 : Q.eval 1 = 1 := by
    have hk1 : 1 ≤ k := by omega
    have h := abs_eval_symmetrizePoly_sub_le P hk1 (c := 1) (α := 0) fun y hy ↦ by
      simp [P, evalBool_interpPoly, hg1 y hy]
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using h))
  have hQbdd : ∀ t : ℕ, t ≤ k → |Q.eval (t : ℝ)| ≤ 1 := fun t htk ↦ by
    have h := abs_eval_symmetrizePoly_sub_le P htk (c := 0) (α := 1) fun y _ ↦ by
      simp only [P, evalBool_interpPoly, sub_zero]
      cases g y <;> norm_num
    simpa using h
  exact not_sixteen_mul_sq_lt_of_symmetrized_poly hdegQ hQ0 hQ1 hQbdd hkd

end CoarseDegreeBound


/-! ### Binary and Iterated Boolean Function Composition -/

section Composition

/-- Binary composition $(f \circ g)(Y) := f(i \mapsto g(s \mapsto Y(i, s)))$ of Boolean functions
$f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$ and
$g : (\sigma \to \mathrm{Bool}) \to \mathrm{Bool}$ on the product index set $\iota \times \sigma$.
-/
def compBoolFun {ι σ : Type*} (f : (ι → Bool) → Bool) (g : (σ → Bool) → Bool) :
    (ι × σ → Bool) → Bool :=
  fun Y ↦ f (fun i ↦ g (fun s ↦ Y (i, s)))

/-- Definitional unfolding of `PaperLib.BooleanFunction.compBoolFun`. -/
lemma compBoolFun_def {ι σ : Type*} (f : (ι → Bool) → Bool) (g : (σ → Bool) → Bool) :
    compBoolFun f g = fun Y ↦ f (fun i ↦ g (fun s ↦ Y (i, s))) := by
  rfl

/-- Pointwise evaluation of `PaperLib.BooleanFunction.compBoolFun`. -/
@[simp, grind =]
lemma compBoolFun_apply {ι σ : Type*} (f : (ι → Bool) → Bool) (g : (σ → Bool) → Bool)
    (Y : ι × σ → Bool) :
    compBoolFun f g Y = f (fun i ↦ g (fun s ↦ Y (i, s))) := by
  rfl

/-- If both $f$ and $g$ send the all-`false` input to `false`, so does `compBoolFun f g`. -/
lemma compBoolFun_false {ι σ : Type*} {f : (ι → Bool) → Bool} {g : (σ → Bool) → Bool}
    (hf : f (fun _ ↦ false) = false) (hg : g (fun _ ↦ false) = false) :
    compBoolFun f g (fun _ ↦ false) = false := by
  simp [compBoolFun, hg, hf]

/-- **Degree Submultiplicativity under Boolean Composition**:
$\deg(f \circ g) \le \deg(f)\,\deg(g)$. -/
theorem realDegree_compBoolFun_le {ι σ : Type*} [Fintype ι] [Fintype σ]
    (f : (ι → Bool) → Bool) (g : (σ → Bool) → Bool) :
    realDegree (compBoolFun f g) ≤ realDegree f * realDegree g := by
  refine realDegree_comp_le f (fun Y i ↦ g (fun s ↦ Y (i, s))) fun i ↦ ?_
  let p : MvPolynomial σ ℝ := interpPoly (fun z ↦ (g z).toReal)
  let q : MvPolynomial (ι × σ) ℝ := MvPolynomial.rename (Prod.mk i) p
  have hq_deg : q.totalDegree ≤ realDegree g := by
    rw [realDegree_def]
    exact MvPolynomial.totalDegree_rename_le (Prod.mk i) p
  have hq_ev : ∀ Y : ι × σ → Bool, |evalBool q Y - (g (fun s ↦ Y (i, s))).toReal| ≤ 0 :=
    fun Y ↦ by
    have heq : evalBool q Y = (g (fun s ↦ Y (i, s))).toReal := by
      rw [evalBool_def, MvPolynomial.eval_rename]
      exact evalBool_interpPoly (fun z ↦ (g z).toReal) (fun s ↦ Y (i, s))
    rw [heq, sub_self, abs_zero]
  rw [realDegree_eq_approxDegree_zero]
  exact (approxDegree_le_iff (le_refl (0 : ℝ)) _ _).mpr ⟨q, hq_deg, hq_ev⟩

/-- **Block Sensitivity Supermultiplicativity at `false`**: if $f(0) = \mathrm{false}$ and
$g(0) = \mathrm{false}$, then $bs(f, 0)\,bs(g, 0) \le bs(f \circ g, 0)$. -/
theorem mul_le_pointwiseBlockSensitivity_compBoolFun_false {ι σ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype σ] [DecidableEq σ] {f : (ι → Bool) → Bool} {g : (σ → Bool) → Bool}
    (hf0 : f (fun _ ↦ false) = false) (hg0 : g (fun _ ↦ false) = false) :
    pointwiseBlockSensitivity f (fun _ ↦ false) * pointwiseBlockSensitivity g (fun _ ↦ false) ≤
      pointwiseBlockSensitivity (compBoolFun f g) (fun _ ↦ false) := by
  obtain ⟨ℬ, hℬ, hcardℬ⟩ := exists_isSensitiveBlockFamily_card_eq f (fun _ ↦ false)
  obtain ⟨𝒟, h𝒟, hcard𝒟⟩ := exists_isSensitiveBlockFamily_card_eq g (fun _ ↦ false)
  let ℱ : Finset (Finset (ι × σ)) := (ℬ ×ˢ 𝒟).image fun p ↦ p.1 ×ˢ p.2
  have hinj : Set.InjOn (fun p : Finset ι × Finset σ ↦ p.1 ×ˢ p.2)
      ((ℬ ×ˢ 𝒟 : Finset (Finset ι × Finset σ)) : Set (Finset ι × Finset σ)) := by
    rintro ⟨B₁, D₁⟩ hp₁ ⟨B₂, D₂⟩ hp₂ hprod
    dsimp only at hprod
    simp only [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
    obtain ⟨b₁, hb₁⟩ := nonempty_of_mem_isSensitiveBlockFamily hℬ hp₁.1
    obtain ⟨d₁, hd₁⟩ := nonempty_of_mem_isSensitiveBlockFamily h𝒟 hp₁.2
    obtain ⟨b₂, hb₂⟩ := nonempty_of_mem_isSensitiveBlockFamily hℬ hp₂.1
    obtain ⟨d₂, hd₂⟩ := nonempty_of_mem_isSensitiveBlockFamily h𝒟 hp₂.2
    have hB : B₁ = B₂ := by
      ext i
      refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
      · have hm : (i, d₁) ∈ B₂ ×ˢ D₂ := hprod ▸ Finset.mem_product.mpr ⟨hi, hd₁⟩
        exact (Finset.mem_product.mp hm).1
      · have hm : (i, d₂) ∈ B₁ ×ˢ D₁ := hprod.symm ▸ Finset.mem_product.mpr ⟨hi, hd₂⟩
        exact (Finset.mem_product.mp hm).1
    have hD : D₁ = D₂ := by
      ext s
      refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
      · have hm : (b₁, s) ∈ B₂ ×ˢ D₂ := hprod ▸ Finset.mem_product.mpr ⟨hb₁, hs⟩
        exact (Finset.mem_product.mp hm).2
      · have hm : (b₂, s) ∈ B₁ ×ˢ D₁ := hprod.symm ▸ Finset.mem_product.mpr ⟨hb₂, hs⟩
        exact (Finset.mem_product.mp hm).2
    exact Prod.ext hB hD
  have hcardℱ : ℱ.card =
      pointwiseBlockSensitivity f (fun _ ↦ false) *
        pointwiseBlockSensitivity g (fun _ ↦ false) := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, hcardℬ, hcard𝒟]
  have hℱ : IsSensitiveBlockFamily (compBoolFun f g) (fun _ ↦ false) ℱ := by
    refine ⟨fun E hE ↦ ?_, fun E₁ hE₁ E₂ hE₂ hne ↦ ?_⟩
    · obtain ⟨⟨B, D⟩, hp, rfl⟩ := Finset.mem_image.mp hE
      obtain ⟨hB, hD⟩ := Finset.mem_product.mp hp
      have hinner : (fun i : ι ↦ g (fun s : σ ↦
          flipBlock (B ×ˢ D) (fun _ ↦ false) (i, s))) = flipBlock B (fun _ ↦ false) := by
        ext i
        by_cases hi : i ∈ B
        · have hslice : (fun s : σ ↦ flipBlock (B ×ˢ D) (fun _ ↦ false) (i, s)) =
              flipBlock D (fun _ ↦ false) := by
            ext s
            simp [hi]
          have hgD_ne : g (fun _ ↦ false) ≠ g (flipBlock D (fun _ ↦ false)) := h𝒟.1 D hD
          have hgD_true : g (flipBlock D (fun _ ↦ false)) = true := by
            rw [hg0] at hgD_ne
            cases hval : g (flipBlock D (fun _ ↦ false)) <;> simp_all
          rw [hslice, hgD_true, flipBlock_of_mem _ hi]
          rfl
        · have hslice : (fun s : σ ↦ flipBlock (B ×ˢ D) (fun _ ↦ false) (i, s)) =
              fun _ ↦ false := by
            ext s
            simp [hi]
          rw [hslice, hg0, flipBlock_of_notMem _ hi]
      rw [compBoolFun_false hf0 hg0, compBoolFun_apply, hinner]
      have hne := hℬ.1 B hB
      rwa [hf0] at hne
    · obtain ⟨⟨B₁, D₁⟩, hp₁, rfl⟩ := Finset.mem_image.mp hE₁
      obtain ⟨⟨B₂, D₂⟩, hp₂, rfl⟩ := Finset.mem_image.mp hE₂
      obtain ⟨hB₁, hD₁⟩ := Finset.mem_product.mp hp₁
      obtain ⟨hB₂, hD₂⟩ := Finset.mem_product.mp hp₂
      refine Finset.disjoint_left.mpr fun ⟨i, s⟩ hm₁ hm₂ ↦ ?_
      obtain ⟨hi₁, hs₁⟩ := Finset.mem_product.mp hm₁
      obtain ⟨hi₂, hs₂⟩ := Finset.mem_product.mp hm₂
      by_cases hB_eq : B₁ = B₂
      · have hD_ne : D₁ ≠ D₂ := fun hD_eq ↦ hne (by rw [hB_eq, hD_eq])
        exact Finset.disjoint_left.mp (h𝒟.2 D₁ hD₁ D₂ hD₂ hD_ne) hs₁ hs₂
      · exact Finset.disjoint_left.mp (hℬ.2 B₁ hB₁ B₂ hB₂ hB_eq) hi₁ hi₂
  exact hcardℱ ▸ le_pointwiseBlockSensitivity_of_isSensitiveBlockFamily hℱ

private lemma exists_iterComp_bounds.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} (hf0 : f (fun _ ↦ false) = false) (m : ℕ) :
    ∃ (σ : Type u) (_ : Fintype σ) (_ : DecidableEq σ) (F : (σ → Bool) → Bool),
      F (fun _ ↦ false) = false ∧
      realDegree F ≤ realDegree f ^ (m + 1) ∧
      pointwiseBlockSensitivity f (fun _ ↦ false) ^ (m + 1) ≤
        pointwiseBlockSensitivity F (fun _ ↦ false) := by
  induction m with
  | zero =>
    exact ⟨ι, inferInstance, inferInstance, f, hf0, by rw [pow_one], by rw [pow_one]⟩
  | succ m ih =>
    obtain ⟨σ, _, _, F, hF0, hdeg, hbs⟩ := ih
    refine ⟨ι × σ, inferInstance, inferInstance, compBoolFun f F,
      compBoolFun_false hf0 hF0, ?_, ?_⟩
    · calc
        realDegree (compBoolFun f F)
          ≤ realDegree f * realDegree F := realDegree_compBoolFun_le f F
        _ ≤ realDegree f * realDegree f ^ (m + 1) := Nat.mul_le_mul_left _ hdeg
        _ = realDegree f ^ (m + 2) := by ring
    · calc
        pointwiseBlockSensitivity f (fun _ ↦ false) ^ (m + 2)
          = pointwiseBlockSensitivity f (fun _ ↦ false) *
              pointwiseBlockSensitivity f (fun _ ↦ false) ^ (m + 1) := by ring
        _ ≤ pointwiseBlockSensitivity f (fun _ ↦ false) *
              pointwiseBlockSensitivity F (fun _ ↦ false) := Nat.mul_le_mul_left _ hbs
        _ ≤ pointwiseBlockSensitivity (compBoolFun f F) (fun _ ↦ false) :=
            mul_le_pointwiseBlockSensitivity_compBoolFun_false hf0 hF0

end Composition

/-! ### Tal's Sharp Quadratic Degree Bound and the Sensitivity Conjecture -/

section MainSensitivityResults

private def shiftCubeMap {ι : Type*} (x₀ z : ι → Bool) : ι → Bool :=
  fun i ↦ if x₀ i then !z i else z i

private lemma shiftCubeMap_false {ι : Type*} (x₀ : ι → Bool) :
    shiftCubeMap x₀ (fun _ ↦ false) = x₀ := by
  ext i
  cases hx : x₀ i <;> simp [shiftCubeMap, hx]

private lemma shiftCubeMap_flipBlock_false {ι : Type*} [DecidableEq ι] (x₀ : ι → Bool)
    (B : Finset ι) :
    shiftCubeMap x₀ (flipBlock B (fun _ ↦ false)) = flipBlock B x₀ := by
  ext i
  by_cases hi : i ∈ B <;> cases x₀ i <;> simp [shiftCubeMap, hi]

private lemma realDegree_shiftCubeMap_coord_le_one {ι : Type*} [Fintype ι]
    (x₀ : ι → Bool) (i : ι) :
    realDegree (fun z : ι → Bool ↦ shiftCubeMap x₀ z i) ≤ 1 := by
  rw [realDegree_eq_approxDegree_zero]
  cases hx : x₀ i
  · let q : MvPolynomial ι ℝ := MvPolynomial.X i
    have hq_deg : q.totalDegree ≤ 1 := (MvPolynomial.totalDegree_X i).le
    have hq_ev : ∀ z : ι → Bool, |evalBool q z - (shiftCubeMap x₀ z i).toReal| ≤ 0 := fun z ↦ by
      simp [q, shiftCubeMap, hx]
    exact (approxDegree_le_iff (le_refl (0 : ℝ)) _ _).mpr ⟨q, hq_deg, hq_ev⟩
  · let q : MvPolynomial ι ℝ := 1 + (-1 : ℝ) • MvPolynomial.X i
    have hq_deg : q.totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_add 1 _).trans ?_
      rw [MvPolynomial.totalDegree_one, zero_max]
      exact (MvPolynomial.totalDegree_smul_le _ _).trans (MvPolynomial.totalDegree_X i).le
    have hq_ev : ∀ z : ι → Bool, |evalBool q z - (shiftCubeMap x₀ z i).toReal| ≤ 0 := fun z ↦ by
      simp only [q, shiftCubeMap, hx, ↓reduceIte, evalBool_add, evalBool_one, evalBool_smul,
        evalBool_X, Bool.toReal_not]
      have hr : 1 + -1 * (z i).toReal - (1 - (z i).toReal) = 0 := by ring
      rw [hr, abs_zero]
    exact (approxDegree_le_iff (le_refl (0 : ℝ)) _ _).mpr ⟨q, hq_deg, hq_ev⟩

private lemma le_of_pow_le_sixteen_mul_pow {A B : ℕ}
    (h : ∀ m : ℕ, A ^ (m + 1) ≤ 16 * B ^ (m + 1)) : A ≤ B := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · have h0 := h 0
    simp at h0
    omega
  · by_contra! hlt
    have hAB : B + 1 ≤ A := hlt
    have hbern : ∀ k : ℕ, B ^ (k + 1) + (k + 1) * B ^ k ≤ (B + 1) ^ (k + 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc
          B ^ (k + 2) + (k + 2) * B ^ (k + 1)
            ≤ B ^ (k + 2) + (k + 2) * B ^ (k + 1) + (k + 1) * B ^ k := Nat.le_add_right _ _
          _ = (B ^ (k + 1) + (k + 1) * B ^ k) * (B + 1) := by ring
          _ ≤ (B + 1) ^ (k + 1) * (B + 1) := Nat.mul_le_mul_right (B + 1) ih
          _ = (B + 1) ^ (k + 2) := by ring
    let m : ℕ := 16 * B
    have h1 : B ^ (m + 1) + (m + 1) * B ^ m ≤ A ^ (m + 1) :=
      (hbern m).trans (Nat.pow_le_pow_left hAB (m + 1))
    have h2 : B ^ (m + 1) + (m + 1) * B ^ m = 17 * B ^ (m + 1) + B ^ m := by
      dsimp [m]; ring
    have hBm_pos : 0 < B ^ (m + 1) := Nat.pow_pos hB
    have hm_bound := h m
    omega

/-- **Tal's Block Sensitivity vs. Degree Bound**: for every Boolean function
$f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$ on a finite index type $\iota$,
$bs(f) \le \deg(f)^2$. -/
theorem blockSensitivity_le_realDegree_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    blockSensitivity f ≤ realDegree f ^ 2 := by
  obtain ⟨x₀, hx₀⟩ := exists_pointwiseBlockSensitivity_eq_blockSensitivity f
  let f₀ : (ι → Bool) → Bool :=
    if f x₀ then fun z ↦ !f (shiftCubeMap x₀ z) else fun z ↦ f (shiftCubeMap x₀ z)
  have hf₀_false : f₀ (fun _ ↦ false) = false := by
    cases hfx : f x₀ <;> simp [f₀, hfx, shiftCubeMap_false]
  have hf₀_deg : realDegree f₀ ≤ realDegree f := by
    have hbase : realDegree (fun z ↦ f (shiftCubeMap x₀ z)) ≤ realDegree f := by
      simpa using realDegree_comp_le f (shiftCubeMap x₀) (realDegree_shiftCubeMap_coord_le_one x₀)
    dsimp only [f₀]
    split_ifs
    · exact (realDegree_not _).trans_le hbase
    · exact hbase
  have hf₀_bs : blockSensitivity f ≤ pointwiseBlockSensitivity f₀ (fun _ ↦ false) := by
    obtain ⟨ℬ, hℬ, hcardℬ⟩ := exists_isSensitiveBlockFamily_card_eq f x₀
    have hℬ₀ : IsSensitiveBlockFamily f₀ (fun _ ↦ false) ℬ := by
      refine ⟨fun B hB ↦ ?_, hℬ.2⟩
      have hne := hℬ.1 B hB
      rw [hf₀_false]
      cases hfx : f x₀ <;> cases hfB : f (flipBlock B x₀) <;>
        simp_all [f₀, shiftCubeMap_flipBlock_false]
    rw [← hx₀, ← hcardℬ]
    exact le_pointwiseBlockSensitivity_of_isSensitiveBlockFamily hℬ₀
  refine le_of_pow_le_sixteen_mul_pow fun m ↦ ?_
  obtain ⟨σ, _, _, F, _, hF_deg, hF_bs⟩ := exists_iterComp_bounds hf₀_false m
  calc
    blockSensitivity f ^ (m + 1)
      ≤ pointwiseBlockSensitivity f₀ (fun _ ↦ false) ^ (m + 1) :=
        Nat.pow_le_pow_left hf₀_bs (m + 1)
    _ ≤ pointwiseBlockSensitivity F (fun _ ↦ false) := hF_bs
    _ ≤ blockSensitivity F := pointwiseBlockSensitivity_le_blockSensitivity F (fun _ ↦ false)
    _ ≤ 16 * realDegree F ^ 2 := blockSensitivity_le_sixteen_mul_realDegree_sq F
    _ ≤ 16 * (realDegree f₀ ^ (m + 1)) ^ 2 :=
        Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hF_deg 2)
    _ ≤ 16 * (realDegree f ^ (m + 1)) ^ 2 :=
        Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.pow_le_pow_left hf₀_deg (m + 1)) 2)
    _ = 16 * (realDegree f ^ 2) ^ (m + 1) := by ring

/-- **Nisan--Szegedy Block Sensitivity vs. Degree Bound**: for every Boolean function
$f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$ on a finite index type $\iota$,
$bs(f) \le 2\,\deg(f)^2$. -/
theorem blockSensitivity_le_two_mul_realDegree_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    blockSensitivity f ≤ 2 * realDegree f ^ 2 :=
  (blockSensitivity_le_realDegree_sq f).trans (by omega)

/-- **Quartic Block Sensitivity Bound**: for every Boolean function
$f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$ on a finite index type $\iota$,
$bs(f) \le s(f)^4$. -/
theorem blockSensitivity_le_booleanSensitivity_pow_four {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    blockSensitivity f ≤ booleanSensitivity f ^ 4 := by
  calc
    blockSensitivity f ≤ realDegree f ^ 2 := blockSensitivity_le_realDegree_sq f
    _ ≤ (booleanSensitivity f ^ 2) ^ 2 :=
        Nat.pow_le_pow_left (realDegree_le_booleanSensitivity_sq f) 2
    _ = booleanSensitivity f ^ 4 := by ring

/-- Specialization of `PaperLib.BooleanFunction.blockSensitivity_le_booleanSensitivity_pow_four`
to $(\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathrm{Bool}$. -/
theorem blockSensitivity_le_booleanSensitivity_pow_four_fin {n : ℕ}
    (f : (Fin n → Bool) → Bool) :
    blockSensitivity f ≤ booleanSensitivity f ^ 4 :=
  blockSensitivity_le_booleanSensitivity_pow_four f

end MainSensitivityResults

end BooleanFunction

end PaperLib

end BooleanFunctionSection
