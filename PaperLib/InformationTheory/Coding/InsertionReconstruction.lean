module

public import PaperLib.InformationTheory.Coding.InsertionBall
public import PaperLib.InformationTheory.Coding.AlonDeletionCode
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic.Ring

/-!
# Insertion Reconstruction Codes, Read Coverage, and Optimal Redundancy

This module develops Levenshtein-style sequence reconstruction codes for insertion channels:
read coverage `Set.readCoverage` of a block code, $(t, N)$-insertion reconstruction codes
`Set.IsInsertionReconstructionCode`, equivalence with $t$-deletion codes at $N = 1$, extremal
cardinality `Set.maxInsertionReconstructionCard` ($M^+(n, t, N)$), optimal insertion redundancy
`Set.optimalInsertionRedundancy` ($r^+(n, t, N)$), alphabet-equivalence invariance, vanishing of
single-insertion redundancy for $N \ge 3$, and the binary $(1, 1)$-insertion reconstruction upper
and lower redundancy bounds $\log_2 n - \log_2 6 \le r^+(n, 1, 1) \le \log_2(n + 1)$.

## Main declarations

* `Set.readCoverage`, `Set.readCoverage_def`, `Set.card_inter_insertionBall_le_readCoverage`,
  `Set.readCoverage_le_iff`, `Set.readCoverage_mono_set`,
  `Set.readCoverage_le_insertionBallInterMax`, `Set.readCoverage_univ`: read coverage
  $\mathrm{RC}_t(C)$ and extremal properties.
* `Set.IsInsertionReconstructionCode`, `Set.isInsertionReconstructionCode_def`,
  `Set.isInsertionReconstructionCode_iff_forall`, `Set.IsInsertionReconstructionCode.subset`,
  `Set.IsInsertionReconstructionCode.mono_reads`,
  `Set.isInsertionReconstructionCode_one_iff_isDeletionCode`,
  `Set.isInsertionReconstructionCode_univ_iff`, `Set.isInsertionReconstructionCode_map_equiv`:
  $(t, N)$-insertion reconstruction codes and $N = 1$ deletion equivalence.
* `Set.maxInsertionReconstructionCard`, `Set.maxInsertionReconstructionCard_def`,
  `Set.card_le_maxInsertionReconstructionCard`,
  `Set.exists_finset_card_eq_maxInsertionReconstructionCard`,
  `Set.one_le_maxInsertionReconstructionCard`, `Set.maxInsertionReconstructionCard_le_pow`,
  `Set.maxInsertionReconstructionCard_mono`, `Set.maxInsertionReconstructionCard_congr`:
  maximum code size $M^+(n, t, N)$ and its invariants.
* `Set.optimalInsertionRedundancy`, `Set.optimalInsertionRedundancy_def`,
  `Set.optimalInsertionRedundancy_nonneg`, `Set.optimalInsertionRedundancy_antitone`,
  `Set.optimalInsertionRedundancy_le_of_code`,
  `Set.le_optimalInsertionRedundancy_of_forall_card_le`,
  `Set.optimalInsertionRedundancy_eq_zero_of_lt`, `Set.optimalInsertionRedundancy_congr`:
  optimal insertion redundancy $r^+(n, t, N)$.
* `Set.card_le_of_isInsertionReconstructionCode_one`,
  `Set.optimalInsertionRedundancy_one_eq_zero_of_ge_three`,
  `Set.optimalInsertionRedundancy_one_upper`, `Set.optimalInsertionRedundancy_one_lower`:
  single-insertion redundancy bounds for $N = 1$ and $N \ge 3$.
* `Set.optimalInsertionRedundancy_bool_witness`: positive and sharpness `Bool` witnesses.

## References

* Zuo Ye, Xin Liu, Xiande Zhang, Gennian Ge, *Reconstruction of Sequences Distorted by Two
  Insertions*, arXiv:2302.09798 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Set

/-! ### 1. Read coverage and insertion reconstruction codes -/

section CoverageAndCodes

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

/-- The *read coverage* $\mathrm{RC}_t(C)$ of a block code $C \subseteq \alpha^n$ under $t$
insertions: the maximum intersection cardinality $\lvert I_t(x) \cap I_t(y)\rvert$ over pairs of
distinct codewords $x \neq y$ in $C$ (taking value $0$ if $|C| \le 1$). -/
noncomputable def readCoverage (C : Set (Fin n → α)) (t : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧
    k = (List.insertionBall (List.ofFn x) t ∩ List.insertionBall (List.ofFn y) t).card}

/-- Definitional expansion of `Set.readCoverage`. -/
theorem readCoverage_def (C : Set (Fin n → α)) (t : ℕ) :
    readCoverage C t = sSup {k : ℕ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧
      k = (List.insertionBall (List.ofFn x) t ∩
        List.insertionBall (List.ofFn y) t).card} := by rfl

private lemma bddAbove_readCoverage (C : Set (Fin n → α)) (t : ℕ) :
    BddAbove {k : ℕ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧
      k = (List.insertionBall (List.ofFn x) t ∩ List.insertionBall (List.ofFn y) t).card} :=
  ⟨List.insertionBallInterMax α n t, by
    rintro k ⟨x, _, y, _, hne, rfl⟩
    exact List.card_inter_insertionBall_le_insertionBallInterMax
      List.length_ofFn List.length_ofFn (fun h ↦ hne (List.ofFn_inj.mp h)) t⟩

/-- Any two distinct codewords `x, y ∈ C` have insertion-ball intersection bounded by
`Set.readCoverage C t`. -/
theorem card_inter_insertionBall_le_readCoverage {C : Set (Fin n → α)} {x y : Fin n → α}
    (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) (t : ℕ) :
    (List.insertionBall (List.ofFn x) t ∩ List.insertionBall (List.ofFn y) t).card ≤
      readCoverage C t := by
  rw [readCoverage_def]
  refine le_csSup (bddAbove_readCoverage C t) ?_
  exact ⟨x, hx, y, hy, hne, rfl⟩

/-- Upper-bound characterization of `Set.readCoverage C t ≤ M`. -/
theorem readCoverage_le_iff {C : Set (Fin n → α)} {t M : ℕ} :
    readCoverage C t ≤ M ↔ ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
      (List.insertionBall (List.ofFn x) t ∩ List.insertionBall (List.ofFn y) t).card ≤ M := by
  refine ⟨fun h x hx y hy hne ↦ (card_inter_insertionBall_le_readCoverage hx hy hne t).trans h,
    fun h ↦ ?_⟩
  rw [readCoverage_def]
  by_cases hne : ({k : ℕ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧
      k = (List.insertionBall (List.ofFn x) t ∩
        List.insertionBall (List.ofFn y) t).card}).Nonempty
  · refine csSup_le hne fun _ hk ↦ ?_
    rcases hk with ⟨x, hx, y, hy, hxy, rfl⟩
    exact h x hx y hy hxy
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, sSup_empty]; exact Nat.zero_le M

/-- Monotonicity of `Set.readCoverage` under code inclusion. -/
theorem readCoverage_mono_set {C₁ C₂ : Set (Fin n → α)} (hsub : C₁ ⊆ C₂) (t : ℕ) :
    readCoverage C₁ t ≤ readCoverage C₂ t :=
  readCoverage_le_iff.mpr fun _ hx _ hy hne ↦
    card_inter_insertionBall_le_readCoverage (hsub hx) (hsub hy) hne t

/-- The read coverage of any code is bounded above by `List.insertionBallInterMax α n t`. -/
theorem readCoverage_le_insertionBallInterMax (C : Set (Fin n → α)) (t : ℕ) :
    readCoverage C t ≤ List.insertionBallInterMax α n t :=
  readCoverage_le_iff.mpr fun _ _ _ _ hne ↦ List.card_inter_insertionBall_le_insertionBallInterMax
    List.length_ofFn List.length_ofFn (fun h ↦ hne (List.ofFn_inj.mp h)) t

/-- The read coverage of the full code `Set.univ` equals `List.insertionBallInterMax α n t`. -/
theorem readCoverage_univ (t : ℕ) :
    readCoverage (Set.univ : Set (Fin n → α)) t = List.insertionBallInterMax α n t := by
  refine le_antisymm (readCoverage_le_insertionBallInterMax _ _) ?_
  rw [List.insertionBallInterMax_def]; refine Finset.sup_le fun p hp ↦ ?_
  obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hp; obtain ⟨hw₁, hw₂⟩ := Finset.mem_product.mp hmem
  rw [List.mem_wordsOfLength] at hw₁ hw₂
  let x : Fin n → α := fun i ↦ p.1[i.val]'(by omega)
  let y : Fin n → α := fun i ↦ p.2[i.val]'(by omega)
  have hx : List.ofFn x = p.1 := List.ext_getElem (by simp [hw₁]) fun i _ _ ↦ by simp [x]
  have hy : List.ofFn y = p.2 := List.ext_getElem (by simp [hw₂]) fun i _ _ ↦ by simp [y]
  rw [← hx, ← hy]; exact card_inter_insertionBall_le_readCoverage (Set.mem_univ x)
    (Set.mem_univ y) (fun h ↦ hne (hx ▸ hy ▸ congrArg List.ofFn h)) t

/-- A block code $C \subseteq \alpha^n$ is a *$(t, N)$-insertion reconstruction code* if every $N$
distinct channel reads in $I_t(x)$ uniquely identify $x \in C$, i.e., `readCoverage C t < N`. -/
def IsInsertionReconstructionCode (C : Set (Fin n → α)) (t N : ℕ) : Prop := readCoverage C t < N

/-- Definitional characterization of `Set.IsInsertionReconstructionCode`. -/
theorem isInsertionReconstructionCode_def (C : Set (Fin n → α)) (t N : ℕ) :
    IsInsertionReconstructionCode C t N ↔ readCoverage C t < N := by rfl

/-- Pairwise insertion-ball intersection characterization of `Set.IsInsertionReconstructionCode`. -/
@[simp, grind =]
theorem isInsertionReconstructionCode_iff_forall {C : Set (Fin n → α)} {t N : ℕ} :
    IsInsertionReconstructionCode C t N ↔ 1 ≤ N ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
      (List.insertionBall (List.ofFn x) t ∩ List.insertionBall (List.ofFn y) t).card < N := by
  rw [isInsertionReconstructionCode_def]
  refine ⟨fun h ↦ ⟨by omega, fun x hx y hy hne ↦
    (card_inter_insertionBall_le_readCoverage hx hy hne t).trans_lt h⟩, fun ⟨hN, h⟩ ↦ ?_⟩
  have := readCoverage_le_iff.mpr fun x hx y hy hne ↦ Nat.le_sub_one_of_lt (h x hx y hy hne)
  omega

/-- Subcodes of $(t, N)$-insertion reconstruction codes remain $(t, N)$-insertion reconstruction
codes. -/
theorem IsInsertionReconstructionCode.subset {C₁ C₂ : Set (Fin n → α)} {t N : ℕ}
    (hsub : C₁ ⊆ C₂) (h : IsInsertionReconstructionCode C₂ t N) :
    IsInsertionReconstructionCode C₁ t N := (readCoverage_mono_set hsub t).trans_lt h

/-- Monotonicity of insertion reconstruction in the number of reads `N`. -/
theorem IsInsertionReconstructionCode.mono_reads {C : Set (Fin n → α)} {t N₁ N₂ : ℕ}
    (hN : N₁ ≤ N₂) (h : IsInsertionReconstructionCode C t N₁) :
    IsInsertionReconstructionCode C t N₂ := lt_of_lt_of_le h hN

/-- With a single read (`N = 1`), $(t, 1)$-insertion reconstruction codes over a nonempty finite
alphabet coincide with $t$-deletion codes (`PaperLib.Set.IsDeletionCode`). -/
theorem isInsertionReconstructionCode_one_iff_isDeletionCode [Nonempty α]
    (C : Set (Fin n → α)) (t : ℕ) :
    IsInsertionReconstructionCode C t 1 ↔ PaperLib.Set.IsDeletionCode C t := by
  rw [isInsertionReconstructionCode_iff_forall]; simp only [le_refl, true_and, Nat.lt_one_iff,
    Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
  rcases le_or_gt t n with htn | hnt
  · rw [PaperLib.Set.isDeletionCode_iff_lcsLength htn]
    refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ forall_congr' fun _ ↦ ?_
    rw [List.inter_insertionBall_nonempty_iff (List.length_ofFn.trans List.length_ofFn.symm) t,
      List.levenshteinWordDist_def, List.length_ofFn, List.length_ofFn, max_self]
    have hlcs := List.lcsLength_le_length_left (List.ofFn x) (List.ofFn y)
    rw [List.length_ofFn] at hlcs; omega
  · refine ⟨fun h x hx y hy w _ _ _ ↦ by_contra fun hne ↦ h x hx y hy hne ?_,
      fun h x hx y hy hne ↦ absurd (h x hx y hy [] (by simp only [List.length_nil]; omega)
        (List.nil_sublist _) (List.nil_sublist _)) hne⟩
    rw [List.inter_insertionBall_nonempty_iff (List.length_ofFn.trans List.length_ofFn.symm) t]
    have hd := List.levenshteinWordDist_le_length (List.ofFn x) (List.ofFn y)
    rw [List.length_ofFn, List.length_ofFn, max_self] at hd; omega

/-- The entire ambient space `Fin n → α` is a $(t, N)$-insertion reconstruction code if and only
if `List.insertionBallInterMax α n t < N`. -/
theorem isInsertionReconstructionCode_univ_iff (t N : ℕ) :
    IsInsertionReconstructionCode (Set.univ : Set (Fin n → α)) t N ↔
      List.insertionBallInterMax α n t < N := by
  rw [isInsertionReconstructionCode_def, readCoverage_univ]

end CoverageAndCodes

private lemma insertionBall_map_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (x : List α) (t : ℕ) :
    List.insertionBall (x.map e) t = (List.insertionBall x t).image (List.map e) := by
  ext z; simp only [List.mem_insertionBall_iff, Finset.mem_image, List.length_map]
  refine ⟨fun ⟨hl, hs⟩ ↦ ⟨z.map e.symm,
      ⟨by simp [hl], by simpa [List.map_map] using hs.map e.symm⟩, by simp [List.map_map]⟩, ?_⟩
  rintro ⟨w, ⟨hl, hs⟩, rfl⟩
  exact ⟨by simp [hl], hs.map e⟩

/-- Alphabet-equivalence invariance of `Set.IsInsertionReconstructionCode`. -/
theorem isInsertionReconstructionCode_map_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) {n t N : ℕ} {C : Set (Fin n → α)} :
    IsInsertionReconstructionCode ((fun x : Fin n → α ↦ e ∘ x) '' C) t N ↔
      IsInsertionReconstructionCode C t N := by
  have hm (z : Fin n → α) : List.ofFn (e ∘ z) = (List.ofFn z).map e := List.map_ofFn.symm
  have hcard (x y : Fin n → α) :
      (List.insertionBall (List.ofFn (e ∘ x)) t ∩ List.insertionBall (List.ofFn (e ∘ y)) t).card =
        (List.insertionBall (List.ofFn x) t ∩ List.insertionBall (List.ofFn y) t).card := by
    rw [hm x, hm y, insertionBall_map_equiv, insertionBall_map_equiv,
      ← Finset.image_inter _ _ (List.map_injective_iff.mpr e.injective)]
    exact Finset.card_image_of_injective _ (List.map_injective_iff.mpr e.injective)
  simp only [isInsertionReconstructionCode_iff_forall, Set.mem_image]
  refine ⟨fun ⟨hN, h⟩ ↦ ⟨hN, fun x hx y hy hne ↦ hcard x y ▸ h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    fun heq ↦ hne (funext fun i ↦ e.injective (congrFun heq i))⟩, fun ⟨hN, h⟩ ↦ ⟨hN, ?_⟩⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  exact hcard x y ▸ h x hx y hy fun heq ↦ hne (heq ▸ rfl)

/-! ### 2. Maximum code cardinality and optimal insertion redundancy -/

/-- Maximum cardinality $M^+(n, t, N)$ of a $(t, N)$-insertion reconstruction code in $\alpha^n$
(taking value $0$ when $N = 0$). -/
noncomputable def maxInsertionReconstructionCard (α : Type*) [Fintype α] [DecidableEq α]
    (n t N : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ C : Finset (Fin n → α),
    IsInsertionReconstructionCode (C : Set (Fin n → α)) t N ∧ C.card = k}

/-- Definitional expansion of `Set.maxInsertionReconstructionCard`. -/
theorem maxInsertionReconstructionCard_def (α : Type*) [Fintype α] [DecidableEq α] (n t N : ℕ) :
    maxInsertionReconstructionCard α n t N =
      sSup {k : ℕ | ∃ C : Finset (Fin n → α),
        IsInsertionReconstructionCode (C : Set (Fin n → α)) t N ∧ C.card = k} := by rfl

private lemma bddAbove_maxCard (α : Type*) [Fintype α] [DecidableEq α] (n t N : ℕ) :
    BddAbove {k : ℕ | ∃ C : Finset (Fin n → α),
      IsInsertionReconstructionCode (C : Set (Fin n → α)) t N ∧ C.card = k} :=
  ⟨(Fintype.card α) ^ n, by
    rintro k ⟨C, _, rfl⟩
    exact (Finset.card_le_univ C).trans_eq (by simp)⟩

/-- Every $(t, N)$-insertion reconstruction code `C` satisfies
`C.card ≤ maxInsertionReconstructionCard α n t N`. -/
theorem card_le_maxInsertionReconstructionCard {α : Type*} [Fintype α] [DecidableEq α]
    {n t N : ℕ} {C : Finset (Fin n → α)}
    (hC : IsInsertionReconstructionCode (C : Set (Fin n → α)) t N) :
    C.card ≤ maxInsertionReconstructionCard α n t N := by
  rw [maxInsertionReconstructionCard_def]
  exact le_csSup (bddAbove_maxCard α n t N) ⟨C, hC, rfl⟩

/-- Whenever `1 ≤ N`, there exists a $(t, N)$-insertion reconstruction code attaining the maximum
cardinality `maxInsertionReconstructionCard α n t N`. -/
theorem exists_finset_card_eq_maxInsertionReconstructionCard (α : Type*) [Fintype α]
    [DecidableEq α] {n t N : ℕ} (hN : 1 ≤ N) :
    ∃ C : Finset (Fin n → α), IsInsertionReconstructionCode (C : Set (Fin n → α)) t N ∧
      C.card = maxInsertionReconstructionCard α n t N := by
  have hne : ({k : ℕ | ∃ C : Finset (Fin n → α),
      IsInsertionReconstructionCode (C : Set (Fin n → α)) t N ∧ C.card = k}).Nonempty :=
    ⟨0, ∅, isInsertionReconstructionCode_iff_forall.mpr ⟨hN, fun _ hx ↦ absurd hx (by simp)⟩, rfl⟩
  obtain ⟨C, hC, hcard⟩ := Nat.sSup_mem hne (bddAbove_maxCard α n t N)
  exact ⟨C, hC, hcard⟩

/-- Over a nonempty finite alphabet with `1 ≤ N`, `maxInsertionReconstructionCard α n t N ≥ 1`. -/
theorem one_le_maxInsertionReconstructionCard (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (n t : ℕ) {N : ℕ} (hN : 1 ≤ N) : 1 ≤ maxInsertionReconstructionCard α n t N := by
  obtain ⟨a⟩ := ‹Nonempty α›; let C : Finset (Fin n → α) := {fun _ ↦ a}
  have hC : IsInsertionReconstructionCode (C : Set (Fin n → α)) t N :=
    isInsertionReconstructionCode_iff_forall.mpr ⟨hN, fun x hx y hy hne ↦ by
      simp only [C, Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      exact absurd (hx.trans hy.symm) hne⟩
  have hle := card_le_maxInsertionReconstructionCard hC
  simpa [C] using hle

/-- Universal upper bound `maxInsertionReconstructionCard α n t N ≤ (Fintype.card α) ^ n`. -/
theorem maxInsertionReconstructionCard_le_pow (α : Type*) [Fintype α] [DecidableEq α]
    (n t N : ℕ) : maxInsertionReconstructionCard α n t N ≤ (Fintype.card α) ^ n := by
  rw [maxInsertionReconstructionCard_def]
  by_cases hne : ({k : ℕ | ∃ C : Finset (Fin n → α),
      IsInsertionReconstructionCode (C : Set (Fin n → α)) t N ∧ C.card = k}).Nonempty
  · exact csSup_le hne fun _ ⟨C, _, hcard⟩ ↦ hcard ▸ (Finset.card_le_univ C).trans_eq (by simp)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, sSup_empty]; exact Nat.zero_le _

/-- Monotonicity of `maxInsertionReconstructionCard` in the number of reads `N`. -/
theorem maxInsertionReconstructionCard_mono (α : Type*) [Fintype α] [DecidableEq α] (n t : ℕ)
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    maxInsertionReconstructionCard α n t N₁ ≤ maxInsertionReconstructionCard α n t N₂ := by
  rcases Nat.eq_zero_or_pos N₁ with rfl | hN₁
  · have hemp : {k : ℕ | ∃ C : Finset (Fin n → α),
        IsInsertionReconstructionCode (C : Set (Fin n → α)) t 0 ∧ C.card = k} = ∅ := by
      ext k; simp only [Set.mem_ofPred_eq, isInsertionReconstructionCode_iff_forall,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, ⟨h1, _⟩, _⟩; omega
    rw [maxInsertionReconstructionCard_def, hemp, sSup_empty]; exact Nat.zero_le _
  · obtain ⟨C, hC, hcard⟩ := exists_finset_card_eq_maxInsertionReconstructionCard α hN₁
    exact hcard ▸ card_le_maxInsertionReconstructionCard (hC.mono_reads hN)

private lemma maxInsertionReconstructionCard_le_of_equiv {γ δ : Type*} [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] (f : γ ≃ δ) (n t N : ℕ) :
    maxInsertionReconstructionCard γ n t N ≤ maxInsertionReconstructionCard δ n t N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hemp : {k : ℕ | ∃ C : Finset (Fin n → γ),
        IsInsertionReconstructionCode (C : Set (Fin n → γ)) t 0 ∧ C.card = k} = ∅ := by
      ext k; simp only [Set.mem_ofPred_eq, isInsertionReconstructionCode_iff_forall,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, ⟨h1, _⟩, _⟩; omega
    rw [maxInsertionReconstructionCard_def, hemp, sSup_empty]; exact Nat.zero_le _
  · obtain ⟨C, hC, hcard⟩ := exists_finset_card_eq_maxInsertionReconstructionCard γ hN
    let emb : (Fin n → γ) ↪ (Fin n → δ) :=
      ⟨fun x ↦ f ∘ x, fun _ _ h ↦ funext fun i ↦ f.injective (congrFun h i)⟩
    have hcoe : ((C.map emb : Finset (Fin n → δ)) : Set (Fin n → δ)) =
        (fun x : Fin n → γ ↦ f ∘ x) '' (C : Set (Fin n → γ)) := by
      ext y; simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe]; rfl
    rw [← hcard, ← Finset.card_map emb]
    refine card_le_maxInsertionReconstructionCard ?_
    rw [hcoe, isInsertionReconstructionCode_map_equiv f]; exact hC

/-- Alphabet-equivalence invariance of `Set.maxInsertionReconstructionCard`. -/
theorem maxInsertionReconstructionCard_congr {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (n t N : ℕ) :
    maxInsertionReconstructionCard α n t N = maxInsertionReconstructionCard β n t N :=
  le_antisymm (maxInsertionReconstructionCard_le_of_equiv e n t N)
    (maxInsertionReconstructionCard_le_of_equiv e.symm n t N)

/-- The *optimal insertion redundancy* $r^+(n, t, N) = n - \log_q M^+(n, t, N)$ over a finite
alphabet $\alpha$ of size $q = |\alpha|$. -/
noncomputable def optimalInsertionRedundancy (α : Type*) [Fintype α] [DecidableEq α]
    (n t N : ℕ) : ℝ :=
  (n : ℝ) - Real.logb (Fintype.card α) (maxInsertionReconstructionCard α n t N)

/-- Definitional expansion of `Set.optimalInsertionRedundancy`. -/
theorem optimalInsertionRedundancy_def (α : Type*) [Fintype α] [DecidableEq α] (n t N : ℕ) :
    optimalInsertionRedundancy α n t N =
      (n : ℝ) - Real.logb (Fintype.card α) (maxInsertionReconstructionCard α n t N) := by rfl

private lemma logb_nat_nonneg (q m : ℕ) : 0 ≤ Real.logb (q : ℝ) (m : ℝ) := by
  rcases Nat.lt_or_ge 1 q with hq | hq
  · rcases Nat.eq_zero_or_pos m with rfl | hm <;>
      [simp; exact Real.logb_nonneg (by exact_mod_cast hq) (by exact_mod_cast hm)]
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq with rfl | rfl <;>
      simp [Real.logb_zero_left, Real.logb_one_left]

private lemma logb_nat_mono {q a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.logb (q : ℝ) (a : ℝ) ≤ Real.logb (q : ℝ) (b : ℝ) := by
  rcases Nat.lt_or_ge 1 q with hq | hq
  · exact Real.logb_le_logb_of_le (by exact_mod_cast hq)
      (by exact_mod_cast ha) (by exact_mod_cast hab)
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq with rfl | rfl <;>
      simp [Real.logb_zero_left, Real.logb_one_left]

/-- Nonnegativity of `Set.optimalInsertionRedundancy`. -/
theorem optimalInsertionRedundancy_nonneg (α : Type*) [Fintype α] [DecidableEq α] (n t N : ℕ) :
    0 ≤ optimalInsertionRedundancy α n t N := by
  rw [optimalInsertionRedundancy_def]
  rcases Nat.lt_or_ge 1 (Fintype.card α) with hq | hq
  · have hqr : (1 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast hq
    rcases Nat.eq_zero_or_pos (maxInsertionReconstructionCard α n t N) with hM | hM
    · simp [hM]
    · have hlog := Real.logb_le_logb_of_le hqr (by exact_mod_cast hM)
        (by exact_mod_cast maxInsertionReconstructionCard_le_pow α n t N :
          (maxInsertionReconstructionCard α n t N : ℝ) ≤ (Fintype.card α : ℝ) ^ (n : ℕ))
      rw [Real.logb_pow, Real.logb_self_eq_one hqr, mul_one] at hlog; linarith
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq with h0 | h1
    · simp [h0, Real.logb_zero_left]
    · simp [h1, Real.logb_one_left]

/-- Antitonicity of `Set.optimalInsertionRedundancy` in the number of reads `N`. -/
theorem optimalInsertionRedundancy_antitone (α : Type*) [Fintype α] [DecidableEq α] (n t : ℕ)
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    optimalInsertionRedundancy α n t N₂ ≤ optimalInsertionRedundancy α n t N₁ := by
  rw [optimalInsertionRedundancy_def, optimalInsertionRedundancy_def]
  rcases Nat.eq_zero_or_pos (maxInsertionReconstructionCard α n t N₁) with h0 | hpos <;>
    [simp [h0, logb_nat_nonneg];
     exact sub_le_sub_left (logb_nat_mono hpos (maxInsertionReconstructionCard_mono α n t hN)) _]

/-- Any finite $(t, N)$-insertion reconstruction code `C` yields an upper bound on
`optimalInsertionRedundancy α n t N`. -/
theorem optimalInsertionRedundancy_le_of_code {α : Type*} [Fintype α] [DecidableEq α] {n t N : ℕ}
    {C : Finset (Fin n → α)} (hC : IsInsertionReconstructionCode (C : Set (Fin n → α)) t N) :
    optimalInsertionRedundancy α n t N ≤ (n : ℝ) - Real.logb (Fintype.card α) C.card := by
  rw [optimalInsertionRedundancy_def]
  rcases Nat.eq_zero_or_pos C.card with h0 | hpos <;>
    [simp [h0, logb_nat_nonneg];
     exact sub_le_sub_left (logb_nat_mono hpos (card_le_maxInsertionReconstructionCard hC)) _]

/-- Any uniform upper bound `C.card ≤ U` on all $(t, N)$-insertion reconstruction codes yields a
lower bound on `optimalInsertionRedundancy α n t N`. -/
theorem le_optimalInsertionRedundancy_of_forall_card_le {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 1 < Fintype.card α) {n t N : ℕ} (hN : 1 ≤ N) {U : ℝ}
    (hU : ∀ C : Finset (Fin n → α),
      IsInsertionReconstructionCode (C : Set (Fin n → α)) t N → (C.card : ℝ) ≤ U) :
    (n : ℝ) - Real.logb (Fintype.card α) U ≤ optimalInsertionRedundancy α n t N := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨C, hC, hcard⟩ := exists_finset_card_eq_maxInsertionReconstructionCard α hN
  have h1 : 1 ≤ C.card := hcard.symm ▸ one_le_maxInsertionReconstructionCard α n t hN
  have hlog : Real.logb (Fintype.card α) (maxInsertionReconstructionCard α n t N) ≤
      Real.logb (Fintype.card α) U := hcard ▸
    Real.logb_le_logb_of_le (by exact_mod_cast hα) (by exact_mod_cast h1) (hU C hC)
  rw [optimalInsertionRedundancy_def]; linarith

/-- Whenever `List.insertionBallInterMax α n t < N` (and `1 < Fintype.card α`), the optimal
insertion redundancy vanishes. -/
theorem optimalInsertionRedundancy_eq_zero_of_lt {α : Type*} [Fintype α] [DecidableEq α]
    {n t N : ℕ} (hα : 1 < Fintype.card α) (hlt : List.insertionBallInterMax α n t < N) :
    optimalInsertionRedundancy α n t N = 0 := by
  have hU : IsInsertionReconstructionCode
      ((Finset.univ : Finset (Fin n → α)) : Set (Fin n → α)) t N := by
    simpa only [Finset.coe_univ] using (isInsertionReconstructionCode_univ_iff t N).mpr hlt
  have hmax : maxInsertionReconstructionCard α n t N = (Fintype.card α) ^ n :=
    le_antisymm (maxInsertionReconstructionCard_le_pow α n t N)
      (by simpa using card_le_maxInsertionReconstructionCard hU)
  rw [optimalInsertionRedundancy_def, hmax, Nat.cast_pow, Real.logb_pow,
    Real.logb_self_eq_one (by exact_mod_cast hα), mul_one, sub_self]

/-- Alphabet-equivalence invariance of `Set.optimalInsertionRedundancy`. -/
theorem optimalInsertionRedundancy_congr {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (n t N : ℕ) :
    optimalInsertionRedundancy α n t N = optimalInsertionRedundancy β n t N := by
  rw [optimalInsertionRedundancy_def, optimalInsertionRedundancy_def, Fintype.card_congr e,
    maxInsertionReconstructionCard_congr e n t N]

/-! ### 3. Single-insertion bounds for $N = 1$ and $N \ge 3$ -/

private def wordRuns {α : Type*} [DecidableEq α] : List α → ℕ
  | [] => 0
  | [_] => 1
  | a :: b :: t => if a = b then wordRuns (b :: t) else 1 + wordRuns (b :: t)

private lemma card_deletionBall_one_eq_wordRuns {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ w : List α, 1 ≤ w.length →
      ((List.wordsOfLength α (w.length - 1)).filter fun y ↦ y.Sublist w).card = wordRuns w
  | [], h => by simp at h
  | [a], _ => by
    change ((List.wordsOfLength α 0).filter fun y ↦ y.Sublist [a]).card = wordRuns [a]
    rw [show ((List.wordsOfLength α 0).filter fun y ↦ y.Sublist [a]) = {[]} by
        ext y; simp only [Finset.mem_filter, List.mem_wordsOfLength, List.length_eq_zero_iff,
          Finset.mem_singleton]
        exact ⟨And.left, fun h ↦ ⟨h, h ▸ List.nil_sublist _⟩⟩,
      Finset.card_singleton, wordRuns]
  | a :: b :: t, _ => by
    let D := (List.wordsOfLength α ((a :: b :: t).length - 1)).filter fun y ↦
      y.Sublist (a :: b :: t)
    let D' := (List.wordsOfLength α ((b :: t).length - 1)).filter fun y ↦ y.Sublist (b :: t)
    have hpart : D = insert (b :: t) (D'.image (a :: ·)) := by
      ext y; simp only [D, D', Finset.mem_filter, List.mem_wordsOfLength, Finset.mem_insert,
        Finset.mem_image, show (a :: b :: t).length - 1 = (b :: t).length by simp]
      refine ⟨fun ⟨hl, hs⟩ ↦ ?_, ?_⟩
      · rcases List.sublist_cons_iff.mp hs with hbt | ⟨y', rfl, hy'⟩
        exacts [Or.inl (hbt.eq_of_length hl),
          Or.inr ⟨y', ⟨by simp only [List.length_cons] at hl ⊢; omega, hy'⟩, rfl⟩]
      · rintro (rfl | ⟨y', ⟨hl, hs⟩, rfl⟩)
        exacts [⟨rfl, List.sublist_cons_self _ _⟩,
          ⟨by simp only [List.length_cons] at hl ⊢; omega, hs.cons_cons a⟩]
    have hc : (D'.image (a :: ·)).card = D'.card :=
      Finset.card_image_of_injective _ List.cons_injective
    have ih := card_deletionBall_one_eq_wordRuns (b :: t) (by simp)
    change D.card = wordRuns (a :: b :: t); rw [wordRuns]; split_ifs with hab
    · subst hab; have hmem : a :: t ∈ D'.image (a :: ·) := Finset.mem_image.mpr ⟨t,
        Finset.mem_filter.mpr ⟨(List.mem_wordsOfLength).mpr rfl, List.sublist_cons_self _ _⟩, rfl⟩
      rw [hpart, Finset.insert_eq_of_mem hmem, hc, ih]
    · have hnmem : b :: t ∉ D'.image (a :: ·) := fun h ↦
        let ⟨_, _, hy'⟩ := Finset.mem_image.mp h; hab (List.cons.inj hy').1
      rw [hpart, Finset.card_insert_of_notMem hnmem, hc, ih, Nat.add_comm]

private lemma wordRuns_ofFn_succ {α : Type*} [DecidableEq α] :
    ∀ (m : ℕ) (x : Fin (m + 1) → α), wordRuns (List.ofFn x) =
      1 + (Finset.univ.filter fun i : Fin m ↦ x i.castSucc ≠ x i.succ).card
  | 0, x => by simp [wordRuns]
  | m + 1, x => by
    have ih := wordRuns_ofFn_succ m (fun j ↦ x j.succ)
    rw [show List.ofFn x = x 0 :: x 1 :: List.ofFn (fun j : Fin m ↦ x j.succ.succ) by
        rw [List.ofFn_succ, List.ofFn_succ]; rfl, wordRuns,
      show x 1 :: List.ofFn (fun j : Fin m ↦ x j.succ.succ) =
        List.ofFn (fun j : Fin (m + 1) ↦ x j.succ) by rw [List.ofFn_succ]; rfl]
    simp only [Finset.card_filter] at ih ⊢
    rw [ih, Fin.sum_univ_succ]
    have htail : (∑ j : Fin m, if x j.succ.castSucc ≠ x j.succ.succ then 1 else 0) =
        ∑ j : Fin m, if (fun k ↦ x k.succ) j.castSucc ≠ (fun k ↦ x k.succ) j.succ then 1 else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by simp only [Fin.succ_castSucc]
    rw [htail, show x (Fin.castSucc (0 : Fin (m + 1))) = x 0 from rfl,
      show x (Fin.succ (0 : Fin (m + 1))) = x 1 from congrArg x (Fin.ext (by simp))]
    dsimp only
    by_cases h01 : x 0 = x 1 <;> simp [h01]

private def diffRecSeq {m : ℕ} (b : Bool) (d : Fin m → Bool) : ℕ → Bool
  | 0 => b
  | k + 1 => if h : k < m then if d ⟨k, h⟩ then !(diffRecSeq b d k) else diffRecSeq b d k else false

private def diffEquiv (m : ℕ) : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) where
  toFun x := (x 0, fun i ↦ decide (x i.castSucc ≠ x i.succ))
  invFun p := fun k ↦ diffRecSeq p.1 p.2 k.val
  left_inv x := by
    ext ⟨kv, hkv⟩
    have hrec : ∀ k (hk : k < m + 1),
        diffRecSeq (x 0) (fun i ↦ decide (x i.castSucc ≠ x i.succ)) k = x ⟨k, hk⟩ := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk; have hk1 : k < m := by omega
        have hprev := ih (Nat.lt_trans hk1 (Nat.lt_succ_self m))
        simp only [diffRecSeq, hk1, ↓reduceDIte, hprev]
        change (if decide (x ⟨k, Nat.lt_trans hk1 (Nat.lt_succ_self m)⟩ ≠ x ⟨k + 1, hk⟩) then
          !(x ⟨k, Nat.lt_trans hk1 (Nat.lt_succ_self m)⟩) else
          x ⟨k, Nat.lt_trans hk1 (Nat.lt_succ_self m)⟩) = x ⟨k + 1, hk⟩
        cases hx0 : x ⟨k, Nat.lt_trans hk1 (Nat.lt_succ_self m)⟩ <;>
          cases hx1 : x ⟨k + 1, hk⟩ <;> simp_all
    exact hrec kv hkv
  right_inv := fun ⟨b, d⟩ ↦ Prod.ext rfl (funext fun i ↦ by
    change decide (diffRecSeq b d i.val ≠ diffRecSeq b d (i.val + 1)) = d i
    simp only [diffRecSeq, i.isLt, ↓reduceDIte]
    cases diffRecSeq b d i.val <;> cases d i <;> rfl)

private lemma sum_sq_two_mul_weight_sub : ∀ m : ℕ, ∑ d : Fin m → Bool,
    (2 * ((Finset.univ.filter fun i : Fin m ↦ d i = true).card : ℝ) - (m : ℝ)) ^ 2 =
      (m : ℝ) * (2 : ℝ) ^ m
  | 0 => by simp
  | m + 1 => by
    let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
      ⟨fun d ↦ (d 0, fun i ↦ d i.succ), fun p ↦ Fin.cons p.1 p.2,
       fun d ↦ by ext i; cases i using Fin.cases <;> rfl,
       fun ⟨_, _⟩ ↦ Prod.ext rfl (by ext i; rfl)⟩
    have hwt (b : Bool) (d' : Fin m → Bool) :
        (Finset.univ.filter fun i : Fin (m + 1) ↦
          (Fin.cons b d' : Fin (m + 1) → Bool) i = true).card =
          (if b then 1 else 0) + (Finset.univ.filter fun i : Fin m ↦ d' i = true).card := by
      rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]; simp [Fin.cons_zero]
    rw [Fintype.sum_equiv e _ (fun p ↦ (2 * ((Finset.univ.filter fun i : Fin (m + 1) ↦
        (Fin.cons p.1 p.2 : Fin (m + 1) → Bool) i = true).card : ℝ) - ((m + 1 : ℕ) : ℝ)) ^ 2)
      (fun d ↦ by rw [show (Fin.cons (e d).1 (e d).2 : Fin (m + 1) → Bool) = d from e.left_inv d]),
      Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    have hrew (d' : Fin m → Bool) :
        (2 * ((Finset.univ.filter fun i : Fin (m + 1) ↦
          (Fin.cons true d' : Fin (m + 1) → Bool) i = true).card : ℝ) - ((m + 1 : ℕ) : ℝ)) ^ 2 +
        (2 * ((Finset.univ.filter fun i : Fin (m + 1) ↦
          (Fin.cons false d' : Fin (m + 1) → Bool) i = true).card : ℝ) -
          ((m + 1 : ℕ) : ℝ)) ^ 2 =
        2 * (2 * ((Finset.univ.filter fun i : Fin m ↦ d' i = true).card : ℝ) - m) ^ 2 + 2 := by
      rw [hwt true d', hwt false d']; push_cast
      simp only [↓reduceIte, zero_add]; ring
    simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, sum_sq_two_mul_weight_sub m,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]; push_cast; rw [pow_succ']; ring

private lemma card_filter_add_card_not {γ : Type*} (s : Finset γ) (p : γ → Prop)
    [DecidablePred p] : (s.filter p).card + (s.filter fun x ↦ ¬p x).card = s.card := by
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  calc ∑ x ∈ s, ((if p x then 1 else 0) + (if ¬p x then 1 else 0))
      = ∑ _x ∈ s, 1 := Finset.sum_congr rfl fun x _ ↦ by by_cases h : p x <;> simp [h]
    _ = s.card := by simp

private lemma card_le_of_isInsertionReconstructionCode_one_bool {n : ℕ} (hn : 1 ≤ n)
    {C : Finset (Fin n → Bool)} (hC : IsInsertionReconstructionCode (C : Set (Fin n → Bool)) 1 1) :
    (C.card : ℝ) ≤ 6 * (2 : ℝ) ^ n / (n : ℝ) := by
  have hdel := (isInsertionReconstructionCode_one_iff_isDeletionCode _ 1).mp hC
  let delBall (x : Fin n → Bool) := (List.wordsOfLength Bool (n - 1)).filter fun y ↦
    y.Sublist (List.ofFn x)
  have hdisj : (C : Set (Fin n → Bool)).PairwiseDisjoint delBall := fun x hx y hy hne ↦
    Finset.disjoint_left.mpr fun w hwx hwy ↦ by
      rw [Finset.mem_filter, List.mem_wordsOfLength] at hwx hwy
      exact hne (hdel x hx y hy w hwx.1 hwx.2 hwy.2)
  have hsum_runs : (∑ x ∈ C, wordRuns (List.ofFn x)) ≤ 2 ^ (n - 1) := calc
    _ = ∑ x ∈ C, (delBall x).card := Finset.sum_congr rfl fun x _ ↦ by
        simpa [delBall] using
          (card_deletionBall_one_eq_wordRuns (List.ofFn x) (by simpa using hn)).symm
    _ = (C.biUnion delBall).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (List.wordsOfLength Bool (n - 1)).card :=
        Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)
    _ = 2 ^ (n - 1) := by rw [List.card_wordsOfLength, Fintype.card_bool]
  let C_hi := C.filter fun x ↦ n ≤ 4 * wordRuns (List.ofFn x)
  let C_lo := C.filter fun x ↦ 4 * wordRuns (List.ofFn x) < n
  have hsplit : C.card = C_hi.card + C_lo.card := by
    simpa [C_hi, C_lo, not_le] using (card_filter_add_card_not C
      (fun x ↦ n ≤ 4 * wordRuns (List.ofFn x))).symm
  have hhi_nat : n * C_hi.card ≤ 2 * 2 ^ n := calc
    n * C_hi.card = ∑ _x ∈ C_hi, n := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ C_hi, 4 * wordRuns (List.ofFn x) :=
        Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2
    _ = 4 * ∑ x ∈ C_hi, wordRuns (List.ofFn x) := by rw [← Finset.mul_sum]
    _ ≤ 4 * ∑ x ∈ C, wordRuns (List.ofFn x) :=
        Nat.mul_le_mul_left 4 (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    _ ≤ 4 * 2 ^ (n - 1) := Nat.mul_le_mul_left 4 hsum_runs
    _ = 2 * 2 ^ n := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, mul_assoc, ← pow_succ', show n - 1 + 1 = n by omega]
  have hhi_real : (C_hi.card : ℝ) ≤ 2 * (2 : ℝ) ^ n / (n : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hn)]; exact_mod_cast (by simpa [mul_comm] using hhi_nat)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hlo_sub : C_lo.card ≤ ((Finset.univ : Finset (Fin (m + 1) → Bool)).filter
      fun x ↦ 4 * wordRuns (List.ofFn x) < m + 1).card :=
    Finset.card_le_card fun _ hx ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  let wt (d : Fin m → Bool) : ℕ := (Finset.univ.filter fun i : Fin m ↦ d i = true).card
  let D_lo : Finset (Fin m → Bool) := Finset.univ.filter fun d ↦ 4 * (1 + wt d) < m + 1
  have hcard_bij : ((Finset.univ : Finset (Fin (m + 1) → Bool)).filter
        fun x ↦ 4 * wordRuns (List.ofFn x) < m + 1).card = 2 * D_lo.card := by
    have heq_img : ((Finset.univ : Finset (Fin (m + 1) → Bool)).filter
          fun x ↦ 4 * wordRuns (List.ofFn x) < m + 1).image (diffEquiv m) =
        (Finset.univ : Finset Bool) ×ˢ D_lo := by
      ext ⟨b, d⟩
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product, D_lo]
      have hwt_fun (x : Fin (m + 1) → Bool) : wt (diffEquiv m x).2 =
          (Finset.univ.filter fun i : Fin m ↦ x i.castSucc ≠ x i.succ).card := by
        simp [wt, diffEquiv]
      refine ⟨fun ⟨x, hx, hxd⟩ ↦ ?_, fun hd ↦ ?_⟩
      · have h2 : (diffEquiv m x).2 = d := congrArg Prod.snd hxd
        rw [← h2, hwt_fun x, ← wordRuns_ofFn_succ m x]; exact hx
      · refine ⟨(diffEquiv m).symm (b, d), ?_, (diffEquiv m).apply_symm_apply (b, d)⟩
        have h2 : (diffEquiv m ((diffEquiv m).symm (b, d))).2 = d :=
          congrArg Prod.snd ((diffEquiv m).apply_symm_apply (b, d))
        rw [wordRuns_ofFn_succ, ← hwt_fun ((diffEquiv m).symm (b, d)), h2]; exact hd
    rw [← Finset.card_image_of_injective _ (diffEquiv m).injective, heq_img, Finset.card_product,
      Finset.card_univ, Fintype.card_bool]
  have hmarkov : (D_lo.card : ℝ) * ((m + 1 : ℝ) ^ 2 / 4) ≤ (m + 1 : ℝ) * (2 : ℝ) ^ m := calc
    _ = ∑ _d ∈ D_lo, (m + 1 : ℝ) ^ 2 / 4 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ d ∈ D_lo, (2 * (wt d : ℝ) - (m : ℝ)) ^ 2 := Finset.sum_le_sum fun d hd ↦ by
      have hd_lt := (Finset.mem_filter.mp hd).2
      have hd_real : 4 * (1 + (wt d : ℝ)) ≤ (m : ℝ) := by
        exact_mod_cast (by omega : 4 * (1 + wt d) ≤ m)
      have hdiff : (m + 1 : ℝ) / 2 ≤ (m : ℝ) - 2 * (wt d : ℝ) := by linarith
      have hsq : ((m + 1 : ℝ) / 2) ^ 2 ≤ ((m : ℝ) - 2 * (wt d : ℝ)) ^ 2 := by
        have : 0 ≤ (m + 1 : ℝ) / 2 := by positivity
        nlinarith
      linarith [show ((m + 1 : ℝ) / 2) ^ 2 = (m + 1 : ℝ) ^ 2 / 4 by ring,
        show ((m : ℝ) - 2 * (wt d : ℝ)) ^ 2 = (2 * (wt d : ℝ) - (m : ℝ)) ^ 2 by ring]
    _ ≤ ∑ d : Fin m → Bool, (2 * (wt d : ℝ) - (m : ℝ)) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
    _ = (m : ℝ) * (2 : ℝ) ^ m := sum_sq_two_mul_weight_sub m
    _ ≤ (m + 1 : ℝ) * (2 : ℝ) ^ m := by gcongr; linarith
  have hD_le : (D_lo.card : ℝ) ≤ 4 * (2 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    have h4 := mul_le_mul_of_nonneg_left hmarkov (by norm_num : (0 : ℝ) ≤ 4)
    have hmul : (D_lo.card : ℝ) * (m + 1 : ℝ) * (m + 1 : ℝ) ≤ (4 * (2 : ℝ) ^ m) * (m + 1 : ℝ) := by
      linarith [show 4 * ((D_lo.card : ℝ) * ((m + 1 : ℝ) ^ 2 / 4)) =
        (D_lo.card : ℝ) * (m + 1 : ℝ) * (m + 1 : ℝ) by ring]
    push_cast; exact le_of_mul_le_mul_right hmul (by positivity)
  have hlo_real : (C_lo.card : ℝ) ≤ 4 * (2 : ℝ) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := calc
    (C_lo.card : ℝ) ≤ 2 * (D_lo.card : ℝ) := by exact_mod_cast (hlo_sub.trans_eq hcard_bij)
    _ ≤ 2 * (4 * (2 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ)) := by gcongr
    _ = 4 * (2 : ℝ) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by rw [pow_succ']; ring
  rw [hsplit, Nat.cast_add]; push_cast [Nat.succ_eq_add_one] at hhi_real hlo_real ⊢
  linarith [show 2 * (2 : ℝ) ^ (m + 1) / ((m : ℝ) + 1) + 4 * (2 : ℝ) ^ (m + 1) / ((m : ℝ) + 1) =
    6 * (2 : ℝ) ^ (m + 1) / ((m : ℝ) + 1) by ring]

/-- **Single-read $(1, 1)$-insertion reconstruction upper bound**: for `1 ≤ n` and a binary
alphabet (`|α| = 2`), every `(1, 1)`-insertion reconstruction code `C ⊆ α^n` satisfies
`C.card ≤ 6 * 2 ^ n / n`. -/
theorem card_le_of_isInsertionReconstructionCode_one {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 2) {n : ℕ} (hn : 1 ≤ n) {C : Finset (Fin n → α)}
    (hC : IsInsertionReconstructionCode (C : Set (Fin n → α)) 1 1) :
    (C.card : ℝ) ≤ 6 * (2 : ℝ) ^ n / (n : ℝ) := by
  let e : α ≃ Bool := Fintype.equivOfCardEq (by rw [hα, Fintype.card_bool])
  let emb : (Fin n → α) ↪ (Fin n → Bool) :=
    ⟨fun x ↦ e ∘ x, fun _ _ h ↦ funext fun i ↦ e.injective (congrFun h i)⟩
  have hcoe : ((C.map emb : Finset (Fin n → Bool)) : Set (Fin n → Bool)) =
      (fun x : Fin n → α ↦ e ∘ x) '' (C : Set (Fin n → α)) := by
    ext y; simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe]; rfl
  rw [← Finset.card_map emb]
  refine card_le_of_isInsertionReconstructionCode_one_bool hn ?_
  rw [hcoe, isInsertionReconstructionCode_map_equiv e]; exact hC

/-- For `3 ≤ N` reads over any alphabet of size `> 1`, single-insertion reconstruction requires
zero redundancy: `optimalInsertionRedundancy α n 1 N = 0`. -/
theorem optimalInsertionRedundancy_one_eq_zero_of_ge_three {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 1 < Fintype.card α) (n : ℕ) {N : ℕ} (hN : 3 ≤ N) :
    optimalInsertionRedundancy α n 1 N = 0 := by
  apply optimalInsertionRedundancy_eq_zero_of_lt hα
  have hmax : List.insertionBallInterMax α n 1 ≤ 2 := by
    rw [List.insertionBallInterMax_def]; refine Finset.sup_le fun p hp ↦ ?_
    obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hp; obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hmem
    rw [List.mem_wordsOfLength] at hp1 hp2
    exact List.card_inter_insertionBall_one_le_two (hp1.trans hp2.symm) hne
  omega

private lemma logb2_mul_pow_div {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (n : ℕ) :
    Real.logb 2 (c * (2 : ℝ) ^ n / d) = (n : ℝ) + Real.logb 2 c - Real.logb 2 d := by
  rw [Real.logb_div (by positivity) hd.ne', Real.logb_mul hc.ne' (by positivity), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one]; ring

/-- Upper bound on the binary `(1, 1)`-insertion reconstruction redundancy:
`optimalInsertionRedundancy α n 1 1 ≤ Real.logb 2 (n + 1)`. -/
theorem optimalInsertionRedundancy_one_upper {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 2) (n : ℕ) :
    optimalInsertionRedundancy α n 1 1 ≤ Real.logb 2 ((n : ℝ) + 1) := by
  let e : α ≃ Bool := Fintype.equivOfCardEq (by rw [hα, Fintype.card_bool])
  obtain ⟨C, hdel, hcard⟩ := PaperLib.Set.exists_isDeletionCode_one_card_ge n
  have hC : IsInsertionReconstructionCode (C : Set (Fin n → Bool)) 1 1 :=
    (isInsertionReconstructionCode_one_iff_isDeletionCode _ 1).mpr hdel
  rw [optimalInsertionRedundancy_congr e]
  have hle := optimalInsertionRedundancy_le_of_code hC
  rw [Fintype.card_bool, Nat.cast_ofNat] at hle
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hcard
  have hev := logb2_mul_pow_div one_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1) n
  rw [one_mul, Real.logb_one, add_zero] at hev; linarith

/-- Lower bound on the binary `(1, 1)`-insertion reconstruction redundancy for `1 ≤ n`:
`Real.logb 2 n - Real.logb 2 6 ≤ optimalInsertionRedundancy α n 1 1`. -/
theorem optimalInsertionRedundancy_one_lower {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 2) {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 (n : ℝ) - Real.logb 2 6 ≤ optimalInsertionRedundancy α n 1 1 := by
  have hbound := le_optimalInsertionRedundancy_of_forall_card_le (by omega : 1 < Fintype.card α)
    (by decide : 1 ≤ 1) (U := 6 * (2 : ℝ) ^ n / (n : ℝ))
    fun _ hC ↦ card_le_of_isInsertionReconstructionCode_one hα hn hC
  rw [hα, Nat.cast_ofNat, logb2_mul_pow_div (by norm_num) (by exact_mod_cast hn) n] at hbound
  linarith

/-- Concrete positive and sharpness `Bool` witnesses for `Set.optimalInsertionRedundancy`:
at `n = 3, t = 1`, `optimalInsertionRedundancy Bool 3 1 3 = 0`, whereas with `N = 2` reads the
redundancy is strictly positive (`0 < optimalInsertionRedundancy Bool 3 1 2`), showing that
`3 ≤ N` in `optimalInsertionRedundancy_one_eq_zero_of_ge_three` is sharp. -/
theorem optimalInsertionRedundancy_bool_witness :
    optimalInsertionRedundancy Bool 3 1 3 = 0 ∧ 0 < optimalInsertionRedundancy Bool 3 1 2 := by
  refine ⟨optimalInsertionRedundancy_one_eq_zero_of_ge_three (by decide) 3 le_rfl, ?_⟩
  have hmax_lt : maxInsertionReconstructionCard Bool 3 1 2 < 2 ^ 3 := by
    by_contra! hge
    have hle := maxInsertionReconstructionCard_le_pow Bool 3 1 2; rw [Fintype.card_bool] at hle
    obtain ⟨C, hC, hC_card⟩ := exists_finset_card_eq_maxInsertionReconstructionCard
      Bool (n := 3) (t := 1) (N := 2) (by decide)
    rw [Finset.eq_univ_of_card C (by simp [hC_card, le_antisymm hle hge]), Finset.coe_univ] at hC
    have hlt2 := (isInsertionReconstructionCode_iff_forall.mp hC).2
      (![false, true, false] : Fin 3 → Bool) (Set.mem_univ _)
      (![false, false, true] : Fin 3 → Bool) (Set.mem_univ _) (by decide)
    rw [show List.ofFn (![false, true, false] : Fin 3 → Bool) = [false, true, false] by decide,
      show List.ofFn (![false, false, true] : Fin 3 → Bool) = [false, false, true] by decide,
      List.typeAConfusable_bool_witness.2] at hlt2
    omega
  rw [optimalInsertionRedundancy_def, Fintype.card_bool, Nat.cast_ofNat]
  rcases Nat.eq_zero_or_pos (maxInsertionReconstructionCard Bool 3 1 2) with h0 | hpos
  · simp [h0]
  · have hlog_lt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hpos)
      (by exact_mod_cast hmax_lt : (maxInsertionReconstructionCard Bool 3 1 2 : ℝ) < (2 : ℝ) ^ 3)
    rw [show (2 : ℝ) ^ 3 = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at hlog_lt
    push_cast at hlog_lt ⊢; linarith

end Set
