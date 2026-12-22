module

public import PaperLib.GroupTheory.Thompson.Support

import Mathlib.GroupTheory.Perm.Sign

/-!
# Cone Swaps, Associative Rotations, and Swap Generation of $V$

This module develops elementary cone transpositions, cone three-cycles, and the Bleak–Quick even
swap generation theorem for Richard Thompson's group $V$ (`ThompsonGroupV`), building on the
topological support and finite-order theory in `PaperLib.GroupTheory.Thompson.Support`:

1. **Cone swaps and cone three-cycles** (`ThompsonGroupV.coneSwap`, `ThompsonGroupV.IsConeSwap`,
   `ThompsonGroupV.coneThreeCycle`): prefix-independent elementary transpositions and $3$-cycles on
   disjoint Cantor cones, involutivity, order-$2$ and order-$3$ laws, clopen supports, `treePerm`
   realizations, and explicit cyclic break counts $0, 3, 4$.
2. **Conjugation, swap splitting, associative rotations, and even swap generation**
   (`ThompsonGroupV.conj_coneSwap_of_smul_prependWord`,
   `ThompsonGroupV.conj_coneThreeCycle_of_smul_prependWord`,
   `ThompsonGroupV.commute_coneSwap_of_incomparable`,
   `ThompsonGroupV.coneSwap_eq_mul_append_bool`, `ThompsonGroupV.treeRotation`,
   `ThompsonGroupV.closure_setOf_isConeSwap_eq_top`,
   `ThompsonGroupV.exists_even_list_isConeSwap_prod_eq`,
   `ThompsonGroupV.monoidHom_eq_one_of_isConeSwap_eq_const`): conjugation under pure prefix
   substitutions, splitting of any cone swap into two commuting small-support child swaps,
   three-swap factorization of associative tree rotations, generation of $V$ by products of an even
   number of cone swaps, and the absence of nontrivial homomorphisms constant on cone swaps.

## Main declarations

- `ThompsonGroupV.coneSwap`, `ThompsonGroupV.treePerm_swap`, `ThompsonGroupV.movedSet_coneSwap`,
  `ThompsonGroupV.coneSwap_false_true_mem_thompsonT`,
  `ThompsonGroupV.cyclicBreakCount_coneSwap_00_01`,
  `ThompsonGroupV.cyclicBreakCount_coneSwap_00_10`, `ThompsonGroupV.IsConeSwap`,
  `ThompsonGroupV.coneThreeCycle`, `ThompsonGroupV.movedSet_coneThreeCycle`.
- `ThompsonGroupV.incomparable_of_smul_prependWord`,
  `ThompsonGroupV.conj_coneSwap_of_smul_prependWord`,
  `ThompsonGroupV.conj_coneThreeCycle_of_smul_prependWord`,
  `ThompsonGroupV.commute_coneSwap_of_incomparable`,
  `ThompsonGroupV.coneSwap_eq_mul_append_bool`, `ThompsonGroupV.treeRotation`,
  `ThompsonGroupV.treeRotation_eq_mul_coneSwap`,
  `ThompsonGroupV.closure_setOf_isConeSwap_eq_top`,
  `ThompsonGroupV.exists_even_list_isConeSwap_prod_eq`,
  `ThompsonGroupV.monoidHom_eq_one_of_isConeSwap_eq_const`.

## References

* James Belk, Collin Bleak, Martyn Quick, Rachel Skipper, *The Maximality of $T$ in Thompson's
  group $V$*, arXiv:2409.12621 (2024) (source licensed under CC BY 4.0).
-/

public section

open Set Function Topology
open scoped BinaryTree Finset Pointwise

namespace ThompsonGroupV

/-! ### 1. Cone swaps and cone three-cycles -/

private lemma coneSwapPair_incomparable (α β : List Bool) (hαβ : PiNat.Incomparable α β) :
    (({α, β} : Finset (List Bool)) : Set (List Bool)).Pairwise PiNat.Incomparable := by
  intro u hu v hv huv
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd rfl huv
  · exact hαβ
  · exact hαβ.symm
  · exact absurd rfl huv

private noncomputable def coneSwapTree (α β : List Bool) (hαβ : PiNat.Incomparable α β) :
    BinaryTree Unit :=
  (BinaryTree.exists_tree_of_pairwise_incomparable (coneSwapPair_incomparable α β hαβ)).choose

private lemma coneSwapTree_mem (α β : List Bool) (hαβ : PiNat.Incomparable α β) :
    ∀ u ∈ ({α, β} : Finset (List Bool)), u ∈ (coneSwapTree α β hαβ).leaves :=
  (BinaryTree.exists_tree_of_pairwise_incomparable (coneSwapPair_incomparable α β hαβ)).choose_spec

private noncomputable def coneSwapIdx₁ (α β : List Bool) (hαβ : PiNat.Incomparable α β) :
    Fin (coneSwapTree α β hαβ).numLeaves :=
  (BinaryTree.mem_leaves_iff_exists_leafAddr.mp
    (coneSwapTree_mem α β hαβ α (by simp))).choose

private noncomputable def coneSwapIdx₂ (α β : List Bool) (hαβ : PiNat.Incomparable α β) :
    Fin (coneSwapTree α β hαβ).numLeaves :=
  (BinaryTree.mem_leaves_iff_exists_leafAddr.mp
    (coneSwapTree_mem α β hαβ β (by simp))).choose

private lemma leafAddr_coneSwapIdx₁ (α β : List Bool) (hαβ : PiNat.Incomparable α β) :
    (coneSwapTree α β hαβ).leafAddr (coneSwapIdx₁ α β hαβ) = α :=
  (BinaryTree.mem_leaves_iff_exists_leafAddr.mp
    (coneSwapTree_mem α β hαβ α (by simp))).choose_spec

private lemma leafAddr_coneSwapIdx₂ (α β : List Bool) (hαβ : PiNat.Incomparable α β) :
    (coneSwapTree α β hαβ).leafAddr (coneSwapIdx₂ α β hαβ) = β :=
  (BinaryTree.mem_leaves_iff_exists_leafAddr.mp
    (coneSwapTree_mem α β hαβ β (by simp))).choose_spec

/-- The elementary cone swap exchanging the Cantor cones `PiNat.wordCylinder α` and
`PiNat.wordCylinder β` via prefix substitution and fixing the complement pointwise. -/
noncomputable def coneSwap (α β : List Bool) (hαβ : PiNat.Incomparable α β) : ThompsonGroupV :=
  treePerm (coneSwapTree α β hαβ) (Equiv.swap (coneSwapIdx₁ α β hαβ) (coneSwapIdx₂ α β hαβ))

@[simp, grind =] theorem coneSwap_smul_prependWord_left (α β : List Bool)
    (hαβ : PiNat.Incomparable α β) (w : ℕ → Bool) :
    coneSwap α β hαβ • PiNat.prependWord α w = PiNat.prependWord β w := by
  have h1 := leafAddr_coneSwapIdx₁ α β hαβ
  have h2 := leafAddr_coneSwapIdx₂ α β hαβ
  conv_lhs => arg 2; rw [← h1]
  rw [coneSwap, treePerm_smul_prependWord, Equiv.swap_apply_left, h2]

@[simp, grind =] theorem coneSwap_smul_prependWord_right (α β : List Bool)
    (hαβ : PiNat.Incomparable α β) (w : ℕ → Bool) :
    coneSwap α β hαβ • PiNat.prependWord β w = PiNat.prependWord α w := by
  have h1 := leafAddr_coneSwapIdx₁ α β hαβ
  have h2 := leafAddr_coneSwapIdx₂ α β hαβ
  conv_lhs => arg 2; rw [← h2]
  rw [coneSwap, treePerm_smul_prependWord, Equiv.swap_apply_right, h1]

/-- Outside `PiNat.wordCylinder α ∪ PiNat.wordCylinder β`, `coneSwap α β hαβ` acts as the
identity. -/
theorem coneSwap_smul_of_notMem (α β : List Bool) (hαβ : PiNat.Incomparable α β)
    {x : ℕ → Bool} (hx : x ∉ PiNat.wordCylinder α ∪ PiNat.wordCylinder β) :
    coneSwap α β hαβ • x = x := by
  let D := coneSwapTree α β hαβ
  let i₁ := coneSwapIdx₁ α β hαβ
  let i₂ := coneSwapIdx₂ α β hαβ
  rw [← D.prependWord_leafAddr_leafTail x]
  let k := D.leafIdx x
  have hk₁ : k ≠ i₁ := fun heq ↦ hx (Or.inl <| by
    have hmem := D.mem_wordCylinder_leafAddr_leafIdx x
    change x ∈ PiNat.wordCylinder (D.leafAddr k) at hmem
    rwa [heq, leafAddr_coneSwapIdx₁ α β hαβ] at hmem)
  have hk₂ : k ≠ i₂ := fun heq ↦ hx (Or.inr <| by
    have hmem := D.mem_wordCylinder_leafAddr_leafIdx x
    change x ∈ PiNat.wordCylinder (D.leafAddr k) at hmem
    rwa [heq, leafAddr_coneSwapIdx₂ α β hαβ] at hmem)
  change treePerm D (Equiv.swap i₁ i₂) • PiNat.prependWord (D.leafAddr k) (D.leafTail x) = _
  rw [treePerm_smul_prependWord, Equiv.swap_apply_of_ne_of_ne hk₁ hk₂]

/-- Realization of `coneSwap` as a transposition `Equiv.swap i j` in `treePerm D` whenever `D`
contains leaves `i ≠ j` at addresses `α` and `β`. -/
theorem treePerm_swap (D : BinaryTree Unit) {i j : Fin D.numLeaves} (hij : i ≠ j) :
    treePerm D (Equiv.swap i j) =
      coneSwap (D.leafAddr i) (D.leafAddr j) (D.incomparable_leafAddr_of_ne hij) := by
  apply ext_smul; intro x
  rw [← D.prependWord_leafAddr_leafTail x]
  generalize D.leafIdx x = k; generalize D.leafTail x = w
  rcases eq_or_ne k i with rfl | hki
  · rw [treePerm_smul_prependWord, Equiv.swap_apply_left, coneSwap_smul_prependWord_left]
  · rcases eq_or_ne k j with rfl | hkj
    · rw [treePerm_smul_prependWord, Equiv.swap_apply_right, coneSwap_smul_prependWord_right]
    · rw [treePerm_smul_prependWord, Equiv.swap_apply_of_ne_of_ne hki hkj]
      symm; apply coneSwap_smul_of_notMem
      rintro (h1 | h2)
      · exact hki (by simpa [D.mem_wordCylinder_leafAddr_iff] using h1)
      · exact hkj (by simpa [D.mem_wordCylinder_leafAddr_iff] using h2)

/-- Symmetry of `coneSwap`: swapping `α` and `β` equals swapping `β` and `α`. -/
theorem coneSwap_comm (α β : List Bool) (hαβ : PiNat.Incomparable α β) :
    coneSwap α β hαβ = coneSwap β α hαβ.symm := by
  apply ext_smul; intro x
  by_cases h1 : x ∈ PiNat.wordCylinder α
  · rw [← PiNat.range_prependWord] at h1; obtain ⟨w, rfl⟩ := h1; simp
  · by_cases h2 : x ∈ PiNat.wordCylinder β
    · rw [← PiNat.range_prependWord] at h2; obtain ⟨w, rfl⟩ := h2; simp
    · rw [coneSwap_smul_of_notMem _ _ _ (by simp [h1, h2]),
        coneSwap_smul_of_notMem _ _ _ (by simp [h1, h2])]

@[simp] theorem coneSwap_mul_self (α β : List Bool) (hαβ : PiNat.Incomparable α β) :
    coneSwap α β hαβ * coneSwap α β hαβ = 1 := by
  rw [coneSwap, ← map_mul, Equiv.swap_mul_self, map_one]

@[simp] theorem coneSwap_inv (α β : List Bool) (hαβ : PiNat.Incomparable α β) :
    (coneSwap α β hαβ)⁻¹ = coneSwap α β hαβ := by
  rw [inv_eq_iff_mul_eq_one, coneSwap_mul_self]

@[simp] theorem orderOf_coneSwap (α β : List Bool) (hαβ : PiNat.Incomparable α β) :
    orderOf (coneSwap α β hαβ) = 2 := by
  have hne : coneSwap α β hαβ ≠ 1 := by
    intro heq
    have h := congrArg (· • PiNat.prependWord α (fun _ ↦ false)) heq
    rw [coneSwap_smul_prependWord_left, one_smul] at h
    exact Set.disjoint_left.mp (PiNat.disjoint_wordCylinder_iff_incomparable.mpr hαβ)
      (PiNat.prependWord_mem_wordCylinder α _) (h ▸ PiNat.prependWord_mem_wordCylinder β _)
  have hsq : coneSwap α β hαβ ^ 2 = 1 := by
    rw [sq, coneSwap_mul_self]
  exact orderOf_eq_prime hsq hne

/-- Every `coneSwap α β hαβ` has finite order in `ThompsonGroupV`. -/
theorem isOfFinOrder_coneSwap (α β : List Bool) (hαβ : PiNat.Incomparable α β) :
    IsOfFinOrder (coneSwap α β hαβ) :=
  orderOf_pos_iff.mp (by rw [orderOf_coneSwap]; decide)

@[simp] theorem movedSet_coneSwap (α β : List Bool) (hαβ : PiNat.Incomparable α β) :
    movedSet (coneSwap α β hαβ) = PiNat.wordCylinder α ∪ PiNat.wordCylinder β := by
  let D := coneSwapTree α β hαβ
  let i₁ := coneSwapIdx₁ α β hαβ
  let i₂ := coneSwapIdx₂ α β hαβ
  have hne : i₁ ≠ i₂ := fun h ↦ hαβ.ne <| by
    rw [← leafAddr_coneSwapIdx₁ α β hαβ]
    calc (coneSwapTree α β hαβ).leafAddr (coneSwapIdx₁ α β hαβ)
        = (coneSwapTree α β hαβ).leafAddr (coneSwapIdx₂ α β hαβ) := congrArg _ h
      _ = β := leafAddr_coneSwapIdx₂ α β hαβ
  change movedSet (treePerm D (Equiv.swap i₁ i₂)) = _
  rw [movedSet_treePerm]
  ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨k, hk_ne, hk_mem⟩
    have hcases : k = i₁ ∨ k = i₂ := by
      by_contra hnot
      push Not at hnot
      exact hk_ne (Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2)
    rcases hcases with rfl | rfl
    · left; rwa [← leafAddr_coneSwapIdx₁ α β hαβ]
    · right; rwa [← leafAddr_coneSwapIdx₂ α β hαβ]
  · rintro (hx | hx)
    · refine ⟨i₁, ?_, ?_⟩
      · change Equiv.swap i₁ i₂ i₁ ≠ i₁; rw [Equiv.swap_apply_left]; exact hne.symm
      · rwa [leafAddr_coneSwapIdx₁ α β hαβ]
    · refine ⟨i₂, ?_, ?_⟩
      · change Equiv.swap i₁ i₂ i₂ ≠ i₂; rw [Equiv.swap_apply_right]; exact hne
      · rwa [leafAddr_coneSwapIdx₂ α β hαβ]

@[simp] theorem clopenSupport_coneSwap (α β : List Bool) (hαβ : PiNat.Incomparable α β) :
    clopenSupport (coneSwap α β hαβ) = PiNat.wordCylinder α ∪ PiNat.wordCylinder β := by
  rw [← movedSet_eq_clopenSupport_of_isOfFinOrder (isOfFinOrder_coneSwap α β hαβ),
    movedSet_coneSwap]

/-- A cone swap `coneSwap α β hαβ` has small support if and only if
`PiNat.wordCylinder α ∪ PiNat.wordCylinder β ≠ Set.univ`. -/
theorem hasSmallSupport_coneSwap_iff (α β : List Bool) (hαβ : PiNat.Incomparable α β) :
    HasSmallSupport (coneSwap α β hαβ) ↔
      PiNat.wordCylinder α ∪ PiNat.wordCylinder β ≠ Set.univ := by
  rw [hasSmallSupport_iff, movedSet_coneSwap]

/-- The root cone swap `coneSwap [false] [true]` lies in Thompson's circle group `thompsonT`. -/
theorem coneSwap_false_true_mem_thompsonT :
    coneSwap [false] [true] (PiNat.incomparable_false_cons_true_cons [] []) ∈ thompsonT := by
  let D : BinaryTree Unit := .nil △ .nil
  have h0 : D.leafAddr ⟨0, by decide⟩ = [false] := by decide
  have h1 : D.leafAddr ⟨1, by decide⟩ = [true] := by decide
  have h : coneSwap [false] [true] (PiNat.incomparable_false_cons_true_cons [] []) =
      treePerm D (Equiv.swap ⟨0, by decide⟩ ⟨1, by decide⟩) := by
    rw [treePerm_swap D (by decide)]; congr 1
  rw [h, treePerm_def, mkTreePair_mem_thompsonT_iff,
    ← cyclicBreakCountEquiv_eq_zero_iff D.numLeaves_pos, cyclicBreakCountEquiv_def]
  decide

/-- The cone swap `(00 01)` has cyclic adjacency break count `3`. -/
theorem cyclicBreakCount_coneSwap_00_01 :
    cyclicBreakCount (coneSwap [false, false] [false, true] (by simp)) = 3 := by
  let D : BinaryTree Unit := (.nil △ .nil) △ .nil
  have h0 : D.leafAddr ⟨0, by decide⟩ = [false, false] := by decide
  have h1 : D.leafAddr ⟨1, by decide⟩ = [false, true] := by decide
  have h : coneSwap [false, false] [false, true] (by simp) =
      treePerm D (Equiv.swap ⟨0, by decide⟩ ⟨1, by decide⟩) := by
    rw [treePerm_swap D (by decide)]; congr 1
  rw [h, treePerm_def, cyclicBreakCount_mkTreePair, cyclicBreakCountEquiv_def]
  decide

/-- The cone swap `(00 10)` has cyclic adjacency break count `4`. -/
theorem cyclicBreakCount_coneSwap_00_10 :
    cyclicBreakCount (coneSwap [false, false] [true, false] (by simp)) = 4 := by
  let D : BinaryTree Unit := (.nil △ .nil) △ (.nil △ .nil)
  have h0 : D.leafAddr ⟨0, by decide⟩ = [false, false] := by decide
  have h2 : D.leafAddr ⟨2, by decide⟩ = [true, false] := by decide
  have h : coneSwap [false, false] [true, false] (by simp) =
      treePerm D (Equiv.swap ⟨0, by decide⟩ ⟨2, by decide⟩) := by
    rw [treePerm_swap D (by decide)]; congr 1
  rw [h, treePerm_def, cyclicBreakCount_mkTreePair, cyclicBreakCountEquiv_def]
  decide

/-- Predicate characterizing elements of `ThompsonGroupV` that are elementary cone swaps. -/
def IsConeSwap (g : ThompsonGroupV) : Prop :=
  ∃ (α β : List Bool) (hαβ : PiNat.Incomparable α β), coneSwap α β hαβ = g

/-- Definitional expansion of `ThompsonGroupV.IsConeSwap`. -/
theorem isConeSwap_def (g : ThompsonGroupV) :
    IsConeSwap g = ∃ (α β : List Bool) (hαβ : PiNat.Incomparable α β), coneSwap α β hαβ = g := by
  rfl

@[grind =] theorem isConeSwap_iff {g : ThompsonGroupV} :
    IsConeSwap g ↔
      ∃ (α β : List Bool) (hαβ : PiNat.Incomparable α β), coneSwap α β hαβ = g := Iff.rfl

/-- Every `coneSwap α β hαβ` satisfies `IsConeSwap`. -/
theorem isConeSwap_coneSwap (α β : List Bool) (hαβ : PiNat.Incomparable α β) :
    IsConeSwap (coneSwap α β hαβ) :=
  ⟨α, β, hαβ, rfl⟩

/-- Every `IsConeSwap` element is an involution (`g⁻¹ = g`). -/
theorem IsConeSwap.inv_eq {g : ThompsonGroupV} (hg : IsConeSwap g) : g⁻¹ = g := by
  obtain ⟨α, β, hαβ, rfl⟩ := hg
  exact coneSwap_inv α β hαβ

/-- Every `IsConeSwap` element has finite order in `ThompsonGroupV`. -/
theorem IsConeSwap.isOfFinOrder {g : ThompsonGroupV} (hg : IsConeSwap g) : IsOfFinOrder g := by
  obtain ⟨α, β, hαβ, rfl⟩ := hg
  exact isOfFinOrder_coneSwap α β hαβ

/-- The elementary cone 3-cycle mapping `α₁ w ↦ α₂ w ↦ α₃ w ↦ α₁ w` and fixing the complement
of `PiNat.wordCylinder α₁ ∪ PiNat.wordCylinder α₂ ∪ PiNat.wordCylinder α₃`, factored as
`coneSwap α₁ α₃ h₁₃ * coneSwap α₁ α₂ h₁₂`. -/
noncomputable def coneThreeCycle (α₁ α₂ α₃ : List Bool)
    (h₁₂ : PiNat.Incomparable α₁ α₂) (h₁₃ : PiNat.Incomparable α₁ α₃)
    (_h₂₃ : PiNat.Incomparable α₂ α₃) : ThompsonGroupV :=
  coneSwap α₁ α₃ h₁₃ * coneSwap α₁ α₂ h₁₂

/-- Definitional factorization of `ThompsonGroupV.coneThreeCycle`. -/
theorem coneThreeCycle_def (α₁ α₂ α₃ : List Bool)
    (h₁₂ : PiNat.Incomparable α₁ α₂) (h₁₃ : PiNat.Incomparable α₁ α₃)
    (h₂₃ : PiNat.Incomparable α₂ α₃) :
    coneThreeCycle α₁ α₂ α₃ h₁₂ h₁₃ h₂₃ = coneSwap α₁ α₃ h₁₃ * coneSwap α₁ α₂ h₁₂ := by rfl

@[simp, grind =] theorem coneThreeCycle_smul_prependWord_one (α₁ α₂ α₃ : List Bool)
    (h₁₂ : PiNat.Incomparable α₁ α₂) (h₁₃ : PiNat.Incomparable α₁ α₃)
    (h₂₃ : PiNat.Incomparable α₂ α₃) (w : ℕ → Bool) :
    coneThreeCycle α₁ α₂ α₃ h₁₂ h₁₃ h₂₃ • PiNat.prependWord α₁ w =
      PiNat.prependWord α₂ w := by
  rw [coneThreeCycle, mul_smul, coneSwap_smul_prependWord_left, coneSwap_smul_of_notMem]
  rintro (h1 | h3)
  · exact Set.disjoint_left.mp (PiNat.disjoint_wordCylinder_iff_incomparable.mpr h₁₂)
      h1 (PiNat.prependWord_mem_wordCylinder α₂ w)
  · exact Set.disjoint_left.mp (PiNat.disjoint_wordCylinder_iff_incomparable.mpr h₂₃)
      (PiNat.prependWord_mem_wordCylinder α₂ w) h3

@[simp, grind =] theorem coneThreeCycle_smul_prependWord_two (α₁ α₂ α₃ : List Bool)
    (h₁₂ : PiNat.Incomparable α₁ α₂) (h₁₃ : PiNat.Incomparable α₁ α₃)
    (h₂₃ : PiNat.Incomparable α₂ α₃) (w : ℕ → Bool) :
    coneThreeCycle α₁ α₂ α₃ h₁₂ h₁₃ h₂₃ • PiNat.prependWord α₂ w =
      PiNat.prependWord α₃ w := by
  rw [coneThreeCycle, mul_smul, coneSwap_smul_prependWord_right, coneSwap_smul_prependWord_left]

@[simp, grind =] theorem coneThreeCycle_smul_prependWord_three (α₁ α₂ α₃ : List Bool)
    (h₁₂ : PiNat.Incomparable α₁ α₂) (h₁₃ : PiNat.Incomparable α₁ α₃)
    (h₂₃ : PiNat.Incomparable α₂ α₃) (w : ℕ → Bool) :
    coneThreeCycle α₁ α₂ α₃ h₁₂ h₁₃ h₂₃ • PiNat.prependWord α₃ w =
      PiNat.prependWord α₁ w := by
  rw [coneThreeCycle, mul_smul]
  have hnot : PiNat.prependWord α₃ w ∉ PiNat.wordCylinder α₁ ∪ PiNat.wordCylinder α₂ := by
    rintro (h1 | h2)
    · exact Set.disjoint_left.mp (PiNat.disjoint_wordCylinder_iff_incomparable.mpr h₁₃)
        h1 (PiNat.prependWord_mem_wordCylinder α₃ w)
    · exact Set.disjoint_left.mp (PiNat.disjoint_wordCylinder_iff_incomparable.mpr h₂₃)
        h2 (PiNat.prependWord_mem_wordCylinder α₃ w)
  rw [coneSwap_smul_of_notMem _ _ _ hnot, coneSwap_smul_prependWord_right]

/-- Outside `wordCylinder α₁ ∪ wordCylinder α₂ ∪ wordCylinder α₃`, `coneThreeCycle` acts as the
identity. -/
theorem coneThreeCycle_smul_of_notMem (α₁ α₂ α₃ : List Bool)
    (h₁₂ : PiNat.Incomparable α₁ α₂) (h₁₃ : PiNat.Incomparable α₁ α₃)
    (h₂₃ : PiNat.Incomparable α₂ α₃) {x : ℕ → Bool}
    (hx : x ∉ PiNat.wordCylinder α₁ ∪ PiNat.wordCylinder α₂ ∪ PiNat.wordCylinder α₃) :
    coneThreeCycle α₁ α₂ α₃ h₁₂ h₁₃ h₂₃ • x = x := by
  have hx12 : x ∉ PiNat.wordCylinder α₁ ∪ PiNat.wordCylinder α₂ :=
    fun h ↦ hx (Or.inl h)
  have hx13 : x ∉ PiNat.wordCylinder α₁ ∪ PiNat.wordCylinder α₃ := by
    rintro (h1 | h3)
    · exact hx (Or.inl (Or.inl h1))
    · exact hx (Or.inr h3)
  rw [coneThreeCycle, mul_smul, coneSwap_smul_of_notMem _ _ _ hx12,
    coneSwap_smul_of_notMem _ _ _ hx13]

/-- The inverse of `coneThreeCycle α₁ α₂ α₃` is `coneThreeCycle α₁ α₃ α₂`. -/
@[simp] theorem coneThreeCycle_inv (α₁ α₂ α₃ : List Bool)
    (h₁₂ : PiNat.Incomparable α₁ α₂) (h₁₃ : PiNat.Incomparable α₁ α₃)
    (h₂₃ : PiNat.Incomparable α₂ α₃) :
    (coneThreeCycle α₁ α₂ α₃ h₁₂ h₁₃ h₂₃)⁻¹ =
      coneThreeCycle α₁ α₃ α₂ h₁₃ h₁₂ h₂₃.symm := by
  rw [coneThreeCycle, coneThreeCycle, mul_inv_rev, coneSwap_inv, coneSwap_inv]

/-- Cyclic rotation of the three arguments of `coneThreeCycle`. -/
theorem coneThreeCycle_rotate (α₁ α₂ α₃ : List Bool)
    (h₁₂ : PiNat.Incomparable α₁ α₂) (h₁₃ : PiNat.Incomparable α₁ α₃)
    (h₂₃ : PiNat.Incomparable α₂ α₃) :
    coneThreeCycle α₁ α₂ α₃ h₁₂ h₁₃ h₂₃ =
      coneThreeCycle α₂ α₃ α₁ h₂₃ h₁₂.symm h₁₃.symm := by
  apply ext_smul; intro x
  by_cases h1 : x ∈ PiNat.wordCylinder α₁
  · rw [← PiNat.range_prependWord] at h1; obtain ⟨w, rfl⟩ := h1; simp
  · by_cases h2 : x ∈ PiNat.wordCylinder α₂
    · rw [← PiNat.range_prependWord] at h2; obtain ⟨w, rfl⟩ := h2; simp
    · by_cases h3 : x ∈ PiNat.wordCylinder α₃
      · rw [← PiNat.range_prependWord] at h3; obtain ⟨w, rfl⟩ := h3; simp
      · rw [coneThreeCycle_smul_of_notMem _ _ _ _ _ _ (by simp [h1, h2, h3]),
          coneThreeCycle_smul_of_notMem _ _ _ _ _ _ (by simp [h1, h2, h3])]

/-- Realization of a 3-cycle in `treePerm D` on three distinct leaves `i₁, i₂, i₃`. -/
theorem treePerm_swap_mul_swap (D : BinaryTree Unit) {i₁ i₂ i₃ : Fin D.numLeaves}
    (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    treePerm D (Equiv.swap i₁ i₃ * Equiv.swap i₁ i₂) =
      coneThreeCycle (D.leafAddr i₁) (D.leafAddr i₂) (D.leafAddr i₃)
        (D.incomparable_leafAddr_of_ne h₁₂) (D.incomparable_leafAddr_of_ne h₁₃)
        (D.incomparable_leafAddr_of_ne h₂₃) := by
  rw [map_mul, treePerm_swap D h₁₃, treePerm_swap D h₁₂, coneThreeCycle]

/-- Alternative factorization of `coneThreeCycle α₁ α₂ α₃` as
`coneSwap α₁ α₂ h₁₂ * coneSwap α₂ α₃ h₂₃`. -/
theorem coneThreeCycle_eq_mul_swap_right (α₁ α₂ α₃ : List Bool)
    (h₁₂ : PiNat.Incomparable α₁ α₂) (h₁₃ : PiNat.Incomparable α₁ α₃)
    (h₂₃ : PiNat.Incomparable α₂ α₃) :
    coneThreeCycle α₁ α₂ α₃ h₁₂ h₁₃ h₂₃ = coneSwap α₁ α₂ h₁₂ * coneSwap α₂ α₃ h₂₃ := by
  rw [coneThreeCycle_rotate, coneThreeCycle, coneSwap_comm α₂ α₁ h₁₂.symm]

@[simp] theorem movedSet_coneThreeCycle (α₁ α₂ α₃ : List Bool)
    (h₁₂ : PiNat.Incomparable α₁ α₂) (h₁₃ : PiNat.Incomparable α₁ α₃)
    (h₂₃ : PiNat.Incomparable α₂ α₃) :
    movedSet (coneThreeCycle α₁ α₂ α₃ h₁₂ h₁₃ h₂₃) =
      PiNat.wordCylinder α₁ ∪ PiNat.wordCylinder α₂ ∪ PiNat.wordCylinder α₃ := by
  ext x; simp only [mem_movedSet_iff, Set.mem_union]
  constructor
  · intro hx
    by_contra hnot
    exact hx (coneThreeCycle_smul_of_notMem _ _ _ _ _ _ (by simpa [Set.mem_union] using hnot))
  · rintro ((hx | hx) | hx)
    · rw [← PiNat.range_prependWord] at hx; obtain ⟨w, rfl⟩ := hx
      rw [coneThreeCycle_smul_prependWord_one]
      intro heq
      exact Set.disjoint_left.mp (PiNat.disjoint_wordCylinder_iff_incomparable.mpr h₁₂)
        (PiNat.prependWord_mem_wordCylinder α₁ w) (heq ▸ PiNat.prependWord_mem_wordCylinder α₂ w)
    · rw [← PiNat.range_prependWord] at hx; obtain ⟨w, rfl⟩ := hx
      rw [coneThreeCycle_smul_prependWord_two]
      intro heq
      exact Set.disjoint_left.mp (PiNat.disjoint_wordCylinder_iff_incomparable.mpr h₂₃)
        (PiNat.prependWord_mem_wordCylinder α₂ w) (heq ▸ PiNat.prependWord_mem_wordCylinder α₃ w)
    · rw [← PiNat.range_prependWord] at hx; obtain ⟨w, rfl⟩ := hx
      rw [coneThreeCycle_smul_prependWord_three]
      intro heq
      exact Set.disjoint_left.mp (PiNat.disjoint_wordCylinder_iff_incomparable.mpr h₁₃)
        (heq ▸ PiNat.prependWord_mem_wordCylinder α₁ w) (PiNat.prependWord_mem_wordCylinder α₃ w)

/-- Every `coneThreeCycle` has order `3` in `ThompsonGroupV`. -/
@[simp] theorem orderOf_coneThreeCycle (α₁ α₂ α₃ : List Bool)
    (h₁₂ : PiNat.Incomparable α₁ α₂) (h₁₃ : PiNat.Incomparable α₁ α₃)
    (h₂₃ : PiNat.Incomparable α₂ α₃) :
    orderOf (coneThreeCycle α₁ α₂ α₃ h₁₂ h₁₃ h₂₃) = 3 := by
  have hpow : (coneThreeCycle α₁ α₂ α₃ h₁₂ h₁₃ h₂₃) ^ 3 = 1 := by
    apply ext_smul; intro x
    change coneThreeCycle α₁ α₂ α₃ h₁₂ h₁₃ h₂₃ •
        (coneThreeCycle α₁ α₂ α₃ h₁₂ h₁₃ h₂₃ •
          (coneThreeCycle α₁ α₂ α₃ h₁₂ h₁₃ h₂₃ • x)) = x
    by_cases h1 : x ∈ PiNat.wordCylinder α₁
    · rw [← PiNat.range_prependWord] at h1; obtain ⟨w, rfl⟩ := h1; simp
    · by_cases h2 : x ∈ PiNat.wordCylinder α₂
      · rw [← PiNat.range_prependWord] at h2; obtain ⟨w, rfl⟩ := h2; simp
      · by_cases h3 : x ∈ PiNat.wordCylinder α₃
        · rw [← PiNat.range_prependWord] at h3; obtain ⟨w, rfl⟩ := h3; simp
        · have hf := coneThreeCycle_smul_of_notMem _ _ _ h₁₂ h₁₃ h₂₃ (x := x)
            (by simp [h1, h2, h3])
          simp [hf]
  have hdvd : orderOf (coneThreeCycle α₁ α₂ α₃ h₁₂ h₁₃ h₂₃) ∣ 3 := orderOf_dvd_of_pow_eq_one hpow
  have hne1 : coneThreeCycle α₁ α₂ α₃ h₁₂ h₁₃ h₂₃ ≠ 1 := by
    intro heq
    have h := congrArg (· • PiNat.prependWord α₁ (fun _ ↦ false)) heq
    rw [coneThreeCycle_smul_prependWord_one, one_smul] at h
    exact Set.disjoint_left.mp (PiNat.disjoint_wordCylinder_iff_incomparable.mpr h₁₂)
      (PiNat.prependWord_mem_wordCylinder α₁ _) (h ▸ PiNat.prependWord_mem_wordCylinder α₂ _)
  rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
  · exact absurd (orderOf_eq_one_iff.mp h1) hne1
  · exact h3

/-- Every `coneThreeCycle` has finite order in `ThompsonGroupV`. -/
theorem isOfFinOrder_coneThreeCycle (α₁ α₂ α₃ : List Bool)
    (h₁₂ : PiNat.Incomparable α₁ α₂) (h₁₃ : PiNat.Incomparable α₁ α₃)
    (h₂₃ : PiNat.Incomparable α₂ α₃) :
    IsOfFinOrder (coneThreeCycle α₁ α₂ α₃ h₁₂ h₁₃ h₂₃) :=
  orderOf_pos_iff.mp (by rw [orderOf_coneThreeCycle]; decide)

/-- A cone 3-cycle `coneThreeCycle α₁ α₂ α₃` has small support if and only if
`PiNat.wordCylinder α₁ ∪ PiNat.wordCylinder α₂ ∪ PiNat.wordCylinder α₃ ≠ Set.univ`. -/
theorem hasSmallSupport_coneThreeCycle_iff (α₁ α₂ α₃ : List Bool)
    (h₁₂ : PiNat.Incomparable α₁ α₂) (h₁₃ : PiNat.Incomparable α₁ α₃)
    (h₂₃ : PiNat.Incomparable α₂ α₃) :
    HasSmallSupport (coneThreeCycle α₁ α₂ α₃ h₁₂ h₁₃ h₂₃) ↔
      PiNat.wordCylinder α₁ ∪ PiNat.wordCylinder α₂ ∪ PiNat.wordCylinder α₃ ≠ Set.univ := by
  rw [hasSmallSupport_iff, movedSet_coneThreeCycle]

/-! ### 2. Conjugation, swap splitting, associative rotations, and swap generation -/

/-- If `g : ThompsonGroupV` sends `wordCylinder α` and `wordCylinder β` onto `wordCylinder α'`
and `wordCylinder β'` by pure prefix substitution, and `α` and `β` are prefix-incomparable, then
`α'` and `β'` are also prefix-incomparable. -/
theorem incomparable_of_smul_prependWord {g : ThompsonGroupV} {α β α' β' : List Bool}
    (hαβ : PiNat.Incomparable α β)
    (hα : ∀ w : ℕ → Bool, g • PiNat.prependWord α w = PiNat.prependWord α' w)
    (hβ : ∀ w : ℕ → Bool, g • PiNat.prependWord β w = PiNat.prependWord β' w) :
    PiNat.Incomparable α' β' := by
  rw [← PiNat.disjoint_wordCylinder_iff_incomparable, Set.disjoint_left]
  intro y hyα hyβ
  rw [← PiNat.range_prependWord] at hyα hyβ
  obtain ⟨w₁, rfl⟩ := hyα; obtain ⟨w₂, hw₂⟩ := hyβ
  have heq : g • PiNat.prependWord α w₁ = g • PiNat.prependWord β w₂ := by rw [hα, hβ, hw₂]
  have hinj := MulAction.injective g heq
  exact Set.disjoint_left.mp (PiNat.disjoint_wordCylinder_iff_incomparable.mpr hαβ)
    (PiNat.prependWord_mem_wordCylinder α w₁) (hinj ▸ PiNat.prependWord_mem_wordCylinder β w₂)

/-- Conjugation of `coneSwap α β hαβ` by an element `g : ThompsonGroupV` acting by pure prefix
substitution on `wordCylinder α` and `wordCylinder β`. -/
theorem conj_coneSwap_of_smul_prependWord {g : ThompsonGroupV} {α β α' β' : List Bool}
    (hαβ : PiNat.Incomparable α β)
    (hα : ∀ w : ℕ → Bool, g • PiNat.prependWord α w = PiNat.prependWord α' w)
    (hβ : ∀ w : ℕ → Bool, g • PiNat.prependWord β w = PiNat.prependWord β' w) :
    g * coneSwap α β hαβ * g⁻¹ =
      coneSwap α' β' (incomparable_of_smul_prependWord hαβ hα hβ) := by
  apply ext_smul; intro x
  by_cases h1 : x ∈ PiNat.wordCylinder α'
  · rw [← PiNat.range_prependWord] at h1; obtain ⟨w, rfl⟩ := h1
    have hinv : g⁻¹ • PiNat.prependWord α' w = PiNat.prependWord α w :=
      inv_smul_eq_iff.mpr (hα w).symm
    rw [mul_smul, mul_smul, hinv, coneSwap_smul_prependWord_left, hβ,
      coneSwap_smul_prependWord_left]
  · by_cases h2 : x ∈ PiNat.wordCylinder β'
    · rw [← PiNat.range_prependWord] at h2; obtain ⟨w, rfl⟩ := h2
      have hinv : g⁻¹ • PiNat.prependWord β' w = PiNat.prependWord β w :=
        inv_smul_eq_iff.mpr (hβ w).symm
      rw [mul_smul, mul_smul, hinv, coneSwap_smul_prependWord_right, hα,
        coneSwap_smul_prependWord_right]
    · have hnot : g⁻¹ • x ∉ PiNat.wordCylinder α ∪ PiNat.wordCylinder β := by
        rintro (ha | hb)
        · rw [← PiNat.range_prependWord] at ha; obtain ⟨w, hw⟩ := ha
          have hx : x = PiNat.prependWord α' w := by
            simpa [hα w] using (congrArg (g • ·) hw).symm
          exact h1 (hx ▸ PiNat.prependWord_mem_wordCylinder α' w)
        · rw [← PiNat.range_prependWord] at hb; obtain ⟨w, hw⟩ := hb
          have hx : x = PiNat.prependWord β' w := by
            simpa [hβ w] using (congrArg (g • ·) hw).symm
          exact h2 (hx ▸ PiNat.prependWord_mem_wordCylinder β' w)
      rw [mul_smul, mul_smul, coneSwap_smul_of_notMem _ _ _ hnot, smul_inv_smul,
        coneSwap_smul_of_notMem _ _ _ (by simp [h1, h2])]

/-- Conjugation of `coneThreeCycle α₁ α₂ α₃` by an element `g : ThompsonGroupV` acting by pure
prefix substitution on `wordCylinder α₁`, `wordCylinder α₂`, and `wordCylinder α₃`. -/
theorem conj_coneThreeCycle_of_smul_prependWord {g : ThompsonGroupV}
    {α₁ α₂ α₃ α₁' α₂' α₃' : List Bool}
    (h₁₂ : PiNat.Incomparable α₁ α₂) (h₁₃ : PiNat.Incomparable α₁ α₃)
    (h₂₃ : PiNat.Incomparable α₂ α₃)
    (h₁ : ∀ w : ℕ → Bool, g • PiNat.prependWord α₁ w = PiNat.prependWord α₁' w)
    (h₂ : ∀ w : ℕ → Bool, g • PiNat.prependWord α₂ w = PiNat.prependWord α₂' w)
    (h₃ : ∀ w : ℕ → Bool, g • PiNat.prependWord α₃ w = PiNat.prependWord α₃' w) :
    g * coneThreeCycle α₁ α₂ α₃ h₁₂ h₁₃ h₂₃ * g⁻¹ =
      coneThreeCycle α₁' α₂' α₃'
        (incomparable_of_smul_prependWord h₁₂ h₁ h₂)
        (incomparable_of_smul_prependWord h₁₃ h₁ h₃)
        (incomparable_of_smul_prependWord h₂₃ h₂ h₃) := by
  rw [coneThreeCycle, show g * (coneSwap α₁ α₃ h₁₃ * coneSwap α₁ α₂ h₁₂) * g⁻¹ =
      (g * coneSwap α₁ α₃ h₁₃ * g⁻¹) * (g * coneSwap α₁ α₂ h₁₂ * g⁻¹) by group,
    conj_coneSwap_of_smul_prependWord h₁₃ h₁ h₃,
    conj_coneSwap_of_smul_prependWord h₁₂ h₁ h₂, coneThreeCycle]

/-- Two cone swaps supported on pairwise incomparable addresses commute. -/
theorem commute_coneSwap_of_incomparable {α₁ β₁ α₂ β₂ : List Bool}
    (h₁ : PiNat.Incomparable α₁ β₁) (h₂ : PiNat.Incomparable α₂ β₂)
    (hαα : PiNat.Incomparable α₁ α₂) (hαβ : PiNat.Incomparable α₁ β₂)
    (hβα : PiNat.Incomparable β₁ α₂) (hββ : PiNat.Incomparable β₁ β₂) :
    Commute (coneSwap α₁ β₁ h₁) (coneSwap α₂ β₂ h₂) := by
  refine commute_of_disjoint_movedSet ?_
  rw [movedSet_coneSwap, movedSet_coneSwap, Set.disjoint_union_left,
    Set.disjoint_union_right, Set.disjoint_union_right]
  exact ⟨⟨PiNat.disjoint_wordCylinder_iff_incomparable.mpr hαα,
      PiNat.disjoint_wordCylinder_iff_incomparable.mpr hαβ⟩,
    ⟨PiNat.disjoint_wordCylinder_iff_incomparable.mpr hβα,
      PiNat.disjoint_wordCylinder_iff_incomparable.mpr hββ⟩⟩

private lemma prependWord_split_head (γ : List Bool) (w : ℕ → Bool) :
    PiNat.prependWord γ w = PiNat.prependWord (γ ++ [w 0]) (fun n ↦ w (n + 1)) := by
  rw [PiNat.prependWord_append]
  congr 1; ext (_ | n)
  · simp [PiNat.prependWord_apply_of_lt]
  · simpa [Nat.add_comm] using
      (PiNat.prependWord_apply_length_add [w 0] (fun m ↦ w (m + 1)) n).symm

/-- **Swap splitting**: every cone swap `(α β)` factors as the commuting product of the two
one-bit child swaps `(α0 β0)` and `(α1 β1)`. -/
theorem coneSwap_eq_mul_append_bool (α β : List Bool) (hαβ : PiNat.Incomparable α β) :
    coneSwap α β hαβ =
      coneSwap (α ++ [false]) (β ++ [false]) (PiNat.incomparable_append_of_incomparable hαβ) *
        coneSwap (α ++ [true]) (β ++ [true]) (PiNat.incomparable_append_of_incomparable hαβ) := by
  have h00 := PiNat.incomparable_append_of_incomparable (u' := [false]) (v' := [false]) hαβ
  have h11 := PiNat.incomparable_append_of_incomparable (u' := [true]) (v' := [true]) hαβ
  have hnot_child (u v : List Bool) (b : Bool) (huv : PiNat.Incomparable u v) (w : ℕ → Bool) :
      PiNat.prependWord (u ++ [b]) w ∉
        PiNat.wordCylinder (u ++ [!b]) ∪ PiNat.wordCylinder (v ++ [!b]) := by
    rintro (ha | hb)
    · exact Set.disjoint_left.mp (PiNat.disjoint_wordCylinder_iff_incomparable.mpr
        (by cases b <;> [exact PiNat.incomparable_append_false_true u;
          exact (PiNat.incomparable_append_false_true u).symm]))
        (PiNat.prependWord_mem_wordCylinder _ _) ha
    · exact Set.disjoint_left.mp (PiNat.disjoint_wordCylinder_iff_incomparable.mpr
        (PiNat.incomparable_append_of_incomparable huv))
        (PiNat.prependWord_mem_wordCylinder _ _) hb
  apply ext_smul; intro x
  by_cases hα : x ∈ PiNat.wordCylinder α
  · rw [← PiNat.range_prependWord] at hα; obtain ⟨w, rfl⟩ := hα
    rw [coneSwap_smul_prependWord_left, mul_smul]
    conv_lhs => rw [prependWord_split_head β w]
    conv_rhs => rw [prependWord_split_head α w]
    cases hw0 : w 0
    · rw [coneSwap_smul_of_notMem _ _ h11 (hnot_child α β false hαβ _),
        coneSwap_smul_prependWord_left]
    · rw [coneSwap_smul_prependWord_left]
      have hnot := hnot_child β α true hαβ.symm (fun n ↦ w (n + 1))
      rw [Set.union_comm] at hnot
      exact (coneSwap_smul_of_notMem _ _ h00 hnot).symm
  · by_cases hβ : x ∈ PiNat.wordCylinder β
    · rw [← PiNat.range_prependWord] at hβ; obtain ⟨w, rfl⟩ := hβ
      rw [coneSwap_smul_prependWord_right, mul_smul]
      conv_lhs => rw [prependWord_split_head α w]
      conv_rhs => rw [prependWord_split_head β w]
      cases hw0 : w 0
      · have hnot := hnot_child β α false hαβ.symm (fun n ↦ w (n + 1))
        rw [Set.union_comm] at hnot
        rw [coneSwap_smul_of_notMem _ _ h11 hnot, coneSwap_smul_prependWord_right]
      · rw [coneSwap_smul_prependWord_right]
        exact (coneSwap_smul_of_notMem _ _ h00 (hnot_child α β true hαβ _)).symm
    · have hnot₁ : x ∉ PiNat.wordCylinder (α ++ [true]) ∪ PiNat.wordCylinder (β ++ [true]) := by
        rintro (h | h)
        · exact hα ((List.prefix_append α [true]).wordCylinder_subset h)
        · exact hβ ((List.prefix_append β [true]).wordCylinder_subset h)
      have hnot₀ : x ∉ PiNat.wordCylinder (α ++ [false]) ∪ PiNat.wordCylinder (β ++ [false]) := by
        rintro (h | h)
        · exact hα ((List.prefix_append α [false]).wordCylinder_subset h)
        · exact hβ ((List.prefix_append β [false]).wordCylinder_subset h)
      rw [coneSwap_smul_of_notMem _ _ hαβ (by simp [hα, hβ]), mul_smul,
        coneSwap_smul_of_notMem _ _ h11 hnot₁, coneSwap_smul_of_notMem _ _ h00 hnot₀]

/-- The elementary associative right tree rotation `ρ_u ∈ thompsonF` at binary prefix `u`,
mapping `u 0 0 w ↦ u 0 w`, `u 0 1 w ↦ u 1 0 w`, `u 1 w ↦ u 1 1 w`, and fixing `u 𝕮ᶜ` pointwise,
constructed as the product of three cone swaps `(u0 u1) * (u00 u01) * (u00 u1)`. -/
noncomputable def treeRotation (u : List Bool) : ThompsonGroupV :=
  coneSwap (u ++ [false]) (u ++ [true]) (PiNat.incomparable_append_false_true u) *
    coneSwap (u ++ [false, false]) (u ++ [false, true])
      (PiNat.incomparable_append_left.mpr <| by simp) *
    coneSwap (u ++ [false, false]) (u ++ [true])
      (PiNat.incomparable_append_left.mpr <| PiNat.incomparable_false_cons_true_cons [false] [])

/-- Three-swap factorization of `ThompsonGroupV.treeRotation u`. -/
theorem treeRotation_eq_mul_coneSwap (u : List Bool) :
    treeRotation u =
      coneSwap (u ++ [false]) (u ++ [true]) (PiNat.incomparable_append_false_true u) *
        coneSwap (u ++ [false, false]) (u ++ [false, true])
          (PiNat.incomparable_append_left.mpr <| by simp) *
        coneSwap (u ++ [false, false]) (u ++ [true])
          (PiNat.incomparable_append_left.mpr <|
            PiNat.incomparable_false_cons_true_cons [false] []) := by rfl

/-- On the subcone `u ++ [false, false]`, `treeRotation u` replaces the prefix by `u ++ [false]`. -/
@[grind =] theorem treeRotation_smul_prependWord_left_left (u : List Bool) (w : ℕ → Bool) :
    treeRotation u • PiNat.prependWord (u ++ [false, false]) w =
      PiNat.prependWord (u ++ [false]) w := by
  have h1 : PiNat.prependWord (u ++ [true]) w ∉
      PiNat.wordCylinder (u ++ [false, false]) ∪ PiNat.wordCylinder (u ++ [false, true]) := by
    rintro (h | h)
    · exact Set.disjoint_left.mp (PiNat.disjoint_wordCylinder_iff_incomparable.mpr
        (PiNat.incomparable_append_left.mpr (PiNat.incomparable_false_cons_true_cons [false] [])))
        h (PiNat.prependWord_mem_wordCylinder _ _)
    · exact Set.disjoint_left.mp (PiNat.disjoint_wordCylinder_iff_incomparable.mpr
        (PiNat.incomparable_append_left.mpr (PiNat.incomparable_false_cons_true_cons [true] [])))
        h (PiNat.prependWord_mem_wordCylinder _ _)
  rw [treeRotation, mul_assoc, mul_smul, mul_smul, coneSwap_smul_prependWord_left,
    coneSwap_smul_of_notMem _ _ _ h1, coneSwap_smul_prependWord_right]

@[simp] theorem treeRotation_smul_prependWord_left_left_nf (u : List Bool) (w : ℕ → Bool) :
    treeRotation u • PiNat.prependWord u (PiNat.prependWord [false, false] w) =
      PiNat.prependWord u (PiNat.prependWord [false] w) := by
  simpa only [← PiNat.prependWord_append] using treeRotation_smul_prependWord_left_left u w

/-- On the subcone `u ++ [false, true]`, `treeRotation u` replaces the prefix by
`u ++ [true, false]`. -/
@[grind =] theorem treeRotation_smul_prependWord_left_right (u : List Bool) (w : ℕ → Bool) :
    treeRotation u • PiNat.prependWord (u ++ [false, true]) w =
      PiNat.prependWord (u ++ [true, false]) w := by
  have h1 : PiNat.prependWord (u ++ [false, true]) w ∉
      PiNat.wordCylinder (u ++ [false, false]) ∪ PiNat.wordCylinder (u ++ [true]) := by
    rintro (h | h)
    · exact Set.disjoint_left.mp (PiNat.disjoint_wordCylinder_iff_incomparable.mpr
        (PiNat.incomparable_append_left.mpr (by simp)))
        h (PiNat.prependWord_mem_wordCylinder _ _)
    · exact Set.disjoint_left.mp (PiNat.disjoint_wordCylinder_iff_incomparable.mpr
        (PiNat.incomparable_append_left.mpr (PiNat.incomparable_false_cons_true_cons [true] [])))
        (PiNat.prependWord_mem_wordCylinder _ _) h
  rw [treeRotation, mul_assoc, mul_smul, mul_smul, coneSwap_smul_of_notMem _ _ _ h1,
    coneSwap_smul_prependWord_right,
    show u ++ [false, false] = (u ++ [false]) ++ [false] by simp,
    PiNat.prependWord_append, coneSwap_smul_prependWord_left, ← PiNat.prependWord_append]
  simp

@[simp] theorem treeRotation_smul_prependWord_left_right_nf (u : List Bool) (w : ℕ → Bool) :
    treeRotation u • PiNat.prependWord u (PiNat.prependWord [false, true] w) =
      PiNat.prependWord u (PiNat.prependWord [true, false] w) := by
  simpa only [← PiNat.prependWord_append] using treeRotation_smul_prependWord_left_right u w

/-- On the subcone `u ++ [true]`, `treeRotation u` replaces the prefix by `u ++ [true, true]`. -/
@[grind =] theorem treeRotation_smul_prependWord_right (u : List Bool) (w : ℕ → Bool) :
    treeRotation u • PiNat.prependWord (u ++ [true]) w =
      PiNat.prependWord (u ++ [true, true]) w := by
  rw [treeRotation, mul_assoc, mul_smul, mul_smul, coneSwap_smul_prependWord_right,
    coneSwap_smul_prependWord_left,
    show u ++ [false, true] = (u ++ [false]) ++ [true] by simp,
    PiNat.prependWord_append, coneSwap_smul_prependWord_left, ← PiNat.prependWord_append]
  simp

@[simp] theorem treeRotation_smul_prependWord_right_nf (u : List Bool) (w : ℕ → Bool) :
    treeRotation u • PiNat.prependWord u (PiNat.prependWord [true] w) =
      PiNat.prependWord u (PiNat.prependWord [true, true] w) := by
  simpa only [← PiNat.prependWord_append] using treeRotation_smul_prependWord_right u w

/-- Outside `PiNat.wordCylinder u`, `treeRotation u` acts as the identity. -/
theorem treeRotation_smul_of_notMem (u : List Bool) {x : ℕ → Bool}
    (hx : x ∉ PiNat.wordCylinder u) : treeRotation u • x = x := by
  have hnot (v : List Bool) (hv : u <+: v) : x ∉ PiNat.wordCylinder v :=
    fun hxv ↦ hx (hv.wordCylinder_subset hxv)
  rw [treeRotation, mul_assoc, mul_smul, mul_smul,
    coneSwap_smul_of_notMem _ _ _ (fun h ↦ h.elim (hnot _ (List.prefix_append u _))
      (hnot _ (List.prefix_append u _))),
    coneSwap_smul_of_notMem _ _ _ (fun h ↦ h.elim (hnot _ (List.prefix_append u _))
      (hnot _ (List.prefix_append u _))),
    coneSwap_smul_of_notMem _ _ _ (fun h ↦ h.elim (hnot _ (List.prefix_append u _))
      (hnot _ (List.prefix_append u _)))]

/-- Every `treeRotation u` belongs to the subgroup generated by cone swaps. -/
theorem treeRotation_mem_closure_isConeSwap (u : List Bool) :
    treeRotation u ∈ Subgroup.closure {g : ThompsonGroupV | IsConeSwap g} := by
  rw [treeRotation]
  exact mul_mem (mul_mem (Subgroup.subset_closure (isConeSwap_coneSwap _ _ _))
    (Subgroup.subset_closure (isConeSwap_coneSwap _ _ _)))
    (Subgroup.subset_closure (isConeSwap_coneSwap _ _ _))

private def rightVine : ℕ → BinaryTree Unit
  | 0 => .nil
  | n + 1 => .nil △ rightVine n

private lemma numLeaves_rightVine (n : ℕ) : (rightVine n).numLeaves = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (.nil : BinaryTree Unit).numLeaves + (rightVine n).numLeaves = n + 1 + 1
    rw [show (.nil : BinaryTree Unit).numLeaves = 1 from rfl, ih]; omega

private def rightShiftFun (g : ThompsonGroupV) (x : ℕ → Bool) : ℕ → Bool :=
  if x 0 then PiNat.prependWord [true] (g • fun n ↦ x (n + 1)) else x

private lemma rightShiftFun_false (g : ThompsonGroupV) (w : ℕ → Bool) :
    rightShiftFun g (PiNat.prependWord [false] w) = PiNat.prependWord [false] w := by
  simp [rightShiftFun, PiNat.prependWord_apply_of_lt]

private lemma rightShiftFun_true (g : ThompsonGroupV) (w : ℕ → Bool) :
    rightShiftFun g (PiNat.prependWord [true] w) = PiNat.prependWord [true] (g • w) := by
  have htail : (fun n ↦ PiNat.prependWord [true] w (n + 1)) = w := by
    ext n; simpa [Nat.add_comm] using PiNat.prependWord_apply_length_add [true] w n
  simp [rightShiftFun, PiNat.prependWord_apply_of_lt, htail]

private lemma continuous_rightShiftFun (g : ThompsonGroupV) : Continuous (rightShiftFun g) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have ho (b : Bool) : IsOpen ((fun y : ℕ → Bool ↦ y 0) ⁻¹' {b}) :=
    (isOpen_discrete _).preimage (continuous_apply 0)
  cases hx0 : x 0
  · refine continuousAt_id.congr ?_
    filter_upwards [(ho false).mem_nhds hx0] with y hy
    have hy' : y 0 = false := hy
    simp [rightShiftFun, hy']
  · have hg : Continuous (fun y : ℕ → Bool ↦
        PiNat.prependWord [true] (g • fun n ↦ y (n + 1))) :=
      (PiNat.continuous_prependWord [true]).comp
        ((g : (ℕ → Bool) ≃ₜ (ℕ → Bool)).continuous.comp (continuous_pi fun _ ↦ continuous_apply _))
    refine hg.continuousAt.congr ?_
    filter_upwards [(ho true).mem_nhds hx0] with y hy
    have hy' : y 0 = true := hy
    simp [rightShiftFun, hy']

private lemma prependWord_head_tail (x : ℕ → Bool) :
    PiNat.prependWord [x 0] (fun n ↦ x (n + 1)) = x := by
  have h := PiNat.prependWord_eq_self (y := x) (w := [x 0]) fun j hj ↦ by
    obtain rfl : j = 0 := by simpa using hj
    rfl
  simpa [List.length, Nat.add_comm] using h

private def rightShiftHomeomorph (g : ThompsonGroupV) : (ℕ → Bool) ≃ₜ (ℕ → Bool) where
  toFun := rightShiftFun g
  invFun := rightShiftFun g⁻¹
  left_inv x := by
    have hx := prependWord_head_tail x
    cases hx0 : x 0
    · rw [← hx, hx0, rightShiftFun_false, rightShiftFun_false]
    · rw [← hx, hx0, rightShiftFun_true, rightShiftFun_true, inv_smul_smul]
  right_inv x := by
    have hx := prependWord_head_tail x
    cases hx0 : x 0
    · rw [← hx, hx0, rightShiftFun_false, rightShiftFun_false]
    · rw [← hx, hx0, rightShiftFun_true, rightShiftFun_true, smul_inv_smul]
  continuous_toFun := continuous_rightShiftFun g
  continuous_invFun := continuous_rightShiftFun g⁻¹

private lemma rightShiftHomeomorph_mem (g : ThompsonGroupV) :
    rightShiftHomeomorph g ∈ thompsonVSubgroup := by
  obtain ⟨D, R, σ, rfl⟩ := exists_mkTreePair g
  rw [mem_thompsonVSubgroup_iff_exists_cone_partition]
  have hm_eq : (.nil △ D).numLeaves = 1 + D.numLeaves := rfl
  have hr_eq : (.nil △ R).numLeaves = 1 + R.numLeaves := rfl
  let m := (.nil △ D).numLeaves
  let α : Fin m → List Bool := (.nil △ D).leafAddr
  let β : Fin m → List Bool := fun i ↦ if hi : i.val < 1 then [false] else
    true :: R.leafAddr (σ ⟨i.val - 1, by have := i.isLt; omega⟩)
  refine ⟨m, α, β, (.nil △ D).iUnion_wordCylinder_leafAddr,
    (.nil △ D).pairwise_disjoint_wordCylinder_leafAddr, ?_, ?_, fun i w ↦ ?_⟩
  · refine Set.eq_univ_of_forall fun y ↦ ?_
    rw [← (.nil △ R).prependWord_leafAddr_leafTail y]
    generalize (.nil △ R).leafIdx y = j; generalize (.nil △ R).leafTail y = w
    by_cases hj : j.val < 1
    · refine Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, ?_⟩
      have hj_eq : j = Fin.castAdd R.numLeaves ⟨0, by decide⟩ := Fin.ext (by simp; omega)
      rw [hj_eq, BinaryTree.leafAddr_node_castAdd, BinaryTree.leafAddr_nil]
      have hβ0 : β ⟨0, by omega⟩ = [false] := by simp [β]
      rw [hβ0]; exact PiNat.prependWord_mem_wordCylinder _ _
    · let r' : Fin R.numLeaves := ⟨j.val - 1, by have := j.isLt; omega⟩
      let i' : Fin m := ⟨(σ.symm r').val + 1, by omega⟩
      refine Set.mem_iUnion.mpr ⟨i', ?_⟩
      have hj_eq : j = Fin.natAdd (.nil : BinaryTree Unit).numLeaves r' :=
        Fin.ext (by change j.val = 1 + (j.val - 1); omega)
      rw [hj_eq, BinaryTree.leafAddr_node_natAdd]
      have hβ : β i' = true :: R.leafAddr r' := by
        have hnot : ¬ i'.val < 1 := by dsimp [i']; omega
        change (if hi : i'.val < 1 then [false] else _) = _
        rw [dite_eq_right hnot]; congr 2; exact σ.apply_symm_apply r'
      rw [hβ]; exact PiNat.prependWord_mem_wordCylinder _ _
  · intro i₁ i₂ hne
    rw [PiNat.disjoint_wordCylinder_iff_incomparable]
    by_cases h1 : i₁.val < 1 <;> by_cases h2 : i₂.val < 1
    · exact absurd (Fin.ext (by omega)) hne
    · simp only [β, dite_eq_left h1, dite_eq_right h2]
      exact PiNat.incomparable_false_cons_true_cons _ _
    · simp only [β, dite_eq_right h1, dite_eq_left h2]
      exact (PiNat.incomparable_false_cons_true_cons _ _).symm
    · have hne' : (⟨i₁.val - 1, by have := i₁.isLt; omega⟩ : Fin D.numLeaves) ≠
          ⟨i₂.val - 1, by have := i₂.isLt; omega⟩ := by
        intro heq; apply hne; apply Fin.ext; have := congrArg Fin.val heq; dsimp at this; omega
      dsimp [β]; rw [dite_eq_right h1, dite_eq_right h2]
      exact PiNat.incomparable_append_left (w := [true]).mpr
        (R.incomparable_leafAddr_of_ne (σ.injective.ne hne'))
  · by_cases hi : i.val < 1
    · have hα0 : α i = [false] := by
        dsimp [α]
        rw [BinaryTree.leafAddr_node_left (by change i.val < 1; exact hi), BinaryTree.leafAddr_nil]
      have hβ0 : β i = [false] := dite_eq_left hi
      rw [hα0, hβ0]; exact rightShiftFun_false _ _
    · let j : Fin D.numLeaves := ⟨i.val - 1, by have := i.isLt; omega⟩
      have hαj : α i = true :: D.leafAddr j := by
        dsimp [α]
        have h := BinaryTree.leafAddr_node_right (l := .nil) (r := D) (i := i)
          (by change 1 ≤ i.val; omega)
        simpa [j] using h
      have hβj : β i = true :: R.leafAddr (σ j) := by
        dsimp [β]; rw [dite_eq_right hi]
      rw [hαj, hβj, show true :: D.leafAddr j = [true] ++ D.leafAddr j by rfl,
        PiNat.prependWord_append]
      change rightShiftFun (mkTreePair D R σ) _ = _
      rw [rightShiftFun_true, mkTreePair_smul_prependWord,
        show true :: R.leafAddr (σ j) = [true] ++ R.leafAddr (σ j) by rfl]
      rw [← PiNat.prependWord_append]

private def rightShiftHomFun (g : ThompsonGroupV) : ThompsonGroupV :=
  ⟨rightShiftHomeomorph g, rightShiftHomeomorph_mem g⟩

private lemma rightShiftHomFun_smul (g : ThompsonGroupV) (x : ℕ → Bool) :
    rightShiftHomFun g • x = rightShiftFun g x := rfl

private def rightShiftHom : ThompsonGroupV →* ThompsonGroupV where
  toFun := rightShiftHomFun
  map_one' := by
    apply ext_smul; intro x
    rw [rightShiftHomFun_smul, one_smul]
    have hx := prependWord_head_tail x
    cases hx0 : x 0
    · rw [← hx, hx0, rightShiftFun_false]
    · rw [← hx, hx0, rightShiftFun_true, one_smul]
  map_mul' g h := by
    apply ext_smul; intro x
    change rightShiftHomFun (g * h) • x = rightShiftHomFun g • (rightShiftHomFun h • x)
    simp only [rightShiftHomFun_smul]
    have hx := prependWord_head_tail x
    cases hx0 : x 0
    · rw [← hx, hx0, rightShiftFun_false, rightShiftFun_false, rightShiftFun_false]
    · rw [← hx, hx0, rightShiftFun_true, rightShiftFun_true, rightShiftFun_true, mul_smul]

private lemma rightShiftHom_smul_false (g : ThompsonGroupV) (w : ℕ → Bool) :
    rightShiftHom g • PiNat.prependWord [false] w = PiNat.prependWord [false] w :=
  rightShiftFun_false g w

private lemma rightShiftHom_smul_true (g : ThompsonGroupV) (w : ℕ → Bool) :
    rightShiftHom g • PiNat.prependWord [true] w = PiNat.prependWord [true] (g • w) :=
  rightShiftFun_true g w

private lemma rightShiftHom_coneSwap (α β : List Bool) (hαβ : PiNat.Incomparable α β) :
    rightShiftHom (coneSwap α β hαβ) =
      coneSwap (true :: α) (true :: β) (PiNat.incomparable_append_left (w := [true]).mpr hαβ) := by
  apply ext_smul; intro x
  have hx := prependWord_head_tail x
  cases hx0 : x 0
  · rw [← hx, hx0, rightShiftHom_smul_false]
    symm; apply coneSwap_smul_of_notMem
    rintro (h1 | h2)
    · have h0 := PiNat.mem_wordCylinder_iff.mp h1 0 (by simp)
      simp [PiNat.prependWord_apply_of_lt] at h0
    · have h0 := PiNat.mem_wordCylinder_iff.mp h2 0 (by simp)
      simp [PiNat.prependWord_apply_of_lt] at h0
  · rw [← hx, hx0, rightShiftHom_smul_true]
    generalize (fun n ↦ x (n + 1)) = y
    by_cases hyα : y ∈ PiNat.wordCylinder α
    · rw [← PiNat.range_prependWord] at hyα; obtain ⟨w, rfl⟩ := hyα
      rw [coneSwap_smul_prependWord_left]
      symm
      calc coneSwap (true :: α) (true :: β) _ • PiNat.prependWord [true] (PiNat.prependWord α w)
          = coneSwap (true :: α) (true :: β) _ • PiNat.prependWord (true :: α) w := by
              rw [← PiNat.prependWord_append]; rfl
        _ = PiNat.prependWord (true :: β) w := coneSwap_smul_prependWord_left _ _ _ _
        _ = PiNat.prependWord [true] (PiNat.prependWord β w) := by
              rw [← PiNat.prependWord_append]; rfl
    · by_cases hyβ : y ∈ PiNat.wordCylinder β
      · rw [← PiNat.range_prependWord] at hyβ; obtain ⟨w, rfl⟩ := hyβ
        rw [coneSwap_smul_prependWord_right]
        symm
        calc coneSwap (true :: α) (true :: β) _ • PiNat.prependWord [true] (PiNat.prependWord β w)
            = coneSwap (true :: α) (true :: β) _ • PiNat.prependWord (true :: β) w := by
                rw [← PiNat.prependWord_append]; rfl
          _ = PiNat.prependWord (true :: α) w := coneSwap_smul_prependWord_right _ _ _ _
          _ = PiNat.prependWord [true] (PiNat.prependWord α w) := by
                rw [← PiNat.prependWord_append]; rfl
      · rw [coneSwap_smul_of_notMem _ _ _ (by simp [hyα, hyβ])]
        symm; apply coneSwap_smul_of_notMem
        rintro (h1 | h2)
        · apply hyα
          rw [show true :: α = [true] ++ α by rfl] at h1
          rw [← PiNat.range_prependWord] at h1; obtain ⟨w, hw⟩ := h1
          rw [PiNat.prependWord_append] at hw
          rw [← PiNat.prependWord_injective [true] hw]; exact PiNat.prependWord_mem_wordCylinder _ _
        · apply hyβ
          rw [show true :: β = [true] ++ β by rfl] at h2
          rw [← PiNat.range_prependWord] at h2; obtain ⟨w, hw⟩ := h2
          rw [PiNat.prependWord_append] at hw
          rw [← PiNat.prependWord_injective [true] hw]; exact PiNat.prependWord_mem_wordCylinder _ _

private lemma rightShiftHom_mem_closure_isConeSwap {g : ThompsonGroupV}
    (hg : g ∈ Subgroup.closure {h : ThompsonGroupV | IsConeSwap h}) :
    rightShiftHom g ∈ Subgroup.closure {h : ThompsonGroupV | IsConeSwap h} := by
  have hle : Subgroup.closure {h : ThompsonGroupV | IsConeSwap h} ≤
      (Subgroup.closure {h : ThompsonGroupV | IsConeSwap h}).comap rightShiftHom := by
    rw [Subgroup.closure_le]
    rintro s ⟨α, β, hαβ, rfl⟩
    change rightShiftHom (coneSwap α β hαβ) ∈ Subgroup.closure {h : ThompsonGroupV | IsConeSwap h}
    rw [rightShiftHom_coneSwap]
    exact Subgroup.subset_closure (isConeSwap_coneSwap _ _ _)
  exact hle hg

private lemma leafAddr_rightVine_of_eq {n m : ℕ} (h : n = m)
    {i : Fin (rightVine n).numLeaves} {j : Fin (rightVine m).numLeaves} (hij : i.val = j.val) :
    (rightVine n).leafAddr i = (rightVine m).leafAddr j := by
  subst h; exact congrArg (rightVine n).leafAddr (Fin.ext hij)

private lemma mkTreePair_rightVine_nil_node (r : BinaryTree Unit) :
    mkTreePair (.nil △ r) (rightVine ((.nil △ r).numLeaves - 1))
      (finCongr (by rw [numLeaves_rightVine]; have := (.nil △ r).numLeaves_pos; omega)) =
    rightShiftHom (mkTreePair r (rightVine (r.numLeaves - 1))
      (finCongr (by rw [numLeaves_rightVine]; have := r.numLeaves_pos; omega))) := by
  have hr_pos := r.numLeaves_pos
  have hrv : (.nil △ r).numLeaves - 1 = (r.numLeaves - 1) + 1 := by
    have h1 : (.nil : BinaryTree Unit).numLeaves = 1 := rfl
    have h2 : (.nil △ r).numLeaves = 1 + r.numLeaves := rfl
    omega
  apply ext_smul; intro x
  rw [← (.nil △ r).prependWord_leafAddr_leafTail x]
  generalize (.nil △ r).leafIdx x = i; generalize (.nil △ r).leafTail x = w
  by_cases hi : i.val < 1
  · have hi_eq : i = Fin.castAdd r.numLeaves ⟨0, by decide⟩ := Fin.ext (by simp; omega)
    have haddr : (rightVine ((.nil △ r).numLeaves - 1)).leafAddr
        (finCongr (by rw [numLeaves_rightVine]; have := (.nil △ r).numLeaves_pos; omega) i) =
        (.nil △ rightVine (r.numLeaves - 1)).leafAddr
          (Fin.castAdd (rightVine (r.numLeaves - 1)).numLeaves ⟨0, by decide⟩) :=
      leafAddr_rightVine_of_eq hrv (by simp [hi_eq]; rfl)
    have hl : (.nil △ r).leafAddr i = [false] := by
      rw [hi_eq, BinaryTree.leafAddr_node_castAdd, BinaryTree.leafAddr_nil]
    calc mkTreePair (.nil △ r) (rightVine ((.nil △ r).numLeaves - 1)) _ •
          PiNat.prependWord ((.nil △ r).leafAddr i) w
        = PiNat.prependWord ((rightVine ((.nil △ r).numLeaves - 1)).leafAddr _) w :=
            mkTreePair_smul_prependWord _ _ _ _ _
      _ = PiNat.prependWord [false] w := by
            rw [haddr, BinaryTree.leafAddr_node_castAdd, BinaryTree.leafAddr_nil]
      _ = rightShiftHom (mkTreePair r (rightVine (r.numLeaves - 1)) _) •
            PiNat.prependWord [false] w := (rightShiftHom_smul_false _ w).symm
      _ = rightShiftHom (mkTreePair r (rightVine (r.numLeaves - 1)) _) •
            PiNat.prependWord ((.nil △ r).leafAddr i) w := by rw [hl]
  · let j : Fin r.numLeaves := ⟨i.val - 1, by
      have hi2 := i.isLt
      change i.val < 1 + r.numLeaves at hi2
      omega⟩
    have hij : i = Fin.natAdd (.nil : BinaryTree Unit).numLeaves j :=
      Fin.ext (by change i.val = 1 + (i.val - 1); omega)
    have haddr : (rightVine ((.nil △ r).numLeaves - 1)).leafAddr
        (finCongr (by rw [numLeaves_rightVine]; have := (.nil △ r).numLeaves_pos; omega) i) =
        (.nil △ rightVine (r.numLeaves - 1)).leafAddr
          (Fin.natAdd (.nil : BinaryTree Unit).numLeaves
            (finCongr (by rw [numLeaves_rightVine]; omega) j)) :=
      leafAddr_rightVine_of_eq hrv (by change i.val = 1 + j.val; simp [j]; omega)
    have hl : (.nil △ r).leafAddr i = [true] ++ r.leafAddr j := by
      rw [hij, BinaryTree.leafAddr_node_natAdd]; rfl
    calc mkTreePair (.nil △ r) (rightVine ((.nil △ r).numLeaves - 1)) _ •
          PiNat.prependWord ((.nil △ r).leafAddr i) w
        = PiNat.prependWord ((rightVine ((.nil △ r).numLeaves - 1)).leafAddr _) w :=
            mkTreePair_smul_prependWord _ _ _ _ _
      _ = PiNat.prependWord [true] (PiNat.prependWord ((rightVine (r.numLeaves - 1)).leafAddr
            (finCongr (by rw [numLeaves_rightVine]; omega) j)) w) := by
            rw [haddr, BinaryTree.leafAddr_node_natAdd, ← PiNat.prependWord_append]; rfl
      _ = rightShiftHom (mkTreePair r (rightVine (r.numLeaves - 1)) _) •
            PiNat.prependWord [true] (PiNat.prependWord (r.leafAddr j) w) := by
            rw [rightShiftHom_smul_true, mkTreePair_smul_prependWord]
      _ = rightShiftHom (mkTreePair r (rightVine (r.numLeaves - 1)) _) •
            PiNat.prependWord ((.nil △ r).leafAddr i) w := by
            rw [hl, PiNat.prependWord_append]

private lemma mkTreePair_node_assoc_eq_treeRotation (l₀ l₁ r : BinaryTree Unit) :
    mkTreePair ((l₀ △ l₁) △ r) (l₀ △ (l₁ △ r))
      (finCongr (by simp [Nat.add_assoc])) = treeRotation [] := by
  let T : BinaryTree Unit := (l₀ △ l₁) △ r
  let T' : BinaryTree Unit := l₀ △ (l₁ △ r)
  have hnum : T.numLeaves = T'.numLeaves := by simp [T, T', Nat.add_assoc]
  apply ext_smul; intro x
  rw [← T.prependWord_leafAddr_leafTail x]
  generalize T.leafIdx x = i; generalize T.leafTail x = w
  by_cases hi₀ : i.val < l₀.numLeaves
  · let j : Fin l₀.numLeaves := ⟨i.val, hi₀⟩
    have hfin : finCongr hnum i = Fin.castAdd (l₁ △ r).numLeaves j := Fin.ext rfl
    have hl : T.leafAddr i = ([] ++ [false, false]) ++ l₀.leafAddr j := by
      have h1 : T.leafAddr i = false :: (l₀ △ l₁).leafAddr ⟨i.val, by
          change i.val < l₀.numLeaves + l₁.numLeaves; omega⟩ :=
        BinaryTree.leafAddr_node_left (l := l₀ △ l₁) (r := r) (by
          change i.val < l₀.numLeaves + l₁.numLeaves; omega)
      have h2 : (l₀ △ l₁).leafAddr ⟨i.val, by change i.val < l₀.numLeaves + l₁.numLeaves; omega⟩ =
          false :: l₀.leafAddr j := BinaryTree.leafAddr_node_left (l := l₀) (r := l₁) hi₀
      rw [h1, h2]; rfl
    have hr : T'.leafAddr (finCongr hnum i) = ([] ++ [false]) ++ l₀.leafAddr j := by
      rw [hfin]
      exact (BinaryTree.leafAddr_node_castAdd l₀ (l₁ △ r) j).trans rfl
    calc mkTreePair T T' _ • PiNat.prependWord (T.leafAddr i) w
        = PiNat.prependWord (T'.leafAddr (finCongr hnum i)) w :=
            mkTreePair_smul_prependWord _ _ _ _ _
      _ = PiNat.prependWord ([] ++ [false]) (PiNat.prependWord (l₀.leafAddr j) w) := by
            rw [hr, ← PiNat.prependWord_append]
      _ = treeRotation [] •
            PiNat.prependWord ([] ++ [false, false]) (PiNat.prependWord (l₀.leafAddr j) w) :=
            (treeRotation_smul_prependWord_left_left [] _).symm
      _ = treeRotation [] • PiNat.prependWord (T.leafAddr i) w := by
            rw [hl, List.nil_append, PiNat.prependWord_append]
  · by_cases hi₁ : i.val < l₀.numLeaves + l₁.numLeaves
    · let j : Fin l₁.numLeaves := ⟨i.val - l₀.numLeaves, by omega⟩
      have hfin : finCongr hnum i = Fin.natAdd l₀.numLeaves (Fin.castAdd r.numLeaves j) :=
        Fin.ext (by change i.val = l₀.numLeaves + (i.val - l₀.numLeaves); omega)
      have hl : T.leafAddr i = ([] ++ [false, true]) ++ l₁.leafAddr j := by
        have h1 : T.leafAddr i = false :: (l₀ △ l₁).leafAddr ⟨i.val, by
            change i.val < l₀.numLeaves + l₁.numLeaves; exact hi₁⟩ :=
          BinaryTree.leafAddr_node_left (l := l₀ △ l₁) (r := r) (by
            change i.val < l₀.numLeaves + l₁.numLeaves; exact hi₁)
        have h2 : (l₀ △ l₁).leafAddr ⟨i.val, by
            change i.val < l₀.numLeaves + l₁.numLeaves; exact hi₁⟩ = true :: l₁.leafAddr j :=
          BinaryTree.leafAddr_node_right (l := l₀) (r := l₁) (by
            change l₀.numLeaves ≤ i.val; omega)
        rw [h1, h2]; rfl
      have hr : T'.leafAddr (finCongr hnum i) = ([] ++ [true, false]) ++ l₁.leafAddr j := by
        rw [hfin]
        have h1 : (l₀ △ (l₁ △ r)).leafAddr (Fin.natAdd l₀.numLeaves (Fin.castAdd r.numLeaves j)) =
            true :: (l₁ △ r).leafAddr (Fin.castAdd r.numLeaves j) :=
          BinaryTree.leafAddr_node_natAdd l₀ (l₁ △ r) (Fin.castAdd r.numLeaves j)
        have h2 : (l₁ △ r).leafAddr (Fin.castAdd r.numLeaves j) = false :: l₁.leafAddr j :=
          BinaryTree.leafAddr_node_castAdd l₁ r j
        change (l₀ △ (l₁ △ r)).leafAddr _ = _
        exact h1.trans (congrArg (true :: ·) h2)
      calc mkTreePair T T' _ • PiNat.prependWord (T.leafAddr i) w
          = PiNat.prependWord (T'.leafAddr (finCongr hnum i)) w :=
              mkTreePair_smul_prependWord _ _ _ _ _
        _ = PiNat.prependWord ([] ++ [true, false]) (PiNat.prependWord (l₁.leafAddr j) w) := by
              rw [hr, ← PiNat.prependWord_append]
        _ = treeRotation [] •
              PiNat.prependWord ([] ++ [false, true]) (PiNat.prependWord (l₁.leafAddr j) w) :=
              (treeRotation_smul_prependWord_left_right [] _).symm
        _ = treeRotation [] • PiNat.prependWord (T.leafAddr i) w := by
              rw [hl, List.nil_append, PiNat.prependWord_append]
    · let j : Fin r.numLeaves := ⟨i.val - (l₀.numLeaves + l₁.numLeaves), by
        have hi2 := i.isLt
        change i.val < (l₀.numLeaves + l₁.numLeaves) + r.numLeaves at hi2
        omega⟩
      have hij : i = Fin.natAdd (l₀ △ l₁).numLeaves j := Fin.ext (by
        change i.val = (l₀.numLeaves + l₁.numLeaves) + (i.val - (l₀.numLeaves + l₁.numLeaves))
        omega)
      have hfin : finCongr hnum i = Fin.natAdd l₀.numLeaves (Fin.natAdd l₁.numLeaves j) :=
        Fin.ext (by
          change i.val = l₀.numLeaves + (l₁.numLeaves + (i.val - (l₀.numLeaves + l₁.numLeaves)))
          omega)
      have hl : T.leafAddr i = ([] ++ [true]) ++ r.leafAddr j := by
        rw [hij]
        exact (BinaryTree.leafAddr_node_natAdd (l₀ △ l₁) r j).trans rfl
      have hr : T'.leafAddr (finCongr hnum i) = ([] ++ [true, true]) ++ r.leafAddr j := by
        rw [hfin]
        have h1 : (l₀ △ (l₁ △ r)).leafAddr (Fin.natAdd l₀.numLeaves (Fin.natAdd l₁.numLeaves j)) =
            true :: (l₁ △ r).leafAddr (Fin.natAdd l₁.numLeaves j) :=
          BinaryTree.leafAddr_node_natAdd l₀ (l₁ △ r) (Fin.natAdd l₁.numLeaves j)
        have h2 : (l₁ △ r).leafAddr (Fin.natAdd l₁.numLeaves j) = true :: r.leafAddr j :=
          BinaryTree.leafAddr_node_natAdd l₁ r j
        change (l₀ △ (l₁ △ r)).leafAddr _ = _
        exact h1.trans (congrArg (true :: ·) h2)
      calc mkTreePair T T' _ • PiNat.prependWord (T.leafAddr i) w
          = PiNat.prependWord (T'.leafAddr (finCongr hnum i)) w :=
              mkTreePair_smul_prependWord _ _ _ _ _
        _ = PiNat.prependWord ([] ++ [true, true]) (PiNat.prependWord (r.leafAddr j) w) := by
              rw [hr, ← PiNat.prependWord_append]
        _ = treeRotation [] •
              PiNat.prependWord ([] ++ [true]) (PiNat.prependWord (r.leafAddr j) w) :=
              (treeRotation_smul_prependWord_right [] _).symm
        _ = treeRotation [] • PiNat.prependWord (T.leafAddr i) w := by
              rw [hl, List.nil_append, PiNat.prependWord_append]

private lemma smul_tree_to_rightVine_mem_closure (T : BinaryTree Unit) :
    mkTreePair T (rightVine (T.numLeaves - 1))
      (finCongr (by rw [numLeaves_rightVine]; have := T.numLeaves_pos; omega)) ∈
      Subgroup.closure {g : ThompsonGroupV | IsConeSwap g} := by
  have hmain : ∀ m (T : BinaryTree Unit), T.numNodes = m →
      mkTreePair T (rightVine (T.numLeaves - 1))
        (finCongr (by rw [numLeaves_rightVine]; have := T.numLeaves_pos; omega)) ∈
        Subgroup.closure {g : ThompsonGroupV | IsConeSwap g} := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro T hm
      rcases T with _ | ⟨⟨⟩, l, r⟩
      · have heq : mkTreePair (.nil : BinaryTree Unit)
            (rightVine ((.nil : BinaryTree Unit).numLeaves - 1))
            (finCongr (by rw [numLeaves_rightVine]; rfl)) = 1 := by
          rw [← mkTreePair_refl (.nil : BinaryTree Unit)]; rfl
        rw [heq]; exact one_mem _
      · induction hln : l.numNodes using Nat.strong_induction_on generalizing l r with
        | ind k ihk =>
          rcases l with _ | ⟨⟨⟩, l₀, l₁⟩
          · have hr_nodes : r.numNodes < m := by
              have hm' : (.nil △ r).numLeaves = m + 1 := by
                rw [(.nil △ r).numLeaves_eq_numNodes_succ, hm]
              have hr' : r.numLeaves = r.numNodes + 1 := r.numLeaves_eq_numNodes_succ
              have h1 : (.nil △ r).numLeaves = 1 + r.numLeaves := rfl
              omega
            have hr_mem := ih r.numNodes hr_nodes r rfl
            rw [mkTreePair_rightVine_nil_node r]
            exact rightShiftHom_mem_closure_isConeSwap hr_mem
          · let T' : BinaryTree Unit := l₀ △ (l₁ △ r)
            have hT'_num : T'.numLeaves = ((l₀ △ l₁) △ r).numLeaves := by
              simp [T', Nat.add_assoc]
            have hT'_nodes : T'.numNodes = m := by
              have h0 : ((l₀ △ l₁) △ r).numNodes = m := hm
              have h1 : ((l₀ △ l₁) △ r).numLeaves = ((l₀ △ l₁) △ r).numNodes + 1 :=
                ((l₀ △ l₁) △ r).numLeaves_eq_numNodes_succ
              have h2 : T'.numLeaves = T'.numNodes + 1 := T'.numLeaves_eq_numNodes_succ
              omega
            have hl₀_lt : l₀.numNodes < k := by
              have h0 : (l₀ △ l₁).numNodes = k := hln
              have h1 : (l₀ △ l₁).numLeaves = (l₀ △ l₁).numNodes + 1 :=
                (l₀ △ l₁).numLeaves_eq_numNodes_succ
              have h2 : l₀.numLeaves = l₀.numNodes + 1 := l₀.numLeaves_eq_numNodes_succ
              have h3 : (l₀ △ l₁).numLeaves = l₀.numLeaves + l₁.numLeaves := rfl
              have h4 := l₁.numLeaves_pos
              omega
            have hT'_mem := ihk l₀.numNodes hl₀_lt l₀ (l₁ △ r) hT'_nodes rfl
            have hmul : mkTreePair ((l₀ △ l₁) △ r) (rightVine (((l₀ △ l₁) △ r).numLeaves - 1))
                (finCongr (by rw [numLeaves_rightVine]; have := ((l₀ △ l₁) △ r).numLeaves_pos
                              omega)) =
                mkTreePair T' (rightVine (T'.numLeaves - 1))
                  (finCongr (by rw [numLeaves_rightVine]; have := T'.numLeaves_pos; omega)) *
                mkTreePair ((l₀ △ l₁) △ r) T' (finCongr hT'_num.symm) := by
              apply ext_smul; intro x
              rw [mul_smul, ← ((l₀ △ l₁) △ r).prependWord_leafAddr_leafTail x]
              generalize ((l₀ △ l₁) △ r).leafIdx x = i
              generalize ((l₀ △ l₁) △ r).leafTail x = w
              rw [mkTreePair_smul_prependWord, mkTreePair_smul_prependWord]
              have hidx_lt : i.val < T'.numLeaves := by rw [hT'_num]; exact i.isLt
              have hidx : (⟨i.val, hidx_lt⟩ : Fin T'.numLeaves) = finCongr hT'_num.symm i :=
                Fin.ext rfl
              rw [← hidx, mkTreePair_smul_prependWord]
              congr 1; apply leafAddr_rightVine_of_eq (by rw [hT'_num]); rfl
            rw [hmul, mkTreePair_node_assoc_eq_treeRotation]
            exact mul_mem hT'_mem (treeRotation_mem_closure_isConeSwap [])
  exact hmain T.numNodes T rfl

/-- Every element of Thompson's group $F$ belongs to the subgroup generated by cone swaps. -/
theorem thompsonF_le_closure_isConeSwap :
    thompsonF ≤ Subgroup.closure {g : ThompsonGroupV | IsConeSwap g} := by
  intro g hg
  rw [mem_thompsonF_iff] at hg
  obtain ⟨D, R, σ, hσ, rfl⟩ := hg
  have hnum : D.numLeaves = R.numLeaves := Fintype.card_fin D.numLeaves ▸
    Fintype.card_fin R.numLeaves ▸ Fintype.card_congr σ
  have hσ_eq : σ = finCongr hnum := by
    apply Equiv.ext; intro i; apply Fin.ext
    simpa using (isOrderEquiv_iff.mp hσ) i
  subst hσ_eq
  have hD := smul_tree_to_rightVine_mem_closure D
  have hR := smul_tree_to_rightVine_mem_closure R
  have hinv := Subgroup.inv_mem _ hR
  rw [mkTreePair_inv] at hinv
  have hfac : mkTreePair D R (finCongr hnum) =
      mkTreePair (rightVine (R.numLeaves - 1)) R
        (finCongr (by rw [numLeaves_rightVine]; have := R.numLeaves_pos; omega)).symm *
      mkTreePair D (rightVine (D.numLeaves - 1))
        (finCongr (by rw [numLeaves_rightVine]; have := D.numLeaves_pos; omega)) := by
    apply ext_smul; intro x
    rw [mul_smul, ← D.prependWord_leafAddr_leafTail x]
    generalize D.leafIdx x = i; generalize D.leafTail x = w
    rw [mkTreePair_smul_prependWord, mkTreePair_smul_prependWord]
    have hD_eq : D.numLeaves - 1 = R.numLeaves - 1 := by omega
    have hidx_lt : i.val < (rightVine (R.numLeaves - 1)).numLeaves := by
      rw [numLeaves_rightVine]; have := i.isLt; omega
    rw [leafAddr_rightVine_of_eq hD_eq (j := ⟨i.val, hidx_lt⟩) rfl, mkTreePair_smul_prependWord]
    rfl
  rw [hfac]
  exact mul_mem hinv hD

/-- Every symmetric tree permutation `treePerm D σ` belongs to the subgroup generated by cone
swaps. -/
theorem treePerm_mem_closure_isConeSwap (D : BinaryTree Unit)
    (σ : Equiv.Perm (Fin D.numLeaves)) :
    treePerm D σ ∈ Subgroup.closure {g : ThompsonGroupV | IsConeSwap g} := by
  have hle : (⊤ : Subgroup (Equiv.Perm (Fin D.numLeaves))) ≤
      (Subgroup.closure {g : ThompsonGroupV | IsConeSwap g}).comap (treePerm D) := by
    rw [← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
    rintro τ ⟨i, j, hij, rfl⟩
    change treePerm D (Equiv.swap i j) ∈ Subgroup.closure {g : ThompsonGroupV | IsConeSwap g}
    rw [treePerm_swap D hij]
    exact Subgroup.subset_closure (isConeSwap_coneSwap _ _ _)
  exact hle (Subgroup.mem_top σ)

/-- **Bleak–Quick cone-swap generation of $V$**: the set of all elementary cone swaps generates
`ThompsonGroupV`. -/
theorem closure_setOf_isConeSwap_eq_top :
    Subgroup.closure {g : ThompsonGroupV | IsConeSwap g} = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨D, R, σ, rfl⟩ := exists_mkTreePair g
  have hnum : D.numLeaves = R.numLeaves := Fintype.card_fin D.numLeaves ▸
    Fintype.card_fin R.numLeaves ▸ Fintype.card_congr σ
  let τ : Equiv.Perm (Fin D.numLeaves) := σ.trans (finCongr hnum).symm
  have hfac : mkTreePair D R σ = mkTreePair D R (finCongr hnum) * treePerm D τ := by
    rw [treePerm_def, mkTreePair_mul_same]; rfl
  have hF : mkTreePair D R (finCongr hnum) ∈
      Subgroup.closure {g : ThompsonGroupV | IsConeSwap g} :=
    thompsonF_le_closure_isConeSwap
      (mem_thompsonF_iff.mpr ⟨D, R, finCongr hnum, isOrderEquiv_iff.mpr (fun _ ↦ rfl), rfl⟩)
  rw [hfac]
  exact mul_mem hF (treePerm_mem_closure_isConeSwap D τ)

/-- Every element of `ThompsonGroupV` is a product of a finite list of cone swaps. -/
theorem exists_list_isConeSwap_prod_eq (g : ThompsonGroupV) :
    ∃ l : List ThompsonGroupV, (∀ s ∈ l, IsConeSwap s) ∧ l.prod = g := by
  have hg : g ∈ Subgroup.closure {s : ThompsonGroupV | IsConeSwap s} :=
    closure_setOf_isConeSwap_eq_top ▸ Subgroup.mem_top g
  refine Subgroup.closure_induction (p := fun x _ ↦
      ∃ l : List ThompsonGroupV, (∀ s ∈ l, IsConeSwap s) ∧ l.prod = x)
    (fun x hx ↦ ⟨[x], fun s hs ↦ by simpa using List.mem_singleton.mp hs ▸ hx, by simp⟩)
    ⟨[], by simp, rfl⟩
    (fun _ _ _ _ ⟨l₁, hl₁, hp₁⟩ ⟨l₂, hl₂, hp₂⟩ ↦
      ⟨l₁ ++ l₂, fun s hs ↦ (List.mem_append.mp hs).elim (hl₁ s) (hl₂ s),
        by rw [List.prod_append, hp₁, hp₂]⟩)
    (fun _ _ ⟨l, hl, hp⟩ ↦ ⟨l.reverse, fun s hs ↦ hl s (List.mem_reverse.mp hs), ?_⟩) hg
  rw [← hp]
  clear hg hp
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
      mul_inv_rev]
    rw [ih (fun s hs ↦ hl s (List.mem_cons_of_mem a hs)), (hl a List.mem_cons_self).inv_eq]

/-- **Even swap-length theorem**: every element `g : ThompsonGroupV` can be written as the product
of a list of cone swaps of even length. -/
theorem exists_even_list_isConeSwap_prod_eq (g : ThompsonGroupV) :
    ∃ l : List ThompsonGroupV, Even l.length ∧ (∀ s ∈ l, IsConeSwap s) ∧ l.prod = g := by
  obtain ⟨l, hl, hprod⟩ := exists_list_isConeSwap_prod_eq g
  rcases Nat.even_or_odd l.length with hev | hodd
  · exact ⟨l, hev, hl, hprod⟩
  · cases l with
    | nil => simp at hodd
    | cons s l' =>
      obtain ⟨α, β, hαβ, rfl⟩ := hl s List.mem_cons_self
      let s₀ := coneSwap (α ++ [false]) (β ++ [false])
        (PiNat.incomparable_append_of_incomparable hαβ)
      let s₁ := coneSwap (α ++ [true]) (β ++ [true])
        (PiNat.incomparable_append_of_incomparable hαβ)
      refine ⟨s₀ :: s₁ :: l', ?_, ?_, ?_⟩
      · obtain ⟨k, hk⟩ := hodd
        exact ⟨k + 1, by simp [List.length_cons] at hk ⊢; omega⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact isConeSwap_coneSwap _ _ _
        · rcases List.mem_cons.mp ht' with rfl | ht''
          · exact isConeSwap_coneSwap _ _ _
          · exact hl t (List.mem_cons_of_mem _ ht'')
      · rw [List.prod_cons, List.prod_cons, ← mul_assoc,
          ← coneSwap_eq_mul_append_bool α β hαβ, ← List.prod_cons, hprod]

/-- Any monoid homomorphism `φ : ThompsonGroupV →* M` that takes a constant value `c : M` on all
cone swaps satisfies `c * c = c`. -/
theorem eq_mul_self_of_monoidHom_isConeSwap_eq_const {M : Type*} [Monoid M]
    (φ : ThompsonGroupV →* M) (c : M) (hφ : ∀ s : ThompsonGroupV, IsConeSwap s → φ s = c) :
    c * c = c := by
  have h := congrArg φ (coneSwap_eq_mul_append_bool [false] [true]
    (PiNat.incomparable_false_cons_true_cons [] []))
  rw [map_mul, hφ _ (isConeSwap_coneSwap _ _ _), hφ _ (isConeSwap_coneSwap _ _ _),
    hφ _ (isConeSwap_coneSwap _ _ _)] at h
  exact h.symm

/-- **Absence of nontrivial homomorphisms constant on cone swaps**: any group homomorphism
`φ : ThompsonGroupV →* G` sending every cone swap to a single element `c : G` satisfies `c = 1`
and `φ = 1`. -/
theorem eq_one_of_monoidHom_isConeSwap_eq_const {G : Type*} [Group G]
    (φ : ThompsonGroupV →* G) (c : G) (hφ : ∀ s : ThompsonGroupV, IsConeSwap s → φ s = c) :
    c = 1 :=
  mul_left_cancel (a := c)
    (by simpa using eq_mul_self_of_monoidHom_isConeSwap_eq_const φ c hφ)

/-- **Triviality of homomorphisms constant on cone swaps**: any group homomorphism
`φ : ThompsonGroupV →* G` taking a constant value on all cone swaps is trivial (`φ = 1`). -/
theorem monoidHom_eq_one_of_isConeSwap_eq_const {G : Type*} [Group G]
    (φ : ThompsonGroupV →* G) (c : G) (hφ : ∀ s : ThompsonGroupV, IsConeSwap s → φ s = c) :
    φ = 1 := by
  have hc : c = 1 := eq_one_of_monoidHom_isConeSwap_eq_const φ c hφ
  ext g
  have hmem : g ∈ φ.ker := by
    have hle : Subgroup.closure {s : ThompsonGroupV | IsConeSwap s} ≤ φ.ker := by
      rw [Subgroup.closure_le]
      intro s hs
      rw [SetLike.mem_coe, MonoidHom.mem_ker, hφ s hs, hc]
    rw [closure_setOf_isConeSwap_eq_top] at hle
    exact hle (Subgroup.mem_top g)
  simpa using hmem

/-- **Absence of swap-parity homomorphisms**: there is no homomorphism `φ : ThompsonGroupV →* ℤˣ`
mapping every cone swap to `-1`. -/
theorem not_forall_isConeSwap_apply_eq_neg_one :
    ¬ ∃ φ : ThompsonGroupV →* ℤˣ, ∀ s : ThompsonGroupV, IsConeSwap s → φ s = -1 := by
  rintro ⟨φ, hφ⟩
  have h1 := eq_one_of_monoidHom_isConeSwap_eq_const φ (-1) hφ
  exact absurd h1 (by decide)

end ThompsonGroupV
