module

public import PaperLib.GroupTheory.Thompson.ArityCircle
public import PaperLib.GroupTheory.Thompson.ArityReduction

import Mathlib.Tactic.FinCases

/-!
# Right-Spine Invariants, Graft-Leaves Invariance, and Canonical Generators of $F_n \le T_n$

Right-spine measurements, right-wrapping, split commutativity, graft-leaves invariance, and the
canonical infinite and finite generating sets of generalized Thompson groups $F_n \le T_n \le V_n$
over a finite linearly ordered discrete alphabet `ι` with `2 ≤ Fintype.card ι`:

1. **Right-spine measurements, right-wrapping, and split commutativity**: `ArityTree.wrapRight`,
   `ArityTree.rightSpineLen`, `ArityTree.offRightSpineCarets`,
   `ArityTree.allRightTree_splitLeaf_last`, `ArityTree.splitLeaf_splitLeaf_of_lt`,
   `ArityTree.graftLeavesSigmaEquiv`.
2. **Canonical generators and generating sets**: `ThompsonGroupVn.graftLeavesEquiv`,
   `ThompsonGroupVn.mkTreePair_graftLeaves`, `ThompsonGroupVn.xGen`, `ThompsonGroupVn.cGen`,
   `ThompsonGroupVn.finiteGenSetFn`, `ThompsonGroupVn.infGenSetFn`,
   `ThompsonGroupVn.finiteGenSetTn`, `ThompsonGroupVn.infGenSetTn`.

## References

* Xiaobing Sheng, *Quasi-isometric embeddings from the generalised Thompson's group $T_n$ to
  $T$*, arXiv:1803.00866 (2018) (source licensed under CC BY 4.0).
-/

public section

open Set Function
open PaperLib (ArityTree)
open PaperLib.ArityTree
open scoped Finset

/-! ### 1. Right-spine measurements, right-wrapping, and split commutativity -/

namespace PaperLib.ArityTree
section Helpers
variable {ι : Type*} [LinearOrder ι] [Fintype ι]

private lemma leafAddr_cast {s₁ s₂ : ArityTree ι} (h : s₁ = s₂) {k₁ : Fin s₁.numLeaves}
    {k₂ : Fin s₂.numLeaves} (hk : k₁.val = k₂.val) : s₁.leafAddr k₁ = s₂.leafAddr k₂ := by
  subst h; cases Fin.ext hk; rfl

omit [LinearOrder ι] in
private lemma numLeaves_eq_numInternal_mul [Nonempty ι] (t : ArityTree ι) :
    t.numLeaves = t.numInternal * (Fintype.card ι - 1) + 1 := by
  have h := t.numLeaves_add_numInternal
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (Fintype.card_pos (α := ι))
  rw [hd] at h ⊢; simp only [Nat.add_sub_cancel]; nlinarith

private lemma branchOrderEquiv_lt_iff {a b : ι} :
    branchOrderEquiv ι a < branchOrderEquiv ι b ↔ a < b := by
  have hs : StrictMono (branchOrderEquiv ι).symm := fun i j hij ↦ by
    simpa [branchOrderEquiv_symm_apply] using List.pairwise_iff_getElem.mp
      (pairwise_orderedAlphabet ι) i.val j.val (by rw [length_orderedAlphabet]; exact i.isLt)
      (by rw [length_orderedAlphabet]; exact j.isLt) hij
  simpa using (hs.lt_iff_lt (a := branchOrderEquiv ι a) (b := branchOrderEquiv ι b)).symm

private lemma card_filter_lt_eq (a : ι) :
    (Finset.univ.filter (· < a)).card = (branchOrderEquiv ι a).val := by
  let f : Fin (branchOrderEquiv ι a).val → ι :=
    fun j ↦ (branchOrderEquiv ι).symm (Fin.castLE (branchOrderEquiv ι a).isLt.le j)
  have heq : Finset.univ.filter (· < a) = Finset.univ.image f := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
    exact ⟨fun h ↦ ⟨⟨(branchOrderEquiv ι x).val, branchOrderEquiv_lt_iff.mpr h⟩, by simp⟩,
      fun ⟨j, hj⟩ ↦ hj ▸ branchOrderEquiv_lt_iff.mp (by rw [Equiv.apply_symm_apply]; exact j.isLt)⟩
  rw [heq, Finset.card_image_of_injective _ fun x y h ↦ Fin.ext <| congrArg Fin.val <|
    Fin.castLE_injective _ ((branchOrderEquiv ι).symm.injective h), Finset.card_fin]

private lemma branchOrderEquiv_minBranch [Nonempty ι] :
    (branchOrderEquiv ι (minBranch ι) : ℕ) = 0 := by
  rw [← card_filter_lt_eq]; simp [Finset.filter_eq_empty_iff, minBranch_le]

private lemma branchOrderEquiv_maxBranch [Nonempty ι] :
    (branchOrderEquiv ι (maxBranch ι) : ℕ) = Fintype.card ι - 1 := by
  rw [← card_filter_lt_eq, show Finset.univ.filter (· < maxBranch ι) =
    Finset.univ.erase (maxBranch ι) by ext x; simp [lt_iff_le_and_ne, le_maxBranch],
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

private lemma coe_nodeLeafEquiv_symm_of_lt_leaf {c : ι → ArityTree ι} {a : ι}
    (h : ∀ b < a, c b = .leaf) (j : Fin (c a).numLeaves) :
    ((nodeLeafEquiv c).symm ⟨a, j⟩ : ℕ) = (branchOrderEquiv ι a).val + j.val := by
  rw [coe_nodeLeafEquiv_symm, Finset.sum_congr rfl fun b hb ↦ by
    rw [h b (Finset.mem_filter.mp hb).2, numLeaves_leaf], Finset.sum_const, smul_eq_mul,
    mul_one, card_filter_lt_eq]

private lemma coe_nodeLeafEquiv_symm_of_single_lt {c : ι → ArityTree ι} {a x₀ : ι} (hx₀ : x₀ < a)
    (h : ∀ b < a, b ≠ x₀ → c b = .leaf) (j : Fin (c a).numLeaves) :
    ((nodeLeafEquiv c).symm ⟨a, j⟩ : ℕ) =
      (branchOrderEquiv ι a).val - 1 + (c x₀).numLeaves + j.val := by
  have hm : x₀ ∈ Finset.univ.filter (· < a) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩
  rw [coe_nodeLeafEquiv_symm, ← Finset.sum_erase_add _ _ hm, Finset.sum_congr rfl fun b hb ↦ by
    rw [h b (Finset.mem_filter.mp (Finset.mem_erase.mp hb).2).2 (Finset.mem_erase.mp hb).1,
      numLeaves_leaf], Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hm,
    card_filter_lt_eq]

private lemma allRightTree_one_eq_corolla [Nonempty ι] :
    allRightTree ι 1 = (corolla : ArityTree ι) := by
  rw [allRightTree_succ, allRightTree_zero, corolla_def]; congr 1; funext a; split_ifs <;> rfl
end Helpers

section WrapAndSpine
variable {ι : Type*} [LinearOrder ι] [Fintype ι] [Nonempty ι]

/-- Wrap `t : ArityTree ι` as the rightmost child `maxBranch ι` of a single root caret. -/
def wrapRight (t : ArityTree ι) : ArityTree ι :=
  .node fun a ↦ if a = maxBranch ι then t else .leaf

/-- Definitional expansion of `ArityTree.wrapRight`. -/
theorem wrapRight_def (t : ArityTree ι) :
    t.wrapRight = .node fun a ↦ if a = maxBranch ι then t else .leaf := by rfl

/-- Right-wrapping `allRightTree ι k` yields `allRightTree ι (k + 1)`. -/
theorem wrapRight_allRightTree (k : ℕ) :
    (allRightTree ι k).wrapRight = allRightTree ι (k + 1) := by
      rw [wrapRight_def, allRightTree_succ]

/-- Internal-vertex count of `t.wrapRight`. -/
@[simp] theorem numInternal_wrapRight (t : ArityTree ι) :
    t.wrapRight.numInternal = t.numInternal + 1 := by
  rw [wrapRight_def, numInternal_node, Finset.sum_congr rfl fun a _ ↦ (by split_ifs <;> simp :
      (if a = maxBranch ι then t else .leaf).numInternal =
        if a = maxBranch ι then t.numInternal else 0),
    Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ _) h]

/-- Leaf count of `t.wrapRight`. -/
@[simp] theorem numLeaves_wrapRight (t : ArityTree ι) :
    t.wrapRight.numLeaves = t.numLeaves + (Fintype.card ι - 1) := by
  rw [numLeaves_eq_numInternal_mul, numLeaves_eq_numInternal_mul, numInternal_wrapRight]; ring

private lemma wrapRight_leafAddr_of_lt (t : ArityTree ι) {i : Fin t.wrapRight.numLeaves}
    (hi : i.val < Fintype.card ι - 1) :
    let a := (branchOrderEquiv ι).symm ⟨i.val, by have := Fintype.card_pos (α := ι); omega⟩
    a ≠ maxBranch ι ∧ t.wrapRight.leafAddr i = [a] := by
  let a := (branchOrderEquiv ι).symm ⟨i.val, by have := Fintype.card_pos (α := ι); omega⟩
  have ha : a ≠ maxBranch ι := fun h ↦ hi.ne <| by
    simpa [a, branchOrderEquiv_maxBranch] using congrArg (fun x ↦ (branchOrderEquiv ι x).val) h
  have hca : (if a = maxBranch ι then t else .leaf) = .leaf := ite_eq_right_iff.mpr (absurd · ha)
  have hp : ((nodeLeafEquiv fun b ↦ if b = maxBranch ι then t else .leaf).symm
      ⟨a, ⟨0, by rw [hca, numLeaves_leaf]; exact Nat.one_pos⟩⟩ : ℕ) = i.val := by
    rw [coe_nodeLeafEquiv_symm_of_lt_leaf fun b hb ↦ ite_eq_right_iff.mpr
      (absurd · (lt_of_lt_of_le hb (le_maxBranch a)).ne)]; simp [a]
  refine ⟨ha, ?_⟩
  rw [leafAddr_cast (wrapRight_def t) hp.symm, leafAddr_node_symm,
    leafAddr_cast hca (k₂ := ⟨0, by rw [numLeaves_leaf]; exact Nat.one_pos⟩) rfl, leafAddr_leaf]

private lemma wrapRight_leafAddr_of_ge (t : ArityTree ι) {i : Fin t.wrapRight.numLeaves}
    (hi : Fintype.card ι - 1 ≤ i.val) :
    t.wrapRight.leafAddr i = maxBranch ι :: t.leafAddr ⟨i.val - (Fintype.card ι - 1),
      by have := t.numLeaves_pos; have := numLeaves_wrapRight t; omega⟩ := by
  have hcm : (if maxBranch ι = maxBranch ι then t else .leaf) = t :=
    ite_eq_left_iff.mpr (absurd rfl)
  have hp : ((nodeLeafEquiv fun b ↦ if b = maxBranch ι then t else .leaf).symm ⟨maxBranch ι,
      ⟨i.val - (Fintype.card ι - 1), by
        rw [hcm]; have := t.numLeaves_pos; have := numLeaves_wrapRight t; omega⟩⟩ : ℕ) = i.val := by
    rw [coe_nodeLeafEquiv_symm_of_lt_leaf fun b hb ↦ ite_eq_right_iff.mpr (absurd · hb.ne),
      branchOrderEquiv_maxBranch]; dsimp; omega
  rw [leafAddr_cast (wrapRight_def t) hp.symm, leafAddr_node_symm]
  exact congrArg (maxBranch ι :: ·) (leafAddr_cast hcm rfl)

/-- Right-wrapping commutes with splitting at `Fintype.card ι - 1 + i`. -/
theorem wrapRight_splitLeaf (t : ArityTree ι) (i : Fin t.numLeaves) :
    (t.splitLeaf i).wrapRight = t.wrapRight.splitLeaf
      ⟨Fintype.card ι - 1 + i.val, by rw [numLeaves_wrapRight]; have := i.isLt; omega⟩ := by
  let c : ι → ArityTree ι := fun a ↦ if a = maxBranch ι then t else .leaf
  have hca : c (maxBranch ι) = t := ite_eq_left_iff.mpr (absurd rfl)
  have hi_eq : (⟨Fintype.card ι - 1 + i.val, by
      rw [← congrArg ArityTree.numLeaves (wrapRight_def t), numLeaves_wrapRight]
      have := i.isLt; omega⟩ : Fin (node c).numLeaves) =
      (nodeLeafEquiv c).symm ⟨maxBranch ι, ⟨i.val, by rw [hca]; exact i.isLt⟩⟩ :=
    Fin.ext (by rw [coe_nodeLeafEquiv_symm_of_lt_leaf
      (fun b hb ↦ ite_eq_right_iff.mpr (absurd · hb.ne)), branchOrderEquiv_maxBranch])
  change (t.splitLeaf i).wrapRight = (node c).splitLeaf ⟨Fintype.card ι - 1 + i.val, _⟩
  rw [splitLeaf_def (node c), hi_eq, graftAtLeaf_node_symm, wrapRight_def]; congr 1; funext a
  by_cases ha : a = maxBranch ι
  · subst ha; rw [Function.update_self, ite_eq_left_iff.mpr (absurd rfl), splitLeaf_def]
    congr 1
    · exact hca.symm
    · exact (Fin.heq_ext_iff (congrArg ArityTree.numLeaves hca.symm)).mpr rfl
  · rw [Function.update_of_ne ha, ite_eq_right_iff.mpr (absurd · ha)]
    exact (ite_eq_right_iff.mpr (absurd · ha)).symm

/-- Length of the rightmost spine of `t : ArityTree ι`. -/
def rightSpineLen : ArityTree ι → ℕ
  | .leaf => 0 | .node c => 1 + (c (maxBranch ι)).rightSpineLen

/-- Definitional expansion of `ArityTree.rightSpineLen`. -/
theorem rightSpineLen_def (t : ArityTree ι) : t.rightSpineLen = match t with
    | .leaf => 0 | .node c => 1 + (c (maxBranch ι)).rightSpineLen := by cases t <;> rfl

/-- `ArityTree.rightSpineLen` on `.leaf` is `0`. -/
@[simp] theorem rightSpineLen_leaf : (.leaf : ArityTree ι).rightSpineLen = 0 := by rfl

/-- `ArityTree.rightSpineLen` on `.node c`. -/
@[simp] theorem rightSpineLen_node (c : ι → ArityTree ι) :
    (node c).rightSpineLen = 1 + (c (maxBranch ι)).rightSpineLen := by rfl

/-- `ArityTree.rightSpineLen` increases by `1` under `wrapRight`. -/
@[simp] theorem rightSpineLen_wrapRight (t : ArityTree ι) :
    t.wrapRight.rightSpineLen = t.rightSpineLen + 1 := by
  rw [wrapRight_def, rightSpineLen_node, ite_eq_left_iff.mpr (absurd rfl), Nat.add_comm]

/-- `ArityTree.rightSpineLen` of `allRightTree ι k` is `k`. -/
@[simp] theorem rightSpineLen_allRightTree (k : ℕ) : (allRightTree ι k).rightSpineLen = k := by
  induction k with
  | zero => simp | succ k ih => rw [← wrapRight_allRightTree, rightSpineLen_wrapRight, ih]

/-- The right-spine length of `t` never exceeds `t.numInternal`. -/
theorem rightSpineLen_le_numInternal (t : ArityTree ι) : t.rightSpineLen ≤ t.numInternal := by
  induction t with
  | leaf => simp
  | node c ih =>
    rw [rightSpineLen_node, numInternal_node]
    have := Finset.single_le_sum (f := fun i ↦ (c i).numInternal)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (maxBranch ι)); have := ih (maxBranch ι); omega

/-- Number of internal vertices of `t` lying strictly off the rightmost spine. -/
def offRightSpineCarets (t : ArityTree ι) : ℕ := t.numInternal - t.rightSpineLen

/-- Definitional expansion of `ArityTree.offRightSpineCarets`. -/
theorem offRightSpineCarets_def (t : ArityTree ι) :
    t.offRightSpineCarets = t.numInternal - t.rightSpineLen := by rfl

/-- `ArityTree.wrapRight` preserves `offRightSpineCarets`. -/
@[simp] theorem offRightSpineCarets_wrapRight (t : ArityTree ι) :
    t.wrapRight.offRightSpineCarets = t.offRightSpineCarets := by simp [offRightSpineCarets_def]

/-- `ArityTree.allRightTree ι k` has zero off-right-spine carets. -/
@[simp] theorem offRightSpineCarets_allRightTree (k : ℕ) :
    (allRightTree ι k).offRightSpineCarets = 0 := by simp [offRightSpineCarets_def]

/-- A tree `t` has `t.offRightSpineCarets = 0` iff it equals `allRightTree ι t.numInternal`. -/
theorem offRightSpineCarets_eq_zero_iff (t : ArityTree ι) :
    t.offRightSpineCarets = 0 ↔ t = allRightTree ι t.numInternal := by
  refine ⟨fun h0 ↦ ?_, fun ht ↦ by rw [ht, offRightSpineCarets_allRightTree]⟩
  induction t with
  | leaf => simp
  | node c ih =>
    rw [offRightSpineCarets_def, rightSpineLen_node, numInternal_node] at h0
    have hmax := rightSpineLen_le_numInternal (c (maxBranch ι))
    have hsum := (Finset.sum_erase_add _ (fun i ↦ (c i).numInternal)
      (Finset.mem_univ (maxBranch ι))).symm; rw [hsum] at h0
    have hrem0 : ∑ i ∈ Finset.univ.erase (maxBranch ι), (c i).numInternal = 0 := by omega
    rw [show (node c).numInternal = (c (maxBranch ι)).numInternal + 1 by
      rw [numInternal_node, hsum, hrem0, zero_add], allRightTree_succ]
    congr 1; funext a; by_cases ha : a = maxBranch ι
    · subst ha; simpa using ih _ (by rw [offRightSpineCarets_def]; omega)
    · simp only [ha, ↓reduceIte]; apply numInternal_eq_zero_iff.mp
      have := Finset.single_le_sum (f := fun i ↦ (c i).numInternal)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩); omega

/-- Splitting the last leaf of `allRightTree ι k` produces `allRightTree ι (k + 1)`. -/
theorem allRightTree_splitLeaf_last (k : ℕ) :
    (allRightTree ι k).splitLeaf ⟨(allRightTree ι k).numLeaves - 1,
      Nat.sub_lt (allRightTree ι k).numLeaves_pos Nat.one_pos⟩ = allRightTree ι (k + 1) := by
  induction k with
  | zero => rw [splitLeaf_def, allRightTree_zero, graftAtLeaf_leaf, ← allRightTree_one_eq_corolla]
  | succ k ih =>
    have hsp := wrapRight_splitLeaf (allRightTree ι k)
      ⟨(allRightTree ι k).numLeaves - 1, Nat.sub_lt (allRightTree ι k).numLeaves_pos Nat.one_pos⟩
    rw [ih, wrapRight_allRightTree] at hsp; rw [← wrapRight_allRightTree]
    refine Eq.trans ?_ hsp.symm; congr 1; apply Fin.ext
    dsimp; rw [numLeaves_wrapRight]; have := (allRightTree ι k).numLeaves_pos; omega

/-- Splitting a leaf of `allRightTree ι k` yields `(allRightTree ι (k + 1)).numLeaves` leaves. -/
theorem numLeaves_splitLeaf_allRightTree (k : ℕ) {i : ℕ} (hi : i < (allRightTree ι k).numLeaves) :
    ((allRightTree ι k).splitLeaf ⟨i, hi⟩).numLeaves = (allRightTree ι (k + 1)).numLeaves := by
  rw [numLeaves_splitLeaf, numLeaves_allRightTree, numLeaves_allRightTree, Nat.succ_mul]; omega

/-- For `Nontrivial ι`, `i < (allRightTree ι (i / (Fintype.card ι - 1) + 1)).numLeaves`. -/
theorem lt_numLeaves_allRightTree_div [Nontrivial ι] (i : ℕ) :
    i < (allRightTree ι (i / (Fintype.card ι - 1) + 1)).numLeaves := by
  rw [numLeaves_allRightTree, Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  have := Nat.div_add_mod i (Fintype.card ι - 1)
  have := Nat.mod_lt i (Nat.sub_pos_of_lt (Fintype.one_lt_card (α := ι))); omega

/-- Any tree `t : ArityTree ι` has the same leaf count as `allRightTree ι t.numInternal`. -/
theorem numLeaves_eq_numLeaves_allRightTree (t : ArityTree ι) :
    t.numLeaves = (allRightTree ι t.numInternal).numLeaves := by
  rw [numLeaves_eq_numInternal_mul, numLeaves_allRightTree]

omit [Nonempty ι] in
private lemma mem_leaves_splitLeaf (t : ArityTree ι) (i : Fin t.numLeaves) (v : List ι) :
    v ∈ (t.splitLeaf i).leaves ↔
      (v ∈ t.leaves ∧ v ≠ t.leafAddr i) ∨ ∃ a : ι, v = t.leafAddr i ++ [a] := by
  have hs : t.leaves = t.leaves.take i.val ++ t.leafAddr i :: t.leaves.drop (i.val + 1) := by
    conv_lhs => rw [← List.take_append_drop i.val t.leaves,
      List.drop_eq_getElem_cons (by rw [t.length_leaves]; exact i.isLt)]; rw [← leafAddr_def]
  have hnd := t.nodup_leaves; rw [hs, List.nodup_append] at hnd
  rw [leaves_splitLeaf, List.mem_append, List.mem_append, List.mem_map]; constructor
  · rintro ((h | ⟨a, _, rfl⟩) | h)
    exacts [Or.inl ⟨hs ▸ List.mem_append_left _ h, fun e ↦ hnd.2.2 _ (e ▸ h) _ List.mem_cons_self
      rfl⟩, Or.inr ⟨a, rfl⟩, Or.inl ⟨hs ▸ List.mem_append_right _ (List.mem_cons_of_mem _ h),
      fun e ↦ (List.nodup_cons.mp hnd.2.1).1 (e ▸ h)⟩]
  · rintro (⟨h, hne⟩ | ⟨a, rfl⟩)
    · rw [hs, List.mem_append, List.mem_cons] at h
      rcases h with h | rfl | h; exacts [Or.inl (Or.inl h), absurd rfl hne, Or.inr h]
    · exact Or.inl (Or.inr ⟨a, mem_orderedAlphabet (ι := ι) a, rfl⟩)

/-- **Split commutativity**: splitting `i` then `j + (Fintype.card ι - 1)` equals `j` then `i`. -/
theorem splitLeaf_splitLeaf_of_lt (t : ArityTree ι) {i j : ℕ} (hi : i < j)
    (hj : j < t.numLeaves) :
    (t.splitLeaf ⟨i, lt_trans hi hj⟩).splitLeaf
        ⟨j + (Fintype.card ι - 1), by rw [t.numLeaves_splitLeaf]; omega⟩ =
      (t.splitLeaf ⟨j, hj⟩).splitLeaf ⟨i, by rw [t.numLeaves_splitLeaf]; omega⟩ := by
  have hc := Fintype.card_pos (α := ι)
  have hj' : (t.splitLeaf ⟨i, lt_trans hi hj⟩).leafAddr ⟨j + (Fintype.card ι - 1),
      by rw [t.numLeaves_splitLeaf]; omega⟩ = t.leafAddr ⟨j, hj⟩ :=
    (leafAddr_splitLeaf_of_gt (by dsimp; omega)).trans (leafAddr_cast rfl (by dsimp; omega))
  have hi' : (t.splitLeaf ⟨j, hj⟩).leafAddr ⟨i, by rw [t.numLeaves_splitLeaf]; omega⟩ =
      t.leafAddr ⟨i, lt_trans hi hj⟩ := leafAddr_splitLeaf_of_lt (by dsimp; exact hi)
  have hinc := addrIncomparable_iff.mp (t.addrIncomparable_leafAddr_of_ne
    (i := ⟨i, lt_trans hi hj⟩) (j := ⟨j, hj⟩) (fun h ↦ hi.ne (congrArg Fin.val h)))
  apply leaves_toFinset_injective; ext v
  simp only [List.mem_toFinset, mem_leaves_splitLeaf, hj', hi']; constructor
  · rintro (⟨⟨hv, hni⟩ | ⟨a, rfl⟩, hnj⟩ | ⟨b, rfl⟩)
    exacts [Or.inl ⟨Or.inl ⟨hv, hnj⟩, hni⟩, Or.inr ⟨a, rfl⟩,
      Or.inl ⟨Or.inr ⟨b, rfl⟩, fun h ↦ hinc.2 ⟨[b], h⟩⟩]
  · rintro (⟨⟨hv, hnj⟩ | ⟨b, rfl⟩, hni⟩ | ⟨a, rfl⟩)
    exacts [Or.inl ⟨Or.inl ⟨hv, hni⟩, hnj⟩, Or.inr ⟨b, rfl⟩,
      Or.inl ⟨Or.inr ⟨a, rfl⟩, fun h ↦ hinc.1 ⟨[a], h⟩⟩]
end WrapAndSpine

section GraftLeavesEquiv
variable {ι : Type*} [LinearOrder ι] [Fintype ι]

private lemma sum_map_finRange : ∀ {m : ℕ} (g : Fin m → ℕ),
    ((List.finRange m).map g).sum = ∑ k : Fin m, g k
  | 0, _ => rfl
  | m + 1, g => by
    simp [List.finRange_succ_last, Fin.sum_univ_castSucc, sum_map_finRange (g ∘ Fin.castSucc)]

private lemma getElem_flatMap_finRange {β : Type*} : ∀ (m : ℕ) (sz : Fin m → ℕ)
    (f : Fin m → List β) (_ : ∀ i, (f i).length = sz i) (i : Fin m) (j : Fin (sz i)) {N : ℕ},
    N = (∑ k : Fin i.val, sz (Fin.castLE i.isLt.le k)) + j.val →
    ∀ (hb : N < ((List.finRange m).flatMap f).length),
    ((List.finRange m).flatMap f)[N]'hb = (f i)[j.val]'(by grind)
  | 0, _, _, _, i, _, _, _, _ => i.elim0
  | m + 1, sz, f, hf, i, j, N, hN, hb => by
    have hflat : (List.finRange (m + 1)).flatMap f =
        (List.finRange m).flatMap (f ∘ Fin.castSucc) ++ f (Fin.last m) := by
      simp [List.finRange_succ_last, List.flatMap_map]; rfl
    have hlen : ((List.finRange m).flatMap (f ∘ Fin.castSucc)).length =
        ∑ k : Fin m, sz k.castSucc := by rw [List.length_flatMap]; simp [hf, sum_map_finRange]
    refine i.lastCases (motive := fun i ↦ ∀ (j : Fin (sz i))
      (hN : N = (∑ k : Fin i.val, sz (Fin.castLE i.isLt.le k)) + j.val),
      ((List.finRange (m + 1)).flatMap f)[N]'hb = (f i)[j.val]'(by grind)) (fun j hN ↦ ?_)
      (fun i' j hN ↦ ?_) j hN
    · have hsum : ∑ k : Fin (Fin.last m).val, sz (Fin.castLE (Fin.last m).isLt.le k) =
          ∑ k : Fin m, sz k.castSucc := Finset.sum_congr rfl fun _ _ ↦ rfl
      have hle : ((List.finRange m).flatMap (f ∘ Fin.castSucc)).length ≤ N := by
        rw [hN, hlen, hsum]; exact Nat.le_add_right _ _
      simp only [hflat, List.getElem_append_right hle, hlen]; congr 1; omega
    · have hlt : N < ((List.finRange m).flatMap (f ∘ Fin.castSucc)).length := by
        rw [hlen]; exact lt_of_lt_of_le (by rw [finSigmaFinEquiv_apply]; simp [hN] :
          N < (finSigmaFinEquiv (n := fun k : Fin m ↦ sz k.castSucc) ⟨i', j⟩ : ℕ).succ)
          (Fin.isLt _)
      simp only [hflat, List.getElem_append_left hlt]
      exact getElem_flatMap_finRange m (sz ∘ Fin.castSucc) (f ∘ Fin.castSucc)
        (fun k ↦ hf k.castSucc) i' j hN hlt

/-- Canonical decomposition of leaf indices of `t.graftLeaves f` into pairs `⟨i, j⟩`. -/
def graftLeavesSigmaEquiv (t : ArityTree ι) (f : Fin t.numLeaves → ArityTree ι) :
    Fin (t.graftLeaves f).numLeaves ≃ Σ i : Fin t.numLeaves, Fin (f i).numLeaves :=
  (finCongr (t.numLeaves_graftLeaves f)).trans finSigmaFinEquiv.symm

/-- Definitional expansion of `ArityTree.graftLeavesSigmaEquiv`. -/
theorem graftLeavesSigmaEquiv_def (t : ArityTree ι) (f : Fin t.numLeaves → ArityTree ι) :
    graftLeavesSigmaEquiv t f =
      (finCongr (t.numLeaves_graftLeaves f)).trans finSigmaFinEquiv.symm := by rfl

/-- Evaluating `(t.graftLeaves f).leafAddr` at `(graftLeavesSigmaEquiv t f).symm ⟨i, j⟩`. -/
theorem leafAddr_graftLeavesSigmaEquiv_symm (t : ArityTree ι) (f : Fin t.numLeaves → ArityTree ι)
    (i : Fin t.numLeaves) (j : Fin (f i).numLeaves) :
    (t.graftLeaves f).leafAddr ((graftLeavesSigmaEquiv t f).symm ⟨i, j⟩) =
      t.leafAddr i ++ (f i).leafAddr j := by
  let g : Fin t.numLeaves → List (List ι) := fun k ↦ (f k).leaves.map (t.leafAddr k ++ ·)
  have hflat : (t.graftLeaves f).leaves = (List.finRange t.numLeaves).flatMap g :=
    leaves_graftLeaves t f
  rw [leafAddr_def]; simp_rw [hflat]
  rw [getElem_flatMap_finRange t.numLeaves (fun k ↦ (f k).numLeaves) g (fun k ↦ by simp [g])
    i j (by simp [graftLeavesSigmaEquiv_def, finSigmaFinEquiv_apply]) (by
      rw [← hflat, length_leaves]; exact ((graftLeavesSigmaEquiv t f).symm ⟨i, j⟩).isLt),
    List.getElem_map]; congr 1; exact (leafAddr_def _ _).symm
end GraftLeavesEquiv
end PaperLib.ArityTree

/-! ### 2. Canonical generators `xGen` and `cGen`, graft-leaves invariance, and generating sets -/

namespace ThompsonGroupVn

section EquivHelpers
private lemma mkTreePair_eq_of_mem_thompsonFn {ι : Type*} [LinearOrder ι] [Fintype ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [Nontrivial ι] {D R : ArityTree ι}
    (h : D.numLeaves = R.numLeaves) {σ : Fin D.numLeaves ≃ Fin R.numLeaves}
    (hm : mkTreePair D R σ ∈ thompsonFn ι) : mkTreePair D R σ = mkTreePair D R (finCongr h) := by
  rw [show σ = finCongr h from Equiv.ext fun i ↦ Fin.ext
    (ThompsonGroupV.isOrderEquiv_iff.mp (mkTreePair_mem_thompsonFn_iff.mp hm) i)]

private lemma mkTreePair_congr {ι : Type*} [LinearOrder ι] [Fintype ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] {D₁ D₂ R₁ R₂ : ArityTree ι} (hD : D₁ = D₂)
    (hR : R₁ = R₂) (σ₁ : Fin D₁.numLeaves ≃ Fin R₁.numLeaves) :
    mkTreePair D₁ R₁ σ₁ = mkTreePair D₂ R₂ ((finCongr (congrArg ArityTree.numLeaves hD.symm)).trans
      (σ₁.trans (finCongr (congrArg ArityTree.numLeaves hR)))) := by subst hD; subst hR; rfl

private lemma mkTreePair_congr_mem_thompsonFn {ι : Type*} [LinearOrder ι] [Fintype ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [Nontrivial ι] {D₁ D₂ R₁ R₂ : ArityTree ι}
    (hD : D₁ = D₂) (hR : R₁ = R₂) (hsz : D₂.numLeaves = R₂.numLeaves)
    (σ₁ : Fin D₁.numLeaves ≃ Fin R₁.numLeaves) (hm : mkTreePair D₁ R₁ σ₁ ∈ thompsonFn ι) :
    mkTreePair D₁ R₁ σ₁ = mkTreePair D₂ R₂ (finCongr hsz) := by
  rw [mkTreePair_congr hD hR σ₁]
  exact mkTreePair_eq_of_mem_thompsonFn hsz (by rwa [← mkTreePair_congr hD hR σ₁])

private lemma heq_equiv_apply {m₁ m₂ n₁ n₂ : ℕ} {f : Fin m₁ ≃ Fin n₁} {g : Fin m₂ ≃ Fin n₂}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (hfg : HEq f g) (p : Fin m₁) :
    (g (p.cast hm) : ℕ) = (f p : ℕ) := by subst hm; subst hn; cases eq_of_heq hfg; rfl

private lemma val_splitLeafSumEquiv_symm_inr {ι : Type*} [LinearOrder ι] [Fintype ι] [Nonempty ι]
    {t : ArityTree ι} (i : Fin t.numLeaves) (a : ι) :
    ((t.splitLeafSumEquiv i).symm (.inr a) : ℕ) = i.val + (branchOrderEquiv ι a).val := by
  have hlt : i.val + (branchOrderEquiv ι a).val < (t.splitLeaf i).numLeaves := by
    rw [t.numLeaves_splitLeaf]; have := i.isLt; have := (branchOrderEquiv ι a).isLt; omega
  exact congrArg Fin.val ((t.splitLeaf i).leafAddr_injective (by
    rw [leafAddr_splitLeaf_mid t i a, leafAddr_splitLeafSumEquiv_symm_inr] :
    (t.splitLeaf i).leafAddr ⟨i.val + (branchOrderEquiv ι a).val, hlt⟩ = _)).symm

private lemma splitLeafEquiv_symm_inr_eq {ι : Type*} [LinearOrder ι] [Fintype ι] [Nonempty ι]
    [Nontrivial ι] [TopologicalSpace ι] [DiscreteTopology ι]
    (D R : ArityTree ι) (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (i : Fin D.numLeaves) (a : ι) :
    splitLeafEquiv D R σ i ((D.splitLeafSumEquiv i).symm (.inr a)) =
      (R.splitLeafSumEquiv (σ i)).symm (.inr a) := by
  apply (R.splitLeaf (σ i)).leafAddr_injective
  have hc : PiNat.wordCylinder ((R.splitLeaf (σ i)).leafAddr (splitLeafEquiv D R σ i
      ((D.splitLeafSumEquiv i).symm (.inr a)))) =
      PiNat.wordCylinder ((R.splitLeaf (σ i)).leafAddr
        ((R.splitLeafSumEquiv (σ i)).symm (.inr a))) := by
    rw [← PiNat.range_prependWord, ← PiNat.range_prependWord]; refine congrArg Set.range (funext ?_)
    intro w; rw [← mkTreePair_smul_prependWord, mkTreePair_splitLeaf,
      leafAddr_splitLeafSumEquiv_symm_inr, PiNat.prependWord_append, mkTreePair_smul_prependWord,
      ← PiNat.prependWord_append, leafAddr_splitLeafSumEquiv_symm_inr]
  exact (PiNat.wordCylinder_subset_wordCylinder_iff.mp hc.symm.subset).eq_of_length_le
    (PiNat.wordCylinder_subset_wordCylinder_iff.mp hc.subset).length_le
end EquivHelpers

section GraftLeavesAPI
variable {ι : Type*} [LinearOrder ι] [Fintype ι]

/-- Induced leaf bijection between `D.graftLeaves g` and `R.graftLeaves (g ∘ σ.symm)`. -/
def graftLeavesEquiv (D R : ArityTree ι) (σ : Fin D.numLeaves ≃ Fin R.numLeaves)
    (g : Fin D.numLeaves → ArityTree ι) :
    Fin (D.graftLeaves g).numLeaves ≃ Fin (R.graftLeaves (g ∘ σ.symm)).numLeaves :=
  (D.graftLeavesSigmaEquiv g).trans <| (Equiv.sigmaCongr σ fun i ↦ finCongr
    (congrArg (fun k ↦ (g k).numLeaves) (σ.symm_apply_apply i).symm)).trans
      (R.graftLeavesSigmaEquiv (g ∘ σ.symm)).symm

/-- Definitional expansion of `ThompsonGroupVn.graftLeavesEquiv`. -/
theorem graftLeavesEquiv_def (D R : ArityTree ι) (σ : Fin D.numLeaves ≃ Fin R.numLeaves)
    (g : Fin D.numLeaves → ArityTree ι) : graftLeavesEquiv D R σ g =
    (D.graftLeavesSigmaEquiv g).trans ((Equiv.sigmaCongr σ fun i ↦ finCongr
      (congrArg (fun k ↦ (g k).numLeaves) (σ.symm_apply_apply i).symm)).trans
        (R.graftLeavesSigmaEquiv (g ∘ σ.symm)).symm) := by rfl

/-- Grafting subtrees `g` at leaves of `D` and `g ∘ σ.symm` at leaves of `R` preserves
`mkTreePair D R σ`. -/
theorem mkTreePair_graftLeaves [Nonempty ι] [TopologicalSpace ι] [DiscreteTopology ι]
    (D R : ArityTree ι) (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (g : Fin D.numLeaves →
      ArityTree ι) :
    mkTreePair (D.graftLeaves g) (R.graftLeaves (g ∘ σ.symm)) (graftLeavesEquiv D R σ g) =
      mkTreePair D R σ := by
  apply Subtype.ext; rw [coe_mkTreePair, coe_mkTreePair]; refine Homeomorph.ext fun x ↦ ?_
  rw [← (D.graftLeaves g).prependWord_leafAddr_leafTail x]
  generalize (D.graftLeaves g).leafIdx x = p; generalize (D.graftLeaves g).leafTail x = w
  rw [← (D.graftLeavesSigmaEquiv g).symm_apply_apply p]; rcases D.graftLeavesSigmaEquiv g p with ⟨i,
    j⟩
  have hge : graftLeavesEquiv D R σ g ((D.graftLeavesSigmaEquiv g).symm ⟨i, j⟩) =
      (R.graftLeavesSigmaEquiv (g ∘ σ.symm)).symm ⟨σ i, j.cast (congrArg
        (fun k ↦ (g k).numLeaves) (σ.symm_apply_apply i).symm)⟩ := by
    rw [graftLeavesEquiv_def, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.trans_apply]; rfl
  rw [treePairHomeomorph_prependWord, hge, leafAddr_graftLeavesSigmaEquiv_symm,
    leafAddr_graftLeavesSigmaEquiv_symm]; dsimp only [Function.comp_apply]
  rw [leafAddr_cast (congrArg g (σ.symm_apply_apply i)) rfl,
    PiNat.prependWord_append, PiNat.prependWord_append, treePairHomeomorph_prependWord]
end GraftLeavesAPI

section Generators
private lemma one_le_card_sub_one (ι : Type*) [Fintype ι] [Nontrivial ι] :
    1 ≤ Fintype.card ι - 1 := by have := Fintype.one_lt_card (α := ι); omega

private lemma splitLeaf_cast_eq {ι : Type*} [LinearOrder ι] [Fintype ι] {s₁ s₂ : ArityTree ι}
    (h : s₁ = s₂) {i₁ : Fin s₁.numLeaves} {i₂ : Fin s₂.numLeaves} (hi : i₁.val = i₂.val) :
    s₁.splitLeaf i₁ = s₂.splitLeaf i₂ := by subst h; cases Fin.ext hi; rfl

private lemma lt_numInternal_succ_mul_card_sub_one (ι : Type*) [Fintype ι] [Nontrivial ι]
    (i : ℕ) : i < (i / (Fintype.card ι - 1) + 1) * (Fintype.card ι - 1) := by
  have := Nat.mod_lt i (one_le_card_sub_one ι); have := Nat.div_add_mod i (Fintype.card ι - 1)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega

variable (ι : Type*) [LinearOrder ι] [Fintype ι] [Nonempty ι]

private lemma allRightTree_leafAddr_eq_last_of_getLast [Nontrivial ι] {k : ℕ}
    {j : Fin (allRightTree ι k).numLeaves}
    (hlast : ((allRightTree ι k).leafAddr j).getLast? = some (maxBranch ι)) :
    j.val = (allRightTree ι k).numLeaves - 1 := by
  have hm := one_le_card_sub_one ι
  induction k with
  | zero => have := numLeaves_allRightTree ι 0; have := j.isLt; omega
  | succ k ih =>
    let jw : Fin (allRightTree ι k).wrapRight.numLeaves :=
      ⟨j.val, by rw [wrapRight_allRightTree]; exact j.isLt⟩
    have hc : (allRightTree ι (k + 1)).leafAddr j = (allRightTree ι k).wrapRight.leafAddr jw :=
      leafAddr_cast (wrapRight_allRightTree k).symm rfl
    by_cases hlt : jw.val < Fintype.card ι - 1
    · obtain ⟨ha, haddr⟩ := wrapRight_leafAddr_of_lt (allRightTree ι k) hlt
      rw [hc, haddr, List.getLast?_singleton, Option.some.injEq] at hlast
      exact absurd hlast ha
    · have hle : Fintype.card ι - 1 ≤ jw.val := Nat.le_of_not_lt hlt
      rw [hc, wrapRight_leafAddr_of_ge (allRightTree ι k) hle] at hlast
      have := numLeaves_allRightTree ι (k + 1); rw [Nat.succ_mul] at this; have := j.isLt
      cases k with
      | zero => dsimp [jw] at hle; omega
      | succ k' =>
        set j' : Fin (allRightTree ι (k' + 1)).numLeaves :=
          ⟨jw.val - (Fintype.card ι - 1), by rw [numLeaves_allRightTree]; dsimp [jw]; omega⟩
        have hne : (allRightTree ι (k' + 1)).leafAddr j' ≠ [] := fun hem ↦ by
          have hnil := nil_mem_leaves_iff.mp (hem ▸ (allRightTree ι _).leafAddr_mem_leaves j')
          rw [allRightTree_succ] at hnil; exact node_ne_leaf _ hnil
        have hlast' : ((allRightTree ι (k' + 1)).leafAddr j').getLast? = some (maxBranch ι) := by
          match ht : (allRightTree ι (k' + 1)).leafAddr j' with
          | [] => exact absurd ht hne | _ :: _ => simpa [ht] using hlast
        have hih := ih (j := j') hlast'
        have hsub : (allRightTree ι (k' + 1)).numLeaves - 1 = (k' + 1) * (Fintype.card ι - 1) := by
          rw [numLeaves_allRightTree]; omega
        rw [hsub] at hih; dsimp [j', jw] at hih hle; omega

private lemma length_leafAddr_allRightTree [Nontrivial ι] {k : ℕ}
    {i : Fin (allRightTree ι k).numLeaves} (hi : i.val < k * (Fintype.card ι - 1)) :
    ((allRightTree ι k).leafAddr i).length = i.val / (Fintype.card ι - 1) + 1 := by
  have hm := one_le_card_sub_one ι
  induction k with
  | zero => omega
  | succ k ih =>
    have hk1 : (k + 1) * (Fintype.card ι - 1) =
        k * (Fintype.card ι - 1) + (Fintype.card ι - 1) := Nat.succ_mul k _
    let iw : Fin (allRightTree ι k).wrapRight.numLeaves :=
      ⟨i.val, by rw [wrapRight_allRightTree]; exact i.isLt⟩
    have hc : (allRightTree ι (k + 1)).leafAddr i = (allRightTree ι k).wrapRight.leafAddr iw :=
      leafAddr_cast (wrapRight_allRightTree k).symm rfl
    by_cases hlt : iw.val < Fintype.card ι - 1
    · rw [hc, (wrapRight_leafAddr_of_lt (allRightTree ι k) hlt).2, List.length_singleton,
        Nat.div_eq_of_lt hlt]
    · have hle : Fintype.card ι - 1 ≤ iw.val := Nat.le_of_not_lt hlt
      have hij : i.val - (Fintype.card ι - 1) < k * (Fintype.card ι - 1) := by
        dsimp [iw] at hle; rw [hk1] at hi; omega
      let j : Fin (allRightTree ι k).numLeaves := ⟨i.val - (Fintype.card ι - 1), by
        rw [numLeaves_allRightTree ι k]; exact Nat.lt_succ_of_lt hij⟩
      rw [hc, wrapRight_leafAddr_of_ge (allRightTree ι k) hle, List.length_cons,
        ih (i := j) hij, show j.val = i.val - (Fintype.card ι - 1) from rfl]
      conv_rhs => rw [show i.val = i.val - (Fintype.card ι - 1) + (Fintype.card ι - 1) by
        dsimp [iw] at hle; omega, Nat.add_div_right _ hm]

private lemma splitLeaf_eq_allRightTree_last [Nontrivial ι] {D₀ : ArityTree ι}
    {i₀ : Fin D₀.numLeaves} {k : ℕ} (hD : D₀.splitLeaf i₀ = allRightTree ι k) :
    i₀.val + (Fintype.card ι - 1) = (allRightTree ι k).numLeaves - 1 := by
  let p_max := (D₀.splitLeafSumEquiv i₀).symm (.inr (maxBranch ι))
  rw [← show p_max.val = i₀.val + (Fintype.card ι - 1) by
    rw [val_splitLeafSumEquiv_symm_inr, branchOrderEquiv_maxBranch]]
  exact allRightTree_leafAddr_eq_last_of_getLast ι (j :=
    p_max.cast (congrArg ArityTree.numLeaves hD))
    (by rw [← leafAddr_cast hD rfl]; dsimp [p_max]
        rw [leafAddr_splitLeafSumEquiv_symm_inr, List.getLast?_append_of_ne_nil _ (by simp)]; rfl)

variable [TopologicalSpace ι] [DiscreteTopology ι]

private lemma splitLeaf_allRightTree_reduced_aux [Nontrivial ι] {D₀ R₀ D : ArityTree ι}
    {σ₀ : Fin D₀.numLeaves ≃ Fin R₀.numLeaves} {i₀ : Fin D₀.numLeaves} {k : ℕ}
    {σ : Fin D.numLeaves ≃ Fin (allRightTree ι k).numLeaves}
    (hD : D₀.splitLeaf i₀ = D) (hR : R₀.splitLeaf (σ₀ i₀) = allRightTree ι k)
    (hσ : HEq (splitLeafEquiv D₀ R₀ σ₀ i₀) σ) :
    let hiD : i₀.val < D.numLeaves := by
      rw [← congrArg ArityTree.numLeaves hD, D₀.numLeaves_splitLeaf]; have := i₀.isLt; omega
    let hiD_max : i₀.val + (Fintype.card ι - 1) < D.numLeaves := by
      rw [← congrArg ArityTree.numLeaves hD, D₀.numLeaves_splitLeaf]; have := i₀.isLt; omega
    (σ₀ i₀).val + (Fintype.card ι - 1) = (allRightTree ι k).numLeaves - 1 ∧
      (σ ⟨i₀.val, hiD⟩ : ℕ) = (σ₀ i₀).val ∧ (D.leafAddr ⟨i₀.val, hiD⟩).length =
        (D.leafAddr ⟨i₀.val + (Fintype.card ι - 1), hiD_max⟩).length := by
  have hsz := congrArg ArityTree.numLeaves hD; have hszR := congrArg ArityTree.numLeaves hR
  let p_min := (D₀.splitLeafSumEquiv i₀).symm (.inr (minBranch ι))
  let p_max := (D₀.splitLeafSumEquiv i₀).symm (.inr (maxBranch ι))
  have hm : p_min.val = i₀.val := by
    rw [val_splitLeafSumEquiv_symm_inr, branchOrderEquiv_minBranch, add_zero]
  have hM : p_max.val = i₀.val + (Fintype.card ι - 1) := by
    rw [val_splitLeafSumEquiv_symm_inr, branchOrderEquiv_maxBranch]
  refine ⟨splitLeaf_eq_allRightTree_last ι hR, ?_, ?_⟩
  · rw [← show p_min.cast hsz = ⟨i₀.val, _⟩ from Fin.ext hm, heq_equiv_apply hsz hszR hσ p_min]
    dsimp [p_min]; rw [splitLeafEquiv_symm_inr_eq, val_splitLeafSumEquiv_symm_inr,
      branchOrderEquiv_minBranch, add_zero]
  · rw [leafAddr_cast hD.symm hm.symm, leafAddr_cast hD.symm hM.symm]
    simp [p_min, p_max, leafAddr_splitLeafSumEquiv_symm_inr]

section XGenSection
variable [Nontrivial ι]

/-- Canonical positive generator $x_i \in F_n$ (`i : ℕ`). -/
def xGen (i : ℕ) : thompsonFn ι :=
  let q := i / (Fintype.card ι - 1); have hi := lt_numLeaves_allRightTree_div (ι := ι) i
  ⟨mkTreePair ((allRightTree ι (q + 1)).splitLeaf ⟨i, hi⟩) (allRightTree ι (q + 2))
      (finCongr (numLeaves_splitLeaf_allRightTree (q + 1) hi)),
    mkTreePair_mem_thompsonFn_iff.mpr (ThompsonGroupV.isOrderEquiv_iff.mpr fun _ ↦ rfl)⟩

/-- Definitional expansion of `ThompsonGroupVn.xGen`. -/
theorem xGen_def (i : ℕ) : xGen ι i =
    ⟨mkTreePair ((allRightTree ι (i / (Fintype.card ι - 1) + 1)).splitLeaf
        ⟨i, lt_numLeaves_allRightTree_div i⟩) (allRightTree ι (i / (Fintype.card ι - 1) + 2))
        (finCongr (numLeaves_splitLeaf_allRightTree _ _)),
      mkTreePair_mem_thompsonFn_iff.mpr (ThompsonGroupV.isOrderEquiv_iff.mpr fun _ ↦ rfl)⟩ := by rfl

/-- Underlying `ThompsonGroupVn ι` value of `ThompsonGroupVn.xGen`. -/
@[simp] theorem coe_xGen (i : ℕ) : (xGen ι i : ThompsonGroupVn ι) =
    mkTreePair ((allRightTree ι (i / (Fintype.card ι - 1) + 1)).splitLeaf
        ⟨i, lt_numLeaves_allRightTree_div i⟩) (allRightTree ι (i / (Fintype.card ι - 1) + 2))
      (finCongr (numLeaves_splitLeaf_allRightTree _ _)) := by rfl

/-- Stabilized tree-pair representation of `xGen ι i` at depth `k` with
`i < k * (Fintype.card ι - 1)`. -/
theorem xGen_eq_mkTreePair_of_lt {i k : ℕ} (hk : i < k * (Fintype.card ι - 1)) :
    (xGen ι i : ThompsonGroupVn ι) =
      mkTreePair ((allRightTree ι k).splitLeaf ⟨i, by rw [numLeaves_allRightTree]; omega⟩)
        (allRightTree ι (k + 1)) (finCongr (numLeaves_splitLeaf_allRightTree k _)) := by
  have hm := one_le_card_sub_one ι
  have hle : i / (Fintype.card ι - 1) + 1 ≤ k := by
    by_contra hlt
    have := Nat.mul_le_mul_right (Fintype.card ι - 1) (show k ≤ i / (Fintype.card ι - 1) by omega)
    have := Nat.div_mul_le_self i (Fintype.card ι - 1); omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle; clear hle
  induction d with
  | zero => simp
  | succ d ih =>
    let k' := i / (Fintype.card ι - 1) + 1 + d
    have hk_prev : i < k' * (Fintype.card ι - 1) := lt_of_lt_of_le
      (lt_numInternal_succ_mul_card_sub_one ι i) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    have hiT : i < (allRightTree ι k').numLeaves := by rw [numLeaves_allRightTree]; omega
    let D := (allRightTree ι k').splitLeaf ⟨i, hiT⟩
    let lastD : Fin D.numLeaves := ⟨D.numLeaves - 1, Nat.sub_lt D.numLeaves_pos Nat.one_pos⟩
    let σ := finCongr (numLeaves_splitLeaf_allRightTree k' hiT)
    have hD_eq : D.splitLeaf lastD = (allRightTree ι (k' + 1)).splitLeaf
        ⟨i, by rw [numLeaves_allRightTree, Nat.succ_mul]; omega⟩ := by
      have hsc : D.splitLeaf lastD = ((allRightTree ι k').splitLeaf ⟨i, hiT⟩).splitLeaf
          ⟨k' * (Fintype.card ι - 1) + (Fintype.card ι - 1), by
            rw [numLeaves_splitLeaf, numLeaves_allRightTree]; omega⟩ :=
        splitLeaf_cast_eq rfl (by
          dsimp [lastD, D]; rw [numLeaves_splitLeaf, numLeaves_allRightTree]; omega)
      rw [hsc, splitLeaf_splitLeaf_of_lt (allRightTree ι k') hk_prev
        (by rw [numLeaves_allRightTree]; omega)]
      exact splitLeaf_cast_eq ((splitLeaf_cast_eq rfl (by
        dsimp; rw [numLeaves_allRightTree]; omega)).trans (allRightTree_splitLeaf_last (ι :=
          ι) k')) rfl
    have hR_eq : (allRightTree ι (k' + 1)).splitLeaf (σ lastD) = allRightTree ι (k' + 2) :=
      (splitLeaf_cast_eq rfl (by dsimp [σ, lastD]; rw [numLeaves_splitLeaf_allRightTree])).trans
        (allRightTree_splitLeaf_last (ι := ι) (k' + 1))
    rw [ih hk_prev, ← mkTreePair_splitLeaf D (allRightTree ι (k' + 1)) σ lastD]
    exact mkTreePair_congr_mem_thompsonFn hD_eq hR_eq _ _ (by
      rw [mkTreePair_splitLeaf, ← ih hk_prev]; exact (xGen ι i).property)

/-- The canonical tree-pair representation of `xGen ι i` is reduced. -/
theorem isReducedTreePair_xGen (i : ℕ) : IsReducedTreePair
    ((allRightTree ι (i / (Fintype.card ι - 1) + 1)).splitLeaf ⟨i, lt_numLeaves_allRightTree_div i⟩)
    (allRightTree ι (i / (Fintype.card ι - 1) + 2))
    (finCongr (numLeaves_splitLeaf_allRightTree _ _)) := by
  have hm := one_le_card_sub_one ι; let q := i / (Fintype.card ι - 1)
  have hi_lt : i < (q + 1) * (Fintype.card ι - 1) := lt_numInternal_succ_mul_card_sub_one ι i
  have hqi : q * (Fintype.card ι - 1) ≤ i := Nat.div_mul_le_self i _
  have hmul1 : (q + 1) * (Fintype.card ι - 1) = q * (Fintype.card ι - 1) + (Fintype.card ι - 1) :=
    Nat.succ_mul q _
  have hmul2 : (q + 2) * (Fintype.card ι - 1) =
      (q + 1) * (Fintype.card ι - 1) + (Fintype.card ι - 1) := Nat.succ_mul (q + 1) _
  have hiT : i < (allRightTree ι (q + 1)).numLeaves := lt_numLeaves_allRightTree_div i
  rw [isReducedTreePair_iff]; rintro D₀ R₀ σ₀ i₀ ⟨hD, hR, hσ⟩
  obtain ⟨hlast, hσi, hlen_eq⟩ := splitLeaf_allRightTree_reduced_aux ι hD.symm hR.symm hσ.symm
  have hi₀_eq : i₀.val = (σ₀ i₀).val := by simpa using hσi
  rw [numLeaves_allRightTree, hmul2] at hlast
  have hi₀_val : i₀.val = (q + 1) * (Fintype.card ι - 1) := by omega
  let b := (branchOrderEquiv ι).symm ⟨(q + 1) * (Fintype.card ι - 1) - i, by
    have := Fintype.card_pos (α := ι); omega⟩
  have hb : (branchOrderEquiv ι b).val = (q + 1) * (Fintype.card ι - 1) - i := by simp [b]
  have hmin_mid : ((allRightTree ι (q + 1)).splitLeaf ⟨i, hiT⟩).leafAddr ⟨i₀.val, by
      rw [numLeaves_splitLeaf, numLeaves_allRightTree]; omega⟩ =
      (allRightTree ι (q + 1)).leafAddr ⟨i, hiT⟩ ++ [b] :=
    (leafAddr_cast rfl (by dsimp; rw [hb, hi₀_val]; omega)).trans (leafAddr_splitLeaf_mid _ _ _)
  have hmax_gt : ((allRightTree ι (q + 1)).splitLeaf ⟨i, hiT⟩).leafAddr
      ⟨i₀.val + (Fintype.card ι - 1), by rw [numLeaves_splitLeaf, numLeaves_allRightTree]; omega⟩ =
      (allRightTree ι (q + 1)).leafAddr ⟨(q + 1) * (Fintype.card ι - 1),
        by rw [numLeaves_allRightTree]; omega⟩ :=
    (leafAddr_splitLeaf_of_gt (by dsimp; rw [hi₀_val]; omega)).trans
      (leafAddr_cast rfl (by dsimp; rw [hi₀_val]; omega))
  have hlen1 := length_leafAddr_allRightTree ι (i := ⟨i, hiT⟩) (by dsimp; exact hi_lt)
  have hlen2 : ((allRightTree ι (q + 1)).leafAddr ⟨(q + 1) * (Fintype.card ι - 1),
      by rw [numLeaves_allRightTree]; omega⟩).length = q + 1 := by
    rw [leafAddr_cast rfl (k₂ := ⟨(allRightTree ι (q + 1)).numLeaves - 1,
      Nat.sub_lt (allRightTree ι (q + 1)).numLeaves_pos Nat.one_pos⟩)
      (by dsimp; rw [numLeaves_allRightTree]; omega), leafAddr_allRightTree_last,
      List.length_replicate]
  rw [hmin_mid, hmax_gt, List.length_append, List.length_singleton, hlen1, hlen2] at hlen_eq
  change (i / (Fintype.card ι - 1) + 1) + 1 = q + 1 at hlen_eq; dsimp [q] at hlen_eq; omega

/-- Minimal caret count of `xGen ι i` equals `i / (Fintype.card ι - 1) + 2`. -/
theorem numCarets_xGen (i : ℕ) :
    numCarets ((xGen ι i : thompsonFn ι) : ThompsonGroupVn ι) = i / (Fintype.card ι - 1) + 2 := by
  rw [coe_xGen, numCarets_eq_of_isReduced (isReducedTreePair_xGen ι i) rfl,
    numInternal_splitLeaf, numInternal_allRightTree]

/-- Every canonical generator `xGen ι i` is nontrivial (`xGen ι i ≠ 1`). -/
theorem xGen_ne_one (i : ℕ) : xGen ι i ≠ 1 := by
  intro h; have hc := congrArg (fun g : thompsonFn ι ↦ numCarets (g : ThompsonGroupVn ι)) h
  rw [numCarets_xGen, Subgroup.coe_one, numCarets_one] at hc; exact Nat.succ_ne_zero _ hc

/-- Fundamental commutation relation in `thompsonFn ι`: for `i < j`,
`xGen ι i * xGen ι j = xGen ι (j + (Fintype.card ι - 1)) * xGen ι i`. -/
theorem xGen_mul_xGen_of_lt {i j : ℕ} (hij : i < j) :
    xGen ι i * xGen ι j = xGen ι (j + (Fintype.card ι - 1)) * xGen ι i := by
  apply Subtype.ext; rw [Subgroup.coe_mul, Subgroup.coe_mul]
  have hm := one_le_card_sub_one ι; let k := j / (Fintype.card ι - 1) + 1
  have hk_succ : (k + 1) * (Fintype.card ι - 1) =
      k * (Fintype.card ι - 1) + (Fintype.card ι - 1) := Nat.succ_mul k _
  have hj_lt : j < k * (Fintype.card ι - 1) := lt_numInternal_succ_mul_card_sub_one ι j
  have hi_lt : i < k * (Fintype.card ι - 1) := lt_trans hij hj_lt
  let Tk := allRightTree ι k; let Tk1 := allRightTree ι (k + 1)
  have hjTk : j < Tk.numLeaves := by rw [numLeaves_allRightTree]; omega
  have hiTk : i < Tk.numLeaves := by rw [numLeaves_allRightTree]; omega
  let i_idx : Fin (Tk.splitLeaf ⟨j, hjTk⟩).numLeaves :=
    ⟨i, lt_of_lt_of_le hiTk (by rw [numLeaves_splitLeaf]; exact Nat.le_add_right _ _)⟩
  let jm_idx : Fin (Tk.splitLeaf ⟨i, hiTk⟩).numLeaves :=
    ⟨j + (Fintype.card ι - 1), by rw [numLeaves_splitLeaf]; omega⟩
  obtain ⟨σL, hLHS⟩ : ∃ σL, (xGen ι i : ThompsonGroupVn ι) * (xGen ι j : ThompsonGroupVn ι) =
      mkTreePair ((Tk.splitLeaf ⟨j, hjTk⟩).splitLeaf i_idx) (allRightTree ι (k + 2)) σL := by
    have hcast : Tk1.splitLeaf (finCongr (numLeaves_splitLeaf_allRightTree k hjTk) i_idx) =
        Tk1.splitLeaf ⟨i, by rw [numLeaves_allRightTree]; omega⟩ := splitLeaf_cast_eq rfl rfl
    rw [xGen_eq_mkTreePair_of_lt ι (by omega : i < (k + 1) * (Fintype.card ι - 1)),
      xGen_eq_mkTreePair_of_lt ι hj_lt, ← mkTreePair_splitLeaf _ _ _ i_idx,
      mkTreePair_congr rfl hcast _, mkTreePair_mul_same]; exact ⟨_, rfl⟩
  obtain ⟨σR, hRHS⟩ : ∃ σR, (xGen ι (j + (Fintype.card ι - 1)) : ThompsonGroupVn ι) *
      (xGen ι i : ThompsonGroupVn ι) =
      mkTreePair ((Tk.splitLeaf ⟨i, hiTk⟩).splitLeaf jm_idx) (allRightTree ι (k + 2)) σR := by
    have hcast : Tk1.splitLeaf (finCongr (numLeaves_splitLeaf_allRightTree k hiTk) jm_idx) =
        Tk1.splitLeaf ⟨j + (Fintype.card ι - 1), by rw [numLeaves_allRightTree]; omega⟩ :=
      splitLeaf_cast_eq rfl rfl
    rw [xGen_eq_mkTreePair_of_lt ι (by omega : j + (Fintype.card ι - 1) < (k + 1) * _),
      xGen_eq_mkTreePair_of_lt ι hi_lt, ← mkTreePair_splitLeaf _ _ _ jm_idx,
      mkTreePair_congr rfl hcast _, mkTreePair_mul_same]; exact ⟨_, rfl⟩
  have hsz : ((Tk.splitLeaf ⟨j, hjTk⟩).splitLeaf i_idx).numLeaves =
      (allRightTree ι (k + 2)).numLeaves := by
    dsimp [Tk]; rw [numLeaves_splitLeaf, numLeaves_splitLeaf_allRightTree,
      numLeaves_allRightTree, numLeaves_allRightTree]; simp only [Nat.add_mul, Nat.one_mul]; omega
  rw [hLHS, hRHS, mkTreePair_congr_mem_thompsonFn rfl rfl hsz σL
      (by rw [← hLHS]; exact (thompsonFn ι).mul_mem (xGen ι i).property (xGen ι j).property),
    mkTreePair_congr_mem_thompsonFn (splitLeaf_splitLeaf_of_lt Tk hij hjTk) rfl hsz σR
      (by rw [← hRHS]; exact (thompsonFn ι).mul_mem (xGen ι _).property (xGen ι i).property)]

/-- Conjugation shift relation: for `i < j`,
`xGen ι i * xGen ι j * (xGen ι i)⁻¹ = xGen ι (j + (Fintype.card ι - 1))`. -/
theorem xGen_conj {i j : ℕ} (hij : i < j) :
    xGen ι i * xGen ι j * (xGen ι i)⁻¹ = xGen ι (j + (Fintype.card ι - 1)) := by
  rw [xGen_mul_xGen_of_lt ι hij, mul_inv_cancel_right]

/-- Iterated conjugation by `xGen ι 0`: for `1 ≤ δ`,
`xGen ι 0 ^ γ * xGen ι δ * (xGen ι 0) ^ (-(γ : ℤ)) = xGen ι (δ + γ * (Fintype.card ι - 1))`. -/
theorem xGen_pow_conj {δ : ℕ} (hδ : 1 ≤ δ) (γ : ℕ) :
    xGen ι 0 ^ γ * xGen ι δ * (xGen ι 0) ^ (-(γ : ℤ)) =
      xGen ι (δ + γ * (Fintype.card ι - 1)) := by
  induction γ with
  | zero => simp
  | succ γ ih =>
    calc xGen ι 0 ^ (γ + 1) * xGen ι δ * (xGen ι 0) ^ (-((γ + 1 : ℕ) : ℤ))
        = xGen ι 0 * (xGen ι 0 ^ γ * xGen ι δ * (xGen ι 0) ^ (-(γ : ℤ))) * (xGen ι 0)⁻¹ := by
            simp only [pow_succ', zpow_neg, zpow_natCast, mul_inv_rev]; group
      _ = xGen ι 0 * xGen ι (δ + γ * (Fintype.card ι - 1)) * (xGen ι 0)⁻¹ := by rw [ih]
      _ = xGen ι (δ + (γ + 1) * (Fintype.card ι - 1)) := by
            rw [xGen_conj ι (by omega), Nat.add_mul, Nat.one_mul, add_assoc]

/-- Natural-power conjugation identity for `xGen ι 0`. -/
theorem xGen_pow_nat_conj {δ : ℕ} (hδ : 1 ≤ δ) (γ : ℕ) :
    xGen ι 0 ^ γ * xGen ι δ * (xGen ι 0 ^ γ)⁻¹ = xGen ι (δ + γ * (Fintype.card ι - 1)) := by
  simpa [zpow_neg, zpow_natCast] using xGen_pow_conj ι hδ γ
end XGenSection

section CGenAndGenSets
/-- Canonical cyclic generator `cGen ι k := allRightCyclicLeft ι (k + 1)` in `thompsonTn ι`. -/
def cGen (k : ℕ) : thompsonTn ι := allRightCyclicLeft ι (k + 1)

/-- Definitional expansion of `ThompsonGroupVn.cGen`. -/
theorem cGen_def (k : ℕ) : cGen ι k = allRightCyclicLeft ι (k + 1) := by rfl

/-- Underlying `ThompsonGroupVn ι` value of `ThompsonGroupVn.cGen`. -/
@[simp] theorem coe_cGen (k : ℕ) : (cGen ι k : ThompsonGroupVn ι) =
    treePerm (allRightTree ι (k + 1)) (cyclicPerm (allRightTree ι (k + 1)).numLeaves_pos)⁻¹ := by
  rw [cGen_def, allRightCyclicLeft_coe]

/-- Underlying `mkTreePair` representation of `cGen ι k ^ l`. -/
theorem cGen_pow_coe (k l : ℕ) : ((cGen ι k ^ l : thompsonTn ι) : ThompsonGroupVn ι) =
    mkTreePair (allRightTree ι (k + 1)) (allRightTree ι (k + 1))
      ((cyclicPerm (allRightTree ι (k + 1)).numLeaves_pos)⁻¹ ^ l) := by
  rw [Subgroup.coe_pow, coe_cGen, ← map_pow, treePerm_apply]

section NontrivialCGen
variable [Nontrivial ι]

/-- Exact order of `cGen ι k`: `(k + 1) * (Fintype.card ι - 1) + 1`. -/
@[simp] theorem orderOf_cGen (k : ℕ) :
    orderOf (cGen ι k) = (k + 1) * (Fintype.card ι - 1) + 1 := orderOf_allRightCyclicLeft ι (k + 1)

/-- Every proper power `0 < l < (k + 1) * (Fintype.card ι - 1) + 1` of the right-vine cyclic
shift on `allRightTree ι (k + 1)` defines a reduced tree pair. -/
theorem isReducedTreePair_allRightCyclicLeft_pow {k l : ℕ} (hl0 : 0 < l)
    (hl : l < (k + 1) * (Fintype.card ι - 1) + 1) :
    IsReducedTreePair (allRightTree ι (k + 1)) (allRightTree ι (k + 1))
      ((cyclicPerm (allRightTree ι (k + 1)).numLeaves_pos)⁻¹ ^ l) := by
  let T := allRightTree ι (k + 1); let N := T.numLeaves; let hN := T.numLeaves_pos
  have hN_val : N = (k + 1) * (Fintype.card ι - 1) + 1 := numLeaves_allRightTree ι (k + 1)
  rw [isReducedTreePair_iff]; rintro D₀ R₀ σ₀ i₀ ⟨hD, hR, hσ⟩
  obtain ⟨hlast, hσi, _⟩ := splitLeaf_allRightTree_reduced_aux ι hD.symm hR.symm hσ.symm
  have hd_last := splitLeaf_eq_allRightTree_last ι hD.symm
  have hi₀_N : i₀.val < N := by
    have hm := one_le_card_sub_one ι; have : (allRightTree ι (k + 1)).numLeaves = N := rfl; omega
  have hfix : ((cyclicPerm hN)⁻¹ ^ l) ⟨i₀.val, hi₀_N⟩ = ⟨i₀.val, hi₀_N⟩ := Fin.ext (by
    rw [hσi]; change (σ₀ i₀).val = i₀.val; rw [← hd_last] at hlast; omega)
  have hinv_fix : (cyclicPerm hN ^ l) ⟨i₀.val, hi₀_N⟩ = ⟨i₀.val, hi₀_N⟩ := by
    rw [inv_pow] at hfix; exact (Equiv.Perm.inv_eq_iff_eq.mp hfix).symm
  have hval := congrArg Fin.val hinv_fix; rw [cyclicPerm_pow_apply] at hval; dsimp only at hval
  by_cases hsum : i₀.val + l < N
  · rw [Nat.mod_eq_of_lt hsum] at hval; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega

/-- Upper bound `numCarets (cGen ι k ^ l) ≤ k + 1` for all `k, l : ℕ`. -/
theorem numCarets_cGen_pow_le (k l : ℕ) :
    numCarets ((cGen ι k ^ l : thompsonTn ι) : ThompsonGroupVn ι) ≤ k + 1 := by
  rw [cGen_pow_coe]
  exact (numCarets_le_of_mkTreePair rfl).trans_eq (numInternal_allRightTree ι (k + 1))

/-- Exact caret count `numCarets (cGen ι k ^ l) = k + 1` whenever
`0 < l % ((k + 1) * (Fintype.card ι - 1) + 1)`. -/
theorem numCarets_cGen_pow_eq {k l : ℕ} (hl : 0 < l % ((k + 1) * (Fintype.card ι - 1) + 1)) :
    numCarets ((cGen ι k ^ l : thompsonTn ι) : ThompsonGroupVn ι) = k + 1 := by
  rw [show cGen ι k ^ l = cGen ι k ^ (l % orderOf (cGen ι k)) from (pow_mod_orderOf _ _).symm,
    orderOf_cGen, cGen_pow_coe]
  exact (numCarets_eq_of_isReduced
    (isReducedTreePair_allRightCyclicLeft_pow ι hl (Nat.mod_lt l (Nat.succ_pos _))) rfl).trans
    (numInternal_allRightTree ι (k + 1))

/-- Proper power `0 < l < (k + 1) * (Fintype.card ι - 1) + 1` of `cGen ι k` is nontrivial. -/
theorem cGen_pow_ne_one {k l : ℕ} (hl0 : 0 < l)
    (hl : l < (k + 1) * (Fintype.card ι - 1) + 1) : cGen ι k ^ l ≠ 1 := by
  intro h; have hc := congrArg (fun g : thompsonTn ι ↦ numCarets (g : ThompsonGroupVn ι)) h
  rw [numCarets_cGen_pow_eq ι (by rw [Nat.mod_eq_of_lt hl]; exact hl0), Subgroup.coe_one,
    numCarets_one] at hc; omega

/-- Finite generating set `{x_0, ..., x_{n-1}}` of `thompsonFn ι`. -/
@[expose] def finiteGenSetFn : Set (thompsonFn ι) :=
  Set.range fun i : Fin (Fintype.card ι) ↦ xGen ι i.val

/-- Definitional expansion of `ThompsonGroupVn.finiteGenSetFn`. -/
theorem finiteGenSetFn_def :
    finiteGenSetFn ι = Set.range fun i : Fin (Fintype.card ι) ↦ xGen ι i.val := by rfl

/-- Infinite generating set `{x_i | i : ℕ}` of `thompsonFn ι`. -/
@[expose] def infGenSetFn : Set (thompsonFn ι) := Set.range (xGen ι)

/-- Definitional expansion of `ThompsonGroupVn.infGenSetFn`. -/
theorem infGenSetFn_def : infGenSetFn ι = Set.range (xGen ι) := by rfl

/-- Finite generating set `{x_0, ..., x_{n-1}, c_0}` of `thompsonTn ι`. -/
@[expose] def finiteGenSetTn : Set (thompsonTn ι) :=
  (Subgroup.inclusion (thompsonFn_le_thompsonTn ι) '' finiteGenSetFn ι) ∪ {cGen ι 0}

/-- Definitional expansion of `ThompsonGroupVn.finiteGenSetTn`. -/
theorem finiteGenSetTn_def : finiteGenSetTn ι =
    (Subgroup.inclusion (thompsonFn_le_thompsonTn ι) '' finiteGenSetFn ι) ∪ {cGen ι 0} := by rfl

/-- Infinite generating set `{x_i | i : ℕ} ∪ {c_k | k : ℕ}` of `thompsonTn ι`. -/
@[expose] def infGenSetTn : Set (thompsonTn ι) :=
  (Subgroup.inclusion (thompsonFn_le_thompsonTn ι) '' infGenSetFn ι) ∪ Set.range (cGen ι)

/-- Definitional expansion of `ThompsonGroupVn.infGenSetTn`. -/
theorem infGenSetTn_def : infGenSetTn ι =
    (Subgroup.inclusion (thompsonFn_le_thompsonTn ι) '' infGenSetFn ι) ∪ Set.range (cGen ι) := by
  rfl

/-- `ThompsonGroupVn.finiteGenSetFn ι` is finite. -/
theorem finite_finiteGenSetFn : (finiteGenSetFn ι).Finite := Set.finite_range _

/-- `ThompsonGroupVn.finiteGenSetTn ι` is finite. -/
theorem finite_finiteGenSetTn : (finiteGenSetTn ι).Finite :=
  ((finite_finiteGenSetFn ι).image _).union (Set.finite_singleton _)

/-- `finiteGenSetFn ι ⊆ infGenSetFn ι`. -/
theorem finiteGenSetFn_subset_infGenSetFn : finiteGenSetFn ι ⊆ infGenSetFn ι :=
  fun _ ⟨i, hi⟩ ↦ ⟨i.val, hi⟩

/-- `finiteGenSetTn ι ⊆ infGenSetTn ι`. -/
theorem finiteGenSetTn_subset_infGenSetTn : finiteGenSetTn ι ⊆ infGenSetTn ι := by
  rintro x (⟨y, hy, rfl⟩ | rfl)
  · exact Or.inl ⟨y, finiteGenSetFn_subset_infGenSetFn ι hy, rfl⟩
  · exact Or.inr ⟨0, rfl⟩
end NontrivialCGen
end CGenAndGenSets
end Generators

end ThompsonGroupVn
