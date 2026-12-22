module

public import PaperLib.GroupTheory.Thompson.ArityGenerators
public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric

import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Right-Shift Homomorphism, Positive Normal Forms, and Finite Generation of $F_n$

Right-shift endomorphism, positive normal form for right-vine reduction, finite generation of
$F_n$, and linear word-metric bounds on $F_n$ over a finite linearly ordered discrete alphabet `ι`
with `2 ≤ Fintype.card ι`:

1. **Right-shift homomorphism**: `ThompsonGroupVn.wrapRightEquiv`,
   `ThompsonGroupVn.shiftRightHomVn`, `ThompsonGroupVn.shiftRightHom`,
   `ThompsonGroupVn.shiftRightHom_xGen`.
2. **Positive normal form and finite generation of $F_n$**: `ThompsonGroupVn.toAllRight`,
   `ThompsonGroupVn.exists_posNormalForm_to_allRight`,
   `ThompsonGroupVn.closure_finiteGenSetFn_eq_top`,
   `ThompsonGroupVn.closure_infGenSetFn_eq_top`.
3. **Word-length bounds in $F_n$**: `ThompsonGroupVn.wordLength_finiteGenSetFn_prod_le`,
   `ThompsonGroupVn.wordLength_finiteGenSetFn_to_allRight_le`,
   `ThompsonGroupVn.wordLength_finiteGenSetFn_le_six_mul_numCarets`,
   `ThompsonGroupVn.numCarets_le_three_mul_wordLength_finiteGenSetFn`.

## References

* Xiaobing Sheng, *Quasi-isometric embeddings from the generalised Thompson's group $T_n$ to
  $T$*, arXiv:1803.00866 (2018) (source licensed under CC BY 4.0).
-/

public section

open Set Function
open PaperLib (ArityTree)
open PaperLib.ArityTree
open scoped Finset

namespace ThompsonGroupVn
section LocalTreeHelpers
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

variable [Nonempty ι]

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

variable [TopologicalSpace ι] [DiscreteTopology ι]

end LocalTreeHelpers
section LocalTreeHelpers2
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

private lemma one_le_card_sub_one (ι : Type*) [Fintype ι] [Nontrivial ι] :
    1 ≤ Fintype.card ι - 1 := by have := Fintype.one_lt_card (α := ι); omega

private lemma splitLeaf_cast_eq {ι : Type*} [LinearOrder ι] [Fintype ι] {s₁ s₂ : ArityTree ι}
    (h : s₁ = s₂) {i₁ : Fin s₁.numLeaves} {i₂ : Fin s₂.numLeaves} (hi : i₁.val = i₂.val) :
    s₁.splitLeaf i₁ = s₂.splitLeaf i₂ := by subst h; cases Fin.ext hi; rfl

end LocalTreeHelpers2

/-! ### 3. Right-shift homomorphism, positive normal form, and finite generation of $F_n$ -/

section ShiftRightAndNormalForm
section ShiftRightDefs
variable (ι : Type*) [LinearOrder ι] [Fintype ι] [Nonempty ι]

private def wrapRightSplitEquiv (t : ArityTree ι) :
    Fin t.wrapRight.numLeaves ≃ Fin (Fintype.card ι - 1) ⊕ Fin t.numLeaves :=
  (finCongr ((numLeaves_wrapRight t).trans (add_comm _ _))).trans finSumFinEquiv.symm

/-- Induced leaf bijection between `D.wrapRight` and `R.wrapRight`. -/
def wrapRightEquiv (D R : ArityTree ι) (σ : Fin D.numLeaves ≃ Fin R.numLeaves) :
    Fin D.wrapRight.numLeaves ≃ Fin R.wrapRight.numLeaves :=
  ((finCongr ((numLeaves_wrapRight D).trans (add_comm _ _))).trans finSumFinEquiv.symm).trans
    ((Equiv.sumCongr (Equiv.refl (Fin (Fintype.card ι - 1))) σ).trans
      ((finCongr ((numLeaves_wrapRight R).trans (add_comm _ _))).trans finSumFinEquiv.symm).symm)

/-- Definitional expansion of `ThompsonGroupVn.wrapRightEquiv`. -/
theorem wrapRightEquiv_def (D R : ArityTree ι) (σ : Fin D.numLeaves ≃ Fin R.numLeaves) :
    wrapRightEquiv ι D R σ =
      ((finCongr ((numLeaves_wrapRight D).trans (add_comm _ _))).trans finSumFinEquiv.symm).trans
        ((Equiv.sumCongr (Equiv.refl (Fin (Fintype.card ι - 1))) σ).trans
          ((finCongr ((numLeaves_wrapRight R).trans (add_comm _ _))).trans
            finSumFinEquiv.symm).symm) := by rfl

private lemma val_wrapRightEquiv_of_lt {D R : ArityTree ι}
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) {i : Fin D.wrapRight.numLeaves}
    (hi : i.val < Fintype.card ι - 1) : (wrapRightEquiv ι D R σ i : ℕ) = i.val := by
  have hs : wrapRightSplitEquiv ι D i = .inl ⟨i.val, hi⟩ := (wrapRightSplitEquiv ι D).symm.injective
    (Fin.ext <| by simp [wrapRightSplitEquiv, finSumFinEquiv_apply_left])
  change ((wrapRightSplitEquiv ι R).symm (Equiv.sumCongr (Equiv.refl _) σ
    (wrapRightSplitEquiv ι D i)) : ℕ) = i.val
  rw [hs]; simp [wrapRightSplitEquiv, finSumFinEquiv_apply_left]

private lemma val_wrapRightEquiv_of_ge {D R : ArityTree ι}
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) {i : Fin D.wrapRight.numLeaves}
    (hi : Fintype.card ι - 1 ≤ i.val) :
    (wrapRightEquiv ι D R σ i : ℕ) = Fintype.card ι - 1 + (σ ⟨i.val - (Fintype.card ι - 1), by
      have := D.numLeaves_pos; have := numLeaves_wrapRight D; omega⟩).val := by
  have hs : wrapRightSplitEquiv ι D i = .inr ⟨i.val - (Fintype.card ι - 1), by
      have := D.numLeaves_pos; have := numLeaves_wrapRight D; omega⟩ :=
    (wrapRightSplitEquiv ι D).symm.injective
      (Fin.ext <| by simp [wrapRightSplitEquiv, finSumFinEquiv_apply_right]; omega)
  change ((wrapRightSplitEquiv ι R).symm (Equiv.sumCongr (Equiv.refl _) σ
    (wrapRightSplitEquiv ι D i)) : ℕ) = _
  rw [hs]; simp [wrapRightSplitEquiv, finSumFinEquiv_apply_right]

variable [TopologicalSpace ι] [DiscreteTopology ι]

private def shiftRightFun (g : ThompsonGroupVn ι) (x : ℕ → ι) : ℕ → ι
  | 0 => x 0 | n + 1 => if x 0 = maxBranch ι then (g • fun k ↦ x (k + 1)) n else x (n + 1)

private lemma smul_wrapRight (D R : ArityTree ι) (σ : Fin D.numLeaves ≃ Fin R.numLeaves)
    (x : ℕ → ι) :
    mkTreePair D.wrapRight R.wrapRight (wrapRightEquiv ι D R σ) • x =
      shiftRightFun ι (mkTreePair D R σ) x := by
  rw [← D.wrapRight.prependWord_leafAddr_leafTail x]
  generalize D.wrapRight.leafIdx x = i; generalize D.wrapRight.leafTail x = w
  by_cases hlt : i.val < Fintype.card ι - 1
  · have hi := val_wrapRightEquiv_of_lt ι σ hlt
    obtain ⟨ha, hD⟩ := wrapRight_leafAddr_of_lt D hlt
    obtain ⟨_, hR⟩ := wrapRight_leafAddr_of_lt R (hi ▸ hlt)
    rw [mkTreePair_smul_prependWord, hD, show R.wrapRight.leafAddr (wrapRightEquiv ι D R σ i) =
      [(branchOrderEquiv ι).symm ⟨i.val, by have := Fintype.card_pos (α := ι); omega⟩] from by
      rw [hR]; congr 2; exact Fin.ext hi]
    funext n; cases n with | zero => rfl | succ n =>
      simp [shiftRightFun, PiNat.prependWord_apply_of_lt (by simp : 0 < [(_ : ι)].length), ha]
  · have hle := Nat.le_of_not_lt hlt; have hi := val_wrapRightEquiv_of_ge ι σ hle
    set j : Fin D.numLeaves := ⟨i.val - (Fintype.card ι - 1), by
      have := D.numLeaves_pos; have := numLeaves_wrapRight D; omega⟩
    have hR : R.wrapRight.leafAddr (wrapRightEquiv ι D R σ i) = maxBranch ι :: R.leafAddr (σ j) :=
      (wrapRight_leafAddr_of_ge R (by rw [hi]; omega)).trans (congrArg (maxBranch ι :: ·)
        (leafAddr_cast rfl (by dsimp [j]; rw [hi, Nat.add_sub_cancel_left])))
    rw [mkTreePair_smul_prependWord, wrapRight_leafAddr_of_ge D hle, hR]
    have h0 (t : List ι) : PiNat.prependWord (maxBranch ι :: t) w 0 = maxBranch ι :=
      PiNat.prependWord_apply_of_lt (by simp)
    have htl (t : List ι) : (fun k ↦ PiNat.prependWord (maxBranch ι :: t) w (k + 1)) =
        PiNat.prependWord t w := funext fun k ↦ by
      rw [show maxBranch ι :: t = [maxBranch ι] ++ t from rfl, PiNat.prependWord_append,
        show k + 1 = [maxBranch ι].length + k from Nat.add_comm k 1,
        PiNat.prependWord_apply_length_add]
    funext n; cases n with
    | zero => simp [shiftRightFun, h0]
    | succ n =>
      dsimp [shiftRightFun]; rw [h0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        congrFun (htl _) n, htl _, mkTreePair_smul_prependWord]

/-- Right-shift endomorphism of `ThompsonGroupVn ι`, conjugating into `maxBranch ι`. -/
noncomputable def shiftRightHomVn : ThompsonGroupVn ι →* ThompsonGroupVn ι where
  toFun g := let h := exists_mkTreePair g
    mkTreePair h.choose.wrapRight h.choose_spec.choose.wrapRight
      (wrapRightEquiv ι h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose)
  map_one' := Subtype.ext <| Homeomorph.ext fun x ↦ by
    rw [← smul_def, ← smul_def, smul_wrapRight,
      (exists_mkTreePair (1 : ThompsonGroupVn ι)).choose_spec.choose_spec.choose_spec]
    funext n; cases n <;> simp [shiftRightFun]
  map_mul' g₁ g₂ := Subtype.ext <| Homeomorph.ext fun x ↦ by
    rw [← smul_def, ← smul_def, mul_smul, smul_wrapRight, smul_wrapRight, smul_wrapRight,
      (exists_mkTreePair (g₁ * g₂)).choose_spec.choose_spec.choose_spec,
      (exists_mkTreePair g₁).choose_spec.choose_spec.choose_spec,
      (exists_mkTreePair g₂).choose_spec.choose_spec.choose_spec]
    funext n; cases n with
    | zero => rfl
    | succ n => by_cases hx : x 0 = maxBranch ι <;> simp [shiftRightFun, hx, mul_smul]

/-- Definitional expansion of `ThompsonGroupVn.shiftRightHomVn`. -/
theorem shiftRightHomVn_def (g : ThompsonGroupVn ι) :
    shiftRightHomVn ι g = mkTreePair (exists_mkTreePair g).choose.wrapRight
      (exists_mkTreePair g).choose_spec.choose.wrapRight (wrapRightEquiv ι
        (exists_mkTreePair g).choose (exists_mkTreePair g).choose_spec.choose
        (exists_mkTreePair g).choose_spec.choose_spec.choose) := by rfl

/-- Action of `shiftRightHomVn` on any tree pair `mkTreePair D R σ`. -/
@[simp] theorem shiftRightHomVn_mkTreePair (D R : ArityTree ι)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) :
    shiftRightHomVn ι (mkTreePair D R σ) =
      mkTreePair D.wrapRight R.wrapRight (wrapRightEquiv ι D R σ) :=
  Subtype.ext <| Homeomorph.ext fun x ↦ by
    rw [← smul_def, ← smul_def, shiftRightHomVn_def, smul_wrapRight, smul_wrapRight,
      (exists_mkTreePair (mkTreePair D R σ)).choose_spec.choose_spec.choose_spec]

/-- `shiftRightHomVn` preserves `thompsonFn ι`. -/
theorem shiftRightHomVn_mem_thompsonFn [Nontrivial ι] {g : ThompsonGroupVn ι}
    (hg : g ∈ thompsonFn ι) : shiftRightHomVn ι g ∈ thompsonFn ι := by
  obtain ⟨D, R, σ, hσ, rfl⟩ := mem_thompsonFn_iff.mp hg
  rw [shiftRightHomVn_mkTreePair, mkTreePair_mem_thompsonFn_iff, ThompsonGroupV.isOrderEquiv_iff]
  rw [ThompsonGroupV.isOrderEquiv_iff] at hσ; intro i
  by_cases hi : i.val < Fintype.card ι - 1
  · exact val_wrapRightEquiv_of_lt ι σ hi
  · rw [val_wrapRightEquiv_of_ge ι σ (Nat.le_of_not_lt hi), hσ]; dsimp; omega

/-- Right-shift monoid endomorphism of `thompsonFn ι`, shifting `xGen ι i ↦ xGen ι (i + m)`. -/
noncomputable def shiftRightHom [Nontrivial ι] : thompsonFn ι →* thompsonFn ι :=
  (shiftRightHomVn ι |>.comp (thompsonFn ι).subtype).codRestrict (thompsonFn ι)
    fun g ↦ shiftRightHomVn_mem_thompsonFn ι g.property

/-- Definitional expansion of `ThompsonGroupVn.shiftRightHom`. -/
theorem shiftRightHom_def [Nontrivial ι] (g : thompsonFn ι) :
    shiftRightHom ι g = ⟨shiftRightHomVn ι g, shiftRightHomVn_mem_thompsonFn ι g.property⟩ := by rfl

/-- Underlying `ThompsonGroupVn ι` value of `shiftRightHom ι g`. -/
@[simp] theorem coe_shiftRightHom [Nontrivial ι] (g : thompsonFn ι) :
    (shiftRightHom ι g : ThompsonGroupVn ι) = shiftRightHomVn ι g := by rfl

/-- `shiftRightHom` shifts canonical generators by `Fintype.card ι - 1`. -/
@[simp] theorem shiftRightHom_xGen [Nontrivial ι] (i : ℕ) :
    shiftRightHom ι (xGen ι i) = xGen ι (i + (Fintype.card ι - 1)) := by
  have hm := one_le_card_sub_one ι; let q := i / (Fintype.card ι - 1)
  have hdiv : (i + (Fintype.card ι - 1)) / (Fintype.card ι - 1) = q + 1 := Nat.add_div_right i hm
  apply Subtype.ext; rw [coe_shiftRightHom, coe_xGen, shiftRightHomVn_mkTreePair, coe_xGen]
  have hD : ((allRightTree ι (q + 1)).splitLeaf
      ⟨i, lt_numLeaves_allRightTree_div i⟩).wrapRight =
      (allRightTree ι ((i + (Fintype.card ι - 1)) / (Fintype.card ι - 1) + 1)).splitLeaf
        ⟨i + (Fintype.card ι - 1), lt_numLeaves_allRightTree_div _⟩ :=
    (wrapRight_splitLeaf _ _).trans (splitLeaf_cast_eq ((wrapRight_allRightTree (q + 1)).trans
      (congrArg (allRightTree ι) (by rw [hdiv]))) (add_comm _ _))
  have hR : (allRightTree ι (q + 2)).wrapRight =
      allRightTree ι ((i + (Fintype.card ι - 1)) / (Fintype.card ι - 1) + 2) := by
    rw [wrapRight_allRightTree, hdiv]
  exact mkTreePair_congr_mem_thompsonFn hD hR _ _ (by
    rw [← shiftRightHomVn_mkTreePair, ← coe_xGen, ← coe_shiftRightHom]
    exact (shiftRightHom ι (xGen ι i)).property)
end ShiftRightDefs

section NormalFormHelpers
variable {ι : Type*} [LinearOrder ι] [Fintype ι]

private lemma nodeLeafEquiv_const_leaf_symm (a : ι) :
    ((nodeLeafEquiv (fun _ : ι ↦ (.leaf : ArityTree ι))).symm
      ⟨a, ⟨0, by rw [numLeaves_leaf]; exact Nat.one_pos⟩⟩ : ℕ) = (branchOrderEquiv ι a).val := by
  simpa using coe_nodeLeafEquiv_symm_of_lt_leaf
    (c := fun _ : ι ↦ (.leaf : ArityTree ι)) (fun _ _ ↦ rfl) ⟨0, by simp⟩

private lemma graftLeaves_cast {t₁ t₂ : ArityTree ι} (ht : t₁ = t₂)
    (f₁ : Fin t₁.numLeaves → ArityTree ι) (f₂ : Fin t₂.numLeaves → ArityTree ι)
    (hf : ∀ p : Fin t₂.numLeaves, f₁ (p.cast (congrArg ArityTree.numLeaves ht.symm)) = f₂ p) :
    t₁.graftLeaves f₁ = t₂.graftLeaves f₂ := by subst ht; congr 1; funext p; exact hf p

private lemma graftLeaves_eq_of_leaf {t : ArityTree ι} (ht : t = .leaf)
    (f : Fin t.numLeaves → ArityTree ι) :
    t.graftLeaves f = f ⟨0, by rw [ht, numLeaves_leaf]; exact Nat.one_pos⟩ := by
  subst ht; exact graftLeaves_leaf f

private lemma corolla_graftLeaves_eq_node
    (h : Fin (corolla : ArityTree ι).numLeaves → ArityTree ι) :
    (corolla : ArityTree ι).graftLeaves h = .node fun y ↦ h ⟨(branchOrderEquiv ι y).val, by
      rw [numLeaves_corolla]; exact (branchOrderEquiv ι y).isLt⟩ := by
  rw [graftLeaves_cast corolla_def h _ (fun _ ↦ rfl), graftLeaves_node]; congr 1; funext y
  rw [graftLeaves_leaf]; exact congrArg h (Fin.ext (nodeLeafEquiv_const_leaf_symm y))
end NormalFormHelpers

section NormalFormProofs
variable (ι : Type*) [LinearOrder ι] [Fintype ι] [Nonempty ι]
  [TopologicalSpace ι] [DiscreteTopology ι] [Nontrivial ι]

/-- Canonical right-vine normal-form element in `thompsonFn ι` mapping `T` to
`allRightTree ι T.numInternal`. -/
def toAllRight (T : ArityTree ι) : thompsonFn ι :=
  ⟨mkTreePair T (allRightTree ι T.numInternal) (finCongr (numLeaves_eq_numLeaves_allRightTree T)),
    mkTreePair_mem_thompsonFn_iff.mpr (ThompsonGroupV.isOrderEquiv_iff.mpr fun _ ↦ rfl)⟩

/-- Definitional expansion of `ThompsonGroupVn.toAllRight`. -/
theorem toAllRight_def (T : ArityTree ι) : toAllRight ι T =
    ⟨mkTreePair T (allRightTree ι T.numInternal) (finCongr (numLeaves_eq_numLeaves_allRightTree T)),
      mkTreePair_mem_thompsonFn_iff.mpr (ThompsonGroupV.isOrderEquiv_iff.mpr fun _ ↦ rfl)⟩ := by
  rfl

private lemma posNormalForm_step {c d : ι → ArityTree ι} {a : ι}
    (ha_lt_max : a < maxBranch ι) (hd : c a = .node d) (ha_min : ∀ b : ι, b < a → c b = .leaf) :
    let r := (branchOrderEquiv ι a).val
    ∃ (T' : ArityTree ι) (hsz : (node c).numLeaves = T'.numLeaves),
      T'.numInternal = (node c).numInternal ∧ T'.rightSpineLen = (node c).rightSpineLen + 1 ∧
      (∀ b : ι, (branchOrderEquiv ι b).val < r → ∀ c', T' = .node c' → c' b = .leaf) ∧
      (xGen ι r : ThompsonGroupVn ι) = mkTreePair (node c) T' (finCongr hsz) := by
  let r := (branchOrderEquiv ι a).val; have hcpos := Fintype.card_pos (α := ι)
  have hr_lt : r < Fintype.card ι - 1 := by
    dsimp [r]; rw [← branchOrderEquiv_maxBranch]; exact branchOrderEquiv_lt_iff.mpr ha_lt_max
  let c_D : ι → ArityTree ι := fun b ↦ if b = a then corolla else .leaf
  let D_r := (allRightTree ι 1).splitLeaf ⟨r, by rw [numLeaves_allRightTree]; omega⟩
  let R_r := allRightTree ι 2
  let σ_r := finCongr (numLeaves_splitLeaf_allRightTree (ι := ι) 1 (i := r)
    (by rw [numLeaves_allRightTree]; omega))
  have hD_one : D_r = .node c_D := by
    have hc1 : (allRightTree ι 1 : ArityTree ι) = .node fun _ ↦ .leaf :=
      allRightTree_one_eq_corolla.trans corolla_def
    have hnc1 : (node fun _ : ι ↦ (.leaf : ArityTree ι)).numLeaves = Fintype.card ι := by
      rw [← hc1, numLeaves_allRightTree]; omega
    have hidx : (⟨r, by rw [hnc1]; exact (branchOrderEquiv ι a).isLt⟩ : Fin (node _).numLeaves) =
        (nodeLeafEquiv _).symm ⟨a, ⟨0, by rw [numLeaves_leaf]; omega⟩⟩ :=
      Fin.ext (nodeLeafEquiv_const_leaf_symm a).symm
    dsimp [D_r]
    rw [splitLeaf_cast_eq hc1 (i₂ := ⟨r, by rw [hnc1]; exact (branchOrderEquiv ι a).isLt⟩)
      rfl, splitLeaf_def, hidx, graftAtLeaf_node_symm]
    congr 1; funext b; by_cases hb : b = a
    · subst hb
      simp only [Function.update_self, c_D, ↓reduceIte, numLeaves_leaf, Fin.zero_eta, Fin.isValue]
      exact graftAtLeaf_leaf _ _
    · simp only [Function.update_of_ne hb, c_D, hb, ↓reduceIte]
  have hD_len : D_r.numLeaves = 2 * (Fintype.card ι - 1) + 1 := by
    dsimp [D_r]; rw [numLeaves_splitLeaf_allRightTree, numLeaves_allRightTree]
  let g : Fin D_r.numLeaves → ArityTree ι := fun p ↦
    if h1 : p.val < r then .leaf
    else if h2 : p.val < r + Fintype.card ι then d ((branchOrderEquiv ι).symm ⟨p.val - r, by omega⟩)
    else c ((branchOrderEquiv ι).symm ⟨p.val - (Fintype.card ι - 1), by
      have : p.val < 2 * (Fintype.card ι - 1) + 1 := hD_len ▸ p.isLt; omega⟩)
  have hg1 (p : Fin D_r.numLeaves) (hp : p.val < r) : g p = .leaf := by dsimp [g]; split_ifs; rfl
  have hg2 (p : Fin D_r.numLeaves) (y : ι) (hy : p.val = r + (branchOrderEquiv ι y).val) :
      g p = d y := by
    have := (branchOrderEquiv ι y).isLt; dsimp [g]; split_ifs <;> try omega
    congr 1; exact (branchOrderEquiv ι).symm_apply_eq.mpr (Fin.ext (by dsimp; omega))
  have hg3 (p : Fin D_r.numLeaves) (b : ι)
      (hb : p.val = (Fintype.card ι - 1) + (branchOrderEquiv ι b).val)
      (hrb : r < (branchOrderEquiv ι b).val) : g p = c b := by
    have := (branchOrderEquiv ι b).isLt; dsimp [g]; split_ifs <;> try omega
    congr 1; exact (branchOrderEquiv ι).symm_apply_eq.mpr (Fin.ext (by dsimp; omega))
  have hg_D : D_r.graftLeaves g = .node c := by
    rw [graftLeaves_cast hD_one g _ (fun _ ↦ rfl), graftLeaves_node]; congr 1; funext b
    rcases lt_trichotomy b a with hb | hba | hb
    · have hcb : c_D b = .leaf := ite_eq_right_iff.mpr fun h ↦ absurd h hb.ne
      have hidx := coe_nodeLeafEquiv_symm_of_lt_leaf (c := c_D) (a := b)
        (fun u hu ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (lt_trans hu hb).ne) ⟨0, by simp [hcb]⟩
      rw [graftLeaves_eq_of_leaf hcb]; exact (hg1 _ (by
        simp only [Fin.val_cast]; rw [hidx]; exact branchOrderEquiv_lt_iff.mpr hb)).trans
        (ha_min b hb).symm
    · subst hba; have hcb : c_D b = corolla := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      rw [graftLeaves_cast hcb _ _ (fun _ ↦ rfl), corolla_graftLeaves_eq_node, hd]
      congr 1; funext y
      have hidx := coe_nodeLeafEquiv_symm_of_lt_leaf (c := c_D) (a := b)
        (fun u hu ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hu.ne)
        ((Fin.cast (congrArg ArityTree.numLeaves hcb.symm))
          ⟨(branchOrderEquiv ι y).val,
            by rw [numLeaves_corolla]; exact (branchOrderEquiv ι y).isLt⟩)
      simp only [Fin.val_cast] at hidx; exact hg2 _ y (by rw [Fin.val_cast, hidx])
    · have hcb : c_D b = .leaf := ite_eq_right_iff.mpr fun h ↦ absurd h hb.ne'
      have hidx := coe_nodeLeafEquiv_symm_of_single_lt (c := c_D) (a := b) hb
        (fun u _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne) ⟨0, by simp [hcb]⟩
      have hca_num : (c_D a).numLeaves = Fintype.card ι := by dsimp [c_D]; simp
      have hlt_ab := branchOrderEquiv_lt_iff.mpr hb
      rw [hca_num] at hidx; dsimp only at hidx; rw [graftLeaves_eq_of_leaf hcb]
      exact hg3 _ b (by simp only [Fin.val_cast]; rw [hidx]; omega) hlt_ab
  let T' := R_r.graftLeaves (g ∘ σ_r.symm)
  let c_R : ι → ArityTree ι := fun b ↦ if b = maxBranch ι then corolla else .leaf
  have hR_node : R_r = .node c_R := by
    dsimp [R_r]; rw [allRightTree_succ, allRightTree_one_eq_corolla]
  have hT'_num : T'.numInternal = (node c).numInternal := by
    rw [← hg_D, numInternal_graftLeaves, numInternal_graftLeaves, Fintype.sum_equiv σ_r.symm
      (fun i ↦ ((g ∘ σ_r.symm) i).numInternal) (fun i ↦ (g i).numInternal) (fun _ ↦ rfl)]
    dsimp only [R_r, D_r]; rw [numInternal_splitLeaf, numInternal_allRightTree,
      numInternal_allRightTree]
  let fR : Fin (node c_R).numLeaves → ArityTree ι :=
    (g ∘ σ_r.symm) ∘ finCongr (congrArg ArityTree.numLeaves hR_node.symm)
  have hT'_eq : T' =
      .node fun b ↦ (c_R b).graftLeaves fun j ↦ fR ((nodeLeafEquiv c_R).symm ⟨b, j⟩) :=
    (graftLeaves_cast hR_node _ fR (fun _ ↦ rfl)).trans (graftLeaves_node _ _)
  have hfR_val (b : ι) (hb : ∀ u < b, c_R u = .leaf) (j : Fin (c_R b).numLeaves) :
      fR ((nodeLeafEquiv c_R).symm ⟨b, j⟩) = g ⟨(branchOrderEquiv ι b).val + j.val, by
        have hlt := ((nodeLeafEquiv c_R).symm ⟨b, j⟩).isLt
        rw [coe_nodeLeafEquiv_symm_of_lt_leaf hb, ← congrArg ArityTree.numLeaves hR_node] at hlt
        exact lt_of_lt_of_eq hlt (numLeaves_splitLeaf_allRightTree 1 _).symm⟩ := by
    dsimp only [fR, σ_r, Function.comp_apply]; congr 1
    exact Fin.ext (coe_nodeLeafEquiv_symm_of_lt_leaf hb j)
  have hmin' : ∀ b : ι, (branchOrderEquiv ι b).val < r → ∀ c', T' = .node c' → c' b = .leaf := by
    intro b hb c' hc'; rw [hT'_eq, node_injective.eq_iff] at hc'; subst hc'; dsimp only
    have hbm : b < maxBranch ι := branchOrderEquiv_lt_iff.mp
      (by rw [Fin.lt_def, branchOrderEquiv_maxBranch]; exact lt_trans hb hr_lt)
    rw [graftLeaves_eq_of_leaf (ite_eq_right_iff.mpr fun h ↦ absurd h hbm.ne),
      hfR_val b (fun u hu ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (lt_trans hu hbm).ne)]
    exact hg1 _ (by simpa using hb)
  have hcRm : c_R (maxBranch ι) = corolla := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hsz : (node c).numLeaves = T'.numLeaves := by
    rw [numLeaves_eq_numLeaves_allRightTree (node c), ← hT'_num,
      ← numLeaves_eq_numLeaves_allRightTree T']
  refine ⟨T', hsz, hT'_num, ?_, hmin', ?_⟩
  · have hce : (c_R (maxBranch ι)).graftLeaves (fun j ↦ fR ((nodeLeafEquiv c_R).symm
        ⟨maxBranch ι, j⟩)) = .node _ := (graftLeaves_cast hcRm _ (fun j ↦ fR
      ((nodeLeafEquiv c_R).symm ⟨maxBranch ι, j.cast (congrArg ArityTree.numLeaves hcRm.symm)⟩))
      (fun _ ↦ rfl)).trans (corolla_graftLeaves_eq_node _)
    have hemax : fR ((nodeLeafEquiv c_R).symm ⟨maxBranch ι,
        (Fin.cast (congrArg ArityTree.numLeaves hcRm.symm)) ⟨(branchOrderEquiv ι (maxBranch ι)).val,
          by rw [numLeaves_corolla]; exact (branchOrderEquiv ι _).isLt⟩⟩) = c (maxBranch ι) := by
      have hbm := branchOrderEquiv_maxBranch (ι := ι)
      rw [hfR_val _ (fun u hu ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hu.ne)]
      exact hg3 _ (maxBranch ι) (by simp [hbm]) (by rw [hbm]; exact hr_lt)
    rw [hT'_eq, rightSpineLen_node, hce, rightSpineLen_node, hemax, rightSpineLen_node]; omega
  · have hgr := (mkTreePair_congr hg_D rfl (graftLeavesEquiv D_r R_r σ_r g)).symm.trans
      (mkTreePair_graftLeaves D_r R_r σ_r g)
    have hxr := xGen_eq_mkTreePair_of_lt ι (i := r) (k := 1) (by omega)
    rw [hxr, ← hgr]
    exact mkTreePair_congr_mem_thompsonFn rfl rfl hsz _
      (by rw [hgr, ← hxr]; exact (xGen ι r).property)

private lemma exists_posNormalForm_to_allRight_above :
    ∀ (M : ℕ) (T : ArityTree ι) (r₀ : ℕ),
      T.numInternal + T.offRightSpineCarets = M → r₀ ≤ Fintype.card ι - 1 →
      (∀ c, T = .node c → ∀ a : ι, (branchOrderEquiv ι a).val < r₀ → c a = .leaf) →
      ∃ L : List ℕ, L.Pairwise (· ≤ ·) ∧ L.length = T.offRightSpineCarets ∧
        (∀ i ∈ L, r₀ ≤ i ∧ i < (T.numInternal - 1) * (Fintype.card ι - 1)) ∧
        ((L.reverse.map (xGen ι)).prod : ThompsonGroupVn ι) =
          (toAllRight ι T : ThompsonGroupVn ι) := by
  intro M; induction M using Nat.strong_induction_on with | ind M ih =>
  intro T r₀ hM hr₀ hmin
  by_cases hoff : T.offRightSpineCarets = 0
  · refine ⟨[], List.Pairwise.nil, by simp [hoff], by simp, ?_⟩
    simp only [toAllRight, List.reverse_nil, List.map_nil, List.prod_nil, Subgroup.coe_one]
    rw [mkTreePair_congr ((offRightSpineCarets_eq_zero_iff T).mp hoff) rfl _,
      ← mkTreePair_refl (allRightTree ι T.numInternal)]; congr 1
  · have hoff_pos : 0 < T.offRightSpineCarets := Nat.pos_of_ne_zero hoff
    cases T with
    | leaf => simp [offRightSpineCarets_def] at hoff_pos
    | node c =>
      let S := Finset.univ.filter fun a : ι ↦ a < maxBranch ι ∧ c a ≠ .leaf
      by_cases hS : S.Nonempty
      · let a := S.min' hS; have hm := Finset.mem_filter.mp (S.min'_mem hS)
        have ha_min : ∀ b : ι, b < a → c b = .leaf := fun b hb ↦ by_contra fun hbn ↦
          not_lt_of_ge (S.min'_le b (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, lt_trans hb hm.2.1, hbn⟩)) hb
        obtain ⟨d, hd⟩ : ∃ d, c a = .node d := by
          cases hca : c a with | leaf => exact absurd hca hm.2.2 | node d => exact ⟨d, rfl⟩
        let r := (branchOrderEquiv ι a).val
        have hr_lt : r < Fintype.card ι - 1 := by
          dsimp [r]; rw [← branchOrderEquiv_maxBranch]; exact branchOrderEquiv_lt_iff.mpr hm.2.1
        have hr_ge : r₀ ≤ r := by
          by_contra hlt; exact hm.2.2 (hmin c rfl a (Nat.lt_of_not_le hlt))
        obtain ⟨T', _, hT'_num, hT'_spine, hmin', hstep⟩ :=
          posNormalForm_step ι hm.2.1 hd ha_min
        have hT'_le := rightSpineLen_le_numInternal T'
        have hT'_off : T'.offRightSpineCarets = (node c).offRightSpineCarets - 1 := by
          rw [offRightSpineCarets_def, offRightSpineCarets_def, hT'_num, hT'_spine]; omega
        obtain ⟨L', hL'_pw, hL'_len, hL'_bd, hL'_prod⟩ :=
          ih (T'.numInternal + T'.offRightSpineCarets) (by omega) T' r rfl hr_lt.le
            (fun c₂ hc₂ b hb ↦ hmin' b hb c₂ hc₂)
        have hnum_ge2 : 2 ≤ (node c).numInternal := by
          rw [numInternal_node]; have := Finset.single_le_sum (f := fun i ↦ (c i).numInternal)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
          have : 1 ≤ (c a).numInternal := by rw [hd, numInternal_node]; omega
          omega
        refine ⟨r :: L', List.pairwise_cons.mpr ⟨fun i hi ↦ (hL'_bd i hi).1, hL'_pw⟩,
          by simp [hL'_len]; omega, fun i hi ↦ ?_, ?_⟩
        · rcases List.mem_cons.mp hi with rfl | hi
          · exact ⟨hr_ge, lt_of_lt_of_le hr_lt (Nat.le_mul_of_pos_left _ (by omega))⟩
          · exact ⟨le_trans hr_ge (hL'_bd i hi).1, by rw [← hT'_num]; exact (hL'_bd i hi).2⟩
        · rw [List.reverse_cons, List.map_append, List.map_singleton, List.prod_append,
            List.prod_singleton, Subgroup.coe_mul, hL'_prod]
          change (toAllRight ι T' : ThompsonGroupVn ι) * (xGen ι r : ThompsonGroupVn ι) = _
          dsimp [toAllRight]
          rw [hstep, mkTreePair_mul_same,
            mkTreePair_congr rfl (congrArg (allRightTree ι) hT'_num) _]; congr 1
      · have hca_leaf : ∀ a : ι, a < maxBranch ι → c a = .leaf := fun a ha ↦ by_contra fun hne ↦
          hS ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hne⟩⟩
        let t := c (maxBranch ι)
        have hT_wrap : node c = t.wrapRight := by
          rw [wrapRight_def]; congr 1; funext a; by_cases ha : a = maxBranch ι
          · subst ha; exact (ite_eq_left_iff.mpr fun h ↦ absurd rfl h).symm
          · exact (hca_leaf a (lt_of_le_of_ne (le_maxBranch a) ha)).trans
              (ite_eq_right_iff.mpr fun h ↦ absurd h ha).symm
        have ht_off : 0 < t.offRightSpineCarets := by
          rw [hT_wrap, offRightSpineCarets_wrapRight] at hoff_pos; exact hoff_pos
        have ht_num : 1 ≤ t.numInternal :=
          le_trans ht_off (by rw [offRightSpineCarets_def]; exact Nat.sub_le _ _)
        obtain ⟨L', hL'_pw, hL'_len, hL'_bd, hL'_prod⟩ :=
          ih (t.numInternal + t.offRightSpineCarets) (by
            rw [hT_wrap, numInternal_wrapRight, offRightSpineCarets_wrapRight] at hM; omega)
            t 0 rfl (Nat.zero_le _) (fun _ _ a ha ↦ absurd ha (Nat.not_lt_zero _))
        refine ⟨L'.map (· + (Fintype.card ι - 1)),
          hL'_pw.map _ (fun _ _ h ↦ Nat.add_le_add_right h _),
          by rw [List.length_map, hL'_len, hT_wrap, offRightSpineCarets_wrapRight], ?_, ?_⟩
        · intro i hi; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
          refine ⟨le_trans hr₀ (Nat.le_add_left _ _), ?_⟩
          have hj_lt := (hL'_bd j hj).2
          rw [hT_wrap, numInternal_wrapRight, Nat.add_sub_cancel,
            show t.numInternal = (t.numInternal - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]; omega
        · have hmap : (L'.map (· + (Fintype.card ι - 1))).reverse.map (xGen ι) =
              (L'.reverse.map (xGen ι)).map (shiftRightHom ι) := by
            rw [← List.map_reverse, List.map_map, List.map_map]
            exact List.map_congr_left fun j _ ↦ (shiftRightHom_xGen ι j).symm
          rw [hmap, ← MonoidHom.map_list_prod, coe_shiftRightHom, hL'_prod]
          have hRw : (allRightTree ι t.numInternal).wrapRight =
              allRightTree ι (node c).numInternal := by
            rw [wrapRight_allRightTree, hT_wrap, numInternal_wrapRight]
          change shiftRightHomVn ι (mkTreePair t _ _) = _
          rw [shiftRightHomVn_mkTreePair]
          exact mkTreePair_congr_mem_thompsonFn hT_wrap.symm hRw _ _ (by
            rw [← shiftRightHomVn_mkTreePair]
            exact shiftRightHomVn_mem_thompsonFn ι (toAllRight ι t).property)

/-- **Positive normal form for right-vine reduction**: every tree `T : ArityTree ι` admits a
nondecreasing list `L` of length `T.offRightSpineCarets` with entries
`< (T.numInternal - 1) * (Fintype.card ι - 1)` mapping `T` onto `allRightTree ι T.numInternal`. -/
theorem exists_posNormalForm_to_allRight (T : ArityTree ι) :
    ∃ L : List ℕ, L.Pairwise (· ≤ ·) ∧ L.length = T.offRightSpineCarets ∧
      (∀ i ∈ L, i < (T.numInternal - 1) * (Fintype.card ι - 1)) ∧
      (L.reverse.map (xGen ι)).prod =
        ⟨mkTreePair T (allRightTree ι T.numInternal)
            (finCongr (numLeaves_eq_numLeaves_allRightTree T)),
          mkTreePair_mem_thompsonFn_iff.mpr
            (ThompsonGroupV.isOrderEquiv_iff.mpr fun _ ↦ rfl)⟩ := by
  obtain ⟨L, hpw, hlen, hbd, hprod⟩ := exists_posNormalForm_to_allRight_above ι
    (T.numInternal + T.offRightSpineCarets) T 0 rfl (Nat.zero_le _)
    (fun _ _ a ha ↦ absurd ha (Nat.not_lt_zero _))
  exact ⟨L, hpw, hlen, fun i hi ↦ (hbd i hi).2, Subtype.ext hprod⟩

omit [LinearOrder ι] [TopologicalSpace ι] [DiscreteTopology ι] in
private lemma numInternal_eq_of_numLeaves_eq {D R : ArityTree ι}
    (h : D.numLeaves = R.numLeaves) : D.numInternal = R.numInternal := by
  rw [numLeaves_eq_numInternal_mul, numLeaves_eq_numInternal_mul] at h
  exact Nat.eq_of_mul_eq_mul_right (one_le_card_sub_one ι) (by omega)

private def midPermOfTreePair (D R : ArityTree ι) (σ : Fin D.numLeaves ≃ Fin R.numLeaves) :
    Equiv.Perm (Fin (allRightTree ι D.numInternal).numLeaves) :=
  let hk := numInternal_eq_of_numLeaves_eq ι (by simpa using Fintype.card_eq.mpr ⟨σ⟩)
  (finCongr (numLeaves_eq_numLeaves_allRightTree D)).symm.trans (σ.trans ((finCongr
    (numLeaves_eq_numLeaves_allRightTree R)).trans
      (finCongr (congrArg (fun n ↦ (allRightTree ι n).numLeaves) hk.symm))))

private lemma mkTreePair_eq_allRight_conjugate (D R : ArityTree ι)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) :
    mkTreePair D R σ = (toAllRight ι R : ThompsonGroupVn ι)⁻¹ *
      treePerm (allRightTree ι D.numInternal) (midPermOfTreePair ι D R σ) *
      (toAllRight ι D : ThompsonGroupVn ι) := by
  let hk := numInternal_eq_of_numLeaves_eq ι (by simpa using Fintype.card_eq.mpr ⟨σ⟩)
  have hq : (toAllRight ι R : ThompsonGroupVn ι)⁻¹ = mkTreePair (allRightTree ι D.numInternal) R
      ((finCongr (congrArg (fun n ↦ (allRightTree ι n).numLeaves) hk)).trans
        (finCongr (numLeaves_eq_numLeaves_allRightTree R)).symm) := by
    dsimp [toAllRight]
    rw [mkTreePair_inv, mkTreePair_congr (congrArg (allRightTree ι) hk.symm) rfl _]; congr 1
  rw [treePerm_apply, mul_assoc, show mkTreePair (allRightTree ι D.numInternal)
      (allRightTree ι D.numInternal) (midPermOfTreePair ι D R σ) *
      (toAllRight ι D : ThompsonGroupVn ι) = mkTreePair D (allRightTree ι D.numInternal)
      ((finCongr (numLeaves_eq_numLeaves_allRightTree D)).trans (midPermOfTreePair ι D R σ)) from
    by dsimp [toAllRight]; exact mkTreePair_mul_same _ _ _ _ _, hq, mkTreePair_mul_same]; congr 1

private lemma eq_inv_toAllRight_mul_of_mem_thompsonFn (g : thompsonFn ι) :
    ∃ D R : ArityTree ι, D.numInternal = numCarets (g : ThompsonGroupVn ι) ∧
      R.numInternal = numCarets (g : ThompsonGroupVn ι) ∧
      g = (toAllRight ι R)⁻¹ * toAllRight ι D := by
  obtain ⟨D, R, σ, hred, hg⟩ := exists_reducedTreePair (g : ThompsonGroupVn ι)
  have hc := numCarets_eq_of_isReduced hred hg
  have hDR := numInternal_eq_of_numLeaves_eq ι (by simpa using Fintype.card_eq.mpr ⟨σ⟩)
  have hconj := mkTreePair_eq_allRight_conjugate ι D R σ
  have hmid : treePerm (allRightTree ι D.numInternal) (midPermOfTreePair ι D R σ) ∈
      thompsonFn ι := by
    rw [show treePerm (allRightTree ι D.numInternal) (midPermOfTreePair ι D R σ) =
      (toAllRight ι R : ThompsonGroupVn ι) * (g : ThompsonGroupVn ι) *
        (toAllRight ι D : ThompsonGroupVn ι)⁻¹ by rw [← hg, hconj]; group]
    exact (thompsonFn ι).mul_mem ((thompsonFn ι).mul_mem (toAllRight ι R).property g.property)
      ((thompsonFn ι).inv_mem (toAllRight ι D).property)
  rw [treePerm_mem_thompsonFn_iff] at hmid
  refine ⟨D, R, hc.symm, hDR.symm.trans hc.symm, Subtype.ext ?_⟩
  rw [Subgroup.coe_mul, Subgroup.coe_inv, ← hg, hconj, hmid, map_one, mul_one]

private lemma xGen_eq_conj_of_pos {a : ℕ} (ha : 1 ≤ a) :
    let γ := (a - 1) / (Fintype.card ι - 1); let δ := 1 + (a - 1) % (Fintype.card ι - 1)
    δ < Fintype.card ι ∧ xGen ι δ ∈ finiteGenSetFn ι ∧
      xGen ι a = xGen ι 0 ^ γ * xGen ι δ * (xGen ι 0 ^ γ)⁻¹ := by
  have hm := one_le_card_sub_one ι
  let γ := (a - 1) / (Fintype.card ι - 1); let δ := 1 + (a - 1) % (Fintype.card ι - 1)
  have hδ : δ < Fintype.card ι := by have := Nat.mod_lt (a - 1) hm; dsimp [δ]; omega
  refine ⟨hδ, ⟨⟨δ, hδ⟩, rfl⟩, ?_⟩
  conv_lhs => rw [show a = δ + γ * (Fintype.card ι - 1) by
    have := Nat.div_add_mod (a - 1) (Fintype.card ι - 1); rw [mul_comm] at this
    dsimp [δ, γ] at *; omega, ← xGen_pow_nat_conj ι (Nat.le_add_right 1 _) γ]

/-- Finite generation of `thompsonFn ι`: `finiteGenSetFn ι = {x_0, ..., x_{n-1}}` generates
`thompsonFn ι`. -/
theorem closure_finiteGenSetFn_eq_top : Subgroup.closure (finiteGenSetFn ι) = ⊤ := by
  rw [eq_top_iff]; intro g _
  obtain ⟨D, R, _, _, hgp⟩ := eq_inv_toAllRight_mul_of_mem_thompsonFn ι g
  have h0 : xGen ι 0 ∈ Subgroup.closure (finiteGenSetFn ι) :=
    Subgroup.subset_closure ⟨⟨0, Fintype.card_pos⟩, rfl⟩
  have hx : ∀ i : ℕ, xGen ι i ∈ Subgroup.closure (finiteGenSetFn ι) := fun i ↦ by
    rcases eq_or_ne i 0 with rfl | hi0
    · exact h0
    · obtain ⟨_, hδ, heq⟩ := xGen_eq_conj_of_pos ι (Nat.pos_of_ne_zero hi0); rw [heq]
      exact (Subgroup.closure _).mul_mem ((Subgroup.closure _).mul_mem
        ((Subgroup.closure _).pow_mem h0 _) (Subgroup.subset_closure hδ))
        ((Subgroup.closure _).inv_mem ((Subgroup.closure _).pow_mem h0 _))
  have hmem (T : ArityTree ι) : toAllRight ι T ∈ Subgroup.closure (finiteGenSetFn ι) := by
    obtain ⟨L, _, _, _, hL⟩ := exists_posNormalForm_to_allRight ι T
    change (L.reverse.map (xGen ι)).prod = toAllRight ι T at hL
    rw [← hL]; exact (Subgroup.closure _).list_prod_mem fun x hxm ↦ by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hxm; exact hx i
  rw [hgp]; exact (Subgroup.closure _).mul_mem ((Subgroup.closure _).inv_mem (hmem R)) (hmem D)

/-- The infinite set `infGenSetFn ι = {x_i | i : ℕ}` generates `thompsonFn ι`. -/
theorem closure_infGenSetFn_eq_top : Subgroup.closure (infGenSetFn ι) = ⊤ :=
  top_le_iff.mp ((closure_finiteGenSetFn_eq_top ι).symm.trans_le
    (Subgroup.closure_mono (finiteGenSetFn_subset_infGenSetFn ι)))

private lemma wordLength_pow_le_of_mem {G : Type*} [Group G] {S : Set G} {x : G} (hx : x ∈ S)
    (k : ℕ) : Group.wordLength S (x ^ k) ≤ k := by
  induction k with
  | zero => simp [Group.wordLength_one]
  | succ k ih =>
    rw [pow_succ]; exact (Group.wordLength_mul_le_of_mem_closure
      ((Subgroup.closure S).pow_mem (Subgroup.subset_closure hx) k)
      (Subgroup.subset_closure hx)).trans (Nat.add_le_add ih (Group.wordLength_le_one_of_mem hx))

private lemma wordLength_mul_inv_le {G : Type*} [Group G] {S : Set G}
    (hS : Subgroup.closure S = ⊤) (a b c : G) :
    Group.wordLength S (a * b * c⁻¹) ≤
      Group.wordLength S a + Group.wordLength S b + Group.wordLength S c := by
  have h1 := Group.wordLength_mul_le hS (a * b) c⁻¹
  have h2 := Group.wordLength_mul_le hS a b; rw [Group.wordLength_inv] at h1; omega

private lemma exists_conj_prod_of_pairwise_pos (a : ℕ) (t : List ℕ) (ha : 1 ≤ a)
    (hpw : (a :: t).Pairwise (· ≤ ·)) :
    let m := Fintype.card ι - 1; let γ := fun i : ℕ ↦ (i - 1) / m
    let last := (a :: t).getLast (List.cons_ne_nil a t)
    ∃ u : thompsonFn ι,
      Group.wordLength (finiteGenSetFn ι) u ≤ (a :: t).length + (γ last - γ a) ∧
      ((a :: t).reverse.map (xGen ι)).prod = xGen ι 0 ^ γ last * u * (xGen ι 0 ^ γ a)⁻¹ := by
  have h0 : xGen ι 0 ∈ finiteGenSetFn ι := ⟨⟨0, Fintype.card_pos⟩, rfl⟩
  have htop := closure_finiteGenSetFn_eq_top ι
  induction t generalizing a with
  | nil =>
    obtain ⟨_, hδ, heq⟩ := xGen_eq_conj_of_pos ι ha
    exact ⟨xGen ι (1 + (a - 1) % (Fintype.card ι - 1)),
      (Group.wordLength_le_one_of_mem hδ).trans (by simp), by simpa using heq⟩
  | cons b t ih =>
    have hab : a ≤ b := (List.pairwise_cons.mp hpw).1 b List.mem_cons_self
    obtain ⟨u', hu', hu'_eq⟩ := ih b (le_trans ha hab) (List.pairwise_cons.mp hpw).2
    let γa := (a - 1) / (Fintype.card ι - 1); let γb := (b - 1) / (Fintype.card ι - 1)
    let δa := 1 + (a - 1) % (Fintype.card ι - 1)
    let last := (b :: t).getLast (List.cons_ne_nil b t)
    let γlast := (last - 1) / (Fintype.card ι - 1)
    obtain ⟨_, hδ, hxa⟩ := xGen_eq_conj_of_pos ι ha
    have hγab : γa ≤ γb := Nat.div_le_div_right (Nat.sub_le_sub_right hab 1)
    have hpi : (xGen ι 0 ^ γb)⁻¹ * xGen ι 0 ^ γa = (xGen ι 0 ^ (γb - γa))⁻¹ := by
      rw [show xGen ι 0 ^ γb = xGen ι 0 ^ γa * xGen ι 0 ^ (γb - γa) by
        rw [← pow_add, Nat.add_sub_of_le hγab], mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    let u := u' * (xGen ι 0 ^ (γb - γa))⁻¹ * xGen ι δa
    have h1 := Group.wordLength_mul_le htop (u' * (xGen ι 0 ^ (γb - γa))⁻¹) (xGen ι δa)
    have h2 := Group.wordLength_mul_le htop u' (xGen ι 0 ^ (γb - γa))⁻¹
    rw [Group.wordLength_inv] at h2
    have h3 := wordLength_pow_le_of_mem h0 (γb - γa); have h4 := Group.wordLength_le_one_of_mem hδ
    have hb_last : b ≤ last := (List.mem_cons.mp (List.getLast_mem (List.cons_ne_nil b t))).elim
      (fun h ↦ h.symm.le) fun hm ↦ (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 _ hm
    have hγbl : γb ≤ γlast := Nat.div_le_div_right (Nat.sub_le_sub_right hb_last 1)
    have hu_len : Group.wordLength (finiteGenSetFn ι) u ≤
        (a :: b :: t).length + (γlast - γa) := by
      change Group.wordLength _ u' ≤ (b :: t).length + (γlast - γb) at hu'
      dsimp only [δa] at h1; simp only [List.length_cons] at hu' ⊢
      change Group.wordLength _ u ≤ _ at h1; omega
    refine ⟨u, hu_len, ?_⟩
    · rw [show (a :: b :: t).getLast (List.cons_ne_nil a (b :: t)) = last from rfl,
        List.reverse_cons, List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, hu'_eq, hxa]
      calc xGen ι 0 ^ γlast * u' * (xGen ι 0 ^ γb)⁻¹ *
            (xGen ι 0 ^ γa * xGen ι δa * (xGen ι 0 ^ γa)⁻¹)
          = xGen ι 0 ^ γlast * (u' * ((xGen ι 0 ^ γb)⁻¹ * xGen ι 0 ^ γa) * xGen ι δa) *
              (xGen ι 0 ^ γa)⁻¹ := by group
        _ = xGen ι 0 ^ γlast * u * (xGen ι 0 ^ γa)⁻¹ := by rw [hpi]

/-- Uniform word-length upper bound for any monotone positive word. -/
theorem wordLength_finiteGenSetFn_prod_le (L : List ℕ) (hL : L.Pairwise (· ≤ ·)) :
    Group.wordLength (finiteGenSetFn ι) (L.reverse.map (xGen ι)).prod ≤
      L.length + 2 * (match L.getLast? with
        | none => 0 | some i => (i - 1) / (Fintype.card ι - 1)) := by
  have h0 : xGen ι 0 ∈ finiteGenSetFn ι := ⟨⟨0, Fintype.card_pos⟩, rfl⟩
  have htop := closure_finiteGenSetFn_eq_top ι
  induction L with
  | nil => simp [Group.wordLength_one]
  | cons a t ih =>
    by_cases ha : a = 0
    · subst ha; simp only [List.reverse_cons, List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton]
      cases t with
      | nil => simpa using Group.wordLength_le_one_of_mem h0
      | cons b t' =>
        have hmul := (Group.wordLength_mul_le htop _ _).trans (Nat.add_le_add
          (ih (List.pairwise_cons.mp hL).2) (Group.wordLength_le_one_of_mem h0))
        simp only [List.length_cons, List.getLast?_cons_cons] at hmul ⊢; omega
    · obtain ⟨u, hu_len, hu_eq⟩ :=
        exists_conj_prod_of_pairwise_pos ι a t (Nat.pos_of_ne_zero ha) hL
      let γlast := ((a :: t).getLast (List.cons_ne_nil a t) - 1) / (Fintype.card ι - 1)
      let γa := (a - 1) / (Fintype.card ι - 1)
      have hw := wordLength_mul_inv_le htop (xGen ι 0 ^ γlast) u (xGen ι 0 ^ γa)
      have hp1 := wordLength_pow_le_of_mem h0 γlast; have hp2 := wordLength_pow_le_of_mem h0 γa
      rw [hu_eq, List.getLast?_eq_some_getLast (List.cons_ne_nil a t)]
      have ha_last : a ≤ (a :: t).getLast (List.cons_ne_nil a t) :=
        (List.mem_cons.mp (List.getLast_mem (List.cons_ne_nil a t))).elim
          (fun h ↦ h.symm.le) fun hm ↦ (List.pairwise_cons.mp hL).1 _ hm
      have hγ : γa ≤ γlast := Nat.div_le_div_right (Nat.sub_le_sub_right ha_last 1)
      dsimp only at hu_eq hu_len ⊢; dsimp only [γlast, γa] at hw hp1 hp2 hγ; omega

private lemma wordLength_posNormalForm_le {L : List ℕ} {k : ℕ} (hpw : L.Pairwise (· ≤ ·))
    (hlen : L.length ≤ k) (hbd : ∀ i ∈ L, i < (k - 1) * (Fintype.card ι - 1)) :
    Group.wordLength (finiteGenSetFn ι) (L.reverse.map (xGen ι)).prod ≤ 3 * k ∧
      (L.length ≤ k - 1 → L ≠ [] →
        Group.wordLength (finiteGenSetFn ι) (L.reverse.map (xGen ι)).prod ≤ 3 * k - 5) := by
  have hm := one_le_card_sub_one ι; have hw := wordLength_finiteGenSetFn_prod_le ι L hpw
  by_cases hL : L = []
  · subst hL; simp [Group.wordLength_one]
  · have hz_lt : L.getLast hL < (k - 1) * (Fintype.card ι - 1) := hbd _ (List.getLast_mem hL)
    have hk2 : 2 ≤ k := by
      by_contra hlt; rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> simp at hz_lt
    have hz_div : (L.getLast hL - 1) / (Fintype.card ι - 1) ≤ k - 2 := by
      by_cases hz0 : L.getLast hL = 0
      · rw [hz0]; simp
      · have := (Nat.div_lt_iff_lt_mul hm).mpr (by omega : L.getLast hL - 1 < (k - 1) * _); omega
    rw [List.getLast?_eq_some_getLast hL] at hw
    change Group.wordLength _ _ ≤ L.length + 2 * ((L.getLast hL - 1) / (Fintype.card ι - 1)) at hw
    exact ⟨by omega, fun _ _ ↦ by omega⟩

/-- Word-length bound for reducing `T` to `allRightTree ι T.numInternal`. -/
theorem wordLength_finiteGenSetFn_to_allRight_le (T : ArityTree ι) :
    Group.wordLength (finiteGenSetFn ι)
        ⟨mkTreePair T (allRightTree ι T.numInternal)
            (finCongr (numLeaves_eq_numLeaves_allRightTree T)),
          mkTreePair_mem_thompsonFn_iff.mpr (ThompsonGroupV.isOrderEquiv_iff.mpr fun _ ↦ rfl)⟩ ≤
      3 * T.numInternal ∧
    (0 < T.offRightSpineCarets →
      Group.wordLength (finiteGenSetFn ι)
          ⟨mkTreePair T (allRightTree ι T.numInternal)
              (finCongr (numLeaves_eq_numLeaves_allRightTree T)),
            mkTreePair_mem_thompsonFn_iff.mpr
              (ThompsonGroupV.isOrderEquiv_iff.mpr fun _ ↦ rfl)⟩ ≤
        3 * T.numInternal - 5) := by
  obtain ⟨L, hpw, hlen, hbd, hprod⟩ := exists_posNormalForm_to_allRight ι T
  have hL := wordLength_posNormalForm_le ι hpw (by rw [hlen, offRightSpineCarets_def]; omega) hbd
  rw [hprod] at hL; refine ⟨hL.1, fun hoff ↦ ?_⟩
  have hs : 1 ≤ T.rightSpineLen := by
    cases T with
    | leaf => rw [offRightSpineCarets_def, numInternal_leaf, rightSpineLen_leaf] at hoff; omega
    | node c => rw [rightSpineLen_node]; omega
  exact hL.2 (by rw [hlen, offRightSpineCarets_def]; omega) (List.ne_nil_of_length_pos (by omega))

/-- Linear word-length upper bound in `thompsonFn ι`:
`wordLength (finiteGenSetFn ι) g ≤ 6 * numCarets g`. -/
theorem wordLength_finiteGenSetFn_le_six_mul_numCarets (g : thompsonFn ι) :
    Group.wordLength (finiteGenSetFn ι) g ≤ 6 * numCarets (g : ThompsonGroupVn ι) := by
  obtain ⟨D, R, _, _, hgp⟩ := eq_inv_toAllRight_mul_of_mem_thompsonFn ι g
  have hp : Group.wordLength (finiteGenSetFn ι) (toAllRight ι D) ≤ 3 * D.numInternal :=
    (wordLength_finiteGenSetFn_to_allRight_le ι D).1
  have hq : Group.wordLength (finiteGenSetFn ι) (toAllRight ι R) ≤ 3 * R.numInternal :=
    (wordLength_finiteGenSetFn_to_allRight_le ι R).1
  have hm := Group.wordLength_mul_le (closure_finiteGenSetFn_eq_top ι)
    (toAllRight ι R)⁻¹ (toAllRight ι D)
  rw [Group.wordLength_inv, ← hgp] at hm; omega

private lemma numCarets_word_le {G : Type*} [Group G] (f : G →* ThompsonGroupVn ι)
    {S : Set G} (hS : Subgroup.closure S = ⊤) (hb : ∀ s ∈ S, numCarets (f s) ≤ 3) (g : G) :
    numCarets (f g) ≤ 3 * Group.wordLength S g := by
  obtain ⟨w, hw, hlen⟩ := Monoid.mem_pow_iff_exists_isWordOver.mp
    (Group.mem_symmUnit_pow_wordLength hS g)
  rw [Monoid.isWordOver_iff] at hw
  have hprod : ∀ l : List G, (∀ s ∈ l, numCarets (f s) ≤ 3) →
      numCarets (f l.prod) ≤ 3 * l.length := fun l hl ↦ by
    induction l with
    | nil => simp [numCarets_one]
    | cons s l ih =>
      rw [List.prod_cons, map_mul, List.length_cons]
      have := numCarets_mul_le (f s) (f l.prod); have := hl s List.mem_cons_self
      have := ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx); omega
  rw [← hlen, ← hw.2]; refine hprod w fun s hs ↦ ?_
  rcases Group.mem_symmUnit_iff.mp (hw.1 s hs) with hsS | hsS | rfl
  · exact hb s hsS
  · rw [show f s = (f s⁻¹)⁻¹ by rw [map_inv, inv_inv], numCarets_inv]; exact hb s⁻¹ hsS
  · simp [numCarets_one]

omit [LinearOrder ι] [Nonempty ι] [TopologicalSpace ι] [DiscreteTopology ι] in
private lemma fin_div_card_sub_one_le (i : Fin (Fintype.card ι)) :
    i.val / (Fintype.card ι - 1) ≤ 1 := by
  have hm := one_le_card_sub_one ι
  by_cases hlt : i.val < Fintype.card ι - 1
  · rw [Nat.div_eq_of_lt hlt]; exact Nat.zero_le _
  · rw [show i.val = Fintype.card ι - 1 by have := i.isLt; omega, Nat.div_self hm]

/-- Linear caret-count upper bound in `thompsonFn ι`:
`numCarets g ≤ 3 * wordLength (finiteGenSetFn ι) g`. -/
theorem numCarets_le_three_mul_wordLength_finiteGenSetFn (g : thompsonFn ι) :
    numCarets (g : ThompsonGroupVn ι) ≤ 3 * Group.wordLength (finiteGenSetFn ι) g := by
  refine numCarets_word_le ι (thompsonFn ι).subtype (closure_finiteGenSetFn_eq_top ι) ?_ g
  rintro _ ⟨i, rfl⟩; have := fin_div_card_sub_one_le ι i
  rw [Subgroup.coe_subtype, numCarets_xGen]; omega
end NormalFormProofs
end ShiftRightAndNormalForm

end ThompsonGroupVn
