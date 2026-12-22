module

public import PaperLib.GroupTheory.Thompson.ArityNormalForm

import Mathlib.Tactic.FinCases

/-!
# Cyclic Pumping Relations, `pcq` Factorization, and Word Metrics in $T_n$

Right-vine cyclic pumping relations, `pcq` normal-form decompositions, finite generation of $T_n$,
linear word-metric bounds in $T_n$, and undistorted / quasi-isometric embeddings of $F_n$ and
right-vine caret-replacement subgroups into $T_m$ over a finite linearly ordered discrete alphabet
`ι` with `2 ≤ Fintype.card ι`:

1. **Cyclic pumping and `pcq` factorization**: `ThompsonGroupVn.xGen_mul_cGen_pow`,
   `ThompsonGroupVn.cGen_pow_inv_eq`, `ThompsonGroupVn.exists_pcq_factorization`,
   `ThompsonGroupVn.closure_finiteGenSetTn_eq_top`, `ThompsonGroupVn.closure_infGenSetTn_eq_top`.
2. **Word-length estimates in $T_n$**: `ThompsonGroupVn.wordLength_finiteGenSetTn_cGen_pow_lt`,
   `ThompsonGroupVn.numCarets_le_three_mul_wordLength_finiteGenSetTn`,
   `ThompsonGroupVn.wordLength_finiteGenSetTn_le_nine_mul_numCarets_add`,
   `ThompsonGroupVn.wordLength_finiteGenSetTn_le_paper`.
3. **Undistorted and quasi-isometric embeddings**:
   `ThompsonGroupVn.wordLength_finiteGenSetTn_le_finiteGenSetFn`,
   `ThompsonGroupVn.wordLength_finiteGenSetFn_le_eighteen_mul_finiteGenSetTn`,
   `ThompsonGroupVn.isQuasiIsometricEmbedding_inclusion_thompsonFn_thompsonTn`,
   `ThompsonGroupVn.isQuasiIsometricEmbedding_caretEmbed_thompsonTn_allRightTree`.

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
section LocalWordMetricHelpers
section ImplicitHelpers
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

private lemma branchOrderEquiv_maxBranch [Nonempty ι] :
    (branchOrderEquiv ι (maxBranch ι) : ℕ) = Fintype.card ι - 1 := by
  rw [← card_filter_lt_eq, show Finset.univ.filter (· < maxBranch ι) =
    Finset.univ.erase (maxBranch ι) by ext x; simp [lt_iff_le_and_ne, le_maxBranch],
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

variable [Nonempty ι] [TopologicalSpace ι] [DiscreteTopology ι]

end ImplicitHelpers
section ImplicitHelpers2
private lemma mkTreePair_congr {ι : Type*} [LinearOrder ι] [Fintype ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] {D₁ D₂ R₁ R₂ : ArityTree ι} (hD : D₁ = D₂)
    (hR : R₁ = R₂) (σ₁ : Fin D₁.numLeaves ≃ Fin R₁.numLeaves) :
    mkTreePair D₁ R₁ σ₁ = mkTreePair D₂ R₂ ((finCongr (congrArg ArityTree.numLeaves hD.symm)).trans
      (σ₁.trans (finCongr (congrArg ArityTree.numLeaves hR)))) := by subst hD; subst hR; rfl

private lemma one_le_card_sub_one (ι : Type*) [Fintype ι] [Nontrivial ι] :
    1 ≤ Fintype.card ι - 1 := by have := Fintype.one_lt_card (α := ι); omega

private lemma splitLeaf_cast_eq {ι : Type*} [LinearOrder ι] [Fintype ι] {s₁ s₂ : ArityTree ι}
    (h : s₁ = s₂) {i₁ : Fin s₁.numLeaves} {i₂ : Fin s₂.numLeaves} (hi : i₁.val = i₂.val) :
    s₁.splitLeaf i₁ = s₂.splitLeaf i₂ := by subst h; cases Fin.ext hi; rfl

end ImplicitHelpers2
section ExplicitHelpers
variable (ι : Type*) [LinearOrder ι] [Fintype ι] [Nonempty ι]
  [TopologicalSpace ι] [DiscreteTopology ι] [Nontrivial ι]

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
    rw [toAllRight_def]
    rw [mkTreePair_inv, mkTreePair_congr (congrArg (allRightTree ι) hk.symm) rfl _]; congr 1
  rw [treePerm_apply, mul_assoc, show mkTreePair (allRightTree ι D.numInternal)
      (allRightTree ι D.numInternal) (midPermOfTreePair ι D R σ) *
      (toAllRight ι D : ThompsonGroupVn ι) = mkTreePair D (allRightTree ι D.numInternal)
      ((finCongr (numLeaves_eq_numLeaves_allRightTree D)).trans (midPermOfTreePair ι D R σ)) from
    by rw [toAllRight_def]; exact mkTreePair_mul_same _ _ _ _ _, hq, mkTreePair_mul_same]; congr 1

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
omit [LinearOrder ι] [Nonempty ι] [TopologicalSpace ι] [DiscreteTopology ι] in
private lemma fin_div_card_sub_one_le (i : Fin (Fintype.card ι)) :
    i.val / (Fintype.card ι - 1) ≤ 1 := by
  have hm := one_le_card_sub_one ι
  by_cases hlt : i.val < Fintype.card ι - 1
  · rw [Nat.div_eq_of_lt hlt]; exact Nat.zero_le _
  · rw [show i.val = Fintype.card ι - 1 by have := i.isLt; omega, Nat.div_self hm]


end ExplicitHelpers
end LocalWordMetricHelpers

/-! ### 4. Cyclic pumping relations, `pcq` decomposition, and word metrics on $T_n$ -/

section TnPumpingAndMetrics
private lemma prependWord_replicate_const {ι : Type*} (k : ℕ) (a : ι) :
    PiNat.prependWord (List.replicate k a) (fun _ ↦ a) = fun _ ↦ a := by
  funext n; by_cases hn : n < k
  · rw [PiNat.prependWord_apply_of_lt (by simpa using hn)]; simp
  · rw [show n = (List.replicate k a).length + (n - k) by simp; omega,
      PiNat.prependWord_apply_length_add]

private lemma cyclicPerm_inv_pow_eq {N : ℕ} (hN : 0 < N) {r : ℕ} (hr : r ≤ N) :
    cyclicPerm hN ^ r = (cyclicPerm hN)⁻¹ ^ (N - r) := by
  have hp := pow_orderOf_eq_one (cyclicPerm hN); rw [orderOf_cyclicPerm] at hp; rw [inv_pow]
  exact eq_inv_of_mul_eq_one_left (by rwa [← pow_add, Nat.add_sub_of_le hr])

private lemma treePerm_allRightTree_cast {ι : Type*} [LinearOrder ι] [Fintype ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] {a b : ℕ} (h : a = b) (l : ℕ) :
    treePerm (allRightTree ι a) ((cyclicPerm (allRightTree ι a).numLeaves_pos)⁻¹ ^ l) =
      treePerm (allRightTree ι b) ((cyclicPerm (allRightTree ι b).numLeaves_pos)⁻¹ ^ l) := by
  subst h; rfl

variable (ι : Type*) [LinearOrder ι] [Fintype ι] [Nonempty ι]
  [TopologicalSpace ι] [DiscreteTopology ι] [Nontrivial ι]

/-- **Right-vine cyclic pumping relation** in `thompsonTn ι`: for `1 ≤ k`, `0 < l`,
`l < k * (Fintype.card ι - 1) + 1`, `xGen ι (k * m - l) * cGen ι (k - 1) ^ l = cGen ι k ^ l`. -/
theorem xGen_mul_cGen_pow {k l : ℕ} (hk : 1 ≤ k) (hl0 : 0 < l)
    (hl : l < k * (Fintype.card ι - 1) + 1) :
    Subgroup.inclusion (thompsonFn_le_thompsonTn ι)
        (xGen ι (k * (Fintype.card ι - 1) - l)) * cGen ι (k - 1) ^ l = cGen ι k ^ l := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk; let m := Fintype.card ι - 1
  have hm := one_le_card_sub_one ι; change l < (k' + 1) * m + 1 at hl
  let d := (k' + 1) * m - l; have hd_lt : d < (k' + 1) * m := by dsimp [d]; omega
  let Tk := allRightTree ι (k' + 1); let Tk1 := allRightTree ι (k' + 1 + 1)
  have hNk := Tk.numLeaves_pos; have hNk1 := Tk1.numLeaves_pos
  have hNk_v : Tk.numLeaves = (k' + 1) * m + 1 := numLeaves_allRightTree ι (k' + 1)
  have hNk1_v : Tk1.numLeaves = (k' + 1 + 1) * m + 1 := numLeaves_allRightTree ι (k' + 1 + 1)
  let last : Fin Tk.numLeaves := ⟨(k' + 1) * m, by rw [hNk_v]; omega⟩
  let dIdx : Fin Tk.numLeaves := ⟨d, by rw [hNk_v]; omega⟩
  have hσc_last : ((cyclicPerm hNk)⁻¹ ^ l) last = dIdx := by
    rw [inv_pow, Equiv.Perm.inv_eq_iff_eq]; symm; apply Fin.ext; rw [cyclicPerm_pow_apply]
    dsimp [dIdx, last, d]; rw [Nat.mod_eq_of_lt (by rw [hNk_v]; omega)]; omega
  let x := Subgroup.inclusion (thompsonFn_le_thompsonTn ι) (xGen ι d)
  have hx : (x : ThompsonGroupVn ι) = mkTreePair (Tk.splitLeaf dIdx) Tk1
      (finCongr (numLeaves_splitLeaf_allRightTree (k' + 1) _)) := xGen_eq_mkTreePair_of_lt ι hd_lt
  obtain ⟨τ, hτ_eq⟩ : ∃ τ : Equiv.Perm (Fin Tk1.numLeaves),
      ((x * cGen ι k' ^ l : thompsonTn ι) : ThompsonGroupVn ι) = mkTreePair Tk1 Tk1 τ := by
    rw [Subgroup.coe_mul, hx, cGen_pow_coe, ← mkTreePair_splitLeaf Tk Tk ((cyclicPerm hNk)⁻¹ ^ l)
      last, mkTreePair_congr ((splitLeaf_cast_eq rfl (by dsimp [last]; rw [hNk_v]; omega)).trans
        (allRightTree_splitLeaf_last (ι := ι) (k' + 1)))
      (splitLeaf_cast_eq rfl (congrArg Fin.val hσc_last)) _, mkTreePair_mul_same]; exact ⟨_, rfl⟩
  obtain ⟨r₁, hr₁⟩ := (isCyclicEquiv_iff_exists_pow_cyclicPerm hNk1 τ).mp <| by
    rw [← treePerm_mem_thompsonTn_iff, treePerm_apply, ← hτ_eq]; exact (x * _).property
  let r₀ := r₁ % Tk1.numLeaves; have hr₀_lt : r₀ < Tk1.numLeaves := Nat.mod_lt r₁ hNk1
  have hr₁_mod : τ = cyclicPerm hNk1 ^ r₀ := by rw [hr₁, ← pow_mod_orderOf, orderOf_cyclicPerm]
  let r₂ := Tk1.numLeaves - l
  have hr₂_lt : r₂ < Tk1.numLeaves := by dsimp [r₂]; rw [hNk1_v, Nat.succ_mul]; omega
  let w : ℕ → ι := fun _ ↦ maxBranch ι
  let last' : Fin Tk1.numLeaves := ⟨Tk1.numLeaves - 1, Nat.sub_lt hNk1 Nat.one_pos⟩
  have hLHS : ((x * cGen ι k' ^ l : thompsonTn ι) : ThompsonGroupVn ι) • w =
      PiNat.prependWord (Tk1.leafAddr ⟨d + m, by rw [hNk1_v, Nat.succ_mul]; omega⟩) w := by
    have hx_Tk : w = PiNat.prependWord (Tk.leafAddr last) w := by
      rw [show last = ⟨Tk.numLeaves - 1, Nat.sub_lt hNk Nat.one_pos⟩ from Fin.ext
        (by dsimp [last]; rw [hNk_v]; omega), leafAddr_allRightTree_last]
      exact (prependWord_replicate_const (k' + 1) _).symm
    have hmid : (Tk.splitLeaf dIdx).leafAddr ⟨d + m, by rw [Tk.numLeaves_splitLeaf, hNk_v]; omega⟩
        = Tk.leafAddr dIdx ++ [maxBranch ι] := (leafAddr_cast rfl (by
      dsimp [dIdx, m]; rw [branchOrderEquiv_maxBranch])).trans (leafAddr_splitLeaf_mid Tk dIdx _)
    rw [Subgroup.coe_mul, mul_smul, cGen_pow_coe]; conv_lhs => rw [hx_Tk]
    rw [mkTreePair_smul_prependWord, hσc_last, hx, show PiNat.prependWord (Tk.leafAddr dIdx) w =
      PiNat.prependWord ((Tk.splitLeaf dIdx).leafAddr ⟨d + m,
        by rw [Tk.numLeaves_splitLeaf, hNk_v]; omega⟩) w by
      rw [hmid, PiNat.prependWord_append]; congr 1; exact (prependWord_replicate_const 1 _).symm,
      mkTreePair_smul_prependWord]; rfl
  have hid_eq : (cyclicPerm hNk1 ^ r₀) last' = ⟨d + m, by rw [hNk1_v, Nat.succ_mul]; omega⟩ := by
    have hact' : ((x * cGen ι k' ^ l : thompsonTn ι) : ThompsonGroupVn ι) • w =
        PiNat.prependWord (Tk1.leafAddr ((cyclicPerm hNk1 ^ r₀) last')) w := by
      rw [hτ_eq, hr₁_mod]; conv_lhs =>
        rw [show w = PiNat.prependWord (Tk1.leafAddr last') w by
          rw [leafAddr_allRightTree_last]; exact (prependWord_replicate_const (k' + 2) _).symm]
      rw [mkTreePair_smul_prependWord]
    have h := congrArg Tk1.leafIdx (hact'.symm.trans hLHS)
    rwa [leafIdx_prependWord, leafIdx_prependWord] at h
  have hR : (cyclicPerm hNk1 ^ r₂) last' = ⟨d + m, by rw [hNk1_v, Nat.succ_mul]; omega⟩ :=
    Fin.ext (by rw [cyclicPerm_pow_apply]; dsimp [last', r₂, d]; rw [show Tk1.numLeaves - 1 +
      (Tk1.numLeaves - l) = Tk1.numLeaves + (d + m) by rw [hNk1_v, Nat.succ_mul]; omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by rw [hNk1_v, Nat.succ_mul]; omega)])
  have hr₀_eq : r₀ = r₂ := by
    have hv := congrArg Fin.val (hid_eq.trans hR.symm)
    rw [cyclicPerm_pow_apply, cyclicPerm_pow_apply] at hv
    have hm : r₀ ≡ r₂ [MOD Tk1.numLeaves] := Nat.ModEq.add_left_cancel' _ hv
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hr₀_lt, Nat.mod_eq_of_lt hr₂_lt] at hm
  apply Subtype.ext; change ((x * cGen ι k' ^ l : thompsonTn ι) : ThompsonGroupVn ι) = _
  rw [hτ_eq, hr₁_mod, hr₀_eq, ← show Tk1.numLeaves - r₂ = l by
    dsimp [r₂]; rw [hNk1_v, Nat.succ_mul]; omega, cyclicPerm_inv_pow_eq hNk1 hr₂_lt.le,
      cGen_pow_coe]

/-- Inverse form of the right-vine cyclic pumping relation in `thompsonTn ι`. -/
theorem cGen_pow_inv_eq {k l : ℕ} (hk : 1 ≤ k) (hl0 : 0 < l)
    (hl : l < k * (Fintype.card ι - 1) + 1) : (cGen ι k ^ l)⁻¹ = (cGen ι (k - 1) ^ l)⁻¹ *
      (Subgroup.inclusion (thompsonFn_le_thompsonTn ι)
        (xGen ι (k * (Fintype.card ι - 1) - l)))⁻¹ := by
  rw [← xGen_mul_cGen_pow ι hk hl0 hl, mul_inv_rev]

private lemma incl_mem_closure_finiteGenSetTn (g : thompsonFn ι) :
    Subgroup.inclusion (thompsonFn_le_thompsonTn ι) g ∈ Subgroup.closure (finiteGenSetTn ι) :=
  (show (⊤ : Subgroup (thompsonFn ι)) ≤ (Subgroup.closure (finiteGenSetTn ι)).comap
      (Subgroup.inclusion (thompsonFn_le_thompsonTn ι)) from by
    rw [← closure_finiteGenSetFn_eq_top ι, Subgroup.closure_le]
    exact fun x hx ↦ Subgroup.subset_closure (Or.inl ⟨x, hx, rfl⟩)) (Subgroup.mem_top g)

private lemma cGen_mem_closure_finiteGenSetTn (k : ℕ) :
    cGen ι k ∈ Subgroup.closure (finiteGenSetTn ι) := by
  induction k with
  | zero => exact Subgroup.subset_closure (Or.inr rfl)
  | succ k ih =>
    have hm := one_le_card_sub_one ι
    have hp := xGen_mul_cGen_pow ι (k := k + 1) (l := 1) (Nat.le_add_left 1 k) Nat.one_pos
      (by have : 1 ≤ (k + 1) * (Fintype.card ι - 1) := Nat.mul_pos (Nat.succ_pos k) hm; omega)
    simp only [pow_one, Nat.add_sub_cancel] at hp; rw [← hp]
    exact (Subgroup.closure _).mul_mem (incl_mem_closure_finiteGenSetTn ι _) ih

/-- **`pcq`-factorization in `thompsonTn ι`**: every `ω : thompsonTn ι` with `k` carets factors
as `q⁻¹ * allRightCyclicLeft ι k ^ l * p` with monotone positive normal-form lists `Lp`, `Lq`. -/
theorem exists_pcq_factorization (ω : thompsonTn ι) :
    let k := numCarets (ω : ThompsonGroupVn ι)
    ∃ (l : ℕ) (Lp Lq : List ℕ), l < k * (Fintype.card ι - 1) + 1 ∧
      Lp.Pairwise (· ≤ ·) ∧ Lp.length ≤ k ∧ (∀ i ∈ Lp, i < (k - 1) * (Fintype.card ι - 1)) ∧
      Lq.Pairwise (· ≤ ·) ∧ Lq.length ≤ k ∧ (∀ i ∈ Lq, i < (k - 1) * (Fintype.card ι - 1)) ∧
      ω = (Subgroup.inclusion (thompsonFn_le_thompsonTn ι) (Lq.reverse.map (xGen ι)).prod)⁻¹ *
          allRightCyclicLeft ι k ^ l *
          Subgroup.inclusion (thompsonFn_le_thompsonTn ι) (Lp.reverse.map (xGen ι)).prod := by
  obtain ⟨D, R, σ, hred, hω⟩ := exists_reducedTreePair (ω : ThompsonGroupVn ι)
  have hc := numCarets_eq_of_isReduced hred hω
  have hDR := numInternal_eq_of_numLeaves_eq ι (by simpa using Fintype.card_eq.mpr ⟨σ⟩)
  have hconj := mkTreePair_eq_allRight_conjugate ι D R σ
  let Tk := allRightTree ι D.numInternal; have hNTk := Tk.numLeaves_pos
  have hN_val : Tk.numLeaves = D.numInternal * (Fintype.card ι - 1) + 1 :=
    numLeaves_allRightTree _ _
  obtain ⟨r, hr⟩ :=
    (isCyclicEquiv_iff_exists_pow_cyclicPerm hNTk (midPermOfTreePair ι D R σ)).mp <| by
    rw [← treePerm_mem_thompsonTn_iff, show treePerm (allRightTree ι D.numInternal)
        (midPermOfTreePair ι D R σ) = (toAllRight ι R : ThompsonGroupVn ι) *
        (ω : ThompsonGroupVn ι) * (toAllRight ι D : ThompsonGroupVn ι)⁻¹ by rw [← hω, hconj]; group]
    exact (thompsonTn ι).mul_mem ((thompsonTn ι).mul_mem
      (thompsonFn_le_thompsonTn ι (toAllRight ι R).property) ω.property)
      ((thompsonTn ι).inv_mem (thompsonFn_le_thompsonTn ι (toAllRight ι D).property))
  let r₀ := r % Tk.numLeaves; have hr₀_lt : r₀ < Tk.numLeaves := Nat.mod_lt r hNTk
  let l := if r₀ = 0 then 0 else Tk.numLeaves - r₀
  have hperm : midPermOfTreePair ι D R σ = (cyclicPerm hNTk)⁻¹ ^ l := by
    rw [hr, ← pow_mod_orderOf, orderOf_cyclicPerm]; change cyclicPerm hNTk ^ r₀ = _
    dsimp [l]; split_ifs with hz
    · rw [hz, pow_zero, pow_zero]
    · exact cyclicPerm_inv_pow_eq hNTk hr₀_lt.le
  obtain ⟨Lp, hLp_pw, hLp_len, hLp_bd, hLp⟩ := exists_posNormalForm_to_allRight ι D
  obtain ⟨Lq, hLq_pw, hLq_len, hLq_bd, hLq⟩ := exists_posNormalForm_to_allRight ι R
  refine ⟨l, Lp, Lq, by rw [hc, ← hN_val]; dsimp [l]; split_ifs <;> omega, hLp_pw,
    by rw [hc, hLp_len, offRightSpineCarets_def]; exact Nat.sub_le _ _, by simpa [hc] using hLp_bd,
    hLq_pw, by rw [hc, hDR, hLq_len, offRightSpineCarets_def]; exact Nat.sub_le _ _,
    by simpa [hc, hDR] using hLq_bd, Subtype.ext ?_⟩
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow,
    allRightCyclicLeft_coe, ← map_pow]
  change (ω : ThompsonGroupVn ι) = ((Lq.reverse.map (xGen ι)).prod : ThompsonGroupVn ι)⁻¹ *
    treePerm (allRightTree ι (numCarets (ω : ThompsonGroupVn ι))) _ *
    ((Lp.reverse.map (xGen ι)).prod : ThompsonGroupVn ι)
  conv_lhs => rw [← hω, hconj, hperm, treePerm_allRightTree_cast (ι := ι) hc.symm l]
  conv_rhs => rw [hLp, hLq]
  rw [toAllRight_def, toAllRight_def]

/-- Finite generation of `thompsonTn ι`: `finiteGenSetTn ι = {x_0, ..., x_{n-1}, c_0}` generates
`thompsonTn ι`. -/
theorem closure_finiteGenSetTn_eq_top : Subgroup.closure (finiteGenSetTn ι) = ⊤ := by
  rw [eq_top_iff]; intro ω _
  obtain ⟨l, _, _, _, _, _, _, _, _, _, hω⟩ := exists_pcq_factorization ι ω
  have hcyc : allRightCyclicLeft ι (numCarets (ω : ThompsonGroupVn ι)) ∈
      Subgroup.closure (finiteGenSetTn ι) := by
    cases hk : numCarets (ω : ThompsonGroupVn ι) with
    | zero =>
      rw [orderOf_eq_one_iff.mp ((orderOf_allRightCyclicLeft ι 0).trans (by simp))]
      exact (Subgroup.closure _).one_mem
    | succ k => rw [← cGen_def]; exact cGen_mem_closure_finiteGenSetTn ι k
  rw [hω]; exact (Subgroup.closure _).mul_mem ((Subgroup.closure _).mul_mem
    ((Subgroup.closure _).inv_mem (incl_mem_closure_finiteGenSetTn ι _))
    ((Subgroup.closure _).pow_mem hcyc l)) (incl_mem_closure_finiteGenSetTn ι _)

/-- The infinite set `infGenSetTn ι = {x_i | i : ℕ} ∪ {c_k | k : ℕ}` generates `thompsonTn ι`. -/
theorem closure_infGenSetTn_eq_top : Subgroup.closure (infGenSetTn ι) = ⊤ :=
  top_le_iff.mp ((closure_finiteGenSetTn_eq_top ι).symm.trans_le
    (Subgroup.closure_mono (finiteGenSetTn_subset_infGenSetTn ι)))

private lemma wordLength_map_le {G H : Type*} [Group G] [Group H] {A : Set G} {B : Set H}
    (φ : G →* H) (hA : Subgroup.closure A = ⊤) (hAB : φ '' A ⊆ B) (g : G) :
    Group.wordLength B (φ g) ≤ Group.wordLength A g := by
  obtain ⟨w, hw, hlen⟩ := Monoid.mem_pow_iff_exists_isWordOver.mp
    (Group.mem_symmUnit_pow_wordLength hA g)
  rw [Monoid.isWordOver_iff] at hw
  refine Group.wordLength_le_of_mem_symmUnit_pow (Monoid.mem_pow_iff_exists_isWordOver.mpr
    ⟨w.map φ, Monoid.isWordOver_iff.mpr ⟨fun y hy ↦ ?_, by rw [← φ.map_list_prod, hw.2]⟩,
      by rw [List.length_map, hlen]⟩)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  rcases Group.mem_symmUnit_iff.mp (hw.1 x hx) with hxA | hxA | rfl
  · exact Group.subset_symmUnit B (hAB ⟨x, hxA, rfl⟩)
  · exact Group.mem_symmUnit_iff.mpr (Or.inr (Or.inl (hAB ⟨x⁻¹, hxA, map_inv φ x⟩)))
  · rw [map_one]; exact Group.one_mem_symmUnit B

private lemma wordLength_range_xGen_le {δ : ℕ} (hδ : δ < Fintype.card ι - 1) (s : ℕ) :
    let L := (List.range s).map fun j ↦ δ + j * (Fintype.card ι - 1)
    Group.wordLength (finiteGenSetFn ι) (L.reverse.map (xGen ι)).prod ≤
      if s = 0 then 0 else 3 * s - 2 := by
  have hm := one_le_card_sub_one ι
  cases s with
  | zero => simp [Group.wordLength_one]
  | succ s' =>
    let L := (List.range (s' + 1)).map fun j ↦ δ + j * (Fintype.card ι - 1)
    have hpw : L.Pairwise (· ≤ ·) := (List.pairwise_lt_range.imp fun h ↦ h.le).map _
      fun _ _ hab ↦ Nat.add_le_add_left (Nat.mul_le_mul_right _ hab) _
    have hw := wordLength_finiteGenSetFn_prod_le ι L hpw; have hne : L ≠ [] := by simp [L]
    rw [List.getLast?_eq_some_getLast hne,
      show L.getLast hne = δ + s' * (Fintype.card ι - 1) by simp [L, List.range_succ]] at hw
    have := (Nat.div_lt_iff_lt_mul hm).mpr
      (by rw [Nat.succ_mul]; omega : δ + s' * (Fintype.card ι - 1) - 1 < (s' + 1) * _)
    have hlen : L.length = s' + 1 := by simp [L]
    dsimp only [L] at hw hlen
    change Group.wordLength _ _ ≤ _ + 2 * ((δ + s' * (Fintype.card ι - 1) - 1) / _) at hw
    rw [hlen] at hw; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; omega

private lemma cGen_pow_eq_range_mul {q r l₀ : ℕ} (hr : r < Fintype.card ι - 1)
    (hl₀ : l₀ = q * (Fintype.card ι - 1) + r + 1) (s : ℕ) :
    cGen ι (q + s) ^ l₀ = Subgroup.inclusion (thompsonFn_le_thompsonTn ι) (((List.range s).map
      fun j ↦ (Fintype.card ι - 1 - 1 - r) + j * (Fintype.card ι - 1)).reverse.map (xGen ι)).prod
      * cGen ι q ^ l₀ := by
  have hm := one_le_card_sub_one ι
  induction s with
  | zero => simp
  | succ s ih =>
    have hstep := xGen_mul_cGen_pow ι (k := q + s + 1) (l := l₀) (Nat.le_add_left 1 _) (by omega)
      (by rw [hl₀, Nat.add_mul, Nat.add_mul, Nat.one_mul]; nlinarith)
    rw [show (q + s + 1) * (Fintype.card ι - 1) - l₀ =
      (Fintype.card ι - 1 - 1 - r) + s * (Fintype.card ι - 1) by
      rw [hl₀, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega, Nat.add_sub_cancel] at hstep
    rw [← add_assoc q s 1, ← hstep, ih, ← mul_assoc]; congr 1
    simp [List.range_succ]

private lemma cGen_pow_inv_eq_mul_range {l' r : ℕ} (hl'0 : 0 < l')
    (hl' : l' = Fintype.card ι - 1 - r) (hr : r < Fintype.card ι - 1) (q : ℕ) :
    (cGen ι q ^ l')⁻¹ = (cGen ι 0 ^ l')⁻¹ * (Subgroup.inclusion (thompsonFn_le_thompsonTn ι)
      (((List.range q).map fun j ↦ r + j * (Fintype.card ι - 1)).reverse.map
        (xGen ι)).prod)⁻¹ := by
  have hm := one_le_card_sub_one ι
  induction q with
  | zero => simp
  | succ q ih =>
    have hstep := cGen_pow_inv_eq ι (k := q + 1) (l := l') (Nat.le_add_left 1 q) hl'0 (by
      have : Fintype.card ι - 1 ≤ (q + 1) * (Fintype.card ι - 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos q); omega)
    rw [show (q + 1) * (Fintype.card ι - 1) - l' = r + q * (Fintype.card ι - 1) by
      rw [hl', Nat.succ_mul]; omega, Nat.add_sub_cancel] at hstep
    rw [hstep, ih, mul_assoc]; congr 1
    simp [List.range_succ, mul_inv_rev]

/-- Sharp word-length upper bound for cyclic powers `cGen ι k ^ l` in `thompsonTn ι`. -/
theorem wordLength_finiteGenSetTn_cGen_pow_lt (k l : ℕ) :
    Group.wordLength (finiteGenSetTn ι) (cGen ι k ^ l) < 3 * k + Fintype.card ι := by
  have hm := one_le_card_sub_one ι; have hcard : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  let m := Fintype.card ι - 1; let l₀ := l % ((k + 1) * m + 1)
  have hl₀_lt : l₀ < (k + 1) * m + 1 := Nat.mod_lt l (Nat.succ_pos ((k + 1) * m))
  rw [show cGen ι k ^ l = cGen ι k ^ l₀ by
    rw [show l₀ = l % orderOf (cGen ι k) by rw [orderOf_cGen], pow_mod_orderOf]]
  by_cases hz : l₀ = 0
  · rw [hz, pow_zero, Group.wordLength_one]; omega
  · let q := (l₀ - 1) / m; let r := (l₀ - 1) % m; have hr_lt : r < m := Nat.mod_lt _ hm
    have hl₀_eq : l₀ = q * m + r + 1 := by
      have := Nat.div_add_mod (l₀ - 1) m; rw [mul_comm] at this; dsimp [q, r] at *; omega
    have hqk : q ≤ k := by
      by_contra hlt; have : (k + 1) * m ≤ q * m := Nat.mul_le_mul_right m (by omega); omega
    let δ₁ := m - 1 - r; let l' := m - r; have hδ₁_lt : δ₁ < m := by omega
    have hcq_eq : cGen ι q ^ l₀ = (cGen ι q ^ l')⁻¹ := by
      have hord : l₀ + l' = orderOf (cGen ι q) := by
        rw [orderOf_cGen, hl₀_eq]; dsimp [m, l']; rw [Nat.add_mul, Nat.one_mul]; omega
      exact eq_inv_of_mul_eq_one_left (by rw [← pow_add, hord, pow_orderOf_eq_one])
    have hfact := cGen_pow_eq_range_mul ι hr_lt hl₀_eq (k - q)
    rw [Nat.add_sub_of_le hqk, hcq_eq, cGen_pow_inv_eq_mul_range ι (by omega) rfl hr_lt q] at hfact
    rw [hfact, ← mul_assoc]; let incl := Subgroup.inclusion (thompsonFn_le_thompsonTn ι)
    let p1 := (((List.range (k - q)).map fun j ↦ δ₁ + j * m).reverse.map (xGen ι)).prod
    let p2 := (((List.range q).map fun j ↦ r + j * m).reverse.map (xGen ι)).prod
    change Group.wordLength (finiteGenSetTn ι) (incl p1 * (cGen ι 0 ^ l')⁻¹ * (incl p2)⁻¹) < _
    have hw := wordLength_mul_inv_le (closure_finiteGenSetTn_eq_top ι) (incl p1) (cGen ι 0 ^ l')⁻¹
      (incl p2); rw [Group.wordLength_inv] at hw
    have hsub : incl '' finiteGenSetFn ι ⊆ finiteGenSetTn ι := Set.subset_union_left
    have hL1 := (wordLength_map_le incl (closure_finiteGenSetFn_eq_top ι) hsub
      p1).trans (wordLength_range_xGen_le ι hδ₁_lt (k - q))
    have hL2 := (wordLength_map_le incl (closure_finiteGenSetFn_eq_top ι) hsub
      p2).trans (wordLength_range_xGen_le ι hr_lt q)
    have hc0 : Group.wordLength (finiteGenSetTn ι) (cGen ι 0 ^ l') ≤ l' :=
      wordLength_pow_le_of_mem (Or.inr rfl) l'
    split_ifs at hL1 hL2 <;> omega

/-- Linear caret-count upper bound in `thompsonTn ι`. -/
theorem numCarets_le_three_mul_wordLength_finiteGenSetTn (ω : thompsonTn ι) :
    numCarets (ω : ThompsonGroupVn ι) ≤ 3 * Group.wordLength (finiteGenSetTn ι) ω := by
  refine numCarets_word_le ι (thompsonTn ι).subtype (closure_finiteGenSetTn_eq_top ι) ?_ ω
  rintro _ (⟨g, ⟨i, rfl⟩, rfl⟩ | rfl)
  · have := fin_div_card_sub_one_le ι i
    rw [Subgroup.coe_subtype, Subgroup.coe_inclusion, numCarets_xGen]; omega
  · exact (numCarets_cGen_pow_le ι 0 1).trans (by omega)

/-- Sharp linear word-length upper bound in `thompsonTn ι`:
`wordLength (finiteGenSetTn ι) ω ≤ 9 * numCarets ω + Fintype.card ι`. -/
theorem wordLength_finiteGenSetTn_le_nine_mul_numCarets_add (ω : thompsonTn ι) :
    Group.wordLength (finiteGenSetTn ι) ω ≤
      9 * numCarets (ω : ThompsonGroupVn ι) + Fintype.card ι := by
  obtain ⟨l, Lp, Lq, hl, hLp_pw, hLp_len, hLp_bd, hLq_pw, hLq_len, hLq_bd, hω⟩ :=
    exists_pcq_factorization ι ω
  cases hk : numCarets (ω : ThompsonGroupVn ι) with
  | zero =>
    rw [hk] at hl hLp_len hLq_len
    rw [hω, hk, List.eq_nil_of_length_eq_zero (by omega : Lp.length = 0),
      List.eq_nil_of_length_eq_zero (by omega : Lq.length = 0), show l = 0 by omega, pow_zero,
      List.reverse_nil, List.map_nil, List.prod_nil, map_one, inv_one, one_mul, mul_one,
      Group.wordLength_one]; exact Nat.zero_le _
  | succ k' =>
    have hsub : Subgroup.inclusion (thompsonFn_le_thompsonTn ι) '' finiteGenSetFn ι ⊆
        finiteGenSetTn ι := Set.subset_union_left
    have hc_lt := wordLength_finiteGenSetTn_cGen_pow_lt ι k' l
    let incl := Subgroup.inclusion (thompsonFn_le_thompsonTn ι)
    have hp := (wordLength_map_le incl (closure_finiteGenSetFn_eq_top ι) hsub _).trans
      (wordLength_posNormalForm_le ι hLp_pw hLp_len hLp_bd).1
    have hq := (wordLength_map_le incl (closure_finiteGenSetFn_eq_top ι) hsub _).trans
      (wordLength_posNormalForm_le ι hLq_pw hLq_len hLq_bd).1
    have hw1 := Group.wordLength_mul_le (closure_finiteGenSetTn_eq_top ι)
      ((incl (Lq.reverse.map (xGen ι)).prod)⁻¹ *
        allRightCyclicLeft ι (numCarets (ω : ThompsonGroupVn ι)) ^ l)
      (incl (Lp.reverse.map (xGen ι)).prod)
    have hw2 := Group.wordLength_mul_le (closure_finiteGenSetTn_eq_top ι)
      (incl (Lq.reverse.map (xGen ι)).prod)⁻¹
      (allRightCyclicLeft ι (numCarets (ω : ThompsonGroupVn ι)) ^ l)
    rw [Group.wordLength_inv] at hw2; conv_lhs => rw [hω]
    rw [hk] at hw1 hw2 hp hq ⊢
    rw [(cGen_def ι k').symm] at hw1 hw2 ⊢
    dsimp only [incl] at hp hq hw1 hw2 ⊢; omega

/-- Coarse linear word-length upper bound in `thompsonTn ι`. -/
theorem wordLength_finiteGenSetTn_le_paper (ω : thompsonTn ι) :
    Group.wordLength (finiteGenSetTn ι) ω ≤
      15 * (Fintype.card ι - 1) * numCarets (ω : ThompsonGroupVn ι) + 3 * Fintype.card ι := by
  have hm := one_le_card_sub_one ι; have h :=
    wordLength_finiteGenSetTn_le_nine_mul_numCarets_add ι ω
  have h1 : 9 * numCarets (ω : ThompsonGroupVn ι) ≤
      15 * (Fintype.card ι - 1) * numCarets (ω : ThompsonGroupVn ι) := by nlinarith
  omega

/-- Monotonicity of word length under the inclusion `thompsonFn ι ↪ thompsonTn ι`. -/
theorem wordLength_finiteGenSetTn_le_finiteGenSetFn (ω : thompsonFn ι) :
    Group.wordLength (finiteGenSetTn ι) (Subgroup.inclusion (thompsonFn_le_thompsonTn ι) ω) ≤
      Group.wordLength (finiteGenSetFn ι) ω :=
  wordLength_map_le _ (closure_finiteGenSetFn_eq_top ι) Set.subset_union_left ω

/-- Quasi-isometric undistortion of `thompsonFn ι ↪ thompsonTn ι`. -/
theorem wordLength_finiteGenSetFn_le_eighteen_mul_finiteGenSetTn (ω : thompsonFn ι) :
    Group.wordLength (finiteGenSetFn ι) ω ≤ 18 * Group.wordLength (finiteGenSetTn ι)
        (Subgroup.inclusion (thompsonFn_le_thompsonTn ι) ω) := by
  have h1 := wordLength_finiteGenSetFn_le_six_mul_numCarets ι ω
  have h2 := numCarets_le_three_mul_wordLength_finiteGenSetTn ι
    (Subgroup.inclusion (thompsonFn_le_thompsonTn ι) ω)
  rw [Subgroup.coe_inclusion] at h2; omega

/-- The subgroup inclusion `thompsonFn ι ↪ thompsonTn ι` is a quasi-isometric embedding
(`(1 / 18) * dist x y ≤ dist (incl x) (incl y) ≤ 1 * dist x y`). -/
theorem isQuasiIsometricEmbedding_inclusion_thompsonFn_thompsonTn :
    let _ : Fact (Subgroup.closure (finiteGenSetFn ι) = ⊤) :=
      ⟨closure_finiteGenSetFn_eq_top ι⟩
    let _ : Fact (Subgroup.closure (finiteGenSetTn ι) = ⊤) :=
      ⟨closure_finiteGenSetTn_eq_top ι⟩
    Metric.IsQuasiIsometricEmbedding (18 : ℝ) 0
      (fun g : Group.WithWordDist (finiteGenSetFn ι) ↦
        Group.WithWordDist.ofGroup (A := finiteGenSetTn ι)
          (Subgroup.inclusion (thompsonFn_le_thompsonTn ι) g.toGroup)) := by
  let _ : Fact (Subgroup.closure (finiteGenSetFn ι) = ⊤) := ⟨closure_finiteGenSetFn_eq_top ι⟩
  let _ : Fact (Subgroup.closure (finiteGenSetTn ι) = ⊤) := ⟨closure_finiteGenSetTn_eq_top ι⟩
  refine ⟨by norm_num, le_rfl, fun x y ↦ ⟨?_, ?_⟩⟩
  · rw [Group.dist_withWordDist, Group.dist_withWordDist, Group.wordDist_def, Group.wordDist_def,
      sub_zero, ← map_inv, ← map_mul]
    have h := wordLength_finiteGenSetFn_le_eighteen_mul_finiteGenSetTn ι (x.toGroup⁻¹ * y.toGroup)
    have hR : ((Group.wordLength (finiteGenSetFn ι) (x.toGroup⁻¹ * y.toGroup) : ℕ) : ℝ) ≤
        18 * ((Group.wordLength (finiteGenSetTn ι)
          (Subgroup.inclusion (thompsonFn_le_thompsonTn ι) (x.toGroup⁻¹ * y.toGroup)) : ℕ) : ℝ)
            := by
      exact_mod_cast h
    linarith
  · rw [Group.dist_withWordDist, Group.dist_withWordDist, Group.wordDist_def, Group.wordDist_def,
      add_zero, ← map_inv, ← map_mul]
    have h1 : ((Group.wordLength (finiteGenSetTn ι)
        (Subgroup.inclusion (thompsonFn_le_thompsonTn ι) (x.toGroup⁻¹ * y.toGroup)) : ℕ) : ℝ) ≤
        ((Group.wordLength (finiteGenSetFn ι) (x.toGroup⁻¹ * y.toGroup) : ℕ) : ℝ) := by
      exact_mod_cast wordLength_finiteGenSetTn_le_finiteGenSetFn ι (x.toGroup⁻¹ * y.toGroup)
    have h2 : (0 : ℝ) ≤ Group.wordLength (finiteGenSetFn ι) (x.toGroup⁻¹ * y.toGroup) :=
      Nat.cast_nonneg _
    nlinarith

/-- Any right-vine caret-replacement homomorphism
`caretEmbed_thompsonTn (allRightTree ι₂ l) hβ : thompsonTn ι₁ →* thompsonTn ι₂` (`1 ≤ l`)
is a quasi-isometric embedding with respect to the canonical finite word metrics. -/
theorem isQuasiIsometricEmbedding_caretEmbed_thompsonTn_allRightTree
    {ι₁ ι₂ : Type*} [LinearOrder ι₁] [Fintype ι₁] [Nonempty ι₁]
    [TopologicalSpace ι₁] [DiscreteTopology ι₁] [Nontrivial ι₁]
    [LinearOrder ι₂] [Fintype ι₂] [Nonempty ι₂]
    [TopologicalSpace ι₂] [DiscreteTopology ι₂] [Nontrivial ι₂]
    {l : ℕ} (hl : 1 ≤ l) (hβ : (allRightTree ι₂ l).numLeaves = Fintype.card ι₁) :
    let _ : Fact (Subgroup.closure (finiteGenSetTn ι₁) = ⊤) :=
      ⟨closure_finiteGenSetTn_eq_top ι₁⟩
    let _ : Fact (Subgroup.closure (finiteGenSetTn ι₂) = ⊤) :=
      ⟨closure_finiteGenSetTn_eq_top ι₂⟩
    let L : ℝ := 45 * (l : ℝ) * ((Fintype.card ι₂ - 1 : ℕ) : ℝ)
    let C : ℝ := 3 * (Fintype.card ι₁ : ℝ)
    Metric.IsQuasiIsometricEmbedding L C
      (fun g : Group.WithWordDist (finiteGenSetTn ι₁) ↦
        Group.WithWordDist.ofGroup (A := finiteGenSetTn ι₂)
          (caretEmbed_thompsonTn (allRightTree ι₂ l) hβ g.toGroup)) := by
  let _ : Fact (Subgroup.closure (finiteGenSetTn ι₁) = ⊤) := ⟨closure_finiteGenSetTn_eq_top ι₁⟩
  let _ : Fact (Subgroup.closure (finiteGenSetTn ι₂) = ⊤) := ⟨closure_finiteGenSetTn_eq_top ι₂⟩
  have hm₁ : 1 ≤ Fintype.card ι₁ - 1 := one_le_card_sub_one ι₁
  have hm₂ : 1 ≤ Fintype.card ι₂ - 1 := one_le_card_sub_one ι₂
  have hcard₁ : Fintype.card ι₁ = l * (Fintype.card ι₂ - 1) + 1 := by
    rw [← hβ, numLeaves_allRightTree]
  have hL_ge : (1 : ℝ) ≤ 45 * (l : ℝ) * ((Fintype.card ι₂ - 1 : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have h2 : (1 : ℝ) ≤ (Fintype.card ι₂ - 1 : ℕ) := by exact_mod_cast hm₂
    nlinarith
  have hC_nonneg : (0 : ℝ) ≤ 3 * (Fintype.card ι₁ : ℝ) := by positivity
  refine ⟨hL_ge, hC_nonneg, fun x y ↦ ?_⟩
  let φ := caretEmbed_thompsonTn (allRightTree ι₂ l) hβ
  let g := x.toGroup⁻¹ * y.toGroup
  have hdist₁ : dist x y = (Group.wordLength (finiteGenSetTn ι₁) g : ℝ) := by
    rw [Group.dist_withWordDist, Group.wordDist_def]
  have hdist₂ : dist (Group.WithWordDist.ofGroup (A := finiteGenSetTn ι₂) (φ x.toGroup))
      (Group.WithWordDist.ofGroup (A := finiteGenSetTn ι₂) (φ y.toGroup)) =
      (Group.wordLength (finiteGenSetTn ι₂) (φ g) : ℝ) := by
    rw [Group.dist_withWordDist, Group.wordDist_def, ← map_inv, ← map_mul]
  rw [hdist₁, hdist₂]
  have hub_nat : Group.wordLength (finiteGenSetTn ι₂) (φ g) ≤
      45 * l * (Fintype.card ι₂ - 1) * Group.wordLength (finiteGenSetTn ι₁) g +
        3 * Fintype.card ι₂ := by
    have h1 := wordLength_finiteGenSetTn_le_paper ι₂ (φ g)
    have h2 : numCarets ((φ g : thompsonTn ι₂) : ThompsonGroupVn ι₂) ≤
        l * numCarets ((g : thompsonTn ι₁) : ThompsonGroupVn ι₁) := by
      rw [coe_caretEmbed_thompsonTn]
      exact (numCarets_caretEmbed_le (allRightTree ι₂ l) hβ g.val).trans_eq
        (by rw [numInternal_allRightTree])
    have h3 := numCarets_le_three_mul_wordLength_finiteGenSetTn ι₁ g
    calc Group.wordLength (finiteGenSetTn ι₂) (φ g)
        ≤ 15 * (Fintype.card ι₂ - 1) * numCarets ((φ g : thompsonTn ι₂) : ThompsonGroupVn ι₂) +
            3 * Fintype.card ι₂ := h1
      _ ≤ 15 * (Fintype.card ι₂ - 1) *
            (l * (3 * Group.wordLength (finiteGenSetTn ι₁) g)) + 3 * Fintype.card ι₂ := by
          gcongr; exact h2.trans (Nat.mul_le_mul_left l h3)
      _ = 45 * l * (Fintype.card ι₂ - 1) * Group.wordLength (finiteGenSetTn ι₁) g +
            3 * Fintype.card ι₂ := by ring
  have hlb_nat : Group.wordLength (finiteGenSetTn ι₁) g ≤
      45 * l * (Fintype.card ι₂ - 1) * Group.wordLength (finiteGenSetTn ι₂) (φ g) +
        3 * Fintype.card ι₁ := by
    have h1 := wordLength_finiteGenSetTn_le_paper ι₁ g
    have h2 : numCarets ((g : thompsonTn ι₁) : ThompsonGroupVn ι₁) ≤
        numCarets ((φ g : thompsonTn ι₂) : ThompsonGroupVn ι₂) := by
      rw [coe_caretEmbed_thompsonTn]
      exact numCarets_le_numCarets_caretEmbed_allRightTree hβ g.val
    have h3 := numCarets_le_three_mul_wordLength_finiteGenSetTn ι₂ (φ g)
    have h4 : Fintype.card ι₁ - 1 = l * (Fintype.card ι₂ - 1) := by omega
    rw [h4] at h1
    calc Group.wordLength (finiteGenSetTn ι₁) g
        ≤ 15 * (l * (Fintype.card ι₂ - 1)) *
            numCarets ((g : thompsonTn ι₁) : ThompsonGroupVn ι₁) + 3 * Fintype.card ι₁ := h1
      _ ≤ 15 * (l * (Fintype.card ι₂ - 1)) *
            (3 * Group.wordLength (finiteGenSetTn ι₂) (φ g)) + 3 * Fintype.card ι₁ := by
          gcongr; exact h2.trans h3
      _ = 45 * l * (Fintype.card ι₂ - 1) * Group.wordLength (finiteGenSetTn ι₂) (φ g) +
            3 * Fintype.card ι₁ := by ring
  have h3le : (3 * Fintype.card ι₂ : ℝ) ≤ 3 * (Fintype.card ι₁ : ℝ) := by
    have h1le : 1 * (Fintype.card ι₂ - 1) ≤ l * (Fintype.card ι₂ - 1) :=
      Nat.mul_le_mul_right _ hl
    have hcard_le : Fintype.card ι₂ ≤ Fintype.card ι₁ := by omega
    exact_mod_cast Nat.mul_le_mul_left 3 hcard_le
  have hub : (Group.wordLength (finiteGenSetTn ι₂) (φ g) : ℝ) ≤
      45 * (l : ℝ) * ((Fintype.card ι₂ - 1 : ℕ) : ℝ) *
        (Group.wordLength (finiteGenSetTn ι₁) g : ℝ) + 3 * (Fintype.card ι₁ : ℝ) := by
    have : (Group.wordLength (finiteGenSetTn ι₂) (φ g) : ℝ) ≤
        45 * (l : ℝ) * ((Fintype.card ι₂ - 1 : ℕ) : ℝ) *
          (Group.wordLength (finiteGenSetTn ι₁) g : ℝ) + (3 * Fintype.card ι₂ : ℝ) := by
      exact_mod_cast hub_nat
    linarith
  have hlb : (Group.wordLength (finiteGenSetTn ι₁) g : ℝ) ≤
      45 * (l : ℝ) * ((Fintype.card ι₂ - 1 : ℕ) : ℝ) *
        (Group.wordLength (finiteGenSetTn ι₂) (φ g) : ℝ) + 3 * (Fintype.card ι₁ : ℝ) := by
    exact_mod_cast hlb_nat
  constructor
  · have hLpos : (0 : ℝ) < 45 * (l : ℝ) * ((Fintype.card ι₂ - 1 : ℕ) : ℝ) := by positivity
    have hinv : (45 * (l : ℝ) * ((Fintype.card ι₂ - 1 : ℕ) : ℝ))⁻¹ *
        (Group.wordLength (finiteGenSetTn ι₁) g : ℝ) ≤
        (Group.wordLength (finiteGenSetTn ι₂) (φ g) : ℝ) +
          3 * (Fintype.card ι₁ : ℝ) / (45 * (l : ℝ) * ((Fintype.card ι₂ - 1 : ℕ) : ℝ)) := by
      rw [inv_mul_eq_div, div_le_iff₀ hLpos]
      have hcancel : (3 * (Fintype.card ι₁ : ℝ) /
          (45 * (l : ℝ) * ((Fintype.card ι₂ - 1 : ℕ) : ℝ))) *
          (45 * (l : ℝ) * ((Fintype.card ι₂ - 1 : ℕ) : ℝ)) = 3 * (Fintype.card ι₁ : ℝ) :=
        div_mul_cancel₀ _ hLpos.ne'
      nlinarith
    have hdiv_le : 3 * (Fintype.card ι₁ : ℝ) / (45 * (l : ℝ) * ((Fintype.card ι₂ - 1 : ℕ) : ℝ)) ≤
        3 * (Fintype.card ι₁ : ℝ) :=
      div_le_self (by positivity) hL_ge
    linarith
  · exact hub
end TnPumpingAndMetrics
end ThompsonGroupVn
