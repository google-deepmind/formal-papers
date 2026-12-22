module

public import PaperLib.GroupTheory.Thompson.ArityRefinement
public import PaperLib.GroupTheory.Thompson.PrefixSubst

/-!
# Generalized Prefix-Substitution Homeomorphisms and Thompson's Groups $F_n \le T_n \le V_n$

This module constructs generalized prefix-substitution (tree-pair) homeomorphisms of the
$n$-ary Cantor space `ℕ → ι` over an arbitrary finite linearly ordered branching alphabet `ι`,
proves invariance of induced homeomorphisms, cyclic adjacency break counts
(`ThompsonGroupV.cyclicBreakCountEquiv`), and order equivalences (`ThompsonGroupV.IsOrderEquiv`)
under simultaneous caret splits and general tree refinements, defines the generalized Thompson
groups $F_n \le T_n \le V_n$ inside `(ℕ → ι) ≃ₜ (ℕ → ι)`, establishes alphabet-isomorphism
transport and the $n = 2$ identifications with `ThompsonGroupV`, `ThompsonGroupV.thompsonT`, and
`ThompsonGroupV.thompsonF`, and proves strictness $F_n < T_n < V_n$ for every nontrivial alphabet
(`2 ≤ Fintype.card ι`).

## References

* Xiaobing Sheng, *Quasi-isometric embeddings from the generalised Thompson's group $T_n$ to
  $T$*, arXiv:1803.00866 (2018) (source licensed under CC BY 4.0).
-/

public section

open Set Function Topology
open PaperLib (ArityTree)
open PaperLib.ArityTree
open scoped Finset

namespace ThompsonGroupVn

/-! ### 1. Tree-pair homeomorphisms on `ℕ → ι` -/

private lemma wordCylinder_inj {α : Type*} [Nontrivial α] {u v : List α}
    (h : PiNat.wordCylinder u = PiNat.wordCylinder v) : u = v :=
  (PiNat.wordCylinder_subset_wordCylinder_iff.mp h.symm.subset).eq_of_length_le
    (PiNat.wordCylinder_subset_wordCylinder_iff.mp h.subset).length_le

section TreePairHomeomorph

variable {ι : Type*} [LinearOrder ι] [Fintype ι] [TopologicalSpace ι] [DiscreteTopology ι]

private lemma continuous_prependWord_leafIdx (D R : ArityTree ι)
    (f : Fin D.numLeaves → Fin R.numLeaves) :
    Continuous fun x ↦ PiNat.prependWord (R.leafAddr (f (D.leafIdx x))) (D.leafTail x) :=
  continuous_iff_continuousAt.mpr fun x ↦ by
    let i := D.leafIdx x
    refine ((PiNat.continuous_prependWord (R.leafAddr (f i))).comp
      D.continuous_leafTail).continuousAt.congr ?_
    filter_upwards [(PiNat.isOpen_wordCylinder (D.leafAddr i)).mem_nhds
      (D.mem_wordCylinder_leafAddr_leafIdx x)] with y hy
    change PiNat.prependWord (R.leafAddr (f i)) (D.leafTail y) = _
    rw [(D.mem_wordCylinder_leafAddr_iff i y).mp hy]

/-- The prefix-substitution self-homeomorphism of `ℕ → ι` associated to a domain tree
`D : ArityTree ι`, a range tree `R : ArityTree ι`, and a leaf bijection
`σ : Fin D.numLeaves ≃ Fin R.numLeaves`: on each leaf cone `PiNat.wordCylinder (D.leafAddr i)`,
it replaces the prefix `D.leafAddr i` with `R.leafAddr (σ i)` while preserving the tail. -/
def treePairHomeomorph (D R : ArityTree ι)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) : (ℕ → ι) ≃ₜ (ℕ → ι) where
  toFun x := PiNat.prependWord (R.leafAddr (σ (D.leafIdx x))) (D.leafTail x)
  invFun y := PiNat.prependWord (D.leafAddr (σ.symm (R.leafIdx y))) (R.leafTail y)
  left_inv x := by simp
  right_inv y := by simp
  continuous_toFun := continuous_prependWord_leafIdx D R σ
  continuous_invFun := continuous_prependWord_leafIdx R D σ.symm

/-- Definitional expansion of the underlying map of `ThompsonGroupVn.treePairHomeomorph`. -/
theorem treePairHomeomorph_def (D R : ArityTree ι) (σ : Fin D.numLeaves ≃ Fin R.numLeaves) :
    (treePairHomeomorph D R σ : (ℕ → ι) → (ℕ → ι)) =
      fun x ↦ PiNat.prependWord (R.leafAddr (σ (D.leafIdx x))) (D.leafTail x) := by rfl

/-- Evaluation formula for `ThompsonGroupVn.treePairHomeomorph`. -/
theorem treePairHomeomorph_apply (D R : ArityTree ι) (σ : Fin D.numLeaves ≃ Fin R.numLeaves)
    (x : ℕ → ι) :
    treePairHomeomorph D R σ x =
      PiNat.prependWord (R.leafAddr (σ (D.leafIdx x))) (D.leafTail x) := by rfl

/-- On sequences beginning with `D.leafAddr i`, `treePairHomeomorph D R σ` substitutes the prefix
`R.leafAddr (σ i)` and preserves the infinite tail `w`. -/
@[simp, grind =] theorem treePairHomeomorph_prependWord (D R : ArityTree ι)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (i : Fin D.numLeaves) (w : ℕ → ι) :
    treePairHomeomorph D R σ (PiNat.prependWord (D.leafAddr i) w) =
      PiNat.prependWord (R.leafAddr (σ i)) w := by simp [treePairHomeomorph_apply]

/-- `treePairHomeomorph D R σ` maps each domain leaf cone `PiNat.wordCylinder (D.leafAddr i)`
onto the range leaf cone `PiNat.wordCylinder (R.leafAddr (σ i))`. -/
theorem image_treePairHomeomorph_wordCylinder (D R : ArityTree ι)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (i : Fin D.numLeaves) :
    treePairHomeomorph D R σ '' PiNat.wordCylinder (D.leafAddr i) =
      PiNat.wordCylinder (R.leafAddr (σ i)) := by
  rw [← PiNat.range_prependWord, ← PiNat.range_prependWord, ← Set.range_comp]
  exact congrArg Set.range (funext (treePairHomeomorph_prependWord D R σ i))

/-- Inverse of `treePairHomeomorph D R σ` as a `Homeomorph`. -/
@[simp] theorem symm_treePairHomeomorph (D R : ArityTree ι)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) :
    (treePairHomeomorph D R σ).symm = treePairHomeomorph R D σ.symm := by rfl

/-- Inverse of `treePairHomeomorph D R σ` in the homeomorphism group. -/
@[simp] theorem inv_treePairHomeomorph (D R : ArityTree ι)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) :
    (treePairHomeomorph D R σ)⁻¹ = treePairHomeomorph R D σ.symm := by rfl

/-- Preimage of a range leaf cone under `treePairHomeomorph D R σ`. -/
theorem preimage_treePairHomeomorph_wordCylinder (D R : ArityTree ι)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (j : Fin R.numLeaves) :
    treePairHomeomorph D R σ ⁻¹' PiNat.wordCylinder (R.leafAddr j) =
      PiNat.wordCylinder (D.leafAddr (σ.symm j)) := by
  rw [← Homeomorph.image_symm, symm_treePairHomeomorph, image_treePairHomeomorph_wordCylinder]

/-- Identity tree pair yields `1 : (ℕ → ι) ≃ₜ (ℕ → ι)`. -/
@[simp] theorem treePairHomeomorph_refl (D : ArityTree ι) :
    treePairHomeomorph D D (Equiv.refl _) = 1 := by
  ext x; simp [treePairHomeomorph_apply, Homeomorph.one_apply]

/-- Composition of two tree-pair homeomorphisms sharing an intermediate tree `M` corresponds to
`σ.trans τ` in `(ℕ → ι) ≃ₜ (ℕ → ι)`. -/
theorem treePairHomeomorph_mul_same (D M R : ArityTree ι)
    (σ : Fin D.numLeaves ≃ Fin M.numLeaves) (τ : Fin M.numLeaves ≃ Fin R.numLeaves) :
    treePairHomeomorph M R τ * treePairHomeomorph D M σ =
      treePairHomeomorph D R (σ.trans τ) := by
  ext x; simp [Homeomorph.mul_apply, treePairHomeomorph_apply]

section NontrivialUniqueness

variable [Nontrivial ι]

/-- For nontrivial `ι`, equal `treePairHomeomorph` with shared domain tree `D` agree on every
range leaf address `R.leafAddr (σ i)`. -/
theorem leafAddr_eq_of_treePairHomeomorph_eq {D R₁ R₂ : ArityTree ι}
    {σ₁ : Fin D.numLeaves ≃ Fin R₁.numLeaves} {σ₂ : Fin D.numLeaves ≃ Fin R₂.numLeaves}
    (h : treePairHomeomorph D R₁ σ₁ = treePairHomeomorph D R₂ σ₂) (i : Fin D.numLeaves) :
    R₁.leafAddr (σ₁ i) = R₂.leafAddr (σ₂ i) := by
  apply wordCylinder_inj
  rw [← image_treePairHomeomorph_wordCylinder D R₁ σ₁ i,
    ← image_treePairHomeomorph_wordCylinder D R₂ σ₂ i, h]

/-- For nontrivial `ι`, equal `treePairHomeomorph` with shared domain tree `D` have identical
range trees `R₁ = R₂`. -/
theorem range_eq_of_treePairHomeomorph_eq {D R₁ R₂ : ArityTree ι}
    {σ₁ : Fin D.numLeaves ≃ Fin R₁.numLeaves} {σ₂ : Fin D.numLeaves ≃ Fin R₂.numLeaves}
    (h : treePairHomeomorph D R₁ σ₁ = treePairHomeomorph D R₂ σ₂) : R₁ = R₂ := by
  apply leaves_toFinset_injective
  ext u; simp only [List.mem_toFinset, mem_leaves_iff_exists_leafAddr]
  exact ⟨fun ⟨j₁, h₁⟩ ↦ ⟨σ₂ (σ₁.symm j₁),
      by simpa [h₁] using (leafAddr_eq_of_treePairHomeomorph_eq h (σ₁.symm j₁)).symm⟩,
    fun ⟨j₂, h₂⟩ ↦ ⟨σ₁ (σ₂.symm j₂),
      by simpa [h₂] using leafAddr_eq_of_treePairHomeomorph_eq h (σ₂.symm j₂)⟩⟩

/-- For nontrivial `ι`, equal-domain uniqueness of both range tree and leaf bijection for
`treePairHomeomorph`. -/
theorem treePairHomeomorph_eq_iff_same_domain {D R₁ R₂ : ArityTree ι}
    {σ₁ : Fin D.numLeaves ≃ Fin R₁.numLeaves} {σ₂ : Fin D.numLeaves ≃ Fin R₂.numLeaves} :
    treePairHomeomorph D R₁ σ₁ = treePairHomeomorph D R₂ σ₂ ↔ R₁ = R₂ ∧ HEq σ₁ σ₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hR, hσ⟩ ↦ by subst hR; cases eq_of_heq hσ; rfl⟩
  obtain rfl := range_eq_of_treePairHomeomorph_eq h
  exact ⟨rfl, heq_of_eq (Equiv.ext fun i ↦ R₁.leafAddr_injective
    (leafAddr_eq_of_treePairHomeomorph_eq h i))⟩

/-- For nontrivial `ι` and fixed `D, R`, `treePairHomeomorph D R` is injective. -/
theorem treePairHomeomorph_injective_right (D R : ArityTree ι) :
    Function.Injective (treePairHomeomorph D R) := fun _ _ h ↦
  eq_of_heq (treePairHomeomorph_eq_iff_same_domain.mp h).2

@[simp, grind =] theorem treePairHomeomorph_inj_right {D R : ArityTree ι}
    {σ₁ σ₂ : Fin D.numLeaves ≃ Fin R.numLeaves} :
    treePairHomeomorph D R σ₁ = treePairHomeomorph D R σ₂ ↔ σ₁ = σ₂ :=
  (treePairHomeomorph_injective_right D R).eq_iff

end NontrivialUniqueness

end TreePairHomeomorph

/-! ### 2. Caret-split lifting, cyclic break invariance, and confluence -/

section SplitAndRefinement

private lemma eq_of_fin_equiv {m n : ℕ} (σ : Fin m ≃ Fin n) : m = n := by
  simpa using Fintype.card_congr σ

section SplitEquivs

variable {ι : Type*} [LinearOrder ι] [Fintype ι] [Nonempty ι]

/-- Lift a leaf bijection `σ : Fin D.numLeaves ≃ Fin R.numLeaves` across a simultaneous single-leaf
caret split at `i : Fin D.numLeaves` and `σ i : Fin R.numLeaves`. -/
def splitLeafEquiv (D R : ArityTree ι) (σ : Fin D.numLeaves ≃ Fin R.numLeaves)
    (i : Fin D.numLeaves) : Fin (D.splitLeaf i).numLeaves ≃ Fin (R.splitLeaf (σ i)).numLeaves :=
  (D.splitLeafSumEquiv i).trans <|
    ((Equiv.subtypeEquiv σ (p := (· ≠ i)) (q := (· ≠ σ i))
      fun _ ↦ σ.injective.ne_iff.symm).sumCongr (Equiv.refl ι)).trans
      (R.splitLeafSumEquiv (σ i)).symm

private lemma splitLeafEquiv_symm_inl (D R : ArityTree ι)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (i k : Fin D.numLeaves) (hk : k ≠ i) :
    splitLeafEquiv D R σ i ((D.splitLeafSumEquiv i).symm (.inl ⟨k, hk⟩)) =
      (R.splitLeafSumEquiv (σ i)).symm (.inl ⟨σ k, σ.injective.ne hk⟩) := by
  simp [splitLeafEquiv]

private lemma splitLeafEquiv_symm_inr (D R : ArityTree ι)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (i : Fin D.numLeaves) (a : ι) :
    splitLeafEquiv D R σ i ((D.splitLeafSumEquiv i).symm (.inr a)) =
      (R.splitLeafSumEquiv (σ i)).symm (.inr a) := by
  simp [splitLeafEquiv]

private def splitPhi {t : ArityTree ι} (m k : Fin t.numLeaves) :
    Fin (t.splitLeaf m).numLeaves :=
  ⟨if k.val < m.val then k.val else k.val + (Fintype.card ι - 1), by
    rw [t.numLeaves_splitLeaf]; have := k.isLt; split_ifs <;> omega⟩

private def splitEta {t : ArityTree ι} (m k : Fin t.numLeaves) :
    Fin (t.splitLeaf m).numLeaves :=
  ⟨if k.val ≤ m.val then k.val else k.val + (Fintype.card ι - 1), by
    rw [t.numLeaves_splitLeaf]; have := k.isLt; split_ifs <;> omega⟩

private lemma branchOrderEquiv_minBranch :
    (branchOrderEquiv ι (minBranch ι) : ℕ) = 0 := by
  let r := branchOrderEquiv ι (minBranch ι)
  by_contra hr
  have h0 : 0 < r.val := Nat.pos_of_ne_zero hr
  have hlen : (orderedAlphabet ι).length = Fintype.card ι := length_orderedAlphabet ι
  have h0_lt : 0 < (orderedAlphabet ι).length := by rw [hlen]; exact Fintype.card_pos
  have hr_lt : r.val < (orderedAlphabet ι).length := by rw [hlen]; exact r.isLt
  have hlt : (orderedAlphabet ι)[0]'h0_lt < (orderedAlphabet ι)[r.val]'hr_lt :=
    List.pairwise_iff_getElem.mp (pairwise_orderedAlphabet ι) 0 r.val h0_lt hr_lt h0
  have hsymm : (orderedAlphabet ι)[r.val]'hr_lt = minBranch ι := by
    rw [← branchOrderEquiv_symm_apply]; exact Equiv.symm_apply_apply _ _
  rw [hsymm] at hlt
  exact not_lt_of_ge (minBranch_le _) hlt

private lemma branchOrderEquiv_maxBranch :
    (branchOrderEquiv ι (maxBranch ι) : ℕ) = Fintype.card ι - 1 := by
  let r := branchOrderEquiv ι (maxBranch ι)
  by_contra hr
  have hr_lt_sub : r.val < Fintype.card ι - 1 := by have := r.isLt; omega
  have hlen : (orderedAlphabet ι).length = Fintype.card ι := length_orderedAlphabet ι
  have hr_lt : r.val < (orderedAlphabet ι).length := by rw [hlen]; exact r.isLt
  have hlast : Fintype.card ι - 1 < (orderedAlphabet ι).length := by
    rw [hlen]; exact Nat.sub_lt Fintype.card_pos Nat.one_pos
  have hlt : (orderedAlphabet ι)[r.val]'hr_lt < (orderedAlphabet ι)[Fintype.card ι - 1]'hlast :=
    List.pairwise_iff_getElem.mp (pairwise_orderedAlphabet ι) r.val (Fintype.card ι - 1)
      hr_lt hlast hr_lt_sub
  have hsymm : (orderedAlphabet ι)[r.val]'hr_lt = maxBranch ι := by
    rw [← branchOrderEquiv_symm_apply]; exact Equiv.symm_apply_apply _ _
  rw [hsymm] at hlt
  exact not_lt_of_ge (le_maxBranch _) hlt

private lemma splitLeafSumEquiv_symm_inr_eq {t : ArityTree ι} (m : Fin t.numLeaves) (a : ι) :
    (t.splitLeafSumEquiv m).symm (.inr a) =
      ⟨m.val + (branchOrderEquiv ι a).val, by
        rw [t.numLeaves_splitLeaf]
        have := m.isLt; have := (branchOrderEquiv ι a).isLt; omega⟩ := by
  apply (t.splitLeaf m).leafAddr_injective
  rw [leafAddr_splitLeafSumEquiv_symm_inr, leafAddr_splitLeaf_mid]

private lemma splitPhi_eq_sumEquiv_symm_inl {t : ArityTree ι} {m k : Fin t.numLeaves}
    (hk : k ≠ m) : splitPhi m k = (t.splitLeafSumEquiv m).symm (.inl ⟨k, hk⟩) := by
  apply (t.splitLeaf m).leafAddr_injective
  rw [leafAddr_splitLeafSumEquiv_symm_inl]
  by_cases hlt : k.val < m.val
  · rw [leafAddr_splitLeaf_of_lt (by simp [splitPhi, hlt])]
    congr 1; apply Fin.ext; simp [splitPhi, hlt]
  · have hne : k.val ≠ m.val := Fin.val_ne_iff.mpr hk
    have hc := Fintype.card_pos (α := ι)
    have hge : m.val + Fintype.card ι ≤ (splitPhi m k).val := by
      dsimp [splitPhi]; rw [ite_eq_right hlt]; omega
    rw [leafAddr_splitLeaf_of_gt hge]
    congr 1; apply Fin.ext; dsimp [splitPhi]; rw [ite_eq_right hlt]; omega

private lemma splitPhi_self {t : ArityTree ι} (m : Fin t.numLeaves) :
    splitPhi m m = (t.splitLeafSumEquiv m).symm (.inr (maxBranch ι)) := by
  rw [splitLeafSumEquiv_symm_inr_eq]
  apply Fin.ext; dsimp [splitPhi]
  rw [ite_eq_right (lt_irrefl _), branchOrderEquiv_maxBranch]

private lemma splitEta_self {t : ArityTree ι} (m : Fin t.numLeaves) :
    splitEta m m = (t.splitLeafSumEquiv m).symm (.inr (minBranch ι)) := by
  rw [splitLeafSumEquiv_symm_inr_eq]
  apply Fin.ext; dsimp [splitEta]
  rw [ite_eq_left le_rfl, branchOrderEquiv_minBranch, add_zero]

private lemma splitEta_eq_splitPhi {t : ArityTree ι} {m k : Fin t.numLeaves} (hne : k ≠ m) :
    splitEta m k = splitPhi m k := by
  apply Fin.ext; dsimp [splitPhi, splitEta]
  have : k.val ≠ m.val := Fin.val_ne_iff.mpr hne; split_ifs <;> omega

private lemma splitPhi_injective {t : ArityTree ι} (m : Fin t.numLeaves) :
    Function.Injective (splitPhi m) := fun a b h ↦ by
  have hv := congrArg Fin.val h; dsimp [splitPhi] at hv; apply Fin.ext
  have := Fintype.card_pos (α := ι); split_ifs at hv <;> omega

private lemma splitEta_injective {t : ArityTree ι} (m : Fin t.numLeaves) :
    Function.Injective (splitEta m) := fun a b h ↦ by
  have hv := congrArg Fin.val h; dsimp [splitEta] at hv; apply Fin.ext
  have := Fintype.card_pos (α := ι); split_ifs at hv <;> omega

private lemma splitLeafEquiv_splitPhi (D R : ArityTree ι)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (i k : Fin D.numLeaves) :
    splitLeafEquiv D R σ i (splitPhi i k) = splitPhi (σ i) (σ k) := by
  rcases eq_or_ne k i with rfl | hne
  · rw [splitPhi_self, splitLeafEquiv_symm_inr, splitPhi_self]
  · rw [splitPhi_eq_sumEquiv_symm_inl hne, splitLeafEquiv_symm_inl,
      ← splitPhi_eq_sumEquiv_symm_inl (σ.injective.ne hne)]

private lemma splitLeafEquiv_splitEta (D R : ArityTree ι)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (i k : Fin D.numLeaves) :
    splitLeafEquiv D R σ i (splitEta i k) = splitEta (σ i) (σ k) := by
  rcases eq_or_ne k i with rfl | hne
  · rw [splitEta_self, splitLeafEquiv_symm_inr, splitEta_self]
  · rw [splitEta_eq_splitPhi hne, splitLeafEquiv_splitPhi,
      splitEta_eq_splitPhi (σ.injective.ne hne)]

private def finSucc {m : ℕ} (i : Fin m) : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ i.pos⟩

private lemma finSucc_splitPhi {t : ArityTree ι} (m k : Fin t.numLeaves) :
    finSucc (splitPhi m k) = splitEta m (finSucc k) := by
  apply Fin.ext; have hm := m.isLt; have hk := k.isLt
  have hc := Fintype.card_pos (α := ι)
  dsimp only [finSucc, splitPhi, splitEta]; rw [t.numLeaves_splitLeaf m]
  by_cases hlt : k.val < m.val
  · simp [hlt, show k.val + 1 ≤ m.val by omega,
      Nat.mod_eq_of_lt (show k.val + 1 < t.numLeaves by omega),
      Nat.mod_eq_of_lt (show k.val + 1 < t.numLeaves + (Fintype.card ι - 1) by omega)]
  · rcases eq_or_lt_of_le (show k.val + 1 ≤ t.numLeaves from hk) with hlast | hmid
    · have hmod1 : (k.val + 1) % t.numLeaves = 0 := by rw [hlast, Nat.mod_self]
      have hmod2 :
          (k.val + (Fintype.card ι - 1) + 1) % (t.numLeaves + (Fintype.card ι - 1)) = 0 := by
        rw [show k.val + (Fintype.card ι - 1) + 1 = t.numLeaves + (Fintype.card ι - 1) by omega,
          Nat.mod_self]
      simp [hlt, hmod1, hmod2]
    · simp [hlt, show ¬ k.val + 1 ≤ m.val by omega, Nat.mod_eq_of_lt hmid,
        Nat.mod_eq_of_lt (show k.val + (Fintype.card ι - 1) + 1 <
          t.numLeaves + (Fintype.card ι - 1) by omega)]
      omega

private lemma cyclicBreakCountEquiv_eq_card_finSucc {m n : ℕ} (σ : Fin m ≃ Fin n) :
    ThompsonGroupV.cyclicBreakCountEquiv σ = #{i : Fin m | σ (finSucc i) ≠ finSucc (σ i)} := by
  simp only [ThompsonGroupV.cyclicBreakCountEquiv_def, finSucc, ne_eq, Fin.ext_iff]

/-- Simultaneous caret splitting of leaf `i` in `D` and leaf `σ i` in `R` leaves the Cantor-space
homeomorphism `treePairHomeomorph D R σ` unchanged. -/
@[simp] theorem treePairHomeomorph_splitLeaf [TopologicalSpace ι] [DiscreteTopology ι]
    (D R : ArityTree ι) (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (i : Fin D.numLeaves) :
    treePairHomeomorph (D.splitLeaf i) (R.splitLeaf (σ i)) (splitLeafEquiv D R σ i) =
      treePairHomeomorph D R σ := by
  refine Homeomorph.ext fun x ↦ ?_
  rw [← (D.splitLeaf i).prependWord_leafAddr_leafTail x]
  generalize (D.splitLeaf i).leafIdx x = p; generalize (D.splitLeaf i).leafTail x = w
  rw [← (D.splitLeafSumEquiv i).symm_apply_apply p]
  rcases D.splitLeafSumEquiv i p with ⟨k, hk⟩ | a
  · rw [treePairHomeomorph_prependWord, splitLeafEquiv_symm_inl,
      leafAddr_splitLeafSumEquiv_symm_inl, leafAddr_splitLeafSumEquiv_symm_inl,
      treePairHomeomorph_prependWord]
  · rw [treePairHomeomorph_prependWord, splitLeafEquiv_symm_inr,
      leafAddr_splitLeafSumEquiv_symm_inr, leafAddr_splitLeafSumEquiv_symm_inr,
      PiNat.prependWord_append, PiNat.prependWord_append, treePairHomeomorph_prependWord]

/-- Simultaneous caret splitting of leaf `i` in `D` and leaf `σ i` in `R` preserves the cyclic
adjacency break count `ThompsonGroupV.cyclicBreakCountEquiv`. -/
@[simp] theorem cyclicBreakCountEquiv_splitLeafEquiv (D R : ArityTree ι)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (i : Fin D.numLeaves) :
    ThompsonGroupV.cyclicBreakCountEquiv (splitLeafEquiv D R σ i) =
      ThompsonGroupV.cyclicBreakCountEquiv σ := by
  rw [cyclicBreakCountEquiv_eq_card_finSucc, cyclicBreakCountEquiv_eq_card_finSucc]; symm
  refine Finset.card_bij (fun k _ ↦ splitPhi i k) (fun k hk ↦ ?_)
    (fun _ _ _ _ h ↦ splitPhi_injective i h) fun p hp ↦ ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rw [finSucc_splitPhi, splitLeafEquiv_splitEta, splitLeafEquiv_splitPhi, finSucc_splitPhi]
    exact (splitEta_injective (σ i)).ne hk
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hnotmid : ¬ (i.val ≤ p.val ∧ p.val < i.val + (Fintype.card ι - 1)) := by
      rintro ⟨hle, hlt⟩
      apply hp
      have hlenD := D.numLeaves_splitLeaf i
      have hp_mod : p.val + 1 < (D.splitLeaf i).numLeaves := by have := i.isLt; omega
      let r : ℕ := p.val - i.val
      have hr1 : r < Fintype.card ι := by omega
      have hr2 : r + 1 < Fintype.card ι := by omega
      let a₁ := (branchOrderEquiv ι).symm ⟨r, hr1⟩
      let a₂ := (branchOrderEquiv ι).symm ⟨r + 1, hr2⟩
      have hp_eq : p = (D.splitLeafSumEquiv i).symm (.inr a₁) := by
        rw [splitLeafSumEquiv_symm_inr_eq]; apply Fin.ext; dsimp [a₁]
        rw [Equiv.apply_symm_apply]; dsimp; omega
      have hsucc_eq : finSucc p = (D.splitLeafSumEquiv i).symm (.inr a₂) := by
        rw [splitLeafSumEquiv_symm_inr_eq]; apply Fin.ext; dsimp [finSucc, a₂]
        rw [Nat.mod_eq_of_lt hp_mod, Equiv.apply_symm_apply]; dsimp; omega
      rw [hsucc_eq, hp_eq, splitLeafEquiv_symm_inr, splitLeafEquiv_symm_inr,
        splitLeafSumEquiv_symm_inr_eq, splitLeafSumEquiv_symm_inr_eq]
      apply Fin.ext; dsimp [finSucc, a₁, a₂]
      have hlenR := R.numLeaves_splitLeaf (σ i)
      have hmod : (σ i).val + r + 1 < (R.splitLeaf (σ i)).numLeaves := by
        have := (σ i).isLt; omega
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Nat.mod_eq_of_lt hmod]; dsimp; omega
    have hex : ∃ k : Fin D.numLeaves, splitPhi i k = p := by
      by_cases hlt : p.val < i.val
      · exact ⟨⟨p.val, lt_trans hlt i.isLt⟩, Fin.ext (by simp [splitPhi, hlt])⟩
      · have hge : i.val + (Fintype.card ι - 1) ≤ p.val := by omega
        have hp2 := p.isLt.trans_eq (D.numLeaves_splitLeaf i)
        refine ⟨⟨p.val - (Fintype.card ι - 1), by omega⟩, Fin.ext ?_⟩
        dsimp [splitPhi]; rw [ite_eq_right (by omega)]; omega
    obtain ⟨k, rfl⟩ := hex
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, fun heq ↦ hp ?_⟩, rfl⟩
    rw [finSucc_splitPhi, splitLeafEquiv_splitEta, splitLeafEquiv_splitPhi, finSucc_splitPhi, heq]

/-- Simultaneous caret splitting preserves and reflects `ThompsonGroupV.IsCyclicEquiv`. -/
@[simp] theorem isCyclicEquiv_splitLeafEquiv_iff (D R : ArityTree ι)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (i : Fin D.numLeaves) :
    ThompsonGroupV.IsCyclicEquiv (splitLeafEquiv D R σ i) ↔ ThompsonGroupV.IsCyclicEquiv σ := by
  rw [← ThompsonGroupV.cyclicBreakCountEquiv_eq_zero_iff (D.splitLeaf i).numLeaves_pos,
    ← ThompsonGroupV.cyclicBreakCountEquiv_eq_zero_iff D.numLeaves_pos,
    cyclicBreakCountEquiv_splitLeafEquiv]

/-- Simultaneous caret splitting preserves and reflects `ThompsonGroupV.IsOrderEquiv`. -/
@[simp] theorem isOrderEquiv_splitLeafEquiv_iff (D R : ArityTree ι)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (i : Fin D.numLeaves) :
    ThompsonGroupV.IsOrderEquiv (splitLeafEquiv D R σ i) ↔ ThompsonGroupV.IsOrderEquiv σ := by
  rw [ThompsonGroupV.isOrderEquiv_iff, ThompsonGroupV.isOrderEquiv_iff]
  constructor
  · intro h k
    have hi_eq : (σ i).val = i.val := by
      have := h (splitEta i i); rw [splitLeafEquiv_splitEta] at this
      simpa [splitEta] using this
    have hk_eq : (splitPhi (σ i) (σ k) : ℕ) = (splitPhi i k : ℕ) := by
      rw [← splitLeafEquiv_splitPhi]; exact h (splitPhi i k)
    dsimp [splitPhi] at hk_eq; rw [hi_eq] at hk_eq
    have := Fintype.card_pos (α := ι); split_ifs at hk_eq <;> omega
  · intro h p
    rw [← (D.splitLeafSumEquiv i).symm_apply_apply p]
    rcases D.splitLeafSumEquiv i p with ⟨k, hk⟩ | a
    · rw [splitLeafEquiv_symm_inl, ← splitPhi_eq_sumEquiv_symm_inl hk,
        ← splitPhi_eq_sumEquiv_symm_inl (σ.injective.ne hk)]
      dsimp [splitPhi]; rw [h i, h k]
    · rw [splitLeafEquiv_symm_inr, splitLeafSumEquiv_symm_inr_eq, splitLeafSumEquiv_symm_inr_eq]
      dsimp; rw [h i]

/-- **General refinement lifting**: for every tree-pair triple `(D, R, σ)` and every refinement
`hDD' : ArityTree.IsRefinement D D'`, there exist a refinement `R'` of `R` and a lifted bijection
`σ' : Fin D'.numLeaves ≃ Fin R'.numLeaves` representing the same homeomorphism, with the same
cyclic break count, equivalent `IsOrderEquiv` property, and compatible leaf-address suffixes. -/
theorem exists_refinement_treePair [TopologicalSpace ι] [DiscreteTopology ι]
    {D D' : ArityTree ι} (R : ArityTree ι)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (hDD' : IsRefinement D D') :
    ∃ (R' : ArityTree ι) (_ : IsRefinement R R')
      (σ' : Fin D'.numLeaves ≃ Fin R'.numLeaves),
      treePairHomeomorph D' R' σ' = treePairHomeomorph D R σ ∧
      ThompsonGroupV.cyclicBreakCountEquiv σ' = ThompsonGroupV.cyclicBreakCountEquiv σ ∧
      (ThompsonGroupV.IsOrderEquiv σ' ↔ ThompsonGroupV.IsOrderEquiv σ) ∧
      ∀ (k : Fin D'.numLeaves) (i : Fin D.numLeaves) (u : List ι),
        D'.leafAddr k = D.leafAddr i ++ u → R'.leafAddr (σ' k) = R.leafAddr (σ i) ++ u := by
  have hstar := isRefinement_iff_splitStar.mp hDD'; clear hDD'
  induction hstar with
  | refl =>
    refine ⟨R, IsRefinement.refl R, σ, rfl, rfl, Iff.rfl, fun k i u hk ↦ ?_⟩
    obtain rfl : k = i := by
      by_contra hne
      exact (addrIncomparable_iff.mp (D.addrIncomparable_leafAddr_of_ne hne)).2 ⟨u, hk.symm⟩
    simp [List.append_right_eq_self.mp hk.symm]
  | @step D₂ hstar₂ m ih =>
    obtain ⟨R₂, hRR₂, σ₂, hhomeo, hcnt, hord, hsuff⟩ := ih
    refine ⟨R₂.splitLeaf (σ₂ m), hRR₂.trans (R₂.isRefinement_splitLeaf (σ₂ m)),
      splitLeafEquiv D₂ R₂ σ₂ m, (treePairHomeomorph_splitLeaf D₂ R₂ σ₂ m).trans hhomeo,
      (cyclicBreakCountEquiv_splitLeafEquiv D₂ R₂ σ₂ m).trans hcnt,
      (isOrderEquiv_splitLeafEquiv_iff D₂ R₂ σ₂ m).trans hord, fun p i u hp ↦ ?_⟩
    rw [← (D₂.splitLeafSumEquiv m).symm_apply_apply p] at hp ⊢
    generalize D₂.splitLeafSumEquiv m p = s at hp ⊢
    rcases s with ⟨k, hk⟩ | a
    · rw [leafAddr_splitLeafSumEquiv_symm_inl] at hp
      rw [splitLeafEquiv_symm_inl, leafAddr_splitLeafSumEquiv_symm_inl]; exact hsuff k i u hp
    · rw [leafAddr_splitLeafSumEquiv_symm_inr] at hp
      rw [splitLeafEquiv_symm_inr, leafAddr_splitLeafSumEquiv_symm_inr]
      have hD₂ : IsRefinement D D₂ := isRefinement_iff_splitStar.mpr hstar₂
      rw [isRefinement_iff] at hD₂
      obtain ⟨w₀, hw₀_mem, v, hv_eq⟩ := hD₂ _ (D₂.leafAddr_mem_leaves m)
      obtain ⟨i', rfl⟩ := mem_leaves_iff_exists_leafAddr.mp hw₀_mem
      have hcmp : D.leafAddr i' ++ (v ++ [a]) = D.leafAddr i ++ u := by
        rw [← List.append_assoc, hv_eq, hp]
      obtain rfl : i' = i := by
        by_contra hne
        exact (addrIncomparable_append_of_addrIncomparable
          (D.addrIncomparable_leafAddr_of_ne hne)).ne hcmp
      rw [← List.append_cancel_left hcmp, ← List.append_assoc, ← hsuff m i' v hv_eq.symm]

private lemma exists_common_mid_treePair [TopologicalSpace ι] [DiscreteTopology ι]
    (D₁ M₁ M₂ R₂ : ArityTree ι)
    (σ₁ : Fin D₁.numLeaves ≃ Fin M₁.numLeaves) (σ₂ : Fin M₂.numLeaves ≃ Fin R₂.numLeaves) :
    ∃ (D' R' : ArityTree ι)
      (σ₁' : Fin D'.numLeaves ≃ Fin (M₂.supTree M₁).numLeaves)
      (σ₂' : Fin (M₂.supTree M₁).numLeaves ≃ Fin R'.numLeaves),
      treePairHomeomorph D' (M₂.supTree M₁) σ₁' = treePairHomeomorph D₁ M₁ σ₁ ∧
      treePairHomeomorph (M₂.supTree M₁) R' σ₂' = treePairHomeomorph M₂ R₂ σ₂ ∧
      ThompsonGroupV.cyclicBreakCountEquiv σ₁' = ThompsonGroupV.cyclicBreakCountEquiv σ₁ ∧
      ThompsonGroupV.cyclicBreakCountEquiv σ₂' = ThompsonGroupV.cyclicBreakCountEquiv σ₂ ∧
      (ThompsonGroupV.IsOrderEquiv σ₁' ↔ ThompsonGroupV.IsOrderEquiv σ₁) ∧
      (ThompsonGroupV.IsOrderEquiv σ₂' ↔ ThompsonGroupV.IsOrderEquiv σ₂) := by
  obtain ⟨R', _, σ₂', h₂_hom, h₂_cnt, h₂_ord, _⟩ :=
    exists_refinement_treePair R₂ σ₂ (M₂.isRefinement_supTree_left M₁)
  obtain ⟨D', _, τ₁', h₁_inv_hom, h₁_inv_cnt, h₁_inv_ord, _⟩ :=
    exists_refinement_treePair D₁ σ₁.symm (M₂.isRefinement_supTree_right M₁)
  refine ⟨D', R', τ₁'.symm, σ₂', by simpa using congrArg Inv.inv h₁_inv_hom, h₂_hom, ?_, h₂_cnt,
    ?_, h₂_ord⟩
  · rw [ThompsonGroupV.cyclicBreakCountEquiv_symm, h₁_inv_cnt,
      ThompsonGroupV.cyclicBreakCountEquiv_symm]
  · rw [ThompsonGroupV.isOrderEquiv_symm_iff, h₁_inv_ord, ThompsonGroupV.isOrderEquiv_symm_iff]

section ConfluenceNontrivial

variable [TopologicalSpace ι] [DiscreteTopology ι] [Nontrivial ι]

private lemma exists_common_domain_eq {D₁ R₁ D₂ R₂ : ArityTree ι}
    {σ₁ : Fin D₁.numLeaves ≃ Fin R₁.numLeaves} {σ₂ : Fin D₂.numLeaves ≃ Fin R₂.numLeaves}
    (h : treePairHomeomorph D₁ R₁ σ₁ = treePairHomeomorph D₂ R₂ σ₂) :
    ∃ (R' : ArityTree ι) (σ' : Fin (D₁.supTree D₂).numLeaves ≃ Fin R'.numLeaves),
      ThompsonGroupV.cyclicBreakCountEquiv σ' = ThompsonGroupV.cyclicBreakCountEquiv σ₁ ∧
      ThompsonGroupV.cyclicBreakCountEquiv σ' = ThompsonGroupV.cyclicBreakCountEquiv σ₂ ∧
      (ThompsonGroupV.IsOrderEquiv σ' ↔ ThompsonGroupV.IsOrderEquiv σ₁) ∧
      (ThompsonGroupV.IsOrderEquiv σ' ↔ ThompsonGroupV.IsOrderEquiv σ₂) := by
  obtain ⟨R₁', _, σ₁', h₁_hom, h₁_cnt, h₁_ord, _⟩ :=
    exists_refinement_treePair R₁ σ₁ (D₁.isRefinement_supTree_left D₂)
  obtain ⟨R₂', _, σ₂', h₂_hom, h₂_cnt, h₂_ord, _⟩ :=
    exists_refinement_treePair R₂ σ₂ (D₁.isRefinement_supTree_right D₂)
  obtain ⟨rfl, hσ⟩ := treePairHomeomorph_eq_iff_same_domain.mp (h₁_hom.trans (h.trans h₂_hom.symm))
  obtain rfl := eq_of_heq hσ; exact ⟨R₁', σ₁', h₁_cnt, h₂_cnt, h₁_ord, h₂_ord⟩

/-- **Common-refinement confluence for cyclic break counts**: any two tree-pair triples over a
nontrivial alphabet defining the same homeomorphism have equal `cyclicBreakCountEquiv`. -/
theorem cyclicBreakCountEquiv_eq_of_treePairHomeomorph_eq {D₁ R₁ D₂ R₂ : ArityTree ι}
    {σ₁ : Fin D₁.numLeaves ≃ Fin R₁.numLeaves} {σ₂ : Fin D₂.numLeaves ≃ Fin R₂.numLeaves}
    (h : treePairHomeomorph D₁ R₁ σ₁ = treePairHomeomorph D₂ R₂ σ₂) :
    ThompsonGroupV.cyclicBreakCountEquiv σ₁ = ThompsonGroupV.cyclicBreakCountEquiv σ₂ := by
  obtain ⟨_, _, h₁, h₂, _, _⟩ := exists_common_domain_eq h; exact h₁.symm.trans h₂

/-- **Common-refinement confluence for cyclic shifts**: any two tree-pair triples over a nontrivial
alphabet defining the same homeomorphism agree on `IsCyclicEquiv`. -/
theorem isCyclicEquiv_iff_of_treePairHomeomorph_eq {D₁ R₁ D₂ R₂ : ArityTree ι}
    {σ₁ : Fin D₁.numLeaves ≃ Fin R₁.numLeaves} {σ₂ : Fin D₂.numLeaves ≃ Fin R₂.numLeaves}
    (h : treePairHomeomorph D₁ R₁ σ₁ = treePairHomeomorph D₂ R₂ σ₂) :
    ThompsonGroupV.IsCyclicEquiv σ₁ ↔ ThompsonGroupV.IsCyclicEquiv σ₂ := by
  rw [← ThompsonGroupV.cyclicBreakCountEquiv_eq_zero_iff D₁.numLeaves_pos,
    ← ThompsonGroupV.cyclicBreakCountEquiv_eq_zero_iff D₂.numLeaves_pos,
    cyclicBreakCountEquiv_eq_of_treePairHomeomorph_eq h]

/-- **Common-refinement confluence for order equivalences**: any two tree-pair triples over a
nontrivial alphabet defining the same homeomorphism agree on `IsOrderEquiv`. -/
theorem isOrderEquiv_iff_of_treePairHomeomorph_eq {D₁ R₁ D₂ R₂ : ArityTree ι}
    {σ₁ : Fin D₁.numLeaves ≃ Fin R₁.numLeaves} {σ₂ : Fin D₂.numLeaves ≃ Fin R₂.numLeaves}
    (h : treePairHomeomorph D₁ R₁ σ₁ = treePairHomeomorph D₂ R₂ σ₂) :
    ThompsonGroupV.IsOrderEquiv σ₁ ↔ ThompsonGroupV.IsOrderEquiv σ₂ := by
  obtain ⟨_, _, _, _, h₁, h₂⟩ := exists_common_domain_eq h; exact h₁.symm.trans h₂

end ConfluenceNontrivial

end SplitEquivs

end SplitAndRefinement

end ThompsonGroupVn

/-! ### 3. Generalized Thompson groups $V_n$, $T_n$, and $F_n$ -/

section SubgroupV

section SubgroupVDefs

variable (ι : Type*) [LinearOrder ι] [Fintype ι] [Nonempty ι]
  [TopologicalSpace ι] [DiscreteTopology ι]

/-- Generalized Thompson's group $V_n$, realized as the subgroup of `(ℕ → ι) ≃ₜ (ℕ → ι)`
consisting of all tree-pair prefix-substitution homeomorphisms
`ThompsonGroupVn.treePairHomeomorph D R σ`. -/
def thompsonVnSubgroup : Subgroup ((ℕ → ι) ≃ₜ (ℕ → ι)) where
  carrier := {f | ∃ (D R : ArityTree ι) (σ : Fin D.numLeaves ≃ Fin R.numLeaves),
    ThompsonGroupVn.treePairHomeomorph D R σ = f}
  one_mem' := ⟨.leaf, .leaf, Equiv.refl _, ThompsonGroupVn.treePairHomeomorph_refl .leaf⟩
  inv_mem' := by
    rintro _ ⟨D, R, σ, rfl⟩
    exact ⟨R, D, σ.symm, (ThompsonGroupVn.inv_treePairHomeomorph D R σ).symm⟩
  mul_mem' := by
    rintro _ _ ⟨M₂, R₂, σ₂, rfl⟩ ⟨D₁, M₁, σ₁, rfl⟩
    obtain ⟨D', R', σ₁', σ₂', h₁, h₂, _, _, _, _⟩ :=
      ThompsonGroupVn.exists_common_mid_treePair D₁ M₁ M₂ R₂ σ₁ σ₂
    exact ⟨D', R', σ₁'.trans σ₂', by rw [← ThompsonGroupVn.treePairHomeomorph_mul_same, h₁, h₂]⟩

/-- Generalized Thompson's group $V_n$ on `ℕ → ι`, realized as the carrier subtype of
`thompsonVnSubgroup ι`. -/
abbrev ThompsonGroupVn : Type _ := ↥(thompsonVnSubgroup ι)

end SubgroupVDefs

section SubgroupVLemmas

variable {ι : Type*} [LinearOrder ι] [Fintype ι] [Nonempty ι]
  [TopologicalSpace ι] [DiscreteTopology ι]

/-- Membership criterion in `thompsonVnSubgroup ι`. -/
@[simp, grind =] theorem mem_thompsonVnSubgroup_iff {f : (ℕ → ι) ≃ₜ (ℕ → ι)} :
    f ∈ thompsonVnSubgroup ι ↔ ∃ (D R : ArityTree ι) (σ : Fin D.numLeaves ≃ Fin R.numLeaves),
      ThompsonGroupVn.treePairHomeomorph D R σ = f := by rfl

/-- Every `ThompsonGroupVn.treePairHomeomorph D R σ` belongs to `thompsonVnSubgroup ι`. -/
theorem treePairHomeomorph_mem_thompsonVnSubgroup
    (D R : ArityTree ι) (σ : Fin D.numLeaves ≃ Fin R.numLeaves) :
    ThompsonGroupVn.treePairHomeomorph D R σ ∈ thompsonVnSubgroup ι := ⟨D, R, σ, rfl⟩

omit [TopologicalSpace ι] [DiscreteTopology ι] in
private lemma exists_tree_equiv_of_cone_partition {n : ℕ} (α : Fin n → List ι)
    (hcov : (⋃ i, PiNat.wordCylinder (α i)) = Set.univ)
    (hdisj : Pairwise fun i j ↦ Disjoint (PiNat.wordCylinder (α i)) (PiNat.wordCylinder (α j))) :
    ∃ (D : ArityTree ι) (e : Fin D.numLeaves ≃ Fin n), ∀ p, α (e p) = D.leafAddr p := by
  classical
  have hinj : Function.Injective α := fun i j hij ↦ by
    by_contra hne
    obtain ⟨x, hx⟩ := PiNat.wordCylinder_nonempty (α := ι) (α i)
    exact Set.disjoint_left.mp (hdisj hne) hx (hij ▸ hx)
  let S : Finset (List ι) := Finset.univ.image α
  have hS_inc : (S : Set (List ι)).Pairwise AddrIncomparable := by
    intro u hu v hv huv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact disjoint_wordCylinder_iff_addrIncomparable.mp (hdisj fun hij ↦ huv (congrArg α hij))
  obtain ⟨D, hD, _⟩ :=
    exists_unique_tree_of_cone_partition hS_inc (by simpa [S] using hcov)
  have hmem_S (p : Fin D.numLeaves) : ∃ i : Fin n, α i = D.leafAddr p := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hD ▸ List.mem_toFinset.mpr (D.leafAddr_mem_leaves p))
    exact ⟨i, hi⟩
  have hmem_D (i : Fin n) : ∃ p : Fin D.numLeaves, D.leafAddr p = α i :=
    mem_leaves_iff_exists_leafAddr.mp
      (List.mem_toFinset.mp (hD.symm ▸ Finset.mem_image_of_mem α (Finset.mem_univ i)))
  exact ⟨D, ⟨fun p ↦ (hmem_S p).choose, fun i ↦ (hmem_D i).choose,
    fun p ↦ D.leafAddr_injective ((hmem_D _).choose_spec.trans (hmem_S p).choose_spec),
    fun i ↦ hinj ((hmem_S _).choose_spec.trans (hmem_D i).choose_spec)⟩,
    fun p ↦ (hmem_S p).choose_spec⟩

/-- **Cone-partition characterization of $V_n$**: a homeomorphism `f : (ℕ → ι) ≃ₜ (ℕ → ι)` belongs
to `thompsonVnSubgroup ι` iff there exist finite clopen word-cone partitions `(α i)` and `(β i)`
of `ℕ → ι` on which `f` acts by prefix substitution. -/
theorem mem_thompsonVnSubgroup_iff_exists_cone_partition {f : (ℕ → ι) ≃ₜ (ℕ → ι)} :
    f ∈ thompsonVnSubgroup ι ↔
      ∃ (n : ℕ) (α β : Fin n → List ι),
        (⋃ i, PiNat.wordCylinder (α i)) = Set.univ ∧
        Pairwise (fun i j ↦ Disjoint (PiNat.wordCylinder (α i)) (PiNat.wordCylinder (α j))) ∧
        (⋃ i, PiNat.wordCylinder (β i)) = Set.univ ∧
        Pairwise (fun i j ↦ Disjoint (PiNat.wordCylinder (β i)) (PiNat.wordCylinder (β j))) ∧
        ∀ (i : Fin n) (w : ℕ → ι),
          f (PiNat.prependWord (α i) w) = PiNat.prependWord (β i) w := by
  constructor
  · rintro ⟨D, R, σ, rfl⟩
    refine ⟨D.numLeaves, D.leafAddr, fun i ↦ R.leafAddr (σ i),
      D.iUnion_wordCylinder_leafAddr, D.pairwise_disjoint_wordCylinder_leafAddr,
      Set.eq_univ_of_forall fun y ↦ Set.mem_iUnion.mpr
        ⟨σ.symm (R.leafIdx y), by simpa using R.mem_wordCylinder_leafAddr_leafIdx y⟩,
      fun _ _ hij ↦ R.pairwise_disjoint_wordCylinder_leafAddr (σ.injective.ne hij),
      ThompsonGroupVn.treePairHomeomorph_prependWord D R σ⟩
  · rintro ⟨n, α, β, hα_cov, hα_disj, hβ_cov, hβ_disj, hf⟩
    obtain ⟨D, eα, heα⟩ := exists_tree_equiv_of_cone_partition α hα_cov hα_disj
    obtain ⟨R, eβ, heβ⟩ := exists_tree_equiv_of_cone_partition β hβ_cov hβ_disj
    refine ⟨D, R, eα.trans eβ.symm, Homeomorph.ext fun x ↦ ?_⟩
    rw [← D.prependWord_leafAddr_leafTail x]
    generalize D.leafIdx x = p; generalize D.leafTail x = w
    rw [ThompsonGroupVn.treePairHomeomorph_prependWord, Equiv.trans_apply,
      ← heβ (eβ.symm (eα p)), eβ.apply_symm_apply, ← heα p, hf]

end SubgroupVLemmas

end SubgroupV

namespace ThompsonGroupVn

/-! ### 4. Tree-pair constructors, cyclic breaks, subgroups $T_n$ and $F_n$, and strictness -/

section Constructors

variable {ι : Type*} [LinearOrder ι] [Fintype ι] [Nonempty ι]
  [TopologicalSpace ι] [DiscreteTopology ι]

/-- Construct an element of `ThompsonGroupVn ι` from a domain tree `D`, a range tree `R`, and a
leaf bijection `σ : Fin D.numLeaves ≃ Fin R.numLeaves`. -/
def mkTreePair (D R : ArityTree ι)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) : ThompsonGroupVn ι :=
  ⟨treePairHomeomorph D R σ, D, R, σ, rfl⟩

/-- Underlying homeomorphism of `mkTreePair D R σ`. -/
@[simp, grind =] theorem coe_mkTreePair (D R : ArityTree ι)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) :
    (mkTreePair D R σ : (ℕ → ι) ≃ₜ (ℕ → ι)) = treePairHomeomorph D R σ := by rfl

/-- Action of `g : ThompsonGroupVn ι` on `x : ℕ → ι`. -/
theorem smul_def (g : ThompsonGroupVn ι) (x : ℕ → ι) :
    g • x = (g : (ℕ → ι) ≃ₜ (ℕ → ι)) x := by rfl

/-- Prefix substitution action of `mkTreePair D R σ` on `PiNat.prependWord (D.leafAddr i) w`. -/
@[simp, grind =] theorem mkTreePair_smul_prependWord (D R : ArityTree ι)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (i : Fin D.numLeaves) (w : ℕ → ι) :
    mkTreePair D R σ • PiNat.prependWord (D.leafAddr i) w =
      PiNat.prependWord (R.leafAddr (σ i)) w := treePairHomeomorph_prependWord D R σ i w

@[simp] theorem mkTreePair_refl (D : ArityTree ι) :
    mkTreePair D D (Equiv.refl _) = 1 := Subtype.ext (treePairHomeomorph_refl D)

@[simp] theorem mkTreePair_inv (D R : ArityTree ι) (σ : Fin D.numLeaves ≃ Fin R.numLeaves) :
    (mkTreePair D R σ)⁻¹ = mkTreePair R D σ.symm := Subtype.ext (inv_treePairHomeomorph D R σ)

/-- Multiplication of two elements of `ThompsonGroupVn ι` sharing a common intermediate tree
`M`. -/
theorem mkTreePair_mul_same (D M R : ArityTree ι)
    (σ : Fin D.numLeaves ≃ Fin M.numLeaves) (τ : Fin M.numLeaves ≃ Fin R.numLeaves) :
    mkTreePair M R τ * mkTreePair D M σ = mkTreePair D R (σ.trans τ) :=
  Subtype.ext (treePairHomeomorph_mul_same D M R σ τ)

@[simp] theorem mkTreePair_splitLeaf (D R : ArityTree ι)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (i : Fin D.numLeaves) :
    mkTreePair (D.splitLeaf i) (R.splitLeaf (σ i)) (splitLeafEquiv D R σ i) =
      mkTreePair D R σ := Subtype.ext (treePairHomeomorph_splitLeaf D R σ i)

/-- Every element of `ThompsonGroupVn ι` is represented by some tree-pair triple `(D, R, σ)`. -/
theorem exists_mkTreePair (g : ThompsonGroupVn ι) :
    ∃ (D R : ArityTree ι) (σ : Fin D.numLeaves ≃ Fin R.numLeaves), mkTreePair D R σ = g := by
  obtain ⟨D, R, σ, h⟩ := g.property; exact ⟨D, R, σ, Subtype.ext h⟩

/-- Equal-domain uniqueness of `mkTreePair` for nontrivial alphabets `ι`. -/
theorem mkTreePair_eq_iff_same_domain [Nontrivial ι] {D R₁ R₂ : ArityTree ι}
    {σ₁ : Fin D.numLeaves ≃ Fin R₁.numLeaves} {σ₂ : Fin D.numLeaves ≃ Fin R₂.numLeaves} :
    mkTreePair D R₁ σ₁ = mkTreePair D R₂ σ₂ ↔ R₁ = R₂ ∧ HEq σ₁ σ₂ := by
  rw [Subtype.ext_iff, coe_mkTreePair, coe_mkTreePair, treePairHomeomorph_eq_iff_same_domain]

@[simp, grind =] theorem mkTreePair_inj_right [Nontrivial ι] {D R : ArityTree ι}
    {σ₁ σ₂ : Fin D.numLeaves ≃ Fin R.numLeaves} :
    mkTreePair D R σ₁ = mkTreePair D R σ₂ ↔ σ₁ = σ₂ := by
  rw [Subtype.ext_iff, coe_mkTreePair, coe_mkTreePair, treePairHomeomorph_inj_right]

private lemma exists_common_mid_mkTreePair (D₁ M₁ M₂ R₂ : ArityTree ι)
    (σ₁ : Fin D₁.numLeaves ≃ Fin M₁.numLeaves) (σ₂ : Fin M₂.numLeaves ≃ Fin R₂.numLeaves) :
    ∃ (D' R' : ArityTree ι)
      (σ₁' : Fin D'.numLeaves ≃ Fin (M₂.supTree M₁).numLeaves)
      (σ₂' : Fin (M₂.supTree M₁).numLeaves ≃ Fin R'.numLeaves),
      mkTreePair M₂ R₂ σ₂ * mkTreePair D₁ M₁ σ₁ = mkTreePair D' R' (σ₁'.trans σ₂') ∧
      ThompsonGroupV.cyclicBreakCountEquiv σ₁' = ThompsonGroupV.cyclicBreakCountEquiv σ₁ ∧
      ThompsonGroupV.cyclicBreakCountEquiv σ₂' = ThompsonGroupV.cyclicBreakCountEquiv σ₂ ∧
      (ThompsonGroupV.IsCyclicEquiv σ₁' ↔ ThompsonGroupV.IsCyclicEquiv σ₁) ∧
      (ThompsonGroupV.IsCyclicEquiv σ₂' ↔ ThompsonGroupV.IsCyclicEquiv σ₂) ∧
      (ThompsonGroupV.IsOrderEquiv σ₁' ↔ ThompsonGroupV.IsOrderEquiv σ₁) ∧
      (ThompsonGroupV.IsOrderEquiv σ₂' ↔ ThompsonGroupV.IsOrderEquiv σ₂) := by
  obtain ⟨D', R', σ₁', σ₂', h₁, h₂, hc₁, hc₂, ho₁, ho₂⟩ :=
    exists_common_mid_treePair D₁ M₁ M₂ R₂ σ₁ σ₂
  refine ⟨D', R', σ₁', σ₂', Subtype.ext (by
    rw [Subgroup.coe_mul, coe_mkTreePair, coe_mkTreePair, coe_mkTreePair,
      ← treePairHomeomorph_mul_same, h₁, h₂]), hc₁, hc₂, ?_, ?_, ho₁, ho₂⟩
  · rw [← ThompsonGroupV.cyclicBreakCountEquiv_eq_zero_iff D'.numLeaves_pos, hc₁,
      ThompsonGroupV.cyclicBreakCountEquiv_eq_zero_iff D₁.numLeaves_pos]
  · rw [← ThompsonGroupV.cyclicBreakCountEquiv_eq_zero_iff (M₂.supTree M₁).numLeaves_pos, hc₂,
      ThompsonGroupV.cyclicBreakCountEquiv_eq_zero_iff M₂.numLeaves_pos]

end Constructors

section BreakAndSubgroups

variable (ι : Type*) [LinearOrder ι] [Fintype ι] [Nonempty ι]
  [TopologicalSpace ι] [DiscreteTopology ι]

/-- Generalized Thompson's circle group $T_n$, realized as the subgroup of `ThompsonGroupVn ι`
represented by tree-pair triples whose leaf bijection is a cyclic shift
(`ThompsonGroupV.IsCyclicEquiv`). -/
def thompsonTn : Subgroup (ThompsonGroupVn ι) where
  carrier := {g | ∃ (D R : ArityTree ι) (σ : Fin D.numLeaves ≃ Fin R.numLeaves),
    ThompsonGroupV.IsCyclicEquiv σ ∧ mkTreePair D R σ = g}
  one_mem' :=
    ⟨.leaf, .leaf, Equiv.refl _, ThompsonGroupV.isCyclicEquiv_refl _, mkTreePair_refl .leaf⟩
  inv_mem' := by
    rintro _ ⟨D, R, σ, hσ, rfl⟩; exact ⟨R, D, σ.symm, hσ.symm, (mkTreePair_inv D R σ).symm⟩
  mul_mem' := by
    rintro _ _ ⟨M₂, R₂, σ₂, hσ₂, rfl⟩ ⟨D₁, M₁, σ₁, hσ₁, rfl⟩
    obtain ⟨D', R', σ₁', σ₂', hmul, _, _, hcyc₁, hcyc₂, _, _⟩ :=
      exists_common_mid_mkTreePair D₁ M₁ M₂ R₂ σ₁ σ₂
    exact ⟨D', R', σ₁'.trans σ₂', (hcyc₁.mpr hσ₁).trans (hcyc₂.mpr hσ₂), hmul.symm⟩

/-- Generalized Thompson's group $F_n$, realized as the subgroup of `ThompsonGroupVn ι` represented
by tree-pair triples whose leaf bijection is order-preserving (`ThompsonGroupV.IsOrderEquiv`). -/
def thompsonFn : Subgroup (ThompsonGroupVn ι) where
  carrier := {g | ∃ (D R : ArityTree ι) (σ : Fin D.numLeaves ≃ Fin R.numLeaves),
    ThompsonGroupV.IsOrderEquiv σ ∧ mkTreePair D R σ = g}
  one_mem' :=
    ⟨.leaf, .leaf, Equiv.refl _, ThompsonGroupV.isOrderEquiv_refl _, mkTreePair_refl .leaf⟩
  inv_mem' := by
    rintro _ ⟨D, R, σ, hσ, rfl⟩; exact ⟨R, D, σ.symm, hσ.symm, (mkTreePair_inv D R σ).symm⟩
  mul_mem' := by
    rintro _ _ ⟨M₂, R₂, σ₂, hσ₂, rfl⟩ ⟨D₁, M₁, σ₁, hσ₁, rfl⟩
    obtain ⟨D', R', σ₁', σ₂', hmul, _, _, _, _, hord₁, hord₂⟩ :=
      exists_common_mid_mkTreePair D₁ M₁ M₂ R₂ σ₁ σ₂
    exact ⟨D', R', σ₁'.trans σ₂', (hord₁.mpr hσ₁).trans (hord₂.mpr hσ₂), hmul.symm⟩

/-- Subgroup inclusion $F_n \le T_n$ inside `ThompsonGroupVn ι`. -/
theorem thompsonFn_le_thompsonTn : thompsonFn ι ≤ thompsonTn ι := by
  rintro _ ⟨D, R, σ, hσ, rfl⟩; exact ⟨D, R, σ, hσ.isCyclicEquiv, rfl⟩

end BreakAndSubgroups

section NontrivialSubgroups

variable {ι : Type*} [LinearOrder ι] [Fintype ι] [Nonempty ι]
  [TopologicalSpace ι] [DiscreteTopology ι]

@[grind =] theorem mem_thompsonTn_iff {g : ThompsonGroupVn ι} :
    g ∈ thompsonTn ι ↔ ∃ (D R : ArityTree ι) (σ : Fin D.numLeaves ≃ Fin R.numLeaves),
      ThompsonGroupV.IsCyclicEquiv σ ∧ mkTreePair D R σ = g := by rfl

@[grind =] theorem mem_thompsonFn_iff {g : ThompsonGroupVn ι} :
    g ∈ thompsonFn ι ↔ ∃ (D R : ArityTree ι) (σ : Fin D.numLeaves ≃ Fin R.numLeaves),
      ThompsonGroupV.IsOrderEquiv σ ∧ mkTreePair D R σ = g := by rfl

/-- The well-defined cyclic adjacency break invariant `ThompsonGroupVn.cyclicBreakCount` on
`ThompsonGroupVn ι` for nontrivial alphabets `ι`. -/
noncomputable def cyclicBreakCount (g : ThompsonGroupVn ι) : ℕ :=
  ThompsonGroupV.cyclicBreakCountEquiv (exists_mkTreePair g).choose_spec.choose_spec.choose

/-- Definitional expansion of `ThompsonGroupVn.cyclicBreakCount`. -/
theorem cyclicBreakCount_def (g : ThompsonGroupVn ι) :
    cyclicBreakCount g =
      ThompsonGroupV.cyclicBreakCountEquiv
        (exists_mkTreePair g).choose_spec.choose_spec.choose := by rfl

section CyclicBreakAPI

variable [Nontrivial ι]

@[simp, grind =] theorem cyclicBreakCount_mkTreePair (D R : ArityTree ι)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) :
    cyclicBreakCount (mkTreePair D R σ) = ThompsonGroupV.cyclicBreakCountEquiv σ :=
  cyclicBreakCountEquiv_eq_of_treePairHomeomorph_eq <| congrArg Subtype.val
    (exists_mkTreePair (mkTreePair D R σ)).choose_spec.choose_spec.choose_spec

@[simp] theorem cyclicBreakCount_one : cyclicBreakCount (1 : ThompsonGroupVn ι) = 0 := by
  rw [← mkTreePair_refl .leaf, cyclicBreakCount_mkTreePair,
    ThompsonGroupV.cyclicBreakCountEquiv_refl]

@[simp] theorem cyclicBreakCount_inv (g : ThompsonGroupVn ι) :
    cyclicBreakCount g⁻¹ = cyclicBreakCount g := by
  obtain ⟨D, R, σ, rfl⟩ := exists_mkTreePair g
  rw [mkTreePair_inv, cyclicBreakCount_mkTreePair, cyclicBreakCount_mkTreePair,
    ThompsonGroupV.cyclicBreakCountEquiv_symm]

/-- **Spectral gap on $V_n$ (part 1)**: `cyclicBreakCount g ≠ 1` for every
`g : ThompsonGroupVn ι`. -/
theorem cyclicBreakCount_ne_one (g : ThompsonGroupVn ι) : cyclicBreakCount g ≠ 1 := by
  obtain ⟨D, R, σ, rfl⟩ := exists_mkTreePair g
  simpa using ThompsonGroupV.cyclicBreakCountEquiv_ne_one σ

/-- **Spectral gap on $V_n$ (part 2)**: `cyclicBreakCount g ≠ 2` for every
`g : ThompsonGroupVn ι`. -/
theorem cyclicBreakCount_ne_two (g : ThompsonGroupVn ι) : cyclicBreakCount g ≠ 2 := by
  obtain ⟨D, R, σ, rfl⟩ := exists_mkTreePair g
  simpa using ThompsonGroupV.cyclicBreakCountEquiv_ne_two σ

@[simp, grind =] theorem mkTreePair_mem_thompsonTn_iff {D R : ArityTree ι}
    {σ : Fin D.numLeaves ≃ Fin R.numLeaves} :
    mkTreePair D R σ ∈ thompsonTn ι ↔ ThompsonGroupV.IsCyclicEquiv σ :=
  ⟨fun ⟨_, _, _, hσ', heq⟩ ↦
    (isCyclicEquiv_iff_of_treePairHomeomorph_eq (congrArg Subtype.val heq)).mp hσ',
   fun hσ ↦ ⟨D, R, σ, hσ, rfl⟩⟩

@[simp, grind =] theorem mkTreePair_mem_thompsonFn_iff {D R : ArityTree ι}
    {σ : Fin D.numLeaves ≃ Fin R.numLeaves} :
    mkTreePair D R σ ∈ thompsonFn ι ↔ ThompsonGroupV.IsOrderEquiv σ :=
  ⟨fun ⟨_, _, _, hσ', heq⟩ ↦
    (isOrderEquiv_iff_of_treePairHomeomorph_eq (congrArg Subtype.val heq)).mp hσ',
   fun hσ ↦ ⟨D, R, σ, hσ, rfl⟩⟩

/-- An element `g : ThompsonGroupVn ι` belongs to `thompsonTn ι` iff `cyclicBreakCount g = 0`. -/
theorem mem_thompsonTn_iff_cyclicBreakCount_eq_zero {g : ThompsonGroupVn ι} :
    g ∈ thompsonTn ι ↔ cyclicBreakCount g = 0 := by
  obtain ⟨D, R, σ, rfl⟩ := exists_mkTreePair g
  rw [mkTreePair_mem_thompsonTn_iff, cyclicBreakCount_mkTreePair,
    ThompsonGroupV.cyclicBreakCountEquiv_eq_zero_iff D.numLeaves_pos]

/-- **Spectral gap characterization of $V_n \setminus T_n$**: `g ∉ thompsonTn ι` iff
`3 ≤ cyclicBreakCount g`. -/
theorem notMem_thompsonTn_iff_three_le_cyclicBreakCount {g : ThompsonGroupVn ι} :
    g ∉ thompsonTn ι ↔ 3 ≤ cyclicBreakCount g := by
  obtain ⟨D, R, σ, rfl⟩ := exists_mkTreePair g
  rw [mkTreePair_mem_thompsonTn_iff, cyclicBreakCount_mkTreePair,
    ThompsonGroupV.not_isCyclicEquiv_iff_three_le_cyclicBreakCountEquiv D.numLeaves_pos]

/-- Left multiplication by an element of `thompsonTn ι` preserves `cyclicBreakCount`. -/
theorem cyclicBreakCount_mul_left_of_mem_thompsonTn {t g : ThompsonGroupVn ι}
    (ht : t ∈ thompsonTn ι) : cyclicBreakCount (t * g) = cyclicBreakCount g := by
  obtain ⟨M₂, R₂, σ₂, hσ₂, rfl⟩ := ht; obtain ⟨D₁, M₁, σ₁, rfl⟩ := exists_mkTreePair g
  obtain ⟨D', R', σ₁', σ₂', hmul, hcnt₁, _, _, hcyc₂, _, _⟩ :=
    exists_common_mid_mkTreePair D₁ M₁ M₂ R₂ σ₁ σ₂
  rw [hmul, cyclicBreakCount_mkTreePair, cyclicBreakCount_mkTreePair,
    ThompsonGroupV.cyclicBreakCountEquiv_trans_of_isCyclicEquiv_right σ₁' (hcyc₂.mpr hσ₂), hcnt₁]

/-- Right multiplication by an element of `thompsonTn ι` preserves `cyclicBreakCount`. -/
theorem cyclicBreakCount_mul_right_of_mem_thompsonTn {g t : ThompsonGroupVn ι}
    (ht : t ∈ thompsonTn ι) : cyclicBreakCount (g * t) = cyclicBreakCount g := by
  rw [← cyclicBreakCount_inv (g * t), mul_inv_rev,
    cyclicBreakCount_mul_left_of_mem_thompsonTn ((thompsonTn ι).inv_mem ht), cyclicBreakCount_inv]

/-- Two-sided $T_n$-bi-invariance of `cyclicBreakCount` on `ThompsonGroupVn ι`. -/
theorem cyclicBreakCount_mul_left_right_of_mem_thompsonTn {t₁ g t₂ : ThompsonGroupVn ι}
    (ht₁ : t₁ ∈ thompsonTn ι) (ht₂ : t₂ ∈ thompsonTn ι) :
    cyclicBreakCount (t₁ * g * t₂) = cyclicBreakCount g := by
  rw [cyclicBreakCount_mul_right_of_mem_thompsonTn ht₂,
    cyclicBreakCount_mul_left_of_mem_thompsonTn ht₁]

omit [Fintype ι] [Nonempty ι] [TopologicalSpace ι] [DiscreteTopology ι] [Nontrivial ι] in
private lemma toLex_prependWord_lt_iff (w : List ι) (u v : ℕ → ι) :
    toLex (PiNat.prependWord w u) < toLex (PiNat.prependWord w v) ↔ toLex u < toLex v := by
  change Pi.Lex (· < ·) (· < ·) (PiNat.prependWord w u) (PiNat.prependWord w v) ↔
    Pi.Lex (· < ·) (· < ·) u v
  constructor
  · rintro ⟨k, h_eq, h_lt⟩
    rcases lt_or_ge k w.length with hkw | hkw
    · rw [PiNat.prependWord_apply_of_lt hkw, PiNat.prependWord_apply_of_lt hkw] at h_lt
      exact False.elim (lt_irrefl _ h_lt)
    · refine ⟨k - w.length, fun j hj ↦ by simpa using h_eq (w.length + j) (by omega), ?_⟩
      rw [(Nat.add_sub_of_le hkw).symm] at h_lt; simpa using h_lt
  · rintro ⟨m, h_eq, h_lt⟩
    refine ⟨w.length + m, fun j hj ↦ ?_, by simpa using h_lt⟩
    rcases lt_or_ge j w.length with hjw | hjw
    · rw [PiNat.prependWord_apply_of_lt hjw, PiNat.prependWord_apply_of_lt hjw]
    · rw [PiNat.prependWord_apply_of_le hjw, PiNat.prependWord_apply_of_le hjw]
      exact h_eq (j - w.length) (by omega)

/-- **Lexicographic order characterization of $F_n$**
($F_n = V_n \cap \mathrm{Aut}(\iota^{\mathbb{N}}, \le_{\mathrm{lex}})$): an element
`g : ThompsonGroupVn ι` belongs to `thompsonFn ι` iff its action on `ℕ → ι` is strictly monotone
under `toLex`. -/
theorem mem_thompsonFn_iff_strictMono_toLex {g : ThompsonGroupVn ι} :
    g ∈ thompsonFn ι ↔ ∀ x y : ℕ → ι, toLex x < toLex y → toLex (g • x) < toLex (g • y) := by
  obtain ⟨D, R, σ, rfl⟩ := exists_mkTreePair g
  rw [mkTreePair_mem_thompsonFn_iff, ThompsonGroupV.isOrderEquiv_iff_strictMono]
  constructor
  · intro hmono x y hxy
    let i := D.leafIdx x; let j := D.leafIdx y
    rcases lt_trichotomy i j with hij | heq | hji
    · have hgx : mkTreePair D R σ • x ∈ PiNat.wordCylinder (R.leafAddr (σ i)) := by
        rw [← D.prependWord_leafAddr_leafTail x, mkTreePair_smul_prependWord]
        exact PiNat.prependWord_mem_wordCylinder _ _
      have hgy : mkTreePair D R σ • y ∈ PiNat.wordCylinder (R.leafAddr (σ j)) := by
        rw [← D.prependWord_leafAddr_leafTail y, mkTreePair_smul_prependWord]
        exact PiNat.prependWord_mem_wordCylinder _ _
      exact addrLt_iff_forall_mem_wordCylinder_toLex_lt.mp
        (R.addrLt_leafAddr_iff.mpr (hmono hij)) _ hgx _ hgy
    · rw [← D.prependWord_leafAddr_leafTail x, ← D.prependWord_leafAddr_leafTail y] at hxy ⊢
      change toLex (PiNat.prependWord (D.leafAddr i) (D.leafTail x)) <
        toLex (PiNat.prependWord (D.leafAddr j) (D.leafTail y)) at hxy
      rw [heq, toLex_prependWord_lt_iff] at hxy
      change toLex (mkTreePair D R σ • PiNat.prependWord (D.leafAddr i) (D.leafTail x)) <
        toLex (mkTreePair D R σ • PiNat.prependWord (D.leafAddr j) (D.leafTail y))
      rwa [heq, mkTreePair_smul_prependWord, mkTreePair_smul_prependWord, toLex_prependWord_lt_iff]
    · exact False.elim <| lt_asymm hxy <| addrLt_iff_forall_mem_wordCylinder_toLex_lt.mp
        (D.addrLt_leafAddr_iff.mpr hji) y (D.mem_wordCylinder_leafAddr_leafIdx y)
        x (D.mem_wordCylinder_leafAddr_leafIdx x)
  · intro hlex i j hij
    let z : ℕ → ι := fun _ ↦ minBranch ι
    have hgxy := hlex _ _ <| addrLt_iff_forall_mem_wordCylinder_toLex_lt.mp
      (D.addrLt_leafAddr_iff.mpr hij) _ (PiNat.prependWord_mem_wordCylinder _ z) _
      (PiNat.prependWord_mem_wordCylinder _ z)
    rw [mkTreePair_smul_prependWord, mkTreePair_smul_prependWord] at hgxy
    rcases lt_trichotomy (σ i) (σ j) with hlt | heq | hgt
    · exact hlt
    · rw [heq] at hgxy; exact False.elim (lt_irrefl _ hgxy)
    · exact False.elim <| lt_asymm hgxy <| addrLt_iff_forall_mem_wordCylinder_toLex_lt.mp
        (R.addrLt_leafAddr_iff.mpr hgt) _ (PiNat.prependWord_mem_wordCylinder _ z)
        _ (PiNat.prependWord_mem_wordCylinder _ z)

/-- Strict subgroup inclusion $F_n < T_n$ inside `ThompsonGroupVn ι` for nontrivial `ι`. -/
theorem thompsonFn_lt_thompsonTn : thompsonFn ι < thompsonTn ι := by
  let N := (corolla : ArityTree ι).numLeaves
  have hN : 2 ≤ N := by
    change 2 ≤ (corolla : ArityTree ι).numLeaves
    rw [numLeaves_corolla]; exact Fintype.one_lt_card
  let rot : Fin N ≃ Fin N :=
    { toFun := fun i ↦ ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩
      invFun := fun j ↦ ⟨(j.val + (N - 1)) % N, Nat.mod_lt _ (by omega)⟩
      left_inv := fun i ↦ Fin.ext (by
        have hi := i.isLt; dsimp only; rw [Nat.mod_add_mod, add_assoc,
          show 1 + (N - 1) = N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi])
      right_inv := fun j ↦ Fin.ext (by
        have hj := j.isLt; dsimp only; rw [Nat.mod_add_mod, add_assoc,
          show N - 1 + 1 = N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]) }
  let g := mkTreePair (corolla : ArityTree ι) corolla rot
  have hgT : g ∈ thompsonTn ι :=
    mkTreePair_mem_thompsonTn_iff.mpr (ThompsonGroupV.isCyclicEquiv_iff.mpr ⟨1, fun i ↦ by rfl⟩)
  have hgF : g ∉ thompsonFn ι := by
    rw [mkTreePair_mem_thompsonFn_iff, ThompsonGroupV.isOrderEquiv_iff]
    intro h; have h0 := h ⟨0, by omega⟩
    dsimp [rot] at h0; rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
  exact lt_of_le_not_ge (thompsonFn_le_thompsonTn ι) fun hle ↦ hgF (hle hgT)

/-- Strict subgroup inclusion $T_n < V_n$ (`thompsonTn ι < ⊤`) for nontrivial `ι`. -/
theorem thompsonTn_lt_top : thompsonTn ι < ⊤ := by
  have hc0 : 0 < (corolla : ArityTree ι).numLeaves := by
    rw [numLeaves_corolla]; exact Fintype.card_pos
  let t : ArityTree ι := (corolla : ArityTree ι).splitLeaf ⟨0, hc0⟩
  have ht3 : 3 ≤ t.numLeaves := by
    dsimp [t]; rw [numLeaves_splitLeaf, numLeaves_corolla]
    have hc : 2 ≤ Fintype.card ι := Fintype.one_lt_card; omega
  let i₀ : Fin t.numLeaves := ⟨0, by omega⟩
  let i₁ : Fin t.numLeaves := ⟨1, by omega⟩
  let g := mkTreePair t t (Equiv.swap i₀ i₁)
  have hg_not_cyc : ¬ ThompsonGroupV.IsCyclicEquiv (Equiv.swap i₀ i₁) := by
    rw [ThompsonGroupV.isCyclicEquiv_iff]; rintro ⟨k, hk⟩
    have hk0 := hk i₀; have hk1 := hk i₁; have hk2 := hk ⟨2, by omega⟩
    have h1' : (Equiv.swap i₀ i₁ i₀ : ℕ) = 1 := by simp [i₀, i₁]
    have h0' : (Equiv.swap i₀ i₁ i₁ : ℕ) = 0 := by simp [i₀, i₁]
    have h2' : (Equiv.swap i₀ i₁ ⟨2, by omega⟩ : ℕ) = 2 := by
      rw [Equiv.swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff, i₀, i₁]
    rw [h1'] at hk0; rw [h0'] at hk1; rw [h2'] at hk2
    have hlt : k % t.numLeaves < t.numLeaves := Nat.mod_lt k (by omega)
    have hmod0 : (0 + k) % t.numLeaves = k % t.numLeaves := by simp
    rw [hmod0] at hk0
    have hk_eq : k % t.numLeaves = 1 := hk0.symm
    have hmod1 : (1 + k) % t.numLeaves = (1 + k % t.numLeaves) % t.numLeaves := by
      simp [Nat.add_mod]
    rw [hmod1, hk_eq] at hk1
    rw [Nat.mod_eq_of_lt (by omega)] at hk1; omega
  have hgT : g ∉ thompsonTn ι := by
    simpa [g, mkTreePair_mem_thompsonTn_iff] using hg_not_cyc
  exact lt_top_iff_ne_top.mpr fun htop ↦ hgT (htop ▸ Subgroup.mem_top g)

end CyclicBreakAPI

end NontrivialSubgroups

/-! ### 5. Alphabet-isomorphism transport and $n = 2$ identifications -/

section AlphabetEquivs

private lemma mapEquiv_leafAddr {ι₁ ι₂ : Type*} [LinearOrder ι₁] [Fintype ι₁]
    [LinearOrder ι₂] [Fintype ι₂] (e : ι₁ ≃o ι₂) (t : ArityTree ι₁) :
    (mapEquiv e.toEquiv t).leaves = t.leaves.map (List.map e) := by
  have hord : orderedAlphabet ι₂ = (orderedAlphabet ι₁).map e := by
    refine List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ absurd h₁ (lt_asymm h₂))
      (pairwise_orderedAlphabet ι₂)
      (List.pairwise_map.mpr ((pairwise_orderedAlphabet ι₁).imp fun h ↦ e.strictMono h)) ?_
    refine List.perm_of_nodup_nodup_toFinset_eq (nodup_orderedAlphabet ι₂)
      ((nodup_orderedAlphabet ι₁).map e.injective) ?_
    ext b; simp [mem_orderedAlphabet, e.surjective b]
  induction t with
  | leaf => simp [mapEquiv_leaf]
  | node c ih =>
    rw [mapEquiv_node, leaves_node, hord, List.flatMap_map, leaves_node, List.map_flatMap]
    refine congrArg List.flatten (List.map_congr_left fun a _ ↦ ?_)
    simp only [Function.comp_def, List.map_map]
    have hsymm : e.toEquiv.symm (e a) = a := e.symm_apply_apply a
    change List.map (fun x ↦ e a :: x)
      ((mapEquiv e.toEquiv) (c (e.toEquiv.symm (e a)))).leaves =
      List.map (fun x ↦ List.map (⇑e) (a :: x)) (c a).leaves
    rw [hsymm, ih a, List.map_map]
    rfl

private lemma mapEquiv_leafAddr_apply {ι₁ ι₂ : Type*} [LinearOrder ι₁] [Fintype ι₁]
    [LinearOrder ι₂] [Fintype ι₂] (e : ι₁ ≃o ι₂) (t : ArityTree ι₁) (i : Fin t.numLeaves) :
    (mapEquiv e.toEquiv t).leafAddr (i.cast (numLeaves_mapEquiv e.toEquiv t).symm) =
      (t.leafAddr i).map e := by
  simp [leafAddr_def, mapEquiv_leafAddr]

private lemma mapEquiv_symm_cancel {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (t : ArityTree ι₂) :
    mapEquiv e (mapEquiv e.symm t) = t := by
  induction t with
  | leaf => simp [mapEquiv_leaf]
  | node c ih =>
    rw [mapEquiv_node, mapEquiv_node]
    congr 1; ext a
    have ha : e.symm.symm (e.symm a) = a := e.apply_symm_apply a
    exact (congrArg (fun b ↦ mapEquiv e (mapEquiv e.symm (c b))) ha).trans (ih a)

private lemma mkTreePair_eq_of_eq {ι : Type*} [LinearOrder ι] [Fintype ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] {D₁ D₂ R₁ R₂ : ArityTree ι}
    (hD : D₁ = D₂) (hR : R₁ = R₂)
    {σ₁ : Fin D₁.numLeaves ≃ Fin R₁.numLeaves} {σ₂ : Fin D₂.numLeaves ≃ Fin R₂.numLeaves}
    (hσ : ∀ i : Fin D₁.numLeaves, (σ₁ i : ℕ) = (σ₂ (i.cast (by rw [hD])) : ℕ)) :
    mkTreePair D₁ R₁ σ₁ = mkTreePair D₂ R₂ σ₂ := by
  subst hD; subst hR
  congr 1; apply Equiv.ext; intro i; apply Fin.ext; exact hσ i

private lemma homeomorph_piCongrRight_prependWord {ι₁ ι₂ : Type*} (f : ι₁ → ι₂)
    (w : List ι₁) (x : ℕ → ι₁) :
    (fun n ↦ f (PiNat.prependWord w x n)) =
      PiNat.prependWord (w.map f) (fun n ↦ f (x n)) := by
  ext n; rcases lt_or_ge n w.length with hn | hn
  · have hnw : n < (w.map f).length := by simpa using hn
    simp [PiNat.prependWord_apply_of_lt hn, PiNat.prependWord_apply_of_lt hnw]
  · have hnw : (w.map f).length ≤ n := by simpa using hn
    simp [PiNat.prependWord_apply_of_le hn, PiNat.prependWord_apply_of_le hnw]

/-- An order isomorphism `e : ι₁ ≃o ι₂` of finite discrete alphabets induces a group isomorphism
`ThompsonGroupVn ι₁ ≃* ThompsonGroupVn ι₂` compatible with `mkTreePair`, `thompsonTn`, and
`thompsonFn`. -/
def alphabetCongr {ι₁ ι₂ : Type*} [LinearOrder ι₁] [Fintype ι₁] [Nonempty ι₁]
    [TopologicalSpace ι₁] [DiscreteTopology ι₁]
    [LinearOrder ι₂] [Fintype ι₂] [Nonempty ι₂]
    [TopologicalSpace ι₂] [DiscreteTopology ι₂]
    (e : ι₁ ≃o ι₂) : ThompsonGroupVn ι₁ ≃* ThompsonGroupVn ι₂ :=
  let he : (ℕ → ι₁) ≃ₜ (ℕ → ι₂) :=
    { toFun := fun x n ↦ e (x n)
      invFun := fun y n ↦ e.symm (y n)
      left_inv := fun x ↦ funext fun n ↦ e.symm_apply_apply (x n)
      right_inv := fun y ↦ funext fun n ↦ e.apply_symm_apply (y n)
      continuous_toFun :=
        continuous_pi fun n ↦ continuous_of_discreteTopology.comp (continuous_apply n)
      continuous_invFun :=
        continuous_pi fun n ↦ continuous_of_discreteTopology.comp (continuous_apply n) }
  let conj : ((ℕ → ι₁) ≃ₜ (ℕ → ι₁)) ≃* ((ℕ → ι₂) ≃ₜ (ℕ → ι₂)) :=
    { toFun := fun f ↦ he.symm.trans (f.trans he)
      invFun := fun g ↦ he.trans (g.trans he.symm)
      left_inv := fun f ↦ Homeomorph.ext fun x ↦ by simp [he]
      right_inv := fun g ↦ Homeomorph.ext fun y ↦ by simp [he]
      map_mul' := fun f₁ f₂ ↦ Homeomorph.ext fun x ↦ by simp [Homeomorph.mul_apply] }
  (MulEquiv.subgroupMap conj (thompsonVnSubgroup ι₁)).trans <| MulEquiv.subgroupCongr <| by
    ext g; simp only [Subgroup.mem_map, mem_thompsonVnSubgroup_iff]
    constructor
    · rintro ⟨f, ⟨D, R, σ, rfl⟩, rfl⟩
      let σ' : Fin (mapEquiv e.toEquiv D).numLeaves ≃ Fin (mapEquiv e.toEquiv R).numLeaves :=
        (finCongr (numLeaves_mapEquiv e.toEquiv D)).trans <|
          σ.trans (finCongr (numLeaves_mapEquiv e.toEquiv R).symm)
      refine ⟨mapEquiv e.toEquiv D, mapEquiv e.toEquiv R, σ', Homeomorph.ext fun y ↦ ?_⟩
      let x : ℕ → ι₁ := he.symm y
      have hy : y = he x := (he.apply_symm_apply y).symm
      rw [hy, ← D.prependWord_leafAddr_leafTail x]
      generalize D.leafIdx x = i; generalize D.leafTail x = w
      change treePairHomeomorph (mapEquiv e.toEquiv D) (mapEquiv e.toEquiv R) σ'
          (he (PiNat.prependWord (D.leafAddr i) w)) =
        he (treePairHomeomorph D R σ (he.symm (he (PiNat.prependWord (D.leafAddr i) w))))
      rw [he.symm_apply_apply]
      have hlhs : (he (PiNat.prependWord (D.leafAddr i) w) : ℕ → ι₂) =
          PiNat.prependWord ((D.leafAddr i).map e) (fun n ↦ e (w n)) :=
        homeomorph_piCongrRight_prependWord (⇑e) _ _
      rw [hlhs, ← mapEquiv_leafAddr_apply e D i, treePairHomeomorph_prependWord,
        treePairHomeomorph_prependWord]
      have hσ' : σ' (i.cast (numLeaves_mapEquiv e.toEquiv D).symm) =
          (σ i).cast (numLeaves_mapEquiv e.toEquiv R).symm := rfl
      rw [hσ', mapEquiv_leafAddr_apply]
      exact (homeomorph_piCongrRight_prependWord (⇑e) _ _).symm
    · rintro ⟨D', R', τ, rfl⟩
      let einv := e.symm
      let σ : Fin (mapEquiv einv.toEquiv D').numLeaves ≃ Fin (mapEquiv einv.toEquiv R').numLeaves :=
        (finCongr (numLeaves_mapEquiv einv.toEquiv D')).trans <|
          τ.trans (finCongr (numLeaves_mapEquiv einv.toEquiv R').symm)
      refine ⟨treePairHomeomorph (mapEquiv einv.toEquiv D') (mapEquiv einv.toEquiv R') σ,
        ⟨mapEquiv einv.toEquiv D', mapEquiv einv.toEquiv R', σ, rfl⟩, Homeomorph.ext fun y ↦ ?_⟩
      rw [← D'.prependWord_leafAddr_leafTail y]
      generalize D'.leafIdx y = i; generalize D'.leafTail y = w
      change he (treePairHomeomorph (mapEquiv einv.toEquiv D') (mapEquiv einv.toEquiv R') σ
          (he.symm (PiNat.prependWord (D'.leafAddr i) w))) =
        treePairHomeomorph D' R' τ (PiNat.prependWord (D'.leafAddr i) w)
      have hy' : (he.symm (PiNat.prependWord (D'.leafAddr i) w) : ℕ → ι₁) =
          PiNat.prependWord ((D'.leafAddr i).map einv) (fun n ↦ einv (w n)) :=
        homeomorph_piCongrRight_prependWord (⇑einv) _ _
      rw [hy', ← mapEquiv_leafAddr_apply einv D' i, treePairHomeomorph_prependWord,
        treePairHomeomorph_prependWord]
      have hσ : σ (i.cast (numLeaves_mapEquiv einv.toEquiv D').symm) =
          (τ i).cast (numLeaves_mapEquiv einv.toEquiv R').symm := rfl
      rw [hσ, mapEquiv_leafAddr_apply]
      change (fun n ↦ e (PiNat.prependWord ((R'.leafAddr (τ i)).map einv)
        (fun k ↦ einv (w k)) n)) = PiNat.prependWord (R'.leafAddr (τ i)) w
      rw [homeomorph_piCongrRight_prependWord (⇑e), List.map_map]
      have hcomp1 : (⇑e) ∘ (⇑einv) = id := funext fun b ↦ e.apply_symm_apply b
      have hcomp2 : (fun k ↦ e (einv (w k))) = w := funext fun k ↦ e.apply_symm_apply (w k)
      rw [hcomp1, List.map_id, hcomp2]

/-- Evaluating `alphabetCongr e` on `mkTreePair D R σ`. -/
@[simp] theorem alphabetCongr_mkTreePair {ι₁ ι₂ : Type*} [LinearOrder ι₁] [Fintype ι₁]
    [Nonempty ι₁] [TopologicalSpace ι₁] [DiscreteTopology ι₁]
    [LinearOrder ι₂] [Fintype ι₂] [Nonempty ι₂]
    [TopologicalSpace ι₂] [DiscreteTopology ι₂]
    (e : ι₁ ≃o ι₂) (D R : ArityTree ι₁) (σ : Fin D.numLeaves ≃ Fin R.numLeaves) :
    alphabetCongr e (mkTreePair D R σ) = mkTreePair (mapEquiv e.toEquiv D)
      (mapEquiv e.toEquiv R) ((finCongr (numLeaves_mapEquiv e.toEquiv D)).trans <|
        σ.trans (finCongr (numLeaves_mapEquiv e.toEquiv R).symm)) := by
  apply Subtype.ext; refine Homeomorph.ext fun y ↦ ?_
  let he : (ℕ → ι₁) → (ℕ → ι₂) := fun x n ↦ e (x n)
  let heinv : (ℕ → ι₂) → (ℕ → ι₁) := fun x n ↦ e.symm (x n)
  obtain ⟨x, rfl⟩ : ∃ x, he x = y := ⟨heinv y, funext fun n ↦ e.apply_symm_apply (y n)⟩
  rw [← D.prependWord_leafAddr_leafTail x]
  generalize D.leafIdx x = i; generalize D.leafTail x = w
  have hlhs : ((alphabetCongr e (mkTreePair D R σ) : ThompsonGroupVn ι₂) :
      (ℕ → ι₂) ≃ₜ (ℕ → ι₂)) (he (PiNat.prependWord (D.leafAddr i) w)) =
      he (treePairHomeomorph D R σ (heinv (he (PiNat.prependWord (D.leafAddr i) w)))) := by
    dsimp [alphabetCongr]; rfl
  rw [hlhs, coe_mkTreePair]
  have hcancel : heinv (he (PiNat.prependWord (D.leafAddr i) w)) =
      PiNat.prependWord (D.leafAddr i) w := funext fun n ↦ e.symm_apply_apply _
  rw [hcancel, treePairHomeomorph_prependWord]
  change (fun n ↦ e (PiNat.prependWord (R.leafAddr (σ i)) w n)) =
    treePairHomeomorph (mapEquiv e.toEquiv D) (mapEquiv e.toEquiv R) _
      (fun n ↦ e (PiNat.prependWord (D.leafAddr i) w n))
  rw [homeomorph_piCongrRight_prependWord (⇑e), homeomorph_piCongrRight_prependWord (⇑e),
    ← mapEquiv_leafAddr_apply e D i, treePairHomeomorph_prependWord]
  have hcast : ((finCongr (numLeaves_mapEquiv e.toEquiv D)).trans <|
      σ.trans (finCongr (numLeaves_mapEquiv e.toEquiv R).symm))
      (i.cast (numLeaves_mapEquiv e.toEquiv D).symm) =
      (σ i).cast (numLeaves_mapEquiv e.toEquiv R).symm := rfl
  rw [hcast, mapEquiv_leafAddr_apply]

/-- `alphabetCongr e` maps `thompsonTn ι₁` onto `thompsonTn ι₂`. -/
@[simp] theorem map_thompsonTn_alphabetCongr {ι₁ ι₂ : Type*} [LinearOrder ι₁] [Fintype ι₁]
    [Nonempty ι₁] [TopologicalSpace ι₁] [DiscreteTopology ι₁]
    [LinearOrder ι₂] [Fintype ι₂] [Nonempty ι₂]
    [TopologicalSpace ι₂] [DiscreteTopology ι₂]
    (e : ι₁ ≃o ι₂) :
    Subgroup.map (alphabetCongr e : ThompsonGroupVn ι₁ →* ThompsonGroupVn ι₂) (thompsonTn ι₁) =
      thompsonTn ι₂ := by
  ext g; simp only [Subgroup.mem_map, MonoidHom.coe_ofClass]
  constructor
  · rintro ⟨f, ⟨D, R, σ, hσ, rfl⟩, rfl⟩
    rw [alphabetCongr_mkTreePair]
    refine ⟨_, _, _, ?_, rfl⟩
    rw [ThompsonGroupV.isCyclicEquiv_iff] at hσ ⊢
    obtain ⟨k, hk⟩ := hσ
    exact ⟨k, fun i ↦ by simpa using hk (i.cast (numLeaves_mapEquiv e.toEquiv D))⟩
  · rintro ⟨D', R', τ, hτ, rfl⟩
    let D := mapEquiv e.symm.toEquiv D'
    let R := mapEquiv e.symm.toEquiv R'
    let σ : Fin D.numLeaves ≃ Fin R.numLeaves :=
      (finCongr (numLeaves_mapEquiv e.symm.toEquiv D')).trans <|
        τ.trans (finCongr (numLeaves_mapEquiv e.symm.toEquiv R').symm)
    refine ⟨mkTreePair D R σ, ⟨D, R, σ, ?_, rfl⟩, ?_⟩
    · rw [ThompsonGroupV.isCyclicEquiv_iff] at hτ ⊢
      obtain ⟨k, hk⟩ := hτ
      refine ⟨k, fun i ↦ ?_⟩
      have hσ_app : (σ i : ℕ) = (τ (i.cast (numLeaves_mapEquiv e.symm.toEquiv D')) : ℕ) := rfl
      rw [hσ_app, hk, Fin.val_cast, numLeaves_mapEquiv e.symm.toEquiv R']
    · rw [alphabetCongr_mkTreePair]
      exact mkTreePair_eq_of_eq (mapEquiv_symm_cancel e.toEquiv D')
        (mapEquiv_symm_cancel e.toEquiv R') fun i ↦ rfl

/-- `alphabetCongr e` maps `thompsonFn ι₁` onto `thompsonFn ι₂`. -/
@[simp] theorem map_thompsonFn_alphabetCongr {ι₁ ι₂ : Type*} [LinearOrder ι₁] [Fintype ι₁]
    [Nonempty ι₁] [TopologicalSpace ι₁] [DiscreteTopology ι₁]
    [LinearOrder ι₂] [Fintype ι₂] [Nonempty ι₂]
    [TopologicalSpace ι₂] [DiscreteTopology ι₂]
    (e : ι₁ ≃o ι₂) :
    Subgroup.map (alphabetCongr e : ThompsonGroupVn ι₁ →* ThompsonGroupVn ι₂) (thompsonFn ι₁) =
      thompsonFn ι₂ := by
  ext g; simp only [Subgroup.mem_map, MonoidHom.coe_ofClass]
  constructor
  · rintro ⟨f, ⟨D, R, σ, hσ, rfl⟩, rfl⟩
    rw [alphabetCongr_mkTreePair]
    refine ⟨_, _, _, ?_, rfl⟩
    rw [ThompsonGroupV.isOrderEquiv_iff] at hσ ⊢
    intro i; simpa using hσ (i.cast (numLeaves_mapEquiv e.toEquiv D))
  · rintro ⟨D', R', τ, hτ, rfl⟩
    let D := mapEquiv e.symm.toEquiv D'
    let R := mapEquiv e.symm.toEquiv R'
    let σ : Fin D.numLeaves ≃ Fin R.numLeaves :=
      (finCongr (numLeaves_mapEquiv e.symm.toEquiv D')).trans <|
        τ.trans (finCongr (numLeaves_mapEquiv e.symm.toEquiv R').symm)
    refine ⟨mkTreePair D R σ, ⟨D, R, σ, ?_, rfl⟩, ?_⟩
    · rw [ThompsonGroupV.isOrderEquiv_iff] at hτ ⊢
      intro i
      have hσ_app : (σ i : ℕ) = (τ (i.cast (numLeaves_mapEquiv e.symm.toEquiv D')) : ℕ) := rfl
      rw [hσ_app, hτ, Fin.val_cast]
    · rw [alphabetCongr_mkTreePair]
      exact mkTreePair_eq_of_eq (mapEquiv_symm_cancel e.toEquiv D')
        (mapEquiv_symm_cancel e.toEquiv R') fun i ↦ rfl

/-- Canonical identification `ThompsonGroupVn Bool ≃* ThompsonGroupV` via
`ArityTree.boolEquivBinaryTree`. -/
def boolMulEquiv : ThompsonGroupVn Bool ≃* ThompsonGroupV :=
  MulEquiv.subgroupCongr <| by
    ext f; simp only [mem_thompsonVnSubgroup_iff, mem_thompsonVSubgroup_iff]
    constructor
    · rintro ⟨D, R, σ, rfl⟩
      refine ⟨boolEquivBinaryTree D, boolEquivBinaryTree R,
        (finCongr (numLeaves_boolEquivBinaryTree D)).trans <|
          σ.trans (finCongr (numLeaves_boolEquivBinaryTree R).symm), Homeomorph.ext fun x ↦ ?_⟩
      rw [← D.prependWord_leafAddr_leafTail x]
      generalize D.leafIdx x = i; generalize D.leafTail x = w
      rw [treePairHomeomorph_prependWord, ← leafAddr_boolEquivBinaryTree D i,
        ThompsonGroupV.treePairHomeomorph_prependWord]
      simp [leafAddr_boolEquivBinaryTree]
    · rintro ⟨D, R, σ, rfl⟩
      refine ⟨boolEquivBinaryTree.symm D, boolEquivBinaryTree.symm R,
        (finCongr (numLeaves_boolEquivBinaryTree_symm D)).trans <|
          σ.trans (finCongr (numLeaves_boolEquivBinaryTree_symm R).symm),
        Homeomorph.ext fun x ↦ ?_⟩
      rw [← D.prependWord_leafAddr_leafTail x]
      generalize D.leafIdx x = i; generalize D.leafTail x = w
      rw [ThompsonGroupV.treePairHomeomorph_prependWord, ← leafAddr_boolEquivBinaryTree_symm D i,
        treePairHomeomorph_prependWord]
      simp [leafAddr_boolEquivBinaryTree_symm]

@[simp] theorem boolMulEquiv_mkTreePair (D R : ArityTree Bool)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) :
    boolMulEquiv (mkTreePair D R σ) =
      ThompsonGroupV.mkTreePair (boolEquivBinaryTree D) (boolEquivBinaryTree R)
        ((finCongr (numLeaves_boolEquivBinaryTree D)).trans <|
          σ.trans (finCongr (numLeaves_boolEquivBinaryTree R).symm)) := by
  apply Subtype.ext; refine Homeomorph.ext fun x ↦ ?_
  rw [← D.prependWord_leafAddr_leafTail x]
  generalize D.leafIdx x = i; generalize D.leafTail x = w
  have hlhs : ((boolMulEquiv (mkTreePair D R σ) : ThompsonGroupV) : (ℕ → Bool) ≃ₜ (ℕ → Bool))
      (PiNat.prependWord (D.leafAddr i) w) =
      treePairHomeomorph D R σ (PiNat.prependWord (D.leafAddr i) w) := by
    dsimp [boolMulEquiv]; rfl
  rw [hlhs, treePairHomeomorph_prependWord, ← leafAddr_boolEquivBinaryTree D i,
    ThompsonGroupV.coe_mkTreePair, ThompsonGroupV.treePairHomeomorph_prependWord]
  simp [leafAddr_boolEquivBinaryTree]

@[simp] theorem mem_thompsonT_boolMulEquiv_iff {g : ThompsonGroupVn Bool} :
    boolMulEquiv g ∈ ThompsonGroupV.thompsonT ↔ g ∈ thompsonTn Bool := by
  obtain ⟨D, R, σ, rfl⟩ := exists_mkTreePair g
  rw [boolMulEquiv_mkTreePair, ThompsonGroupV.mkTreePair_mem_thompsonT_iff,
    mkTreePair_mem_thompsonTn_iff, ThompsonGroupV.isCyclicEquiv_iff,
    ThompsonGroupV.isCyclicEquiv_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, fun i ↦ by simpa using hk (i.cast (numLeaves_boolEquivBinaryTree D).symm)⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, fun i ↦ by simpa using hk (i.cast (numLeaves_boolEquivBinaryTree D))⟩

@[simp] theorem mem_thompsonF_boolMulEquiv_iff {g : ThompsonGroupVn Bool} :
    boolMulEquiv g ∈ ThompsonGroupV.thompsonF ↔ g ∈ thompsonFn Bool := by
  obtain ⟨D, R, σ, rfl⟩ := exists_mkTreePair g
  rw [boolMulEquiv_mkTreePair, ThompsonGroupV.mkTreePair_mem_thompsonF_iff,
    mkTreePair_mem_thompsonFn_iff, ThompsonGroupV.isOrderEquiv_iff,
    ThompsonGroupV.isOrderEquiv_iff]
  constructor
  · intro h i; simpa using h (i.cast (numLeaves_boolEquivBinaryTree D).symm)
  · intro h i; simpa using h (i.cast (numLeaves_boolEquivBinaryTree D))

/-- Order isomorphism `Fin 2 ≃o Bool` identifying `0 ↦ false` and `1 ↦ true`. -/
def finTwoOrderIsoBool : Fin 2 ≃o Bool where
  toFun i := decide (i = 1)
  invFun b := cond b 1 0
  left_inv i := by fin_cases i <;> rfl
  right_inv b := by cases b <;> rfl
  map_rel_iff' := @fun i j ↦ by fin_cases i <;> fin_cases j <;> decide

/-- Canonical group isomorphism `ThompsonGroupVn (Fin 2) ≃* ThompsonGroupV`. -/
def finTwoMulEquiv : ThompsonGroupVn (Fin 2) ≃* ThompsonGroupV :=
  (alphabetCongr finTwoOrderIsoBool).trans boolMulEquiv

/-- `finTwoMulEquiv` restricts to an isomorphism
`thompsonTn (Fin 2) ≃* ThompsonGroupV.thompsonT`. -/
@[simp] theorem mem_thompsonT_finTwoMulEquiv_iff {g : ThompsonGroupVn (Fin 2)} :
    finTwoMulEquiv g ∈ ThompsonGroupV.thompsonT ↔ g ∈ thompsonTn (Fin 2) := by
  dsimp [finTwoMulEquiv]
  rw [mem_thompsonT_boolMulEquiv_iff, ← map_thompsonTn_alphabetCongr finTwoOrderIsoBool,
    Subgroup.mem_map, MonoidHom.coe_ofClass]
  exact ⟨fun ⟨h, hh, heq⟩ ↦ (alphabetCongr finTwoOrderIsoBool).injective heq ▸ hh,
    fun hg ↦ ⟨g, hg, rfl⟩⟩

/-- `finTwoMulEquiv` restricts to an isomorphism
`thompsonFn (Fin 2) ≃* ThompsonGroupV.thompsonF`. -/
@[simp] theorem mem_thompsonF_finTwoMulEquiv_iff {g : ThompsonGroupVn (Fin 2)} :
    finTwoMulEquiv g ∈ ThompsonGroupV.thompsonF ↔ g ∈ thompsonFn (Fin 2) := by
  dsimp [finTwoMulEquiv]
  rw [mem_thompsonF_boolMulEquiv_iff, ← map_thompsonFn_alphabetCongr finTwoOrderIsoBool,
    Subgroup.mem_map, MonoidHom.coe_ofClass]
  exact ⟨fun ⟨h, hh, heq⟩ ↦ (alphabetCongr finTwoOrderIsoBool).injective heq ▸ hh,
    fun hg ↦ ⟨g, hg, rfl⟩⟩

end AlphabetEquivs

end ThompsonGroupVn
