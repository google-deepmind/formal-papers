module

public import PaperLib.GroupTheory.Thompson.ArityPrefixSubst

/-!
# Reduced Tree Pairs, Minimal Caret Count, and Caret-Replacement Embeddings

This module develops reduced tree-pair representatives, the minimal caret-count norm `numCarets`,
and caret-replacement embeddings `caretEmbed` for $F_n \le T_n \le V_n$ over finite linearly
ordered discrete alphabets:
1. **Reduced tree pairs and cone-affineness** (`IsConeAffine`, `InAffineSet`,
   `IsReducedTreePair`).
2. **Minimal caret count** (`numCarets`): zero characterization, inversion, and subadditivity.
3. **Caret replacement** (`ArityTree.replaceLeafEquiv`, `ArityTree.replaceCarets`,
   `ArityTree.replaceWord`).
4. **Graft invariance, embeddings, and right-vine lower bounds** (`ArityTree.graftAtLeafSumEquiv`,
   `graftAtLeafEquiv`, `mkTreePair_graftAtLeaf`, `caretEmbed`, `caretEmbed_thompsonTn`,
   `caretEmbed_thompsonFn`, `numCarets_caretEmbed_le`,
   `not_inAffineSet_replaceWord_caretEmbed_allRightTree`,
   `numCarets_le_numCarets_caretEmbed_allRightTree`).

## References

* Xiaobing Sheng, *Quasi-isometric embeddings from the generalised Thompson's group $T_n$ to
  $T$*, arXiv:1803.00866 (2018) (source licensed under CC BY 4.0).
-/

public section

open Set Function
open PaperLib (ArityTree)
open PaperLib.ArityTree
open scoped Finset

/-! ### 1. Reduced tree pairs and minimal caret count -/

namespace ThompsonGroupVn

private lemma eq_of_forall_prependWord_eq {α : Type*} [Nontrivial α] {u v : List α}
    (h : ∀ w : ℕ → α, PiNat.prependWord u w = PiNat.prependWord v w) : u = v := by
  have hc : PiNat.wordCylinder u = PiNat.wordCylinder v := by
    rw [← PiNat.range_prependWord, ← PiNat.range_prependWord]; exact congrArg Set.range (funext h)
  exact (PiNat.wordCylinder_subset_wordCylinder_iff.mp hc.symm.subset).eq_of_length_le
    (PiNat.wordCylinder_subset_wordCylinder_iff.mp hc.subset).length_le

private lemma equiv_fin_heq {m₁ m₂ n₁ n₂ : ℕ} {e₁ : Fin m₁ ≃ Fin n₁} {e₂ : Fin m₂ ≃ Fin n₂}
    (hm : m₁ = m₂) (hn : n₁ = n₂)
    (h : ∀ i : Fin m₁, (e₁ i : ℕ) = (e₂ (i.cast hm) : ℕ)) : HEq e₁ e₂ := by
  subst hm; subst hn; exact heq_of_eq (Equiv.ext fun i ↦ Fin.ext (h i))

private lemma equiv_fin_symm_heq {m₁ m₂ n₁ n₂ : ℕ} {e₁ : Fin m₁ ≃ Fin n₁}
    {e₂ : Fin m₂ ≃ Fin n₂} (hm : m₁ = m₂) (hn : n₁ = n₂) (h : HEq e₁ e₂) :
    HEq e₁.symm e₂.symm := by subst hm; subst hn; cases eq_of_heq h; rfl

private lemma subsingleton_tree_numLeaves_eq_one {α : Type*} [Fintype α] [Nonempty α]
    (h : ¬ Nontrivial α) (t : ArityTree α) : t.numLeaves = 1 := by
  have : Subsingleton α := not_nontrivial_iff_subsingleton.mp h
  have hc : Fintype.card α = 1 :=
    le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr ‹_›) Fintype.card_pos
  have ht := t.numLeaves_add_numInternal; rw [hc, one_mul] at ht; omega

private lemma isInternalPath_of_append_cons_mem_leaves {α : Type*} [LinearOrder α] [Fintype α]
    {t : ArityTree α} {u r : List α} {a : α} (h : (u ++ a :: r) ∈ t.leaves) :
    t.IsInternalPath u := by
  induction u generalizing t with
  | nil => cases t with | leaf => simp at h | node c => exact isInternalPath_node_nil c
  | cons b u ih =>
    rw [List.cons_append, cons_mem_leaves_iff] at h
    obtain ⟨c, rfl, hc⟩ := h; exact (isInternalPath_node_cons c b u).mpr (ih hc)

section AffineDefs
variable {ι : Type*} [LinearOrder ι] [Fintype ι] [Nonempty ι]
  [TopologicalSpace ι] [DiscreteTopology ι]

/-- `IsConeAffine g u v` holds when `g` maps cylinder `u` affinely onto `v`. -/
def IsConeAffine (g : ThompsonGroupVn ι) (u v : List ι) : Prop :=
  ∀ w : ℕ → ι, g • PiNat.prependWord u w = PiNat.prependWord v w

/-- Definitional expansion of `ThompsonGroupVn.IsConeAffine`. -/
theorem isConeAffine_def (g : ThompsonGroupVn ι) (u v : List ι) :
    IsConeAffine g u v = ∀ w : ℕ → ι, g • PiNat.prependWord u w = PiNat.prependWord v w := by rfl

/-- Logical equivalence unfolding `ThompsonGroupVn.IsConeAffine`. -/
@[grind =] theorem isConeAffine_iff {g : ThompsonGroupVn ι} {u v : List ι} :
    IsConeAffine g u v ↔ ∀ w : ℕ → ι, g • PiNat.prependWord u w = PiNat.prependWord v w := Iff.rfl

/-- `InAffineSet g u` asserts that `g` maps cone `u` affinely onto some cone `v`. -/
def InAffineSet (g : ThompsonGroupVn ι) (u : List ι) : Prop := ∃ v : List ι, IsConeAffine g u v

/-- Definitional expansion of `ThompsonGroupVn.InAffineSet`. -/
theorem inAffineSet_def (g : ThompsonGroupVn ι) (u : List ι) :
    InAffineSet g u = ∃ v : List ι, IsConeAffine g u v := by rfl

/-- Logical equivalence unfolding `ThompsonGroupVn.InAffineSet`. -/
@[grind =] theorem inAffineSet_iff {g : ThompsonGroupVn ι} {u : List ι} :
    InAffineSet g u ↔ ∃ v : List ι, IsConeAffine g u v := Iff.rfl

/-- Affine cones are closed under right concatenation of any finite suffix `s`. -/
theorem InAffineSet.append {g : ThompsonGroupVn ι} {u : List ι} (h : InAffineSet g u)
    (s : List ι) : InAffineSet g (u ++ s) := by
  obtain ⟨v, hv⟩ := h; refine ⟨v ++ s, fun w ↦ ?_⟩
  rw [PiNat.prependWord_append, hv (PiNat.prependWord s w), PiNat.prependWord_append]

private lemma inAffineSet_mkTreePair (D R : ArityTree ι)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (i : Fin D.numLeaves) :
    InAffineSet (mkTreePair D R σ) (D.leafAddr i) :=
  ⟨R.leafAddr (σ i), fun w ↦ mkTreePair_smul_prependWord D R σ i w⟩

private lemma mkTreePair_eq_one_of_leaf {D R : ArityTree ι} (hD : D = .leaf) (hR : R = .leaf)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) : mkTreePair D R σ = 1 := by
  subst hD; subst hR
  have hσ : σ = Equiv.refl _ := Equiv.ext fun i ↦ Fin.ext <| by
    have := lt_of_lt_of_eq i.isLt (numLeaves_leaf (ι := ι))
    have := lt_of_lt_of_eq (σ i).isLt (numLeaves_leaf (ι := ι))
    simp only [Equiv.refl_apply]; omega
  rw [hσ, mkTreePair_refl]
end AffineDefs

section ReducedPairDefs
variable {ι : Type*} [LinearOrder ι] [Fintype ι] [Nonempty ι]

/-- `(D, R, σ)` is reduced (`IsReducedTreePair`) if it does not arise from a smaller triple via
simultaneous single-leaf splitting. -/
def IsReducedTreePair (D R : ArityTree ι) (σ : Fin D.numLeaves ≃ Fin R.numLeaves) : Prop :=
  ∀ (D₀ R₀ : ArityTree ι) (σ₀ : Fin D₀.numLeaves ≃ Fin R₀.numLeaves) (i₀ : Fin D₀.numLeaves),
    ¬ (D = D₀.splitLeaf i₀ ∧ R = R₀.splitLeaf (σ₀ i₀) ∧ HEq σ (splitLeafEquiv D₀ R₀ σ₀ i₀))

/-- Definitional expansion of `ThompsonGroupVn.IsReducedTreePair`. -/
theorem isReducedTreePair_def (D R : ArityTree ι) (σ : Fin D.numLeaves ≃ Fin R.numLeaves) :
    IsReducedTreePair D R σ =
      ∀ (D₀ R₀ : ArityTree ι) (σ₀ : Fin D₀.numLeaves ≃ Fin R₀.numLeaves) (i₀ : Fin D₀.numLeaves),
        ¬ (D = D₀.splitLeaf i₀ ∧ R = R₀.splitLeaf (σ₀ i₀) ∧
          HEq σ (splitLeafEquiv D₀ R₀ σ₀ i₀)) := by rfl

/-- Logical equivalence unfolding `ThompsonGroupVn.IsReducedTreePair`. -/
@[grind =] theorem isReducedTreePair_iff {D R : ArityTree ι}
    {σ : Fin D.numLeaves ≃ Fin R.numLeaves} :
    IsReducedTreePair D R σ ↔
      ∀ (D₀ R₀ : ArityTree ι) (σ₀ : Fin D₀.numLeaves ≃ Fin R₀.numLeaves) (i₀ : Fin D₀.numLeaves),
        ¬ (D = D₀.splitLeaf i₀ ∧ R = R₀.splitLeaf (σ₀ i₀) ∧
          HEq σ (splitLeafEquiv D₀ R₀ σ₀ i₀)) := Iff.rfl

/-- The trivial leaf-pair triple `(.leaf, .leaf, Equiv.refl _)` is reduced. -/
theorem isReducedTreePair_leaf :
    IsReducedTreePair (.leaf : ArityTree ι) .leaf (Equiv.refl _) := by
  rintro D₀ _ _ i₀ ⟨hD, _, _⟩; have h := congrArg (ArityTree.numInternal (ι := ι)) hD; simp at h

private lemma splitLeafEquiv_symm_heq (D₀ R₀ : ArityTree ι)
    (σ₀ : Fin D₀.numLeaves ≃ Fin R₀.numLeaves) (i₀ : Fin D₀.numLeaves) :
    HEq (splitLeafEquiv D₀ R₀ σ₀ i₀).symm (splitLeafEquiv R₀ D₀ σ₀.symm (σ₀ i₀)) := by
  by_cases hnt : Nontrivial ι
  · have : Nontrivial ι := hnt
    let _ : TopologicalSpace ι := ⊥; have : DiscreteTopology ι := ⟨rfl⟩
    have hdom : treePairHomeomorph (R₀.splitLeaf (σ₀ i₀)) (D₀.splitLeaf i₀)
        (splitLeafEquiv D₀ R₀ σ₀ i₀).symm = treePairHomeomorph (R₀.splitLeaf (σ₀ i₀))
          (D₀.splitLeaf (σ₀.symm (σ₀ i₀))) (splitLeafEquiv R₀ D₀ σ₀.symm (σ₀ i₀)) := by
      rw [← inv_treePairHomeomorph, treePairHomeomorph_splitLeaf, inv_treePairHomeomorph,
        treePairHomeomorph_splitLeaf]
    exact (treePairHomeomorph_eq_iff_same_domain.mp hdom).2
  · have h1 := subsingleton_tree_numLeaves_eq_one hnt
    exact equiv_fin_heq ((h1 _).trans (h1 _).symm) ((h1 _).trans (h1 _).symm) fun i ↦ by
      have := lt_of_lt_of_eq ((splitLeafEquiv D₀ R₀ σ₀ i₀).symm i).isLt (h1 _)
      have := lt_of_lt_of_eq (splitLeafEquiv R₀ D₀ σ₀.symm (σ₀ i₀)
        (i.cast ((h1 _).trans (h1 _).symm))).isLt (h1 _); omega

/-- Symmetry of reducedness: if `(D, R, σ)` is reduced, then `(R, D, σ.symm)` is reduced. -/
theorem IsReducedTreePair.symm {D R : ArityTree ι}
    {σ : Fin D.numLeaves ≃ Fin R.numLeaves} (h : IsReducedTreePair D R σ) :
    IsReducedTreePair R D σ.symm := by
  rintro R₀ D₀ τ₀ j₀ ⟨hR, hD, hσ⟩; let i₀ := τ₀ j₀; let σ₀ := τ₀.symm
  have hR' := hR.trans (congrArg R₀.splitLeaf (τ₀.symm_apply_apply j₀).symm)
  exact h D₀ R₀ σ₀ i₀ ⟨hD, hR', (equiv_fin_symm_heq (congrArg (ArityTree.numLeaves (ι := ι)) hR)
    (congrArg (ArityTree.numLeaves (ι := ι)) hD) hσ).trans (splitLeafEquiv_symm_heq R₀ D₀ τ₀ j₀)⟩

private lemma isInternalPath_or_exists_leafAddr_prefix (t : ArityTree ι) (u : List ι) :
    t.IsInternalPath u ∨ ∃ j : Fin t.numLeaves, t.leafAddr j <+: u := by
  induction t generalizing u with
  | leaf => exact Or.inr ⟨⟨0, (.leaf : ArityTree ι).numLeaves_pos⟩,
      (leafAddr_leaf (ι := ι) _).symm ▸ List.nil_prefix⟩
  | node c ih => cases u with | nil => exact Or.inl (isInternalPath_node_nil c) | cons a u' =>
      rcases ih a u' with hin | ⟨j, hj⟩
      · exact Or.inl ((isInternalPath_node_cons c a u').mpr hin)
      · exact Or.inr ⟨(nodeLeafEquiv c).symm ⟨a, j⟩,
          (leafAddr_node_symm c a j).symm ▸ List.cons_prefix_cons.mpr ⟨rfl, hj⟩⟩

private lemma exists_splitLeaf_of_forall_append_mem_leaves {t : ArityTree ι} {u : List ι}
    (hu : ∀ a : ι, (u ++ [a]) ∈ t.leaves) :
    ∃ (t₀ : ArityTree ι) (i₀ : Fin t₀.numLeaves), t = t₀.splitLeaf i₀ ∧ t₀.leafAddr i₀ = u := by
  induction t generalizing u with
  | leaf =>
    obtain ⟨a⟩ := ‹Nonempty ι›; have hm := hu a
    rw [leaves_leaf, List.mem_singleton] at hm; cases u <;> simp at hm
  | node c ih => cases u with
    | nil =>
      refine ⟨.leaf, ⟨0, (.leaf : ArityTree ι).numLeaves_pos⟩, ?_, leafAddr_leaf _⟩
      rw [splitLeaf_def, graftAtLeaf_leaf, corolla_def]
      exact congrArg node (funext fun a ↦ by
        obtain ⟨c', hc', hn⟩ := cons_mem_leaves_iff.mp (hu a)
        obtain rfl := node_injective hc'; exact nil_mem_leaves_iff.mp hn)
    | cons b u' =>
      obtain ⟨t', j', hsplit, haddr⟩ := ih b fun a ↦ by
        have hua := hu a; rw [List.cons_append, cons_mem_leaves_iff] at hua
        obtain ⟨c', hc', hm⟩ := hua; obtain rfl := node_injective hc'; exact hm
      let c₀ := Function.update c b t'; have hcb : c₀ b = t' := Function.update_self b t' c
      let j₀ : Fin (c₀ b).numLeaves := j'.cast (congrArg ArityTree.numLeaves hcb.symm)
      have hcast : ∀ {s₁ s₂ : ArityTree ι} (h : s₁ = s₂) (k₁ : Fin s₁.numLeaves)
          (k₂ : Fin s₂.numLeaves), k₁.val = k₂.val → s₁.graftAtLeaf k₁ corolla =
            s₂.graftAtLeaf k₂ corolla ∧ s₁.leafAddr k₁ = s₂.leafAddr k₂ := by
        rintro s₁ _ rfl k₁ k₂ hk; cases Fin.ext hk; exact ⟨rfl, rfl⟩
      obtain ⟨hgraft, hlea⟩ := hcast hcb j₀ j' rfl
      rw [← splitLeaf_def t' j', ← hsplit] at hgraft; rw [haddr] at hlea
      refine ⟨node c₀, (nodeLeafEquiv c₀).symm ⟨b, j₀⟩, ?_, by rw [leafAddr_node_symm, hlea]⟩
      rw [splitLeaf_def, graftAtLeaf_node_symm, Function.update_idem, hgraft,
        Function.update_eq_self]

omit [Nonempty ι] in
private lemma subtreeAt?_append_mem_leaves {D : ArityTree ι} {p r : List ι} {sub : ArityTree ι}
    (hp : D.subtreeAt? p = some sub) (hr : r ∈ sub.leaves) : p ++ r ∈ D.leaves := by
  induction p generalizing D with
  | nil => simp only [subtreeAt?_nil, Option.some.injEq] at hp; subst hp; simpa using hr
  | cons b p' ih => cases D with | leaf => simp at hp | node d =>
      rw [subtreeAt?_node_cons] at hp; exact cons_mem_leaves_iff.mpr ⟨d, rfl, ih hp⟩

omit [Nonempty ι] in
private lemma forall_append_mem_leaves_of_isInternalPath_max {D : ArityTree ι} {u : List ι}
    (hu : D.IsInternalPath u) (hmax : ∀ a : ι, ¬ D.IsInternalPath (u ++ [a])) :
    ∀ a : ι, (u ++ [a]) ∈ D.leaves := fun a ↦ by
  obtain ⟨c, hc⟩ := isInternalPath_iff_exists_node.mp hu
  have hsub : D.subtreeAt? (u ++ [a]) = some (c a) := by
    rw [subtreeAt?_append, hc, Option.bind_some, subtreeAt?_node_cons, subtreeAt?_nil]
  have hca : c a = .leaf := by
    by_contra hne; obtain ⟨c', hc'⟩ : ∃ c', c a = .node c' := by
      cases h : c a with | leaf => exact False.elim (hne h) | node c' => exact ⟨c', rfl⟩
    exact hmax a (isInternalPath_iff_exists_node.mpr ⟨c', hsub.trans (congrArg some hc')⟩)
  exact subtreeAt?_append_mem_leaves hc
    (cons_mem_leaves_iff.mpr ⟨c, rfl, by rw [hca, leaves_leaf]; exact List.mem_singleton_self _⟩)
end ReducedPairDefs

section ReducedPairGroup
variable {ι : Type*} [LinearOrder ι] [Fintype ι] [Nonempty ι]
  [TopologicalSpace ι] [DiscreteTopology ι]

private lemma sum_inl_of_inr_eq {A B C : Type*} (e : (A ⊕ C) ≃ (B ⊕ C))
    (he : ∀ c, e (.inr c) = .inr c) (a : A) : ∃ b : B, e (.inl a) = .inl b := by
  cases h : e (.inl a) with
  | inl b => exact ⟨b, rfl⟩ | inr c => cases e.injective (h.trans (he c).symm)

private noncomputable def equivSubOfSumInr {A B C : Type*} (e : (A ⊕ C) ≃ (B ⊕ C))
    (he : ∀ c, e (.inr c) = .inr c) : A ≃ B where
  toFun a := (sum_inl_of_inr_eq e he a).choose
  invFun b := (sum_inl_of_inr_eq e.symm (fun c ↦ e.symm_apply_eq.mpr (he c).symm) b).choose
  left_inv a := Sum.inl.inj (e.injective (by
    rw [← (sum_inl_of_inr_eq e.symm (fun c ↦ e.symm_apply_eq.mpr (he c).symm) _).choose_spec,
      e.apply_symm_apply, (sum_inl_of_inr_eq e he a).choose_spec]))
  right_inv b := Sum.inl.inj (e.symm.injective (by
    rw [← (sum_inl_of_inr_eq e he _).choose_spec, e.symm_apply_apply,
      (sum_inl_of_inr_eq e.symm (fun c ↦ e.symm_apply_eq.mpr (he c).symm) b).choose_spec]))

/-- **Cone-affineness characterization of reduced tree pairs**: for nontrivial `ι`, `(D, R, σ)` is
reduced iff no internal path of `D` belongs to the affine set of `mkTreePair D R σ`. -/
theorem isReducedTreePair_iff_not_isInternalPath_inAffineSet [Nontrivial ι]
    {D R : ArityTree ι} {σ : Fin D.numLeaves ≃ Fin R.numLeaves} :
    IsReducedTreePair D R σ ↔
      ∀ u : List ι, D.IsInternalPath u → ¬ InAffineSet (mkTreePair D R σ) u := by
  classical
  constructor
  · intro hred u hu hin
    let S := D.internalPaths.filter fun p ↦ InAffineSet (mkTreePair D R σ) p
    obtain ⟨u₀, hu₀_mem, hu₀_max⟩ := Finset.exists_max_image S List.length
      ⟨u, Finset.mem_filter.mpr ⟨mem_internalPaths.mpr hu, hin⟩⟩
    obtain ⟨hu₀_int, hu₀_aff⟩ := Finset.mem_filter.mp hu₀_mem
    have hmax : ∀ a : ι, ¬ D.IsInternalPath (u₀ ++ [a]) := fun a ha ↦ by
      have hlen := hu₀_max (u₀ ++ [a])
        (Finset.mem_filter.mpr ⟨mem_internalPaths.mpr ha, hu₀_aff.append [a]⟩)
      simp only [List.length_append, List.length_singleton] at hlen; omega
    obtain ⟨D₀, i₀, hD_eq, hD₀_addr⟩ := exists_splitLeaf_of_forall_append_mem_leaves
      (forall_append_mem_leaves_of_isInternalPath_max (mem_internalPaths.mp hu₀_int) hmax)
    subst hD_eq; obtain ⟨v₀, hv₀⟩ := hu₀_aff
    have hinr_addr : ∀ a : ι,
        R.leafAddr (σ ((D₀.splitLeafSumEquiv i₀).symm (.inr a))) = v₀ ++ [a] := fun a ↦
      eq_of_forall_prependWord_eq fun w ↦ by
        rw [← mkTreePair_smul_prependWord (D₀.splitLeaf i₀) R σ _ w,
          D₀.leafAddr_splitLeafSumEquiv_symm_inr i₀ a, hD₀_addr,
          PiNat.prependWord_append, hv₀, PiNat.prependWord_append]
    obtain ⟨R₀, j₀, hR_eq, hR₀_addr⟩ :=
      exists_splitLeaf_of_forall_append_mem_leaves fun a ↦ hinr_addr a ▸ R.leafAddr_mem_leaves _
    subst hR_eq
    have hinr_eq : ∀ a : ι, σ ((D₀.splitLeafSumEquiv i₀).symm (.inr a)) =
        (R₀.splitLeafSumEquiv j₀).symm (.inr a) := fun a ↦
      (R₀.splitLeaf j₀).leafAddr_injective <| by
        rw [hinr_addr a, R₀.leafAddr_splitLeafSumEquiv_symm_inr j₀ a, hR₀_addr]
    let e := (D₀.splitLeafSumEquiv i₀).symm.trans (σ.trans (R₀.splitLeafSumEquiv j₀))
    let he : ∀ a : ι, e (.inr a) = .inr a := fun a ↦ by simp [e, hinr_eq a]
    let φ := equivSubOfSumInr e he
    let σ₀ : Fin D₀.numLeaves ≃ Fin R₀.numLeaves :=
      { toFun := fun k ↦ if hk : k = i₀ then j₀ else (φ ⟨k, hk⟩).val
        invFun := fun l ↦ if hl : l = j₀ then i₀ else (φ.symm ⟨l, hl⟩).val
        left_inv := fun k ↦ by by_cases hk : k = i₀ <;> simp [hk, (φ _).property]
        right_inv := fun l ↦ by by_cases hl : l = j₀ <;> simp [hl, (φ.symm _).property] }
    have hσ₀ : σ₀ i₀ = j₀ := by simp [σ₀]
    have hhom : treePairHomeomorph (D₀.splitLeaf i₀) (R₀.splitLeaf (σ₀ i₀))
        (splitLeafEquiv D₀ R₀ σ₀ i₀) =
        treePairHomeomorph (D₀.splitLeaf i₀) (R₀.splitLeaf j₀) σ := by
      rw [treePairHomeomorph_splitLeaf]; refine Homeomorph.ext fun x ↦ ?_
      rw [← (D₀.splitLeaf i₀).prependWord_leafAddr_leafTail x]
      generalize (D₀.splitLeaf i₀).leafIdx x = p; generalize (D₀.splitLeaf i₀).leafTail x = w
      rw [← (D₀.splitLeafSumEquiv i₀).symm_apply_apply p]
      rcases D₀.splitLeafSumEquiv i₀ p with ⟨k, hk⟩ | a
      · have h1 : σ ((D₀.splitLeafSumEquiv i₀).symm (.inl ⟨k, hk⟩)) =
            (R₀.splitLeafSumEquiv j₀).symm (.inl (φ ⟨k, hk⟩)) := by
          apply (R₀.splitLeafSumEquiv j₀).injective; rw [Equiv.apply_symm_apply]
          exact (sum_inl_of_inr_eq e he ⟨k, hk⟩).choose_spec
        rw [treePairHomeomorph_prependWord, D₀.leafAddr_splitLeafSumEquiv_symm_inl i₀ ⟨k, hk⟩,
          treePairHomeomorph_prependWord, h1, R₀.leafAddr_splitLeafSumEquiv_symm_inl j₀,
          show σ₀ k = (φ ⟨k, hk⟩).val by simp [σ₀, hk]]
      · rw [treePairHomeomorph_prependWord, D₀.leafAddr_splitLeafSumEquiv_symm_inr i₀ a,
          PiNat.prependWord_append, treePairHomeomorph_prependWord, ← PiNat.prependWord_append,
          hσ₀, hR₀_addr, hinr_addr a]
    obtain ⟨hR', hσ'⟩ := treePairHomeomorph_eq_iff_same_domain.mp hhom
    exact hred D₀ R₀ σ₀ i₀ ⟨rfl, hR'.symm, hσ'.symm⟩
  · rintro H D₀ R₀ σ₀ i₀ ⟨rfl, rfl, hσ⟩; cases eq_of_heq hσ; obtain ⟨a⟩ := ‹Nonempty ι›
    have hmem : (D₀.leafAddr i₀ ++ [a]) ∈ (D₀.splitLeaf i₀).leaves := by
      rw [← D₀.leafAddr_splitLeafSumEquiv_symm_inr i₀ a]
      exact (D₀.splitLeaf i₀).leafAddr_mem_leaves _
    refine H (D₀.leafAddr i₀) (isInternalPath_of_append_cons_mem_leaves hmem) ?_
    rw [mkTreePair_splitLeaf]; exact inAffineSet_mkTreePair D₀ R₀ σ₀ i₀

/-- Starting from `(D₀, R₀, σ₀)` representing `g`, there exists a reduced triple `(D, R, σ)`
representing `g` with `D.numInternal ≤ D₀.numInternal`, `IsRefinement D D₀`, and
`IsRefinement R R₀`. -/
theorem exists_reducedTreePair_le {g : ThompsonGroupVn ι} {D₀ R₀ : ArityTree ι}
    {σ₀ : Fin D₀.numLeaves ≃ Fin R₀.numLeaves} (hg : mkTreePair D₀ R₀ σ₀ = g) :
    ∃ (D R : ArityTree ι) (σ : Fin D.numLeaves ≃ Fin R.numLeaves),
      IsReducedTreePair D R σ ∧ mkTreePair D R σ = g ∧
      D.numInternal ≤ D₀.numInternal ∧ IsRefinement D D₀ ∧ IsRefinement R R₀ := by
  have h : ∀ (n : ℕ) (D₀ R₀ : ArityTree ι) (σ₀ : Fin D₀.numLeaves ≃ Fin R₀.numLeaves),
      D₀.numInternal ≤ n → mkTreePair D₀ R₀ σ₀ = g →
      ∃ (D R : ArityTree ι) (σ : Fin D.numLeaves ≃ Fin R.numLeaves), IsReducedTreePair D R σ ∧
        mkTreePair D R σ = g ∧ D.numInternal ≤ D₀.numInternal ∧
        IsRefinement D D₀ ∧ IsRefinement R R₀ := by
    intro n; induction n using Nat.strongRecOn with | ind n ih =>
      intro D₀ R₀ σ₀ hn hmk; by_cases hred : IsReducedTreePair D₀ R₀ σ₀
      · exact ⟨D₀, R₀, σ₀, hred, hmk, le_rfl, IsRefinement.refl D₀, IsRefinement.refl R₀⟩
      · simp only [isReducedTreePair_iff, not_forall, not_not] at hred
        obtain ⟨D₁, R₁, σ₁, i₁, hD, hR, hσ⟩ := hred; subst hD; subst hR; cases eq_of_heq hσ
        rw [mkTreePair_splitLeaf] at hmk; rw [numInternal_splitLeaf] at hn
        obtain ⟨D, R, σ, hred', hmk', hle, hDD₁, hRR₁⟩ :=
          ih D₁.numInternal (by omega) D₁ R₁ σ₁ le_rfl hmk
        exact ⟨D, R, σ, hred', hmk', hle.trans (by rw [numInternal_splitLeaf]; omega),
          hDD₁.trans (D₁.isRefinement_splitLeaf i₁),
          hRR₁.trans (R₁.isRefinement_splitLeaf (σ₁ i₁))⟩
  exact h D₀.numInternal D₀ R₀ σ₀ le_rfl hg

/-- Every element `g : ThompsonGroupVn ι` admits a reduced tree-pair representative. -/
theorem exists_reducedTreePair (g : ThompsonGroupVn ι) :
    ∃ (D R : ArityTree ι) (σ : Fin D.numLeaves ≃ Fin R.numLeaves),
      IsReducedTreePair D R σ ∧ mkTreePair D R σ = g := by
  obtain ⟨D₀, R₀, σ₀, hmk⟩ := exists_mkTreePair g
  obtain ⟨D, R, σ, hred, hmk', _, _, _⟩ := exists_reducedTreePair_le hmk
  exact ⟨D, R, σ, hred, hmk'⟩

section NontrivialReduction
variable [Nontrivial ι]

/-- Any reduced domain tree `D` of `g` is refined by the domain tree `D'` of any triple for
`g`. -/
theorem IsReducedTreePair.isRefinement_left {D R D' R' : ArityTree ι}
    {σ : Fin D.numLeaves ≃ Fin R.numLeaves} {σ' : Fin D'.numLeaves ≃ Fin R'.numLeaves}
    (hred : IsReducedTreePair D R σ) (heq : mkTreePair D R σ = mkTreePair D' R' σ') :
    IsRefinement D D' := by
  rw [isRefinement_iff_forall_isInternalPath]; intro u hu
  rcases isInternalPath_or_exists_leafAddr_prefix D' u with h | ⟨j, s, rfl⟩
  · exact h
  · exact False.elim (isReducedTreePair_iff_not_isInternalPath_inAffineSet.mp hred
      (D'.leafAddr j ++ s) hu (heq ▸ (inAffineSet_mkTreePair D' R' σ' j).append s))

/-- Any reduced range tree `R` of `g` is refined by the range tree `R'` of any triple for `g`. -/
theorem IsReducedTreePair.isRefinement_right {D R D' R' : ArityTree ι}
    {σ : Fin D.numLeaves ≃ Fin R.numLeaves} {σ' : Fin D'.numLeaves ≃ Fin R'.numLeaves}
    (hred : IsReducedTreePair D R σ) (heq : mkTreePair D R σ = mkTreePair D' R' σ') :
    IsRefinement R R' := by
  have heq' : mkTreePair R D σ.symm = mkTreePair R' D' σ'.symm := by
    rw [← mkTreePair_inv, ← mkTreePair_inv, heq]
  exact hred.symm.isRefinement_left heq'

/-- **Uniqueness of reduced tree pairs**: over nontrivial `ι`, reduced tree-pair representatives
of the same group element are equal. -/
theorem unique_reducedTreePair {D₁ R₁ D₂ R₂ : ArityTree ι}
    {σ₁ : Fin D₁.numLeaves ≃ Fin R₁.numLeaves} {σ₂ : Fin D₂.numLeaves ≃ Fin R₂.numLeaves}
    (h₁ : IsReducedTreePair D₁ R₁ σ₁) (h₂ : IsReducedTreePair D₂ R₂ σ₂)
    (heq : mkTreePair D₁ R₁ σ₁ = mkTreePair D₂ R₂ σ₂) : D₁ = D₂ ∧ R₁ = R₂ ∧ HEq σ₁ σ₂ := by
  have hD : D₁ = D₂ := (h₁.isRefinement_left heq).antisymm (h₂.isRefinement_left heq.symm)
  subst hD; exact ⟨rfl, mkTreePair_eq_iff_same_domain.mp heq⟩
end NontrivialReduction

/-- Minimal caret (internal-vertex) count `numCarets g` of `g : ThompsonGroupVn ι`. -/
noncomputable def numCarets (g : ThompsonGroupVn ι) : ℕ :=
  (exists_reducedTreePair g).choose.numInternal

/-- Definitional expansion of `ThompsonGroupVn.numCarets`. -/
theorem numCarets_def (g : ThompsonGroupVn ι) :
    numCarets g = (exists_reducedTreePair g).choose.numInternal := by rfl

section NumCaretsAPI
variable [Nontrivial ι]

omit [LinearOrder ι] [Nonempty ι] [TopologicalSpace ι] [DiscreteTopology ι] in
private lemma numInternal_eq_of_equiv {D R : ArityTree ι}
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) : D.numInternal = R.numInternal := by
  have hcard : D.numLeaves = R.numLeaves := by simpa using Fintype.card_congr σ
  have hD := D.numLeaves_add_numInternal; have hR := R.numLeaves_add_numInternal
  have hc : 2 ≤ Fintype.card ι := Fintype.one_lt_card; nlinarith

/-- For any reduced triple `(D, R, σ)` representing `g`, `numCarets g = D.numInternal`. -/
theorem numCarets_eq_of_isReduced {g : ThompsonGroupVn ι} {D R : ArityTree ι}
    {σ : Fin D.numLeaves ≃ Fin R.numLeaves} (hred : IsReducedTreePair D R σ)
    (hg : mkTreePair D R σ = g) : numCarets g = D.numInternal := by
  obtain ⟨R', σ', hred', hg'⟩ := (exists_reducedTreePair g).choose_spec
  exact congrArg ArityTree.numInternal (unique_reducedTreePair hred' hred (hg'.trans hg.symm)).1

/-- Any tree-pair representative `(D, R, σ)` of `g` satisfies `numCarets g ≤ D.numInternal`. -/
theorem numCarets_le_of_mkTreePair {g : ThompsonGroupVn ι} {D R : ArityTree ι}
    {σ : Fin D.numLeaves ≃ Fin R.numLeaves} (hg : mkTreePair D R σ = g) :
    numCarets g ≤ D.numInternal := by
  obtain ⟨D', R', σ', hred, hg', hle, _, _⟩ := exists_reducedTreePair_le hg
  rwa [numCarets_eq_of_isReduced hred hg']

/-- The identity element of `ThompsonGroupVn ι` has zero carets. -/
@[simp] theorem numCarets_one : numCarets (1 : ThompsonGroupVn ι) = 0 :=
  numCarets_eq_of_isReduced isReducedTreePair_leaf (mkTreePair_refl .leaf)

/-- An element `g : ThompsonGroupVn ι` has `numCarets g = 0` iff `g = 1`. -/
@[simp] theorem numCarets_eq_zero_iff {g : ThompsonGroupVn ι} : numCarets g = 0 ↔ g = 1 := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ h1 ▸ numCarets_one⟩
  obtain ⟨D, R, σ, hred, rfl⟩ := exists_reducedTreePair g
  rw [numCarets_eq_of_isReduced hred rfl] at h0
  exact mkTreePair_eq_one_of_leaf (numInternal_eq_zero_iff.mp h0)
    (numInternal_eq_zero_iff.mp ((numInternal_eq_of_equiv σ).symm.trans h0)) σ

/-- Inversion preserves the minimal caret count: `numCarets g⁻¹ = numCarets g`. -/
@[simp] theorem numCarets_inv (g : ThompsonGroupVn ι) : numCarets g⁻¹ = numCarets g := by
  obtain ⟨D, R, σ, hred, rfl⟩ := exists_reducedTreePair g
  rw [mkTreePair_inv, numCarets_eq_of_isReduced hred.symm rfl, numCarets_eq_of_isReduced hred rfl]
  exact (numInternal_eq_of_equiv σ).symm

/-- Subadditivity of minimal caret counts: `numCarets (g * h) ≤ numCarets g + numCarets h`. -/
theorem numCarets_mul_le (g h : ThompsonGroupVn ι) :
    numCarets (g * h) ≤ numCarets g + numCarets h := by
  obtain ⟨Dg, Rg, σg, hred_g, rfl⟩ := exists_reducedTreePair g
  obtain ⟨Dh, Rh, σh, hred_h, rfl⟩ := exists_reducedTreePair h
  rw [numCarets_eq_of_isReduced hred_g rfl, numCarets_eq_of_isReduced hred_h rfl]
  let M := Rh.supTree Dg
  obtain ⟨R', _, τ', hhom_g, _⟩ :=
    exists_refinement_treePair Rg σg (Rh.isRefinement_supTree_right Dg)
  obtain ⟨D', _, σ'_symm, hhom_h, _⟩ :=
    exists_refinement_treePair Dh σh.symm (Rh.isRefinement_supTree_left Dg)
  have hprod : mkTreePair Dg Rg σg * mkTreePair Dh Rh σh =
      mkTreePair D' R' (σ'_symm.symm.trans τ') := by
    apply Subtype.ext; rw [Subgroup.coe_mul, coe_mkTreePair, coe_mkTreePair, coe_mkTreePair,
      ← treePairHomeomorph_mul_same, hhom_g]
    have hh : treePairHomeomorph D' M σ'_symm.symm = treePairHomeomorph Dh Rh σh := by
      simpa using congrArg Inv.inv hhom_h
    rw [hh]
  calc numCarets (mkTreePair Dg Rg σg * mkTreePair Dh Rh σh)
      ≤ D'.numInternal := numCarets_le_of_mkTreePair hprod.symm
    _ = M.numInternal := numInternal_eq_of_equiv σ'_symm.symm
    _ ≤ Rh.numInternal + Dg.numInternal := numInternal_supTree_le Rh Dg
    _ = Dg.numInternal + Dh.numInternal := by rw [← numInternal_eq_of_equiv σh, Nat.add_comm]
end NumCaretsAPI

end ReducedPairGroup
end ThompsonGroupVn

/-! ### 2. Caret replacement on trees and words -/

namespace PaperLib.ArityTree

section CaretReplacement
variable {ι₁ ι₂ : Type*} [LinearOrder ι₁] [Fintype ι₁] [LinearOrder ι₂] [Fintype ι₂]

/-- Canonical bijection between the leaves of `β : ArityTree ι₂` and `ι₁`. -/
def replaceLeafEquiv (β : ArityTree ι₂) (hβ : β.numLeaves = Fintype.card ι₁) :
    Fin β.numLeaves ≃ ι₁ := (finCongr hβ).trans (branchOrderEquiv ι₁).symm

omit [LinearOrder ι₂] in
/-- Definitional expansion of `ArityTree.replaceLeafEquiv`. -/
theorem replaceLeafEquiv_def (β : ArityTree ι₂) (hβ : β.numLeaves = Fintype.card ι₁) :
    replaceLeafEquiv β hβ = (finCongr hβ).trans (branchOrderEquiv ι₁).symm := by rfl

/-- Replace every internal node of `t : ArityTree ι₁` by a copy of `β : ArityTree ι₂`. -/
def replaceCarets (β : ArityTree ι₂) (hβ : β.numLeaves = Fintype.card ι₁) :
    ArityTree ι₁ → ArityTree ι₂
  | .leaf => .leaf
  | .node c => β.graftLeaves fun j ↦ replaceCarets β hβ (c (replaceLeafEquiv β hβ j))

/-- Definitional expansion of `ArityTree.replaceCarets`. -/
theorem replaceCarets_def (β : ArityTree ι₂) (hβ : β.numLeaves = Fintype.card ι₁)
    (t : ArityTree ι₁) : replaceCarets β hβ t = match t with
      | .leaf => .leaf
      | .node c => β.graftLeaves fun j ↦
          replaceCarets β hβ (c (replaceLeafEquiv β hβ j)) := by cases t <;> rfl

/-- `ArityTree.replaceCarets` sends `.leaf` to `.leaf`. -/
@[simp, grind =] theorem replaceCarets_leaf (β : ArityTree ι₂)
    (hβ : β.numLeaves = Fintype.card ι₁) : replaceCarets β hβ .leaf = .leaf := by rfl

/-- `ArityTree.replaceCarets` expands on `.node c`. -/
@[simp, grind =] theorem replaceCarets_node (β : ArityTree ι₂)
    (hβ : β.numLeaves = Fintype.card ι₁) (c : ι₁ → ArityTree ι₁) :
    replaceCarets β hβ (.node c) =
      β.graftLeaves fun j ↦ replaceCarets β hβ (c (replaceLeafEquiv β hβ j)) := by rfl

/-- Block-substitution map on finite words `List ι₁ → List ι₂` induced by `β`. -/
def replaceWord (β : ArityTree ι₂) (hβ : β.numLeaves = Fintype.card ι₁) : List ι₁ → List ι₂
  | [] => []
  | a :: u => β.leafAddr ((replaceLeafEquiv β hβ).symm a) ++ replaceWord β hβ u

/-- Definitional expansion of `ArityTree.replaceWord`. -/
theorem replaceWord_def (β : ArityTree ι₂) (hβ : β.numLeaves = Fintype.card ι₁) (u : List ι₁) :
    replaceWord β hβ u = match u with
      | [] => []
      | a :: u' => β.leafAddr ((replaceLeafEquiv β hβ).symm a) ++ replaceWord β hβ u' := by
  cases u <;> rfl

/-- `ArityTree.replaceWord` maps `[]` to `[]`. -/
@[simp, grind =] theorem replaceWord_nil (β : ArityTree ι₂)
    (hβ : β.numLeaves = Fintype.card ι₁) : replaceWord β hβ [] = [] := by rfl

/-- `ArityTree.replaceWord` expands on `a :: u`. -/
@[simp, grind =] theorem replaceWord_cons (β : ArityTree ι₂)
    (hβ : β.numLeaves = Fintype.card ι₁) (a : ι₁) (u : List ι₁) :
    replaceWord β hβ (a :: u) =
      β.leafAddr ((replaceLeafEquiv β hβ).symm a) ++ replaceWord β hβ u := by rfl

/-- `ArityTree.replaceWord` is a monoid homomorphism for list concatenation. -/
@[simp, grind =] theorem replaceWord_append (β : ArityTree ι₂)
    (hβ : β.numLeaves = Fintype.card ι₁) (u v : List ι₁) :
    replaceWord β hβ (u ++ v) = replaceWord β hβ u ++ replaceWord β hβ v := by
  induction u with | nil => simp | cons a u ih => simp [ih, List.append_assoc]

/-- Caret replacement preserves leaf counts: `(replaceCarets β hβ t).numLeaves = t.numLeaves`. -/
@[simp, grind =] theorem numLeaves_replaceCarets (β : ArityTree ι₂)
    (hβ : β.numLeaves = Fintype.card ι₁) (t : ArityTree ι₁) :
    (replaceCarets β hβ t).numLeaves = t.numLeaves := by
  induction t with | leaf => simp | node c ih =>
    simp only [replaceCarets_node, numLeaves_graftLeaves, numLeaves_node]
    exact (Equiv.sum_comp (replaceLeafEquiv β hβ) fun a ↦
      (replaceCarets β hβ (c a)).numLeaves).trans (Finset.sum_congr rfl fun a _ ↦ ih a)

/-- Caret replacement multiplies internal-node counts by `β.numInternal`. -/
@[simp, grind =] theorem numInternal_replaceCarets (β : ArityTree ι₂)
    (hβ : β.numLeaves = Fintype.card ι₁) (t : ArityTree ι₁) :
    (replaceCarets β hβ t).numInternal = β.numInternal * t.numInternal := by
  induction t with | leaf => simp | node c ih =>
    simp only [replaceCarets_node, numInternal_graftLeaves, numInternal_node]
    have hsum : (∑ j : Fin β.numLeaves,
        (replaceCarets β hβ (c (replaceLeafEquiv β hβ j))).numInternal) =
        ∑ a : ι₁, β.numInternal * (c a).numInternal :=
      (Equiv.sum_comp (replaceLeafEquiv β hβ) fun a ↦
        (replaceCarets β hβ (c a)).numInternal).trans (Finset.sum_congr rfl fun a _ ↦ ih a)
    rw [hsum, ← Finset.mul_sum, Nat.mul_add, Nat.mul_one, Nat.add_comm]

omit [LinearOrder ι₂] in
private lemma map_replaceLeafEquiv_finRange (β : ArityTree ι₂)
    (hβ : β.numLeaves = Fintype.card ι₁) :
    (List.finRange β.numLeaves).map (replaceLeafEquiv β hβ) = orderedAlphabet ι₁ := by
  refine List.ext_getElem (by simp [hβ]) fun k hk₁ _ ↦ ?_
  rw [List.getElem_map, List.getElem_finRange]
  change (branchOrderEquiv ι₁).symm ⟨k, by rw [← hβ]; simpa using hk₁⟩ = _
  rw [branchOrderEquiv_symm_apply]

/-- The ordered leaf list of `replaceCarets β hβ t` is `t.leaves.map (replaceWord β hβ)`. -/
@[simp] theorem leaves_replaceCarets (β : ArityTree ι₂)
    (hβ : β.numLeaves = Fintype.card ι₁) (t : ArityTree ι₁) :
    (replaceCarets β hβ t).leaves = t.leaves.map (replaceWord β hβ) := by
  induction t with | leaf => simp | node c ih =>
    rw [replaceCarets_node, leaves_graftLeaves, leaves_node, List.map_flatMap]
    conv_rhs => rw [← map_replaceLeafEquiv_finRange β hβ, List.flatMap_map]
    refine congrArg List.flatten (List.map_congr_left fun j _ ↦ ?_)
    rw [ih (replaceLeafEquiv β hβ j), List.map_map, List.map_map]
    exact List.map_congr_left fun u _ ↦ by simp [replaceWord_cons]

/-- Leaf-address transport under `replaceCarets`. -/
@[simp] theorem leafAddr_replaceCarets (β : ArityTree ι₂)
    (hβ : β.numLeaves = Fintype.card ι₁) (t : ArityTree ι₁) (i : Fin t.numLeaves) :
    (replaceCarets β hβ t).leafAddr (i.cast (numLeaves_replaceCarets β hβ t).symm) =
      replaceWord β hβ (t.leafAddr i) := by simp [leafAddr_def, leaves_replaceCarets]

private lemma leafAddr_replaceLeafEquiv_symm_ne_nil [Nontrivial ι₁] (β : ArityTree ι₂)
    (hβ : β.numLeaves = Fintype.card ι₁) (a : ι₁) :
    β.leafAddr ((replaceLeafEquiv β hβ).symm a) ≠ [] := fun hnil ↦ by
  have hleaf := nil_mem_leaves_iff.mp (hnil ▸ β.leafAddr_mem_leaves _)
  rw [hleaf, numLeaves_leaf] at hβ; have := Fintype.one_lt_card (α := ι₁); omega

/-- For nontrivial `ι₁`, `ArityTree.replaceWord β hβ` is injective. -/
theorem replaceWord_injective [Nontrivial ι₁] (β : ArityTree ι₂)
    (hβ : β.numLeaves = Fintype.card ι₁) : Function.Injective (replaceWord β hβ) := by
  intro u v h; induction u generalizing v with
  | nil => cases v with | nil => rfl | cons b v' =>
      exact False.elim (leafAddr_replaceLeafEquiv_symm_ne_nil β hβ b
        (List.append_eq_nil_iff.mp (replaceWord_cons β hβ b v' ▸ h.symm)).1)
  | cons a u' ih => cases v with
    | nil =>
      exact False.elim (leafAddr_replaceLeafEquiv_symm_ne_nil β hβ a
        (List.append_eq_nil_iff.mp (replaceWord_cons β hβ a u' ▸ h)).1)
    | cons b v' =>
      simp only [replaceWord_cons] at h
      have hij : (replaceLeafEquiv β hβ).symm a = (replaceLeafEquiv β hβ).symm b := by
        by_contra hne
        exact (addrIncomparable_append_of_addrIncomparable
          (β.addrIncomparable_leafAddr_of_ne hne)).ne h
      obtain rfl : a = b := (replaceLeafEquiv β hβ).symm.injective hij
      exact congrArg (a :: ·) (ih (List.append_cancel_left h))

/-- For nontrivial `ι₁`, `ArityTree.replaceCarets β hβ` is injective. -/
theorem replaceCarets_injective [Nontrivial ι₁] (β : ArityTree ι₂)
    (hβ : β.numLeaves = Fintype.card ι₁) : Function.Injective (replaceCarets β hβ) := by
  have : Nonempty ι₂ := by
    by_contra hne; have : IsEmpty ι₂ := not_nonempty_iff.mp hne
    have : β.numLeaves ≤ 1 := by cases β with | leaf => simp | node c => simp [numLeaves_node]
    have := Fintype.one_lt_card (α := ι₁); omega
  intro t₁ t₂ h
  refine leaves_toFinset_injective (congrArg List.toFinset
    (List.map_injective_iff.mpr (replaceWord_injective β hβ) ?_))
  rw [← leaves_replaceCarets, ← leaves_replaceCarets, h]

private lemma exists_leaf_mem_of_isInternalPath {t : ArityTree ι₁} {p : List ι₁}
    (hp : t.IsInternalPath p) (a : ι₁) : ∃ u : List ι₁, (p ++ a :: u) ∈ t.leaves := by
  induction p generalizing t with
  | nil => cases t with | leaf => simp at hp | node c =>
      have : Nonempty ι₁ := ⟨a⟩; obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ (c a).leaves_ne_nil
      exact ⟨u, cons_mem_leaves_iff.mpr ⟨c, rfl, hu⟩⟩
  | cons b p' ih => cases t with | leaf => simp at hp | node c =>
      obtain ⟨u, hu⟩ := ih ((isInternalPath_node_cons c b p').mp hp)
      exact ⟨u, cons_mem_leaves_iff.mpr ⟨c, rfl, hu⟩⟩

/-- For nontrivial `ι₁`, `replaceWord β hβ` sends every internal path of `t` to an internal path
of `replaceCarets β hβ t`. -/
theorem isInternalPath_replaceWord_replaceCarets [Nontrivial ι₁] (β : ArityTree ι₂)
    (hβ : β.numLeaves = Fintype.card ι₁) {t : ArityTree ι₁} {p : List ι₁}
    (hp : t.IsInternalPath p) : (replaceCarets β hβ t).IsInternalPath (replaceWord β hβ p) := by
  obtain ⟨a, _, _⟩ := exists_pair_ne ι₁; obtain ⟨u, hu⟩ := exists_leaf_mem_of_isInternalPath hp a
  have hmem : replaceWord β hβ (p ++ a :: u) ∈ (replaceCarets β hβ t).leaves := by
    rw [leaves_replaceCarets]; exact List.mem_map_of_mem hu
  rw [replaceWord_append, replaceWord_cons] at hmem
  obtain ⟨b, r, hb⟩ := List.exists_cons_of_ne_nil (leafAddr_replaceLeafEquiv_symm_ne_nil β hβ a)
  rw [hb, List.cons_append] at hmem
  exact ThompsonGroupVn.isInternalPath_of_append_cons_mem_leaves hmem

/-- Caret replacement converts `t.splitLeaf i` into grafting `β` at the corresponding leaf of
`replaceCarets β hβ t`. -/
theorem replaceCarets_splitLeaf [Nonempty ι₂] (β : ArityTree ι₂)
    (hβ : β.numLeaves = Fintype.card ι₁) (t : ArityTree ι₁) (i : Fin t.numLeaves) :
    replaceCarets β hβ (t.splitLeaf i) =
      (replaceCarets β hβ t).graftAtLeaf (i.cast (numLeaves_replaceCarets β hβ t).symm) β := by
  apply leaves_toFinset_injective; refine congrArg List.toFinset ?_
  have hmid : ((orderedAlphabet ι₁).map fun a ↦
      replaceWord β hβ (t.leafAddr i) ++ β.leafAddr ((replaceLeafEquiv β hβ).symm a)) =
      β.leaves.map (replaceWord β hβ (t.leafAddr i) ++ ·) := by
    conv_lhs => rw [← map_replaceLeafEquiv_finRange β hβ, List.map_map]
    have hl : β.leaves = (List.finRange β.numLeaves).map β.leafAddr :=
      List.ext_getElem (by simp) fun k _ _ ↦ by simp [leafAddr_def]
    rw [hl, List.map_map]; exact List.map_congr_left fun j _ ↦ by simp
  have hcomp : (replaceWord β hβ ∘ fun a ↦ t.leafAddr i ++ [a]) = fun a ↦
      replaceWord β hβ (t.leafAddr i) ++ β.leafAddr ((replaceLeafEquiv β hβ).symm a) :=
    funext fun a ↦ by simp
  rw [leaves_replaceCarets, leaves_splitLeaf, leaves_graftAtLeaf, leaves_replaceCarets,
    leafAddr_replaceCarets, Fin.val_cast, List.map_append, List.map_append, List.map_map,
    List.map_take, List.map_drop, hcomp, hmid]
end CaretReplacement

/-! ### 3. Graft-leaf index decomposition (`graftAtLeafSumEquiv`) -/

section GraftSumEquiv
variable {ι : Type*} [LinearOrder ι] [Fintype ι] [Nonempty ι]

/-- Decomposition of leaf indices of `t.graftAtLeaf i β` into unsplit leaves `k ≠ i` and
grafted leaves `Fin β.numLeaves`. -/
def graftAtLeafSumEquiv (t : ArityTree ι) (i : Fin t.numLeaves) (β : ArityTree ι) :
    Fin (t.graftAtLeaf i β).numLeaves ≃ {k : Fin t.numLeaves // k ≠ i} ⊕ Fin β.numLeaves where
  toFun p :=
    if h₁ : p.val < i.val then
      .inl ⟨⟨p.val, lt_trans h₁ i.isLt⟩, fun heq ↦ h₁.ne (congrArg Fin.val heq)⟩
    else if h₂ : p.val < i.val + β.numLeaves then .inr ⟨p.val - i.val, by omega⟩
    else .inl ⟨⟨p.val - (β.numLeaves - 1), by
        have hp2 := p.isLt.trans_eq (t.numLeaves_graftAtLeaf i β)
        have := t.numLeaves_pos; have := β.numLeaves_pos; omega⟩, fun heq ↦ by
      have hval := congrArg Fin.val heq; dsimp at hval
      have := t.numLeaves_pos; have := β.numLeaves_pos; omega⟩
  invFun
    | .inl ⟨k, _⟩ => ⟨if k.val < i.val then k.val else k.val + (β.numLeaves - 1), by
        rw [t.numLeaves_graftAtLeaf]; have := k.isLt; have := t.numLeaves_pos
        have := β.numLeaves_pos; split_ifs <;> omega⟩
    | .inr b => ⟨i.val + b.val, by
        rw [t.numLeaves_graftAtLeaf]; have := i.isLt; have := b.isLt; omega⟩
  left_inv p := Fin.ext <| by
    have := t.numLeaves_pos; have := β.numLeaves_pos
    by_cases h₁ : p.val < i.val
    · simp [h₁]
    · by_cases h₂ : p.val < i.val + β.numLeaves
      · simp [h₁, h₂]; omega
      · simp [h₁, h₂, show ¬ p.val - (β.numLeaves - 1) < i.val by omega]; omega
  right_inv
    | .inl ⟨k, hk⟩ => by
      have hkne : k.val ≠ i.val := Fin.val_ne_iff.mpr hk
      have := t.numLeaves_pos; have := β.numLeaves_pos
      by_cases h₁ : k.val < i.val
      · simp [h₁]
      · simp [h₁, show ¬ k.val + (β.numLeaves - 1) < i.val by omega,
          show ¬ k.val + (β.numLeaves - 1) < i.val + β.numLeaves by omega]
    | .inr b => by
      have h₁ : ¬ i.val + b.val < i.val := by omega
      have h₂ : i.val + b.val < i.val + β.numLeaves := by have := b.isLt; omega
      simp [h₁, h₂]

/-- Definitional expansion of `ArityTree.graftAtLeafSumEquiv`. -/
theorem graftAtLeafSumEquiv_def (t : ArityTree ι) (i : Fin t.numLeaves) (β : ArityTree ι)
    (p : Fin (t.graftAtLeaf i β).numLeaves) :
    graftAtLeafSumEquiv t i β p =
      if h₁ : p.val < i.val then
        .inl ⟨⟨p.val, lt_trans h₁ i.isLt⟩, fun heq ↦ h₁.ne (congrArg Fin.val heq)⟩
      else if h₂ : p.val < i.val + β.numLeaves then .inr ⟨p.val - i.val, by omega⟩
      else .inl ⟨⟨p.val - (β.numLeaves - 1), by
          have hp2 := p.isLt.trans_eq (t.numLeaves_graftAtLeaf i β)
          have := t.numLeaves_pos; have := β.numLeaves_pos; omega⟩, fun heq ↦ by
        have hval := congrArg Fin.val heq; dsimp at hval
        have := t.numLeaves_pos; have := β.numLeaves_pos; omega⟩ := by rfl

@[simp] private lemma graftAtLeafSumEquiv_symm_inl_val (t : ArityTree ι) (i : Fin t.numLeaves)
    (β : ArityTree ι) (k : {k : Fin t.numLeaves // k ≠ i}) :
    ((graftAtLeafSumEquiv t i β).symm (.inl k) : ℕ) =
      if k.val.val < i.val then k.val.val else k.val.val + (β.numLeaves - 1) := by rfl

/-- Evaluating `(t.graftAtLeaf i β).leafAddr` on an unsplit leaf `.inl k` recovers
`t.leafAddr k.1`. -/
theorem leafAddr_graftAtLeafSumEquiv_symm_inl (t : ArityTree ι) (i : Fin t.numLeaves)
    (β : ArityTree ι) (k : {k : Fin t.numLeaves // k ≠ i}) :
    (t.graftAtLeaf i β).leafAddr ((graftAtLeafSumEquiv t i β).symm (.inl k)) =
      t.leafAddr k.val := by
  have htake : (t.leaves.take i.val).length = i.val :=
    List.length_take_of_le (by rw [t.length_leaves]; exact i.isLt.le)
  have hb := β.numLeaves_pos; rw [leafAddr_def]; simp only [leaves_graftAtLeaf, List.append_assoc]
  by_cases hlt : k.val.val < i.val
  · have hidx : ((graftAtLeafSumEquiv t i β).symm (.inl k) : ℕ) = k.val.val := by
      rw [graftAtLeafSumEquiv_symm_inl_val, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    rw [List.getElem_append_left (by rw [hidx, htake]; exact hlt)]
    simp only [hidx, List.getElem_take, leafAddr_def]
  · have hne : k.val.val ≠ i.val := Fin.val_ne_iff.mpr k.property
    have hidx :
        ((graftAtLeafSumEquiv t i β).symm (.inl k) : ℕ) = k.val.val + (β.numLeaves - 1) := by
      rw [graftAtLeafSumEquiv_symm_inl_val, ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
    rw [List.getElem_append_right (by rw [hidx, htake]; omega),
      List.getElem_append_right (by rw [hidx, htake, List.length_map, length_leaves]; omega),
      List.getElem_drop]
    simp only [hidx, htake, List.length_map, length_leaves, leafAddr_def]; congr 1; omega

/-- Evaluating `(t.graftAtLeaf i β).leafAddr` on a grafted leaf `.inr b` yields
`t.leafAddr i ++ β.leafAddr b`. -/
theorem leafAddr_graftAtLeafSumEquiv_symm_inr (t : ArityTree ι) (i : Fin t.numLeaves)
    (β : ArityTree ι) (b : Fin β.numLeaves) :
    (t.graftAtLeaf i β).leafAddr ((graftAtLeafSumEquiv t i β).symm (.inr b)) =
      t.leafAddr i ++ β.leafAddr b := by
  have htake : (t.leaves.take i.val).length = i.val :=
    List.length_take_of_le (by rw [t.length_leaves]; exact i.isLt.le)
  have hidx : ((graftAtLeafSumEquiv t i β).symm (.inr b) : ℕ) = i.val + b.val := rfl
  rw [leafAddr_def]; simp only [leaves_graftAtLeaf, List.append_assoc]
  rw [List.getElem_append_right (by rw [hidx, htake]; omega),
    List.getElem_append_left (by rw [hidx, htake, List.length_map, length_leaves]; omega)]
  simp only [hidx, htake, Nat.add_sub_cancel_left, List.getElem_map, leafAddr_def]
end GraftSumEquiv

end PaperLib.ArityTree

/-! ### 4. Graft invariance and caret-replacement embeddings -/

namespace ThompsonGroupVn

section GraftInvariance
variable {ι : Type*} [LinearOrder ι] [Fintype ι] [Nonempty ι]

/-- Lift `σ : Fin D.numLeaves ≃ Fin R.numLeaves` across simultaneous grafting of `β` at `i` and
`σ i`, acting as the identity on the leaves of `β`. -/
def graftAtLeafEquiv (D R : ArityTree ι) (σ : Fin D.numLeaves ≃ Fin R.numLeaves)
    (i : Fin D.numLeaves) (β : ArityTree ι) :
    Fin (D.graftAtLeaf i β).numLeaves ≃ Fin (R.graftAtLeaf (σ i) β).numLeaves :=
  (D.graftAtLeafSumEquiv i β).trans <|
    ((Equiv.subtypeEquiv σ (p := (· ≠ i)) (q := (· ≠ σ i))
      fun _ ↦ σ.injective.ne_iff.symm).sumCongr (Equiv.refl (Fin β.numLeaves))).trans
      (R.graftAtLeafSumEquiv (σ i) β).symm

/-- Definitional expansion of `ThompsonGroupVn.graftAtLeafEquiv`. -/
theorem graftAtLeafEquiv_def (D R : ArityTree ι) (σ : Fin D.numLeaves ≃ Fin R.numLeaves)
    (i : Fin D.numLeaves) (β : ArityTree ι) :
    graftAtLeafEquiv D R σ i β =
      (D.graftAtLeafSumEquiv i β).trans
        (((Equiv.subtypeEquiv σ (p := (· ≠ i)) (q := (· ≠ σ i))
          fun _ ↦ σ.injective.ne_iff.symm).sumCongr (Equiv.refl (Fin β.numLeaves))).trans
          (R.graftAtLeafSumEquiv (σ i) β).symm) := by rfl

private lemma treePairHomeomorph_graftAtLeaf [TopologicalSpace ι] [DiscreteTopology ι]
    (D R : ArityTree ι) (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (i : Fin D.numLeaves)
    (β : ArityTree ι) :
    treePairHomeomorph (D.graftAtLeaf i β) (R.graftAtLeaf (σ i) β)
      (graftAtLeafEquiv D R σ i β) = treePairHomeomorph D R σ := by
  refine Homeomorph.ext fun x ↦ ?_
  rw [← (D.graftAtLeaf i β).prependWord_leafAddr_leafTail x]
  generalize (D.graftAtLeaf i β).leafIdx x = p; generalize (D.graftAtLeaf i β).leafTail x = w
  rw [← (D.graftAtLeafSumEquiv i β).symm_apply_apply p]
  rcases D.graftAtLeafSumEquiv i β p with k | b
  · have hinl : graftAtLeafEquiv D R σ i β ((D.graftAtLeafSumEquiv i β).symm (.inl k)) =
        (R.graftAtLeafSumEquiv (σ i) β).symm (.inl ⟨σ k.val, σ.injective.ne k.property⟩) := by
      simp [graftAtLeafEquiv]
    rw [treePairHomeomorph_prependWord, hinl, leafAddr_graftAtLeafSumEquiv_symm_inl,
      leafAddr_graftAtLeafSumEquiv_symm_inl, treePairHomeomorph_prependWord]
  · have hinr : graftAtLeafEquiv D R σ i β ((D.graftAtLeafSumEquiv i β).symm (.inr b)) =
        (R.graftAtLeafSumEquiv (σ i) β).symm (.inr b) := by simp [graftAtLeafEquiv]
    rw [treePairHomeomorph_prependWord, hinr, leafAddr_graftAtLeafSumEquiv_symm_inr,
      leafAddr_graftAtLeafSumEquiv_symm_inr, PiNat.prependWord_append, PiNat.prependWord_append,
      treePairHomeomorph_prependWord]

/-- Simultaneous grafting of `β` at `i` and `σ i` leaves `mkTreePair D R σ` unchanged. -/
@[simp] theorem mkTreePair_graftAtLeaf [TopologicalSpace ι] [DiscreteTopology ι]
    (D R : ArityTree ι) (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (i : Fin D.numLeaves)
    (β : ArityTree ι) :
    mkTreePair (D.graftAtLeaf i β) (R.graftAtLeaf (σ i) β)
      (graftAtLeafEquiv D R σ i β) = mkTreePair D R σ :=
  Subtype.ext (by rw [coe_mkTreePair, coe_mkTreePair]; exact treePairHomeomorph_graftAtLeaf ..)

/-- Simultaneous grafting of `β` preserves `ThompsonGroupV.cyclicBreakCountEquiv`. -/
@[simp] theorem cyclicBreakCountEquiv_graftAtLeafEquiv (D R : ArityTree ι)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (i : Fin D.numLeaves) (β : ArityTree ι) :
    ThompsonGroupV.cyclicBreakCountEquiv (graftAtLeafEquiv D R σ i β) =
      ThompsonGroupV.cyclicBreakCountEquiv σ := by
  by_cases hnt : Nontrivial ι
  · have : Nontrivial ι := hnt
    let _ : TopologicalSpace ι := ⊥; have : DiscreteTopology ι := ⟨rfl⟩
    exact cyclicBreakCountEquiv_eq_of_treePairHomeomorph_eq
      (treePairHomeomorph_graftAtLeaf D R σ i β)
  · have h1 := subsingleton_tree_numLeaves_eq_one hnt
    have hz : ∀ {m n : ℕ} (hm : m = 1) (hn : n = 1) (τ : Fin m ≃ Fin n),
        ThompsonGroupV.cyclicBreakCountEquiv τ = 0 := fun hm hn τ ↦ by
      subst hm; subst hn; simp only [ThompsonGroupV.cyclicBreakCountEquiv_def]
      exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun p _ _ ↦ by
        have := (τ ⟨(p.val + 1) % 1, Nat.mod_lt _ Nat.one_pos⟩).isLt; have := (τ p).isLt; omega)
    rw [hz (h1 _) (h1 _) _, hz (h1 _) (h1 _) _]

/-- Simultaneous grafting of `β` preserves and reflects `ThompsonGroupV.IsCyclicEquiv`. -/
@[simp] theorem isCyclicEquiv_graftAtLeafEquiv_iff (D R : ArityTree ι)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (i : Fin D.numLeaves) (β : ArityTree ι) :
    ThompsonGroupV.IsCyclicEquiv (graftAtLeafEquiv D R σ i β) ↔
      ThompsonGroupV.IsCyclicEquiv σ := by
  rw [← ThompsonGroupV.cyclicBreakCountEquiv_eq_zero_iff (D.graftAtLeaf i β).numLeaves_pos,
    ← ThompsonGroupV.cyclicBreakCountEquiv_eq_zero_iff D.numLeaves_pos,
    cyclicBreakCountEquiv_graftAtLeafEquiv]

/-- Simultaneous grafting of `β` preserves and reflects `ThompsonGroupV.IsOrderEquiv`. -/
@[simp] theorem isOrderEquiv_graftAtLeafEquiv_iff (D R : ArityTree ι)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (i : Fin D.numLeaves) (β : ArityTree ι) :
    ThompsonGroupV.IsOrderEquiv (graftAtLeafEquiv D R σ i β) ↔
      ThompsonGroupV.IsOrderEquiv σ := by
  by_cases hnt : Nontrivial ι
  · have : Nontrivial ι := hnt
    let _ : TopologicalSpace ι := ⊥; have : DiscreteTopology ι := ⟨rfl⟩
    exact isOrderEquiv_iff_of_treePairHomeomorph_eq (treePairHomeomorph_graftAtLeaf D R σ i β)
  · have h1 := subsingleton_tree_numLeaves_eq_one hnt
    have ho : ∀ {m n : ℕ} (hm : m = 1) (hn : n = 1) (τ : Fin m ≃ Fin n),
        ThompsonGroupV.IsOrderEquiv τ := fun hm hn τ ↦ by
      rw [ThompsonGroupV.isOrderEquiv_iff]; intro p
      have := lt_of_lt_of_eq (τ p).isLt hn; have := lt_of_lt_of_eq p.isLt hm; omega
    exact iff_of_true (ho (h1 _) (h1 _) _) (ho (h1 _) (h1 _) _)
end GraftInvariance

section CaretEmbed
variable {ι₁ ι₂ : Type*} [LinearOrder ι₁] [Fintype ι₁] [Nonempty ι₁]
  [TopologicalSpace ι₁] [DiscreteTopology ι₁]
  [LinearOrder ι₂] [Fintype ι₂] [Nonempty ι₂]
  [TopologicalSpace ι₂] [DiscreteTopology ι₂]

private noncomputable def caretEmbedFun (β : ArityTree ι₂)
    (hβ : β.numLeaves = Fintype.card ι₁) (D R : ArityTree ι₁)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) : ThompsonGroupVn ι₂ :=
  mkTreePair (replaceCarets β hβ D) (replaceCarets β hβ R)
    ((finCongr (numLeaves_replaceCarets β hβ D)).trans <|
      σ.trans (finCongr (numLeaves_replaceCarets β hβ R).symm))

private lemma caretEmbedFun_splitLeaf [Nontrivial ι₁] (β : ArityTree ι₂)
    (hβ : β.numLeaves = Fintype.card ι₁) (D R : ArityTree ι₁)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (i : Fin D.numLeaves) :
    caretEmbedFun β hβ (D.splitLeaf i) (R.splitLeaf (σ i)) (splitLeafEquiv D R σ i) =
      caretEmbedFun β hβ D R σ := by
  have hinl (k : Fin D.numLeaves) (hk : k ≠ i) : (R.splitLeaf (σ i)).leafAddr
      (splitLeafEquiv D R σ i ((D.splitLeafSumEquiv i).symm (.inl ⟨k, hk⟩))) =
      R.leafAddr (σ k) := eq_of_forall_prependWord_eq fun w ↦ by
    rw [← treePairHomeomorph_prependWord, treePairHomeomorph_splitLeaf,
      leafAddr_splitLeafSumEquiv_symm_inl, treePairHomeomorph_prependWord]
  have hinr (a : ι₁) : (R.splitLeaf (σ i)).leafAddr
      (splitLeafEquiv D R σ i ((D.splitLeafSumEquiv i).symm (.inr a))) =
      R.leafAddr (σ i) ++ [a] := eq_of_forall_prependWord_eq fun w ↦ by
    rw [← treePairHomeomorph_prependWord, treePairHomeomorph_splitLeaf,
      leafAddr_splitLeafSumEquiv_symm_inr, PiNat.prependWord_append,
      treePairHomeomorph_prependWord, ← PiNat.prependWord_append]
  apply Subtype.ext; refine Homeomorph.ext fun x ↦ ?_
  let Ds := D.splitLeaf i; let Rs := R.splitLeaf (σ i)
  rw [← (replaceCarets β hβ Ds).prependWord_leafAddr_leafTail x]
  generalize (replaceCarets β hβ Ds).leafIdx x = p'
  generalize (replaceCarets β hβ Ds).leafTail x = w
  let p : Fin Ds.numLeaves := p'.cast (numLeaves_replaceCarets β hβ Ds)
  have hp' : p' = p.cast (numLeaves_replaceCarets β hβ Ds).symm := rfl
  have hcastR : ((finCongr (numLeaves_replaceCarets β hβ Ds)).trans <|
      (splitLeafEquiv D R σ i).trans (finCongr (numLeaves_replaceCarets β hβ Rs).symm))
      (p.cast (numLeaves_replaceCarets β hβ Ds).symm) =
      (splitLeafEquiv D R σ i p).cast (numLeaves_replaceCarets β hβ Rs).symm := rfl
  dsimp only [caretEmbedFun]
  rw [hp', coe_mkTreePair, coe_mkTreePair, treePairHomeomorph_prependWord,
    leafAddr_replaceCarets, hcastR, leafAddr_replaceCarets,
    ← (D.splitLeafSumEquiv i).symm_apply_apply p]
  rcases D.splitLeafSumEquiv i p with ⟨k, hk⟩ | a
  · have hRk : ((finCongr (numLeaves_replaceCarets β hβ D)).trans <|
        σ.trans (finCongr (numLeaves_replaceCarets β hβ R).symm))
        (k.cast (numLeaves_replaceCarets β hβ D).symm) =
        (σ k).cast (numLeaves_replaceCarets β hβ R).symm := rfl
    rw [leafAddr_splitLeafSumEquiv_symm_inl, hinl k hk, ← leafAddr_replaceCarets β hβ D k,
      treePairHomeomorph_prependWord, hRk, leafAddr_replaceCarets]
  · have hRi : ((finCongr (numLeaves_replaceCarets β hβ D)).trans <|
        σ.trans (finCongr (numLeaves_replaceCarets β hβ R).symm))
        (i.cast (numLeaves_replaceCarets β hβ D).symm) =
        (σ i).cast (numLeaves_replaceCarets β hβ R).symm := rfl
    rw [leafAddr_splitLeafSumEquiv_symm_inr, hinr a, replaceWord_append, replaceWord_append,
      PiNat.prependWord_append, PiNat.prependWord_append, ← leafAddr_replaceCarets β hβ D i,
      treePairHomeomorph_prependWord, hRi, leafAddr_replaceCarets]

private lemma exists_refinement_caretEmbedFun [Nontrivial ι₁] (β : ArityTree ι₂)
    (hβ : β.numLeaves = Fintype.card ι₁) {D D' : ArityTree ι₁} (R : ArityTree ι₁)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (hDD' : IsRefinement D D') :
    ∃ (R' : ArityTree ι₁) (σ' : Fin D'.numLeaves ≃ Fin R'.numLeaves),
      treePairHomeomorph D' R' σ' = treePairHomeomorph D R σ ∧
      caretEmbedFun β hβ D' R' σ' = caretEmbedFun β hβ D R σ := by
  have hstar := isRefinement_iff_splitStar.mp hDD'; clear hDD'; induction hstar with
  | refl => exact ⟨R, σ, rfl, rfl⟩
  | @step D₂ _ m ih =>
    obtain ⟨R₂, σ₂, hhom, hce⟩ := ih
    exact ⟨R₂.splitLeaf (σ₂ m), splitLeafEquiv D₂ R₂ σ₂ m,
      (treePairHomeomorph_splitLeaf D₂ R₂ σ₂ m).trans hhom,
      (caretEmbedFun_splitLeaf β hβ D₂ R₂ σ₂ m).trans hce⟩

private lemma caretEmbedFun_eq_of_mkTreePair_eq (β : ArityTree ι₂)
    (hβ : β.numLeaves = Fintype.card ι₁) {D₁ R₁ D₂ R₂ : ArityTree ι₁}
    {σ₁ : Fin D₁.numLeaves ≃ Fin R₁.numLeaves} {σ₂ : Fin D₂.numLeaves ≃ Fin R₂.numLeaves}
    (h : mkTreePair D₁ R₁ σ₁ = mkTreePair D₂ R₂ σ₂) :
    caretEmbedFun β hβ D₁ R₁ σ₁ = caretEmbedFun β hβ D₂ R₂ σ₂ := by
  by_cases hnt : Nontrivial ι₁
  · have : Nontrivial ι₁ := hnt
    obtain ⟨R₁', σ₁', h₁, hc₁⟩ :=
      exists_refinement_caretEmbedFun β hβ R₁ σ₁ (D₁.isRefinement_supTree_left D₂)
    obtain ⟨R₂', σ₂', h₂, hc₂⟩ :=
      exists_refinement_caretEmbedFun β hβ R₂ σ₂ (D₁.isRefinement_supTree_right D₂)
    have hval : treePairHomeomorph D₁ R₁ σ₁ = treePairHomeomorph D₂ R₂ σ₂ := by
      rw [← coe_mkTreePair, ← coe_mkTreePair]; exact congrArg Subtype.val h
    obtain ⟨rfl, hσ⟩ := treePairHomeomorph_eq_iff_same_domain.mp (h₁.trans (hval.trans h₂.symm))
    obtain rfl := eq_of_heq hσ; exact hc₁.symm.trans hc₂
  · have : Subsingleton ι₁ := not_nontrivial_iff_subsingleton.mp hnt
    have hβ1 : β.numLeaves = 1 :=
      hβ.trans (le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr ‹_›) Fintype.card_pos)
    by_cases hnt2 : Nontrivial ι₂
    · have : Nontrivial ι₂ := hnt2
      have hb_leaf : β = .leaf := by
        have := β.numLeaves_add_numInternal; have := Fintype.one_lt_card (α := ι₂)
        rw [hβ1] at *; exact numInternal_eq_zero_iff.mp (by nlinarith)
      have hleaf : ∀ t : ArityTree ι₁, replaceCarets β hβ t = .leaf := fun t ↦
        numInternal_eq_zero_iff.mp
          (by rw [numInternal_replaceCarets, hb_leaf, numInternal_leaf, zero_mul])
      exact (mkTreePair_eq_one_of_leaf (hleaf D₁) (hleaf R₁) _).trans
        (mkTreePair_eq_one_of_leaf (hleaf D₂) (hleaf R₂) _).symm
    · have : Subsingleton ι₂ := not_nontrivial_iff_subsingleton.mp hnt2
      have : Subsingleton ((ℕ → ι₂) ≃ₜ (ℕ → ι₂)) :=
        ⟨fun _ _ ↦ Homeomorph.ext fun _ ↦ Subsingleton.elim _ _⟩
      exact Subsingleton.elim _ _

/-- Caret-replacement homomorphism `ThompsonGroupVn ι₁ →* ThompsonGroupVn ι₂` induced by `β`. -/
noncomputable def caretEmbed (β : ArityTree ι₂) (hβ : β.numLeaves = Fintype.card ι₁) :
    ThompsonGroupVn ι₁ →* ThompsonGroupVn ι₂ where
  toFun g := caretEmbedFun β hβ (exists_mkTreePair g).choose
    (exists_mkTreePair g).choose_spec.choose (exists_mkTreePair g).choose_spec.choose_spec.choose
  map_one' := by
    rw [caretEmbedFun_eq_of_mkTreePair_eq β hβ
      ((exists_mkTreePair (1 : ThompsonGroupVn ι₁)).choose_spec.choose_spec.choose_spec.trans
        (mkTreePair_refl .leaf).symm)]
    exact mkTreePair_eq_one_of_leaf (replaceCarets_leaf β hβ) (replaceCarets_leaf β hβ) _
  map_mul' g₁ g₂ := by
    obtain ⟨M₂, R₂, σ₂, hg₁⟩ := exists_mkTreePair g₁
    obtain ⟨D₁, M₁, σ₁, hg₂⟩ := exists_mkTreePair g₂
    have h₁ := caretEmbedFun_eq_of_mkTreePair_eq β hβ
      ((exists_mkTreePair g₁).choose_spec.choose_spec.choose_spec.trans hg₁.symm)
    have h₂ := caretEmbedFun_eq_of_mkTreePair_eq β hβ
      ((exists_mkTreePair g₂).choose_spec.choose_spec.choose_spec.trans hg₂.symm)
    let M := M₂.supTree M₁
    obtain ⟨R', _, σ₂', hhom₂, _⟩ :=
      exists_refinement_treePair R₂ σ₂ (M₂.isRefinement_supTree_left M₁)
    obtain ⟨D', _, σ₁'_symm, hhom₁, _⟩ :=
      exists_refinement_treePair D₁ σ₁.symm (M₂.isRefinement_supTree_right M₁)
    have h_left : mkTreePair M R' σ₂' = mkTreePair M₂ R₂ σ₂ :=
      Subtype.ext (by rw [coe_mkTreePair, coe_mkTreePair]; exact hhom₂)
    have h_right : mkTreePair D' M σ₁'_symm.symm = mkTreePair D₁ M₁ σ₁ := by
      apply Subtype.ext; rw [coe_mkTreePair, coe_mkTreePair]; simpa using congrArg Inv.inv hhom₁
    have hmul_eq : mkTreePair D' R' (σ₁'_symm.symm.trans σ₂') = g₁ * g₂ := by
      rw [← hg₁, ← hg₂, ← h_left, ← h_right, mkTreePair_mul_same]
    rw [caretEmbedFun_eq_of_mkTreePair_eq β hβ
      ((exists_mkTreePair (g₁ * g₂)).choose_spec.choose_spec.choose_spec.trans hmul_eq.symm),
      h₁, h₂, ← caretEmbedFun_eq_of_mkTreePair_eq β hβ h_left,
      ← caretEmbedFun_eq_of_mkTreePair_eq β hβ h_right]
    dsimp [caretEmbedFun]; rw [mkTreePair_mul_same]; congr 1

/-- Definitional expansion of `ThompsonGroupVn.caretEmbed`. -/
theorem caretEmbed_def (β : ArityTree ι₂) (hβ : β.numLeaves = Fintype.card ι₁)
    (g : ThompsonGroupVn ι₁) :
    caretEmbed β hβ g =
      mkTreePair (replaceCarets β hβ (exists_mkTreePair g).choose)
        (replaceCarets β hβ (exists_mkTreePair g).choose_spec.choose)
        ((finCongr (numLeaves_replaceCarets β hβ _)).trans <|
          (exists_mkTreePair g).choose_spec.choose_spec.choose.trans
            (finCongr (numLeaves_replaceCarets β hβ _).symm)) := by rfl

/-- Evaluation of `ThompsonGroupVn.caretEmbed` on `mkTreePair D R σ`. -/
@[simp] theorem caretEmbed_mkTreePair (β : ArityTree ι₂)
    (hβ : β.numLeaves = Fintype.card ι₁) (D R : ArityTree ι₁)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) :
    caretEmbed β hβ (mkTreePair D R σ) =
      mkTreePair (replaceCarets β hβ D) (replaceCarets β hβ R)
        ((finCongr (numLeaves_replaceCarets β hβ D)).trans <|
          σ.trans (finCongr (numLeaves_replaceCarets β hβ R).symm)) :=
  caretEmbedFun_eq_of_mkTreePair_eq β hβ
    (exists_mkTreePair (mkTreePair D R σ)).choose_spec.choose_spec.choose_spec

omit [LinearOrder ι₁] [Nonempty ι₁] [TopologicalSpace ι₁] [DiscreteTopology ι₁] [LinearOrder ι₂]
  [Nonempty ι₂] [TopologicalSpace ι₂] [DiscreteTopology ι₂] in
private lemma nontrivial_right_of_nontrivial_left [Nontrivial ι₁] (β : ArityTree ι₂)
    (hβ : β.numLeaves = Fintype.card ι₁) : Nontrivial ι₂ := by
  have hlt : 1 < β.numLeaves := hβ ▸ Fintype.one_lt_card
  have hsum := β.numLeaves_add_numInternal
  refine Fintype.one_lt_card_iff_nontrivial.mp ?_; by_contra hle
  have : Fintype.card ι₂ * β.numInternal ≤ 1 * β.numInternal :=
    Nat.mul_le_mul_right _ (Nat.le_of_not_lt hle)
  omega

/-- `ThompsonGroupVn.caretEmbed` is injective. -/
theorem caretEmbed_injective (β : ArityTree ι₂) (hβ : β.numLeaves = Fintype.card ι₁) :
    Function.Injective (caretEmbed β hβ) := by
  by_cases hnt1 : Nontrivial ι₁
  · have : Nontrivial ι₁ := hnt1; have : Nontrivial ι₂ := nontrivial_right_of_nontrivial_left β hβ
    intro g₁ g₂ heq; obtain ⟨D₁, R₁, σ₁, rfl⟩ := exists_mkTreePair g₁
    obtain ⟨D₂, R₂, σ₂, rfl⟩ := exists_mkTreePair g₂; let D := D₁.supTree D₂
    obtain ⟨R₁', _, σ₁', h₁, _⟩ :=
      exists_refinement_treePair R₁ σ₁ (D₁.isRefinement_supTree_left D₂)
    obtain ⟨R₂', _, σ₂', h₂, _⟩ :=
      exists_refinement_treePair R₂ σ₂ (D₁.isRefinement_supTree_right D₂)
    have h₁' : mkTreePair D R₁' σ₁' = mkTreePair D₁ R₁ σ₁ :=
      Subtype.ext (by rw [coe_mkTreePair, coe_mkTreePair]; exact h₁)
    have h₂' : mkTreePair D R₂' σ₂' = mkTreePair D₂ R₂ σ₂ :=
      Subtype.ext (by rw [coe_mkTreePair, coe_mkTreePair]; exact h₂)
    rw [← h₁', ← h₂', caretEmbed_mkTreePair, caretEmbed_mkTreePair] at heq
    obtain ⟨hR_eq, hσ_heq⟩ := mkTreePair_eq_iff_same_domain.mp heq
    obtain rfl := replaceCarets_injective β hβ hR_eq
    have hσ_eq : σ₁' = σ₂' := Equiv.ext fun i ↦ Fin.ext <| by
      simpa using congrArg (fun σ : Fin (replaceCarets β hβ D).numLeaves ≃
          Fin (replaceCarets β hβ R₁').numLeaves ↦
        (σ (i.cast (numLeaves_replaceCarets β hβ D).symm) : ℕ)) (eq_of_heq hσ_heq)
    rw [← h₁', ← h₂', hσ_eq]
  · have : Subsingleton ι₁ := not_nontrivial_iff_subsingleton.mp hnt1
    have : Subsingleton ((ℕ → ι₁) ≃ₜ (ℕ → ι₁)) :=
      ⟨fun _ _ ↦ Homeomorph.ext fun _ ↦ Subsingleton.elim _ _⟩
    intro g₁ g₂ _; exact Subsingleton.elim g₁ g₂

/-- `ThompsonGroupVn.caretEmbed` maps `thompsonTn ι₁` into `thompsonTn ι₂`. -/
theorem caretEmbed_mem_thompsonTn_of_mem (β : ArityTree ι₂)
    (hβ : β.numLeaves = Fintype.card ι₁) {g : ThompsonGroupVn ι₁}
    (hg : g ∈ thompsonTn ι₁) : caretEmbed β hβ g ∈ thompsonTn ι₂ := by
  obtain ⟨D, R, σ, hσ, rfl⟩ := mem_thompsonTn_iff.mp hg
  rw [caretEmbed_mkTreePair, mem_thompsonTn_iff]
  refine ⟨replaceCarets β hβ D, replaceCarets β hβ R, _, ?_, rfl⟩
  rw [ThompsonGroupV.isCyclicEquiv_iff] at hσ ⊢; obtain ⟨k, hk⟩ := hσ
  refine ⟨k, fun i ↦ ?_⟩
  simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast, numLeaves_replaceCarets]; exact hk _

/-- `ThompsonGroupVn.caretEmbed` maps `thompsonFn ι₁` into `thompsonFn ι₂`. -/
theorem caretEmbed_mem_thompsonFn_of_mem (β : ArityTree ι₂)
    (hβ : β.numLeaves = Fintype.card ι₁) {g : ThompsonGroupVn ι₁}
    (hg : g ∈ thompsonFn ι₁) : caretEmbed β hβ g ∈ thompsonFn ι₂ := by
  obtain ⟨D, R, σ, hσ, rfl⟩ := mem_thompsonFn_iff.mp hg
  rw [caretEmbed_mkTreePair, mem_thompsonFn_iff]
  refine ⟨replaceCarets β hβ D, replaceCarets β hβ R, _, ?_, rfl⟩
  rw [ThompsonGroupV.isOrderEquiv_iff] at hσ ⊢
  intro i; have hi := hσ (i.cast (numLeaves_replaceCarets β hβ D))
  simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast] at hi ⊢; exact hi

/-- Restriction of `ThompsonGroupVn.caretEmbed` to `thompsonTn ι₁ →* thompsonTn ι₂`. -/
@[nolint defsWithUnderscore]
noncomputable def caretEmbed_thompsonTn (β : ArityTree ι₂)
    (hβ : β.numLeaves = Fintype.card ι₁) : thompsonTn ι₁ →* thompsonTn ι₂ :=
  ((caretEmbed β hβ).comp (thompsonTn ι₁).subtype).codRestrict (thompsonTn ι₂)
    fun g ↦ caretEmbed_mem_thompsonTn_of_mem β hβ g.property

/-- Definitional expansion of `ThompsonGroupVn.caretEmbed_thompsonTn`. -/
theorem caretEmbed_thompsonTn_def (β : ArityTree ι₂)
    (hβ : β.numLeaves = Fintype.card ι₁) (g : thompsonTn ι₁) :
    caretEmbed_thompsonTn β hβ g =
      ⟨caretEmbed β hβ g.val, caretEmbed_mem_thompsonTn_of_mem β hβ g.property⟩ := by rfl

/-- Underlying group element of `caretEmbed_thompsonTn β hβ g`. -/
@[simp] theorem coe_caretEmbed_thompsonTn (β : ArityTree ι₂)
    (hβ : β.numLeaves = Fintype.card ι₁) (g : thompsonTn ι₁) :
    (caretEmbed_thompsonTn β hβ g : ThompsonGroupVn ι₂) = caretEmbed β hβ g := by rfl

/-- `ThompsonGroupVn.caretEmbed_thompsonTn` is injective. -/
theorem caretEmbed_thompsonTn_injective (β : ArityTree ι₂)
    (hβ : β.numLeaves = Fintype.card ι₁) : Function.Injective (caretEmbed_thompsonTn β hβ) :=
  fun _ _ h ↦ Subtype.ext (caretEmbed_injective β hβ (congrArg Subtype.val h))

/-- Restriction of `ThompsonGroupVn.caretEmbed` to `thompsonFn ι₁ →* thompsonFn ι₂`. -/
@[nolint defsWithUnderscore]
noncomputable def caretEmbed_thompsonFn (β : ArityTree ι₂)
    (hβ : β.numLeaves = Fintype.card ι₁) : thompsonFn ι₁ →* thompsonFn ι₂ :=
  ((caretEmbed β hβ).comp (thompsonFn ι₁).subtype).codRestrict (thompsonFn ι₂)
    fun g ↦ caretEmbed_mem_thompsonFn_of_mem β hβ g.property

/-- Definitional expansion of `ThompsonGroupVn.caretEmbed_thompsonFn`. -/
theorem caretEmbed_thompsonFn_def (β : ArityTree ι₂)
    (hβ : β.numLeaves = Fintype.card ι₁) (g : thompsonFn ι₁) :
    caretEmbed_thompsonFn β hβ g =
      ⟨caretEmbed β hβ g.val, caretEmbed_mem_thompsonFn_of_mem β hβ g.property⟩ := by rfl

/-- Underlying group element of `caretEmbed_thompsonFn β hβ g`. -/
@[simp] theorem coe_caretEmbed_thompsonFn (β : ArityTree ι₂)
    (hβ : β.numLeaves = Fintype.card ι₁) (g : thompsonFn ι₁) :
    (caretEmbed_thompsonFn β hβ g : ThompsonGroupVn ι₂) = caretEmbed β hβ g := by rfl

/-- `ThompsonGroupVn.caretEmbed_thompsonFn` is injective. -/
theorem caretEmbed_thompsonFn_injective (β : ArityTree ι₂)
    (hβ : β.numLeaves = Fintype.card ι₁) : Function.Injective (caretEmbed_thompsonFn β hβ) :=
  fun _ _ h ↦ Subtype.ext (caretEmbed_injective β hβ (congrArg Subtype.val h))

/-- Upper bound on minimal caret counts:
`numCarets (caretEmbed β hβ g) ≤ β.numInternal * numCarets g`. -/
theorem numCarets_caretEmbed_le [Nontrivial ι₁] [Nontrivial ι₂] (β : ArityTree ι₂)
    (hβ : β.numLeaves = Fintype.card ι₁) (g : ThompsonGroupVn ι₁) :
    numCarets (caretEmbed β hβ g) ≤ β.numInternal * numCarets g := by
  obtain ⟨D, R, σ, hred, rfl⟩ := exists_reducedTreePair g
  rw [numCarets_eq_of_isReduced hred rfl, caretEmbed_mkTreePair]
  calc numCarets (mkTreePair (replaceCarets β hβ D) (replaceCarets β hβ R) _)
      ≤ (replaceCarets β hβ D).numInternal := numCarets_le_of_mkTreePair rfl
    _ = β.numInternal * D.numInternal := numInternal_replaceCarets β hβ D

end CaretEmbed

/-! ### 5. Right-vine lower bound on caret counts -/

section RightVine
variable {ι₁ ι₂ : Type*} [LinearOrder ι₁] [Fintype ι₁] [LinearOrder ι₂] [Fintype ι₂] [Nonempty ι₂]

private lemma mem_leaves_allRightTree_iff (l : ℕ) {u : List ι₂} :
    u ∈ (allRightTree ι₂ l).leaves ↔ u = List.replicate l (maxBranch ι₂) ∨
      ∃ (d : ℕ) (b : ι₂),
        d < l ∧ b ≠ maxBranch ι₂ ∧ u = List.replicate d (maxBranch ι₂) ++ [b] := by
  induction l generalizing u with | zero => simp | succ l ih => cases u with
    | nil => simp
    | cons a u' =>
      rw [allRightTree_succ, cons_mem_leaves_iff]; constructor
      · rintro ⟨c, hc, hu'⟩; obtain rfl := node_injective hc; dsimp only at hu'
        by_cases ha : a = maxBranch ι₂
        · subst ha; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ih] at hu'
          rcases hu' with rfl | ⟨d, b, hd, hb, rfl⟩
          · exact Or.inl List.replicate_succ.symm
          · exact Or.inr ⟨d + 1, b, Nat.succ_lt_succ hd, hb, by rw [List.replicate_succ]; rfl⟩
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha), leaves_leaf, List.mem_singleton] at hu'
          subst hu'; exact Or.inr ⟨0, a, Nat.zero_lt_succ l, ha, rfl⟩
      · rintro (hrep | ⟨d, b, hd, hb, heq⟩)
        · rw [List.replicate_succ, List.cons.injEq] at hrep; refine ⟨_, rfl, ?_⟩
          rw [hrep.1, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ih]; exact Or.inl hrep.2
        · cases d with
          | zero => simp only [List.replicate_zero, List.nil_append, List.cons.injEq] at heq
                    refine ⟨_, rfl, ?_⟩
                    rw [heq.1, heq.2, ite_eq_right_iff.mpr (fun h ↦ absurd h hb)]; simp
          | succ d' => simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at heq
                       refine ⟨_, rfl, ?_⟩
                       rw [heq.1, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ih]
                       exact Or.inr ⟨d', b, Nat.lt_of_succ_lt_succ hd, hb, heq.2⟩

private lemma branchOrderEquiv_maxBranch (ι : Type*) [LinearOrder ι] [Fintype ι] [Nonempty ι] :
    (branchOrderEquiv ι (maxBranch ι) : ℕ) = Fintype.card ι - 1 := by
  let r := branchOrderEquiv ι (maxBranch ι); by_contra hr
  have hr_lt : r.val < Fintype.card ι - 1 := by have := r.isLt; omega
  have hlen : (orderedAlphabet ι).length = Fintype.card ι := length_orderedAlphabet ι
  have hlast : Fintype.card ι - 1 < (orderedAlphabet ι).length := by
    rw [hlen]; exact Nat.sub_lt Fintype.card_pos Nat.one_pos
  have hlt : (orderedAlphabet ι)[r.val]'(by rw [hlen]; exact r.isLt) <
      (orderedAlphabet ι)[Fintype.card ι - 1]'hlast :=
    List.pairwise_iff_getElem.mp (pairwise_orderedAlphabet ι) r.val (Fintype.card ι - 1)
      (by rw [hlen]; exact r.isLt) hlast hr_lt
  rw [← branchOrderEquiv_symm_apply, Equiv.symm_apply_apply] at hlt
  exact not_lt_of_ge (le_maxBranch _) hlt

private lemma replaceWord_maxBranch_eq [Nonempty ι₁] {l : ℕ}
    (hβ : (allRightTree ι₂ l).numLeaves = Fintype.card ι₁) (k : ℕ) :
    replaceWord (allRightTree ι₂ l) hβ (List.replicate k (maxBranch ι₁)) =
      List.replicate (k * l) (maxBranch ι₂) := by
  have hsingle : replaceWord (allRightTree ι₂ l) hβ [maxBranch ι₁] =
      List.replicate l (maxBranch ι₂) := by
    rw [replaceWord_cons, replaceWord_nil, List.append_nil]
    have hidx : (replaceLeafEquiv (allRightTree ι₂ l) hβ).symm (maxBranch ι₁) =
        ⟨(allRightTree ι₂ l).numLeaves - 1,
          Nat.sub_lt (allRightTree ι₂ l).numLeaves_pos Nat.one_pos⟩ := by
      apply Fin.ext; dsimp only; change (branchOrderEquiv ι₁ (maxBranch ι₁) : ℕ) = _
      rw [branchOrderEquiv_maxBranch, hβ]
    rw [hidx, leafAddr_allRightTree_last]
  induction k with | zero => simp | succ k ih =>
    rw [List.replicate_succ, ← List.singleton_append, replaceWord_append, hsingle, ih,
      Nat.succ_mul, Nat.add_comm, List.replicate_add]

omit [Nonempty ι₂] in
private lemma prefix_replaceWord_cases (β : ArityTree ι₂)
    (hβ : β.numLeaves = Fintype.card ι₁) {s : List ι₁} {v tail : List ι₂}
    (h : v ++ tail = replaceWord β hβ s) :
    (∃ q₁ q₂ : List ι₁, s = q₁ ++ q₂ ∧ v = replaceWord β hβ q₁ ∧ tail = replaceWord β hβ q₂) ∨
    (∃ (q₁ : List ι₁) (a : ι₁) (q₂ : List ι₁) (r₁ r₂ : List ι₂), r₁ ≠ [] ∧ r₂ ≠ [] ∧
      β.leafAddr ((replaceLeafEquiv β hβ).symm a) = r₁ ++ r₂ ∧ s = q₁ ++ a :: q₂ ∧
      v = replaceWord β hβ q₁ ++ r₁ ∧ tail = r₂ ++ replaceWord β hβ q₂) := by
  induction s generalizing v with
  | nil => simp only [replaceWord_nil, List.append_eq_nil_iff] at h
           exact Or.inl ⟨[], [], rfl, by simp [h.1], by simp [h.2]⟩
  | cons a s' ih =>
    rw [replaceWord_cons] at h
    rcases List.append_eq_append_iff.mp h with ⟨m, hm1, hm2⟩ | ⟨m, hm1, hm2⟩
    · by_cases hv0 : v = []
      · subst hv0; exact Or.inl ⟨[], a :: s', rfl, rfl, by simp [hm1, hm2]⟩
      · by_cases hm0 : m = []
        · subst hm0; rw [List.append_nil] at hm1; rw [List.nil_append] at hm2
          exact Or.inl ⟨[a], s', rfl, by simp [hm1], hm2⟩
        · exact Or.inr ⟨[], a, s', v, m, hv0, hm0, hm1, rfl, by simp, hm2⟩
    · rcases ih hm2.symm with ⟨q₁, q₂, hqs, hvm, htm⟩ |
          ⟨q₁, b, q₂, r₁, r₂, hr₁, hr₂, haddr, hqs, hvm, htm⟩
      · exact Or.inl ⟨a :: q₁, q₂, by simp [hqs], by simp [hm1, hvm], htm⟩
      · exact Or.inr ⟨a :: q₁, b, q₂, r₁, r₂, hr₁, hr₂, haddr, by simp [hqs],
          by simp [hm1, hvm, List.append_assoc], htm⟩

private lemma exists_leafAddr_eq_append_replicate_maxBranch [Nonempty ι₁] (D : ArityTree ι₁)
    {p : List ι₁} (hp : D.IsInternalPath p) :
    ∃ (i : Fin D.numLeaves) (k : ℕ), 1 ≤ k ∧
      D.leafAddr i = p ++ List.replicate k (maxBranch ι₁) := by
  obtain ⟨c, hc⟩ := isInternalPath_iff_exists_node.mp hp
  let sub : ArityTree ι₁ := .node c
  let last : Fin sub.numLeaves := ⟨sub.numLeaves - 1, Nat.sub_lt sub.numLeaves_pos Nat.one_pos⟩
  obtain ⟨i, hi⟩ := mem_leaves_iff_exists_leafAddr.mp
    (subtreeAt?_append_mem_leaves hc (sub.leafAddr_mem_leaves last))
  have hrep : sub.leafAddr last = List.replicate (sub.leafAddr last).length (maxBranch ι₁) :=
    List.eq_replicate_iff.mpr ⟨rfl, fun _ hx ↦ sub.eq_maxBranch_of_mem_leafAddr_last hx⟩
  exact ⟨i, (sub.leafAddr last).length, by rw [leafAddr_node_last c]; simp,
    hi.trans (congrArg (p ++ ·) hrep)⟩

private lemma length_replaceWord_eq_of_forall_eq_maxBranch {l : ℕ}
    (hβ : (allRightTree ι₂ l).numLeaves = Fintype.card ι₁) (q : List ι₁)
    (hq : ∀ x ∈ replaceWord (allRightTree ι₂ l) hβ q, x = maxBranch ι₂) :
    (replaceWord (allRightTree ι₂ l) hβ q).length = q.length * l := by
  induction q with | nil => simp | cons c q' ih =>
    rw [replaceWord_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have hmem := (mem_leaves_allRightTree_iff l).mp
      ((allRightTree ι₂ l).leafAddr_mem_leaves ((replaceLeafEquiv (allRightTree ι₂ l) hβ).symm c))
    have hlen : ((allRightTree ι₂ l).leafAddr
        ((replaceLeafEquiv (allRightTree ι₂ l) hβ).symm c)).length = l := by
      rcases hmem with hrep | ⟨d, b, _, hb, heq⟩
      · rw [hrep, List.length_replicate]
      · exact False.elim (hb (hq b (List.mem_append_left _ (by rw [heq]; simp))))
    rw [hlen, ih fun x hx ↦ hq x (List.mem_append_right _ hx), Nat.add_comm]

variable [Nonempty ι₁] [TopologicalSpace ι₁] [DiscreteTopology ι₁]
  [TopologicalSpace ι₂] [DiscreteTopology ι₂]

/-- **Right-vine internal-path non-affineness**: if `(D, R, σ)` is reduced and `p` is an
internal path of `D`, then `replaceWord (allRightTree ι₂ l) hβ p` is not in the affine set of
`caretEmbed (allRightTree ι₂ l) hβ (mkTreePair D R σ)`. -/
theorem not_inAffineSet_replaceWord_caretEmbed_allRightTree [Nontrivial ι₁] {l : ℕ}
    (hβ : (allRightTree ι₂ l).numLeaves = Fintype.card ι₁)
    {D R : ArityTree ι₁} {σ : Fin D.numLeaves ≃ Fin R.numLeaves}
    (hred : IsReducedTreePair D R σ) {p : List ι₁} (hp : D.IsInternalPath p) :
    ¬ InAffineSet (caretEmbed (allRightTree ι₂ l) hβ (mkTreePair D R σ))
      (replaceWord (allRightTree ι₂ l) hβ p) := by
  have : Nontrivial ι₂ := nontrivial_right_of_nontrivial_left (allRightTree ι₂ l) hβ
  let β := allRightTree ι₂ l; intro ⟨v', hv'⟩
  obtain ⟨i, k, _, hD_addr⟩ := exists_leafAddr_eq_append_replicate_maxBranch D hp
  have heq_words : v' ++ List.replicate (k * l) (maxBranch ι₂) =
      replaceWord β hβ (R.leafAddr (σ i)) := eq_of_forall_prependWord_eq fun w₀ ↦ by
    rw [PiNat.prependWord_append, ← hv' (PiNat.prependWord _ w₀), ← PiNat.prependWord_append,
      ← replaceWord_maxBranch_eq hβ k, ← replaceWord_append, ← hD_addr,
      ← leafAddr_replaceCarets β hβ D i, caretEmbed_mkTreePair]
    change mkTreePair (replaceCarets β hβ D) (replaceCarets β hβ R) _ •
      PiNat.prependWord ((replaceCarets β hβ D).leafAddr
        (i.cast (numLeaves_replaceCarets β hβ D).symm)) w₀ = _
    rw [mkTreePair_smul_prependWord]
    exact congrArg (PiNat.prependWord · w₀) (leafAddr_replaceCarets β hβ R (σ i))
  rcases prefix_replaceWord_cases β hβ heq_words with
      ⟨q₁, q₂, _, rfl, _⟩ | ⟨q₁, a, q₂, r₁, r₂, hr₁, hr₂, haddr, _, _, htail⟩
  · refine isReducedTreePair_iff_not_isInternalPath_inAffineSet.mp hred p hp ⟨q₁, fun w ↦ ?_⟩
    let x : ℕ → ι₁ := PiNat.prependWord p w; let j := D.leafIdx x
    have hx_eq := D.prependWord_leafAddr_leafTail x
    have hp_pre : p <+: D.leafAddr j := by
      have hnd : ¬ Disjoint (PiNat.wordCylinder p) (PiNat.wordCylinder (D.leafAddr j)) :=
        Set.not_disjoint_iff.mpr
          ⟨x, PiNat.prependWord_mem_wordCylinder p w, D.mem_wordCylinder_leafAddr_leafIdx x⟩
      rw [disjoint_wordCylinder_iff_addrIncomparable, addrIncomparable_iff,
        not_and_or, not_not, not_not] at hnd
      refine hnd.elim id fun hjp ↦ False.elim ?_
      obtain ⟨a⟩ := ‹Nonempty ι₁›
      obtain ⟨u', hu'⟩ := exists_leaf_mem_of_isInternalPath (hp.of_prefix hjp) a
      exact (addrIncomparable_iff.mp (D.addrIncomparable_of_mem_leaves (D.leafAddr_mem_leaves j)
        hu' (fun he ↦ by have := congrArg List.length he; simp at this))).1
        (List.prefix_append _ _)
    obtain ⟨u, hu⟩ := hp_pre
    have hw_eq : w = PiNat.prependWord u (D.leafTail x) := PiNat.prependWord_injective p <| by
      have hx' : PiNat.prependWord p w = PiNat.prependWord (p ++ u) (D.leafTail x) := by
        change x = _; rw [hu, hx_eq]
      rwa [PiNat.prependWord_append] at hx'
    have hR_eq : R.leafAddr (σ j) = q₁ ++ u :=
      replaceWord_injective β hβ <| eq_of_forall_prependWord_eq fun w₀ ↦ by
        rw [← leafAddr_replaceCarets β hβ R (σ j)]
        have hcast : (σ j).cast (numLeaves_replaceCarets β hβ R).symm =
            ((finCongr (numLeaves_replaceCarets β hβ D)).trans <|
              σ.trans (finCongr (numLeaves_replaceCarets β hβ R).symm))
              (j.cast (numLeaves_replaceCarets β hβ D).symm) := rfl
        rw [hcast, ← mkTreePair_smul_prependWord (replaceCarets β hβ D) (replaceCarets β hβ R) _,
          ← caretEmbed_mkTreePair, leafAddr_replaceCarets, ← hu, replaceWord_append,
          PiNat.prependWord_append, hv', ← PiNat.prependWord_append, ← replaceWord_append]
    conv_lhs => rw [hw_eq, ← PiNat.prependWord_append, hu, mkTreePair_smul_prependWord,
      hR_eq, PiNat.prependWord_append, ← hw_eq]
  · have hmem_rep : ∀ z ∈ r₂ ++ replaceWord β hβ q₂, z = maxBranch ι₂ := fun z hz ↦ by
      rw [← htail] at hz; exact List.eq_of_mem_replicate hz
    have hmem_leaf := (mem_leaves_allRightTree_iff l).mp
      ((allRightTree ι₂ l).leafAddr_mem_leaves ((replaceLeafEquiv (allRightTree ι₂ l) hβ).symm a))
    have hr₁_lt : 1 ≤ r₁.length ∧ r₁.length < l ∧ r₂.length = l - r₁.length := by
      rcases hmem_leaf with hrep | ⟨d, b, _, hb, heq⟩
      · have hlen := congrArg List.length (haddr.symm.trans hrep)
        rw [List.length_append, List.length_replicate] at hlen
        have := List.length_pos_of_ne_nil hr₁; have := List.length_pos_of_ne_nil hr₂; omega
      · have hlast : (r₁ ++ r₂).getLast (by simp [hr₂]) =
            (List.replicate d (maxBranch ι₂) ++ [b]).getLast (by simp) := by
          congr 1; exact haddr.symm.trans heq
        rw [List.getLast_append_right hr₂, List.getLast_concat] at hlast
        exact False.elim (hb (hlast ▸ hmem_rep _ (List.mem_append_left _ (List.getLast_mem hr₂))))
    have hq₂_len := length_replaceWord_eq_of_forall_eq_maxBranch hβ q₂ fun z hz ↦
      hmem_rep z (List.mem_append_right _ hz)
    have hlen_tail := congrArg List.length htail
    rw [List.length_replicate, List.length_append, hq₂_len, hr₁_lt.2.2] at hlen_tail
    have hmul : r₁.length + k * l = (1 + q₂.length) * l := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hsub : r₁.length = (1 + q₂.length - k) * l := by rw [Nat.sub_mul]; omega
    cases hdiff : 1 + q₂.length - k with
    | zero => rw [hdiff, Nat.zero_mul] at hsub; omega
    | succ m =>
      have hge : l ≤ (m + 1) * l := Nat.le_mul_of_pos_left l (Nat.succ_pos m)
      rw [hdiff] at hsub; omega

/-- **Right-vine lower bound on minimal caret count**: replacing every caret with
`allRightTree ι₂ l` does not decrease `numCarets`. -/
theorem numCarets_le_numCarets_caretEmbed_allRightTree [Nontrivial ι₁] {l : ℕ}
    (hβ : (allRightTree ι₂ l).numLeaves = Fintype.card ι₁) (g : ThompsonGroupVn ι₁) :
    numCarets g ≤ numCarets (caretEmbed (allRightTree ι₂ l) hβ g) := by
  classical
  have : Nontrivial ι₂ := nontrivial_right_of_nontrivial_left (allRightTree ι₂ l) hβ
  obtain ⟨D, R, σ, hred, rfl⟩ := exists_reducedTreePair g
  obtain ⟨D', R', σ', hred', hmk'⟩ :=
    exists_reducedTreePair (caretEmbed (allRightTree ι₂ l) hβ (mkTreePair D R σ))
  rw [numCarets_eq_of_isReduced hred rfl, numCarets_eq_of_isReduced hred' hmk',
    ← D.card_internalPaths, ← D'.card_internalPaths,
    ← Finset.card_image_of_injective D.internalPaths
      (replaceWord_injective (allRightTree ι₂ l) hβ)]
  refine Finset.card_le_card fun w hw ↦ ?_
  obtain ⟨p, hp_mem, rfl⟩ := Finset.mem_image.mp hw; rw [mem_internalPaths] at hp_mem ⊢
  rcases isInternalPath_or_exists_leafAddr_prefix D'
      (replaceWord (allRightTree ι₂ l) hβ p) with h | ⟨j, s, hs⟩
  · exact h
  · have haff : InAffineSet (caretEmbed (allRightTree ι₂ l) hβ (mkTreePair D R σ))
        (replaceWord (allRightTree ι₂ l) hβ p) := by
      rw [← hmk', ← hs]; exact (inAffineSet_mkTreePair D' R' σ' j).append s
    exact False.elim (not_inAffineSet_replaceWord_caretEmbed_allRightTree hβ hred hp_mem haff)

end RightVine

end ThompsonGroupVn
