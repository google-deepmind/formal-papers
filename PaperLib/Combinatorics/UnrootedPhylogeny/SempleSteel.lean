module

public import PaperLib.Combinatorics.UnrootedPhylogeny.Quartet
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The Semple–Steel Lower Bound via Nearest-Neighbor Interchange

This module establishes the Semple–Steel lower bound on the number of convex characters needed to
define a binary unrooted phylogenetic `X`-tree:

1. **Binary-only character definability (`SimpleGraph.DefinesByBinaryCharacters`)**:
   uniqueness up to `XTreeIso` across finite binary phylogenetic `X`-trees, `XTreeIso`
   invariance, and implication from full phylogenetic character definability
   (`DefinesByCharacters.definesByBinaryCharacters`).
2. **Nearest-neighbor interchange (`SimpleGraph.nniSwap`)**:
   edge swap across an internal edge `s(u, v)` replacing `s(u, a₂), s(v, b₁)` by
   `s(v, a₂), s(u, b₁)`, preserving tree structure (`isTree_nniSwap`) and binary phylogenetic
   `X`-tree structure (`isBinaryPhylogeneticXTree_nniSwap`), breaking `XTreeIso` equivalence via
   incompatible quartet display (`not_nonempty_xTreeIso_nniSwap`), and preserving convexity of any
   `T`-convex character that does not separate `u` and `v`
   (`isConvexCharacter_nniSwap_of_not_separated`).
3. **Separated-edge quotient forest and Semple–Steel lower bound**:
   the acyclic quotient graph `SimpleGraph.characterQuotientGraph` on `χ.parts` bounding
   `SimpleGraph.separatedInternalEdges` by `χ.parts.card - 1`, summed over a defining collection
   `C` (`SimpleGraph.semple_steel_lower_bound_sum`), yielding `SimpleGraph.semple_steel_lower_bound`
   and its multiplicative and integer-division variants for both binary-only and general character
   definability.
4. **Concrete witnesses on `quartetTree`**:
   tightness at `n = 4, r = 2` via the single 2-state character `{{0, 1}, {2, 3}}`, and refutation
   of definability by `∅`.

## Main declarations

* `SimpleGraph.DefinesByBinaryCharacters`, `SimpleGraph.definesByBinaryCharacters_def`,
  `SimpleGraph.XTreeIso.definesByBinaryCharacters_iff`,
  `SimpleGraph.DefinesByCharacters.definesByBinaryCharacters`
* `SimpleGraph.nniSwap`, `SimpleGraph.nniSwap_def`, `SimpleGraph.nniSwap_adj`,
  `SimpleGraph.isTree_nniSwap`, `SimpleGraph.isBinaryPhylogeneticXTree_nniSwap`,
  `SimpleGraph.not_nonempty_xTreeIso_nniSwap`,
  `SimpleGraph.isConvexCharacter_nniSwap_of_not_separated`
* `SimpleGraph.separatedInternalEdges`, `SimpleGraph.separatedInternalEdges_def`,
  `SimpleGraph.mem_separatedInternalEdges_iff`, `SimpleGraph.characterQuotientGraph`,
  `SimpleGraph.characterQuotientGraph_def`, `SimpleGraph.characterQuotientGraph_adj`,
  `SimpleGraph.isAcyclic_characterQuotientGraph`, `SimpleGraph.ncard_separatedInternalEdges_le`,
  `SimpleGraph.exists_mem_separatedInternalEdges_of_definesByBinaryCharacters`,
  `SimpleGraph.semple_steel_lower_bound_sum`,
  `SimpleGraph.semple_steel_lower_bound_sum_of_definesByCharacters`,
  `SimpleGraph.semple_steel_lower_bound_mul`,
  `SimpleGraph.semple_steel_lower_bound_mul_of_definesByCharacters`,
  `SimpleGraph.semple_steel_lower_bound_div`,
  `SimpleGraph.semple_steel_lower_bound_div_of_definesByCharacters`,
  `SimpleGraph.semple_steel_lower_bound`,
  `SimpleGraph.semple_steel_lower_bound_of_definesByCharacters`
* `SimpleGraph.quartetWitnessCharacter`, `SimpleGraph.definesByCharacters_quartetTree`,
  `SimpleGraph.definesByBinaryCharacters_quartetTree`,
  `SimpleGraph.quartetTree_semple_steel_tightness`,
  `SimpleGraph.not_definesByBinaryCharacters_empty_of_four_le`,
  `SimpleGraph.not_definesByCharacters_empty_of_four_le`,
  `SimpleGraph.not_definesByBinaryCharacters_empty_quartetTree`

## Source correspondence

Semple–Steel lower bound via nearest-neighbor interchange on unrooted binary phylogenetic
`X`-trees, building on `PaperLib.Combinatorics.UnrootedPhylogeny.Defs` and
`PaperLib.Combinatorics.UnrootedPhylogeny.Quartet`.

## References

* Peng Li, Yangjing Long, *An Explicit $O(r\log r)$ Threshold for Attaining the Semple--Steel
  Bound with $r$-State Characters*, arXiv:2606.06905 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Binary-Only Character Definability -/

section BinaryDefinability

variable {V X : Type*}

/-- A finite collection `C` of characters *defines* `(T, leaf)` among binary trees if every
character in `C` is convex on `(T, leaf)` and every finite binary phylogenetic `X`-tree on which
all characters in `C` are convex is `X`-tree isomorphic to `(T, leaf)`. -/
@[expose] def DefinesByBinaryCharacters [Fintype X] [DecidableEq X]
    (T : SimpleGraph V) (leaf : X ↪ V)
    (C : Finset (Finpartition (Finset.univ : Finset X))) : Prop :=
  (∀ χ ∈ C, T.IsConvexCharacter leaf χ) ∧
    ∀ {V' : Type} [Finite V'] {T' : SimpleGraph V'} {leaf' : X ↪ V'},
      T'.IsBinaryPhylogeneticXTree leaf' → (∀ χ ∈ C, T'.IsConvexCharacter leaf' χ) →
        Nonempty (XTreeIso T leaf T' leaf')

theorem definesByBinaryCharacters_def [Fintype X] [DecidableEq X]
    (T : SimpleGraph V) (leaf : X ↪ V)
    (C : Finset (Finpartition (Finset.univ : Finset X))) :
    T.DefinesByBinaryCharacters leaf C ↔
      (∀ χ ∈ C, T.IsConvexCharacter leaf χ) ∧
        ∀ {V' : Type} [Finite V'] {T' : SimpleGraph V'} {leaf' : X ↪ V'},
          T'.IsBinaryPhylogeneticXTree leaf' → (∀ χ ∈ C, T'.IsConvexCharacter leaf' χ) →
            Nonempty (XTreeIso T leaf T' leaf') :=
  Iff.rfl

/-- `XTreeIso` preserves `DefinesByBinaryCharacters`. -/
theorem XTreeIso.definesByBinaryCharacters_iff {V₁ V₂ : Type*} [Fintype X] [DecidableEq X]
    {T₁ : SimpleGraph V₁} {leaf₁ : X ↪ V₁} {T₂ : SimpleGraph V₂} {leaf₂ : X ↪ V₂}
    (e : XTreeIso T₁ leaf₁ T₂ leaf₂)
    {C : Finset (Finpartition (Finset.univ : Finset X))} :
    T₁.DefinesByBinaryCharacters leaf₁ C ↔ T₂.DefinesByBinaryCharacters leaf₂ C := by
  constructor
  · rintro ⟨hC, huniq⟩
    refine ⟨fun χ hχ ↦ (e.isConvexCharacter_iff).mp (hC χ hχ),
      fun {V'} _ {T'} {leaf'} hT' hC' ↦ ?_⟩
    obtain ⟨f⟩ := huniq hT' hC'
    exact ⟨e.symm.trans f⟩
  · rintro ⟨hC, huniq⟩
    refine ⟨fun χ hχ ↦ (e.isConvexCharacter_iff).mpr (hC χ hχ),
      fun {V'} _ {T'} {leaf'} hT' hC' ↦ ?_⟩
    obtain ⟨f⟩ := huniq hT' hC'
    exact ⟨e.trans f⟩

/-- Any character collection defining `(T, leaf)` among all phylogenetic `X`-trees also defines
`(T, leaf)` among binary phylogenetic `X`-trees. -/
theorem DefinesByCharacters.definesByBinaryCharacters [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V}
    {C : Finset (Finpartition (Finset.univ : Finset X))}
    (h : T.DefinesByCharacters leaf C) :
    T.DefinesByBinaryCharacters leaf C :=
  ⟨h.1, fun hT' hC' ↦ h.2 hT'.toIsPhylogeneticXTree hC'⟩

end BinaryDefinability

/-! ### 2. Nearest-Neighbor Interchange (NNI) Edge Swap -/

section NNISwap

variable {V X : Type*}

/-- Nearest-neighbor interchange (NNI) edge swap on `T` across `u ~ v`, deleting `s(u, a₂)` and
`s(v, b₁)` and inserting `s(v, a₂)` and `s(u, b₁)`. -/
@[expose] def nniSwap (T : SimpleGraph V) (u v a₂ b₁ : V) : SimpleGraph V :=
  T.deleteEdges {s(u, a₂), s(v, b₁)} ⊔ fromEdgeSet {s(v, a₂), s(u, b₁)}

theorem nniSwap_def (T : SimpleGraph V) (u v a₂ b₁ : V) :
    nniSwap T u v a₂ b₁ =
      T.deleteEdges {s(u, a₂), s(v, b₁)} ⊔ fromEdgeSet {s(v, a₂), s(u, b₁)} :=
  rfl

@[simp, grind =]
theorem nniSwap_adj {T : SimpleGraph V} {u v a₂ b₁ x y : V} :
    (nniSwap T u v a₂ b₁).Adj x y ↔
      (T.Adj x y ∧ s(x, y) ≠ s(u, a₂) ∧ s(x, y) ≠ s(v, b₁)) ∨
        ((s(x, y) = s(v, a₂) ∨ s(x, y) = s(u, b₁)) ∧ x ≠ y) := by
  rw [nniSwap_def, sup_adj, deleteEdges_adj, fromEdgeSet_adj]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]

private theorem IsTree.nni_distinct_and_nonadj {T : SimpleGraph V} (hT : T.IsTree)
    {u v a₂ b₁ : V} (huv : T.Adj u v) (hua₂ : T.Adj u a₂) (ha₂v : a₂ ≠ v)
    (hvb₁ : T.Adj v b₁) (hb₁u : b₁ ≠ u) :
    u ≠ v ∧ u ≠ a₂ ∧ u ≠ b₁ ∧ v ≠ a₂ ∧ v ≠ b₁ ∧ a₂ ≠ b₁ ∧ ¬T.Adj v a₂ ∧ ¬T.Adj u b₁ := by
  have ha₂_side : a₂ ∈ hT.splitSide u v := hT.mem_splitSide_of_adj_ne huv hua₂ ha₂v
  have hb₁_side : b₁ ∈ hT.splitSide v u := hT.mem_splitSide_of_adj_ne huv.symm hvb₁ hb₁u
  have ha₂b₁ : a₂ ≠ b₁ := fun h ↦
    Set.disjoint_left.mp (hT.disjoint_splitSide huv) ha₂_side (h ▸ hb₁_side)
  have hna₂v : ¬T.Adj v a₂ := fun h ↦
    hua₂.ne (hT.eq_endpoints_of_adj_of_mem_splitSide huv h.symm ha₂_side
      (hT.self_mem_splitSide v u)).1.symm
  have hnub₁ : ¬T.Adj u b₁ := fun h ↦
    hvb₁.ne (hT.eq_endpoints_of_adj_of_mem_splitSide huv h (hT.self_mem_splitSide u v)
      hb₁_side).2.symm
  exact ⟨huv.ne, hua₂.ne, hb₁u.symm, ha₂v.symm, hvb₁.ne, ha₂b₁, hna₂v, hnub₁⟩

private noncomputable def nniNeighborEquiv {T : SimpleGraph V} (hT : T.IsTree)
    {u v a₂ b₁ : V} (huv : T.Adj u v) (hua₂ : T.Adj u a₂) (ha₂v : a₂ ≠ v)
    (hvb₁ : T.Adj v b₁) (hb₁u : b₁ ≠ u) (w : V) :
    T.neighborSet w ≃ (nniSwap T u v a₂ b₁).neighborSet w := by
  classical
  obtain ⟨huv_ne, hua₂_ne, hub₁_ne, hva₂_ne, hvb₁_ne, ha₂b₁_ne, hna₂v, hnub₁⟩ :=
    hT.nni_distinct_and_nonadj huv hua₂ ha₂v hvb₁ hb₁u
  let f : V ≃ V :=
    if w = u ∨ w = v then Equiv.swap a₂ b₁
    else if w = a₂ ∨ w = b₁ then Equiv.swap u v
    else Equiv.refl V
  have hf_inv : ∀ z, f (f z) = z := fun z ↦ by
    dsimp [f]
    split_ifs <;> simp
  have hadj_iff : ∀ z, (nniSwap T u v a₂ b₁).Adj w (f z) ↔ T.Adj w z := fun z ↦ by
    dsimp [f]
    have hna₂v' : ¬T.Adj a₂ v := fun h ↦ hna₂v h.symm
    have hnub₁' : ¬T.Adj b₁ u := fun h ↦ hnub₁ h.symm
    split_ifs with hw1 hw2
    · rcases hw1 with rfl | rfl
      · by_cases hza₂ : z = a₂
        · subst hza₂; simp [hub₁_ne, hua₂]
        · by_cases hzb₁ : z = b₁
          · subst hzb₁; grind
          · rw [Equiv.swap_apply_of_ne_of_ne hza₂ hzb₁]; grind
      · by_cases hza₂ : z = a₂
        · subst hza₂; grind
        · by_cases hzb₁ : z = b₁
          · subst hzb₁; simp [hva₂_ne, hvb₁]
          · rw [Equiv.swap_apply_of_ne_of_ne hza₂ hzb₁]; grind
    · rcases hw2 with rfl | rfl
      · by_cases hzu : z = u
        · subst hzu; simp [hva₂_ne.symm, hua₂.symm]
        · by_cases hzv : z = v
          · subst hzv; simp [hna₂v', hua₂_ne.symm, hva₂_ne.symm, huv_ne, ha₂b₁_ne]
          · rw [Equiv.swap_apply_of_ne_of_ne hzu hzv]; grind
      · by_cases hzu : z = u
        · subst hzu; simp [hnub₁', hub₁_ne.symm, hvb₁_ne.symm, ha₂b₁_ne.symm, huv_ne.symm]
        · by_cases hzv : z = v
          · subst hzv; simp [hub₁_ne.symm, hvb₁.symm]
          · rw [Equiv.swap_apply_of_ne_of_ne hzu hzv]; grind
    · push Not at hw1 hw2
      rw [Equiv.refl_apply]
      grind
  exact
    { toFun := fun ⟨z, hz⟩ ↦ ⟨f z, (hadj_iff z).mpr hz⟩
      invFun := fun ⟨z, hz⟩ ↦ ⟨f z, (hadj_iff (f z)).mp (by simpa [hf_inv z] using hz)⟩
      left_inv := fun ⟨z, _⟩ ↦ Subtype.ext (hf_inv z)
      right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (hf_inv z) }

/-- Every vertex has the same neighbor-set cardinality in `nniSwap T u v a₂ b₁` as in `T`. -/
theorem ncard_neighborSet_nniSwap {T : SimpleGraph V} (hT : T.IsTree)
    {u v a₂ b₁ : V} (huv : T.Adj u v) (hua₂ : T.Adj u a₂) (ha₂v : a₂ ≠ v)
    (hvb₁ : T.Adj v b₁) (hb₁u : b₁ ≠ u) (w : V) :
    ((nniSwap T u v a₂ b₁).neighborSet w).ncard = (T.neighborSet w).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (nniNeighborEquiv hT huv hua₂ ha₂v hvb₁ hb₁u w)).symm

/-- Terminal vertices of `nniSwap T u v a₂ b₁` coincide with those of `T`. -/
theorem isTerminalVertex_nniSwap_iff {T : SimpleGraph V} (hT : T.IsTree)
    {u v a₂ b₁ : V} (huv : T.Adj u v) (hua₂ : T.Adj u a₂) (ha₂v : a₂ ≠ v)
    (hvb₁ : T.Adj v b₁) (hb₁u : b₁ ≠ u) (w : V) :
    (nniSwap T u v a₂ b₁).IsTerminalVertex w ↔ T.IsTerminalVertex w := by
  let e := nniNeighborEquiv hT huv hua₂ ha₂v hvb₁ hb₁u w
  constructor
  · rintro ⟨z, hz, huniq⟩
    refine ⟨(e.symm ⟨z, hz⟩).val, (e.symm ⟨z, hz⟩).property, fun z' hz' ↦ ?_⟩
    have heq : e ⟨z', hz'⟩ = ⟨z, hz⟩ := Subtype.ext (huniq (e ⟨z', hz'⟩).val (e ⟨z', hz'⟩).property)
    have h' := congrArg (fun p : T.neighborSet w ↦ p.val) (e.symm_apply_apply ⟨z', hz'⟩)
    simpa [heq] using h'.symm
  · rintro ⟨z, hz, huniq⟩
    refine ⟨(e ⟨z, hz⟩).val, (e ⟨z, hz⟩).property, fun z' hz' ↦ ?_⟩
    have heq : e.symm ⟨z', hz'⟩ = ⟨z, hz⟩ :=
      Subtype.ext (huniq (e.symm ⟨z', hz'⟩).val (e.symm ⟨z', hz'⟩).property)
    have h' := congrArg (fun p : (nniSwap T u v a₂ b₁).neighborSet w ↦ p.val)
      (e.apply_symm_apply ⟨z', hz'⟩)
    simpa [heq] using h'.symm

/-- An NNI edge swap across an edge `u ~ v` of a finite tree `T` produces a tree. -/
theorem isTree_nniSwap [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v a₂ b₁ : V} (huv : T.Adj u v) (hua₂ : T.Adj u a₂) (ha₂v : a₂ ≠ v)
    (hvb₁ : T.Adj v b₁) (hb₁u : b₁ ≠ u) :
    (nniSwap T u v a₂ b₁).IsTree := by
  classical
  have hfinV : Fintype V := Fintype.ofFinite V
  obtain ⟨huv_ne, hua₂_ne, hub₁_ne, hva₂_ne, hvb₁_ne, -, -, -⟩ :=
    hT.nni_distinct_and_nonadj huv hua₂ ha₂v hvb₁ hb₁u
  let G' := nniSwap T u v a₂ b₁
  have hG'_uv : G'.Adj u v := nniSwap_adj.mpr (Or.inl ⟨huv,
    by simp [hua₂_ne, ha₂v.symm], by simp [huv_ne, hb₁u.symm]⟩)
  have hG'_va₂ : G'.Adj v a₂ := nniSwap_adj.mpr (Or.inr ⟨Or.inl rfl, hva₂_ne⟩)
  have hG'_ub₁ : G'.Adj u b₁ := nniSwap_adj.mpr (Or.inr ⟨Or.inr rfl, hub₁_ne⟩)
  have hadj_reach : ∀ {x y : V}, T.Adj x y → G'.Reachable x y := fun {x y} hxy ↦ by
    by_cases h1 : s(x, y) = s(u, a₂)
    · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hG'_uv.reachable.trans hG'_va₂.reachable
      · exact hG'_va₂.symm.reachable.trans hG'_uv.symm.reachable
    · by_cases h2 : s(x, y) = s(v, b₁)
      · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hG'_uv.symm.reachable.trans hG'_ub₁.reachable
        · exact hG'_ub₁.symm.reachable.trans hG'_uv.reachable
      · exact (nniSwap_adj.mpr (Or.inl ⟨hxy, h1, h2⟩)).reachable
  have hconn : G'.Connected := (connected_iff G').mpr ⟨fun x y ↦ by
    obtain ⟨w⟩ := hT.connected x y
    induction w with
    | nil => exact Reachable.rfl
    | cons h _ ih => exact (hadj_reach h).trans ih, ⟨u⟩⟩
  refine isTree_iff_connected_and_card.mpr ⟨hconn, ?_⟩
  have hdeg : ∀ w : V, G'.degree w = T.degree w := fun w ↦ by
    rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
    exact (Fintype.card_congr (nniNeighborEquiv hT huv hua₂ ha₂v hvb₁ hb₁u w)).symm
  have hsumG' := G'.sum_degrees_eq_twice_card_edges
  have hsumT := T.sum_degrees_eq_twice_card_edges
  simp_rw [hdeg] at hsumG'
  have hedge : G'.edgeFinset.card = T.edgeFinset.card := by omega
  have hcardG' : Nat.card G'.edgeSet = G'.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
  have hcardT : Nat.card T.edgeSet = T.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
  rw [hcardG', hedge, ← hcardT]
  exact hT.ncard_edgeSet_add_one

/-- An NNI edge swap on a finite binary phylogenetic `X`-tree yields a binary phylogenetic
`X`-tree with the same leaf embedding. -/
theorem isBinaryPhylogeneticXTree_nniSwap [Finite V] {T : SimpleGraph V} {leaf : X ↪ V}
    (hT : T.IsBinaryPhylogeneticXTree leaf) {u v a₂ b₁ : V}
    (huv : T.Adj u v) (hua₂ : T.Adj u a₂) (ha₂v : a₂ ≠ v)
    (hvb₁ : T.Adj v b₁) (hb₁u : b₁ ≠ u) :
    (nniSwap T u v a₂ b₁).IsBinaryPhylogeneticXTree leaf := by
  have htree := isTree_nniSwap hT.isTree huv hua₂ ha₂v hvb₁ hb₁u
  have hterm : ∀ w : V, (nniSwap T u v a₂ b₁).IsTerminalVertex w ↔ T.IsTerminalVertex w :=
    isTerminalVertex_nniSwap_iff hT.isTree huv hua₂ ha₂v hvb₁ hb₁u
  have hnc : ∀ w : V, ((nniSwap T u v a₂ b₁).neighborSet w).ncard = (T.neighborSet w).ncard :=
    ncard_neighborSet_nniSwap hT.isTree huv hua₂ ha₂v hvb₁ hb₁u
  refine ⟨⟨htree, fun w ↦ ?_, fun w hw ↦ ?_⟩, fun w hw ↦ ?_⟩
  · rw [hterm, hT.isTerminalVertex_iff_mem_range]
  · rw [hterm] at hw
    rw [hnc]
    exact hT.three_le_ncard_neighborSet_of_not_terminal w hw
  · rw [hterm] at hw
    rw [hnc]
    exact hT.ncard_neighborSet_eq_three_of_not_terminal w hw

/-- In a binary phylogenetic `X`-tree, any internal edge `e` has the form `s(u, v)` where `u` has
three distinct neighbors `v, a₁, a₂` and `v` has three distinct neighbors `u, b₁, b₂`. -/
theorem exists_neighbors_of_mem_internalEdgeSet {T : SimpleGraph V} {leaf : X ↪ V}
    (hT : T.IsBinaryPhylogeneticXTree leaf) {e : Sym2 V} (he : e ∈ T.internalEdgeSet) :
    ∃ u v a₁ a₂ b₁ b₂ : V,
      e = s(u, v) ∧ T.Adj u v ∧
      T.Adj u a₁ ∧ T.Adj u a₂ ∧ a₁ ≠ a₂ ∧ a₁ ≠ v ∧ a₂ ≠ v ∧
      T.Adj v b₁ ∧ T.Adj v b₂ ∧ b₁ ≠ b₂ ∧ b₁ ≠ u ∧ b₂ ≠ u ∧
      T.neighborSet u = {v, a₁, a₂} ∧ T.neighborSet v = {u, b₁, b₂} := by
  classical
  rw [mem_internalEdgeSet_iff] at he
  let u := e.out.1
  let v := e.out.2
  have he_eq : e = s(u, v) := e.out_eq.symm
  have huv : T.Adj u v := T.mem_edgeSet.mp (he_eq ▸ he.1)
  have hu : ¬T.IsTerminalVertex u := he.2 u (he_eq ▸ Sym2.mem_mk_left u v)
  have hv : ¬T.IsTerminalVertex v := he.2 v (he_eq ▸ Sym2.mem_mk_right u v)
  have hdu : (T.neighborSet u).ncard = 3 := hT.ncard_neighborSet_eq_three_of_not_terminal u hu
  have hdv : (T.neighborSet v).ncard = 3 := hT.ncard_neighborSet_eq_three_of_not_terminal v hv
  have hfinu : (T.neighborSet u).Finite := Set.finite_of_ncard_ne_zero (by omega)
  have hfinv : (T.neighborSet v).Finite := Set.finite_of_ncard_ne_zero (by omega)
  have hdiffu : (T.neighborSet u \ {v}).ncard = 2 := by
    have := Set.ncard_sdiff_singleton_add_one (a := v) (s := T.neighborSet u) huv hfinu
    omega
  have hdiffv : (T.neighborSet v \ {u}).ncard = 2 := by
    have := Set.ncard_sdiff_singleton_add_one (a := u) (s := T.neighborSet v) huv.symm hfinv
    omega
  obtain ⟨a₁, a₂, ha₁₂, hsetu⟩ := Set.ncard_eq_two.mp hdiffu
  obtain ⟨b₁, b₂, hb₁₂, hsetv⟩ := Set.ncard_eq_two.mp hdiffv
  have ha₁_mem : a₁ ∈ T.neighborSet u \ {v} := by rw [hsetu]; simp
  have ha₂_mem : a₂ ∈ T.neighborSet u \ {v} := by rw [hsetu]; simp
  have hb₁_mem : b₁ ∈ T.neighborSet v \ {u} := by rw [hsetv]; simp
  have hb₂_mem : b₂ ∈ T.neighborSet v \ {u} := by rw [hsetv]; simp
  refine ⟨u, v, a₁, a₂, b₁, b₂, he_eq, huv, ha₁_mem.1, ha₂_mem.1, ha₁₂, ha₁_mem.2, ha₂_mem.2,
    hb₁_mem.1, hb₂_mem.1, hb₁₂, hb₁_mem.2, hb₂_mem.2, ?_, ?_⟩
  · rw [← Set.insert_sdiff_self_of_mem (a := v) (s := T.neighborSet u) huv, hsetu]
  · rw [← Set.insert_sdiff_self_of_mem (a := u) (s := T.neighborSet v) huv.symm, hsetv]

private theorem IsTree.mem_splitSide_iff_of_adj_ne {T : SimpleGraph V} (hT : T.IsTree)
    {p q x y : V} (hpq : T.Adj p q) (hxy : T.Adj x y) (hne : s(x, y) ≠ s(p, q)) :
    x ∈ hT.splitSide p q ↔ y ∈ hT.splitSide p q := by
  constructor <;> intro h
  · by_contra hy
    rw [← Set.mem_compl_iff, hT.compl_splitSide hpq] at hy
    obtain ⟨rfl, rfl⟩ := hT.eq_endpoints_of_adj_of_mem_splitSide hpq hxy h hy
    exact hne rfl
  · by_contra hx
    rw [← Set.mem_compl_iff, hT.compl_splitSide hpq] at hx
    obtain ⟨rfl, rfl⟩ := hT.eq_endpoints_of_adj_of_mem_splitSide hpq hxy.symm h hx
    exact hne Sym2.eq_swap

private theorem IsTree.reachable_deleteEdges_of_mem_splitSide {T : SimpleGraph V} (hT : T.IsTree)
    {u v w : V} (huv : T.Adj u v) (hw : w ∈ hT.splitSide u v) :
    (T.deleteEdges {s(u, v)}).Reachable u w := by
  refine ⟨(hT.uniquePath u w).toDeleteEdges {s(u, v)} fun e he he_eq ↦ ?_⟩
  rw [Set.mem_singleton_iff] at he_eq
  have hmem : ∀ z ∈ (hT.uniquePath u w).support, z ∈ hT.splitSide u v := fun z hz ↦ by
    have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support (show z ∈ (hT.uniquePath v w).support
      by rw [← hT.uniquePath_append_of_mem_support hw]
         exact (Walk.mem_support_append_iff _ _).mpr (Or.inr hz))
    have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hz
    have h3 : T.dist w u < T.dist w v := (hT.mem_splitSide_iff_dist_lt huv).mp hw
    rw [T.dist_comm (u := w), T.dist_comm (u := w)] at h3
    rw [hT.mem_splitSide_iff_dist_lt huv, T.dist_comm (u := z), T.dist_comm (u := z)]
    omega
  have hv_mem : v ∈ (hT.uniquePath u w).support := by
    have hv_e : v ∈ e := by rw [he_eq]; simp
    exact Walk.fst_mem_support_of_mem_edges (hT.uniquePath u w)
      ((Sym2.other_spec hv_e).symm ▸ he)
  exact hT.notMem_splitSide_of_adj huv (hmem v hv_mem)

private theorem IsTree.verts_subtreeHull_pair_image {T : SimpleGraph V} (hT : T.IsTree)
    {leaf : X ↪ V} {a b : X} (hab : a ≠ b) :
    (T.subtreeHull (leaf '' (s(a, b) : Set X))).verts =
      (hT.pathSubgraph (leaf a) (leaf b)).verts := by
  have himg : leaf '' (s(a, b) : Set X) = {leaf a, leaf b} := by
    ext v
    simp [Sym2.coe_mk]
  have hnt : ({leaf a, leaf b} : Set V).Nontrivial :=
    ⟨leaf a, Set.mem_insert _ _, leaf b, by simp, fun h ↦ hab (leaf.injective h)⟩
  have hdiff : ({leaf a, leaf b} : Set V) \ {leaf a} = {leaf b} := by
    ext z
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hz, hza⟩ ↦ hz.elim (fun h ↦ (hza h).elim) id,
      fun hz ↦ ⟨Or.inr hz, hz ▸ fun h ↦ hab (leaf.injective h.symm)⟩⟩
  rw [himg, hT.verts_subtreeHull_eq_biUnion_diff hnt (Set.mem_insert _ _), hdiff,
    Set.biUnion_singleton]

private theorem IsTree.splitSide_adj_subset {T : SimpleGraph V} (hT : T.IsTree)
    {r p c : V} (hrp : T.Adj r p) (hrc : T.Adj r c) (hcp : c ≠ p) :
    hT.splitSide c r ⊆ hT.splitSide r p := fun _ hw ↦ by
  rw [← hT.compl_splitSide hrp.symm, Set.mem_compl_iff]
  exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne
    ⟨hrc, hT.isAncestor_root r c⟩ ⟨hrp, hT.isAncestor_root r p⟩ hcp) hw

/-- Any NNI swap across an edge `u ~ v` between neighbors `a₁ ≠ a₂` of `u` and `b₁ ≠ b₂` of `v`
produces a tree that is not `X`-tree isomorphic to `(T, leaf)`. -/
theorem not_nonempty_xTreeIso_nniSwap [Finite V] {T : SimpleGraph V} {leaf : X ↪ V}
    (hT : T.IsPhylogeneticXTree leaf) {u v a₁ a₂ b₁ b₂ : V}
    (huv : T.Adj u v) (hua₁ : T.Adj u a₁) (ha₁v : a₁ ≠ v) (hua₂ : T.Adj u a₂) (ha₂v : a₂ ≠ v)
    (ha₁₂ : a₁ ≠ a₂) (hvb₁ : T.Adj v b₁) (hb₁u : b₁ ≠ u) (hvb₂ : T.Adj v b₂) (hb₂u : b₂ ≠ u)
    (hb₁₂ : b₁ ≠ b₂) :
    ¬Nonempty (XTreeIso T leaf (nniSwap T u v a₂ b₁) leaf) := by
  classical
  have htree := hT.isTree
  obtain ⟨x₁, hx₁⟩ := hT.exists_leaf_mem_splitSide hua₁.symm
  obtain ⟨x₂, hx₂⟩ := hT.exists_leaf_mem_splitSide hua₂.symm
  obtain ⟨y₁, hy₁⟩ := hT.exists_leaf_mem_splitSide hvb₁.symm
  obtain ⟨y₂, hy₂⟩ := hT.exists_leaf_mem_splitSide hvb₂.symm
  have hda₁₂ : Disjoint (htree.splitSide a₁ u) (htree.splitSide a₂ u) :=
    htree.disjoint_sector_of_isChild_ne ⟨hua₁, htree.isAncestor_root u a₁⟩
      ⟨hua₂, htree.isAncestor_root u a₂⟩ ha₁₂
  have hdb₁₂ : Disjoint (htree.splitSide b₁ v) (htree.splitSide b₂ v) :=
    htree.disjoint_sector_of_isChild_ne ⟨hvb₁, htree.isAncestor_root v b₁⟩
      ⟨hvb₂, htree.isAncestor_root v b₂⟩ hb₁₂
  have ha₁_sub := htree.splitSide_adj_subset huv hua₁ ha₁v
  have ha₂_sub := htree.splitSide_adj_subset huv hua₂ ha₂v
  have hb₁_sub := htree.splitSide_adj_subset huv.symm hvb₁ hb₁u
  have hb₂_sub := htree.splitSide_adj_subset huv.symm hvb₂ hb₂u
  have hdisj_uv := htree.disjoint_splitSide huv
  have hx₁₂ : x₁ ≠ x₂ := fun h ↦ Set.disjoint_left.mp hda₁₂ hx₁ (h ▸ hx₂)
  have hy₁₂ : y₁ ≠ y₂ := fun h ↦ Set.disjoint_left.mp hdb₁₂ hy₁ (h ▸ hy₂)
  have hx₁y₁ : x₁ ≠ y₁ := fun h ↦
    Set.disjoint_left.mp hdisj_uv (ha₁_sub hx₁) (hb₁_sub (h ▸ hy₁))
  have hx₁y₂ : x₁ ≠ y₂ := fun h ↦
    Set.disjoint_left.mp hdisj_uv (ha₁_sub hx₁) (hb₂_sub (h ▸ hy₂))
  have hx₂y₁ : x₂ ≠ y₁ := fun h ↦
    Set.disjoint_left.mp hdisj_uv (ha₂_sub hx₂) (hb₁_sub (h ▸ hy₁))
  have hx₂y₂ : x₂ ≠ y₂ := fun h ↦
    Set.disjoint_left.mp hdisj_uv (ha₂_sub hx₂) (hb₂_sub (h ▸ hy₂))
  let q := Quartet.ofFour x₁ x₂ y₁ y₂ hx₁₂ hy₁₂ hx₁y₁ hx₁y₂ hx₂y₁ hx₂y₂
  have hT_disp : T.DisplaysQuartet leaf q := by
    rw [displaysQuartet_iff_of_eq (Quartet.toSym2_ofFour x₁ x₂ y₁ y₂
      hx₁₂ hy₁₂ hx₁y₁ hx₁y₂ hx₂y₁ hx₂y₂)]
    have hnot_uv : ¬(T.deleteEdges {s(u, v)}).Reachable u v := fun ⟨p⟩ ↦ by
      have hp : ∀ {a b : V}, (T.deleteEdges {s(u, v)}).Walk a b →
          (a ∈ htree.splitSide u v ↔ b ∈ htree.splitSide u v) := fun w ↦ by
        induction w with
        | nil => exact Iff.rfl
        | @cons a b _ hab _ ih =>
          rw [deleteEdges_adj, Set.mem_singleton_iff] at hab
          exact (htree.mem_splitSide_iff_of_adj_ne huv hab.1 hab.2).trans ih
      exact htree.notMem_splitSide_of_adj huv ((hp p).mp (htree.self_mem_splitSide u v))
    have hcomp_ne : (T.deleteEdges {s(u, v)}).connectedComponentMk u ≠
        (T.deleteEdges {s(u, v)}).connectedComponentMk v :=
      fun heq ↦ hnot_uv (ConnectedComponent.exact heq)
    have hleft := htree.verts_subtreeHull_subset_connectedComponent_deleteEdges {s(u, v)}
      (u := u) (S := leaf '' (s(x₁, x₂) : Set X)) (by
        rintro _ ⟨x, hx, rfl⟩
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact htree.reachable_deleteEdges_of_mem_splitSide huv (ha₁_sub hx₁)
        · exact htree.reachable_deleteEdges_of_mem_splitSide huv (ha₂_sub hx₂))
    have hright := htree.verts_subtreeHull_subset_connectedComponent_deleteEdges {s(u, v)}
      (u := v) (S := leaf '' (s(y₁, y₂) : Set X)) (by
        rintro _ ⟨y, hy, rfl⟩
        rcases Sym2.mem_iff.mp hy with rfl | rfl
        · simpa [Sym2.eq_swap] using
            htree.reachable_deleteEdges_of_mem_splitSide huv.symm (hb₁_sub hy₁)
        · simpa [Sym2.eq_swap] using
            htree.reachable_deleteEdges_of_mem_splitSide huv.symm (hb₂_sub hy₂))
    exact Set.disjoint_of_subset hleft hright
      ((T.deleteEdges {s(u, v)}).pairwise_disjoint_supp_connectedComponent hcomp_ne)
  let G' := nniSwap T u v a₂ b₁
  have hG'_tree : G'.IsTree := isTree_nniSwap htree huv hua₂ ha₂v hvb₁ hb₁u
  let L : Set V := (htree.splitSide u v \ htree.splitSide a₂ u) ∪ htree.splitSide b₁ v
  have hstepL : ∀ {x y : V}, (G'.deleteEdges {s(u, v)}).Adj x y → (x ∈ L ↔ y ∈ L) := by
    intro x y hadj
    rw [deleteEdges_adj, Set.mem_singleton_iff, nniSwap_adj] at hadj
    rcases hadj with ⟨⟨hxy, h1, h2⟩ | ⟨h1 | h2, _⟩, hne_uv⟩
    · have huv_iff := htree.mem_splitSide_iff_of_adj_ne huv hxy hne_uv
      have hua₂_iff := htree.mem_splitSide_iff_of_adj_ne hua₂.symm hxy
        (Sym2.eq_swap (a := a₂) (b := u) ▸ h1)
      have hvb₁_iff := htree.mem_splitSide_iff_of_adj_ne hvb₁.symm hxy
        (Sym2.eq_swap (a := b₁) (b := v) ▸ h2)
      simp only [L, Set.mem_union, Set.mem_sdiff, huv_iff, hua₂_iff, hvb₁_iff]
    · have hvL : v ∉ L := fun h ↦ h.elim (fun h1 ↦ htree.notMem_splitSide_of_adj huv h1.1)
        (htree.notMem_splitSide_of_adj hvb₁.symm)
      have ha₂L : a₂ ∉ L := fun h ↦ h.elim (fun h1 ↦ h1.2 (htree.self_mem_splitSide a₂ u))
        (fun h2 ↦ Set.disjoint_left.mp hdisj_uv
          (ha₂_sub (htree.self_mem_splitSide a₂ u)) (hb₁_sub h2))
      rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hvL, ha₂L]
    · have huL : u ∈ L := Or.inl ⟨htree.self_mem_splitSide u v,
        htree.notMem_splitSide_of_adj hua₂.symm⟩
      have hb₁L : b₁ ∈ L := Or.inr (htree.self_mem_splitSide b₁ v)
      rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [huL, hb₁L]
  have hwalkL : ∀ {x y : V}, (G'.deleteEdges {s(u, v)}).Reachable x y → (x ∈ L ↔ y ∈ L) := by
    rintro x y ⟨w⟩
    induction w with
    | nil => exact Iff.rfl
    | cons hadj _ ih => exact (hstepL hadj).trans ih
  have hx₁L : leaf x₁ ∈ L := Or.inl ⟨ha₁_sub hx₁, fun h ↦ Set.disjoint_left.mp hda₁₂ hx₁ h⟩
  have hy₁L : leaf y₁ ∈ L := Or.inr hy₁
  have hx₂nL : leaf x₂ ∉ L := fun h ↦ h.elim (fun h1 ↦ h1.2 hx₂)
    (fun h2 ↦ Set.disjoint_left.mp hdisj_uv (ha₂_sub hx₂) (hb₁_sub h2))
  have hy₂nL : leaf y₂ ∉ L := fun h ↦ h.elim
    (fun h1 ↦ Set.disjoint_left.mp hdisj_uv h1.1 (hb₂_sub hy₂))
    (fun h2 ↦ Set.disjoint_left.mp hdb₁₂ h2 hy₂)
  have hu_in : ∀ {a b : X}, a ≠ b → leaf a ∈ L → leaf b ∉ L →
      u ∈ (G'.subtreeHull (leaf '' (s(a, b) : Set X))).verts := fun {a b} hab ha hb ↦ by
    rw [hG'_tree.verts_subtreeHull_pair_image hab, IsTree.mem_verts_pathSubgraph_iff]
    exact Walk.fst_mem_support_of_mem_edges (hG'_tree.uniquePath (leaf a) (leaf b))
      ((hG'_tree.uniquePath (leaf a) (leaf b)).mem_edges_of_not_reachable_deleteEdges
        fun hr ↦ hb ((hwalkL hr).mp ha))
  rintro ⟨iso⟩
  have hdisj := (iso.displaysQuartet_iff (q := q)).mp hT_disp s(x₁, x₂) s(y₁, y₂)
    (Quartet.toSym2_ofFour x₁ x₂ y₁ y₂ hx₁₂ hy₁₂ hx₁y₁ hx₁y₂ hx₂y₁ hx₂y₂)
  exact Set.disjoint_left.mp hdisj (hu_in hx₁₂ hx₁L hx₂nL) (hu_in hy₁₂ hy₁L hy₂nL)

/-- **NNI convexity-preservation dichotomy**: a `T`-convex character `χ` remains convex on
`nniSwap T u v a₂ b₁` whenever `u` and `v` do not belong to the subtree hulls of two distinct
parts of `χ`. -/
theorem isConvexCharacter_nniSwap_of_not_separated [Finite V] [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} (hT : T.IsTree) {leaf : X ↪ V}
    {u v a₂ b₁ : V} (huv : T.Adj u v) (hua₂ : T.Adj u a₂) (ha₂v : a₂ ≠ v)
    (hvb₁ : T.Adj v b₁) (hb₁u : b₁ ≠ u)
    {χ : Finpartition (Finset.univ : Finset X)} (hχ : T.IsConvexCharacter leaf χ)
    (hnot : ¬∃ A ∈ χ.parts, ∃ B ∈ χ.parts, A ≠ B ∧
      u ∈ (T.subtreeHull (leaf '' (A : Set X))).verts ∧
      v ∈ (T.subtreeHull (leaf '' (B : Set X))).verts) :
    (nniSwap T u v a₂ b₁).IsConvexCharacter leaf χ := by
  classical
  let G' := nniSwap T u v a₂ b₁
  have hG'_tree : G'.IsTree := isTree_nniSwap hT huv hua₂ ha₂v hvb₁ hb₁u
  obtain ⟨huv_ne, hua₂_ne, hub₁_ne, hva₂_ne, -, -, -, -⟩ :=
    hT.nni_distinct_and_nonadj huv hua₂ ha₂v hvb₁ hb₁u
  have hG'_uv : G'.Adj u v := nniSwap_adj.mpr (Or.inl ⟨huv,
    by simp [hua₂_ne, ha₂v.symm], by simp [huv_ne, hb₁u.symm]⟩)
  have hG'_va₂ : G'.Adj v a₂ := nniSwap_adj.mpr (Or.inr ⟨Or.inl rfl, hva₂_ne⟩)
  have hG'_ub₁ : G'.Adj u b₁ := nniSwap_adj.mpr (Or.inr ⟨Or.inr rfl, hub₁_ne⟩)
  let S : Finset X → Set V := fun A ↦ (T.subtreeHull (leaf '' (A : Set X))).verts
  let U : Set V := ⋃ B ∈ χ.parts, S B
  let S' : Finset X → Set V := fun A ↦
    if u ∈ S A ∧ v ∉ U then insert v (S A)
    else if v ∈ S A ∧ u ∉ U then insert u (S A)
    else S A
  have hsub_S' : ∀ A : Finset X, S A ⊆ S' A := fun A ↦ by
    dsimp only [S']; split_ifs <;> [exact Set.subset_insert _ _;
      exact Set.subset_insert _ _; exact Set.Subset.rfl]
  have hS'_disj : (χ.parts : Set (Finset X)).Pairwise fun A B ↦ Disjoint (S' A) (S' B) := by
    intro A hA B hB hAB
    rw [Set.disjoint_left]
    intro z hzA hzB
    have hdisjAB := hχ hA hB hAB
    have hz_in : ∀ {C : Finset X}, C ∈ χ.parts → z ∈ S' C →
        z ∈ S C ∨ (z = v ∧ u ∈ S C ∧ v ∉ U) ∨ (z = u ∧ v ∈ S C ∧ u ∉ U) := fun _ hzC ↦ by
      dsimp only [S'] at hzC
      split_ifs at hzC with h1 h2
      · exact (Set.mem_insert_iff.mp hzC).elim (fun h ↦ Or.inr (Or.inl ⟨h, h1⟩)) Or.inl
      · exact (Set.mem_insert_iff.mp hzC).elim (fun h ↦ Or.inr (Or.inr ⟨h, h2⟩)) Or.inl
      · exact Or.inl hzC
    rcases hz_in hA hzA with hzSA | ⟨rfl, huA, hvU⟩ | ⟨rfl, hvA, huU⟩ <;>
      rcases hz_in hB hzB with hzSB | ⟨hzv, huB, hvU'⟩ | ⟨hzu, hvB, huU'⟩
    · exact Set.disjoint_left.mp hdisjAB hzSA hzSB
    · exact hvU' (Set.mem_biUnion hA (hzv ▸ hzSA))
    · exact huU' (Set.mem_biUnion hA (hzu ▸ hzSA))
    · exact hvU (Set.mem_biUnion hB hzSB)
    · exact Set.disjoint_left.mp hdisjAB huA huB
    · exact hvU (Set.mem_biUnion hB (hzu ▸ hvB))
    · exact huU (Set.mem_biUnion hB hzSB)
    · exact huU (Set.mem_biUnion hB (hzv ▸ huB))
    · exact Set.disjoint_left.mp hdisjAB hvA hvB
  have hS'_conn : ∀ A ∈ χ.parts, (G'.induce (S' A)).Connected := fun A hA ↦ by
    obtain ⟨a, ha⟩ := χ.nonempty_of_mem_parts hA
    have haS : leaf a ∈ S A := subset_verts_subtreeHull T _ ⟨a, ha, rfl⟩
    have haS' : leaf a ∈ S' A := hsub_S' A haS
    have hv_in : u ∈ S A → v ∈ S' A := fun huA ↦ by
      dsimp only [S']
      split_ifs with h1 h2
      · exact Set.mem_insert v _
      · exact (h2.2 (Set.mem_biUnion hA huA)).elim
      · push Not at h1
        obtain ⟨B, hB, hvB⟩ := Set.mem_iUnion₂.mp (h1 huA)
        by_cases hAB : A = B
        · exact hAB ▸ hvB
        · exact (hnot ⟨A, hA, B, hB, hAB, huA, hvB⟩).elim
    have hu_in : v ∈ S A → u ∈ S' A := fun hvA ↦ by
      dsimp only [S']
      split_ifs with h1 h2
      · exact Set.mem_insert_of_mem v h1.1
      · exact Set.mem_insert u _
      · push Not at h1 h2
        obtain ⟨B, hB, huB⟩ := Set.mem_iUnion₂.mp (h2 hvA)
        by_cases hAB : A = B
        · exact hAB ▸ huB
        · exact (hnot ⟨B, hB, A, hA, fun h ↦ hAB h.symm, huB, hvA⟩).elim
    have hTconn : (T.induce (S A)).Connected := by
      have hsub := hT.isSubtree_subtreeHull (A := leaf '' (A : Set X)) ⟨leaf a, a, ha, rfl⟩
      let f : (T.subtreeHull (leaf '' (A : Set X))).coe →g T.induce (S A) :=
        ⟨fun z ↦ ⟨z.val, z.property⟩, fun h ↦ (T.subtreeHull _).adj_sub h⟩
      exact hsub.isTree.connected.map f fun ⟨z, hz⟩ ↦ ⟨⟨z, hz⟩, rfl⟩
    have hreroute : ∀ {p q : V} (hp : p ∈ S A) (hq : q ∈ S A) {x y z : V},
        x ∈ S' A → y ∈ S' A → z ∈ S' A →
        G'.Adj x y → G'.Adj y z → s(p, q) = s(x, z) →
        (G'.induce (S' A)).Reachable ⟨p, hsub_S' A hp⟩ ⟨q, hsub_S' A hq⟩ := by
      intro p q hp hq x y z hx hy hz hxy hyz hs
      have h1' : (G'.induce (S' A)).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
      have h2' : (G'.induce (S' A)).Adj ⟨y, hy⟩ ⟨z, hz⟩ := hyz
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h1'.reachable.trans h2'.reachable
      · exact h2'.symm.reachable.trans h1'.symm.reachable
    have hreach_S : ∀ x y : S A,
        (G'.induce (S' A)).Reachable ⟨x.val, hsub_S' A x.property⟩
          ⟨y.val, hsub_S' A y.property⟩ := by
      intro x y
      obtain ⟨w⟩ := hTconn x y
      induction w with
      | nil => exact Reachable.rfl
      | @cons p q r hpq _ ih =>
        refine Reachable.trans ?_ ih
        change T.Adj p.val q.val at hpq
        by_cases h1 : s(p.val, q.val) = s(u, a₂)
        · have huS : u ∈ S A := by
            rcases Sym2.eq_iff.mp h1 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact p.property; exact
                q.property]
          have ha₂S : a₂ ∈ S A := by
            rcases Sym2.eq_iff.mp h1 with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> [exact q.property; exact
                p.property]
          exact hreroute p.property q.property (hsub_S' A huS) (hv_in huS) (hsub_S' A ha₂S)
            hG'_uv hG'_va₂ h1
        · by_cases h2 : s(p.val, q.val) = s(v, b₁)
          · have hvS : v ∈ S A := by
              rcases Sym2.eq_iff.mp h2 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact p.property; exact
                  q.property]
            have hb₁S : b₁ ∈ S A := by
              rcases Sym2.eq_iff.mp h2 with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> [exact q.property; exact
                  p.property]
            exact hreroute p.property q.property (hsub_S' A hvS) (hu_in hvS) (hsub_S' A hb₁S)
              hG'_uv.symm hG'_ub₁ h2
          · exact Adj.reachable (nniSwap_adj.mpr (Or.inl ⟨hpq, h1, h2⟩))
    refine (connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨⟨leaf a, haS'⟩⟩⟩
    have hreach_base : ∀ z : S' A, (G'.induce (S' A)).Reachable ⟨leaf a, haS'⟩ z := fun ⟨z, hz⟩ ↦ by
      by_cases hzS : z ∈ S A
      · exact hreach_S ⟨leaf a, haS⟩ ⟨z, hzS⟩
      · dsimp only [S'] at hz
        split_ifs at hz with h1 h2
        · rcases Set.mem_insert_iff.mp hz with rfl | hz
          · exact (hreach_S ⟨leaf a, haS⟩ ⟨u, h1.1⟩).trans
              (Adj.reachable (show (G'.induce (S' A)).Adj ⟨u, hsub_S' A h1.1⟩ ⟨z, _⟩ from hG'_uv))
          · exact (hzS hz).elim
        · rcases Set.mem_insert_iff.mp hz with rfl | hz
          · exact (hreach_S ⟨leaf a, haS⟩ ⟨v, h2.1⟩).trans
              (Adj.reachable (show (G'.induce (S' A)).Adj ⟨v, hsub_S' A h2.1⟩ ⟨z, _⟩
                from hG'_uv.symm))
          · exact (hzS hz).elim
        · exact (hzS hz).elim
    exact (hreach_base x).symm.trans (hreach_base y)
  intro A hA B hB hAB
  have hsubHull : ∀ C ∈ χ.parts,
      (G'.subtreeHull (leaf '' (C : Set X))).verts ⊆ S' C := fun C hC ↦ by
    let H : G'.Subgraph := (⊤ : G'.Subgraph).induce (S' C)
    have hH : H.IsSubtree := by
      rw [Subgraph.isSubtree_def, ← induce_eq_coe_induce_top]
      exact ⟨hS'_conn C hC, hG'_tree.isAcyclic.induce _⟩
    exact (subtreeHull_le_of_isSubtree hH ((subset_verts_subtreeHull T _).trans (hsub_S' C))).1
  exact Set.disjoint_of_subset (hsubHull A hA) (hsubHull B hB) (hS'_disj hA hB hAB)

end NNISwap

/-! ### 3. Separated Internal Edges, Quotient Forest, and Semple–Steel Lower Bound -/

section SempleSteelBound

variable {V X : Type*}

/-- The set of internal edges of `(T, leaf)` whose endpoints lie in the subtree hulls of two
distinct parts of the character `χ`. -/
@[expose] def separatedInternalEdges [Fintype X] [DecidableEq X]
    (T : SimpleGraph V) (leaf : X ↪ V)
    (χ : Finpartition (Finset.univ : Finset X)) : Set (Sym2 V) :=
  {e ∈ T.internalEdgeSet | ∃ u v : V, e = s(u, v) ∧
    ∃ A ∈ χ.parts, ∃ B ∈ χ.parts, A ≠ B ∧
      u ∈ (T.subtreeHull (leaf '' (A : Set X))).verts ∧
      v ∈ (T.subtreeHull (leaf '' (B : Set X))).verts}

theorem separatedInternalEdges_def [Fintype X] [DecidableEq X]
    (T : SimpleGraph V) (leaf : X ↪ V)
    (χ : Finpartition (Finset.univ : Finset X)) :
    separatedInternalEdges T leaf χ =
      {e ∈ T.internalEdgeSet | ∃ u v : V, e = s(u, v) ∧
        ∃ A ∈ χ.parts, ∃ B ∈ χ.parts, A ≠ B ∧
          u ∈ (T.subtreeHull (leaf '' (A : Set X))).verts ∧
          v ∈ (T.subtreeHull (leaf '' (B : Set X))).verts} :=
  rfl

theorem mem_separatedInternalEdges_iff [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V}
    {χ : Finpartition (Finset.univ : Finset X)} {e : Sym2 V} :
    e ∈ separatedInternalEdges T leaf χ ↔
      e ∈ T.internalEdgeSet ∧ ∃ u v : V, e = s(u, v) ∧
        ∃ A ∈ χ.parts, ∃ B ∈ χ.parts, A ≠ B ∧
          u ∈ (T.subtreeHull (leaf '' (A : Set X))).verts ∧
          v ∈ (T.subtreeHull (leaf '' (B : Set X))).verts :=
  Iff.rfl

/-- The quotient graph on the parts of `χ`: two distinct parts `A` and `B` are adjacent iff there
exists an edge of `T` joining a vertex of `T.subtreeHull (leaf '' A)` to a vertex of
`T.subtreeHull (leaf '' B)`. -/
@[expose] def characterQuotientGraph [Fintype X] [DecidableEq X]
    (T : SimpleGraph V) (leaf : X ↪ V)
    (χ : Finpartition (Finset.univ : Finset X)) : SimpleGraph χ.parts where
  Adj A B := A ≠ B ∧
    ∃ u ∈ (T.subtreeHull (leaf '' (A.val : Set X))).verts,
    ∃ v ∈ (T.subtreeHull (leaf '' (B.val : Set X))).verts,
      T.Adj u v
  symm := ⟨fun _ _ ⟨hne, u, hu, v, hv, huv⟩ ↦ ⟨hne.symm, v, hv, u, hu, huv.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem characterQuotientGraph_def [Fintype X] [DecidableEq X]
    (T : SimpleGraph V) (leaf : X ↪ V)
    (χ : Finpartition (Finset.univ : Finset X)) (A B : χ.parts) :
    (characterQuotientGraph T leaf χ).Adj A B ↔
      A ≠ B ∧
        ∃ u ∈ (T.subtreeHull (leaf '' (A.val : Set X))).verts,
        ∃ v ∈ (T.subtreeHull (leaf '' (B.val : Set X))).verts,
          T.Adj u v :=
  Iff.rfl

theorem characterQuotientGraph_adj [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V}
    {χ : Finpartition (Finset.univ : Finset X)} {A B : χ.parts} :
    (characterQuotientGraph T leaf χ).Adj A B ↔
      A ≠ B ∧
        ∃ u ∈ (T.subtreeHull (leaf '' (A.val : Set X))).verts,
        ∃ v ∈ (T.subtreeHull (leaf '' (B.val : Set X))).verts,
          T.Adj u v :=
  Iff.rfl

private theorem IsConvexCharacter.subtreeHull_subset_splitSide [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} (hT : T.IsTree) {leaf : X ↪ V}
    {χ : Finpartition (Finset.univ : Finset X)} (hχ : T.IsConvexCharacter leaf χ)
    {A B : Finset X} (hA : A ∈ χ.parts) (hB : B ∈ χ.parts) (hAB : A ≠ B)
    {u v : V} (huv : T.Adj u v)
    (hu : u ∈ (T.subtreeHull (leaf '' (A : Set X))).verts)
    (hv : v ∈ (T.subtreeHull (leaf '' (B : Set X))).verts) :
    (∀ C ∈ χ.parts,
      (T.subtreeHull (leaf '' (C : Set X))).verts ⊆ hT.splitSide u v ∨
        (T.subtreeHull (leaf '' (C : Set X))).verts ⊆ hT.splitSide v u) ∧
      (T.subtreeHull (leaf '' (A : Set X))).verts ⊆ hT.splitSide u v ∧
      (T.subtreeHull (leaf '' (B : Set X))).verts ⊆ hT.splitSide v u := by
  have hpart : ∀ C ∈ χ.parts,
      (T.subtreeHull (leaf '' (C : Set X))).verts ⊆ hT.splitSide u v ∨
        (T.subtreeHull (leaf '' (C : Set X))).verts ⊆ hT.splitSide v u := fun C hC ↦ by
    by_contra hboth
    rw [not_or, Set.not_subset, Set.not_subset] at hboth
    rcases hboth with ⟨⟨w₂, hw₂C, hw₂_not⟩, ⟨w₁, hw₁C, hw₁_not⟩⟩
    rw [← Set.mem_compl_iff, hT.compl_splitSide huv] at hw₂_not
    rw [← Set.mem_compl_iff, hT.compl_splitSide huv.symm] at hw₁_not
    obtain ⟨c, hc⟩ := χ.nonempty_of_mem_parts hC
    have hsub := hT.isSubtree_subtreeHull (A := leaf '' (C : Set X)) ⟨leaf c, c, hc, rfl⟩
    obtain ⟨p⟩ := hsub.isTree.connected ⟨w₁, hw₁C⟩ ⟨w₂, hw₂C⟩
    have hcross : ∀ {a b : (T.subtreeHull (leaf '' (C : Set X))).verts}
        (q : (T.subtreeHull (leaf '' (C : Set X))).coe.Walk a b),
        a.val ∈ hT.splitSide u v → b.val ∈ hT.splitSide v u →
        u ∈ (T.subtreeHull (leaf '' (C : Set X))).verts ∧
          v ∈ (T.subtreeHull (leaf '' (C : Set X))).verts := fun q ha hb ↦ by
      induction q with
      | nil => exact (Set.disjoint_left.mp (hT.disjoint_splitSide huv) ha hb).elim
      | @cons x y z hxy q' ih =>
        by_cases hy : y.val ∈ hT.splitSide u v
        · exact ih hy hb
        · rw [← Set.mem_compl_iff, hT.compl_splitSide huv] at hy
          obtain ⟨hxu, hyv⟩ := hT.eq_endpoints_of_adj_of_mem_splitSide huv
            ((T.subtreeHull _).adj_sub hxy) ha hy
          exact ⟨hxu ▸ x.property, hyv ▸ y.property⟩
    obtain ⟨huC, hvC⟩ := hcross p hw₁_not hw₂_not
    have hCA : C = A := by_contra fun hne ↦ Set.disjoint_left.mp (hχ hC hA hne) huC hu
    have hCB : C = B := by_contra fun hne ↦ Set.disjoint_left.mp (hχ hC hB hne) hvC hv
    exact hAB (hCA.symm.trans hCB)
  have hsubA : (T.subtreeHull (leaf '' (A : Set X))).verts ⊆ hT.splitSide u v :=
    (hpart A hA).elim id fun h ↦ (hT.notMem_splitSide_of_adj huv.symm (h hu)).elim
  have hsubB : (T.subtreeHull (leaf '' (B : Set X))).verts ⊆ hT.splitSide v u :=
    (hpart B hB).elim (fun h ↦ (hT.notMem_splitSide_of_adj huv (h hv)).elim) id
  exact ⟨hpart, hsubA, hsubB⟩

/-- For any `T`-convex character `χ`, the quotient graph `characterQuotientGraph T leaf χ` is
acyclic. -/
theorem isAcyclic_characterQuotientGraph [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} (hT : T.IsTree) {leaf : X ↪ V}
    {χ : Finpartition (Finset.univ : Finset X)} (hχ : T.IsConvexCharacter leaf χ) :
    (characterQuotientGraph T leaf χ).IsAcyclic := by
  classical
  let Q := characterQuotientGraph T leaf χ
  refine isAcyclic_iff_forall_adj_isBridge.mpr fun A B hAB ↦ ?_
  rw [isBridge_iff]
  obtain ⟨hne, u, hu, v, hv, huv⟩ := (characterQuotientGraph_adj).mp hAB
  obtain ⟨hpart, hsubA, _⟩ :=
    hχ.subtreeHull_subset_splitSide hT A.property B.property (fun h ↦ hne (Subtype.ext h)) huv hu hv
  let side : χ.parts → Bool := fun C ↦
    decide ((T.subtreeHull (leaf '' (C.val : Set X))).verts ⊆ hT.splitSide u v)
  have hsideA : side A = true := decide_eq_true hsubA
  have hsideB : side B = false := decide_eq_false fun h ↦
    hT.notMem_splitSide_of_adj huv (h hv)
  have hstep : ∀ {C D : χ.parts}, (Q.deleteEdges {s(A, B)}).Adj C D → side C = side D := by
    intro C D hCD
    rw [deleteEdges_adj, Set.mem_singleton_iff] at hCD
    by_contra hdiff
    have hhelper : ∀ {P R : χ.parts}, Q.Adj P R → side P = true → side R = false →
        P = A ∧ R = B := fun {P R} hPR hP hR ↦ by
      obtain ⟨-, x, hx, y, hy, hxy⟩ := (characterQuotientGraph_adj).mp hPR
      have hsubP : (T.subtreeHull (leaf '' (P.val : Set X))).verts ⊆ hT.splitSide u v :=
        of_decide_eq_true hP
      have hsubR : (T.subtreeHull (leaf '' (R.val : Set X))).verts ⊆ hT.splitSide v u :=
        (hpart R.val R.property).elim (fun h1 ↦ (of_decide_eq_false hR h1).elim) id
      obtain ⟨rfl, rfl⟩ := hT.eq_endpoints_of_adj_of_mem_splitSide huv hxy (hsubP hx) (hsubR hy)
      exact ⟨Subtype.ext (by_contra fun hne' ↦ Set.disjoint_left.mp
          (hχ P.property A.property hne') hx hu),
        Subtype.ext (by_contra fun hne' ↦ Set.disjoint_left.mp
            (hχ R.property B.property hne') hy hv)⟩
    cases hC : side C <;> cases hD : side D
    · exact (hdiff (hC.trans hD.symm)).elim
    · obtain ⟨rfl, rfl⟩ := hhelper hCD.1.symm hD hC; exact hCD.2 Sym2.eq_swap
    · obtain ⟨rfl, rfl⟩ := hhelper hCD.1 hC hD; exact hCD.2 rfl
    · exact (hdiff (hC.trans hD.symm)).elim
  rintro ⟨w⟩
  have hpres : ∀ {C D : χ.parts}, (Q.deleteEdges {s(A, B)}).Walk C D → side C = side D := by
    intro C D q
    induction q with
    | nil => rfl
    | cons h _ ih => exact (hstep h).trans ih
  have := hpres w
  rw [hsideA, hsideB] at this
  exact Bool.noConfusion this

/-- Any `T`-convex character `χ` separates at most `χ.parts.card - 1` internal edges of `T`. -/
theorem ncard_separatedInternalEdges_le [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} (hT : T.IsTree) {leaf : X ↪ V}
    {χ : Finpartition (Finset.univ : Finset X)} (hχ : T.IsConvexCharacter leaf χ) :
    (separatedInternalEdges T leaf χ).ncard ≤ χ.parts.card - 1 := by
  classical
  by_cases hempty : χ.parts = ∅
  · have hsub : separatedInternalEdges T leaf χ = ∅ := by
      ext e; simp [mem_separatedInternalEdges_iff, hempty]
    rw [hsub, Set.ncard_empty]
    exact Nat.zero_le _
  · have hne : Nonempty χ.parts :=
      ⟨⟨_, (Finset.ne_empty_iff_nonempty.mp hempty).choose_spec⟩⟩
    let Q := characterQuotientGraph T leaf χ
    have hbound : Q.edgeSet.ncard + 1 ≤ Nat.card χ.parts :=
      (isAcyclic_characterQuotientGraph hT hχ).ncard_edgeSet_add_one_le_card
    have hcard_parts : Nat.card χ.parts = χ.parts.card :=
      Nat.card_eq_fintype_card.trans (Fintype.card_coe _)
    let Witness (e : separatedInternalEdges T leaf χ) :=
      { p : χ.parts × χ.parts // p.1 ≠ p.2 ∧ ∃ u v : V, e.val = s(u, v) ∧ T.Adj u v ∧
        u ∈ (T.subtreeHull (leaf '' (p.1.val : Set X))).verts ∧
        v ∈ (T.subtreeHull (leaf '' (p.2.val : Set X))).verts }
    have hwit : ∀ e : separatedInternalEdges T leaf χ, Nonempty (Witness e) := by
      rintro ⟨e, he_int, u, v, rfl, A, hA, B, hB, hAB, hu, hv⟩
      exact ⟨⟨(⟨A, hA⟩, ⟨B, hB⟩), fun h ↦ hAB (congrArg Subtype.val h), u, v, rfl,
        T.mem_edgeSet.mp he_int.1, hu, hv⟩⟩
    let pick : ∀ e : separatedInternalEdges T leaf χ, Witness e := fun e ↦
      Classical.choice (hwit e)
    let f : separatedInternalEdges T leaf χ → Q.edgeSet := fun e ↦
      let w := pick e
      ⟨s(w.val.1, w.val.2), w.property.1,
        by obtain ⟨u, v, -, huv, hu, hv⟩ := w.property.2; exact ⟨u, hu, v, hv, huv⟩⟩
    have hf_inj : Function.Injective f := by
      intro e₁ e₂ heq
      have hs : s((pick e₁).val.1, (pick e₁).val.2) = s((pick e₂).val.1, (pick e₂).val.2) :=
        congrArg Subtype.val heq
      rcases (pick e₁).property with ⟨hne₁, u₁, v₁, he₁, huv₁, hu₁, hv₁⟩
      rcases (pick e₂).property with ⟨_, u₂, v₂, he₂, huv₂, hu₂, hv₂⟩
      obtain ⟨-, hsubA₁, hsubB₁⟩ := hχ.subtreeHull_subset_splitSide hT (pick e₁).val.1.property
        (pick e₁).val.2.property (fun h ↦ hne₁ (Subtype.ext h)) huv₁ hu₁ hv₁
      rcases Sym2.eq_iff.mp hs with ⟨hPA, hPB⟩ | ⟨hPA, hPB⟩
      · obtain ⟨rfl, rfl⟩ := hT.eq_endpoints_of_adj_of_mem_splitSide huv₁ huv₂
          (hsubA₁ (congrArg Subtype.val hPA ▸ hu₂)) (hsubB₁ (congrArg Subtype.val hPB ▸ hv₂))
        exact Subtype.ext (he₁.trans he₂.symm)
      · obtain ⟨rfl, rfl⟩ := hT.eq_endpoints_of_adj_of_mem_splitSide huv₁ huv₂.symm
          (hsubA₁ (congrArg Subtype.val hPA ▸ hv₂)) (hsubB₁ (congrArg Subtype.val hPB ▸ hu₂))
        exact Subtype.ext (he₁.trans (Sym2.eq_swap.trans he₂.symm))
    have hle_Q : (separatedInternalEdges T leaf χ).ncard ≤ Q.edgeSet.ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_le_card_of_injective f hf_inj
    omega

private theorem exists_xTreeIso_fin {T : SimpleGraph V} {leaf : X ↪ V} [Finite V] :
    ∃ (T' : SimpleGraph (Fin (Nat.card V))) (leaf' : X ↪ Fin (Nat.card V)),
      Nonempty (XTreeIso T leaf T' leaf') := by
  classical
  have hfinV : Fintype V := Fintype.ofFinite V
  let σ : V ≃ Fin (Nat.card V) :=
    (Fintype.equivFin V).trans (finCongr Nat.card_eq_fintype_card.symm)
  exact ⟨T.comap σ.symm, leaf.trans σ.toEmbedding, ⟨⟨⟨σ, by simp⟩, fun _ ↦ rfl⟩⟩⟩

/-- If `C` defines a finite binary phylogenetic `X`-tree `(T, leaf)` among binary trees, then
every internal edge of `T` is separated by at least one character in `C`. -/
theorem exists_mem_separatedInternalEdges_of_definesByBinaryCharacters
    [Finite V] [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    {C : Finset (Finpartition (Finset.univ : Finset X))}
    (hdef : T.DefinesByBinaryCharacters leaf C)
    {e : Sym2 V} (he : e ∈ T.internalEdgeSet) :
    ∃ χ ∈ C, e ∈ separatedInternalEdges T leaf χ := by
  classical
  obtain ⟨u, v, a₁, a₂, b₁, b₂, he_eq, huv, hua₁, hua₂, ha₁₂, ha₁v, ha₂v,
    hvb₁, hvb₂, hb₁₂, hb₁u, hb₂u, -, -⟩ := exists_neighbors_of_mem_internalEdgeSet hT he
  by_contra hno
  push Not at hno
  let G' := nniSwap T u v a₂ b₁
  have hG'_bin : G'.IsBinaryPhylogeneticXTree leaf :=
    isBinaryPhylogeneticXTree_nniSwap hT huv hua₂ ha₂v hvb₁ hb₁u
  have hG'_conv : ∀ χ ∈ C, G'.IsConvexCharacter leaf χ := fun χ hχ ↦
    isConvexCharacter_nniSwap_of_not_separated hT.isTree huv hua₂ ha₂v hvb₁ hb₁u
      (hdef.1 χ hχ) fun ⟨A, hA, B, hB, hAB, huA, hvB⟩ ↦
        hno χ hχ ⟨he, u, v, he_eq, A, hA, B, hB, hAB, huA, hvB⟩
  obtain ⟨T'', leaf'', ⟨iso⟩⟩ := exists_xTreeIso_fin (T := G') (leaf := leaf)
  obtain ⟨isoT⟩ := hdef.2 ((iso.isBinaryPhylogeneticXTree_iff).mp hG'_bin)
    fun χ hχ ↦ (iso.isConvexCharacter_iff).mp (hG'_conv χ hχ)
  exact not_nonempty_xTreeIso_nniSwap hT.toIsPhylogeneticXTree huv hua₁ ha₁v hua₂ ha₂v ha₁₂
    hvb₁ hb₁u hvb₂ hb₂u hb₁₂ ⟨isoT.trans iso.symm⟩

/-- **Semple–Steel sum lower bound** for binary-only character definability: the number of
internal edges of `T` is at most `∑ χ ∈ C, (χ.parts.card - 1)`. -/
theorem semple_steel_lower_bound_sum [Finite V] [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    {C : Finset (Finpartition (Finset.univ : Finset X))}
    (hdef : T.DefinesByBinaryCharacters leaf C) :
    T.internalEdgeSet.ncard ≤ ∑ χ ∈ C, (χ.parts.card - 1) := by
  classical
  have hsub : T.internalEdgeSet ⊆ ⋃ χ ∈ C, separatedInternalEdges T leaf χ := fun e he ↦ by
    obtain ⟨χ, hχ, heχ⟩ := exists_mem_separatedInternalEdges_of_definesByBinaryCharacters hT hdef he
    exact Set.mem_biUnion hχ heχ
  have hfin : ∀ χ ∈ C, (separatedInternalEdges T leaf χ).Finite := fun _ _ ↦ Set.toFinite _
  have hbiUnion_le : ∀ s : Finset (Finpartition (Finset.univ : Finset X)),
      (∀ χ ∈ s, (separatedInternalEdges T leaf χ).Finite) →
      (⋃ χ ∈ s, separatedInternalEdges T leaf χ).ncard ≤
        ∑ χ ∈ s, (separatedInternalEdges T leaf χ).ncard := fun s hs ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert χ s hχs ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert hχs]
      have h1 := Set.ncard_union_le (separatedInternalEdges T leaf χ)
        (⋃ χ' ∈ s, separatedInternalEdges T leaf χ')
      have h2 := ih fun χ' hχ' ↦ hs χ' (Finset.mem_insert_of_mem hχ')
      omega
  have hncard_le : T.internalEdgeSet.ncard ≤ ∑ χ ∈ C, (separatedInternalEdges T leaf χ).ncard :=
    (Set.ncard_le_ncard hsub (C.finite_toSet.biUnion hfin)).trans (hbiUnion_le C hfin)
  exact hncard_le.trans (Finset.sum_le_sum fun χ hχ ↦
    ncard_separatedInternalEdges_le hT.isTree (hdef.1 χ hχ))

/-- **Semple–Steel sum lower bound** for full phylogenetic character definability. -/
theorem semple_steel_lower_bound_sum_of_definesByCharacters
    [Finite V] [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    {C : Finset (Finpartition (Finset.univ : Finset X))}
    (hdef : T.DefinesByCharacters leaf C) :
    T.internalEdgeSet.ncard ≤ ∑ χ ∈ C, (χ.parts.card - 1) :=
  semple_steel_lower_bound_sum hT hdef.definesByBinaryCharacters

/-- **Semple–Steel lower bound** (multiplicative form) for binary-only character definability:
if every character in `C` has at most `r` states and `3 ≤ |X|`, then `|X| - 3 ≤ (r - 1) * |C|`. -/
theorem semple_steel_lower_bound_mul [Finite V] [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    {C : Finset (Finpartition (Finset.univ : Finset X))} {r : ℕ}
    (hX : 3 ≤ Fintype.card X) (hr_bound : ∀ χ ∈ C, χ.parts.card ≤ r)
    (hdef : T.DefinesByBinaryCharacters leaf C) :
    Fintype.card X - 3 ≤ (r - 1) * C.card := by
  have h1 := hT.ncard_internalEdgeSet_add_three hX
  have h2 := semple_steel_lower_bound_sum hT hdef
  have h3 : ∑ χ ∈ C, (χ.parts.card - 1) ≤ (r - 1) * C.card := by
    calc ∑ χ ∈ C, (χ.parts.card - 1)
        ≤ ∑ _ ∈ C, (r - 1) := Finset.sum_le_sum fun χ hχ ↦ Nat.sub_le_sub_right (hr_bound χ hχ) 1
      _ = C.card * (r - 1) := by simp
      _ = (r - 1) * C.card := mul_comm _ _
  omega

/-- **Semple–Steel lower bound** (multiplicative form) for full character definability. -/
theorem semple_steel_lower_bound_mul_of_definesByCharacters
    [Finite V] [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    {C : Finset (Finpartition (Finset.univ : Finset X))} {r : ℕ}
    (hX : 3 ≤ Fintype.card X) (hr_bound : ∀ χ ∈ C, χ.parts.card ≤ r)
    (hdef : T.DefinesByCharacters leaf C) :
    Fintype.card X - 3 ≤ (r - 1) * C.card :=
  semple_steel_lower_bound_mul hT hX hr_bound hdef.definesByBinaryCharacters

/-- **Semple–Steel lower bound** (natural-number ceiling-division form) for binary-only character
definability. -/
theorem semple_steel_lower_bound_div [Finite V] [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    {C : Finset (Finpartition (Finset.univ : Finset X))} {r : ℕ}
    (hr : 2 ≤ r) (hX : 3 ≤ Fintype.card X) (hr_bound : ∀ χ ∈ C, χ.parts.card ≤ r)
    (hdef : T.DefinesByBinaryCharacters leaf C) :
    (Fintype.card X - 3 + (r - 1) - 1) / (r - 1) ≤ C.card := by
  have hmul := semple_steel_lower_bound_mul hT hX hr_bound hdef
  have hlt : Fintype.card X - 3 + (r - 1) - 1 < (r - 1) * (C.card + 1) := by
    rw [mul_add, mul_one]; omega
  exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt)

/-- **Semple–Steel lower bound** (natural-number ceiling-division form) for full character
definability. -/
theorem semple_steel_lower_bound_div_of_definesByCharacters
    [Finite V] [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    {C : Finset (Finpartition (Finset.univ : Finset X))} {r : ℕ}
    (hr : 2 ≤ r) (hX : 3 ≤ Fintype.card X) (hr_bound : ∀ χ ∈ C, χ.parts.card ≤ r)
    (hdef : T.DefinesByCharacters leaf C) :
    (Fintype.card X - 3 + (r - 1) - 1) / (r - 1) ≤ C.card :=
  semple_steel_lower_bound_div hT hr hX hr_bound hdef.definesByBinaryCharacters

end SempleSteelBound

end SimpleGraph

end

@[expose] public section

namespace SimpleGraph

section SempleSteelBound

variable {V X : Type*}

/-- **Semple–Steel lower bound** (`Nat.ceil` over `ℝ`): any collection `C` of at most `r`-state
characters (`2 ≤ r`) defining a finite binary phylogenetic `X`-tree (`3 ≤ |X|`) among binary trees
satisfies `⌈(|X| - 3) / (r - 1)⌉ ≤ |C|`. -/
theorem semple_steel_lower_bound [Finite V] [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    {C : Finset (Finpartition (Finset.univ : Finset X))} {r : ℕ}
    (hr : 2 ≤ r) (hX : 3 ≤ Fintype.card X) (hr_bound : ∀ χ ∈ C, χ.parts.card ≤ r)
    (hdef : T.DefinesByBinaryCharacters leaf C) :
    Nat.ceil (((Fintype.card X - 3 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)) ≤ C.card := by
  have hmul := semple_steel_lower_bound_mul hT hX hr_bound hdef
  have hpos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
  rw [Nat.ceil_le, div_le_iff₀ hpos]
  have hcast : ((Fintype.card X - 3 : ℕ) : ℝ) ≤ ((r - 1 : ℕ) : ℝ) * (C.card : ℝ) := by
    exact_mod_cast hmul
  linarith

/-- **Semple–Steel lower bound** (`Nat.ceil` over `ℝ`) for full character definability. -/
theorem semple_steel_lower_bound_of_definesByCharacters
    [Finite V] [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    {C : Finset (Finpartition (Finset.univ : Finset X))} {r : ℕ}
    (hr : 2 ≤ r) (hX : 3 ≤ Fintype.card X) (hr_bound : ∀ χ ∈ C, χ.parts.card ≤ r)
    (hdef : T.DefinesByCharacters leaf C) :
    Nat.ceil (((Fintype.card X - 3 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)) ≤ C.card :=
  semple_steel_lower_bound hT hr hX hr_bound hdef.definesByBinaryCharacters

end SempleSteelBound

/-! ### 4. Concrete Tightness and Negative Witnesses on `quartetTree` -/

section Witnesses

variable {V X : Type*}

/-- The canonical 2-state character `{{0, 1}, {2, 3}}` on `Fin 4`. -/
def quartetWitnessCharacter : Finpartition (Finset.univ : Finset (Fin 4)) where
  parts := {{0, 1}, {2, 3}}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact (hab rfl).elim | decide
  sup_parts := by decide
  bot_notMem := by decide

@[simp]
theorem parts_quartetWitnessCharacter :
    quartetWitnessCharacter.parts = {{0, 1}, {2, 3}} :=
  rfl

private theorem quartetWitnessCharacter_part_values :
    quartetWitnessCharacter.part 0 = {0, 1} ∧ quartetWitnessCharacter.part 1 = {0, 1} ∧
      quartetWitnessCharacter.part 2 = {2, 3} ∧ quartetWitnessCharacter.part 3 = {2, 3} :=
  ⟨quartetWitnessCharacter.part_eq_of_mem (by decide) (by decide),
    quartetWitnessCharacter.part_eq_of_mem (by decide) (by decide),
    quartetWitnessCharacter.part_eq_of_mem (by decide) (by decide),
    quartetWitnessCharacter.part_eq_of_mem (by decide) (by decide)⟩

/-- Positive witness: `quartetWitnessCharacter` is convex on `(quartetTree, quartetLeaf)`. -/
theorem isConvexCharacter_quartetWitnessCharacter :
    quartetTree.IsConvexCharacter quartetLeaf quartetWitnessCharacter := by
  rw [isConvexCharacter_iff_exists_connected_extension isTree_quartetTree]
  let ext : Fin 6 → Finset (Fin 4) := fun v ↦
    if v ∈ ({0, 2, 3} : Finset (Fin 6)) then {0, 1} else {2, 3}
  refine ⟨ext, fun x ↦ by fin_cases x <;> simp [ext, quartetWitnessCharacter_part_values],
    fun A hA ↦ ?_⟩
  rw [parts_quartetWitnessCharacter] at hA
  rcases Finset.mem_insert.mp hA with rfl | hA
  · refine ⟨(connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨0, by simp [ext]⟩⟩⟩,
      isTree_quartetTree.isAcyclic.induce _⟩
    have hreach : ∀ c : {v : Fin 6 | ext v = {0, 1}},
        (quartetTree.induce {v : Fin 6 | ext v = {0, 1}}).Reachable ⟨0, by simp [ext]⟩ c := by
      rintro ⟨c, hc⟩
      fin_cases c <;> dsimp at hc ⊢
      · exact Reachable.rfl
      · exact False.elim (by revert hc; decide)
      · exact Adj.reachable ((quartetTree_def 0 2).mpr (by decide))
      · exact Adj.reachable ((quartetTree_def 0 3).mpr (by decide))
      · exact False.elim (by revert hc; decide)
      · exact False.elim (by revert hc; decide)
    exact (hreach a).symm.trans (hreach b)
  · rw [Finset.mem_singleton.mp hA]
    refine ⟨(connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨1, by simp [ext]⟩⟩⟩,
      isTree_quartetTree.isAcyclic.induce _⟩
    have hreach : ∀ c : {v : Fin 6 | ext v = {2, 3}},
        (quartetTree.induce {v : Fin 6 | ext v = {2, 3}}).Reachable ⟨1, by simp [ext]⟩ c := by
      rintro ⟨c, hc⟩
      fin_cases c <;> dsimp at hc ⊢
      · exact False.elim (by revert hc; decide)
      · exact Reachable.rfl
      · exact False.elim (by revert hc; decide)
      · exact False.elim (by revert hc; decide)
      · exact Adj.reachable ((quartetTree_def 1 4).mpr (by decide))
      · exact Adj.reachable ((quartetTree_def 1 5).mpr (by decide))
    exact (hreach a).symm.trans (hreach b)

/-- Positive tightness witness: `{quartetWitnessCharacter}` defines
`(quartetTree, quartetLeaf)`. -/
theorem definesByCharacters_quartetTree :
    quartetTree.DefinesByCharacters quartetLeaf {quartetWitnessCharacter} := by
  classical
  refine ⟨fun χ hχ ↦ ?_, fun {V'} _ {T'} {leaf'} hT' hC' ↦ ?_⟩
  · rw [Finset.mem_singleton.mp hχ]
    exact isConvexCharacter_quartetWitnessCharacter
  · have hfinV' : Fintype V' := Fintype.ofFinite V'
    have hχ' : T'.IsConvexCharacter leaf' quartetWitnessCharacter :=
      hC' quartetWitnessCharacter (Finset.mem_singleton_self _)
    let q := Quartet.ofFour (0 : Fin 4) 1 2 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have hpart := quartetWitnessCharacter_part_values
    have hq_disp : T'.DisplaysQuartet leaf' q :=
      displaysQuartet_of_isConvexCharacter hχ' (Quartet.toSym2_ofFour _ _ _ _ _ _ _ _ _ _)
        (hpart.1.trans hpart.2.1.symm) (hpart.2.2.1.trans hpart.2.2.2.symm)
        (by rw [hpart.1, hpart.2.2.1]; decide)
    have hdisjHK := hq_disp s(0, 1) s(2, 3) rfl
    rw [hT'.isTree.verts_subtreeHull_pair_image (by decide),
      hT'.isTree.verts_subtreeHull_pair_image (by decide)] at hdisjHK
    let p01 := hT'.isTree.uniquePath (leaf' 0) (leaf' 1)
    let p23 := hT'.isTree.uniquePath (leaf' 2) (leaf' 3)
    let u := p01.snd
    let v := p23.snd
    have hadj0u : T'.Adj (leaf' 0) u := p01.adj_snd (Walk.not_nil_of_ne
      fun h ↦ by cases leaf'.injective h)
    have hadj2v : T'.Adj (leaf' 2) v := p23.adj_snd (Walk.not_nil_of_ne
      fun h ↦ by cases leaf'.injective h)
    have huH : u ∈ (hT'.isTree.pathSubgraph (leaf' 0) (leaf' 1)).verts :=
      (IsTree.mem_verts_pathSubgraph_iff _).mpr (p01.getVert_mem_support 1)
    have hvK : v ∈ (hT'.isTree.pathSubgraph (leaf' 2) (leaf' 3)).verts :=
      (IsTree.mem_verts_pathSubgraph_iff _).mpr (p23.getVert_mem_support 1)
    have huv_ne : u ≠ v := fun h ↦ Set.disjoint_left.mp hdisjHK huH (h ▸ hvK)
    have hmem_int : ∀ w : V', w ∈ T'.internalNodes ↔ ¬T'.IsTerminalVertex w := fun w ↦ by
      rw [mem_internalNodes_iff, not_iff_not, ← mem_leaves_iff, mem_leaves_iff_isTerminalVertex]
    have hnot_range : ∀ {w : V'} {x : Fin 4}, T'.Adj (leaf' x) w → w ∉ Set.range leaf' := by
      rintro w x hxw ⟨y, rfl⟩
      exact hT'.leaf_not_adj_leaf (by decide) x y hxw
    have hu_int : u ∈ T'.internalNodes :=
      (hmem_int u).mpr ((hT'.isTerminalVertex_iff_mem_range u).not.mpr (hnot_range hadj0u))
    have hv_int : v ∈ T'.internalNodes :=
      (hmem_int v).mpr ((hT'.isTerminalVertex_iff_mem_range v).not.mpr (hnot_range hadj2v))
    have hleaves_card : T'.leaves.card = 4 := by
      have hleq : T'.leaves = Finset.univ.map leaf' := by
        ext w; rw [mem_leaves_iff_isTerminalVertex, hT'.isTerminalVertex_iff_mem_range]; simp
      rw [hleq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hcard_sum := card_leaves_add_card_internalNodes (G := T')
    have hpart_V : T'.leaves ∪ T'.internalNodes = Finset.univ := by ext w; simp [em]
    have hdisj_V : Disjoint T'.leaves T'.internalNodes := Finset.disjoint_left.mpr fun w h1 h2 ↦
      (mem_internalNodes_iff.mp h2) (mem_leaves_iff.mp h1)
    have hdeg_three : ∀ w ∈ T'.internalNodes, 3 ≤ T'.degree w := fun w hw ↦ by
      have h3 := hT'.three_le_ncard_neighborSet_of_not_terminal w ((hmem_int w).mp hw)
      rwa [← T'.coe_neighborFinset w, Set.ncard_coe_finset, card_neighborFinset_eq_degree] at h3
    have hsum_deg : ∑ w : V', T'.degree w = 4 + ∑ w ∈ T'.internalNodes, T'.degree w := by
      rw [← hpart_V, Finset.sum_union hdisj_V,
        Finset.sum_congr rfl (fun w hw ↦ mem_leaves_iff.mp hw),
        Finset.sum_const, smul_eq_mul, mul_one, hleaves_card]
    have hsum_ge : 3 * T'.internalNodes.card ≤ ∑ w ∈ T'.internalNodes, T'.degree w := by
      calc 3 * T'.internalNodes.card = ∑ _ ∈ T'.internalNodes, 3 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ w ∈ T'.internalNodes, T'.degree w := Finset.sum_le_sum hdeg_three
    have htwice := T'.sum_degrees_eq_twice_card_edges
    have hedge := hT'.isTree.card_edgeFinset
    have hsub_uv : {u, v} ⊆ T'.internalNodes := fun w hw ↦ by
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hu_int
      · rw [Finset.mem_singleton.mp hw]; exact hv_int
    have hcard_int : T'.internalNodes.card = 2 := by
      have hge : 2 ≤ T'.internalNodes.card :=
        (Finset.card_pair huv_ne).symm.trans_le (Finset.card_le_card hsub_uv)
      omega
    have hint_eq : T'.internalNodes = {u, v} :=
      (Finset.eq_of_subset_of_card_le hsub_uv
        (by rw [Finset.card_pair huv_ne, hcard_int])).symm
    have hcardV' : Fintype.card V' = 6 := by omega
    have hdeg_eq3 : ∀ w ∈ T'.internalNodes, T'.degree w = 3 := fun w hw ↦ by
      have hsum_other :
          ∑ z ∈ T'.internalNodes.erase w, 3 ≤ ∑ z ∈ T'.internalNodes.erase w, T'.degree z :=
        Finset.sum_le_sum fun z hz ↦ hdeg_three z (Finset.mem_of_mem_erase hz)
      rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hw, hcard_int] at hsum_other
      have hsplit := Finset.add_sum_erase T'.internalNodes (fun z ↦ T'.degree z) hw
      have := hdeg_three w hw
      omega
    have hdu : T'.degree u = 3 := hdeg_eq3 u hu_int
    have hdv : T'.degree v = 3 := hdeg_eq3 v hv_int
    have hadj_uv : T'.Adj u v := by
      have hTint := hT'.isTree_internalTree (by decide : 3 ≤ Fintype.card (Fin 4))
      have hu_nt : u ∈ T'.internalVertices := (hmem_int u).mp hu_int
      have hv_nt : v ∈ T'.internalVertices := (hmem_int v).mp hv_int
      obtain ⟨q⟩ := hTint.connected ⟨u, hu_nt⟩ ⟨v, hv_nt⟩
      have hq_adj := q.adj_snd (Walk.not_nil_of_ne (mt (congrArg Subtype.val) huv_ne))
      have hsnd_int : q.snd.val ∈ T'.internalNodes := (hmem_int q.snd.val).mpr q.snd.property
      rw [hint_eq, Finset.mem_insert, Finset.mem_singleton] at hsnd_int
      rcases hsnd_int with hsnd | hsnd
      · exact (hq_adj.ne (Subtype.ext hsnd.symm)).elim
      · simpa [hsnd] using hq_adj
    have hnot_leaf_u : ∀ x : Fin 4, leaf' x ≠ u := fun x h ↦
      (hmem_int u).mp hu_int (h ▸ hT'.isTerminalVertex_leaf x)
    have hnot_leaf_v : ∀ x : Fin 4, leaf' x ≠ v := fun x h ↦
      (hmem_int v).mp hv_int (h ▸ hT'.isTerminalVertex_leaf x)
    have hadj1u : T'.Adj (leaf' 1) u := by
      obtain ⟨w₁, hw₁, -⟩ := hT'.isTerminalVertex_leaf 1
      have hw₁_int : w₁ ∈ T'.internalNodes :=
        (hmem_int w₁).mpr ((hT'.isTerminalVertex_iff_mem_range w₁).not.mpr (hnot_range hw₁))
      rw [hint_eq, Finset.mem_insert, Finset.mem_singleton] at hw₁_int
      rcases hw₁_int with rfl | rfl
      · exact hw₁
      · exfalso
        have h01 : leaf' 0 ≠ leaf' 1 := fun h ↦ by cases leaf'.injective h
        let p : T'.Walk (leaf' 0) (leaf' 1) :=
          Walk.cons hadj0u (Walk.cons hadj_uv (Walk.cons hw₁.symm Walk.nil))
        have hp : p.IsPath := by
          rw [Walk.isPath_def]
          simp [p, hadj0u.ne, hnot_leaf_v 0, h01, huv_ne, (hnot_leaf_u 1).symm,
            (hnot_leaf_v 1).symm]
        have hv_supp : v ∈ (hT'.isTree.pathSubgraph (leaf' 0) (leaf' 1)).verts := by
          rw [IsTree.mem_verts_pathSubgraph_iff, ← hT'.isTree.uniquePath_eq_of_isPath hp]
          simp [p]
        exact Set.disjoint_left.mp hdisjHK hv_supp hvK
    have hadj3v : T'.Adj (leaf' 3) v := by
      obtain ⟨w₃, hw₃, -⟩ := hT'.isTerminalVertex_leaf 3
      have hw₃_int : w₃ ∈ T'.internalNodes :=
        (hmem_int w₃).mpr ((hT'.isTerminalVertex_iff_mem_range w₃).not.mpr (hnot_range hw₃))
      rw [hint_eq, Finset.mem_insert, Finset.mem_singleton] at hw₃_int
      rcases hw₃_int with rfl | rfl
      · exfalso
        have h23 : leaf' 2 ≠ leaf' 3 := fun h ↦ by cases leaf'.injective h
        let p : T'.Walk (leaf' 2) (leaf' 3) :=
          Walk.cons hadj2v (Walk.cons hadj_uv.symm (Walk.cons hw₃.symm Walk.nil))
        have hp : p.IsPath := by
          rw [Walk.isPath_def]
          simp [p, hadj2v.ne, hnot_leaf_u 2, h23, huv_ne.symm, (hnot_leaf_v 3).symm,
            (hnot_leaf_u 3).symm]
        have hu_supp : u ∈ (hT'.isTree.pathSubgraph (leaf' 2) (leaf' 3)).verts := by
          rw [IsTree.mem_verts_pathSubgraph_iff, ← hT'.isTree.uniquePath_eq_of_isPath hp]
          simp [p]
        exact Set.disjoint_left.mp hdisjHK huH hu_supp
      · exact hw₃
    let f : Fin 6 → V' := ![u, v, leaf' 0, leaf' 1, leaf' 2, leaf' 3]
    have hinj : Function.Injective f := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> dsimp [f] at hij <;>
        first | rfl | exact absurd hij huv_ne | exact absurd hij huv_ne.symm |
          exact absurd hij.symm (hnot_leaf_u _) | exact absurd hij (hnot_leaf_u _) |
          exact absurd hij.symm (hnot_leaf_v _) | exact absurd hij (hnot_leaf_v _) |
          exact absurd (leaf'.injective hij) (by decide)
    let eV : Fin 6 ≃ V' := Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [hcardV']⟩)
    have hNu : T'.neighborFinset u = {v, leaf' 0, leaf' 1} := by
      refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset]
        rcases hz with rfl | rfl | rfl
        · exact hadj_uv
        · exact hadj0u.symm
        · exact hadj1u.symm
      · rw [card_neighborFinset_eq_degree, hdu,
          Finset.card_insert_of_notMem (by simp [(hnot_leaf_v 0).symm, (hnot_leaf_v 1).symm]),
          Finset.card_pair (fun h ↦ by cases leaf'.injective h)]
    have hNv : T'.neighborFinset v = {u, leaf' 2, leaf' 3} := by
      refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset]
        rcases hz with rfl | rfl | rfl
        · exact hadj_uv.symm
        · exact hadj2v.symm
        · exact hadj3v.symm
      · rw [card_neighborFinset_eq_degree, hdv,
          Finset.card_insert_of_notMem (by simp [(hnot_leaf_u 2).symm, (hnot_leaf_u 3).symm]),
          Finset.card_pair (fun h ↦ by cases leaf'.injective h)]
    have hadj_iff : ∀ i j : Fin 6, quartetTree.Adj i j ↔ T'.Adj (eV i) (eV j) := by
      have huniq : ∀ {x : Fin 4} {c z : V'}, T'.Adj (leaf' x) c → T'.Adj (leaf' x) z → z = c :=
        fun {x _ z} hc hz ↦ by
          obtain ⟨_, -, huq⟩ := hT'.isTerminalVertex_leaf x
          exact (huq z hz).trans (huq _ hc).symm
      intro i j
      constructor
      · intro hq
        rw [quartetTree_def] at hq
        rcases hq with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
            ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
          first | exact hadj_uv | exact hadj_uv.symm | exact hadj0u | exact hadj0u.symm |
            exact hadj1u | exact hadj1u.symm | exact hadj2v | exact hadj2v.symm |
            exact hadj3v | exact hadj3v.symm
      · intro hTadj
        have h0 : u = eV 0 := rfl
        have h1 : v = eV 1 := rfl
        have h2 : leaf' 0 = eV 2 := rfl
        have h3 : leaf' 1 = eV 3 := rfl
        have h4 : leaf' 2 = eV 4 := rfl
        have h5 : leaf' 3 = eV 5 := rfl
        fin_cases i
        · have hz : eV j ∈ T'.neighborFinset u := (mem_neighborFinset _ _ _).mpr hTadj
          rw [hNu, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with h | h | h
          · obtain rfl : j = 1 := eV.injective (h.trans h1); decide
          · obtain rfl : j = 2 := eV.injective (h.trans h2); decide
          · obtain rfl : j = 3 := eV.injective (h.trans h3); decide
        · have hz : eV j ∈ T'.neighborFinset v := (mem_neighborFinset _ _ _).mpr hTadj
          rw [hNv, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with h | h | h
          · obtain rfl : j = 0 := eV.injective (h.trans h0); decide
          · obtain rfl : j = 4 := eV.injective (h.trans h4); decide
          · obtain rfl : j = 5 := eV.injective (h.trans h5); decide
        · obtain rfl : j = 0 := eV.injective ((huniq hadj0u hTadj).trans h0); decide
        · obtain rfl : j = 0 := eV.injective ((huniq hadj1u hTadj).trans h0); decide
        · obtain rfl : j = 1 := eV.injective ((huniq hadj2v hTadj).trans h1); decide
        · obtain rfl : j = 1 := eV.injective ((huniq hadj3v hTadj).trans h1); decide
    exact ⟨⟨⟨eV, fun {a b} ↦ (hadj_iff a b).symm⟩, fun x ↦ by fin_cases x <;> rfl⟩⟩

/-- Positive tightness witness for binary-only definability on `quartetTree` (`n = 4, r = 2`). -/
theorem definesByBinaryCharacters_quartetTree :
    quartetTree.DefinesByBinaryCharacters quartetLeaf {quartetWitnessCharacter} :=
  definesByCharacters_quartetTree.definesByBinaryCharacters

/-- Exact Semple–Steel tightness at `n = 4, r = 2` on `quartetTree`:
`C = {quartetWitnessCharacter}` attains `C.card = 1 = ⌈(4 - 3) / (2 - 1)⌉`. -/
theorem quartetTree_semple_steel_tightness :
    ({quartetWitnessCharacter} :
        Finset (Finpartition (Finset.univ : Finset (Fin 4)))).card = 1 ∧
      Nat.ceil (((Fintype.card (Fin 4) - 3 : ℕ) : ℝ) / ((2 - 1 : ℕ) : ℝ)) = 1 := by
  refine ⟨Finset.card_singleton _, ?_⟩
  norm_num

/-- Negative witness: for any finite binary phylogenetic `X`-tree with at least `4` leaves, the
empty character collection does not define it among binary trees. -/
theorem not_definesByBinaryCharacters_empty_of_four_le [Finite V] [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    (hX : 4 ≤ Fintype.card X) :
    ¬T.DefinesByBinaryCharacters leaf ∅ := by
  intro hdef
  have hmul := semple_steel_lower_bound_mul hT (r := 2) (by omega)
    (fun _ h ↦ (Finset.notMem_empty _ h).elim) hdef
  simp only [Finset.card_empty, mul_zero] at hmul
  omega

/-- Negative witness: for any finite binary phylogenetic `X`-tree with at least `4` leaves, the
empty character collection does not define it among phylogenetic trees. -/
theorem not_definesByCharacters_empty_of_four_le [Finite V] [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    (hX : 4 ≤ Fintype.card X) :
    ¬T.DefinesByCharacters leaf ∅ := fun hdef ↦
  not_definesByBinaryCharacters_empty_of_four_le hT hX hdef.definesByBinaryCharacters

/-- Negative witness: `∅` does not define `(quartetTree, quartetLeaf)` among binary trees. -/
theorem not_definesByBinaryCharacters_empty_quartetTree :
    ¬quartetTree.DefinesByBinaryCharacters quartetLeaf ∅ :=
  not_definesByBinaryCharacters_empty_of_four_le isBinaryPhylogeneticXTree_quartetTree (by decide)

/-- Negative witness: `∅` does not define `(quartetTree, quartetLeaf)` among phylogenetic trees. -/
theorem not_definesByCharacters_empty_quartetTree :
    ¬quartetTree.DefinesByCharacters quartetLeaf ∅ :=
  not_definesByCharacters_empty_of_four_le isBinaryPhylogeneticXTree_quartetTree (by decide)

end Witnesses

end SimpleGraph
