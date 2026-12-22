module

public import PaperLib.Combinatorics.UnrootedPhylogeny.LinkedQuartet

/-!
# Semidyadic Closure, Edge-Cut Separation, and Character Thresholds

This module develops character-threshold and semidyadic-closure foundations on top of
`PaperLib.Combinatorics.UnrootedPhylogeny.LinkedQuartet`:

1. **Semidyadic quartet closure (`SimpleGraph.SemidyadicClosure`)**:
   the inductive closure of a quartet set `Q : Set (Quartet X)` under fixed-anchor quartet
   transitivity and five-taxon semidyadic inference, together with soundness under quartet display
   (`SimpleGraph.displaysQuartet_semidyadicClosure`) and quartet definability from closure equality
   (`SimpleGraph.definesByQuartets_of_semidyadicClosure`).
2. **Matching property and distinctness of edge-cut characters**:
   branch presence at any non-leaf vertex in a convex part's subtree hull, forcing separated
   internal edges in a binary phylogenetic tree to form a matching
   (`SimpleGraph.IsConvexCharacter.separatedInternalEdges_disjoint_endpoints`), and distinctness
   of `edgeCutCharacter` on any two disjoint edge sets `B₁, B₂` where `(B₁ ∩ T.edgeSet)` or
   `(B₂ ∩ T.edgeSet)` is nonempty (`SimpleGraph.edgeCutCharacter_ne_of_disjoint_nonempty`).
3. **Optimal `r`-state character counts and the Semple–Steel threshold**:
   `SimpleGraph.DefinesByRStateCharacters`, `SimpleGraph.minDefiningCharacters`,
   `SimpleGraph.extremalDefiningCharacters` ($d_r(n)$), `SimpleGraph.sempleSteelThreshold` ($n_r$),
   the Semple–Steel lower bound on $d_r(n)$, and exact values at `n = 4, r = 2`.
4. **Open problems in character-threshold theory**:
   `SimpleGraph.LinearCharacterThresholdConjecture`,
   `SimpleGraph.BoundedConflictDegreeQuestion`, and
   `SimpleGraph.SemidyadicBlockPartitionQuestion`.

## Main declarations

* `SimpleGraph.SemidyadicClosure`, `SimpleGraph.SemidyadicClosure.subset`,
  `SimpleGraph.SemidyadicClosure.mono`, `SimpleGraph.semidyadicClosure_semidyadicClosure`,
  `SimpleGraph.displaysQuartet_semidyadicClosure`,
  `SimpleGraph.definesByQuartets_of_semidyadicClosure`
* `SimpleGraph.IsConvexCharacter.exists_adj_mem_hull_of_separated`,
  `SimpleGraph.IsConvexCharacter.separatedInternalEdges_disjoint_endpoints`,
  `SimpleGraph.edgeCutCharacter_ne_of_disjoint_nonempty`
* `SimpleGraph.DefinesByRStateCharacters`, `SimpleGraph.definesByRStateCharacters_def`,
  `SimpleGraph.minDefiningCharacters`, `SimpleGraph.extremalDefiningCharacters`,
  `SimpleGraph.sempleSteelThreshold`,
  `SimpleGraph.semple_steel_lower_bound_minDefiningCharacters`,
  `SimpleGraph.semple_steel_lower_bound_extremalDefiningCharacters`,
  `SimpleGraph.minDefiningCharacters_quartetTree_two`
* `SimpleGraph.LinearCharacterThresholdConjecture`,
  `SimpleGraph.linearCharacterThresholdConjecture_def`,
  `SimpleGraph.BoundedConflictDegreeQuestion`, `SimpleGraph.boundedConflictDegreeQuestion_def`,
  `SimpleGraph.SemidyadicBlockPartitionQuestion`, `SimpleGraph.semidyadicBlockPartitionQuestion_def`

## References

* Peng Li, Yangjing Long, *An Explicit $O(r\log r)$ Threshold for Attaining the Semple--Steel
  Bound with $r$-State Characters*, arXiv:2606.06905 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Semidyadic Quartet Closure -/

section SemidyadicClosure

variable {V X : Type*}

/-- The *semidyadic closure* `SemidyadicClosure Q` of a quartet set `Q : Set (Quartet X)`:
the smallest set containing `Q` and closed under fixed-anchor transitivity (`ab | cd` and `bx | cd`
yield `ax | cd`) and five-taxon semidyadic inference (`ab | xc` and `ax | cd` yield `ab | cd`).
-/
inductive SemidyadicClosure (Q : Set (Quartet X)) : Quartet X → Prop
  | base {q : Quartet X} (hq : q ∈ Q) : SemidyadicClosure Q q
  | trans {a b x c d : X}
      (hab : a ≠ b) (hbx : b ≠ x) (hax : a ≠ x) (hcd : c ≠ d)
      (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hxc : x ≠ c) (hxd : x ≠ d)
      (h1 : SemidyadicClosure Q (Quartet.ofFour a b c d hab hcd hac had hbc hbd))
      (h2 : SemidyadicClosure Q (Quartet.ofFour b x c d hbx hcd hbc hbd hxc hxd)) :
      SemidyadicClosure Q (Quartet.ofFour a x c d hax hcd hac had hxc hxd)
  | semidyadic {a b x c d : X}
      (hab : a ≠ b) (hxc : x ≠ c) (hax : a ≠ x) (hac : a ≠ c) (hbx : b ≠ x) (hbc : b ≠ c)
      (hcd : c ≠ d) (had : a ≠ d) (hxd : x ≠ d) (hbd : b ≠ d)
      (h1 : SemidyadicClosure Q (Quartet.ofFour a b x c hab hxc hax hac hbx hbc))
      (h2 : SemidyadicClosure Q (Quartet.ofFour a x c d hax hcd hac had hxc hxd)) :
      SemidyadicClosure Q (Quartet.ofFour a b c d hab hcd hac had hbc hbd)

/-- The *semidyadic closure* contains its base set. -/
@[simp]
theorem semidyadicClosure_base {Q : Set (Quartet X)} {q : Quartet X} (hq : q ∈ Q) :
    SemidyadicClosure Q q :=
  SemidyadicClosure.base hq

/-- Any set of quartets is contained in its semidyadic closure. -/
theorem SemidyadicClosure.subset (Q : Set (Quartet X)) :
    Q ⊆ {q : Quartet X | SemidyadicClosure Q q} :=
  fun _ hq ↦ SemidyadicClosure.base hq

/-- Semidyadic closure is monotone. -/
theorem SemidyadicClosure.mono {Q₁ Q₂ : Set (Quartet X)} (hsub : Q₁ ⊆ Q₂) :
    {q : Quartet X | SemidyadicClosure Q₁ q} ⊆ {q : Quartet X | SemidyadicClosure Q₂ q} := by
  intro q hq
  induction hq with
  | base h => exact SemidyadicClosure.base (hsub h)
  | trans hab hbx hax hcd hac had hbc hbd hxc hxd _ _ ih1 ih2 =>
    exact SemidyadicClosure.trans hab hbx hax hcd hac had hbc hbd hxc hxd ih1 ih2
  | semidyadic hab hxc hax hac hbx hbc hcd had hxd hbd _ _ ih1 ih2 =>
    exact SemidyadicClosure.semidyadic hab hxc hax hac hbx hbc hcd had hxd hbd ih1 ih2

/-- Semidyadic closure is idempotent. -/
@[simp]
theorem semidyadicClosure_semidyadicClosure (Q : Set (Quartet X)) :
    {q : Quartet X | SemidyadicClosure {r : Quartet X | SemidyadicClosure Q r} q} =
      {q : Quartet X | SemidyadicClosure Q q} := by
  ext q
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hq ↦ ?_, fun hq ↦ SemidyadicClosure.base hq⟩
  induction hq with
  | base h => exact h
  | trans hab hbx hax hcd hac had hbc hbd hxc hxd _ _ ih1 ih2 =>
    exact SemidyadicClosure.trans hab hbx hax hcd hac had hbc hbd hxc hxd ih1 ih2
  | semidyadic hab hxc hax hac hbx hbc hcd had hxd hbd _ _ ih1 ih2 =>
    exact SemidyadicClosure.semidyadic hab hxc hax hac hbx hbc hcd had hxd hbd ih1 ih2

/-- Every tree displaying `Q` displays every quartet in `SemidyadicClosure Q`. -/
theorem displaysQuartet_semidyadicClosure {T : SimpleGraph V} (hT : T.IsTree)
    {leaf : X ↪ V} {Q : Set (Quartet X)} (hQ : ∀ q ∈ Q, T.DisplaysQuartet leaf q)
    {r : Quartet X} (hr : SemidyadicClosure Q r) :
    T.DisplaysQuartet leaf r := by
  induction hr with
  | base hq => exact hQ _ hq
  | trans hab hbx hax hcd hac had hbc hbd hxc hxd _ _ ih1 ih2 =>
    exact DisplaysQuartet.trans_ofFour hT hab hbx hax hcd hac had hbc hbd hxc hxd ih1 ih2
  | semidyadic hab hxc hax hac hbx hbc hcd had hxd hbd _ _ ih1 ih2 =>
    exact (DisplaysQuartet.semidyadic_ofFour hT hab hxc hax hac hbx hbc hcd had hxd hbd
      ih1 ih2).1

/-- Any collection of quartets displayed by a finite binary phylogenetic `X`-tree `(T, leaf)`
whose semidyadic closure equals `{q | T.DisplaysQuartet leaf q}` defines `(T, leaf)` among all
finite phylogenetic `X`-trees. -/
theorem definesByQuartets_of_semidyadicClosure [Finite V] [Finite X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    {Q : Set (Quartet X)} (hdisp : Q ⊆ {q : Quartet X | T.DisplaysQuartet leaf q})
    (hcl : {q : Quartet X | SemidyadicClosure Q q} = {q : Quartet X | T.DisplaysQuartet leaf q}) :
    T.DefinesByQuartets leaf Q := by
  rw [definesByQuartets_def]
  refine ⟨fun q hq ↦ hdisp hq, fun {V'} _ {T'} {leaf'} hT' hQ' ↦ ?_⟩
  refine hT.nonempty_xTreeIso_of_forall_displaysQuartet hT' fun r hr ↦ ?_
  have hr_cl : SemidyadicClosure Q r := by
    change r ∈ {q : Quartet X | SemidyadicClosure Q q}
    rw [hcl]
    exact hr
  exact displaysQuartet_semidyadicClosure hT'.isTree hQ' hr_cl

end SemidyadicClosure

/-! ### 2. Convex Character Matching Property and Distinctness of Edge-Cut Characters -/

section MatchingAndEdgeCuts

variable {V X : Type*}

private theorem IsTree.subtreeHull_subset_induce_of_subset {T : SimpleGraph V} (hT : T.IsTree)
    {S : Set V} (hS_conn : (T.induce S).Connected) {A : Set V} (hAS : A ⊆ S) :
    (T.subtreeHull A).verts ⊆ S := by
  let H : T.Subgraph := (⊤ : T.Subgraph).induce S
  have hH : H.IsSubtree := by
    rw [Subgraph.isSubtree_def, ← induce_eq_coe_induce_top]
    exact ⟨hS_conn, hT.isAcyclic.induce S⟩
  exact (subtreeHull_le_of_isSubtree hH hAS).1

private theorem IsTree.connected_induce_splitSide {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (hadj : T.Adj u v) : (T.induce (hT.splitSide u v)).Connected := by
  refine (connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨⟨u, hT.self_mem_splitSide u v⟩⟩⟩
  have hreach : ∀ z : hT.splitSide u v,
      (T.induce (hT.splitSide u v)).Reachable ⟨u, hT.self_mem_splitSide u v⟩ z := fun z ↦
    ⟨(hT.uniquePath u z.val).induce (hT.splitSide u v) fun w hw ↦ by
      have hw_sup : w ∈ (hT.uniquePath v z.val).support := by
        rw [← hT.uniquePath_append_of_mem_support z.property]
        exact (Walk.mem_support_append_iff _ _).mpr (Or.inr hw)
      have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hw_sup
      have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hw
      have h3 : T.dist z.val u < T.dist z.val v := (hT.mem_splitSide_iff_dist_lt hadj).mp z.property
      rw [T.dist_comm (u := z.val), T.dist_comm (u := z.val)] at h3
      rw [hT.mem_splitSide_iff_dist_lt hadj, T.dist_comm (u := w), T.dist_comm (u := w)]
      omega⟩
  exact (hreach x).symm.trans (hreach y)

private theorem IsConvexCharacter.splitSide_subset_of_adj [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} (hT : T.IsTree) {leaf : X ↪ V}
    {χ : Finpartition (Finset.univ : Finset X)} (hχ : T.IsConvexCharacter leaf χ)
    {x y : V} (hxy : T.Adj x y) {A B : Finset X} (hA : A ∈ χ.parts) (hB : B ∈ χ.parts)
    (hAB : A ≠ B) (hx : x ∈ (T.subtreeHull (leaf '' (A : Set X))).verts)
    (hy : y ∈ (T.subtreeHull (leaf '' (B : Set X))).verts) :
    (T.subtreeHull (leaf '' (A : Set X))).verts ⊆ hT.splitSide x y := by
  obtain ⟨a, ha⟩ := χ.nonempty_of_mem_parts hA
  have hsub := hT.isSubtree_subtreeHull (A := leaf '' (A : Set X)) ⟨leaf a, a, ha, rfl⟩
  intro w hw
  by_contra hw_not
  rw [← Set.mem_compl_iff, hT.compl_splitSide hxy] at hw_not
  obtain ⟨p⟩ := hsub.connected ⟨x, hx⟩ ⟨w, hw⟩
  have hcross : ∀ {p₁ p₂ : (T.subtreeHull (leaf '' (A : Set X))).verts}
      (q : (T.subtreeHull (leaf '' (A : Set X))).coe.Walk p₁ p₂),
      p₁.val ∈ hT.splitSide x y → p₂.val ∈ hT.splitSide y x →
      y ∈ (T.subtreeHull (leaf '' (A : Set X))).verts := fun q h1 h2 ↦ by
    induction q with
    | nil => exact (Set.disjoint_left.mp (hT.disjoint_splitSide hxy) h1 h2).elim
    | @cons u v _ huv _ ih =>
      by_cases hv : v.val ∈ hT.splitSide x y
      · exact ih hv h2
      · rw [← Set.mem_compl_iff, hT.compl_splitSide hxy] at hv
        obtain ⟨-, rfl⟩ := hT.eq_endpoints_of_adj_of_mem_splitSide hxy
          ((T.subtreeHull _).adj_sub huv) h1 hv
        exact v.property
  have hyA := hcross p (hT.self_mem_splitSide x y) hw_not
  exact Set.disjoint_left.mp (hχ hA hB hAB) hyA hy

private theorem IsTree.mem_pathSubgraph_of_mem_splitSide {T : SimpleGraph V} (hT : T.IsTree)
    {x z v : V} (hxz : T.Adj x z) (hv : v ∈ hT.splitSide z x) :
    z ∈ (hT.pathSubgraph v x).verts := by
  rw [hT.mem_verts_pathSubgraph_iff]
  have hdisj := hT.disjoint_splitSide hxz.symm
  let q := hT.uniquePath v x
  have hcross : ∀ {p₁ p₂ : V} (w : T.Walk p₁ p₂), p₁ ∈ hT.splitSide z x →
      p₂ ∈ hT.splitSide x z → z ∈ w.support := fun w hp₁ hp₂ ↦ by
    induction w with
    | nil => exact (Set.disjoint_left.mp hdisj hp₁ hp₂).elim
    | @cons a b _ hab w' ih =>
      by_cases hb : b ∈ hT.splitSide z x
      · exact List.mem_cons_of_mem a (ih hb hp₂)
      · rw [← Set.mem_compl_iff, hT.compl_splitSide hxz.symm] at hb
        obtain ⟨rfl, -⟩ := hT.eq_endpoints_of_adj_of_mem_splitSide hxz.symm hab hp₁ hb
        exact List.mem_cons_self
  exact hcross q hv (hT.self_mem_splitSide x z)

/-- If a convex character `χ` on `(T, leaf)` separates edge `s(x, y)` with `x ∈ hull(A)`,
`y ∈ hull(B)`, `A ≠ B`, and `x ∉ Set.range leaf` has exact neighbor set `{y, z, w}`, then `A`
meets `splitSide z x` and `z ∈ hull(A)`. -/
theorem IsConvexCharacter.exists_adj_mem_hull_of_separated [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} (hT : T.IsTree) {leaf : X ↪ V} {x y z w : V}
    (hx_not_leaf : x ∉ Set.range leaf)
    {χ : Finpartition (Finset.univ : Finset X)} (hχ : T.IsConvexCharacter leaf χ)
    (hxy : T.Adj x y) (hxz : T.Adj x z) (hxw : T.Adj x w)
    (hzy : z ≠ y) (hwy : w ≠ y) (hzw : z ≠ w) (hNx : T.neighborSet x = {y, z, w})
    {A B : Finset X} (hA : A ∈ χ.parts) (hB : B ∈ χ.parts) (hAB : A ≠ B)
    (hx : x ∈ (T.subtreeHull (leaf '' (A : Set X))).verts)
    (hy : y ∈ (T.subtreeHull (leaf '' (B : Set X))).verts) :
    (∃ a ∈ A, leaf a ∈ hT.splitSide z x) ∧
      z ∈ (T.subtreeHull (leaf '' (A : Set X))).verts := by
  have hsubA := hχ.splitSide_subset_of_adj hT hxy hA hB hAB hx hy
  obtain ⟨_, _, _, hsplit_xy, _⟩ :=
    hT.splitSide_three_partition hxy hxz hxw hzy.symm hwy.symm hzw hNx
  have hex : ∃ a ∈ A, leaf a ∈ hT.splitSide z x := by
    by_contra hno
    push Not at hno
    have hsub_w : leaf '' (A : Set X) ⊆ hT.splitSide w x := by
      rintro _ ⟨a, ha, rfl⟩
      have ha_xy : leaf a ∈ hT.splitSide x y := hsubA (subset_verts_subtreeHull T _ ⟨a, ha, rfl⟩)
      rw [hsplit_xy] at ha_xy
      rcases ha_xy with hax | (haz | haw)
      · exact (hx_not_leaf ⟨a, hax⟩).elim
      · exact (hno a ha haz).elim
      · exact haw
    have hx_sub := hT.subtreeHull_subset_induce_of_subset (hT.connected_induce_splitSide hxw.symm)
      hsub_w
    exact hT.notMem_splitSide_of_adj hxw.symm (hx_sub hx)
  obtain ⟨a, haA, ha_side⟩ := hex
  refine ⟨⟨a, haA, ha_side⟩, ?_⟩
  obtain ⟨a₀, ha₀⟩ := χ.nonempty_of_mem_parts hA
  have hsubHull := hT.isSubtree_subtreeHull (A := leaf '' (A : Set X)) ⟨leaf a₀, a₀, ha₀, rfl⟩
  have hle := hT.pathSubgraph_le_of_isSubtree hsubHull (subset_verts_subtreeHull T _ ⟨a, haA, rfl⟩)
    hx
  exact hle.1 (hT.mem_pathSubgraph_of_mem_splitSide hxz ha_side)

/-- **Matching property of separated internal edges**: on a binary phylogenetic `X`-tree
`(T, leaf)`, distinct edges `e₁ ≠ e₂` separated by the same convex character `χ` share no common
endpoint. -/
theorem IsConvexCharacter.separatedInternalEdges_disjoint_endpoints [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    {χ : Finpartition (Finset.univ : Finset X)} (hχ : T.IsConvexCharacter leaf χ)
    {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ separatedInternalEdges T leaf χ)
    (he₂ : e₂ ∈ separatedInternalEdges T leaf χ) (hne : e₁ ≠ e₂) :
    ∀ v : V, ¬(v ∈ e₁ ∧ v ∈ e₂) := by
  rintro v ⟨hv₁, hv₂⟩
  rcases mem_separatedInternalEdges_iff.mp he₁ with
    ⟨he₁_int, u₁, v₁, he₁_eq, A₁, hA₁, B₁, hB₁, hAB₁, hu₁, hv₁'⟩
  rcases mem_separatedInternalEdges_iff.mp he₂ with
    ⟨he₂_int, u₂, v₂, he₂_eq, A₂, hA₂, B₂, hB₂, hAB₂, hu₂, hv₂'⟩
  have htree := hT.isTree
  have hsep₁ : ∀ {x y : V}, e₁ = s(x, y) → ∃ A ∈ χ.parts, ∃ B ∈ χ.parts, A ≠ B ∧
      x ∈ (T.subtreeHull (leaf '' (A : Set X))).verts ∧
      y ∈ (T.subtreeHull (leaf '' (B : Set X))).verts := fun h ↦ by
    rw [he₁_eq] at h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨A₁, hA₁, B₁, hB₁, hAB₁, hu₁, hv₁'⟩
    · exact ⟨B₁, hB₁, A₁, hA₁, hAB₁.symm, hv₁', hu₁⟩
  have hsep₂ : ∀ {x y : V}, e₂ = s(x, y) → ∃ A ∈ χ.parts, ∃ B ∈ χ.parts, A ≠ B ∧
      x ∈ (T.subtreeHull (leaf '' (A : Set X))).verts ∧
      y ∈ (T.subtreeHull (leaf '' (B : Set X))).verts := fun h ↦ by
    rw [he₂_eq] at h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨A₂, hA₂, B₂, hB₂, hAB₂, hu₂, hv₂'⟩
    · exact ⟨B₂, hB₂, A₂, hA₂, hAB₂.symm, hv₂', hu₂⟩
  let y := Sym2.Mem.other hv₁
  let z := Sym2.Mem.other hv₂
  have hy_eq : e₁ = s(v, y) := (Sym2.other_spec hv₁).symm
  have hz_eq : e₂ = s(v, z) := (Sym2.other_spec hv₂).symm
  have hvy : T.Adj v y := T.mem_edgeSet.mp (hy_eq ▸ he₁_int.1)
  have hvz : T.Adj v z := T.mem_edgeSet.mp (hz_eq ▸ he₂_int.1)
  have hyz : y ≠ z := fun h ↦ hne (hy_eq.trans (h ▸ hz_eq.symm))
  have hv_nt : ¬T.IsTerminalVertex v := he₁_int.2 v hv₁
  have hv_not_leaf : v ∉ Set.range leaf := by
    rwa [← hT.isTerminalVertex_iff_mem_range]
  have hdv : (T.neighborSet v).ncard = 3 := hT.ncard_neighborSet_eq_three_of_not_terminal v hv_nt
  have hfin : (T.neighborSet v).Finite := Set.finite_of_ncard_ne_zero (by omega)
  have hdiff : ((T.neighborSet v) \ {y, z}).ncard = 1 := by
    have hy_in : y ∈ T.neighborSet v := hvy
    have hz_in : z ∈ T.neighborSet v \ {y} := ⟨hvz, hyz.symm⟩
    have h1 := Set.ncard_sdiff_singleton_add_one hy_in hfin
    have h2 := Set.ncard_sdiff_singleton_add_one hz_in (hfin.subset Set.sdiff_subset)
    have hset : (T.neighborSet v \ {y}) \ {z} = T.neighborSet v \ {y, z} := by
      ext t; simp [and_assoc]
    rw [hset] at h2
    omega
  obtain ⟨w, hw_eq⟩ := Set.ncard_eq_one.mp hdiff
  have hw_in : w ∈ T.neighborSet v \ {y, z} := by rw [hw_eq]; simp
  have hvw : T.Adj v w := hw_in.1
  have hwy : w ≠ y := fun h ↦ hw_in.2 (Or.inl h)
  have hwz : w ≠ z := fun h ↦ hw_in.2 (Or.inr h)
  have hNv : T.neighborSet v = {y, z, w} := by
    ext t
    simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro ht
      by_cases hty : t = y
      · exact Or.inl hty
      · by_cases htz : t = z
        · exact Or.inr (Or.inl htz)
        · have ht_in : t ∈ T.neighborSet v \ {y, z} := ⟨ht, by simp [hty, htz]⟩
          rw [hw_eq, Set.mem_singleton_iff] at ht_in
          exact Or.inr (Or.inr ht_in)
    · rintro (rfl | rfl | rfl) <;> assumption
  obtain ⟨A, hA, B, hB, hAB, hvA, hyB⟩ := hsep₁ hy_eq
  obtain ⟨A', hA', B', hB', hAB', hvA', hzB'⟩ := hsep₂ hz_eq
  have hAA' : A = A' := by
    by_contra hneA
    exact Set.disjoint_left.mp (hχ hA hA' hneA) hvA hvA'
  subst hAA'
  have hzA := (hχ.exists_adj_mem_hull_of_separated htree hv_not_leaf hvy hvz hvw hyz.symm hwy
    hwz.symm hNv hA hB hAB hvA hyB).2
  exact Set.disjoint_left.mp (hχ hA hB' hAB') hzA hzB'

private theorem IsTree.splitSide_strictSub_of_adj {T : SimpleGraph V} (hT : T.IsTree)
    {p q z : V} (hpq : T.Adj p q) (hqz : T.Adj q z) (hzp : z ≠ p) :
    hT.splitSide z q ⊂ hT.splitSide q p := by
  have hsub : hT.splitSide z q ⊆ hT.splitSide q p := by
    intro w hw
    rw [← hT.compl_splitSide hpq, Set.mem_compl_iff]
    exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne
      (o := q) ⟨hqz, hT.isAncestor_root q z⟩ ⟨hpq.symm, hT.isAncestor_root q p⟩ hzp) hw
  refine ⟨hsub, fun hsup ↦ ?_⟩
  exact hT.notMem_splitSide_of_adj hqz.symm (hsup (hT.self_mem_splitSide q p))

private theorem IsPhylogeneticXTree.not_doublyBlocked [Finite V] [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsPhylogeneticXTree leaf)
    {B₁ B₂ : Set (Sym2 V)} (hdisj : Disjoint B₁ B₂)
    (heq : edgeCutCharacter T leaf B₁ = edgeCutCharacter T leaf B₂) :
    ∀ n : ℕ, ∀ p q : V, T.Adj p q → Nat.card (hT.isTree.splitSide q p) = n →
      (∃ a : X, leaf a ∈ hT.isTree.splitSide q p ∧
        (T.deleteEdges B₁).Reachable p (leaf a)) ∨
      (∃ b : X, leaf b ∈ hT.isTree.splitSide q p ∧
        (T.deleteEdges B₂).Reachable p (leaf b)) := by
  classical
  have htree := hT.isTree
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p q hpq hn
    by_contra hblk
    push Not at hblk
    rcases hblk with ⟨hblk₁, hblk₂⟩
    by_cases hql : T.IsTerminalVertex q
    · obtain ⟨x, hx⟩ := (hT.isTerminalVertex_iff_mem_range q).mp hql
      have hx_side : leaf x ∈ htree.splitSide q p := hx ▸ htree.self_mem_splitSide q p
      have he1 : s(p, q) ∈ B₁ := by
        by_contra hnot
        exact hblk₁ x hx_side ((Adj.reachable (deleteEdges_adj.mpr ⟨hpq, hnot⟩)).trans
          (hx ▸ Reachable.rfl))
      have he2 : s(p, q) ∈ B₂ := by
        by_contra hnot
        exact hblk₂ x hx_side ((Adj.reachable (deleteEdges_adj.mpr ⟨hpq, hnot⟩)).trans
          (hx ▸ Reachable.rfl))
      exact Set.disjoint_left.mp hdisj he1 he2
    · have hdeg : 3 ≤ (T.neighborSet q).ncard :=
        hT.three_le_ncard_neighborSet_of_not_terminal q hql
      have hfinN : (T.neighborSet q).Finite := Set.finite_of_ncard_ne_zero (by omega)
      have hp_in : p ∈ T.neighborSet q := hpq.symm
      have hdiff_card : 2 ≤ (T.neighborSet q \ {p}).ncard := by
        have h1 := Set.ncard_sdiff_singleton_add_one hp_in hfinN
        omega
      obtain ⟨z₁, hz₁, z₂, hz₂, hz₁₂⟩ :=
        (Set.one_lt_ncard (hfinN.subset Set.sdiff_subset)).mp
          (by omega : 1 < (T.neighborSet q \ {p}).ncard)
      have hqz₁ : T.Adj q z₁ := hz₁.1
      have hqz₂ : T.Adj q z₂ := hz₂.1
      have hz₁p : z₁ ≠ p := fun h ↦ hz₁.2 (Set.mem_singleton_iff.mpr h)
      have hz₂p : z₂ ≠ p := fun h ↦ hz₂.2 (Set.mem_singleton_iff.mpr h)
      have hsub₁ : htree.splitSide z₁ q ⊂ htree.splitSide q p :=
        htree.splitSide_strictSub_of_adj hpq hqz₁ hz₁p
      have hsub₂ : htree.splitSide z₂ q ⊂ htree.splitSide q p :=
        htree.splitSide_strictSub_of_adj hpq hqz₂ hz₂p
      have hlt₁ : Nat.card (htree.splitSide z₁ q) < n := by
        rw [← hn]
        exact Set.ncard_lt_ncard hsub₁ (Set.toFinite _)
      have hlt₂ : Nat.card (htree.splitSide z₂ q) < n := by
        rw [← hn]
        exact Set.ncard_lt_ncard hsub₂ (Set.toFinite _)
      have h_no_both : ∀ (B B' : Set (Sym2 V)),
          (∀ b : X, leaf b ∈ htree.splitSide q p → ¬(T.deleteEdges B).Reachable q (leaf b)) →
          edgeCutCharacter T leaf B' = edgeCutCharacter T leaf B →
          (∀ a : X, leaf a ∈ htree.splitSide z₁ q → ¬(T.deleteEdges B').Reachable q (leaf a)) ∨
          (∀ a : X, leaf a ∈ htree.splitSide z₂ q → ¬(T.deleteEdges B').Reachable q (leaf a)) := by
        intro B B' hq_no hEq
        by_contra hboth
        push Not at hboth
        rcases hboth with ⟨⟨a₁, ha₁, hr₁⟩, ⟨a₂, ha₂, hr₂⟩⟩
        have hB'_reach : (T.deleteEdges B').Reachable (leaf a₁) (leaf a₂) :=
          hr₁.symm.trans hr₂
        have hpart : (edgeCutCharacter T leaf B).part a₁ = (edgeCutCharacter T leaf B).part a₂ := by
          rw [← hEq]
          exact part_edgeCutCharacter_eq_part_iff.mpr hB'_reach
        have hB_reach : (T.deleteEdges B).Reachable (leaf a₁) (leaf a₂) :=
          part_edgeCutCharacter_eq_part_iff.mp hpart
        obtain ⟨w⟩ := hB_reach
        let wT : T.Walk (leaf a₁) (leaf a₂) := w.map (Hom.ofLE (deleteEdges_le B))
        have hq_mem : q ∈ wT.support := by
          have hdisj_z := htree.disjoint_sector_of_isChild_ne
            (o := q) ⟨hqz₁, htree.isAncestor_root q z₁⟩ ⟨hqz₂, htree.isAncestor_root q z₂⟩ hz₁₂
          have hstep_z : ∀ {u v : V}, T.Adj u v → u ≠ q → v ≠ q →
              (u ∈ htree.splitSide z₁ q ↔ v ∈ htree.splitSide z₁ q) := by
            intro u v huv huq hvq
            constructor <;> intro h
            · by_contra hv
              rw [← Set.mem_compl_iff, htree.compl_splitSide hqz₁.symm] at hv
              exact hvq (htree.eq_endpoints_of_adj_of_mem_splitSide hqz₁.symm huv h hv).2
            · by_contra hu
              rw [← Set.mem_compl_iff, htree.compl_splitSide hqz₁.symm] at hu
              exact huq (htree.eq_endpoints_of_adj_of_mem_splitSide hqz₁.symm huv.symm h hu).2
          have hcross : ∀ {u v : V} (p' : T.Walk u v), u ∈ htree.splitSide z₁ q →
              v ∉ htree.splitSide z₁ q → q ∈ p'.support := by
            intro u v p' hu hv
            induction p' with
            | nil => exact (hv hu).elim
            | @cons x y z hxy q' ih' =>
              by_cases hxq : x = q
              · exact hxq ▸ List.mem_cons_self
              · by_cases hyq : y = q
                · exact List.mem_cons_of_mem x (hyq ▸ q'.start_mem_support)
                · exact List.mem_cons_of_mem x (ih' ((hstep_z hxy hxq hyq).mp hu) hv)
          exact hcross wT ha₁ (Set.disjoint_left.mp hdisj_z.symm ha₂)
        have hq_w : q ∈ w.support := by simpa [wT] using hq_mem
        have hq_reach : (T.deleteEdges B).Reachable q (leaf a₁) :=
          ⟨(w.takeUntil q hq_w).reverse⟩
        exact hq_no a₁ (hsub₁.1 ha₁) hq_reach
      have hcase : ∀ (B B' : Set (Sym2 V)),
          (∀ c : X, leaf c ∈ htree.splitSide q p → ¬(T.deleteEdges B).Reachable p (leaf c)) →
          s(p, q) ∉ B →
          edgeCutCharacter T leaf B' = edgeCutCharacter T leaf B →
          (∃ i : Bool, let z := if i then z₁ else z₂;
            ∀ x : X, leaf x ∈ htree.splitSide z q → ¬(T.deleteEdges B).Reachable q (leaf x) ∧
              ¬(T.deleteEdges B').Reachable q (leaf x)) := by
        intro B B' hp_no heB hEq
        have hq_no : ∀ c : X, leaf c ∈ htree.splitSide q p →
            ¬(T.deleteEdges B).Reachable q (leaf c) := fun c hc hr ↦
          hp_no c hc ((Adj.reachable (deleteEdges_adj.mpr ⟨hpq, heB⟩)).trans hr)
        rcases h_no_both B B' hq_no hEq with h1 | h2
        · exact ⟨true, fun x hx ↦ ⟨hq_no x (hsub₁.1 hx), h1 x hx⟩⟩
        · exact ⟨false, fun x hx ↦ ⟨hq_no x (hsub₂.1 hx), h2 x hx⟩⟩
      by_cases heB₁ : s(p, q) ∈ B₁
      · have heB₂ : s(p, q) ∉ B₂ := fun h ↦ Set.disjoint_left.mp hdisj heB₁ h
        obtain ⟨i, hi⟩ := hcase B₂ B₁ hblk₂ heB₂ heq
        cases i
        · exact absurd (ih _ hlt₂ q z₂ hqz₂ rfl)
            (not_or.mpr ⟨fun ⟨a, ha, hr⟩ ↦ (hi a ha).2 hr, fun ⟨b, hb, hr⟩ ↦ (hi b hb).1 hr⟩)
        · exact absurd (ih _ hlt₁ q z₁ hqz₁ rfl)
            (not_or.mpr ⟨fun ⟨a, ha, hr⟩ ↦ (hi a ha).2 hr, fun ⟨b, hb, hr⟩ ↦ (hi b hb).1 hr⟩)
      · obtain ⟨i, hi⟩ := hcase B₁ B₂ hblk₁ heB₁ heq.symm
        cases i
        · exact absurd (ih _ hlt₂ q z₂ hqz₂ rfl)
            (not_or.mpr ⟨fun ⟨a, ha, hr⟩ ↦ (hi a ha).1 hr, fun ⟨b, hb, hr⟩ ↦ (hi b hb).2 hr⟩)
        · exact absurd (ih _ hlt₁ q z₁ hqz₁ rfl)
            (not_or.mpr ⟨fun ⟨a, ha, hr⟩ ↦ (hi a ha).1 hr, fun ⟨b, hb, hr⟩ ↦ (hi b hb).2 hr⟩)

/-- Every pair of disjoint edge subsets `B₁, B₂` on a finite phylogenetic `X`-tree, where at least
one contains an edge of `T`, induces distinct edge-cut characters
`edgeCutCharacter T leaf B₁ ≠ edgeCutCharacter T leaf B₂`. -/
theorem edgeCutCharacter_ne_of_disjoint_nonempty [Finite V] [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsPhylogeneticXTree leaf)
    {B₁ B₂ : Set (Sym2 V)} (hdisj : Disjoint B₁ B₂)
    (hne : (B₁ ∩ T.edgeSet).Nonempty ∨ (B₂ ∩ T.edgeSet).Nonempty) :
    edgeCutCharacter T leaf B₁ ≠ edgeCutCharacter T leaf B₂ := by
  classical
  intro heq
  have htree := hT.isTree
  have h_edge : ∀ {A B : Set (Sym2 V)} {e : Sym2 V}, Disjoint A B →
      edgeCutCharacter T leaf A = edgeCutCharacter T leaf B →
      e ∈ A → e ∈ T.edgeSet → False := by
    intro A B e hdisj' heq' heA heE
    induction e using Sym2.ind with | _ u v =>
    have huv : T.Adj u v := T.mem_edgeSet.mp heE
    have h1 := hT.not_doublyBlocked hdisj' heq' (Nat.card (htree.splitSide v u)) u v huv rfl
    have h2 := hT.not_doublyBlocked hdisj' heq' (Nat.card (htree.splitSide u v)) v u huv.symm rfl
    have hno_u : ¬∃ b : X, leaf b ∈ htree.splitSide v u ∧
        (T.deleteEdges A).Reachable u (leaf b) := by
      rintro ⟨b, hb, hr⟩
      have hbr : T.IsBridge s(u, v) := isAcyclic_iff_forall_adj_isBridge.mp htree.isAcyclic huv
      have hr' := hr.mono (deleteEdges_anti (Set.singleton_subset_iff.mpr heA))
      have hb' := (htree.reachable_deleteEdges_singleton_iff_mem_splitSide huv (leaf b)).2.mpr hb
      exact isBridge_iff.mp hbr (hr'.trans hb'.symm)
    have hno_v : ¬∃ a : X, leaf a ∈ htree.splitSide u v ∧
        (T.deleteEdges A).Reachable v (leaf a) := by
      rintro ⟨a, ha, hr⟩
      have hbr : T.IsBridge s(u, v) := isAcyclic_iff_forall_adj_isBridge.mp htree.isAcyclic huv
      have hr' := hr.mono (deleteEdges_anti (Set.singleton_subset_iff.mpr heA))
      have ha' := (htree.reachable_deleteEdges_singleton_iff_mem_splitSide huv (leaf a)).1.mpr ha
      exact isBridge_iff.mp hbr (ha'.trans hr'.symm)
    obtain ⟨b, hb, hrb⟩ := h1.resolve_left hno_u
    obtain ⟨a, ha, hra⟩ := h2.resolve_left hno_v
    have heB : s(u, v) ∉ B := fun h ↦ Set.disjoint_left.mp hdisj' heA h
    have hB_reach : (T.deleteEdges B).Reachable (leaf a) (leaf b) :=
      hra.symm.trans ((Adj.reachable (deleteEdges_adj.mpr ⟨huv.symm, fun h ↦
        heB (by simpa [Sym2.eq_swap] using h)⟩)).trans hrb)
    have hpart : (edgeCutCharacter T leaf A).part a = (edgeCutCharacter T leaf A).part b := by
      rw [heq']
      exact part_edgeCutCharacter_eq_part_iff.mpr hB_reach
    have hA_reach : (T.deleteEdges A).Reachable (leaf a) (leaf b) :=
      part_edgeCutCharacter_eq_part_iff.mp hpart
    have hbr : T.IsBridge s(u, v) := isAcyclic_iff_forall_adj_isBridge.mp htree.isAcyclic huv
    have ha' := (htree.reachable_deleteEdges_singleton_iff_mem_splitSide huv (leaf a)).1.mpr ha
    have hb' := (htree.reachable_deleteEdges_singleton_iff_mem_splitSide huv (leaf b)).2.mpr hb
    exact isBridge_iff.mp hbr
      ((ha'.trans (hA_reach.mono (deleteEdges_anti (Set.singleton_subset_iff.mpr heA)))).trans
        hb'.symm)
  rcases hne with ⟨e, he1, heE⟩ | ⟨e, he2, heE⟩
  · exact h_edge hdisj heq he1 heE
  · exact h_edge hdisj.symm heq.symm he2 heE

end MatchingAndEdgeCuts

/-! ### 3. R-State Character Definability and Semple–Steel Threshold -/

section Thresholds

variable {V X : Type*}

/-- A finite collection `C` of characters defines `(T, leaf)` using at most `r`-state
characters if `C` defines `(T, leaf)` among all finite phylogenetic `X`-trees and every
character `χ ∈ C` has at most `r` parts (`χ.parts.card ≤ r`). -/
def DefinesByRStateCharacters [Fintype X] [DecidableEq X]
    (T : SimpleGraph V) (leaf : X ↪ V) (r : ℕ)
    (C : Finset (Finpartition (Finset.univ : Finset X))) : Prop :=
  T.DefinesByCharacters leaf C ∧ ∀ χ ∈ C, χ.parts.card ≤ r

theorem definesByRStateCharacters_def [Fintype X] [DecidableEq X]
    (T : SimpleGraph V) (leaf : X ↪ V) (r : ℕ)
    (C : Finset (Finpartition (Finset.univ : Finset X))) :
    T.DefinesByRStateCharacters leaf r C ↔
      T.DefinesByCharacters leaf C ∧ ∀ χ ∈ C, χ.parts.card ≤ r :=
  Iff.rfl

/-- `XTreeIso` preserves `DefinesByRStateCharacters`. -/
theorem XTreeIso.definesByRStateCharacters_iff {V₁ V₂ : Type*} [Fintype X] [DecidableEq X]
    {T₁ : SimpleGraph V₁} {leaf₁ : X ↪ V₁} {T₂ : SimpleGraph V₂} {leaf₂ : X ↪ V₂}
    (e : XTreeIso T₁ leaf₁ T₂ leaf₂) {r : ℕ}
    {C : Finset (Finpartition (Finset.univ : Finset X))} :
    T₁.DefinesByRStateCharacters leaf₁ r C ↔ T₂.DefinesByRStateCharacters leaf₂ r C := by
  simp only [definesByRStateCharacters_def, e.definesByCharacters_iff]

/-- The minimum number of `r`-state convex characters required to define `(T, leaf)` among all
finite phylogenetic `X`-trees (`sInf {k | ∃ C, T.DefinesByRStateCharacters leaf r C ∧ C.card = k}`).
-/
@[expose] noncomputable def minDefiningCharacters [Fintype X] [DecidableEq X]
    (T : SimpleGraph V) (leaf : X ↪ V) (r : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ C : Finset (Finpartition (Finset.univ : Finset X)),
    T.DefinesByRStateCharacters leaf r C ∧ C.card = k}

theorem minDefiningCharacters_def [Fintype X] [DecidableEq X]
    (T : SimpleGraph V) (leaf : X ↪ V) (r : ℕ) :
    minDefiningCharacters T leaf r =
      sInf {k : ℕ | ∃ C : Finset (Finpartition (Finset.univ : Finset X)),
        T.DefinesByRStateCharacters leaf r C ∧ C.card = k} :=
  rfl

/-- `XTreeIso` preserves `minDefiningCharacters`. -/
theorem XTreeIso.minDefiningCharacters_eq {V₁ V₂ : Type*} [Fintype X] [DecidableEq X]
    {T₁ : SimpleGraph V₁} {leaf₁ : X ↪ V₁} {T₂ : SimpleGraph V₂} {leaf₂ : X ↪ V₂}
    (e : XTreeIso T₁ leaf₁ T₂ leaf₂) (r : ℕ) :
    minDefiningCharacters T₁ leaf₁ r = minDefiningCharacters T₂ leaf₂ r := by
  simp only [minDefiningCharacters_def, e.definesByRStateCharacters_iff]

private theorem exists_edgeCut_definesByRStateCharacters [Finite V] [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    {r : ℕ} (hr : 2 ≤ r) (hX : 3 ≤ Fintype.card X) :
    ∃ C : Finset (Finpartition (Finset.univ : Finset X)),
      T.DefinesByRStateCharacters leaf r C ∧ C.card ≤ Fintype.card X - 3 := by
  classical
  have hfinE : T.internalEdgeSet.Finite := Set.toFinite _
  let Efin : Finset (Sym2 V) := hfinE.toFinset
  let C : Finset (Finpartition (Finset.univ : Finset X)) :=
    Efin.image fun e ↦ edgeCutCharacter T leaf {e}
  have hdefQ : T.DefinesByQuartets leaf {q : Quartet X | T.DisplaysQuartet leaf q} :=
    hT.definesByAllQuartets
  have hC_conv : ∀ χ ∈ C, T.IsConvexCharacter leaf χ := by
    intro χ hχ
    rcases Finset.mem_image.mp hχ with ⟨e, _, rfl⟩
    exact isConvexCharacter_edgeCutCharacter hT.isTree leaf {e}
  have hC_r : ∀ χ ∈ C, χ.parts.card ≤ r := by
    intro χ hχ
    rcases Finset.mem_image.mp hχ with ⟨e, _, rfl⟩
    have hle := card_parts_edgeCutCharacter_le hT.isTree leaf {e}
    rw [Set.ncard_singleton] at hle
    omega
  have hC_def : T.DefinesByCharacters leaf C := by
    refine ⟨hC_conv, fun {V'} _ {T'} {leaf'} hT' hC' ↦ ?_⟩
    refine hdefQ.nonempty_xTreeIso hT' fun q hq ↦ ?_
    obtain ⟨e, he, hdist⟩ := exists_distinguishesEdge_of_displaysQuartet hT.isTree hq
    have he_mem : e ∈ Efin := hfinE.mem_toFinset.mpr he
    have hχ_mem : edgeCutCharacter T leaf {e} ∈ C := Finset.mem_image_of_mem _ he_mem
    refine displaysQuartet_of_isConvexCharacter_edgeCutCharacter hT.isTree hdist rfl
      (fun p₁ p₂ hqp ↦ ?_) (hC' _ hχ_mem)
    rw [Set.disjoint_singleton_right]
    intro he_hull
    obtain ⟨a, b, c, d, hab, hcd, _hac, _had, _hbc, _hbd, hq_eq⟩ := q.exists_ofFour
    have hqp' := hqp
    rw [hq_eq, Quartet.toSym2_ofFour] at hqp'
    have hside : ∀ {x y : X}, x ≠ y → p₁ = s(x, y) → False := by
      intro x y _ hp₁
      have hhull_le : T.subtreeHull (leaf '' (p₁ : Set X)) ≤
          hT.isTree.pathSubgraph (leaf x) (leaf y) := by
        refine subtreeHull_le_of_isSubtree (hT.isTree.isSubtree_pathSubgraph _ _) ?_
        rintro _ ⟨z, hz, rfl⟩
        rw [hp₁] at hz
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact hT.isTree.left_mem_verts_pathSubgraph _ _
        · exact hT.isTree.right_mem_verts_pathSubgraph _ _
      have he_sub : e ∈ (hT.isTree.pathSubgraph (leaf x) (leaf y)).edgeSet :=
        (Subgraph.edgeSet_mono hhull_le) he_hull
      have hpath_e : e ∈ (hT.isTree.uniquePath (leaf x) (leaf y)).edges := by
        simpa [IsTree.pathSubgraph_def, Walk.edgeSet_toSubgraph] using he_sub
      have hreach_del := (hdist.2 p₁ p₂ hqp).1 x (hp₁ ▸ Sym2.mem_mk_left x y)
        y (hp₁ ▸ Sym2.mem_mk_right x y)
      obtain ⟨w⟩ := hreach_del
      let wT : T.Walk (leaf x) (leaf y) := w.map (Hom.ofLE (deleteEdges_le {e}))
      have he_wT : e ∉ wT.edges := by
        intro he_in
        rw [Walk.edges_map] at he_in
        rcases List.mem_map.mp he_in with ⟨e', he', he'_eq⟩
        have hw_del := w.edges_subset_edgeSet he'
        rw [edgeSet_deleteEdges] at hw_del
        have he_eq : e = e' := by simpa [Hom.ofLE] using he'_eq.symm
        exact hw_del.2 (he_eq ▸ Set.mem_singleton e)
      have huniq : hT.isTree.uniquePath (leaf x) (leaf y) = wT.toPath.val :=
        (hT.isTree.uniquePath_eq_of_isPath wT.toPath.property).symm
      rw [huniq] at hpath_e
      exact he_wT (Walk.edges_bypass_subset_edges wT hpath_e)
    rcases Sym2.eq_iff.mp hqp' with ⟨hp₁, _⟩ | ⟨_, hp₁⟩
    · exact hside hab hp₁.symm
    · exact hside hcd hp₁.symm
  have hcardC : C.card ≤ Fintype.card X - 3 := by
    have h1 : C.card ≤ Efin.card := Finset.card_image_le
    have h2 : Efin.card = T.internalEdgeSet.ncard := by
      rw [← Set.ncard_coe_finset]; simp [Efin]
    have h3 : T.internalEdgeSet.ncard + 3 = Fintype.card X :=
      hT.ncard_internalEdgeSet_add_three hX
    omega
  exact ⟨C, ⟨hC_def, hC_r⟩, hcardC⟩

/-- Every finite binary phylogenetic `X`-tree `(T, leaf)` is defined by the finite collection of
single-edge cuts `edgeCutCharacter T leaf {e}` across `e ∈ T.internalEdgeSet` whenever `2 ≤ r` and
`3 ≤ |X|`, yielding `minDefiningCharacters T leaf r ≤ |X| - 3`. -/
theorem minDefiningCharacters_le_ncard_internalEdgeSet [Finite V] [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    {r : ℕ} (hr : 2 ≤ r) (hX : 3 ≤ Fintype.card X) :
    minDefiningCharacters T leaf r ≤ Fintype.card X - 3 := by
  obtain ⟨C, hC_def, hC_card⟩ := exists_edgeCut_definesByRStateCharacters hT hr hX
  rw [minDefiningCharacters_def]
  exact (Nat.sInf_le (s := {k : ℕ | ∃ C : Finset (Finpartition (Finset.univ : Finset X)),
    T.DefinesByRStateCharacters leaf r C ∧ C.card = k}) ⟨C, hC_def, rfl⟩).trans hC_card

/-- Transport of a partition `χ : Finpartition (Finset.univ : Finset X)` along an equivalence
`σ : X ≃ Y`. -/
private def mapFinpartition [Fintype X] [DecidableEq X] {Y : Type*} [Fintype Y] [DecidableEq Y]
    (σ : X ≃ Y) (χ : Finpartition (Finset.univ : Finset X)) :
    Finpartition (Finset.univ : Finset Y) where
  parts := χ.parts.image (Finset.map σ.toEmbedding)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    rcases Finset.mem_image.mp hA with ⟨A₀, hA₀, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨B₀, hB₀, rfl⟩
    change Disjoint (A₀.map σ.toEmbedding) (B₀.map σ.toEmbedding)
    rw [Finset.disjoint_left]
    intro y hyA hyB
    rcases Finset.mem_map.mp hyA with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_map.mp hyB with ⟨x₂, hx₂, heq⟩
    have hx := σ.injective heq
    subst hx
    exact Finset.disjoint_left.mp (χ.disjoint hA₀ hB₀ fun h ↦ hAB (congrArg _ h)) hx₁ hx₂
  sup_parts := by
    ext y
    simp only [Finset.mem_sup, Finset.mem_image, id_eq, Finset.mem_univ, iff_true]
    refine ⟨_, ⟨χ.part (σ.symm y), χ.part_mem.mpr (Finset.mem_univ _), rfl⟩, ?_⟩
    exact Finset.mem_map.mpr ⟨σ.symm y, χ.mem_part (Finset.mem_univ _), σ.apply_symm_apply y⟩
  bot_notMem := by
    intro hbot
    rcases Finset.mem_image.mp hbot with ⟨A, hA, hA_eq⟩
    obtain ⟨a, ha⟩ := χ.nonempty_of_mem_parts hA
    have : σ a ∈ (⊥ : Finset Y) := hA_eq ▸ Finset.mem_map.mpr ⟨a, ha, rfl⟩
    simp at this

private theorem mapFinpartition_injective [Fintype X] [DecidableEq X]
    {Y : Type*} [Fintype Y] [DecidableEq Y] (σ : X ≃ Y) :
    Function.Injective (mapFinpartition (X := X) (Y := Y) σ) := by
  intro χ₁ χ₂ heq
  apply Finpartition.ext_iff.mpr
  ext A
  have heq_parts : ∀ y : X,
      Finset.map σ.toEmbedding (χ₁.part y) = Finset.map σ.toEmbedding (χ₂.part y) := fun y ↦ by
    have hmem₁ : Finset.map σ.toEmbedding (χ₁.part y) ∈ (mapFinpartition σ χ₁).parts :=
      Finset.mem_image_of_mem _ (χ₁.part_mem.mpr (Finset.mem_univ y))
    have hy₁ : σ y ∈ Finset.map σ.toEmbedding (χ₁.part y) :=
      Finset.mem_map.mpr ⟨y, χ₁.mem_part (Finset.mem_univ y), rfl⟩
    have hmem₂ : Finset.map σ.toEmbedding (χ₂.part y) ∈ (mapFinpartition σ χ₂).parts :=
      Finset.mem_image_of_mem _ (χ₂.part_mem.mpr (Finset.mem_univ y))
    have hy₂ : σ y ∈ Finset.map σ.toEmbedding (χ₂.part y) :=
      Finset.mem_map.mpr ⟨y, χ₂.mem_part (Finset.mem_univ y), rfl⟩
    rw [← (mapFinpartition σ χ₁).part_eq_of_mem hmem₁ hy₁, heq,
      (mapFinpartition σ χ₂).part_eq_of_mem hmem₂ hy₂]
  constructor <;> intro hA
  · obtain ⟨y, hy⟩ := χ₁.nonempty_of_mem_parts hA
    have hAy : χ₁.part y = A := χ₁.part_eq_of_mem hA hy
    have heq' := Finset.map_injective σ.toEmbedding (heq_parts y)
    rw [hAy] at heq'
    rw [heq']
    exact χ₂.part_mem.mpr (Finset.mem_univ y)
  · obtain ⟨y, hy⟩ := χ₂.nonempty_of_mem_parts hA
    have hAy : χ₂.part y = A := χ₂.part_eq_of_mem hA hy
    have heq' := Finset.map_injective σ.toEmbedding (heq_parts y)
    rw [hAy] at heq'
    rw [← heq']
    exact χ₁.part_mem.mpr (Finset.mem_univ y)

private theorem isConvexCharacter_mapFinpartition [Fintype X] [DecidableEq X]
    {Y : Type*} [Fintype Y] [DecidableEq Y] (σ : X ≃ Y)
    {T : SimpleGraph V} {leaf : X ↪ V} {χ : Finpartition (Finset.univ : Finset X)} :
    T.IsConvexCharacter (σ.symm.toEmbedding.trans leaf) (mapFinpartition σ χ) ↔
      T.IsConvexCharacter leaf χ := by
  have himg : ∀ A : Finset X,
      (σ.symm.toEmbedding.trans leaf) '' ((A.map σ.toEmbedding : Finset Y) : Set Y) =
        leaf '' (A : Set X) := fun A ↦ by
    ext v
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_map, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by simp⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨σ x, ⟨x, hx, rfl⟩, by simp⟩
  constructor
  · intro h A hA B hB hAB
    have hA' : A.map σ.toEmbedding ∈ (mapFinpartition σ χ).parts := Finset.mem_image_of_mem _ hA
    have hB' : B.map σ.toEmbedding ∈ (mapFinpartition σ χ).parts := Finset.mem_image_of_mem _ hB
    have hne' : A.map σ.toEmbedding ≠ B.map σ.toEmbedding :=
      fun heq ↦ hAB (Finset.map_injective σ.toEmbedding heq)
    simpa only [himg] using h hA' hB' hne'
  · intro h A' hA' B' hB' hAB'
    rcases Finset.mem_image.mp hA' with ⟨A, hA, rfl⟩
    rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
    have hne : A ≠ B := fun heq ↦ hAB' (congrArg _ heq)
    simpa only [himg] using h hA hB hne

private theorem card_parts_mapFinpartition [Fintype X] [DecidableEq X]
    {Y : Type*} [Fintype Y] [DecidableEq Y] (σ : X ≃ Y)
    (χ : Finpartition (Finset.univ : Finset X)) :
    (mapFinpartition σ χ).parts.card = χ.parts.card :=
  Finset.card_image_of_injective _ (Finset.map_injective σ.toEmbedding)

private theorem definesByCharacters_mapFinpartition [Fintype X] [DecidableEq X]
    {Y : Type*} [Fintype Y] [DecidableEq Y] (σ : X ≃ Y)
    {T : SimpleGraph V} {leaf : X ↪ V}
    {C : Finset (Finpartition (Finset.univ : Finset X))} :
    T.DefinesByCharacters (σ.symm.toEmbedding.trans leaf) (C.image (mapFinpartition σ)) ↔
      T.DefinesByCharacters leaf C := by
  constructor
  · rintro ⟨hC, huniq⟩
    refine ⟨fun χ hχ ↦ (isConvexCharacter_mapFinpartition σ).mp
        (hC _ (Finset.mem_image_of_mem _ hχ)),
      fun {V'} _ {T'} {leaf'} hT' hC' ↦ ?_⟩
    let leafY' : Y ↪ V' := σ.symm.toEmbedding.trans leaf'
    have hTY' : T'.IsPhylogeneticXTree leafY' := by
      refine ⟨hT'.isTree, fun v ↦ ?_, hT'.three_le_ncard_neighborSet_of_not_terminal⟩
      rw [hT'.isTerminalVertex_iff_mem_range v]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨σ x, by simpa [leafY'] using hx⟩,
        fun ⟨y, hy⟩ ↦ ⟨σ.symm y, by simpa [leafY'] using hy⟩⟩
    obtain ⟨f⟩ := huniq hTY' fun χ' hχ' ↦ by
      rcases Finset.mem_image.mp hχ' with ⟨χ, hχ, rfl⟩
      exact (isConvexCharacter_mapFinpartition σ).mpr (hC' χ hχ)
    exact ⟨⟨f.toRelIso, fun x ↦ by simpa [leafY'] using f.map_leaf (σ x)⟩⟩
  · rintro ⟨hC, huniq⟩
    refine ⟨fun χ' hχ' ↦ ?_, fun {V'} _ {T'} {leaf'} hT' hC' ↦ ?_⟩
    · rcases Finset.mem_image.mp hχ' with ⟨χ, hχ, rfl⟩
      exact (isConvexCharacter_mapFinpartition σ).mpr (hC χ hχ)
    · let leafX' : X ↪ V' := σ.toEmbedding.trans leaf'
      have hTX' : T'.IsPhylogeneticXTree leafX' := by
        refine ⟨hT'.isTree, fun v ↦ ?_, hT'.three_le_ncard_neighborSet_of_not_terminal⟩
        rw [hT'.isTerminalVertex_iff_mem_range v]
        exact ⟨fun ⟨y, hy⟩ ↦ ⟨σ.symm y, by simpa [leafX'] using hy⟩,
          fun ⟨x, hx⟩ ↦ ⟨σ x, by simpa [leafX'] using hx⟩⟩
      obtain ⟨f⟩ := huniq hTX' fun χ hχ ↦ by
        have h' := hC' (mapFinpartition σ χ) (Finset.mem_image_of_mem _ hχ)
        have hcomp : σ.symm.toEmbedding.trans leafX' = leaf' := by
          ext y; simp [leafX']
        exact (isConvexCharacter_mapFinpartition σ).mp (hcomp.symm ▸ h')
      exact ⟨⟨f.toRelIso, fun y ↦ by simp [leafX']⟩⟩

/-- The extremal function `d_r(n)`: the maximum of `minDefiningCharacters T leaf r` over all
binary phylogenetic `Fin n`-trees `(T, leaf)` on `Fin (2 * n - 2)` vertices (with `3 ≤ n` and
`2 ≤ r`, realizing all finite binary phylogenetic `n`-taxon trees up to `XTreeIso`). -/
@[expose] noncomputable def extremalDefiningCharacters (r n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ (T : SimpleGraph (Fin (2 * n - 2))) (leaf : Fin n ↪ Fin (2 * n - 2)),
    T.IsBinaryPhylogeneticXTree leaf ∧ minDefiningCharacters T leaf r = k}

theorem extremalDefiningCharacters_def (r n : ℕ) :
    extremalDefiningCharacters r n =
      sSup {k : ℕ | ∃ (T : SimpleGraph (Fin (2 * n - 2))) (leaf : Fin n ↪ Fin (2 * n - 2)),
        T.IsBinaryPhylogeneticXTree leaf ∧ minDefiningCharacters T leaf r = k} :=
  rfl

/-- Any finite binary phylogenetic `X`-tree on `|X| = n ≥ 3` leaves (in any vertex type universe)
can be mapped into `Fin (2 * n - 2)` via `XTreeIso`, giving
`minDefiningCharacters T leaf r ≤ extremalDefiningCharacters r n`. -/
theorem extremalDefiningCharacters_ge_of_isBinary [Finite V] [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    {r n : ℕ} (hr : 2 ≤ r) (hX : Fintype.card X = n) (hn : 3 ≤ n) :
    minDefiningCharacters T leaf r ≤ extremalDefiningCharacters r n := by
  classical
  have hfinV : Fintype V := Fintype.ofFinite V
  have hleaves : T.leaves.card = n := by
    have hleq : T.leaves = Finset.univ.map leaf := by
      ext v; rw [mem_leaves_iff_isTerminalVertex, hT.isTerminalVertex_iff_mem_range]; simp
    rw [hleq, Finset.card_map, Finset.card_univ, hX]
  have hint_eq : (T.internalNodes : Set V) = T.internalVertices := by
    ext v
    simp [mem_internalNodes_iff, ← mem_leaves_iff, mem_leaves_iff_isTerminalVertex,
      mem_internalVertices_iff]
  have hint_card : T.internalNodes.card + 2 = n := by
    rw [← Set.ncard_coe_finset, hint_eq]
    simpa [hX] using hT.ncard_internalVertices_add_two
  have hV_card : Fintype.card V = 2 * n - 2 := by
    have := card_leaves_add_card_internalNodes (G := T)
    omega
  let σV : V ≃ Fin (2 * n - 2) := (Fintype.equivFin V).trans (finCongr hV_card)
  let σX : X ≃ Fin n := (Fintype.equivFin X).trans (finCongr hX)
  let T₀ : SimpleGraph (Fin (2 * n - 2)) := T.comap σV.symm
  let leaf₀ : Fin n ↪ Fin (2 * n - 2) := (σX.symm.toEmbedding.trans leaf).trans σV.toEmbedding
  let iso : XTreeIso T (σX.symm.toEmbedding.trans leaf) T₀ leaf₀ :=
    ⟨⟨σV, by simp [T₀]⟩, fun _ ↦ rfl⟩
  have hT_comp : T.IsBinaryPhylogeneticXTree (σX.symm.toEmbedding.trans leaf) := by
    refine ⟨⟨hT.isTree, fun v ↦ ?_, hT.three_le_ncard_neighborSet_of_not_terminal⟩,
      hT.ncard_neighborSet_eq_three_of_not_terminal⟩
    rw [hT.isTerminalVertex_iff_mem_range v]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨σX x, by simp⟩
    · rintro ⟨i, rfl⟩; exact ⟨σX.symm i, rfl⟩
  have hT₀ : T₀.IsBinaryPhylogeneticXTree leaf₀ := (iso.isBinaryPhylogeneticXTree_iff).mp hT_comp
  have hmin_eq : minDefiningCharacters T leaf r = minDefiningCharacters T₀ leaf₀ r := by
    rw [← iso.minDefiningCharacters_eq r]
    simp only [minDefiningCharacters_def]
    congr 1
    ext k
    simp only [Set.mem_ofPred_eq, definesByRStateCharacters_def]
    constructor
    · rintro ⟨C, ⟨hdef, hrC⟩, rfl⟩
      refine ⟨C.image (mapFinpartition σX), ⟨(definesByCharacters_mapFinpartition σX).mpr hdef,
        fun χ' hχ' ↦ ?_⟩, Finset.card_image_of_injective _ (mapFinpartition_injective σX)⟩
      rcases Finset.mem_image.mp hχ' with ⟨χ, hχ, rfl⟩
      rw [card_parts_mapFinpartition]
      exact hrC χ hχ
    · rintro ⟨C', ⟨hdef', hrC'⟩, rfl⟩
      have hcomp_eq : σX.symm.symm.toEmbedding.trans (σX.symm.toEmbedding.trans leaf) = leaf := by
        ext x; simp
      refine ⟨C'.image (mapFinpartition σX.symm), ⟨?_, fun χ hχ ↦ ?_⟩,
        Finset.card_image_of_injective _ (mapFinpartition_injective σX.symm)⟩
      · have h := (definesByCharacters_mapFinpartition σX.symm).mpr hdef'
        rwa [hcomp_eq] at h
      · rcases Finset.mem_image.mp hχ with ⟨χ', hχ', rfl⟩
        rw [card_parts_mapFinpartition]
        exact hrC' χ' hχ'
  have hbdd : BddAbove {k : ℕ | ∃ (T : SimpleGraph (Fin (2 * n - 2)))
      (leaf : Fin n ↪ Fin (2 * n - 2)),
      T.IsBinaryPhylogeneticXTree leaf ∧ minDefiningCharacters T leaf r = k} := by
    refine ⟨n - 3, ?_⟩
    rintro k ⟨T', leaf', hT', rfl⟩
    simpa [Fintype.card_fin] using
      minDefiningCharacters_le_ncard_internalEdgeSet hT' hr (by simpa)
  rw [hmin_eq]
  exact le_csSup hbdd ⟨T₀, leaf₀, hT₀, rfl⟩

/-- The Semple–Steel lower bound on `minDefiningCharacters`:
`⌈(|X| - 3) / (r - 1)⌉ = (|X| - 3 + (r - 1) - 1) / (r - 1) ≤ minDefiningCharacters T leaf r`.
-/
theorem semple_steel_lower_bound_minDefiningCharacters [Finite V] [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    {r : ℕ} (hr : 2 ≤ r) (hX : 3 ≤ Fintype.card X) :
    (Fintype.card X - 3 + (r - 1) - 1) / (r - 1) ≤ minDefiningCharacters T leaf r := by
  classical
  have hne : {k : ℕ | ∃ C : Finset (Finpartition (Finset.univ : Finset X)),
      T.DefinesByRStateCharacters leaf r C ∧ C.card = k}.Nonempty := by
    obtain ⟨C, hC_def, _⟩ := exists_edgeCut_definesByRStateCharacters hT hr hX
    exact ⟨C.card, C, hC_def, rfl⟩
  obtain ⟨C, ⟨hdef, hr_bound⟩, hcard⟩ := Nat.sInf_mem hne
  change (Fintype.card X - 3 + (r - 1) - 1) / (r - 1) ≤
    sInf {k : ℕ | ∃ C : Finset (Finpartition (Finset.univ : Finset X)),
      T.DefinesByRStateCharacters leaf r C ∧ C.card = k}
  rw [← hcard]
  exact semple_steel_lower_bound_div_of_definesByCharacters hT hr hX hr_bound hdef

private theorem exists_binaryPhylogeneticXTree_succ {n : ℕ} (hn : 3 ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (T : SimpleGraph V) (leaf : Fin n ↪ V),
      T.IsBinaryPhylogeneticXTree leaf := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨Option (Fin 3), inferInstance, clawGraph 3, clawLeaf 3,
      isBinaryPhylogeneticXTree_clawGraph_three⟩
  | succ k hk ih =>
    rcases ih with ⟨V, hfinV, T, leaf, hT⟩
    classical
    have hk0 : 0 < k := by omega
    let x₀ : Fin k := ⟨0, hk0⟩
    let l₁ : V := leaf x₀
    have hl₁_term : T.IsTerminalVertex l₁ := hT.isTerminalVertex_leaf x₀
    let W := {v : V // v ≠ l₁} ⊕ {v : Option (Fin 3) // v ≠ some 0}
    let G : SimpleGraph W := glueTrees T (clawGraph 3) l₁ (some 0)
    have hT_glued : G.IsTree := isTree_glueTrees hT.isTree (isTree_clawGraph 3) hl₁_term
      (isTerminalVertex_clawGraph_some 3 0)
    let leafFun : Fin (k + 1) → W := fun i ↦
      if hi : i.val < k then
        if h0 : i.val = 0 then Sum.inr ⟨some 1, by decide⟩
        else Sum.inl ⟨leaf ⟨i.val, hi⟩, fun h ↦ h0 (congrArg Fin.val (leaf.injective h))⟩
      else Sum.inr ⟨some 2, by decide⟩
    have hleaf_zero : leafFun ⟨0, by omega⟩ = Sum.inr ⟨some 1, by decide⟩ := by
      simp [leafFun, hk0]
    have hleaf_mid : ∀ {m : ℕ} (hm : m < k) (hm0 : m ≠ 0),
        leafFun ⟨m, by omega⟩ =
          Sum.inl ⟨leaf ⟨m, hm⟩, fun h ↦ hm0 (congrArg Fin.val (leaf.injective h))⟩ := by
      intro m hm hm0
      simp [leafFun, hm, hm0]
    have hleaf_last : leafFun ⟨k, Nat.lt_succ_self k⟩ = Sum.inr ⟨some 2, by decide⟩ := by
      simp [leafFun]
    let leaf' : Fin (k + 1) ↪ W :=
      { toFun := leafFun
        inj' i j hij := by
          by_cases hi : i.val < k <;> by_cases hj : j.val < k
          · by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
            · exact Fin.ext (hi0.trans hj0.symm)
            · have hi' : leafFun i = Sum.inr ⟨some 1, by decide⟩ := by
                have heq : i = ⟨0, by omega⟩ := Fin.ext hi0
                rw [heq, hleaf_zero]
              have hj' := hleaf_mid hj hj0
              have hj_eq : j = ⟨j.val, by omega⟩ := rfl
              rw [hi', hj_eq, hj'] at hij
              cases hij
            · have hj' : leafFun j = Sum.inr ⟨some 1, by decide⟩ := by
                have heq : j = ⟨0, by omega⟩ := Fin.ext hj0
                rw [heq, hleaf_zero]
              have hi' := hleaf_mid hi hi0
              have hi_eq : i = ⟨i.val, by omega⟩ := rfl
              rw [hi_eq, hi', hj'] at hij
              cases hij
            · have hi' := hleaf_mid hi hi0
              have hj' := hleaf_mid hj hj0
              have hi_eq : i = ⟨i.val, by omega⟩ := rfl
              have hj_eq : j = ⟨j.val, by omega⟩ := rfl
              rw [hi_eq, hj_eq, hi', hj'] at hij
              exact Fin.ext (congrArg (Fin.val : Fin k → ℕ)
                (leaf.injective (congrArg Subtype.val (Sum.inl.inj hij))))
          · have hj' : leafFun j = Sum.inr ⟨some 2, by decide⟩ := by
              have hj_lt := j.isLt
              have hj_eq : j.val = k := by omega
              rw [show j = ⟨k, Nat.lt_succ_self k⟩ from Fin.ext hj_eq, hleaf_last]
            by_cases hi0 : i.val = 0
            · have hi' : leafFun i = Sum.inr ⟨some 1, by decide⟩ := by
                rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, hleaf_zero]
              rw [hi', hj'] at hij
              have : (1 : Fin 3) = 2 := Option.some.inj (congrArg Subtype.val (Sum.inr.inj hij))
              exact absurd this (by decide)
            · have hi' := hleaf_mid hi hi0
              rw [show i = ⟨i.val, by omega⟩ from rfl, hi', hj'] at hij
              cases hij
          · have hi' : leafFun i = Sum.inr ⟨some 2, by decide⟩ := by
              have hi_lt := i.isLt
              have hi_eq : i.val = k := by omega
              rw [show i = ⟨k, Nat.lt_succ_self k⟩ from Fin.ext hi_eq, hleaf_last]
            by_cases hj0 : j.val = 0
            · have hj' : leafFun j = Sum.inr ⟨some 1, by decide⟩ := by
                rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, hleaf_zero]
              rw [hi', hj'] at hij
              have : (2 : Fin 3) = 1 := Option.some.inj (congrArg Subtype.val (Sum.inr.inj hij))
              exact absurd this (by decide)
            · have hj' := hleaf_mid hj hj0
              rw [show j = ⟨j.val, by omega⟩ from rfl, hi', hj'] at hij
              cases hij
          · have hi_lt := i.isLt
            have hj_lt := j.isLt
            exact Fin.ext (by omega) }
    have hbin_G : G.IsBinaryPhylogeneticXTree leaf' := by
      have hl₂_term : (clawGraph 3).IsTerminalVertex (some 0) :=
        isTerminalVertex_clawGraph_some 3 0
      have hrange : ∀ w, G.IsTerminalVertex w ↔ w ∈ Set.range leaf' := fun w ↦ by
        rw [← mem_leaves_iff_isTerminalVertex]
        cases w with
        | inl x =>
          rw [mem_leaves_glueTrees_inl_iff hl₂_term x, mem_leaves_iff_isTerminalVertex,
            hT.isTerminalVertex_iff_mem_range]
          constructor
          · rintro ⟨i, hi⟩
            have hi0 : i.val ≠ 0 := fun h ↦ x.property (by
              have : i = x₀ := Fin.ext h
              exact hi ▸ congrArg leaf this)
            refine ⟨⟨i.val, by omega⟩, ?_⟩
            change leafFun ⟨i.val, by omega⟩ = Sum.inl x
            rw [hleaf_mid i.isLt hi0]
            exact congrArg Sum.inl (Subtype.ext hi)
          · rintro ⟨i, hi⟩
            change leafFun i = Sum.inl x at hi
            by_cases hik : i.val < k
            · by_cases hi0 : i.val = 0
              · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, hleaf_zero] at hi
                cases hi
              · have hi' := hleaf_mid hik hi0
                rw [show i = ⟨i.val, by omega⟩ from rfl, hi'] at hi
                exact ⟨⟨i.val, hik⟩, congrArg Subtype.val (Sum.inl.inj hi)⟩
            · have hi_lt := i.isLt
              rw [show i = ⟨k, Nat.lt_succ_self k⟩ from Fin.ext (by dsimp; omega), hleaf_last]
                at hi
              cases hi
        | inr y =>
          rcases y with ⟨_ | j, hj⟩
          · have hdeg : G.degree (Sum.inr ⟨none, hj⟩) = 3 := by
              rw [glueTrees_degree_inr hl₁_term]; exact degree_clawGraph_none 3
            constructor
            · intro hmem
              have hle : G.degree (Sum.inr ⟨none, hj⟩) = 1 :=
                mem_leaves_iff.mp hmem
              omega
            · rintro ⟨i, hi⟩
              change leafFun i = Sum.inr ⟨none, hj⟩ at hi
              by_cases hik : i.val < k
              · by_cases hi0 : i.val = 0
                · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, hleaf_zero] at hi
                  cases congrArg Subtype.val (Sum.inr.inj hi)
                · rw [show i = ⟨i.val, by omega⟩ from rfl, hleaf_mid hik hi0] at hi
                  cases hi
              · have hi_lt := i.isLt
                rw [show i = ⟨k, Nat.lt_succ_self k⟩ from Fin.ext (by dsimp; omega), hleaf_last]
                  at hi
                cases congrArg Subtype.val (Sum.inr.inj hi)
          · rw [mem_leaves_glueTrees_inr_iff hl₁_term ⟨some j, hj⟩, mem_leaves_iff_isTerminalVertex]
            fin_cases j
            · exact (hj rfl).elim
            · constructor
              · intro _; exact ⟨⟨0, by omega⟩, hleaf_zero⟩
              · intro _; exact isTerminalVertex_clawGraph_some 3 1
            · constructor
              · intro _; exact ⟨⟨k, Nat.lt_succ_self k⟩, hleaf_last⟩
              · intro _; exact isTerminalVertex_clawGraph_some 3 2
      have hdeg3 : ∀ w, ¬G.IsTerminalVertex w → (G.neighborSet w).ncard = 3 := fun w hw ↦ by
        have hnc : (G.neighborSet w).ncard = G.degree w := calc
          (G.neighborSet w).ncard = ((G.neighborFinset w : Set W)).ncard := by
            rw [G.coe_neighborFinset w]
          _ = (G.neighborFinset w).card := Set.ncard_coe_finset _
          _ = G.degree w := G.card_neighborFinset_eq_degree w
        rw [hnc]
        cases w with
        | inl x =>
          rw [glueTrees_degree_inl hl₂_term]
          have hnt : ¬T.IsTerminalVertex x.val := fun ht ↦ hw (by
            rw [← mem_leaves_iff_isTerminalVertex, mem_leaves_glueTrees_inl_iff hl₂_term,
              mem_leaves_iff_isTerminalVertex]
            exact ht)
          have h3 := hT.ncard_neighborSet_eq_three_of_not_terminal x.val hnt
          have hncT : (T.neighborSet x.val).ncard = T.degree x.val := calc
            (T.neighborSet x.val).ncard = ((T.neighborFinset x.val : Set V)).ncard := by
              rw [T.coe_neighborFinset x.val]
            _ = (T.neighborFinset x.val).card := Set.ncard_coe_finset _
            _ = T.degree x.val := T.card_neighborFinset_eq_degree x.val
          omega
        | inr y =>
          rw [glueTrees_degree_inr hl₁_term]
          rcases y with ⟨_ | j, hj⟩
          · exact degree_clawGraph_none 3
          · exfalso; apply hw
            rw [← mem_leaves_iff_isTerminalVertex, mem_leaves_glueTrees_inr_iff hl₁_term,
              mem_leaves_iff_isTerminalVertex]
            exact isTerminalVertex_clawGraph_some 3 j
      exact ⟨⟨hT_glued, hrange, fun w hw ↦ by rw [hdeg3 w hw]⟩, hdeg3⟩
    exact ⟨W, inferInstance, G, leaf', hbin_G⟩

/-- Every finite binary phylogenetic `n`-taxon tree exists (`3 ≤ n`), giving a canonical witness in
`Fin (2 * n - 2)` and establishing the Semple–Steel lower bound on `extremalDefiningCharacters`. -/
theorem semple_steel_lower_bound_extremalDefiningCharacters {r n : ℕ} (hr : 2 ≤ r) (hn : 3 ≤ n) :
    (n - 3 + (r - 1) - 1) / (r - 1) ≤ extremalDefiningCharacters r n := by
  classical
  obtain ⟨V, _, T, leaf, hT⟩ := exists_binaryPhylogeneticXTree_succ hn
  have h1 := semple_steel_lower_bound_minDefiningCharacters hT hr (by simpa using hn)
  rw [Fintype.card_fin] at h1
  exact h1.trans (extremalDefiningCharacters_ge_of_isBinary hT hr (Fintype.card_fin n) hn)

/-- The Semple–Steel threshold `n_r`: the least `N ≥ 3` such that for all `n ≥ N`,
`extremalDefiningCharacters r n = (n - 3 + (r - 1) - 1) / (r - 1)`. -/
@[expose] noncomputable def sempleSteelThreshold (r : ℕ) : ℕ :=
  sInf {N : ℕ | 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    extremalDefiningCharacters r n = (n - 3 + (r - 1) - 1) / (r - 1)}

theorem sempleSteelThreshold_def (r : ℕ) :
    sempleSteelThreshold r =
      sInf {N : ℕ | 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
        extremalDefiningCharacters r n = (n - 3 + (r - 1) - 1) / (r - 1)} :=
  rfl

/-- Concrete tightness witness: `minDefiningCharacters quartetTree quartetLeaf 2 = 1`. -/
@[simp]
theorem minDefiningCharacters_quartetTree_two :
    minDefiningCharacters quartetTree quartetLeaf 2 = 1 := by
  refine le_antisymm ?_ ?_
  · refine Nat.sInf_le ⟨{quartetWitnessCharacter}, ⟨definesByCharacters_quartetTree, fun χ hχ ↦ ?_⟩,
      Finset.card_singleton _⟩
    rw [Finset.mem_singleton.mp hχ, parts_quartetWitnessCharacter]
    decide
  · have h := semple_steel_lower_bound_minDefiningCharacters
      isBinaryPhylogeneticXTree_quartetTree (r := 2) (le_refl 2) (by decide)
    simpa using h

end Thresholds

/-! ### 4. Canonical Open Conjectures and Problems -/

section OpenProblems

/-- **Linear Character Threshold Conjecture**: for every `r ≥ 4`, the Semple–Steel threshold
equals `3 * r + 1`, and for every `n ≥ 3 * r + 1` every finite binary phylogenetic `X`-tree on `n`
leaves is defined by `(n - 3 + (r - 1) - 1) / (r - 1)` convex `r`-state characters. -/
def LinearCharacterThresholdConjecture : Prop :=
  ∀ r : ℕ, 4 ≤ r →
    sempleSteelThreshold r = 3 * r + 1 ∧
      ∀ {V X : Type} [Finite V] [Fintype X] [DecidableEq X]
        {T : SimpleGraph V} {leaf : X ↪ V},
        T.IsBinaryPhylogeneticXTree leaf → 3 * r + 1 ≤ Fintype.card X →
          ∃ C : Finset (Finpartition (Finset.univ : Finset X)),
            T.DefinesByRStateCharacters leaf r C ∧
              C.card = (Fintype.card X - 3 + (r - 1) - 1) / (r - 1)

theorem linearCharacterThresholdConjecture_def :
    LinearCharacterThresholdConjecture ↔
      ∀ r : ℕ, 4 ≤ r →
        sempleSteelThreshold r = 3 * r + 1 ∧
          ∀ {V X : Type} [Finite V] [Fintype X] [DecidableEq X]
            {T : SimpleGraph V} {leaf : X ↪ V},
            T.IsBinaryPhylogeneticXTree leaf → 3 * r + 1 ≤ Fintype.card X →
              ∃ C : Finset (Finpartition (Finset.univ : Finset X)),
                T.DefinesByRStateCharacters leaf r C ∧
                  C.card = (Fintype.card X - 3 + (r - 1) - 1) / (r - 1) :=
  Iff.rfl

/-- **Bounded Conflict Degree Question**: does there exist an absolute constant `Δ` such that every
finite binary phylogenetic `X`-tree with `|X| ≥ 4` admits a linked edge-quartet certificate whose
conflict graph has maximum degree at most `Δ`? -/
def BoundedConflictDegreeQuestion : Prop :=
  ∃ Δ : ℕ, ∀ {V X : Type} [Finite V] [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V},
    (hT : T.IsBinaryPhylogeneticXTree leaf) → 4 ≤ Fintype.card X →
      ∃ q : T.internalEdgeSet → Quartet X,
        T.IsLinkedQuartetCertificate leaf q ∧
          ∀ e : T.internalEdgeSet,
            {f : T.internalEdgeSet | f ≠ e ∧
              ((∃ a b c d : X, (q e).toSym2 = s(s(a, b), s(c, d)) ∧
                  (f.val ∈ (hT.isTree.pathSubgraph (leaf a) (leaf b)).edgeSet ∨
                    f.val ∈ (hT.isTree.pathSubgraph (leaf c) (leaf d)).edgeSet)) ∨
               (∃ a b c d : X, (q f).toSym2 = s(s(a, b), s(c, d)) ∧
                  (e.val ∈ (hT.isTree.pathSubgraph (leaf a) (leaf b)).edgeSet ∨
                    e.val ∈ (hT.isTree.pathSubgraph (leaf c) (leaf d)).edgeSet)))}.ncard ≤ Δ

theorem boundedConflictDegreeQuestion_def :
    BoundedConflictDegreeQuestion ↔
      ∃ Δ : ℕ, ∀ {V X : Type} [Finite V] [Fintype X] [DecidableEq X]
        {T : SimpleGraph V} {leaf : X ↪ V},
        (hT : T.IsBinaryPhylogeneticXTree leaf) → 4 ≤ Fintype.card X →
          ∃ q : T.internalEdgeSet → Quartet X,
            T.IsLinkedQuartetCertificate leaf q ∧
              ∀ e : T.internalEdgeSet,
                {f : T.internalEdgeSet | f ≠ e ∧
                  ((∃ a b c d : X, (q e).toSym2 = s(s(a, b), s(c, d)) ∧
                      (f.val ∈ (hT.isTree.pathSubgraph (leaf a) (leaf b)).edgeSet ∨
                        f.val ∈ (hT.isTree.pathSubgraph (leaf c) (leaf d)).edgeSet)) ∨
                   (∃ a b c d : X, (q f).toSym2 = s(s(a, b), s(c, d)) ∧
                      (e.val ∈ (hT.isTree.pathSubgraph (leaf a) (leaf b)).edgeSet ∨
                        e.val ∈ (hT.isTree.pathSubgraph (leaf c) (leaf d)).edgeSet)))}.ncard ≤ Δ :=
  Iff.rfl

/-- **Semidyadic Block Partition Question**: does there exist an absolute constant `C` such that
whenever `r ≥ 2` and a finite binary phylogenetic `X`-tree `(T, leaf)` has
`m = |E⁰(T)| ≥ C * (r - 1) + 1`, its internal edge set can be partitioned into
`k = ⌈m / (r - 1)⌉` blocks of size at most `r - 1` whose induced edge-cut characters display a
set of quartets whose semidyadic closure equals `{q | T.DisplaysQuartet leaf q}`? -/
def SemidyadicBlockPartitionQuestion : Prop :=
  ∃ C : ℕ, ∀ {r : ℕ}, 2 ≤ r →
    ∀ {V X : Type} [Finite V] [Fintype X] [DecidableEq X]
      {T : SimpleGraph V} {leaf : X ↪ V},
      T.IsBinaryPhylogeneticXTree leaf → 3 ≤ Fintype.card X →
        let m := Fintype.card X - 3
        C * (r - 1) + 1 ≤ m →
          let k := (m + (r - 1) - 1) / (r - 1)
          ∃ B : Fin k → Set (Sym2 V),
            (∀ i, B i ⊆ T.internalEdgeSet) ∧
            (Set.univ : Set (Fin k)).PairwiseDisjoint B ∧
            (⋃ i : Fin k, B i) = T.internalEdgeSet ∧
            (∀ i, (B i).ncard ≤ r - 1) ∧
            {q : Quartet X | SemidyadicClosure
              {q : Quartet X | ∃ i : Fin k, ∃ a b c d : X,
                q.toSym2 = s(s(a, b), s(c, d)) ∧
                  (edgeCutCharacter T leaf (B i)).part a =
                    (edgeCutCharacter T leaf (B i)).part b ∧
                  (edgeCutCharacter T leaf (B i)).part c =
                    (edgeCutCharacter T leaf (B i)).part d ∧
                  (edgeCutCharacter T leaf (B i)).part a ≠
                    (edgeCutCharacter T leaf (B i)).part c} q} =
              {q : Quartet X | T.DisplaysQuartet leaf q}

theorem semidyadicBlockPartitionQuestion_def :
    SemidyadicBlockPartitionQuestion ↔
      ∃ C : ℕ, ∀ {r : ℕ}, 2 ≤ r →
        ∀ {V X : Type} [Finite V] [Fintype X] [DecidableEq X]
          {T : SimpleGraph V} {leaf : X ↪ V},
          T.IsBinaryPhylogeneticXTree leaf → 3 ≤ Fintype.card X →
            let m := Fintype.card X - 3
            C * (r - 1) + 1 ≤ m →
              let k := (m + (r - 1) - 1) / (r - 1)
              ∃ B : Fin k → Set (Sym2 V),
                (∀ i, B i ⊆ T.internalEdgeSet) ∧
                (Set.univ : Set (Fin k)).PairwiseDisjoint B ∧
                (⋃ i : Fin k, B i) = T.internalEdgeSet ∧
                (∀ i, (B i).ncard ≤ r - 1) ∧
                {q : Quartet X | SemidyadicClosure
                  {q : Quartet X | ∃ i : Fin k, ∃ a b c d : X,
                    q.toSym2 = s(s(a, b), s(c, d)) ∧
                      (edgeCutCharacter T leaf (B i)).part a =
                        (edgeCutCharacter T leaf (B i)).part b ∧
                      (edgeCutCharacter T leaf (B i)).part c =
                        (edgeCutCharacter T leaf (B i)).part d ∧
                      (edgeCutCharacter T leaf (B i)).part a ≠
                        (edgeCutCharacter T leaf (B i)).part c} q} =
                  {q : Quartet X | T.DisplaysQuartet leaf q} :=
  Iff.rfl

end OpenProblems

end SimpleGraph
