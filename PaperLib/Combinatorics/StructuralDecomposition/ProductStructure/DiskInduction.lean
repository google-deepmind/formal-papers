module

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.GrundyDomination.Basic
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.ProductStructure.DiskSperner
public import PaperLib.Combinatorics.StructuralDecomposition.ProductStructure.PlanarProductBridge

/-!
# Coherent Disk Induction Engine for Planar Product Structure

This module defines the triangulated-disk induction invariant `DiskInv`, the sub-disk gluing
combinator `DiskInv.combine`, tail bag compression `compressTail`, small-arc stepping
(`DiskInv.stepLt`), and the bridge `exists_strongProd_of_diskInv` turning a `DiskInv` on the
initial disk `diskInit` into a strong-product embedding into `(H ⊠ pathGraph n) ⊠ K_c`.

## References

* Sergey Pupyrev, *A Gap in the 42-Queue Layout Algorithm for Planar Graphs*, arXiv:2608.05508
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ProductStructure

open _root_.SimpleGraph Equiv Equiv.Perm

universe u

section DiskInductionCore

variable {V : Type u} [Finite V] {T : SimpleGraph V}

/-- Inductive invariant on a triangulated disk `D` with boundary arc decomposition `AD`: a coherent
`BagTree (Finset V)` of width `≤ tw` whose root bag contains `AD.bags`, whose non-boundary bags
partition `intVerts M D.faces` with BFS layered width `≤ c`, and which covers all edges incident
to `intVerts M D.faces`. -/
structure DiskInv {M : PlanarMap T} (root : V) (tw c : ℕ) {D : Disk M}
    (AD : ArcDecomp D) where
  /-- Underlying coherent bag tree witnessing the inductive invariant on `D`. -/
  tree : BagTree (Finset V)
  root_contains : ∀ B ∈ AD.bags, B ∈ tree.rootBag
  coh : tree.IsCoherent
  width : tree.HasWidthLe tw
  mem_spec : ∀ B, tree.mem B →
    B ∈ AD.bags ∨ (B.Nonempty ∧ ∀ v ∈ B, v ∈ intVerts M D.faces)
  disj : ∀ B₁ B₂, tree.mem B₁ → tree.mem B₂ → B₁ ≠ B₂ →
    _root_.Disjoint B₁ B₂
  cover_int : ∀ v ∈ intVerts M D.faces, ∃ B, tree.mem B ∧ v ∈ B
  cover_edge : ∀ u v : V, T.Adj u v →
    (u ∈ intVerts M D.faces ∨ v ∈ intVerts M D.faces) →
    ∀ B₁ B₂, tree.mem B₁ → tree.mem B₂ → u ∈ B₁ → v ∈ B₂ →
      tree.CoversPair B₁ B₂
  layered : ∀ B, tree.mem B → B ∉ AD.bags →
    ∀ d : ℕ, (B.filter (fun v ↦ T.dist root v = d)).card ≤ c

lemma mem_bdyDarts_of_subdisk {M : PlanarMap T} {D D' : Disk M}
    (hsub : D'.faces ⊆ D.faces) {d : T.Dart} (hd : d ∈ bdyDarts M D.faces)
    (hf : faceOf M d ∈ D'.faces) : d ∈ bdyDarts M D'.faces := by
  rw [mem_bdyDarts_iff] at hd ⊢
  exact ⟨hf, fun hs ↦ hd.2 (hsub hs)⟩

lemma bdy_bags_disjoint {M : PlanarMap T} {D : Disk M} (AD : ArcDecomp D)
    {B₁ B₂ : Finset V} (h1 : B₁ ∈ AD.bags) (h2 : B₂ ∈ AD.bags) (hne : B₁ ≠ B₂) :
    _root_.Disjoint B₁ B₂ := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h1
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h2
  exact AD.bags_disjoint_of_ne hi hj (fun h ↦ hne (by subst h; rfl))

/-- Base case: when `intVerts M D.faces = ∅` and `AD.arcs.length ≤ tw + 1`, a single-node
bag tree carrying `AD.bags.toFinset` satisfies `DiskInv`. -/
noncomputable def DiskInv.ofEmptyIntVerts {M : PlanarMap T} (root : V) {tw c : ℕ} {D : Disk M}
    (AD : ArcDecomp D) (hlen : AD.arcs.length ≤ tw + 1) (hempty : intVerts M D.faces = ∅) :
    DiskInv root tw c AD := by
  classical
  refine
    { tree := BagTree.node AD.bags.toFinset []
      root_contains := fun B hB ↦ by rw [BagTree.rootBag_node]; exact List.mem_toFinset.mpr hB
      coh := (BagTree.isCoherent_node _ _).mpr ⟨by simp, by simp, by simp⟩
      width := (BagTree.hasWidthLe_node _ _ _).mpr
        ⟨(List.toFinset_card_le _).trans (by rw [← AD.len_eq]; exact hlen), by simp⟩
      mem_spec := fun B hB ↦ Or.inl (by
        rw [BagTree.mem_node] at hB
        rcases hB with h1 | ⟨_, h2, _⟩
        · exact List.mem_toFinset.mp h1
        · simp at h2)
      disj := fun B₁ B₂ h1 h2 hne ↦ by
        rw [BagTree.mem_node] at h1 h2
        simp only [List.not_mem_nil, false_and, exists_false, or_false, List.mem_toFinset] at h1 h2
        exact bdy_bags_disjoint AD h1 h2 hne
      cover_int := fun v hv ↦ by rw [hempty] at hv; exact hv.elim
      cover_edge := fun u v _ huv ↦ by
        rw [hempty] at huv
        rcases huv with h | h <;> exact h.elim
      layered := fun B hB hnot ↦ by
        rw [BagTree.mem_node] at hB
        simp only [List.not_mem_nil, false_and, exists_false, or_false, List.mem_toFinset] at hB
        exact (hnot hB).elim }

/-- Transfer `DiskInv` across cyclic rotation of `AD`. -/
def DiskInv.ofRotate {M : PlanarMap T} {root : V} {tw c : ℕ} {D : Disk M}
    {AD : ArcDecomp D} {k : ℕ} (I : DiskInv root tw c (AD.rotate k)) : DiskInv root tw c AD where
  tree := I.tree
  root_contains := fun B hB ↦ I.root_contains B ((AD.rotate_mem_bags_iff k B).mpr hB)
  coh := I.coh
  width := I.width
  mem_spec := fun B hB ↦ by
    rcases I.mem_spec B hB with h | h
    · exact Or.inl ((AD.rotate_mem_bags_iff k B).mp h)
    · exact Or.inr h
  disj := I.disj
  cover_int := I.cover_int
  cover_edge := I.cover_edge
  layered := fun B hB hnot ↦ I.layered B hB (fun h ↦ hnot ((AD.rotate_mem_bags_iff k B).mp h))

/-- A child subdisk equipped with a `DiskInv` ready to be attached beneath a root bag `S`. -/
structure ChildInv {M : PlanarMap T} (root : V) (tw c : ℕ) (D : Disk M)
    (S : Finset (Finset V)) where
  /-- Child subdisk contained in `D`. -/
  disk : Disk M
  /-- Boundary arc decomposition of the child subdisk. -/
  ad : ArcDecomp disk
  /-- Inductive invariant on the child subdisk. -/
  inv : DiskInv root tw c ad
  faces_sub : disk.faces ⊆ D.faces
  bags_sub : ∀ B ∈ ad.bags, B ∈ S
  S_disj_int : ∀ B ∈ S, ∀ v ∈ B, v ∉ intVerts M disk.faces

/-- **Unified `N`-Child Combinator**: attaches any pairwise face-disjoint list of `ChildInv`s under
a root bag `S`, producing a coherent `DiskInv root tw c AD`. -/
def DiskInv.combine {M : PlanarMap T} {root : V} {tw c : ℕ} {D : Disk M}
    (AD : ArcDecomp D) (S : Finset (Finset V)) (cs : List (ChildInv root tw c D S))
    (hAD_sub : ∀ B ∈ AD.bags, B ∈ S)
    (hS_card : S.card ≤ tw + 1)
    (hS_spec : ∀ B ∈ S,
      B ∈ AD.bags ∨ (B.Nonempty ∧ ∀ v ∈ B, v ∈ intVerts M D.faces))
    (hS_disj : ∀ B₁ ∈ S, ∀ B₂ ∈ S, B₁ ≠ B₂ → _root_.Disjoint B₁ B₂)
    (hS_lay : ∀ B ∈ S, B ∉ AD.bags →
      ∀ d : ℕ, (B.filter (fun v ↦ T.dist root v = d)).card ≤ c)
    (hcs_disj : cs.Pairwise (fun c₁ c₂ ↦ _root_.Disjoint c₁.disk.faces c₂.disk.faces))
    (hcover : ∀ v ∈ intVerts M D.faces,
      (∃ B ∈ S, v ∈ B) ∨ ∃ ch ∈ cs, v ∈ intVerts M ch.disk.faces) :
    DiskInv root tw c AD := by
  let ts : List (BagTree (Finset V)) := cs.map (fun ch ↦ ch.inv.tree)
  let τ : BagTree (Finset V) := BagTree.node S ts
  -- Helper: any bag of a child that is not in `S` lies strictly inside `intVerts M ch.disk.faces`.
  have hchild_int : ∀ ch ∈ cs, ∀ B, ch.inv.tree.mem B → B ∉ S →
      B ∉ ch.ad.bags ∧ B.Nonempty ∧ ∀ v ∈ B, v ∈ intVerts M ch.disk.faces := by
    intro ch _ B hBm hBS
    have hnot : B ∉ ch.ad.bags := fun h ↦ hBS (ch.bags_sub B h)
    rcases ch.inv.mem_spec B hBm with h1 | h2
    · exact (hnot h1).elim
    · exact ⟨hnot, h2⟩
  -- Helper: conversely, any bag in `ch.inv.tree` that is in `S` must be in `ch.ad.bags`.
  have hchild_mem_S : ∀ ch ∈ cs, ∀ B ∈ S, ch.inv.tree.mem B → B ∈ ch.ad.bags := by
    intro ch _ B hBS hBm
    by_contra hnot
    rcases ch.inv.mem_spec B hBm with h1 | ⟨⟨v, hv⟩, hsub⟩
    · exact hnot h1
    · exact ch.S_disj_int B hBS v hv (hsub v hv)
  -- Helper: pairwise disjointness of `cs[i].disk.faces` and `cs[j].disk.faces` for `i ≠ j`.
  have hcs_disj_idx : ∀ (i j : ℕ) (hi : i < cs.length) (hj : j < cs.length), i ≠ j →
      _root_.Disjoint cs[i].disk.faces cs[j].disk.faces := by
    intro i j hi hj hne
    have hpw := List.pairwise_iff_getElem.mp hcs_disj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hpw i j hi hj hlt
    · exact (hpw j i hj hi hgt).symm
  -- Disjointness of all bags appearing in `τ`.
  have hdisj : ∀ B₁ B₂, τ.mem B₁ → τ.mem B₂ → B₁ ≠ B₂ →
      _root_.Disjoint B₁ B₂ := by
    intro B₁ B₂ h1 h2 hne
    rw [BagTree.mem_node] at h1 h2
    by_cases h1S : B₁ ∈ S <;> by_cases h2S : B₂ ∈ S
    · exact hS_disj B₁ h1S B₂ h2S hne
    · rcases h2 with h2' | ⟨t₂, ht₂, h2m⟩
      · exact (h2S h2').elim
      · obtain ⟨ch₂, hch₂, rfl⟩ := List.mem_map.mp ht₂
        obtain ⟨_, _, h2int⟩ := hchild_int ch₂ hch₂ B₂ h2m h2S
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        exact ch₂.S_disj_int B₁ h1S v hv1 (h2int v hv2)
    · rcases h1 with h1' | ⟨t₁, ht₁, h1m⟩
      · exact (h1S h1').elim
      · obtain ⟨ch₁, hch₁, rfl⟩ := List.mem_map.mp ht₁
        obtain ⟨_, _, h1int⟩ := hchild_int ch₁ hch₁ B₁ h1m h1S
        rw [Finset.disjoint_right]
        intro v hv2 hv1
        exact ch₁.S_disj_int B₂ h2S v hv2 (h1int v hv1)
    · rcases h1 with h1' | ⟨t₁, ht₁, h1m⟩
      · exact (h1S h1').elim
      · rcases h2 with h2' | ⟨t₂, ht₂, h2m⟩
        · exact (h2S h2').elim
        · obtain ⟨ch₁, hch₁, rfl⟩ := List.mem_map.mp ht₁
          obtain ⟨ch₂, hch₂, rfl⟩ := List.mem_map.mp ht₂
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hch₁
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hch₂
          by_cases hij : i = j
          · subst hij; exact cs[i].inv.disj B₁ B₂ h1m h2m hne
          · obtain ⟨_, _, h1int⟩ := hchild_int cs[i] (List.getElem_mem hi) B₁ h1m h1S
            obtain ⟨_, _, h2int⟩ := hchild_int cs[j] (List.getElem_mem hj) B₂ h2m h2S
            have hdi := intVerts_disjoint_of_faces_disjoint (hcs_disj_idx i j hi hj hij)
            rw [Finset.disjoint_left]
            intro v hv1 hv2
            exact Set.disjoint_left.mp hdi (h1int v hv1) (h2int v hv2)
  refine
    { tree := τ
      root_contains := fun B hB ↦ by rw [BagTree.rootBag_node]; exact hAD_sub B hB
      coh := (BagTree.isCoherent_node S ts).mpr ⟨?_, ?_, ?_⟩
      width := (BagTree.hasWidthLe_node tw S ts).mpr ⟨hS_card, by
        intro t ht
        obtain ⟨ch, _, rfl⟩ := List.mem_map.mp ht
        exact ch.inv.width⟩
      mem_spec := fun B hB ↦ by
        rw [BagTree.mem_node] at hB
        rcases hB with hBS | ⟨t, ht, hBm⟩
        · exact hS_spec B hBS
        · obtain ⟨ch, _, rfl⟩ := List.mem_map.mp ht
          rcases ch.inv.mem_spec B hBm with h1 | ⟨hne, hsub⟩
          · exact hS_spec B (ch.bags_sub B h1)
          · exact Or.inr ⟨hne, fun v hv ↦ intVerts_mono ch.faces_sub (hsub v hv)⟩
      disj := hdisj
      cover_int := fun v hv ↦ by
        rcases hcover v hv with ⟨B, hBS, hvB⟩ | ⟨ch, hch, hvch⟩
        · exact ⟨B, (BagTree.mem_node _ _ _).mpr (Or.inl hBS), hvB⟩
        · obtain ⟨B, hBm, hvB⟩ := ch.inv.cover_int v hvch
          exact ⟨B, (BagTree.mem_node _ _ _).mpr
            (Or.inr ⟨ch.inv.tree, List.mem_map.mpr ⟨ch, hch, rfl⟩, hBm⟩), hvB⟩
      cover_edge := fun u v huv _ B₁ B₂ h1 h2 hu1 hv2 ↦ by
        by_cases h1S : B₁ ∈ S <;> by_cases h2S : B₂ ∈ S
        · exact (BagTree.coversPair_node _ _ _ _).mpr (Or.inl ⟨h1S, h2S⟩)
        · -- `B₂ ∉ S`, so `B₂` belongs to some child `ch` and `v ∈ intVerts ch`.
          rcases (BagTree.mem_node _ _ _).mp h2 with h2' | ⟨t, ht, h2m⟩
          · exact (h2S h2').elim
          · obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp ht
            obtain ⟨_, _, h2int⟩ := hchild_int ch hch B₂ h2m h2S
            have hv_int : v ∈ intVerts M ch.disk.faces := h2int v hv2
            have hu_V : u ∈ vertsOf M ch.disk.faces :=
              mem_vertsOf_of_adj_intVerts hv_int huv.symm
            have h1m : ch.inv.tree.mem B₁ := by
              by_cases hu_int : u ∈ intVerts M ch.disk.faces
              · exact (ch.S_disj_int B₁ h1S u hu1 hu_int).elim
              · have hu_bdy : u ∈ bdyVerts M ch.disk.faces := by
                  by_contra hnb
                  exact hu_int ((mem_intVerts_iff M ch.disk.faces u).mpr ⟨hu_V, hnb⟩)
                obtain ⟨i, hi, hui⟩ := ch.ad.exists_bag_of_mem_bdyVerts hu_bdy
                set B₁' := ch.ad.bags[i]'(ch.ad.len_eq ▸ hi)
                have hB₁'_mem : B₁' ∈ ch.ad.bags := List.getElem_mem _
                have hB₁'_tm : ch.inv.tree.mem B₁' :=
                  BagTree.mem_of_mem_rootBag (ch.inv.root_contains B₁' hB₁'_mem)
                have hB₁'_τ : τ.mem B₁' :=
                  (BagTree.mem_node _ _ _).mpr (Or.inl (ch.bags_sub B₁' hB₁'_mem))
                have heq : B₁ = B₁' := by
                  by_contra hne
                  exact Finset.disjoint_left.mp (hdisj B₁ B₁' h1 hB₁'_τ hne) hu1 hui
                exact heq ▸ hB₁'_tm
            exact (BagTree.coversPair_node _ _ _ _).mpr
              (Or.inr ⟨ch.inv.tree, List.mem_map.mpr ⟨ch, hch, rfl⟩,
                ch.inv.cover_edge u v huv (Or.inr hv_int) B₁ B₂ h1m h2m hu1 hv2⟩)
        · -- `B₁ ∉ S`, symmetric to the previous branch.
          rcases (BagTree.mem_node _ _ _).mp h1 with h1' | ⟨t, ht, h1m⟩
          · exact (h1S h1').elim
          · obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp ht
            obtain ⟨_, _, h1int⟩ := hchild_int ch hch B₁ h1m h1S
            have hu_int : u ∈ intVerts M ch.disk.faces := h1int u hu1
            have hv_V : v ∈ vertsOf M ch.disk.faces := mem_vertsOf_of_adj_intVerts hu_int huv
            have h2m : ch.inv.tree.mem B₂ := by
              by_cases hv_int : v ∈ intVerts M ch.disk.faces
              · exact (ch.S_disj_int B₂ h2S v hv2 hv_int).elim
              · have hv_bdy : v ∈ bdyVerts M ch.disk.faces := by
                  by_contra hnb
                  exact hv_int ((mem_intVerts_iff M ch.disk.faces v).mpr ⟨hv_V, hnb⟩)
                obtain ⟨i, hi, hvi⟩ := ch.ad.exists_bag_of_mem_bdyVerts hv_bdy
                set B₂' := ch.ad.bags[i]'(ch.ad.len_eq ▸ hi)
                have hB₂'_mem : B₂' ∈ ch.ad.bags := List.getElem_mem _
                have hB₂'_tm : ch.inv.tree.mem B₂' :=
                  BagTree.mem_of_mem_rootBag (ch.inv.root_contains B₂' hB₂'_mem)
                have hB₂'_τ : τ.mem B₂' :=
                  (BagTree.mem_node _ _ _).mpr (Or.inl (ch.bags_sub B₂' hB₂'_mem))
                have heq : B₂ = B₂' := by
                  by_contra hne
                  exact Finset.disjoint_left.mp (hdisj B₂ B₂' h2 hB₂'_τ hne) hv2 hvi
                exact heq ▸ hB₂'_tm
            exact (BagTree.coversPair_node _ _ _ _).mpr
              (Or.inr ⟨ch.inv.tree, List.mem_map.mpr ⟨ch, hch, rfl⟩,
                ch.inv.cover_edge u v huv (Or.inl hu_int) B₁ B₂ h1m h2m hu1 hv2⟩)
        · -- Neither `B₁` nor `B₂` is in `S`: they must lie in the SAME child `ch`.
          rcases (BagTree.mem_node _ _ _).mp h1 with h1' | ⟨t₁, ht₁, h1m⟩
          · exact (h1S h1').elim
          · obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp ht₁
            obtain ⟨_, _, h1int⟩ := hchild_int ch hch B₁ h1m h1S
            have hu_int : u ∈ intVerts M ch.disk.faces := h1int u hu1
            have hv_V : v ∈ vertsOf M ch.disk.faces := mem_vertsOf_of_adj_intVerts hu_int huv
            have h2m : ch.inv.tree.mem B₂ := by
              by_cases hv_int : v ∈ intVerts M ch.disk.faces
              · obtain ⟨B₂', hB₂'m, hvB₂'⟩ := ch.inv.cover_int v hv_int
                have hB₂'_τ : τ.mem B₂' := (BagTree.mem_node _ _ _).mpr
                  (Or.inr ⟨ch.inv.tree, List.mem_map.mpr ⟨ch, hch, rfl⟩, hB₂'m⟩)
                have heq : B₂ = B₂' := by
                  by_contra hne
                  exact Finset.disjoint_left.mp (hdisj B₂ B₂' h2 hB₂'_τ hne) hv2 hvB₂'
                exact heq ▸ hB₂'m
              · have hv_bdy : v ∈ bdyVerts M ch.disk.faces := by
                  by_contra hnb
                  exact hv_int ((mem_intVerts_iff M ch.disk.faces v).mpr ⟨hv_V, hnb⟩)
                obtain ⟨i, hi, hvi⟩ := ch.ad.exists_bag_of_mem_bdyVerts hv_bdy
                set B₂' := ch.ad.bags[i]'(ch.ad.len_eq ▸ hi)
                have hB₂'_mem : B₂' ∈ ch.ad.bags := List.getElem_mem _
                have hB₂'_τ : τ.mem B₂' :=
                  (BagTree.mem_node _ _ _).mpr (Or.inl (ch.bags_sub B₂' hB₂'_mem))
                have heq : B₂ = B₂' := by
                  by_contra hne
                  exact Finset.disjoint_left.mp (hdisj B₂ B₂' h2 hB₂'_τ hne) hv2 hvi
                exact (h2S (heq ▸ ch.bags_sub B₂' hB₂'_mem)).elim
            exact (BagTree.coversPair_node _ _ _ _).mpr
              (Or.inr ⟨ch.inv.tree, List.mem_map.mpr ⟨ch, hch, rfl⟩,
                ch.inv.cover_edge u v huv (Or.inl hu_int) B₁ B₂ h1m h2m hu1 hv2⟩)
      layered := fun B hB hnot ↦ by
        rw [BagTree.mem_node] at hB
        rcases hB with hBS | ⟨t, ht, hBm⟩
        · exact hS_lay B hBS hnot
        · obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp ht
          by_cases hBS : B ∈ S
          · exact hS_lay B hBS hnot
          · exact ch.inv.layered B hBm (hchild_int ch hch B hBm hBS).1 }
  · intro t ht
    obtain ⟨ch, _, rfl⟩ := List.mem_map.mp ht
    exact ch.inv.coh
  · intro t ht x hxm hxS
    obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp ht
    exact ch.inv.root_contains x (hchild_mem_S ch hch x hxS hxm)
  · intro i j hi hj hij x hx1 hx2
    by_contra hxS
    have hi' : i < cs.length := by simpa [ts] using hi
    have hj' : j < cs.length := by simpa [ts] using hj
    have hx1' : cs[i].inv.tree.mem x := by simpa [ts] using hx1
    have hx2' : cs[j].inv.tree.mem x := by simpa [ts] using hx2
    obtain ⟨_, ⟨v, hv⟩, h1int⟩ := hchild_int cs[i] (List.getElem_mem hi') x hx1' hxS
    obtain ⟨_, _, h2int⟩ := hchild_int cs[j] (List.getElem_mem hj') x hx2' hxS
    have hdi := intVerts_disjoint_of_faces_disjoint (hcs_disj_idx i j hi' hj' (by omega))
    exact Set.disjoint_left.mp hdi (h1int v hv) (h2int v hv)

/-- Compresses a trailing list `tail` of length `≤ 2` of bags (each a subset of `Y`) in an
`ArcDecomp` into a single bag `[Y]` (or `[]` if `tail = []`). -/
def compressTail {M : PlanarMap T} {D : Disk M} (AD : ArcDecomp D)
    (pref tail : List (Finset V)) (hbags : AD.bags = pref ++ tail)
    (htail_le : tail.length ≤ 2) (Y : Finset V)
    (htail_sub : ∀ Z ∈ tail, Z ⊆ Y)
    (hpref_disj : ∀ B ∈ pref, _root_.Disjoint B Y)
    (hY_disj_int : ∀ v ∈ Y, v ∉ intVerts M D.faces) :
    { AD' : ArcDecomp D // AD'.bags = pref ++ (if tail = [] then [] else [Y]) } := by
  cases htail : tail with
  | nil =>
    refine ⟨AD, ?_⟩
    simpa [htail] using hbags
  | cons Z₁ rest =>
    cases hrest : rest with
    | nil =>
      have hlen : AD.bags.length = pref.length + 1 := by simp [hbags, htail, hrest]
      have hsub : AD.bags[AD.bags.length - 1]'(by omega) ⊆ Y := by
        have hget : AD.bags[AD.bags.length - 1]'(by omega) = Z₁ := by
          simp only [hbags, htail, hrest, List.length_append, List.length_singleton,
            Nat.add_sub_cancel]
          rw [List.getElem_append_right (le_refl _)]
          simp
        rw [hget]
        exact htail_sub Z₁ (by simp [htail])
      have hprev : ∀ (i : ℕ) (hi : i < AD.bags.length - 1),
          _root_.Disjoint (AD.bags[i]'(by omega)) Y := by
        intro i hi
        have hi' : i < pref.length := by omega
        have hget : AD.bags[i]'(by omega) = pref[i]'hi' := by
          simp only [hbags]; rw [List.getElem_append_left hi']
        rw [hget]
        exact hpref_disj _ (List.getElem_mem hi')
      refine ⟨AD.enlargeLastBag Y hsub hprev hY_disj_int, ?_⟩
      rw [AD.enlargeLastBag_bags]
      have htake : AD.bags.take (AD.bags.length - 1) = pref := by
        rw [hbags, htail, hrest]
        simp
      simp [htake]
    | cons Z₂ rest₂ =>
      have hrest2_nil : rest₂ = [] := by
        rw [htail, hrest] at htail_le
        simp only [List.length_cons] at htail_le
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hrest2_nil
      have hlen : AD.bags.length = pref.length + 2 := by simp [hbags, htail, hrest]
      have hge : 2 ≤ AD.arcs.length := by rw [AD.len_eq]; omega
      have hsub₁ : AD.bags[AD.bags.length - 2]'(by omega) ⊆ Y := by
        have hget : AD.bags[AD.bags.length - 2]'(by omega) = Z₁ := by
          simp only [hbags, htail, hrest, List.length_append, List.length_cons, List.length_nil]
          rw [List.getElem_append_right (by omega)]
          simp
        rw [hget]
        exact htail_sub Z₁ (by simp [htail])
      have hsub₂ : AD.bags[AD.bags.length - 1]'(by omega) ⊆ Y := by
        have hget : AD.bags[AD.bags.length - 1]'(by omega) = Z₂ := by
          simp only [hbags, htail, hrest, List.length_append, List.length_cons, List.length_nil]
          rw [List.getElem_append_right (by omega)]
          simp
        rw [hget]
        exact htail_sub Z₂ (by simp [htail, hrest])
      have hprev : ∀ (i : ℕ) (hi : i < AD.bags.length - 2),
          _root_.Disjoint (AD.bags[i]'(by omega)) Y := by
        intro i hi
        have hi' : i < pref.length := by omega
        have hget : AD.bags[i]'(by omega) = pref[i]'hi' := by
          simp only [hbags]; rw [List.getElem_append_left hi']
        rw [hget]
        exact hpref_disj _ (List.getElem_mem hi')
      refine ⟨AD.mergeLastTwo hge Y hsub₁ hsub₂ hprev hY_disj_int, ?_⟩
      rw [AD.mergeLastTwo_bags]
      have htake : AD.bags.take (AD.bags.length - 2) = pref := by
        rw [hbags, htail, hrest]
        simp
      simp [htake]

omit [Finite V] in
/-- Union of `k` sets each of layered width `≤ 1` has layered width `≤ k` (two-set version). -/
lemma layered_union_two [DecidableEq V] (root : V) (A B : Finset V) {a b : ℕ}
    (ha : ∀ d : ℕ, (A.filter (fun v ↦ T.dist root v = d)).card ≤ a)
    (hb : ∀ d : ℕ, (B.filter (fun v ↦ T.dist root v = d)).card ≤ b) (d : ℕ) :
    ((A ∪ B).filter (fun v ↦ T.dist root v = d)).card ≤ a + b := by
  classical
  rw [Finset.filter_union]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (ha d) (hb d))

/-- Every vertex of a `2`-connected plane triangulation lies in
`vertsOf M (Disk.init h2 htri d₀).faces`. -/
lemma mem_vertsOf_diskInit {M : PlanarMap T} (h2 : T.IsVertexConnected 2)
    (htri : ∀ d : T.Dart, (M.facePerm ^ 3) d = d) (d₀ : T.Dart) (v : V) :
    v ∈ vertsOf M (Disk.init h2 htri d₀).faces := by
  classical
  let _ := Fintype.ofFinite V
  have hdeg : 2 ≤ T.degree v := h2.two_le_degree_of_two v
  have hcard : 2 ≤ (T.neighborFinset v).card := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg
  obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (T.neighborFinset v).card)
  let e₁ : T.Dart := ⟨(v, w₁), (mem_neighborFinset T v w₁).mp hw₁⟩
  let e₂ : T.Dart := ⟨(v, w₂), (mem_neighborFinset T v w₂).mp hw₂⟩
  have hene : e₁ ≠ e₂ := fun h ↦ hne (congrArg (fun d : T.Dart ↦ d.snd) h)
  have hnot_both : faceOf M e₁ ≠ faceOf M d₀ ∨ faceOf M e₂ ≠ faceOf M d₀ := by
    by_contra hboth
    push Not at hboth
    have hsf : M.SameFace e₁ e₂ :=
      ((faceOf_eq_iff M).mp hboth.1).trans ((faceOf_eq_iff M).mp hboth.2).symm
    have he2_mem : e₂ ∈ faceDarts M (faceOf M e₁) :=
      (mem_faceDarts_iff M (faceOf M e₁) e₂).mpr ((faceOf_eq_iff M).mpr hsf.symm)
    rw [faceDarts_eq_triple htri e₁] at he2_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at he2_mem
    rcases he2_mem with h | h | h
    · exact hene h.symm
    · have hfst : e₂.fst = (M.facePerm e₁).fst := congrArg (fun d : T.Dart ↦ d.fst) h
      rw [M.facePerm_fst] at hfst
      exact T.ne_of_adj e₁.adj hfst
    · have hsnd : ((M.facePerm ^ 2) e₁).snd = e₁.fst := by
        have hper : M.facePerm ((M.facePerm ^ 2) e₁) = e₁ := by
          change (M.facePerm * M.facePerm ^ 2) e₁ = e₁; rw [← pow_succ', htri]
        rw [← M.facePerm_fst, hper]
      have hfst : e₂.fst = ((M.facePerm ^ 2) e₁).fst := congrArg (fun d : T.Dart ↦ d.fst) h
      have hadj := ((M.facePerm ^ 2) e₁).adj
      rw [hsnd, ← hfst] at hadj
      exact T.ne_of_adj hadj rfl
  rcases hnot_both with h1 | h2'
  · exact (mem_vertsOf_iff M _ v).mpr
      ⟨e₁, (Disk.mem_init_faces_iff h2 htri d₀ _).mpr h1, rfl⟩
  · exact (mem_vertsOf_iff M _ v).mpr
      ⟨e₂, (Disk.mem_init_faces_iff h2 htri d₀ _).mpr h2', rfl⟩

/-- **Disk-Invariant to Product-Structure Extraction**: from
`DiskInv root tw c (ArcDecomp.init ...)` on a triangulation `T ≥ G`, extract a finite graph `H`
of treewidth `≤ tw` and path length `n ≥ 1` giving both
`G ⊑ (H ⊠ pathGraph n) ⊠ completeGraph (Fin c)` and (when `c = 1`)
`G ⊑ H ⊠ pathGraph n`. -/
theorem exists_strongProd_of_diskInv {G T : SimpleGraph V} {M : PlanarMap T}
    (hle : G ≤ T) (h2 : T.IsVertexConnected 2) (htri : ∀ d : T.Dart, (M.facePerm ^ 3) d = d)
    (d₀ : T.Dart) (root : V) {tw c : ℕ} (hc : 1 ≤ c)
    (I : DiskInv root tw c (ArcDecomp.init h2 htri d₀)) :
    ∃ (W : Type u) (_ : Finite W) (H : SimpleGraph W) (n : ℕ),
      1 ≤ n ∧ H.treewidth ≤ tw ∧
      (c = 1 → (G ⊑ H ⊠ pathGraph n)) ∧
      (G ⊑ (H ⊠ pathGraph n) ⊠ completeGraph (Fin c)) := by
  set D := Disk.init h2 htri d₀
  set AD := ArcDecomp.init h2 htri d₀
  have hcoverV : ∀ v : V, ∃ B, I.tree.mem B ∧ v ∈ B := by
    intro v
    by_cases hv : v ∈ intVerts M D.faces
    · exact I.cover_int v hv
    · have hvb : v ∈ bdyVerts M D.faces := by
        by_contra hnb
        exact hv ((mem_intVerts_iff M D.faces v).mpr ⟨mem_vertsOf_diskInit h2 htri d₀ v, hnb⟩)
      obtain ⟨i, hi, hvi⟩ := AD.exists_bag_of_mem_bdyVerts hvb
      exact ⟨AD.bags[i]'(AD.len_eq ▸ hi),
        BagTree.mem_of_mem_rootBag (I.root_contains _ (List.getElem_mem _)), hvi⟩
  have hcoverE : ∀ u v : V, T.Adj u v →
      ∀ B₁ B₂, I.tree.mem B₁ → I.tree.mem B₂ → u ∈ B₁ → v ∈ B₂ →
        I.tree.CoversPair B₁ B₂ := by
    intro u v huv B₁ B₂ h1 h2m hu1 hv2
    by_cases hint : u ∈ intVerts M D.faces ∨ v ∈ intVerts M D.faces
    · exact I.cover_edge u v huv hint B₁ B₂ h1 h2m hu1 hv2
    · push Not at hint
      have hub : u ∈ bdyVerts M D.faces := by
        by_contra hnb
        exact hint.1 ((mem_intVerts_iff M D.faces u).mpr
          ⟨mem_vertsOf_diskInit h2 htri d₀ u, hnb⟩)
      have hvb : v ∈ bdyVerts M D.faces := by
        by_contra hnb
        exact hint.2 ((mem_intVerts_iff M D.faces v).mpr
          ⟨mem_vertsOf_diskInit h2 htri d₀ v, hnb⟩)
      obtain ⟨i, hi, hui⟩ := AD.exists_bag_of_mem_bdyVerts hub
      obtain ⟨j, hj, hvj⟩ := AD.exists_bag_of_mem_bdyVerts hvb
      have hB1 : B₁ = AD.bags[i]'(AD.len_eq ▸ hi) := by
        by_contra hne
        exact Finset.disjoint_left.mp
          (I.disj _ _ h1
            (BagTree.mem_of_mem_rootBag (I.root_contains _ (List.getElem_mem _))) hne)
          hu1 hui
      have hB2 : B₂ = AD.bags[j]'(AD.len_eq ▸ hj) := by
        by_contra hne
        exact Finset.disjoint_left.mp
          (I.disj _ _ h2m
            (BagTree.mem_of_mem_rootBag (I.root_contains _ (List.getElem_mem _))) hne)
          hv2 hvj
      have hr1 : B₁ ∈ I.tree.rootBag := hB1 ▸ I.root_contains _ (List.getElem_mem _)
      have hr2 : B₂ ∈ I.tree.rootBag := hB2 ▸ I.root_contains _ (List.getElem_mem _)
      cases hτ : I.tree with
      | node S cs =>
        rw [hτ, BagTree.rootBag_node] at hr1 hr2
        exact (BagTree.coversPair_node _ _ _ _).mpr (Or.inl ⟨hr1, hr2⟩)
  have hlay : ∀ B, I.tree.mem B → ∀ d : ℕ,
      (B.filter (fun v ↦ T.dist root v = d)).card ≤ c := by
    intro B hB d
    by_cases hAD : B ∈ AD.bags
    · rw [ArcDecomp.init_bags] at hAD
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hAD
      have hcard1 : B.card ≤ 1 := by rcases hAD with rfl | rfl | rfl <;> simp
      exact (Finset.card_filter_le B _).trans (hcard1.trans hc)
    · exact I.layered B hB hAD d
  exact exists_strongProd_of_bagTree hle root I.tree hc I.coh I.width I.disj
    hcoverV hcoverE hlay

/-- Helper for `stepLt` when `AD.arcs.length ≥ 2`: the last dart of `AD.arcs[0]` lies in
`bdyDarts M D.faces`, starts in `AD.bags[0]`, and ends in `AD.bags[1]`. -/
lemma last_arc0_dart {M : PlanarMap T} {D : Disk M} (AD : ArcDecomp D)
    (h2m : 2 ≤ AD.arcs.length) :
    ∃ d : T.Dart, d ∈ bdyDarts M D.faces ∧
      d.fst ∈ bdyVerts M D.faces ∧ d.snd ∈ bdyVerts M D.faces ∧
      d.fst ∈ AD.bags[0]'(AD.len_eq ▸ AD.size_pos) ∧
      d.snd ∈ AD.bags[1]'(AD.len_eq ▸ (by omega)) := by
  have ha0_pos : 0 < (AD.arcs[0]'AD.size_pos).length :=
    List.length_pos_of_ne_nil (AD.each_ne_nil _ (List.getElem_mem AD.size_pos))
  have ha1_pos : 0 < (AD.arcs[1]'(by omega)).length :=
    List.length_pos_of_ne_nil (AD.each_ne_nil _ (List.getElem_mem (by omega)))
  set a₀ := AD.arcs[0]'AD.size_pos
  set a₁ := AD.arcs[1]'(by omega)
  have ha0_pos' : 0 < a₀.length := ha0_pos
  have ha1_pos' : 0 < a₁.length := ha1_pos
  set d := a₀[a₀.length - 1]'(by omega)
  set e := a₁[0]'ha1_pos'
  have hsplit : AD.arcs = a₀ :: a₁ :: AD.arcs.drop 2 := by
    have h0 := List.drop_eq_getElem_cons (l := AD.arcs) (i := 0) (by omega)
    have h1 := List.drop_eq_getElem_cons (l := AD.arcs) (i := 1) (by omega)
    rw [List.drop_zero] at h0
    rw [h0, h1]; rfl
  set L := AD.arcs.flatten
  have hL_eq : L = a₀ ++ a₁ ++ (AD.arcs.drop 2).flatten := by
    calc L = (a₀ :: a₁ :: AD.arcs.drop 2).flatten := congrArg List.flatten hsplit
      _ = a₀ ++ a₁ ++ (AD.arcs.drop 2).flatten := by simp [List.append_assoc]
  have hL_len : a₀.length < L.length := by rw [hL_eq]; simp; omega
  have hL_lt : a₀.length - 1 < L.length := by omega
  have hL_prev : L[a₀.length - 1]'hL_lt = d := by
    simp only [hL_eq, List.append_assoc]
    rw [List.getElem_append_left (by omega)]
  have hL_next : L[a₀.length]'hL_len = e := by
    simp only [hL_eq, List.append_assoc]
    rw [List.getElem_append_right (le_refl _), List.getElem_append_left (by omega)]
    simp [e]
  have hd_bdy : d ∈ bdyDarts M D.faces :=
    (AD.bdy_cycle.2.2.1 d).mp (hL_prev ▸ List.getElem_mem hL_lt)
  have he_bdy : e ∈ bdyDarts M D.faces :=
    (AD.bdy_cycle.2.2.1 e).mp (hL_next ▸ List.getElem_mem hL_len)
  have hdsnd : d.snd = e.fst := by
    have hch : (L[a₀.length - 1]'hL_lt).snd =
        (L[(a₀.length - 1 + 1) % L.length]'(Nat.mod_lt _ (by omega))).fst :=
      AD.bdy_cycle.2.2.2 (a₀.length - 1) hL_lt
    have hmod : (a₀.length - 1 + 1) % L.length = a₀.length := by
      rw [show a₀.length - 1 + 1 = a₀.length by omega, Nat.mod_eq_of_lt hL_len]
    simp only [hL_prev, hmod, hL_next] at hch
    exact hch
  have ha0_lt : a₀.length - 1 < a₀.length := by omega
  refine ⟨d, hd_bdy, (mem_bdyVerts_iff M D.faces _).mpr ⟨d, hd_bdy, rfl⟩,
    (mem_bdyVerts_iff M D.faces _).mpr ⟨e, he_bdy, hdsnd.symm⟩,
    AD.arc_fst_mem 0 AD.size_pos d (List.getElem_mem ha0_lt), ?_⟩
  rw [hdsnd]
  exact AD.arc_fst_mem 1 (by omega) e (List.getElem_mem ha1_pos')

/-- `optBagList Y` is empty when `Y` is empty. -/
lemma optBagList_eq_nil_of_not_nonempty {α : Type*} {Y : Finset α} (h : ¬ Y.Nonempty) :
    optBagList Y = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun B hB ↦ h ((mem_optBagList_iff Y B).mp hB).1

/-- `optBagList ∅ = []`. -/
@[simp]
lemma optBagList_empty {α : Type*} : optBagList (∅ : Finset α) = [] :=
  optBagList_eq_nil_of_not_nonempty Finset.not_nonempty_empty

/-- `optBagList Y = [Y]` when `Y.Nonempty`. -/
lemma optBagList_eq_singleton {α : Type*} {Y : Finset α} (h : Y.Nonempty) :
    optBagList Y = [Y] := by
  have hmem : Y ∈ optBagList Y := (mem_optBagList_iff Y Y).mpr ⟨h, rfl⟩
  have hlen : (optBagList Y).length ≤ 1 := optBagList_length_le Y
  cases hl : optBagList Y with
  | nil => rw [hl] at hmem; simp at hmem
  | cons x xs =>
    rw [hl] at hlen hmem
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hxs
    simp only [List.mem_singleton] at hmem
    rw [hmem]

/-- Explicit `if`-characterization of `optBagList`. -/
lemma optBagList_eq_if {α : Type*} (Y : Finset α) [Decidable Y.Nonempty] :
    optBagList Y = if Y.Nonempty then [Y] else [] := by
  split_ifs with h
  · exact optBagList_eq_singleton h
  · exact optBagList_eq_nil_of_not_nonempty h

/-- If all three darts of a triangular face lie on `bdyDarts M D.faces`, then `intVerts = ∅`. -/
lemma intVerts_eq_empty_of_triangle_bdy {M : PlanarMap T} (h2 : T.IsVertexConnected 2)
    (htri : ∀ d : T.Dart, (M.facePerm ^ 3) d = d) {D : Disk M} {d : T.Dart}
    (hd : d ∈ bdyDarts M D.faces) (hd₁ : M.facePerm d ∈ bdyDarts M D.faces)
    (hd₂ : (M.facePerm ^ 2) d ∈ bdyDarts M D.faces) : intVerts M D.faces = ∅ := by
  classical
  have hsing : D.faces = {faceOf M d} :=
    Disk.faces_eq_singleton_of_all_bdy D ((mem_bdyDarts_iff M D.faces d).mp hd).1 (fun d' hd' ↦ by
      have hm : d' ∈ faceDarts M (faceOf M d) := (mem_faceDarts_iff M (faceOf M d) d').mpr hd'
      rw [faceDarts_eq_triple htri d] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> assumption)
  rw [hsing]; exact intVerts_eq_empty_of_faces_singleton h2

/-- Helper: combine two child disks from `ArcDecomp.split_same_bag_chord` under
`AD.bags.toFinset`. -/
theorem combineSameBagChord {M : PlanarMap T} {root : V} {tw c s : ℕ} {D : Disk M}
    (AD : ArcDecomp D) (h2 : T.IsVertexConnected 2) (hlen : AD.arcs.length ≤ s)
    (hs : s ≤ tw + 1) {e : T.Dart} (he : e ∈ intDarts M D.faces)
    (hu_bdy : e.fst ∈ bdyVerts M D.faces) (hv_bdy : e.snd ∈ bdyVerts M D.faces)
    (hu_bag : e.fst ∈ AD.bags[0]'(AD.len_eq ▸ AD.size_pos))
    (hv_bag : e.snd ∈ AD.bags[0]'(AD.len_eq ▸ AD.size_pos))
    (ih : ∀ (D' : Disk M) (AD' : ArcDecomp D'),
      D'.faces ⊆ D.faces → D'.faces.card < D.faces.card → AD'.arcs.length ≤ s →
        Nonempty (DiskInv root tw c AD')) :
    Nonempty (DiskInv root tw c AD) := by
  classical
  obtain ⟨D₁, D₂, AD₁, AD₂, hdisjF, hunionF, hc₁, hc₂, hl₁, hl₂, hb₁, hb₂,
    hint₁, hint₂, _, hpart⟩ := AD.split_same_bag_chord h2 he hu_bdy hv_bdy hu_bag hv_bag
  have hsub₁ : D₁.faces ⊆ D.faces := fun f hf ↦ (hunionF f).mp (Or.inl hf)
  have hsub₂ : D₂.faces ⊆ D.faces := fun f hf ↦ (hunionF f).mp (Or.inr hf)
  obtain ⟨I₁⟩ := ih D₁ AD₁ hsub₁ hc₁ (hl₁.trans hlen)
  obtain ⟨I₂⟩ := ih D₂ AD₂ hsub₂ hc₂ (hl₂.trans hlen)
  let S := AD.bags.toFinset
  let ch₁ : ChildInv root tw c D S :=
    { disk := D₁, ad := AD₁, inv := I₁
      faces_sub := hsub₁
      bags_sub := fun B hB ↦ List.mem_toFinset.mpr (hb₁ B hB)
      S_disj_int := fun B hB v hv hint ↦
        AD.bags_disj_int B (List.mem_toFinset.mp hB) v hv (hint₁ hint) }
  let ch₂ : ChildInv root tw c D S :=
    { disk := D₂, ad := AD₂, inv := I₂
      faces_sub := hsub₂
      bags_sub := fun B hB ↦ List.mem_toFinset.mpr (hb₂ B hB)
      S_disj_int := fun B hB v hv hint ↦
        AD.bags_disj_int B (List.mem_toFinset.mp hB) v hv (hint₂ hint) }
  exact ⟨DiskInv.combine AD S [ch₁, ch₂]
    (fun B hB ↦ List.mem_toFinset.mpr hB)
    ((List.toFinset_card_le _).trans (by rw [← AD.len_eq]; omega))
    (fun B hB ↦ Or.inl (List.mem_toFinset.mp hB))
    (fun B₁ h1 B₂ h2' hne ↦ bdy_bags_disjoint AD (List.mem_toFinset.mp h1)
      (List.mem_toFinset.mp h2') hne)
    (fun B hB hnot ↦ (hnot (List.mem_toFinset.mp hB)).elim)
    (by simp [ch₁, ch₂, hdisjF])
    (fun v hv ↦ by
      rcases hpart v hv with h1 | h2'
      · exact Or.inr ⟨ch₁, by simp, h1⟩
      · exact Or.inr ⟨ch₂, by simp, h2'⟩)⟩

/-- Helper: combine two child disks from `ArcDecomp.split_vPath_join` when `e.fst ∈ bdyVerts`
(so `Y_u = ∅` and only `optBagList Y_v` is added to `S`). -/
theorem combineBdyVPathSplit {M : PlanarMap T} {root : V} {tw c s : ℕ} {D : Disk M}
    (h2 : T.IsVertexConnected 2) (hconn : T.Connected) (hroot : root ∉ intVerts M D.faces)
    (AD : ArcDecomp D) (hlen : AD.arcs.length < s) (hs : s ≤ tw + 1) (hc : 1 ≤ c)
    {e : T.Dart} (he : e ∈ intDarts M D.faces) (hu_bdy : e.fst ∈ bdyVerts M D.faces)
    {iv : ℕ} (hiv0 : 0 < iv) (hiv : iv < AD.arcs.length)
    (hu_bag : e.fst ∈ AD.bags[0]'(AD.len_eq ▸ AD.size_pos))
    (hv_bag : hitBdy hconn root D hroot e.snd ∈ AD.bags[iv]'(AD.len_eq ▸ hiv))
    (ih : ∀ (D' : Disk M) (AD' : ArcDecomp D'),
      D'.faces ⊆ D.faces → D'.faces.card < D.faces.card → AD'.arcs.length ≤ s →
        Nonempty (DiskInv root tw c AD')) :
    Nonempty (DiskInv root tw c AD) := by
  classical
  have hu_not_int : e.fst ∉ intVerts M D.faces :=
    fun h ↦ ((mem_intVerts_iff M D.faces _).mp h).2 hu_bdy
  have hhit_u : hitBdy hconn root D hroot e.fst = e.fst :=
    hitBdy_of_not_int hconn root D hroot hu_not_int
  have hYu_empty : vPathIntVerts hconn root D hroot e.fst = ∅ :=
    vPathIntVerts_eq_empty_of_not_int hconn root D hroot hu_not_int
  have hopt_u : optBagList (vPathIntVerts hconn root D hroot e.fst) = [] := by
    rw [hYu_empty]; exact optBagList_empty
  set Y := vPathIntVerts hconn root D hroot e.snd
  obtain ⟨D₁, D₂, AD₁, AD₂, hdisjF, hunionF, hc₁, hc₂, _, _, _, _, _,
    hAD₁_bags, hAD₂_bags, hint₁, hint₂, _, hpart, _, hYv_not⟩ :=
    AD.split_vPath_join h2 hconn root hroot he hiv0 hiv (by rwa [hhit_u]) hv_bag
  rw [hopt_u, List.append_nil] at hAD₁_bags hAD₂_bags
  have hopt_len : (optBagList (vPathIntVerts hconn root D hroot e.snd)).length ≤ 1 :=
    optBagList_length_le _
  have hopt_lenY : (optBagList Y).length ≤ 1 := optBagList_length_le Y
  have hlen₁ : AD₁.arcs.length ≤ s := by
    rw [AD₁.len_eq, hAD₁_bags]; simp only [List.length_append, List.length_singleton,
      List.length_drop, ← AD.len_eq]; omega
  have hlen₂ : AD₂.arcs.length ≤ s := by
    rw [AD₂.len_eq, hAD₂_bags]; simp only [List.length_append, List.length_singleton,
      List.length_take, List.length_drop, ← AD.len_eq]; omega
  have hsub₁ : D₁.faces ⊆ D.faces := fun f hf ↦ (hunionF f).mp (Or.inl hf)
  have hsub₂ : D₂.faces ⊆ D.faces := fun f hf ↦ (hunionF f).mp (Or.inr hf)
  obtain ⟨I₁⟩ := ih D₁ AD₁ hsub₁ hc₁ hlen₁
  obtain ⟨I₂⟩ := ih D₂ AD₂ hsub₂ hc₂ hlen₂
  let S : Finset (Finset V) := AD.bags.toFinset ∪ (optBagList Y).toFinset
  have hS_card : S.card ≤ tw + 1 := by
    have h1 : S.card ≤ AD.bags.toFinset.card + (optBagList Y).toFinset.card :=
      Finset.card_union_le _ _
    have h2' := List.toFinset_card_le AD.bags
    have h3' := List.toFinset_card_le (optBagList Y)
    rw [← AD.len_eq] at h2'; omega
  have hY_sub_int : ∀ v ∈ Y, v ∈ intVerts M D.faces :=
    fun v hv ↦ (vPathIntVerts_subset_intVerts hconn root D hroot e.snd v hv).1
  have hmemS : ∀ B, B ∈ S ↔ B ∈ AD.bags ∨ (Y.Nonempty ∧ B = Y) := by
    intro B; simp only [S, Finset.mem_union, List.mem_toFinset, mem_optBagList_iff]
  have hS_disj : ∀ B₁ ∈ S, ∀ B₂ ∈ S, B₁ ≠ B₂ → _root_.Disjoint B₁ B₂ := by
    intro B₁ h1 B₂ h2' hne
    rcases (hmemS B₁).mp h1 with h1a | ⟨_, rfl⟩ <;>
      rcases (hmemS B₂).mp h2' with h2a | ⟨_, rfl⟩
    · exact bdy_bags_disjoint AD h1a h2a hne
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      exact AD.bags_disj_int B₁ h1a x hx1 (hY_sub_int x hx2)
    · rw [Finset.disjoint_right]; intro x hx2 hx1
      exact AD.bags_disj_int B₂ h2a x hx2 (hY_sub_int x hx1)
    · exact (hne rfl).elim
  let ch₁ : ChildInv root tw c D S :=
    { disk := D₁, ad := AD₁, inv := I₁
      faces_sub := hsub₁
      bags_sub := fun B hB ↦ by
        rw [hAD₁_bags] at hB
        simp only [List.mem_append, List.mem_singleton] at hB
        rw [hmemS]
        rcases hB with ((rfl | h2') | rfl) | h4
        · exact Or.inl (List.getElem_mem _)
        · exact Or.inl (List.mem_of_mem_drop h2')
        · exact Or.inl (List.getElem_mem _)
        · exact Or.inr ((mem_optBagList_iff Y B).mp h4)
      S_disj_int := fun B hB v hv hint ↦ by
        rcases (hmemS B).mp hB with h1 | ⟨_, rfl⟩
        · exact AD.bags_disj_int B h1 v hv (hint₁ hint)
        · exact (hYv_not v hv).1 hint }
  let ch₂ : ChildInv root tw c D S :=
    { disk := D₂, ad := AD₂, inv := I₂
      faces_sub := hsub₂
      bags_sub := fun B hB ↦ by
        rw [hAD₂_bags] at hB
        simp only [List.mem_append, List.mem_singleton] at hB
        rw [hmemS]
        rcases hB with ((rfl | h2') | rfl) | h4
        · exact Or.inl (List.getElem_mem _)
        · exact Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take h2'))
        · exact Or.inl (List.getElem_mem _)
        · exact Or.inr ((mem_optBagList_iff Y B).mp h4)
      S_disj_int := fun B hB v hv hint ↦ by
        rcases (hmemS B).mp hB with h1 | ⟨_, rfl⟩
        · exact AD.bags_disj_int B h1 v hv (hint₂ hint)
        · exact (hYv_not v hv).2 hint }
  exact ⟨DiskInv.combine AD S [ch₁, ch₂]
    (fun B hB ↦ (hmemS B).mpr (Or.inl hB)) hS_card
    (fun B hB ↦ by
      rcases (hmemS B).mp hB with h1 | ⟨hYne, rfl⟩
      · exact Or.inl h1
      · exact Or.inr ⟨hYne, hY_sub_int⟩)
    hS_disj
    (fun B hB hnot d ↦ by
      rcases (hmemS B).mp hB with h1 | ⟨_, rfl⟩
      · exact (hnot h1).elim
      · exact (vPathIntVerts_layeredWidth_one hconn root D hroot e.snd d).trans hc)
    (by simp [ch₁, ch₂, hdisjF])
    (fun v hv ↦ by
      rcases hpart v hv with h1 | h2' | h3 | h4
      · exact Or.inr ⟨ch₁, by simp, h1⟩
      · exact Or.inr ⟨ch₂, by simp, h2'⟩
      · rw [hYu_empty] at h3; exact (Finset.notMem_empty v h3).elim
      · exact Or.inl ⟨Y, (hmemS Y).mpr (Or.inr ⟨⟨v, h4⟩, rfl⟩), h4⟩)⟩

/-- **Strict-Inequality Step (`AD.arcs.length < s`)**: whenever `AD` has strictly fewer than `s`
arcs (`s ≤ tw + 1`, `1 ≤ c`), we reduce `D` to strictly smaller subdisks of size `≤ s`. -/
theorem DiskInv.stepLt {M : PlanarMap T} {root : V} {tw c s : ℕ} {D : Disk M}
    (h2 : T.IsVertexConnected 2) (htri : ∀ d : T.Dart, (M.facePerm ^ 3) d = d)
    (hconn : T.Connected) (hroot : root ∉ intVerts M D.faces)
    (AD : ArcDecomp D) (hlen : AD.arcs.length < s) (hs : s ≤ tw + 1) (hc : 1 ≤ c)
    (ih : ∀ (D' : Disk M) (AD' : ArcDecomp D'),
      D'.faces ⊆ D.faces → D'.faces.card < D.faces.card → AD'.arcs.length ≤ s →
        Nonempty (DiskInv root tw c AD')) :
    Nonempty (DiskInv root tw c AD) := by
  classical
  by_cases hempty : intVerts M D.faces = ∅
  · exact ⟨DiskInv.ofEmptyIntVerts root AD (by omega) hempty⟩
  · by_cases hm1 : AD.arcs.length = 1
    · -- Single-bag boundary (`m = 1 < s`, so `2 ≤ s`).
      have ha0_pos : 0 < (AD.arcs[0]'AD.size_pos).length :=
        List.length_pos_of_ne_nil (AD.each_ne_nil _ (List.getElem_mem AD.size_pos))
      set a₀ := AD.arcs[0]'AD.size_pos
      set d := a₀[0]'ha0_pos
      have hd_bdy : d ∈ bdyDarts M D.faces :=
        (AD.bdy_cycle.2.2.1 d).mp (List.mem_flatten.mpr
          ⟨a₀, List.getElem_mem AD.size_pos, List.getElem_mem ha0_pos⟩)
      have hfD : faceOf M d ∈ D.faces := (mem_bdyDarts_iff M D.faces d).mp hd_bdy |>.1
      set d₁ := M.facePerm d
      set d₂ := (M.facePerm ^ 2) d
      have hs0 : d.snd = d₁.fst := (M.facePerm_fst d).symm
      have hs1 : d₁.snd = d₂.fst := by
        change (M.facePerm d).snd = ((M.facePerm ^ 2) d).fst
        rw [pow_two, Perm.mul_apply, M.facePerm_fst]
      have hs2 : d₂.snd = d.fst := by
        have hper : M.facePerm d₂ = d := by
          change (M.facePerm * M.facePerm ^ 2) d = d; rw [← pow_succ', htri]
        rw [← M.facePerm_fst d₂, hper]
      have hu_bdy : d.fst ∈ bdyVerts M D.faces :=
        (mem_bdyVerts_iff M D.faces _).mpr ⟨d, hd_bdy, rfl⟩
      have hv_bdy : d.snd ∈ bdyVerts M D.faces := by
        set L := AD.arcs.flatten
        have hL_pos : 0 < L.length := List.length_pos_of_ne_nil AD.bdy_cycle.1
        obtain ⟨k, hk, hkd⟩ := List.getElem_of_mem ((AD.bdy_cycle.2.2.1 d).mpr hd_bdy)
        have hch := AD.bdy_cycle.2.2.2 k hk
        rw [hkd] at hch
        exact (mem_bdyVerts_iff M D.faces _).mpr
          ⟨L[(k + 1) % L.length]'(Nat.mod_lt _ hL_pos),
            (AD.bdy_cycle.2.2.1 _).mp (List.getElem_mem _), hch.symm⟩
      set w := d₂.fst
      by_cases hw_int : w ∈ intVerts M D.faces
      · -- `w` is interior: pick `e ∈ {d₂.symm, d₁}` with `e.fst ≠ hitBdy w`.
        have hne_uv : d.fst ≠ d.snd := T.ne_of_adj d.adj
        have he_ex : ∃ e : T.Dart, e ∈ intDarts M D.faces ∧
            e.fst ∈ bdyVerts M D.faces ∧ e.snd ∈ intVerts M D.faces ∧
            e.fst ≠ hitBdy hconn root D hroot e.snd := by
          by_cases h1 : d.fst ≠ hitBdy hconn root D hroot w
          · refine ⟨d₂.symm, intDarts_symm (mem_intDarts_of_fst_intVerts hw_int), ?_, ?_, ?_⟩
            · change d₂.snd ∈ _; rw [hs2]; exact hu_bdy
            · change w ∈ _; exact hw_int
            · change d₂.snd ≠ hitBdy hconn root D hroot w; rw [hs2]; exact h1
          · push Not at h1
            have h2' : d.snd ≠ hitBdy hconn root D hroot w := fun h ↦ hne_uv (h1.trans h.symm)
            refine ⟨d₁, intDarts_symm (mem_intDarts_of_fst_intVerts (d := d₁.symm)
              (by change d₁.snd ∈ _; rw [hs1]; exact hw_int)), ?_, ?_, ?_⟩
            · rw [← hs0]; exact hv_bdy
            · rw [hs1]; exact hw_int
            · rw [← hs0, hs1]; exact h2'
        obtain ⟨e, he, heu, hev, hne_hit⟩ := he_ex
        set Y := vPathIntVerts hconn root D hroot e.snd
        obtain ⟨D₁, D₂, AD₁, AD₂, hdisjF, hunionF, hc₁, hc₂, hY_ne, hY_sub, hAD₁_b,
          hAD₂_b, hint₁, hint₂, _, hpart, hY_not⟩ :=
          AD.split_single_bag_vPath h2 hconn root hroot hm1 he heu hev hne_hit
        have hlen₁ : AD₁.arcs.length ≤ s := by rw [AD₁.len_eq, hAD₁_b]; simp; omega
        have hlen₂ : AD₂.arcs.length ≤ s := by rw [AD₂.len_eq, hAD₂_b]; simp; omega
        have hsub₁ : D₁.faces ⊆ D.faces := fun f hf ↦ (hunionF f).mp (Or.inl hf)
        have hsub₂ : D₂.faces ⊆ D.faces := fun f hf ↦ (hunionF f).mp (Or.inr hf)
        obtain ⟨I₁⟩ := ih D₁ AD₁ hsub₁ hc₁ hlen₁
        obtain ⟨I₂⟩ := ih D₂ AD₂ hsub₂ hc₂ hlen₂
        set B₀ := AD.bags[0]'(AD.len_eq ▸ AD.size_pos)
        have hAD_bags_eq : AD.bags = [B₀] := by
          have hlenB : AD.bags.length = 1 := by rw [← AD.len_eq, hm1]
          cases h : AD.bags with
          | nil => rw [h] at hlenB; simp at hlenB
          | cons x xs =>
            rw [h] at hlenB
            have hxs : xs = [] := by simpa using hlenB
            subst hxs; simp [B₀, h]
        let S : Finset (Finset V) := {B₀, Y}
        have hB0_disj_Y : _root_.Disjoint B₀ Y := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          exact AD.bags_disj_int B₀ (List.getElem_mem _) x hx1 (hY_sub x hx2)
        have hS_card : S.card ≤ tw + 1 := (Finset.card_le_two).trans (by omega)
        let ch₁ : ChildInv root tw c D S :=
          { disk := D₁, ad := AD₁, inv := I₁
            faces_sub := hsub₁
            bags_sub := fun B hB ↦ by rw [hAD₁_b] at hB; simpa [S] using hB
            S_disj_int := fun B hB v hv hint ↦ by
              simp only [S, Finset.mem_insert, Finset.mem_singleton] at hB
              rcases hB with rfl | rfl
              · exact AD.bags_disj_int B₀ (List.getElem_mem _) v hv (hint₁ hint)
              · exact (hY_not v hv).1 hint }
        let ch₂ : ChildInv root tw c D S :=
          { disk := D₂, ad := AD₂, inv := I₂
            faces_sub := hsub₂
            bags_sub := fun B hB ↦ by rw [hAD₂_b] at hB; simpa [S] using hB
            S_disj_int := fun B hB v hv hint ↦ by
              simp only [S, Finset.mem_insert, Finset.mem_singleton] at hB
              rcases hB with rfl | rfl
              · exact AD.bags_disj_int B₀ (List.getElem_mem _) v hv (hint₂ hint)
              · exact (hY_not v hv).2 hint }
        exact ⟨DiskInv.combine AD S [ch₁, ch₂]
          (fun B hB ↦ by
            rw [hAD_bags_eq] at hB; simp only [List.mem_singleton] at hB; subst hB; simp [S])
          hS_card
          (fun B hB ↦ by
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hB
            rcases hB with rfl | rfl
            · exact Or.inl (List.getElem_mem _)
            · exact Or.inr ⟨hY_ne, hY_sub⟩)
          (fun B₁ h1 B₂ h2' hne ↦ by
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at h1 h2'
            rcases h1 with rfl | rfl <;> rcases h2' with rfl | rfl
            · exact (hne rfl).elim
            · exact hB0_disj_Y
            · exact hB0_disj_Y.symm
            · exact (hne rfl).elim)
          (fun B hB hnot dd ↦ by
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hB
            rcases hB with rfl | rfl
            · exact (hnot (List.getElem_mem _)).elim
            · exact (vPathIntVerts_layeredWidth_one hconn root D hroot e.snd dd).trans hc)
          (by simp [ch₁, ch₂, hdisjF])
          (fun v hv ↦ by
            rcases hpart v hv with h1 | h2' | h3
            · exact Or.inr ⟨ch₁, by simp, h1⟩
            · exact Or.inr ⟨ch₂, by simp, h2'⟩
            · exact Or.inl ⟨Y, by simp [S], h3⟩)⟩
      · -- `w` is on the boundary, hence `u, v, w ∈ AD.bags[0]`.
        have hw_bdy : w ∈ bdyVerts M D.faces := by
          by_contra hnb
          have hwV : w ∈ vertsOf M D.faces :=
            (mem_vertsOf_iff M D.faces w).mpr
              ⟨d₂, by rw [faceOf_facePerm_pow]; exact hfD, rfl⟩
          exact hw_int ((mem_intVerts_iff M D.faces w).mpr ⟨hwV, hnb⟩)
        have hmem_B0 : ∀ x ∈ bdyVerts M D.faces,
            x ∈ AD.bags[0]'(AD.len_eq ▸ AD.size_pos) := by
          intro x hx
          obtain ⟨i, hi, hxi⟩ := AD.exists_bag_of_mem_bdyVerts hx
          have hi0 : i = 0 := by omega
          subst hi0; exact hxi
        by_cases hd₁_int : d₁ ∈ intDarts M D.faces
        · exact combineSameBagChord AD h2 (by omega) hs hd₁_int (hs0 ▸ hv_bdy) (hs1 ▸ hw_bdy)
            (hmem_B0 _ (hs0 ▸ hv_bdy)) (hmem_B0 _ (hs1 ▸ hw_bdy)) ih
        · by_cases hd₂_int : d₂ ∈ intDarts M D.faces
          · exact combineSameBagChord AD h2 (by omega) hs hd₂_int hw_bdy (hs2 ▸ hu_bdy)
              (hmem_B0 _ hw_bdy) (hmem_B0 _ (hs2 ▸ hu_bdy)) ih
          · have hd₁_bdy : d₁ ∈ bdyDarts M D.faces := by
              rw [mem_bdyDarts_iff]
              refine ⟨by rw [faceOf_facePerm]; exact hfD, fun hs' ↦ hd₁_int
                ((mem_intDarts_iff M D.faces d₁).mpr
                  ⟨by rw [faceOf_facePerm]; exact hfD, hs'⟩)⟩
            have hd₂_bdy : d₂ ∈ bdyDarts M D.faces := by
              rw [mem_bdyDarts_iff]
              refine ⟨by rw [faceOf_facePerm_pow]; exact hfD, fun hs' ↦ hd₂_int
                ((mem_intDarts_iff M D.faces d₂).mpr
                  ⟨by rw [faceOf_facePerm_pow]; exact hfD, hs'⟩)⟩
            exact (hempty (intVerts_eq_empty_of_triangle_bdy h2 htri
              hd_bdy hd₁_bdy hd₂_bdy)).elim
    · -- Case `2 ≤ AD.arcs.length < s`.
      have h2m : 2 ≤ AD.arcs.length := by
        have hpos : 0 < AD.arcs.length := List.length_pos_of_ne_nil AD.arcs_ne_nil; omega
      obtain ⟨d, hd_bdy, hu_bdy, hv_bdy, hu_bag, hv_bag⟩ := last_arc0_dart AD h2m
      have hfD : faceOf M d ∈ D.faces := (mem_bdyDarts_iff M D.faces d).mp hd_bdy |>.1
      set d₁ := M.facePerm d
      set d₂ := (M.facePerm ^ 2) d
      have hs0 : d.snd = d₁.fst := (M.facePerm_fst d).symm
      have hs1 : d₁.snd = d₂.fst := by
        change (M.facePerm d).snd = ((M.facePerm ^ 2) d).fst
        rw [pow_two, Perm.mul_apply, M.facePerm_fst]
      have hs2 : d₂.snd = d.fst := by
        have hper : M.facePerm d₂ = d := by
          change (M.facePerm * M.facePerm ^ 2) d = d; rw [← pow_succ', htri]
        rw [← M.facePerm_fst d₂, hper]
      set w := d₂.fst
      have hwV : w ∈ vertsOf M D.faces :=
        (mem_vertsOf_iff M D.faces w).mpr ⟨d₂, by rw [faceOf_facePerm_pow]; exact hfD, rfl⟩
      have hw_hit_bdy : hitBdy hconn root D hroot w ∈ bdyVerts M D.faces :=
        (vPathToBdy_spec hconn root D hroot w).1 hwV
      obtain ⟨r, hr, hw_bag⟩ := AD.exists_bag_of_mem_bdyVerts hw_hit_bdy
      by_cases hr0 : 0 < r
      · -- `hitBdy w ∈ AD.bags[r]` with `0 < r < m`.
        by_cases he_int : d₂.symm ∈ intDarts M D.faces
        · exact combineBdyVPathSplit h2 hconn hroot AD hlen hs hc he_int
            (by change d₂.snd ∈ _; rw [hs2]; exact hu_bdy) hr0 hr
            (by change d₂.snd ∈ _; rw [hs2]; exact hu_bag)
            (by change hitBdy hconn root D hroot w ∈ _; exact hw_bag) ih
        · -- `d₂` is on boundary, so `w ∈ bdyVerts` and `w ∈ AD.bags[r]`.
          have hw_not_int : w ∉ intVerts M D.faces := fun h ↦
            he_int (intDarts_symm (mem_intDarts_of_fst_intVerts h))
          have hw_bdy : w ∈ bdyVerts M D.faces := by
            rwa [hitBdy_of_not_int hconn root D hroot hw_not_int] at hw_hit_bdy
          have hw_bag' : w ∈ AD.bags[r]'(AD.len_eq ▸ hr) := by
            rwa [hitBdy_of_not_int hconn root D hroot hw_not_int] at hw_bag
          by_cases hd₁_int : d₁ ∈ intDarts M D.faces
          · -- Rotate by 1 so `B₁` becomes `AD'.bags[0]`.
            set AD' := AD.rotate 1
            have hAD'_len : AD'.arcs.length = AD.arcs.length := AD.rotate_size 1
            have h0B : AD'.bags[0]'(AD'.len_eq ▸ AD'.size_pos) =
                AD.bags[1]'(AD.len_eq ▸ (by omega)) := by
              rw [AD.rotate_bags_getElem 1 0]
              congr 1; rw [Nat.zero_add, Nat.mod_eq_of_lt (by rw [← AD.len_eq]; omega)]
            by_cases hr1 : r = 1
            · subst hr1
              obtain ⟨I'⟩ := combineSameBagChord AD' h2 (by omega) hs hd₁_int
                (hs0 ▸ hv_bdy) (hs1 ▸ hw_bdy)
                (by rw [h0B, ← hs0]; exact hv_bag) (by rw [h0B, hs1]; exact hw_bag') ih
              exact ⟨DiskInv.ofRotate (k := 1) I'⟩
            · have hr1_pos : 0 < r - 1 := by omega
              have hr1_lt : r - 1 < AD'.arcs.length := by omega
              have hrB : AD'.bags[r - 1]'(AD'.len_eq ▸ hr1_lt) =
                  AD.bags[r]'(AD.len_eq ▸ hr) := by
                rw [AD.rotate_bags_getElem 1 (r - 1)]
                congr 1
                rw [show r - 1 + 1 = r by omega, Nat.mod_eq_of_lt (by rw [← AD.len_eq]; omega)]
              obtain ⟨I'⟩ := combineBdyVPathSplit h2 hconn hroot AD'
                (by omega) hs hc hd₁_int (hs0 ▸ hv_bdy) hr1_pos hr1_lt
                (by rw [h0B, ← hs0]; exact hv_bag) (by rw [hrB, hs1]; exact hw_bag) ih
              exact ⟨DiskInv.ofRotate (k := 1) I'⟩
          · have hd₁_bdy : d₁ ∈ bdyDarts M D.faces := by
              rw [mem_bdyDarts_iff]
              refine ⟨by rw [faceOf_facePerm]; exact hfD, fun hs' ↦ hd₁_int
                ((mem_intDarts_iff M D.faces d₁).mpr
                  ⟨by rw [faceOf_facePerm]; exact hfD, hs'⟩)⟩
            have hd₂_bdy : d₂ ∈ bdyDarts M D.faces := by
              rw [mem_bdyDarts_iff]
              refine ⟨by rw [faceOf_facePerm_pow]; exact hfD, fun hs' ↦ he_int (intDarts_symm
                ((mem_intDarts_iff M D.faces d₂).mpr
                  ⟨by rw [faceOf_facePerm_pow]; exact hfD, hs'⟩))⟩
            exact (hempty (intVerts_eq_empty_of_triangle_bdy h2 htri
              hd_bdy hd₁_bdy hd₂_bdy)).elim
      · -- `r = 0`, so `hitBdy w ∈ AD.bags[0]`.
        have hr_eq : r = 0 := by omega
        subst hr_eq
        by_cases hd₁_int : d₁ ∈ intDarts M D.faces
        · set AD' := AD.rotate 1
          have hAD'_len : AD'.arcs.length = AD.arcs.length := AD.rotate_size 1
          have h0B : AD'.bags[0]'(AD'.len_eq ▸ AD'.size_pos) =
              AD.bags[1]'(AD.len_eq ▸ (by omega)) := by
            rw [AD.rotate_bags_getElem 1 0]
            congr 1; rw [Nat.zero_add, Nat.mod_eq_of_lt (by rw [← AD.len_eq]; omega)]
          have hlast_pos : 0 < AD'.arcs.length - 1 := by omega
          have hlast_lt : AD'.arcs.length - 1 < AD'.arcs.length := by omega
          have hlastB : AD'.bags[AD'.arcs.length - 1]'(AD'.len_eq ▸ hlast_lt) =
              AD.bags[0]'(AD.len_eq ▸ AD.size_pos) := by
            rw [AD.rotate_bags_getElem 1 (AD'.arcs.length - 1)]
            congr 1
            rw [show AD'.arcs.length - 1 + 1 = AD.bags.length by rw [← AD.len_eq]; omega,
              Nat.mod_self]
          obtain ⟨I'⟩ := combineBdyVPathSplit h2 hconn hroot AD'
            (by omega) hs hc hd₁_int (hs0 ▸ hv_bdy) hlast_pos hlast_lt
            (by rw [h0B, ← hs0]; exact hv_bag) (by rw [hlastB, hs1]; exact hw_bag) ih
          exact ⟨DiskInv.ofRotate (k := 1) I'⟩
        · have hw_not_int : w ∉ intVerts M D.faces := fun h ↦
            hd₁_int (intDarts_symm (mem_intDarts_of_fst_intVerts (d := d₁.symm)
              (by change d₁.snd ∈ _; rw [hs1]; exact h)))
          have hw_bdy : w ∈ bdyVerts M D.faces := by
            rwa [hitBdy_of_not_int hconn root D hroot hw_not_int] at hw_hit_bdy
          have hw_bag' : w ∈ AD.bags[0]'(AD.len_eq ▸ AD.size_pos) := by
            rwa [hitBdy_of_not_int hconn root D hroot hw_not_int] at hw_bag
          by_cases hd₂_int : d₂ ∈ intDarts M D.faces
          · exact combineSameBagChord AD h2 (by omega) hs hd₂_int hw_bdy (hs2 ▸ hu_bdy)
              hw_bag' (hs2 ▸ hu_bag) ih
          · have hd₁_bdy : d₁ ∈ bdyDarts M D.faces := by
              rw [mem_bdyDarts_iff]
              refine ⟨by rw [faceOf_facePerm]; exact hfD, fun hs' ↦ hd₁_int
                ((mem_intDarts_iff M D.faces d₁).mpr
                  ⟨by rw [faceOf_facePerm]; exact hfD, hs'⟩)⟩
            have hd₂_bdy : d₂ ∈ bdyDarts M D.faces := by
              rw [mem_bdyDarts_iff]
              refine ⟨by rw [faceOf_facePerm_pow]; exact hfD, fun hs' ↦ hd₂_int
                ((mem_intDarts_iff M D.faces d₂).mpr
                  ⟨by rw [faceOf_facePerm_pow]; exact hfD, hs'⟩)⟩
            exact (hempty (intVerts_eq_empty_of_triangle_bdy h2 htri
              hd_bdy hd₁_bdy hd₂_bdy)).elim

lemma hitBdy_mem_bdyVerts {M : PlanarMap T} (hconn : T.Connected) (root : V)
    {D : Disk M} (hroot : root ∉ intVerts M D.faces) {v : V} (hvV : v ∈ vertsOf M D.faces) :
    hitBdy hconn root D hroot v ∈ bdyVerts M D.faces :=
  (vPathToBdy_spec hconn root D hroot v).1 hvV

lemma mem_bag_of_bdyColor_val {M : PlanarMap T} {D : Disk M} (AD : ArcDecomp D)
    {x : V} (hx : x ∈ bdyVerts M D.faces) {k : ℕ} (hk : k < AD.arcs.length)
    (hcol : (AD.bdyColor x).val = k) : x ∈ AD.bags[k]'(AD.len_eq ▸ hk) := by
  obtain ⟨i, hi, hxi⟩ := AD.exists_bag_of_mem_bdyVerts hx
  have heq : (AD.bdyColor x).val = i := congrArg Fin.val (AD.bdyColor_eq_of_mem_bag hx hi hxi)
  have hik : i = k := by omega
  subst hik; exact hxi

lemma mem_rot_bag_of_bdyColor_eq {M : PlanarMap T} {D : Disk M} (AD : ArcDecomp D)
    {m : ℕ} (hm : AD.arcs.length = m) {x : V} (hx : x ∈ bdyVerts M D.faces)
    (r : Fin m) {k : ℕ} (hk : k < m)
    (hcol : Fin.cast hm (AD.bdyColor x) = r + ⟨k, hk⟩) :
    x ∈ (AD.rotate r.val).bags[k]'
      ((AD.rotate r.val).len_eq ▸ (AD.rotate_size r.val).symm ▸ hm.symm ▸ hk) := by
  rw [AD.rotate_bags_getElem r.val k]
  have hcolv : (AD.bdyColor x).val = (k + r.val) % AD.bags.length := by
    have h1 := congrArg Fin.val hcol
    simp only [Fin.val_cast, Fin.val_add] at h1
    have hlen : AD.bags.length = m := AD.len_eq.symm.trans hm
    rw [hlen, h1, Nat.add_comm]
  have hlt : (k + r.val) % AD.bags.length < AD.arcs.length := by
    rw [AD.len_eq]; exact Nat.mod_lt _ (AD.len_eq ▸ AD.size_pos)
  exact mem_bag_of_bdyColor_val AD hx hlt hcolv

lemma mem_optBagList_of_sub {α : Type*} {Z Y : Finset α} (hZ : Z.Nonempty) (hsub : Z ⊆ Y) :
    Y ∈ optBagList Y :=
  (mem_optBagList_iff Y Y).mpr ⟨hZ.mono hsub, rfl⟩

end DiskInductionCore

end PaperLib.ProductStructure
