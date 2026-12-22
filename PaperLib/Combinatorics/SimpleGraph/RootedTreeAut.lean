module

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Combinatorics.SimpleGraph.Star
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

/-!
# Rooted Tree Homomorphisms, Isomorphisms, and Wreath-Product Automorphism Groups

Morphisms and automorphism groups of rooted trees `(G, hG, o)` building on
`PaperLib.Combinatorics.SimpleGraph.RootedTree` and `TauCeti.WreathProduct`:
rooted leaves, internal vertices, finite height, first-level partitions, convex sector subtrees,
rooted tree homomorphisms (`RootedTreeHom`), rooted tree isomorphisms (`TreeRootedIso`),
automorphism groups (`RootedTreeAut`), sibling sector swaps (`RootedTreeAut.swapSector`), Jordan's
wreath-product decomposition (`RootedTreeAut.wreathProdMulEquiv`), and concrete witnesses.

## Main declarations

- `SimpleGraph.IsTree.IsLeaf`, `SimpleGraph.IsTree.IsInternal`, `SimpleGraph.IsTree.height`,
  `SimpleGraph.IsTree.sectorGraph`, `SimpleGraph.IsTree.isTree_sectorGraph`,
  `SimpleGraph.IsTree.height_sectorGraph_lt`, `SimpleGraph.IsTree.firstLevel`
- `SimpleGraph.RootedTreeHom`, `SimpleGraph.RootedTreeHom.restrictSector`,
  `SimpleGraph.RootedTreeHom.mkFirstLevel`, `SimpleGraph.RootedTreeHom.ext_firstLevel`
- `SimpleGraph.TreeRootedIso`, `SimpleGraph.TreeRootedIso.equivBijectiveHom`,
  `SimpleGraph.TreeRootedIso.restrictSector`, `SimpleGraph.TreeRootedIso.mkFirstLevel`
- `SimpleGraph.RootedTreeAut`, `SimpleGraph.RootedTreeAut.firstLevelPerm`,
  `SimpleGraph.RootedTreeAut.firstLevelFixSubgroupMulEquiv`,
  `SimpleGraph.RootedTreeAut.swapSector`, `SimpleGraph.RootedTreeAut.wreathProdMulEquiv`
- `SimpleGraph.starGraphRootedTreeAutMulEquiv`, `SimpleGraph.asymmetricTreeFin4`,
  `SimpleGraph.instSubsingletonRootedTreeAutAsymmetricFin4`

## References

* Fabio Scarabotti, *Representation theory of the group of automorphisms of a finite rooted
  tree*, arXiv:2405.15391 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Leaves, Internal Vertices, Height, First Level, and Sector Subtrees -/

section SectorAndHeight
variable {V : Type*} {G : SimpleGraph V}

/-- Vertex `v` is a rooted leaf of `(G, o)` if it has no children relative to `o`. -/
def IsTree.IsLeaf (hG : G.IsTree) (o v : V) : Prop := hG.children o v = ∅

/-- Vertex `v` is internal in `(G, o)` if it has at least one child relative to `o`. -/
def IsTree.IsInternal (hG : G.IsTree) (o v : V) : Prop := (hG.children o v).Nonempty

theorem IsTree.isLeaf_def (hG : G.IsTree) (o v : V) : hG.IsLeaf o v ↔ hG.children o v = ∅ := Iff.rfl

theorem IsTree.isInternal_def (hG : G.IsTree) (o v : V) :
    hG.IsInternal o v ↔ (hG.children o v).Nonempty := Iff.rfl

@[grind =] theorem IsTree.isLeaf_iff (hG : G.IsTree) {o v : V} :
    hG.IsLeaf o v ↔ ∀ w : V, ¬hG.IsChild o v w := by
  rw [hG.isLeaf_def, Set.eq_empty_iff_forall_notMem]; rfl

@[grind =] theorem IsTree.isInternal_iff (hG : G.IsTree) {o v : V} :
    hG.IsInternal o v ↔ ∃ w : V, hG.IsChild o v w := Iff.rfl

/-- Every vertex in a rooted tree is either a rooted leaf or an internal vertex. -/
theorem IsTree.isLeaf_or_isInternal (hG : G.IsTree) (o v : V) :
    hG.IsLeaf o v ∨ hG.IsInternal o v := Set.eq_empty_or_nonempty (hG.children o v)

/-- Being non-leaf in `(G, o)` is equivalent to being internal in `(G, o)`. -/
@[simp] theorem IsTree.not_isLeaf_iff_isInternal (hG : G.IsTree) {o v : V} :
    ¬hG.IsLeaf o v ↔ hG.IsInternal o v := by
  rw [hG.isLeaf_def, hG.isInternal_def]; exact Set.ne_empty_iff_nonempty

/-- The height of a finite rooted tree `(G, o)`, defined as the maximum geodesic depth from `o`. -/
noncomputable def IsTree.height [Finite V] (hG : G.IsTree) (o : V) : ℕ :=
  (@Finset.univ V (Fintype.ofFinite V)).sup fun v ↦ (hG.uniquePath o v).length

/-- On a `Fintype`, the height of `(G, o)` equals `Finset.univ.sup (G.vertexLength o)`. -/
theorem IsTree.height_def [Fintype V] (hG : G.IsTree) (o : V) :
    hG.height o = Finset.univ.sup (G.vertexLength o) := by
  unfold IsTree.height; refine le_antisymm (Finset.sup_le fun v _ ↦ ?_) (Finset.sup_le fun v _ ↦ ?_)
  · rw [hG.uniquePath_length_eq_dist, ← vertexLength_def]; exact Finset.le_sup (Finset.mem_univ v)
  · have hle := Finset.le_sup (f := fun w ↦ (hG.uniquePath o w).length)
      (@Finset.mem_univ V (Fintype.ofFinite V) v)
    rwa [hG.uniquePath_length_eq_dist, ← vertexLength_def] at hle

/-- Every vertex in a finite rooted tree has depth at most `hG.height o`. -/
theorem IsTree.vertexLength_le_height [Finite V] (hG : G.IsTree) (o v : V) :
    G.vertexLength o v ≤ hG.height o := by
  have := Fintype.ofFinite V; rw [hG.height_def]; exact Finset.le_sup (Finset.mem_univ v)

theorem IsTree.height_le_iff [Finite V] (hG : G.IsTree) {o : V} {n : ℕ} :
    hG.height o ≤ n ↔ ∀ v : V, G.vertexLength o v ≤ n := by
  have := Fintype.ofFinite V; rw [hG.height_def, Finset.sup_le_iff]
  exact ⟨fun h v ↦ h v (Finset.mem_univ v), fun h v _ ↦ h v⟩

/-- A finite rooted tree has height `0` iff every vertex equals the root `o`. -/
@[simp] theorem IsTree.height_eq_zero_iff [Finite V] (hG : G.IsTree) {o : V} :
    hG.height o = 0 ↔ ∀ v : V, v = o := by
  rw [← Nat.le_zero, hG.height_le_iff]; simp_rw [Nat.le_zero, hG.vertexLength_eq_zero_iff]

/-- Some vertex of a finite rooted tree attains depth equal to `hG.height o`. -/
theorem IsTree.exists_vertexLength_eq_height [Finite V] (hG : G.IsTree) (o : V) :
    ∃ v : V, G.vertexLength o v = hG.height o := by
  have := Fintype.ofFinite V; rw [hG.height_def]
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup .univ ⟨o, Finset.mem_univ o⟩ (G.vertexLength o)
  exact ⟨v, hv.symm⟩

/-- The sector subtree at `u` in `(G, o)`, defined as `G.induce (hG.sector o u)`. -/
def IsTree.sectorGraph (hG : G.IsTree) (o u : V) : SimpleGraph (hG.sector o u) := G.induce _

/-- The canonical root `⟨u, ...⟩` of `hG.sectorGraph o u`. -/
def IsTree.sectorRoot (hG : G.IsTree) (o u : V) : hG.sector o u := ⟨u, hG.self_mem_sector o u⟩

theorem IsTree.sectorGraph_def (hG : G.IsTree) (o u : V) :
    hG.sectorGraph o u = G.induce (hG.sector o u) := rfl

theorem IsTree.sectorRoot_def (hG : G.IsTree) (o u : V) :
    hG.sectorRoot o u = ⟨u, hG.self_mem_sector o u⟩ := rfl

@[simp, grind =] theorem IsTree.coe_sectorRoot (hG : G.IsTree) (o u : V) :
    (hG.sectorRoot o u : V) = u := rfl

@[simp, grind =] theorem IsTree.sectorGraph_adj (hG : G.IsTree) {o u : V} {x y : hG.sector o u} :
    (hG.sectorGraph o u).Adj x y ↔ G.Adj x.val y.val := Iff.rfl

private theorem length_walk_induce {s : Set V} {a b : V} (w : G.Walk a b)
    (hw : ∀ x ∈ w.support, x ∈ s) : (w.induce s hw).length = w.length := by
  induction w with | nil => rfl | cons _ _ ih => simp [ih]

private theorem IsTree.mem_sector_of_mem_uniquePath_root (hG : G.IsTree) {o u x w : V}
    (hx : x ∈ hG.sector o u) (hw : w ∈ (hG.uniquePath u x).support) : w ∈ hG.sector o u := by
  have how : w ∈ (hG.uniquePath o x).support :=
    hG.uniquePath_append_of_mem_support hx ▸ (Walk.mem_support_append_iff _ _).mpr (Or.inr hw)
  have hux := hG.dist_add_dist_eq_of_mem_uniquePath_support hw
  have hox := hG.dist_add_dist_eq_of_mem_uniquePath_support how
  have hou := hG.isAncestor_iff_dist_add_dist_eq.mp hx
  rw [hG.mem_sector_iff, hG.isAncestor_iff_dist_add_dist_eq]; omega

/-- Every sector `hG.sector o u` is geodesically convex in `G`. -/
theorem IsTree.mem_sector_of_mem_uniquePath (hG : G.IsTree) {o u x y w : V}
    (hx : x ∈ hG.sector o u) (hy : y ∈ hG.sector o u) (hw : w ∈ (hG.uniquePath x y).support) :
    w ∈ hG.sector o u := by
  classical
  let q : G.Walk x y := (hG.uniquePath x u).append (hG.uniquePath u y)
  have hbp := q.support_bypass_subset_support ((hG.uniquePath_eq_of_isPath q.bypass_isPath) ▸ hw)
  rcases (Walk.mem_support_append_iff _ _).mp hbp with hwx | hwy
  · rw [← hG.uniquePath_reverse u x, Walk.support_reverse, List.mem_reverse] at hwx
    exact hG.mem_sector_of_mem_uniquePath_root hx hwx
  · exact hG.mem_sector_of_mem_uniquePath_root hy hwy

/-- The induced sector subgraph `hG.sectorGraph o u` is a tree. -/
theorem IsTree.isTree_sectorGraph (hG : G.IsTree) (o u : V) : (hG.sectorGraph o u).IsTree := by
  have : Nonempty (hG.sector o u) := ⟨hG.sectorRoot o u⟩
  exact ⟨⟨fun x y ↦ ⟨(hG.uniquePath x.val y.val).induce (hG.sector o u) fun _ hw ↦
    hG.mem_sector_of_mem_uniquePath x.property y.property hw⟩⟩,
    hG.isAcyclic.comap (Embedding.induce _).toHom Subtype.val_injective⟩

/-- Graph distance in `hG.sectorGraph o u` equals the ambient graph distance in `G`. -/
@[simp] theorem IsTree.dist_sectorGraph (hG : G.IsTree) (o u : V) (x y : hG.sector o u) :
    (hG.sectorGraph o u).dist x y = G.dist x.val y.val := by
  refine le_antisymm ?_ ?_
  · let p := (hG.uniquePath x.val y.val).induce _ fun _ ↦ hG.mem_sector_of_mem_uniquePath
      x.property y.property
    exact ((length_walk_induce _ _).trans (hG.uniquePath_length_eq_dist x.val y.val)) ▸ dist_le p
  · obtain ⟨q, hq⟩ := (hG.isTree_sectorGraph o u).connected.exists_walk_length_eq_dist x y
    have hlen : (q.map (⟨Subtype.val, fun h ↦ h⟩ : hG.sectorGraph o u →g G)).length = q.length :=
      q.length_map _
    rw [← hq, ← hlen]; exact dist_le _

/-- Vertex length in `hG.sectorGraph o u` from `sectorRoot o u` equals `G.vertexLength u x.1`. -/
@[simp] theorem IsTree.vertexLength_sectorGraph (hG : G.IsTree) (o u : V) (x : hG.sector o u) :
    (hG.sectorGraph o u).vertexLength (hG.sectorRoot o u) x = G.vertexLength u x.val := by
  rw [vertexLength_def, vertexLength_def, hG.dist_sectorGraph, hG.coe_sectorRoot]

/-- Ancestor relation in `(sectorGraph o u, sectorRoot o u)` coincides with that in `(G, o)`. -/
@[simp] theorem IsTree.isAncestor_sectorGraph_iff (hG : G.IsTree) {o u : V} {x y : hG.sector o u} :
    (hG.isTree_sectorGraph o u).IsAncestor (hG.sectorRoot o u) x y ↔
        hG.IsAncestor o x.val y.val := by
  rw [(hG.isTree_sectorGraph o u).isAncestor_iff_dist_add_dist_eq,
    hG.isAncestor_iff_dist_add_dist_eq]; simp only [hG.dist_sectorGraph, hG.coe_sectorRoot]
  have hx := hG.isAncestor_iff_dist_add_dist_eq.mp x.property
  have hy := hG.isAncestor_iff_dist_add_dist_eq.mp y.property; omega

/-- Sector membership in `(sectorGraph o u, sectorRoot o u)` coincides with that in `(G, o)`. -/
theorem IsTree.sector_sectorGraph_iff (hG : G.IsTree) {o u : V} {x y : hG.sector o u} :
    y ∈ (hG.isTree_sectorGraph o u).sector (hG.sectorRoot o u) x ↔ y.val ∈ hG.sector o x.val :=
  hG.isAncestor_sectorGraph_iff

/-- Child relation in `(sectorGraph o u, sectorRoot o u)` coincides with that in `(G, o)`. -/
@[simp] theorem IsTree.isChild_sectorGraph_iff (hG : G.IsTree) {o u : V} {x y : hG.sector o u} :
    (hG.isTree_sectorGraph o u).IsChild (hG.sectorRoot o u) x y ↔ hG.IsChild o x.val y.val := by
  rw [(hG.isTree_sectorGraph o u).isChild_def, hG.isChild_def, hG.sectorGraph_adj,
    hG.isAncestor_sectorGraph_iff]

/-- Rooted-leaf status in `(sectorGraph o u, sectorRoot o u)` coincides with that in `(G, o)`. -/
@[simp] theorem IsTree.isLeaf_sectorGraph_iff (hG : G.IsTree) {o u : V} {x : hG.sector o u} :
    (hG.isTree_sectorGraph o u).IsLeaf (hG.sectorRoot o u) x ↔ hG.IsLeaf o x.val := by
  rw [(hG.isTree_sectorGraph o u).isLeaf_iff, hG.isLeaf_iff]
  exact ⟨fun h w hw ↦ h ⟨w, hG.isAncestor_trans x.property hw.isAncestor⟩
    (hG.isChild_sectorGraph_iff.mpr hw), fun h y hy ↦ h y.val (hG.isChild_sectorGraph_iff.mp hy)⟩

/-- Internal status in `(sectorGraph o u, sectorRoot o u)` coincides with that in `(G, o)`. -/
@[simp] theorem IsTree.isInternal_sectorGraph_iff (hG : G.IsTree) {o u : V} {x : hG.sector o u} :
    (hG.isTree_sectorGraph o u).IsInternal (hG.sectorRoot o u) x ↔ hG.IsInternal o x.val := by
  rw [← (hG.isTree_sectorGraph o u).not_isLeaf_iff_isInternal, ← hG.not_isLeaf_iff_isInternal,
    hG.isLeaf_sectorGraph_iff]

/-- Non-root sector subtrees of a finite rooted tree have strictly smaller height than `(G, o)`. -/
theorem IsTree.height_sectorGraph_lt [Finite V] (hG : G.IsTree) {o u : V} (hu : u ≠ o) :
    (hG.isTree_sectorGraph o u).height (hG.sectorRoot o u) < hG.height o := by
  obtain ⟨x, hx⟩ := (hG.isTree_sectorGraph o u).exists_vertexLength_eq_height (hG.sectorRoot o u)
  have hadd : G.dist o u + G.dist u x.val = G.dist o x.val :=
      hG.isAncestor_iff_dist_add_dist_eq.mp x.property
  rw [hG.vertexLength_sectorGraph, vertexLength_def] at hx
  have hpos := hG.vertexLength_pos_of_ne hu; have hle := hG.vertexLength_le_height o x.val
  rw [vertexLength_def] at hpos hle; omega

/-- Non-root sector subtrees of a finite rooted tree have strictly fewer vertices than `G`. -/
theorem IsTree.sectorGraph_card_lt [Fintype V] (hG : G.IsTree) {o u : V}
    [Fintype (hG.sector o u)] (hu : u ≠ o) :
    Fintype.card (hG.sector o u) < Fintype.card V := by
  refine Fintype.card_lt_of_injective_of_notMem (b := o) Subtype.val Subtype.val_injective ?_
  rintro ⟨⟨_, hx⟩, hxo⟩
  exact hu (hG.isAncestor_root_iff.mp (hxo ▸ hx))

/-- The first-level vertex set `hG.children o o` of `(G, o)`. -/
def IsTree.firstLevel (hG : G.IsTree) (o : V) : Set V := hG.children o o

/-- First-level children of `(G, o)` that are rooted leaves. -/
def IsTree.firstLevelLeaves (hG : G.IsTree) (o : V) : Set V :=
  {u | hG.IsChild o o u ∧ hG.IsLeaf o u}

/-- First-level children of `(G, o)` that are internal vertices. -/
def IsTree.firstLevelInternal (hG : G.IsTree) (o : V) : Set V :=
  {u | hG.IsChild o o u ∧ hG.IsInternal o u}

theorem IsTree.firstLevel_def (hG : G.IsTree) (o : V) : hG.firstLevel o = hG.children o o := rfl

theorem IsTree.firstLevelLeaves_def (hG : G.IsTree) (o : V) :
    hG.firstLevelLeaves o = {u | hG.IsChild o o u ∧ hG.IsLeaf o u} := rfl

theorem IsTree.firstLevelInternal_def (hG : G.IsTree) (o : V) :
    hG.firstLevelInternal o = {u | hG.IsChild o o u ∧ hG.IsInternal o u} := rfl

@[simp, grind =] theorem IsTree.mem_firstLevel_iff (hG : G.IsTree) {o u : V} :
    u ∈ hG.firstLevel o ↔ hG.IsChild o o u := Iff.rfl

@[simp, grind =] theorem IsTree.mem_firstLevelLeaves_iff (hG : G.IsTree) {o u : V} :
    u ∈ hG.firstLevelLeaves o ↔ hG.IsChild o o u ∧ hG.IsLeaf o u := Iff.rfl

@[simp, grind =] theorem IsTree.mem_firstLevelInternal_iff (hG : G.IsTree) {o u : V} :
    u ∈ hG.firstLevelInternal o ↔ hG.IsChild o o u ∧ hG.IsInternal o u := Iff.rfl

theorem IsTree.firstLevelLeaves_union_firstLevelInternal (hG : G.IsTree) (o : V) :
    hG.firstLevelLeaves o ∪ hG.firstLevelInternal o = hG.firstLevel o := by
  ext u; simp only [Set.mem_union, hG.mem_firstLevelLeaves_iff, hG.mem_firstLevelInternal_iff,
    hG.mem_firstLevel_iff, ← and_or_left]; exact and_iff_left (hG.isLeaf_or_isInternal o u)

theorem IsTree.disjoint_firstLevelLeaves_firstLevelInternal (hG : G.IsTree) (o : V) :
    Disjoint (hG.firstLevelLeaves o) (hG.firstLevelInternal o) :=
  Set.disjoint_left.mpr fun _ ⟨_, hl⟩ ⟨_, hi⟩ ↦ (hG.not_isLeaf_iff_isInternal.mpr hi) hl
end SectorAndHeight

/-! ### 2. Rooted Tree Homomorphisms -/

/-- A homomorphism between rooted trees `(G, o)` and `(H, o')` preserving root and child edges. -/
structure RootedTreeHom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (o : V) (hH : H.IsTree) (o' : W) where
  /-- Underlying vertex map of a rooted tree homomorphism. -/
  toFun : V → W
  /-- Preservation of the distinguished root. -/
  map_root' : toFun o = o'
  /-- Preservation of parent-to-child directed edges. -/
  map_isChild' : ∀ {u v : V}, hG.IsChild o u v → hH.IsChild o' (toFun u) (toFun v)

namespace RootedTreeHom
section Basic
variable {V W U : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
  {hG : G.IsTree} {o : V} {hH : H.IsTree} {o' : W} {hK : K.IsTree} {o'' : U}

/-- `FunLike` instance coercing a `RootedTreeHom` to `V → W`. -/
instance : FunLike (RootedTreeHom hG o hH o') V W :=
  ⟨fun f ↦ f.toFun, fun f g h ↦ by cases f; cases g; congr⟩

@[simp] theorem coe_mk (f : V → W) (h₁ : f o = o')
    (h₂ : ∀ {u v : V}, hG.IsChild o u v → hH.IsChild o' (f u) (f v)) :
    ⇑(RootedTreeHom.mk f h₁ h₂ : RootedTreeHom hG o hH o') = f := rfl

@[ext] theorem ext {f g : RootedTreeHom hG o hH o'} (h : ∀ v : V, f v = g v) : f = g :=
  DFunLike.ext f g h

@[simp] theorem map_root (f : RootedTreeHom hG o hH o') : f o = o' := f.map_root'

theorem map_isChild (f : RootedTreeHom hG o hH o') {u v : V} (h : hG.IsChild o u v) :
    hH.IsChild o' (f u) (f v) := f.map_isChild' h

/-- The identity homomorphism of a rooted tree `(G, o)`. -/
def id (hG : G.IsTree) (o : V) : RootedTreeHom hG o hG o := ⟨fun v ↦ v, rfl, fun h ↦ h⟩

@[simp, grind =] theorem id_apply (hG : G.IsTree) (o v : V) : RootedTreeHom.id hG o v = v := rfl

/-- Composition of rooted tree homomorphisms. -/
def comp (g : RootedTreeHom hH o' hK o'') (f : RootedTreeHom hG o hH o') :
    RootedTreeHom hG o hK o'' :=
  ⟨fun v ↦ g (f v), by rw [f.map_root, g.map_root], fun h ↦ g.map_isChild (f.map_isChild h)⟩

@[simp, grind =] theorem comp_apply (g : RootedTreeHom hH o' hK o'')
    (f : RootedTreeHom hG o hH o') (v : V) : g.comp f v = g (f v) := rfl

@[simp] theorem comp_id (f : RootedTreeHom hG o hH o') : f.comp (id hG o) = f := ext fun _ ↦ rfl

@[simp] theorem id_comp (f : RootedTreeHom hG o hH o') : (id hH o').comp f = f := ext fun _ ↦ rfl

/-- Every rooted tree homomorphism preserves graph adjacency. -/
theorem map_adj (f : RootedTreeHom hG o hH o') {u v : V} (h : G.Adj u v) : H.Adj (f u) (f v) :=
  ((hG.adj_iff_isChild_or_isChild (o := o)).mp h).elim
    (fun huv ↦ (f.map_isChild huv).adj) (fun hvu ↦ (f.map_isChild hvu).adj.symm)

/-- Underlying `SimpleGraph.Hom` of a rooted tree homomorphism. -/
def toGraphHom (f : RootedTreeHom hG o hH o') : G →g H := ⟨f, fun h ↦ f.map_adj h⟩

@[simp] theorem coe_toGraphHom (f : RootedTreeHom hG o hH o') : ⇑f.toGraphHom = ⇑f := rfl

/-- Every rooted tree homomorphism preserves vertex length (root distance) exactly. -/
@[simp] theorem map_vertexLength (f : RootedTreeHom hG o hH o') (v : V) :
    H.vertexLength o' (f v) = G.vertexLength o v := by
  suffices ∀ n (w : V), G.vertexLength o w = n → H.vertexLength o' (f w) = n from
    this (G.vertexLength o v) v rfl
  intro n; induction n with
  | zero => intro w hw; rw [hG.vertexLength_eq_zero_iff.mp hw, f.map_root, vertexLength_self]
  | succ n ih =>
    intro w hw; have hw_ne : w ≠ o := by rintro rfl; rw [vertexLength_self] at hw; omega
    have hlen : G.vertexLength o (hG.treeParent o w) = n := by
      have := hG.vertexLength_treeParent_add_one hw_ne; omega
    rw [(f.map_isChild (hG.isChild_treeParent hw_ne)).vertexLength_eq, ih _ hlen]

/-- Non-root vertices are never mapped to the target root by a rooted tree homomorphism. -/
theorem map_ne_root_of_ne_root (f : RootedTreeHom hG o hH o') {v : V} (hv : v ≠ o) : f v ≠ o' := by
  intro hfv; have hpos := hG.vertexLength_pos_of_ne hv
  rw [← f.map_vertexLength v, hfv, vertexLength_self] at hpos; omega

/-- Rooted tree homomorphisms commute with `treeParent`. -/
theorem map_treeParent (f : RootedTreeHom hG o hH o') (v : V) :
    f (hG.treeParent o v) = hH.treeParent o' (f v) := by
  by_cases hv : v = o
  · subst hv; rw [hG.treeParent_root, f.map_root, hH.treeParent_root]
  · exact (hH.isAncestor_treeParent_of_isChild (f.map_isChild (hG.isChild_treeParent hv))).symm

/-- Every rooted tree homomorphism preserves the ancestor order. -/
theorem map_isAncestor (f : RootedTreeHom hG o hH o') {u v : V} (h : hG.IsAncestor o u v) :
    hH.IsAncestor o' (f u) (f v) := by
  have hadd := hG.isAncestor_iff_dist_add_dist_eq.mp h
  have hle : H.dist (f u) (f v) ≤ G.dist u v :=
    ((Walk.length_map _ _).trans (hG.uniquePath_length_eq_dist u v)) ▸
      dist_le ((hG.uniquePath u v).map f.toGraphHom)
  have htri : H.dist o' (f v) ≤ H.dist o' (f u) + H.dist (f u) (f v) := hH.connected.dist_triangle
  have hou : H.dist o' (f u) = G.dist o u := f.map_vertexLength u
  have hov : H.dist o' (f v) = G.dist o v := f.map_vertexLength v
  rw [hH.isAncestor_iff_dist_add_dist_eq]; omega

/-- Every rooted tree homomorphism maps `sector o u` into `sector o' (f u)`. -/
theorem map_mem_sector (f : RootedTreeHom hG o hH o') {u v : V} (h : v ∈ hG.sector o u) :
    f v ∈ hH.sector o' (f u) := f.map_isAncestor h

/-- Every rooted tree homomorphism preserves internal vertices. -/
theorem map_isInternal (f : RootedTreeHom hG o hH o') {v : V} (h : hG.IsInternal o v) :
    hH.IsInternal o' (f v) := let ⟨w, hw⟩ := h; ⟨f w, f.map_isChild hw⟩

/-- Every injective rooted tree homomorphism reflects graph adjacency. -/
theorem map_adj_iff_of_injective (f : RootedTreeHom hG o hH o') (hf : Function.Injective f)
    {u v : V} : H.Adj (f u) (f v) ↔ G.Adj u v := by
  refine ⟨fun hadj ↦ ?_, f.map_adj⟩
  rcases (hH.adj_iff_isChild_or_isChild (o := o')).mp hadj with huv | hvu
  · have hpar := hG.isChild_treeParent (v := v) fun hv ↦ huv.ne_root (hv ▸ f.map_root)
    exact (hf (huv.unique_parent (f.map_isChild hpar)) ▸ hpar).adj
  · have hpar := hG.isChild_treeParent (v := u) fun hu ↦ hvu.ne_root (hu ▸ f.map_root)
    exact (hf (hvu.unique_parent (f.map_isChild hpar)) ▸ hpar).adj.symm

/-- Any surjective rooted tree homomorphism restricts to a surjection on first-level children. -/
theorem surjective_firstLevel_of_surjective (f : RootedTreeHom hG o hH o')
    (hf : Function.Surjective f) :
    Function.Surjective fun u : hG.children o o ↦
      (⟨f u.val, by simpa using f.map_isChild u.property⟩ : hH.children o' o') := by
  rintro ⟨v, hv⟩
  obtain ⟨u, rfl⟩ := hf v
  have hu_ne : u ≠ o := fun h ↦ hv.ne_root (h ▸ f.map_root)
  have hpar := hG.isChild_treeParent hu_ne
  have hpo : hG.treeParent o u = o := by
    by_contra hne
    exact f.map_ne_root_of_ne_root hne ((f.map_isChild hpar).unique_parent hv)
  rw [hpo] at hpar
  exact ⟨⟨u, hpar⟩, Subtype.ext rfl⟩

/-- Restriction of a rooted tree homomorphism `f` to the sector subtree at `u`. -/
def restrictSector (f : RootedTreeHom hG o hH o') (u : V) :
    RootedTreeHom (hG.isTree_sectorGraph o u) (hG.sectorRoot o u)
      (hH.isTree_sectorGraph o' (f u)) (hH.sectorRoot o' (f u)) :=
  ⟨fun x ↦ ⟨f x.val, f.map_mem_sector x.property⟩, Subtype.ext rfl,
    fun h ↦ hH.isChild_sectorGraph_iff.mpr (f.map_isChild (hG.isChild_sectorGraph_iff.mp h))⟩

@[simp, grind =] theorem restrictSector_apply (f : RootedTreeHom hG o hH o') (u : V)
    (x : hG.sector o u) : f.restrictSector u x = ⟨f x.val, f.map_mem_sector x.property⟩ := rfl

@[simp] theorem restrictSector_id (hG : G.IsTree) (o u : V) :
    (RootedTreeHom.id hG o).restrictSector u =
      RootedTreeHom.id (hG.isTree_sectorGraph o u) (hG.sectorRoot o u) :=
  ext fun _ ↦ Subtype.ext rfl

@[simp] theorem restrictSector_comp (g : RootedTreeHom hH o' hK o'')
    (f : RootedTreeHom hG o hH o') (u : V) :
    (g.comp f).restrictSector u = (g.restrictSector (f u)).comp (f.restrictSector u) :=
  ext fun _ ↦ Subtype.ext rfl

section FirstLevelGluing
variable (f₁ : hG.children o o → hH.children o' o')
  (fSec : ∀ u : hG.children o o,
    RootedTreeHom (hG.isTree_sectorGraph o u.val) (hG.sectorRoot o u.val)
      (hH.isTree_sectorGraph o' (f₁ u).val) (hH.sectorRoot o' (f₁ u).val))

/-- Underlying vertex map of `RootedTreeHom.mkFirstLevel`. -/
noncomputable def mkFirstLevelFun (v : V) : W := by
  classical exact if hv : v = o then o' else
    let p := (hG.sigmaChildrenSectorEquiv o o).symm ⟨v, hG.isAncestor_root o v, hv⟩
    (fSec p.1 p.2).val

theorem mkFirstLevelFun_apply_sector (u : hG.children o o) (x : hG.sector o u.val) :
    mkFirstLevelFun f₁ fSec x.val = (fSec u x).val := by
  have hx_ne : x.val ≠ o := fun hxo ↦ by
    have hlen := hG.vertexLength_le_of_isAncestor x.property
    rw [hxo, vertexLength_self, u.property.vertexLength_eq] at hlen; omega
  simp only [mkFirstLevelFun, hx_ne, ↓reduceDIte]
  have hsigma (p : Σ c : hG.children o o, hG.sector o c.val) (hp1 : p.1 = u) (hp2 : p.2.val =
      x.val) :
      (fSec p.1 p.2).val = (fSec u x).val := by
    rcases p with ⟨u', x'⟩; dsimp only at hp1 hp2; subst hp1
    exact congrArg Subtype.val (congrArg (fSec u') (Subtype.ext hp2))
  exact hsigma _ (Subtype.ext
      (hG.sigmaChildrenSectorEquiv_symm_fst_val_eq o o _ u.property x.property))
    (hG.sigmaChildrenSectorEquiv_symm_snd_val o o _)

/-- First-level gluing constructor assembling a `RootedTreeHom` from `f₁` and sector maps `fSec`. -/
noncomputable def mkFirstLevel : RootedTreeHom hG o hH o' where
  toFun := mkFirstLevelFun f₁ fSec
  map_root' := by simp [mkFirstLevelFun]
  map_isChild' {w v} hwv := by
    by_cases hwo : w = o
    · subst w; let u : hG.children o o := ⟨v, hwv⟩
      have hroot : mkFirstLevelFun f₁ fSec o = o' := by simp [mkFirstLevelFun]
      have hv : mkFirstLevelFun f₁ fSec v = (fSec u (hG.sectorRoot o u.val)).val :=
        mkFirstLevelFun_apply_sector f₁ fSec u (hG.sectorRoot o u.val)
      rw [hroot, hv, (fSec u).map_root]; exact (f₁ u).property
    · let pw := (hG.sigmaChildrenSectorEquiv o o).symm ⟨w, hG.isAncestor_root o w, hwo⟩
      have hpw : pw.2.val = w := hG.sigmaChildrenSectorEquiv_symm_snd_val o o _
      have hw_s : w ∈ hG.sector o pw.1.val := hpw ▸ pw.2.property
      have hv_s : v ∈ hG.sector o pw.1.val := hG.isAncestor_trans hw_s hwv.isAncestor
      rw [mkFirstLevelFun_apply_sector f₁ fSec pw.1 ⟨w, hw_s⟩,
        mkFirstLevelFun_apply_sector f₁ fSec pw.1 ⟨v, hv_s⟩]
      exact hH.isChild_sectorGraph_iff.mp
        ((fSec pw.1).map_isChild (hG.isChild_sectorGraph_iff.mpr hwv))

@[simp, grind =] theorem mkFirstLevel_apply_sector (u : hG.children o o) (x : hG.sector o u.val) :
    mkFirstLevel f₁ fSec x.val = (fSec u x).val := mkFirstLevelFun_apply_sector f₁ fSec u x

@[simp] theorem mkFirstLevel_apply_child (u : hG.children o o) :
    mkFirstLevel f₁ fSec u.val = (f₁ u).val := by
  simpa using mkFirstLevel_apply_sector f₁ fSec u (hG.sectorRoot o u.val)
end FirstLevelGluing

/-- Two rooted tree homomorphisms are equal iff they agree on every first-level sector. -/
theorem ext_firstLevel {f g : RootedTreeHom hG o hH o'}
    (h : ∀ (u : hG.children o o) (x : hG.sector o u.val),
      (f.restrictSector u.val x : W) = (g.restrictSector u.val x : W)) : f = g := by
  ext v; by_cases hv : v = o
  · rw [hv, f.map_root, g.map_root]
  · let p := (hG.sigmaChildrenSectorEquiv o o).symm ⟨v, hG.isAncestor_root o v, hv⟩
    have hp : p.2.val = v := hG.sigmaChildrenSectorEquiv_symm_snd_val o o _
    have heq : f p.2.val = g p.2.val := h p.1 p.2; rwa [hp] at heq
end Basic
end RootedTreeHom

/-! ### 3. Rooted Tree Isomorphisms and Automorphism Groups -/

/-- A rooted tree isomorphism between `(G, o)` and `(H, o')`: `G ≃g H` sending `o` to `o'`. -/
structure TreeRootedIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (o : V) (hH : H.IsTree) (o' : W) extends toIso : G ≃g H where
  /-- Preservation of the distinguished root. -/
  map_root' : toFun o = o'

namespace TreeRootedIso
section Basic
variable {V W U : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
  {hG : G.IsTree} {o : V} {hH : H.IsTree} {o' : W} {hK : K.IsTree} {o'' : U}

theorem toIso_injective : Function.Injective (toIso : TreeRootedIso hG o hH o' → (G ≃g H))
  | ⟨_, _⟩, ⟨_, _⟩, h => by congr

/-- `FunLike` instance coercing a `TreeRootedIso` to `V → W`. -/
instance : FunLike (TreeRootedIso hG o hH o') V W :=
  ⟨fun e ↦ e.toIso, DFunLike.coe_injective.comp toIso_injective⟩

/-- `EquivLike` instance on `TreeRootedIso`. -/
instance : EquivLike (TreeRootedIso hG o hH o') V W :=
  ⟨fun e ↦ e.toIso, fun e ↦ e.toIso.symm, fun e ↦ e.left_inv, fun e ↦ e.right_inv,
    fun _ _ hf _ ↦ DFunLike.ext' hf⟩

@[simp] theorem coe_toIso (e : TreeRootedIso hG o hH o') : ⇑e.toIso = ⇑e := rfl

@[simp] theorem coe_mk (e : G ≃g H) (h : e o = o') :
    ⇑(TreeRootedIso.mk e h : TreeRootedIso hG o hH o') = ⇑e := rfl

@[ext] theorem ext {e₁ e₂ : TreeRootedIso hG o hH o'} (h : ∀ v : V, e₁ v = e₂ v) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp] theorem map_root (e : TreeRootedIso hG o hH o') : e o = o' := e.map_root'

@[simp] theorem map_adj_iff (e : TreeRootedIso hG o hH o') {u v : V} :
    H.Adj (e u) (e v) ↔ G.Adj u v := e.toIso.map_rel_iff

theorem map_dist (e : TreeRootedIso hG o hH o') (u v : V) : H.dist (e u) (e v) = G.dist u v :=
  SimpleGraph.Iso.dist_eq e.toIso u v

@[simp] theorem map_vertexLength (e : TreeRootedIso hG o hH o') (v : V) :
    H.vertexLength o' (e v) = G.vertexLength o v := by
  have hd := e.map_dist o v; rw [e.map_root] at hd; exact hd

@[simp] theorem map_isAncestor_iff (e : TreeRootedIso hG o hH o') {u v : V} :
    hH.IsAncestor o' (e u) (e v) ↔ hG.IsAncestor o u v := by
  have hd : ∀ x : V, H.dist o' (e x) = G.dist o x := e.map_vertexLength
  rw [hH.isAncestor_iff_dist_add_dist_eq, hG.isAncestor_iff_dist_add_dist_eq, hd u, hd v,
    e.map_dist]

@[simp] theorem map_isChild_iff (e : TreeRootedIso hG o hH o') {u v : V} :
    hH.IsChild o' (e u) (e v) ↔ hG.IsChild o u v := by
  rw [hH.isChild_def, hG.isChild_def, e.map_adj_iff, e.map_isAncestor_iff]

/-- Underlying `RootedTreeHom` of a `TreeRootedIso`. -/
def toHom (e : TreeRootedIso hG o hH o') : RootedTreeHom hG o hH o' :=
  ⟨e, e.map_root, fun h ↦ e.map_isChild_iff.mpr h⟩

@[simp] theorem coe_toHom (e : TreeRootedIso hG o hH o') : ⇑e.toHom = ⇑e := rfl

theorem ext_firstLevel {e₁ e₂ : TreeRootedIso hG o hH o'}
    (h : ∀ (u : hG.children o o) (x : hG.sector o u.val), e₁ x.val = e₂ x.val) : e₁ = e₂ :=
  ext fun v ↦ DFunLike.congr_fun (RootedTreeHom.ext_firstLevel (f := e₁.toHom) (g := e₂.toHom) h) v

/-- Construct a `TreeRootedIso` from any bijective `RootedTreeHom`. -/
noncomputable def ofBijectiveHom (f : RootedTreeHom hG o hH o') (hf : Function.Bijective f) :
    TreeRootedIso hG o hH o' :=
  ⟨⟨Equiv.ofBijective f hf, f.map_adj_iff_of_injective hf.1⟩, f.map_root⟩

@[simp, grind =] theorem ofBijectiveHom_apply (f : RootedTreeHom hG o hH o')
    (hf : Function.Bijective f) (v : V) : ofBijectiveHom f hf v = f v := rfl

/-- Equivalence between rooted tree isomorphisms and bijective rooted tree homomorphisms. -/
noncomputable def equivBijectiveHom :
    TreeRootedIso hG o hH o' ≃ {f : RootedTreeHom hG o hH o' // Function.Bijective f} :=
  ⟨fun e ↦ ⟨e.toHom, EquivLike.bijective e⟩, fun f ↦ ofBijectiveHom f.val f.property,
    fun _ ↦ ext fun _ ↦ rfl, fun _ ↦ Subtype.ext (RootedTreeHom.ext fun _ ↦ rfl)⟩

@[simp] theorem equivBijectiveHom_apply_coe (e : TreeRootedIso hG o hH o') :
    (equivBijectiveHom e).val = e.toHom := rfl

@[simp] theorem equivBijectiveHom_symm_apply
    (f : {f : RootedTreeHom hG o hH o' // Function.Bijective f}) (v : V) :
    equivBijectiveHom.symm f v = f.val v := rfl

/-- Identity rooted tree isomorphism of `(G, o)`. -/
def refl (hG : G.IsTree) (o : V) : TreeRootedIso hG o hG o := ⟨Iso.refl, rfl⟩

@[simp, grind =] theorem refl_apply (hG : G.IsTree) (o v : V) : refl hG o v = v := rfl

/-- Inverse of a rooted tree isomorphism. -/
def symm (e : TreeRootedIso hG o hH o') : TreeRootedIso hH o' hG o :=
  ⟨e.toIso.symm, e.toIso.symm_apply_eq.mpr e.map_root.symm⟩

@[simp, grind =] theorem symm_apply_apply (e : TreeRootedIso hG o hH o') (v : V) :
    e.symm (e v) = v := e.toIso.symm_apply_apply v

@[simp, grind =] theorem apply_symm_apply (e : TreeRootedIso hG o hH o') (w : W) :
    e (e.symm w) = w := e.toIso.apply_symm_apply w

@[simp] theorem symm_symm (e : TreeRootedIso hG o hH o') : e.symm.symm = e := ext fun _ ↦ rfl

@[simp] theorem symm_refl (hG : G.IsTree) (o : V) : (refl hG o).symm = refl hG o := ext fun _ ↦ rfl

/-- Transitive composition `(e₁.trans e₂) v = e₂ (e₁ v)` of rooted tree isomorphisms. -/
def trans (e₁ : TreeRootedIso hG o hH o') (e₂ : TreeRootedIso hH o' hK o'') :
    TreeRootedIso hG o hK o'' := ⟨e₁.toIso.trans e₂.toIso, by simp⟩

@[simp, grind =] theorem trans_apply (e₁ : TreeRootedIso hG o hH o')
    (e₂ : TreeRootedIso hH o' hK o'') (v : V) : e₁.trans e₂ v = e₂ (e₁ v) := rfl

@[simp] theorem refl_trans (e : TreeRootedIso hG o hH o') : (refl hG o).trans e = e :=
  ext fun _ ↦ rfl

@[simp] theorem trans_refl (e : TreeRootedIso hG o hH o') : e.trans (refl hH o') = e :=
  ext fun _ ↦ rfl

@[simp] theorem symm_trans_self (e : TreeRootedIso hG o hH o') : e.symm.trans e = refl hH o' :=
  ext e.apply_symm_apply

@[simp] theorem self_trans_symm (e : TreeRootedIso hG o hH o') : e.trans e.symm = refl hG o :=
  ext e.symm_apply_apply

@[simp] theorem map_isLeaf_iff (e : TreeRootedIso hG o hH o') {v : V} :
    hH.IsLeaf o' (e v) ↔ hG.IsLeaf o v := by
  rw [hH.isLeaf_iff, hG.isLeaf_iff]
  exact ⟨fun h w hw ↦ h (e w) (e.map_isChild_iff.mpr hw),
    fun h w hw ↦ h (e.symm w) (e.map_isChild_iff.mp (by rwa [e.apply_symm_apply]))⟩

@[simp] theorem map_isInternal_iff (e : TreeRootedIso hG o hH o') {v : V} :
    hH.IsInternal o' (e v) ↔ hG.IsInternal o v := by
  rw [← hH.not_isLeaf_iff_isInternal, ← hG.not_isLeaf_iff_isInternal, e.map_isLeaf_iff]

/-- Restriction of a rooted tree isomorphism `e` to the sector subtree at `u`. -/
def restrictSector (e : TreeRootedIso hG o hH o') (u : V) :
    TreeRootedIso (hG.isTree_sectorGraph o u) (hG.sectorRoot o u)
      (hH.isTree_sectorGraph o' (e u)) (hH.sectorRoot o' (e u)) :=
  ⟨⟨⟨fun x ↦ ⟨e x.val, e.map_isAncestor_iff.mpr x.property⟩,
    fun y ↦ ⟨e.symm y.val, e.map_isAncestor_iff.mp (by rw [e.apply_symm_apply]; exact y.property)⟩,
    fun x ↦ Subtype.ext (e.symm_apply_apply x.val), fun y ↦ Subtype.ext (e.apply_symm_apply y.val)⟩,
    e.map_adj_iff⟩, Subtype.ext rfl⟩

@[simp, grind =] theorem restrictSector_apply (e : TreeRootedIso hG o hH o') (u : V)
    (x : hG.sector o u) : e.restrictSector u x =
        ⟨e x.val, e.map_isAncestor_iff.mpr x.property⟩ := rfl

@[simp] theorem toHom_restrictSector (e : TreeRootedIso hG o hH o') (u : V) :
    (e.restrictSector u).toHom = e.toHom.restrictSector u :=
  RootedTreeHom.ext fun _ ↦ Subtype.ext rfl

@[simp] theorem restrictSector_refl (hG : G.IsTree) (o u : V) :
    (refl hG o).restrictSector u = refl (hG.isTree_sectorGraph o u) (hG.sectorRoot o u) :=
  ext fun _ ↦ Subtype.ext rfl

@[simp] theorem restrictSector_trans (e₁ : TreeRootedIso hG o hH o')
    (e₂ : TreeRootedIso hH o' hK o'') (u : V) :
    (e₁.trans e₂).restrictSector u =
      (e₁.restrictSector u).trans (e₂.restrictSector (e₁ u)) := ext fun _ ↦ Subtype.ext rfl

/-- Canonical rooted sector isomorphism induced by an equality of sector roots `u₁ = u₂`. -/
def castSector {u₁ u₂ : V} (h : u₁ = u₂) :
    TreeRootedIso (hG.isTree_sectorGraph o u₁) (hG.sectorRoot o u₁)
      (hG.isTree_sectorGraph o u₂) (hG.sectorRoot o u₂) := h ▸ refl _ _

@[simp] theorem coe_castSector_apply {u₁ u₂ : V} (h : u₁ = u₂) (x : hG.sector o u₁) :
    (castSector h x).val = x.val := by subst h; rfl

section FirstLevelGluing
variable (e₁ : hG.children o o ≃ hH.children o' o')
  (eSec : ∀ u : hG.children o o,
    TreeRootedIso (hG.isTree_sectorGraph o u.val) (hG.sectorRoot o u.val)
      (hH.isTree_sectorGraph o' (e₁ u).val) (hH.sectorRoot o' (e₁ u).val))

/-- First-level gluing constructor assembling a `TreeRootedIso` from `e₁` and sector isos `eSec`. -/
noncomputable def mkFirstLevel : TreeRootedIso hG o hH o' :=
  let F := RootedTreeHom.mkFirstLevel e₁ fun u ↦ (eSec u).toHom
  let G' := RootedTreeHom.mkFirstLevel e₁.symm fun v ↦
    ((castSector (congrArg Subtype.val (e₁.apply_symm_apply v)).symm).trans
      (eSec (e₁.symm v)).symm).toHom
  ofBijectiveHom F <| by
    have hGF : G'.comp F = .id hG o := RootedTreeHom.ext_firstLevel fun u x ↦ by
      have key (u' : hG.children o o) (hu : u' = u)
          (y : hH.sector o' (e₁ u').val) (hy : y.val =
              (eSec u x).val) : ((eSec u').symm y).val = x.val := by
        subst hu; rw [Subtype.ext hy, (eSec u').symm_apply_apply]
      change G' (F x.val) = x.val
      rw [RootedTreeHom.mkFirstLevel_apply_sector e₁ _ u x]
      change G' (eSec u x).val = x.val
      rw [RootedTreeHom.mkFirstLevel_apply_sector e₁.symm _ (e₁ u) (eSec u x)]
      exact key (e₁.symm (e₁ u)) (e₁.symm_apply_apply u) _ (coe_castSector_apply _ _)
    have hFG : F.comp G' = .id hH o' := RootedTreeHom.ext_firstLevel fun v y ↦ by
      set z := (eSec (e₁.symm v)).symm
        (castSector (congrArg Subtype.val (e₁.apply_symm_apply v)).symm y)
      change F (G' y.val) = y.val
      rw [RootedTreeHom.mkFirstLevel_apply_sector e₁.symm _ v y]
      change F z.val = y.val
      rw [RootedTreeHom.mkFirstLevel_apply_sector e₁ _ (e₁.symm v) z]
      simp [z]
    exact ⟨Function.HasLeftInverse.injective ⟨G', DFunLike.congr_fun hGF⟩,
      Function.HasRightInverse.surjective ⟨G', DFunLike.congr_fun hFG⟩⟩

@[simp, grind =] theorem mkFirstLevel_apply_sector (u : hG.children o o) (x : hG.sector o u.val) :
    mkFirstLevel e₁ eSec x.val = (eSec u x).val :=
  RootedTreeHom.mkFirstLevel_apply_sector e₁ (fun u ↦ (eSec u).toHom) u x

@[simp] theorem mkFirstLevel_apply_child (u : hG.children o o) :
    mkFirstLevel e₁ eSec u.val = (e₁ u).val :=
  RootedTreeHom.mkFirstLevel_apply_child e₁ (fun u ↦ (eSec u).toHom) u
end FirstLevelGluing

/-- Rooted tree isomorphisms preserve tree height on finite vertex types. -/
theorem height_eq [Finite V] [Finite W] (e : TreeRootedIso hG o hH o') :
    hG.height o = hH.height o' :=
  le_antisymm
    (hG.height_le_iff.mpr fun v ↦ e.map_vertexLength v ▸ hH.vertexLength_le_height o' (e v))
    (hH.height_le_iff.mpr fun w ↦
      e.symm.map_vertexLength w ▸ hG.vertexLength_le_height o (e.symm w))

/-- Finiteness of `TreeRootedIso` on a finite domain vertex type. -/
instance [Finite V] : Finite (TreeRootedIso hG o hH o') :=
  Finite.of_injective (fun e ↦ e.toEquiv) fun _ _ h ↦ ext fun v ↦ Equiv.congr_fun h v
end Basic
end TreeRootedIso

/-- The automorphism group of a rooted tree `(G, o)`. -/
abbrev RootedTreeAut {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V) :=
  TreeRootedIso hG o hG o

/-- Setoid on `hG.children o o` identifying children whose rooted sector subtrees are isomorphic. -/
def IsTree.childIsoSetoid {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V) :
    Setoid (hG.children o o) :=
  ⟨fun u v ↦ Nonempty (TreeRootedIso (hG.isTree_sectorGraph o u.val) (hG.sectorRoot o u.val)
      (hG.isTree_sectorGraph o v.val) (hG.sectorRoot o v.val)),
    ⟨fun u ↦ ⟨TreeRootedIso.refl (hG.isTree_sectorGraph o u.val) (hG.sectorRoot o u.val)⟩,
      fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩⟩

theorem IsTree.childIsoSetoid_rel_iff {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) {o : V}
    {u v : hG.children o o} :
    (hG.childIsoSetoid o) u v ↔
      Nonempty (TreeRootedIso (hG.isTree_sectorGraph o u.val) (hG.sectorRoot o u.val)
        (hG.isTree_sectorGraph o v.val) (hG.sectorRoot o v.val)) := Iff.rfl

/-- Quotient type of rooted-isomorphism classes of first-level children of `(G, o)`. -/
abbrev ChildIsoClass {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V) :=
  Quotient (hG.childIsoSetoid o)

namespace RootedTreeAut
section GroupAndWreath
variable {V : Type*} {G : SimpleGraph V} {hG : G.IsTree} {o : V}

/-- Group structure on `RootedTreeAut hG o` under composition `(g * h) v = g (h v)`. -/
instance : Group (RootedTreeAut hG o) where
  one := TreeRootedIso.refl hG o; mul g h := h.trans g; inv := TreeRootedIso.symm
  mul_assoc _ _ _ := TreeRootedIso.ext fun _ ↦ rfl
  one_mul _ := TreeRootedIso.ext fun _ ↦ rfl; mul_one _ := TreeRootedIso.ext fun _ ↦ rfl
  inv_mul_cancel g := TreeRootedIso.ext g.symm_apply_apply

@[simp, grind =] theorem one_apply (v : V) : (1 : RootedTreeAut hG o) v = v := rfl

@[simp, grind =] theorem mul_apply (g h : RootedTreeAut hG o) (v : V) : (g * h) v = g (h v) := rfl

@[simp, grind =] theorem inv_apply (g : RootedTreeAut hG o) (v : V) :
    (g⁻¹ : RootedTreeAut hG o) v = g.symm v := rfl

/-- Natural action of `RootedTreeAut hG o` on `V`. -/
instance : MulAction (RootedTreeAut hG o) V where
  smul g v := g v; one_smul _ := rfl; mul_smul _ _ _ := rfl

@[simp, grind =] theorem smul_def (g : RootedTreeAut hG o) (v : V) : g • v = g v := rfl

/-- The action of `RootedTreeAut hG o` on `V` is faithful. -/
instance : FaithfulSMul (RootedTreeAut hG o) V := ⟨fun h ↦ TreeRootedIso.ext h⟩

/-- `Fintype` instance on `RootedTreeAut hG o` when `[Fintype V]`. -/
noncomputable instance [Fintype V] : Fintype (RootedTreeAut hG o) := Fintype.ofFinite _

/-- Homomorphism restricting a rooted tree automorphism to `Equiv.Perm (hG.children o o)`. -/
def firstLevelPerm : RootedTreeAut hG o →* Equiv.Perm (hG.children o o) where
  toFun g :=
    have hc (f : RootedTreeAut hG o) (u : hG.children o o) : hG.IsChild o o (f u.val) := by
      have h := f.map_isChild_iff (u := o) (v :=
          u.val); rw [f.map_root] at h; exact h.mpr u.property
    ⟨fun u ↦ ⟨g u.val, hc g u⟩, fun u ↦ ⟨g⁻¹ u.val, hc g⁻¹ u⟩,
      fun u ↦ Subtype.ext (g.symm_apply_apply u.val), fun u ↦ Subtype.ext
          (g.apply_symm_apply u.val)⟩
  map_one' := Equiv.ext fun _ ↦ Subtype.ext rfl
  map_mul' _ _ := Equiv.ext fun _ ↦ Subtype.ext rfl

@[simp, grind =] theorem coe_firstLevelPerm_apply (g : RootedTreeAut hG o)
    (u : hG.children o o) : ((firstLevelPerm g u : hG.children o o) : V) = g u.val := rfl

@[simp, grind =] theorem coe_firstLevelPerm_symm_apply (g : RootedTreeAut hG o)
    (u : hG.children o o) : (((firstLevelPerm g).symm u : hG.children o o) : V) = g⁻¹ u.val := rfl

/-- Normal subgroup of `RootedTreeAut hG o` fixing every first-level child of `o` pointwise. -/
def firstLevelFixSubgroup (hG : G.IsTree) (o : V) : Subgroup (RootedTreeAut hG o) :=
  firstLevelPerm.ker

theorem firstLevelFixSubgroup_def (hG : G.IsTree) (o : V) :
    firstLevelFixSubgroup hG o = firstLevelPerm.ker := rfl

@[simp, grind =] theorem mem_firstLevelFixSubgroup_iff {g : RootedTreeAut hG o} :
    g ∈ firstLevelFixSubgroup hG o ↔ ∀ u : hG.children o o, g u.val = u.val := by
  rw [firstLevelFixSubgroup_def, MonoidHom.mem_ker, Equiv.Perm.ext_iff]; simp [Subtype.ext_iff]

/-- Restriction of `g : RootedTreeAut hG o` along `g u.1 = v.1` on first-level children. -/
def restrictChild (g : RootedTreeAut hG o) {u v : hG.children o o} (h : g u.val = v.val) :
    TreeRootedIso (hG.isTree_sectorGraph o u.val) (hG.sectorRoot o u.val)
      (hG.isTree_sectorGraph o v.val) (hG.sectorRoot o v.val) :=
  (g.restrictSector u.val).trans (TreeRootedIso.castSector h)

@[simp] theorem coe_restrictChild_apply (g : RootedTreeAut hG o) {u v : hG.children o o}
    (h : g u.val = v.val) (x : hG.sector o u.val) : (restrictChild g h x).val = g x.val := by
  simp [restrictChild]

/-- Direct-product decomposition of `firstLevelFixSubgroup hG o` over first-level sectors. -/
noncomputable def firstLevelFixSubgroupMulEquiv (hG : G.IsTree) (o : V) :
    firstLevelFixSubgroup hG o ≃*
      ∀ u : hG.children o o, RootedTreeAut (hG.isTree_sectorGraph o u.val) (hG.sectorRoot o u.val)
    where
  toFun g u := restrictChild g.val (mem_firstLevelFixSubgroup_iff.mp g.property u)
  invFun f := ⟨TreeRootedIso.mkFirstLevel (Equiv.refl (hG.children o o)) (fun u ↦ f u),
    mem_firstLevelFixSubgroup_iff.mpr fun u ↦
      TreeRootedIso.mkFirstLevel_apply_child (Equiv.refl _) (fun u ↦ f u) u⟩
  left_inv g := Subtype.ext <| TreeRootedIso.ext_firstLevel fun u x ↦
    (TreeRootedIso.mkFirstLevel_apply_sector (Equiv.refl (hG.children o o))
      (fun u ↦ restrictChild g.val (mem_firstLevelFixSubgroup_iff.mp g.property u)) u x).trans
      (coe_restrictChild_apply g.val _ x)
  right_inv f := funext fun u ↦ TreeRootedIso.ext fun x ↦ Subtype.ext <|
    (coe_restrictChild_apply _ _ x).trans
      (TreeRootedIso.mkFirstLevel_apply_sector (Equiv.refl (hG.children o o))
        (fun u ↦ f u) u x)
  map_mul' _ _ := funext fun _ ↦ TreeRootedIso.ext fun _ ↦ Subtype.ext (by simp)

@[simp] theorem firstLevelFixSubgroupMulEquiv_apply_coe (g : firstLevelFixSubgroup hG o)
    (u : hG.children o o) (x : hG.sector o u.val) :
    ((firstLevelFixSubgroupMulEquiv hG o g u x : hG.sector o u.val) : V) = g.val x.val :=
  coe_restrictChild_apply _ _ x

/-- Automorphisms preserve the sector-isomorphism class of each first-level child. -/
theorem quotient_mk_firstLevelPerm (g : RootedTreeAut hG o) (u : hG.children o o) :
    Quotient.mk (hG.childIsoSetoid o) (firstLevelPerm g u) =
      Quotient.mk (hG.childIsoSetoid o) u := Quotient.sound ⟨(restrictChild g rfl).symm⟩

/-- Image of `firstLevelPerm`: permutations preserving rooted sector isomorphism classes. -/
theorem range_firstLevelPerm (hG : G.IsTree) (o : V) :
    (firstLevelPerm (hG := hG) (o := o)).range =
      {σ : Equiv.Perm (hG.children o o) | ∀ u : hG.children o o,
        Nonempty (TreeRootedIso (hG.isTree_sectorGraph o u.val) (hG.sectorRoot o u.val)
          (hG.isTree_sectorGraph o (σ u).val) (hG.sectorRoot o (σ u).val))} := by
  ext σ; refine ⟨fun ⟨g, hg⟩ u ↦ hg ▸ ⟨restrictChild g rfl⟩, fun hσ ↦ ?_⟩
  exact ⟨TreeRootedIso.mkFirstLevel σ (fun u ↦ Classical.choice (hσ u)),
    Equiv.ext fun u ↦ Subtype.ext (TreeRootedIso.mkFirstLevel_apply_child σ _ u)⟩

section SwapSector
variable {p u v : V}

/-- Underlying vertex map of `RootedTreeAut.swapSector`. -/
noncomputable def swapSectorFun
    (ζ : TreeRootedIso (hG.isTree_sectorGraph o u) (hG.sectorRoot o u)
      (hG.isTree_sectorGraph o v) (hG.sectorRoot o v)) (x : V) : V := by
  classical exact if hxu : x ∈ hG.sector o u then (ζ ⟨x, hxu⟩).val
    else if hxv : x ∈ hG.sector o v then (ζ.symm ⟨x, hxv⟩).val else x

section WithHypotheses
variable (hu : hG.IsChild o p u) (hv : hG.IsChild o p v) (huv : u ≠ v)
  (ζ : TreeRootedIso (hG.isTree_sectorGraph o u) (hG.sectorRoot o u)
    (hG.isTree_sectorGraph o v) (hG.sectorRoot o v))
include hu hv huv

theorem swapSectorFun_involutive : Function.Involutive (swapSectorFun ζ) := fun x ↦ by
  have hdisj := Set.disjoint_left.mp (hG.disjoint_sector_of_isChild_ne hu hv huv)
  by_cases hxu : x ∈ hG.sector o u
  · have hyv := (ζ ⟨x, hxu⟩).property; have hyu : (ζ ⟨x, hxu⟩).val ∉ hG.sector o u :=
      fun h ↦ hdisj h hyv
    rw [show swapSectorFun ζ x = (ζ ⟨x, hxu⟩).val by simp only [swapSectorFun, hxu, ↓reduceDIte]]
    simp only [swapSectorFun, hyu, hyv, ↓reduceDIte]
    exact congrArg Subtype.val (ζ.symm_apply_apply ⟨x, hxu⟩)
  · by_cases hxv : x ∈ hG.sector o v
    · have hyu := (ζ.symm ⟨x, hxv⟩).property
      rw [show swapSectorFun ζ x = (ζ.symm ⟨x, hxv⟩).val by
        simp only [swapSectorFun, hxu, hxv, ↓reduceDIte]]
      simp only [swapSectorFun, hyu, ↓reduceDIte]
      exact congrArg Subtype.val (ζ.apply_symm_apply ⟨x, hxv⟩)
    · simp only [swapSectorFun, hxu, hxv, ↓reduceDIte]

/-- Involution in `RootedTreeAut hG o` swapping the sectors of distinct sibling vertices `u ≠ v`. -/
noncomputable def swapSector : RootedTreeAut hG o where
  toFun := swapSectorFun ζ; invFun := swapSectorFun ζ
  left_inv x := swapSectorFun_involutive hu hv huv ζ x
  right_inv x := swapSectorFun_involutive hu hv huv ζ x
  map_rel_iff' := by
    have hdisj := Set.disjoint_left.mp (hG.disjoint_sector_of_isChild_ne hu hv huv)
    have hgp : swapSectorFun ζ p = p := by
      simp only [swapSectorFun, hG.notMem_sector_of_isChild hu, hG.notMem_sector_of_isChild hv,
        ↓reduceDIte]
    have hchild {x y : V} (hxy : hG.IsChild o x y) :
        G.Adj (swapSectorFun ζ x) (swapSectorFun ζ y) := by
      by_cases hyu : y ∈ hG.sector o u
      · rcases (hG.isAncestor_iff_eq_or_isAncestor_treeParent hxy.ne_root).mp hyu with huy | hxu
        · cases huy; rw [hxy.unique_parent hu, hgp]
          simp only [swapSectorFun, hyu, ↓reduceDIte]
          exact (congrArg Subtype.val ζ.map_root).symm ▸ hv.adj
        · have hx_u : x ∈ hG.sector o u := (hG.isAncestor_treeParent_of_isChild hxy) ▸ hxu
          simp only [swapSectorFun, hx_u, hyu, ↓reduceDIte]; exact ζ.map_adj_iff.mpr hxy.adj
      · by_cases hyv : y ∈ hG.sector o v
        · rcases (hG.isAncestor_iff_eq_or_isAncestor_treeParent hxy.ne_root).mp hyv with hvy | hxv
          · cases hvy; rw [hxy.unique_parent hv, hgp]
            simp only [swapSectorFun, hyu, hyv, ↓reduceDIte]
            exact (congrArg Subtype.val ζ.symm.map_root).symm ▸ hu.adj
          · have hx_v : x ∈ hG.sector o v := (hG.isAncestor_treeParent_of_isChild hxy) ▸ hxv
            have hx_u : x ∉ hG.sector o u := fun h ↦ hdisj h hx_v
            simp only [swapSectorFun, hx_u, hx_v, hyu, hyv, ↓reduceDIte]
            exact ζ.symm.map_adj_iff.mpr hxy.adj
        · have hx_u : x ∉ hG.sector o u := fun h ↦ hyu (hG.isAncestor_trans h hxy.isAncestor)
          have hx_v : x ∉ hG.sector o v := fun h ↦ hyv (hG.isAncestor_trans h hxy.isAncestor)
          simp only [swapSectorFun, hx_u, hx_v, hyu, hyv, ↓reduceDIte]; exact hxy.adj
    have hstep : ∀ a b : V, G.Adj a b → G.Adj (swapSectorFun ζ a) (swapSectorFun ζ b) :=
      fun a b hab ↦
        ((hG.adj_iff_isChild_or_isChild (o := o)).mp hab).elim hchild (fun h ↦ (hchild h).symm)
    have hinv := swapSectorFun_involutive hu hv huv ζ
    change ∀ {a b : V}, G.Adj (swapSectorFun ζ a) (swapSectorFun ζ b) ↔ G.Adj a b
    exact fun {a b} ↦ ⟨fun h ↦ by simpa only [hinv a, hinv b] using hstep _ _ h, hstep a b⟩
  map_root' := by
    have ho_u : o ∉ hG.sector o u := fun h ↦ hu.ne_root (hG.isAncestor_root_iff.mp h)
    have ho_v : o ∉ hG.sector o v := fun h ↦ hv.ne_root (hG.isAncestor_root_iff.mp h)
    simp only [swapSectorFun, ho_u, ho_v, ↓reduceDIte]

theorem swapSector_apply_mem_left {x : V} (hx : x ∈ hG.sector o u) :
    swapSector hu hv huv ζ x = (ζ ⟨x, hx⟩).val := by
  change swapSectorFun ζ x = _; simp only [swapSectorFun, hx, ↓reduceDIte]

theorem swapSector_apply_mem_right {x : V} (hx : x ∈ hG.sector o v) :
    swapSector hu hv huv ζ x = (ζ.symm ⟨x, hx⟩).val := by
  have hx_u : x ∉ hG.sector o u := fun h ↦
    Set.disjoint_left.mp (hG.disjoint_sector_of_isChild_ne hu hv huv) h hx
  change swapSectorFun ζ x = _; simp only [swapSectorFun, hx_u, hx, ↓reduceDIte]

theorem swapSector_apply_of_notMem {x : V} (hxu : x ∉ hG.sector o u) (hxv : x ∉ hG.sector o v) :
    swapSector hu hv huv ζ x = x := by
  change swapSectorFun ζ x = x; simp only [swapSectorFun, hxu, hxv, ↓reduceDIte]

@[simp] theorem swapSector_left : swapSector hu hv huv ζ u = v :=
  (swapSector_apply_mem_left hu hv huv ζ (hG.self_mem_sector o u)).trans
    (congrArg Subtype.val ζ.map_root)

@[simp] theorem swapSector_right : swapSector hu hv huv ζ v = u :=
  (swapSector_apply_mem_right hu hv huv ζ (hG.self_mem_sector o v)).trans
    (congrArg Subtype.val ζ.symm.map_root)

@[simp] theorem swapSector_mul_self : swapSector hu hv huv ζ * swapSector hu hv huv ζ = 1 :=
  TreeRootedIso.ext (swapSectorFun_involutive hu hv huv ζ)

@[simp] theorem swapSector_inv : (swapSector hu hv huv ζ)⁻¹ = swapSector hu hv huv ζ :=
  TreeRootedIso.ext fun _ ↦ rfl

theorem swapSector_ne_one : swapSector hu hv huv ζ ≠ 1 := fun h ↦
  huv.symm <| by simpa using congrArg (fun g : RootedTreeAut hG o ↦ g u) h
end WithHypotheses
end SwapSector

section Wreath
variable (rep : ChildIsoClass hG o → hG.children o o)
  (τ : ∀ u : hG.children o o,
    TreeRootedIso (hG.isTree_sectorGraph o u.val) (hG.sectorRoot o u.val)
      (hG.isTree_sectorGraph o (rep (Quotient.mk (hG.childIsoSetoid o) u)).val)
      (hG.sectorRoot o (rep (Quotient.mk (hG.childIsoSetoid o) u)).val))

/-- Sector trivialization along a fiber element `x : {u // ⟦u⟧ = c}`. -/
def trivFiber : ∀ (c : ChildIsoClass hG o)
    (x : {u : hG.children o o // Quotient.mk (hG.childIsoSetoid o) u = c}),
    TreeRootedIso (hG.isTree_sectorGraph o x.val.val) (hG.sectorRoot o x.val.val)
      (hG.isTree_sectorGraph o (rep c).val) (hG.sectorRoot o (rep c).val)
  | _, ⟨u, rfl⟩ => τ u

/-- Permutation of the isomorphism-class fiber `{u // ⟦u⟧ = c}` induced by `g`. -/
def fiberPerm (c : ChildIsoClass hG o) (g : RootedTreeAut hG o) :
    Equiv.Perm {u : hG.children o o // Quotient.mk (hG.childIsoSetoid o) u = c} :=
  ⟨fun x ↦ ⟨firstLevelPerm g x.val, (quotient_mk_firstLevelPerm g x.val).trans x.property⟩,
    fun x ↦ ⟨(firstLevelPerm g).symm x.val, by
      have hinv : (firstLevelPerm g).symm x.val = firstLevelPerm g⁻¹ x.val := by rw [map_inv]; rfl
      rw [hinv]; exact (quotient_mk_firstLevelPerm g⁻¹ x.val).trans x.property⟩,
    fun x ↦ Subtype.ext ((firstLevelPerm g).symm_apply_apply x.val),
    fun x ↦ Subtype.ext ((firstLevelPerm g).apply_symm_apply x.val)⟩

theorem fiberPerm_symm_eq (c : ChildIsoClass hG o) (g : RootedTreeAut hG o)
    (x : {u : hG.children o o // Quotient.mk (hG.childIsoSetoid o) u = c}) :
    g ((fiberPerm c g).symm x).val.val = x.val.val :=
  congrArg Subtype.val ((firstLevelPerm g).apply_symm_apply x.val)

/-- Forward map of `wreathProdMulEquiv` at isomorphism class `c`. -/
def wreathCoord (g : RootedTreeAut hG o) (c : ChildIsoClass hG o) :
    TauCeti.WreathProduct
      (RootedTreeAut (hG.isTree_sectorGraph o (rep c).val) (hG.sectorRoot o (rep c).val))
      {u : hG.children o o // Quotient.mk (hG.childIsoSetoid o) u = c} :=
  ⟨fun x ↦ ((trivFiber rep τ c ((fiberPerm c g).symm x)).symm.trans
      (restrictChild g (fiberPerm_symm_eq c g x))).trans (trivFiber rep τ c x), fiberPerm c g⟩

theorem wreathCoord_left_apply (g : RootedTreeAut hG o) (c : ChildIsoClass hG o)
    (x : {u : hG.children o o // Quotient.mk (hG.childIsoSetoid o) u = c})
    (z : hG.sector o (rep c).val) :
    (wreathCoord rep τ g c).left x z =
      trivFiber rep τ c x (restrictChild g (fiberPerm_symm_eq c g x)
        ((trivFiber rep τ c ((fiberPerm c g).symm x)).symm z)) := rfl

section Assemble
variable (w : ∀ c : ChildIsoClass hG o, TauCeti.WreathProduct
  (RootedTreeAut (hG.isTree_sectorGraph o (rep c).val) (hG.sectorRoot o (rep c).val))
  {u : hG.children o o // Quotient.mk (hG.childIsoSetoid o) u = c})

/-- Assembled permutation of `children o o` from fiber wreath coordinates. -/
def assembleFirstLevelPerm : Equiv.Perm (hG.children o o) :=
  have hq (F : ∀ k, {u : hG.children o o // Quotient.mk (hG.childIsoSetoid o) u = k} →
      hG.children o o) {c} {x : hG.children o o}
      (hx : Quotient.mk (hG.childIsoSetoid o) x = c) : F _ ⟨x, rfl⟩ = F c ⟨x, hx⟩ := by
    subst hx; rfl
  ⟨fun u ↦ ((w (Quotient.mk (hG.childIsoSetoid o) u)).right ⟨u, rfl⟩).val,
    fun v ↦ ((w (Quotient.mk (hG.childIsoSetoid o) v)).right.symm ⟨v, rfl⟩).val,
    fun u ↦ by
      dsimp only
      set y := (w (Quotient.mk (hG.childIsoSetoid o) u)).right ⟨u, rfl⟩
      rw [hq (fun k z ↦ ((w k).right.symm z).val) y.property, Subtype.eta]
      exact congrArg Subtype.val ((w _).right.symm_apply_apply ⟨u, rfl⟩),
    fun v ↦ by
      dsimp only
      set y := (w (Quotient.mk (hG.childIsoSetoid o) v)).right.symm ⟨v, rfl⟩
      rw [hq (fun k z ↦ ((w k).right z).val) y.property, Subtype.eta]
      exact congrArg Subtype.val ((w _).right.apply_symm_apply ⟨v, rfl⟩)⟩

/-- Inverse of `wreathProdMulEquiv` gluing fiber wreath coordinates into `RootedTreeAut hG o`. -/
noncomputable def wreathAssemble : RootedTreeAut hG o :=
  TreeRootedIso.mkFirstLevel (assembleFirstLevelPerm rep w) fun u ↦
    let c := Quotient.mk (hG.childIsoSetoid o) u
    let uf : {x : hG.children o o // Quotient.mk (hG.childIsoSetoid o) x = c} := ⟨u, rfl⟩
    let yf := (w c).right uf
    ((trivFiber rep τ c uf).trans ((w c).left yf)).trans (trivFiber rep τ c yf).symm

theorem wreathAssemble_apply_sector (c : ChildIsoClass hG o)
    (u x : {y : hG.children o o // Quotient.mk (hG.childIsoSetoid o) y = c})
    (hux : (w c).right u = x) (z1 : hG.sector o u.val.val) :
    wreathAssemble rep τ w z1.val =
      ((trivFiber rep τ c x).symm ((w c).left x (trivFiber rep τ c u z1))).val := by
  rw [wreathAssemble, TreeRootedIso.mkFirstLevel_apply_sector]
  rcases u with ⟨u0, rfl⟩; subst hux; rfl
end Assemble

/-- **Jordan wreath-product decomposition of rooted tree automorphisms.** -/
noncomputable def wreathProdMulEquiv :
    RootedTreeAut hG o ≃*
      ∀ c : ChildIsoClass hG o,
        TauCeti.WreathProduct
          (RootedTreeAut (hG.isTree_sectorGraph o (rep c).val) (hG.sectorRoot o (rep c).val))
          {u : hG.children o o // Quotient.mk (hG.childIsoSetoid o) u = c} where
  toFun g c := wreathCoord rep τ g c
  invFun := wreathAssemble rep τ
  left_inv g := TreeRootedIso.ext_firstLevel fun u x ↦ by
    set c := Quotient.mk (hG.childIsoSetoid o) u
    set uf : {y : hG.children o o // Quotient.mk (hG.childIsoSetoid o) y = c} := ⟨u, rfl⟩
    set yf := fiberPerm c g uf
    rw [wreathAssemble_apply_sector rep τ (fun k ↦ wreathCoord rep τ g k) c uf yf rfl x,
      wreathCoord_left_apply, (trivFiber rep τ c yf).symm_apply_apply, coe_restrictChild_apply,
      (fiberPerm c g).symm_apply_apply uf, (trivFiber rep τ c uf).symm_apply_apply]
  right_inv w := funext fun c ↦ by
    have hperm : ∀ k (y : {u : hG.children o o // Quotient.mk (hG.childIsoSetoid o) u = k}),
        fiberPerm k (wreathAssemble rep τ w) y = (w k).right y := fun k ⟨u, hu⟩ ↦ by
      subst hu; exact Subtype.ext (Subtype.ext (TreeRootedIso.mkFirstLevel_apply_child _ _ u))
    refine SemidirectProduct.ext (funext fun x ↦ TreeRootedIso.ext fun z ↦ ?_) (Equiv.ext (hperm c))
    set invW := wreathAssemble rep τ w; set u := (fiberPerm c invW).symm x
    have hsymm : u = (w c).right.symm x := (fiberPerm c invW).injective <| by
      rw [(fiberPerm c invW).apply_symm_apply, hperm, (w c).right.apply_symm_apply]
    have hux : (w c).right u = x := by rw [hsymm, (w c).right.apply_symm_apply]
    set z1 := (trivFiber rep τ c u).symm z
    have hsec : restrictChild invW (fiberPerm_symm_eq c invW x) z1 =
        (trivFiber rep τ c x).symm ((w c).left x (trivFiber rep τ c u z1)) := by
      apply Subtype.ext; rw [coe_restrictChild_apply]
      exact wreathAssemble_apply_sector rep τ w c u x hux z1
    rw [wreathCoord_left_apply]
    change trivFiber rep τ c x (restrictChild invW (fiberPerm_symm_eq c invW x) z1) = _
    rw [hsec, (trivFiber rep τ c x).apply_symm_apply, (trivFiber rep τ c u).apply_symm_apply z]
  map_mul' g k := funext fun c ↦ by
    have hfp : fiberPerm c (g * k) = fiberPerm c g * fiberPerm c k :=
      Equiv.ext fun _ ↦ Subtype.ext rfl
    change wreathCoord rep τ (g * k) c = wreathCoord rep τ g c * wreathCoord rep τ k c
    refine SemidirectProduct.ext (funext fun x ↦ ?_) hfp
    have hr : (wreathCoord rep τ g c).right = fiberPerm c g := rfl
    rw [TauCeti.PermutationWreathProduct.mul_left, hr]; refine TreeRootedIso.ext fun z ↦ ?_
    set y := (fiberPerm c g)⁻¹ • x; have hy : (fiberPerm c g).symm x = y := rfl
    have hu_gk : (fiberPerm c (g * k)).symm x = (fiberPerm c k).symm y := by rw [hfp]; rfl
    rw [mul_apply, wreathCoord_left_apply, wreathCoord_left_apply, wreathCoord_left_apply]
    refine congrArg (trivFiber rep τ c x) (Subtype.ext ?_)
    rw [coe_restrictChild_apply, coe_restrictChild_apply, mul_apply, hy,
      (trivFiber rep τ c y).symm_apply_apply, coe_restrictChild_apply, hu_gk]

@[simp] theorem wreathProdMulEquiv_apply_right (g : RootedTreeAut hG o) (c : ChildIsoClass hG o)
    (x : {u : hG.children o o // Quotient.mk (hG.childIsoSetoid o) u = c}) :
    ((wreathProdMulEquiv rep τ g c).right x).val = firstLevelPerm g x.val := rfl
end Wreath
end GroupAndWreath
end RootedTreeAut

/-! ### 4. Concrete Automorphism Witnesses -/

section ConcreteWitnesses

/-- Underlying `Fin n` leaf map induced by a rooted automorphism of the `n`-leaf star. -/
def starLeafMap {n : ℕ}
    (g : RootedTreeAut (isTree_starGraph (none : Option (Fin n))) none) (i : Fin n) : Fin n :=
  (g (some i)).get
    (Option.isSome_iff_ne_none.mpr (g.toHom.map_ne_root_of_ne_root (Option.some_ne_none i)))

/-- Leaf permutation of `Fin n` induced by a rooted automorphism of the `n`-leaf star. -/
def starLeafPerm {n : ℕ}
    (g : RootedTreeAut (isTree_starGraph (none : Option (Fin n))) none) : Equiv.Perm (Fin n) :=
  ⟨starLeafMap g, starLeafMap g⁻¹,
    fun i ↦ Option.some_injective _ <| by
      simp [starLeafMap, RootedTreeAut.inv_apply],
    fun i ↦ Option.some_injective _ <| by
      simp [starLeafMap, RootedTreeAut.inv_apply]⟩

theorem some_starLeafPerm {n : ℕ}
    (g : RootedTreeAut (isTree_starGraph (none : Option (Fin n))) none) (i : Fin n) :
    some (starLeafPerm g i) = g (some i) := Option.some_get _

/-- Rooted automorphisms of `starGraph (none : Option (Fin n))` are isomorphic to `Perm (Fin n)`. -/
def starGraphRootedTreeAutMulEquiv (n : ℕ) :
    RootedTreeAut (isTree_starGraph (none : Option (Fin n))) none ≃* Equiv.Perm (Fin n) where
  toFun := starLeafPerm
  invFun σ := ⟨⟨Equiv.optionCongr σ, fun {a b} ↦ by
    have hnone : ∀ z : Option (Fin n), Equiv.optionCongr σ z = none ↔ z = none := by
      rintro (_ | _) <;> simp
    rw [starGraph_adj, starGraph_adj, (Equiv.optionCongr σ).injective.ne_iff, hnone, hnone]⟩, rfl⟩
  left_inv g := TreeRootedIso.ext fun | none => g.map_root.symm | some i => some_starLeafPerm g i
  right_inv _ := Equiv.ext fun _ ↦ rfl
  map_mul' g h := Equiv.ext fun i ↦ Option.some_injective _ <| by
    rw [Equiv.Perm.coe_mul, Function.comp_apply, some_starLeafPerm, some_starLeafPerm,
      some_starLeafPerm, RootedTreeAut.mul_apply]

/-- Positive nontriviality witness: `RootedTreeAut` of the `3`-leaf star tree is nontrivial. -/
instance instNontrivialRootedTreeAutStarFin3 :
    Nontrivial (RootedTreeAut (isTree_starGraph (none : Option (Fin 3))) none) :=
  (starGraphRootedTreeAutMulEquiv 3).toEquiv.nontrivial

/-- Non-commutativity witness: `RootedTreeAut` of the `3`-leaf star tree is nonabelian. -/
theorem exists_mul_ne_mul_starGraphRootedTreeAut :
    ∃ g h : RootedTreeAut (isTree_starGraph (none : Option (Fin 3))) none, g * h ≠ h * g := by
  let e := (starGraphRootedTreeAutMulEquiv 3).symm
  refine ⟨e (Equiv.swap 0 1), e (Equiv.swap 1 2), fun hcomm ↦ ?_⟩
  have hperm : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 =
      Equiv.swap 1 2 * Equiv.swap 0 1 := e.injective (by rwa [map_mul, map_mul])
  exact absurd (Equiv.Perm.congr_fun hperm 0) (by decide)

/-- Asymmetric `4`-vertex tree on `Fin 4` with root `0`, child `1` (child `3`), and leaf `2`. -/
def asymmetricTreeFin4 : SimpleGraph (Fin 4) :=
  (pathGraph 4).comap (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (0 : Fin 4) 1)

/-- Explicit graph isomorphism between `asymmetricTreeFin4` and `pathGraph 4`. -/
def asymmetricTreeFin4IsoPath : asymmetricTreeFin4 ≃g pathGraph 4 :=
  ⟨Equiv.swap (0 : Fin 4) 2 * Equiv.swap (0 : Fin 4) 1, Iff.rfl⟩

@[simp] theorem asymmetricTreeFin4_adj {u v : Fin 4} :
    asymmetricTreeFin4.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2)) ∨
        (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) := by
  change (pathGraph 4).Adj ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (0 : Fin 4) 1) u)
    ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (0 : Fin 4) 1) v) ↔ _
  fin_cases u <;> fin_cases v <;> decide

/-- The asymmetric graph `asymmetricTreeFin4` is a tree. -/
theorem isTree_asymmetricTreeFin4 : asymmetricTreeFin4.IsTree :=
  asymmetricTreeFin4IsoPath.isTree_iff.mpr (isTree_pathGraph_add_one 3)

/-- The rooted tree `(asymmetricTreeFin4, 0)` has height `2`. -/
theorem height_asymmetricTreeFin4 : isTree_asymmetricTreeFin4.height 0 = 2 := by
  have hadj01 : asymmetricTreeFin4.Adj 0 1 := by simp
  have hadj02 : asymmetricTreeFin4.Adj 0 2 := by simp
  have hd3 : asymmetricTreeFin4.vertexLength 0 3 = 2 := by
    rw [vertexLength_def]; refine le_antisymm ?_ ?_
    · simpa using dist_le (Walk.cons hadj01 (Walk.cons (by simp : asymmetricTreeFin4.Adj 1 3) .nil))
    have h0 : asymmetricTreeFin4.dist 0 3 ≠ 0 :=
      mt isTree_asymmetricTreeFin4.connected.dist_eq_zero_iff.mp (by decide)
    have h1 : asymmetricTreeFin4.dist 0 3 ≠ 1 := mt dist_eq_one_iff_adj.mp (by simp)
    omega
  refine le_antisymm (isTree_asymmetricTreeFin4.height_le_iff.mpr fun v ↦ ?_)
    (hd3 ▸ isTree_asymmetricTreeFin4.vertexLength_le_height 0 3)
  fin_cases v <;> simp_all [vertexLength_def, dist_eq_one_iff_adj.mpr hadj01,
    dist_eq_one_iff_adj.mpr hadj02]

/-- Negative nontriviality witness: `(asymmetricTreeFin4, 0)` has height `2` and trivial `Aut`. -/
instance instSubsingletonRootedTreeAutAsymmetricFin4 :
    Subsingleton (RootedTreeAut isTree_asymmetricTreeFin4 0) := by
  refine ⟨fun g h ↦ ?_⟩
  suffices ∀ f : RootedTreeAut isTree_asymmetricTreeFin4 0, ∀ x : Fin 4, f x = x from
    TreeRootedIso.ext fun x ↦ (this g x).trans (this h x).symm
  intro f; have hf0 : f 0 = 0 := f.map_root
  have hf3 : f 3 = 3 := by
    have hne0 : f 3 ≠ 0 := f.toHom.map_ne_root_of_ne_root (by decide)
    have hnot : ¬asymmetricTreeFin4.Adj 0 (f 3) := by
      have hadj := f.map_adj_iff (u := 0) (v := 3); rw [hf0] at hadj; rw [hadj]; simp
    generalize f 3 = y at hne0 hnot ⊢; fin_cases y <;> simp_all
  have hf1 : f 1 = 1 := by
    have hadj : asymmetricTreeFin4.Adj (f 1) 3 := by
      have h := f.map_adj_iff (u := 1) (v := 3); rw [hf3] at h; rw [h]; simp
    generalize f 1 = y at hadj ⊢; fin_cases y <;> simp_all
  have hf2 : f 2 = 2 := by
    generalize hy : f 2 = y; fin_cases y
    · exact absurd (f.injective (hy.trans hf0.symm)) (by decide)
    · exact absurd (f.injective (hy.trans hf1.symm)) (by decide)
    · rfl
    · exact absurd (f.injective (hy.trans hf3.symm)) (by decide)
  intro x; fin_cases x <;> assumption
end ConcreteWitnesses
end SimpleGraph
