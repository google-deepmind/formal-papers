module

public import PaperLib.Combinatorics.SimpleGraph.TreeAction
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Order.Group.Action.End
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Data.Multiset.Sort

/-!
# Rooted Tree Canonical Labeling and Orbit Partition

This module develops rooted tree isomorphisms, child-subtree decomposition, Edmonds' canonical
nested sorted-list labeling for finite rooted trees, and the Colbourn–Booth orbit-partition
theorem:

1. **Rooted tree isomorphisms, automorphisms, and child subtrees**:
   `SimpleGraph.RootedTreeIso`, `SimpleGraph.rootedAutSubgroup` (the subgroup of `T ≃g T` fixing
   the root `r`), `SimpleGraph.subtreeVerts` / `SimpleGraph.subtreeGraph`,
   `SimpleGraph.IsTree.isTree_subtreeGraph`, the root-children partition of `V \ {r}` into
   disjoint child subtrees (`SimpleGraph.IsTree.existsUnique_child_mem_subtreeVerts`,
   `SimpleGraph.IsTree.rootChildrenSubtreeSigmaEquiv`), and subtree isomorphism gluing
   (`SimpleGraph.glueRootedTreeIso`).
2. **Edmonds' canonical nested sorted-list labeling (`SimpleGraph.CanonTree`)**:
   the inductive rooted tree shape `CanonTree.node (children : List CanonTree)` with computable
   `LinearOrder`, the canonical labeling `SimpleGraph.canonLabel`, and **Edmonds' isomorphism
   theorem** (`SimpleGraph.canonLabel_eq_iff_nonempty_rootedTreeIso`).
3. **Colbourn–Booth orbit-partition theorem**:
   `SimpleGraph.rootPathLabels` (the list of canonical labels along `hT.uniquePath r v`) and
   `SimpleGraph.same_orbit_rootedAut_iff_rootPathLabels_eq`.

## Main declarations

- `SimpleGraph.RootedTreeIso`, `SimpleGraph.rootedAutSubgroup`,
  `SimpleGraph.mem_rootedAutSubgroup_iff`
- `SimpleGraph.subtreeVerts`, `SimpleGraph.subtreeGraph`, `SimpleGraph.IsTree.isTree_subtreeGraph`,
  `SimpleGraph.IsTree.existsUnique_child_mem_subtreeVerts`,
  `SimpleGraph.IsTree.rootChildrenSubtreeSigmaEquiv`, `SimpleGraph.glueRootedTreeIso`
- `SimpleGraph.CanonTree`, `SimpleGraph.canonLabel`,
  `SimpleGraph.canonLabel_eq_iff_nonempty_rootedTreeIso`
- `SimpleGraph.rootPathLabels`, `SimpleGraph.same_orbit_rootedAut_iff_rootPathLabels_eq`

## References

* Benjamin Doyon, Friedrich Hübner, Takato Yoshimura, *Generalised $T\bar{T}$-deformations of
  classical free particles*, arXiv:2312.14855 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Rooted Isomorphisms, Automorphism Subgroups, and Child Subtrees -/

section RootedAndSubtree

variable {V V₁ V₂ V₃ : Type*}

/-- A root-preserving graph isomorphism between rooted simple graphs `(G₁, r₁)` and `(G₂, r₂)`. -/
def RootedTreeIso (G₁ : SimpleGraph V₁) (r₁ : V₁) (G₂ : SimpleGraph V₂) (r₂ : V₂) : Type _ :=
  {φ : G₁ ≃g G₂ // φ r₁ = r₂}

namespace RootedTreeIso

/-- Definitional characterization of `SimpleGraph.RootedTreeIso`. -/
theorem def_eq (G₁ : SimpleGraph V₁) (r₁ : V₁) (G₂ : SimpleGraph V₂) (r₂ : V₂) :
    RootedTreeIso G₁ r₁ G₂ r₂ = {φ : G₁ ≃g G₂ // φ r₁ = r₂} := rfl

instance instFunLike (G₁ : SimpleGraph V₁) (r₁ : V₁) (G₂ : SimpleGraph V₂) (r₂ : V₂) :
    FunLike (RootedTreeIso G₁ r₁ G₂ r₂) V₁ V₂ where
  coe φ := φ.val
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

@[ext]
theorem ext {G₁ : SimpleGraph V₁} {r₁ : V₁} {G₂ : SimpleGraph V₂} {r₂ : V₂}
    {φ₁ φ₂ : RootedTreeIso G₁ r₁ G₂ r₂} (h : ∀ v, φ₁ v = φ₂ v) : φ₁ = φ₂ :=
  DFunLike.ext φ₁ φ₂ h

@[simp]
theorem coe_val {G₁ : SimpleGraph V₁} {r₁ : V₁} {G₂ : SimpleGraph V₂} {r₂ : V₂}
    (φ : RootedTreeIso G₁ r₁ G₂ r₂) (v : V₁) : φ.val v = φ v := rfl

@[simp, grind =]
theorem map_root {G₁ : SimpleGraph V₁} {r₁ : V₁} {G₂ : SimpleGraph V₂} {r₂ : V₂}
    (φ : RootedTreeIso G₁ r₁ G₂ r₂) : φ r₁ = r₂ := φ.property

@[simp]
theorem map_adj_iff {G₁ : SimpleGraph V₁} {r₁ : V₁} {G₂ : SimpleGraph V₂} {r₂ : V₂}
    (φ : RootedTreeIso G₁ r₁ G₂ r₂) (u v : V₁) : G₂.Adj (φ u) (φ v) ↔ G₁.Adj u v :=
  φ.val.map_adj_iff

/-- The identity rooted isomorphism on `(G, r)`. -/
def refl (G : SimpleGraph V) (r : V) : RootedTreeIso G r G r := ⟨Iso.refl, rfl⟩

@[simp]
theorem refl_apply (G : SimpleGraph V) (r v : V) : refl G r v = v := rfl

/-- The inverse of a rooted isomorphism. -/
def symm {G₁ : SimpleGraph V₁} {r₁ : V₁} {G₂ : SimpleGraph V₂} {r₂ : V₂}
    (φ : RootedTreeIso G₁ r₁ G₂ r₂) : RootedTreeIso G₂ r₂ G₁ r₁ :=
  ⟨φ.val.symm, φ.val.symm_apply_eq.mpr φ.property.symm⟩

@[simp, grind =]
theorem symm_apply_apply {G₁ : SimpleGraph V₁} {r₁ : V₁} {G₂ : SimpleGraph V₂} {r₂ : V₂}
    (φ : RootedTreeIso G₁ r₁ G₂ r₂) (v : V₁) : φ.symm (φ v) = v :=
  φ.val.symm_apply_apply v

@[simp, grind =]
theorem apply_symm_apply {G₁ : SimpleGraph V₁} {r₁ : V₁} {G₂ : SimpleGraph V₂} {r₂ : V₂}
    (φ : RootedTreeIso G₁ r₁ G₂ r₂) (w : V₂) : φ (φ.symm w) = w :=
  φ.val.apply_symm_apply w

@[simp]
theorem symm_symm {G₁ : SimpleGraph V₁} {r₁ : V₁} {G₂ : SimpleGraph V₂} {r₂ : V₂}
    (φ : RootedTreeIso G₁ r₁ G₂ r₂) : φ.symm.symm = φ :=
  ext fun _ ↦ rfl

/-- Composition of rooted isomorphisms. -/
def trans {G₁ : SimpleGraph V₁} {r₁ : V₁} {G₂ : SimpleGraph V₂} {r₂ : V₂}
    {G₃ : SimpleGraph V₃} {r₃ : V₃}
    (φ : RootedTreeIso G₁ r₁ G₂ r₂) (ψ : RootedTreeIso G₂ r₂ G₃ r₃) :
    RootedTreeIso G₁ r₁ G₃ r₃ :=
  ⟨φ.val.trans ψ.val, by change ψ.val (φ.val r₁) = r₃; rw [φ.property, ψ.property]⟩

@[simp]
theorem trans_apply {G₁ : SimpleGraph V₁} {r₁ : V₁} {G₂ : SimpleGraph V₂} {r₂ : V₂}
    {G₃ : SimpleGraph V₃} {r₃ : V₃}
    (φ : RootedTreeIso G₁ r₁ G₂ r₂) (ψ : RootedTreeIso G₂ r₂ G₃ r₃) (v : V₁) :
    (φ.trans ψ) v = ψ (φ v) := rfl

end RootedTreeIso

/-- The subgroup of graph automorphisms of `G` fixing the root `r`. -/
def rootedAutSubgroup (G : SimpleGraph V) (r : V) : Subgroup (G ≃g G) where
  carrier := {φ : G ≃g G | φ r = r}
  mul_mem' {φ ψ} hφ hψ := by
    change φ (ψ r) = r
    rw [hψ, hφ]
  one_mem' := rfl
  inv_mem' {φ} hφ := by
    change φ.symm r = r
    exact φ.symm_apply_eq.mpr hφ.symm

@[simp, grind =]
theorem mem_rootedAutSubgroup_iff {G : SimpleGraph V} {r : V} {φ : G ≃g G} :
    φ ∈ rootedAutSubgroup G r ↔ φ r = r := Iff.rfl

@[simp]
theorem rootedAutSubgroup_map_root {G : SimpleGraph V} {r : V} (φ : rootedAutSubgroup G r) :
    φ.val r = r := φ.property

@[simp]
theorem rootedAutSubgroup_smul_def (G : SimpleGraph V) (r : V)
    (φ : rootedAutSubgroup G r) (v : V) : φ • v = φ.val v := rfl

theorem rootedAutSubgroup_ext {G : SimpleGraph V} {r : V}
    {φ₁ φ₂ : rootedAutSubgroup G r} (h : ∀ v, φ₁.val v = φ₂.val v) : φ₁ = φ₂ :=
  Subtype.ext (RelIso.ext h)

/-- Equivalence between `rootedAutSubgroup G r` and `RootedTreeIso G r G r`. -/
def rootedAutSubgroupEquivRootedTreeIso (G : SimpleGraph V) (r : V) :
    rootedAutSubgroup G r ≃ RootedTreeIso G r G r where
  toFun φ := ⟨φ.val, φ.property⟩
  invFun φ := ⟨φ.val, φ.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem rootedAutSubgroupEquivRootedTreeIso_apply (G : SimpleGraph V) (r : V)
    (φ : rootedAutSubgroup G r) (v : V) :
    rootedAutSubgroupEquivRootedTreeIso G r φ v = φ.val v := rfl

@[simp]
theorem rootedAutSubgroupEquivRootedTreeIso_symm_apply (G : SimpleGraph V) (r : V)
    (φ : RootedTreeIso G r G r) (v : V) :
    ((rootedAutSubgroupEquivRootedTreeIso G r).symm φ).val v = φ v := rfl

/-- In a tree `T` rooted at `r`, the vertex set of the rooted subtree at `v` (all vertices `w`
whose unique path from `r` passes through `v`). -/
def subtreeVerts (T : SimpleGraph V) (hT : T.IsTree) (r v : V) : Set V :=
  {w : V | v ∈ (hT.uniquePath r w).support}

theorem subtreeVerts_def (T : SimpleGraph V) (hT : T.IsTree) (r v : V) :
    subtreeVerts T hT r v = {w : V | v ∈ (hT.uniquePath r w).support} := rfl

@[simp, grind =]
theorem mem_subtreeVerts_iff {T : SimpleGraph V} (hT : T.IsTree) {r v w : V} :
    w ∈ subtreeVerts T hT r v ↔ v ∈ (hT.uniquePath r w).support := Iff.rfl

theorem subtreeVerts_eq_sector {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    subtreeVerts T hT r v = hT.sector r v := rfl

theorem self_mem_subtreeVerts {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    v ∈ subtreeVerts T hT r v :=
  hT.self_mem_sector r v

@[simp]
theorem subtreeVerts_root {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    subtreeVerts T hT r r = Set.univ :=
  hT.sector_root r

/-- The induced simple graph on `subtreeVerts T hT r v`. -/
abbrev subtreeGraph (T : SimpleGraph V) (hT : T.IsTree) (r v : V) :
    SimpleGraph (subtreeVerts T hT r v) :=
  T.induce (subtreeVerts T hT r v)

/-- The induced graph `subtreeGraph T hT r v` is a tree. -/
theorem IsTree.isTree_subtreeGraph {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    (subtreeGraph T hT r v).IsTree := by
  refine ⟨?_, hT.isAcyclic.induce _⟩
  have : Nonempty (subtreeVerts T hT r v) := ⟨⟨v, self_mem_subtreeVerts hT r v⟩⟩
  refine ⟨?_⟩
  have hreach_from_v : ∀ w : subtreeVerts T hT r v,
      (subtreeGraph T hT r v).Reachable ⟨v, self_mem_subtreeVerts hT r v⟩ w := by
    rintro ⟨w, hw⟩
    have hsupp : ∀ z ∈ (hT.uniquePath v w).support, z ∈ subtreeVerts T hT r v := by
      intro z hz
      have hrv : T.dist r v + T.dist v w = T.dist r w :=
        hT.isAncestor_iff_dist_add_dist_eq.mp hw
      have hvz : T.dist v z + T.dist z w = T.dist v w :=
        hT.dist_add_dist_eq_of_mem_uniquePath_support hz
      have htri1 : T.dist r z ≤ T.dist r v + T.dist v z := hT.connected.dist_triangle
      have htri2 : T.dist r w ≤ T.dist r z + T.dist z w := hT.connected.dist_triangle
      exact hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
    exact ⟨(hT.uniquePath v w).induce (subtreeVerts T hT r v) hsupp⟩
  intro x y
  exact (hreach_from_v x).symm.trans (hreach_from_v y)

/-- In a tree `T` rooted at `r`, a neighbor `c ∈ T.neighborSet r` is a child of `r`. -/
theorem IsTree.isChild_root_iff_mem_neighborSet {T : SimpleGraph V} (hT : T.IsTree)
    {r c : V} : hT.IsChild r r c ↔ c ∈ T.neighborSet r :=
  ⟨fun h ↦ (mem_neighborSet T r c).mpr h.adj, fun hc ↦ ⟨hc, hT.isAncestor_root r c⟩⟩

/-- **Root-children partition**: for every `w ≠ r` in a tree `T` rooted at `r`, there exists a
unique neighbor `c ∈ T.neighborSet r` such that `w ∈ subtreeVerts T hT r c`. -/
theorem IsTree.existsUnique_child_mem_subtreeVerts {T : SimpleGraph V} (hT : T.IsTree)
    {r w : V} (hw : w ≠ r) :
    ∃! c : V, c ∈ T.neighborSet r ∧ w ∈ subtreeVerts T hT r c := by
  obtain ⟨c, ⟨hrc, hwc⟩, huniq⟩ :=
    (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := r) (v := w)).mp
      ⟨hT.isAncestor_root r w, hw⟩
  exact ⟨c, ⟨(hT.isChild_root_iff_mem_neighborSet).mp hrc, hwc⟩,
    fun c' ⟨hc', hwc'⟩ ↦ huniq c' ⟨(hT.isChild_root_iff_mem_neighborSet).mpr hc', hwc'⟩⟩

/-- Distinct neighbors of `r` have disjoint subtrees. -/
theorem IsTree.disjoint_subtreeVerts_neighborSet {T : SimpleGraph V} (hT : T.IsTree)
    {r c₁ c₂ : V} (hc₁ : c₁ ∈ T.neighborSet r) (hc₂ : c₂ ∈ T.neighborSet r) (hne : c₁ ≠ c₂) :
    Disjoint (subtreeVerts T hT r c₁) (subtreeVerts T hT r c₂) :=
  hT.disjoint_sector_of_isChild_ne
    ((hT.isChild_root_iff_mem_neighborSet).mpr hc₁)
    ((hT.isChild_root_iff_mem_neighborSet).mpr hc₂) hne

/-- The root `r` does not lie in the subtree of any neighbor `c ∈ T.neighborSet r`. -/
theorem IsTree.root_notMem_subtreeVerts_neighborSet {T : SimpleGraph V} (hT : T.IsTree)
    {r c : V} (hc : c ∈ T.neighborSet r) : r ∉ subtreeVerts T hT r c :=
  hT.notMem_sector_of_isChild ((hT.isChild_root_iff_mem_neighborSet).mpr hc)

/-- A neighbor `c ∈ T.neighborSet r` is the unique vertex in `subtreeVerts T hT r c` adjacent to
`r`. -/
theorem IsTree.adj_root_and_mem_subtreeVerts_iff {T : SimpleGraph V} (hT : T.IsTree)
    {r c w : V} (hc : c ∈ T.neighborSet r) :
    (T.Adj r w ∧ w ∈ subtreeVerts T hT r c) ↔ w = c := by
  constructor
  · rintro ⟨hrw, hwc⟩
    have h1 := (hT.existsUnique_child_mem_subtreeVerts hrw.ne').unique
      ⟨hc, hwc⟩ ⟨(mem_neighborSet T r w).mpr hrw, self_mem_subtreeVerts hT r w⟩
    exact h1.symm
  · rintro rfl
    exact ⟨hc, self_mem_subtreeVerts hT r w⟩

/-- Canonical bijection decomposing `V \ {r}` as the disjoint union over `c ∈ T.neighborSet r`
of `subtreeVerts T hT r c`. -/
noncomputable def IsTree.rootChildrenSubtreeSigmaEquiv {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) :
    (Σ c : T.neighborSet r, subtreeVerts T hT r c.val) ≃ {w : V // w ≠ r} where
  toFun p :=
    ⟨p.2.val, fun h ↦
      hT.root_notMem_subtreeVerts_neighborSet p.1.property (by simpa [h] using p.2.property)⟩
  invFun w :=
    let h := hT.existsUnique_child_mem_subtreeVerts w.property
    ⟨⟨Classical.choose h, (Classical.choose_spec h).1.1⟩,
      ⟨w.val, (Classical.choose_spec h).1.2⟩⟩
  left_inv p := by
    rcases p with ⟨⟨c, hc⟩, ⟨w, hw⟩⟩
    have hne : w ≠ r := fun h ↦ hT.root_notMem_subtreeVerts_neighborSet hc (h ▸ hw)
    have h := hT.existsUnique_child_mem_subtreeVerts hne
    have hceq : Classical.choose h = c := ((Classical.choose_spec h).2 c ⟨hc, hw⟩).symm
    refine Sigma.ext (Subtype.ext hceq) ?_
    dsimp only
    refine (Subtype.heq_iff_coe_eq ?_).mpr rfl
    intro y
    rw [hceq]
  right_inv w := Subtype.ext rfl

@[simp]
theorem IsTree.rootChildrenSubtreeSigmaEquiv_apply_val {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) (p : Σ c : T.neighborSet r, subtreeVerts T hT r c.val) :
    (hT.rootChildrenSubtreeSigmaEquiv r p).val = p.2.val := rfl

@[simp]
theorem IsTree.rootChildrenSubtreeSigmaEquiv_symm_snd_val {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) (w : {w : V // w ≠ r}) :
    ((hT.rootChildrenSubtreeSigmaEquiv r).symm w).2.val = w.val := rfl

theorem IsTree.rootChildrenSubtreeSigmaEquiv_symm_fst_val_eq {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) (w : {w : V // w ≠ r}) {c : V}
    (hc : c ∈ T.neighborSet r) (hwc : w.val ∈ subtreeVerts T hT r c) :
    ((hT.rootChildrenSubtreeSigmaEquiv r).symm w).1.val = c := by
  have h := hT.existsUnique_child_mem_subtreeVerts w.property
  exact ((Classical.choose_spec h).2 c ⟨hc, hwc⟩).symm

/-- In a tree `T` rooted at `r`, if `x ∈ subtreeVerts T hT r v`, then every child of `x` in `T`
belongs to `subtreeVerts T hT r v`. -/
theorem IsTree.mem_subtreeVerts_of_isChild {T : SimpleGraph V} (hT : T.IsTree)
    {r v x c : V} (hx : x ∈ subtreeVerts T hT r v) (hc : hT.IsChild r x c) :
    c ∈ subtreeVerts T hT r v :=
  hT.isAncestor_trans hx hc.isAncestor

theorem mem_subtreeVerts_of_eq {T : SimpleGraph V} (hT : T.IsTree) {r : V}
    {c₁ c₂ : T.neighborSet r} (h : c₁ = c₂) {w : V} (hw : w ∈ subtreeVerts T hT r c₁.val) :
    w ∈ subtreeVerts T hT r c₂.val :=
  h ▸ hw

theorem sigma_ext_subtreeVerts {T : SimpleGraph V} (hT : T.IsTree) {r : V}
    {p q : Σ c : T.neighborSet r, subtreeVerts T hT r c.val}
    (hfst : p.1 = q.1) (hsnd : p.2.val = q.2.val) : p = q := by
  rcases p with ⟨c₁, ⟨x₁, hx₁⟩⟩; rcases q with ⟨c₂, ⟨x₂, hx₂⟩⟩
  dsimp only at hfst hsnd; subst hfst; subst hsnd; rfl

theorem symm_apply_cast_subtreeVerts
    {T₁ : SimpleGraph V₁} (hT₁ : T₁.IsTree) {r₁ : V₁}
    {T₂ : SimpleGraph V₂} (hT₂ : T₂.IsTree) {r₂ : V₂}
    (σ : T₁.neighborSet r₁ ≃ T₂.neighborSet r₂)
    (ψ : ∀ c : T₁.neighborSet r₁,
      RootedTreeIso (subtreeGraph T₁ hT₁ r₁ c.val) ⟨c.val, self_mem_subtreeVerts hT₁ r₁ c.val⟩
        (subtreeGraph T₂ hT₂ r₂ (σ c).val) ⟨(σ c).val, self_mem_subtreeVerts hT₂ r₂ (σ c).val⟩)
    (c : T₁.neighborSet r₁) (x : subtreeVerts T₁ hT₁ r₁ c.val) :
    ((ψ (σ.symm (σ c))).symm
      ⟨(ψ c x).val,
        mem_subtreeVerts_of_eq hT₂ (σ.apply_symm_apply (σ c)).symm (ψ c x).property⟩).val =
      x.val := by
  have haux : ∀ (c' : T₁.neighborSet r₁) (hc' : c' = c)
      (hp : (ψ c x).val ∈ subtreeVerts T₂ hT₂ r₂ (σ c').val),
      ((ψ c').symm ⟨(ψ c x).val, hp⟩).val = x.val := by
    intro c' hc' hp; subst hc'
    rw [show (⟨(ψ c' x).val, hp⟩ : subtreeVerts T₂ hT₂ r₂ (σ c').val) = ψ c' x from Subtype.ext rfl]
    exact congrArg Subtype.val ((ψ c').symm_apply_apply x)
  exact haux (σ.symm (σ c)) (σ.symm_apply_apply c) _

theorem adj_mem_subtreeVerts_of_mem_subtreeVerts {T : SimpleGraph V}
    (hT : T.IsTree) {r c u v : V} (hc : c ∈ T.neighborSet r) (huc : u ∈ subtreeVerts T hT r c)
    (hv : v ≠ r) (huv : T.Adj u v) : v ∈ subtreeVerts T hT r c := by
  rcases hT.adj_iff_isChild_or_isChild (o := r) |>.mp huv with hch | hch
  · exact hT.mem_subtreeVerts_of_isChild huc hch
  · have hp := hT.isAncestor_treeParent_of_isChild hch
    have hune : u ≠ r := fun h ↦
      hT.root_notMem_subtreeVerts_neighborSet hc (Set.mem_of_eq_of_mem h.symm huc)
    rcases hT.isAncestor_iff_eq_or_isAncestor_treeParent (o := r) hune |>.mp huc with hcu | hcpar
    · exact (hv (hch.unique_parent (hcu ▸ (hT.isChild_root_iff_mem_neighborSet).mpr hc))).elim
    · rwa [hp] at hcpar

theorem glue_adj_imp
    {T₁ : SimpleGraph V₁} (hT₁ : T₁.IsTree) {r₁ : V₁}
    {T₂ : SimpleGraph V₂} (hT₂ : T₂.IsTree) {r₂ : V₂}
    (σ : T₁.neighborSet r₁ ≃ T₂.neighborSet r₂)
    (ψ : ∀ c : T₁.neighborSet r₁,
      RootedTreeIso (subtreeGraph T₁ hT₁ r₁ c.val) ⟨c.val, self_mem_subtreeVerts hT₁ r₁ c.val⟩
        (subtreeGraph T₂ hT₂ r₂ (σ c).val) ⟨(σ c).val, self_mem_subtreeVerts hT₂ r₂ (σ c).val⟩)
    (f : V₁ → V₂) (hf_root : f r₁ = r₂)
    (hf_mem : ∀ (c : T₁.neighborSet r₁) (x : subtreeVerts T₁ hT₁ r₁ c.val),
      ∃ hx : f x.val ∈ subtreeVerts T₂ hT₂ r₂ (σ c).val,
        (⟨f x.val, hx⟩ : subtreeVerts T₂ hT₂ r₂ (σ c).val) = ψ c x)
    {u v : V₁} (huv : T₁.Adj u v) : T₂.Adj (f u) (f v) := by
  by_cases hu : u = r₁
  · let c : T₁.neighborSet r₁ := ⟨v, (mem_neighborSet T₁ r₁ v).mpr (hu ▸ huv)⟩
    obtain ⟨_, hv_eq⟩ := hf_mem c ⟨v, self_mem_subtreeVerts hT₁ r₁ c.val⟩
    have hv_val : f v = (σ c).val :=
      (congrArg Subtype.val hv_eq).trans (congrArg Subtype.val (ψ c).map_root)
    rw [hu, hf_root, hv_val]
    exact (mem_neighborSet T₂ r₂ (σ c).val).mp (σ c).property
  · by_cases hv : v = r₁
    · let c : T₁.neighborSet r₁ := ⟨u, (mem_neighborSet T₁ r₁ u).mpr (hv ▸ huv.symm)⟩
      obtain ⟨_, hu_eq⟩ := hf_mem c ⟨u, self_mem_subtreeVerts hT₁ r₁ c.val⟩
      have hu_val : f u = (σ c).val :=
        (congrArg Subtype.val hu_eq).trans (congrArg Subtype.val (ψ c).map_root)
      rw [hv, hf_root, hu_val]
      exact ((mem_neighborSet T₂ r₂ (σ c).val).mp (σ c).property).symm
    · obtain ⟨c, ⟨hc, huc⟩, _⟩ := hT₁.existsUnique_child_mem_subtreeVerts hu
      have hvc := adj_mem_subtreeVerts_of_mem_subtreeVerts hT₁ hc huc hv huv
      let c' : T₁.neighborSet r₁ := ⟨c, hc⟩
      obtain ⟨_, hu_eq⟩ := hf_mem c' ⟨u, huc⟩; obtain ⟨_, hv_eq⟩ := hf_mem c' ⟨v, hvc⟩
      have hadj := ((ψ c').map_adj_iff ⟨u, huc⟩ ⟨v, hvc⟩).mpr (show
        (subtreeGraph T₁ hT₁ r₁ c'.val).Adj ⟨u, huc⟩ ⟨v, hvc⟩ from huv)
      rwa [← hu_eq, ← hv_eq] at hadj

/-- Gluing a bijection between root-children and rooted isomorphisms on their child subtrees
produces a rooted tree isomorphism on the ambient trees. -/
noncomputable def glueRootedTreeIso
    {T₁ : SimpleGraph V₁} (hT₁ : T₁.IsTree) {r₁ : V₁}
    {T₂ : SimpleGraph V₂} (hT₂ : T₂.IsTree) {r₂ : V₂}
    (σ : T₁.neighborSet r₁ ≃ T₂.neighborSet r₂)
    (ψ : ∀ c : T₁.neighborSet r₁,
      RootedTreeIso (subtreeGraph T₁ hT₁ r₁ c.val) ⟨c.val, self_mem_subtreeVerts hT₁ r₁ c.val⟩
        (subtreeGraph T₂ hT₂ r₂ (σ c).val) ⟨(σ c).val, self_mem_subtreeVerts hT₂ r₂ (σ c).val⟩) :
    RootedTreeIso T₁ r₁ T₂ r₂ := by
  classical
  let e₁ := hT₁.rootChildrenSubtreeSigmaEquiv r₁
  let e₂ := hT₂.rootChildrenSubtreeSigmaEquiv r₂
  let eSigma : (Σ c : T₁.neighborSet r₁, subtreeVerts T₁ hT₁ r₁ c.val) ≃
      (Σ d : T₂.neighborSet r₂, subtreeVerts T₂ hT₂ r₂ d.val) :=
    { toFun := fun p ↦ ⟨σ p.1, (ψ p.1 p.2).val, (ψ p.1 p.2).property⟩
      invFun := fun q ↦ ⟨σ.symm q.1,
        ((ψ (σ.symm q.1)).symm
          ⟨q.2.val, mem_subtreeVerts_of_eq hT₂ (σ.apply_symm_apply q.1).symm q.2.property⟩).val,
        ((ψ (σ.symm q.1)).symm
          ⟨q.2.val,
            mem_subtreeVerts_of_eq hT₂ (σ.apply_symm_apply q.1).symm q.2.property⟩).property⟩
      left_inv := fun ⟨c, x⟩ ↦ sigma_ext_subtreeVerts hT₁ (σ.symm_apply_apply c)
        (symm_apply_cast_subtreeVerts hT₁ hT₂ σ ψ c x)
      right_inv := fun ⟨d, y⟩ ↦ sigma_ext_subtreeVerts hT₂ (σ.apply_symm_apply d)
        (congrArg Subtype.val ((ψ (σ.symm d)).apply_symm_apply
          ⟨y.val, mem_subtreeVerts_of_eq hT₂ (σ.apply_symm_apply d).symm y.property⟩)) }
  let eNonRoot := e₁.symm.trans (eSigma.trans e₂)
  let fEquiv : V₁ ≃ V₂ :=
    { toFun := fun x ↦ if hx : x = r₁ then r₂ else (eNonRoot ⟨x, hx⟩).val
      invFun := fun y ↦ if hy : y = r₂ then r₁ else (eNonRoot.symm ⟨y, hy⟩).val
      left_inv := fun x ↦ by
        by_cases hx : x = r₁
        · simp [hx]
        · simp [hx, (eNonRoot ⟨x, hx⟩).property]
      right_inv := fun y ↦ by
        by_cases hy : y = r₂
        · simp [hy]
        · simp [hy, (eNonRoot.symm ⟨y, hy⟩).property] }
  have hf_root : fEquiv r₁ = r₂ := by simp [fEquiv]
  have hinv_root : fEquiv.symm r₂ = r₁ := by simp [fEquiv]
  have hf_mem : ∀ (c : T₁.neighborSet r₁) (x : subtreeVerts T₁ hT₁ r₁ c.val),
      ∃ hx : fEquiv x.val ∈ subtreeVerts T₂ hT₂ r₂ (σ c).val,
        (⟨fEquiv x.val, hx⟩ : subtreeVerts T₂ hT₂ r₂ (σ c).val) = ψ c x := by
    intro c x
    have hxne : x.val ≠ r₁ := fun h ↦
      hT₁.root_notMem_subtreeVerts_neighborSet c.property (Set.mem_of_eq_of_mem h.symm x.property)
    have hp : e₁.symm ⟨x.val, hxne⟩ = ⟨c, x⟩ := sigma_ext_subtreeVerts hT₁ (Subtype.ext
      (hT₁.rootChildrenSubtreeSigmaEquiv_symm_fst_val_eq
        r₁ ⟨x.val, hxne⟩ c.property x.property)) rfl
    have hfx : fEquiv x.val = (ψ c x).val := by
      change (if hx : x.val = r₁ then r₂ else _) = (ψ c x).val
      simp only [hxne, ↓reduceDIte]
      have h1 : ∀ (q : Σ c : T₁.neighborSet r₁, subtreeVerts T₁ hT₁ r₁ c.val),
          q = ⟨c, x⟩ → (e₂ (eSigma q)).val = (ψ c x).val := by rintro q rfl; rfl
      exact h1 _ hp
    exact ⟨hfx ▸ (ψ c x).property, Subtype.ext hfx⟩
  let ψInv (d : T₂.neighborSet r₂) :
      RootedTreeIso (subtreeGraph T₂ hT₂ r₂ d.val) ⟨d.val, self_mem_subtreeVerts hT₂ r₂ d.val⟩
        (subtreeGraph T₁ hT₁ r₁ (σ.symm d).val)
        ⟨(σ.symm d).val, self_mem_subtreeVerts hT₁ r₁ (σ.symm d).val⟩ :=
    let castEquiv : subtreeVerts T₂ hT₂ r₂ d.val ≃
        subtreeVerts T₂ hT₂ r₂ (σ (σ.symm d)).val :=
      { toFun := fun y ↦ ⟨y.val, mem_subtreeVerts_of_eq hT₂ (σ.apply_symm_apply d).symm y.property⟩
        invFun := fun y ↦ ⟨y.val, mem_subtreeVerts_of_eq hT₂ (σ.apply_symm_apply d) y.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    ⟨{ toEquiv := castEquiv.trans (ψ (σ.symm d)).val.symm.toEquiv
       map_rel_iff' := (ψ (σ.symm d)).val.symm.map_adj_iff },
      Subtype.ext (by
        change ((ψ (σ.symm d)).symm ⟨d.val, _⟩).val = (σ.symm d).val
        rw [show (⟨d.val, mem_subtreeVerts_of_eq hT₂ (σ.apply_symm_apply d).symm
            (self_mem_subtreeVerts hT₂ r₂ d.val)⟩ :
            subtreeVerts T₂ hT₂ r₂ (σ (σ.symm d)).val) =
            ⟨(σ (σ.symm d)).val, self_mem_subtreeVerts hT₂ r₂ (σ (σ.symm d)).val⟩ from
          Subtype.ext (congrArg (Subtype.val : T₂.neighborSet r₂ → V₂) (σ.apply_symm_apply d).symm)]
        exact congrArg Subtype.val (ψ (σ.symm d)).symm.map_root)⟩
  have hinv_mem : ∀ (d : T₂.neighborSet r₂) (y : subtreeVerts T₂ hT₂ r₂ d.val),
      ∃ hy : fEquiv.symm y.val ∈ subtreeVerts T₁ hT₁ r₁ (σ.symm d).val,
        (⟨fEquiv.symm y.val, hy⟩ : subtreeVerts T₁ hT₁ r₁ (σ.symm d).val) = ψInv d y := by
    intro d y
    have hyne : y.val ≠ r₂ := fun h ↦
      hT₂.root_notMem_subtreeVerts_neighborSet d.property (Set.mem_of_eq_of_mem h.symm y.property)
    have hp : e₂.symm ⟨y.val, hyne⟩ = ⟨d, y⟩ := sigma_ext_subtreeVerts hT₂ (Subtype.ext
      (hT₂.rootChildrenSubtreeSigmaEquiv_symm_fst_val_eq
        r₂ ⟨y.val, hyne⟩ d.property y.property)) rfl
    have hfy : fEquiv.symm y.val = (ψInv d y).val := by
      change (if hy : y.val = r₂ then r₁ else _) = (ψInv d y).val
      simp only [hyne, ↓reduceDIte]
      have h1 : ∀ (q : Σ d : T₂.neighborSet r₂, subtreeVerts T₂ hT₂ r₂ d.val),
          q = ⟨d, y⟩ → ((ψ (σ.symm q.1)).symm ⟨q.2.val,
            mem_subtreeVerts_of_eq hT₂ (σ.apply_symm_apply q.1).symm q.2.property⟩).val =
            (ψInv d y).val := by rintro q rfl; rfl
      exact h1 _ hp
    exact ⟨hfy ▸ (ψInv d y).property, Subtype.ext hfy⟩
  refine ⟨⟨fEquiv, fun {u v} ↦ ⟨fun huv ↦ ?_, glue_adj_imp hT₁ hT₂ σ ψ fEquiv hf_root hf_mem⟩⟩,
    hf_root⟩
  simpa using glue_adj_imp hT₂ hT₁ σ.symm ψInv fEquiv.symm hinv_root hinv_mem huv

@[simp]
theorem glueRootedTreeIso_apply_mem
    {T₁ : SimpleGraph V₁} (hT₁ : T₁.IsTree) {r₁ : V₁}
    {T₂ : SimpleGraph V₂} (hT₂ : T₂.IsTree) {r₂ : V₂}
    (σ : T₁.neighborSet r₁ ≃ T₂.neighborSet r₂)
    (ψ : ∀ c : T₁.neighborSet r₁,
      RootedTreeIso (subtreeGraph T₁ hT₁ r₁ c.val) ⟨c.val, self_mem_subtreeVerts hT₁ r₁ c.val⟩
        (subtreeGraph T₂ hT₂ r₂ (σ c).val) ⟨(σ c).val, self_mem_subtreeVerts hT₂ r₂ (σ c).val⟩)
    (c : T₁.neighborSet r₁) (x : subtreeVerts T₁ hT₁ r₁ c.val) :
    glueRootedTreeIso hT₁ hT₂ σ ψ x.val = (ψ c x).val := by
  classical
  have hxne : x.val ≠ r₁ := fun h ↦
    hT₁.root_notMem_subtreeVerts_neighborSet c.property (Set.mem_of_eq_of_mem h.symm x.property)
  have hp : (hT₁.rootChildrenSubtreeSigmaEquiv r₁).symm ⟨x.val, hxne⟩ = ⟨c, x⟩ :=
    sigma_ext_subtreeVerts hT₁ (Subtype.ext
      (hT₁.rootChildrenSubtreeSigmaEquiv_symm_fst_val_eq
        r₁ ⟨x.val, hxne⟩ c.property x.property)) rfl
  change (if hx : x.val = r₁ then r₂ else _) = (ψ c x).val
  simp only [hxne, ↓reduceDIte]
  have h1 : ∀ (q : Σ c : T₁.neighborSet r₁, subtreeVerts T₁ hT₁ r₁ c.val),
      q = ⟨c, x⟩ →
        (hT₂.rootChildrenSubtreeSigmaEquiv r₂
          ⟨σ q.1, (ψ q.1 q.2).val, (ψ q.1 q.2).property⟩).val =
        (ψ c x).val := by rintro q rfl; rfl
  exact h1 _ hp

@[simp]
theorem glueRootedTreeIso_apply_child
    {T₁ : SimpleGraph V₁} (hT₁ : T₁.IsTree) {r₁ : V₁}
    {T₂ : SimpleGraph V₂} (hT₂ : T₂.IsTree) {r₂ : V₂}
    (σ : T₁.neighborSet r₁ ≃ T₂.neighborSet r₂)
    (ψ : ∀ c : T₁.neighborSet r₁,
      RootedTreeIso (subtreeGraph T₁ hT₁ r₁ c.val) ⟨c.val, self_mem_subtreeVerts hT₁ r₁ c.val⟩
        (subtreeGraph T₂ hT₂ r₂ (σ c).val) ⟨(σ c).val, self_mem_subtreeVerts hT₂ r₂ (σ c).val⟩)
    (c : T₁.neighborSet r₁) :
    glueRootedTreeIso hT₁ hT₂ σ ψ c.val = (σ c).val := by
  have h := glueRootedTreeIso_apply_mem hT₁ hT₂ σ ψ c ⟨c.val, self_mem_subtreeVerts hT₁ r₁ c.val⟩
  simpa using h

end RootedAndSubtree

/-! ### 2. Edmonds' Canonical Nested Sorted-List Labeling -/

section EdmondsCanonical

/-- Edmonds' canonical nested sorted-list shape for unlabeled rooted finite trees. -/
inductive CanonTree : Type
  | node (children : List CanonTree) : CanonTree
  deriving Repr

/-- Number of nodes in a `CanonTree`. -/
def CanonTree.size : CanonTree → ℕ
  | .node cs => 1 + listSize cs
where
  /-- Total size across a list of `CanonTree` children. -/
  listSize : List CanonTree → ℕ
    | [] => 0
    | c :: cs => c.size + listSize cs

private lemma CanonTree.size_listSize_eq (cs : List CanonTree) :
    CanonTree.size.listSize cs = (cs.map CanonTree.size).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [CanonTree.size.listSize, ih]

@[simp]
theorem CanonTree.size_node (cs : List CanonTree) :
    (CanonTree.node cs).size = 1 + (cs.map CanonTree.size).sum := by
  rw [CanonTree.size, CanonTree.size_listSize_eq]

theorem CanonTree.size_pos (t : CanonTree) : 0 < t.size := by
  cases t; simp

/-- Structural equality test on `CanonTree`. -/
def CanonTree.beqAux : CanonTree → CanonTree → Bool
  | .node cs₁, .node cs₂ => listBeq cs₁ cs₂
where
  /-- Structural equality test on lists of `CanonTree` children. -/
  listBeq : List CanonTree → List CanonTree → Bool
    | [], [] => true
    | a :: as, b :: bs => CanonTree.beqAux a b && listBeq as bs
    | _, _ => false

theorem CanonTree.beqAux_eq_true_iff :
    ∀ a b : CanonTree, CanonTree.beqAux a b = true ↔ a = b := by
  have h : ∀ n (a b : CanonTree), a.size + b.size ≤ n →
      (CanonTree.beqAux a b = true ↔ a = b) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b hsz
      cases a with | node as => cases b with | node bs =>
      have hlist : ∀ (xs ys : List CanonTree),
          (xs.map CanonTree.size).sum + (ys.map CanonTree.size).sum < n →
          (CanonTree.beqAux.listBeq xs ys = true ↔ xs = ys) := by
        intro xs ys hxy
        induction xs generalizing ys with
        | nil => cases ys <;> simp [CanonTree.beqAux.listBeq]
        | cons x xs ihx =>
          cases ys with
          | nil => simp [CanonTree.beqAux.listBeq]
          | cons y ys =>
            simp only [CanonTree.beqAux.listBeq, Bool.and_eq_true, List.cons.injEq]
            exact and_congr (ih _ (by simp_all; omega) x y le_rfl) (ihx ys (by simp_all; omega))
      simpa [CanonTree.beqAux] using hlist as bs (by simp_all; omega)
  exact fun a b ↦ h (a.size + b.size) a b le_rfl

instance : DecidableEq CanonTree :=
  fun a b ↦ decidable_of_iff (CanonTree.beqAux a b = true) (CanonTree.beqAux_eq_true_iff a b)

/-- Lexicographic strict order test on `CanonTree`. -/
def CanonTree.ltAux : CanonTree → CanonTree → Bool
  | .node cs₁, .node cs₂ => listLtAux cs₁ cs₂
where
  /-- Lexicographic strict order test on lists of `CanonTree` children. -/
  listLtAux : List CanonTree → List CanonTree → Bool
    | [], [] => false
    | [], _ :: _ => true
    | _ :: _, [] => false
    | a :: as, b :: bs =>
      if CanonTree.beqAux a b then listLtAux as bs else CanonTree.ltAux a b

instance : LT CanonTree where
  lt a b := CanonTree.ltAux a b = true

instance : LE CanonTree where
  le a b := a = b ∨ CanonTree.ltAux a b = true

instance : DecidableRel (· < · : CanonTree → CanonTree → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (CanonTree.ltAux a b = true))

instance : DecidableRel (· ≤ · : CanonTree → CanonTree → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (a = b ∨ CanonTree.ltAux a b = true))

private lemma CanonTree.beqAux_self (t : CanonTree) : CanonTree.beqAux t t = true :=
  (CanonTree.beqAux_eq_true_iff t t).mpr rfl

private lemma CanonTree.ltAux_irrefl : ∀ t : CanonTree, CanonTree.ltAux t t = false := by
  rintro ⟨cs⟩
  change CanonTree.ltAux.listLtAux cs cs = false
  induction cs with
  | nil => rfl
  | cons x xs ihx => simp [CanonTree.ltAux.listLtAux, CanonTree.beqAux_self, ihx]

private lemma CanonTree.beqAux_eq_false {a b : CanonTree} (h : a ≠ b) :
    CanonTree.beqAux a b = false :=
  Bool.eq_false_iff.mpr fun ht ↦ h ((CanonTree.beqAux_eq_true_iff a b).mp ht)

private lemma CanonTree.ltAux_asymm_and_trans :
    ∀ n, (∀ a b : CanonTree, a.size + b.size ≤ n →
        CanonTree.ltAux a b = true → CanonTree.ltAux b a = false) ∧
      (∀ a b c : CanonTree, a.size + b.size + c.size ≤ n →
        CanonTree.ltAux a b = true → CanonTree.ltAux b c = true →
        CanonTree.ltAux a c = true) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    refine ⟨fun a b hsz hlt ↦ ?_, fun a b c hsz h1 h2 ↦ ?_⟩
    · cases a with | node as => cases b with | node bs =>
      have hsz' : (as.map CanonTree.size).sum + (bs.map CanonTree.size).sum < n := by
        simp_all; omega
      clear hsz
      change CanonTree.ltAux.listLtAux as bs = true at hlt
      change CanonTree.ltAux.listLtAux bs as = false
      induction as generalizing bs with
      | nil => cases bs <;> simp_all [CanonTree.ltAux.listLtAux]
      | cons a as iha =>
        cases bs with
        | nil => simp [CanonTree.ltAux.listLtAux] at hlt
        | cons b bs =>
          simp only [CanonTree.ltAux.listLtAux] at hlt ⊢
          by_cases hab : a = b
          · subst hab; simp only [CanonTree.beqAux_self, ↓reduceIte] at hlt ⊢
            exact iha bs (by simp_all; omega) hlt
          · simp only [CanonTree.beqAux_eq_false hab, CanonTree.beqAux_eq_false (Ne.symm hab),
              Bool.false_eq_true, ↓reduceIte] at hlt ⊢
            exact (ih (a.size + b.size) (by simp_all; omega)).1 a b le_rfl hlt
    · cases a with | node as => cases b with | node bs => cases c with | node cs =>
      have hsz' : (as.map CanonTree.size).sum + (bs.map CanonTree.size).sum +
          (cs.map CanonTree.size).sum < n := by simp_all; omega
      clear hsz
      change CanonTree.ltAux.listLtAux as bs = true at h1
      change CanonTree.ltAux.listLtAux bs cs = true at h2
      change CanonTree.ltAux.listLtAux as cs = true
      induction as generalizing bs cs with
      | nil => cases bs <;> cases cs <;> simp_all [CanonTree.ltAux.listLtAux]
      | cons a as iha =>
        cases bs with
        | nil => simp [CanonTree.ltAux.listLtAux] at h1
        | cons b bs =>
          cases cs with
          | nil => simp [CanonTree.ltAux.listLtAux] at h2
          | cons c cs =>
            simp only [CanonTree.ltAux.listLtAux] at h1 h2 ⊢
            by_cases hab : a = b
            · subst hab; simp only [CanonTree.beqAux_self, ↓reduceIte] at h1
              by_cases hac : a = c
              · subst hac; simp only [CanonTree.beqAux_self, ↓reduceIte] at h2 ⊢
                exact iha bs cs (by simp_all; omega) h1 h2
              · simpa [CanonTree.beqAux_eq_false hac] using h2
            · simp only [CanonTree.beqAux_eq_false hab, Bool.false_eq_true, ↓reduceIte] at h1
              by_cases hbc : b = c
              · subst hbc; simp only [CanonTree.beqAux_self, ↓reduceIte] at h2
                simpa [CanonTree.beqAux_eq_false hab] using h1
              · simp only [CanonTree.beqAux_eq_false hbc, Bool.false_eq_true, ↓reduceIte] at h2
                by_cases hac : a = c
                · subst hac
                  have hf := (ih (a.size + b.size) (by simp_all; omega)).1 a b le_rfl h1
                  rw [h2] at hf; cases hf
                · simp only [CanonTree.beqAux_eq_false hac, Bool.false_eq_true, ↓reduceIte]
                  exact (ih (a.size + b.size + c.size) (by simp_all; omega)).2 a b c le_rfl h1 h2

private lemma CanonTree.ltAux_total :
    ∀ a b : CanonTree, a = b ∨ CanonTree.ltAux a b = true ∨ CanonTree.ltAux b a = true := by
  have h : ∀ n (a b : CanonTree), a.size + b.size ≤ n →
      a = b ∨ CanonTree.ltAux a b = true ∨ CanonTree.ltAux b a = true := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b hsz
      cases a with | node as => cases b with | node bs =>
      have hsz' : (as.map CanonTree.size).sum + (bs.map CanonTree.size).sum < n := by
        simp_all; omega
      clear hsz
      have hlist : ∀ as bs : List CanonTree,
          (as.map CanonTree.size).sum + (bs.map CanonTree.size).sum < n →
          as = bs ∨ CanonTree.ltAux.listLtAux as bs = true ∨
            CanonTree.ltAux.listLtAux bs as = true := by
        intro xs ys hxy
        induction xs generalizing ys with
        | nil => cases ys with | nil => exact .inl rfl | cons _ _ => exact .inr (.inl rfl)
        | cons x xs ihx =>
          cases ys with
          | nil => exact .inr (.inr rfl)
          | cons y ys =>
            by_cases hxy_eq : x = y
            · subst hxy_eq
              rcases ihx ys (by simp_all; omega) with rfl | h | h
              · exact .inl rfl
              · exact .inr (.inl (by simp [CanonTree.ltAux.listLtAux, CanonTree.beqAux_self, h]))
              · exact .inr (.inr (by simp [CanonTree.ltAux.listLtAux, CanonTree.beqAux_self, h]))
            · rcases ih (x.size + y.size) (by simp_all; omega) x y le_rfl with rfl | h1 | h2
              · exact (hxy_eq rfl).elim
              · exact .inr (.inl (by
                  simp [CanonTree.ltAux.listLtAux, CanonTree.beqAux_eq_false hxy_eq, h1]))
              · exact .inr (.inr (by
                  simp [CanonTree.ltAux.listLtAux, CanonTree.beqAux_eq_false (Ne.symm hxy_eq), h2]))
      rcases hlist as bs hsz' with rfl | h1 | h2
      · exact .inl rfl
      · exact .inr (.inl h1)
      · exact .inr (.inr h2)
  exact fun a b ↦ h (a.size + b.size) a b le_rfl

instance : LinearOrder CanonTree where
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | hab; · exact hbc
    rcases hbc with rfl | hbc; · exact Or.inr hab
    exact Or.inr ((CanonTree.ltAux_asymm_and_trans _).2 a b c le_rfl hab hbc)
  le_antisymm a b hab hba := by
    rcases hab with rfl | hab; · rfl
    rcases hba with rfl | hba; · rfl
    have hf := (CanonTree.ltAux_asymm_and_trans _).1 a b le_rfl hab
    rw [hba] at hf; cases hf
  le_total a b := by
    rcases CanonTree.ltAux_total a b with rfl | h | h
    · exact .inl (.inl rfl)
    · exact .inl (.inr h)
    · exact .inr (.inr h)
  lt_iff_le_not_ge a b := by
    refine ⟨fun hab ↦ ⟨.inr hab, fun hba ↦ ?_⟩, fun ⟨h, hn⟩ ↦ ?_⟩
    · rcases hba with rfl | hba
      · have hi := CanonTree.ltAux_irrefl b
        change CanonTree.ltAux b b = true at hab; rw [hab] at hi; cases hi
      · have hf := (CanonTree.ltAux_asymm_and_trans _).1 a b le_rfl hab
        have hba' : CanonTree.ltAux b a = true := hba; rw [hba'] at hf; cases hf
    · rcases h with rfl | hab; · exact (hn (.inl rfl)).elim
      exact hab
  toDecidableLE := inferInstance
  toDecidableLT := inferInstance
  toDecidableEq := inferInstance

/-- Sortedness predicate for `CanonTree`: every node's children list is sorted in ascending
order and recursively canonical. -/
def CanonTree.IsCanon : CanonTree → Prop
  | .node cs => cs.Pairwise (· ≤ ·) ∧ listCanon cs
where
  /-- Recursive canonicality predicate on lists of `CanonTree` children. -/
  listCanon : List CanonTree → Prop
    | [] => True
    | c :: cs => c.IsCanon ∧ listCanon cs

private lemma CanonTree.listCanon_iff_forall (cs : List CanonTree) :
    CanonTree.IsCanon.listCanon cs ↔ ∀ c ∈ cs, c.IsCanon := by
  induction cs with
  | nil => simp [CanonTree.IsCanon.listCanon]
  | cons c cs ih => simp [CanonTree.IsCanon.listCanon, ih]

@[simp]
theorem CanonTree.isCanon_node {cs : List CanonTree} :
    (CanonTree.node cs).IsCanon ↔ cs.Pairwise (· ≤ ·) ∧ ∀ c ∈ cs, c.IsCanon := by
  rw [CanonTree.IsCanon, CanonTree.listCanon_iff_forall]

private lemma subtreeVerts_child_ssubset {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r v c : V} (hvc : hT.IsChild r v c) :
    subtreeVerts T hT r c ⊂ subtreeVerts T hT r v :=
  ⟨fun _ hw ↦ hT.isAncestor_trans hvc.isAncestor hw,
    fun hsub ↦ hT.notMem_sector_of_isChild hvc (hsub (self_mem_subtreeVerts hT r v))⟩

private lemma ncard_subtreeVerts_lt_of_isChild {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r v c : V} (hvc : hT.IsChild r v c) :
    (subtreeVerts T hT r c).ncard < (subtreeVerts T hT r v).ncard :=
  Set.ncard_lt_ncard (subtreeVerts_child_ssubset hT hvc) (Set.toFinite _)

private lemma natCard_subtreeVerts_lt {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r c : V} (hc : c ∈ T.neighborSet r) :
    Nat.card (subtreeVerts T hT r c) < Nat.card V := by
  classical
  have _ := Fintype.ofFinite V
  have hss : subtreeVerts T hT r c ⊂ Set.univ :=
    ⟨Set.subset_univ _, fun h ↦ hT.root_notMem_subtreeVerts_neighborSet hc (h (Set.mem_univ r))⟩
  have hlt := Set.toFinset_ssubset_toFinset.mpr hss
  have h1 : Nat.card (subtreeVerts T hT r c) = (subtreeVerts T hT r c).toFinset.card := by
    rw [Nat.card_eq_fintype_card, Set.toFinset_card]
  have h2 : Nat.card V = (Set.univ : Set V).toFinset.card := by
    rw [Nat.card_eq_fintype_card]; simp
  rw [h1, h2]
  exact Finset.card_lt_card hlt

/-- Edmonds' canonical nested sorted-list label of vertex `v` in a finite tree `T` rooted at `r`.
Leaves receive `CanonTree.node []`, and internal vertices receive `CanonTree.node` applied to the
sorted list of canonical labels of their children. -/
noncomputable def canonLabel {V : Type*} [Finite V] (T : SimpleGraph V) (hT : T.IsTree)
    (r v : V) : CanonTree :=
  let _ := Fintype.ofFinite V
  let _ : DecidableRel T.Adj := Classical.decRel T.Adj
  let _ : DecidablePred (hT.IsChild r v) := Classical.decPred _
  let labels := (hT.childrenFinset r v).toList.attach.map fun c ↦
    if _ : hT.IsChild r v c.val then canonLabel T hT r c.val else CanonTree.node []
  CanonTree.node (labels.mergeSort (· ≤ ·))
termination_by (subtreeVerts T hT r v).ncard
decreasing_by
  exact ncard_subtreeVerts_lt_of_isChild hT ‹_›

private lemma canonLabel_aux_eq {V : Type*} [Finite V] (T : SimpleGraph V) (hT : T.IsTree)
    (r v : V) :
    let _ := Fintype.ofFinite V
    let _ : DecidableRel T.Adj := Classical.decRel T.Adj
    canonLabel T hT r v =
      CanonTree.node
        (((hT.childrenFinset r v).toList.map (canonLabel T hT r)).mergeSort (· ≤ ·)) := by
  let _ := Fintype.ofFinite V
  let _ : DecidableRel T.Adj := Classical.decRel T.Adj
  let _ : DecidablePred (hT.IsChild r v) := Classical.decPred _
  dsimp only
  rw [canonLabel]
  dsimp only
  congr 1
  congr 1
  have hl :
      (hT.childrenFinset r v).toList.map (canonLabel T hT r) =
      (hT.childrenFinset r v).toList.attach.map fun c ↦ canonLabel T hT r c.val := by
    simp only [List.map_attach_eq_pmap, List.pmap_eq_map]
  rw [hl]
  refine List.map_congr_left fun c _ ↦ ?_
  have hchild : hT.IsChild r v c.val :=
    (hT.mem_childrenFinset_iff).mp (Finset.mem_toList.mp c.property)
  simp [hchild]

/-- Multiset characterization of `canonLabel`: `canonLabel T hT r v` is `CanonTree.node cs`
where `cs` is sorted (`Pairwise (· ≤ ·)`) and as a multiset equals the image of `hT.children r v`
under `canonLabel T hT r`. -/
theorem canonLabel_eq_node_sort {V : Type*} [Finite V] (T : SimpleGraph V) (hT : T.IsTree)
    (r v : V) [Fintype (hT.children r v)] :
    canonLabel T hT r v =
      CanonTree.node
        (Multiset.sort ((hT.children r v).toFinset.val.map (canonLabel T hT r)) (· ≤ ·)) := by
  classical
  let _ := Fintype.ofFinite V
  let _ : DecidableRel T.Adj := Classical.decRel T.Adj
  set s := hT.childrenFinset r v
  have hfin_eq : (hT.children r v).toFinset = s := by ext c; simp [s]
  rw [hfin_eq]
  change canonLabel T hT r v =
    CanonTree.node (Multiset.sort (s.val.map (canonLabel T hT r)) (· ≤ ·))
  rw [canonLabel_aux_eq T hT r v]; congr 1
  have hperm1 : List.Perm (s.toList.map (canonLabel T hT r))
      (Multiset.sort (s.val.map (canonLabel T hT r)) (· ≤ ·)) := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← Multiset.map_coe, Finset.coe_toList]
  exact ((List.mergeSort_perm _ _).trans hperm1).eq_of_pairwise'
    (List.pairwise_mergeSort' (· ≤ ·) _) (Multiset.pairwise_sort _ _)

/-- Every `canonLabel T hT r v` satisfies `CanonTree.IsCanon`. -/
theorem isCanon_canonLabel {V : Type*} [Finite V] (T : SimpleGraph V) (hT : T.IsTree)
    (r v : V) : (canonLabel T hT r v).IsCanon := by
  classical
  let _ := Fintype.ofFinite V
  let _ : DecidableRel T.Adj := Classical.decRel T.Adj
  suffices ∀ n v, (subtreeVerts T hT r v).ncard ≤ n → (canonLabel T hT r v).IsCanon from
    this _ v le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hle
    rw [canonLabel_aux_eq T hT r v, CanonTree.isCanon_node]
    refine ⟨List.pairwise_mergeSort' _ _, fun t ht ↦ ?_⟩
    rw [List.mem_mergeSort, List.mem_map] at ht
    obtain ⟨c, hc, rfl⟩ := ht
    have hchild : hT.IsChild r v c := (hT.mem_childrenFinset_iff).mp (Finset.mem_toList.mp hc)
    exact ih _ (lt_of_lt_of_le (ncard_subtreeVerts_lt_of_isChild hT hchild) hle) c le_rfl

/-- Child relation in `subtreeGraph T hT r v` matches the child relation in `T` restricted to
`subtreeVerts T hT r v`. -/
theorem IsTree.isChild_subtreeGraph_iff {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (r v : V) (x y : subtreeVerts T hT r v) :
    (hT.isTree_subtreeGraph r v).IsChild ⟨v, self_mem_subtreeVerts hT r v⟩ x y ↔
      hT.IsChild r x.val y.val := by
  have hS := hT.isTree_subtreeGraph r v
  have hdist : ∀ z : subtreeVerts T hT r v,
      (subtreeGraph T hT r v).dist ⟨v, self_mem_subtreeVerts hT r v⟩ z = T.dist v z.val := by
    intro z
    have hp : ((hS.uniquePath ⟨v, self_mem_subtreeVerts hT r v⟩ z).map
        (Embedding.induce (G := T) (subtreeVerts T hT r v)).toHom).IsPath :=
      (hS.uniquePath_isPath _ z).map Subtype.val_injective
    have heq := hT.uniquePath_eq_of_isPath hp
    change _ = T.dist
      ((Embedding.induce (G := T) (subtreeVerts T hT r v)).toHom
        ⟨v, self_mem_subtreeVerts hT r v⟩)
      ((Embedding.induce (G := T) (subtreeVerts T hT r v)).toHom z)
    rw [← hS.uniquePath_length_eq_dist, ← hT.uniquePath_length_eq_dist, ← heq, Walk.length_map]
  have hdx := hdist x
  have hdy := hdist y
  rw [hS.isChild_iff_adj_and_dist_eq, hT.isChild_iff_adj_and_dist_eq, hdx, hdy]
  simp only [induce_adj]
  have hrv := hT.isAncestor_iff_dist_add_dist_eq.mp x.property
  have hry := hT.isAncestor_iff_dist_add_dist_eq.mp y.property
  constructor <;> rintro ⟨hadj, hd⟩ <;> exact ⟨hadj, by omega⟩

/-- Canonical labeling on `subtreeGraph T hT r v` rooted at `⟨v, ...⟩` coincides with `canonLabel`
in the ambient tree `(T, r)`. -/
@[simp]
theorem canonLabel_subtreeGraph {V : Type*} [Finite V] (T : SimpleGraph V) (hT : T.IsTree)
    (r v : V) (w : subtreeVerts T hT r v) :
    canonLabel (subtreeGraph T hT r v) (hT.isTree_subtreeGraph r v)
      ⟨v, self_mem_subtreeVerts hT r v⟩ w = canonLabel T hT r w.val := by
  classical
  have _ := Fintype.ofFinite V
  let v₀ : subtreeVerts T hT r v := ⟨v, self_mem_subtreeVerts hT r v⟩
  let hS := hT.isTree_subtreeGraph r v
  suffices ∀ n (w : subtreeVerts T hT r v), (subtreeVerts T hT r w.val).ncard ≤ n →
      canonLabel (subtreeGraph T hT r v) hS v₀ w = canonLabel T hT r w.val from this _ w le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hle
    rw [canonLabel_eq_node_sort (subtreeGraph T hT r v) hS v₀ w,
      canonLabel_eq_node_sort T hT r w.val]
    congr 1; apply congrArg (fun m ↦ Multiset.sort m (· ≤ ·)); ext t
    have hc1 : ∀ c : subtreeVerts T hT r v, c ∈ (hS.children v₀ w).toFinset →
        canonLabel (subtreeGraph T hT r v) hS v₀ c = canonLabel T hT r c.val := by
      intro c hc
      have hchild := (hT.isChild_subtreeGraph_iff r v w c).mp
        ((Set.mem_toFinset.trans hS.mem_children_iff).mp hc)
      exact ih _ (lt_of_lt_of_le (ncard_subtreeVerts_lt_of_isChild hT hchild) hle) c le_rfl
    simp only [Multiset.count_map]
    change ((hS.children v₀ w).toFinset.filter
        (fun x ↦ t = canonLabel (subtreeGraph T hT r v) hS v₀ x)).card =
      ((hT.children r w.val).toFinset.filter (fun x ↦ t = canonLabel T hT r x)).card
    refine Finset.card_bij (fun c _ ↦ c.val) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro c hc
      simp only [Finset.mem_filter, Set.mem_toFinset, IsTree.mem_children_iff] at hc ⊢
      refine ⟨(hT.isChild_subtreeGraph_iff r v w c).mp hc.1, ?_⟩
      rw [← hc1 c (by simpa [IsTree.mem_children_iff] using hc.1), hc.2]
    · intro c hc
      simp only [Finset.mem_filter, Set.mem_toFinset, IsTree.mem_children_iff] at hc
      refine ⟨⟨c, hT.mem_subtreeVerts_of_isChild w.property hc.1⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Set.mem_toFinset, IsTree.mem_children_iff]
      have hchildS := (hT.isChild_subtreeGraph_iff r v w
        ⟨c, hT.mem_subtreeVerts_of_isChild w.property hc.1⟩).mpr hc.1
      exact ⟨hchildS, by rw [hc1 _ (by simpa [IsTree.mem_children_iff] using hchildS)]; exact hc.2⟩

private def rootedTreeIsoChildrenEquiv {V₁ V₂ : Type*}
    {T₁ : SimpleGraph V₁} (hT₁ : T₁.IsTree) {r₁ : V₁}
    {T₂ : SimpleGraph V₂} (hT₂ : T₂.IsTree) {r₂ : V₂}
    (φ : RootedTreeIso T₁ r₁ T₂ r₂) (v : V₁) :
    hT₁.children r₁ v ≃ hT₂.children r₂ (φ v) where
  toFun c := ⟨φ c.val, by
    rw [IsTree.mem_children_iff, hT₂.isChild_iff_adj_and_dist_eq]
    have hc := hT₁.isChild_iff_adj_and_dist_eq.mp ((hT₁.mem_children_iff).mp c.property)
    refine ⟨(φ.map_adj_iff v c.val).mpr hc.1, ?_⟩
    have hd1 : T₂.dist r₂ (φ c.val) = T₁.dist r₁ c.val := by
      simpa [φ.map_root] using φ.val.dist_eq r₁ c.val
    have hd2 : T₂.dist r₂ (φ v) = T₁.dist r₁ v := by simpa [φ.map_root] using φ.val.dist_eq r₁ v
    rw [hd1, hd2, hc.2]⟩
  invFun c := ⟨φ.symm c.val, by
    rw [IsTree.mem_children_iff, hT₁.isChild_iff_adj_and_dist_eq]
    have hc := hT₂.isChild_iff_adj_and_dist_eq.mp ((hT₂.mem_children_iff).mp c.property)
    have hadj : T₁.Adj v (φ.symm c.val) := by
      simpa [φ.symm_apply_apply] using (φ.symm.map_adj_iff (φ v) c.val).mpr hc.1
    refine ⟨hadj, ?_⟩
    have hd1 : T₁.dist r₁ (φ.symm c.val) = T₂.dist r₂ c.val := by
      simpa [φ.symm.map_root] using φ.symm.val.dist_eq r₂ c.val
    have hd2 : T₁.dist r₁ v = T₂.dist r₂ (φ v) :=
      (by simpa [φ.map_root] using φ.val.dist_eq r₁ v : T₂.dist r₂ (φ v) = T₁.dist r₁ v).symm
    rw [hd1, hd2, hc.2]⟩
  left_inv c := Subtype.ext (φ.symm_apply_apply c.val)
  right_inv c := Subtype.ext (φ.apply_symm_apply c.val)

/-- Any rooted tree isomorphism preserves `canonLabel`. -/
theorem canonLabel_map_rootedTreeIso {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {T₁ : SimpleGraph V₁} (hT₁ : T₁.IsTree) {r₁ : V₁}
    {T₂ : SimpleGraph V₂} (hT₂ : T₂.IsTree) {r₂ : V₂}
    (φ : RootedTreeIso T₁ r₁ T₂ r₂) (v : V₁) :
    canonLabel T₂ hT₂ r₂ (φ v) = canonLabel T₁ hT₁ r₁ v := by
  classical
  have _ := Fintype.ofFinite V₁; have _ := Fintype.ofFinite V₂
  suffices ∀ n (v : V₁), (subtreeVerts T₁ hT₁ r₁ v).ncard ≤ n →
      canonLabel T₂ hT₂ r₂ (φ v) = canonLabel T₁ hT₁ r₁ v from this _ v le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hle
    rw [canonLabel_eq_node_sort T₂ hT₂ r₂ (φ v), canonLabel_eq_node_sort T₁ hT₁ r₁ v]
    congr 1; apply congrArg (fun m ↦ Multiset.sort m (· ≤ ·)); ext t
    let e := rootedTreeIsoChildrenEquiv hT₁ hT₂ φ v
    have he_eq : ∀ c : hT₁.children r₁ v,
        canonLabel T₂ hT₂ r₂ (φ c.val) = canonLabel T₁ hT₁ r₁ c.val := fun c ↦
      ih _ (lt_of_lt_of_le
        (ncard_subtreeVerts_lt_of_isChild hT₁ ((hT₁.mem_children_iff).mp c.property))
        hle) c.val le_rfl
    simp only [Multiset.count_map]
    change ((hT₂.children r₂ (φ v)).toFinset.filter (fun x ↦ t = canonLabel T₂ hT₂ r₂ x)).card =
      ((hT₁.children r₁ v).toFinset.filter (fun x ↦ t = canonLabel T₁ hT₁ r₁ x)).card
    refine Finset.card_bij (fun y _ ↦ φ.symm y) ?_ (fun _ _ _ _ h ↦ φ.symm.val.injective h) ?_
    · intro y hy
      simp only [Finset.mem_filter, Set.mem_toFinset] at hy ⊢
      let c : hT₁.children r₁ v := e.symm ⟨y, hy.1⟩
      have hec : φ c.val = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy.1⟩)
      exact ⟨c.property, by rw [show φ.symm y = c.val from rfl, ← he_eq c, hec]; exact hy.2⟩
    · intro x hx
      simp only [Finset.mem_filter, Set.mem_toFinset] at hx
      let c : hT₁.children r₁ v := ⟨x, hx.1⟩
      refine ⟨(e c).val, ?_, φ.symm_apply_apply x⟩
      simp only [Finset.mem_filter, Set.mem_toFinset]
      exact ⟨(e c).property, by change t = canonLabel T₂ hT₂ r₂ (φ c.val); rw [he_eq c]; exact hx.2⟩

private lemma exists_neighbor_equiv_of_canonLabel_eq {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {T₁ : SimpleGraph V₁} (hT₁ : T₁.IsTree) {r₁ : V₁}
    {T₂ : SimpleGraph V₂} (hT₂ : T₂.IsTree) {r₂ : V₂}
    (heq : canonLabel T₁ hT₁ r₁ r₁ = canonLabel T₂ hT₂ r₂ r₂) :
    ∃ σ : T₁.neighborSet r₁ ≃ T₂.neighborSet r₂,
      ∀ c : T₁.neighborSet r₁, canonLabel T₂ hT₂ r₂ (σ c).val = canonLabel T₁ hT₁ r₁ c.val := by
  classical
  have _ := Fintype.ofFinite V₁; have _ := Fintype.ofFinite V₂
  rw [canonLabel_eq_node_sort T₁ hT₁ r₁ r₁, canonLabel_eq_node_sort T₂ hT₂ r₂ r₂] at heq
  have hms :
      ((hT₁.children r₁ r₁).toFinset.val.map (canonLabel T₁ hT₁ r₁)) =
      ((hT₂.children r₂ r₂).toFinset.val.map (canonLabel T₂ hT₂ r₂)) := by
    rw [← Multiset.sort_eq ((hT₁.children r₁ r₁).toFinset.val.map (canonLabel T₁ hT₁ r₁)) (· ≤ ·),
      CanonTree.node.inj heq, Multiset.sort_eq]
  have hchild_eq₁ : (hT₁.children r₁ r₁).toFinset = T₁.neighborFinset r₁ := by
    ext c; simp [hT₁.isChild_root_iff_mem_neighborSet]
  have hchild_eq₂ : (hT₂.children r₂ r₂).toFinset = T₂.neighborFinset r₂ := by
    ext c; simp [hT₂.isChild_root_iff_mem_neighborSet]
  rw [hchild_eq₁, hchild_eq₂] at hms
  have hcard : ∀ t : CanonTree,
      ((T₁.neighborFinset r₁).filter (fun c ↦ canonLabel T₁ hT₁ r₁ c = t)).card =
      ((T₂.neighborFinset r₂).filter (fun d ↦ canonLabel T₂ hT₂ r₂ d = t)).card := by
    intro t; have hc := congrArg (Multiset.count t) hms; simp only [Multiset.count_map] at hc
    simpa [Finset.card_def, eq_comm] using hc
  let f₁ (t : CanonTree) := (T₁.neighborFinset r₁).filter (fun c ↦ canonLabel T₁ hT₁ r₁ c = t)
  let f₂ (t : CanonTree) := (T₂.neighborFinset r₂).filter (fun d ↦ canonLabel T₂ hT₂ r₂ d = t)
  have e_fiber : ∀ t : CanonTree, f₁ t ≃ f₂ t :=
    fun t ↦ Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcard t)
  let eL : T₁.neighborSet r₁ ≃ Σ t : CanonTree, f₁ t :=
    { toFun := fun c ↦ ⟨canonLabel T₁ hT₁ r₁ c.val, ⟨c.val, Finset.mem_filter.mpr
        ⟨(mem_neighborFinset T₁ r₁ c.val).mpr c.property, rfl⟩⟩⟩
      invFun := fun p ↦
        ⟨p.2.val, (mem_neighborFinset T₁ r₁ _).mp (Finset.mem_filter.mp p.2.property).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨t, ⟨c, hc⟩⟩ ↦ by
        have hct : canonLabel T₁ hT₁ r₁ c = t := (Finset.mem_filter.mp hc).2
        subst hct; rfl }
  let eR : (Σ t : CanonTree, f₂ t) ≃ T₂.neighborSet r₂ :=
    { toFun := fun p ↦
        ⟨p.2.val, (mem_neighborFinset T₂ r₂ _).mp (Finset.mem_filter.mp p.2.property).1⟩
      invFun := fun d ↦ ⟨canonLabel T₂ hT₂ r₂ d.val, ⟨d.val, Finset.mem_filter.mpr
        ⟨(mem_neighborFinset T₂ r₂ d.val).mpr d.property, rfl⟩⟩⟩
      left_inv := fun ⟨t, ⟨d, hd⟩⟩ ↦ by
        have hdt : canonLabel T₂ hT₂ r₂ d = t := (Finset.mem_filter.mp hd).2
        subst hdt; rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨eL.trans ((Equiv.sigmaCongrRight e_fiber).trans eR), fun c ↦ ?_⟩
  exact (Finset.mem_filter.mp (e_fiber (canonLabel T₁ hT₁ r₁ c.val)
    ⟨c.val, Finset.mem_filter.mpr
      ⟨(mem_neighborFinset T₁ r₁ c.val).mpr c.property, rfl⟩⟩).property).2

private lemma nonempty_rootedTreeIso_of_canonLabel_eq_aux :
    ∀ n : ℕ, ∀ {W₁ W₂ : Type*} [Finite W₁] [Finite W₂]
      {G₁ : SimpleGraph W₁} (hG₁ : G₁.IsTree) {o₁ : W₁}
      {G₂ : SimpleGraph W₂} (hG₂ : G₂.IsTree) {o₂ : W₂},
      Nat.card W₁ ≤ n →
      canonLabel G₁ hG₁ o₁ o₁ = canonLabel G₂ hG₂ o₂ o₂ →
      Nonempty (RootedTreeIso G₁ o₁ G₂ o₂) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W₁ W₂ _ _ G₁ hG₁ o₁ G₂ hG₂ o₂ hle hcanon
    classical
    obtain ⟨σ, hσ⟩ := exists_neighbor_equiv_of_canonLabel_eq hG₁ hG₂ hcanon
    have hsub : ∀ c : G₁.neighborSet o₁,
        Nonempty (RootedTreeIso
          (subtreeGraph G₁ hG₁ o₁ c.val) ⟨c.val, self_mem_subtreeVerts hG₁ o₁ c.val⟩
          (subtreeGraph G₂ hG₂ o₂ (σ c).val)
          ⟨(σ c).val, self_mem_subtreeVerts hG₂ o₂ (σ c).val⟩) := by
      intro c
      have hcard_lt : Nat.card (subtreeVerts G₁ hG₁ o₁ c.val) < Nat.card W₁ :=
        natCard_subtreeVerts_lt hG₁ c.property
      have hcanon_c :
          canonLabel (subtreeGraph G₁ hG₁ o₁ c.val) (hG₁.isTree_subtreeGraph o₁ c.val)
            ⟨c.val, self_mem_subtreeVerts hG₁ o₁ c.val⟩
            ⟨c.val, self_mem_subtreeVerts hG₁ o₁ c.val⟩ =
          canonLabel (subtreeGraph G₂ hG₂ o₂ (σ c).val) (hG₂.isTree_subtreeGraph o₂ (σ c).val)
            ⟨(σ c).val, self_mem_subtreeVerts hG₂ o₂ (σ c).val⟩
            ⟨(σ c).val, self_mem_subtreeVerts hG₂ o₂ (σ c).val⟩ := by
        rw [canonLabel_subtreeGraph, canonLabel_subtreeGraph]; exact (hσ c).symm
      exact ih _ (lt_of_lt_of_le hcard_lt hle)
        (hG₁.isTree_subtreeGraph o₁ c.val) (hG₂.isTree_subtreeGraph o₂ (σ c).val) le_rfl hcanon_c
    exact ⟨glueRootedTreeIso hG₁ hG₂ σ fun c ↦ Classical.choice (hsub c)⟩

/-- If two finite rooted trees have the same canonical label at their roots, they are
rooted-isomorphic. -/
theorem nonempty_rootedTreeIso_of_canonLabel_eq {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {T₁ : SimpleGraph V₁} (hT₁ : T₁.IsTree) {r₁ : V₁}
    {T₂ : SimpleGraph V₂} (hT₂ : T₂.IsTree) {r₂ : V₂}
    (heq : canonLabel T₁ hT₁ r₁ r₁ = canonLabel T₂ hT₂ r₂ r₂) :
    Nonempty (RootedTreeIso T₁ r₁ T₂ r₂) :=
  nonempty_rootedTreeIso_of_canonLabel_eq_aux (Nat.card V₁) hT₁ hT₂ le_rfl heq

/-- **Edmonds' Isomorphism Theorem**: two finite rooted trees have equal canonical nested-list
labels at their roots if and only if they are rooted-isomorphic. -/
theorem canonLabel_eq_iff_nonempty_rootedTreeIso {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {T₁ : SimpleGraph V₁} (hT₁ : T₁.IsTree) {r₁ : V₁}
    {T₂ : SimpleGraph V₂} (hT₂ : T₂.IsTree) {r₂ : V₂} :
    canonLabel T₁ hT₁ r₁ r₁ = canonLabel T₂ hT₂ r₂ r₂ ↔ Nonempty (RootedTreeIso T₁ r₁ T₂ r₂) :=
  ⟨nonempty_rootedTreeIso_of_canonLabel_eq hT₁ hT₂, fun ⟨φ⟩ ↦ by
    simpa [φ.map_root] using (canonLabel_map_rootedTreeIso hT₁ hT₂ φ r₁).symm⟩

end EdmondsCanonical

/-! ### 3. Colbourn–Booth Orbit-Partition Theorem -/

section ColbournBooth

/-- The list of canonical subtree labels along the unique path from root `r` to `v`. -/
noncomputable def rootPathLabels {V : Type*} [Finite V] (T : SimpleGraph V) (hT : T.IsTree)
    (r v : V) : List CanonTree :=
  (hT.uniquePath r v).support.map (canonLabel T hT r)

theorem rootPathLabels_def {V : Type*} [Finite V] (T : SimpleGraph V) (hT : T.IsTree)
    (r v : V) :
    rootPathLabels T hT r v = (hT.uniquePath r v).support.map (canonLabel T hT r) := rfl

@[simp]
theorem rootPathLabels_root {V : Type*} [Finite V] (T : SimpleGraph V) (hT : T.IsTree)
    (r : V) : rootPathLabels T hT r r = [canonLabel T hT r r] := by
  simp [rootPathLabels]

private lemma rootPathLabels_head? {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (r v : V) : (rootPathLabels T hT r v).head? = some (canonLabel T hT r r) := by
  rw [rootPathLabels]
  cases hp : hT.uniquePath r v with
  | nil => simp
  | cons _ _ => simp

theorem support_uniquePath_map_iso {V₁ V₂ : Type*}
    {T₁ : SimpleGraph V₁} (hT₁ : T₁.IsTree) {r₁ : V₁}
    {T₂ : SimpleGraph V₂} (hT₂ : T₂.IsTree) {r₂ : V₂}
    (φ : RootedTreeIso T₁ r₁ T₂ r₂) (v : V₁) :
    (hT₂.uniquePath r₂ (φ v)).support = (hT₁.uniquePath r₁ v).support.map φ := by
  have hpath : ((hT₁.uniquePath r₁ v).map φ.val.toHom).IsPath :=
    (hT₁.uniquePath_isPath r₁ v).map φ.val.injective
  have hpath_eq : ((hT₁.uniquePath r₁ v).map φ.val.toHom).copy φ.map_root rfl =
      hT₂.uniquePath r₂ (φ v) :=
    hT₂.uniquePath_eq_of_isPath ((Walk.isPath_copy _ _ _).mpr hpath)
  have hsupp := congrArg Walk.support hpath_eq.symm
  rw [Walk.support_copy, Walk.support_map] at hsupp
  exact hsupp

/-- Any automorphism `φ ∈ rootedAutSubgroup T r` preserves `rootPathLabels`. -/
theorem rootPathLabels_map_rootedAut {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} {φ : T ≃g T} (hφ : φ ∈ rootedAutSubgroup T r) (v : V) :
    rootPathLabels T hT r (φ v) = rootPathLabels T hT r v := by
  let ψ : RootedTreeIso T r T r := ⟨φ, hφ⟩
  change rootPathLabels T hT r (ψ v) = rootPathLabels T hT r v
  rw [rootPathLabels, rootPathLabels, support_uniquePath_map_iso hT hT ψ v, List.map_map]
  exact List.map_congr_left fun w _ ↦ canonLabel_map_rootedTreeIso hT hT ψ w

private lemma rootPathLabels_cons_child {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r c w : V} (hc : c ∈ T.neighborSet r)
    (hw : w ∈ subtreeVerts T hT r c) :
    rootPathLabels T hT r w =
      canonLabel T hT r r ::
        rootPathLabels (subtreeGraph T hT r c) (hT.isTree_subtreeGraph r c)
          ⟨c, self_mem_subtreeVerts hT r c⟩ ⟨w, hw⟩ := by
  let S := subtreeVerts T hT r c
  let c₀ : S := ⟨c, self_mem_subtreeVerts hT r c⟩
  let hS := hT.isTree_subtreeGraph r c
  have hcw_path : ((hS.uniquePath c₀ ⟨w, hw⟩).map (Embedding.induce (G := T) S).toHom).IsPath :=
    (hS.uniquePath_isPath c₀ ⟨w, hw⟩).map Subtype.val_injective
  have hcw_eq : (hS.uniquePath c₀ ⟨w, hw⟩).map (Embedding.induce (G := T) S).toHom =
      hT.uniquePath c w :=
    hT.uniquePath_eq_of_isPath hcw_path
  have hcw_supp : (hT.uniquePath c w).support =
      (hS.uniquePath c₀ ⟨w, hw⟩).support.map Subtype.val := by
    have hs := congrArg Walk.support hcw_eq
    rw [Walk.support_map] at hs
    exact hs.symm
  have hadj : T.Adj r c := (mem_neighborSet T r c).mp hc
  have hrc : hT.uniquePath r c = Walk.cons hadj .nil :=
    (hT.uniquePath_eq_of_isPath (Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne]))).symm
  have hsplit := hT.uniquePath_append_of_mem_support hw
  rw [rootPathLabels, ← hsplit, hrc, Walk.cons_append, Walk.nil_append, Walk.support_cons,
    List.map_cons, hcw_supp, List.map_map, rootPathLabels]
  congr 1
  exact List.map_congr_left fun x _ ↦ (canonLabel_subtreeGraph T hT r c x).symm

private def transportSubtreeIsoRight {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {r : V}
    {c₁ c₂ c₂' : T.neighborSet r} (h : c₂ = c₂')
    (ψ : RootedTreeIso (subtreeGraph T hT r c₁.val) ⟨c₁.val, self_mem_subtreeVerts hT r c₁.val⟩
      (subtreeGraph T hT r c₂.val) ⟨c₂.val, self_mem_subtreeVerts hT r c₂.val⟩) :
    RootedTreeIso (subtreeGraph T hT r c₁.val) ⟨c₁.val, self_mem_subtreeVerts hT r c₁.val⟩
      (subtreeGraph T hT r c₂'.val) ⟨c₂'.val, self_mem_subtreeVerts hT r c₂'.val⟩ := by
  subst h; exact ψ

private lemma transportSubtreeIsoRight_val {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {r : V}
    {c₁ c₂ c₂' : T.neighborSet r} (h : c₂ = c₂')
    (ψ : RootedTreeIso (subtreeGraph T hT r c₁.val) ⟨c₁.val, self_mem_subtreeVerts hT r c₁.val⟩
      (subtreeGraph T hT r c₂.val) ⟨c₂.val, self_mem_subtreeVerts hT r c₂.val⟩)
    (x : subtreeVerts T hT r c₁.val) :
    (transportSubtreeIsoRight hT h ψ x).val = (ψ x).val := by
  subst h; rfl

private noncomputable def swapSubtreeChildIso {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} (c₁ c₂ : T.neighborSet r)
    (ψ : RootedTreeIso (subtreeGraph T hT r c₁.val) ⟨c₁.val, self_mem_subtreeVerts hT r c₁.val⟩
      (subtreeGraph T hT r c₂.val) ⟨c₂.val, self_mem_subtreeVerts hT r c₂.val⟩)
    (c : T.neighborSet r) :
    RootedTreeIso (subtreeGraph T hT r c.val) ⟨c.val, self_mem_subtreeVerts hT r c.val⟩
      (subtreeGraph T hT r (let _ := Classical.decEq V; Equiv.swap c₁ c₂ c).val)
      ⟨(let _ := Classical.decEq V; Equiv.swap c₁ c₂ c).val,
        self_mem_subtreeVerts hT r (let _ := Classical.decEq V; Equiv.swap c₁ c₂ c).val⟩ := by
  classical
  exact if h1 : c = c₁ then
    by subst h1; exact transportSubtreeIsoRight hT (Equiv.swap_apply_left c c₂).symm ψ
  else if h2 : c = c₂ then
    by subst h2; exact transportSubtreeIsoRight hT (Equiv.swap_apply_right c₁ c).symm ψ.symm
  else
    transportSubtreeIsoRight hT (Equiv.swap_apply_of_ne_of_ne h1 h2).symm
      (RootedTreeIso.refl _ _)

private noncomputable def swapSubtreeAut {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {r : V}
    (c₁ c₂ : T.neighborSet r)
    (ψ : RootedTreeIso (subtreeGraph T hT r c₁.val) ⟨c₁.val, self_mem_subtreeVerts hT r c₁.val⟩
      (subtreeGraph T hT r c₂.val) ⟨c₂.val, self_mem_subtreeVerts hT r c₂.val⟩) :
    rootedAutSubgroup T r :=
  let _ := Classical.decEq V
  let g := glueRootedTreeIso hT hT (Equiv.swap c₁ c₂) (swapSubtreeChildIso hT c₁ c₂ ψ)
  ⟨g.val, g.property⟩

private lemma swapSubtreeAut_apply_mem {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {r : V}
    (c₁ c₂ : T.neighborSet r)
    (ψ : RootedTreeIso (subtreeGraph T hT r c₁.val) ⟨c₁.val, self_mem_subtreeVerts hT r c₁.val⟩
      (subtreeGraph T hT r c₂.val) ⟨c₂.val, self_mem_subtreeVerts hT r c₂.val⟩)
    (x : subtreeVerts T hT r c₁.val) :
    (swapSubtreeAut hT c₁ c₂ ψ).val x.val = (ψ x).val := by
  classical
  change (glueRootedTreeIso hT hT (Equiv.swap c₁ c₂)
    (swapSubtreeChildIso hT c₁ c₂ ψ)) x.val = (ψ x).val
  rw [glueRootedTreeIso_apply_mem]
  simp only [swapSubtreeChildIso, ↓reduceDIte]
  exact transportSubtreeIsoRight_val hT _ ψ x

private lemma nonempty_rootedAut_map_of_rootPathLabels_eq_aux :
    ∀ n : ℕ, ∀ {W : Type*} [Finite W] {G : SimpleGraph W} (hG : G.IsTree) {o u v : W},
      Nat.card W ≤ n →
      rootPathLabels G hG o u = rootPathLabels G hG o v →
      ∃ φ ∈ rootedAutSubgroup G o, φ u = v := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ G hG o u v hle hlabels
    by_cases hu : u = o
    · subst hu
      have hv_len : (hG.uniquePath u v).support.length = 1 := by
        simpa [rootPathLabels] using (congrArg List.length hlabels).symm
      have hv : v = u := by
        by_contra hne
        have hpos : 0 < (hG.uniquePath u v).length := by
          rw [hG.uniquePath_length_eq_dist]
          exact hG.connected.pos_dist_of_ne (Ne.symm hne)
        have hsupp := Walk.length_support (hG.uniquePath u v)
        omega
      subst hv
      exact ⟨1, Subgroup.one_mem _, rfl⟩
    · have hv : v ≠ o := by
        intro hvo
        subst hvo
        have hulen : (hG.uniquePath v u).support.length = 1 := by
          simpa [rootPathLabels] using congrArg List.length hlabels
        have hpos : 0 < (hG.uniquePath v u).length := by
          rw [hG.uniquePath_length_eq_dist]
          exact hG.connected.pos_dist_of_ne (Ne.symm hu)
        have hsupp := Walk.length_support (hG.uniquePath v u)
        omega
      obtain ⟨c₁, ⟨hc₁, hu₁⟩, _⟩ := hG.existsUnique_child_mem_subtreeVerts hu
      obtain ⟨c₂, ⟨hc₂, hv₂⟩, _⟩ := hG.existsUnique_child_mem_subtreeVerts hv
      rw [rootPathLabels_cons_child hG hc₁ hu₁, rootPathLabels_cons_child hG hc₂ hv₂] at hlabels
      have hsub_labels :
          rootPathLabels (subtreeGraph G hG o c₁) (hG.isTree_subtreeGraph o c₁)
            ⟨c₁, self_mem_subtreeVerts hG o c₁⟩ ⟨u, hu₁⟩ =
          rootPathLabels (subtreeGraph G hG o c₂) (hG.isTree_subtreeGraph o c₂)
            ⟨c₂, self_mem_subtreeVerts hG o c₂⟩ ⟨v, hv₂⟩ :=
        (List.cons.inj hlabels).2
      have hc_canon : canonLabel G hG o c₁ = canonLabel G hG o c₂ := by
        have hhead := congrArg List.head? hsub_labels
        rw [rootPathLabels_head?, rootPathLabels_head?, Option.some.injEq,
          canonLabel_subtreeGraph, canonLabel_subtreeGraph] at hhead
        exact hhead
      have hcanon_sub :
          canonLabel (subtreeGraph G hG o c₁) (hG.isTree_subtreeGraph o c₁)
            ⟨c₁, self_mem_subtreeVerts hG o c₁⟩ ⟨c₁, self_mem_subtreeVerts hG o c₁⟩ =
          canonLabel (subtreeGraph G hG o c₂) (hG.isTree_subtreeGraph o c₂)
            ⟨c₂, self_mem_subtreeVerts hG o c₂⟩ ⟨c₂, self_mem_subtreeVerts hG o c₂⟩ := by
        rw [canonLabel_subtreeGraph, canonLabel_subtreeGraph]
        exact hc_canon
      obtain ⟨ψ⟩ := nonempty_rootedTreeIso_of_canonLabel_eq
        (hG.isTree_subtreeGraph o c₁) (hG.isTree_subtreeGraph o c₂) hcanon_sub
      let u' : subtreeVerts G hG o c₂ := ψ ⟨u, hu₁⟩
      have hu'_labels :
          rootPathLabels (subtreeGraph G hG o c₂) (hG.isTree_subtreeGraph o c₂)
            ⟨c₂, self_mem_subtreeVerts hG o c₂⟩ u' =
          rootPathLabels (subtreeGraph G hG o c₁) (hG.isTree_subtreeGraph o c₁)
            ⟨c₁, self_mem_subtreeVerts hG o c₁⟩ ⟨u, hu₁⟩ := by
        let hS₁ := hG.isTree_subtreeGraph o c₁
        let hS₂ := hG.isTree_subtreeGraph o c₂
        rw [rootPathLabels, rootPathLabels, support_uniquePath_map_iso hS₁ hS₂ ψ ⟨u, hu₁⟩,
          List.map_map]
        exact List.map_congr_left fun x _ ↦ canonLabel_map_rootedTreeIso hS₁ hS₂ ψ x
      have hcard_lt : Nat.card (subtreeVerts G hG o c₂) < Nat.card W :=
        natCard_subtreeVerts_lt hG hc₂
      obtain ⟨φ₂, hφ₂_mem, hφ₂_eq⟩ := ih _ (lt_of_lt_of_le hcard_lt hle)
        (hG.isTree_subtreeGraph o c₂) le_rfl (hu'_labels.trans hsub_labels)
      let ψ' : RootedTreeIso (subtreeGraph G hG o c₁) ⟨c₁, self_mem_subtreeVerts hG o c₁⟩
          (subtreeGraph G hG o c₂) ⟨c₂, self_mem_subtreeVerts hG o c₂⟩ :=
        ψ.trans ⟨φ₂, hφ₂_mem⟩
      let φ := swapSubtreeAut hG ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ψ'
      refine ⟨φ.val, φ.property, ?_⟩
      rw [swapSubtreeAut_apply_mem hG ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ψ' ⟨u, hu₁⟩]
      exact congrArg Subtype.val hφ₂_eq

/-- **Colbourn–Booth Orbit-Partition Theorem**: two vertices `u` and `v` of a finite rooted tree
`(T, r)` lie in the same orbit under `rootedAutSubgroup T r` if and only if the sequences of
canonical labels along the unique paths from `r` to `u` and from `r` to `v` coincide. -/
theorem same_orbit_rootedAut_iff_rootPathLabels_eq {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (r u v : V) :
    (∃ φ ∈ rootedAutSubgroup T r, φ u = v) ↔ rootPathLabels T hT r u = rootPathLabels T hT r v :=
  ⟨fun ⟨_, hφ, heq⟩ ↦ (heq ▸ rootPathLabels_map_rootedAut hT hφ u).symm,
    nonempty_rootedAut_map_of_rootPathLabels_eq_aux (Nat.card V) hT le_rfl⟩

end ColbournBooth

end SimpleGraph
