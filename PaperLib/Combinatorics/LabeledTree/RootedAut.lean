module

public import PaperLib.Combinatorics.LabeledTree.RootedCanonLabel
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.Data.Fintype.Perm

/-!
# Rooted Tree Automorphism Wreath Structure and Cardinality

This module develops the recursive semidirect-product decomposition and cardinality formula for the
automorphism group of a finite rooted tree `(T, r)`, building on the canonical labeling and child
subtree infrastructure in `PaperLib.Combinatorics.LabeledTree.RootedCanonLabel`:

1. **Automorphism group wreath / semidirect decomposition & cardinality formula**:
   the child-subtree product `SimpleGraph.RootedAutBase`, the isomorphism-class permutation product
   `SimpleGraph.RootedAutTop`, the conjugation action `SimpleGraph.rootedAutSemidirectAct`, the
   explicit group isomorphism `SimpleGraph.rootedAutSubgroupMulEquivSemidirect` decomposing
   `rootedAutSubgroup T r` as `(∏ c, Aut(T_c)) ⋊ (∏ C, Perm C)`, and the exact cardinality
   formula `SimpleGraph.natCard_rootedAutSubgroup_eq`.
2. **Concrete `[Nontrivial]` witnesses**:
   exact automorphism counts and orbit separations on `pathGraph 3` (at midpoint `1` and endpoint
   `0`) and `starGraph (0 : Fin 4)` (at center `0`).

## Main declarations

- `SimpleGraph.RootedAutBase`, `SimpleGraph.RootedAutTop`,
  `SimpleGraph.rootedAutSemidirectAct`, `SimpleGraph.rootedAutSubgroupMulEquivSemidirect`,
  `SimpleGraph.natCard_rootedAutSubgroup_eq`
- `SimpleGraph.natCard_rootedAutSubgroup_pathGraph_three_mid`,
  `SimpleGraph.same_orbit_pathGraph_three_mid_leaves`,
  `SimpleGraph.natCard_rootedAutSubgroup_pathGraph_three_end`,
  `SimpleGraph.distinct_orbits_pathGraph_three_end`,
  `SimpleGraph.natCard_rootedAutSubgroup_starGraph_four`

## References

* Benjamin Doyon, Friedrich Hübner, Takato Yoshimura, *Generalised $T\bar{T}$-deformations of
  classical free particles*, arXiv:2312.14855 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Nat

namespace SimpleGraph

/-! ### 4. Automorphism Group Wreath / Semidirect Decomposition and Cardinality -/

section AutDecomposition

/-- Child-subtree automorphism product `∏ c, Aut(T_c)` at root `r`. -/
abbrev RootedAutBase {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (r : V) : Type _ :=
  ∀ c : T.neighborSet r,
    rootedAutSubgroup (subtreeGraph T hT r c.val) ⟨c.val, self_mem_subtreeVerts hT r c.val⟩

/-- Product of symmetric groups over isomorphism classes of root-child subtrees. -/
noncomputable abbrev RootedAutTop {V : Type*} [Finite V] (T : SimpleGraph V) (hT : T.IsTree)
    (r : V) : Type _ :=
  ∀ s : {s : CanonTree // ∃ c : T.neighborSet r, canonLabel T hT r c.val = s},
    Equiv.Perm {c : T.neighborSet r // canonLabel T hT r c.val = s.val}

theorem rootAutTop_congr {V : Type*} [Finite V] {T : SimpleGraph V} {hT : T.IsTree}
    {r : V} (σ : RootedAutTop T hT r) (c : T.neighborSet r)
    {s : {s : CanonTree // ∃ d : T.neighborSet r, canonLabel T hT r d.val = s}}
    (hs : canonLabel T hT r c.val = s.val) :
    (σ ⟨canonLabel T hT r c.val, ⟨c, rfl⟩⟩ ⟨c, rfl⟩).val = (σ s ⟨c, hs⟩).val := by
  have h : (⟨canonLabel T hT r c.val, ⟨c, rfl⟩⟩ :
      {s : CanonTree // ∃ d : T.neighborSet r, canonLabel T hT r d.val = s}) = s := Subtype.ext hs
  subst h; rfl

theorem rootAutTop_symm_congr {V : Type*} [Finite V] {T : SimpleGraph V} {hT : T.IsTree}
    {r : V} (σ : RootedAutTop T hT r) (c : T.neighborSet r)
    {s : {s : CanonTree // ∃ d : T.neighborSet r, canonLabel T hT r d.val = s}}
    (hs : canonLabel T hT r c.val = s.val) :
    ((σ ⟨canonLabel T hT r c.val, ⟨c, rfl⟩⟩).symm ⟨c, rfl⟩).val = ((σ s).symm ⟨c, hs⟩).val := by
  have h : (⟨canonLabel T hT r c.val, ⟨c, rfl⟩⟩ :
      {s : CanonTree // ∃ d : T.neighborSet r, canonLabel T hT r d.val = s}) = s := Subtype.ext hs
  subst h; rfl

/-- Underlying permutation of `T.neighborSet r` induced by an element of `RootedAutTop T hT r`. -/
noncomputable def rootedAutTopPerm {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} : RootedAutTop T hT r →* Equiv.Perm (T.neighborSet r) where
  toFun σ :=
    { toFun := fun c ↦ (σ ⟨canonLabel T hT r c.val, ⟨c, rfl⟩⟩ ⟨c, rfl⟩).val
      invFun := fun c ↦ ((σ ⟨canonLabel T hT r c.val, ⟨c, rfl⟩⟩).symm ⟨c, rfl⟩).val
      left_inv := fun c ↦ by
        dsimp only
        let s : {s : CanonTree // ∃ d : T.neighborSet r, canonLabel T hT r d.val = s} :=
          ⟨canonLabel T hT r c.val, ⟨c, rfl⟩⟩
        exact (rootAutTop_symm_congr σ (σ s ⟨c, rfl⟩).val (σ s ⟨c, rfl⟩).property).trans
          (congrArg Subtype.val ((σ s).symm_apply_apply ⟨c, rfl⟩))
      right_inv := fun c ↦ by
        dsimp only
        let s : {s : CanonTree // ∃ d : T.neighborSet r, canonLabel T hT r d.val = s} :=
          ⟨canonLabel T hT r c.val, ⟨c, rfl⟩⟩
        exact (rootAutTop_congr σ ((σ s).symm ⟨c, rfl⟩).val ((σ s).symm ⟨c, rfl⟩).property).trans
          (congrArg Subtype.val ((σ s).apply_symm_apply ⟨c, rfl⟩)) }
  map_one' := by ext c; rfl
  map_mul' σ₁ σ₂ := by
    ext c
    let s : {s : CanonTree // ∃ d : T.neighborSet r, canonLabel T hT r d.val = s} :=
      ⟨canonLabel T hT r c.val, ⟨c, rfl⟩⟩
    exact congrArg Subtype.val
      (rootAutTop_congr σ₁ (σ₂ s ⟨c, rfl⟩).val (σ₂ s ⟨c, rfl⟩).property).symm

@[simp]
theorem rootedAutTopPerm_apply {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} (σ : RootedAutTop T hT r) (c : T.neighborSet r) :
    rootedAutTopPerm hT σ c = (σ ⟨canonLabel T hT r c.val, ⟨c, rfl⟩⟩ ⟨c, rfl⟩).val := rfl

theorem rootedAutTopPerm_preserves_label {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r : V} (σ : RootedAutTop T hT r) (c : T.neighborSet r) :
    canonLabel T hT r (rootedAutTopPerm hT σ c).val = canonLabel T hT r c.val :=
  (σ ⟨canonLabel T hT r c.val, ⟨c, rfl⟩⟩ ⟨c, rfl⟩).property

theorem rootedAutTopPerm_symm_preserves_label {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r : V} (σ : RootedAutTop T hT r) (c : T.neighborSet r) :
    canonLabel T hT r c.val = canonLabel T hT r ((rootedAutTopPerm hT σ).symm c).val := by
  calc canonLabel T hT r c.val
      = canonLabel T hT r (rootedAutTopPerm hT σ ((rootedAutTopPerm hT σ).symm c)).val := by
        rw [(rootedAutTopPerm hT σ).apply_symm_apply]
    _ = canonLabel T hT r ((rootedAutTopPerm hT σ).symm c).val :=
        rootedAutTopPerm_preserves_label hT σ _

/-- Chosen reference rooted isomorphism from a fixed class representative `rep s` to any child
`c : T.neighborSet r` with `canonLabel T hT r c.1 = s.1`. -/
noncomputable def childRepIso {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) (s : {s : CanonTree // ∃ d : T.neighborSet r, canonLabel T hT r d.val = s})
    (c : T.neighborSet r) (hc : canonLabel T hT r c.val = s.val) :
    RootedTreeIso (subtreeGraph T hT r (Classical.choose s.property).val)
      ⟨(Classical.choose s.property).val, self_mem_subtreeVerts hT r _⟩
      (subtreeGraph T hT r c.val) ⟨c.val, self_mem_subtreeVerts hT r c.val⟩ :=
  let rep := Classical.choose s.property
  have hrep : canonLabel T hT r rep.val = s.val := Classical.choose_spec s.property
  have hcanon :
      canonLabel (subtreeGraph T hT r rep.val) (hT.isTree_subtreeGraph r rep.val)
        ⟨rep.val, self_mem_subtreeVerts hT r rep.val⟩
        ⟨rep.val, self_mem_subtreeVerts hT r rep.val⟩ =
      canonLabel (subtreeGraph T hT r c.val) (hT.isTree_subtreeGraph r c.val)
        ⟨c.val, self_mem_subtreeVerts hT r c.val⟩ ⟨c.val, self_mem_subtreeVerts hT r c.val⟩ := by
    rw [canonLabel_subtreeGraph, canonLabel_subtreeGraph, hrep, hc]
  Classical.choice (nonempty_rootedTreeIso_of_canonLabel_eq
    (hT.isTree_subtreeGraph r rep.val) (hT.isTree_subtreeGraph r c.val) hcanon)

/-- Transport rooted isomorphism between two child subtrees having equal canonical label,
satisfying the cocycle laws `transport c c = refl`, `transport d e ∘ transport c d = transport c e`,
and `(transport c d).symm = transport d c`. -/
noncomputable def childTransport {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r : V} {c d : T.neighborSet r}
    (hcd : canonLabel T hT r c.val = canonLabel T hT r d.val) :
    RootedTreeIso (subtreeGraph T hT r c.val) ⟨c.val, self_mem_subtreeVerts hT r c.val⟩
      (subtreeGraph T hT r d.val) ⟨d.val, self_mem_subtreeVerts hT r d.val⟩ :=
  (childRepIso hT r ⟨canonLabel T hT r c.val, ⟨c, rfl⟩⟩ c rfl).symm.trans
    (childRepIso hT r ⟨canonLabel T hT r c.val, ⟨c, rfl⟩⟩ d hcd.symm)

@[simp]
theorem childTransport_self {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} (c : T.neighborSet r) :
    childTransport hT (rfl : canonLabel T hT r c.val = canonLabel T hT r c.val) =
      RootedTreeIso.refl _ _ := by
  ext x; simp [childTransport]

theorem childTransport_trans {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} {c d e : T.neighborSet r}
    (hcd : canonLabel T hT r c.val = canonLabel T hT r d.val)
    (hde : canonLabel T hT r d.val = canonLabel T hT r e.val) :
    (childTransport hT hcd).trans (childTransport hT hde) =
      childTransport hT (hcd.trans hde) := by
  let s : {s : CanonTree // ∃ x : T.neighborSet r, canonLabel T hT r x.val = s} :=
    ⟨canonLabel T hT r c.val, ⟨c, rfl⟩⟩
  let s' : {s : CanonTree // ∃ x : T.neighborSet r, canonLabel T hT r x.val = s} :=
    ⟨canonLabel T hT r d.val, ⟨d, rfl⟩⟩
  have h1 : ∀ (t : {s : CanonTree // ∃ x : T.neighborSet r, canonLabel T hT r x.val = s})
      (ht : t = s) (hd' : canonLabel T hT r d.val = t.val) (he' : canonLabel T hT r e.val = t.val)
      (y : subtreeVerts T hT r d.val),
      (childRepIso hT r t e he' ((childRepIso hT r t d hd').symm y)).val =
      (childRepIso hT r s e (hcd.trans hde).symm ((childRepIso hT r s d hcd.symm).symm y)).val := by
    intro t ht hd' he' y; subst ht; rfl
  ext x
  dsimp only [childTransport, RootedTreeIso.trans_apply]
  rw [h1 s' (Subtype.ext hcd.symm) rfl hde.symm]
  exact congrArg (fun z ↦ (childRepIso hT r s e (hcd.trans hde).symm z).val)
    ((childRepIso hT r s d hcd.symm).symm_apply_apply _)

theorem childTransport_symm {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} {c d : T.neighborSet r}
    (hcd : canonLabel T hT r c.val = canonLabel T hT r d.val) :
    (childTransport hT hcd).symm = childTransport hT hcd.symm := by
  ext x
  have hl : (childTransport hT hcd) ((childTransport hT hcd.symm) x) = x :=
    Subtype.ext (congrArg (fun φ ↦ (φ x).val)
      ((childTransport_trans hT hcd.symm hcd).trans (childTransport_self hT d)))
  calc
    ((childTransport hT hcd).symm x).val
      = ((childTransport hT hcd).symm
          ((childTransport hT hcd) ((childTransport hT hcd.symm) x))).val := by rw [hl]
    _ = ((childTransport hT hcd.symm) x).val := by simp

/-- Conjugating a child-subtree automorphism along `childTransport`. -/
noncomputable def childAutConj {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {r : V}
    {c d : T.neighborSet r} (hcd : canonLabel T hT r c.val = canonLabel T hT r d.val)
    (g : rootedAutSubgroup (subtreeGraph T hT r d.val) ⟨d.val, self_mem_subtreeVerts hT r d.val⟩) :
    rootedAutSubgroup (subtreeGraph T hT r c.val) ⟨c.val, self_mem_subtreeVerts hT r c.val⟩ :=
  let τ := childTransport hT hcd
  let gIso := (rootedAutSubgroupEquivRootedTreeIso _ _ g)
  let f := τ.trans (gIso.trans τ.symm)
  ⟨f.val, f.property⟩

@[simp]
theorem childAutConj_apply {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} {c d : T.neighborSet r} (hcd : canonLabel T hT r c.val = canonLabel T hT r d.val)
    (g : rootedAutSubgroup (subtreeGraph T hT r d.val)
      ⟨d.val, self_mem_subtreeVerts hT r d.val⟩)
    (x : subtreeVerts T hT r c.val) :
    (childAutConj hT hcd g).val x =
      (childTransport hT hcd).symm (g.val (childTransport hT hcd x)) := rfl

theorem childAutConj_apply_val {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} {c d : T.neighborSet r} (hcd : canonLabel T hT r c.val = canonLabel T hT r d.val)
    (g : rootedAutSubgroup (subtreeGraph T hT r d.val)
      ⟨d.val, self_mem_subtreeVerts hT r d.val⟩)
    (x : subtreeVerts T hT r c.val) :
    ((childAutConj hT hcd g).val x).val =
      ((childTransport hT hcd).symm (g.val (childTransport hT hcd x))).val := rfl

private lemma childTransport_conj_id {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} {c d : T.neighborSet r}
    (h1 : canonLabel T hT r c.val = canonLabel T hT r d.val)
    (h2 : canonLabel T hT r d.val = canonLabel T hT r c.val)
    (f : rootedAutSubgroup (subtreeGraph T hT r c.val) ⟨c.val, self_mem_subtreeVerts hT r c.val⟩)
    (x : subtreeVerts T hT r c.val) :
    ((childTransport hT h1).symm
      ((childTransport hT h2).symm
        ((f.val (childTransport hT h2 (childTransport hT h1 x)))))).val = (f.val x).val := by
  have h12 : (childTransport hT h1).trans (childTransport hT h2) = RootedTreeIso.refl _ _ := by
    rw [childTransport_trans, childTransport_self]
  have hinv : (childTransport hT h2).symm.trans (childTransport hT h1).symm =
      RootedTreeIso.refl _ _ := by
    rw [childTransport_symm, childTransport_symm, childTransport_trans, childTransport_self]
  change (((childTransport hT h2).symm.trans (childTransport hT h1).symm)
    (f.val (((childTransport hT h1).trans (childTransport hT h2)) x))).val = (f.val x).val
  rw [h12, hinv]; rfl

private lemma childAutConj_mul {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} {c d : T.neighborSet r} (hcd : canonLabel T hT r c.val = canonLabel T hT r d.val)
    (g₁ g₂ : rootedAutSubgroup (subtreeGraph T hT r d.val)
      ⟨d.val, self_mem_subtreeVerts hT r d.val⟩) :
    childAutConj hT hcd (g₁ * g₂) = childAutConj hT hcd g₁ * childAutConj hT hcd g₂ := by
  apply rootedAutSubgroup_ext; intro x; apply Subtype.ext
  change ((childAutConj hT hcd (g₁ * g₂)).val x).val =
    ((childAutConj hT hcd g₁).val ((childAutConj hT hcd g₂).val x)).val
  rw [childAutConj_apply, childAutConj_apply, childAutConj_apply]
  simp only [RootedTreeIso.apply_symm_apply]
  rfl

private lemma childAutConj_self_eq {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} {c d : T.neighborSet r} (hdc : d = c)
    (hl : canonLabel T hT r c.val = canonLabel T hT r d.val)
    (g : rootedAutSubgroup (subtreeGraph T hT r d.val) ⟨d.val, self_mem_subtreeVerts hT r d.val⟩)
    (x : subtreeVerts T hT r c.val) :
    ((childAutConj hT hl g).val x).val = (g.val ⟨x.val, hdc ▸ x.property⟩).val := by
  subst hdc
  rw [childAutConj_apply_val, childTransport_self]
  rfl

private lemma childAutConj_conj_cancel {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} {c d e : T.neighborSet r}
    (h1 : canonLabel T hT r c.val = canonLabel T hT r d.val)
    (h2 : canonLabel T hT r d.val = canonLabel T hT r e.val)
    (he : c = e)
    (f : ∀ k : T.neighborSet r,
      rootedAutSubgroup (subtreeGraph T hT r k.val) ⟨k.val, self_mem_subtreeVerts hT r k.val⟩)
    (x : subtreeVerts T hT r c.val) :
    ((childTransport hT h1).symm ((childAutConj hT h2 (f e)).val (childTransport hT h1 x))).val =
      ((f c).val x).val := by
  subst he
  rw [childAutConj_apply]
  exact childTransport_conj_id hT h1 h2 (f c) x

/-- Automorphism of `RootedAutBase T hT r` induced by `σ : RootedAutTop T hT r`. -/
noncomputable def rootedAutTopMulAut {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r : V} (σ : RootedAutTop T hT r) : MulAut (RootedAutBase T hT r) where
  toFun f c :=
    childAutConj hT (rootedAutTopPerm_symm_preserves_label hT σ c)
      (f ((rootedAutTopPerm hT σ).symm c))
  invFun f c :=
    childAutConj hT (rootedAutTopPerm_preserves_label hT σ c).symm
      (f (rootedAutTopPerm hT σ c))
  left_inv f := by
    funext c; apply rootedAutSubgroup_ext; intro x; apply Subtype.ext
    dsimp only
    rw [childAutConj_apply_val]
    exact childAutConj_conj_cancel hT
      (rootedAutTopPerm_preserves_label hT σ c).symm
      (rootedAutTopPerm_symm_preserves_label hT σ (rootedAutTopPerm hT σ c))
      ((rootedAutTopPerm hT σ).symm_apply_apply c).symm f x
  right_inv f := by
    funext c; apply rootedAutSubgroup_ext; intro x; apply Subtype.ext
    dsimp only
    rw [childAutConj_apply_val]
    exact childAutConj_conj_cancel hT
      (rootedAutTopPerm_symm_preserves_label hT σ c)
      (rootedAutTopPerm_preserves_label hT σ ((rootedAutTopPerm hT σ).symm c)).symm
      ((rootedAutTopPerm hT σ).apply_symm_apply c).symm f x
  map_mul' f₁ f₂ := by
    funext c
    exact childAutConj_mul hT _ (f₁ _) (f₂ _)

/-- Action of `RootedAutTop T hT r` on `RootedAutBase T hT r` by conjugating child automorphisms
along the cocycle `childTransport`. -/
noncomputable def rootedAutSemidirectAct {V : Type*} [Finite V] (T : SimpleGraph V) (hT : T.IsTree)
    (r : V) : RootedAutTop T hT r →* MulAut (RootedAutBase T hT r) where
  toFun := rootedAutTopMulAut hT
  map_one' := by
    ext f c x
    dsimp only [rootedAutTopMulAut, MulEquiv.coe_mk, Equiv.coe_fn_mk, MulAut.one_apply]
    have h1 : (rootedAutTopPerm hT (1 : RootedAutTop T hT r)).symm c = c := by
      rw [map_one]; rfl
    rw [childAutConj_self_eq hT h1]
    rfl
  map_mul' σ₁ σ₂ := by
    ext f c x
    dsimp only [rootedAutTopMulAut, MulEquiv.coe_mk, Equiv.coe_fn_mk, MulAut.mul_apply]
    have hsymm : (rootedAutTopPerm hT (σ₁ * σ₂)).symm c =
        (rootedAutTopPerm hT σ₂).symm ((rootedAutTopPerm hT σ₁).symm c) := by
      rw [map_mul]; rfl
    have haux : ∀ (d : T.neighborSet r)
        (hd : d = (rootedAutTopPerm hT σ₂).symm ((rootedAutTopPerm hT σ₁).symm c))
        (hl : canonLabel T hT r c.val = canonLabel T hT r d.val),
        ((childAutConj hT hl (f d)).val x).val =
        ((childAutConj hT (rootedAutTopPerm_symm_preserves_label hT σ₁ c)
          (childAutConj hT (rootedAutTopPerm_symm_preserves_label hT σ₂
            ((rootedAutTopPerm hT σ₁).symm c))
            (f ((rootedAutTopPerm hT σ₂).symm ((rootedAutTopPerm hT σ₁).symm c))))).val x).val := by
      intro d hd hl; subst hd
      rw [childAutConj_apply_val, childAutConj_apply_val, childAutConj_apply]
      rw [childTransport_symm, childTransport_symm, childTransport_symm]
      have h12 : childTransport hT hl =
          (childTransport hT (rootedAutTopPerm_symm_preserves_label hT σ₁ c)).trans
            (childTransport hT (rootedAutTopPerm_symm_preserves_label hT σ₂
              ((rootedAutTopPerm hT σ₁).symm c))) :=
        (childTransport_trans hT _ _).symm
      have h21 : childTransport hT hl.symm =
          (childTransport hT (rootedAutTopPerm_symm_preserves_label hT σ₂
              ((rootedAutTopPerm hT σ₁).symm c)).symm).trans
            (childTransport hT (rootedAutTopPerm_symm_preserves_label hT σ₁ c).symm) :=
        (childTransport_trans hT _ _).symm
      rw [h12, h21]; rfl
    exact haux _ hsymm _

@[simp]
theorem rootedAutSemidirectAct_apply {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} (σ : RootedAutTop T hT r) (f : RootedAutBase T hT r) (c : T.neighborSet r) :
    rootedAutSemidirectAct T hT r σ f c =
      childAutConj hT (rootedAutTopPerm_symm_preserves_label hT σ c)
        (f ((rootedAutTopPerm hT σ).symm c)) := rfl

theorem rootedAutSubgroup_map_child {V : Type*} {T : SimpleGraph V} {r : V}
    (φ : rootedAutSubgroup T r) (c : T.neighborSet r) : φ.val c.val ∈ T.neighborSet r := by
  have hadj := φ.val.map_adj_iff.mpr ((mem_neighborSet T r c.val).mp c.property)
  rw [rootedAutSubgroup_map_root φ] at hadj
  exact (mem_neighborSet T r (φ.val c.val)).mpr hadj

theorem rootedAutSubgroup_map_subtree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {r : V}
    (φ : rootedAutSubgroup T r) (c : T.neighborSet r) (x : subtreeVerts T hT r c.val) :
    φ.val x.val ∈ subtreeVerts T hT r (φ.val c.val) := by
  rw [mem_subtreeVerts_iff]
  have hsupp := support_uniquePath_map_iso hT hT
    (rootedAutSubgroupEquivRootedTreeIso T r φ) x.val
  change (hT.uniquePath r (φ.val x.val)).support =
    (hT.uniquePath r x.val).support.map φ.val at hsupp
  rw [hsupp]; exact List.mem_map_of_mem x.property

theorem rootedAutSubgroup_pull_subtree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} (φ : rootedAutSubgroup T r) (c : T.neighborSet r)
    (y : subtreeVerts T hT r (φ.val.symm c.val)) :
    φ.val y.val ∈ subtreeVerts T hT r c.val := by
  have h := rootedAutSubgroup_map_subtree hT φ
    ⟨φ.val.symm c.val, rootedAutSubgroup_map_child φ⁻¹ c⟩ y
  simpa [φ.val.apply_symm_apply] using h

theorem rootedAutSubgroup_symm_subtree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} (φ : rootedAutSubgroup T r) (c : T.neighborSet r)
    (x : subtreeVerts T hT r c.val) :
    φ.val.symm x.val ∈ subtreeVerts T hT r (φ.val.symm c.val) :=
  rootedAutSubgroup_map_subtree hT φ⁻¹ c x

/-- Top-level permutation of root children induced by a rooted tree automorphism. -/
noncomputable def rootedAutTopMap {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r : V} (φ : rootedAutSubgroup T r) : RootedAutTop T hT r :=
  fun _ ↦
    { toFun := fun c ↦
        ⟨⟨φ.val c.val.val, rootedAutSubgroup_map_child φ c.val⟩, by
          have hc := canonLabel_map_rootedTreeIso hT hT
            (rootedAutSubgroupEquivRootedTreeIso T r φ) c.val.val
          change canonLabel T hT r (φ.val c.val.val) = _
          rw [rootedAutSubgroupEquivRootedTreeIso_apply] at hc
          exact hc.trans c.property⟩
      invFun := fun c ↦
        ⟨⟨φ.val.symm c.val.val, rootedAutSubgroup_map_child φ⁻¹ c.val⟩, by
          have hc := canonLabel_map_rootedTreeIso hT hT
            (rootedAutSubgroupEquivRootedTreeIso T r φ⁻¹) c.val.val
          change canonLabel T hT r (φ.val.symm c.val.val) = _
          rw [rootedAutSubgroupEquivRootedTreeIso_apply] at hc
          exact hc.trans c.property⟩
      left_inv := fun c ↦ Subtype.ext (Subtype.ext (φ.val.symm_apply_apply c.val.val))
      right_inv := fun c ↦ Subtype.ext (Subtype.ext (φ.val.apply_symm_apply c.val.val)) }

@[simp]
theorem rootedAutTopMap_apply_val {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r : V} (φ : rootedAutSubgroup T r)
    (s : {s : CanonTree // ∃ d : T.neighborSet r, canonLabel T hT r d.val = s})
    (c : {c : T.neighborSet r // canonLabel T hT r c.val = s.val}) :
    ((rootedAutTopMap hT φ s c).val).val = φ.val c.val.val := rfl

/-- Rooted tree isomorphism pulling back the subtree at `φ⁻¹ c` to the subtree at `c`. -/
noncomputable def subtreePullIso {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} (φ : rootedAutSubgroup T r) (c : T.neighborSet r) :
    RootedTreeIso (subtreeGraph T hT r (φ.val.symm c.val))
      ⟨φ.val.symm c.val, self_mem_subtreeVerts hT r _⟩
      (subtreeGraph T hT r c.val) ⟨c.val, self_mem_subtreeVerts hT r c.val⟩ :=
  ⟨{ toEquiv :=
      { toFun := fun y ↦ ⟨φ.val y.val, rootedAutSubgroup_pull_subtree hT φ c y⟩
        invFun := fun x ↦ ⟨φ.val.symm x.val, rootedAutSubgroup_symm_subtree hT φ c x⟩
        left_inv := fun y ↦ Subtype.ext (φ.val.symm_apply_apply y.val)
        right_inv := fun x ↦ Subtype.ext (φ.val.apply_symm_apply x.val) }
     map_rel_iff' := fun {_ _} ↦ φ.val.map_adj_iff }, Subtype.ext (φ.val.apply_symm_apply c.val)⟩

theorem canonLabel_symm_child_eq {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} (φ : rootedAutSubgroup T r) (c : T.neighborSet r) :
    canonLabel T hT r c.val = canonLabel T hT r (φ.val.symm c.val) := by
  have hc := canonLabel_map_rootedTreeIso hT hT
    (rootedAutSubgroupEquivRootedTreeIso T r φ⁻¹) c.val
  rw [rootedAutSubgroupEquivRootedTreeIso_apply] at hc
  exact hc.symm

/-- Base child-subtree automorphism tuple induced by a rooted tree automorphism. -/
noncomputable def rootedAutBaseMap {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r : V} (φ : rootedAutSubgroup T r) : RootedAutBase T hT r := fun c ↦
  let τ := childTransport hT (d := ⟨φ.val.symm c.val, rootedAutSubgroup_map_child φ⁻¹ c⟩)
    (canonLabel_symm_child_eq hT φ c)
  let g := τ.trans (subtreePullIso hT φ c)
  ⟨g.val, g.property⟩

theorem rootedAutBaseMap_apply {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r : V} (φ : rootedAutSubgroup T r) (c : T.neighborSet r)
    (x : subtreeVerts T hT r c.val) :
    (rootedAutBaseMap hT φ c).val x =
      subtreePullIso hT φ c
        (childTransport hT (d := ⟨φ.val.symm c.val, rootedAutSubgroup_map_child φ⁻¹ c⟩)
          (canonLabel_symm_child_eq hT φ c) x) := rfl

@[simp]
theorem rootedAutBaseMap_apply_val {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r : V} (φ : rootedAutSubgroup T r) (c : T.neighborSet r)
    (x : subtreeVerts T hT r c.val) :
    ((rootedAutBaseMap hT φ c).val x).val =
      φ.val (childTransport hT (d := ⟨φ.val.symm c.val, rootedAutSubgroup_map_child φ⁻¹ c⟩)
        (canonLabel_symm_child_eq hT φ c) x).val := rfl

/-- Reconstructing a rooted tree automorphism from a semidirect pair `(f, σ)`. -/
noncomputable def rootedAutFromSemidirect {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r : V}
    (p : RootedAutBase T hT r ⋊[rootedAutSemidirectAct T hT r] RootedAutTop T hT r) :
    rootedAutSubgroup T r :=
  let π := rootedAutTopPerm hT p.right
  let g := glueRootedTreeIso hT hT π fun c ↦
    (childTransport hT (rootedAutTopPerm_preserves_label hT p.right c).symm).trans
      (rootedAutSubgroupEquivRootedTreeIso _ _ (p.left (π c)))
  ⟨g.val, g.property⟩

@[simp]
theorem rootedAutFromSemidirect_apply_mem {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r : V}
    (p : RootedAutBase T hT r ⋊[rootedAutSemidirectAct T hT r] RootedAutTop T hT r)
    (c : T.neighborSet r) (x : subtreeVerts T hT r c.val) :
    (rootedAutFromSemidirect hT p).val x.val =
      ((p.left (rootedAutTopPerm hT p.right c)).val
        (childTransport hT (rootedAutTopPerm_preserves_label hT p.right c).symm x)).val := by
  let π := rootedAutTopPerm hT p.right
  let ψ : ∀ d : T.neighborSet r,
      RootedTreeIso (subtreeGraph T hT r d.val) ⟨d.val, self_mem_subtreeVerts hT r d.val⟩
        (subtreeGraph T hT r (π d).val) ⟨(π d).val, self_mem_subtreeVerts hT r (π d).val⟩ := fun d ↦
    (childTransport hT (rootedAutTopPerm_preserves_label hT p.right d).symm).trans
      (rootedAutSubgroupEquivRootedTreeIso _ _ (p.left (π d)))
  change (glueRootedTreeIso hT hT π ψ) x.val = (ψ c x).val
  exact glueRootedTreeIso_apply_mem hT hT π ψ c x

theorem rootedAutFromSemidirect_left_inv {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r : V} (φ : rootedAutSubgroup T r) :
    rootedAutFromSemidirect hT ⟨rootedAutBaseMap hT φ, rootedAutTopMap hT φ⟩ = φ := by
  apply rootedAutSubgroup_ext; intro v
  by_cases hv : v = r
  · subst hv
    rw [rootedAutSubgroup_map_root (rootedAutFromSemidirect hT _),
      rootedAutSubgroup_map_root φ]
  · obtain ⟨c, ⟨hc, hvc⟩, _⟩ := hT.existsUnique_child_mem_subtreeVerts hv
    let c' : T.neighborSet r := ⟨c, hc⟩
    change (rootedAutFromSemidirect hT ⟨rootedAutBaseMap hT φ, rootedAutTopMap hT φ⟩).val
      (⟨v, hvc⟩ : subtreeVerts T hT r c'.val).val = φ.val v
    rw [rootedAutFromSemidirect_apply_mem]
    have hπ : rootedAutTopPerm hT (rootedAutTopMap hT φ) c' =
        ⟨φ.val c'.val, rootedAutSubgroup_map_child φ c'⟩ := Subtype.ext rfl
    have haux : ∀ (d : T.neighborSet r) (hd : d = ⟨φ.val c'.val, rootedAutSubgroup_map_child φ c'⟩)
        (hl1 : canonLabel T hT r c'.val = canonLabel T hT r d.val)
        (hl2 : canonLabel T hT r d.val = canonLabel T hT r (φ.val.symm d.val)),
        φ.val ((childTransport hT (d := ⟨φ.val.symm d.val, rootedAutSubgroup_map_child φ⁻¹ d⟩) hl2)
          ((childTransport hT hl1) ⟨v, hvc⟩)).val = φ.val v := by
      intro d hd hl1 hl2; subst hd; congr 1
      change ((childTransport hT hl1).trans
        (childTransport hT (d := ⟨φ.val.symm (φ.val c'.val), _⟩) hl2) ⟨v, hvc⟩).val = v
      rw [childTransport_trans hT hl1 hl2]
      have hsym : (⟨φ.val.symm (φ.val c'.val), rootedAutSubgroup_map_child φ⁻¹
          ⟨φ.val c'.val, rootedAutSubgroup_map_child φ c'⟩⟩ : T.neighborSet r) = c' :=
        Subtype.ext (φ.val.symm_apply_apply c'.val)
      have hself : ∀ (e : T.neighborSet r) (he : e = c')
          (hle : canonLabel T hT r c'.val = canonLabel T hT r e.val),
          (childTransport hT hle ⟨v, hvc⟩).val = v := by
        intro e he hle; subst he; rw [childTransport_self]; rfl
      exact hself _ hsym _
    have hstep : ∀ (d : T.neighborSet r) (_ : d = rootedAutTopPerm hT (rootedAutTopMap hT φ) c')
        (hl1 : canonLabel T hT r c'.val = canonLabel T hT r d.val),
        ((rootedAutBaseMap hT φ d).val (childTransport hT hl1 ⟨v, hvc⟩)).val =
        φ.val ((childTransport hT (d := ⟨φ.val.symm d.val, rootedAutSubgroup_map_child φ⁻¹ d⟩)
          (canonLabel_symm_child_eq hT φ d)) ((childTransport hT hl1) ⟨v, hvc⟩)).val := by
      intro d _ hl1; rw [rootedAutBaseMap_apply_val]
    rw [hstep _ rfl _]
    exact haux _ hπ _ _

private lemma rootedAutFromSemidirect_right_inv_base {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r : V}
    (p : RootedAutBase T hT r ⋊[rootedAutSemidirectAct T hT r] RootedAutTop T hT r) :
    rootedAutBaseMap hT (rootedAutFromSemidirect hT p) = p.left := by
  funext c; apply rootedAutSubgroup_ext; intro x; apply Subtype.ext
  let π := rootedAutTopPerm hT p.right
  let φ' := rootedAutFromSemidirect hT p
  have hφ'c : ∀ (y : subtreeVerts T hT r (π.symm c).val),
      φ'.val y.val = ((p.left c).val
        (childTransport hT ((rootedAutTopPerm_preserves_label hT p.right (π.symm c)).symm.trans
          (congrArg (fun z : T.neighborSet r ↦ canonLabel T hT r z.val)
            (π.apply_symm_apply c))) y)).val := by
    intro y
    rw [rootedAutFromSemidirect_apply_mem]
    have haux : ∀ (e : T.neighborSet r) (he : e = c)
        (hl : canonLabel T hT r (π.symm c).val = canonLabel T hT r e.val),
        ((p.left e).val (childTransport hT hl y)).val =
        ((p.left c).val (childTransport hT (hl.trans
          (congrArg (fun z : T.neighborSet r ↦ canonLabel T hT r z.val) he)) y)).val := by
      intro e he hl; subst he; rfl
    exact haux _ (π.apply_symm_apply c) _
  have hπinv : (⟨φ'.val.symm c.val, rootedAutSubgroup_map_child φ'⁻¹ c⟩ : T.neighborSet r) =
      π.symm c := by
    apply Subtype.ext
    have h1 : φ'.val (π.symm c).val = c.val := by
      have h0 : (⟨(π.symm c).val, self_mem_subtreeVerts hT r (π.symm c).val⟩ :
          subtreeVerts T hT r (π.symm c).val).val = (π.symm c).val := rfl
      rw [← h0, hφ'c]
      have hroot :
          childTransport hT ((rootedAutTopPerm_preserves_label hT p.right (π.symm c)).symm.trans
            (congrArg (fun z : T.neighborSet r ↦ canonLabel T hT r z.val)
              (π.apply_symm_apply c)))
            ⟨(π.symm c).val, self_mem_subtreeVerts hT r (π.symm c).val⟩ =
          ⟨c.val, self_mem_subtreeVerts hT r c.val⟩ :=
        RootedTreeIso.map_root _
      rw [hroot]
      exact congrArg Subtype.val (rootedAutSubgroup_map_root (p.left c))
    exact φ'.val.symm_apply_eq.mpr h1.symm
  rw [rootedAutBaseMap_apply_val]
  have hx' : (childTransport hT (d := ⟨φ'.val.symm c.val, rootedAutSubgroup_map_child φ'⁻¹ c⟩)
      (canonLabel_symm_child_eq hT φ' c) x).val ∈ subtreeVerts T hT r (π.symm c).val :=
    hπinv ▸ (childTransport hT (d := ⟨φ'.val.symm c.val, rootedAutSubgroup_map_child φ'⁻¹ c⟩)
      (canonLabel_symm_child_eq hT φ' c) x).property
  rw [hφ'c ⟨_, hx'⟩]
  congr 2; apply Subtype.ext
  have haux2 : ∀ (d : T.neighborSet r) (hd : d = π.symm c)
      (hl1 : canonLabel T hT r c.val = canonLabel T hT r d.val)
      (hl2 : canonLabel T hT r (π.symm c).val = canonLabel T hT r c.val)
      (hx : (childTransport hT hl1 x).val ∈ subtreeVerts T hT r (π.symm c).val),
      (childTransport hT hl2 ⟨(childTransport hT hl1 x).val, hx⟩).val = x.val := by
    intro d hd hl1 hl2 hx; subst hd
    change ((childTransport hT hl1).trans (childTransport hT hl2) x).val = x.val
    rw [childTransport_trans hT hl1 hl2, childTransport_self]; rfl
  exact haux2 _ hπinv _ _ hx'

private lemma rootedAutFromSemidirect_right_inv_top {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r : V}
    (p : RootedAutBase T hT r ⋊[rootedAutSemidirectAct T hT r] RootedAutTop T hT r) :
    rootedAutTopMap hT (rootedAutFromSemidirect hT p) = p.right := by
  funext s; apply Equiv.ext; intro c; apply Subtype.ext; apply Subtype.ext
  have hc0 : (⟨c.val.val, self_mem_subtreeVerts hT r c.val.val⟩ :
      subtreeVerts T hT r c.val.val).val = c.val.val := rfl
  rw [rootedAutTopMap_apply_val, ← hc0, rootedAutFromSemidirect_apply_mem]
  have hroot :
      ((p.left (rootedAutTopPerm hT p.right c.val)).val
        (childTransport hT (rootedAutTopPerm_preserves_label hT p.right c.val).symm
          ⟨c.val.val, self_mem_subtreeVerts hT r c.val.val⟩)).val =
      (rootedAutTopPerm hT p.right c.val).val := by
    rw [RootedTreeIso.map_root]
    exact congrArg Subtype.val
      (rootedAutSubgroup_map_root (p.left (rootedAutTopPerm hT p.right c.val)))
  rw [hroot, rootedAutTopPerm_apply]
  have haux : ∀ (t : {s : CanonTree // ∃ d : T.neighborSet r, canonLabel T hT r d.val = s})
      (ht : t = s) (hc : canonLabel T hT r c.val.val = t.val),
      (p.right t ⟨c.val, hc⟩).val.val = (p.right s c).val.val := by
    intro t ht hc; subst ht; rfl
  exact haux ⟨canonLabel T hT r c.val.val, ⟨c.val, rfl⟩⟩ (Subtype.ext c.property) rfl

theorem rootedAutFromSemidirect_right_inv {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r : V}
    (p : RootedAutBase T hT r ⋊[rootedAutSemidirectAct T hT r] RootedAutTop T hT r) :
    (⟨rootedAutBaseMap hT (rootedAutFromSemidirect hT p),
      rootedAutTopMap hT (rootedAutFromSemidirect hT p)⟩ :
      RootedAutBase T hT r ⋊[rootedAutSemidirectAct T hT r] RootedAutTop T hT r) = p := by
  ext1
  · exact rootedAutFromSemidirect_right_inv_base hT p
  · exact rootedAutFromSemidirect_right_inv_top hT p

theorem rootedAutSubgroup_map_mul {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r : V} (φ₁ φ₂ : rootedAutSubgroup T r) :
    (⟨rootedAutBaseMap hT (φ₁ * φ₂), rootedAutTopMap hT (φ₁ * φ₂)⟩ :
      RootedAutBase T hT r ⋊[rootedAutSemidirectAct T hT r] RootedAutTop T hT r) =
    ⟨rootedAutBaseMap hT φ₁, rootedAutTopMap hT φ₁⟩ *
      ⟨rootedAutBaseMap hT φ₂, rootedAutTopMap hT φ₂⟩ := by
  ext1
  · funext c; apply rootedAutSubgroup_ext; intro x; apply Subtype.ext
    rw [SemidirectProduct.mul_left]
    dsimp only [Pi.mul_apply, MulAut.mul_apply]
    rw [rootedAutSemidirectAct_apply]
    change ((rootedAutBaseMap hT (φ₁ * φ₂) c).val x).val =
      ((rootedAutBaseMap hT φ₁ c).val
        ((childAutConj hT
          (rootedAutTopPerm_symm_preserves_label hT (rootedAutTopMap hT φ₁) c)
          (rootedAutBaseMap hT φ₂
            ((rootedAutTopPerm hT (rootedAutTopMap hT φ₁)).symm c))).val x)).val
    rw [rootedAutBaseMap_apply_val, rootedAutBaseMap_apply_val, childAutConj_apply,
      rootedAutBaseMap_apply]
    let d₁ : T.neighborSet r := ⟨φ₁.val.symm c.val, rootedAutSubgroup_map_child φ₁⁻¹ c⟩
    have hd₁ : (rootedAutTopPerm hT (rootedAutTopMap hT φ₁)).symm c = d₁ := by
      apply Subtype.ext
      have h1 : (rootedAutTopPerm hT (rootedAutTopMap hT φ₁))
          ((rootedAutTopPerm hT (rootedAutTopMap hT φ₁)).symm c) = c :=
        (rootedAutTopPerm hT (rootedAutTopMap hT φ₁)).apply_symm_apply c
      have h2 : φ₁.val ((rootedAutTopPerm hT (rootedAutTopMap hT φ₁)).symm c).val = c.val :=
        congrArg Subtype.val h1
      exact φ₁.val.symm_apply_eq.mpr h2.symm
    have hsymm_mul : (⟨(φ₁ * φ₂).val.symm c.val,
        rootedAutSubgroup_map_child (φ₁ * φ₂)⁻¹ c⟩ : T.neighborSet r) =
        ⟨φ₂.val.symm d₁.val, rootedAutSubgroup_map_child φ₂⁻¹ d₁⟩ := by
      apply Subtype.ext; rfl
    have haux : ∀ (e : T.neighborSet r) (he : e = d₁)
        (hlab₁ : canonLabel T hT r c.val = canonLabel T hT r e.val)
        (hlab₂ : canonLabel T hT r e.val = canonLabel T hT r (φ₂.val.symm e.val)),
        φ₁.val (φ₂.val (childTransport hT (d := ⟨(φ₁ * φ₂).val.symm c.val,
          rootedAutSubgroup_map_child (φ₁ * φ₂)⁻¹ c⟩)
            (canonLabel_symm_child_eq hT (φ₁ * φ₂) c) x).val) =
        φ₁.val ((childTransport hT (d := ⟨φ₁.val.symm c.val,
          rootedAutSubgroup_map_child φ₁⁻¹ c⟩) (canonLabel_symm_child_eq hT φ₁ c))
          ⟨((childTransport hT hlab₁).symm
            (subtreePullIso hT φ₂ e
              (childTransport hT (d := ⟨φ₂.val.symm e.val,
                rootedAutSubgroup_map_child φ₂⁻¹ e⟩) hlab₂ (childTransport hT hlab₁ x)))).val,
            he ▸ ((childTransport hT hlab₁).symm
              (subtreePullIso hT φ₂ e
                (childTransport hT (d := ⟨φ₂.val.symm e.val,
                  rootedAutSubgroup_map_child φ₂⁻¹ e⟩) hlab₂
                  (childTransport hT hlab₁ x)))).property⟩).val := by
      intro e he hlab₁ hlab₂; subst he
      congr 1
      have hcancel : ∀ (y : subtreeVerts T hT r d₁.val),
          ((childTransport hT (d := ⟨φ₁.val.symm c.val, rootedAutSubgroup_map_child φ₁⁻¹ c⟩)
            (canonLabel_symm_child_eq hT φ₁ c))
            ⟨((childTransport hT hlab₁).symm y).val,
              ((childTransport hT hlab₁).symm y).property⟩).val = y.val := by
        intro y
        rw [childTransport_symm hT hlab₁]
        change ((childTransport hT hlab₁.symm).trans (childTransport hT
          (d := ⟨φ₁.val.symm c.val, rootedAutSubgroup_map_child φ₁⁻¹ c⟩)
          (canonLabel_symm_child_eq hT φ₁ c)) y).val = y.val
        rw [childTransport_trans, childTransport_self]; rfl
      rw [hcancel]
      dsimp only [subtreePullIso]; congr 1
      have hcomp : ∀ (f : T.neighborSet r)
          (hf : f = ⟨φ₂.val.symm d₁.val, rootedAutSubgroup_map_child φ₂⁻¹ d₁⟩)
          (hlf : canonLabel T hT r c.val = canonLabel T hT r f.val),
          (childTransport hT hlf x).val =
          (childTransport hT (d := ⟨φ₂.val.symm d₁.val, rootedAutSubgroup_map_child φ₂⁻¹ d₁⟩)
            hlab₂ (childTransport hT hlab₁ x)).val := by
        intro f hf hlf; subst hf
        exact (congrArg (fun ψ ↦ (ψ x).val)
          (childTransport_trans hT hlab₁
            (e := ⟨φ₂.val.symm d₁.val, rootedAutSubgroup_map_child φ₂⁻¹ d₁⟩) hlab₂)).symm
      exact hcomp _ hsymm_mul _
    exact haux _ hd₁ _ _
  · funext s; apply Equiv.ext; intro c; apply Subtype.ext; apply Subtype.ext; rfl

/-- **Automorphism Group Semidirect-Product Decomposition**: for any finite rooted tree `(T, r)`,
`rootedAutSubgroup T r` is isomorphic to the semidirect product `(∏ c, Aut(T_c)) ⋊ (∏ C, Perm C)`
of child-subtree automorphism groups and permutations within each child isomorphism class. -/
noncomputable def rootedAutSubgroupMulEquivSemidirect {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    rootedAutSubgroup T r ≃*
      RootedAutBase T hT r ⋊[rootedAutSemidirectAct T hT r] RootedAutTop T hT r where
  toFun φ := ⟨rootedAutBaseMap hT φ, rootedAutTopMap hT φ⟩
  invFun := rootedAutFromSemidirect hT
  left_inv := rootedAutFromSemidirect_left_inv hT
  right_inv := rootedAutFromSemidirect_right_inv hT
  map_mul' := rootedAutSubgroup_map_mul hT

/-- **Automorphism Group Cardinality Formula**: for a finite tree `T` rooted at `r`,
`|Aut(T, r)| = (∏ c ∈ N(r), |Aut(T_c, c)|) * ∏ s ∈ canon(N(r)), |{c ∈ N(r) | canon(c) = s}|!`. -/
theorem natCard_rootedAutSubgroup_eq {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r : V) :
    Nat.card (rootedAutSubgroup T r) =
      (∏ c : T.neighborSet r,
        Nat.card (rootedAutSubgroup (subtreeGraph T hT r c.val)
          ⟨c.val, self_mem_subtreeVerts hT r c.val⟩)) *
      ∏ s ∈ (T.neighborFinset r).image (canonLabel T hT r),
        ((T.neighborFinset r).filter fun c ↦ canonLabel T hT r c = s).card ! := by
  classical
  let eProd :
      (RootedAutBase T hT r ⋊[rootedAutSemidirectAct T hT r] RootedAutTop T hT r) ≃
      RootedAutBase T hT r × RootedAutTop T hT r :=
    { toFun := fun p ↦ (p.left, p.right)
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have himg : ∀ s, (s ∈ (T.neighborFinset r).image (canonLabel T hT r)) ↔
      (∃ c : T.neighborSet r, canonLabel T hT r c.val = s) := by
    intro s
    simp only [Finset.mem_image, mem_neighborFinset, mem_neighborSet, Subtype.exists]
    exact ⟨fun ⟨c, hc, hcs⟩ ↦ ⟨c, hc, hcs⟩, fun ⟨c, hc, hcs⟩ ↦ ⟨c, hc, hcs⟩⟩
  let eIdx :
      {s : CanonTree // ∃ c : T.neighborSet r, canonLabel T hT r c.val = s} ≃
      ((T.neighborFinset r).image (canonLabel T hT r)) :=
    { toFun := fun s ↦ ⟨s.val, (himg s.val).mpr s.property⟩
      invFun := fun s ↦ ⟨s.val, (himg s.val).mp s.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let _ : Fintype {s : CanonTree // ∃ c : T.neighborSet r, canonLabel T hT r c.val = s} :=
    Fintype.ofEquiv _ eIdx.symm
  have heq : Nat.card (rootedAutSubgroup T r) =
      Nat.card (RootedAutBase T hT r) * Nat.card (RootedAutTop T hT r) := by
    rw [Nat.card_congr (rootedAutSubgroupMulEquivSemidirect hT r).toEquiv,
      Nat.card_congr eProd, Nat.card_prod]
  rw [heq]
  congr 1
  · exact Nat.card_pi
  · rw [Nat.card_pi, ← Finset.prod_coe_sort ((T.neighborFinset r).image (canonLabel T hT r))]
    refine Fintype.prod_equiv eIdx _ _ fun s ↦ ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    congr 1
    let eFib :
        {c : T.neighborSet r // canonLabel T hT r c.val = s.val} ≃
        ((T.neighborFinset r).filter fun c ↦ canonLabel T hT r c = s.val) :=
      { toFun := fun c ↦ ⟨c.val.val, Finset.mem_filter.mpr
          ⟨(mem_neighborFinset T r c.val.val).mpr c.val.property, c.property⟩⟩
        invFun := fun c ↦ ⟨⟨c.val, (mem_neighborFinset T r c.val).mp
          (Finset.mem_filter.mp c.property).1⟩, (Finset.mem_filter.mp c.property).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Nat.card_eq_fintype_card, Nat.card_congr eFib, Nat.card_eq_fintype_card, Fintype.card_coe]
    rfl

end AutDecomposition

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

private lemma fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a <;> simp

private lemma pathGraph3_aut_mid_cases (φ : rootedAutSubgroup (pathGraph 3) 1) :
    φ = 1 ∨ φ.val = ⟨Equiv.swap 0 2, by decide⟩ := by
  have h1 : φ.val 1 = 1 := φ.property
  have hadj0 : (pathGraph 3).Adj 1 (φ.val 0) := by
    have h01 : (pathGraph 3).Adj 1 0 := by decide
    simpa [h1] using φ.val.map_adj_iff.mpr h01
  have h0 : φ.val 0 = 0 ∨ φ.val 0 = 2 := by
    have hval := (pathGraph_adj).mp hadj0
    rcases fin3_cases (φ.val 0) with h0' | h0' | h0' <;> simp_all
  rcases h0 with h0 | h0
  · left; apply rootedAutSubgroup_ext; intro i
    have h2 : φ.val 2 = 2 := by
      have hn0 : φ.val 2 ≠ φ.val 0 := φ.val.injective.ne (by decide)
      have hn1 : φ.val 2 ≠ φ.val 1 := φ.val.injective.ne (by decide)
      rw [h0] at hn0; rw [h1] at hn1
      rcases fin3_cases (φ.val 2) with h2' | h2' | h2' <;> simp_all
    fin_cases i <;> simp [h0, h1, h2]
  · right; ext i
    have h2 : φ.val 2 = 0 := by
      have hn0 : φ.val 2 ≠ φ.val 0 := φ.val.injective.ne (by decide)
      have hn1 : φ.val 2 ≠ φ.val 1 := φ.val.injective.ne (by decide)
      rw [h0] at hn0; rw [h1] at hn1
      rcases fin3_cases (φ.val 2) with h2' | h2' | h2' <;> simp_all
    fin_cases i <;> simp [h0, h1, h2, Equiv.swap_apply_of_ne_of_ne]

/-- The 3-vertex path rooted at its midpoint `1` has automorphism group of order `2`. -/
theorem natCard_rootedAutSubgroup_pathGraph_three_mid :
    Nat.card (rootedAutSubgroup (pathGraph 3) 1) = 2 := by
  let swap02 : rootedAutSubgroup (pathGraph 3) 1 := ⟨⟨Equiv.swap 0 2, by decide⟩, rfl⟩
  let e : rootedAutSubgroup (pathGraph 3) 1 ≃ Bool :=
    { toFun := fun φ ↦ decide (φ.val 0 = 2)
      invFun := fun b ↦ if b then swap02 else 1
      left_inv := fun φ ↦ by
        rcases pathGraph3_aut_mid_cases φ with rfl | h
        · simp
        · have h0 : φ.val 0 = 2 := by rw [h]; rfl
          simp only [h0, decide_true, ↓reduceIte]
          exact Subtype.ext h.symm
      right_inv := fun b ↦ by cases b <;> decide }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- In `pathGraph 3` rooted at `1`, the two leaves `0` and `2` lie in the same orbit and share the
same `rootPathLabels`. -/
theorem same_orbit_pathGraph_three_mid_leaves :
    (∃ φ ∈ rootedAutSubgroup (pathGraph 3) 1, φ 0 = 2) ∧
      rootPathLabels (pathGraph 3) (isTree_pathGraph_add_one 2) 1 0 =
        rootPathLabels (pathGraph 3) (isTree_pathGraph_add_one 2) 1 2 := by
  refine ⟨⟨⟨Equiv.swap 0 2, by decide⟩, rfl, rfl⟩, ?_⟩
  exact (same_orbit_rootedAut_iff_rootPathLabels_eq
    (isTree_pathGraph_add_one 2) 1 0 2).mp ⟨⟨Equiv.swap 0 2, by decide⟩, rfl, rfl⟩

/-- The 3-vertex path rooted at an endpoint `0` has trivial automorphism group of order `1`. -/
theorem natCard_rootedAutSubgroup_pathGraph_three_end :
    Nat.card (rootedAutSubgroup (pathGraph 3) 0) = 1 := by
  have huniq : ∀ φ : rootedAutSubgroup (pathGraph 3) 0, φ = 1 := by
    intro φ
    have h0 : φ.val 0 = 0 := φ.property
    have hadj1 : (pathGraph 3).Adj 0 (φ.val 1) := by
      have h01 : (pathGraph 3).Adj 0 1 := by decide
      simpa [h0] using φ.val.map_adj_iff.mpr h01
    have h1 : φ.val 1 = 1 := by
      have hval := (pathGraph_adj).mp hadj1
      rcases fin3_cases (φ.val 1) with h1' | h1' | h1' <;> simp_all
    have h2 : φ.val 2 = 2 := by
      have hn0 : φ.val 2 ≠ φ.val 0 := φ.val.injective.ne (by decide)
      have hn1 : φ.val 2 ≠ φ.val 1 := φ.val.injective.ne (by decide)
      rw [h0] at hn0; rw [h1] at hn1
      rcases fin3_cases (φ.val 2) with h2' | h2' | h2' <;> simp_all
    apply rootedAutSubgroup_ext; intro i; fin_cases i <;> simp [h0, h1, h2]
  let e : rootedAutSubgroup (pathGraph 3) 0 ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ 1
      left_inv := fun φ ↦ (huniq φ).symm
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_unit]

/-- In `pathGraph 3` rooted at `0`, all three vertices have pairwise distinct `rootPathLabels`. -/
theorem distinct_orbits_pathGraph_three_end :
    Pairwise fun i j : Fin 3 ↦
      rootPathLabels (pathGraph 3) (isTree_pathGraph_add_one 2) 0 i ≠
        rootPathLabels (pathGraph 3) (isTree_pathGraph_add_one 2) 0 j := by
  intro i j hij heq
  obtain ⟨φ, hφ, hφij⟩ :=
    (same_orbit_rootedAut_iff_rootPathLabels_eq (isTree_pathGraph_add_one 2) 0 i j).mpr heq
  have h1 : (⟨φ, hφ⟩ : rootedAutSubgroup (pathGraph 3) 0) = 1 := by
    have hcard := natCard_rootedAutSubgroup_pathGraph_three_end
    exact (Nat.card_eq_one_iff_unique.mp hcard).1.elim _ _
  have hid : φ = Iso.refl := congrArg Subtype.val h1
  rw [hid] at hφij
  exact hij hφij

/-- The 4-vertex star graph centered at `0` has automorphism group of order `3! = 6`. -/
theorem natCard_rootedAutSubgroup_starGraph_four :
    Nat.card (rootedAutSubgroup (starGraph (0 : Fin 4)) 0) = 6 := by
  classical
  let L := {x : Fin 4 // x ≠ 0}
  let e : rootedAutSubgroup (starGraph (0 : Fin 4)) 0 ≃ Equiv.Perm L :=
    { toFun := fun φ ↦
        { toFun := fun x ↦ ⟨φ.val x.val, fun h ↦
            x.property (φ.val.injective (h.trans φ.property.symm))⟩
          invFun := fun x ↦ ⟨φ.val.symm x.val, fun h ↦
            x.property (φ.val.symm.injective
              (h.trans (φ.val.symm_apply_eq.mpr φ.property.symm).symm))⟩
          left_inv := fun x ↦ Subtype.ext (φ.val.symm_apply_apply x.val)
          right_inv := fun x ↦ Subtype.ext (φ.val.apply_symm_apply x.val) }
      invFun := fun σ ↦
        let f : Fin 4 ≃ Fin 4 :=
          { toFun := fun x ↦ if hx : x = 0 then 0 else (σ ⟨x, hx⟩).val
            invFun := fun y ↦ if hy : y = 0 then 0 else (σ.symm ⟨y, hy⟩).val
            left_inv := fun x ↦ by
              by_cases hx : x = 0
              · simp [hx]
              · simp [hx, (σ ⟨x, hx⟩).property]
            right_inv := fun y ↦ by
              by_cases hy : y = 0
              · simp [hy]
              · simp [hy, (σ.symm ⟨y, hy⟩).property] }
        have hf0 : f 0 = 0 := by simp [f]
        have hfne : ∀ {x : Fin 4} (hx : x ≠ 0), f x ≠ 0 := by
          intro x hx; simp [f, hx, (σ ⟨x, hx⟩).property]
        have hadj : ∀ {u v : Fin 4},
            (starGraph (0 : Fin 4)).Adj (f u) (f v) ↔ (starGraph (0 : Fin 4)).Adj u v := by
          intro u v
          simp only [starGraph_adj, ne_eq, f.injective.eq_iff]
          by_cases hu : u = 0 <;> by_cases hv : v = 0
          · simp [hu, hv]
          · simp [hu, hv, hf0]
          · simp [hu, hv, hf0]
          · simp [hu, hv, hfne hu, hfne hv]
        ⟨⟨f, hadj⟩, hf0⟩
      left_inv := fun φ ↦ by
        apply rootedAutSubgroup_ext; intro x
        by_cases hx : x = 0
        · simp [hx, show φ.val 0 = 0 from φ.property]
        · simp [hx]
      right_inv := fun σ ↦ by ext x; simp [x.property] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm]
  have hcard : Fintype.card L = 3 := by decide
  rw [hcard]; decide

end Witnesses

end SimpleGraph
