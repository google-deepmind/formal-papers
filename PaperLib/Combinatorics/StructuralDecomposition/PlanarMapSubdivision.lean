module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapSurgery
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic

import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import PaperLib.Topology.JordanCurve.PlanarGraph.Models

/-!
# Planar Map Planarity Bridge and Triangular-Face Subdivision

Connects combinatorial genus-zero maps (`SimpleGraph.PlanarMap`) to planar rotation systems
(`SimpleGraph.PlanarRotation`), map planarity (`SimpleGraph.IsMapPlanar`), Wagner planarity, and
topological planarity (`SimpleGraph.IsTopologicallyPlanar`), and develops triangular-face vertex
subdivision (`SimpleGraph.TriangleFace.subdivide`) starting from the base triangulation on $K_3$
(`SimpleGraph.k3PlanarMap`).

## Main declarations

* `SimpleGraph.PlanarMap.toPlanarRotation`, `SimpleGraph.PlanarMap.toPlanarRotation_rot`:
  conversion from `SimpleGraph.PlanarMap G` to `SimpleGraph.PlanarRotation G`.
* `SimpleGraph.PlanarMap.isMapPlanar`, `SimpleGraph.PlanarMap.isWagnerPlanar`,
  `SimpleGraph.PlanarMap.isTopologicallyPlanar`: every preconnected finite simple graph admitting a
  combinatorial `PlanarMap` is map-, Wagner-, and topologically planar.
* `SimpleGraph.TriangleFace`, `SimpleGraph.TriangleFace.adj_ab`,
  `SimpleGraph.TriangleFace.adj_bc`, `SimpleGraph.TriangleFace.adj_ca`,
  `SimpleGraph.TriangleFace.rotate`, `SimpleGraph.TriangleFace.ofIso`: triangular faces in a
  combinatorial planar map, cyclic rotation, and isomorphism transport.
* `SimpleGraph.TriangleFace.subdivide`: subdividing a triangular face `(a, b, c)` by inserting a
  new vertex `none : Option V` adjacent to `a, b, c` yields a planar map on the extended graph
  together with the three newly created triangular faces `(b, c, none)`, `(c, a, none)`, and
  `(a, b, none)`.
* `SimpleGraph.k3PlanarMap`, `SimpleGraph.k4Subdivide_isTopologicallyPlanar`: base planar map and
  triangular face on $K_3$, together with a subdivision witness yielding a planar triangulation on
  four vertices.

## References

* Matteo Nerini, Zheyu Wu, Shanpu Shen, Bruno Clerckx, *Low-Complexity Planar Beyond-Diagonal
  RIS Architecture Design Using Graph Theory*, arXiv:2601.03831 (2026) (source licensed under CC
  BY 4.0).
-/

public section

namespace SimpleGraph

open Equiv Equiv.Perm

/-! ### 1. PlanarMap to PlanarRotation and Planarity Bridge -/

section PlanarMapTransfer

variable {V : Type*}

/-- Converts a combinatorial `SimpleGraph.PlanarMap G` into a `SimpleGraph.PlanarRotation G` with
the same vertex-rotation permutation `M.rot`. -/
@[expose]
def PlanarMap.toPlanarRotation {G : SimpleGraph V} (M : PlanarMap G) : PlanarRotation G where
  rot := M.rot
  fst_rot := M.rot_fst
  sameCycle_of_fst_eq := M.sameCycle_of_fst_eq
  euler_eq_two := M.euler_eq_two

/-- The rotation permutation of `M.toPlanarRotation` equals `M.rot`. -/
@[simp]
theorem PlanarMap.toPlanarRotation_rot {G : SimpleGraph V} (M : PlanarMap G) :
    M.toPlanarRotation.rot = M.rot := rfl

private lemma isMapPlanar_of_isEmpty_dart {G : SimpleGraph V}
    (hEmpty : IsEmpty G.Dart) : G.IsMapPlanar := by
  refine ⟨0, 1, 1, Fin.elim0, ⟨fun x ↦ Fin.elim0 x, ?_⟩,
    fun x ↦ Fin.elim0 x, fun x ↦ Fin.elim0 x, fun u v huv ↦ (hEmpty.false ⟨(u, v), huv⟩).elim⟩
  have hQEmpty : IsEmpty (MulAction.orbitRel.Quotient
      (Subgroup.closure ({(1 : Perm (Fin 0)), 1} : Set (Perm (Fin 0)))) (Fin 0)) :=
    ⟨fun q ↦ Quotient.inductionOn q fun x ↦ Fin.elim0 x⟩
  rw [mul_one, TauCeti.orbitCount_one, Nat.card_fin, Nat.card_of_isEmpty]

/-- Every preconnected finite simple graph admitting a `SimpleGraph.PlanarMap` is map-planar. -/
theorem PlanarMap.isMapPlanar [Finite V] {G : SimpleGraph V} (hconn : G.Preconnected)
    (M : PlanarMap G) : G.IsMapPlanar := by
  by_cases hne : Nonempty G.Dart
  · obtain ⟨d₀⟩ := hne
    have : Nonempty V := ⟨d₀.fst⟩
    have hGconn : G.Connected := ⟨hconn⟩
    exact M.toPlanarRotation.isMapPlanar hGconn ⟨d₀⟩
  · exact isMapPlanar_of_isEmpty_dart (not_nonempty_iff.mp hne)

/-- Every preconnected finite simple graph admitting a `SimpleGraph.PlanarMap` is Wagner-planar. -/
theorem PlanarMap.isWagnerPlanar [Finite V] {G : SimpleGraph V} (hconn : G.Preconnected)
    (M : PlanarMap G) : G.IsWagnerPlanar :=
  (M.isMapPlanar hconn).isWagnerPlanar

/-- Every preconnected finite simple graph admitting a `SimpleGraph.PlanarMap` is topologically
planar. -/
theorem PlanarMap.isTopologicallyPlanar [Finite V] {G : SimpleGraph V} (hconn : G.Preconnected)
    (M : PlanarMap G) : G.IsTopologicallyPlanar :=
  (isTopologicallyPlanar_iff_isWagnerPlanar G).mpr (M.isWagnerPlanar hconn)

end PlanarMapTransfer

/-! ### 2. Triangular Faces and Triangular-Face Subdivision -/

section TriangularSubdivision

variable {V W : Type*}

/-- A triangular face `(a, b, c)` in a combinatorial planar map `M` on `G`: three distinct
vertices `a, b, c` connected by darts `d₀ = (a → b)`, `d₁ = (b → c)`, `d₂ = (c → a)` forming a
`3`-cycle under `M.facePerm`. -/
@[ext]
structure TriangleFace {G : SimpleGraph V} (M : PlanarMap G) (a b c : V) where
  /-- Distinctness `a ≠ b`. -/
  hab : a ≠ b
  /-- Distinctness `b ≠ c`. -/
  hbc : b ≠ c
  /-- Distinctness `c ≠ a`. -/
  hca : c ≠ a
  /-- Dart `a → b` along the triangular face. -/
  d₀ : G.Dart
  /-- Dart `b → c` along the triangular face. -/
  d₁ : G.Dart
  /-- Dart `c → a` along the triangular face. -/
  d₂ : G.Dart
  /-- Endpoints of `d₀`. -/
  hd₀ : d₀.toProd = (a, b)
  /-- Endpoints of `d₁`. -/
  hd₁ : d₁.toProd = (b, c)
  /-- Endpoints of `d₂`. -/
  hd₂ : d₂.toProd = (c, a)
  /-- `M.facePerm d₀ = d₁`. -/
  step₀ : M.facePerm d₀ = d₁
  /-- `M.facePerm d₁ = d₂`. -/
  step₁ : M.facePerm d₁ = d₂
  /-- `M.facePerm d₂ = d₀`. -/
  step₂ : M.facePerm d₂ = d₀

/-- Adjacency `G.Adj a b` witnessed by the first dart `d₀` of a triangular face. -/
theorem TriangleFace.adj_ab {G : SimpleGraph V} {M : PlanarMap G} {a b c : V}
    (T : TriangleFace M a b c) : G.Adj a b := by
  have hfst : T.d₀.fst = a := congrArg Prod.fst T.hd₀
  have hsnd : T.d₀.snd = b := congrArg Prod.snd T.hd₀
  have hadj := T.d₀.adj
  rwa [hfst, hsnd] at hadj

/-- Adjacency `G.Adj b c` witnessed by the second dart `d₁` of a triangular face. -/
theorem TriangleFace.adj_bc {G : SimpleGraph V} {M : PlanarMap G} {a b c : V}
    (T : TriangleFace M a b c) : G.Adj b c := by
  have hfst : T.d₁.fst = b := congrArg Prod.fst T.hd₁
  have hsnd : T.d₁.snd = c := congrArg Prod.snd T.hd₁
  have hadj := T.d₁.adj
  rwa [hfst, hsnd] at hadj

/-- Adjacency `G.Adj c a` witnessed by the third dart `d₂` of a triangular face. -/
theorem TriangleFace.adj_ca {G : SimpleGraph V} {M : PlanarMap G} {a b c : V}
    (T : TriangleFace M a b c) : G.Adj c a := by
  have hfst : T.d₂.fst = c := congrArg Prod.fst T.hd₂
  have hsnd : T.d₂.snd = a := congrArg Prod.snd T.hd₂
  have hadj := T.d₂.adj
  rwa [hfst, hsnd] at hadj

/-- Cyclic permutation of a triangular face `(a, b, c) ↦ (b, c, a)`. -/
def TriangleFace.rotate {G : SimpleGraph V} {M : PlanarMap G} {a b c : V}
    (T : TriangleFace M a b c) : TriangleFace M b c a where
  hab := T.hbc
  hbc := T.hca
  hca := T.hab
  d₀ := T.d₁
  d₁ := T.d₂
  d₂ := T.d₀
  hd₀ := T.hd₁
  hd₁ := T.hd₂
  hd₂ := T.hd₀
  step₀ := T.step₁
  step₁ := T.step₂
  step₂ := T.step₀

/-- Transport a `TriangleFace` along a graph isomorphism `e : G ≃g H`. -/
def TriangleFace.ofIso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {M : PlanarMap G} {a b c : V} (T : TriangleFace M a b c) :
    TriangleFace (M.ofIso e) (e a) (e b) (e c) where
  hab := e.injective.ne T.hab
  hbc := e.injective.ne T.hbc
  hca := e.injective.ne T.hca
  d₀ := PlanarMap.dartEquivOfIso e T.d₀
  d₁ := PlanarMap.dartEquivOfIso e T.d₁
  d₂ := PlanarMap.dartEquivOfIso e T.d₂
  hd₀ := Prod.ext (by simp [congrArg Prod.fst T.hd₀]) (by simp [congrArg Prod.snd T.hd₀])
  hd₁ := Prod.ext (by simp [congrArg Prod.fst T.hd₁]) (by simp [congrArg Prod.snd T.hd₁])
  hd₂ := Prod.ext (by simp [congrArg Prod.fst T.hd₂]) (by simp [congrArg Prod.snd T.hd₂])
  step₀ := by rw [PlanarMap.ofIso_facePerm, T.step₀]
  step₁ := by rw [PlanarMap.ofIso_facePerm, T.step₁]
  step₂ := by rw [PlanarMap.ofIso_facePerm, T.step₂]

private lemma addChord_facePerm_eq [Finite V] {G : SimpleGraph V} [inst : DecidableEq G.Dart]
    (M : PlanarMap G) {d₁ d₂ : G.Dart} (hface : M.SameFace d₁ d₂)
    (hne : d₁.fst ≠ d₂.fst) (hnadj : ¬ G.Adj d₁.fst d₂.fst) :
    (M.addChord hface hne hnadj).facePerm =
      (dartEquivAddEdge G hne hnadj).permCongr (addChordSumRot M d₁ d₂ * addEdgeSumSymm G) := by
  have hrot : (M.addChord hface hne hnadj).rot =
      (dartEquivAddEdge G hne hnadj).permCongr
        (@addChordSumRot _ G (Classical.decEq G.Dart) M d₁ d₂) := rfl
  have hsub : @addChordSumRot _ G (Classical.decEq G.Dart) M d₁ d₂ =
      addChordSumRot M d₁ d₂ :=
    congrArg (fun d ↦ @addChordSumRot V G d M d₁ d₂) (Subsingleton.elim _ inst)
  rw [PlanarMap.facePerm_def, hrot, hsub, ← addEdgeSumSymm_permCongr (G := G) hne hnadj,
    ← Equiv.permCongr_mul]

/-- **Triangular-Face Subdivision Step**: given a finite simple graph `G` with a planar map `M` and
a triangular face `(a, b, c)`, adjoining a new vertex `none : Option V` connected to `some a`,
`some b`, and `some c` yields a planar map on `G'` with new triangular faces `(b, c, none)`,
`(c, a, none)`, and `(a, b, none)`. -/
noncomputable def TriangleFace.subdivide [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    {a b c : V} (T : TriangleFace M a b c) :
    Σ G' : SimpleGraph (Option V),
      { M' : PlanarMap G' //
        (∀ x y : Option V, G'.Adj x y ↔
          match x, y with
          | some u, some v => G.Adj u v
          | none, some v => v = a ∨ v = b ∨ v = c
          | some u, none => u = a ∨ u = b ∨ u = c
          | none, none => False) ∧
        Nonempty (TriangleFace M' (some b) (some c) none) ∧
        Nonempty (TriangleFace M' (some c) (some a) none) ∧
        Nonempty (TriangleFace M' (some a) (some b) none) } := by
  classical
  have hd₀_fst : T.d₀.fst = a := congrArg Prod.fst T.hd₀
  have hd₀_snd : T.d₀.snd = b := congrArg Prod.snd T.hd₀
  have hd₁_fst : T.d₁.fst = b := congrArg Prod.fst T.hd₁
  have hd₁_snd : T.d₁.snd = c := congrArg Prod.snd T.hd₁
  have hd₂_fst : T.d₂.fst = c := congrArg Prod.fst T.hd₂
  have hd₂_snd : T.d₂.snd = a := congrArg Prod.snd T.hd₂
  -- Step 1: Attach leaf `none` to `some T.d₀.fst = some a`
  let G₁ := addLeafGraph G T.d₀.fst
  let M₁ := M.addLeaf T.d₀
  let e₁ := dartEquivAddLeaf G T.d₀.fst
  let q_na : G₁.Dart := e₁ (Sum.inr true)
  let q_an : G₁.Dart := e₁ (Sum.inr false)
  let q_ab : G₁.Dart := e₁ (Sum.inl T.d₀)
  let q_bc : G₁.Dart := e₁ (Sum.inl T.d₁)
  let q_ca : G₁.Dart := e₁ (Sum.inl T.d₂)
  have h_qna_fst : q_na.fst = none := rfl
  have h_qna_snd : q_na.snd = some a := by
    dsimp only [q_na, e₁]; rw [dartEquivAddLeaf_true]; exact congrArg some hd₀_fst
  have h_qan_fst : q_an.fst = some a := by
    dsimp only [q_an, e₁]; rw [dartEquivAddLeaf_false]; exact congrArg some hd₀_fst
  have h_qan_snd : q_an.snd = none := rfl
  have h_qab_fst : q_ab.fst = some a := by
    dsimp only [q_ab, e₁]; rw [dartEquivAddLeaf_inl]; exact congrArg some hd₀_fst
  have h_qab_snd : q_ab.snd = some b := by
    dsimp only [q_ab, e₁]; rw [dartEquivAddLeaf_inl]; exact congrArg some hd₀_snd
  have h_qbc_fst : q_bc.fst = some b := by
    dsimp only [q_bc, e₁]; rw [dartEquivAddLeaf_inl]; exact congrArg some hd₁_fst
  have h_qbc_snd : q_bc.snd = some c := by
    dsimp only [q_bc, e₁]; rw [dartEquivAddLeaf_inl]; exact congrArg some hd₁_snd
  have h_qca_fst : q_ca.fst = some c := by
    dsimp only [q_ca, e₁]; rw [dartEquivAddLeaf_inl]; exact congrArg some hd₂_fst
  have h_qca_snd : q_ca.snd = some a := by
    dsimp only [q_ca, e₁]; rw [dartEquivAddLeaf_inl]; exact congrArg some hd₂_snd
  have h₁_qna_qab : M₁.facePerm q_na = q_ab := M.addLeaf_facePerm_true T.d₀
  have h₁_qab_qbc : M₁.facePerm q_ab = q_bc := by
    have hne : M.facePerm T.d₀ ≠ T.d₀ := by
      rw [T.step₀]
      intro heq
      exact T.hab (hd₀_fst.symm.trans ((congrArg (fun d : G.Dart ↦ d.fst) heq).symm.trans hd₁_fst))
    simpa only [q_ab, q_bc, e₁, M₁, T.step₀] using M.addLeaf_facePerm_inl_of_ne hne
  have h₁_qbc_qca : M₁.facePerm q_bc = q_ca := by
    have hne : M.facePerm T.d₁ ≠ T.d₀ := by
      rw [T.step₁]
      intro heq
      exact T.hca (hd₂_fst.symm.trans ((congrArg (fun d : G.Dart ↦ d.fst) heq).trans hd₀_fst))
    simpa only [q_bc, q_ca, e₁, M₁, T.step₁] using M.addLeaf_facePerm_inl_of_ne hne
  have h₁_qca_qan : M₁.facePerm q_ca = q_an := M.addLeaf_facePerm_prev_eq_false T.step₂
  have h₁_qan_qna : M₁.facePerm q_an = q_na := M.addLeaf_facePerm_false T.d₀
  -- Step 2: Add chord `(none → some b)` across face `(q_na, q_ab, q_bc, q_ca, q_an)`
  have hface₁ : M₁.SameFace q_na q_bc := ⟨2, by
    rw [zpow_two, Perm.mul_apply, h₁_qna_qab, h₁_qab_qbc]⟩
  have hne₁ : q_na.fst ≠ q_bc.fst := by rw [h_qna_fst, h_qbc_fst]; simp
  have hnadj₁ : ¬ G₁.Adj q_na.fst q_bc.fst := by
    rw [h_qna_fst, h_qbc_fst]
    intro hadj
    change b = T.d₀.fst at hadj
    exact T.hab (hd₀_fst ▸ hadj).symm
  let G₂ := addEdgeGraph G₁ q_na.fst q_bc.fst
  let M₂ := M₁.addChord hface₁ hne₁ hnadj₁
  let e₂ := dartEquivAddEdge G₁ hne₁ hnadj₁
  let r_nb : G₂.Dart := e₂ (Sum.inr false)
  let r_bn : G₂.Dart := e₂ (Sum.inr true)
  let r_na : G₂.Dart := e₂ (Sum.inl q_na)
  let r_ab : G₂.Dart := e₂ (Sum.inl q_ab)
  let r_bc : G₂.Dart := e₂ (Sum.inl q_bc)
  let r_ca : G₂.Dart := e₂ (Sum.inl q_ca)
  let r_an : G₂.Dart := e₂ (Sum.inl q_an)
  have h₂_rnb_rbc : M₂.facePerm r_nb = r_bc := M₁.addChord_facePerm_false hface₁ hne₁ hnadj₁
  have h₂_rbc_rca : M₂.facePerm r_bc = r_ca := by
    have hd12 : M₁.facePerm q_bc ≠ q_na ∧ M₁.facePerm q_bc ≠ q_bc := by
      rw [h₁_qbc_qca]
      refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
      · have h := congrArg (fun d : G₁.Dart ↦ d.fst) heq
        rw [h_qca_fst, h_qna_fst] at h; cases h
      · have h := congrArg (fun d : G₁.Dart ↦ d.fst) heq
        rw [h_qca_fst, h_qbc_fst] at h; exact T.hbc (Option.some.inj h).symm
    rw [addChord_facePerm_eq M₁ hface₁ hne₁ hnadj₁, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      addChordSumFace_inl_of_ne M₁ hd12.1 hd12.2, h₁_qbc_qca]
  have h₂_rca_ran : M₂.facePerm r_ca = r_an := by
    have hd12 : M₁.facePerm q_ca ≠ q_na ∧ M₁.facePerm q_ca ≠ q_bc := by
      rw [h₁_qca_qan]
      refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
      · have h := congrArg (fun d : G₁.Dart ↦ d.fst) heq
        rw [h_qan_fst, h_qna_fst] at h; cases h
      · have h := congrArg (fun d : G₁.Dart ↦ d.fst) heq
        rw [h_qan_fst, h_qbc_fst] at h; exact T.hab (Option.some.inj h)
    rw [addChord_facePerm_eq M₁ hface₁ hne₁ hnadj₁, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      addChordSumFace_inl_of_ne M₁ hd12.1 hd12.2, h₁_qca_qan]
  have h₂_ran_rnb : M₂.facePerm r_an = r_nb :=
    M₁.addChord_facePerm_prev_eq_false hface₁ hne₁ hnadj₁ h₁_qan_qna
  have h₂_rbn_rna : M₂.facePerm r_bn = r_na := M₁.addChord_facePerm_true hface₁ hne₁ hnadj₁
  have h₂_rna_rab : M₂.facePerm r_na = r_ab := by
    have hd12 : M₁.facePerm q_na ≠ q_na ∧ M₁.facePerm q_na ≠ q_bc := by
      rw [h₁_qna_qab]
      refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
      · have h := congrArg (fun d : G₁.Dart ↦ d.fst) heq
        rw [h_qab_fst, h_qna_fst] at h; cases h
      · have h := congrArg (fun d : G₁.Dart ↦ d.fst) heq
        rw [h_qab_fst, h_qbc_fst] at h; exact T.hab (Option.some.inj h)
    rw [addChord_facePerm_eq M₁ hface₁ hne₁ hnadj₁, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      addChordSumFace_inl_of_ne M₁ hd12.1 hd12.2, h₁_qna_qab]
  have h₂_rab_rbn : M₂.facePerm r_ab = r_bn := by
    rw [addChord_facePerm_eq M₁ hface₁ hne₁ hnadj₁, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact congrArg e₂ (addChordSumFace_inl_eq_second M₁ (d₁ := q_na) h₁_qab_qbc)
  -- Step 3: Add chord `(none → some c)` across face `(r_nb, r_bc, r_ca, r_an)`
  have hface₂ : M₂.SameFace r_nb r_ca := ⟨2, by
    rw [zpow_two, Perm.mul_apply, h₂_rnb_rbc, h₂_rbc_rca]⟩
  have hne₂ : r_nb.fst ≠ r_ca.fst := by
    change q_na.fst ≠ q_ca.fst
    rw [h_qna_fst, h_qca_fst]
    simp
  have hnadj₂ : ¬ G₂.Adj r_nb.fst r_ca.fst := by
    change ¬ (addEdgeGraph G₁ q_na.fst q_bc.fst).Adj q_na.fst q_ca.fst
    rw [addEdgeGraph_adj, h_qna_fst, h_qca_fst, h_qbc_fst]
    rintro (hadj | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · change c = T.d₀.fst at hadj
      exact T.hca (hd₀_fst ▸ hadj)
    · exact T.hbc (Option.some.inj h2.symm)
    · cases h1
  let G₃ := addEdgeGraph G₂ r_nb.fst r_ca.fst
  let M₃ := M₂.addChord hface₂ hne₂ hnadj₂
  let e₃ := dartEquivAddEdge G₂ hne₂ hnadj₂
  let s_nc : G₃.Dart := e₃ (Sum.inr false)
  let s_cn : G₃.Dart := e₃ (Sum.inr true)
  let s_nb : G₃.Dart := e₃ (Sum.inl r_nb)
  let s_bn : G₃.Dart := e₃ (Sum.inl r_bn)
  let s_na : G₃.Dart := e₃ (Sum.inl r_na)
  let s_ab : G₃.Dart := e₃ (Sum.inl r_ab)
  let s_bc : G₃.Dart := e₃ (Sum.inl r_bc)
  let s_ca : G₃.Dart := e₃ (Sum.inl r_ca)
  let s_an : G₃.Dart := e₃ (Sum.inl r_an)
  have h₃_snc_sca : M₃.facePerm s_nc = s_ca := M₂.addChord_facePerm_false hface₂ hne₂ hnadj₂
  have h₃_sca_san : M₃.facePerm s_ca = s_an := by
    have hd12 : M₂.facePerm r_ca ≠ r_nb ∧ M₂.facePerm r_ca ≠ r_ca := by
      rw [h₂_rca_ran]
      refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
      · have h := congrArg (fun d : G₂.Dart ↦ d.fst) heq
        change q_an.fst = q_na.fst at h
        rw [h_qan_fst, h_qna_fst] at h; cases h
      · have h := congrArg (fun d : G₂.Dart ↦ d.fst) heq
        change q_an.fst = q_ca.fst at h
        rw [h_qan_fst, h_qca_fst] at h; exact T.hca (Option.some.inj h).symm
    rw [addChord_facePerm_eq M₂ hface₂ hne₂ hnadj₂, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      addChordSumFace_inl_of_ne M₂ hd12.1 hd12.2, h₂_rca_ran]
  have h₃_san_snc : M₃.facePerm s_an = s_nc :=
    M₂.addChord_facePerm_prev_eq_false hface₂ hne₂ hnadj₂ h₂_ran_rnb
  have h₃_scn_snb : M₃.facePerm s_cn = s_nb := M₂.addChord_facePerm_true hface₂ hne₂ hnadj₂
  have h₃_snb_sbc : M₃.facePerm s_nb = s_bc := by
    have hd12 : M₂.facePerm r_nb ≠ r_nb ∧ M₂.facePerm r_nb ≠ r_ca := by
      rw [h₂_rnb_rbc]
      refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
      · have h := congrArg (fun d : G₂.Dart ↦ d.fst) heq
        change q_bc.fst = q_na.fst at h
        rw [h_qbc_fst, h_qna_fst] at h; cases h
      · have h := congrArg (fun d : G₂.Dart ↦ d.fst) heq
        change q_bc.fst = q_ca.fst at h
        rw [h_qbc_fst, h_qca_fst] at h; exact T.hbc (Option.some.inj h)
    rw [addChord_facePerm_eq M₂ hface₂ hne₂ hnadj₂, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      addChordSumFace_inl_of_ne M₂ hd12.1 hd12.2, h₂_rnb_rbc]
  have h₃_sbc_scn : M₃.facePerm s_bc = s_cn := by
    rw [addChord_facePerm_eq M₂ hface₂ hne₂ hnadj₂, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact congrArg e₃ (addChordSumFace_inl_eq_second M₂ (d₁ := r_nb) h₂_rbc_rca)
  have hnot_face : ¬ M₂.SameFace r_bn r_nb := by
    intro h
    exact (M₁.addChord_not_sameFace_newDarts hface₁ hne₁ hnadj₁) h.symm
  have h₃_sbn_sna : M₃.facePerm s_bn = s_na := by
    have hpow := M₂.addChord_pow_facePerm_of_not_sameFace hface₂ hne₂ hnadj₂ hnot_face 1
    simp only [pow_one] at hpow
    rw [h₂_rbn_rna] at hpow
    exact hpow
  have hnot_face_rna : ¬ M₂.SameFace r_na r_nb := by
    intro h
    have h1 : M₂.SameFace r_bn r_na := ⟨1, by simpa using h₂_rbn_rna⟩
    exact hnot_face (h1.trans h)
  have h₃_sna_sab : M₃.facePerm s_na = s_ab := by
    have hpow := M₂.addChord_pow_facePerm_of_not_sameFace hface₂ hne₂ hnadj₂ hnot_face_rna 1
    simp only [pow_one] at hpow
    rw [h₂_rna_rab] at hpow
    exact hpow
  have hnot_face_rab : ¬ M₂.SameFace r_ab r_nb := by
    intro h
    have h1 : M₂.SameFace r_na r_ab := ⟨1, by simpa using h₂_rna_rab⟩
    exact hnot_face_rna (h1.trans h)
  have h₃_sab_sbn : M₃.facePerm s_ab = s_bn := by
    have hpow := M₂.addChord_pow_facePerm_of_not_sameFace hface₂ hne₂ hnadj₂ hnot_face_rab 1
    simp only [pow_one] at hpow
    rw [h₂_rab_rbn] at hpow
    exact hpow
  have hadj_iff : ∀ x y : Option V, G₃.Adj x y ↔
      match x, y with
      | some u, some v => G.Adj u v
      | none, some v => v = a ∨ v = b ∨ v = c
      | some u, none => u = a ∨ u = b ∨ u = c
      | none, none => False := by
    intro x y
    have hfst₁ : q_na.fst = none := h_qna_fst
    have hsnd₁ : q_bc.fst = some b := h_qbc_fst
    have hfst₂ : r_nb.fst = none := h_qna_fst
    have hsnd₂ : r_ca.fst = some c := h_qca_fst
    have hg3 : G₃.Adj x y ↔ G₂.Adj x y ∨ x ≠ y ∧
        (x = none ∧ y = some c ∨ x = some c ∧ y = none) := by
      dsimp only [G₃]
      rw [addEdgeGraph_adj, hfst₂, hsnd₂]
    have hg2 : G₂.Adj x y ↔ G₁.Adj x y ∨ x ≠ y ∧
        (x = none ∧ y = some b ∨ x = some b ∧ y = none) := by
      dsimp only [G₂]
      rw [addEdgeGraph_adj, hfst₁, hsnd₁]
    rw [hg3, hg2]
    rcases x with _ | u <;> rcases y with _ | v
    · have hleaf : ¬ G₁.Adj none none := fun h ↦ h
      simp only [hleaf, ne_eq, not_true_eq_false, false_and, or_self]
    · have hleaf : G₁.Adj none (some v) ↔ v = a := by
        change (v = T.d₀.fst) ↔ v = a
        rw [hd₀_fst]
      rw [hleaf]
      constructor
      · rintro ((h | ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩) | ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl (Option.some.inj h))
        · cases h
        · exact Or.inr (Or.inr (Option.some.inj h))
        · cases h
      · rintro (rfl | rfl | rfl)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr ⟨by simp, Or.inl ⟨rfl, rfl⟩⟩)
        · exact Or.inr ⟨by simp, Or.inl ⟨rfl, rfl⟩⟩
    · have hleaf : G₁.Adj (some u) none ↔ u = a := by
        change (u = T.d₀.fst) ↔ u = a
        rw [hd₀_fst]
      rw [hleaf]
      constructor
      · rintro ((h | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩) | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩)
        · exact Or.inl h
        · cases h
        · exact Or.inr (Or.inl (Option.some.inj h))
        · cases h
        · exact Or.inr (Or.inr (Option.some.inj h))
      · rintro (rfl | rfl | rfl)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr ⟨by simp, Or.inr ⟨rfl, rfl⟩⟩)
        · exact Or.inr ⟨by simp, Or.inr ⟨rfl, rfl⟩⟩
    · have hleaf : G₁.Adj (some u) (some v) ↔ G.Adj u v := Iff.rfl
      rw [hleaf]
      constructor
      · rintro ((h | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩) | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩)
        · exact h
        · cases h
        · cases h
        · cases h
        · cases h
      · exact fun h ↦ Or.inl (Or.inl h)
  have addEdge_inl_toProd : ∀ (G : SimpleGraph (Option V)) {u w : Option V}
      (hne : u ≠ w) (hnadj : ¬ G.Adj u w) (d : G.Dart),
      (dartEquivAddEdge G hne hnadj (Sum.inl d)).toProd = d.toProd :=
    fun G _ _ hne hnadj d ↦ congrArg Dart.toProd (dartEquivAddEdge_inl G hne hnadj d)
  have T_bcn : TriangleFace M₃ (some b) (some c) none :=
    { hab := by simp [T.hbc]
      hbc := by simp
      hca := by simp
      d₀ := s_bc
      d₁ := s_cn
      d₂ := s_nb
      hd₀ := by
        rw [addEdge_inl_toProd G₂ hne₂ hnadj₂ r_bc, addEdge_inl_toProd G₁ hne₁ hnadj₁ q_bc]
        exact Prod.ext h_qbc_fst h_qbc_snd
      hd₁ := by
        have hs : s_cn.toProd = (r_ca.fst, r_nb.fst) :=
          congrArg Dart.toProd (dartEquivAddEdge_true G₂ hne₂ hnadj₂)
        rw [hs]; exact Prod.ext h_qca_fst h_qna_fst
      hd₂ := by
        have hr : r_nb.toProd = (q_na.fst, q_bc.fst) :=
          congrArg Dart.toProd (dartEquivAddEdge_false G₁ hne₁ hnadj₁)
        rw [addEdge_inl_toProd G₂ hne₂ hnadj₂ r_nb, hr]
        exact Prod.ext h_qna_fst h_qbc_fst
      step₀ := h₃_sbc_scn
      step₁ := h₃_scn_snb
      step₂ := h₃_snb_sbc }
  have T_can : TriangleFace M₃ (some c) (some a) none :=
    { hab := by simp [T.hca]
      hbc := by simp
      hca := by simp
      d₀ := s_ca
      d₁ := s_an
      d₂ := s_nc
      hd₀ := by
        rw [addEdge_inl_toProd G₂ hne₂ hnadj₂ r_ca, addEdge_inl_toProd G₁ hne₁ hnadj₁ q_ca]
        exact Prod.ext h_qca_fst h_qca_snd
      hd₁ := by
        rw [addEdge_inl_toProd G₂ hne₂ hnadj₂ r_an, addEdge_inl_toProd G₁ hne₁ hnadj₁ q_an]
        exact Prod.ext h_qan_fst h_qan_snd
      hd₂ := by
        have hs : s_nc.toProd = (r_nb.fst, r_ca.fst) :=
          congrArg Dart.toProd (dartEquivAddEdge_false G₂ hne₂ hnadj₂)
        rw [hs]; exact Prod.ext h_qna_fst h_qca_fst
      step₀ := h₃_sca_san
      step₁ := h₃_san_snc
      step₂ := h₃_snc_sca }
  have T_abn : TriangleFace M₃ (some a) (some b) none :=
    { hab := by simp [T.hab]
      hbc := by simp
      hca := by simp
      d₀ := s_ab
      d₁ := s_bn
      d₂ := s_na
      hd₀ := by
        rw [addEdge_inl_toProd G₂ hne₂ hnadj₂ r_ab, addEdge_inl_toProd G₁ hne₁ hnadj₁ q_ab]
        exact Prod.ext h_qab_fst h_qab_snd
      hd₁ := by
        have hr : r_bn.toProd = (q_bc.fst, q_na.fst) :=
          congrArg Dart.toProd (dartEquivAddEdge_true G₁ hne₁ hnadj₁)
        rw [addEdge_inl_toProd G₂ hne₂ hnadj₂ r_bn, hr]
        exact Prod.ext h_qbc_fst h_qna_fst
      hd₂ := by
        rw [addEdge_inl_toProd G₂ hne₂ hnadj₂ r_na, addEdge_inl_toProd G₁ hne₁ hnadj₁ q_na]
        exact Prod.ext h_qna_fst h_qna_snd
      step₀ := h₃_sab_sbn
      step₁ := h₃_sbn_sna
      step₂ := h₃_sna_sab }
  exact ⟨G₃, ⟨M₃, hadj_iff, ⟨T_bcn⟩, ⟨T_can⟩, ⟨T_abn⟩⟩⟩

/-- Base `PlanarMap` on `K₃ = completeGraph (Fin 3)` together with outer triangular face
`(0, 1, 2)`. -/
def k3PlanarMap :
    Σ M : PlanarMap (completeGraph (Fin 3)),
      TriangleFace M (0 : Fin 3) 1 2 := by
  let G := completeGraph (Fin 3)
  let rotFun : G.Dart → G.Dart := fun d ↦
    ⟨(d.fst, match d.fst.val, d.snd.val with
      | 0, 1 => 2 | 0, 2 => 1
      | 1, 0 => 2 | 1, 2 => 0
      | 2, 0 => 1 | 2, 1 => 0
      | _, _ => d.snd), by
      rcases d with ⟨⟨u, v⟩, h⟩
      fin_cases u <;> fin_cases v <;>
        first | exact absurd rfl h | (dsimp; decide)⟩
  have hrot_inv : Function.Involutive rotFun := by
    rintro ⟨⟨u, v⟩, h⟩
    fin_cases u <;> fin_cases v <;>
      first | exact absurd rfl h | (apply Dart.ext; rfl)
  let rot : Perm G.Dart := ⟨rotFun, rotFun, hrot_inv, hrot_inv⟩
  have hrot_fst : ∀ d : G.Dart, (rot d).fst = d.fst := fun _ ↦ rfl
  let rep : Fin 3 → G.Dart
    | 0 => ⟨(0, 1), by decide⟩
    | 1 => ⟨(1, 0), by decide⟩
    | 2 => ⟨(2, 0), by decide⟩
  have hcyc_v : ∀ d : G.Dart, rot.SameCycle (rep d.fst) d := by
    rintro ⟨⟨u, v⟩, h⟩
    fin_cases u <;> fin_cases v <;>
      first | exact absurd rfl h | exact ⟨0, rfl⟩ | exact ⟨1, by apply Dart.ext; rfl⟩
  have hsame : ∀ d₁ d₂ : G.Dart, d₁.fst = d₂.fst → rot.SameCycle d₁ d₂ := by
    intro d₁ d₂ hfst
    have h1 := hcyc_v d₁
    have h2 := hcyc_v d₂
    rw [hfst] at h1
    exact h1.symm.trans h2
  have hcard : Fintype.card G.Dart = 6 := by decide
  have hE : TauCeti.orbitCount G.dartSymmPerm = 3 := by
    have hpm := G.isPerfectMatching_dartSymmPerm.two_mul_orbitCount
    rw [Nat.card_eq_fintype_card, hcard] at hpm
    omega
  have hV : TauCeti.orbitCount rot = 3 := by
    let φ : Quotient (SameCycle.setoid rot) → Fin 3 :=
      Quotient.lift (fun d : G.Dart ↦ d.fst) fun d₁ d₂ ⟨k, hk⟩ ↦ by
        have hz : ∀ (m : ℤ) (d : G.Dart), ((rot ^ m) d).fst = d.fst := fun m ↦
          Int.induction_on m (fun d ↦ rfl)
            (fun n ih d ↦ by rw [zpow_add_one, Perm.mul_apply, ih, hrot_fst])
            (fun n ih d ↦ by
              rw [zpow_sub_one, Perm.mul_apply, ih]
              have hr := hrot_fst (rot⁻¹ d)
              rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply] at hr
              exact hr.symm)
        rw [← hk, hz]
    have hinj : Function.Injective φ := fun q₁ q₂ h ↦ by
      induction q₁ using Quotient.inductionOn with | _ d₁ =>
      induction q₂ using Quotient.inductionOn with | _ d₂ =>
      exact Quotient.sound (hsame d₁ d₂ h)
    have hsurj : Function.Surjective φ := fun u ↦ by
      fin_cases u
      · exact ⟨Quotient.mk _ ⟨(0, 1), by decide⟩, rfl⟩
      · exact ⟨Quotient.mk _ ⟨(1, 0), by decide⟩, rfl⟩
      · exact ⟨Quotient.mk _ ⟨(2, 0), by decide⟩, rfl⟩
    rw [TauCeti.orbitCount_def, Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩), Nat.card_fin]
  have hF : TauCeti.orbitCount (G.dartSymmPerm * rot) = 2 := by
    rw [TauCeti.orbitCount_mul_comm]
    let fperm := rot * G.dartSymmPerm
    let faceId : G.Dart → Bool := fun d ↦
      (d.fst = 0 ∧ d.snd = 1) ∨ (d.fst = 1 ∧ d.snd = 2) ∨ (d.fst = 2 ∧ d.snd = 0)
    have hinv_id : ∀ d : G.Dart, faceId (fperm d) = faceId d := by
      rintro ⟨⟨u, v⟩, h⟩
      fin_cases u <;> fin_cases v <;>
        first | exact absurd rfl h | rfl
    have hinv_zpow : ∀ (m : ℤ) (d : G.Dart), faceId ((fperm ^ m) d) = faceId d := fun m ↦
      Int.induction_on m (fun d ↦ rfl)
        (fun n ih d ↦ by rw [zpow_add_one, Perm.mul_apply, ih, hinv_id])
        (fun n ih d ↦ by
          rw [zpow_sub_one, Perm.mul_apply, ih]
          have hf := hinv_id (fperm⁻¹ d)
          rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply] at hf
          exact hf.symm)
    let dT : G.Dart := ⟨(0, 1), by decide⟩
    let dF : G.Dart := ⟨(0, 2), by decide⟩
    have hcycF : ∀ d : G.Dart, fperm.SameCycle (if faceId d then dT else dF) d := by
      rintro ⟨⟨u, v⟩, h⟩
      fin_cases u <;> fin_cases v <;>
        first
        | exact absurd rfl h
        | exact ⟨0, rfl⟩
        | exact ⟨1, by apply Dart.ext; rfl⟩
        | exact ⟨2, by apply Dart.ext; rfl⟩
    have hsameF : ∀ d₁ d₂ : G.Dart, faceId d₁ = faceId d₂ → fperm.SameCycle d₁ d₂ := by
      intro d₁ d₂ hid
      have h1 := hcycF d₁
      have h2 := hcycF d₂
      rw [hid] at h1
      exact h1.symm.trans h2
    let ψ : Quotient (SameCycle.setoid fperm) → Bool :=
      Quotient.lift faceId fun d₁ d₂ ⟨k, hk⟩ ↦ by rw [← hk, hinv_zpow]
    have hinj : Function.Injective ψ := fun q₁ q₂ h ↦ by
      induction q₁ using Quotient.inductionOn with | _ d₁ =>
      induction q₂ using Quotient.inductionOn with | _ d₂ =>
      exact Quotient.sound (hsameF d₁ d₂ h)
    have hsurj : Function.Surjective ψ := fun b ↦ by
      cases b
      · exact ⟨Quotient.mk _ dF, rfl⟩
      · exact ⟨Quotient.mk _ dT, rfl⟩
    rw [TauCeti.orbitCount_def, Nat.card_congr (Equiv.ofBijective ψ ⟨hinj, hsurj⟩),
      Nat.card_eq_fintype_card, Fintype.card_bool]
  let M : PlanarMap G :=
    { rot := rot
      rot_fst := hrot_fst
      sameCycle_of_fst_eq := hsame
      euler_eq_two := by
        rw [hV, hE, hF, Nat.card_eq_fintype_card, hcard]
        norm_num }
  refine ⟨M, ?_⟩
  exact
    { hab := by decide
      hbc := by decide
      hca := by decide
      d₀ := ⟨(0, 1), by decide⟩
      d₁ := ⟨(1, 2), by decide⟩
      d₂ := ⟨(2, 0), by decide⟩
      hd₀ := rfl
      hd₁ := rfl
      hd₂ := rfl
      step₀ := by apply Dart.ext; rfl
      step₁ := by apply Dart.ext; rfl
      step₂ := by apply Dart.ext; rfl }

/-- Subdividing the outer triangular face of `k3PlanarMap` yields a topologically planar graph on
`Option (Fin 3)` (isomorphic to $K_4$). -/
theorem k4Subdivide_isTopologicallyPlanar :
    (k3PlanarMap.2.subdivide.1).IsTopologicallyPlanar :=
  isTopologicallyPlanar_of_card_le_four _ (by rw [Nat.card_eq_fintype_card]; decide)

end TriangularSubdivision

end SimpleGraph
