module

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CleanMap.Basic
public import TauCeti.Combinatorics.RibbonGraph.Contraction

import PaperLib.Combinatorics.RibbonGraph.CleanMap.Subdivision

/-!
# Poincaré Surface Duality, Spanning-Tree Planarity, and Bouquet Witnesses

This module develops orientation-preserving Poincaré surface duality (`RibbonGraph.dual`), the
spanning-tree contraction planarity criterion for connected uncolored ribbon graphs, and explicit
four-dart witnesses on `Fin 4`:

1. **Orientation-preserving Poincaré duality (`RibbonGraph.dual`)**: replacing `rot` by `facePerm`
   while keeping `edgeRev` exchanges vertex and face counts, conjugates `rot` by `edgeRev` as the
   dual face permutation (`M.dual.facePerm = M.edgeRev * M.rot * M.edgeRev`), preserves the
   monodromy group, connectedness, Euler characteristic, genus, and planarity, and yields the
   canonical edge-reversal double-dual isomorphism `dualDualIso : M.dual.dual.Iso M`.
2. **Spanning-tree contraction planarity**: every connected ribbon graph admits a
   `SpanningTreeContraction`, and its planarity is equivalent to the noncrossing condition on the
   contracted chord matching (`IsConnected.isPlanar_iff_isNoncrossingMatching`).
3. **Four-dart bouquet and disconnected witnesses**: on `Fin 4`, `planarBouquet` (`g = 0`, `F = 3`)
   and `torusBouquet` (`g = 1`, `F = 1`) witness both sides of `IsPlanar`, while `disconnectedPair`
   witnesses `¬ IsConnected`.

## Main declarations

* `PaperLib.RibbonGraph.dual`, `PaperLib.RibbonGraph.dualFaceEquivVertex`,
  `PaperLib.RibbonGraph.dualDualIso`: orientation-preserving Poincaré duality and double-dual
  isomorphism.
* `PaperLib.RibbonGraph.IsConnected.nonempty_spanningTreeContraction`,
  `PaperLib.RibbonGraph.IsConnected.isPlanar_iff_isNoncrossingMatching`: spanning-tree contraction
  planarity criterion.
* `PaperLib.RibbonGraph.planarBouquet`, `PaperLib.RibbonGraph.torusBouquet`,
  `PaperLib.RibbonGraph.disconnectedPair`: nontrivial four-dart witnesses on `Fin 4` for
  `IsPlanar`, `¬ IsPlanar`, `IsConnected`, and `¬ IsConnected`.
-/

public section

universe u

namespace TauCeti


open PaperLib
/-! ### Orientation-preserving Poincaré duality on `RibbonGraph` -/

end TauCeti
namespace PaperLib.RibbonGraph
open TauCeti

variable (M : RibbonGraph.{u})

/-- The orientation-preserving Poincaré dual of a ribbon graph, replacing the vertex rotation `rot`
by `facePerm` while keeping the dart set `D` and edge-reversal involution `edgeRev`. -/
@[expose] def dual : RibbonGraph.{u} where
  D := M.D
  fintypeD := M.fintypeD
  decidableEqD := M.decidableEqD
  rot := M.facePerm
  edgeRev := M.edgeRev
  isPerfectMatching_edgeRev := M.isPerfectMatching_edgeRev

/-- The vertex rotation of `M.dual` is `M.facePerm`. -/
@[simp]
theorem rot_dual : M.dual.rot = M.facePerm := (rfl)

/-- The edge-reversal involution of `M.dual` is `M.edgeRev`. -/
@[simp]
theorem edgeRev_dual : M.dual.edgeRev = M.edgeRev := (rfl)

/-- The vertices of `M.dual` are the faces of `M`, so `M.dual.vertexCount = M.faceCount`. -/
@[simp]
theorem vertexCount_dual : M.dual.vertexCount = M.faceCount := by
  rw [M.dual.vertexCount_def, M.faceCount_def]
  exact Fintype.card_congr (Equiv.refl _)

/-- Poincaré duality preserves the number of edges. -/
@[simp]
theorem edgeCount_dual : M.dual.edgeCount = M.edgeCount := by
  rw [M.dual.edgeCount_def, M.edgeCount_def]
  exact Fintype.card_congr (Equiv.refl _)

/-- The face permutation of `M.dual` is `M.edgeRev * M.rot * M.edgeRev`. -/
@[simp]
theorem facePerm_dual : M.dual.facePerm = M.edgeRev * M.rot * M.edgeRev := by
  change (M.edgeRev * M.facePerm)⁻¹ = M.edgeRev * M.rot * M.edgeRev
  rw [M.facePerm_def, mul_inv_rev, inv_inv, M.edgeRev_inv]

/-- The face permutation of `M.dual` is `M.rot` conjugated by `M.edgeRev`. -/
theorem facePerm_dual_eq_permCongr : M.dual.facePerm = M.edgeRev.permCongr M.rot := by
  rw [M.facePerm_dual, Equiv.permCongr_eq_mul, M.edgeRev_inv]

/-- Explicit bijection between the faces of `M.dual` and the vertices of `M`, sending the dual face
of `d` to the vertex of `M.edgeRev d`. -/
def dualFaceEquivVertex : M.dual.Face ≃ M.Vertex :=
  Quotient.congr M.edgeRev fun x y ↦ by
    have h (a b : M.D) : (M.edgeRev.permCongr M.rot).SameCycle a b ↔
        M.rot.SameCycle (M.edgeRev a) (M.edgeRev b) := by
      rw [Equiv.Perm.sameCycle_permCongr_iff, M.edgeRev_symm]
    exact (congrArg (fun σ : Equiv.Perm M.D ↦ σ.SameCycle x y)
      M.facePerm_dual_eq_permCongr).to_iff.trans (h x y)

/-- `dualFaceEquivVertex` sends `M.dual.faceOf d` to `M.vertexOf (M.edgeRev d)`. -/
@[simp]
theorem dualFaceEquivVertex_faceOf (d : M.D) :
    M.dualFaceEquivVertex (M.dual.faceOf d) = M.vertexOf (M.edgeRev d) := (rfl)

/-- `dualFaceEquivVertex.symm` sends `M.vertexOf d` to `M.dual.faceOf (M.edgeRev d)`. -/
@[simp]
theorem dualFaceEquivVertex_symm_vertexOf (d : M.D) :
    M.dualFaceEquivVertex.symm (M.vertexOf d) = M.dual.faceOf (M.edgeRev d) := by
  apply M.dualFaceEquivVertex.injective
  rw [M.dualFaceEquivVertex.apply_symm_apply, M.dualFaceEquivVertex_faceOf, M.edgeRev_apply_apply]

/-- The face count of `M.dual` equals the vertex count of `M`. -/
@[simp]
theorem faceCount_dual : M.dual.faceCount = M.vertexCount :=
  Fintype.card_congr M.dualFaceEquivVertex

/-- Poincaré duality preserves the monodromy group on darts. -/
@[simp]
theorem monodromyGroup_dual : M.dual.monodromyGroup = M.monodromyGroup := by
  rw [M.dual.monodromyGroup_def]
  change Subgroup.closure {M.facePerm, M.edgeRev} = M.monodromyGroup
  apply le_antisymm
  · rw [Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨M.facePerm_mem_monodromyGroup, M.edgeRev_mem_monodromyGroup⟩
  · rw [M.monodromyGroup_def, Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    have hrot : M.rot = (M.facePerm * M.edgeRev)⁻¹ :=
      (inv_eq_iff_mul_eq_one.mpr M.facePerm_mul_edgeRev_mul_rot).symm
    refine ⟨?_, Subgroup.subset_closure (by simp)⟩
    rw [hrot]
    exact inv_mem (mul_mem (Subgroup.subset_closure (by simp))
      (Subgroup.subset_closure (by simp)))

/-- Poincaré duality preserves connectedness. -/
@[simp]
theorem isConnected_dual_iff : M.dual.IsConnected ↔ M.IsConnected := by
  rw [M.dual.isConnected_iff, M.isConnected_iff, M.monodromyGroup_dual]
  rfl

/-- Poincaré duality preserves the Euler characteristic. -/
@[simp]
theorem eulerChar_dual : M.dual.eulerChar = M.eulerChar := by
  rw [M.dual.eulerChar_def, M.eulerChar_def, M.vertexCount_dual, M.edgeCount_dual,
    M.faceCount_dual]
  ring

/-- Poincaré duality preserves the combinatorial genus. -/
@[simp]
theorem genus_dual : M.dual.genus = M.genus := by
  rw [M.dual.genus_def, M.genus_def, M.eulerChar_dual]

/-- Poincaré duality preserves planarity. -/
@[simp]
theorem isPlanar_dual_iff : M.dual.IsPlanar ↔ M.IsPlanar := by
  rw [M.dual.isPlanar_iff, M.isPlanar_iff, M.isConnected_dual_iff, M.genus_dual]

/-- **Double-dual isomorphism.** The double Poincaré dual `M.dual.dual` is canonically isomorphic
to `M` via the edge-reversal permutation `M.edgeRev` on darts. -/
def dualDualIso : M.dual.dual.Iso M where
  dart := M.edgeRev
  map_rot d := by
    have h (x : M.D) : M.edgeRev (M.dual.facePerm x) = M.rot (M.edgeRev x) := by
      have hfp : M.dual.facePerm x = (M.edgeRev * M.rot * M.edgeRev) x :=
        congrArg (fun σ : Equiv.Perm M.D ↦ σ x) M.facePerm_dual
      rw [hfp, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, M.edgeRev_apply_apply]
    exact h d
  map_edgeRev _ := rfl

/-- The double-dual isomorphism acts on darts by `M.edgeRev`. -/
@[simp]
theorem dualDualIso_dart_apply (d : M.D) : M.dualDualIso.dart d = M.edgeRev d := (rfl)

/-! ### Spanning-tree contraction planarity and four-dart bouquet witnesses -/

/-- Every connected ribbon graph admits a spanning-tree contraction (`SpanningTreeContraction`). -/
theorem IsConnected.nonempty_spanningTreeContraction {M : RibbonGraph.{u}} (hM : M.IsConnected) :
    Nonempty (SpanningTreeContraction M.rot M.edgeRev) := by
  obtain ⟨hD, hpre⟩ := M.isConnected_iff.mp hM
  rw [M.monodromyGroup_def] at hpre
  have : Nonempty M.D := hD
  exact TauCeti.nonempty_spanningTreeContraction M.involutive_edgeRev hpre

/-- **Spanning-tree contraction planarity criterion.** Given any spanning-tree contraction `c` of a
connected ribbon graph `M` and a cyclic numbering `e : M.D ≃ Fin n` turning `c.rotation` into
`finRotate n`, `M` is planar if and only if the contracted chord matching `e.permCongr c.matching`
is noncrossing (`Equiv.Perm.IsNoncrossingMatching`). -/
theorem IsConnected.isPlanar_iff_isNoncrossingMatching {M : RibbonGraph.{u}}
    (hM : M.IsConnected) (c : SpanningTreeContraction M.rot M.edgeRev) {n : ℕ}
    (e : M.D ≃ Fin n) (he : e.permCongr c.rotation = finRotate n) :
    M.IsPlanar ↔ (e.permCongr c.matching).IsNoncrossingMatching := by
  have hn : n = 2 * M.edgeCount := by
    rw [← Fintype.card_fin n, ← Fintype.card_congr e, ← M.two_mul_edgeCount]
  rw [M.isPlanar_iff_eulerChar_eq_two, M.eulerChar_def,
    c.isNoncrossingMatching_permCongr_matching_iff e he,
    ← M.faceCount_eq_orbitCount_mul, ← M.vertexCount_eq_orbitCount,
    ← M.edgeCount_eq_orbitCount, hn]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨hM, ?_⟩⟩
  · have hχ := h.2
    omega
  · omega

/-- The planar two-loop bouquet on `Fin 4`, with cyclic rotation `finRotate 4` around its single
vertex and nested noncrossing edge pairing `(0 3)(1 2)`. -/
@[expose] def planarBouquet : RibbonGraph.{0} where
  D := Fin 4
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := finRotate 4
  edgeRev := Equiv.swap 0 3 * Equiv.swap 1 2
  isPerfectMatching_edgeRev := by
    rw [isPerfectMatching_iff]
    decide

/-- `planarBouquet` has `4` darts. -/
@[simp]
theorem card_D_planarBouquet : Fintype.card planarBouquet.D = 4 :=
  Fintype.card_fin 4

/-- `planarBouquet` has `1` vertex. -/
@[simp]
theorem vertexCount_planarBouquet : planarBouquet.vertexCount = 1 := by
  rw [planarBouquet.vertexCount_eq_orbitCount]
  exact (orbitCount_finRotate 4).trans rfl

/-- `planarBouquet` has `2` edges. -/
@[simp]
theorem edgeCount_planarBouquet : planarBouquet.edgeCount = 2 := by
  have h := planarBouquet.two_mul_edgeCount
  rw [card_D_planarBouquet] at h
  omega

/-- `planarBouquet` has `3` faces. -/
@[simp]
theorem faceCount_planarBouquet : planarBouquet.faceCount = 3 := by
  let α : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
  have hpm : IsPerfectMatching α := by
    rw [isPerfectMatching_iff]
    decide
  have hnc : α.IsNoncrossingMatching := by
    rw [Equiv.Perm.isNoncrossingMatching_iff]
    decide
  have horb : orbitCount (finRotate (2 * 2) * α) = 2 + 1 :=
    (hpm.orbitCount_finRotate_mul_eq_iff (m := 2)).mpr hnc
  rw [planarBouquet.faceCount_eq_orbitCount_mul, orbitCount_mul_comm]
  exact horb

/-- `planarBouquet` has Euler characteristic `2`. -/
@[simp]
theorem eulerChar_planarBouquet : planarBouquet.eulerChar = 2 := by
  rw [planarBouquet.eulerChar_def, vertexCount_planarBouquet, edgeCount_planarBouquet,
    faceCount_planarBouquet]
  rfl

/-- `planarBouquet` has genus `0`. -/
@[simp]
theorem genus_planarBouquet : planarBouquet.genus = 0 := by
  rw [planarBouquet.genus_def, eulerChar_planarBouquet]
  rfl

/-- `planarBouquet` is connected. -/
@[simp]
theorem isConnected_planarBouquet : planarBouquet.IsConnected := by
  rw [planarBouquet.isConnected_iff]
  refine ⟨⟨(0 : Fin 4)⟩, ?_⟩
  have hmem : finRotate 4 ∈ (planarBouquet.monodromyGroup : Subgroup (Equiv.Perm (Fin 4))) :=
    planarBouquet.rot_mem_monodromyGroup
  exact isPretransitive_of_finRotate_mem hmem

/-- `planarBouquet` is planar. -/
@[simp]
theorem isPlanar_planarBouquet : planarBouquet.IsPlanar :=
  planarBouquet.isPlanar_iff.mpr ⟨isConnected_planarBouquet, genus_planarBouquet⟩

/-- The genus-one two-loop bouquet on `Fin 4`, with cyclic rotation `finRotate 4` around its single
vertex and interleaved edge pairing `(0 2)(1 3)`. -/
@[expose] def torusBouquet : RibbonGraph.{0} where
  D := Fin 4
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := finRotate 4
  edgeRev := Equiv.swap 0 2 * Equiv.swap 1 3
  isPerfectMatching_edgeRev := by
    rw [isPerfectMatching_iff]
    decide

/-- `torusBouquet` has `4` darts. -/
@[simp]
theorem card_D_torusBouquet : Fintype.card torusBouquet.D = 4 :=
  Fintype.card_fin 4

/-- `torusBouquet` has `1` vertex. -/
@[simp]
theorem vertexCount_torusBouquet : torusBouquet.vertexCount = 1 := by
  rw [torusBouquet.vertexCount_eq_orbitCount]
  exact (orbitCount_finRotate 4).trans rfl

/-- `torusBouquet` has `2` edges. -/
@[simp]
theorem edgeCount_torusBouquet : torusBouquet.edgeCount = 2 := by
  have h := torusBouquet.two_mul_edgeCount
  rw [card_D_torusBouquet] at h
  omega

/-- `torusBouquet` has `1` face. -/
@[simp]
theorem faceCount_torusBouquet : torusBouquet.faceCount = 1 := by
  have horb :
      orbitCount (finRotate 4 * (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3)) = 1 := by
    rw [← mul_assoc]
    exact orbitCount_finRotate_mul_swap_mul_swap (by decide) (by decide) (by decide)
  rw [torusBouquet.faceCount_eq_orbitCount_mul, orbitCount_mul_comm]
  exact horb

/-- `torusBouquet` has Euler characteristic `0`. -/
@[simp]
theorem eulerChar_torusBouquet : torusBouquet.eulerChar = 0 := by
  rw [torusBouquet.eulerChar_def, vertexCount_torusBouquet, edgeCount_torusBouquet,
    faceCount_torusBouquet]
  rfl

/-- `torusBouquet` has genus `1`. -/
@[simp]
theorem genus_torusBouquet : torusBouquet.genus = 1 := by
  rw [torusBouquet.genus_def, eulerChar_torusBouquet]
  rfl

/-- `torusBouquet` is connected. -/
@[simp]
theorem isConnected_torusBouquet : torusBouquet.IsConnected := by
  rw [torusBouquet.isConnected_iff]
  refine ⟨⟨(0 : Fin 4)⟩, ?_⟩
  have hmem : finRotate 4 ∈ (torusBouquet.monodromyGroup : Subgroup (Equiv.Perm (Fin 4))) :=
    torusBouquet.rot_mem_monodromyGroup
  exact isPretransitive_of_finRotate_mem hmem

/-- `torusBouquet` is not planar. -/
theorem not_isPlanar_torusBouquet : ¬ torusBouquet.IsPlanar := by
  rw [torusBouquet.isPlanar_iff, genus_torusBouquet]
  exact fun h ↦ one_ne_zero h.2

/-- Non-vacuity and non-tautology of `RibbonGraph.IsPlanar` on connected `[Nontrivial M.D]`
ribbon graphs. -/
theorem exists_nontrivial_isPlanar_and_not_isPlanar :
    (∃ M : RibbonGraph.{0}, Nontrivial M.D ∧ M.IsPlanar) ∧
      (∃ M : RibbonGraph.{0}, Nontrivial M.D ∧ M.IsConnected ∧ ¬ M.IsPlanar) :=
  ⟨⟨planarBouquet, Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_D_planarBouquet]; decide),
      isPlanar_planarBouquet⟩,
    ⟨torusBouquet, Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_D_torusBouquet]; decide),
      isConnected_torusBouquet, not_isPlanar_torusBouquet⟩⟩

/-- The disconnected two-edge ribbon graph on `Fin 4`, consisting of two isolated one-edge
components `{0, 1}` and `{2, 3}` with trivial vertex rotation `rot = 1` and edge reversal
`(0 1)(2 3)`. -/
@[expose] def disconnectedPair : RibbonGraph.{0} where
  D := Fin 4
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := 1
  edgeRev := Equiv.swap 0 1 * Equiv.swap 2 3
  isPerfectMatching_edgeRev := by
    rw [isPerfectMatching_iff]
    decide

/-- `disconnectedPair` has `4` darts. -/
@[simp]
theorem card_D_disconnectedPair : Fintype.card disconnectedPair.D = 4 :=
  Fintype.card_fin 4

/-- `disconnectedPair` has `4` vertices. -/
@[simp]
theorem vertexCount_disconnectedPair : disconnectedPair.vertexCount = 4 := by
  have hrot : disconnectedPair.rot = 1 := rfl
  rw [disconnectedPair.vertexCount_eq_orbitCount, hrot, orbitCount_one,
    Nat.card_eq_fintype_card, card_D_disconnectedPair]

/-- `disconnectedPair` has `2` edges. -/
@[simp]
theorem edgeCount_disconnectedPair : disconnectedPair.edgeCount = 2 := by
  have h := disconnectedPair.two_mul_edgeCount
  rw [card_D_disconnectedPair] at h
  omega

/-- `disconnectedPair` has `2` faces. -/
@[simp]
theorem faceCount_disconnectedPair : disconnectedPair.faceCount = 2 := by
  have hrot : disconnectedPair.rot = 1 := rfl
  rw [disconnectedPair.faceCount_eq_orbitCount_mul, hrot, mul_one,
    ← disconnectedPair.edgeCount_eq_orbitCount, edgeCount_disconnectedPair]

/-- `disconnectedPair` has Euler characteristic `4` (the disjoint union of two spheres). -/
@[simp]
theorem eulerChar_disconnectedPair : disconnectedPair.eulerChar = 4 := by
  rw [disconnectedPair.eulerChar_def, vertexCount_disconnectedPair, edgeCount_disconnectedPair,
    faceCount_disconnectedPair]
  rfl

/-- `disconnectedPair` is not connected: its monodromy group preserves the subset `{0, 1}` of
`Fin 4`, so no element maps `0` to `2`. -/
theorem not_isConnected_disconnectedPair : ¬ disconnectedPair.IsConnected := by
  intro hconn
  obtain ⟨g, hg⟩ := (disconnectedPair.isConnected_iff.mp hconn).2.exists_smul_eq (0 : Fin 4)
    (2 : Fin 4)
  let σ : Equiv.Perm (Fin 4) := g.val
  have hmem : σ ∈
      Subgroup.closure {(1 : Equiv.Perm (Fin 4)), Equiv.swap 0 1 * Equiv.swap 2 3} := by
    have h : σ ∈ disconnectedPair.monodromyGroup := g.property
    rw [disconnectedPair.monodromyGroup_def] at h
    exact h
  have hinv : ∀ x : Fin 4, σ x < 2 ↔ x < 2 := by
    refine Subgroup.closure_induction (fun τ hτ x ↦ ?_) (fun x ↦ Iff.rfl)
      (fun τ₁ τ₂ _ _ h₁ h₂ x ↦ (h₁ (τ₂ x)).trans (h₂ x))
      (fun τ _ hτ x ↦ (hτ (τ⁻¹ x)).symm.trans (by rw [Equiv.Perm.inv_def, τ.apply_symm_apply]))
      hmem
    rcases hτ with rfl | rfl <;> revert x <;> decide
  have hlt : σ 0 < 2 := (hinv 0).mpr (by decide)
  have hg' : σ 0 = 2 := hg
  rw [hg'] at hlt
  exact lt_irrefl (2 : Fin 4) hlt

/-- Non-vacuity and non-tautology of `RibbonGraph.IsConnected` on `[Nontrivial M.D]` ribbon
graphs. -/
theorem exists_nontrivial_isConnected_and_not_isConnected :
    (∃ M : RibbonGraph.{0}, Nontrivial M.D ∧ M.IsConnected) ∧
      (∃ M : RibbonGraph.{0}, Nontrivial M.D ∧ ¬ M.IsConnected) :=
  ⟨⟨planarBouquet,
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_D_planarBouquet]; decide),
      isConnected_planarBouquet⟩,
    ⟨disconnectedPair,
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_D_disconnectedPair]; decide),
      not_isConnected_disconnectedPair⟩⟩

end PaperLib.RibbonGraph
