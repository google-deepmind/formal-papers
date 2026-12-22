module

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CleanMap.Basic
public import PaperLib.Combinatorics.RibbonGraph.CleanMap.Duality
public import PaperLib.Geometry.StrebelDessinModuli.RibbonModuli.Basic

/-!
# Unoriented Spherical Maps, Planar Maps, and Overturning Through Infinity

This module develops unoriented isomorphism on `PaperLib.RibbonGraph`, spherical graphs
(`CombinatorialMap.SphericalGraph`), and planar graphs (`CombinatorialMap.PlanarGraph`, i.e.,
spherical graphs equipped with a distinguished outer face):

1. **Unoriented isomorphism (`PaperLib.RibbonGraph.AreUnorientedIso`)**: two ribbon graphs `M` and
   `N` are unoriented-isomorphic when `Nonempty (M.Iso N) ∨ Nonempty (M.Iso (mirror N))`. This is
   an equivalence relation invariant under orientation reversal (`mirror`) and preserving vertex,
   edge, and face counts, Euler characteristic, genus, connectedness, and planarity.
2. **Spherical graphs (`CombinatorialMap.SphericalGraph`)**: connected genus-zero ribbon graphs
   together with unoriented isomorphism `SphericalGraph.Iso`, orientation reversal `mirror`,
   Poincaré surface duality `dual`, Euler's formula `V + F = E + 2`, and asymmetric face orbits
   `SphericalGraph.FaceOrbit`.
3. **Planar graphs (`CombinatorialMap.PlanarGraph`) and overturning through infinity**: spherical
   graphs equipped with a distinguished `outerFace : toSpherical.map.Face`, unoriented
   outer-face-preserving isomorphism `PlanarGraph.Iso`, interior face count `interiorFaceCount`
   satisfying `V + F_int = E + 1`, boundary-edge overturning through infinity
   `PlanarGraph.overturnDart`, and transitivity of overturning across all faces of a spherical
   graph via Poincaré dual connectedness (`PlanarGraph.overturnReachable_iff_toSpherical_eq`).

## Main declarations

* `PaperLib.RibbonGraph.AreUnorientedIso`: unoriented isomorphism of uncolored finite ribbon graphs.
* `CombinatorialMap.SphericalGraph`, `CombinatorialMap.SphericalGraph.Iso`,
  `CombinatorialMap.SphericalGraph.dual`, `CombinatorialMap.SphericalGraph.mirror`,
  `CombinatorialMap.SphericalGraph.euler_formula`, `CombinatorialMap.SphericalGraph.FaceOrbit`:
  spherical graphs, invariants, and asymmetric face orbits.
* `CombinatorialMap.PlanarGraph`, `CombinatorialMap.PlanarGraph.Iso`,
  `CombinatorialMap.PlanarGraph.interiorFaceCount`, `CombinatorialMap.PlanarGraph.euler_formula`:
  planar graphs with distinguished outer face.
* `CombinatorialMap.PlanarGraph.overturnDart`, `CombinatorialMap.PlanarGraph.BoundaryOverturnStep`,
  `CombinatorialMap.PlanarGraph.OverturnReachable`,
  `CombinatorialMap.PlanarGraph.overturnReachable_iff_toSpherical_eq`:
  overturning boundary edges through infinity and transitivity on all faces.

## References

* Oleksandr Pryshliak, *Planar graphs as distinguished graph of Morse flows on the 2-disk*,
  arXiv:2305.00519 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Equiv Equiv.Perm

universe u

/-! ### 1. Unoriented Isomorphism on `PaperLib.RibbonGraph` -/

namespace PaperLib.RibbonGraph
open PaperLib
open PaperLib

/-- Two ribbon graphs `M` and `N` are unoriented-isomorphic when `M` is isomorphic to `N` or to
`PaperLib.RibbonGraph.mirror N`. -/
def AreUnorientedIso (M N : PaperLib.RibbonGraph.{u}) : Prop :=
  Nonempty (M.Iso N) ∨ Nonempty (M.Iso (PaperLib.RibbonGraph.mirror N))

@[simp, grind =]
theorem areUnorientedIso_iff (M N : PaperLib.RibbonGraph.{u}) :
    M.AreUnorientedIso N ↔
      Nonempty (M.Iso N) ∨ Nonempty (M.Iso (PaperLib.RibbonGraph.mirror N)) :=
  Iff.rfl

/-- Convert an isomorphism `M.Iso (PaperLib.RibbonGraph.mirror N)` into
`(PaperLib.RibbonGraph.mirror M).Iso N`. -/
def Iso.ofMirrorTarget {M N : PaperLib.RibbonGraph.{u}} (f : M.Iso (PaperLib.RibbonGraph.mirror N))
  :
    (PaperLib.RibbonGraph.mirror M).Iso N where
  dart := f.dart
  map_rot d := by
    let d₀ : M.D := d
    change f.dart (M.rot⁻¹ d₀) = N.rot (f.dart d₀)
    have h := f.map_rot (M.rot⁻¹ d₀)
    change f.dart (M.rot (M.rot⁻¹ d₀)) = N.rot⁻¹ (f.dart (M.rot⁻¹ d₀)) at h
    simp only [Perm.inv_def, Equiv.apply_symm_apply] at h ⊢
    exact N.rot.symm_apply_eq.mp h.symm
  map_edgeRev d := f.map_edgeRev d

@[simp]
theorem Iso.ofMirrorTarget_dart_apply {M N : PaperLib.RibbonGraph.{u}}
    (f : M.Iso (PaperLib.RibbonGraph.mirror N)) (d : M.D) :
    f.ofMirrorTarget.dart d = f.dart d :=
  rfl

@[refl]
theorem AreUnorientedIso.refl (M : PaperLib.RibbonGraph.{u}) : M.AreUnorientedIso M :=
  Or.inl ⟨Iso.refl M⟩

@[symm]
theorem AreUnorientedIso.symm {M N : PaperLib.RibbonGraph.{u}} (h : M.AreUnorientedIso N) :
    N.AreUnorientedIso M := by
  rcases h with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
  · exact Or.inl ⟨f.symm⟩
  · exact Or.inr ⟨f.ofMirrorTarget.symm⟩

@[trans]
theorem AreUnorientedIso.trans {M N P : PaperLib.RibbonGraph.{u}} (h₁ : M.AreUnorientedIso N)
    (h₂ : N.AreUnorientedIso P) : M.AreUnorientedIso P := by
  rcases h₁ with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ <;> rcases h₂ with ⟨⟨g⟩⟩ | ⟨⟨g⟩⟩
  · exact Or.inl ⟨f.trans g⟩
  · exact Or.inr ⟨f.trans g⟩
  · exact Or.inr ⟨f.trans (PaperLib.RibbonGraph.Iso.mirror g)⟩
  · exact Or.inl ⟨f.trans g.ofMirrorTarget⟩

theorem areUnorientedIso_mirror_left (M N : PaperLib.RibbonGraph.{u}) :
    (PaperLib.RibbonGraph.mirror M).AreUnorientedIso N ↔ M.AreUnorientedIso N := by
  have hm : (PaperLib.RibbonGraph.mirror M).AreUnorientedIso M :=
    Or.inr ⟨Iso.refl (PaperLib.RibbonGraph.mirror M)⟩
  exact ⟨fun h ↦ hm.symm.trans h, fun h ↦ hm.trans h⟩

theorem areUnorientedIso_mirror_right (M N : PaperLib.RibbonGraph.{u}) :
    M.AreUnorientedIso (PaperLib.RibbonGraph.mirror N) ↔ M.AreUnorientedIso N := by
  have hm : (PaperLib.RibbonGraph.mirror N).AreUnorientedIso N :=
    Or.inr ⟨Iso.refl (PaperLib.RibbonGraph.mirror N)⟩
  exact ⟨fun h ↦ h.trans hm, fun h ↦ h.trans hm.symm⟩

theorem AreUnorientedIso.vertexCount_eq {M N : PaperLib.RibbonGraph.{u}} (h : M.AreUnorientedIso N)
  :
    M.vertexCount = N.vertexCount := by
  rcases h with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
  · exact f.vertexCount_eq
  · exact f.vertexCount_eq.trans (PaperLib.RibbonGraph.vertexCount_mirror N)

theorem AreUnorientedIso.edgeCount_eq {M N : PaperLib.RibbonGraph.{u}} (h : M.AreUnorientedIso N) :
    M.edgeCount = N.edgeCount := by
  rcases h with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
  · exact f.edgeCount_eq
  · exact f.edgeCount_eq.trans (PaperLib.RibbonGraph.edgeCount_mirror N)

theorem AreUnorientedIso.faceCount_eq {M N : PaperLib.RibbonGraph.{u}} (h : M.AreUnorientedIso N) :
    M.faceCount = N.faceCount := by
  rcases h with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
  · exact f.faceCount_eq
  · exact f.faceCount_eq.trans (PaperLib.RibbonGraph.faceCount_mirror N)

theorem AreUnorientedIso.eulerChar_eq {M N : PaperLib.RibbonGraph.{u}} (h : M.AreUnorientedIso N) :
    M.eulerChar = N.eulerChar := by
  rcases h with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
  · exact f.eulerChar_eq
  · exact f.eulerChar_eq.trans (PaperLib.RibbonGraph.eulerChar_mirror N)

theorem AreUnorientedIso.genus_eq {M N : PaperLib.RibbonGraph.{u}} (h : M.AreUnorientedIso N) :
    M.genus = N.genus := by
  rcases h with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
  · exact f.genus_eq
  · exact f.genus_eq.trans (PaperLib.RibbonGraph.genus_mirror N)

theorem AreUnorientedIso.isConnected_iff {M N : PaperLib.RibbonGraph.{u}} (h : M.AreUnorientedIso
  N) :
    M.IsConnected ↔ N.IsConnected := by
  rcases h with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
  · exact f.isConnected_iff
  · exact f.isConnected_iff.trans (PaperLib.RibbonGraph.isConnected_mirror_iff N)

theorem AreUnorientedIso.isPlanar_iff {M N : PaperLib.RibbonGraph.{u}} (h : M.AreUnorientedIso N) :
    M.IsPlanar ↔ N.IsPlanar := by
  rw [M.isPlanar_iff, N.isPlanar_iff, h.isConnected_iff, h.genus_eq]

end PaperLib.RibbonGraph

namespace CombinatorialMap

open TauCeti

/-! ### 2. Spherical Graphs -/

/-- A spherical graph (connected genus-zero combinatorial map) on an uncolored finite ribbon
graph. -/
@[ext]
structure SphericalGraph : Type (u + 1) where
  /-- The underlying uncolored finite ribbon graph. -/
  map : PaperLib.RibbonGraph.{u}
  /-- Connectedness and combinatorial genus zero (`χ = 2`). -/
  isPlanar : map.IsPlanar

namespace SphericalGraph

variable (S : SphericalGraph.{u})

@[simp]
theorem isConnected : S.map.IsConnected :=
  (S.map.isPlanar_iff.mp S.isPlanar).1

@[simp]
theorem genus_eq_zero : S.map.genus = 0 :=
  (S.map.isPlanar_iff.mp S.isPlanar).2

@[simp]
theorem eulerChar_eq_two : S.map.eulerChar = 2 := by
  have h := S.isConnected.two_sub_two_mul_genus
  rw [S.genus_eq_zero] at h
  omega

/-- Euler's spherical formula `V + F = E + 2`. -/
theorem euler_formula : S.map.vertexCount + S.map.faceCount = S.map.edgeCount + 2 := by
  have h := S.eulerChar_eq_two
  rw [S.map.eulerChar_def] at h
  omega

theorem one_le_edgeCount : 1 ≤ S.map.edgeCount := by
  obtain ⟨d⟩ := (S.map.isConnected_iff.mp S.isConnected).1
  have h1 : 1 ≤ Fintype.card S.map.D := Fintype.card_pos_iff.mpr ⟨d⟩
  have h2 := S.map.two_mul_edgeCount
  omega

/-- Orientation reversal (mirror image) of a spherical graph. -/
def mirror : SphericalGraph.{u} where
  map := PaperLib.RibbonGraph.mirror S.map
  isPlanar := ((PaperLib.RibbonGraph.mirror S.map).isPlanar_iff).mpr
    ⟨(PaperLib.RibbonGraph.isConnected_mirror_iff S.map).mpr S.isConnected,
      (PaperLib.RibbonGraph.genus_mirror S.map).trans S.genus_eq_zero⟩

@[simp]
theorem mirror_map : S.mirror.map = PaperLib.RibbonGraph.mirror S.map :=
  rfl

/-- Poincaré surface dual of a spherical graph. -/
def dual : SphericalGraph.{u} where
  map := S.map.dual
  isPlanar := (S.map.dual.isPlanar_iff).mpr
    ⟨S.map.isConnected_dual_iff.mpr S.isConnected, S.map.genus_dual.trans S.genus_eq_zero⟩

@[simp]
theorem dual_map : S.dual.map = S.map.dual :=
  rfl

/-- Unoriented isomorphism of spherical graphs (`S₁.map.AreUnorientedIso S₂.map`). -/
def Iso (S₁ S₂ : SphericalGraph.{u}) : Prop :=
  S₁.map.AreUnorientedIso S₂.map

@[simp, grind =]
theorem iso_iff (S₁ S₂ : SphericalGraph.{u}) :
    S₁.Iso S₂ ↔ S₁.map.AreUnorientedIso S₂.map :=
  Iff.rfl

@[refl]
theorem Iso.refl (S : SphericalGraph.{u}) : S.Iso S :=
  PaperLib.RibbonGraph.AreUnorientedIso.refl S.map

@[symm]
theorem Iso.symm {S₁ S₂ : SphericalGraph.{u}} (h : S₁.Iso S₂) : S₂.Iso S₁ :=
  PaperLib.RibbonGraph.AreUnorientedIso.symm h

@[trans]
theorem Iso.trans {S₁ S₂ S₃ : SphericalGraph.{u}} (h₁ : S₁.Iso S₂) (h₂ : S₂.Iso S₃) :
    S₁.Iso S₃ :=
  PaperLib.RibbonGraph.AreUnorientedIso.trans h₁ h₂

theorem Iso.vertexCount_eq {S₁ S₂ : SphericalGraph.{u}} (h : S₁.Iso S₂) :
    S₁.map.vertexCount = S₂.map.vertexCount :=
  PaperLib.RibbonGraph.AreUnorientedIso.vertexCount_eq h

theorem Iso.edgeCount_eq {S₁ S₂ : SphericalGraph.{u}} (h : S₁.Iso S₂) :
    S₁.map.edgeCount = S₂.map.edgeCount :=
  PaperLib.RibbonGraph.AreUnorientedIso.edgeCount_eq h

theorem Iso.faceCount_eq {S₁ S₂ : SphericalGraph.{u}} (h : S₁.Iso S₂) :
    S₁.map.faceCount = S₂.map.faceCount :=
  PaperLib.RibbonGraph.AreUnorientedIso.faceCount_eq h

end SphericalGraph

/-! ### 3. Planar Graphs and Overturning Through Infinity -/

/-- A planar graph (plane map), consisting of a spherical graph `toSpherical` together with a
distinguished outer (external) face `outerFace`. -/
@[ext]
structure PlanarGraph : Type (u + 1) where
  /-- The underlying spherical graph. -/
  toSpherical : SphericalGraph.{u}
  /-- The distinguished outer face projected to the plane. -/
  outerFace : toSpherical.map.Face

namespace PlanarGraph

variable (P : PlanarGraph.{u})

@[simp]
theorem map_isPlanar : P.toSpherical.map.IsPlanar :=
  P.toSpherical.isPlanar

/-- The number of interior (bounded) faces of a planar graph (`F - 1`). -/
def interiorFaceCount : ℕ :=
  P.toSpherical.map.faceCount - 1

theorem interiorFaceCount_def : P.interiorFaceCount = P.toSpherical.map.faceCount - 1 :=
  rfl

@[simp]
theorem interiorFaceCount_add_one : P.interiorFaceCount + 1 = P.toSpherical.map.faceCount := by
  have hpos : 0 < P.toSpherical.map.faceCount := by
    rw [P.toSpherical.map.faceCount_def]
    exact Fintype.card_pos_iff.mpr ⟨P.outerFace⟩
  rw [interiorFaceCount_def]
  omega

/-- Euler's planar formula `V + F_int = E + 1`. -/
theorem euler_formula :
    P.toSpherical.map.vertexCount + P.interiorFaceCount = P.toSpherical.map.edgeCount + 1 := by
  have h := P.toSpherical.euler_formula
  have hi := P.interiorFaceCount_add_one
  omega

private theorem mirrorFaceEquiv_faceEquiv_mirror {M N : PaperLib.RibbonGraph.{u}} (f : M.Iso N)
    (q : (PaperLib.RibbonGraph.mirror M).Face) :
    PaperLib.RibbonGraph.mirrorFaceEquiv N ((PaperLib.RibbonGraph.Iso.mirror f).faceEquiv q) =
      f.faceEquiv (PaperLib.RibbonGraph.mirrorFaceEquiv M q) := by
  obtain ⟨d, rfl⟩ := (PaperLib.RibbonGraph.mirror M).faceOf_surjective q
  let d' : M.D := d
  have h1 : PaperLib.RibbonGraph.mirrorFaceEquiv M ((PaperLib.RibbonGraph.mirror M).faceOf d) =
      M.faceOf (M.rot⁻¹ d') :=
    PaperLib.RibbonGraph.mirrorFaceEquiv_faceOf_rot_inv M d'
  have h2 : (PaperLib.RibbonGraph.Iso.mirror f).faceEquiv
      ((PaperLib.RibbonGraph.mirror M).faceOf d) =
      (PaperLib.RibbonGraph.mirror N).faceOf (f.dart d') := by
    rw [(PaperLib.RibbonGraph.Iso.mirror f).faceEquiv_faceOf,
      PaperLib.RibbonGraph.Iso.mirror_dart_apply f d']
  have h3 : PaperLib.RibbonGraph.mirrorFaceEquiv N
      ((PaperLib.RibbonGraph.mirror N).faceOf (f.dart d')) = N.faceOf (N.rot⁻¹ (f.dart d')) :=
    PaperLib.RibbonGraph.mirrorFaceEquiv_faceOf_rot_inv N (f.dart d')
  rw [h1, h2, h3, f.faceEquiv_faceOf]
  congr 1
  have h := f.map_rot (M.rot⁻¹ d')
  simp only [Perm.inv_def, Equiv.apply_symm_apply] at h
  exact (N.rot.symm_apply_eq).mpr h

/-- Unoriented isomorphism of planar graphs: an unoriented isomorphism between the underlying
spherical graphs carrying `P₁.outerFace` to `P₂.outerFace`. -/
def Iso (P₁ P₂ : PlanarGraph.{u}) : Prop :=
  (∃ f : P₁.toSpherical.map.Iso P₂.toSpherical.map,
    f.faceEquiv P₁.outerFace = P₂.outerFace) ∨
  (∃ f : P₁.toSpherical.map.Iso (PaperLib.RibbonGraph.mirror P₂.toSpherical.map),
    PaperLib.RibbonGraph.mirrorFaceEquiv P₂.toSpherical.map (f.faceEquiv P₁.outerFace) =
      P₂.outerFace)

@[simp, grind =]
theorem iso_iff (P₁ P₂ : PlanarGraph.{u}) :
    P₁.Iso P₂ ↔
      (∃ f : P₁.toSpherical.map.Iso P₂.toSpherical.map,
        f.faceEquiv P₁.outerFace = P₂.outerFace) ∨
      (∃ f : P₁.toSpherical.map.Iso (PaperLib.RibbonGraph.mirror P₂.toSpherical.map),
        PaperLib.RibbonGraph.mirrorFaceEquiv P₂.toSpherical.map (f.faceEquiv P₁.outerFace) =
          P₂.outerFace) :=
  Iff.rfl

@[refl]
theorem Iso.refl (P : PlanarGraph.{u}) : P.Iso P :=
  Or.inl ⟨PaperLib.RibbonGraph.Iso.refl P.toSpherical.map, by simp⟩

@[symm]
theorem Iso.symm {P₁ P₂ : PlanarGraph.{u}} (h : P₁.Iso P₂) : P₂.Iso P₁ := by
  rcases h with ⟨f, hf⟩ | ⟨f, hf⟩
  · refine Or.inl ⟨f.symm, ?_⟩
    obtain ⟨d, hd⟩ := P₁.toSpherical.map.faceOf_surjective P₁.outerFace
    rw [← hf, ← hd, f.faceEquiv_faceOf, f.symm.faceEquiv_faceOf, f.symm_dart_apply,
      f.dart.symm_apply_apply]
  · refine Or.inr ⟨f.ofMirrorTarget.symm, ?_⟩
    obtain ⟨d, hd⟩ := P₁.toSpherical.map.faceOf_surjective P₁.outerFace
    let y : (PaperLib.RibbonGraph.mirror P₁.toSpherical.map).D := P₁.toSpherical.map.rot d
    let fd : P₂.toSpherical.map.D := f.dart d
    let gy : P₂.toSpherical.map.D := f.ofMirrorTarget.dart y
    have hgy : P₂.toSpherical.map.rot gy = fd := by
      have hm := (f.ofMirrorTarget.map_rot y).symm
      change P₂.toSpherical.map.rot (f.ofMirrorTarget.dart y) =
        f.ofMirrorTarget.dart (P₁.toSpherical.map.rot⁻¹ (P₁.toSpherical.map.rot d)) at hm
      simpa [Perm.inv_def, gy, fd] using hm
    have hp2 : P₂.outerFace = P₂.toSpherical.map.faceOf gy := by
      rw [← hf, ← hd, f.faceEquiv_faceOf]
      have hmir : PaperLib.RibbonGraph.mirrorFaceEquiv P₂.toSpherical.map
          ((PaperLib.RibbonGraph.mirror P₂.toSpherical.map).faceOf (f.dart d)) =
          P₂.toSpherical.map.faceOf (P₂.toSpherical.map.rot⁻¹ fd) :=
        PaperLib.RibbonGraph.mirrorFaceEquiv_faceOf_rot_inv P₂.toSpherical.map fd
      rw [hmir, ← hgy]
      simp [Perm.inv_def]
    rw [hp2, f.ofMirrorTarget.symm.faceEquiv_faceOf, f.ofMirrorTarget.symm_dart_apply,
      f.ofMirrorTarget.dart.symm_apply_apply]
    have hmir1 : PaperLib.RibbonGraph.mirrorFaceEquiv P₁.toSpherical.map
        ((PaperLib.RibbonGraph.mirror P₁.toSpherical.map).faceOf y) =
        P₁.toSpherical.map.faceOf (P₁.toSpherical.map.rot⁻¹ (P₁.toSpherical.map.rot d)) :=
      PaperLib.RibbonGraph.mirrorFaceEquiv_faceOf_rot_inv P₁.toSpherical.map
        (P₁.toSpherical.map.rot d)
    rw [hmir1, ← hd]
    simp [Perm.inv_def]

@[trans]
theorem Iso.trans {P₁ P₂ P₃ : PlanarGraph.{u}} (h₁ : P₁.Iso P₂) (h₂ : P₂.Iso P₃) :
    P₁.Iso P₃ := by
  rcases h₁ with ⟨f, hf⟩ | ⟨f, hf⟩ <;> rcases h₂ with ⟨g, hg⟩ | ⟨g, hg⟩
  · refine Or.inl ⟨f.trans g, ?_⟩
    rw [PaperLib.RibbonGraph.Iso.faceEquiv_trans, Equiv.trans_apply, hf, hg]
  · refine Or.inr ⟨f.trans g, ?_⟩
    rw [PaperLib.RibbonGraph.Iso.faceEquiv_trans, Equiv.trans_apply, hf, hg]
  · refine Or.inr ⟨f.trans (PaperLib.RibbonGraph.Iso.mirror g), ?_⟩
    rw [PaperLib.RibbonGraph.Iso.faceEquiv_trans, Equiv.trans_apply,
      mirrorFaceEquiv_faceEquiv_mirror g, hf, hg]
  · refine Or.inl ⟨f.trans g.ofMirrorTarget, ?_⟩
    rw [PaperLib.RibbonGraph.Iso.faceEquiv_trans, Equiv.trans_apply]
    obtain ⟨d₂, hd₂⟩ :=
      (PaperLib.RibbonGraph.mirror P₂.toSpherical.map).faceOf_surjective
        (f.faceEquiv P₁.outerFace)
    let d₂' : P₂.toSpherical.map.D := d₂
    rw [← hf] at hg
    rw [← hd₂] at hg ⊢
    have hmir2 : PaperLib.RibbonGraph.mirrorFaceEquiv P₂.toSpherical.map
        ((PaperLib.RibbonGraph.mirror P₂.toSpherical.map).faceOf d₂) =
        P₂.toSpherical.map.faceOf (P₂.toSpherical.map.rot⁻¹ d₂') :=
      PaperLib.RibbonGraph.mirrorFaceEquiv_faceOf_rot_inv P₂.toSpherical.map d₂'
    rw [hmir2, g.faceEquiv_faceOf] at hg
    let gd : P₃.toSpherical.map.D := g.dart (P₂.toSpherical.map.rot⁻¹ d₂')
    have hmir3 : PaperLib.RibbonGraph.mirrorFaceEquiv P₃.toSpherical.map
        ((PaperLib.RibbonGraph.mirror P₃.toSpherical.map).faceOf gd) =
        P₃.toSpherical.map.faceOf (P₃.toSpherical.map.rot⁻¹ gd) :=
      PaperLib.RibbonGraph.mirrorFaceEquiv_faceOf_rot_inv P₃.toSpherical.map gd
    rw [hmir3] at hg
    have hgm : g.ofMirrorTarget.faceEquiv
        ((PaperLib.RibbonGraph.mirror P₂.toSpherical.map).faceOf d₂) =
        P₃.toSpherical.map.faceOf (g.dart d₂) :=
      g.ofMirrorTarget.faceEquiv_faceOf d₂
    rw [hgm, ← hg]
    congr 1
    have hm := g.map_rot (P₂.toSpherical.map.rot⁻¹ d₂')
    change g.dart (P₂.toSpherical.map.rot (P₂.toSpherical.map.rot⁻¹ d₂')) =
      P₃.toSpherical.map.rot⁻¹ gd at hm
    rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply] at hm
    exact hm

theorem Iso.toSphericalIso {P₁ P₂ : PlanarGraph.{u}} (h : P₁.Iso P₂) :
    P₁.toSpherical.Iso P₂.toSpherical := by
  rcases h with ⟨f, _⟩ | ⟨f, _⟩
  · exact Or.inl ⟨f⟩
  · exact Or.inr ⟨f⟩

private theorem faceDegree_mirrorFaceEquiv (M : PaperLib.RibbonGraph.{u})
    (q : (PaperLib.RibbonGraph.mirror M).Face) :
    M.faceDegree (PaperLib.RibbonGraph.mirrorFaceEquiv M q) =
      (PaperLib.RibbonGraph.mirror M).faceDegree q := by
  apply Nat.cast_inj (R := ℝ).mp
  rw [← M.facePerimeterLinearMap_const_one,
    ← (PaperLib.RibbonGraph.mirror M).facePerimeterLinearMap_const_one]
  exact (PaperLib.RibbonGraph.facePerimeterLinearMap_mirror M (fun _ ↦ (1 : ℝ)) q).symm

theorem Iso.outerFaceDegree_eq {P₁ P₂ : PlanarGraph.{u}} (h : P₁.Iso P₂) :
    P₁.toSpherical.map.faceDegree P₁.outerFace = P₂.toSpherical.map.faceDegree P₂.outerFace := by
  rcases h with ⟨f, hf⟩ | ⟨f, hf⟩
  · rw [← hf]
    exact (f.faceDegree_eq P₁.outerFace).symm
  · rw [← hf, faceDegree_mirrorFaceEquiv]
    exact (f.faceDegree_eq P₁.outerFace).symm

/-- Overturning the edge of dart `d` through infinity replaces `P.outerFace` with the face on
the opposite side of `d` (`P.toSpherical.map.faceOf (P.toSpherical.map.edgeRev d)`). -/
def overturnDart (d : P.toSpherical.map.D) : PlanarGraph.{u} where
  toSpherical := P.toSpherical
  outerFace := P.toSpherical.map.faceOf (P.toSpherical.map.edgeRev d)

@[simp]
theorem overturnDart_toSpherical (d : P.toSpherical.map.D) :
    (P.overturnDart d).toSpherical = P.toSpherical :=
  rfl

@[simp]
theorem overturnDart_outerFace (d : P.toSpherical.map.D) :
    (P.overturnDart d).outerFace = P.toSpherical.map.faceOf (P.toSpherical.map.edgeRev d) :=
  rfl

theorem overturnDart_def (d : P.toSpherical.map.D) :
    P.overturnDart d =
      { toSpherical := P.toSpherical,
        outerFace := P.toSpherical.map.faceOf (P.toSpherical.map.edgeRev d) } :=
  rfl

/-- Single-step boundary overturning: `Q` is obtained from `P` by overturning a boundary dart `d`
of `P.outerFace` through infinity. -/
def BoundaryOverturnStep (P Q : PlanarGraph.{u}) : Prop :=
  ∃ d : P.toSpherical.map.D,
    P.toSpherical.map.faceOf d = P.outerFace ∧ Q = P.overturnDart d

/-- Reflexive-transitive closure of boundary edge overturning through infinity. -/
abbrev OverturnReachable (P Q : PlanarGraph.{u}) : Prop :=
  Relation.ReflTransGen BoundaryOverturnStep P Q

private theorem boundaryOverturnStep_symm {P Q : PlanarGraph.{u}}
    (h : BoundaryOverturnStep P Q) : BoundaryOverturnStep Q P := by
  rcases h with ⟨d, hd, rfl⟩
  refine ⟨P.toSpherical.map.edgeRev d, rfl, ?_⟩
  ext
  · rfl
  · simp [overturnDart, ← hd]

private theorem overturnReachable_symm {P Q : PlanarGraph.{u}}
    (h : P.OverturnReachable Q) : Q.OverturnReachable P := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail R T _ hRT ih =>
    exact (Relation.ReflTransGen.single (boundaryOverturnStep_symm hRT)).trans ih

private lemma dual_monodromy_mem {M : PaperLib.RibbonGraph.{u}} (w : Perm M.dual.D)
    (hw : w ∈ M.dual.monodromyGroup) :
    (w : Perm M.D) ∈ Subgroup.closure ({M.facePerm, M.edgeRev} : Set (Perm M.D)) := by
  rw [M.dual.monodromyGroup_def] at hw
  exact hw

/-- **Transitivity of overturning through infinity.** Two planar graphs are connected by a finite
sequence of boundary-edge overturns through infinity if and only if they have the same underlying
spherical graph. -/
theorem overturnReachable_iff_toSpherical_eq (P Q : PlanarGraph.{u}) :
    P.OverturnReachable Q ↔ P.toSpherical = Q.toSpherical := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | @tail R T _ hRT ih =>
      rcases hRT with ⟨d, _, rfl⟩
      exact ih
  · intro hsp
    rcases P with ⟨S, f⟩
    rcases Q with ⟨S', g⟩
    dsimp only at hsp
    subst hsp
    let M := S.map
    obtain ⟨d₁, rfl⟩ := M.faceOf_surjective f
    obtain ⟨d₂, rfl⟩ := M.faceOf_surjective g
    have hdual : M.dual.IsConnected := M.isConnected_dual_iff.mpr S.isConnected
    obtain ⟨w', hw_mem, hw⟩ :
        ∃ w' ∈ Subgroup.closure ({M.facePerm, M.edgeRev} : Set (Perm M.D)), w' d₁ = d₂ := by
      obtain ⟨w, hw⟩ := (M.dual.isConnected_iff.mp hdual).2.exists_smul_eq d₁ d₂
      exact ⟨w.val, dual_monodromy_mem w.val w.property, hw⟩
    rw [← hw]
    clear hw
    induction hw_mem using Subgroup.closure_induction generalizing d₁ with
    | mem x hx =>
      rcases hx with rfl | rfl
      · rw [M.faceOf_facePerm]
      · exact Relation.ReflTransGen.single ⟨d₁, rfl, rfl⟩
    | one => exact Relation.ReflTransGen.refl
    | mul x y _ _ hx hy =>
      rw [Perm.mul_apply]
      exact (hy d₁).trans (hx (y d₁))
    | inv x _ hx =>
      have h1 := hx (x⁻¹ d₁)
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply] at h1
      exact overturnReachable_symm h1

end PlanarGraph

namespace SphericalGraph

/-- Two faces of a spherical graph `S` lie in the same asymmetric face orbit when the resulting
planar graphs are isomorphic. -/
def SameFaceOrbit (S : SphericalGraph.{u}) (f₁ f₂ : S.map.Face) : Prop :=
  PlanarGraph.Iso ⟨S, f₁⟩ ⟨S, f₂⟩

@[simp, grind =]
theorem sameFaceOrbit_iff (S : SphericalGraph.{u}) (f₁ f₂ : S.map.Face) :
    S.SameFaceOrbit f₁ f₂ ↔ PlanarGraph.Iso ⟨S, f₁⟩ ⟨S, f₂⟩ :=
  Iff.rfl

/-- Setoid partitioning `S.map.Face` into asymmetric face orbits under unoriented automorphisms of
`S`. -/
def faceOrbitSetoid (S : SphericalGraph.{u}) : Setoid S.map.Face where
  r := S.SameFaceOrbit
  iseqv := ⟨fun _ ↦ PlanarGraph.Iso.refl _,
    fun h ↦ PlanarGraph.Iso.symm h,
    fun h₁ h₂ ↦ PlanarGraph.Iso.trans h₁ h₂⟩

/-- The quotient of faces of `S` modulo unoriented automorphisms of `S`. -/
def FaceOrbit (S : SphericalGraph.{u}) : Type u :=
  Quotient (S.faceOrbitSetoid)

instance instDecidableEqFaceOrbit (S : SphericalGraph.{u}) [DecidableRel S.SameFaceOrbit] :
    DecidableEq S.FaceOrbit :=
  @Quotient.decidableEq _ _ (inferInstanceAs (DecidableRel S.SameFaceOrbit))

instance instFintypeFaceOrbit (S : SphericalGraph.{u}) [DecidableRel S.SameFaceOrbit] :
    Fintype S.FaceOrbit :=
  @Quotient.fintype _ _ _ (inferInstanceAs (DecidableRel S.SameFaceOrbit))

end SphericalGraph

end CombinatorialMap
