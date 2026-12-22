/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphMinor.PlanarAccessFace

import Mathlib.Tactic.FinCases
import TauCeti.GroupTheory.Perm.OrbitCount.Basic

/-!
# Dual Spherical Rotation Maps

This module constructs the canonical dual rotation map on `SimpleGraph.dualGraph M` for any
rotation map `M` with no dual loops and no parallel dual edges, proves sphericity equivalence, and
specializes to finite 3-connected spherical maps:

1. **Dual dart bijection (`RotationMap.dualDartEquiv`)**: identifies `G.Dart` with
   `(dualGraph M).Dart` whenever `M` has no dual loops (`faceOf d ≠ faceOf d.symm`) and no
   parallel dual edges.
2. **Dual rotation map (`RotationMap.dualRotationMap`)**: defines the dual vertex rotation via
   conjugation of `M.facePerm` along `dualDartEquiv`, identifies its `facePerm` with the
   conjugate of `M.rot`, and proves `(M.dualRotationMap _ _).IsSpherical ↔ M.IsSpherical`.
3. **3-connected specialization (`IsSpherical.threeConnectedDualRotationMap`)**: proves that any
   finite 3-connected spherical rotation map has no dual loops or parallel dual edges and therefore
   admits a canonical spherical dual rotation map.

## Main declarations

* `SimpleGraph.RotationMap.dualDartEquiv`, `SimpleGraph.RotationMap.dualDartEquiv_fst`,
  `SimpleGraph.RotationMap.dualDartEquiv_snd`, `SimpleGraph.RotationMap.dualDartEquiv_symm_dart`,
  `SimpleGraph.RotationMap.dualDartEquiv_symm_faceOf`,
  `SimpleGraph.RotationMap.dualDartEquiv_symm_faceOf_symm`,
  `SimpleGraph.RotationMap.dualDartEquiv_symm_symm_dart`,
  `SimpleGraph.RotationMap.dualDartEquiv_permCongr_paDartSymm`.
* `SimpleGraph.RotationMap.dualRotationMap`, `SimpleGraph.RotationMap.dualRotationMap_rot_def`,
  `SimpleGraph.RotationMap.dualRotationMap_facePerm_eq`,
  `SimpleGraph.RotationMap.isSpherical_dualRotationMap_iff`.
* `SimpleGraph.RotationMap.IsSpherical.faceOf_ne_faceOf_symm`,
  `SimpleGraph.RotationMap.IsSpherical.edge_eq_of_faceOf_eq`,
  `SimpleGraph.RotationMap.IsSpherical.threeConnectedDualRotationMap`,
  `SimpleGraph.RotationMap.IsSpherical.threeConnectedDualRotationMap_isSpherical`.

## References

* Meike Weiß, Alice C. Niemeyer, *Strong Embeddings of 3-Connected Cubic Planar Graphs on
  Surfaces of non-negative Euler Characteristic*, arXiv:2407.17972 (2024) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

universe u

namespace SimpleGraph

open Equiv Equiv.Perm TauCeti

private lemma closure_permCongr_mem {D₁ D₂ : Type*} (e : D₁ ≃ D₂)
    (ρ₁ α₁ : Equiv.Perm D₁) (ρ₂ α₂ : Equiv.Perm D₂)
    (hρ : ρ₂ = e.permCongr ρ₁) (hα : α₂ = e.permCongr α₁) {g : Equiv.Perm D₁}
    (hg : g ∈ Subgroup.closure ({ρ₁, α₁} : Set (Equiv.Perm D₁))) :
    e.permCongr g ∈ Subgroup.closure ({ρ₂, α₂} : Set (Equiv.Perm D₂)) := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl <;> [rw [← hρ]; rw [← hα]] <;>
      exact Subgroup.subset_closure (by simp)
  | one => rw [show e.permCongr 1 = 1 from map_one e.permCongrHom]; exact one_mem _
  | mul x y _ _ ihx ihy =>
    rw [show e.permCongr (x * y) = e.permCongr x * e.permCongr y from
      map_mul e.permCongrHom x y]
    exact mul_mem ihx ihy
  | inv x _ ihx =>
    rw [show e.permCongr x⁻¹ = (e.permCongr x)⁻¹ from map_inv e.permCongrHom x]
    exact inv_mem ihx

/-- Sphericity predicate invariance under dart-permutation conjugation. -/
private lemma isSpherical_permCongr_aux {D₁ D₂ : Type*} (e : D₁ ≃ D₂)
    (ρ₁ α₁ : Equiv.Perm D₁) (ρ₂ α₂ : Equiv.Perm D₂)
    (hρ : ρ₂ = e.permCongr ρ₁) (hα : α₂ = e.permCongr α₁) :
    (orbitCount ρ₁ + orbitCount α₁ + orbitCount (ρ₁ * α₁) = Nat.card D₁ + 2 * Nat.card
      (MulAction.orbitRel.Quotient (Subgroup.closure ({ρ₁, α₁} : Set (Equiv.Perm D₁))) D₁)) ↔
    (orbitCount ρ₂ + orbitCount α₂ + orbitCount (ρ₂ * α₂) = Nat.card D₂ + 2 * Nat.card
      (MulAction.orbitRel.Quotient (Subgroup.closure ({ρ₂, α₂} : Set (Equiv.Perm D₂))) D₂)) := by
  have h1 : orbitCount ρ₂ = orbitCount ρ₁ := by rw [hρ, e.orbitCount_permCongr]
  have h2 : orbitCount α₂ = orbitCount α₁ := by rw [hα, e.orbitCount_permCongr]
  have h3 : orbitCount (ρ₂ * α₂) = orbitCount (ρ₁ * α₁) := by
    rw [hρ, hα, ← Equiv.permCongr_mul, e.orbitCount_permCongr]
  have hρ' : ρ₁ = e.symm.permCongr ρ₂ := by rw [hρ]; ext x : 1; simp
  have hα' : α₁ = e.symm.permCongr α₂ := by rw [hα]; ext x : 1; simp
  have horb : Nat.card (MulAction.orbitRel.Quotient
      (Subgroup.closure ({ρ₂, α₂} : Set (Equiv.Perm D₂))) D₂) = Nat.card
      (MulAction.orbitRel.Quotient
        (Subgroup.closure ({ρ₁, α₁} : Set (Equiv.Perm D₁))) D₁) := by
    refine (Nat.card_congr (Quotient.congr (ra := MulAction.orbitRel _ D₁)
      (rb := MulAction.orbitRel _ D₂) e fun x y ↦ ?_)).symm
    refine ⟨fun ⟨⟨g, hg⟩, h⟩ ↦ ⟨⟨e.permCongr g, closure_permCongr_mem e ρ₁ α₁ ρ₂ α₂ hρ hα hg⟩,
      by change e (g (e.symm (e y))) = e x; rw [e.symm_apply_apply]; exact congrArg e h⟩,
      fun ⟨⟨g, hg⟩, h⟩ ↦ ⟨⟨e.symm.permCongr g,
        closure_permCongr_mem e.symm ρ₂ α₂ ρ₁ α₁ hρ' hα' hg⟩,
        by change e.symm (g (e y)) = x; change g (e y) = e x at h; rw [h, e.symm_apply_apply]⟩⟩
  rw [h1, h2, h3, (Nat.card_congr e).symm, horb]

namespace RotationMap

section DualRotationMap

variable {V : Type u} {G : SimpleGraph V}

section DualDefs

variable (M : RotationMap G) (hno_loop : ∀ d : G.Dart, M.faceOf d ≠ M.faceOf d.symm)
  (hno_multi : ∀ d₁ d₂ : G.Dart, M.faceOf d₁ = M.faceOf d₂ →
    M.faceOf d₁.symm = M.faceOf d₂.symm → d₁.edge = d₂.edge)

/-- Canonical bijection `G.Dart ≃ (dualGraph M).Dart` for a rotation map with no dual loops and no
parallel dual edges. -/
noncomputable def dualDartEquiv : G.Dart ≃ (dualGraph M).Dart where
  toFun d := ⟨(M.faceOf d, M.faceOf d.symm), ⟨hno_loop d, d, rfl, rfl⟩⟩
  invFun e := ((dualGraph_adj_iff M).mp e.adj).2.choose
  left_inv d := by
    have hs := ((dualGraph_adj_iff M).mp
      (show (dualGraph M).Adj (M.faceOf d) (M.faceOf d.symm) from
        ⟨hno_loop d, d, rfl, rfl⟩)).2.choose_spec
    rcases dart_eq_or_eq_symm_of_edge_eq (hno_multi _ d hs.1 hs.2) with h | h
    · exact h
    · exact (hno_loop d (hs.1.symm.trans (by simp [h]))).elim
  right_inv e := by
    have hs := ((dualGraph_adj_iff M).mp e.adj).2.choose_spec; ext <;> [exact hs.1; exact hs.2]

@[simp, grind =] theorem dualDartEquiv_fst (d : G.Dart) :
    (M.dualDartEquiv hno_loop hno_multi d).fst = M.faceOf d := rfl

@[simp, grind =] theorem dualDartEquiv_snd (d : G.Dart) :
    (M.dualDartEquiv hno_loop hno_multi d).snd = M.faceOf d.symm := rfl

@[simp, grind =] theorem dualDartEquiv_symm_dart (d : G.Dart) :
    M.dualDartEquiv hno_loop hno_multi d.symm = (M.dualDartEquiv hno_loop hno_multi d).symm := by
  ext <;> simp

@[simp] theorem dualDartEquiv_symm_faceOf (e : (dualGraph M).Dart) :
    M.faceOf ((M.dualDartEquiv hno_loop hno_multi).symm e) = e.fst :=
  congrArg (·.fst) ((M.dualDartEquiv hno_loop hno_multi).apply_symm_apply e)

@[simp] theorem dualDartEquiv_symm_faceOf_symm (e : (dualGraph M).Dart) :
    M.faceOf ((M.dualDartEquiv hno_loop hno_multi).symm e).symm = e.snd :=
  congrArg (·.snd) ((M.dualDartEquiv hno_loop hno_multi).apply_symm_apply e)

@[simp] theorem dualDartEquiv_symm_symm_dart (e : (dualGraph M).Dart) :
    (M.dualDartEquiv hno_loop hno_multi).symm e.symm =
      ((M.dualDartEquiv hno_loop hno_multi).symm e).symm := by
  apply (M.dualDartEquiv hno_loop hno_multi).injective; simp

/-- Conjugating `paDartSymm G` along `dualDartEquiv` yields `paDartSymm (dualGraph M)`. -/
theorem dualDartEquiv_permCongr_paDartSymm :
    (M.dualDartEquiv hno_loop hno_multi).permCongr (paDartSymm G) = paDartSymm (dualGraph M) := by
  ext e : 1; simp [paDartSymm_apply]

/-- The dual rotation map on `dualGraph M`, whose vertex rotation around each face is the
conjugate of `M.facePerm` along `M.dualDartEquiv`. -/
noncomputable def dualRotationMap : RotationMap (dualGraph M) where
  rot := (M.dualDartEquiv hno_loop hno_multi).permCongr M.facePerm
  fst_rot e := by
    let eD := M.dualDartEquiv hno_loop hno_multi
    change (eD (M.facePerm (eD.symm e))).fst = e.fst
    rw [dualDartEquiv_fst, M.faceOf_facePerm, dualDartEquiv_symm_faceOf]
  sameCycle_rot {e₁ e₂} h := by
    let eD := M.dualDartEquiv hno_loop hno_multi
    have hf : M.faceOf (eD.symm e₁) = M.faceOf (eD.symm e₂) := by
      dsimp only [eD]; rw [dualDartEquiv_symm_faceOf, dualDartEquiv_symm_faceOf]; exact h
    obtain ⟨n, hn⟩ := M.faceOf_eq_iff.mp hf; refine ⟨n, ?_⟩
    have hz : eD.permCongr (M.facePerm ^ n) = (eD.permCongr M.facePerm) ^ n := by
      simpa only [Equiv.permCongrHom_coe] using map_zpow eD.permCongrHom M.facePerm n
    change ((eD.permCongr M.facePerm) ^ n) e₁ = e₂
    rw [← hz, Equiv.permCongr_apply, hn, eD.apply_symm_apply]

/-- Definitional formula for `(M.dualRotationMap hno_loop hno_multi).rot`. -/
theorem dualRotationMap_rot_def :
    (M.dualRotationMap hno_loop hno_multi).rot =
      (M.dualDartEquiv hno_loop hno_multi).permCongr M.facePerm := rfl

/-- The face permutation of `dualRotationMap` is the conjugate of `M.rot`. -/
theorem dualRotationMap_facePerm_eq :
    (M.dualRotationMap hno_loop hno_multi).facePerm =
      (M.dualDartEquiv hno_loop hno_multi).permCongr M.rot := by
  have hfp : (M.dualRotationMap hno_loop hno_multi).facePerm =
      (M.dualRotationMap hno_loop hno_multi).rot * paDartSymm (dualGraph M) := rfl
  rw [hfp, dualRotationMap_rot_def, ← dualDartEquiv_permCongr_paDartSymm M hno_loop hno_multi,
    ← Equiv.permCongr_mul, ← M.rot_eq_facePerm_mul_symm]

/-- The dual rotation map `M.dualRotationMap hno_loop hno_multi` is spherical if and only if
`M` is spherical. -/
theorem isSpherical_dualRotationMap_iff :
    (M.dualRotationMap hno_loop hno_multi).IsSpherical ↔ M.IsSpherical := by
  have h1 : M.IsSpherical ↔
      orbitCount M.facePerm + orbitCount (paDartSymm G) + orbitCount (M.facePerm * paDartSymm G) =
      Nat.card G.Dart + 2 * Nat.card (MulAction.orbitRel.Quotient
        (Subgroup.closure ({M.facePerm, paDartSymm G} : Set (Equiv.Perm G.Dart))) G.Dart) := by
    have hD1 : M.IsSpherical = (orbitCount M.rot + orbitCount (paDartSymm G) +
        orbitCount M.facePerm = Nat.card G.Dart + 2 * Nat.card (MulAction.orbitRel.Quotient
          (Subgroup.closure ({M.rot, paDartSymm G} : Set (Equiv.Perm G.Dart))) G.Dart)) := rfl
    rw [hD1, M.closure_rot_symm_eq_closure_facePerm_symm, ← M.rot_eq_facePerm_mul_symm]
    exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  have h2 : (M.dualRotationMap hno_loop hno_multi).IsSpherical =
      (orbitCount (M.dualRotationMap hno_loop hno_multi).rot +
        orbitCount (paDartSymm (dualGraph M)) +
        orbitCount ((M.dualRotationMap hno_loop hno_multi).rot * paDartSymm (dualGraph M)) =
      Nat.card (dualGraph M).Dart + 2 * Nat.card (MulAction.orbitRel.Quotient
        (Subgroup.closure ({(M.dualRotationMap hno_loop hno_multi).rot,
          paDartSymm (dualGraph M)} : Set (Equiv.Perm (dualGraph M).Dart)))
        (dualGraph M).Dart)) := rfl
  rw [h1, h2]
  exact (isSpherical_permCongr_aux (M.dualDartEquiv hno_loop hno_multi) M.facePerm (paDartSymm G)
    (M.dualRotationMap hno_loop hno_multi).rot (paDartSymm (dualGraph M)) rfl
    (dualDartEquiv_permCongr_paDartSymm M hno_loop hno_multi).symm).symm

end DualDefs

/-- In a finite 3-connected spherical rotation map, the two darts of every edge lie on distinct
faces. -/
theorem IsSpherical.faceOf_ne_faceOf_symm [Finite V] {M : RotationMap G} (hM : M.IsSpherical)
    (h3 : G.IsVertexConnected 3) (d : G.Dart) : M.faceOf d ≠ M.faceOf d.symm := by
  have h2 := isVertexConnected_two_of_three h3; have h4 := h3.four_le_natCard_of_three
  intro h; rw [M.faceOf_eq_iff] at h
  exact hM.not_sameCycle_facePerm_symm_of_twoConnected h2 (by omega) d h

/-- In a finite 3-connected spherical rotation map, no two distinct undirected edges share the same
pair of incident faces on the same sides. -/
theorem IsSpherical.edge_eq_of_faceOf_eq [Finite V] {M : RotationMap G} (hM : M.IsSpherical)
    (h3 : G.IsVertexConnected 3) {d₁ d₂ : G.Dart}
    (h1 : M.faceOf d₁ = M.faceOf d₂) (h2 : M.faceOf d₁.symm = M.faceOf d₂.symm) :
    d₁.edge = d₂.edge := by
  have hinter := hM.faces_inter_of_threeConnected h3 (hM.faceOf_ne_faceOf_symm h3 d₁) d₁.fst_ne_snd
    ⟨d₁, rfl, rfl⟩ (M.inFace_of_snd (d := d₁.symm)) (M.inFace_of_snd) ⟨d₁.symm, rfl, rfl⟩
  have hw1 : d₂.fst = d₁.fst ∨ d₂.fst = d₁.snd :=
    hinter.2.2 d₂.fst ⟨d₂, h1.symm, rfl⟩ (h2 ▸ M.inFace_of_snd (d := d₂.symm))
  have hw2 : d₂.snd = d₁.fst ∨ d₂.snd = d₁.snd :=
    hinter.2.2 d₂.snd (h1 ▸ M.inFace_of_snd (d := d₂)) ⟨d₂.symm, h2.symm, rfl⟩
  rcases hw1 with hf | hf <;> rcases hw2 with hs | hs
  · exact (d₂.fst_ne_snd (hf.trans hs.symm)).elim
  · change s(d₁.fst, d₁.snd) = s(d₂.fst, d₂.snd); rw [hf, hs]
  · change s(d₁.fst, d₁.snd) = s(d₂.fst, d₂.snd); rw [hf, hs, Sym2.eq_swap]
  · exact (d₂.fst_ne_snd (hf.trans hs.symm)).elim

/-- The canonical spherical dual rotation map on `dualGraph M` for a finite 3-connected spherical
map `M`. -/
noncomputable def IsSpherical.threeConnectedDualRotationMap [Finite V] {M : RotationMap G}
    (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) : RotationMap (dualGraph M) :=
  M.dualRotationMap (hM.faceOf_ne_faceOf_symm h3) (fun _ _ ↦ hM.edge_eq_of_faceOf_eq h3)

/-- The canonical dual rotation map of a finite 3-connected spherical rotation map is spherical. -/
theorem IsSpherical.threeConnectedDualRotationMap_isSpherical [Finite V] {M : RotationMap G}
    (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) :
    (hM.threeConnectedDualRotationMap h3).IsSpherical :=
  (M.isSpherical_dualRotationMap_iff _ _).mpr hM

end DualRotationMap

end RotationMap

end SimpleGraph
