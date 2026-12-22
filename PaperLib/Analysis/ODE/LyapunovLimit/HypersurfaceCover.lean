/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Covering.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Topology.Homotopy.Covering

/-!
# Two-Chart Integer Covering Spaces and Crossing Indices Over Clopen Zero-Locus Components

Given a topological space `X`, a scalar function `g : X → ℝ`, and a subset `Q` of the zero locus
`{x | g x = 0}` such that both `Q` and `{x | g x = 0} \ Q` are closed in `X`, we construct the
canonical two-chart `ℤ`-sheeted covering space `ODE.HypersurfaceCover g Q` over `X` glued across
the open cover `V₁ = Qᶜ` and `V₂ = ({x | g x = 0} \ Q)ᶜ` via the unit sheet shift on
`{x | 0 < g x}`.

When `X` is simply connected and locally path-connected, lifting the identity map of `X` to
`ODE.HypersurfaceCover g Q` produces a global integer crossing-index functional
`ODE.crossingIndex` that is locally constant off `Q`, jumps by `+1` into `{x | 0 < g x}` across
`Q`, takes a single constant value on `Q` when `Q` is preconnected, and increases strictly across
every positively transverse crossing along a continuous curve—forcing any such curve to intersect a
preconnected `Q` at most once.

## Main declarations

- `ODE.sheetShift`, `ODE.sheetUnshift`: forward and inverse integer sheet shifts adding or
  subtracting `1` on `{x | 0 < g x}` and acting as the identity on `{x | g x ≤ 0}`.
- `ODE.HypersurfaceCover`, `ODE.HypersurfaceCover.proj`: total space and base projection of the
  two-chart `ℤ`-sheeted covering space associated with `(g, Q)`.
- `ODE.isCoveringMap_hypersurfaceCover_proj`: covering-map property of
  `ODE.HypersurfaceCover.proj` when `g` is continuous, `Q ⊆ {x | g x = 0}`, and both `Q` and
  `{x | g x = 0} \ Q` are closed.
- `ODE.crossingIndex`: global integer crossing-index functional `X → ℤ` on a simply connected,
  locally path-connected space `X`.
- `ODE.eventually_crossingIndex_eq_of_notMem`,
  `ODE.crossingIndex_eq_of_isPreconnected_disjoint`: local constancy of `ODE.crossingIndex` off `Q`
  and constancy on preconnected subsets disjoint from `Q`.
- `ODE.eventually_crossingIndex_eq_sheetShift_of_mem`,
  `ODE.crossingIndex_eq_of_isPreconnected`: local `+1` sheet-shift law near points of `Q` and
  constancy of `ODE.crossingIndex` on preconnected `Q`.
- `ODE.monotoneOn_crossingIndex_comp`, `ODE.crossingIndex_add_one_le_of_mem`,
  `ODE.subsingleton_mem_of_isPreconnected`: monotonicity, unit jump across `Q`, and the
  at-most-one-crossing property along curves with strictly positive derivative of `g ∘ γ` at hits
  of `Q`.

## References

* Naghmeh Akhavan, James A. Yorke, *Extinction of multiple populations and a team of Die-out
  Lyapunov functions*, arXiv:2203.01432 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace ODE

/-! ### Forward and backward integer sheet shifts -/

section SheetShift

variable {X : Type*}

/-- Forward integer sheet shift associated with `g : X → ℝ`, sending `m` to `m + 1` when
`0 < g x` and leaving `m` unchanged when `g x ≤ 0`. -/
noncomputable def sheetShift (g : X → ℝ) (x : X) (m : ℤ) : ℤ :=
  if 0 < g x then m + 1 else m

/-- Backward integer sheet shift associated with `g : X → ℝ`, sending `k` to `k - 1` when
`0 < g x` and leaving `k` unchanged when `g x ≤ 0`. -/
noncomputable def sheetUnshift (g : X → ℝ) (x : X) (k : ℤ) : ℤ :=
  if 0 < g x then k - 1 else k

/-- Definitional unfolding of `ODE.sheetShift` as a conditional increment on `{x | 0 < g x}`. -/
theorem sheetShift_def (g : X → ℝ) (x : X) (m : ℤ) :
    sheetShift g x m = if 0 < g x then m + 1 else m := by
  rfl

/-- Definitional unfolding of `ODE.sheetUnshift` as a conditional decrement on `{x | 0 < g x}`. -/
theorem sheetUnshift_def (g : X → ℝ) (x : X) (k : ℤ) :
    sheetUnshift g x k = if 0 < g x then k - 1 else k := by
  rfl

/-- On `{x | 0 < g x}`, `ODE.sheetShift` increments the sheet index by `1`. -/
theorem sheetShift_of_pos {g : X → ℝ} {x : X} (hx : 0 < g x) (m : ℤ) :
    sheetShift g x m = m + 1 := by
  rw [sheetShift_def, ite_eq_left hx]

/-- On `{x | g x ≤ 0}`, `ODE.sheetShift` acts as the identity on sheet indices. -/
theorem sheetShift_of_nonpos {g : X → ℝ} {x : X} (hx : g x ≤ 0) (m : ℤ) :
    sheetShift g x m = m := by
  rw [sheetShift_def, ite_eq_right (not_lt.mpr hx)]

/-- On `{x | 0 < g x}`, `ODE.sheetUnshift` decrements the sheet index by `1`. -/
theorem sheetUnshift_of_pos {g : X → ℝ} {x : X} (hx : 0 < g x) (k : ℤ) :
    sheetUnshift g x k = k - 1 := by
  rw [sheetUnshift_def, ite_eq_left hx]

/-- On `{x | g x ≤ 0}`, `ODE.sheetUnshift` acts as the identity on sheet indices. -/
theorem sheetUnshift_of_nonpos {g : X → ℝ} {x : X} (hx : g x ≤ 0) (k : ℤ) :
    sheetUnshift g x k = k := by
  rw [sheetUnshift_def, ite_eq_right (not_lt.mpr hx)]

/-- `ODE.sheetUnshift` is a left inverse to `ODE.sheetShift` at every base point `x`. -/
@[simp, grind =]
theorem sheetUnshift_sheetShift (g : X → ℝ) (x : X) (m : ℤ) :
    sheetUnshift g x (sheetShift g x m) = m := by
  by_cases hx : 0 < g x <;> simp [sheetShift, sheetUnshift, hx]

/-- `ODE.sheetShift` is a left inverse to `ODE.sheetUnshift` at every base point `x`. -/
@[simp, grind =]
theorem sheetShift_sheetUnshift (g : X → ℝ) (x : X) (k : ℤ) :
    sheetShift g x (sheetUnshift g x k) = k := by
  by_cases hx : 0 < g x <;> simp [sheetShift, sheetUnshift, hx]

end SheetShift

/-! ### Two-chart `ℤ`-sheeted covering space over a clopen zero-locus component -/

section Covering

/-- Total space of the two-chart `ℤ`-sheeted covering associated with a scalar function
`g : X → ℝ` and a subset `Q : Set X`, consisting of a base point in `X` and an integer sheet
index in `ℤ`. -/
@[ext]
structure HypersurfaceCover {X : Type*} (g : X → ℝ) (Q : Set X) where
  /-- Underlying point in the base space `X`. -/
  base : X
  /-- Integer sheet index in `ℤ`. -/
  sheet : ℤ

/-- Base projection `(x, k) ↦ x` from `ODE.HypersurfaceCover g Q` to `X`. -/
@[expose]
def HypersurfaceCover.proj {X : Type*} {g : X → ℝ} {Q : Set X}
    (e : HypersurfaceCover g Q) : X :=
  e.base

/-- Definitional equality between `ODE.HypersurfaceCover.proj` and `ODE.HypersurfaceCover.base`. -/
theorem HypersurfaceCover.proj_def {X : Type*} {g : X → ℝ} {Q : Set X} :
    (HypersurfaceCover.proj (g := g) (Q := Q)) = HypersurfaceCover.base :=
  rfl

/-- Evaluating `ODE.HypersurfaceCover.proj` returns the underlying `base` coordinate. -/
@[simp, grind =]
theorem HypersurfaceCover.proj_apply {X : Type*} {g : X → ℝ} {Q : Set X}
    (e : HypersurfaceCover g Q) :
    e.proj = e.base :=
  rfl

private theorem overlap_eq_neg_union_pos {X : Type*} {g : X → ℝ} {Q : Set X}
    (hQsub : Q ⊆ {x | g x = 0}) :
    Qᶜ ∩ ({x | g x = 0} \ Q)ᶜ = {x | g x < 0} ∪ {x | 0 < g x} := by
  ext x
  simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_not,
    mem_union]
  constructor
  · rintro ⟨hxQ, hxZ⟩
    have hne : g x ≠ 0 := fun h0 ↦ hxQ (hxZ h0)
    exact hne.lt_or_gt
  · rintro (hneg | hpos)
    · have hne : g x ≠ 0 := hneg.ne
      exact ⟨fun hxQ ↦ hne (hQsub hxQ), fun h0 ↦ (hne h0).elim⟩
    · have hne : g x ≠ 0 := hpos.ne'
      exact ⟨fun hxQ ↦ hne (hQsub hxQ), fun h0 ↦ (hne h0).elim⟩

private theorem mem_prodMap_subtypeVal_id_image {X : Type*} {V : Set X} {T : Set (V × ℤ)}
    {x : X} {k : ℤ} :
    (x, k) ∈ Prod.map Subtype.val id '' T ↔ ∃ hx : x ∈ V, (⟨x, hx⟩, k) ∈ T := by
  constructor
  · rintro ⟨⟨⟨y, hy⟩, l⟩, hqT, hqeq⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hqeq
    exact ⟨hy, hqT⟩
  · rintro ⟨hx, hmem⟩
    exact ⟨(⟨x, hx⟩, k), hmem, rfl⟩

variable {X : Type*} [TopologicalSpace X]

/-- Two-chart topology on `ODE.HypersurfaceCover g Q`: a set `S` is open if and only if its
untwisted preimage in `Qᶜ × ℤ` is open and its `ODE.sheetShift`-twisted preimage in
`(({x | g x = 0} \ Q)ᶜ) × ℤ` is open. -/
noncomputable instance HypersurfaceCover.instTopologicalSpace (g : X → ℝ) (Q : Set X) :
    TopologicalSpace (HypersurfaceCover g Q) where
  IsOpen S :=
    IsOpen ((fun p : (Qᶜ : Set X) × ℤ ↦ (⟨p.1.val, p.2⟩ : HypersurfaceCover g Q)) ⁻¹' S) ∧
    IsOpen ((fun p : (({x | g x = 0} \ Q)ᶜ : Set X) × ℤ ↦
      (⟨p.1.val, sheetShift g p.1.val p.2⟩ : HypersurfaceCover g Q)) ⁻¹' S)
  isOpen_univ := ⟨isOpen_univ, isOpen_univ⟩
  isOpen_inter _ _ h₁ h₂ := ⟨h₁.1.inter h₂.1, h₁.2.inter h₂.2⟩
  isOpen_sUnion s hs :=
    ⟨by rw [preimage_sUnion]; exact isOpen_biUnion fun t ht ↦ (hs t ht).1,
     by rw [preimage_sUnion]; exact isOpen_biUnion fun t ht ↦ (hs t ht).2⟩

/-- Characterization of open sets in the two-chart topology on `ODE.HypersurfaceCover g Q`. -/
theorem HypersurfaceCover.isOpen_iff {g : X → ℝ} {Q : Set X}
    {S : Set (HypersurfaceCover g Q)} :
    IsOpen S ↔
      IsOpen ((fun p : (Qᶜ : Set X) × ℤ ↦
        (⟨p.1.val, p.2⟩ : HypersurfaceCover g Q)) ⁻¹' S) ∧
      IsOpen ((fun p : (({x | g x = 0} \ Q)ᶜ : Set X) × ℤ ↦
        (⟨p.1.val, sheetShift g p.1.val p.2⟩ : HypersurfaceCover g Q)) ⁻¹' S) := by
  rfl

private theorem isOpen_preimage_proj_compl {g : X → ℝ} {Q : Set X} (hQ : IsClosed Q) :
    IsOpen ((HypersurfaceCover.proj (g := g) (Q := Q)) ⁻¹' Qᶜ) := by
  rw [HypersurfaceCover.isOpen_iff]
  refine ⟨?_, ?_⟩
  · convert isOpen_univ
    ext p
    exact iff_of_true p.1.property trivial
  · exact hQ.isOpen_compl.preimage (continuous_subtypeVal.comp continuous_fst)

private theorem isOpen_preimage_proj_zeroDiff_compl {g : X → ℝ} {Q : Set X}
    (hZc : IsClosed ({x | g x = 0} \ Q)) :
    IsOpen ((HypersurfaceCover.proj (g := g) (Q := Q)) ⁻¹' ({x | g x = 0} \ Q)ᶜ) := by
  rw [HypersurfaceCover.isOpen_iff]
  refine ⟨?_, ?_⟩
  · exact hZc.isOpen_compl.preimage (continuous_subtypeVal.comp continuous_fst)
  · convert isOpen_univ
    ext p
    exact iff_of_true p.1.property trivial

/-- Untwisted chart homeomorphism over `Qᶜ` for `ODE.HypersurfaceCover g Q`. -/
private noncomputable def chartHomeomorphCompl {g : X → ℝ} {Q : Set X}
    (hg : Continuous g) (hQsub : Q ⊆ {x | g x = 0}) (hQ : IsClosed Q) :
    (HypersurfaceCover.proj (g := g) (Q := Q)) ⁻¹' Qᶜ ≃ₜ (Qᶜ : Set X) × ℤ where
  toFun e := (⟨e.val.base, e.property⟩, e.val.sheet)
  invFun p := ⟨⟨p.1.val, p.2⟩, p.1.property⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  continuous_toFun := by
    rw [continuous_def]
    intro T hT
    let U : Set (HypersurfaceCover g Q) :=
      {z | ∃ hz : z.base ∈ Qᶜ, (⟨z.base, hz⟩, z.sheet) ∈ T}
    suffices hU : IsOpen U by
      convert hU.preimage continuous_subtypeVal using 1
      ext ⟨⟨x, k⟩, hx⟩
      exact ⟨fun h ↦ ⟨hx, h⟩, fun ⟨_, h⟩ ↦ h⟩
    rw [HypersurfaceCover.isOpen_iff]
    refine ⟨?_, ?_⟩
    · convert hT using 1
      ext ⟨⟨x, hx⟩, k⟩
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hx, h⟩⟩
    · let T' : Set (X × ℤ) := Prod.map Subtype.val id '' T
      have hT' : IsOpen T' :=
        (hQ.isOpen_compl.isOpenMap_subtypeVal.prodMap IsOpenMap.id) T hT
      have hEq :
          ((fun p : (({x | g x = 0} \ Q)ᶜ : Set X) × ℤ ↦
              (⟨p.1.val, sheetShift g p.1.val p.2⟩ : HypersurfaceCover g Q)) ⁻¹' U) =
            {p | g p.1.val < 0 ∧ (p.1.val, p.2) ∈ T'} ∪
              {p | 0 < g p.1.val ∧ (p.1.val, p.2 + 1) ∈ T'} := by
        ext ⟨⟨x, hx₂⟩, m⟩
        simp only [mem_preimage, U, Set.mem_ofPred_eq, mem_union, T',
          mem_prodMap_subtypeVal_id_image]
        constructor
        · rintro ⟨hx₁, hmem⟩
          have hxW : x ∈ Qᶜ ∩ ({y | g y = 0} \ Q)ᶜ := ⟨hx₁, hx₂⟩
          rw [overlap_eq_neg_union_pos hQsub] at hxW
          rcases hxW with hneg | hpos
          · exact Or.inl ⟨hneg, hx₁, by rwa [sheetShift_of_nonpos hneg.le] at hmem⟩
          · exact Or.inr ⟨hpos, hx₁, by rwa [sheetShift_of_pos hpos] at hmem⟩
        · rintro (⟨hneg, hx₁, hmem⟩ | ⟨hpos, hx₁, hmem⟩)
          · exact ⟨hx₁, by rwa [sheetShift_of_nonpos hneg.le]⟩
          · exact ⟨hx₁, by rwa [sheetShift_of_pos hpos]⟩
      rw [hEq]
      have hcont_g : Continuous (fun p : (({x | g x = 0} \ Q)ᶜ : Set X) × ℤ ↦ g p.1.val) :=
        hg.comp (continuous_subtypeVal.comp continuous_fst)
      have hOpenNeg :
          IsOpen {p : (({x | g x = 0} \ Q)ᶜ : Set X) × ℤ | g p.1.val < 0 ∧ (p.1.val, p.2) ∈ T'} :=
        (isOpen_Iio.preimage hcont_g).inter
          (hT'.preimage ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd))
      have hOpenPos :
          IsOpen {p : (({x | g x = 0} \ Q)ᶜ : Set X) × ℤ |
            0 < g p.1.val ∧ (p.1.val, p.2 + 1) ∈ T'} :=
        (isOpen_Ioi.preimage hcont_g).inter
          (hT'.preimage ((continuous_subtypeVal.comp continuous_fst).prodMk
            (continuous_snd.add continuous_const)))
      exact hOpenNeg.union hOpenPos
  continuous_invFun :=
    Topology.IsInducing.subtypeVal.continuous_iff.mpr (continuous_def.mpr fun _ hS ↦ hS.1)

/-- Sheet-shifted chart homeomorphism over `({x | g x = 0} \ Q)ᶜ` for
`ODE.HypersurfaceCover g Q`. -/
private noncomputable def chartHomeomorphZeroDiffCompl {g : X → ℝ} {Q : Set X}
    (hg : Continuous g) (hQsub : Q ⊆ {x | g x = 0}) (hZc : IsClosed ({x | g x = 0} \ Q)) :
    (HypersurfaceCover.proj (g := g) (Q := Q)) ⁻¹' ({x | g x = 0} \ Q)ᶜ ≃ₜ
      (({x | g x = 0} \ Q)ᶜ : Set X) × ℤ where
  toFun e := (⟨e.val.base, e.property⟩, sheetUnshift g e.val.base e.val.sheet)
  invFun p := ⟨⟨p.1.val, sheetShift g p.1.val p.2⟩, p.1.property⟩
  left_inv := fun ⟨⟨x, k⟩, hx⟩ ↦ by simp
  right_inv := fun ⟨⟨x, hx⟩, m⟩ ↦ by simp
  continuous_toFun := by
    rw [continuous_def]
    intro T hT
    let U : Set (HypersurfaceCover g Q) :=
      {z | ∃ hz : z.base ∈ ({x | g x = 0} \ Q)ᶜ,
        (⟨z.base, hz⟩, sheetUnshift g z.base z.sheet) ∈ T}
    suffices hU : IsOpen U by
      convert hU.preimage continuous_subtypeVal using 1
      ext ⟨⟨x, k⟩, hx⟩
      exact ⟨fun h ↦ ⟨hx, h⟩, fun ⟨_, h⟩ ↦ h⟩
    rw [HypersurfaceCover.isOpen_iff]
    refine ⟨?_, ?_⟩
    · let T' : Set (X × ℤ) := Prod.map Subtype.val id '' T
      have hT' : IsOpen T' :=
        (hZc.isOpen_compl.isOpenMap_subtypeVal.prodMap IsOpenMap.id) T hT
      have hEq :
          ((fun p : (Qᶜ : Set X) × ℤ ↦
              (⟨p.1.val, p.2⟩ : HypersurfaceCover g Q)) ⁻¹' U) =
            {p | g p.1.val < 0 ∧ (p.1.val, p.2) ∈ T'} ∪
              {p | 0 < g p.1.val ∧ (p.1.val, p.2 - 1) ∈ T'} := by
        ext ⟨⟨x, hx₁⟩, k⟩
        simp only [mem_preimage, U, Set.mem_ofPred_eq, mem_union, T',
          mem_prodMap_subtypeVal_id_image]
        constructor
        · rintro ⟨hx₂, hmem⟩
          have hxW : x ∈ Qᶜ ∩ ({y | g y = 0} \ Q)ᶜ := ⟨hx₁, hx₂⟩
          rw [overlap_eq_neg_union_pos hQsub] at hxW
          rcases hxW with hneg | hpos
          · exact Or.inl ⟨hneg, hx₂, by rwa [sheetUnshift_of_nonpos hneg.le] at hmem⟩
          · exact Or.inr ⟨hpos, hx₂, by rwa [sheetUnshift_of_pos hpos] at hmem⟩
        · rintro (⟨hneg, hx₂, hmem⟩ | ⟨hpos, hx₂, hmem⟩)
          · exact ⟨hx₂, by rwa [sheetUnshift_of_nonpos hneg.le]⟩
          · exact ⟨hx₂, by rwa [sheetUnshift_of_pos hpos]⟩
      rw [hEq]
      have hcont_g : Continuous (fun p : (Qᶜ : Set X) × ℤ ↦ g p.1.val) :=
        hg.comp (continuous_subtypeVal.comp continuous_fst)
      have hOpenNeg :
          IsOpen {p : (Qᶜ : Set X) × ℤ | g p.1.val < 0 ∧ (p.1.val, p.2) ∈ T'} :=
        (isOpen_Iio.preimage hcont_g).inter
          (hT'.preimage ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd))
      have hOpenPos :
          IsOpen {p : (Qᶜ : Set X) × ℤ | 0 < g p.1.val ∧ (p.1.val, p.2 - 1) ∈ T'} :=
        (isOpen_Ioi.preimage hcont_g).inter
          (hT'.preimage ((continuous_subtypeVal.comp continuous_fst).prodMk
            (continuous_snd.sub continuous_const)))
      exact hOpenNeg.union hOpenPos
    · convert hT using 1
      ext ⟨⟨x, hx⟩, m⟩
      simp only [mem_preimage, U, Set.mem_ofPred_eq, sheetUnshift_sheetShift]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hx, h⟩⟩
  continuous_invFun :=
    Topology.IsInducing.subtypeVal.continuous_iff.mpr (continuous_def.mpr fun _ hS ↦ hS.2)

/-- If `g : X → ℝ` is continuous and `Q ⊆ {x | g x = 0}` is a subset such that both `Q` and
`{x | g x = 0} \ Q` are closed in `X`, then `ODE.HypersurfaceCover.proj` is a covering map with
discrete fiber `ℤ`. -/
theorem isCoveringMap_hypersurfaceCover_proj {g : X → ℝ} {Q : Set X}
    (hg : Continuous g) (hQsub : Q ⊆ {x | g x = 0})
    (hQ : IsClosed Q) (hZc : IsClosed ({x | g x = 0} \ Q)) :
    IsCoveringMap (HypersurfaceCover.proj (g := g) (Q := Q)) := by
  intro x
  by_cases hx : x ∈ Q
  · have hx₂ : x ∈ ({y | g y = 0} \ Q)ᶜ := fun h ↦ h.2 hx
    exact IsEvenlyCovered.to_isEvenlyCovered_preimage (I := ℤ)
      ⟨inferInstance, ({y | g y = 0} \ Q)ᶜ, hx₂, hZc.isOpen_compl,
        isOpen_preimage_proj_zeroDiff_compl hZc,
        chartHomeomorphZeroDiffCompl hg hQsub hZc, fun _ ↦ rfl⟩
  · exact IsEvenlyCovered.to_isEvenlyCovered_preimage (I := ℤ)
      ⟨inferInstance, Qᶜ, hx, hQ.isOpen_compl,
        isOpen_preimage_proj_compl hQ,
        chartHomeomorphCompl hg hQsub hQ, fun _ ↦ rfl⟩

end Covering

/-! ### Global integer crossing-index functional and single-crossing theorem -/

section CrossingIndex

variable {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
  {g : X → ℝ} {Q : Set X}

/-- Continuous section of `ODE.HypersurfaceCover.proj` lifting the identity map on a simply
connected, locally path-connected space `X`. -/
private noncomputable def crossingSection
    (hg : Continuous g) (hQsub : Q ⊆ {x | g x = 0})
    (hQ : IsClosed Q) (hZc : IsClosed ({x | g x = 0} \ Q)) :
    C(X, HypersurfaceCover g Q) :=
  let x₀ : X := Classical.arbitrary X
  ((isCoveringMap_hypersurfaceCover_proj hg hQsub hQ hZc)
    |>.existsUnique_continuousMap_lifts_of_subsingleton_fundamentalGroup
      (f := ContinuousMap.id X) (a₀ := x₀) (e₀ := ⟨x₀, 0⟩) rfl).choose

private theorem crossingSection_base
    (hg : Continuous g) (hQsub : Q ⊆ {x | g x = 0})
    (hQ : IsClosed Q) (hZc : IsClosed ({x | g x = 0} \ Q)) (x : X) :
    (crossingSection hg hQsub hQ hZc x).base = x := by
  let x₀ : X := Classical.arbitrary X
  have hspec :=
    ((isCoveringMap_hypersurfaceCover_proj hg hQsub hQ hZc)
      |>.existsUnique_continuousMap_lifts_of_subsingleton_fundamentalGroup
        (f := ContinuousMap.id X) (a₀ := x₀) (e₀ := ⟨x₀, 0⟩) rfl).choose_spec.1.2
  exact congr_fun hspec x

/-- Integer crossing-index functional `X → ℤ` associated with a continuous function `g : X → ℝ`
and a clopen subset `Q` of `{x | g x = 0}` on a simply connected, locally path-connected space
`X`, obtained as the sheet coordinate of a continuous section of `ODE.HypersurfaceCover.proj`. -/
noncomputable def crossingIndex
    (hg : Continuous g) (hQsub : Q ⊆ {x | g x = 0})
    (hQ : IsClosed Q) (hZc : IsClosed ({x | g x = 0} \ Q)) (x : X) : ℤ :=
  (crossingSection hg hQsub hQ hZc x).sheet

/-- Away from `Q`, `ODE.crossingIndex` is locally constant at every point `x ∉ Q`. -/
theorem eventually_crossingIndex_eq_of_notMem
    (hg : Continuous g) (hQsub : Q ⊆ {x | g x = 0})
    (hQ : IsClosed Q) (hZc : IsClosed ({x | g x = 0} \ Q))
    {x : X} (hx : x ∉ Q) :
    ∀ᶠ y in 𝓝 x,
      crossingIndex hg hQsub hQ hZc y = crossingIndex hg hQsub hQ hZc x := by
  let s := crossingSection hg hQsub hQ hZc
  let lift₁ : (Qᶜ : Set X) → (HypersurfaceCover.proj (g := g) (Q := Q)) ⁻¹' Qᶜ :=
    fun y ↦ ⟨s y.val, by change (s y.val).base ∈ Qᶜ; rw [crossingSection_base]; exact y.property⟩
  have hlift₁ : Continuous lift₁ :=
    Topology.IsInducing.subtypeVal.continuous_iff.mpr (s.continuous.comp continuous_subtypeVal)
  have hcont : Continuous (fun y : (Qᶜ : Set X) ↦ crossingIndex hg hQsub hQ hZc y.val) :=
    continuous_snd.comp ((chartHomeomorphCompl hg hQsub hQ).continuous.comp hlift₁)
  have hOpenSub :
      IsOpen {y : (Qᶜ : Set X) |
        crossingIndex hg hQsub hQ hZc y.val = crossingIndex hg hQsub hQ hZc x} :=
    (isOpen_discrete {crossingIndex hg hQsub hQ hZc x}).preimage hcont
  have hOpen :
      IsOpen (Subtype.val '' {y : (Qᶜ : Set X) |
        crossingIndex hg hQsub hQ hZc y.val = crossingIndex hg hQsub hQ hZc x}) :=
    hQ.isOpen_compl.isOpenMap_subtypeVal _ hOpenSub
  refine Filter.mem_of_superset (hOpen.mem_nhds ⟨⟨x, hx⟩, rfl, rfl⟩) ?_
  rintro y ⟨⟨z, hz⟩, hval, rfl⟩
  exact hval

/-- On any preconnected subset `S ⊆ X` disjoint from `Q`, `ODE.crossingIndex` is constant. -/
theorem crossingIndex_eq_of_isPreconnected_disjoint
    (hg : Continuous g) (hQsub : Q ⊆ {x | g x = 0})
    (hQ : IsClosed Q) (hZc : IsClosed ({x | g x = 0} \ Q))
    {S : Set X} (hS : IsPreconnected S) (hdisj : Disjoint S Q)
    ⦃x : X⦄ (hx : x ∈ S) ⦃y : X⦄ (hy : y ∈ S) :
    crossingIndex hg hQsub hQ hZc x = crossingIndex hg hQsub hQ hZc y := by
  have hcont : ContinuousOn (crossingIndex hg hQsub hQ hZc) S := by
    intro z hz
    have hzQ : z ∉ Q := hdisj.notMem_of_mem_left hz
    have hev := eventually_crossingIndex_eq_of_notMem hg hQsub hQ hZc hzQ
    exact (continuousAt_const.congr (EventuallyEq.symm hev)).continuousWithinAt
  exact hS.constant hcont hx hy

/-- Near any point `p ∈ Q`, `ODE.crossingIndex hg hQsub hQ hZc y` equals
`ODE.sheetShift g y (ODE.crossingIndex hg hQsub hQ hZc p)`, remaining equal to
`ODE.crossingIndex hg hQsub hQ hZc p` where `g y ≤ 0` and jumping by `+1` where `0 < g y`. -/
theorem eventually_crossingIndex_eq_sheetShift_of_mem
    (hg : Continuous g) (hQsub : Q ⊆ {x | g x = 0})
    (hQ : IsClosed Q) (hZc : IsClosed ({x | g x = 0} \ Q))
    {p : X} (hp : p ∈ Q) :
    ∀ᶠ y in 𝓝 p,
      crossingIndex hg hQsub hQ hZc y =
        sheetShift g y (crossingIndex hg hQsub hQ hZc p) := by
  let V₂ : Set X := ({x | g x = 0} \ Q)ᶜ
  have hp₂ : p ∈ V₂ := fun h ↦ h.2 hp
  let s := crossingSection hg hQsub hQ hZc
  let lift₂ : V₂ → (HypersurfaceCover.proj (g := g) (Q := Q)) ⁻¹' V₂ :=
    fun y ↦ ⟨s y.val, by change (s y.val).base ∈ V₂; rw [crossingSection_base]; exact y.property⟩
  have hlift₂ : Continuous lift₂ :=
    Topology.IsInducing.subtypeVal.continuous_iff.mpr (s.continuous.comp continuous_subtypeVal)
  have hcont :
      Continuous (fun y : V₂ ↦ sheetUnshift g y.val (crossingIndex hg hQsub hQ hZc y.val)) := by
    have hcomp :=
      continuous_snd.comp ((chartHomeomorphZeroDiffCompl hg hQsub hZc).continuous.comp hlift₂)
    refine hcomp.congr fun y ↦ ?_
    change sheetUnshift g (s y.val).base (s y.val).sheet =
      sheetUnshift g y.val (crossingIndex hg hQsub hQ hZc y.val)
    rw [crossingSection_base]
    rfl
  have hp_zero : g p = 0 := hQsub hp
  have hp_unshift :
      sheetUnshift g p (crossingIndex hg hQsub hQ hZc p) =
        crossingIndex hg hQsub hQ hZc p :=
    sheetUnshift_of_nonpos hp_zero.le _
  have hOpenSub :
      IsOpen {y : V₂ |
        sheetUnshift g y.val (crossingIndex hg hQsub hQ hZc y.val) =
          crossingIndex hg hQsub hQ hZc p} :=
    (isOpen_discrete {crossingIndex hg hQsub hQ hZc p}).preimage hcont
  have hOpen :
      IsOpen (Subtype.val '' {y : V₂ |
        sheetUnshift g y.val (crossingIndex hg hQsub hQ hZc y.val) =
          crossingIndex hg hQsub hQ hZc p}) :=
    hZc.isOpen_compl.isOpenMap_subtypeVal _ hOpenSub
  refine Filter.mem_of_superset (hOpen.mem_nhds ⟨⟨p, hp₂⟩, hp_unshift, rfl⟩) ?_
  rintro y ⟨⟨z, hz⟩, hval, rfl⟩
  calc crossingIndex hg hQsub hQ hZc z
      = sheetShift g z (sheetUnshift g z (crossingIndex hg hQsub hQ hZc z)) :=
        (sheetShift_sheetUnshift g z _).symm
    _ = sheetShift g z (crossingIndex hg hQsub hQ hZc p) := by rw [hval]

/-- When `Q` is preconnected, `ODE.crossingIndex` takes a constant integer value across `Q`. -/
theorem crossingIndex_eq_of_isPreconnected
    (hg : Continuous g) (hQsub : Q ⊆ {x | g x = 0})
    (hQ : IsClosed Q) (hZc : IsClosed ({x | g x = 0} \ Q))
    (hQconn : IsPreconnected Q) ⦃p : X⦄ (hp : p ∈ Q) ⦃q : X⦄ (hq : q ∈ Q) :
    crossingIndex hg hQsub hQ hZc p = crossingIndex hg hQsub hQ hZc q := by
  have hcont : ContinuousOn (crossingIndex hg hQsub hQ hZc) Q := by
    intro z hz
    have hev : ∀ᶠ y in 𝓝[Q] z,
        crossingIndex hg hQsub hQ hZc y = crossingIndex hg hQsub hQ hZc z := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [
        eventually_crossingIndex_eq_sheetShift_of_mem hg hQsub hQ hZc hz] with y hy hyQ
      rw [hy, sheetShift_of_nonpos (hQsub hyQ).le]
    exact continuousWithinAt_const.congr_of_eventuallyEq hev rfl
  exact hQconn.constant hcont hp hq

/-- Local left-constancy and right-jump behavior of `t ↦ ODE.crossingIndex ... (γ t)` at a hit
time `t₀ > a` where `γ t₀ ∈ Q` and `g ∘ γ` has a strictly positive derivative. -/
private theorem eventually_crossingIndex_comp_of_mem
    (hg : Continuous g) (hQsub : Q ⊆ {x | g x = 0})
    (hQ : IsClosed Q) (hZc : IsClosed ({x | g x = 0} \ Q))
    {a : ℝ} {γ : ℝ → X} (hγ : ContinuousOn γ (Ioi a))
    (hpos : ∀ t > a, γ t ∈ Q → ∃ d > 0, HasDerivAt (g ∘ γ) d t)
    {t₀ : ℝ} (ht₀ : a < t₀) (hmem : γ t₀ ∈ Q) :
    (∀ᶠ u in 𝓝[≤] t₀,
      crossingIndex hg hQsub hQ hZc (γ u) = crossingIndex hg hQsub hQ hZc (γ t₀)) ∧
    (∀ᶠ u in 𝓝[>] t₀,
      crossingIndex hg hQsub hQ hZc (γ u) = crossingIndex hg hQsub hQ hZc (γ t₀) + 1) := by
  obtain ⟨d, hd, hderiv⟩ := hpos t₀ ht₀ hmem
  have h0 : (g ∘ γ) t₀ = 0 := hQsub hmem
  obtain ⟨hleft_slope, hright_slope⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hderiv
  have hcont_t₀ : ContinuousAt γ t₀ := hγ.continuousAt (Ioi_mem_nhds ht₀)
  have hshift : ∀ᶠ u in 𝓝 t₀,
      crossingIndex hg hQsub hQ hZc (γ u) =
        sheetShift g (γ u) (crossingIndex hg hQsub hQ hZc (γ t₀)) :=
    hcont_t₀.eventually (eventually_crossingIndex_eq_sheetShift_of_mem hg hQsub hQ hZc hmem)
  have hleft_lt : ∀ᶠ u in 𝓝[<] t₀,
      crossingIndex hg hQsub hQ hZc (γ u) = crossingIndex hg hQsub hQ hZc (γ t₀) := by
    have hsl : ∀ᶠ u in 𝓝[<] t₀, 0 < slope (g ∘ γ) t₀ u := hleft_slope.eventually (Ioi_mem_nhds hd)
    filter_upwards [hsl, eventually_mem_nhdsWithin,
      hshift.filter_mono nhdsWithin_le_nhds] with u hu hult hus
    rw [slope_def_field, h0, sub_zero, div_pos_iff] at hu
    have hneg : g (γ u) < 0 := by
      rcases hu with ⟨_, hlt⟩ | ⟨hlt, _⟩
      · linarith [mem_Iio.mp hult]
      · exact hlt
    rw [hus, sheetShift_of_nonpos hneg.le]
  have hleft_le : ∀ᶠ u in 𝓝[≤] t₀,
      crossingIndex hg hQsub hQ hZc (γ u) = crossingIndex hg hQsub hQ hZc (γ t₀) := by
    rw [← Iio_union_right, nhdsWithin_union, eventually_sup, nhdsWithin_singleton, eventually_pure]
    exact ⟨hleft_lt, rfl⟩
  have hright_gt : ∀ᶠ u in 𝓝[>] t₀,
      crossingIndex hg hQsub hQ hZc (γ u) = crossingIndex hg hQsub hQ hZc (γ t₀) + 1 := by
    have hsr : ∀ᶠ u in 𝓝[>] t₀, 0 < slope (g ∘ γ) t₀ u := hright_slope.eventually (Ioi_mem_nhds hd)
    filter_upwards [hsr, eventually_mem_nhdsWithin,
      hshift.filter_mono nhdsWithin_le_nhds] with u hu hugt hus
    rw [slope_def_field, h0, sub_zero, div_pos_iff] at hu
    have hpos_u : 0 < g (γ u) := by
      rcases hu with ⟨hgt, _⟩ | ⟨_, hlt⟩
      · exact hgt
      · linarith [mem_Ioi.mp hugt]
    rw [hus, sheetShift_of_pos hpos_u]
  exact ⟨hleft_le, hright_gt⟩

/-- Along any curve `γ : ℝ → X` continuous on `(a, ∞)` such that `g ∘ γ` has a strictly positive
derivative at every time `t > a` with `γ t ∈ Q`, the composite
`t ↦ ODE.crossingIndex hg hQsub hQ hZc (γ t)` is monotone nondecreasing on `(a, ∞)`. -/
theorem monotoneOn_crossingIndex_comp
    (hg : Continuous g) (hQsub : Q ⊆ {x | g x = 0})
    (hQ : IsClosed Q) (hZc : IsClosed ({x | g x = 0} \ Q))
    {a : ℝ} {γ : ℝ → X} (hγ : ContinuousOn γ (Ioi a))
    (hpos : ∀ t > a, γ t ∈ Q → ∃ d > 0, HasDerivAt (g ∘ γ) d t) :
    MonotoneOn (fun t ↦ crossingIndex hg hQsub hQ hZc (γ t)) (Ioi a) := by
  let n : ℝ → ℤ := fun t ↦ crossingIndex hg hQsub hQ hZc (γ t)
  have hlocal : ∀ s > a,
      (∀ᶠ u in 𝓝[≤] s, n u = n s) ∧ (∀ᶠ u in 𝓝[≥] s, n s ≤ n u) := by
    intro s hs
    by_cases hmem : γ s ∈ Q
    · obtain ⟨hl, hr⟩ := eventually_crossingIndex_comp_of_mem hg hQsub hQ hZc hγ hpos hs hmem
      refine ⟨hl, ?_⟩
      rw [← Ioi_union_left, nhdsWithin_union, eventually_sup, nhdsWithin_singleton, eventually_pure]
      exact ⟨hr.mono fun u hu ↦ by dsimp only [n]; omega, le_rfl⟩
    · have hcont_s : ContinuousAt γ s := hγ.continuousAt (Ioi_mem_nhds hs)
      have hev : ∀ᶠ u in 𝓝 s, n u = n s :=
        hcont_s.eventually (eventually_crossingIndex_eq_of_notMem hg hQsub hQ hZc hmem)
      exact ⟨hev.filter_mono nhdsWithin_le_nhds,
        (hev.filter_mono nhdsWithin_le_nhds).mono fun u hu ↦ hu.ge⟩
  intro t₁ ht₁ t₂ ht₂ hle
  let S : Set ℝ := {t ∈ Icc t₁ t₂ | ∀ u ∈ Icc t₁ t, n t₁ ≤ n u}
  have ht₁S : t₁ ∈ S := ⟨⟨le_rfl, hle⟩, fun u hu ↦ by rw [le_antisymm hu.2 hu.1]⟩
  have hS_nonemp : S.Nonempty := ⟨t₁, ht₁S⟩
  have hS_bdd : BddAbove S := ⟨t₂, fun t ht ↦ ht.1.2⟩
  let s : ℝ := sSup S
  have ht₁_le_s : t₁ ≤ s := le_csSup hS_bdd ht₁S
  have hs_le_t₂ : s ≤ t₂ := csSup_le hS_nonemp fun t ht ↦ ht.1.2
  have hs_gt_a : a < s := lt_of_lt_of_le (mem_Ioi.mp ht₁) ht₁_le_s
  obtain ⟨hl_s, hr_s⟩ := hlocal s hs_gt_a
  obtain ⟨δ, hδ, hδ_eq⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hl_s)
  obtain ⟨ε, hε, hε_le⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hr_s)
  have hs_mem : s ∈ S := by
    rcases ht₁_le_s.eq_or_lt with heq | hlt
    · exact heq ▸ ht₁S
    · have hlt_sup : max t₁ (s - δ / 2) < s := max_lt hlt (by linarith)
      obtain ⟨r, hrS, hmax_lt_r⟩ := exists_lt_of_lt_csSup hS_nonemp hlt_sup
      have hr_le_s : r ≤ s := le_csSup hS_bdd hrS
      have hnr : n r = n s := by
        apply hδ_eq
        · rw [Real.dist_eq, abs_of_nonpos (by linarith)]
          linarith [lt_of_le_of_lt (le_max_right t₁ (s - δ / 2)) hmax_lt_r]
        · exact hr_le_s
      have hnt₁_le_ns : n t₁ ≤ n s := by
        rw [← hnr]
        exact hrS.2 r ⟨hrS.1.1, le_rfl⟩
      refine ⟨⟨ht₁_le_s, hs_le_t₂⟩, fun u hu ↦ ?_⟩
      by_cases hur : u ≤ r
      · exact hrS.2 u ⟨hu.1, hur⟩
      · push Not at hur
        have hnu : n u = n s := by
          apply hδ_eq
          · rw [Real.dist_eq, abs_of_nonpos (by linarith [hu.2])]
            linarith [lt_of_le_of_lt (le_max_right t₁ (s - δ / 2)) hmax_lt_r]
          · exact hu.2
        rwa [hnu]
  have hs_eq_t₂ : s = t₂ := by
    by_contra hne
    have hs_lt_t₂ : s < t₂ := lt_of_le_of_ne hs_le_t₂ hne
    let s' : ℝ := min t₂ (s + ε / 2)
    have hs_lt_s' : s < s' := lt_min hs_lt_t₂ (by linarith)
    have hs'_mem : s' ∈ S := by
      refine ⟨⟨ht₁_le_s.trans hs_lt_s'.le, min_le_left _ _⟩, fun u hu ↦ ?_⟩
      by_cases hus : u ≤ s
      · exact hs_mem.2 u ⟨hu.1, hus⟩
      · push Not at hus
        have hns_le_nu : n s ≤ n u := by
          apply hε_le
          · rw [Real.dist_eq, abs_of_nonneg (by linarith)]
            linarith [hu.2.trans (min_le_right t₂ (s + ε / 2))]
          · exact hus.le
        exact (hs_mem.2 s ⟨ht₁_le_s, le_rfl⟩).trans hns_le_nu
    exact not_lt_of_ge (le_csSup hS_bdd hs'_mem) hs_lt_s'
  rw [hs_eq_t₂] at hs_mem
  exact hs_mem.2 t₂ ⟨hle, le_rfl⟩

/-- If `γ` is continuous on `(a, ∞)`, `g ∘ γ` has a strictly positive derivative at every hit of
`Q` on `(a, ∞)`, and `γ t₀ ∈ Q` at `t₀ > a`, then for every `t' > t₀` one has
`ODE.crossingIndex hg hQsub hQ hZc (γ t₀) + 1 ≤ ODE.crossingIndex hg hQsub hQ hZc (γ t')`. -/
theorem crossingIndex_add_one_le_of_mem
    (hg : Continuous g) (hQsub : Q ⊆ {x | g x = 0})
    (hQ : IsClosed Q) (hZc : IsClosed ({x | g x = 0} \ Q))
    {a : ℝ} {γ : ℝ → X} (hγ : ContinuousOn γ (Ioi a))
    (hpos : ∀ t > a, γ t ∈ Q → ∃ d > 0, HasDerivAt (g ∘ γ) d t)
    {t₀ t' : ℝ} (ht₀ : a < t₀) (htt' : t₀ < t') (hmem : γ t₀ ∈ Q) :
    crossingIndex hg hQsub hQ hZc (γ t₀) + 1 ≤
      crossingIndex hg hQsub hQ hZc (γ t') := by
  have hr := (eventually_crossingIndex_comp_of_mem hg hQsub hQ hZc hγ hpos ht₀ hmem).2
  obtain ⟨u, hu_eq, hu_mem⟩ := (hr.and (Ioo_mem_nhdsGT htt')).exists
  have hau : a < u := ht₀.trans hu_mem.1
  have hat' : a < t' := ht₀.trans htt'
  have hmono := monotoneOn_crossingIndex_comp hg hQsub hQ hZc hγ hpos hau hat' hu_mem.2.le
  dsimp only at hmono
  omega

end CrossingIndex

/-- Single-crossing theorem: on a simply connected, locally path-connected space `X`, if
`g : X → ℝ` is continuous, `Q ⊆ {x | g x = 0}` is preconnected with both `Q` and
`{x | g x = 0} \ Q` closed in `X`, and `γ : ℝ → X` is continuous on `(a, ∞)` with strictly
positive derivative of `g ∘ γ` at every hit of `Q` on `(a, ∞)`, then `γ` meets `Q` at most once
on `(a, ∞)`. -/
theorem subsingleton_mem_of_isPreconnected
    {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {g : X → ℝ} {Q : Set X}
    (hg : Continuous g) (hQsub : Q ⊆ {x | g x = 0})
    (hQ : IsClosed Q) (hZc : IsClosed ({x | g x = 0} \ Q))
    {a : ℝ} {γ : ℝ → X} (hγ : ContinuousOn γ (Ioi a))
    (hpos : ∀ t > a, γ t ∈ Q → ∃ d > 0, HasDerivAt (g ∘ γ) d t)
    (hQconn : IsPreconnected Q) :
    {t ∈ Ioi a | γ t ∈ Q}.Subsingleton := by
  rintro t₁ ⟨ht₁, hγ₁⟩ t₂ ⟨ht₂, hγ₂⟩
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · have hjump := crossingIndex_add_one_le_of_mem hg hQsub hQ hZc hγ hpos ht₁ hlt hγ₁
    have heq := crossingIndex_eq_of_isPreconnected hg hQsub hQ hZc hQconn hγ₁ hγ₂
    omega
  · rfl
  · have hjump := crossingIndex_add_one_le_of_mem hg hQsub hQ hZc hγ hpos ht₂ hgt hγ₂
    have heq := crossingIndex_eq_of_isPreconnected hg hQsub hQ hZc hQconn hγ₂ hγ₁
    omega

end ODE
