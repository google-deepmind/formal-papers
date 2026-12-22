/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S2Base
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S2Euler
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.DrawingOps
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.RadialBasics
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.S4b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Circle
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Classification
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Cuffs
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Gluing
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.ModelCriterion
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.SideCut
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.SurfacePull
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.WordFold

/-!
# Graph Minors VII, (2.3): Minimum Valency of the Seam Graph of a Minimal Net

This file proves `(2.3)` (`minimalNet_minValency`, pages 216–217) of N. Robertson and P. D. Seymour,
*Graph Minors. VII. Disjoint paths on a surface*, J. Combin. Theory Ser. B 45 (1988) 212–254:
if `S` is a connected surface not homeomorphic to `Σ(0, 0, 0)`, `Σ(0, 0, 1)`, or `Σ(0, 1, 0)`, and
`J` is the seam graph for a minimal net `N` with respect to a proper graph `G` in `S`, then every
vertex `v ∈ J.V` has `3 ≤ vertexValency J v`.
-/

@[expose] public section

namespace PaperLib.GraphMinor.GM07

open Set Topology PaperLib.GraphMinor.Surface

universe u

variable {S : Type u} [TopologicalSpace S]

namespace Net

/-! ## 1. Reversing and swapping pasted pairs in a net -/

/-- Reverse a curve `c : Curve D` by precomposing with `unitInterval.symm`. -/
def revCurve {D : Type u} [TopologicalSpace D] (c : Curve D) : Curve D :=
  c.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩

@[simp]
theorem revCurve_apply {D : Type u} [TopologicalSpace D] (c : Curve D) (t : unitInterval) :
    revCurve c t = c (unitInterval.symm t) :=
  rfl

theorem revCurve_zero {D : Type u} [TopologicalSpace D] (c : Curve D) :
    revCurve c 0 = c 1 := by
  simp [revCurve]

theorem revCurve_one {D : Type u} [TopologicalSpace D] (c : Curve D) :
    revCurve c 1 = c 0 := by
  simp [revCurve]

theorem injective_revCurve {D : Type u} [TopologicalSpace D] {c : Curve D}
    (hc : Function.Injective c) : Function.Injective (revCurve c) :=
  hc.comp unitInterval.symm_bijective.injective

@[simp]
theorem range_revCurve {D : Type u} [TopologicalSpace D] (c : Curve D) :
    range (revCurve c) = range c :=
  unitInterval.symm_bijective.surjective.range_comp c

theorem mem_Ioo_symm_iff {t : unitInterval} :
    unitInterval.symm t ∈ Ioo (0 : unitInterval) 1 ↔ t ∈ Ioo (0 : unitInterval) 1 := by
  simp only [mem_Ioo, ← Subtype.coe_lt_coe, unitInterval.coe_symm_eq, Icc.coe_zero, Icc.coe_one]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

@[simp]
theorem image_Ioo_revCurve {D : Type u} [TopologicalSpace D] (c : Curve D) :
    revCurve c '' Ioo (0 : unitInterval) 1 = c '' Ioo (0 : unitInterval) 1 := by
  ext x
  simp only [mem_image, revCurve_apply]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨unitInterval.symm t, mem_Ioo_symm_iff.mpr ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨unitInterval.symm t, mem_Ioo_symm_iff.mpr ht, by simp⟩

/-- Reverse the orientation of the `i₀`-th pair `(f i₀, g i₀)` in a net `N`. -/
def revPair (N : Net S) (i₀ : Fin N.r) : Net S where
  D := N.D
  topD := N.topD
  isSurface_D := N.isSurface_D
  isClosedDisc_D := N.isClosedDisc_D
  r := N.r
  f := fun i => if i = i₀ then revCurve (N.f i) else N.f i
  g := fun i => if i = i₀ then revCurve (N.g i) else N.g i
  φ := N.φ
  injective_f := fun i => by
    split_ifs
    · exact injective_revCurve (N.injective_f i)
    · exact N.injective_f i
  range_f_subset_bd := fun i => by
    split_ifs
    · rw [range_revCurve]; exact N.range_f_subset_bd i
    · exact N.range_f_subset_bd i
  injective_g := fun i => by
    split_ifs
    · exact injective_revCurve (N.injective_g i)
    · exact N.injective_g i
  range_g_subset_bd := fun i => by
    split_ifs
    · rw [range_revCurve]; exact N.range_g_subset_bd i
    · exact N.range_g_subset_bd i
  internally_disjoint_ff := fun i j hij x hx => by
    split_ifs with hj hi hi
    · rw [range_revCurve]
      exact N.internally_disjoint_ff i j hij (unitInterval.symm x) (mem_Ioo_symm_iff.mpr hx)
    · rw [range_revCurve]
      exact N.internally_disjoint_ff i j hij x hx
    · exact N.internally_disjoint_ff i j hij (unitInterval.symm x) (mem_Ioo_symm_iff.mpr hx)
    · exact N.internally_disjoint_ff i j hij x hx
  internally_disjoint_gg := fun i j hij x hx => by
    split_ifs with hj hi hi
    · rw [range_revCurve]
      exact N.internally_disjoint_gg i j hij (unitInterval.symm x) (mem_Ioo_symm_iff.mpr hx)
    · rw [range_revCurve]
      exact N.internally_disjoint_gg i j hij x hx
    · exact N.internally_disjoint_gg i j hij (unitInterval.symm x) (mem_Ioo_symm_iff.mpr hx)
    · exact N.internally_disjoint_gg i j hij x hx
  internally_disjoint_fg := fun i j x hx => by
    split_ifs with hj hi hi
    · rw [range_revCurve]
      exact N.internally_disjoint_fg i j (unitInterval.symm x) (mem_Ioo_symm_iff.mpr hx)
    · rw [range_revCurve]
      exact N.internally_disjoint_fg i j x hx
    · exact N.internally_disjoint_fg i j (unitInterval.symm x) (mem_Ioo_symm_iff.mpr hx)
    · exact N.internally_disjoint_fg i j x hx
  internally_disjoint_gf := fun i j x hx => by
    split_ifs with hj hi hi
    · rw [range_revCurve]
      exact N.internally_disjoint_gf i j (unitInterval.symm x) (mem_Ioo_symm_iff.mpr hx)
    · rw [range_revCurve]
      exact N.internally_disjoint_gf i j x hx
    · exact N.internally_disjoint_gf i j (unitInterval.symm x) (mem_Ioo_symm_iff.mpr hx)
    · exact N.internally_disjoint_gf i j x hx
  quotientMap_φ := N.quotientMap_φ
  pasting_eq := fun i x => by
    split_ifs
    · exact N.pasting_eq i (unitInterval.symm x)
    · exact N.pasting_eq i x
  interior_inj := N.interior_inj
  bd_eq_iff := fun x y => by
    rw [N.bd_eq_iff]
    have hrel : (fun a b : N.D => ∃ (i : Fin N.r) (t : unitInterval),
        a = N.f i t ∧ b = N.g i t) =
      (fun a b : N.D => ∃ (i : Fin N.r) (t : unitInterval),
        a = (if i = i₀ then revCurve (N.f i) else N.f i) t ∧
        b = (if i = i₀ then revCurve (N.g i) else N.g i) t) := by
      ext a b
      constructor
      · rintro ⟨i, t, rfl, rfl⟩
        by_cases hi : i = i₀
        · refine ⟨i, unitInterval.symm t, ?_, ?_⟩ <;> simp [hi]
        · refine ⟨i, t, ?_, ?_⟩ <;> simp [hi]
      · rintro ⟨i, t, ha, hb⟩
        by_cases hi : i = i₀
        · subst hi
          simp only [↓reduceIte, revCurve_apply] at ha hb
          exact ⟨i, unitInterval.symm t, ha, hb⟩
        · simp only [hi, ↓reduceIte] at ha hb
          exact ⟨i, t, ha, hb⟩
    rw [hrel]

@[simp]
theorem r_revPair (N : Net S) (i₀ : Fin N.r) :
    (N.revPair i₀).r = N.r :=
  rfl

@[simp]
theorem φ_revPair (N : Net S) (i₀ : Fin N.r) :
    (N.revPair i₀).φ = N.φ :=
  rfl

@[simp]
theorem f_revPair (N : Net S) (i₀ i : Fin N.r) :
    (N.revPair i₀).f i = if i = i₀ then revCurve (N.f i) else N.f i :=
  rfl

@[simp]
theorem g_revPair (N : Net S) (i₀ i : Fin N.r) :
    (N.revPair i₀).g i = if i = i₀ then revCurve (N.g i) else N.g i :=
  rfl

@[simp]
theorem seamU_revPair (N : Net S) (i₀ : Fin N.r) :
    (N.revPair i₀).seamU = N.seamU :=
  rfl

@[simp]
theorem seamV_revPair (N : Net S) (i₀ : Fin N.r) :
    (N.revPair i₀).seamV = N.seamV := by
  ext z
  change (∃ i : Fin N.r, N.φ (((if i = i₀ then revCurve (N.f i) else N.f i) : Curve N.D) 0) = z ∨
      N.φ (((if i = i₀ then revCurve (N.f i) else N.f i) : Curve N.D) 1) = z) ↔
    (∃ i : Fin N.r, N.φ (N.f i 0) = z ∨ N.φ (N.f i 1) = z)
  refine exists_congr fun i => ?_
  split_ifs with hi
  · simp [or_comm]
  · rfl

@[simp]
theorem isSeamGraphFor_revPair (N : Net S) (i₀ : Fin N.r) (J : Drawing S) :
    (N.revPair i₀).IsSeamGraphFor J ↔ N.IsSeamGraphFor J := by
  simp [IsSeamGraphFor]

@[simp]
theorem isNormalFor_revPair (N : Net S) (i₀ : Fin N.r) (G : Drawing S) :
    (N.revPair i₀).IsNormalFor G ↔ N.IsNormalFor G := by
  simp [IsNormalFor]

@[simp]
theorem bdVertexPreimageCard_revPair (N : Net S) (i₀ : Fin N.r) (G : Drawing S) :
    (N.revPair i₀).bdVertexPreimageCard G = N.bdVertexPreimageCard G :=
  rfl

@[simp]
theorem isMinimalFor_revPair (N : Net S) (i₀ : Fin N.r) (G : Drawing S) :
    (N.revPair i₀).IsMinimalFor G ↔ N.IsMinimalFor G := by
  simp only [IsMinimalFor, isNormalFor_revPair, bdVertexPreimageCard_revPair, r_revPair]

/-- Swap `f i₀` and `g i₀` at the `i₀`-th pair in a net `N`. -/
def swapPair (N : Net S) (i₀ : Fin N.r) : Net S where
  D := N.D
  topD := N.topD
  isSurface_D := N.isSurface_D
  isClosedDisc_D := N.isClosedDisc_D
  r := N.r
  f := fun i => if i = i₀ then N.g i else N.f i
  g := fun i => if i = i₀ then N.f i else N.g i
  φ := N.φ
  injective_f := fun i => by
    split_ifs
    · exact N.injective_g i
    · exact N.injective_f i
  range_f_subset_bd := fun i => by
    split_ifs
    · exact N.range_g_subset_bd i
    · exact N.range_f_subset_bd i
  injective_g := fun i => by
    split_ifs
    · exact N.injective_f i
    · exact N.injective_g i
  range_g_subset_bd := fun i => by
    split_ifs
    · exact N.range_f_subset_bd i
    · exact N.range_g_subset_bd i
  internally_disjoint_ff := fun i j hij x hx => by
    split_ifs with hj hi hi
    · exact N.internally_disjoint_gg i j hij x hx
    · exact N.internally_disjoint_fg i j x hx
    · exact N.internally_disjoint_gf i j x hx
    · exact N.internally_disjoint_ff i j hij x hx
  internally_disjoint_gg := fun i j hij x hx => by
    split_ifs with hj hi hi
    · exact N.internally_disjoint_ff i j hij x hx
    · exact N.internally_disjoint_gf i j x hx
    · exact N.internally_disjoint_fg i j x hx
    · exact N.internally_disjoint_gg i j hij x hx
  internally_disjoint_fg := fun i j x hx => by
    split_ifs with hj hi hi
    · exact N.internally_disjoint_gf i j x hx
    · have hij : i ≠ j := by rintro rfl; exact hi hj
      exact N.internally_disjoint_ff i j hij x hx
    · have hij : i ≠ j := by rintro rfl; exact hj hi
      exact N.internally_disjoint_gg i j hij x hx
    · exact N.internally_disjoint_fg i j x hx
  internally_disjoint_gf := fun i j x hx => by
    split_ifs with hj hi hi
    · exact N.internally_disjoint_fg i j x hx
    · have hij : i ≠ j := by rintro rfl; exact hi hj
      exact N.internally_disjoint_gg i j hij x hx
    · have hij : i ≠ j := by rintro rfl; exact hj hi
      exact N.internally_disjoint_ff i j hij x hx
    · exact N.internally_disjoint_gf i j x hx
  quotientMap_φ := N.quotientMap_φ
  pasting_eq := fun i x => by
    split_ifs
    · exact (N.pasting_eq i x).symm
    · exact N.pasting_eq i x
  interior_inj := N.interior_inj
  bd_eq_iff := fun x y => by
    rw [N.bd_eq_iff]
    constructor <;> intro h <;> induction h with
    | rel a b hab =>
      rcases hab with ⟨i, t, rfl, rfl⟩
      by_cases hi : i = i₀
      · refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨i, t, ?_, ?_⟩) <;> simp [hi]
      · refine Relation.EqvGen.rel _ _ ⟨i, t, ?_, ?_⟩ <;> simp [hi]
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

@[simp]
theorem r_swapPair (N : Net S) (i₀ : Fin N.r) :
    (N.swapPair i₀).r = N.r :=
  rfl

@[simp]
theorem φ_swapPair (N : Net S) (i₀ : Fin N.r) :
    (N.swapPair i₀).φ = N.φ :=
  rfl

@[simp]
theorem f_swapPair (N : Net S) (i₀ i : Fin N.r) :
    (N.swapPair i₀).f i = if i = i₀ then N.g i else N.f i :=
  rfl

@[simp]
theorem g_swapPair (N : Net S) (i₀ i : Fin N.r) :
    (N.swapPair i₀).g i = if i = i₀ then N.f i else N.g i :=
  rfl

@[simp]
theorem seamU_swapPair (N : Net S) (i₀ : Fin N.r) :
    (N.swapPair i₀).seamU = N.seamU :=
  rfl

@[simp]
theorem seamV_swapPair (N : Net S) (i₀ : Fin N.r) :
    (N.swapPair i₀).seamV = N.seamV := by
  ext z
  change (∃ i : Fin N.r, N.φ (((if i = i₀ then N.g i else N.f i) : Curve N.D) 0) = z ∨
      N.φ (((if i = i₀ then N.g i else N.f i) : Curve N.D) 1) = z) ↔
    (∃ i : Fin N.r, N.φ (N.f i 0) = z ∨ N.φ (N.f i 1) = z)
  refine exists_congr fun i => ?_
  split_ifs with hi
  · rw [← N.pasting_eq i 0, ← N.pasting_eq i 1]
  · rfl

@[simp]
theorem isSeamGraphFor_swapPair (N : Net S) (i₀ : Fin N.r) (J : Drawing S) :
    (N.swapPair i₀).IsSeamGraphFor J ↔ N.IsSeamGraphFor J := by
  simp [IsSeamGraphFor]

@[simp]
theorem isNormalFor_swapPair (N : Net S) (i₀ : Fin N.r) (G : Drawing S) :
    (N.swapPair i₀).IsNormalFor G ↔ N.IsNormalFor G := by
  simp [IsNormalFor]

@[simp]
theorem bdVertexPreimageCard_swapPair (N : Net S) (i₀ : Fin N.r) (G : Drawing S) :
    (N.swapPair i₀).bdVertexPreimageCard G = N.bdVertexPreimageCard G :=
  rfl

@[simp]
theorem isMinimalFor_swapPair (N : Net S) (i₀ : Fin N.r) (G : Drawing S) :
    (N.swapPair i₀).IsMinimalFor G ↔ N.IsMinimalFor G := by
  simp only [IsMinimalFor, isNormalFor_swapPair, bdVertexPreimageCard_swapPair, r_swapPair]

/-! ## 2. Explicit edge decomposition of a seam graph -/

/-- The `i`-th interior seam curve `N.φ ∘ N.f i : C(unitInterval, S)`. -/
@[nolint defsWithUnderscore] def c_int (N : Net S) (i : Fin N.r) : C(unitInterval, S) :=
  ⟨N.φ ∘ N.f i, N.quotientMap_φ.continuous.comp (N.f i).continuous⟩

/-- The `i`-th interior seam edge `(N.φ ∘ N.f i) '' Ioo 0 1`. -/
@[nolint defsWithUnderscore] def e_int (N : Net S) (i : Fin N.r) : Set S :=
  N.c_int i '' Ioo (0 : unitInterval) 1

theorem e_int_mem_E [T2Space S] (N : Net S) {J : Drawing S} (hJ : N.IsSeamGraphFor J)
    (i : Fin N.r) : N.e_int i ∈ J.E := by
  refine (Drawing.eq_edge_of_injOn_Ioo J (N.c_int i) ?_ ?_ ?_ ?_).1
  · rw [hJ.2.2]
    exact ⟨i, Or.inl rfl⟩
  · rw [hJ.2.2]
    exact ⟨i, Or.inr rfl⟩
  · intro t ht
    rw [hJ.2.1, hJ.2.2]
    exact ⟨⟨N.f i t, N.range_f_subset_bd i ⟨t, rfl⟩, rfl⟩, N.notMem_seamV_of_mem_Ioo i ht⟩
  · intro t₁ ht₁ t₂ _ h12
    rcases N.eq_f_or_g_of_φ_eq_of_mem_Ioo i ht₁ h12 with hff | hfg
    · exact (N.injective_f i hff).symm
    · exact False.elim (N.internally_disjoint_gf i i t₁ ht₁ ⟨t₂, hfg⟩)

theorem e_int_isLink [T2Space S] (N : Net S) {J : Drawing S} (hJ : N.IsSeamGraphFor J)
    (i : Fin N.r) :
    J.toGraph.IsLink (N.e_int i) (N.φ (N.f i 0)) (N.φ (N.f i 1)) := by
  refine (Drawing.eq_edge_of_injOn_Ioo J (N.c_int i) ?_ ?_ ?_ ?_).2
  · rw [hJ.2.2]
    exact ⟨i, Or.inl rfl⟩
  · rw [hJ.2.2]
    exact ⟨i, Or.inr rfl⟩
  · intro t ht
    rw [hJ.2.1, hJ.2.2]
    exact ⟨⟨N.f i t, N.range_f_subset_bd i ⟨t, rfl⟩, rfl⟩, N.notMem_seamV_of_mem_Ioo i ht⟩
  · intro t₁ ht₁ t₂ _ h12
    rcases N.eq_f_or_g_of_φ_eq_of_mem_Ioo i ht₁ h12 with hff | hfg
    · exact (N.injective_f i hff).symm
    · exact False.elim (N.internally_disjoint_gf i i t₁ ht₁ ⟨t₂, hfg⟩)

theorem tilde_e_int [T2Space S] (N : Net S) {J : Drawing S} (hJ : N.IsSeamGraphFor J)
    (i : Fin N.r) :
    tilde (N.e_int i) = {N.φ (N.f i 0), N.φ (N.f i 1)} := by
  rw [tilde_eq_closure_inter_V J (N.e_int_mem_E hJ i)]
  have hlink := N.e_int_isLink hJ i
  unfold Drawing.toGraph at hlink
  exact hlink.2.2.2

theorem e_int_injective (N : Net S) : Function.Injective N.e_int := by
  intro i j hij
  let t₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have ht₀ : t₀ ∈ Ioo (0 : unitInterval) 1 := by
    constructor <;> rw [← Subtype.coe_lt_coe] <;> norm_num [t₀]
  have hmem : N.c_int i t₀ ∈ N.e_int j := hij ▸ ⟨t₀, ht₀, rfl⟩
  rcases hmem with ⟨s, _, hs_eq⟩
  by_contra hne
  rcases N.eq_f_or_g_of_φ_eq_of_mem_Ioo i ht₀ hs_eq.symm with hff | hfg
  · exact N.internally_disjoint_ff i j hne t₀ ht₀ ⟨s, hff⟩
  · exact N.internally_disjoint_gf i j t₀ ht₀ ⟨s, hfg⟩

theorem disjoint_e_int_bd (hS : IsSurface S) (N : Net S) (i : Fin N.r) :
    Disjoint (N.e_int i) (bd S) := by
  rw [Set.disjoint_left]
  rintro _ ⟨t, ht, rfl⟩ hbd
  exact N.notMem_bd_of_mem_Ioo hS i ht hbd

theorem seamGraph_edges_eq (hS : IsSurface S) (N : Net S) {J : Drawing S}
    (hJ : N.IsSeamGraphFor J) :
    J.E = range N.e_int ∪ arcComponentsIn (bd S \ J.V) ∧
      Disjoint (range N.e_int) (arcComponentsIn (bd S \ J.V)) := by
  have : T2Space S := hS.2.1
  let A : Set S := (J.U \ J.V) \ bd S
  let B : Set S := bd S \ J.V
  have hA_eq : A = ⋃ i : Fin N.r, N.e_int i := by
    ext p
    simp only [A, e_int, c_int, ContinuousMap.coe_mk, Function.comp_apply, Set.mem_sdiff,
      mem_iUnion, mem_image]
    constructor
    · rintro ⟨⟨hpU, hpV⟩, hpbd⟩
      rw [hJ.2.1] at hpU
      rw [hJ.2.2] at hpV
      obtain ⟨x, hxbd, rfl⟩ := hpU
      obtain ⟨i, w, hw, hφw, -, -⟩ :=
        N.exists_mem_Ioo_of_mem_bd_of_notMem_bd_of_notMem_seamV hxbd hpbd hpV
      exact ⟨i, w, hw, hφw⟩
    · rintro ⟨i, t, ht, rfl⟩
      rw [hJ.2.1, hJ.2.2]
      exact ⟨⟨⟨N.f i t, N.range_f_subset_bd i ⟨t, rfl⟩, rfl⟩,
        N.notMem_seamV_of_mem_Ioo i ht⟩, N.notMem_bd_of_mem_Ioo hS i ht⟩
  let U₁ : Set S := ⋃ i : Fin N.r, range (N.c_int i)
  have hU₁_closed : IsClosed U₁ :=
    isClosed_iUnion_of_finite fun i => (isCompact_range (N.c_int i).continuous).isClosed
  have hA_sub_U₁ : A ⊆ U₁ := by
    rw [hA_eq]
    exact iUnion_mono fun i => image_subset_range _ _
  have hUV_eq : J.U \ J.V = A ∪ B := by
    ext p
    simp only [A, B, Set.mem_sdiff, mem_union]
    have hbd_sub : bd S ⊆ J.U := hJ.2.1 ▸ N.bd_subset_seamU
    by_cases hpbd : p ∈ bd S
    · exact ⟨fun ⟨_, hpV⟩ => Or.inr ⟨hpbd, hpV⟩,
        by rintro (⟨⟨_, hpV⟩, _⟩ | ⟨_, hpV⟩) <;> exact ⟨hbd_sub hpbd, hpV⟩⟩
    · constructor
      · intro hp
        exact Or.inl ⟨hp, hpbd⟩
      · rintro (⟨hp, _⟩ | ⟨hpbd', _⟩)
        · exact hp
        · exact False.elim (hpbd hpbd')
  have hAB_disj : ∀ x ∈ A ∪ B, x ∈ U₁ → x ∉ bd S := by
    intro x hx hu₁ hxbd
    rw [mem_iUnion] at hu₁
    rcases hu₁ with ⟨i, t, rfl⟩
    rcases unitInterval_eq_zero_or_one_or_mem_Ioo t with rfl | rfl | ht
    · rw [← hUV_eq] at hx
      exact hx.2 (hJ.2.2 ▸ ⟨i, Or.inl rfl⟩)
    · rw [← hUV_eq] at hx
      exact hx.2 (hJ.2.2 ▸ ⟨i, Or.inr rfl⟩)
    · exact N.notMem_bd_of_mem_Ioo hS i ht hxbd
  have harc_union : J.E = arcComponentsIn A ∪ arcComponentsIn B := by
    change arcComponentsIn (J.U \ J.V) = _
    rw [hUV_eq]
    exact GM11.arcComponentsIn_union hU₁_closed (isClosed_bd S) hA_sub_U₁ sdiff_subset hAB_disj
  have harc_A : arcComponentsIn A = range N.e_int := by
    ext E
    simp only [mem_range]
    constructor
    · intro hE
      have hEJ : E ∈ J.E := harc_union ▸ Or.inl hE
      obtain ⟨p, hpE⟩ := hE.1
      have hpA : p ∈ A := hE.2.1 hpE
      rw [hA_eq, mem_iUnion] at hpA
      obtain ⟨i, hpi⟩ := hpA
      exact ⟨i, J.edge_eq_of_mem (N.e_int_mem_E hJ i) hEJ hpi hpE⟩
    · rintro ⟨i, rfl⟩
      rcases harc_union ▸ N.e_int_mem_E hJ i with hEA | hEB
      · exact hEA
      · obtain ⟨p, hp⟩ := hEB.1
        have hpA : p ∈ A := by
          rw [hA_eq, mem_iUnion]
          exact ⟨i, hp⟩
        exact False.elim (hpA.2 (hEB.2.1 hp).1)
  have hdisj_arc : Disjoint (range N.e_int) (arcComponentsIn B) := by
    rw [← harc_A, Set.disjoint_left]
    intro E hEA hEB
    obtain ⟨p, hp⟩ := hEA.1
    exact (hEA.2.1 hp).2 (hEB.2.1 hp).1
  exact ⟨harc_A ▸ harc_union, hdisj_arc⟩

/-! ## 3. Boundary vertices of a seam graph have valency at least 3 -/

/-- On `Circle`, for any finite subset `V` and `v ∈ V`, `v ∈ closure (nextSegment V v)`. -/
private theorem mem_closure_nextSegment {V : Set Circle} (hV : V.Finite) {v : Circle}
    (hv : v ∈ V) : v ∈ closure (nextSegment V v) := by
  obtain ⟨L, hL0, hL2pi, hseg⟩ : ∃ L : ℝ, 0 < L ∧ L ≤ 2 * Real.pi ∧
      nextSegment V v = arcOfLength v L := by
    rcases (V \ {v}).eq_empty_or_nonempty with hemp | hne
    · have hV_eq : V = {v} := Subset.antisymm (sdiff_eq_empty.mp hemp) (singleton_subset_iff.mpr hv)
      refine ⟨2 * Real.pi, Real.two_pi_pos, le_rfl, ?_⟩
      rw [hV_eq, nextSegment_singleton]
      ext z
      simp only [mem_compl_iff, mem_singleton_iff, arcOfLength, mem_ofPred_eq]
      exact ⟨fun h => ⟨Circle.angleDiff_pos (Ne.symm h), Circle.angleDiff_lt_two_pi v z⟩,
        fun ⟨hpos, _⟩ h => by subst h; simp [Circle.angleDiff] at hpos⟩
    · obtain ⟨v_next, hv_next, hmin⟩ := exists_min_on_finite hV.sdiff hne (Circle.angleDiff v)
      have hne_v : v ≠ v_next := Ne.symm hv_next.2
      refine ⟨v.angleDiff v_next, Circle.angleDiff_pos hne_v,
        (Circle.angleDiff_lt_two_pi v v_next).le, ?_⟩
      rw [nextSegment_eq_circleOpenArc_of_min hv_next hmin]
      ext z
      rw [mem_circleOpenArc_iff_angleDiff hne_v]
      rfl
  rw [hseg, _root_.mem_closure_iff]
  intro U hU hvU
  let γ : ℝ → Circle := fun t => Circle.exp (L * t) * v
  have hγ_cont : Continuous γ :=
    (Circle.exp.continuous.comp (continuous_const.mul continuous_id)).mul continuous_const
  have hγ0 : γ 0 = v := by simp [γ]
  have hpre : IsOpen (γ ⁻¹' U) := hU.preimage hγ_cont
  have h0_mem : (0 : ℝ) ∈ γ ⁻¹' U := by simp [hγ0, hvU]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre 0 h0_mem
  let t₀ : ℝ := min (ε / 2) (1 / 2)
  have ht₀_pos : 0 < t₀ := lt_min (half_pos hε) (by norm_num)
  have ht₀_lt1 : t₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have ht₀_ball : t₀ ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  refine ⟨γ t₀, hball ht₀_ball, ?_⟩
  have ht0 : 0 < L * t₀ := mul_pos hL0 ht₀_pos
  have htL : L * t₀ < L := by nlinarith
  have ht2pi : L * t₀ < 2 * Real.pi := htL.trans_le hL2pi
  simp only [arcOfLength, mem_ofPred_eq, γ, angleDiff_exp_mul ht0 ht2pi]
  exact ⟨ht0, htL⟩

/-- On `Circle`, for any finite subset `V` and `v ∈ V`, `v ∈ closure (prevSegment V v)`. -/
private theorem mem_closure_prevSegment {V : Set Circle} (hV : V.Finite) {v : Circle}
    (hv : v ∈ V) : v ∈ closure (prevSegment V v) := by
  obtain ⟨L, hL0, hL2pi, hseg⟩ : ∃ L : ℝ, 0 < L ∧ L ≤ 2 * Real.pi ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, Circle.exp (-(L * t)) * v ∈ prevSegment V v := by
    rcases (V \ {v}).eq_empty_or_nonempty with hemp | hne
    · have hV_eq : V = {v} := Subset.antisymm (sdiff_eq_empty.mp hemp) (singleton_subset_iff.mpr hv)
      refine ⟨Real.pi, Real.pi_pos, by linarith [Real.pi_pos], fun t ht => ?_⟩
      rw [hV_eq, prevSegment_singleton, mem_compl_iff, mem_singleton_iff]
      intro h
      have h1 : Circle.exp (-(Real.pi * t)) = Circle.exp 0 := by
        rw [Circle.exp_zero, ← mul_left_inj v, one_mul]
        exact h
      have hinj := Circle.exp_injOn_Ioc (a := -Real.pi) (b := Real.pi) (by linarith [Real.pi_pos])
      have ht_mem : -(Real.pi * t) ∈ Ioc (-Real.pi) Real.pi :=
        ⟨by nlinarith [ht.2, Real.pi_pos], by nlinarith [ht.1, Real.pi_pos]⟩
      have h0_mem : (0 : ℝ) ∈ Ioc (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
      have heq := hinj ht_mem h0_mem h1
      nlinarith [ht.1, Real.pi_pos]
    · obtain ⟨v_prev, hv_prev, hmax⟩ := exists_max_on_finite hV.sdiff hne (Circle.angleDiff v)
      have hvv' : v_prev ≠ v := hv_prev.2
      let L := v_prev.angleDiff v
      have hL0 : 0 < L := Circle.angleDiff_pos hvv'
      have hL2pi : L < 2 * Real.pi := Circle.angleDiff_lt_two_pi v_prev v
      refine ⟨L, hL0, hL2pi.le, fun t ht => ?_⟩
      rw [prevSegment_eq_nextSegment_of_max hv hv_prev hmax]
      let z := Circle.exp (-(L * t)) * v
      have hz_eq : z = Circle.exp (L * (1 - t)) * v_prev := by
        dsimp [z, L]
        have hexp := Circle.exp_angleDiff_mul (x := v_prev) (y := v)
        calc
          Circle.exp (-(v_prev.angleDiff v * t)) * v
            = Circle.exp (-(v_prev.angleDiff v * t)) *
                (Circle.exp (v_prev.angleDiff v) * v_prev) := by rw [hexp]
          _ = (Circle.exp (-(v_prev.angleDiff v * t)) *
                Circle.exp (v_prev.angleDiff v)) * v_prev := by rw [mul_assoc]
          _ = Circle.exp (v_prev.angleDiff v * (1 - t)) * v_prev := by
              rw [← Circle.exp_add]
              congr 2
              ring
      change z ∈ nextSegment V v_prev
      rw [hz_eq]
      have ht1_pos : 0 < L * (1 - t) := mul_pos hL0 (sub_pos.mpr ht.2)
      have ht1_lt : L * (1 - t) < L := by nlinarith [ht.1]
      have ht1_2pi : L * (1 - t) < 2 * Real.pi := ht1_lt.trans hL2pi
      have hang := angleDiff_exp_mul (v := v_prev) ht1_pos ht1_2pi
      refine ⟨?_, fun w hw => ?_⟩
      · intro h
        have hpos := ht1_pos
        rw [← hang, h] at hpos
        simp [Circle.angleDiff] at hpos
      · rcases eq_or_ne w v with rfl | hwv
        · rw [hang]
          exact ht1_lt
        · have hw_mem : w ∈ V \ {v} := ⟨hw.1, hwv⟩
          have hle_w := hmax w hw_mem
          have hlt_w : v.angleDiff w < v.angleDiff v_prev :=
            lt_of_le_of_ne hle_w ((circleCoordFrom v).injective.ne hw.2)
          have hsum_vv' := Circle.angleDiff_add_angleDiff hvv'
          have hsum_wv := Circle.angleDiff_add_angleDiff hwv
          have hw_pos := Circle.angleDiff_pos hwv.symm
          have hvp_pos := Circle.angleDiff_pos hvv'.symm
          have hzp_pos : 0 < v_prev.angleDiff (Circle.exp (L * (1 - t)) * v_prev) := by
            rw [hang]; exact ht1_pos
          have heq_w := angleDiff_eq_of_angleDiff (x := v) (a := v_prev) (b := w)
          have hL_lt : L < v_prev.angleDiff w := by
            dsimp [L] at *
            grind [-Circle.angleDiff]
          rw [hang]
          exact ht1_lt.trans hL_lt
  rw [_root_.mem_closure_iff]
  intro U hU hvU
  let γ : ℝ → Circle := fun t => Circle.exp (-(L * t)) * v
  have hγ_cont : Continuous γ :=
    (Circle.exp.continuous.comp (continuous_neg.comp (continuous_const.mul continuous_id))).mul
      continuous_const
  have hγ0 : γ 0 = v := by simp [γ]
  have hpre : IsOpen (γ ⁻¹' U) := hU.preimage hγ_cont
  have h0_mem : (0 : ℝ) ∈ γ ⁻¹' U := by simp [hγ0, hvU]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre 0 h0_mem
  let t₀ : ℝ := min (ε / 2) (1 / 2)
  have ht₀_pos : 0 < t₀ := lt_min (half_pos hε) (by norm_num)
  have ht₀_lt1 : t₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have ht₀_ball : t₀ ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  exact ⟨γ t₀, hball ht₀_ball, hseg t₀ ⟨ht₀_pos, ht₀_lt1⟩⟩

/-- Every boundary vertex `v ∈ J.V ∩ bd S` of a seam graph `J` for any net `N` has
`3 ≤ vertexValency J v`. -/
theorem three_le_vertexValency_of_mem_bd (hS : IsSurface S) (N : Net S) {J : Drawing S}
    (hJ : N.IsSeamGraphFor J) {v : S} (hvV : v ∈ J.V) (hv_bd : v ∈ bd S) :
    3 ≤ vertexValency J v := by
  have : T2Space S := hS.2.1
  let C : Set S := connectedComponentIn (bd S) v
  have hC_cuff : C ∈ cuffs S := ⟨v, hv_bd, rfl⟩
  have hvC : v ∈ C := mem_connectedComponentIn hv_bd
  obtain ⟨φ_C⟩ := (cuff_statement S hS).2.2 C hC_cuff
  let ι : Circle → S := Subtype.val ∘ φ_C
  have hι_cont : Continuous ι := continuous_subtypeVal.comp φ_C.continuous
  have hι_inj : Function.Injective ι := Subtype.val_injective.comp φ_C.injective
  let V_C : Set Circle := ι ⁻¹' J.V
  have hVC_fin : V_C.Finite := J.finite_V.preimage hι_inj.injOn
  let w₀ : Circle := φ_C.symm ⟨v, hvC⟩
  have hw₀_ι : ι w₀ = v := by simp [ι, w₀]
  have hw₀_VC : w₀ ∈ V_C := by
    rw [mem_preimage, hw₀_ι]
    exact hvV
  have hι_compl : ι '' (V_Cᶜ) = C \ J.V := by
    ext x
    simp only [V_C, ι, Function.comp_apply, mem_image, mem_compl_iff, mem_preimage, Set.mem_sdiff]
    exact ⟨by rintro ⟨z, hz, rfl⟩; exact ⟨(φ_C z).property, hz⟩,
      fun ⟨hxC, hxV⟩ => ⟨φ_C.symm ⟨x, hxC⟩, by simpa using hxV, by simp⟩⟩
  obtain ⟨g, hg_cont, hgi⟩ :=
    exists_inv_of_compactOn (isCompact_univ (X := Circle)) hι_cont.continuousOn hι_inj.injOn
  have harc_C : arcComponentsIn (C \ J.V) = image ι '' arcComponentsIn (V_Cᶜ) := by
    rw [← hι_compl]
    exact GM11.arcComponentsIn_image hι_cont.continuousOn
      (hg_cont.mono (image_mono (subset_univ _))) (fun z _ => hgi (mem_univ z))
  obtain ⟨harc_VC, _⟩ := arcComponentsIn_compl_circle hVC_fin ⟨w₀, hw₀_VC⟩
  have harc_C_sub_bd : arcComponentsIn (C \ J.V) ⊆ arcComponentsIn (bd S \ J.V) := by
    let 𝓐 : Set (Set S) := cuffs S \ {C}
    have h𝓐_fin : 𝓐.Finite := (cuff_statement S hS).2.1.subset sdiff_subset
    have hC_closed : IsClosed C := isClosed_of_mem_cuffs hS hC_cuff
    have h𝓐_closed : IsClosed (⋃₀ 𝓐) :=
      h𝓐_fin.isClosed_sUnion fun C' hC' => isClosed_of_mem_cuffs hS hC'.1
    have hdisj : Disjoint C (⋃₀ 𝓐) := by
      rw [Set.disjoint_left]
      rintro x hxC ⟨C', ⟨hC'cuff, hC'ne⟩, hxC'⟩
      exact Set.disjoint_left.mp (cuffs_disjoint hC_cuff hC'cuff (Ne.symm hC'ne)) hxC hxC'
    have hbd_eq : bd S \ J.V = (C \ J.V) ∪ ((⋃₀ 𝓐) \ J.V) := by
      have hunion : C ∪ ⋃₀ 𝓐 = bd S := by
        rw [← sUnion_insert, insert_sdiff_singleton, insert_eq_of_mem hC_cuff, sUnion_cuffs]
      rw [← union_sdiff_distrib, hunion]
    rw [hbd_eq, GM11.arcComponentsIn_union hC_closed h𝓐_closed sdiff_subset sdiff_subset
      (fun x _ hxC hx𝓐 => Set.disjoint_left.mp hdisj hxC hx𝓐)]
    exact subset_union_left
  have hseg_mem_E : ∀ w ∈ V_C, ι '' nextSegment V_C w ∈ J.E := by
    intro w hw
    rw [(N.seamGraph_edges_eq hS hJ).1]
    refine Or.inr (harc_C_sub_bd ?_)
    rw [harc_C, harc_VC]
    exact ⟨nextSegment V_C w, ⟨w, hw, rfl⟩, rfl⟩
  have hseg_sub_bd : ∀ w ∈ V_C, ι '' nextSegment V_C w ⊆ bd S := by
    rintro w _ _ ⟨z, _, rfl⟩
    exact sUnion_cuffs (S := S) ▸ ⟨C, hC_cuff, (φ_C z).property⟩
  -- Also obtain the interior seam edge `e_int i₀` incident with `v`.
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin N.r, N.φ (N.f i₀ 0) = v ∨ N.φ (N.f i₀ 1) = v := by
    have hv_seamV : v ∈ N.seamV := hJ.2.2 ▸ hvV
    exact hv_seamV
  let e₀ := N.e_int i₀
  have he₀_E : e₀ ∈ J.E := N.e_int_mem_E hJ i₀
  have hv_tilde_e₀ : v ∈ tilde e₀ := by
    rw [N.tilde_e_int hJ i₀]
    rcases hi₀ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hv_inc_e₀ : J.VertexIncident v e₀ :=
    (vertexIncident_iff_mem_tilde J hvV he₀_E).mpr hv_tilde_e₀
  have he₀_ne_seg : ∀ w ∈ V_C, e₀ ≠ ι '' nextSegment V_C w := by
    intro w hw h_eq
    obtain ⟨z, hz⟩ := nextSegment_nonempty hVC_fin hw
    have hmem : ι z ∈ e₀ := h_eq ▸ ⟨z, hz, rfl⟩
    exact Set.disjoint_left.mp (N.disjoint_e_int_bd hS i₀) hmem (hseg_sub_bd w hw ⟨z, hz, rfl⟩)
  let e₁ := ι '' nextSegment V_C w₀
  have he₁_E : e₁ ∈ J.E := hseg_mem_E w₀ hw₀_VC
  have hv_cl_e₁ : v ∈ closure e₁ := by
    rw [← hw₀_ι]
    exact image_closure_subset_closure_image hι_cont
      ⟨w₀, mem_closure_nextSegment hVC_fin hw₀_VC, rfl⟩
  have hv_inc_e₁ : J.VertexIncident v e₁ := ⟨hvV, Or.inl he₁_E, hv_cl_e₁⟩
  have hv_tilde_e₁ : v ∈ tilde e₁ := (vertexIncident_iff_mem_tilde J hvV he₁_E).mp hv_inc_e₁
  -- Split on whether `V_C \ {w₀}` is empty (`|C ∩ J.V| = 1`) or nonempty (`|C ∩ J.V| ≥ 2`).
  rcases (V_C \ {w₀}).eq_empty_or_nonempty with hemp | hne
  · -- `V_C = {w₀}`, so `e₁` is a loop edge (`(tilde e₁).ncard = 1`).
    have htilde_e₁_sub : tilde e₁ ⊆ {v} := by
      rw [tilde_eq_closure_inter_V J he₁_E]
      rintro x ⟨hxcl, hxV⟩
      have hxC : x ∈ C :=
        isClosed_of_mem_cuffs hS hC_cuff |>.closure_subset_iff.mpr
          (by rintro _ ⟨z, _, rfl⟩; exact (φ_C z).property) hxcl
      let z : Circle := φ_C.symm ⟨x, hxC⟩
      have hz_VC : z ∈ V_C := by
        rw [mem_preimage]
        simpa [ι, z] using hxV
      have hzw₀ : z = w₀ := by
        by_contra hne
        exact hemp.subset ⟨hz_VC, hne⟩
      have hx_eq : x = ι z := by simp [ι, z]
      rw [hx_eq, hzw₀, hw₀_ι]
      rfl
    have htilde_e₁_eq : tilde e₁ = {v} :=
      Subset.antisymm htilde_e₁_sub (singleton_subset_iff.mpr hv_tilde_e₁)
    have hncard_e₁ : (tilde e₁).ncard = 1 := by rw [htilde_e₁_eq, ncard_singleton]
    have h1_ge : 1 ≤ {e ∈ J.E | J.VertexIncident v e ∧ (tilde e).ncard = 1}.ncard := by
      have hsub1 : ({e₁} : Set (Set S)) ⊆
          {e ∈ J.E | J.VertexIncident v e ∧ (tilde e).ncard = 1} :=
        singleton_subset_iff.mpr ⟨he₁_E, hv_inc_e₁, hncard_e₁⟩
      have hle := ncard_le_ncard hsub1 (J.finite_edges.subset fun e he => he.1)
      rwa [ncard_singleton] at hle
    rcases ncard_tilde_of_mem_E J he₀_E with h2_e₀ | h1_e₀
    · have h2_ge : 1 ≤ {e ∈ J.E | J.VertexIncident v e ∧ (tilde e).ncard = 2}.ncard := by
        have hsub2 : ({e₀} : Set (Set S)) ⊆
            {e ∈ J.E | J.VertexIncident v e ∧ (tilde e).ncard = 2} :=
          singleton_subset_iff.mpr ⟨he₀_E, hv_inc_e₀, h2_e₀⟩
        have hle := ncard_le_ncard hsub2 (J.finite_edges.subset fun e he => he.1)
        rwa [ncard_singleton] at hle
      unfold vertexValency
      omega
    · have h1_ge2 : 2 ≤ {e ∈ J.E | J.VertexIncident v e ∧ (tilde e).ncard = 1}.ncard := by
        have hsub_pair : ({e₀, e₁} : Set (Set S)) ⊆
            {e ∈ J.E | J.VertexIncident v e ∧ (tilde e).ncard = 1} := by
          rintro e (rfl | rfl)
          · exact ⟨he₀_E, hv_inc_e₀, h1_e₀⟩
          · exact ⟨he₁_E, hv_inc_e₁, hncard_e₁⟩
        have hle := ncard_le_ncard hsub_pair (J.finite_edges.subset fun e he => he.1)
        rwa [ncard_pair (he₀_ne_seg w₀ hw₀_VC)] at hle
      unfold vertexValency
      omega
  · -- `(V_C \ {w₀}).Nonempty`, so `prevSegment V_C w₀ = nextSegment V_C w₁` for some `w₁ ≠ w₀`.
    obtain ⟨w₁, hw₁_prev, hmax⟩ := exists_max_on_finite hVC_fin.sdiff hne (Circle.angleDiff w₀)
    have hprev_eq := prevSegment_eq_nextSegment_of_max hw₀_VC hw₁_prev hmax
    have hw₁_VC : w₁ ∈ V_C := hw₁_prev.1
    have hw₁_ne : w₁ ≠ w₀ := hw₁_prev.2
    let e₂ := ι '' nextSegment V_C w₁
    have he₂_E : e₂ ∈ J.E := hseg_mem_E w₁ hw₁_VC
    have hv_cl_e₂ : v ∈ closure e₂ := by
      dsimp only [e₂]
      rw [← hw₀_ι, ← hprev_eq]
      exact image_closure_subset_closure_image hι_cont
        ⟨w₀, mem_closure_prevSegment hVC_fin hw₀_VC, rfl⟩
    have hv_inc_e₂ : J.VertexIncident v e₂ := ⟨hvV, Or.inl he₂_E, hv_cl_e₂⟩
    have he₁_ne_e₂ : e₁ ≠ e₂ := by
      intro h_eq
      obtain ⟨z, hz₁⟩ := nextSegment_nonempty hVC_fin hw₀_VC
      have hz₂_img : ι z ∈ e₂ := h_eq ▸ ⟨z, hz₁, rfl⟩
      rcases hz₂_img with ⟨z', hz', hι_eq⟩
      have hzz' : z = z' := hι_inj hι_eq.symm
      subst hzz'
      have hz_compl : z ∈ V_Cᶜ := nextSegment_subset_compl hz₁
      obtain ⟨_, _, huniq⟩ := exists_unique_nextSegment_of_mem_compl hVC_fin ⟨w₀, hw₀_VC⟩ hz_compl
      exact hw₁_ne (huniq w₁ ⟨hw₁_VC, hz'⟩ |>.trans (huniq w₀ ⟨hw₀_VC, hz₁⟩).symm)
    -- `e₀`, `e₁`, `e₂` are three pairwise distinct edges in `J.E` incident with `v`.
    have he₀_ne_e₁ : e₀ ≠ e₁ := he₀_ne_seg w₀ hw₀_VC
    have he₀_ne_e₂ : e₀ ≠ e₂ := he₀_ne_seg w₁ hw₁_VC
    let S₂ := {e ∈ J.E | J.VertexIncident v e ∧ (tilde e).ncard = 2}
    let S₁ := {e ∈ J.E | J.VertexIncident v e ∧ (tilde e).ncard = 1}
    have hS₂_fin : S₂.Finite := J.finite_edges.subset fun e he => he.1
    have hS₁_fin : S₁.Finite := J.finite_edges.subset fun e he => he.1
    have hdisj_S : Disjoint S₂ S₁ := by
      rw [Set.disjoint_left]
      intro e he₂ he₁
      exact absurd (he₂.2.2.symm.trans he₁.2.2) (by decide)
    have hsub_three : ({e₀, e₁, e₂} : Set (Set S)) ⊆ S₂ ∪ S₁ := by
      rintro e (rfl | rfl | rfl)
      · rcases ncard_tilde_of_mem_E J he₀_E with h2 | h1
        · exact Or.inl ⟨he₀_E, hv_inc_e₀, h2⟩
        · exact Or.inr ⟨he₀_E, hv_inc_e₀, h1⟩
      · rcases ncard_tilde_of_mem_E J he₁_E with h2 | h1
        · exact Or.inl ⟨he₁_E, hv_inc_e₁, h2⟩
        · exact Or.inr ⟨he₁_E, hv_inc_e₁, h1⟩
      · rcases ncard_tilde_of_mem_E J he₂_E with h2 | h1
        · exact Or.inl ⟨he₂_E, hv_inc_e₂, h2⟩
        · exact Or.inr ⟨he₂_E, hv_inc_e₂, h1⟩
    have h3_le : 3 ≤ (S₂ ∪ S₁).ncard := by
      have hcard3 : ({e₀, e₁, e₂} : Set (Set S)).ncard = 3 := by
        rw [ncard_insert_of_notMem, ncard_pair he₁_ne_e₂]
        simp [he₀_ne_e₁, he₀_ne_e₂]
      rw [← hcard3]
      exact ncard_le_ncard hsub_three (hS₂_fin.union hS₁_fin)
    rw [ncard_union_eq hdisj_S hS₂_fin hS₁_fin] at h3_le
    unfold vertexValency
    change S₂.ncard + 2 * S₁.ncard ≥ 3
    omega

/-! ## 4. Interior vertex valency lower bound and boundary O-arc structure -/

/-- Any point `x ∈ bd N.D` with `N.φ x ∉ bd S` lies on `range (N.f i) ∪ range (N.g i)` for some
`i : Fin N.r`. -/
theorem mem_pasted_of_mem_bd_of_notMem_bd [T2Space S] (N : Net S)
    {x : N.D} (hx_bd : x ∈ bd N.D) (hx_not_bdS : N.φ x ∉ bd S) :
    x ∈ ⋃ i : Fin N.r, (range (N.f i) ∪ range (N.g i)) := by
  by_cases hxV : N.φ x ∈ N.seamV
  · have h := N.preimage_seamV_subset_endpoints hxV
    simp only [mem_iUnion, mem_insert_iff, mem_singleton_iff] at h
    rcases h with ⟨i, rfl | rfl | rfl | rfl⟩
    · exact mem_iUnion.mpr ⟨i, Or.inl ⟨0, rfl⟩⟩
    · exact mem_iUnion.mpr ⟨i, Or.inl ⟨1, rfl⟩⟩
    · exact mem_iUnion.mpr ⟨i, Or.inr ⟨0, rfl⟩⟩
    · exact mem_iUnion.mpr ⟨i, Or.inr ⟨1, rfl⟩⟩
  · obtain ⟨i, w, _, _, hfib, _⟩ :=
      N.exists_mem_Ioo_of_mem_bd_of_notMem_bd_of_notMem_seamV hx_bd hx_not_bdS hxV
    have hx_pair : x ∈ ({N.f i w, N.g i w} : Set N.D) := hfib ▸ rfl
    rcases hx_pair with rfl | rfl
    · exact mem_iUnion.mpr ⟨i, Or.inl ⟨w, rfl⟩⟩
    · exact mem_iUnion.mpr ⟨i, Or.inr ⟨w, rfl⟩⟩

/-- Every point of `bd N.D` lies either on one of the pasted boundary arcs `range (N.f i)`,
`range (N.g i)` (`i : Fin N.r`) or in `bd N.D ∩ N.φ ⁻¹' (bd S)`. -/
theorem bd_subset_pasted_union_preimage_bd [T2Space S] (N : Net S) :
    bd N.D ⊆ (⋃ i : Fin N.r, (range (N.f i) ∪ range (N.g i))) ∪ (bd N.D ∩ N.φ ⁻¹' (bd S)) := by
  intro x hx
  by_cases hx_bdS : N.φ x ∈ bd S
  · exact Or.inr ⟨hx, hx_bdS⟩
  · exact Or.inl (N.mem_pasted_of_mem_bd_of_notMem_bd hx hx_bdS)

/-- For an injective curve `c : Curve N.D` in `bd N.D`, its open interior `c '' Ioo 0 1` is one of
the two connected components `B₁, B₂` of `bd N.D \ {c 0, c 1}`, and `range c` is the closure
`Bᵢ ∪ {c 0, c 1}` of that component. -/
theorem curve_image_Ioo_eq_component (N : Net S) {c : Curve N.D}
    (hc_inj : Function.Injective c) (hc_bd : range c ⊆ bd N.D)
    {B₁ B₂ : Set N.D}
    (hcomp : componentsIn (bd N.D \ {c 0, c 1}) = {B₁, B₂}) :
    (c '' Ioo (0 : unitInterval) 1 = B₁ ∧ range c = B₁ ∪ {c 0, c 1}) ∨
      (c '' Ioo (0 : unitInterval) 1 = B₂ ∧ range c = B₂ ∪ {c 0, c 1}) := by
  have : CompactSpace N.D := N.isSurface_D.1
  have : T2Space N.D := N.isSurface_D.2.1
  have hc0_bd : c 0 ∈ bd N.D := hc_bd ⟨0, rfl⟩
  have hc1_bd : c 1 ∈ bd N.D := hc_bd ⟨1, rfl⟩
  have hc01_ne : c 0 ≠ c 1 := fun h => zero_ne_one (hc_inj h)
  obtain ⟨B₁', B₂', hcomp', _, _, hline₁', hline₂'⟩ :=
    oArc_components_diff_pair N.isOArc_bd_D hc0_bd hc1_bd hc01_ne
  let t₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have ht₀ : t₀ ∈ Ioo (0 : unitInterval) 1 := by
    constructor <;> rw [← Subtype.coe_lt_coe] <;> norm_num [t₀]
  have hIoo_conn : IsPreconnected (c '' Ioo (0 : unitInterval) 1) :=
    isPreconnected_Ioo.image c c.continuous.continuousOn
  have hIoo_sub : c '' Ioo (0 : unitInterval) 1 ⊆ bd N.D \ {c 0, c 1} := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨hc_bd ⟨s, rfl⟩, ?_⟩
    rintro (h0 | h1)
    · exact hs.1.ne (hc_inj h0).symm
    · exact hs.2.ne (hc_inj (mem_singleton_iff.mp h1))
  let B := connectedComponentIn (bd N.D \ {c 0, c 1}) (c t₀)
  have hB_mem : B ∈ componentsIn (bd N.D \ {c 0, c 1}) :=
    ⟨c t₀, hIoo_sub ⟨t₀, ht₀, rfl⟩, rfl⟩
  have hB_line : IsLineWithEnds (B ∪ {c 0, c 1}) (c 0) (c 1) := by
    have hB_mem' : B ∈ ({B₁', B₂'} : Set (Set N.D)) := hcomp' ▸ hB_mem
    rcases hB_mem' with rfl | rfl
    · exact hline₁'
    · exact hline₂'
  have hIoo_sub_B : c '' Ioo (0 : unitInterval) 1 ⊆ B :=
    hIoo_conn.subset_connectedComponentIn ⟨t₀, ht₀, rfl⟩ hIoo_sub
  have hrange_sub : range c ⊆ B ∪ {c 0, c 1} := by
    rintro _ ⟨s, rfl⟩
    rcases unitInterval_eq_zero_or_one_or_mem_Ioo s with rfl | rfl | hs
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (hIoo_sub_B ⟨s, hs, rfl⟩)
  have hrange_eq : range c = B ∪ {c 0, c 1} :=
    hB_line.eq_of_subset (isPreconnected_range c.continuous) hrange_sub ⟨0, rfl⟩ ⟨1, rfl⟩
  have hB_sub_Ioo : B ⊆ c '' Ioo (0 : unitInterval) 1 := by
    intro y hy
    have hy_diff : y ∈ bd N.D \ {c 0, c 1} := connectedComponentIn_subset _ _ hy
    have hy_range : y ∈ range c := hrange_eq ▸ Or.inl hy
    rcases hy_range with ⟨s, rfl⟩
    rcases unitInterval_eq_zero_or_one_or_mem_Ioo s with rfl | rfl | hs
    · exact False.elim (hy_diff.2 (Or.inl rfl))
    · exact False.elim (hy_diff.2 (Or.inr rfl))
    · exact ⟨s, hs, rfl⟩
  have hIoo_eq : c '' Ioo (0 : unitInterval) 1 = B :=
    Subset.antisymm hIoo_sub_B hB_sub_Ioo
  rw [hcomp] at hB_mem
  rcases hB_mem with rfl | rfl
  · exact Or.inl ⟨hIoo_eq, hrange_eq⟩
  · exact Or.inr ⟨hIoo_eq, hrange_eq⟩

/-- If `IsLineWithEnds (B ∪ {s, t}) s t` in a `T2Space`, then `B ∪ {s, t}` is closed and both `s`
and `t` lie in `closure B`. -/
theorem mem_closure_of_isLineWithEnds {X : Type*} [TopologicalSpace X] [T2Space X]
    {B : Set X} {s t : X} (hline : IsLineWithEnds (B ∪ {s, t}) s t) :
    IsClosed (B ∪ {s, t}) ∧ s ∈ closure B ∧ t ∈ closure B := by
  obtain ⟨f, hf0, hf1⟩ := hline
  let γ : unitInterval → X := fun u => (f u).val
  have hγ : Continuous γ := continuous_subtypeVal.comp f.continuous
  have hγ_inj : Function.Injective γ := fun u v h => f.injective (Subtype.ext h)
  have hrange : range γ = B ∪ {s, t} := by
    ext x
    simp only [mem_range, γ]
    exact ⟨fun ⟨u, hu⟩ => hu ▸ (f u).property, fun hx => ⟨f.symm ⟨x, hx⟩, by simp⟩⟩
  have hcl : IsClosed (B ∪ {s, t}) := hrange ▸ (isCompact_range hγ).isClosed
  have hIoo_B : ∀ u ∈ Ioo (0 : unitInterval) 1, γ u ∈ B := by
    intro u hu
    rcases (f u).property with hB | hst
    · exact hB
    · rcases hst with hs | ht
      · exact False.elim (hu.1.ne (hγ_inj (hs.trans hf0.symm)).symm)
      · exact False.elim (hu.2.ne (hγ_inj ((mem_singleton_iff.mp ht).trans hf1.symm)))
  have hcl_end : ∀ u₀ : unitInterval, γ u₀ ∈ closure B := by
    intro u₀
    have hu₀_cl : u₀ ∈ closure (Ioo (0 : unitInterval) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact ⟨Subtype.coe_le_coe.mp u₀.property.1, Subtype.coe_le_coe.mp u₀.property.2⟩
    exact closure_mono (image_subset_iff.mpr hIoo_B)
      (image_closure_subset_closure_image hγ ⟨u₀, hu₀_cl, rfl⟩)
  exact ⟨hcl, hf0 ▸ hcl_end 0, hf1 ▸ hcl_end 1⟩

/-- A single injective curve `c₀ : Curve N.D` in `bd N.D` and a closed set `K` missing an endpoint
`x ∈ {c₀ 0, c₀ 1}` cannot together cover `bd N.D`. -/
theorem not_bd_subset_range_union_closed (N : Net S) {c₀ : Curve N.D}
    (hc₀_inj : Function.Injective c₀) (hc₀_bd : range c₀ ⊆ bd N.D)
    {K : Set N.D} (hK : IsClosed K) {x : N.D} (hx : x = c₀ 0 ∨ x = c₀ 1) (hxK : x ∉ K) :
    ¬ (bd N.D ⊆ range c₀ ∪ K) := by
  have : CompactSpace N.D := N.isSurface_D.1
  have : T2Space N.D := N.isSurface_D.2.1
  have hc0_bd : c₀ 0 ∈ bd N.D := hc₀_bd ⟨0, rfl⟩
  have hc1_bd : c₀ 1 ∈ bd N.D := hc₀_bd ⟨1, rfl⟩
  have hc01_ne : c₀ 0 ≠ c₀ 1 := fun h => zero_ne_one (hc₀_inj h)
  obtain ⟨B₁, B₂, hcomp, hdisj, hunion, hline₁, hline₂⟩ :=
    oArc_components_diff_pair N.isOArc_bd_D hc0_bd hc1_bd hc01_ne
  obtain ⟨_, hc0_cl₁, hc1_cl₁⟩ := mem_closure_of_isLineWithEnds hline₁
  obtain ⟨_, hc0_cl₂, hc1_cl₂⟩ := mem_closure_of_isLineWithEnds hline₂
  intro hcov
  rcases N.curve_image_Ioo_eq_component hc₀_inj hc₀_bd hcomp with ⟨_, hr₁⟩ | ⟨_, hr₂⟩
  · have hB₂_sub_K : B₂ ⊆ K := by
      intro y hy
      have hy_diff : y ∈ bd N.D \ {c₀ 0, c₀ 1} := hunion ▸ Or.inr hy
      rcases hcov hy_diff.1 with hy_c | hy_K
      · rw [hr₁] at hy_c
        rcases hy_c with hy_B₁ | hy_end
        · exact False.elim (hdisj.le_bot ⟨hy_B₁, hy⟩)
        · exact False.elim (hy_diff.2 hy_end)
      · exact hy_K
    have hcl_sub : closure B₂ ⊆ K := hK.closure_subset_iff.mpr hB₂_sub_K
    rcases hx with rfl | rfl
    · exact hxK (hcl_sub hc0_cl₂)
    · exact hxK (hcl_sub hc1_cl₂)
  · have hB₁_sub_K : B₁ ⊆ K := by
      intro y hy
      have hy_diff : y ∈ bd N.D \ {c₀ 0, c₀ 1} := hunion ▸ Or.inl hy
      rcases hcov hy_diff.1 with hy_c | hy_K
      · rw [hr₂] at hy_c
        rcases hy_c with hy_B₂ | hy_end
        · exact False.elim (hdisj.le_bot ⟨hy, hy_B₂⟩)
        · exact False.elim (hy_diff.2 hy_end)
      · exact hy_K
    have hcl_sub : closure B₁ ⊆ K := hK.closure_subset_iff.mpr hB₁_sub_K
    rcases hx with rfl | rfl
    · exact hxK (hcl_sub hc0_cl₁)
    · exact hxK (hcl_sub hc1_cl₁)

/-- Two internally disjoint injective curves `c₁, c₂ : Curve N.D` in `bd N.D` with the same
endpoints `c₁ 0 = c₂ 0` and `c₁ 1 = c₂ 1` cover all of `bd N.D`. -/
theorem range_union_eq_bd_of_same_ends (N : Net S) {c₁ c₂ : Curve N.D}
    (hc₁_inj : Function.Injective c₁) (hc₁_bd : range c₁ ⊆ bd N.D)
    (hc₂_inj : Function.Injective c₂) (hc₂_bd : range c₂ ⊆ bd N.D)
    (h0 : c₁ 0 = c₂ 0) (h1 : c₁ 1 = c₂ 1)
    (hdisj_Ioo : Disjoint (c₁ '' Ioo (0 : unitInterval) 1) (c₂ '' Ioo (0 : unitInterval) 1)) :
    range c₁ ∪ range c₂ = bd N.D := by
  have : CompactSpace N.D := N.isSurface_D.1
  have : T2Space N.D := N.isSurface_D.2.1
  have hc0_bd : c₁ 0 ∈ bd N.D := hc₁_bd ⟨0, rfl⟩
  have hc1_bd : c₁ 1 ∈ bd N.D := hc₁_bd ⟨1, rfl⟩
  have hc01_ne : c₁ 0 ≠ c₁ 1 := fun h => zero_ne_one (hc₁_inj h)
  obtain ⟨B₁, B₂, hcomp, hdisj, hunion, _, _⟩ :=
    oArc_components_diff_pair N.isOArc_bd_D hc0_bd hc1_bd hc01_ne
  have hcomp₂ : componentsIn (bd N.D \ {c₂ 0, c₂ 1}) = {B₁, B₂} := by
    rwa [← h0, ← h1]
  let t₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have ht₀ : t₀ ∈ Ioo (0 : unitInterval) 1 := by
    constructor <;> rw [← Subtype.coe_lt_coe] <;> norm_num [t₀]
  have h_nonempty : (c₁ '' Ioo (0 : unitInterval) 1).Nonempty := ⟨c₁ t₀, t₀, ht₀, rfl⟩
  rcases N.curve_image_Ioo_eq_component hc₁_inj hc₁_bd hcomp with ⟨hI₁, hr₁⟩ | ⟨hI₁, hr₁⟩ <;>
    rcases N.curve_image_Ioo_eq_component hc₂_inj hc₂_bd hcomp₂ with ⟨hI₂, hr₂⟩ | ⟨hI₂, hr₂⟩
  · exfalso
    rw [hI₁, hI₂, disjoint_self, bot_eq_empty] at hdisj_Ioo
    exact h_nonempty.ne_empty (hI₁.trans hdisj_Ioo)
  · apply Subset.antisymm (union_subset hc₁_bd hc₂_bd)
    intro x hx
    by_cases hx_end : x ∈ ({c₁ 0, c₁ 1} : Set N.D)
    · exact Or.inl (hr₁ ▸ Or.inr hx_end)
    · rcases hunion ▸ (show x ∈ bd N.D \ {c₁ 0, c₁ 1} from ⟨hx, hx_end⟩) with hx₁ | hx₂
      · exact Or.inl (hr₁ ▸ Or.inl hx₁)
      · exact Or.inr (hr₂ ▸ Or.inl hx₂)
  · apply Subset.antisymm (union_subset hc₁_bd hc₂_bd)
    intro x hx
    by_cases hx_end : x ∈ ({c₁ 0, c₁ 1} : Set N.D)
    · exact Or.inl (hr₁ ▸ Or.inr hx_end)
    · rcases hunion ▸ (show x ∈ bd N.D \ {c₁ 0, c₁ 1} from ⟨hx, hx_end⟩) with hx₁ | hx₂
      · exact Or.inr (hr₂ ▸ Or.inl hx₁)
      · exact Or.inl (hr₁ ▸ Or.inl hx₂)
  · exfalso
    rw [hI₁, hI₂, disjoint_self, bot_eq_empty] at hdisj_Ioo
    exact h_nonempty.ne_empty (hI₁.trans hdisj_Ioo)

/-- If two internally disjoint injective curves `c₁, c₂ : Curve N.D` in `bd N.D` share their start
endpoint `c₁ 0 = c₂ 0 = x` and have distinct end endpoints `c₁ 1 ≠ c₂ 1` (with `c₁ 1 ∉ range c₂`
and `c₂ 1 ∉ range c₁`), then `bd N.D \ {c₁ 1, c₂ 1}` splits into two components `B, B'` where
`B = (c₁ '' Ico 0 1) ∪ (c₂ '' Ico 0 1)` is open in `bd N.D` around `x`, and `B' ∪ {c₁ 1, c₂ 1}` is
a closed `I`-arc in `bd N.D` with ends `c₁ 1, c₂ 1`. -/
theorem two_curves_common_end_component (N : Net S) {c₁ c₂ : Curve N.D}
    (hc₁_inj : Function.Injective c₁) (hc₁_bd : range c₁ ⊆ bd N.D)
    (hc₂_inj : Function.Injective c₂) (hc₂_bd : range c₂ ⊆ bd N.D)
    (h0 : c₁ 0 = c₂ 0) (h1_ne : c₁ 1 ≠ c₂ 1)
    (hc₁1_not : c₁ 1 ∉ range c₂) (hc₂1_not : c₂ 1 ∉ range c₁) :
    ∃ B B' : Set N.D,
      Disjoint B B' ∧
      bd N.D \ {c₁ 1, c₂ 1} = B ∪ B' ∧
      B = (c₁ '' Ico (0 : unitInterval) 1) ∪ (c₂ '' Ico (0 : unitInterval) 1) ∧
      range c₁ ∪ range c₂ = B ∪ {c₁ 1, c₂ 1} ∧
      bd N.D \ ((c₁ '' Ico (0 : unitInterval) 1) ∪ (c₂ '' Ico (0 : unitInterval) 1)) =
        B' ∪ {c₁ 1, c₂ 1} ∧
      IsClosed (B' ∪ {c₁ 1, c₂ 1}) ∧
      IsLineWithEnds (B' ∪ {c₁ 1, c₂ 1}) (c₁ 1) (c₂ 1) := by
  have : CompactSpace N.D := N.isSurface_D.1
  have : T2Space N.D := N.isSurface_D.2.1
  have hc₁1_bd : c₁ 1 ∈ bd N.D := hc₁_bd ⟨1, rfl⟩
  have hc₂1_bd : c₂ 1 ∈ bd N.D := hc₂_bd ⟨1, rfl⟩
  obtain ⟨B₁, B₂, hcomp, hdisj, hunion, hline₁, hline₂⟩ :=
    oArc_components_diff_pair N.isOArc_bd_D hc₁1_bd hc₂1_bd h1_ne
  have hIco₁_sub : c₁ '' Ico (0 : unitInterval) 1 ⊆ bd N.D \ {c₁ 1, c₂ 1} := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨hc₁_bd ⟨s, rfl⟩, ?_⟩
    rintro (h1 | h2)
    · exact hs.2.ne (hc₁_inj h1)
    · exact hc₂1_not ⟨s, mem_singleton_iff.mp h2⟩
  have hIco₂_sub : c₂ '' Ico (0 : unitInterval) 1 ⊆ bd N.D \ {c₁ 1, c₂ 1} := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨hc₂_bd ⟨s, rfl⟩, ?_⟩
    rintro (h1 | h2)
    · exact hc₁1_not ⟨s, h1⟩
    · exact hs.2.ne (hc₂_inj (mem_singleton_iff.mp h2))
  have h0_Ico : (0 : unitInterval) ∈ Ico (0 : unitInterval) 1 :=
    ⟨le_rfl, Subtype.coe_lt_coe.mp zero_lt_one⟩
  have hx_diff : c₁ 0 ∈ bd N.D \ {c₁ 1, c₂ 1} := hIco₁_sub ⟨0, h0_Ico, rfl⟩
  let B := connectedComponentIn (bd N.D \ {c₁ 1, c₂ 1}) (c₁ 0)
  have hB_mem : B ∈ ({B₁, B₂} : Set (Set N.D)) := hcomp ▸ ⟨c₁ 0, hx_diff, rfl⟩
  have hIco₁_B : c₁ '' Ico (0 : unitInterval) 1 ⊆ B :=
    (isPreconnected_Ico.image c₁ c₁.continuous.continuousOn).subset_connectedComponentIn
      ⟨0, h0_Ico, rfl⟩ hIco₁_sub
  have hIco₂_B : c₂ '' Ico (0 : unitInterval) 1 ⊆ B :=
    (isPreconnected_Ico.image c₂ c₂.continuous.continuousOn).subset_connectedComponentIn
      (h0 ▸ ⟨0, h0_Ico, rfl⟩) hIco₂_sub
  have hrange_conn : IsPreconnected (range c₁ ∪ range c₂) :=
    (isPreconnected_range c₁.continuous).union' ⟨c₁ 0, ⟨0, rfl⟩, h0 ▸ ⟨0, rfl⟩⟩
      (isPreconnected_range c₂.continuous)
  have hrange_sub : range c₁ ∪ range c₂ ⊆ B ∪ {c₁ 1, c₂ 1} := by
    rintro y (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · rcases unitInterval_eq_zero_or_one_or_mem_Ioo s with rfl | rfl | hs
      · exact Or.inl (hIco₁_B ⟨0, h0_Ico, rfl⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (hIco₁_B ⟨s, ⟨hs.1.le, hs.2⟩, rfl⟩)
    · rcases unitInterval_eq_zero_or_one_or_mem_Ioo s with rfl | rfl | hs
      · exact Or.inl (hIco₂_B ⟨0, h0_Ico, rfl⟩)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (hIco₂_B ⟨s, ⟨hs.1.le, hs.2⟩, rfl⟩)
  have hhelper : ∀ {Ba Bb : Set N.D},
      Disjoint Ba Bb → bd N.D \ {c₁ 1, c₂ 1} = Ba ∪ Bb → B = Ba →
      IsLineWithEnds (Ba ∪ {c₁ 1, c₂ 1}) (c₁ 1) (c₂ 1) →
      IsLineWithEnds (Bb ∪ {c₁ 1, c₂ 1}) (c₁ 1) (c₂ 1) →
      Disjoint Ba Bb ∧
      bd N.D \ {c₁ 1, c₂ 1} = Ba ∪ Bb ∧
      Ba = (c₁ '' Ico (0 : unitInterval) 1) ∪ (c₂ '' Ico (0 : unitInterval) 1) ∧
      range c₁ ∪ range c₂ = Ba ∪ {c₁ 1, c₂ 1} ∧
      bd N.D \ ((c₁ '' Ico (0 : unitInterval) 1) ∪ (c₂ '' Ico (0 : unitInterval) 1)) =
        Bb ∪ {c₁ 1, c₂ 1} ∧
      IsClosed (Bb ∪ {c₁ 1, c₂ 1}) ∧
      IsLineWithEnds (Bb ∪ {c₁ 1, c₂ 1}) (c₁ 1) (c₂ 1) := by
    intro Ba Bb hd hu hBa hline_a hline_b
    subst hBa
    have hrange_eq : range c₁ ∪ range c₂ = B ∪ {c₁ 1, c₂ 1} :=
      hline_a.eq_of_subset hrange_conn hrange_sub (Or.inl ⟨1, rfl⟩) (Or.inr ⟨1, rfl⟩)
    have hB_eq : B = (c₁ '' Ico (0 : unitInterval) 1) ∪ (c₂ '' Ico (0 : unitInterval) 1) := by
      apply Subset.antisymm
      · intro y hyB
        have hy_diff : y ∈ bd N.D \ {c₁ 1, c₂ 1} := connectedComponentIn_subset _ _ hyB
        have hy_r : y ∈ range c₁ ∪ range c₂ := hrange_eq ▸ Or.inl hyB
        rcases hy_r with ⟨s, rfl⟩ | ⟨s, rfl⟩
        · rcases unitInterval_eq_zero_or_one_or_mem_Ioo s with rfl | rfl | hs
          · exact Or.inl ⟨0, h0_Ico, rfl⟩
          · exact False.elim (hy_diff.2 (Or.inl rfl))
          · exact Or.inl ⟨s, ⟨hs.1.le, hs.2⟩, rfl⟩
        · rcases unitInterval_eq_zero_or_one_or_mem_Ioo s with rfl | rfl | hs
          · exact Or.inr ⟨0, h0_Ico, rfl⟩
          · exact False.elim (hy_diff.2 (Or.inr rfl))
          · exact Or.inr ⟨s, ⟨hs.1.le, hs.2⟩, rfl⟩
      · exact union_subset hIco₁_B hIco₂_B
    have hdiff_eq : bd N.D \ ((c₁ '' Ico (0 : unitInterval) 1) ∪ (c₂ '' Ico (0 : unitInterval) 1)) =
        Bb ∪ {c₁ 1, c₂ 1} := by
      rw [← hB_eq]
      ext y
      constructor
      · rintro ⟨hy_bd, hy_not_B⟩
        by_cases hy_end : y ∈ ({c₁ 1, c₂ 1} : Set N.D)
        · exact Or.inr hy_end
        · have hy_u : y ∈ B ∪ Bb := hu ▸ ⟨hy_bd, hy_end⟩
          exact Or.inl (hy_u.resolve_left hy_not_B)
      · rintro (hy_Bb | hy_end)
        · have hy_diff : y ∈ bd N.D \ {c₁ 1, c₂ 1} := hu ▸ Or.inr hy_Bb
          exact ⟨hy_diff.1, fun hyB => hd.le_bot ⟨hyB, hy_Bb⟩⟩
        · refine ⟨?_, fun hyB => (connectedComponentIn_subset _ _ hyB).2 hy_end⟩
          rcases hy_end with rfl | h2
          · exact hc₁1_bd
          · exact (mem_singleton_iff.mp h2) ▸ hc₂1_bd
    exact ⟨hd, hu, hB_eq, hrange_eq, hdiff_eq, (mem_closure_of_isLineWithEnds hline_b).1, hline_b⟩
  rcases hB_mem with hB1 | hB2
  · exact ⟨B₁, B₂, hhelper hdisj hunion hB1 hline₁ hline₂⟩
  · have hB2' : B = B₂ := mem_singleton_iff.mp hB2
    exact ⟨B₂, B₁, hhelper hdisj.symm (union_comm B₁ B₂ ▸ hunion) hB2' hline₂ hline₁⟩

/-- Three pairwise internally disjoint injective curves `c₁, c₂, c₃ : Curve N.D` in `bd N.D` cannot
share a common start endpoint `c₁ 0 = c₂ 0 = c₃ 0`. -/
theorem not_three_curves_common_end (N : Net S) {c₁ c₂ c₃ : Curve N.D}
    (hc₁_inj : Function.Injective c₁) (hc₁_bd : range c₁ ⊆ bd N.D)
    (hc₂_inj : Function.Injective c₂) (hc₂_bd : range c₂ ⊆ bd N.D)
    (hc₃_bd : range c₃ ⊆ bd N.D)
    (h0_12 : c₁ 0 = c₂ 0) (h0_13 : c₁ 0 = c₃ 0)
    (hdisj_12 : ∀ t ∈ Ioo (0 : unitInterval) 1, c₁ t ∉ range c₂)
    (hdisj_21 : ∀ t ∈ Ioo (0 : unitInterval) 1, c₂ t ∉ range c₁)
    (hdisj_31 : ∀ t ∈ Ioo (0 : unitInterval) 1, c₃ t ∉ range c₁)
    (hdisj_32 : ∀ t ∈ Ioo (0 : unitInterval) 1, c₃ t ∉ range c₂) :
    False := by
  let t₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have ht₀ : t₀ ∈ Ioo (0 : unitInterval) 1 := by
    constructor <;> rw [← Subtype.coe_lt_coe] <;> norm_num [t₀]
  have hd_Ioo_12 : Disjoint (c₁ '' Ioo (0 : unitInterval) 1) (c₂ '' Ioo (0 : unitInterval) 1) := by
    rw [disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ ⟨s, _, hs⟩
    exact hdisj_12 t ht ⟨s, hs⟩
  by_cases h1 : c₁ 1 = c₂ 1
  · have hcov := N.range_union_eq_bd_of_same_ends hc₁_inj hc₁_bd hc₂_inj hc₂_bd h0_12 h1 hd_Ioo_12
    have hc₃_bd_t₀ : c₃ t₀ ∈ range c₁ ∪ range c₂ := hcov ▸ hc₃_bd ⟨t₀, rfl⟩
    rcases hc₃_bd_t₀ with h1_mem | h2_mem
    · exact hdisj_31 t₀ ht₀ h1_mem
    · exact hdisj_32 t₀ ht₀ h2_mem
  · have hc₁1_not : c₁ 1 ∉ range c₂ := by
      rintro ⟨s, hs⟩
      rcases unitInterval_eq_zero_or_one_or_mem_Ioo s with rfl | rfl | hs_Ioo
      · exact zero_ne_one (hc₁_inj (h0_12.trans hs))
      · exact h1 hs.symm
      · exact hdisj_21 s hs_Ioo ⟨1, hs.symm⟩
    have hc₂1_not : c₂ 1 ∉ range c₁ := by
      rintro ⟨s, hs⟩
      rcases unitInterval_eq_zero_or_one_or_mem_Ioo s with rfl | rfl | hs_Ioo
      · exact zero_ne_one (hc₂_inj (h0_12.symm.trans hs))
      · exact h1 hs
      · exact hdisj_12 s hs_Ioo ⟨1, hs.symm⟩
    obtain ⟨B, B', hdisj, _, hB_eq, _, hdiff_eq, hcl_B', _⟩ :=
      N.two_curves_common_end_component hc₁_inj hc₁_bd hc₂_inj hc₂_bd h0_12 h1 hc₁1_not hc₂1_not
    have hIoo₃_sub : c₃ '' Ioo (0 : unitInterval) 1 ⊆ B' ∪ {c₁ 1, c₂ 1} := by
      rw [← hdiff_eq]
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨hc₃_bd ⟨t, rfl⟩, ?_⟩
      rintro (⟨s, _, hs⟩ | ⟨s, _, hs⟩)
      · exact hdisj_31 t ht ⟨s, hs⟩
      · exact hdisj_32 t ht ⟨s, hs⟩
    have hcl_Ioo : (0 : unitInterval) ∈ closure (Ioo (0 : unitInterval) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact left_mem_Icc.mpr (Subtype.coe_le_coe.mp zero_le_one)
    have hc₃0_cl : c₃ 0 ∈ closure (c₃ '' Ioo (0 : unitInterval) 1) :=
      image_closure_subset_closure_image c₃.continuous ⟨0, hcl_Ioo, rfl⟩
    have hc₃0_B' : c₁ 0 ∈ B' ∪ {c₁ 1, c₂ 1} :=
      h0_13.symm ▸ hcl_B'.closure_subset_iff.mpr hIoo₃_sub hc₃0_cl
    have hc₁0_B : c₁ 0 ∈ B := by
      rw [hB_eq]
      exact Or.inl ⟨0, ⟨le_rfl, Subtype.coe_lt_coe.mp zero_lt_one⟩, rfl⟩
    rcases hc₃0_B' with hB' | (h1_eq | h2_eq)
    · exact hdisj.le_bot ⟨hc₁0_B, hB'⟩
    · exact zero_ne_one (hc₁_inj h1_eq)
    · exact hc₂1_not ⟨0, mem_singleton_iff.mp h2_eq⟩

/-- The set of indices `i : Fin N.r` such that `N.e_int i` has `v` as one of two distinct endpoints
(`(N.φ (N.f i 0) = v ∧ N.φ (N.f i 1) ≠ v) ∨ (N.φ (N.f i 0) ≠ v ∧ N.φ (N.f i 1) = v)`). -/
noncomputable def F₁ (N : Net S) (v : S) : Finset (Fin N.r) := by
  classical
  exact Finset.univ.filter fun i =>
    (N.φ (N.f i 0) = v ∧ N.φ (N.f i 1) ≠ v) ∨ (N.φ (N.f i 0) ≠ v ∧ N.φ (N.f i 1) = v)

/-- The set of indices `i : Fin N.r` such that `N.e_int i` is a loop at `v`
(`N.φ (N.f i 0) = v ∧ N.φ (N.f i 1) = v`). -/
noncomputable def F₂ (N : Net S) (v : S) : Finset (Fin N.r) := by
  classical
  exact Finset.univ.filter fun i => N.φ (N.f i 0) = v ∧ N.φ (N.f i 1) = v

theorem mem_F₁_iff (N : Net S) (v : S) (i : Fin N.r) :
    i ∈ N.F₁ v ↔
      (N.φ (N.f i 0) = v ∧ N.φ (N.f i 1) ≠ v) ∨ (N.φ (N.f i 0) ≠ v ∧ N.φ (N.f i 1) = v) := by
  classical
  simp [F₁]

theorem mem_F₂_iff (N : Net S) (v : S) (i : Fin N.r) :
    i ∈ N.F₂ v ↔ N.φ (N.f i 0) = v ∧ N.φ (N.f i 1) = v := by
  classical
  simp [F₂]

theorem notMem_F₁_and_notMem_F₂_iff (N : Net S) (v : S) (i : Fin N.r) :
    (i ∉ N.F₁ v ∧ i ∉ N.F₂ v) ↔ N.φ (N.f i 0) ≠ v ∧ N.φ (N.f i 1) ≠ v := by
  rw [mem_F₁_iff, mem_F₂_iff]
  by_cases h0 : N.φ (N.f i 0) = v <;> by_cases h1 : N.φ (N.f i 1) = v <;> simp [h0, h1]

/-- For every vertex `v ∈ J.V` of a seam graph `J` for `N`, the interior seam edges alone contribute
at least `(N.F₁ v).card + 2 * (N.F₂ v).card` to `vertexValency J v`. -/
theorem card_F₁_add_two_mul_card_F₂_le_vertexValency [T2Space S] (N : Net S) {J : Drawing S}
    (hJ : N.IsSeamGraphFor J) (v : S) :
    (N.F₁ v).card + 2 * (N.F₂ v).card ≤ vertexValency J v := by
  let S₂ := {e ∈ J.E | J.VertexIncident v e ∧ (tilde e).ncard = 2}
  let S₁ := {e ∈ J.E | J.VertexIncident v e ∧ (tilde e).ncard = 1}
  have hS₂_fin : S₂.Finite := J.finite_edges.subset fun e he => he.1
  have hS₁_fin : S₁.Finite := J.finite_edges.subset fun e he => he.1
  have h1 : (N.F₁ v).card ≤ S₂.ncard := by
    have hsub : N.e_int '' (N.F₁ v : Set (Fin N.r)) ⊆ S₂ := by
      rintro _ ⟨i, hi, rfl⟩
      rw [ Finset.mem_coe, mem_F₁_iff ] at hi
      have heE : N.e_int i ∈ J.E := N.e_int_mem_E hJ i
      have htilde : tilde (N.e_int i) = {N.φ (N.f i 0), N.φ (N.f i 1)} := N.tilde_e_int hJ i
      rcases hi with ⟨h0, hne⟩ | ⟨hne, h1⟩
      · have hvV : v ∈ J.V := hJ.2.2 ▸ ⟨i, Or.inl h0⟩
        have hv_tilde : v ∈ tilde (N.e_int i) := htilde ▸ Or.inl h0.symm
        refine ⟨heE, (vertexIncident_iff_mem_tilde J hvV heE).mpr hv_tilde, ?_⟩
        rw [htilde, h0, ncard_pair hne.symm]
      · have hvV : v ∈ J.V := hJ.2.2 ▸ ⟨i, Or.inr h1⟩
        have hv_tilde : v ∈ tilde (N.e_int i) := htilde ▸ Or.inr h1.symm
        refine ⟨heE, (vertexIncident_iff_mem_tilde J hvV heE).mpr hv_tilde, ?_⟩
        rw [htilde, h1, ncard_pair hne]
    have hle := ncard_le_ncard hsub hS₂_fin
    rwa [ncard_image_of_injective _ N.e_int_injective, ncard_coe_finset] at hle
  have h2 : (N.F₂ v).card ≤ S₁.ncard := by
    have hsub : N.e_int '' (N.F₂ v : Set (Fin N.r)) ⊆ S₁ := by
      rintro _ ⟨i, hi, rfl⟩
      rw [ Finset.mem_coe, mem_F₂_iff ] at hi
      rcases hi with ⟨h0, h1⟩
      have heE : N.e_int i ∈ J.E := N.e_int_mem_E hJ i
      have htilde : tilde (N.e_int i) = {v} := by
        rw [N.tilde_e_int hJ i, h0, h1, pair_eq_singleton]
      have hvV : v ∈ J.V := hJ.2.2 ▸ ⟨i, Or.inl h0⟩
      have hv_tilde : v ∈ tilde (N.e_int i) := htilde ▸ rfl
      refine ⟨heE, (vertexIncident_iff_mem_tilde J hvV heE).mpr hv_tilde, ?_⟩
      rw [htilde, ncard_singleton]
    have hle := ncard_le_ncard hsub hS₁_fin
    rwa [ncard_image_of_injective _ N.e_int_injective, ncard_coe_finset] at hle
  unfold vertexValency
  change (N.F₁ v).card + 2 * (N.F₂ v).card ≤ S₂.ncard + 2 * S₁.ncard
  omega

/-- On a surface `S` not homeomorphic to `Σ(0, 0, 0)`, `Σ(0, 1, 0)`, or `Σ(0, 0, 1)`, no seam pair
`i₀ : Fin N.r` can have both endpoint images outside `bd S` and `range (N.f i₀) ∪ range (N.g i₀)`
disjoint from `range (N.f j) ∪ range (N.g j)` for all `j ≠ i₀` (otherwise connectedness of `bd N.D`
forces `N.r = 1` and `bd S = ∅`, contradicting Euler's formula (2.2)). -/
theorem not_isolated_pair_of_not_sphere_proj_disc (hS : IsSurface S)
    (h000 : ¬ Nonempty (S ≃ₜ SurfaceModel 0 0 0))
    (h010 : ¬ Nonempty (S ≃ₜ SurfaceModel 0 1 0))
    (h001 : ¬ Nonempty (S ≃ₜ SurfaceModel 0 0 1))
    (N : Net S) {J : Drawing S} (hJ : N.IsSeamGraphFor J) (i₀ : Fin N.r)
    (hf0_not_bd : N.φ (N.f i₀ 0) ∉ bd S)
    (hf1_not_bd : N.φ (N.f i₀ 1) ∉ bd S)
    (hdisj_other : ∀ j : Fin N.r, j ≠ i₀ →
      Disjoint (range (N.f i₀) ∪ range (N.g i₀)) (range (N.f j) ∪ range (N.g j))) :
    False := by
  have : CompactSpace N.D := N.isSurface_D.1
  have : T2Space N.D := N.isSurface_D.2.1
  have : CompactSpace S := hS.1
  have : T2Space S := hS.2.1
  let K₀ : Set N.D := range (N.f i₀) ∪ range (N.g i₀)
  let K₁ : Set N.D :=
    (⋃ j ∈ ({i₀}ᶜ : Set (Fin N.r)), (range (N.f j) ∪ range (N.g j))) ∪ (bd N.D ∩ N.φ ⁻¹' (bd S))
  have hK₀_not_bdS : ∀ x ∈ K₀, N.φ x ∉ bd S := by
    rintro x (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · rcases unitInterval_eq_zero_or_one_or_mem_Ioo t with rfl | rfl | ht
      · exact hf0_not_bd
      · exact hf1_not_bd
      · intro hbd
        have hmem_e : N.φ (N.f i₀ t) ∈ N.e_int i₀ := ⟨t, ht, rfl⟩
        exact (N.disjoint_e_int_bd hS i₀).le_bot ⟨hmem_e, hbd⟩
    · rw [← N.pasting_eq i₀ t]
      rcases unitInterval_eq_zero_or_one_or_mem_Ioo t with rfl | rfl | ht
      · exact hf0_not_bd
      · exact hf1_not_bd
      · intro hbd
        have hmem_e : N.φ (N.f i₀ t) ∈ N.e_int i₀ := ⟨t, ht, rfl⟩
        exact (N.disjoint_e_int_bd hS i₀).le_bot ⟨hmem_e, hbd⟩
  have hK₀_closed : IsClosed K₀ :=
    (isCompact_range (N.f i₀).continuous).isClosed.union
      (isCompact_range (N.g i₀).continuous).isClosed
  have hK₁_closed : IsClosed K₁ := by
    refine ((toFinite ({i₀}ᶜ : Set (Fin N.r))).isClosed_biUnion fun j _ => ?_).union ?_
    · exact (isCompact_range (N.f j).continuous).isClosed.union
        (isCompact_range (N.g j).continuous).isClosed
    · exact (isClosed_bd N.D).inter ((isClosed_bd S).preimage N.quotientMap_φ.continuous)
  have hcov : bd N.D ⊆ K₀ ∪ K₁ := by
    intro x hx
    rcases N.bd_subset_pasted_union_preimage_bd hx with hx_pasted | hx_bdS
    · rw [mem_iUnion] at hx_pasted
      rcases hx_pasted with ⟨j, hj⟩
      by_cases hij : j = i₀
      · subst hij
        exact Or.inl hj
      · exact Or.inr (Or.inl (mem_biUnion hij hj))
    · exact Or.inr (Or.inr hx_bdS)
  have hdisj_K : Disjoint K₀ K₁ := by
    rw [disjoint_left]
    intro x hx₀ hx₁
    rcases hx₁ with hx_other | hx_bdS
    · rw [mem_iUnion₂] at hx_other
      rcases hx_other with ⟨j, hj, hx_j⟩
      exact (hdisj_other j hj).le_bot ⟨hx₀, hx_j⟩
    · exact hK₀_not_bdS x hx₀ hx_bdS.2
  have hK₁_empty : bd N.D ∩ K₁ = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro y ⟨hy_bd, hy₁⟩
    obtain ⟨z, _, hz₀, hz₁⟩ := isPreconnected_closed_iff.mp
      N.isOArc_bd_D.isPreconnected K₀ K₁ hK₀_closed hK₁_closed hcov
      ⟨N.f i₀ 0, N.range_f_subset_bd i₀ ⟨0, rfl⟩, Or.inl ⟨0, rfl⟩⟩
      ⟨y, hy_bd, hy₁⟩
    exact hdisj_K.le_bot ⟨hz₀, hz₁⟩
  have hall_eq_i₀ : ∀ j : Fin N.r, j = i₀ := by
    intro j
    by_contra hij
    have hmem : N.f j 0 ∈ bd N.D ∩ K₁ :=
      ⟨N.range_f_subset_bd j ⟨0, rfl⟩, Or.inl (mem_biUnion hij (Or.inl ⟨0, rfl⟩))⟩
    rw [hK₁_empty] at hmem
    exact hmem
  have hbdS_empty : bd S = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro z hz
    obtain ⟨x, hx_bd, rfl⟩ := N.bd_subset_seamU hz
    have hmem : x ∈ bd N.D ∩ K₁ := ⟨hx_bd, Or.inr ⟨hx_bd, hz⟩⟩
    rw [hK₁_empty] at hmem
    exact hmem
  have hE_eq : J.E = {N.e_int i₀} := by
    rw [(N.seamGraph_edges_eq hS hJ).1]
    ext e
    simp only [mem_union, mem_range, mem_singleton_iff]
    constructor
    · rintro (⟨j, rfl⟩ | he_bd)
      · rw [hall_eq_i₀ j]
      · exfalso
        obtain ⟨⟨z, hze⟩, hsub, _⟩ := he_bd
        have hz_bdS : z ∈ bd S := (hsub hze).1
        rw [hbdS_empty] at hz_bdS
        exact hz_bdS
    · rintro rfl
      exact Or.inl ⟨i₀, rfl⟩
  have hE_ncard : J.E.ncard = 1 := by
    rw [hE_eq, ncard_singleton]
  have hV_eq : J.V = {N.φ (N.f i₀ 0), N.φ (N.f i₀ 1)} := by
    rw [hJ.2.2]
    ext z
    simp only [seamV, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨j, hj⟩
      rw [hall_eq_i₀ j] at hj
      exact hj.imp Eq.symm Eq.symm
    · rintro (rfl | rfl)
      · exact ⟨i₀, Or.inl rfl⟩
      · exact ⟨i₀, Or.inr rfl⟩
  have hV_pos : 1 ≤ J.V.ncard := by
    rw [hV_eq]
    by_cases heq : N.φ (N.f i₀ 0) = N.φ (N.f i₀ 1)
    · rw [heq, pair_eq_singleton, ncard_singleton]
    · rw [ncard_pair heq]; omega
  have hconn_univ_D : ConnectedSpace (univ : Set N.D) :=
    Subtype.connectedSpace N.isClosedDisc_D.isPathConnected.isConnected
  have hconn_D : ConnectedSpace N.D :=
    (Homeomorph.Set.univ N.D).surjective.connectedSpace (Homeomorph.Set.univ N.D).continuous
  have hconn_S : ConnectedSpace S :=
    N.quotientMap_φ.surjective.connectedSpace N.quotientMap_φ.continuous
  obtain ⟨a, b, c, he⟩ := classification S hS hconn_S
  have heuler := seamGraph_euler_formula S hS a b c he J ⟨N, hJ⟩
  rw [hE_ncard] at heuler
  have habc_le : 2 * a + b + c ≤ 1 := by omega
  rcases ( by omega : (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 1) )
      with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact h000 he
  · exact h010 he
  · exact h001 he

/-! ## 5. Excluding Case 1 (`F₂.card = 1, F₁.card = 0`) and Case 3 (`F₂.card = 0, F₁.card = 2`) -/

end Net
end PaperLib.GraphMinor.GM07
end
