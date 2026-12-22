module

public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialBubble

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Simplicial Face Bubbles and Face-to-Cell Extension Operators

This module develops conforming simplicial face bubbles `simplexFaceBubble`, normal-constant
face-to-cell polynomial extension `faceNormalExtend`, facet Hausdorff change-of-variables along
`simplexChart T`, uniform $L^2(F)$ coercivity, and shape-regular bulk $L^2(T)$ / $H^1(T)$ stability
bounds on conforming simplices in `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`), under standard Lean
axioms.
-/

@[expose] public section

noncomputable section

namespace FiniteElement

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

section FaceBubble

variable {d : ℕ}

/-- Simplicial face bubble `b_{T,i}(x) = ∏_{j ≠ i} λ_j(x)` of degree `d`. -/
def simplexFaceBubble (T : MeshSimplex[d]) (i : Fin (d + 1)) (x : Euc[d]) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, barycentricCoord T j x

theorem simplexFaceBubble_def (T : MeshSimplex[d]) (i : Fin (d + 1)) :
    simplexFaceBubble T i = fun x ↦ ∏ j ∈ Finset.univ.erase i, barycentricCoord T j x := rfl

@[simp, grind =]
theorem simplexFaceBubble_apply (T : MeshSimplex[d]) (i : Fin (d + 1)) (x : Euc[d]) :
    simplexFaceBubble T i x = ∏ j ∈ Finset.univ.erase i, barycentricCoord T j x := rfl

/-- `simplexFaceBubble T i` belongs to `Module.polyFunSubmodule Euc[d] d`. -/
theorem simplexFaceBubble_mem_polyFunSubmodule (T : MeshSimplex[d]) (i : Fin (d + 1)) :
    simplexFaceBubble T i ∈ Module.polyFunSubmodule Euc[d] d := by
  have h := finsetProd_mem_polyFunSubmodule (E := Euc[d]) (Finset.univ.erase i)
    (k := fun _ ↦ 1) (f := fun j x ↦ barycentricCoord T j x)
    fun j _ ↦ barycentricCoord_mem_polyFunSubmodule T j
  have hsum : (∑ _j ∈ Finset.univ.erase i, (1 : ℕ)) = d := by
    simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  rw [hsum] at h; simpa [simplexFaceBubble_def] using h

/-- `simplexFaceBubble T i` is nonnegative on `T.closedInterior`. -/
theorem simplexFaceBubble_nonneg_of_mem_closedInterior {T : MeshSimplex[d]} {i : Fin (d + 1)}
    {x : Euc[d]} (hx : x ∈ T.closedInterior) : 0 ≤ simplexFaceBubble T i x :=
  Finset.prod_nonneg fun j _ ↦ (mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx j

/-- `simplexFaceBubble T i` is bounded above by `1` on `T.closedInterior`. -/
theorem simplexFaceBubble_le_one_of_mem_closedInterior {T : MeshSimplex[d]} {i : Fin (d + 1)}
    {x : Euc[d]} (hx : x ∈ T.closedInterior) : simplexFaceBubble T i x ≤ 1 :=
  (prod_barycentricCoord_le_one hx (Finset.univ.erase i)).2

/-- `simplexFaceBubble T i` is strictly positive on `openSimplexFace T i`. -/
theorem simplexFaceBubble_pos_of_mem_openSimplexFace [NeZero d] {T : MeshSimplex[d]}
    {i : Fin (d + 1)} {x : Euc[d]} (hx : x ∈ openSimplexFace T i) :
    0 < simplexFaceBubble T i x := by
  rw [openSimplexFace_eq_openPolyhedronFacet, TauCeti.mem_openPolyhedronFacet_iff] at hx
  refine Finset.prod_pos fun j hj ↦ ?_
  have hpos : 0 < ‖affineGrad (barycentricCoord T j)‖ :=
    norm_pos_iff.mpr (affineGrad_barycentricCoord_ne_zero T j)
  rw [barycentricCoord_apply_eq_norm_mul_sub]
  exact mul_pos hpos (sub_pos.mpr (hx.2.2 j (Finset.mem_erase.mp hj).1))

/-- `simplexFaceBubble T i` vanishes on every other closed facet `simplexFace T j` (`j ≠ i`). -/
theorem simplexFaceBubble_eq_zero_of_mem_simplexFace_of_ne {T : MeshSimplex[d]}
    {i j : Fin (d + 1)} (hne : j ≠ i) {x : Euc[d]} (hx : x ∈ simplexFace T j) :
    simplexFaceBubble T i x = 0 :=
  Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩) hx.2

/-- Pulling `simplexFaceBubble T i` back along `simplexChart T` yields
`simplexFaceBubble (refSimplex d) i`. -/
@[grind =]
theorem simplexFaceBubble_simplexChart (T : MeshSimplex[d]) (i : Fin (d + 1)) (u : Euc[d]) :
    simplexFaceBubble T i (simplexChart T u) = simplexFaceBubble (refSimplex d) i u := by
  simp [simplexFaceBubble_apply]

/-- If `simplexFace T₁ i₁ = simplexFace T₂ i₂`, then the two facets share the exact same set of
face vertices `{T₁.points j | j ≠ i₁} = {T₂.points m | m ≠ i₂}`. -/
theorem image_erase_points_eq_of_simplexFace_eq {T₁ T₂ : MeshSimplex[d]} {i₁ i₂ : Fin (d + 1)}
    (hface : simplexFace T₁ i₁ = simplexFace T₂ i₂) :
    T₁.points '' (Finset.univ.erase i₁ : Set (Fin (d + 1))) =
      T₂.points '' (Finset.univ.erase i₂ : Set (Fin (d + 1))) := by
  have hsub : ∀ {S₁ S₂ : MeshSimplex[d]} {a₁ a₂ : Fin (d + 1)},
      simplexFace S₁ a₁ = simplexFace S₂ a₂ →
      S₁.points '' (Finset.univ.erase a₁ : Set (Fin (d + 1))) ⊆
        S₂.points '' (Finset.univ.erase a₂ : Set (Fin (d + 1))) := by
    intro S₁ S₂ a₁ a₂ hfa x ⟨j, hj, hx⟩; subst hx
    have hj_ne : j ≠ a₁ := (Finset.mem_erase.mp hj).1
    have hv_mem : S₁.points j ∈ simplexFace S₂ a₂ :=
      hfa ▸ mem_simplexFace_vertex_of_ne S₁ hj_ne
    have hnn := (mem_closedInterior_iff_barycentricCoord_nonneg S₂ _).mp hv_mem.1
    have hsum1 := sum_barycentricCoord S₂ (S₁.points j)
    obtain ⟨m, hm_pos⟩ : ∃ m : Fin (d + 1), 0 < barycentricCoord S₂ m (S₁.points j) := by
      by_contra hall; push Not at hall
      have h0 : ∑ m : Fin (d + 1), barycentricCoord S₂ m (S₁.points j) = 0 :=
        Finset.sum_eq_zero fun m _ ↦ le_antisymm (hall m) (hnn m)
      linarith
    have hm_ne : m ≠ a₂ := fun hm_eq ↦ by
      have : barycentricCoord S₂ a₂ (S₁.points j) = 0 := hv_mem.2
      rw [hm_eq] at hm_pos; linarith
    have hm_face : S₂.points m ∈ simplexFace S₁ a₁ :=
      hfa.symm ▸ mem_simplexFace_vertex_of_ne S₂ hm_ne
    have hm_b1 : barycentricCoord S₁ j (S₂.points m) = 1 := by
      by_contra hne1
      have hlt1 : barycentricCoord S₁ j (S₂.points m) < 1 :=
        lt_of_le_of_ne (barycentricCoord_le_one_of_mem_closedInterior hm_face.1 j) hne1
      have hle1 : ∀ r : Fin (d + 1), 0 < barycentricCoord S₂ r (S₁.points j) →
          barycentricCoord S₁ j (S₂.points r) ≤ 1 := fun r hr ↦ by
        have hr_ne : r ≠ a₂ := fun hr_eq ↦ by
          have : barycentricCoord S₂ a₂ (S₁.points j) = 0 := hv_mem.2
          rw [hr_eq] at hr; linarith
        exact barycentricCoord_le_one_of_mem_closedInterior
          (hfa ▸ mem_simplexFace_vertex_of_ne S₂ hr_ne).1 j
      have hmap : barycentricCoord S₁ j (S₁.points j) =
          ∑ r : Fin (d + 1), barycentricCoord S₂ r (S₁.points j) *
            barycentricCoord S₁ j (S₂.points r) := by
        have hf := Finset.univ.map_affineCombination S₂.points
          (fun r ↦ barycentricCoord S₂ r (S₁.points j)) hsum1 (barycentricCoord S₁ j)
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum1,
          barycentricCoord_repr] at hf
        simpa [smul_eq_mul] using hf
      have hval1 : barycentricCoord S₁ j (S₁.points j) = 1 := by
        rw [barycentricCoord_apply_vertex]; simp
      have hsum_lt : ∑ r : Fin (d + 1), barycentricCoord S₂ r (S₁.points j) *
            barycentricCoord S₁ j (S₂.points r) <
          ∑ r : Fin (d + 1), barycentricCoord S₂ r (S₁.points j) * 1 :=
        Finset.sum_lt_sum (fun r _ ↦ by
          by_cases hr : 0 < barycentricCoord S₂ r (S₁.points j)
          · exact mul_le_mul_of_nonneg_left (hle1 r hr) hr.le
          · have hr0 : barycentricCoord S₂ r (S₁.points j) = 0 :=
              le_antisymm (not_lt.mp hr) (hnn r)
            rw [hr0, zero_mul, zero_mul])
          ⟨m, Finset.mem_univ m, mul_lt_mul_of_pos_left hlt1 hm_pos⟩
      simp only [mul_one, hsum1] at hsum_lt; linarith
    have hm_zero : ∀ r : Fin (d + 1), r ≠ j → barycentricCoord S₁ r (S₂.points m) = 0 := by
      intro r hrj
      have hnn1 := (mem_closedInterior_iff_barycentricCoord_nonneg S₁ _).mp hm_face.1
      have hsum_S1 := sum_barycentricCoord S₁ (S₂.points m)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hsum_S1
      have hle := Finset.single_le_sum (fun s _ ↦ hnn1 s)
        (Finset.mem_erase.mpr ⟨hrj, Finset.mem_univ r⟩)
      linarith [hnn1 r]
    have hpt_eq : S₂.points m = S₁.points j := by
      rw [← barycentricCoord_repr S₁ (S₂.points m), Finset.sum_eq_single j]
      · simp [hm_b1]
      · intro s _ hsj; simp [hm_zero s hsj]
      · intro h; exact (h (Finset.mem_univ j)).elim
    exact ⟨m, Finset.mem_erase.mpr ⟨hm_ne, Finset.mem_univ m⟩, hpt_eq⟩
  exact le_antisymm (hsub hface) (hsub hface.symm)

/-- **Inter-element face-bubble compatibility**: if two simplices share a closed facet
`simplexFace T₁ i₁ = simplexFace T₂ i₂`, their face bubbles agree identically on that facet. -/
theorem simplexFaceBubble_eq_of_simplexFace_eq {T₁ T₂ : MeshSimplex[d]} {i₁ i₂ : Fin (d + 1)}
    (hface : simplexFace T₁ i₁ = simplexFace T₂ i₂) {x : Euc[d]}
    (hx : x ∈ simplexFace T₁ i₁) :
    simplexFaceBubble T₁ i₁ x = simplexFaceBubble T₂ i₂ x := by
  classical
  have himg := image_erase_points_eq_of_simplexFace_eq hface
  have hex : ∀ j ∈ Finset.univ.erase i₁,
      ∃! m ∈ Finset.univ.erase i₂, T₂.points m = T₁.points j := fun j hj ↦ by
    obtain ⟨m, hm, hmt⟩ := himg ▸ mem_image_of_mem T₁.points hj
    exact ⟨m, ⟨hm, hmt⟩, fun m' ⟨_, hm't⟩ ↦ T₂.independent.injective (hm't.trans hmt.symm)⟩
  choose σ hσ using hex
  let f : Fin (d + 1) → Fin (d + 1) := fun j ↦
    if hj : j ∈ Finset.univ.erase i₁ then σ j hj else i₂
  have hf_mem : ∀ j ∈ Finset.univ.erase i₁, f j ∈ Finset.univ.erase i₂ := fun j hj ↦ by
    dsimp only [f]; split_ifs; exact (hσ j hj).1.1
  have hf_pt : ∀ j ∈ Finset.univ.erase i₁, T₂.points (f j) = T₁.points j := fun j hj ↦ by
    dsimp only [f]; split_ifs; exact (hσ j hj).1.2
  have hf_inj : Set.InjOn f (Finset.univ.erase i₁ : Set (Fin (d + 1))) := fun j₁ hj₁ j₂ hj₂ h ↦
    T₁.independent.injective (by rw [← hf_pt j₁ hj₁, ← hf_pt j₂ hj₂, h])
  have himg_f : (Finset.univ.erase i₁).image f = Finset.univ.erase i₂ := by
    ext m; simp only [Finset.mem_image]
    refine ⟨fun ⟨j, hj, hjm⟩ ↦ hjm ▸ hf_mem j hj, fun hm ↦ ?_⟩
    obtain ⟨j, hj, hjt⟩ := himg.symm ▸ mem_image_of_mem T₂.points hm
    exact ⟨j, hj, T₂.independent.injective ((hf_pt j hj).trans hjt)⟩
  have hx2 : x ∈ simplexFace T₂ i₂ := hface ▸ hx
  have hsum1 : ∑ j ∈ Finset.univ.erase i₁, barycentricCoord T₁ j x = 1 := by
    have hs := sum_barycentricCoord T₁ x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)] at hs
    have h0 : barycentricCoord T₁ i₁ x = 0 := hx.2; linarith
  have hsum2 : ∑ m ∈ Finset.univ.erase i₂, barycentricCoord T₂ m x = 1 := by
    have hs := sum_barycentricCoord T₂ x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₂)] at hs
    have h0 : barycentricCoord T₂ i₂ x = 0 := hx2.2; linarith
  have hx_repr1 : ∑ j ∈ Finset.univ.erase i₁, barycentricCoord T₁ j x • T₁.points j = x := by
    have hr := barycentricCoord_repr T₁ x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)] at hr
    have h0 : barycentricCoord T₁ i₁ x = 0 := hx.2; simpa [h0] using hr
  have hx_repr2 : ∑ m ∈ Finset.univ.erase i₂, barycentricCoord T₂ m x • T₂.points m = x := by
    have hr := barycentricCoord_repr T₂ x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₂)] at hr
    have h0 : barycentricCoord T₂ i₂ x = 0 := hx2.2; simpa [h0] using hr
  have hcoord_eq : ∀ j ∈ Finset.univ.erase i₁,
      barycentricCoord T₁ j x = barycentricCoord T₂ (f j) x := by
    let w : Fin (d + 1) → ℝ := fun j ↦
      if j ∈ Finset.univ.erase i₁ then barycentricCoord T₁ j x - barycentricCoord T₂ (f j) x else 0
    have hw_sum : ∑ j : Fin (d + 1), w j = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁), show w i₁ = 0 by simp [w], zero_add]
      calc ∑ j ∈ Finset.univ.erase i₁, w j
          = ∑ j ∈ Finset.univ.erase i₁,
              (barycentricCoord T₁ j x - barycentricCoord T₂ (f j) x) :=
            Finset.sum_congr rfl fun j hj ↦ ite_eq_left_iff.mpr fun h ↦ (h hj).elim
        _ = (∑ j ∈ Finset.univ.erase i₁, barycentricCoord T₁ j x) -
              ∑ m ∈ Finset.univ.erase i₂, barycentricCoord T₂ m x := by
            rw [Finset.sum_sub_distrib, ← himg_f,
              Finset.sum_image (fun j₁ hj₁ j₂ hj₂ ↦ hf_inj hj₁ hj₂)]
        _ = 0 := by rw [hsum1, hsum2, sub_self]
    have hw_comb : Finset.univ.weightedVSub T₁.points w = 0 := by
      rw [Finset.univ.weightedVSub_eq_linear_combination hw_sum,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
        show w i₁ = 0 by simp [w], zero_smul, zero_add]
      have himg_sum : ∑ j ∈ Finset.univ.erase i₁, barycentricCoord T₂ (f j) x • T₂.points (f j) =
          ∑ m ∈ Finset.univ.erase i₂, barycentricCoord T₂ m x • T₂.points m := by
        rw [← himg_f]
        exact (Finset.sum_image (f := fun m ↦ barycentricCoord T₂ m x • T₂.points m)
          (fun j₁ hj₁ j₂ hj₂ ↦ hf_inj hj₁ hj₂)).symm
      calc ∑ j ∈ Finset.univ.erase i₁, w j • T₁.points j
          = (∑ j ∈ Finset.univ.erase i₁, barycentricCoord T₁ j x • T₁.points j) -
              ∑ j ∈ Finset.univ.erase i₁, barycentricCoord T₂ (f j) x • T₂.points (f j) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j hj ↦ by
              dsimp only [w]; rw [ite_eq_left_iff.mpr fun h ↦ (h hj).elim, hf_pt j hj, sub_smul]
        _ = x - x := by rw [hx_repr1, himg_sum, hx_repr2]
        _ = 0 := sub_self x
    intro j hj
    have hwj := T₁.independent Finset.univ w hw_sum hw_comb j (Finset.mem_univ j)
    dsimp only [w] at hwj; rw [ite_eq_left_iff.mpr fun h ↦ (h hj).elim] at hwj
    exact sub_eq_zero.mp hwj
  simp only [simplexFaceBubble_apply]
  calc ∏ j ∈ Finset.univ.erase i₁, barycentricCoord T₁ j x
      = ∏ j ∈ Finset.univ.erase i₁, barycentricCoord T₂ (f j) x := Finset.prod_congr rfl hcoord_eq
    _ = ∏ m ∈ Finset.univ.erase i₂, barycentricCoord T₂ m x := by
        rw [← himg_f, Finset.prod_image (fun j₁ hj₁ j₂ hj₂ ↦ hf_inj hj₁ hj₂)]

/-- Orthogonal projection onto the affine hyperplane supporting `simplexFace T i`:
`x ↦ x - (⟪x, ν_i⟫ - c_i) • ν_i`. -/
def faceHyperplaneProj (T : MeshSimplex[d]) (i : Fin (d + 1)) : Euc[d] →ᵃ[ℝ] Euc[d] where
  toFun x := x - (⟪x, simplexOutwardNormal T i⟫ - simplexFacetThreshold T i) •
    simplexOutwardNormal T i
  linear := LinearMap.id -
    ((innerSL ℝ (simplexOutwardNormal T i)).smulRight (simplexOutwardNormal T i)).toLinearMap
  map_vadd' p v := by
    simp only [vadd_eq_add, LinearMap.sub_apply, LinearMap.id_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_add_left,
      real_inner_comm (simplexOutwardNormal T i) v]
    module

theorem faceHyperplaneProj_def (T : MeshSimplex[d]) (i : Fin (d + 1)) :
    (faceHyperplaneProj T i : Euc[d] → Euc[d]) =
      fun x ↦ x - (⟪x, simplexOutwardNormal T i⟫ - simplexFacetThreshold T i) •
        simplexOutwardNormal T i := rfl

@[simp, grind =]
theorem faceHyperplaneProj_apply (T : MeshSimplex[d]) (i : Fin (d + 1)) (x : Euc[d]) :
    faceHyperplaneProj T i x =
      x - (⟪x, simplexOutwardNormal T i⟫ - simplexFacetThreshold T i) •
        simplexOutwardNormal T i := rfl

/-- On any face vertex `T.points j₀` with `j₀ ≠ i`, `faceHyperplaneProj T i x` equals
`x - ⟪x - T.points j₀, simplexOutwardNormal T i⟫ • simplexOutwardNormal T i`. -/
theorem faceHyperplaneProj_eq_sub_vertex [NeZero d] {T : MeshSimplex[d]} {i j₀ : Fin (d + 1)}
    (hj₀ : j₀ ≠ i) (x : Euc[d]) :
    faceHyperplaneProj T i x =
      x - ⟪x - T.points j₀, simplexOutwardNormal T i⟫ • simplexOutwardNormal T i := by
  rw [faceHyperplaneProj_apply, inner_sub_left, inner_vertex_simplexOutwardNormal_of_ne T hj₀]

/-- `faceHyperplaneProj T i` fixes every point of `simplexFace T i`. -/
theorem faceHyperplaneProj_eqOn_simplexFace [NeZero d] (T : MeshSimplex[d]) (i : Fin (d + 1)) :
    EqOn (faceHyperplaneProj T i) id (simplexFace T i) := fun x hx ↦ by
  rw [simplexFace_eq_polyhedronFacet, TauCeti.mem_polyhedronFacet_iff] at hx
  rw [faceHyperplaneProj_apply, hx.2, sub_self, zero_smul, sub_zero]; rfl

/-- Constant-along-normal extension `rExt(x) := r (faceHyperplaneProj T i x)` of a function `r`
from the facet hyperplane of `simplexFace T i` to `Euc[d]`. -/
def faceNormalExtend (T : MeshSimplex[d]) (i : Fin (d + 1)) (r : Euc[d] → ℝ) (x : Euc[d]) : ℝ :=
  r (faceHyperplaneProj T i x)

theorem faceNormalExtend_def (T : MeshSimplex[d]) (i : Fin (d + 1)) (r : Euc[d] → ℝ) :
    faceNormalExtend T i r = fun x ↦ r (faceHyperplaneProj T i x) := rfl

@[simp, grind =]
theorem faceNormalExtend_apply (T : MeshSimplex[d]) (i : Fin (d + 1)) (r : Euc[d] → ℝ)
    (x : Euc[d]) :
    faceNormalExtend T i r x = r (faceHyperplaneProj T i x) := rfl

/-- `faceNormalExtend T i r` agrees with `r` on `simplexFace T i`. -/
theorem faceNormalExtend_eqOn_simplexFace [NeZero d] (T : MeshSimplex[d]) (i : Fin (d + 1))
    (r : Euc[d] → ℝ) :
    EqOn (faceNormalExtend T i r) r (simplexFace T i) := fun x hx ↦ by
  rw [faceNormalExtend_apply, faceHyperplaneProj_eqOn_simplexFace T i hx, id_eq]

/-- `faceNormalExtend T i` preserves `Module.polyFunSubmodule Euc[d] k`. -/
theorem faceNormalExtend_mem_polyFunSubmodule (T : MeshSimplex[d]) (i : Fin (d + 1)) {k : ℕ}
    {r : Euc[d] → ℝ} (hr : r ∈ Module.polyFunSubmodule Euc[d] k) :
    faceNormalExtend T i r ∈ Module.polyFunSubmodule Euc[d] k :=
  comp_affineMap_mem_polyFunSubmodule (faceHyperplaneProj T i) hr

/-- `simplexFaceBubble T i * faceNormalExtend T i r` vanishes on all other facets
`simplexFace T j` (`j ≠ i`). -/
theorem faceBubble_mul_faceNormalExtend_eq_zero_of_ne (T : MeshSimplex[d])
    {i j : Fin (d + 1)} (hne : j ≠ i) (r : Euc[d] → ℝ) {x : Euc[d]}
    (hx : x ∈ simplexFace T j) :
    simplexFaceBubble T i x * faceNormalExtend T i r x = 0 := by
  rw [simplexFaceBubble_eq_zero_of_mem_simplexFace_of_ne hne hx, zero_mul]

/-- The affine parameterization `y ↦ c • ν + y` of the facet hyperplane `{x | ⟪x, ν⟫ = c}`. -/
private def facetHyperplaneMap (T : MeshSimplex[d]) (i : Fin (d + 1)) :
    (ℝ ∙ simplexOutwardNormal T i)ᗮ →ᵃ[ℝ] Euc[d] where
  toFun y := simplexFacetThreshold T i • simplexOutwardNormal T i + (y : Euc[d])
  linear := Submodule.subtype _
  map_vadd' _ _ := by simp only [vadd_eq_add, Submodule.coe_add, Submodule.coe_subtype]; abel

private lemma facetHyperplaneMap_isometry (T : MeshSimplex[d]) (i : Fin (d + 1)) :
    Isometry (facetHyperplaneMap T i) :=
  TauCeti.isometry_smul_add_coe (simplexFacetThreshold T i)

private lemma facetHyperplaneMap_preimage_simplexFace_compact
    (T : MeshSimplex[d]) (i : Fin (d + 1)) :
    IsCompact ((facetHyperplaneMap T i) ⁻¹' simplexFace T i) :=
  (facetHyperplaneMap_isometry T i).isClosedEmbedding.isCompact_preimage
    (isCompact_simplexFace T i)

private def faceBarycenter (T : MeshSimplex[d]) (i : Fin (d + 1)) : Euc[d] :=
  (d : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, T.points j

private lemma faceBarycenter_mem_openSimplexFace [NeZero d] (T : MeshSimplex[d])
    (i : Fin (d + 1)) : faceBarycenter T i ∈ openSimplexFace T i := by
  rw [openSimplexFace_eq_openPolyhedronFacet, TauCeti.mem_openPolyhedronFacet_iff]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  let w : Fin (d + 1) → ℝ := fun j ↦ if j = i then 0 else (d : ℝ)⁻¹
  have hw_sum : ∑ j : Fin (d + 1), w j = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hcard : (Finset.univ.erase i).card = d := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
    have hwi : w i = 0 := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
    calc w i + ∑ j ∈ Finset.univ.erase i, w j
        = 0 + ∑ _j ∈ Finset.univ.erase i, (d : ℝ)⁻¹ := by
          rw [hwi]; refine congrArg (0 + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
          exact ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_erase.mp hj).1 h).elim
      _ = (d : ℝ) * (d : ℝ)⁻¹ := by simp [Finset.sum_const, hcard, nsmul_eq_mul]
      _ = 1 := mul_inv_cancel₀ hd_pos.ne'
  have hxb_comb : faceBarycenter T i = Finset.univ.affineCombination ℝ T.points w := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hwi : w i = 0 := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
    rw [hwi, zero_smul, zero_add]
    simp only [faceBarycenter, Finset.smul_sum]
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).symm
    dsimp only [w]; rw [ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_erase.mp hj).1 h).elim]
  have hcoord : ∀ m : Fin (d + 1), barycentricCoord T m (faceBarycenter T i) = w m := fun m ↦ by
    have hf := Finset.univ.map_affineCombination T.points w hw_sum (barycentricCoord T m)
    rw [← hxb_comb, Finset.affineCombination_eq_linear_combination _ _ _ hw_sum] at hf
    rw [hf]; simp [barycentricCoord_apply_vertex]
  have hclosed : faceBarycenter T i ∈ T.closedInterior := by
    rw [mem_closedInterior_iff_barycentricCoord_nonneg]
    intro m; rw [hcoord m]; dsimp only [w]; split_ifs <;> positivity
  have hface : faceBarycenter T i ∈ simplexFace T i := ⟨hclosed, by
    change barycentricCoord T i (faceBarycenter T i) = 0
    rw [hcoord i]; exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim⟩
  have hfr := (TauCeti.mem_polyhedronFacet_iff.mp (simplexFace_eq_polyhedronFacet T i ▸ hface)).1
  refine ⟨hfr, (barycentricCoord_eq_zero_iff_inner_eq T i _).mp hface.2, fun j hj ↦ ?_⟩
  have hpos : 0 < barycentricCoord T j (faceBarycenter T i) := by
    rw [hcoord j]; dsimp only [w]; rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim]; positivity
  rw [barycentricCoord_apply_eq_norm_mul_sub] at hpos
  exact sub_pos.mp (pos_of_mul_pos_right hpos (norm_nonneg _))

private lemma openSimplexFace_mem_interior_preimage [NeZero d] (T : MeshSimplex[d])
    (i : Fin (d + 1)) {x : Euc[d]} (hx : x ∈ openSimplexFace T i) :
    ∃ y : (ℝ ∙ simplexOutwardNormal T i)ᗮ,
      facetHyperplaneMap T i y = x ∧
        y ∈ interior ((facetHyperplaneMap T i) ⁻¹' simplexFace T i) := by
  have hxp := TauCeti.mem_openPolyhedronFacet_iff.mp
    (openSimplexFace_eq_openPolyhedronFacet T i ▸ hx)
  have hy_orth : x - simplexFacetThreshold T i • simplexOutwardNormal T i ∈
      (ℝ ∙ simplexOutwardNormal T i)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, norm_simplexOutwardNormal T i, hxp.2.1]
    ring
  let y : (ℝ ∙ simplexOutwardNormal T i)ᗮ := ⟨_, hy_orth⟩
  have hymap : facetHyperplaneMap T i y = x := by simp [facetHyperplaneMap, y]
  let U : Set (ℝ ∙ simplexOutwardNormal T i)ᗮ :=
    ⋂ j : {j : Fin (d + 1) // j ≠ i},
      {z | ⟪facetHyperplaneMap T i z, simplexOutwardNormal T j.val⟫ < simplexFacetThreshold T j.val}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun j ↦ isOpen_lt
    (continuous_inner.comp ((facetHyperplaneMap_isometry T i).continuous.prodMk continuous_const))
    continuous_const
  have hyU : y ∈ U := by
    rw [mem_iInter]; intro ⟨j, hj⟩
    change ⟪facetHyperplaneMap T i y, simplexOutwardNormal T j⟫ < simplexFacetThreshold T j
    rw [hymap]; exact hxp.2.2 j hj
  have hne : (TauCeti.openPolyhedron (simplexOutwardNormal T) (simplexFacetThreshold T)).Nonempty :=
    interior_closedInterior_eq_openPolyhedron T ▸ nonempty_interior_closedInterior T
  have hU_sub : U ⊆ (facetHyperplaneMap T i) ⁻¹' simplexFace T i := fun z hz ↦ by
    rw [mem_preimage, simplexFace_eq_polyhedronFacet]
    have hz_orth : ⟪(z : Euc[d]), simplexOutwardNormal T i⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.property
    have hzeq : ⟪facetHyperplaneMap T i z, simplexOutwardNormal T i⟫ =
        simplexFacetThreshold T i := by
      change ⟪simplexFacetThreshold T i • simplexOutwardNormal T i + (z : Euc[d]),
        simplexOutwardNormal T i⟫ = _
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_simplexOutwardNormal T i, hz_orth]; ring
    have hzle : ∀ j : Fin (d + 1),
        ⟪facetHyperplaneMap T i z, simplexOutwardNormal T j⟫ ≤
          simplexFacetThreshold T j := fun j ↦ by
      by_cases hji : j = i
      · subst hji; exact hzeq.le
      · rw [mem_iInter] at hz; exact (hz ⟨j, hji⟩).le
    rw [TauCeti.polyhedronFacet_eq_closedPolyhedron_inter hne]
    exact ⟨TauCeti.mem_closedPolyhedron_iff.mpr hzle, hzeq⟩
  exact ⟨y, hymap, interior_maximal hU_sub hU_open hyU⟩

private lemma facetHyperplaneMap_preimage_simplexFace_nonempty_interior [NeZero d]
    (T : MeshSimplex[d]) (i : Fin (d + 1)) :
    (interior ((facetHyperplaneMap T i) ⁻¹' simplexFace T i)).Nonempty :=
  let ⟨y, _, hy⟩ := openSimplexFace_mem_interior_preimage T i
    (faceBarycenter_mem_openSimplexFace T i)
  ⟨y, hy⟩

private lemma setIntegral_simplexFace_eq_hyperplane [NeZero d] (T : MeshSimplex[d])
    (i : Fin (d + 1)) (g : Euc[d] → ℝ) :
    ∫ x in simplexFace T i, g x ∂μHE[d - 1] =
      ∫ y in (facetHyperplaneMap T i) ⁻¹' simplexFace T i, g (facetHyperplaneMap T i y) := by
  have hν := norm_simplexOutwardNormal T i
  have hsub : simplexFace T i ⊆ {x | ⟪x, simplexOutwardNormal T i⟫ = simplexFacetThreshold T i} :=
    fun x hx ↦ (TauCeti.mem_polyhedronFacet_iff.mp
      (simplexFace_eq_polyhedronFacet T i ▸ hx)).2
  have hmeas_face : MeasurableSet (simplexFace T i) := (isClosed_simplexFace T i).measurableSet
  have h1 := TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq (F := Euc[d]) hν
    (simplexFacetThreshold T i)
  rw [finrank_euclideanSpace_fin] at h1
  have hrestr : (μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T i) =
      ((μHE[d - 1] : Measure Euc[d]).restrict
        {x | ⟪x, simplexOutwardNormal T i⟫ = simplexFacetThreshold T i}).restrict
        (simplexFace T i) := by
    rw [Measure.restrict_restrict hmeas_face, Set.inter_eq_left.mpr hsub]
  have hmap_meas : Measurable (⇑(facetHyperplaneMap T i)) :=
    (facetHyperplaneMap_isometry T i).continuous.measurable
  have hmap_eq : (fun y : (ℝ ∙ simplexOutwardNormal T i)ᗮ ↦
      simplexFacetThreshold T i • simplexOutwardNormal T i + (y : Euc[d])) =
      ⇑(facetHyperplaneMap T i) := rfl
  rw [hrestr, h1, hmap_eq]
  exact (facetHyperplaneMap_isometry T i).isClosedEmbedding.measurableEmbedding.setIntegral_map
    g (simplexFace T i)

private lemma setIntegral_simplexFace_weighted_sq_pos [NeZero d] (T : MeshSimplex[d])
    (i : Fin (d + 1)) {w f : Euc[d] → ℝ} (hw_cont : ContinuousOn w (simplexFace T i))
    (hw_nn : ∀ x ∈ simplexFace T i, 0 ≤ w x)
    (hw_pos : ∀ x ∈ openSimplexFace T i, 0 < w x)
    (hf_cont : ContinuousOn f (simplexFace T i))
    {x₀ : Euc[d]} (hx₀ : x₀ ∈ simplexFace T i) (hf_ne : f x₀ ≠ 0) :
    0 < ∫ x in simplexFace T i, w x * (f x) ^ 2 ∂μHE[d - 1] := by
  let xb := faceBarycenter T i
  have hxb_open : xb ∈ openSimplexFace T i := faceBarycenter_mem_openSimplexFace T i
  have hne : (TauCeti.openPolyhedron (simplexOutwardNormal T) (simplexFacetThreshold T)).Nonempty :=
    interior_closedInterior_eq_openPolyhedron T ▸ nonempty_interior_closedInterior T
  have hopen_sub : ∀ {y : Euc[d]}, y ∈ openSimplexFace T i → y ∈ simplexFace T i := fun {y} hy ↦ by
    rw [openSimplexFace_eq_openPolyhedronFacet, TauCeti.mem_openPolyhedronFacet_iff] at hy
    rw [simplexFace_eq_polyhedronFacet, TauCeti.mem_polyhedronFacet_iff]
    exact ⟨hy.1, hy.2.1⟩
  have hconv : Convex ℝ (simplexFace T i) := fun a ha b hb u v hu hv huv ↦ by
    rw [simplexFace_eq_polyhedronFacet,
      TauCeti.polyhedronFacet_eq_closedPolyhedron_inter hne] at ha hb ⊢
    refine ⟨TauCeti.convex_closedPolyhedron _ _ ha.1 hb.1 hu hv huv, ?_⟩
    have ha2 : ⟪a, simplexOutwardNormal T i⟫ = simplexFacetThreshold T i := ha.2
    have hb2 : ⟪b, simplexOutwardNormal T i⟫ = simplexFacetThreshold T i := hb.2
    change ⟪u • a + v • b, simplexOutwardNormal T i⟫ = simplexFacetThreshold T i
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, ha2, hb2]
    calc u * simplexFacetThreshold T i + v * simplexFacetThreshold T i
        = (u + v) * simplexFacetThreshold T i := by ring
      _ = simplexFacetThreshold T i := by rw [huv, one_mul]
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • x₀ + t • xb ∈ simplexFace T i := fun t ht ↦
    hconv hx₀ (hopen_sub hxb_open) (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have ht_cont : ContinuousOn (fun t : ℝ ↦ f ((1 - t) • x₀ + t • xb)) (Set.Icc 0 1) :=
    hf_cont.comp (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).continuousOn fun t ht ↦ hseg t ht
  have hev : ∀ᶠ t in 𝓝[Set.Icc 0 1] (0 : ℝ), f ((1 - t) • x₀ + t • xb) ≠ 0 :=
    (ht_cont.continuousWithinAt ⟨le_rfl, zero_le_one⟩).eventually_ne
      (by dsimp only; rw [sub_zero, one_smul, zero_smul, add_zero]; exact hf_ne)
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let t := min (1 : ℝ) (δ / 2)
  have ht_pos : 0 < t := lt_min zero_lt_one (half_pos hδ)
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have ht_ne : f ((1 - t) • x₀ + t • xb) ≠ 0 := by
    refine hδ_prop ⟨?_, ⟨ht_pos.le, ht_le1⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  let x₁ : Euc[d] := (1 - t) • x₀ + t • xb
  have hx₁_open : x₁ ∈ openSimplexFace T i := by
    rw [openSimplexFace_eq_openPolyhedronFacet, TauCeti.mem_openPolyhedronFacet_iff]
    have hx₀_p := TauCeti.mem_polyhedronFacet_iff.mp (simplexFace_eq_polyhedronFacet T i ▸ hx₀)
    have hxb_p := TauCeti.mem_openPolyhedronFacet_iff.mp
      (openSimplexFace_eq_openPolyhedronFacet T i ▸ hxb_open)
    have hx₁_face : x₁ ∈ simplexFace T i := hseg t ⟨ht_pos.le, ht_le1⟩
    have hx₁_p := TauCeti.mem_polyhedronFacet_iff.mp (simplexFace_eq_polyhedronFacet T i ▸ hx₁_face)
    refine ⟨hx₁_p.1, hx₁_p.2, fun j hj ↦ ?_⟩
    have hx₀_cl := (TauCeti.polyhedronFacet_eq_closedPolyhedron_inter hne i ▸
      simplexFace_eq_polyhedronFacet T i ▸ hx₀).1
    have hx₀_j := (TauCeti.mem_closedPolyhedron_iff.mp hx₀_cl) j
    simp only [x₁, inner_add_left, real_inner_smul_left]
    have h1 := mul_le_mul_of_nonneg_left hx₀_j (sub_nonneg.mpr ht_le1)
    have h2 := mul_lt_mul_of_pos_left (hxb_p.2.2 j hj) ht_pos
    linarith
  have hw₁ : 0 < w x₁ := hw_pos x₁ hx₁_open
  let c₀ : ℝ := (w x₁ * (f x₁) ^ 2) / 2
  rw [setIntegral_simplexFace_eq_hyperplane T i (fun x ↦ w x * (f x) ^ 2)]
  let F_pre := (facetHyperplaneMap T i) ⁻¹' simplexFace T i
  have hF_comp : IsCompact F_pre := facetHyperplaneMap_preimage_simplexFace_compact T i
  obtain ⟨y₁, hy₁_map, hy₁_int⟩ := openSimplexFace_mem_interior_preimage T i hx₁_open
  let g : (ℝ ∙ simplexOutwardNormal T i)ᗮ → ℝ := fun y ↦
    w (facetHyperplaneMap T i y) * (f (facetHyperplaneMap T i y)) ^ 2
  have hg_cont : ContinuousOn g F_pre :=
    (hw_cont.comp (facetHyperplaneMap_isometry T i).continuous.continuousOn (fun _ hy ↦ hy)).mul
      ((hf_cont.comp (facetHyperplaneMap_isometry T i).continuous.continuousOn
        (fun _ hy ↦ hy)).pow 2)
  have hg_cwa : ContinuousAt g y₁ :=
    (hg_cont y₁ (interior_subset hy₁_int)).continuousAt (mem_interior_iff_mem_nhds.mp hy₁_int)
  have hg_y₁ : c₀ < g y₁ := by
    have heq : g y₁ = w x₁ * (f x₁) ^ 2 := by dsimp only [g]; rw [hy₁_map]
    rw [heq]; exact half_lt_self (mul_pos hw₁ (sq_pos_of_ne_zero ht_ne))
  obtain ⟨δ₁, hδ₁, hδ₁_ball⟩ := Metric.mem_nhds_iff.mp
    (hg_cwa.preimage_mem_nhds ((isOpen_lt continuous_const continuous_id).mem_nhds hg_y₁))
  obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy₁_int)
  let B := Metric.ball y₁ (min δ₁ δ₂)
  have hB_sub : B ⊆ F_pre := fun y hy ↦
    hδ₂_sub (Metric.ball_subset_ball (min_le_right _ _) hy)
  have hB_fin : volume B ≠ ⊤ := ne_top_of_le_ne_top hF_comp.measure_lt_top.ne (measure_mono hB_sub)
  have hB_real : 0 < volume.real B := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume y₁ (lt_min hδ₁ hδ₂)).ne' hB_fin
  have hint_F : IntegrableOn g F_pre volume := hg_cont.integrableOn_compact hF_comp
  have hnn_F : ∀ᵐ y ∂volume.restrict F_pre, 0 ≤ g y :=
    (ae_restrict_iff' hF_comp.measurableSet).mpr (.of_forall fun y hy ↦
      mul_nonneg (hw_nn _ hy) (sq_nonneg _))
  calc 0 < c₀ * volume.real B := mul_pos (half_pos (mul_pos hw₁ (sq_pos_of_ne_zero ht_ne))) hB_real
    _ = ∫ _ in B, c₀ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ y in B, g y := setIntegral_mono_on (integrableOn_const hB_fin) (hint_F.mono_set hB_sub)
        Metric.isOpen_ball.measurableSet fun y hy ↦
          (hδ₁_ball (Metric.ball_subset_ball (min_le_left _ _) hy)).le
    _ ≤ ∫ y in F_pre, g y := setIntegral_mono_set hint_F hnn_F hB_sub.eventuallySubset

/-- `0 < ∫_{simplexFace T i} (f x)^2 ∂μHE[d - 1]` when `f` is continuous on `simplexFace T i` and
nonzero at some point of `simplexFace T i`. -/
theorem setIntegral_simplexFace_sq_pos_of_continuousOn [NeZero d] (T : MeshSimplex[d])
    (i : Fin (d + 1)) {f : Euc[d] → ℝ} (hf : ContinuousOn f (simplexFace T i))
    {x₀ : Euc[d]} (hx₀ : x₀ ∈ simplexFace T i) (hf_ne : f x₀ ≠ 0) :
    0 < ∫ x in simplexFace T i, (f x) ^ 2 ∂μHE[d - 1] := by
  simpa using setIntegral_simplexFace_weighted_sq_pos T i (w := fun _ ↦ (1 : ℝ))
    continuousOn_const (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_lt_one) hf hx₀ hf_ne

/-- `0 < (μHE[d - 1]).real (simplexFace T i)` for every `d`-simplex (`d ≥ 1`) and facet `i`. -/
theorem hausdorffMeasure_real_simplexFace_pos [NeZero d] (T : MeshSimplex[d]) (i : Fin (d + 1)) :
    0 < (μHE[d - 1] : Measure Euc[d]).real (simplexFace T i) := by
  let j₀ : Fin (d + 1) := if i = 0 then ⟨1, Nat.succ_lt_succ (NeZero.pos d)⟩ else 0
  have hj₀ : j₀ ≠ i := by
    dsimp only [j₀]; split_ifs with h
    · simp [h, Fin.ext_iff]
    · exact Ne.symm h
  have hx₀ : T.points j₀ ∈ simplexFace T i := ⟨T.point_mem_closedInterior _, by
    change barycentricCoord T i _ = 0
    rw [barycentricCoord_apply_vertex, ite_eq_right_iff.mpr fun h ↦ (hj₀.symm h).elim]⟩
  simpa [setIntegral_const, smul_eq_mul] using
    setIntegral_simplexFace_sq_pos_of_continuousOn T i (f := fun _ ↦ (1 : ℝ))
      continuousOn_const hx₀ one_ne_zero

/-- **Exact facet Hausdorff change-of-variables along `simplexChart T`**: for any `g : Euc[d] → ℝ`,
`∫ x in simplexFace T i, g x ∂μHE[d - 1] = ((μHE[d - 1]).real (simplexFace T i) /
(μHE[d - 1]).real (simplexFace (refSimplex d) i)) *
∫ u in simplexFace (refSimplex d) i, g (simplexChart T u) ∂μHE[d - 1]`. -/
theorem setIntegral_simplexFace_simplexChart [NeZero d] (T : MeshSimplex[d]) (i : Fin (d + 1))
    (g : Euc[d] → ℝ) :
    ∫ x in simplexFace T i, g x ∂μHE[d - 1] =
      ((μHE[d - 1] : Measure Euc[d]).real (simplexFace T i) /
          (μHE[d - 1] : Measure Euc[d]).real (simplexFace (refSimplex d) i)) *
        ∫ u in simplexFace (refSimplex d) i, g (simplexChart T u) ∂μHE[d - 1] := by
  let νHat := simplexOutwardNormal (refSimplex d) i
  let cHat := simplexFacetThreshold (refSimplex d) i
  let ν := simplexOutwardNormal T i
  let c := simplexFacetThreshold T i
  let H1 := (ℝ ∙ νHat)ᗮ
  let H2 := (ℝ ∙ ν)ᗮ
  have hνHat0 : νHat ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_simplexOutwardNormal]; exact one_ne_zero)
  have hν0 : ν ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_simplexOutwardNormal]; exact one_ne_zero)
  have hfact : Fact (Module.finrank ℝ Euc[d] = (d - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact (Nat.sub_add_cancel (NeZero.pos d)).symm⟩
  have hdim1 : Module.finrank ℝ H1 = d - 1 := Submodule.finrank_orthogonal_span_singleton hνHat0
  have hdim2 : Module.finrank ℝ H2 = d - 1 := Submodule.finrank_orthogonal_span_singleton hν0
  have hhyp : ∀ u : Euc[d], ⟪simplexChart T u, ν⟫ = c ↔ ⟪u, νHat⟫ = cHat := fun u ↦ by
    have hbc := barycentricCoord_simplexChart T i u
    constructor <;> intro h
    · rw [← barycentricCoord_eq_zero_iff_inner_eq (refSimplex d) i, ← hbc,
        barycentricCoord_eq_zero_iff_inner_eq T i]
      exact h
    · rw [← barycentricCoord_eq_zero_iff_inner_eq T i, hbc,
        barycentricCoord_eq_zero_iff_inner_eq (refSimplex d) i]
      exact h
  have hmem_hyp : ∀ u : Euc[d], ⟪u, νHat⟫ = cHat → simplexChart T u - c • ν ∈ H2 := fun u hu ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_simplexOutwardNormal T i, (hhyp u).mpr hu]; ring
  let v₀ : H2 := ⟨simplexChart T (cHat • νHat) - c • ν, hmem_hyp (cHat • νHat)
    (by rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_simplexOutwardNormal]; ring)⟩
  have hlin_mem : ∀ y : H1, (simplexChart T).linear y.val ∈ H2 := fun y ↦ by
    have hy_o : ⟪(y : Euc[d]), νHat⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
    have h1 := hmem_hyp (cHat • νHat + y.val) (by
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        show ‖νHat‖ = 1 from norm_simplexOutwardNormal _ _, hy_o]; ring)
    have hdiff := (simplexChart T).map_vadd (cHat • νHat) y.val
    simp only [vadd_eq_add, add_comm] at hdiff
    have h2 : simplexChart T (cHat • νHat + y.val) - c • ν =
        v₀.val + (simplexChart T).linear y.val := by
      have : simplexChart T (cHat • νHat + y.val) =
          (simplexChart T).linear y.val + simplexChart T (cHat • νHat) := by
        simpa [add_comm] using hdiff
      rw [this]; dsimp only [v₀]; abel
    rw [h2] at h1; exact (Submodule.add_mem_iff_right H2 v₀.property).mp h1
  have hlin_inv_mem : ∀ z : H2, (simplexChart T).linear.symm z.val ∈ H1 := fun z ↦ by
    have hz_o : ⟪(z : Euc[d]), ν⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.property
    let u₀ := (simplexChart T).symm (c • ν)
    have hu₀ : ⟪u₀, νHat⟫ = cHat := (hhyp u₀).mp (by
      change ⟪simplexChart T ((simplexChart T).symm (c • ν)), ν⟫ = c
      rw [AffineEquiv.apply_symm_apply, real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_simplexOutwardNormal]; ring)
    have hdiff := (simplexChart T).symm.map_vadd (c • ν) z.val
    simp only [vadd_eq_add, add_comm] at hdiff
    have hu : ⟪(simplexChart T).symm (c • ν + z.val), νHat⟫ = cHat := (hhyp _).mp (by
      rw [AffineEquiv.apply_symm_apply, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, norm_simplexOutwardNormal, hz_o]; ring)
    have heq : (simplexChart T).symm (c • ν + z.val) = u₀ + (simplexChart T).linear.symm z.val := by
      have : (simplexChart T).symm (c • ν + z.val) =
          (simplexChart T).linear.symm z.val + (simplexChart T).symm (c • ν) := by
        simpa [add_comm] using hdiff
      rw [this]; dsimp only [u₀]; abel
    rw [heq, inner_add_left, hu₀] at hu
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (by linarith)
  let Lface : H1 ≃ₗ[ℝ] H2 :=
    { toFun := fun y ↦ ⟨(simplexChart T).linear y.val, hlin_mem y⟩
      invFun := fun z ↦ ⟨(simplexChart T).linear.symm z.val, hlin_inv_mem z⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
      left_inv := fun y ↦ Subtype.ext ((simplexChart T).linear.symm_apply_apply y.val)
      right_inv := fun z ↦ Subtype.ext ((simplexChart T).linear.apply_symm_apply z.val) }
  let Aface : H1 ≃ᵃ[ℝ] H2 :=
    { toFun := fun y ↦ v₀ + Lface y, invFun := fun z ↦ Lface.symm (z - v₀),
      left_inv := fun y ↦ by simp, right_inv := fun z ↦ by simp, linear := Lface,
      map_vadd' := fun p v ↦ by
        change v₀ + Lface (v + p) = Lface v + (v₀ + Lface p)
        rw [map_add]; abel }
  have hcomp_face : ∀ y : H1, facetHyperplaneMap T i (Aface y) =
      simplexChart T (facetHyperplaneMap (refSimplex d) i y) := fun y ↦ by
    have hdiff := (simplexChart T).map_vadd (cHat • νHat) y.val
    simp only [vadd_eq_add, add_comm] at hdiff
    have hL : (Lface y : Euc[d]) = (simplexChart T).linear y.val := rfl
    have hA : (Aface y : Euc[d]) = v₀.val + (Lface y : Euc[d]) := rfl
    change c • ν + (Aface y : Euc[d]) = simplexChart T (cHat • νHat + y.val)
    rw [hA, hL, show v₀.val = simplexChart T (cHat • νHat) - c • ν from rfl,
      show simplexChart T (cHat • νHat + y.val) =
        (simplexChart T).linear y.val + simplexChart T (cHat • νHat) by
        simpa [add_comm] using hdiff]
    abel
  have hpre_eq : (facetHyperplaneMap (refSimplex d) i) ⁻¹' simplexFace (refSimplex d) i =
      Aface ⁻¹' ((facetHyperplaneMap T i) ⁻¹' simplexFace T i) := by
    ext y; simp only [mem_preimage, hcomp_face]
    have himg : simplexFace T i = simplexChart T '' simplexFace (refSimplex d) i := by
      ext x; constructor
      · rintro ⟨hx1, hx2⟩
        refine ⟨(simplexChart T).symm x, ⟨?_, ?_⟩, AffineEquiv.apply_symm_apply _ x⟩
        · rw [← image_closedInterior_simplexChart T] at hx1
          obtain ⟨u, hu, hux⟩ := hx1; rw [← hux, AffineEquiv.symm_apply_apply]; exact hu
        · change barycentricCoord (refSimplex d) i ((simplexChart T).symm x) = 0
          rw [← barycentricCoord_simplexChart T i, AffineEquiv.apply_symm_apply]; exact hx2
      · rintro ⟨u, hu, rfl⟩
        refine ⟨image_closedInterior_simplexChart T ▸ mem_image_of_mem _ hu.1, ?_⟩
        change barycentricCoord T i (simplexChart T u) = 0
        rw [barycentricCoord_simplexChart T i]; exact hu.2
    rw [himg, (simplexChart T).injective.mem_set_image]
  let U : H1 ≃ₗᵢ[ℝ] H2 := (stdOrthonormalBasis ℝ H1).equiv (stdOrthonormalBasis ℝ H2)
    (finCongr (hdim1.trans hdim2.symm))
  let Tlin : H1 ≃ₗ[ℝ] H1 := Lface.trans U.symm.toLinearEquiv
  let J : ℝ := |LinearMap.det Tlin.symm.toLinearMap|
  have hJ_pos : 0 < J := abs_pos.mpr (LinearEquiv.isUnit_det' Tlin.symm).ne_zero
  have hmap_vol : Measure.map Aface (volume : Measure H1) =
      ENNReal.ofReal J • (volume : Measure H2) := by
    have hA_eq : (Aface : H1 → H2) =
        (fun z : H2 ↦ v₀ + z) ∘ ⇑U ∘ ⇑Tlin.toContinuousLinearEquiv := by
      ext y; simp [Aface, Tlin]
    have hmap1 := Measure.map_map (continuous_const_add v₀).measurable
      (U.continuous.comp Tlin.toContinuousLinearEquiv.continuous).measurable
        (μ := (volume : Measure H1))
    have hmap2 := Measure.map_map U.continuous.measurable
      Tlin.toContinuousLinearEquiv.continuous.measurable (μ := (volume : Measure H1))
    rw [hA_eq, ← hmap1, ← hmap2]
    have hT_map : Measure.map (⇑Tlin.toContinuousLinearEquiv) (volume : Measure H1) =
        ENNReal.ofReal J • (volume : Measure H1) := by
      ext s hs
      rw [Measure.map_apply Tlin.toContinuousLinearEquiv.continuous.measurable hs,
        show (⇑Tlin.toContinuousLinearEquiv : H1 → H1) ⁻¹' s = Tlin ⁻¹' s from rfl,
        Measure.addHaar_preimage_linearEquiv volume Tlin s, smul_apply, smul_eq_mul]
    rw [hT_map, Measure.map_smul (hf := U.continuous.aemeasurable),
      U.measurePreserving.map_eq,
      Measure.map_smul (hf := (continuous_const_add v₀).aemeasurable),
      (measurePreserving_add_left (volume : Measure H2) v₀).map_eq]
  have hchange : ∀ f : Euc[d] → ℝ, ∫ x in simplexFace T i, f x ∂μHE[d - 1] =
      J⁻¹ * ∫ u in simplexFace (refSimplex d) i, f (simplexChart T u) ∂μHE[d - 1] := by
    intro f
    rw [setIntegral_simplexFace_eq_hyperplane T i f,
      setIntegral_simplexFace_eq_hyperplane (refSimplex d) i (fun u ↦ f (simplexChart T u))]
    have hA_homeo : MeasurableEmbedding Aface :=
      (Aface : H1 ≃ᵃ[ℝ] H2).toContinuousAffineEquiv.toHomeomorph.measurableEmbedding
    let F2 : Set H2 := (facetHyperplaneMap T i) ⁻¹' simplexFace T i
    have hF2_meas : MeasurableSet F2 :=
      (facetHyperplaneMap_isometry T i).continuous.measurable
        (isClosed_simplexFace T i).measurableSet
    have hmap_int : ∫ z in F2, f (facetHyperplaneMap T i z) ∂volume =
        ∫ y in F2, f (simplexChart T (facetHyperplaneMap (refSimplex d) i (Aface.symm y))) :=
      setIntegral_congr_fun hF2_meas fun z _ ↦ by
        rw [← hcomp_face (Aface.symm z), AffineEquiv.apply_symm_apply]
    have heq_pre : ∫ y in Aface ⁻¹' F2, f (simplexChart T (facetHyperplaneMap (refSimplex d) i y)) =
        ∫ z in F2, f (simplexChart T (facetHyperplaneMap (refSimplex d) i (Aface.symm z)))
          ∂(Measure.map Aface volume) := by
      let hfun : H2 → ℝ := fun z ↦
        f (simplexChart T (facetHyperplaneMap (refSimplex d) i (Aface.symm z)))
      have h1 := (hA_homeo.setIntegral_map (μ := (volume : Measure H1)) hfun F2).symm
      refine (setIntegral_congr_fun
        (hF2_meas.preimage (Aface : H1 ≃ᵃ[ℝ] H2).toContinuousAffineEquiv.continuous.measurable)
        fun y _ ↦ ?_).trans h1
      dsimp only [hfun]; rw [AffineEquiv.symm_apply_apply]
    have hmain : ∫ y in Aface ⁻¹' F2, f (simplexChart T (facetHyperplaneMap (refSimplex d) i y)) =
        J * ∫ z in F2, f (facetHyperplaneMap T i z) := by
      rw [heq_pre, hmap_vol, Measure.restrict_smul, integral_smul_measure,
        ENNReal.toReal_ofReal hJ_pos.le, smul_eq_mul, ← hmap_int]
    change ∫ z in F2, f (facetHyperplaneMap T i z) =
      J⁻¹ * ∫ y in (facetHyperplaneMap (refSimplex d) i) ⁻¹' simplexFace (refSimplex d) i,
        f (simplexChart T (facetHyperplaneMap (refSimplex d) i y))
    rw [hpre_eq, hmain]; field_simp [hJ_pos.ne']
  have h1 : (μHE[d - 1] : Measure Euc[d]).real (simplexFace T i) =
      J⁻¹ * (μHE[d - 1] : Measure Euc[d]).real (simplexFace (refSimplex d) i) := by
    simpa [setIntegral_const, smul_eq_mul] using hchange (fun _ ↦ (1 : ℝ))
  have href_pos := hausdorffMeasure_real_simplexFace_pos (refSimplex d) i
  have hJ_inv_eq : J⁻¹ = (μHE[d - 1] : Measure Euc[d]).real (simplexFace T i) /
      (μHE[d - 1] : Measure Euc[d]).real (simplexFace (refSimplex d) i) := by
    rw [h1]; field_simp [href_pos.ne']
  rw [← hJ_inv_eq]; exact hchange g

/-- **Uniform affine-invariant face-bubble $L^2$-coercivity**: there exists `c > 0` depending only
on `(d, k)` such that `c * ∫_{F_i} r^2 ∂μHE[d-1] ≤ ∫_{F_i} b_{T,i} r^2 ∂μHE[d-1]` for every
simplex `T`, facet `i`, and `r ∈ Module.polyFunSubmodule Euc[d] k`. -/
theorem exists_faceBubble_l2_coercive (d k : ℕ) [NeZero d] :
    ∃ c > 0, ∀ (T : MeshSimplex[d]) (i : Fin (d + 1)) (r : Euc[d] → ℝ),
      r ∈ Module.polyFunSubmodule Euc[d] k →
      c * ∫ x in simplexFace T i, (r x) ^ 2 ∂μHE[d - 1] ≤
        ∫ x in simplexFace T i, simplexFaceBubble T i x * (r x) ^ 2 ∂μHE[d - 1] := by
  classical
  have hper_i : ∀ i : Fin (d + 1), ∃ c > 0, ∀ (r : Euc[d] → ℝ),
      r ∈ Module.polyFunSubmodule Euc[d] k →
      c * ∫ u in simplexFace (refSimplex d) i, (r u) ^ 2 ∂μHE[d - 1] ≤
        ∫ u in simplexFace (refSimplex d) i,
          simplexFaceBubble (refSimplex d) i u * (r u) ^ 2 ∂μHE[d - 1] := by
    intro i
    let FHat := simplexFace (refSimplex d) i
    let F_pre := (facetHyperplaneMap (refSimplex d) i) ⁻¹' FHat
    let νHat := simplexOutwardNormal (refSimplex d) i
    let cHat := simplexFacetThreshold (refSimplex d) i
    let H := (ℝ ∙ νHat)ᗮ
    let w : H → ℝ := fun y ↦
      simplexFaceBubble (refSimplex d) i (facetHyperplaneMap (refSimplex d) i y)
    have hw_cont : Continuous w :=
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (simplexFaceBubble_mem_polyFunSubmodule (refSimplex d) i)).1.continuous.comp
        (facetHyperplaneMap_isometry (refSimplex d) i).continuous
    have hF_int := facetHyperplaneMap_preimage_simplexFace_nonempty_interior (refSimplex d) i
    obtain ⟨c_i, hc_pos, hcoer⟩ := exists_weighted_sq_coercive_compact
      (facetHyperplaneMap_preimage_simplexFace_compact (refSimplex d) i) hw_cont.continuousOn
      k fun p hp hp_ne ↦ by
        have hex : ∃ y₀ ∈ interior F_pre, p y₀ ≠ 0 := by
          by_contra hall; push Not at hall
          have hInt : (interior (interior F_pre)).Nonempty := by rwa [interior_interior]
          exact hp_ne (polyFunSubmodule_eq_zero_of_eqOn_zero hInt hp hall)
        obtain ⟨y₀, hy₀_int, hy₀_nz⟩ := hex
        let π_aff : Euc[d] →ᵃ[ℝ] H :=
          { toFun := fun x ↦ H.orthogonalProjectionOnto (x - cHat • νHat)
            linear := (H.orthogonalProjectionOnto : Euc[d] →L[ℝ] H).toLinearMap
            map_vadd' := fun a b ↦ by
              change H.orthogonalProjectionOnto ((b + a) - cHat • νHat) =
                H.orthogonalProjectionOnto b + H.orthogonalProjectionOnto (a - cHat • νHat)
              rw [add_sub_assoc, map_add, add_comm] }
        let r_ext : Euc[d] → ℝ := p ∘ π_aff
        have hr_ext_cont : Continuous r_ext :=
          (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp).1.continuous.comp
            (H.orthogonalProjectionOnto.continuous.comp (continuous_id.sub continuous_const))
        have hr_ext_map : ∀ y : H, r_ext (facetHyperplaneMap (refSimplex d) i y) = p y := fun y ↦ by
          change p (H.orthogonalProjectionOnto ((cHat • νHat + y.val) - cHat • νHat)) = p y
          rw [add_sub_cancel_left, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
        have hpos_face : 0 < ∫ u in FHat, simplexFaceBubble (refSimplex d) i u * (r_ext u) ^ 2
            ∂μHE[d - 1] := by
          refine setIntegral_simplexFace_weighted_sq_pos (refSimplex d) i
            (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
              (simplexFaceBubble_mem_polyFunSubmodule (refSimplex d) i)).1.continuous.continuousOn
            (fun u hu ↦ simplexFaceBubble_nonneg_of_mem_closedInterior hu.1)
            (fun u hu ↦ simplexFaceBubble_pos_of_mem_openSimplexFace hu)
            hr_ext_cont.continuousOn (mem_preimage.mp (interior_subset hy₀_int)) ?_
          rw [hr_ext_map]; exact hy₀_nz
        rw [setIntegral_simplexFace_eq_hyperplane (refSimplex d) i] at hpos_face
        simpa [w, hr_ext_map] using hpos_face
    refine ⟨c_i, hc_pos, fun r hr ↦ ?_⟩
    rw [setIntegral_simplexFace_eq_hyperplane (refSimplex d) i,
      setIntegral_simplexFace_eq_hyperplane (refSimplex d) i]
    exact hcoer (r ∘ facetHyperplaneMap (refSimplex d) i)
      (comp_affineMap_mem_polyFunSubmodule (facetHyperplaneMap (refSimplex d) i) hr)
  choose c_fam hc_pos_fam hc_bound_fam using hper_i
  let c : ℝ := Finset.univ.inf' Finset.univ_nonempty c_fam
  refine ⟨c, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hc_pos_fam i,
    fun T i r hr ↦ ?_⟩
  rw [setIntegral_simplexFace_simplexChart T i (fun x ↦ (r x) ^ 2),
    setIntegral_simplexFace_simplexChart T i (fun x ↦ simplexFaceBubble T i x * (r x) ^ 2)]
  have hratio_nn : 0 ≤ (μHE[d - 1] : Measure Euc[d]).real (simplexFace T i) /
      (μHE[d - 1] : Measure Euc[d]).real (simplexFace (refSimplex d) i) :=
    div_nonneg measureReal_nonneg measureReal_nonneg
  have heq : (fun u ↦ simplexFaceBubble T i (simplexChart T u) * (r (simplexChart T u)) ^ 2) =
      fun u ↦ simplexFaceBubble (refSimplex d) i u * ((r ∘ simplexChart T) u) ^ 2 := by
    ext u; rw [simplexFaceBubble_simplexChart]; rfl
  rw [heq]
  have h1 := hc_bound_fam i (r ∘ simplexChart T) ((comp_simplexChart_mem_polyFunSubmodule T).mpr hr)
  have h2 : c * ∫ u in simplexFace (refSimplex d) i, (r (simplexChart T u)) ^ 2 ∂μHE[d - 1] ≤
      c_fam i * ∫ u in simplexFace (refSimplex d) i, (r (simplexChart T u)) ^ 2 ∂μHE[d - 1] :=
    mul_le_mul_of_nonneg_right (Finset.inf'_le c_fam (Finset.mem_univ i))
      (integral_nonneg fun _ ↦ sq_nonneg _)
  calc c * (((μHE[d - 1] : Measure Euc[d]).real (simplexFace T i) /
          (μHE[d - 1] : Measure Euc[d]).real (simplexFace (refSimplex d) i)) *
        ∫ u in simplexFace (refSimplex d) i, (r (simplexChart T u)) ^ 2 ∂μHE[d - 1])
      = ((μHE[d - 1] : Measure Euc[d]).real (simplexFace T i) /
          (μHE[d - 1] : Measure Euc[d]).real (simplexFace (refSimplex d) i)) *
        (c * ∫ u in simplexFace (refSimplex d) i, (r (simplexChart T u)) ^ 2 ∂μHE[d - 1]) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h2.trans h1) hratio_nn

/-- Exact relation between simplex volume, altitude, and facet Hausdorff area:
`simplexAltitude T i * (μHE[d - 1]).real (simplexFace T i) = d * volume.real T.closedInterior`. -/
theorem simplexAltitude_mul_hausdorffMeasure_simplexFace [NeZero d] (T : MeshSimplex[d])
    (i : Fin (d + 1)) :
    simplexAltitude T i * (μHE[d - 1] : Measure Euc[d]).real (simplexFace T i) =
      (d : ℝ) * volume.real T.closedInterior := by
  simpa [setIntegral_const, smul_eq_mul, mul_comm] using
    simplexAltitude_mul_setIntegral_simplexFace_sq T i (p := fun _ ↦ (1 : ℝ)) contDiff_const

/-- Every simplex altitude is bounded above by the simplex diameter:
`simplexAltitude T i ≤ Metric.diam T.closedInterior`. -/
theorem simplexAltitude_le_diam [NeZero d] (T : MeshSimplex[d]) (i : Fin (d + 1)) :
    simplexAltitude T i ≤ Metric.diam T.closedInterior := by
  let j₀ : Fin (d + 1) := if i = 0 then ⟨1, Nat.succ_lt_succ (NeZero.pos d)⟩ else 0
  have hj₀ : j₀ ≠ i := by
    dsimp only [j₀]; split_ifs with h
    · simp [h, Fin.ext_iff]
    · exact Ne.symm h
  have hj₀_face : T.points j₀ ∈ simplexFace T i := ⟨T.point_mem_closedInterior j₀, by
    change barycentricCoord T i (T.points j₀) = 0
    rw [barycentricCoord_apply_vertex, ite_eq_right_iff.mpr fun h ↦ (hj₀.symm h).elim]⟩
  have h_eq : simplexAltitude T i = ⟪T.points j₀ - T.points i, simplexOutwardNormal T i⟫ := by
    simpa using (inner_sub_vertex_simplexOutwardNormal_of_mem_simplexFace T i i hj₀_face).symm
  have hle := real_inner_le_norm (T.points j₀ - T.points i) (simplexOutwardNormal T i)
  rw [← h_eq, norm_simplexOutwardNormal T i, mul_one, ← dist_eq_norm] at hle
  exact hle.trans (Metric.dist_le_diam_of_mem (isBounded_closedInterior T)
    (T.point_mem_closedInterior j₀) (T.point_mem_closedInterior i))

/-- Shape-regular lower bound on `(μHE[d - 1]).real (simplexFace T i)`. -/
theorem hausdorffMeasure_real_simplexFace_ge [NeZero d] {T : MeshSimplex[d]} {σ : ℝ}
    (hσ : IsShapeRegularSimplex T σ) (i : Fin (d + 1)) :
    ((d : ℝ) * volume.real (Metric.ball (0 : Euc[d]) 1) / (max σ 1) ^ d) *
        (Metric.diam T.closedInterior) ^ (d - 1) ≤
      (μHE[d - 1] : Measure Euc[d]).real (simplexFace T i) := by
  have hrho := simplexInradius_pos T
  have hdiam := diam_closedInterior_pos T
  have hsig1 : 1 ≤ max σ 1 := le_max_right _ _
  have hrho_ge : Metric.diam T.closedInterior / max σ 1 ≤ simplexInradius T := by
    rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one hsig1)]
    exact (isShapeRegularSimplex_iff.mp hσ).trans
      ((mul_le_mul_of_nonneg_right (le_max_left σ 1) hrho.le).trans_eq (mul_comm _ _))
  have hball_vol : volume.real (Metric.closedBall (simplexIncenter T) (simplexInradius T)) =
      (simplexInradius T) ^ d * volume.real (Metric.ball (0 : Euc[d]) 1) := by
    simpa [finrank_euclideanSpace_fin] using
      Measure.addHaar_real_closedBall volume (simplexIncenter T) hrho.le
  have hvol_ge : (Metric.diam T.closedInterior / max σ 1) ^ d *
        volume.real (Metric.ball (0 : Euc[d]) 1) ≤ volume.real T.closedInterior := by
    calc (Metric.diam T.closedInterior / max σ 1) ^ d * volume.real (Metric.ball (0 : Euc[d]) 1)
        ≤ (simplexInradius T) ^ d * volume.real (Metric.ball (0 : Euc[d]) 1) := by
          gcongr
      _ = volume.real (Metric.closedBall (simplexIncenter T) (simplexInradius T)) := hball_vol.symm
      _ ≤ volume.real T.closedInterior :=
          measureReal_mono (closedBall_simplexIncenter_subset_closedInterior T)
            (isCompact_closedInterior T).measure_lt_top.ne
  have hid := simplexAltitude_mul_hausdorffMeasure_simplexFace T i
  have halt_le := simplexAltitude_le_diam T i
  have hpow_eq : (Metric.diam T.closedInterior) ^ d =
      Metric.diam T.closedInterior * (Metric.diam T.closedInterior) ^ (d - 1) := by
    cases d with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ m => simp [pow_succ']
  calc ((d : ℝ) * volume.real (Metric.ball (0 : Euc[d]) 1) / (max σ 1) ^ d) *
          (Metric.diam T.closedInterior) ^ (d - 1)
      = ((d : ℝ) * ((Metric.diam T.closedInterior / max σ 1) ^ d *
            volume.real (Metric.ball (0 : Euc[d]) 1))) / Metric.diam T.closedInterior := by
          rw [div_pow, hpow_eq]; field_simp [hdiam.ne']
    _ ≤ ((d : ℝ) * volume.real T.closedInterior) / Metric.diam T.closedInterior := by gcongr
    _ = (simplexAltitude T i * (μHE[d - 1] : Measure Euc[d]).real (simplexFace T i)) /
          Metric.diam T.closedInterior := by rw [hid]
    _ ≤ (Metric.diam T.closedInterior *
            (μHE[d - 1] : Measure Euc[d]).real (simplexFace T i)) /
          Metric.diam T.closedInterior := by gcongr
    _ = (μHE[d - 1] : Measure Euc[d]).real (simplexFace T i) := by field_simp [hdiam.ne']

/-- Shape-regular reference-facet evaluation bound: pulling back along `simplexChart T` and
projecting onto facet `i` bounds `g(û)^2 ≤ C * ∫_{F̂_i} g^2` uniformly in `T` under
`IsShapeRegularSimplex T σ`. -/
theorem exists_face_eval_sq_le_l2_ref (d k : ℕ) [NeZero d] (σ : ℝ) :
    ∃ C_fmax ≥ (0 : ℝ), ∀ (i : Fin (d + 1)) (g : Euc[d] → ℝ),
      g ∈ Module.polyFunSubmodule Euc[d] k →
      ∀ u ∈ (refSimplex d).closedInterior, ∀ {T : MeshSimplex[d]}, IsShapeRegularSimplex T σ →
        (g ((simplexChart T).symm (faceHyperplaneProj T i (simplexChart T u)))) ^ 2 ≤
          C_fmax * ∫ w in simplexFace (refSimplex d) i, (g w) ^ 2 ∂μHE[d - 1] := by
  classical
  have hper_i : ∀ i : Fin (d + 1), ∃ C_face ≥ (0 : ℝ), ∀ (g : Euc[d] → ℝ),
      g ∈ Module.polyFunSubmodule Euc[d] k →
      ∀ u ∈ (refSimplex d).closedInterior, ∀ {T : MeshSimplex[d]}, IsShapeRegularSimplex T σ →
        (g ((simplexChart T).symm (faceHyperplaneProj T i (simplexChart T u)))) ^ 2 ≤
          C_face * ∫ w in simplexFace (refSimplex d) i, (g w) ^ 2 ∂μHE[d - 1] := by
    intro i
    let νHat := simplexOutwardNormal (refSimplex d) i
    let cHat := simplexFacetThreshold (refSimplex d) i
    let H := (ℝ ∙ νHat)ᗮ
    let F_pre := (facetHyperplaneMap (refSimplex d) i) ⁻¹' simplexFace (refSimplex d) i
    have hF_comp : IsCompact F_pre :=
      facetHyperplaneMap_preimage_simplexFace_compact (refSimplex d) i
    have hF_int := facetHyperplaneMap_preimage_simplexFace_nonempty_interior (refSimplex d) i
    let Kbig : Set H := Metric.closedBall 0 (1 + Real.sqrt 2 * max σ 1 + |cHat|)
    let P_H := Module.polyFunSubmodule H k
    let n := Module.finrank ℝ P_H
    let e : (Fin n → ℝ) ≃ₗ[ℝ] P_H := (Module.finBasis ℝ P_H).equivFun.symm
    let ιF : (Fin n → ℝ) →ₗ[ℝ] C(F_pre, ℝ) := (polyFunRestrictLM k F_pre).comp e.toLinearMap
    let ιBig : (Fin n → ℝ) →ₗ[ℝ] C(Kbig, ℝ) := (polyFunRestrictLM k Kbig).comp e.toLinearMap
    have _ : CompactSpace F_pre := isCompact_iff_compactSpace.mp hF_comp
    have _ : CompactSpace Kbig := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 _)
    have hιF_inj : Function.Injective ιF := fun v₁ v₂ hv ↦ e.injective <| Subtype.ext <|
      sub_eq_zero.mp <| polyFunSubmodule_eq_zero_of_eqOn_zero hF_int (e v₁ -
          e v₂).property fun y hy ↦
        sub_eq_zero.mpr (DFunLike.congr_fun hv ⟨y, hy⟩)
    obtain ⟨c_anti, _, hc_anti⟩ := ιF.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hιF_inj)
    obtain ⟨M_big, hMbig_pos, hMbig⟩ := ιBig.toContinuousLinearMap.bound
    obtain ⟨C_L1, hCL1_nn, hCL1⟩ :=
      polyFun_supNormOn_sq_le_l2 hF_comp.measurableSet hF_comp hF_int k
    refine ⟨(M_big * (c_anti : ℝ)) ^ 2 * C_L1, by positivity, fun g hg u hu {T} hσ ↦ ?_⟩
    set uHat := (simplexChart T).symm (faceHyperplaneProj T i (simplexChart T u))
    have huHat_hyp : ⟪uHat, νHat⟫ = cHat := by
      rw [← barycentricCoord_eq_zero_iff_inner_eq (refSimplex d) i,
        ← barycentricCoord_simplexChart T i uHat]
      change barycentricCoord T i (simplexChart T ((simplexChart T).symm
        (faceHyperplaneProj T i (simplexChart T u)))) = 0
      rw [AffineEquiv.apply_symm_apply, barycentricCoord_eq_zero_iff_inner_eq T i,
        faceHyperplaneProj_apply, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, norm_simplexOutwardNormal T i]
      ring
    have hyHat_orth : uHat - cHat • νHat ∈ H := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, norm_simplexOutwardNormal, huHat_hyp]; ring
    let yHat : H := ⟨uHat - cHat • νHat, hyHat_orth⟩
    have hyHat_map : facetHyperplaneMap (refSimplex d) i yHat = uHat := by
      dsimp [facetHyperplaneMap, yHat]; abel
    have hdiff_u : ‖uHat - u‖ ≤ Real.sqrt 2 * max σ 1 := by
      let x := simplexChart T u
      let j₀ : Fin (d + 1) := if i = 0 then ⟨1, Nat.succ_lt_succ (NeZero.pos d)⟩ else 0
      have hj₀ : j₀ ≠ i := by
        dsimp only [j₀]; split_ifs with h
        · simp [h, Fin.ext_iff]
        · exact Ne.symm h
      have h_abs_inner : |⟪x, simplexOutwardNormal T i⟫ - simplexFacetThreshold T i| ≤
          Metric.diam T.closedInterior := by
        rw [← inner_vertex_simplexOutwardNormal_of_ne T hj₀, ← inner_sub_left]
        refine (abs_real_inner_le_norm (x - T.points j₀) (simplexOutwardNormal T i)).trans ?_
        rw [norm_simplexOutwardNormal T i, mul_one, ← dist_eq_norm]
        exact Metric.dist_le_diam_of_mem (isBounded_closedInterior T)
          (image_closedInterior_simplexChart T ▸ mem_image_of_mem _ hu)
          (T.point_mem_closedInterior j₀)
      have hu_eq : uHat - u =
          (simplexChart T).toContinuousAffineEquiv.symm.toContinuousAffineMap.contLinear
          (-(⟪x, simplexOutwardNormal T i⟫ - simplexFacetThreshold T i) •
            simplexOutwardNormal T i) := by
        have hdiff := (simplexChart T).symm.map_vadd x
          (-(⟪x, simplexOutwardNormal T i⟫ - simplexFacetThreshold T i) • simplexOutwardNormal T i)
        simp only [vadd_eq_add] at hdiff
        have hsum : x + -(⟪x, simplexOutwardNormal T i⟫ - simplexFacetThreshold T i) •
            simplexOutwardNormal T i = faceHyperplaneProj T i x := by
          rw [faceHyperplaneProj_apply]; module
        change (simplexChart T).symm (faceHyperplaneProj T i x) - u = _
        rw [← hsum, add_comm x, hdiff,
          show (simplexChart T).symm x = u from AffineEquiv.symm_apply_apply _ u,
          add_sub_cancel_right]; rfl
      rw [hu_eq]
      have hL : ‖(simplexChart T).toContinuousAffineEquiv.symm.toContinuousAffineMap.contLinear‖ ≤
          Real.sqrt 2 * max σ 1 * (Metric.diam T.closedInterior)⁻¹ :=
        (norm_simplexChart_linear_symm_le hσ).trans (by gcongr; exact le_max_left σ 1)
      have hnorm_v : ‖-(⟪x, simplexOutwardNormal T i⟫ - simplexFacetThreshold T i) •
          simplexOutwardNormal T i‖ ≤ Metric.diam T.closedInterior := by
        rw [norm_smul, norm_neg, Real.norm_eq_abs, norm_simplexOutwardNormal T i, mul_one]
        exact h_abs_inner
      calc ‖(simplexChart T).toContinuousAffineEquiv.symm.toContinuousAffineMap.contLinear _‖
          ≤ ‖(simplexChart T).toContinuousAffineEquiv.symm.toContinuousAffineMap.contLinear‖ *
              ‖-(⟪x, simplexOutwardNormal T i⟫ - simplexFacetThreshold T i) •
                simplexOutwardNormal T i‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (Real.sqrt 2 * max σ 1 * (Metric.diam T.closedInterior)⁻¹) *
              Metric.diam T.closedInterior := mul_le_mul hL hnorm_v (norm_nonneg _) (by positivity)
        _ = Real.sqrt 2 * max σ 1 := by field_simp [(diam_closedInterior_pos T).ne']
    have hyHat_mem : yHat ∈ Kbig := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hcn : ‖-(cHat • νHat)‖ = |cHat| := by
        rw [norm_neg, norm_smul, Real.norm_eq_abs, norm_simplexOutwardNormal, mul_one]
      have htri1 := norm_add_le (u + (uHat - u)) (-(cHat • νHat))
      have htri2 := norm_add_le u (uHat - u)
      have hyHat_eq : (yHat : Euc[d]) = u + (uHat - u) + -(cHat • νHat) := by
        change uHat - cHat • νHat = _; abel
      calc ‖yHat‖ = ‖(yHat : Euc[d])‖ := rfl
        _ = ‖u + (uHat - u) + -(cHat • νHat)‖ := by rw [hyHat_eq]
        _ ≤ ‖u‖ + ‖uHat - u‖ + |cHat| := by linarith
        _ ≤ 1 + Real.sqrt 2 * max σ 1 + |cHat| := by linarith [refSimplex_norm_le_one hu]
    let gH : H → ℝ := g ∘ facetHyperplaneMap (refSimplex d) i
    have hgH : gH ∈ P_H :=
      comp_affineMap_mem_polyFunSubmodule (facetHyperplaneMap (refSimplex d) i) hg
    let v := e.symm ⟨gH, hgH⟩
    have hev : (e v).val = gH := congrArg Subtype.val (e.apply_symm_apply ⟨gH, hgH⟩)
    have hval_big : |g uHat| ≤ M_big * ‖v‖ :=
      (by simp [ιBig, hev, gH, hyHat_map, Real.norm_eq_abs] :
        |g uHat| = ‖ιBig v ⟨yHat, hyHat_mem⟩‖) ▸
          (ContinuousMap.norm_coe_le_norm _ _).trans (hMbig v)
    have hv_le : ‖v‖ ≤ (c_anti : ℝ) * ‖ιF v‖ := by
      simpa [dist_zero_right, map_zero] using hc_anti.le_mul_dist v 0
    have hιF_eq : ‖ιF v‖ = supNormOn F_pre gH :=
      (supNormOn_eq_norm_continuousMap (ιF v) fun y ↦ by simp [ιF, hev]).symm
    have hsq_g : (g uHat) ^ 2 ≤ (M_big * (c_anti : ℝ)) ^ 2 * (supNormOn F_pre gH) ^ 2 := by
      have h1 : |g uHat| ≤ M_big * (c_anti : ℝ) * supNormOn F_pre gH := by
        rw [← hιF_eq]; exact hval_big.trans (by nlinarith [hMbig_pos])
      simpa [sq_abs, mul_pow] using sq_le_sq' (by linarith [abs_nonneg (g uHat)]) h1
    rw [setIntegral_simplexFace_eq_hyperplane (refSimplex d) i]
    calc (g uHat) ^ 2 ≤ (M_big * (c_anti : ℝ)) ^ 2 * (supNormOn F_pre gH) ^ 2 := hsq_g
      _ ≤ (M_big * (c_anti : ℝ)) ^ 2 * (C_L1 * ∫ y in F_pre, (gH y) ^ 2) := by
          gcongr; exact hCL1 gH hgH
      _ = (M_big * (c_anti : ℝ)) ^ 2 * C_L1 * ∫ y in F_pre, (gH y) ^ 2 := by ring
  choose C_face hCface_nn hCface using hper_i
  let C_fmax : ℝ := Finset.univ.sup' Finset.univ_nonempty C_face
  refine ⟨C_fmax, (hCface_nn 0).trans (Finset.le_sup' C_face (Finset.mem_univ 0)),
    fun i g hg u hu {T} hσ ↦ (hCface i g hg u hu hσ).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (Finset.le_sup' C_face (Finset.mem_univ i))
    (integral_nonneg fun _ ↦ sq_nonneg _)

/-- **Shape-regular face-bubble bulk stability bound**: under `IsShapeRegularSimplex T σ`,
the face-extended bubble `b_{T,i} * faceNormalExtend T i r` satisfies
`‖b_{T,i} * rExt‖_{L^2(T)} + diam(T) * ‖∇(b_{T,i} * rExt)‖_{L^2(T)} ≤
C(d, k, σ) * √(diam T) * ‖r‖_{L^2(F_i)}` for all `r ∈ Module.polyFunSubmodule Euc[d] k`. -/
theorem exists_faceBubble_bulk_bound (d k : ℕ) [NeZero d] (σ : ℝ) :
    ∃ C > 0, ∀ {T : MeshSimplex[d]}, IsShapeRegularSimplex T σ →
      ∀ (i : Fin (d + 1)) (r : Euc[d] → ℝ), r ∈ Module.polyFunSubmodule Euc[d] k →
        Real.sqrt (∫ x in T.closedInterior,
            (simplexFaceBubble T i x * faceNormalExtend T i r x) ^ 2) +
          Metric.diam T.closedInterior *
            Real.sqrt (∫ x in T.closedInterior,
              ‖gradient (fun y ↦ simplexFaceBubble T i y * faceNormalExtend T i r y) x‖ ^ 2) ≤
        C * Real.sqrt (Metric.diam T.closedInterior) *
          Real.sqrt (∫ x in simplexFace T i, (r x) ^ 2 ∂μHE[d - 1]) := by
  classical
  let KHat := (refSimplex d).closedInterior
  have hK_int : (interior KHat).Nonempty := nonempty_interior_closedInterior (refSimplex d)
  obtain ⟨C_g, hCg_nn, hCg⟩ := exists_closedInterior_gradient_sq_le_supNormOn (d := d) (d + k) σ
  obtain ⟨C_fmax, hCfmax_nn, hCface⟩ := exists_face_eval_sq_le_l2_ref d k σ
  let F_max_area : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun i : Fin (d + 1) ↦ (μHE[d - 1] : Measure Euc[d]).real (simplexFace (refSimplex d) i)
  have hF_area_nn : 0 ≤ F_max_area :=
    measureReal_nonneg.trans (Finset.le_sup' (fun i ↦ (μHE[d - 1] : Measure Euc[d]).real
      (simplexFace (refSimplex d) i)) (Finset.mem_univ 0))
  let C0 : ℝ := Real.sqrt (C_fmax * F_max_area / (d : ℝ))
  let C : ℝ := C0 + C_g * C0 + 1
  refine ⟨C, by positivity, fun {T} hσ i r hr ↦ ?_⟩
  let q : Euc[d] → ℝ := fun x ↦ simplexFaceBubble T i x * faceNormalExtend T i r x
  have hq_mem : q ∈ Module.polyFunSubmodule Euc[d] (d + k) :=
    mul_mem_polyFunSubmodule (simplexFaceBubble_mem_polyFunSubmodule T i)
      (faceNormalExtend_mem_polyFunSubmodule T i hr)
  have hq_cont : Continuous q :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hq_mem).1.continuous
  have href_pos := hausdorffMeasure_real_simplexFace_pos (refSimplex d) i
  have hvol_bound : volume.real T.closedInterior *
      ∫ w in simplexFace (refSimplex d) i, (r (simplexChart T w)) ^ 2 ∂μHE[d - 1] ≤
      (F_max_area / (d : ℝ)) * Metric.diam T.closedInterior *
        ∫ x in simplexFace T i, (r x) ^ 2 ∂μHE[d - 1] := by
    have hid := simplexAltitude_mul_hausdorffMeasure_simplexFace T i
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    have hvol_le : volume.real T.closedInterior ≤
        Metric.diam T.closedInterior *
          (μHE[d - 1] : Measure Euc[d]).real (simplexFace T i) / d := by
      rw [le_div_iff₀ hd_pos, mul_comm _ (d : ℝ), ← hid]
      exact mul_le_mul_of_nonneg_right (simplexAltitude_le_diam T i) measureReal_nonneg
    have hcov := setIntegral_simplexFace_simplexChart T i (fun x ↦ (r x) ^ 2)
    have hint_r_eq : ((μHE[d - 1] : Measure Euc[d]).real (simplexFace T i)) *
        ∫ w in simplexFace (refSimplex d) i, (r (simplexChart T w)) ^ 2 ∂μHE[d - 1] =
        (μHE[d - 1] : Measure Euc[d]).real (simplexFace (refSimplex d) i) *
          ∫ x in simplexFace T i, (r x) ^ 2 ∂μHE[d - 1] := by
      rw [hcov]; field_simp [href_pos.ne']
    have hF_le : (μHE[d - 1] : Measure Euc[d]).real (simplexFace (refSimplex d) i) ≤ F_max_area :=
      Finset.le_sup' (fun j ↦ (μHE[d - 1] : Measure Euc[d]).real
        (simplexFace (refSimplex d) j)) (Finset.mem_univ i)
    calc volume.real T.closedInterior *
          ∫ w in simplexFace (refSimplex d) i, (r (simplexChart T w)) ^ 2 ∂μHE[d - 1]
        ≤ (Metric.diam T.closedInterior *
            (μHE[d - 1] : Measure Euc[d]).real (simplexFace T i) / d) *
          ∫ w in simplexFace (refSimplex d) i, (r (simplexChart T w)) ^ 2 ∂μHE[d - 1] :=
          mul_le_mul_of_nonneg_right hvol_le (integral_nonneg fun _ ↦ sq_nonneg _)
      _ = (Metric.diam T.closedInterior / d) *
            ((μHE[d - 1] : Measure Euc[d]).real (simplexFace (refSimplex d) i) *
              ∫ x in simplexFace T i, (r x) ^ 2 ∂μHE[d - 1]) := by rw [← hint_r_eq]; ring
      _ ≤ (Metric.diam T.closedInterior / d) *
            (F_max_area * ∫ x in simplexFace T i, (r x) ^ 2 ∂μHE[d - 1]) := by gcongr
      _ = (F_max_area / (d : ℝ)) * Metric.diam T.closedInterior *
            ∫ x in simplexFace T i, (r x) ^ 2 ∂μHE[d - 1] := by ring
  have hsup_q : supNormOn T.closedInterior q ^ 2 ≤
      C_fmax * ∫ w in simplexFace (refSimplex d) i, (r (simplexChart T w)) ^ 2 ∂μHE[d - 1] := by
    have hle_pt : ∀ u ∈ KHat, (q (simplexChart T u)) ^ 2 ≤
        C_fmax * ∫ w in simplexFace (refSimplex d) i, (r (simplexChart T w)) ^ 2 ∂μHE[d - 1] := by
      intro u hu
      have hxT : simplexChart T u ∈ T.closedInterior :=
        image_closedInterior_simplexChart T ▸ mem_image_of_mem _ hu
      have hb0 := simplexFaceBubble_nonneg_of_mem_closedInterior (i := i) hxT
      have hb1 := simplexFaceBubble_le_one_of_mem_closedInterior (i := i) hxT
      have hrext := hCface i (r ∘ simplexChart T)
        ((comp_simplexChart_mem_polyFunSubmodule T).mpr hr)
        u hu hσ
      have hpt_eq : (r ∘ simplexChart T)
          ((simplexChart T).symm (faceHyperplaneProj T i (simplexChart T u))) =
          faceNormalExtend T i r (simplexChart T u) := by simp [faceNormalExtend_apply]
      rw [hpt_eq] at hrext
      calc (q (simplexChart T u)) ^ 2
          = simplexFaceBubble T i (simplexChart T u) ^ 2 *
              (faceNormalExtend T i r (simplexChart T u)) ^ 2 := by dsimp only [q]; ring
        _ ≤ 1 * (faceNormalExtend T i r (simplexChart T u)) ^ 2 :=
            mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
        _ = (faceNormalExtend T i r (simplexChart T u)) ^ 2 := one_mul _
        _ ≤ _ := hrext
    have hsup_le : supNormOn T.closedInterior q ≤
        Real.sqrt (C_fmax * ∫ w in simplexFace (refSimplex d) i,
          (r (simplexChart T w)) ^ 2 ∂μHE[d - 1]) := by
      rw [← image_closedInterior_simplexChart T, supNormOn_image_comp]
      refine supNormOn_le_of_forall (hK_int.mono interior_subset) fun u hu ↦
        Real.le_sqrt_of_sq_le (by simpa [sq_abs] using hle_pt u hu)
    exact (sq_le_sq' (by linarith [supNormOn_nonneg (K := T.closedInterior) q]) hsup_le).trans_eq
      (Real.sq_sqrt (mul_nonneg hCfmax_nn (integral_nonneg fun _ ↦ sq_nonneg _)))
  have hvol_sup : volume.real T.closedInterior * supNormOn T.closedInterior q ^ 2 ≤
      C0 ^ 2 * Metric.diam T.closedInterior * ∫ x in simplexFace T i, (r x) ^ 2 ∂μHE[d - 1] := by
    have hC0_sq : C0 ^ 2 = C_fmax * F_max_area / (d : ℝ) :=
      Real.sq_sqrt (div_nonneg (mul_nonneg hCfmax_nn hF_area_nn) (Nat.cast_nonneg d))
    calc volume.real T.closedInterior * supNormOn T.closedInterior q ^ 2
        ≤ volume.real T.closedInterior * (C_fmax *
            ∫ w in simplexFace (refSimplex d) i, (r (simplexChart T w)) ^ 2 ∂μHE[d - 1]) :=
          mul_le_mul_of_nonneg_left hsup_q measureReal_nonneg
      _ = C_fmax * (volume.real T.closedInterior *
            ∫ w in simplexFace (refSimplex d) i, (r (simplexChart T w)) ^ 2 ∂μHE[d - 1]) := by ring
      _ ≤ C_fmax * ((F_max_area / (d : ℝ)) * Metric.diam T.closedInterior *
            ∫ x in simplexFace T i, (r x) ^ 2 ∂μHE[d - 1]) :=
          mul_le_mul_of_nonneg_left hvol_bound hCfmax_nn
      _ = C0 ^ 2 * Metric.diam T.closedInterior *
            ∫ x in simplexFace T i, (r x) ^ 2 ∂μHE[d - 1] := by rw [hC0_sq]; ring
  have hI_l2 : ∫ x in T.closedInterior, (q x) ^ 2 ≤
      C0 ^ 2 * Metric.diam T.closedInterior * ∫ x in simplexFace T i, (r x) ^ 2 ∂μHE[d - 1] := by
    have hbdd_q : BddAbove ((fun x ↦ |q x|) '' T.closedInterior) :=
      ((isCompact_closedInterior T).image (continuous_abs.comp hq_cont)).bddAbove
    have hint_q2 : IntegrableOn (fun x ↦ (q x) ^ 2) T.closedInterior volume :=
      (hq_cont.pow 2).continuousOn.integrableOn_compact (isCompact_closedInterior T)
    have hpt : ∀ x ∈ T.closedInterior, (q x) ^ 2 ≤ supNormOn T.closedInterior q ^ 2 := fun x hx ↦ by
      have h1 : |q x| ≤ supNormOn T.closedInterior q := abs_apply_le_supNormOn hbdd_q hx
      simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (q x)]) h1
    calc ∫ x in T.closedInterior, (q x) ^ 2
        ≤ ∫ _ in T.closedInterior, supNormOn T.closedInterior q ^ 2 :=
          setIntegral_mono_on hint_q2
            (integrableOn_const (isCompact_closedInterior T).measure_lt_top.ne)
            (isClosed_closedInterior T).measurableSet hpt
      _ = volume.real T.closedInterior * supNormOn T.closedInterior q ^ 2 := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ _ := hvol_sup
  have hI_grad : ∫ x in T.closedInterior, ‖gradient q x‖ ^ 2 ≤
      (C_g * (Metric.diam T.closedInterior)⁻¹) ^ 2 *
        (C0 ^ 2 * Metric.diam T.closedInterior * ∫ x in simplexFace T i, (r x) ^ 2 ∂μHE[d - 1]) :=
    (hCg hσ q hq_mem).trans (mul_le_mul_of_nonneg_left hvol_sup (sq_nonneg _))
  have hsqrt_l2 : Real.sqrt (∫ x in T.closedInterior, (q x) ^ 2) ≤
      C0 * Real.sqrt (Metric.diam T.closedInterior) *
        Real.sqrt (∫ x in simplexFace T i, (r x) ^ 2 ∂μHE[d - 1]) := by
    calc Real.sqrt (∫ x in T.closedInterior, (q x) ^ 2)
        ≤ Real.sqrt (C0 ^ 2 * Metric.diam T.closedInterior *
            ∫ x in simplexFace T i, (r x) ^ 2 ∂μHE[d - 1]) := Real.sqrt_le_sqrt hI_l2
      _ = C0 * Real.sqrt (Metric.diam T.closedInterior) *
            Real.sqrt (∫ x in simplexFace T i, (r x) ^ 2 ∂μHE[d - 1]) := by
          rw [Real.sqrt_mul (mul_nonneg (sq_nonneg _) (diam_closedInterior_pos T).le),
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg _)]
  have hsqrt_grad : Metric.diam T.closedInterior *
      Real.sqrt (∫ x in T.closedInterior, ‖gradient q x‖ ^ 2) ≤
      (C_g * C0) * Real.sqrt (Metric.diam T.closedInterior) *
        Real.sqrt (∫ x in simplexFace T i, (r x) ^ 2 ∂μHE[d - 1]) := by
    have h1 := Real.sqrt_le_sqrt hI_grad
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
      Real.sqrt_mul (mul_nonneg (sq_nonneg _) (diam_closedInterior_pos T).le),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg _)] at h1
    have hdiam_ne : Metric.diam T.closedInterior ≠ 0 := (diam_closedInterior_pos T).ne'
    calc Metric.diam T.closedInterior * Real.sqrt (∫ x in T.closedInterior, ‖gradient q x‖ ^ 2)
        ≤ Metric.diam T.closedInterior * (C_g * (Metric.diam T.closedInterior)⁻¹ *
            (C0 * Real.sqrt (Metric.diam T.closedInterior) *
              Real.sqrt (∫ x in simplexFace T i, (r x) ^ 2 ∂μHE[d - 1]))) :=
          mul_le_mul_of_nonneg_left h1 (diam_closedInterior_pos T).le
      _ = (C_g * C0) * Real.sqrt (Metric.diam T.closedInterior) *
            Real.sqrt (∫ x in simplexFace T i, (r x) ^ 2 ∂μHE[d - 1]) := by
          field_simp [hdiam_ne]
  have hle_sum : C0 + C_g * C0 ≤ C := by dsimp only [C]; linarith
  calc Real.sqrt (∫ x in T.closedInterior, (q x) ^ 2) +
        Metric.diam T.closedInterior * Real.sqrt (∫ x in T.closedInterior, ‖gradient q x‖ ^ 2)
      ≤ (C0 + C_g * C0) * Real.sqrt (Metric.diam T.closedInterior) *
          Real.sqrt (∫ x in simplexFace T i, (r x) ^ 2 ∂μHE[d - 1]) := by linarith
    _ ≤ C * Real.sqrt (Metric.diam T.closedInterior) *
          Real.sqrt (∫ x in simplexFace T i, (r x) ^ 2 ∂μHE[d - 1]) := by gcongr

end FaceBubble

/-! ### 2. Concrete Face-Bubble Witnesses on `refTriangle2D` -/

section RefFaceWitness

/-- Exact explicit formula for `simplexFaceBubble refTriangle2D 0` on the hypotenuse facet
`x₀ + x₁ = 1` and positivity at the hypotenuse midpoint `(1/2, 1/2)`. -/
theorem simplexFaceBubble_refTriangle2D_zero (x : EuclideanSpace ℝ (Fin 2)) :
    simplexFaceBubble refTriangle2D 0 x = x.ofLp 0 * x.ofLp 1 ∧
      simplexFaceBubble refTriangle2D 0 (crFaceBarycenter refTriangle2D 0) = 1 / 4 := by
  have h0 : ∀ y : EuclideanSpace ℝ (Fin 2),
      simplexFaceBubble refTriangle2D 0 y = y.ofLp 0 * y.ofLp 1 := fun y ↦ by
    have hb := barycentricCoord_refTriangle2D y
    rw [simplexFaceBubble_apply]
    have hfin : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
    rw [hfin, Finset.prod_pair (by decide), hb.2.1, hb.2.2]
  refine ⟨h0 x, ?_⟩
  rw [h0, (crFaceBarycenter_refTriangle2D).1]
  norm_num

end RefFaceWitness

end FiniteElement

end
