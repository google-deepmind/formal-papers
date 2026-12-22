module

public import PaperLib.Geometry.Polygon.Convex.Basic
public import Mathlib.Analysis.Convex.Extreme

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Extreme Vertices and Planar Weyl--Minkowski Half-Plane Duality

Extreme-point identification and planar Weyl--Minkowski half-plane duality for strictly positively
convex polygons in oriented Euclidean planes:

* **Extreme-point identification**: `(poly.hull ℝ).extremePoints ℝ = poly.vertexSet`.
* **Planar Weyl--Minkowski duality**: the vertex centroid lies in
  `interior (poly.hull ℝ) = ⋂ i, poly.openEdgeHalfPlane o i`, the polygonal hull satisfies
  `poly.hull ℝ = ⋂ i, poly.closedEdgeHalfPlane o i`, and `frontier (poly.hull ℝ) = poly.boundary ℝ`.

## Main declarations

* `Polygon.IsStrictlyPosConvex.extremePoints_hull`.
* `Polygon.IsStrictlyPosConvex.centroid_mem_iInter_openEdgeHalfPlane`,
  `Polygon.IsStrictlyPosConvex.centroid_mem_interior_hull`,
  `Polygon.IsStrictlyPosConvex.hull_eq_iInter_closedEdgeHalfPlane`,
  `Polygon.IsStrictlyPosConvex.interior_hull_eq_iInter_openEdgeHalfPlane`,
  `Polygon.IsStrictlyPosConvex.frontier_hull_eq_boundary`.

## References

* Marko Slapar, *Polynomial convexity with degree bounds*, arXiv:2403.14529 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Module Set
open scoped RealInnerProductSpace

namespace Polygon

section Helpers

variable {E P : Type*} {n : ℕ}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

private noncomputable def edgeHalfPlaneAffineMap (o : Orientation ℝ E (Fin 2)) [AddTorsor E P]
    (poly : Polygon P n) (i : Fin n) : P →ᵃ[ℝ] ℝ :=
  AffineMap.mk' (fun x ↦ o.areaForm (poly.edgeVec i) (x -ᵥ poly i))
    (o.areaForm (poly.edgeVec i)) (poly i) fun x ↦ by simp

private lemma edgeHalfPlaneAffineMap_lineMap (o : Orientation ℝ E (Fin 2)) [AddTorsor E P]
    (poly : Polygon P n) (i : Fin n) (s : ℝ) :
    edgeHalfPlaneAffineMap o poly i (AffineMap.lineMap (poly i) (poly (finRotate n i)) s) = 0 := by
  change o.areaForm (poly.edgeVec i)
    (AffineMap.lineMap (poly i) (poly (finRotate n i)) s -ᵥ poly i) = 0
  rw [AffineMap.lineMap_apply, vadd_vsub, ← edgeVec_def, map_smul, o.areaForm_apply_self,
    smul_zero]

private lemma finRotate_finRotate_ne_self_of_three_le (hn : 3 ≤ n) (i : Fin n) :
    finRotate n (finRotate n i) ≠ i := by
  have : NeZero n := ⟨by omega⟩
  simpa only [finRotate_apply] using TauCeti.add_one_add_one_ne_self hn i

private lemma finRotate_ne_self_of_three_le (hn : 3 ≤ n) (i : Fin n) :
    finRotate n i ≠ i := by
  have : NeZero n := ⟨by omega⟩
  simpa only [finRotate_apply] using TauCeti.add_one_ne_self (by omega) i

end Helpers

/-! ### Section 1: Extreme-Point Identification -/

section ExtremePoints

variable {E : Type*} {n : ℕ}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

/-- **Extreme-point identification**: for every strictly positively convex `poly : Polygon E n`,
`(poly.hull ℝ).extremePoints ℝ = poly.vertexSet`. -/
theorem IsStrictlyPosConvex.extremePoints_hull {o : Orientation ℝ E (Fin 2)} {poly : Polygon E n}
    (h : poly.IsStrictlyPosConvex o) : (poly.hull ℝ).extremePoints ℝ = poly.vertexSet := by
  refine Subset.antisymm (by rw [hull_def]; exact extremePoints_convexHull_subset) ?_
  rintro _ ⟨k, rfl⟩
  let j : Fin n := (finRotate n).symm k
  have hrot_j : finRotate n j = k := (finRotate n).apply_symm_apply k
  let Ψ : E →ᵃ[ℝ] ℝ := edgeHalfPlaneAffineMap o poly j + edgeHalfPlaneAffineMap o poly k
  have hΨ_k : Ψ (poly k) = 0 := by
    change o.areaForm (poly.edgeVec j) (poly k -ᵥ poly j) +
      o.areaForm (poly.edgeVec k) (poly k -ᵥ poly k) = 0
    rw [← hrot_j, ← edgeVec_def, o.areaForm_apply_self, vsub_self, map_zero, add_zero]
  have hΨ_pos : ∀ m : Fin n, m ≠ k → 0 < Ψ (poly m) := fun m hmk ↦ by
    change 0 < edgeHalfPlaneAffineMap o poly j (poly m) + edgeHalfPlaneAffineMap o poly k (poly m)
    by_cases hmj : m = j
    · subst hmj
      have h0 : edgeHalfPlaneAffineMap o poly j (poly j) = 0 := by simp [edgeHalfPlaneAffineMap]
      have hpos : 0 < edgeHalfPlaneAffineMap o poly k (poly j) :=
        mem_openEdgeHalfPlane_iff.mp (h.vertex_mem_openEdgeHalfPlane k j hmk fun heq ↦
          finRotate_finRotate_ne_self_of_three_le h.three_le j (by rw [hrot_j, ← heq]))
      linarith
    · linarith [show 0 < edgeHalfPlaneAffineMap o poly j (poly m) from
        mem_openEdgeHalfPlane_iff.mp (h.vertex_mem_openEdgeHalfPlane j m hmj (by rwa [hrot_j])),
        show 0 ≤ edgeHalfPlaneAffineMap o poly k (poly m) from
          mem_closedEdgeHalfPlane_iff.mp (h.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane k m)]
  have hΨ_hull_nonneg : ∀ x ∈ poly.hull ℝ, 0 ≤ Ψ x := fun x hx ↦ by
    have hsub : poly.hull ℝ ⊆ {z : E | 0 ≤ Ψ z} := by
      rw [hull_def]
      refine convexHull_min ?_ ((convex_Ici 0).affine_preimage Ψ)
      rintro _ ⟨m, rfl⟩
      by_cases hmk : m = k; · exact hmk ▸ le_of_eq hΨ_k.symm
      exact (hΨ_pos m hmk).le
    exact hsub hx
  have hΨ_eq_zero : ∀ x ∈ poly.hull ℝ, Ψ x = 0 → x = poly k := by
    classical
    intro x hx hx0
    rw [hull_def, vertexSet_def, convexHull_range_eq_exists_affineCombination] at hx
    obtain ⟨s, w, hw_nn, hw_sum, rfl⟩ := hx
    rw [Finset.map_affineCombination _ _ _ hw_sum,
      Finset.affineCombination_eq_linear_combination _ _ _ hw_sum] at hx0
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun m hm ↦ by
      by_cases hmk : m = k; · simp [hmk, hΨ_k]
      exact mul_nonneg (hw_nn m hm) (hΨ_pos m hmk).le).mp hx0
    have hsupp : ∀ m ∈ s, m ≠ k → w m = 0 := fun m hm hmk ↦
      (mul_eq_zero.mp (hall m hm)).resolve_right (hΨ_pos m hmk).ne'
    have hks : k ∈ s := by
      by_contra hnot
      linarith [Finset.sum_eq_zero fun m hm ↦ hsupp m hm fun hmk ↦ hnot (hmk ▸ hm)]
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum,
      Finset.sum_eq_single k (fun m hm hmk ↦ by rw [hsupp m hm hmk, zero_smul])
        (fun hnot ↦ (hnot hks).elim),
      ← Finset.sum_eq_single k (fun m hm hmk ↦ hsupp m hm hmk) (fun hnot ↦ (hnot hks).elim),
      hw_sum, one_smul]
  rw [mem_extremePoints_iff_left]
  refine ⟨poly.apply_mem_hull ℝ k, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
  have hΨ_comb : a * Ψ x₁ + b * Ψ x₂ = 0 := by
    simpa [Convex.combo_affine_apply hab, hΨ_k, smul_eq_mul] using congrArg Ψ hcomb
  exact hΨ_eq_zero x₁ hx₁ (by nlinarith [hΨ_hull_nonneg x₁ hx₁, hΨ_hull_nonneg x₂ hx₂])

end ExtremePoints

/-! ### Section 2: Planar Weyl--Minkowski Half-Plane Intersection Formula -/

section WeylMinkowski

variable {E P : Type*} {n : ℕ}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

/-- The vertex centroid `(Finset.univ : Finset (Fin n)).centroid ℝ poly` of any strictly positively
convex polygon lies in every open edge half-plane. -/
theorem IsStrictlyPosConvex.centroid_mem_iInter_openEdgeHalfPlane [AddTorsor E P]
    {o : Orientation ℝ E (Fin 2)} {poly : Polygon P n} (h : poly.IsStrictlyPosConvex o) :
    (Finset.univ : Finset (Fin n)).centroid ℝ poly ∈ ⋂ i : Fin n, poly.openEdgeHalfPlane o i := by
  have hn3 : 3 ≤ n := h.three_le
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsum_w := Finset.univ.sum_centroidWeights_eq_one_of_nonempty ℝ huniv_ne
  refine mem_iInter.mpr fun i ↦ mem_openEdgeHalfPlane_iff.mpr ?_
  change 0 < edgeHalfPlaneAffineMap o poly i
    (Finset.univ.affineCombination ℝ poly (Finset.univ.centroidWeights ℝ))
  rw [Finset.map_affineCombination _ _ _ hsum_w,
    Finset.affineCombination_eq_linear_combination _ _ _ hsum_w]
  refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨finRotate n (finRotate n i), Finset.mem_univ _, ?_⟩
  · simp only [Finset.centroidWeights_apply, smul_eq_mul]
    exact mul_nonneg (by positivity)
      (mem_closedEdgeHalfPlane_iff.mp (h.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane i k))
  · simp only [Finset.centroidWeights_apply, Finset.card_fin, smul_eq_mul]
    exact mul_pos (inv_pos.mpr (by positivity : (0 : ℝ) < n))
      (mem_openEdgeHalfPlane_iff.mp (h.vertex_mem_openEdgeHalfPlane i _
        (finRotate_finRotate_ne_self_of_three_le hn3 i)
        (finRotate_ne_self_of_three_le hn3 _)))

/-- The vertex centroid `(Finset.univ : Finset (Fin n)).centroid ℝ poly` of any strictly positively
convex polygon in `E` belongs to `interior (poly.hull ℝ)`. -/
theorem IsStrictlyPosConvex.centroid_mem_interior_hull {o : Orientation ℝ E (Fin 2)}
    {poly : Polygon E n} (h : poly.IsStrictlyPosConvex o) :
    (Finset.univ : Finset (Fin n)).centroid ℝ poly ∈ interior (poly.hull ℝ) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_two
  have hn3 : 3 ≤ n := h.three_le
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩; let i₂ : Fin n := ⟨2, by omega⟩
  let p₃ : Fin 3 → E := ![poly i₀, poly i₁, poly i₂]
  have hrot0 : finRotate n i₀ = i₁ :=
    Fin.ext (Fin.coe_finRotate_of_add_one_lt (by simp [i₀]; omega))
  have hpos : 0 < o.areaForm (p₃ 1 -ᵥ p₃ 0) (p₃ 2 -ᵥ p₃ 0) := by
    simpa [mem_openEdgeHalfPlane_iff, edgeVec_def, hrot0, p₃] using
      h.vertex_mem_openEdgeHalfPlane i₀ i₂ (by simp [i₂, i₀, Fin.ext_iff])
        (by rw [hrot0]; simp [i₂, i₁, Fin.ext_iff])
  have haff : AffineIndependent ℝ p₃ :=
    (o.areaForm_ne_zero_iff_affineIndependent _ _ _).mp hpos.ne'
  have hspan : affineSpan ℝ (Set.range p₃) = ⊤ := by
    rw [← AffineSubspace.direction_eq_top_iff_of_nonempty
      ⟨p₃ 0, subset_affineSpan ℝ _ (mem_range_self 0)⟩, direction_affineSpan]
    exact haff.vectorSpan_eq_top_of_card_eq_finrank_add_one
      (by rw [Fintype.card_fin, (Fact.out : finrank ℝ E = 2)])
  let b : AffineBasis (Fin 3) ℝ E := ⟨p₃, haff, hspan⟩
  have hsub : convexHull ℝ (Set.range p₃) ⊆ poly.hull ℝ := by
    rw [hull_def]; refine convexHull_mono ?_; rintro _ ⟨j, rfl⟩
    fin_cases j <;> exact poly.apply_mem_vertexSet _
  have hg3 : ((3 : ℝ)⁻¹) • (poly i₀ + poly i₁ + poly i₂) ∈ interior (poly.hull ℝ) := by
    have hb : Finset.univ.centroid ℝ p₃ ∈ interior (poly.hull ℝ) :=
      interior_mono hsub b.centroid_mem_interior_convexHull
    have hval : Finset.univ.centroid ℝ p₃ = ((3 : ℝ)⁻¹) • (poly i₀ + poly i₁ + poly i₂) := by
      rw [Finset.univ.centroid_eq_centerMass Finset.univ_nonempty,
        Finset.centerMass_eq_of_sum_1 _ _
          (Finset.univ.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ_nonempty)]
      simp only [Finset.centroidWeights_apply, Finset.card_fin, Fin.sum_univ_three, p₃]
      norm_num [smul_add]
    rwa [← hval]
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ _⟩
  rw [Finset.univ.centroid_eq_centerMass huniv_ne, Finset.centerMass_eq_of_sum_1 _ _
    (Finset.univ.sum_centroidWeights_eq_one_of_nonempty ℝ huniv_ne)]
  simp only [Finset.centroidWeights_apply, Finset.card_fin, ← Finset.smul_sum]
  let s₀ : Finset (Fin n) := {i₀, i₁, i₂}
  let s₁ : Finset (Fin n) := Finset.univ \ s₀
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have h02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
  have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  have hs0_card : s₀.card = 3 := by simp [s₀, h01, h02, h12]
  have hdisj : Disjoint s₀ s₁ := disjoint_sdiff_self_right
  have hunion : s₀ ∪ s₁ = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hsum_s0 : ∑ i ∈ s₀, poly i = poly i₀ + poly i₁ + poly i₂ := by
    simp only [s₀]; rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton, add_assoc]
  rcases eq_or_lt_of_le hn3 with rfl | hgt
  · have hs1_empty : s₁ = ∅ := Finset.card_eq_zero.mp (by
      have hc := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_fin, hs0_card] at hc; omega)
    rw [← hunion, Finset.sum_union hdisj, hs1_empty, Finset.sum_empty, add_zero, hsum_s0]
    simpa using hg3
  · have hs1_card : s₁.card = n - 3 := by
      have hc := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_fin, hs0_card] at hc; omega
    have hm_pos : (0 : ℝ) < (s₁.card : ℝ) := by rw [hs1_card]; exact_mod_cast Nat.sub_pos_of_lt hgt
    let y : E := ((s₁.card : ℝ)⁻¹) • ∑ i ∈ s₁, poly i
    have hy_hull : y ∈ poly.hull ℝ := by
      have hy_cm : y = s₁.centerMass (fun _ ↦ (s₁.card : ℝ)⁻¹) poly := by
        rw [Finset.centerMass_eq_of_sum_1]
        · simp [y, Finset.smul_sum]
        · simp [mul_inv_cancel₀ hm_pos.ne']
      rw [hy_cm]
      exact (poly.convex_hull ℝ).centerMass_mem (fun _ _ ↦ by positivity)
        (by simp [mul_inv_cancel₀ hm_pos.ne']) (fun i _ ↦ poly.apply_mem_hull ℝ i)
    have hcard_sum : (3 : ℝ) + (s₁.card : ℝ) = (n : ℝ) := by
      rw [hs1_card]; exact_mod_cast Nat.add_sub_of_le hn3
    have hsplit : ((n : ℝ)⁻¹) • ∑ i : Fin n, poly i =
        (3 / (n : ℝ)) • (((3 : ℝ)⁻¹) • (poly i₀ + poly i₁ + poly i₂)) +
          ((s₁.card : ℝ) / (n : ℝ)) • y := by
      rw [← hunion, Finset.sum_union hdisj, hsum_s0]
      simp only [y, smul_add, smul_smul]
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have hm_ne : (s₁.card : ℝ) ≠ 0 := hm_pos.ne'
      congr 2 <;> field_simp
    rw [hsplit]
    exact (poly.convex_hull ℝ).combo_interior_self_mem_interior hg3 hy_hull
      (by positivity) (by positivity) (by rw [← add_div, hcard_sum, div_self (by positivity)])

private lemma exists_areaForm_mul_of_ker {o : Orientation ℝ E (Fin 2)} {f : E →L[ℝ] ℝ}
    (hf_ne : (f : E →ₗ[ℝ] ℝ) ≠ 0) {v : E} (hv_ne : v ≠ 0) (hfv : f v = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ u : E, f u = c * o.areaForm v u := by
  let c : ℝ := f (o.rightAngleRotation v) / ‖v‖ ^ 2
  have hflin : ∀ u : E, f u = c * o.areaForm v u := fun u ↦ by
    have hdecomp : ‖v‖ ^ 2 • u = ⟪v, u⟫ • v + o.areaForm v u • o.rightAngleRotation v := by
      apply ext_inner_left ℝ; intro y
      rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        o.inner_rightAngleRotation_right, o.areaForm_swap y v, neg_neg,
        real_inner_comm u y, real_inner_comm v y]
      linarith [o.inner_mul_inner_add_areaForm_mul_areaForm v u y]
    have hf_d := congrArg f hdecomp
    rw [map_smul, map_add, map_smul, map_smul, hfv, smul_zero, zero_add, smul_eq_mul,
      smul_eq_mul] at hf_d
    have hv_sq : ‖v‖ ^ 2 ≠ 0 := by positivity
    dsimp [c]; field_simp; linarith
  exact ⟨c, fun hc0 ↦ hf_ne (by ext u; change f u = 0; simp [hflin u, hc0]), hflin⟩

private lemma frontier_hull_subset_boundary_aux {o : Orientation ℝ E (Fin 2)} {poly : Polygon E n}
    (h : poly.IsStrictlyPosConvex o) : frontier (poly.hull ℝ) ⊆ poly.boundary ℝ := by
  classical
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_two
  have hn3 : 3 ≤ n := h.three_le
  have : NeZero n := ⟨by omega⟩
  have hint_ne : (interior (poly.hull ℝ)).Nonempty := ⟨_, h.centroid_mem_interior_hull⟩
  intro z hz
  have hz_hull : z ∈ poly.hull ℝ := poly.isCompact_hull.isClosed.closure_eq ▸ hz.1
  obtain ⟨f, hf_lt⟩ := geometric_hahn_banach_point_open (poly.convex_hull ℝ).interior
    isOpen_interior hz.2
  have hclos : closure (interior (poly.hull ℝ)) = poly.hull ℝ :=
    ((poly.convex_hull ℝ).closure_interior_eq_closure_of_nonempty_interior hint_ne).trans
      poly.isCompact_hull.isClosed.closure_eq
  have hf_le : ∀ y ∈ poly.hull ℝ, f z ≤ f y := by
    rw [← hclos]
    exact (isClosed_le continuous_const f.continuous).closure_subset_iff.mpr fun u hu ↦
      (hf_lt u hu).le
  have hf_ne_zero : (f : E →ₗ[ℝ] ℝ) ≠ 0 := by
    obtain ⟨y₀, hy₀⟩ := hint_ne
    exact fun h0 ↦ (hf_lt y₀ hy₀).ne (by change (f : E →ₗ[ℝ] ℝ) z = (f : E →ₗ[ℝ] ℝ) y₀; simp [h0])
  rw [hull_def, vertexSet_def, convexHull_range_eq_exists_affineCombination] at hz_hull
  obtain ⟨s, w, hw_nn, hw_sum, hcomb⟩ := hz_hull
  let S : Finset (Fin n) := s.filter (fun k ↦ 0 < w k)
  have hS_zero : ∀ k ∈ s, k ∉ S → w k = 0 := fun k hks hkS ↦ by
    simp only [S, Finset.mem_filter, hks, true_and, not_lt] at hkS
    exact le_antisymm hkS (hw_nn k hks)
  have hS_sum : ∑ k ∈ S, w k = 1 :=
    (Finset.sum_subset (Finset.filter_subset _ _) hS_zero).trans hw_sum
  have hz_eq : ∑ k ∈ S, w k • poly k = z := by
    rw [← hcomb, Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun k hks hkS ↦ by
      rw [hS_zero k hks hkS, zero_smul]
  have hf_eq_on_S : ∀ k ∈ S, f (poly k) = f z := fun k hk ↦ by
    by_contra hne
    have hgt : f z < f (poly k) := (hf_le _ (poly.apply_mem_hull ℝ k)).lt_of_ne' hne
    have hsum_f : f z < ∑ m ∈ S, w m * f (poly m) := by
      calc f z = ∑ m ∈ S, w m * f z := by rw [← Finset.sum_mul, hS_sum, one_mul]
        _ < ∑ m ∈ S, w m * f (poly m) := Finset.sum_lt_sum
          (fun m hm ↦ mul_le_mul_of_nonneg_left (hf_le _ (poly.apply_mem_hull ℝ m))
            (Finset.mem_filter.mp hm).2.le)
          ⟨k, hk, mul_lt_mul_of_pos_left hgt (Finset.mem_filter.mp hk).2⟩
    exact hsum_f.ne (by rw [← hz_eq, map_sum]; simp [map_smul, smul_eq_mul])
  have hS_ne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp fun he ↦ by simp [he] at hS_sum
  rcases eq_or_lt_of_le (Finset.one_le_card.mpr hS_ne) with hcard1 | hcard2
  · obtain ⟨a, hSa⟩ := Finset.card_eq_one.mp hcard1.symm
    rw [hSa, Finset.sum_singleton] at hS_sum hz_eq
    rw [hS_sum, one_smul] at hz_eq; exact hz_eq ▸ poly.apply_mem_boundary ℝ a
  · have hconsec : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → b = finRotate n a ∨ a = finRotate n b := by
      intro a ha b hb hab
      by_contra! hnot
      set v := poly b - poly a
      have hb_pos : 0 < o.areaForm (poly.edgeVec a) v :=
        mem_openEdgeHalfPlane_iff.mp (h.vertex_mem_openEdgeHalfPlane a b hab.symm hnot.1)
      obtain ⟨c, hc_ne, hflin⟩ := exists_areaForm_mul_of_ker (o := o) (v := v) hf_ne_zero
        (fun h0 ↦ by rw [h0, map_zero] at hb_pos; exact lt_irrefl 0 hb_pos)
        (by dsimp [v]; rw [map_sub, hf_eq_on_S b hb, hf_eq_on_S a ha, sub_self])
      let m₁ := finRotate n a; let m₂ := (finRotate n).symm a
      have hw1 : o.areaForm v (poly m₁ - poly a) < 0 := by
        change o.areaForm v (poly.edgeVec a) < 0; rw [o.areaForm_swap]; linarith
      have hm2_rot : finRotate n m₂ = a := Equiv.apply_symm_apply _ a
      have hb_m2 : 0 < o.areaForm (poly.edgeVec m₂) (poly b - poly m₂) :=
        mem_openEdgeHalfPlane_iff.mp (h.vertex_mem_openEdgeHalfPlane m₂ b
          (fun hbm ↦ hnot.2 (hbm ▸ hm2_rot.symm)) (hm2_rot.symm ▸ hab.symm))
      have hw2 : 0 < o.areaForm v (poly m₂ - poly a) := by
        have he2 : poly.edgeVec m₂ = poly a - poly m₂ := by rw [edgeVec_def, hm2_rot]; rfl
        have hsub : poly b - poly m₂ = v + (poly a - poly m₂) := (sub_add_sub_cancel _ _ _).symm
        rw [he2, hsub, map_add, o.areaForm_apply_self, add_zero, o.areaForm_swap] at hb_m2
        linarith [show o.areaForm v (poly m₂ - poly a) = -o.areaForm v (poly a - poly m₂) by
          rw [← map_neg, neg_sub]]
      have hle1 : 0 ≤ f (poly m₁) - f z := sub_nonneg.mpr (hf_le _ (poly.apply_mem_hull ℝ m₁))
      have hle2 : 0 ≤ f (poly m₂) - f z := sub_nonneg.mpr (hf_le _ (poly.apply_mem_hull ℝ m₂))
      rw [← hf_eq_on_S a ha, ← map_sub, hflin] at hle1 hle2
      rcases lt_or_gt_of_ne hc_ne with _ | _ <;> nlinarith
    have hnot3 : ∀ i : Fin n, ¬ (i ∈ S ∧ finRotate n i ∈ S ∧ finRotate n (finRotate n i) ∈ S) := by
      rintro i ⟨hi0, hi1, hi2⟩
      have hv_area : o.areaForm (poly (finRotate n i) - poly i)
          (poly (finRotate n (finRotate n i)) - poly i) ≠ 0 := by
        have heq : poly (finRotate n (finRotate n i)) - poly i =
            poly.edgeVec (finRotate n i) + poly.edgeVec i := by
          rw [edgeVec_def, edgeVec_def, vsub_add_vsub_cancel]; rfl
        change o.areaForm (poly.edgeVec i) _ ≠ 0
        rw [heq, map_add, o.areaForm_apply_self, add_zero]; exact (h.areaForm_edgeVec_pos i).ne'
      have hlin := (o.areaForm_ne_zero_iff_linearIndependent).mp hv_area
      have hker1 : poly (finRotate n i) - poly i ∈ LinearMap.ker (f : E →ₗ[ℝ] ℝ) := by
        change f (poly (finRotate n i) - poly i) = 0
        rw [map_sub, hf_eq_on_S _ hi1, hf_eq_on_S _ hi0, sub_self]
      have hker2 : poly (finRotate n (finRotate n i)) - poly i ∈ LinearMap.ker (f : E →ₗ[ℝ] ℝ) := by
        change f (poly (finRotate n (finRotate n i)) - poly i) = 0
        rw [map_sub, hf_eq_on_S _ hi2, hf_eq_on_S _ hi0, sub_self]
      have hspan_le : Submodule.span ℝ (Set.range ![poly (finRotate n i) - poly i,
          poly (finRotate n (finRotate n i)) - poly i]) ≤ LinearMap.ker (f : E →ₗ[ℝ] ℝ) := by
        rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; fin_cases j <;> assumption
      have hfin : finrank ℝ E = 2 := Fact.out
      have hspan_top : Submodule.span ℝ (Set.range ![poly (finRotate n i) - poly i,
          poly (finRotate n (finRotate n i)) - poly i]) = ⊤ :=
        Submodule.eq_top_of_finrank_eq
          ((finrank_span_eq_card hlin).trans (by rw [Fintype.card_fin, hfin]))
      rw [hspan_top, top_le_iff, LinearMap.ker_eq_top] at hspan_le
      exact hf_ne_zero hspan_le
    have hsub_of_consec : ∀ i ∈ S, finRotate n i ∈ S → S ⊆ {i, finRotate n i} := by
      intro i hi hri m hm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hmi : m = i; · exact Or.inl hmi
      by_cases hmr : m = finRotate n i; · exact Or.inr hmr
      rcases hconsec i hi m hm (Ne.symm hmi) with rfl | him
      · exact Or.inr rfl
      · rcases hconsec m hm (finRotate n i) hri hmr with hm_eq | hm_eq
        · exact (finRotate_ne_self_of_three_le hn3 i (hm_eq.trans him.symm)).elim
        · exact (hnot3 m ⟨hm, him ▸ hi, (congrArg (finRotate n) him.symm).symm ▸ hri⟩).elim
    obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ := Finset.one_lt_card.mp hcard2
    obtain ⟨i, hiS⟩ : ∃ i : Fin n, S ⊆ {i, finRotate n i} := by
      rcases hconsec x₁ hx₁ x₂ hx₂ hx12 with rfl | rfl
      · exact ⟨x₁, hsub_of_consec x₁ hx₁ hx₂⟩
      · exact ⟨x₂, hsub_of_consec x₂ hx₂ hx₁⟩
    have hne_i : i ≠ finRotate n i := (finRotate_ne_self_of_three_le hn3 i).symm
    let w' : Fin n → ℝ := fun k ↦ if k ∈ S then w k else 0
    have hsub_sum : ∑ k ∈ S, w k = w' i + w' (finRotate n i) := by
      rw [← Finset.sum_pair hne_i]
      exact (Finset.sum_congr rfl fun k hk ↦ by simp [w', hk]).trans
        (Finset.sum_subset hiS fun k _ hkS ↦ by simp [w', hkS])
    have hsub_vec : ∑ k ∈ S, w k • poly k =
        w' i • poly i + w' (finRotate n i) • poly (finRotate n i) := by
      rw [← Finset.sum_pair (f := fun k ↦ w' k • poly k) hne_i]
      exact (Finset.sum_congr rfl fun k hk ↦ by simp [w', hk]).trans
        (Finset.sum_subset hiS fun k _ hkS ↦ by simp [w', hkS])
    refine mem_iUnion.mpr ⟨i, ?_⟩
    rw [edgeSet, affineSegment_eq_segment]
    refine ⟨w' i, w' (finRotate n i), ?_, ?_, (hS_sum ▸ hsub_sum).symm, (hz_eq ▸ hsub_vec).symm⟩ <;>
      { dsimp [w']; split_ifs with hi; exacts [(Finset.mem_filter.mp hi).2.le, le_rfl] }

/-- **Planar Weyl--Minkowski duality**: `poly.hull ℝ = ⋂ i, poly.closedEdgeHalfPlane o i`. -/
theorem IsStrictlyPosConvex.hull_eq_iInter_closedEdgeHalfPlane {o : Orientation ℝ E (Fin 2)}
    {poly : Polygon E n} (h : poly.IsStrictlyPosConvex o) :
    poly.hull ℝ = ⋂ i : Fin n, poly.closedEdgeHalfPlane o i := by
  refine Subset.antisymm (hull_subset_iInter_closedEdgeHalfPlane h.isWeaklyPosConvex) fun x hx ↦ ?_
  by_contra hx_not
  let g : E := (Finset.univ : Finset (Fin n)).centroid ℝ poly
  have hg_int : g ∈ interior (poly.hull ℝ) := h.centroid_mem_interior_hull
  let γ : ℝ → E := AffineMap.lineMap g x
  have hγ_cont : Continuous γ := AffineMap.lineMap_continuous
  let Tset : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∈ poly.hull ℝ}
  have hT_bdd : BddAbove Tset := ⟨1, fun _ ht ↦ ht.1.2⟩
  have h0_mem : (0 : ℝ) ∈ Tset :=
    ⟨left_mem_Icc.mpr zero_le_one, by simpa [γ] using interior_subset hg_int⟩
  set tStar : ℝ := sSup Tset
  have ht_mem : tStar ∈ Tset :=
    (isClosed_Icc.inter (poly.isCompact_hull.isClosed.preimage hγ_cont)).csSup_mem
      ⟨0, h0_mem⟩ hT_bdd
  have ht_lt1 : tStar < 1 :=
    ht_mem.1.2.lt_of_ne fun ht1 ↦ hx_not (by simpa [γ, ht1] using ht_mem.2)
  have hnot_int : γ tStar ∉ interior (poly.hull ℝ) := fun hint ↦ by
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.mem_nhds_iff.mp ((isOpen_interior.preimage hγ_cont).mem_nhds hint)
    let u : ℝ := min (tStar + δ / 2) 1
    have hu_gt : tStar < u := lt_min (by linarith) ht_lt1
    have hu_mem : u ∈ Tset := ⟨⟨le_trans ht_mem.1.1 hu_gt.le, min_le_right _ _⟩,
      interior_subset (hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hu_gt)]
        linarith [min_le_left (tStar + δ / 2) 1]))⟩
    linarith [le_csSup hT_bdd hu_mem]
  obtain ⟨i, s, -, hs_eq⟩ := mem_boundary_iff.mp
    (frontier_hull_subset_boundary_aux h ⟨subset_closure ht_mem.2, hnot_int⟩)
  let φ : E →ᵃ[ℝ] ℝ := edgeHalfPlaneAffineMap o poly i
  have hφ_z : φ (γ tStar) = 0 := hs_eq ▸ edgeHalfPlaneAffineMap_lineMap o poly i s
  have hφ_line : φ (γ tStar) = (1 - tStar) * φ g + tStar * φ x := by
    dsimp [γ]; rw [φ.apply_lineMap, AffineMap.lineMap_apply_ring']; ring
  have hφ_g : 0 < φ g :=
    mem_openEdgeHalfPlane_iff.mp (mem_iInter.mp h.centroid_mem_iInter_openEdgeHalfPlane i)
  have hφ_x : 0 ≤ φ x := mem_closedEdgeHalfPlane_iff.mp (mem_iInter.mp hx i)
  nlinarith [ht_mem.1.1, sub_pos.mpr ht_lt1]

/-- **Interior half-planes**: `interior (poly.hull ℝ) = ⋂ i, poly.openEdgeHalfPlane o i`. -/
theorem IsStrictlyPosConvex.interior_hull_eq_iInter_openEdgeHalfPlane
    {o : Orientation ℝ E (Fin 2)} {poly : Polygon E n} (h : poly.IsStrictlyPosConvex o) :
    interior (poly.hull ℝ) = ⋂ i : Fin n, poly.openEdgeHalfPlane o i := by
  rw [h.hull_eq_iInter_closedEdgeHalfPlane, interior_iInter_of_finite]
  exact iInter_congr fun i ↦ poly.interior_closedEdgeHalfPlane_eq_openEdgeHalfPlane o
    (h.isWeaklyPosConvex.hasNondegenerateEdges i)

/-- **Topological frontier**: `frontier (poly.hull ℝ) = poly.boundary ℝ`. -/
theorem IsStrictlyPosConvex.frontier_hull_eq_boundary {o : Orientation ℝ E (Fin 2)}
    {poly : Polygon E n} (h : poly.IsStrictlyPosConvex o) :
    frontier (poly.hull ℝ) = poly.boundary ℝ := by
  refine Subset.antisymm (frontier_hull_subset_boundary_aux h) fun x hx ↦
    ⟨subset_closure (poly.boundary_subset_hull ℝ hx), ?_⟩
  rw [h.interior_hull_eq_iInter_openEdgeHalfPlane, mem_iInter]
  obtain ⟨i, s, -, rfl⟩ := mem_boundary_iff.mp hx
  intro hall
  have hpos : 0 < edgeHalfPlaneAffineMap o poly i
      (AffineMap.lineMap (poly i) (poly (finRotate n i)) s) :=
    mem_openEdgeHalfPlane_iff.mp (hall i)
  rw [edgeHalfPlaneAffineMap_lineMap] at hpos
  exact lt_irrefl 0 hpos

end WeylMinkowski

end Polygon
