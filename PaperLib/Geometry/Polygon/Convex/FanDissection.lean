module

public import PaperLib.Geometry.Polygon.Convex.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure

import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Fan Dissection, Convex-Hull Volume, and Planar Separation Witnesses

Fan-triangle dissection, two-dimensional Euclidean Hausdorff and Lebesgue hull volume for strictly
positively convex polygons, and concrete planar separation witnesses in `EuclideanSpace ℝ (Fin 2)`:

* **Fan dissection and hull measure**: `IsStrictlyPosConvex.fanTriangle` dissects `poly.hull ℝ`
  into `n - 2` positively oriented triangles overlapping only in `μHE[2]`-null diagonal lines,
  yielding `μHE[2].real (poly.hull ℝ) = poly.signedArea o` and
  `volume.real (poly.hull ℝ) = poly.signedArea stdPlaneOrientation`.
* **Planar witnesses**: strict positive convexity and simplicity of `unitSquarePolygon`,
  `planarRhombus`, and `planarRectangleOneTwo`; hull volume `1` of the self-crossing
  `bowtiePolygon`; and the non-convex simple `Polygon.dartPolygon` separating signed area `1` from
  hull volume `2`.

## Main declarations

* `Polygon.IsStrictlyPosConvex.areaForm_vsub_zero_pos`,
  `Polygon.IsStrictlyPosConvex.fanTriangle`,
  `Polygon.IsStrictlyPosConvex.hull_eq_iUnion_fanTriangle`,
  `Polygon.IsStrictlyPosConvex.fanTriangle_closedInterior_inter_subset_affineSpan`,
  `Polygon.IsStrictlyPosConvex.euclideanHausdorffMeasure_inter_fanTriangle`,
  `Polygon.IsStrictlyPosConvex.euclideanHausdorffMeasure_real_hull_eq_signedArea`,
  `Polygon.IsStrictlyPosConvex.euclideanHausdorffMeasure_hull_eq_ofReal_signedArea`,
  `Polygon.IsStrictlyPosConvex.measureReal_hull_eq_signedArea`,
  `Polygon.IsStrictlyPosConvex.volume_hull_eq_ofReal_signedArea`.
* `Polygon.isStrictlyPosConvex_unitSquarePolygon`, `Polygon.isStrictlyPosConvex_planarRhombus`,
  `Polygon.isSimple_planarRhombus`, `Polygon.isStrictlyPosConvex_planarRectangleOneTwo`,
  `Polygon.isSimple_planarRectangleOneTwo`, `Polygon.measureReal_hull_bowtiePolygon`,
  `Polygon.dartPolygon`, `Polygon.isSimple_dartPolygon`,
  `Polygon.not_isWeaklyPosConvex_dartPolygon`, `Polygon.not_isStrictlyPosConvex_dartPolygon`,
  `Polygon.signedArea_dartPolygon`, `Polygon.measureReal_hull_dartPolygon`.

## References

* Marko Slapar, *Polynomial convexity with degree bounds*, arXiv:2403.14529 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Module Set MeasureTheory
open scoped RealInnerProductSpace ENNReal EuclideanGeometry

namespace Polygon

/-! ### Section 1: Fan Dissection and Convex-Hull Volume -/

section FanDissection

variable {E P : Type*} {m : ℕ}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

/-- In a strictly positively convex `(m + 3)`-gon, every pair of rays from `poly 0` to `poly a` and
`poly b` with `0 < a < b` satisfies `0 < o.areaForm (poly a -ᵥ poly 0) (poly b -ᵥ poly 0)`. -/
theorem IsStrictlyPosConvex.areaForm_vsub_zero_pos [AddTorsor E P]
    {o : Orientation ℝ E (Fin 2)} {poly : Polygon P (m + 3)} (h : poly.IsStrictlyPosConvex o)
    {a b : Fin (m + 3)} (ha : 0 < a.val) (hab : a < b) :
    0 < o.areaForm (poly a -ᵥ poly 0) (poly b -ᵥ poly 0) := by
  let u : Fin (m + 3) → E := fun r ↦ poly r -ᵥ poly 0
  let i₁ : Fin (m + 3) := ⟨1, by omega⟩
  have hrot0 : finRotate (m + 3) 0 = i₁ := Fin.ext (Fin.coe_finRotate_of_add_one_lt (by simp))
  have hu1_pos : ∀ r : Fin (m + 3), 2 ≤ r.val → 0 < o.areaForm (u i₁) (u r) := fun r hr ↦ by
    have hr0 : r ≠ 0 := fun h0 ↦ by simp [h0] at hr
    have hr1 : r ≠ finRotate (m + 3) 0 := by
      rw [hrot0]; intro h1; have hv : r.val = 1 := congrArg Fin.val h1; omega
    simpa [mem_openEdgeHalfPlane_iff, edgeVec_def, hrot0, u] using
      h.vertex_mem_openEdgeHalfPlane 0 r hr0 hr1
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt ha) with ha1 | ha2
  · have ha_eq : a = i₁ := Fin.ext ha1.symm
    exact ha_eq ▸ hu1_pos b (by rw [Fin.lt_def, ← ha1] at hab; omega)
  · have hstep : ∀ (k : ℕ) (hk : k + 1 < m + 3), 1 ≤ k →
        0 < o.areaForm (u ⟨k, by omega⟩) (u ⟨k + 1, hk⟩) := fun k hk hk1 ↦ by
      let r : Fin (m + 3) := ⟨k, by omega⟩; let r' : Fin (m + 3) := ⟨k + 1, hk⟩
      have hrot : finRotate (m + 3) r = r' := Fin.ext (Fin.coe_finRotate_of_add_one_lt hk)
      have hmem := h.vertex_mem_openEdgeHalfPlane r 0
        (fun h0 ↦ by simp [Fin.ext_iff, r] at h0; omega)
        (by rw [hrot]; intro h0; simp [Fin.ext_iff, r'] at h0)
      simp only [mem_openEdgeHalfPlane_iff, edgeVec_def, hrot] at hmem
      rwa [← vsub_sub_vsub_cancel_right (poly r') (poly r) (poly 0),
        ← neg_vsub_eq_vsub_rev (poly r) (poly 0), map_sub, LinearMap.sub_apply, map_neg, map_neg,
        o.areaForm_apply_self, neg_zero, sub_zero, o.areaForm_swap (u r') (u r), neg_neg] at hmem
    let q : Fin (m + 3) → ℝ := fun r ↦ ⟪u i₁, u r⟫ / o.areaForm (u i₁) (u r)
    have hu1_sq : 0 < ‖u i₁‖ ^ 2 := by
      have hb2 := hu1_pos b (by rw [Fin.lt_def] at hab; omega)
      have : u i₁ ≠ 0 := fun h0 ↦ by simp [h0] at hb2
      positivity
    have hq_diff : ∀ r s : Fin (m + 3), 2 ≤ r.val → 2 ≤ s.val →
        q r - q s = ‖u i₁‖ ^ 2 * o.areaForm (u r) (u s) /
          (o.areaForm (u i₁) (u r) * o.areaForm (u i₁) (u s)) := fun r s hr hs ↦ by
      have hpr := (hu1_pos r hr).ne'; have hps := (hu1_pos s hs).ne'
      dsimp [q]
      rw [div_sub_div _ _ hpr hps, div_eq_div_iff (mul_ne_zero hpr hps) (mul_ne_zero hpr hps)]
      exact congrArg (· * _) (o.inner_mul_areaForm_sub (u i₁) (u r) (u s))
    have hq_step : ∀ (k : ℕ) (hk : k + 1 < m + 3), 2 ≤ k →
        q ⟨k + 1, hk⟩ < q ⟨k, by omega⟩ := fun k hk hk2 ↦ by
      have hk1_ge : 2 ≤ (⟨k + 1, hk⟩ : Fin (m + 3)).val := by dsimp; omega
      rw [← sub_pos, hq_diff ⟨k, by omega⟩ ⟨k + 1, hk⟩ hk2 hk1_ge]
      exact div_pos (mul_pos hu1_sq (hstep k hk (by omega)))
        (mul_pos (hu1_pos _ hk2) (hu1_pos _ hk1_ge))
    have hq_lt : ∀ (d : ℕ) (hd : a.val + d + 1 < m + 3), q ⟨a.val + d + 1, hd⟩ < q a := fun d ↦ by
      induction d with
      | zero => intro hd; simpa using hq_step a.val hd ha2
      | succ d ih => intro hd; exact (hq_step (a.val + d + 1) hd (by omega)).trans (ih (by omega))
    have hab_val : a.val < b.val := hab
    have hb_lt : a.val + (b.val - a.val - 1) + 1 < m + 3 := by have := b.isLt; omega
    have hb_eq : b = ⟨a.val + (b.val - a.val - 1) + 1, hb_lt⟩ := by ext; dsimp; omega
    have hsub_pos : 0 < q a - q b := sub_pos.mpr (hb_eq ▸ hq_lt (b.val - a.val - 1) hb_lt)
    have hb2 : 2 ≤ b.val := by omega
    rw [hq_diff a b ha2 hb2] at hsub_pos
    exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right
      (mul_pos (hu1_pos a ha2) (hu1_pos b hb2))).mp hsub_pos) hu1_sq.le

/-- The `k`-th fan triangle `(poly 0, poly (k + 1), poly (k + 2))` of a strictly positively convex
`(m + 3)`-gon anchored at vertex `0`. -/
def IsStrictlyPosConvex.fanTriangle [AddTorsor E P] {o : Orientation ℝ E (Fin 2)}
    {poly : Polygon P (m + 3)} (h : poly.IsStrictlyPosConvex o) (k : Fin (m + 1)) :
    Affine.Triangle ℝ P :=
  ⟨![poly 0, poly k.succ.castSucc, poly k.succ.succ],
    (o.areaForm_ne_zero_iff_affineIndependent _ _ _).mp
      (h.areaForm_vsub_zero_pos (by simp) (by simp [Fin.lt_def])).ne'⟩

/-- Vertex `0` of the `k`-th fan triangle `h.fanTriangle k` is the anchor vertex `poly 0`. -/
@[simp, grind =] theorem IsStrictlyPosConvex.fanTriangle_points_zero [AddTorsor E P]
    {o : Orientation ℝ E (Fin 2)} {poly : Polygon P (m + 3)} (h : poly.IsStrictlyPosConvex o)
    (k : Fin (m + 1)) : (h.fanTriangle k).points 0 = poly 0 := by rfl

/-- Vertex `1` of the `k`-th fan triangle `h.fanTriangle k` is `poly k.succ.castSucc`. -/
@[simp, grind =] theorem IsStrictlyPosConvex.fanTriangle_points_one [AddTorsor E P]
    {o : Orientation ℝ E (Fin 2)} {poly : Polygon P (m + 3)} (h : poly.IsStrictlyPosConvex o)
    (k : Fin (m + 1)) : (h.fanTriangle k).points 1 = poly k.succ.castSucc := by rfl

/-- Vertex `2` of the `k`-th fan triangle `h.fanTriangle k` is `poly k.succ.succ`. -/
@[simp, grind =] theorem IsStrictlyPosConvex.fanTriangle_points_two [AddTorsor E P]
    {o : Orientation ℝ E (Fin 2)} {poly : Polygon P (m + 3)} (h : poly.IsStrictlyPosConvex o)
    (k : Fin (m + 1)) : (h.fanTriangle k).points 2 = poly k.succ.succ := by rfl

/-- **Fan dissection**: `poly.hull ℝ = ⋃ k, (h.fanTriangle k).closedInterior`. -/
theorem IsStrictlyPosConvex.hull_eq_iUnion_fanTriangle {o : Orientation ℝ E (Fin 2)}
    {poly : Polygon E (m + 3)} (h : poly.IsStrictlyPosConvex o) :
    poly.hull ℝ = ⋃ k : Fin (m + 1), (h.fanTriangle k).closedInterior := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_two
  refine Subset.antisymm (fun x hx ↦ ?_) (iUnion_subset fun k ↦ ?_)
  · let u : Fin (m + 3) → E := fun r ↦ poly r - poly 0
    let α : Fin (m + 3) → ℝ := fun r ↦ o.areaForm (u r) (x - poly 0)
    have hx_half := mem_iInter.mp (h.hull_eq_iInter_closedEdgeHalfPlane ▸ hx)
    have hα1 : 0 ≤ α ⟨1, by omega⟩ := by
      have hrot0 : finRotate (m + 3) 0 = ⟨1, by omega⟩ :=
        Fin.ext (Fin.coe_finRotate_of_add_one_lt (by simp))
      simpa [mem_closedEdgeHalfPlane_iff, edgeVec_def, hrot0, α, u] using hx_half 0
    have hα_last : α (Fin.last (m + 2)) ≤ 0 := by
      have hlast := hx_half (Fin.last (m + 2))
      rw [mem_closedEdgeHalfPlane_iff, edgeVec_def, finRotate_last] at hlast
      have he1 : poly 0 -ᵥ poly (Fin.last (m + 2)) = -u (Fin.last (m + 2)) := (neg_sub _ _).symm
      have he2 : x -ᵥ poly (Fin.last (m + 2)) = (x - poly 0) - u (Fin.last (m + 2)) :=
        (sub_sub_sub_cancel_right _ _ _).symm
      rw [he1, he2, map_neg, LinearMap.neg_apply, map_sub, o.areaForm_apply_self, sub_zero] at hlast
      linarith [show α (Fin.last (m + 2)) = o.areaForm (u (Fin.last (m + 2))) (x - poly 0) from rfl]
    classical
    let S : Finset (Fin (m + 1)) := Finset.univ.filter (fun k ↦ 0 ≤ α k.succ.castSucc)
    have h0S : (0 : Fin (m + 1)) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (show (0 : Fin (m + 1)).succ.castSucc = ⟨1, by omega⟩ from rfl) ▸ hα1
    let k : Fin (m + 1) := S.max' ⟨0, h0S⟩
    have hα_k : 0 ≤ α k.succ.castSucc := (Finset.mem_filter.mp (S.max'_mem ⟨0, h0S⟩)).2
    have hα_k1 : α k.succ.succ ≤ 0 := by
      by_cases hklast : k = Fin.last m
      · exact (show k.succ.succ = Fin.last (m + 2) by rw [hklast]; ext; simp) ▸ hα_last
      · have hk_lt : k.val + 1 < m + 1 := by
          have := k.isLt; have : k.val ≠ m := fun he ↦ hklast (Fin.ext he); omega
        let k' : Fin (m + 1) := ⟨k.val + 1, hk_lt⟩
        have hk'_not : k' ∉ S := fun hmem ↦
          (by simp [Fin.le_def, k'] : ¬ k' ≤ k) (S.le_max' k' hmem)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk'_not
        exact ((show k'.succ.castSucc = k.succ.succ by ext; simp [k']) ▸ hk'_not).le
    set a := k.succ.castSucc; set b := k.succ.succ
    have hd_pos : 0 < o.areaForm (u a) (u b) :=
      h.areaForm_vsub_zero_pos (by simp [a]) (by simp [a, b, Fin.lt_def])
    set d := o.areaForm (u a) (u b)
    let c₁ : ℝ := -α b / d; let c₂ : ℝ := α a / d
    have hx_span : x - poly 0 = c₁ • u a + c₂ • u b := by
      have hlin := (o.areaForm_ne_zero_iff_linearIndependent).mp hd_pos.ne'
      have hfin : finrank ℝ E = 2 := Fact.out
      let B : Basis (Fin 2) ℝ E := Basis.mk hlin (Submodule.eq_top_of_finrank_eq
        ((finrank_span_eq_card hlin).trans (by rw [Fintype.card_fin, hfin]))).ge
      suffices hdiff : x - poly 0 - (c₁ • u a + c₂ • u b) = 0 from sub_eq_zero.mp hdiff
      set w := x - poly 0 - (c₁ • u a + c₂ • u b)
      have hwa : o.areaForm (u a) w = 0 := by
        dsimp [w, c₁, c₂]; rw [map_sub, map_add, map_smul, map_smul, o.areaForm_apply_self,
          smul_zero, zero_add, smul_eq_mul, div_mul_cancel₀ _ hd_pos.ne']; dsimp [α]; ring
      have hwb : o.areaForm (u b) w = 0 := by
        dsimp [w, c₁, c₂]; rw [map_sub, map_add, map_smul, map_smul, o.areaForm_apply_self,
          smul_zero, add_zero, o.areaForm_swap (u b) (u a), smul_eq_mul]
        have : c₁ * -d = α b := by dsimp [c₁]; field_simp
        rw [this]; dsimp [α]; ring
      have hw_all : o.areaForm w = 0 := by
        apply B.ext; intro j; fin_cases j <;> simp [B, o.areaForm_swap w, hwa, hwb]
      have hw_rot : o.areaForm w (o.rightAngleRotation w) = 0 := by rw [hw_all]; rfl
      rw [o.areaForm_rightAngleRotation_right, real_inner_self_eq_norm_sq] at hw_rot
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hw_rot)
    have hxa := hx_half a
    have hrot_a : finRotate (m + 3) a = b := Fin.ext (Fin.coe_finRotate_of_add_one_lt b.isLt)
    rw [mem_closedEdgeHalfPlane_iff, edgeVec_def, hrot_a] at hxa
    have hx_pa : x -ᵥ poly a = (c₁ - 1) • u a + c₂ • u b := by
      change x - poly a = _
      rw [← sub_sub_sub_cancel_right x (poly a) (poly 0), hx_span, sub_smul, one_smul]
      dsimp [u]; abel
    rw [show poly b -ᵥ poly a = u b - u a from (sub_sub_sub_cancel_right _ _ _).symm, hx_pa,
      map_sub, LinearMap.sub_apply, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      o.areaForm_apply_self, o.areaForm_apply_self, smul_zero, smul_zero, zero_add, add_zero,
      o.areaForm_swap (u b) (u a)] at hxa
    simp only [smul_eq_mul] at hxa
    have hle1 : c₁ + c₂ ≤ 1 := by nlinarith [show d = o.areaForm (u a) (u b) from rfl]
    refine mem_iUnion.mpr ⟨k, ?_⟩
    rw [← (h.fanTriangle k).convexHull_eq_closedInterior]
    let wt : Fin 3 → ℝ := ![1 - c₁ - c₂, c₁, c₂]
    have hwt_sum : ∑ j : Fin 3, wt j = 1 := by simp [Fin.sum_univ_three, wt]; ring
    have hx_comb : Finset.univ.affineCombination ℝ (h.fanTriangle k).points wt = x := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hwt_sum, Fin.sum_univ_three]
      change (1 - c₁ - c₂) • poly 0 + c₁ • poly a + c₂ • poly b = x
      rw [eq_add_of_sub_eq' hx_span]; dsimp only [u]
      rw [smul_sub, smul_sub, sub_smul, sub_smul, one_smul]; abel
    rw [← hx_comb]
    refine affineCombination_mem_convexHull (fun j _ ↦ ?_) hwt_sum
    have hc₁ : 0 ≤ c₁ := div_nonneg (neg_nonneg.mpr hα_k1) hd_pos.le
    have hc₂ : 0 ≤ c₂ := div_nonneg hα_k hd_pos.le
    fin_cases j <;> dsimp [wt] <;> linarith
  · rw [← (h.fanTriangle k).convexHull_eq_closedInterior, hull_def]
    refine convexHull_mono ?_; rintro _ ⟨j, rfl⟩
    fin_cases j <;> exact poly.apply_mem_vertexSet _

/-- **Pairwise overlap containment of fan triangles**: for `j < k`, the intersection of the `j`-th
and `k`-th fan triangles lies in `affineSpan ℝ {poly 0, poly j.succ.succ}`. -/
theorem IsStrictlyPosConvex.fanTriangle_closedInterior_inter_subset_affineSpan [AddTorsor E P]
    {o : Orientation ℝ E (Fin 2)} {poly : Polygon P (m + 3)} (h : poly.IsStrictlyPosConvex o)
    {j k : Fin (m + 1)} (hjk : j < k) :
    (h.fanTriangle j).closedInterior ∩ (h.fanTriangle k).closedInterior ⊆
      (affineSpan ℝ ({poly 0, poly j.succ.succ} : Set P) : Set P) := by
  rintro x ⟨hxj, hxk⟩
  obtain ⟨wj, hwj1, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype
    ((h.fanTriangle j).closedInterior_subset_affineSpan hxj)
  have hwj_mem := ((h.fanTriangle j).affineCombination_mem_closedInterior_iff hwj1).mp hxj
  obtain ⟨wk, hwk1, heq⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype
    ((h.fanTriangle k).closedInterior_subset_affineSpan hxk)
  have hwk_mem := ((h.fanTriangle k).affineCombination_mem_closedInterior_iff hwk1).mp (heq ▸ hxk)
  let u : Fin (m + 3) → E := fun r ↦ poly r -ᵥ poly 0
  have hvsub_j : Finset.univ.affineCombination ℝ (h.fanTriangle j).points wj -ᵥ poly 0 =
      wj 1 • u j.succ.castSucc + wj 2 • u j.succ.succ := by
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hwj1 (poly 0),
      vadd_vsub, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]; simp [u]
  have hvsub_k : Finset.univ.affineCombination ℝ (h.fanTriangle k).points wk -ᵥ poly 0 =
      wk 1 • u k.succ.castSucc + wk 2 • u k.succ.succ := by
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hwk1 (poly 0),
      vadd_vsub, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]; simp [u]
  have happly := congrArg (o.areaForm (u j.succ.succ)) (hvsub_j.symm.trans (heq ▸ hvsub_k))
  simp only [map_add, map_smul, o.areaForm_apply_self,
    o.areaForm_swap (u j.succ.succ) (u j.succ.castSucc), smul_eq_mul, mul_zero, add_zero] at happly
  have hpos_j : 0 < o.areaForm (u j.succ.castSucc) (u j.succ.succ) :=
    h.areaForm_vsub_zero_pos (by simp) (by simp [Fin.lt_def])
  have hnonneg_k1 : 0 ≤ o.areaForm (u j.succ.succ) (u k.succ.castSucc) := by
    rcases eq_or_lt_of_le (show j.succ.succ ≤ k.succ.castSucc by
      rw [Fin.le_def]; rw [Fin.lt_def] at hjk; simp; omega) with heq_idx | hlt_idx
    · rw [heq_idx, o.areaForm_apply_self]
    · exact (h.areaForm_vsub_zero_pos (by simp) hlt_idx).le
  have hpos_k2 : 0 < o.areaForm (u j.succ.succ) (u k.succ.succ) :=
    h.areaForm_vsub_zero_pos (by simp) (by rw [Fin.lt_def] at hjk ⊢; simp; omega)
  have hwj1_zero : wj 1 = 0 := by nlinarith [(hwj_mem 1).1, (hwk_mem 1).1, (hwk_mem 2).1]
  have hx_eq : Finset.univ.affineCombination ℝ (h.fanTriangle j).points wj =
      wj 2 • (poly j.succ.succ -ᵥ poly 0) +ᵥ poly 0 := by
    apply vsub_left_injective (p := poly 0)
    change Finset.univ.affineCombination ℝ (h.fanTriangle j).points wj -ᵥ poly 0 =
      (wj 2 • (poly j.succ.succ -ᵥ poly 0) +ᵥ poly 0) -ᵥ poly 0
    rw [hvsub_j, hwj1_zero, zero_smul, zero_add, vadd_vsub]
  rw [hx_eq, ← AffineMap.lineMap_apply]
  exact AffineMap.lineMap_mem _ (left_mem_affineSpan_pair ℝ _ _) (right_mem_affineSpan_pair ℝ _ _)

private lemma euclideanHausdorffMeasure_two_affineSpan_pair [MetricSpace P] [NormedAddTorsor E P]
    [MeasurableSpace P] [BorelSpace P] (a b : P) :
    μHE[2] (affineSpan ℝ ({a, b} : Set P) : Set P) = 0 := by
  borelize E
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_two
  have hfin : finrank ℝ E = 2 := Fact.out
  rw [← hfin, EuclideanGeometry.euclideanHausdorffMeasure_eq a,
    Measure.map_apply (IsometryEquiv.vaddConst a).continuous.measurable
      (AffineSubspace.isClosed_of_finiteDimensional _).measurableSet]
  set A := AffineSubspace.comap (AffineEquiv.vaddConst ℝ a).toAffineMap line[ℝ, a, b]
  change volume (A : Set E) = 0
  refine Measure.addHaar_affineSubspace volume A fun htop ↦ ?_
  have hdir : finrank ℝ line[ℝ, a, b].direction ≤ 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    by_cases hab : a -ᵥ b = 0
    · rw [hab, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
    · exact (finrank_span_singleton hab).le
  have htop_P : line[ℝ, a, b] = ⊤ := by
    ext x; have hx : x -ᵥ a ∈ A := by rw [htop]; trivial
    simpa [A, AffineSubspace.mem_comap] using hx
  rw [htop_P, AffineSubspace.direction_top, finrank_top, hfin] at hdir; omega

/-- Distinct fan triangles of a strictly positively convex `(m + 3)`-gon intersect in a set of
`μHE[2]`-measure `0`. -/
theorem IsStrictlyPosConvex.euclideanHausdorffMeasure_inter_fanTriangle [MetricSpace P]
    [NormedAddTorsor E P] [MeasurableSpace P] [BorelSpace P] {o : Orientation ℝ E (Fin 2)}
    {poly : Polygon P (m + 3)} (h : poly.IsStrictlyPosConvex o) {j k : Fin (m + 1)} (hjk : j ≠ k) :
    μHE[2] ((h.fanTriangle j).closedInterior ∩ (h.fanTriangle k).closedInterior) = 0 := by
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact measure_mono_null (h.fanTriangle_closedInterior_inter_subset_affineSpan hlt)
      (euclideanHausdorffMeasure_two_affineSpan_pair _ _)
  · rw [inter_comm]
    exact measure_mono_null (h.fanTriangle_closedInterior_inter_subset_affineSpan hgt)
      (euclideanHausdorffMeasure_two_affineSpan_pair _ _)

private lemma signedArea_eq_sum_fanTriangle_volume [MetricSpace P] [NormedAddTorsor E P]
    {o : Orientation ℝ E (Fin 2)} {poly : Polygon P (m + 3)} (h : poly.IsStrictlyPosConvex o) :
    poly.signedArea o = ∑ k : Fin (m + 1), (h.fanTriangle k).volume := by
  have hpos_tri : ∀ k : Fin (m + 1), (h.fanTriangle k).volume =
      2⁻¹ * o.areaForm (poly k.succ.castSucc -ᵥ poly 0) (poly k.succ.succ -ᵥ poly 0) := fun k ↦ by
    have hpos : 0 < (h.fanTriangle k).toPolygon.signedArea o := by
      rw [signedArea_three]
      exact mul_pos (by positivity) (h.areaForm_vsub_zero_pos (by simp) (by simp [Fin.lt_def]))
    rw [← (h.fanTriangle k).abs_signedArea_toPolygon_eq_volume o, abs_of_pos hpos, signedArea_three]
    rfl
  simp_rw [hpos_tri, ← Finset.mul_sum, poly.signedArea_eq_sum_vertex o 0]
  congr 1
  rw [Fin.sum_univ_succ, vsub_self, map_zero, LinearMap.zero_apply, zero_add, Fin.sum_univ_castSucc]
  have hlast : o.areaForm (poly (Fin.last (m + 1)).succ -ᵥ poly 0)
      (poly (finRotate (m + 3) (Fin.last (m + 1)).succ) -ᵥ poly 0) = 0 := by
    rw [show (Fin.last (m + 1)).succ = Fin.last (m + 2) by ext; simp, finRotate_last, vsub_self,
      map_zero]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrot_k : finRotate (m + 3) k.castSucc.succ = k.succ.succ :=
    Fin.ext (Fin.coe_finRotate_of_add_one_lt k.succ.succ.isLt)
  rw [hrot_k, show k.castSucc.succ = k.succ.castSucc by ext; simp]

/-- **Two-dimensional Euclidean Hausdorff real volume of a convex polygon**:
`μHE[2].real (poly.hull ℝ) = poly.signedArea o`. -/
theorem IsStrictlyPosConvex.euclideanHausdorffMeasure_real_hull_eq_signedArea
    [MeasurableSpace E] [BorelSpace E] {o : Orientation ℝ E (Fin 2)} {n : ℕ} {poly : Polygon E n}
    (h : poly.IsStrictlyPosConvex o) : μHE[2].real (poly.hull ℝ) = poly.signedArea o := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_two
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, (Nat.sub_add_cancel h.three_le).symm⟩
  have hvol_eq : (μHE[2] : Measure E) = volume := by
    rw [← (Fact.out : finrank ℝ E = 2), InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  have hbi : (⋃ k : Fin (m + 1), (h.fanTriangle k).closedInterior) =
      ⋃ k ∈ (Finset.univ : Finset (Fin (m + 1))), (h.fanTriangle k).closedInterior := by simp
  rw [h.hull_eq_iUnion_fanTriangle, hbi, measureReal_biUnion_finset₀
    (fun j _ k _ hjk ↦ h.euclideanHausdorffMeasure_inter_fanTriangle hjk)
    (fun k _ ↦ (h.fanTriangle k).measurableSet_closedInterior.nullMeasurableSet)
    (fun k _ ↦ by rw [hvol_eq]; exact (h.fanTriangle k).isCompact_closedInterior.measure_lt_top.ne),
    signedArea_eq_sum_fanTriangle_volume h]
  exact Finset.sum_congr rfl fun k _ ↦
    ((h.fanTriangle k).volume_eq_euclideanHausdorffMeasure_real_closedInterior).symm

/-- **Two-dimensional Euclidean Hausdorff `ℝ≥0∞`-measure of a convex polygon**:
`μHE[2] (poly.hull ℝ) = ENNReal.ofReal (poly.signedArea o)`. -/
theorem IsStrictlyPosConvex.euclideanHausdorffMeasure_hull_eq_ofReal_signedArea
    [MeasurableSpace E] [BorelSpace E] {o : Orientation ℝ E (Fin 2)} {n : ℕ} {poly : Polygon E n}
    (h : poly.IsStrictlyPosConvex o) :
    μHE[2] (poly.hull ℝ) = ENNReal.ofReal (poly.signedArea o) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_two
  have hvol_eq : (μHE[2] : Measure E) = volume := by
    rw [← (Fact.out : finrank ℝ E = 2), InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  rw [← h.euclideanHausdorffMeasure_real_hull_eq_signedArea, measureReal_def,
    ENNReal.ofReal_toReal (by rw [hvol_eq]; exact poly.isCompact_hull.measure_lt_top.ne)]

/-- **Lebesgue real area of a strictly positively convex polygon in `ℝ²`**:
`volume.real (poly.hull ℝ) = poly.signedArea stdPlaneOrientation`. -/
theorem IsStrictlyPosConvex.measureReal_hull_eq_signedArea {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (h : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation) :
    volume.real (poly.hull ℝ) = poly.signedArea EuclideanGeometry.stdPlaneOrientation := by
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2]
  exact h.euclideanHausdorffMeasure_real_hull_eq_signedArea

/-- **Lebesgue `ℝ≥0∞`-measure of a strictly positively convex polygon in `ℝ²`**:
`volume (poly.hull ℝ) = ENNReal.ofReal (poly.signedArea stdPlaneOrientation)`. -/
theorem IsStrictlyPosConvex.volume_hull_eq_ofReal_signedArea {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (h : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation) :
    volume (poly.hull ℝ) =
      ENNReal.ofReal (poly.signedArea EuclideanGeometry.stdPlaneOrientation) := by
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2]
  exact h.euclideanHausdorffMeasure_hull_eq_ofReal_signedArea

end FanDissection

/-! ### Section 2: Concrete Separation Witnesses in `EuclideanSpace ℝ (Fin 2)` -/

section PlanarWitnesses

open EuclideanGeometry

private lemma isStrictlyPosConvex_four_of_areaForm_pos
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h02 : 0 < stdPlaneOrientation.areaForm (poly 1 - poly 0) (poly 2 - poly 0))
    (h03 : 0 < stdPlaneOrientation.areaForm (poly 1 - poly 0) (poly 3 - poly 0))
    (h10 : 0 < stdPlaneOrientation.areaForm (poly 2 - poly 1) (poly 0 - poly 1))
    (h13 : 0 < stdPlaneOrientation.areaForm (poly 2 - poly 1) (poly 3 - poly 1))
    (h20 : 0 < stdPlaneOrientation.areaForm (poly 3 - poly 2) (poly 0 - poly 2))
    (h21 : 0 < stdPlaneOrientation.areaForm (poly 3 - poly 2) (poly 1 - poly 2))
    (h31 : 0 < stdPlaneOrientation.areaForm (poly 0 - poly 3) (poly 1 - poly 3))
    (h32 : 0 < stdPlaneOrientation.areaForm (poly 0 - poly 3) (poly 2 - poly 3)) :
    poly.IsStrictlyPosConvex stdPlaneOrientation := by
  refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
  rw [mem_openEdgeHalfPlane_iff, edgeVec_def, vsub_eq_sub, vsub_eq_sub]
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hki hkr ⊢
  all_goals first
    | exact (hki rfl).elim
    | exact (hkr (by decide)).elim
    | assumption

/-- `Polygon.unitSquarePolygon` is strictly positively convex under `stdPlaneOrientation`. -/
theorem isStrictlyPosConvex_unitSquarePolygon :
    unitSquarePolygon.IsStrictlyPosConvex stdPlaneOrientation :=
  isStrictlyPosConvex_four_of_areaForm_pos
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

/-- Non-convex simple planar dart `4`-gon `((0, 0), (2, 0), (1/2, 1/2), (0, 2))` in `ℝ²`. -/
noncomputable def dartPolygon : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[0, 0], !₂[2, 0], !₂[2⁻¹, 2⁻¹], !₂[0, 2]]⟩

/-- Definitional unfolding of `Polygon.dartPolygon`. -/
theorem dartPolygon_def :
    dartPolygon = ⟨![!₂[0, 0], !₂[2, 0], !₂[2⁻¹, 2⁻¹], !₂[0, 2]]⟩ := by rfl

/-- Vertex `0` of `Polygon.dartPolygon` is `(0, 0)`. -/
@[simp, grind =] theorem dartPolygon_zero : dartPolygon 0 = !₂[0, 0] := by rfl

/-- Vertex `1` of `Polygon.dartPolygon` is `(2, 0)`. -/
@[simp, grind =] theorem dartPolygon_one : dartPolygon 1 = !₂[2, 0] := by rfl

/-- Vertex `2` of `Polygon.dartPolygon` is `(1/2, 1/2)`. -/
@[simp, grind =] theorem dartPolygon_two : dartPolygon 2 = !₂[2⁻¹, 2⁻¹] := by rfl

/-- Vertex `3` of `Polygon.dartPolygon` is `(0, 2)`. -/
@[simp, grind =] theorem dartPolygon_three : dartPolygon 3 = !₂[0, 2] := by rfl

/-- `Polygon.dartPolygon` is not weakly positively convex. -/
theorem not_isWeaklyPosConvex_dartPolygon :
    ¬ dartPolygon.IsWeaklyPosConvex stdPlaneOrientation := by
  intro h
  have h13 := h.vertex_mem_closedEdgeHalfPlane 1 3
  simp only [mem_closedEdgeHalfPlane_iff, edgeVec_def, finRotate_apply, Fin.reduceAdd,
    dartPolygon_one, dartPolygon_two, dartPolygon_three, vsub_eq_sub, PiLp.sub_apply,
    stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h13
  norm_num at h13

/-- `Polygon.dartPolygon` is not strictly positively convex. -/
theorem not_isStrictlyPosConvex_dartPolygon :
    ¬ dartPolygon.IsStrictlyPosConvex stdPlaneOrientation :=
  fun h ↦ not_isWeaklyPosConvex_dartPolygon h.isWeaklyPosConvex

/-- `Polygon.dartPolygon` is a simple polygon over `ℝ`. -/
theorem isSimple_dartPolygon : dartPolygon.IsSimple ℝ := by
  refine ⟨fun i heq ↦ ?_, fun i j x hij hxi hxj ↦ ?_⟩
  · fin_cases i
    · have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
      simp [finRotate_apply] at this
    · have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
      simp [finRotate_apply] at this; norm_num at this
    · have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
      simp [finRotate_apply] at this
    · have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) heq
      simp [finRotate_apply] at this
  · obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hxi
    obtain ⟨t, ⟨ht0, ht1⟩, heq⟩ := hxj
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) heq
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ne_eq,
        not_true_eq_false] at hij
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, finRotate_apply,
        Fin.reduceAdd, AffineMap.lineMap_apply_module, dartPolygon_zero, dartPolygon_one,
        dartPolygon_two, dartPolygon_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    all_goals first
      | exfalso; linarith
      | exact Or.inl ⟨rfl, by rw [show s = 1 by linarith, AffineMap.lineMap_apply_one]; rfl⟩
      | exact Or.inr ⟨rfl, by rw [show s = 0 by linarith, AffineMap.lineMap_apply_zero]⟩

/-- `Polygon.dartPolygon` has strictly positive signed area `1`. -/
@[simp, grind =]
theorem signedArea_dartPolygon : dartPolygon.signedArea stdPlaneOrientation = 1 := by
  rw [signedArea_four_eq_diag]; simp; norm_num

/-- `Polygon.dartPolygon` has convex-hull Lebesgue measure `2 > 1 = signedArea`. -/
theorem measureReal_hull_dartPolygon : volume.real (dartPolygon.hull ℝ) = 2 := by
  let outerPts : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[2, 0], !₂[0, 2]]
  have hpos_outer : 0 < stdPlaneOrientation.areaForm (outerPts 1 -ᵥ outerPts 0)
      (outerPts 2 -ᵥ outerPts 0) := by simp [outerPts]
  let outerTri : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨outerPts, (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent _ _ _).mp
      hpos_outer.ne'⟩
  have hhull_eq : dartPolygon.hull ℝ = outerTri.toPolygon.hull ℝ := by
    rw [hull_def, hull_def]
    refine Subset.antisymm (convexHull_min ?_ (outerTri.toPolygon.convex_hull ℝ))
      (convexHull_mono ?_)
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact outerTri.toPolygon.apply_mem_hull ℝ 0
      · exact outerTri.toPolygon.apply_mem_hull ℝ 1
      · rw [vertexSet_def]
        let w : Fin 3 → ℝ := ![2⁻¹, 4⁻¹, 4⁻¹]
        have hw1 : ∑ k : Fin 3, w k = 1 := by simp [Fin.sum_univ_three, w]; norm_num
        have hcomb : Finset.univ.affineCombination ℝ outerTri.toPolygon w = dartPolygon 2 := by
          rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1, Fin.sum_univ_three]
          ext c; fin_cases c <;> simp [w, outerTri, outerPts] <;> norm_num
        change dartPolygon 2 ∈ _
        rw [← hcomb]
        refine affineCombination_mem_convexHull (fun k _ ↦ ?_) hw1
        fin_cases k <;> simp [w]
      · exact outerTri.toPolygon.apply_mem_hull ℝ 2
    · rintro _ ⟨j, rfl⟩; fin_cases j
      exacts [dartPolygon.apply_mem_vertexSet 0, dartPolygon.apply_mem_vertexSet 1,
        dartPolygon.apply_mem_vertexSet 3]
  have hconv_outer : outerTri.toPolygon.IsStrictlyPosConvex stdPlaneOrientation := by
    rw [outerTri.toPolygon_isStrictlyPosConvex_iff, signedArea_three]
    exact mul_pos (by positivity) hpos_outer
  rw [hhull_eq, hconv_outer.measureReal_hull_eq_signedArea, signedArea_three]
  simp [outerTri, outerPts]

/-- `Polygon.planarRhombus` is strictly positively convex under `stdPlaneOrientation`. -/
theorem isStrictlyPosConvex_planarRhombus :
    planarRhombus.IsStrictlyPosConvex stdPlaneOrientation := by
  refine isStrictlyPosConvex_four_of_areaForm_pos ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · simp only [planarRhombus_zero, planarRhombus_one, planarRhombus_two, planarRhombus_three,
        PiLp.sub_apply, stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num

/-- `Polygon.planarRhombus` is a simple polygon over `ℝ`. -/
theorem isSimple_planarRhombus : planarRhombus.IsSimple ℝ :=
  isStrictlyPosConvex_planarRhombus.isSimple

/-- `Polygon.planarRectangleOneTwo` is strictly positively convex under `stdPlaneOrientation`. -/
theorem isStrictlyPosConvex_planarRectangleOneTwo :
    planarRectangleOneTwo.IsStrictlyPosConvex stdPlaneOrientation := by
  refine isStrictlyPosConvex_four_of_areaForm_pos ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · simp only [planarRectangleOneTwo_zero, planarRectangleOneTwo_one, planarRectangleOneTwo_two,
        planarRectangleOneTwo_three, PiLp.sub_apply, stdPlaneOrientation_areaForm_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num

/-- `Polygon.planarRectangleOneTwo` is a simple polygon over `ℝ`. -/
theorem isSimple_planarRectangleOneTwo : planarRectangleOneTwo.IsSimple ℝ :=
  isStrictlyPosConvex_planarRectangleOneTwo.isSimple

/-- The self-crossing `Polygon.bowtiePolygon` has convex-hull Lebesgue measure `1` despite having
signed area `0`. -/
theorem measureReal_hull_bowtiePolygon : volume.real (bowtiePolygon.hull ℝ) = 1 := by
  have hv : bowtiePolygon.vertexSet = unitSquarePolygon.vertexSet := by
    ext x; simp only [mem_vertexSet_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩ <;> fin_cases i
    exacts [⟨0, by simpa using hi⟩, ⟨2, by simpa using hi⟩, ⟨1, by simpa using hi⟩,
      ⟨3, by simpa using hi⟩, ⟨0, by simpa using hi⟩, ⟨2, by simpa using hi⟩,
      ⟨1, by simpa using hi⟩, ⟨3, by simpa using hi⟩]
  have hhull : bowtiePolygon.hull ℝ = unitSquarePolygon.hull ℝ := by rw [hull_def, hull_def, hv]
  rw [hhull, isStrictlyPosConvex_unitSquarePolygon.measureReal_hull_eq_signedArea,
    signedArea_unitSquarePolygon]

end PlanarWitnesses

end Polygon
