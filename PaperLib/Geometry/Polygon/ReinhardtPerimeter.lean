module

public import PaperLib.Geometry.Polygon.Regular.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Order.Interval.Set.Infinite

/-!
# Reinhardt--Datta Perimeter-Diameter Inequality for Convex Polygons

Cauchy's width-projection integral formula for polygonal perimeters, global extremality of local
linear extrema on positively convex polygons, the sharp Reinhardt (1922) / Datta (1997)
perimeter-diameter bound `poly.perimeter ≤ 2 * n * D * sin (π / (2 * n))` (for both weakly and
strictly positively convex `n`-gons in any two-dimensional Euclidean affine space and on `ℂ`), and
exact sharpness on regular odd `n`-gons alongside strict inequality on regular even `n`-gons.

## Main declarations

* `OrthonormalBasis.integral_abs_inner_circle`,
  `Polygon.four_mul_perimeter_eq_integral_abs_inner`: Cauchy single-vector and polygonal
  perimeter integral formulas over the unit circle in an orthonormal basis.
* `Polygon.IsWeaklyPosConvex.le_of_localMin_at`: local minima of real linear functionals at
  strictly left-turning vertices of weakly positively convex polygons are global minima.
* `Polygon.IsWeaklyPosConvex.perimeter_le_two_mul_natCast_mul_diam_mul_sin`,
  `Polygon.IsStrictlyPosConvex.perimeter_le_two_mul_natCast_mul_diam_mul_sin`,
  `Polygon.IsStrictlyPosConvex.perimeter_le_two_mul_natCast_mul_diam_vertexSet_mul_sin`,
  `Polygon.IsStrictlyPosConvex.perimeter_le_two_mul_natCast_mul_diam_mul_sin_complex`:
  Reinhardt--Datta sharp perimeter-diameter inequalities.
* `Polygon.diam_regularOfBasis_of_odd`, `Polygon.perimeter_regularOfBasis_eq_of_odd`,
  `Polygon.diam_regular_of_odd`, `Polygon.perimeter_regular_eq_of_odd`,
  `Polygon.reinhardt_sharpness_regular_three`, `Polygon.reinhardt_sharpness_regular_five`,
  `Polygon.reinhardt_strict_lt_regular_four`: exact sharpness for odd regular `n`-gons (`n = 3`,
  `n = 5`, and general odd `n ≥ 3`) and strict suboptimality for the unit square (`n = 4`).

## References

* Stijn Cambie, Arne Decadt, Yanni Dong, Tao Hu, Quanyu Tang, *On the maximum product of
  distances of diameter $2$ point sets*, arXiv:2603.07088 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Module Set MeasureTheory
open scoped Real RealInnerProductSpace EuclideanGeometry

/-! ### Section 1: Cauchy Width-Projection Integral Identities -/

section CauchyIntegral

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hj_int : IntervalIntegrable (f j) volume a b := hf j (Finset.mem_insert_self j s)
    have hs_int : ∀ i ∈ s, IntervalIntegrable (f i) volume a b :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int := IntervalIntegrable.sum s hs_int
    rw [show (∑ i ∈ s, f i) = fun t ↦ ∑ i ∈ s, f i t from
      funext fun t ↦ Finset.sum_apply t s f] at hsum_int
    simp_rw [Finset.sum_insert hj]
    rw [intervalIntegral.integral_add hj_int hsum_int, ih hs_int]

private lemma integral_abs_cos_two_pi :
    ∫ t in (0 : ℝ)..(2 * Real.pi), |Real.cos t| = 4 := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ ↦ |Real.cos t|) volume a b :=
    fun a b ↦ (Real.continuous_cos.abs).intervalIntegrable a b
  have h01 : ∫ t in (0 : ℝ)..(Real.pi / 2), |Real.cos t| = 1 := by
    have hcongr : ∫ t in (0 : ℝ)..(Real.pi / 2), |Real.cos t| =
        ∫ t in (0 : ℝ)..(Real.pi / 2), Real.cos t := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
      rw [uIoc_of_le (by positivity)] at ht
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩)
    rw [hcongr, integral_cos, Real.sin_pi_div_two, Real.sin_zero, sub_zero]
  have h12 : ∫ t in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos t| = 2 := by
    have hcongr : ∫ t in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos t| =
        ∫ t in (Real.pi / 2)..(3 * Real.pi / 2), -Real.cos t := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
      rw [uIoc_of_le (by linarith [Real.pi_pos])] at ht
      have hsub : Real.cos (t - Real.pi) ≥ 0 := Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hcos : Real.cos t ≤ 0 := by linarith [Real.cos_sub_pi t]
      exact abs_of_nonpos hcos
    rw [hcongr, intervalIntegral.integral_neg, integral_cos,
      show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
    ring
  have h23 : ∫ t in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos t| = 1 := by
    have hcongr : ∫ t in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos t| =
        ∫ t in (3 * Real.pi / 2)..(2 * Real.pi), Real.cos t := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
      rw [uIoc_of_le (by linarith [Real.pi_pos])] at ht
      have hsub : Real.cos (t - 2 * Real.pi) ≥ 0 := Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [ht.1], by linarith [ht.2, Real.pi_pos]⟩
      have hcos : 0 ≤ Real.cos t := by simpa [Real.cos_sub_two_pi] using hsub
      exact abs_of_nonneg hcos
    rw [hcongr, integral_cos, Real.sin_two_pi,
      show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
    ring
  have hsplit : ∫ t in (0 : ℝ)..(3 * Real.pi / 2), |Real.cos t| = 3 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint 0 (Real.pi / 2)) (hint (Real.pi / 2) (3 * Real.pi / 2)), h01, h12]
    norm_num
  have hfull := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (3 * Real.pi / 2)) (hint (3 * Real.pi / 2) (2 * Real.pi))
  linarith

/-- **Cauchy single-vector projection integral**: for any orthonormal basis `b` of a
two-dimensional inner product space and any vector `v`, integrating
`|⟪v, cos t • b 0 + sin t • b 1⟫|` over `[0, 2π]` yields `4 * ‖v‖`. -/
theorem OrthonormalBasis.integral_abs_inner_circle
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis (Fin 2) ℝ E) (v : E) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), |⟪v, Real.cos t • b 0 + Real.sin t • b 1⟫| = 4 * ‖v‖ := by
  by_cases hv : v = 0
  · subst hv; simp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set x : ℝ := ⟪v, b 0⟫
  set y : ℝ := ⟪v, b 1⟫
  have hnorm_sq : ‖v‖ ^ 2 = x ^ 2 + y ^ 2 := by
    have hrep := b.repr.norm_map v
    have hsq : ‖b.repr v‖ ^ 2 = ∑ i : Fin 2, ‖(b.repr v) i‖ ^ 2 :=
      EuclideanSpace.norm_sq_eq (b.repr v)
    rw [hrep, Fin.sum_univ_two] at hsq
    simpa [x, y, b.repr_apply_apply, real_inner_comm, Real.norm_eq_abs, sq_abs] using hsq
  set z : ℂ := ⟨x / ‖v‖, y / ‖v‖⟩
  have hz_sq : Complex.normSq z = 1 := by
    rw [Complex.normSq_apply]
    calc
      (x / ‖v‖) * (x / ‖v‖) + (y / ‖v‖) * (y / ‖v‖)
        = (x ^ 2 + y ^ 2) / ‖v‖ ^ 2 := by ring
      _ = ‖v‖ ^ 2 / ‖v‖ ^ 2 := by rw [← hnorm_sq]
      _ = 1 := div_self (sq_pos_of_pos hv_pos).ne'
  have hz_norm : ‖z‖ = 1 := by
    rw [Complex.norm_def, hz_sq, Real.sqrt_one]
  have hz_ne : z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm
  set θ : ℝ := Complex.arg z
  have hcos : Real.cos θ = x / ‖v‖ := by
    rw [Complex.cos_arg hz_ne, hz_norm, div_one]
  have hsin : Real.sin θ = y / ‖v‖ := by
    rw [Complex.sin_arg, hz_norm, div_one]
  have hinner_eq : ∀ t : ℝ,
      ⟪v, Real.cos t • b 0 + Real.sin t • b 1⟫ = ‖v‖ * Real.cos (t - θ) := fun t ↦ by
    rw [inner_add_right, inner_smul_right, inner_smul_right, Real.cos_sub]
    have hx : x = ‖v‖ * Real.cos θ := by rw [hcos]; field_simp [hv_pos.ne']
    have hy : y = ‖v‖ * Real.sin θ := by rw [hsin]; field_simp [hv_pos.ne']
    change Real.cos t * x + Real.sin t * y = _
    rw [hx, hy]
    ring
  have habs_eq : ∀ t : ℝ,
      |⟪v, Real.cos t • b 0 + Real.sin t • b 1⟫| = ‖v‖ * |Real.cos (t - θ)| := fun t ↦ by
    rw [hinner_eq, abs_mul, abs_of_pos hv_pos]
  simp_rw [habs_eq]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun s ↦ |Real.cos s|) θ]
  have hper : Function.Periodic (fun s : ℝ ↦ |Real.cos s|) (2 * Real.pi) :=
    fun s ↦ by dsimp; rw [Real.cos_add_two_pi]
  have hshift := hper.intervalIntegral_add_eq (0 - θ) 0
  rw [show 0 - θ + 2 * Real.pi = 2 * Real.pi - θ by ring, zero_add] at hshift
  rw [hshift, integral_abs_cos_two_pi, mul_comm]

namespace Polygon

/-- **Cauchy polygonal perimeter formula**: for any polygon `poly : Polygon P n` and any
orthonormal basis `b : OrthonormalBasis (Fin 2) ℝ E`, `4 * poly.perimeter` equals the integral
over `[0, 2π]` of `∑ i : Fin n, |⟪poly.edgeVec i, cos t • b 0 + sin t • b 1⟫|`. -/
theorem four_mul_perimeter_eq_integral_abs_inner
    {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MetricSpace P] [NormedAddTorsor E P] {n : ℕ}
    (b : OrthonormalBasis (Fin 2) ℝ E) (poly : Polygon P n) :
    4 * poly.perimeter =
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        ∑ i : Fin n, |⟪poly.edgeVec i, Real.cos t • b 0 + Real.sin t • b 1⟫| := by
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)), IntervalIntegrable
      (fun t : ℝ ↦ |⟪poly.edgeVec i, Real.cos t • b 0 + Real.sin t • b 1⟫|)
      volume 0 (2 * Real.pi) := fun i _ ↦ by
    refine (Continuous.abs ?_).intervalIntegrable 0 (2 * Real.pi)
    exact continuous_const.inner
      ((Real.continuous_cos.smul continuous_const).add
        (Real.continuous_sin.smul continuous_const))
  rw [intervalIntegral_finset_sum Finset.univ _ hint]
  simp_rw [b.integral_abs_inner_circle, ← Finset.mul_sum, perimeter_def,
    edgeLength_eq_norm_edgeVec]

end Polygon

end CauchyIntegral

/-! ### Section 2: Convex Local-Extremum-Is-Global Lemma and Upward-Edge Sum -/

namespace Polygon

section ConvexExtrema

variable {E P : Type*} {n : ℕ}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

private lemma eq_smul_of_areaForm_eq_zero (o : Orientation ℝ E (Fin 2)) {u v : E}
    (hzero : o.areaForm u v = 0) (hu : u ≠ 0) : ∃ r : ℝ, v = r • u := by
  have hdep : ¬ LinearIndependent ℝ ![u, v] :=
    mt o.areaForm_ne_zero_iff_linearIndependent.mpr (not_not.mpr hzero)
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨g, hsum, i, hi⟩ := hdep
  rw [Fin.sum_univ_two] at hsum
  change g 0 • u + g 1 • v = 0 at hsum
  have hg1 : g 1 ≠ 0 := by
    intro hg10
    rw [hg10, zero_smul, add_zero] at hsum
    have hg0 : g 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hu
    fin_cases i
    · exact hi hg0
    · exact hi hg10
  refine ⟨-(g 0 / g 1), ?_⟩
  have hv : g 1 • v = -(g 0 • u) := eq_neg_of_add_eq_zero_right hsum
  calc
    v = (g 1)⁻¹ • (g 1 • v) := (inv_smul_smul₀ hg1 v).symm
    _ = (g 1)⁻¹ • (-(g 0 • u)) := by rw [hv]
    _ = (-(g 0 / g 1)) • u := by rw [smul_neg, smul_smul, ← neg_smul, div_eq_inv_mul]

omit [Fact (finrank ℝ E = 2)] in
/-- **Local-extremum-is-global lemma**: at any strictly left-turning vertex `m` of a weakly
positively convex polygon `poly`, every linear functional `ℓ : E →ₗ[ℝ] ℝ` having a local minimum
at `m` (`0 ≤ ℓ (poly ((finRotate n).symm m) -ᵥ poly m)` and
`0 ≤ ℓ (poly (finRotate n m) -ᵥ poly m)`) attains its global minimum on `poly` at `m`. -/
theorem IsWeaklyPosConvex.le_of_localMin_at [AddTorsor E P]
    {hdim : Fact (finrank ℝ E = 2)} {o : Orientation ℝ E (Fin 2)} {poly : Polygon P n}
    (hconv : @IsWeaklyPosConvex E P n _ _ hdim _ o poly) {m : Fin n}
    (hturn : 0 < @Orientation.areaForm E _ _ hdim o
      (poly.edgeVec ((finRotate n).symm m)) (poly.edgeVec m))
    (ℓ : E →ₗ[ℝ] ℝ)
    (hprev : 0 ≤ ℓ (poly ((finRotate n).symm m) -ᵥ poly m))
    (hnext : 0 ≤ ℓ (poly (finRotate n m) -ᵥ poly m)) (k : Fin n) :
    0 ≤ ℓ (poly k -ᵥ poly m) := by
  have : Fact (finrank ℝ E = 2) := hdim
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_two
  let mPrev : Fin n := (finRotate n).symm m
  let v₁ : E := poly mPrev -ᵥ poly m
  let v₂ : E := poly (finRotate n m) -ᵥ poly m
  have hv₁ : v₁ = -poly.edgeVec mPrev := by
    rw [edgeVec_def, Equiv.apply_symm_apply, neg_vsub_eq_vsub_rev]
  have hv₂ : v₂ = poly.edgeVec m := (edgeVec_def poly m).symm
  have hd_pos : 0 < o.areaForm v₂ v₁ := by
    rw [hv₁, hv₂, map_neg, o.areaForm_swap (poly.edgeVec m) (poly.edgeVec mPrev), neg_neg]
    exact hturn
  set d : ℝ := o.areaForm v₂ v₁
  set u : E := poly k -ᵥ poly m
  let c₁ : ℝ := o.areaForm v₂ u / d
  let c₂ : ℝ := o.areaForm u v₁ / d
  have hu_span : u = c₁ • v₁ + c₂ • v₂ := by
    have hlin : LinearIndependent ℝ ![v₂, v₁] :=
      o.areaForm_ne_zero_iff_linearIndependent.mp hd_pos.ne'
    have hfin : finrank ℝ E = 2 := Fact.out
    let B : Basis (Fin 2) ℝ E := Basis.mk hlin (Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hlin).trans (by rw [Fintype.card_fin, hfin]))).ge
    suffices hdiff : u - (c₁ • v₁ + c₂ • v₂) = 0 from sub_eq_zero.mp hdiff
    set w : E := u - (c₁ • v₁ + c₂ • v₂)
    have hw2 : o.areaForm v₂ w = 0 := by
      dsimp [w, c₁, c₂]
      rw [map_sub, map_add, map_smul, map_smul, o.areaForm_apply_self, smul_zero, add_zero,
        smul_eq_mul, div_mul_cancel₀ _ hd_pos.ne', sub_self]
    have hw1 : o.areaForm v₁ w = 0 := by
      dsimp [w, c₁, c₂]
      rw [map_sub, map_add, map_smul, map_smul, o.areaForm_apply_self, smul_zero, zero_add,
        o.areaForm_swap v₁ v₂, o.areaForm_swap v₁ u, smul_eq_mul]
      have hmul : (o.areaForm u v₁ / d) * (-d) = -o.areaForm u v₁ := by
        field_simp [hd_pos.ne']
      rw [hmul, sub_self]
    have hw_all : o.areaForm w = 0 := by
      apply B.ext; intro j
      fin_cases j
      · simpa [B, o.areaForm_swap w v₂] using hw2
      · simpa [B, o.areaForm_swap w v₁] using hw1
    have hw_rot : o.areaForm w (o.rightAngleRotation w) = 0 := by rw [hw_all]; rfl
    rw [o.areaForm_rightAngleRotation_right, real_inner_self_eq_norm_sq] at hw_rot
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hw_rot)
  have hc₁ : 0 ≤ c₁ := by
    refine div_nonneg ?_ hd_pos.le
    rw [hv₂]
    exact mem_closedEdgeHalfPlane_iff.mp (hconv.vertex_mem_closedEdgeHalfPlane m k)
  have hc₂ : 0 ≤ c₂ := by
    refine div_nonneg ?_ hd_pos.le
    have hu_eq : u = (poly k -ᵥ poly mPrev) - poly.edgeVec mPrev := by
      dsimp [u]; rw [edgeVec_def, Equiv.apply_symm_apply, vsub_sub_vsub_cancel_right]
    rw [hv₁, hu_eq, map_neg, map_sub, LinearMap.sub_apply, o.areaForm_apply_self, sub_zero,
      o.areaForm_swap (poly k -ᵥ poly mPrev) (poly.edgeVec mPrev), neg_neg]
    exact mem_closedEdgeHalfPlane_iff.mp (hconv.vertex_mem_closedEdgeHalfPlane mPrev k)
  rw [hu_span, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact add_nonneg (mul_nonneg hc₁ hprev) (mul_nonneg hc₂ hnext)

private lemma edgeVec_pos_smul_of_weaklyPosConvex_of_areaForm_le_zero [AddTorsor E P]
    {o : Orientation ℝ E (Fin 2)} {poly : Polygon P n}
    (hconv : poly.IsWeaklyPosConvex o) (harea : 0 < poly.signedArea o) {m : Fin n}
    (hle : o.areaForm (poly.edgeVec ((finRotate n).symm m)) (poly.edgeVec m) ≤ 0) :
    ∃ c : ℝ, 0 < c ∧ poly.edgeVec m = c • poly.edgeVec ((finRotate n).symm m) := by
  let mPrev : Fin n := (finRotate n).symm m
  have hge : 0 ≤ o.areaForm (poly.edgeVec mPrev) (poly.edgeVec m) := by
    have hmem := hconv.vertex_mem_closedEdgeHalfPlane mPrev (finRotate n m)
    have hv : poly (finRotate n m) -ᵥ poly mPrev = poly.edgeVec m + poly.edgeVec mPrev := by
      rw [edgeVec_def, edgeVec_def, Equiv.apply_symm_apply, vsub_add_vsub_cancel]
    rwa [mem_closedEdgeHalfPlane_iff, hv, map_add, o.areaForm_apply_self, add_zero] at hmem
  have hzero : o.areaForm (poly.edgeVec mPrev) (poly.edgeVec m) = 0 := le_antisymm hle hge
  have hePrev : poly.edgeVec mPrev ≠ 0 := by
    rw [edgeVec_def, vsub_ne_zero]
    exact (hconv.hasNondegenerateEdges mPrev).symm
  obtain ⟨c, hc_eq⟩ := eq_smul_of_areaForm_eq_zero o hzero hePrev
  have heNext : poly.edgeVec m ≠ 0 := by
    rw [edgeVec_def, vsub_ne_zero]
    exact (hconv.hasNondegenerateEdges m).symm
  have hc_ne : c ≠ 0 := by
    intro hc0; rw [hc0, zero_smul] at hc_eq; exact heNext hc_eq
  refine ⟨c, lt_of_le_of_ne (not_lt.mp fun hc_neg ↦ ?_) hc_ne.symm, hc_eq⟩
  have hcol : ∀ k : Fin n, o.areaForm (poly.edgeVec mPrev) (poly k -ᵥ poly m) = 0 := fun k ↦ by
    have h1 : 0 ≤ o.areaForm (poly.edgeVec mPrev) (poly k -ᵥ poly m) := by
      have hk := mem_closedEdgeHalfPlane_iff.mp (hconv.vertex_mem_closedEdgeHalfPlane mPrev k)
      have hv : poly k -ᵥ poly m = (poly k -ᵥ poly mPrev) - poly.edgeVec mPrev := by
        rw [edgeVec_def, Equiv.apply_symm_apply, vsub_sub_vsub_cancel_right]
      rwa [hv, map_sub, o.areaForm_apply_self, sub_zero]
    have h2 : 0 ≤ c * o.areaForm (poly.edgeVec mPrev) (poly k -ᵥ poly m) := by
      have hk := mem_closedEdgeHalfPlane_iff.mp (hconv.vertex_mem_closedEdgeHalfPlane m k)
      rwa [hc_eq, map_smul, LinearMap.smul_apply, smul_eq_mul] at hk
    have hle0 : o.areaForm (poly.edgeVec mPrev) (poly k -ᵥ poly m) ≤ 0 :=
      nonpos_of_mul_nonneg_right h2 hc_neg
    exact le_antisymm hle0 h1
  have harea0 : poly.signedArea o = 0 := by
    rw [poly.signedArea_eq_sum_vertex o m]
    have hsum0 : ∑ i : Fin n, o.areaForm (poly i -ᵥ poly m) (poly (finRotate n i) -ᵥ poly m) =
        0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      obtain ⟨ri, hri⟩ := eq_smul_of_areaForm_eq_zero o (hcol i) hePrev
      obtain ⟨rj, hrj⟩ := eq_smul_of_areaForm_eq_zero o (hcol (finRotate n i)) hePrev
      rw [hri, hrj, map_smul, map_smul, LinearMap.smul_apply, o.areaForm_apply_self,
        smul_zero, smul_zero]
    rw [hsum0, mul_zero]
  linarith

private lemma sum_upward_edgeVec_eq_vsub [AddTorsor E P]
    {o : Orientation ℝ E (Fin 2)} {poly : Polygon P n}
    (hconv : poly.IsWeaklyPosConvex o) (harea : 0 < poly.signedArea o) (u : E)
    (hsep : ∀ i j : Fin n, i ≠ j → ⟪poly i -ᵥ poly j, u⟫ ≠ 0) :
    ∃ a b : Fin n, ∃ S : Finset (Fin n),
      (∀ k : Fin n, k ∈ S ↔ 0 < ⟪poly.edgeVec k, u⟫) ∧
        ∑ k ∈ S, poly.edgeVec k = poly b -ᵥ poly a := by
  have hn3 : 3 ≤ n := by
    by_contra hn
    have h0 := poly.signedArea_of_le_two o (by omega)
    linarith
  have : NeZero n := ⟨by omega⟩
  have hrot_ne : ∀ k : Fin n, finRotate n k ≠ k := fun k h ↦ by
    rw [finRotate_apply] at h
    have h1 : (1 : Fin n) = 0 := add_left_cancel (h.trans (add_zero k).symm)
    have hval := congrArg Fin.val h1
    simp [Nat.mod_eq_of_lt (show 1 < n by omega)] at hval
  let ℓ : E →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ⟪v, u⟫
      map_add' := fun x y ↦ inner_add_left x y u
      map_smul' := fun r x ↦ inner_smul_left x u r }
  let f : Fin n → ℝ := fun k ↦ ℓ (poly k -ᵥ poly 0)
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hsub : f i - f j = ⟪poly i -ᵥ poly j, u⟫ := by
      dsimp [f, ℓ]
      rw [← inner_sub_left, vsub_sub_vsub_cancel_right]
    exact hsep i j hne (hsub ▸ sub_eq_zero.mpr hij)
  obtain ⟨a, _, ha_min⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  obtain ⟨b, _, hb_max⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hab : a ≠ b := by
    intro heq
    have hne := hrot_ne a
    have hlt : f a < f (finRotate n a) :=
      lt_of_le_of_ne (ha_min _ (Finset.mem_univ _)) (hf_inj.ne hne.symm)
    have hle := hb_max (finRotate n a) (Finset.mem_univ _)
    rw [← heq] at hle
    linarith
  let d : Fin n → ℝ := fun k ↦ ℓ (poly.edgeVec k)
  have hd_eq : ∀ k : Fin n, d k = f (finRotate n k) - f k := fun k ↦ by
    dsimp [d, f, ℓ]
    rw [edgeVec_def, ← inner_sub_left, vsub_sub_vsub_cancel_right]
  have hd_ne : ∀ k : Fin n, d k ≠ 0 := fun k ↦ by
    rw [hd_eq, sub_ne_zero]
    exact hf_inj.ne (hrot_ne k)
  have hlmin : ∀ m : Fin n, d ((finRotate n).symm m) < 0 → 0 < d m → m = a := by
    intro m hm1 hm2
    have hturn : 0 < o.areaForm (poly.edgeVec ((finRotate n).symm m)) (poly.edgeVec m) := by
      by_contra hle
      push Not at hle
      obtain ⟨c, hc, hc_eq⟩ :=
        edgeVec_pos_smul_of_weaklyPosConvex_of_areaForm_le_zero hconv harea hle
      have hdm : d m = c * d ((finRotate n).symm m) := by
        dsimp [d]
        rw [hc_eq, map_smul, smul_eq_mul]
      nlinarith
    have hprev : 0 ≤ ℓ (poly ((finRotate n).symm m) -ᵥ poly m) := by
      have hneg : poly ((finRotate n).symm m) -ᵥ poly m =
          -poly.edgeVec ((finRotate n).symm m) := by
        rw [edgeVec_def, Equiv.apply_symm_apply, neg_vsub_eq_vsub_rev]
      rw [hneg, map_neg]
      exact neg_nonneg.mpr hm1.le
    have hnext : 0 ≤ ℓ (poly (finRotate n m) -ᵥ poly m) := by
      rw [← edgeVec_def]
      exact hm2.le
    have hle := hconv.le_of_localMin_at hturn ℓ hprev hnext a
    have hfa : f a - f m = ℓ (poly a -ᵥ poly m) := by
      dsimp [f, ℓ]
      rw [← inner_sub_left, vsub_sub_vsub_cancel_right]
    have hmin_le : f m ≤ f a := by linarith
    exact hf_inj (le_antisymm hmin_le (ha_min m (Finset.mem_univ m)))
  have hlmax : ∀ m : Fin n, 0 < d ((finRotate n).symm m) → d m < 0 → m = b := by
    intro m hm1 hm2
    have hturn : 0 < o.areaForm (poly.edgeVec ((finRotate n).symm m)) (poly.edgeVec m) := by
      by_contra hle
      push Not at hle
      obtain ⟨c, hc, hc_eq⟩ :=
        edgeVec_pos_smul_of_weaklyPosConvex_of_areaForm_le_zero hconv harea hle
      have hdm : d m = c * d ((finRotate n).symm m) := by
        dsimp [d]
        rw [hc_eq, map_smul, smul_eq_mul]
      nlinarith
    have hprev : 0 ≤ (-ℓ) (poly ((finRotate n).symm m) -ᵥ poly m) := by
      have hneg : poly ((finRotate n).symm m) -ᵥ poly m =
          -poly.edgeVec ((finRotate n).symm m) := by
        rw [edgeVec_def, Equiv.apply_symm_apply, neg_vsub_eq_vsub_rev]
      rw [hneg, LinearMap.neg_apply, map_neg, neg_neg]
      exact hm1.le
    have hnext : 0 ≤ (-ℓ) (poly (finRotate n m) -ᵥ poly m) := by
      rw [← edgeVec_def, LinearMap.neg_apply]
      exact neg_nonneg.mpr hm2.le
    have hle := hconv.le_of_localMin_at hturn (-ℓ) hprev hnext b
    have hfb : f m - f b = (-ℓ) (poly b -ᵥ poly m) := by
      rw [LinearMap.neg_apply]
      dsimp [f, ℓ]
      rw [← inner_sub_left, vsub_sub_vsub_cancel_right, ← neg_vsub_eq_vsub_rev (poly b) (poly m),
        inner_neg_left]
    have hmax_le : f b ≤ f m := by linarith
    exact hf_inj (le_antisymm (hb_max m (Finset.mem_univ m)) hmax_le)
  have hda : 0 < d a := by
    rw [hd_eq, sub_pos]
    exact lt_of_le_of_ne (ha_min _ (Finset.mem_univ _)) (hf_inj.ne (hrot_ne a).symm)
  have hdb : d b < 0 := by
    rw [hd_eq, sub_neg]
    exact lt_of_le_of_ne (hb_max _ (Finset.mem_univ _)) (hf_inj.ne (hrot_ne b))
  let R : Fin n := b - a
  have hR_ne : R ≠ 0 := sub_ne_zero.mpr hab.symm
  have hR_pos : 0 < R.val := Nat.pos_of_ne_zero fun hz ↦ hR_ne (Fin.ext hz)
  have hR_lt : R.val < n := R.isLt
  let fcast : ℕ → Fin n := fun j ↦ ⟨j % n, Nat.mod_lt j (by omega)⟩
  have hfcast_zero : fcast 0 = 0 := by ext; simp [fcast]
  have hfcast_succ : ∀ j : ℕ, fcast (j + 1) = fcast j + 1 := fun j ↦ by
    ext
    simp [fcast, Fin.val_add, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < n by omega)]
  have hfcast_fin : ∀ r : Fin n, fcast r.val = r := fun r ↦ by
    ext; simp [fcast, Nat.mod_eq_of_lt r.isLt]
  have hpos_arc : ∀ j : ℕ, j < R.val → 0 < d (a + fcast j) := by
    intro j
    induction j with
    | zero => intro _; simpa [hfcast_zero] using hda
    | succ j ih =>
      intro hj
      have hprev_pos : 0 < d (a + fcast j) := ih (by omega)
      let m : Fin n := a + fcast (j + 1)
      have hsymm : (finRotate n).symm m = a + fcast j := by
        apply (finRotate n).symm_apply_eq.mpr
        rw [finRotate_apply]
        simp [m, hfcast_succ, add_assoc]
      have hm_ne : m ≠ b := by
        intro heq
        have h1 : fcast (j + 1) = R := by
          dsimp [R]
          exact add_left_cancel (heq.trans (add_sub_cancel a b).symm)
        have hval := congrArg Fin.val h1
        change (j + 1) % n = R.val at hval
        rw [Nat.mod_eq_of_lt (by omega)] at hval
        omega
      rcases lt_or_gt_of_ne (hd_ne m) with hlt | hgt
      · exact absurd (hlmax m (hsymm ▸ hprev_pos) hlt) hm_ne
      · exact hgt
  have hneg_arc : ∀ t : ℕ, R.val + t < n → d (a + fcast (R.val + t)) < 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      have hb_eq : a + fcast (R.val + 0) = b := by
        rw [add_zero, hfcast_fin]; exact add_sub_cancel a b
      rw [hb_eq]
      exact hdb
    | succ t ih =>
      intro ht
      have hprev_neg : d (a + fcast (R.val + t)) < 0 := ih (by omega)
      let m : Fin n := a + fcast (R.val + (t + 1))
      have hsymm : (finRotate n).symm m = a + fcast (R.val + t) := by
        apply (finRotate n).symm_apply_eq.mpr
        have hadd : R.val + (t + 1) = (R.val + t) + 1 := by omega
        dsimp [m]
        rw [finRotate_apply, hadd, hfcast_succ, ← add_assoc]
      have hm_ne : m ≠ a := by
        intro heq
        have h1 : fcast (R.val + (t + 1)) = 0 :=
          add_left_cancel (heq.trans (add_zero a).symm)
        have hval := congrArg Fin.val h1
        change (R.val + (t + 1)) % n = 0 at hval
        rw [Nat.mod_eq_of_lt ht] at hval
        omega
      rcases lt_or_gt_of_ne (hd_ne m) with hlt | hgt
      · exact hlt
      · exact absurd (hlmin m (hsymm ▸ hprev_neg) hgt) hm_ne
  have harc_pos : ∀ r : Fin n, r.val < R.val → 0 < d (a + r) := fun r hr ↦ by
    simpa [hfcast_fin] using hpos_arc r.val hr
  have harc_neg : ∀ r : Fin n, R.val ≤ r.val → d (a + r) < 0 := fun r hr ↦ by
    have ht : R.val + (r.val - R.val) < n := by have := r.isLt; omega
    have hr_eq : fcast (R.val + (r.val - R.val)) = r := by
      rw [Nat.add_sub_of_le hr, hfcast_fin]
    simpa [hr_eq] using hneg_arc (r.val - R.val) ht
  let S : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ 0 < d k)
  refine ⟨a, b, S, fun k ↦ by simp [S, d, ℓ], ?_⟩
  have hS_bij : ∑ k ∈ S, poly.edgeVec k =
      ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.val < R.val), poly.edgeVec (a + r) := by
    refine Finset.sum_bij (fun k _ ↦ k - a) ?_ ?_ ?_ ?_
    · intro k hk
      have hdk : 0 < d k := (Finset.mem_filter.mp hk).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      have hneg := harc_neg (k - a) (not_lt.mp hge)
      rw [add_sub_cancel] at hneg
      linarith
    · intro k₁ _ k₂ _ h; exact sub_left_inj.mp h
    · intro r hr
      have hr' := (Finset.mem_filter.mp hr).2
      refine ⟨a + r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, harc_pos r hr'⟩,
        add_sub_cancel_left a r⟩
    · intro k _; rw [add_sub_cancel]
  let g : ℕ → E := fun j ↦ poly (a + fcast j) -ᵥ poly a
  have hbij : ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.val < R.val),
      poly.edgeVec (a + r) = ∑ j ∈ Finset.range R.val, (g (j + 1) - g j) := by
    refine Finset.sum_bij (fun r _ ↦ r.val) ?_ ?_ ?_ ?_
    · intro r hr
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
    · intro r₁ _ r₂ _ h; exact Fin.ext h
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      refine ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, rfl⟩
    · intro r _
      dsimp [g]
      rw [hfcast_succ, hfcast_fin, edgeVec_def, finRotate_apply, ← add_assoc,
        vsub_sub_vsub_cancel_right]
  rw [hS_bij, hbij, Finset.sum_range_sub]
  dsimp [g]
  have haR : a + fcast R.val = b := by
    rw [hfcast_fin]; exact add_sub_cancel a b
  rw [haR, hfcast_zero, add_zero, vsub_self, sub_zero]

end ConvexExtrema

/-! ### Section 3: Reinhardt--Datta Perimeter-Diameter Inequality -/

section ReinhardtInequality

private noncomputable def halfAngleRoot {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : OrthonormalBasis (Fin 2) ℝ E) (w : E) : ℝ :=
  let x := ⟪w, b 0⟫
  let y := ⟪w, b 1⟫
  if x = 0 then 0
  else if 0 < x then Complex.arg ⟨-y, x⟩
  else Complex.arg ⟨y, -x⟩

private lemma arg_pos_lt_pi_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    0 < Complex.arg z ∧ Complex.arg z < Real.pi := by
  have hz_ne : z ≠ 0 := by intro h0; rw [h0, Complex.zero_im] at hz; exact lt_irrefl 0 hz
  have hsin : 0 < Real.sin (Complex.arg z) := by
    rw [Complex.sin_arg]
    exact div_pos hz (norm_pos_iff.mpr hz_ne)
  have h1 := Complex.neg_pi_lt_arg z
  have h2 := Complex.arg_le_pi z
  constructor
  · by_contra hle
    push Not at hle
    have hnonpos : Real.sin (Complex.arg z) ≤ 0 := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hle) (by linarith)
      simpa [Real.sin_neg] using this
    linarith
  · refine lt_of_le_of_ne h2 fun heq ↦ ?_
    rw [heq, Real.sin_pi] at hsin
    exact lt_irrefl 0 hsin

private lemma halfAngleRoot_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis (Fin 2) ℝ E) (w : E) :
    0 ≤ halfAngleRoot b w ∧ halfAngleRoot b w < Real.pi := by
  dsimp [halfAngleRoot]
  split_ifs with hx0 hxpos
  · exact ⟨le_rfl, Real.pi_pos⟩
  · exact ⟨(arg_pos_lt_pi_of_im_pos hxpos).1.le, (arg_pos_lt_pi_of_im_pos hxpos).2⟩
  · have hxneg : 0 < -⟪w, b 0⟫ := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hxpos) hx0)
    exact ⟨(arg_pos_lt_pi_of_im_pos hxneg).1.le, (arg_pos_lt_pi_of_im_pos hxneg).2⟩

private lemma halfAngleRoot_eq_zero_of_inner_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : OrthonormalBasis (Fin 2) ℝ E) {w : E}
    (hw : ⟪w, b 0⟫ = 0) : halfAngleRoot b w = 0 := by
  simp [halfAngleRoot, hw]

private lemma eq_halfAngleRoot_or_add_pi {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : OrthonormalBasis (Fin 2) ℝ E) {w : E} (hw : w ≠ 0)
    {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t < 2 * Real.pi)
    (hz : ⟪w, Real.cos t • b 0 + Real.sin t • b 1⟫ = 0) :
    t = halfAngleRoot b w ∨ t = halfAngleRoot b w + Real.pi := by
  set x : ℝ := ⟪w, b 0⟫
  set y : ℝ := ⟪w, b 1⟫
  have hxy : x * Real.cos t + y * Real.sin t = 0 := by
    simpa [x, y, inner_add_right, inner_smul_right, mul_comm] using hz
  have hnorm_sq : ‖w‖ ^ 2 = x ^ 2 + y ^ 2 := by
    have hrep := b.repr.norm_map w
    have hsq : ‖b.repr w‖ ^ 2 = ∑ i : Fin 2, ‖(b.repr w) i‖ ^ 2 :=
      EuclideanSpace.norm_sq_eq (b.repr w)
    rw [hrep, Fin.sum_univ_two] at hsq
    simpa [x, y, b.repr_apply_apply, real_inner_comm, Real.norm_eq_abs, sq_abs] using hsq
  have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h0
    push Not at h0
    rw [h0.1, h0.2] at hnorm_sq
    have hwn : ‖w‖ = 0 := sq_eq_zero_iff.mp (by linarith)
    exact hw (norm_eq_zero.mp hwn)
  by_cases hx0 : x = 0
  · have hy0 : y ≠ 0 := hxy_ne.resolve_left (not_not.mpr hx0)
    rw [hx0, zero_mul, zero_add, mul_eq_zero] at hxy
    have hsin0 : Real.sin t = 0 := hxy.resolve_left hy0
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin0
    have hm0 : (0 : ℤ) ≤ m := by
      by_contra hneg
      have hml : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      nlinarith [Real.pi_pos]
    have hm2 : m < 2 := by
      by_contra hge
      have hml : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
      nlinarith [Real.pi_pos]
    have hm_int : m = 0 ∨ m = 1 := by omega
    rw [halfAngleRoot_eq_zero_of_inner_zero b hx0]
    rcases hm_int with rfl | rfl
    · left; simpa using hm.symm
    · right; simpa using hm.symm
  · have hsin_eq : Real.sin (halfAngleRoot b w - t) = 0 := by
      rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
      · let z : ℂ := ⟨y, -x⟩
        have hz_ne : z ≠ 0 := by
          intro h0; have : z.im = 0 := by rw [h0]; rfl
          dsimp [z] at this; linarith
        have hψ : halfAngleRoot b w = Complex.arg z := by
          dsimp only [halfAngleRoot]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx0),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hx_neg.le))]
        have hcos : Real.cos (halfAngleRoot b w) = y / ‖z‖ := by
          rw [hψ, Complex.cos_arg hz_ne]
        have hsin : Real.sin (halfAngleRoot b w) = (-x) / ‖z‖ := by
          rw [hψ, Complex.sin_arg]
        rw [Real.sin_sub, hsin, hcos]
        have heq : ((-x) / ‖z‖) * Real.cos t - (y / ‖z‖) * Real.sin t =
            -(x * Real.cos t + y * Real.sin t) / ‖z‖ := by ring
        rw [heq, hxy, neg_zero, zero_div]
      · let z : ℂ := ⟨-y, x⟩
        have hz_ne : z ≠ 0 := by
          intro h0; have : z.im = 0 := by rw [h0]; rfl
          dsimp [z] at this; linarith
        have hψ : halfAngleRoot b w = Complex.arg z := by
          dsimp only [halfAngleRoot]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx0),
            ite_eq_left_iff.mpr (fun h ↦ absurd hx_pos h)]
        have hcos : Real.cos (halfAngleRoot b w) = (-y) / ‖z‖ := by
          rw [hψ, Complex.cos_arg hz_ne]
        have hsin : Real.sin (halfAngleRoot b w) = x / ‖z‖ := by
          rw [hψ, Complex.sin_arg]
        rw [Real.sin_sub, hsin, hcos]
        have heq : (x / ‖z‖) * Real.cos t - ((-y) / ‖z‖) * Real.sin t =
            (x * Real.cos t + y * Real.sin t) / ‖z‖ := by ring
        rw [heq, hxy, zero_div]
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin_eq
    have hψ_bounds := halfAngleRoot_nonneg b w
    have hm_gt : -2 < m := by
      by_contra hle
      have hml : (m : ℝ) ≤ -2 := by exact_mod_cast (show m ≤ -2 by omega)
      nlinarith [Real.pi_pos]
    have hm_lt : m < 1 := by
      by_contra hge
      have hml : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      nlinarith [Real.pi_pos]
    have hm_int : m = 0 ∨ m = -1 := by omega
    rcases hm_int with rfl | rfl
    · left; rw [Int.cast_zero, zero_mul] at hm; linarith
    · right; rw [Int.cast_neg, Int.cast_one] at hm; linarith

private lemma intervalIntegral_inner_circle_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : OrthonormalBasis (Fin 2) ℝ E) (d : E) {D α β : ℝ}
    (hD : 0 ≤ D) (hd : ‖d‖ ≤ D) (hαβ : α ≤ β) (hπ : β - α ≤ Real.pi) :
    ∫ t in α..β, ⟪d, Real.cos t • b 0 + Real.sin t • b 1⟫ ≤
      2 * D * Real.sin ((β - α) / 2) := by
  set x : ℝ := ⟪d, b 0⟫
  set y : ℝ := ⟪d, b 1⟫
  have hnorm_sq : x ^ 2 + y ^ 2 = ‖d‖ ^ 2 := by
    have hrep := b.repr.norm_map d
    have hsq : ‖b.repr d‖ ^ 2 = ∑ i : Fin 2, ‖(b.repr d) i‖ ^ 2 :=
      EuclideanSpace.norm_sq_eq (b.repr d)
    rw [hrep, Fin.sum_univ_two] at hsq
    simpa [x, y, b.repr_apply_apply, real_inner_comm, Real.norm_eq_abs, sq_abs] using hsq.symm
  have hint_fn : (fun t : ℝ ↦ ⟪d, Real.cos t • b 0 + Real.sin t • b 1⟫) =
      fun t : ℝ ↦ x * Real.cos t + y * Real.sin t := funext fun t ↦ by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    ring
  have hf_int : IntervalIntegrable (fun t : ℝ ↦ x * Real.cos t) volume α β :=
    (continuous_const.mul Real.continuous_cos).intervalIntegrable α β
  have hg_int : IntervalIntegrable (fun t : ℝ ↦ y * Real.sin t) volume α β :=
    (continuous_const.mul Real.continuous_sin).intervalIntegrable α β
  rw [hint_fn, intervalIntegral.integral_add hf_int hg_int,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos, integral_sin]
  set A : ℝ := Real.sin β - Real.sin α
  set B : ℝ := Real.cos α - Real.cos β
  have htrig : A ^ 2 + B ^ 2 = (2 * Real.sin ((β - α) / 2)) ^ 2 := by
    have hsub := Real.cos_sub β α
    have hcos2 : Real.cos (β - α) = Real.cos ((β - α) / 2) ^ 2 - Real.sin ((β - α) / 2) ^ 2 := by
      simpa [show 2 * ((β - α) / 2) = β - α by ring] using Real.cos_two_mul' ((β - α) / 2)
    dsimp [A, B]
    nlinarith [Real.cos_sq_add_sin_sq α, Real.cos_sq_add_sin_sq β,
      Real.sin_sq_add_cos_sq ((β - α) / 2)]
  have hsin_nonneg : 0 ≤ Real.sin ((β - α) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hcs : (x * A + y * B) ^ 2 ≤ (x ^ 2 + y ^ 2) * (A ^ 2 + B ^ 2) := by
    nlinarith [sq_nonneg (x * B - y * A)]
  have hbound_sq : (x * A + y * B) ^ 2 ≤ (2 * D * Real.sin ((β - α) / 2)) ^ 2 := by
    calc
      (x * A + y * B) ^ 2 ≤ (x ^ 2 + y ^ 2) * (A ^ 2 + B ^ 2) := hcs
      _ = ‖d‖ ^ 2 * (2 * Real.sin ((β - α) / 2)) ^ 2 := by rw [hnorm_sq, htrig]
      _ ≤ D ^ 2 * (2 * Real.sin ((β - α) / 2)) ^ 2 := by gcongr
      _ = (2 * D * Real.sin ((β - α) / 2)) ^ 2 := by ring
  have hrhs_nonneg : 0 ≤ 2 * D * Real.sin ((β - α) / 2) := by positivity
  exact (abs_le_of_sq_le_sq' hbound_sq hrhs_nonneg).2

variable {E P : Type*} {n : ℕ}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable [MetricSpace P] [NormedAddTorsor E P]

omit [Fact (finrank ℝ E = 2)] in
/-- **Reinhardt--Datta inequality for weakly positively convex polygons**: if `poly : Polygon P n`
is weakly positively convex with pairwise distinct vertices and strictly positive signed area, and
every pair of vertices lies at distance at most `D`, then
`poly.perimeter ≤ 2 * (n : ℝ) * D * Real.sin (Real.pi / (2 * n))`. -/
theorem IsWeaklyPosConvex.perimeter_le_two_mul_natCast_mul_diam_mul_sin
    {hdim : Fact (finrank ℝ E = 2)} {o : Orientation ℝ E (Fin 2)} {poly : Polygon P n}
    (hconv : @IsWeaklyPosConvex E P n _ _ hdim _ o poly) (hinj : Function.Injective poly)
    (harea : 0 < @Polygon.signedArea E P n _ _ hdim _ o poly) {D : ℝ}
    (hdiam : ∀ i j : Fin n, dist (poly i) (poly j) ≤ D) :
    poly.perimeter ≤ 2 * (n : ℝ) * D * Real.sin (Real.pi / (2 * n)) := by
  have : Fact (finrank ℝ E = 2) := hdim
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_two
  have hn3 : 3 ≤ n := by
    by_contra hn
    have h0 := poly.signedArea_of_le_two o (by omega)
    linarith
  have hn_pos : 0 < n := by omega
  have : NeZero (2 * n) := ⟨by omega⟩
  let i₀ : Fin n := ⟨0, hn_pos⟩
  have hD_nonneg : 0 ≤ D := by simpa using hdiam i₀ i₀
  have he₀ : poly.edgeVec i₀ ≠ 0 := by
    rw [Polygon.edgeVec_def, vsub_ne_zero]
    exact (hconv.hasNondegenerateEdges i₀).symm
  let b₁ : E := ‖poly.edgeVec i₀‖⁻¹ • poly.edgeVec i₀
  have hb₁ : ‖b₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr he₀)]
  let b₀ : E := o.rightAngleRotation b₁
  have hb₀ : ‖b₀‖ = 1 := by dsimp [b₀]; rw [o.rightAngleRotation.norm_map, hb₁]
  have hb₀₁ : ⟪b₀, b₁⟫ = 0 := o.inner_rightAngleRotation_self b₁
  have hb₁₀ : ⟪b₁, b₀⟫ = 0 := by rw [real_inner_comm, hb₀₁]
  have hon : Orthonormal ℝ ![b₀, b₁] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hb₀, hb₁, hb₀₁, hb₁₀]
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range ![b₀, b₁]) := by
    have hfin : finrank ℝ E = 2 := Fact.out
    exact le_of_eq (Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hon.linearIndependent).trans (by simp [hfin]))).symm
  let b : OrthonormalBasis (Fin 2) ℝ E := OrthonormalBasis.mk hon hsp
  have hb_zero : b 0 = b₀ := by simp [b, OrthonormalBasis.coe_mk]
  have he₀_perp : ⟪poly.edgeVec i₀, b 0⟫ = 0 := by
    have heq : poly.edgeVec i₀ = ‖poly.edgeVec i₀‖ • b₁ := by
      dsimp [b₁]; rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr he₀)]
    rw [hb_zero, heq, inner_smul_left]
    simp [hb₁₀]
  let u : ℝ → E := fun t ↦ Real.cos t • b 0 + Real.sin t • b 1
  let e_ext : ℕ → E := fun j ↦ poly.edgeVec ⟨j % n, Nat.mod_lt j hn_pos⟩
  let α : Fin (2 * n) → ℝ := fun j ↦
    if j.val < n then halfAngleRoot b (e_ext j.val)
    else halfAngleRoot b (e_ext (j.val - n)) + Real.pi
  have hα_lt (j : Fin (2 * n)) (hj : j.val < n) :
      α j = halfAngleRoot b (poly.edgeVec ⟨j.val, hj⟩) := by
    dsimp [α]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
    congr 1; dsimp [e_ext]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt hj)
  have hα_ge (j : Fin (2 * n)) (hj : n ≤ j.val) :
      α j = halfAngleRoot b (poly.edgeVec ⟨j.val - n, by omega⟩) + Real.pi := by
    dsimp [α]
    split_ifs with h
    · exfalso; exact absurd h (not_lt.mpr hj)
    · congr 2; dsimp [e_ext]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hα_0 : α ⟨0, by omega⟩ = 0 := by
    rw [hα_lt ⟨0, by omega⟩ hn_pos]
    exact halfAngleRoot_eq_zero_of_inner_zero b he₀_perp
  have hα_n : α ⟨n, by omega⟩ = Real.pi := by
    rw [hα_ge ⟨n, by omega⟩ le_rfl]
    have hi0 : (⟨(⟨n, by omega⟩ : Fin (2 * n)).val - n, by omega⟩ : Fin n) = i₀ := by
      ext; simp [i₀]
    rw [hi0, halfAngleRoot_eq_zero_of_inner_zero b he₀_perp, zero_add]
  have hα_bounds : ∀ j : Fin (2 * n), 0 ≤ α j ∧ α j < 2 * Real.pi := fun j ↦ by
    by_cases h : j.val < n
    · rw [hα_lt j h]
      have hb := halfAngleRoot_nonneg b (poly.edgeVec ⟨j.val, h⟩)
      exact ⟨hb.1, by linarith [Real.pi_pos]⟩
    · rw [hα_ge j (not_lt.mp h)]
      have hb := halfAngleRoot_nonneg b (poly.edgeVec ⟨j.val - n, by omega⟩)
      exact ⟨by linarith [Real.pi_pos], by linarith⟩
  let σ : Equiv.Perm (Fin (2 * n)) := Tuple.sort α
  let s : Fin (2 * n) → ℝ := α ∘ σ
  have hs_mono : Monotone s := Tuple.monotone_sort α
  let a : ℕ → ℝ := fun j ↦
    if j < 2 * n then s ⟨j % (2 * n), Nat.mod_lt j (by omega)⟩ else 2 * Real.pi
  have ha_lt (j : ℕ) (hj : j < 2 * n) : a j = s ⟨j, hj⟩ := by
    dsimp [a]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt hj)
  have ha0 : a 0 = 0 := by
    rw [ha_lt 0 (by omega)]
    have h0le : 0 ≤ s ⟨0, by omega⟩ := (hα_bounds (σ ⟨0, by omega⟩)).1
    have hle0 : s ⟨0, by omega⟩ ≤ 0 := by
      have hmin : s ⟨0, by omega⟩ ≤ s (σ⁻¹ ⟨0, by omega⟩) :=
        hs_mono (Fin.zero_le (σ⁻¹ ⟨0, by omega⟩))
      have hright : s (σ⁻¹ ⟨0, by omega⟩) = 0 := by
        change α (σ (σ.symm ⟨0, by omega⟩)) = 0
        rw [Equiv.apply_symm_apply, hα_0]
      linarith
    exact le_antisymm hle0 h0le
  have ha_end : a (2 * n) = 2 * Real.pi := by
    dsimp [a]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl (2 * n))
  have ha_mono : Monotone a := by
    intro i j hij
    by_cases hi : i < 2 * n <;> by_cases hj : j < 2 * n
    · rw [ha_lt i hi, ha_lt j hj]
      exact hs_mono (Fin.mk_le_mk.mpr hij)
    · rw [ha_lt i hi]
      have ha_ge : a j = 2 * Real.pi := by
        dsimp [a]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hj
      rw [ha_ge]
      exact (hα_bounds (σ ⟨i, hi⟩)).2.le
    · omega
    · have ha_i : a i = 2 * Real.pi := by
        dsimp [a]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hi
      have ha_j : a j = 2 * Real.pi := by
        dsimp [a]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hj
      rw [ha_i, ha_j]
  have hm₀_ex : ∃ m₀ : ℕ, m₀ < 2 * n ∧ a m₀ = Real.pi := by
    let r := σ⁻¹ ⟨n, by omega⟩
    refine ⟨r.val, r.isLt, ?_⟩
    rw [ha_lt r.val r.isLt]
    have hsub : (⟨r.val, r.isLt⟩ : Fin (2 * n)) = r := Fin.eta r r.isLt
    change α (σ ⟨r.val, r.isLt⟩) = Real.pi
    rw [hsub]
    change α (σ (σ.symm ⟨n, by omega⟩)) = Real.pi
    rw [Equiv.apply_symm_apply, hα_n]
  obtain ⟨m₀, hm₀_lt, hm₀_eq⟩ := hm₀_ex
  have ha_gap_le : ∀ j : ℕ, j < 2 * n → a (j + 1) - a j ≤ Real.pi := fun j hj ↦ by
    rcases le_or_gt (j + 1) m₀ with hjm | hmj
    · have h1 : 0 ≤ a j := ha0 ▸ ha_mono (Nat.zero_le j)
      have h2 : a (j + 1) ≤ Real.pi := hm₀_eq ▸ ha_mono hjm
      linarith
    · have h1 : Real.pi ≤ a j := hm₀_eq ▸ ha_mono (by omega)
      have h2 : a (j + 1) ≤ 2 * Real.pi := ha_end ▸ ha_mono (by omega)
      linarith
  have hpiece : ∀ j : ℕ, j < 2 * n →
      ∫ t in a j..a (j + 1), ∑ k : Fin n, |⟪poly.edgeVec k, u t⟫| ≤
        4 * D * Real.sin ((a (j + 1) - a j) / 2) := fun j hj ↦ by
    have hle_j : a j ≤ a (j + 1) := ha_mono (Nat.le_succ j)
    rcases eq_or_lt_of_le hle_j with heq | hlt
    · rw [heq, intervalIntegral.integral_same, sub_self, zero_div, Real.sin_zero, mul_zero]
    · have h0_le : 0 ≤ a j := ha0 ▸ ha_mono (Nat.zero_le j)
      have h1_le : a (j + 1) ≤ 2 * Real.pi := ha_end ▸ ha_mono (by omega)
      have hno_root : ∀ k : Fin n, ∀ t ∈ Ioo (a j) (a (j + 1)),
          ⟪poly.edgeVec k, u t⟫ ≠ 0 := fun k t ht hzero ↦ by
        have hk_ne : poly.edgeVec k ≠ 0 := by
          rw [Polygon.edgeVec_def, vsub_ne_zero]
          exact (hconv.hasNondegenerateEdges k).symm
        have ht0 : 0 ≤ t := h0_le.trans ht.1.le
        have ht2 : t < 2 * Real.pi := ht.2.trans_le h1_le
        have hroot := eq_halfAngleRoot_or_add_pi b hk_ne ht0 ht2 hzero
        have hex_m : ∃ m : Fin (2 * n), α m = t := by
          rcases hroot with rfl | rfl
          · refine ⟨⟨k.val, by omega⟩, ?_⟩
            rw [hα_lt ⟨k.val, by omega⟩ k.isLt]
          · refine ⟨⟨n + k.val, by omega⟩, ?_⟩
            rw [hα_ge ⟨n + k.val, by omega⟩ (by simp)]
            have hk_eq : (⟨(⟨n + k.val, by omega⟩ : Fin (2 * n)).val - n, by omega⟩ : Fin n) =
                k := Fin.ext (Nat.add_sub_cancel_left n k.val)
            rw [hk_eq]
        obtain ⟨m, hm⟩ := hex_m
        let r : ℕ := (σ⁻¹ m).val
        have hr_lt : r < 2 * n := (σ⁻¹ m).isLt
        have har : a r = t := by
          rw [ha_lt r hr_lt]
          have hr_eta : (⟨r, hr_lt⟩ : Fin (2 * n)) = σ⁻¹ m := Fin.eta (σ⁻¹ m) hr_lt
          change α (σ ⟨r, hr_lt⟩) = t
          rw [hr_eta]
          change α (σ (σ.symm m)) = t
          rw [Equiv.apply_symm_apply, hm]
        rcases le_or_gt r j with hrj | hrj
        · have : a r ≤ a j := ha_mono hrj
          linarith [ht.1]
        · have : a (j + 1) ≤ a r := ha_mono hrj
          linarith [ht.2]
      let E_bad : Finset (Fin n × Fin n) :=
        Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)
      have hbad_fin : (⋃ p ∈ E_bad, {t ∈ Ioo (a j) (a (j + 1)) |
          ⟪poly p.1 -ᵥ poly p.2, u t⟫ = 0}).Finite := by
        refine Set.Finite.biUnion (Finset.finite_toSet E_bad) fun p hp ↦ ?_
        have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
        have hdiff_ne : poly p.1 -ᵥ poly p.2 ≠ 0 := vsub_ne_zero.mpr (hinj.ne hpne)
        let r1 := halfAngleRoot b (poly p.1 -ᵥ poly p.2)
        refine Set.Finite.subset (Set.Finite.insert r1 (Set.finite_singleton (r1 + Real.pi)))
          fun t ⟨ht, hz⟩ ↦ ?_
        have ht0 : 0 ≤ t := h0_le.trans ht.1.le
        have ht2 : t < 2 * Real.pi := ht.2.trans_le h1_le
        exact eq_halfAngleRoot_or_add_pi b hdiff_ne ht0 ht2 hz
      have hI_inf : (Ioo (a j) (a (j + 1))).Infinite := Set.Ioo_infinite hlt
      have hgood : (Ioo (a j) (a (j + 1)) \
          ⋃ p ∈ E_bad, {t ∈ Ioo (a j) (a (j + 1)) |
            ⟪poly p.1 -ᵥ poly p.2, u t⟫ = 0}).Nonempty :=
        (hI_inf.sdiff hbad_fin).nonempty
      obtain ⟨t₀, ht₀_mem, ht₀_not⟩ := hgood
      have ht₀_sep : ∀ p q : Fin n, p ≠ q → ⟪poly p -ᵥ poly q, u t₀⟫ ≠ 0 := by
        intro p q hpq hz
        apply ht₀_not
        refine mem_iUnion₂.mpr ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩,
          ht₀_mem, hz⟩
      obtain ⟨pa, pb, S, hS_mem, hS_sum⟩ := sum_upward_edgeVec_eq_vsub hconv harea (u t₀) ht₀_sep
      have hsign_same : ∀ k : Fin n, ∀ t ∈ Ioo (a j) (a (j + 1)),
          (0 < ⟪poly.edgeVec k, u t⟫ ↔ 0 < ⟪poly.edgeVec k, u t₀⟫) := by
        intro k t ht
        have hcont : Continuous (fun s : ℝ ↦ ⟪poly.edgeVec k, u s⟫) :=
          continuous_const.inner
            ((Real.continuous_cos.smul continuous_const).add
              (Real.continuous_sin.smul continuous_const))
        have hne_t := hno_root k t ht
        have hne_t₀ := hno_root k t₀ ht₀_mem
        constructor <;> intro hpos
        · by_contra hle
          have hlt0 : ⟪poly.edgeVec k, u t₀⟫ < 0 := lt_of_le_of_ne (not_lt.mp hle) hne_t₀
          rcases le_total t t₀ with htt₀ | ht₀t
          · have hmem0 : (0 : ℝ) ∈ Icc ⟪poly.edgeVec k, u t₀⟫ ⟪poly.edgeVec k, u t⟫ :=
              ⟨hlt0.le, hpos.le⟩
            obtain ⟨c, hc_mem, hc0⟩ :=
              intermediate_value_Icc' htt₀ hcont.continuousOn hmem0
            exact hno_root k c ⟨ht.1.trans_le hc_mem.1, hc_mem.2.trans_lt ht₀_mem.2⟩ hc0
          · have hmem0 : (0 : ℝ) ∈ Icc ⟪poly.edgeVec k, u t₀⟫ ⟪poly.edgeVec k, u t⟫ :=
              ⟨hlt0.le, hpos.le⟩
            obtain ⟨c, hc_mem, hc0⟩ :=
              intermediate_value_Icc ht₀t hcont.continuousOn hmem0
            exact hno_root k c ⟨ht₀_mem.1.trans_le hc_mem.1, hc_mem.2.trans_lt ht.2⟩ hc0
        · by_contra hle
          have hlt0 : ⟪poly.edgeVec k, u t⟫ < 0 := lt_of_le_of_ne (not_lt.mp hle) hne_t
          rcases le_total t t₀ with htt₀ | ht₀t
          · have hmem0 : (0 : ℝ) ∈ Icc ⟪poly.edgeVec k, u t⟫ ⟪poly.edgeVec k, u t₀⟫ :=
              ⟨hlt0.le, hpos.le⟩
            obtain ⟨c, hc_mem, hc0⟩ :=
              intermediate_value_Icc htt₀ hcont.continuousOn hmem0
            exact hno_root k c ⟨ht.1.trans_le hc_mem.1, hc_mem.2.trans_lt ht₀_mem.2⟩ hc0
          · have hmem0 : (0 : ℝ) ∈ Icc ⟪poly.edgeVec k, u t⟫ ⟪poly.edgeVec k, u t₀⟫ :=
              ⟨hlt0.le, hpos.le⟩
            obtain ⟨c, hc_mem, hc0⟩ :=
              intermediate_value_Icc' ht₀t hcont.continuousOn hmem0
            exact hno_root k c ⟨ht₀_mem.1.trans_le hc_mem.1, hc_mem.2.trans_lt ht.2⟩ hc0
      have hS_compl : ∑ k ∈ Sᶜ, poly.edgeVec k = -(poly pb -ᵥ poly pa) := by
        have htot := Finset.sum_add_sum_compl S poly.edgeVec
        rw [hS_sum, poly.sum_edgeVec] at htot
        exact eq_neg_of_add_eq_zero_right htot
      have hconst_sum : ∀ t ∈ Ioo (a j) (a (j + 1)),
          ∑ k : Fin n, |⟪poly.edgeVec k, u t⟫| = 2 * ⟪poly pb -ᵥ poly pa, u t⟫ := by
        intro t ht
        rw [← Finset.sum_add_sum_compl S (fun k ↦ |⟪poly.edgeVec k, u t⟫|)]
        have h1 : ∑ k ∈ S, |⟪poly.edgeVec k, u t⟫| = ∑ k ∈ S, ⟪poly.edgeVec k, u t⟫ := by
          refine Finset.sum_congr rfl fun k hk ↦ abs_of_pos ?_
          exact (hsign_same k t ht).mpr ((hS_mem k).mp hk)
        have h2 : ∑ k ∈ Sᶜ, |⟪poly.edgeVec k, u t⟫| = -(∑ k ∈ Sᶜ, ⟪poly.edgeVec k, u t⟫) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k hk ↦ abs_of_neg ?_
          have hnot_pos : ¬ 0 < ⟪poly.edgeVec k, u t⟫ :=
            mt (hsign_same k t ht).mp (mt (hS_mem k).mpr (Finset.mem_compl.mp hk))
          exact lt_of_le_of_ne (not_lt.mp hnot_pos) (hno_root k t ht)
        rw [h1, h2, ← sum_inner, ← sum_inner, hS_sum, hS_compl, inner_neg_left, neg_neg]
        ring
      have hcongr : ∫ t in a j..a (j + 1), ∑ k : Fin n, |⟪poly.edgeVec k, u t⟫| =
          ∫ t in a j..a (j + 1), 2 * ⟪poly pb -ᵥ poly pa, u t⟫ := by
        refine intervalIntegral.integral_congr_ae ?_
        have hne_end : ∀ᵐ t ∂volume, t ≠ a (j + 1) :=
          ae_iff.mpr (by simp [measure_singleton])
        filter_upwards [hne_end] with t ht_ne ht_mem
        rw [uIoc_of_le hlt.le] at ht_mem
        exact hconst_sum t ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 ht_ne⟩
      rw [hcongr, intervalIntegral.integral_const_mul]
      have hnorm_le : ‖poly pb -ᵥ poly pa‖ ≤ D := by
        rw [← dist_eq_norm_vsub E]
        exact hdiam pb pa
      have hint_bound := intervalIntegral_inner_circle_le b (poly pb -ᵥ poly pa) hD_nonneg
        hnorm_le hlt.le (ha_gap_le j hj)
      linarith
  have hint_total : ∀ j < 2 * n, IntervalIntegrable
      (fun t : ℝ ↦ ∑ k : Fin n, |⟪poly.edgeVec k, u t⟫|) volume (a j) (a (j + 1)) :=
    fun j _ ↦ by
      have hk_int : ∀ k ∈ (Finset.univ : Finset (Fin n)), IntervalIntegrable
          (fun t : ℝ ↦ |⟪poly.edgeVec k, u t⟫|) volume (a j) (a (j + 1)) := fun k _ ↦
        (Continuous.abs (continuous_const.inner
          ((Real.continuous_cos.smul continuous_const).add
            (Real.continuous_sin.smul continuous_const)))).intervalIntegrable
          (a j) (a (j + 1))
      have hsum_int := IntervalIntegrable.sum Finset.univ hk_int
      rw [show (∑ k : Fin n, fun t : ℝ ↦ |⟪poly.edgeVec k, u t⟫|) =
          fun t : ℝ ↦ ∑ k : Fin n, |⟪poly.edgeVec k, u t⟫| from
        funext fun t ↦ Finset.sum_apply t Finset.univ _] at hsum_int
      exact hsum_int
  have hper_int := poly.four_mul_perimeter_eq_integral_abs_inner b
  change 4 * poly.perimeter =
    ∫ t in (0 : ℝ)..(2 * Real.pi), ∑ k : Fin n, |⟪poly.edgeVec k, u t⟫| at hper_int
  have hsum_int : 4 * poly.perimeter =
      ∑ j ∈ Finset.range (2 * n),
        ∫ t in a j..a (j + 1), ∑ k : Fin n, |⟪poly.edgeVec k, u t⟫| := by
    rw [hper_int, ← ha0, ← ha_end]
    exact (intervalIntegral.sum_integral_adjacent_intervals hint_total).symm
  have hbound_sum : 4 * poly.perimeter ≤
      ∑ j ∈ Finset.range (2 * n), 4 * D * Real.sin ((a (j + 1) - a j) / 2) := by
    rw [hsum_int]
    exact Finset.sum_le_sum fun j hj ↦ hpiece j (Finset.mem_range.mp hj)
  let N : ℝ := (2 * n : ℕ)
  have hN_cast : N = 2 * (n : ℝ) := by simp [N]
  have hN_pos : 0 < N := by positivity
  have hN_ne : N ≠ 0 := hN_pos.ne'
  have hsum_w : ∑ _j ∈ Finset.range (2 * n), N⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_inv_cancel₀ hN_ne
  have hjensen := strictConcaveOn_sin_Icc.concaveOn.le_map_sum
    (t := Finset.range (2 * n)) (w := fun _ ↦ N⁻¹) (p := fun j ↦ (a (j + 1) - a j) / 2)
    (fun _ _ ↦ inv_nonneg.mpr hN_pos.le) hsum_w
    (fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj
      have h0 : 0 ≤ a (j + 1) - a j := sub_nonneg.mpr (ha_mono (Nat.le_succ j))
      have hπ := ha_gap_le j hj'
      exact ⟨by linarith, by linarith [Real.pi_pos]⟩)
  have hp_sum : ∑ j ∈ Finset.range (2 * n), N⁻¹ • ((a (j + 1) - a j) / 2) =
      Real.pi / (2 * n) := by
    rw [← Finset.smul_sum, smul_eq_mul, ← Finset.sum_div, Finset.sum_range_sub, ha0, ha_end,
      sub_zero, hN_cast]
    field_simp
  rw [hp_sum] at hjensen
  have hsin_sum : ∑ j ∈ Finset.range (2 * n), Real.sin ((a (j + 1) - a j) / 2) ≤
      N * Real.sin (Real.pi / (2 * n)) := by
    have hmul := mul_le_mul_of_nonneg_left hjensen hN_pos.le
    simp only [smul_eq_mul, Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul] at hmul
    exact hmul
  have h4D : 0 ≤ 4 * D := by positivity
  have hfinal : 4 * poly.perimeter ≤ 4 * D * (N * Real.sin (Real.pi / (2 * n))) := by
    calc
      4 * poly.perimeter ≤ ∑ j ∈ Finset.range (2 * n), 4 * D * Real.sin ((a (j + 1) - a j) / 2) :=
        hbound_sum
      _ = 4 * D * ∑ j ∈ Finset.range (2 * n), Real.sin ((a (j + 1) - a j) / 2) := by
          rw [← Finset.mul_sum]
      _ ≤ 4 * D * (N * Real.sin (Real.pi / (2 * n))) := mul_le_mul_of_nonneg_left hsin_sum h4D
  rw [hN_cast] at hfinal
  linarith

omit [Fact (finrank ℝ E = 2)] in
/-- **Reinhardt--Datta perimeter-diameter inequality**: for any strictly positively convex `n`-gon
`poly : Polygon P n` (`hconv : poly.IsStrictlyPosConvex o`) whose vertices have pairwise distance
at most `D`, `poly.perimeter ≤ 2 * (n : ℝ) * D * Real.sin (Real.pi / (2 * n))`. -/
theorem IsStrictlyPosConvex.perimeter_le_two_mul_natCast_mul_diam_mul_sin
    {hdim : Fact (finrank ℝ E = 2)} {o : Orientation ℝ E (Fin 2)} {poly : Polygon P n}
    (hconv : @IsStrictlyPosConvex E P n _ _ hdim _ o poly) {D : ℝ}
    (hdiam : ∀ i j : Fin n, dist (poly i) (poly j) ≤ D) :
    poly.perimeter ≤ 2 * (n : ℝ) * D * Real.sin (Real.pi / (2 * n)) := by
  have : Fact (finrank ℝ E = 2) := hdim
  exact hconv.isWeaklyPosConvex.perimeter_le_two_mul_natCast_mul_diam_mul_sin
    hconv.injective hconv.signedArea_pos hdiam

omit [Fact (finrank ℝ E = 2)] in
/-- **Reinhardt--Datta inequality in terms of `Metric.diam poly.vertexSet`**. -/
theorem IsStrictlyPosConvex.perimeter_le_two_mul_natCast_mul_diam_vertexSet_mul_sin
    {hdim : Fact (finrank ℝ E = 2)} {o : Orientation ℝ E (Fin 2)} {poly : Polygon P n}
    (hconv : @IsStrictlyPosConvex E P n _ _ hdim _ o poly) :
    poly.perimeter ≤ 2 * (n : ℝ) * Metric.diam poly.vertexSet * Real.sin (Real.pi / (2 * n)) := by
  have : Fact (finrank ℝ E = 2) := hdim
  exact hconv.perimeter_le_two_mul_natCast_mul_diam_mul_sin fun i j ↦
    Metric.dist_le_diam_of_mem poly.finite_vertexSet.isBounded
      (poly.apply_mem_vertexSet i) (poly.apply_mem_vertexSet j)

/-- **Reinhardt--Datta perimeter-diameter inequality in `ℂ`**. -/
theorem IsStrictlyPosConvex.perimeter_le_two_mul_natCast_mul_diam_mul_sin_complex
    {poly : Polygon ℂ n}
    (hconv : @IsStrictlyPosConvex ℂ ℂ n _ _ ⟨Complex.finrank_real_complex⟩ _
      Complex.orientation poly)
    {D : ℝ} (hdiam : ∀ i j : Fin n, dist (poly i) (poly j) ≤ D) :
    poly.perimeter ≤ 2 * (n : ℝ) * D * Real.sin (Real.pi / (2 * n)) :=
  hconv.perimeter_le_two_mul_natCast_mul_diam_mul_sin hdiam

end ReinhardtInequality

/-! ### Section 4: Sharpness on Odd Regular Polygons and Concrete Witnesses -/

section Sharpness

variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MetricSpace P] [NormedAddTorsor E P]

private lemma dist_regularOfBasis_eq_abs_sin (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ}
    (c : P) (r θ₀ : ℝ) (i j : Fin n) :
    dist (regularOfBasis b n c r θ₀ i) (regularOfBasis b n c r θ₀ j) =
      2 * |r| * |Real.sin (Real.pi * ((j : ℕ) - (i : ℕ) : ℝ) / n)| := by
  rw [dist_eq_norm_vsub' E, regularOfBasis_apply, regularOfBasis_apply,
    vadd_vsub_vadd_cancel_right]
  set α : ℝ := θ₀ + 2 * Real.pi * (i : ℕ) / n
  set β : ℝ := θ₀ + 2 * Real.pi * (j : ℕ) / n
  set δ : ℝ := β - α
  have hδ : δ / 2 = Real.pi * ((j : ℕ) - (i : ℕ) : ℝ) / n := by
    dsimp [δ, α, β]; ring
  rw [show ((r * Real.cos β) • b 0 + (r * Real.sin β) • b 1) -
      ((r * Real.cos α) • b 0 + (r * Real.sin α) • b 1) =
      (r * (Real.cos β - Real.cos α)) • b 0 + (r * (Real.sin β - Real.sin α)) • b 1 by module]
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_add_sq_real, norm_smul, norm_smul, b.orthonormal.1 0, b.orthonormal.1 1,
    inner_smul_left, inner_smul_right, b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)]
  simp only [Real.norm_eq_abs, mul_one, mul_zero, add_zero, sq_abs]
  have hcd : Real.cos β * Real.cos α + Real.sin β * Real.sin α = Real.cos δ := by
    simpa [δ] using (Real.cos_sub β α).symm
  have hc2 : Real.cos δ = Real.cos (δ / 2) ^ 2 - Real.sin (δ / 2) ^ 2 := by
    simpa [show 2 * (δ / 2) = δ by ring] using Real.cos_two_mul' (δ / 2)
  have hsub_sq : (Real.cos β - Real.cos α) ^ 2 + (Real.sin β - Real.sin α) ^ 2 =
      4 * Real.sin (δ / 2) ^ 2 := by
    nlinarith [hcd, hc2, Real.cos_sq_add_sin_sq β, Real.cos_sq_add_sin_sq α,
      Real.sin_sq_add_cos_sq (δ / 2)]
  rw [← hδ]
  calc
    (r * (Real.cos β - Real.cos α)) ^ 2 + (r * (Real.sin β - Real.sin α)) ^ 2
      = r ^ 2 * ((Real.cos β - Real.cos α) ^ 2 + (Real.sin β - Real.sin α) ^ 2) := by ring
    _ = r ^ 2 * (4 * Real.sin (δ / 2) ^ 2) := by rw [hsub_sq]
    _ = (2 * |r| * |Real.sin (δ / 2)|) ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring

/-- **Diameter of a regular odd `n`-gon over an orthonormal basis**: for odd `n ≥ 3` and `r ≥ 0`,
`Metric.diam (regularOfBasis b n c r θ₀).vertexSet = 2 * r * Real.cos (Real.pi / (2 * n))`. -/
theorem diam_regularOfBasis_of_odd (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ}
    (hn3 : 3 ≤ n) (hodd : Odd n) (c : P) {r : ℝ} (hr : 0 ≤ r) (θ₀ : ℝ) :
    Metric.diam (regularOfBasis b n c r θ₀).vertexSet =
      2 * r * Real.cos (Real.pi / (2 * n)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hdiv_nonneg : 0 ≤ Real.pi / (2 * (n : ℝ)) := by positivity
  have hcos_nonneg : 0 ≤ Real.cos (Real.pi / (2 * n)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],
      div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two
        (by exact_mod_cast (by omega : 2 ≤ 2 * n))⟩
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [dist_regularOfBasis_eq_abs_sin, abs_of_nonneg hr]
    suffices hsin : |Real.sin (Real.pi * ((j : ℕ) - (i : ℕ) : ℝ) / n)| ≤
        Real.cos (Real.pi / (2 * n)) by
      exact mul_le_mul_of_nonneg_left hsin (by positivity)
    wlog hij : i ≤ j generalizing i j
    · rw [show Real.pi * ((j : ℕ) - (i : ℕ) : ℝ) / n =
          -(Real.pi * ((i : ℕ) - (j : ℕ) : ℝ) / n) by ring, Real.sin_neg, abs_neg]
      exact this j i (le_of_not_ge hij)
    set d : ℕ := j.val - i.val
    have hd_lt : d < n := by have := j.isLt; omega
    have hcast : ((j : ℕ) - (i : ℕ) : ℝ) = d := by
      rw [← Nat.cast_sub (Fin.le_iff_val_le_val.mp hij)]
    rw [hcast]
    set k : ℕ := min d (n - d)
    have hk_le : 2 * k ≤ n - 1 := by
      obtain ⟨m, rfl⟩ := hodd
      omega
    have hk_nonneg : 0 ≤ Real.pi * k / n := by positivity
    have hk_upper : Real.pi * k / n ≤ Real.pi / 2 - Real.pi / (2 * n) := by
      have hk_real : (k : ℝ) ≤ ((n : ℝ) - 1) / 2 := by
        have h1 : (2 * k : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hk_le
        rw [Nat.cast_sub (by omega), Nat.cast_one] at h1
        linarith
      calc
        Real.pi * k / n ≤ Real.pi * (((n : ℝ) - 1) / 2) / n := by
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hk_real Real.pi_pos.le) hn_pos.le
        _ = Real.pi / 2 - Real.pi / (2 * n) := by field_simp [hn_pos.ne']
    have hpi2 : Real.pi / 2 - Real.pi / (2 * n) ≤ Real.pi / 2 := by
      linarith [div_pos Real.pi_pos (by linarith : 0 < 2 * (n : ℝ))]
    have habs_sin : |Real.sin (Real.pi * d / n)| = Real.sin (Real.pi * k / n) := by
      by_cases hdn : d ≤ n - d
      · have hkd : k = d := min_eq_left hdn
        rw [hkd]
        exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
          ((div_le_iff₀ hn_pos).mpr (by
            have hd_real : (d : ℝ) ≤ n := by exact_mod_cast hd_lt.le
            nlinarith [Real.pi_pos])))
      · have hkn : k = n - d := min_eq_right (le_of_not_ge hdn)
        have hsub_cast : ((n - d : ℕ) : ℝ) = (n : ℝ) - d := by
          exact_mod_cast Nat.cast_sub hd_lt.le
        have hd_real : Real.pi * d / n = Real.pi - Real.pi * ((n : ℝ) - d) / n := by
          field_simp [hn_pos.ne']; ring
        rw [hkn, hd_real, Real.sin_pi_sub, ← hsub_cast]
        exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
          ((div_le_iff₀ hn_pos).mpr (by
            have hnd : ((n - d : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n d
            nlinarith [Real.pi_pos])))
    rw [habs_sin, ← Real.sin_pi_div_two_sub]
    refine Real.strictMonoOn_sin.monotoneOn ?_ ?_ hk_upper
    · exact ⟨by linarith [Real.pi_pos, hk_nonneg], hk_upper.trans hpi2⟩
    · exact ⟨by linarith [Real.pi_pos, hk_nonneg, hk_upper], hpi2⟩
  · obtain ⟨m, hm⟩ := hodd
    have hm_pos : 1 ≤ m := by omega
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨m, by omega⟩
    have hdist : dist (regularOfBasis b n c r θ₀ i) (regularOfBasis b n c r θ₀ j) =
        2 * r * Real.cos (Real.pi / (2 * n)) := by
      rw [dist_regularOfBasis_eq_abs_sin, abs_of_nonneg hr]
      have hsub : ((j : ℕ) - (i : ℕ) : ℝ) = m := by simp [i, j]
      have hm_eq : (m : ℝ) = ((n : ℝ) - 1) / 2 := by
        have hm' : (n : ℝ) = 2 * m + 1 := by exact_mod_cast hm
        linarith
      have harg : Real.pi * m / n = Real.pi / 2 - Real.pi / (2 * n) := by
        rw [hm_eq]; field_simp [hn_pos.ne']
      rw [hsub, harg, Real.sin_pi_div_two_sub, abs_of_nonneg hcos_nonneg]
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem (regularOfBasis b n c r θ₀).finite_vertexSet.isBounded
      ((regularOfBasis b n c r θ₀).apply_mem_vertexSet i)
      ((regularOfBasis b n c r θ₀).apply_mem_vertexSet j)

/-- **Sharpness of the Reinhardt--Datta inequality on odd regular polygons over an orthonormal
basis**: for every odd `n ≥ 3` and `r ≥ 0`, `(regularOfBasis b n c r θ₀).perimeter` equals
`2 * n * Metric.diam (regularOfBasis b n c r θ₀).vertexSet * sin (π / 2n)`. -/
theorem perimeter_regularOfBasis_eq_of_odd (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ}
    (hn3 : 3 ≤ n) (hodd : Odd n) (c : P) {r : ℝ} (hr : 0 ≤ r) (θ₀ : ℝ) :
    (regularOfBasis b n c r θ₀).perimeter =
      2 * (n : ℝ) * Metric.diam (regularOfBasis b n c r θ₀).vertexSet *
        Real.sin (Real.pi / (2 * n)) := by
  rw [perimeter_regularOfBasis b (by omega) c hr θ₀,
    diam_regularOfBasis_of_odd b hn3 hodd c hr θ₀,
    show Real.pi / (n : ℝ) = 2 * (Real.pi / (2 * n)) by ring, Real.sin_two_mul]
  ring

/-- **Diameter of canonical odd regular `n`-gon `Polygon.regular n c r θ₀`**. -/
theorem diam_regular_of_odd {n : ℕ} (hn3 : 3 ≤ n) (hodd : Odd n)
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) (θ₀ : ℝ) :
    Metric.diam (regular n c r θ₀).vertexSet = 2 * r * Real.cos (Real.pi / (2 * n)) := by
  rw [regular_def]
  exact diam_regularOfBasis_of_odd _ hn3 hodd c hr θ₀

/-- **Sharpness of the Reinhardt--Datta bound on `Polygon.regular n c r θ₀`** for odd `n ≥ 3`. -/
theorem perimeter_regular_eq_of_odd {n : ℕ} (hn3 : 3 ≤ n) (hodd : Odd n)
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) (θ₀ : ℝ) :
    (regular n c r θ₀).perimeter =
      2 * (n : ℝ) * Metric.diam (regular n c r θ₀).vertexSet * Real.sin (Real.pi / (2 * n)) := by
  rw [regular_def]
  exact perimeter_regularOfBasis_eq_of_odd _ hn3 hodd c hr θ₀

/-- **Regular equilateral triangle sharpness witness (`n = 3`)**: the unit-radius regular triangle
is strictly positively convex with diameter `√3` and achieves exact equality in the
Reinhardt--Datta perimeter-diameter bound. -/
theorem reinhardt_sharpness_regular_three :
    (regular 3 0 1 0).IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation ∧
      Metric.diam (regular 3 0 1 0).vertexSet = Real.sqrt 3 ∧
      (regular 3 0 1 0).perimeter =
        2 * (3 : ℝ) * Metric.diam (regular 3 0 1 0).vertexSet *
          Real.sin (Real.pi / (2 * 3)) := by
  refine ⟨isStrictlyPosConvex_regular (by omega) 0 zero_lt_one 0, ?_, ?_⟩
  · rw [diam_regular_of_odd (by omega) ⟨1, by norm_num⟩ 0 zero_le_one 0]
    norm_num [show Real.pi / (2 * (3 : ℝ)) = Real.pi / 6 by ring, Real.cos_pi_div_six]
    ring
  · have h := perimeter_regular_eq_of_odd (n := 3) (by omega) ⟨1, by norm_num⟩ 0 zero_le_one 0
    rw [Nat.cast_ofNat] at h
    exact h

/-- **Regular pentagon sharpness witness (`n = 5`)**: the unit-radius regular pentagon is strictly
positively convex and achieves exact equality in the Reinhardt--Datta perimeter-diameter bound. -/
theorem reinhardt_sharpness_regular_five :
    (regular 5 0 1 0).IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation ∧
      (regular 5 0 1 0).perimeter =
        2 * (5 : ℝ) * Metric.diam (regular 5 0 1 0).vertexSet *
          Real.sin (Real.pi / (2 * 5)) := by
  refine ⟨isStrictlyPosConvex_regular (by omega) 0 zero_lt_one 0, ?_⟩
  have h := perimeter_regular_eq_of_odd (n := 5) (by omega) ⟨2, by norm_num⟩ 0 zero_le_one 0
  rw [Nat.cast_ofNat] at h
  exact h

/-- **Regular square strict-inequality witness (`n = 4`)**: the unit-radius regular square is
strictly positively convex, yet its perimeter is strictly smaller than the Reinhardt--Datta upper
bound. -/
theorem reinhardt_strict_lt_regular_four :
    (regular 4 0 1 0).IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation ∧
      (regular 4 0 1 0).perimeter <
        2 * (4 : ℝ) * Metric.diam (regular 4 0 1 0).vertexSet *
          Real.sin (Real.pi / (2 * 4)) := by
  refine ⟨isStrictlyPosConvex_regular (by omega) 0 zero_lt_one 0, ?_⟩
  have hper : (regular 4 0 1 0).perimeter =
      16 * Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) := by
    rw [perimeter_regular (by omega) 0 zero_le_one 0, Nat.cast_ofNat,
      show Real.pi / (4 : ℝ) = 2 * (Real.pi / 8) by ring, Real.sin_two_mul]
    ring
  have hdiam_ge : (2 : ℝ) ≤ Metric.diam (regular 4 0 1 0).vertexSet := by
    have hdist : dist (regular 4 0 1 0 0) (regular 4 0 1 0 2) = 2 := by
      rw [regular_def, dist_regularOfBasis_eq_abs_sin]
      have harg : Real.pi * (((2 : Fin 4) : ℕ) - ((0 : Fin 4) : ℕ) : ℝ) / (4 : ℕ) =
          Real.pi / 2 := by simp; ring
      rw [harg, Real.sin_pi_div_two]
      norm_num
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem (regular 4 0 1 0).finite_vertexSet.isBounded
      ((regular 4 0 1 0).apply_mem_vertexSet 0) ((regular 4 0 1 0).apply_mem_vertexSet 2)
  have hsin_pos : 0 < Real.sin (Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hcos_lt : Real.cos (Real.pi / 8) < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) fun h1 ↦ ?_
    have hsin0 : Real.sin (Real.pi / 8) = 0 := by
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi / 8)]
    linarith
  have hstep1 : 16 * Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) <
      16 * Real.sin (Real.pi / 8) := by nlinarith
  have hstep2 : 16 * Real.sin (Real.pi / 8) ≤
      2 * (4 : ℝ) * Metric.diam (regular 4 0 1 0).vertexSet * Real.sin (Real.pi / (2 * 4)) := by
    have heq : (16 : ℝ) * Real.sin (Real.pi / 8) =
        2 * (4 : ℝ) * 2 * Real.sin (Real.pi / (2 * 4)) := by norm_num
    rw [heq]
    nlinarith
  linarith

end Sharpness

end Polygon
