module

public import PaperLib.Geometry.Metric.Hadamard

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Circumcenters, Contact Optimality, and Jung's Theorem

This module develops the Euclidean convex-geometric theory of circumradii and circumcenters on top
of the Hadamard-space foundations in `PaperLib.Geometry.Metric.Hadamard`:

- Invariance of the circumradius `Metric.circumradius` and circumcenter predicate
  `Metric.IsCircumcenter` under topological closure and real convex hulls
  (`Metric.circumradius_closure`, `Metric.circumradius_convexHull`,
  `Metric.isCircumcenter_closure_iff`, `Metric.isCircumcenter_convexHull_iff`).
- Containment of the unique Bruhat–Tits circumcenter `Metric.circumcenter` of any nonempty bounded
  subset of a complete real inner product space in its closed convex hull
  (`Metric.circumcenter_mem_closure_convexHull`).
- The farthest-point contact set `Metric.circumcenterContactSet` and the finite-dimensional
  convex-hull optimality criterion characterizing circumcenters of nonempty compact sets
  (`Metric.isCircumcenter_iff_mem_convexHull_circumcenterContactSet`,
  `Metric.eq_circumcenter_iff_mem_convexHull_circumcenterContactSet`).
- Jung's circumradius–diameter inequality (`Metric.jung_sq_le`, `Metric.jung_circumradius_le`,
  `Metric.subset_closedBall_circumcenter_jung`), its regular-simplex equality rigidity theorem
  (`Metric.jung_sq_eq_iff_exists_regular_simplex`,
  `Metric.jung_sq_eq_iff_exists_regular_simplex_lt`), and explicit sharpness and strictness
  witnesses in `EuclideanSpace ℝ (Fin d)` (`Metric.exists_jung_equality`,
  `Metric.exists_jung_strict_lt`).

## Main declarations

- `Metric.circumradius_closure`, `Metric.circumradius_convexHull`,
  `Metric.isCircumcenter_closure_iff`, `Metric.isCircumcenter_convexHull_iff`: closure and
  convex-hull invariance of circumradii and circumcenters.
- `Metric.circumcenter_mem_closure_convexHull`: containment of the circumcenter in the closed
  convex hull in complete real inner product spaces.
- `Metric.circumcenterContactSet`,
  `Metric.isCircumcenter_iff_mem_convexHull_circumcenterContactSet`,
  `Metric.eq_circumcenter_iff_mem_convexHull_circumcenterContactSet`: farthest-point contact set
  and convex-hull characterization of circumcenters in finite dimensions.
- `Metric.jung_sq_le`, `Metric.jung_circumradius_le`,
  `Metric.subset_closedBall_circumcenter_jung`: Jung's circumradius–diameter inequality and
  enclosing-ball theorem.
- `Metric.jung_sq_eq_iff_exists_regular_simplex`,
  `Metric.jung_sq_eq_iff_exists_regular_simplex_lt`: regular-simplex rigidity for equality in
  Jung's theorem.
- `Metric.exists_jung_equality`, `Metric.exists_jung_strict_lt`: sharpness (`d ≥ 1`) and strict
  inequality (`d ≥ 2`) witnesses in `EuclideanSpace ℝ (Fin d)`.

## References

* Yulia Kempner, Vadim E. Levit, *Cospanning characterizations of violator and co-violator
  spaces*, arXiv:2105.05074 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped RealInnerProductSpace Topology EuclideanSpace

namespace Metric

/-! ### Closure and Convex-Hull Invariance of Circumradii and Circumcenters -/

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X]

/-- For every bounded subset `A` of a pseudometric space `X` and `x : X`, the circumradius of
`closure A` about `x` equals the circumradius of `A` about `x`. -/
theorem circumradius_closure {A : Set X} (hbdd : Bornology.IsBounded A) (x : X) :
    circumradius (closure A) x = circumradius A x := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · refine le_antisymm ?_ ?_
    · refine circumradius_le hA.closure fun y hy ↦ ?_
      have hsub : closure A ⊆ closedBall x (circumradius A x) :=
        closure_minimal (fun a ha ↦ mem_closedBall'.2 (dist_le_circumradius hbdd ha x))
          isClosed_closedBall
      exact mem_closedBall'.1 (hsub hy)
    · exact circumradius_le hA fun a ha ↦
        dist_le_circumradius hbdd.closure (subset_closure ha) x

/-- A point `c` is a circumcenter of `closure A` if and only if it is a circumcenter of `A`,
whenever `A` is bounded. -/
theorem isCircumcenter_closure_iff {A : Set X} (hbdd : Bornology.IsBounded A) {c : X} :
    IsCircumcenter (closure A) c ↔ IsCircumcenter A c := by
  simp_rw [isCircumcenter_iff, circumradius_closure hbdd]

/-- The farthest-point contact set `{a ∈ A | dist c a = circumradius A c}` of `A` with respect to a
candidate center `c`. -/
def circumcenterContactSet (A : Set X) (c : X) : Set X :=
  {a ∈ A | dist c a = circumradius A c}

/-- Definitional unfolding of `Metric.circumcenterContactSet`. -/
theorem circumcenterContactSet_def (A : Set X) (c : X) :
    circumcenterContactSet A c = {a ∈ A | dist c a = circumradius A c} :=
  rfl

/-- Membership criterion for `Metric.circumcenterContactSet`: `a` belongs to the contact set of `A`
about `c` if and only if `a ∈ A` and `dist c a = circumradius A c`. -/
@[simp, grind =]
theorem mem_circumcenterContactSet {A : Set X} {c a : X} :
    a ∈ circumcenterContactSet A c ↔ a ∈ A ∧ dist c a = circumradius A c :=
  Iff.rfl

end PseudoMetricSpace

section SeminormedSpace

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- For every bounded subset `A` of a real seminormed space `E` and `x : E`, the circumradius of
`convexHull ℝ A` about `x` equals the circumradius of `A` about `x`. -/
theorem circumradius_convexHull {A : Set E} (hbdd : Bornology.IsBounded A) (x : E) :
    circumradius (convexHull ℝ A) x = circumradius A x := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · refine le_antisymm ?_ ?_
    · refine circumradius_le hA.convexHull fun y hy ↦ ?_
      have hsub : convexHull ℝ A ⊆ closedBall x (circumradius A x) :=
        convexHull_min (fun a ha ↦ mem_closedBall'.2 (dist_le_circumradius hbdd ha x))
          (convex_closedBall x _)
      exact mem_closedBall'.1 (hsub hy)
    · have hbdd_conv : Bornology.IsBounded (convexHull ℝ A) := by
        obtain ⟨r, hr⟩ := hbdd.subset_closedBall x
        exact isBounded_closedBall.subset (convexHull_min hr (convex_closedBall x r))
      exact circumradius_le hA fun a ha ↦
        dist_le_circumradius hbdd_conv (subset_convexHull ℝ A ha) x

/-- A point `c` is a circumcenter of `convexHull ℝ A` if and only if it is a circumcenter of `A`,
whenever `A` is bounded. -/
theorem isCircumcenter_convexHull_iff {A : Set E} (hbdd : Bornology.IsBounded A) {c : E} :
    IsCircumcenter (convexHull ℝ A) c ↔ IsCircumcenter A c := by
  simp_rw [isCircumcenter_iff, circumradius_convexHull hbdd]

end SeminormedSpace

/-! ### Closed-Convex-Hull Containment and Farthest-Point Contact Criterion -/

section InnerProductSpace

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem isGeodesicallyConvex_of_convex {C : Set E} (hC : Convex ℝ C) :
    IsGeodesicallyConvex C := by
  rw [isGeodesicallyConvex_iff]
  intro γ x y hγ hx hy t ht
  rw [hγ.eq_lineMap ht, AffineMap.lineMap_apply_module]
  exact hC hx hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)

/-- In a complete real inner product space `E`, the unique circumcenter of a nonempty bounded
subset `A ⊆ E` lies in `closure (convexHull ℝ A)`. -/
theorem circumcenter_mem_closure_convexHull [CompleteSpace E] {A : Set E}
    (hA : A.Nonempty) (hbdd : Bornology.IsBounded A) :
    circumcenter hA hbdd ∈ closure (convexHull ℝ A) := by
  have hC_ne : (closure (convexHull ℝ A)).Nonempty := hA.convexHull.closure
  have hC_comp : IsComplete (closure (convexHull ℝ A)) := isClosed_closure.isComplete
  have hC_conv : IsGeodesicallyConvex (closure (convexHull ℝ A)) :=
    isGeodesicallyConvex_of_convex (convex_convexHull ℝ A).closure
  let p := catZeroProj hC_ne hC_comp hC_conv (circumcenter hA hbdd)
  have hp_mem : p ∈ closure (convexHull ℝ A) :=
    catZeroProj_mem hC_ne hC_comp hC_conv (circumcenter hA hbdd)
  have hrad_le : circumradius A p ≤ circumradius A (circumcenter hA hbdd) := by
    refine circumradius_le hA fun a ha ↦ ?_
    have haC : a ∈ closure (convexHull ℝ A) := subset_closure (subset_convexHull ℝ A ha)
    have hproj :=
      dist_catZeroProj_sq_add_dist_sq_le hC_ne hC_comp hC_conv (circumcenter hA hbdd) haC
    have hca : dist (circumcenter hA hbdd) a ^ 2 ≤ circumradius A (circumcenter hA hbdd) ^ 2 := by
      have hle := dist_le_circumradius hbdd ha (circumcenter hA hbdd)
      nlinarith [dist_nonneg (x := circumcenter hA hbdd) (y := a)]
    have hpa : dist p a ^ 2 ≤ circumradius A (circumcenter hA hbdd) ^ 2 := by
      linarith [sq_nonneg (dist (circumcenter hA hbdd) p)]
    nlinarith [dist_nonneg (x := p) (y := a), circumradius_nonneg A (circumcenter hA hbdd)]
  have hquad := circumradius_circumcenter_sq_add_dist_sq_le hA hbdd p
  have hp_ge : circumradius A (circumcenter hA hbdd) ^ 2 ≤ circumradius A p ^ 2 := by
    have hle := (isCircumcenter_iff.1 (isCircumcenter_circumcenter hA hbdd)) p
    nlinarith [circumradius_nonneg A (circumcenter hA hbdd)]
  have hp_le_sq : circumradius A p ^ 2 ≤ circumradius A (circumcenter hA hbdd) ^ 2 := by
    nlinarith [circumradius_nonneg A p]
  have hdist0 : dist p (circumcenter hA hbdd) = 0 := by
    nlinarith [sq_nonneg (dist p (circumcenter hA hbdd)),
      dist_nonneg (x := p) (y := circumcenter hA hbdd)]
  rwa [← dist_eq_zero.1 hdist0]

/-- **Farthest-Point Contact Criterion for Circumcenters**: in a finite-dimensional real inner
product space `E`, for every nonempty compact subset `A ⊆ E`, a point `c : E` is a circumcenter of
`A` if and only if `c` lies in the convex hull of the farthest-point contact set
`Metric.circumcenterContactSet A c`. -/
theorem isCircumcenter_iff_mem_convexHull_circumcenterContactSet [FiniteDimensional ℝ E]
    {A : Set E} (hA : A.Nonempty) (hcomp : IsCompact A) {c : E} :
    IsCircumcenter A c ↔ c ∈ convexHull ℝ (circumcenterContactSet A c) := by
  let S := circumcenterContactSet A c
  let R := circumradius A c
  have hbdd : Bornology.IsBounded A := hcomp.isBounded
  have hS_ne : S.Nonempty := by
    obtain ⟨a₀, ha₀, hmax⟩ :=
      hcomp.exists_isMaxOn hA (continuous_const.dist continuous_id).continuousOn
    refine ⟨a₀, ha₀, le_antisymm (dist_le_circumradius hbdd ha₀ c) ?_⟩
    exact circumradius_le hA fun a ha ↦ hmax ha
  have hS_comp : IsCompact S :=
    hcomp.inter_right (isClosed_eq (continuous_const.dist continuous_id) continuous_const)
  refine ⟨fun hc ↦ ?_, fun hc_mem ↦ ?_⟩
  · by_contra hc_not
    have hR_pos : 0 < R := by
      rcases (circumradius_nonneg A c).eq_or_lt with hR0 | hR_pos
      · obtain ⟨a₀, ha₀, hda₀⟩ := hS_ne
        have ha₀_eq : a₀ = c := (dist_eq_zero.1 (hda₀.trans hR0.symm)).symm
        exact False.elim (hc_not (subset_convexHull ℝ S (ha₀_eq ▸ ⟨ha₀, hda₀⟩)))
      · exact hR_pos
    have hconv_comp : IsCompact (convexHull ℝ S) :=
      hS_comp.convexHull
    obtain ⟨f, u, hfu_c, hfu_S⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ S) hconv_comp.isClosed hc_not
    let v : E := (InnerProductSpace.toDual ℝ E).symm f
    have hf_apply (x : E) : f x = ⟪v, x⟫ := by simp [v]
    have hv_ne : v ≠ 0 := by
      intro hv0
      obtain ⟨s₀, hs₀⟩ := hS_ne
      have hs₀' := hfu_S s₀ (subset_convexHull ℝ S hs₀)
      simp [hf_apply, hv0] at hfu_c hs₀'
      linarith
    let u_vec : E := ‖v‖⁻¹ • v
    let δ : ℝ := (u - f c) / (2 * ‖v‖)
    have hδ_pos : 0 < δ := div_pos (sub_pos.2 hfu_c) (by positivity)
    have hS_sep : ∀ a ∈ S, 2 * δ ≤ ⟪a - c, u_vec⟫ := by
      intro a ha
      have ha' : u < f a := hfu_S a (subset_convexHull ℝ S ha)
      have h1 : u - f c ≤ ⟪v, a - c⟫ := by
        rw [inner_sub_right, ← hf_apply, ← hf_apply]
        linarith
      have h2 : ⟪a - c, u_vec⟫ = ‖v‖⁻¹ * ⟪v, a - c⟫ := by
        rw [real_inner_comm, inner_smul_left, RCLike.conj_to_real]
      rw [h2]
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv_ne
      calc
        2 * δ = ‖v‖⁻¹ * (u - f c) := by simp [δ]; ring
        _ ≤ ‖v‖⁻¹ * ⟪v, a - c⟫ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hv_pos.le)
    have hu_norm : ‖u_vec‖ = 1 := norm_smul_inv_norm hv_ne
    let K₁ : Set E := A ∩ {a : E | ⟪a - c, u_vec⟫ ≤ δ}
    have hcont_inner : Continuous (fun a : E ↦ ⟪a - c, u_vec⟫) :=
      (continuous_id.sub continuous_const).inner continuous_const
    have hK₁_comp : IsCompact K₁ :=
      hcomp.inter_right (isClosed_le hcont_inner continuous_const)
    have hK₁_lt : ∀ a ∈ K₁, dist c a < R := by
      intro a ⟨haA, ha_le⟩
      have ha_le' : ⟪a - c, u_vec⟫ ≤ δ := ha_le
      refine lt_of_le_of_ne (dist_le_circumradius hbdd haA c) fun heq ↦ ?_
      have haS : a ∈ S := ⟨haA, heq⟩
      linarith [hS_sep a haS]
    obtain ⟨η, hη_pos, hη_lt, hK₁_le⟩ :
        ∃ η : ℝ, 0 < η ∧ η < R ∧ ∀ a ∈ K₁, dist c a ≤ R - η := by
      rcases K₁.eq_empty_or_nonempty with hK₁_emp | hK₁_ne
      · refine ⟨R / 2, half_pos hR_pos, half_lt_self hR_pos, ?_⟩
        intro a ha
        rw [hK₁_emp] at ha
        exact ha.elim
      · obtain ⟨a₁, ha₁, hmax₁⟩ :=
          hK₁_comp.exists_isMaxOn hK₁_ne (f := fun b ↦ dist c b)
            (continuous_const.dist continuous_id).continuousOn
        let r₁ := dist c a₁
        have hr₁_lt : r₁ < R := hK₁_lt a₁ ha₁
        have hr₁_nonneg : 0 ≤ r₁ := dist_nonneg
        refine ⟨(R - r₁) / 2, by linarith, by linarith, fun a ha ↦ ?_⟩
        have ha_le : dist c a ≤ r₁ := hmax₁ ha
        linarith
    let t := min δ (η / 2)
    have ht_pos : 0 < t := lt_min hδ_pos (half_pos hη_pos)
    have ht_le_δ : t ≤ δ := min_le_left _ _
    have ht_le_η : t ≤ η / 2 := min_le_right _ _
    let y := c + t • u_vec
    have hy_strict : ∀ a ∈ A, dist y a < R := by
      intro a ha
      by_cases ha_le : ⟪a - c, u_vec⟫ ≤ δ
      · have hd1 : dist c a ≤ R - η := hK₁_le a ⟨ha, ha_le⟩
        have hd2 : dist y c = t := by
          simp [y, dist_eq_norm, norm_smul, abs_of_pos ht_pos, hu_norm]
        calc
          dist y a ≤ dist y c + dist c a := dist_triangle y c a
          _ ≤ t + (R - η) := add_le_add hd2.le hd1
          _ ≤ η / 2 + (R - η) := by linarith
          _ = R - η / 2 := by ring
          _ < R := by linarith
      · push Not at ha_le
        have hca_le : ‖c - a‖ ^ 2 ≤ R ^ 2 := by
          rw [← dist_eq_norm]
          have hle := dist_le_circumradius hbdd ha c
          nlinarith [dist_nonneg (x := c) (y := a)]
        have hexp : dist y a ^ 2 = ‖c - a‖ ^ 2 - 2 * t * ⟪a - c, u_vec⟫ + t ^ 2 := by
          have hsub_eq : y - a = (c - a) + t • u_vec := by simp [y]; abel
          rw [dist_eq_norm, hsub_eq, @norm_add_sq_real E, norm_smul, Real.norm_of_nonneg ht_pos.le,
            hu_norm, mul_one, inner_smul_right]
          have hneg : ⟪c - a, u_vec⟫ = -⟪a - c, u_vec⟫ := by
            rw [← neg_sub a c, inner_neg_left]
          rw [hneg]
          ring
        have hsq_lt : dist y a ^ 2 < R ^ 2 := by
          calc
            dist y a ^ 2 = ‖c - a‖ ^ 2 - 2 * t * ⟪a - c, u_vec⟫ + t ^ 2 := hexp
            _ < R ^ 2 - 2 * t * δ + t ^ 2 := by nlinarith
            _ ≤ R ^ 2 - t * δ := by nlinarith
            _ < R ^ 2 := by nlinarith
        nlinarith [dist_nonneg (x := y) (y := a)]
    obtain ⟨a_max, ha_max, hmax_y⟩ :=
      hcomp.exists_isMaxOn hA (f := fun b ↦ dist y b)
        (continuous_const.dist continuous_id).continuousOn
    have hrad_y : circumradius A y ≤ dist y a_max :=
      circumradius_le hA fun a ha ↦ hmax_y ha
    have hlt_rad : circumradius A y < R := hrad_y.trans_lt (hy_strict a_max ha_max)
    exact (not_le_of_gt hlt_rad) (isCircumcenter_iff.1 hc y)
  · rw [isCircumcenter_iff]
    intro y
    obtain ⟨ι, hι, z, w, hzS, _, hw_pos, hw_sum, hc_eq⟩ :=
      eq_pos_convex_span_of_mem_convexHull hc_mem
    have hsum_sub : ∑ i : ι, w i • (c - z i) = 0 := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul, hc_eq,
        sub_self]
    have hsum_sq : ∑ i : ι, w i * dist y (z i) ^ 2 = dist y c ^ 2 + R ^ 2 := by
      have hterm (i : ι) :
          dist y (z i) ^ 2 = dist y c ^ 2 + R ^ 2 + 2 * ⟪y - c, c - z i⟫ := by
        have hzi : z i ∈ S := hzS (mem_range_self i)
        have hdist_zi : ‖c - z i‖ = R := by rw [← dist_eq_norm]; exact hzi.2
        have hsplit : y - z i = (y - c) + (c - z i) := by abel
        rw [dist_eq_norm, dist_eq_norm, hsplit, @norm_add_sq_real E, hdist_zi]
        ring
      simp_rw [hterm, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum, one_mul]
      have hinner_zero : ∑ i : ι, w i * (2 * ⟪y - c, c - z i⟫) = 0 := by
        calc
          ∑ i : ι, w i * (2 * ⟪y - c, c - z i⟫)
            = 2 * ∑ i : ι, ⟪y - c, w i • (c - z i)⟫ := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [inner_smul_right]
                ring
          _ = 2 * ⟪y - c, ∑ i : ι, w i • (c - z i)⟫ := by rw [inner_sum]
          _ = 0 := by rw [hsum_sub, inner_zero_right, mul_zero]
      linarith
    have hle_sum : ∑ i : ι, w i * dist y (z i) ^ 2 ≤ circumradius A y ^ 2 := by
      calc
        ∑ i : ι, w i * dist y (z i) ^ 2
          ≤ ∑ i : ι, w i * circumradius A y ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_pos i).le
              have hziA : z i ∈ A := (hzS (mem_range_self i)).1
              have hle := dist_le_circumradius hbdd hziA y
              nlinarith [dist_nonneg (x := y) (y := z i)]
        _ = circumradius A y ^ 2 := by rw [← Finset.sum_mul, hw_sum, one_mul]
    have hR_le_sq : R ^ 2 ≤ circumradius A y ^ 2 := by
      linarith [sq_nonneg (dist y c)]
    nlinarith [circumradius_nonneg A y, circumradius_nonneg A c]

/-- Equality characterization of the unique circumcenter `Metric.circumcenter` via the
farthest-point contact set for a nonempty compact subset `A` of a finite-dimensional real inner
product space. -/
theorem eq_circumcenter_iff_mem_convexHull_circumcenterContactSet [FiniteDimensional ℝ E]
    {A : Set E} (hA : A.Nonempty) (hcomp : IsCompact A) {c : E} :
    c = circumcenter hA hcomp.isBounded ↔ c ∈ convexHull ℝ (circumcenterContactSet A c) := by
  rw [← isCircumcenter_iff_mem_convexHull_circumcenterContactSet hA hcomp]
  exact ⟨fun h ↦ h ▸ isCircumcenter_circumcenter hA hcomp.isBounded,
    eq_circumcenter_of_isCircumcenter hA hcomp.isBounded⟩

end InnerProductSpace

/-! ### Jung's Circumradius–Diameter Theorem and Regular-Simplex Rigidity -/

section Jung

universe u

private lemma card_mul_sum_sq_ge_one {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ}
    (hw_sum : ∑ i : ι, w i = 1) :
    1 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, w i ^ 2 := by
  let m : ℝ := Fintype.card ι
  have hm_pos : 0 < m := Nat.cast_pos.2 Fintype.card_pos
  have hdiff : ∑ i : ι, (w i - m⁻¹) ^ 2 = (∑ i : ι, w i ^ 2) - m⁻¹ := by
    have h1 : ∀ i : ι, (w i - m⁻¹) ^ 2 = w i ^ 2 - 2 * m⁻¹ * w i + m⁻¹ ^ 2 := fun i ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum,
      mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (∑ i : ι, w i ^ 2) - 2 * m⁻¹ + m * m⁻¹ ^ 2 = (∑ i : ι, w i ^ 2) - m⁻¹
    have : m ≠ 0 := hm_pos.ne'
    field_simp; ring
  have hnonneg : 0 ≤ ∑ i : ι, (w i - m⁻¹) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  calc
    1 = m * m⁻¹ := (mul_inv_cancel₀ hm_pos.ne').symm
    _ ≤ m * ∑ i : ι, w i ^ 2 := mul_le_mul_of_nonneg_left (by linarith) hm_pos.le

private lemma double_sum_dist_sq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] {z : ι → E} {w : ι → ℝ} {c : E}
    {R : ℝ} (hw_sum : ∑ i : ι, w i = 1) (hc_eq : ∑ i : ι, w i • z i = c)
    (hdist : ∀ i : ι, dist c (z i) = R) :
    ∑ i : ι, ∑ j : ι, w i * w j * dist (z i) (z j) ^ 2 = 2 * R ^ 2 := by
  have hsum_sub : ∑ i : ι, w i • (z i - c) = 0 := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul, hc_eq,
      sub_self]
  have hexp (i j : ι) :
      dist (z i) (z j) ^ 2 = R ^ 2 + R ^ 2 - 2 * ⟪z i - c, z j - c⟫ := by
    have hsub : z i - z j = (z i - c) - (z j - c) := by abel
    have hni : ‖z i - c‖ = R := by rw [← dist_eq_norm, dist_comm, hdist i]
    have hnj : ‖z j - c‖ = R := by rw [← dist_eq_norm, dist_comm, hdist j]
    rw [dist_eq_norm, hsub, @norm_sub_sq_real E, hni, hnj]
    ring
  simp_rw [hexp, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hR1 : (∑ i : ι, ∑ j : ι, w i * w j * R ^ 2) = R ^ 2 := by
    calc
      ∑ i : ι, ∑ j : ι, w i * w j * R ^ 2
        = (∑ i : ι, w i * (∑ j : ι, w j)) * R ^ 2 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = R ^ 2 := by rw [hw_sum]; simp_rw [mul_one]; rw [hw_sum, one_mul]
  have hinner0 : (∑ i : ι, ∑ j : ι, w i * w j * (2 * ⟪z i - c, z j - c⟫)) = 0 := by
    calc
      (∑ i : ι, ∑ j : ι, w i * w j * (2 * ⟪z i - c, z j - c⟫))
        = 2 * ∑ i : ι, ∑ j : ι, ⟪w i • (z i - c), w j • (z j - c)⟫ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
            ring
      _ = 2 * ⟪∑ i : ι, w i • (z i - c), ∑ j : ι, w j • (z j - c)⟫ := by
            congr 1
            rw [sum_inner]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [inner_sum]
      _ = 0 := by rw [hsum_sub, inner_zero_left, mul_zero]
  linarith

private lemma sum_offDiag_const {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → ℝ}
    (hw_sum : ∑ i : ι, w i = 1) (C : ℝ) :
    ∑ i : ι, ∑ j : ι, w i * w j * (if i = j then (0 : ℝ) else C) =
      C * (1 - ∑ i : ι, w i ^ 2) := by
  have hrow (i : ι) :
      ∑ j : ι, w i * w j * (if i = j then (0 : ℝ) else C) = C * (w i - w i ^ 2) := by
    have hsplit (j : ι) :
        w i * w j * (if i = j then (0 : ℝ) else C) =
          C * (w i * w j) - if j = i then C * w i ^ 2 else 0 := by
      by_cases hij : i = j
      · subst hij; simp; ring
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum, mul_one,
      Finset.sum_ite_eq' Finset.univ i, Finset.mem_univ, ite_true]
    ring
  simp_rw [hrow, ← Finset.mul_sum, Finset.sum_sub_distrib, hw_sum]

private lemma double_sum_dist_sq_le_diam_sq {X : Type*} [PseudoMetricSpace X]
    {ι : Type*} [Fintype ι] {K : Set X}
    (hbdd : Bornology.IsBounded K) {z : ι → X} {w : ι → ℝ} (hzK : range z ⊆ K)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) :
    ∑ i : ι, ∑ j : ι, w i * w j * dist (z i) (z j) ^ 2 ≤
      diam K ^ 2 * (1 - ∑ i : ι, w i ^ 2) := by
  classical
  have hterm_le (i j : ι) :
      w i * w j * dist (z i) (z j) ^ 2 ≤
        w i * w j * (if i = j then 0 else diam K ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw_pos i).le (hw_pos j).le)
    split_ifs with hij
    · subst hij; simp
    · have hle : dist (z i) (z j) ≤ diam K :=
        dist_le_diam_of_mem hbdd (hzK (mem_range_self i)) (hzK (mem_range_self j))
      nlinarith [dist_nonneg (x := z i) (y := z j)]
  exact (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm_le i j).trans_eq
    (sum_offDiag_const hw_sum (diam K ^ 2))

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma jung_compact_core {K : Set E} (hK : K.Nonempty) (hcomp : IsCompact K) :
    ∃ (ι : Type u) (_ : Fintype ι) (_ : Nonempty ι) (z : ι → E) (w : ι → ℝ),
      range z ⊆ K ∧
      Fintype.card ι ≤ Module.finrank ℝ E + 1 ∧
      (∀ i, 0 < w i) ∧
      ∑ i, w i = 1 ∧
      ∑ i, w i • z i = circumcenter hK hcomp.isBounded ∧
      (∀ i, dist (circumcenter hK hcomp.isBounded) (z i) =
        circumradius K (circumcenter hK hcomp.isBounded)) := by
  let c := circumcenter hK hcomp.isBounded
  have hc_mem : c ∈ convexHull ℝ (circumcenterContactSet K c) :=
    (isCircumcenter_iff_mem_convexHull_circumcenterContactSet hK hcomp).1
      (isCircumcenter_circumcenter hK hcomp.isBounded)
  obtain ⟨ι, hι, z, w, hzS, haff, hw_pos, hw_sum, hc_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull hc_mem
  have hne_ι : Nonempty ι := by
    by_contra! h_emp
    simp at hw_sum
  have hcard_le : Fintype.card ι ≤ Module.finrank ℝ E + 1 :=
    haff.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  refine ⟨ι, hι, hne_ι, z, w, fun x hx ↦ (hzS hx).1, hcard_le, hw_pos, hw_sum, hc_eq, fun i ↦ ?_⟩
  exact (hzS (mem_range_self i)).2

/-- **Jung's Circumradius–Diameter Inequality (squared form)**: for every nonempty bounded subset
`A` of a `d`-dimensional real inner product space `E`,
`2 * (d + 1) * circumradius A (circumcenter hA hbdd) ^ 2 ≤ d * diam A ^ 2`. -/
theorem jung_sq_le {A : Set E} (hA : A.Nonempty) (hbdd : Bornology.IsBounded A) :
    2 * ((Module.finrank ℝ E : ℝ) + 1) * circumradius A (circumcenter hA hbdd) ^ 2 ≤
      (Module.finrank ℝ E : ℝ) * diam A ^ 2 := by
  have hK_ne : (closure A).Nonempty := hA.closure
  have hK_comp : IsCompact (closure A) :=
    isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  have hc_eq : circumcenter hK_ne hK_comp.isBounded = circumcenter hA hbdd := by
    refine eq_circumcenter_of_isCircumcenter hA hbdd ?_
    exact (isCircumcenter_closure_iff hbdd).1 (isCircumcenter_circumcenter hK_ne hK_comp.isBounded)
  have hR_eq : circumradius (closure A) (circumcenter hK_ne hK_comp.isBounded) =
      circumradius A (circumcenter hA hbdd) := by
    rw [hc_eq, circumradius_closure hbdd]
  rw [← hR_eq, ← diam_closure (s := A)]
  obtain ⟨ι, hι, hne_ι, z, w, hzK, hcard_le, hw_pos, hw_sum, hsum_z, hdist_z⟩ :=
    jung_compact_core hK_ne hK_comp
  let R := circumradius (closure A) (circumcenter hK_ne hK_comp.isBounded)
  let D := diam (closure A)
  let k : ℝ := Fintype.card ι
  have hk_pos : 0 < k := Nat.cast_pos.2 Fintype.card_pos
  have hk_le : k ≤ (Module.finrank ℝ E : ℝ) + 1 := by
    simpa only [k, Nat.cast_add, Nat.cast_one] using (Nat.cast_le (α := ℝ)).2 hcard_le
  have hd1_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) + 1 := by positivity
  have h2R2 : 2 * R ^ 2 = ∑ i : ι, ∑ j : ι, w i * w j * dist (z i) (z j) ^ 2 :=
    (double_sum_dist_sq_eq hw_sum hsum_z hdist_z).symm
  have hupper := double_sum_dist_sq_le_diam_sq hK_comp.isBounded hzK hw_pos hw_sum
  have hcs := card_mul_sum_sq_ge_one hw_sum
  have hsum_w2_ge : k⁻¹ ≤ ∑ i : ι, w i ^ 2 := (inv_le_iff_one_le_mul₀' hk_pos).2 hcs
  have hk_inv_ge : ((Module.finrank ℝ E : ℝ) + 1)⁻¹ ≤ k⁻¹ := inv_anti₀ hk_pos hk_le
  have hone_sub_le : 1 - ∑ i : ι, w i ^ 2 ≤ 1 - ((Module.finrank ℝ E : ℝ) + 1)⁻¹ := by linarith
  have h2R2_le : 2 * R ^ 2 ≤ D ^ 2 * (1 - ((Module.finrank ℝ E : ℝ) + 1)⁻¹) := by
    calc
      2 * R ^ 2 ≤ D ^ 2 * (1 - ∑ i : ι, w i ^ 2) := h2R2.trans_le hupper
      _ ≤ D ^ 2 * (1 - ((Module.finrank ℝ E : ℝ) + 1)⁻¹) :=
        mul_le_mul_of_nonneg_left hone_sub_le (sq_nonneg D)
  calc
    2 * ((Module.finrank ℝ E : ℝ) + 1) * R ^ 2
      = ((Module.finrank ℝ E : ℝ) + 1) * (2 * R ^ 2) := by ring
    _ ≤ ((Module.finrank ℝ E : ℝ) + 1) * (D ^ 2 * (1 - ((Module.finrank ℝ E : ℝ) + 1)⁻¹)) :=
        mul_le_mul_of_nonneg_left h2R2_le hd1_pos.le
    _ = (Module.finrank ℝ E : ℝ) * D ^ 2 := by
        have hd1_ne : (Module.finrank ℝ E : ℝ) + 1 ≠ 0 := hd1_pos.ne'
        field_simp
        ring

/-- **Jung's Circumradius–Diameter Inequality**: for every nonempty bounded subset `A` of a
`d`-dimensional real inner product space `E`,
`circumradius A (circumcenter hA hbdd) ≤ √(d / (2 * (d + 1))) * diam A`. -/
theorem jung_circumradius_le {A : Set E} (hA : A.Nonempty) (hbdd : Bornology.IsBounded A) :
    circumradius A (circumcenter hA hbdd) ≤
      Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * ((Module.finrank ℝ E : ℝ) + 1))) * diam A := by
  let d : ℝ := Module.finrank ℝ E
  let R := circumradius A (circumcenter hA hbdd)
  have hd_nonneg : 0 ≤ d := Nat.cast_nonneg _
  have hd2_pos : 0 < 2 * (d + 1) := by positivity
  have hsq : R ^ 2 ≤ (d / (2 * (d + 1))) * diam A ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀' hd2_pos]
    exact jung_sq_le hA hbdd
  have hrhs_sq :
      (Real.sqrt (d / (2 * (d + 1))) * diam A) ^ 2 = (d / (2 * (d + 1))) * diam A ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hd_nonneg hd2_pos.le)]
  have hrhs_nonneg : 0 ≤ Real.sqrt (d / (2 * (d + 1))) * diam A :=
    mul_nonneg (Real.sqrt_nonneg _) diam_nonneg
  nlinarith [circumradius_nonneg A (circumcenter hA hbdd)]

/-- **Jung's Enclosing-Ball Theorem**: every nonempty bounded subset `A` of a `d`-dimensional real
inner product space `E` is contained in the closed ball about its circumcenter of radius
`√(d / (2 * (d + 1))) * diam A`. -/
theorem subset_closedBall_circumcenter_jung {A : Set E} (hA : A.Nonempty)
    (hbdd : Bornology.IsBounded A) :
    A ⊆ closedBall (circumcenter hA hbdd)
      (Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * ((Module.finrank ℝ E : ℝ) + 1))) * diam A) := by
  intro a ha
  rw [mem_closedBall']
  exact (dist_le_circumradius hbdd ha (circumcenter hA hbdd)).trans (jung_circumradius_le hA hbdd)

/-- **Regular-Simplex Rigidity in Jung's Theorem**: for a nonempty compact subset `A` of a
`d`-dimensional real inner product space `E` with `0 < diam A`, equality
`2 * (d + 1) * circumradius A (circumcenter hA hcomp.isBounded) ^ 2 = d * diam A ^ 2` holds if and
only if `A` contains `d + 1` vertices `z : Fin (d + 1) → E` at pairwise distance `diam A`. -/
theorem jung_sq_eq_iff_exists_regular_simplex {A : Set E} (hA : A.Nonempty) (hcomp : IsCompact A)
    (hdiam : 0 < diam A) :
    2 * ((Module.finrank ℝ E : ℝ) + 1) *
        circumradius A (circumcenter hA hcomp.isBounded) ^ 2 =
      (Module.finrank ℝ E : ℝ) * diam A ^ 2 ↔
      ∃ z : Fin (Module.finrank ℝ E + 1) → E,
        (∀ i, z i ∈ A) ∧ Pairwise (fun i j ↦ dist (z i) (z j) = diam A) := by
  have hD2_pos : 0 < diam A ^ 2 := sq_pos_of_pos hdiam
  have hd1_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) + 1 := by positivity
  have hd1_ne : (Module.finrank ℝ E : ℝ) + 1 ≠ 0 := hd1_pos.ne'
  refine ⟨fun heq ↦ ?_, ?_⟩
  · classical
    obtain ⟨ι, hι, hne_ι, z, w, hzA, hcard_le, hw_pos, hw_sum, hsum_z, hdist_z⟩ :=
      jung_compact_core hA hcomp
    let R := circumradius A (circumcenter hA hcomp.isBounded)
    let k : ℝ := Fintype.card ι
    have hk_pos : 0 < k := Nat.cast_pos.2 Fintype.card_pos
    have hk_le : k ≤ (Module.finrank ℝ E : ℝ) + 1 := by
      simpa only [k, Nat.cast_add, Nat.cast_one] using (Nat.cast_le (α := ℝ)).2 hcard_le
    have h2R2 : 2 * R ^ 2 = ∑ i : ι, ∑ j : ι, w i * w j * dist (z i) (z j) ^ 2 :=
      (double_sum_dist_sq_eq hw_sum hsum_z hdist_z).symm
    have hupper := double_sum_dist_sq_le_diam_sq hcomp.isBounded hzA hw_pos hw_sum
    have hcs := card_mul_sum_sq_ge_one hw_sum
    have hsum_w2_ge : k⁻¹ ≤ ∑ i : ι, w i ^ 2 := (inv_le_iff_one_le_mul₀' hk_pos).2 hcs
    have hk_inv_ge : ((Module.finrank ℝ E : ℝ) + 1)⁻¹ ≤ k⁻¹ := inv_anti₀ hk_pos hk_le
    have h2R2_eq : 2 * R ^ 2 = diam A ^ 2 * (1 - ((Module.finrank ℝ E : ℝ) + 1)⁻¹) := by
      calc
        2 * R ^ 2 = ((Module.finrank ℝ E : ℝ) * diam A ^ 2) / ((Module.finrank ℝ E : ℝ) + 1) :=
          eq_div_of_mul_eq hd1_ne (by dsimp [R]; linarith)
        _ = diam A ^ 2 * (1 - ((Module.finrank ℝ E : ℝ) + 1)⁻¹) := by field_simp; ring
    have hone_sub_eq : 1 - ∑ i : ι, w i ^ 2 = 1 - ((Module.finrank ℝ E : ℝ) + 1)⁻¹ := by
      have hchain :
          diam A ^ 2 * (1 - ((Module.finrank ℝ E : ℝ) + 1)⁻¹) ≤
            diam A ^ 2 * (1 - ∑ i : ι, w i ^ 2) :=
        h2R2_eq ▸ h2R2.trans_le hupper
      have hge : 1 - ((Module.finrank ℝ E : ℝ) + 1)⁻¹ ≤ 1 - ∑ i : ι, w i ^ 2 :=
        le_of_mul_le_mul_left hchain hD2_pos
      linarith
    have hk_inv_eq : k⁻¹ = ((Module.finrank ℝ E : ℝ) + 1)⁻¹ := by linarith
    have hk_eq : (Fintype.card ι : ℝ) = ((Module.finrank ℝ E + 1 : ℕ) : ℝ) := by
      simpa only [k, Nat.cast_add, Nat.cast_one] using inv_injective hk_inv_eq
    have hcard_eq : Fintype.card ι = Module.finrank ℝ E + 1 := Nat.cast_injective hk_eq
    have hsum_eq_upper :
        ∑ i : ι, ∑ j : ι, w i * w j * dist (z i) (z j) ^ 2 =
          ∑ i : ι, ∑ j : ι, w i * w j * (if i = j then 0 else diam A ^ 2) := by
      rw [sum_offDiag_const hw_sum (diam A ^ 2), hone_sub_eq, ← h2R2_eq, h2R2]
    have hpair_dist : ∀ i j : ι, i ≠ j → dist (z i) (z j) = diam A := by
      intro i₀ j₀ hij₀
      have hdiff0 :
          ∑ i : ι, ∑ j : ι,
            w i * w j * ((if i = j then (0 : ℝ) else diam A ^ 2) - dist (z i) (z j) ^ 2) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, hsum_eq_upper, sub_self]
      have hnonneg_ij (i j : ι) :
          0 ≤ w i * w j * ((if i = j then (0 : ℝ) else diam A ^ 2) - dist (z i) (z j) ^ 2) := by
        refine mul_nonneg (mul_nonneg (hw_pos i).le (hw_pos j).le) (sub_nonneg.2 ?_)
        split_ifs with hij
        · subst hij; simp
        · have hle : dist (z i) (z j) ≤ diam A :=
            dist_le_diam_of_mem hcomp.isBounded (hzA (mem_range_self i)) (hzA (mem_range_self j))
          nlinarith [dist_nonneg (x := z i) (y := z j)]
      have hrow0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
          Finset.sum_nonneg fun j _ ↦ hnonneg_ij i j).1 hdiff0 i₀ (Finset.mem_univ i₀)
      have hterm0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnonneg_ij i₀ j).1 hrow0 j₀
          (Finset.mem_univ j₀)
      have hw_ne : w i₀ * w j₀ ≠ 0 := (mul_pos (hw_pos i₀) (hw_pos j₀)).ne'
      have hsub0 : (if i₀ = j₀ then (0 : ℝ) else diam A ^ 2) - dist (z i₀) (z j₀) ^ 2 = 0 :=
        (mul_eq_zero.1 hterm0).resolve_left hw_ne
      simp [hij₀] at hsub0
      have hsq_eq : dist (z i₀) (z j₀) ^ 2 = diam A ^ 2 := by linarith
      nlinarith [dist_nonneg (x := z i₀) (y := z j₀), hdiam]
    let e := (Fintype.equivFinOfCardEq hcard_eq).symm
    refine ⟨z ∘ e, fun m ↦ hzA (mem_range_self (e m)), fun m₁ m₂ hm ↦ ?_⟩
    exact hpair_dist (e m₁) (e m₂) (e.injective.ne hm)
  · rintro ⟨z, hzA, hpair⟩
    refine le_antisymm (jung_sq_le hA hcomp.isBounded) ?_
    let b : E := ((Module.finrank ℝ E : ℝ) + 1)⁻¹ • ∑ i : Fin (Module.finrank ℝ E + 1), z i
    have hb_sum : ∑ i : Fin (Module.finrank ℝ E + 1), (z i - b) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one]
      dsimp only [b]
      rw [smul_inv_smul₀ hd1_ne, sub_self]
    let N := Module.finrank ℝ E + 1
    have hdouble :
        ∑ i : Fin N, ∑ j : Fin N, dist (z i) (z j) ^ 2 =
          (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 1) * diam A ^ 2 := by
      classical
      have hterm (i j : Fin N) : dist (z i) (z j) ^ 2 = if j = i then 0 else diam A ^ 2 := by
        by_cases hij : j = i
        · subst hij; simp
        · simp [hij, hpair (Ne.symm hij)]
      have hrow (i : Fin N) :
          (∑ j : Fin N, if j = i then (0 : ℝ) else diam A ^ 2) =
            (Module.finrank ℝ E : ℝ) * diam A ^ 2 := by
        have hsplit (j : Fin N) :
            (if j = i then (0 : ℝ) else diam A ^ 2) =
              diam A ^ 2 - if j = i then diam A ^ 2 else 0 := by split_ifs <;> ring
        simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq' Finset.univ i, Finset.mem_univ,
          ite_true, N, Nat.cast_add, Nat.cast_one]
        ring
      simp_rw [hterm, hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        N, Nat.cast_add, Nat.cast_one]
      ring
    have hsum_zb : ∑ i : Fin N, dist (z i) b ^ 2 = (Module.finrank ℝ E : ℝ) * diam A ^ 2 / 2 := by
      have hexp (i j : Fin N) :
          dist (z i) (z j) ^ 2 =
            dist (z i) b ^ 2 + dist (z j) b ^ 2 - 2 * ⟪z i - b, z j - b⟫ := by
        rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
          show z i - z j = (z i - b) - (z j - b) by abel, @norm_sub_sq_real E]
        ring
      have hinner0 : ∑ i : Fin N, ∑ j : Fin N, ⟪z i - b, z j - b⟫ = 0 := by
        simp_rw [← inner_sum]
        rw [← sum_inner, hb_sum, inner_zero_left]
      have hdouble2 :
          ∑ i : Fin N, ∑ j : Fin N, dist (z i) (z j) ^ 2 =
            2 * ((Module.finrank ℝ E : ℝ) + 1) * ∑ i : Fin N, dist (z i) b ^ 2 := by
        simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hs1 : (∑ i : Fin N, ∑ _j : Fin N, dist (z i) b ^ 2) =
            ((Module.finrank ℝ E : ℝ) + 1) * ∑ i : Fin N, dist (z i) b ^ 2 := by
          simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            N, Nat.cast_add, Nat.cast_one, ← Finset.mul_sum]
        have hs2 : (∑ _i : Fin N, ∑ j : Fin N, dist (z j) b ^ 2) =
            ((Module.finrank ℝ E : ℝ) + 1) * ∑ j : Fin N, dist (z j) b ^ 2 := by
          simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            N, Nat.cast_add, Nat.cast_one]
        have hs3 : (∑ i : Fin N, ∑ j : Fin N, 2 * ⟪z i - b, z j - b⟫) = 0 := by
          simp_rw [← Finset.mul_sum, hinner0, mul_zero]
        linarith
      have h1 : (∑ i : Fin N, dist (z i) b ^ 2) * (2 * ((Module.finrank ℝ E : ℝ) + 1)) =
          (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 1) * diam A ^ 2 := by linarith
      calc
        ∑ i : Fin N, dist (z i) b ^ 2
          = ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 1) * diam A ^ 2) /
              (2 * ((Module.finrank ℝ E : ℝ) + 1)) := eq_div_of_mul_eq (by positivity) h1
        _ = (Module.finrank ℝ E : ℝ) * diam A ^ 2 / 2 := by field_simp
    let c := circumcenter hA hcomp.isBounded
    have hsum_c : ∑ i : Fin N, dist c (z i) ^ 2 =
        ((Module.finrank ℝ E : ℝ) + 1) * dist c b ^ 2 +
          (Module.finrank ℝ E : ℝ) * diam A ^ 2 / 2 := by
      have hexp_c (i : Fin N) :
          dist c (z i) ^ 2 = dist c b ^ 2 + dist (z i) b ^ 2 - 2 * ⟪c - b, z i - b⟫ := by
        rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
          show c - z i = (c - b) - (z i - b) by abel, @norm_sub_sq_real E]
        ring
      simp_rw [hexp_c, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_zb, N, Nat.cast_add, Nat.cast_one]
      have hinner_cb : ∑ i : Fin N, 2 * ⟪c - b, z i - b⟫ = 0 := by
        rw [← Finset.mul_sum, ← inner_sum, hb_sum, inner_zero_right, mul_zero]
      linarith
    have hsum_c_le : ∑ i : Fin N, dist c (z i) ^ 2 ≤
        ((Module.finrank ℝ E : ℝ) + 1) * circumradius A c ^ 2 := by
      calc
        ∑ i : Fin N, dist c (z i) ^ 2 ≤ ∑ _i : Fin N, circumradius A c ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by
            have hle := dist_le_circumradius hcomp.isBounded (hzA i) c
            nlinarith [dist_nonneg (x := c) (y := z i)]
        _ = ((Module.finrank ℝ E : ℝ) + 1) * circumradius A c ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul, N]
    have hcb_nonneg : 0 ≤ ((Module.finrank ℝ E : ℝ) + 1) * dist c b ^ 2 :=
      mul_nonneg hd1_pos.le (sq_nonneg (dist c b))
    change (Module.finrank ℝ E : ℝ) * diam A ^ 2 ≤
      2 * ((Module.finrank ℝ E : ℝ) + 1) * circumradius A c ^ 2
    linarith

/-- Strictly-increasing-index variant of `Metric.jung_sq_eq_iff_exists_regular_simplex`:
equality holds in Jung's inequality if and only if there exist `d + 1` points `z₀, …, z_d ∈ A`
with `dist (z i) (z j) = diam A` for all `i < j`. -/
theorem jung_sq_eq_iff_exists_regular_simplex_lt {A : Set E} (hA : A.Nonempty) (hcomp : IsCompact A)
    (hdiam : 0 < diam A) :
    2 * ((Module.finrank ℝ E : ℝ) + 1) *
        circumradius A (circumcenter hA hcomp.isBounded) ^ 2 =
      (Module.finrank ℝ E : ℝ) * diam A ^ 2 ↔
      ∃ z : Fin (Module.finrank ℝ E + 1) → E,
        (∀ i, z i ∈ A) ∧ ∀ ⦃i j⦄, i < j → dist (z i) (z j) = diam A := by
  rw [jung_sq_eq_iff_exists_regular_simplex hA hcomp hdiam]
  refine exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun hp i j hij ↦ hp hij.ne, fun hlt i j hij ↦ ?_⟩
  rcases lt_trichotomy i j with h | rfl | h
  · exact hlt h
  · exact (hij rfl).elim
  · rw [dist_comm]
    exact hlt h

end Jung

/-! ### Sharpness and Strict-Inequality Witnesses on `EuclideanSpace ℝ (Fin d)` -/

section JungWitnesses

private noncomputable def allOnesVec (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  ∑ j : Fin (d + 1), EuclideanSpace.single j (1 : ℝ)

private lemma inner_allOnesVec_single (d : ℕ) (j : Fin (d + 1)) :
    ⟪allOnesVec d, EuclideanSpace.single j (1 : ℝ)⟫ = 1 := by
  rw [allOnesVec, sum_inner]
  have hon := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (d + 1))
  have hterm (k : Fin (d + 1)) :
      ⟪EuclideanSpace.single k (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫ =
        if k = j then (1 : ℝ) else 0 := by
    by_cases hkj : k = j
    · subst hkj; simp [hon.norm_eq_one]
    · simp [hkj, hon.inner_eq_zero hkj]
  simp_rw [hterm, Finset.sum_ite_eq' Finset.univ j, Finset.mem_univ, ite_true]

private lemma allOnesVec_ne_zero (d : ℕ) : allOnesVec d ≠ 0 := by
  intro h
  have h1 := inner_allOnesVec_single d 0
  rw [h, inner_zero_left] at h1
  exact zero_ne_one h1

private noncomputable def centeredBasisInOrthogonal (d : ℕ) (i : Fin (d + 1)) :
    (ℝ ∙ allOnesVec d)ᗮ :=
  ⟨EuclideanSpace.single i (1 : ℝ) - ((d : ℝ) + 1)⁻¹ • allOnesVec d, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    have hinner_all : ⟪allOnesVec d, allOnesVec d⟫ = (d : ℝ) + 1 := by
      have hdef : allOnesVec d = ∑ j : Fin (d + 1), EuclideanSpace.single j (1 : ℝ) := rfl
      nth_rw 2 [hdef]
      rw [inner_sum]
      simp_rw [inner_allOnesVec_single d]
      simp
    rw [real_inner_comm, inner_sub_right, inner_smul_right, inner_allOnesVec_single, hinner_all,
      inv_mul_cancel₀ (by positivity), sub_self]⟩

private lemma dist_centeredBasisInOrthogonal {d : ℕ} {i j : Fin (d + 1)} (hij : i ≠ j) :
    dist (centeredBasisInOrthogonal d i) (centeredBasisInOrthogonal d j) = Real.sqrt 2 := by
  change dist (centeredBasisInOrthogonal d i : EuclideanSpace ℝ (Fin (d + 1)))
    (centeredBasisInOrthogonal d j : EuclideanSpace ℝ (Fin (d + 1))) = Real.sqrt 2
  have hsub : (centeredBasisInOrthogonal d i : EuclideanSpace ℝ (Fin (d + 1))) -
      (centeredBasisInOrthogonal d j : EuclideanSpace ℝ (Fin (d + 1))) =
      EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ) := by
    simp [centeredBasisInOrthogonal]
  rw [dist_eq_norm, hsub]
  have hon := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (d + 1))
  have hsq : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin (d + 1))) -
      EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = 2 := by
    rw [@norm_sub_sq_real (EuclideanSpace ℝ (Fin (d + 1))),
      hon.norm_eq_one i, hon.norm_eq_one j, hon.inner_eq_zero hij]
    norm_num
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private noncomputable def simplexIsometry (d : ℕ) :
    (ℝ ∙ allOnesVec d)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton d (allOnesVec_ne_zero d)).repr

/-- **Sharpness of Jung's Inequality**: for every dimension `d ≥ 1`, there exists a nonempty
compact subset `A ⊆ EuclideanSpace ℝ (Fin d)` of positive diameter attaining equality in Jung's
theorem. -/
theorem exists_jung_equality {d : ℕ} (hd : 1 ≤ d) :
    ∃ (A : Set (EuclideanSpace ℝ (Fin d))) (hA : A.Nonempty) (hcomp : IsCompact A),
      0 < diam A ∧
      2 * ((d : ℝ) + 1) * circumradius A (circumcenter hA hcomp.isBounded) ^ 2 =
        (d : ℝ) * diam A ^ 2 := by
  let z0 : Fin (d + 1) → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ simplexIsometry d (centeredBasisInOrthogonal d i)
  let A : Set (EuclideanSpace ℝ (Fin d)) := range z0
  have hA : A.Nonempty := range_nonempty z0
  have hcomp : IsCompact A := (finite_range z0).isCompact
  have hpair_sqrt2 : Pairwise (fun i j ↦ dist (z0 i) (z0 j) = Real.sqrt 2) := by
    intro i j hij
    rw [(simplexIsometry d).isometry.dist_eq]
    exact dist_centeredBasisInOrthogonal hij
  have hi01 : (⟨0, by omega⟩ : Fin (d + 1)) ≠ ⟨1, by omega⟩ := by simp
  have hdiam_eq : diam A = Real.sqrt 2 := by
    refine le_antisymm ?_ ?_
    · refine diam_le_of_forall_dist_le (Real.sqrt_nonneg 2) ?_
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      by_cases hij : i = j
      · subst hij; simp
      · exact (hpair_sqrt2 hij).le
    · rw [← hpair_sqrt2 hi01]
      exact dist_le_diam_of_mem hcomp.isBounded (mem_range_self _) (mem_range_self _)
  have hdiam_pos : 0 < diam A := by
    rw [hdiam_eq]
    exact Real.sqrt_pos.2 zero_lt_two
  refine ⟨A, hA, hcomp, hdiam_pos, ?_⟩
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hfin1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) + 1 = d + 1 :=
    congrArg (· + 1) hfin
  have heq := (jung_sq_eq_iff_exists_regular_simplex hA hcomp hdiam_pos).2
    ⟨z0 ∘ finCongr hfin1, fun i ↦ mem_range_self _, fun i j hij ↦ by
      rw [hdiam_eq]
      exact hpair_sqrt2 ((finCongr hfin1).injective.ne hij)⟩
  rwa [hfin] at heq

/-- **Strictness of Jung's Inequality in Dimension `d ≥ 2`**: for every `d ≥ 2`, there exists a
nonempty compact subset `B ⊆ EuclideanSpace ℝ (Fin d)` of positive diameter satisfying the strict
Jung inequality
`2 * (d + 1) * circumradius B (circumcenter hB hcomp.isBounded) ^ 2 < d * diam B ^ 2`
(realized by the unit diameter segment `[-e₀, e₀]`). -/
theorem exists_jung_strict_lt {d : ℕ} (hd : 2 ≤ d) :
    ∃ (B : Set (EuclideanSpace ℝ (Fin d))) (hB : B.Nonempty) (hcomp : IsCompact B),
      0 < diam B ∧
      2 * ((d : ℝ) + 1) * circumradius B (circumcenter hB hcomp.isBounded) ^ 2 <
        (d : ℝ) * diam B ^ 2 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).norm_eq_one i₀
  have hB : (segment ℝ (-e₀) e₀).Nonempty := ⟨e₀, right_mem_segment ℝ (-e₀) e₀⟩
  have hcomp : IsCompact (segment ℝ (-e₀) e₀) := by
    rw [segment_eq_image ℝ (-e₀) e₀]
    exact isCompact_Icc.image (by fun_prop)
  have hB_norm_le : ∀ x ∈ segment ℝ (-e₀) e₀, ‖x‖ ≤ 1 := by
    intro x hx
    have hsub : segment ℝ (-e₀) e₀ ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      refine (convex_closedBall 0 1).segment_subset ?_ ?_
      · simp [he₀_norm]
      · simp [he₀_norm]
    exact mem_closedBall_zero_iff.1 (hsub hx)
  have hdist_endpoints : dist (-e₀) e₀ = 2 := by
    rw [dist_eq_norm, show -e₀ - e₀ = (-2 : ℝ) • e₀ by module, norm_smul,
      Real.norm_eq_abs, he₀_norm]
    norm_num
  have hdiam_eq : diam (segment ℝ (-e₀) e₀) = 2 := by
    refine le_antisymm ?_ ?_
    · refine diam_le_of_forall_dist_le zero_le_two fun x hx y hy ↦ ?_
      calc
        dist x y = ‖x - y‖ := dist_eq_norm x y
        _ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        _ ≤ 1 + 1 := add_le_add (hB_norm_le x hx) (hB_norm_le y hy)
        _ = 2 := one_add_one_eq_two
    · rw [← hdist_endpoints]
      exact dist_le_diam_of_mem hcomp.isBounded
        (left_mem_segment ℝ (-e₀) e₀) (right_mem_segment ℝ (-e₀) e₀)
  have hdiam_pos : 0 < diam (segment ℝ (-e₀) e₀) := by rw [hdiam_eq]; exact zero_lt_two
  have hrad_zero_le : circumradius (segment ℝ (-e₀) e₀) 0 ≤ 1 := by
    refine circumradius_le hB fun x hx ↦ ?_
    simpa only [dist_zero_left] using hB_norm_le x hx
  have hrad_c_le :
      circumradius (segment ℝ (-e₀) e₀) (circumcenter hB hcomp.isBounded) ≤ 1 :=
    (isCircumcenter_iff.1 (isCircumcenter_circumcenter hB hcomp.isBounded) 0).trans hrad_zero_le
  refine ⟨segment ℝ (-e₀) e₀, hB, hcomp, hdiam_pos, ?_⟩
  have hrad_sq_le :
      circumradius (segment ℝ (-e₀) e₀) (circumcenter hB hcomp.isBounded) ^ 2 ≤ 1 := by
    nlinarith [circumradius_nonneg (segment ℝ (-e₀) e₀) (circumcenter hB hcomp.isBounded)]
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [hdiam_eq]
  nlinarith

end JungWitnesses

end Metric

end
