module

public import PaperLib.Geometry.Metric.Hadamard
public import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Convex Subsets, $L^2$ Products, Nested Intersections, and Metric Gluing

Foundational constructions for geodesic and $\mathrm{CAT}(0)$ metric spaces over
`TauCeti.Topology.MetricSpace.CATZero` and `PaperLib.Geometry.Metric.Hadamard`:

- Concatenation of constant-speed minimizing geodesic segments along a metric-between point
  (`PaperLib.Metric.IsGeodesicSegment.exists_concat`).
- Inheritance of geodesic and $\mathrm{CAT}(0)$ structures on geodesically convex subsets, closed
  real intervals $[a, b] \subseteq \mathbb{R}$, isometric embeddings with geodesically convex
  range, and $L^2$ products `WithLp 2 (X × Y)` (plus properness of `WithLp p (X × Y)` for
  $1 \le p$).
- Nested intersection theorem (`PaperLib.Metric.nonempty_iInter_of_antitone_isGeodesicallyConvex`)
  for decreasing sequences of nonempty closed bounded geodesically convex subsets of complete
  $\mathrm{CAT}(0)$ metric spaces.
- Metric gluing `PaperLib.Metric.MetricGlue hi₁ hi₂` in `Type (max u v)` along isometric
  embeddings $i_1 : A \to X_1$ and $i_2 : A \to X_2$: pseudometric, metric, and proper instances,
  isometric inclusions `inl` and `inr`, swap isometry `swapIsometryEquiv`, existence of seam
  minimizers, and inheritance of `TauCeti.IsGeodesicSpace`.

## Main definitions

- `PaperLib.Metric.GlueRel`, `PaperLib.Metric.MetricGlue`, `PaperLib.Metric.MetricGlue.inl`,
  `PaperLib.Metric.MetricGlue.inr`, `PaperLib.Metric.MetricGlue.lift`,
  `PaperLib.Metric.MetricGlue.swapEquiv`, `PaperLib.Metric.MetricGlue.seamDist`,
  `PaperLib.Metric.MetricGlue.glueDist`, `PaperLib.Metric.MetricGlue.swapIsometryEquiv`:
  metric gluing quotient, canonical inclusions, cross-seam infimal distance, glued distance, and
  factor-swap equivalence.

## Main results

- `PaperLib.Metric.IsGeodesicSegment.exists_concat`: concatenation of minimizing geodesic segments.
- `PaperLib.Metric.isGeodesicallyConvex_Icc`, `PaperLib.Metric.instIsGeodesicSpaceIcc`,
  `PaperLib.Metric.instIsCATZeroSpaceIcc`: geodesic convexity and $\mathrm{CAT}(0)$ structure on
  $[a, b]$.
- `PaperLib.Metric.IsGeodesicSpace.subtype_of_isGeodesicallyConvex`,
  `PaperLib.Metric.IsCATZeroSpace.subtype_of_isGeodesicallyConvex`,
  `PaperLib.Metric.IsGeodesicSpace.of_isometry_isGeodesicallyConvex`,
  `PaperLib.Metric.IsCATZeroSpace.of_isometry_isGeodesicallyConvex`: pullback to convex subsets
  and isometric embeddings with convex range.
- `PaperLib.WithLp.prod_dist_sq_eq`, `PaperLib.WithLp.instProdProperSpace`,
  `PaperLib.Metric.instIsGeodesicSpaceWithLpProd`,
  `PaperLib.Metric.instIsCATZeroSpaceWithLpProd`: properness and $\mathrm{CAT}(0)$ structure on
  products.
- `PaperLib.Metric.nonempty_iInter_of_antitone_isGeodesicallyConvex`: nested intersection theorem.
- `PaperLib.Metric.MetricGlue.instPseudoMetricSpace`,
  `PaperLib.Metric.MetricGlue.instMetricSpace`, `PaperLib.Metric.MetricGlue.instProperSpace`,
  `PaperLib.Metric.MetricGlue.isometry_inl`, `PaperLib.Metric.MetricGlue.isometry_inr`,
  `PaperLib.Metric.MetricGlue.inl_eq_inr_iff`: pseudometric, metric, and properness properties of
  metric gluing.
- `PaperLib.Metric.MetricGlue.exists_seamMinimizer_of_properSpace`,
  `PaperLib.Metric.MetricGlue.exists_seamMinimizer_of_isCATZeroSpace`,
  `PaperLib.Metric.MetricGlue.isGeodesicSpace_of_exists_minimizer`,
  `PaperLib.Metric.MetricGlue.isGeodesicSpace_of_properSpace`,
  `PaperLib.Metric.MetricGlue.isGeodesicSpace`: seam minimizers and geodesic structure on glued
  spaces.

## References

- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, Berlin,
  1999, `doi:10.1007/978-3-662-12494-9`.
- D. Burago, Y. Burago, and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics **33**, American Mathematical Society, Providence, RI, 2001, `doi:10.1090/gsm/033`.
- M. Gromov, *Hyperbolic Groups*, in *Essays in Group Theory*, Math. Sci. Res. Inst. Publ. **8**,
  Springer, New York, 1987, 75–263, `doi:10.1007/978-1-4613-9586-7_3`.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace PaperLib

/-! ### $L^p$ product distance and properness -/

namespace WithLp

/-- In `WithLp 2 (X × Y)`, squared distance equals the sum of squared coordinate distances. -/
theorem prod_dist_sq_eq {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (p q : _root_.WithLp 2 (X × Y)) :
    dist p q ^ 2 = dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2 := by
  rw [_root_.WithLp.prod_dist_eq_add (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) p q,
    show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num]
  set s : ℝ := dist p.fst q.fst ^ (2 : ℝ) + dist p.snd q.snd ^ (2 : ℝ)
  rw [show (s ^ (1 / (2 : ℝ))) ^ (2 : ℕ) = (s ^ (1 / (2 : ℝ))) ^ ((2 : ℕ) : ℝ) from
    (Real.rpow_natCast _ 2).symm, ← Real.rpow_mul (by positivity : 0 ≤ s)]
  norm_num [show s = dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2 by simp [s]]

/-- The $L^p$ product `WithLp p (X × Y)` of proper pseudometric spaces is proper ($p \ge 1$). -/
scoped instance instProdProperSpace {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [ProperSpace X] [ProperSpace Y] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ProperSpace (_root_.WithLp p (X × Y)) where
  isCompact_closedBall x r :=
    ((_root_.WithLp.homeomorphProd p X Y).isClosedEmbedding.isCompact_preimage <|
      (isCompact_closedBall x.fst r).prod (isCompact_closedBall x.snd r)).of_isClosed_subset
      _root_.Metric.isClosed_closedBall fun y hy ↦ by
        rw [_root_.Metric.mem_closedBall] at hy
        exact ⟨(_root_.WithLp.dist_fst_le y x).trans hy,
          (_root_.WithLp.dist_snd_le y x).trans hy⟩

end WithLp

/-! ### Geodesically convex subsets, real intervals, and $L^2$ products -/

namespace Metric

open _root_.Metric (IsGeodesicallyConvex isGeodesicallyConvex_iff)
open _root_.TauCeti (IsGeodesicSegment IsGeodesicSpace IsCATZeroSpace)

/-- Every closed interval $[a, b] \subseteq \mathbb{R}$ is geodesically convex. -/
theorem isGeodesicallyConvex_Icc (a b : ℝ) : IsGeodesicallyConvex (Icc a b) := by
  rw [isGeodesicallyConvex_iff]
  intro γ x y hγ hx hy t ht
  rw [hγ.eq_lineMap ht, AffineMap.lineMap_apply_ring']
  exact ⟨by nlinarith [hx.1, hy.1, ht.1, ht.2], by nlinarith [hx.2, hy.2, ht.1, ht.2]⟩

private lemma isGeodesicSegment_replace_zero {X : Type*} [PseudoMetricSpace X] {x m y : X}
    {γ : ℝ → X} (hγ : IsGeodesicSegment γ m y) (hm : dist x m = 0)
    (hmy : dist m y = dist x y) :
    IsGeodesicSegment (fun t ↦ if t = 0 then x else γ t) x y := by
  classical
  refine _root_.TauCeti.isGeodesicSegment_of_dist_le (by simp) (by simp [hγ.target]) ?_
  intro s hs t ht hst
  by_cases hs0 : s = 0
  · by_cases ht0 : t = 0
    · simp [hs0, ht0]
    · simp only [hs0, ite_true, ht0, ite_false]
      have htri := dist_triangle x m (γ t)
      rw [hm, zero_add, hγ.dist_source_apply ht, hmy] at htri
      linarith
  · have ht0 : t ≠ 0 := fun h ↦ hs0 (le_antisymm (hst.trans h.le) hs.1)
    simp only [hs0, ht0, ite_false]
    rw [hγ.dist_eq s hs t ht, hmy, abs_of_nonpos (sub_nonpos.2 hst), neg_sub]

/-- Concatenating two constant-speed minimizing geodesic segments along an intermediate point `m`
satisfying `dist x m + dist m y = dist x y` yields a constant-speed minimizing geodesic segment
from `x` to `y` that passes at distance zero from `m` at parameter `dist x m / dist x y`. -/
theorem IsGeodesicSegment.exists_concat {X : Type*} [PseudoMetricSpace X] {x m y : X}
    {γ₁ γ₂ : ℝ → X} (hγ₁ : IsGeodesicSegment γ₁ x m)
    (hγ₂ : IsGeodesicSegment γ₂ m y) (hadd : dist x m + dist m y = dist x y) :
    ∃ γ : ℝ → X, IsGeodesicSegment γ x y ∧
      dist (γ (dist x m / dist x y)) m = 0 := by
  classical
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | hpos
  · have hxm : dist x m = 0 := by
      linarith [dist_nonneg (x := x) (y := m), dist_nonneg (x := m) (y := y)]
    refine ⟨fun t ↦ if t = 0 then x else y, ?_, by simp [← h0, hxm]⟩
    refine _root_.TauCeti.isGeodesicSegment_of_dist_le (by simp) (by simp) fun _ _ _ _ _ ↦ ?_
    rw [← h0, mul_zero]
    split_ifs <;> simp [← h0, dist_comm]
  rcases (dist_nonneg (x := x) (y := m)).eq_or_lt with hm1 | hm1
  · exact ⟨_, isGeodesicSegment_replace_zero hγ₂ hm1.symm (by linarith), by simp [← hm1]⟩
  rcases (dist_nonneg (x := m) (y := y)).eq_or_lt with hm2 | hm2
  · refine ⟨_, (isGeodesicSegment_replace_zero hγ₁.reverse
      (by rw [dist_comm]; exact hm2.symm)
      (by rw [dist_comm m x, dist_comm y x]; linarith)).reverse, ?_⟩
    simp [show dist x m = dist x y by linarith, div_self hpos.ne', dist_comm, ← hm2]
  set s₀ := dist x m / dist x y
  have hs0 : 0 < s₀ := div_pos hm1 hpos
  have hs01 : s₀ < 1 := (div_lt_one hpos).2 (by linarith)
  have h1s0 : 1 - s₀ = dist m y / dist x y := by simp only [s₀]; field_simp; linarith
  have h1s0p : 0 < 1 - s₀ := sub_pos.2 hs01
  let γ : ℝ → X := fun t ↦
    if t ≤ s₀ then γ₁ (t / s₀) else γ₂ ((t - s₀) / (1 - s₀))
  refine ⟨γ, _root_.TauCeti.isGeodesicSegment_of_dist_le (by simp [γ, hs0.le, hγ₁.source])
    (by simp [γ, not_le.2 hs01, div_self h1s0p.ne', hγ₂.target])
    fun s hs t ht hst ↦ ?_, by simp [γ, div_self hs0.ne', hγ₁.target]⟩
  by_cases ht_le : t ≤ s₀
  · have hs_le : s ≤ s₀ := hst.trans ht_le
    simp only [γ, hs_le, ht_le, ite_true]
    rw [hγ₁.dist_eq _ ⟨div_nonneg hs.1 hs0.le, (div_le_one hs0).2 hs_le⟩
      _ ⟨div_nonneg ht.1 hs0.le, (div_le_one hs0).2 ht_le⟩,
      abs_of_nonpos (sub_nonpos.2 (div_le_div_of_nonneg_right hst hs0.le))]
    exact le_of_eq (by simp only [s₀]; field_simp; ring)
  · have htm : (t - s₀) / (1 - s₀) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 (lt_of_not_ge ht_le).le) h1s0p.le,
        (div_le_one h1s0p).2 (by linarith [ht.2])⟩
    by_cases hs_le : s ≤ s₀
    · simp only [γ, hs_le, ht_le, ite_true, ite_false]
      have htri := dist_triangle (γ₁ (s / s₀)) m (γ₂ ((t - s₀) / (1 - s₀)))
      rw [hγ₁.dist_apply_target ⟨div_nonneg hs.1 hs0.le, (div_le_one hs0).2 hs_le⟩,
        hγ₂.dist_source_apply htm] at htri
      exact htri.trans_eq (by rw [h1s0]; simp only [s₀]; field_simp; linarith)
    · simp only [γ, hs_le, ht_le, ite_false]
      rw [hγ₂.dist_eq _ ⟨div_nonneg (sub_nonneg.2 (lt_of_not_ge hs_le).le) h1s0p.le,
          (div_le_one h1s0p).2 (by linarith [hs.2])⟩ _ htm,
        abs_of_nonpos (sub_nonpos.2 (div_le_div_of_nonneg_right (by linarith) h1s0p.le))]
      exact le_of_eq (by rw [h1s0]; field_simp; ring)

/-- A geodesically convex subset of a geodesic pseudometric space is a geodesic space. -/
theorem IsGeodesicSpace.subtype_of_isGeodesicallyConvex {X : Type*} [PseudoMetricSpace X]
    [IsGeodesicSpace X] {C : Set X} (hC : IsGeodesicallyConvex C) :
    IsGeodesicSpace C where
  exists_isGeodesicSegment x y := by
    classical
    obtain ⟨γ, hγ⟩ := _root_.TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x.val y.val
    refine ⟨fun t ↦ if ht : t ∈ Icc (0 : ℝ) 1 then
      ⟨γ t, isGeodesicallyConvex_iff.1 hC hγ x.property y.property t ht⟩ else x,
      by simp only [left_mem_Icc.2 zero_le_one, dite_true]; exact Subtype.ext hγ.source,
      by simp only [right_mem_Icc.2 zero_le_one, dite_true]; exact Subtype.ext hγ.target,
      fun s hs t ht ↦ ?_⟩
    simp only [hs, ht, dite_true, Subtype.dist_eq]
    exact hγ.dist_eq s hs t ht

/-- A geodesically convex subset of a $\mathrm{CAT}(0)$ pseudometric space is $\mathrm{CAT}(0)$. -/
theorem IsCATZeroSpace.subtype_of_isGeodesicallyConvex {X : Type*} [PseudoMetricSpace X]
    [IsCATZeroSpace X] {C : Set X} (hC : IsGeodesicallyConvex C) : IsCATZeroSpace C :=
  have : IsGeodesicSpace C := IsGeodesicSpace.subtype_of_isGeodesicallyConvex hC
  _root_.TauCeti.IsCATZeroSpace.of_isometry (isometry_subtypeVal (s := C))

/-- Pulling back a geodesic structure along an isometry whose range is geodesically convex. -/
theorem IsGeodesicSpace.of_isometry_isGeodesicallyConvex {X A : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace A] [IsGeodesicSpace X] {i : A → X} (hi : Isometry i)
    (hC : IsGeodesicallyConvex (range i)) : IsGeodesicSpace A where
  exists_isGeodesicSegment a b := by
    classical
    obtain ⟨γ, hγ⟩ := _root_.TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (i a) (i b)
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∃ c : A, i c = γ t := fun t ht ↦
      isGeodesicallyConvex_iff.1 hC hγ ⟨a, rfl⟩ ⟨b, rfl⟩ t ht
    let σ : ℝ → A := fun t ↦ if t = 0 then a else if t = 1 then b else
      if ht : t ∈ Icc (0 : ℝ) 1 then (hmem t ht).choose else a
    have hσ : ∀ t ∈ Icc (0 : ℝ) 1, i (σ t) = γ t := fun t ht ↦ by
      by_cases h0 : t = 0
      · subst h0; simp [σ, hγ.source]
      · by_cases h1 : t = 1
        · subst h1; simp [σ, hγ.target]
        · simp only [σ, h0, h1, ht, ite_false, dite_true]
          exact (hmem t ht).choose_spec
    refine ⟨σ, by simp [σ], by simp [σ], fun s hs t ht ↦ ?_⟩
    rw [← hi.dist_eq (σ s) (σ t), hσ s hs, hσ t ht, ← hi.dist_eq a b]
    exact hγ.dist_eq s hs t ht

/-- Pulling back the $\mathrm{CAT}(0)$ property along an isometry with geodesically convex range. -/
theorem IsCATZeroSpace.of_isometry_isGeodesicallyConvex {X A : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace A] [IsCATZeroSpace X] {i : A → X} (hi : Isometry i)
    (hC : IsGeodesicallyConvex (range i)) : IsCATZeroSpace A :=
  have : IsGeodesicSpace A := IsGeodesicSpace.of_isometry_isGeodesicallyConvex hi hC
  _root_.TauCeti.IsCATZeroSpace.of_isometry hi

/-- Every closed real interval $[a, b] \subseteq \mathbb{R}$ is a geodesic space. -/
scoped instance instIsGeodesicSpaceIcc (a b : ℝ) : IsGeodesicSpace (Icc a b) :=
  IsGeodesicSpace.subtype_of_isGeodesicallyConvex (isGeodesicallyConvex_Icc a b)

/-- Every closed real interval $[a, b] \subseteq \mathbb{R}$ is a $\mathrm{CAT}(0)$ space. -/
scoped instance instIsCATZeroSpaceIcc (a b : ℝ) : IsCATZeroSpace (Icc a b) :=
  IsCATZeroSpace.subtype_of_isGeodesicallyConvex (isGeodesicallyConvex_Icc a b)

/-- The $L^2$ product `WithLp 2 (X × Y)` of two geodesic pseudometric spaces is geodesic. -/
scoped instance instIsGeodesicSpaceWithLpProd {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [IsGeodesicSpace X] [IsGeodesicSpace Y] :
    IsGeodesicSpace (_root_.WithLp 2 (X × Y)) where
  exists_isGeodesicSegment p q := by
    obtain ⟨γ₁, hγ₁⟩ := _root_.TauCeti.IsGeodesicSpace.exists_isGeodesicSegment p.fst q.fst
    obtain ⟨γ₂, hγ₂⟩ := _root_.TauCeti.IsGeodesicSpace.exists_isGeodesicSegment p.snd q.snd
    refine ⟨fun t ↦ _root_.WithLp.toLp 2 (γ₁ t, γ₂ t),
      _root_.WithLp.ofLp_injective 2 (Prod.ext hγ₁.source hγ₂.source),
      _root_.WithLp.ofLp_injective 2 (Prod.ext hγ₁.target hγ₂.target), fun s hs t ht ↦ ?_⟩
    set pt_s : _root_.WithLp 2 (X × Y) := _root_.WithLp.toLp 2 (γ₁ s, γ₂ s)
    set pt_t : _root_.WithLp 2 (X × Y) := _root_.WithLp.toLp 2 (γ₁ t, γ₂ t)
    have hsq : dist pt_s pt_t ^ 2 = (|s - t| * dist p q) ^ 2 := by
      rw [WithLp.prod_dist_sq_eq, mul_pow, WithLp.prod_dist_sq_eq]
      change dist (γ₁ s) (γ₁ t) ^ 2 + dist (γ₂ s) (γ₂ t) ^ 2 = _
      rw [hγ₁.dist_eq s hs t ht, hγ₂.dist_eq s hs t ht]
      ring
    nlinarith [dist_nonneg (x := pt_s) (y := pt_t),
      mul_nonneg (abs_nonneg (s - t)) (dist_nonneg (x := p) (y := q))]

/-- The $L^2$ product `WithLp 2 (X × Y)` of two $\mathrm{CAT}(0)$ pseudometric spaces is
$\mathrm{CAT}(0)$. -/
scoped instance instIsCATZeroSpaceWithLpProd {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [IsCATZeroSpace X] [IsCATZeroSpace Y] :
    IsCATZeroSpace (_root_.WithLp 2 (X × Y)) where
  toIsGeodesicSpace := instIsGeodesicSpaceWithLpProd
  dist_sq_le_of_dist_eq_half {p q m} hp hq z := by
    have hpm := WithLp.prod_dist_sq_eq p m; rw [hp] at hpm
    have hmq := WithLp.prod_dist_sq_eq m q; rw [hq] at hmq
    have hpq := WithLp.prod_dist_sq_eq p q
    have hsq1 := pow_le_pow_left₀ dist_nonneg (dist_triangle p.fst m.fst q.fst) 2
    have hsq2 := pow_le_pow_left₀ dist_nonneg (dist_triangle p.snd m.snd q.snd) 2
    have hm1 : dist p.fst m.fst = dist m.fst q.fst ∧ dist p.snd m.snd = dist m.snd q.snd :=
      ⟨by nlinarith [sq_nonneg (dist p.fst m.fst - dist m.fst q.fst),
         sq_nonneg (dist p.snd m.snd - dist m.snd q.snd)],
       by nlinarith [sq_nonneg (dist p.fst m.fst - dist m.fst q.fst),
         sq_nonneg (dist p.snd m.snd - dist m.snd q.snd)]⟩
    have hs1 : dist p.fst m.fst + dist m.fst q.fst = dist p.fst q.fst := by
      nlinarith [dist_nonneg (x := p.fst) (y := q.fst), dist_nonneg (x := p.fst) (y := m.fst)]
    have hs2 : dist p.snd m.snd + dist m.snd q.snd = dist p.snd q.snd := by
      nlinarith [dist_nonneg (x := p.snd) (y := q.snd), dist_nonneg (x := p.snd) (y := m.snd)]
    have hcn1 := _root_.TauCeti.IsCATZeroSpace.dist_sq_le_of_dist_eq_half
      (x := p.fst) (y := q.fst) (m := m.fst) (by linarith) (by linarith) z.fst
    have hcn2 := _root_.TauCeti.IsCATZeroSpace.dist_sq_le_of_dist_eq_half
      (x := p.snd) (y := q.snd) (m := m.snd) (by linarith) (by linarith) z.snd
    rw [WithLp.prod_dist_sq_eq z m, WithLp.prod_dist_sq_eq z p, WithLp.prod_dist_sq_eq z q, hpq]
    linarith

/-! ### Nested intersection theorem in complete $\mathrm{CAT}(0)$ spaces -/

/-- **Nested intersection theorem for complete $\mathrm{CAT}(0)$ metric spaces.** Every decreasing
sequence $C_0 \supseteq C_1 \supseteq \cdots$ of nonempty, closed, bounded, geodesically convex
subsets of a complete $\mathrm{CAT}(0)$ metric space has nonempty intersection. -/
theorem nonempty_iInter_of_antitone_isGeodesicallyConvex {X : Type*} [MetricSpace X]
    [CompleteSpace X] [IsCATZeroSpace X] {C : ℕ → Set X} (hanti : Antitone C)
    (hne : ∀ n, (C n).Nonempty) (hclosed : ∀ n, IsClosed (C n))
    (hbdd : Bornology.IsBounded (C 0)) (hconv : ∀ n, IsGeodesicallyConvex (C n)) :
    (⋂ n, C n).Nonempty := by
  let c : ℕ → X := fun n ↦ (hne n).choose
  let S : ℕ → Set X := fun k ↦ range fun n : ℕ ↦ c (n + k)
  have hS_sub (k : ℕ) : S k ⊆ C k := by
    rintro _ ⟨n, rfl⟩
    exact hanti (Nat.le_add_left k n) (hne (n + k)).choose_spec
  have hS_ne (k : ℕ) : (S k).Nonempty := ⟨c k, 0, by simp⟩
  have hS_bdd (k : ℕ) : Bornology.IsBounded (S k) :=
    hbdd.subset ((hS_sub k).trans (hanti (Nat.zero_le k)))
  let p : ℕ → X := fun k ↦ _root_.Metric.circumcenter (hS_ne k) (hS_bdd k)
  let r : ℕ → ℝ := fun k ↦ _root_.Metric.circumradius (S k) (p k)
  have hS_anti : Antitone S := fun k j hkj _ ⟨n, hn⟩ ↦
    ⟨n + (j - k), by dsimp; rw [← hn, add_assoc, Nat.sub_add_cancel hkj]⟩
  have hrad_mono {k j : ℕ} (hkj : k ≤ j) (x : X) :
      _root_.Metric.circumradius (S j) x ≤ _root_.Metric.circumradius (S k) x :=
    _root_.Metric.circumradius_le (hS_ne j) fun a ha ↦
      _root_.Metric.dist_le_circumradius (hS_bdd k) (hS_anti hkj ha) x
  have hr_anti : Antitone r := fun k j hkj ↦
    (_root_.Metric.isCircumcenter_iff.1
      (_root_.Metric.isCircumcenter_circumcenter (hS_ne j) (hS_bdd j)) (p k)).trans
      (hrad_mono hkj (p k))
  have hbdd_r : BddBelow (range r) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact _root_.Metric.circumradius_nonneg _ _⟩
  set R := ⨅ k, r k
  have hp_mem (k : ℕ) : p k ∈ C k := by
    have hc : IsComplete (C k) := (hclosed k).isComplete
    set q := _root_.Metric.catZeroProj (hne k) hc (hconv k) (p k)
    have hrad_q : _root_.Metric.circumradius (S k) q ≤ r k :=
      _root_.Metric.circumradius_le (hS_ne k) fun a ha ↦ by
        have := _root_.Metric.dist_catZeroProj_sq_add_dist_sq_le
          (hne k) hc (hconv k) (p k) (hS_sub k ha)
        have := _root_.Metric.dist_le_circumradius (hS_bdd k) ha (p k)
        nlinarith [sq_nonneg (dist (p k) q), dist_nonneg (x := p k) (y := a),
          dist_nonneg (x := q) (y := a), _root_.Metric.circumradius_nonneg (S k) (p k)]
    have hqp : q = p k := _root_.Metric.eq_circumcenter_of_isCircumcenter (hS_ne k) (hS_bdd k) <|
      _root_.Metric.isCircumcenter_iff.2 fun x ↦
        hrad_q.trans (_root_.Metric.isCircumcenter_iff.1
          (_root_.Metric.isCircumcenter_circumcenter (hS_ne k) (hS_bdd k)) x)
    rw [← hqp]
    exact _root_.Metric.catZeroProj_mem (hne k) hc (hconv k) (p k)
  have hp_cauchy : CauchySeq p := _root_.Metric.cauchySeq_iff.2 fun ε hε ↦ by
    have hR_nn : 0 ≤ R := le_ciInf fun k ↦ _root_.Metric.circumradius_nonneg _ _
    have hsq_tend : Tendsto (fun k ↦ r k ^ 2) atTop (𝓝 (R ^ 2)) :=
      (continuous_pow 2).tendsto R |>.comp (tendsto_atTop_ciInf hr_anti hbdd_r)
    obtain ⟨N, hN⟩ := (_root_.Metric.tendsto_atTop.1 hsq_tend) (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    wlog hkj : k ≤ j generalizing j k
    · rw [dist_comm]; exact this k hk j hj (le_of_not_ge hkj)
    have hbt := _root_.Metric.circumradius_circumcenter_sq_add_dist_sq_le
      (hS_ne j) (hS_bdd j) (p k)
    have hsq := pow_le_pow_left₀ (_root_.Metric.circumradius_nonneg _ _) (hrad_mono hkj (p k)) 2
    have hk' := hN k hk
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hR_nn (ciInf_le hbdd_r k) 2))]
      at hk'
    have := pow_le_pow_left₀ hR_nn (ciInf_le hbdd_r j) 2
    rw [dist_comm]
    nlinarith [dist_nonneg (x := p k) (y := p j)]
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hp_cauchy
  refine ⟨x, mem_iInter.2 fun k ↦ (hclosed k).mem_of_tendsto hx ?_⟩
  exact eventually_atTop.2 ⟨k, fun j hkj ↦ hanti hkj (hp_mem j)⟩

/-! ### Metric gluing along isometric embeddings -/

universe u v w

/-- One-step gluing relation on `X₁ ⊕ X₂` identifying `Sum.inl (i₁ a)` with
`Sum.inr (i₂ a)`. -/
inductive GlueRel {X₁ : Type u} {X₂ : Type v} {A : Type w}
    (i₁ : A → X₁) (i₂ : A → X₂) : X₁ ⊕ X₂ → X₁ ⊕ X₂ → Prop
  | glue (a : A) : GlueRel i₁ i₂ (Sum.inl (i₁ a)) (Sum.inr (i₂ a))

/-- The glued metric space $X_1 \cup_A X_2$ obtained by identifying $i_1(a) \in X_1$ with
$i_2(a) \in X_2$ for all $a \in A$. Lives in `Type (max u v)`. -/
@[ext] structure MetricGlue {X₁ : Type u} {X₂ : Type v} {A : Type w}
    [PseudoEMetricSpace X₁] [PseudoEMetricSpace X₂] [PseudoEMetricSpace A]
    {i₁ : A → X₁} {i₂ : A → X₂} (hi₁ : Isometry i₁) (hi₂ : Isometry i₂) :
    Type (max u v) where
  /-- The underlying quotient class in `X₁ ⊕ X₂`. -/
  toQuot : Quot (GlueRel i₁ i₂)

namespace MetricGlue

section Basic
variable {X₁ : Type u} {X₂ : Type v} {A : Type w}
variable [PseudoEMetricSpace X₁] [PseudoEMetricSpace X₂] [PseudoEMetricSpace A]
variable {i₁ : A → X₁} {i₂ : A → X₂} (hi₁ : Isometry i₁) (hi₂ : Isometry i₂)

/-- Canonical inclusion $X_1 \to X_1 \cup_A X_2$. -/
def inl (x : X₁) : MetricGlue hi₁ hi₂ := ⟨Quot.mk _ (Sum.inl x)⟩

/-- Canonical inclusion $X_2 \to X_1 \cup_A X_2$. -/
def inr (y : X₂) : MetricGlue hi₁ hi₂ := ⟨Quot.mk _ (Sum.inr y)⟩

theorem inl_def (x : X₁) : inl hi₁ hi₂ x = ⟨Quot.mk _ (Sum.inl x)⟩ := by rfl

theorem inr_def (y : X₂) : inr hi₁ hi₂ y = ⟨Quot.mk _ (Sum.inr y)⟩ := by rfl

/-- Along the seam $A$, the two inclusions agree: `inl (i₁ a) = inr (i₂ a)`. -/
@[simp] theorem inl_map_eq_inr_map (a : A) : inl hi₁ hi₂ (i₁ a) = inr hi₁ hi₂ (i₂ a) :=
  MetricGlue.ext (Quot.sound (GlueRel.glue a))

/-- Induction principle for `PaperLib.Metric.MetricGlue`. -/
@[elab_as_elim] theorem ind {P : MetricGlue hi₁ hi₂ → Prop}
    (hl : ∀ x : X₁, P (inl hi₁ hi₂ x)) (hr : ∀ y : X₂, P (inr hi₁ hi₂ y))
    (p : MetricGlue hi₁ hi₂) : P p := by
  rcases p with ⟨q⟩
  exact Quot.ind (β := fun q ↦ P ⟨q⟩) (fun s ↦ s.rec hl hr) q

/-- Lifting a compatible pair of maps `X₁ → α`, `X₂ → α` to `MetricGlue`. -/
def lift {α : Sort*} (fl : X₁ → α) (fr : X₂ → α)
    (h : ∀ a : A, fl (i₁ a) = fr (i₂ a)) (p : MetricGlue hi₁ hi₂) : α :=
  Quot.lift (Sum.elim fl fr) (fun _ _ hr ↦ by rcases hr with ⟨a⟩; exact h a) p.toQuot

theorem lift_def {α : Sort*} (fl : X₁ → α) (fr : X₂ → α)
    (h : ∀ a : A, fl (i₁ a) = fr (i₂ a)) (p : MetricGlue hi₁ hi₂) :
    lift hi₁ hi₂ fl fr h p =
      Quot.lift (Sum.elim fl fr)
        (fun _ _ hr ↦ by rcases hr with ⟨a⟩; exact h a) p.toQuot := by
  rfl

@[simp, grind =] theorem lift_inl {α : Sort*} (fl : X₁ → α) (fr : X₂ → α)
    (h : ∀ a : A, fl (i₁ a) = fr (i₂ a)) (x : X₁) :
    lift hi₁ hi₂ fl fr h (inl hi₁ hi₂ x) = fl x := by rfl

@[simp, grind =] theorem lift_inr {α : Sort*} (fl : X₁ → α) (fr : X₂ → α)
    (h : ∀ a : A, fl (i₁ a) = fr (i₂ a)) (y : X₂) :
    lift hi₁ hi₂ fl fr h (inr hi₁ hi₂ y) = fr y := by rfl

/-- Swapping the two factors of a metric gluing as a bijection. -/
def swapEquiv : MetricGlue hi₁ hi₂ ≃ MetricGlue hi₂ hi₁ where
  toFun := lift hi₁ hi₂ (inr hi₂ hi₁) (inl hi₂ hi₁)
    fun a ↦ (inl_map_eq_inr_map hi₂ hi₁ a).symm
  invFun := lift hi₂ hi₁ (inr hi₁ hi₂) (inl hi₁ hi₂)
    fun a ↦ (inl_map_eq_inr_map hi₁ hi₂ a).symm
  left_inv p := by induction p using ind with | hl _ => rfl | hr _ => rfl
  right_inv p := by induction p using ind with | hl _ => rfl | hr _ => rfl

@[simp, grind =] theorem swapEquiv_inl (x : X₁) :
    swapEquiv hi₁ hi₂ (inl hi₁ hi₂ x) = inr hi₂ hi₁ x := by rfl

@[simp, grind =] theorem swapEquiv_inr (y : X₂) :
    swapEquiv hi₁ hi₂ (inr hi₁ hi₂ y) = inl hi₂ hi₁ y := by rfl

@[simp, grind =] theorem swapEquiv_symm :
    (swapEquiv hi₁ hi₂).symm = swapEquiv hi₂ hi₁ := by rfl

end Basic

section SeamDist
variable {X₁ : Type u} {X₂ : Type v} {A : Type w}
variable [PseudoMetricSpace X₁] [PseudoMetricSpace X₂] {i₁ : A → X₁} {i₂ : A → X₂}

/-- Cross-seam infimal distance $\inf_{a \in A} (d(x, i_1(a)) + d(i_2(a), y))$. -/
noncomputable def seamDist (i₁ : A → X₁) (i₂ : A → X₂) (x : X₁) (y : X₂) : ℝ :=
  sInf (range fun a : A ↦ dist x (i₁ a) + dist (i₂ a) y)

theorem seamDist_def (x : X₁) (y : X₂) :
    seamDist i₁ i₂ x y = sInf (range fun a : A ↦ dist x (i₁ a) + dist (i₂ a) y) := by rfl

private lemma bddBelow_seamDist (x : X₁) (y : X₂) :
    BddBelow (range fun a : A ↦ dist x (i₁ a) + dist (i₂ a) y) :=
  ⟨0, by rintro _ ⟨a, rfl⟩; exact add_nonneg dist_nonneg dist_nonneg⟩

/-- Cross-seam infimal distance is nonnegative. -/
theorem seamDist_nonneg (x : X₁) (y : X₂) : 0 ≤ seamDist i₁ i₂ x y :=
  Real.sInf_nonneg <| by rintro _ ⟨a, rfl⟩; exact add_nonneg dist_nonneg dist_nonneg

/-- Cross-seam distance is bounded above by every single-seam path length. -/
theorem seamDist_le (x : X₁) (y : X₂) (a : A) :
    seamDist i₁ i₂ x y ≤ dist x (i₁ a) + dist (i₂ a) y :=
  csInf_le (bddBelow_seamDist x y) ⟨a, rfl⟩

/-- Greatest-lower-bound rule for `seamDist` over a nonempty seam `A`. -/
theorem le_seamDist [Nonempty A] {x : X₁} {y : X₂} {r : ℝ}
    (h : ∀ a : A, r ≤ dist x (i₁ a) + dist (i₂ a) y) : r ≤ seamDist i₁ i₂ x y :=
  le_csInf (range_nonempty _) (by rintro _ ⟨a, rfl⟩; exact h a)

/-- Symmetry of cross-seam distance under swapping the two spaces. -/
theorem seamDist_comm (x : X₁) (y : X₂) : seamDist i₁ i₂ x y = seamDist i₂ i₁ y x := by
  simp only [seamDist_def]
  congr 1; ext r; simp only [mem_range]
  constructor <;> rintro ⟨a, rfl⟩ <;>
    exact ⟨a, by rw [add_comm, dist_comm y (i₂ a), dist_comm (i₁ a) x]⟩

private lemma seamDist_le_dist_add_seamDist [Nonempty A] (x x' : X₁) (y : X₂) :
    seamDist i₁ i₂ x y ≤ dist x x' + seamDist i₁ i₂ x' y := by
  linarith [le_seamDist (i₁ := i₁) (i₂ := i₂) (x := x') (y := y)
    (r := seamDist i₁ i₂ x y - dist x x') fun a ↦ by
      linarith [seamDist_le (i₁ := i₁) (i₂ := i₂) x y a, dist_triangle x x' (i₁ a)]]

end SeamDist

section PseudoMetric
variable {X₁ : Type u} {X₂ : Type v} {A : Type w}
variable [PseudoMetricSpace X₁] [PseudoMetricSpace X₂] [PseudoMetricSpace A]
variable {i₁ : A → X₁} {i₂ : A → X₂}

@[simp] theorem seamDist_map_left (hi₁ : Isometry i₁) (hi₂ : Isometry i₂)
    (a : A) (y : X₂) : seamDist i₁ i₂ (i₁ a) y = dist (i₂ a) y := by
  have : Nonempty A := ⟨a⟩
  refine le_antisymm (by simpa using seamDist_le (i₁ := i₁) (i₂ := i₂) (i₁ a) y a) ?_
  refine le_seamDist fun b ↦ ?_
  rw [hi₁.dist_eq a b, ← hi₂.dist_eq a b]
  exact dist_triangle _ _ _

@[simp] theorem seamDist_map_right (hi₁ : Isometry i₁) (hi₂ : Isometry i₂)
    (x : X₁) (a : A) : seamDist i₁ i₂ x (i₂ a) = dist x (i₁ a) := by
  rw [seamDist_comm, seamDist_map_left hi₂ hi₁, dist_comm]

private lemma dist_le_seamDist_add_seamDist [Nonempty A]
    (hi₁ : Isometry i₁) (hi₂ : Isometry i₂) (x x' : X₁) (y : X₂) :
    dist x x' ≤ seamDist i₁ i₂ x y + seamDist i₂ i₁ y x' := by
  rw [← seamDist_comm x' y]
  have h1 (a : A) : dist x x' - (dist x (i₁ a) + dist (i₂ a) y) ≤ seamDist i₁ i₂ x' y :=
    le_seamDist fun b ↦ by
      have ht1 := dist_triangle4 x (i₁ a) (i₁ b) x'
      rw [hi₁.dist_eq a b, ← hi₂.dist_eq a b, dist_comm (i₁ b) x'] at ht1
      linarith [dist_triangle_right (i₂ a) (i₂ b) y]
  linarith [le_seamDist (i₁ := i₁) (i₂ := i₂) (x := x) (y := y)
    (r := dist x x' - seamDist i₁ i₂ x' y) (fun a ↦ by linarith [h1 a])]

/-- Explicit distance function on `PaperLib.Metric.MetricGlue hi₁ hi₂`. -/
noncomputable def glueDist (hi₁ : Isometry i₁) (hi₂ : Isometry i₂) :
    MetricGlue hi₁ hi₂ → MetricGlue hi₁ hi₂ → ℝ :=
  lift hi₁ hi₂
    (fun x ↦ lift hi₁ hi₂ (fun x' ↦ dist x x') (fun y' ↦ seamDist i₁ i₂ x y')
      (fun a ↦ (seamDist_map_right hi₁ hi₂ x a).symm))
    (fun y ↦ lift hi₁ hi₂ (fun x' ↦ seamDist i₁ i₂ x' y) (fun y' ↦ dist y y')
      (fun a ↦ by rw [seamDist_map_left hi₁ hi₂, dist_comm]))
    (fun a ↦ funext fun q ↦ by
      induction q using ind with
      | hl _ => simp [seamDist_map_right hi₁ hi₂, dist_comm]
      | hr _ => simp [seamDist_map_left hi₁ hi₂])

@[simp, grind =] theorem glueDist_inl_inl (hi₁ : Isometry i₁) (hi₂ : Isometry i₂)
    (x x' : X₁) :
    glueDist hi₁ hi₂ (inl hi₁ hi₂ x) (inl hi₁ hi₂ x') = dist x x' := by rfl

@[simp, grind =] theorem glueDist_inr_inr (hi₁ : Isometry i₁) (hi₂ : Isometry i₂)
    (y y' : X₂) :
    glueDist hi₁ hi₂ (inr hi₁ hi₂ y) (inr hi₁ hi₂ y') = dist y y' := by rfl

@[simp, grind =] theorem glueDist_inl_inr (hi₁ : Isometry i₁) (hi₂ : Isometry i₂)
    (x : X₁) (y : X₂) :
    glueDist hi₁ hi₂ (inl hi₁ hi₂ x) (inr hi₁ hi₂ y) = seamDist i₁ i₂ x y := by rfl

@[simp, grind =] theorem glueDist_inr_inl (hi₁ : Isometry i₁) (hi₂ : Isometry i₂)
    (y : X₂) (x : X₁) :
    glueDist hi₁ hi₂ (inr hi₁ hi₂ y) (inl hi₁ hi₂ x) = seamDist i₁ i₂ x y := by rfl

private lemma glueDist_triangle_left [Nonempty A] (hi₁ : Isometry i₁) (hi₂ : Isometry i₂)
    (x : X₁) (q r : MetricGlue hi₁ hi₂) :
    glueDist hi₁ hi₂ (inl hi₁ hi₂ x) r ≤
      glueDist hi₁ hi₂ (inl hi₁ hi₂ x) q + glueDist hi₁ hi₂ q r := by
  induction q using ind with
  | hl x' => induction r using ind with
    | hl x'' => exact dist_triangle x x' x''
    | hr y'' => exact seamDist_le_dist_add_seamDist x x' y''
  | hr y' => induction r using ind with
    | hl x'' =>
      simpa only [glueDist_inl_inl, glueDist_inl_inr, glueDist_inr_inl,
        seamDist_comm y' x''] using dist_le_seamDist_add_seamDist hi₁ hi₂ x x'' y'
    | hr y'' =>
      have h := seamDist_le_dist_add_seamDist (i₁ := i₂) (i₂ := i₁) y'' y' x
      rw [← seamDist_comm x y'', ← seamDist_comm x y', dist_comm y'' y'] at h
      change seamDist i₁ i₂ x y'' ≤ seamDist i₁ i₂ x y' + dist y' y''
      linarith

private lemma glueDist_swap (hi₁ : Isometry i₁) (hi₂ : Isometry i₂)
    (p q : MetricGlue hi₁ hi₂) :
    glueDist hi₂ hi₁ (swapEquiv hi₁ hi₂ p) (swapEquiv hi₁ hi₂ q) =
      glueDist hi₁ hi₂ p q := by
  induction p using ind with
  | hl x => induction q using ind with
    | hl _ => rfl
    | hr y => exact (seamDist_comm x y).symm
  | hr y => induction q using ind with
    | hl x => exact (seamDist_comm x y).symm
    | hr _ => rfl

/-- The glued pseudometric space structure on `PaperLib.Metric.MetricGlue hi₁ hi₂`. -/
noncomputable instance instPseudoMetricSpace [Nonempty A]
    (hi₁ : Isometry i₁) (hi₂ : Isometry i₂) :
    PseudoMetricSpace (MetricGlue hi₁ hi₂) where
  dist := glueDist hi₁ hi₂
  dist_self p := by
    induction p using ind with | hl x => exact dist_self x | hr y => exact dist_self y
  dist_comm p q := by
    induction p using ind with
    | hl x => induction q using ind with | hl x' => exact dist_comm x x' | hr _ => rfl
    | hr y => induction q using ind with | hl _ => rfl | hr y' => exact dist_comm y y'
  dist_triangle p q r := by
    induction p using ind with
    | hl x => exact glueDist_triangle_left hi₁ hi₂ x q r
    | hr y =>
      rw [← glueDist_swap hi₁ hi₂ (inr hi₁ hi₂ y) r,
        ← glueDist_swap hi₁ hi₂ (inr hi₁ hi₂ y) q, ← glueDist_swap hi₁ hi₂ q r]
      exact glueDist_triangle_left hi₂ hi₁ y _ _

theorem glueDist_eq_dist [Nonempty A] (hi₁ : Isometry i₁) (hi₂ : Isometry i₂)
    (p q : MetricGlue hi₁ hi₂) : glueDist hi₁ hi₂ p q = dist p q := by rfl

@[simp, grind =] theorem dist_inl_inl [Nonempty A] (hi₁ : Isometry i₁) (hi₂ : Isometry i₂)
    (x x' : X₁) : dist (inl hi₁ hi₂ x) (inl hi₁ hi₂ x') = dist x x' := by rfl

@[simp, grind =] theorem dist_inr_inr [Nonempty A] (hi₁ : Isometry i₁) (hi₂ : Isometry i₂)
    (y y' : X₂) : dist (inr hi₁ hi₂ y) (inr hi₁ hi₂ y') = dist y y' := by rfl

@[simp, grind =] theorem dist_inl_inr [Nonempty A] (hi₁ : Isometry i₁) (hi₂ : Isometry i₂)
    (x : X₁) (y : X₂) :
    dist (inl hi₁ hi₂ x) (inr hi₁ hi₂ y) = seamDist i₁ i₂ x y := by rfl

@[simp, grind =] theorem dist_inr_inl [Nonempty A] (hi₁ : Isometry i₁) (hi₂ : Isometry i₂)
    (y : X₂) (x : X₁) :
    dist (inr hi₁ hi₂ y) (inl hi₁ hi₂ x) = seamDist i₁ i₂ x y := by rfl

/-- The inclusion `inl : X₁ → MetricGlue hi₁ hi₂` is an isometry. -/
theorem isometry_inl [Nonempty A] (hi₁ : Isometry i₁) (hi₂ : Isometry i₂) :
    Isometry (inl hi₁ hi₂) := Isometry.of_dist_eq fun _ _ ↦ by rfl

/-- The inclusion `inr : X₂ → MetricGlue hi₁ hi₂` is an isometry. -/
theorem isometry_inr [Nonempty A] (hi₁ : Isometry i₁) (hi₂ : Isometry i₂) :
    Isometry (inr hi₁ hi₂) := Isometry.of_dist_eq fun _ _ ↦ by rfl

/-- Swapping the two glued spaces is an `IsometryEquiv`. -/
def swapIsometryEquiv [Nonempty A] (hi₁ : Isometry i₁) (hi₂ : Isometry i₂) :
    MetricGlue hi₁ hi₂ ≃ᵢ MetricGlue hi₂ hi₁ where
  toEquiv := swapEquiv hi₁ hi₂
  isometry_toFun := Isometry.of_dist_eq (glueDist_swap hi₁ hi₂)

@[simp, grind =] theorem swapIsometryEquiv_inl [Nonempty A] (hi₁ : Isometry i₁)
    (hi₂ : Isometry i₂) (x : X₁) :
    swapIsometryEquiv hi₁ hi₂ (inl hi₁ hi₂ x) = inr hi₂ hi₁ x := by rfl

@[simp, grind =] theorem swapIsometryEquiv_inr [Nonempty A] (hi₁ : Isometry i₁)
    (hi₂ : Isometry i₂) (y : X₂) :
    swapIsometryEquiv hi₁ hi₂ (inr hi₁ hi₂ y) = inl hi₂ hi₁ y := by rfl

@[simp, grind =] theorem swapIsometryEquiv_symm [Nonempty A] (hi₁ : Isometry i₁)
    (hi₂ : Isometry i₂) :
    (swapIsometryEquiv hi₁ hi₂).symm = swapIsometryEquiv hi₂ hi₁ := by rfl

/-- Gluing two geodesic spaces yields a geodesic space whenever every cross-seam pair admits a
seam minimizer. -/
theorem isGeodesicSpace_of_exists_minimizer [Nonempty A]
    [IsGeodesicSpace X₁] [IsGeodesicSpace X₂]
    (hi₁ : Isometry i₁) (hi₂ : Isometry i₂)
    (hmin : ∀ x : X₁, ∀ y : X₂,
      ∃ a : A, dist x (i₁ a) + dist (i₂ a) y = seamDist i₁ i₂ x y) :
    IsGeodesicSpace (MetricGlue hi₁ hi₂) := by
  have cross (x : X₁) (y : X₂) : ∃ γ : ℝ → MetricGlue hi₁ hi₂,
      IsGeodesicSegment γ (inl hi₁ hi₂ x) (inr hi₁ hi₂ y) := by
    obtain ⟨a, ha⟩ := hmin x y
    obtain ⟨γ₁, hγ₁⟩ := _root_.TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x (i₁ a)
    obtain ⟨γ₂, hγ₂⟩ := _root_.TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (i₂ a) y
    have h2 : IsGeodesicSegment (inr hi₁ hi₂ ∘ γ₂)
        (inl hi₁ hi₂ (i₁ a)) (inr hi₁ hi₂ y) := by
      rw [inl_map_eq_inr_map hi₁ hi₂ a]
      exact hγ₂.comp_isometry (isometry_inr hi₁ hi₂)
    exact (IsGeodesicSegment.exists_concat
      (hγ₁.comp_isometry (isometry_inl hi₁ hi₂)) h2 <| by
      rw [dist_inl_inl, inl_map_eq_inr_map hi₁ hi₂ a, dist_inr_inr, dist_inl_inr, ha]).imp
      fun _ h ↦ h.1
  refine ⟨fun p q ↦ ?_⟩
  induction p using ind with
  | hl x => induction q using ind with
    | hl x' =>
      obtain ⟨γ, hγ⟩ := _root_.TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x x'
      exact ⟨inl hi₁ hi₂ ∘ γ, hγ.comp_isometry (isometry_inl hi₁ hi₂)⟩
    | hr y => exact cross x y
  | hr y => induction q using ind with
    | hl x =>
      obtain ⟨γ, hγ⟩ := cross x y
      exact ⟨_, hγ.reverse⟩
    | hr y' =>
      obtain ⟨γ, hγ⟩ := _root_.TauCeti.IsGeodesicSpace.exists_isGeodesicSegment y y'
      exact ⟨inr hi₁ hi₂ ∘ γ, hγ.comp_isometry (isometry_inr hi₁ hi₂)⟩

end PseudoMetric

section MetricAndProper
variable {X₁ : Type u} {X₂ : Type v} {A : Type w}
variable [MetricSpace X₁] [MetricSpace X₂] [MetricSpace A]
variable {i₁ : A → X₁} {i₂ : A → X₂}

private lemma exists_of_seamDist_eq_zero [CompleteSpace A] [Nonempty A]
    (hi₁ : Isometry i₁) (hi₂ : Isometry i₂) {x : X₁} {y : X₂}
    (h : seamDist i₁ i₂ x y = 0) : ∃ a : A, i₁ a = x ∧ i₂ a = y := by
  have hch (n : ℕ) : ∃ a : A, dist x (i₁ a) + dist (i₂ a) y < 1 / (n + 1 : ℝ) := by
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := (csInf_lt_iff (bddBelow_seamDist x y) (range_nonempty _)).1
      (by rw [h]; positivity : seamDist i₁ i₂ x y < 1 / (n + 1 : ℝ))
    exact ⟨a, ha⟩
  choose u hu using hch
  have hcauchy : CauchySeq u := _root_.Metric.cauchySeq_iff.2 fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    have hinv (n : ℕ) (hn : N ≤ n) : 1 / (n + 1 : ℝ) < ε / 2 := by
      have : (N : ℝ) ≤ n := Nat.cast_le.2 hn
      rw [div_lt_iff₀ hε] at hN
      rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < n + 1) two_pos]
      nlinarith
    rw [← hi₁.dist_eq (u j) (u k)]
    linarith [dist_triangle_left (i₁ (u j)) (i₁ (u k)) x, hu j, hu k, hinv j hj, hinv k hk,
      dist_nonneg (x := i₂ (u j)) (y := y), dist_nonneg (x := i₂ (u k)) (y := y)]
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlim : Tendsto (fun n ↦ dist x (i₁ (u n)) + dist (i₂ (u n)) y) atTop
      (𝓝 (dist x (i₁ a) + dist (i₂ a) y)) :=
    ((continuous_const.dist hi₁.continuous).tendsto a |>.comp ha).add
      ((hi₂.continuous.dist continuous_const).tendsto a |>.comp ha)
  have := le_of_tendsto_of_tendsto hlim tendsto_one_div_add_atTop_nhds_zero_nat
    (Eventually.of_forall fun n ↦ (hu n).le)
  have hd1 := dist_nonneg (x := x) (y := i₁ a)
  have hd2 := dist_nonneg (x := i₂ a) (y := y)
  exact ⟨a, (dist_eq_zero.1 (by linarith)).symm, dist_eq_zero.1 (by linarith)⟩

/-- When $A$ is complete and nonempty, `PaperLib.Metric.MetricGlue hi₁ hi₂` is a metric space. -/
noncomputable instance instMetricSpace [CompleteSpace A] [Nonempty A]
    (hi₁ : Isometry i₁) (hi₂ : Isometry i₂) : MetricSpace (MetricGlue hi₁ hi₂) :=
  { instPseudoMetricSpace hi₁ hi₂ with
    eq_of_dist_eq_zero := fun {p q} h ↦ by
      induction p using ind with
      | hl x => induction q using ind with
        | hl _ => exact congrArg (inl hi₁ hi₂) (dist_eq_zero.1 h)
        | hr _ =>
          obtain ⟨a, rfl, rfl⟩ := exists_of_seamDist_eq_zero hi₁ hi₂ h
          exact inl_map_eq_inr_map hi₁ hi₂ a
      | hr y => induction q using ind with
        | hl _ =>
          obtain ⟨a, rfl, rfl⟩ := exists_of_seamDist_eq_zero hi₁ hi₂ h
          exact (inl_map_eq_inr_map hi₁ hi₂ a).symm
        | hr _ => exact congrArg (inr hi₁ hi₂) (dist_eq_zero.1 h) }

/-- Characterization of equality between `inl x` and `inr y` in `MetricGlue`. -/
theorem inl_eq_inr_iff [CompleteSpace A] [Nonempty A]
    (hi₁ : Isometry i₁) (hi₂ : Isometry i₂) (x : X₁) (y : X₂) :
    inl hi₁ hi₂ x = inr hi₁ hi₂ y ↔ ∃ a : A, i₁ a = x ∧ i₂ a = y :=
  ⟨fun h ↦ exists_of_seamDist_eq_zero hi₁ hi₂
      (by rw [← dist_inl_inr hi₁ hi₂ x y, h, dist_self]),
    fun ⟨a, h₁, h₂⟩ ↦ by
      rw [← h₁, ← h₂]
      exact inl_map_eq_inr_map hi₁ hi₂ a⟩

/-- Gluing two proper metric spaces along a nonempty seam yields a proper metric space. -/
instance instProperSpace [ProperSpace X₁] [ProperSpace X₂] [Nonempty A]
    (hi₁ : Isometry i₁) (hi₂ : Isometry i₂) : ProperSpace (MetricGlue hi₁ hi₂) where
  isCompact_closedBall p r := by
    obtain ⟨a₀⟩ := ‹Nonempty A›
    set R := max r 0 + dist p (inl hi₁ hi₂ (i₁ a₀))
    have hc₁ := (isCompact_closedBall (i₁ a₀) R).image (isometry_inl hi₁ hi₂).continuous
    have hc₂ := (isCompact_closedBall (i₂ a₀) R).image (isometry_inr hi₁ hi₂).continuous
    refine (hc₁.union hc₂).of_isClosed_subset _root_.Metric.isClosed_closedBall fun q hq ↦ ?_
    rw [_root_.Metric.mem_closedBall] at hq
    induction q using ind with
    | hl x =>
      refine Or.inl ⟨x, ?_, rfl⟩
      rw [_root_.Metric.mem_closedBall, ← dist_inl_inl hi₁ hi₂]
      linarith [dist_triangle (inl hi₁ hi₂ x) p (inl hi₁ hi₂ (i₁ a₀)), le_max_left r 0]
    | hr y =>
      refine Or.inr ⟨y, ?_, rfl⟩
      rw [_root_.Metric.mem_closedBall, ← dist_inr_inr hi₁ hi₂, ← inl_map_eq_inr_map hi₁ hi₂ a₀]
      linarith [dist_triangle (inr hi₁ hi₂ y) p (inl hi₁ hi₂ (i₁ a₀)), le_max_left r 0]

/-- Existence of a seam minimizer when the seam $A$ is proper. -/
theorem exists_seamMinimizer_of_properSpace [ProperSpace A] [Nonempty A]
    (hi₁ : Isometry i₁) (hi₂ : Isometry i₂) (x : X₁) (y : X₂) :
    ∃ a : A, dist x (i₁ a) + dist (i₂ a) y = seamDist i₁ i₂ x y := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  set f : A → ℝ := fun a ↦ dist x (i₁ a) + dist (i₂ a) y
  set rad := f a₀ + dist x (i₁ a₀)
  have hf : Continuous f :=
    (continuous_const.dist hi₁.continuous).add (hi₂.continuous.dist continuous_const)
  have ha0 : a₀ ∈ _root_.Metric.closedBall a₀ rad :=
    _root_.Metric.mem_closedBall_self (by positivity)
  obtain ⟨a, _, hm⟩ :=
    (isCompact_closedBall a₀ rad).exists_isMinOn ⟨a₀, ha0⟩ hf.continuousOn
  refine ⟨a, le_antisymm (le_seamDist fun b ↦ ?_) (seamDist_le x y a)⟩
  by_cases hfb : f b ≤ f a₀
  · refine hm ?_
    rw [_root_.Metric.mem_closedBall, ← hi₁.dist_eq b a₀]
    linarith [dist_triangle_left (i₁ b) (i₁ a₀) x, dist_nonneg (x := i₂ b) (y := y)]
  · exact (hm ha0).trans (le_of_not_ge hfb)

/-- Gluing two geodesic metric spaces along a nonempty proper seam yields a geodesic space. -/
theorem isGeodesicSpace_of_properSpace [ProperSpace A] [Nonempty A]
    [IsGeodesicSpace X₁] [IsGeodesicSpace X₂]
    (hi₁ : Isometry i₁) (hi₂ : Isometry i₂) :
    IsGeodesicSpace (MetricGlue hi₁ hi₂) :=
  isGeodesicSpace_of_exists_minimizer hi₁ hi₂ (exists_seamMinimizer_of_properSpace hi₁ hi₂)

/-- Existence of a seam minimizer when $X_1, X_2$ are $\mathrm{CAT}(0)$, $A$ is nonempty and
complete, and `Set.range i₁` is geodesically convex. -/
theorem exists_seamMinimizer_of_isCATZeroSpace [CompleteSpace A] [Nonempty A]
    [IsCATZeroSpace X₁] [IsCATZeroSpace X₂]
    (hi₁ : Isometry i₁) (hi₂ : Isometry i₂)
    (hconv₁ : IsGeodesicallyConvex (range i₁)) (x : X₁) (y : X₂) :
    ∃ a : A, dist x (i₁ a) + dist (i₂ a) y = seamDist i₁ i₂ x y := by
  have : IsCATZeroSpace A := IsCATZeroSpace.of_isometry_isGeodesicallyConvex hi₁ hconv₁
  obtain ⟨a₀⟩ := ‹Nonempty A›
  set f : A → ℝ := fun a ↦ dist x (i₁ a) + dist (i₂ a) y
  set m := seamDist i₁ i₂ x y
  let C : ℕ → Set A := fun n ↦ {a : A | f a ≤ m + 1 / (n + 1 : ℝ)}
  have hf : Continuous f :=
    (continuous_const.dist hi₁.continuous).add (hi₂.continuous.dist continuous_const)
  have hanti : Antitone C := fun j k hjk a (ha : f a ≤ _) ↦ le_trans ha <| add_le_add le_rfl
    (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < j + 1)
      (add_le_add (Nat.cast_le.2 hjk) le_rfl))
  have hne (n : ℕ) : (C n).Nonempty := by
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := (csInf_lt_iff (bddBelow_seamDist x y) (range_nonempty _)).1
      (lt_add_of_pos_right m (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ)))
    exact ⟨a, ha.le⟩
  have hbdd : Bornology.IsBounded (C 0) :=
    (_root_.Metric.isBounded_closedBall (x := a₀) (r := m + 1 + dist x (i₁ a₀))).subset
      fun a (ha : f a ≤ _) ↦ by
        rw [_root_.Metric.mem_closedBall, ← hi₁.dist_eq a a₀]
        norm_num at ha
        linarith [dist_triangle_left (i₁ a) (i₁ a₀) x, dist_nonneg (x := i₂ a) (y := y)]
  have hconv (n : ℕ) : IsGeodesicallyConvex (C n) := by
    rw [isGeodesicallyConvex_iff]
    intro γ a b hγ (ha : f a ≤ _) (hb : f b ≤ _) t ht
    have hd₁ : dist x (i₁ (γ t)) ≤ (1 - t) * dist x (i₁ a) + t * dist x (i₁ b) := by
      simpa only [Function.comp_apply] using
        (_root_.TauCeti.isGeodesicSegment_const x).dist_le_add (hγ.comp_isometry hi₁) ht
    have hd₂ : dist (i₂ (γ t)) y ≤ (1 - t) * dist (i₂ a) y + t * dist (i₂ b) y := by
      simpa only [Function.comp_apply] using
        (hγ.comp_isometry hi₂).dist_le_add (_root_.TauCeti.isGeodesicSegment_const y) ht
    change f (γ t) ≤ m + 1 / (n + 1 : ℝ)
    nlinarith [ht.1, sub_nonneg.2 ht.2]
  obtain ⟨a, ha⟩ := nonempty_iInter_of_antitone_isGeodesicallyConvex hanti hne
    (fun _ ↦ isClosed_le hf continuous_const) hbdd hconv
  refine ⟨a, le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (seamDist_le x y a)⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have hmem : f a ≤ m + 1 / (n + 1 : ℝ) := mem_iInter.1 ha n
  rw [div_lt_iff₀ hε] at hn
  have : (1 : ℝ) / (n + 1 : ℝ) ≤ ε := by rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

/-- Gluing two $\mathrm{CAT}(0)$ metric spaces along a nonempty complete geodesically convex seam
yields a geodesic space. -/
theorem isGeodesicSpace [CompleteSpace A] [Nonempty A]
    [IsCATZeroSpace X₁] [IsCATZeroSpace X₂]
    (hi₁ : Isometry i₁) (hi₂ : Isometry i₂) (hconv₁ : IsGeodesicallyConvex (range i₁)) :
    IsGeodesicSpace (MetricGlue hi₁ hi₂) :=
  isGeodesicSpace_of_exists_minimizer hi₁ hi₂
    (exists_seamMinimizer_of_isCATZeroSpace hi₁ hi₂ hconv₁)

end MetricAndProper
end MetricGlue
end Metric

end PaperLib
