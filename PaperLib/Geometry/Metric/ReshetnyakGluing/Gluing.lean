module

public import PaperLib.Geometry.Metric.ReshetnyakGluing.MetricGlue
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Reshetnyak's Gluing Theorem and Euclidean Comparison Triangles

Elementary proof of Reshetnyak's gluing theorem for $\mathrm{CAT}(0)$ metric spaces, equivalence
with Euclidean comparison-triangle characterizations, and nontrivial positive and negative
witnesses over `PaperLib.Geometry.Metric.ReshetnyakGluing.MetricGlue`:

- Elementary quadratic proof of Reshetnyak's gluing theorem
  (`PaperLib.Metric.MetricGlue.isCATZeroSpace`) without Alexandrov angles or trigonometry.
- Existence of planar Euclidean comparison triangles
  (`PaperLib.Metric.exists_euclideanComparisonTriangle`) and equivalence between Bruhat–Tits
  $\mathrm{CAT}(0)$ spaces and the Euclidean comparison-triangle condition in both `[0, 1]`
  (`PaperLib.Metric.isCATZeroSpace_iff_comparisonTriangle`) and arclength
  (`PaperLib.Metric.isCATZeroSpace_iff_comparisonTriangle_arclength`) parametrizations.
- Positive witnesses (`PaperLib.Metric.MetricGlue.isCATZeroSpace_unitSquare`,
  `PaperLib.Metric.MetricGlue.isCATZeroSpace_realGlueIcc`) and a sharpness counterexample showing
  that dropping geodesic convexity of the seam destroys the $\mathrm{CAT}(0)$ property
  (`PaperLib.Metric.MetricGlue.not_isCATZeroSpace_circleGlue`).

## Main definitions

No new definitions are introduced in this module; see
`PaperLib.Geometry.Metric.ReshetnyakGluing.MetricGlue` for `PaperLib.Metric.MetricGlue`.

## Main results

- `PaperLib.Metric.MetricGlue.isCATZeroSpace`: Reshetnyak's gluing theorem.
- `PaperLib.Metric.exists_euclideanComparisonTriangle`: existence of Euclidean comparison
  triangles in `EuclideanSpace ℝ (Fin 2)`.
- `PaperLib.Metric.isCATZeroSpace_iff_comparisonTriangle`,
  `PaperLib.Metric.isCATZeroSpace_iff_comparisonTriangle_arclength`: Euclidean comparison-triangle
  characterizations of $\mathrm{CAT}(0)$ spaces.
- `PaperLib.Metric.MetricGlue.isCATZeroSpace_unitSquare`,
  `PaperLib.Metric.MetricGlue.isCATZeroSpace_realGlueIcc`,
  `PaperLib.Metric.MetricGlue.not_isCATZeroSpace_circleGlue`: positive and negative witnesses.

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
open scoped RealInnerProductSpace

namespace PaperLib.Metric

open _root_.Metric (IsGeodesicallyConvex isGeodesicallyConvex_iff)
open _root_.TauCeti (IsGeodesicSegment IsGeodesicSpace IsCATZeroSpace
  isCATZeroSpace_iff_dist_sq_le)
open scoped PaperLib.Metric PaperLib.WithLp

/-! ### Private algebraic identities for Reshetnyak's gluing theorem -/

private lemma le_of_forall_Ioo_one_sub_mul_le {a c : ℝ} (ha : 0 ≤ a)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, (1 - t) * a ≤ c) : a ≤ c := by
  by_contra! hlt
  rcases ha.eq_or_lt with rfl | hapos
  · linarith [h (1 / 2) ⟨by norm_num, by norm_num⟩]
  set t := min (1 / 2) ((a - c) / (2 * a))
  have htm : t * a ≤ (a - c) / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) ha).trans_eq (by field_simp)
  linarith [h t ⟨lt_min (by norm_num) (div_pos (sub_pos.2 hlt) (by positivity)),
    (min_le_left _ _).trans_lt (by norm_num)⟩]

private lemma weighted_sq_add_le {P Q w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    (P + Q) ^ 2 ≤ P ^ 2 / w + Q ^ 2 / (1 - w) := by
  have h1w : 0 < 1 - w := sub_pos.2 hw1
  have : P ^ 2 / w + Q ^ 2 / (1 - w) - (P + Q) ^ 2 =
      ((1 - w) * P - w * Q) ^ 2 / (w * (1 - w)) := by field_simp; ring
  linarith [div_nonneg (sq_nonneg ((1 - w) * P - w * Q)) (mul_pos hw0 h1w).le]

private lemma weighted_sq_add3_le {P Q R w₁ w₂ w₃ : ℝ}
    (h₁ : 0 < w₁) (h₂ : 0 < w₂) (h₃ : 0 < w₃) (hsum : w₁ + w₂ + w₃ = 1) :
    (P + Q + R) ^ 2 ≤ P ^ 2 / w₁ + Q ^ 2 / w₂ + R ^ 2 / w₃ := by
  have h23 : 0 < w₂ + w₃ := add_pos h₂ h₃
  have h1 := weighted_sq_add_le (P := P) (Q := Q + R) h₁ (by linarith)
  have h2 := weighted_sq_add_le (P := Q) (Q := R) (div_pos h₂ h23)
    ((div_lt_one h23).2 (by linarith))
  rw [show 1 - w₁ = w₂ + w₃ by linarith] at h1
  rw [show 1 - w₂ / (w₂ + w₃) = w₃ / (w₂ + w₃) by field_simp; ring] at h2
  have : (Q + R) ^ 2 / (w₂ + w₃) ≤ Q ^ 2 / w₂ + R ^ 2 / w₃ :=
    (div_le_div_of_nonneg_right h2 h23.le).trans_eq (by field_simp)
  linarith [show (P + (Q + R)) ^ 2 = (P + Q + R) ^ 2 by ring]

private lemma subdivision_right_le {a b u₁ u₂ c₁ c₂ w z : ℝ}
    (hb : 0 < b) (hL : 0 < a + b) (hu₂ : 0 ≤ u₂) (hu : u₁ + u₂ = b)
    (hw : w ≤ (b / (a + b)) * c₁ + (a / (a + b)) * c₂ - a * b)
    (hz : z ≤ (u₂ / b) * w + (u₁ / b) * c₂ - u₁ * u₂) :
    z ≤ (u₂ / (a + b)) * c₁ + ((a + u₁) / (a + b)) * c₂ - (a + u₁) * u₂ := by
  have := mul_le_mul_of_nonneg_left hw (div_nonneg hu₂ hb.le)
  have : (u₂ / b) * ((b / (a + b)) * c₁ + (a / (a + b)) * c₂ - a * b) +
      (u₁ / b) * c₂ - u₁ * u₂ =
      (u₂ / (a + b)) * c₁ + ((a + u₁) / (a + b)) * c₂ - (a + u₁) * u₂ := by
    rw [← hu] at hb hL ⊢; field_simp; ring
  linarith

private lemma subdivision_left_le {a b u₁ u₂ c₁ c₂ w z : ℝ}
    (ha : 0 < a) (hL : 0 < a + b) (hu₁ : 0 ≤ u₁) (hu : u₁ + u₂ = a)
    (hw : w ≤ (b / (a + b)) * c₁ + (a / (a + b)) * c₂ - a * b)
    (hz : z ≤ (u₂ / a) * c₁ + (u₁ / a) * w - u₁ * u₂) :
    z ≤ ((u₂ + b) / (a + b)) * c₁ + (u₁ / (a + b)) * c₂ - u₁ * (u₂ + b) := by
  have := mul_le_mul_of_nonneg_left hw (div_nonneg hu₁ ha.le)
  have : (u₂ / a) * c₁ +
      (u₁ / a) * ((b / (a + b)) * c₁ + (a / (a + b)) * c₂ - a * b) - u₁ * u₂ =
      ((u₂ + b) / (a + b)) * c₁ + (u₁ / (a + b)) * c₂ - u₁ * (u₂ + b) := by
    rw [← hu] at ha hL ⊢; field_simp; ring
  linarith

private lemma cross_seam_alg {d₁ d₂ e₁ e₂ D dzx : ℝ}
    (hd1 : 0 < d₁) (hd2 : 0 < d₂) (he1 : 0 < e₁) (he2 : 0 < e₂) :
    let L := d₁ + d₂; let M := e₁ + e₂; let den := L * e₁ + d₁ * e₂
    let lam := L * e₁ / den; let s := d₁ * M / den
    ((1 - s) * dzx + s * e₁ ^ 2 - s * (1 - s) * D) / lam +
      ((1 - s) * d₁ ^ 2 + s * ((d₂ / L) * D + (d₁ / L) * e₂ ^ 2 - d₁ * d₂) -
        s * (1 - s) * D) / (1 - lam) = (d₂ / L) * dzx + (d₁ / L) * M ^ 2 - d₁ * d₂ := by
  intro L M den lam s
  have hL : L ≠ 0 := (add_pos hd1 hd2).ne'
  have hden : den ≠ 0 := by positivity
  rw [show 1 - lam = d₁ * e₂ / den by
      dsimp only [lam]; field_simp [hden]; dsimp only [den, L]; ring,
    show 1 - s = d₂ * e₁ / den by
      dsimp only [s]; field_simp [hden]; dsimp only [den, L, M]; ring]
  dsimp only [lam, s, M, L] at hL hden ⊢
  field_simp [hden, hL, hd1.ne', he1.ne', he2.ne']
  ring

private lemma same_side_e1_zero_alg {d₁ d₂ e₂ L t dab : ℝ}
    (hd1 : 0 < d₁) (hd2 : 0 < d₂) (ht0 : 0 < t) (ht1 : t < 1) :
    let D₁ := d₁ + d₂; let den := t * d₂ + (1 - t) * D₁
    let μ := d₂ / den; let s := μ * t
    ((1 - s) * d₂ ^ 2 + s * e₂ ^ 2 - s * (1 - s) * dab) / μ +
      ((1 - s) * ((1 - t) * d₁ ^ 2 + t * dab - t * (1 - t) * L ^ 2) +
        s * ((1 - t) * L) ^ 2 - s * (1 - s) * dab) / (1 - μ) =
      (1 - t) * D₁ ^ 2 + t * e₂ ^ 2 - t * (1 - t) * L ^ 2 := by
  intro D₁ den μ s
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  have hden : den ≠ 0 := by dsimp only [den, D₁]; positivity
  rw [show 1 - μ = (1 - t) * d₁ / den by
      dsimp only [μ]; field_simp [hden]; dsimp only [den, D₁]; ring,
    show 1 - s = (1 - t) * D₁ / den by
      dsimp only [s, μ]; field_simp [hden]; dsimp only [den, D₁]; ring]
  dsimp only [s, μ, D₁]
  field_simp [hden, hd1.ne', hd2.ne', h1t.ne']
  ring

private lemma same_side_alg {d₁ d₂ e₁ e₂ L t dab dax : ℝ}
    (hd1 : 0 < d₁) (hd2 : 0 < d₂) (he1 : 0 < e₁) (he2 : 0 < e₂)
    (ht0 : 0 < t) (ht1 : t < 1) :
    let D₁ := d₁ + d₂; let D₂ := e₁ + e₂
    let dlam := (1 - t) * D₁ * e₂ + t * D₂ * d₂; let dmu := t * d₂ + (1 - t) * D₁
    let lam := d₂ * e₂ / dlam; let s := t * D₂ * d₂ / dlam
    let mu := d₂ / dmu; let r := mu * t
    ((1 - s) * d₂ ^ 2 + s * e₂ ^ 2 - s * (1 - s) * dab) / lam +
      ((1 - s) * (r ^ 2 * dax) + s * ((1 - r) * dab + r * e₁ ^ 2 - r * (1 - r) * dax) -
        s * (1 - s) * dab) / (mu - lam) +
      ((1 - r) * ((1 - t) * d₁ ^ 2 + t * dax - t * (1 - t) * L ^ 2) +
        r * ((1 - t) * L) ^ 2 - r * (1 - r) * dax) / (1 - mu) =
      (1 - t) * D₁ ^ 2 + t * D₂ ^ 2 - t * (1 - t) * L ^ 2 := by
  intro D₁ D₂ dlam dmu lam s mu r
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  have hdlam : dlam ≠ 0 := by dsimp only [dlam, D₁, D₂]; positivity
  have hdmu : dmu ≠ 0 := by dsimp only [dmu, D₁]; positivity
  rw [show 1 - mu = (1 - t) * d₁ / dmu by
      dsimp only [mu]; field_simp [hdmu]; dsimp only [dmu, D₁]; ring,
    show mu - lam = t * e₁ * d₂ ^ 2 / (dmu * dlam) by
      dsimp only [mu, lam]; field_simp [hdmu, hdlam]; dsimp only [dmu, dlam, D₁, D₂]; ring,
    show 1 - s = (1 - t) * D₁ * e₂ / dlam by
      dsimp only [s]; field_simp [hdlam]; dsimp only [dlam]; ring,
    show 1 - r = (1 - t) * D₁ / dmu by
      dsimp only [r, mu]; field_simp [hdmu]; dsimp only [dmu, D₁]; ring]
  dsimp only [r, s, mu, lam, D₁, D₂]
  field_simp [hdlam, hdmu, hd1.ne', hd2.ne', he1.ne', he2.ne', ht0.ne', h1t.ne']
  ring

private lemma convex_sub_eq {u₁ u₂ L A B : ℝ} (hL : L ≠ 0) (h1t : 1 - u₁ / L = u₂ / L) :
    (u₂ / L) * A + (u₁ / L) * B - u₁ * u₂ =
      (1 - u₁ / L) * A + (u₁ / L) * B - (u₁ / L) * (1 - u₁ / L) * L ^ 2 := by
  rw [h1t]; field_simp [hL]

private lemma dist_sq_le_of_dist_add_dist_eq {X : Type*} [PseudoMetricSpace X]
    [IsCATZeroSpace X] {x m y : X} (hadd : dist x m + dist m y = dist x y)
    (hpos : 0 < dist x y) (z : X) :
    dist z m ^ 2 ≤ (dist m y / dist x y) * dist z x ^ 2 +
      (dist x m / dist x y) * dist z y ^ 2 - dist x m * dist m y := by
  obtain ⟨γ₁, hγ₁⟩ := _root_.TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x m
  obtain ⟨γ₂, hγ₂⟩ := _root_.TauCeti.IsGeodesicSpace.exists_isGeodesicSegment m y
  obtain ⟨γ, hγ, hgm⟩ := IsGeodesicSegment.exists_concat hγ₁ hγ₂ hadd
  set t := dist x m / dist x y
  have hcmp := hγ.dist_sq_le z (t := t) ⟨div_nonneg dist_nonneg hpos.le,
    (div_le_one hpos).2 (by linarith [dist_nonneg (x := m) (y := y)])⟩
  have hdist : dist z m = dist z (γ t) := le_antisymm (by linarith [dist_triangle z (γ t) m])
    (by have := dist_triangle z m (γ t); rw [dist_comm m (γ t)] at this; linarith)
  have h1 : 1 - t = dist m y / dist x y := by simp only [t]; field_simp; linarith
  rw [hdist]
  exact hcmp.trans_eq (convex_sub_eq hpos.ne' h1).symm

/-! ### Reshetnyak's Gluing Theorem -/

namespace MetricGlue

section Reshetnyak
universe u v w
variable {X₁ : Type u} {X₂ : Type v} {A : Type w}
variable [MetricSpace X₁] [MetricSpace X₂] [MetricSpace A]
variable {i₁ : A → X₁} {i₂ : A → X₂}
variable [CompleteSpace A] [Nonempty A]
variable [IsCATZeroSpace X₁] [IsCATZeroSpace X₂]

private lemma mem_range_inl_of_between (hi₁ : Isometry i₁) (hi₂ : Isometry i₂)
    (hconv₁ : IsGeodesicallyConvex (range i₁)) (hconv₂ : IsGeodesicallyConvex (range i₂))
    {x x' : X₁} {m : MetricGlue hi₁ hi₂}
    (hadd : dist (inl hi₁ hi₂ x) m + dist m (inl hi₁ hi₂ x') =
      dist (inl hi₁ hi₂ x) (inl hi₁ hi₂ x')) : ∃ w : X₁, m = inl hi₁ hi₂ w := by
  induction m using ind with
  | hl w => exact ⟨w, rfl⟩
  | hr y =>
    obtain ⟨a, ha⟩ := exists_seamMinimizer_of_isCATZeroSpace hi₁ hi₂ hconv₁ x y
    obtain ⟨b, hb⟩ := exists_seamMinimizer_of_isCATZeroSpace hi₁ hi₂ hconv₁ x' y
    simp only [dist_inl_inr, dist_inr_inl, dist_inl_inl] at hadd
    have htri1 := dist_triangle4 x (i₁ a) (i₁ b) x'
    rw [hi₁.dist_eq a b, ← hi₂.dist_eq a b, dist_comm (i₁ b) x'] at htri1
    have htri2 := dist_triangle (i₂ a) y (i₂ b)
    have heq : dist (i₂ a) y + dist y (i₂ b) = dist (i₂ a) (i₂ b) := by
      rw [dist_comm y (i₂ b)] at htri2 ⊢; linarith
    rcases (dist_nonneg (x := i₂ a) (y := i₂ b)).eq_or_lt with h0 | hpos
    · have hy : i₂ a = y := dist_eq_zero.1 (by
        linarith [dist_nonneg (x := i₂ a) (y := y), dist_nonneg (x := y) (y := i₂ b)])
      exact ⟨i₁ a, by rw [← hy, ← inl_map_eq_inr_map hi₁ hi₂ a]⟩
    · obtain ⟨γ₁, hγ₁⟩ := _root_.TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (i₂ a) y
      obtain ⟨γ₂, hγ₂⟩ := _root_.TauCeti.IsGeodesicSpace.exists_isGeodesicSegment y (i₂ b)
      obtain ⟨γ, hγ, hgm⟩ := IsGeodesicSegment.exists_concat hγ₁ hγ₂ heq
      obtain ⟨c, hc⟩ := isGeodesicallyConvex_iff.1 hconv₂ hγ ⟨a, rfl⟩ ⟨b, rfl⟩
        (dist (i₂ a) y / dist (i₂ a) (i₂ b)) ⟨div_nonneg dist_nonneg hpos.le,
          (div_le_one hpos).2 (by linarith [dist_nonneg (x := y) (y := i₂ b)])⟩
      rw [dist_eq_zero.1 hgm] at hc
      exact ⟨i₁ c, by rw [← hc, ← inl_map_eq_inr_map hi₁ hi₂ c]⟩

omit [CompleteSpace A] [Nonempty A] in
private lemma seam_inequality (hi₁ : Isometry i₁) (hi₂ : Isometry i₂)
    (hconv₁ : IsGeodesicallyConvex (range i₁)) {x : X₁} {y : X₂} {a : A}
    (ha : dist x (i₁ a) + dist (i₂ a) y = seamDist i₁ i₂ x y)
    (hd₁ : 0 < dist x (i₁ a)) (hd₂ : 0 < dist (i₂ a) y) (b : A) :
    dist a b ^ 2 ≤ (dist (i₂ a) y / (dist x (i₁ a) + dist (i₂ a) y)) * dist x (i₁ b) ^ 2 +
      (dist x (i₁ a) / (dist x (i₁ a) + dist (i₂ a) y)) * dist (i₂ b) y ^ 2 -
      dist x (i₁ a) * dist (i₂ a) y := by
  have : IsGeodesicSpace A :=
    IsGeodesicSpace.of_isometry_isGeodesicallyConvex hi₁ hconv₁
  obtain ⟨γ, hγ⟩ := _root_.TauCeti.IsGeodesicSpace.exists_isGeodesicSegment a b
  set d₁ := dist x (i₁ a)
  set d₂ := dist (i₂ a) y
  set L := d₁ + d₂
  have hL : 0 < L := add_pos hd₁ hd₂
  refine le_of_forall_Ioo_one_sub_mul_le (sq_nonneg _) fun t ht ↦ ?_
  have hmin : L ^ 2 ≤ (dist x (i₁ (γ t)) + dist (i₂ (γ t)) y) ^ 2 :=
    pow_le_pow_left₀ hL.le (ha.symm ▸ seamDist_le x y (γ t)) 2
  have hw0 : 0 < d₁ / L := div_pos hd₁ hL
  have hcs := weighted_sq_add_le (P := dist x (i₁ (γ t))) (Q := dist (i₂ (γ t)) y)
    hw0 ((div_lt_one hL).2 (by linarith))
  rw [show 1 - d₁ / L = d₂ / L by simp only [L]; field_simp; ring] at hcs
  have hγ₁ := (hγ.comp_isometry hi₁).dist_sq_le x ⟨ht.1.le, ht.2.le⟩
  have hγ₂ := (hγ.comp_isometry hi₂).dist_sq_le y ⟨ht.1.le, ht.2.le⟩
  simp only [Function.comp_apply, hi₁.dist_eq, hi₂.dist_eq] at hγ₁ hγ₂
  rw [dist_comm y (i₂ (γ t)), dist_comm y (i₂ a), dist_comm y (i₂ b)] at hγ₂
  have hcomb : L ^ 2 ≤
      ((1 - t) * d₁ ^ 2 + t * dist x (i₁ b) ^ 2 -
        t * (1 - t) * dist a b ^ 2) / (d₁ / L) +
      ((1 - t) * d₂ ^ 2 + t * dist (i₂ b) y ^ 2 -
        t * (1 - t) * dist a b ^ 2) / (d₂ / L) :=
    hmin.trans (hcs.trans (add_le_add (div_le_div_of_nonneg_right hγ₁ hw0.le)
      (div_le_div_of_nonneg_right hγ₂ (div_pos hd₂ hL).le)))
  have hid :
      ((1 - t) * d₁ ^ 2 + t * dist x (i₁ b) ^ 2 -
          t * (1 - t) * dist a b ^ 2) / (d₁ / L) +
        ((1 - t) * d₂ ^ 2 + t * dist (i₂ b) y ^ 2 -
          t * (1 - t) * dist a b ^ 2) / (d₂ / L) - L ^ 2 =
      t * (L ^ 2 / (d₁ * d₂)) * ((d₂ / L) * dist x (i₁ b) ^ 2 +
        (d₁ / L) * dist (i₂ b) y ^ 2 - d₁ * d₂ - (1 - t) * dist a b ^ 2) := by
    simp only [L]; field_simp [hL.ne', hd₁.ne', hd₂.ne']; ring
  linarith [nonneg_of_mul_nonneg_right (by linarith : 0 ≤ t * (L ^ 2 / (d₁ * d₂)) *
      ((d₂ / L) * dist x (i₁ b) ^ 2 + (d₁ / L) * dist (i₂ b) y ^ 2 -
        d₁ * d₂ - (1 - t) * dist a b ^ 2))
    (mul_pos ht.1 (div_pos (sq_pos_of_pos hL) (mul_pos hd₁ hd₂)))]

private lemma cross_seam_vertex_transfer (hi₁ : Isometry i₁) (hi₂ : Isometry i₂)
    (hconv₁ : IsGeodesicallyConvex (range i₁)) {x z : X₁} {y : X₂} {a : A}
    (ha : dist x (i₁ a) + dist (i₂ a) y = seamDist i₁ i₂ x y)
    (hL : 0 < dist x (i₁ a) + dist (i₂ a) y) :
    dist z (i₁ a) ^ 2 ≤ (dist (i₂ a) y / (dist x (i₁ a) + dist (i₂ a) y)) * dist z x ^ 2 +
      (dist x (i₁ a) / (dist x (i₁ a) + dist (i₂ a) y)) * seamDist i₁ i₂ z y ^ 2 -
      dist x (i₁ a) * dist (i₂ a) y := by
  set d₁ := dist x (i₁ a); set d₂ := dist (i₂ a) y; set L := d₁ + d₂
  rcases (dist_nonneg (x := x) (y := i₁ a)).eq_or_lt with hd1 | hd1
  · have hz : d₁ = 0 := hd1.symm
    rw [show d₂ / L = 1 by dsimp only [L]; rw [hz, zero_add, div_self (by linarith)],
      show d₁ / L = 0 by simp [hz], hz, dist_eq_zero.1 hd1.symm]
    ring_nf; exact le_rfl
  rcases (dist_nonneg (x := i₂ a) (y := y)).eq_or_lt with hd2 | hd2
  · have hz : d₂ = 0 := hd2.symm; have hd1p : 0 < d₁ := hd1
    rw [show d₂ / L = 0 by simp [hz],
      show d₁ / L = 1 by dsimp only [L]; rw [hz, add_zero, div_self hd1p.ne'],
      hz, ← dist_eq_zero.1 hd2.symm, seamDist_map_right hi₁ hi₂]
    ring_nf; exact le_rfl
  obtain ⟨b, hb⟩ := exists_seamMinimizer_of_isCATZeroSpace hi₁ hi₂ hconv₁ z y
  set e₁ := dist z (i₁ b); set e₂ := dist (i₂ b) y; set M := e₁ + e₂; rw [← hb]
  rcases (dist_nonneg (x := z) (y := i₁ b)).eq_or_lt with he1 | he1
  · dsimp only [M]
    rw [show e₁ = 0 from he1.symm, zero_add, dist_eq_zero.1 he1.symm,
      hi₁.dist_eq b a, dist_comm b a, dist_comm (i₁ b) x]
    exact seam_inequality hi₁ hi₂ hconv₁ ha hd1 hd2 b
  rcases (dist_nonneg (x := i₂ b) (y := y)).eq_or_lt with he2 | he2
  · have hyeq : i₂ b = y := dist_eq_zero.1 he2.symm
    have hL_eq : dist x (i₁ b) = L := by
      rw [← seamDist_map_right hi₁ hi₂ x b, hyeq, ← ha]
    have hab : dist (i₁ a) (i₁ b) = d₂ := by
      rw [hi₁.dist_eq a b, ← hi₂.dist_eq a b, hyeq]
    have hcmp := dist_sq_le_of_dist_add_dist_eq (x := x) (m := i₁ a) (y := i₁ b)
      (by linarith) (by linarith) z
    rw [hL_eq, hab] at hcmp; dsimp only [M]
    rw [show e₂ = 0 from he2.symm, add_zero]
    exact hcmp
  set den := L * e₁ + d₁ * e₂; have hden : 0 < den := by positivity
  set lam := L * e₁ / den; set s := d₁ * M / den
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam < 1 :=
    (div_lt_one hden).2 (by dsimp only [den]; linarith [mul_pos hd1 he2])
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 :=
    (div_lt_one hden).2 (by dsimp only [den, L, M]; nlinarith [mul_pos hd2 he1])
  obtain ⟨γ, hγ⟩ := _root_.TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x (i₁ b)
  have htri : dist z (i₁ a) ≤ dist z (γ s) + dist (i₁ a) (γ s) := by
    have := dist_triangle z (γ s) (i₁ a)
    rw [dist_comm (γ s) (i₁ a)] at this
    exact this
  have hcs := (pow_le_pow_left₀ dist_nonneg htri 2).trans
    (weighted_sq_add_le (P := dist z (γ s)) (Q := dist (i₁ a) (γ s)) hlam0 hlam1)
  have ha_u := hγ.dist_sq_le (i₁ a) ⟨hs0.le, hs1.le⟩
  rw [dist_comm (i₁ a) x, hi₁.dist_eq a b] at ha_u
  have ha_u' : dist (i₁ a) (γ s) ^ 2 ≤ (1 - s) * d₁ ^ 2 +
      s * ((d₂ / L) * dist x (i₁ b) ^ 2 + (d₁ / L) * e₂ ^ 2 - d₁ * d₂) -
      s * (1 - s) * dist x (i₁ b) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left (seam_inequality hi₁ hi₂ hconv₁ ha hd1 hd2 b) hs0.le]
  exact (hcs.trans <| add_le_add
    (div_le_div_of_nonneg_right (hγ.dist_sq_le z ⟨hs0.le, hs1.le⟩) hlam0.le)
    (div_le_div_of_nonneg_right ha_u' (sub_pos.2 hlam1).le)).trans_eq
    (cross_seam_alg (D := dist x (i₁ b) ^ 2) (dzx := dist z x ^ 2) hd1 hd2 he1 he2)

omit [CompleteSpace A] [Nonempty A] in
private lemma same_side_opposite_apex_e1_zero (hi₁ : Isometry i₁) (hi₂ : Isometry i₂)
    (hconv₁ : IsGeodesicallyConvex (range i₁)) {x w : X₁} {z : X₂} {a b : A}
    (hadd : dist x w + dist w (i₁ b) = dist x (i₁ b))
    (hu₁ : 0 < dist x w) (hu₂ : 0 < dist w (i₁ b))
    (hd₁ : 0 < dist x (i₁ a)) (hd₂ : 0 < dist (i₂ a) z) :
    seamDist i₁ i₂ w z ^ 2 ≤
      (dist w (i₁ b) / dist x (i₁ b)) * (dist x (i₁ a) + dist (i₂ a) z) ^ 2 +
      (dist x w / dist x (i₁ b)) * dist (i₂ b) z ^ 2 - dist x w * dist w (i₁ b) := by
  set u₁ := dist x w; set u₂ := dist w (i₁ b); set L := dist x (i₁ b)
  have hL : 0 < L := by linarith
  set t := u₁ / L; have ht0 : 0 < t := div_pos hu₁ hL
  have ht1 : t < 1 := (div_lt_one hL).2 (by linarith)
  have h1t : 1 - t = u₂ / L := by simp only [t]; field_simp; linarith
  set d₁ := dist x (i₁ a); set d₂ := dist (i₂ a) z
  set D₁ := d₁ + d₂; set e₂ := dist (i₂ b) z
  set den := t * d₂ + (1 - t) * D₁
  have hden : 0 < den := by dsimp only [den, D₁]; nlinarith [mul_pos (sub_pos.2 ht1) hd₁]
  set μ := d₂ / den; set s := μ * t; have hμ0 : 0 < μ := div_pos hd₂ hden
  have hμ1 : μ < 1 := (div_lt_one hden).2
    (by dsimp only [den, D₁]; nlinarith [mul_pos (sub_pos.2 ht1) hd₁])
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨(mul_pos hμ0 ht0).le, by nlinarith⟩
  have : IsGeodesicSpace A :=
    IsGeodesicSpace.of_isometry_isGeodesicallyConvex hi₁ hconv₁
  obtain ⟨γA, hγA⟩ := _root_.TauCeti.IsGeodesicSpace.exists_isGeodesicSegment a b
  have hcs := (pow_le_pow_left₀ (seamDist_nonneg w z)
    (by rw [add_comm]; exact seamDist_le w z (γA s)) 2).trans
    (weighted_sq_add_le (P := dist (i₂ (γA s)) z) (Q := dist w (i₁ (γA s))) hμ0 hμ1)
  have h1 := (hγA.comp_isometry hi₂).dist_sq_le z hsI
  simp only [Function.comp_apply, hi₂.dist_eq] at h1
  rw [dist_comm z (i₂ (γA s)), dist_comm z (i₂ a), dist_comm z (i₂ b)] at h1
  have h2 := (hγA.comp_isometry hi₁).dist_sq_le w hsI
  simp only [Function.comp_apply, hi₁.dist_eq] at h2
  have hwa := dist_sq_le_of_dist_add_dist_eq hadd hL (i₁ a)
  rw [dist_comm (i₁ a) w, dist_comm (i₁ a) x, hi₁.dist_eq a b] at hwa
  have hwa' := hwa.trans_eq (convex_sub_eq hL.ne' h1t)
  have h2' : dist w (i₁ (γA s)) ^ 2 ≤
      (1 - s) * ((1 - t) * d₁ ^ 2 + t * dist a b ^ 2 - t * (1 - t) * L ^ 2) +
      s * ((1 - t) * L) ^ 2 - s * (1 - s) * dist a b ^ 2 := by
    rw [show dist w (i₁ b) = (1 - t) * L by
      rw [h1t]; dsimp only [u₂]; field_simp [hL.ne']] at h2
    linarith [mul_le_mul_of_nonneg_left hwa' (sub_nonneg.2 hsI.2)]
  exact (hcs.trans <| add_le_add (div_le_div_of_nonneg_right h1 hμ0.le)
    (div_le_div_of_nonneg_right h2' (sub_pos.2 hμ1).le)).trans_eq <|
    (same_side_e1_zero_alg (L := L) (dab := dist a b ^ 2) (e₂ := e₂) hd₁ hd₂ ht0 ht1).trans
      (convex_sub_eq hL.ne' h1t).symm

private lemma same_side_opposite_apex (hi₁ : Isometry i₁) (hi₂ : Isometry i₂)
    (hconv₁ : IsGeodesicallyConvex (range i₁)) {x x' w : X₁} {z : X₂}
    (hadd : dist x w + dist w x' = dist x x') (hL : 0 < dist x x') :
    seamDist i₁ i₂ w z ^ 2 ≤
      (dist w x' / dist x x') * seamDist i₁ i₂ x z ^ 2 +
      (dist x w / dist x x') * seamDist i₁ i₂ x' z ^ 2 - dist x w * dist w x' := by
  set u₁ := dist x w; set u₂ := dist w x'; set L := dist x x'
  rcases (dist_nonneg (x := x) (y := w)).eq_or_lt with hu1 | hu1
  · have h1 : u₁ = 0 := hu1.symm
    rw [show u₂ / L = 1 by rw [show u₂ = L by linarith, div_self hL.ne'],
      show u₁ / L = 0 by simp [h1], h1, dist_eq_zero.1 hu1.symm]
    ring_nf; exact le_rfl
  rcases (dist_nonneg (x := w) (y := x')).eq_or_lt with hu2 | hu2
  · have h2 : u₂ = 0 := hu2.symm
    rw [show u₂ / L = 0 by simp [h2],
      show u₁ / L = 1 by rw [show u₁ = L by linarith, div_self hL.ne'],
      h2, dist_eq_zero.1 hu2.symm]
    ring_nf; exact le_rfl
  obtain ⟨a, ha⟩ := exists_seamMinimizer_of_isCATZeroSpace hi₁ hi₂ hconv₁ x z
  obtain ⟨b, hb⟩ := exists_seamMinimizer_of_isCATZeroSpace hi₁ hi₂ hconv₁ x' z
  set d₁ := dist x (i₁ a); set d₂ := dist (i₂ a) z; set D₁ := d₁ + d₂
  set e₁ := dist x' (i₁ b); set e₂ := dist (i₂ b) z; set D₂ := e₁ + e₂
  have h_in_seam (c : A) (hc : i₂ c = z) :
      seamDist i₁ i₂ w z ^ 2 ≤
        u₂ / L * seamDist i₁ i₂ x z ^ 2 +
          u₁ / L * seamDist i₁ i₂ x' z ^ 2 - u₁ * u₂ := by
    rw [← hc, seamDist_map_right hi₁ hi₂, seamDist_map_right hi₁ hi₂,
      seamDist_map_right hi₁ hi₂]
    have hcmp := dist_sq_le_of_dist_add_dist_eq hadd hL (i₁ c)
    rwa [dist_comm (i₁ c) w, dist_comm (i₁ c) x, dist_comm (i₁ c) x'] at hcmp
  rcases (dist_nonneg (x := i₂ a) (y := z)).eq_or_lt with hd2 | hd2
  · exact h_in_seam a (dist_eq_zero.1 hd2.symm)
  rcases (dist_nonneg (x := i₂ b) (y := z)).eq_or_lt with he2 | he2
  · exact h_in_seam b (dist_eq_zero.1 he2.symm)
  rcases (dist_nonneg (x := x) (y := i₁ a)).eq_or_lt with hd1 | hd1
  · rcases (dist_nonneg (x := x') (y := i₁ b)).eq_or_lt with he1 | he1
    · have hxa : x = i₁ a := dist_eq_zero.1 hd1.symm
      have hxb : x' = i₁ b := dist_eq_zero.1 he1.symm
      obtain ⟨γ₁, hγ₁⟩ := _root_.TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x w
      obtain ⟨γ₂, hγ₂⟩ := _root_.TauCeti.IsGeodesicSpace.exists_isGeodesicSegment w x'
      obtain ⟨γ, hγ, hgm⟩ := IsGeodesicSegment.exists_concat hγ₁ hγ₂ hadd
      obtain ⟨c, hc⟩ := isGeodesicallyConvex_iff.1 hconv₁ hγ
        ⟨a, hxa.symm⟩ ⟨b, hxb.symm⟩ (u₁ / L)
        ⟨div_nonneg hu1.le hL.le, (div_le_one hL).2 (by linarith)⟩
      have hwc : i₁ c = w := hc.trans (dist_eq_zero.1 hgm)
      rw [← hwc, seamDist_map_left hi₁ hi₂, hxa, seamDist_map_left hi₁ hi₂, hxb,
        seamDist_map_left hi₁ hi₂]
      have hcmp := dist_sq_le_of_dist_add_dist_eq (x := i₂ a) (m := i₂ c) (y := i₂ b)
        (by simp only [hi₂.dist_eq, ← hi₁.dist_eq, ← hxa, ← hxb, hwc]; exact hadd)
        (by rw [hi₂.dist_eq, ← hi₁.dist_eq, ← hxa, ← hxb]; exact hL) z
      simpa only [dist_comm z, hi₂.dist_eq, ← hi₁.dist_eq, ← hxa, ← hxb, hwc] using hcmp
    · have hxa : x = i₁ a := dist_eq_zero.1 hd1.symm
      have hsub := same_side_opposite_apex_e1_zero hi₁ hi₂ hconv₁
        (by rw [← hxa, dist_comm x' w, dist_comm w x, dist_comm x' x]; linarith)
        (by rw [dist_comm x' w]; exact hu2)
        (by rw [← hxa, dist_comm w x]; exact hu1) he1 he2
      rw [← hxa, dist_comm w x, dist_comm x' w, dist_comm x' x] at hsub
      rw [← ha, ← hb]; dsimp only [D₁]
      rw [show d₁ = 0 from hd1.symm, zero_add]
      linarith
  rcases (dist_nonneg (x := x') (y := i₁ b)).eq_or_lt with he1 | he1
  · have hxb : x' = i₁ b := dist_eq_zero.1 he1.symm
    have hsub := same_side_opposite_apex_e1_zero hi₁ hi₂ hconv₁
      (hxb ▸ hadd) hu1 (hxb ▸ hu2) hd1 hd2
    rw [← hxb] at hsub
    rw [← ha, ← hb]; dsimp only [D₂]
    rw [show e₁ = 0 from he1.symm, zero_add]
    exact hsub
  set t := u₁ / L; have ht0 : 0 < t := div_pos hu1 hL
  have ht1 : t < 1 := (div_lt_one hL).2 (by linarith)
  have h1t : 1 - t = u₂ / L := by simp only [t]; field_simp; linarith
  have hD1 : 0 < D₁ := add_pos hd1 hd2; have hD2 : 0 < D₂ := add_pos he1 he2
  set dlam := (1 - t) * D₁ * e₂ + t * D₂ * d₂; set dmu := t * d₂ + (1 - t) * D₁
  have hdlam : 0 < dlam := by have := sub_pos.2 ht1; positivity
  have hdmu : 0 < dmu := by have := sub_pos.2 ht1; positivity
  set lam := d₂ * e₂ / dlam; set s := t * D₂ * d₂ / dlam
  set mu := d₂ / dmu; set r := mu * t
  have hlam0 : 0 < lam := by positivity
  have hmu0 : 0 < mu := by positivity
  have hmu1 : mu < 1 := (div_lt_one hdmu).2
    (by dsimp only [dmu, D₁]; nlinarith [mul_pos (sub_pos.2 ht1) hd1])
  have hlam_mu : lam < mu := (div_lt_div_iff₀ hdlam hdmu).2 (by
    dsimp only [dlam, dmu, D₂]; nlinarith [mul_pos (mul_pos ht0 he1) (sq_pos_of_pos hd2)])
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hdlam).2
    (by dsimp only [dlam]; linarith [mul_pos (mul_pos (sub_pos.2 ht1) hD1) he2])⟩
  have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨(mul_pos hmu0 ht0).le, by nlinarith⟩
  have : IsGeodesicSpace A :=
    IsGeodesicSpace.of_isometry_isGeodesicallyConvex hi₁ hconv₁
  obtain ⟨γA, hγA⟩ := _root_.TauCeti.IsGeodesicSpace.exists_isGeodesicSegment a b
  obtain ⟨γD, hγD⟩ := _root_.TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (i₁ a) x'
  set c := γA s; set u := γD r; set dab := dist a b ^ 2; set dax := dist (i₁ a) x' ^ 2
  have hcs := (pow_le_pow_left₀ (seamDist_nonneg w z)
    (by linarith [seamDist_le (i₁ := i₁) (i₂ := i₂) w z c,
      dist_triangle w u (i₁ c)]) 2).trans
    (weighted_sq_add3_le (P := dist (i₂ c) z) (Q := dist u (i₁ c)) (R := dist w u)
      hlam0 (sub_pos.2 hlam_mu) (sub_pos.2 hmu1) (by ring))
  have hzc := (hγA.comp_isometry hi₂).dist_sq_le z hsI
  simp only [Function.comp_apply, hi₂.dist_eq] at hzc
  rw [dist_comm z (i₂ c), dist_comm z (i₂ a), dist_comm z (i₂ b)] at hzc
  have huc := (hγA.comp_isometry hi₁).dist_sq_le u hsI
  simp only [Function.comp_apply, hi₁.dist_eq] at huc
  have hub := hγD.dist_sq_le (i₁ b) hrI
  rw [dist_comm (i₁ b) u, dist_comm (i₁ b) (i₁ a), hi₁.dist_eq a b,
    dist_comm (i₁ b) x'] at hub
  have hwa := dist_sq_le_of_dist_add_dist_eq hadd hL (i₁ a)
  rw [dist_comm (i₁ a) w, dist_comm (i₁ a) x] at hwa
  have huc' : dist u (i₁ c) ^ 2 ≤ (1 - s) * (r ^ 2 * dax) +
      s * ((1 - r) * dab + r * e₁ ^ 2 - r * (1 - r) * dax) - s * (1 - s) * dab := by
    have hua : dist u (i₁ a) = r * dist (i₁ a) x' := by
      rw [dist_comm]; exact hγD.dist_source_apply hrI
    rw [hua, mul_pow] at huc
    linarith [mul_le_mul_of_nonneg_left hub hsI.1]
  have hwa' := hwa.trans_eq (convex_sub_eq hL.ne' h1t)
  have huw' : dist w u ^ 2 ≤
      (1 - r) * ((1 - t) * d₁ ^ 2 + t * dax - t * (1 - t) * L ^ 2) +
      r * ((1 - t) * L) ^ 2 - r * (1 - r) * dax := by
    have huw := hγD.dist_sq_le w hrI
    rw [show dist w x' = (1 - t) * L by
      rw [h1t]; dsimp only [u₂]; field_simp [hL.ne']] at huw
    linarith [mul_le_mul_of_nonneg_left hwa' (sub_nonneg.2 hrI.2)]
  rw [← ha, ← hb]
  exact (hcs.trans <| add_le_add (add_le_add (div_le_div_of_nonneg_right hzc hlam0.le)
    (div_le_div_of_nonneg_right huc' (sub_pos.2 hlam_mu).le))
    (div_le_div_of_nonneg_right huw' (sub_pos.2 hmu1).le)).trans_eq <|
    (same_side_alg (L := L) (dab := dab) (dax := dax) hd1 hd2 he1 he2 ht0 ht1).trans
      (convex_sub_eq hL.ne' h1t).symm

private lemma cn_mid_algebra {L A B : ℝ} (hL : 0 < L) :
    (L / 2 / L) * A + (L / 2 / L) * B - L / 2 * (L / 2) = (A + B) / 2 - L ^ 2 / 4 := by
  field_simp [hL.ne']; ring

private lemma cn_cross_side_left (hi₁ : Isometry i₁) (hi₂ : Isometry i₂)
    (hconv₁ : IsGeodesicallyConvex (range i₁)) (hconv₂ : IsGeodesicallyConvex (range i₂))
    {x z₁ : X₁} {y : X₂} {m : MetricGlue hi₁ hi₂}
    (hp : dist (inl hi₁ hi₂ x) m = dist (inl hi₁ hi₂ x) (inr hi₁ hi₂ y) / 2)
    (hq : dist m (inr hi₁ hi₂ y) = dist (inl hi₁ hi₂ x) (inr hi₁ hi₂ y) / 2)
    (hL : 0 < dist (inl hi₁ hi₂ x) (inr hi₁ hi₂ y)) :
    dist (inl hi₁ hi₂ z₁) m ^ 2 ≤
      (dist (inl hi₁ hi₂ z₁) (inl hi₁ hi₂ x) ^ 2 +
        dist (inl hi₁ hi₂ z₁) (inr hi₁ hi₂ y) ^ 2) / 2 -
      dist (inl hi₁ hi₂ x) (inr hi₁ hi₂ y) ^ 2 / 4 := by
  rw [dist_inl_inr] at hp hq hL
  set L := seamDist i₁ i₂ x y
  induction m using ind with
  | hl w =>
    rw [dist_inl_inl] at hp; rw [dist_inl_inr] at hq
    obtain ⟨c, hc⟩ := exists_seamMinimizer_of_isCATZeroSpace hi₁ hi₂ hconv₁ w y
    have htri := dist_triangle x w (i₁ c)
    have hs := seamDist_le (i₁ := i₁) (i₂ := i₂) x y c
    have hcm : dist x (i₁ c) + dist (i₂ c) y = L := by linarith
    have hc1 : 0 < dist x (i₁ c) := by linarith [dist_nonneg (x := w) (y := i₁ c)]
    have hsub := dist_sq_le_of_dist_add_dist_eq (m := w) (by linarith) hc1 z₁
    rw [hp] at hsub
    have hsl := subdivision_left_le hc1 (by linarith) (by linarith) (by linarith)
      (cross_seam_vertex_transfer hi₁ hi₂ hconv₁ hcm (by linarith) (z := z₁)) hsub
    simp only [dist_inl_inl, dist_inl_inr]
    rwa [hcm, show dist w (i₁ c) + dist (i₂ c) y = L / 2 by linarith,
      cn_mid_algebra hL] at hsl
  | hr w =>
    rw [dist_inl_inr] at hp; rw [dist_inr_inr] at hq
    obtain ⟨c, hc⟩ := exists_seamMinimizer_of_isCATZeroSpace hi₁ hi₂ hconv₁ x w
    have htri := dist_triangle (i₂ c) w y
    have hs := seamDist_le (i₁ := i₁) (i₂ := i₂) x y c
    have hcm : dist x (i₁ c) + dist (i₂ c) y = L := by linarith
    have hc2 : 0 < dist (i₂ c) y := by linarith [dist_nonneg (x := i₂ c) (y := w)]
    have hsub := same_side_opposite_apex hi₂ hi₁ hconv₂ (w := w) (by linarith) hc2 (z := z₁)
    rw [← seamDist_comm z₁ w, ← seamDist_comm z₁ (i₂ c), ← seamDist_comm z₁ y,
      seamDist_map_right hi₁ hi₂ z₁ c, hq] at hsub
    have hsr := subdivision_right_le hc2 (by linarith) (by linarith) (by linarith)
      (cross_seam_vertex_transfer hi₁ hi₂ hconv₁ hcm (by linarith) (z := z₁)) hsub
    simp only [dist_inl_inl, dist_inl_inr]
    rwa [hcm, show dist x (i₁ c) + dist (i₂ c) w = L / 2 by linarith,
      cn_mid_algebra hL] at hsr

private lemma cn_same_side_left (hi₁ : Isometry i₁) (hi₂ : Isometry i₂)
    (hconv₁ : IsGeodesicallyConvex (range i₁)) (hconv₂ : IsGeodesicallyConvex (range i₂))
    {x x' : X₁} {m : MetricGlue hi₁ hi₂}
    (hp : dist (inl hi₁ hi₂ x) m = dist (inl hi₁ hi₂ x) (inl hi₁ hi₂ x') / 2)
    (hq : dist m (inl hi₁ hi₂ x') = dist (inl hi₁ hi₂ x) (inl hi₁ hi₂ x') / 2)
    (hL : 0 < dist (inl hi₁ hi₂ x) (inl hi₁ hi₂ x')) (z : MetricGlue hi₁ hi₂) :
    dist z m ^ 2 ≤ (dist z (inl hi₁ hi₂ x) ^ 2 + dist z (inl hi₁ hi₂ x') ^ 2) / 2 -
      dist (inl hi₁ hi₂ x) (inl hi₁ hi₂ x') ^ 2 / 4 := by
  obtain ⟨w, rfl⟩ := mem_range_inl_of_between hi₁ hi₂ hconv₁ hconv₂
    (x := x) (x' := x') (m := m) (by linarith)
  simp only [dist_inl_inl] at hp hq hL
  induction z using ind with
  | hl z₁ =>
    simp only [dist_inl_inl]
    exact _root_.TauCeti.IsCATZeroSpace.dist_sq_le_of_dist_eq_half hp hq z₁
  | hr z₂ =>
    simp only [dist_inr_inl, dist_inl_inl]
    have h := same_side_opposite_apex hi₁ hi₂ hconv₁ (w := w) (by linarith) hL (z := z₂)
    rwa [hp, hq, cn_mid_algebra hL] at h

/-- **Reshetnyak's Gluing Theorem.** Gluing two $\mathrm{CAT}(0)$ metric spaces $X_1, X_2$ along
isometric embeddings $i_1 : A \to X_1$ and $i_2 : A \to X_2$ from a nonempty complete metric space
$A$ whose images are geodesically convex produces a $\mathrm{CAT}(0)$ metric space. -/
theorem isCATZeroSpace (hi₁ : Isometry i₁) (hi₂ : Isometry i₂)
    (hconv₁ : IsGeodesicallyConvex (range i₁)) (hconv₂ : IsGeodesicallyConvex (range i₂)) :
    IsCATZeroSpace (MetricGlue hi₁ hi₂) where
  toIsGeodesicSpace := isGeodesicSpace hi₁ hi₂ hconv₁
  dist_sq_le_of_dist_eq_half {p q m} hp hq z := by
    rcases (dist_nonneg (x := p) (y := q)).eq_or_lt with h0 | hL
    · obtain rfl := dist_eq_zero.1 h0.symm
      obtain rfl := dist_eq_zero.1 (by linarith : dist p m = 0)
      simp
    have hsw := (swapIsometryEquiv hi₁ hi₂).isometry
    have hcross {x : X₁} {y : X₂} {m' : MetricGlue hi₁ hi₂}
        (hp' : dist (inl hi₁ hi₂ x) m' = dist (inl hi₁ hi₂ x) (inr hi₁ hi₂ y) / 2)
        (hq' : dist m' (inr hi₁ hi₂ y) = dist (inl hi₁ hi₂ x) (inr hi₁ hi₂ y) / 2)
        (hL' : 0 < dist (inl hi₁ hi₂ x) (inr hi₁ hi₂ y)) (z' : MetricGlue hi₁ hi₂) :
        dist z' m' ^ 2 ≤ (dist z' (inl hi₁ hi₂ x) ^ 2 + dist z' (inr hi₁ hi₂ y) ^ 2) / 2 -
          dist (inl hi₁ hi₂ x) (inr hi₁ hi₂ y) ^ 2 / 4 := by
      induction z' using ind with
      | hl z₁ => exact cn_cross_side_left hi₁ hi₂ hconv₁ hconv₂ hp' hq' hL'
      | hr z₂ =>
        have hxy : dist (inl hi₂ hi₁ y) (inr hi₂ hi₁ x) =
            dist (inl hi₁ hi₂ x) (inr hi₁ hi₂ y) := by
          rw [← swapIsometryEquiv_inr hi₁ hi₂ y, ← swapIsometryEquiv_inl hi₁ hi₂ x,
            hsw.dist_eq, dist_comm]
        have hres := cn_cross_side_left hi₂ hi₁ hconv₂ hconv₁
          (x := y) (y := x) (z₁ := z₂) (m := swapIsometryEquiv hi₁ hi₂ m')
          (by rw [hxy, ← swapIsometryEquiv_inr hi₁ hi₂ y, hsw.dist_eq, dist_comm, hq'])
          (by rw [hxy, ← swapIsometryEquiv_inl hi₁ hi₂ x, hsw.dist_eq, dist_comm, hp'])
          (hxy.symm ▸ hL')
        simp only [← swapIsometryEquiv_inr hi₁ hi₂, ← swapIsometryEquiv_inl hi₁ hi₂,
          hsw.dist_eq] at hres
        rw [dist_comm (inr hi₁ hi₂ y)] at hres
        linarith
    induction p using ind with
    | hl x => induction q using ind with
      | hl x' => exact cn_same_side_left hi₁ hi₂ hconv₁ hconv₂ hp hq hL z
      | hr y => exact hcross hp hq hL z
    | hr y => induction q using ind with
      | hl x =>
        rw [dist_comm (inr hi₁ hi₂ y) (inl hi₁ hi₂ x)] at hp hq hL ⊢
        rw [dist_comm (inr hi₁ hi₂ y) m] at hp
        rw [dist_comm m (inl hi₁ hi₂ x)] at hq
        linarith [hcross hq hp hL z]
      | hr y' =>
        have hres := cn_same_side_left hi₂ hi₁ hconv₂ hconv₁ (x := y) (x' := y')
          (m := swapIsometryEquiv hi₁ hi₂ m)
          (by simp only [← swapIsometryEquiv_inr hi₁ hi₂, hsw.dist_eq]; exact hp)
          (by simp only [← swapIsometryEquiv_inr hi₁ hi₂, hsw.dist_eq]; exact hq)
          (by simp only [← swapIsometryEquiv_inr hi₁ hi₂, hsw.dist_eq]; exact hL)
          (swapIsometryEquiv hi₁ hi₂ z)
        simpa only [← swapIsometryEquiv_inr hi₁ hi₂, hsw.dist_eq] using hres

end Reshetnyak
end MetricGlue

/-! ### Euclidean comparison-triangle characterization -/

/-- Existence of a Euclidean comparison triangle in `EuclideanSpace ℝ (Fin 2)` for any three
nonnegative real numbers satisfying the triangle inequalities. -/
theorem exists_euclideanComparisonTriangle {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : a ≤ b + c) (hbc : b ≤ c + a) (hca : c ≤ a + b) :
    ∃ x' y' z' : EuclideanSpace ℝ (Fin 2),
      dist x' y' = c ∧ dist y' z' = a ∧ dist z' x' = b := by
  let pt (u v : ℝ) : EuclideanSpace ℝ (Fin 2) := _root_.WithLp.toLp 2 ![u, v]
  have hsq (u₁ v₁ u₂ v₂ : ℝ) :
      dist (pt u₁ v₁) (pt u₂ v₂) ^ 2 = (u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [pt, Real.dist_eq]
  rcases hc.eq_or_lt with rfl | hcpos
  · have : a = b := le_antisymm (by linarith) (by linarith)
    exact ⟨pt 0 0, pt 0 0, pt a 0, by simp,
      by nlinarith [hsq 0 0 a 0, dist_nonneg (x := pt 0 0) (y := pt a 0)],
      by rw [← this]; nlinarith [hsq a 0 0 0, dist_nonneg (x := pt a 0) (y := pt 0 0)]⟩
  set u := (b ^ 2 + c ^ 2 - a ^ 2) / (2 * c)
  have hrad : 0 ≤ b ^ 2 - u ^ 2 := by
    rw [show b ^ 2 - u ^ 2 =
        (a + b + c) * (b + c - a) * (a + b - c) * (a + c - b) / (4 * c ^ 2) by
      simp only [u]; field_simp; ring]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (by linarith)) (by linarith)) (by positivity)
  have hv : Real.sqrt (b ^ 2 - u ^ 2) ^ 2 = b ^ 2 - u ^ 2 := Real.sq_sqrt hrad
  exact ⟨pt 0 0, pt c 0, pt u (Real.sqrt (b ^ 2 - u ^ 2)),
    by nlinarith [hsq 0 0 c 0, dist_nonneg (x := pt 0 0) (y := pt c 0)],
    by have : (c - u) ^ 2 + (b ^ 2 - u ^ 2) = a ^ 2 := by simp only [u]; field_simp; ring
       nlinarith [hsq c 0 u (Real.sqrt (b ^ 2 - u ^ 2)),
         dist_nonneg (x := pt c 0) (y := pt u (Real.sqrt (b ^ 2 - u ^ 2)))],
    by nlinarith [hsq u (Real.sqrt (b ^ 2 - u ^ 2)) 0 0,
         dist_nonneg (x := pt u (Real.sqrt (b ^ 2 - u ^ 2))) (y := pt 0 0)]⟩

private lemma innerProduct_dist_sq_lineMap_lineMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y z : E) (s t : ℝ) :
    dist (AffineMap.lineMap x y s) (AffineMap.lineMap x z t) ^ 2 =
      s ^ 2 * dist x y ^ 2 + t ^ 2 * dist x z ^ 2 -
        s * t * (dist x y ^ 2 + dist x z ^ 2 - dist y z ^ 2) := by
  set u := y - x; set v := z - x
  have h1 : AffineMap.lineMap x y s - AffineMap.lineMap x z t = s • u - t • v := by
    simp only [AffineMap.lineMap_apply_module', u, v]; module
  rw [dist_eq_norm, h1, show dist x y = ‖u‖ by rw [dist_eq_norm, norm_sub_rev],
    show dist x z = ‖v‖ by rw [dist_eq_norm, norm_sub_rev],
    show dist y z = ‖u - v‖ by rw [dist_eq_norm]; congr 1; simp only [u, v]; abel]
  have hn1 := norm_sub_sq_real (s • u) (t • v)
  have hn2 := norm_sub_sq_real u v
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, sq_abs, inner_smul_left, inner_smul_right, conj_trivial] at hn1
  linear_combination hn1 - s * t * hn2

private lemma dist_sq_le_comparison_hinge {X : Type*} [PseudoMetricSpace X] [IsCATZeroSpace X]
    {x y z : X} {γ₀ γ₁ : ℝ → X} (hγ₀ : IsGeodesicSegment γ₀ x y)
    (hγ₁ : IsGeodesicSegment γ₁ x z) {x' y' z' : EuclideanSpace ℝ (Fin 2)}
    (hxy : dist x' y' = dist x y) (hxz : dist x' z' = dist x z) (hyz : dist y' z' = dist y z)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (γ₀ s) (γ₁ t) ≤
      dist (AffineMap.lineMap x' y' s) (AffineMap.lineMap x' z' t) := by
  have h1 := hγ₀.dist_sq_le z hs
  rw [dist_comm z x, dist_comm z y] at h1
  have h2 := hγ₁.dist_sq_le (γ₀ s) ht
  rw [show dist (γ₀ s) x = s * dist x y by rw [dist_comm, hγ₀.dist_source_apply hs],
    dist_comm (γ₀ s) z] at h2
  have heuc := innerProduct_dist_sq_lineMap_lineMap x' y' z' s t
  rw [hxy, hxz, hyz] at heuc
  have := mul_le_mul_of_nonneg_left h1 ht.1
  nlinarith [dist_nonneg (x := γ₀ s) (y := γ₁ t),
    dist_nonneg (x := AffineMap.lineMap x' y' s) (y := AffineMap.lineMap x' z' t)]

private lemma exists_comparisonTriangle_of_pts {X : Type*} [PseudoMetricSpace X] (x y z : X) :
    ∃ x' y' z' : EuclideanSpace ℝ (Fin 2),
      dist x' y' = dist x y ∧ dist y' z' = dist y z ∧ dist z' x' = dist z x :=
  exists_euclideanComparisonTriangle dist_nonneg dist_nonneg dist_nonneg
    (by linarith [dist_triangle y x z, dist_comm y x, dist_comm x z])
    (by linarith [dist_triangle z y x, dist_comm z y, dist_comm y x])
    (by linarith [dist_triangle x z y, dist_comm x z, dist_comm z y])

private lemma dist_sq_vertex_of_euclidean {X : Type*} [PseudoMetricSpace X] {x y z w : X}
    {x' y' z' : EuclideanSpace ℝ (Fin 2)} (hxy : dist x' y' = dist x y)
    (hyz : dist y' z' = dist y z) (hzx : dist z' x' = dist z x) {t : ℝ}
    (hle : dist z w ≤ dist z' (AffineMap.lineMap x' y' t)) :
    dist z w ^ 2 ≤
      (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 := by
  have := pow_le_pow_left₀ dist_nonneg hle 2
  have h1 := innerProduct_dist_sq_lineMap_lineMap x' z' y' 1 t
  simp only [AffineMap.lineMap_apply_one, one_pow, one_mul] at h1
  rw [dist_comm x' z', dist_comm z' y', hxy, hzx, hyz, dist_comm y z] at h1
  linarith

/-- **Comparison-triangle characterization of $\mathrm{CAT}(0)$ spaces (`[0, 1]`-parametrized).** -/
theorem isCATZeroSpace_iff_comparisonTriangle {X : Type*} [PseudoMetricSpace X]
    [IsGeodesicSpace X] :
    IsCATZeroSpace X ↔
      ∀ {x y z : X} {γ₀ γ₁ γ₂ : ℝ → X},
        IsGeodesicSegment γ₀ x y → IsGeodesicSegment γ₁ y z →
        IsGeodesicSegment γ₂ z x →
        ∀ {x' y' z' : EuclideanSpace ℝ (Fin 2)},
          dist x' y' = dist x y → dist y' z' = dist y z → dist z' x' = dist z x →
          ∀ j k : Fin 3, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
            dist ((![γ₀, γ₁, γ₂] : Fin 3 → ℝ → X) j s)
                 ((![γ₀, γ₁, γ₂] : Fin 3 → ℝ → X) k t) ≤
            dist ((![AffineMap.lineMap x' y', AffineMap.lineMap y' z',
                     AffineMap.lineMap z' x'] : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)) j s)
                 ((![AffineMap.lineMap x' y', AffineMap.lineMap y' z',
                     AffineMap.lineMap z' x'] :
                   Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)) k t) := by
  refine ⟨fun _ x y z γ₀ γ₁ γ₂ hγ₀ hγ₁ hγ₂ x' y' z' hxy hyz hzx
      j k s hs t ht ↦ ?_,
    fun hcmp ↦ ?_⟩
  · wlog hjk : j ≤ k generalizing j k s t
    · rw [dist_comm ((![γ₀, γ₁, γ₂] : Fin 3 → ℝ → X) j s),
        dist_comm ((![AffineMap.lineMap x' y', AffineMap.lineMap y' z',
          AffineMap.lineMap z' x'] : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)) j s)]
      exact this k j t ht s hs (le_of_not_ge hjk)
    have hrev (u v : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
        AffineMap.lineMap u v r = AffineMap.lineMap v u (1 - r) :=
      (AffineMap.lineMap_apply_one_sub v u r).symm
    have h1s : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩
    have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
    have hfin : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases hfin j with rfl | rfl | rfl <;> rcases hfin k with rfl | rfl | rfl
    · simp only [Matrix.cons_val_zero]
      rw [hγ₀.dist_eq s hs t ht, dist_lineMap_lineMap, Real.dist_eq, hxy]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hrev x' y' s]
      simpa only [sub_sub_cancel] using dist_sq_le_comparison_hinge hγ₀.reverse hγ₁
        (by rw [dist_comm y' x', hxy, dist_comm x y]) hyz
        (by rw [dist_comm x' z', hzx, dist_comm z x]) h1s ht
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [hrev z' x' t]
      simpa only [sub_sub_cancel] using dist_sq_le_comparison_hinge hγ₀ hγ₂.reverse hxy
        (by rw [dist_comm x' z', hzx, dist_comm z x]) hyz hs h1t
    · exact absurd hjk (by decide)
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hγ₁.dist_eq s hs t ht, dist_lineMap_lineMap, Real.dist_eq, hyz]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.cons_val_zero, Matrix.head_cons]
      rw [hrev y' z' s]
      simpa only [sub_sub_cancel] using dist_sq_le_comparison_hinge hγ₁.reverse hγ₂
        (by rw [dist_comm z' y', hyz, dist_comm y z]) hzx
        (by rw [dist_comm y' x', hxy, dist_comm x y]) h1s ht
    · exact absurd hjk (by decide)
    · exact absurd hjk (by decide)
    · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [hγ₂.dist_eq s hs t ht, dist_lineMap_lineMap, Real.dist_eq, hzx]
  · rw [isCATZeroSpace_iff_dist_sq_le]
    intro γ x y hγ z t ht
    obtain ⟨γ₁, hγ₁⟩ := _root_.TauCeti.IsGeodesicSpace.exists_isGeodesicSegment y z
    obtain ⟨γ₂, hγ₂⟩ := _root_.TauCeti.IsGeodesicSpace.exists_isGeodesicSegment z x
    obtain ⟨x', y', z', hxy, hyz, hzx⟩ := exists_comparisonTriangle_of_pts x y z
    have hle := hcmp hγ hγ₁ hγ₂ hxy hyz hzx 2 0 0 (left_mem_Icc.2 zero_le_one) t ht
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero,
      hγ₂.source, AffineMap.lineMap_apply_zero] at hle
    exact dist_sq_vertex_of_euclidean hxy hyz hzx hle

/-- **Arclength-parametrized comparison-triangle characterization of $\mathrm{CAT}(0)$ spaces.** -/
theorem isCATZeroSpace_iff_comparisonTriangle_arclength {X : Type*} [MetricSpace X]
    [IsGeodesicSpace X] :
    IsCATZeroSpace X ↔
      ∀ {x y z : X} {σ₀ σ₁ σ₂ : ℝ → X},
        (σ₀ 0 = x ∧ σ₀ (dist x y) = y ∧
          ∀ s ∈ Icc 0 (dist x y), ∀ t ∈ Icc 0 (dist x y),
            dist (σ₀ s) (σ₀ t) = |s - t|) →
        (σ₁ 0 = y ∧ σ₁ (dist y z) = z ∧
          ∀ s ∈ Icc 0 (dist y z), ∀ t ∈ Icc 0 (dist y z),
            dist (σ₁ s) (σ₁ t) = |s - t|) →
        (σ₂ 0 = z ∧ σ₂ (dist z x) = x ∧
          ∀ s ∈ Icc 0 (dist z x), ∀ t ∈ Icc 0 (dist z x),
            dist (σ₂ s) (σ₂ t) = |s - t|) →
        ∀ {x' y' z' : EuclideanSpace ℝ (Fin 2)},
          dist x' y' = dist x y → dist y' z' = dist y z → dist z' x' = dist z x →
          let L : Fin 3 → ℝ := ![dist x y, dist y z, dist z x]
          let sides : Fin 3 → ℝ → X := ![σ₀, σ₁, σ₂]
          let sides' : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2) :=
            ![fun s ↦ if dist x y = 0 then x' else AffineMap.lineMap x' y' (s / dist x y),
              fun s ↦ if dist y z = 0 then y' else AffineMap.lineMap y' z' (s / dist y z),
              fun s ↦ if dist z x = 0 then z' else AffineMap.lineMap z' x' (s / dist z x)]
          ∀ j k : Fin 3, ∀ s ∈ Icc 0 (L j), ∀ t ∈ Icc 0 (L k),
            dist (sides j s) (sides k t) ≤ dist (sides' j s) (sides' k t) := by
  have hfin : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  constructor
  · intro hcat x y z σ₀ σ₁ σ₂ h₀ h₁ h₂ x' y' z' hxy hyz hzx
      L sides sides' j k s hs t ht
    have toSeg {u v : X} {σ : ℝ → X} (h : σ 0 = u ∧ σ (dist u v) = v ∧
        ∀ s ∈ Icc 0 (dist u v), ∀ t ∈ Icc 0 (dist u v), dist (σ s) (σ t) = |s - t|) :
        IsGeodesicSegment (fun t ↦ σ (t * dist u v)) u v :=
      ⟨by simpa using h.1, by simpa using h.2.1, fun s hs t ht ↦ by
        rw [h.2.2 _ ⟨mul_nonneg hs.1 dist_nonneg, mul_le_of_le_one_left dist_nonneg hs.2⟩
          _ ⟨mul_nonneg ht.1 dist_nonneg, mul_le_of_le_one_left dist_nonneg ht.2⟩,
          ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]⟩
    have inIcc (idx : Fin 3) (r : ℝ) (hr : r ∈ Icc 0 (L idx)) :
        (if L idx = 0 then 0 else r / L idx) ∈ Icc (0 : ℝ) 1 := by
      split_ifs with hL
      · exact left_mem_Icc.2 zero_le_one
      · have hp : 0 < L idx := lt_of_le_of_ne (hr.1.trans hr.2) (Ne.symm hL)
        exact ⟨div_nonneg hr.1 hp.le, (div_le_one hp).2 hr.2⟩
    have hL_eq (idx : Fin 3) (r : ℝ) (hr : r ∈ Icc 0 (L idx)) :
        (![fun r ↦ σ₀ (r * dist x y), fun r ↦ σ₁ (r * dist y z),
            fun r ↦ σ₂ (r * dist z x)] : Fin 3 → ℝ → X) idx
          (if L idx = 0 then 0 else r / L idx) = sides idx r := by
      rcases hfin idx with rfl | rfl | rfl
      · dsimp only [L, sides, Matrix.cons_val_zero] at hr ⊢
        by_cases h0 : dist x y = 0
        · simp only [h0, ↓reduceIte, zero_mul, le_antisymm (h0 ▸ hr.2) hr.1]
        · simp only [h0, ↓reduceIte, div_mul_cancel₀ _ h0]
      · dsimp only [L, sides, Matrix.cons_val_one, Matrix.cons_val_zero,
          Matrix.head_cons] at hr ⊢
        by_cases h0 : dist y z = 0
        · simp only [h0, ↓reduceIte, zero_mul, le_antisymm (h0 ▸ hr.2) hr.1]
        · simp only [h0, ↓reduceIte, div_mul_cancel₀ _ h0]
      · simp only [L, sides, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hr ⊢
        by_cases h0 : dist z x = 0
        · simp only [h0, ↓reduceIte, zero_mul, le_antisymm (h0 ▸ hr.2) hr.1]
        · simp only [h0, ↓reduceIte, div_mul_cancel₀ _ h0]
    have hR_eq (idx : Fin 3) (r : ℝ) :
        (![AffineMap.lineMap x' y', AffineMap.lineMap y' z',
            AffineMap.lineMap z' x'] : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)) idx
          (if L idx = 0 then 0 else r / L idx) = sides' idx r := by
      rcases hfin idx with rfl | rfl | rfl
      · dsimp only [L, sides', Matrix.cons_val_zero]
        by_cases h0 : dist x y = 0
        · simp only [h0, ↓reduceIte, AffineMap.lineMap_apply_zero]
        · simp only [h0, ↓reduceIte]
      · dsimp only [L, sides', Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons]
        by_cases h0 : dist y z = 0
        · simp only [h0, ↓reduceIte, AffineMap.lineMap_apply_zero]
        · simp only [h0, ↓reduceIte]
      · simp only [L, sides', Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        by_cases h0 : dist z x = 0
        · simp only [h0, ↓reduceIte, AffineMap.lineMap_apply_zero]
        · simp only [h0, ↓reduceIte]
    have hcmp := isCATZeroSpace_iff_comparisonTriangle.1 hcat
      (toSeg h₀) (toSeg h₁) (toSeg h₂) hxy hyz hzx j k _ (inIcc j s hs) _ (inIcc k t ht)
    rwa [hL_eq j s hs, hL_eq k t ht, hR_eq j s, hR_eq k t] at hcmp
  · intro harc
    rw [isCATZeroSpace_iff_dist_sq_le]
    intro γ x y hγ z t ht
    obtain ⟨γ₁, hγ₁⟩ := _root_.TauCeti.IsGeodesicSpace.exists_isGeodesicSegment y z
    obtain ⟨γ₂, hγ₂⟩ := _root_.TauCeti.IsGeodesicSpace.exists_isGeodesicSegment z x
    let toArc (u v : X) (g : ℝ → X) (r : ℝ) : X :=
      if dist u v = 0 then u else g (r / dist u v)
    have toArc_ok {u v : X} {g : ℝ → X} (hg : IsGeodesicSegment g u v) :
        toArc u v g 0 = u ∧ toArc u v g (dist u v) = v ∧ ∀ s ∈ Icc 0 (dist u v),
          ∀ r ∈ Icc 0 (dist u v), dist (toArc u v g s) (toArc u v g r) = |s - r| :=
      ⟨by dsimp only [toArc]; split_ifs <;> simp [hg.source],
       by dsimp only [toArc]; split_ifs with h0
          · exact dist_eq_zero.1 h0
          · simp [div_self h0, hg.target],
       fun s hs r hr ↦ by
        dsimp only [toArc]; split_ifs with h0
        · rw [h0] at hs hr; simp [le_antisymm hs.2 hs.1, le_antisymm hr.2 hr.1]
        · have hp : 0 < dist u v := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
          rw [hg.dist_eq _ ⟨div_nonneg hs.1 hp.le, (div_le_one hp).2 hs.2⟩
            _ ⟨div_nonneg hr.1 hp.le, (div_le_one hp).2 hr.2⟩,
            ← sub_div, abs_div, abs_of_pos hp, div_mul_cancel₀ _ h0]⟩
    obtain ⟨x', y', z', hxy, hyz, hzx⟩ := exists_comparisonTriangle_of_pts x y z
    rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | hpos
    · have hγt : γ t = x := dist_eq_zero.1 (by
        have := hγ.dist_source_apply ht
        rw [← h0, mul_zero] at this
        rwa [dist_comm] at this)
      rw [hγt, dist_eq_zero.1 h0.symm, dist_self]; ring_nf; exact le_rfl
    have hle := harc (toArc_ok hγ) (toArc_ok hγ₁) (toArc_ok hγ₂) hxy hyz hzx 2 0
      0 ⟨le_rfl, dist_nonneg⟩ (t * dist x y)
      ⟨mul_nonneg ht.1 dist_nonneg, mul_le_of_le_one_left dist_nonneg ht.2⟩
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero,
      toArc, zero_div, AffineMap.lineMap_apply_zero, ite_self, hγ₂.source, hpos.ne', ite_false,
      mul_div_cancel_right₀ _ hpos.ne'] at hle
    exact dist_sq_vertex_of_euclidean hxy hyz hzx hle

/-! ### Nontrivial positive and negative witnesses -/

namespace MetricGlue

/-- Positive witness: the Euclidean unit square `WithLp 2 (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)` is
proper and $\mathrm{CAT}(0)$. -/
theorem isCATZeroSpace_unitSquare :
    IsCATZeroSpace (_root_.WithLp 2 (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) ∧
      ProperSpace (_root_.WithLp 2 (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) :=
  ⟨inferInstance, inferInstance⟩

/-- Positive witness: gluing two copies of $\mathbb{R}$ along $[0, 1]$ is proper and
$\mathrm{CAT}(0)$. -/
theorem isCATZeroSpace_realGlueIcc :
    have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.2 zero_le_one⟩⟩
    IsCATZeroSpace (MetricGlue (isometry_subtypeVal (s := Icc (0 : ℝ) 1))
      (isometry_subtypeVal (s := Icc (0 : ℝ) 1))) ∧
    ProperSpace (MetricGlue (isometry_subtypeVal (s := Icc (0 : ℝ) 1))
      (isometry_subtypeVal (s := Icc (0 : ℝ) 1))) := by
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.2 zero_le_one⟩⟩
  have hconv : IsGeodesicallyConvex (range (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) := by
    rw [Subtype.range_coe]; exact isGeodesicallyConvex_Icc 0 1
  exact ⟨isCATZeroSpace isometry_subtypeVal isometry_subtypeVal hconv hconv, inferInstance⟩

/-- Negative witness: gluing two copies of $[0, 1]$ along the non-convex complete two-point seam
$\{0, 1\}$ produces a circle of perimeter $2$ that is not $\mathrm{CAT}(0)$. -/
theorem not_isCATZeroSpace_circleGlue :
    ∃ (i : ({0, 1} : Set ℝ) → Icc (0 : ℝ) 1) (hi : Isometry i),
      (∀ a, (i a : ℝ) = a.val) ∧ CompleteSpace ({0, 1} : Set ℝ) ∧
      Nonempty ({0, 1} : Set ℝ) ∧ ¬ IsGeodesicallyConvex (range i) ∧
      ∀ [Nonempty ({0, 1} : Set ℝ)], ¬ IsCATZeroSpace (MetricGlue hi hi) := by
  have hpair : ∀ a : ({0, 1} : Set ℝ), (a : ℝ) = 0 ∨ (a : ℝ) = 1 :=
    fun a ↦ a.property.imp id Set.mem_singleton_iff.1
  let i : ({0, 1} : Set ℝ) → Icc (0 : ℝ) 1 := fun a ↦
    ⟨a.val, by rcases hpair a with h | h <;> rw [h] <;> norm_num⟩
  have hi : Isometry i := Isometry.of_dist_eq fun _ _ ↦ rfl
  let x0 : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let x1 : Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  let xh : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  have hnc : ¬ IsGeodesicallyConvex (range i) := fun hc ↦ by
    obtain ⟨γ, hγ⟩ := _root_.TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x0 x1
    have hmid : (γ (1 / 2) : ℝ) = 1 / 2 := by
      simpa [Function.comp_apply, AffineMap.lineMap_apply_ring', x0, x1] using
        (hγ.comp_isometry (isometry_subtypeVal (s := Icc (0 : ℝ) 1))).eq_lineMap (by norm_num)
    obtain ⟨a, ha⟩ := isGeodesicallyConvex_iff.1 hc hγ
      ⟨⟨0, Or.inl rfl⟩, Subtype.ext rfl⟩
      ⟨⟨1, Or.inr rfl⟩, Subtype.ext rfl⟩ (1 / 2) (by norm_num)
    have : (a : ℝ) = 1 / 2 := by rw [← hmid, ← ha]
    rcases hpair a with h | h <;> linarith
  have hclosed : IsClosed ({0, 1} : Set ℝ) := isClosed_singleton.union isClosed_singleton
  refine ⟨i, hi, fun _ ↦ rfl, hclosed.completeSpace_coe,
    ⟨⟨0, Or.inl rfl⟩⟩, hnc, fun hcat ↦ ?_⟩
  have hd (u v : Icc (0 : ℝ) 1) : dist (inl hi hi u) (inl hi hi v) = |(u : ℝ) - v| := by
    simp [dist_inl_inl, Subtype.dist_eq, Real.dist_eq]
  have hdr (u v : Icc (0 : ℝ) 1) : dist (inr hi hi u) (inr hi hi v) = |(u : ℝ) - v| := by
    simp [dist_inr_inr, Subtype.dist_eq, Real.dist_eq]
  have h01 : dist (inl hi hi x0) (inl hi hi x1) = 1 := by rw [hd]; norm_num [x0, x1]
  have h0h : dist (inl hi hi x0) (inl hi hi xh) = 1 / 2 := by rw [hd]; norm_num [x0, xh]
  have hh1 : dist (inl hi hi xh) (inl hi hi x1) = 1 / 2 := by rw [hd]; norm_num [xh, x1]
  have h0h' : dist (inr hi hi xh) (inl hi hi x0) = 1 / 2 := by
    rw [show inl hi hi x0 = inr hi hi x0 from inl_map_eq_inr_map hi hi ⟨0, Or.inl rfl⟩, hdr]
    norm_num [xh, x0]
  have h1h' : dist (inr hi hi xh) (inl hi hi x1) = 1 / 2 := by
    rw [show inl hi hi x1 = inr hi hi x1 from inl_map_eq_inr_map hi hi ⟨1, Or.inr rfl⟩, hdr]
    norm_num [xh, x1]
  have hhh : dist (inr hi hi xh) (inl hi hi xh) = 1 := by
    rw [dist_inr_inl]
    exact le_antisymm
      ((seamDist_le (i₁ := i) (i₂ := i) xh xh ⟨0, Or.inl rfl⟩).trans_eq (by
        simp only [Subtype.dist_eq, Real.dist_eq, i, xh]; norm_num))
      (le_seamDist fun a ↦ by
        rcases hpair a with ha | ha <;>
          (simp only [Subtype.dist_eq, Real.dist_eq, i, xh, ha]; norm_num))
  have hcn := hcat.dist_sq_le_of_dist_eq_half (x := inl hi hi x0) (y := inl hi hi x1)
    (m := inl hi hi xh) (by linarith) (by linarith) (inr hi hi xh)
  rw [hhh, h0h', h1h', h01] at hcn
  norm_num at hcn

end MetricGlue

end PaperLib.Metric
