module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Planar Convex Inradius, Triangle Inscribed Disks, and Diameter–Area Bounds

Reusable two-dimensional convex geometry results in `EuclideanSpace ℝ (Fin 2)`:

- **Explicit triangle incircle containment** (`Convex.closedBall_inradius_triangle_subset`,
  `Convex.closedBall_height_div_three_triangle_subset`,
  `Convex.exists_closedBall_subset_of_triangle`): for any three points `a, b, p`, the
  side-length-weighted barycenter lies in `convexHull ℝ {a, b, p}` and the closed disk of radius
  `|det (b - a, p - a)| / (dist b p + dist p a + dist a b)` (at least `h / 3` when side lengths
  are at most `D = dist a b > 0` and perpendicular height is `h`) is contained in
  `convexHull ℝ {a, b, p}`.
- **Closure-to-interior ball transfer** (`Convex.ball_subset_of_closedBall_closure`,
  `Convex.closedBall_half_subset_of_closedBall_closure`): if a planar convex set `K` has
  `Metric.closedBall c r ⊆ closure K` for `r > 0`, then `Metric.ball c r ⊆ K` and hence
  `Metric.closedBall c (r / 2) ⊆ K`.
- **Diameter–inradius planar area bounds**
  (`Convex.volume_real_le_six_mul_diam_of_isCompact_no_closedBall`,
  `Convex.volume_real_le_six_mul_diam_of_isBounded_no_closedBall`,
  `Convex.volume_real_le_twelve_mul_diam_of_isBounded_no_closedBall`): if a nonempty compact
  (respectively, bounded) convex set `K ⊆ EuclideanSpace ℝ (Fin 2)` contains no closed disk of
  radius `r > 0`, then `volume.real K ≤ 6 * Metric.diam K * r` (and hence also
  `≤ 12 * Metric.diam K * r`).
- **Concrete non-vacuity and sharpness witnesses**: triangle incenter disk, thin compact
  rectangles, and open unit square closure-interior transfer.

All results are proved unconditionally from standard Lean axioms via elementary barycentric
coordinates and planar determinants.

## Main declarations

- `Convex.infDist_line_eq_abs_det_div`
- `Convex.closedBall_inradius_triangle_subset`
- `Convex.closedBall_height_div_three_triangle_subset`
- `Convex.exists_closedBall_subset_of_triangle`
- `Convex.ball_subset_of_closedBall_closure`
- `Convex.closedBall_half_subset_of_closedBall_closure`
- `Convex.volume_real_le_six_mul_diam_of_isCompact_no_closedBall`
- `Convex.volume_real_le_six_mul_diam_of_isBounded_no_closedBall`
- `Convex.volume_real_le_twelve_mul_diam_of_isBounded_no_closedBall`
- `Convex.closedBall_triangle_witness_subset`
- `Convex.volume_real_thinRect_witness`
- `Convex.ball_openUnitSquare_witness`

## References

* Andrey Kupavskii, János Pach, *Non-dissective coverings by planks*, arXiv:2511.20047 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

namespace Convex

/-! ### 1. Planar determinant and elementary triangle incircle -/

private noncomputable def mkP2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

@[simp]
private lemma mkP2_zero (x y : ℝ) : mkP2 x y 0 = x := rfl

@[simp]
private lemma mkP2_one (x y : ℝ) : mkP2 x y 1 = y := rfl

private def det2 (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u 0 * v 1 - u 1 * v 0

private lemma norm_sq_p2 (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

private lemma inner_p2 (u v : EuclideanSpace ℝ (Fin 2)) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma abs_det2_le_norm_mul (u v : EuclideanSpace ℝ (Fin 2)) :
    |det2 u v| ≤ ‖u‖ * ‖v‖ := by
  have hsq : det2 u v ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [det2, mul_pow, norm_sq_p2, norm_sq_p2]
    nlinarith [sq_nonneg (u 0 * v 0 + u 1 * v 1)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (mul_nonneg (norm_nonneg u) (norm_nonneg v)))

private lemma bary_identity (a b p x : EuclideanSpace ℝ (Fin 2)) :
    det2 (p - b) (x - b) + det2 (a - p) (x - p) + det2 (b - a) (x - a) =
      det2 (b - a) (p - a) := by
  simp only [det2, PiLp.sub_apply]
  ring

private lemma bary_point_identity (a b p x : EuclideanSpace ℝ (Fin 2)) :
    det2 (p - b) (x - b) • a + det2 (a - p) (x - p) • b + det2 (b - a) (x - a) • p =
      det2 (b - a) (p - a) • x := by
  ext i
  fin_cases i <;> simp [det2] <;> ring

private lemma affineCombination_three_mem_convexHull {a b p : EuclideanSpace ℝ (Fin 2)}
    {w₀ w₁ w₂ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hsum : w₀ + w₁ + w₂ = 1) :
    w₀ • a + w₁ • b + w₂ • p ∈
      convexHull ℝ ({a, b, p} : Set (EuclideanSpace ℝ (Fin 2))) := by
  let v : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![a, b, p]
  let w : Fin 3 → ℝ := ![w₀, w₁, w₂]
  have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
    intro i _
    fin_cases i <;> assumption
  have hw_sum : ∑ i : Fin 3, w i = 1 := by
    simp [Fin.sum_univ_three, w]
    linarith
  have hmem := affineCombination_mem_convexHull (R := ℝ) (v := v) hw_nn hw_sum
  have hrange : Set.range v = ({a, b, p} : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext z
    simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
      Set.mem_singleton_iff, v]
    tauto
  have hcomb : Finset.univ.affineCombination ℝ v w = w₀ • a + w₁ • b + w₂ • p := by
    rw [Finset.univ.affineCombination_eq_linear_combination v w hw_sum]
    simp [Fin.sum_univ_three, v, w, add_assoc]
  rwa [hrange, hcomb] at hmem

/-- Perpendicular height of `p` from the line through distinct points `a, b` in
`EuclideanSpace ℝ (Fin 2)` equals `|(b - a) 0 * (p - a) 1 - (b - a) 1 * (p - a) 0| / dist a b`. -/
theorem infDist_line_eq_abs_det_div
    {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) (p : EuclideanSpace ℝ (Fin 2)) :
    Metric.infDist p (line[ℝ, a, b] : Set (EuclideanSpace ℝ (Fin 2))) =
      |(b - a) 0 * (p - a) 1 - (b - a) 1 * (p - a) 0| / dist a b := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hnorm_pos : 0 < ‖b - a‖ := norm_pos_iff.mpr hne
  let t : ℝ := ⟪p - a, b - a⟫ / ‖b - a‖ ^ 2
  let q : EuclideanSpace ℝ (Fin 2) := AffineMap.lineMap a b t
  have hq_mem : q ∈ (line[ℝ, a, b] : Set (EuclideanSpace ℝ (Fin 2))) :=
    AffineMap.lineMap_mem_affineSpan_pair t a b
  have hq_eq : q = t • (b - a) +ᵥ a := by
    simp only [q, AffineMap.lineMap_apply_module, vadd_eq_add, sub_smul, one_smul, smul_sub]
    abel
  have hpq_inner : ⟪p - q, b - a⟫ = 0 := by
    have hpq : p - q = (p - a) - t • (b - a) := by
      rw [hq_eq, vadd_eq_add]
      abel
    rw [hpq, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    dsimp [t]
    field_simp [hnorm_pos.ne']
    ring
  have hinf_eq : Metric.infDist p (line[ℝ, a, b] : Set (EuclideanSpace ℝ (Fin 2))) = dist p q := by
    refine le_antisymm (Metric.infDist_le_dist_of_mem hq_mem) ?_
    refine (Metric.le_infDist ⟨q, hq_mem⟩).mpr fun y hy ↦ ?_
    have hmem_dir : q - y ∈
        (line[ℝ, a, b] : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))).direction :=
      AffineSubspace.vsub_mem_direction hq_mem hy
    rw [_root_.direction_affineSpan, vectorSpan_pair_rev,
      Submodule.mem_span_singleton] at hmem_dir
    rcases hmem_dir with ⟨s, hs⟩
    have horth : ⟪p - q, q - y⟫ = 0 := by
      rw [← hs, real_inner_smul_right, vsub_eq_sub, hpq_inner, mul_zero]
    have hpy_sq : ‖p - y‖ ^ 2 = ‖p - q‖ ^ 2 + ‖q - y‖ ^ 2 := by
      rw [show p - y = (p - q) + (q - y) by abel, norm_add_sq_real, horth, mul_zero, add_zero]
    have hle_sq : ‖p - q‖ ^ 2 ≤ ‖p - y‖ ^ 2 := by
      nlinarith [sq_nonneg ‖q - y‖]
    rw [dist_eq_norm, dist_eq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle_sq
  rw [hinf_eq, dist_eq_norm, show p - q = (p - a) - t • (b - a) by
    rw [hq_eq, vadd_eq_add]; abel]
  have hsq : ‖(p - a) - t • (b - a)‖ ^ 2 =
      (((b - a) 0 * (p - a) 1 - (b - a) 1 * (p - a) 0) / dist a b) ^ 2 := by
    have hinner : ⟪(p - a) - t • (b - a), (p - a) - t • (b - a)⟫ =
        ‖p - a‖ ^ 2 - ⟪p - a, b - a⟫ ^ 2 / ‖b - a‖ ^ 2 := by
      have hexp : ⟪(p - a) - t • (b - a), (p - a) - t • (b - a)⟫ =
          ⟪p - a, p - a⟫ - 2 * t * ⟪p - a, b - a⟫ + t ^ 2 * ⟪b - a, b - a⟫ := by
        rw [inner_sub_left]
        rw [inner_sub_right (p - a), real_inner_smul_right]
        rw [inner_sub_right (t • (b - a)), real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_right, real_inner_comm (b - a) (p - a)]
        ring
      rw [hexp, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      dsimp [t]
      field_simp [hnorm_pos.ne']
      ring
    rw [← real_inner_self_eq_norm_sq, hinner, dist_eq_norm, norm_sub_rev a b]
    have hlag : ‖p - a‖ ^ 2 * ‖b - a‖ ^ 2 - ⟪p - a, b - a⟫ ^ 2 =
        ((b - a) 0 * (p - a) 1 - (b - a) 1 * (p - a) 0) ^ 2 := by
      rw [norm_sq_p2, norm_sq_p2, inner_p2]
      ring
    rw [div_pow, ← hlag]
    field_simp [hnorm_pos.ne']
  have hnonneg : 0 ≤ |(b - a) 0 * (p - a) 1 - (b - a) 1 * (p - a) 0| / dist a b :=
    div_nonneg (abs_nonneg _) dist_nonneg
  rw [div_pow, ← sq_abs ((b - a) 0 * (p - a) 1 - (b - a) 1 * (p - a) 0), ← div_pow] at hsq
  exact (sq_eq_sq₀ (norm_nonneg _) hnonneg).mp hsq

/-- Explicit incenter disk containment in a planar triangle: for any `a, b, p` with positive
perimeter `P = dist b p + dist p a + dist a b`, the side-length-weighted barycenter
`c = P⁻¹ • (dist b p • a + dist p a • b + dist a b • p)` lies in `convexHull ℝ {a, b, p}` and
the closed disk of radius `|(b - a) 0 * (p - a) 1 - (b - a) 1 * (p - a) 0| / P` centered at `c`
is contained in `convexHull ℝ {a, b, p}`. -/
theorem closedBall_inradius_triangle_subset (a b p : EuclideanSpace ℝ (Fin 2))
    (hP : 0 < dist b p + dist p a + dist a b) :
    let P := dist b p + dist p a + dist a b
    let Δ := |(b - a) 0 * (p - a) 1 - (b - a) 1 * (p - a) 0|
    let c := P⁻¹ • (dist b p • a + dist p a • b + dist a b • p)
    c ∈ convexHull ℝ ({a, b, p} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Metric.closedBall c (Δ / P) ⊆
        convexHull ℝ ({a, b, p} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro P Δ c
  have heq : c = (dist b p / P) • a + (dist p a / P) • b + (dist a b / P) • p := by
    ext i
    simp only [c, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  have hsum_w : dist b p / P + dist p a / P + dist a b / P = 1 := by
    rw [← add_div, ← add_div, div_self hP.ne']
  have hc_mem : c ∈ convexHull ℝ ({a, b, p} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [heq]
    exact affineCombination_three_mem_convexHull (div_nonneg dist_nonneg hP.le)
      (div_nonneg dist_nonneg hP.le) (div_nonneg dist_nonneg hP.le) hsum_w
  refine ⟨hc_mem, ?_⟩
  by_cases hΔ : Δ = 0
  · intro x hx
    rw [hΔ, zero_div, Metric.mem_closedBall, dist_le_zero] at hx
    rwa [hx]
  · have hΔ_pos : 0 < Δ := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hΔ)
    let det0 : ℝ := det2 (b - a) (p - a)
    have hdet0_abs : |det0| = Δ := by simp only [det0, det2, Δ]
    have hdet0_ne : det0 ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hdet0_abs
      exact hΔ_pos.ne' hdet0_abs.symm
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    let A₀ : ℝ := det2 (p - b) (x - b)
    let A₁ : ℝ := det2 (a - p) (x - p)
    let A₂ : ℝ := det2 (b - a) (x - a)
    have hA_sum : A₀ + A₁ + A₂ = det0 := bary_identity a b p x
    have hA_pt : A₀ • a + A₁ • b + A₂ • p = det0 • x := bary_point_identity a b p x
    have hx_comb : x = (A₀ / det0) • a + (A₁ / det0) • b + (A₂ / det0) • p := by
      have hsc : det0⁻¹ • (A₀ • a + A₁ • b + A₂ • p) = det0⁻¹ • (det0 • x) :=
        congrArg (det0⁻¹ • ·) hA_pt
      rw [smul_smul, inv_mul_cancel₀ hdet0_ne, one_smul] at hsc
      rw [← hsc, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
      simp only [div_eq_inv_mul]
    have hw_sum : A₀ / det0 + A₁ / det0 + A₂ / det0 = 1 := by
      field_simp [hdet0_ne]
      exact hA_sum
    have hAc0 : det2 (p - b) (c - b) = (dist b p / P) * det0 := by
      have hc1 : c - b = (dist b p / P) • (a - b) + (dist a b / P) • (p - b) := by
        ext i
        simp only [heq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination b i * hsum_w
      rw [hc1]
      simp only [det2, det0, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    have hAc1 : det2 (a - p) (c - p) = (dist p a / P) * det0 := by
      have hc1 : c - p = (dist b p / P) • (a - p) + (dist p a / P) • (b - p) := by
        ext i
        simp only [heq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination p i * hsum_w
      rw [hc1]
      simp only [det2, det0, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    have hAc2 : det2 (b - a) (c - a) = (dist a b / P) * det0 := by
      have hc1 : c - a = (dist p a / P) • (b - a) + (dist a b / P) • (p - a) := by
        ext i
        simp only [heq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination a i * hsum_w
      rw [hc1]
      simp only [det2, det0, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    have hdiff0 : |A₀ - det2 (p - b) (c - b)| ≤ dist b p * (Δ / P) := by
      have heq0 : A₀ - det2 (p - b) (c - b) = det2 (p - b) (x - c) := by
        simp only [A₀, det2, PiLp.sub_apply]
        ring
      rw [heq0]
      refine (abs_det2_le_norm_mul (p - b) (x - c)).trans ?_
      rw [← dist_eq_norm, dist_comm p b]
      exact mul_le_mul_of_nonneg_left hx dist_nonneg
    have hdiff1 : |A₁ - det2 (a - p) (c - p)| ≤ dist p a * (Δ / P) := by
      have heq1 : A₁ - det2 (a - p) (c - p) = det2 (a - p) (x - c) := by
        simp only [A₁, det2, PiLp.sub_apply]
        ring
      rw [heq1]
      refine (abs_det2_le_norm_mul (a - p) (x - c)).trans ?_
      rw [← dist_eq_norm, dist_comm a p]
      exact mul_le_mul_of_nonneg_left hx dist_nonneg
    have hdiff2 : |A₂ - det2 (b - a) (c - a)| ≤ dist a b * (Δ / P) := by
      have heq2 : A₂ - det2 (b - a) (c - a) = det2 (b - a) (x - c) := by
        simp only [A₂, det2, PiLp.sub_apply]
        ring
      rw [heq2]
      refine (abs_det2_le_norm_mul (b - a) (x - c)).trans ?_
      rw [← dist_eq_norm, dist_comm b a]
      exact mul_le_mul_of_nonneg_left hx dist_nonneg
    have hdiv_nonneg : ∀ {A : ℝ} {d : ℝ}, 0 ≤ d →
        |A - (d / P) * det0| ≤ d * (Δ / P) → 0 ≤ A / det0 := by
      intro A d hd hbound
      have hmul : |A - (d / P) * det0| ≤ (d / P) * |det0| := by
        rwa [hdet0_abs, show (d / P) * Δ = d * (Δ / P) by ring]
      rcases lt_or_gt_of_ne hdet0_ne with hneg | hpos
      · have hA_le : A ≤ 0 := by
          have := (abs_le.mp hmul).2
          rw [abs_of_neg hneg] at this
          linarith
        exact div_nonneg_of_nonpos hA_le hneg.le
      · have hA_ge : 0 ≤ A := by
          have := (abs_le.mp hmul).1
          rw [abs_of_pos hpos] at this
          linarith
        exact div_nonneg hA_ge hpos.le
    rw [hx_comb]
    refine affineCombination_three_mem_convexHull
      (hdiv_nonneg dist_nonneg (hAc0 ▸ hdiff0))
      (hdiv_nonneg dist_nonneg (hAc1 ▸ hdiff1))
      (hdiv_nonneg dist_nonneg (hAc2 ▸ hdiff2))
      hw_sum

/-- For a planar triangle `a, b, p` whose side lengths are at most `D = dist a b > 0` and whose
height from `p` perpendicular to `b - a` is at least `h ≥ 0`, the explicit side-length-weighted
incenter `c` lies in `convexHull ℝ {a, b, p}` and `Metric.closedBall c (h / 3) ⊆ convexHull ℝ
{a, b, p}`. -/
theorem closedBall_height_div_three_triangle_subset (a b p : EuclideanSpace ℝ (Fin 2))
    {D h : ℝ} (hD : 0 < D) (hab : dist a b = D) (hbp : dist b p ≤ D) (hpa : dist p a ≤ D)
    (hh : 0 ≤ h) (hheight : h * D ≤ |(b - a) 0 * (p - a) 1 - (b - a) 1 * (p - a) 0|) :
    let c := (dist b p + dist p a + dist a b)⁻¹ •
      (dist b p • a + dist p a • b + dist a b • p)
    c ∈ convexHull ℝ ({a, b, p} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Metric.closedBall c (h / 3) ⊆
        convexHull ℝ ({a, b, p} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hP_pos : 0 < dist b p + dist p a + dist a b := by
    have : 0 ≤ dist b p := dist_nonneg
    have : 0 ≤ dist p a := dist_nonneg
    linarith
  have hP_le : dist b p + dist p a + dist a b ≤ 3 * D := by linarith
  obtain ⟨hc_mem, hball⟩ := closedBall_inradius_triangle_subset a b p hP_pos
  refine ⟨hc_mem, ?_⟩
  have hr_le : h / 3 ≤ |(b - a) 0 * (p - a) 1 - (b - a) 1 * (p - a) 0| /
      (dist b p + dist p a + dist a b) := by
    have h1 : h / 3 = (h * D) / (3 * D) := by field_simp [hD.ne']
    rw [h1]
    exact (div_le_div_of_nonneg_left (mul_nonneg hh hD.le) hP_pos hP_le).trans
      (div_le_div_of_nonneg_right hheight hP_pos.le)
  exact (Metric.closedBall_subset_closedBall hr_le).trans hball

/-- Existential formulation of `Convex.closedBall_height_div_three_triangle_subset` using the
distance from `p` to the line through `a` and `b`. -/
theorem exists_closedBall_subset_of_triangle (a b p : EuclideanSpace ℝ (Fin 2))
    {D : ℝ} (hD : 0 < D) (hab : dist a b = D) (hbp : dist b p ≤ D) (hpa : dist p a ≤ D) :
    let h := Metric.infDist p (line[ℝ, a, b] : Set (EuclideanSpace ℝ (Fin 2)))
    ∃ c ∈ convexHull ℝ ({a, b, p} : Set (EuclideanSpace ℝ (Fin 2))),
      Metric.closedBall c (h / 3) ⊆
        convexHull ℝ ({a, b, p} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro h
  have hab_ne : a ≠ b := by
    intro heq
    rw [heq, dist_self] at hab
    linarith
  have hh_eq := infDist_line_eq_abs_det_div hab_ne p
  have hheight : h * D ≤ |(b - a) 0 * (p - a) 1 - (b - a) 1 * (p - a) 0| := by
    change Metric.infDist p (line[ℝ, a, b] : Set (EuclideanSpace ℝ (Fin 2))) * D ≤ _
    rw [hh_eq, hab, div_mul_cancel₀ _ hD.ne']
  obtain ⟨hc, hsub⟩ :=
    closedBall_height_div_three_triangle_subset a b p hD hab hbp hpa Metric.infDist_nonneg hheight
  exact ⟨_, hc, hsub⟩

/-! ### 2. Closure-to-interior ball transfer in the Euclidean plane -/

/-- If a convex set `K ⊆ EuclideanSpace ℝ (Fin 2)` satisfies `Metric.closedBall c r ⊆ closure K`
with `r > 0`, then `Metric.ball c r ⊆ K`. -/
theorem ball_subset_of_closedBall_closure {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex ℝ K) {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall c r ⊆ closure K) :
    Metric.ball c r ⊆ K := by
  let w₀ := c + mkP2 r 0
  let w₁ := c + mkP2 (-r) 0
  let w₂ := c + mkP2 0 r
  have hw₀ : w₀ ∈ closure K := hsub <| by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    have hsq : ‖mkP2 r 0‖ ^ 2 = r ^ 2 := by rw [norm_sq_p2]; simp
    exact ((sq_eq_sq₀ (norm_nonneg _) hr.le).mp hsq).le
  have hw₁ : w₁ ∈ closure K := hsub <| by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    have hsq : ‖mkP2 (-r) 0‖ ^ 2 = r ^ 2 := by rw [norm_sq_p2]; simp
    exact ((sq_eq_sq₀ (norm_nonneg _) hr.le).mp hsq).le
  have hw₂ : w₂ ∈ closure K := hsub <| by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    have hsq : ‖mkP2 0 r‖ ^ 2 = r ^ 2 := by rw [norm_sq_p2]; simp
    exact ((sq_eq_sq₀ (norm_nonneg _) hr.le).mp hsq).le
  have hδ : 0 < r / 8 := by positivity
  obtain ⟨p₀, hp₀K, hp₀d⟩ := Metric.mem_closure_iff.mp hw₀ (r / 8) hδ
  obtain ⟨p₁, hp₁K, hp₁d⟩ := Metric.mem_closure_iff.mp hw₁ (r / 8) hδ
  obtain ⟨p₂, hp₂K, hp₂d⟩ := Metric.mem_closure_iff.mp hw₂ (r / 8) hδ
  have hcoord : ∀ {x y : EuclideanSpace ℝ (Fin 2)},
      dist y x < r / 8 → ∀ i : Fin 2, |x i - y i| < r / 8 := by
    intro x y hxy i
    rw [dist_comm, dist_eq_norm] at hxy
    have hle : ‖(x - y) i‖ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) i
    simpa [Real.norm_eq_abs] using hle.trans_lt hxy
  have hp₀c := hcoord hp₀d
  have hp₁c := hcoord hp₁d
  have hp₂c := hcoord hp₂d
  have h0_lt : (p₁ - p₀) 0 < -7 * r / 4 := by
    have h1 := (abs_lt.mp (hp₀c 0)).1
    have h2 := (abs_lt.mp (hp₁c 0)).2
    have hw00 : w₀ 0 = c 0 + r := by simp [w₀]
    have hw10 : w₁ 0 = c 0 - r := by simp [w₁]; ring
    rw [hw00] at h1
    rw [hw10] at h2
    simp only [PiLp.sub_apply]
    linarith
  have h1_abs : |(p₁ - p₀) 1| < r / 4 := by
    have h1 := abs_lt.mp (hp₀c 1)
    have h2 := abs_lt.mp (hp₁c 1)
    have hw01 : w₀ 1 = c 1 := by simp [w₀]
    have hw11 : w₁ 1 = c 1 := by simp [w₁]
    rw [hw01] at h1
    rw [hw11] at h2
    rw [abs_lt]
    simp only [PiLp.sub_apply]
    constructor <;> linarith
  have h20_abs : |(p₂ - p₀) 0| < 5 * r / 4 := by
    have h1 := abs_lt.mp (hp₀c 0)
    have h2 := abs_lt.mp (hp₂c 0)
    have hw00 : w₀ 0 = c 0 + r := by simp [w₀]
    have hw20 : w₂ 0 = c 0 := by simp [w₂]
    rw [hw00] at h1
    rw [hw20] at h2
    rw [abs_lt]
    simp only [PiLp.sub_apply]
    constructor <;> linarith
  have h21_gt : 3 * r / 4 < (p₂ - p₀) 1 := by
    have h1 := (abs_lt.mp (hp₀c 1)).2
    have h2 := (abs_lt.mp (hp₂c 1)).1
    have hw01 : w₀ 1 = c 1 := by simp [w₀]
    have hw21 : w₂ 1 = c 1 + r := by simp [w₂]
    rw [hw01] at h1
    rw [hw21] at h2
    simp only [PiLp.sub_apply]
    linarith
  have hdet_neg : (p₁ - p₀) 0 * (p₂ - p₀) 1 - (p₁ - p₀) 1 * (p₂ - p₀) 0 < -(r ^ 2) := by
    have ht1 : (p₁ - p₀) 0 * (p₂ - p₀) 1 < (-7 * r / 4) * (3 * r / 4) := by
      have h3r : 0 < 3 * r / 4 := by positivity
      nlinarith
    have ht2 : |(p₁ - p₀) 1 * (p₂ - p₀) 0| < (r / 4) * (5 * r / 4) := by
      rw [abs_mul]
      exact mul_lt_mul'' h1_abs h20_abs (abs_nonneg _) (abs_nonneg _)
    have hlow := (abs_lt.mp ht2).1
    have hprod1 : (-7 * r / 4) * (3 * r / 4) = -21 / 16 * r ^ 2 := by ring
    have hprod2 : (r / 4) * (5 * r / 4) = 5 / 16 * r ^ 2 := by ring
    linarith
  have hΔ_pos : 0 < |(p₁ - p₀) 0 * (p₂ - p₀) 1 - (p₁ - p₀) 1 * (p₂ - p₀) 0| := by
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
    exact abs_pos.mpr (by linarith)
  have hp01_ne : p₀ ≠ p₁ := by
    intro h
    rw [h, sub_self, PiLp.zero_apply] at h0_lt
    linarith
  have hP_pos : 0 < dist p₁ p₂ + dist p₂ p₀ + dist p₀ p₁ := by
    have h01 : 0 < dist p₀ p₁ := dist_pos.mpr hp01_ne
    have : 0 ≤ dist p₁ p₂ := dist_nonneg
    have : 0 ≤ dist p₂ p₀ := dist_nonneg
    linarith
  obtain ⟨_, hball_tri⟩ := closedBall_inradius_triangle_subset p₀ p₁ p₂ hP_pos
  have hhull_sub : convexHull ℝ ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ K :=
    convexHull_min (by intro x hx; rcases hx with rfl | rfl | rfl <;> assumption) hK
  let cb := (dist p₁ p₂ + dist p₂ p₀ + dist p₀ p₁)⁻¹ •
    (dist p₁ p₂ • p₀ + dist p₂ p₀ • p₁ + dist p₀ p₁ • p₂)
  let rb := |(p₁ - p₀) 0 * (p₂ - p₀) 1 - (p₁ - p₀) 1 * (p₂ - p₀) 0| /
    (dist p₁ p₂ + dist p₂ p₀ + dist p₀ p₁)
  have hint_ball : Metric.ball cb rb ⊆ K :=
    Metric.ball_subset_closedBall.trans (hball_tri.trans hhull_sub)
  have hrad_pos : 0 < rb := div_pos hΔ_pos hP_pos
  have hmem_int : cb ∈ interior (Metric.ball cb rb) := by
    rw [Metric.isOpen_ball.interior_eq]
    exact Metric.mem_ball_self hrad_pos
  have hK_int : (interior K).Nonempty := ⟨cb, interior_mono hint_ball hmem_int⟩
  have hint_eq := hK.interior_closure_eq_interior_of_nonempty_interior hK_int
  have hball_int : Metric.ball c r ⊆ interior (closure K) := by
    rw [← Metric.isOpen_ball.interior_eq]
    exact interior_mono (Metric.ball_subset_closedBall.trans hsub)
  exact hball_int.trans (hint_eq ▸ interior_subset)

/-- Half-radius closed disk version of `Convex.ball_subset_of_closedBall_closure`: if a planar
convex set `K` has `Metric.closedBall c r ⊆ closure K` with `r > 0`, then
`Metric.closedBall c (r / 2) ⊆ K`. -/
theorem closedBall_half_subset_of_closedBall_closure
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : Convex ℝ K)
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall c r ⊆ closure K) :
    Metric.closedBall c (r / 2) ⊆ K :=
  (Metric.closedBall_subset_ball (by linarith)).trans
    (ball_subset_of_closedBall_closure hK hr hsub)

/-! ### 3. Planar convex diameter–inradius area bounds -/

private noncomputable def rotLin (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun y := mkP2 (u 0 * y 0 - u 1 * y 1) (u 1 * y 0 + u 0 * y 1)
  map_add' y z := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c y := by ext i; fin_cases i <;> simp <;> ring

private lemma rotLin_apply (u y : EuclideanSpace ℝ (Fin 2)) :
    rotLin u y = mkP2 (u 0 * y 0 - u 1 * y 1) (u 1 * y 0 + u 0 * y 1) := rfl

private noncomputable def rotEquiv {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    let uConj := mkP2 (u 0) (-u 1)
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    rw [← norm_sq_p2, hu, one_pow]
  { toLinearEquiv := LinearEquiv.ofLinearMap (rotLin u) (rotLin uConj)
      (by
        ext y i
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
          rotLin_apply, uConj]
        fin_cases i
        · simp; linear_combination (y 0) * hu_sq
        · simp; linear_combination (y 1) * hu_sq)
      (by
        ext y i
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
          rotLin_apply, uConj]
        fin_cases i
        · simp; linear_combination (y 0) * hu_sq
        · simp; linear_combination (y 1) * hu_sq)
    norm_map' := fun y ↦ by
      have hsq : ‖rotLin u y‖ ^ 2 = ‖y‖ ^ 2 := by
        rw [norm_sq_p2, norm_sq_p2, rotLin_apply]
        simp only [mkP2_zero, mkP2_one]
        nlinarith [hu_sq]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

private lemma rotEquiv_apply_basis0 {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (D : ℝ) :
    rotEquiv hu (mkP2 D 0) = D • u := by
  change rotLin u (mkP2 D 0) = D • u
  ext i
  rw [rotLin_apply]
  fin_cases i <;> simp <;> ring

private lemma volume_real_rect2 {a b c d : ℝ} (ha : a ≤ b) (hc : c ≤ d) :
    volume.real {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Icc a b ∧ y 1 ∈ Icc c d} =
      (b - a) * (d - c) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {y | y 0 ∈ Icc a b ∧ y 1 ∈ Icc c d}
  let f : Fin 2 → Set ℝ := ![Icc a b, Icc c d]
  have hpre : (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' (Set.univ.pi f) = S := by
    ext y
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, f, S, Set.mem_ofPred_eq]
  have hm : MeasurableSet (Set.univ.pi f) :=
    MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Icc
  have hvol : volume S = volume (Set.univ.pi f) := by
    rw [← hpre, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hm.nullMeasurableSet]
  rw [Measure.real_def, hvol, MeasureTheory.volume_pi_pi, Fin.prod_univ_two,
    ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def]
  simp [f, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr ha),
    max_eq_left (sub_nonneg.mpr hc)]

/-- If a nonempty compact convex set `K ⊆ EuclideanSpace ℝ (Fin 2)` contains no closed disk of
radius `r > 0`, then `volume.real K ≤ 6 * Metric.diam K * r`. -/
theorem volume_real_le_six_mul_diam_of_isCompact_no_closedBall
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K) {r : ℝ} (hr : 0 < r)
    (hno : ¬ ∃ c, Metric.closedBall c r ⊆ K) :
    volume.real K ≤ 6 * Metric.diam K * r := by
  by_cases hD0 : Metric.diam K = 0
  · rw [hD0, mul_zero, zero_mul]
    have hsubsing : K.Subsingleton := fun x hx y hy ↦ by
      have hd : dist x y ≤ Metric.diam K := Metric.dist_le_diam_of_mem hK_comp.isBounded hx hy
      rw [hD0] at hd
      exact dist_le_zero.mp hd
    rcases hK_ne with ⟨x₀, hx₀⟩
    have hK_eq : K = {x₀} := hsubsing.eq_singleton_of_mem hx₀
    have hvol0 : volume K = 0 := by rw [hK_eq, measure_singleton]
    rw [Measure.real_def, hvol0, ENNReal.toReal_zero]
  · have hD_pos : 0 < Metric.diam K :=
      lt_of_le_of_ne Metric.diam_nonneg (Ne.symm hD0)
    let D := Metric.diam K
    change 0 < D at hD_pos
    have hKK_comp : IsCompact (K ×ˢ K) := hK_comp.prod hK_comp
    have hKK_ne : (K ×ˢ K).Nonempty := hK_ne.prod hK_ne
    have hcont : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ dist p.1 p.2) (K ×ˢ K) :=
      continuous_dist.continuousOn
    obtain ⟨⟨a, b⟩, hab_mem, hab_max⟩ := hKK_comp.exists_isMaxOn hKK_ne hcont
    have hab_dist : dist a b = D := by
      refine le_antisymm (Metric.dist_le_diam_of_mem hK_comp.isBounded hab_mem.1 hab_mem.2) ?_
      refine Metric.diam_le_of_forall_dist_le dist_nonneg fun x hx y hy ↦ ?_
      exact @hab_max (x, y) ⟨hx, hy⟩
    let u : EuclideanSpace ℝ (Fin 2) := D⁻¹ • (b - a)
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hD_pos.le), ← dist_eq_norm,
        dist_comm b a, hab_dist, inv_mul_cancel₀ hD_pos.ne']
    let Φ := rotEquiv hu_norm
    let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ Φ.symm (x - a)
    have hT_iso : Isometry T :=
      Isometry.of_dist_eq fun x y ↦ by
        dsimp [T]
        rw [dist_eq_norm, ← map_sub Φ.symm, Φ.symm.norm_map, sub_sub_sub_cancel_right,
          ← dist_eq_norm]
    let K' : Set (EuclideanSpace ℝ (Fin 2)) := T '' K
    have hK'_conv : Convex ℝ K' := by
      intro x hx y hy c₁ c₂ hc₁ hc₂ hsum
      rcases hx with ⟨x₀, hx₀, rfl⟩
      rcases hy with ⟨y₀, hy₀, rfl⟩
      refine ⟨c₁ • x₀ + c₂ • y₀, hK_conv hx₀ hy₀ hc₁ hc₂ hsum, ?_⟩
      dsimp [T]
      rw [show c₁ • x₀ + c₂ • y₀ - a = c₁ • (x₀ - a) + c₂ • (y₀ - a) by
        ext i
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination (a i) * hsum]
      simp [map_add, map_smul]
    have hK'_diam : Metric.diam K' = D := hT_iso.diam_image K
    have hK'_bdd : Bornology.IsBounded K' :=
      hT_iso.lipschitzWith.isBounded_image hK_comp.isBounded
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K' := ⟨a, hab_mem.1, by simp [T]⟩
    let b' := mkP2 D 0
    have hb'_mem : b' ∈ K' := by
      refine ⟨b, hab_mem.2, ?_⟩
      apply Φ.injective
      dsimp [T, b']
      rw [Φ.apply_symm_apply, rotEquiv_apply_basis0]
      simp only [u, smul_smul, mul_inv_cancel₀ hD_pos.ne', one_smul]
    have hK'_no : ¬ ∃ c, Metric.closedBall c r ⊆ K' := by
      rintro ⟨c, hc⟩
      refine hno ⟨a + Φ c, fun x hx ↦ ?_⟩
      have hx' : T x ∈ Metric.closedBall c r := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
        have hnorm : ‖T x - c‖ = ‖x - (a + Φ c)‖ := by
          dsimp [T]
          rw [← Φ.norm_map, map_sub, Φ.apply_symm_apply]
          congr 1
          abel
        rwa [hnorm]
      rcases hc hx' with ⟨z, hzK, hzx⟩
      have hxz : x = z := by
        have h1 : z - a = x - a := by simpa [T] using congrArg Φ hzx
        exact (sub_left_inj.mp h1).symm
      exact hxz ▸ hzK
    let R : Set (EuclideanSpace ℝ (Fin 2)) :=
      {y | y 0 ∈ Icc 0 D ∧ y 1 ∈ Icc (-3 * r) (3 * r)}
    have hK'_sub : K' ⊆ R := by
      intro y hy
      have hy0_dist : dist y 0 ≤ D := by
        simpa [hK'_diam] using Metric.dist_le_diam_of_mem hK'_bdd hy h0_mem
      have hyb_dist : dist y b' ≤ D := by
        simpa [hK'_diam] using Metric.dist_le_diam_of_mem hK'_bdd hy hb'_mem
      have hy0_sq : y 0 ^ 2 + y 1 ^ 2 ≤ D ^ 2 := by
        rw [← norm_sq_p2]
        exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [dist_zero_right] using hy0_dist) 2
      have hyb_sq : (y 0 - D) ^ 2 + y 1 ^ 2 ≤ D ^ 2 := by
        have hsq : ‖y - b'‖ ^ 2 ≤ D ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (by rwa [← dist_eq_norm]) 2
        simpa [norm_sq_p2, b'] using hsq
      have hy0_nonneg : 0 ≤ y 0 := by
        by_contra hlt
        push Not at hlt
        nlinarith [sq_nonneg (y 1)]
      have hy0_le : y 0 ≤ D := by
        by_contra hgt
        push Not at hgt
        nlinarith [sq_nonneg (y 1)]
      have htri := closedBall_height_div_three_triangle_subset 0 b' y hD_pos
        (by rw [dist_zero_left, ← sq_eq_sq₀ (norm_nonneg _) hD_pos.le, norm_sq_p2]; simp [b'])
        (by rw [dist_comm]; exact hyb_dist) hy0_dist (abs_nonneg (y 1))
        (by
          have heq : |(b' - 0) 0 * (y - 0) 1 - (b' - 0) 1 * (y - 0) 0| = |y 1| * D := by
            simp only [sub_zero, b', mkP2_zero, mkP2_one, zero_mul, abs_mul, mul_comm]
            rw [abs_of_pos hD_pos]
          rw [heq])
      have hhull : convexHull ℝ ({0, b', y} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ K' :=
        convexHull_min (by intro z hz; rcases hz with rfl | rfl | rfl <;> assumption) hK'_conv
      have hy1_lt : |y 1| < 3 * r := by
        by_contra hge
        push Not at hge
        have hsub_r : Metric.closedBall _ r ⊆
            convexHull ℝ ({0, b', y} : Set (EuclideanSpace ℝ (Fin 2))) :=
          (Metric.closedBall_subset_closedBall (by linarith)).trans htri.2
        exact hK'_no ⟨_, hsub_r.trans hhull⟩
      have hy1_mem : y 1 ∈ Icc (-3 * r) (3 * r) := by
        have := abs_le.mp hy1_lt.le
        exact ⟨by linarith, by linarith⟩
      exact ⟨⟨hy0_nonneg, hy0_le⟩, hy1_mem⟩
    have hvol_K' : volume K' = volume K := by
      have himg : K' = Φ ⁻¹' ((fun w : EuclideanSpace ℝ (Fin 2) ↦ a + w) ⁻¹' K) := by
        ext z
        simp only [K', T, Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨w, hw, hzw⟩
          have h1 := congrArg Φ hzw
          rw [Φ.apply_symm_apply] at h1
          have hw_eq : a + Φ z = w := by rw [← h1]; abel
          rwa [hw_eq]
        · intro hz
          exact ⟨a + Φ z, hz, by simp⟩
      rw [himg, Φ.measurePreserving.measure_preimage_emb Φ.toHomeomorph.measurableEmbedding,
        MeasureTheory.measure_preimage_add volume a K]
    have hvol_R_fin : volume R ≠ ⊤ := by
      let S : Set (EuclideanSpace ℝ (Fin 2)) := R
      let f : Fin 2 → Set ℝ := ![Icc 0 D, Icc (-3 * r) (3 * r)]
      have hpre : (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' (Set.univ.pi f) = S := by
        ext y
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Fin.forall_fin_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, f, S, R, Set.mem_ofPred_eq]
      have hm : MeasurableSet (Set.univ.pi f) :=
        MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Icc
      rw [show R = S from rfl, ← hpre,
        (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hm.nullMeasurableSet,
        MeasureTheory.volume_pi_pi, Fin.prod_univ_two]
      exact ENNReal.mul_ne_top (by simp [f]) (by simp [f])
    have hmono : volume.real K' ≤ volume.real R := measureReal_mono hK'_sub hvol_R_fin
    have hvol_K_eq : volume.real K = volume.real K' := by simp [Measure.real_def, hvol_K']
    have hR_eq : volume.real R = 6 * D * r := by
      rw [volume_real_rect2 hD_pos.le (by linarith)]
      ring
    linarith

/-- If a nonempty bounded convex set `K ⊆ EuclideanSpace ℝ (Fin 2)` contains no closed disk of
radius `r > 0`, then `volume.real K ≤ 6 * Metric.diam K * r`. -/
theorem volume_real_le_six_mul_diam_of_isBounded_no_closedBall
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_ne : K.Nonempty) (hK_bdd : Bornology.IsBounded K)
    (hK_conv : Convex ℝ K) {r : ℝ} (hr : 0 < r)
    (hno : ¬ ∃ c, Metric.closedBall c r ⊆ K) :
    volume.real K ≤ 6 * Metric.diam K * r := by
  have hcl_fin : volume (closure K) ≠ ⊤ := hK_bdd.isCompact_closure.measure_lt_top.ne
  have hle_eps : ∀ ε : ℝ, 0 < ε → volume.real K ≤ 6 * Metric.diam K * (r + ε) := by
    intro ε hε
    have hno_cl : ¬ ∃ c, Metric.closedBall c (r + ε) ⊆ closure K := by
      rintro ⟨c, hc⟩
      have hball : Metric.ball c (r + ε) ⊆ K :=
        ball_subset_of_closedBall_closure hK_conv (by linarith) hc
      exact hno ⟨c, (Metric.closedBall_subset_ball (by linarith)).trans hball⟩
    have hbound := volume_real_le_six_mul_diam_of_isCompact_no_closedBall hK_ne.closure
      hK_bdd.isCompact_closure hK_conv.closure (by linarith) hno_cl
    rw [Metric.diam_closure] at hbound
    exact (measureReal_mono subset_closure hcl_fin).trans hbound
  by_contra hlt
  push Not at hlt
  have hD_pos : 0 < Metric.diam K := by
    by_contra hle0
    push Not at hle0
    have hD0 : Metric.diam K = 0 := le_antisymm hle0 Metric.diam_nonneg
    have hsubsing : K.Subsingleton := fun x hx y hy ↦ by
      have hd : dist x y ≤ Metric.diam K := Metric.dist_le_diam_of_mem hK_bdd hx hy
      rw [hD0] at hd
      exact dist_le_zero.mp hd
    rcases hK_ne with ⟨x₀, hx₀⟩
    have hK_eq : K = {x₀} := hsubsing.eq_singleton_of_mem hx₀
    have hvol0 : volume.real K = 0 := by
      rw [hK_eq, Measure.real_def, measure_singleton, ENNReal.toReal_zero]
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (Metric.diam_nonneg (s := K)))
      hr.le]
  let ε : ℝ := (volume.real K - 6 * Metric.diam K * r) / (12 * Metric.diam K)
  have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
  have h1 := hle_eps ε hε_pos
  have h2 : 6 * Metric.diam K * ε = (volume.real K - 6 * Metric.diam K * r) / 2 := by
    dsimp [ε]
    field_simp [hD_pos.ne']
    ring
  linarith

/-- If a nonempty bounded convex set `K ⊆ EuclideanSpace ℝ (Fin 2)` contains no closed disk of
radius `r > 0`, then `volume.real K ≤ 12 * Metric.diam K * r`. -/
theorem volume_real_le_twelve_mul_diam_of_isBounded_no_closedBall
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_ne : K.Nonempty) (hK_bdd : Bornology.IsBounded K)
    (hK_conv : Convex ℝ K) {r : ℝ} (hr : 0 < r)
    (hno : ¬ ∃ c, Metric.closedBall c r ⊆ K) :
    volume.real K ≤ 12 * Metric.diam K * r := by
  have h6 := volume_real_le_six_mul_diam_of_isBounded_no_closedBall hK_ne hK_bdd hK_conv hr hno
  have hnonneg : 0 ≤ 6 * Metric.diam K * r :=
    mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) Metric.diam_nonneg) hr.le
  linarith

/-! ### 4. Non-vacuity and sharpness witnesses -/

/-- Triangle inradius witness: for `a = (0, 0)`, `b = (1, 0)`, `p = (1/2, 1/2)`, the explicit
barycentric incenter lies in `convexHull ℝ {a, b, p}` and the closed disk of radius `1/6` around it
is contained in `convexHull ℝ {a, b, p}`. -/
theorem closedBall_triangle_witness_subset :
    let a : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0]
    let b : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    let p : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 2, 1 / 2]
    let c := (dist b p + dist p a + dist a b)⁻¹ •
      (dist b p • a + dist p a • b + dist a b • p)
    c ∈ convexHull ℝ ({a, b, p} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Metric.closedBall c (1 / 6) ⊆
        convexHull ℝ ({a, b, p} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro a b p c
  have ha : a = mkP2 0 0 := rfl
  have hb : b = mkP2 1 0 := rfl
  have hp : p = mkP2 (1 / 2) (1 / 2) := rfl
  have hab : dist a b = 1 := by
    rw [← sq_eq_sq₀ dist_nonneg zero_le_one, dist_eq_norm, norm_sq_p2, ha, hb]
    simp
  have hbp : dist b p ≤ 1 := by
    rw [← sq_le_sq₀ dist_nonneg zero_le_one, dist_eq_norm, norm_sq_p2, hb, hp]
    simp
    norm_num
  have hpa : dist p a ≤ 1 := by
    rw [← sq_le_sq₀ dist_nonneg zero_le_one, dist_eq_norm, norm_sq_p2, hp, ha]
    simp
    norm_num
  have hheight : (1 / 2 : ℝ) * 1 ≤ |(b - a) 0 * (p - a) 1 - (b - a) 1 * (p - a) 0| := by
    rw [ha, hb, hp]
    simp only [PiLp.sub_apply, mkP2_zero, mkP2_one]
    norm_num
  have hres := closedBall_height_div_three_triangle_subset a b p one_pos hab hbp hpa
    (by norm_num) hheight
  rw [show (1 / 2 : ℝ) / 3 = 1 / 6 by norm_num] at hres
  exact hres

/-- Thin compact rectangle sharpness witness: for `0 < δ ≤ 1`, the rectangle `[0, 1] × [0, δ]`
has `volume.real = δ`, contains no closed disk of radius `δ`, and satisfies
`volume.real R ≤ 6 * Metric.diam R * δ`. -/
theorem volume_real_thinRect_witness {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let R : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 0 δ}
    volume.real R = δ ∧ (¬ ∃ c, Metric.closedBall c δ ⊆ R) ∧
      volume.real R ≤ 6 * Metric.diam R * δ := by
  intro R
  have hvol : volume.real R = δ := by
    rw [volume_real_rect2 zero_le_one hδ0.le]
    ring
  have hno : ¬ ∃ c, Metric.closedBall c δ ⊆ R := by
    rintro ⟨c, hc⟩
    have hp1 : c + mkP2 0 δ ∈ Metric.closedBall c δ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      have hsq : ‖mkP2 0 δ‖ ^ 2 = δ ^ 2 := by rw [norm_sq_p2]; simp
      exact ((sq_eq_sq₀ (norm_nonneg _) hδ0.le).mp hsq).le
    have hp2 : c + mkP2 0 (-δ) ∈ Metric.closedBall c δ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      have hsq : ‖mkP2 0 (-δ)‖ ^ 2 = δ ^ 2 := by rw [norm_sq_p2]; simp
      exact ((sq_eq_sq₀ (norm_nonneg _) hδ0.le).mp hsq).le
    have h1 := (hc hp1).2.2
    have h2 := (hc hp2).2.1
    simp only [PiLp.add_apply, mkP2_one] at h1 h2
    linarith
  have hR_ne : R.Nonempty := ⟨0, ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, hδ0.le⟩⟩⟩
  have hR_bdd : Bornology.IsBounded R := by
    rw [Metric.isBounded_iff]
    refine ⟨2, fun x hx y hy ↦ ?_⟩
    rw [dist_eq_norm]
    have hx_sq : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 ≤ 2 ^ 2 := by
      have hx0 := hx.1; have hx1 := hx.2; have hy0 := hy.1; have hy1 := hy.2
      have hd0 : |x 0 - y 0| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hx0.1, hy0.2], by linarith [hx0.2, hy0.1]⟩
      have hd1 : |x 1 - y 1| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hx1.1, hy1.2], by linarith [hx1.2, hy1.1]⟩
      have h0sq : (x 0 - y 0) ^ 2 ≤ 1 := by nlinarith [abs_le.mp hd0]
      have h1sq : (x 1 - y 1) ^ 2 ≤ 1 := by nlinarith [abs_le.mp hd1]
      linarith
    have hsq : ‖x - y‖ ^ 2 ≤ 2 ^ 2 := by
      rw [norm_sq_p2]
      simpa [PiLp.sub_apply] using hx_sq
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hR_closed : IsClosed R := by
    have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    exact (isClosed_Icc.preimage h0).inter (isClosed_Icc.preimage h1)
  have hR_comp : IsCompact R :=
    Metric.isCompact_of_isClosed_isBounded hR_closed hR_bdd
  have hR_conv : Convex ℝ R := by
    intro x hx y hy a b ha hb hab
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · nlinarith [hx.1.1, hy.1.1]
    · nlinarith [hx.1.2, hy.1.2, hab]
    · nlinarith [hx.2.1, hy.2.1]
    · nlinarith [hx.2.2, hy.2.2, hab]
  exact ⟨hvol, hno,
    volume_real_le_six_mul_diam_of_isCompact_no_closedBall hR_ne hR_comp hR_conv hδ0 hno⟩

/-- Open unit square witness for `Convex.closedBall_half_subset_of_closedBall_closure` and
`Convex.volume_real_le_twelve_mul_diam_of_isBounded_no_closedBall`. -/
theorem ball_openUnitSquare_witness :
    let U : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Ioo 0 1 ∧ x 1 ∈ Ioo 0 1}
    let center : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 2, 1 / 2]
    Metric.closedBall center (1 / 4) ⊆ U ∧
      volume.real U ≤ 12 * Metric.diam U * 1 := by
  intro U center
  have hcenter : center = mkP2 (1 / 2) (1 / 2) := rfl
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hy
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1
        simpa using hx
      · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        · nlinarith [hx.1.1, hy.1.1]
        · nlinarith [hx.1.2, hy.1.2, hab]
        · nlinarith [hx.2.1, hy.2.1]
        · nlinarith [hx.2.2, hy.2.2, hab]
  have hcl_sub : Metric.closedBall center (1 / 2) ⊆ closure U := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm, hcenter] at hx
    have hx0 : x 0 ∈ Icc 0 1 := by
      have hle : |(x - mkP2 (1 / 2) (1 / 2)) 0| ≤ ‖x - mkP2 (1 / 2) (1 / 2)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - mkP2 (1 / 2) (1 / 2)) 0
      have h1 := abs_le.mp (hle.trans hx)
      simp only [PiLp.sub_apply, mkP2_zero] at h1
      exact ⟨by linarith, by linarith⟩
    have hx1 : x 1 ∈ Icc 0 1 := by
      have hle : |(x - mkP2 (1 / 2) (1 / 2)) 1| ≤ ‖x - mkP2 (1 / 2) (1 / 2)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - mkP2 (1 / 2) (1 / 2)) 1
      have h1 := abs_le.mp (hle.trans hx)
      simp only [PiLp.sub_apply, mkP2_one] at h1
      exact ⟨by linarith, by linarith⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (1 / 4) (ε / 4)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_le1 : δ ≤ 1 / 4 := min_le_left _ _
    have hδ_le2 : δ ≤ ε / 4 := min_le_right _ _
    let p : EuclideanSpace ℝ (Fin 2) :=
      (1 - δ) • x + δ • mkP2 (1 / 2) (1 / 2)
    refine ⟨p, ?_, ?_⟩
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
        simp only [p, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkP2_zero, mkP2_one]
      · nlinarith [hx0.1, hδ_pos, hδ_le1]
      · nlinarith [hx0.2, hδ_pos, hδ_le1]
      · nlinarith [hx1.1, hδ_pos, hδ_le1]
      · nlinarith [hx1.2, hδ_pos, hδ_le1]
    · have hdiff : x - p = δ • (x - mkP2 (1 / 2) (1 / 2)) := by
        dsimp [p]
        ext i
        fin_cases i <;> simp <;> ring
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hδ_pos.le]
      nlinarith
  have hhalf := closedBall_half_subset_of_closedBall_closure hU_conv (by norm_num : (0 : ℝ) < 1 / 2)
    hcl_sub
  rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at hhalf
  have hU_ne : U.Nonempty := ⟨mkP2 (1 / 2) (1 / 2), by norm_num [U]⟩
  have hU_bdd : Bornology.IsBounded U := by
    rw [Metric.isBounded_iff]
    refine ⟨2, fun x hx y hy ↦ ?_⟩
    rw [dist_eq_norm]
    have hx_sq : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 ≤ 2 ^ 2 := by
      have hd0 : |x 0 - y 0| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hx.1.1, hy.1.2], by linarith [hx.1.2, hy.1.1]⟩
      have hd1 : |x 1 - y 1| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hx.2.1, hy.2.2], by linarith [hx.2.2, hy.2.1]⟩
      have h0sq : (x 0 - y 0) ^ 2 ≤ 1 := by nlinarith [abs_le.mp hd0]
      have h1sq : (x 1 - y 1) ^ 2 ≤ 1 := by nlinarith [abs_le.mp hd1]
      linarith
    have hsq : ‖x - y‖ ^ 2 ≤ 2 ^ 2 := by
      rw [norm_sq_p2]
      simpa [PiLp.sub_apply] using hx_sq
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hno : ¬ ∃ c, Metric.closedBall c 1 ⊆ U := by
    rintro ⟨c, hc⟩
    have hp1 : c + mkP2 1 0 ∈ Metric.closedBall c 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      have hsq : ‖mkP2 1 0‖ ^ 2 = 1 ^ 2 := by rw [norm_sq_p2]; simp
      exact ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq).le
    have hp2 : c + mkP2 (-1) 0 ∈ Metric.closedBall c 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      have hsq : ‖mkP2 (-1) 0‖ ^ 2 = 1 ^ 2 := by rw [norm_sq_p2]; simp
      exact ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq).le
    have h1 := (hc hp1).1.2
    have h2 := (hc hp2).1.1
    simp only [PiLp.add_apply, mkP2_zero] at h1 h2
    linarith
  exact ⟨hhalf,
    volume_real_le_twelve_mul_diam_of_isBounded_no_closedBall hU_ne hU_bdd hU_conv one_pos hno⟩

end Convex
