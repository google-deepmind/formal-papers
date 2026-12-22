module

public import PaperLib.Geometry.SpherePacking.BlichfeldtCounting
public import PaperLib.Geometry.SpherePacking.InterstitialHole

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Truncated Planar Voronoi Cells and Thue's Lattice Packing Bound

Truncated planar Voronoi cells at circumradius `1 / √3`, Thue's single-cell area lower bound
`√3 / 2` via three-sphere interstitial rigidity (`InterstitialHole`) and polar integration, finite
box counting for `1`-separated planar point sets, and the exact two-dimensional lattice
sphere-packing density `Δ_{\mathrm{lat}}(2) = π / (2√3)`.

## Main declarations

- **Truncated planar Voronoi cells**: `EuclideanGeometry.truncatedVoronoiCell`,
  `EuclideanGeometry.truncatedVoronoiCell_def`, `EuclideanGeometry.mem_truncatedVoronoiCell_iff`,
  `EuclideanGeometry.isOpen_truncatedVoronoiCell`,
  `EuclideanGeometry.pairwiseDisjoint_truncatedVoronoiCell`,
  `EuclideanGeometry.truncatedVoronoiCell_subset_box`,
  `EuclideanGeometry.measure_real_truncatedVoronoiCell_ge`.
- **Planar box counting and lattice density**:
  `EuclideanGeometry.ncard_le_of_isSeparated_subset_box`,
  `EuclideanGeometry.latticePackingDensity_two_eq`.

## References

* Alon Agin, *Constructing Displacement Vectors*, arXiv:2308.03049 (2023) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace EuclideanGeometry

open Filter MeasureTheory Metric Set
open scoped ENNReal Matrix Pointwise Real Topology

/-! ### Truncated planar Voronoi cells -/

section TruncatedVoronoi

/-- The truncated Voronoi cell of `x` relative to a subset `X ⊆ ℝ²`, intersected with the open
disk of radius `1 / √3` centered at `x`. -/
noncomputable def truncatedVoronoiCell (X : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | dist z x < 1 / Real.sqrt 3 ∧ ∀ y ∈ X, y ≠ x → dist z x < dist z y}

/-- Definitional unfolding of `truncatedVoronoiCell`. -/
theorem truncatedVoronoiCell_def (X : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    truncatedVoronoiCell X x =
      {z | dist z x < 1 / Real.sqrt 3 ∧ ∀ y ∈ X, y ≠ x → dist z x < dist z y} := rfl

/-- Membership characterization for `truncatedVoronoiCell`. -/
@[simp, grind =]
theorem mem_truncatedVoronoiCell_iff {X : Set (EuclideanSpace ℝ (Fin 2))}
    {x z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ truncatedVoronoiCell X x ↔
      dist z x < 1 / Real.sqrt 3 ∧ ∀ y ∈ X, y ≠ x → dist z x < dist z y := Iff.rfl

/-- For every finite set `X ⊆ ℝ²` and every `x : ℝ²`, `truncatedVoronoiCell X x` is open. -/
theorem isOpen_truncatedVoronoiCell {X : Set (EuclideanSpace ℝ (Fin 2))} (hX : X.Finite)
    (x : EuclideanSpace ℝ (Fin 2)) : IsOpen (truncatedVoronoiCell X x) := by
  have hEq : truncatedVoronoiCell X x =
      Metric.ball x (1 / Real.sqrt 3) ∩ ⋂ y ∈ (hX.toFinset.erase x),
        {z : EuclideanSpace ℝ (Fin 2) | dist z x < dist z y} := by
    ext z
    simp only [mem_truncatedVoronoiCell_iff, mem_inter_iff, Metric.mem_ball, mem_iInter,
      Finset.mem_erase, hX.mem_toFinset, mem_ofPred_eq, and_imp]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun y hy1 hy2 ↦ h2 y hy2 hy1⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun y hy1 hy2 ↦ h2 y hy2 hy1⟩⟩
  rw [hEq]
  refine Metric.isOpen_ball.inter (isOpen_biInter_finset fun y _ ↦ ?_)
  exact isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)

/-- Distinct points of `X` have pairwise disjoint truncated Voronoi cells. -/
theorem pairwiseDisjoint_truncatedVoronoiCell (X : Set (EuclideanSpace ℝ (Fin 2))) :
    X.PairwiseDisjoint (truncatedVoronoiCell X) := by
  intro x₁ hx₁ x₂ hx₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro z hz₁ hz₂
  have h12 : dist z x₁ < dist z x₂ := hz₁.2 x₂ hx₂ hne.symm
  have h21 : dist z x₂ < dist z x₁ := hz₂.2 x₁ hx₁ hne
  linarith

/-- If `X` lies in `[-R, R]²`, every truncated Voronoi cell `truncatedVoronoiCell X x` for `x ∈ X`
lies inside `[-(R + 1 / √3), R + 1 / √3]²`. -/
theorem truncatedVoronoiCell_subset_box {X : Set (EuclideanSpace ℝ (Fin 2))} {R : ℝ}
    (hX : ∀ x ∈ X, |x 0| ≤ R ∧ |x 1| ≤ R) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ X) :
    truncatedVoronoiCell X x ⊆
      {z : EuclideanSpace ℝ (Fin 2) |
        |z 0| ≤ R + 1 / Real.sqrt 3 ∧ |z 1| ≤ R + 1 / Real.sqrt 3} := by
  intro z hz
  have hsub : ∀ i : Fin 2, |z i - x i| < 1 / Real.sqrt 3 := fun i ↦ by
    have hi : |z i - x i| ≤ dist z x := by
      simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (z - x) i
    exact hi.trans_lt hz.1
  have hxR := hX x hx
  refine ⟨?_, ?_⟩
  · have htri := abs_add_le (z 0 - x 0) (x 0)
    have h0 : z 0 - x 0 + x 0 = z 0 := by ring
    rw [h0] at htri
    linarith [hsub 0, hxR.1]
  · have htri := abs_add_le (z 1 - x 1) (x 1)
    have h1 : z 1 - x 1 + x 1 = z 1 := by ring
    rw [h1] at htri
    linarith [hsub 1, hxR.2]

private lemma sqrt_three_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

private lemma exists_polar_planar {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    ∃ φ : ℝ, v 0 = ‖v‖ * Real.cos φ ∧ v 1 = ‖v‖ * Real.sin φ := by
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnorm_sq : v 0 ^ 2 + v 1 ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
  let x : ℝ := v 0 / ‖v‖
  let y : ℝ := v 1 / ‖v‖
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    dsimp only [x, y]
    rw [div_pow, div_pow, ← add_div, hnorm_sq, div_self (sq_pos_of_pos hnorm_pos).ne']
  have hx_ge : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hx_le : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hsin_sq : Real.sin (Real.arccos x) ^ 2 = y ^ 2 := by
    rw [Real.sin_arccos, Real.sq_sqrt (by nlinarith)]; linarith
  by_cases hy : 0 ≤ y
  · refine ⟨Real.arccos x, ?_, ?_⟩
    · rw [Real.cos_arccos hx_ge hx_le]; dsimp only [x]; field_simp [hnorm_pos.ne']
    · have hsin_eq : Real.sin (Real.arccos x) = y := by
        nlinarith [Real.sin_arccos x ▸ Real.sqrt_nonneg (1 - x ^ 2)]
      rw [hsin_eq]; dsimp only [y]; field_simp [hnorm_pos.ne']
  · push Not at hy
    refine ⟨-Real.arccos x, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos hx_ge hx_le]; dsimp only [x]; field_simp [hnorm_pos.ne']
    · have hsin_eq : Real.sin (Real.arccos x) = -y := by
        nlinarith [Real.sin_arccos x ▸ Real.sqrt_nonneg (1 - x ^ 2)]
      rw [Real.sin_neg, hsin_eq, neg_neg]; dsimp only [y]; field_simp [hnorm_pos.ne']

private noncomputable def planeEquiv : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma planeEquiv_apply (p : ℝ × ℝ) : planeEquiv p = WithLp.toLp 2 ![p.1, p.2] := by
  ext i
  fin_cases i <;> rfl

private lemma continuous_planeEquiv : Continuous planeEquiv := by
  have hfun : (planeEquiv : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) =
      fun p ↦ WithLp.toLp 2 ![p.1, p.2] := funext planeEquiv_apply
  rw [hfun]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · simpa using continuous_fst
  · simpa using continuous_snd

private lemma measurePreserving_planeEquiv : MeasurePreserving planeEquiv volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

private lemma dist_polar_gt_iff {d r θ α : ℝ} (hr : 0 < r) (hd : 0 < d) :
    r < dist (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ])
        (WithLp.toLp 2 ![d * Real.cos α, d * Real.sin α]) ↔
      r * Real.cos (θ - α) < d / 2 := by
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![d * Real.cos α, d * Real.sin α]
  have hsq_lt : r < dist u v ↔ r ^ 2 < dist u v ^ 2 :=
    ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith [dist_nonneg (x := u) (y := v)]⟩
  have hdv : dist u v ^ 2 = r ^ 2 - 2 * r * d * Real.cos (θ - α) + d ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [u, v, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have hcs1 := Real.cos_sq_add_sin_sq θ
    have hcs2 := Real.cos_sq_add_sin_sq α
    rw [Real.cos_sub]
    change (r * Real.cos θ - d * Real.cos α) ^ 2 + (r * Real.sin θ - d * Real.sin α) ^ 2 = _
    nlinarith
  rw [hsq_lt, hdv]
  set c : ℝ := r * Real.cos (θ - α)
  have heq : r ^ 2 - 2 * r * d * Real.cos (θ - α) + d ^ 2 = r ^ 2 - 2 * d * c + d ^ 2 := by
    dsimp only [c]; ring
  rw [heq]
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    nlinarith
  · intro h
    nlinarith

private lemma lintegral_Ioi_lt_ofReal_mul {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * (if r < a then (1 : ℝ≥0∞) else 0) =
      ENNReal.ofReal (a ^ 2 / 2) := by
  have hEq : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * (if r < a then (1 : ℝ≥0∞) else 0) =
      ∫⁻ r in Set.Ioo (0 : ℝ) a, ENNReal.ofReal r := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun r ↦ ?_
    by_cases hr0 : 0 < r <;> by_cases hra : r < a <;> simp [hr0, hra]
  rw [hEq, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp
  · have hint : IntervalIntegrable (fun r : ℝ ↦ r) volume 0 a :=
      continuous_id.intervalIntegrable 0 a
    have hftc : ∫ r in (0 : ℝ)..a, r = a ^ 2 / 2 := by
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) a,
          HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := fun x _ ↦
        ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
      have hev : ∫ r in (0 : ℝ)..a, r = a ^ 2 / 2 - 0 ^ 2 / 2 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      linarith
    have hint_on : IntegrableOn (fun r : ℝ ↦ r) (Set.Ioc 0 a) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ha_pos.le).mp hint
    have hnn : ∀ᵐ r ∂(volume.restrict (Set.Ioc 0 a)), (0 : ℝ) ≤ r :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ hr.1.le
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnn,
      ← intervalIntegral.integral_of_le ha_pos.le]
    exact congrArg ENNReal.ofReal hftc

private lemma sin_ge_linear_on_zero_pi_div_three {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ Real.pi / 3) :
    3 * Real.sqrt 3 / (2 * Real.pi) * u ≤ Real.sin u := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let t : ℝ := 3 * u / Real.pi
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    dsimp only [t]
    rw [div_le_one hpi]
    linarith
  have hcomb : (1 - t) • (0 : ℝ) + t • (Real.pi / 3) = u := by
    dsimp only [t]; simp only [smul_eq_mul, mul_zero, zero_add]
    field_simp [hpi.ne']
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := ⟨le_rfl, hpi.le⟩
  have h1mem : Real.pi / 3 ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
  have hconc := strictConcaveOn_sin_Icc.concaveOn.2 h0mem h1mem
    (by linarith : 0 ≤ 1 - t) ht0 (by ring)
  rw [hcomb, Real.sin_zero, Real.sin_pi_div_three, smul_eq_mul, smul_eq_mul, mul_zero,
    zero_add] at hconc
  calc 3 * Real.sqrt 3 / (2 * Real.pi) * u
      = (3 * u / Real.pi) * (Real.sqrt 3 / 2) := by ring
    _ ≤ Real.sin u := hconc

private lemma one_sixth_ge_sqrt_three_div_four_pi :
    Real.sqrt 3 / (4 * Real.pi) ≤ 1 / 6 := by
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hprod : 3 * Real.sqrt 3 ≤ 2 * Real.pi := by
    have hsq : (3 * Real.sqrt 3) ^ 2 < (2 * Real.pi) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      nlinarith
    nlinarith [Real.sqrt_nonneg 3, Real.pi_pos]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma intervalIntegrable_of_bounded_measurable {f : ℝ → ℝ} {a b C : ℝ}
    (hf : Measurable f) (hbd : ∀ x, |f x| ≤ C) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  have hfin : volume (Set.uIoc a b) < ⊤ := measure_Ioc_lt_top
  exact IntegrableOn.of_bound hfin hf.aestronglyMeasurable C
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hbd x)

private lemma intervalIntegral_split_three {f : ℝ → ℝ} (hf : ∀ a b, IntervalIntegrable f volume a b)
    (a b c d : ℝ) :
    ∫ t in a..d, f t = (∫ t in a..b, f t) + (∫ t in b..c, f t) + ∫ t in c..d, f t := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hf a b) (hf b c)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hf a c) (hf c d)
  linarith

private lemma periodic_shift_integral {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi))
    (α : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi, f θ = ∫ t in (-Real.pi)..Real.pi, f (t + α) := by
  have hper := hf.intervalIntegral_add_eq (α - Real.pi) (-Real.pi)
  rw [show α - Real.pi + 2 * Real.pi = α + Real.pi by ring,
    show -Real.pi + 2 * Real.pi = Real.pi by ring,
    show α - Real.pi = -Real.pi + α by ring,
    show α + Real.pi = Real.pi + α by ring] at hper
  rw [← hper, intervalIntegral.integral_comp_add_right f α]

private lemma cut_angle_bounds {d : ℝ} (hd1 : 1 ≤ d) (hd2 : d < 2 / Real.sqrt 3) :
    let δ := Real.arccos (Real.sqrt 3 / 2 * d)
    0 < δ ∧ δ ≤ Real.pi / 6 ∧ Real.cos δ = Real.sqrt 3 / 2 * d ∧
      ∀ t ∈ Set.Icc (-Real.pi) Real.pi,
        (Real.sqrt 3 / 2 * d < Real.cos t) ↔ t ∈ Set.Ioo (-δ) δ := by
  have hsqrt : 0 < Real.sqrt 3 := sqrt_three_pos
  have hratio_ge : Real.sqrt 3 / 2 ≤ Real.sqrt 3 / 2 * d :=
    le_mul_of_one_le_right (by positivity) hd1
  have hratio_lt : Real.sqrt 3 / 2 * d < 1 := by
    have : Real.sqrt 3 / 2 * (2 / Real.sqrt 3) = 1 := by field_simp [hsqrt.ne']
    nlinarith
  have hratio_pos : 0 < Real.sqrt 3 / 2 * d := by positivity
  set δ : ℝ := Real.arccos (Real.sqrt 3 / 2 * d)
  have hδ_pos : 0 < δ := by
    rw [show δ = Real.arccos (Real.sqrt 3 / 2 * d) from rfl, ← Real.arccos_one]
    exact Real.strictAntiOn_arccos ⟨by linarith, hratio_lt.le⟩ ⟨by norm_num, le_rfl⟩ hratio_lt
  have hδ_le : δ ≤ Real.pi / 6 := by
    have hpi6 : Real.arccos (Real.sqrt 3 / 2) = Real.pi / 6 := by
      rw [← Real.cos_pi_div_six,
        Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    rw [show δ = Real.arccos (Real.sqrt 3 / 2 * d) from rfl, ← hpi6]
    have hsqrt_le_two : Real.sqrt 3 ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.strictAntiOn_arccos.antitoneOn
      ⟨by linarith, by linarith⟩ ⟨by linarith, hratio_lt.le⟩ hratio_ge
  have hcos_δ : Real.cos δ = Real.sqrt 3 / 2 * d := Real.cos_arccos (by linarith) hratio_lt.le
  refine ⟨hδ_pos, hδ_le, hcos_δ, fun t ht ↦ ?_⟩
  rw [← hcos_δ, ← Real.cos_abs t]
  have habs_le : |t| ≤ Real.pi := abs_le.mpr ht
  constructor
  · intro hlt
    by_contra hnot
    have hge : δ ≤ |t| := not_lt.mp fun h ↦ hnot (abs_lt.mp h)
    have hanti := Real.strictAntiOn_cos.antitoneOn
      ⟨hδ_pos.le, hδ_le.trans (by linarith [Real.pi_pos])⟩ ⟨abs_nonneg t, habs_le⟩ hge
    linarith
  · intro hmem
    have habs_lt : |t| < δ := abs_lt.mpr hmem
    exact Real.strictAntiOn_cos
      ⟨abs_nonneg t, habs_lt.le.trans (hδ_le.trans (by linarith [Real.pi_pos]))⟩
      ⟨hδ_pos.le, hδ_le.trans (by linarith [Real.pi_pos])⟩ habs_lt

private lemma cut_piece_integral {d α : ℝ} (hd1 : 1 ≤ d) (hd2 : d < 2 / Real.sqrt 3) :
    let δ := Real.arccos (Real.sqrt 3 / 2 * d)
    0 < δ ∧ δ ≤ Real.pi / 6 ∧
    (∫ θ in (-Real.pi)..Real.pi,
      (if Real.sqrt 3 / 2 * d < Real.cos (θ - α) then
        (d / (2 * Real.cos (θ - α))) ^ 2 / 2 else 0)) =
      1 / 6 * Real.sin (2 * δ) ∧
    (∫ θ in (-Real.pi)..Real.pi,
      (if Real.sqrt 3 / 2 * d < Real.cos (θ - α) then (1 : ℝ) else 0)) = 2 * δ := by
  rcases cut_angle_bounds hd1 hd2 with ⟨hδ_pos, hδ_le, hcos_δ, hcut_iff⟩
  set δ : ℝ := Real.arccos (Real.sqrt 3 / 2 * d)
  let f : ℝ → ℝ := fun θ ↦
    if Real.sqrt 3 / 2 * d < Real.cos (θ - α) then
      (d / (2 * Real.cos (θ - α))) ^ 2 / 2 else 0
  let g : ℝ → ℝ := fun θ ↦ if Real.sqrt 3 / 2 * d < Real.cos (θ - α) then 1 else 0
  have hf_per : Function.Periodic f (2 * Real.pi) := fun θ ↦ by
    simp only [f, show θ + 2 * Real.pi - α = (θ - α) + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have hg_per : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    simp only [g, show θ + 2 * Real.pi - α = (θ - α) + 2 * Real.pi by ring, Real.cos_add_two_pi]
  let f₀ : ℝ → ℝ := fun t ↦ if t ∈ Set.Ioo (-δ) δ then d ^ 2 / 8 * (1 / Real.cos t ^ 2) else 0
  let g₀ : ℝ → ℝ := fun t ↦ if t ∈ Set.Ioo (-δ) δ then 1 else 0
  have hf_congr : ∫ t in (-Real.pi)..Real.pi, f (t + α) = ∫ t in (-Real.pi)..Real.pi, f₀ t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
    simp only [f, add_sub_cancel_right]
    rw [if_congr (hcut_iff t ht) rfl rfl]
    dsimp only [f₀]
    split_ifs <;> [ring; rfl]
  have hg_congr : ∫ t in (-Real.pi)..Real.pi, g (t + α) = ∫ t in (-Real.pi)..Real.pi, g₀ t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
    simp only [g, add_sub_cancel_right]
    exact if_congr (hcut_iff t ht) rfl rfl
  have hf_bd : ∀ t, |f₀ t| ≤ 1 / 6 := fun t ↦ by
    dsimp only [f₀]
    split_ifs with ht
    · have hcos_ge : Real.sqrt 3 / 2 * d < Real.cos t :=
        (hcut_iff t ⟨by linarith [ht.1, hδ_le, Real.pi_pos],
          by linarith [ht.2, hδ_le, Real.pi_pos]⟩).mpr ht
      have hsq : 3 / 4 * d ^ 2 ≤ Real.cos t ^ 2 := by
        have hsq_eq : (Real.sqrt 3 / 2 * d) ^ 2 = 3 / 4 * d ^ 2 := by
          rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
        have hd_pos : 0 < Real.sqrt 3 / 2 * d := by
          have : 0 < Real.sqrt 3 := sqrt_three_pos; positivity
        nlinarith [sq_nonneg (Real.cos t - Real.sqrt 3 / 2 * d)]
      have hcos_sq_pos : 0 < Real.cos t ^ 2 := by
        have : 0 < d := by linarith
        nlinarith
      have hp : 0 ≤ d ^ 2 / 8 * (1 / Real.cos t ^ 2) := by positivity
      rw [abs_of_nonneg hp]
      calc d ^ 2 / 8 * (1 / Real.cos t ^ 2)
          = d ^ 2 / (8 * Real.cos t ^ 2) := by ring
        _ ≤ 1 / 6 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
    · norm_num
  have hf_meas : Measurable f₀ :=
    Measurable.ite measurableSet_Ioo
      (measurable_const.mul (measurable_const.div (Real.continuous_cos.measurable.pow_const 2)))
      measurable_const
  have hg_meas : Measurable g₀ := Measurable.ite measurableSet_Ioo measurable_const measurable_const
  have hg_bd : ∀ t, |g₀ t| ≤ 1 := fun t ↦ by dsimp only [g₀]; split_ifs <;> norm_num
  have hf_int : ∀ a b, IntervalIntegrable f₀ volume a b := fun a b ↦
    intervalIntegrable_of_bounded_measurable hf_meas hf_bd
  have hg_int : ∀ a b, IntervalIntegrable g₀ volume a b := fun a b ↦
    intervalIntegrable_of_bounded_measurable hg_meas hg_bd
  have hpi_le_neg : -Real.pi ≤ -δ := by linarith [hδ_le, Real.pi_pos]
  have hneg_le_pos : -δ ≤ δ := by linarith
  have hpos_le_pi : δ ≤ Real.pi := by linarith [hδ_le, Real.pi_pos]
  have hf_z1 : ∫ t in (-Real.pi)..(-δ), f₀ t = 0 := by
    rw [intervalIntegral.integral_of_le hpi_le_neg]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by simp [f₀, ht.2]
  have hf_z2 : ∫ t in δ..Real.pi, f₀ t = 0 := by
    rw [intervalIntegral.integral_of_le hpos_le_pi]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by simp [f₀, ht.1.not_gt]
  have hf_mid : ∫ t in (-δ)..δ, f₀ t =
      ∫ t in (-δ)..δ, d ^ 2 / 8 * (1 / Real.cos t ^ 2) := by
    rw [intervalIntegral.integral_of_le hneg_le_pos, intervalIntegral.integral_of_le hneg_le_pos,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      dsimp only [f₀]; split_ifs <;> [rfl; contradiction]
  have hftc_f : ∫ t in (-δ)..δ, d ^ 2 / 8 * (1 / Real.cos t ^ 2) =
      d ^ 2 / 8 * Real.tan δ - d ^ 2 / 8 * Real.tan (-δ) := by
    have hderiv : ∀ t ∈ Set.uIcc (-δ) δ,
        HasDerivAt (fun x : ℝ ↦ d ^ 2 / 8 * Real.tan x)
          (d ^ 2 / 8 * (1 / Real.cos t ^ 2)) t := fun t ht ↦ by
      rw [Set.uIcc_of_le hneg_le_pos] at ht
      have hcos_t : Real.cos t ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, hδ_le, Real.pi_pos],
          by linarith [ht.2, hδ_le, Real.pi_pos]⟩).ne'
      exact ((Real.hasDerivAt_tan hcos_t).const_mul (d ^ 2 / 8)).congr_deriv (by rw [one_div])
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ?_
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hneg_le_pos]
    refine (ContinuousOn.integrableOn_Icc fun t ht ↦ ?_).mono_set Ioc_subset_Icc_self
    have hcos_t : Real.cos t ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, hδ_le, Real.pi_pos],
        by linarith [ht.2, hδ_le, Real.pi_pos]⟩).ne'
    exact (continuousAt_const.mul (continuousAt_const.div
      (Real.continuous_cos.continuousAt.pow 2) (pow_ne_zero 2 hcos_t))).continuousWithinAt
  have htrig : d ^ 2 / 8 * Real.tan δ - d ^ 2 / 8 * Real.tan (-δ) =
      1 / 6 * Real.sin (2 * δ) := by
    rw [Real.tan_neg, Real.tan_eq_sin_div_cos, Real.sin_two_mul]
    have hcos_ne : Real.cos δ ≠ 0 := by
      have : 0 < Real.sqrt 3 / 2 * d := by have := sqrt_three_pos; positivity
      linarith
    have hd_sq : d ^ 2 = 4 / 3 * Real.cos δ ^ 2 := by
      rw [hcos_δ, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [hd_sq]
    field_simp [hcos_ne]
    ring
  have hg_z1 : ∫ t in (-Real.pi)..(-δ), g₀ t = 0 := by
    rw [intervalIntegral.integral_of_le hpi_le_neg]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by simp [g₀, ht.2]
  have hg_z2 : ∫ t in δ..Real.pi, g₀ t = 0 := by
    rw [intervalIntegral.integral_of_le hpos_le_pi]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by simp [g₀, ht.1.not_gt]
  have hg_mid : ∫ t in (-δ)..δ, g₀ t = 2 * δ := by
    have hEq : ∫ t in (-δ)..δ, g₀ t = ∫ _ in (-δ)..δ, (1 : ℝ) := by
      rw [intervalIntegral.integral_of_le hneg_le_pos, intervalIntegral.integral_of_le hneg_le_pos,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
        dsimp only [g₀]; split_ifs <;> [rfl; contradiction]
    rw [hEq, intervalIntegral.integral_const, smul_eq_mul]
    ring
  refine ⟨hδ_pos, hδ_le, ?_, ?_⟩
  · change ∫ θ in (-Real.pi)..Real.pi, f θ = _
    rw [periodic_shift_integral hf_per α, hf_congr,
      intervalIntegral_split_three hf_int (-Real.pi) (-δ) δ Real.pi, hf_z1, hf_z2, hf_mid,
      hftc_f, htrig]
    ring
  · change ∫ θ in (-Real.pi)..Real.pi, g θ = _
    rw [periodic_shift_integral hg_per α, hg_congr,
      intervalIntegral_split_three hg_int (-Real.pi) (-δ) δ Real.pi, hg_z1, hg_z2, hg_mid]
    ring

private lemma voronoi_neighbors_polar {X : Set (EuclideanSpace ℝ (Fin 2))} (hX : X.Finite)
    (hsep : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → 1 ≤ dist a b)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ X) :
    let Nfin := hX.toFinset.filter (fun y ↦ y ≠ x ∧ dist y x < 2 / Real.sqrt 3)
    ∃ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ y ∈ Nfin, (y - x) 0 = dist y x * Real.cos (φ y) ∧
        (y - x) 1 = dist y x * Real.sin (φ y)) ∧
      (∀ {y₁ y₂}, y₁ ∈ Nfin → y₂ ∈ Nfin → y₁ ≠ y₂ → ∀ θ : ℝ,
        ¬ (Real.sqrt 3 / 2 * dist y₁ x < Real.cos (θ - φ y₁) ∧
           Real.sqrt 3 / 2 * dist y₂ x < Real.cos (θ - φ y₂))) := by
  have hsqrt : 0 < Real.sqrt 3 := sqrt_three_pos
  have hpack_half : IsSpherePacking (1 / 2 : ℝ) X := by
    rw [isSpherePacking_iff]
    exact ⟨by norm_num, fun a ha b hb hne ↦ by linarith [hsep a ha b hb hne]⟩
  let Nfin := hX.toFinset.filter (fun y ↦ y ≠ x ∧ dist y x < 2 / Real.sqrt 3)
  have hNfin_mem : ∀ {y}, y ∈ Nfin ↔ y ∈ X ∧ y ≠ x ∧ dist y x < 2 / Real.sqrt 3 := fun {y} ↦ by
    simp [Nfin, hX.mem_toFinset]
  have hpolar : ∀ y : EuclideanSpace ℝ (Fin 2), ∃ φ : ℝ,
      y ∈ Nfin → (y - x) 0 = dist y x * Real.cos φ ∧ (y - x) 1 = dist y x * Real.sin φ := by
    intro y
    by_cases hy : y ∈ Nfin
    · obtain ⟨φ, hφ0, hφ1⟩ := exists_polar_planar (sub_ne_zero.mpr (hNfin_mem.mp hy).2.1)
      rw [← dist_eq_norm] at hφ0 hφ1
      exact ⟨φ, fun _ ↦ ⟨hφ0, hφ1⟩⟩
    · exact ⟨0, fun h ↦ absurd h hy⟩
  choose φ hφ using hpolar
  refine ⟨φ, hφ, fun {y₁ y₂} hy₁ hy₂ hne θ ⟨h1, h2⟩ ↦ ?_⟩
  have hcut : ∀ {y} (hy : y ∈ Nfin),
      Real.sqrt 3 / 2 * dist y x < Real.cos (θ - φ y) →
        dist (planarCirclePoint x (1 / Real.sqrt 3) θ) y < 1 / Real.sqrt 3 := by
    intro y hy hlt
    let h := planarCirclePoint x (1 / Real.sqrt 3) θ
    have hsq : dist h y ^ 2 = (1 / Real.sqrt 3) ^ 2 -
        2 * (1 / Real.sqrt 3) * dist y x * Real.cos (θ - φ y) + dist y x ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [h, PiLp.sub_apply, planarCirclePoint_apply_zero, planarCirclePoint_apply_one,
        Real.norm_eq_abs, sq_abs]
      have h0 : x 0 + 1 / Real.sqrt 3 * Real.cos θ - y 0 =
          1 / Real.sqrt 3 * Real.cos θ - (y - x) 0 := by simp [PiLp.sub_apply]; ring
      have h1' : x 1 + 1 / Real.sqrt 3 * Real.sin θ - y 1 =
          1 / Real.sqrt 3 * Real.sin θ - (y - x) 1 := by simp [PiLp.sub_apply]; ring
      rw [h0, h1', (hφ y hy).1, (hφ y hy).2, Real.cos_sub]
      have hcsθ := Real.cos_sq_add_sin_sq θ
      have hcsφ := Real.cos_sq_add_sin_sq (φ y)
      nlinarith
    have hd_pos : 0 < dist y x := dist_pos.mpr (hNfin_mem.mp hy).2.1
    have hprod : 2 * (1 / Real.sqrt 3) * (Real.sqrt 3 / 2 * dist y x) = dist y x := by
      field_simp [hsqrt.ne']
    have hlt_sq : dist h y ^ 2 < (1 / Real.sqrt 3) ^ 2 := by
      rw [hsq]
      have hmul := mul_lt_mul_of_pos_left hlt (by positivity : 0 < 2 * (1 / Real.sqrt 3) * dist y x)
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hlt_sq
  have h1' := hcut hy₁ h1
  have h2' := hcut hy₂ h2
  have hD_eq : 1 / 2 + interstitialHoleRadius (1 / 2) = 1 / Real.sqrt 3 := by
    rw [add_interstitialHoleRadius]; ring
  have hd₀ : dist (planarCirclePoint x (1 / Real.sqrt 3) θ) x ≤
      1 / 2 + interstitialHoleRadius (1 / 2) := by
    rw [hD_eq, dist_planarCirclePoint_center_of_nonneg x (by positivity)]
  have hge := hpack_half.not_dist_lt_interstitial_of_triple hx (hNfin_mem.mp hy₁).1
    (hNfin_mem.mp hy₂).1 (hNfin_mem.mp hy₁).2.1.symm (hNfin_mem.mp hy₂).2.1.symm hne hd₀
    (hD_eq.symm ▸ h1')
  linarith [hD_eq ▸ h2']

private lemma voronoi_radial_iff {X : Set (EuclideanSpace ℝ (Fin 2))} (hX : X.Finite)
    {x : EuclideanSpace ℝ (Fin 2)}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ∀ y ∈ hX.toFinset.filter (fun y ↦ y ≠ x ∧ dist y x < 2 / Real.sqrt 3),
      (y - x) 0 = dist y x * Real.cos (φ y) ∧ (y - x) 1 = dist y x * Real.sin (φ y))
    (hdisj : ∀ {y₁ y₂},
      y₁ ∈ hX.toFinset.filter (fun y ↦ y ≠ x ∧ dist y x < 2 / Real.sqrt 3) →
      y₂ ∈ hX.toFinset.filter (fun y ↦ y ≠ x ∧ dist y x < 2 / Real.sqrt 3) →
      y₁ ≠ y₂ → ∀ θ : ℝ,
        ¬ (Real.sqrt 3 / 2 * dist y₁ x < Real.cos (θ - φ y₁) ∧
           Real.sqrt 3 / 2 * dist y₂ x < Real.cos (θ - φ y₂))) :
    let Nfin := hX.toFinset.filter (fun y ↦ y ≠ x ∧ dist y x < 2 / Real.sqrt 3)
    let cutArc : EuclideanSpace ℝ (Fin 2) → ℝ → Prop :=
      fun y θ ↦ Real.sqrt 3 / 2 * dist y x < Real.cos (θ - φ y)
    (∀ {y₀}, y₀ ∈ Nfin → ∀ {θ r : ℝ}, cutArc y₀ θ → 0 < r →
      (x + planeEquiv (r * Real.cos θ, r * Real.sin θ) ∈ truncatedVoronoiCell X x ↔
        r < dist y₀ x / (2 * Real.cos (θ - φ y₀)))) ∧
    (∀ {θ r : ℝ}, (∀ y ∈ Nfin, ¬ cutArc y θ) → 0 < r →
      (x + planeEquiv (r * Real.cos θ, r * Real.sin θ) ∈ truncatedVoronoiCell X x ↔
        r < 1 / Real.sqrt 3)) := by
  have hsqrt : 0 < Real.sqrt 3 := sqrt_three_pos
  let Nfin := hX.toFinset.filter (fun y ↦ y ≠ x ∧ dist y x < 2 / Real.sqrt 3)
  let cutArc : EuclideanSpace ℝ (Fin 2) → ℝ → Prop :=
    fun y θ ↦ Real.sqrt 3 / 2 * dist y x < Real.cos (θ - φ y)
  have hNfin_mem : ∀ {y}, y ∈ Nfin ↔ y ∈ X ∧ y ≠ x ∧ dist y x < 2 / Real.sqrt 3 := fun {y} ↦ by
    simp [Nfin, hX.mem_toFinset]
  have hpoint_eq : ∀ {θ r : ℝ}, 0 < r →
      x + planeEquiv (r * Real.cos θ, r * Real.sin θ) = planarCirclePoint x r θ := fun _ ↦ by
    ext i; fin_cases i <;> simp [planeEquiv_apply, planarCirclePoint_def]
  have hdist_pt_y : ∀ {y} (hy : y ∈ Nfin) {θ r : ℝ}, 0 < r →
      (r < dist (planarCirclePoint x r θ) y ↔ r * Real.cos (θ - φ y) < dist y x / 2) := by
    intro y hy θ r hr
    have heq_y : y = x + WithLp.toLp 2 ![dist y x * Real.cos (φ y), dist y x * Real.sin (φ y)] := by
      ext i
      fin_cases i
      · have h0 := (hφ y hy).1; simp only [PiLp.sub_apply] at h0
        change y 0 = x 0 + dist y x * Real.cos (φ y); linarith
      · have h1 := (hφ y hy).2; simp only [PiLp.sub_apply] at h1
        change y 1 = x 1 + dist y x * Real.sin (φ y); linarith
    have hd_eq : dist (planarCirclePoint x r θ) y =
        dist (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ])
          (WithLp.toLp 2 ![dist y x * Real.cos (φ y), dist y x * Real.sin (φ y)]) := by
      rw [planarCirclePoint_def]
      conv_lhs => rw [heq_y]
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← dist_eq_norm]
    rw [hd_eq]
    exact dist_polar_gt_iff hr (dist_pos.mpr (hNfin_mem.mp hy).2.1)
  have hfar_ok : ∀ {y} (_ : y ∈ X) (_ : y ≠ x) (_ : y ∉ Nfin) {θ r : ℝ},
      0 < r → r < 1 / Real.sqrt 3 → r < dist (planarCirclePoint x r θ) y := by
    intro y hy hne hnotin θ r hr0 hrl
    have hge : 2 / Real.sqrt 3 ≤ dist y x := by
      by_contra hlt
      exact hnotin (hNfin_mem.mpr ⟨hy, hne, not_le.mp hlt⟩)
    have htri := dist_triangle x (planarCirclePoint x r θ) y
    have hdc : dist x (planarCirclePoint x r θ) = r := by
      rw [dist_comm]; exact dist_planarCirclePoint_center_of_nonneg x hr0.le θ
    have h2 : (1 / Real.sqrt 3 : ℝ) + 1 / Real.sqrt 3 = 2 / Real.sqrt 3 := by ring
    linarith [dist_comm y x]
  have hnoncut_ok : ∀ {y} (hy : y ∈ Nfin) {θ r : ℝ}, ¬ cutArc y θ →
      0 < r → r < 1 / Real.sqrt 3 → r < dist (planarCirclePoint x r θ) y := by
    intro y hy θ r hnc hr0 hrl
    rw [hdist_pt_y hy hr0]
    have hcos_le : Real.cos (θ - φ y) ≤ Real.sqrt 3 / 2 * dist y x := not_lt.mp hnc
    have hd_pos : 0 < dist y x := dist_pos.mpr (hNfin_mem.mp hy).2.1
    have hmul : r * Real.cos (θ - φ y) < (1 / Real.sqrt 3) * (Real.sqrt 3 / 2 * dist y x) := by
      have hr_le : r * Real.cos (θ - φ y) ≤ r * (Real.sqrt 3 / 2 * dist y x) :=
        mul_le_mul_of_nonneg_left hcos_le hr0.le
      have hpos_m : 0 < Real.sqrt 3 / 2 * dist y x := by positivity
      exact hr_le.trans_lt (mul_lt_mul_of_pos_right hrl hpos_m)
    have hsimp : 1 / Real.sqrt 3 * (Real.sqrt 3 / 2 * dist y x) = dist y x / 2 := by
      field_simp [hsqrt.ne']
    linarith
  refine ⟨?_, ?_⟩
  · intro y₀ hy₀ θ r hcut₀ hr0
    rw [hpoint_eq hr0, mem_truncatedVoronoiCell_iff,
      dist_planarCirclePoint_center_of_nonneg x hr0.le θ]
    have hd_pos : 0 < dist y₀ x := dist_pos.mpr (hNfin_mem.mp hy₀).2.1
    have hcut₀' : Real.sqrt 3 / 2 * dist y₀ x < Real.cos (θ - φ y₀) := hcut₀
    have hcos_pos : 0 < Real.cos (θ - φ y₀) :=
      lt_trans (by positivity : 0 < Real.sqrt 3 / 2 * dist y₀ x) hcut₀'
    have hlim_lt : dist y₀ x / (2 * Real.cos (θ - φ y₀)) < 1 / Real.sqrt 3 := by
      rw [div_lt_div_iff₀ (by positivity) hsqrt]
      nlinarith
    constructor
    · rintro ⟨_, hall⟩
      have hgt := (hdist_pt_y hy₀ hr0).mp (hall y₀ (hNfin_mem.mp hy₀).1 (hNfin_mem.mp hy₀).2.1)
      exact (lt_div_iff₀ (by positivity : 0 < 2 * Real.cos (θ - φ y₀))).mpr (by linarith)
    · intro hlt
      have hrl : r < 1 / Real.sqrt 3 := hlt.trans hlim_lt
      refine ⟨hrl, fun y hy hne ↦ ?_⟩
      by_cases hyN : y ∈ Nfin
      · by_cases hyy₀ : y = y₀
        · subst hyy₀
          rw [hdist_pt_y hy₀ hr0]
          have hmul := (lt_div_iff₀ (by positivity : 0 < 2 * Real.cos (θ - φ y))).mp hlt
          linarith
        · exact hnoncut_ok hyN (fun hcy ↦ hdisj hy₀ hyN (Ne.symm hyy₀) θ ⟨hcut₀, hcy⟩) hr0 hrl
      · exact hfar_ok hy hne hyN hr0 hrl
  · intro θ r hunc hr0
    rw [hpoint_eq hr0, mem_truncatedVoronoiCell_iff,
      dist_planarCirclePoint_center_of_nonneg x hr0.le θ]
    refine ⟨fun h ↦ h.1, fun hrl ↦ ⟨hrl, fun y hy hne ↦ ?_⟩⟩
    by_cases hyN : y ∈ Nfin
    · exact hnoncut_ok hyN (hunc y hyN) hr0 hrl
    · exact hfar_ok hy hne hyN hr0 hrl

private lemma voronoi_cut_piece_meas_bd {Nfin : Finset (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hsep : ∀ y ∈ Nfin, 1 ≤ dist y x ∧ dist y x < 2 / Real.sqrt 3) :
    let cutArc := fun y θ ↦ Real.sqrt 3 / 2 * dist y x < Real.cos (θ - φ y)
    let cutInd := fun y θ ↦ if cutArc y θ then (1 : ℝ) else 0
    let piece := fun y θ ↦ if cutArc y θ then (dist y x / (2 * Real.cos (θ - φ y))) ^ 2 / 2 else 0
    (∀ y, Measurable (cutInd y)) ∧ (∀ y, Measurable (piece y)) ∧
    (∀ y θ, |cutInd y θ| ≤ 1) ∧ (∀ y ∈ Nfin, ∀ θ, |piece y θ| ≤ 1 / 6) := by
  refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun y θ ↦ ?_, fun y hy θ ↦ ?_⟩
  · exact Measurable.ite (isOpen_lt continuous_const (Real.continuous_cos.comp
      (continuous_id.sub continuous_const))).measurableSet measurable_const measurable_const
  · exact Measurable.ite (isOpen_lt continuous_const (Real.continuous_cos.comp
      (continuous_id.sub continuous_const))).measurableSet
      (((measurable_const.div (measurable_const.mul (Real.continuous_cos.comp
        (continuous_id.sub continuous_const)).measurable)).pow_const 2).div_const 2)
      measurable_const
  · dsimp only; split_ifs <;> norm_num
  · dsimp only
    split_ifs with hcut
    · have hd1 : 1 ≤ dist y x := (hsep y hy).1
      have hsq : 3 / 4 * dist y x ^ 2 ≤ Real.cos (θ - φ y) ^ 2 := by
        have hsq_eq : (Real.sqrt 3 / 2 * dist y x) ^ 2 = 3 / 4 * dist y x ^ 2 := by
          rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
        have hpos_l : 0 < Real.sqrt 3 / 2 * dist y x := by have := sqrt_three_pos; positivity
        nlinarith [sq_nonneg (Real.cos (θ - φ y) - Real.sqrt 3 / 2 * dist y x)]
      have hcos_pos : 0 < Real.cos (θ - φ y) ^ 2 := by nlinarith
      rw [abs_of_nonneg (by positivity)]
      calc (dist y x / (2 * Real.cos (θ - φ y))) ^ 2 / 2
          = dist y x ^ 2 / (8 * Real.cos (θ - φ y) ^ 2) := by ring
        _ ≤ 1 / 6 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
    · norm_num

private lemma voronoi_uncovered_eq {Nfin : Finset (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hdisj : ∀ {y₁ y₂}, y₁ ∈ Nfin → y₂ ∈ Nfin → y₁ ≠ y₂ → ∀ θ : ℝ,
      ¬ (Real.sqrt 3 / 2 * dist y₁ x < Real.cos (θ - φ y₁) ∧
         Real.sqrt 3 / 2 * dist y₂ x < Real.cos (θ - φ y₂))) :
    let cutArc := fun y θ ↦ Real.sqrt 3 / 2 * dist y x < Real.cos (θ - φ y)
    let cutInd := fun y θ ↦ if cutArc y θ then (1 : ℝ) else 0
    let uncovered := fun θ ↦ if ∀ y ∈ Nfin, ¬ cutArc y θ then (1 / 6 : ℝ) else 0
    ∀ θ : ℝ, uncovered θ = 1 / 6 * (1 - ∑ y ∈ Nfin, cutInd y θ) := fun θ ↦ by
  dsimp only
  by_cases hex : ∃ y₀ ∈ Nfin, Real.sqrt 3 / 2 * dist y₀ x < Real.cos (θ - φ y₀)
  · rcases hex with ⟨y₀, hy₀, hcut₀⟩
    have hunc0 : (if ∀ y ∈ Nfin, ¬ Real.sqrt 3 / 2 * dist y x < Real.cos (θ - φ y) then
        (1 / 6 : ℝ) else 0) = 0 := by
      split_ifs with h
      · exact absurd hcut₀ (h y₀ hy₀)
      · rfl
    have hsum :
        ∑ y ∈ Nfin, (if Real.sqrt 3 / 2 * dist y x < Real.cos (θ - φ y) then (1 : ℝ) else 0) =
          1 := by
      rw [Finset.sum_eq_single_of_mem y₀ hy₀ fun y hy hyne ↦ by
        split_ifs with hc
        · exact absurd ⟨hcut₀, hc⟩ (hdisj hy₀ hy hyne.symm θ)
        · rfl]
      split_ifs; rfl
    rw [hunc0, hsum]; ring
  · push Not at hex
    have hunc : (if ∀ y ∈ Nfin, ¬ Real.sqrt 3 / 2 * dist y x < Real.cos (θ - φ y) then
        (1 / 6 : ℝ) else 0) = 1 / 6 := by
      split_ifs with h
      · rfl
      · exact False.elim (h fun y hy hc ↦ (hex y hy).not_gt hc)
    have hsum :
        ∑ y ∈ Nfin, (if Real.sqrt 3 / 2 * dist y x < Real.cos (θ - φ y) then (1 : ℝ) else 0) =
          0 := Finset.sum_eq_zero fun y hy ↦ by
      split_ifs with hc
      · exact False.elim ((hex y hy).not_gt hc)
      · rfl
    rw [hunc, hsum]; ring

private lemma voronoi_angular_integral_ge {Nfin : Finset (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hsep : ∀ y ∈ Nfin, 1 ≤ dist y x ∧ dist y x < 2 / Real.sqrt 3)
    (hdisj : ∀ {y₁ y₂}, y₁ ∈ Nfin → y₂ ∈ Nfin → y₁ ≠ y₂ → ∀ θ : ℝ,
      ¬ (Real.sqrt 3 / 2 * dist y₁ x < Real.cos (θ - φ y₁) ∧
         Real.sqrt 3 / 2 * dist y₂ x < Real.cos (θ - φ y₂))) :
    let cutArc := fun y θ ↦ Real.sqrt 3 / 2 * dist y x < Real.cos (θ - φ y)
    let piece := fun y θ ↦ if cutArc y θ then (dist y x / (2 * Real.cos (θ - φ y))) ^ 2 / 2 else 0
    let uncovered := fun θ ↦ if ∀ y ∈ Nfin, ¬ cutArc y θ then (1 / 6 : ℝ) else 0
    let totalDensity := fun θ ↦ uncovered θ + ∑ y ∈ Nfin, piece y θ
    (∀ θ, 0 ≤ totalDensity θ) ∧
    (∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal (totalDensity θ)) =
      ENNReal.ofReal (∫ θ in (-Real.pi)..Real.pi, totalDensity θ) ∧
    Real.sqrt 3 / 2 ≤ ∫ θ in (-Real.pi)..Real.pi, totalDensity θ := by
  let cutArc := fun y θ ↦ Real.sqrt 3 / 2 * dist y x < Real.cos (θ - φ y)
  let piece := fun y θ ↦ if cutArc y θ then (dist y x / (2 * Real.cos (θ - φ y))) ^ 2 / 2 else 0
  let cutInd := fun y θ ↦ if cutArc y θ then (1 : ℝ) else 0
  let uncovered := fun θ ↦ if ∀ y ∈ Nfin, ¬ cutArc y θ then (1 / 6 : ℝ) else 0
  let totalDensity := fun θ ↦ uncovered θ + ∑ y ∈ Nfin, piece y θ
  have hunc_eq := voronoi_uncovered_eq hdisj
  obtain ⟨hcut_meas, hpiece_meas, hcut_bd, hpiece_bd⟩ := voronoi_cut_piece_meas_bd hsep
  have hdens_nonneg : ∀ θ, 0 ≤ totalDensity θ := fun θ ↦
    add_nonneg (by dsimp only [uncovered]; split_ifs <;> norm_num)
      (Finset.sum_nonneg fun y _ ↦ by dsimp only [piece]; split_ifs <;> positivity)
  have hunc_meas : Measurable uncovered := by
    have hfun : uncovered = fun θ ↦ 1 / 6 * (1 - ∑ y ∈ Nfin, cutInd y θ) := funext hunc_eq
    rw [hfun]
    exact measurable_const.mul
      (measurable_const.sub (Finset.measurable_sum _ fun y _ ↦ hcut_meas y))
  have hunc_bd : ∀ θ, |uncovered θ| ≤ 1 / 6 := fun θ ↦ by
    dsimp only [uncovered]; split_ifs <;> norm_num
  have hdens_bd : ∀ θ, |totalDensity θ| ≤ 1 / 6 + Nfin.card * (1 / 6) := fun θ ↦ by
    have hsum_le : ∑ y ∈ Nfin, |piece y θ| ≤ ∑ _ ∈ Nfin, (1 / 6 : ℝ) :=
      Finset.sum_le_sum fun y hy ↦ hpiece_bd y hy θ
    calc |totalDensity θ| ≤ |uncovered θ| + |∑ y ∈ Nfin, piece y θ| := abs_add_le _ _
      _ ≤ 1 / 6 + ∑ y ∈ Nfin, |piece y θ| := add_le_add (hunc_bd θ) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ 1 / 6 + Nfin.card * (1 / 6) := by
        simpa only [Finset.sum_const, nsmul_eq_mul] using add_le_add_right hsum_le (1 / 6)
  have hdens_int_eq :
      (∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal (totalDensity θ)) =
        ENNReal.ofReal (∫ θ in (-Real.pi)..Real.pi, totalDensity θ) := by
    have hint_on : IntegrableOn totalDensity (Set.Ioc (-Real.pi) Real.pi) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])).mp
        (intervalIntegrable_of_bounded_measurable
          (hunc_meas.add (Finset.measurable_sum _ fun y _ ↦ hpiece_meas y)) hdens_bd)
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hint_on (ae_of_all _ hdens_nonneg),
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  let δ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ Real.arccos (Real.sqrt 3 / 2 * dist y x)
  have hcut_eval : ∀ y ∈ Nfin,
      0 < δ y ∧ δ y ≤ Real.pi / 6 ∧
      (∫ θ in (-Real.pi)..Real.pi, piece y θ) = 1 / 6 * Real.sin (2 * δ y) ∧
      (∫ θ in (-Real.pi)..Real.pi, cutInd y θ) = 2 * δ y := fun y hy ↦
    cut_piece_integral (hsep y hy).1 (hsep y hy).2
  have hsum_cut_int : IntervalIntegrable (fun θ ↦ ∑ y ∈ Nfin, cutInd y θ) volume
      (-Real.pi) Real.pi := by
    rw [show (fun θ ↦ ∑ y ∈ Nfin, cutInd y θ) = ∑ y ∈ Nfin, cutInd y from
      funext fun θ ↦ (Finset.sum_apply θ Nfin cutInd).symm]
    exact IntervalIntegrable.sum Nfin fun y _ ↦
      intervalIntegrable_of_bounded_measurable (hcut_meas y) (hcut_bd y)
  have hsum_piece_int : IntervalIntegrable (fun θ ↦ ∑ y ∈ Nfin, piece y θ) volume
      (-Real.pi) Real.pi := by
    rw [show (fun θ ↦ ∑ y ∈ Nfin, piece y θ) = ∑ y ∈ Nfin, piece y from
      funext fun θ ↦ (Finset.sum_apply θ Nfin piece).symm]
    exact IntervalIntegrable.sum Nfin fun y hy ↦
      intervalIntegrable_of_bounded_measurable (hpiece_meas y) (hpiece_bd y hy)
  have hunc_eval : (∫ θ in (-Real.pi)..Real.pi, uncovered θ) =
      1 / 6 * (2 * Real.pi - ∑ y ∈ Nfin, 2 * δ y) := by
    rw [show uncovered = fun θ ↦ 1 / 6 * (1 - ∑ y ∈ Nfin, cutInd y θ) from funext hunc_eq,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const hsum_cut_int,
      intervalIntegral.integral_const, smul_eq_mul, mul_one,
      intervalIntegral.integral_finsetSum fun y _ ↦
        intervalIntegrable_of_bounded_measurable (hcut_meas y) (hcut_bd y)]
    congr 1
    rw [show Real.pi - -Real.pi = 2 * Real.pi by ring]
    exact congrArg (2 * Real.pi - ·) (Finset.sum_congr rfl fun y hy ↦ (hcut_eval y hy).2.2.2)
  have hunc_int_nonneg : 0 ≤ ∫ θ in (-Real.pi)..Real.pi, uncovered θ :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ ↦ by
      dsimp only [uncovered]; split_ifs <;> norm_num
  have hunc_lb : Real.sqrt 3 / (4 * Real.pi) * (2 * Real.pi - ∑ y ∈ Nfin, 2 * δ y) ≤
      ∫ θ in (-Real.pi)..Real.pi, uncovered θ :=
    hunc_eval ▸ mul_le_mul_of_nonneg_right one_sixth_ge_sqrt_three_div_four_pi (by linarith)
  have hpiece_lb : ∀ y ∈ Nfin,
      Real.sqrt 3 / (4 * Real.pi) * (2 * δ y) ≤ ∫ θ in (-Real.pi)..Real.pi, piece y θ := by
    intro y hy
    rcases hcut_eval y hy with ⟨hδ₀, hδ₁, hp, _⟩
    rw [hp]
    have hsin := sin_ge_linear_on_zero_pi_div_three (u := 2 * δ y) (by linarith) (by linarith)
    calc Real.sqrt 3 / (4 * Real.pi) * (2 * δ y)
        = 1 / 6 * (3 * Real.sqrt 3 / (2 * Real.pi) * (2 * δ y)) := by ring
      _ ≤ 1 / 6 * Real.sin (2 * δ y) := mul_le_mul_of_nonneg_left hsin (by norm_num)
  have htot_lb : Real.sqrt 3 / 2 ≤ ∫ θ in (-Real.pi)..Real.pi, totalDensity θ := by
    have hsplit : ∫ θ in (-Real.pi)..Real.pi, totalDensity θ =
        (∫ θ in (-Real.pi)..Real.pi, uncovered θ) +
          ∑ y ∈ Nfin, ∫ θ in (-Real.pi)..Real.pi, piece y θ := by
      dsimp only [totalDensity]
      rw [intervalIntegral.integral_add
        (intervalIntegrable_of_bounded_measurable hunc_meas hunc_bd) hsum_piece_int,
        intervalIntegral.integral_finsetSum fun y hy ↦
          intervalIntegrable_of_bounded_measurable (hpiece_meas y) (hpiece_bd y hy)]
    have hsum_lb := Finset.sum_le_sum hpiece_lb
    have hS1 : ∑ y ∈ Nfin, 2 * δ y = 2 * ∑ y ∈ Nfin, δ y := by rw [← Finset.mul_sum]
    have hS2 : ∑ y ∈ Nfin, Real.sqrt 3 / (4 * Real.pi) * (2 * δ y) =
        (Real.sqrt 3 / (4 * Real.pi) * 2) * ∑ y ∈ Nfin, δ y := by
      simp_rw [← mul_assoc]; rw [← Finset.mul_sum]
    have hcombine : Real.sqrt 3 / (4 * Real.pi) * (2 * Real.pi - ∑ y ∈ Nfin, 2 * δ y) +
        ∑ y ∈ Nfin, Real.sqrt 3 / (4 * Real.pi) * (2 * δ y) = Real.sqrt 3 / 2 := by
      rw [hS1, hS2]; field_simp [Real.pi_pos.ne']; ring
    linarith
  exact ⟨hdens_nonneg, hdens_int_eq, htot_lb⟩

/-- **Thue's single-cell Voronoi area bound**: for every finite `1`-separated set `X ⊆ ℝ²` and
every `x ∈ X`, the truncated Voronoi cell `truncatedVoronoiCell X x` has area at least
`√3 / 2`. -/
theorem measure_real_truncatedVoronoiCell_ge {X : Set (EuclideanSpace ℝ (Fin 2))} (hX : X.Finite)
    (hsep : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → 1 ≤ dist a b)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ X) :
    Real.sqrt 3 / 2 ≤ MeasureTheory.volume.real (truncatedVoronoiCell X x) := by
  classical
  let Nfin := hX.toFinset.filter (fun y ↦ y ≠ x ∧ dist y x < 2 / Real.sqrt 3)
  have hNfin_mem : ∀ {y}, y ∈ Nfin ↔ y ∈ X ∧ y ≠ x ∧ dist y x < 2 / Real.sqrt 3 := fun {y} ↦ by
    simp [Nfin, hX.mem_toFinset]
  obtain ⟨φ, hφ, hdisj⟩ := voronoi_neighbors_polar hX hsep hx
  obtain ⟨hrad_cut, hrad_uncut⟩ := voronoi_radial_iff hX hφ hdisj
  let cutArc := fun y θ ↦ Real.sqrt 3 / 2 * dist y x < Real.cos (θ - φ y)
  let piece := fun y θ ↦ if cutArc y θ then (dist y x / (2 * Real.cos (θ - φ y))) ^ 2 / 2 else 0
  let uncovered := fun θ ↦ if ∀ y ∈ Nfin, ¬ cutArc y θ then (1 / 6 : ℝ) else 0
  let totalDensity := fun θ ↦ uncovered θ + ∑ y ∈ Nfin, piece y θ
  have hlim_uncut_sq : (1 / Real.sqrt 3) ^ 2 / 2 = (1 / 6 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
  let S₀ : Set (ℝ × ℝ) := {p | x + planeEquiv p ∈ truncatedVoronoiCell X x}
  have hinner_eq : ∀ θ : ℝ,
      (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r *
        S₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r * Real.cos θ, r * Real.sin θ)) =
      ENNReal.ofReal (totalDensity θ) := by
    intro θ
    by_cases hex : ∃ y₀ ∈ Nfin, cutArc y₀ θ
    · rcases hex with ⟨y₀, hy₀, hcut₀⟩
      have hcos_pos : 0 < Real.cos (θ - φ y₀) := by
        have hd : 0 < dist y₀ x := dist_pos.mpr (hNfin_mem.mp hy₀).2.1
        have hs := sqrt_three_pos
        exact lt_trans (by positivity : 0 < Real.sqrt 3 / 2 * dist y₀ x) hcut₀
      have hlim_nonneg : 0 ≤ dist y₀ x / (2 * Real.cos (θ - φ y₀)) := by positivity
      have hdens : totalDensity θ = (dist y₀ x / (2 * Real.cos (θ - φ y₀))) ^ 2 / 2 := by
        have hunc0 : uncovered θ = 0 := by
          dsimp only [uncovered]; split_ifs with h
          · exact absurd hcut₀ (h y₀ hy₀)
          · rfl
        have hpiece_eq : piece y₀ θ = (dist y₀ x / (2 * Real.cos (θ - φ y₀))) ^ 2 / 2 := by
          dsimp only [piece]; split_ifs; rfl
        have hsum : ∑ y ∈ Nfin, piece y θ = piece y₀ θ :=
          Finset.sum_eq_single_of_mem y₀ hy₀ fun y hy hyne ↦ by
            dsimp only [piece]; split_ifs with hc
            · exact absurd ⟨hcut₀, hc⟩ (hdisj hy₀ hy hyne.symm θ)
            · rfl
        simp only [totalDensity, hunc0, zero_add, hsum, hpiece_eq]
      rw [hdens, ← lintegral_Ioi_lt_ofReal_mul hlim_nonneg]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      by_cases hmem : (r * Real.cos θ, r * Real.sin θ) ∈ S₀
      · have hlt := (hrad_cut hy₀ hcut₀ hr).mp hmem
        rw [Set.indicator_of_mem hmem]
        split_ifs
        rw [mul_one]
      · have hnot : ¬ r < dist y₀ x / (2 * Real.cos (θ - φ y₀)) :=
          fun hlt ↦ hmem ((hrad_cut hy₀ hcut₀ hr).mpr hlt)
        rw [Set.indicator_of_notMem hmem]
        split_ifs
        rw [mul_zero]
    · push Not at hex
      have hdens : totalDensity θ = 1 / 6 := by
        have hunc : uncovered θ = 1 / 6 := by dsimp only [uncovered]; split_ifs; rfl
        have hsum : ∑ y ∈ Nfin, piece y θ = 0 := Finset.sum_eq_zero fun y hy ↦ by
          dsimp only [piece]; split_ifs with hc
          · exact absurd hc (hex y hy)
          · rfl
        simp only [totalDensity, hunc, hsum, add_zero]
      rw [hdens, ← hlim_uncut_sq, ← lintegral_Ioi_lt_ofReal_mul (by positivity)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      by_cases hmem : (r * Real.cos θ, r * Real.sin θ) ∈ S₀
      · have hlt := (hrad_uncut hex hr).mp hmem
        rw [Set.indicator_of_mem hmem]
        split_ifs
        rw [mul_one]
      · have hnot : ¬ r < 1 / Real.sqrt 3 := fun hlt ↦ hmem ((hrad_uncut hex hr).mpr hlt)
        rw [Set.indicator_of_notMem hmem]
        split_ifs
        rw [mul_zero]
  have hS₀_open : IsOpen S₀ :=
    (isOpen_truncatedVoronoiCell hX x).preimage (continuous_const.add continuous_planeEquiv)
  have hS₀_meas : MeasurableSet S₀ := hS₀_open.measurableSet
  have hvol_eq : volume (truncatedVoronoiCell X x) = volume S₀ := by
    let S₁ : Set (EuclideanSpace ℝ (Fin 2)) := {w | x + w ∈ truncatedVoronoiCell X x}
    have h1 : volume (truncatedVoronoiCell X x) = volume S₁ :=
      ((measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin 2))) x).measure_preimage
        (isOpen_truncatedVoronoiCell hX x).measurableSet.nullMeasurableSet).symm
    have h2 : volume S₁ = volume S₀ :=
      (measurePreserving_planeEquiv.measure_preimage
        ((isOpen_truncatedVoronoiCell hX x).preimage
          (continuous_const.add continuous_id)).measurableSet.nullMeasurableSet).symm
    exact h1.trans h2
  have hlint_eq :
      volume S₀ = ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal (totalDensity θ) := by
    have hind : volume S₀ = ∫⁻ p : ℝ × ℝ, S₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) p :=
      (lintegral_indicator_one hS₀_meas).symm
    rw [hind, ← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod]
    have hmeas_int : Measurable fun p : ℝ × ℝ ↦
        ENNReal.ofReal p.1 * S₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) (polarCoord.symm p) :=
      (ENNReal.measurable_ofReal.comp measurable_fst).mul
        (((measurable_indicator_const_iff 1).mpr hS₀_meas).comp
          continuous_polarCoord_symm.measurable)
    simp_rw [smul_eq_mul]
    rw [setLIntegral_prod_symm _ hmeas_int.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    simpa [polarCoord_symm_apply] using hinner_eq θ
  obtain ⟨_, hdens_int_eq, htot_lb⟩ := voronoi_angular_integral_ge
    (fun y hy ↦ ⟨hsep y (hNfin_mem.mp hy).1 x hx (hNfin_mem.mp hy).2.1, (hNfin_mem.mp hy).2.2⟩)
    hdisj
  have hvol_bound : ENNReal.ofReal (Real.sqrt 3 / 2) ≤ volume (truncatedVoronoiCell X x) := by
    rw [hvol_eq, hlint_eq, hdens_int_eq]
    exact ENNReal.ofReal_le_ofReal htot_lb
  have hfin : volume (truncatedVoronoiCell X x) < ⊤ :=
    (measure_mono fun _ hz ↦ (mem_truncatedVoronoiCell_iff.mp hz).1).trans_lt measure_ball_lt_top
  rw [MeasureTheory.measureReal_def]
  have hr := ENNReal.toReal_mono hfin.ne hvol_bound
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.sqrt 3 / 2)] using hr

end TruncatedVoronoi

/-! ### Planar box counting and exact 2D lattice packing density -/

section PlanarDensity

private lemma volume_real_box_two (A : ℝ) (hA : 0 ≤ A) :
    MeasureTheory.volume.real
        {z : EuclideanSpace ℝ (Fin 2) | |z 0| ≤ A ∧ |z 1| ≤ A} = (2 * A) ^ 2 := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) :=
    {z : EuclideanSpace ℝ (Fin 2) | |z 0| ≤ A ∧ |z 1| ≤ A}
  have hpre : MeasurableEquiv.toLp 2 (Fin 2 → ℝ) ⁻¹' B =
      Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (-A) A) := by
    ext v
    simp only [B, Set.mem_preimage, MeasurableEquiv.coe_toLp, Set.mem_ofPred_eq, Set.mem_pi,
      Set.mem_univ, Set.mem_Icc, true_implies]
    constructor
    · intro ⟨h0, h1⟩ i
      fin_cases i
      · exact abs_le.mp h0
      · exact abs_le.mp h1
    · intro h
      exact ⟨abs_le.mpr (h 0), abs_le.mpr (h 1)⟩
  have hmeas_pi : MeasurableSet (Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (-A) A)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hmeas_B : MeasurableSet B := by
    rw [← (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableSet_preimage, hpre]
    exact hmeas_pi
  have hvol : volume B = ENNReal.ofReal ((2 * A) ^ 2) := by
    rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage hmeas_B.nullMeasurableSet]
    change volume (MeasurableEquiv.toLp 2 (Fin 2 → ℝ) ⁻¹' B) = _
    rw [hpre, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Real.volume_Icc, sub_neg_eq_add, ← two_mul,
      ← ENNReal.ofReal_pow (by linarith)]
  rw [MeasureTheory.measureReal_def, hvol, ENNReal.toReal_ofReal (by positivity)]

/-- **Thue's planar box-counting bound**: any finite `1`-separated subset `X ⊆ [-R, R]²` (`R ≥ 0`)
satisfies `X.ncard ≤ (2 / √3) * (2 * R + 2 / √3) ^ 2`. -/
theorem ncard_le_of_isSeparated_subset_box {X : Set (EuclideanSpace ℝ (Fin 2))} (hX : X.Finite)
    {R : ℝ} (hR : 0 ≤ R) (hbox : ∀ x ∈ X, |x 0| ≤ R ∧ |x 1| ≤ R)
    (hsep : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → 1 ≤ dist a b) :
    (X.ncard : ℝ) ≤ 2 / Real.sqrt 3 * (2 * R + 2 / Real.sqrt 3) ^ 2 := by
  let A : ℝ := R + 1 / Real.sqrt 3
  have hA : 0 ≤ A := by positivity
  let Box : Set (EuclideanSpace ℝ (Fin 2)) := {z | |z 0| ≤ A ∧ |z 1| ≤ A}
  have hsub : (⋃ x ∈ hX.toFinset, truncatedVoronoiCell X x) ⊆ Box := by
    intro z hz
    simp only [Set.mem_iUnion, hX.mem_toFinset, exists_prop] at hz
    rcases hz with ⟨x, hx, hzx⟩
    exact truncatedVoronoiCell_subset_box hbox hx hzx
  have hdisj : (hX.toFinset : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint
      (truncatedVoronoiCell X) := by
    simpa [hX.coe_toFinset] using pairwiseDisjoint_truncatedVoronoiCell X
  have hmeas : ∀ x ∈ hX.toFinset, MeasurableSet (truncatedVoronoiCell X x) := fun x _ ↦
    (isOpen_truncatedVoronoiCell hX x).measurableSet
  have hsum_le : (∑ x ∈ hX.toFinset, volume (truncatedVoronoiCell X x)) ≤ volume Box := by
    rw [← measure_biUnion_finset hdisj hmeas]
    exact measure_mono hsub
  have hBox_fin : volume Box ≠ ⊤ := by
    have hvol_real : volume.real Box = (2 * A) ^ 2 := volume_real_box_two A hA
    rw [MeasureTheory.measureReal_def] at hvol_real
    intro htop
    rw [htop, ENNReal.toReal_top] at hvol_real
    have hApos : 0 < A := by have := sqrt_three_pos; positivity
    have hpos : 0 < (2 * A) ^ 2 := by positivity
    linarith
  have hsum_real : ∑ x ∈ hX.toFinset, volume.real (truncatedVoronoiCell X x) ≤ volume.real Box := by
    simp_rw [MeasureTheory.measureReal_def]
    rw [← ENNReal.toReal_sum fun x hx ↦ ne_top_of_le_ne_top hBox_fin
      (le_trans (Finset.single_le_sum (fun _ _ ↦ by positivity) hx) hsum_le)]
    exact ENNReal.toReal_mono hBox_fin hsum_le
  have hcard_mul : (X.ncard : ℝ) * (Real.sqrt 3 / 2) ≤ (2 * A) ^ 2 := by
    calc (X.ncard : ℝ) * (Real.sqrt 3 / 2)
        = (hX.toFinset.card : ℝ) * (Real.sqrt 3 / 2) := by
          rw [← Set.ncard_coe_finset, hX.coe_toFinset]
      _ = ∑ _ ∈ hX.toFinset, (Real.sqrt 3 / 2) := by simp
      _ ≤ ∑ x ∈ hX.toFinset, volume.real (truncatedVoronoiCell X x) :=
        Finset.sum_le_sum fun x hx ↦
          measure_real_truncatedVoronoiCell_ge hX hsep (hX.mem_toFinset.mp hx)
      _ ≤ volume.real Box := hsum_real
      _ = (2 * A) ^ 2 := volume_real_box_two A hA
  have hsqrt : 0 < Real.sqrt 3 := sqrt_three_pos
  rw [← le_div_iff₀ (by positivity)] at hcard_mul
  calc (X.ncard : ℝ)
      ≤ (2 * A) ^ 2 / (Real.sqrt 3 / 2) := hcard_mul
    _ = 2 / Real.sqrt 3 * (2 * R + 2 / Real.sqrt 3) ^ 2 := by dsimp only [A]; ring

private lemma zspan_box_upper_bound_two (v : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (hv : IsSpherePacking (1 : ℝ)
      (Submodule.span ℤ (Set.range v) : Set (EuclideanSpace ℝ (Fin 2))))
    (R : ℝ) (hR1 : 1 ≤ R) :
    (4 * R) ^ 2 / volume.real (ZSpan.fundamentalDomain v) ≤
      2 / Real.sqrt 3 * (2 * R + 2 / Real.sqrt 3) ^ 2 := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {z | |z 0| ≤ 2 * R ∧ |z 1| ≤ 2 * R}
  have hpre : MeasurableEquiv.toLp 2 (Fin 2 → ℝ) ⁻¹' Ω =
      Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (-(2 * R)) (2 * R)) := by
    ext w
    simp only [Ω, Set.mem_preimage, MeasurableEquiv.coe_toLp, Set.mem_ofPred_eq, Set.mem_pi,
      Set.mem_univ, Set.mem_Icc, true_implies]
    exact ⟨fun ⟨h0, h1⟩ i ↦ by fin_cases i; exacts [abs_le.mp h0, abs_le.mp h1],
      fun h ↦ ⟨abs_le.mpr (h 0), abs_le.mpr (h 1)⟩⟩
  have hΩ_meas : MeasurableSet Ω := by
    rw [← (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableSet_preimage, hpre]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hΩ_real : volume.real Ω = (4 * R) ^ 2 := by
    simpa [show 2 * (2 * R) = 4 * R by ring] using volume_real_box_two (2 * R) (by linarith)
  have hΩ_fin : volume Ω < ⊤ := by
    rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage hΩ_meas.nullMeasurableSet]
    change volume (MeasurableEquiv.toLp 2 (Fin 2 → ℝ) ⁻¹' Ω) < ⊤
    rw [hpre, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ Real.volume_Icc.symm ▸ ENNReal.ofReal_lt_top
  obtain ⟨b, _, hfin, hcard⟩ := exists_zspan_shift_ncard_ge v hΩ_meas hΩ_fin
  rw [hΩ_real] at hcard
  let S := Ω ∩ ((· + b) '' (Submodule.span ℤ (Set.range v) : Set _))
  let X : Set (EuclideanSpace ℝ (Fin 2)) := (1 / 2 : ℝ) • S
  have hX_box : ∀ x ∈ X, |x 0| ≤ R ∧ |x 1| ≤ R := by
    rintro _ ⟨w, hw, rfl⟩
    have hwΩ : w ∈ Ω := hw.1
    change |1 / 2 * w 0| ≤ R ∧ |1 / 2 * w 1| ≤ R
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact ⟨by linarith [hwΩ.1], by linarith [hwΩ.2]⟩
  have hX_sep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y := by
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ hne
    have hw_ne : w₁ ≠ w₂ := fun h ↦ hne (congrArg _ h)
    rcases hw₁.2 with ⟨g₁, hg₁, rfl⟩
    rcases hw₂.2 with ⟨g₂, hg₂, rfl⟩
    have hg_ne : g₁ ≠ g₂ := fun h ↦ hw_ne (congrArg (· + b) h)
    have hdist : 2 * 1 ≤ dist g₁ g₂ := hv.dist_le hg₁ hg₂ hg_ne
    have hhalf : dist ((1 / 2 : ℝ) • (g₁ + b)) ((1 / 2 : ℝ) • (g₂ + b)) = 1 / 2 * dist g₁ g₂ := by
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), dist_add_right]
    linarith
  have hX_card : X.ncard = S.ncard :=
    Set.ncard_image_of_injective S (smul_right_injective _ (by norm_num))
  have hthue := ncard_le_of_isSeparated_subset_box (hfin.image _) (by linarith) hX_box hX_sep
  have hS_le : (S.ncard : ℝ) ≤ 2 / Real.sqrt 3 * (2 * R + 2 / Real.sqrt 3) ^ 2 := by
    calc (S.ncard : ℝ) = (X.ncard : ℝ) := by exact_mod_cast hX_card.symm
      _ ≤ 2 / Real.sqrt 3 * (2 * R + 2 / Real.sqrt 3) ^ 2 := hthue
  exact hcard.trans hS_le

/-- **Exact two-dimensional lattice sphere-packing density**:
`latticePackingDensity 2 = π / (2√3)`. -/
theorem latticePackingDensity_two_eq :
    latticePackingDensity 2 = Real.pi / (2 * Real.sqrt 3) := by
  refine le_antisymm ?_ pi_div_two_mul_sqrt_three_le_latticePackingDensity_two
  rw [latticePackingDensity_def]
  refine Real.sSup_le (fun ρ hρ ↦ ?_) (by positivity)
  rcases hρ with ⟨v, hv, rfl⟩
  have hsqrt : 0 < Real.sqrt 3 := sqrt_three_pos
  have hball : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi := by
    rw [MeasureTheory.measureReal_def, EuclideanSpace.volume_ball_fin_two]
    simp [ENNReal.toReal_ofReal Real.pi_nonneg]
  rw [hball]
  have hcovol_pos : 0 < volume.real (ZSpan.fundamentalDomain v) :=
    ENNReal.toReal_pos (volume_pos_zspan_fundamentalDomain v).ne'
      (volume_lt_top_zspan_fundamentalDomain v).ne
  have hcovol_ge : 2 * Real.sqrt 3 ≤ volume.real (ZSpan.fundamentalDomain v) := by
    by_contra hlt
    push Not at hlt
    have hdiff : 0 < 16 / volume.real (ZSpan.fundamentalDomain v) - 8 / Real.sqrt 3 := by
      have h1 : 8 / Real.sqrt 3 < 16 / volume.real (ZSpan.fundamentalDomain v) := by
        rw [div_lt_div_iff₀ hsqrt hcovol_pos]; linarith
      linarith
    let C := 16 / volume.real (ZSpan.fundamentalDomain v) - 8 / Real.sqrt 3
    let B := 16 / 3 + 8 / (3 * Real.sqrt 3)
    let R := max 1 ((B + 1) / C)
    have hR1 : 1 ≤ R := le_max_left _ _
    have hR := zspan_box_upper_bound_two v hv R hR1
    have hlhs : (4 * R) ^ 2 / volume.real (ZSpan.fundamentalDomain v) =
        (16 / volume.real (ZSpan.fundamentalDomain v)) * R ^ 2 := by ring
    have hrhs : 2 / Real.sqrt 3 * (2 * R + 2 / Real.sqrt 3) ^ 2 =
        8 / Real.sqrt 3 * R ^ 2 + 16 / 3 * R + 8 / (3 * Real.sqrt 3) := by
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hcu : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ', hsq]; ring
      calc 2 / Real.sqrt 3 * (2 * R + 2 / Real.sqrt 3) ^ 2
          = 8 / Real.sqrt 3 * R ^ 2 + 16 / (Real.sqrt 3 ^ 2) * R + 8 / (Real.sqrt 3 ^ 3) := by ring
        _ = 8 / Real.sqrt 3 * R ^ 2 + 16 / 3 * R + 8 / (3 * Real.sqrt 3) := by rw [hsq, hcu]
    have hR_lb : C * R ^ 2 ≤ 16 / 3 * R + 8 / (3 * Real.sqrt 3) := by
      dsimp only [C]; rw [hlhs, hrhs] at hR; linarith
    have hlin1 : 16 / 3 * R + 8 / (3 * Real.sqrt 3) ≤ B * R := by
      have h1 : 8 / (3 * Real.sqrt 3) ≤ 8 / (3 * Real.sqrt 3) * R :=
        le_mul_of_one_le_right (by positivity) hR1
      dsimp only [B]; linarith
    have hR_pos : 0 < R := by linarith
    have hstrict : (B + 1) * R ≤ C * R ^ 2 := by
      have hBC : (B + 1) / C ≤ R := le_max_right _ _
      have hmul : (B + 1) / C * C ≤ R * C := mul_le_mul_of_nonneg_right hBC hdiff.le
      rw [div_mul_cancel₀ _ hdiff.ne'] at hmul
      nlinarith
    linarith
  exact div_le_div_of_nonneg_left Real.pi_nonneg (by positivity) hcovol_ge

end PlanarDensity

end EuclideanGeometry
