module

public import PaperLib.Geometry.Convex.JohnUniqueness

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.PiLex
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Quantitative Helly Theorems for Volume and Diameter, and Fractional Helly

This module formalizes quantitative and fractional Helly theorems in Euclidean space
`EuclideanSpace ℝ (Fin d)`:

1. **Convex volume approximation and inscribed ellipsoids**: boundedness of positive finite-volume
   convex sets, compact full-dimensional convex body approximation from within, and inscribed
   ellipsoids of prescribed volume fraction `θ * v / d ^ d` via John's ellipsoid theorem.
2. **Quantitative Helly theorem for volume**: if every `2 * d`-tuple of a finite nonempty family of
   convex sets in `ℝ^d` (`d ≥ 1`) has intersection volume at least `1`, then the intersection of
   the entire family has volume at least `d ^ (-4 * d)`.
3. **Katchalski–Liu fractional Helly theorem**: if an `α`-fraction of `(d + 1)`-tuples from `n`
   convex sets in `ℝ^d` have nonempty intersection, then at least `(α / (d + 1)) * (n - d)` sets
   share a common point.
4. **Soberón's quantitative fractional Helly theorem for diameter**: if an `α`-fraction of
   `2 * d`-tuples from `n` convex sets in `ℝ^d` (`d ≥ 1`) have intersection diameter at least `1`,
   then a `β`-fraction (`β > 0` depending only on `d` and `α`) have intersection diameter at least
   `1 / (2 * √d)`.
5. **Concrete witnesses**: a non-vacuity witness on unit cubes in `ℝ^2` and a sharpness witness
   showing `2 * d - 1` fails for the quantitative volume Helly theorem.

## Main declarations

- `Convex.isBounded_of_volume_pos_of_volume_ne_top`: every convex set in
  `EuclideanSpace ℝ (Fin d)` with `0 < volume K` and `volume K ≠ ⊤` is bounded.
- `Convex.exists_isConvexBody_subset_of_volume_ge`: inner approximation of a convex set with
  `ENNReal.ofReal v ≤ volume K` (`0 < v`) by a full-dimensional convex body `L ⊆ K` with
  `ENNReal.ofReal (θ * v) ≤ volume L`.
- `Convex.exists_isEllipsoid_subset_of_volume_ge`: existence of an inscribed ellipsoid `E ⊆ K`
  with `volume E = ENNReal.ofReal (θ * v / (d : ℝ) ^ d)`.
- `Convex.quantitative_helly_volume`: quantitative Helly theorem for volume (`Finite` family).
- `Convex.quantitative_helly_volume_finset`: quantitative Helly theorem for volume (`Finset` form).
- `Convex.fractional_helly`: Katchalski–Liu fractional Helly theorem with explicit lower bound
  `(α / (d + 1)) * (n - d)`.
- `Convex.fractional_helly_linear`: proportional `∃ β > 0` form of fractional Helly.
- `Convex.fractional_helly_diameter_two_mul`: Soberón's quantitative fractional Helly theorem for
  diameter on `2 * d`-tuples.
- `Convex.quantitative_helly_volume_witness_finTwo`: non-vacuity witness on unit cubes in `ℝ^2`.
- `Convex.not_quantitative_helly_volume_two_mul_sub_one`: sharpness witness showing `2 * d - 1`
  fails for quantitative Helly volume.

## References

* Nóra Frankl, Attila Jung, István Tomon, *The Quantitative Fractional Helly theorem*,
  arXiv:2402.12268 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ENNReal InnerProductSpace Matrix Pointwise RealInnerProductSpace

namespace Convex

/-! ### Convex volume helper lemmas -/

section VolumeHelpers

private lemma smul_closedBall_one {d : ℕ} {r : ℝ} (hr : 0 < r) :
    r • closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 =
      closedBall (0 : EuclideanSpace ℝ (Fin d)) r := by
  ext x; simp only [mem_smul_set, mem_closedBall_zero_iff]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ by
      rw [← hyx, norm_smul, Real.norm_of_nonneg hr.le]; exact mul_le_of_le_one_right hr.le hy,
    fun hx ↦ ⟨r⁻¹ • x, ?_, by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]; exact (inv_mul_le_one₀ hr).2 hx

private lemma tendsto_volume_inter_closedBall {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n : ℕ ↦ volume (S ∩ closedBall x₀ (n + 1 : ℝ))) atTop (𝓝 (volume S)) := by
  have hunion : (⋃ n : ℕ, S ∩ closedBall x₀ (n + 1 : ℝ)) = S := by
    ext x; simp only [mem_iUnion, mem_inter_iff, mem_closedBall]
    refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (dist x x₀); exact ⟨n, hx, by linarith⟩
  have ht := tendsto_measure_iUnion_atTop (μ := volume)
    (s := fun n : ℕ ↦ S ∩ closedBall x₀ (n + 1 : ℝ)) fun a b hab ↦
      inter_subset_inter_right S (closedBall_subset_closedBall (by gcongr))
  rwa [hunion] at ht

private lemma volume_preimage_pi_Icc {d : ℕ} (a b : Fin d → ℝ) :
    volume ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      Set.univ.pi (fun k : Fin d ↦ Set.Icc (a k) (b k))) =
    ∏ k : Fin d, ENNReal.ofReal (b k - a k) := by
  rw [(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi, Measure.pi_pi]
  simp only [Real.volume_Icc]

/-- Every convex set `K ⊆ EuclideanSpace ℝ (Fin d)` with `0 < volume K` and `volume K ≠ ⊤` is
bounded. -/
theorem isBounded_of_volume_pos_of_volume_ne_top {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Convex ℝ K)
    (hpos : 0 < volume K) (hfin : volume K ≠ ⊤) : Bornology.IsBounded K :=
  (Measure.isBounded_iff_measure_ne_top_of_convex volume hK
    ((hK.addHaar_pos_iff_interior_nonempty (μ := volume)).1 hpos)).2 hfin

/-- Given `1 ≤ d`, a convex set `K ⊆ EuclideanSpace ℝ (Fin d)` with `ENNReal.ofReal v ≤ volume K`
(`0 < v`), and `θ ∈ Set.Ioo (0 : ℝ) 1`, there exists a full-dimensional convex body `L ⊆ K` with
`ENNReal.ofReal (θ * v) ≤ volume L`. -/
theorem exists_isConvexBody_subset_of_volume_ge {d : ℕ} (hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Convex ℝ K) {v θ : ℝ} (hv : 0 < v)
    (hvol : ENNReal.ofReal v ≤ volume K) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ L ⊆ K, IsConvexBody L ∧ ENNReal.ofReal (θ * v) ≤ volume L := by
  obtain ⟨x₀, hx₀⟩ := (hK.addHaar_pos_iff_interior_nonempty (μ := volume)).1
    (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hv) hvol)
  have hlt : ENNReal.ofReal (θ * v) < volume K :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hv).2 (mul_lt_of_lt_one_left hv hθ.2)) hvol
  obtain ⟨n, hn⟩ := ((tendsto_volume_inter_closedBall K x₀).eventually (Ioi_mem_nhds hlt)).exists
  set B : Set (EuclideanSpace ℝ (Fin d)) := K ∩ closedBall x₀ (n + 1 : ℝ)
  have hB_conv : Convex ℝ B := hK.inter (convex_closedBall x₀ _)
  have hB_int : x₀ ∈ interior B := by
    rw [interior_inter]
    exact ⟨hx₀, mem_interior.2 ⟨ball x₀ (n + 1 : ℝ), ball_subset_closedBall, isOpen_ball,
      mem_ball_self (by positivity)⟩⟩
  have hB_fin : volume B ≠ ⊤ :=
    ((isCompact_closedBall x₀ (n + 1 : ℝ)).measure_lt_top.trans_le'
      (measure_mono inter_subset_right)).ne
  have hB_toReal : θ * v < (volume B).toReal := by
    simpa [ENNReal.toReal_ofReal (mul_pos hθ.1 hv).le] using ENNReal.toReal_strict_mono hB_fin hn
  have hB_pos : 0 < (volume B).toReal := lt_trans (mul_pos hθ.1 hv) hB_toReal
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  set r₀ : ℝ := (θ * v / (volume B).toReal) ^ ((d : ℝ)⁻¹)
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos (div_pos (mul_pos hθ.1 hv) hB_pos) _
  have hr₀_lt : r₀ < 1 := Real.rpow_lt_one (div_nonneg (mul_pos hθ.1 hv).le hB_pos.le)
    ((div_lt_one hB_pos).2 hB_toReal) (inv_pos.2 hd_pos)
  set s : ℝ := (r₀ + 1) / 2 with hs_def
  have hs_pos : 0 < s := by rw [hs_def]; linarith
  have hs_lt : s < 1 := by rw [hs_def]; linarith
  have hs_pow : θ * v / (volume B).toReal ≤ s ^ d := by
    rw [← show r₀ ^ d = θ * v / (volume B).toReal by
      rw [← Real.rpow_natCast,
        Real.rpow_inv_rpow (div_nonneg (mul_pos hθ.1 hv).le hB_pos.le) hd_pos.ne']]
    exact pow_le_pow_left₀ hr₀_pos.le (by rw [hs_def]; linarith) d
  let e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    AffineEquiv.homothetyUnitsMulHom x₀ (Units.mk0 s hs_pos.ne')
  set L : Set (EuclideanSpace ℝ (Fin d)) := e '' closure B
  have hL_sub_K : L ⊆ K := by
    rintro _ ⟨y, hy, rfl⟩
    have heq : e y = s • y + (1 - s) • x₀ := by
      simp only [e, AffineEquiv.coe_homothetyUnitsMulHom_apply, AffineMap.homothety_apply,
        Units.val_mk0, vsub_eq_sub, vadd_eq_add, smul_sub, sub_smul, one_smul]; abel
    have hmem : e y ∈ interior B :=
      heq ▸ hB_conv.combo_closure_interior_mem_interior hy hB_int hs_pos.le (sub_pos.2 hs_lt)
        (by ring)
    exact (interior_subset hmem).1
  have hclB_body : IsConvexBody (closure B) :=
    ⟨hB_conv.closure, (isCompact_closedBall x₀ (n + 1 : ℝ)).of_isClosed_subset isClosed_closure
      (closure_minimal inter_subset_right isClosed_closedBall),
      ⟨x₀, interior_mono subset_closure hB_int⟩⟩
  refine ⟨L, hL_sub_K, hclB_body.image_affineEquiv e, ?_⟩
  have hdet : LinearMap.det e.linear.toLinearMap = s ^ d := by
    have hlin : e.linear.toLinearMap = s • LinearMap.id := by
      ext x k
      have h1 : e.linear x = e (x + x₀) - e x₀ := by
        have h := e.map_vadd x₀ x
        simp only [vadd_eq_add] at h
        exact eq_sub_of_add_eq h.symm
      change (e.linear x) k = s * x k
      rw [h1]; simp [e, AffineMap.homothety_apply]
    rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  have hvol_L : volume L = ENNReal.ofReal (s ^ d) * volume (closure B) := by
    rw [Measure.addHaar_image_affineEquiv volume e, hdet, abs_of_pos (pow_pos hs_pos d)]
  calc ENNReal.ofReal (θ * v)
      ≤ ENNReal.ofReal (s ^ d * (volume B).toReal) :=
        ENNReal.ofReal_le_ofReal ((div_le_iff₀ hB_pos).1 hs_pow)
    _ = ENNReal.ofReal (s ^ d) * volume B := by
        rw [ENNReal.ofReal_mul (pow_nonneg hs_pos.le d), ENNReal.ofReal_toReal hB_fin]
    _ ≤ ENNReal.ofReal (s ^ d) * volume (closure B) := by gcongr; exact subset_closure
    _ = volume L := hvol_L.symm

/-- Given `1 ≤ d`, a convex set `K ⊆ EuclideanSpace ℝ (Fin d)` with `ENNReal.ofReal v ≤ volume K`
(`0 < v`), and `θ ∈ Set.Ioo (0 : ℝ) 1`, there exists an ellipsoid `E ⊆ K` with
`volume E = ENNReal.ofReal (θ * v / (d : ℝ) ^ d)`. -/
theorem exists_isEllipsoid_subset_of_volume_ge {d : ℕ} (hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Convex ℝ K) {v θ : ℝ} (hv : 0 < v)
    (hvol : ENNReal.ofReal v ≤ volume K) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ E ⊆ K, IsEllipsoid E ∧ volume E = ENNReal.ofReal (θ * v / (d : ℝ) ^ d) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := ⟨⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) ⟨0, hd⟩; norm_num at this⟩⟩
  obtain ⟨L, hLK, hL_body, hL_vol⟩ := exists_isConvexBody_subset_of_volume_ge hd hK hv hvol hθ
  obtain ⟨e, hball_sub, hL_sub, -⟩ :=
    exists_affineEquiv_john_ellipsoid hL_body.convex hL_body.isCompact hL_body.nonempty_interior
  rw [finrank_euclideanSpace_fin] at hL_sub
  set E₀ : Set (EuclideanSpace ℝ (Fin d)) := e.symm '' closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
  have hE₀_sub_L : E₀ ⊆ L := by
    rintro _ ⟨x, hx, rfl⟩; obtain ⟨y, hy, hyx⟩ := hball_sub hx; simpa [← hyx] using hy
  have hE₀_ell : IsEllipsoid E₀ := ⟨e.symm, rfl⟩
  have hvol_eL_le : volume (e '' L) ≤
      ENNReal.ofReal ((d : ℝ) ^ d) * volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    (measure_mono hL_sub).trans_eq <| by
      rw [← smul_closedBall_one hd_pos, Measure.addHaar_smul_of_nonneg volume hd_pos.le,
        finrank_euclideanSpace_fin]
  have hvol_L_le : volume L ≤ ENNReal.ofReal ((d : ℝ) ^ d) * volume E₀ := by
    have hL_eq : L = e.symm '' (e '' L) := by ext x; simp
    rw [hL_eq, Measure.addHaar_image_affineEquiv volume e.symm,
      Measure.addHaar_image_affineEquiv volume e.symm]
    calc ENNReal.ofReal |LinearMap.det e.symm.linear.toLinearMap| * volume (e '' L)
        ≤ ENNReal.ofReal |LinearMap.det e.symm.linear.toLinearMap| *
          (ENNReal.ofReal ((d : ℝ) ^ d) *
            volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) := by gcongr
      _ = ENNReal.ofReal ((d : ℝ) ^ d) *
          (ENNReal.ofReal |LinearMap.det e.symm.linear.toLinearMap| *
            volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) := by ring
  have hE₀_fin : volume E₀ ≠ ⊤ := hE₀_ell.measure_ne_top volume
  have hE₀_pos : 0 < (volume E₀).toReal := hE₀_ell.measureReal_pos volume
  have hvol_E₀_ge : θ * v / (d : ℝ) ^ d ≤ (volume E₀).toReal := by
    have hle_r := ENNReal.toReal_mono (by finiteness) (hL_vol.trans hvol_L_le)
    rw [ENNReal.toReal_ofReal (mul_pos hθ.1 hv).le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hd_pos.le d)] at hle_r
    exact (div_le_iff₀' (pow_pos hd_pos d)).2 hle_r
  set t : ℝ := (θ * v / (d : ℝ) ^ d) / (volume E₀).toReal
  have ht_pos : 0 < t := div_pos (div_pos (mul_pos hθ.1 hv) (pow_pos hd_pos d)) hE₀_pos
  set r : ℝ := t ^ ((d : ℝ)⁻¹)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos ht_pos _
  have hr_le : r ≤ 1 :=
    Real.rpow_le_one ht_pos.le ((div_le_one hE₀_pos).2 hvol_E₀_ge) (inv_nonneg.2 hd_pos.le)
  set E : Set (EuclideanSpace ℝ (Fin d)) :=
    e.symm '' closedBall (0 : EuclideanSpace ℝ (Fin d)) r
  refine ⟨E, (image_mono (closedBall_subset_closedBall hr_le)).trans (hE₀_sub_L.trans hLK),
    (isEllipsoid_closedBall 0 hr_pos).image_affineEquiv e.symm, ?_⟩
  have h1 : volume E = ENNReal.ofReal (r ^ d) * volume E₀ := by
    rw [Measure.addHaar_image_affineEquiv volume e.symm, ← smul_closedBall_one hr_pos,
      Measure.addHaar_smul_of_nonneg volume hr_pos.le, finrank_euclideanSpace_fin,
      Measure.addHaar_image_affineEquiv volume e.symm]; ring
  rw [h1, show r ^ d = t by rw [← Real.rpow_natCast, Real.rpow_inv_rpow ht_pos.le hd_pos.ne'],
    ← ENNReal.ofReal_toReal hE₀_fin, ← ENNReal.ofReal_mul ht_pos.le]
  exact congrArg ENNReal.ofReal (div_mul_cancel₀ _ hE₀_pos.ne')
end VolumeHelpers
/-! ### Quantitative Helly theorem for volume -/
section QuantitativeHellyVolume
private lemma le_of_lt_on_interior {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : Convex ℝ C) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior C)
    {f : StrongDual ℝ (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ a ∈ interior C, f a < f p) : ∀ x ∈ C, f x ≤ f p := by
  intro x hx
  have hfp_pos : 0 < f p := by simpa using hf 0 h0
  by_contra hgt; push Not at hgt
  have hfx_pos : 0 < f x := lt_trans hfp_pos hgt
  set ε : ℝ := (f x - f p) / (2 * f x)
  have hε_pos : 0 < ε := div_pos (sub_pos.2 hgt) (by positivity)
  have hε_lt : ε < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hfy := hf _ (hC.combo_self_interior_mem_interior hx h0 (a := 1 - ε) (b := ε)
    (by linarith) hε_pos (by ring))
  rw [smul_zero, add_zero, map_smul, smul_eq_mul] at hfy
  have hval : (1 - ε) * f x = (f x + f p) / 2 := by
    dsimp only [ε]; field_simp [hfx_pos.ne']; ring
  linarith

private lemma inner_le_one_of_closedBall_subset_of_notMem_interior {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : Convex ℝ C)
    (hball : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ C)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (hu_not : u ∉ interior C) :
    ∀ x ∈ C, ⟪x, u⟫_ℝ ≤ 1 := by
  have hball_int : ball (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ interior C :=
    isOpen_ball.subset_interior_iff.2 (ball_subset_closedBall.trans hball)
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hC.interior isOpen_interior hu_not
  set w : EuclideanSpace ℝ (Fin d) := (InnerProductSpace.toDual ℝ _).symm f
  have hfw (x : EuclideanSpace ℝ (Fin d)) : f x = ⟪w, x⟫_ℝ :=
    InnerProductSpace.toDual_symm_apply.symm
  have h0_int : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior C := hball_int (mem_ball_self one_pos)
  have hwu_pos : 0 < ⟪w, u⟫_ℝ := by simpa [hfw] using hf 0 h0_int
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 fun h ↦ by
    rw [h, inner_zero_left] at hwu_pos; exact lt_irrefl _ hwu_pos
  have hnorm_le : ‖w‖ ≤ ⟪w, u⟫_ℝ := by
    by_contra hlt; push Not at hlt
    set t : ℝ := (⟪w, u⟫_ℝ + ‖w‖) / (2 * ‖w‖)
    have ht_lt : t < 1 := (div_lt_one (by positivity)).2 (by linarith)
    have hz_ball : (t * ‖w‖⁻¹) • w ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc,
        inv_mul_cancel₀ hw_pos.ne', mul_one]; exact ht_lt
    have hfz := hf _ (hball_int hz_ball)
    rw [hfw, hfw, inner_smul_right, real_inner_self_eq_norm_sq] at hfz
    have heq : t * ‖w‖⁻¹ * ‖w‖ ^ 2 = (⟪w, u⟫_ℝ + ‖w‖) / 2 := by
      dsimp only [t]; field_simp [hw_pos.ne']
    linarith
  have heq_wu : ⟪w, u⟫_ℝ = ‖w‖ := le_antisymm (by simpa [hu] using real_inner_le_norm w u) hnorm_le
  have hw_eq : w = ‖w‖ • u := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 <| by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hw_pos.le, hu, mul_one,
      inner_smul_right, heq_wu]; ring))
  intro x hx
  have hwx : ⟪w, x⟫_ℝ ≤ ⟪w, u⟫_ℝ := by simpa [hfw] using le_of_lt_on_interior hC h0_int hf x hx
  rw [hw_eq, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
    conj_trivial, real_inner_comm] at hwx
  exact (mul_le_iff_le_one_right hw_pos).1 hwx

private lemma closedBall_inv_subset_convexHull_of_john {d m : ℕ} (hd : 1 ≤ d)
    {u : Fin m → EuclideanSpace ℝ (Fin d)} {c : Fin m → ℝ}
    (hu : ∀ j, ‖u j‖ = 1) (hc : ∀ j, 0 < c j) (hcsum : ∑ j, c j = d)
    (hid : ∑ j, c j • rankOne ℝ (u j) (u j) = ContinuousLinearMap.id ℝ _)
    (hzero : ∑ j, c j • u j = 0) :
    closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / (d : ℝ)) ⊆ convexHull ℝ (range u) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  set Q : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (range u)
  intro z hz; by_contra hzQ
  obtain ⟨f, α, hfQ, hfz⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) ((Set.finite_range u).isCompact_convexHull ℝ).isClosed hzQ
  set w : EuclideanSpace ℝ (Fin d) := (InnerProductSpace.toDual ℝ _).symm f
  have hfw (x : EuclideanSpace ℝ (Fin d)) : f x = ⟪w, x⟫_ℝ :=
    InnerProductSpace.toDual_symm_apply.symm
  have h0Q : (0 : EuclideanSpace ℝ (Fin d)) ∈ Q := by
    have hsum1 : ∑ j : Fin m, c j / (d : ℝ) = 1 := by
      rw [← Finset.sum_div, hcsum, div_self hd_pos.ne']
    have hcomb : ∑ j : Fin m, (c j / (d : ℝ)) • u j = 0 := by
      calc ∑ j : Fin m, (c j / (d : ℝ)) • u j = (d : ℝ)⁻¹ • ∑ j : Fin m, c j • u j := by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, div_eq_inv_mul]
        _ = 0 := by rw [hzero, smul_zero]
    exact hcomb ▸ (convex_convexHull ℝ _).sum_mem (fun j _ ↦ div_nonneg (hc j).le hd_pos.le)
      hsum1 fun j _ ↦ subset_convexHull ℝ _ (mem_range_self j)
  have hwz_pos : 0 < ⟪w, z⟫_ℝ :=
    lt_trans (by simpa [hfw] using hfQ 0 h0Q) (by simpa [hfw] using hfz)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 fun h ↦ by
    rw [h, inner_zero_left] at hwz_pos; exact lt_irrefl _ hwz_pos
  set v : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
  set t : ℝ := α / ‖w‖
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  have hvu_lt : ∀ j, ⟪v, u j⟫_ℝ < t := fun j ↦ by
    rw [real_inner_smul_left, ← div_eq_inv_mul]
    exact (div_lt_div_iff_of_pos_right hw_pos).2
      (by simpa [hfw] using hfQ (u j) (subset_convexHull ℝ _ (mem_range_self j)))
  have ht_lt : t < 1 / (d : ℝ) := lt_of_lt_of_le
    (by rw [real_inner_smul_left, ← div_eq_inv_mul]
        exact (div_lt_div_iff_of_pos_right hw_pos).2 (by simpa [hfw] using hfz))
    ((real_inner_le_norm v z).trans (by rw [hv_norm, one_mul]; exact mem_closedBall_zero_iff.1 hz))
  have hsum_zero : ∑ j, c j * ⟪v, u j⟫_ℝ = 0 := by
    simpa only [inner_sum, inner_smul_right, inner_zero_right] using
      congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪v, x⟫_ℝ) hzero
  have hsum_sq : ∑ j, c j * ⟪v, u j⟫_ℝ ^ 2 = 1 := by
    have h1 := congrArg (fun A : _ →L[ℝ] _ ↦ ⟪v, A v⟫_ℝ) hid
    simp only [_root_.sum_apply, _root_.smul_apply, rankOne_apply, ContinuousLinearMap.id_apply,
      inner_sum, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow] at h1
    rw [← h1]; exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm (u j) v]; ring
  have hle : (1 : ℝ) ≤ t * (d : ℝ) := by
    calc (1 : ℝ) = ∑ j, c j * ⟪v, u j⟫_ℝ ^ 2 := hsum_sq.symm
      _ = ∑ j, c j * (t - ⟪v, u j⟫_ℝ) * (-⟪v, u j⟫_ℝ) := by
          have hexp : ∑ j, c j * (t - ⟪v, u j⟫_ℝ) * (-⟪v, u j⟫_ℝ) =
              ∑ j, c j * ⟪v, u j⟫_ℝ ^ 2 - t * ∑ j, c j * ⟪v, u j⟫_ℝ := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hexp, hsum_zero, mul_zero, sub_zero]
      _ ≤ ∑ j, c j * (t - ⟪v, u j⟫_ℝ) * 1 := by
          refine Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hc j).le (sub_nonneg.2 (hvu_lt j).le))
          have habs : |⟪v, u j⟫_ℝ| ≤ 1 := by
            simpa [hv_norm, hu j] using abs_real_inner_le_norm v (u j)
          exact neg_le.1 (abs_le.1 habs).1
      _ = t * (∑ j, c j) - ∑ j, c j * ⟪v, u j⟫_ℝ := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = t * (d : ℝ) := by rw [hcsum, hsum_zero, sub_zero]
  have hlt1 : t * (d : ℝ) < 1 := by
    have := mul_lt_mul_of_pos_right ht_lt hd_pos; rwa [one_div_mul_cancel hd_pos.ne'] at this
  linarith

private lemma exists_tuple_abs_det_ge {d m : ℕ} (hd : 1 ≤ d)
    {u : Fin m → EuclideanSpace ℝ (Fin d)}
    (hsub : closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / (d : ℝ)) ⊆ convexHull ℝ (range u)) :
    ∃ v : Fin d → Fin m,
      ((d : ℝ)⁻¹) ^ d ≤ |(Matrix.of (fun k r : Fin d ↦ u (v k) r)).det| := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hm_ne : Nonempty (Fin m) := by
    obtain ⟨_, j, rfl⟩ := (convexHull_nonempty_iff (𝕜 := ℝ)).1
      ⟨0, hsub (mem_closedBall_self (by positivity))⟩
    exact ⟨j⟩
  have hcomb : ∀ k : Fin d, ∃ w : Fin m → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧
      ∑ j, w j • u j = (d : ℝ)⁻¹ • EuclideanSpace.single k (1 : ℝ) := by
    intro k
    have hmem : (d : ℝ)⁻¹ • EuclideanSpace.single k (1 : ℝ) ∈ convexHull ℝ (range u) := hsub <| by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd_pos.le),
        PiLp.norm_single, norm_one, mul_one, one_div]
    obtain ⟨ι, _, w', y', hw'0, hw'1, hy', hsum'⟩ := mem_convexHull_iff_exists_fintype.1 hmem
    choose f' hf' using hy'
    refine ⟨fun j ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ f' i = j), w' i,
      fun j ↦ Finset.sum_nonneg fun i _ ↦ hw'0 i, ?_, ?_⟩
    · dsimp only
      rw [Finset.sum_fiberwise_of_maps_to (g := f') (t := Finset.univ)
        (fun i _ ↦ Finset.mem_univ _)]; exact hw'1
    · calc ∑ j : Fin m, (∑ i ∈ Finset.univ.filter (fun i ↦ f' i = j), w' i) • u j
          = ∑ j : Fin m, ∑ i ∈ Finset.univ.filter (fun i ↦ f' i = j), w' i • u (f' i) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2]
        _ = ∑ i : ι, w' i • u (f' i) :=
            Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
        _ = (d : ℝ)⁻¹ • EuclideanSpace.single k (1 : ℝ) := by simpa only [hf'] using hsum'
  choose w hw0 hw1 hwsum using hcomb
  obtain ⟨v₀, -, hv₀_max⟩ := (Finset.univ : Finset (Fin d → Fin m)).exists_max_image
    (fun v ↦ |(Matrix.of (fun k r : Fin d ↦ u (v k) r)).det|)
    ⟨fun _ ↦ Classical.arbitrary (Fin m), Finset.mem_univ _⟩
  refine ⟨v₀, ?_⟩
  set M : ℝ := |(Matrix.of (fun k r : Fin d ↦ u (v₀ k) r)).det|
  let row : Fin d → (Fin d → ℝ) := fun k r ↦ ((d : ℝ)⁻¹ • EuclideanSpace.single k (1 : ℝ)) r
  have hrow_eq : row = fun k ↦ ∑ j : Fin m, w k j • (fun r ↦ u j r) := by
    ext k r; dsimp only [row]; rw [← hwsum k]; simp [Finset.sum_apply]
  have hdet_row : (Matrix.of row).det = ((d : ℝ)⁻¹) ^ d := by
    have hdiag : Matrix.of row = Matrix.diagonal (fun _ : Fin d ↦ (d : ℝ)⁻¹) := by
      ext k r; by_cases hkr : k = r
      · subst hkr; simp [row, EuclideanSpace.single]
      · simp [row, Matrix.diagonal_apply_ne _ hkr, EuclideanSpace.single, Ne.symm hkr]
    rw [hdiag, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hdet_expand : (Matrix.of row).det =
      ∑ v : Fin d → Fin m, (∏ k : Fin d, w k (v k)) *
        (Matrix.of (fun k r : Fin d ↦ u (v k) r)).det := by
    let D : (Fin d → Fin d → ℝ) →ₘₗ[ℝ] ℝ :=
      (Matrix.detRowAlternating : AlternatingMap ℝ (Fin d → ℝ) ℝ (Fin d)).toMultilinearMap
    change D row = _
    rw [hrow_eq, D.map_sum]
    exact Finset.sum_congr rfl fun v _ ↦ D.map_smul_univ (fun k ↦ w k (v k)) (fun k r ↦ u (v k) r)
  have hle_M : |(Matrix.of row).det| ≤ M := by
    rw [hdet_expand]
    calc |∑ v : Fin d → Fin m, (∏ k, w k (v k)) * (Matrix.of (fun k r ↦ u (v k) r)).det|
        ≤ ∑ v : Fin d → Fin m, |(∏ k, w k (v k)) * (Matrix.of (fun k r ↦ u (v k) r)).det| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v : Fin d → Fin m, (∏ k, w k (v k)) * M := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun k _ ↦ hw0 k (v k))]
          exact mul_le_mul_of_nonneg_left (hv₀_max v (Finset.mem_univ v))
            (Finset.prod_nonneg fun k _ ↦ hw0 k (v k))
      _ = M := by rw [← Finset.sum_mul, ← Fintype.prod_sum]; simp [hw1]
  rwa [hdet_row, abs_of_pos (pow_pos (inv_pos.2 hd_pos) d)] at hle_M

private lemma exists_finset_card_le_dim_of_frontier_convexHull {d m : ℕ}
    {u : Fin m → EuclideanSpace ℝ (Fin d)}
    (h0_int : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (range u)))
    {p : EuclideanSpace ℝ (Fin d)} (hp_mem : p ∈ convexHull ℝ (range u))
    (hp_not_int : p ∉ interior (convexHull ℝ (range u))) :
    ∃ F : Finset (Fin m), F.card ≤ d ∧ p ∈ convexHull ℝ (u '' (F : Set (Fin m))) := by
  classical
  obtain ⟨f, hf⟩ :=
    geometric_hahn_banach_open_point (convex_convexHull ℝ _).interior isOpen_interior hp_not_int
  have hfp_pos : 0 < f p := by simpa using hf 0 h0_int
  have hf_le := le_of_lt_on_interior (convex_convexHull ℝ _) h0_int hf
  set A : Set (EuclideanSpace ℝ (Fin d)) := {x ∈ range u | f x = f p}
  have hp_in_A : p ∈ convexHull ℝ A := by
    obtain ⟨ι, _, w, y, hw0, hw1, hy, hsum⟩ := mem_convexHull_iff_exists_fintype.1 hp_mem
    let S : Finset ι := Finset.univ.filter (fun i ↦ 0 < w i)
    have hS_sum1 : ∑ i ∈ S, w i = 1 := by
      rw [← hw1]; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hiS ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hiS
      exact le_antisymm hiS (hw0 i)
    have hS_comb : ∑ i ∈ S, w i • y i = p := by
      rw [← hsum]; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hiS ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hiS
      rw [le_antisymm hiS (hw0 i), zero_smul]
    rw [← hS_comb]
    refine (convex_convexHull ℝ A).sum_mem (fun i _ ↦ hw0 i) hS_sum1 fun i hi ↦
      subset_convexHull ℝ A ⟨hy i, le_antisymm (hf_le _ (subset_convexHull ℝ _ (hy i))) ?_⟩
    by_contra hlt; push Not at hlt
    have hstrict : ∑ k : ι, w k * f (y k) < ∑ k : ι, w k * f p :=
      Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left
        (hf_le _ (subset_convexHull ℝ _ (hy k))) (hw0 k))
        ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hlt (Finset.mem_filter.1 hi).2⟩
    have hsum_f : ∑ k : ι, w k * f (y k) = f p := by
      simpa [map_sum, map_smul, smul_eq_mul] using congrArg f hsum
    rw [← Finset.sum_mul, hw1, one_mul] at hstrict; linarith
  obtain ⟨ι, _, z, w, hzA, haff, hw0, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hp_in_A
  have hker_le : vectorSpan ℝ (range z) ≤ LinearMap.ker f.toLinearMap := by
    rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩
    change f (x - y) = 0; rw [map_sub]; linarith [(hzA hx).2, (hzA hy).2]
  have hker_ne : LinearMap.ker f.toLinearMap ≠ ⊤ := fun htop ↦ by
    have hmem : p ∈ LinearMap.ker f.toLinearMap := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hmem; linarith
  have hfinrank_lt : finrank ℝ (LinearMap.ker f.toLinearMap) < d := by
    have h1 := Submodule.finrank_lt hker_ne; rwa [finrank_euclideanSpace_fin] at h1
  have hcard_le : Fintype.card ι ≤ d := haff.card_le_finrank_succ.trans
    (Nat.succ_le_of_lt ((Submodule.finrank_mono hker_le).trans_lt hfinrank_lt))
  choose idx hidx using fun i : ι ↦ (hzA (mem_range_self i)).1
  refine ⟨Finset.univ.image idx, Finset.card_image_le.trans (by simpa using hcard_le), ?_⟩
  rw [← hsum]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ (hw0 i).le) hw1 fun i _ ↦
    subset_convexHull ℝ _ ⟨idx i, Finset.mem_coe.2 (Finset.mem_image_of_mem idx
      (Finset.mem_univ i)), hidx i⟩

private lemma quantitative_helly_volume_compact_interior {d : ℕ} (hd : 1 ≤ d)
    {ι : Type*} [Finite ι] [Nonempty ι]
    {K : ι → Set (EuclideanSpace ℝ (Fin d))}
    (hconv : ∀ i, Convex ℝ (K i)) (hcomp : ∀ i, IsCompact (K i))
    (hint : (interior (⋂ i, K i)).Nonempty)
    (hsub : ∀ f : Fin (2 * d) → ι, 1 ≤ volume (⋂ j, K (f j))) :
    ENNReal.ofReal ((d : ℝ) ^ (-(4 : ℝ) * d)) ≤ volume (⋂ i, K i) := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  set M : Set (EuclideanSpace ℝ (Fin d)) := ⋂ i, K i
  have hM_comp : IsCompact M := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    rw [show M = K i₀ ∩ M from (inter_eq_right.2 (iInter_subset K i₀)).symm]
    exact (hcomp i₀).inter_right (isClosed_iInter fun i ↦ (hcomp i).isClosed)
  obtain ⟨e, he_john⟩ := exists_affineEquiv_isAffineJohnPosition hM_comp hint
  set K' : ι → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦ e '' K i
  set M' : Set (EuclideanSpace ℝ (Fin d)) := e '' M
  have hM'_eq : M' = ⋂ i, K' i := by
    ext y; simp only [M', M, K', mem_image, mem_iInter]
    refine ⟨by rintro ⟨x, hx, rfl⟩ i; exact ⟨x, hx i, rfl⟩, fun h ↦
      ⟨e.symm y, fun i ↦ ?_, e.apply_symm_apply y⟩⟩
    obtain ⟨x, hx, hxy⟩ := h i; rwa [show e.symm y = x by rw [← hxy, e.symm_apply_apply]]
  obtain ⟨m, u, c, hu_contact, hc_pos, hcsum, hid, hzero⟩ :=
    he_john.exists_sum_rankOne_eq_id_and_sum_eq_zero
      ((convex_iInter hconv).affine_image e.toAffineMap)
      (hM_comp.image e.toContinuousAffineEquiv.continuous)
  rw [finrank_euclideanSpace_fin] at hcsum
  have hu_norm : ∀ j, ‖u j‖ = 1 := fun j ↦ (hu_contact j).1
  have hphi_ex : ∀ j : Fin m, ∃ i : ι, u j ∉ interior (K' i) := fun j ↦ by
    have hu_not_M' : u j ∉ interior M' := fun hmem ↦ by
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior (u j) hmem
      have hy_ball : (1 + r / 2) • u j ∈ ball (u j) r := by
        rw [mem_ball, dist_eq_norm, show (1 + r / 2) • u j - u j = (r / 2) • u j by
            rw [add_smul, one_smul]; abel,
          norm_smul, Real.norm_of_nonneg (by positivity), hu_norm j, mul_one]; linarith
      have hle := (hu_contact j).2 _ (interior_subset (hball hy_ball))
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm j, one_pow, mul_one] at hle
      linarith
    rw [hM'_eq, interior_iInter_of_finite] at hu_not_M'
    simpa [mem_iInter] using hu_not_M'
  choose φ hφ using hphi_ex
  have hK'_half : ∀ j : Fin m, ∀ x ∈ K' (φ j), ⟪x, u j⟫_ℝ ≤ 1 := fun j ↦
    inner_le_one_of_closedBall_subset_of_notMem_interior ((hconv (φ j)).affine_image e.toAffineMap)
      (he_john.closedBall_subset.trans (hM'_eq ▸ iInter_subset K' (φ j))) (hu_norm j) (hφ j)
  set Q : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (range u)
  have hball_Q : closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / (d : ℝ)) ⊆ Q :=
    closedBall_inv_subset_convexHull_of_john hd hu_norm hc_pos hcsum hid hzero
  obtain ⟨v, hv_det⟩ := exists_tuple_abs_det_ge hd hball_Q
  set b₀ : EuclideanSpace ℝ (Fin d) := (d : ℝ)⁻¹ • ∑ k : Fin d, u (v k)
  have hb₀_ne : b₀ ≠ 0 := fun h0 ↦ by
    have hsum0 : ∑ k : Fin d, u (v k) = 0 :=
      (smul_eq_zero.1 h0).resolve_left (inv_ne_zero hd_pos.ne')
    let A : Matrix (Fin d) (Fin d) ℝ := Matrix.of (fun k r : Fin d ↦ u (v k) r)
    have hdetT : Aᵀ.det ≠ 0 := by
      rw [Matrix.det_transpose]
      exact abs_pos.1 (lt_of_lt_of_le (pow_pos (inv_pos.2 hd_pos) d) hv_det)
    have hvec : Aᵀ *ᵥ (fun _ : Fin d ↦ (1 : ℝ)) = 0 := by
      ext r; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, A, Matrix.of_apply,
        mul_one, Pi.zero_apply]
      simpa using congrFun (congrArg WithLp.ofLp hsum0) r
    have h0' : (fun _ : Fin d ↦ (1 : ℝ)) = 0 := by
      have hmul : Aᵀ⁻¹ *ᵥ (Aᵀ *ᵥ (fun _ : Fin d ↦ (1 : ℝ))) = 0 := by rw [hvec, Matrix.mulVec_zero]
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdetT),
        Matrix.one_mulVec] at hmul
    have := congrFun h0' ⟨0, hd⟩; norm_num at this
  have hb₀_norm : ‖b₀‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd_pos.le)]
    calc (d : ℝ)⁻¹ * ‖∑ k : Fin d, u (v k)‖
        ≤ (d : ℝ)⁻¹ * ∑ k : Fin d, ‖u (v k)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hd_pos.le)
      _ = 1 := by simp [hu_norm, inv_mul_cancel₀ hd_pos.ne']
  set raySet : Set ℝ := {t : ℝ | 0 ≤ t ∧ (-t) • b₀ ∈ Q}
  have hQ_comp : IsCompact Q := (Set.finite_range u).isCompact_convexHull ℝ
  have hray_mem_inv : (d : ℝ)⁻¹ ∈ raySet := ⟨inv_nonneg.2 hd_pos.le, hball_Q <| by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (inv_pos.2 hd_pos), one_div]
    exact mul_le_of_le_one_right (inv_nonneg.2 hd_pos.le) hb₀_norm⟩
  have hray_bdd : BddAbove raySet := by
    obtain ⟨R, hR⟩ := hQ_comp.isBounded.subset_closedBall 0
    refine ⟨R / ‖b₀‖, fun t ht ↦ (le_div_iff₀ (norm_pos_iff.2 hb₀_ne)).2 ?_⟩
    have hnorm := mem_closedBall_zero_iff.1 (hR ht.2)
    rwa [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht.1] at hnorm
  set lam : ℝ := sSup raySet
  have hlam_mem : lam ∈ raySet :=
    (isClosed_Ici.inter
      (hQ_comp.isClosed.preimage (continuous_neg.smul continuous_const))).csSup_mem
      ⟨(d : ℝ)⁻¹, hray_mem_inv⟩ hray_bdd
  have hlam_ge : (d : ℝ)⁻¹ ≤ lam := le_csSup hray_bdd hray_mem_inv
  have hlam_pos : 0 < lam := lt_of_lt_of_le (inv_pos.2 hd_pos) hlam_ge
  set p : EuclideanSpace ℝ (Fin d) := (-lam) • b₀
  have hp_not_int : p ∉ interior Q := fun hmem ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hmem
    set δ : ℝ := r / (2 * ‖b₀‖)
    have hδ_pos : 0 < δ := div_pos hr (mul_pos two_pos (norm_pos_iff.2 hb₀_ne))
    have hp'_ball : (-(lam + δ)) • b₀ ∈ ball p r := by
      rw [mem_ball, dist_eq_norm, show (-(lam + δ)) • b₀ - p = (-δ) • b₀ by dsimp only [p]; module,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos]
      have hval : δ * ‖b₀‖ = r / 2 := by dsimp only [δ]; field_simp [(norm_pos_iff.2 hb₀_ne).ne']
      linarith
    exact not_lt_of_ge (le_csSup hray_bdd ⟨by linarith, interior_subset (hball hp'_ball)⟩)
      (by linarith)
  have h0_int_Q : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior Q :=
    interior_mono (ball_subset_closedBall.trans hball_Q)
      (by rw [isOpen_ball.interior_eq]; exact mem_ball_self (by positivity))
  obtain ⟨F, hF_card, hp_F⟩ := exists_finset_card_le_dim_of_frontier_convexHull h0_int_Q
    hlam_mem.2 hp_not_int
  set S : Finset (Fin m) := Finset.univ.image v ∪ F
  have hS_card : S.card ≤ 2 * d := (Finset.card_union_le _ _).trans <|
    (add_le_add Finset.card_image_le hF_card).trans_eq
      (by rw [Finset.card_univ, Fintype.card_fin, two_mul])
  have hS_ne : S.Nonempty :=
    ⟨v ⟨0, hd⟩, Finset.mem_union_left F (Finset.mem_image_of_mem v (Finset.mem_univ _))⟩
  obtain ⟨g, hg_mem, hg_surj⟩ :
      ∃ g : Fin (2 * d) → Fin m, (∀ a, g a ∈ S) ∧ ∀ j ∈ S, ∃ a, g a = j := by
    let eS := S.equivFin
    refine ⟨fun a ↦ if h : a.val < S.card then (eS.symm ⟨a.val, h⟩).val else hS_ne.choose,
      fun a ↦ ?_, fun j hj ↦ ?_⟩
    · dsimp only; split_ifs with h
      · exact (eS.symm ⟨a.val, h⟩).property
      · exact hS_ne.choose_spec
    · exact ⟨⟨(eS ⟨j, hj⟩).val, lt_of_lt_of_le
        (eS ⟨j, hj⟩).isLt hS_card⟩, by simp [(eS ⟨j, hj⟩).isLt]⟩
  set W : Set (EuclideanSpace ℝ (Fin d)) := ⋂ j ∈ S, K' (φ j)
  have hW_eq_image : W = e '' (⋂ a : Fin (2 * d), K (φ (g a))) := by
    ext y; simp only [W, K', mem_iInter, mem_image]
    refine ⟨fun hy ↦ ⟨e.symm y, fun a ↦ ?_, e.apply_symm_apply y⟩,
      by rintro ⟨x, hx, rfl⟩ j hj; obtain ⟨a, rfl⟩ := hg_surj j hj; exact ⟨x, hx a, rfl⟩⟩
    obtain ⟨x, hx, hxy⟩ := hy (g a) (hg_mem a)
    rwa [show e.symm y = x by rw [← hxy, e.symm_apply_apply]]
  have hW_p : ∀ x ∈ W, ⟪x, p⟫_ℝ ≤ 1 := by
    intro x hx
    have hhalf : u '' (F : Set (Fin m)) ⊆ {z : EuclideanSpace ℝ (Fin d) | ⟪x, z⟫_ℝ ≤ 1} := by
      rintro _ ⟨j, hj, rfl⟩
      exact hK'_half j x (mem_iInter₂.1 hx j (Finset.mem_union_right _ (Finset.mem_coe.1 hj)))
    have hconv_set : Convex ℝ {z : EuclideanSpace ℝ (Fin d) | ⟪x, z⟫_ℝ ≤ 1} := by
      intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      have h1 : ⟪x, z₁⟫_ℝ ≤ 1 := hz₁; have h2 : ⟪x, z₂⟫_ℝ ≤ 1 := hz₂
      change ⟪x, a • z₁ + b • z₂⟫_ℝ ≤ 1
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; nlinarith
    exact convexHull_min hhalf hconv_set hp_F
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun k : Fin d ↦ -⟪x, u (v k)⟫_ℝ)
      map_add' := fun x y ↦ by ext k; simp [inner_add_left]; ring
      map_smul' := fun r x ↦ by ext k; simp [real_inner_smul_left] }
  let Φ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    L.toAffineMap + AffineMap.const ℝ _ (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)))
  have hΦ_apply (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) : Φ x k = 1 - ⟪x, u (v k)⟫_ℝ := by
    simp [Φ, L]; ring
  have hW_box : Φ '' W ⊆ (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) (2 * (d : ℝ) ^ 2)) := by
    rintro _ ⟨x, hx, rfl⟩; simp only [mem_preimage, mem_univ_pi]
    have hnonneg : ∀ k : Fin d, 0 ≤ Φ x k := fun k ↦ by
      rw [hΦ_apply]
      have hvk : v k ∈ S := Finset.mem_union_left F (Finset.mem_image_of_mem v (Finset.mem_univ k))
      linarith [hK'_half (v k) x (mem_iInter₂.1 hx (v k) hvk)]
    have hsum_le : ∑ k : Fin d, Φ x k ≤ 2 * (d : ℝ) ^ 2 := by
      have hp_ineq := hW_p x hx
      have hp_exp : ⟪x, p⟫_ℝ = -(lam / (d : ℝ) * ∑ k : Fin d, ⟪x, u (v k)⟫_ℝ) := by
        simp only [p, b₀, real_inner_smul_right, inner_sum]; ring
      rw [hp_exp] at hp_ineq
      have hneg_sum : -∑ k : Fin d, ⟪x, u (v k)⟫_ℝ ≤ (d : ℝ) / lam := by
        have h1 : (lam / (d : ℝ)) * (-∑ k : Fin d, ⟪x, u (v k)⟫_ℝ) ≤ 1 := by linarith
        simpa [one_div_div] using (le_div_iff₀' (div_pos hlam_pos hd_pos)).2 h1
      have hdiv_le : (d : ℝ) / lam ≤ (d : ℝ) ^ 2 := by
        rw [div_le_iff₀ hlam_pos]
        calc (d : ℝ) = (d : ℝ) ^ 2 * (d : ℝ)⁻¹ := by field_simp [hd_pos.ne']
          _ ≤ (d : ℝ) ^ 2 * lam := mul_le_mul_of_nonneg_left hlam_ge (sq_nonneg _)
      have hsum_eq : ∑ k : Fin d, Φ x k = (d : ℝ) + (-∑ k : Fin d, ⟪x, u (v k)⟫_ℝ) := by
        calc ∑ k : Fin d, Φ x k = ∑ k : Fin d, (1 - ⟪x, u (v k)⟫_ℝ) :=
              Finset.sum_congr rfl fun k _ ↦ hΦ_apply x k
          _ = (d : ℝ) + (-∑ k : Fin d, ⟪x, u (v k)⟫_ℝ) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, mul_one]; ring
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith [hneg_sum.trans hdiv_le]
    intro k
    exact ⟨hnonneg k,
      (Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ k)).trans hsum_le⟩
  have hΦ_det : ((d : ℝ)⁻¹) ^ d ≤ |LinearMap.det Φ.linear| := by
    have hlin : Φ.linear = L := by ext x k; simp [Φ]
    rw [hlin]
    let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    have hmat : LinearMap.toMatrix b b L = -(Matrix.of (fun k r : Fin d ↦ u (v k) r)) := by
      ext k r; simp [LinearMap.toMatrix_apply, b, L, EuclideanSpace.inner_single_left]
    rw [← LinearMap.det_toMatrix b L, hmat, Matrix.det_neg, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul]; exact hv_det
  have hvol_ΦW : ENNReal.ofReal |LinearMap.det Φ.linear| * volume W ≤
      ENNReal.ofReal ((2 * (d : ℝ) ^ 2) ^ d) := by
    rw [← Measure.addHaar_image_affineMap]
    refine (measure_mono hW_box).trans_eq ?_
    rw [volume_preimage_pi_Icc]
    simp [Finset.prod_const, ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ) ^ 2)]
  have hvol_W_le : volume W ≤ ENNReal.ofReal (2 ^ d * (d : ℝ) ^ (3 * d)) := by
    have h1 : ENNReal.ofReal (((d : ℝ)⁻¹) ^ d) * volume W ≤
        ENNReal.ofReal ((2 * (d : ℝ) ^ 2) ^ d) :=
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hΦ_det) (by positivity)).trans hvol_ΦW
    have hmul := mul_le_mul_of_nonneg_left h1
      (by positivity : (0 : ℝ≥0∞) ≤ ENNReal.ofReal ((d : ℝ) ^ d))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hd_pos.le d), ← mul_pow,
      mul_inv_cancel₀ hd_pos.ne', one_pow, ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_mul (pow_nonneg hd_pos.le d)] at hmul
    refine hmul.trans_eq (congrArg ENNReal.ofReal ?_)
    rw [mul_pow, ← pow_mul]
    calc (d : ℝ) ^ d * (2 ^ d * (d : ℝ) ^ (2 * d))
        = 2 ^ d * ((d : ℝ) ^ d * (d : ℝ) ^ (2 * d)) := by ring
      _ = 2 ^ d * (d : ℝ) ^ (d + 2 * d) := by rw [pow_add]
      _ = 2 ^ d * (d : ℝ) ^ (3 * d) := by ring_nf
  have hvol_M'_ge : ENNReal.ofReal ((2 : ℝ) ^ d * ((Real.sqrt d)⁻¹) ^ d) ≤ volume M' := by
    have hcube : (Real.sqrt d)⁻¹ • symmUnitCube d ⊆
        closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rintro _ ⟨x, hx, rfl⟩
      rw [mem_closedBall_zero_iff, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg d))]
      exact (inv_mul_le_one₀ (Real.sqrt_pos.2 hd_pos)).2
        (mem_closedBall_zero_iff.1 (symmUnitCube_subset_closedBall d hx))
    calc ENNReal.ofReal ((2 : ℝ) ^ d * ((Real.sqrt d)⁻¹) ^ d)
        = ENNReal.ofReal (((Real.sqrt d)⁻¹) ^ d) * (2 : ℝ≥0∞) ^ d := by
          rw [mul_comm, ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.2 (Real.sqrt_nonneg d)) d),
            ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
      _ = volume ((Real.sqrt d)⁻¹ • symmUnitCube d) := by
          rw [Measure.addHaar_smul_of_nonneg volume (inv_nonneg.2 (Real.sqrt_nonneg d)),
            finrank_euclideanSpace_fin, volume_symmUnitCube]
      _ ≤ volume M' := measure_mono (hcube.trans he_john.closedBall_subset)
  have hdet_e_real : |LinearMap.det e.linear.toLinearMap| ≤ 2 ^ d * (d : ℝ) ^ (3 * d) := by
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
    calc ENNReal.ofReal |LinearMap.det e.linear.toLinearMap|
        = ENNReal.ofReal |LinearMap.det e.linear.toLinearMap| * 1 := (mul_one _).symm
      _ ≤ ENNReal.ofReal |LinearMap.det e.linear.toLinearMap| *
          volume (⋂ a : Fin (2 * d), K (φ (g a))) := by gcongr; exact hsub (φ ∘ g)
      _ = volume W := by rw [hW_eq_image, Measure.addHaar_image_affineEquiv volume e]
      _ ≤ ENNReal.ofReal (2 ^ d * (d : ℝ) ^ (3 * d)) := hvol_W_le
  rw [Measure.addHaar_image_affineEquiv volume e] at hvol_M'_ge
  have hM_fin : volume M ≠ ⊤ := hM_comp.measure_lt_top.ne
  have hM_real : (2 : ℝ) ^ d * ((Real.sqrt d)⁻¹) ^ d ≤
      |LinearMap.det e.linear.toLinearMap| * (volume M).toReal := by
    have h1 := ENNReal.toReal_mono (by finiteness) hvol_M'_ge
    rwa [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _)] at h1
  have hM_ge_div : ((Real.sqrt d)⁻¹) ^ d / (d : ℝ) ^ (3 * d) ≤ (volume M).toReal := by
    have h2 := hM_real.trans (mul_le_mul_of_nonneg_right hdet_e_real ENNReal.toReal_nonneg)
    have h2d : (0 : ℝ) < 2 ^ d := pow_pos two_pos d
    exact (div_le_iff₀' (pow_pos hd_pos (3 * d))).2 (by nlinarith)
  have hpow_le : (d : ℝ) ^ (-(4 : ℝ) * d) ≤ ((Real.sqrt d)⁻¹) ^ d / (d : ℝ) ^ (3 * d) := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hpow1 : ((d : ℝ)⁻¹) ^ d ≤ ((Real.sqrt d)⁻¹) ^ d := pow_le_pow_left₀
      (inv_nonneg.2 hd_pos.le) (inv_anti₀ (Real.sqrt_pos.2 hd_pos)
        (Real.sqrt_le_iff.2 ⟨hd_pos.le, by nlinarith⟩)) d
    rw [show (d : ℝ) ^ (-(4 : ℝ) * d) = ((d : ℝ)⁻¹) ^ d / (d : ℝ) ^ (3 * d) by
      rw [show -(4 : ℝ) * d = -((4 * d : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg hd_pos.le, Real.rpow_natCast, inv_pow, div_eq_mul_inv,
        ← mul_inv, ← pow_add, show d + 3 * d = 4 * d by omega]]
    exact div_le_div_of_nonneg_right hpow1 (pow_nonneg hd_pos.le (3 * d))
  rw [← ENNReal.ofReal_toReal hM_fin]
  exact ENNReal.ofReal_le_ofReal (hpow_le.trans hM_ge_div)

/-- **Quantitative Helly theorem for volume.** Let `1 ≤ d` and let `(F i)_{i : ι}` be a finite
nonempty family of convex sets in `EuclideanSpace ℝ (Fin d)`. If the intersection of every
`2 * d`-tuple of sets has Lebesgue volume at least `1`, then the intersection of the entire family
has volume at least `d ^ (-4 * d)`. -/
theorem quantitative_helly_volume {d : ℕ} (hd : 1 ≤ d) {ι : Type*} [Finite ι] [Nonempty ι]
    {F : ι → Set (EuclideanSpace ℝ (Fin d))} (hconv : ∀ i, Convex ℝ (F i))
    (hsub : ∀ f : Fin (2 * d) → ι, 1 ≤ volume (⋂ j, F (f j))) :
    ENNReal.ofReal ((d : ℝ) ^ (-(4 : ℝ) * d)) ≤ volume (⋂ i, F i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  suffices hθ_step : ∀ θ : ℝ, 0 < θ → θ < 1 →
      ENNReal.ofReal (θ * (d : ℝ) ^ (-(4 : ℝ) * d)) ≤ volume (⋂ i, F i) by
    have hle_all : ∀ k : ℕ,
        ENNReal.ofReal ((1 - ((k : ℝ) + 2)⁻¹) * (d : ℝ) ^ (-(4 : ℝ) * d)) ≤ volume (⋂ i, F i) := by
      intro k; have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hk_inv_lt : ((k : ℝ) + 2)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
      exact hθ_step (1 - ((k : ℝ) + 2)⁻¹) (sub_pos.2 hk_inv_lt) (by linarith [inv_pos.2 hk])
    have htend : Tendsto (fun k : ℕ ↦
        ENNReal.ofReal ((1 - ((k : ℝ) + 2)⁻¹) * (d : ℝ) ^ (-(4 : ℝ) * d)))
        atTop (𝓝 (ENNReal.ofReal ((d : ℝ) ^ (-(4 : ℝ) * d)))) := by
      have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 : Tendsto (fun k : ℕ ↦ (1 - ((k : ℝ) + 2)⁻¹) * (d : ℝ) ^ (-(4 : ℝ) * d))
          atTop (𝓝 ((1 - 0) * (d : ℝ) ^ (-(4 : ℝ) * d))) :=
        (tendsto_const_nhds.sub h1).mul tendsto_const_nhds
      rw [sub_zero, one_mul] at h2
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h2
    exact le_of_tendsto htend (Eventually.of_forall hle_all)
  intro θ hθ_pos hθ_lt
  have hR_each : ∀ f : Fin (2 * d) → ι,
      ∃ R : ℕ, ENNReal.ofReal θ ≤ volume ((⋂ j, F (f j)) ∩ closedBall 0 (R + 1 : ℝ)) := fun f ↦ by
    have hlt : ENNReal.ofReal θ < volume (⋂ j, F (f j)) := lt_of_lt_of_le
      (by simpa [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hθ_lt) (hsub f)
    obtain ⟨n, hn⟩ :=
      ((tendsto_volume_inter_closedBall (⋂ j, F (f j)) 0).eventually (Ioi_mem_nhds hlt)).exists
    exact ⟨n, hn.le⟩
  choose Rf hRf using hR_each
  set R : ℕ := Finset.univ.sup Rf
  set s : ℝ := θ ^ (-(d : ℝ)⁻¹)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hθ_pos _
  have hs_pow : s ^ d = θ⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hθ_pos.le, neg_mul,
      inv_mul_cancel₀ hd_pos.ne', Real.rpow_neg_one]
  set K₀ : ι → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦ s • (F i ∩ closedBall 0 (R + 1 : ℝ))
  set K : ι → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦ closure (K₀ i)
  have hK₀_conv : ∀ i, Convex ℝ (K₀ i) := fun i ↦ ((hconv i).inter (convex_closedBall 0 _)).smul s
  have hK_conv : ∀ i, Convex ℝ (K i) := fun i ↦ (hK₀_conv i).closure
  have hK_comp : ∀ i, IsCompact (K i) := fun i ↦ by
    have hsub_ball : K₀ i ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) (s * (R + 1 : ℝ)) := by
      rintro _ ⟨x, ⟨_, hxb⟩, rfl⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs_pos.le]
      exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hxb) hs_pos.le
    exact (isCompact_closedBall 0 (s * (R + 1 : ℝ))).of_isClosed_subset isClosed_closure
      (closure_minimal hsub_ball isClosed_closedBall)
  have hK₀_sub : ∀ f : Fin (2 * d) → ι, 1 ≤ volume (⋂ j, K₀ (f j)) := fun f ↦ by
    have hinter_eq : (⋂ j, K₀ (f j)) = s • ((⋂ j, F (f j)) ∩ closedBall 0 (R + 1 : ℝ)) := by
      ext y; simp only [K₀, mem_iInter, mem_smul_set, mem_inter_iff]
      refine ⟨fun h ↦ ⟨s⁻¹ • y, ⟨fun j ↦ ?_, ?_⟩,
          by rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]⟩,
        by rintro ⟨x, ⟨hx, hxb⟩, rfl⟩ j; exact ⟨x, ⟨hx j, hxb⟩, rfl⟩⟩
      · obtain ⟨x, ⟨hx, _⟩, hxy⟩ := h j
        rwa [show s⁻¹ • y = x by rw [← hxy, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]]
      · obtain ⟨x, ⟨_, hxb⟩, hxy⟩ := h ⟨0, by omega⟩
        rwa [show s⁻¹ • y = x by rw [← hxy, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]]
    rw [hinter_eq, Measure.addHaar_smul_of_nonneg volume hs_pos.le, finrank_euclideanSpace_fin,
      hs_pow]
    have hRf_le : Rf f ≤ R := Finset.le_sup (Finset.mem_univ f)
    have hvol_ge : ENNReal.ofReal θ ≤ volume ((⋂ j, F (f j)) ∩ closedBall 0 (R + 1 : ℝ)) :=
      (hRf f).trans (measure_mono (inter_subset_inter_right _
        (closedBall_subset_closedBall (by gcongr))))
    calc (1 : ℝ≥0∞) = ENNReal.ofReal θ⁻¹ * ENNReal.ofReal θ := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 hθ_pos.le), inv_mul_cancel₀ hθ_pos.ne',
            ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal θ⁻¹ * volume ((⋂ j, F (f j)) ∩ closedBall 0 (R + 1 : ℝ)) := by gcongr
  have hK_sub : ∀ f : Fin (2 * d) → ι, 1 ≤ volume (⋂ j, K (f j)) := fun f ↦
    (hK₀_sub f).trans (measure_mono (iInter_mono fun j ↦ subset_closure))
  have hK_nonempty_inter : (⋂ i, K i).Nonempty := by
    simpa using Convex.helly_theorem' (𝕜 := ℝ) (s := Finset.univ)
      (F := K) (fun i _ ↦ hK_conv i) fun J _ hJcard ↦ by
        rw [finrank_euclideanSpace_fin] at hJcard
        rcases J.eq_empty_or_nonempty with rfl | hJne
        · simp
        · let eJ := J.equivFin
          let g : Fin (2 * d) → ι :=
            fun j ↦ if h : j.val < J.card then (eJ.symm ⟨j.val, h⟩).val else hJne.choose
          refine (nonempty_of_measure_ne_zero (lt_of_lt_of_le zero_lt_one (hK_sub g)).ne').mono
            fun x hx ↦ mem_iInter₂.2 fun i hi ↦ ?_
          have hgj : g ⟨(eJ ⟨i, hi⟩).val, lt_of_lt_of_le (eJ ⟨i, hi⟩).isLt
              (hJcard.trans (by omega))⟩ = i := by simp [g, (eJ ⟨i, hi⟩).isLt]
          exact hgj ▸ mem_iInter.1 hx ⟨(eJ ⟨i, hi⟩).val,
            lt_of_lt_of_le (eJ ⟨i, hi⟩).isLt (hJcard.trans (by omega))⟩
  obtain ⟨x₀, hx₀⟩ := hK_nonempty_inter
  set K_eps : ℕ → ι → Set (EuclideanSpace ℝ (Fin d)) :=
    fun k i ↦ K i + closedBall (0 : EuclideanSpace ℝ (Fin d)) ((k + 1 : ℝ)⁻¹)
  have hKeps_vol : ∀ k : ℕ,
      ENNReal.ofReal ((d : ℝ) ^ (-(4 : ℝ) * d)) ≤ volume (⋂ i, K_eps k i) := fun k ↦ by
    have hε_pos : (0 : ℝ) < (k + 1 : ℝ)⁻¹ := inv_pos.2 (by positivity)
    refine quantitative_helly_volume_compact_interior hd
      (fun i ↦ (hK_conv i).add (convex_closedBall 0 _))
      (fun i ↦ (hK_comp i).add (isCompact_closedBall 0 _)) ?_ fun f ↦
      (hK_sub f).trans (measure_mono (iInter_mono fun j x hx ↦
        ⟨x, hx, 0, mem_closedBall_self hε_pos.le, add_zero x⟩))
    exact ⟨x₀, mem_interior.2 ⟨ball x₀ ((k + 1 : ℝ)⁻¹), fun y hy ↦ mem_iInter.2 fun i ↦
      ⟨x₀, mem_iInter.1 hx₀ i, y - x₀,
        by rw [mem_closedBall_zero_iff, ← dist_eq_norm]; exact (mem_ball.1 hy).le,
        add_sub_cancel x₀ y⟩,
      isOpen_ball, mem_ball_self hε_pos⟩⟩
  have hiInter_eq : (⋂ k : ℕ, ⋂ i, K_eps k i) = ⋂ i, K i := by
    refine subset_antisymm ?_ (subset_iInter fun k ↦ iInter_mono fun i x hx ↦
      ⟨x, hx, 0, mem_closedBall_self (inv_nonneg.2 (by positivity)), add_zero x⟩)
    intro y hy; refine mem_iInter.2 fun i ↦ ?_
    have hyi : ∀ k : ℕ, ∃ z ∈ K i, dist y z ≤ (k + 1 : ℝ)⁻¹ := fun k ↦ by
      obtain ⟨z, hz, w, hw, hzw⟩ := mem_iInter.1 (mem_iInter.1 hy k) i
      exact ⟨z, hz, by
        rw [← hzw, dist_eq_norm, add_sub_cancel_left]; exact mem_closedBall_zero_iff.1 hw⟩
    choose z hz hdist using hyi
    have htend : Tendsto z atTop (𝓝 y) := Metric.tendsto_atTop.2 fun δ hδ ↦ by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      refine ⟨N, fun k hk ↦ ?_⟩; rw [dist_comm]
      calc dist y (z k) ≤ (k + 1 : ℝ)⁻¹ := hdist k
        _ ≤ (N + 1 : ℝ)⁻¹ := inv_anti₀ (by positivity) (by gcongr)
        _ < δ := by simpa [one_div] using hN
    exact (hK_comp i).isClosed.mem_of_tendsto htend (Eventually.of_forall hz)
  have hvol_K : ENNReal.ofReal ((d : ℝ) ^ (-(4 : ℝ) * d)) ≤ volume (⋂ i, K i) := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hfin0 : volume (⋂ i, K_eps 0 i) ≠ ⊤ := (((hK_comp i₀).add
      (isCompact_closedBall 0 _)).measure_lt_top.trans_le' (measure_mono (iInter_subset _ i₀))).ne
    have htend_K : Tendsto (fun k : ℕ ↦ volume (⋂ i, K_eps k i)) atTop (𝓝 (volume (⋂ i, K i))) := by
      rw [← hiInter_eq]
      exact tendsto_measure_iInter_atTop
        (fun k ↦ (isClosed_iInter fun i ↦
          ((hK_comp i).add (isCompact_closedBall 0 _)).isClosed).measurableSet.nullMeasurableSet)
        (fun a b hab ↦ iInter_mono fun i ↦ add_subset_add Subset.rfl
          (closedBall_subset_closedBall (inv_anti₀ (by positivity) (by gcongr)))) ⟨0, hfin0⟩
    exact ge_of_tendsto htend_K (Eventually.of_forall hKeps_vol)
  have hint_sub : interior (⋂ i, K i) ⊆ ⋂ i, K₀ i := by
    rw [interior_iInter_of_finite]; intro x hx; refine mem_iInter.2 fun i ↦ ?_
    have hxi : x ∈ interior (closure (K₀ i)) := mem_iInter.1 hx i
    have hne_i : (interior (K₀ i)).Nonempty :=
      ((hK₀_conv i).addHaar_pos_iff_interior_nonempty (μ := volume)).1 <|
        lt_of_lt_of_le zero_lt_one
          ((hK₀_sub (fun _ ↦ i)).trans (measure_mono (iInter_subset (fun _ ↦ K₀ i) ⟨0, by omega⟩)))
    rw [(hK₀_conv i).interior_closure_eq_interior_of_nonempty_interior hne_i] at hxi
    exact interior_subset hxi
  have hK₀_sub_F : (⋂ i, K₀ i) ⊆ s • (⋂ i, F i) := by
    intro y hy
    refine ⟨s⁻¹ • y, mem_iInter.2 fun i ↦ ?_,
      by dsimp only; rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]⟩
    obtain ⟨x, ⟨hx, _⟩, hxy⟩ := mem_iInter.1 hy i
    rwa [show s⁻¹ • y = x by rw [← hxy, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]]
  have hle_scaled : ENNReal.ofReal ((d : ℝ) ^ (-(4 : ℝ) * d)) ≤
      ENNReal.ofReal θ⁻¹ * volume (⋂ i, F i) := by
    calc ENNReal.ofReal ((d : ℝ) ^ (-(4 : ℝ) * d)) ≤ volume (⋂ i, K i) := hvol_K
      _ = volume (interior (⋂ i, K i)) :=
          (measure_interior_of_null_frontier ((convex_iInter hK_conv).addHaar_frontier volume)).symm
      _ ≤ volume (s • (⋂ i, F i)) := measure_mono (hint_sub.trans hK₀_sub_F)
      _ = ENNReal.ofReal θ⁻¹ * volume (⋂ i, F i) := by
          rw [Measure.addHaar_smul_of_nonneg volume hs_pos.le, finrank_euclideanSpace_fin, hs_pow]
  calc ENNReal.ofReal (θ * (d : ℝ) ^ (-(4 : ℝ) * d))
      = ENNReal.ofReal θ * ENNReal.ofReal ((d : ℝ) ^ (-(4 : ℝ) * d)) := ENNReal.ofReal_mul hθ_pos.le
    _ ≤ ENNReal.ofReal θ * (ENNReal.ofReal θ⁻¹ * volume (⋂ i, F i)) := by gcongr
    _ = volume (⋂ i, F i) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hθ_pos.le, mul_inv_cancel₀ hθ_pos.ne',
          ENNReal.ofReal_one, one_mul]

/-- **Quantitative Helly theorem for volume (`Finset` form).** Let `1 ≤ d` and let `ℱ` be a
nonempty finite set of convex subsets of `EuclideanSpace ℝ (Fin d)`. If every `2 * d`-tuple of
sets in `ℱ` has intersection volume at least `1`, then `⋂₀ (ℱ : Set _)` has volume at least
`d ^ (-4 * d)`. -/
theorem quantitative_helly_volume_finset {d : ℕ} (hd : 1 ≤ d)
    {ℱ : Finset (Set (EuclideanSpace ℝ (Fin d)))} (hne : ℱ.Nonempty)
    (hconv : ∀ K ∈ ℱ, Convex ℝ K)
    (hsub : ∀ f : Fin (2 * d) → ℱ, 1 ≤ volume (⋂ j, (f j : Set (EuclideanSpace ℝ (Fin d))))) :
    ENNReal.ofReal ((d : ℝ) ^ (-(4 : ℝ) * d)) ≤
      volume (⋂₀ (ℱ : Set (Set (EuclideanSpace ℝ (Fin d))))) := by
  have : Nonempty ℱ := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  have h := quantitative_helly_volume hd (F := fun K : ℱ ↦ (K : Set (EuclideanSpace ℝ (Fin d))))
    (fun K ↦ hconv K.val K.property) hsub
  rwa [show (⋂ K : ℱ, (K : Set (EuclideanSpace ℝ (Fin d)))) = ⋂₀ (ℱ : Set _) by ext x; simp] at h
end QuantitativeHellyVolume
/-! ### Classical fractional Helly theorem (Katchalski–Liu) -/
section FractionalHelly
private def toLexEuclid {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Lex (Fin d → ℝ) :=
  toLex (fun i : Fin d ↦ x i)

private lemma toLexEuclid_lt_iff {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} :
    toLexEuclid x < toLexEuclid y ↔ ∃ i : Fin d, (∀ j < i, x j = y j) ∧ x i < y i := Iff.rfl

private lemma toLexEuclid_injective {d : ℕ} : Function.Injective (@toLexEuclid d) := by
  intro x y h; ext i; exact congrFun (toLex.injective h) i

private lemma exists_lex_min_of_isCompact {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hne : S.Nonempty) (hcomp : IsCompact S) :
    ∃ x ∈ S, ∀ y ∈ S, toLexEuclid x ≤ toLexEuclid y := by
  suffices h : ∀ (k : ℕ) (hk : k ≤ d),
      ∃ c : Fin k → ℝ,
        ({x ∈ S | ∀ i : Fin k, x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ = c i}).Nonempty ∧
        ∀ y ∈ S,
          (∃ i : Fin k, (∀ j : Fin k, j < i → c j = y ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) ∧
            c i < y ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) ∨
          (∀ i : Fin k, c i = y ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) by
    obtain ⟨c, ⟨x, hxS, hxc⟩, hmin⟩ := h d le_rfl
    refine ⟨x, hxS, fun y hy ↦ ?_⟩
    rcases hmin y hy with ⟨i, hprev, hlt⟩ | heq
    · exact le_of_lt (toLexEuclid_lt_iff.2 ⟨i, fun j hj ↦ by rw [hxc j]; exact hprev j hj,
        by rwa [hxc i]⟩)
    · rw [show x = y by ext i; rw [hxc i, heq i]]
  intro k hk; induction k with
  | zero =>
    obtain ⟨x, hx⟩ := hne
    exact ⟨Fin.elim0, ⟨x, hx, fun i ↦ i.elim0⟩, fun _ _ ↦ Or.inr fun i ↦ i.elim0⟩
  | succ k ih =>
    obtain ⟨c, hTne, hTmin⟩ := ih (Nat.le_of_succ_le hk)
    set T : Set (EuclideanSpace ℝ (Fin d)) :=
      {x ∈ S | ∀ i : Fin k, x ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩ = c i}
    have hTcomp : IsCompact T := hcomp.inter_right <| by
      have hclosed : IsClosed (⋂ i : Fin k, {x : EuclideanSpace ℝ (Fin d) |
          x ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩ = c i}) :=
        isClosed_iInter fun i ↦ isClosed_eq (EuclideanSpace.proj _).continuous continuous_const
      simpa [Set.iInter_ofPred] using hclosed
    let kFin : Fin d := ⟨k, hk⟩
    obtain ⟨x₀, hx₀T, hx₀_min⟩ :=
      hTcomp.exists_isMinOn hTne (EuclideanSpace.proj kFin).continuous.continuousOn
    set c' : Fin (k + 1) → ℝ := Fin.snoc c (x₀ kFin)
    refine ⟨c', ⟨x₀, hx₀T.1, fun i ↦ ?_⟩, fun y hy ↦ ?_⟩
    · refine Fin.lastCases (by simp [c', kFin]) (fun j ↦ ?_) i
      simp only [c', Fin.snoc_castSucc, Fin.val_castSucc]; exact hx₀T.2 j
    · rcases hTmin y hy with ⟨i, hprev, hlt⟩ | heq
      · refine Or.inl ⟨i.castSucc, fun j hj ↦ ?_, ?_⟩
        · have hj_lt : j.val < k := lt_trans (Fin.lt_def.1 hj) i.isLt
          rw [show j = (⟨j.val, hj_lt⟩ : Fin k).castSucc from Fin.ext rfl]
          simp only [c', Fin.snoc_castSucc, Fin.val_castSucc]
          exact hprev ⟨j.val, hj_lt⟩ (Fin.lt_def.2 (Fin.lt_def.1 hj))
        · simp only [c', Fin.snoc_castSucc, Fin.val_castSucc]; exact hlt
      · rcases (hx₀_min ⟨hy, fun i ↦ (heq i).symm⟩).eq_or_lt with hEq | hLt
        · refine Or.inr fun i ↦ Fin.lastCases (by simpa [c', kFin] using hEq) (fun j ↦ ?_) i
          simp only [c', Fin.snoc_castSucc, Fin.val_castSucc]; exact heq j
        · refine Or.inl ⟨Fin.last k, fun j hj ↦ ?_, by simpa [c', kFin] using hLt⟩
          have hj_lt : j.val < k := Fin.lt_def.1 hj
          rw [show j = (⟨j.val, hj_lt⟩ : Fin k).castSucc from Fin.ext rfl]
          simp only [c', Fin.snoc_castSucc, Fin.val_castSucc]; exact heq ⟨j.val, hj_lt⟩

private lemma convex_lex_lt {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ {y : EuclideanSpace ℝ (Fin d) | toLexEuclid y < toLexEuclid x} := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [show b = 1 by linarith]; simpa using hy₂
  rcases hb.eq_or_lt with rfl | hb_pos
  · rw [show a = 1 by linarith]; simpa using hy₁
  obtain ⟨i₁, hprev₁, hlt₁⟩ := toLexEuclid_lt_iff.1 hy₁
  obtain ⟨i₂, hprev₂, hlt₂⟩ := toLexEuclid_lt_iff.1 hy₂
  set i₀ : Fin d := min i₁ i₂
  refine toLexEuclid_lt_iff.2 ⟨i₀, fun j hj ↦ ?_, ?_⟩
  · change a * y₁ j + b * y₂ j = x j
    rw [hprev₁ j (lt_of_lt_of_le hj (min_le_left i₁ i₂)),
      hprev₂ j (lt_of_lt_of_le hj (min_le_right i₁ i₂)), ← add_mul, hab, one_mul]
  · change a * y₁ i₀ + b * y₂ i₀ < x i₀
    have hlt_comb : ∀ {u v : ℝ}, u ≤ x i₀ → v ≤ x i₀ → (u < x i₀ ∨ v < x i₀) →
        a * u + b * v < x i₀ := fun {u v} hu hv huv ↦ by
      rcases huv with hu' | hv'
      · calc a * u + b * v < a * x i₀ + b * x i₀ :=
              add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu' ha_pos)
                (mul_le_mul_of_nonneg_left hv hb)
          _ = x i₀ := by rw [← add_mul, hab, one_mul]
      · calc a * u + b * v < a * x i₀ + b * x i₀ :=
              add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hu ha)
                (mul_lt_mul_of_pos_left hv' hb_pos)
          _ = x i₀ := by rw [← add_mul, hab, one_mul]
    rcases lt_trichotomy i₁ i₂ with h12 | rfl | h21
    · have hi₀ : i₀ = i₁ := min_eq_left h12.le
      exact hlt_comb (by rw [hi₀]; exact hlt₁.le) (by rw [hi₀, hprev₂ i₁ h12])
        (Or.inl (by rw [hi₀]; exact hlt₁))
    · exact hlt_comb (by simpa [i₀] using hlt₁.le) (by simpa [i₀] using hlt₂.le)
        (Or.inl (by simpa [i₀] using hlt₁))
    · have hi₀ : i₀ = i₂ := min_eq_right h21.le
      exact hlt_comb (by rw [hi₀, hprev₁ i₂ h21]) (by rw [hi₀]; exact hlt₂.le)
        (Or.inr (by rw [hi₀]; exact hlt₂))

/-- **Katchalski–Liu fractional Helly theorem.** Given `n ≥ d + 1`, `α > 0`, and `n` convex sets
`F : Fin n → Set (EuclideanSpace ℝ (Fin d))` such that at least `α * (n.choose (d + 1))` subsets
`I` of size `d + 1` have nonempty intersection, there exists `S : Finset (Fin n)` with
`(α / (d + 1 : ℝ)) * (n - d : ℝ) ≤ S.card` and `(⋂ i ∈ S, F i).Nonempty`. -/
theorem fractional_helly {d n : ℕ} (hn : d + 1 ≤ n) {α : ℝ} (hα : 0 < α)
    {F : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hconv : ∀ i, Convex ℝ (F i))
    (hgood : α * (n.choose (d + 1) : ℝ) ≤
      (Set.ncard {I : Finset (Fin n) | I.card = d + 1 ∧ (⋂ i ∈ I, F i).Nonempty} : ℝ)) :
    ∃ S : Finset (Fin n),
      (α / (d + 1 : ℝ)) * (n - d : ℝ) ≤ (S.card : ℝ) ∧ (⋂ i ∈ S, F i).Nonempty := by
  classical
  set 𝒢 : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard (d + 1)).filter
      (fun I ↦ (⋂ i ∈ I, F i).Nonempty)
  have h𝒢_card : (𝒢.card : ℝ) =
      (Set.ncard {I : Finset (Fin n) | I.card = d + 1 ∧ (⋂ i ∈ I, F i).Nonempty} : ℝ) := by
    have hset : (𝒢 : Set (Finset (Fin n))) =
        {I : Finset (Fin n) | I.card = d + 1 ∧ (⋂ i ∈ I, F i).Nonempty} := by
      ext I; simp [𝒢, Finset.mem_powersetCard]
    rw [← hset, Set.ncard_coe_finset]
  rw [← h𝒢_card] at hgood
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · set S : Finset (Fin n) := Finset.univ.filter (fun i ↦ (0 : EuclideanSpace ℝ (Fin 0)) ∈ F i)
    refine ⟨S, ?_, ⟨0, mem_iInter₂.2 fun i hi ↦ (Finset.mem_filter.1 hi).2⟩⟩
    have hle := Finset.card_le_card (s := 𝒢) (t := S.powersetCard 1) fun I hI ↦ by
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hI; rw [Finset.mem_powersetCard]
      refine ⟨fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ i, ?_⟩, hI.1.2⟩
      obtain ⟨x, hx⟩ := hI.2; exact (Subsingleton.elim x 0) ▸ mem_iInter₂.1 hx i hi
    rw [Finset.card_powersetCard, Nat.choose_one_right] at hle
    have hchoose : (n.choose 1 : ℝ) = n := by simp
    rw [hchoose] at hgood; simpa using hgood.trans (by exact_mod_cast hle : (𝒢.card : ℝ) ≤ S.card)
  choose pt hpt using fun I : 𝒢 ↦ (Finset.mem_filter.1 I.property).2
  let P : Fin n → Set (EuclideanSpace ℝ (Fin d)) :=
    fun i ↦ convexHull ℝ (pt '' {I : 𝒢 | i ∈ I.val})
  have hP_sub : ∀ i, P i ⊆ F i := fun i ↦
    convexHull_min (by rintro _ ⟨I, hI, rfl⟩; exact mem_iInter₂.1 (hpt I) i hI) (hconv i)
  have hP_comp : ∀ i, IsCompact (P i) := fun i ↦ ((Set.toFinite _).image pt).isCompact_convexHull ℝ
  have hinter_comp : ∀ {J : Finset (Fin n)}, J.Nonempty → IsCompact (⋂ i ∈ J, P i) := by
    intro J ⟨i₀, hi₀⟩
    rw [show (⋂ i ∈ J, P i) = P i₀ ∩ (⋂ i ∈ J, P i) from
      (inter_eq_right.2 (biInter_subset_of_mem hi₀)).symm]
    exact (hP_comp i₀).inter_right (isClosed_biInter fun i _ ↦ (hP_comp i).isClosed)
  have hex_J : ∀ I : 𝒢, ∃ J ∈ ((Finset.univ : Finset (Fin n)).powersetCard d),
      J ⊆ I.val ∧ ∃ x ∈ ⋂ i ∈ I.val, P i, ∀ y ∈ ⋂ i ∈ J, P i, toLexEuclid x ≤ toLexEuclid y := by
    intro I
    have hI_card : I.val.card = d + 1 :=
        (Finset.mem_powersetCard.1 (Finset.mem_filter.1 I.property).1).2
    have hPI_ne : (⋂ i ∈ I.val, P i).Nonempty :=
      ⟨pt I, mem_iInter₂.2 fun i hi ↦ subset_convexHull ℝ _ ⟨I, hi, rfl⟩⟩
    obtain ⟨x, hxI, hx_min⟩ :=
      exists_lex_min_of_isCompact hPI_ne (hinter_comp (Finset.card_pos.1 (by omega)))
    by_contra hno; push Not at hno
    let G : Option I.val → Set (EuclideanSpace ℝ (Fin d)) := fun o ↦ match o with
      | none => {y : EuclideanSpace ℝ (Fin d) | toLexEuclid y < toLexEuclid x} | some i => P i.val
    have hG_conv : ∀ o ∈ (Finset.univ : Finset (Option I.val)), Convex ℝ (G o) := by
      rintro (_ | i) _; exacts [convex_lex_lt x, convex_convexHull ℝ _]
    have hG_card : finrank ℝ (EuclideanSpace ℝ (Fin d)) + 1 ≤
        (Finset.univ : Finset (Option I.val)).card := by simp [hI_card]
    have hG_inter : ∀ K ⊆ (Finset.univ : Finset (Option I.val)),
        K.card = finrank ℝ (EuclideanSpace ℝ (Fin d)) + 1 → (⋂ o ∈ K, G o).Nonempty := by
      intro K _ hKcard; rw [finrank_euclideanSpace_fin] at hKcard
      obtain ⟨o₀, -, ho₀⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show K.card < (Finset.univ : Finset (Option I.val)).card by simp [hKcard, hI_card])
      have hKsub : K ⊆ Finset.univ.erase o₀ :=
        fun o ho ↦ Finset.mem_erase.2 ⟨fun h ↦ ho₀ (h ▸ ho), Finset.mem_univ o⟩
      refine Set.Nonempty.mono (biInter_mono hKsub fun _ _ ↦ Subset.rfl) ?_
      cases o₀ with
      | none =>
        refine ⟨x, mem_iInter₂.2 ?_⟩
        rintro (_ | i) ho
        · exact absurd rfl (Finset.mem_erase.1 ho).1
        · exact mem_iInter₂.1 hxI i.val i.property
      | some i₀ =>
        set J : Finset (Fin n) := I.val.erase i₀.val
        have hJ_card : J.card = d := by rw [Finset.card_erase_of_mem i₀.property, hI_card]; omega
        obtain ⟨y, hyJ, hy_lt⟩ := hno J (Finset.mem_powersetCard.2 ⟨Finset.subset_univ J, hJ_card⟩)
          (Finset.erase_subset i₀.val I.val) x hxI
        refine ⟨y, mem_iInter₂.2 ?_⟩
        rintro (_ | i) ho
        · exact hy_lt
        · have hi_ne : i.val ≠ i₀.val := fun h ↦
            (Finset.mem_erase.1 ho).1 (congrArg some (Subtype.ext h))
          exact mem_iInter₂.1 hyJ i.val (Finset.mem_erase.2 ⟨hi_ne, i.property⟩)
    obtain ⟨z, hz⟩ := Convex.helly_theorem hG_card hG_conv hG_inter
    exact not_lt_of_ge (hx_min z (mem_iInter₂.2 fun i hi ↦
      mem_iInter₂.1 hz (some ⟨i, hi⟩) (Finset.mem_univ _)))
      (mem_iInter₂.1 hz none (Finset.mem_univ none))
  choose ψ hψ_mem hψ_sub hψ_min using hex_J
  set 𝒟 : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard d
  have h𝒟_card : 𝒟.card = n.choose d := by simp [𝒟]
  have hsum_fibers : ∑ J ∈ 𝒟, (𝒢.attach.filter (fun I ↦ ψ I = J)).card = 𝒢.card := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := 𝒢.attach) (t := 𝒟) (g := ψ)
      (fun I _ ↦ hψ_mem I) (fun _ ↦ (1 : ℕ))
    simpa [Finset.sum_const, smul_eq_mul] using h1
  obtain ⟨J₀, hJ₀_mem, hJ₀_max⟩ := 𝒟.exists_max_image
    (fun J ↦ (𝒢.attach.filter (fun I ↦ ψ I = J)).card)
    (Finset.card_pos.1 (by rw [h𝒟_card]; exact Nat.choose_pos (by omega)))
  set fib : Finset 𝒢 := 𝒢.attach.filter (fun I ↦ ψ I = J₀)
  have hcard_mul : 𝒢.card ≤ 𝒟.card * fib.card := by
    calc 𝒢.card = ∑ J ∈ 𝒟, (𝒢.attach.filter (fun I ↦ ψ I = J)).card := hsum_fibers.symm
      _ ≤ ∑ _J ∈ 𝒟, fib.card := Finset.sum_le_sum fun J hJ ↦ hJ₀_max J hJ
      _ = 𝒟.card * fib.card := by rw [Finset.sum_const, smul_eq_mul]
  have hfib_lb : (α / (d + 1 : ℝ)) * (n - d : ℝ) ≤ (fib.card : ℝ) := by
    have hchoose_eq : (n.choose (d + 1) : ℝ) * (d + 1 : ℝ) = (n.choose d : ℝ) * (n - d : ℝ) := by
      have hcast : ((n.choose (d + 1) * (d + 1) : ℕ) : ℝ) = ((n.choose d * (n - d) : ℕ) : ℝ) :=
        congrArg Nat.cast (Nat.choose_succ_right_eq n d)
      push_cast [Nat.cast_sub (by omega : d ≤ n)] at hcast; exact hcast
    have hnd_pos : (0 : ℝ) < n.choose d := Nat.cast_pos.2 (Nat.choose_pos (by omega))
    have hd1_pos : (0 : ℝ) < d + 1 := by positivity
    have h1 : α * (n.choose (d + 1) : ℝ) ≤ (n.choose d : ℝ) * (fib.card : ℝ) :=
      hgood.trans <| (by exact_mod_cast hcard_mul : (𝒢.card : ℝ) ≤ (𝒟.card * fib.card : ℕ)).trans_eq
        (by rw [Nat.cast_mul, h𝒟_card])
    have h2 : (n.choose d : ℝ) * ((α / (d + 1 : ℝ)) * (n - d : ℝ)) ≤
        (n.choose d : ℝ) * (fib.card : ℝ) := by
      calc (n.choose d : ℝ) * ((α / (d + 1 : ℝ)) * (n - d : ℝ))
          = α / (d + 1 : ℝ) * ((n.choose d : ℝ) * (n - d : ℝ)) := by ring
        _ = α / (d + 1 : ℝ) * ((n.choose (d + 1) : ℝ) * (d + 1 : ℝ)) := by rw [hchoose_eq]
        _ = α * (n.choose (d + 1) : ℝ) := by field_simp [hd1_pos.ne']
        _ ≤ (n.choose d : ℝ) * (fib.card : ℝ) := h1
    exact le_of_mul_le_mul_left h2 hnd_pos
  have hfib_ne : fib.Nonempty := by
    have : (d : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : d < n)
    have hnd : (0 : ℝ) < (n : ℝ) - (d : ℝ) := by linarith
    exact Finset.card_pos.1 (Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) hfib_lb))
  obtain ⟨I₀, hI₀_fib⟩ := hfib_ne
  obtain ⟨m₀, hm₀_I₀, hm₀_min⟩ := hψ_min I₀
  have hψ_I₀ : ψ I₀ = J₀ := (Finset.mem_filter.1 hI₀_fib).2
  rw [hψ_I₀] at hm₀_min
  have hm₀_J₀ : m₀ ∈ ⋂ i ∈ J₀, P i :=
    biInter_mono (hψ_I₀ ▸ hψ_sub I₀) (fun _ _ ↦ Subset.rfl) hm₀_I₀
  have hm₀_all_fib : ∀ I ∈ fib, m₀ ∈ ⋂ i ∈ I.val, P i := fun I hI ↦ by
    have hψ_I : ψ I = J₀ := (Finset.mem_filter.1 hI).2
    obtain ⟨x, hxI, hx_min⟩ := hψ_min I
    rw [hψ_I] at hx_min
    have hxeq : x = m₀ := toLexEuclid_injective (le_antisymm (hx_min m₀ hm₀_J₀)
      (hm₀_min x (biInter_mono (hψ_I ▸ hψ_sub I) (fun _ _ ↦ Subset.rfl) hxI)))
    exact hxeq ▸ hxI
  set S : Finset (Fin n) := fib.biUnion (fun I ↦ I.val)
  have hcard_fib_le_S : fib.card ≤ S.card := by
    have hinj : ∀ I ∈ fib, ∃ k ∈ S \ J₀, I.val = insert k J₀ := fun I hI ↦ by
      have hψ_I : ψ I = J₀ := (Finset.mem_filter.1 hI).2
      have hJ₀_card : J₀.card = d := (Finset.mem_powersetCard.1 hJ₀_mem).2
      have hI_card : I.val.card = d + 1 :=
          (Finset.mem_powersetCard.1 (Finset.mem_filter.1 I.property).1).2
      obtain ⟨k, hkI, hkJ₀⟩ :=
        Finset.exists_mem_notMem_of_card_lt_card (by omega : J₀.card < I.val.card)
      refine ⟨k, Finset.mem_sdiff.2 ⟨Finset.mem_biUnion.2 ⟨I, hI, hkI⟩, hkJ₀⟩, ?_⟩
      exact (Finset.eq_of_subset_of_card_le (Finset.insert_subset hkI (hψ_I ▸ hψ_sub I))
        (by rw [Finset.card_insert_of_notMem hkJ₀, hJ₀_card, hI_card])).symm
    choose k hk_mem hk_eq using fun (I : fib) ↦ hinj I.val I.property
    have h_inj : Function.Injective (fun I : fib ↦ (⟨k I, hk_mem I⟩ : {x // x ∈ S \ J₀})) := by
      intro I₁ I₂ h; have hkeq : k I₁ = k I₂ := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext (by rw [hk_eq I₁, hk_eq I₂, hkeq]))
    have hle := Fintype.card_le_of_injective _ h_inj
    rw [Fintype.card_coe, Fintype.card_coe] at hle
    exact hle.trans (Finset.card_le_card Finset.sdiff_subset)
  refine ⟨S, hfib_lb.trans (by exact_mod_cast hcard_fib_le_S), ⟨m₀, mem_iInter₂.2 fun i hiS ↦ ?_⟩⟩
  obtain ⟨I, hI_fib, hiI⟩ := Finset.mem_biUnion.1 hiS
  exact hP_sub i (mem_iInter₂.1 (hm₀_all_fib I hI_fib) i hiI)

/-- Proportional form of the **Katchalski–Liu fractional Helly theorem**: for every `d : ℕ` and
`α > 0`, there exists `β > 0` (namely `β = α / (d + 1) ^ 2`) such that for every `n ≥ d + 1` and
every `n`-family of convex sets in `EuclideanSpace ℝ (Fin d)` with at least `α * n.choose (d + 1)`
intersecting `(d + 1)`-tuples, some subfamily `S` of size `≥ β * n` has nonempty intersection. -/
theorem fractional_helly_linear (d : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ β > 0, ∀ {n : ℕ}, d + 1 ≤ n →
      ∀ {F : Fin n → Set (EuclideanSpace ℝ (Fin d))}, (∀ i, Convex ℝ (F i)) →
      α * (n.choose (d + 1) : ℝ) ≤
        (Set.ncard {I : Finset (Fin n) | I.card = d + 1 ∧ (⋂ i ∈ I, F i).Nonempty} : ℝ) →
      ∃ S : Finset (Fin n), β * (n : ℝ) ≤ (S.card : ℝ) ∧ (⋂ i ∈ S, F i).Nonempty := by
  refine ⟨α / ((d + 1 : ℝ) ^ 2), by positivity, fun {n} hn F hconv hgood ↦ ?_⟩
  obtain ⟨S, hS_card, hS_ne⟩ := fractional_helly hn hα hconv hgood
  refine ⟨S, ?_, hS_ne⟩
  have hnd : (n : ℝ) ≤ (d + 1 : ℝ) * ((n : ℝ) - (d : ℝ)) := by
    have hn_r : (d : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hd1_pos : (0 : ℝ) < d + 1 := by positivity
  calc α / ((d + 1 : ℝ) ^ 2) * (n : ℝ)
      ≤ α / ((d + 1 : ℝ) ^ 2) * ((d + 1 : ℝ) * ((n : ℝ) - (d : ℝ))) :=
        mul_le_mul_of_nonneg_left hnd (by positivity)
    _ = (α / (d + 1 : ℝ)) * ((n : ℝ) - (d : ℝ)) := by field_simp [hd1_pos.ne']
    _ ≤ (S.card : ℝ) := hS_card
end FractionalHelly
/-! ### Soberón's quantitative fractional Helly theorem for diameter -/
section FractionalHellyDiameter
private lemma exists_coord_diff_eq_of_one_le_ediam {d : ℕ} (hd : 1 ≤ d)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : Convex ℝ S) (hdiam : 1 ≤ Metric.ediam S) :
    ∃ j : Fin d, ∃ x ∈ S, ∃ y ∈ S, y j - x j = 1 / (2 * Real.sqrt d) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hlt : ENNReal.ofReal (1 / 2 : ℝ) < Metric.ediam S := lt_of_lt_of_le
    (by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num))
    hdiam
  have hex_ab : ∃ a ∈ S, ∃ b ∈ S, (1 / 2 : ℝ) < dist a b := by
    by_contra hno; push Not at hno
    exact not_lt_of_ge (Metric.ediam_le fun a ha b hb ↦ by
      rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hno a ha b hb)) hlt
  obtain ⟨a, ha, b, hb, hab⟩ := hex_ab
  have hex_j : ∃ j : Fin d, 1 / (2 * Real.sqrt d) < |b j - a j| := by
    by_contra hno; push Not at hno
    have hsq : dist a b ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [dist_comm, dist_eq_norm, EuclideanSpace.norm_sq_eq]
      calc ∑ j : Fin d, ‖(b - a) j‖ ^ 2
          ≤ ∑ _j : Fin d, (1 / (2 * Real.sqrt d)) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
              rw [Real.norm_eq_abs, PiLp.sub_apply]; exact pow_le_pow_left₀ (abs_nonneg _) (hno j) 2
        _ = (d : ℝ) * (1 / (2 * Real.sqrt d)) ^ 2 := by simp
        _ = (1 / 2 : ℝ) ^ 2 := by
            rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hd_pos.le]; field_simp [hd_pos.ne']
    nlinarith [dist_nonneg (x := a) (y := b)]
  obtain ⟨j, hj⟩ := hex_j
  set δ : ℝ := 1 / (2 * Real.sqrt d)
  have hδ_pos : 0 < δ := by positivity
  suffices hpos_case : ∀ u ∈ S, ∀ v ∈ S, δ < v j - u j →
      ∃ x ∈ S, ∃ y ∈ S, y j - x j = δ by
    rcases le_or_gt 0 (b j - a j) with hnn | hneg
    · rw [abs_of_nonneg hnn] at hj; exact ⟨j, hpos_case a ha b hb hj⟩
    · rw [abs_of_neg hneg] at hj; exact ⟨j, hpos_case b hb a ha (by linarith)⟩
  intro u hu v hv huv
  set t : ℝ := δ / (v j - u j)
  have ht_pos : 0 < t := div_pos hδ_pos (lt_trans hδ_pos huv)
  have ht_lt : t < 1 := (div_lt_one (lt_trans hδ_pos huv)).2 huv
  refine ⟨u, hu, (1 - t) • u + t • v, hS hu hv (by linarith) ht_pos.le (by ring), ?_⟩
  change ((1 - t) * u j + t * v j) - u j = δ
  rw [show ((1 - t) * u j + t * v j) - u j = t * (v j - u j) by ring]
  exact div_mul_cancel₀ δ (lt_trans hδ_pos huv).ne'

/-- **Soberón's quantitative fractional Helly theorem for diameter (`2 * d`-tuples).**
For every `d ≥ 1` and `α > 0`, there exists `β > 0` such that for every `n ≥ 2 * d` and every
`n`-family `F` of convex sets in `EuclideanSpace ℝ (Fin d)` where at least `α * n.choose (2 * d)`
subfamilies of size `2 * d` have intersection extended diameter at least `1`, there exists
`S : Finset (Fin n)` with `β * n ≤ S.card` and
`ENNReal.ofReal (1 / (2 * Real.sqrt d)) ≤ Metric.ediam (⋂ i ∈ S, F i)`. -/
theorem fractional_helly_diameter_two_mul {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) :
    ∃ β > 0, ∀ {n : ℕ}, 2 * d ≤ n →
      ∀ {F : Fin n → Set (EuclideanSpace ℝ (Fin d))}, (∀ i, Convex ℝ (F i)) →
      α * (n.choose (2 * d) : ℝ) ≤
        (Set.ncard {I : Finset (Fin n) |
          I.card = 2 * d ∧ 1 ≤ Metric.ediam (⋂ i ∈ I, F i)} : ℝ) →
      ∃ S : Finset (Fin n), β * (n : ℝ) ≤ (S.card : ℝ) ∧
        ENNReal.ofReal (1 / (2 * Real.sqrt d)) ≤ Metric.ediam (⋂ i ∈ S, F i) := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  set δ : ℝ := 1 / (2 * Real.sqrt d)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨β, hβ_pos, hFH⟩ := fractional_helly_linear (2 * d - 1) (div_pos hα hd_pos)
  refine ⟨β, hβ_pos, fun {n} hn F hconv hgood ↦ ?_⟩
  set 𝒢 : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard (2 * d)).filter
      (fun I ↦ 1 ≤ Metric.ediam (⋂ i ∈ I, F i))
  have h𝒢_card : (𝒢.card : ℝ) =
      (Set.ncard {I : Finset (Fin n) | I.card = 2 * d ∧ 1 ≤ Metric.ediam (⋂ i ∈ I, F i)} : ℝ) := by
    have hset : (𝒢 : Set (Finset (Fin n))) =
        {I : Finset (Fin n) | I.card = 2 * d ∧ 1 ≤ Metric.ediam (⋂ i ∈ I, F i)} := by
      ext I; simp [𝒢, Finset.mem_powersetCard]
    rw [← hset, Set.ncard_coe_finset]
  rw [← h𝒢_card] at hgood
  set 𝒢j : Fin d → Finset (Finset (Fin n)) := fun j ↦
    𝒢.filter (fun I ↦ ∃ x ∈ ⋂ i ∈ I, F i, ∃ y ∈ ⋂ i ∈ I, F i, y j - x j = δ)
  have hcover : 𝒢 ⊆ Finset.univ.biUnion 𝒢j := fun I hI ↦ by
    obtain ⟨j, x, hx, y, hy, hdiff⟩ := exists_coord_diff_eq_of_one_le_ediam hd
      (convex_iInter₂ fun i _ ↦ hconv i) (Finset.mem_filter.1 hI).2
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_filter.2 ⟨hI, x, hx, y, hy, hdiff⟩⟩
  have hsum_ge : (𝒢.card : ℝ) ≤ ∑ j : Fin d, ((𝒢j j).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  obtain ⟨j₀, -, hj₀_max⟩ := (Finset.univ : Finset (Fin d)).exists_max_image
    (fun j ↦ ((𝒢j j).card : ℝ)) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hj₀_card : (α / d) * (n.choose (2 * d) : ℝ) ≤ ((𝒢j j₀).card : ℝ) := by
    have h1 : (𝒢.card : ℝ) ≤ (d : ℝ) * ((𝒢j j₀).card : ℝ) :=
      hsum_ge.trans ((Finset.sum_le_sum fun j _ ↦ hj₀_max j (Finset.mem_univ j)).trans_eq (by simp))
    rw [div_mul_eq_mul_div, div_le_iff₀' hd_pos]; exact hgood.trans h1
  obtain ⟨d', hd'⟩ : ∃ d' : ℕ, d = d' + 1 := ⟨d - 1, (Nat.sub_add_cancel hd).symm⟩
  let eIdx : Fin (2 * d - 1) ≃ Fin d ⊕ Fin d' :=
    (finCongr (by omega : 2 * d - 1 = d + d')).trans finSumFinEquiv.symm
  let eRest : {k : Fin d // k ≠ j₀} ≃ Fin d' := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_fin,
      show Fintype.card {x : Fin d // x = j₀} = 1 from Fintype.card_unique]; omega)
  let xMap : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun z ↦ WithLp.toLp 2 (fun k : Fin d ↦ z (eIdx.symm (Sum.inl k)))
      map_add' := fun _ _ ↦ by ext k; rfl
      map_smul' := fun _ _ ↦ by ext k; rfl }
  let yLin : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun z ↦ WithLp.toLp 2 (fun k : Fin d ↦
        if h : k = j₀ then z (eIdx.symm (Sum.inl j₀))
        else z (eIdx.symm (Sum.inr (eRest ⟨k, h⟩))))
      map_add' := fun _ _ ↦ by ext k; dsimp only [PiLp.add_apply]; split_ifs <;> rfl
      map_smul' := fun _ _ ↦ by
        ext k; dsimp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> rfl }
  let δVec : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun k : Fin d ↦ if k = j₀ then δ else 0)
  let yAff : EuclideanSpace ℝ (Fin (2 * d - 1)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    yLin.toAffineMap + AffineMap.const ℝ _ δVec
  have hyAff_apply (z : EuclideanSpace ℝ (Fin (2 * d - 1))) (k : Fin d) :
      yAff z k = yLin z k + δVec k := rfl
  let G : Fin n → Set (EuclideanSpace ℝ (Fin (2 * d - 1))) :=
    fun i ↦ xMap ⁻¹' (F i) ∩ yAff ⁻¹' (F i)
  have hG_good : ∀ I ∈ 𝒢j j₀, (⋂ i ∈ I, G i).Nonempty := fun I hI ↦ by
    obtain ⟨x, hx, y, hy, hdiff⟩ := (Finset.mem_filter.1 hI).2
    let z : EuclideanSpace ℝ (Fin (2 * d - 1)) := WithLp.toLp 2 (fun t : Fin (2 * d - 1) ↦
      match eIdx t with
      | Sum.inl k => x k
      | Sum.inr m => y (eRest.symm m).val)
    have hxz : xMap z = x := by ext k; simp [xMap, z]
    have hyz : yAff z = y := by
      ext k; rw [hyAff_apply]
      by_cases hk : k = j₀
      · subst hk; have h1 : yLin z k = x k := by simp [yLin, z]
        have h2 : δVec k = δ := by simp [δVec]
        rw [h1, h2]; linarith
      · have h1 : yLin z k = y k := by simp [yLin, z, hk]
        have h2 : δVec k = 0 := by simp [δVec, hk]
        rw [h1, h2, add_zero]
    refine ⟨z, mem_iInter₂.2 fun i hi ↦ ⟨?_, ?_⟩⟩
    · change xMap z ∈ F i; rw [hxz]; exact mem_iInter₂.1 hx i hi
    · change yAff z ∈ F i; rw [hyz]; exact mem_iInter₂.1 hy i hi
  have hgood_G : (α / d) * (n.choose ((2 * d - 1) + 1) : ℝ) ≤
      (Set.ncard {I : Finset (Fin n) |
        I.card = (2 * d - 1) + 1 ∧ (⋂ i ∈ I, G i).Nonempty} : ℝ) := by
    rw [show (2 * d - 1) + 1 = 2 * d by omega]
    set ℋ : Finset (Finset (Fin n)) :=
      ((Finset.univ : Finset (Fin n)).powersetCard (2 * d)).filter
        (fun I ↦ (⋂ i ∈ I, G i).Nonempty)
    have hℋ_eq : (ℋ : Set (Finset (Fin n))) =
        {I : Finset (Fin n) | I.card = 2 * d ∧ (⋂ i ∈ I, G i).Nonempty} := by
      ext I; simp [ℋ, Finset.mem_powersetCard]
    rw [← hℋ_eq, Set.ncard_coe_finset]
    have hle : (𝒢j j₀).card ≤ ℋ.card := Finset.card_le_card fun I hI ↦
      Finset.mem_filter.2 ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 hI).1).1, hG_good I hI⟩
    exact hj₀_card.trans (by exact_mod_cast hle)
  obtain ⟨S, hS_card, z, hzS⟩ := hFH (by omega)
    (fun i ↦ ((hconv i).linear_preimage xMap).inter ((hconv i).affine_preimage yAff)) hgood_G
  refine ⟨S, hS_card, ?_⟩
  have hdist_ge : δ ≤ dist (xMap z) (yAff z) := by
    rw [dist_comm, dist_eq_norm]
    have hcoord : |(yAff z - xMap z) j₀| ≤ ‖yAff z - xMap z‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (yAff z - xMap z) j₀
    have hdiff_j₀ : (yAff z - xMap z) j₀ = δ := by
      change yAff z j₀ - xMap z j₀ = δ
      rw [hyAff_apply, show yLin z j₀ = xMap z j₀ by simp [yLin, xMap],
        show δVec j₀ = δ by simp [δVec]]; ring
    rwa [hdiff_j₀, abs_of_pos hδ_pos] at hcoord
  calc ENNReal.ofReal δ
      ≤ ENNReal.ofReal (dist (xMap z) (yAff z)) := ENNReal.ofReal_le_ofReal hdist_ge
    _ = edist (xMap z) (yAff z) := (edist_dist _ _).symm
    _ ≤ Metric.ediam (⋂ i ∈ S, F i) := Metric.edist_le_ediam_of_mem
        (mem_iInter₂.2 fun i hi ↦ (mem_iInter₂.1 hzS i hi).1)
        (mem_iInter₂.2 fun i hi ↦ (mem_iInter₂.1 hzS i hi).2)
end FractionalHellyDiameter
/-! ### Concrete witnesses and sharpness -/
section ConcreteWitnesses
/-- Non-vacuity witness on unit cubes in `ℝ^2`: the constant family of `5` copies of the symmetric
unit cube `symmUnitCube 2 = [-1, 1]^2` satisfies the hypotheses of
`Convex.quantitative_helly_volume` in dimension `d = 2`, with intersection volume `4 ≥ 2 ^ (-8)`. -/
theorem quantitative_helly_volume_witness_finTwo :
    let F : Fin 5 → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ symmUnitCube 2
    (∀ i, Convex ℝ (F i)) ∧
    (∀ f : Fin (2 * 2) → Fin 5, 1 ≤ volume (⋂ j, F (f j))) ∧
    ENNReal.ofReal ((2 : ℝ) ^ (-(4 : ℝ) * 2)) ≤ volume (⋂ i, F i) := by
  intro F
  have hconv : ∀ i : Fin 5, Convex ℝ (F i) := fun _ ↦ (isConvexBody_symmUnitCube 2).convex
  have hsub : ∀ f : Fin (2 * 2) → Fin 5, 1 ≤ volume (⋂ j, F (f j)) := fun f ↦ by
    have heq : (⋂ j : Fin (2 * 2), F (f j)) = symmUnitCube 2 := by ext x; simp [F]
    rw [heq, volume_symmUnitCube]; norm_num
  exact ⟨hconv, hsub, quantitative_helly_volume (d := 2) (by omega) hconv hsub⟩

/-- Sharpness witness for `Convex.quantitative_helly_volume`: for every `d ≥ 1` and every `ε > 0`,
there exists a family of `2 * d` closed convex half-spaces in `EuclideanSpace ℝ (Fin d)` whose
global intersection has volume at most `ENNReal.ofReal ε`, while the intersection of every
`(2 * d - 1)`-tuple of sets from the family has Lebesgue volume at least `1` (indeed infinite).
Thus `2 * d` cannot be replaced by `2 * d - 1`. -/
theorem not_quantitative_helly_volume_two_mul_sub_one {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Fin (2 * d) → Set (EuclideanSpace ℝ (Fin d)),
      (∀ i, Convex ℝ (F i)) ∧
      (∀ f : Fin (2 * d - 1) → Fin (2 * d), 1 ≤ volume (⋂ j, F (f j))) ∧
      volume (⋂ i, F i) ≤ ENNReal.ofReal ε := by
  classical
  set a : ℝ := min 1 ε
  have ha_pos : 0 < a := lt_min one_pos hε
  have ha_le_one : a ≤ 1 := min_le_left 1 ε
  have ha_pow_le : a ^ d ≤ ε :=
    (pow_le_pow_of_le_one ha_pos.le ha_le_one hd).trans (by rw [pow_one]; exact min_le_right 1 ε)
  let e : Fin (2 * d) ≃ Fin d ⊕ Fin d := (finCongr (two_mul d)).trans finSumFinEquiv.symm
  let F : Fin (2 * d) → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦
    match e i with
    | Sum.inl k => {x : EuclideanSpace ℝ (Fin d) | 0 ≤ x k}
    | Sum.inr k => {x : EuclideanSpace ℝ (Fin d) | x k ≤ a}
  have hconv : ∀ i, Convex ℝ (F i) := fun i ↦ by
    dsimp only [F]
    cases e i with
    | inl k =>
      intro x hx y hy u v hu hv _
      have hx' : 0 ≤ x k := hx; have hy' : 0 ≤ y k := hy
      change 0 ≤ u * x k + v * y k; nlinarith
    | inr k =>
      intro x hx y hy u v hu hv huv
      have hx' : x k ≤ a := hx; have hy' : y k ≤ a := hy
      change u * x k + v * y k ≤ a; nlinarith
  have hinter_all : (⋂ i, F i) = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) a) := by
    ext x; simp only [mem_iInter, mem_preimage, mem_univ_pi]
    refine ⟨fun hx k ↦ ?_, fun hx i ↦ ?_⟩
    · have h1 := hx (e.symm (Sum.inl k)); have h2 := hx (e.symm (Sum.inr k))
      simp only [F, Equiv.apply_symm_apply] at h1 h2; exact ⟨h1, h2⟩
    · dsimp only [F]; cases e i with | inl k => exact (hx k).1 | inr k => exact (hx k).2
  have hvol_all : volume (⋂ i, F i) ≤ ENNReal.ofReal ε := by
    rw [hinter_all, volume_preimage_pi_Icc]
    simp only [sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow ha_pos.le]; exact ENNReal.ofReal_le_ofReal ha_pow_le
  have hsub : ∀ f : Fin (2 * d - 1) → Fin (2 * d), 1 ≤ volume (⋂ j, F (f j)) := fun f ↦ by
    have hcard_lt : (Finset.univ.image f).card < (Finset.univ : Finset (Fin (2 * d))).card := by
      calc (Finset.univ.image f).card ≤ (Finset.univ : Finset (Fin (2 * d - 1))).card :=
            Finset.card_image_le
        _ = 2 * d - 1 := Fintype.card_fin _
        _ < (Finset.univ : Finset (Fin (2 * d))).card := by
            rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    have hi₀_ne : ∀ j, f j ≠ i₀ := fun j h ↦ hi₀ (Finset.mem_image.2 ⟨j, Finset.mem_univ j, h⟩)
    set L : ℝ := a ^ (-(d : ℝ)) + 1
    have hL_pos : 0 < L := by positivity
    have hbox_vol : ∀ (k₀ : Fin d) (lo hi : Fin d → ℝ),
        (∀ k, k ≠ k₀ → lo k = 0 ∧ hi k = a) → L ≤ hi k₀ - lo k₀ →
        1 ≤ volume ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
          Set.univ.pi (fun k ↦ Set.Icc (lo k) (hi k))) := fun k₀ lo hi hother hlen ↦ by
      rw [volume_preimage_pi_Icc,
        ← Finset.mul_prod_erase Finset.univ (fun k ↦ ENNReal.ofReal (hi k - lo k))
          (Finset.mem_univ k₀)]
      have hrest : ∏ k ∈ Finset.univ.erase k₀, ENNReal.ofReal (hi k - lo k) =
          ENNReal.ofReal (a ^ (d - 1)) := by
        have hcongr : ∏ k ∈ Finset.univ.erase k₀, ENNReal.ofReal (hi k - lo k) =
            ∏ _k ∈ Finset.univ.erase k₀, ENNReal.ofReal a := Finset.prod_congr rfl fun k hk ↦ by
          obtain ⟨hlo, hhi⟩ := hother k (Finset.mem_erase.1 hk).1; rw [hlo, hhi, sub_zero]
        rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k₀),
          Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow ha_pos.le]
      rw [hrest]
      have hmul_ge : 1 ≤ L * a ^ (d - 1) := by
        have hpow_mul : a ^ (-(d : ℝ)) * a ^ (d - 1) = a⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_add ha_pos,
            show -(d : ℝ) + ((d - 1 : ℕ) : ℝ) = -1 by rw [Nat.cast_sub hd, Nat.cast_one]; ring,
            Real.rpow_neg_one]
        have ha_inv_ge : 1 ≤ a⁻¹ := (one_le_inv₀ ha_pos).2 ha_le_one
        nlinarith [pow_nonneg ha_pos.le (d - 1)]
      calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal (L * a ^ (d - 1)) := ENNReal.ofReal_le_ofReal hmul_ge
        _ = ENNReal.ofReal L * ENNReal.ofReal (a ^ (d - 1)) := ENNReal.ofReal_mul hL_pos.le
        _ ≤ ENNReal.ofReal (hi k₀ - lo k₀) * ENNReal.ofReal (a ^ (d - 1)) := by gcongr
    cases h_ei₀ : e i₀ with
    | inl k₀ =>
      let lo : Fin d → ℝ := fun k ↦ if k = k₀ then -L else 0
      refine (hbox_vol k₀ lo (fun _ ↦ a) (fun k hk ↦ ⟨by simp [lo, hk], rfl⟩)
        (by simp [lo]; linarith)).trans (measure_mono fun x hx ↦ mem_iInter.2 fun j ↦ ?_)
      simp only [mem_preimage, mem_univ_pi] at hx; dsimp only [F]
      cases h_efj : e (f j) with
      | inl k =>
        have hk_ne : k ≠ k₀ := fun h ↦ hi₀_ne j (e.injective (h_efj.trans (h ▸ h_ei₀.symm)))
        simpa [lo, hk_ne] using (hx k).1
      | inr k => exact (hx k).2
    | inr k₀ =>
      let hi : Fin d → ℝ := fun k ↦ if k = k₀ then L else a
      refine (hbox_vol k₀ (fun _ ↦ 0) hi (fun k hk ↦ ⟨rfl, by simp [hi, hk]⟩)
        (by simp [hi])).trans (measure_mono fun x hx ↦ mem_iInter.2 fun j ↦ ?_)
      simp only [mem_preimage, mem_univ_pi] at hx; dsimp only [F]
      cases h_efj : e (f j) with
      | inl k => exact (hx k).1
      | inr k =>
        have hk_ne : k ≠ k₀ := fun h ↦ hi₀_ne j (e.injective (h_efj.trans (h ▸ h_ei₀.symm)))
        simpa [hi, hk_ne] using (hx k).2
  exact ⟨F, hconv, hsub, hvol_all⟩
end ConcreteWitnesses
end Convex
