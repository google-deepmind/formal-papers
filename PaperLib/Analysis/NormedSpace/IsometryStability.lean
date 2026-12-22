module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.MazurUlam

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Real.Cardinality

/-!
# Isometry Stability and the Omladič–Šemrl Theorem

This module develops quantitative stability of approximate isometries on real normed and Banach
spaces, establishing the **Omladič–Šemrl (1995) theorem** with sharp constant `2 * d`:

1. **Two-dimensional convex-norm approximation (`NormedSpace.exists_mem_norm_sub_convexComb_gt`)**:
   for any three vectors `a b c` in a real normed space `E`, `t ∈ (0, 1)`, and `η > 0`, there exists
   `y : E` such that
   `‖y - b‖ - ((1 - t) * ‖y - a‖ + t * ‖y - c‖) > ‖b - ((1 - t) • a + t • c)‖ - η`.
   The proof restricts to the at-most-two-dimensional span of `b - m` and `c - a`, chooses a
   supporting functional on a unit norm-attaining direction, and uses differentiability of the
   convex norm slice `s ↦ ‖u₀ + s • w‖` at a continuity point of its right derivative.
2. **Omladič–Šemrl theorem (`NormedSpace.exists_linearIsometryEquiv_norm_sub_le_two_mul` and
   `NormedSpace.exists_affineIsometryEquiv_norm_sub_le_two_mul`)**: every surjective `d`-isometry
   `f : X → Y` between real Banach spaces lies within uniform distance `2 * d` of a surjective
   affine isometry `U : X ≃ᵃⁱ[ℝ] Y` (and a surjective linear isometry `X ≃ₗᵢ[ℝ] Y` when `f 0 = 0`),
   constructed as the dyadic scaling limit `lim_{n → ∞} (2⁻¹ ^ n) • f ((2 ^ n) • x)` together with
   the Mazur–Ulam theorem.
3. **Refinement for `δ`-surjective maps at bounded distance from an affine isometry
   (`NormedSpace.exists_affineIsometryEquiv_norm_sub_le_of_bounded`)**: if `f : X → Y` is a
   `d`-isometry between real normed spaces whose range is `δ`-dense in `Y`
   (`Metric.hausdorffEDist (Set.range f) Set.univ < ENNReal.ofReal δ`) and which lies within some
   finite bound `C` of an affine isometry equivalence `U₀`, then translating the linear part of `U₀`
   yields an affine isometry equivalence `U : X ≃ᵃⁱ[ℝ] Y` satisfying `‖f x - U x‖ ≤ 2 * d + 2 * δ`
   for all `x`.
4. **Base-case and sharpness witnesses**: the `d = 0` specialization
   `NormedSpace.isometryEquiv_of_surjective_zero_approxIsometry` recovers the Mazur–Ulam theorem on
   real Banach spaces, while `NormedSpace.not_exists_affineMap_bounded_sub_sqrt_abs` proves that the
   non-surjective map `t ↦ !₂[t, Real.sqrt |t|]` from `ℝ` into `EuclideanSpace ℝ (Fin 2)` is a
   `1`-isometry that is not within bounded distance of any affine map.

## Main declarations

* `NormedSpace.exists_mem_norm_sub_convexComb_gt`: two-dimensional convex-norm approximation lemma.
* `NormedSpace.exists_linearIsometryEquiv_norm_sub_le_two_mul`: Omladič–Šemrl theorem for
  surjective `d`-isometries fixing `0`.
* `NormedSpace.exists_affineIsometryEquiv_norm_sub_le_two_mul`: affine Omladič–Šemrl theorem for
  general surjective `d`-isometries between real Banach spaces.
* `NormedSpace.exists_affineIsometryEquiv_norm_sub_le_of_bounded`: `2 * d + 2 * δ` refinement for
  `δ`-surjective `d`-isometries at bounded distance from an affine isometry equivalence.
* `NormedSpace.isometryEquiv_of_surjective_zero_approxIsometry`: `d = 0` base-case recovery of
  the Mazur–Ulam theorem.
* `NormedSpace.not_exists_affineMap_bounded_sub_sqrt_abs`: `1`-isometry witness
  `t ↦ !₂[t, Real.sqrt |t|]` demonstrating necessity of surjectivity.

## References

* S. A. Bogatyi, E. A. Reznichenko, A. A. Tuzhilin, *Surjective Mappings in the Hyers--Ulam
  Theorem and the Gromov--Hausdorff Distance*, arXiv:2512.22776 (2025) (source licensed under
  CC0 1.0).
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace NormedSpace

section ConvexNormApprox

private lemma exists_dual_attain_one_of_ne_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {x₀ : V} (hx₀ : x₀ ≠ 0) :
    ∃ (φ : StrongDual ℝ V) (u₀ : V), ‖φ‖ = 1 ∧ ‖u₀‖ = 1 ∧ φ u₀ = 1 ∧ φ x₀ = ‖x₀‖ := by
  obtain ⟨φ, hφ_norm, hφ_x₀⟩ := exists_dual_vector ℝ x₀ (norm_ne_zero_iff.mpr hx₀)
  have hS_ne : (sphere (0 : V) 1).Nonempty := by
    refine ⟨‖x₀‖⁻¹ • x₀, mem_sphere_zero_iff_norm.mpr ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x₀)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]
  obtain ⟨u₀, hu₀_mem, hu₀_max⟩ :=
    (isCompact_sphere (0 : V) 1).exists_isMaxOn hS_ne φ.continuous.continuousOn
  have hu₀_norm : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀_mem
  have hu₀_abs : ∀ u ∈ sphere (0 : V) 1, |φ u| ≤ φ u₀ := by
    intro u hu
    rw [abs_le]
    refine ⟨?_, hu₀_max hu⟩
    have hneg_mem : -u ∈ sphere (0 : V) 1 := by
      simpa [mem_sphere_zero_iff_norm] using mem_sphere_zero_iff_norm.mp hu
    have hneg : φ (-u) ≤ φ u₀ := hu₀_max hneg_mem
    rw [map_neg] at hneg
    linarith
  have hu₀_nonneg : 0 ≤ φ u₀ := (abs_nonneg (φ u₀)).trans (hu₀_abs u₀ hu₀_mem)
  have hle_u₀ : ‖φ‖ ≤ φ u₀ := by
    refine φ.opNorm_le_bound hu₀_nonneg fun v ↦ ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hv_mem : ‖v‖⁻¹ • v ∈ sphere (0 : V) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
      have h1 := hu₀_abs (‖v‖⁻¹ • v) hv_mem
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v))] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg v)
      rw [mul_assoc, mul_comm (|φ v|), ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv),
        one_mul] at h2
      simpa [Real.norm_eq_abs] using h2
  have hu₀_le_one : φ u₀ ≤ 1 := by
    have h := φ.le_opNorm u₀
    rw [hφ_norm, hu₀_norm, one_mul, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  exact ⟨φ, u₀, hφ_norm, hu₀_norm, le_antisymm hu₀_le_one (hφ_norm ▸ hle_u₀), hφ_x₀⟩

private lemma exists_ker_gen_of_finrank_le_two {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V ≤ 2)
    (φ : StrongDual ℝ V) {u₀ : V} (hu₀ : φ u₀ = 1) :
    ∃ w : V, φ w = 0 ∧ ∀ x : V, ∃ c : ℝ, x = φ x • u₀ + c • w := by
  have hrange : LinearMap.range φ.toLinearMap = ⊤ := by
    rw [eq_top_iff]
    intro r _
    refine ⟨r • u₀, ?_⟩
    simp [hu₀]
  have hrk := LinearMap.finrank_range_add_finrank_ker φ.toLinearMap
  rw [hrange, finrank_top, Module.finrank_self] at hrk
  have hker_dim : Module.finrank ℝ (LinearMap.ker φ.toLinearMap) ≤ 1 := by omega
  obtain ⟨w, hw⟩ := finrank_le_one_iff.mp hker_dim
  refine ⟨(w : V), w.property, fun x ↦ ?_⟩
  have hx_ker : x - φ x • u₀ ∈ LinearMap.ker φ.toLinearMap := by
    rw [LinearMap.mem_ker]
    change φ (x - φ x • u₀) = 0
    rw [map_sub, map_smul, smul_eq_mul, hu₀, mul_one, sub_self]
  obtain ⟨c, hc⟩ := hw ⟨x - φ x • u₀, hx_ker⟩
  refine ⟨c, ?_⟩
  have hc' : c • (w : V) = x - φ x • u₀ := congrArg Subtype.val hc
  rw [hc']
  abel

private lemma convexOn_norm_add_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u₀ w : V) : ConvexOn ℝ Set.univ (fun s : ℝ ↦ ‖u₀ + s • w‖) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hcomb : u₀ + (a * x + b * y) • w = a • (u₀ + x • w) + b • (u₀ + y • w) := by
    calc
      u₀ + (a * x + b * y) • w = (a + b) • u₀ + (a * x + b * y) • w := by rw [hab, one_smul]
      _ = a • (u₀ + x • w) + b • (u₀ + y • w) := by
        simp only [add_smul, smul_add, smul_smul]; abel
  calc
    ‖u₀ + (a * x + b * y) • w‖ = ‖a • (u₀ + x • w) + b • (u₀ + y • w)‖ := by rw [hcomb]
    _ ≤ ‖a • (u₀ + x • w)‖ + ‖b • (u₀ + y • w)‖ := norm_add_le _ _
    _ = a * ‖u₀ + x • w‖ + b * ‖u₀ + y • w‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

private lemma exists_hasDerivAt_norm_slice {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (φ : StrongDual ℝ V) (hφ_norm : ‖φ‖ = 1) {u₀ w : V} (hu₀_norm : ‖u₀‖ = 1)
    (hφ_u₀ : φ u₀ = 1) (hφ_w : φ w = 0) (β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s g' : ℝ, |s| < ε ∧ HasDerivAt (fun t : ℝ ↦ ‖u₀ + t • w‖) g' s ∧ |g'| ≤ ‖w‖ ∧
      0 ≤ β * g' := by
  let g : ℝ → ℝ := fun t ↦ ‖u₀ + t • w‖
  have hg_conv : ConvexOn ℝ Set.univ g := convexOn_norm_add_smul u₀ w
  have hg_ge_one : ∀ t : ℝ, 1 ≤ g t := fun t ↦ by
    have h1 : φ (u₀ + t • w) = 1 := by rw [map_add, map_smul, smul_eq_mul, hφ_u₀, hφ_w]; ring
    have h2 := φ.le_opNorm (u₀ + t • w)
    rw [h1, hφ_norm, one_mul, norm_one] at h2
    exact h2
  have hg_lip : ∀ t₁ t₂ : ℝ, |g t₁ - g t₂| ≤ ‖w‖ * |t₁ - t₂| := fun t₁ t₂ ↦ by
    have hsub : (u₀ + t₁ • w) - (u₀ + t₂ • w) = (t₁ - t₂) • w := by
      rw [sub_smul]; abel
    calc
      |‖u₀ + t₁ • w‖ - ‖u₀ + t₂ • w‖| ≤ ‖(u₀ + t₁ • w) - (u₀ + t₂ • w)‖ :=
        abs_norm_sub_norm_le _ _
      _ = |t₁ - t₂| * ‖w‖ := by rw [hsub, norm_smul, Real.norm_eq_abs]
      _ = ‖w‖ * |t₁ - t₂| := mul_comm _ _
  let dr : ℝ → ℝ := fun t ↦ derivWithin g (Set.Ioi t) t
  have hdr_mono : Monotone dr := by
    have h := hg_conv.monotoneOn_rightDeriv
    rw [interior_univ] at h
    exact monotoneOn_univ.mp h
  have hcount : Set.Countable {t : ℝ | ¬ ContinuousAt dr t} :=
    hdr_mono.countable_not_continuousAt
  let a : ℝ := if 0 ≤ β then 0 else -ε
  let b : ℝ := if 0 ≤ β then ε else 0
  have hab : a < b := by by_cases hβ : 0 ≤ β <;> simp [a, b, hβ, hε]
  have huncount : ¬ (Set.Ioo a b).Countable :=
    (Cardinal.Real.Ioo_countable_iff).not.mpr (not_le.mpr hab)
  have hnot_sub : ¬ Set.Ioo a b ⊆ {t : ℝ | ¬ ContinuousAt dr t} :=
    fun hsub ↦ huncount (hcount.mono hsub)
  obtain ⟨s, hs_mem, hcont⟩ := Set.not_subset.mp hnot_sub
  have hs_cont : ContinuousAt dr s := not_not.mp hcont
  have hs_abs : |s| < ε := by
    rw [abs_lt]
    by_cases hβ : 0 ≤ β
    · simp only [a, b, hβ, ↓reduceIte, mem_Ioo] at hs_mem
      exact ⟨by linarith, hs_mem.2⟩
    · simp only [a, b, hβ, ↓reduceIte, mem_Ioo] at hs_mem
      exact ⟨hs_mem.1, by linarith⟩
  let dl_s : ℝ := derivWithin g (Set.Iio s) s
  have hdl_le_dr : dl_s ≤ dr s := hg_conv.leftDeriv_le_rightDeriv_of_mem_interior (by simp)
  have hdr_le_dl : dr s ≤ dl_s := by
    have hbound : ∀ z ∈ Set.Iio s, dr z ≤ dl_s := fun z hz ↦
      (hg_conv.rightDeriv_le_slope_of_mem_interior (by simp) (by simp) hz).trans
        (hg_conv.slope_le_leftDeriv_of_mem_interior (by simp) (by simp) hz)
    have htend : Tendsto dr (𝓝[<] s) (𝓝 (dr s)) :=
      hs_cont.tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto htend (eventually_nhdsWithin_of_forall hbound)
  have hdl_eq_dr : dl_s = dr s := le_antisymm hdl_le_dr hdr_le_dl
  have hderiv : HasDerivAt g (dr s) s := by
    rw [hasDerivAt_iff_tendsto_slope_left_right]
    refine ⟨?_, ?_⟩
    · have hleft : HasDerivWithinAt g (dr s) (Set.Iio s) s :=
        hdl_eq_dr ▸ hg_conv.hasDerivWithinAt_leftDeriv_of_mem_interior (x := s) (by simp)
      exact (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp hleft
    · have hright := hg_conv.hasDerivWithinAt_rightDeriv_of_mem_interior (x := s) (by simp)
      exact (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hright
  have hdr_bound : |dr s| ≤ ‖w‖ := by
    have htend : Tendsto (fun t ↦ |slope g s t|) (𝓝[≠] s) (𝓝 |dr s|) :=
      (hasDerivAt_iff_tendsto_slope.mp hderiv).abs
    refine le_of_tendsto htend (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
    have hne : t - s ≠ 0 := sub_ne_zero.mpr ht
    rw [slope_def_field, abs_div, div_le_iff₀ (abs_pos.mpr hne)]
    exact (hg_lip t s).trans_eq (by rw [abs_sub_comm])
  have hsign : 0 ≤ β * dr s := by
    by_cases hβ : 0 ≤ β
    · simp only [a, b, hβ, ↓reduceIte, mem_Ioo] at hs_mem
      have h0s : 0 ≤ slope g 0 s := by
        rw [slope_def_field, sub_zero]
        exact div_nonneg (sub_nonneg.mpr (by simpa [g, hu₀_norm] using hg_ge_one s)) hs_mem.1.le
      have hdr_nonneg : 0 ≤ dr s :=
        h0s.trans (hg_conv.slope_le_of_hasDerivAt (mem_univ 0) (mem_univ s) hs_mem.1 hderiv)
      exact mul_nonneg hβ hdr_nonneg
    · simp only [a, b, hβ, ↓reduceIte, mem_Ioo] at hs_mem
      have hs0 : slope g s 0 ≤ 0 := by
        rw [slope_def_field, zero_sub]
        exact div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (by simpa [g, hu₀_norm] using hg_ge_one s)) (by linarith [hs_mem.2])
      have hdr_nonpos : dr s ≤ 0 :=
        (hg_conv.le_slope_of_hasDerivAt (mem_univ s) (mem_univ 0) hs_mem.2 hderiv).trans hs0
      exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hβ) hdr_nonpos
  exact ⟨s, dr s, hs_abs, hderiv, hdr_bound, hsign⟩

private lemma tendsto_norm_add_smul_sub_atTop {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u₀ w : V} {s g' : ℝ} (hgs_pos : 0 < ‖u₀ + s • w‖)
    (hderiv : HasDerivAt (fun t : ℝ ↦ ‖u₀ + t • w‖) g' s) (p q : ℝ) :
    Tendsto (fun R : ℝ ↦ ‖(R + p) • (‖u₀ + s • w‖⁻¹ • (u₀ + s • w)) + q • w‖ - R)
      atTop (𝓝 (p + q * g')) := by
  let gs : ℝ := ‖u₀ + s • w‖
  let u_s : V := gs⁻¹ • (u₀ + s • w)
  have hu_s_norm : ‖u_s‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgs_pos.le), inv_mul_cancel₀ hgs_pos.ne']
  by_cases hq : q = 0
  · subst hq
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (-p)] with R hR
    have hRp : 0 < R + p := by linarith
    rw [zero_smul, add_zero, norm_smul, Real.norm_of_nonneg hRp.le, hu_s_norm, mul_one,
      zero_mul, add_zero]
    ring
  · have hlim : Tendsto (fun R : ℝ ↦ s + q * gs / (R + p)) atTop (𝓝[≠] s) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hzero : Tendsto (fun R : ℝ ↦ q * gs / (R + p)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.add hzero
      · filter_upwards [eventually_gt_atTop (-p)] with R hR
        have hRp : 0 < R + p := by linarith
        simp only [mem_compl_iff, mem_singleton_iff, add_eq_left]
        exact div_ne_zero (mul_ne_zero hq hgs_pos.ne') hRp.ne'
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hderiv).comp hlim
    have hres : Tendsto (fun R : ℝ ↦ p + q * slope (fun t : ℝ ↦ ‖u₀ + t • w‖) s
        (s + q * gs / (R + p))) atTop (𝓝 (p + q * g')) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hslope)
    refine hres.congr' ?_
    filter_upwards [eventually_gt_atTop (-p)] with R hR
    have hRp : 0 < R + p := by linarith
    have hgs_ne : gs ≠ 0 := hgs_pos.ne'
    have hvec : (R + p) • u_s + q • w = ((R + p) / gs) • (u₀ + (s + q * gs / (R + p)) • w) := by
      have hc : (R + p) / gs * (q * gs / (R + p)) = q := by
        field_simp [hgs_ne, hRp.ne']
      calc
        (R + p) • u_s + q • w
            = ((R + p) / gs) • (u₀ + s • w) + ((R + p) / gs * (q * gs / (R + p))) • w := by
              rw [hc, div_eq_mul_inv, mul_smul]
        _ = ((R + p) / gs) • (u₀ + (s + q * gs / (R + p)) • w) := by
              module
    rw [hvec, norm_smul, Real.norm_of_nonneg (div_nonneg hRp.le hgs_pos.le)]
    simp only [slope_def_field, add_sub_cancel_left]
    change p + q * ((‖u₀ + (s + q * gs / (R + p)) • w‖ - gs) / (q * gs / (R + p))) =
      (R + p) / gs * ‖u₀ + (s + q * gs / (R + p)) • w‖ - R
    have hnum : gs * gs⁻¹ = 1 := mul_inv_cancel₀ hgs_ne
    field_simp [hgs_ne, hRp.ne', hq]
    ring

private lemma exists_mem_norm_sub_convexComb_gt_of_ker_ne_zero
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (φ : StrongDual ℝ V) (hφ_norm : ‖φ‖ = 1) {u₀ w b₀V vV : V}
    (hu₀_norm : ‖u₀‖ = 1) (hφ_u₀ : φ u₀ = 1) (hφ_w : φ w = 0) (hw : w ≠ 0)
    (hb₀_pos : 0 < ‖b₀V‖) {β γ δ t η : ℝ} (hη : 0 < η)
    (hβ_eq : -b₀V = ‖b₀V‖ • u₀ + β • w) (hδ_eq : vV = γ • u₀ + δ • w) :
    ∃ z : V, ‖z + (-b₀V)‖ - ((1 - t) * ‖z + t • vV‖ + t * ‖z - (1 - t) • vV‖) >
      ‖b₀V‖ - η := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let ε : ℝ := η / (2 * ‖b₀V‖ * ‖w‖)
  have hε : 0 < ε := by positivity
  obtain ⟨s, g', hs_abs, hderiv, hg'_bound, hβg'_nonneg⟩ :=
    exists_hasDerivAt_norm_slice φ hφ_norm hu₀_norm hφ_u₀ hφ_w β hε
  let gs : ℝ := ‖u₀ + s • w‖
  have hgs_ge_one : 1 ≤ gs := by
    have h1 : φ (u₀ + s • w) = 1 := by rw [map_add, map_smul, smul_eq_mul, hφ_u₀, hφ_w]; ring
    have h2 := φ.le_opNorm (u₀ + s • w)
    rw [h1, hφ_norm, one_mul, norm_one] at h2
    exact h2
  have hgs_pos : 0 < gs := lt_of_lt_of_le zero_lt_one hgs_ge_one
  let u_s : V := gs⁻¹ • (u₀ + s • w)
  have hu₀_eq : u₀ = gs • u_s - s • w := by
    simp only [u_s, smul_smul, mul_inv_cancel₀ hgs_pos.ne', one_smul]
    abel
  have hb₀_decomp : -b₀V = (‖b₀V‖ * gs) • u_s + (β - s * ‖b₀V‖) • w := by
    calc
      -b₀V = ‖b₀V‖ • (gs • u_s - s • w) + β • w := by rw [hβ_eq, hu₀_eq]
      _ = (‖b₀V‖ * gs) • u_s + (β - s * ‖b₀V‖) • w := by module
  have hv_decomp : vV = (γ * gs) • u_s + (δ - s * γ) • w := by
    calc
      vV = γ • (gs • u_s - s • w) + δ • w := by rw [hδ_eq, hu₀_eq]
      _ = (γ * gs) • u_s + (δ - s * γ) • w := by module
  let p₀ : ℝ := ‖b₀V‖ * gs
  let q₀ : ℝ := β - s * ‖b₀V‖
  let p₁ : ℝ := t * (γ * gs)
  let q₁ : ℝ := t * (δ - s * γ)
  let p₂ : ℝ := -(1 - t) * (γ * gs)
  let q₂ : ℝ := -(1 - t) * (δ - s * γ)
  have hT0 := tendsto_norm_add_smul_sub_atTop hgs_pos hderiv p₀ q₀
  have hT1 := tendsto_norm_add_smul_sub_atTop hgs_pos hderiv p₁ q₁
  have hT2 := tendsto_norm_add_smul_sub_atTop hgs_pos hderiv p₂ q₂
  have hcomb_lim :
      (p₀ + q₀ * g') - ((1 - t) * (p₁ + q₁ * g') + t * (p₂ + q₂ * g')) = p₀ + q₀ * g' := by
    simp only [p₁, q₁, p₂, q₂]
    ring
  have hT_all : Tendsto (fun R : ℝ ↦
      (‖(R + p₀) • u_s + q₀ • w‖ - R) -
        ((1 - t) * (‖(R + p₁) • u_s + q₁ • w‖ - R) +
          t * (‖(R + p₂) • u_s + q₂ • w‖ - R))) atTop (𝓝 (p₀ + q₀ * g')) := by
    rw [← hcomb_lim]
    exact hT0.sub ((tendsto_const_nhds.mul hT1).add (tendsto_const_nhds.mul hT2))
  have hlim_gt : ‖b₀V‖ - η < p₀ + q₀ * g' := by
    have h1 : ‖b₀V‖ ≤ p₀ := le_mul_of_one_le_right hb₀_pos.le hgs_ge_one
    have h2 : |s * ‖b₀V‖ * g'| < η / 2 := by
      calc
        |s * ‖b₀V‖ * g'| = |s| * ‖b₀V‖ * |g'| := by rw [abs_mul, abs_mul, abs_of_pos hb₀_pos]
        _ ≤ |s| * ‖b₀V‖ * ‖w‖ :=
          mul_le_mul_of_nonneg_left hg'_bound (mul_nonneg (abs_nonneg s) hb₀_pos.le)
        _ < ε * ‖b₀V‖ * ‖w‖ :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hs_abs hb₀_pos) hw_pos
        _ = η / 2 := by
          simp only [ε]
          field_simp [hb₀_pos.ne', hw_pos.ne']
    have h3 : -(η / 2) < -(s * ‖b₀V‖ * g') := by linarith [(abs_lt.mp h2).2]
    have h4 : p₀ + q₀ * g' = p₀ + β * g' - s * ‖b₀V‖ * g' := by simp only [q₀]; ring
    linarith
  obtain ⟨R, hR⟩ := (hT_all.eventually (eventually_gt_nhds hlim_gt)).exists
  refine ⟨R • u_s, ?_⟩
  have heq0 : R • u_s + (-b₀V) = (R + p₀) • u_s + q₀ • w := by
    rw [hb₀_decomp, add_smul]; abel
  have heq1 : R • u_s + t • vV = (R + p₁) • u_s + q₁ • w := by
    rw [hv_decomp]; simp only [p₁, q₁]; module
  have heq2 : R • u_s - (1 - t) • vV = (R + p₂) • u_s + q₂ • w := by
    rw [hv_decomp]; simp only [p₂, q₂]; module
  rw [heq0, heq1, heq2]
  have halg : ‖(R + p₀) • u_s + q₀ • w‖ -
        ((1 - t) * ‖(R + p₁) • u_s + q₁ • w‖ + t * ‖(R + p₂) • u_s + q₂ • w‖) =
      (‖(R + p₀) • u_s + q₀ • w‖ - R) -
        ((1 - t) * (‖(R + p₁) • u_s + q₁ • w‖ - R) +
          t * (‖(R + p₂) • u_s + q₂ • w‖ - R)) := by ring
  rw [halg]
  exact hR

/-- **Two-dimensional convex-norm approximation lemma**: given `a, b, c` in a real normed space
`E`, `t ∈ (0, 1)`, and `η > 0`, there exists `y : E` satisfying
`‖y - b‖ - ((1 - t) * ‖y - a‖ + t * ‖y - c‖) > ‖b - ((1 - t) • a + t • c)‖ - η`. -/
theorem exists_mem_norm_sub_convexComb_gt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b c : E) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {η : ℝ} (hη : 0 < η) :
    ∃ y : E, ‖y - b‖ - ((1 - t) * ‖y - a‖ + t * ‖y - c‖) >
      ‖b - ((1 - t) • a + t • c)‖ - η := by
  let m : E := (1 - t) • a + t • c
  let b₀ : E := b - m
  let v : E := c - a
  have ha_sub : a - m = (-t) • v := by simp only [m, v]; module
  have hc_sub : c - m = (1 - t) • v := by simp only [m, v]; module
  have hy_rewrite : ∀ z : E,
      ‖(m + z) - b‖ - ((1 - t) * ‖(m + z) - a‖ + t * ‖(m + z) - c‖) =
        ‖z + (-b₀)‖ - ((1 - t) * ‖z + t • v‖ + t * ‖z - (1 - t) • v‖) := by
    intro z
    have h1 : m + z - b = z + (-b₀) := by simp only [b₀]; abel
    have h2 : m + z - a = z + t • v := by
      calc
        m + z - a = z - (a - m) := by abel
        _ = z - (-t) • v := by rw [ha_sub]
        _ = z + t • v := by rw [neg_smul, sub_neg_eq_add]
    have h3 : m + z - c = z - (1 - t) • v := by
      calc
        m + z - c = z - (c - m) := by abel
        _ = z - (1 - t) • v := by rw [hc_sub]
    rw [h1, h2, h3]
  by_cases hb₀ : b₀ = 0
  · have hnorm_b₀ : ‖b - m‖ = 0 := by simpa [b₀] using hb₀
    by_cases hv : v = 0
    · refine ⟨m, ?_⟩
      have hca : c = a := sub_eq_zero.mp hv
      have hma : m - a = 0 := by simp only [m, hca]; module
      have hmc : m - c = 0 := by simp only [m, hca]; module
      have hmb : m - b = 0 := by
        rw [← neg_eq_zero]
        simpa [b₀] using hb₀
      simpa [m, hmb, hma, hmc, hnorm_b₀] using hη
    · let u₀ : E := ‖v‖⁻¹ • v
      have hu₀_norm : ‖u₀‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
      have hv_eq : v = ‖v‖ • u₀ := by
        simp only [u₀, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
      let R : ℝ := ‖v‖ + 1
      have hR_pos : 0 < R := by positivity
      refine ⟨m + R • u₀, ?_⟩
      rw [hy_rewrite (R • u₀), hb₀, neg_zero, add_zero, hnorm_b₀]
      have h1 : ‖R • u₀‖ = R := by
        rw [norm_smul, Real.norm_of_nonneg hR_pos.le, hu₀_norm, mul_one]
      have h2 : ‖R • u₀ + t • v‖ = R + t * ‖v‖ := by
        have hsum : R • u₀ + t • v = (R + t * ‖v‖) • u₀ := by
          conv_lhs => rhs; rw [hv_eq]
          module
        have hpos : 0 ≤ R + t * ‖v‖ := by positivity
        rw [hsum, norm_smul, Real.norm_of_nonneg hpos, hu₀_norm, mul_one]
      have h3 : ‖R • u₀ - (1 - t) • v‖ = R - (1 - t) * ‖v‖ := by
        have hdiff : R • u₀ - (1 - t) • v = (R - (1 - t) * ‖v‖) • u₀ := by
          conv_lhs => rhs; rw [hv_eq]
          module
        have hpos : 0 ≤ R - (1 - t) * ‖v‖ := by
          nlinarith [norm_nonneg v]
        rw [hdiff, norm_smul, Real.norm_of_nonneg hpos, hu₀_norm, mul_one]
      rw [h1, h2, h3]
      linarith
  · let V : Submodule ℝ E := Submodule.span ℝ ({b₀, v} : Set E)
    have hV_fin : FiniteDimensional ℝ V :=
      FiniteDimensional.span_of_finite ℝ (Set.toFinite ({b₀, v} : Set E))
    have hdim : Module.finrank ℝ V ≤ 2 := by
      refine (finrank_span_le_ncard ({b₀, v} : Set E) (Set.toFinite _)).trans ?_
      exact (Set.ncard_insert_le _ _).trans (by simp)
    let b₀V : V := ⟨b₀, Submodule.subset_span (by simp)⟩
    let vV : V := ⟨v, Submodule.subset_span (by simp)⟩
    have hb₀V_ne : (-b₀V) ≠ 0 := by simp [b₀V, hb₀]
    obtain ⟨φ, u₀, hφ_norm, hu₀_norm, hφ_u₀, hφ_b₀⟩ := exists_dual_attain_one_of_ne_zero hb₀V_ne
    have hφ_b₀_norm : φ (-b₀V) = ‖b₀V‖ := by simpa [b₀V] using hφ_b₀
    obtain ⟨w, hφ_w, hdecomp⟩ := exists_ker_gen_of_finrank_le_two hdim φ hφ_u₀
    obtain ⟨β, hβ_eq⟩ := hdecomp (-b₀V)
    rw [hφ_b₀_norm] at hβ_eq
    let γ : ℝ := φ vV
    obtain ⟨δ, hδ_eq⟩ := hdecomp vV
    change vV = γ • u₀ + δ • w at hδ_eq
    by_cases hw : w = 0
    · let R : ℝ := |γ| + 1
      have hR_pos : 0 < R := by positivity
      refine ⟨m + R • (u₀ : E), ?_⟩
      have hu₀E_norm : ‖(u₀ : E)‖ = 1 := hu₀_norm
      have hb₀_E : -b₀ = ‖b₀‖ • (u₀ : E) := by
        have h := congrArg Subtype.val hβ_eq
        simpa [b₀V, hw] using h
      have hv_E : v = γ • (u₀ : E) := by
        have h := congrArg Subtype.val hδ_eq
        simpa [vV, hw] using h
      rw [hy_rewrite (R • (u₀ : E))]
      have h1 : ‖R • (u₀ : E) + (-b₀)‖ = R + ‖b₀‖ := by
        rw [hb₀_E, ← add_smul, norm_smul, Real.norm_of_nonneg (by positivity), hu₀E_norm, mul_one]
      have h2 : ‖R • (u₀ : E) + t • v‖ = R + t * γ := by
        have hpos : 0 ≤ R + t * γ := by
          have : -(t * γ) ≤ |γ| := (neg_le_abs _).trans (by
            rw [abs_mul, abs_of_pos ht0]; exact mul_le_of_le_one_left (abs_nonneg γ) ht1.le)
          linarith
        rw [hv_E, smul_smul, ← add_smul, norm_smul, Real.norm_of_nonneg hpos, hu₀E_norm, mul_one]
      have h3 : ‖R • (u₀ : E) - (1 - t) • v‖ = R - (1 - t) * γ := by
        have hpos : 0 ≤ R - (1 - t) * γ := by
          have : (1 - t) * γ ≤ |γ| := (le_abs_self _).trans (by
            rw [abs_mul, abs_of_pos (sub_pos.mpr ht1)]
            exact mul_le_of_le_one_left (abs_nonneg γ) (by linarith))
          linarith
        rw [hv_E, smul_smul, ← sub_smul, norm_smul, Real.norm_of_nonneg hpos, hu₀E_norm, mul_one]
      rw [h1, h2, h3]
      change ‖b₀‖ - η < R + ‖b₀‖ - ((1 - t) * (R + t * γ) + t * (R - (1 - t) * γ))
      linarith
    · have hb₀_pos : 0 < ‖b₀V‖ := norm_pos_iff.mpr (by simp [b₀V, hb₀])
      obtain ⟨z, hz⟩ := exists_mem_norm_sub_convexComb_gt_of_ker_ne_zero φ hφ_norm hu₀_norm hφ_u₀
        hφ_w hw hb₀_pos hη hβ_eq hδ_eq
      refine ⟨m + (z : E), ?_⟩
      rw [hy_rewrite (z : E)]
      exact hz

end ConvexNormApprox

section OmladicSemrl

private lemma norm_sub_inv_smul_apply_smul_le
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {d δ : ℝ} (hd : 0 ≤ d) (hδ : 0 ≤ δ) {g : X → Y}
    (hg0 : g 0 = 0) (hg : ∀ x x', |dist (g x) (g x') - dist x x'| ≤ d)
    (hsurj : ∀ y : Y, ∃ w : X, ‖y - g w‖ ≤ δ)
    (x : X) {r : ℝ} (hr : 1 ≤ r) :
    ‖g x - r⁻¹ • g (r • x)‖ ≤ 2 * d + 2 * δ := by
  rcases eq_or_lt_of_le hr with rfl | hr1
  · simp only [inv_one, one_smul, sub_self, norm_zero]
    linarith
  · let t : ℝ := r⁻¹
    have ht0 : 0 < t := inv_pos.mpr (zero_lt_one.trans hr1)
    have ht1 : t < 1 := inv_lt_one_of_one_lt₀ hr1
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨y, hy⟩ := exists_mem_norm_sub_convexComb_gt (0 : Y) (g x) (g (r • x)) ht0 ht1 hη
    simp only [smul_zero, zero_add] at hy
    obtain ⟨w, hw⟩ := hsurj y
    have hwx : ‖y - g x‖ ≤ ‖w - x‖ + (d + δ) := by
      have h1 := (abs_le.mp (hg w x)).2
      rw [dist_eq_norm, dist_eq_norm] at h1
      calc
        ‖y - g x‖ ≤ ‖y - g w‖ + ‖g w - g x‖ := norm_sub_le_norm_sub_add_norm_sub y (g w) (g x)
        _ ≤ δ + (‖w - x‖ + d) := by linarith
        _ = ‖w - x‖ + (d + δ) := by ring
    have hw0 : ‖w‖ - (d + δ) ≤ ‖y - 0‖ := by
      have h1 := (abs_le.mp (hg w 0)).1
      rw [hg0, dist_zero_right, dist_zero_right] at h1
      have h2 : ‖g w‖ ≤ ‖y - g w‖ + ‖y‖ := by
        calc
          ‖g w‖ = ‖y - (y - g w)‖ := by abel_nf
          _ ≤ ‖y‖ + ‖y - g w‖ := norm_sub_le y (y - g w)
          _ = ‖y - g w‖ + ‖y‖ := add_comm _ _
      rw [sub_zero]
      linarith
    have hwr : ‖w - r • x‖ - (d + δ) ≤ ‖y - g (r • x)‖ := by
      have h1 := (abs_le.mp (hg w (r • x))).1
      rw [dist_eq_norm, dist_eq_norm] at h1
      have h2 : ‖g w - g (r • x)‖ ≤ ‖g w - y‖ + ‖y - g (r • x)‖ :=
        norm_sub_le_norm_sub_add_norm_sub (g w) y (g (r • x))
      rw [norm_sub_rev (g w) y] at h2
      linarith
    have htri : ‖w - x‖ ≤ (1 - t) * ‖w‖ + t * ‖w - r • x‖ := by
      have hcomb : w - x = (1 - t) • w + t • (w - r • x) := by
        have htr : t * r = 1 := inv_mul_cancel₀ (zero_lt_one.trans hr1).ne'
        calc
          w - x = (1 - t + t) • w - (t * r) • x := by rw [sub_add_cancel, htr, one_smul, one_smul]
          _ = (1 - t) • w + t • (w - r • x) := by module
      calc
        ‖w - x‖ = ‖(1 - t) • w + t • (w - r • x)‖ := by rw [hcomb]
        _ ≤ ‖(1 - t) • w‖ + ‖t • (w - r • x)‖ := norm_add_le _ _
        _ = (1 - t) * ‖w‖ + t * ‖w - r • x‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_pos.mpr ht1).le,
            Real.norm_of_nonneg ht0.le]
    have hcomb_est :
        ‖y - g x‖ - ((1 - t) * ‖y - 0‖ + t * ‖y - g (r • x)‖) ≤ 2 * d + 2 * δ := by
      have h1mt : 0 < 1 - t := sub_pos.mpr ht1
      nlinarith
    linarith

private lemma two_pow_ge_one (n : ℕ) : (1 : ℝ) ≤ (2 : ℝ) ^ n :=
  one_le_pow₀ (by norm_num)

/-- **Omladič–Šemrl theorem (linear case)**: every surjective `d`-isometry `f : X → Y` between
real Banach spaces fixing `0` lies within uniform distance `2 * d` of a surjective linear isometry
`U : X ≃ₗᵢ[ℝ] Y`. -/
theorem exists_linearIsometryEquiv_norm_sub_le_two_mul
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {d : ℝ} (hd : 0 ≤ d) {f : X → Y} (hf_surj : Function.Surjective f)
    (hf0 : f 0 = 0) (hf : ∀ x x', |dist (f x) (f x') - dist x x'| ≤ d) :
    ∃ U : X ≃ₗᵢ[ℝ] Y, ∀ x, ‖f x - U x‖ ≤ 2 * d := by
  have hsurj_norm : ∀ y : Y, ∃ w : X, ‖y - f w‖ ≤ 0 := fun y ↦ by
    obtain ⟨w, rfl⟩ := hf_surj y
    exact ⟨w, by simp⟩
  have hstep : ∀ x : X, ∀ {r : ℝ}, 1 ≤ r → ‖f x - r⁻¹ • f (r • x)‖ ≤ 2 * d := fun x r hr ↦ by
    simpa only [add_zero, mul_zero] using
      norm_sub_inv_smul_apply_smul_le hd le_rfl hf0 hf hsurj_norm x hr
  let seq : X → ℕ → Y := fun x n ↦ ((2 : ℝ)⁻¹ ^ n) • f (((2 : ℝ) ^ n) • x)
  have hseq_cauchy : ∀ x : X, CauchySeq (seq x) := fun x ↦ by
    refine cauchySeq_of_le_geometric_two (C := 4 * d) fun n ↦ ?_
    have h1 := hstep (((2 : ℝ) ^ n) • x) (r := 2) (by norm_num)
    have hmul : ((2 : ℝ)⁻¹ ^ n) * ‖f (((2 : ℝ) ^ n) • x) -
        (2 : ℝ)⁻¹ • f ((2 : ℝ) • (((2 : ℝ) ^ n) • x))‖ ≤
        ((2 : ℝ)⁻¹ ^ n) * (2 * d) :=
      mul_le_mul_of_nonneg_left h1 (pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) n)
    have heq : ((2 : ℝ)⁻¹ ^ n) • (f (((2 : ℝ) ^ n) • x) -
        (2 : ℝ)⁻¹ • f ((2 : ℝ) • (((2 : ℝ) ^ n) • x))) = seq x n - seq x (n + 1) := by
      simp only [seq, smul_sub, smul_smul, pow_succ]
      congr 2
      rw [mul_comm ((2 : ℝ) ^ n) 2]
    rw [dist_eq_norm, ← heq, norm_smul, Real.norm_of_nonneg (pow_nonneg (by norm_num) n)]
    calc
      (2 : ℝ)⁻¹ ^ n * ‖f (((2 : ℝ) ^ n) • x) - (2 : ℝ)⁻¹ • f ((2 : ℝ) • (((2 : ℝ) ^ n) • x))‖
          ≤ (2 : ℝ)⁻¹ ^ n * (2 * d) := hmul
      _ = 4 * d / 2 / 2 ^ n := by rw [inv_pow]; ring
  let U : X → Y := fun x ↦ limUnder atTop (seq x)
  have hU_tend : ∀ x : X, Tendsto (seq x) atTop (𝓝 (U x)) :=
    fun x ↦ tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hseq_cauchy x))
  have hU_close : ∀ x : X, ‖f x - U x‖ ≤ 2 * d := fun x ↦ by
    have hle : ∀ n : ℕ, ‖f x - seq x n‖ ≤ 2 * d := fun n ↦ by
      simpa only [seq, inv_pow] using hstep x (r := (2 : ℝ) ^ n) (two_pow_ge_one n)
    have htend : Tendsto (fun n ↦ ‖f x - seq x n‖) atTop (𝓝 ‖f x - U x‖) :=
      (tendsto_const_nhds.sub (hU_tend x)).norm
    exact le_of_tendsto htend (Eventually.of_forall hle)
  have hU_isom : Isometry U := by
    refine Isometry.of_dist_eq fun x x' ↦ ?_
    have hdist_diff : ∀ n : ℕ, |dist (seq x n) (seq x' n) - dist x x'| ≤ (2 : ℝ)⁻¹ ^ n * d := by
      intro n
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have h2inv_nonneg : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n := by positivity
      have hdist_seq : dist (seq x n) (seq x' n) =
          (2 : ℝ)⁻¹ ^ n * dist (f (((2 : ℝ) ^ n) • x)) (f (((2 : ℝ) ^ n) • x')) := by
        simp only [seq, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg h2inv_nonneg]
      have hdist_arg : dist (((2 : ℝ) ^ n) • x) (((2 : ℝ) ^ n) • x') =
          (2 : ℝ) ^ n * dist x x' := by
        simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg h2n_pos.le]
      have hmain := mul_le_mul_of_nonneg_left
        (hf (((2 : ℝ) ^ n) • x) (((2 : ℝ) ^ n) • x')) h2inv_nonneg
      rw [← abs_of_nonneg h2inv_nonneg, ← abs_mul, mul_sub, ← hdist_seq, hdist_arg, ← mul_assoc,
        inv_pow, inv_mul_cancel₀ h2n_pos.ne', one_mul, abs_of_pos (inv_pos.mpr h2n_pos)] at hmain
      simpa only [inv_pow] using hmain
    have htend_lhs : Tendsto (fun n ↦ |dist (seq x n) (seq x' n) - dist x x'|)
        atTop (𝓝 |dist (U x) (U x') - dist x x'|) :=
      (((hU_tend x).dist (hU_tend x')).sub tendsto_const_nhds).abs
    have htend_rhs : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n * d) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
        (by norm_num) (by norm_num)).mul (tendsto_const_nhds (x := d))
    have hzero : |dist (U x) (U x') - dist x x'| ≤ 0 :=
      le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall hdist_diff)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)
  have hU_zero : U 0 = 0 := by
    have hseq0 : seq 0 = fun _ ↦ 0 := by ext n; simp [seq, hf0]
    exact tendsto_nhds_unique (hU_tend 0) (by rw [hseq0]; exact tendsto_const_nhds)
  have hU_smul_ge_one : ∀ {t : ℝ}, 1 ≤ t → ∀ x : X, U (t • x) = t • U x := by
    intro t ht x
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have hbound : ∀ n : ℕ, ‖seq x n - t⁻¹ • seq (t • x) n‖ ≤ (2 : ℝ)⁻¹ ^ n * (2 * d) := by
      intro n
      have h1 := hstep (((2 : ℝ) ^ n) • x) (r := t) ht
      have hmul := mul_le_mul_of_nonneg_left h1 (pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) n)
      have heq : ((2 : ℝ)⁻¹ ^ n) • (f (((2 : ℝ) ^ n) • x) -
          t⁻¹ • f (t • (((2 : ℝ) ^ n) • x))) = seq x n - t⁻¹ • seq (t • x) n := by
        simp only [seq, smul_sub, smul_smul]
        rw [mul_comm ((2 : ℝ)⁻¹ ^ n) t⁻¹, mul_comm t ((2 : ℝ) ^ n)]
      rw [← heq, norm_smul, Real.norm_of_nonneg (pow_nonneg (by norm_num) n)]
      exact hmul
    have htend_lhs : Tendsto (fun n ↦ ‖seq x n - t⁻¹ • seq (t • x) n‖)
        atTop (𝓝 ‖U x - t⁻¹ • U (t • x)‖) :=
      ((hU_tend x).sub (tendsto_const_nhds.smul (hU_tend (t • x)))).norm
    have htend_rhs : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n * (2 * d)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
        (by norm_num) (by norm_num)).mul (tendsto_const_nhds (x := 2 * d))
    have hzero : ‖U x - t⁻¹ • U (t • x)‖ ≤ 0 :=
      le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall hbound)
    have heq : U x = t⁻¹ • U (t • x) := sub_eq_zero.mp (norm_le_zero_iff.mp hzero)
    calc
      U (t • x) = t • (t⁻¹ • U (t • x)) := by rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
      _ = t • U x := by rw [← heq]
  have hU_smul_nonneg : ∀ {t : ℝ}, 0 ≤ t → ∀ x : X, U (t • x) = t • U x := by
    intro t ht x
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [hU_zero]
    · rcases le_or_gt 1 t with h1 | h1
      · exact hU_smul_ge_one h1 x
      · have hinv : 1 ≤ t⁻¹ := (one_le_inv₀ ht_pos).mpr h1.le
        have h := hU_smul_ge_one hinv (t • x)
        rw [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul] at h
        calc
          U (t • x) = t • (t⁻¹ • U (t • x)) := by
            rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
          _ = t • U x := by rw [← h]
  have hU_dense : DenseRange U := by
    rw [Metric.denseRange_iff]
    intro y ε hε
    let t : ℝ := (2 * d + 1) / ε
    have ht_pos : 0 < t := div_pos (by linarith) hε
    obtain ⟨xt, hxt⟩ := hf_surj (t • y)
    refine ⟨t⁻¹ • xt, ?_⟩
    have hsmul : U xt = t • U (t⁻¹ • xt) := by
      have h := hU_smul_nonneg (inv_nonneg.mpr ht_pos.le) xt
      rw [h, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
    rw [dist_eq_norm]
    calc
      ‖y - U (t⁻¹ • xt)‖ = t⁻¹ * ‖t • y - t • U (t⁻¹ • xt)‖ := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg ht_pos.le, ← mul_assoc,
          inv_mul_cancel₀ ht_pos.ne', one_mul]
      _ = t⁻¹ * ‖f xt - U xt‖ := by rw [hxt, hsmul]
      _ ≤ t⁻¹ * (2 * d) := mul_le_mul_of_nonneg_left (hU_close xt) (inv_nonneg.mpr ht_pos.le)
      _ < ε := by
        rw [inv_eq_one_div, div_mul_eq_mul_div, one_mul]
        have hlt : 2 * d < 2 * d + 1 := by linarith
        have hpos : (2 * d + 1 : ℝ) ≠ 0 := by linarith
        calc
          2 * d / t = 2 * d / ((2 * d + 1) / ε) := rfl
          _ = (2 * d / (2 * d + 1)) * ε := by field_simp [hε.ne', hpos]
          _ < 1 * ε := by
            refine mul_lt_mul_of_pos_right ?_ hε
            exact (div_lt_one (by linarith)).mpr hlt
          _ = ε := one_mul ε
  have hU_closed : IsClosed (Set.range U) :=
    hU_isom.isUniformInducing.isComplete_range.isClosed
  have hU_surj : Function.Surjective U := by
    rw [← Set.range_eq_univ, ← hU_closed.closure_eq]
    exact hU_dense.closure_range
  let U_iso : X ≃ᵢ Y := ⟨Equiv.ofBijective U ⟨hU_isom.injective, hU_surj⟩, hU_isom⟩
  let U_lin : X ≃ₗᵢ[ℝ] Y := U_iso.toRealLinearIsometryEquivOfMapZero hU_zero
  exact ⟨U_lin, hU_close⟩

/-- **Omladič–Šemrl theorem (affine case)**: every surjective `d`-isometry `f : X → Y` between
real Banach spaces lies within uniform distance `2 * d` of a surjective affine isometry
`U : X ≃ᵃⁱ[ℝ] Y`. -/
theorem exists_affineIsometryEquiv_norm_sub_le_two_mul
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {d : ℝ} (hd : 0 ≤ d) {f : X → Y} (hf_surj : Function.Surjective f)
    (hf : ∀ x x', |dist (f x) (f x') - dist x x'| ≤ d) :
    ∃ U : X ≃ᵃⁱ[ℝ] Y, ∀ x, ‖f x - U x‖ ≤ 2 * d := by
  let g : X → Y := fun x ↦ f x - f 0
  have hg_surj : Function.Surjective g := fun y ↦ by
    obtain ⟨x, hx⟩ := hf_surj (y + f 0)
    exact ⟨x, by simp [g, hx]⟩
  have hg0 : g 0 = 0 := sub_self (f 0)
  have hg : ∀ x x', |dist (g x) (g x') - dist x x'| ≤ d := fun x x' ↦ by
    have hdist : dist (g x) (g x') = dist (f x) (f x') := by
      simp only [g, dist_eq_norm, sub_sub_sub_cancel_right]
    rw [hdist]
    exact hf x x'
  obtain ⟨U₀, hU₀⟩ := exists_linearIsometryEquiv_norm_sub_le_two_mul hd hg_surj hg0 hg
  let U : X ≃ᵃⁱ[ℝ] Y :=
    U₀.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ Y (f 0))
  refine ⟨U, fun x ↦ ?_⟩
  have heq : f x - U x = (f x - f 0) - U₀ x := by
    simp only [U, AffineIsometryEquiv.coe_trans, Function.comp_apply,
      LinearIsometryEquiv.coe_toAffineIsometryEquiv, AffineIsometryEquiv.coe_constVAdd,
      vadd_eq_add]
    abel
  rw [heq]
  exact hU₀ x

/-- **Bounded-distance refinement for `δ`-surjective `d`-isometries**: if `f : X → Y` is a
`d`-isometry between real normed spaces whose range is `δ`-dense in `Y`
(`Metric.hausdorffEDist (Set.range f) Set.univ < ENNReal.ofReal δ`), and `f` lies within some
uniform finite bound `C` of an affine isometry equivalence `U₀ : X ≃ᵃⁱ[ℝ] Y`, then translating the
linear part of `U₀` produces `U : X ≃ᵃⁱ[ℝ] Y` with `∀ x, ‖f x - U x‖ ≤ 2 * d + 2 * δ`. -/
theorem exists_affineIsometryEquiv_norm_sub_le_of_bounded
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {d δ : ℝ} (hd : 0 ≤ d) {f : X → Y}
    (hf : ∀ x x', |dist (f x) (f x') - dist x x'| ≤ d)
    (hδ : Metric.hausdorffEDist (Set.range f) Set.univ < ENNReal.ofReal δ)
    (hbdd : ∃ (U₀ : X ≃ᵃⁱ[ℝ] Y) (C : ℝ), ∀ x, ‖f x - U₀ x‖ ≤ C) :
    ∃ U : X ≃ᵃⁱ[ℝ] Y, ∀ x, ‖f x - U x‖ ≤ 2 * d + 2 * δ := by
  obtain ⟨U₀, C, hC⟩ := hbdd
  have hδ_pos : 0 < δ := ENNReal.ofReal_pos.mp (bot_le.trans_lt hδ)
  let L : X ≃ₗᵢ[ℝ] Y := U₀.linearIsometryEquiv
  let g : X → X := fun x ↦ L.symm (f x - f 0)
  have hg0 : g 0 = 0 := by simp [g]
  have hg : ∀ x x', |dist (g x) (g x') - dist x x'| ≤ d := fun x x' ↦ by
    have hdist : dist (g x) (g x') = dist (f x) (f x') := by
      simp only [g, dist_eq_norm, ← map_sub, L.symm.norm_map, sub_sub_sub_cancel_right]
    rw [hdist]
    exact hf x x'
  have hg_bdd : ∀ x, ‖g x - x‖ ≤ 2 * C := fun x ↦ by
    have hU₀_eq : ∀ z : X, U₀ z = L z + U₀ 0 := fun z ↦ by
      have h := U₀.map_vadd 0 z
      simpa [L, vadd_eq_add] using h
    have hx : ‖f x - f 0 - L x‖ ≤ 2 * C := by
      have heq : f x - f 0 - L x = (f x - U₀ x) - (f 0 - U₀ 0) := by
        rw [hU₀_eq x, hU₀_eq 0]; abel
      rw [heq]
      exact (norm_sub_le _ _).trans (by linarith [hC x, hC 0])
    calc
      ‖g x - x‖ = ‖L.symm (f x - f 0) - L.symm (L x)‖ := by rw [L.symm_apply_apply]
      _ = ‖L.symm (f x - f 0 - L x)‖ := by rw [← map_sub L.symm]
      _ = ‖f x - f 0 - L x‖ := L.symm.norm_map _
      _ ≤ 2 * C := hx
  have hg_surj : ∀ z : X, ∃ w : X, ‖z - g w‖ ≤ δ := fun z ↦ by
    have hcomm : Metric.hausdorffEDist Set.univ (Set.range f) < ENNReal.ofReal δ := by
      rw [Metric.hausdorffEDist_comm]; exact hδ
    obtain ⟨y, ⟨w, rfl⟩, hy⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt
      (Set.mem_univ (f 0 + L z)) hcomm
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hδ_pos] at hy
    refine ⟨w, ?_⟩
    have heq : L (z - g w) = (f 0 + L z) - f w := by
      simp only [g, map_sub, L.apply_symm_apply]
      abel
    rw [← L.norm_map, heq, ← dist_eq_norm]
    exact hy.le
  have hstep : ∀ x : X, ∀ {r : ℝ}, 1 ≤ r → ‖g x - r⁻¹ • g (r • x)‖ ≤ 2 * d + 2 * δ :=
    norm_sub_inv_smul_apply_smul_le hd hδ_pos.le hg0 hg hg_surj
  have hg_close : ∀ x : X, ‖g x - x‖ ≤ 2 * d + 2 * δ := fun x ↦ by
    have htend : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹ ^ n) • g (((2 : ℝ) ^ n) • x)) atTop (𝓝 x) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbound : ∀ n : ℕ, ‖((2 : ℝ)⁻¹ ^ n) • g (((2 : ℝ) ^ n) • x) - x‖ ≤
          (2 : ℝ)⁻¹ ^ n * (2 * C) := fun n ↦ by
        have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have heq : ((2 : ℝ)⁻¹ ^ n) • g (((2 : ℝ) ^ n) • x) - x =
            ((2 : ℝ)⁻¹ ^ n) • (g (((2 : ℝ) ^ n) • x) - ((2 : ℝ) ^ n) • x) := by
          rw [smul_sub, smul_smul, inv_pow, inv_mul_cancel₀ h2n_pos.ne', one_smul]
        rw [heq, norm_smul, Real.norm_of_nonneg (pow_nonneg (by positivity) n)]
        exact mul_le_mul_of_nonneg_left (hg_bdd _) (pow_nonneg (by positivity) n)
      have hnonneg : ∀ n : ℕ, 0 ≤ ‖((2 : ℝ)⁻¹ ^ n) • g (((2 : ℝ) ^ n) • x) - x‖ :=
        fun _ ↦ norm_nonneg _
      have hrhs : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n * (2 * C)) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
          (by norm_num) (by norm_num)).mul (tendsto_const_nhds (x := 2 * C))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs hnonneg hbound
    have htend_norm : Tendsto (fun n : ℕ ↦ ‖g x - ((2 : ℝ)⁻¹ ^ n) • g (((2 : ℝ) ^ n) • x)‖)
        atTop (𝓝 ‖g x - x‖) :=
      (tendsto_const_nhds.sub htend).norm
    refine le_of_tendsto htend_norm (Eventually.of_forall fun n ↦ ?_)
    simpa only [inv_pow] using hstep x (r := (2 : ℝ) ^ n) (two_pow_ge_one n)
  let U : X ≃ᵃⁱ[ℝ] Y :=
    L.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ Y (f 0))
  refine ⟨U, fun x ↦ ?_⟩
  have heq : f x - U x = L (g x - x) := by
    simp only [U, g, AffineIsometryEquiv.coe_trans, Function.comp_apply,
      LinearIsometryEquiv.coe_toAffineIsometryEquiv, AffineIsometryEquiv.coe_constVAdd,
      vadd_eq_add, map_sub, L.apply_symm_apply]
    abel
  rw [heq, L.norm_map]
  exact hg_close x

end OmladicSemrl

section Witnesses

/-- **Base-case Mazur–Ulam recovery**: setting `d = 0` in the Omladič–Šemrl theorem recovers
that every surjective exact isometry between real Banach spaces coincides with an affine isometry
equivalence. -/
theorem isometryEquiv_of_surjective_zero_approxIsometry
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : X → Y} (hf_surj : Function.Surjective f)
    (hf : ∀ x x', |dist (f x) (f x') - dist x x'| ≤ 0) :
    ∃ U : X ≃ᵃⁱ[ℝ] Y, ∀ x, f x = U x := by
  obtain ⟨U, hU⟩ := exists_affineIsometryEquiv_norm_sub_le_two_mul le_rfl hf_surj hf
  exact ⟨U, fun x ↦ sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hU x))⟩

private lemma sq_sqrt_sub_sqrt_le_abs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ |a - b| := by
  wlog hab : b ≤ a generalizing a b
  · have hba : a ≤ b := le_of_not_ge hab
    calc
      (Real.sqrt a - Real.sqrt b) ^ 2 = (Real.sqrt b - Real.sqrt a) ^ 2 := by ring
      _ ≤ |b - a| := this hb ha hba
      _ = |a - b| := abs_sub_comm b a
  have hsqrt : Real.sqrt b ≤ Real.sqrt a := Real.sqrt_le_sqrt hab
  calc
    (Real.sqrt a - Real.sqrt b) ^ 2 = (Real.sqrt a - Real.sqrt b) * (Real.sqrt a - Real.sqrt b) :=
      sq _
    _ ≤ (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) := by
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hsqrt)
      linarith [Real.sqrt_nonneg b]
    _ = Real.sqrt a ^ 2 - Real.sqrt b ^ 2 := by ring
    _ = a - b := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
    _ = |a - b| := (abs_of_nonneg (sub_nonneg.mpr hab)).symm

/-- **Non-surjective sharpness witness**: the map `f : ℝ → EuclideanSpace ℝ (Fin 2)` given by
`t ↦ !₂[t, Real.sqrt |t|]` is a `1`-isometry, yet there exists no affine map
`U : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)` at uniformly bounded distance from `f`. -/
theorem not_exists_affineMap_bounded_sub_sqrt_abs :
    let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[t, Real.sqrt |t|]
    (∀ s t : ℝ, |dist (f s) (f t) - dist s t| ≤ 1) ∧
      ¬ ∃ (U : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) (C : ℝ), ∀ t, ‖f t - U t‖ ≤ C := by
  intro f
  refine ⟨fun s t ↦ ?_, ?_⟩
  · have hdist_sq : dist (f s) (f t) ^ 2 = (s - t) ^ 2 + (Real.sqrt |s| - Real.sqrt |t|) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      simp [f, Real.dist_eq, sq_abs]
    have hlow : dist s t ≤ dist (f s) (f t) := by
      rw [Real.dist_eq, ← Real.sqrt_sq (abs_nonneg (s - t)),
        ← Real.sqrt_sq (dist_nonneg (x := f s) (y := f t))]
      refine Real.sqrt_le_sqrt ?_
      rw [hdist_sq, sq_abs]
      linarith [sq_nonneg (Real.sqrt |s| - Real.sqrt |t|)]
    have hhigh : dist (f s) (f t) ≤ dist s t + 1 := by
      rw [← Real.sqrt_sq (dist_nonneg (x := f s) (y := f t)),
        ← Real.sqrt_sq (x := dist s t + 1) (by linarith [dist_nonneg (x := s) (y := t)])]
      refine Real.sqrt_le_sqrt ?_
      have hsqrt_le : (Real.sqrt |s| - Real.sqrt |t|) ^ 2 ≤ |s - t| :=
        (sq_sqrt_sub_sqrt_le_abs (abs_nonneg s) (abs_nonneg t)).trans
          (abs_abs_sub_abs_le_abs_sub s t)
      rw [hdist_sq, Real.dist_eq, ← sq_abs (s - t)]
      nlinarith [abs_nonneg (s - t)]
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨U, C, hC⟩
    let a : ℝ := U.linear 1 1
    let b : ℝ := U 0 1
    have hU_coord : ∀ t : ℝ, U t 1 = a * t + b := fun t ↦ by
      have haff : U t = t • U.linear 1 + U 0 := by
        have h : U t = U.linear t + U 0 := by
          simpa [vadd_eq_add] using U.map_vadd 0 t
        have hlin : U.linear t = t • U.linear 1 := by
          simpa [smul_eq_mul] using U.linear.map_smul t (1 : ℝ)
        rw [h, hlin]
      rw [haff]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hcoord_le : ∀ t : ℝ, |Real.sqrt |t| - (a * t + b)| ≤ C := fun t ↦ by
      have h1 : ‖(f t - U t) 1‖ ≤ ‖f t - U t‖ := PiLp.norm_apply_le (f t - U t) 1
      have h2 : (f t - U t) 1 = Real.sqrt |t| - (a * t + b) := by
        simp [f, hU_coord t]
      rw [Real.norm_eq_abs, h2] at h1
      exact h1.trans (hC t)
    have ha_zero : a = 0 := by
      by_contra ha_ne
      let t : ℝ := (|C| + 1) / |a|
      have ht_pos : 0 < t := div_pos (by positivity) (abs_pos.mpr ha_ne)
      have hp := hcoord_le t
      have hm := hcoord_le (-t)
      rw [abs_neg] at hm
      have hdiff : 2 * |a| * t ≤ 2 * C := by
        have halg : 2 * |a| * t = |(a * t + b) - (a * (-t) + b)| := by
          have : (a * t + b) - (a * (-t) + b) = 2 * a * t := by ring
          rw [this, abs_mul, abs_mul, abs_of_pos (zero_lt_two (α := ℝ)), abs_of_pos ht_pos]
        have htri : |(a * t + b) - (a * (-t) + b)| ≤
            |Real.sqrt |t| - (a * t + b)| + |Real.sqrt |t| - (a * (-t) + b)| := by
          have : (a * t + b) - (a * (-t) + b) =
              (Real.sqrt |t| - (a * (-t) + b)) - (Real.sqrt |t| - (a * t + b)) := by ring
          rw [this]
          calc
            |(Real.sqrt |t| - (a * (-t) + b)) - (Real.sqrt |t| - (a * t + b))|
                ≤ |Real.sqrt |t| - (a * (-t) + b)| + |Real.sqrt |t| - (a * t + b)| :=
                  abs_sub _ _
            _ = |Real.sqrt |t| - (a * t + b)| + |Real.sqrt |t| - (a * (-t) + b)| := add_comm _ _
        linarith
      have hval : |a| * t = |C| + 1 := by
        simp only [t]
        field_simp [abs_ne_zero.mpr ha_ne]
      linarith [le_abs_self C]
    let t₀ : ℝ := (|b| + |C| + 1) ^ 2
    have hbd := hcoord_le t₀
    have hsqrt : Real.sqrt |t₀| = |b| + |C| + 1 := by
      rw [abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [ha_zero, zero_mul, zero_add, hsqrt] at hbd
    have hlower : |b| + |C| + 1 - b ≤ |(|b| + |C| + 1 - b)| := le_abs_self _
    linarith [le_abs_self b, le_abs_self C]

end Witnesses

end NormedSpace
