module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.WeylRegularity
public import TauCeti.Analysis.Complex.Wirtinger.LeviForm

import PaperLib.Analysis.SeveralComplexVariablesDbar.DomainMollifier

/-!
# Localized Friedrichs Mollifier Commutator Estimates and Smooth Convex Ramps

Provides the `C²` rapidly growing convex ramp sum `Complex.smoothRampSum` and the localized
Friedrichs–Hörmander weighted `L²` commutator inequality
`Complex.cutoff_friedrichs_weighted_l2_on_open` on arbitrary open subsets `Ω ⊆ ι → ℂ`.

## Main declarations

* `Complex.smoothRampSum`: `C²` nonnegative convex ramp sum dominating prescribed sequences in
  value and first derivative.
* `Complex.cutoff_friedrichs_weighted_l2_on_open`: localized weighted `L²` Friedrichs commutator
  estimate for `χ • g` with smooth cutoff `tsupport χ ⊆ Ω`.
-/

public section

open ComplexConjugate ContinuousLinearMap Filter Finset MeasureTheory Metric Set TauCeti
  TopologicalSpace
open scoped ContDiff ENNReal NNReal Pointwise Topology

namespace Complex

section SmoothRampSum

/-- The `C²` cubic ramp `t ↦ max(0, t)³`, vanishing for `t ≤ 0`. -/
@[expose] noncomputable def cubicRamp (t : ℝ) : ℝ := if t ≤ 0 then 0 else t ^ 3

private noncomputable def cubicRampDeriv (t : ℝ) : ℝ := if t ≤ 0 then 0 else 3 * t ^ 2

private noncomputable def cubicRampDeriv2 (t : ℝ) : ℝ := if t ≤ 0 then 0 else 6 * t

private lemma cubicRamp_nonneg (t : ℝ) : 0 ≤ cubicRamp t := by
  dsimp only [cubicRamp]; split_ifs with h <;> [exact le_rfl; exact pow_nonneg (le_of_not_ge h) 3]

private lemma cubicRampDeriv_nonneg (t : ℝ) : 0 ≤ cubicRampDeriv t := by
  dsimp only [cubicRampDeriv]; split_ifs with h <;> [exact le_rfl; positivity]

private lemma cubicRampDeriv2_nonneg (t : ℝ) : 0 ≤ cubicRampDeriv2 t := by
  dsimp only [cubicRampDeriv2]; split_ifs with h <;> [exact le_rfl; linarith [not_le.mp h]]

private lemma hasDerivAt_cubicRamp (t : ℝ) : HasDerivAt cubicRamp (cubicRampDeriv t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : cubicRamp =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.mem_of_superset (isOpen_Iio.mem_nhds ht) fun x (hx : x < 0) ↦ by
        simp [cubicRamp, hx.le]
    simpa [cubicRampDeriv, ht.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · simp only [cubicRampDeriv, le_rfl, ↓reduceIte]; rw [hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (a := fun x : ℝ ↦ x ^ 2) (fun x ↦ ?_)
      (by simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    simp only [zero_add, cubicRamp, le_rfl, ↓reduceIte, sub_zero, smul_eq_mul, Real.norm_eq_abs]
    split_ifs with hx
    · simp [sq_nonneg]
    · have hxpos : 0 < x := not_le.mp hx
      rw [abs_of_pos (by positivity), show x⁻¹ * x ^ 3 = x ^ 2 by field_simp [hxpos.ne']]
  · have hev : cubicRamp =ᶠ[𝓝 t] fun x ↦ x ^ 3 :=
      Filter.mem_of_superset (isOpen_Ioi.mem_nhds ht) fun x (hx : 0 < x) ↦ by
        simp [cubicRamp, not_le.mpr hx]
    simpa [cubicRampDeriv, not_le.mpr ht, mul_comm] using
      (hasDerivAt_pow 3 t).congr_of_eventuallyEq hev

private lemma hasDerivAt_cubicRampDeriv (t : ℝ) :
    HasDerivAt cubicRampDeriv (cubicRampDeriv2 t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : cubicRampDeriv =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.mem_of_superset (isOpen_Iio.mem_nhds ht) fun x (hx : x < 0) ↦ by
        simp [cubicRampDeriv, hx.le]
    simpa [cubicRampDeriv2, ht.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · simp only [cubicRampDeriv2, le_rfl, ↓reduceIte]; rw [hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (a := fun x : ℝ ↦ 3 * |x|) (fun x ↦ ?_) (by
      simpa using ((by fun_prop : Continuous fun x : ℝ ↦ 3 * |x|).tendsto 0).mono_left
        nhdsWithin_le_nhds)
    simp only [zero_add, cubicRampDeriv, le_rfl, ↓reduceIte, sub_zero, smul_eq_mul,
      Real.norm_eq_abs]
    split_ifs with hx
    · simp [abs_nonneg]
    · have hxpos : 0 < x := not_le.mp hx
      rw [abs_of_pos (by positivity), abs_of_pos hxpos,
        show x⁻¹ * (3 * x ^ 2) = 3 * x by field_simp [hxpos.ne']]
  · have hev : cubicRampDeriv =ᶠ[𝓝 t] fun x ↦ 3 * x ^ 2 :=
      Filter.mem_of_superset (isOpen_Ioi.mem_nhds ht) fun x (hx : 0 < x) ↦ by
        simp [cubicRampDeriv, not_le.mpr hx]
    have h : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2) (6 * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (3 : ℝ) using 1; ring
    simpa [cubicRampDeriv2, not_le.mpr ht] using h.congr_of_eventuallyEq hev

private lemma contDiff_cubicRamp : ContDiff ℝ 2 cubicRamp := by
  have hcont2 : Continuous cubicRampDeriv2 := by
    rw [show cubicRampDeriv2 = fun t : ℝ ↦ 6 * max 0 t by
      ext t; dsimp only [cubicRampDeriv2]; split_ifs with h
      · simp [max_eq_left h]
      · simp [max_eq_right (le_of_not_ge h)]]; fun_prop
  have h1 : ContDiff ℝ 1 cubicRampDeriv :=
    contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_cubicRampDeriv t).differentiableAt,
      by rw [show deriv cubicRampDeriv = cubicRampDeriv2 from
        funext fun t ↦ (hasDerivAt_cubicRampDeriv t).deriv]; exact hcont2⟩
  refine (contDiff_succ_iff_deriv (n := (1 : ℕ))).mpr
    ⟨fun t ↦ (hasDerivAt_cubicRamp t).differentiableAt, by simp, ?_⟩
  rwa [show deriv cubicRamp = cubicRampDeriv from funext fun t ↦ (hasDerivAt_cubicRamp t).deriv]

/-- Rapidly growing `C²` convex ramp sum `∑' k, a k * cubicRamp (t + 1 - k)`. -/
@[expose] noncomputable def smoothRampSum (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, a k * cubicRamp (t + 1 - k)

theorem smoothRampSum_eq_finset_sum (a : ℕ → ℝ) {N : ℕ} {t : ℝ} (ht : t + 1 < N) :
    smoothRampSum a t = ∑ k ∈ Finset.range N, a k * cubicRamp (t + 1 - k) := by
  dsimp only [smoothRampSum]
  refine tsum_eq_sum fun k hk ↦ ?_
  have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (not_lt.mp (Finset.mem_range.not.mp hk))
  simp [cubicRamp, show t + 1 - k ≤ 0 by linarith]

theorem contDiff_smoothRampSum (a : ℕ → ℝ) : ContDiff ℝ 2 (smoothRampSum a) := by
  refine contDiff_iff_contDiffAt.mpr fun t ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (t + 1)
  have hev : smoothRampSum a =ᶠ[𝓝 t]
      fun x ↦ ∑ k ∈ Finset.range N, a k * cubicRamp (x + 1 - k) :=
    Filter.mem_of_superset ((isOpen_Iio.preimage (continuous_id.add continuous_const)).mem_nhds hN)
      fun x hx ↦ smoothRampSum_eq_finset_sum a hx
  exact (ContDiff.sum fun k _ ↦
    contDiff_const.mul (contDiff_cubicRamp.comp
      ((contDiff_id.add contDiff_const).sub contDiff_const))).contDiffAt.congr_of_eventuallyEq hev

theorem smoothRampSum_nonneg {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (t : ℝ) :
    0 ≤ smoothRampSum a t := by
  obtain ⟨N, hN⟩ := exists_nat_gt (t + 1)
  rw [smoothRampSum_eq_finset_sum a hN]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha k) (cubicRamp_nonneg _)

theorem le_smoothRampSum_of_ge {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) {k : ℕ} {t : ℝ}
    (ht : (k : ℝ) ≤ t) : a k ≤ smoothRampSum a t := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (t + 1) ((k : ℝ) + 1))
  have hN1 : t + 1 < (N : ℝ) := (le_max_left _ _).trans_lt hN
  have hkN : k < N := by
    have : (k : ℝ) < (N : ℝ) := by linarith [le_max_right (t + 1) ((k : ℝ) + 1)]
    exact_mod_cast this
  rw [smoothRampSum_eq_finset_sum a hN1]
  have hterm : a k ≤ a k * cubicRamp (t + 1 - k) := by
    have hge1 : 1 ≤ t + 1 - (k : ℝ) := by linarith
    have hpos : ¬ (t + 1 - (k : ℝ) ≤ 0) := by linarith
    have hpow : 1 ≤ (t + 1 - (k : ℝ)) ^ 3 := one_le_pow₀ hge1
    simpa [cubicRamp, hpos] using mul_le_mul_of_nonneg_left hpow (ha k)
  exact hterm.trans (Finset.single_le_sum (f := fun j ↦ a j * cubicRamp (t + 1 - j))
    (fun j _ ↦ mul_nonneg (ha j) (cubicRamp_nonneg _)) (Finset.mem_range.mpr hkN))

private lemma hasDerivAt_smoothRampSum (a : ℕ → ℝ) {N : ℕ} {t : ℝ} (ht : t + 1 < N) :
    HasDerivAt (smoothRampSum a)
      (∑ k ∈ Finset.range N, a k * cubicRampDeriv (t + 1 - k)) t := by
  have hev : smoothRampSum a =ᶠ[𝓝 t]
      fun x ↦ ∑ k ∈ Finset.range N, a k * cubicRamp (x + 1 - k) :=
    Filter.mem_of_superset ((isOpen_Iio.preimage (continuous_id.add continuous_const)).mem_nhds ht)
      fun x hx ↦ smoothRampSum_eq_finset_sum a hx
  refine (HasDerivAt.fun_sum fun k _ ↦ ?_).congr_of_eventuallyEq hev
  have hlin : HasDerivAt (fun x : ℝ ↦ x + 1 - (k : ℝ)) 1 t := by
    simpa using ((hasDerivAt_id t).add_const (1 : ℝ)).sub_const (k : ℝ)
  simpa using ((hasDerivAt_cubicRamp (t + 1 - k)).comp t hlin).const_mul (a k)

theorem deriv_smoothRampSum_nonneg {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (t : ℝ) :
    0 ≤ deriv (smoothRampSum a) t := by
  obtain ⟨N, hN⟩ := exists_nat_gt (t + 1)
  rw [(hasDerivAt_smoothRampSum a hN).deriv]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha k) (cubicRampDeriv_nonneg _)

theorem le_deriv_smoothRampSum_of_ge {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) {k : ℕ} {t : ℝ}
    (ht : (k : ℝ) ≤ t) : a k ≤ deriv (smoothRampSum a) t := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (t + 1) ((k : ℝ) + 1))
  have hN1 : t + 1 < (N : ℝ) := (le_max_left _ _).trans_lt hN
  have hkN : k < N := by
    have : (k : ℝ) < (N : ℝ) := by linarith [le_max_right (t + 1) ((k : ℝ) + 1)]
    exact_mod_cast this
  rw [(hasDerivAt_smoothRampSum a hN1).deriv]
  have hterm : a k ≤ a k * cubicRampDeriv (t + 1 - k) := by
    have hge1 : 1 ≤ t + 1 - (k : ℝ) := by linarith
    have hpos : ¬ (t + 1 - (k : ℝ) ≤ 0) := by linarith
    have hpow : 1 ≤ 3 * (t + 1 - (k : ℝ)) ^ 2 := by nlinarith
    simpa [cubicRampDeriv, hpos] using mul_le_mul_of_nonneg_left hpow (ha k)
  exact hterm.trans (Finset.single_le_sum (f := fun j ↦ a j * cubicRampDeriv (t + 1 - j))
    (fun j _ ↦ mul_nonneg (ha j) (cubicRampDeriv_nonneg _)) (Finset.mem_range.mpr hkN))

theorem iteratedDeriv_two_smoothRampSum_nonneg {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (t : ℝ) :
    0 ≤ iteratedDeriv 2 (smoothRampSum a) t := by
  obtain ⟨N, hN⟩ := exists_nat_gt (t + 1)
  have hev : deriv (smoothRampSum a) =ᶠ[𝓝 t]
      fun x ↦ ∑ k ∈ Finset.range N, a k * cubicRampDeriv (x + 1 - k) :=
    Filter.mem_of_superset ((isOpen_Iio.preimage (continuous_id.add continuous_const)).mem_nhds hN)
      fun x hx ↦ (hasDerivAt_smoothRampSum a hx).deriv
  have hd2 : HasDerivAt (deriv (smoothRampSum a))
      (∑ k ∈ Finset.range N, a k * cubicRampDeriv2 (t + 1 - k)) t := by
    refine (HasDerivAt.fun_sum fun k _ ↦ ?_).congr_of_eventuallyEq hev
    have hlin : HasDerivAt (fun x : ℝ ↦ x + 1 - (k : ℝ)) 1 t := by
      simpa using ((hasDerivAt_id t).add_const (1 : ℝ)).sub_const (k : ℝ)
    simpa using ((hasDerivAt_cubicRampDeriv (t + 1 - k)).comp t hlin).const_mul (a k)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd2.deriv]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha k) (cubicRampDeriv2_nonneg _)

end SmoothRampSum

section LocalizedFriedrichs

variable {ι : Type*} [Fintype ι]
  [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)] {μ : Measure (ι → ℂ)}
  [μ.IsAddHaarMeasure] [DecidableEq ι]

/-- **Localized cutoff Friedrichs–Hörmander weighted `L²` commutator inequality on open `Ω`.**
For any smooth compactly supported cutoff `χ` with `tsupport χ ⊆ Ω`, multiplying a locally `L²`
distributionally `∂̄`-closed `(0, 1)`-form `g` with weak `ϑ_φ`-divergence `θ` by `χ` satisfies the
Hörmander–Friedrichs commutator estimate on `Ω`. -/
theorem cutoff_friedrichs_weighted_l2_on_open
    {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω)
    {φ c : (ι → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω) (hc : ContinuousOn c Ω)
    (hc_pos : ∀ z ∈ Ω, 0 < c z)
    (hlevi : ∀ z ∈ Ω, ∀ v : ι → ℂ, c z * ∑ j : ι, ‖v j‖ ^ 2 ≤ (TauCeti.leviForm φ z v v).re)
    {g : ι → (ι → ℂ) → ℂ} {θ : (ι → ℂ) → ℂ}
    (hg_l2_cpt : ∀ K, IsCompact K → K ⊆ Ω → ∀ j, MemLp (g j) 2 (μ.restrict K))
    (hθ_l2_cpt : ∀ K, IsCompact K → K ⊆ Ω → MemLp θ 2 (μ.restrict K))
    (hg_closed : IsWeakDelBarClosedOn μ Ω g)
    (hg_div : ∀ w : (ι → ℂ) → ℂ, ContDiff ℝ 2 w → HasCompactSupport w → tsupport w ⊆ Ω →
      ∑ j : ι, ∫ z, conj (conjWirtingerDeriv w z (Pi.single j 1)) * g j z * Real.exp (-φ z) ∂μ =
        ∫ z, conj (w z) * θ z * Real.exp (-φ z) ∂μ)
    {χ : (ι → ℂ) → ℝ} (hχ_sm : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    (hχ_supp : tsupport χ ⊆ Ω) :
    IntegrableOn (fun z ↦ c z * (∑ j : ι, ‖χ z • g j z‖ ^ 2) * Real.exp (-φ z)) Ω μ ∧
      ∫ z in Ω, c z * (∑ j : ι, ‖χ z • g j z‖ ^ 2) * Real.exp (-φ z) ∂μ ≤
        (2 : ℝ)⁻¹ * ∑ j : ι, ∑ k : ι,
            ∫ z in Ω, ‖conjWirtingerDeriv (fun t ↦ (χ t : ℂ)) z (Pi.single j 1) * g k z -
                conjWirtingerDeriv (fun t ↦ (χ t : ℂ)) z (Pi.single k 1) * g j z‖ ^ 2 *
              Real.exp (-φ z) ∂μ +
          ∫ z in Ω, ‖(χ z : ℂ) * θ z -
              ∑ j : ι, wirtingerDeriv (fun t ↦ (χ t : ℂ)) z (Pi.single j 1) * g j z‖ ^ 2 *
            Real.exp (-φ z) ∂μ := by
  have hχθ_mem : MemLp (fun z ↦ (χ z : ℂ) * θ z) 2 μ :=
    (memLp_mul_compact_of_memLp_restrict hχ_cpt (hθ_l2_cpt (tsupport χ) hχ_cpt hχ_supp)
      (ofRealCLM.contDiff.comp hχ_sm).continuous
      fun _ hz ↦ by simp [image_eq_zero_of_notMem_tsupport hz]).1
  refine cutoff_friedrichs_weighted_l2_estimate_on_local hΩ hφ hc hc_pos hlevi hχ_sm hχ_cpt
    hχ_supp (hg_l2_cpt (tsupport χ) hχ_cpt hχ_supp) hg_closed hχθ_mem fun w hw hwc hwΩ ↦ ?_
  have hLHS :
      ∑ j : ι, ∫ z in Ω, conj (conjWirtingerDeriv w z (Pi.single j 1)) * g j z *
          Real.exp (-φ z) ∂μ =
        ∑ j : ι, ∫ z, conj (conjWirtingerDeriv w z (Pi.single j 1)) * g j z *
          Real.exp (-φ z) ∂μ :=
    Finset.sum_congr rfl fun j _ ↦ setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      have h0 : conjWirtingerDeriv w z (Pi.single j 1) = 0 := by
        rw [(notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (hwΩ hm)).conjWirtingerDeriv_eq,
          conjWirtingerDeriv_apply]
        simp
      simp [h0]
  have hRHS :
      ∫ z in Ω, conj (w z) * θ z * Real.exp (-φ z) ∂μ =
        ∫ z, conj (w z) * θ z * Real.exp (-φ z) ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hwΩ hm)]
  rw [hLHS, hRHS]
  exact hg_div w hw hwc hwΩ

end LocalizedFriedrichs

end Complex
