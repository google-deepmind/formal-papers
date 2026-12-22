module

public import PaperLib.Algebra.ContinuedFractions.BandDimension

import PaperLib.Algebra.ContinuedFractions.Luczak

/-!
# Łuczak's Super-Exponential Continued-Fraction Hausdorff Dimension Theorem

Proves Łuczak's theorem (1997) on the Hausdorff dimension of continued-fraction partial quotients
with super-exponential growth: for any real `b > 1` and `c > 1`, both the limsup set
`GenContFract.superExpSingleSet b c = {x ∈ [0, 1) | ∃ᶠ n, a_n(x) ≥ c ^ (b ^ n)}` and the
everywhere set
`GenContFract.allSuperExpSingleSet b c = {x ∈ [0, 1) | ∀ n ≥ 1, a_n(x) ≥ c ^ (b ^ n)}`
have Hausdorff dimension `ENNReal.ofReal (1 / (b + 1))`.

## Main declarations

- `GenContFract.dimH_allSuperExpSingleSet`:
  `dimH (allSuperExpSingleSet b c) = ENNReal.ofReal (1 / (b + 1))` for `1 < b` and `1 < c`.
- `GenContFract.dimH_superExpSingleSet`:
  `dimH (superExpSingleSet b c) = ENNReal.ofReal (1 / (b + 1))` for `1 < b` and `1 < c`.
- `GenContFract.dimH_superExpSingleSet_eq_dimH_allSuperExpSingleSet`:
  equality of Hausdorff dimensions `dimH (superExpSingleSet b c) = dimH (allSuperExpSingleSet b c)`.
- `GenContFract.dimH_superExpSingleSet_two_exp` and `GenContFract.dimH_cfBandSet_linear`:
  concrete non-vacuous evaluation witnesses for Łuczak's theorem (`b = 2, c = 2`, dimension `1 / 3`)
  and the Fan–Liao–Wang–Wu band theorem (`s n = n + 3, N = 2`, dimension `1 / 2`), plus
  sharpness witnesses at boundary `c = 1` and `N = 1`.

## References

* Mumtaz Hussain, Bixuan Li, Nikita Shulga, *A Hausdorff dimension analysis of sets with the
  product of consecutive vs single partial quotients in continued fractions*, arXiv:2208.09091
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace GenContFract

/-! ### Łuczak's Super-Exponential Hausdorff Dimension Theorem -/

section LuczakDimension

private lemma cfBandSet_subset_allSuperExpSingleSet {b c : ℝ} (hb : 1 < b) (hc : 1 < c) :
    ∃ (s : ℕ → ℕ), (∀ n, 1 ≤ n → 3 ≤ s n) ∧ Tendsto s atTop atTop ∧
      (∀ n, 1 ≤ n → c ^ (b ^ n) ≤ (s n : ℝ)) ∧
      (∀ n, 1 ≤ n → (s n : ℝ) ≤ max 3 (c ^ (b ^ n)) + 1) ∧
      cfBandSet s 2 ⊆ allSuperExpSingleSet b c := by
  let s : ℕ → ℕ := fun n ↦ max 3 ⌈c ^ (b ^ n)⌉₊
  have hs3 : ∀ n, 1 ≤ n → 3 ≤ s n := fun n _ ↦ le_max_left 3 _
  have hc_pos : 0 < c := zero_lt_one.trans hc
  have hpow_top : Tendsto (fun n : ℕ ↦ c ^ (b ^ n)) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one c hc).comp (tendsto_pow_atTop_atTop_of_one_lt hb)
  have hs_top : Tendsto s atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp hpow_top (M : ℝ)
    refine ⟨K, fun n hn ↦ le_trans ?_ (le_max_right 3 _)⟩
    by_contra hlt; push Not at hlt
    have h1 : (⌈c ^ (b ^ n)⌉₊ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hlt
    linarith [Nat.le_ceil (c ^ (b ^ n)), hK n hn]
  have hge : ∀ n, 1 ≤ n → c ^ (b ^ n) ≤ (s n : ℝ) := fun n _ ↦
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 3 ⌈c ^ (b ^ n)⌉₊)
  have hle : ∀ n, 1 ≤ n → (s n : ℝ) ≤ max 3 (c ^ (b ^ n)) + 1 := fun n _ ↦ by
    have h1 : (⌈c ^ (b ^ n)⌉₊ : ℝ) < c ^ (b ^ n) + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_pos_of_pos hc_pos _).le
    rcases le_total 3 ⌈c ^ (b ^ n)⌉₊ with hmax | hmax
    · rw [show s n = ⌈c ^ (b ^ n)⌉₊ from max_eq_right hmax]
      linarith [le_max_right (3 : ℝ) (c ^ (b ^ n))]
    · rw [show s n = 3 from max_eq_left hmax]; push_cast
      linarith [le_max_left (3 : ℝ) (c ^ (b ^ n))]
  exact ⟨s, hs3, hs_top, hge, hle, fun x hx ↦ ⟨hx.1, fun n hn ↦ (hge n hn).trans (hx.2 n hn).1⟩⟩

private lemma sum_Icc_one_pow_eq {b : ℝ} (hb : 1 < b) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, b ^ k = (b ^ (n + 1) - b) / (b - 1) := by
  have hb1_pos : 0 < b - 1 := sub_pos.mpr hb
  have heq : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hg := geom_sum_eq hb.ne' (n + 1)
  rw [heq, Finset.sum_insert (by simp), pow_zero] at hg
  have hsolve : ∑ k ∈ Finset.Icc 1 n, b ^ k = (b ^ (n + 1) - 1) / (b - 1) - 1 := by linarith
  rw [hsolve]; field_simp [hb1_pos.ne']; ring

private lemma tendsto_sum_geom_div_pow {b : ℝ} (hb : 1 < b) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, b ^ k) / b ^ (n + 1))
      atTop (𝓝 (1 / (b - 1))) := by
  have hb1_pos : 0 < b - 1 := sub_pos.mpr hb
  have hform : ∀ n : ℕ, (∑ k ∈ Finset.Icc 1 n, b ^ k) / b ^ (n + 1) =
      1 / (b - 1) - (b / (b - 1)) * (b ^ (n + 1))⁻¹ := fun n ↦ by
    rw [sum_Icc_one_pow_eq hb n]
    have hpow_ne : b ^ (n + 1) ≠ 0 := (pow_pos (zero_lt_one.trans hb) (n + 1)).ne'
    field_simp [hb1_pos.ne', hpow_ne]
  simp_rw [hform]
  have hinv_zero : Tendsto (fun n : ℕ ↦ (b ^ (n + 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop_atTop_of_one_lt hb).comp (tendsto_add_atTop_nat 1))
  simpa using tendsto_const_nhds.sub (hinv_zero.const_mul (b / (b - 1)))

private lemma tendsto_rpow_n_div_pow {b : ℝ} (hb : 1 < b) (p : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p / b ^ n) atTop (𝓝 0) := by
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have h_iso := (isLittleO_exp_mul_rpow_of_lt p (Real.log_pos hb)).comp_tendsto
    tendsto_natCast_atTop_atTop
  refine h_iso.tendsto_div_nhds_zero.congr' ?_
  filter_upwards with n
  simp only [Function.comp_def, zero_mul, Real.exp_zero, one_mul,
    ← Real.rpow_natCast b n, Real.rpow_def_of_pos hb_pos, mul_comm (Real.log b)]

private lemma tendsto_cfBandRatio_of_superExp {b c : ℝ} (hb : 1 < b) (hc : 1 < c)
    {s : ℕ → ℕ} (hs3 : ∀ n, 1 ≤ n → 3 ≤ s n)
    (hge : ∀ n, 1 ≤ n → c ^ (b ^ n) ≤ (s n : ℝ))
    (hle : ∀ n, 1 ≤ n → (s n : ℝ) ≤ max 3 (c ^ (b ^ n)) + 1) :
    Tendsto (cfBandRatio s) atTop (𝓝 (1 / (b + 1))) := by
  have hc_pos : 0 < c := zero_lt_one.trans hc
  have hlogc_pos : 0 < Real.log c := Real.log_pos hc
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hb1_pos : 0 < b - 1 := sub_pos.mpr hb
  let sumGeom : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, b ^ k
  have hpow_top : Tendsto (fun n : ℕ ↦ c ^ (b ^ n)) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one c hc).comp (tendsto_pow_atTop_atTop_of_one_lt hb)
  have hev_ge3 : ∀ᶠ n in atTop, (3 : ℝ) ≤ c ^ (b ^ n) :=
    hpow_top.eventually (eventually_ge_atTop (3 : ℝ))
  have hlog_bounds : ∀ᶠ n : ℕ in atTop,
      b ^ n * Real.log c ≤ Real.log (s n : ℝ) ∧
        Real.log (s n : ℝ) ≤ b ^ n * Real.log c + Real.log 2 := by
    filter_upwards [hev_ge3, eventually_ge_atTop 1] with n h3 hn
    have hs_pos : (0 : ℝ) < s n := by exact_mod_cast lt_of_lt_of_le (by omega) (hs3 n hn)
    have hpow_pos : 0 < c ^ (b ^ n) := Real.rpow_pos_of_pos hc_pos _
    have hlo : b ^ n * Real.log c ≤ Real.log (s n : ℝ) := by
      have := Real.log_le_log hpow_pos (hge n hn)
      rwa [Real.log_rpow hc_pos] at this
    have hhi_val : (s n : ℝ) ≤ 2 * c ^ (b ^ n) := by
      have hmax : max 3 (c ^ (b ^ n)) = c ^ (b ^ n) := max_eq_right h3
      have hle' := hle n hn
      rw [hmax] at hle'
      linarith
    have hhi : Real.log (s n : ℝ) ≤ b ^ n * Real.log c + Real.log 2 := by
      have := Real.log_le_log hs_pos hhi_val
      rw [Real.log_mul two_pos.ne' hpow_pos.ne', Real.log_rpow hc_pos, add_comm] at this
      exact this
    exact ⟨hlo, hhi⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hlog_bounds
  have hprod_eq : ∀ n : ℕ, Real.log (∏ k ∈ Finset.Icc 1 n, (s k : ℝ)) =
      ∑ k ∈ Finset.Icc 1 n, Real.log (s k : ℝ) := fun n ↦
    Real.log_prod fun k hk ↦ by
      exact_mod_cast (lt_of_lt_of_le (by omega) (hs3 k (Finset.mem_Icc.mp hk).1)).ne'
  let C₀ : ℝ := ∑ k ∈ Finset.Icc 1 N₀, |Real.log (s k : ℝ) - b ^ k * Real.log c|
  have hdiff_sum : ∀ n : ℕ,
      |Real.log (∏ k ∈ Finset.Icc 1 n, (s k : ℝ)) - sumGeom n * Real.log c| ≤
        C₀ + (n : ℝ) * Real.log 2 := by
    intro n
    rw [hprod_eq n]
    have hsub : ∑ k ∈ Finset.Icc 1 n, Real.log (s k : ℝ) - sumGeom n * Real.log c =
        ∑ k ∈ Finset.Icc 1 n, (Real.log (s k : ℝ) - b ^ k * Real.log c) := by
      dsimp only [sumGeom]
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    rw [hsub]
    calc |∑ k ∈ Finset.Icc 1 n, (Real.log (s k : ℝ) - b ^ k * Real.log c)|
        ≤ ∑ k ∈ Finset.Icc 1 n, |Real.log (s k : ℝ) - b ^ k * Real.log c| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 N₀, |Real.log (s k : ℝ) - b ^ k * Real.log c| +
            ∑ k ∈ Finset.Icc 1 n, Real.log 2 := by
          have hsplit : Finset.Icc 1 n ⊆ Finset.Icc 1 N₀ ∪ (Finset.Icc 1 n \ Finset.Icc 1 N₀) :=
            fun k hk ↦ by by_cases hmem : k ∈ Finset.Icc 1 N₀ <;> simp [hk, hmem]
          calc ∑ k ∈ Finset.Icc 1 n, |Real.log (s k : ℝ) - b ^ k * Real.log c|
              ≤ ∑ k ∈ Finset.Icc 1 N₀ ∪ (Finset.Icc 1 n \ Finset.Icc 1 N₀),
                  |Real.log (s k : ℝ) - b ^ k * Real.log c| :=
                Finset.sum_le_sum_of_subset_of_nonneg hsplit (fun _ _ _ ↦ abs_nonneg _)
            _ = ∑ k ∈ Finset.Icc 1 N₀, |Real.log (s k : ℝ) - b ^ k * Real.log c| +
                  ∑ k ∈ Finset.Icc 1 n \ Finset.Icc 1 N₀,
                    |Real.log (s k : ℝ) - b ^ k * Real.log c| :=
                Finset.sum_union disjoint_sdiff_self_right
            _ ≤ C₀ + ∑ k ∈ Finset.Icc 1 n, Real.log 2 := by
                refine add_le_add le_rfl ?_
                calc ∑ k ∈ Finset.Icc 1 n \ Finset.Icc 1 N₀,
                      |Real.log (s k : ℝ) - b ^ k * Real.log c|
                    ≤ ∑ _k ∈ Finset.Icc 1 n \ Finset.Icc 1 N₀, Real.log 2 := by
                      refine Finset.sum_le_sum fun k hk ↦ ?_
                      rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hk
                      have ⟨h1, h2⟩ := hN₀ k (by omega)
                      exact abs_le.mpr ⟨by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)],
                        by linarith⟩
                  _ ≤ ∑ _k ∈ Finset.Icc 1 n, Real.log 2 :=
                      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
                        fun _ _ _ ↦ Real.log_nonneg (by norm_num)
      _ = C₀ + (n : ℝ) * Real.log 2 := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hnum_tend : Tendsto (fun n : ℕ ↦
      Real.log (∏ k ∈ Finset.Icc 1 n, (s k : ℝ)) / (b ^ (n + 1) * Real.log c))
      atTop (𝓝 (1 / (b - 1))) := by
    have hgeom := tendsto_sum_geom_div_pow hb
    have herr_zero : Tendsto (fun n : ℕ ↦
        (C₀ + (n : ℝ) * Real.log 2) / (b ^ (n + 1) * Real.log c)) atTop (𝓝 0) := by
      have h_n_div : Tendsto (fun n : ℕ ↦ (n : ℝ) / b ^ (n + 1)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / b ^ (n + 1)) atTop (𝓝 0) := by
          simpa only [Function.comp_def, Real.rpow_one] using
            (tendsto_rpow_n_div_pow hb 1).comp (tendsto_add_atTop_nat 1)
        exact squeeze_zero (fun _ ↦ by positivity)
          (fun n ↦ div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ n) (by positivity)) h1
      have h_pow_inv : Tendsto (fun n : ℕ ↦ (b ^ (n + 1))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_pow_atTop_atTop_of_one_lt hb).comp (tendsto_add_atTop_nat 1))
      have h_comb : Tendsto (fun n : ℕ ↦
          (C₀ / Real.log c) * (b ^ (n + 1))⁻¹ +
            (Real.log 2 / Real.log c) * ((n : ℝ) / b ^ (n + 1))) atTop (𝓝 0) := by
        simpa only [mul_zero, add_zero] using
          (h_pow_inv.const_mul (C₀ / Real.log c)).add (h_n_div.const_mul (Real.log 2 / Real.log c))
      refine h_comb.congr' (Eventually.of_forall fun n ↦ ?_)
      have hbn : b ^ (n + 1) ≠ 0 := (pow_pos hb_pos _).ne'
      field_simp [hbn, hlogc_pos.ne']
    have h_abs_zero : Tendsto (fun n : ℕ ↦
        |Real.log (∏ k ∈ Finset.Icc 1 n, (s k : ℝ)) / (b ^ (n + 1) * Real.log c) -
          sumGeom n / b ^ (n + 1)|) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) herr_zero
      have hden_pos : 0 < b ^ (n + 1) * Real.log c := mul_pos (pow_pos hb_pos _) hlogc_pos
      have heq : Real.log (∏ k ∈ Finset.Icc 1 n, (s k : ℝ)) / (b ^ (n + 1) * Real.log c) -
          sumGeom n / b ^ (n + 1) =
          (Real.log (∏ k ∈ Finset.Icc 1 n, (s k : ℝ)) - sumGeom n * Real.log c) /
            (b ^ (n + 1) * Real.log c) := by field_simp [hden_pos.ne']
      rw [heq, abs_div, abs_of_pos hden_pos]
      exact div_le_div_of_nonneg_right (hdiff_sum n) hden_pos.le
    have h_sub_zero : Tendsto (fun n : ℕ ↦
        Real.log (∏ k ∈ Finset.Icc 1 n, (s k : ℝ)) / (b ^ (n + 1) * Real.log c) -
          sumGeom n / b ^ (n + 1)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]; simpa only [Real.norm_eq_abs] using h_abs_zero
    simpa only [zero_add] using (h_sub_zero.add hgeom).congr fun n ↦ by dsimp only [sumGeom]; ring
  have hsk1_tend : Tendsto (fun n : ℕ ↦
      Real.log (s (n + 1) : ℝ) / (b ^ (n + 1) * Real.log c)) atTop (𝓝 1) := by
    have h_abs : Tendsto (fun n : ℕ ↦
        |Real.log (s (n + 1) : ℝ) / (b ^ (n + 1) * Real.log c) - 1|) atTop (𝓝 0) := by
      have h_pow_inv : Tendsto (fun n : ℕ ↦
          Real.log 2 / (b ^ (n + 1) * Real.log c)) atTop (𝓝 0) := by
        have hpow_top : Tendsto (fun n : ℕ ↦ b ^ (n + 1)) atTop atTop :=
          (tendsto_pow_atTop_atTop_of_one_lt hb).comp (tendsto_add_atTop_nat 1)
        have hinv : Tendsto (fun n : ℕ ↦ (Real.log 2 / Real.log c) * (b ^ (n + 1))⁻¹)
            atTop (𝓝 0) :=
          (tendsto_inv_atTop_zero.comp hpow_top).const_mul (Real.log 2 / Real.log c) |>.trans_eq
            (by rw [mul_zero])
        refine hinv.congr fun n ↦ ?_
        have hbn : b ^ (n + 1) ≠ 0 := (pow_pos hb_pos _).ne'
        field_simp [hbn, hlogc_pos.ne']
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ h_pow_inv
      filter_upwards [eventually_ge_atTop N₀] with n hn
      have ⟨h1, h2⟩ := hN₀ (n + 1) (by omega)
      have hden_pos : 0 < b ^ (n + 1) * Real.log c := mul_pos (pow_pos hb_pos _) hlogc_pos
      have heq : Real.log (s (n + 1) : ℝ) / (b ^ (n + 1) * Real.log c) - 1 =
          (Real.log (s (n + 1) : ℝ) - b ^ (n + 1) * Real.log c) /
            (b ^ (n + 1) * Real.log c) := by
        field_simp [hden_pos.ne']
      rw [heq, abs_div, abs_of_pos hden_pos]
      exact div_le_div_of_nonneg_right
        (abs_le.mpr ⟨by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)], by linarith⟩)
        hden_pos.le
    have h_sub_zero : Tendsto (fun n : ℕ ↦
        Real.log (s (n + 1) : ℝ) / (b ^ (n + 1) * Real.log c) - 1) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [Real.norm_eq_abs] using h_abs
    simpa only [sub_add_cancel, zero_add] using h_sub_zero.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hden_tend : Tendsto (fun n : ℕ ↦
      (2 * Real.log (∏ k ∈ Finset.Icc 1 n, (s k : ℝ)) + Real.log (s (n + 1) : ℝ)) /
        (b ^ (n + 1) * Real.log c)) atTop (𝓝 (2 * (1 / (b - 1)) + 1)) := by
    have h1 := (hnum_tend.const_mul 2).add hsk1_tend
    refine h1.congr fun n ↦ by ring
  have hden_lim_pos : 2 * (1 / (b - 1)) + 1 ≠ 0 := by positivity
  have hdiv := hnum_tend.div hden_tend hden_lim_pos
  have hlim_eq : (1 / (b - 1)) / (2 * (1 / (b - 1)) + 1) = 1 / (b + 1) := by
    field_simp [hb1_pos.ne', (by linarith : b + 1 ≠ 0)]
    ring
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards with n
  have hden_pos : b ^ (n + 1) * Real.log c ≠ 0 := (mul_pos (pow_pos hb_pos _) hlogc_pos).ne'
  rw [cfBandRatio_def]
  simp only [Pi.div_apply]
  field_simp [hden_pos]

private lemma dimH_allSuperExpSingleSet_ge {b c : ℝ} (hb : 1 < b) (hc : 1 < c) :
    ENNReal.ofReal (1 / (b + 1)) ≤ dimH (allSuperExpSingleSet b c) := by
  obtain ⟨s, hs3, hs_top, hge, hle, hsub⟩ := cfBandSet_subset_allSuperExpSingleSet hb hc
  have htend := tendsto_cfBandRatio_of_superExp hb hc hs3 hge hle
  have hdim_band := dimH_cfBandSet_eq_ofReal_liminf hs3 hs_top le_rfl
  rw [htend.liminf_eq] at hdim_band
  exact hdim_band.symm.le.trans (dimH_mono hsub)

private lemma ediam_tailUnion_tuple_le {k : ℕ} (a : Fin k → ℕ) (ha : ∀ i, 1 ≤ a i)
    {M : ℕ} (hM : 1 ≤ M) :
    let seq : ℕ → ℕ := fun j ↦ if h : 1 ≤ j ∧ j ≤ k then a ⟨j - 1, by omega⟩ else 1
    Metric.ediam (cylinderTailUnion seq k M) ≤
      ENNReal.ofReal (1 / ((∏ i : Fin k, (a i : ℝ)) ^ 2 * (M : ℝ))) := by
  dsimp only
  let seq : ℕ → ℕ := fun j ↦ if h : 1 ≤ j ∧ j ≤ k then a ⟨j - 1, by omega⟩ else 1
  have hseq : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ seq j := fun j hj1 hjk ↦ by
    dsimp only [seq]
    rw [dite_eq_left_of_eq_true (eq_true ⟨hj1, hjk⟩)]
    exact ha _
  have hed : Metric.ediam (cylinderTailUnion seq k M) ≤ ENNReal.ofReal
      (1 / ((cfDenSeq seq k : ℝ) * ((M : ℝ) * (cfDenSeq seq k : ℝ) + (cfDenPrev seq k : ℝ)))) := by
    rw [← volume_cylinderTailUnion hseq hM]
    rcases Nat.even_or_odd k with he | ho
    · rw [cylinderTailUnion_of_even hseq he hM, Real.ediam_Ioc, Real.volume_Ioc]
    · rw [cylinderTailUnion_of_odd hseq ho hM, Real.ediam_Ico, Real.volume_Ico]
  have hP_pos : 0 < ∏ i : Fin k, (a i : ℝ) := Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (ha i)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine hed.trans (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) ?_))
  have hP_le_q : ∏ i : Fin k, (a i : ℝ) ≤ cfDenSeq seq k := by
    have hcast : (cfDenSeq seq k : ℝ) = cfDen (fun j ↦ (seq (j + 1) : ℝ)) k := by
      rw [cfDenSeq_def]; simpa using map_cfDen (Nat.castRingHom ℝ) (fun j ↦ seq (j + 1)) k
    have hprod_eq : ∏ i : Fin k, (a i : ℝ) = ∏ j ∈ Finset.range k, (seq (j + 1) : ℝ) := by
      rw [← Fin.prod_univ_eq_prod_range (fun j ↦ (seq (j + 1) : ℝ))]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [seq]; rw [dite_eq_left_of_eq_true (eq_true ⟨Nat.succ_pos i.val, i.isLt⟩)]; simp
    rw [hcast, hprod_eq]; exact prod_le_cfDen fun _ _ ↦ Nat.cast_nonneg _
  have hsq := pow_le_pow_left₀ hP_pos.le hP_le_q 2
  nlinarith [Nat.cast_nonneg (α := ℝ) (cfDenPrev seq k), Nat.cast_nonneg (α := ℝ) (cfDenSeq seq k)]

private lemma mem_tailUnion_of_cfDigit_ge {k : ℕ} (x : ℝ) (hx0 : x ∈ Ico (0 : ℝ) 1)
    (hirr : Irrational x) {M : ℕ} (hM : M ≤ cfDigit x (k + 1)) :
    let a : Fin k → ℕ := fun i ↦ cfDigit x (i.val + 1)
    let seq : ℕ → ℕ := fun j ↦ if h : 1 ≤ j ∧ j ≤ k then a ⟨j - 1, by omega⟩ else 1
    x ∈ cylinderTailUnion seq k M := by
  dsimp only
  let a : Fin k → ℕ := fun i ↦ cfDigit x (i.val + 1)
  let seq : ℕ → ℕ := fun j ↦ if h : 1 ≤ j ∧ j ≤ k then a ⟨j - 1, by omega⟩ else 1
  have hdig_ge : ∀ m, 1 ≤ m → 1 ≤ cfDigit x m :=
    (irrational_iff_forall_one_le_cfDigit hx0).mp hirr
  rw [cylinderTailUnion_def, mem_iUnion₂]
  refine ⟨cfDigit x (k + 1), hM, ?_⟩
  have hupd_pos : ∀ j, 1 ≤ j → j ≤ k + 1 →
      1 ≤ Function.update seq (k + 1) (cfDigit x (k + 1)) j := by
    intro j hj1 hjk1
    rcases eq_or_lt_of_le hjk1 with rfl | hjk
    · simp only [Function.update_self]; exact hdig_ge (k + 1) (Nat.succ_pos k)
    · rw [Function.update_of_ne hjk.ne]
      dsimp only [seq]
      rw [dite_eq_left_of_eq_true (eq_true ⟨hj1, Nat.lt_succ_iff.mp hjk⟩)]
      exact hdig_ge _ (Nat.succ_pos _)
  rw [mem_cylinder_iff_of_irrational hx0 hirr hupd_pos]
  intro j hj1 hjk1
  rcases eq_or_lt_of_le hjk1 with rfl | hjk
  · simp
  · rw [Function.update_of_ne hjk.ne]
    dsimp only [seq, a]
    rw [dite_eq_left_of_eq_true (eq_true ⟨hj1, Nat.lt_succ_iff.mp hjk⟩)]
    congr 1; omega

private lemma mem_dyadic_shell_exists {k : ℕ} (a : Fin k → ℕ) (ha : ∀ i, 1 ≤ a i) :
    ∃ j : ℕ, (2 : ℝ) ^ j ≤ ∏ i : Fin k, (a i : ℝ) ∧
      ∏ i : Fin k, (a i : ℝ) < (2 : ℝ) ^ (j + 1) := by
  have hP_ge : 1 ≤ ∏ i : Fin k, a i := Finset.one_le_prod fun i _ ↦ ha i
  let j := Nat.log 2 (∏ i : Fin k, a i)
  refine ⟨j, ?_, ?_⟩
  · have h1 := Nat.pow_log_le_self 2 (by omega : ∏ i : Fin k, a i ≠ 0)
    have h2 : ((2 ^ j : ℕ) : ℝ) ≤ ((∏ i : Fin k, a i : ℕ) : ℝ) := by exact_mod_cast h1
    simpa [Nat.cast_prod] using h2
  · have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (∏ i : Fin k, a i)
    have h2 : ((∏ i : Fin k, a i : ℕ) : ℝ) < ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    simpa [Nat.cast_prod] using h2

private def dyadicShell (k j : ℕ) : Type :=
  {a : Fin k → ℕ // (∀ i, 1 ≤ a i) ∧ (2 : ℝ) ^ j ≤ ∏ i : Fin k, (a i : ℝ) ∧
    ∏ i : Fin k, (a i : ℝ) < (2 : ℝ) ^ (j + 1)}

private noncomputable def dyadicShellFinset (k j : ℕ) : Finset (Fin k → ℕ) := by
  classical
  exact (Nat.boundedProdTuples ⌊(2 : ℝ) ^ (j + 1)⌋₊ k).filter
    fun a ↦ (∀ i, 1 ≤ a i) ∧ (2 : ℝ) ^ j ≤ ∏ i : Fin k, (a i : ℝ) ∧
      ∏ i : Fin k, (a i : ℝ) < (2 : ℝ) ^ (j + 1)

private noncomputable def dyadicShellEquiv (k j : ℕ) : dyadicShell k j ≃ dyadicShellFinset k j := by
  classical
  have hmem : ∀ a : Fin k → ℕ,
      ((∀ i, 1 ≤ a i) ∧ (2 : ℝ) ^ j ≤ ∏ i : Fin k, (a i : ℝ) ∧
        ∏ i : Fin k, (a i : ℝ) < (2 : ℝ) ^ (j + 1)) ↔ a ∈ dyadicShellFinset k j := fun a ↦ by
    simp only [dyadicShellFinset, Finset.mem_filter,
      Nat.mem_boundedProdTuples_floor_iff (pow_nonneg two_pos.le (j + 1))]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h3.le⟩, h1, h2, h3⟩, fun ⟨_, h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
  exact { toFun := fun x ↦ ⟨x.val, (hmem x.val).mp x.property⟩
          invFun := fun x ↦ ⟨x.val, (hmem x.val).mpr x.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }

private noncomputable instance instFintypeDyadicShell (k j : ℕ) : Fintype (dyadicShell k j) :=
  Fintype.ofEquiv (dyadicShellFinset k j) (dyadicShellEquiv k j).symm

private lemma dyadicShell_card_le (k : ℕ) (hk : 1 ≤ k) (j : ℕ) :
    (Fintype.card (dyadicShell k j) : ℝ) ≤
      (2 : ℝ) ^ (j + 1) * (1 + ((j + 1 : ℕ) : ℝ) * Real.log 2) ^ (k - 1) := by
  classical
  rw [Fintype.card_congr (dyadicShellEquiv k j), Fintype.card_coe]
  have hF_le := Nat.card_le_of_forall_mem_boundedProdTuples (x := (2 : ℝ) ^ (j + 1))
    (one_le_pow₀ (by norm_num)) hk (dyadicShellFinset k j) fun a ha ↦ by
      simp only [dyadicShellFinset, Finset.mem_filter] at ha
      exact ⟨ha.2.1, ha.2.2.2.le⟩
  rwa [Real.log_pow] at hF_le

private lemma geom_poly_tsum_bound {r : ℝ} (hr_pos : 0 < r) (hr_lt : r < 1) (n : ℕ) :
    let α : ℝ := -Real.log r / (2 * Real.log 2)
    Summable (fun j : ℕ ↦ (1 + ((j + 1 : ℕ) : ℝ) * Real.log 2) ^ n * r ^ j) ∧
      ∑' j : ℕ, (1 + ((j + 1 : ℕ) : ℝ) * Real.log 2) ^ n * r ^ j ≤
        (α⁻¹) ^ n * (Nat.factorial n : ℝ) * Real.exp (α * (1 + Real.log 2)) *
          (1 - r ^ ((1 : ℝ) / 2))⁻¹ := by
  intro α
  have hlogr_neg : Real.log r < 0 := Real.log_neg hr_pos hr_lt
  have hα_pos : 0 < α := div_pos (neg_pos.mpr hlogr_neg) (mul_pos two_pos (Real.log_pos one_lt_two))
  have hsqrt_pos : 0 < r ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hr_pos _
  have hsqrt_lt : r ^ ((1 : ℝ) / 2) < 1 := Real.rpow_lt_one hr_pos.le hr_lt (by norm_num)
  have hpt : ∀ j : ℕ,
      (1 + ((j + 1 : ℕ) : ℝ) * Real.log 2) ^ n * r ^ j ≤
        ((α⁻¹) ^ n * (Nat.factorial n : ℝ) * Real.exp (α * (1 + Real.log 2))) *
          (r ^ ((1 : ℝ) / 2)) ^ j := by
    intro j
    let y : ℝ := α * (1 + ((j + 1 : ℕ) : ℝ) * Real.log 2)
    have hy_nn : 0 ≤ y := by dsimp only [y]; positivity
    have hexp : y ^ n / (Nat.factorial n : ℝ) ≤ Real.exp y :=
      Real.pow_div_factorial_le_exp y hy_nn n
    have hpow_eq : (1 + ((j + 1 : ℕ) : ℝ) * Real.log 2) ^ n = (α⁻¹) ^ n * y ^ n := by
      dsimp only [y]
      rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hα_pos.ne', one_pow, one_mul]
    have h1 : (1 + ((j + 1 : ℕ) : ℝ) * Real.log 2) ^ n ≤
        (α⁻¹) ^ n * (Nat.factorial n : ℝ) * Real.exp y := by
      have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      calc (1 + ((j + 1 : ℕ) : ℝ) * Real.log 2) ^ n
          = (α⁻¹) ^ n * (y ^ n / (Nat.factorial n : ℝ) * (Nat.factorial n : ℝ)) := by
            rw [hpow_eq, div_mul_cancel₀ _ hfac_pos.ne']
        _ ≤ (α⁻¹) ^ n * (Real.exp y * (Nat.factorial n : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp hfac_pos.le) (by positivity)
        _ = (α⁻¹) ^ n * (Nat.factorial n : ℝ) * Real.exp y := by ring
    have hexp_split : Real.exp y * r ^ j =
        Real.exp (α * (1 + Real.log 2)) * (r ^ ((1 : ℝ) / 2)) ^ j := by
      have h_arg : y = α * (1 + Real.log 2) + (j : ℝ) * (-Real.log r / 2) := by
        dsimp only [y, α]; push_cast; field_simp [(Real.log_pos one_lt_two).ne']; ring
      rw [h_arg, Real.exp_add, mul_assoc]
      congr 1
      have hrj : r ^ j = Real.exp ((j : ℝ) * Real.log r) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr_pos, mul_comm]
      have hsqj : (r ^ ((1 : ℝ) / 2)) ^ j = Real.exp ((j : ℝ) * (Real.log r / 2)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hsqrt_pos, Real.log_rpow hr_pos]; ring_nf
      rw [hrj, hsqj, ← Real.exp_add]; congr 1; ring
    calc (1 + ((j + 1 : ℕ) : ℝ) * Real.log 2) ^ n * r ^ j
        ≤ ((α⁻¹) ^ n * (Nat.factorial n : ℝ) * Real.exp y) * r ^ j :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg hr_pos.le j)
      _ = (α⁻¹) ^ n * (Nat.factorial n : ℝ) * (Real.exp y * r ^ j) := by ring
      _ = ((α⁻¹) ^ n * (Nat.factorial n : ℝ) * Real.exp (α * (1 + Real.log 2))) *
            (r ^ ((1 : ℝ) / 2)) ^ j := by rw [hexp_split]; ring
  have hsum_geom : Summable (fun j : ℕ ↦
      ((α⁻¹) ^ n * (Nat.factorial n : ℝ) * Real.exp (α * (1 + Real.log 2))) *
        (r ^ ((1 : ℝ) / 2)) ^ j) :=
    (summable_geometric_of_lt_one hsqrt_pos.le hsqrt_lt).mul_left _
  have hsum : Summable (fun j : ℕ ↦ (1 + ((j + 1 : ℕ) : ℝ) * Real.log 2) ^ n * r ^ j) :=
    Summable.of_nonneg_of_le (fun j ↦ by positivity) hpt hsum_geom
  refine ⟨hsum, (hsum.tsum_le_tsum hpt hsum_geom).trans_eq ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hsqrt_pos.le hsqrt_lt]

private lemma summable_of_eventually_le_half_pow {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hdiv : Tendsto (fun n ↦ f n / (1 / 2 : ℝ) ^ n) atTop (𝓝 0)) : Summable f := by
  have hev : ∀ᶠ n in atTop, f n ≤ (1 / 2 : ℝ) ^ n := by
    filter_upwards [hdiv.eventually (gt_mem_nhds one_pos)] with n hn
    exact (div_le_one (by positivity)).mp hn.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  rw [← summable_nat_add_iff N]
  exact Summable.of_nonneg_of_le (fun n ↦ hf (n + N)) (fun n ↦ hN (n + N) (Nat.le_add_left N n))
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (fun _ _ h ↦ add_right_cancel h))

private lemma tendsto_superExp_decay {A B b : ℝ} (hA : 0 < A) (hB : 0 < B) (hB1 : B < 1)
    (hb : 1 < b) :
    Tendsto (fun n : ℕ ↦ A ^ n * (Nat.factorial n : ℝ) * B ^ (b ^ n)) atTop (𝓝 0) := by
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hlogB_neg : Real.log B < 0 := Real.log_neg hB hB1
  have h_log_tend : Tendsto (fun n : ℕ ↦
      (n : ℝ) * (Real.log A + Real.log (n : ℝ)) + Real.log B * b ^ n) atTop atBot := by
    have h_ratio : Tendsto (fun n : ℕ ↦
        ((n : ℝ) * (Real.log A + Real.log (n : ℝ))) / b ^ n) atTop (𝓝 0) := by
      have h_n2_div : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 / b ^ n) atTop (𝓝 0) := by
        simpa only [Real.rpow_two] using tendsto_rpow_n_div_pow hb 2
      have h_scaled : Tendsto (fun n : ℕ ↦ ((|Real.log A| + 1) * (n : ℝ) ^ 2) / b ^ n)
          atTop (𝓝 0) := by
        have h1 := h_n2_div.const_mul (|Real.log A| + 1)
        rw [mul_zero] at h1
        exact h1.congr fun n ↦ by ring
      refine squeeze_zero_norm' ?_ h_scaled
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) :=
        (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
      have hbn_pos : 0 < b ^ n := pow_pos hb_pos n
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hbn_pos]
      refine div_le_div_of_nonneg_right ?_ hbn_pos.le
      calc |(n : ℝ) * (Real.log A + Real.log (n : ℝ))|
          = (n : ℝ) * |Real.log A + Real.log (n : ℝ)| := by rw [abs_mul, abs_of_pos hn_pos]
        _ ≤ (n : ℝ) * (|Real.log A| + Real.log (n : ℝ)) := by
            gcongr; exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg hlog_nn])
        _ ≤ (n : ℝ) * (|Real.log A| * (n : ℝ) + (n : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast hn)) hlog_le)
              hn_pos.le
        _ = (|Real.log A| + 1) * (n : ℝ) ^ 2 := by ring
    have hsum_tend : Tendsto (fun n : ℕ ↦
        ((n : ℝ) * (Real.log A + Real.log (n : ℝ))) / b ^ n + Real.log B) atTop (𝓝 (Real.log B)) :=
      by simpa only [zero_add] using h_ratio.add (tendsto_const_nhds (x := Real.log B))
    have hev_neg : ∀ᶠ n : ℕ in atTop,
        ((n : ℝ) * (Real.log A + Real.log (n : ℝ))) / b ^ n + Real.log B ≤ Real.log B / 2 :=
      hsum_tend.eventually (ge_mem_nhds (by linarith))
    have hpow_bot : Tendsto (fun n : ℕ ↦ (Real.log B / 2) * b ^ n) atTop atBot :=
      (tendsto_pow_atTop_atTop_of_one_lt hb).const_mul_atTop_of_neg (by linarith)
    refine tendsto_atBot_mono' atTop ?_ hpow_bot
    filter_upwards [hev_neg] with n hn
    have hbn_pos : 0 < b ^ n := pow_pos hb_pos n
    calc (n : ℝ) * (Real.log A + Real.log (n : ℝ)) + Real.log B * b ^ n
        = (((n : ℝ) * (Real.log A + Real.log (n : ℝ))) / b ^ n + Real.log B) * b ^ n := by
          field_simp [hbn_pos.ne']
      _ ≤ (Real.log B / 2) * b ^ n := mul_le_mul_of_nonneg_right hn hbn_pos.le
  have hexp_zero : Tendsto (fun n : ℕ ↦
      Real.exp ((n : ℝ) * (Real.log A + Real.log (n : ℝ)) + Real.log B * b ^ n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h_log_tend
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_ hexp_zero
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hfac_le : (Nat.factorial n : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have heq : A ^ n * (n : ℝ) ^ n * B ^ (b ^ n) =
      Real.exp ((n : ℝ) * (Real.log A + Real.log (n : ℝ)) + Real.log B * b ^ n) := by
    rw [← Real.rpow_natCast A n, ← Real.rpow_natCast (n : ℝ) n, Real.rpow_def_of_pos hA,
      Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos hB, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [← heq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hfac_le (pow_nonneg hA.le n)) (Real.rpow_nonneg hB.le _)

private lemma max_ge_weighted_rpow {A B θ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    A ^ θ * B ^ (1 - θ) ≤ max A B := by
  have h1 : A ^ θ ≤ (max A B) ^ θ := Real.rpow_le_rpow hA.le (le_max_left A B) hθ0
  have h2 : B ^ (1 - θ) ≤ (max A B) ^ (1 - θ) :=
    Real.rpow_le_rpow hB.le (le_max_right A B) (sub_nonneg.mpr hθ1)
  have hm : 0 < max A B := lt_of_lt_of_le hA (le_max_left A B)
  calc A ^ θ * B ^ (1 - θ) ≤ (max A B) ^ θ * (max A B) ^ (1 - θ) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg hB.le _) (Real.rpow_nonneg hm.le _)
    _ = (max A B) ^ (θ + (1 - θ)) := (Real.rpow_add hm θ (1 - θ)).symm
    _ = max A B := by simp

private lemma tendsto_tsum_tail_zero_of_summable {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hser : Summable f) (M₀ : ℕ) :
    Tendsto (fun N : ℕ ↦ ∑' p : {n : ℕ // max N M₀ ≤ n}, ENNReal.ofReal (f p.val))
      atTop (𝓝 0) := by
  have h_enn_ne_top : (∑' n : ℕ, ENNReal.ofReal (f n)) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hf hser]
    exact ENNReal.ofReal_ne_top
  have h_tail := ENNReal.tendsto_tsum_compl_atTop_zero h_enn_ne_top
  have htail' : Tendsto (fun N : ℕ ↦
      ∑' n : {n : ℕ // n ∉ Finset.range (max N M₀)}, ENNReal.ofReal (f n.val)) atTop (𝓝 0) := by
    refine h_tail.comp ?_
    rw [tendsto_atTop_atTop]
    intro F
    refine ⟨F.sup id + 1, fun N hN x hx ↦ ?_⟩
    rw [Finset.mem_range]
    have hsup := Finset.le_sup (f := id) hx
    dsimp only [id] at hsup
    have : N ≤ max N M₀ := le_max_left N M₀
    omega
  refine htail'.congr fun N ↦ ?_
  let e : {n : ℕ // max N M₀ ≤ n} ≃ {n : ℕ // n ∉ Finset.range (max N M₀)} :=
    { toFun := fun ⟨n, hn⟩ ↦ ⟨n, by simpa [Finset.mem_range] using hn⟩
      invFun := fun ⟨n, hn⟩ ↦ ⟨n, by simpa [Finset.mem_range] using hn⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (e.tsum_eq fun n ↦ ENNReal.ofReal (f n.val)).symm

private lemma sum_shell_bound_at_level {b d : ℝ} (hb : 1 < b) (hd : 1 / (b + 1) < d)
    (n : ℕ) (hn : 2 ≤ n) (R_n : ℝ) (hRn : 1 ≤ R_n) :
    let δ : ℝ := (b + 1) * d - 1
    let θ : ℝ := δ / (2 * (1 + δ))
    let r : ℝ := (2 : ℝ) ^ (-(δ / 2))
    let α : ℝ := -Real.log r / (2 * Real.log 2)
    let C_geom : ℝ := 2 * Real.exp (α * (1 + Real.log 2)) * (1 - r ^ ((1 : ℝ) / 2))⁻¹
    let k := n - 1
    let M_of (j : ℕ) : ℕ := Nat.ceil (max R_n ((2 : ℝ) ^ ((j : ℝ) * (b - 1))))
    let seq_of {j : ℕ} (a : dyadicShell k j) : ℕ → ℕ :=
      fun m ↦ if h : 1 ≤ m ∧ m ≤ k then a.val ⟨m - 1, by omega⟩ else 1
    let t_n : (Σ j : ℕ, dyadicShell k j) → Set ℝ :=
      fun ⟨j, a⟩ ↦ cylinderTailUnion (seq_of a) k (M_of j)
    (∀ i, Metric.ediam (t_n i) ≤ ENNReal.ofReal (1 / R_n)) ∧
    (∑' i, Metric.ediam (t_n i) ^ d) ≤
      ENNReal.ofReal (C_geom * (α⁻¹) ^ (n - 2) * (Nat.factorial (n - 2) : ℝ) *
        R_n ^ (-(θ * d))) := by
  intro δ θ r α C_geom k M_of seq_of t_n
  have hk : 1 ≤ k := by omega
  have hd_pos : 0 < d := lt_trans (by positivity) hd
  have hδ_pos : 0 < δ := by
    have : 1 < (b + 1) * d := by
      calc 1 = (b + 1) * (1 / (b + 1)) := by field_simp [(by linarith : b + 1 ≠ 0)]
        _ < (b + 1) * d := mul_lt_mul_of_pos_left hd (by linarith)
    dsimp only [δ]; linarith
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hθ_lt1 : θ < 1 := by dsimp only [θ]; rw [div_lt_one (by positivity)]; linarith
  have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hα_pos : 0 < α := by
    dsimp only [α]; exact div_pos (neg_pos.mpr (Real.log_neg hr_pos hr_lt1)) (by positivity)
  have hRn_pos : 0 < R_n := lt_of_lt_of_le zero_lt_one hRn
  have hM_ge1 : ∀ j, 1 ≤ M_of j := fun j ↦
    Nat.ceil_pos.mpr (lt_of_lt_of_le hRn_pos (le_max_left _ _))
  refine ⟨?_, ?_⟩
  · rintro ⟨j, a⟩
    have hed := ediam_tailUnion_tuple_le a.val a.property.1 (hM_ge1 j)
    refine hed.trans (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le hRn_pos ?_))
    have hP_ge1 : 1 ≤ ∏ i : Fin k, (a.val i : ℝ) := by
      have hnat : 1 ≤ ∏ i : Fin k, a.val i := Finset.one_le_prod fun i _ ↦ a.property.1 i
      simpa only [Nat.cast_prod, Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr hnat
    have h1 : 1 ≤ (∏ i : Fin k, (a.val i : ℝ)) ^ 2 := by nlinarith
    exact ((le_max_left _ _).trans (Nat.le_ceil _)).trans (le_mul_of_one_le_left (by positivity) h1)
  · have hshell_bound : ∀ j : ℕ,
        (∑' a : dyadicShell k j, Metric.ediam (t_n ⟨j, a⟩) ^ d) ≤
          ENNReal.ofReal ((2 * R_n ^ (-(θ * d))) *
            ((1 + ((j + 1 : ℕ) : ℝ) * Real.log 2) ^ (k - 1) * r ^ j)) := by
      intro j
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos two_pos j
      have h2jb_pos : (0 : ℝ) < (2 : ℝ) ^ ((j : ℝ) * (b - 1)) := Real.rpow_pos_of_pos two_pos _
      have hmax_ge := max_ge_weighted_rpow hRn_pos h2jb_pos hθ_pos.le hθ_lt1.le
      have hterm : ∀ a : dyadicShell k j,
          Metric.ediam (t_n ⟨j, a⟩) ^ d ≤
            ENNReal.ofReal (R_n ^ (-(θ * d)) * (2 : ℝ) ^ (-((j : ℝ) * (1 + δ / 2)))) := by
        intro a
        have hed := ediam_tailUnion_tuple_le a.val a.property.1 (hM_ge1 j)
        have hed1 : Metric.ediam (t_n ⟨j, a⟩) ≤ ENNReal.ofReal
            (1 / ((2 : ℝ) ^ (2 * j) * max R_n ((2 : ℝ) ^ ((j : ℝ) * (b - 1))))) := by
          refine hed.trans (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) ?_))
          have hsq : (2 : ℝ) ^ (2 * j) ≤ (∏ i : Fin k, (a.val i : ℝ)) ^ 2 := by
            rw [show 2 * j = j * 2 by ring, pow_mul]
            exact pow_le_pow_left₀ h2j_pos.le a.property.2.1 2
          exact mul_le_mul hsq (Nat.le_ceil _) (by positivity) (by positivity)
        refine (ENNReal.rpow_le_rpow hed1 hd_pos.le).trans_eq
          (ENNReal.ofReal_rpow_of_nonneg (by positivity) hd_pos.le) |>.trans
          (ENNReal.ofReal_le_ofReal ?_)
        have hden_lo : R_n ^ θ * (2 : ℝ) ^ ((j : ℝ) * ((1 - θ) * (b + 1))) ≤
            (2 : ℝ) ^ (2 * j) * max R_n ((2 : ℝ) ^ ((j : ℝ) * (b - 1))) := by
          have h2_2j : ((2 : ℝ) ^ ((j : ℝ) * 2)) ^ (1 - θ) ≤ (2 : ℝ) ^ (2 * j) := by
            rw [← Real.rpow_mul two_pos.le, ← Real.rpow_natCast (2 : ℝ) (2 * j)]
            refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
            push_cast; have : 0 ≤ (j : ℝ) * 2 * θ := by positivity
            linarith
          calc R_n ^ θ * (2 : ℝ) ^ ((j : ℝ) * ((1 - θ) * (b + 1)))
              = R_n ^ θ * (((2 : ℝ) ^ ((j : ℝ) * 2)) ^ (1 - θ) *
                  ((2 : ℝ) ^ ((j : ℝ) * (b - 1))) ^ (1 - θ)) := by
                rw [← Real.mul_rpow (Real.rpow_nonneg two_pos.le _) (Real.rpow_nonneg two_pos.le _),
                  ← Real.rpow_add two_pos, ← Real.rpow_mul two_pos.le]
                congr 2; ring
            _ ≤ R_n ^ θ * ((2 : ℝ) ^ (2 * j) * ((2 : ℝ) ^ ((j : ℝ) * (b - 1))) ^ (1 - θ)) := by
                gcongr
            _ = (2 : ℝ) ^ (2 * j) * (R_n ^ θ * ((2 : ℝ) ^ ((j : ℝ) * (b - 1))) ^ (1 - θ)) := by
                ring
            _ ≤ (2 : ℝ) ^ (2 * j) * max R_n ((2 : ℝ) ^ ((j : ℝ) * (b - 1))) :=
                mul_le_mul_of_nonneg_left hmax_ge (by positivity)
        have h1d : (1 - θ) * (b + 1) * d = 1 + δ / 2 := by
          have hbd : (b + 1) * d = 1 + δ := by dsimp only [δ]; ring
          dsimp only [θ]
          calc (1 - δ / (2 * (1 + δ))) * (b + 1) * d
              = (1 - δ / (2 * (1 + δ))) * (1 + δ) := by rw [mul_assoc, hbd]
            _ = 1 + δ / 2 := by field_simp [(by positivity : 1 + δ ≠ 0)]; ring
        calc (1 / ((2 : ℝ) ^ (2 * j) * max R_n ((2 : ℝ) ^ ((j : ℝ) * (b - 1))))) ^ d
            ≤ (1 / (R_n ^ θ * (2 : ℝ) ^ ((j : ℝ) * ((1 - θ) * (b + 1))))) ^ d :=
              Real.rpow_le_rpow (by positivity) (one_div_le_one_div_of_le (by positivity) hden_lo)
                hd_pos.le
          _ = (R_n ^ θ) ^ (-d) * ((2 : ℝ) ^ ((j : ℝ) * ((1 - θ) * (b + 1)))) ^ (-d) := by
              rw [one_div, Real.inv_rpow (by positivity),
                Real.mul_rpow (Real.rpow_nonneg hRn_pos.le _) (Real.rpow_nonneg two_pos.le _),
                mul_inv, ← Real.rpow_neg (Real.rpow_nonneg hRn_pos.le _),
                ← Real.rpow_neg (Real.rpow_nonneg two_pos.le _)]
          _ = R_n ^ (-(θ * d)) * (2 : ℝ) ^ (-((j : ℝ) * (1 + δ / 2))) := by
              rw [← Real.rpow_mul hRn_pos.le, ← Real.rpow_mul two_pos.le]
              have hexp1 : θ * -d = -(θ * d) := by ring
              have hexp2 : (j : ℝ) * ((1 - θ) * (b + 1)) * -d = -((j : ℝ) * (1 + δ / 2)) := by
                calc (j : ℝ) * ((1 - θ) * (b + 1)) * -d
                    = -((j : ℝ) * ((1 - θ) * (b + 1) * d)) := by ring
                  _ = -((j : ℝ) * (1 + δ / 2)) := by rw [h1d]
              rw [hexp1, hexp2]
      have hcard_le := dyadicShell_card_le k hk j
      calc ∑' a : dyadicShell k j, Metric.ediam (t_n ⟨j, a⟩) ^ d
          ≤ ∑' _a : dyadicShell k j,
              ENNReal.ofReal (R_n ^ (-(θ * d)) * (2 : ℝ) ^ (-((j : ℝ) * (1 + δ / 2)))) :=
            tsum_le_tsum hterm
        _ = (Fintype.card (dyadicShell k j) : ℝ≥0∞) *
              ENNReal.ofReal (R_n ^ (-(θ * d)) * (2 : ℝ) ^ (-((j : ℝ) * (1 + δ / 2)))) := by
            rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (j + 1) * (1 + ((j + 1 : ℕ) : ℝ) * Real.log 2) ^ (k - 1)) *
              ENNReal.ofReal (R_n ^ (-(θ * d)) * (2 : ℝ) ^ (-((j : ℝ) * (1 + δ / 2)))) := by
            gcongr; rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hcard_le
        _ = ENNReal.ofReal ((2 * R_n ^ (-(θ * d))) *
              ((1 + ((j + 1 : ℕ) : ℝ) * Real.log 2) ^ (k - 1) * r ^ j)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
            have hpow_2 : (2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (-((j : ℝ) * (1 + δ / 2))) = 2 * r ^ j := by
              rw [pow_succ', ← Real.rpow_natCast (2 : ℝ) j, mul_assoc, ← Real.rpow_add two_pos]
              congr 1; dsimp only [r]
              rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(δ / 2))) j, ← Real.rpow_mul two_pos.le]
              congr 1; ring
            calc ((2 : ℝ) ^ (j + 1) * (1 + ((j + 1 : ℕ) : ℝ) * Real.log 2) ^ (k - 1)) *
                  (R_n ^ (-(θ * d)) * (2 : ℝ) ^ (-((j : ℝ) * (1 + δ / 2))))
                = (2 * R_n ^ (-(θ * d))) * ((1 + ((j + 1 : ℕ) : ℝ) * Real.log 2) ^ (k - 1) *
                    (((2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (-((j : ℝ) * (1 + δ / 2)))) / 2)) := by ring
              _ = (2 * R_n ^ (-(θ * d))) *
                    ((1 + ((j + 1 : ℕ) : ℝ) * Real.log 2) ^ (k - 1) * r ^ j) := by rw [hpow_2]; ring
    have hgp := geom_poly_tsum_bound hr_pos hr_lt1 (k - 1)
    have hsum_scaled := hgp.1.mul_left (2 * R_n ^ (-(θ * d)))
    calc ∑' i : Σ j : ℕ, dyadicShell k j, Metric.ediam (t_n i) ^ d
        = ∑' j : ℕ, ∑' a : dyadicShell k j, Metric.ediam (t_n ⟨j, a⟩) ^ d := tsum_sigma' _
      _ ≤ ∑' j : ℕ, ENNReal.ofReal ((2 * R_n ^ (-(θ * d))) *
              ((1 + ((j + 1 : ℕ) : ℝ) * Real.log 2) ^ (k - 1) * r ^ j)) :=
          tsum_le_tsum hshell_bound
      _ = ENNReal.ofReal ((2 * R_n ^ (-(θ * d))) *
            ∑' j : ℕ, (1 + ((j + 1 : ℕ) : ℝ) * Real.log 2) ^ (k - 1) * r ^ j) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_scaled, tsum_mul_left]
      _ ≤ ENNReal.ofReal (C_geom * (α⁻¹) ^ (n - 2) * (Nat.factorial (n - 2) : ℝ) *
            R_n ^ (-(θ * d))) := by
          refine ENNReal.ofReal_le_ofReal
            ((mul_le_mul_of_nonneg_left hgp.2 (by positivity)).trans_eq ?_)
          dsimp only [C_geom]; rw [show k - 1 = n - 2 by omega]; ring

private lemma dimH_superExpSingleSet_unbdd_le {b d : ℝ} (hb : 1 < b) (hd : 1 / (b + 1) < d) :
    dimH {x ∈ Ico (0 : ℝ) 1 |
      Irrational x ∧ ∀ R : ℕ, ∃ᶠ k in atTop, (R : ℝ) * b ^ k ≤ Real.log (cfDigit x k : ℝ)} ≤
      ENNReal.ofReal d := by
  let S : Set ℝ := {x ∈ Ico (0 : ℝ) 1 |
    Irrational x ∧ ∀ R : ℕ, ∃ᶠ k in atTop, (R : ℝ) * b ^ k ≤ Real.log (cfDigit x k : ℝ)}
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hd_pos : 0 < d := lt_trans (by positivity) hd
  let δ : ℝ := (b + 1) * d - 1
  have hδ_pos : 0 < δ := by
    have : 1 < (b + 1) * d := by
      calc 1 = (b + 1) * (1 / (b + 1)) := by field_simp [(by linarith : b + 1 ≠ 0)]
        _ < (b + 1) * d := mul_lt_mul_of_pos_left hd (by linarith)
    linarith
  let θ : ℝ := δ / (2 * (1 + δ))
  let r : ℝ := (2 : ℝ) ^ (-(δ / 2))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let α : ℝ := -Real.log r / (2 * Real.log 2)
  have hα_pos : 0 < α := by
    dsimp only [α]; exact div_pos (neg_pos.mpr (Real.log_neg hr_pos hr_lt1)) (by positivity)
  let B : ℝ := Real.exp (-(θ * d))
  have hB_pos : 0 < B := Real.exp_pos _
  have hB_lt1 : B < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  let C_geom : ℝ := 2 * Real.exp (α * (1 + Real.log 2)) * (1 - r ^ ((1 : ℝ) / 2))⁻¹
  let k_of (n : ℕ) := n - 1
  let M_of (n j : ℕ) : ℕ := Nat.ceil (max (Real.exp (b ^ n)) ((2 : ℝ) ^ ((j : ℝ) * (b - 1))))
  let seq_of {n j : ℕ} (a : dyadicShell (k_of n) j) : ℕ → ℕ :=
    fun m ↦ if h : 1 ≤ m ∧ m ≤ k_of n then a.val ⟨m - 1, by omega⟩ else 1
  let ι : ℕ → Type := fun N ↦ Σ p : {n : ℕ // max N 2 ≤ n}, Σ j : ℕ, dyadicShell (k_of p.val) j
  have hι_cnt : ∀ N, Countable (ι N) := fun _ ↦ inferInstance
  let t : ∀ N, ι N → Set ℝ :=
    fun _ i ↦ cylinderTailUnion (seq_of i.2.2) (k_of i.1.val) (M_of i.1.val i.2.1)
  let r_rad : ℕ → ℝ≥0∞ := fun N ↦ ENNReal.ofReal (Real.exp (-(b ^ max N 2)))
  have hr_rad_tend : Tendsto r_rad atTop (𝓝 0) := by
    have hpow : Tendsto (fun N : ℕ ↦ -(b ^ max N 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop_atTop_of_one_lt hb).comp
          (tendsto_atTop_mono (fun N ↦ le_max_left N 2) tendsto_id))
    simpa [r_rad, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp hpow)
  have h_mu : μH[d] S = 0 := by
    rw [← nonpos_iff_eq_zero]
    have hle := Measure.hausdorffMeasure_le_liminf_tsum d S r_rad hr_rad_tend t ?_ ?_
    · let f : ℕ → ℝ := fun n ↦
        C_geom * (α⁻¹) ^ (n - 2) * (Nat.factorial (n - 2) : ℝ) * B ^ (b ^ n)
      have hf_nn : ∀ n, 0 ≤ f n := fun n ↦ by
        dsimp only [f, C_geom]
        have : r ^ ((1 : ℝ) / 2) < 1 := Real.rpow_lt_one hr_pos.le hr_lt1 (by norm_num)
        positivity
      have h_ser : Summable f := by
        refine summable_of_eventually_le_half_pow hf_nn ?_
        have h0' : Tendsto (fun n : ℕ ↦
            (2 * α⁻¹) ^ (n - 2) * (Nat.factorial (n - 2) : ℝ) * B ^ (b ^ (n - 2)))
            atTop (𝓝 0) :=
          (tendsto_superExp_decay (mul_pos two_pos (inv_pos.mpr hα_pos)) hB_pos hB_lt1 hb).comp
            (tendsto_sub_atTop_nat 2)
        have h_scaled := h0'.const_mul (4 * C_geom)
        rw [mul_zero] at h_scaled
        refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (hf_nn n) (by positivity))
          ?_ h_scaled
        filter_upwards [eventually_ge_atTop 2] with n hn
        have hpow : B ^ (b ^ n) ≤ B ^ (b ^ (n - 2)) :=
          Real.rpow_le_rpow_of_exponent_ge hB_pos hB_lt1.le (pow_le_pow_right₀ hb.le (by omega))
        have h2n : ((1 / 2 : ℝ) ^ n)⁻¹ = 4 * (2 : ℝ) ^ (n - 2) := by
          have hsplit : n = (n - 2) + 2 := by omega
          conv_lhs => rw [hsplit]
          rw [one_div, inv_pow, inv_inv, pow_add]; ring
        rw [div_eq_mul_inv, h2n]; dsimp only [f]
        have hC_nn : 0 ≤ C_geom := by
          dsimp only [C_geom]
          have : r ^ ((1 : ℝ) / 2) < 1 := Real.rpow_lt_one hr_pos.le hr_lt1 (by norm_num)
          positivity
        calc C_geom * (α⁻¹) ^ (n - 2) * (Nat.factorial (n - 2) : ℝ) * B ^ (b ^ n) *
              (4 * (2 : ℝ) ^ (n - 2))
            ≤ C_geom * (α⁻¹) ^ (n - 2) * (Nat.factorial (n - 2) : ℝ) * B ^ (b ^ (n - 2)) *
                (4 * (2 : ℝ) ^ (n - 2)) := by gcongr
          _ = 4 * C_geom * ((2 * α⁻¹) ^ (n - 2) * (Nat.factorial (n - 2) : ℝ) *
                B ^ (b ^ (n - 2))) := by
              rw [mul_pow]; ring
      have htail := tendsto_tsum_tail_zero_of_summable hf_nn h_ser 2
      have hsum_zero : Tendsto (fun N : ℕ ↦ ∑' i : ι N, Metric.ediam (t N i) ^ d) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail
          (fun _ ↦ zero_le) fun N ↦ ?_
        calc ∑' i : ι N, Metric.ediam (t N i) ^ d
            = ∑' p : {n : ℕ // max N 2 ≤ n},
                ∑' (q : Σ j : ℕ, dyadicShell (k_of p.val) j), Metric.ediam (t N ⟨p, q⟩) ^ d :=
              tsum_sigma' _
          _ ≤ ∑' p : {n : ℕ // max N 2 ≤ n}, ENNReal.ofReal (f p.val) := by
              refine tsum_le_tsum fun ⟨n, hnN⟩ ↦ ?_
              have h2 := (sum_shell_bound_at_level hb hd n (le_trans (le_max_right N 2) hnN)
                (Real.exp (b ^ n)) (Real.one_le_exp (pow_nonneg hb_pos.le n))).2
              refine h2.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
              have hB_pow : (Real.exp (b ^ n)) ^ (-(θ * d)) = B ^ (b ^ n) := by
                dsimp only [B]
                rw [← Real.exp_mul, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
                congr 1; ring
              dsimp only [f, C_geom, α, r, θ, δ] at hB_pow ⊢
              rw [hB_pow]
      exact hle.trans_eq hsum_zero.liminf_eq
    · refine Eventually.of_forall fun N i ↦ ?_
      have hn2 : 2 ≤ i.1.val := le_trans (le_max_right N 2) i.1.property
      have h1 := (sum_shell_bound_at_level hb hd i.1.val hn2 (Real.exp (b ^ i.1.val))
        (Real.one_le_exp (pow_nonneg hb_pos.le i.1.val))).1 i.2
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [one_div, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (neg_le_neg (pow_le_pow_right₀ hb.le i.1.property))
    · refine Eventually.of_forall fun N x hxS ↦ ?_
      have hx0 : x ∈ Ico (0 : ℝ) 1 := hxS.1
      have hirr : Irrational x := hxS.2.1
      have hU := hxS.2.2
      let u : ℕ → ℝ := fun m ↦ Real.log (cfDigit x m : ℝ) / b ^ m
      let M_prev : ℝ :=
        (Finset.Icc 1 (N + 1)).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ u
      let R : ℕ := Nat.ceil (max 1 (M_prev + 1))
      have hR_gt : max 1 (M_prev + 1) ≤ (R : ℝ) := Nat.le_ceil _
      obtain ⟨k₀, hk₀_ge, hk₀_val⟩ :=
        ((eventually_ge_atTop (max N 2)).and_frequently (hU R)).exists
      have hne_Icc : (Finset.Icc (max N 2) k₀).Nonempty := ⟨k₀, Finset.mem_Icc.mpr ⟨hk₀_ge, le_rfl⟩⟩
      obtain ⟨n, hn_mem, hn_max⟩ := Finset.exists_max_image (Finset.Icc (max N 2) k₀) u hne_Icc
      rw [Finset.mem_Icc] at hn_mem
      have hk₀_u : (R : ℝ) ≤ u k₀ := (le_div_iff₀ (pow_pos hb_pos k₀)).mpr hk₀_val
      have hu_n_ge : (R : ℝ) ≤ u n := hk₀_u.trans (hn_max k₀ (Finset.mem_Icc.mpr ⟨hk₀_ge, le_rfl⟩))
      have hrec : ∀ j, 1 ≤ j → j < n → u j ≤ u n := fun j hj1 hjn ↦ by
        rcases le_or_gt j (N + 1) with hjN | hjN
        · have hj_le : u j ≤ M_prev := Finset.le_sup' u (Finset.mem_Icc.mpr ⟨hj1, hjN⟩)
          have hMR : M_prev ≤ (R : ℝ) := by linarith [le_max_right (1 : ℝ) (M_prev + 1)]
          exact hj_le.trans (hMR.trans hu_n_ge)
        · exact hn_max j (Finset.mem_Icc.mpr ⟨le_trans (by omega) hjN, hjn.le.trans hn_mem.2⟩)
      have hbn : b ^ n ≤ Real.log (cfDigit x n : ℝ) := by
        have h1 : (1 : ℝ) ≤ u n := ((le_max_left 1 _).trans hR_gt).trans hu_n_ge
        simpa only [u, one_mul] using (le_div_iff₀ (pow_pos hb_pos n)).mp h1
      let a_tup : Fin (k_of n) → ℕ := fun i ↦ cfDigit x (i.val + 1)
      have ha_pos : ∀ i, 1 ≤ a_tup i :=
        fun i ↦ (irrational_iff_forall_one_le_cfDigit hx0).mp hirr (i.val + 1) (Nat.succ_pos i.val)
      obtain ⟨j, hj_lo, hj_hi⟩ := mem_dyadic_shell_exists a_tup ha_pos
      let a_sh : dyadicShell (k_of n) j := ⟨a_tup, ha_pos, hj_lo, hj_hi⟩
      refine mem_iUnion.mpr ⟨⟨⟨n, hn_mem.1⟩, j, a_sh⟩, ?_⟩
      have hM_le_dig : M_of n j ≤ cfDigit x (k_of n + 1) := by
        have hn2 : 2 ≤ n := le_trans (le_max_right N 2) hn_mem.1
        rw [show k_of n + 1 = n by dsimp only [k_of]; omega]
        have hdig_pos : (0 : ℝ) < cfDigit x n :=
          Nat.cast_pos.mpr ((irrational_iff_forall_one_le_cfDigit hx0).mp hirr n (by omega))
        refine Nat.ceil_le.mpr (max_le ((Real.le_log_iff_exp_le hdig_pos).mp hbn) ?_)
        have hP_pos : 0 < ∏ i : Fin (k_of n), (a_tup i : ℝ) :=
          Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (ha_pos i)
        have hP_le_an : ∏ i : Fin (k_of n), (a_tup i : ℝ) ≤
            (cfDigit x n : ℝ) ^ (1 / (b - 1)) := by
          rw [← Real.log_le_log_iff hP_pos (Real.rpow_pos_of_pos hdig_pos _),
            Real.log_rpow hdig_pos, Real.log_prod fun i _ ↦ (Nat.cast_pos.mpr (ha_pos i)).ne']
          have hsum_le : ∑ i : Fin (k_of n), Real.log (a_tup i : ℝ) ≤
              u n * ∑ i : Fin (k_of n), b ^ (i.val + 1) := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun i _ ↦ (div_le_iff₀ (pow_pos hb_pos _)).mp
              (hrec (i.val + 1) (Nat.succ_pos i.val) (by dsimp only [k_of]; omega))
          have hgeom_sum : ∑ i : Fin (k_of n), b ^ (i.val + 1) ≤ b ^ n / (b - 1) := by
            have hsub : ∑ i : Fin (k_of n), b ^ (i.val + 1) =
                ∑ m ∈ Finset.Icc 1 (k_of n), b ^ m := by
              rw [Fin.sum_univ_eq_sum_range (fun m ↦ b ^ (m + 1)),
                show Finset.Icc 1 (k_of n) = Finset.Ico 1 (k_of n + 1) from rfl,
                Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
              exact Finset.sum_congr rfl fun m _ ↦ by rw [add_comm 1 m]
            rw [hsub, sum_Icc_one_pow_eq hb, show k_of n + 1 = n by dsimp only [k_of]; omega]
            exact div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hb).le
          have hu_nn : 0 ≤ u n :=
            div_nonneg (Real.log_nonneg (by
              exact_mod_cast (irrational_iff_forall_one_le_cfDigit hx0).mp hirr n (by omega)))
              (pow_pos hb_pos n).le
          calc ∑ i : Fin (k_of n), Real.log (a_tup i : ℝ)
              ≤ u n * (b ^ n / (b - 1)) := hsum_le.trans (mul_le_mul_of_nonneg_left hgeom_sum hu_nn)
            _ = 1 / (b - 1) * Real.log (cfDigit x n : ℝ) := by
                dsimp only [u]; field_simp [(pow_pos hb_pos n).ne', (sub_pos.mpr hb).ne']
        rw [Real.rpow_mul two_pos.le, Real.rpow_natCast]
        calc ((2 : ℝ) ^ j) ^ (b - 1)
            ≤ ((cfDigit x n : ℝ) ^ (1 / (b - 1))) ^ (b - 1) :=
              Real.rpow_le_rpow (by positivity) (hj_lo.trans hP_le_an) (sub_pos.mpr hb).le
          _ = (cfDigit x n : ℝ) := by
              rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel (sub_pos.mpr hb).ne',
                Real.rpow_one]
      simpa [t, seq_of, a_sh, a_tup] using mem_tailUnion_of_cfDigit_ge x hx0 hirr hM_le_dig
  let d₀ : ℝ≥0 := ⟨d, hd_pos.le⟩
  have hne : μH[d₀] S ≠ ⊤ := by change μH[d] S ≠ ⊤; rw [h_mu]; exact ENNReal.zero_ne_top
  exact (dimH_le_of_hausdorffMeasure_ne_top hne).trans_eq
    (ENNReal.ofReal_eq_coe_nnreal hd_pos.le).symm

private lemma summable_bdd_shell_majorant {b L₀ η γ : ℝ} (hb : 1 < b) (hL₀ : 0 < L₀)
    (hη : 0 < η) (hγ : 0 < γ) :
    let Q_of (n : ℕ) : ℝ := Real.exp ((1 + 2 * η) * L₀ * b ^ n / (b - 1))
    let J_of (n : ℕ) : ℕ := Nat.floor (Real.log (Q_of n) / Real.log 2) + 1
    Summable fun n : ℕ ↦
      2 * (J_of n : ℝ) * (1 + (J_of n : ℝ) * Real.log 2) ^ (n - 2) * Real.exp (-(γ * b ^ n)) := by
  intro Q_of J_of
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hb1_pos : 0 < b - 1 := sub_pos.mpr hb
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let B_n : ℕ → ℝ := fun n ↦
    2 * (J_of n : ℝ) * (1 + (J_of n : ℝ) * Real.log 2) ^ (n - 2) * Real.exp (-(γ * b ^ n))
  have hBn_nn : ∀ n, 0 ≤ B_n n := fun n ↦ by dsimp only [B_n]; positivity
  have hJ_le : ∀ n : ℕ,
      (J_of n : ℝ) ≤ ((1 + 2 * η) * L₀ / ((b - 1) * Real.log 2)) * b ^ n + 2 := by
    intro n
    have hlogQ : Real.log (Q_of n) / Real.log 2 =
        ((1 + 2 * η) * L₀ / ((b - 1) * Real.log 2)) * b ^ n := by
      dsimp only [Q_of]; rw [Real.log_exp]
      field_simp [hb1_pos.ne', hlog2_pos.ne']
    have hfl_nn : 0 ≤ Real.log (Q_of n) / Real.log 2 := by
      rw [hlogQ]
      exact mul_nonneg (div_nonneg (by positivity) (by positivity)) (pow_nonneg hb_pos.le n)
    have hfl_le := Nat.floor_le hfl_nn
    dsimp only [J_of]; push_cast; linarith
  let C₁ : ℝ := (1 + 2 * η) * L₀ / ((b - 1) * Real.log 2) + 2
  have hC₁_pos : 0 < C₁ := by positivity
  let A₀ : ℝ := 1 + C₁ * Real.log 2
  have hA₀_pos : 0 < A₀ := by positivity
  have hA₀_ge1 : 1 ≤ A₀ := by dsimp only [A₀]; linarith [mul_nonneg hC₁_pos.le hlog2_pos.le]
  have h_log_tend : Tendsto (fun n : ℕ ↦
      Real.log (2 * C₁) + (n : ℝ) * Real.log A₀ +
        ((n : ℝ) ^ 2 * Real.log b + (n : ℝ) * Real.log 2) - γ * b ^ n) atTop atBot := by
    have h_ratio : Tendsto (fun n : ℕ ↦
        (Real.log (2 * C₁) + (n : ℝ) * Real.log A₀ +
          ((n : ℝ) ^ 2 * Real.log b + (n : ℝ) * Real.log 2)) / b ^ n) atTop (𝓝 0) := by
      have hn2_div : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 / b ^ n) atTop (𝓝 0) := by
        simpa only [Real.rpow_two] using tendsto_rpow_n_div_pow hb 2
      have hn_div : Tendsto (fun n : ℕ ↦ (n : ℝ) / b ^ n) atTop (𝓝 0) := by
        simpa only [Real.rpow_one] using tendsto_rpow_n_div_pow hb 1
      have h0 : Tendsto (fun n : ℕ ↦ Real.log (2 * C₁) * (b ^ n)⁻¹) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hb)).const_mul
          (Real.log (2 * C₁)) |>.trans_eq (by rw [mul_zero])
      have h1 : Tendsto (fun n : ℕ ↦ (Real.log A₀ + Real.log 2) * ((n : ℝ) / b ^ n))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using hn_div.const_mul (Real.log A₀ + Real.log 2)
      have h2 : Tendsto (fun n : ℕ ↦ Real.log b * ((n : ℝ) ^ 2 / b ^ n)) atTop (𝓝 0) := by
        simpa only [mul_zero] using hn2_div.const_mul (Real.log b)
      have hsum := (h0.add h1).add h2
      rw [add_zero, add_zero] at hsum
      refine hsum.congr fun n ↦ ?_
      have hbn : b ^ n ≠ 0 := (pow_pos hb_pos n).ne'
      field_simp [hbn]; ring
    have hsub_tend : Tendsto (fun n : ℕ ↦
        (Real.log (2 * C₁) + (n : ℝ) * Real.log A₀ +
          ((n : ℝ) ^ 2 * Real.log b + (n : ℝ) * Real.log 2)) / b ^ n - γ) atTop (𝓝 (-γ)) := by
      simpa only [zero_sub] using h_ratio.sub (tendsto_const_nhds (x := γ))
    have hev_neg := hsub_tend.eventually (ge_mem_nhds (by linarith : -γ < -γ / 2))
    have hpow_bot : Tendsto (fun n : ℕ ↦ (-γ / 2) * b ^ n) atTop atBot :=
      (tendsto_pow_atTop_atTop_of_one_lt hb).const_mul_atTop_of_neg (by linarith)
    refine tendsto_atBot_mono' atTop ?_ hpow_bot
    filter_upwards [hev_neg] with n hn
    have hbn_pos : 0 < b ^ n := pow_pos hb_pos n
    calc Real.log (2 * C₁) + (n : ℝ) * Real.log A₀ +
            ((n : ℝ) ^ 2 * Real.log b + (n : ℝ) * Real.log 2) - γ * b ^ n
        = ((Real.log (2 * C₁) + (n : ℝ) * Real.log A₀ +
            ((n : ℝ) ^ 2 * Real.log b + (n : ℝ) * Real.log 2)) / b ^ n - γ) * b ^ n := by
          field_simp [hbn_pos.ne']
      _ ≤ (-γ / 2) * b ^ n := mul_le_mul_of_nonneg_right hn hbn_pos.le
  refine summable_of_eventually_le_half_pow hBn_nn (squeeze_zero'
    (Eventually.of_forall fun n ↦ div_nonneg (hBn_nn n) (by positivity)) ?_
    (Real.tendsto_exp_atBot.comp h_log_tend))
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hbn_ge1 : 1 ≤ b ^ n := one_le_pow₀ hb.le
  have hJ_le_C : (J_of n : ℝ) ≤ C₁ * b ^ n := (hJ_le n).trans (by dsimp only [C₁]; nlinarith)
  have h1J_le : 1 + (J_of n : ℝ) * Real.log 2 ≤ A₀ * b ^ n := by
    calc 1 + (J_of n : ℝ) * Real.log 2
        ≤ b ^ n + (C₁ * b ^ n) * Real.log 2 := add_le_add hbn_ge1
          (mul_le_mul_of_nonneg_right hJ_le_C hlog2_pos.le)
      _ = A₀ * b ^ n := by dsimp only [A₀]; ring
  have hpow_le : (1 + (J_of n : ℝ) * Real.log 2) ^ (n - 2) ≤ (A₀ * b ^ n) ^ (n - 1) :=
    (pow_le_pow_left₀ (by positivity) h1J_le (n - 2)).trans
      (pow_le_pow_right₀ (by nlinarith) (by omega))
  have h2n : ((1 / 2 : ℝ) ^ n)⁻¹ = (2 : ℝ) ^ n := by rw [one_div, inv_pow, inv_inv]
  have hb_prod : b ^ n * (b ^ n) ^ (n - 1) = (b ^ n) ^ n := by
    rw [← pow_succ', show n - 1 + 1 = n by omega]
  have h_exp_eq : Real.exp (Real.log (2 * C₁) + (n : ℝ) * Real.log A₀ +
      ((n : ℝ) ^ 2 * Real.log b + (n : ℝ) * Real.log 2) - γ * b ^ n) =
      2 * C₁ * A₀ ^ n * ((b ^ n) ^ n * (2 : ℝ) ^ n) * Real.exp (-(γ * b ^ n)) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add,
      Real.exp_log (by positivity)]
    have he1 : Real.exp ((n : ℝ) * Real.log A₀) = A₀ ^ n := by
      rw [← Real.rpow_natCast A₀ n, Real.rpow_def_of_pos hA₀_pos, mul_comm]
    have he2 : Real.exp ((n : ℝ) ^ 2 * Real.log b) = (b ^ n) ^ n := by
      rw [← pow_mul, ← Real.rpow_natCast b (n * n), Real.rpow_def_of_pos hb_pos]
      congr 1; push_cast; ring
    have he3 : Real.exp ((n : ℝ) * Real.log 2) = (2 : ℝ) ^ n := by
      rw [← Real.rpow_natCast (2 : ℝ) n, Real.rpow_def_of_pos two_pos, mul_comm]
    rw [he1, he2, he3]
  simp only [Function.comp_def]; rw [div_eq_mul_inv, h2n, h_exp_eq]
  have hA_mono : A₀ ^ (n - 1) ≤ A₀ ^ n := pow_le_pow_right₀ hA₀_ge1 (Nat.sub_le n 1)
  calc B_n n * (2 : ℝ) ^ n
      ≤ 2 * (C₁ * b ^ n) * (A₀ * b ^ n) ^ (n - 1) * Real.exp (-(γ * b ^ n)) * (2 : ℝ) ^ n := by
        dsimp only [B_n]; gcongr
    _ = 2 * C₁ * A₀ ^ (n - 1) * ((b ^ n * (b ^ n) ^ (n - 1)) * (2 : ℝ) ^ n) *
          Real.exp (-(γ * b ^ n)) := by rw [mul_pow]; ring
    _ ≤ 2 * C₁ * A₀ ^ n * ((b ^ n) ^ n * (2 : ℝ) ^ n) * Real.exp (-(γ * b ^ n)) := by
        rw [hb_prod]; gcongr

private lemma dimH_superExpSingleSet_bdd_le {b c d η : ℝ} (hb : 1 < b) (hc : 1 < c)
    (hd : 1 / (b + 1) < d) (hd_half : d < 1 / 2) (hη_pos : 0 < η)
    (hη_small : (1 + 2 * η) * (1 - 2 * d) / (b - 1) - d < 0)
    (M ℓ K : ℕ) :
    dimH {x ∈ Ico (0 : ℝ) 1 |
      Irrational x ∧
      ∏ k ∈ Finset.Icc 1 M, cfDigit x k ≤ K ∧
      (∀ k, M < k → Real.log (cfDigit x k : ℝ) ≤ (1 + η) ^ (ℓ + 1) * Real.log c * b ^ k) ∧
      ∃ᶠ k in atTop, (1 + η) ^ ℓ * Real.log c * b ^ k ≤ Real.log (cfDigit x k : ℝ)} ≤
      ENNReal.ofReal d := by
  let S : Set ℝ := {x ∈ Ico (0 : ℝ) 1 |
    Irrational x ∧
    ∏ k ∈ Finset.Icc 1 M, cfDigit x k ≤ K ∧
    (∀ k, M < k → Real.log (cfDigit x k : ℝ) ≤ (1 + η) ^ (ℓ + 1) * Real.log c * b ^ k) ∧
    ∃ᶠ k in atTop, (1 + η) ^ ℓ * Real.log c * b ^ k ≤ Real.log (cfDigit x k : ℝ)}
  have hlogc_pos : 0 < Real.log c := Real.log_pos hc
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hb1_pos : 0 < b - 1 := sub_pos.mpr hb
  have hd_pos : 0 < d := lt_trans (by positivity) hd
  let L₀ : ℝ := (1 + η) ^ ℓ * Real.log c
  have hL₀_pos : 0 < L₀ := by positivity
  let R_of (n : ℕ) : ℝ := Real.exp (L₀ * b ^ n)
  let Q_of (n : ℕ) : ℝ := Real.exp ((1 + 2 * η) * L₀ * b ^ n / (b - 1))
  let k_of (n : ℕ) := n - 1
  let J_of (n : ℕ) : ℕ := Nat.floor (Real.log (Q_of n) / Real.log 2) + 1
  let M_of (n : ℕ) : ℕ := Nat.ceil (R_of n)
  let seq_of {n j : ℕ} (a : dyadicShell (k_of n) j) : ℕ → ℕ :=
    fun m ↦ if h : 1 ≤ m ∧ m ≤ k_of n then a.val ⟨m - 1, by omega⟩ else 1
  have hK_ev : ∃ N₀ : ℕ, M + 2 ≤ N₀ ∧ ∀ n ≥ N₀, (K : ℝ) ≤ Real.exp (η * L₀ * b ^ n / (b - 1)) := by
    have hpow_top : Tendsto (fun n : ℕ ↦ Real.exp (η * L₀ * b ^ n / (b - 1))) atTop atTop :=
      Real.tendsto_exp_atTop.comp
        (((tendsto_pow_atTop_atTop_of_one_lt hb).const_mul_atTop
          (by positivity : 0 < η * L₀)).atTop_div_const hb1_pos)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hpow_top.eventually (eventually_ge_atTop (K : ℝ)))
    exact ⟨max N₁ (M + 2), le_max_right _ _, fun n hn ↦ hN₁ n ((le_max_left _ _).trans hn)⟩
  obtain ⟨N₀, hN₀_ge, hN₀_K⟩ := hK_ev
  let ι : ℕ → Type :=
    fun N ↦ Σ p : {n : ℕ // max N N₀ ≤ n}, Σ j : Fin (J_of p.val), dyadicShell (k_of p.val) j.val
  have hι_cnt : ∀ N, Countable (ι N) := fun _ ↦ inferInstance
  let t : ∀ N, ι N → Set ℝ :=
    fun _ i ↦ cylinderTailUnion (seq_of i.2.2) (k_of i.1.val) (M_of i.1.val)
  let r_rad : ℕ → ℝ≥0∞ := fun N ↦ ENNReal.ofReal (1 / R_of (max N N₀))
  have hr_rad_tend : Tendsto r_rad atTop (𝓝 0) := by
    have hpow_top : Tendsto (fun N : ℕ ↦ Real.exp (L₀ * b ^ max N N₀)) atTop atTop :=
      Real.tendsto_exp_atTop.comp
        (((tendsto_pow_atTop_atTop_of_one_lt hb).comp
          (tendsto_atTop_mono (fun N ↦ le_max_left N N₀) tendsto_id)).const_mul_atTop hL₀_pos)
    simpa [r_rad, R_of, one_div, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero.comp hpow_top)
  let γ : ℝ := -((1 + 2 * η) * (1 - 2 * d) / (b - 1) - d) * L₀
  have hγ_pos : 0 < γ := mul_pos (neg_pos.mpr hη_small) hL₀_pos
  have h_mu : μH[d] S = 0 := by
    rw [← nonpos_iff_eq_zero]
    have hle := Measure.hausdorffMeasure_le_liminf_tsum d S r_rad hr_rad_tend t ?_ ?_
    · let B_n : ℕ → ℝ := fun n ↦
        2 * (J_of n : ℝ) * (1 + (J_of n : ℝ) * Real.log 2) ^ (n - 2) * Real.exp (-(γ * b ^ n))
      have hBn_nn : ∀ n, 0 ≤ B_n n := fun n ↦ by dsimp only [B_n]; positivity
      have hBn_ser : Summable B_n := summable_bdd_shell_majorant hb hL₀_pos hη_pos hγ_pos
      have htail := tendsto_tsum_tail_zero_of_summable hBn_nn hBn_ser N₀
      have hsum_zero : Tendsto (fun N : ℕ ↦ ∑' i : ι N, Metric.ediam (t N i) ^ d) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail
          (fun _ ↦ zero_le) fun N ↦ ?_
        have h_level : ∀ p : {n : ℕ // max N N₀ ≤ n},
            (∑' (q : Σ j : Fin (J_of p.val), dyadicShell (k_of p.val) j.val),
              Metric.ediam (t N ⟨p, q⟩) ^ d) ≤ ENNReal.ofReal (B_n p.val) := by
          rintro ⟨n, hn⟩
          have hn2 : 2 ≤ n := le_trans (by omega) (hN₀_ge.trans (le_trans (le_max_right N N₀) hn))
          have hk : 1 ≤ k_of n := by dsimp only [k_of]; omega
          have h_j_bound : ∀ j : Fin (J_of n),
              (∑' a : dyadicShell (k_of n) j.val, Metric.ediam (t N ⟨⟨n, hn⟩, j, a⟩) ^ d) ≤
                ENNReal.ofReal (2 * (1 + (J_of n : ℝ) * Real.log 2) ^ (n - 2) *
                  Real.exp (-(γ * b ^ n))) := by
            intro j
            have hM_ge1 : 1 ≤ M_of n := Nat.ceil_pos.mpr (Real.exp_pos _)
            have hterm : ∀ a : dyadicShell (k_of n) j.val,
                Metric.ediam (t N ⟨⟨n, hn⟩, j, a⟩) ^ d ≤
                  ENNReal.ofReal ((2 : ℝ) ^ (-2 * (j.val : ℝ) * d) * (R_of n) ^ (-d)) := fun a ↦ by
              have hed1 : Metric.ediam (t N ⟨⟨n, hn⟩, j, a⟩) ≤
                  ENNReal.ofReal (1 / ((2 : ℝ) ^ (2 * j.val) * R_of n)) := by
                refine (ediam_tailUnion_tuple_le a.val a.property.1 hM_ge1).trans
                  (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) ?_))
                have hsq : (2 : ℝ) ^ (2 * j.val) ≤ (∏ i : Fin (k_of n), (a.val i : ℝ)) ^ 2 := by
                  rw [show 2 * j.val = j.val * 2 by ring, pow_mul]
                  exact pow_le_pow_left₀ (pow_pos two_pos j.val).le a.property.2.1 2
                exact mul_le_mul hsq (Nat.le_ceil _) (Real.exp_pos _).le (by positivity)
              refine (ENNReal.rpow_le_rpow hed1 hd_pos.le).trans_eq
                (ENNReal.ofReal_rpow_of_nonneg (by positivity) hd_pos.le) |>.trans_eq
                (congrArg ENNReal.ofReal ?_)
              have hR_pos : 0 < R_of n := Real.exp_pos _
              rw [one_div, Real.inv_rpow (by positivity),
                Real.mul_rpow (by positivity) hR_pos.le, mul_inv,
                ← Real.rpow_neg (by positivity), ← Real.rpow_neg hR_pos.le,
                ← Real.rpow_natCast (2 : ℝ) (2 * j.val), ← Real.rpow_mul two_pos.le]
              congr 2; push_cast; ring
            have hcard_le := dyadicShell_card_le (k_of n) hk j.val
            calc ∑' a : dyadicShell (k_of n) j.val, Metric.ediam (t N ⟨⟨n, hn⟩, j, a⟩) ^ d
                ≤ (Fintype.card (dyadicShell (k_of n) j.val) : ℝ≥0∞) *
                    ENNReal.ofReal ((2 : ℝ) ^ (-2 * (j.val : ℝ) * d) * (R_of n) ^ (-d)) := by
                  refine (tsum_le_tsum hterm).trans_eq ?_
                  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (j.val + 1) *
                    (1 + ((j.val + 1 : ℕ) : ℝ) * Real.log 2) ^ (k_of n - 1)) *
                  ENNReal.ofReal ((2 : ℝ) ^ (-2 * (j.val : ℝ) * d) * (R_of n) ^ (-d)) := by
                  gcongr; rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hcard_le
              _ ≤ ENNReal.ofReal (2 * (1 + (J_of n : ℝ) * Real.log 2) ^ (n - 2) *
                    Real.exp (-(γ * b ^ n))) := by
                  rw [← ENNReal.ofReal_mul (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
                  have hj_le_J : ((j.val + 1 : ℕ) : ℝ) ≤ (J_of n : ℝ) := by exact_mod_cast j.isLt
                  have h1_le : (1 + ((j.val + 1 : ℕ) : ℝ) * Real.log 2) ^ (k_of n - 1) ≤
                      (1 + (J_of n : ℝ) * Real.log 2) ^ (n - 2) := by
                    rw [show k_of n - 1 = n - 2 by dsimp only [k_of]; omega]
                    exact pow_le_pow_left₀ (by positivity) (add_le_add_right
                      (mul_le_mul_of_nonneg_right hj_le_J (Real.log_pos one_lt_two).le) 1) (n - 2)
                  have h2_pow : (2 : ℝ) ^ (j.val + 1) * (2 : ℝ) ^ (-2 * (j.val : ℝ) * d) *
                      (R_of n) ^ (-d) ≤ 2 * Real.exp (-(γ * b ^ n)) := by
                    have h2j_eq : (2 : ℝ) ^ (j.val + 1) * (2 : ℝ) ^ (-2 * (j.val : ℝ) * d) =
                        2 * (2 : ℝ) ^ ((j.val : ℝ) * (1 - 2 * d)) := by
                      rw [pow_succ', ← Real.rpow_natCast (2 : ℝ) j.val, mul_assoc,
                        ← Real.rpow_add two_pos]; congr 2; ring
                    have h2j_le_Q :
                        (2 : ℝ) ^ ((j.val : ℝ) * (1 - 2 * d)) ≤ (Q_of n) ^ (1 - 2 * d) := by
                      have hlogQ_nn : 0 ≤ Real.log (Q_of n) / Real.log 2 := by
                        dsimp only [Q_of]; rw [Real.log_exp]
                        exact div_nonneg (div_nonneg
                          (mul_nonneg (by positivity) (pow_nonneg hb_pos.le n)) hb1_pos.le)
                          (Real.log_pos one_lt_two).le
                      have hj_le_log :=
                        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)).trans (Nat.floor_le hlogQ_nn)
                      have h2j_le_Q0 : (2 : ℝ) ^ (j.val : ℝ) ≤ Q_of n := by
                        rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos two_pos _) (Real.exp_pos _),
                          Real.log_rpow two_pos]
                        exact (le_div_iff₀ (Real.log_pos one_lt_two)).mp hj_le_log
                      rw [Real.rpow_mul two_pos.le]
                      exact Real.rpow_le_rpow
                        (Real.rpow_nonneg two_pos.le _) h2j_le_Q0 (by linarith)
                    have hQR_eq : (Q_of n) ^ (1 - 2 * d) * (R_of n) ^ (-d) =
                        Real.exp (-(γ * b ^ n)) := by
                      dsimp only [Q_of, R_of, γ]
                      rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]; congr 1; ring
                    rw [h2j_eq, mul_assoc, ← hQR_eq]
                    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2j_le_Q
                      (Real.rpow_nonneg (Real.exp_pos _).le _)) two_pos.le
                  calc (2 : ℝ) ^ (j.val + 1) *
                          (1 + ((j.val + 1 : ℕ) : ℝ) * Real.log 2) ^ (k_of n - 1) *
                          ((2 : ℝ) ^ (-2 * (j.val : ℝ) * d) * (R_of n) ^ (-d))
                      = ((2 : ℝ) ^ (j.val + 1) * (2 : ℝ) ^ (-2 * (j.val : ℝ) * d) *
                          (R_of n) ^ (-d)) *
                          (1 + ((j.val + 1 : ℕ) : ℝ) * Real.log 2) ^ (k_of n - 1) := by ring
                    _ ≤ (2 * Real.exp (-(γ * b ^ n))) *
                          (1 + (J_of n : ℝ) * Real.log 2) ^ (n - 2) :=
                        mul_le_mul h2_pow h1_le (by positivity) (by positivity)
                    _ = 2 * (1 + (J_of n : ℝ) * Real.log 2) ^ (n - 2) *
                          Real.exp (-(γ * b ^ n)) := by ring
          calc ∑' (q : Σ j : Fin (J_of n), dyadicShell (k_of n) j.val),
                  Metric.ediam (t N ⟨⟨n, hn⟩, q⟩) ^ d
              ≤ ∑ _j : Fin (J_of n), ENNReal.ofReal
                  (2 * (1 + (J_of n : ℝ) * Real.log 2) ^ (n - 2) * Real.exp (-(γ * b ^ n))) := by
                rw [tsum_sigma', tsum_fintype]; exact Finset.sum_le_sum fun j _ ↦ h_j_bound j
            _ = ENNReal.ofReal (B_n n) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
                congr 1; dsimp only [B_n]; ring
        rw [tsum_sigma']
        exact tsum_le_tsum h_level
      exact hle.trans_eq hsum_zero.liminf_eq
    · refine Eventually.of_forall fun N ⟨⟨n, hn⟩, j, a⟩ ↦ ?_
      have hM_ge1 : 1 ≤ M_of n := Nat.ceil_pos.mpr (Real.exp_pos _)
      have hed := ediam_tailUnion_tuple_le a.val a.property.1 hM_ge1
      refine hed.trans (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (Real.exp_pos _) ?_))
      have hP_ge1 : 1 ≤ ∏ i : Fin (k_of n), (a.val i : ℝ) := by
        have hnat : 1 ≤ ∏ i : Fin (k_of n), a.val i := Finset.one_le_prod fun i _ ↦ a.property.1 i
        simpa only [Nat.cast_prod, Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr hnat
      have hR_le : R_of (max N N₀) ≤ (M_of n : ℝ) :=
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hb.le hn) hL₀_pos.le)).trans (Nat.le_ceil _)
      have hsq : 1 ≤ (∏ i : Fin (k_of n), (a.val i : ℝ)) ^ 2 := by nlinarith
      exact hR_le.trans (le_mul_of_one_le_left (by positivity) hsq)
    · refine Eventually.of_forall fun N x hxS ↦ ?_
      obtain ⟨hx0, hirr, hprodK, hup, hfreq⟩ := hxS
      obtain ⟨n, hn_ge, hn_lo⟩ := ((eventually_ge_atTop (max N N₀)).and_frequently hfreq).exists
      have hn2 : M + 2 ≤ n := hN₀_ge.trans (le_trans (le_max_right N N₀) hn_ge)
      let a_tup : Fin (k_of n) → ℕ := fun i ↦ cfDigit x (i.val + 1)
      have ha_pos : ∀ i, 1 ≤ a_tup i :=
        fun i ↦ (irrational_iff_forall_one_le_cfDigit hx0).mp hirr (i.val + 1) (Nat.succ_pos i.val)
      obtain ⟨j, hj_lo, hj_hi⟩ := mem_dyadic_shell_exists a_tup ha_pos
      have hP_le_Q : ∏ i : Fin (k_of n), (a_tup i : ℝ) ≤ Q_of n := by
        have hK_le : (K : ℝ) ≤ Real.exp (η * L₀ * b ^ n / (b - 1)) :=
          hN₀_K n ((le_max_right N N₀).trans hn_ge)
        have hkn_eq : k_of n = n - 1 := rfl
        have hprod_split : ∏ i : Fin (k_of n), (a_tup i : ℝ) =
            (∏ m ∈ Finset.Icc 1 M, (cfDigit x m : ℝ)) *
              ∏ m ∈ Finset.Icc (M + 1) (k_of n), (cfDigit x m : ℝ) := by
          have hIcc : Finset.Icc 1 (k_of n) = Finset.Icc 1 M ∪ Finset.Icc (M + 1) (k_of n) := by
            ext m; simp only [Finset.mem_Icc, Finset.mem_union]
            have : M + 1 ≤ k_of n := by omega
            omega
          have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) (k_of n)) :=
            Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by rw [Finset.mem_Icc] at hm1 hm2; omega
          have h_univ : ∏ i : Fin (k_of n), (a_tup i : ℝ) =
              ∏ m ∈ Finset.Icc 1 (k_of n), (cfDigit x m : ℝ) := by
            rw [Fin.prod_univ_eq_prod_range (fun m ↦ (cfDigit x (m + 1) : ℝ)),
              show Finset.Icc 1 (k_of n) = Finset.Ico 1 (k_of n + 1) from rfl,
              Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
            exact Finset.prod_congr rfl fun m _ ↦ by rw [add_comm m 1]
          rw [h_univ, hIcc, Finset.prod_union hdisj]
        have h_head_le : ∏ m ∈ Finset.Icc 1 M, (cfDigit x m : ℝ) ≤ (K : ℝ) := by
          simpa only [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr hprodK
        have h_tail_le : ∏ m ∈ Finset.Icc (M + 1) (k_of n), (cfDigit x m : ℝ) ≤
            Real.exp ((1 + η) * L₀ * b ^ n / (b - 1)) := by
          have htail_pos : 0 < ∏ m ∈ Finset.Icc (M + 1) (k_of n), (cfDigit x m : ℝ) :=
            Finset.prod_pos fun m hm ↦ Nat.cast_pos.mpr
              ((irrational_iff_forall_one_le_cfDigit hx0).mp hirr m (by
                rw [Finset.mem_Icc] at hm; omega))
          rw [← Real.log_le_log_iff htail_pos (Real.exp_pos _), Real.log_exp,
            Real.log_prod fun m hm ↦ (Nat.cast_pos.mpr
              ((irrational_iff_forall_one_le_cfDigit hx0).mp hirr m (by
                rw [Finset.mem_Icc] at hm; omega))).ne']
          have hsum_le : ∑ m ∈ Finset.Icc (M + 1) (k_of n), Real.log (cfDigit x m : ℝ) ≤
              ((1 + η) * L₀) * ∑ m ∈ Finset.Icc (M + 1) (k_of n), b ^ m := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun m hm ↦ ?_
            rw [Finset.mem_Icc] at hm
            exact (hup m (by omega)).trans_eq (by dsimp only [L₀]; rw [pow_succ']; ring)
          have hgeom_le : ∑ m ∈ Finset.Icc (M + 1) (k_of n), b ^ m ≤ b ^ n / (b - 1) := by
            have hkn1 : k_of n + 1 = n := by dsimp only [k_of]; omega
            refine (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Icc_subset_Icc (Nat.succ_pos M) le_rfl)
              fun _ _ _ ↦ pow_nonneg hb_pos.le _).trans ?_
            rw [sum_Icc_one_pow_eq hb, hkn1]
            exact div_le_div_of_nonneg_right (by linarith) hb1_pos.le
          exact hsum_le.trans ((mul_le_mul_of_nonneg_left hgeom_le (by positivity)).trans_eq
            (by ring))
        calc ∏ i : Fin (k_of n), (a_tup i : ℝ)
            = (∏ m ∈ Finset.Icc 1 M, (cfDigit x m : ℝ)) *
                ∏ m ∈ Finset.Icc (M + 1) (k_of n), (cfDigit x m : ℝ) := hprod_split
          _ ≤ Real.exp (η * L₀ * b ^ n / (b - 1)) * Real.exp ((1 + η) * L₀ * b ^ n / (b - 1)) :=
              mul_le_mul (h_head_le.trans hK_le) h_tail_le (by positivity) (by positivity)
          _ = Q_of n := by rw [← Real.exp_add]; dsimp only [Q_of]; congr 1; ring
      have hj_lt_J : j < J_of n := by
        have h_log_le : (j : ℝ) ≤ Real.log (Q_of n) / Real.log 2 := by
          rw [le_div_iff₀ (Real.log_pos one_lt_two)]
          calc (j : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ j) := (Real.log_pow 2 j).symm
            _ ≤ Real.log (Q_of n) := Real.log_le_log (pow_pos two_pos j) (hj_lo.trans hP_le_Q)
        exact Nat.lt_succ_of_le (Nat.le_floor h_log_le)
      refine mem_iUnion.mpr ⟨⟨⟨n, hn_ge⟩, ⟨j, hj_lt_J⟩, ⟨a_tup, ha_pos, hj_lo, hj_hi⟩⟩, ?_⟩
      have hM_le_dig : M_of n ≤ cfDigit x (k_of n + 1) := by
        rw [show k_of n + 1 = n by dsimp only [k_of]; omega]
        have hdig_pos : (0 : ℝ) < cfDigit x n :=
          Nat.cast_pos.mpr ((irrational_iff_forall_one_le_cfDigit hx0).mp hirr n (by omega))
        exact Nat.ceil_le.mpr ((Real.le_log_iff_exp_le hdig_pos).mp hn_lo)
      simpa [t, seq_of, a_tup] using mem_tailUnion_of_cfDigit_ge x hx0 hirr hM_le_dig
  let d₀ : ℝ≥0 := ⟨d, hd_pos.le⟩
  have hne : μH[d₀] S ≠ ⊤ := by change μH[d] S ≠ ⊤; rw [h_mu]; exact ENNReal.zero_ne_top
  exact (dimH_le_of_hausdorffMeasure_ne_top hne).trans_eq
    (ENNReal.ofReal_eq_coe_nnreal hd_pos.le).symm

private lemma dimH_superExpSingleSet_le {b c : ℝ} (hb : 1 < b) (hc : 1 < c) :
    dimH (superExpSingleSet b c) ≤ ENNReal.ofReal (1 / (b + 1)) := by
  have hc_pos : 0 < c := zero_lt_one.trans hc
  have hlogc_pos : 0 < Real.log c := Real.log_pos hc
  have hdim_lt_half : 1 / (b + 1) < 1 / 2 := by
    rw [one_div_lt_one_div (by linarith) zero_lt_two]; linarith
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let d : ℝ := min (1 / (b + 1) + (ε : ℝ)) ((1 / (b + 1) + 1 / 2) / 2)
  have hd_gt : 1 / (b + 1) < d := lt_min (lt_add_of_pos_right _ (NNReal.coe_pos.mpr hε))
    (by linarith)
  have hd_half : d < 1 / 2 := (min_le_right _ _).trans_lt (by linarith)
  have hd_le_eps : d ≤ 1 / (b + 1) + (ε : ℝ) := min_le_left _ _
  let δ : ℝ := (b + 1) * d - 1
  have hδ_pos : 0 < δ := by
    have : 1 < (b + 1) * d := by
      calc 1 = (b + 1) * (1 / (b + 1)) := by field_simp [(by linarith : b + 1 ≠ 0)]
        _ < (b + 1) * d := mul_lt_mul_of_pos_left hd_gt (by linarith)
    linarith
  let η : ℝ := δ / (4 * (1 - 2 * d))
  have hη_pos : 0 < η := div_pos hδ_pos (mul_pos (by norm_num) (by linarith))
  have hη_small : (1 + 2 * η) * (1 - 2 * d) / (b - 1) - d < 0 := by
    have hmul : 2 * η * (1 - 2 * d) = δ / 2 := by
      dsimp only [η]; field_simp [(by linarith : 1 - 2 * d ≠ 0)]; ring
    rw [sub_lt_zero, div_lt_iff₀ (sub_pos.mpr hb)]; dsimp only [δ] at hmul ⊢; linarith
  let U : Set ℝ := {x ∈ Ico (0 : ℝ) 1 |
    Irrational x ∧ ∀ R : ℕ, ∃ᶠ k in atTop, (R : ℝ) * b ^ k ≤ Real.log (cfDigit x k : ℝ)}
  let B : ℕ × ℕ × ℕ → Set ℝ := fun ⟨M, ℓ, K⟩ ↦ {x ∈ Ico (0 : ℝ) 1 |
    Irrational x ∧
    ∏ k ∈ Finset.Icc 1 M, cfDigit x k ≤ K ∧
    (∀ k, M < k → Real.log (cfDigit x k : ℝ) ≤ (1 + η) ^ (ℓ + 1) * Real.log c * b ^ k) ∧
    ∃ᶠ k in atTop, (1 + η) ^ ℓ * Real.log c * b ^ k ≤ Real.log (cfDigit x k : ℝ)}
  have hcov : superExpSingleSet b c ⊆ U ∪ ⋃ p : ℕ × ℕ × ℕ, B p := by
    intro x hx; have hirr := irrational_of_mem_superExpSingleSet hc_pos hx
    by_cases hU : ∀ R : ℕ, ∃ᶠ k in atTop, (R : ℝ) * b ^ k ≤ Real.log (cfDigit x k : ℝ)
    · exact Or.inl ⟨hx.1, hirr, hU⟩
    · refine Or.inr (mem_iUnion.mpr ?_); push Not at hU; obtain ⟨R, hR⟩ := hU
      have hℓ_bd : ∃ L : ℕ, ¬ ∃ᶠ k in atTop,
          (1 + η) ^ L * Real.log c * b ^ k ≤ Real.log (cfDigit x k : ℝ) := by
        have hpow_top : Tendsto (fun L : ℕ ↦ (1 + η) ^ L * Real.log c) atTop atTop :=
          (tendsto_pow_atTop_atTop_of_one_lt (by linarith)).atTop_mul_const hlogc_pos
        obtain ⟨L, hL⟩ := tendsto_atTop_atTop.mp hpow_top (R : ℝ)
        refine ⟨L, fun hfreq ↦ ?_⟩
        obtain ⟨k, hk1, hk2⟩ := (hfreq.and_eventually hR).exists
        have : (R : ℝ) * b ^ k ≤ Real.log (cfDigit x k : ℝ) :=
          (mul_le_mul_of_nonneg_right (hL L le_rfl) (pow_pos (zero_lt_one.trans hb) k).le).trans hk1
        exact (not_le_of_gt hk2) this
      have h0 : ∃ᶠ k in atTop, (1 + η) ^ 0 * Real.log c * b ^ k ≤ Real.log (cfDigit x k : ℝ) := by
        refine hx.2.mono fun k hk ↦ ?_
        have := Real.log_le_log (Real.rpow_pos_of_pos hc_pos _) hk
        rw [Real.log_rpow hc_pos] at this; simpa [mul_comm (b ^ k) (Real.log c)] using this
      classical
      let L₀ := Nat.find hℓ_bd
      have hspec : ¬ ∃ᶠ k in atTop,
          (1 + η) ^ L₀ * Real.log c * b ^ k ≤ Real.log (cfDigit x k : ℝ) := Nat.find_spec hℓ_bd
      have hL₀_pos : 0 < L₀ := by
        rcases Nat.eq_zero_or_pos L₀ with h0' | hpos
        · rw [h0'] at hspec; exact absurd h0 hspec
        · exact hpos
      let ℓ := L₀ - 1
      have hℓ_freq : ∃ᶠ k in atTop,
          (1 + η) ^ ℓ * Real.log c * b ^ k ≤ Real.log (cfDigit x k : ℝ) := by
        by_contra hnot; have := Nat.find_min' hℓ_bd hnot; omega
      have hℓ1_ev : ∀ᶠ k in atTop,
          Real.log (cfDigit x k : ℝ) < (1 + η) ^ (ℓ + 1) * Real.log c * b ^ k := by
        rw [show L₀ = ℓ + 1 by omega, Filter.not_frequently] at hspec
        exact hspec.mono fun _ h ↦ lt_of_not_ge h
      obtain ⟨M, hM⟩ := eventually_atTop.mp hℓ1_ev
      exact ⟨⟨M, ℓ, ∏ k ∈ Finset.Icc 1 M, cfDigit x k⟩,
        hx.1, hirr, le_rfl, fun k hk ↦ (hM k hk.le).le, hℓ_freq⟩
  calc dimH (superExpSingleSet b c)
      ≤ dimH (U ∪ ⋃ p : ℕ × ℕ × ℕ, B p) := dimH_mono hcov
    _ = max (dimH U) (⨆ p : ℕ × ℕ × ℕ, dimH (B p)) := by rw [dimH_union, dimH_iUnion]
    _ ≤ ENNReal.ofReal d := max_le (dimH_superExpSingleSet_unbdd_le hb hd_gt)
        (iSup_le fun ⟨M, ℓ, K⟩ ↦ dimH_superExpSingleSet_bdd_le hb hc hd_gt hd_half hη_pos
          hη_small M ℓ K)
    _ ≤ ENNReal.ofReal (1 / (b + 1) + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hd_le_eps
    _ = ENNReal.ofReal (1 / (b + 1)) + ε := by
        rw [ENNReal.ofReal_add (by positivity) ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- **Łuczak's theorem (everywhere super-exponential growth)**: for any `1 < b` and `1 < c`,
`dimH (allSuperExpSingleSet b c) = ENNReal.ofReal (1 / (b + 1))`. -/
theorem dimH_allSuperExpSingleSet {b c : ℝ} (hb : 1 < b) (hc : 1 < c) :
    dimH (allSuperExpSingleSet b c) = ENNReal.ofReal (1 / (b + 1)) :=
  le_antisymm ((dimH_mono (allSuperExpSingleSet_subset_superExpSingleSet b c)).trans
    (dimH_superExpSingleSet_le hb hc)) (dimH_allSuperExpSingleSet_ge hb hc)

/-- **Łuczak's theorem (limsup super-exponential growth)**: for any `1 < b` and `1 < c`,
`dimH (superExpSingleSet b c) = ENNReal.ofReal (1 / (b + 1))`. -/
theorem dimH_superExpSingleSet {b c : ℝ} (hb : 1 < b) (hc : 1 < c) :
    dimH (superExpSingleSet b c) = ENNReal.ofReal (1 / (b + 1)) :=
  le_antisymm (dimH_superExpSingleSet_le hb hc) ((dimH_allSuperExpSingleSet_ge hb hc).trans
    (dimH_mono (allSuperExpSingleSet_subset_superExpSingleSet b c)))

/-- Equality of Hausdorff dimensions for the limsup and everywhere super-exponential sets
(`1 < b`, `1 < c`). -/
theorem dimH_superExpSingleSet_eq_dimH_allSuperExpSingleSet {b c : ℝ}
    (hb : 1 < b) (hc : 1 < c) :
    dimH (superExpSingleSet b c) = dimH (allSuperExpSingleSet b c) := by
  rw [dimH_superExpSingleSet hb hc, dimH_allSuperExpSingleSet hb hc]

end LuczakDimension

/-! ### Concrete Evaluation and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Concrete evaluation of Łuczak's theorem at `b = 2`, `c = 2`:
`dimH (superExpSingleSet 2 2) = ENNReal.ofReal (1 / 3)`. -/
theorem dimH_superExpSingleSet_two_exp :
    dimH (superExpSingleSet 2 2) = ENNReal.ofReal (1 / 3) := by
  simpa [show (1 : ℝ) / (2 + 1) = 1 / 3 by norm_num] using
    dimH_superExpSingleSet (b := 2) (c := 2) one_lt_two one_lt_two

/-- Concrete evaluation of the Fan–Liao–Wang–Wu band theorem at linear growth `s n = n + 3` and
band multiplier `N = 2`: `dimH (cfBandSet (fun n ↦ n + 3) 2) = ENNReal.ofReal (1 / 2)`. -/
theorem dimH_cfBandSet_linear :
    dimH (cfBandSet (fun n ↦ n + 3) 2) = ENNReal.ofReal (1 / 2) := by
  let s : ℕ → ℕ := fun n ↦ n + 3
  have hs3 : ∀ n, 1 ≤ n → 3 ≤ s n := fun n _ ↦ by dsimp only [s]; omega
  have hs_top : Tendsto s atTop atTop :=
    tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun n hn ↦ by dsimp only [s]; omega⟩
  rw [dimH_cfBandSet_eq_ofReal_liminf hs3 hs_top le_rfl]
  have hlim : Tendsto (cfBandRatio s) atTop (𝓝 (1 / 2)) := by
    have hlog_inv : Tendsto (fun n : ℕ ↦
        Real.log (s (n + 1) : ℝ) / Real.log (∏ k ∈ Finset.Icc 1 n, (s k : ℝ))) atTop (𝓝 0) := by
      have h_le : ∀ᶠ n : ℕ in atTop,
          0 ≤ Real.log (s (n + 1) : ℝ) / Real.log (∏ k ∈ Finset.Icc 1 n, (s k : ℝ)) ∧
          Real.log (s (n + 1) : ℝ) / Real.log (∏ k ∈ Finset.Icc 1 n, (s k : ℝ)) ≤
            Real.log ((n + 4 : ℕ) : ℝ) / ((n : ℝ) * Real.log 3) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hP_pos : (3 : ℝ) ^ n ≤ ∏ k ∈ Finset.Icc 1 n, (s k : ℝ) := by
          have h1 : ∏ k ∈ Finset.Icc 1 n, (3 : ℝ) ≤ ∏ k ∈ Finset.Icc 1 n, (s k : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num)
              fun k hk ↦ by exact_mod_cast hs3 k (Finset.mem_Icc.mp hk).1
          simpa [Finset.prod_const, Nat.card_Icc] using h1
        have hlogP_lo : (n : ℝ) * Real.log 3 ≤ Real.log (∏ k ∈ Finset.Icc 1 n, (s k : ℝ)) := by
          calc (n : ℝ) * Real.log 3 = Real.log ((3 : ℝ) ^ n) := (Real.log_pow 3 n).symm
            _ ≤ Real.log (∏ k ∈ Finset.Icc 1 n, (s k : ℝ)) := Real.log_le_log (by positivity) hP_pos
        have hlogP_pos : 0 < (n : ℝ) * Real.log 3 :=
          mul_pos (Nat.cast_pos.mpr hn) (Real.log_pos (by norm_num))
        have hs1_nn : 0 ≤ Real.log (s (n + 1) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast le_trans (by omega) (hs3 (n + 1) (Nat.succ_pos n)))
        exact ⟨div_nonneg hs1_nn (lt_of_lt_of_le hlogP_pos hlogP_lo).le,
          div_le_div_of_nonneg_left hs1_nn hlogP_pos hlogP_lo⟩
      have h_rhs_zero : Tendsto (fun n : ℕ ↦
          Real.log ((n + 4 : ℕ) : ℝ) / ((n : ℝ) * Real.log 3)) atTop (𝓝 0) := by
        have h_iso := (Real.isLittleO_log_id_atTop).comp_tendsto
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 4))
        have h_id_ratio : Tendsto (fun n : ℕ ↦ ((n + 4 : ℕ) : ℝ) / ((n : ℝ) * Real.log 3))
            atTop (𝓝 (1 / Real.log 3)) := by
          have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 4) / (n : ℝ)) atTop (𝓝 1) := by
            have hinv : Tendsto (fun n : ℕ ↦ (4 : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 0) :=
              (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (4 : ℝ)
                |>.trans_eq (by rw [mul_zero])
            have hadd : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (4 : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 1) := by
              simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
            refine hadd.congr' (Eventually.mono (eventually_ge_atTop 1) fun n hn ↦ ?_)
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hn0]
          exact (h1.div_const (Real.log 3)).congr fun n ↦ by push_cast; ring
        have hmul := h_iso.tendsto_div_nhds_zero.mul h_id_ratio
        rw [zero_mul] at hmul
        refine hmul.congr' (Eventually.mono (eventually_ge_atTop 1) fun n hn ↦ ?_)
        have hn4 : ((n + 4 : ℕ) : ℝ) ≠ 0 := by positivity
        simp only [Function.comp_def, id_eq]; field_simp [hn4]
      exact squeeze_zero' (h_le.mono fun _ h ↦ h.1) (h_le.mono fun _ h ↦ h.2) h_rhs_zero
    have hinv_tend : Tendsto (fun n : ℕ ↦
        2 + Real.log (s (n + 1) : ℝ) / Real.log (∏ k ∈ Finset.Icc 1 n, (s k : ℝ))) atTop (𝓝 2) :=
      by simpa using (tendsto_const_nhds (x := (2 : ℝ))).add hlog_inv
    have hrecip : Tendsto (fun n : ℕ ↦
        (2 + Real.log (s (n + 1) : ℝ) / Real.log (∏ k ∈ Finset.Icc 1 n, (s k : ℝ)))⁻¹)
        atTop (𝓝 (1 / 2)) := by
      simpa only [one_div] using hinv_tend.inv₀ (by norm_num : (2 : ℝ) ≠ 0)
    refine hrecip.congr' (Eventually.mono (eventually_ge_atTop 1) fun n hn ↦ ?_)
    have hP_pos : (3 : ℝ) ^ n ≤ ∏ k ∈ Finset.Icc 1 n, (s k : ℝ) := by
      have h1 : ∏ k ∈ Finset.Icc 1 n, (3 : ℝ) ≤ ∏ k ∈ Finset.Icc 1 n, (s k : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num)
          fun k hk ↦ by exact_mod_cast hs3 k (Finset.mem_Icc.mp hk).1
      simpa [Finset.prod_const, Nat.card_Icc] using h1
    have hL_pos : Real.log (∏ k ∈ Finset.Icc 1 n, (s k : ℝ)) ≠ 0 :=
      (Real.log_pos (lt_of_lt_of_le (one_lt_pow₀ (by norm_num) (by omega)) hP_pos)).ne'
    rw [cfBandRatio_def, inv_eq_one_div]; field_simp [hL_pos]
  rw [hlim.liminf_eq]

/-- Sharpness witness for Łuczak's theorem: at boundary `c = 1` (with `b = 2`),
`superExpSingleSet 2 1 = Ico 0 1 ∩ {x | ∃ᶠ n, 1 ≤ cfDigit x n}` has full dimension `1`,
showing `1 < c` cannot be weakened to `1 ≤ c`. -/
theorem dimH_superExpSingleSet_boundary_c_one : dimH (superExpSingleSet 2 1) = 1 := by
  have heq : superExpSingleSet 2 1 = {x ∈ Ico (0 : ℝ) 1 | Irrational x} := by
    ext x; simp only [mem_superExpSingleSet_iff, Real.one_rpow, Nat.one_le_cast, mem_sep_iff]
    exact ⟨fun ⟨hx0, hfreq⟩ ↦ ⟨hx0, (irrational_iff_frequently_one_le_cfDigit hx0).mpr hfreq⟩,
      fun ⟨hx0, hirr⟩ ↦ ⟨hx0, (irrational_iff_frequently_one_le_cfDigit hx0).mp hirr⟩⟩
  rw [heq]
  have hsub_le : dimH {x ∈ Ico (0 : ℝ) 1 | Irrational x} ≤ 1 :=
    (dimH_mono (Set.subset_univ _)).trans Real.dimH_univ.le
  have hvol : volume {x ∈ Ico (0 : ℝ) 1 | Irrational x} = 1 := by
    have hdiff_eq : {x ∈ Ico (0 : ℝ) 1 | Irrational x} =
        Ico (0 : ℝ) 1 \ Set.range ((↑) : ℚ → ℝ) := by
      ext x; simp only [Set.mem_sdiff, mem_sep_iff, Irrational]
    have hnull : volume (Set.range ((↑) : ℚ → ℝ)) = 0 :=
      Set.Countable.measure_zero (Set.countable_range _) _
    rw [hdiff_eq, MeasureTheory.measure_sdiff_null hnull, Real.volume_Ico]; norm_num
  refine le_antisymm hsub_le ?_
  have hH : μH[(1 : ℝ≥0)] {x ∈ Ico (0 : ℝ) 1 | Irrational x} ≠ 0 := by
    change μH[(1 : ℝ)] {x ∈ Ico (0 : ℝ) 1 | Irrational x} ≠ 0
    rw [hausdorffMeasure_real, hvol]; exact one_ne_zero
  simpa only [ENNReal.coe_one] using le_dimH_of_hausdorffMeasure_ne_zero hH

/-- Sharpness witness for the band theorem: at `N = 1`, `cfBandSet s 1 = ∅` has Hausdorff
dimension `0`, showing `N ≥ 2` (or `N > 1`) is essential. -/
theorem cfBandSet_one_eq_empty (s : ℕ → ℕ) : cfBandSet s 1 = ∅ := by
  ext x; simp only [mem_cfBandSet_iff, one_mul, mem_empty_iff_false, iff_false, not_and]
  intro _ h; have := h 1 le_rfl; linarith

end Witnesses

end GenContFract
