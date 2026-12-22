module

public import PaperLib.Analysis.ScatteringDispersionEstimates.VanDerCorput
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Non-Monotone First-Order and All-Order Van der Corput Bounds

This module extends `PaperLib.Analysis.ScatteringDispersionEstimates.VanDerCorput` with
non-monotone first-derivative oscillatory integral bounds, inductive all-order ($k \ge 2$)
Van der Corput stationary-phase estimates, Banach-valued $C^1$ amplitude corollaries, and
cubic/non-monotone/flat-phase sharpness witnesses on compact intervals.

## Main declarations

- `MeasureTheory.norm_oscillatoryIntervalIntegral_one_le_of_abs_derivWithin_ge`,
  `MeasureTheory.norm_oscillatoryIntervalIntegral_one_le_of_abs_deriv_ge`: non-monotone
  first-derivative Van der Corput bounds for pure-phase integrals.
- `MeasureTheory.norm_oscillatoryIntervalIntegral_one_le_of_iteratedDerivWithin_ge`,
  `MeasureTheory.norm_oscillatoryIntervalIntegral_one_le_of_iteratedDeriv_ge`: all-order ($k \ge 2$)
  Van der Corput bounds with constant $2^{k + 1} (|\xi| \mu)^{-1/k}$.
- `MeasureTheory.norm_oscillatoryIntervalIntegral_le_of_contDiffOn_amplitude`,
  `MeasureTheory.norm_oscillatoryIntervalIntegral_le_of_contDiff_amplitude`: $C^1$ Banach-valued
  amplitude lifting from uniform subinterval primitive bounds.
- `MeasureTheory.norm_oscillatoryIntervalIntegral_le_of_abs_derivWithin_ge`,
  `MeasureTheory.norm_oscillatoryIntervalIntegral_le_of_abs_deriv_ge`,
  `MeasureTheory.norm_oscillatoryIntervalIntegral_le_of_iteratedDerivWithin_ge`,
  `MeasureTheory.norm_oscillatoryIntervalIntegral_le_of_iteratedDeriv_ge`: Banach-valued $C^1$
  amplitude Van der Corput estimates for non-monotone $k = 1$ and all-order $k \ge 2$ phases.
- `MeasureTheory.norm_oscillatoryIntervalIntegral_cubic_one_le`,
  `MeasureTheory.exists_cubic_phase_iteratedDeriv_three_witness`,
  `MeasureTheory.norm_oscillatoryIntervalIntegral_nonmonotone_cubic_one_le`,
  `MeasureTheory.not_exists_oscillatoryIntervalIntegral_zero_phase_rpow_le`: positive cubic
  ($k = 3$) and non-monotone ($k = 1$) decay witnesses and flat-phase all-order sharpness witness.

## References

* Benjamin B. Bruce, Malabika Pramanik, *Two-point patterns determined by curves*,
  arXiv:2304.02882 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Topology ContDiff Interval

namespace MeasureTheory

/-! ### Internal calculus and subinterval-splitting helpers -/

private lemma iteratedDerivWithin_subset_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {s t : Set ℝ} {f : ℝ → F} {x : ℝ}
    (hst : s ⊆ t) (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    (hf : ContDiffOn ℝ n f t) (hx : x ∈ s) :
    iteratedDerivWithin n f s x = iteratedDerivWithin n f t x := by
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset hst hs ht hf hx]

private lemma const_sign_of_abs_ge_Icc {f : ℝ → ℝ} {a b m : ℝ}
    (hab : a ≤ b) (hm : 0 < m) (hf : ContinuousOn f (Set.Icc a b))
    (hge : ∀ x ∈ Set.Icc a b, m ≤ |f x|) :
    (∀ x ∈ Set.Icc a b, m ≤ f x) ∨ (∀ x ∈ Set.Icc a b, f x ≤ -m) := by
  have hpos : ∀ {g : ℝ → ℝ}, ContinuousOn g (Set.Icc a b) →
      (∀ x ∈ Set.Icc a b, m ≤ |g x|) → m ≤ g a → ∀ x ∈ Set.Icc a b, m ≤ g x := by
    intro g hg hgm hga x hx
    rcases le_abs'.mp (hgm x hx) with hx' | hx'
    · exfalso
      have h0 : (0 : ℝ) ∈ Set.Icc (g x) (g a) := ⟨by linarith, by linarith⟩
      obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' hx.1
        (hg.mono (Set.Icc_subset_Icc_right hx.2)) h0
      have hcm := hgm c ⟨hc_mem.1, hc_mem.2.trans hx.2⟩
      rw [hc_eq, abs_zero] at hcm
      linarith
    · exact hx'
  rcases le_abs'.mp (hge a ⟨le_rfl, hab⟩) with ha | ha
  · refine Or.inr fun x hx ↦ ?_
    have hnx := hpos (g := fun y ↦ -f y) hf.neg
      (fun y hy ↦ by simpa only [abs_neg] using hge y hy) (by linarith) x hx
    linarith
  · exact Or.inl (hpos hf hge ha)

private lemma continuousOn_exp_phase_Icc {ϕ : ℝ → ℝ} {a b : ℝ} (ξ : ℝ)
    (hϕ : ContinuousOn ϕ (Set.Icc a b)) :
    ContinuousOn (fun x ↦ Complex.exp (((ξ * ϕ x : ℝ) : ℂ) * Complex.I)) (Set.Icc a b) :=
  Complex.continuous_exp.comp_continuousOn
    ((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.mul hϕ)).mul continuousOn_const)

private lemma norm_oscillatoryIntervalIntegral_one_le_split3
    {ϕ : ℝ → ℝ} {ξ a c₁ c₂ b : ℝ}
    (hϕ : ContinuousOn ϕ (Set.Icc a b))
    (hac₁ : a ≤ c₁) (hc₁c₂ : c₁ ≤ c₂) (hc₂b : c₂ ≤ b) :
    ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ a b‖ ≤
      ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ a c₁‖ +
        ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ c₁ c₂‖ +
        ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ c₂ b‖ := by
  have hg_cont : ContinuousOn
      (fun x ↦ Complex.exp (((ξ * ϕ x : ℝ) : ℂ) * Complex.I) • (1 : ℂ)) (Set.Icc a b) :=
    (continuousOn_exp_phase_Icc ξ hϕ).smul continuousOn_const
  have hac₂ : a ≤ c₂ := hac₁.trans hc₁c₂
  have hint₁ : IntervalIntegrable _ volume a c₁ :=
    (hg_cont.mono (Set.Icc_subset_Icc_right (hc₁c₂.trans hc₂b))).intervalIntegrable_of_Icc hac₁
  have hint₂ : IntervalIntegrable _ volume c₁ c₂ :=
    (hg_cont.mono (Set.Icc_subset_Icc hac₁ hc₂b)).intervalIntegrable_of_Icc hc₁c₂
  have hint₃ : IntervalIntegrable _ volume c₂ b :=
    (hg_cont.mono (Set.Icc_subset_Icc_left hac₂)).intervalIntegrable_of_Icc hc₂b
  rw [← oscillatoryIntervalIntegral_add_adjacent_intervals (hint₁.trans hint₂) hint₃,
    ← oscillatoryIntervalIntegral_add_adjacent_intervals hint₁ hint₂]
  exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)

private lemma sub_ge_mul_sub_of_deriv_ge_Ioo {f f' : ℝ → ℝ} {a b μ : ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hge : ∀ x ∈ Set.Ioo a b, μ ≤ f' x)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≤ y) :
    μ * (y - x) ≤ f y - f x := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  · have hcont : ContinuousOn f (Set.Icc x y) := hf_cont.mono (Set.Icc_subset_Icc hx.1 hy.2)
    have hderiv : ∀ z ∈ Set.Ioo x y, HasDerivAt f (f' z) z :=
      fun z hz ↦ hf_deriv z ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hderiv
    have hc_Ioo : c ∈ Set.Ioo a b := ⟨lt_of_le_of_lt hx.1 hc_mem.1, lt_of_lt_of_le hc_mem.2 hy.2⟩
    have h1 : f' c * (y - x) = f y - f x := by
      rw [hc_eq]
      exact div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'
    nlinarith [hge c hc_Ioo, sub_pos.mpr hlt]

private lemma interval_split_of_deriv_ge_Ioo {f f' : ℝ → ℝ} {a b μ m : ℝ}
    (hab : a ≤ b) (hμ : 0 < μ) (hm : 0 < m)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hge : ∀ x ∈ Set.Ioo a b, μ ≤ f' x) :
    ∃ c₁ c₂ : ℝ, a ≤ c₁ ∧ c₁ ≤ c₂ ∧ c₂ ≤ b ∧
      (a < c₁ → ∀ x ∈ Set.Icc a c₁, m ≤ |f x|) ∧
      (c₂ - c₁ ≤ 2 * m / μ) ∧
      (c₂ < b → ∀ x ∈ Set.Icc c₂ b, m ≤ |f x|) := by
  have hmono : ∀ ⦃x y⦄, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y → f x ≤ f y := by
    intro x y hx hy hxy
    linarith [sub_ge_mul_sub_of_deriv_ge_Ioo hf_cont hf_deriv hge hx hy hxy,
      mul_nonneg hμ.le (sub_nonneg.mpr hxy)]
  have hex₁ : ∃ c₁ : ℝ, a ≤ c₁ ∧ c₁ ≤ b ∧
      (a < c₁ → ∀ x ∈ Set.Icc a c₁, f x ≤ -m) ∧ (c₁ < b → -m ≤ f c₁) := by
    by_cases h1 : f b ≤ -m
    · exact ⟨b, hab, le_rfl, fun _ x hx ↦ (hmono hx ⟨hab, le_rfl⟩ hx.2).trans h1,
        fun hlt ↦ (lt_irrefl b hlt).elim⟩
    · by_cases h2 : -m ≤ f a
      · exact ⟨a, le_rfl, hab, fun hlt ↦ (lt_irrefl a hlt).elim, fun _ ↦ h2⟩
      · have hmem : (-m : ℝ) ∈ Set.Icc (f a) (f b) := ⟨by linarith, by linarith⟩
        obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := intermediate_value_Icc hab hf_cont hmem
        refine ⟨c₁, hc₁_mem.1, hc₁_mem.2, fun _ x hx ↦ ?_, fun _ ↦ hc₁_eq.symm.le⟩
        exact (hmono ⟨hx.1, hx.2.trans hc₁_mem.2⟩ hc₁_mem hx.2).trans hc₁_eq.le
  obtain ⟨c₁, hac₁, hc₁b, hc₁_left, hc₁_right⟩ := hex₁
  have hex₂ : ∃ c₂ : ℝ, c₁ ≤ c₂ ∧ c₂ ≤ b ∧
      (c₁ < c₂ → f c₂ ≤ m) ∧ (c₂ < b → ∀ x ∈ Set.Icc c₂ b, m ≤ f x) := by
    by_cases h1 : f b ≤ m
    · exact ⟨b, hc₁b, le_rfl, fun _ ↦ h1, fun hlt ↦ (lt_irrefl b hlt).elim⟩
    · by_cases h2 : m ≤ f c₁
      · exact ⟨c₁, le_rfl, hc₁b, fun hlt ↦ (lt_irrefl c₁ hlt).elim,
          fun _ x hx ↦ h2.trans (hmono ⟨hac₁, hc₁b⟩ ⟨hac₁.trans hx.1, hx.2⟩ hx.1)⟩
      · have hmem : (m : ℝ) ∈ Set.Icc (f c₁) (f b) := ⟨by linarith, by linarith⟩
        obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := intermediate_value_Icc hc₁b
          (hf_cont.mono (Set.Icc_subset_Icc_left hac₁)) hmem
        refine ⟨c₂, hc₂_mem.1, hc₂_mem.2, fun _ ↦ hc₂_eq.le, fun _ x hx ↦ ?_⟩
        exact hc₂_eq.symm.le.trans (hmono ⟨hac₁.trans hc₂_mem.1, hc₂_mem.2⟩
          ⟨hac₁.trans (hc₂_mem.1.trans hx.1), hx.2⟩ hx.1)
  obtain ⟨c₂, hc₁c₂, hc₂b, hc₂_mid, hc₂_right⟩ := hex₂
  refine ⟨c₁, c₂, hac₁, hc₁c₂, hc₂b,
    fun hlt x hx ↦ le_abs'.mpr (Or.inl (hc₁_left hlt x hx)), ?_,
    fun hlt x hx ↦ le_abs'.mpr (Or.inr (hc₂_right hlt x hx))⟩
  rcases hc₁c₂.eq_or_lt with rfl | hlt
  · rw [sub_self]; positivity
  · have hmvt := sub_ge_mul_sub_of_deriv_ge_Ioo hf_cont hf_deriv hge
      ⟨hac₁, hc₁b⟩ ⟨hac₁.trans hc₁c₂, hc₂b⟩ hc₁c₂
    have hdiff : f c₂ - f c₁ ≤ 2 * m := by
      linarith [hc₁_right (hlt.trans_le hc₂b), hc₂_mid hlt]
    exact (le_div_iff₀' hμ).mpr (hmvt.trans hdiff)

/-! ### Non-monotone first-derivative Van der Corput bounds (`k = 1`) -/

/-- **Non-monotone first-derivative Van der Corput lemma** (`ContDiffOn` pure-phase form): if
$a < b$, $\xi \neq 0$, $m > 0$, $\phi$ is $C^2$ on $[a, b]$, and $|\phi'(x)| \ge m$ for every
$x \in [a, b]$ (with derivatives taken within $[a, b]$), then without assuming monotonicity of
$\phi'$,
$\|\int_a^b e^{i \xi \phi(x)} \, dx\| \le
(|\xi| m)^{-1} (2 + m^{-1} \int_a^b |\phi''(x)| \, dx)$. -/
theorem norm_oscillatoryIntervalIntegral_one_le_of_abs_derivWithin_ge
    {ϕ : ℝ → ℝ} {ξ m a b : ℝ}
    (hab : a < b) (hξ : ξ ≠ 0) (hm : 0 < m)
    (hϕ : ContDiffOn ℝ 2 ϕ (Set.Icc a b))
    (hϕ' : ∀ x ∈ Set.Icc a b, m ≤ |derivWithin ϕ (Set.Icc a b) x|) :
    ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ a b‖ ≤
      (|ξ| * m)⁻¹ * (2 + m⁻¹ * ∫ x in a..b, |iteratedDerivWithin 2 ϕ (Set.Icc a b) x|) := by
  set s := Set.Icc a b
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hab
  set ϕ₁ := derivWithin ϕ s
  set ϕ₂ := iteratedDerivWithin 2 ϕ s
  have hϕ₁_cont : ContinuousOn ϕ₁ s := by
    simpa only [iteratedDerivWithin_one] using
      hϕ.continuousOn_iteratedDerivWithin (m := 1) (by norm_num) hs
  have hϕ₂_cont : ContinuousOn ϕ₂ s :=
    hϕ.continuousOn_iteratedDerivWithin (m := 2) (by norm_num) hs
  have hϕ_diff : DifferentiableOn ℝ ϕ s := by
    simpa only [iteratedDerivWithin_zero] using
      hϕ.differentiableOn_iteratedDerivWithin (m := 0) (by norm_num) hs
  have hϕ₁_diff : DifferentiableOn ℝ ϕ₁ s := by
    simpa only [iteratedDerivWithin_one] using
      hϕ.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) hs
  have hϕ₂_eq : ϕ₂ = derivWithin ϕ₁ s := by
    simpa only [iteratedDerivWithin_one] using (iteratedDerivWithin_succ (n := 1) (f := ϕ) (s := s))
  have hϕ₁_ne : ∀ x ∈ s, ϕ₁ x ≠ 0 := by
    intro x hx h0
    have hge := hϕ' x hx
    change m ≤ |ϕ₁ x| at hge
    rw [h0, abs_zero] at hge
    linarith
  let u : ℝ → ℂ := fun x ↦ (((ξ * ϕ₁ x : ℝ) : ℂ) * Complex.I)⁻¹
  let u' : ℝ → ℂ := fun x ↦
    -(((ξ * ϕ₂ x : ℝ) : ℂ) * Complex.I) / (((ξ * ϕ₁ x : ℝ) : ℂ) * Complex.I) ^ 2
  let v : ℝ → ℂ := fun x ↦ Complex.exp (((ξ * ϕ x : ℝ) : ℂ) * Complex.I)
  let v' : ℝ → ℂ := fun x ↦ v x * (((ξ * ϕ₁ x : ℝ) : ℂ) * Complex.I)
  have huIcc : [[a, b]] = s := Set.uIcc_of_le hab.le
  have hmin_max : Set.Ioo (min a b) (max a b) = Set.Ioo a b := by
    rw [min_eq_left hab.le, max_eq_right hab.le]
  have hne_c : ∀ x ∈ s, (((ξ * ϕ₁ x : ℝ) : ℂ) * Complex.I) ≠ 0 := fun x hx ↦
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero hξ (hϕ₁_ne x hx))) Complex.I_ne_zero
  have hw_cont : ContinuousOn (fun x ↦ (((ξ * ϕ₁ x : ℝ) : ℂ) * Complex.I)) s :=
    (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.mul hϕ₁_cont)).mul continuousOn_const
  have hu_cont : ContinuousOn u [[a, b]] := huIcc ▸ hw_cont.inv₀ hne_c
  have hv_cont : ContinuousOn v [[a, b]] := huIcc ▸ continuousOn_exp_phase_Icc ξ hϕ.continuousOn
  have hu_deriv : ∀ x ∈ Set.Ioo (min a b) (max a b), HasDerivAt u (u' x) x := by
    rw [hmin_max]
    intro x hx
    have hx_s : x ∈ s := Set.mem_Icc_of_Ioo hx
    have hdw : HasDerivWithinAt ϕ₁ (derivWithin ϕ₁ s x) s x :=
      (hϕ₁_diff x hx_s).hasDerivWithinAt
    rw [← hϕ₂_eq] at hdw
    have hd_ϕ₁ := hdw.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    exact ((hd_ϕ₁.const_mul ξ).ofReal_comp.mul_const Complex.I).inv (hne_c x hx_s)
  have hv_deriv : ∀ x ∈ Set.Ioo (min a b) (max a b), HasDerivAt v (v' x) x := by
    rw [hmin_max]
    intro x hx
    have hd_ϕ := ((hϕ_diff x (Set.mem_Icc_of_Ioo hx)).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)
    exact ((hd_ϕ.const_mul ξ).ofReal_comp.mul_const Complex.I).cexp
  have hv'_int : IntervalIntegrable v' volume a b :=
    ((huIcc ▸ hv_cont).mul hw_cont).intervalIntegrable_of_Icc hab.le
  have hu'_int : IntervalIntegrable u' volume a b := by
    refine ContinuousOn.intervalIntegrable_of_Icc hab.le (ContinuousOn.div ?_ (hw_cont.pow 2) ?_)
    · exact ContinuousOn.neg ((Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul hϕ₂_cont)).mul continuousOn_const)
    · exact fun x hx ↦ pow_ne_zero 2 (hne_c x hx)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu_cont hv_cont hu_deriv hv_deriv hu'_int hv'_int
  have h_integrand : Set.EqOn
      (fun x ↦ Complex.exp (((ξ * ϕ x : ℝ) : ℂ) * Complex.I) • (1 : ℂ))
      (fun x ↦ u x * v' x) [[a, b]] := by
    rw [huIcc]
    intro x hx
    simp only [u, v, v', smul_eq_mul, mul_one]
    rw [mul_comm (v x), ← mul_assoc, inv_mul_cancel₀ (hne_c x hx), one_mul]
  rw [oscillatoryIntervalIntegral_def, intervalIntegral.integral_congr h_integrand, hibp]
  have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ
  have hv_norm : ∀ x, ‖v x‖ = 1 := fun _ ↦ Complex.norm_exp_ofReal_mul_I _
  have hu_le : ∀ x ∈ s, ‖u x * v x‖ ≤ (|ξ| * m)⁻¹ := by
    intro x hx
    rw [norm_mul, hv_norm, mul_one]
    simp only [u, norm_inv, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact inv_anti₀ (mul_pos hξ_pos hm) (mul_le_mul_of_nonneg_left (hϕ' x hx) hξ_pos.le)
  have hu'_le : ∀ x ∈ s, ‖u' x * v x‖ ≤ (|ξ| * m)⁻¹ * m⁻¹ * |ϕ₂ x| := by
    intro x hx
    rw [norm_mul, hv_norm, mul_one]
    have hξ_ne : |ξ| ≠ 0 := hξ_pos.ne'
    have hu'_eq : ‖u' x‖ = |ϕ₂ x| / (|ξ| * (ϕ₁ x) ^ 2) := by
      simp only [u', norm_div, norm_neg, norm_pow, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      rw [mul_pow, sq_abs (ϕ₁ x)]
      field_simp
    have hm_sq : m ^ 2 ≤ (ϕ₁ x) ^ 2 := by
      rw [← sq_abs (ϕ₁ x)]
      exact pow_le_pow_left₀ hm.le (hϕ' x hx) 2
    rw [hu'_eq]
    calc
      |ϕ₂ x| / (|ξ| * (ϕ₁ x) ^ 2) ≤ |ϕ₂ x| / (|ξ| * m ^ 2) := by gcongr
      _ = (|ξ| * m)⁻¹ * m⁻¹ * |ϕ₂ x| := by field_simp
  have habs_int : IntervalIntegrable (fun x ↦ |ϕ₂ x|) volume a b :=
    hϕ₂_cont.norm.intervalIntegrable_of_Icc hab.le
  calc
    ‖u b * v b - u a * v a - ∫ x in a..b, u' x * v x‖
      ≤ ‖u b * v b - u a * v a‖ + ‖∫ x in a..b, u' x * v x‖ := norm_sub_le _ _
    _ ≤ ‖u b * v b‖ + ‖u a * v a‖ + ∫ x in a..b, (|ξ| * m)⁻¹ * m⁻¹ * |ϕ₂ x| := by
      gcongr
      · exact norm_sub_le _ _
      · refine intervalIntegral.norm_integral_le_of_norm_le hab.le ?_
          (habs_int.const_mul ((|ξ| * m)⁻¹ * m⁻¹))
        exact Filter.Eventually.of_forall fun x hx ↦ hu'_le x (Set.Ioc_subset_Icc_self hx)
    _ ≤ (|ξ| * m)⁻¹ + (|ξ| * m)⁻¹ + (|ξ| * m)⁻¹ * m⁻¹ * ∫ x in a..b, |ϕ₂ x| := by
      rw [intervalIntegral.integral_const_mul]
      gcongr
      · exact hu_le b ⟨hab.le, le_rfl⟩
      · exact hu_le a ⟨le_rfl, hab.le⟩
    _ = (|ξ| * m)⁻¹ * (2 + m⁻¹ * ∫ x in a..b, |ϕ₂ x|) := by ring

/-- **Non-monotone first-derivative Van der Corput lemma** (`ContDiff` pure-phase form): if
$a \le b$, $\xi \neq 0$, $m > 0$, $\phi : \mathbb{R} \to \mathbb{R}$ is globally $C^2$, and
$|\phi'(x)| \ge m$ for all $x \in [a, b]$, then
$\|\int_a^b e^{i \xi \phi(x)} \, dx\| \le
(|\xi| m)^{-1} (2 + m^{-1} \int_a^b |\phi''(x)| \, dx)$. -/
theorem norm_oscillatoryIntervalIntegral_one_le_of_abs_deriv_ge
    {ϕ : ℝ → ℝ} {ξ m a b : ℝ}
    (hab : a ≤ b) (hξ : ξ ≠ 0) (hm : 0 < m)
    (hϕ : ContDiff ℝ 2 ϕ)
    (hϕ' : ∀ x ∈ Set.Icc a b, m ≤ |deriv ϕ x|) :
    ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ a b‖ ≤
      (|ξ| * m)⁻¹ * (2 + m⁻¹ * ∫ x in a..b, |iteratedDeriv 2 ϕ x|) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp only [oscillatoryIntervalIntegral_same, norm_zero, intervalIntegral.integral_same,
      mul_zero, add_zero]
    have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ
    positivity
  · have hs : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hlt
    have h1_eq : ∀ x ∈ Set.Icc a b, derivWithin ϕ (Set.Icc a b) x = deriv ϕ x := fun x hx ↦ by
      rw [← iteratedDerivWithin_one,
        iteratedDerivWithin_eq_iteratedDeriv hs (hϕ.of_le (by norm_num)).contDiffAt hx,
        iteratedDeriv_one]
    have h2_eq : Set.EqOn (fun x ↦ |iteratedDerivWithin 2 ϕ (Set.Icc a b) x|)
        (fun x ↦ |iteratedDeriv 2 ϕ x|) [[a, b]] := by
      rw [Set.uIcc_of_le hab]
      intro x hx
      dsimp only
      rw [iteratedDerivWithin_eq_iteratedDeriv hs hϕ.contDiffAt hx]
    rw [← intervalIntegral.integral_congr h2_eq]
    exact norm_oscillatoryIntervalIntegral_one_le_of_abs_derivWithin_ge hlt hξ hm hϕ.contDiffOn
      fun x hx ↦ by rw [h1_eq x hx]; exact hϕ' x hx

/-! ### All-order (`k ≥ 2`) Van der Corput bounds -/

private lemma four_mul_sqrt_two_le_six : 4 * Real.sqrt 2 ≤ 6 := by
  have hsq : (4 * Real.sqrt 2) ^ 2 ≤ (6 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
  nlinarith [Real.sqrt_nonneg 2]

private lemma norm_oscillatoryIntervalIntegral_one_le_of_contDiffOn_two
    {ϕ : ℝ → ℝ} {ξ μ a b : ℝ}
    (hab : a < b) (hξ : ξ ≠ 0) (hμ : 0 < μ)
    (hϕ : ContDiffOn ℝ 2 ϕ (Set.Icc a b))
    (hcurv : ∀ x ∈ Set.Icc a b, μ ≤ |iteratedDerivWithin 2 ϕ (Set.Icc a b) x|) :
    ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ a b‖ ≤
      4 * Real.sqrt 2 * (|ξ| * μ) ^ (-(1 / 2 : ℝ)) := by
  set s := Set.Icc a b
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hab
  set ϕ₁ := derivWithin ϕ s
  set ϕ₂ := iteratedDerivWithin 2 ϕ s
  have hϕ₂_cont : ContinuousOn ϕ₂ s :=
    hϕ.continuousOn_iteratedDerivWithin (m := 2) (by norm_num) hs
  have hϕ_diff : DifferentiableOn ℝ ϕ s := by
    simpa only [iteratedDerivWithin_zero] using
      hϕ.differentiableOn_iteratedDerivWithin (m := 0) (by norm_num) hs
  have hϕ₁_diff : DifferentiableOn ℝ ϕ₁ s := by
    simpa only [iteratedDerivWithin_one] using
      hϕ.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) hs
  have hϕ₂_eq : ϕ₂ = derivWithin ϕ₁ s := by
    simpa only [iteratedDerivWithin_one] using (iteratedDerivWithin_succ (n := 1) (f := ϕ) (s := s))
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε : ℝ := min (δ / 2) ((b - a) / 3)
  have hε_pos : 0 < ε := lt_min (half_pos hδ) (by linarith [sub_pos.mpr hab])
  have hε_δ : 2 * ε ≤ δ := by linarith [min_le_left (δ / 2) ((b - a) / 3)]
  have hε_len : ε ≤ (b - a) / 3 := min_le_right _ _
  have haε : a ≤ a + ε := by linarith
  have hmid : a + ε ≤ b - ε := by linarith
  have hbε : b - ε ≤ b := by linarith
  have hb₁ : ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ a (a + ε)‖ ≤ ε := by
    simpa using norm_oscillatoryIntervalIntegral_one_le (ϕ := ϕ) (ξ := ξ) haε
  have hb₃ : ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ (b - ε) b‖ ≤ ε := by
    simpa using norm_oscillatoryIntervalIntegral_one_le (ϕ := ϕ) (ξ := ξ) hbε
  have hb₂ : ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ (a + ε) (b - ε)‖ ≤
      4 * Real.sqrt 2 * (|ξ| * μ) ^ (-(1 / 2 : ℝ)) := by
    have hsub_Ioo : ∀ x ∈ Set.Icc (a + ε) (b - ε), x ∈ Set.Ioo a b :=
      fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine norm_oscillatoryIntervalIntegral_one_le_of_abs_deriv2_ge hmid hξ hμ
      (ϕ' := ϕ₁) (ϕ'' := ϕ₂) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      (hϕ₂_cont.mono (Set.Icc_subset_Icc haε hbε))
      (fun x hx ↦ hcurv x ⟨haε.trans hx.1, hx.2.trans hbε⟩)
    · have hx_Ioo := hsub_Ioo x hx
      exact ((hϕ_diff x (Set.mem_Icc_of_Ioo hx_Ioo)).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds hx_Ioo.1 hx_Ioo.2)
    · have hx_Ioo := hsub_Ioo x hx
      have hdw : HasDerivWithinAt ϕ₁ (derivWithin ϕ₁ s x) s x :=
        (hϕ₁_diff x (Set.mem_Icc_of_Ioo hx_Ioo)).hasDerivWithinAt
      rw [← hϕ₂_eq] at hdw
      exact hdw.hasDerivAt (Icc_mem_nhds hx_Ioo.1 hx_Ioo.2)
  refine (norm_oscillatoryIntervalIntegral_one_le_split3 hϕ.continuousOn haε hmid hbε).trans ?_
  linarith

private lemma rpow_balance_step {k : ℕ} {ξ μ : ℝ} (hk : 2 ≤ k) (hξ : 0 < |ξ|) (hμ : 0 < μ) :
    let δ := μ ^ ((k : ℝ) / ((k : ℝ) + 1)) * |ξ| ^ (-(1 : ℝ) / ((k : ℝ) + 1))
    (|ξ| * δ) ^ (-(1 : ℝ) / (k : ℝ)) = (|ξ| * μ) ^ (-(1 : ℝ) / ((k + 1 : ℕ) : ℝ)) ∧
      δ / μ = (|ξ| * μ) ^ (-(1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
  intro δ
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hk)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := hk1_pos.ne'
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  constructor
  · have hξδ : |ξ| * δ = (|ξ| * μ) ^ ((k : ℝ) / ((k : ℝ) + 1)) := by
      dsimp only [δ]
      calc
        |ξ| * (μ ^ ((k : ℝ) / ((k : ℝ) + 1)) * |ξ| ^ (-(1 : ℝ) / ((k : ℝ) + 1)))
          = (|ξ| ^ (1 : ℝ) * |ξ| ^ (-(1 : ℝ) / ((k : ℝ) + 1))) *
              μ ^ ((k : ℝ) / ((k : ℝ) + 1)) := by rw [Real.rpow_one]; ring
        _ = |ξ| ^ ((k : ℝ) / ((k : ℝ) + 1)) * μ ^ ((k : ℝ) / ((k : ℝ) + 1)) := by
            rw [← Real.rpow_add hξ]; congr 2; field_simp; ring
        _ = (|ξ| * μ) ^ ((k : ℝ) / ((k : ℝ) + 1)) := (Real.mul_rpow hξ.le hμ.le).symm
    rw [hξδ, ← Real.rpow_mul (mul_nonneg hξ.le hμ.le), hcast]
    congr 1; field_simp
  · dsimp only [δ]
    rw [div_eq_mul_inv, ← Real.rpow_neg_one μ]
    calc
      μ ^ ((k : ℝ) / ((k : ℝ) + 1)) * |ξ| ^ (-(1 : ℝ) / ((k : ℝ) + 1)) * μ ^ (-1 : ℝ)
        = |ξ| ^ (-(1 : ℝ) / ((k : ℝ) + 1)) *
            (μ ^ ((k : ℝ) / ((k : ℝ) + 1)) * μ ^ (-1 : ℝ)) := by ring
      _ = |ξ| ^ (-(1 : ℝ) / ((k : ℝ) + 1)) * μ ^ (-(1 : ℝ) / ((k : ℝ) + 1)) := by
          rw [← Real.rpow_add hμ]; congr 2; field_simp; ring
      _ = (|ξ| * μ) ^ (-(1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
          rw [← Real.mul_rpow hξ.le hμ.le, hcast]

private lemma norm_oscillatoryIntervalIntegral_one_le_sharp_pos
    {ϕ : ℝ → ℝ} {k : ℕ} {ξ μ a b : ℝ}
    (hk : 2 ≤ k)
    (ih : ∀ {ψ : ℝ → ℝ} {ξ' μ' a' b' : ℝ},
      a' < b' → ξ' ≠ 0 → 0 < μ' → ContDiffOn ℝ k ψ (Set.Icc a' b') →
      (∀ x ∈ Set.Icc a' b', μ' ≤ |iteratedDerivWithin k ψ (Set.Icc a' b') x|) →
      ‖oscillatoryIntervalIntegral ψ (fun _ ↦ (1 : ℂ)) ξ' a' b'‖ ≤
        ((2 ^ (k + 1) : ℝ) - 2) * (|ξ'| * μ') ^ (-(1 : ℝ) / (k : ℝ)))
    (hab : a < b) (hξ : ξ ≠ 0) (hμ : 0 < μ)
    (hϕ : ContDiffOn ℝ (k + 1 : ℕ) ϕ (Set.Icc a b))
    (hcurv : ∀ x ∈ Set.Icc a b, μ ≤ iteratedDerivWithin (k + 1) ϕ (Set.Icc a b) x) :
    ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ a b‖ ≤
      ((2 ^ (k + 2) : ℝ) - 2) * (|ξ| * μ) ^ (-(1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
  set s := Set.Icc a b
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hab
  set g := iteratedDerivWithin k ϕ s
  set g' := iteratedDerivWithin (k + 1) ϕ s
  have hϕ_k : ContDiffOn ℝ k ϕ s := hϕ.of_le (by exact_mod_cast Nat.le_succ k)
  have hg_cont : ContinuousOn g s :=
    hϕ.continuousOn_iteratedDerivWithin (by exact_mod_cast Nat.le_succ k) hs
  have hg_diff : DifferentiableOn ℝ g s :=
    hϕ.differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.lt_succ_self k) hs
  have hg'_eq : g' = derivWithin g s := iteratedDerivWithin_succ
  have hg_deriv_Ioo : ∀ x ∈ Set.Ioo a b, HasDerivAt g (g' x) x := by
    intro x hx
    have hdw : HasDerivWithinAt g (derivWithin g s x) s x :=
      (hg_diff x (Set.mem_Icc_of_Ioo hx)).hasDerivWithinAt
    rw [← hg'_eq] at hdw
    exact hdw.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ
  let δ : ℝ := μ ^ ((k : ℝ) / ((k : ℝ) + 1)) * |ξ| ^ (-(1 : ℝ) / ((k : ℝ) + 1))
  have hδ_pos : 0 < δ := mul_pos (Real.rpow_pos_of_pos hμ _) (Real.rpow_pos_of_pos hξ_pos _)
  obtain ⟨c₁, c₂, hac₁, hc₁c₂, hc₂b, hleft, hmid, hright⟩ :=
    interval_split_of_deriv_ge_Ioo hab.le hμ hδ_pos hg_cont hg_deriv_Ioo
      (fun x hx ↦ hcurv x (Set.mem_Icc_of_Ioo hx))
  have hCk_nn : 0 ≤ (2 ^ (k + 1) : ℝ) - 2 := by
    have hpow : (2 ^ 3 : ℝ) ≤ (2 ^ (k + 1) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
    linarith [show (2 ^ 3 : ℝ) = 8 by norm_num]
  have hb₁ : ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ a c₁‖ ≤
      ((2 ^ (k + 1) : ℝ) - 2) * (|ξ| * δ) ^ (-(1 : ℝ) / (k : ℝ)) := by
    rcases hac₁.eq_or_lt with rfl | hlt
    · rw [oscillatoryIntervalIntegral_same, norm_zero]
      exact mul_nonneg hCk_nn (Real.rpow_nonneg (mul_nonneg hξ_pos.le hδ_pos.le) _)
    · have hsub : Set.Icc a c₁ ⊆ s := Set.Icc_subset_Icc_right (hc₁c₂.trans hc₂b)
      have hs₁ : UniqueDiffOn ℝ (Set.Icc a c₁) := uniqueDiffOn_Icc hlt
      refine ih hlt hξ hδ_pos (hϕ_k.mono hsub) fun x hx ↦ ?_
      rw [iteratedDerivWithin_subset_eq hsub hs₁ hs hϕ_k hx]
      exact hleft hlt x hx
  have hb₂ : ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ c₁ c₂‖ ≤ 2 * (δ / μ) := by
    have hlen := norm_oscillatoryIntervalIntegral_one_le (ϕ := ϕ) (ξ := ξ) hc₁c₂
    have heq : 2 * δ / μ = 2 * (δ / μ) := by ring
    exact hlen.trans (heq ▸ hmid)
  have hb₃ : ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ c₂ b‖ ≤
      ((2 ^ (k + 1) : ℝ) - 2) * (|ξ| * δ) ^ (-(1 : ℝ) / (k : ℝ)) := by
    rcases hc₂b.eq_or_lt with rfl | hlt
    · rw [oscillatoryIntervalIntegral_same, norm_zero]
      exact mul_nonneg hCk_nn (Real.rpow_nonneg (mul_nonneg hξ_pos.le hδ_pos.le) _)
    · have hsub : Set.Icc c₂ b ⊆ s := Set.Icc_subset_Icc_left (hac₁.trans hc₁c₂)
      have hs₃ : UniqueDiffOn ℝ (Set.Icc c₂ b) := uniqueDiffOn_Icc hlt
      refine ih hlt hξ hδ_pos (hϕ_k.mono hsub) fun x hx ↦ ?_
      rw [iteratedDerivWithin_subset_eq hsub hs₃ hs hϕ_k hx]
      exact hright hlt x hx
  obtain ⟨hr₁, hr₂⟩ := rpow_balance_step hk hξ_pos hμ
  refine (norm_oscillatoryIntervalIntegral_one_le_split3 hϕ.continuousOn hac₁ hc₁c₂ hc₂b).trans ?_
  calc
    ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ a c₁‖ +
        ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ c₁ c₂‖ +
        ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ c₂ b‖
      ≤ ((2 ^ (k + 1) : ℝ) - 2) * (|ξ| * δ) ^ (-(1 : ℝ) / (k : ℝ)) + 2 * (δ / μ) +
        ((2 ^ (k + 1) : ℝ) - 2) * (|ξ| * δ) ^ (-(1 : ℝ) / (k : ℝ)) := by gcongr
    _ = ((2 ^ (k + 2) : ℝ) - 2) * (|ξ| * μ) ^ (-(1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      rw [hr₁, hr₂, pow_succ']; ring

private lemma norm_oscillatoryIntervalIntegral_one_le_iteratedDerivWithin_sharp
    {ϕ : ℝ → ℝ} {k : ℕ} {ξ μ a b : ℝ}
    (hab : a < b) (hk : 2 ≤ k) (hξ : ξ ≠ 0) (hμ : 0 < μ)
    (hϕ : ContDiffOn ℝ k ϕ (Set.Icc a b))
    (hcurv : ∀ x ∈ Set.Icc a b, μ ≤ |iteratedDerivWithin k ϕ (Set.Icc a b) x|) :
    ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ a b‖ ≤
      ((2 ^ (k + 1) : ℝ) - 2) * (|ξ| * μ) ^ (-(1 : ℝ) / (k : ℝ)) := by
  induction k, hk using Nat.le_induction generalizing ϕ ξ μ a b with
  | base =>
    have hb := norm_oscillatoryIntervalIntegral_one_le_of_contDiffOn_two hab hξ hμ hϕ hcurv
    have hexp : (-(1 / 2 : ℝ)) = -(1 : ℝ) / ((2 : ℕ) : ℝ) := by norm_num
    have hconst : (4 * Real.sqrt 2 : ℝ) ≤ (2 ^ (2 + 1) : ℝ) - 2 := by
      have h6 : (2 ^ (2 + 1) : ℝ) - 2 = 6 := by norm_num
      exact h6.symm ▸ four_mul_sqrt_two_le_six
    rw [hexp] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right hconst
      (Real.rpow_nonneg (mul_nonneg (abs_nonneg ξ) hμ.le) _))
  | succ m hm ih =>
    have hs : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
    have hg'_cont : ContinuousOn (iteratedDerivWithin (m + 1) ϕ (Set.Icc a b)) (Set.Icc a b) :=
      hϕ.continuousOn_iteratedDerivWithin le_rfl hs
    rcases const_sign_of_abs_ge_Icc hab.le hμ hg'_cont hcurv with hpos | hneg
    · exact norm_oscillatoryIntervalIntegral_one_le_sharp_pos hm
        (fun hlt' hξ' hμ' hϕ' hc' ↦ ih hlt' hξ' hμ' hϕ' hc') hab hξ hμ hϕ hpos
    · have hrewrite : oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ a b =
          oscillatoryIntervalIntegral (fun x ↦ -ϕ x) (fun _ ↦ (1 : ℂ)) (-ξ) a b := by
        rw [oscillatoryIntervalIntegral_neg_phase, neg_neg]
      rw [hrewrite]
      have hbound := norm_oscillatoryIntervalIntegral_one_le_sharp_pos hm
        (fun hlt' hξ' hμ' hϕ' hc' ↦ ih hlt' hξ' hμ' hϕ' hc')
        (ϕ := fun x ↦ -ϕ x) (ξ := -ξ) hab (neg_ne_zero.mpr hξ) hμ hϕ.neg
        (fun x hx ↦ by rw [iteratedDerivWithin_fun_neg]; exact le_neg.mpr (hneg x hx))
      simpa only [abs_neg] using hbound

/-- **All-order Van der Corput lemma** (`ContDiffOn` pure-phase form): for any integer $k \ge 2$,
$a < b$, $\xi \neq 0$, $\mu > 0$, and $C^k$ phase $\phi$ on $[a, b]$ satisfying
$|\phi^{(k)}(x)| \ge \mu$ for all $x \in [a, b]$ (with iterated derivatives taken within $[a, b]$),
$\|\int_a^b e^{i \xi \phi(x)} \, dx\| \le 2^{k + 1} (|\xi| \mu)^{-1/k}$. -/
theorem norm_oscillatoryIntervalIntegral_one_le_of_iteratedDerivWithin_ge
    {ϕ : ℝ → ℝ} {k : ℕ} {ξ μ a b : ℝ}
    (hab : a < b) (hk : 2 ≤ k) (hξ : ξ ≠ 0) (hμ : 0 < μ)
    (hϕ : ContDiffOn ℝ k ϕ (Set.Icc a b))
    (hcurv : ∀ x ∈ Set.Icc a b, μ ≤ |iteratedDerivWithin k ϕ (Set.Icc a b) x|) :
    ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ a b‖ ≤
      (2 ^ (k + 1) : ℝ) * (|ξ| * μ) ^ (-(1 : ℝ) / (k : ℝ)) := by
  refine (norm_oscillatoryIntervalIntegral_one_le_iteratedDerivWithin_sharp
    hab hk hξ hμ hϕ hcurv).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith)
    (Real.rpow_nonneg (mul_nonneg (abs_nonneg ξ) hμ.le) _)

/-- **All-order Van der Corput lemma** (`ContDiff` pure-phase form): for any integer $k \ge 2$,
$a \le b$, $\xi \neq 0$, $\mu > 0$, and globally $C^k$ phase $\phi : \mathbb{R} \to \mathbb{R}$
satisfying $|\phi^{(k)}(x)| \ge \mu$ for all $x \in [a, b]$,
$\|\int_a^b e^{i \xi \phi(x)} \, dx\| \le 2^{k + 1} (|\xi| \mu)^{-1/k}$. -/
theorem norm_oscillatoryIntervalIntegral_one_le_of_iteratedDeriv_ge
    {ϕ : ℝ → ℝ} {k : ℕ} {ξ μ a b : ℝ}
    (hab : a ≤ b) (hk : 2 ≤ k) (hξ : ξ ≠ 0) (hμ : 0 < μ)
    (hϕ : ContDiff ℝ k ϕ)
    (hcurv : ∀ x ∈ Set.Icc a b, μ ≤ |iteratedDeriv k ϕ x|) :
    ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ a b‖ ≤
      (2 ^ (k + 1) : ℝ) * (|ξ| * μ) ^ (-(1 : ℝ) / (k : ℝ)) := by
  rcases hab.eq_or_lt with rfl | hlt
  · rw [oscillatoryIntervalIntegral_same, norm_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (mul_nonneg (abs_nonneg ξ) hμ.le) _)
  · have hs : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hlt
    refine norm_oscillatoryIntervalIntegral_one_le_of_iteratedDerivWithin_ge
      hlt hk hξ hμ hϕ.contDiffOn fun x hx ↦ ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv hs hϕ.contDiffAt hx]
    exact hcurv x hx

/-! ### Banach-valued `C^1` amplitude corollaries -/

section BanachAmplitude

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Banach-valued $C^1$ amplitude lifting** (`ContDiffOn` form): if $a < b$, $\phi$ is continuous
on $[a, b]$, every pure-phase subinterval integral $\int_a^t e^{i \xi \phi(x)} \, dx$ for
$t \in [a, b]$ has norm at most $B$, and $\psi : \mathbb{R} \to E$ is $C^1$ on $[a, b]$, then
$\|\int_a^b e^{i \xi \phi(x)} \psi(x) \, dx\| \le B (\|\psi(b)\| + \int_a^b \|\psi'(x)\| \, dx)$
with derivative taken within $[a, b]$. -/
theorem norm_oscillatoryIntervalIntegral_le_of_contDiffOn_amplitude
    {ϕ : ℝ → ℝ} {ψ : ℝ → E} {ξ a b B : ℝ}
    (hab : a < b)
    (hϕ : ContinuousOn ϕ (Set.Icc a b))
    (hB : ∀ t ∈ Set.Icc a b,
      ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ a t‖ ≤ B)
    (hψ : ContDiffOn ℝ 1 ψ (Set.Icc a b)) :
    ‖oscillatoryIntervalIntegral ϕ ψ ξ a b‖ ≤
      B * (‖ψ b‖ + ∫ x in a..b, ‖derivWithin ψ (Set.Icc a b) x‖) := by
  set s := Set.Icc a b
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hab
  obtain ⟨hψ_diff, hψ'_cont⟩ := (contDiffOn_one_iff_derivWithin hs).mp hψ
  set ψ' := derivWithin ψ s
  let g : ℝ → ℂ := fun x ↦ Complex.exp (((ξ * ϕ x : ℝ) : ℂ) * Complex.I)
  have hg_cont : ContinuousOn g s := continuousOn_exp_phase_Icc ξ hϕ
  let F : ℝ → ℂ := fun x ↦ oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ a x
  have hF_eq : ∀ x, F x = ∫ t in a..x, g t := fun x ↦ by
    simp only [F, g, oscillatoryIntervalIntegral_def, smul_eq_mul, mul_one]
  have huIcc : [[a, b]] = s := Set.uIcc_of_le hab.le
  have hmin_max : Set.Ioo (min a b) (max a b) = Set.Ioo a b := by
    rw [min_eq_left hab.le, max_eq_right hab.le]
  have hF_deriv : ∀ x ∈ [[a, b]], HasDerivWithinAt F (g x) [[a, b]] x := by
    rw [huIcc]
    intro x hx
    have hg_int_ax : IntervalIntegrable g volume a x :=
      (hg_cont.mono (Set.Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
    have : Fact (x ∈ s) := ⟨hx⟩
    have hg_meas : StronglyMeasurableAtFilter g (𝓝[s] x) volume :=
      hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x
    simpa only [funext hF_eq] using
      intervalIntegral.integral_hasDerivWithinAt_right hg_int_ax hg_meas (hg_cont x hx)
  have hψ_deriv : ∀ x ∈ [[a, b]], HasDerivWithinAt ψ (ψ' x) [[a, b]] x := by
    rw [huIcc]; exact fun x hx ↦ (hψ_diff x hx).hasDerivWithinAt
  have hg_int : IntervalIntegrable g volume a b := hg_cont.intervalIntegrable_of_Icc hab.le
  have hψ'_int : IntervalIntegrable ψ' volume a b := hψ'_cont.intervalIntegrable_of_Icc hab.le
  have hFa : F a = 0 := by simp [hF_eq]
  have h_ident : oscillatoryIntervalIntegral ϕ ψ ξ a b =
      F b • ψ b - ∫ x in a..b, F x • ψ' x := by
    rw [oscillatoryIntervalIntegral_def]
    have h1 : IntervalIntegrable (fun x ↦ g x • ψ x) volume a b :=
      hg_int.smul_continuousOn (fun x hx ↦ (hψ_deriv x hx).continuousWithinAt)
    have h2 : IntervalIntegrable (fun x ↦ F x • ψ' x) volume a b :=
      hψ'_int.continuousOn_smul (fun x hx ↦ (hF_deriv x hx).continuousWithinAt)
    have htot := intervalIntegral.integral_deriv_smul_eq_sub_of_hasDeriv_right
      (fun x hx ↦ (hF_deriv x hx).continuousWithinAt)
      (fun x hx ↦ (hψ_deriv x hx).continuousWithinAt)
      (fun x hx ↦ by
        rw [hmin_max] at hx
        exact ((hF_deriv x (huIcc.symm ▸ Set.mem_Icc_of_Ioo hx)).hasDerivAt
          (huIcc.symm ▸ Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt)
      (fun x hx ↦ by
        rw [hmin_max] at hx
        exact ((hψ_deriv x (huIcc.symm ▸ Set.mem_Icc_of_Ioo hx)).hasDerivAt
          (huIcc.symm ▸ Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt)
      hg_int hψ'_int
    rw [intervalIntegral.integral_add h1 h2] at htot
    rw [eq_sub_of_add_eq htot, hFa, zero_smul, sub_zero]
  rw [h_ident]
  calc
    ‖F b • ψ b - ∫ x in a..b, F x • ψ' x‖
      ≤ ‖F b • ψ b‖ + ‖∫ x in a..b, F x • ψ' x‖ := norm_sub_le _ _
    _ ≤ B * ‖ψ b‖ + ∫ x in a..b, B * ‖ψ' x‖ := by
      gcongr
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hB b ⟨hab.le, le_rfl⟩) (norm_nonneg _)
      · refine intervalIntegral.norm_integral_le_of_norm_le hab.le ?_ (hψ'_int.norm.const_mul B)
        refine Filter.Eventually.of_forall fun x hx ↦ ?_
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right
          (hB x (Set.Ioc_subset_Icc_self hx)) (norm_nonneg _)
    _ = B * (‖ψ b‖ + ∫ x in a..b, ‖ψ' x‖) := by
      rw [intervalIntegral.integral_const_mul, mul_add]

/-- **Banach-valued $C^1$ amplitude lifting** (`ContDiff` form): if $a \le b$, $\phi$ is continuous
on $[a, b]$, every pure-phase subinterval integral $\int_a^t e^{i \xi \phi(x)} \, dx$ for
$t \in [a, b]$ has norm at most $B$, and $\psi : \mathbb{R} \to E$ is globally $C^1$, then
$\|\int_a^b e^{i \xi \phi(x)} \psi(x) \, dx\| \le B (\|\psi(b)\| + \int_a^b \|\psi'(x)\| \, dx)$. -/
theorem norm_oscillatoryIntervalIntegral_le_of_contDiff_amplitude
    {ϕ : ℝ → ℝ} {ψ : ℝ → E} {ξ a b B : ℝ}
    (hab : a ≤ b)
    (hϕ : ContinuousOn ϕ (Set.Icc a b))
    (hB : ∀ t ∈ Set.Icc a b,
      ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ a t‖ ≤ B)
    (hψ : ContDiff ℝ 1 ψ) :
    ‖oscillatoryIntervalIntegral ϕ ψ ξ a b‖ ≤
      B * (‖ψ b‖ + ∫ x in a..b, ‖deriv ψ x‖) := by
  obtain ⟨hψ_diff, hψ'_cont⟩ := contDiff_one_iff_deriv.mp hψ
  exact norm_oscillatoryIntervalIntegral_le_of_bound hab hϕ hB
    (fun x _ ↦ (hψ_diff x).hasDerivAt)
    (hψ'_cont.intervalIntegrable a b)

/-- **Non-monotone first-derivative Van der Corput lemma** (`ContDiffOn` Banach-valued amplitude
form): if $a < b$, $\xi \neq 0$, $m > 0$, $\phi$ is $C^2$ on $[a, b]$ with $|\phi'| \ge m$ on
$[a, b]$, and $\psi : \mathbb{R} \to E$ is $C^1$ on $[a, b]$, then
$\|\int_a^b e^{i \xi \phi(x)} \psi(x) \, dx\| \le
(|\xi| m)^{-1} (2 + m^{-1} \int_a^b |\phi''(x)| \, dx)
(\|\psi(b)\| + \int_a^b \|\psi'(x)\| \, dx)$. -/
theorem norm_oscillatoryIntervalIntegral_le_of_abs_derivWithin_ge
    {ϕ : ℝ → ℝ} {ψ : ℝ → E} {ξ m a b : ℝ}
    (hab : a < b) (hξ : ξ ≠ 0) (hm : 0 < m)
    (hϕ : ContDiffOn ℝ 2 ϕ (Set.Icc a b))
    (hϕ' : ∀ x ∈ Set.Icc a b, m ≤ |derivWithin ϕ (Set.Icc a b) x|)
    (hψ : ContDiffOn ℝ 1 ψ (Set.Icc a b)) :
    ‖oscillatoryIntervalIntegral ϕ ψ ξ a b‖ ≤
      (|ξ| * m)⁻¹ * (2 + m⁻¹ * ∫ x in a..b, |iteratedDerivWithin 2 ϕ (Set.Icc a b) x|) *
        (‖ψ b‖ + ∫ x in a..b, ‖derivWithin ψ (Set.Icc a b) x‖) := by
  set s := Set.Icc a b
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hab
  have hϕ₂_cont : ContinuousOn (iteratedDerivWithin 2 ϕ s) s :=
    hϕ.continuousOn_iteratedDerivWithin (m := 2) (by norm_num) hs
  have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ
  refine norm_oscillatoryIntervalIntegral_le_of_contDiffOn_amplitude hab hϕ.continuousOn
    (fun t ht ↦ ?_) hψ
  rcases ht.1.eq_or_lt with rfl | hat
  · rw [oscillatoryIntervalIntegral_same, norm_zero]
    have hint_nn : 0 ≤ ∫ x in a..b, |iteratedDerivWithin 2 ϕ s x| :=
      intervalIntegral.integral_nonneg hab.le fun _ _ ↦ abs_nonneg _
    positivity
  · have hsub : Set.Icc a t ⊆ s := Set.Icc_subset_Icc_right ht.2
    have hst : UniqueDiffOn ℝ (Set.Icc a t) := uniqueDiffOn_Icc hat
    have h1_sub : ∀ x ∈ Set.Icc a t, m ≤ |derivWithin ϕ (Set.Icc a t) x| := by
      intro x hx
      have heq := iteratedDerivWithin_subset_eq hsub hst hs (hϕ.of_le (by norm_num)) hx (n := 1)
      rw [← iteratedDerivWithin_one, heq, iteratedDerivWithin_one]
      exact hϕ' x (hsub hx)
    have h2_eq : Set.EqOn (fun x ↦ |iteratedDerivWithin 2 ϕ (Set.Icc a t) x|)
        (fun x ↦ |iteratedDerivWithin 2 ϕ s x|) [[a, t]] := by
      rw [Set.uIcc_of_le hat.le]
      intro x hx; dsimp only
      rw [iteratedDerivWithin_subset_eq hsub hst hs hϕ hx]
    have hbound := norm_oscillatoryIntervalIntegral_one_le_of_abs_derivWithin_ge
      hat hξ hm (hϕ.mono hsub) h1_sub
    rw [intervalIntegral.integral_congr h2_eq] at hbound
    refine hbound.trans ?_
    have hint_at : IntervalIntegrable (fun x ↦ |iteratedDerivWithin 2 ϕ s x|) volume a t :=
      (hϕ₂_cont.abs.mono hsub).intervalIntegrable_of_Icc hat.le
    have hint_tb : IntervalIntegrable (fun x ↦ |iteratedDerivWithin 2 ϕ s x|) volume t b :=
      (hϕ₂_cont.abs.mono (Set.Icc_subset_Icc_left hat.le)).intervalIntegrable_of_Icc ht.2
    have hint_le : ∫ x in a..t, |iteratedDerivWithin 2 ϕ s x| ≤
        ∫ x in a..b, |iteratedDerivWithin 2 ϕ s x| := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_at hint_tb]
      have hnn : 0 ≤ ∫ x in t..b, |iteratedDerivWithin 2 ϕ s x| :=
        intervalIntegral.integral_nonneg ht.2 fun _ _ ↦ abs_nonneg _
      linarith
    gcongr

/-- **Non-monotone first-derivative Van der Corput lemma** (`ContDiff` Banach-valued amplitude
form): if $a \le b$, $\xi \neq 0$, $m > 0$, $\phi : \mathbb{R} \to \mathbb{R}$ is globally $C^2$
with $|\phi'| \ge m$ on $[a, b]$, and $\psi : \mathbb{R} \to E$ is globally $C^1$, then
$\|\int_a^b e^{i \xi \phi(x)} \psi(x) \, dx\| \le
(|\xi| m)^{-1} (2 + m^{-1} \int_a^b |\phi''(x)| \, dx)
(\|\psi(b)\| + \int_a^b \|\psi'(x)\| \, dx)$. -/
theorem norm_oscillatoryIntervalIntegral_le_of_abs_deriv_ge
    {ϕ : ℝ → ℝ} {ψ : ℝ → E} {ξ m a b : ℝ}
    (hab : a ≤ b) (hξ : ξ ≠ 0) (hm : 0 < m)
    (hϕ : ContDiff ℝ 2 ϕ)
    (hϕ' : ∀ x ∈ Set.Icc a b, m ≤ |deriv ϕ x|)
    (hψ : ContDiff ℝ 1 ψ) :
    ‖oscillatoryIntervalIntegral ϕ ψ ξ a b‖ ≤
      (|ξ| * m)⁻¹ * (2 + m⁻¹ * ∫ x in a..b, |iteratedDeriv 2 ϕ x|) *
        (‖ψ b‖ + ∫ x in a..b, ‖deriv ψ x‖) := by
  have hϕ₂_cont : Continuous (iteratedDeriv 2 ϕ) := hϕ.continuous_iteratedDeriv' 2
  refine norm_oscillatoryIntervalIntegral_le_of_contDiff_amplitude hab hϕ.continuous.continuousOn
    (fun t ht ↦ ?_) hψ
  have hbound := norm_oscillatoryIntervalIntegral_one_le_of_abs_deriv_ge
    ht.1 hξ hm hϕ (fun x hx ↦ hϕ' x ⟨hx.1, hx.2.trans ht.2⟩)
  refine hbound.trans ?_
  have hint_le : ∫ x in a..t, |iteratedDeriv 2 ϕ x| ≤ ∫ x in a..b, |iteratedDeriv 2 ϕ x| := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hϕ₂_cont.abs.intervalIntegrable a t) (hϕ₂_cont.abs.intervalIntegrable t b)]
    have hnn : 0 ≤ ∫ x in t..b, |iteratedDeriv 2 ϕ x| :=
      intervalIntegral.integral_nonneg ht.2 fun _ _ ↦ abs_nonneg _
    linarith
  have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ
  gcongr

/-- **All-order Van der Corput lemma** (`ContDiffOn` Banach-valued amplitude form): for any integer
$k \ge 2$, $a < b$, $\xi \neq 0$, $\mu > 0$, $C^k$ phase $\phi$ on $[a, b]$ with
$|\phi^{(k)}| \ge \mu$ on $[a, b]$, and $C^1$ amplitude $\psi : \mathbb{R} \to E$ on $[a, b]$,
$\|\int_a^b e^{i \xi \phi(x)} \psi(x) \, dx\| \le 2^{k + 1} (|\xi| \mu)^{-1/k}
(\|\psi(b)\| + \int_a^b \|\psi'(x)\| \, dx)$. -/
theorem norm_oscillatoryIntervalIntegral_le_of_iteratedDerivWithin_ge
    {ϕ : ℝ → ℝ} {ψ : ℝ → E} {k : ℕ} {ξ μ a b : ℝ}
    (hab : a < b) (hk : 2 ≤ k) (hξ : ξ ≠ 0) (hμ : 0 < μ)
    (hϕ : ContDiffOn ℝ k ϕ (Set.Icc a b))
    (hcurv : ∀ x ∈ Set.Icc a b, μ ≤ |iteratedDerivWithin k ϕ (Set.Icc a b) x|)
    (hψ : ContDiffOn ℝ 1 ψ (Set.Icc a b)) :
    ‖oscillatoryIntervalIntegral ϕ ψ ξ a b‖ ≤
      (2 ^ (k + 1) : ℝ) * (|ξ| * μ) ^ (-(1 : ℝ) / (k : ℝ)) *
        (‖ψ b‖ + ∫ x in a..b, ‖derivWithin ψ (Set.Icc a b) x‖) := by
  have hs : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  refine norm_oscillatoryIntervalIntegral_le_of_contDiffOn_amplitude hab hϕ.continuousOn
    (fun t ht ↦ ?_) hψ
  rcases ht.1.eq_or_lt with rfl | hat
  · rw [oscillatoryIntervalIntegral_same, norm_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (mul_nonneg (abs_nonneg ξ) hμ.le) _)
  · have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht.2
    have hst : UniqueDiffOn ℝ (Set.Icc a t) := uniqueDiffOn_Icc hat
    refine norm_oscillatoryIntervalIntegral_one_le_of_iteratedDerivWithin_ge
      hat hk hξ hμ (hϕ.mono hsub) fun x hx ↦ ?_
    rw [iteratedDerivWithin_subset_eq hsub hst hs hϕ hx]
    exact hcurv x (hsub hx)

/-- **All-order Van der Corput lemma** (`ContDiff` Banach-valued amplitude form): for $k \ge 2$,
$a \le b$, $\xi \neq 0$, $\mu > 0$, globally $C^k$ phase $\phi$ with $|\phi^{(k)}| \ge \mu$ on
$[a, b]$, and globally $C^1$ amplitude $\psi : \mathbb{R} \to E$,
$\|\int_a^b e^{i \xi \phi(x)} \psi(x) \, dx\| \le 2^{k + 1} (|\xi| \mu)^{-1/k}
(\|\psi(b)\| + \int_a^b \|\psi'(x)\| \, dx)$. -/
theorem norm_oscillatoryIntervalIntegral_le_of_iteratedDeriv_ge
    {ϕ : ℝ → ℝ} {ψ : ℝ → E} {k : ℕ} {ξ μ a b : ℝ}
    (hab : a ≤ b) (hk : 2 ≤ k) (hξ : ξ ≠ 0) (hμ : 0 < μ)
    (hϕ : ContDiff ℝ k ϕ)
    (hcurv : ∀ x ∈ Set.Icc a b, μ ≤ |iteratedDeriv k ϕ x|)
    (hψ : ContDiff ℝ 1 ψ) :
    ‖oscillatoryIntervalIntegral ϕ ψ ξ a b‖ ≤
      (2 ^ (k + 1) : ℝ) * (|ξ| * μ) ^ (-(1 : ℝ) / (k : ℝ)) *
        (‖ψ b‖ + ∫ x in a..b, ‖deriv ψ x‖) :=
  norm_oscillatoryIntervalIntegral_le_of_contDiff_amplitude hab hϕ.continuous.continuousOn
    (fun _ ht ↦ norm_oscillatoryIntervalIntegral_one_le_of_iteratedDeriv_ge ht.1 hk hξ hμ hϕ
      fun x hx ↦ hcurv x ⟨hx.1, hx.2.trans ht.2⟩)
    hψ

end BanachAmplitude

/-! ### Non-vacuity and sharpness witnesses -/

private lemma hasDerivAt_cubic_div_six (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y ^ 3 / 6) (x ^ 2 / 2) x := by
  convert (hasDerivAt_pow 3 x).mul_const (6 : ℝ)⁻¹ using 1
  · ext y; ring
  · ring

private lemma hasDerivAt_sq_div_two (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
  convert (hasDerivAt_pow 2 x).mul_const (2 : ℝ)⁻¹ using 1
  · ext y; ring
  · ring

private lemma iteratedDeriv_three_cubic_div_six :
    iteratedDeriv 3 (fun x : ℝ ↦ x ^ 3 / 6) = fun _ ↦ 1 := by
  have hd1 : deriv (fun x : ℝ ↦ x ^ 3 / 6) = fun x ↦ x ^ 2 / 2 :=
    funext fun x ↦ (hasDerivAt_cubic_div_six x).deriv
  have hd2 : deriv (fun x : ℝ ↦ x ^ 2 / 2) = fun x ↦ x :=
    funext fun x ↦ (hasDerivAt_sq_div_two x).deriv
  have hd3 : deriv (fun x : ℝ ↦ x) = fun _ ↦ 1 :=
    funext fun x ↦ (hasDerivAt_id' x).deriv
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ,
    show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2, hd3]

/-- **Positive cubic Airy-phase witness on $[0, 1]$** ($k = 3$): for the cubic phase
$\phi(x) = x^3 / 6$ (whose first and second derivatives vanish at $0$, while $\phi'''(x) = 1$
everywhere) and unit amplitude $1 \in \mathbb{C}$, for every $\xi \neq 0$,
$\|\int_0^1 e^{i \xi x^3 / 6} \, dx\| \le 8 |\xi|^{-1/3}$. -/
theorem norm_oscillatoryIntervalIntegral_cubic_one_le {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖oscillatoryIntervalIntegral (fun x ↦ x ^ 3 / 6) (fun _ ↦ (1 : ℂ)) ξ 0 1‖ ≤
      8 * |ξ| ^ (-(1 / 3 : ℝ)) := by
  have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ
  by_cases hle : |ξ| ≤ 1
  · have htriv := norm_oscillatoryIntervalIntegral_one_le
      (ϕ := fun x ↦ x ^ 3 / 6) (ξ := ξ) (zero_le_one : (0 : ℝ) ≤ 1)
    have hrpow : (1 : ℝ) ≤ |ξ| ^ (-(1 / 3 : ℝ)) := by
      rw [Real.rpow_neg hξ_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos hξ_pos _)]
      exact Real.rpow_le_one hξ_pos.le hle (by norm_num)
    linarith
  · push Not at hle
    let δ : ℝ := |ξ| ^ (-(1 / 3 : ℝ))
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hξ_pos _
    have hδ_le : δ ≤ 1 := by
      dsimp only [δ]
      rw [Real.rpow_neg hξ_pos.le, inv_le_one_iff₀]
      exact Or.inr (Real.one_le_rpow hle.le (by norm_num))
    have hg_cont : ContinuousOn
        (fun x ↦ Complex.exp (((ξ * (x ^ 3 / 6) : ℝ) : ℂ) * Complex.I) • (1 : ℂ))
        (Set.Icc 0 1) :=
      (continuousOn_exp_phase_Icc ξ (((continuous_pow 3).div_const 6).continuousOn)).smul
        continuousOn_const
    have hint₁ : IntervalIntegrable _ volume 0 δ :=
      (hg_cont.mono (Set.Icc_subset_Icc_right hδ_le)).intervalIntegrable_of_Icc hδ_pos.le
    have hint₂ : IntervalIntegrable _ volume δ 1 :=
      (hg_cont.mono (Set.Icc_subset_Icc_left hδ_pos.le)).intervalIntegrable_of_Icc hδ_le
    rw [← oscillatoryIntervalIntegral_add_adjacent_intervals hint₁ hint₂]
    have hb₁ : ‖oscillatoryIntervalIntegral (fun x ↦ x ^ 3 / 6) (fun _ ↦ (1 : ℂ)) ξ 0 δ‖ ≤ δ := by
      simpa using norm_oscillatoryIntervalIntegral_one_le
        (ϕ := fun x ↦ x ^ 3 / 6) (ξ := ξ) hδ_pos.le
    have hb₂ : ‖oscillatoryIntervalIntegral (fun x ↦ x ^ 3 / 6) (fun _ ↦ (1 : ℂ)) ξ δ 1‖ ≤
        4 * Real.sqrt 2 * (|ξ| * δ) ^ (-(1 / 2 : ℝ)) :=
      norm_oscillatoryIntervalIntegral_one_le_of_deriv2_ge hδ_le hξ hδ_pos
        (fun x _ ↦ hasDerivAt_cubic_div_six x)
        (fun x _ ↦ hasDerivAt_sq_div_two x)
        (continuous_id.intervalIntegrable δ 1)
        (Or.inl fun x hx ↦ hx.1)
    have hrpow : (|ξ| * δ) ^ (-(1 / 2 : ℝ)) = δ := by
      dsimp only [δ]
      have hprod : |ξ| * |ξ| ^ (-(1 / 3 : ℝ)) = |ξ| ^ (2 / 3 : ℝ) := by
        nth_rw 1 [← Real.rpow_one |ξ|]
        rw [← Real.rpow_add hξ_pos]; norm_num
      rw [hprod, ← Real.rpow_mul hξ_pos.le]; norm_num
    rw [hrpow] at hb₂
    refine (norm_add_le _ _).trans ?_
    nlinarith [four_mul_sqrt_two_le_six]

/-- **Active hypothesis witness for $k = 3$ Van der Corput**: there exists a smooth phase
$\phi : \mathbb{R} \to \mathbb{R}$ (namely $\phi(x) = x^3 / 6$) satisfying `ContDiff ℝ 3 ϕ`,
$\phi'(0) = 0$, $\phi''(0) = 0$, $|\phi'''(x)| \ge 1$ on $[0, 1]$, and
$\|\int_0^1 e^{i \xi \phi(x)} \, dx\| \le 8 |\xi|^{-1/3}$ for every $\xi \neq 0$. -/
theorem exists_cubic_phase_iteratedDeriv_three_witness :
    ∃ ϕ : ℝ → ℝ, ContDiff ℝ 3 ϕ ∧ deriv ϕ 0 = 0 ∧ iteratedDeriv 2 ϕ 0 = 0 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, (1 : ℝ) ≤ |iteratedDeriv 3 ϕ x|) ∧
      ∀ ξ : ℝ, ξ ≠ 0 →
        ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ 0 1‖ ≤
          8 * |ξ| ^ (-(1 / 3 : ℝ)) := by
  refine ⟨fun x ↦ x ^ 3 / 6, by fun_prop, ?_, ?_, ?_, fun _ hξ ↦
    norm_oscillatoryIntervalIntegral_cubic_one_le hξ⟩
  · rw [(hasDerivAt_cubic_div_six 0).deriv]; norm_num
  · have hd1 : deriv (fun x : ℝ ↦ x ^ 3 / 6) = fun x ↦ x ^ 2 / 2 :=
      funext fun x ↦ (hasDerivAt_cubic_div_six x).deriv
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1,
      (hasDerivAt_sq_div_two 0).deriv]
  · intro x _; rw [iteratedDeriv_three_cubic_div_six]; norm_num

/-- **Positive non-monotone first-derivative witness on $[0, 1]$** ($k = 1$): for the polynomial
phase $\phi(x) = 2x + x^2 - x^3$, whose second derivative $\phi''(x) = 2 - 6x$ changes sign on
$[0, 1]$ ($\phi''(0) = 2 > 0 > -4 = \phi''(1)$, precluding the monotone-derivative Van der Corput
lemma) while $|\phi'(x)| = 2 + 2x - 3x^2 \ge 1$ on $[0, 1]$, the non-monotone first-derivative
Van der Corput bound gives $\|\int_0^1 e^{i \xi (2x + x^2 - x^3)} \, dx\| \le 6 |\xi|⁻¹$ for all
$\xi \neq 0$. -/
theorem norm_oscillatoryIntervalIntegral_nonmonotone_cubic_one_le {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖oscillatoryIntervalIntegral (fun x ↦ 2 * x + x ^ 2 - x ^ 3) (fun _ ↦ (1 : ℂ)) ξ 0 1‖ ≤
      6 * |ξ|⁻¹ := by
  let ϕ : ℝ → ℝ := fun x ↦ 2 * x + x ^ 2 - x ^ 3
  have hd1 : ∀ x : ℝ, HasDerivAt ϕ (2 + 2 * x - 3 * x ^ 2) x := fun x ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (2 : ℝ)
    exact (hlin.add (by simpa using hasDerivAt_pow 2 x)).sub (by simpa using hasDerivAt_pow 3 x)
  have hd2 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ 2 + 2 * y - 3 * y ^ 2) (2 - 6 * x) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ 2 + 2 * y) 2 x := by
      simpa only [mul_one, zero_add] using ((hasDerivAt_id' x).const_mul (2 : ℝ)).const_add 2
    have h2 : HasDerivAt (fun y : ℝ ↦ 3 * y ^ 2) (6 * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul (3 : ℝ) using 1; ring
    exact h1.sub h2
  have hderiv1 : deriv ϕ = fun x ↦ 2 + 2 * x - 3 * x ^ 2 := funext fun x ↦ (hd1 x).deriv
  have hderiv2 : iteratedDeriv 2 ϕ = fun x ↦ 2 - 6 * x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hderiv1]
    exact funext fun x ↦ (hd2 x).deriv
  have hge : ∀ x ∈ Set.Icc (0 : ℝ) 1, (1 : ℝ) ≤ |deriv ϕ x| := fun x hx ↦ by
    rw [hderiv1]
    have hfac : 2 + 2 * x - 3 * x ^ 2 - 1 = (1 - x) * (1 + 3 * x) := by ring
    have hnn := mul_nonneg (by linarith [hx.2] : 0 ≤ 1 - x) (by linarith [hx.1] : 0 ≤ 1 + 3 * x)
    exact (by linarith : 1 ≤ 2 + 2 * x - 3 * x ^ 2).trans (le_abs_self _)
  have hbound := norm_oscillatoryIntervalIntegral_one_le_of_abs_deriv_ge
    (zero_le_one : (0 : ℝ) ≤ 1) hξ one_pos (by dsimp only [ϕ]; fun_prop) hge
  rw [hderiv2, mul_one, inv_one, one_mul] at hbound
  refine hbound.trans ?_
  have hcont : IntervalIntegrable (fun x : ℝ ↦ |2 - 6 * x|) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ |2 - 6 * x|).intervalIntegrable 0 1
  have hint_le : ∫ x in (0 : ℝ)..1, |2 - 6 * x| ≤ 4 := by
    simpa using intervalIntegral.integral_mono_on zero_le_one hcont intervalIntegrable_const
      fun x hx ↦ abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
  nlinarith [inv_nonneg.mpr (abs_nonneg ξ)]

/-- **All-order flat-phase sharpness witness on $[0, 1]$**: for the flat phase $\phi \equiv 0$
(violating $\mu > 0$ at every derivative order $k \ge 1$), the unit-amplitude oscillatory integral
has norm $1$ for every $\xi \neq 0$, and for every integer $k \ge 1$ no power-decay bound
$C |\xi|^{-1/k}$ can hold uniformly over all $\xi \neq 0$. -/
theorem not_exists_oscillatoryIntervalIntegral_zero_phase_rpow_le
    {k : ℕ} (hk : 1 ≤ k) :
    (∀ ξ : ℝ, ξ ≠ 0 →
      ‖oscillatoryIntervalIntegral (fun _ ↦ 0) (fun _ ↦ (1 : ℂ)) ξ 0 1‖ = 1) ∧
    ¬∃ C : ℝ, ∀ ξ : ℝ, ξ ≠ 0 →
      ‖oscillatoryIntervalIntegral (fun _ ↦ 0) (fun _ ↦ (1 : ℂ)) ξ 0 1‖ ≤
        C * |ξ| ^ (-(1 : ℝ) / (k : ℝ)) := by
  have hnorm := norm_oscillatoryIntervalIntegral_zero_phase_one
  refine ⟨fun ξ _ ↦ hnorm ξ, fun ⟨C, hC⟩ ↦ ?_⟩
  by_cases hC_pos : 0 < C
  · have h2C_pos : 0 < 2 * C := by linarith
    have hξ₀_pos : 0 < (2 * C) ^ k := pow_pos h2C_pos k
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hk).ne'
    have htest := hC ((2 * C) ^ k) hξ₀_pos.ne'
    rw [hnorm, abs_of_pos hξ₀_pos, ← Real.rpow_natCast (2 * C) k, ← Real.rpow_mul h2C_pos.le,
      show (k : ℝ) * (-(1 : ℝ) / (k : ℝ)) = -1 by field_simp, Real.rpow_neg_one] at htest
    linarith [show C * (2 * C)⁻¹ = 1 / 2 by field_simp]
  · have htest := hC 1 one_ne_zero
    rw [hnorm 1, abs_one, Real.one_rpow, mul_one] at htest; linarith

end MeasureTheory
