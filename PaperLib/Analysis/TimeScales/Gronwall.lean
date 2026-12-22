module

public import PaperLib.Analysis.TimeScales.Exponential

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Time-Scale Gronwall Inequalities

Foundational development of the Wong–Yeh–Hong linear and iterated integral–sum Gronwall–Bellman
inequalities on an arbitrary time scale `𝕋 : TimeScale`:

1. **Iterated Gronwall inequality (`gronwall_timeScale` & `gronwall_timeScale_exp`)**: the two-part
   Wong–Yeh–Hong inequality for `rd`-continuous nonnegative `y`, nonnegative nondecreasing `f` on
   `𝕋.Icc a s`, and `rd`-continuous nonnegative `g, h` on `𝕋.Ico a s` satisfying
   `y t ≤ f t + 𝕋.deltaIntegral a t (fun u ↦ h u * (y u + 𝕋.deltaIntegral a u (fun τ ↦ ...)))`,
   establishing both the sharper integral-exponential bound and the closed-form
   `timeScaleExp (h + g)` bound, together with the zero-forcing (`gronwall_timeScale_eq_zero`) and
   linear Bellman–Gronwall (`gronwall_timeScale_linear`) corollaries.
2. **Sharpness & necessity witnesses**: `TimeScale.exists_gronwall_strict_improvement_real` showing
   that the iterated bound in `gronwall_timeScale` strictly improves on `gronwall_timeScale_exp` on
   `TimeScale.real`, and `TimeScale.exists_gronwall_counterexample_neg_weight_int` showing on
   `TimeScale.int` that positive regressivity alone cannot replace nonnegativity `h ≥ 0`.

## References

* Abdul Awal Hadi Ahmed, Bipan Hazarika, *On Abstract Nonlinear Integro-Dynamic Equations in
  Time Scale*, arXiv:2404.11616 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TimeScale

section Gronwall

private lemma isRdContinuous_signedDeltaIntegral {𝕋 : TimeScale} {f : ℝ → ℝ}
    (hf : 𝕋.IsRdContinuous f) {a : ℝ} (ha : a ∈ 𝕋) :
    𝕋.IsRdContinuous (fun u ↦ 𝕋.signedDeltaIntegral a u f) :=
  continuousOn_isRdContinuous fun _ ht ↦ hf.continuousWithinAt_signedDeltaIntegral ha ht

private lemma continuousOn_timeScaleExp_left {𝕋 : TimeScale} {p : ℝ → ℝ}
    (hp : 𝕋.IsRdContinuous p) {a lo hi : ℝ} (ha : a ∈ 𝕋) :
    ContinuousOn (fun u ↦ 𝕋.timeScaleExp p u a) (𝕋.Icc lo hi) := fun _ hu ↦
  (Complex.continuous_re.continuousAt.comp_continuousWithinAt
    (Complex.continuous_exp.continuousAt.comp_continuousWithinAt
      (hp.cylinderTransformC.continuousWithinAt_signedDeltaIntegral ha
        (mem_Icc.mp hu).2.2))).mono (𝕋.Icc_subset_carrier _ _)

private lemma isRdContinuous_timeScaleExp_of_isRdContinuous {𝕋 : TimeScale} {p : ℝ → ℝ}
    (hp : 𝕋.IsRdContinuous p) {a : ℝ} (ha : a ∈ 𝕋) :
    𝕋.IsRdContinuous (fun u ↦ 𝕋.timeScaleExp p u a) :=
  continuousOn_isRdContinuous fun _ hu ↦
    Complex.continuous_re.continuousAt.comp_continuousWithinAt
      (Complex.continuous_exp.continuousAt.comp_continuousWithinAt
        (hp.cylinderTransformC.continuousWithinAt_signedDeltaIntegral ha hu))

private lemma gronwall_v_bound {𝕋 : TimeScale} {y f g h : ℝ → ℝ} {a s : ℝ}
    (ha : a ∈ 𝕋) (hs : s ∈ 𝕋) (has : a ≤ s)
    (hy : 𝕋.IsRdContinuous y) (hg : 𝕋.IsRdContinuous g) (hh : 𝕋.IsRdContinuous h)
    (hy_nn : ∀ t ∈ 𝕋.Icc a s, 0 ≤ y t)
    (hf_nn : ∀ t ∈ 𝕋.Icc a s, 0 ≤ f t)
    (hf_mono : ∀ ⦃t₁ t₂⦄, t₁ ∈ 𝕋.Icc a s → t₂ ∈ 𝕋.Icc a s → t₁ ≤ t₂ → f t₁ ≤ f t₂)
    (hg_nn : ∀ t ∈ 𝕋.Ico a s, 0 ≤ g t)
    (hh_nn : ∀ t ∈ 𝕋.Ico a s, 0 ≤ h t)
    (hineq : ∀ t ∈ 𝕋.Icc a s,
      y t ≤ f t + 𝕋.deltaIntegral a t
        (fun u ↦ h u * (y u + 𝕋.deltaIntegral a u (fun τ ↦ g τ * y τ)))) :
    let h' : ℝ → ℝ := fun τ ↦ max (h τ) 0
    let g' : ℝ → ℝ := fun τ ↦ max (g τ) 0
    let integrand : ℝ → ℝ :=
      fun u ↦ h' u * (y u + 𝕋.signedDeltaIntegral a u (fun τ ↦ g' τ * y τ))
    let z : ℝ → ℝ := fun t ↦ 𝕋.signedDeltaIntegral a t integrand
    y s ≤ f s + z s ∧
      (∀ t ∈ 𝕋.Ico a s, integrand t ≤
        h' t * (f s * 𝕋.timeScaleExp (fun τ ↦ h' τ + g' τ) t a)) ∧
      𝕋.IsRdContinuous integrand ∧
      (∀ t ∈ 𝕋.Ico a s, 𝕋.HasDeltaDerivAt z (integrand t) t) ∧
      ContinuousOn z (𝕋.Icc a s) := by
  intro h' g' integrand z
  have hh'_rd : 𝕋.IsRdContinuous h' := hh.comp_continuous (continuous_id.max continuous_const)
  have hg'_rd : 𝕋.IsRdContinuous g' := hg.comp_continuous (continuous_id.max continuous_const)
  have hh'_nn : ∀ τ, 0 ≤ h' τ := fun τ ↦ le_max_right _ _
  have hg'_nn : ∀ τ, 0 ≤ g' τ := fun τ ↦ le_max_right _ _
  have hgy_rd : 𝕋.IsRdContinuous (fun τ ↦ g' τ * y τ) := hg'_rd.mul hy
  have hIg_rd : 𝕋.IsRdContinuous (fun u ↦ 𝕋.signedDeltaIntegral a u (fun τ ↦ g' τ * y τ)) :=
    isRdContinuous_signedDeltaIntegral hgy_rd ha
  have hint_rd : 𝕋.IsRdContinuous integrand := hh'_rd.mul (hy.add hIg_rd)
  have hz_cont : ContinuousOn z (𝕋.Icc a s) := fun _ hu ↦
    (hint_rd.continuousWithinAt_signedDeltaIntegral ha (mem_Icc.mp hu).2.2).mono
      (𝕋.Icc_subset_carrier _ _)
  have hz_deriv : ∀ t ∈ 𝕋.Ico a s, 𝕋.HasDeltaDerivAt z (integrand t) t := fun t ht ↦
    hasDeltaDerivAt_signedDeltaIntegral_of_exists_gt hint_rd ha (mem_Ico.mp ht).2.2
      ⟨s, hs, (mem_Ico.mp ht).2.1⟩
  have hz_eq_delta : ∀ t ∈ 𝕋.Icc a s,
      z t = 𝕋.deltaIntegral a t (fun u ↦ h u * (y u + 𝕋.deltaIntegral a u (fun τ ↦ g τ * y τ))) :=
    fun t ht ↦ by
      have hat : a ≤ t := (mem_Icc.mp ht).1
      have hts : t ≤ s := (mem_Icc.mp ht).2.1
      rw [show z t = 𝕋.deltaIntegral a t integrand from
        by dsimp [z]; rw [signedDeltaIntegral_of_le hat, deltaIntegral_def]]
      rw [deltaIntegral_def, deltaIntegral_def]
      refine setIntegral_congr_fun (𝕋.measurableSet_Ico a t) fun u hu ↦ ?_
      have hu_Ico : u ∈ 𝕋.Ico a s :=
        mem_Ico.mpr ⟨(mem_Ico.mp hu).1, (mem_Ico.mp hu).2.1.trans_le hts, (mem_Ico.mp hu).2.2⟩
      have hau : a ≤ u := (mem_Ico.mp hu).1
      have hus : u < s := (mem_Ico.mp hu_Ico).2.1
      dsimp [integrand, h']
      rw [max_eq_left (hh_nn u hu_Ico), signedDeltaIntegral_of_le hau, ← deltaIntegral_def,
        deltaIntegral_def, deltaIntegral_def]
      congr 2
      refine setIntegral_congr_fun (𝕋.measurableSet_Ico a u) fun τ hτ ↦ ?_
      have hτ_Ico : τ ∈ 𝕋.Ico a s :=
        mem_Ico.mpr ⟨(mem_Ico.mp hτ).1, (mem_Ico.mp hτ).2.1.trans hus, (mem_Ico.mp hτ).2.2⟩
      dsimp [g']
      rw [max_eq_left (hg_nn τ hτ_Ico)]
  have hs_Icc : s ∈ 𝕋.Icc a s := mem_Icc.mpr ⟨has, le_rfl, hs⟩
  have hys : y s ≤ f s + z s := by
    rw [hz_eq_delta s hs_Icc]
    exact hineq s hs_Icc
  let R : ℝ → ℝ := fun t ↦ f s + z t
  let v : ℝ → ℝ := fun t ↦ R t + 𝕋.signedDeltaIntegral a t (fun τ ↦ g' τ * R τ)
  have hR_rd : 𝕋.IsRdContinuous R := (isRdContinuous_const 𝕋 (f s)).add
    (isRdContinuous_signedDeltaIntegral hint_rd ha)
  have hR_cont : ContinuousOn R (𝕋.Icc a s) := continuousOn_const.add hz_cont
  have hgR_rd : 𝕋.IsRdContinuous (fun τ ↦ g' τ * R τ) := hg'_rd.mul hR_rd
  have hv_cont : ContinuousOn v (𝕋.Icc a s) := hR_cont.add fun _ hu ↦
    (hgR_rd.continuousWithinAt_signedDeltaIntegral ha (mem_Icc.mp hu).2.2).mono
      (𝕋.Icc_subset_carrier _ _)
  have hy_le_R : ∀ t ∈ 𝕋.Icc a s, y t ≤ R t := fun t ht ↦ by
    have h1 := hineq t ht
    rw [← hz_eq_delta t ht] at h1
    linarith [hf_mono ht hs_Icc (mem_Icc.mp ht).2.1]
  have hR_nn : ∀ t ∈ 𝕋.Icc a s, 0 ≤ R t := fun t ht ↦ by
    have hat : a ≤ t := (mem_Icc.mp ht).1
    have hts : t ≤ s := (mem_Icc.mp ht).2.1
    have hz_nn : 0 ≤ z t := by
      dsimp [z]
      rw [signedDeltaIntegral_of_le hat, ← deltaIntegral_def]
      refine deltaIntegral_nonneg fun u hu ↦ ?_
      have hau : a ≤ u := (mem_Ico.mp hu).1
      have hut : u < t := (mem_Ico.mp hu).2.1
      have hu_Icc : u ∈ 𝕋.Icc a s := mem_Icc.mpr ⟨hau, hut.le.trans hts, (mem_Ico.mp hu).2.2⟩
      have hIg_nn : 0 ≤ 𝕋.signedDeltaIntegral a u (fun τ ↦ g' τ * y τ) := by
        rw [signedDeltaIntegral_of_le hau, ← deltaIntegral_def]
        refine deltaIntegral_nonneg fun τ hτ ↦ mul_nonneg (hg'_nn τ) (hy_nn τ ?_)
        exact mem_Icc.mpr ⟨(mem_Ico.mp hτ).1,
          (mem_Ico.mp hτ).2.1.le.trans (hut.le.trans hts), (mem_Ico.mp hτ).2.2⟩
      exact mul_nonneg (hh'_nn u) (add_nonneg (hy_nn u hu_Icc) hIg_nn)
    exact add_nonneg (hf_nn s hs_Icc) hz_nn
  have hR_le_v : ∀ t ∈ 𝕋.Icc a s, R t ≤ v t := fun t ht ↦ by
    have hat : a ≤ t := (mem_Icc.mp ht).1
    have hts : t ≤ s := (mem_Icc.mp ht).2.1
    dsimp [v]
    have hnn : 0 ≤ 𝕋.signedDeltaIntegral a t (fun τ ↦ g' τ * R τ) := by
      rw [signedDeltaIntegral_of_le hat, ← deltaIntegral_def]
      refine deltaIntegral_nonneg fun τ hτ ↦ mul_nonneg (hg'_nn τ) (hR_nn τ ?_)
      exact mem_Icc.mpr ⟨(mem_Ico.mp hτ).1,
        (mem_Ico.mp hτ).2.1.le.trans hts, (mem_Ico.mp hτ).2.2⟩
    linarith
  have hint_le_hv : ∀ t ∈ 𝕋.Ico a s, integrand t ≤ h' t * v t := fun t ht ↦ by
    have hat : a ≤ t := (mem_Ico.mp ht).1
    have hts : t < s := (mem_Ico.mp ht).2.1
    have htm : t ∈ 𝕋 := (mem_Ico.mp ht).2.2
    have ht_Icc : t ∈ 𝕋.Icc a s := mem_Icc.mpr ⟨hat, hts.le, htm⟩
    have hIg_le : 𝕋.signedDeltaIntegral a t (fun τ ↦ g' τ * y τ) ≤
        𝕋.signedDeltaIntegral a t (fun τ ↦ g' τ * R τ) := by
      rw [signedDeltaIntegral_of_le hat, signedDeltaIntegral_of_le hat,
        ← deltaIntegral_def, ← deltaIntegral_def]
      exact deltaIntegral_mono (hgy_rd.integrableOn_deltaMeasure_Ico ha htm)
        (hgR_rd.integrableOn_deltaMeasure_Ico ha htm) fun τ hτ ↦ by
          refine mul_le_mul_of_nonneg_left (hy_le_R τ ?_) (hg'_nn τ)
          exact mem_Icc.mpr ⟨(mem_Ico.mp hτ).1,
            (mem_Ico.mp hτ).2.1.le.trans hts.le, (mem_Ico.mp hτ).2.2⟩
    calc integrand t = h' t * (y t + 𝕋.signedDeltaIntegral a t (fun τ ↦ g' τ * y τ)) := rfl
      _ ≤ h' t * (R t + 𝕋.signedDeltaIntegral a t (fun τ ↦ g' τ * R τ)) :=
          mul_le_mul_of_nonneg_left (add_le_add (hy_le_R t ht_Icc) hIg_le) (hh'_nn t)
      _ = h' t * v t := rfl
  let p : ℝ → ℝ := fun τ ↦ h' τ + g' τ
  have hp_pos : 𝕋.IsPosRegressive p :=
    isPosRegressive_of_nonneg (hh'_rd.add hg'_rd) fun τ _ ↦ add_nonneg (hh'_nn τ) (hg'_nn τ)
  let q : ℝ → ℝ := 𝕋.circleNeg p
  have hq_pos : 𝕋.IsPosRegressive q := hp_pos.circleNeg
  let w : ℝ → ℝ := fun t ↦ v t * 𝕋.timeScaleExp q t a
  have hw_cont : ContinuousOn w (𝕋.Icc a s) :=
    hv_cont.mul (continuousOn_timeScaleExp_left hq_pos.1 ha)
  have hw_deriv : ∀ t ∈ 𝕋.Ico a s, ∃ f' ≥ 0, 𝕋.HasDeltaDerivAt (fun u ↦ -w u) f' t :=
    fun t ht ↦ by
      have hat : a ≤ t := (mem_Ico.mp ht).1
      have hts : t < s := (mem_Ico.mp ht).2.1
      have htm : t ∈ 𝕋 := (mem_Ico.mp ht).2.2
      have ht_Icc : t ∈ 𝕋.Icc a s := mem_Icc.mpr ⟨hat, hts.le, htm⟩
      have hgt : ∃ u ∈ 𝕋, t < u := ⟨s, hs, hts⟩
      have hdz := hz_deriv t ht
      have hdR : 𝕋.HasDeltaDerivAt R (integrand t) t := by
        simpa [R] using hasDeltaDerivAt_add (hasDeltaDerivAt_const 𝕋 (f s) hdz.mem_kappaTop) hdz
      have hdv : 𝕋.HasDeltaDerivAt v (integrand t + g' t * R t) t :=
        hasDeltaDerivAt_add hdR (hasDeltaDerivAt_signedDeltaIntegral_of_exists_gt hgR_rd ha htm hgt)
      have hdq : 𝕋.HasDeltaDerivAt (fun u ↦ 𝕋.timeScaleExp q u a)
          (q t * 𝕋.timeScaleExp q t a) t :=
        hasDeltaDerivAt_timeScaleExp hq_pos.isRegressive ha htm hgt
      have hprod := hasDeltaDerivAt_mul hdv hdq
      have hsig_eq := hdq.sigma_eq_add_mu_mul
      have hne : 1 + 𝕋.mu t * p t ≠ 0 := (hp_pos.one_add_mu_mul_pos htm).ne'
      have hq_alg : q t = -(p t) * (1 + 𝕋.mu t * q t) := by
        dsimp [q]
        rw [one_add_mu_mul_circleNeg hne, circleNeg_def]
        field_simp [hne]
      have hqt_eq : q t * 𝕋.timeScaleExp q t a = -(p t) * 𝕋.timeScaleExp q (𝕋.sigma t) a := by
        rw [hsig_eq]
        conv_lhs => rw [hq_alg]
        ring
      have hderiv_id :
          (integrand t + g' t * R t) * 𝕋.timeScaleExp q (𝕋.sigma t) a +
            v t * (q t * 𝕋.timeScaleExp q t a) =
          (integrand t + g' t * R t - p t * v t) * 𝕋.timeScaleExp q (𝕋.sigma t) a := by
        rw [hqt_eq]
        ring
      have hsig_pos : 0 < 𝕋.timeScaleExp q (𝕋.sigma t) a :=
        timeScaleExp_pos_of_isPosRegressive hq_pos (sigma_mem htm) ha
      have hdiff_nonpos : integrand t + g' t * R t - p t * v t ≤ 0 := by
        have h1 := hint_le_hv t ht
        have h2 : g' t * R t ≤ g' t * v t := mul_le_mul_of_nonneg_left (hR_le_v t ht_Icc) (hg'_nn t)
        dsimp [p]
        linarith
      refine ⟨-((integrand t + g' t * R t) * 𝕋.timeScaleExp q (𝕋.sigma t) a +
        v t * (q t * 𝕋.timeScaleExp q t a)), ?_, ?_⟩
      · rw [hderiv_id, ge_iff_le, neg_nonneg]
        exact mul_nonpos_of_nonpos_of_nonneg hdiff_nonpos hsig_pos.le
      · simpa [w] using hasDeltaDerivAt_neg hprod
  have hv_le : ∀ t ∈ 𝕋.Icc a s, v t ≤ f s * 𝕋.timeScaleExp p t a := fun t ht ↦ by
    have htm : t ∈ 𝕋 := (mem_Icc.mp ht).2.2
    have hat : a ≤ t := (mem_Icc.mp ht).1
    have hmono : -w a ≤ -w t := HasDeltaDerivAt.nonneg_of_Ico (f := fun u ↦ -w u) ha htm hat
      (hw_cont.neg.mono fun u hu ↦ mem_Icc.mpr ⟨(mem_Icc.mp hu).1,
        (mem_Icc.mp hu).2.1.trans (mem_Icc.mp ht).2.1, (mem_Icc.mp hu).2.2⟩)
      fun u hu ↦ hw_deriv u (mem_Ico.mpr ⟨(mem_Ico.mp hu).1,
        (mem_Ico.mp hu).2.1.trans_le (mem_Icc.mp ht).2.1, (mem_Ico.mp hu).2.2⟩)
    have hwa : w a = f s := by
      dsimp [w, v, R, z]
      simp
    have hwt : w t ≤ f s := by linarith
    have hp_exp_pos : 0 < 𝕋.timeScaleExp p t a := timeScaleExp_pos_of_isPosRegressive hp_pos htm ha
    have hq_inv : 𝕋.timeScaleExp q t a = (𝕋.timeScaleExp p t a)⁻¹ :=
      timeScaleExp_circleNeg hp_pos.isRegressive htm ha
    dsimp [w] at hwt
    rw [hq_inv, mul_inv_le_iff₀ hp_exp_pos] at hwt
    exact hwt
  refine ⟨hys, fun t ht ↦ ?_, hint_rd, hz_deriv, hz_cont⟩
  have ht_Icc : t ∈ 𝕋.Icc a s := mem_Icc.mpr ⟨(mem_Ico.mp ht).1, (mem_Ico.mp ht).2.1.le,
    (mem_Ico.mp ht).2.2⟩
  exact (hint_le_hv t ht).trans (mul_le_mul_of_nonneg_left (hv_le t ht_Icc) (hh'_nn t))

/-- **Time-scale iterated Gronwall inequality** (Wong–Yeh–Hong 2006, Theorem 2.1(a)):
if `y` is `rd`-continuous and nonnegative on `𝕋.Icc a s`, `f` is nonnegative and nondecreasing on
`𝕋.Icc a s`, `g, h` are `rd`-continuous and nonnegative on `𝕋.Ico a s`, and
`y t ≤ f t + 𝕋.deltaIntegral a t (fun u ↦ h u * (y u + 𝕋.deltaIntegral a u (fun τ ↦ g τ * y τ)))`
for all `t ∈ 𝕋.Icc a s`, then
`y s ≤ f s * (1 + 𝕋.deltaIntegral a s (fun u ↦ h u * 𝕋.timeScaleExp (fun τ ↦ h τ + g τ) u a))`. -/
theorem gronwall_timeScale {𝕋 : TimeScale} {y f g h : ℝ → ℝ} {a s : ℝ}
    (ha : a ∈ 𝕋) (hs : s ∈ 𝕋) (has : a ≤ s)
    (hy : 𝕋.IsRdContinuous y) (hg : 𝕋.IsRdContinuous g) (hh : 𝕋.IsRdContinuous h)
    (hy_nn : ∀ t ∈ 𝕋.Icc a s, 0 ≤ y t)
    (hf_nn : ∀ t ∈ 𝕋.Icc a s, 0 ≤ f t)
    (hf_mono : ∀ ⦃t₁ t₂⦄, t₁ ∈ 𝕋.Icc a s → t₂ ∈ 𝕋.Icc a s → t₁ ≤ t₂ → f t₁ ≤ f t₂)
    (hg_nn : ∀ t ∈ 𝕋.Ico a s, 0 ≤ g t)
    (hh_nn : ∀ t ∈ 𝕋.Ico a s, 0 ≤ h t)
    (hineq : ∀ t ∈ 𝕋.Icc a s,
      y t ≤ f t + 𝕋.deltaIntegral a t
        (fun u ↦ h u * (y u + 𝕋.deltaIntegral a u (fun τ ↦ g τ * y τ)))) :
    y s ≤ f s * (1 + 𝕋.deltaIntegral a s
      (fun u ↦ h u * 𝕋.timeScaleExp (fun τ ↦ h τ + g τ) u a)) := by
  obtain ⟨hys, hbound, hint_rd, hz_deriv, hz_cont⟩ :=
    gronwall_v_bound ha hs has hy hg hh hy_nn hf_nn hf_mono hg_nn hh_nn hineq
  let h' : ℝ → ℝ := fun τ ↦ max (h τ) 0
  let g' : ℝ → ℝ := fun τ ↦ max (g τ) 0
  let p : ℝ → ℝ := fun τ ↦ h' τ + g' τ
  have hh'_rd : 𝕋.IsRdContinuous h' := hh.comp_continuous (continuous_id.max continuous_const)
  have hg'_rd : 𝕋.IsRdContinuous g' := hg.comp_continuous (continuous_id.max continuous_const)
  have hp_rd : 𝕋.IsRdContinuous p := hh'_rd.add hg'_rd
  have hexp_rd : 𝕋.IsRdContinuous (fun u ↦ 𝕋.timeScaleExp p u a) :=
    isRdContinuous_timeScaleExp_of_isRdContinuous hp_rd ha
  have hrhs_rd : 𝕋.IsRdContinuous (fun u ↦ f s * (h' u * 𝕋.timeScaleExp p u a)) :=
    (isRdContinuous_const 𝕋 (f s)).mul (hh'_rd.mul hexp_rd)
  have hz_eq :
      𝕋.signedDeltaIntegral a s
          (fun u ↦ h' u * (y u + 𝕋.signedDeltaIntegral a u (fun τ ↦ g' τ * y τ))) -
        𝕋.signedDeltaIntegral a a
          (fun u ↦ h' u * (y u + 𝕋.signedDeltaIntegral a u (fun τ ↦ g' τ * y τ))) =
      𝕋.deltaIntegral a s
        (fun u ↦ h' u * (y u + 𝕋.signedDeltaIntegral a u (fun τ ↦ g' τ * y τ))) :=
    deltaIntegral_eq_sub_of_hasDeltaDerivAt ha hs has hz_cont hint_rd hz_deriv
  rw [signedDeltaIntegral_self, sub_zero] at hz_eq
  have hz_le :
      𝕋.signedDeltaIntegral a s
          (fun u ↦ h' u * (y u + 𝕋.signedDeltaIntegral a u (fun τ ↦ g' τ * y τ))) ≤
      𝕋.deltaIntegral a s (fun u ↦ f s * (h' u * 𝕋.timeScaleExp p u a)) := by
    rw [hz_eq]
    exact deltaIntegral_mono (hint_rd.integrableOn_deltaMeasure_Ico ha hs)
      (hrhs_rd.integrableOn_deltaMeasure_Ico ha hs) fun t ht ↦
        (hbound t ht).trans_eq (by dsimp [h', g', p]; ring)
  have hcongr_rhs :
      𝕋.deltaIntegral a s (fun u ↦ h' u * 𝕋.timeScaleExp p u a) =
        𝕋.deltaIntegral a s (fun u ↦ h u * 𝕋.timeScaleExp (fun τ ↦ h τ + g τ) u a) := by
    rw [deltaIntegral_def, deltaIntegral_def]
    refine setIntegral_congr_fun (𝕋.measurableSet_Ico a s) fun u hu ↦ ?_
    have hau : a ≤ u := (mem_Ico.mp hu).1
    have hcongr_exp :
        𝕋.timeScaleExp p u a = 𝕋.timeScaleExp (fun τ ↦ h τ + g τ) u a := by
      refine timeScaleExp_congr_Ico fun τ hτ ↦ ?_
      rw [min_eq_left hau, max_eq_right hau] at hτ
      have hτ_Ico : τ ∈ 𝕋.Ico a s :=
        mem_Ico.mpr ⟨(mem_Ico.mp hτ).1, (mem_Ico.mp hτ).2.1.trans (mem_Ico.mp hu).2.1,
          (mem_Ico.mp hτ).2.2⟩
      dsimp [p, h', g']
      rw [max_eq_left (hh_nn τ hτ_Ico), max_eq_left (hg_nn τ hτ_Ico)]
    dsimp [h']
    rw [max_eq_left (hh_nn u hu), hcongr_exp]
  rw [deltaIntegral_def, integral_const_mul, ← deltaIntegral_def, hcongr_rhs] at hz_le
  linarith

private lemma one_add_deltaIntegral_mul_timeScaleExp_le {𝕋 : TimeScale} {g h : ℝ → ℝ} {a s : ℝ}
    (ha : a ∈ 𝕋) (hs : s ∈ 𝕋) (has : a ≤ s)
    (hg : 𝕋.IsRdContinuous g) (hh : 𝕋.IsRdContinuous h)
    (hg_nn : ∀ t ∈ 𝕋.Ico a s, 0 ≤ g t) (hh_nn : ∀ t ∈ 𝕋.Ico a s, 0 ≤ h t) :
    1 + 𝕋.deltaIntegral a s (fun u ↦ h u * 𝕋.timeScaleExp (fun τ ↦ h τ + g τ) u a) ≤
      𝕋.timeScaleExp (fun τ ↦ h τ + g τ) s a := by
  let h' : ℝ → ℝ := fun τ ↦ max (h τ) 0
  let g' : ℝ → ℝ := fun τ ↦ max (g τ) 0
  let p : ℝ → ℝ := fun τ ↦ h' τ + g' τ
  have hh'_rd : 𝕋.IsRdContinuous h' := hh.comp_continuous (continuous_id.max continuous_const)
  have hg'_rd : 𝕋.IsRdContinuous g' := hg.comp_continuous (continuous_id.max continuous_const)
  have hp_pos : 𝕋.IsPosRegressive p :=
    isPosRegressive_of_nonneg (hh'_rd.add hg'_rd) fun τ _ ↦
      add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hexp_rd : 𝕋.IsRdContinuous (fun u ↦ 𝕋.timeScaleExp p u a) :=
    isRdContinuous_timeScaleExp_of_isRdContinuous hp_pos.1 ha
  have hcongr1 :
      𝕋.deltaIntegral a s (fun u ↦ h u * 𝕋.timeScaleExp (fun τ ↦ h τ + g τ) u a) =
        𝕋.deltaIntegral a s (fun u ↦ h' u * 𝕋.timeScaleExp p u a) := by
    rw [deltaIntegral_def, deltaIntegral_def]
    refine setIntegral_congr_fun (𝕋.measurableSet_Ico a s) fun u hu ↦ ?_
    have hau : a ≤ u := (mem_Ico.mp hu).1
    have hcexp : 𝕋.timeScaleExp (fun τ ↦ h τ + g τ) u a = 𝕋.timeScaleExp p u a := by
      refine timeScaleExp_congr_Ico fun τ hτ ↦ ?_
      rw [min_eq_left hau, max_eq_right hau] at hτ
      have hτ_Ico : τ ∈ 𝕋.Ico a s :=
        mem_Ico.mpr ⟨(mem_Ico.mp hτ).1, (mem_Ico.mp hτ).2.1.trans (mem_Ico.mp hu).2.1,
          (mem_Ico.mp hτ).2.2⟩
      dsimp [p, h', g']
      rw [max_eq_left (hh_nn τ hτ_Ico), max_eq_left (hg_nn τ hτ_Ico)]
    dsimp [h']
    rw [max_eq_left (hh_nn u hu), hcexp]
  have hmono :
      𝕋.deltaIntegral a s (fun u ↦ h' u * 𝕋.timeScaleExp p u a) ≤
        𝕋.deltaIntegral a s (fun u ↦ p u * 𝕋.timeScaleExp p u a) :=
    deltaIntegral_mono ((hh'_rd.mul hexp_rd).integrableOn_deltaMeasure_Ico ha hs)
      ((hp_pos.1.mul hexp_rd).integrableOn_deltaMeasure_Ico ha hs) fun u hu ↦ by
        have hexp_pos : 0 < 𝕋.timeScaleExp p u a :=
          timeScaleExp_pos_of_isPosRegressive hp_pos (mem_Ico.mp hu).2.2 ha
        exact mul_le_mul_of_nonneg_right (by dsimp [p]; linarith [le_max_right (g u) 0])
          hexp_pos.le
  have hftc :
      𝕋.timeScaleExp p s a - 𝕋.timeScaleExp p a a =
        𝕋.deltaIntegral a s (fun u ↦ p u * 𝕋.timeScaleExp p u a) :=
    deltaIntegral_eq_sub_of_hasDeltaDerivAt ha hs has
      (continuousOn_timeScaleExp_left hp_pos.1 ha) (hp_pos.1.mul hexp_rd) fun u hu ↦
        hasDeltaDerivAt_timeScaleExp hp_pos.isRegressive ha (mem_Ico.mp hu).2.2
          ⟨s, hs, (mem_Ico.mp hu).2.1⟩
  rw [timeScaleExp_self] at hftc
  have hcexp_s : 𝕋.timeScaleExp p s a = 𝕋.timeScaleExp (fun τ ↦ h τ + g τ) s a := by
    refine timeScaleExp_congr_Ico fun τ hτ ↦ ?_
    rw [min_eq_left has, max_eq_right has] at hτ
    dsimp [p, h', g']
    rw [max_eq_left (hh_nn τ hτ), max_eq_left (hg_nn τ hτ)]
  linarith

/-- **Time-scale iterated Gronwall inequality, exponential form**
(Wong–Yeh–Hong 2006, Theorem 2.1(b)): under the hypotheses of `TimeScale.gronwall_timeScale`,
`y s ≤ f s * 𝕋.timeScaleExp (fun τ ↦ h τ + g τ) s a`. -/
theorem gronwall_timeScale_exp {𝕋 : TimeScale} {y f g h : ℝ → ℝ} {a s : ℝ}
    (ha : a ∈ 𝕋) (hs : s ∈ 𝕋) (has : a ≤ s)
    (hy : 𝕋.IsRdContinuous y) (hg : 𝕋.IsRdContinuous g) (hh : 𝕋.IsRdContinuous h)
    (hy_nn : ∀ t ∈ 𝕋.Icc a s, 0 ≤ y t)
    (hf_nn : ∀ t ∈ 𝕋.Icc a s, 0 ≤ f t)
    (hf_mono : ∀ ⦃t₁ t₂⦄, t₁ ∈ 𝕋.Icc a s → t₂ ∈ 𝕋.Icc a s → t₁ ≤ t₂ → f t₁ ≤ f t₂)
    (hg_nn : ∀ t ∈ 𝕋.Ico a s, 0 ≤ g t)
    (hh_nn : ∀ t ∈ 𝕋.Ico a s, 0 ≤ h t)
    (hineq : ∀ t ∈ 𝕋.Icc a s,
      y t ≤ f t + 𝕋.deltaIntegral a t
        (fun u ↦ h u * (y u + 𝕋.deltaIntegral a u (fun τ ↦ g τ * y τ)))) :
    y s ≤ f s * 𝕋.timeScaleExp (fun τ ↦ h τ + g τ) s a := by
  have h1 := gronwall_timeScale ha hs has hy hg hh hy_nn hf_nn hf_mono hg_nn hh_nn hineq
  have h2 := one_add_deltaIntegral_mul_timeScaleExp_le ha hs has hg hh hg_nn hh_nn
  have hfs_nn : 0 ≤ f s := hf_nn s (mem_Icc.mpr ⟨has, le_rfl, hs⟩)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hfs_nn)

/-- **Zero-forcing corollary of the time-scale Gronwall inequality**: under the hypotheses of
`TimeScale.gronwall_timeScale`, if `f s = 0`, then `y t = 0` for every `t ∈ 𝕋.Icc a s`. -/
theorem gronwall_timeScale_eq_zero {𝕋 : TimeScale} {y f g h : ℝ → ℝ} {a s : ℝ}
    (ha : a ∈ 𝕋) (hs : s ∈ 𝕋) (has : a ≤ s)
    (hy : 𝕋.IsRdContinuous y) (hg : 𝕋.IsRdContinuous g) (hh : 𝕋.IsRdContinuous h)
    (hy_nn : ∀ t ∈ 𝕋.Icc a s, 0 ≤ y t)
    (hf_nn : ∀ t ∈ 𝕋.Icc a s, 0 ≤ f t)
    (hf_mono : ∀ ⦃t₁ t₂⦄, t₁ ∈ 𝕋.Icc a s → t₂ ∈ 𝕋.Icc a s → t₁ ≤ t₂ → f t₁ ≤ f t₂)
    (hg_nn : ∀ t ∈ 𝕋.Ico a s, 0 ≤ g t)
    (hh_nn : ∀ t ∈ 𝕋.Ico a s, 0 ≤ h t)
    (hineq : ∀ t ∈ 𝕋.Icc a s,
      y t ≤ f t + 𝕋.deltaIntegral a t
        (fun u ↦ h u * (y u + 𝕋.deltaIntegral a u (fun τ ↦ g τ * y τ))))
    (hfs : f s = 0) :
    ∀ t ∈ 𝕋.Icc a s, y t = 0 := by
  intro t ht
  have hat : a ≤ t := (mem_Icc.mp ht).1
  have hts : t ≤ s := (mem_Icc.mp ht).2.1
  have htm : t ∈ 𝕋 := (mem_Icc.mp ht).2.2
  have hsub_Icc : ∀ u ∈ 𝕋.Icc a t, u ∈ 𝕋.Icc a s := fun u hu ↦
    mem_Icc.mpr ⟨(mem_Icc.mp hu).1, (mem_Icc.mp hu).2.1.trans hts, (mem_Icc.mp hu).2.2⟩
  have hsub_Ico : ∀ u ∈ 𝕋.Ico a t, u ∈ 𝕋.Ico a s := fun u hu ↦
    mem_Ico.mpr ⟨(mem_Ico.mp hu).1, (mem_Ico.mp hu).2.1.trans_le hts, (mem_Ico.mp hu).2.2⟩
  have hbound := gronwall_timeScale_exp ha htm hat hy hg hh
    (fun u hu ↦ hy_nn u (hsub_Icc u hu))
    (fun u hu ↦ hf_nn u (hsub_Icc u hu))
    (fun u₁ u₂ hu₁ hu₂ h12 ↦ hf_mono (hsub_Icc u₁ hu₁) (hsub_Icc u₂ hu₂) h12)
    (fun u hu ↦ hg_nn u (hsub_Ico u hu))
    (fun u hu ↦ hh_nn u (hsub_Ico u hu))
    (fun u hu ↦ hineq u (hsub_Icc u hu))
  have hft_le : f t ≤ f s := hf_mono ht (mem_Icc.mpr ⟨has, le_rfl, hs⟩) hts
  have hft0 : f t = 0 := le_antisymm (hft_le.trans_eq hfs) (hf_nn t ht)
  rw [hft0, zero_mul] at hbound
  exact le_antisymm hbound (hy_nn t ht)

/-- **Linear time-scale Bellman–Gronwall inequality** (`g = 0` case): if `y` is `rd`-continuous and
nonnegative on `𝕋.Icc a s`, `f` is nonnegative and nondecreasing on `𝕋.Icc a s`, `h` is
`rd`-continuous and nonnegative on `𝕋.Ico a s`, and
`y t ≤ f t + 𝕋.deltaIntegral a t (fun u ↦ h u * y u)` for all `t ∈ 𝕋.Icc a s`, then
`y s ≤ f s * 𝕋.timeScaleExp h s a`. -/
theorem gronwall_timeScale_linear {𝕋 : TimeScale} {y f h : ℝ → ℝ} {a s : ℝ}
    (ha : a ∈ 𝕋) (hs : s ∈ 𝕋) (has : a ≤ s)
    (hy : 𝕋.IsRdContinuous y) (hh : 𝕋.IsRdContinuous h)
    (hy_nn : ∀ t ∈ 𝕋.Icc a s, 0 ≤ y t)
    (hf_nn : ∀ t ∈ 𝕋.Icc a s, 0 ≤ f t)
    (hf_mono : ∀ ⦃t₁ t₂⦄, t₁ ∈ 𝕋.Icc a s → t₂ ∈ 𝕋.Icc a s → t₁ ≤ t₂ → f t₁ ≤ f t₂)
    (hh_nn : ∀ t ∈ 𝕋.Ico a s, 0 ≤ h t)
    (hineq : ∀ t ∈ 𝕋.Icc a s,
      y t ≤ f t + 𝕋.deltaIntegral a t (fun u ↦ h u * y u)) :
    y s ≤ f s * 𝕋.timeScaleExp h s a := by
  have hineq' : ∀ t ∈ 𝕋.Icc a s,
      y t ≤ f t + 𝕋.deltaIntegral a t
        (fun u ↦ h u * (y u + 𝕋.deltaIntegral a u (fun τ ↦ (0 : ℝ) * y τ))) := fun t ht ↦ by
    simpa [deltaIntegral_def] using hineq t ht
  have hexp := gronwall_timeScale_exp ha hs has hy (isRdContinuous_const 𝕋 0) hh
    hy_nn hf_nn hf_mono (fun _ _ ↦ le_rfl) hh_nn hineq'
  simpa using hexp

end Gronwall

/-! ### Sharpness and Hypothesis-Necessity Witnesses -/

section Witnesses

/-- On `TimeScale.real`, taking `a = 0, s = 1, f = 1, h = 1, g = 1, y t = exp t` gives a
genuine witness where `gronwall_timeScale`'s iterated bound `(1 + exp 2) / 2` is strictly smaller
than `gronwall_timeScale_exp`'s bound `exp 2`. -/
theorem exists_gronwall_strict_improvement_real :
    ∃ (y f g h : ℝ → ℝ) (a s : ℝ),
      a ∈ TimeScale.real ∧ s ∈ TimeScale.real ∧ a ≤ s ∧
      TimeScale.real.IsRdContinuous y ∧ TimeScale.real.IsRdContinuous f ∧
      TimeScale.real.IsRdContinuous g ∧ TimeScale.real.IsRdContinuous h ∧
      (∀ t ∈ TimeScale.real.Icc a s, 0 ≤ y t) ∧
      (∀ t ∈ TimeScale.real.Icc a s, 0 ≤ f t) ∧
      (∀ ⦃t₁ t₂⦄, t₁ ∈ TimeScale.real.Icc a s → t₂ ∈ TimeScale.real.Icc a s →
        t₁ ≤ t₂ → f t₁ ≤ f t₂) ∧
      (∀ t ∈ TimeScale.real.Ico a s, 0 ≤ g t) ∧
      (∀ t ∈ TimeScale.real.Ico a s, 0 ≤ h t) ∧
      (∀ t ∈ TimeScale.real.Icc a s,
        y t ≤ f t + TimeScale.real.deltaIntegral a t
          (fun u ↦ h u * (y u + TimeScale.real.deltaIntegral a u (fun τ ↦ g τ * y τ)))) ∧
      f s * (1 + TimeScale.real.deltaIntegral a s
        (fun u ↦ h u * TimeScale.real.timeScaleExp (fun τ ↦ h τ + g τ) u a)) <
        f s * TimeScale.real.timeScaleExp (fun τ ↦ h τ + g τ) s a := by
  refine ⟨Real.exp, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, 0, 1,
    mem_real 0, mem_real 1, zero_le_one,
    continuousOn_isRdContinuous Real.continuous_exp.continuousOn,
    isRdContinuous_const TimeScale.real 1,
    isRdContinuous_const TimeScale.real 1,
    isRdContinuous_const TimeScale.real 1,
    fun t _ ↦ (Real.exp_pos t).le,
    fun _ _ ↦ zero_le_one,
    fun _ _ _ _ _ ↦ le_rfl,
    fun _ _ ↦ zero_le_one,
    fun _ _ ↦ zero_le_one,
    fun t ht ↦ ?_,
    ?_⟩
  · have ht0 : 0 ≤ t := (mem_Icc.mp ht).1
    have hIco : ∀ {lo hi : ℝ}, TimeScale.real.Ico lo hi = Set.Ico lo hi := fun {lo hi} ↦ by
      rw [Ico_def, coe_real, Set.inter_univ]
    have hinner : ∀ u : ℝ, 0 ≤ u →
        TimeScale.real.deltaIntegral 0 u (fun τ ↦ 1 * Real.exp τ) = Real.exp u - 1 :=
      fun u hu ↦ by
        rw [deltaIntegral_def, deltaMeasure_real, hIco,
          MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu]
        simp [integral_exp]
    have houter :
        TimeScale.real.deltaIntegral 0 t
            (fun u ↦ 1 * (Real.exp u + TimeScale.real.deltaIntegral 0 u (fun τ ↦ 1 * Real.exp τ))) =
          2 * Real.exp t - t - 2 := by
      rw [deltaIntegral_def, deltaMeasure_real, hIco]
      have hcongr : Set.EqOn
          (fun u ↦ 1 * (Real.exp u + TimeScale.real.deltaIntegral 0 u (fun τ ↦ 1 * Real.exp τ)))
          (fun u ↦ 2 * Real.exp u - 1) (Set.Ico 0 t) := fun u hu ↦ by
        dsimp only
        rw [hinner u hu.1]
        ring
      rw [setIntegral_congr_fun _root_.measurableSet_Ico hcongr,
        MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht0,
        intervalIntegral.integral_sub (f := fun u : ℝ ↦ 2 * Real.exp u) (g := fun _ : ℝ ↦ (1 : ℝ))
          ((continuous_const.mul Real.continuous_exp).intervalIntegrable 0 t)
          (intervalIntegrable_const),
        intervalIntegral.integral_const_mul, integral_exp, intervalIntegral.integral_const]
      simp only [Real.exp_zero, sub_zero, smul_eq_mul, mul_one]
      ring
    rw [houter]
    linarith [Real.add_one_le_exp t]
  · have hIco : TimeScale.real.Ico 0 1 = Set.Ico 0 1 := by
      rw [Ico_def, coe_real, Set.inter_univ]
    have hexp_eq : ∀ u : ℝ,
        1 * TimeScale.real.timeScaleExp (fun _ : ℝ ↦ (1 : ℝ) + 1) u 0 = Real.exp (2 * u) :=
      fun u ↦ by
        rw [one_mul, show (fun _ : ℝ ↦ (1 : ℝ) + 1) = (fun _ : ℝ ↦ (2 : ℝ)) from by ext; ring,
          timeScaleExp_real_const]
        ring_nf
    have hint_exp :
        TimeScale.real.deltaIntegral 0 1
            (fun u ↦ 1 * TimeScale.real.timeScaleExp (fun _ : ℝ ↦ (1 : ℝ) + 1) u 0) =
          (Real.exp 2 - 1) / 2 := by
      rw [deltaIntegral_def, deltaMeasure_real, hIco]
      have hcongr : Set.EqOn
          (fun u ↦ 1 * TimeScale.real.timeScaleExp (fun _ : ℝ ↦ (1 : ℝ) + 1) u 0)
          (fun u ↦ Real.exp (2 * u)) (Set.Ico 0 1) := fun u _ ↦ hexp_eq u
      rw [setIntegral_congr_fun _root_.measurableSet_Ico hcongr,
        MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      have hid : (fun u : ℝ ↦ Real.exp (2 * u)) =
          fun u ↦ (1 / 2 : ℝ) * (2 * Real.exp (2 * u)) := by
        ext u; ring
      rw [hid, intervalIntegral.integral_const_mul]
      have hderiv : ∀ u ∈ Set.uIcc 0 1,
          HasDerivAt (fun x : ℝ ↦ Real.exp (2 * x)) (2 * Real.exp (2 * u)) u := fun u _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ (2 : ℝ) * x) 2 u := by
          simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
        simpa [mul_comm] using h1.exp
      have hint1 : IntervalIntegrable (fun u : ℝ ↦ 2 * Real.exp (2 * u)) volume 0 1 :=
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable 0 1)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint1]
      simp only [mul_one, mul_zero, Real.exp_zero]
      ring
    rw [hint_exp, show (fun _ : ℝ ↦ (1 : ℝ) + 1) = (fun _ : ℝ ↦ (2 : ℝ)) from by ext; ring,
      timeScaleExp_real_const]
    simp only [sub_zero, mul_one, one_mul]
    have hexp2 : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith

private lemma int_isRdContinuous_gronwall {Y : Type*} [TopologicalSpace Y] (f : ℝ → Y) :
    TimeScale.int.IsRdContinuous f := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rcases mem_int_iff.mp ht.1 with ⟨k, rfl⟩
    have hsig := ht.2.2
    rw [int_sigma] at hsig
    linarith
  · rcases mem_int_iff.mp ht.1 with ⟨k, rfl⟩
    have hrho := ht.2.2
    rw [int_rho] at hrho
    linarith

/-- On `TimeScale.int`, taking `a = 0, s = 1, f = 1, g = 0, h = -1/2` (which is positively
regressive since `1 + 1 * (-1/2) = 1/2 > 0`) and `y t = if t ≤ 0 then 0 else 3/4` satisfies all
hypotheses of `gronwall_timeScale` except `h ≥ 0`, yet both Gronwall bounds fail. -/
theorem exists_gronwall_counterexample_neg_weight_int :
    ∃ (y f g h : ℝ → ℝ) (a s : ℝ),
      a ∈ TimeScale.int ∧ s ∈ TimeScale.int ∧ a ≤ s ∧
      TimeScale.int.IsRdContinuous y ∧ TimeScale.int.IsRdContinuous f ∧
      TimeScale.int.IsRdContinuous g ∧ TimeScale.int.IsPosRegressive h ∧
      (∀ t ∈ TimeScale.int.Icc a s, 0 ≤ y t) ∧
      (∀ t ∈ TimeScale.int.Icc a s, 0 ≤ f t) ∧
      (∀ ⦃t₁ t₂⦄, t₁ ∈ TimeScale.int.Icc a s → t₂ ∈ TimeScale.int.Icc a s →
        t₁ ≤ t₂ → f t₁ ≤ f t₂) ∧
      (∀ t ∈ TimeScale.int.Ico a s, 0 ≤ g t) ∧
      (∀ t ∈ TimeScale.int.Icc a s,
        y t ≤ f t + TimeScale.int.deltaIntegral a t
          (fun u ↦ h u * (y u + TimeScale.int.deltaIntegral a u (fun τ ↦ g τ * y τ)))) ∧
      f s * (1 + TimeScale.int.deltaIntegral a s
        (fun u ↦ h u * TimeScale.int.timeScaleExp (fun τ ↦ h τ + g τ) u a)) < y s ∧
      f s * TimeScale.int.timeScaleExp (fun τ ↦ h τ + g τ) s a < y s := by
  let y : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else 3 / 4
  let f : ℝ → ℝ := fun _ ↦ 1
  let g : ℝ → ℝ := fun _ ↦ 0
  let h : ℝ → ℝ := fun _ ↦ -(1 / 2)
  have hh_pos : TimeScale.int.IsPosRegressive h := by
    refine ⟨int_isRdContinuous_gronwall h, fun t ht ↦ ?_⟩
    rcases mem_int_iff.mp ht.1 with ⟨k, rfl⟩
    rw [int_mu k]
    norm_num [h]
  have hzero_int : TimeScale.int.deltaIntegral (0 : ℝ) (0 : ℝ) (fun _ ↦ (0 : ℝ)) = 0 := by
    rw [show (0 : ℝ) = ((0 : ℤ) : ℝ) from Int.cast_zero.symm, deltaIntegral_int_eq]
    simp
  refine ⟨y, f, g, h, 0, 1,
    (by simpa using intCast_mem_int 0), (by simpa using intCast_mem_int 1), zero_le_one,
    int_isRdContinuous_gronwall y, int_isRdContinuous_gronwall f,
    int_isRdContinuous_gronwall g, hh_pos,
    fun t _ ↦ by dsimp [y]; split_ifs <;> norm_num,
    fun _ _ ↦ zero_le_one,
    fun _ _ _ _ _ ↦ le_rfl,
    fun _ _ ↦ le_rfl,
    fun t ht ↦ ?_,
    ?_,
    ?_⟩
  · have hmem := mem_Icc.mp ht
    rcases mem_int_iff.mp hmem.2.2 with ⟨k, rfl⟩
    have hk_bounds : k = 0 ∨ k = 1 := by
      have h0 : (0 : ℤ) ≤ k := by exact_mod_cast hmem.1
      have h1 : k ≤ (1 : ℤ) := by exact_mod_cast hmem.2.1
      omega
    rcases hk_bounds with rfl | rfl
    · simp only [Int.cast_zero]
      rw [show (0 : ℝ) = ((0 : ℤ) : ℝ) from Int.cast_zero.symm, deltaIntegral_int_eq]
      simp [y, f]
    · simp only [Int.cast_one]
      rw [show (0 : ℝ) = ((0 : ℤ) : ℝ) from Int.cast_zero.symm,
        show (1 : ℝ) = ((1 : ℤ) : ℝ) from Int.cast_one.symm, deltaIntegral_int_eq]
      have hIco : Finset.Ico (0 : ℤ) 1 = {0} := by decide
      rw [hIco, Finset.sum_singleton]
      simp [Int.cast_zero, y, f, h, g, hzero_int]
      norm_num
  · rw [show (0 : ℝ) = ((0 : ℤ) : ℝ) from Int.cast_zero.symm,
      show (1 : ℝ) = ((1 : ℤ) : ℝ) from Int.cast_one.symm, deltaIntegral_int_eq]
    have hIco : Finset.Ico (0 : ℤ) 1 = {0} := by decide
    rw [hIco, Finset.sum_singleton]
    simp only [Int.cast_zero, timeScaleExp_self, mul_one, y, f, h]
    norm_num
  · have hsum : (fun τ : ℝ ↦ h τ + g τ) = (fun _ : ℝ ↦ -(1 / 2 : ℝ)) := by ext; simp [h, g]
    rw [hsum, show (0 : ℝ) = ((0 : ℤ) : ℝ) from Int.cast_zero.symm,
      show (1 : ℝ) = ((1 : ℤ) : ℝ) from Int.cast_one.symm,
      timeScaleExp_int_const (by norm_num) (zero_le_one : (0 : ℤ) ≤ 1)]
    simp only [Int.sub_zero, Int.toNat_one, pow_one, y, f]
    norm_num

end Witnesses

end TimeScale
