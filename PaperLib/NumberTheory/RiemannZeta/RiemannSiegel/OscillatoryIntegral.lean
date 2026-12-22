module

public import PaperLib.Analysis.Asymptotics.EulerMaclaurin
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Oscillatory Integral Bounds and Critical-Strip Zeta Expansions

This module develops the three analytical engines required for the unsmoothed Approximate
Functional Equation of `riemannZeta` in the critical strip `0 < s.re < 1`:

1. **First- and second-derivative van der Corput oscillatory integral bounds**:
   integration-by-parts bounds for weighted oscillatory integrals
   `∫ u in a..b, g u * Complex.exp (Complex.I * (φ u : ℂ))` with monotone nonvanishing phase
   derivative (`PaperLib.RiemannSiegel.norm_integral_mul_exp_I_le_of_monotone_deriv`) and
   excision-based second-derivative bounds
   (`PaperLib.RiemannSiegel.norm_integral_mul_exp_I_le_of_second_deriv`).
2. **Second-order Euler–Maclaurin formula for `riemannZeta`**: representation of
   `riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)` for `0 < s.re`, `s ≠ 1`, `1 ≤ N`
   via the periodic Bernoulli remainder kernel `Asymptotics.periodicBernoulli 2`
   (`PaperLib.RiemannSiegel.riemannZeta_sub_sum_Icc_eq_eulerMaclaurin_two`).
3. **Critical-strip sine-integral expansion and Mellin evaluation**: integrability and closed-form
   evaluation of `∫ u in Set.Ioi 0, (u : ℂ) ^ (-s - 1) * (Real.sin (a * u) : ℂ)` on
   `0 < s.re < 1` (`PaperLib.RiemannSiegel.integrableOn_cpow_neg_sub_one_mul_sin_Ioi`,
   `PaperLib.RiemannSiegel.integral_cpow_neg_sub_one_mul_sin_Ioi`), and the convergent
   sine-integral series for `riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)`
   (`PaperLib.RiemannSiegel.riemannZeta_sub_sum_Icc_eq_tsum_sin_integral`).

## Main results

* `PaperLib.RiemannSiegel.norm_integral_mul_exp_I_le_of_monotone_deriv`
* `PaperLib.RiemannSiegel.norm_integral_mul_exp_I_le_of_second_deriv`
* `PaperLib.RiemannSiegel.riemannZeta_sub_sum_Icc_eq_eulerMaclaurin_two`
* `PaperLib.RiemannSiegel.integrableOn_cpow_neg_sub_one_mul_sin_Ioi`
* `PaperLib.RiemannSiegel.integral_cpow_neg_sub_one_mul_sin_Ioi`
* `PaperLib.RiemannSiegel.riemannZeta_sub_sum_Icc_eq_tsum_sin_integral`

## References

* S. W. Graham and G. Kolesnik, *Van der Corput's Method of Exponential Sums*, Cambridge
  University Press, 1991, `doi:10.1017/cbo9780511661976`.
* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, Oxford University Press, 1987.
* G. H. Hardy and J. E. Littlewood, *The Approximate Functional Equation in the Theory of the
  Zeta-Function, with Applications to the Divisor-Problems of Dirichlet and Piltz*, Proceedings
  of the London Mathematical Society **s2-21** (1923), 39–74, `doi:10.1112/plms/s2-21.1.39`.
* Harold M. Edwards, *Riemann's Zeta Function*, Academic Press, 1974.
* Jan Moser, *On statistical arc length of the Riemann $Z(t)$-curve*, arXiv:1506.02395 (2015)
  (source licensed under CC BY 3.0).
-/

public section

open Complex Filter MeasureTheory Real Set Topology
open scoped Interval

namespace PaperLib.RiemannSiegel

/-! ### 1. Van der Corput First- and Second-Derivative Oscillatory Integral Bounds -/

private lemma norm_exp_I_mul_ofReal (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma intervalIntegrable_norm_deriv_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hg : ContDiffOn ℝ 1 g (Set.Icc a b)) :
    IntervalIntegrable (fun u : ℝ ↦ ‖deriv g u‖) volume a b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact IntervalIntegrable.refl
  have hcont : ContinuousOn (fun u : ℝ ↦ ‖derivWithin g (Set.Icc a b) u‖) (Set.Icc a b) :=
    (hg.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl).norm
  refine (hcont.intervalIntegrable_of_Icc hab).congr_ae ?_
  rw [Set.uIoc_of_le hab, ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with u hu
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2)]

private lemma integral_sub_le_of_nonneg {f : ℝ → ℝ} {a u v b : ℝ} (hau : a ≤ u) (huv : u ≤ v)
    (hvb : v ≤ b) (hf : IntervalIntegrable f volume a b) (hnn : ∀ x, 0 ≤ f x) :
    (∫ x in u..v, f x) ≤ ∫ x in a..b, f x := by
  have hab : a ≤ b := (hau.trans huv).trans hvb
  have h1 : IntervalIntegrable f volume a u := hf.mono_set
    (Set.uIcc_of_le hau ▸ Set.uIcc_of_le hab ▸ Set.Icc_subset_Icc_right (huv.trans hvb))
  have h2 : IntervalIntegrable f volume u v := hf.mono_set
    (Set.uIcc_of_le huv ▸ Set.uIcc_of_le hab ▸ Set.Icc_subset_Icc hau hvb)
  have h3 : IntervalIntegrable f volume v b := hf.mono_set
    (Set.uIcc_of_le hvb ▸ Set.uIcc_of_le hab ▸ Set.Icc_subset_Icc_left (hau.trans huv))
  have hn1 : 0 ≤ ∫ x in a..u, f x := intervalIntegral.integral_nonneg hau fun x _ ↦ hnn x
  have hn3 : 0 ≤ ∫ x in v..b, f x := intervalIntegral.integral_nonneg hvb fun x _ ↦ hnn x
  have hs := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hs2 := intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3
  linarith

private lemma interior_contDiffAt_deriv {g : ℝ → ℂ} {a b u : ℝ} (hu : u ∈ Set.Ioo a b)
    (hg : ContDiffOn ℝ 1 g (Set.Icc a b)) :
    HasDerivAt g (deriv g u) u ∧ ContinuousAt (deriv g) u := by
  have h_at : ContDiffAt ℝ 1 g u := hg.contDiffAt (Icc_mem_nhds hu.1 hu.2)
  have h_cont : ContinuousAt (deriv g) u := by
    rw [show deriv g = fun x ↦ fderiv ℝ g x 1 from rfl]
    exact ((ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).continuous.continuousAt).comp
      (h_at.continuousAt_fderiv (by decide))
  exact ⟨(h_at.differentiableAt one_ne_zero).hasDerivAt, h_cont⟩

private lemma interior_contDiffAt_second_deriv {φ : ℝ → ℝ} {a b u : ℝ} (hu : u ∈ Set.Ioo a b)
    (hφ : ContDiffOn ℝ 2 φ (Set.Icc a b)) :
    HasDerivAt φ (deriv φ u) u ∧ HasDerivAt (deriv φ) (iteratedDeriv 2 φ u) u ∧
      ContinuousAt (iteratedDeriv 2 φ) u := by
  have h_at : ContDiffAt ℝ 2 φ u := hφ.contDiffAt (Icc_mem_nhds hu.1 hu.2)
  have h_oo : ContDiffOn ℝ 2 φ (Set.Ioo a b) := hφ.mono Set.Ioo_subset_Icc_self
  have h_dw := h_oo.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num)
    isOpen_Ioo.uniqueDiffOn
  have h_eq1 : Set.EqOn (iteratedDerivWithin 1 φ (Set.Ioo a b)) (deriv φ) (Set.Ioo a b) :=
    fun x hx ↦ by rw [iteratedDerivWithin_of_isOpen isOpen_Ioo hx, iteratedDeriv_one]
  have h_diff2 : DifferentiableAt ℝ (deriv φ) u :=
    ((h_dw u hu).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hu))
        fun x hx ↦ (h_eq1 hx).symm)
      (h_eq1 hu).symm).differentiableAt (isOpen_Ioo.mem_nhds hu)
  have h_deriv2 : HasDerivAt (deriv φ) (iteratedDeriv 2 φ u) u := by
    rw [show iteratedDeriv 2 φ u = deriv (iteratedDeriv 1 φ) u from
      congrFun (iteratedDeriv_succ (n := 1)) u, iteratedDeriv_one]
    exact h_diff2.hasDerivAt
  have h_cw := h_oo.continuousOn_iteratedDerivWithin (m := 2) le_rfl isOpen_Ioo.uniqueDiffOn u hu
  have h_eq2 : Set.EqOn (iteratedDerivWithin 2 φ (Set.Ioo a b)) (iteratedDeriv 2 φ) (Set.Ioo a b) :=
    iteratedDerivWithin_of_isOpen isOpen_Ioo
  exact ⟨(h_at.differentiableAt (by decide)).hasDerivAt, h_deriv2,
    (h_cw.congr (fun x hx ↦ (h_eq2 hx).symm) (h_eq2 hu).symm).continuousAt
      (isOpen_Ioo.mem_nhds hu)⟩

private lemma const_sign_of_continuousOn_ne_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hne : ∀ x ∈ Set.Icc a b, f x ≠ 0) :
    (∀ x ∈ Set.Icc a b, 0 < f x) ∨ (∀ x ∈ Set.Icc a b, f x < 0) := by
  rcases lt_or_gt_of_ne (hne a ⟨le_rfl, hab⟩) with ha | ha
  · right; intro x hx
    rcases lt_or_gt_of_ne (hne x hx) with hx' | hx'
    · exact hx'
    · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hx.1 (hf.mono (Set.Icc_subset_Icc_right hx.2))
        (⟨ha.le, hx'.le⟩ : (0 : ℝ) ∈ Set.Icc (f a) (f x))
      exact (hne c ⟨hc.1, hc.2.trans hx.2⟩ hc0).elim
  · left; intro x hx
    rcases lt_or_gt_of_ne (hne x hx) with hx' | hx'
    · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hx.1 (hf.mono (Set.Icc_subset_Icc_right hx.2))
        (⟨hx'.le, ha.le⟩ : (0 : ℝ) ∈ Set.Icc (f x) (f a))
      exact (hne c ⟨hc.1, hc.2.trans hx.2⟩ hc0).elim
    · exact hx'

private lemma integral_congr_Ioo_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) {f g : ℝ → E} (h : ∀ x ∈ Set.Ioo a b, f x = g x) :
    ∫ x in a..b, f x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioo h

private lemma norm_integral_le_of_interior_bound {f : ℝ → ℂ} {a b B : ℝ} (hab : a < b)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (h_int : ∀ a' b' : ℝ, a < a' → a' ≤ b' → b' < b → ‖∫ u in a'..b', f u‖ ≤ B) :
    ‖∫ u in a..b, f u‖ ≤ B := by
  have hf_int : IntervalIntegrable f volume a b := hf_cont.intervalIntegrable_of_Icc hab.le
  let a_seq : ℕ → ℝ := fun n ↦ a + (b - a) / ((n : ℝ) + 3)
  let b_seq : ℕ → ℝ := fun n ↦ b - (b - a) / ((n : ℝ) + 3)
  have hdiv0 : Tendsto (fun n : ℕ ↦ (b - a) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hprim : ContinuousOn (fun x : ℝ ↦ ∫ u in a..x, f u) (Set.Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hf_int
      (by rw [Set.uIcc_of_le hab.le]; exact ⟨le_rfl, hab.le⟩)
    rwa [Set.uIcc_of_le hab.le] at h
  have hstep : ∀ n : ℕ, a < a_seq n ∧ a_seq n ≤ b_seq n ∧ b_seq n < b := fun n ↦ by
    have hε : 0 < (b - a) / ((n : ℝ) + 3) := div_pos (sub_pos.mpr hab) (by positivity)
    have h2ε : 2 * ((b - a) / ((n : ℝ) + 3)) < b - a := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 3)]
      nlinarith [sub_pos.mpr hab]
    exact ⟨by dsimp [a_seq]; linarith, by dsimp [a_seq, b_seq]; linarith,
      by dsimp [b_seq]; linarith⟩
  have h_diff_tend : Tendsto (fun n : ℕ ↦ ∫ u in a_seq n..b_seq n, f u) atTop
      (𝓝 (∫ u in a..b, f u)) := by
    have h_eq : ∀ n : ℕ, ∫ u in a_seq n..b_seq n, f u =
        (∫ u in a..b_seq n, f u) - (∫ u in a..a_seq n, f u) := fun n ↦ by
      obtain ⟨ha_lt, hab_n, hb_lt⟩ := hstep n
      have hi1 : IntervalIntegrable f volume a (a_seq n) := hf_int.mono_set
        (Set.uIcc_of_le ha_lt.le ▸ Set.uIcc_of_le hab.le ▸
          Set.Icc_subset_Icc_right (hab_n.trans hb_lt.le))
      have hi2 : IntervalIntegrable f volume (a_seq n) (b_seq n) := hf_int.mono_set
        (Set.uIcc_of_le hab_n ▸ Set.uIcc_of_le hab.le ▸ Set.Icc_subset_Icc ha_lt.le hb_lt.le)
      exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals hi1 hi2)
    simp_rw [h_eq]
    have ht_a := (hprim a ⟨le_rfl, hab.le⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [a_seq] using tendsto_const_nhds.add hdiv0, Filter.Eventually.of_forall fun n ↦
        ⟨(hstep n).1.le, (hstep n).2.1.trans (hstep n).2.2.le⟩⟩)
    have ht_b := (hprim b ⟨hab.le, le_rfl⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [b_seq] using tendsto_const_nhds.sub hdiv0, Filter.Eventually.of_forall fun n ↦
        ⟨(hstep n).1.le.trans (hstep n).2.1, (hstep n).2.2.le⟩⟩)
    simpa only [Function.comp_apply, intervalIntegral.integral_same, sub_zero] using ht_b.sub ht_a
  exact le_of_tendsto h_diff_tend.norm
    (Filter.Eventually.of_forall fun n ↦ h_int _ _ (hstep n).1 (hstep n).2.1 (hstep n).2.2)

private lemma integral_abs_deriv_div_sq_le {φ' φ'' : ℝ → ℝ} {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hφ' : ∀ u ∈ Set.Icc a b, HasDerivAt φ' (φ'' u) u) (hφ''_cont : ContinuousOn φ'' (Set.Icc a b))
    (hφ'_mono : MonotoneOn φ' (Set.Icc a b) ∨ AntitoneOn φ' (Set.Icc a b))
    (hφ'_lb : ∀ u ∈ Set.Icc a b, δ ≤ |φ' u|) :
    ∫ u in a..b, |φ'' u| / (φ' u) ^ 2 ≤ 2 / δ := by
  have hφ'_cont : ContinuousOn φ' (Set.Icc a b) :=
    fun u hu ↦ (hφ' u hu).continuousAt.continuousWithinAt
  have hφ'_ne : ∀ u ∈ Set.Icc a b, φ' u ≠ 0 := fun u hu h0 ↦ by
    have h1 := hφ'_lb u hu; rw [h0, abs_zero] at h1; linarith
  have hφ'_sign := const_sign_of_continuousOn_ne_zero hab hφ'_cont hφ'_ne
  have hint_phi : IntervalIntegrable (fun u : ℝ ↦ φ'' u / (φ' u) ^ 2) volume a b :=
    (hφ''_cont.div (hφ'_cont.pow 2) fun u hu ↦
      pow_ne_zero 2 (hφ'_ne u hu)).intervalIntegrable_of_Icc hab
  have hftc : ∫ u in a..b, φ'' u / (φ' u) ^ 2 = (φ' a)⁻¹ - (φ' b)⁻¹ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ by
      convert ((hφ' u (Set.uIcc_of_le hab ▸ hu)).inv
        (hφ'_ne u (Set.uIcc_of_le hab ▸ hu))).neg using 1; ring) hint_phi]
    simp only [Pi.neg_apply, Pi.inv_apply]; ring
  have h_abs_eq : ∫ u in a..b, |φ'' u| / (φ' u) ^ 2 = |(φ' a)⁻¹ - (φ' b)⁻¹| := by
    rcases hφ'_mono with hinc | hdec
    · have hcongr : ∫ u in a..b, |φ'' u| / (φ' u) ^ 2 = ∫ u in a..b, φ'' u / (φ' u) ^ 2 :=
        integral_congr_Ioo_le hab fun u hu ↦ by
          have hd : derivWithin φ' (Set.Icc a b) u = φ'' u := by
            rw [derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2),
              (hφ' u (Set.Ioo_subset_Icc_self hu)).deriv]
          rw [abs_of_nonneg (hd ▸ hinc.derivWithin_nonneg)]
      rw [hcongr, hftc, abs_of_nonneg]
      have hle_ab := hinc ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
      rcases hφ'_sign with hpos | hneg
      · exact sub_nonneg.mpr ((inv_le_inv₀ (hpos b ⟨hab, le_rfl⟩)
          (hpos a ⟨le_rfl, hab⟩)).mpr hle_ab)
      · have h2 := inv_anti₀ (neg_pos.mpr (hneg b ⟨hab, le_rfl⟩)) (neg_le_neg hle_ab)
        simp only [inv_neg] at h2; linarith
    · have hcongr : ∫ u in a..b, |φ'' u| / (φ' u) ^ 2 = -(∫ u in a..b, φ'' u / (φ' u) ^ 2) := by
        rw [← intervalIntegral.integral_neg]
        exact integral_congr_Ioo_le hab fun u hu ↦ by
          have hd : derivWithin φ' (Set.Icc a b) u = φ'' u := by
            rw [derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2),
              (hφ' u (Set.Ioo_subset_Icc_self hu)).deriv]
          rw [abs_of_nonpos (hd ▸ hdec.derivWithin_nonpos), neg_div]
      rw [hcongr, hftc, abs_of_nonpos]
      have hge_ab := hdec ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
      rcases hφ'_sign with hpos | hneg
      · exact sub_nonpos.mpr ((inv_le_inv₀ (hpos a ⟨le_rfl, hab⟩)
          (hpos b ⟨hab, le_rfl⟩)).mpr hge_ab)
      · have h2 := inv_anti₀ (neg_pos.mpr (hneg a ⟨le_rfl, hab⟩)) (neg_le_neg hge_ab)
        simp only [inv_neg] at h2; linarith
  rw [h_abs_eq]
  have ha_inv : |φ' a|⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ (hφ'_lb a ⟨le_rfl, hab⟩)
  have hb_inv : |φ' b|⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ (hφ'_lb b ⟨hab, le_rfl⟩)
  calc |(φ' a)⁻¹ - (φ' b)⁻¹| ≤ |φ' a|⁻¹ + |φ' b|⁻¹ := by
        simpa only [abs_inv] using abs_sub (φ' a)⁻¹ (φ' b)⁻¹
    _ ≤ δ⁻¹ + δ⁻¹ := add_le_add ha_inv hb_inv
    _ = 2 / δ := by ring

private lemma norm_integral_mul_exp_I_le_of_hasDerivAt
    {g g' : ℝ → ℂ} {φ φ' φ'' : ℝ → ℝ} {a b M V δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hg : ∀ u ∈ Set.Icc a b, HasDerivAt g (g' u) u) (hg'_cont : ContinuousOn g' (Set.Icc a b))
    (hM : ∀ u ∈ Set.Icc a b, ‖g u‖ ≤ M) (hV : (∫ u in a..b, ‖g' u‖) ≤ V)
    (hφ : ∀ u ∈ Set.Icc a b, HasDerivAt φ (φ' u) u)
    (hφ' : ∀ u ∈ Set.Icc a b, HasDerivAt φ' (φ'' u) u)
    (hφ''_cont : ContinuousOn φ'' (Set.Icc a b))
    (hφ'_mono : MonotoneOn φ' (Set.Icc a b) ∨ AntitoneOn φ' (Set.Icc a b))
    (hφ'_lb : ∀ u ∈ Set.Icc a b, δ ≤ |φ' u|) :
    ‖∫ u in a..b, g u * Complex.exp (Complex.I * (φ u : ℂ))‖ ≤ (4 * M + 2 * V) / δ := by
  have hM_nn : 0 ≤ M := (norm_nonneg (g a)).trans (hM a ⟨le_rfl, hab⟩)
  have hV_nn : 0 ≤ V :=
    (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _).trans hV
  rcases hab.eq_or_lt with rfl | _
  · simp only [intervalIntegral.integral_same, norm_zero]; positivity
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    fun u hu ↦ (hg u hu).continuousAt.continuousWithinAt
  have hφ_cont : ContinuousOn φ (Set.Icc a b) :=
    fun u hu ↦ (hφ u hu).continuousAt.continuousWithinAt
  have hφ'_cont : ContinuousOn φ' (Set.Icc a b) :=
    fun u hu ↦ (hφ' u hu).continuousAt.continuousWithinAt
  have hφ'_ne : ∀ u ∈ Set.Icc a b, φ' u ≠ 0 := fun u hu h0 ↦ by
    have h1 := hφ'_lb u hu; rw [h0, abs_zero] at h1; linarith
  have hφ'_ne_C : ∀ u ∈ Set.Icc a b, (φ' u : ℂ) ≠ 0 :=
    fun u hu ↦ Complex.ofReal_ne_zero.mpr (hφ'_ne u hu)
  let U : ℝ → ℂ := fun u ↦ -Complex.I * (g u / (φ' u : ℂ))
  let U' : ℝ → ℂ := fun u ↦
    -Complex.I * ((g' u * (φ' u : ℂ) - g u * (φ'' u : ℂ)) / ((φ' u : ℂ) ^ 2))
  let V_fn : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * (φ u : ℂ))
  let V' : ℝ → ℂ := fun u ↦ Complex.I * (φ' u : ℂ) * Complex.exp (Complex.I * (φ u : ℂ))
  have hU'_cont : ContinuousOn U' (Set.Icc a b) :=
    continuousOn_const.mul (ContinuousOn.div
      ((hg'_cont.mul (Complex.continuous_ofReal.comp_continuousOn hφ'_cont)).sub
        (hg_cont.mul (Complex.continuous_ofReal.comp_continuousOn hφ''_cont)))
      ((Complex.continuous_ofReal.comp_continuousOn hφ'_cont).pow 2)
      fun u hu ↦ pow_ne_zero 2 (hφ'_ne_C u hu))
  have hV'_cont : ContinuousOn V' (Set.Icc a b) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφ'_cont)).mul
      (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφ_cont)))
  have hU_deriv : ∀ u ∈ Set.uIcc a b, HasDerivAt U (U' u) u := by
    rw [Set.uIcc_of_le hab]
    intro u hu
    exact ((hg u hu).fun_div ((hφ' u hu).ofReal_comp) (hφ'_ne_C u hu)).const_mul (-Complex.I)
  have hV_deriv : ∀ u ∈ Set.uIcc a b, HasDerivAt V_fn (V' u) u := by
    rw [Set.uIcc_of_le hab]
    intro u hu
    have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (φ t : ℂ)) (Complex.I * (φ' u : ℂ)) u :=
      (hφ u hu).ofReal_comp.const_mul Complex.I
    exact h1.cexp.congr_deriv (by dsimp only [V']; ring)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hU_deriv hV_deriv
    (hU'_cont.intervalIntegrable_of_Icc hab) (hV'_cont.intervalIntegrable_of_Icc hab)
  have hlhs : ∫ u in a..b, g u * Complex.exp (Complex.I * (φ u : ℂ)) = ∫ u in a..b, U u * V' u := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    have hne := hφ'_ne_C u (Set.uIcc_of_le hab ▸ hu)
    dsimp only [U, V']
    calc g u * Complex.exp (Complex.I * (φ u : ℂ))
        = (-Complex.I * Complex.I) * (g u * ((φ' u : ℂ) / (φ' u : ℂ))) *
            Complex.exp (Complex.I * (φ u : ℂ)) := by
          rw [neg_mul, Complex.I_mul_I, neg_neg, one_mul, div_self hne, mul_one]
      _ = _ := by field_simp [hne]
  have hint_abs_phi : IntervalIntegrable (fun u : ℝ ↦ |φ'' u| / (φ' u) ^ 2) volume a b :=
    ((continuous_abs.comp_continuousOn hφ''_cont).div (hφ'_cont.pow 2)
      fun u hu ↦ pow_ne_zero 2 (hφ'_ne u hu)).intervalIntegrable_of_Icc hab
  have hint_g' : IntervalIntegrable (fun u : ℝ ↦ ‖g' u‖) volume a b :=
    hg'_cont.norm.intervalIntegrable_of_Icc hab
  have hU'_norm : ∀ u ∈ Set.Icc a b,
      ‖U' u * V_fn u‖ ≤ ‖g' u‖ / δ + M * (|φ'' u| / (φ' u) ^ 2) := fun u hu ↦ by
    have hne_C := hφ'_ne_C u hu
    have hsp : U' u = -Complex.I * (g' u / (φ' u : ℂ) -
        g u * ((φ'' u : ℂ) / ((φ' u : ℂ) ^ 2))) := by
      dsimp only [U']; congr 1; field_simp [hne_C]
    rw [norm_mul, show ‖V_fn u‖ = 1 from norm_exp_I_mul_ofReal (φ u), mul_one, hsp,
      norm_mul, norm_neg, Complex.norm_I, one_mul]
    calc ‖g' u / (φ' u : ℂ) - g u * ((φ'' u : ℂ) / ((φ' u : ℂ) ^ 2))‖
        ≤ ‖g' u / (φ' u : ℂ)‖ + ‖g u * ((φ'' u : ℂ) / ((φ' u : ℂ) ^ 2))‖ := norm_sub_le _ _
      _ = ‖g' u‖ / |φ' u| + ‖g u‖ * (|φ'' u| / (φ' u) ^ 2) := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_div,
            Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            sq_abs]
      _ ≤ ‖g' u‖ / δ + M * (|φ'' u| / (φ' u) ^ 2) := by gcongr; exacts [hφ'_lb u hu, hM u hu]
  have hbd_pt : ∀ u ∈ Set.Icc a b, ‖U u * V_fn u‖ ≤ M / δ := fun u hu ↦ by
    dsimp only [U, V_fn]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div, Complex.norm_real,
      Real.norm_eq_abs, norm_exp_I_mul_ofReal, mul_one]
    exact div_le_div₀ hM_nn (hM u hu) hδ (hφ'_lb u hu)
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le hab
    (Filter.Eventually.of_forall fun u hu ↦ hU'_norm u (Set.Ioc_subset_Icc_self hu))
    ((hint_g'.div_const δ).add (hint_abs_phi.const_mul M))
  rw [intervalIntegral.integral_add (hint_g'.div_const δ) (hint_abs_phi.const_mul M),
    intervalIntegral.integral_div, intervalIntegral.integral_const_mul] at hint_norm
  have h_abs_le := integral_abs_deriv_div_sq_le hab hδ hφ' hφ''_cont hφ'_mono hφ'_lb
  rw [hlhs, hibp]
  calc ‖U b * V_fn b - U a * V_fn a - ∫ u in a..b, U' u * V_fn u‖
      ≤ ‖U b * V_fn b‖ + ‖U a * V_fn a‖ + ‖∫ u in a..b, U' u * V_fn u‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (M / δ + M / δ) + (V / δ + M * (2 / δ)) :=
        add_le_add (add_le_add (hbd_pt b ⟨hab, le_rfl⟩) (hbd_pt a ⟨le_rfl, hab⟩))
          (hint_norm.trans (add_le_add (div_le_div_of_nonneg_right hV hδ.le)
            (mul_le_mul_of_nonneg_left h_abs_le hM_nn)))
    _ = (4 * M + V) / δ := by ring
    _ ≤ (4 * M + 2 * V) / δ := by gcongr; linarith

/-- **First-derivative van der Corput oscillatory integral bound**: if `a ≤ b`, `g` is `C^1` on
`[a, b]` with `‖g u‖ ≤ M` and total variation `∫ u in a..b, ‖deriv g u‖ ≤ V`, and `φ` is `C^2` on
`[a, b]` with monotone or antitone derivative `deriv φ` satisfying `0 < δ ≤ |deriv φ u|` on
`[a, b]`, then `‖∫ u in a..b, g u * Complex.exp (Complex.I * (φ u : ℂ))‖ ≤ (4 * M + 2 * V) / δ`.
-/
theorem norm_integral_mul_exp_I_le_of_monotone_deriv
    {g : ℝ → ℂ} {φ : ℝ → ℝ} {a b M V δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hg : ContDiffOn ℝ 1 g (Set.Icc a b))
    (hM : ∀ u ∈ Set.Icc a b, ‖g u‖ ≤ M)
    (hV : (∫ u in a..b, ‖deriv g u‖) ≤ V)
    (hφ : ContDiffOn ℝ 2 φ (Set.Icc a b))
    (hφ_mono : MonotoneOn (deriv φ) (Set.Icc a b) ∨ AntitoneOn (deriv φ) (Set.Icc a b))
    (hφ_lb : ∀ u ∈ Set.Icc a b, δ ≤ |deriv φ u|) :
    ‖∫ u in a..b, g u * Complex.exp (Complex.I * (φ u : ℂ))‖ ≤ (4 * M + 2 * V) / δ := by
  have hM_nn : 0 ≤ M := (norm_nonneg (g a)).trans (hM a ⟨le_rfl, hab⟩)
  have hV_nn : 0 ≤ V :=
    (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _).trans hV
  rcases hab.eq_or_lt with rfl | hab'
  · simp only [intervalIntegral.integral_same, norm_zero]; positivity
  have hf_cont : ContinuousOn (fun u ↦ g u * Complex.exp (Complex.I * (φ u : ℂ))) (Set.Icc a b) :=
    hg.continuousOn.mul (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφ.continuousOn)))
  refine norm_integral_le_of_interior_bound hab' hf_cont fun a' b' haa' ha'b' hb'b ↦ ?_
  have hsub_oo : Set.Icc a' b' ⊆ Set.Ioo a b := fun u hu ↦
    ⟨haa'.trans_le hu.1, hu.2.trans_lt hb'b⟩
  have hsub_cc : Set.Icc a' b' ⊆ Set.Icc a b := hsub_oo.trans Set.Ioo_subset_Icc_self
  have hg_int := intervalIntegrable_norm_deriv_of_contDiffOn hab hg
  refine norm_integral_mul_exp_I_le_of_hasDerivAt ha'b' hδ
    (fun u hu ↦ (interior_contDiffAt_deriv (hsub_oo hu) hg).1)
    (fun u hu ↦ (interior_contDiffAt_deriv (hsub_oo hu) hg).2.continuousWithinAt)
    (fun u hu ↦ hM u (hsub_cc hu))
    ((integral_sub_le_of_nonneg haa'.le ha'b' hb'b.le hg_int (fun _ ↦ norm_nonneg _)).trans hV)
    (fun u hu ↦ (interior_contDiffAt_second_deriv (hsub_oo hu) hφ).1)
    (fun u hu ↦ (interior_contDiffAt_second_deriv (hsub_oo hu) hφ).2.1)
    (fun u hu ↦ (interior_contDiffAt_second_deriv (hsub_oo hu) hφ).2.2.continuousWithinAt)
    (hφ_mono.imp (fun h ↦ h.mono hsub_cc) (fun h ↦ h.mono hsub_cc))
    (fun u hu ↦ hφ_lb u (hsub_cc hu))

private lemma sub_ge_mul_sub_of_deriv_ge {f f' : ℝ → ℝ} {a b m : ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) (hge : ∀ x ∈ Set.Icc a b, m ≤ f' x)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≤ y) :
    m * (y - x) ≤ f y - f x := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  · have hcont : ContinuousOn f (Set.Icc x y) :=
      fun z hz ↦ (hf z ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩).continuousAt.continuousWithinAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont
      fun z hz ↦ hf z ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩
    have hc_Icc : c ∈ Set.Icc a b := ⟨hx.1.trans hc_mem.1.le, hc_mem.2.le.trans hy.2⟩
    have h1 : f' c * (y - x) = f y - f x := by
      rw [hc_eq]; exact div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'
    nlinarith [hge c hc_Icc]

private lemma min_abs_deriv_signs {φ' : ℝ → ℝ} {a b c : ℝ} (hc_mem : c ∈ Set.Icc a b)
    (hφ'_cont : ContinuousOn φ' (Set.Icc a b)) (hφ'_smono : StrictMonoOn φ' (Set.Icc a b))
    (hc_min : IsMinOn (abs ∘ φ') (Set.Icc a b) c) :
    (a < c → φ' c ≤ 0) ∧ (c < b → 0 ≤ φ' c) := by
  refine ⟨fun hac ↦ ?_, fun hcb ↦ ?_⟩
  · by_contra! hc_pos
    obtain ⟨δ₀, _, hδ₀⟩ := Metric.continuousWithinAt_iff.mp (hφ'_cont c hc_mem)
      (φ' c / 2) (half_pos hc_pos)
    let u := max a (c - δ₀ / 2)
    have hu_lt : u < c := max_lt hac (by linarith)
    have hu_cc : u ∈ Set.Icc a b := ⟨le_max_left _ _, hu_lt.le.trans hc_mem.2⟩
    have hdist : dist u c < δ₀ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu_lt.le), neg_sub]
      linarith [le_max_right a (c - δ₀ / 2)]
    have hu_pos : 0 < φ' u := by
      linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hδ₀ hu_cc hdist)).1]
    exact (hc_min hu_cc).not_gt
      (by rw [Function.comp_apply, Function.comp_apply, abs_of_pos hu_pos, abs_of_pos hc_pos];
          exact hφ'_smono hu_cc hc_mem hu_lt)
  · by_contra! hc_neg
    obtain ⟨δ₀, _, hδ₀⟩ := Metric.continuousWithinAt_iff.mp (hφ'_cont c hc_mem)
      (-φ' c / 2) (by linarith)
    let u := min b (c + δ₀ / 2)
    have hu_gt : c < u := lt_min hcb (by linarith)
    have hu_cc : u ∈ Set.Icc a b := ⟨hc_mem.1.trans hu_gt.le, min_le_left _ _⟩
    have hdist : dist u c < δ₀ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu_gt.le)]
      linarith [min_le_right b (c + δ₀ / 2)]
    have hu_neg : φ' u < 0 := by
      linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hδ₀ hu_cc hdist)).2]
    exact (hc_min hu_cc).not_gt
      (by rw [Function.comp_apply, Function.comp_apply, abs_of_neg hu_neg, abs_of_neg hc_neg];
          linarith [hφ'_smono hc_mem hu_cc hu_gt])

private lemma norm_integral_mul_exp_I_le_of_second_deriv_hasDerivAt_pos
    {g g' : ℝ → ℂ} {φ φ' φ'' : ℝ → ℝ} {a b M V m : ℝ} (hab : a ≤ b) (hm : 0 < m)
    (hg : ∀ u ∈ Set.Icc a b, HasDerivAt g (g' u) u) (hg'_cont : ContinuousOn g' (Set.Icc a b))
    (hM : ∀ u ∈ Set.Icc a b, ‖g u‖ ≤ M) (hV : (∫ u in a..b, ‖g' u‖) ≤ V)
    (hφ : ∀ u ∈ Set.Icc a b, HasDerivAt φ (φ' u) u)
    (hφ' : ∀ u ∈ Set.Icc a b, HasDerivAt φ' (φ'' u) u)
    (hφ''_cont : ContinuousOn φ'' (Set.Icc a b)) (hcurv : ∀ u ∈ Set.Icc a b, m ≤ φ'' u) :
    ‖∫ u in a..b, g u * Complex.exp (Complex.I * (φ u : ℂ))‖ ≤ 12 * (M + V) / Real.sqrt m := by
  have hM_nn : 0 ≤ M := (norm_nonneg (g a)).trans (hM a ⟨le_rfl, hab⟩)
  have hV_nn : 0 ≤ V :=
    (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _).trans hV
  have hsq_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    fun u hu ↦ (hg u hu).continuousAt.continuousWithinAt
  have hφ_cont : ContinuousOn φ (Set.Icc a b) :=
    fun u hu ↦ (hφ u hu).continuousAt.continuousWithinAt
  have hφ'_cont : ContinuousOn φ' (Set.Icc a b) :=
    fun u hu ↦ (hφ' u hu).continuousAt.continuousWithinAt
  have hφ'_mono : MonotoneOn φ' (Set.Icc a b) := fun x hx y hy hxy ↦ by
    linarith [sub_ge_mul_sub_of_deriv_ge hφ' hcurv hx hy hxy, mul_nonneg hm.le (sub_nonneg.mpr hxy)]
  have hφ'_smono : StrictMonoOn φ' (Set.Icc a b) := fun x hx y hy hxy ↦ by
    linarith [sub_ge_mul_sub_of_deriv_ge hφ' hcurv hx hy hxy.le, mul_pos hm (sub_pos.mpr hxy)]
  obtain ⟨c, hc_mem, hc_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr hab) (continuous_abs.comp_continuousOn hφ'_cont)
  obtain ⟨hc_np, hc_nn⟩ := min_abs_deriv_signs hc_mem hφ'_cont hφ'_smono hc_min
  let r : ℝ := 1 / Real.sqrt m
  have hmr : m * r = Real.sqrt m := by
    dsimp [r]; rw [mul_one_div, div_eq_iff hsq_pos.ne', ← sq, Real.sq_sqrt hm.le]
  let p : ℝ := max a (c - r)
  let q : ℝ := min b (c + r)
  have hap : a ≤ p := le_max_left _ _
  have hpc : p ≤ c := max_le hc_mem.1 (by dsimp [r]; linarith [one_div_pos.mpr hsq_pos])
  have hcq : c ≤ q := le_min hc_mem.2 (by dsimp [r]; linarith [one_div_pos.mpr hsq_pos])
  have hqb : q ≤ b := min_le_left _ _
  have hpq : p ≤ q := hpc.trans hcq
  have hg'_int : IntervalIntegrable (fun u : ℝ ↦ ‖g' u‖) volume a b :=
    hg'_cont.norm.intervalIntegrable_of_Icc hab
  have hleft : ‖∫ u in a..p, g u * Complex.exp (Complex.I * (φ u : ℂ))‖ ≤
      (4 * M + 2 * V) / Real.sqrt m := by
    rcases hap.eq_or_lt with h_eq | hlt
    · rw [← h_eq, intervalIntegral.integral_same, norm_zero]; positivity
    have hp_eq : p = c - r := max_eq_right (le_of_not_gt fun h ↦ by
      have h1 : p = a := max_eq_left h.le
      rw [h1] at hlt; exact hlt.false)
    have hsub_cc : Set.Icc a p ⊆ Set.Icc a b := Set.Icc_subset_Icc_right (hpc.trans hc_mem.2)
    refine norm_integral_mul_exp_I_le_of_hasDerivAt hap hsq_pos
      (fun u hu ↦ hg u (hsub_cc hu)) (hg'_cont.mono hsub_cc) (fun u hu ↦ hM u (hsub_cc hu))
      ((integral_sub_le_of_nonneg le_rfl hap (hpc.trans hc_mem.2) hg'_int
        (fun _ ↦ norm_nonneg _)).trans hV)
      (fun u hu ↦ hφ u (hsub_cc hu)) (fun u hu ↦ hφ' u (hsub_cc hu))
      (hφ''_cont.mono hsub_cc) (Or.inl (hφ'_mono.mono hsub_cc)) fun u hu ↦ ?_
    have hsub_uc := sub_ge_mul_sub_of_deriv_ge hφ' hcurv (hsub_cc hu) hc_mem (hu.2.trans hpc)
    have h0 : φ' c ≤ 0 := hc_np (hlt.trans_le hpc)
    have hmr_le : m * r ≤ m * (c - u) := mul_le_mul_of_nonneg_left (by linarith [hu.2, hp_eq]) hm.le
    exact (by linarith : Real.sqrt m ≤ -φ' u).trans (neg_le_abs (φ' u))
  have hright : ‖∫ u in q..b, g u * Complex.exp (Complex.I * (φ u : ℂ))‖ ≤
      (4 * M + 2 * V) / Real.sqrt m := by
    rcases hqb.eq_or_lt with h_eq | hlt
    · rw [h_eq, intervalIntegral.integral_same, norm_zero]; positivity
    have hq_eq : q = c + r := min_eq_right (le_of_not_gt fun h ↦ by
      have h1 : q = b := min_eq_left h.le
      rw [h1] at hlt; exact hlt.false)
    have hsub_cc : Set.Icc q b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left (hc_mem.1.trans hcq)
    refine norm_integral_mul_exp_I_le_of_hasDerivAt hqb hsq_pos
      (fun u hu ↦ hg u (hsub_cc hu)) (hg'_cont.mono hsub_cc) (fun u hu ↦ hM u (hsub_cc hu))
      ((integral_sub_le_of_nonneg (hc_mem.1.trans hcq) hqb le_rfl hg'_int
        (fun _ ↦ norm_nonneg _)).trans hV)
      (fun u hu ↦ hφ u (hsub_cc hu)) (fun u hu ↦ hφ' u (hsub_cc hu))
      (hφ''_cont.mono hsub_cc) (Or.inl (hφ'_mono.mono hsub_cc)) fun u hu ↦ ?_
    have hsub_cu := sub_ge_mul_sub_of_deriv_ge hφ' hcurv hc_mem (hsub_cc hu) (hcq.trans hu.1)
    have h0 : 0 ≤ φ' c := hc_nn (hcq.trans_lt hlt)
    have hmr_le : m * r ≤ m * (u - c) := mul_le_mul_of_nonneg_left (by linarith [hu.1, hq_eq]) hm.le
    exact (by linarith : Real.sqrt m ≤ φ' u).trans (le_abs_self (φ' u))
  have hmid : ‖∫ u in p..q, g u * Complex.exp (Complex.I * (φ u : ℂ))‖ ≤ 2 * M / Real.sqrt m := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
      (a := p) (b := q) (f := fun u ↦ g u * Complex.exp (Complex.I * (φ u : ℂ))) fun u hu ↦ by
        rw [Set.uIoc_of_le hpq] at hu; rw [norm_mul, norm_exp_I_mul_ofReal, mul_one]
        exact hM u ⟨hap.trans hu.1.le, hu.2.trans hqb⟩
    have hlen : |q - p| ≤ 2 * r := by
      rw [abs_of_nonneg (sub_nonneg.mpr hpq)]
      linarith [min_le_right b (c + r), le_max_right a (c - r)]
    calc ‖∫ u in p..q, g u * Complex.exp (Complex.I * (φ u : ℂ))‖ ≤ M * |q - p| := hbd
      _ ≤ M * (2 * r) := mul_le_mul_of_nonneg_left hlen hM_nn
      _ = 2 * M / Real.sqrt m := by dsimp [r]; ring
  let f : ℝ → ℂ := fun u ↦ g u * Complex.exp (Complex.I * (φ u : ℂ))
  have hf_cont : ContinuousOn f (Set.Icc a b) :=
    hg_cont.mul (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφ_cont)))
  have hf_int : IntervalIntegrable f volume a b := hf_cont.intervalIntegrable_of_Icc hab
  have hsplit : ∫ u in a..b, f u =
      (∫ u in a..p, f u) + (∫ u in p..q, f u) + (∫ u in q..b, f u) := by
    have h1 : IntervalIntegrable f volume a p := hf_int.mono_set
      (Set.uIcc_of_le hap ▸ Set.uIcc_of_le hab ▸ Set.Icc_subset_Icc_right (hpq.trans hqb))
    have h2 : IntervalIntegrable f volume p q := hf_int.mono_set
      (Set.uIcc_of_le hpq ▸ Set.uIcc_of_le hab ▸ Set.Icc_subset_Icc hap hqb)
    have h3 : IntervalIntegrable f volume q b := hf_int.mono_set
      (Set.uIcc_of_le hqb ▸ Set.uIcc_of_le hab ▸ Set.Icc_subset_Icc_left (hap.trans hpq))
    rw [intervalIntegral.integral_add_adjacent_intervals h1 h2,
      intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3]
  calc ‖∫ u in a..b, f u‖
      = ‖(∫ u in a..p, f u) + (∫ u in p..q, f u) + (∫ u in q..b, f u)‖ := by rw [hsplit]
    _ ≤ ‖∫ u in a..p, f u‖ + ‖∫ u in p..q, f u‖ + ‖∫ u in q..b, f u‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (4 * M + 2 * V) / Real.sqrt m + 2 * M / Real.sqrt m + (4 * M + 2 * V) / Real.sqrt m := by
        gcongr
    _ = (10 * M + 4 * V) / Real.sqrt m := by ring
    _ ≤ 12 * (M + V) / Real.sqrt m := by gcongr; linarith

/-- **Second-derivative van der Corput oscillatory integral bound**: if `a ≤ b`, `g` is `C^1` on
`[a, b]` with `‖g u‖ ≤ M` and total variation `∫ u in a..b, ‖deriv g u‖ ≤ V`, and `φ` is `C^2` on
`[a, b]` with `0 < m ≤ |iteratedDeriv 2 φ u|` on `[a, b]`, then
`‖∫ u in a..b, g u * Complex.exp (Complex.I * (φ u : ℂ))‖ ≤ 12 * (M + V) / Real.sqrt m`. -/
theorem norm_integral_mul_exp_I_le_of_second_deriv
    {g : ℝ → ℂ} {φ : ℝ → ℝ} {a b M V m : ℝ} (hab : a ≤ b) (hm : 0 < m)
    (hg : ContDiffOn ℝ 1 g (Set.Icc a b))
    (hM : ∀ u ∈ Set.Icc a b, ‖g u‖ ≤ M)
    (hV : (∫ u in a..b, ‖deriv g u‖) ≤ V)
    (hφ : ContDiffOn ℝ 2 φ (Set.Icc a b))
    (hφ_lb : ∀ u ∈ Set.Icc a b, m ≤ |iteratedDeriv 2 φ u|) :
    ‖∫ u in a..b, g u * Complex.exp (Complex.I * (φ u : ℂ))‖ ≤
      12 * (M + V) / Real.sqrt m := by
  have hM_nn : 0 ≤ M := (norm_nonneg (g a)).trans (hM a ⟨le_rfl, hab⟩)
  have hV_nn : 0 ≤ V :=
    (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _).trans hV
  have _hsq_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  rcases hab.eq_or_lt with rfl | hab'
  · simp only [intervalIntegral.integral_same, norm_zero]; positivity
  have hf_cont : ContinuousOn (fun u ↦ g u * Complex.exp (Complex.I * (φ u : ℂ))) (Set.Icc a b) :=
    hg.continuousOn.mul (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφ.continuousOn)))
  refine norm_integral_le_of_interior_bound hab' hf_cont fun a' b' haa' ha'b' hb'b ↦ ?_
  have hsub_oo : Set.Icc a' b' ⊆ Set.Ioo a b := fun u hu ↦ ⟨haa'.trans_le hu.1, hu.2.trans_lt hb'b⟩
  have hsub_cc : Set.Icc a' b' ⊆ Set.Icc a b := hsub_oo.trans Set.Ioo_subset_Icc_self
  have hφ2_cont : ContinuousOn (iteratedDeriv 2 φ) (Set.Icc a' b') :=
    fun u hu ↦ (interior_contDiffAt_second_deriv (hsub_oo hu) hφ).2.2.continuousWithinAt
  have hφ2_ne : ∀ u ∈ Set.Icc a' b', iteratedDeriv 2 φ u ≠ 0 := fun u hu h0 ↦ by
    have h1 := hφ_lb u (hsub_cc hu); rw [h0, abs_zero] at h1; linarith
  have hV' := (integral_sub_le_of_nonneg haa'.le ha'b' hb'b.le
    (intervalIntegrable_norm_deriv_of_contDiffOn hab hg) (fun _ ↦ norm_nonneg _)).trans hV
  rcases const_sign_of_continuousOn_ne_zero ha'b' hφ2_cont hφ2_ne with hpos | hneg
  · refine norm_integral_mul_exp_I_le_of_second_deriv_hasDerivAt_pos ha'b' hm
      (fun u hu ↦ (interior_contDiffAt_deriv (hsub_oo hu) hg).1)
      (fun u hu ↦ (interior_contDiffAt_deriv (hsub_oo hu) hg).2.continuousWithinAt)
      (fun u hu ↦ hM u (hsub_cc hu)) hV'
      (fun u hu ↦ (interior_contDiffAt_second_deriv (hsub_oo hu) hφ).1)
      (fun u hu ↦ (interior_contDiffAt_second_deriv (hsub_oo hu) hφ).2.1)
      hφ2_cont fun u hu ↦ ?_
    have h1 := hφ_lb u (hsub_cc hu); rwa [abs_of_pos (hpos u hu)] at h1
  · have hconj : ‖∫ u in a'..b', g u * Complex.exp (Complex.I * (φ u : ℂ))‖ =
        ‖∫ u in a'..b',
          (starRingEnd ℂ (g u)) * Complex.exp (Complex.I * ((-φ u : ℝ) : ℂ))‖ := by
      have heq : ∫ u in a'..b',
            (starRingEnd ℂ (g u)) * Complex.exp (Complex.I * ((-φ u : ℝ) : ℂ)) =
          starRingEnd ℂ (∫ u in a'..b', g u * Complex.exp (Complex.I * (φ u : ℂ))) := by
        rw [intervalIntegral.integral_of_le ha'b', intervalIntegral.integral_of_le ha'b',
          ← integral_conj]
        congr 1; ext u
        rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
        simp [mul_neg]
      rw [heq, Complex.norm_conj]
    rw [hconj]
    refine norm_integral_mul_exp_I_le_of_second_deriv_hasDerivAt_pos ha'b' hm
      (fun u hu ↦ (Complex.conjCLE.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u
        (interior_contDiffAt_deriv (hsub_oo hu) hg).1)
      (Complex.continuous_conj.comp_continuousOn fun u hu ↦
        (interior_contDiffAt_deriv (hsub_oo hu) hg).2.continuousWithinAt)
      (fun u hu ↦ by simpa [Complex.norm_conj] using hM u (hsub_cc hu))
      (by simpa [Complex.norm_conj] using hV')
      (fun u hu ↦ (interior_contDiffAt_second_deriv (hsub_oo hu) hφ).1.neg)
      (fun u hu ↦ (interior_contDiffAt_second_deriv (hsub_oo hu) hφ).2.1.neg)
      hφ2_cont.neg fun u hu ↦ ?_
    have h1 := hφ_lb u (hsub_cc hu); rwa [abs_of_neg (hneg u hu)] at h1

/-! ### 2. Second-Order Euler–Maclaurin Formula for `riemannZeta` -/

private lemma hasDerivAt_ofReal_cpow_const {u : ℝ} (hu : 0 < u) (w : ℂ) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ w) (w * (u : ℂ) ^ (w - 1)) u := by
  have h1 : HasDerivAt (fun z : ℂ ↦ z ^ w) (w * (u : ℂ) ^ (w - 1) * 1) (u : ℂ) :=
    (hasDerivAt_id (u : ℂ)).cpow_const (Complex.ofReal_mem_slitPlane.mpr hu)
  simpa only [mul_one] using h1.comp_ofReal

private lemma integrableOn_periodicBernoulli_two_mul_cpow {s : ℂ} (hs : 0 < s.re)
    {N : ℕ} (hN : 1 ≤ N) :
    IntegrableOn (fun u : ℝ ↦ (Asymptotics.periodicBernoulli 2 u : ℂ) * (u : ℂ) ^ (-s - 2))
      (Set.Ioi (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcont : ContinuousOn
      (fun u : ℝ ↦ (Asymptotics.periodicBernoulli 2 u : ℂ) * (u : ℂ) ^ (-s - 2))
      (Set.Ioi (N : ℝ)) :=
    (Complex.continuous_ofReal.comp
      (Asymptotics.continuous_periodicBernoulli (by decide : 2 ≤ 2))).continuousOn.mul
      fun u (hu : (N : ℝ) < u) ↦ (Complex.continuousAt_ofReal_cpow_const _ _
        (Or.inr (hN_pos.trans hu).ne')).continuousWithinAt
  have hmaj : IntegrableOn (fun u : ℝ ↦ (1 / 6 : ℝ) * u ^ (-s.re - 2)) (Set.Ioi (N : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hN_pos).const_mul (1 / 6)
  refine hmaj.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u (hu : (N : ℝ) < u)
  have hu_pos : 0 < u := hN_pos.trans hu
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos,
    show (-s - 2 : ℂ).re = -s.re - 2 by simp]
  exact mul_le_mul_of_nonneg_right (Asymptotics.abs_periodicBernoulli_two_le u)
    (Real.rpow_nonneg hu_pos.le _)

private lemma sum_Ioc_cpow_neg_eulerMaclaurin_two (s : ℂ) {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    (∑ n ∈ Finset.Ioc (N : ℤ) M, ((n : ℝ) : ℂ) ^ (-s)) -
        ((M : ℂ) ^ (-s) - (N : ℂ) ^ (-s)) / 2 =
      (∫ x in (N : ℝ)..(M : ℝ), (x : ℂ) ^ (-s)) +
        (-s * (M : ℂ) ^ (-s - 1) - -s * (N : ℂ) ^ (-s - 1)) / 12 -
        (1 / 2 : ℂ) *
          ∫ x in (N : ℝ)..(M : ℝ),
            (Asymptotics.periodicBernoulli 2 x : ℂ) * (s * (s + 1) * (x : ℂ) ^ (-s - 2)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNM_r : (N : ℝ) ≤ M := Nat.cast_le.mpr hNM
  let f : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (-s)
  let f' : ℝ → ℂ := fun u ↦ -s * (u : ℂ) ^ (-s - 1)
  let f'' : ℝ → ℂ := fun u ↦ s * (s + 1) * (u : ℂ) ^ (-s - 2)
  have hf_d : ∀ x ∈ Set.Icc (N : ℝ) (M : ℝ), HasDerivAt f (f' x) x := fun x hx ↦
    hasDerivAt_ofReal_cpow_const (hN_pos.trans_le hx.1) (-s)
  have hf'_d : ∀ x ∈ Set.Icc (N : ℝ) (M : ℝ), HasDerivAt f' (f'' x) x := fun x hx ↦ by
    have h1 := (hasDerivAt_ofReal_cpow_const (hN_pos.trans_le hx.1) (-s - 1)).const_mul (-s)
    convert h1 using 1; dsimp only [f'']; rw [show -s - 1 - 1 = -s - 2 by ring]; ring
  have hf_cont : ContinuousOn f (Set.Icc (N : ℝ) (M : ℝ)) :=
    fun x hx ↦ (hf_d x hx).continuousAt.continuousWithinAt
  have hf''_cont : ContinuousOn f'' (Set.Icc (N : ℝ) (M : ℝ)) :=
    continuousOn_const.mul fun x hx ↦ (Complex.continuousAt_ofReal_cpow_const _ _
      (Or.inr (hN_pos.trans_le hx.1).ne')).continuousWithinAt
  have hf_int : IntervalIntegrable f volume (N : ℝ) (M : ℝ) :=
    hf_cont.intervalIntegrable_of_Icc hNM_r
  have hb_int : IntervalIntegrable (fun x : ℝ ↦ (Asymptotics.periodicBernoulli 2 x : ℂ) * f'' x)
      volume (N : ℝ) (M : ℝ) :=
    ((Complex.continuous_ofReal.comp
      (Asymptotics.continuous_periodicBernoulli (by decide : 2 ≤ 2))).continuousOn.mul
      hf''_cont).intervalIntegrable_of_Icc hNM_r
  have hre := Asymptotics.trapezoidal_euler_maclaurin_second_order_derivChain
    (f := fun x ↦ (f x).re) (f' := fun x ↦ (f' x).re) (f'' := fun x ↦ (f'' x).re)
    (Int.ofNat_le.mpr hNM)
    (fun x hx ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hf_d x hx))
    (fun x hx ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hf'_d x hx))
    (Complex.continuous_re.comp_continuousOn hf''_cont)
  have him := Asymptotics.trapezoidal_euler_maclaurin_second_order_derivChain
    (f := fun x ↦ (f x).im) (f' := fun x ↦ (f' x).im) (f'' := fun x ↦ (f'' x).im)
    (Int.ofNat_le.mpr hNM)
    (fun x hx ↦ Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hf_d x hx))
    (fun x hx ↦ Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hf'_d x hx))
    (Complex.continuous_im.comp_continuousOn hf''_cont)
  have h_f_re : (∫ x in (N : ℝ)..(M : ℝ), f x).re = ∫ x in (N : ℝ)..(M : ℝ), (f x).re := by
    rw [intervalIntegral.integral_of_le hNM_r, intervalIntegral.integral_of_le hNM_r]
    simpa only [RCLike.re_to_complex] using (_root_.integral_re hf_int.1).symm
  have h_f_im : (∫ x in (N : ℝ)..(M : ℝ), f x).im = ∫ x in (N : ℝ)..(M : ℝ), (f x).im := by
    rw [intervalIntegral.integral_of_le hNM_r, intervalIntegral.integral_of_le hNM_r]
    simpa only [RCLike.im_to_complex] using (_root_.integral_im hf_int.1).symm
  have h_b_re : (∫ x in (N : ℝ)..(M : ℝ), (Asymptotics.periodicBernoulli 2 x : ℂ) * f'' x).re =
      ∫ x in (N : ℝ)..(M : ℝ), Asymptotics.periodicBernoulli 2 x * (f'' x).re := by
    rw [intervalIntegral.integral_of_le hNM_r, intervalIntegral.integral_of_le hNM_r,
      ← RCLike.re_to_complex, ← _root_.integral_re hb_int.1]
    exact setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by
      rw [RCLike.re_to_complex, Complex.re_ofReal_mul]
  have h_b_im : (∫ x in (N : ℝ)..(M : ℝ), (Asymptotics.periodicBernoulli 2 x : ℂ) * f'' x).im =
      ∫ x in (N : ℝ)..(M : ℝ), Asymptotics.periodicBernoulli 2 x * (f'' x).im := by
    rw [intervalIntegral.integral_of_le hNM_r, intervalIntegral.integral_of_le hNM_r,
      ← RCLike.im_to_complex, ← _root_.integral_im hb_int.1]
    exact setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by
      rw [RCLike.im_to_complex, Complex.im_ofReal_mul]
  rw [show ∀ z : ℂ, z / 2 = z / ((2 : ℝ) : ℂ) from fun _ ↦ by norm_num,
    show ∀ z : ℂ, z / 12 = z / ((12 : ℝ) : ℂ) from fun _ ↦ by norm_num,
    show ∀ z : ℂ, (1 / 2 : ℂ) * z = ((1 / 2 : ℝ) : ℂ) * z from fun _ ↦ by norm_num]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.add_re, Complex.div_ofReal_re, Complex.re_ofReal_mul,
      Complex.re_sum]
    simpa only [Int.cast_natCast, Complex.ofReal_natCast, h_f_re, h_b_re, f, f', f''] using hre
  · simp only [Complex.sub_im, Complex.add_im, Complex.div_ofReal_im, Complex.im_ofReal_mul,
      Complex.im_sum]
    simpa only [Int.cast_natCast, Complex.ofReal_natCast, h_f_im, h_b_im, f, f', f''] using him

private lemma sum_Ioc_intCast_eq_sum_Icc_sub (s : ℂ) {N M : ℕ} (hNM : N ≤ M) :
    ∑ n ∈ Finset.Ioc (N : ℤ) M, ((n : ℝ) : ℂ) ^ (-s) =
      (∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s)) - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) := by
  have h1 : ∑ n ∈ Finset.Ioc (N : ℤ) M, ((n : ℝ) : ℂ) ^ (-s) =
      ∑ n ∈ Finset.Ioc N M, (n : ℂ) ^ (-s) := by
    refine (Finset.sum_nbij (fun k : ℕ ↦ (k : ℤ)) ?_ ?_ ?_ ?_).symm
    · intro k hk; simp only [Finset.mem_Ioc] at hk ⊢; omega
    · intro _ _ _ _ h; exact Int.ofNat.inj h
    · intro z hz
      simp only [Finset.mem_coe, Finset.mem_Ioc] at hz
      lift z to ℕ using (by omega)
      exact ⟨z, Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩), rfl⟩
    · intro k _; simp
  rw [h1]
  have hsplit : Finset.Icc 1 M = Finset.Icc 1 N ∪ Finset.Ioc N M := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Ioc N M) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      rw [Finset.mem_Icc] at hk1; rw [Finset.mem_Ioc] at hk2; omega
  rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]

private lemma riemannZeta_sub_sum_Icc_eq_eulerMaclaurin_two_of_one_lt_re
    {s : ℂ} (hs : 1 < s.re) {N : ℕ} (hN : 1 ≤ N) :
    riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) =
      (N : ℂ) ^ (1 - s) / (s - 1) - (1 / 2 : ℂ) * (N : ℂ) ^ (-s) +
        s / 12 * (N : ℂ) ^ (-s - 1) -
        s * (s + 1) / 2 *
          ∫ u in Set.Ioi (N : ℝ),
            (Asymptotics.periodicBernoulli 2 u : ℂ) * (u : ℂ) ^ (-s - 2) := by
  have hint_tail := integrableOn_periodicBernoulli_two_mul_cpow (zero_lt_one.trans hs) hN
  have h_sum_lim : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s)) atTop
      (𝓝 (riemannZeta s)) := by
    have h_eq : ∀ M : ℕ, ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s) =
        ∑ k ∈ Finset.range M, 1 / ((k : ℂ) + 1) ^ s := fun M ↦ by
      induction M with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih,
          Nat.cast_add, Nat.cast_one, one_div, Complex.cpow_neg]
    simp_rw [h_eq]
    have hsum : Summable (fun k : ℕ ↦ 1 / ((k : ℂ) + 1) ^ s) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.mpr hs)
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    exact hsum.hasSum.tendsto_sum_nat
  have h_pow_lim : ∀ w : ℂ, w.re < 0 → Tendsto (fun M : ℕ ↦ (M : ℂ) ^ w) atTop (𝓝 0) := by
    intro w hw
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h_ev : (fun M : ℕ ↦ ‖(M : ℂ) ^ w‖) =ᶠ[atTop] fun M : ℕ ↦ (M : ℝ) ^ (-(-w.re)) := by
      filter_upwards [eventually_ge_atTop 1] with M hM
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hM),
        neg_neg]
    exact ((tendsto_rpow_neg_atTop (neg_pos.mpr hw)).comp
      tendsto_natCast_atTop_atTop).congr' h_ev.symm
  have h_int_lim : Tendsto (fun M : ℕ ↦
      ∫ x in (N : ℝ)..(M : ℝ), (Asymptotics.periodicBernoulli 2 x : ℂ) * (x : ℂ) ^ (-s - 2))
      atTop (𝓝 (∫ u in Set.Ioi (N : ℝ),
        (Asymptotics.periodicBernoulli 2 u : ℂ) * (u : ℂ) ^ (-s - 2))) :=
    (MeasureTheory.intervalIntegral_tendsto_integral_Ioi (N : ℝ) hint_tail tendsto_id).comp
      tendsto_natCast_atTop_atTop
  have h_em_ev : ∀ᶠ M : ℕ in atTop,
      (∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s)) - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) =
        ((N : ℂ) ^ (1 - s) / (s - 1) - (1 / 2 : ℂ) * (N : ℂ) ^ (-s) +
          s / 12 * (N : ℂ) ^ (-s - 1)) -
        ((M : ℂ) ^ (1 - s) / (s - 1) - (1 / 2 : ℂ) * (M : ℂ) ^ (-s) +
          s / 12 * (M : ℂ) ^ (-s - 1)) -
        s * (s + 1) / 2 * ∫ x in (N : ℝ)..(M : ℝ),
          (Asymptotics.periodicBernoulli 2 x : ℂ) * (x : ℂ) ^ (-s - 2) := by
    filter_upwards [eventually_ge_atTop N] with M hNM
    have hem := sum_Ioc_cpow_neg_eulerMaclaurin_two s hN hNM
    rw [sum_Ioc_intCast_eq_sum_Icc_sub s hNM] at hem
    have h0_notMem : (0 : ℝ) ∉ [[(N : ℝ), (M : ℝ)]] := by
      rw [Set.uIcc_of_le (Nat.cast_le.mpr hNM)]
      intro h0; linarith [h0.1, (Nat.cast_pos.mpr hN : (0 : ℝ) < N)]
    have hs_ne_neg1 : -s ≠ -1 := fun h ↦ by
      have hre := congrArg Complex.re h; simp only [neg_re, one_re] at hre; linarith
    have hint_cpow : ∫ x in (N : ℝ)..(M : ℝ), (x : ℂ) ^ (-s) =
        (N : ℂ) ^ (1 - s) / (s - 1) - (M : ℂ) ^ (1 - s) / (s - 1) := by
      rw [integral_cpow (Or.inr ⟨hs_ne_neg1, h0_notMem⟩), Complex.ofReal_natCast,
        Complex.ofReal_natCast, show -s + 1 = 1 - s by ring,
        show (1 - s : ℂ) = -(s - 1) by ring, div_neg]
      ring
    have h_int_pull : ∫ x in (N : ℝ)..(M : ℝ),
        (Asymptotics.periodicBernoulli 2 x : ℂ) * (s * (s + 1) * (x : ℂ) ^ (-s - 2)) =
        s * (s + 1) * ∫ x in (N : ℝ)..(M : ℝ),
          (Asymptotics.periodicBernoulli 2 x : ℂ) * (x : ℂ) ^ (-s - 2) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring
    rw [hint_cpow, h_int_pull] at hem
    linear_combination hem
  have h_M_zero : Tendsto (fun M : ℕ ↦
      (M : ℂ) ^ (1 - s) / (s - 1) - (1 / 2 : ℂ) * (M : ℂ) ^ (-s) +
        s / 12 * (M : ℂ) ^ (-s - 1)) atTop (𝓝 0) := by
    have h1 := ((h_pow_lim (1 - s) (by simp; linarith)).div_const (s - 1)).sub
      ((h_pow_lim (-s) (by simp; linarith)).const_mul (1 / 2 : ℂ))
    simpa only [zero_div, mul_zero, sub_zero, add_zero] using
      h1.add ((h_pow_lim (-s - 1) (by simp; linarith)).const_mul (s / 12))
  have h_rhs_lim := ((tendsto_const_nhds (x := (N : ℂ) ^ (1 - s) / (s - 1) -
      (1 / 2 : ℂ) * (N : ℂ) ^ (-s) + s / 12 * (N : ℂ) ^ (-s - 1))).sub h_M_zero).sub
    (h_int_lim.const_mul (s * (s + 1) / 2))
  simp only [sub_zero] at h_rhs_lim
  exact tendsto_nhds_unique (h_sum_lim.sub tendsto_const_nhds)
    (h_rhs_lim.congr' (h_em_ev.mono fun _ h ↦ h.symm))

private lemma differentiableOn_eulerMaclaurin_tail {N : ℕ} (hN : 1 ≤ N) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦ ∫ u in Set.Ioi (N : ℝ),
        (Asymptotics.periodicBernoulli 2 u : ℂ) * (u : ℂ) ^ (-s - 2))
      {s : ℂ | 0 < s.re} := by
  intro s₀ (hs₀ : 0 < s₀.re)
  let r : ℝ := s₀.re / 2
  have hr : 0 < r := half_pos hs₀
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hball_re : ∀ w ∈ Metric.ball s₀ r, r < w.re := fun w hw ↦ by
    have h1 := (Complex.abs_re_le_norm (w - s₀)).trans_lt (by simpa [Complex.dist_eq] using hw)
    rw [Complex.sub_re] at h1
    have h2 := (abs_lt.mp h1).1
    dsimp only [r] at h2 ⊢; linarith
  let F : ℂ → ℝ → ℂ := fun w u ↦ (Asymptotics.periodicBernoulli 2 u : ℂ) * (u : ℂ) ^ (-w - 2)
  let F' : ℂ → ℝ → ℂ := fun w u ↦
    -(Asymptotics.periodicBernoulli 2 u : ℂ) * (Real.log u : ℂ) * (u : ℂ) ^ (-w - 2)
  have hF_meas : ∀ᶠ w in 𝓝 s₀, AEStronglyMeasurable (F w) (volume.restrict (Set.Ioi (N : ℝ))) := by
    filter_upwards [Metric.ball_mem_nhds s₀ hr] with w hw
    exact (integrableOn_periodicBernoulli_two_mul_cpow
      (hr.trans (hball_re w hw)) hN).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.Ioi (N : ℝ))) := by
    have hc1 : ContinuousOn (fun u : ℝ ↦ -(Asymptotics.periodicBernoulli 2 u : ℂ))
        (Set.Ioi (N : ℝ)) :=
      (Complex.continuous_ofReal.comp
        (Asymptotics.continuous_periodicBernoulli (by decide : 2 ≤ 2))).neg.continuousOn
    have hc2 : ContinuousOn (fun u : ℝ ↦ (Real.log u : ℂ)) (Set.Ioi (N : ℝ)) :=
      fun u (hu : (N : ℝ) < u) ↦ (Complex.continuous_ofReal.continuousAt.comp
        (Real.continuousAt_log (hN_pos.trans hu).ne')).continuousWithinAt
    have hc3 : ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ (-s₀ - 2)) (Set.Ioi (N : ℝ)) :=
      fun u (hu : (N : ℝ) < u) ↦ (Complex.continuousAt_ofReal_cpow_const _ _
        (Or.inr (hN_pos.trans hu).ne')).continuousWithinAt
    exact ((hc1.mul hc2).mul hc3).aestronglyMeasurable measurableSet_Ioi
  have h_bound : ∀ᵐ u ∂(volume.restrict (Set.Ioi (N : ℝ))), ∀ w ∈ Metric.ball s₀ r,
      ‖F' w u‖ ≤ (1 / 6 : ℝ) * u ^ (-r - 1) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u (hu : (N : ℝ) < u) w hw
    have hu1 : (1 : ℝ) ≤ u := (Nat.one_le_cast.mpr hN).trans hu.le
    have hu_pos : 0 < u := zero_lt_one.trans_le hu1
    have hu_pow : u * u ^ (-r - 2) = u ^ (-r - 1) := by
      have h1 := Real.rpow_add hu_pos 1 (-r - 2); rw [Real.rpow_one] at h1; rw [← h1]; congr 1; ring
    have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg hu1
    have hlog_le : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
    have hrpow_le : u ^ (-w.re - 2) ≤ u ^ (-r - 2) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by linarith [hball_re w hw])
    dsimp only [F']
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hlog_nn,
      Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, show (-w - 2 : ℂ).re = -w.re - 2 by simp]
    calc |Asymptotics.periodicBernoulli 2 u| * Real.log u * u ^ (-w.re - 2)
        ≤ (1 / 6 : ℝ) * u * u ^ (-r - 2) :=
          mul_le_mul (mul_le_mul (Asymptotics.abs_periodicBernoulli_two_le u) hlog_le
            hlog_nn (by positivity)) hrpow_le (Real.rpow_nonneg hu_pos.le _) (by positivity)
      _ = (1 / 6 : ℝ) * u ^ (-r - 1) := by rw [mul_assoc, hu_pow]
  have h_diff : ∀ᵐ u ∂(volume.restrict (Set.Ioi (N : ℝ))), ∀ w ∈ Metric.ball s₀ r,
      HasDerivAt (fun z : ℂ ↦ F z u) (F' w u) w := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u (hu : (N : ℝ) < u) w _
    have hu_pos : 0 < u := hN_pos.trans hu
    have hd := ((hasDerivAt_id w).fun_neg.sub_const 2).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hu_pos.ne'))
    exact (hd.const_mul (Asymptotics.periodicBernoulli 2 u : ℂ)).congr_deriv
      (by dsimp only [F', id_eq]; rw [← Complex.ofReal_log hu_pos.le]; ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hr)
    hF_meas (integrableOn_periodicBernoulli_two_mul_cpow hs₀ hN) hF'_meas
    h_bound ((integrableOn_Ioi_rpow_of_lt (by linarith) hN_pos).const_mul (1 / 6))
    h_diff).2.differentiableAt.differentiableWithinAt

/-- **Second-order Euler–Maclaurin representation of `riemannZeta`**: for every `s : ℂ` with
`0 < s.re` and `s ≠ 1`, and every `N : ℕ` with `1 ≤ N`, the periodic-Bernoulli remainder integral
is integrable on `(N, ∞)` and
`riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) =`
`(N : ℂ) ^ (1 - s) / (s - 1) - (1 / 2 : ℂ) * (N : ℂ) ^ (-s) + s / 12 * (N : ℂ) ^ (-s - 1) -`
`s * (s + 1) / 2 * ∫ u in Set.Ioi (N : ℝ), (Asymptotics.periodicBernoulli 2 u : ℂ) *`
`(u : ℂ) ^ (-s - 2)`. -/
theorem riemannZeta_sub_sum_Icc_eq_eulerMaclaurin_two
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) {N : ℕ} (hN : 1 ≤ N) :
    IntegrableOn
        (fun u : ℝ ↦ (Asymptotics.periodicBernoulli 2 u : ℂ) * (u : ℂ) ^ (-s - 2))
        (Set.Ioi (N : ℝ)) ∧
      riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) =
        (N : ℂ) ^ (1 - s) / (s - 1) - (1 / 2 : ℂ) * (N : ℂ) ^ (-s) +
          s / 12 * (N : ℂ) ^ (-s - 1) -
          s * (s + 1) / 2 *
            ∫ u in Set.Ioi (N : ℝ),
              (Asymptotics.periodicBernoulli 2 u : ℂ) * (u : ℂ) ^ (-s - 2) := by
  refine ⟨integrableOn_periodicBernoulli_two_mul_cpow hs0 hN, ?_⟩
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let L : ℂ → ℂ := fun z ↦ riemannZeta₁ z - (z - 1) * ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)
  let R : ℂ → ℂ := fun z ↦
    (N : ℂ) ^ (1 - z) - (z - 1) * ((1 / 2 : ℂ) * (N : ℂ) ^ (-z)) +
      (z - 1) * (z / 12 * (N : ℂ) ^ (-z - 1)) -
      (z - 1) * (z * (z + 1) / 2 * ∫ u in Set.Ioi (N : ℝ),
        (Asymptotics.periodicBernoulli 2 u : ℂ) * (u : ℂ) ^ (-z - 2))
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL_diff : DifferentiableOn ℂ L U := by
    refine differentiable_riemannZeta₁.differentiableOn.sub
      ((differentiableOn_id.sub_const 1).mul (.fun_sum fun n hn ↦ ?_))
    have hn_ne : (n : ℂ) ≠ 0 := by rw [Finset.mem_Icc] at hn; exact Nat.cast_ne_zero.mpr (by omega)
    exact (differentiable_id.neg.const_cpow (Or.inl hn_ne)).differentiableOn
  have hR_diff : DifferentiableOn ℂ R U := by
    have h1 : DifferentiableOn ℂ (fun z : ℂ ↦ (N : ℂ) ^ (1 - z)) U :=
      (((differentiable_const (1 : ℂ)).sub differentiable_id).const_cpow
        (Or.inl hN_ne)).differentiableOn
    have h2 : DifferentiableOn ℂ (fun z : ℂ ↦ (z - 1) * ((1 / 2 : ℂ) * (N : ℂ) ^ (-z))) U :=
      (differentiableOn_id.sub_const 1).mul
        ((differentiable_id.neg.const_cpow (Or.inl hN_ne)).const_mul _).differentiableOn
    have h3 : DifferentiableOn ℂ (fun z : ℂ ↦ (z - 1) * (z / 12 * (N : ℂ) ^ (-z - 1))) U :=
      (differentiableOn_id.sub_const 1).mul
        ((differentiable_id.div_const 12).mul
          ((differentiable_id.neg.sub_const 1).const_cpow (Or.inl hN_ne))).differentiableOn
    have h4 : DifferentiableOn ℂ (fun z : ℂ ↦
        (z - 1) * (z * (z + 1) / 2 * ∫ u in Set.Ioi (N : ℝ),
          (Asymptotics.periodicBernoulli 2 u : ℂ) * (u : ℂ) ^ (-z - 2))) U :=
      (differentiableOn_id.sub_const 1).mul
        (((differentiableOn_id.mul (differentiableOn_id.add_const 1)).div_const 2).mul
          (differentiableOn_eulerMaclaurin_tail hN))
    exact ((h1.sub h2).add h3).sub h4
  have hev : L =ᶠ[𝓝 (2 : ℂ)] R := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz
    have h_em := riemannZeta_sub_sum_Icc_eq_eulerMaclaurin_two_of_one_lt_re hz hN
    have h_zeta1 : riemannZeta₁ z = (z - 1) * riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul hz1]; field_simp [sub_ne_zero.mpr hz1]
    have hmul := congrArg (fun w : ℂ ↦ (z - 1) * w) h_em
    dsimp only [L, R]; rw [h_zeta1, ← mul_sub, hmul]; field_simp [sub_ne_zero.mpr hz1]
  have hLR := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (hL_diff.analyticOnNhd hU_open) (hR_diff.analyticOnNhd hU_open)
    (convex_halfSpace_re_gt 0).isPreconnected (by simp [U] : (2 : ℂ) ∈ U) hev hs0
  have hs_sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have h_zeta1 : riemannZeta₁ s = (s - 1) * riemannZeta s := by
    rw [riemannZeta_eq_inv_sub_mul hs1]; field_simp [hs_sub]
  dsimp only [L, R] at hLR
  rw [h_zeta1] at hLR
  have hdiv := congrArg (fun w : ℂ ↦ w / (s - 1)) hLR
  field_simp [hs_sub] at hdiv ⊢
  linear_combination hdiv

/-! ### 3. Critical-Strip Sine-Integral Mellin Evaluation and Fourier Series -/

/-- For `0 < s.re < 1` and `a > 0`, the function `u ↦ (u : ℂ) ^ (-s - 1) * (Real.sin (a * u) : ℂ)`
is integrable on `(0, ∞)`. -/
theorem integrableOn_cpow_neg_sub_one_mul_sin_Ioi
    {s : ℂ} {a : ℝ} (hs0 : 0 < s.re) (hs1 : s.re < 1) (ha : 0 < a) :
    IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (-s - 1) * (Real.sin (a * u) : ℂ)) (Set.Ioi (0 : ℝ)) := by
  have htau : IntegrableOn (fun x : ℝ ↦ x ^ (-(s.re + 1)) • Real.sin x) (Set.Ioi 0) :=
    TauCeti.integrableOn_rpow_mul_sin ⟨hs0, hs1⟩
  have hscaled : IntegrableOn (fun u : ℝ ↦ (a * u) ^ (-(s.re + 1)) * Real.sin (a * u))
      (Set.Ioi (0 : ℝ)) := by
    have h := (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ ↦ x ^ (-(s.re + 1)) • Real.sin x) 0 ha).mpr (by simpa using htau)
    simpa [smul_eq_mul] using h
  have hreal : IntegrableOn (fun u : ℝ ↦ u ^ (-s.re - 1) * Real.sin (a * u)) (Set.Ioi (0 : ℝ)) := by
    have hmul : IntegrableOn (fun u : ℝ ↦ a ^ (s.re + 1) * ((a * u) ^ (-(s.re + 1)) *
        Real.sin (a * u))) (Set.Ioi (0 : ℝ)) := hscaled.const_mul (a ^ (s.re + 1))
    refine hmul.congr_fun (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Real.mul_rpow ha.le hu.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add ha,
      add_neg_cancel, Real.rpow_zero, one_mul, show -(s.re + 1) = -s.re - 1 by ring]
  have hcont : ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ (-s - 1) * (Real.sin (a * u) : ℂ))
      (Set.Ioi (0 : ℝ)) :=
    (ContinuousOn.mul (fun u (hu : 0 < u) ↦ (Complex.continuousAt_ofReal_cpow_const _ _
      (Or.inr hu.ne')).continuousWithinAt) (by fun_prop))
  refine hreal.norm.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_real,
    show (-s - 1 : ℂ).re = -s.re - 1 by simp, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hu.le _)]

private lemma integral_cpow_neg_sub_one_mul_sin_Ioi_ofReal
    {σ a : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (ha : 0 < a) :
    (2 * (σ : ℂ) / (a : ℂ)) *
        ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (-(σ : ℂ) - 1) * (Real.sin (a * u) : ℂ) =
      2 * (a : ℂ) ^ ((σ : ℂ) - 1) * Complex.sin (Real.pi * (σ : ℂ) / 2) *
        Complex.Gamma (1 - (σ : ℂ)) := by
  have hreal_eq : ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (-(σ : ℂ) - 1) * (Real.sin (a * u) : ℂ) =
      ((∫ u in Set.Ioi (0 : ℝ), u ^ (-σ - 1) * Real.sin (a * u) : ℝ) : ℂ) := by
    have hcongr : ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (-(σ : ℂ) - 1) * (Real.sin (a * u) : ℂ) =
        ∫ u in Set.Ioi (0 : ℝ), ((u ^ (-σ - 1) * Real.sin (a * u) : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      rw [Complex.ofReal_mul, Complex.ofReal_cpow hu.le]; push_cast; rfl
    rw [hcongr, integral_complex_ofReal]
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (fun x : ℝ ↦ x ^ (-(σ + 1)) * Real.sin x) 0 ha
  rw [mul_zero, smul_eq_mul] at hcomp
  have hreal_scale : ∫ u in Set.Ioi (0 : ℝ), u ^ (-σ - 1) * Real.sin (a * u) =
      a ^ σ * ∫ x in Set.Ioi (0 : ℝ), x ^ (-(σ + 1)) * Real.sin x := by
    have h1 : ∫ u in Set.Ioi (0 : ℝ), u ^ (-σ - 1) * Real.sin (a * u) =
        a ^ (σ + 1) * ∫ u in Set.Ioi (0 : ℝ), (a * u) ^ (-(σ + 1)) * Real.sin (a * u) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      rw [Real.mul_rpow ha.le hu.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add ha,
        add_neg_cancel, Real.rpow_zero, one_mul, show -(σ + 1) = -σ - 1 by ring]
    rw [h1, hcomp, ← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add ha, add_neg_cancel_right]
  have htau := TauCeti.integral_Ioi_rpow_mul_sin ⟨hσ0, hσ1⟩
  simp only [smul_eq_mul] at htau
  have hsin_dbl : Real.sin (Real.pi * σ) =
      2 * Real.sin (Real.pi * σ / 2) * Real.cos (Real.pi * σ / 2) := by
    simpa [show 2 * (Real.pi * σ / 2) = Real.pi * σ by ring] using
      Real.sin_two_mul (Real.pi * σ / 2)
  have hcos_ne : Real.cos (Real.pi * σ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩).ne'
  have hsin_ne : Real.sin (Real.pi * σ) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
  have hsin2_ne : Real.sin (Real.pi * σ / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
  have hG_ne : Real.Gamma σ ≠ 0 := (Real.Gamma_pos_of_pos hσ0).ne'
  have hreal_val : (2 * σ / a) * ∫ u in Set.Ioi (0 : ℝ), u ^ (-σ - 1) * Real.sin (a * u) =
      2 * a ^ (σ - 1) * Real.sin (Real.pi * σ / 2) * Real.Gamma (1 - σ) := by
    rw [hreal_scale, htau, Real.Gamma_add_one hσ0.ne']
    have h_pi_cos : Real.pi / Real.cos (Real.pi * σ / 2) =
        2 * Real.sin (Real.pi * σ / 2) * Real.Gamma σ * Real.Gamma (1 - σ) := by
      rw [mul_assoc (2 * Real.sin (Real.pi * σ / 2)), Real.Gamma_mul_Gamma_one_sub σ, hsin_dbl]
      field_simp [hcos_ne, hsin_ne, hsin2_ne]
    rw [show (2 * σ / a) * (a ^ σ * ((σ * Real.Gamma σ)⁻¹ *
        (Real.pi / (2 * Real.cos (Real.pi * σ / 2))))) =
      (a ^ σ / a) * (σ * (σ * Real.Gamma σ)⁻¹) * (Real.pi / Real.cos (Real.pi * σ / 2)) by ring,
      Real.rpow_sub_one ha.ne', h_pi_cos]
    field_simp [hG_ne, hσ0.ne']
  rw [hreal_eq]
  have hc := congrArg ((↑) : ℝ → ℂ) hreal_val
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_cpow ha.le, Complex.ofReal_sin, ← Complex.Gamma_ofReal] at hc
  push_cast at hc
  simpa [mul_div_assoc] using hc

private lemma differentiableOn_integral_cpow_neg_sub_one_mul_sin {a : ℝ} (ha : 0 < a) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦ ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (-s - 1) * (Real.sin (a * u) : ℂ))
      {s : ℂ | 0 < s.re ∧ s.re < 1} := by
  intro s₀ ⟨hs₀0, hs₀1⟩
  let δ : ℝ := min s₀.re (1 - s₀.re) / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let σ₁ : ℝ := s₀.re - δ
  let σ₂ : ℝ := s₀.re + δ
  have hσ₁_pos : 0 < σ₁ := by dsimp [σ₁, δ]; linarith [min_le_left s₀.re (1 - s₀.re)]
  have hσ₂_lt : σ₂ < 1 := by dsimp [σ₂, δ]; linarith [min_le_right s₀.re (1 - s₀.re)]
  have hball : ∀ w ∈ Metric.ball s₀ δ, σ₁ < w.re ∧ w.re < σ₂ := fun w hw ↦ by
    have h1 := (Complex.abs_re_le_norm (w - s₀)).trans_lt (by simpa [Complex.dist_eq] using hw)
    rw [Complex.sub_re] at h1
    have h2 := abs_lt.mp h1
    exact ⟨by dsimp [σ₁]; linarith, by dsimp [σ₂]; linarith⟩
  let η₁ : ℝ := (1 - σ₂) / 2
  let η₂ : ℝ := σ₁ / 2
  have hη₁ : 0 < η₁ := half_pos (sub_pos.mpr hσ₂_lt)
  have hη₂ : 0 < η₂ := half_pos hσ₁_pos
  let F : ℂ → ℝ → ℂ := fun w u ↦ (u : ℂ) ^ (-w - 1) * (Real.sin (a * u) : ℂ)
  let F' : ℂ → ℝ → ℂ := fun w u ↦
    -(Real.log u : ℂ) * (u : ℂ) ^ (-w - 1) * (Real.sin (a * u) : ℂ)
  let bound : ℝ → ℝ := fun u ↦
    if u < 1 then (a / η₁) * u ^ (-(σ₂ + η₁)) else (1 / η₂) * u ^ (-σ₁ / 2 - 1)
  have hF_meas : ∀ᶠ w in 𝓝 s₀, AEStronglyMeasurable (F w) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    filter_upwards [Metric.ball_mem_nhds s₀ hδ] with w hw
    obtain ⟨hw1, hw2⟩ := hball w hw
    exact (integrableOn_cpow_neg_sub_one_mul_sin_Ioi
      (hσ₁_pos.trans hw1) (hw2.trans hσ₂_lt) ha).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hc1 : ContinuousOn (fun u : ℝ ↦ -(Real.log u : ℂ)) (Set.Ioi (0 : ℝ)) :=
      fun u (hu : 0 < u) ↦ (Complex.continuous_ofReal.continuousAt.comp
        (Real.continuousAt_log hu.ne')).neg.continuousWithinAt
    have hc2 : ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ (-s₀ - 1)) (Set.Ioi (0 : ℝ)) :=
      fun u (hu : 0 < u) ↦ (Complex.continuousAt_ofReal_cpow_const _ _
        (Or.inr hu.ne')).continuousWithinAt
    exact ((hc1.mul hc2).mul (by fun_prop)).aestronglyMeasurable measurableSet_Ioi
  have h_log_bd : ∀ {t η : ℝ}, 0 < t → 0 < η → Real.log t ≤ t ^ η / η := fun {t η} ht hη ↦ by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht η)
    rw [Real.log_rpow ht] at h1
    exact (le_div_iff₀' hη).mpr (h1.trans (by linarith))
  have h_bd : ∀ᵐ u ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ w ∈ Metric.ball s₀ δ,
      ‖F' w u‖ ≤ bound u := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) w hw
    obtain ⟨hw1, hw2⟩ := hball w hw
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_real, Real.norm_eq_abs,
      show (-w - 1 : ℂ).re = -w.re - 1 by simp]
    split_ifs with hu1
    · have hlog : |Real.log u| ≤ u ^ (-η₁) / η₁ := by
        rw [abs_of_nonpos (Real.log_nonpos hu.le hu1.le), ← Real.log_inv]
        have h1 := h_log_bd (inv_pos.mpr hu) hη₁
        rwa [Real.inv_rpow hu.le, ← Real.rpow_neg hu.le] at h1
      have hsin : |Real.sin (a * u)| ≤ a * u := by
        simpa [abs_of_pos (mul_pos ha hu)] using
          (Real.abs_sin_le_abs : |Real.sin (a * u)| ≤ |a * u|)
      have hrpow : u ^ (-w.re - 1) ≤ u ^ (-σ₂ - 1) :=
        Real.rpow_le_rpow_of_exponent_ge hu hu1.le (by linarith)
      have h1 : u ^ (-η₁) * u ^ (-σ₂ - 1) * u = u ^ (-(σ₂ + η₁)) := by
        rw [← Real.rpow_add hu, ← Real.rpow_add_one hu.ne']; congr 1; ring
      calc |Real.log u| * u ^ (-w.re - 1) * |Real.sin (a * u)|
          ≤ (u ^ (-η₁) / η₁) * u ^ (-σ₂ - 1) * (a * u) := by gcongr
        _ = (a / η₁) * u ^ (-(σ₂ + η₁)) := by rw [← h1]; ring
    · push Not at hu1
      have hlog : |Real.log u| ≤ u ^ η₂ / η₂ := by
        rw [abs_of_nonneg (Real.log_nonneg hu1)]; exact h_log_bd hu hη₂
      have hrpow : u ^ (-w.re - 1) ≤ u ^ (-σ₁ - 1) :=
        Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
      have h1 : u ^ η₂ * u ^ (-σ₁ - 1) = u ^ (-σ₁ / 2 - 1) := by
        rw [← Real.rpow_add hu]; congr 1; dsimp [η₂]; ring
      calc |Real.log u| * u ^ (-w.re - 1) * |Real.sin (a * u)|
          ≤ (u ^ η₂ / η₂) * u ^ (-σ₁ - 1) * 1 := by gcongr; exact Real.abs_sin_le_one _
        _ = (1 / η₂) * u ^ (-σ₁ / 2 - 1) := by rw [← h1]; ring
  have h_dom_int : IntegrableOn bound (Set.Ioi (0 : ℝ)) := by
    have h_oo_base : IntegrableOn (fun u : ℝ ↦ (a / η₁) * u ^ (-(σ₂ + η₁))) (Set.Ioo (0 : ℝ) 1) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
        (by dsimp [η₁]; linarith)).const_mul _
    have h_oo : IntegrableOn bound (Set.Ioo (0 : ℝ) 1) := h_oo_base.congr_fun
      (fun u hu ↦ by dsimp only [bound]; simp only [hu.2, ↓reduceIte]) measurableSet_Ioo
    have h_ci_base : IntegrableOn (fun u : ℝ ↦ (1 / η₂) * u ^ (-σ₁ / 2 - 1)) (Set.Ici (1 : ℝ)) :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr
        ((integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _)
    have h_ci : IntegrableOn bound (Set.Ici (1 : ℝ)) := h_ci_base.congr_fun
      (fun u (hu : 1 ≤ u) ↦ by dsimp only [bound]; simp only [not_lt.mpr hu, ↓reduceIte])
      measurableSet_Ici
    rw [← Set.Ioo_union_Ici_eq_Ioi zero_lt_one]
    exact h_oo.union h_ci
  have h_diff : ∀ᵐ u ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ w ∈ Metric.ball s₀ δ,
      HasDerivAt (fun z : ℂ ↦ F z u) (F' w u) w := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) w _
    have hd := ((hasDerivAt_id w).fun_neg.sub_const 1).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hu.ne'))
    exact (hd.mul_const (Real.sin (a * u) : ℂ)).congr_deriv
      (by dsimp only [F', id_eq]; rw [← Complex.ofReal_log hu.le]; ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hδ)
    hF_meas (integrableOn_cpow_neg_sub_one_mul_sin_Ioi hs₀0 hs₀1 ha) hF'_meas
    h_bd h_dom_int h_diff).2.differentiableAt.differentiableWithinAt

/-- **Critical-strip Fourier power–sine Mellin evaluation**: for `0 < s.re < 1` and `a > 0`,
`(2 * s / (a : ℂ)) * ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (-s - 1) * (Real.sin (a * u) : ℂ) =`
`2 * (a : ℂ) ^ (s - 1) * Complex.sin (Real.pi * s / 2) * Complex.Gamma (1 - s)`. -/
theorem integral_cpow_neg_sub_one_mul_sin_Ioi
    {s : ℂ} {a : ℝ} (hs0 : 0 < s.re) (hs1 : s.re < 1) (ha : 0 < a) :
    (2 * s / (a : ℂ)) *
        ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (-s - 1) * (Real.sin (a * u) : ℂ) =
      2 * (a : ℂ) ^ (s - 1) * Complex.sin (Real.pi * s / 2) * Complex.Gamma (1 - s) := by
  let S : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < 1}
  let L : ℂ → ℂ := fun z ↦ (2 * z / (a : ℂ)) *
    ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (-z - 1) * (Real.sin (a * u) : ℂ)
  let R : ℂ → ℂ := fun z ↦
    2 * (a : ℂ) ^ (z - 1) * Complex.sin (Real.pi * z / 2) * Complex.Gamma (1 - z)
  have hS_open : IsOpen S := isOpen_Ioo.preimage Complex.continuous_re
  have hS_conn : IsPreconnected S :=
    ((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.reCLM.toLinearMap).isPreconnected
  have hL_diff : DifferentiableOn ℂ L S :=
    ((differentiableOn_id.const_mul 2).div_const _).mul
      (differentiableOn_integral_cpow_neg_sub_one_mul_sin ha)
  have hR_diff : DifferentiableOn ℂ R S := by
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    refine (((((differentiable_id.sub_const 1).const_cpow (Or.inl ha_ne)).const_mul
      2).differentiableOn).mul
      ((((differentiable_id.const_mul (Real.pi : ℂ)).div_const
        2).csin).differentiableOn)).mul fun z hz ↦ ?_
    have hne : ∀ m : ℕ, 1 - z ≠ -(m : ℂ) := fun m hm ↦ by
      have hre := congrArg Complex.re hm; simp only [sub_re, one_re, neg_re, natCast_re] at hre
      linarith [hz.2, Nat.cast_nonneg (α := ℝ) m]
    exact ((Complex.differentiableAt_Gamma (1 - z) hne).comp z
      (differentiableAt_const 1 |>.sub differentiableAt_id)).differentiableWithinAt
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 / 2 : ℂ), L z = R z := by
    have htend : Tendsto (fun n : ℕ ↦ ((1 / 2 + 1 / ((n : ℝ) + 3) : ℝ) : ℂ)) atTop
        (𝓝[≠] (1 / 2 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n h ↦ ?_⟩
      · have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
          (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have ht : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) + 1 / ((n : ℝ) + 3)) atTop (𝓝 (1 / 2 : ℝ)) := by
          simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add h0
        simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (1 / 2 : ℝ)).comp ht
      · have hre := congrArg Complex.re h
        simp only [Complex.ofReal_re, Complex.one_re, Complex.div_ofNat_re] at hre
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 3) by positivity]
    refine htend.frequently (Filter.Eventually.of_forall fun n ↦ ?_).frequently
    have h13 : (1 / ((n : ℝ) + 3) : ℝ) ≤ 1 / 3 := by gcongr; linarith
    exact integral_cpow_neg_sub_one_mul_sin_Ioi_ofReal (by positivity) (by linarith) ha
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (hL_diff.analyticOnNhd hS_open) (hR_diff.analyticOnNhd hS_open)
    hS_conn (by norm_num [S]) hfreq ⟨hs0, hs1⟩

private lemma hasSum_periodicBernoulli_two (u : ℝ) :
    HasSum (fun k : ℕ ↦
        Real.cos (2 * Real.pi * (k + 1 : ℝ) * u) / (Real.pi ^ 2 * (k + 1 : ℝ) ^ 2))
      (Asymptotics.periodicBernoulli 2 u) := by
  have hcos := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero (x := Int.fract u)
    ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩
  have hrhs : (-1 : ℝ) ^ (1 + 1) * (2 * Real.pi) ^ (2 * 1) / 2 / ((Nat.factorial (2 * 1)) : ℝ) *
      (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval (Int.fract u) =
      Real.pi ^ 2 * Asymptotics.periodicBernoulli 2 u := by
    have hev : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval (Int.fract u) =
        Asymptotics.periodicBernoulli 2 u := by
      change bernoulliFun 2 (Int.fract u) = _
      rw [bernoulliFun_two, Asymptotics.periodicBernoulli_two_eq]; ring
    rw [hev, show Nat.factorial (2 * 1) = 2 by decide]; ring
  rw [hrhs] at hcos
  have hshift := (hasSum_nat_add_iff' 1).mpr hcos
  simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero,
    one_ne_zero, or_self, not_false_eq_true, zero_pow, div_zero, zero_mul, sub_zero] at hshift
  have hdiv := hshift.div_const (Real.pi ^ 2)
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 Real.pi_ne_zero)] at hdiv
  refine hdiv.congr_fun fun k ↦ ?_
  have hcos_eq : Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * Int.fract u) =
      Real.cos (2 * Real.pi * (k + 1 : ℝ) * u) := by
    have hfrac : Int.fract u = u - (⌊u⌋ : ℤ) := by linarith [Int.floor_add_fract u]
    have harg : 2 * Real.pi * ((k + 1 : ℕ) : ℝ) * Int.fract u =
        2 * Real.pi * (k + 1 : ℝ) * u +
          ((-(⌊u⌋ * ((k + 1 : ℕ) : ℤ)) : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hfrac]; push_cast; ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  rw [hcos_eq]
  push_cast
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hpi_ne, hk_ne]

private lemma hasSum_inv_pi_sq_mul_sq :
    HasSum (fun k : ℕ ↦ (1 : ℂ) / (Real.pi ^ 2 * (k + 1 : ℂ) ^ 2)) (1 / 6 : ℂ) := by
  have h0 := hasSum_periodicBernoulli_two 0
  have hb0 : Asymptotics.periodicBernoulli 2 0 = 1 / 6 := by
    simpa [bernoulli_two] using Asymptotics.periodicBernoulli_intCast 2 0
  simp only [hb0, mul_zero, Real.cos_zero] at h0
  have hc := Complex.hasSum_ofReal.mpr h0
  push_cast at hc
  exact hc

private lemma hasSum_integral_periodicBernoulli_two {s : ℂ} (hs0 : 0 < s.re)
    {N : ℕ} (hN : 1 ≤ N) :
    HasSum (fun k : ℕ ↦
        (1 / (Real.pi ^ 2 * (k + 1 : ℂ) ^ 2)) *
          ∫ u in Set.Ioi (N : ℝ),
            (Real.cos (2 * Real.pi * (k + 1 : ℝ) * u) : ℂ) * (u : ℂ) ^ (-s - 2))
      (∫ u in Set.Ioi (N : ℝ),
        (Asymptotics.periodicBernoulli 2 u : ℂ) * (u : ℂ) ^ (-s - 2)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let F : ℕ → ℝ → ℂ := fun k u ↦
    (1 / (Real.pi ^ 2 * (k + 1 : ℂ) ^ 2)) *
      ((Real.cos (2 * Real.pi * (k + 1 : ℝ) * u) : ℂ) * (u : ℂ) ^ (-s - 2))
  let bound : ℕ → ℝ → ℝ := fun k u ↦
    (1 / (Real.pi ^ 2 * (k + 1 : ℝ) ^ 2)) * u ^ (-s.re - 2)
  have hF_meas : ∀ k : ℕ,
      AEStronglyMeasurable (F k) (volume.restrict (Set.Ioi (N : ℝ))) := fun k ↦ by
    have hc1 : ContinuousOn (fun u : ℝ ↦ (Real.cos (2 * Real.pi * (k + 1 : ℝ) * u) : ℂ))
        (Set.Ioi (N : ℝ)) := by fun_prop
    have hc2 : ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ (-s - 2)) (Set.Ioi (N : ℝ)) :=
      fun u (hu : (N : ℝ) < u) ↦ (Complex.continuousAt_ofReal_cpow_const _ _
        (Or.inr (hN_pos.trans hu).ne')).continuousWithinAt
    exact (continuousOn_const.mul (hc1.mul hc2)).aestronglyMeasurable measurableSet_Ioi
  have hF_bd : ∀ k : ℕ, ∀ᵐ u ∂(volume.restrict (Set.Ioi (N : ℝ))), ‖F k u‖ ≤ bound k u := by
    intro k
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u (hu : (N : ℝ) < u)
    have hu_pos : 0 < u := hN_pos.trans hu
    have hk_norm : ‖(k + 1 : ℂ)‖ = (k + 1 : ℝ) := by
      rw [show (k + 1 : ℂ) = ((k + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    dsimp only [F, bound]
    rw [norm_mul, norm_mul, norm_div, norm_one, norm_mul, norm_pow, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, hk_norm,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos,
      show (-s - 2 : ℂ).re = -s.re - 2 by simp]
    have h1 := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (2 * Real.pi * (k + 1 : ℝ) * u))
      (Real.rpow_nonneg hu_pos.le (-s.re - 2))
    rw [one_mul] at h1
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h_sum_b : ∀ᵐ u ∂(volume.restrict (Set.Ioi (N : ℝ))), Summable fun k ↦ bound k u := by
    filter_upwards with u
    simpa [bound, div_eq_mul_inv] using (hasSum_periodicBernoulli_two 0).summable.mul_right _
  have h_int_sum_b : Integrable (fun u : ℝ ↦ ∑' k : ℕ, bound k u)
      (volume.restrict (Set.Ioi (N : ℝ))) := by
    have h0 := hasSum_periodicBernoulli_two 0
    have hb0 : Asymptotics.periodicBernoulli 2 0 = 1 / 6 := by
      simpa [bernoulli_two] using Asymptotics.periodicBernoulli_intCast 2 0
    rw [hb0] at h0
    have htsum : ∀ u : ℝ, ∑' k : ℕ, bound k u = (1 / 6 : ℝ) * u ^ (-s.re - 2) := fun u ↦ by
      dsimp only [bound]
      rw [tsum_mul_right, show ∑' k : ℕ, 1 / (Real.pi ^ 2 * (k + 1 : ℝ) ^ 2) = 1 / 6 by
        simpa using h0.tsum_eq]
    simp_rw [htsum]
    exact (integrableOn_Ioi_rpow_of_lt (by linarith) hN_pos).const_mul (1 / 6)
  have h_ptwise : ∀ᵐ u ∂(volume.restrict (Set.Ioi (N : ℝ))), HasSum (fun k : ℕ ↦ F k u)
      ((Asymptotics.periodicBernoulli 2 u : ℂ) * (u : ℂ) ^ (-s - 2)) := by
    filter_upwards with u
    refine ((Complex.hasSum_ofReal.mpr (hasSum_periodicBernoulli_two u)).mul_right
      ((u : ℂ) ^ (-s - 2))).congr_fun fun k ↦ ?_
    dsimp only [F]; push_cast; ring
  have hdct := MeasureTheory.hasSum_integral_of_dominated_convergence bound hF_meas hF_bd
    h_sum_b h_int_sum_b h_ptwise
  refine hdct.congr_fun fun k ↦ ?_
  dsimp only [F]; rw [integral_const_mul]

private lemma ibp_cpow_cos_Ioi {s : ℂ} (hs0 : 0 < s.re) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    -(s + 1) * (∫ u in Set.Ioi (N : ℝ),
          (Real.cos (2 * Real.pi * (k + 1 : ℝ) * u) : ℂ) * (u : ℂ) ^ (-s - 2)) -
        (2 * Real.pi * (k + 1 : ℂ)) * (∫ u in Set.Ioi (N : ℝ),
          (u : ℂ) ^ (-s - 1) * (Real.sin (2 * Real.pi * (k + 1 : ℝ) * u) : ℂ)) =
      -(N : ℂ) ^ (-s - 1) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let a_k : ℝ := 2 * Real.pi * (k + 1 : ℝ)
  let G : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (-s - 1) * (Real.cos (a_k * u) : ℂ)
  let G' : ℝ → ℂ := fun u ↦
    -(s + 1) * ((Real.cos (a_k * u) : ℂ) * (u : ℂ) ^ (-s - 2)) -
      (a_k : ℂ) * ((u : ℂ) ^ (-s - 1) * (Real.sin (a_k * u) : ℂ))
  have h_deriv : ∀ u ∈ Set.Ici (N : ℝ), HasDerivAt G (G' u) u := fun u hu ↦ by
    have h1 := hasDerivAt_ofReal_cpow_const (hN_pos.trans_le hu) (-s - 1)
    have hr : HasDerivAt (fun x : ℝ ↦ Real.cos (a_k * x)) (-Real.sin (a_k * u) * a_k) u :=
      (Real.hasDerivAt_cos (a_k * u)).comp u (by simpa using (hasDerivAt_id u).const_mul a_k)
    have h2 : HasDerivAt (fun x : ℝ ↦ (Real.cos (a_k * x) : ℂ))
        ((-a_k * Real.sin (a_k * u) : ℝ) : ℂ) u :=
      hr.ofReal_comp.congr_deriv (by push_cast; ring)
    convert h1.mul h2 using 1
    dsimp only [G']; rw [show -s - 1 - 1 = -s - 2 by ring]; push_cast; ring
  have hcpow_cont : ∀ w : ℂ, ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ w) (Set.Ioi (N : ℝ)) :=
    fun w u (hu : (N : ℝ) < u) ↦ (Complex.continuousAt_ofReal_cpow_const _ _
      (Or.inr (hN_pos.trans hu).ne')).continuousWithinAt
  have hint_cos : IntegrableOn (fun u : ℝ ↦ (Real.cos (a_k * u) : ℂ) * (u : ℂ) ^ (-s - 2))
      (Set.Ioi (N : ℝ)) := by
    have hcont := (by fun_prop : ContinuousOn (fun u : ℝ ↦ (Real.cos (a_k * u) : ℂ))
      (Set.Ioi (N : ℝ))).mul (hcpow_cont (-s - 2))
    refine (integrableOn_Ioi_rpow_of_lt (by linarith : (-s.re - 2 : ℝ) < -1) hN_pos).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u (hu : (N : ℝ) < u)
    have hu_pos : 0 < u := hN_pos.trans hu
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos,
      show (-s - 2 : ℂ).re = -s.re - 2 by simp]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hu_pos.le _) (Real.abs_cos_le_one _)
  have hint_sin : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (-s - 1) * (Real.sin (a_k * u) : ℂ))
      (Set.Ioi (N : ℝ)) := by
    have hcont := (hcpow_cont (-s - 1)).mul (by fun_prop : ContinuousOn
      (fun u : ℝ ↦ (Real.sin (a_k * u) : ℂ)) (Set.Ioi (N : ℝ)))
    refine (integrableOn_Ioi_rpow_of_lt (by linarith : (-s.re - 1 : ℝ) < -1) hN_pos).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u (hu : (N : ℝ) < u)
    have hu_pos : 0 < u := hN_pos.trans hu
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos,
      show (-s - 1 : ℂ).re = -s.re - 1 by simp]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hu_pos.le _) (Real.abs_sin_le_one _)
  have h_tend : Tendsto G atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h_ev : ∀ᶠ u : ℝ in atTop, ‖G u‖ ≤ u ^ (-s.re - 1) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      dsimp only [G]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_real, Real.norm_eq_abs,
        show (-s - 1 : ℂ).re = -s.re - 1 by simp]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hu.le _) (Real.abs_cos_le_one _)
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) h_ev
      (tendsto_rpow_neg_atTop (by linarith : 0 < s.re + 1) |>.congr fun u ↦ by ring_nf)
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' h_deriv
    ((hint_cos.const_mul _).sub (hint_sin.const_mul _)) h_tend
  have hG_N : G N = (N : ℂ) ^ (-s - 1) := by
    dsimp only [G, a_k]
    have hcos_N : Real.cos (2 * Real.pi * (k + 1 : ℝ) * (N : ℝ)) = 1 := by
      have harg : 2 * Real.pi * (k + 1 : ℝ) * (N : ℝ) =
          0 + ((((k + 1) * N : ℕ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_zero]
    rw [hcos_N, Complex.ofReal_one, mul_one, Complex.ofReal_natCast]
  rw [hG_N, zero_sub] at hftc
  have hsplit : ∫ u in Set.Ioi (N : ℝ), G' u =
      -(s + 1) * (∫ u in Set.Ioi (N : ℝ), (Real.cos (a_k * u) : ℂ) * (u : ℂ) ^ (-s - 2)) -
        (a_k : ℂ) * (∫ u in Set.Ioi (N : ℝ), (u : ℂ) ^ (-s - 1) * (Real.sin (a_k * u) : ℂ)) := by
    change ∫ u in Set.Ioi (N : ℝ), (-(s + 1) * ((Real.cos (a_k * u) : ℂ) * (u : ℂ) ^ (-s - 2)) -
        (a_k : ℂ) * ((u : ℂ) ^ (-s - 1) * (Real.sin (a_k * u) : ℂ))) = _
    rw [integral_sub (hint_cos.const_mul _) (hint_sin.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hsplit] at hftc
  have hcoe : (a_k : ℂ) = 2 * Real.pi * (k + 1 : ℂ) := by dsimp only [a_k]; push_cast; ring
  simpa only [a_k, hcoe] using hftc

/-- **Critical-strip Fourier sine-integral expansion of `riemannZeta`**: for every `s : ℂ` with
`0 < s.re < 1` and every `N : ℕ` with `1 ≤ N`, the sine-integral series is summable and
`riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) =`
`(N : ℂ) ^ (1 - s) / (s - 1) - (1 / 2 : ℂ) * (N : ℂ) ^ (-s) +`
`∑' k : ℕ, (s / (Real.pi * (k + 1 : ℂ))) * ∫ u in Set.Ioi (N : ℝ),`
`(u : ℂ) ^ (-s - 1) * (Real.sin (2 * Real.pi * (k + 1 : ℝ) * u) : ℂ)`. -/
theorem riemannZeta_sub_sum_Icc_eq_tsum_sin_integral
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) {N : ℕ} (hN : 1 ≤ N) :
    Summable (fun k : ℕ ↦
        (s / (Real.pi * (k + 1 : ℂ))) *
          ∫ u in Set.Ioi (N : ℝ),
            (u : ℂ) ^ (-s - 1) * (Real.sin (2 * Real.pi * (k + 1 : ℝ) * u) : ℂ)) ∧
      riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) =
        (N : ℂ) ^ (1 - s) / (s - 1) - (1 / 2 : ℂ) * (N : ℂ) ^ (-s) +
          ∑' k : ℕ,
            (s / (Real.pi * (k + 1 : ℂ))) *
              ∫ u in Set.Ioi (N : ℝ),
                (u : ℂ) ^ (-s - 1) * (Real.sin (2 * Real.pi * (k + 1 : ℝ) * u) : ℂ) := by
  have hs_ne1 : s ≠ 1 := fun h ↦ by simp [h] at hs1
  have hem := (riemannZeta_sub_sum_Icc_eq_eulerMaclaurin_two hs0 hs_ne1 hN).2
  have h1 := hasSum_inv_pi_sq_mul_sq.mul_left (s / 2 * (N : ℂ) ^ (-s - 1))
  have h2 := (hasSum_integral_periodicBernoulli_two hs0 hN).mul_left (s * (s + 1) / 2)
  have hdiff := h1.sub h2
  have h_term : ∀ k : ℕ,
      (s / 2 * (N : ℂ) ^ (-s - 1)) * (1 / (Real.pi ^ 2 * (k + 1 : ℂ) ^ 2)) -
        (s * (s + 1) / 2) * ((1 / (Real.pi ^ 2 * (k + 1 : ℂ) ^ 2)) *
          ∫ u in Set.Ioi (N : ℝ),
            (Real.cos (2 * Real.pi * (k + 1 : ℝ) * u) : ℂ) * (u : ℂ) ^ (-s - 2)) =
      (s / (Real.pi * (k + 1 : ℂ))) *
        ∫ u in Set.Ioi (N : ℝ),
          (u : ℂ) ^ (-s - 1) * (Real.sin (2 * Real.pi * (k + 1 : ℝ) * u) : ℂ) := fun k ↦ by
    have hibp := ibp_cpow_cos_Ioi hs0 hN k
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hk_ne : (k + 1 : ℂ) ≠ 0 := by
      rw [show (k + 1 : ℂ) = ((k + 1 : ℕ) : ℂ) by push_cast; rfl]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hmul := congrArg (fun z : ℂ ↦ -(s / (2 * Real.pi ^ 2 * (k + 1 : ℂ) ^ 2)) * z) hibp
    field_simp [hpi_ne, hk_ne] at hmul ⊢
    linear_combination -hmul
  have h_hasSum : HasSum (fun k : ℕ ↦
      (s / (Real.pi * (k + 1 : ℂ))) *
        ∫ u in Set.Ioi (N : ℝ),
          (u : ℂ) ^ (-s - 1) * (Real.sin (2 * Real.pi * (k + 1 : ℝ) * u) : ℂ))
      (s / 12 * (N : ℂ) ^ (-s - 1) -
        s * (s + 1) / 2 * ∫ u in Set.Ioi (N : ℝ),
          (Asymptotics.periodicBernoulli 2 u : ℂ) * (u : ℂ) ^ (-s - 2)) := by
    rw [show (s / 2 * (N : ℂ) ^ (-s - 1)) * (1 / 6 : ℂ) = s / 12 * (N : ℂ) ^ (-s - 1) by ring]
      at hdiff
    exact hdiff.congr_fun fun k ↦ (h_term k).symm
  refine ⟨h_hasSum.summable, ?_⟩
  rw [h_hasSum.tsum_eq]
  linear_combination hem

end PaperLib.RiemannSiegel
