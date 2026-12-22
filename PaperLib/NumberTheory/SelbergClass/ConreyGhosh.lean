module

public import PaperLib.NumberTheory.SelbergClass.ExtendedClass

import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Complex.BorelCaratheodory
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Liouville
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector

/-!
# Conrey–Ghosh Uniqueness of Admissible Gamma Factors

Proves the Conrey–Ghosh (1993) uniqueness theorem for archimedean Gamma factors in the extended
Selberg class $\mathcal{S}^\sharp$: if $F : \mathbb{C} \to \mathbb{C}$ is holomorphic on
$\mathbb{C} \setminus \{1\}$, nonzero somewhere on $\mathrm{Re}(s) > 1$, and satisfies the
strip functional equation for two admissible Gamma factors $g_1$ and $g_2$, then
$g_1(s) = c\,g_2(s)$ identically on $\mathbb{C}$ for a nonzero constant $c \in \mathbb{C}^\times$
with $\omega_2 = \omega_1 \overline{c} / c$.

## Main declarations

* `SelbergClass.GammaFactor.eval_eq_const_mul_of_eqOn_re_pos`: analytic continuation of
  $g_1(s) = c\,g_2(s)$ from $\mathrm{Re}(s) > 0$ to all of $\mathbb{C}$ via entire reciprocals.
* `SelbergClass.HasFunctionalEquation.gammaFactor_eq_const_mul`: Conrey–Ghosh (1993) uniqueness
  of admissible Gamma factors for any function holomorphic away from $s = 1$ and nonzero on
  $\mathrm{Re}(s) > 1$.
* `SelbergClass.ExtendedSelbergFunction.IsExtendedSelbergClass.gammaFactor_eq_const_mul`:
  specialization to elements of the extended Selberg class $\mathcal{S}^\sharp$.
* `SelbergClass.hasFunctionalEquation_zero_any_gammaFactor`,
  `SelbergClass.exists_admissible_not_const_mul`: sharpness witnesses demonstrating necessity of
  the nonvanishing hypothesis $\exists s_0,\, \mathrm{Re}(s_0) > 1 \wedge F(s_0) \ne 0$.

## References

* Jerzy Kaczorowski, Alberto Perelli, *A note on the invariants of the $L$-functions*,
  arXiv:2603.13889 (2026) (source licensed under CC BY 4.0).
-/

public section

open Bornology Complex Filter Set Topology
open scoped ComplexConjugate

namespace SelbergClass

/-! ### 1. Stirling Growth Bounds and Vertical Asymptotics -/

private lemma abs_log_norm_Gamma_le_of_re_ge_half {lam : ℝ} (hlam : 0 < lam) {mu : ℂ}
    (hmu : 0 ≤ mu.re) : ∃ C > (0 : ℝ), ∀ s : ℂ, 1 / 2 ≤ s.re → 1 ≤ ‖s‖ →
      |Real.log ‖Complex.Gamma ((lam : ℂ) * s + mu)‖| ≤ C * ‖s‖ ^ (3 / 2 : ℝ) := by
  let M : ℝ := max (lam + ‖mu‖) 1
  let K : ℝ := |Real.log (lam / 2)| + |Real.log M| + 2
  let C : ℝ := (M + 1 / 2) * K + M * Real.pi + M + |Real.log (2 * Real.pi) / 2| + 4 / lam + 1
  have hM : 1 ≤ M := le_max_right _ _
  have hlamM : lam + ‖mu‖ ≤ M := le_max_left _ _
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨C, by dsimp [C]; positivity, fun s hs_re hs_norm ↦ ?_⟩
  set z : ℂ := (lam : ℂ) * s + mu
  have hz_re_ge : lam / 2 ≤ z.re := by rw [show z.re = lam * s.re + mu.re by simp [z]]; nlinarith
  have hz_re_pos : 0 < z.re := by linarith
  have hz_ne : z ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hz_re_pos; linarith
  have hz_norm_le : ‖z‖ ≤ M * ‖s‖ := (norm_add_le _ _).trans (by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
    nlinarith [norm_nonneg mu])
  have hst : |Real.log ‖Complex.Gamma z‖ - ((z.re - 1 / 2) * Real.log ‖z‖ - z.im * z.arg - z.re +
      Real.log (2 * Real.pi) / 2)| ≤ 2 / ‖z‖ := by
    rw [← TauCeti.stirlingRemainder_re (Or.inl hz_re_pos)]
    have hlt := (Complex.abs_re_le_norm (TauCeti.stirlingRemainder z)).trans_lt
      (TauCeti.norm_stirlingRemainder_lt_of_re_nonneg hz_re_pos.le hz_ne)
    exact hlt.le.trans ((div_le_div_iff₀ (by positivity) (norm_pos_iff.mpr hz_ne)).mpr
      (by linarith [norm_pos_iff.mpr hz_ne]))
  have herr_le : 2 / ‖z‖ ≤ 4 / lam := by
    rw [div_le_div_iff₀ (norm_pos_iff.mpr hz_ne) hlam]
    linarith [hz_re_ge.trans (Complex.re_le_norm z)]
  have h1s : 1 ≤ ‖s‖ ^ (1 / 2 : ℝ) := Real.one_le_rpow hs_norm (by norm_num)
  have hlog_z : |Real.log ‖z‖| ≤ K * ‖s‖ ^ (1 / 2 : ℝ) := by
    by_cases hz1 : ‖z‖ < 1
    · rw [abs_of_neg (Real.log_neg (norm_pos_iff.mpr hz_ne) hz1)]
      exact (by dsimp [K]; linarith [Real.log_le_log (by positivity) (hz_re_ge.trans
        (Complex.re_le_norm z)), neg_le_abs (Real.log (lam / 2)), abs_nonneg (Real.log M)] :
        -Real.log ‖z‖ ≤ K).trans (le_mul_of_one_le_right hK_nn h1s)
    · rw [abs_of_nonneg (Real.log_nonneg (le_of_not_gt hz1))]
      have hsq : Real.log ‖s‖ = 2 * Real.log (‖s‖ ^ (1 / 2 : ℝ)) := by
        rw [Real.log_rpow (zero_lt_one.trans_le hs_norm)]; ring
      have hle := Real.log_le_sub_one_of_pos
        (Real.rpow_pos_of_pos (zero_lt_one.trans_le hs_norm) (1 / 2 : ℝ))
      have hlog_s : Real.log ‖s‖ ≤ 2 * ‖s‖ ^ (1 / 2 : ℝ) := by linarith
      have hM1 := le_mul_of_one_le_right (abs_nonneg (Real.log M)) h1s
      calc Real.log ‖z‖ ≤ Real.log (M * ‖s‖) := Real.log_le_log (by positivity) hz_norm_le
        _ = Real.log M + Real.log ‖s‖ := Real.log_mul (by positivity) (by positivity)
        _ ≤ K * ‖s‖ ^ (1 / 2 : ℝ) := by
            dsimp [K]
            nlinarith [le_abs_self (Real.log M), abs_nonneg (Real.log (lam / 2))]
  have h1_le_32 : 1 ≤ ‖s‖ ^ (3 / 2 : ℝ) := Real.one_le_rpow hs_norm (by norm_num)
  have hs_le_32 : ‖s‖ ≤ ‖s‖ ^ (3 / 2 : ℝ) := (Real.rpow_one ‖s‖).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le hs_norm (by norm_num))
  have hprod_rpow : ‖s‖ * ‖s‖ ^ (1 / 2 : ℝ) = ‖s‖ ^ (3 / 2 : ℝ) := by
    nth_rw 1 [← Real.rpow_one ‖s‖]
    rw [← Real.rpow_add (zero_lt_one.trans_le hs_norm)]
    norm_num
  have hre_z_le : |z.re - 1 / 2| ≤ (M + 1 / 2) * ‖s‖ := by
    have hsub := abs_sub z.re (1 / 2 : ℝ)
    norm_num at hsub
    linarith [Complex.abs_re_le_norm z]
  have hterm1 : |(z.re - 1 / 2) * Real.log ‖z‖| ≤ (M + 1 / 2) * K * ‖s‖ ^ (3 / 2 : ℝ) := by
    rw [abs_mul]
    calc _ ≤ ((M + 1 / 2) * ‖s‖) * (K * ‖s‖ ^ (1 / 2 : ℝ)) :=
          mul_le_mul hre_z_le hlog_z (abs_nonneg _) (by positivity)
      _ = (M + 1 / 2) * K * ‖s‖ ^ (3 / 2 : ℝ) := by rw [← hprod_rpow]; ring
  have hterm2 : |z.im * z.arg| ≤ M * Real.pi * ‖s‖ ^ (3 / 2 : ℝ) := by
    rw [abs_mul]
    calc |z.im| * |z.arg| ≤ ‖z‖ * Real.pi := mul_le_mul (Complex.abs_im_le_norm z)
          (Complex.abs_arg_le_pi z) (abs_nonneg _) (norm_nonneg _)
      _ ≤ M * ‖s‖ * Real.pi := by gcongr
      _ = M * Real.pi * ‖s‖ := by ring
      _ ≤ M * Real.pi * ‖s‖ ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hs_le_32 (mul_nonneg (zero_le_one.trans hM) Real.pi_pos.le)
  have hterm3 : |z.re| ≤ M * ‖s‖ ^ (3 / 2 : ℝ) :=
    (Complex.abs_re_le_norm z).trans (hz_norm_le.trans (by gcongr))
  have htri_all := abs_add_le (Real.log ‖Complex.Gamma z‖ - ((z.re - 1 / 2) * Real.log ‖z‖ -
    z.im * z.arg - z.re + Real.log (2 * Real.pi) / 2))
    ((z.re - 1 / 2) * Real.log ‖z‖ - z.im * z.arg - z.re + Real.log (2 * Real.pi) / 2)
  have herr_scaled : 4 / lam ≤ (4 / lam + 1) * ‖s‖ ^ (3 / 2 : ℝ) :=
    (by linarith [show 0 ≤ 4 / lam by positivity] : 4 / lam ≤ (4 / lam + 1) * 1).trans (by gcongr)
  simp only [sub_add_cancel] at htri_all
  dsimp [C]
  nlinarith [hst.trans herr_le,
    le_mul_of_one_le_right (abs_nonneg (Real.log (2 * Real.pi) / 2)) h1_le_32,
    abs_add_le ((z.re - 1 / 2) * Real.log ‖z‖ - z.im * z.arg - z.re) (Real.log (2 * Real.pi) / 2),
    abs_sub ((z.re - 1 / 2) * Real.log ‖z‖ - z.im * z.arg) z.re,
    abs_sub ((z.re - 1 / 2) * Real.log ‖z‖) (z.im * z.arg)]

private lemma log_norm_eval_eq_sum {g : GammaFactor} (hg : g.IsAdmissible) {s : ℂ}
    (hs : 0 < s.re) : Real.log ‖g.eval s‖ = s.re * Real.log g.conductor +
      (g.factors.map fun p ↦ Real.log ‖Complex.Gamma ((p.1 : ℂ) * s + p.2)‖).sum := by
  have hprod_pos : ∀ p ∈ g.factors, Complex.Gamma ((p.1 : ℂ) * s + p.2) ≠ 0 := fun p hp ↦
    Complex.Gamma_ne_zero_of_re_pos (by
      simpa using add_pos_of_pos_of_nonneg (mul_pos (hg.scale_pos hp) hs) (hg.shift_re_nonneg hp))
  have hprod_ne : ‖(g.factors.map fun p ↦ Complex.Gamma ((p.1 : ℂ) * s + p.2)).prod‖ ≠ 0 :=
    norm_ne_zero_iff.mpr fun hz ↦ by
      rw [Multiset.prod_eq_zero_iff] at hz
      obtain ⟨p, hp, hp0⟩ := Multiset.mem_map.mp hz
      exact hprod_pos p hp hp0
  have hcond_ne : ‖(g.conductor : ℂ) ^ s‖ ≠ 0 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hg.conductor_pos]
    exact (Real.rpow_pos_of_pos hg.conductor_pos _).ne'
  rw [GammaFactor.eval_def, norm_mul, Real.log_mul hcond_ne hprod_ne,
    Complex.norm_cpow_eq_rpow_re_of_pos hg.conductor_pos, Real.log_rpow hg.conductor_pos]
  congr 1
  generalize g.factors = m at hprod_pos
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
    have hm_ne : ‖(m.map fun q ↦ Complex.Gamma ((q.1 : ℂ) * s + q.2)).prod‖ ≠ 0 :=
      norm_ne_zero_iff.mpr fun hz ↦ by
        rw [Multiset.prod_eq_zero_iff] at hz
        obtain ⟨q, hq, hq0⟩ := Multiset.mem_map.mp hz
        exact hprod_pos q (Multiset.mem_cons_of_mem hq) hq0
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr (hprod_pos p (Multiset.mem_cons_self _ _))) hm_ne,
      Multiset.map_cons, Multiset.sum_cons, ih fun q hq ↦ hprod_pos q (Multiset.mem_cons_of_mem hq)]

private lemma exists_bound_abs_log_norm_eval_of_re_ge_half {g : GammaFactor} (hg : g.IsAdmissible) :
    ∃ C > (0 : ℝ), ∀ s : ℂ, 1 / 2 ≤ s.re → 1 ≤ ‖s‖ →
      |Real.log ‖g.eval s‖| ≤ C * ‖s‖ ^ (3 / 2 : ℝ) := by
  have hfactors : ∃ C₀ > (0 : ℝ), ∀ s : ℂ, 1 / 2 ≤ s.re → 1 ≤ ‖s‖ →
      |(g.factors.map fun p ↦ Real.log ‖Complex.Gamma ((p.1 : ℂ) * s + p.2)‖).sum| ≤
        C₀ * ‖s‖ ^ (3 / 2 : ℝ) := by
    have hmem : ∀ p ∈ g.factors, 0 < p.1 ∧ 0 ≤ p.2.re := fun p hp ↦
      ⟨hg.scale_pos hp, hg.shift_re_nonneg hp⟩
    generalize g.factors = m at hmem
    induction m using Multiset.induction_on with
    | empty => exact ⟨1, zero_lt_one, fun s _ _ ↦ by simp [Real.rpow_nonneg (norm_nonneg s)]⟩
    | cons p m ih =>
      obtain ⟨C₁, _, h1⟩ := abs_log_norm_Gamma_le_of_re_ge_half
        (hmem p (Multiset.mem_cons_self _ _)).1 (hmem p (Multiset.mem_cons_self _ _)).2
      obtain ⟨C₂, _, h2⟩ := ih fun q hq ↦ hmem q (Multiset.mem_cons_of_mem hq)
      refine ⟨C₁ + C₂, by positivity, fun s hs_re hs_norm ↦ ?_⟩
      rw [Multiset.map_cons, Multiset.sum_cons]
      linarith [abs_add_le (Real.log ‖Complex.Gamma ((p.1 : ℂ) * s + p.2)‖)
        (m.map fun q ↦ Real.log ‖Complex.Gamma ((q.1 : ℂ) * s + q.2)‖).sum,
        h1 s hs_re hs_norm, h2 s hs_re hs_norm]
  obtain ⟨C₀, _, h0⟩ := hfactors
  refine ⟨|Real.log g.conductor| + C₀, by positivity, fun s hs_re hs_norm ↦ ?_⟩
  rw [log_norm_eval_eq_sum hg (by linarith)]
  have h1 : |s.re| ≤ ‖s‖ ^ (3 / 2 : ℝ) := (Complex.abs_re_le_norm s).trans
    ((Real.rpow_one ‖s‖).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hs_norm (by norm_num)))
  have hcond : |s.re * Real.log g.conductor| ≤ |Real.log g.conductor| * ‖s‖ ^ (3 / 2 : ℝ) := by
    rw [abs_mul, mul_comm |Real.log g.conductor|]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  linarith [abs_add_le (s.re * Real.log g.conductor)
    (g.factors.map fun p ↦ Real.log ‖Complex.Gamma ((p.1 : ℂ) * s + p.2)‖).sum,
    h0 s hs_re hs_norm]

private lemma tendsto_log_norm_Gamma_vertical_div {lam : ℝ} (hlam : 0 < lam) {mu : ℂ}
    (hmu : 0 ≤ mu.re) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : Tendsto (fun u : ℝ ↦
      Real.log ‖Complex.Gamma ((lam : ℂ) * (1 / 2 + (σ * u : ℂ) * Complex.I) + mu)‖ / u)
      atTop (𝓝 (-(Real.pi / 2) * lam)) := by
  let z : ℝ → ℂ := fun u ↦ (lam : ℂ) * (1 / 2 + (σ * u : ℂ) * Complex.I) + mu
  have hz_re (u : ℝ) : (z u).re = lam / 2 + mu.re := by simp [z]; ring
  have hz_im (u : ℝ) : (z u).im = lam * σ * u + mu.im := by simp [z]; ring
  have hz_re_pos (u : ℝ) : 0 < (z u).re := by rw [hz_re]; linarith
  have hz_ne (u : ℝ) : z u ≠ 0 := fun h ↦ by
    have := hz_re_pos u; rw [h, Complex.zero_re] at this; linarith
  have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hnorm_div : Tendsto (fun u : ℝ ↦ ‖z u‖ / u) atTop (𝓝 lam) := by
    have ht1 : Tendsto (fun u : ℝ ↦ ((lam / 2 + mu.re) / u) ^ 2) atTop (𝓝 (0 ^ 2)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).pow 2
    have ht2 : Tendsto (fun u : ℝ ↦ (lam * σ + mu.im / u) ^ 2) atTop (𝓝 ((lam * σ) ^ 2)) := by
      simpa using ((tendsto_const_nhds (x := lam * σ)).add
        ((tendsto_const_nhds (x := mu.im)).div_atTop tendsto_id)).pow 2
    have hsqrt := (ht1.add ht2).sqrt
    rw [show Real.sqrt (0 ^ 2 + (lam * σ) ^ 2) = lam by
      rw [zero_pow two_ne_zero, zero_add, mul_pow, hσ_sq, mul_one, Real.sqrt_sq hlam.le]] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    calc Real.sqrt (((lam / 2 + mu.re) / u) ^ 2 + (lam * σ + mu.im / u) ^ 2)
        = Real.sqrt (((z u).re ^ 2 + (z u).im ^ 2) / u ^ 2) := by
          rw [hz_re, hz_im]; congr 1; field_simp [hu.ne']
      _ = ‖z u‖ / u := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_sq hu.le, Complex.norm_def,
            Complex.normSq_apply, sq, sq]
  have him_div : Tendsto (fun u : ℝ ↦ (z u).im / u) atTop (𝓝 (lam * σ)) := by
    have h : Tendsto (fun u : ℝ ↦ lam * σ + mu.im / u) atTop (𝓝 (lam * σ)) := by
      simpa using (tendsto_const_nhds (x := lam * σ)).add
        ((tendsto_const_nhds (x := mu.im)).div_atTop tendsto_id)
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [hz_im, add_div, mul_div_cancel_right₀ _ hu.ne']
  have harg : Tendsto (fun u : ℝ ↦ (z u).arg) atTop (𝓝 (σ * (Real.pi / 2))) := by
    have hsin : Tendsto (fun u : ℝ ↦ (z u).im / ‖z u‖) atTop (𝓝 σ) := by
      have hdiv := him_div.div hnorm_div hlam.ne'
      rw [mul_div_cancel_left₀ σ hlam.ne'] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      rw [Pi.div_def]; field_simp [hu.ne']
    have harcsin := (Real.continuous_arcsin.tendsto σ).comp hsin
    rw [show Real.arcsin σ = σ * (Real.pi / 2) by
      rcases hσ with rfl | rfl <;> simp [Real.arcsin_neg]] at harcsin
    refine harcsin.congr fun u ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← Complex.sin_arg]
    exact Real.arcsin_sin (Complex.neg_pi_div_two_le_arg_iff.mpr (Or.inl (hz_re_pos u).le))
      (Complex.arg_le_pi_div_two_iff.mpr (Or.inl (hz_re_pos u).le))
  have hnorm_top : Tendsto (fun u : ℝ ↦ ‖z u‖) atTop atTop :=
    (Filter.Tendsto.pos_mul_atTop hlam hnorm_div tendsto_id).congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu; simp [hu.ne'])
  have hlog_div : Tendsto (fun u : ℝ ↦ Real.log ‖z u‖ / u) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ Real.log ‖z u‖ / ‖z u‖) atTop (𝓝 0) :=
      ((isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero.comp hnorm_top).congr fun u ↦ by
        simp [Function.comp_apply]
    simpa [mul_zero] using (h1.mul hnorm_div).congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hnorm_top.eventually_gt_atTop 0] with u hu hzn
      field_simp [hu.ne', hzn.ne'])
  have herr_div : Tendsto (fun u : ℝ ↦ (Real.log ‖Complex.Gamma (z u)‖ - (((z u).re - 1 / 2) *
      Real.log ‖z u‖ - (z u).im * (z u).arg - (z u).re + Real.log (2 * Real.pi) / 2)) / u) atTop
      (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
      norm_nonneg _) ?_ (by simpa using ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
        hnorm_top).div_atTop tendsto_id))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hst : |Real.log ‖Complex.Gamma (z u)‖ - (((z u).re - 1 / 2) * Real.log ‖z u‖ -
        (z u).im * (z u).arg - (z u).re + Real.log (2 * Real.pi) / 2)| ≤ 2 / ‖z u‖ := by
      rw [← TauCeti.stirlingRemainder_re (Or.inl (hz_re_pos u))]
      have hlt := (Complex.abs_re_le_norm (TauCeti.stirlingRemainder (z u))).trans_lt
        (TauCeti.norm_stirlingRemainder_lt_of_re_nonneg (hz_re_pos u).le (hz_ne u))
      exact hlt.le.trans ((div_le_div_iff₀ (mul_pos (by norm_num) (norm_pos_iff.mpr (hz_ne u)))
        (norm_pos_iff.mpr (hz_ne u))).mpr (by linarith [norm_pos_iff.mpr (hz_ne u)]))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hu]
    exact div_le_div_of_nonneg_right hst hu.le
  have hmain_div : Tendsto (fun u : ℝ ↦ (((z u).re - 1 / 2) * Real.log ‖z u‖ -
      (z u).im * (z u).arg - (z u).re + Real.log (2 * Real.pi) / 2) / u)
      atTop (𝓝 (-(Real.pi / 2) * lam)) := by
    have ht1 : Tendsto (fun u : ℝ ↦ (lam / 2 + mu.re - 1 / 2) * (Real.log ‖z u‖ / u))
        atTop (𝓝 0) := by simpa using hlog_div.const_mul _
    have ht3 : Tendsto (fun u : ℝ ↦ (-(lam / 2 + mu.re) + Real.log (2 * Real.pi) / 2) / u) atTop
        (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have hlim := (ht1.sub (him_div.mul harg)).add ht3
    rw [show 0 - lam * σ * (σ * (Real.pi / 2)) + 0 = -(Real.pi / 2) * lam by
      calc _ = -lam * σ ^ 2 * (Real.pi / 2) := by ring
        _ = -(Real.pi / 2) * lam := by rw [hσ_sq]; ring] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [hz_re]; field_simp [hu.ne']; ring
  have hsum_eq : ∀ u : ℝ, (Real.log ‖Complex.Gamma (z u)‖ - (((z u).re - 1 / 2) *
        Real.log ‖z u‖ - (z u).im * (z u).arg - (z u).re + Real.log (2 * Real.pi) / 2)) / u +
      (((z u).re - 1 / 2) * Real.log ‖z u‖ - (z u).im * (z u).arg - (z u).re +
        Real.log (2 * Real.pi) / 2) / u = Real.log ‖Complex.Gamma
        ((lam : ℂ) * (1 / 2 + (σ * u : ℂ) * Complex.I) + mu)‖ / u := fun u ↦ by dsimp only [z]; ring
  simpa using (herr_div.add hmain_div).congr hsum_eq

private lemma tendsto_log_norm_eval_vertical_div {g : GammaFactor} (hg : g.IsAdmissible)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Tendsto (fun u : ℝ ↦ Real.log ‖g.eval (1 / 2 + (σ * u : ℂ) * Complex.I)‖ / u)
      atTop (𝓝 (-(Real.pi / 4) * g.degree)) := by
  have hfactors : Tendsto (fun u : ℝ ↦ (g.factors.map fun p ↦ Real.log ‖Complex.Gamma
      ((p.1 : ℂ) * (1 / 2 + (σ * u : ℂ) * Complex.I) + p.2)‖).sum / u)
      atTop (𝓝 (-(Real.pi / 2) * (g.factors.map (·.1)).sum)) := by
    have hmem : ∀ p ∈ g.factors, 0 < p.1 ∧ 0 ≤ p.2.re := fun p hp ↦
      ⟨hg.scale_pos hp, hg.shift_re_nonneg hp⟩
    generalize g.factors = m at hmem
    induction m using Multiset.induction_on with
    | empty => simp
    | cons p m ih =>
      have hp := hmem p (Multiset.mem_cons_self _ _)
      simpa [add_div, mul_add] using (tendsto_log_norm_Gamma_vertical_div hp.1 hp.2 hσ).add
        (ih fun q hq ↦ hmem q (Multiset.mem_cons_of_mem hq))
  have hcond : Tendsto (fun u : ℝ ↦
      ((1 / 2 + (σ * u : ℂ) * Complex.I).re * Real.log g.conductor) / u) atTop (𝓝 0) := by
    simpa [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.I_im] using
      (tendsto_const_nhds (x := 1 / 2 * Real.log g.conductor)).div_atTop tendsto_id
  have htot := hcond.add hfactors
  rw [show 0 + -(Real.pi / 2) * (g.factors.map (·.1)).sum =
    -(Real.pi / 4) * g.degree by rw [GammaFactor.degree_def]; ring] at htot
  refine htot.congr fun u ↦ ?_
  rw [log_norm_eval_eq_sum hg (by simp), add_div]

private lemma isLittleO_norm_rpow_three_halves_sq :
    (fun s : ℂ ↦ ‖s‖ ^ (3 / 2 : ℝ)) =o[cobounded ℂ] fun s : ℂ ↦ s ^ 2 := by
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  have htend : Tendsto (fun s : ℂ ↦ ‖s‖ ^ (-1 / 2 : ℝ)) (cobounded ℂ) (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_norm_cobounded_atTop).congr fun s ↦ by norm_num
  filter_upwards [eventually_cobounded_le_norm 1, htend.eventually (gt_mem_nhds hε)] with s hs1 hsε
  have hs0 : 0 < ‖s‖ := zero_lt_one.trans_le hs1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _), norm_pow]
  calc ‖s‖ ^ (3 / 2 : ℝ) = ‖s‖ ^ (-1 / 2 : ℝ) * ‖s‖ ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hs0]; norm_num
    _ ≤ ε * ‖s‖ ^ (2 : ℕ) := by gcongr

/-! ### 2. Analytic Continuation and Conrey–Ghosh Theorem -/

/-- If two admissible Gamma factors satisfy $g_1(s) = c\,g_2(s)$ on $\mathrm{Re}(s) > 0$ for a
nonzero constant $c \in \mathbb{C}^\times$, then $g_1(s) = c\,g_2(s)$ holds for every
$s \in \mathbb{C}$ (including poles, where both sides vanish). -/
theorem GammaFactor.eval_eq_const_mul_of_eqOn_re_pos {g₁ g₂ : GammaFactor} (hg₁ : g₁.IsAdmissible)
    (hg₂ : g₂.IsAdmissible) {c : ℂ} (hc : c ≠ 0)
    (heq : ∀ s : ℂ, 0 < s.re → g₁.eval s = c * g₂.eval s) (s : ℂ) :
    g₁.eval s = c * g₂.eval s := by
  have hinv_eq : ∀ z : ℂ, (g₂.eval z)⁻¹ = c * (g₁.eval z)⁻¹ := fun z ↦ congrFun
    ((analyticOnNhd_univ_iff_differentiable.mpr (GammaFactor.differentiable_inv_eval
        hg₂.conductor_pos)).eq_of_eventuallyEq (analyticOnNhd_univ_iff_differentiable.mpr
        ((GammaFactor.differentiable_inv_eval hg₁.conductor_pos).const_mul c)) (by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (by simp : (0 : ℝ) < (1 : ℂ).re)] with w hw
        rw [heq w hw, mul_inv, ← mul_assoc, mul_inv_cancel₀ hc, one_mul])) z
  have hinv := congr_arg Inv.inv (hinv_eq s)
  simp only [inv_inv, mul_inv] at hinv
  calc g₁.eval s = c * (c⁻¹ * g₁.eval s) := by rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    _ = c * g₂.eval s := by rw [← hinv]

private lemma exists_entire_ratio_of_hasFunctionalEquation {F : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ F {1}ᶜ) (hne : ∃ s : ℂ, 1 < s.re ∧ F s ≠ 0)
    {g₁ g₂ : GammaFactor} (hg₁ : g₁.IsAdmissible) (hg₂ : g₂.IsAdmissible)
    (hfe₁ : HasFunctionalEquation F g₁) (hfe₂ : HasFunctionalEquation F g₂) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ s, G s ≠ 0) ∧
      (∀ s, 0 < s.re → G s = g₁.eval s / g₂.eval s) ∧
      (∀ s, G s = (g₁.omega / g₂.omega) * starRingEnd ℂ (G (1 - starRingEnd ℂ s))) := by
  let U_strip : Set ℂ := {s : ℂ | 0 < s.re ∧ s.re < 1}
  have hU_open : IsOpen U_strip := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hU_sub : U_strip ⊆ {(1 : ℂ)}ᶜ := fun s hs h1 ↦ by
    dsimp [U_strip] at hs
    rw [Set.mem_singleton_iff] at h1
    rw [h1, Complex.one_re] at hs
    linarith
  have hhalf : (1 / 2 : ℂ) ∈ U_strip := by
    have hre : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
    exact ⟨by linarith, by linarith⟩
  have hz₀_ex : ∃ z₀ ∈ U_strip, F z₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hzero := (hdiff.analyticOnNhd
      isOpen_compl_singleton).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (isConnected_compl_singleton_of_one_lt_rank
          (by rw [Complex.rank_real_complex]; norm_num) (1 : ℂ)).isPreconnected
        (hU_sub hhalf) (Filter.eventually_of_mem (hU_open.mem_nhds hhalf) hnone)
    obtain ⟨s₀, hs₀, hFs₀⟩ := hne
    exact hFs₀ (hzero fun h ↦ by
      rw [Set.mem_singleton_iff] at h; rw [h, Complex.one_re] at hs₀; linarith)
  obtain ⟨z₀, hz₀, hFz₀⟩ := hz₀_ex
  let G₁ : ℂ → ℂ := fun s ↦ g₁.eval s / g₂.eval s
  let G₂ : ℂ → ℂ := fun s ↦ (g₁.omega / g₂.omega) * (g₁.conjEval (1 - s) / g₂.conjEval (1 - s))
  have hG₁_diff : DifferentiableOn ℂ G₁ {s : ℂ | 0 < s.re} :=
    hg₁.differentiableOn_eval_re_pos.div hg₂.differentiableOn_eval_re_pos
      fun _ hs ↦ hg₂.eval_ne_zero_of_re_pos hs
  have hG₂_diff : DifferentiableOn ℂ G₂ {s : ℂ | s.re < 1} := by
    have hmap : MapsTo (fun s : ℂ ↦ 1 - s) {s : ℂ | s.re < 1} {s : ℂ | 0 < s.re} :=
      fun s hs ↦ by simp only [Set.mem_ofPred_eq, Complex.sub_re, Complex.one_re] at hs ⊢; linarith
    exact ((hg₁.differentiableOn_conjEval_re_pos.comp (by fun_prop) hmap).div
      (hg₂.differentiableOn_conjEval_re_pos.comp (by fun_prop) hmap)
      fun _ hs ↦ hg₂.conjEval_ne_zero_of_re_pos (hmap hs)).const_mul _
  have hstrip_eq : EqOn G₁ G₂ U_strip := by
    have hev : G₁ =ᶠ[𝓝 z₀] G₂ := by
      filter_upwards [hU_open.mem_nhds hz₀, (hdiff.continuousOn.continuousAt
        (isOpen_compl_singleton.mem_nhds (hU_sub hz₀))).eventually_ne hFz₀] with s hs hFs
      dsimp [U_strip] at hs
      have h1 := (hasFunctionalEquation_def _ _).mp hfe₁ s hs.1 hs.2
      have h2 := (hasFunctionalEquation_def _ _).mp hfe₂ s hs.1 hs.2
      have hg₁_ne := hg₁.eval_ne_zero_of_re_pos hs.1
      have hg₂_ne := hg₂.eval_ne_zero_of_re_pos hs.1
      have hc₂_ne := hg₂.conjEval_ne_zero_of_re_pos (s := 1 - s) (by
        simp only [Complex.sub_re, Complex.one_re]; linarith [hs.2])
      have hFconj_ne : starRingEnd ℂ (F (1 - starRingEnd ℂ s)) ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at h1; exact mul_ne_zero hg₁_ne hFs h1
      have hcross : g₁.eval s * (g₂.omega * g₂.conjEval (1 - s)) =
          g₂.eval s * (g₁.omega * g₁.conjEval (1 - s)) := mul_right_cancel₀
        (mul_ne_zero hFs hFconj_ne) (by calc
          _ = (g₁.eval s * F s) * (g₂.omega * g₂.conjEval (1 - s) *
                starRingEnd ℂ (F (1 - starRingEnd ℂ s))) := by ring
          _ = (g₂.eval s * F s) * (g₁.omega * g₁.conjEval (1 - s) *
                starRingEnd ℂ (F (1 - starRingEnd ℂ s))) := by rw [h1, h2]; ring
          _ = _ := by ring)
      dsimp [G₁, G₂]
      field_simp [hg₂_ne, hg₂.omega_ne_zero, hc₂_ne]
      linear_combination hcross
    exact ((hG₁_diff.mono (fun _ h ↦ h.1 : U_strip ⊆ {s | 0 < s.re})).analyticOnNhd
      hU_open).eqOn_of_preconnected_of_eventuallyEq ((hG₂_diff.mono (fun _ h ↦ h.2 :
        U_strip ⊆ {s | s.re < 1})).analyticOnNhd hU_open)
      ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected hz₀ hev
  let G : ℂ → ℂ := fun s ↦ if 0 < s.re then G₁ s else G₂ s
  have hG_pos : EqOn G G₁ {s : ℂ | 0 < s.re} := fun _ hs ↦ ite_eq_left hs
  have hG_lt : EqOn G G₂ {s : ℂ | s.re < 1} := fun s hs ↦ by
    by_cases h0 : 0 < s.re <;>
      [exact (ite_eq_left h0).trans (hstrip_eq ⟨h0, hs⟩); exact ite_eq_right h0]
  have hG_diff : Differentiable ℂ G := fun s ↦ by
    by_cases h0 : 0 < s.re
    · exact (hG₁_diff.congr hG_pos).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds h0)
    · exact (hG₂_diff.congr hG_lt).differentiableAt ((isOpen_lt Complex.continuous_re
        continuous_const).mem_nhds (by change s.re < 1; linarith [not_lt.mp h0]))
  have hG_ne : ∀ s : ℂ, G s ≠ 0 := fun s ↦ by
    by_cases h0 : 0 < s.re
    · rw [hG_pos h0]
      exact div_ne_zero (hg₁.eval_ne_zero_of_re_pos h0) (hg₂.eval_ne_zero_of_re_pos h0)
    · rw [hG_lt (by change s.re < 1; linarith [not_lt.mp h0])]
      have hcs : 0 < (1 - s).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
      exact mul_ne_zero (div_ne_zero hg₁.omega_ne_zero hg₂.omega_ne_zero)
        (div_ne_zero (hg₁.conjEval_ne_zero_of_re_pos hcs) (hg₂.conjEval_ne_zero_of_re_pos hcs))
  have hG_fe : ∀ s : ℂ, G s = (g₁.omega / g₂.omega) * starRingEnd ℂ (G (1 - starRingEnd ℂ s)) := by
    have hR_diff : Differentiable ℂ
        (fun s ↦ (g₁.omega / g₂.omega) * starRingEnd ℂ (G (1 - starRingEnd ℂ s))) :=
      Differentiable.const_mul (fun s ↦ differentiableAt_conj_conj_iff.mpr
        ((hG_diff.comp (differentiable_const 1 |>.sub differentiable_id)) (starRingEnd ℂ s))) _
    have hev : G =ᶠ[𝓝 (1 / 2 : ℂ)]
        fun s ↦ (g₁.omega / g₂.omega) * starRingEnd ℂ (G (1 - starRingEnd ℂ s)) := by
      filter_upwards [hU_open.mem_nhds hhalf] with s hs
      dsimp [U_strip] at hs
      rw [hG_lt hs.2, hG_pos (by simp; linarith [hs.2])]
      dsimp [G₁, G₂]
      simp only [GammaFactor.conjEval_def, map_div₀, map_sub, map_one]
    exact fun s ↦ congrFun ((analyticOnNhd_univ_iff_differentiable.mpr hG_diff).eq_of_eventuallyEq
      (analyticOnNhd_univ_iff_differentiable.mpr hR_diff) hev) s
  exact ⟨G, hG_diff, hG_ne, fun s hs ↦ hG_pos hs, hG_fe⟩

private lemma exists_affine_log_of_entire_ratio {g₁ g₂ : GammaFactor} (hg₁ : g₁.IsAdmissible)
    (hg₂ : g₂.IsAdmissible) {G : ℂ → ℂ} (hG_diff : Differentiable ℂ G) (hG_ne : ∀ s, G s ≠ 0)
    (hG_pos : ∀ s, 0 < s.re → G s = g₁.eval s / g₂.eval s)
    (hG_fe : ∀ s, G s = (g₁.omega / g₂.omega) * starRingEnd ℂ (G (1 - starRingEnd ℂ s))) :
    ∃ a b : ℂ, ∀ s : ℂ, Complex.exp (b + a * s) = G s := by
  have hU_sc : IsSimplyConnected (Set.univ : Set ℂ) :=
    have : ContractibleSpace (Set.univ : Set ℂ) :=
      Convex.contractibleSpace convex_univ Set.univ_nonempty
    SimplyConnectedSpace.ofContractible _
  obtain ⟨L, hL_diff, hL_exp⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hU_sc isOpen_univ
    hG_diff.differentiableOn (by rintro ⟨s, -, hs⟩; exact hG_ne s hs)
  rw [differentiableOn_univ] at hL_diff
  have hL_eq : ∀ s : ℂ, Complex.exp (L s) = G s := fun s ↦ hL_exp (Set.mem_univ s)
  obtain ⟨C₁, _, hbd₁⟩ := exists_bound_abs_log_norm_eval_of_re_ge_half hg₁
  obtain ⟨C₂, _, hbd₂⟩ := exists_bound_abs_log_norm_eval_of_re_ge_half hg₂
  let C_half : ℝ := C₁ + C₂
  have hbd_half : ∀ s : ℂ, 1 / 2 ≤ s.re → 1 ≤ ‖s‖ → |(L s).re| ≤ C_half * ‖s‖ ^ (3 / 2 : ℝ) :=
    fun s hs_re hs_norm ↦ by
      rw [show (L s).re = Real.log ‖G s‖ by rw [← hL_eq s, Complex.norm_exp, Real.log_exp],
        hG_pos s (by linarith), norm_div, Real.log_div (norm_pos_iff.mpr
          (hg₁.eval_ne_zero_of_re_pos (by linarith))).ne'
          (norm_pos_iff.mpr (hg₂.eval_ne_zero_of_re_pos (by linarith))).ne']
      linarith [abs_sub (Real.log ‖g₁.eval s‖) (Real.log ‖g₂.eval s‖),
        hbd₁ s hs_re hs_norm, hbd₂ s hs_re hs_norm]
  let C : ℝ := max (C_half * (2 : ℝ) ^ (3 / 2 : ℝ)) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbd_all : ∀ s : ℂ, 2 ≤ ‖s‖ → (L s).re ≤ C * ‖s‖ ^ (3 / 2 : ℝ) := fun s hs2 ↦ by
    by_cases hs_re : 1 / 2 ≤ s.re
    · have h1 : C_half ≤ C := (le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow (by norm_num) (by norm_num))).trans (le_max_left _ _)
      exact (le_abs_self _).trans ((hbd_half s hs_re (by linarith)).trans (by gcongr))
    · set s' : ℂ := 1 - starRingEnd ℂ s
      have hs'_ge1 : 1 ≤ ‖s'‖ := by
        have h1 := norm_sub_norm_le (starRingEnd ℂ s) (1 : ℂ)
        rw [norm_sub_rev, Complex.norm_conj, norm_one] at h1
        linarith
      have hnorm_G : ‖G s‖ = ‖G s'‖ := by
        rw [hG_fe s, norm_mul, norm_div, hg₁.norm_omega, hg₂.norm_omega, div_one, one_mul,
          Complex.norm_conj]
      rw [show (L s).re = (L s').re by
        rw [← Real.log_exp (L s).re, ← Complex.norm_exp, hL_eq s, hnorm_G, ← hL_eq s',
          Complex.norm_exp, Real.log_exp]]
      calc (L s').re ≤ |(L s').re| := le_abs_self _
        _ ≤ C_half * ‖s'‖ ^ (3 / 2 : ℝ) :=
            hbd_half s' (by simp [s']; linarith [not_le.mp hs_re]) hs'_ge1
        _ ≤ C_half * (2 * ‖s‖) ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
            (norm_nonneg _) ((norm_sub_le (1 : ℂ) (starRingEnd ℂ s)).trans (by simp; linarith))
            (by norm_num)) (by positivity)
        _ = (C_half * (2 : ℝ) ^ (3 / 2 : ℝ)) * ‖s‖ ^ (3 / 2 : ℝ) := by
            rw [Real.mul_rpow zero_le_two (norm_nonneg _)]; ring
        _ ≤ C * ‖s‖ ^ (3 / 2 : ℝ) := by gcongr; exact le_max_left _ _
  have hH_bigO : (fun s : ℂ ↦ (C : ℂ)⁻¹ * L s) =O[cobounded ℂ] fun s ↦ ‖s‖ ^ (3 / 2 : ℝ) := by
    refine (hL_diff.const_mul (C : ℂ)⁻¹).isBigO_of_cexp_isBigO (p := 3 / 2) (by norm_num) ?_
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_cobounded_le_norm 2] with s hs2
    rw [Complex.norm_exp, Real.norm_eq_abs, Real.abs_exp, one_mul, Real.exp_le_exp,
      show ((C : ℂ)⁻¹ * L s).re = C⁻¹ * (L s).re from by
        rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]]
    exact (inv_mul_le_iff₀ hC_pos).mpr (hbd_all s hs2)
  have hL_bigO : L =O[cobounded ℂ] fun s : ℂ ↦ ‖s‖ ^ (3 / 2 : ℝ) :=
    (hH_bigO.const_mul_left (C : ℂ)).congr_left fun s ↦ by
      rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hC_pos.ne'), one_mul]
  have hL_aff := hL_diff.eq_affine_of_isLittleO_sq
    (hL_bigO.trans_isLittleO isLittleO_norm_rpow_three_halves_sq)
  exact ⟨deriv L 0, L 0, fun s ↦ by rw [← hL_aff s, hL_eq s]⟩

private lemma affine_exponent_eq_zero {g₁ g₂ : GammaFactor} (hg₁ : g₁.IsAdmissible)
    (hg₂ : g₂.IsAdmissible) {G : ℂ → ℂ} (hG_ne : ∀ s, G s ≠ 0)
    (hG_pos : ∀ s, 0 < s.re → G s = g₁.eval s / g₂.eval s)
    (hG_fe : ∀ s, G s = (g₁.omega / g₂.omega) * starRingEnd ℂ (G (1 - starRingEnd ℂ s)))
    {a b : ℂ} (hG_exp : ∀ s : ℂ, Complex.exp (b + a * s) = G s) : a = 0 := by
  have ha_re : a.re = 0 := by
    have h1 : HasDerivAt G (G 0 * a) 0 := by
      rw [show G = fun s ↦ Complex.exp (b + a * s) from funext fun s ↦ (hG_exp s).symm]
      simpa [mul_comm (Complex.exp _) a] using (((hasDerivAt_id' (0 : ℂ)).const_mul a).const_add
        b).cexp
    have h2 : HasDerivAt G (G 0 * (-starRingEnd ℂ a)) 0 := by
      have heq : G = fun s ↦ (g₁.omega / g₂.omega) * Complex.exp (starRingEnd ℂ b +
          starRingEnd ℂ a * (1 - s)) := funext fun s ↦ (by
        rw [hG_fe s, ← hG_exp (1 - starRingEnd ℂ s), ← Complex.exp_conj]
        simp [map_add, map_mul, map_sub, map_one])
      rw [heq]
      have hd : HasDerivAt (fun s : ℂ ↦ starRingEnd ℂ b + starRingEnd ℂ a * (1 - s))
          (-starRingEnd ℂ a) 0 := by
        simpa using (((hasDerivAt_id' (0 : ℂ)).const_sub 1).const_mul
          (starRingEnd ℂ a)).const_add (starRingEnd ℂ b)
      have hG0 : G 0 = (g₁.omega / g₂.omega) *
          Complex.exp (starRingEnd ℂ b + starRingEnd ℂ a * (1 - 0)) := by simpa using congrFun heq 0
      refine (hd.cexp.const_mul (g₁.omega / g₂.omega)).congr_deriv ?_
      dsimp only
      simp only [sub_zero, mul_one]
      ring
    have ha_conj : a = -starRingEnd ℂ a := mul_left_cancel₀ (hG_ne 0) (h1.unique h2)
    have hre := congr_arg Complex.re ha_conj
    simp only [Complex.neg_re, Complex.conj_re] at hre
    linarith
  have ha_im : a.im = 0 := by
    have hG_line (σ : ℝ) : Tendsto (fun u : ℝ ↦ Real.log ‖G (1 / 2 + (σ * u : ℂ) * Complex.I)‖ /
        u) atTop (𝓝 (-(σ * a.im))) := by
      rw [show (fun u : ℝ ↦ Real.log ‖G (1 / 2 + (σ * u : ℂ) * Complex.I)‖ / u) =
          fun u : ℝ ↦ (b.re - σ * a.im * u) / u from by
        ext u
        rw [← hG_exp, Complex.norm_exp, Real.log_exp,
          show a = (a.im : ℂ) * Complex.I from Complex.ext (by simp [ha_re]) (by simp)]
        have hhalf_im : ((1 / 2 : ℂ)).im = 0 := by norm_num
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, zero_mul, sub_self, Complex.add_im, Complex.mul_im,
          add_zero, hhalf_im]
        ring]
      have hlim := ((tendsto_const_nhds (x := b.re)).div_atTop tendsto_id).sub_const (σ * a.im)
      rw [zero_sub] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      dsimp only [id_eq]
      rw [sub_div, mul_div_cancel_right₀ _ hu.ne']
    have hdeg_line (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : Tendsto (fun u : ℝ ↦
        Real.log ‖G (1 / 2 + (σ * u : ℂ) * Complex.I)‖ / u)
        atTop (𝓝 (-(Real.pi / 4) * (g₁.degree - g₂.degree))) := by
      have hsub := (tendsto_log_norm_eval_vertical_div hg₁ hσ).sub
        (tendsto_log_norm_eval_vertical_div hg₂ hσ)
      rw [← mul_sub] at hsub
      refine hsub.congr fun u ↦ ?_
      have hs_re : 0 < (1 / 2 + (σ * u : ℂ) * Complex.I).re := by simp
      rw [hG_pos _ hs_re, norm_div, Real.log_div (norm_pos_iff.mpr
        (hg₁.eval_ne_zero_of_re_pos hs_re)).ne'
        (norm_pos_iff.mpr (hg₂.eval_ne_zero_of_re_pos hs_re)).ne', sub_div]
    linarith [tendsto_nhds_unique (hG_line 1) (hdeg_line 1 (Or.inl rfl)),
      tendsto_nhds_unique (hG_line (-1)) (hdeg_line (-1) (Or.inr rfl))]
  exact Complex.ext ha_re ha_im

/-- **Conrey–Ghosh (1993) uniqueness of Gamma factors.** If $F : \mathbb{C} \to \mathbb{C}$ is
holomorphic on $\mathbb{C} \setminus \{1\}$, nonzero somewhere on $\mathrm{Re}(s) > 1$, and
satisfies functional equations for two admissible Gamma factors $g_1$ and $g_2$, then
$g_1(s) = c\,g_2(s)$ identically for some $c \in \mathbb{C}^\times$ and
$\omega_2 = \omega_1 \overline{c} / c$. -/
theorem HasFunctionalEquation.gammaFactor_eq_const_mul {F : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ F {1}ᶜ) (hne : ∃ s : ℂ, 1 < s.re ∧ F s ≠ 0)
    {g₁ g₂ : GammaFactor} (hg₁ : g₁.IsAdmissible) (hg₂ : g₂.IsAdmissible)
    (hfe₁ : HasFunctionalEquation F g₁) (hfe₂ : HasFunctionalEquation F g₂) :
    ∃ c : ℂ, c ≠ 0 ∧ (∀ s : ℂ, g₁.eval s = c * g₂.eval s) ∧
      g₂.omega = g₁.omega * starRingEnd ℂ c / c := by
  obtain ⟨G, hG_diff, hG_ne, hG_pos, hG_fe⟩ :=
    exists_entire_ratio_of_hasFunctionalEquation hdiff hne hg₁ hg₂ hfe₁ hfe₂
  obtain ⟨a, b, hG_exp⟩ := exists_affine_log_of_entire_ratio hg₁ hg₂ hG_diff hG_ne hG_pos hG_fe
  have ha0 : a = 0 := affine_exponent_eq_zero hg₁ hg₂ hG_ne hG_pos hG_fe hG_exp
  have hG_const : ∀ s : ℂ, G s = Complex.exp b := fun s ↦ by
    rw [← hG_exp s, ha0, zero_mul, add_zero]
  refine ⟨Complex.exp b, Complex.exp_ne_zero b, ?_, ?_⟩
  · exact GammaFactor.eval_eq_const_mul_of_eqOn_re_pos hg₁ hg₂ (Complex.exp_ne_zero b) fun s hs ↦
      (div_eq_iff (hg₂.eval_ne_zero_of_re_pos hs)).mp ((hG_pos s hs).symm.trans (hG_const s))
  · have hfe0 := hG_fe 0
    simp only [sub_zero, map_zero, hG_const 0, hG_const 1] at hfe0
    field_simp [hg₂.omega_ne_zero, Complex.exp_ne_zero b] at hfe0 ⊢
    exact hfe0

/-- Uniqueness of the admissible Gamma factor for any element of $\mathcal{S}^\sharp$. -/
theorem ExtendedSelbergFunction.IsExtendedSelbergClass.gammaFactor_eq_const_mul
    {F : ExtendedSelbergFunction} (hF : F.IsExtendedSelbergClass) {g₁ g₂ : GammaFactor}
    (hg₁ : g₁.IsAdmissible) (hg₂ : g₂.IsAdmissible) (hfe₁ : HasFunctionalEquation F.funVal g₁)
    (hfe₂ : HasFunctionalEquation F.funVal g₂) :
    ∃ c : ℂ, c ≠ 0 ∧ (∀ s : ℂ, g₁.eval s = c * g₂.eval s) ∧
      g₂.omega = g₁.omega * starRingEnd ℂ c / c :=
  HasFunctionalEquation.gammaFactor_eq_const_mul hF.differentiableOn hF.exists_ne_zero hg₁ hg₂
    hfe₁ hfe₂

/-! ### 3. Hypothesis-Sharpness Witnesses -/

/-- The identically zero function satisfies `HasFunctionalEquation` for every Gamma factor, showing
that the nonvanishing hypothesis `∃ s, 1 < s.re ∧ F s ≠ 0` cannot be omitted in Conrey–Ghosh. -/
theorem hasFunctionalEquation_zero_any_gammaFactor (g : GammaFactor) :
    HasFunctionalEquation (fun _ ↦ 0) g := by
  rw [hasFunctionalEquation_def]
  intro _ _ _
  simp

/-- Two admissible Gamma factors (trivial factor $1$ and $2^s$) that both satisfy
`HasFunctionalEquation (fun _ ↦ 0)` yet fail to be scalar multiples of one another. -/
theorem exists_admissible_not_const_mul :
    ∃ g₁ g₂ : GammaFactor, g₁.IsAdmissible ∧ g₂.IsAdmissible ∧
      HasFunctionalEquation (fun _ ↦ 0) g₁ ∧ HasFunctionalEquation (fun _ ↦ 0) g₂ ∧
      ¬ ∃ c : ℂ, ∀ s : ℂ, g₁.eval s = c * g₂.eval s := by
  let g₁ : GammaFactor := { omega := 1, conductor := 1, factors := 0 }
  let g₂ : GammaFactor := { omega := 1, conductor := 2, factors := 0 }
  refine ⟨g₁, g₂,
    (GammaFactor.isAdmissible_def _).mpr ⟨by simp [g₁], zero_lt_one, by simp [g₁]⟩,
    (GammaFactor.isAdmissible_def _).mpr ⟨by simp [g₂], zero_lt_two, by simp [g₂]⟩,
    hasFunctionalEquation_zero_any_gammaFactor g₁,
    hasFunctionalEquation_zero_any_gammaFactor g₂, ?_⟩
  rintro ⟨c, hc⟩
  have h0 := hc 0
  have h1 := hc 1
  simp only [GammaFactor.eval_def, g₁, g₂, Complex.ofReal_one,
    Multiset.map_zero, Multiset.prod_zero, mul_one, Complex.cpow_zero, Complex.cpow_one,
    Complex.ofReal_ofNat] at h0 h1
  norm_num [← h0] at h1

end SelbergClass
