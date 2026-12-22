module

public import PaperLib.Analysis.ODE.PainleveI.StokesJump

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.Compact

/-!
# Keyhole Cauchy Dispersion Relation for Painlevé I

Starting from the holomorphic Boutroux tritronquée solution $y_0$ and its rotated Stokes jump
amplitude $c \in i\mathbb{R}$ established in `PaperLib.Analysis.ODE.PainleveI.StokesJump`, this
module proves the exact keyhole Cauchy dispersion relation relating the large-order recurrence
constant `ODE.painleveIStokesConst` to $\|c\|$:
$$c_{\mathrm{PI}} = \frac{\sqrt{15}}{20\pi^2} \cdot \bigl(2 \cdot 24^{1/8}\sqrt{\pi}\,\|c\|\bigr).$$

## References

* O. Costin, *On Borel summation and Stokes phenomena for rank-$1$ nonlinear systems of ordinary
  differential equations*, *Duke Math. J.* **93** (1998), no. 2, 289–344,
  DOI: 10.1215/S0012-7094-98-09311-5.
* N. Joshi and A. V. Kitaev, *On Boutroux's tritronquée solutions of the first Painlevé equation*,
  *Stud. Appl. Math.* **107** (2001), no. 3, 253–291, DOI: 10.1111/1467-9590.00187 (MR1854431).
* S. Garoufalidis, A. Its, A. Kapaev, and M. Mariño, *Asymptotics of the instantons of
  Painlevé I*, *Int. Math. Res. Not. IMRN* **2012** (2012), no. 3, 561–606,
  DOI: 10.1093/imrn/rnr029.
-/

public section

namespace PaperLib.Analysis.PainleveI

open Complex Filter MeasureTheory Set PaperLib.Analysis.ODE.PainleveI
open scoped Topology Interval

/-! ### 3. Keyhole Cauchy Dispersion Relation and Exact Gamma Integral -/

section KeyholeDispersion

/-- Scale constant $\kappa = 25 / (8 \sqrt{6})$ in $Z = -\kappa^{-1} z^{5/2}$. -/
private noncomputable def dispKappa : ℝ := 25 / (8 * Real.sqrt 6)

private lemma dispKappa_pos : 0 < dispKappa := by dsimp [dispKappa]; positivity

/-- Complex-valued integration by substitution on `[a, b]` from the real theorem. -/
private lemma integral_comp_smul_deriv_complex {a b : ℝ} {f f' : ℝ → ℝ} {g : ℝ → ℂ}
    (hf : ContinuousOn f (Set.uIcc a b))
    (hderiv : ∀ x ∈ Set.Ioo (min a b) (max a b), HasDerivWithinAt f (f' x) (Set.Ioi x) x)
    (hf' : ContinuousOn f' (Set.uIcc a b))
    (hg : ContinuousOn g (f '' Set.uIcc a b)) :
    ∫ x in a..b, (f' x : ℝ) • g (f x) = ∫ u in f a..f b, g u := by
  have hintL : IntervalIntegrable (fun x ↦ (f' x : ℝ) • g (f x)) volume a b :=
    (hf'.smul (hg.comp hf (mapsTo_image f _))).intervalIntegrable
  have hintR : IntervalIntegrable g volume (f a) (f b) :=
    (hg.mono (intermediate_value_uIcc hf)).intervalIntegrable
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hintL,
      ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hintR]
    simpa [Function.comp_def, mul_comm] using
      intervalIntegral.integral_comp_mul_deriv'' hf hderiv hf'
        (Complex.continuous_re.comp_continuousOn hg)
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hintL,
      ← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hintR]
    simpa [Function.comp_def, mul_comm] using
      intervalIntegral.integral_comp_mul_deriv'' hf hderiv hf'
        (Complex.continuous_im.comp_continuousOn hg)

/-- Exact Gamma integral $\int_0^\infty u^{n - 5/4} e^{-2\sqrt{u}}\,du
= 2^{3/2} (1/4)^n \Gamma(2n - 1/2)$ for every $n \ge 1$. -/
private lemma integral_Ioi_rpow_exp_neg_two_sqrt {n : ℕ} (hn : 1 ≤ n) :
    ∫ u in Ioi (0 : ℝ), u ^ ((n : ℝ) - 5 / 4) * Real.exp (-2 * Real.sqrt u) =
      (2 : ℝ) ^ (3 / 2 : ℝ) * (1 / 4 : ℝ) ^ n * Real.Gamma (2 * (n : ℝ) - 1 / 2) := by
  have h2n_pos : 0 < 2 * (n : ℝ) - 1 / 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [Real.Gamma_eq_integral h2n_pos]
  have hstep1 :
      ∫ y in Ioi (0 : ℝ), Real.exp (-y) * y ^ (2 * (n : ℝ) - 1 / 2 - 1) =
        ∫ s in Ioi (0 : ℝ),
          (2 : ℝ) * (Real.exp (-(2 * s)) * (2 * s) ^ (2 * (n : ℝ) - 3 / 2)) := by
    have h := MeasureTheory.integral_comp_mul_left_Ioi
      (fun y : ℝ ↦ Real.exp (-y) * y ^ (2 * (n : ℝ) - 1 / 2 - 1)) (0 : ℝ)
      (show (0 : ℝ) < 2 by norm_num)
    simp only [mul_zero, smul_eq_mul] at h
    have h2 : ∫ y in Ioi (0 : ℝ), Real.exp (-y) * y ^ (2 * (n : ℝ) - 1 / 2 - 1) =
        2 * ∫ s in Ioi (0 : ℝ), Real.exp (-(2 * s)) * (2 * s) ^ (2 * (n : ℝ) - 1 / 2 - 1) := by
      rw [h]; ring
    rw [h2, ← integral_const_mul]
    congr 1; ext s
    rw [show 2 * (n : ℝ) - 1 / 2 - 1 = 2 * (n : ℝ) - 3 / 2 by ring]
  have hstep2 :
      ∫ s in Ioi (0 : ℝ),
        ((2 : ℝ) * s ^ ((2 : ℝ) - 1)) • ((s ^ (2 : ℝ)) ^ ((n : ℝ) - 5 / 4) *
          Real.exp (-2 * Real.sqrt (s ^ (2 : ℝ)))) =
      ∫ u in Ioi (0 : ℝ), u ^ ((n : ℝ) - 5 / 4) * Real.exp (-2 * Real.sqrt u) :=
    MeasureTheory.integral_comp_rpow_Ioi_of_pos
      (g := fun u : ℝ ↦ u ^ ((n : ℝ) - 5 / 4) * Real.exp (-2 * Real.sqrt u))
      (show (0 : ℝ) < 2 by norm_num)
  rw [hstep1, ← hstep2, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs_pos : 0 < s := hs
  simp only [smul_eq_mul]
  have hsq : Real.sqrt (s ^ (2 : ℝ)) = s := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.sqrt_sq hs_pos.le]
  have hpow_s : (s ^ (2 : ℝ)) ^ ((n : ℝ) - 5 / 4) = s ^ (2 * (n : ℝ) - 5 / 2) := by
    rw [← Real.rpow_mul hs_pos.le]; congr 1; ring
  have hs1 : s ^ ((2 : ℝ) - 1) * s ^ (2 * (n : ℝ) - 5 / 2) = s ^ (2 * (n : ℝ) - 3 / 2) := by
    rw [← Real.rpow_add hs_pos]; congr 1; ring
  have h2pow : (2 * s) ^ (2 * (n : ℝ) - 3 / 2) =
      (2 : ℝ) ^ (2 * (n : ℝ) - 3 / 2) * s ^ (2 * (n : ℝ) - 3 / 2) :=
    Real.mul_rpow (by norm_num) hs_pos.le
  have h2const : (2 : ℝ) ^ (3 / 2 : ℝ) * (1 / 4 : ℝ) ^ n * (2 : ℝ) *
      (2 : ℝ) ^ (2 * (n : ℝ) - 3 / 2) = 2 := by
    have h4n : (1 / 4 : ℝ) ^ n = (2 : ℝ) ^ (-(2 * (n : ℝ))) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_mul (by norm_num), Real.rpow_natCast,
        show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num, one_div, inv_pow]
    rw [h4n]
    calc (2 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * (n : ℝ))) * 2 *
          (2 : ℝ) ^ (2 * (n : ℝ) - 3 / 2)
      _ = ((2 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * (n : ℝ))) *
            (2 : ℝ) ^ (2 * (n : ℝ) - 3 / 2)) * 2 := by ring
      _ = (2 : ℝ) ^ (3 / 2 + -(2 * (n : ℝ)) + (2 * (n : ℝ) - 3 / 2)) * 2 := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      _ = 2 := by
        rw [show (3 / 2 : ℝ) + -(2 * (n : ℝ)) + (2 * (n : ℝ) - 3 / 2) = 0 by ring,
          Real.rpow_zero, one_mul]
  rw [hsq, hpow_s, h2pow]
  calc 2 * s ^ ((2 : ℝ) - 1) * (s ^ (2 * (n : ℝ) - 5 / 2) * Real.exp (-2 * s))
    _ = 2 * (Real.exp (-(2 * s)) * (s ^ ((2 : ℝ) - 1) * s ^ (2 * (n : ℝ) - 5 / 2))) := by
      have : -2 * s = -(2 * s) := by ring
      rw [this]; ring
    _ = ((2 : ℝ) ^ (3 / 2 : ℝ) * (1 / 4 : ℝ) ^ n * 2 * (2 : ℝ) ^ (2 * (n : ℝ) - 3 / 2)) *
          (Real.exp (-(2 * s)) * s ^ (2 * (n : ℝ) - 3 / 2)) := by
      rw [hs1, h2const]
    _ = (2 : ℝ) ^ (3 / 2 : ℝ) * (1 / 4 : ℝ) ^ n *
          (2 * (Real.exp (-(2 * s)) *
            ((2 : ℝ) ^ (2 * (n : ℝ) - 3 / 2) * s ^ (2 * (n : ℝ) - 3 / 2)))) := by ring

/-- Integrability of $u^{n - 5/4} e^{-2\sqrt{u}}$ on $(0, \infty)$ for $n \ge 1$. -/
private lemma integrableOn_Ioi_rpow_exp_neg_two_sqrt {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (fun u : ℝ ↦ u ^ ((n : ℝ) - 5 / 4) * Real.exp (-2 * Real.sqrt u)) (Ioi 0) := by
  have hIoc : IntegrableOn (fun u : ℝ ↦ u ^ ((n : ℝ) - 5 / 4) * Real.exp (-2 * Real.sqrt u))
      (Ioc 0 1) := by
    have hdom : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 / 4 : ℝ))) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 4))).1
    have hcont : ContinuousOn (fun u : ℝ ↦ u ^ ((n : ℝ) - 5 / 4) * Real.exp (-2 * Real.sqrt u))
        (Ioc 0 1) :=
      (continuousOn_id.rpow_const fun u (hu : u ∈ Ioc 0 1) ↦ Or.inl (ne_of_gt hu.1)).mul
        (Real.continuous_exp.comp (continuous_const.mul Real.continuous_sqrt)).continuousOn
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 < u := hu.1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hexp_le : Real.exp (-2 * Real.sqrt u) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := Real.sqrt_nonneg u; linarith)
    have hpow_le : u ^ ((n : ℝ) - 5 / 4) ≤ u ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hu.1 hu.2 (by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith)
    exact (mul_le_of_le_one_right (Real.rpow_nonneg hu.1.le _) hexp_le).trans hpow_le
  have hIoi1 : IntegrableOn (fun u : ℝ ↦ u ^ ((n : ℝ) - 5 / 4) * Real.exp (-2 * Real.sqrt u))
      (Ioi 1) := by
    have hcont : ContinuousOn (fun u : ℝ ↦ u ^ ((n : ℝ) - 5 / 4) * Real.exp (-2 * Real.sqrt u))
        (Ioi 1) :=
      (continuousOn_id.rpow_const fun u (hu : u ∈ Ioi 1) ↦
        Or.inl (ne_of_gt (lt_trans zero_lt_one hu))).mul
        (Real.continuous_exp.comp (continuous_const.mul Real.continuous_sqrt)).continuousOn
    let m : ℕ := 2 * n + 2
    have hdom : IntegrableOn (fun u : ℝ ↦ (m.factorial : ℝ) * u ^ (-2 : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul _
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := lt_trans zero_lt_one hu
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hpow_exp : (2 * Real.sqrt u) ^ m / m.factorial ≤ Real.exp (2 * Real.sqrt u) :=
      Real.pow_div_factorial_le_exp (2 * Real.sqrt u) (by positivity) m
    have hsqrt_ge : u ^ (n + 1 : ℕ) ≤ (2 * Real.sqrt u) ^ m := by
      have h1 : (2 * Real.sqrt u) ^ m = ((2 * Real.sqrt u) ^ 2) ^ (n + 1) := by
        rw [← pow_mul, show 2 * (n + 1) = m by dsimp [m]; ring]
      have h2 : (2 * Real.sqrt u) ^ 2 = 4 * u := by
        rw [mul_pow, Real.sq_sqrt hu_pos.le]; norm_num
      rw [h1, h2]
      exact pow_le_pow_left₀ hu_pos.le (by linarith) (n + 1)
    have hexp_inv : Real.exp (-2 * Real.sqrt u) ≤ (m.factorial : ℝ) * u ^ (-(n + 1 : ℝ)) := by
      have h1 : Real.exp (-2 * Real.sqrt u) = (Real.exp (2 * Real.sqrt u))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [h1]
      have hpos_lhs : 0 < u ^ (n + 1 : ℕ) / m.factorial := by positivity
      have hle : u ^ (n + 1 : ℕ) / m.factorial ≤ Real.exp (2 * Real.sqrt u) :=
        (div_le_div_of_nonneg_right hsqrt_ge (by positivity)).trans hpow_exp
      have hinv := inv_anti₀ hpos_lhs hle
      rw [inv_div] at hinv
      have hpow_eq : (m.factorial : ℝ) / u ^ (n + 1 : ℕ) =
          (m.factorial : ℝ) * u ^ (-(n + 1 : ℝ)) := by
        rw [div_eq_mul_inv, Real.rpow_neg hu_pos.le,
          show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      rwa [hpow_eq] at hinv
    calc u ^ ((n : ℝ) - 5 / 4) * Real.exp (-2 * Real.sqrt u)
      _ ≤ u ^ ((n : ℝ) - 5 / 4) * ((m.factorial : ℝ) * u ^ (-(n + 1 : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp_inv (Real.rpow_nonneg hu_pos.le _)
      _ = (m.factorial : ℝ) * (u ^ ((n : ℝ) - 5 / 4) * u ^ (-(n + 1 : ℝ))) := by ring
      _ = (m.factorial : ℝ) * u ^ (-(9 / 4 : ℝ)) := by
        rw [← Real.rpow_add hu_pos]; congr 2; ring
      _ ≤ (m.factorial : ℝ) * u ^ (-2 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (le_of_lt hu) (by norm_num)) (by positivity)
  have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion]
  exact hIoc.union hIoi1

/-- Exponentially growing denominators beat any geometric progression:
for any $B > 0$, $B^n / \bigl((1/4)^n \Gamma(2n - 1/2)\bigr) \to 0$ as $n \to \infty$. -/
private lemma tendsto_pow_div_gamma_zero (B : ℝ) (hB : 0 < B) :
    Tendsto (fun n : ℕ ↦ B ^ n / ((1 / 4 : ℝ) ^ n * Real.Gamma (2 * (n : ℝ) - 1 / 2)))
      atTop (𝓝 0) := by
  have hst := ODE.tendsto_painleveIAlpha_div_gamma_eq_stokes_div
  have hfac := ODE.tendsto_painleveIAlpha_div_factorial_sq
  have hst_pos := ODE.painleveIStokesConst_pos
  have hratio : Tendsto (fun n : ℕ ↦
      (((n - 1).factorial : ℝ) ^ 2) / ((1 / 4 : ℝ) ^ n * Real.Gamma (2 * (n : ℝ) - 1 / 2)))
      atTop (𝓝 (1 / (2 * Real.pi) * Real.sqrt (6 / (5 * Real.pi)) /
        (Real.sqrt 15 / (20 * Real.pi ^ 2)))) := by
    have hdiv := hst.div hfac hst_pos.ne'
    have hmul := hdiv.const_mul (1 / (2 * Real.pi) * Real.sqrt (6 / (5 * Real.pi)))
    have hlim_eq : 1 / (2 * Real.pi) * Real.sqrt (6 / (5 * Real.pi)) *
        (ODE.painleveIStokesConst / (Real.sqrt 15 / (20 * Real.pi ^ 2)) /
          ODE.painleveIStokesConst) =
        1 / (2 * Real.pi) * Real.sqrt (6 / (5 * Real.pi)) /
          (Real.sqrt 15 / (20 * Real.pi ^ 2)) := by
      have hne := hst_pos.ne'
      field_simp
    rw [hlim_eq] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hα_ne : (ODE.painleveIAlpha n : ℝ) ≠ 0 := by
      exact_mod_cast (ODE.painleveIAlpha_pos hn).ne'
    have h2n_pos : 0 < 2 * (n : ℝ) - 1 / 2 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hg_ne : Real.Gamma (2 * (n : ℝ) - 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos h2n_pos).ne'
    have hfac_ne : (((n - 1).factorial : ℝ) ^ 2) ≠ 0 := by positivity
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hsq_ne : Real.sqrt (6 / (5 * Real.pi)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    dsimp only [Pi.div_apply]
    field_simp
  have hpow_fac : Tendsto (fun n : ℕ ↦ B ^ n / (((n - 1).factorial : ℝ) ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ B ^ k / (k.factorial : ℝ)) atTop (𝓝 0) :=
      (Real.summable_pow_div_factorial B).tendsto_atTop_zero
    have h2 : Tendsto (fun n : ℕ ↦ B * (B ^ (n - 1) / ((n - 1).factorial : ℝ)) *
        ((n - 1).factorial : ℝ)⁻¹) atTop (𝓝 0) := by
      have hshift : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop :=
        tendsto_atTop_atTop.mpr fun m ↦ ⟨m + 1, fun n hn ↦ by omega⟩
      have ha := (h1.comp hshift).const_mul B
      have hb : Tendsto (fun n : ℕ ↦ ((n - 1).factorial : ℝ)⁻¹) atTop (𝓝 0) := by
        have hle : ∀ n : ℕ, 2 ≤ n → ((n - 1).factorial : ℝ)⁻¹ ≤ 1 / ((n - 1 : ℕ) : ℝ) := by
          intro n hn
          rw [one_div]
          exact inv_anti₀ (by exact_mod_cast (show 0 < n - 1 by omega))
            (by exact_mod_cast Nat.self_le_factorial (n - 1))
        refine squeeze_zero_norm' ?_
          (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop (R := ℝ))).comp hshift)
        filter_upwards [eventually_ge_atTop 2] with n hn
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact hle n hn
      simpa using ha.mul hb
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpow : B ^ n = B * B ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
    rw [hpow]; ring
  have hprod := hpow_fac.mul hratio
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have hfac_ne : (((n - 1).factorial : ℝ) ^ 2) ≠ 0 := by positivity
  field_simp

/-- **Keyhole Cauchy dispersion relation and Stokes amplitude formula**:
there exists a holomorphic conjugation-symmetric tritronquée solution $y_0$ on
`tritronqueeSector R₀` with all-orders negative-branch expansion and a purely imaginary Stokes
jump amplitude $c \in i\mathbb{R}$ between $y_1$ and $y_{-1}$ such that
$$c_{\mathrm{PI}} = \frac{\sqrt{15}}{20\pi^2} \cdot
  \bigl(2 \cdot 24^{1/8}\sqrt{\pi}\,\|c\|\bigr).$$ -/
theorem exists_tritronquee_dispersion :
    ∃ (R₀ : ℝ) (y₀ : ℂ → ℂ) (c : ℂ),
      2 ≤ R₀ ∧
      IsComplexPainleveIOn y₀ (tritronqueeSector R₀) ∧
      (∀ z ∈ tritronqueeSector R₀, y₀ (starRingEnd ℂ z) = starRingEnd ℂ (y₀ z)) ∧
      (∀ N : ℕ, ∃ (R_N C_N : ℝ), R₀ ≤ R_N ∧ 0 < C_N ∧
        ∀ z ∈ tritronqueeSector R_N,
          ‖y₀ z - complexFormalSum (-1) N z‖ ≤ C_N * ‖z‖ ^ (-((5 * (N : ℝ) + 4) / 2))) ∧
      c.re = 0 ∧
      Tendsto (fun x : ℝ ↦ ((x ^ (1 / 8 : ℝ) : ℝ) : ℂ) * Complex.exp (ODE.boutrouxVar x : ℂ) *
        (rotTritronquee y₀ (x : ℂ) - rotTritronqueeConj y₀ (x : ℂ))) atTop (𝓝 c) ∧
      Tendsto (fun x : ℝ ↦ ((x ^ (-(1 / 8 : ℝ)) : ℝ) : ℂ) * Complex.exp (ODE.boutrouxVar x : ℂ) *
        (deriv (rotTritronquee y₀) (x : ℂ) - deriv (rotTritronqueeConj y₀) (x : ℂ)))
        atTop (𝓝 (-(ODE.boutrouxScale : ℂ) * c)) ∧
      ODE.painleveIStokesConst =
        Real.sqrt 15 / (20 * Real.pi ^ 2) *
          (2 * (24 : ℝ) ^ (1 / 8 : ℝ) * Real.sqrt Real.pi * ‖c‖) := by
  obtain ⟨R₀, y₀, hR₀, hy₀_pi, hy₀_conj, hy₀_rem⟩ := exists_complexTritronquee
  obtain ⟨c, hc_re, hc_lim, hcd_lim⟩ := exists_stokesJump_amplitude hR₀ hy₀_pi hy₀_conj hy₀_rem
  refine ⟨R₀, y₀, c, hR₀, hy₀_pi, hy₀_conj, hy₀_rem, hc_re, hc_lim, hcd_lim, ?_⟩
  let κ : ℝ := dispKappa
  have hκ_pos : 0 < κ := dispKappa_pos
  let zLog : ℂ → ℂ := fun w ↦
    Complex.exp ((2 / 5 : ℂ) * ((Real.log κ : ℂ) + w - (Real.pi : ℂ) * Complex.I))
  let preLog : ℂ → ℂ := fun w ↦
    Complex.exp (-(1 / 5 : ℂ) * ((Real.log κ : ℂ) + w - (Real.pi : ℂ) * Complex.I))
  let FLog : ℂ → ℂ := fun w ↦
    ((Real.sqrt 6 / 2 : ℝ) : ℂ) * preLog w * y₀ (zLog w) + 1 / 2
  have hzLog_norm : ∀ ρ θ : ℝ, ‖zLog ((ρ : ℂ) + (θ : ℂ) * Complex.I)‖ =
      (κ * Real.exp ρ) ^ (2 / 5 : ℝ) := fun ρ θ ↦ by
    dsimp [zLog]
    rw [Complex.norm_exp]
    have hre : ((2 / 5 : ℂ) * ((Real.log κ : ℂ) + ((ρ : ℂ) + (θ : ℂ) * Complex.I) -
        (Real.pi : ℂ) * Complex.I)).re = (2 / 5 : ℝ) * (Real.log κ + ρ) := by
      simp [Complex.mul_re]
    rw [hre, Real.rpow_def_of_pos (mul_pos hκ_pos (Real.exp_pos ρ)),
      Real.log_mul hκ_pos.ne' (Real.exp_pos ρ).ne', Real.log_exp]; ring_nf
  have hpreLog_norm : ∀ ρ θ : ℝ, ‖preLog ((ρ : ℂ) + (θ : ℂ) * Complex.I)‖ =
      (κ * Real.exp ρ) ^ (-(1 / 5 : ℝ)) := fun ρ θ ↦ by
    dsimp [preLog]
    rw [Complex.norm_exp]
    have hre : (-(1 / 5 : ℂ) * ((Real.log κ : ℂ) + ((ρ : ℂ) + (θ : ℂ) * Complex.I) -
        (Real.pi : ℂ) * Complex.I)).re = -(1 / 5 : ℝ) * (Real.log κ + ρ) := by
      simp [Complex.mul_re]
    rw [hre, Real.rpow_def_of_pos (mul_pos hκ_pos (Real.exp_pos ρ)),
      Real.log_mul hκ_pos.ne' (Real.exp_pos ρ).ne', Real.log_exp]; ring_nf
  have hzLog_arg : ∀ ρ θ : ℝ, 0 ≤ θ → θ ≤ 2 * Real.pi →
      (zLog ((ρ : ℂ) + (θ : ℂ) * Complex.I)).arg = (2 / 5 : ℝ) * (θ - Real.pi) := by
    intro ρ θ hθ0 hθ2
    dsimp [zLog]
    rw [Complex.arg_exp]
    have him : ((2 / 5 : ℂ) * ((Real.log κ : ℂ) + ((ρ : ℂ) + (θ : ℂ) * Complex.I) -
        (Real.pi : ℂ) * Complex.I)).im = (2 / 5 : ℝ) * (θ - Real.pi) := by
      simp [Complex.mul_im]
    rw [him]
    exact toIocMod_eq_self Real.two_pi_pos |>.mpr
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hzLog_mem : ∀ R' : ℝ, 0 < R' → ∃ ρ_b : ℝ, 0 ≤ ρ_b ∧
      ∀ ρ θ : ℝ, ρ_b ≤ ρ → 0 ≤ θ → θ ≤ 2 * Real.pi →
        zLog ((ρ : ℂ) + (θ : ℂ) * Complex.I) ∈ tritronqueeSector R' := by
    intro R' hR'
    obtain ⟨r', hr'_1, hr'⟩ := mem_tritronqueeSector_of_abs_arg_le hR'
    let ρ_b : ℝ := max 0 (Real.log (r' ^ (5 / 2 : ℝ) / κ) + 1)
    refine ⟨ρ_b, le_max_left _ _, fun ρ θ hρ hθ0 hθ2 ↦ ?_⟩
    refine hr' _ ?_ ?_
    · rw [hzLog_norm]
      have h1 : Real.log (r' ^ (5 / 2 : ℝ) / κ) < ρ :=
        lt_of_lt_of_le (by linarith [le_max_right 0 (Real.log (r' ^ (5 / 2 : ℝ) / κ) + 1)]) hρ
      have h2 : r' ^ (5 / 2 : ℝ) / κ ≤ Real.exp ρ :=
        (Real.exp_log (div_pos (Real.rpow_pos_of_pos (by linarith) _) hκ_pos)).symm.trans_le
          (Real.exp_le_exp.mpr h1.le)
      have h3 : r' ^ (5 / 2 : ℝ) ≤ κ * Real.exp ρ := by
        have := (div_le_iff₀ hκ_pos).mp h2
        linarith
      have h4 := Real.rpow_le_rpow (by positivity) h3 (by norm_num : (0 : ℝ) ≤ 2 / 5)
      rw [← Real.rpow_mul (by linarith)] at h4
      norm_num at h4; exact h4
    · rw [hzLog_arg ρ θ hθ0 hθ2, abs_le]
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hFLog_formal : ∀ (n : ℕ) (ρ θ : ℝ), 0 ≤ θ → θ ≤ 2 * Real.pi →
      FLog ((ρ : ℂ) + (θ : ℂ) * Complex.I) -
        ∑ k ∈ Finset.Icc 1 n, (ODE.painleveIAlpha k : ℂ) *
          Complex.exp (-(k : ℂ) * ((ρ : ℂ) + (θ : ℂ) * Complex.I)) =
      ((Real.sqrt 6 / 2 : ℝ) : ℂ) * preLog ((ρ : ℂ) + (θ : ℂ) * Complex.I) *
        (y₀ (zLog ((ρ : ℂ) + (θ : ℂ) * Complex.I)) -
          complexFormalSum (-1) n (zLog ((ρ : ℂ) + (θ : ℂ) * Complex.I))) := by
    intro n ρ θ hθ0 hθ2
    set w : ℂ := (ρ : ℂ) + (θ : ℂ) * Complex.I
    have hlog_z : Complex.log (zLog w) =
        (2 / 5 : ℂ) * ((Real.log κ : ℂ) + w - (Real.pi : ℂ) * Complex.I) := by
      dsimp [zLog]
      apply Complex.log_exp
      · have him : ((2 / 5 : ℂ) * ((Real.log κ : ℂ) + w - (Real.pi : ℂ) * Complex.I)).im =
            (2 / 5 : ℝ) * (θ - Real.pi) := by simp [w, Complex.mul_im]
        rw [him]; linarith [Real.pi_pos]
      · have him : ((2 / 5 : ℂ) * ((Real.log κ : ℂ) + w - (Real.pi : ℂ) * Complex.I)).im =
            (2 / 5 : ℝ) * (θ - Real.pi) := by simp [w, Complex.mul_im]
        rw [him]; linarith [Real.pi_pos]
    have hterm : ∀ k : ℕ,
        ((Real.sqrt 6 / 2 : ℝ) : ℂ) * preLog w * complexBranchTerm (-1) k (zLog w) =
          (if k = 0 then -(1 / 2 : ℂ)
           else (ODE.painleveIAlpha k : ℂ) * Complex.exp (-(k : ℂ) * w)) := by
      intro k
      have hz_ne : zLog w ≠ 0 := Complex.exp_ne_zero _
      have hpow : preLog w * (zLog w) ^ ((-((5 * (k : ℝ) - 1) / 2) : ℝ) : ℂ) =
          ((κ : ℂ) ^ k)⁻¹ * ((-1 : ℂ) ^ k) * Complex.exp (-(k : ℂ) * w) := by
        rw [Complex.cpow_def_of_ne_zero hz_ne, hlog_z]
        dsimp [preLog]
        rw [← Complex.exp_add]
        have hexp_arg : -(1 / 5 : ℂ) * ((Real.log κ : ℂ) + w - (Real.pi : ℂ) * Complex.I) +
            (2 / 5 : ℂ) * ((Real.log κ : ℂ) + w - (Real.pi : ℂ) * Complex.I) *
              ((-((5 * (k : ℝ) - 1) / 2) : ℝ) : ℂ) =
            -(k : ℂ) * (Real.log κ : ℂ) + (k : ℂ) * ((Real.pi : ℂ) * Complex.I) +
              (-(k : ℂ) * w) := by
          push_cast; ring
        rw [hexp_arg, Complex.exp_add, Complex.exp_add]
        have h1 : Complex.exp (-(k : ℂ) * (Real.log κ : ℂ)) = ((κ : ℂ) ^ k)⁻¹ := by
          rw [neg_mul, Complex.exp_neg, exp_natCast_mul, ← Complex.ofReal_exp,
            Real.exp_log hκ_pos]
        have h2 : Complex.exp ((k : ℂ) * ((Real.pi : ℂ) * Complex.I)) = (-1 : ℂ) ^ k := by
          rw [exp_natCast_mul, Complex.exp_pi_mul_I]
        rw [h1, h2]
      rw [complexBranchTerm_def]
      calc ((Real.sqrt 6 / 2 : ℝ) : ℂ) * preLog w *
            (complexBranchCoeff (-1) k * (zLog w) ^ ((-((5 * (k : ℝ) - 1) / 2) : ℝ) : ℂ))
        _ = (((Real.sqrt 6 / 2 : ℝ) : ℂ) * complexBranchCoeff (-1) k) *
              (preLog w * (zLog w) ^ ((-((5 * (k : ℝ) - 1) / 2) : ℝ) : ℂ)) := by ring
        _ = (((Real.sqrt 6 / 2 : ℝ) : ℂ) * complexBranchCoeff (-1) k) *
              (((κ : ℂ) ^ k)⁻¹ * ((-1 : ℂ) ^ k) * Complex.exp (-(k : ℂ) * w)) := by rw [hpow]
        _ = (ODE.painleveIAlpha k : ℂ) * Complex.exp (-(k : ℂ) * w) := by
          rw [complexBranchCoeff_def]
          push_cast
          have hsq6_ne : (Real.sqrt 6 : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
          have hκ_ne : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ_pos.ne'
          have hκ_eq : (25 : ℂ) / (8 * (Real.sqrt 6 : ℂ)) = (κ : ℂ) := by
            dsimp [κ, dispKappa]; push_cast; rfl
          rw [hκ_eq]
          have hpow_m1 : (-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ k = -1 := by
            rw [pow_succ, mul_assoc, mul_comm (-1 : ℂ), ← mul_assoc, ← mul_pow]; norm_num
          have hκk : (κ : ℂ) ^ k * ((κ : ℂ) ^ k)⁻¹ = 1 :=
            mul_inv_cancel₀ (pow_ne_zero k hκ_ne)
          calc (Real.sqrt 6 : ℂ) / 2 *
                (-(2 / (Real.sqrt 6 : ℂ)) *
                  ((-1 : ℂ) ^ (k + 1) * (ODE.painleveIAlpha k : ℂ) * (κ : ℂ) ^ k)) *
                (((κ : ℂ) ^ k)⁻¹ * (-1 : ℂ) ^ k * Complex.exp (-(k : ℂ) * w))
            _ = -((Real.sqrt 6 : ℂ) / (Real.sqrt 6 : ℂ)) *
                  ((-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ k) *
                  ((κ : ℂ) ^ k * ((κ : ℂ) ^ k)⁻¹) *
                  (ODE.painleveIAlpha k : ℂ) * Complex.exp (-(k : ℂ) * w) := by ring
            _ = (ODE.painleveIAlpha k : ℂ) * Complex.exp (-(k : ℂ) * w) := by
              rw [div_self hsq6_ne, hpow_m1, hκk]; ring
        _ = if k = 0 then -(1 / 2 : ℂ)
            else (ODE.painleveIAlpha k : ℂ) * Complex.exp (-(k : ℂ) * w) := by
          split_ifs with hk
          · subst hk; simp [ODE.painleveIAlpha_zero]; norm_num
          · rfl
    have hsum_eq :
        ((Real.sqrt 6 / 2 : ℝ) : ℂ) * preLog w * complexFormalSum (-1) n (zLog w) =
          -(1 / 2 : ℂ) + ∑ k ∈ Finset.Icc 1 n, (ODE.painleveIAlpha k : ℂ) *
            Complex.exp (-(k : ℂ) * w) := by
      rw [complexFormalSum_def, Finset.mul_sum]
      have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      rw [hterm 0]; simp only [↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      rw [hterm k]; simp only [hk0, ↓reduceIte]
    dsimp [FLog]
    rw [mul_sub, hsum_eq]; ring
  let xu : ℝ → ℝ := fun u ↦ (κ * u) ^ (2 / 5 : ℝ)
  have hjump : ∀ ρ : ℝ,
      FLog (ρ : ℂ) - FLog ((ρ : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        ((Real.sqrt 6 / 2 : ℝ) : ℂ) * ((xu (Real.exp ρ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (rotTritronquee y₀ (xu (Real.exp ρ) : ℂ) -
            rotTritronqueeConj y₀ (xu (Real.exp ρ) : ℂ)) := by
    intro ρ
    set x := xu (Real.exp ρ)
    have hx_pos : 0 < x := Real.rpow_pos_of_pos (mul_pos hκ_pos (Real.exp_pos ρ)) _
    have hlog_x : (2 / 5 : ℝ) * (Real.log κ + ρ) = Real.log x := by
      dsimp [x, xu]
      rw [Real.log_rpow (mul_pos hκ_pos (Real.exp_pos ρ)),
        Real.log_mul hκ_pos.ne' (Real.exp_pos ρ).ne', Real.log_exp]
    have hx_exp : (x : ℂ) = Complex.exp (Real.log x : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log hx_pos]
    have hlog_x_c : (Real.log x : ℂ) = (2 / 5 : ℂ) * ((Real.log κ : ℂ) + (ρ : ℂ)) := by
      rw [← hlog_x]; push_cast; ring
    have hxr : ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
        Complex.exp (-(1 / 2 : ℂ) * (Real.log x : ℂ)) := by
      rw [Real.rpow_def_of_pos hx_pos, Complex.ofReal_exp]; congr 1; push_cast; ring
    have hz0 : zLog (ρ : ℂ) = starRingEnd ℂ rotOmega * (x : ℂ) := by
      dsimp [zLog]; rw [conj_rotOmega, hx_exp, ← Complex.exp_add]; congr 1
      rw [hlog_x_c]; push_cast; ring
    have hz2 : zLog ((ρ : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = rotOmega * (x : ℂ) := by
      dsimp [zLog]; rw [rotOmega_def, hx_exp, ← Complex.exp_add]; congr 1
      rw [hlog_x_c]; push_cast; ring
    have hp0 : preLog (ρ : ℂ) =
        ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-((starRingEnd ℂ rotOmega) ^ 2)) := by
      dsimp [preLog]; rw [hxr, conj_rotOmega, ← exp_natCast_mul]
      have hneg : -Complex.exp ((2 : ℕ) * (((-(2 * Real.pi / 5) : ℝ) : ℂ) * Complex.I)) =
          Complex.exp ((Real.pi : ℂ) * Complex.I +
            (2 : ℕ) * (((-(2 * Real.pi / 5) : ℝ) : ℂ) * Complex.I)) := by
        rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring
      rw [hneg, ← Complex.exp_add]; congr 1; rw [hlog_x_c]; push_cast; ring
    have hp2 : preLog ((ρ : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(rotOmega ^ 2)) := by
      dsimp [preLog]; rw [hxr, rotOmega_def, ← exp_natCast_mul]
      have hneg : -Complex.exp ((2 : ℕ) * (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I)) =
          Complex.exp (-((Real.pi : ℂ) * Complex.I) +
            (2 : ℕ) * (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I)) := by
        rw [Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]; ring
      rw [hneg, ← Complex.exp_add]; congr 1; rw [hlog_x_c]; push_cast; ring
    dsimp [FLog]
    rw [hz0, hz2, hp0, hp2, rotTritronquee_def, rotTritronqueeConj_def]
    ring
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le (by norm_num) hR₀
  obtain ⟨ρ₀, hρ₀_nn, hρ₀⟩ := hzLog_mem R₀ hR₀_pos
  have hFLog_diff : ∀ ρ₁ : ℝ, ρ₀ ≤ ρ₁ →
      DifferentiableOn ℂ FLog ([[ρ₀, ρ₁]] ×ℂ [[0, 2 * Real.pi]]) := by
    intro ρ₁ hρ₁
    have hz_diff : Differentiable ℂ zLog :=
      ((differentiable_id.const_add _).sub_const _).const_mul _ |>.cexp
    have hp_diff : Differentiable ℂ preLog :=
      ((differentiable_id.const_add _).sub_const _).const_mul _ |>.cexp
    have hmaps : MapsTo zLog ([[ρ₀, ρ₁]] ×ℂ [[0, 2 * Real.pi]]) (tritronqueeSector R₀) := by
      intro w hw
      have hw_re : ρ₀ ≤ w.re := by
        have := hw.1; rw [Set.uIcc_of_le hρ₁] at this; exact this.1
      have hw_im : 0 ≤ w.im ∧ w.im ≤ 2 * Real.pi := by
        have := hw.2; rw [Set.uIcc_of_le (by positivity)] at this; exact this
      have hw_eq : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
      rw [hw_eq]
      exact hρ₀ w.re w.im hw_re hw_im.1 hw_im.2
    have hcomp : DifferentiableOn ℂ (y₀ ∘ zLog) ([[ρ₀, ρ₁]] ×ℂ [[0, 2 * Real.pi]]) :=
      hy₀_pi.differentiableOn.comp hz_diff.differentiableOn hmaps
    exact (((differentiableOn_const _).mul hp_diff.differentiableOn).mul hcomp).add
      (differentiableOn_const _)
  have hbout_xu : ∀ u : ℝ, 0 < u → ODE.boutrouxVar (xu u) = 2 * Real.sqrt u := by
    intro u hu
    rw [ODE.boutrouxVar_def]
    dsimp [xu]
    rw [← Real.rpow_mul (mul_pos hκ_pos hu).le,
      show (2 / 5 : ℝ) * (5 / 4 : ℝ) = 1 / 2 by norm_num,
      Real.mul_rpow hκ_pos.le hu.le, ← Real.sqrt_eq_rpow u]
    have hconst : 4 / 5 * ODE.boutrouxScale * κ ^ (1 / 2 : ℝ) = 2 := by
      have hpos_lhs : 0 ≤ 4 / 5 * ODE.boutrouxScale * κ ^ (1 / 2 : ℝ) := by
        have := ODE.boutrouxScale_pos; positivity
      rw [← sq_eq_sq₀ hpos_lhs (by norm_num : (0 : ℝ) ≤ 2)]
      have hsq : (κ ^ (1 / 2 : ℝ)) ^ 2 = κ := by
        rw [← Real.rpow_natCast (κ ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hκ_pos.le]
        norm_num
      have h6_ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      calc (4 / 5 * ODE.boutrouxScale * κ ^ (1 / 2 : ℝ)) ^ 2
        _ = (16 / 25 : ℝ) * ODE.boutrouxScale ^ 2 * (κ ^ (1 / 2 : ℝ)) ^ 2 := by ring
        _ = (16 / 25 : ℝ) * (2 * Real.sqrt 6) * (25 / (8 * Real.sqrt 6)) := by
          rw [ODE.boutrouxScale_sq, hsq]; dsimp [κ, dispKappa]
        _ = 2 ^ 2 := by field_simp; ring
    calc 4 / 5 * ODE.boutrouxScale * (κ ^ (1 / 2 : ℝ) * Real.sqrt u)
      _ = (4 / 5 * ODE.boutrouxScale * κ ^ (1 / 2 : ℝ)) * Real.sqrt u := by ring
      _ = 2 * Real.sqrt u := by rw [hconst]
  have hpref_xu : ∀ u : ℝ, 0 < u →
      Real.sqrt 6 / 2 * (xu u) ^ (-(5 / 8 : ℝ)) =
        Real.sqrt (3 / 5) * (24 : ℝ) ^ (1 / 8 : ℝ) * u ^ (-(1 / 4 : ℝ)) := by
    intro u hu
    dsimp [xu]
    rw [← Real.rpow_mul (mul_pos hκ_pos hu).le,
      show (2 / 5 : ℝ) * -(5 / 8 : ℝ) = -(1 / 4 : ℝ) by norm_num,
      Real.mul_rpow hκ_pos.le hu.le]
    have hconst : Real.sqrt 6 / 2 * κ ^ (-(1 / 4 : ℝ)) =
        Real.sqrt (3 / 5) * (24 : ℝ) ^ (1 / 8 : ℝ) := by
      have hpos1 : 0 < Real.sqrt 6 / 2 * κ ^ (-(1 / 4 : ℝ)) := by positivity
      have hpos2 : 0 < Real.sqrt (3 / 5) * (24 : ℝ) ^ (1 / 8 : ℝ) := by positivity
      have hpow4 : (Real.sqrt 6 / 2 * κ ^ (-(1 / 4 : ℝ))) ^ 4 =
          (Real.sqrt (3 / 5) * (24 : ℝ) ^ (1 / 8 : ℝ)) ^ 4 := by
        have hk4 : (κ ^ (-(1 / 4 : ℝ))) ^ 4 = κ⁻¹ := by
          rw [← Real.rpow_natCast (κ ^ (-(1 / 4 : ℝ))) 4, ← Real.rpow_mul hκ_pos.le]
          norm_num; exact Real.rpow_neg_one κ
        have h24 : ((24 : ℝ) ^ (1 / 8 : ℝ)) ^ 4 = 2 * Real.sqrt 6 := by
          rw [← Real.rpow_natCast ((24 : ℝ) ^ (1 / 8 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]
          norm_num
          rw [← Real.sqrt_eq_rpow]
          have h24_eq : (24 : ℝ) = 4 * 6 := by norm_num
          have hsq4 : Real.sqrt 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [h24_eq, Real.sqrt_mul (by norm_num), hsq4]
        have hsq6_4 : (Real.sqrt 6) ^ 4 = 36 := by
          have : (Real.sqrt 6) ^ 4 = ((Real.sqrt 6) ^ 2) ^ 2 := by ring
          rw [this, Real.sq_sqrt (by norm_num)]; norm_num
        have hsq35_4 : (Real.sqrt (3 / 5)) ^ 4 = 9 / 25 := by
          have : (Real.sqrt (3 / 5)) ^ 4 = ((Real.sqrt (3 / 5)) ^ 2) ^ 2 := by ring
          rw [this, Real.sq_sqrt (by norm_num)]; norm_num
        calc (Real.sqrt 6 / 2 * κ ^ (-(1 / 4 : ℝ))) ^ 4
          _ = (Real.sqrt 6) ^ 4 / 16 * (κ ^ (-(1 / 4 : ℝ))) ^ 4 := by ring
          _ = 36 / 16 * (25 / (8 * Real.sqrt 6))⁻¹ := by
            rw [hsq6_4, hk4]; dsimp [κ, dispKappa]
          _ = (9 / 25 : ℝ) * (2 * Real.sqrt 6) := by field_simp; ring
          _ = (Real.sqrt (3 / 5)) ^ 4 * ((24 : ℝ) ^ (1 / 8 : ℝ)) ^ 4 := by rw [hsq35_4, h24]
          _ = (Real.sqrt (3 / 5) * (24 : ℝ) ^ (1 / 8 : ℝ)) ^ 4 := by ring
      have hsq2 : ((Real.sqrt 6 / 2 * κ ^ (-(1 / 4 : ℝ))) ^ 2) ^ 2 =
          ((Real.sqrt (3 / 5) * (24 : ℝ) ^ (1 / 8 : ℝ)) ^ 2) ^ 2 := by
        simpa [← pow_mul] using hpow4
      have hsq1 := (sq_eq_sq₀ (sq_nonneg _) (sq_nonneg _)).mp hsq2
      exact (sq_eq_sq₀ hpos1.le hpos2.le).mp hsq1
    rw [← mul_assoc, hconst]
  let δ : ℝ → ℂ := fun u ↦
    ((xu u ^ (1 / 8 : ℝ) : ℝ) : ℂ) * Complex.exp ((2 * Real.sqrt u : ℝ) : ℂ) *
      (rotTritronquee y₀ (xu u : ℂ) - rotTritronqueeConj y₀ (xu u : ℂ))
  have hxu_atTop : Tendsto xu atTop atTop := by
    have h1 : Tendsto (fun u : ℝ ↦ κ * u) atTop atTop := tendsto_id.const_mul_atTop hκ_pos
    exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp h1
  have hδ_lim : Tendsto δ atTop (𝓝 c) := by
    refine (hc_lim.comp hxu_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    dsimp [δ]
    rw [hbout_xu u hu]
  let U₀ : ℝ := Real.exp ρ₀
  have hU₀_pos : 0 < U₀ := Real.exp_pos ρ₀
  have hδ_cont : ContinuousOn δ (Ici U₀) := by
    have hjump_cont : ContinuousOn
        (fun u : ℝ ↦ FLog (Real.log u : ℂ) -
          FLog ((Real.log u : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I)) (Ici U₀) := by
      have hlog_c : ContinuousOn (fun u : ℝ ↦ (Real.log u : ℂ)) (Ici U₀) :=
        Complex.continuous_ofReal.comp_continuousOn
          (Real.continuousOn_log.mono fun u hu ↦ (lt_of_lt_of_le hU₀_pos hu).ne')
      have hFLog_contAt : ∀ ρ θ : ℝ, ρ₀ ≤ ρ → 0 ≤ θ → θ ≤ 2 * Real.pi →
          ContinuousAt FLog ((ρ : ℂ) + (θ : ℂ) * Complex.I) := by
        intro ρ θ hρ hθ0 hθ2
        set w0 : ℂ := (ρ : ℂ) + (θ : ℂ) * Complex.I
        have hz_d : DifferentiableAt ℂ zLog w0 :=
          (((differentiable_id.const_add _).sub_const _).const_mul _ |>.cexp).differentiableAt
        have hp_d : DifferentiableAt ℂ preLog w0 :=
          (((differentiable_id.const_add _).sub_const _).const_mul _ |>.cexp).differentiableAt
        have hy_d : DifferentiableAt ℂ y₀ (zLog w0) :=
          hy₀_pi.differentiableOn.differentiableAt
            ((isOpen_tritronqueeSector R₀).mem_nhds (hρ₀ ρ θ hρ hθ0 hθ2))
        exact (((differentiableAt_const _).mul hp_d).mul (hy_d.comp _ hz_d)).add
          (differentiableAt_const _) |>.continuousAt
      have hf_c1 : ContinuousOn (fun u : ℝ ↦ FLog (Real.log u : ℂ)) (Ici U₀) := fun u hu ↦ by
        have hρ_ge : ρ₀ ≤ Real.log u := by
          have := Real.log_le_log hU₀_pos hu; rwa [Real.log_exp] at this
        have hc : ContinuousAt FLog (Real.log u : ℂ) := by
          simpa using hFLog_contAt (Real.log u) 0 hρ_ge le_rfl (by positivity)
        exact ContinuousAt.comp_continuousWithinAt (g := FLog) (f := fun u : ℝ ↦ (Real.log u : ℂ))
          hc (hlog_c u hu)
      have hf_c2 : ContinuousOn
          (fun u : ℝ ↦ FLog ((Real.log u : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I)) (Ici U₀) :=
        fun u hu ↦ by
          have hρ_ge : ρ₀ ≤ Real.log u := by
            have := Real.log_le_log hU₀_pos hu; rwa [Real.log_exp] at this
          exact ContinuousAt.comp_continuousWithinAt (g := FLog)
            (f := fun u : ℝ ↦ (Real.log u : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I)
            (hFLog_contAt (Real.log u) (2 * Real.pi) hρ_ge (by positivity) le_rfl)
            ((hlog_c u hu).add continuousWithinAt_const)
      exact hf_c1.sub hf_c2
    have hxu_c : ContinuousOn xu (Ici U₀) :=
      (continuousOn_const.mul continuousOn_id).rpow_const fun u hu ↦
        Or.inl (mul_pos hκ_pos (lt_of_lt_of_le hU₀_pos hu)).ne'
    have hfac_c : ContinuousOn (fun u : ℝ ↦
        ((2 / Real.sqrt 6 : ℝ) : ℂ) * ((xu u ^ (5 / 8 : ℝ) : ℝ) : ℂ) *
          Complex.exp ((2 * Real.sqrt u : ℝ) : ℂ)) (Ici U₀) := by
      have hp : ContinuousOn (fun u : ℝ ↦ xu u ^ (5 / 8 : ℝ)) (Ici U₀) :=
        hxu_c.rpow_const fun u hu ↦
          Or.inl (Real.rpow_pos_of_pos (mul_pos hκ_pos (lt_of_lt_of_le hU₀_pos hu)) _).ne'
      have hexp : ContinuousOn (fun u : ℝ ↦ Complex.exp ((2 * Real.sqrt u : ℝ) : ℂ)) (Ici U₀) :=
        (Complex.continuous_exp.comp
          (Complex.continuous_ofReal.comp (continuous_const.mul Real.continuous_sqrt))).continuousOn
      exact ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hp)).mul hexp)
    refine (hfac_c.mul hjump_cont).congr fun u hu ↦ ?_
    have hu_pos : 0 < u := lt_of_lt_of_le hU₀_pos hu
    have hxu_pos : 0 < xu u := Real.rpow_pos_of_pos (mul_pos hκ_pos hu_pos) _
    have hj := hjump (Real.log u)
    rw [Real.exp_log hu_pos] at hj
    simp only [Pi.mul_apply]
    rw [hj]
    have hsq6_ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hpow : xu u ^ (5 / 8 : ℝ) * xu u ^ (-(1 / 2 : ℝ)) = xu u ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_add hxu_pos]; congr 1; norm_num
    dsimp [δ]
    have hcoeff : ((2 / Real.sqrt 6 : ℝ) : ℂ) * ((xu u ^ (5 / 8 : ℝ) : ℝ) : ℂ) *
        (((Real.sqrt 6 / 2 : ℝ) : ℂ) * ((xu u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) =
        ((xu u ^ (1 / 8 : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      calc 2 / Real.sqrt 6 * xu u ^ (5 / 8 : ℝ) * (Real.sqrt 6 / 2 * xu u ^ (-(1 / 2 : ℝ)))
        _ = (2 / Real.sqrt 6 * (Real.sqrt 6 / 2)) *
            (xu u ^ (5 / 8 : ℝ) * xu u ^ (-(1 / 2 : ℝ))) := by ring
        _ = xu u ^ (1 / 8 : ℝ) := by rw [hpow]; field_simp
    calc ((xu u ^ (1 / 8 : ℝ) : ℝ) : ℂ) * Complex.exp ((2 * Real.sqrt u : ℝ) : ℂ) *
          (rotTritronquee y₀ ↑(xu u) - rotTritronqueeConj y₀ ↑(xu u))
      _ = (((2 / Real.sqrt 6 : ℝ) : ℂ) * ((xu u ^ (5 / 8 : ℝ) : ℝ) : ℂ) *
            (((Real.sqrt 6 / 2 : ℝ) : ℂ) * ((xu u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))) *
            Complex.exp ((2 * Real.sqrt u : ℝ) : ℂ) *
            (rotTritronquee y₀ ↑(xu u) - rotTritronqueeConj y₀ ↑(xu u)) := by rw [hcoeff]
      _ = _ := by ring
  obtain ⟨M_δ, hMδ_pos, hMδ⟩ : ∃ M_δ : ℝ, 0 < M_δ ∧ ∀ u ∈ Ici U₀, ‖δ u‖ ≤ M_δ := by
    obtain ⟨U₁, hU₁⟩ := eventually_atTop.mp (hδ_lim.eventually (Metric.ball_mem_nhds c zero_lt_one))
    let U₂ : ℝ := max U₀ U₁
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hδ_cont.mono (fun u hu ↦ hu.1 : Icc U₀ U₂ ⊆ Ici U₀))
    refine ⟨max 1 (max M₁ (‖c‖ + 1)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun u hu ↦ ?_⟩
    by_cases hle : u ≤ U₂
    · exact (hM₁ u ⟨hu, hle⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
    · push Not at hle
      have hball := hU₁ u (le_trans (le_max_right _ _) hle.le)
      rw [dist_eq_norm] at hball
      have : ‖δ u‖ ≤ ‖c‖ + 1 := by
        have := norm_sub_norm_le (δ u) c
        linarith
      exact this.trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨M_F, hMF_pos, hMF⟩ : ∃ M_F : ℝ, 0 < M_F ∧
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ‖FLog ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I)‖ ≤ M_F := by
    have hcont : ContinuousOn (fun θ : ℝ ↦ FLog ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I))
        (Icc 0 (2 * Real.pi)) := by
      have hdiff := hFLog_diff ρ₀ le_rfl
      refine hdiff.continuousOn.comp
        (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)) ?_
      intro θ hθ
      refine ⟨?_, ?_⟩
      · rw [Set.uIcc_of_le le_rfl]; simp
      · rw [Set.uIcc_of_le (by positivity)]; simpa using hθ
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    exact ⟨max 1 M₁, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      fun θ hθ ↦ (hM₁ θ hθ).trans (le_max_right _ _)⟩
  let K₀ : ℝ := Real.sqrt (3 / 5) * (24 : ℝ) ^ (1 / 8 : ℝ)
  have hK₀_pos : 0 < K₀ := by dsimp [K₀]; positivity
  have hdisp : ∀ n : ℕ, 1 ≤ n →
      (ODE.painleveIAlpha n : ℂ) =
        (1 / (2 * Real.pi : ℂ)) *
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp ((n : ℂ) * ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I)) *
              FLog ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I)) +
        (Complex.I / (2 * Real.pi : ℂ)) * ((K₀ : ℂ) *
          ∫ u in Ioi U₀,
            ((u ^ ((n : ℝ) - 5 / 4) * Real.exp (-2 * Real.sqrt u) : ℝ) : ℂ) * δ u) := by
    intro n hn
    obtain ⟨R_n, C_n, hRn_ge, hCn_pos, hrem_n⟩ := hy₀_rem n
    have hRn_pos : 0 < R_n := lt_of_lt_of_le hR₀_pos hRn_ge
    obtain ⟨ρ_n, _, hρn⟩ := hzLog_mem R_n hRn_pos
    let g_n : ℂ → ℂ := fun w ↦
      Complex.exp ((n : ℂ) * w) *
        (FLog w - ∑ k ∈ Finset.Icc 1 n, (ODE.painleveIAlpha k : ℂ) * Complex.exp (-(k : ℂ) * w))
    have hcauchy : ∀ ρ₁ : ℝ, max ρ₀ ρ_n ≤ ρ₁ →
        (∫ ρ in ρ₀..ρ₁, g_n (ρ : ℂ)) -
          (∫ ρ in ρ₀..ρ₁, g_n ((ρ : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I)) +
          Complex.I • (∫ θ in (0 : ℝ)..(2 * Real.pi),
            g_n ((ρ₁ : ℂ) + (θ : ℂ) * Complex.I)) -
          Complex.I • (∫ θ in (0 : ℝ)..(2 * Real.pi),
            g_n ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I)) = 0 := by
      intro ρ₁ hρ₁
      have hρ₀₁ : ρ₀ ≤ ρ₁ := le_trans (le_max_left _ _) hρ₁
      have hg_diff : DifferentiableOn ℂ g_n ([[ρ₀, ρ₁]] ×ℂ [[0, 2 * Real.pi]]) := by
        have hF := hFLog_diff ρ₁ hρ₀₁
        have hsum : DifferentiableOn ℂ
            (fun w ↦ ∑ k ∈ Finset.Icc 1 n,
              (ODE.painleveIAlpha k : ℂ) * Complex.exp (-(k : ℂ) * w))
            ([[ρ₀, ρ₁]] ×ℂ [[0, 2 * Real.pi]]) :=
          DifferentiableOn.fun_sum fun k _ ↦
            (differentiableOn_const _).mul
              ((differentiable_id.const_mul (-(k : ℂ))).cexp.differentiableOn)
        exact ((differentiable_id.const_mul (n : ℂ)).cexp.differentiableOn).mul (hF.sub hsum)
      have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g_n
        (ρ₀ : ℂ) ((ρ₁ : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I) (by simpa using hg_diff)
      simpa using h
    have hvert0 :
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g_n ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I) =
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp ((n : ℂ) * ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I)) *
              FLog ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I)) -
          ((2 * Real.pi : ℝ) : ℂ) * (ODE.painleveIAlpha n : ℂ) := by
      have hsplit : ∀ θ : ℝ, g_n ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I) =
          Complex.exp ((n : ℂ) * ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I)) *
            FLog ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I) -
          ∑ k ∈ Finset.Icc 1 n, (ODE.painleveIAlpha k : ℂ) *
            Complex.exp (((n : ℂ) - (k : ℂ)) * ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I)) := by
        intro θ
        dsimp [g_n]
        rw [mul_sub, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have h1 : Complex.exp ((n : ℂ) * ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I)) *
            Complex.exp (-(k : ℂ) * ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I)) =
            Complex.exp (((n : ℂ) - (k : ℂ)) * ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I)) := by
          rw [← Complex.exp_add]; congr 1; ring
        calc Complex.exp ((n : ℂ) * ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I)) *
              ((ODE.painleveIAlpha k : ℂ) *
                Complex.exp (-(k : ℂ) * ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I)))
          _ = (ODE.painleveIAlpha k : ℂ) *
                (Complex.exp ((n : ℂ) * ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I)) *
                  Complex.exp (-(k : ℂ) * ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I))) := by ring
          _ = _ := by rw [h1]
      simp_rw [hsplit]
      have hint1 : IntervalIntegrable
          (fun θ : ℝ ↦ Complex.exp ((n : ℂ) * ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I)) *
            FLog ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I)) volume 0 (2 * Real.pi) := by
        have hF := (hFLog_diff ρ₀ le_rfl).continuousOn
        have hcont : ContinuousOn
            (fun θ : ℝ ↦ Complex.exp ((n : ℂ) * ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I)) *
              FLog ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I)) (Set.uIcc 0 (2 * Real.pi)) := by
          refine ((Complex.continuous_exp.comp (continuous_const.mul (continuous_const.add
            (Complex.continuous_ofReal.mul continuous_const)))).continuousOn).mul ?_
          refine hF.comp (continuousOn_const.add
            (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)) ?_
          intro θ hθ
          rw [Set.uIcc_of_le (by positivity)] at hθ
          refine ⟨by rw [Set.uIcc_of_le le_rfl]; simp,
            by rw [Set.uIcc_of_le (by positivity)]; simpa using hθ⟩
        exact hcont.intervalIntegrable
      have hint2_each : ∀ k ∈ Finset.Icc 1 n, IntervalIntegrable
          (fun θ : ℝ ↦ (ODE.painleveIAlpha k : ℂ) *
            Complex.exp (((n : ℂ) - (k : ℂ)) * ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I)))
          volume 0 (2 * Real.pi) := fun k _ ↦
        (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (continuous_const.add
            (Complex.continuous_ofReal.mul continuous_const))))).intervalIntegrable 0 (2 * Real.pi)
      have hint2 : IntervalIntegrable
          (fun θ : ℝ ↦ ∑ k ∈ Finset.Icc 1 n, (ODE.painleveIAlpha k : ℂ) *
            Complex.exp (((n : ℂ) - (k : ℂ)) * ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I)))
          volume 0 (2 * Real.pi) :=
        (IntervalIntegrable.sum (Finset.Icc 1 n) hint2_each).congr
          (fun θ _ ↦ by simp [Finset.sum_apply])
      rw [intervalIntegral.integral_sub hint1 hint2]
      congr 1
      rw [intervalIntegral.integral_finsetSum hint2_each]
      have hterm_int : ∀ k ∈ Finset.Icc 1 n,
          ∫ θ in (0 : ℝ)..(2 * Real.pi), (ODE.painleveIAlpha k : ℂ) *
            Complex.exp (((n : ℂ) - (k : ℂ)) * ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I)) =
            if k = n then ((2 * Real.pi : ℝ) : ℂ) * (ODE.painleveIAlpha n : ℂ) else 0 := by
        intro k hk
        split_ifs with hkn
        · subst hkn
          simp [intervalIntegral.integral_const, mul_comm]
        · have hne_nk : (n : ℂ) - (k : ℂ) ≠ 0 :=
            fun h0 ↦ hkn (Nat.cast_injective (sub_eq_zero.mp h0)).symm
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (a := (0 : ℝ)) (b := 2 * Real.pi)
            (f := fun θ : ℝ ↦ (ODE.painleveIAlpha k : ℂ) / (((n : ℂ) - (k : ℂ)) * Complex.I) *
              Complex.exp (((n : ℂ) - (k : ℂ)) * ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I)))
            (f' := fun θ : ℝ ↦ (ODE.painleveIAlpha k : ℂ) *
              Complex.exp (((n : ℂ) - (k : ℂ)) * ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I)))
            (fun θ _ ↦ by
              have hlin : HasDerivAt (fun t : ℝ ↦ ((n : ℂ) - (k : ℂ)) *
                  ((ρ₀ : ℂ) + (t : ℂ) * Complex.I)) (((n : ℂ) - (k : ℂ)) * Complex.I) θ := by
                have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I θ := by
                  simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
                simpa using (h1.const_add (ρ₀ : ℂ)).const_mul ((n : ℂ) - (k : ℂ))
              exact ((hlin.cexp).const_mul
                ((ODE.painleveIAlpha k : ℂ) / (((n : ℂ) - (k : ℂ)) * Complex.I))).congr_deriv
                (by field_simp [hne_nk]))
            (hint2_each k hk)
          rw [hftc]
          have hper : Complex.exp (((n : ℂ) - (k : ℂ)) *
                ((ρ₀ : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I)) =
              Complex.exp (((n : ℂ) - (k : ℂ)) * ((ρ₀ : ℂ) + (0 : ℝ) * Complex.I)) := by
            let m : ℤ := (n : ℤ) - (k : ℤ)
            have hadd : ((n : ℂ) - (k : ℂ)) * ((ρ₀ : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
                ((n : ℂ) - (k : ℂ)) * ((ρ₀ : ℂ) + (0 : ℝ) * Complex.I) +
                (m : ℂ) * (2 * Real.pi * Complex.I) := by simp [m]; ring
            rw [hadd, Complex.exp_add, exp_intCast_mul, Complex.exp_two_pi_mul_I, one_zpow,
              mul_one]
          rw [hper, sub_self]
      rw [Finset.sum_congr rfl hterm_int, Finset.sum_ite_eq']
      simp [hn]
    have hhoriz : ∀ ρ₁ : ℝ, ρ₀ ≤ ρ₁ →
        (∫ ρ in ρ₀..ρ₁, g_n (ρ : ℂ)) -
          (∫ ρ in ρ₀..ρ₁, g_n ((ρ : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I)) =
        (K₀ : ℂ) * ∫ u in U₀..(Real.exp ρ₁),
          ((u ^ ((n : ℝ) - 5 / 4) * Real.exp (-2 * Real.sqrt u) : ℝ) : ℂ) * δ u := by
      intro ρ₁ hρ₁
      have hg_c : ContinuousOn g_n ([[ρ₀, ρ₁]] ×ℂ [[0, 2 * Real.pi]]) := by
        have hF := (hFLog_diff ρ₁ hρ₁).continuousOn
        have hsum : DifferentiableOn ℂ
            (fun w ↦ ∑ k ∈ Finset.Icc 1 n,
              (ODE.painleveIAlpha k : ℂ) * Complex.exp (-(k : ℂ) * w))
            ([[ρ₀, ρ₁]] ×ℂ [[0, 2 * Real.pi]]) :=
          DifferentiableOn.fun_sum fun k _ ↦
            (differentiableOn_const _).mul
              ((differentiable_id.const_mul (-(k : ℂ))).cexp.differentiableOn)
        exact (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          (hF.sub hsum.continuousOn)
      have hg_c1 : ContinuousOn (fun ρ : ℝ ↦ g_n (ρ : ℂ)) (Set.uIcc ρ₀ ρ₁) := by
        refine hg_c.comp Complex.continuous_ofReal.continuousOn fun ρ hρ ↦ ?_
        rw [Set.uIcc_of_le hρ₁] at hρ
        exact ⟨by rw [Set.uIcc_of_le hρ₁]; simpa using hρ,
          by rw [Set.uIcc_of_le (by positivity)]; exact ⟨le_rfl, by positivity⟩⟩
      have hg_c2 : ContinuousOn
          (fun ρ : ℝ ↦ g_n ((ρ : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I)) (Set.uIcc ρ₀ ρ₁) := by
        refine hg_c.comp (Complex.continuous_ofReal.continuousOn.add continuousOn_const) ?_
        intro ρ hρ
        rw [Set.uIcc_of_le hρ₁] at hρ
        refine ⟨by rw [Set.uIcc_of_le hρ₁]; simpa using hρ, ?_⟩
        rw [Set.uIcc_of_le (by positivity)]
        simp only [mem_preimage, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
          mul_zero, add_zero, zero_add, mem_Icc]
        exact ⟨by positivity, le_rfl⟩
      rw [← intervalIntegral.integral_sub hg_c1.intervalIntegrable hg_c2.intervalIntegrable]
      have hpt : ∀ ρ : ℝ,
          g_n (ρ : ℂ) - g_n ((ρ : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          (Real.exp ρ : ℝ) • ((K₀ : ℂ) *
            (((Real.exp ρ) ^ ((n : ℝ) - 5 / 4) * Real.exp (-2 * Real.sqrt (Real.exp ρ)) : ℝ) : ℂ) *
            δ (Real.exp ρ)) := by
        intro ρ
        set u := Real.exp ρ
        have hu_pos : 0 < u := Real.exp_pos ρ
        have hxu_pos : 0 < xu u := Real.rpow_pos_of_pos (mul_pos hκ_pos hu_pos) _
        have hper_n : Complex.exp ((n : ℂ) * ((ρ : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I)) =
            Complex.exp ((n : ℂ) * (ρ : ℂ)) := by
          have : (n : ℂ) * ((ρ : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
              (n : ℂ) * (ρ : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
          have h1 : Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
            rw [exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow]
          rw [this, Complex.exp_add, h1, mul_one]
        have hper_sum :
            ∑ k ∈ Finset.Icc 1 n, (ODE.painleveIAlpha k : ℂ) *
              Complex.exp (-(k : ℂ) * ((ρ : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I)) =
            ∑ k ∈ Finset.Icc 1 n, (ODE.painleveIAlpha k : ℂ) *
              Complex.exp (-(k : ℂ) * (ρ : ℂ)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1
          have : -(k : ℂ) * ((ρ : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
              -(k : ℂ) * (ρ : ℂ) + ((-(k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            push_cast; ring
          have h1 : Complex.exp (((-(k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
            rw [exp_intCast_mul, Complex.exp_two_pi_mul_I, one_zpow]
          rw [this, Complex.exp_add, h1, mul_one]
        have hsub : g_n (ρ : ℂ) - g_n ((ρ : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
            Complex.exp ((n : ℂ) * (ρ : ℂ)) *
              (FLog (ρ : ℂ) - FLog ((ρ : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I)) := by
          dsimp [g_n]; rw [hper_n, hper_sum]; ring
        rw [hsub, hjump ρ]
        have hexp_n : Complex.exp ((n : ℂ) * (ρ : ℂ)) = ((u ^ (n : ℝ) : ℝ) : ℂ) := by
          rw [show (n : ℂ) * (ρ : ℂ) = (((n : ℝ) * ρ : ℝ) : ℂ) by push_cast; ring,
            ← Complex.ofReal_exp, Real.rpow_def_of_pos hu_pos, Real.log_exp]
          congr 2; ring
        have hexp_c : Complex.exp ((2 * Real.sqrt u : ℝ) : ℂ) *
            ((Real.exp (-2 * Real.sqrt u) : ℝ) : ℂ) = 1 := by
          rw [Complex.ofReal_exp, ← Complex.exp_add]
          have : ((2 * Real.sqrt u : ℝ) : ℂ) + ((-2 * Real.sqrt u : ℝ) : ℂ) = 0 := by
            push_cast; ring
          rw [this, Complex.exp_zero]
        have hupow : u * u ^ ((n : ℝ) - 5 / 4) = u ^ (n : ℝ) * u ^ (-(1 / 4 : ℝ)) := by
          calc u * u ^ ((n : ℝ) - 5 / 4)
            _ = u ^ (1 : ℝ) * u ^ ((n : ℝ) - 5 / 4) := by rw [Real.rpow_one]
            _ = u ^ (1 + ((n : ℝ) - 5 / 4)) := (Real.rpow_add hu_pos _ _).symm
            _ = u ^ ((n : ℝ) + -(1 / 4 : ℝ)) := by congr 1; ring
            _ = u ^ (n : ℝ) * u ^ (-(1 / 4 : ℝ)) := Real.rpow_add hu_pos _ _
        have hxpow : xu u ^ (-(5 / 8 : ℝ)) * xu u ^ (1 / 8 : ℝ) = xu u ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add hxu_pos]; congr 1; norm_num
        rw [hexp_n, Complex.real_smul]
        dsimp [δ, K₀]
        have hpref := hpref_xu u hu_pos
        calc ((u ^ (n : ℝ) : ℝ) : ℂ) *
              (((Real.sqrt 6 / 2 : ℝ) : ℂ) * ((xu u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                (rotTritronquee y₀ ↑(xu u) - rotTritronqueeConj y₀ ↑(xu u)))
          _ = (((u ^ (n : ℝ) * (Real.sqrt 6 / 2 * xu u ^ (-(5 / 8 : ℝ))) : ℝ) : ℂ) *
                ((xu u ^ (1 / 8 : ℝ) : ℝ) : ℂ) *
                (Complex.exp ((2 * Real.sqrt u : ℝ) : ℂ) *
                  ((Real.exp (-2 * Real.sqrt u) : ℝ) : ℂ))) *
                (rotTritronquee y₀ ↑(xu u) - rotTritronqueeConj y₀ ↑(xu u)) := by
            rw [hexp_c, mul_one]
            have hreal_x :
                ((u ^ (n : ℝ) : ℝ) : ℂ) * (((Real.sqrt 6 / 2 : ℝ) : ℂ) *
                  ((xu u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) =
                ((u ^ (n : ℝ) * (Real.sqrt 6 / 2 * xu u ^ (-(5 / 8 : ℝ))) : ℝ) : ℂ) *
                  ((xu u ^ (1 / 8 : ℝ) : ℝ) : ℂ) := by
              simp only [← Complex.ofReal_mul]
              congr 1
              rw [← hxpow]; ring
            calc ((u ^ (n : ℝ) : ℝ) : ℂ) *
                  (((Real.sqrt 6 / 2 : ℝ) : ℂ) * ((xu u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                    (rotTritronquee y₀ ↑(xu u) - rotTritronqueeConj y₀ ↑(xu u)))
              _ = (((u ^ (n : ℝ) : ℝ) : ℂ) * (((Real.sqrt 6 / 2 : ℝ) : ℂ) *
                    ((xu u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))) *
                    (rotTritronquee y₀ ↑(xu u) - rotTritronqueeConj y₀ ↑(xu u)) := by ring
              _ = _ := by rw [hreal_x]
          _ = (u : ℂ) * ((((Real.sqrt (3 / 5) * (24 : ℝ) ^ (1 / 8 : ℝ) : ℝ) : ℂ) *
                ((u ^ ((n : ℝ) - 5 / 4) * Real.exp (-2 * Real.sqrt u) : ℝ) : ℂ)) *
                (((xu u ^ (1 / 8 : ℝ) : ℝ) : ℂ) * Complex.exp ((2 * Real.sqrt u : ℝ) : ℂ) *
                  (rotTritronquee y₀ ↑(xu u) - rotTritronqueeConj y₀ ↑(xu u)))) := by
            rw [hpref]
            have hreal_part :
                u ^ (n : ℝ) * (Real.sqrt (3 / 5) * (24 : ℝ) ^ (1 / 8 : ℝ) * u ^ (-(1 / 4 : ℝ))) =
                u * (Real.sqrt (3 / 5) * (24 : ℝ) ^ (1 / 8 : ℝ) * u ^ ((n : ℝ) - 5 / 4)) := by
              calc u ^ (n : ℝ) * (Real.sqrt (3 / 5) * (24 : ℝ) ^ (1 / 8 : ℝ) * u ^ (-(1 / 4 : ℝ)))
                _ = Real.sqrt (3 / 5) * (24 : ℝ) ^ (1 / 8 : ℝ) *
                      (u ^ (n : ℝ) * u ^ (-(1 / 4 : ℝ))) := by ring
                _ = Real.sqrt (3 / 5) * (24 : ℝ) ^ (1 / 8 : ℝ) *
                      (u * u ^ ((n : ℝ) - 5 / 4)) := by rw [← hupow]
                _ = _ := by ring
            rw [hreal_part]; push_cast; ring
      simp_rw [hpt]
      rw [← intervalIntegral.integral_const_mul]
      have hcont_u : ContinuousOn
          (fun u : ℝ ↦ (K₀ : ℂ) *
            (((u ^ ((n : ℝ) - 5 / 4) * Real.exp (-2 * Real.sqrt u) : ℝ) : ℂ) * δ u))
          (Real.exp '' Set.uIcc ρ₀ ρ₁) := by
        have himg : Real.exp '' Set.uIcc ρ₀ ρ₁ ⊆ Ici U₀ := by
          rintro u ⟨ρ, hρ, rfl⟩
          rw [Set.uIcc_of_le hρ₁] at hρ
          exact Real.exp_le_exp.mpr hρ.1
        have hpos_on : ∀ u ∈ Real.exp '' Set.uIcc ρ₀ ρ₁, 0 < u := fun u hu ↦
          lt_of_lt_of_le hU₀_pos (himg hu)
        have hc1 : ContinuousOn (fun u : ℝ ↦
            ((u ^ ((n : ℝ) - 5 / 4) * Real.exp (-2 * Real.sqrt u) : ℝ) : ℂ))
            (Real.exp '' Set.uIcc ρ₀ ρ₁) :=
          Complex.continuous_ofReal.comp_continuousOn
            ((continuousOn_id.rpow_const fun u hu ↦ Or.inl (hpos_on u hu).ne').mul
              (Real.continuous_exp.comp (continuous_const.mul Real.continuous_sqrt)).continuousOn)
        exact continuousOn_const.mul (hc1.mul (hδ_cont.mono himg))
      have hsub_int := integral_comp_smul_deriv_complex
        (f := Real.exp) (f' := Real.exp)
        (g := fun u : ℝ ↦ (K₀ : ℂ) *
          (((u ^ ((n : ℝ) - 5 / 4) * Real.exp (-2 * Real.sqrt u) : ℝ) : ℂ) * δ u))
        Real.continuous_exp.continuousOn
        (fun ρ _ ↦ (Real.hasDerivAt_exp ρ).hasDerivWithinAt)
        Real.continuous_exp.continuousOn hcont_u
      simpa only [mul_assoc] using hsub_int
    have hcut_int : IntegrableOn
        (fun u : ℝ ↦ ((u ^ ((n : ℝ) - 5 / 4) * Real.exp (-2 * Real.sqrt u) : ℝ) : ℂ) * δ u)
        (Ioi U₀) := by
      have hdom : IntegrableOn
          (fun u : ℝ ↦ M_δ * (u ^ ((n : ℝ) - 5 / 4) * Real.exp (-2 * Real.sqrt u))) (Ioi U₀) :=
        ((integrableOn_Ioi_rpow_exp_neg_two_sqrt hn).mono_set
          (Ioi_subset_Ioi hU₀_pos.le)).const_mul M_δ
      have hcont : ContinuousOn
          (fun u : ℝ ↦ ((u ^ ((n : ℝ) - 5 / 4) * Real.exp (-2 * Real.sqrt u) : ℝ) : ℂ) * δ u)
          (Ioi U₀) :=
        (Complex.continuous_ofReal.comp_continuousOn
          ((continuousOn_id.rpow_const fun u hu ↦ Or.inl (lt_trans hU₀_pos hu).ne').mul
            (Real.continuous_exp.comp
              (continuous_const.mul Real.continuous_sqrt)).continuousOn)).mul
          (hδ_cont.mono Ioi_subset_Ici_self)
      refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := lt_trans hU₀_pos hu
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hu_pos.le _) (Real.exp_pos _).le)]
      have hle := hMδ u (Ioi_subset_Ici_self hu)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hle
        (mul_nonneg (Real.rpow_nonneg hu_pos.le _) (Real.exp_pos _).le)
    have houter_zero : Tendsto
        (fun ρ₁ : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), g_n ((ρ₁ : ℂ) + (θ : ℂ) * Complex.I))
        atTop (𝓝 0) := by
      let B_n : ℝ := (Real.sqrt 6 / 2) * C_n * κ ^ (-((n : ℝ) + 1)) * (2 * Real.pi)
      have hdom : ∀ᶠ ρ₁ : ℝ in atTop,
          ‖∫ θ in (0 : ℝ)..(2 * Real.pi), g_n ((ρ₁ : ℂ) + (θ : ℂ) * Complex.I)‖ ≤
            B_n * Real.exp (-ρ₁) := by
        filter_upwards [eventually_ge_atTop (max ρ₀ ρ_n)] with ρ₁ hρ₁
        have hρ₁_n : ρ_n ≤ ρ₁ := le_trans (le_max_right _ _) hρ₁
        have hpt : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
            ‖g_n ((ρ₁ : ℂ) + (θ : ℂ) * Complex.I)‖ ≤
              (Real.sqrt 6 / 2) * C_n * κ ^ (-((n : ℝ) + 1)) * Real.exp (-ρ₁) := by
          intro θ hθ
          dsimp [g_n]
          rw [hFLog_formal n ρ₁ θ hθ.1.le hθ.2, norm_mul, norm_mul, norm_mul]
          have h1 : ‖Complex.exp ((n : ℂ) * ((ρ₁ : ℂ) + (θ : ℂ) * Complex.I))‖ =
              Real.exp ((n : ℝ) * ρ₁) := by
            rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]
          have h2 : ‖((Real.sqrt 6 / 2 : ℝ) : ℂ)‖ = Real.sqrt 6 / 2 := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
          have h3 := hpreLog_norm ρ₁ θ
          have h4 := hrem_n _ (hρn ρ₁ θ hρ₁_n hθ.1.le hθ.2)
          rw [hzLog_norm ρ₁ θ] at h4
          rw [h1, h2, h3]
          have hpow : (κ * Real.exp ρ₁) ^ (-(1 / 5 : ℝ)) *
              ((κ * Real.exp ρ₁) ^ (2 / 5 : ℝ)) ^ (-((5 * (n : ℝ) + 4) / 2)) =
              κ ^ (-((n : ℝ) + 1)) * Real.exp (-((n : ℝ) + 1) * ρ₁) := by
            have hkp : 0 < κ * Real.exp ρ₁ := mul_pos hκ_pos (Real.exp_pos ρ₁)
            rw [← Real.rpow_mul hkp.le, ← Real.rpow_add hkp,
              show -(1 / 5 : ℝ) + 2 / 5 * -((5 * (n : ℝ) + 4) / 2) = -((n : ℝ) + 1) by ring,
              Real.mul_rpow hκ_pos.le (Real.exp_pos ρ₁).le,
              Real.rpow_def_of_pos (Real.exp_pos ρ₁), Real.log_exp]
            congr 2; ring
          have hexp_comb : Real.exp ((n : ℝ) * ρ₁) * Real.exp (-((n : ℝ) + 1) * ρ₁) =
              Real.exp (-ρ₁) := by
            rw [← Real.exp_add]; congr 1; ring
          calc Real.exp ((n : ℝ) * ρ₁) *
                (Real.sqrt 6 / 2 * (κ * Real.exp ρ₁) ^ (-(1 / 5 : ℝ)) *
                  ‖y₀ (zLog (↑ρ₁ + ↑θ * I)) - complexFormalSum (-1) n (zLog (↑ρ₁ + ↑θ * I))‖)
            _ ≤ Real.exp ((n : ℝ) * ρ₁) *
                  (Real.sqrt 6 / 2 * (κ * Real.exp ρ₁) ^ (-(1 / 5 : ℝ)) *
                    (C_n * ((κ * Real.exp ρ₁) ^ (2 / 5 : ℝ)) ^ (-((5 * (n : ℝ) + 4) / 2)))) := by
              gcongr
            _ = Real.sqrt 6 / 2 * C_n * Real.exp ((n : ℝ) * ρ₁) *
                  ((κ * Real.exp ρ₁) ^ (-(1 / 5 : ℝ)) *
                    ((κ * Real.exp ρ₁) ^ (2 / 5 : ℝ)) ^ (-((5 * (n : ℝ) + 4) / 2))) := by ring
            _ = Real.sqrt 6 / 2 * C_n * κ ^ (-((n : ℝ) + 1)) *
                  (Real.exp ((n : ℝ) * ρ₁) * Real.exp (-((n : ℝ) + 1) * ρ₁)) := by
              rw [hpow]; ring
            _ = Real.sqrt 6 / 2 * C_n * κ ^ (-((n : ℝ) + 1)) * Real.exp (-ρ₁) := by
              rw [hexp_comb]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
          (b := 2 * Real.pi)
          (C := (Real.sqrt 6 / 2) * C_n * κ ^ (-((n : ℝ) + 1)) * Real.exp (-ρ₁))
          (fun θ hθ ↦ by
            rw [Set.uIoc_of_le (by positivity)] at hθ
            exact hpt θ hθ)
        rw [sub_zero, abs_of_pos (by positivity)] at hle
        calc ‖∫ θ in (0 : ℝ)..(2 * Real.pi), g_n (↑ρ₁ + ↑θ * I)‖
          _ ≤ Real.sqrt 6 / 2 * C_n * κ ^ (-((n : ℝ) + 1)) * Real.exp (-ρ₁) * (2 * Real.pi) := hle
          _ = B_n * Real.exp (-ρ₁) := by dsimp [B_n]; ring
      refine squeeze_zero_norm' hdom ?_
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul B_n
    have hlim_horiz : Tendsto
        (fun ρ₁ : ℝ ↦ (∫ ρ in ρ₀..ρ₁, g_n (ρ : ℂ)) -
          (∫ ρ in ρ₀..ρ₁, g_n ((ρ : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I)))
        atTop (𝓝 ((K₀ : ℂ) * ∫ u in Ioi U₀,
          ((u ^ ((n : ℝ) - 5 / 4) * Real.exp (-2 * Real.sqrt u) : ℝ) : ℂ) * δ u)) := by
      have h1 := (intervalIntegral_tendsto_integral_Ioi U₀ hcut_int
        Real.tendsto_exp_atTop).const_mul (K₀ : ℂ)
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop ρ₀] with ρ₁ hρ₁
      exact (hhoriz ρ₁ hρ₁).symm
    have hlim_all := (hlim_horiz.add (houter_zero.const_smul Complex.I)).sub_const
      (Complex.I • ∫ θ in (0 : ℝ)..(2 * Real.pi), g_n ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I))
    have hlim_zero : Tendsto
        (fun ρ₁ : ℝ ↦
          (∫ ρ in ρ₀..ρ₁, g_n (ρ : ℂ)) -
            (∫ ρ in ρ₀..ρ₁, g_n ((ρ : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I)) +
            Complex.I • (∫ θ in (0 : ℝ)..(2 * Real.pi), g_n ((ρ₁ : ℂ) + (θ : ℂ) * Complex.I)) -
            Complex.I • (∫ θ in (0 : ℝ)..(2 * Real.pi), g_n ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I)))
        atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop (max ρ₀ ρ_n)] with ρ₁ hρ₁
        exact (hcauchy ρ₁ hρ₁).symm)
    have heq0 := tendsto_nhds_unique hlim_all hlim_zero
    have h2pi : ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; rfl
    rw [smul_zero, add_zero, hvert0, smul_eq_mul, h2pi] at heq0
    have hpi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by
      exact_mod_cast (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos).ne'
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hmul_I : (2 * (Real.pi : ℂ)) * (ODE.painleveIAlpha n : ℂ) =
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp ((n : ℂ) * ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I)) *
            FLog ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I)) +
        Complex.I * ((K₀ : ℂ) * ∫ u in Ioi U₀,
          ((u ^ ((n : ℝ) - 5 / 4) * Real.exp (-2 * Real.sqrt u) : ℝ) : ℂ) * δ u) := by
      linear_combination -Complex.I * heq0 -
        ((∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp ((n : ℂ) * ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I)) *
            FLog ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I)) -
          2 * (Real.pi : ℂ) * (ODE.painleveIAlpha n : ℂ)) * hI2
    calc (ODE.painleveIAlpha n : ℂ)
      _ = ((2 * (Real.pi : ℂ)) * (ODE.painleveIAlpha n : ℂ)) / (2 * (Real.pi : ℂ)) := by
        rw [mul_div_cancel_left₀ _ hpi_ne]
      _ = _ := by rw [hmul_I]; ring
  let D : ℕ → ℝ := fun n ↦
    1 / (2 * Real.pi) * Real.sqrt (6 / (5 * Real.pi)) * (1 / 4 : ℝ) ^ n *
      Real.Gamma (2 * (n : ℝ) - 1 / 2)
  have hD_pos : ∀ n : ℕ, 1 ≤ n → 0 < D n := fun n hn ↦ by
    have h2n : 0 < 2 * (n : ℝ) - 1 / 2 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have := Real.Gamma_pos_of_pos h2n
    dsimp [D]; positivity
  have hpref_ratio :
      (1 / (2 * Real.pi)) * K₀ * (2 : ℝ) ^ (3 / 2 : ℝ) /
        (1 / (2 * Real.pi) * Real.sqrt (6 / (5 * Real.pi))) =
      2 * (24 : ℝ) ^ (1 / 8 : ℝ) * Real.sqrt Real.pi := by
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hsq_ne : Real.sqrt (6 / (5 * Real.pi)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h2_32 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hsqrt_id : Real.sqrt (3 / 5) * Real.sqrt 2 / Real.sqrt (6 / (5 * Real.pi)) =
        Real.sqrt Real.pi := by
      rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_div (by norm_num)]
      congr 1; field_simp; ring
    dsimp [K₀]
    rw [h2_32]
    calc 1 / (2 * Real.pi) * (Real.sqrt (3 / 5) * (24 : ℝ) ^ (1 / 8 : ℝ)) * (2 * Real.sqrt 2) /
          (1 / (2 * Real.pi) * Real.sqrt (6 / (5 * Real.pi)))
      _ = 2 * (24 : ℝ) ^ (1 / 8 : ℝ) *
            (Real.sqrt (3 / 5) * Real.sqrt 2 / Real.sqrt (6 / (5 * Real.pi))) := by
        field_simp
      _ = 2 * (24 : ℝ) ^ (1 / 8 : ℝ) * Real.sqrt Real.pi := by rw [hsqrt_id]
  have hlim_disp : Tendsto (fun n : ℕ ↦ (ODE.painleveIAlpha n : ℂ) / (D n : ℂ)) atTop
      (𝓝 (((2 * (24 : ℝ) ^ (1 / 8 : ℝ) * Real.sqrt Real.pi : ℝ) : ℂ) * (Complex.I * c))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let C_fac : ℝ := 2 * (24 : ℝ) ^ (1 / 8 : ℝ) * Real.sqrt Real.pi
    have hCfac_pos : 0 < C_fac := by dsimp [C_fac]; positivity
    obtain ⟨U₁', hU₁'⟩ := eventually_atTop.mp
      (hδ_lim.eventually (Metric.ball_mem_nhds c (div_pos hε (show 0 < 4 * C_fac by positivity))))
    let U₁ : ℝ := max U₀ U₁'
    have hU₁_ge : U₀ ≤ U₁ := le_max_left _ _
    have hU₁_pos : 0 < U₁ := lt_of_lt_of_le hU₀_pos hU₁_ge
    -- Bound the three vanishing terms (circle integral, (0, U₀] missing tail, (U₀, U₁] finite cut)
    have hcirc_vanish : Tendsto (fun n : ℕ ↦
        (M_F * U₀ ^ n) / D n) atTop (𝓝 0) := by
      have h1 := (tendsto_pow_div_gamma_zero U₀ hU₀_pos).const_mul
        (M_F / (1 / (2 * Real.pi) * Real.sqrt (6 / (5 * Real.pi))))
      rw [mul_zero] at h1
      refine h1.congr fun n ↦ ?_
      dsimp [D]; ring
    have hfin_vanish : Tendsto (fun n : ℕ ↦
        (C_fac / (2 : ℝ) ^ (3 / 2 : ℝ) * (M_δ + ‖c‖) * (4 * U₁ ^ (-(1 / 4 : ℝ)) * U₁ ^ n)) /
          ((1 / 4 : ℝ) ^ n * Real.Gamma (2 * (n : ℝ) - 1 / 2))) atTop (𝓝 0) := by
      have h1 := (tendsto_pow_div_gamma_zero U₁ hU₁_pos).const_mul
        (C_fac / (2 : ℝ) ^ (3 / 2 : ℝ) * (M_δ + ‖c‖) * (4 * U₁ ^ (-(1 / 4 : ℝ))))
      rw [mul_zero] at h1
      refine h1.congr fun n ↦ ?_
      ring
    have hsum_vanish := hcirc_vanish.add hfin_vanish
    rw [add_zero] at hsum_vanish
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (hsum_vanish.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2)))
    refine ⟨max 1 N₀, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hn0 : N₀ ≤ n := le_trans (le_max_right _ _) hn
    have hDn_pos : 0 < D n := hD_pos n hn1
    have hDn_ne : (D n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hDn_pos.ne'
    have hgam_eq := integral_Ioi_rpow_exp_neg_two_sqrt hn1
    have hgam_int := integrableOn_Ioi_rpow_exp_neg_two_sqrt hn1
    -- Rewrite the target limit in terms of ∫_{Ioi 0} u^{n-5/4} e^{-2√u} c du
    have htarget_eq : ((C_fac : ℂ) * (Complex.I * c)) * (D n : ℂ) =
        (Complex.I / (2 * Real.pi : ℂ)) * ((K₀ : ℂ) *
          ∫ u in Ioi (0 : ℝ),
            ((u ^ ((n : ℝ) - 5 / 4) * Real.exp (-2 * Real.sqrt u) : ℝ) : ℂ) * c) := by
      have hcoe_int : ∫ u in Ioi (0 : ℝ),
          ((u ^ ((n : ℝ) - 5 / 4) * Real.exp (-2 * Real.sqrt u) : ℝ) : ℂ) =
          ((∫ u in Ioi (0 : ℝ), u ^ ((n : ℝ) - 5 / 4) * Real.exp (-2 * Real.sqrt u) : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm hgam_int
      rw [integral_mul_const, hcoe_int, hgam_eq]
      have hreal_c : C_fac * D n =
          (1 / (2 * Real.pi)) * K₀ *
            ((2 : ℝ) ^ (3 / 2 : ℝ) * (1 / 4 : ℝ) ^ n * Real.Gamma (2 * (n : ℝ) - 1 / 2)) := by
        dsimp [C_fac, D]
        rw [← hpref_ratio]
        have hne : 1 / (2 * Real.pi) * Real.sqrt (6 / (5 * Real.pi)) ≠ 0 := by positivity
        field_simp
      calc ((C_fac : ℂ) * (Complex.I * c)) * (D n : ℂ)
        _ = ((C_fac * D n : ℝ) : ℂ) * Complex.I * c := by push_cast; ring
        _ = (((1 / (2 * Real.pi)) * K₀ *
              ((2 : ℝ) ^ (3 / 2 : ℝ) * (1 / 4 : ℝ) ^ n *
                Real.Gamma (2 * (n : ℝ) - 1 / 2)) : ℝ) : ℂ) * Complex.I * c := by
          rw [hreal_c]
        _ = _ := by push_cast; ring
    -- Split (α_n - target * D_n) into circle + (0, U₁] cut + (U₁, ∞) tail
    rw [dist_eq_norm]
    have hdiv_norm : ‖(ODE.painleveIAlpha n : ℂ) / (D n : ℂ) -
        ((C_fac : ℂ) * (Complex.I * c))‖ =
        ‖(ODE.painleveIAlpha n : ℂ) - ((C_fac : ℂ) * (Complex.I * c)) * (D n : ℂ)‖ / D n := by
      rw [show (ODE.painleveIAlpha n : ℂ) / (D n : ℂ) - (C_fac : ℂ) * (Complex.I * c) =
            ((ODE.painleveIAlpha n : ℂ) - (C_fac : ℂ) * (Complex.I * c) * (D n : ℂ)) / (D n : ℂ)
          by field_simp, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hDn_pos]
    rw [hdiv_norm, div_lt_iff₀ hDn_pos, hdisp n hn1, htarget_eq]
    let T_circ : ℂ := (1 / (2 * Real.pi : ℂ)) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp ((n : ℂ) * ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I)) *
          FLog ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I)
    let wfn : ℝ → ℝ := fun u ↦ u ^ ((n : ℝ) - 5 / 4) * Real.exp (-2 * Real.sqrt u)
    have hwfn_nn : ∀ u : ℝ, 0 < u → 0 ≤ wfn u := fun u hu ↦
      mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le
    have hint_δ : IntegrableOn (fun u : ℝ ↦ (wfn u : ℂ) * δ u) (Ioi U₀) := by
      have hdom : IntegrableOn (fun u : ℝ ↦ M_δ * wfn u) (Ioi U₀) :=
        (hgam_int.mono_set (Ioi_subset_Ioi hU₀_pos.le)).const_mul M_δ
      have hcont : ContinuousOn (fun u : ℝ ↦ (wfn u : ℂ) * δ u) (Ioi U₀) :=
        (Complex.continuous_ofReal.comp_continuousOn
          ((continuousOn_id.rpow_const fun u hu ↦ Or.inl (lt_trans hU₀_pos hu).ne').mul
            (Real.continuous_exp.comp
              (continuous_const.mul Real.continuous_sqrt)).continuousOn)).mul
          (hδ_cont.mono Ioi_subset_Ici_self)
      refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hw0 := hwfn_nn u (lt_trans hU₀_pos hu)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0, mul_comm]
      exact mul_le_mul_of_nonneg_right (hMδ u (Ioi_subset_Ici_self hu)) hw0
    have hint_c : IntegrableOn (fun u : ℝ ↦ (wfn u : ℂ) * c) (Ioi 0) :=
      (Complex.ofRealCLM.integrable_comp hgam_int).mul_const c
    -- Bound T_circ
    have hTcirc_le : ‖T_circ‖ ≤ M_F * U₀ ^ n := by
      dsimp [T_circ]
      rw [norm_mul, one_div, norm_inv,
        show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
        (b := 2 * Real.pi) (C := U₀ ^ n * M_F)
        (f := fun θ : ℝ ↦
          Complex.exp ((n : ℂ) * ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I)) *
            FLog ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I)) fun θ hθ ↦ by
          rw [Set.uIoc_of_le (by positivity)] at hθ
          rw [norm_mul, Complex.norm_exp]
          have hre : ((n : ℂ) * ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I)).re = (n : ℝ) * ρ₀ := by
            simp [Complex.mul_re]
          have hexp_eq : Real.exp (((n : ℂ) * ((ρ₀ : ℂ) + (θ : ℂ) * Complex.I)).re) = U₀ ^ n := by
            rw [hre, mul_comm (n : ℝ) ρ₀, Real.exp_mul, Real.rpow_natCast]
          rw [hexp_eq]
          exact mul_le_mul_of_nonneg_left (hMF θ ⟨hθ.1.le, hθ.2⟩) (by positivity)
      rw [sub_zero, abs_of_pos (by positivity)] at hle
      have hpi_pos : 0 < 2 * Real.pi := by positivity
      calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (↑n * (↑ρ₀ + ↑θ * I)) * FLog (↑ρ₀ + ↑θ * I)‖
        _ ≤ (2 * Real.pi)⁻¹ * (U₀ ^ n * M_F * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
        _ = M_F * U₀ ^ n := by field_simp
    -- Split the integral difference: ∫_{Ioi U₀} wfn*δ - ∫_{Ioi 0} wfn*c
    have hsplit_int :
        (∫ u in Ioi U₀, (wfn u : ℂ) * δ u) - (∫ u in Ioi 0, (wfn u : ℂ) * c) =
        ((∫ u in Ioc U₀ U₁, (wfn u : ℂ) * δ u) - (∫ u in Ioc 0 U₁, (wfn u : ℂ) * c)) +
          (∫ u in Ioi U₁, (wfn u : ℂ) * (δ u - c)) := by
      have h1 : Ioi U₀ = Ioc U₀ U₁ ∪ Ioi U₁ := (Ioc_union_Ioi_eq_Ioi hU₁_ge).symm
      have h2 : Ioi (0 : ℝ) = Ioc 0 U₁ ∪ Ioi U₁ := (Ioc_union_Ioi_eq_Ioi hU₁_pos.le).symm
      rw [h1, setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
          (hint_δ.mono_set (Ioc_subset_Ioi_self)) (hint_δ.mono_set (Ioi_subset_Ioi hU₁_ge))]
      rw [h2, setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
          (hint_c.mono_set (Ioc_subset_Ioi_self)) (hint_c.mono_set (Ioi_subset_Ioi hU₁_pos.le))]
      have hsub_tail :
          (∫ u in Ioi U₁, (wfn u : ℂ) * δ u) - (∫ u in Ioi U₁, (wfn u : ℂ) * c) =
          ∫ u in Ioi U₁, (wfn u : ℂ) * (δ u - c) := by
        rw [← integral_sub (hint_δ.mono_set (Ioi_subset_Ioi hU₁_ge))
          (hint_c.mono_set (Ioi_subset_Ioi hU₁_pos.le))]
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring
      linear_combination hsub_tail
    -- Bound the finite part on (0, U₁]
    have hIoc_wfn : ∫ u in Ioc (0 : ℝ) U₁, wfn u ≤ 4 * U₁ ^ (-(1 / 4 : ℝ)) * U₁ ^ n := by
      have hdom : IntegrableOn (fun u : ℝ ↦ u ^ ((n : ℝ) - 5 / 4)) (Ioc 0 U₁) :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith)).1
      have hle_int : ∫ u in Ioc 0 U₁, wfn u ≤ ∫ u in Ioc 0 U₁, u ^ ((n : ℝ) - 5 / 4) := by
        refine setIntegral_mono_on (hgam_int.mono_set Ioc_subset_Ioi_self) hdom measurableSet_Ioc
          fun u hu ↦ ?_
        dsimp [wfn]
        exact mul_le_of_le_one_right (Real.rpow_nonneg hu.1.le _)
          (Real.exp_le_one_iff.mpr (by have := Real.sqrt_nonneg u; linarith))
      have heval : ∫ u in Ioc (0 : ℝ) U₁, u ^ ((n : ℝ) - 5 / 4) =
          U₁ ^ ((n : ℝ) - 1 / 4) / ((n : ℝ) - 1 / 4) := by
        rw [← intervalIntegral.integral_of_le hU₁_pos.le,
          integral_rpow (Or.inl (by linarith))]
        have hpos_e : 0 < (n : ℝ) - 5 / 4 + 1 := by linarith
        rw [Real.zero_rpow hpos_e.ne', sub_zero,
          show (n : ℝ) - 5 / 4 + 1 = (n : ℝ) - 1 / 4 by ring]
      have hpow_split : U₁ ^ ((n : ℝ) - 1 / 4) = U₁ ^ (-(1 / 4 : ℝ)) * U₁ ^ n := by
        rw [← Real.rpow_natCast U₁ n, ← Real.rpow_add hU₁_pos]; congr 1; ring
      calc ∫ u in Ioc (0 : ℝ) U₁, wfn u
        _ ≤ U₁ ^ ((n : ℝ) - 1 / 4) / ((n : ℝ) - 1 / 4) := by rw [← heval]; exact hle_int
        _ ≤ U₁ ^ ((n : ℝ) - 1 / 4) / (1 / 4) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hU₁_pos.le _) (by norm_num) (by linarith)
        _ = 4 * U₁ ^ (-(1 / 4 : ℝ)) * U₁ ^ n := by rw [hpow_split]; ring
    have hfin_bound :
        ‖(∫ u in Ioc U₀ U₁, (wfn u : ℂ) * δ u) - (∫ u in Ioc 0 U₁, (wfn u : ℂ) * c)‖ ≤
          (M_δ + ‖c‖) * (4 * U₁ ^ (-(1 / 4 : ℝ)) * U₁ ^ n) := by
      have h1 : ‖∫ u in Ioc U₀ U₁, (wfn u : ℂ) * δ u‖ ≤ M_δ * ∫ u in Ioc (0 : ℝ) U₁, wfn u := by
        have hstep1 : ‖∫ u in Ioc U₀ U₁, (wfn u : ℂ) * δ u‖ ≤
            ∫ u in Ioc U₀ U₁, M_δ * wfn u := by
          refine (norm_integral_le_integral_norm _).trans ?_
          refine setIntegral_mono_on (hint_δ.mono_set Ioc_subset_Ioi_self).norm
            ((hgam_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hU₀_pos.le))).const_mul
              M_δ)
            measurableSet_Ioc fun u hu ↦ ?_
          have hu_pos : 0 < u := lt_trans hU₀_pos hu.1
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hwfn_nn u hu_pos),
            mul_comm]
          exact mul_le_mul_of_nonneg_right (hMδ u hu.1.le) (hwfn_nn u hu_pos)
        rw [integral_const_mul] at hstep1
        have hsub_int : ∫ u in Ioc U₀ U₁, wfn u ≤ ∫ u in Ioc (0 : ℝ) U₁, wfn u :=
          setIntegral_mono_set (hgam_int.mono_set Ioc_subset_Ioi_self)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ hwfn_nn u hu.1)
            (Eventually.of_forall (Ioc_subset_Ioc_left hU₀_pos.le))
        exact hstep1.trans (mul_le_mul_of_nonneg_left hsub_int hMδ_pos.le)
      have h2 : ‖∫ u in Ioc (0 : ℝ) U₁, (wfn u : ℂ) * c‖ ≤
          ‖c‖ * ∫ u in Ioc (0 : ℝ) U₁, wfn u := by
        have hcoe : ∫ u in Ioc (0 : ℝ) U₁, (wfn u : ℂ) =
            ((∫ u in Ioc (0 : ℝ) U₁, wfn u : ℝ) : ℂ) :=
          Complex.ofRealCLM.integral_comp_comm (hgam_int.mono_set Ioc_subset_Ioi_self)
        rw [integral_mul_const, hcoe, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun u hu ↦ hwfn_nn u hu.1), mul_comm]
      calc ‖(∫ u in Ioc U₀ U₁, (wfn u : ℂ) * δ u) - (∫ u in Ioc 0 U₁, (wfn u : ℂ) * c)‖
        _ ≤ ‖∫ u in Ioc U₀ U₁, (wfn u : ℂ) * δ u‖ + ‖∫ u in Ioc (0 : ℝ) U₁, (wfn u : ℂ) * c‖ :=
          norm_sub_le _ _
        _ ≤ (M_δ + ‖c‖) * ∫ u in Ioc (0 : ℝ) U₁, wfn u := by linarith
        _ ≤ (M_δ + ‖c‖) * (4 * U₁ ^ (-(1 / 4 : ℝ)) * U₁ ^ n) :=
          mul_le_mul_of_nonneg_left hIoc_wfn (by positivity)
    -- Bound the tail error on (U₁, ∞)
    have htail_bound :
        ‖∫ u in Ioi U₁, (wfn u : ℂ) * (δ u - c)‖ ≤
          (ε / (4 * C_fac)) * ((2 : ℝ) ^ (3 / 2 : ℝ) * (1 / 4 : ℝ) ^ n *
            Real.Gamma (2 * (n : ℝ) - 1 / 2)) := by
      have h1 : ‖∫ u in Ioi U₁, (wfn u : ℂ) * (δ u - c)‖ ≤
          ∫ u in Ioi U₁, (ε / (4 * C_fac)) * wfn u := by
        refine (norm_integral_le_integral_norm _).trans ?_
        have hint_diff : IntegrableOn (fun u : ℝ ↦ (wfn u : ℂ) * (δ u - c)) (Ioi U₁) := by
          have := (hint_δ.mono_set (Ioi_subset_Ioi hU₁_ge)).sub
            (hint_c.mono_set (Ioi_subset_Ioi hU₁_pos.le))
          exact this.congr_fun (fun u _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
        refine setIntegral_mono_on hint_diff.norm
          ((hgam_int.mono_set (Ioi_subset_Ioi hU₁_pos.le)).const_mul _) measurableSet_Ioi
          fun u hu ↦ ?_
        have hu_pos : 0 < u := lt_trans hU₁_pos hu
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hwfn_nn u hu_pos),
          mul_comm]
        have hball := hU₁' u (le_trans (le_max_right _ _) hu.le)
        rw [dist_eq_norm] at hball
        exact mul_le_mul_of_nonneg_right hball.le (hwfn_nn u hu_pos)
      rw [integral_const_mul] at h1
      have hsub : ∫ u in Ioi U₁, wfn u ≤ ∫ u in Ioi (0 : ℝ), wfn u :=
        setIntegral_mono_set hgam_int
          (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ hwfn_nn u hu)
          (Eventually.of_forall (Ioi_subset_Ioi hU₁_pos.le))
      rw [hgam_eq] at hsub
      exact h1.trans (mul_le_mul_of_nonneg_left hsub (by positivity))
    -- Combine all bounds!
    have hcoeff_norm : ‖(Complex.I / (2 * Real.pi : ℂ)) * (K₀ : ℂ)‖ =
        (1 / (2 * Real.pi)) * K₀ := by
      rw [norm_mul, norm_div, Complex.norm_I,
        show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by positivity), abs_of_pos hK₀_pos, one_div]
    have hcoeff_eq : (1 / (2 * Real.pi)) * K₀ =
        C_fac / (2 : ℝ) ^ (3 / 2 : ℝ) * (1 / (2 * Real.pi) * Real.sqrt (6 / (5 * Real.pi))) := by
      dsimp [C_fac]
      rw [← hpref_ratio]
      have hne1 : (2 : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
      have hne2 : 1 / (2 * Real.pi) * Real.sqrt (6 / (5 * Real.pi)) ≠ 0 := by positivity
      field_simp
    have hmain_eq :
        T_circ + (Complex.I / (2 * Real.pi : ℂ)) * ((K₀ : ℂ) * ∫ u in Ioi U₀, (wfn u : ℂ) * δ u) -
          (Complex.I / (2 * Real.pi : ℂ)) * ((K₀ : ℂ) * ∫ u in Ioi (0 : ℝ), (wfn u : ℂ) * c) =
        T_circ + ((Complex.I / (2 * Real.pi : ℂ)) * (K₀ : ℂ)) *
          (((∫ u in Ioc U₀ U₁, (wfn u : ℂ) * δ u) - (∫ u in Ioc (0 : ℝ) U₁, (wfn u : ℂ) * c)) +
            (∫ u in Ioi U₁, (wfn u : ℂ) * (δ u - c))) := by
      rw [← hsplit_int]; ring
    rw [hmain_eq]
    have hN₀_lt := hN₀ n hn0
    have h2 : ((1 / (2 * Real.pi)) * K₀) * ((M_δ + ‖c‖) * (4 * U₁ ^ (-(1 / 4 : ℝ)) * U₁ ^ n)) =
        ((C_fac / (2 : ℝ) ^ (3 / 2 : ℝ) * (M_δ + ‖c‖) * (4 * U₁ ^ (-(1 / 4 : ℝ)) * U₁ ^ n)) /
          ((1 / 4 : ℝ) ^ n * Real.Gamma (2 * (n : ℝ) - 1 / 2))) * D n := by
      rw [hcoeff_eq]
      have h2n : 0 < 2 * (n : ℝ) - 1 / 2 := by linarith
      have hg_ne : Real.Gamma (2 * (n : ℝ) - 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos h2n).ne'
      dsimp [D]
      generalize Real.Gamma (2 * (n : ℝ) - 1 / 2) = G at hg_ne ⊢
      field_simp
    have h3 : ((1 / (2 * Real.pi)) * K₀) *
        ((ε / (4 * C_fac)) * ((2 : ℝ) ^ (3 / 2 : ℝ) * (1 / 4 : ℝ) ^ n *
          Real.Gamma (2 * (n : ℝ) - 1 / 2))) = (ε / 4) * D n := by
      rw [hcoeff_eq]
      have hne1 : (2 : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
      have hne2 : C_fac ≠ 0 := hCfac_pos.ne'
      dsimp [D]; field_simp
    have htot :
        ‖T_circ + ((Complex.I / (2 * Real.pi : ℂ)) * (K₀ : ℂ)) *
          (((∫ u in Ioc U₀ U₁, (wfn u : ℂ) * δ u) - (∫ u in Ioc (0 : ℝ) U₁, (wfn u : ℂ) * c)) +
            (∫ u in Ioi U₁, (wfn u : ℂ) * (δ u - c)))‖ ≤
        (M_F * U₀ ^ n / D n +
          (C_fac / (2 : ℝ) ^ (3 / 2 : ℝ) * (M_δ + ‖c‖) * (4 * U₁ ^ (-(1 / 4 : ℝ)) * U₁ ^ n)) /
            ((1 / 4 : ℝ) ^ n * Real.Gamma (2 * (n : ℝ) - 1 / 2)) + ε / 4) * D n := by
      calc ‖T_circ + ((Complex.I / (2 * Real.pi : ℂ)) * (K₀ : ℂ)) *
            (((∫ u in Ioc U₀ U₁, (wfn u : ℂ) * δ u) - (∫ u in Ioc (0 : ℝ) U₁, (wfn u : ℂ) * c)) +
              (∫ u in Ioi U₁, (wfn u : ℂ) * (δ u - c)))‖
        _ ≤ ‖T_circ‖ + ‖(Complex.I / (2 * Real.pi : ℂ)) * (K₀ : ℂ)‖ *
              (‖(∫ u in Ioc U₀ U₁, (wfn u : ℂ) * δ u) - (∫ u in Ioc (0 : ℝ) U₁, (wfn u : ℂ) * c)‖ +
                ‖∫ u in Ioi U₁, (wfn u : ℂ) * (δ u - c)‖) := by
          refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
        _ ≤ M_F * U₀ ^ n + ((1 / (2 * Real.pi)) * K₀) *
              ((M_δ + ‖c‖) * (4 * U₁ ^ (-(1 / 4 : ℝ)) * U₁ ^ n) +
                (ε / (4 * C_fac)) * ((2 : ℝ) ^ (3 / 2 : ℝ) * (1 / 4 : ℝ) ^ n *
                  Real.Gamma (2 * (n : ℝ) - 1 / 2))) := by
          rw [hcoeff_norm]
          exact add_le_add hTcirc_le
            (mul_le_mul_of_nonneg_left (add_le_add hfin_bound htail_bound) (by positivity))
        _ = (M_F * U₀ ^ n / D n) * D n +
              ((C_fac / (2 : ℝ) ^ (3 / 2 : ℝ) * (M_δ + ‖c‖) * (4 * U₁ ^ (-(1 / 4 : ℝ)) * U₁ ^ n)) /
                ((1 / 4 : ℝ) ^ n * Real.Gamma (2 * (n : ℝ) - 1 / 2))) * D n +
              (ε / 4) * D n := by
          rw [mul_add, h2, h3, div_mul_cancel₀ _ hDn_pos.ne']; ring
        _ = _ := by ring
    exact lt_of_le_of_lt htot (mul_lt_mul_of_pos_right (by linarith) hDn_pos)
  -- Match with ODE.tendsto_painleveIAlpha_div_gamma_eq_stokes_div and take norms
  have hlim_real : Tendsto (fun n : ℕ ↦ (ODE.painleveIAlpha n : ℂ) / (D n : ℂ)) atTop
      (𝓝 ((ODE.painleveIStokesConst / (Real.sqrt 15 / (20 * Real.pi ^ 2)) : ℝ) : ℂ)) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
      ODE.tendsto_painleveIAlpha_div_gamma_eq_stokes_div
    exact h.congr fun n ↦ by simp [D]
  have heq_c := tendsto_nhds_unique hlim_real hlim_disp
  have hnorm_eq := congrArg norm heq_c
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos ODE.painleveIStokesConst_pos (by positivity)),
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
    norm_mul, Complex.norm_I, one_mul] at hnorm_eq
  have htarget_pos : 0 < Real.sqrt 15 / (20 * Real.pi ^ 2) := by positivity
  exact (div_eq_iff htarget_pos.ne').mp hnorm_eq |>.trans (mul_comm _ _)

end KeyholeDispersion

end PaperLib.Analysis.PainleveI

end
