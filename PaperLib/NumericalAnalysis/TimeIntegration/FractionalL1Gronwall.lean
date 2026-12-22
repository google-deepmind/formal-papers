module

public import PaperLib.Analysis.SpecialFunctions.MittagLefflerStieltjes
public import PaperLib.NumericalAnalysis.TimeIntegration.FractionalL1

import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Discrete Fractional L1 Gronwall Inequalities and Mittag-Leffler Lower Barriers

Establishes the discrete fractional L1 Gronwall theory for the variable-step L1 Caputo
difference operator `l1CaputoDiff` and complementary kernels `l1CompKernelP` and `l1CompKernelG`:

1. **Sharp step-size Gamma–digamma bound and Mittag-Leffler L1 barrier**: uniform step-size
   estimate $\Gamma(2 - \beta)^{-1/\beta} \le e^{1 - \gamma} < 1585 / 1000$ via log-convexity of
   $\Gamma$, combined with the Stieltjes spectral representation from
   `PaperLib.Analysis.SpecialFunctions.MittagLefflerStieltjes` to yield
   $$\frac{1}{2}\mu E_{\beta, 1}(\mu (t_j - t_{n_0})^\beta) \le
     \mathcal{D}_N^\beta E_{\beta, 1}(\mu (t - t_{n_0})^\beta)^j.$$
2. **Linear L1 Gronwall inequalities**: `l1_gronwall_linear` and `l1_gronwall_linear_of_step_le`.
3. **Coupled squared L1 Gronwall inequalities**: `l1_gronwall_coupled_sq` and
   `l1_gronwall_coupled_sq_ratio` for coupled energy-gradient inequalities of the form
   $\mathcal{D}_N^\beta(u^2 + v^2)^n \le \sum \lambda_{n-k}(u_k + v_k)^2 + (u_n + v_n)g_n$.
4. **Normalized complementary-kernel Gronwall inequalities**: `sum_l1CompKernelG_le`,
   `l1_gronwall_kernel_P`, and `l1_gronwall_kernel_G`, together with concrete non-vacuity and
   sharpness witnesses.

## Main declarations

- `NumericalAnalysis.l1CaputoDiff_mittagLefflerOne_ge`: Mittag-Leffler L1 Caputo lower barrier.
- `NumericalAnalysis.l1_gronwall_linear`, `NumericalAnalysis.l1_gronwall_linear_of_step_le`:
  discrete linear L1 Gronwall inequalities.
- `NumericalAnalysis.l1_gronwall_coupled_sq`, `NumericalAnalysis.l1_gronwall_coupled_sq_ratio`:
  coupled squared L1 Gronwall inequalities.
- `NumericalAnalysis.sum_l1CompKernelG_le`, `NumericalAnalysis.l1_gronwall_kernel_P`,
  `NumericalAnalysis.l1_gronwall_kernel_G`: normalized $G$-kernel sum bound and discrete
  $P$- and $G$-kernel Gronwall inequalities.
- `NumericalAnalysis.fractionalL1Gronwall_uniform_half_witness`,
  `NumericalAnalysis.not_l1_gronwall_kernel_G_without_xi_nonneg`,
  `NumericalAnalysis.not_l1_gronwall_kernel_G_without_psi_nonneg`,
  `NumericalAnalysis.not_l1_gronwall_kernel_G_zero_base`: concrete non-vacuity and sharpness
  witnesses.

## References

* Dakang Cen, Caixia Ou, Seakweng Vong, Zhibo Wang, *Some new numerical schemes for delay
  sub-diffusion equations via the idea of symmetry*, arXiv:2609.33406 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology

namespace NumericalAnalysis

/-! ### 1. Step-Size Bounds and Mittag-Leffler L1 Caputo Lower Barrier -/

section MittagLefflerBarrier

private lemma rpow_neg_inv_Gamma_two_sub_le_exp_one_sub_eulerMascheroni {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    Real.Gamma (2 - β) ^ (-1 / β) ≤ Real.exp (1 - Real.eulerMascheroniConstant) := by
  have h2m : (0 : ℝ) < 2 - β := by linarith
  have hG2m : 0 < Real.Gamma (2 - β) := Real.Gamma_pos_of_pos h2m
  have hsl := Real.convexOn_log_Gamma.slope_le_of_hasDerivAt (Set.mem_Ioi.mpr h2m)
    (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 2)) (by linarith)
    (Real.hasDerivAt_log_Gamma (fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]))
  have hdig2 : Real.digamma 2 = 1 - Real.eulerMascheroniConstant := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num,
      Real.digamma_apply_add_one (fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]),
      Real.digamma_one]; ring
  rw [slope_def_field, Function.comp_apply, Function.comp_apply, Real.Gamma_two, Real.log_one,
    zero_sub, show (2 : ℝ) - (2 - β) = β by ring, hdig2] at hsl
  rw [Real.rpow_def_of_pos hG2m]
  exact Real.exp_le_exp.mpr (by simpa [neg_div, div_eq_inv_mul, mul_comm] using hsl)

private lemma exp_one_sub_eulerMascheroni_lt :
    Real.exp (1 - Real.eulerMascheroniConstant) < 1585 / 1000 := by
  have h15 : Real.eulerMascheroniSeq 15 < Real.eulerMascheroniConstant :=
    Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 15
  have hq : harmonic 15 = (1195757 / 360360 : ℚ) := by
    simp [harmonic, Finset.sum_range_succ]; norm_num
  have hharm : (harmonic 15 : ℝ) = 1195757 / 360360 := by
    simpa using congrArg ((↑) : ℚ → ℝ) hq
  have hlog16 : Real.log ((15 : ℕ) + 1 : ℝ) = 4 * Real.log 2 := by
    rw [show ((15 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]; norm_num
  have hseq : Real.eulerMascheroniSeq 15 = 1195757 / 360360 - 4 * Real.log 2 := by
    rw [Real.eulerMascheroniSeq, hharm, hlog16]
  have hγ_lt : 1 - Real.eulerMascheroniConstant < 455 / 1000 := by
    have := Real.log_two_lt_d9; linarith
  have hexp_ub := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 455 / 1000) (by norm_num)
    (by decide : 0 < 5)
  simp_rw [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hexp_ub
  have h455 : Real.exp (455 / 1000) < 1585 / 1000 := by
    norm_num at hexp_ub; linarith
  exact (Real.exp_lt_exp.mpr hγ_lt).trans h455

private lemma half_mul_le_one_sub_exp_neg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1585 / 1000) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  set B : ℝ := 1585 / 1000
  have hB : 0 < B := by norm_num [B]
  have hsum := Real.sum_le_exp_of_nonneg hB.le 7
  simp_rw [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
  have hexpB : (2000 / 415 : ℝ) ≤ Real.exp B := by
    dsimp only [B] at hsum ⊢; norm_num at hsum; linarith
  have hexp_negB : Real.exp (-B) ≤ 1 - B / 2 := by
    rw [Real.exp_neg, show (1 : ℝ) - B / 2 = (2000 / 415)⁻¹ by norm_num [B]]
    exact inv_anti₀ (by norm_num) hexpB
  set a : ℝ := x / B
  have ha0 : 0 ≤ a := div_nonneg hx0 hB.le
  have ha1 : 0 ≤ 1 - a := sub_nonneg.mpr ((div_le_one hB).mpr hx1)
  have hcv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-B)) ha1 ha0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hcv
  have hax : a * (-B) = -x := by dsimp only [a]; field_simp [hB.ne']
  rw [hax] at hcv
  have hle := hcv.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hexp_negB ha0))
  have haB : a * (B / 2) = x / 2 := by dsimp only [a]; field_simp [hB.ne']
  linarith

private lemma chebyshev_monotone_antitone {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Set.Ioo a b)) (hg_anti : AntitoneOn g (Set.Ioo a b))
    (hf : IntegrableOn f (Set.Ioo a b)) (hg : IntegrableOn g (Set.Ioo a b))
    (hfg : IntegrableOn (fun z ↦ f z * g z) (Set.Ioo a b)) :
    ∫ z in Set.Ioo a b, f z * g z ≤
      (b - a)⁻¹ * (∫ z in Set.Ioo a b, f z) * (∫ z in Set.Ioo a b, g z) := by
  let μ := volume.restrict (Set.Ioo a b)
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioo]⟩
  have hμ_univ : μ.real Set.univ = b - a := by
    rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_pos.mpr hab).le]
  let F : ℝ × ℝ → ℝ := fun p ↦ (f p.1 - f p.2) * (g p.1 - g p.2)
  have hp1 : Integrable (fun p : ℝ × ℝ ↦ f p.1 * g p.1) (μ.prod μ) := hfg.comp_fst μ
  have hp2 : Integrable (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (μ.prod μ) := hf.mul_prod hg
  have hp3 : Integrable (fun p : ℝ × ℝ ↦ f p.2 * g p.1) (μ.prod μ) :=
    (hg.mul_prod hf).congr (ae_of_all _ fun p ↦ mul_comm _ _)
  have hp4 : Integrable (fun p : ℝ × ℝ ↦ f p.2 * g p.2) (μ.prod μ) := hfg.comp_snd μ
  have hle0 : ∫ p, F p ∂(μ.prod μ) ≤ 0 := integral_nonpos_of_ae (by
    have hm : Set.Ioo a b ×ˢ Set.Ioo a b ∈ ae (μ.prod μ) := by
      rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    filter_upwards [hm] with p hp
    rcases le_total p.1 p.2 with h12 | h21
    · exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hf_mono hp.1 hp.2 h12)) (sub_nonneg.mpr (hg_anti hp.1 hp.2 h12))
    · exact mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (hf_mono hp.2 hp.1 h21)) (sub_nonpos.mpr (hg_anti hp.2 hp.1 h21)))
  have h1 : ∫ p : ℝ × ℝ, f p.1 * g p.1 ∂(μ.prod μ) =
      (b - a) * ∫ z in Set.Ioo a b, f z * g z := by
    rw [integral_prod _ hp1]
    simp_rw [integral_const, smul_eq_mul, hμ_univ, integral_const_mul]; rfl
  have h4 : ∫ p : ℝ × ℝ, f p.2 * g p.2 ∂(μ.prod μ) =
      (b - a) * ∫ z in Set.Ioo a b, f z * g z := by
    rw [integral_prod_symm _ hp4]
    simp_rw [integral_const, smul_eq_mul, hμ_univ, integral_const_mul]; rfl
  have h2 : ∫ p : ℝ × ℝ, f p.1 * g p.2 ∂(μ.prod μ) =
      (∫ z in Set.Ioo a b, f z) * (∫ z in Set.Ioo a b, g z) := integral_prod_mul f g
  have h3 : ∫ p : ℝ × ℝ, f p.2 * g p.1 ∂(μ.prod μ) =
      (∫ z in Set.Ioo a b, f z) * (∫ z in Set.Ioo a b, g z) := by
    rw [show (fun p : ℝ × ℝ ↦ f p.2 * g p.1) = fun p ↦ g p.1 * f p.2 from
        funext fun _ ↦ mul_comm _ _, integral_prod_mul g f, mul_comm]
  have hid : ∫ p, F p ∂(μ.prod μ) =
      (∫ p, f p.1 * g p.1 ∂(μ.prod μ) - ∫ p, f p.1 * g p.2 ∂(μ.prod μ)) -
        (∫ p, f p.2 * g p.1 ∂(μ.prod μ) - ∫ p, f p.2 * g p.2 ∂(μ.prod μ)) := by
    have hF_eq : ∀ p : ℝ × ℝ, F p =
        (f p.1 * g p.1 - f p.1 * g p.2) - (f p.2 * g p.1 - f p.2 * g p.2) := fun p ↦ by
      dsimp only [F]; ring
    have h12 : Integrable (fun p : ℝ × ℝ ↦ f p.1 * g p.1 - f p.1 * g p.2) (μ.prod μ) :=
      hp1.sub hp2
    have h34 : Integrable (fun p : ℝ × ℝ ↦ f p.2 * g p.1 - f p.2 * g p.2) (μ.prod μ) :=
      hp3.sub hp4
    rw [integral_congr_ae (ae_of_all _ hF_eq), integral_sub h12 h34,
      integral_sub hp1 hp2, integral_sub hp3 hp4]
  rw [hid, h1, h2, h3, h4] at hle0
  rw [mul_assoc]; exact (le_inv_mul_iff₀ (sub_pos.mpr hab)).mpr (by linarith)

private lemma integral_sub_rpow_mul_mittagLeffler_self {β μ T : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hμ : 0 < μ) (hT : 0 < T) :
    IntegrableOn (fun z : ℝ ↦
        (T - z) ^ (-β) * (μ * z ^ (β - 1) * Real.mittagLeffler β β (μ * z ^ β)))
      (Set.Ioo 0 T) ∧
    ∫ z in (0 : ℝ)..T,
        (T - z) ^ (-β) * (μ * z ^ (β - 1) * Real.mittagLeffler β β (μ * z ^ β)) =
      μ * Real.Gamma (1 - β) * Real.mittagLefflerOne β (μ * T ^ β) := by
  let f : ℝ → ℝ := fun z ↦
    (T - z) ^ (-β) * (μ * z ^ (β - 1) * Real.mittagLeffler β β (μ * z ^ β))
  let term : ℕ → ℝ → ℝ := fun n z ↦
    (T - z) ^ (-β) * (μ ^ (n + 1) * z ^ (β * (n + 1) - 1) / Real.Gamma (β * (n + 1)))
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hf_sum : ∀ z ∈ Set.Ioo 0 T, HasSum (fun n ↦ term n z) (f z) := fun z hz ↦ by
    refine (((Real.hasSum_mittagLeffler hβ0 β (μ * z ^ β)).mul_left
      (μ * z ^ (β - 1))).mul_left ((T - z) ^ (-β))).congr_fun fun n ↦ ?_
    dsimp only [term]
    have hzp : z ^ (β * ((n : ℝ) + 1) - 1) = z ^ (β - 1) * z ^ (β * (n : ℝ)) := by
      rw [← Real.rpow_add hz.1]; congr 1; ring
    rw [mul_pow, ← Real.rpow_natCast (z ^ β), ← Real.rpow_mul hz.1.le, hzp,
      show β * (n : ℝ) + β = β * ((n : ℝ) + 1) by ring, pow_succ']; ring
  have hterm_val : ∀ n : ℕ, IntegrableOn (term n) (Set.Ioo 0 T) ∧
      ∫ z in Set.Ioo 0 T, term n z =
        μ * Real.Gamma (1 - β) * ((μ * T ^ β) ^ n / Real.Gamma (β * n + 1)) := fun n ↦ by
    have hbn1 : 0 < β * ((n : ℝ) + 1) := by positivity
    have hG_pos : 0 < Real.Gamma (β * ((n : ℝ) + 1)) := Real.Gamma_pos_of_pos hbn1
    have hbeta_int : IntervalIntegrable
        (fun u : ℝ ↦ u ^ (β * ((n : ℝ) + 1) - 1) * (1 - u) ^ (-β)) volume 0 1 := by
      simpa only [show (1 - β) - 1 = -β by ring] using
        TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hbn1 h1β
    have hcov : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
        term n (T * u) = (μ ^ (n + 1) * T ^ (β * n - 1) / Real.Gamma (β * ((n : ℝ) + 1))) *
          (u ^ (β * ((n : ℝ) + 1) - 1) * (1 - u) ^ (-β)) := fun u hu ↦ by
      rcases eq_or_lt_of_le hu.2 with rfl | hu1
      · simp [term, Real.zero_rpow (neg_ne_zero.mpr hβ0.ne')]
      · have h1u : 0 < 1 - u := sub_pos.mpr hu1
        have hTpow : T ^ (-β) * T ^ (β * ((n : ℝ) + 1) - 1) = T ^ (β * n - 1) := by
          rw [← Real.rpow_add hT]; congr 1; ring
        dsimp only [term]
        rw [show T - T * u = T * (1 - u) by ring, Real.mul_rpow hT.le h1u.le,
          Real.mul_rpow hT.le hu.1.le, ← hTpow]; ring
    have hterm_comp : IntervalIntegrable (fun u : ℝ ↦ term n (T * u)) volume 0 1 :=
      (hbeta_int.const_mul _).congr_ae ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
        (ae_of_all _ fun u hu ↦ by rw [uIoc_of_le zero_le_one] at hu; exact (hcov u hu).symm))
    refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
        ((IntervalIntegrable.comp_mul_left_iff hT.ne').mp
          (by simpa [zero_div, div_self hT.ne'] using hterm_comp))).mono_set
        Ioo_subset_Ioc_self, ?_⟩
    have hT_eq : ∫ z in (0 : ℝ)..T, term n z = T * ∫ u in (0 : ℝ)..1, term n (T * u) := by
      rw [intervalIntegral.mul_integral_comp_mul_left (f := term n) (a := 0) (b := 1) (c := T),
        mul_zero, mul_one]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le, hT_eq,
      intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_fun measurableSet_Ioc hcov, integral_const_mul,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hbeta_val := TauCeti.integral_rpow_mul_one_sub_rpow hbn1 h1β
    simp only [show (1 - β) - 1 = -β by ring] at hbeta_val
    have hTpow : T * T ^ (β * n - 1) = T ^ (β * n) := by
      nth_rw 1 [← Real.rpow_one T]; rw [← Real.rpow_add hT]; congr 1; ring
    rw [hbeta_val, ProbabilityTheory.beta, show β * ((n : ℝ) + 1) + (1 - β) = β * n + 1 by ring,
      mul_pow, ← Real.rpow_natCast (T ^ β), ← Real.rpow_mul hT.le, pow_succ']
    calc T * (μ * μ ^ n * T ^ (β * n - 1) / Real.Gamma (β * (↑n + 1)) *
            (Real.Gamma (β * (↑n + 1)) * Real.Gamma (1 - β) / Real.Gamma (β * ↑n + 1)))
        = (T * T ^ (β * n - 1)) * (μ * μ ^ n / Real.Gamma (β * (↑n + 1)) *
            (Real.Gamma (β * (↑n + 1)) * Real.Gamma (1 - β) / Real.Gamma (β * ↑n + 1))) := by ring
      _ = μ * Real.Gamma (1 - β) * (μ ^ n * T ^ (β * ↑n) / Real.Gamma (β * ↑n + 1)) := by
          rw [hTpow]; field_simp [hG_pos.ne']
  have hmeas_f : AEStronglyMeasurable f (volume.restrict (Set.Ioo 0 T)) :=
    ContinuousOn.aestronglyMeasurable ((ContinuousOn.rpow_const (continuousOn_const.sub
      continuousOn_id) fun z (hz : z ∈ Set.Ioo 0 T) ↦ Or.inl (sub_pos.mpr hz.2).ne').mul
      ((continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
        fun z (hz : z ∈ Set.Ioo 0 T) ↦ Or.inl hz.1.ne')).mul
        ((Real.contDiff_mittagLeffler hβ0 β).continuous.comp_continuousOn (continuousOn_const.mul
          (ContinuousOn.rpow_const continuousOn_id
            fun z (hz : z ∈ Set.Ioo 0 T) ↦ Or.inl hz.1.ne'))))) measurableSet_Ioo
  have hterm_nn : ∀ n : ℕ, ∀ z ∈ Set.Ioo 0 T, 0 ≤ term n z := fun n z hz ↦ by
    have := sub_pos.mpr hz.2; have := hz.1; dsimp only [term]; positivity
  have hl_eq : ∫⁻ z in Set.Ioo 0 T, ENNReal.ofReal (f z) =
      ENNReal.ofReal (μ * Real.Gamma (1 - β) * Real.mittagLefflerOne β (μ * T ^ β)) := by
    have hf_eq : ∀ᵐ z ∂(volume.restrict (Set.Ioo 0 T)),
        ENNReal.ofReal (f z) = ∑' n : ℕ, ENNReal.ofReal (term n z) :=
      (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun z hz ↦ by
        rw [← (hf_sum z hz).tsum_eq,
          ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hterm_nn n z hz) (hf_sum z hz).summable])
    rw [lintegral_congr_ae hf_eq, lintegral_tsum fun n ↦
      (hterm_val n).1.1.aemeasurable.ennreal_ofReal]
    have hterm_l : ∀ n : ℕ, ∫⁻ z in Set.Ioo 0 T, ENNReal.ofReal (term n z) =
        ENNReal.ofReal (μ * Real.Gamma (1 - β) * ((μ * T ^ β) ^ n / Real.Gamma (β * n + 1))) :=
      fun n ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (hterm_val n).1
          ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ (hterm_nn n))), (hterm_val n).2]
    simp_rw [hterm_l]
    have hs := (Real.hasSum_mittagLeffler hβ0 1 (μ * T ^ β)).mul_left (μ * Real.Gamma (1 - β))
    rw [← Real.mittagLefflerOne_def] at hs
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hs.summable, hs.tsum_eq]
  have hf_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 T)] f :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun z hz ↦ by
      rw [← (hf_sum z hz).tsum_eq]; exact tsum_nonneg fun n ↦ hterm_nn n z hz)
  refine ⟨⟨hmeas_f, by
    rw [HasFiniteIntegral, lintegral_congr_ae (hf_nn.mono fun z hz ↦ Real.eNorm_of_nonneg hz),
      hl_eq]; exact ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo,
    integral_eq_lintegral_of_nonneg_ae hf_nn hmeas_f, hl_eq, ENNReal.toReal_ofReal]
  have hml_nn : 0 ≤ Real.mittagLefflerOne β (μ * T ^ β) := by
    rw [Real.mittagLefflerOne_def, ← (Real.hasSum_mittagLeffler hβ0 1 (μ * T ^ β)).tsum_eq]
    exact tsum_nonneg fun n ↦ by positivity
  exact mul_nonneg (mul_nonneg hμ.le (Real.Gamma_pos_of_pos h1β).le) hml_nn

end MittagLefflerBarrier

/-- **Mittag-Leffler L1 Caputo lower barrier** (`0 < β < 1`): for a strictly increasing mesh
`t` on `Ici n₀` and `μ > 0` satisfying the step-size condition
`μ * Γ(2 - β) * (t k - t (k - 1)) ^ β ≤ 1` for every `k ∈ Icc (n₀ + 1) j`, the L1 Caputo
difference of `k ↦ E_{β, 1}(μ (t k - t n₀)^β)` at step `j` is at least
`(1 / 2) * μ * E_{β, 1}(μ (t j - t n₀)^β)`. -/
theorem l1CaputoDiff_mittagLefflerOne_ge {t : ℕ → ℝ} {β μ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hμ : 0 < μ) {n₀ j : ℕ} (ht : StrictMonoOn t (Set.Ici n₀)) (hj : n₀ < j)
    (hstep : ∀ k ∈ Finset.Icc (n₀ + 1) j, μ * Real.Gamma (2 - β) * (t k - t (k - 1)) ^ β ≤ 1) :
    (1 / 2 : ℝ) * μ * Real.mittagLefflerOne β (μ * (t j - t n₀) ^ β) ≤
      l1CaputoDiff t β n₀ (fun k ↦ Real.mittagLefflerOne β (μ * (t k - t n₀) ^ β)) j := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hG1β : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos h1β
  have hG2β : 0 < Real.Gamma (2 - β) := Real.Gamma_pos_of_pos (by linarith)
  set T : ℝ := t j - t n₀
  have hT : 0 < T := sub_pos.mpr (ht (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hj.le) hj)
  let s : ℕ → ℝ := fun k ↦ t k - t n₀
  set c : ℝ := μ ^ (1 / β)
  have hc : 0 < c := Real.rpow_pos_of_pos hμ _
  have hcβ : c ^ β = μ := by
    dsimp only [c]; rw [← Real.rpow_mul hμ.le, one_div_mul_cancel hβ0.ne', Real.rpow_one]
  let F : ℝ → ℝ := fun z ↦
    (T - z) ^ (-β) * (μ * z ^ (β - 1) * Real.mittagLeffler β β (μ * z ^ β))
  obtain ⟨hF_int, hF_val⟩ := integral_sub_rpow_mul_mittagLeffler_self hβ0 hβ1 hμ hT
  have hF_ii : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ T → IntervalIntegrable F volume x y :=
    fun hx hxy hy ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr
      ((hF_int.mono_set (Set.Ioo_subset_Ioo hx hy)).congr_set_ae Ioo_ae_eq_Ioc.symm)
  have hsplit_int : ∀ m : ℕ, n₀ ≤ m → m ≤ j →
      ∫ z in (0 : ℝ)..s m, F z = ∑ k ∈ Finset.Icc (n₀ + 1) m, ∫ z in s (k - 1)..s k, F z := by
    intro m hm₀ hmj
    induction m, hm₀ using Nat.le_induction with
    | base => simp [s]
    | succ m hm₀ ih =>
      have hsm0 : 0 ≤ s m := sub_nonneg.mpr
        (ht.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hm₀) hm₀)
      have hsm_le : s m ≤ s (m + 1) := sub_le_sub_right
        (ht.monotoneOn (Set.mem_Ici.mpr hm₀) (Set.mem_Ici.mpr (Nat.le_succ_of_le hm₀))
          (Nat.le_succ m)) _
      have hsm1_T : s (m + 1) ≤ T := sub_le_sub_right
        (ht.monotoneOn (Set.mem_Ici.mpr (Nat.le_succ_of_le hm₀)) (Set.mem_Ici.mpr hj.le) hmj) _
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hF_ii le_rfl hsm0 (hsm_le.trans hsm1_T)) (hF_ii hsm0 hsm_le hsm1_T),
        ih (Nat.le_of_succ_le hmj),
        show Finset.Icc (n₀ + 1) (m + 1) = insert (m + 1) (Finset.Icc (n₀ + 1) m) by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (fun hm_mem ↦ by have := (Finset.mem_Icc.mp hm_mem).2; omega),
        Nat.add_sub_cancel, add_comm]
  have hK_meas : Measurable (Real.mittagLefflerSpectralKernel β) :=
    Real.measurable_mittagLefflerSpectralKernel β
  have hstep_le : ∀ k ∈ Finset.Icc (n₀ + 1) j,
      (1 / 2 : ℝ) * (Real.Gamma (1 - β))⁻¹ * ∫ z in s (k - 1)..s k, F z ≤
        l1MeshWeight t β j k *
          (Real.mittagLefflerOne β (μ * s k ^ β) -
            Real.mittagLefflerOne β (μ * s (k - 1) ^ β)) := by
    intro k hk
    have hk_mem := Finset.mem_Icc.mp hk
    have hk1_ge : n₀ ≤ k - 1 := by omega
    have hk_lt : t (k - 1) < t k := ht (Set.mem_Ici.mpr hk1_ge)
      (Set.mem_Ici.mpr (by omega)) (by omega)
    set a : ℝ := s (k - 1); set b : ℝ := s k
    have ha0 : 0 ≤ a := sub_nonneg.mpr
      (ht.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hk1_ge) hk1_ge)
    have hab : a < b := sub_lt_sub_right hk_lt _
    have hbT : b ≤ T := sub_le_sub_right
      (ht.monotoneOn (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr hj.le) hk_mem.2) _
    have hba_eq : b - a = t k - t (k - 1) := by dsimp only [a, b, s]; ring
    have hpow_int : IntervalIntegrable (fun z : ℝ ↦ (T - z) ^ (-β)) volume a b := by
      simpa only [sub_sub_cancel] using ((intervalIntegral.intervalIntegrable_rpow'
        (a := T - b) (b := T - a) (by linarith : -1 < -β)).comp_sub_left T).symm
    have hpow_int_Ioo : IntegrableOn (fun z : ℝ ↦ (T - z) ^ (-β)) (Set.Ioo a b) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hpow_int).mono_set
        Set.Ioo_subset_Ioc_self
    have hW_eq : l1MeshWeight t β j k * Real.Gamma (1 - β) =
        (b - a)⁻¹ * ∫ z in a..b, (T - z) ^ (-β) := by
      rw [l1MeshWeight_eq_integral hβ1 ht hk_mem.1 j]
      have hcomp : ∫ z in a..b, (T - z) ^ (-β) = ∫ z in t (k - 1)..t k, (t j - z) ^ (-β) := by
        have h := intervalIntegral.integral_comp_add_right (fun z : ℝ ↦ (t j - z) ^ (-β)) (t n₀)
          (a := a) (b := b)
        simpa only [a, b, s, T, sub_add_cancel, show ∀ z : ℝ, t j - (z + t n₀) = t j - t n₀ - z from
          fun _ ↦ by ring] using h
      rw [hcomp, hba_eq]; field_simp [hG1β.ne', (sub_pos.mpr hk_lt).ne']
    have hW_pos : 0 < l1MeshWeight t β j k * Real.Gamma (1 - β) :=
      mul_pos (l1MeshWeight_pos hβ1 ht hk_mem.1 hk_mem.2) hG1β
    have ha_i : IntegrableOn (fun r : ℝ ↦
        Real.exp (-(c * a) * r) * Real.mittagLefflerSpectralKernel β r) (Set.Ioi 0) :=
      Real.integrableOn_exp_neg_mul_mittagLefflerSpectralKernel hβ0 hβ1 (mul_nonneg hc.le ha0)
    have hb_i : IntegrableOn (fun r : ℝ ↦
        Real.exp (-(c * b) * r) * Real.mittagLefflerSpectralKernel β r) (Set.Ioi 0) :=
      Real.integrableOn_exp_neg_mul_mittagLefflerSpectralKernel hβ0 hβ1
        (mul_nonneg hc.le (ha0.trans hab.le))
    have hE_diff : Real.mittagLefflerOne β (μ * b ^ β) - Real.mittagLefflerOne β (μ * a ^ β) =
        β⁻¹ * (Real.exp (c * b) - Real.exp (c * a)) +
          ∫ r in Set.Ioi (0 : ℝ),
            (Real.exp (-c * a * r) - Real.exp (-c * b * r)) *
              Real.mittagLefflerSpectralKernel β r := by
      rw [← show (c * a) ^ β = μ * a ^ β by rw [Real.mul_rpow hc.le ha0, hcβ],
        ← show (c * b) ^ β = μ * b ^ β by rw [Real.mul_rpow hc.le (ha0.trans hab.le), hcβ],
        Real.mittagLefflerOne_rpow_eq_exp_sub_integral hβ0 hβ1
          (mul_nonneg hc.le (ha0.trans hab.le)),
        Real.mittagLefflerOne_rpow_eq_exp_sub_integral hβ0 hβ1 (mul_nonneg hc.le ha0)]
      have hsub_int : (∫ r in Set.Ioi (0 : ℝ),
            Real.exp (-(c * a) * r) * Real.mittagLefflerSpectralKernel β r) -
          (∫ r in Set.Ioi (0 : ℝ),
            Real.exp (-(c * b) * r) * Real.mittagLefflerSpectralKernel β r) =
          ∫ r in Set.Ioi (0 : ℝ),
            (Real.exp (-c * a * r) - Real.exp (-c * b * r)) *
              Real.mittagLefflerSpectralKernel β r := by
        rw [← integral_sub ha_i hb_i]
        exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by simp only [neg_mul]; ring
      simp only [neg_mul] at hsub_int ⊢; rw [← hsub_int]; ring
    let E₁ : ℝ → ℝ := fun z ↦ (T - z) ^ (-β) * ((c / β) * Real.exp (c * z))
    let E₂ : ℝ → ℝ := fun z ↦ F z - E₁ z
    have hE₁_ii : IntervalIntegrable E₁ volume a b :=
      hpow_int.mul_continuousOn (Continuous.continuousOn (by fun_prop))
    have hE₂_int : IntegrableOn E₂ (Set.Ioo a b) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
        ((hF_ii ha0 hab.le hbT).sub hE₁_ii)).mono_set Set.Ioo_subset_Ioc_self
    have hpart1 : (1 / 2 : ℝ) * ∫ z in a..b, E₁ z ≤
        l1MeshWeight t β j k * Real.Gamma (1 - β) *
          (β⁻¹ * (Real.exp (c * b) - Real.exp (c * a))) := by
      have h1 : (c * (b - a)) ^ β ≤ (Real.Gamma (2 - β))⁻¹ := by
        rw [Real.mul_rpow hc.le (sub_pos.mpr hab).le, hcβ, hba_eq, ← one_div]
        exact (le_div_iff₀ hG2β).mpr (by linarith [hstep k hk])
      have h2 : c * (b - a) ≤ Real.Gamma (2 - β) ^ (-1 / β) := by
        have := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ 1 / β)
        rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hβ0.ne', Real.rpow_one,
          Real.inv_rpow hG2β.le, ← Real.rpow_neg hG2β.le, ← neg_div] at this
      have hhexp := half_mul_le_one_sub_exp_neg (mul_nonneg hc.le (sub_pos.mpr hab).le)
        (h2.trans ((rpow_neg_inv_Gamma_two_sub_le_exp_one_sub_eulerMascheroni hβ0 hβ1).trans
          exp_one_sub_eulerMascheroni_lt.le))
      have hE₁_ub : ∫ z in a..b, E₁ z ≤
          (∫ z in a..b, (T - z) ^ (-β)) * ((c / β) * Real.exp (c * b)) := by
        rw [← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_mono_on hab.le hE₁_ii (hpow_int.mul_const _) fun z hz ↦ ?_
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz.2 hc.le)) (by positivity))
          (Real.rpow_nonneg (sub_nonneg.mpr (hz.2.trans hbT)) _)
      have hhalf_eq : (1 / 2 : ℝ) * ((c / β) * Real.exp (c * b)) ≤
          (b - a)⁻¹ * (β⁻¹ * (Real.exp (c * b) - Real.exp (c * a))) := by
        have hmul := mul_le_mul_of_nonneg_left hhexp
          (by positivity : 0 ≤ Real.exp (c * b) / (β * (b - a)))
        have hexp_ca : Real.exp (c * b) * Real.exp (-(c * (b - a))) = Real.exp (c * a) := by
          rw [← Real.exp_add]; congr 1; ring
        have hl : Real.exp (c * b) / (β * (b - a)) * (c * (b - a) / 2) =
            (1 / 2) * ((c / β) * Real.exp (c * b)) := by field_simp [hβ0.ne', (sub_pos.mpr hab).ne']
        have hr : Real.exp (c * b) / (β * (b - a)) * (1 - Real.exp (-(c * (b - a)))) =
            (b - a)⁻¹ * (β⁻¹ * (Real.exp (c * b) - Real.exp (c * a))) := by
          calc Real.exp (c * b) / (β * (b - a)) * (1 - Real.exp (-(c * (b - a))))
              = (Real.exp (c * b) - Real.exp (c * b) * Real.exp (-(c * (b - a)))) /
                  (β * (b - a)) := by ring
            _ = _ := by rw [hexp_ca]; field_simp [hβ0.ne', (sub_pos.mpr hab).ne']
        linarith
      calc (1 / 2 : ℝ) * ∫ z in a..b, E₁ z
          ≤ (∫ z in a..b, (T - z) ^ (-β)) * ((1 / 2 : ℝ) * ((c / β) * Real.exp (c * b))) := by
            linarith [mul_le_mul_of_nonneg_left hE₁_ub (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        _ ≤ (∫ z in a..b, (T - z) ^ (-β)) *
              ((b - a)⁻¹ * (β⁻¹ * (Real.exp (c * b) - Real.exp (c * a)))) :=
            mul_le_mul_of_nonneg_left hhalf_eq (intervalIntegral.integral_nonneg hab.le
              fun z hz ↦ Real.rpow_nonneg (sub_nonneg.mpr (hz.2.trans hbT)) _)
        _ = _ := by rw [hW_eq]; ring
    have hE₂_eq : ∀ z ∈ Set.Ioo a b, E₂ z = (T - z) ^ (-β) *
        ∫ r in Set.Ioi (0 : ℝ),
          c * r * Real.exp (-c * z * r) * Real.mittagLefflerSpectralKernel β r := fun z hz ↦ by
      have hd := (Real.deriv_mittagLefflerOne_rpow_stieltjes hβ0 hβ1 hμ
        (lt_of_le_of_lt ha0 hz.1)).1
      dsimp only [E₂, E₁, F]
      rw [show μ * z ^ (β - 1) * Real.mittagLeffler β β (μ * z ^ β) = (c / β) * Real.exp (c * z) +
          ∫ r in Set.Ioi (0 : ℝ),
            c * r * Real.exp (-c * z * r) * Real.mittagLefflerSpectralKernel β r from hd]
      ring
    have hE₂_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo a b)] E₂ :=
      (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun z hz ↦ by
        rw [hE₂_eq z hz]
        exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (hz.2.le.trans hbT)) _)
          (setIntegral_nonneg measurableSet_Ioi fun r hr ↦ by
            have := Real.mittagLefflerSpectralKernel_nonneg hβ0 hβ1 (Set.mem_Ioi.mp hr)
            have := (Set.mem_Ioi.mp hr).le; positivity))
    have hpart2 : ∫ z in a..b, E₂ z ≤
        l1MeshWeight t β j k * Real.Gamma (1 - β) *
          ∫ r in Set.Ioi (0 : ℝ),
            (Real.exp (-c * a * r) - Real.exp (-c * b * r)) *
              Real.mittagLefflerSpectralKernel β r := by
      have hcheb : ∀ r : ℝ, 0 < r →
          ∫ z in Set.Ioo a b, (T - z) ^ (-β) * (c * r * Real.exp (-c * z * r)) ≤
            ((b - a)⁻¹ * ∫ z in a..b, (T - z) ^ (-β)) *
              (Real.exp (-c * a * r) - Real.exp (-c * b * r)) := fun r hr ↦ by
        let g : ℝ → ℝ := fun z ↦ c * r * Real.exp (-c * z * r)
        have hcb := chebyshev_monotone_antitone hab (f := fun z ↦ (T - z) ^ (-β)) (g := g)
          (fun _ _ _ hy hxy ↦ Real.rpow_le_rpow_of_nonpos
            (sub_pos.mpr (hy.2.trans_le hbT)) (sub_le_sub_left hxy T) (by linarith))
          (fun _ _ _ _ hxy ↦ mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith [mul_pos hc hr])) (by positivity))
          hpow_int_Ioo
          (((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
            (Continuous.intervalIntegrable (by fun_prop) a b)).mono_set Set.Ioo_subset_Ioc_self)
          (((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
            (hpow_int.mul_continuousOn (by fun_prop))).mono_set Set.Ioo_subset_Ioc_self)
        have hd : ∀ z ∈ Set.uIcc a b,
            HasDerivAt (fun w : ℝ ↦ -Real.exp (-c * w * r)) (g z) z := fun z _ ↦ by
          have hm : HasDerivAt (fun w : ℝ ↦ -c * w * r) (-c * r) z := by
            simpa [mul_assoc] using ((hasDerivAt_id z).const_mul (-c)).mul_const r
          exact ((Real.hasDerivAt_exp _).comp z hm).neg.congr_deriv (by dsimp only [g]; ring)
        have hg_val : ∫ z in Set.Ioo a b, g z = Real.exp (-c * a * r) - Real.exp (-c * b * r) := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
            intervalIntegral.integral_eq_sub_of_hasDerivAt hd
              (Continuous.intervalIntegrable (by fun_prop) a b)]
          ring
        rw [hg_val] at hcb
        simpa only [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo] using hcb
      let μz := volume.restrict (Set.Ioo a b); let μr := volume.restrict (Set.Ioi (0 : ℝ))
      let G : ℝ → ℝ → ℝ≥0∞ := fun z r ↦ ENNReal.ofReal
        ((T - z) ^ (-β) * (c * r * Real.exp (-c * z * r) * Real.mittagLefflerSpectralKernel β r))
      have hG_meas : Measurable (Function.uncurry G) := ENNReal.measurable_ofReal.comp
        (((measurable_const.sub measurable_fst).pow_const (-β)).mul
          (((measurable_const.mul measurable_snd).mul (Real.measurable_exp.comp
            ((measurable_const.mul measurable_fst).mul measurable_snd))).mul
            (hK_meas.comp measurable_snd)))
      have hlint_lhs : ENNReal.ofReal (∫ z in Set.Ioo a b, E₂ z) =
          ∫⁻ z, ∫⁻ r, G z r ∂μr ∂μz := by
        rw [ofReal_integral_eq_lintegral_ofReal hE₂_int hE₂_nn]
        refine lintegral_congr_ae
          ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun z hz ↦ ?_))
        dsimp only
        have hrz_int := (Real.deriv_mittagLefflerOne_rpow_stieltjes hβ0 hβ1 hμ
          (lt_of_le_of_lt ha0 hz.1)).2
        have hT_nn : 0 ≤ (T - z) ^ (-β) := Real.rpow_nonneg (sub_nonneg.mpr (hz.2.le.trans hbT)) _
        rw [hE₂_eq z hz, ← integral_const_mul,
          ofReal_integral_eq_lintegral_ofReal (hrz_int.const_mul _)
            ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun r hr ↦ by
              have := Real.mittagLefflerSpectralKernel_nonneg hβ0 hβ1 (Set.mem_Ioi.mp hr)
              have := (Set.mem_Ioi.mp hr).le; positivity))]
      let rhs_r : ℝ → ℝ := fun r ↦ l1MeshWeight t β j k * Real.Gamma (1 - β) *
        ((Real.exp (-c * a * r) - Real.exp (-c * b * r)) * Real.mittagLefflerSpectralKernel β r)
      have hrhs_int : IntegrableOn rhs_r (Set.Ioi 0) :=
        ((ha_i.sub hb_i).congr_fun (fun r _ ↦ by
          simp only [Pi.sub_apply, neg_mul]; ring) measurableSet_Ioi).const_mul _
      have hrhs_nn : 0 ≤ᵐ[μr] rhs_r := (ae_restrict_iff' measurableSet_Ioi).mpr
        (ae_of_all _ fun r hr ↦ mul_nonneg hW_pos.le (mul_nonneg
          (sub_nonneg.mpr
            (Real.exp_le_exp.mpr (by nlinarith [hab, mul_pos hc (Set.mem_Ioi.mp hr)])))
          (Real.mittagLefflerSpectralKernel_nonneg hβ0 hβ1 (Set.mem_Ioi.mp hr))))
      have hlint_rhs : ∫⁻ r, ∫⁻ z, G z r ∂μz ∂μr ≤ ENNReal.ofReal (∫ r in Set.Ioi 0, rhs_r r) := by
        rw [ofReal_integral_eq_lintegral_ofReal hrhs_int hrhs_nn]
        refine lintegral_mono_ae
          ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun r hr ↦ ?_))
        have hr0 : 0 < r := Set.mem_Ioi.mp hr
        have hKnn := Real.mittagLefflerSpectralKernel_nonneg hβ0 hβ1 hr0
        have hG_eq : ∫⁻ z, G z r ∂μz = ENNReal.ofReal (∫ z in Set.Ioo a b,
            (T - z) ^ (-β) * (c * r * Real.exp (-c * z * r)) *
              Real.mittagLefflerSpectralKernel β r) := by
          rw [ofReal_integral_eq_lintegral_ofReal
            ((((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
              (hpow_int.mul_continuousOn (by fun_prop))).mono_set
              Set.Ioo_subset_Ioc_self).mul_const _)
            ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun z hz ↦
              mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (hz.2.le.trans hbT)) _)
                (mul_nonneg (mul_nonneg hc.le hr0.le) (Real.exp_pos _).le)) hKnn))]
          refine lintegral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only [G]; congr 1; ring
        rw [hG_eq, integral_mul_const]
        exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (hcheb r hr0) hKnn).trans_eq
          (by dsimp only [rhs_r]; rw [← hW_eq]; ring))
      have hENN : ENNReal.ofReal (∫ z in Set.Ioo a b, E₂ z) ≤
          ENNReal.ofReal (∫ r in Set.Ioi 0, rhs_r r) := by
        rw [hlint_lhs, MeasureTheory.lintegral_lintegral_swap hG_meas.aemeasurable]; exact hlint_rhs
      have hle_Ioo : ∫ z in Set.Ioo a b, E₂ z ≤ ∫ r in Set.Ioi 0, rhs_r r :=
        (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg measurableSet_Ioi fun r hr ↦
          mul_nonneg hW_pos.le (mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
            (by nlinarith [hab, mul_pos hc (Set.mem_Ioi.mp hr)])))
            (Real.mittagLefflerSpectralKernel_nonneg hβ0 hβ1 (Set.mem_Ioi.mp hr))))).mp hENN
      dsimp only [rhs_r] at hle_Ioo; rw [integral_const_mul] at hle_Ioo
      simpa only [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
        using hle_Ioo
    have hF_split : ∫ z in a..b, F z = (∫ z in a..b, E₁ z) + ∫ z in a..b, E₂ z := by
      rw [← intervalIntegral.integral_add hE₁_ii ((hF_ii ha0 hab.le hbT).sub hE₁_ii)]
      exact intervalIntegral.integral_congr fun z _ ↦ show F z = E₁ z + (F z - E₁ z) by ring
    have hE₂_nn_val : 0 ≤ ∫ z in a..b, E₂ z := by
      rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
      exact integral_nonneg_of_ae hE₂_nn
    have h12_sum : (1 / 2 : ℝ) * ((∫ z in a..b, E₁ z) + ∫ z in a..b, E₂ z) ≤
        l1MeshWeight t β j k * Real.Gamma (1 - β) *
          (Real.mittagLefflerOne β (μ * b ^ β) - Real.mittagLefflerOne β (μ * a ^ β)) := by
      rw [hE_diff, mul_add]; nlinarith [hpart1, hpart2, hE₂_nn_val]
    calc (1 / 2 : ℝ) * (Real.Gamma (1 - β))⁻¹ * ∫ z in a..b, F z
        = (Real.Gamma (1 - β))⁻¹ * ((1 / 2 : ℝ) * ((∫ z in a..b, E₁ z) + ∫ z in a..b, E₂ z)) := by
          rw [hF_split]; ring
      _ ≤ (Real.Gamma (1 - β))⁻¹ * (l1MeshWeight t β j k * Real.Gamma (1 - β) *
            (Real.mittagLefflerOne β (μ * b ^ β) - Real.mittagLefflerOne β (μ * a ^ β))) :=
          mul_le_mul_of_nonneg_left h12_sum (inv_nonneg.mpr hG1β.le)
      _ = _ := by field_simp [hG1β.ne']
  calc (1 / 2 : ℝ) * μ * Real.mittagLefflerOne β (μ * (t j - t n₀) ^ β)
      = (1 / 2 : ℝ) * μ * Real.mittagLefflerOne β (μ * T ^ β) := rfl
    _ = (1 / 2 : ℝ) * (Real.Gamma (1 - β))⁻¹ * ∫ z in (0 : ℝ)..T, F z := by
        rw [hF_val]; field_simp [hG1β.ne']
    _ = ∑ k ∈ Finset.Icc (n₀ + 1) j,
          (1 / 2 : ℝ) * (Real.Gamma (1 - β))⁻¹ * ∫ z in s (k - 1)..s k, F z := by
        rw [hsplit_int j hj.le le_rfl, Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.Icc (n₀ + 1) j, l1MeshWeight t β j k *
          (Real.mittagLefflerOne β (μ * s k ^ β) -
            Real.mittagLefflerOne β (μ * s (k - 1) ^ β)) :=
        Finset.sum_le_sum hstep_le
    _ = l1CaputoDiff t β n₀ (fun k ↦ Real.mittagLefflerOne β (μ * (t k - t n₀) ^ β)) j := by
        rw [l1CaputoDiff_def]; simp_rw [smul_eq_mul, s]

/-! ### 2. Linear Discrete Fractional L1 Gronwall Inequalities -/

section LinearGronwall

private lemma abel_sum_caputo_self (t : ℕ → ℝ) (β : ℝ) {n₀ m : ℕ} (hm : n₀ < m) (z : ℕ → ℝ) :
    l1CaputoDiff t β n₀ z m =
      l1MeshWeight t β m m * z m - l1MeshWeight t β m (n₀ + 1) * z n₀ -
        ∑ k ∈ Finset.Icc (n₀ + 1) (m - 1),
          (l1MeshWeight t β m (k + 1) - l1MeshWeight t β m k) * z k := by
  rw [l1CaputoDiff_def]
  simp only [smul_eq_mul]
  have hshift : ∑ k ∈ Finset.Icc (n₀ + 1) m, l1MeshWeight t β m k * z (k - 1) =
      ∑ k ∈ Finset.Icc n₀ (m - 1), l1MeshWeight t β m (k + 1) * z k :=
    Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun k hk ↦ ⟨k + 1, by simp only [Finset.mem_Icc] at hk ⊢; omega, by simp⟩)
      (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; rw [Nat.sub_add_cancel (by omega)])
  rw [show ∑ k ∈ Finset.Icc (n₀ + 1) m, l1MeshWeight t β m k * (z k - z (k - 1)) =
      (∑ k ∈ Finset.Icc (n₀ + 1) m, l1MeshWeight t β m k * z k) -
        ∑ k ∈ Finset.Icc (n₀ + 1) m, l1MeshWeight t β m k * z (k - 1) from by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    hshift,
    show Finset.Icc (n₀ + 1) m = insert m (Finset.Icc (n₀ + 1) (m - 1)) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; omega),
    show Finset.Icc n₀ (m - 1) = insert n₀ (Finset.Icc (n₀ + 1) (m - 1)) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; omega),
    show ∑ k ∈ Finset.Icc (n₀ + 1) (m - 1), (l1MeshWeight t β m (k +
      1) - l1MeshWeight t β m k) * z k =
      (∑ k ∈ Finset.Icc (n₀ + 1) (m - 1), l1MeshWeight t β m (k + 1) * z k) -
        ∑ k ∈ Finset.Icc (n₀ + 1) (m - 1), l1MeshWeight t β m k * z k from by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  ring

private lemma l1CaputoDiff_le_of_le_past {t : ℕ → ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {n₀ m : ℕ} (ht : StrictMonoOn t (Set.Ici n₀)) (hm : n₀ < m) {z : ℕ → ℝ}
    (hz_past : ∀ k ∈ Finset.Icc n₀ (m - 1), z k ≤ 0) :
    l1MeshWeight t β m m * z m ≤ l1CaputoDiff t β n₀ z m := by
  rw [abel_sum_caputo_self t β hm z]
  have h0_le : 0 ≤ -(l1MeshWeight t β m (n₀ + 1) * z n₀) := by
    have hw0 := l1MeshWeight_pos hβ1 ht (Nat.lt_succ_self n₀) hm
    have hz0 := hz_past n₀ (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_sub_one_of_lt hm⟩)
    nlinarith
  have hsum_le : ∑ k ∈ Finset.Icc (n₀ + 1) (m - 1),
      (l1MeshWeight t β m (k + 1) - l1MeshWeight t β m k) * z k ≤ 0 :=
    Finset.sum_nonpos fun k hk ↦ by
      have hk_mem := Finset.mem_Icc.mp hk
      have hw_mono := l1MeshWeight_mono hβ0 hβ1 ht (n := m) hk_mem.1 (by omega)
      have hzk := hz_past k (Finset.mem_Icc.mpr ⟨by omega, hk_mem.2⟩)
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw_mono) hzk
  linarith

private def stepInd (n₀ k : ℕ) : ℝ := if k ≤ n₀ then 0 else 1

private lemma l1CaputoDiff_stepInd_mul (t : ℕ → ℝ) (β : ℝ) {n₀ j : ℕ} (hj : n₀ < j)
    (f : ℕ → ℝ) :
    l1CaputoDiff t β n₀ (fun k ↦ stepInd n₀ k * f k) j =
      l1CaputoDiff t β n₀ f j + l1MeshWeight t β j (n₀ + 1) * f n₀ := by
  rw [l1CaputoDiff_def, l1CaputoDiff_def]
  simp only [smul_eq_mul]
  have hIcc : Finset.Icc (n₀ + 1) j = insert (n₀ + 1) (Finset.Icc (n₀ + 2) j) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  simp only [Nat.add_sub_cancel]
  have hhead : l1MeshWeight t β j (n₀ + 1) *
      (stepInd n₀ (n₀ + 1) * f (n₀ + 1) - stepInd n₀ n₀ * f n₀) =
      l1MeshWeight t β j (n₀ + 1) * (f (n₀ + 1) - f n₀) + l1MeshWeight t β j (n₀ + 1) * f n₀ := by
    simp [stepInd]; ring
  have htail : ∑ k ∈ Finset.Icc (n₀ + 2) j,
      l1MeshWeight t β j k * (stepInd n₀ k * f k - stepInd n₀ (k - 1) * f (k - 1)) =
      ∑ k ∈ Finset.Icc (n₀ + 2) j, l1MeshWeight t β j k * (f k - f (k - 1)) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hk_gt : n₀ + 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have h1 : ¬ k ≤ n₀ := by omega
      have h2 : ¬ k - 1 ≤ n₀ := by omega
      simp [stepInd, h1, h2]
  rw [hhead, htail]; ring

/-- **Discrete linear L1 Gronwall inequality**: for `0 < β < 1`, `0 ≤ μ`, `0 ≤ a`, a strictly
increasing mesh `t` on `Set.Ici n₀` satisfying `2 * μ * Γ(2 - β) * (t k - t (k - 1)) ^ β ≤ 1` for
all `n₀ < k ≤ n`, if `w n₀ ≤ a` and `l1CaputoDiff t β n₀ w j ≤ μ * w j + g j` for all
`n₀ < j ≤ n`, then
`w n ≤ Real.mittagLefflerOne β (2 * μ * (t n - t n₀) ^ β) * (a + G_max)`,
where `G_max = max 0 (max_{n₀ < j ≤ n} Γ(1 - β) (t j - t n₀)^β g j)`. -/
theorem l1_gronwall_linear {t : ℕ → ℝ} {β μ a : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hμ : 0 ≤ μ) (ha : 0 ≤ a) {n₀ n : ℕ} (ht : StrictMonoOn t (Set.Ici n₀)) (hn : n₀ < n)
    (hstep : ∀ k ∈ Finset.Icc (n₀ + 1) n,
      2 * μ * Real.Gamma (2 - β) * (t k - t (k - 1)) ^ β ≤ 1)
    {w g : ℕ → ℝ} (hw0 : w n₀ ≤ a)
    (hdiff : ∀ j ∈ Finset.Icc (n₀ + 1) n, l1CaputoDiff t β n₀ w j ≤ μ * w j + g j) :
    w n ≤ Real.mittagLefflerOne β (2 * μ * (t n - t n₀) ^ β) *
      (a + max 0 ((Finset.Icc (n₀ + 1) n).sup' ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩
        (fun j ↦ Real.Gamma (1 - β) * (t j - t n₀) ^ β * g j))) := by
  let hne : (Finset.Icc (n₀ + 1) n).Nonempty := ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩
  let G_max : ℝ := max 0 ((Finset.Icc (n₀ + 1) n).sup' hne
    (fun j ↦ Real.Gamma (1 - β) * (t j - t n₀) ^ β * g j))
  have hG_nn : 0 ≤ G_max := le_max_left 0 _
  have hG1 : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (sub_pos.mpr hβ1)
  have hG2 : 0 < Real.Gamma (2 - β) := Real.Gamma_pos_of_pos (by linarith)
  let f : ℕ → ℝ := fun k ↦ Real.mittagLefflerOne β (2 * μ * (t k - t n₀) ^ β)
  have hf_n0 : f n₀ = 1 := by simp [f, Real.zero_rpow hβ0.ne']
  have hf_ge1 : ∀ k : ℕ, n₀ ≤ k → 1 ≤ f k := fun k hk ↦ by
    have h0 : Real.mittagLefflerOne β 0 = 1 := by simp
    rw [← h0]
    have htk : 0 ≤ 2 * μ * (t k - t n₀) ^ β :=
      mul_nonneg (by positivity) (Real.rpow_nonneg
        (sub_nonneg.mpr (ht.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hk) hk)) _)
    exact Real.mittagLefflerOne_mono hβ0 le_rfl htk
  let B : ℕ → ℝ := fun k ↦ (a + G_max * stepInd n₀ k) * f k
  have hB_diff : ∀ j ∈ Finset.Icc (n₀ + 1) n, μ * B j + g j ≤ l1CaputoDiff t β n₀ B j := by
    intro j hj
    have hj_pos : n₀ < j := (Finset.mem_Icc.mp hj).1
    have htj_pos : 0 < t j - t n₀ :=
      sub_pos.mpr (ht (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hj_pos.le) hj_pos)
    have hB_eq : B = (a • f) + (G_max • fun k ↦ stepInd n₀ k * f k) := by
      ext k; dsimp only [B, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hB_eq, l1CaputoDiff_add, l1CaputoDiff_smul, l1CaputoDiff_smul,
      l1CaputoDiff_stepInd_mul t β hj_pos f, hf_n0, mul_one]
    have hf_diff : μ * f j ≤ l1CaputoDiff t β n₀ f j := by
      rcases hμ.eq_or_lt with rfl | hμ_pos
      · simp [f, l1CaputoDiff_const]
      · have hbar := l1CaputoDiff_mittagLefflerOne_ge hβ0 hβ1 (by positivity : 0 < 2 * μ)
          ht hj_pos fun k hk ↦ hstep k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
            (Finset.mem_Icc.mp hk).2.trans (Finset.mem_Icc.mp hj).2⟩)
        dsimp only [f]; linarith
    have hw_ge : (t j - t n₀) ^ (-β) / Real.Gamma (1 - β) ≤ l1MeshWeight t β j (n₀ + 1) := by
      simpa using l1MeshWeight_ge_div_gamma hβ0.le hβ1 ht (Nat.lt_succ_self n₀) hj_pos
    have hg_le : g j ≤ G_max * l1MeshWeight t β j (n₀ + 1) := by
      have hsup : Real.Gamma (1 - β) * (t j - t n₀) ^ β * g j ≤ G_max :=
        (Finset.le_sup' (fun k ↦ Real.Gamma (1 - β) * (t k - t n₀) ^ β * g k) hj).trans
          (le_max_right _ _)
      have h1 : g j ≤ G_max * ((t j - t n₀) ^ (-β) / Real.Gamma (1 - β)) := by
        rw [Real.rpow_neg htj_pos.le, div_eq_mul_inv, mul_comm ((t j - t n₀) ^ β)⁻¹]
        have hpos : 0 < Real.Gamma (1 - β) * (t j - t n₀) ^ β :=
          mul_pos hG1 (Real.rpow_pos_of_pos htj_pos β)
        rw [← mul_inv, ← div_eq_mul_inv, le_div_iff₀ hpos]
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hw_ge hG_nn)
    have hBj_eq : ((a • f) + (G_max • fun k ↦ stepInd n₀ k * f k)) j = (a + G_max) * f j := by
      dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stepInd]
      rw [ite_eq_right (Nat.not_le_of_lt hj_pos)]; ring
    rw [hBj_eq]
    simp only [smul_eq_mul]
    nlinarith [hf_ge1 j hj_pos.le]
  have hle_all : ∀ m : ℕ, n₀ ≤ m → m ≤ n → w m ≤ B m := by
    intro m hm₀ hmn
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases eq_or_lt_of_le hm₀ with rfl | hm_gt
      · simpa [B, stepInd, hf_n0] using hw0
      · by_contra hlt
        push Not at hlt
        have hm_mem : m ∈ Finset.Icc (n₀ + 1) n := Finset.mem_Icc.mpr ⟨hm_gt, hmn⟩
        have hz_past : ∀ k ∈ Finset.Icc n₀ (m - 1), w k - B k ≤ 0 := fun k hk ↦ by
          have hk_mem := Finset.mem_Icc.mp hk
          exact sub_nonpos.mpr (ih k (by omega) hk_mem.1 (by omega))
        have hcap_le := l1CaputoDiff_le_of_le_past hβ0.le hβ1 ht hm_gt hz_past
        have hcap_sub : l1CaputoDiff t β n₀ (fun k ↦ w k - B k) m ≤ μ * (w m - B m) := by
          change l1CaputoDiff t β n₀ (w - B) m ≤ μ * (w m - B m)
          rw [l1CaputoDiff_sub]
          linarith [hdiff m hm_mem, hB_diff m hm_mem]
        have hstep_m := hstep m hm_mem
        have hstep_pos : 0 < t m - t (m - 1) := l1Step_pos ht hm_gt
        have hWm : 2 * μ ≤ l1MeshWeight t β m m := by
          rw [l1MeshWeight_self hβ1 (sub_pos.mp hstep_pos), Real.rpow_neg hstep_pos.le,
            div_eq_mul_inv, ← mul_inv]
          have hpos : 0 < (t m - t (m - 1)) ^ β * Real.Gamma (2 - β) :=
            mul_pos (Real.rpow_pos_of_pos hstep_pos β) hG2
          rw [← one_div, le_div_iff₀ hpos]; linarith
        have hWm_pos : 0 < l1MeshWeight t β m m := l1MeshWeight_pos hβ1 ht hm_gt le_rfl
        have hzm_pos : 0 < w m - B m := sub_pos.mpr hlt
        have hprod : l1MeshWeight t β m m * (w m - B m) ≤ μ * (w m - B m) := hcap_le.trans hcap_sub
        nlinarith
  have hfin := hle_all n hn.le le_rfl
  dsimp only [B, stepInd, f] at hfin
  rw [ite_eq_right (Nat.not_le_of_lt hn), mul_one, mul_comm] at hfin
  exact hfin

/-- Uniform step-bound specialization of `l1_gronwall_linear`. -/
theorem l1_gronwall_linear_of_step_le {t : ℕ → ℝ} {β μ a τ_max : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hμ : 0 ≤ μ) (ha : 0 ≤ a) {n₀ n : ℕ} (ht : StrictMonoOn t (Set.Ici n₀)) (hn : n₀ < n)
    (hτ : ∀ k ∈ Finset.Icc (n₀ + 1) n, t k - t (k - 1) ≤ τ_max)
    (hstep : 2 * μ * Real.Gamma (2 - β) * τ_max ^ β ≤ 1)
    {w g : ℕ → ℝ} (hw0 : w n₀ ≤ a)
    (hdiff : ∀ j ∈ Finset.Icc (n₀ + 1) n, l1CaputoDiff t β n₀ w j ≤ μ * w j + g j) :
    w n ≤ Real.mittagLefflerOne β (2 * μ * (t n - t n₀) ^ β) *
      (a + max 0 ((Finset.Icc (n₀ + 1) n).sup' ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩
        (fun j ↦ Real.Gamma (1 - β) * (t j - t n₀) ^ β * g j))) :=
  l1_gronwall_linear hβ0 hβ1 hμ ha ht hn (fun k hk ↦ by
    have hk_pos : 0 ≤ t k - t (k - 1) := (l1Step_pos ht (Finset.mem_Icc.mp hk).1).le
    have hpow : (t k - t (k - 1)) ^ β ≤ τ_max ^ β := Real.rpow_le_rpow hk_pos (hτ k hk) hβ0.le
    have hcoeff : 0 ≤ 2 * μ * Real.Gamma (2 - β) :=
      mul_nonneg (by positivity) (Real.Gamma_pos_of_pos (by linarith)).le
    exact (mul_le_mul_of_nonneg_left hpow hcoeff).trans hstep) hw0 hdiff

end LinearGronwall

/-! ### 3. Coupled Squared Discrete Fractional L1 Gronwall Inequalities -/

section CoupledGronwall

/-- **Coupled squared discrete fractional L1 Gronwall inequality** (cf. Liao–McLean–Zhang 2018 /
Lyu–Vong 2022 / Cen–Ou–Vong–Wang): for `0 < β < 1`, `0 ≤ Λ`, strictly increasing `t` on
`Set.Ici n₀` with `4 * Λ * Γ(2 - β) * (t k - t (k - 1)) ^ β ≤ 1`, nonnegative sequences `lam`,
`g`, `u`, `v` with `∑_{m < n - n₀} lam m ≤ Λ`, and
`l1CaputoDiff t β n₀ (fun k ↦ u k ^ 2 + v k ^ 2) j ≤`
`(∑ k ∈ Icc (n₀ + 1) j, lam (j - k) * (u k + v k) ^ 2) + (u j + v j) * g j`, we have
`u n + v n ≤ 2 * E_{β, 1}(4 * Λ * (t n - t n₀)^β) *`
`(u n₀ + v n₀ + max_{n₀ < k ≤ n} ∑_{j = n₀ + 1}^k P_{k-j}^{(k)} g j)`. -/
theorem l1_gronwall_coupled_sq {t : ℕ → ℝ} {β Λ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hΛ : 0 ≤ Λ) {n₀ n : ℕ} (ht : StrictMonoOn t (Set.Ici n₀)) (hn : n₀ < n)
    (hstep : ∀ k ∈ Finset.Icc (n₀ + 1) n,
      4 * Λ * Real.Gamma (2 - β) * (t k - t (k - 1)) ^ β ≤ 1)
    {lam g u v : ℕ → ℝ}
    (hlam_nn : ∀ m < n - n₀, 0 ≤ lam m)
    (hlam_sum : ∑ m ∈ Finset.range (n - n₀), lam m ≤ Λ)
    (hg_nn : ∀ j ∈ Finset.Icc (n₀ + 1) n, 0 ≤ g j)
    (hu_nn : ∀ k ∈ Finset.Icc n₀ n, 0 ≤ u k)
    (hv_nn : ∀ k ∈ Finset.Icc n₀ n, 0 ≤ v k)
    (hineq : ∀ j ∈ Finset.Icc (n₀ + 1) n,
      l1CaputoDiff t β n₀ (fun k ↦ u k ^ 2 + v k ^ 2) j ≤
        (∑ k ∈ Finset.Icc (n₀ + 1) j, lam (j - k) * (u k + v k) ^ 2) + (u j + v j) * g j) :
    u n + v n ≤ 2 * Real.mittagLefflerOne β (4 * Λ * (t n - t n₀) ^ β) *
      (u n₀ + v n₀ +
        (Finset.Icc (n₀ + 1) n).sup' ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩
          (fun k ↦ ∑ j ∈ Finset.Icc (n₀ + 1) k, l1CompKernelP t β n₀ k j * g j)) := by
  let hne : (Finset.Icc (n₀ + 1) n).Nonempty := ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩
  let W : ℕ → ℝ := fun k ↦ Real.sqrt (u k ^ 2 + v k ^ 2)
  let S : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.Icc (n₀ + 1) k, l1CompKernelP t β n₀ k j * g j
  let supS : ℝ := (Finset.Icc (n₀ + 1) n).sup' hne S
  let A : ℝ := W n₀ + Real.sqrt 2 * supS
  have hW_nn : ∀ k : ℕ, 0 ≤ W k := fun _ ↦ Real.sqrt_nonneg _
  have hW_sq : ∀ k : ℕ, W k ^ 2 = u k ^ 2 + v k ^ 2 := fun k ↦
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hsum_le_2W : ∀ k : ℕ, u k + v k ≤ Real.sqrt 2 * W k := fun k ↦ by
    have hsq : (u k + v k) ^ 2 ≤ (Real.sqrt 2 * W k) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two, hW_sq k]
      nlinarith [sq_nonneg (u k - v k)]
    exact le_trans (le_abs_self _) ((sq_le_sq.mp hsq).trans_eq
      (abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hW_nn k))))
  have hsum_sq_le_2W : ∀ k : ℕ, (u k + v k) ^ 2 ≤ 2 * W k ^ 2 := fun k ↦ by
    rw [hW_sq k]; nlinarith [sq_nonneg (u k - v k)]
  have hS_nn : ∀ k ∈ Finset.Icc (n₀ + 1) n, 0 ≤ S k := fun k hk ↦
    Finset.sum_nonneg fun j hj ↦ mul_nonneg (l1CompKernelP_nonneg hβ0.le hβ1 ht)
      (hg_nn j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
        (Finset.mem_Icc.mp hj).2.trans (Finset.mem_Icc.mp hk).2⟩))
  have hsupS_nn : 0 ≤ supS :=
    (hS_nn n (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)).trans
      (Finset.le_sup' S (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩))
  have hA_nn : 0 ≤ A := add_nonneg (hW_nn n₀) (mul_nonneg (Real.sqrt_nonneg _) hsupS_nn)
  have hquad_inv : ∀ m ∈ Finset.Icc (n₀ + 1) n,
      W m ^ 2 ≤ W n₀ ^ 2 +
        ∑ j ∈ Finset.Icc (n₀ + 1) m, l1CompKernelP t β n₀ m j *
          (2 * (∑ k ∈ Finset.Icc (n₀ + 1) j, lam (j - k) * W k ^ 2) +
            Real.sqrt 2 * W j * g j) := by
    intro m hm
    have hm_mem := Finset.mem_Icc.mp hm
    have hinv := sum_l1CompKernelP_mul_l1CaputoDiff hβ1 ht (Nat.le_of_succ_le hm_mem.1)
      (fun k ↦ u k ^ 2 + v k ^ 2)
    rw [← hW_sq m, ← hW_sq n₀] at hinv
    have hsum_le : ∑ j ∈ Finset.Icc (n₀ + 1) m,
        l1CompKernelP t β n₀ m j * l1CaputoDiff t β n₀ (fun k ↦ u k ^ 2 + v k ^ 2) j ≤
        ∑ j ∈ Finset.Icc (n₀ + 1) m, l1CompKernelP t β n₀ m j *
          (2 * (∑ k ∈ Finset.Icc (n₀ + 1) j, lam (j - k) * W k ^ 2) +
            Real.sqrt 2 * W j * g j) := by
      refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_
        (l1CompKernelP_nonneg hβ0.le hβ1 ht)
      have hj_mem := Finset.mem_Icc.mp hj
      have hj_in : j ∈ Finset.Icc (n₀ + 1) n :=
        Finset.mem_Icc.mpr ⟨hj_mem.1, hj_mem.2.trans hm_mem.2⟩
      have hlam_bound : ∑ k ∈ Finset.Icc (n₀ + 1) j, lam (j - k) * (u k + v k) ^ 2 ≤
          2 * ∑ k ∈ Finset.Icc (n₀ + 1) j, lam (j - k) * W k ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_mem := Finset.mem_Icc.mp hk
        exact (mul_le_mul_of_nonneg_left (hsum_sq_le_2W k) (hlam_nn (j - k) (by omega))).trans_eq
          (by ring)
      exact (hineq j hj_in).trans
        (add_le_add hlam_bound (mul_le_mul_of_nonneg_right (hsum_le_2W j) (hg_nn j hj_in)))
    linarith
  have hmain : ∀ ε : ℝ, 0 < ε →
      W n ≤ Real.mittagLefflerOne β (4 * Λ * (t n - t n₀) ^ β) * (A + ε) := by
    intro ε hε
    let Aε : ℝ := A + ε
    have hAε : 0 < Aε := by linarith
    let μ : ℝ := 4 * Λ
    let B : ℕ → ℝ := fun k ↦ Aε * Real.mittagLefflerOne β (μ * (t k - t n₀) ^ β)
    have hf_ge1 : ∀ k : ℕ, n₀ ≤ k → 1 ≤ Real.mittagLefflerOne β (μ * (t k - t n₀) ^ β) :=
      fun k hk ↦ by
        have h0 : Real.mittagLefflerOne β 0 = 1 := by simp
        rw [← h0]
        exact Real.mittagLefflerOne_mono hβ0 le_rfl (mul_nonneg (by positivity)
          (Real.rpow_nonneg (sub_nonneg.mpr
            (ht.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hk) hk)) _))
    have hB_pos : ∀ k : ℕ, n₀ ≤ k → 0 < B k := fun k hk ↦ by
      have := hf_ge1 k hk; dsimp only [B]; positivity
    have hB_mono : ∀ k m : ℕ, n₀ ≤ k → k ≤ m → B k ≤ B m := fun k m hk hkm ↦ by
      dsimp only [B]
      refine mul_le_mul_of_nonneg_left (Real.mittagLefflerOne_mono hβ0
        (mul_nonneg (by positivity) (Real.rpow_nonneg (sub_nonneg.mpr
          (ht.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hk) hk)) _))
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
          (sub_nonneg.mpr (ht.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hk) hk))
          (sub_le_sub_right (ht.monotoneOn (Set.mem_Ici.mpr hk) (Set.mem_Ici.mpr (hk.trans hkm))
            hkm) _) hβ0.le) (by positivity))) (by positivity)
    have hB_diff : ∀ j ∈ Finset.Icc (n₀ + 1) n, 2 * Λ * B j ≤ l1CaputoDiff t β n₀ B j := by
      intro j hj
      have hj_pos : n₀ < j := (Finset.mem_Icc.mp hj).1
      rcases hΛ.eq_or_lt with rfl | hΛ_pos
      · simp [B, μ, l1CaputoDiff_const]
      · have hbar := l1CaputoDiff_mittagLefflerOne_ge hβ0 hβ1 (by positivity : 0 < μ)
          ht hj_pos fun k hk ↦ hstep k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
            (Finset.mem_Icc.mp hk).2.trans (Finset.mem_Icc.mp hj).2⟩)
        have hlin : l1CaputoDiff t β n₀ B j = Aε *
            l1CaputoDiff t β n₀ (fun k ↦ Real.mittagLefflerOne β (μ * (t k - t n₀) ^ β)) j :=
          l1CaputoDiff_smul t β n₀ Aε _ j
        rw [hlin]; dsimp only [B, μ] at hbar ⊢; nlinarith
    have hle_all : ∀ m : ℕ, n₀ ≤ m → m ≤ n → W m ≤ B m := by
      intro m hm₀ hmn
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        rcases eq_or_lt_of_le hm₀ with rfl | hm_gt
        · have hBn0 : B n₀ = Aε := by simp [B, Real.zero_rpow hβ0.ne']
          have hWn0 : W n₀ ≤ A := le_add_of_nonneg_right
            (mul_nonneg (Real.sqrt_nonneg _) hsupS_nn)
          linarith
        · by_contra hlt
          push Not at hlt
          have hm_mem : m ∈ Finset.Icc (n₀ + 1) n := Finset.mem_Icc.mpr ⟨hm_gt, hmn⟩
          have hBm_pos : 0 < B m := hB_pos m hm₀
          have hWm_pos : 0 < W m := lt_trans hBm_pos hlt
          have hBn0_eq : B n₀ = Aε := by simp [B, Real.zero_rpow hβ0.ne']
          have hBn0_pos : 0 < B n₀ := hB_pos n₀ le_rfl
          set r : ℝ := W m / B m
          have hr_gt1 : 1 < r := (one_lt_div hBm_pos).mpr hlt
          have hW_scale : ∀ k ∈ Finset.Icc n₀ m, W k ≤ r * B k := fun k hk ↦ by
            have hk_mem := Finset.mem_Icc.mp hk
            rcases eq_or_lt_of_le hk_mem.2 with rfl | hkm
            · dsimp only [r]; rw [div_mul_cancel₀ _ hBm_pos.ne']
            · have hWk := ih k (by omega) hk_mem.1 (by omega)
              have hBk_pos := hB_pos k hk_mem.1; nlinarith
          have ht1 : W n₀ ^ 2 ≤ W m * W n₀ := by
            have hWn0_le : W n₀ < W m := by
              have hWn0_A : W n₀ ≤ A := le_add_of_nonneg_right
                (mul_nonneg (Real.sqrt_nonneg _) hsupS_nn)
              have hBm_ge : B n₀ ≤ B m := hB_mono n₀ m le_rfl hm₀; linarith
            exact (sq (W n₀)).symm ▸ mul_le_mul_of_nonneg_right hWn0_le.le (hW_nn n₀)
          have ht3 : ∑ j ∈ Finset.Icc (n₀ + 1) m,
              l1CompKernelP t β n₀ m j * (Real.sqrt 2 * W j * g j) ≤
              W m * (Real.sqrt 2 * S m) := by
            rw [show W m * (Real.sqrt 2 * S m) = ∑ j ∈ Finset.Icc (n₀ + 1) m,
                W m * (Real.sqrt 2 * (l1CompKernelP t β n₀ m j * g j)) by
              dsimp only [S]; rw [Finset.mul_sum, Finset.mul_sum]]
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_mem := Finset.mem_Icc.mp hj
            have hWj_le : W j ≤ W m := (hW_scale j (Finset.mem_Icc.mpr
              ⟨by omega, hj_mem.2⟩)).trans ((mul_le_mul_of_nonneg_left
                (hB_mono j m (by omega) hj_mem.2) (by positivity)).trans_eq
                (div_mul_cancel₀ _ hBm_pos.ne'))
            have hPg_nn : 0 ≤ l1CompKernelP t β n₀ m j * (Real.sqrt 2 * g j) :=
              mul_nonneg (l1CompKernelP_nonneg hβ0.le hβ1 ht) (mul_nonneg (Real.sqrt_nonneg _)
                (hg_nn j (Finset.mem_Icc.mpr ⟨hj_mem.1, hj_mem.2.trans hmn⟩)))
            calc l1CompKernelP t β n₀ m j * (Real.sqrt 2 * W j * g j)
                = W j * (l1CompKernelP t β n₀ m j * (Real.sqrt 2 * g j)) := by ring
              _ ≤ W m * (l1CompKernelP t β n₀ m j * (Real.sqrt 2 * g j)) :=
                  mul_le_mul_of_nonneg_right hWj_le hPg_nn
              _ = W m * (Real.sqrt 2 * (l1CompKernelP t β n₀ m j * g j)) := by ring
          have ht2 : ∑ j ∈ Finset.Icc (n₀ + 1) m, l1CompKernelP t β n₀ m j *
              (2 * (∑ k ∈ Finset.Icc (n₀ + 1) j, lam (j - k) * W k ^ 2)) ≤
              W m * (W m - r * B n₀) := by
            have hinner : ∀ j ∈ Finset.Icc (n₀ + 1) m,
                2 * (∑ k ∈ Finset.Icc (n₀ + 1) j, lam (j - k) * W k ^ 2) ≤
                  W m * r * (2 * Λ * B j) := fun j hj ↦ by
              have hj_mem := Finset.mem_Icc.mp hj
              have h1 : ∑ k ∈ Finset.Icc (n₀ + 1) j, lam (j - k) * W k ^ 2 ≤
                  ∑ k ∈ Finset.Icc (n₀ + 1) j, lam (j - k) * (W m * (r * B j)) := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                have hk_mem := Finset.mem_Icc.mp hk
                have hWk_le_m : W k ≤ W m :=
                  (hW_scale k (Finset.mem_Icc.mpr ⟨by omega, hk_mem.2.trans hj_mem.2⟩)).trans
                    ((mul_le_mul_of_nonneg_left
                      (hB_mono k m (by omega) (hk_mem.2.trans hj_mem.2))
                      (by positivity)).trans_eq (div_mul_cancel₀ _ hBm_pos.ne'))
                have hWk_le_j : W k ≤ r * B j :=
                  (hW_scale k (Finset.mem_Icc.mpr ⟨by omega, hk_mem.2.trans hj_mem.2⟩)).trans
                    (mul_le_mul_of_nonneg_left (hB_mono k j (by omega) hk_mem.2) (by positivity))
                exact mul_le_mul_of_nonneg_left ((sq (W k)).symm ▸
                  mul_le_mul hWk_le_m hWk_le_j (hW_nn k) hWm_pos.le) (hlam_nn (j - k) (by omega))
              have hsum_lam : ∑ k ∈ Finset.Icc (n₀ + 1) j, lam (j - k) ≤ Λ := by
                have hbij : ∑ k ∈ Finset.Icc (n₀ + 1) j, lam (j - k) =
                    ∑ d ∈ Finset.range (j - n₀), lam d :=
                  Finset.sum_bij (fun k _ ↦ j - k)
                    (fun k hk ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega)
                    (fun k₁ hk₁ k₂ hk₂ h ↦ by simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
                    (fun d hd ↦
                      ⟨j - d, by simp only [Finset.mem_range, Finset.mem_Icc] at hd ⊢; omega,
                        by simp only [Finset.mem_range] at hd; omega⟩)
                    (fun _ _ ↦ rfl)
                rw [hbij]
                exact (Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.range_mono (by omega : j - n₀ ≤ n - n₀))
                  (fun d hd_mem _ ↦ hlam_nn d (Finset.mem_range.mp hd_mem))).trans hlam_sum
              rw [← Finset.sum_mul] at h1
              have hBj_nn : 0 ≤ B j := (hB_pos j (by omega)).le
              calc 2 * (∑ k ∈ Finset.Icc (n₀ + 1) j, lam (j - k) * W k ^ 2)
                  ≤ 2 * ((∑ k ∈ Finset.Icc (n₀ + 1) j, lam (j - k)) * (W m * (r * B j))) :=
                    mul_le_mul_of_nonneg_left h1 zero_le_two
                _ ≤ 2 * (Λ * (W m * (r * B j))) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hsum_lam (by positivity)) zero_le_two
                _ = W m * r * (2 * Λ * B j) := by ring
            have hsum_P : ∑ j ∈ Finset.Icc (n₀ + 1) m,
                l1CompKernelP t β n₀ m j * (2 * Λ * B j) ≤ B m - B n₀ :=
              (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
                (hB_diff j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
                  (Finset.mem_Icc.mp hj).2.trans hmn⟩))
                (l1CompKernelP_nonneg hβ0.le hβ1 ht)).trans_eq
                (sum_l1CompKernelP_mul_l1CaputoDiff hβ1 ht hm_gt.le B)
            calc ∑ j ∈ Finset.Icc (n₀ + 1) m, l1CompKernelP t β n₀ m j *
                  (2 * (∑ k ∈ Finset.Icc (n₀ + 1) j, lam (j - k) * W k ^ 2))
                ≤ ∑ j ∈ Finset.Icc (n₀ + 1) m,
                    l1CompKernelP t β n₀ m j * (W m * r * (2 * Λ * B j)) :=
                  Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hinner j hj)
                    (l1CompKernelP_nonneg hβ0.le hβ1 ht)
              _ = W m * r * ∑ j ∈ Finset.Icc (n₀ + 1) m,
                    l1CompKernelP t β n₀ m j * (2 * Λ * B j) := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
              _ ≤ W m * r * (B m - B n₀) := mul_le_mul_of_nonneg_left hsum_P (by positivity)
              _ = W m * (W m - r * B n₀) := by
                  have hrB : r * B m = W m := by dsimp only [r]; rw [div_mul_cancel₀ _ hBm_pos.ne']
                  linear_combination (W m) * hrB
          have hq := hquad_inv m hm_mem
          have hdist : ∑ j ∈ Finset.Icc (n₀ + 1) m, l1CompKernelP t β n₀ m j *
              (2 * (∑ k ∈ Finset.Icc (n₀ + 1) j, lam (j - k) * W k ^ 2) +
                Real.sqrt 2 * W j * g j) =
              (∑ j ∈ Finset.Icc (n₀ + 1) m, l1CompKernelP t β n₀ m j *
                (2 * (∑ k ∈ Finset.Icc (n₀ + 1) j, lam (j - k) * W k ^ 2))) +
              ∑ j ∈ Finset.Icc (n₀ + 1) m,
                l1CompKernelP t β n₀ m j * (Real.sqrt 2 * W j * g j) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hdist] at hq
          have hWm_sq_le : W m * W m ≤ W m * (W n₀ + Real.sqrt 2 * S m + (W m - r * B n₀)) := by
            nlinarith
          have hrBn0_le : r * B n₀ ≤ W n₀ + Real.sqrt 2 * S m := by
            linarith [le_of_mul_le_mul_left hWm_sq_le hWm_pos]
          have hSm_le : W n₀ + Real.sqrt 2 * S m ≤ A := by
            dsimp only [A]
            exact add_le_add_right (mul_le_mul_of_nonneg_left (Finset.le_sup' S hm_mem)
              (Real.sqrt_nonneg _)) _
          nlinarith
    have hfin := hle_all n hn.le le_rfl
    dsimp only [B, μ, Aε] at hfin; linarith
  have hE_ge1 : 1 ≤ Real.mittagLefflerOne β (4 * Λ * (t n - t n₀) ^ β) := by
    have h0 : Real.mittagLefflerOne β 0 = 1 := by simp
    rw [← h0]
    exact Real.mittagLefflerOne_mono hβ0 le_rfl (mul_nonneg (by positivity)
      (Real.rpow_nonneg (sub_nonneg.mpr
        (ht.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hn.le) hn.le)) _))
  have hWn_le : W n ≤ Real.mittagLefflerOne β (4 * Λ * (t n - t n₀) ^ β) * A := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hE_pos : 0 < Real.mittagLefflerOne β (4 * Λ * (t n - t n₀) ^ β) := by linarith
    calc W n ≤ Real.mittagLefflerOne β (4 * Λ * (t n - t n₀) ^ β) *
          (A + ε / Real.mittagLefflerOne β (4 * Λ * (t n - t n₀) ^ β)) :=
          hmain _ (div_pos hε hE_pos)
      _ = Real.mittagLefflerOne β (4 * Λ * (t n - t n₀) ^ β) * A + ε := by
          rw [mul_add, mul_div_cancel₀ _ hE_pos.ne']
  have hun0 := hu_nn n₀ (Finset.mem_Icc.mpr ⟨le_rfl, hn.le⟩)
  have hvn0 := hv_nn n₀ (Finset.mem_Icc.mpr ⟨le_rfl, hn.le⟩)
  have hWn0_le : W n₀ ≤ u n₀ + v n₀ := by
    have hsq : W n₀ ^ 2 ≤ (u n₀ + v n₀) ^ 2 := by rw [hW_sq n₀]; nlinarith
    exact le_trans (le_abs_self _) ((sq_le_sq.mp hsq).trans_eq
      (abs_of_nonneg (add_nonneg hun0 hvn0)))
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsqrt2_A : Real.sqrt 2 * A ≤ 2 * (u n₀ + v n₀ + supS) := by
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    calc Real.sqrt 2 * A
        = Real.sqrt 2 * W n₀ + (Real.sqrt 2 * Real.sqrt 2) * supS := by dsimp only [A]; ring
      _ = Real.sqrt 2 * W n₀ + 2 * supS := by rw [hsq2]
      _ ≤ 2 * (u n₀ + v n₀) + 2 * supS := by gcongr
      _ = 2 * (u n₀ + v n₀ + supS) := by ring
  calc u n + v n
      ≤ Real.sqrt 2 * W n := hsum_le_2W n
    _ ≤ Real.sqrt 2 * (Real.mittagLefflerOne β (4 * Λ * (t n - t n₀) ^ β) * A) :=
        mul_le_mul_of_nonneg_left hWn_le (Real.sqrt_nonneg _)
    _ = Real.mittagLefflerOne β (4 * Λ * (t n - t n₀) ^ β) * (Real.sqrt 2 * A) := by ring
    _ ≤ Real.mittagLefflerOne β (4 * Λ * (t n - t n₀) ^ β) * (2 * (u n₀ + v n₀ + supS)) :=
        mul_le_mul_of_nonneg_left hsqrt2_A (by linarith)
    _ = 2 * Real.mittagLefflerOne β (4 * Λ * (t n - t n₀) ^ β) * (u n₀ + v n₀ + supS) := by ring

/-- Step-ratio variant of `l1_gronwall_coupled_sq` matching `Lemma grownwall` (`2026_SFRD_Eqs.tex`
L690–698) with exact constants `(4, 4)` and `max 1 ϱ` in the Mittag-Leffler argument. -/
theorem l1_gronwall_coupled_sq_ratio {t : ℕ → ℝ} {β Λ ϱ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hΛ : 0 ≤ Λ) {n₀ n : ℕ} (ht : StrictMonoOn t (Set.Ici n₀)) (hn : n₀ < n)
    (hstep : ∀ k ∈ Finset.Icc (n₀ + 1) n,
      4 * Λ * Real.Gamma (2 - β) * (t k - t (k - 1)) ^ β ≤ 1)
    {lam g u v : ℕ → ℝ}
    (hlam_nn : ∀ m < n - n₀, 0 ≤ lam m)
    (hlam_sum : ∑ m ∈ Finset.range (n - n₀), lam m ≤ Λ)
    (hg_nn : ∀ j ∈ Finset.Icc (n₀ + 1) n, 0 ≤ g j)
    (hu_nn : ∀ k ∈ Finset.Icc n₀ n, 0 ≤ u k)
    (hv_nn : ∀ k ∈ Finset.Icc n₀ n, 0 ≤ v k)
    (hineq : ∀ j ∈ Finset.Icc (n₀ + 1) n,
      l1CaputoDiff t β n₀ (fun k ↦ u k ^ 2 + v k ^ 2) j ≤
        (∑ k ∈ Finset.Icc (n₀ + 1) j, lam (j - k) * (u k + v k) ^ 2) + (u j + v j) * g j) :
    u n + v n ≤ 4 * Real.mittagLefflerOne β (4 * max 1 ϱ * Λ * (t n - t n₀) ^ β) *
      (u n₀ + v n₀ +
        (Finset.Icc (n₀ + 1) n).sup' ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩
          (fun k ↦ ∑ j ∈ Finset.Icc (n₀ + 1) k, l1CompKernelP t β n₀ k j * g j)) := by
  have hbase := l1_gronwall_coupled_sq hβ0 hβ1 hΛ ht hn hstep hlam_nn hlam_sum hg_nn hu_nn hv_nn
    hineq
  have htn : 0 ≤ (t n - t n₀) ^ β := Real.rpow_nonneg (sub_nonneg.mpr
    (ht.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hn.le) hn.le)) _
  have harg : 4 * Λ * (t n - t n₀) ^ β ≤ 4 * max 1 ϱ * Λ * (t n - t n₀) ^ β := by
    have h1 : (1 : ℝ) ≤ max 1 ϱ := le_max_left 1 ϱ; nlinarith [mul_nonneg hΛ htn]
  have hml := Real.mittagLefflerOne_mono hβ0 (by positivity) harg
  have hml_nn : 0 ≤ Real.mittagLefflerOne β (4 * max 1 ϱ * Λ * (t n - t n₀) ^ β) := by
    have h0 : Real.mittagLefflerOne β 0 = 1 := by simp
    have h1 : 1 ≤ Real.mittagLefflerOne β (4 * max 1 ϱ * Λ * (t n - t n₀) ^ β) := by
      rw [← h0]; exact Real.mittagLefflerOne_mono hβ0 le_rfl (by positivity)
    linarith
  have hS_nn : 0 ≤ u n₀ + v n₀ +
      (Finset.Icc (n₀ + 1) n).sup' ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩
        (fun k ↦ ∑ j ∈ Finset.Icc (n₀ + 1) k, l1CompKernelP t β n₀ k j * g j) := by
    have hun0 := hu_nn n₀ (Finset.mem_Icc.mpr ⟨le_rfl, hn.le⟩)
    have hvn0 := hv_nn n₀ (Finset.mem_Icc.mpr ⟨le_rfl, hn.le⟩)
    have hSn : 0 ≤ ∑ j ∈ Finset.Icc (n₀ + 1) n, l1CompKernelP t β n₀ n j * g j :=
      Finset.sum_nonneg fun j hj ↦ mul_nonneg (l1CompKernelP_nonneg hβ0.le hβ1 ht) (hg_nn j hj)
    linarith [Finset.le_sup'
      (fun k ↦ ∑ j ∈ Finset.Icc (n₀ + 1) k, l1CompKernelP t β n₀ k j * g j)
      (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)]
  have hfront : 2 * Real.mittagLefflerOne β (4 * Λ * (t n - t n₀) ^ β) ≤
      4 * Real.mittagLefflerOne β (4 * max 1 ϱ * Λ * (t n - t n₀) ^ β) := by nlinarith
  exact hbase.trans (mul_le_mul_of_nonneg_right hfront hS_nn)

end CoupledGronwall

/-! ### 4. Normalized Complementary-Kernel Gronwall Inequalities -/

section KernelGronwall

private lemma sum_Icc_sub_succ_real (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, (f (k + 1) - f k) = f (b + 1) - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hab), ih]
    ring

/-- **Normalized $G$-kernel sum bound** (Huang–An–Chen 2022):
for `0 < β < 1`, strictly monotone `t` on `Set.Ici n₀`, and `n₀ ≤ n`,
`Γ(2 - β) * (t n - t (n - 1)) ^ β * ∑ j ∈ Finset.Icc (n₀ + 1) n, l1CompKernelG t β n₀ n j ≤`
`(t n - t n₀) ^ β / Γ(1 + β)`. -/
theorem sum_l1CompKernelG_le {t : ℕ → ℝ} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {n₀ n : ℕ}
    (ht : StrictMonoOn t (Set.Ici n₀)) (hn : n₀ ≤ n) :
    Real.Gamma (2 - β) * (t n - t (n - 1)) ^ β *
        ∑ j ∈ Finset.Icc (n₀ + 1) n, l1CompKernelG t β n₀ n j ≤
      (t n - t n₀) ^ β / Real.Gamma (1 + β) := by
  rw [Finset.mul_sum]
  have hcongr : ∑ j ∈ Finset.Icc (n₀ + 1) n,
      Real.Gamma (2 - β) * (t n - t (n - 1)) ^ β * l1CompKernelG t β n₀ n j =
      ∑ j ∈ Finset.Icc (n₀ + 1) n, l1CompKernelP t β n₀ n j :=
    Finset.sum_congr rfl fun j _ ↦ mul_l1CompKernelG_eq_l1CompKernelP hβ1 ht
  rw [hcongr]
  exact sum_l1CompKernelP_le hβ0 hβ1 ht hn

/-- **$P$-kernel quadratic discrete fractional Gronwall inequality**: for `0 ≤ β < 1`, strictly
monotone `t` on `Set.Ici n₀`, `n₀ < n`, and nonnegative sequences `w`, `ξ`, `ψ` satisfying
`l1CaputoDiff t β n₀ w j * w j ≤ ξ j * w j + (ψ j) ^ 2` for all `n₀ < j ≤ n`, we have
`w n ≤ w n₀ + ∑ j ∈ Finset.Icc (n₀ + 1) n, l1CompKernelP t β n₀ n j * (ξ j + ψ j) +`
`max_{n₀ < j ≤ n} ψ j`. -/
theorem l1_gronwall_kernel_P {t : ℕ → ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {n₀ n : ℕ}
    (ht : StrictMonoOn t (Set.Ici n₀)) (hn : n₀ < n) {w ξ ψ : ℕ → ℝ}
    (hw_nn : ∀ k ∈ Finset.Icc n₀ n, 0 ≤ w k)
    (hξ_nn : ∀ j ∈ Finset.Icc (n₀ + 1) n, 0 ≤ ξ j)
    (hψ_nn : ∀ j ∈ Finset.Icc (n₀ + 1) n, 0 ≤ ψ j)
    (hineq : ∀ j ∈ Finset.Icc (n₀ + 1) n,
      l1CaputoDiff t β n₀ w j * w j ≤ ξ j * w j + ψ j ^ 2) :
    w n ≤ w n₀ +
      (∑ j ∈ Finset.Icc (n₀ + 1) n, l1CompKernelP t β n₀ n j * (ξ j + ψ j)) +
      (Finset.Icc (n₀ + 1) n).sup' ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩ ψ := by
  let hne : (Finset.Icc (n₀ + 1) n).Nonempty := ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩
  let M : ℝ := (Finset.Icc (n₀ + 1) n).sup' hne ψ
  have hM_nn : 0 ≤ M := (hψ_nn n (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)).trans
    (Finset.le_sup' ψ (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩))
  let φ : ℕ → ℝ := fun k ↦
    w n₀ + ∑ j ∈ Finset.Icc (n₀ + 1) k, l1CompKernelP t β n₀ k j * (ξ j + ψ j)
  have hφ_nn : ∀ k ∈ Finset.Icc n₀ n, 0 ≤ φ k := fun k hk ↦ by
    have hk_mem := Finset.mem_Icc.mp hk
    dsimp only [φ]
    refine add_nonneg (hw_nn n₀ (Finset.mem_Icc.mpr ⟨le_rfl, hn.le⟩))
      (Finset.sum_nonneg fun j hj ↦ ?_)
    have hj_mem := Finset.mem_Icc.mp hj
    have hj_in : j ∈ Finset.Icc (n₀ + 1) n :=
      Finset.mem_Icc.mpr ⟨hj_mem.1, hj_mem.2.trans hk_mem.2⟩
    exact mul_nonneg (l1CompKernelP_nonneg hβ0 hβ1 ht)
      (add_nonneg (hξ_nn j hj_in) (hψ_nn j hj_in))
  have hφ_diff : ∀ j ∈ Finset.Icc (n₀ + 1) n, l1CaputoDiff t β n₀ φ j = ξ j + ψ j := by
    intro j hj
    change l1CaputoDiff t β n₀
      ((fun _ ↦ w n₀) + (fun k ↦ ∑ j ∈ Finset.Icc (n₀ + 1) k,
        l1CompKernelP t β n₀ k j * (ξ j + ψ j))) j = ξ j + ψ j
    rw [l1CaputoDiff_add, l1CaputoDiff_const, zero_add]
    exact l1CaputoDiff_sum_l1CompKernelP hβ1 ht (Finset.mem_Icc.mp hj).1 (fun m ↦ ξ m + ψ m)
  let z : ℕ → ℝ := fun k ↦ w k - φ k
  have hzn0 : z n₀ = 0 := by simp [z, φ]
  have hz_le : ∀ m : ℕ, n₀ ≤ m → m ≤ n → z m ≤ M := by
    intro m hm₀ hmn
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases eq_or_lt_of_le hm₀ with rfl | hm_gt
      · rw [hzn0]; exact hM_nn
      · have hm_mem : m ∈ Finset.Icc (n₀ + 1) n := Finset.mem_Icc.mpr ⟨hm_gt, hmn⟩
        by_cases hcase : w m ≤ φ m + ψ m
        · have hψm_le : ψ m ≤ M := Finset.le_sup' ψ hm_mem
          dsimp only [z]; linarith
        · push Not at hcase
          have hφm_nn : 0 ≤ φ m := hφ_nn m (Finset.mem_Icc.mpr ⟨hm₀, hmn⟩)
          have hψm_nn : 0 ≤ ψ m := hψ_nn m hm_mem
          have hwm_pos : 0 < w m := by linarith
          have hψ_lt_w : ψ m < w m := by linarith
          have hdiv : l1CaputoDiff t β n₀ w m ≤ ξ m + ψ m := by
            have h1 := hineq m hm_mem
            have h2 : ψ m ^ 2 ≤ ψ m * w m := by nlinarith
            have h3 : l1CaputoDiff t β n₀ w m * w m ≤ (ξ m + ψ m) * w m := by linarith
            exact le_of_mul_le_mul_right h3 hwm_pos
          have hz_diff : l1CaputoDiff t β n₀ z m ≤ 0 := by
            change l1CaputoDiff t β n₀ (w - φ) m ≤ 0
            rw [l1CaputoDiff_sub, hφ_diff m hm_mem]
            linarith
          have habel := abel_sum_caputo_self t β hm_gt z
          rw [hzn0, mul_zero, sub_zero] at habel
          have hsum_le : ∑ k ∈ Finset.Icc (n₀ + 1) (m - 1),
              (l1MeshWeight t β m (k + 1) - l1MeshWeight t β m k) * z k ≤
              (l1MeshWeight t β m m - l1MeshWeight t β m (n₀ + 1)) * M := by
            calc ∑ k ∈ Finset.Icc (n₀ + 1) (m - 1),
                  (l1MeshWeight t β m (k + 1) - l1MeshWeight t β m k) * z k
                ≤ ∑ k ∈ Finset.Icc (n₀ + 1) (m - 1),
                    (l1MeshWeight t β m (k + 1) - l1MeshWeight t β m k) * M :=
                  Finset.sum_le_sum fun k hk ↦ by
                    have hk_mem := Finset.mem_Icc.mp hk
                    have hw_mono := l1MeshWeight_mono hβ0 hβ1 ht (n := m) hk_mem.1 (by omega)
                    exact mul_le_mul_of_nonneg_left (ih k (by omega) (by omega) (by omega))
                      (sub_nonneg.mpr hw_mono)
              _ = (∑ k ∈ Finset.Icc (n₀ + 1) (m - 1),
                    (l1MeshWeight t β m (k + 1) - l1MeshWeight t β m k)) * M :=
                      (Finset.sum_mul ..).symm
              _ = (l1MeshWeight t β m m - l1MeshWeight t β m (n₀ + 1)) * M := by
                  congr 1
                  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm_gt) with rfl | hm_gt1
                  · simp
                  · have hm1 : 1 ≤ m := Nat.one_le_of_lt hm_gt
                    have htele := sum_Icc_sub_succ_real (fun k ↦ l1MeshWeight t β m k)
                      (by omega : n₀ + 1 ≤ m - 1)
                    rwa [Nat.sub_add_cancel hm1] at htele
          have hw_n0_pos : 0 < l1MeshWeight t β m (n₀ + 1) :=
            l1MeshWeight_pos hβ1 ht (Nat.lt_succ_self n₀) hm_gt
          have hw_mm_pos : 0 < l1MeshWeight t β m m := l1MeshWeight_pos hβ1 ht hm_gt le_rfl
          have hWm_le : l1MeshWeight t β m m * z m ≤ l1MeshWeight t β m m * M := by
            nlinarith
          exact le_of_mul_le_mul_left hWm_le hw_mm_pos
  have hfin := hz_le n hn.le le_rfl
  dsimp only [z, φ, M] at hfin
  linarith

/-- **Normalized $G$-kernel discrete fractional Gronwall inequality** (Huang–Stynes 2021,
with base-index initial term `w n₀` and explicit nonnegativity of `ξ` and `ψ`): for `0 ≤ β < 1`,
strictly monotone `t` on `Set.Ici n₀`, `n₀ < n`, and nonnegative sequences `w`, `ξ`, `ψ` satisfying
`l1CaputoDiff t β n₀ w j * w j ≤ ξ j * w j + (ψ j) ^ 2` for all `n₀ < j ≤ n`, we have
`w n ≤ w n₀ + Γ(2 - β) * (t n - t (n - 1)) ^ β * ∑ j ∈ Icc (n₀ + 1) n, l1CompKernelG t β n₀ n j *
(ξ j + ψ j) + max_{n₀ < j ≤ n} ψ j`. -/
theorem l1_gronwall_kernel_G {t : ℕ → ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {n₀ n : ℕ}
    (ht : StrictMonoOn t (Set.Ici n₀)) (hn : n₀ < n) {w ξ ψ : ℕ → ℝ}
    (hw_nn : ∀ k ∈ Finset.Icc n₀ n, 0 ≤ w k)
    (hξ_nn : ∀ j ∈ Finset.Icc (n₀ + 1) n, 0 ≤ ξ j)
    (hψ_nn : ∀ j ∈ Finset.Icc (n₀ + 1) n, 0 ≤ ψ j)
    (hineq : ∀ j ∈ Finset.Icc (n₀ + 1) n,
      l1CaputoDiff t β n₀ w j * w j ≤ ξ j * w j + ψ j ^ 2) :
    w n ≤ w n₀ +
      Real.Gamma (2 - β) * (t n - t (n - 1)) ^ β *
        (∑ j ∈ Finset.Icc (n₀ + 1) n, l1CompKernelG t β n₀ n j * (ξ j + ψ j)) +
      (Finset.Icc (n₀ + 1) n).sup' ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩ ψ := by
  have hP := l1_gronwall_kernel_P hβ0 hβ1 ht hn hw_nn hξ_nn hψ_nn hineq
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc, mul_l1CompKernelG_eq_l1CompKernelP hβ1 ht]
  exact hP

end KernelGronwall

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

section ConcreteWitnesses

/-- Concrete uniform-grid (`t k = k`, `β = 1 / 2`, `n₀ = 0`) witness verifying
`l1CaputoDiff_mittagLefflerOne_ge`, `sum_l1CompKernelG_le`, and `l1_gronwall_kernel_G` on a
non-trivial strictly increasing sequence. -/
theorem fractionalL1Gronwall_uniform_half_witness :
    let t : ℕ → ℝ := Nat.cast
    let β : ℝ := 1 / 2
    let μ : ℝ := 1 / 2
    (1 / 2 : ℝ) * μ * Real.mittagLefflerOne β (μ * (t 1 - t 0) ^ β) ≤
      l1CaputoDiff t β 0 (fun k ↦ Real.mittagLefflerOne β (μ * (t k - t 0) ^ β)) 1 ∧
    Real.Gamma (2 - β) * (t 1 - t 0) ^ β *
      ∑ j ∈ Finset.Icc 1 1, l1CompKernelG t β 0 1 j ≤
      (t 1 - t 0) ^ β / Real.Gamma (1 + β) ∧
    (let w : ℕ → ℝ := fun k ↦ (k : ℝ)
     let ξ : ℕ → ℝ := fun _ ↦ (Real.Gamma (3 / 2))⁻¹
     let ψ : ℕ → ℝ := fun _ ↦ 0
     w 1 ≤ w 0 + Real.Gamma (2 - β) * (t 1 - t 0) ^ β *
       (∑ j ∈ Finset.Icc 1 1, l1CompKernelG t β 0 1 j * (ξ j + ψ j)) +
       (Finset.Icc 1 1).sup' ⟨1, Finset.mem_Icc.mpr ⟨Nat.zero_lt_one, le_rfl⟩⟩ ψ) := by
  intro t β μ
  have ht : StrictMonoOn t (Set.Ici 0) := fun _ _ _ _ hab ↦ Nat.cast_lt.mpr hab
  have hβ0 : 0 < β := by norm_num [β]
  have hβ1 : β < 1 := by norm_num [β]
  have hG2 : Real.Gamma (2 - β) = (1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
    rw [show (2 : ℝ) - β = (1 / 2 : ℝ) + 1 by norm_num [β], Real.Gamma_add_one (by norm_num)]
  have hGhalf : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hstep : ∀ k ∈ Finset.Icc 1 1, μ * Real.Gamma (2 - β) * (t k - t (k - 1)) ^ β ≤ 1 := by
    intro k hk
    have hk1 : k = 1 := by simp only [Finset.mem_Icc] at hk; omega
    subst hk1
    simp only [t, Nat.cast_one, Nat.sub_self, Nat.cast_zero, sub_zero, Real.one_rpow, mul_one]
    have hle : Real.Gamma (1 / 2) ≤ 2 := by
      have hsq := Real.Gamma_one_half_eq
      have hpi : Real.pi ≤ 4 := Real.pi_le_four
      nlinarith [Real.sqrt_nonneg Real.pi, Real.sq_sqrt Real.pi_pos.le]
    dsimp only [μ]; rw [hG2]; linarith
  refine ⟨l1CaputoDiff_mittagLefflerOne_ge hβ0 hβ1 (by norm_num [μ]) ht Nat.zero_lt_one hstep,
    sum_l1CompKernelG_le hβ0 hβ1 ht (by decide : 0 ≤ 1), ?_⟩
  intro w ξ ψ
  refine l1_gronwall_kernel_G hβ0.le hβ1 ht Nat.zero_lt_one
    (fun k _ ↦ Nat.cast_nonneg k) (fun _ _ ↦ by positivity) (fun _ _ ↦ le_rfl) ?_
  intro j hj
  have hj1 : j = 1 := by simp only [Finset.mem_Icc] at hj; omega
  subst hj1
  have hdiff : l1CaputoDiff t β 0 w 1 = (Real.Gamma (3 / 2))⁻¹ := by
    rw [l1CaputoDiff_def, Finset.Icc_self, Finset.sum_singleton,
      l1MeshWeight_self hβ1 (by norm_num [t]), show (2 : ℝ) - β = 3 / 2 by norm_num [β]]
    simp [t, w]
  rw [hdiff]; dsimp only [ξ, ψ, w]; norm_num

/-- Sharpness witness showing that nonnegativity of `ψ` in `l1_gronwall_kernel_G` cannot be
omitted: taking `n₀ = 0`, `n = 1`, `t k = k`, `β = 1 / 2`, `w 0 = 0`, `w 1 = 1`, `ξ = 0`, and
`ψ 1 = -2` satisfies the differential inequality `l1CaputoDiff w 1 * w 1 ≤ 0 * w 1 + (-2)^2`
since `(Γ(3/2))⁻¹ * 1 ≤ 4`, yet violates the conclusion `1 ≤ 0 + 0 + (-2)`. -/
theorem not_l1_gronwall_kernel_G_without_psi_nonneg :
    let t : ℕ → ℝ := Nat.cast
    let β : ℝ := 1 / 2
    let w : ℕ → ℝ := fun k ↦ (k : ℝ)
    let ξ : ℕ → ℝ := fun _ ↦ 0
    let ψ : ℕ → ℝ := fun _ ↦ -2
    l1CaputoDiff t β 0 w 1 * w 1 ≤ ξ 1 * w 1 + ψ 1 ^ 2 ∧
    ¬ (w 1 ≤ w 0 + Real.Gamma (2 - β) * (t 1 - t 0) ^ β *
      (∑ j ∈ Finset.Icc 1 1, l1CompKernelG t β 0 1 j * (ξ j + ψ j)) +
      (Finset.Icc 1 1).sup' ⟨1, Finset.mem_Icc.mpr ⟨Nat.zero_lt_one, le_rfl⟩⟩ ψ) := by
  intro t β w ξ ψ
  have ht : StrictMonoOn t (Set.Ici 0) := fun _ _ _ _ hab ↦ Nat.cast_lt.mpr hab
  have hβ1 : β < 1 := by norm_num [β]
  have hG32 : Real.Gamma (3 / 2) = (1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hGhalf : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hGhalf_gt : 1 < Real.Gamma (1 / 2) := by
    have hsq := Real.Gamma_one_half_eq
    have hpi : 1 < Real.pi := by linarith [Real.two_le_pi]
    nlinarith [Real.sqrt_nonneg Real.pi, Real.sq_sqrt Real.pi_pos.le]
  have hdiff : l1CaputoDiff t β 0 w 1 = (Real.Gamma (3 / 2))⁻¹ := by
    rw [l1CaputoDiff_def, Finset.Icc_self, Finset.sum_singleton,
      l1MeshWeight_self hβ1 (by norm_num [t]), show (2 : ℝ) - β = 3 / 2 by norm_num [β]]
    simp [t, w]
  refine ⟨?_, ?_⟩
  · rw [hdiff]; dsimp only [ξ, ψ, w]
    have hinv_le : (Real.Gamma (3 / 2))⁻¹ ≤ 2 := by
      rw [hG32, inv_le_iff_one_le_mul₀ (by positivity)]; linarith
    norm_num; linarith
  · have hsum1 : ∑ j ∈ Finset.Icc 1 1, l1CompKernelG t β 0 1 j * (ξ j + ψ j) = -2 := by
      rw [Finset.Icc_self, Finset.sum_singleton, l1CompKernelG_self hβ1 ht (by norm_num [t])]
      simp [ξ, ψ]
    have hsup1 :
        (Finset.Icc 1 1).sup' ⟨1, Finset.mem_Icc.mpr ⟨Nat.zero_lt_one, le_rfl⟩⟩ ψ = -2 := by
      refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by simp [ψ])
        (Finset.le_sup' ψ (Finset.mem_Icc.mpr ⟨Nat.zero_lt_one, le_rfl⟩))
    rw [hsum1, hsup1]
    simp only [t, w, Nat.cast_one, Nat.cast_zero, sub_zero, Real.one_rpow, mul_one]
    have hG2_pos : 0 < Real.Gamma (2 - β) := Real.Gamma_pos_of_pos (by norm_num [β])
    nlinarith

/-- Sharpness witness showing that nonnegativity of `ξ` in `l1_gronwall_kernel_G` cannot be
omitted: taking `n₀ = 0`, `n = 2`, `t k = k`, `β = 1 / 2`, `w 0 = 10`, `w 1 = 0`, `w 2 = 1`,
`ξ 1 = -100`, `ξ 2 = 0`, `ψ 1 = 1`, `ψ 2 = 0` satisfies the quadratic inequality at `j = 1, 2`
(since `w 1 = 0` annihilates `ξ 1 * w 1` and `l1CaputoDiff w 2 < 0`), yet makes the right-hand
side strictly negative. -/
theorem not_l1_gronwall_kernel_G_without_xi_nonneg :
    let t : ℕ → ℝ := Nat.cast
    let β : ℝ := 1 / 2
    let w : ℕ → ℝ := fun k ↦ if k = 1 then 0 else if k = 2 then 1 else 10
    let ξ : ℕ → ℝ := fun k ↦ if k = 1 then -100 else 0
    let ψ : ℕ → ℝ := fun k ↦ if k = 1 then 1 else 0
    (∀ j ∈ Finset.Icc 1 2, l1CaputoDiff t β 0 w j * w j ≤ ξ j * w j + ψ j ^ 2) ∧
    ¬ (w 2 ≤ w 0 + Real.Gamma (2 - β) * (t 2 - t 1) ^ β *
      (∑ j ∈ Finset.Icc 1 2, l1CompKernelG t β 0 2 j * (ξ j + ψ j)) +
      (Finset.Icc 1 2).sup' ⟨2, Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩⟩ ψ) := by
  intro t β w ξ ψ
  have ht : StrictMonoOn t (Set.Ici 0) := fun _ _ _ _ hab ↦ Nat.cast_lt.mpr hab
  have hβ0 : 0 < β := by norm_num [β]
  have hβ1 : β < 1 := by norm_num [β]
  have hG2_pos : 0 < Real.Gamma (2 - β) := Real.Gamma_pos_of_pos (by norm_num [β])
  have hw22 : l1MeshWeight t β 2 2 = (Real.Gamma (2 - β))⁻¹ := by
    rw [l1MeshWeight_self hβ1 (by norm_num [t])]; norm_num [t]
  have hw21 : l1MeshWeight t β 2 1 = (Real.sqrt 2 - 1) / Real.Gamma (2 - β) := by
    rw [l1MeshWeight_def]; simp only [t, Nat.cast_ofNat, Nat.cast_one, Nat.sub_self, Nat.cast_zero,
      sub_zero, show (2 : ℝ) - 1 = 1 by norm_num, mul_one]
    rw [show (1 : ℝ) - β = 1 / 2 by norm_num [β], Real.one_rpow, ← Real.sqrt_eq_rpow]
  have hdiff2 : l1CaputoDiff t β 0 w 2 =
      ((11 - 10 * Real.sqrt 2) / Real.Gamma (2 - β)) := by
    rw [l1CaputoDiff_def, show Finset.Icc 1 2 = {1, 2} by ext k; simp; omega,
      Finset.sum_pair (by decide), hw21, hw22]
    simp [w]
    field_simp [hG2_pos.ne']; ring
  have hsqrt2_gt11 : 11 / 10 < Real.sqrt 2 := by
    rw [show (11 / 10 : ℝ) = Real.sqrt (121 / 100) by
      rw [show (121 / 100 : ℝ) = (11 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [show (3 / 2 : ℝ) = Real.sqrt (9 / 4) by
      rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hG32 : Real.Gamma (3 / 2) = (1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hGhalf_gt : 1 < Real.Gamma (1 / 2) := by
    have hsq := Real.Gamma_one_half_eq
    have hpi : 1 < Real.pi := by linarith [Real.two_le_pi]
    nlinarith [Real.sqrt_nonneg Real.pi, Real.sq_sqrt Real.pi_pos.le]
  have hG32_gt : 1 / 2 < Real.Gamma (3 / 2) := by linarith
  have hG32_pos : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  refine ⟨?_, ?_⟩
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    have hj12 : j = 1 ∨ j = 2 := by omega
    rcases hj12 with rfl | rfl
    · simp [w, ξ, ψ]
    · rw [hdiff2]; dsimp only [w, ξ, ψ]
      simp only [OfNat.ofNat_ne_one, ↓reduceIte]
      norm_num
      have hneg : (11 - 10 * Real.sqrt 2) / Real.Gamma (3 / 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hG32_pos.le
      linarith
  · have hsum2 : Real.Gamma (2 - β) * (t 2 - t 1) ^ β *
        ∑ j ∈ Finset.Icc 1 2, l1CompKernelG t β 0 2 j * (ξ j + ψ j) =
        (2 - Real.sqrt 2) * Real.Gamma (2 - β) * (-99) := by
      rw [Finset.mul_sum]
      simp_rw [← mul_assoc, mul_l1CompKernelG_eq_l1CompKernelP hβ1 ht]
      rw [show Finset.Icc 1 2 = {1, 2} by ext k; simp; omega, Finset.sum_pair (by decide)]
      have hP21 : l1CompKernelP t β 0 2 1 = (2 - Real.sqrt 2) * Real.Gamma (2 - β) := by
        have hw11 : l1MeshWeight t β 1 1 = (Real.Gamma (2 - β))⁻¹ := by
          rw [l1MeshWeight_self hβ1 (by norm_num [t])]; norm_num [t]
        rw [l1CompKernelP_rec t β (by decide) (by decide), show Finset.Ioc 1 2 = {2} by ext k; simp,
          Finset.sum_singleton, l1CompKernelP_self t β (by decide), hw11, hw21, hw22, inv_inv]
        field_simp [hG2_pos.ne']; ring
      rw [hP21]
      dsimp only [ξ, ψ]
      norm_num
    have hsup2 : (Finset.Icc 1 2).sup' ⟨2, Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩⟩ ψ = 1 := by
      refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by dsimp only [ψ]; split_ifs <;> norm_num)
        ((show (1 : ℝ) = ψ 1 by simp [ψ]).trans_le
          (Finset.le_sup' ψ (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)))
    rw [hsum2, hsup2]
    simp [w]
    norm_num
    have hG2_gt : 1 / 2 < Real.Gamma (2 - β) := by
      rw [show (2 : ℝ) - β = 3 / 2 by norm_num [β]]; exact hG32_gt
    nlinarith

/-- Sharpness witness showing that replacing the base-step value `w n₀` by `w 0` in
`l1_gronwall_kernel_G` when `n₀ > 0` is false: taking `n₀ = 2`, `n = 3`, `t k = k`, `w 0 = 0`,
`w 2 = w 3 = 1`, `ξ = ψ = 0` yields `1 ≤ 0`. -/
theorem not_l1_gronwall_kernel_G_zero_base :
    let t : ℕ → ℝ := Nat.cast
    let β : ℝ := 1 / 2
    let w : ℕ → ℝ := fun k ↦ if k < 2 then 0 else 1
    let ξ : ℕ → ℝ := fun _ ↦ 0
    let ψ : ℕ → ℝ := fun _ ↦ 0
    (∀ j ∈ Finset.Icc 3 3, l1CaputoDiff t β 2 w j * w j ≤ ξ j * w j + ψ j ^ 2) ∧
    ¬ (w 3 ≤ w 0 + Real.Gamma (2 - β) * (t 3 - t 2) ^ β *
      (∑ j ∈ Finset.Icc 3 3, l1CompKernelG t β 2 3 j * (ξ j + ψ j)) +
      (Finset.Icc 3 3).sup' ⟨3, Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩⟩ ψ) := by
  intro t β w ξ ψ
  refine ⟨fun j hj ↦ ?_, by simp [w, ξ, ψ]⟩
  have hj3 : j = 3 := by simp only [Finset.mem_Icc] at hj; omega
  subst hj3
  simp [l1CaputoDiff_def, w, ξ, ψ]

end ConcreteWitnesses

end NumericalAnalysis
