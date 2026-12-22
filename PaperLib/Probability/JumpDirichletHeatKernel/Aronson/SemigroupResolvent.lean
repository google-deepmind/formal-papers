module

public import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.SemigroupCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Resolvent Variational Calculus and Exponentially-Bounded Post–Widder Inversion

Abstract resolvent calculus for strongly continuous symmetric contraction semigroups and
exponentially-bounded Post–Widder inversion on a real Hilbert space, providing the Laplace-side
engine for Dyson–Phillips bounded semigroup perturbations and Meyer's large-jump truncation.

## Main declarations

* `ProbabilityTheory.integrableOn_pow_mul_exp_Ioi`,
  `ProbabilityTheory.integral_pow_mul_exp_Ioi`,
  `ProbabilityTheory.integral_Ioi_integral_Ioc_eq_integral_Ioi_Ioi`: elementary Gamma-integral
  formulas and triangular Fubini shear on $(0, \infty)$.
* `ProbabilityTheory.SymmetricContractionSemigroup.continuousOn_op_comp`,
  `ProbabilityTheory.SymmetricContractionSemigroup.resolvent`,
  `ProbabilityTheory.SymmetricContractionSemigroup.tendsto_resolvent_diffQuotient`,
  `ProbabilityTheory.SymmetricContractionSemigroup.resolvent_mem_formDomain_and_bilinearForm`:
  resolvent operator and exact variational identity
  $\lambda \langle v, R_\lambda g \rangle + \mathcal{E}_T(v, R_\lambda g) = \langle v, g \rangle$.
* `ProbabilityTheory.opResolventCLM`, `ProbabilityTheory.opResolventCLM_pow_apply`,
  `ProbabilityTheory.tendsto_postWidder_shifted`: resolvent powers and exponentially-bounded
  shifted Post–Widder inversion
  $\left(\frac{k + N_0}{t}\,R_{(k + N_0)/t}^U\right)^{k + N_0} u \to U_t u$.
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Gamma Integrals and Triangular Fubini Shear -/

section GammaAndFubini

/-- Pointwise exponential domination of $s^k e^{-a s}$ on $[0, \infty)$ for $a > 0$. -/
lemma pow_mul_exp_le_exp_half {a : ℝ} (ha : 0 < a) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    s ^ k * Real.exp (-a * s) ≤
      ((k.factorial : ℝ) / (a / 2) ^ k) * Real.exp (-(a / 2) * s) := by
  have ha2 : 0 < a / 2 := half_pos ha
  have hpow := Real.pow_div_factorial_le_exp (a / 2 * s) (mul_nonneg ha2.le hs) k
  rw [mul_pow] at hpow
  have hfact : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h1 : s ^ k ≤ ((k.factorial : ℝ) / (a / 2) ^ k) * Real.exp (a / 2 * s) := by
    rw [div_le_iff₀ hfact] at hpow
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos ha2 k)]
    linarith [mul_comm (s ^ k) ((a / 2) ^ k)]
  calc s ^ k * Real.exp (-a * s)
      ≤ (((k.factorial : ℝ) / (a / 2) ^ k) * Real.exp (a / 2 * s)) * Real.exp (-a * s) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = ((k.factorial : ℝ) / (a / 2) ^ k) * Real.exp (-(a / 2) * s) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2; ring

/-- Decay $s^k e^{-a s} \to 0$ as $s \to +\infty$ for $a > 0$. -/
lemma tendsto_pow_mul_exp_atTop_zero {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Tendsto (fun s : ℝ ↦ s ^ k * Real.exp (-a * s)) atTop (nhds 0) := by
  have ha2 : 0 < a / 2 := half_pos ha
  have hexp0 : Tendsto (fun s : ℝ ↦ Real.exp (-(a / 2) * s)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha2) tendsto_id)
  refine squeeze_zero' ?_ ?_
    (by simpa only [mul_zero] using hexp0.const_mul ((k.factorial : ℝ) / (a / 2) ^ k))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    exact mul_nonneg (pow_nonneg hs k) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    exact pow_mul_exp_le_exp_half ha k hs

/-- Integrability of $s \mapsto s^k e^{-a s}$ on $(0, \infty)$ for $a > 0$. -/
lemma integrableOn_pow_mul_exp_Ioi {a : ℝ} (ha : 0 < a) (k : ℕ) :
    IntegrableOn (fun s : ℝ ↦ s ^ k * Real.exp (-a * s)) (Ioi 0) volume := by
  have ha2 : 0 < a / 2 := half_pos ha
  have hdom : IntegrableOn
      (fun s : ℝ ↦ ((k.factorial : ℝ) / (a / 2) ^ k) * Real.exp (-(a / 2) * s))
      (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha2) 0).const_mul _
  refine hdom.mono' ((continuous_pow k).mul (Real.continuous_exp.comp
    (continuous_const.mul continuous_id))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 ≤ s := le_of_lt hs
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hs0 k) (Real.exp_pos _).le)]
  exact pow_mul_exp_le_exp_half ha k hs0

/-- Elementary Gamma integral $\int_0^\infty s^k e^{-a s}\,ds = k! / a^{k+1}$ for $a > 0$. -/
theorem integral_pow_mul_exp_Ioi {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∫ s in Ioi (0 : ℝ), s ^ k * Real.exp (-a * s) = (k.factorial : ℝ) / a ^ (k + 1) := by
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    have hderiv : ∀ s ∈ Ici (0 : ℝ),
        HasDerivAt (fun x : ℝ ↦ -a⁻¹ * Real.exp (-a * x))
          (Real.exp (-a * s)) s := fun s _ ↦ by
      have hd1 : HasDerivAt (fun x : ℝ ↦ -a * x) (-a) s := by
        simpa only [mul_one] using (hasDerivAt_id' s).const_mul (-a)
      have hd2 := hd1.exp.const_mul (-a⁻¹)
      refine hd2.congr_deriv ?_
      field_simp [ha.ne']
    have hlim : Tendsto (fun x : ℝ ↦ -a⁻¹ * Real.exp (-a * x)) atTop (nhds 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ Real.exp (-a * x)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) tendsto_id)
      simpa only [mul_zero] using h0.const_mul (-a⁻¹)
    have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0) hlim
    simp only [mul_zero, Real.exp_zero, mul_one, zero_sub, neg_neg] at hint
    rw [hint, one_div]
  | succ k ih =>
    let F : ℝ → ℝ := fun s ↦ -a⁻¹ * (s ^ (k + 1) * Real.exp (-a * s))
    let F' : ℝ → ℝ := fun s ↦
      s ^ (k + 1) * Real.exp (-a * s) - ((k + 1 : ℝ) / a) * (s ^ k * Real.exp (-a * s))
    have hderiv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt F (F' s) s := fun s _ ↦ by
      have hd_pow : HasDerivAt (fun x : ℝ ↦ x ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * s ^ k) s := by
        simpa only [Nat.add_sub_cancel] using hasDerivAt_pow (k + 1) s
      have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (-a * x))
          (Real.exp (-a * s) * (-a)) s := by
        simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (-a)).exp
      have hd_mul := (hd_pow.mul hd_exp).const_mul (-a⁻¹)
      refine hd_mul.congr_deriv ?_
      dsimp only [F']
      push_cast
      field_simp [ha.ne']
      ring
    have hF'_int : IntegrableOn F' (Ioi 0) volume :=
      (integrableOn_pow_mul_exp_Ioi ha (k + 1)).sub
        ((integrableOn_pow_mul_exp_Ioi ha k).const_mul ((k + 1 : ℝ) / a))
    have hF_lim : Tendsto F atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_mul_exp_atTop_zero ha (k + 1)).const_mul (-a⁻¹)
    have hibp := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hF'_int hF_lim
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, sub_zero] at hibp
    have hsub : ∫ s in Ioi (0 : ℝ), F' s =
        (∫ s in Ioi (0 : ℝ), s ^ (k + 1) * Real.exp (-a * s)) -
          ((k + 1 : ℝ) / a) * ∫ s in Ioi (0 : ℝ), s ^ k * Real.exp (-a * s) := by
      dsimp only [F']
      rw [integral_sub (integrableOn_pow_mul_exp_Ioi ha (k + 1))
        ((integrableOn_pow_mul_exp_Ioi ha k).const_mul _), integral_const_mul]
    rw [hsub] at hibp
    have heq : ∫ s in Ioi (0 : ℝ), s ^ (k + 1) * Real.exp (-a * s) =
        ((k + 1 : ℝ) / a) * ∫ s in Ioi (0 : ℝ), s ^ k * Real.exp (-a * s) := by linarith
    rw [heq, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp [ha.ne']
    ring

/-- Triangular Fubini shear identity on $(0, \infty)^2$: for a Banach-space-valued kernel $F$
continuous on $[0, \infty)^2$ and integrable on $(0, \infty) \times (0, \infty)$,
$\int_0^\infty \left(\int_0^t F(t - s, s)\,ds\right) dt =
\int_0^\infty \int_0^\infty F(r, s)\,dr\,ds$. -/
theorem integral_Ioi_integral_Ioc_eq_integral_Ioi_Ioi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ → ℝ → E}
    (hcont : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Ici 0 ×ˢ Ici 0))
    (hint : IntegrableOn (fun p : ℝ × ℝ ↦ F p.1 p.2)
      (Ioi 0 ×ˢ Ioi 0) (volume.prod volume)) :
    (∫ t in Ioi (0 : ℝ), ∫ s in Ioc 0 t, F (t - s) s) =
      ∫ s in Ioi (0 : ℝ), ∫ r in Ioi (0 : ℝ), F r s := by
  let U : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 < p.1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_fst)
  let G : ℝ → ℝ → E := fun t s ↦ if s < t then F (t - s) s else 0
  have hG_meas : AEStronglyMeasurable (Function.uncurry G)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ F (p.1 - p.2) p.2) U := by
      refine hcont.comp
        ((continuous_fst.sub continuous_snd).prodMk continuous_snd).continuousOn ?_
      rintro ⟨t, s⟩ ⟨hs0, hst⟩
      exact ⟨sub_nonneg.mpr hst.le, hs0.le⟩
    have h2 : AEStronglyMeasurable (U.indicator fun p : ℝ × ℝ ↦ F (p.1 - p.2) p.2)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      (aestronglyMeasurable_indicator_iff hU_open.measurableSet).mpr
        (h1.aestronglyMeasurable hU_open.measurableSet)
    refine h2.congr ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
    rcases hp with ⟨_, hs0⟩
    by_cases hst : p.2 < p.1
    · have hpU : p ∈ U := ⟨hs0, hst⟩
      simp only [Set.indicator_of_mem hpU, Function.uncurry, G, hst, ↓reduceIte]
    · have hpU : p ∉ U := fun h ↦ hst h.2
      simp only [Set.indicator_of_notMem hpU, Function.uncurry, G, hst, ↓reduceIte]
  have hinner_shift : ∀ s : ℝ, 0 < s →
      (∫ t in Ioi (0 : ℝ), G t s) = ∫ r in Ioi (0 : ℝ), F r s := by
    intro s hs
    have hpt : (Ioi (0 : ℝ)).indicator (fun t ↦ G t s) =
        fun t ↦ (Ioi (0 : ℝ)).indicator (fun r ↦ F r s) (t - s) := by
      ext t
      by_cases ht : 0 < t
      · by_cases hst : s < t
        · have hsub : 0 < t - s := sub_pos.mpr hst
          simp only [Set.indicator_of_mem (mem_Ioi.mpr ht),
            Set.indicator_of_mem (mem_Ioi.mpr hsub), G, hst, ↓reduceIte]
        · have hsub : ¬ (0 < t - s) := fun h ↦ hst (sub_pos.mp h)
          simp only [Set.indicator_of_mem (mem_Ioi.mpr ht),
            Set.indicator_of_notMem (show t - s ∉ Ioi (0 : ℝ) from hsub), G, hst, ↓reduceIte]
      · have hsub : ¬ (0 < t - s) := fun h ↦ ht (by linarith)
        simp only [Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht),
          Set.indicator_of_notMem (show t - s ∉ Ioi (0 : ℝ) from hsub)]
    rw [← integral_indicator measurableSet_Ioi, hpt,
      integral_sub_right_eq_self (fun r ↦ (Ioi (0 : ℝ)).indicator (fun r ↦ F r s) r) s,
      integral_indicator measurableSet_Ioi]
  have hnorm_shift : ∀ s : ℝ, 0 < s →
      (∫ t in Ioi (0 : ℝ), ‖G t s‖) = ∫ r in Ioi (0 : ℝ), ‖F r s‖ := by
    intro s hs
    have hpt : (Ioi (0 : ℝ)).indicator (fun t ↦ ‖G t s‖) =
        fun t ↦ (Ioi (0 : ℝ)).indicator (fun r ↦ ‖F r s‖) (t - s) := by
      ext t
      by_cases ht : 0 < t
      · by_cases hst : s < t
        · have hsub : 0 < t - s := sub_pos.mpr hst
          simp only [Set.indicator_of_mem (mem_Ioi.mpr ht),
            Set.indicator_of_mem (mem_Ioi.mpr hsub), G, hst, ↓reduceIte]
        · have hsub : ¬ (0 < t - s) := fun h ↦ hst (sub_pos.mp h)
          simp only [Set.indicator_of_mem (mem_Ioi.mpr ht),
            Set.indicator_of_notMem (show t - s ∉ Ioi (0 : ℝ) from hsub), G, hst, ↓reduceIte,
            norm_zero]
      · have hsub : ¬ (0 < t - s) := fun h ↦ ht (by linarith)
        simp only [Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht),
          Set.indicator_of_notMem (show t - s ∉ Ioi (0 : ℝ) from hsub)]
    rw [← integral_indicator measurableSet_Ioi, hpt,
      integral_sub_right_eq_self (fun r ↦ (Ioi (0 : ℝ)).indicator (fun r ↦ ‖F r s‖) r) s,
      integral_indicator measurableSet_Ioi]
  have hG_int : Integrable (Function.uncurry G)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff' hG_meas]
    have hint_prod : Integrable (fun p : ℝ × ℝ ↦ F p.1 p.2)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      rwa [Measure.prod_restrict]
    have hprod_swap := (integrable_prod_iff' hint_prod.aestronglyMeasurable).mp hint_prod
    refine ⟨?_, ?_⟩
    · filter_upwards [hprod_swap.1, ae_restrict_mem measurableSet_Ioi] with s hs_int hs_pos
      have hs0 : 0 < s := mem_Ioi.mp hs_pos
      have hmeas_t : AEStronglyMeasurable (fun t ↦ G t s) (volume.restrict (Ioi (0 : ℝ))) := by
        have hcont_t : ContinuousOn (fun t ↦ F (t - s) s) (Ioi s) :=
          hcont.comp ((continuous_id.sub continuous_const).prodMk continuous_const).continuousOn
            fun t ht ↦ ⟨sub_nonneg.mpr (le_of_lt ht), hs0.le⟩
        have h1 : AEStronglyMeasurable ((Ioi s).indicator fun t ↦ F (t - s) s)
            (volume.restrict (Ioi (0 : ℝ))) :=
          (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr
            (hcont_t.aestronglyMeasurable measurableSet_Ioi)
        refine h1.congr (ae_of_all _ fun t ↦ ?_)
        by_cases hst : s < t
        · simp only [Set.indicator_of_mem (mem_Ioi.mpr hst), G, hst, ↓reduceIte]
        · simp only [Set.indicator_of_notMem (show t ∉ Ioi s from hst), G, hst, ↓reduceIte]
      refine ⟨hmeas_t, ?_⟩
      have hfin_r : ∫⁻ r in Ioi (0 : ℝ), ‖F r s‖ₑ ∂volume < ⊤ := hs_int.2
      have hpt_e : (Ioi (0 : ℝ)).indicator (fun t ↦ ‖G t s‖ₑ) =
          fun t ↦ (Ioi (0 : ℝ)).indicator (fun r ↦ ‖F r s‖ₑ) (t - s) := by
        ext t
        by_cases ht : 0 < t
        · by_cases hst : s < t
          · have hsub : 0 < t - s := sub_pos.mpr hst
            simp only [Set.indicator_of_mem (mem_Ioi.mpr ht),
              Set.indicator_of_mem (mem_Ioi.mpr hsub), G, hst, ↓reduceIte]
          · have hsub : ¬ (0 < t - s) := fun h ↦ hst (sub_pos.mp h)
            have hnot : t - s ∉ Ioi (0 : ℝ) := hsub
            simp only [Set.indicator_of_mem (mem_Ioi.mpr ht), Set.indicator_of_notMem hnot,
              G, hst, ↓reduceIte, eNorm_zero]
        · have hsub : ¬ (0 < t - s) := fun h ↦ ht (by linarith)
          simp only [Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht),
            Set.indicator_of_notMem (show t - s ∉ Ioi (0 : ℝ) from hsub)]
      change ∫⁻ t in Ioi (0 : ℝ), ‖G t s‖ₑ ∂volume < ⊤
      rw [← lintegral_indicator measurableSet_Ioi, hpt_e,
        lintegral_sub_right_eq_self
          (fun r ↦ (Ioi (0 : ℝ)).indicator (fun r ↦ ‖F r s‖ₑ) r) s,
        lintegral_indicator measurableSet_Ioi]
      exact hfin_r
    · refine hprod_swap.2.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact (hnorm_shift s hs).symm
  have hswap := integral_integral_swap hG_int
  have hLHS : (∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), G t s) =
      ∫ t in Ioi (0 : ℝ), ∫ s in Ioc 0 t, F (t - s) s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hpt : ∀ s ∈ Ioi (0 : ℝ), G t s = (Ioo 0 t).indicator (fun s ↦ F (t - s) s) s := by
      intro s hs
      by_cases hst : s < t
      · simp only [G, hst, ↓reduceIte,
          Set.indicator_of_mem (show s ∈ Ioo 0 t from ⟨hs, hst⟩)]
      · simp only [G, hst, ↓reduceIte,
          Set.indicator_of_notMem (fun h : s ∈ Ioo 0 t ↦ hst h.2)]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, setIntegral_indicator measurableSet_Ioo,
      Ioi_inter_Ioo, max_self, setIntegral_congr_set Ioo_ae_eq_Ioc]
  have hRHS : (∫ s in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), G t s) =
      ∫ s in Ioi (0 : ℝ), ∫ r in Ioi (0 : ℝ), F r s :=
    setIntegral_congr_fun measurableSet_Ioi hinner_shift
  rw [← hLHS, hswap, hRHS]

end GammaAndFubini

/-! ### 2. Resolvent and Exact Variational Identity for Symmetric Contraction Semigroups -/

section Resolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

namespace SymmetricContractionSemigroup

variable (T : SymmetricContractionSemigroup H)

/-- Continuity of the composition $s \mapsto T_{\varphi(s)} f(s)$ on any set where $\varphi \ge 0$
and $f$ are continuous. -/
lemma continuousOn_op_comp {S : Set ℝ} {φ : ℝ → ℝ} {f : ℝ → H}
    (hφ_cont : ContinuousOn φ S) (hφ_nn : ∀ s ∈ S, 0 ≤ φ s) (hf_cont : ContinuousOn f S) :
    ContinuousOn (fun s ↦ T.op (φ s) (f s)) S := by
  intro s₀ hs₀
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (hf_cont s₀ hs₀) (ε / 2) (half_pos hε)
  have hcomp_orb : ContinuousWithinAt (fun s ↦ T.op (φ s) (f s₀)) S s₀ :=
    (T.continuousOn_orbit (f s₀) (φ s₀) (hφ_nn s₀ hs₀)).comp (hφ_cont s₀ hs₀)
      (fun s hs ↦ hφ_nn s hs)
  obtain ⟨δ₂, hδ₂, h2⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hcomp_orb (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hdist ↦ ?_⟩
  rw [dist_eq_norm]
  have hsplit : T.op (φ s) (f s) - T.op (φ s₀) (f s₀) =
      T.op (φ s) (f s - f s₀) + (T.op (φ s) (f s₀) - T.op (φ s₀) (f s₀)) := by
    rw [map_sub]; abel
  rw [hsplit]
  have ha : ‖T.op (φ s) (f s - f s₀)‖ < ε / 2 :=
    (T.norm_op_le (hφ_nn s hs) _).trans_lt
      (by simpa only [dist_eq_norm] using h1 hs (hdist.trans_le (min_le_left _ _)))
  have hb : ‖T.op (φ s) (f s₀) - T.op (φ s₀) (f s₀)‖ < ε / 2 := by
    simpa only [dist_eq_norm] using h2 hs (hdist.trans_le (min_le_right _ _))
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Integrability of $s \mapsto e^{-\lambda s} T_s u$ on $(0, \infty)$ for $\lambda > 0$. -/
lemma integrableOn_exp_smul_op {lam : ℝ} (hlam : 0 < lam) (u : H) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-lam * s) • T.op s u) (Ioi 0) volume := by
  have hcont : ContinuousOn (fun s : ℝ ↦ Real.exp (-lam * s) • T.op s u) (Ioi 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
      ((T.continuousOn_orbit u).mono Ioi_subset_Ici_self)
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).mul_const ‖u‖).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (T.norm_op_le (le_of_lt hs) u) (Real.exp_pos _).le

/-- Resolvent operator $R_\lambda^T u = \int_0^\infty e^{-\lambda s} T_s u\,ds$. -/
noncomputable def resolvent (lam : ℝ) (u : H) : H :=
  ∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) • T.op s u

/-- Definitional equation for `SymmetricContractionSemigroup.resolvent`. -/
lemma resolvent_def (lam : ℝ) (u : H) :
    T.resolvent lam u = ∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) • T.op s u := rfl

/-- Norm bound $\|R_\lambda^T u\| \le \lambda^{-1} \|u\|$ for $\lambda > 0$. -/
lemma norm_resolvent_le {lam : ℝ} (hlam : 0 < lam) (u : H) :
    ‖T.resolvent lam u‖ ≤ lam⁻¹ * ‖u‖ := by
  calc ‖T.resolvent lam u‖
      ≤ ∫ s in Ioi (0 : ℝ), ‖Real.exp (-lam * s) • T.op s u‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) * ‖u‖ := by
        refine setIntegral_mono_on (T.integrableOn_exp_smul_op hlam u).norm
          ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).mul_const ‖u‖)
          measurableSet_Ioi fun s hs ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (T.norm_op_le (le_of_lt hs) u) (Real.exp_pos _).le
    _ = (∫ s in Ioi (0 : ℝ), Real.exp (-lam * s)) * ‖u‖ := integral_mul_const _ _
    _ = lam⁻¹ * ‖u‖ := by
        have h0 := integral_pow_mul_exp_Ioi hlam 0
        simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one,
          one_div] at h0
        rw [h0]

/-- Right-derivative limit $h^{-1}(R_\lambda^T g - T_h R_\lambda^T g) \to g - \lambda R_\lambda^T g$
as $h \downarrow 0$. -/
theorem tendsto_resolvent_diffQuotient {lam : ℝ} (hlam : 0 < lam) (g : H) :
    Tendsto (fun h : ℝ ↦ h⁻¹ • (T.resolvent lam g - T.op h (T.resolvent lam g)))
      (nhdsWithin 0 (Ioi 0)) (nhds (g - lam • T.resolvent lam g)) := by
  let w : H := T.resolvent lam g
  let F : ℝ → H := fun s ↦ Real.exp (-lam * s) • T.op s g
  have hF_int : IntegrableOn F (Ioi 0) volume := T.integrableOn_exp_smul_op hlam g
  have hF_cont : ContinuousOn F (Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
      (T.continuousOn_orbit g)
  -- Step 1: Rewrite T_h w = e^{λ h} (w - ∫_0^h F(r) dr).
  have hTh_eq : ∀ h > 0, T.op h w =
      Real.exp (lam * h) • (w - ∫ r in Ioc 0 h, F r) := by
    intro h hh
    have hcomm : T.op h w = ∫ s in Ioi (0 : ℝ), T.op h (F s) :=
      ((T.op h).integral_comp_comm hF_int).symm
    have hpt : ∀ s ∈ Ioi (0 : ℝ),
        T.op h (F s) = Real.exp (lam * h) • F (s + h) := by
      intro s hs
      dsimp only [F]
      rw [map_smul, ← T.op_add_apply hh.le (le_of_lt hs), smul_smul, ← Real.exp_add,
        show h + s = s + h by ring, show lam * h + -lam * (s + h) = -lam * s by ring]
    have hshift : (∫ s in Ioi (0 : ℝ), F (s + h)) = ∫ r in Ioi h, F r := by
      have h1 : (Ioi (0 : ℝ)).indicator (fun s ↦ F (s + h)) =
          fun s ↦ (Ioi h).indicator F (s + h) := by
        ext s
        by_cases hs : 0 < s
        · simp only [Set.indicator_of_mem (mem_Ioi.mpr hs),
            Set.indicator_of_mem (mem_Ioi.mpr (by linarith : h < s + h))]
        · have hnot : s + h ∉ Ioi h := fun h' ↦ hs (by linarith [mem_Ioi.mp h'])
          simp only [Set.indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs),
            Set.indicator_of_notMem hnot]
      rw [← integral_indicator measurableSet_Ioi, h1,
        integral_add_right_eq_self (fun r ↦ (Ioi h).indicator F r) h,
        integral_indicator measurableSet_Ioi]
    have hsplit : w = (∫ r in Ioc 0 h, F r) + ∫ r in Ioi h, F r := by
      have hunion : Ioi (0 : ℝ) = Ioc 0 h ∪ Ioi h := (Ioc_union_Ioi_eq_Ioi hh.le).symm
      have hdisj : Disjoint (Ioc (0 : ℝ) h) (Ioi h) := Ioc_disjoint_Ioi_same
      change ∫ r in Ioi (0 : ℝ), F r = (∫ r in Ioc 0 h, F r) + ∫ r in Ioi h, F r
      rw [hunion, setIntegral_union hdisj measurableSet_Ioi
        (hF_int.mono_set Ioc_subset_Ioi_self)
        (hF_int.mono_set (Ioi_subset_Ioi hh.le))]
    rw [hcomm, setIntegral_congr_fun measurableSet_Ioi hpt, integral_smul, hshift]
    have hsub : ∫ r in Ioi h, F r = w - ∫ r in Ioc 0 h, F r := eq_sub_of_add_eq' hsplit.symm
    rw [hsub]
  -- Step 2: h⁻¹ • ∫_0^h F(r) dr → F(0) = g as h → 0⁺.
  have havg : Tendsto (fun h : ℝ ↦ h⁻¹ • ∫ r in Ioc 0 h, F r)
      (nhdsWithin 0 (Ioi 0)) (nhds g) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hF0 : F 0 = g := by simp [F]
    have hcont0 := Metric.tendsto_nhdsWithin_nhds.mp (hF_cont 0 (mem_Ici.mpr le_rfl))
      (ε / 2) (half_pos hε)
    obtain ⟨δ, hδ, hδ_bound⟩ := hcont0
    refine ⟨δ, hδ, fun h hh hdist ↦ ?_⟩
    have hh0 : 0 < h := hh
    rw [Real.dist_eq, sub_zero, abs_of_pos hh0] at hdist
    have hvol_lt : volume (Ioc (0 : ℝ) h) < ⊤ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    have hg_int : IntegrableOn (fun _ : ℝ ↦ g) (Ioc 0 h) volume :=
      integrableOn_const (hs := hvol_lt.ne) (hC := eNorm_ne_top)
    have hε_int : IntegrableOn (fun _ : ℝ ↦ ε / 2) (Ioc 0 h) volume :=
      integrableOn_const (hs := hvol_lt.ne) (hC := eNorm_ne_top)
    have hconst : h⁻¹ • ∫ _ in Ioc 0 h, g = g := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal hh0.le, smul_smul, inv_mul_cancel₀ hh0.ne', one_smul]
    have hsub_eq : h⁻¹ • (∫ r in Ioc 0 h, F r) - g =
        h⁻¹ • ∫ r in Ioc 0 h, (F r - g) := by
      conv_lhs => rw [← hconst]
      rw [← smul_sub, integral_sub (hF_int.mono_set Ioc_subset_Ioi_self) hg_int]
    rw [dist_eq_norm, hsub_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh0.le)]
    have hle : ‖∫ r in Ioc 0 h, (F r - g)‖ ≤ h * (ε / 2) := by
      calc ‖∫ r in Ioc 0 h, (F r - g)‖
          ≤ ∫ r in Ioc 0 h, ‖F r - g‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Ioc 0 h, (ε / 2) := by
            refine setIntegral_mono_on
              ((hF_int.mono_set Ioc_subset_Ioi_self).sub hg_int).norm
              hε_int measurableSet_Ioc fun r hr ↦ ?_
            have hr_dist : dist r 0 < δ := by
              rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]
              exact hr.2.trans_lt hdist
            have hrb := hδ_bound (mem_Ici.mpr hr.1.le) hr_dist
            rw [hF0, dist_eq_norm] at hrb
            exact hrb.le
        _ = h * (ε / 2) := by
            rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal hh0.le, smul_eq_mul]
    calc h⁻¹ * ‖∫ r in Ioc 0 h, (F r - g)‖
        ≤ h⁻¹ * (h * (ε / 2)) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hh0.le)
      _ = ε / 2 := by field_simp [hh0.ne']
      _ < ε := half_lt_self hε
  -- Step 3: Combine algebraic decomposition with limits.
  have hslope : Tendsto (fun h : ℝ ↦ (1 - Real.exp (lam * h)) / h)
      (nhdsWithin 0 (Ioi 0)) (nhds (-lam)) := by
    have hd : HasDerivAt (fun h : ℝ ↦ 1 - Real.exp (lam * h)) (-lam) 0 := by
      have hd1 : HasDerivAt (fun h : ℝ ↦ Real.exp (lam * h)) lam 0 := by
        simpa only [mul_zero, Real.exp_zero, one_mul, mul_one] using
          ((hasDerivAt_id' (0 : ℝ)).const_mul lam).exp
      exact hd1.const_sub 1
    have h1 := hasDerivAt_iff_tendsto_slope.mp hd
    have h2 : Tendsto (fun h : ℝ ↦ slope (fun x ↦ 1 - Real.exp (lam * x)) 0 h)
        (nhdsWithin 0 (Ioi 0)) (nhds (-lam)) :=
      h1.mono_left (nhdsWithin_mono 0 fun x hx ↦ ne_of_gt hx)
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    simp only [slope_def_field, mul_zero, Real.exp_zero, sub_self, sub_zero]
  have hexp1 : Tendsto (fun h : ℝ ↦ Real.exp (lam * h)) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have hc : Continuous (fun h : ℝ ↦ Real.exp (lam * h)) := by fun_prop
    simpa only [mul_zero, Real.exp_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcomb : Tendsto (fun h : ℝ ↦
      ((1 - Real.exp (lam * h)) / h) • w +
        Real.exp (lam * h) • (h⁻¹ • ∫ r in Ioc 0 h, F r))
      (nhdsWithin 0 (Ioi 0)) (nhds ((-lam) • w + (1 : ℝ) • g)) :=
    (hslope.smul_const w).add (hexp1.smul havg)
  have hlim_eq : (-lam) • w + (1 : ℝ) • g = g - lam • w := by
    rw [neg_smul, one_smul, sub_eq_add_neg, add_comm]
  rw [hlim_eq] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : 0 < h := hh
  change ((1 - Real.exp (lam * h)) / h) • w +
      Real.exp (lam * h) • (h⁻¹ • ∫ r in Ioc 0 h, F r) = h⁻¹ • (w - T.op h w)
  rw [hTh_eq h hh0, smul_sub, smul_sub, smul_sub, sub_sub_eq_add_sub]
  have h1 : h⁻¹ • w - h⁻¹ • (Real.exp (lam * h) • w) =
      ((1 - Real.exp (lam * h)) / h) • w := by
    rw [smul_smul, ← sub_smul, div_eq_inv_mul, mul_sub, mul_one]
  have h2 : h⁻¹ • (Real.exp (lam * h) • ∫ r in Ioc 0 h, F r) =
      Real.exp (lam * h) • (h⁻¹ • ∫ r in Ioc 0 h, F r) := by
    rw [smul_smul, smul_smul, mul_comm]
  rw [← h1, ← h2]; abel

/-- Every resolvent image $R_\lambda^T g$ ($\lambda > 0$) lies in the semigroup form domain
$\mathcal{D}(\mathcal{E}_T)$ and satisfies the exact variational identity
$\lambda \langle v, R_\lambda^T g \rangle + \mathcal{E}_T(v, R_\lambda^T g) = \langle v, g \rangle$
for all $v \in \mathcal{D}(\mathcal{E}_T)$. -/
theorem resolvent_mem_formDomain_and_bilinearForm {lam : ℝ} (hlam : 0 < lam) (g : H) :
    T.resolvent lam g ∈ T.formDomain ∧
      ∀ {v : H}, v ∈ T.formDomain →
        lam * ⟪v, T.resolvent lam g⟫ + T.bilinearForm v (T.resolvent lam g) = ⟪v, g⟫ := by
  let w : H := T.resolvent lam g
  have hdiff := T.tendsto_resolvent_diffQuotient hlam g
  have hform_lim : Tendsto (fun h : ℝ ↦ T.formQuotient h w)
      (nhdsWithin 0 (Ioi 0)) (nhds ⟪w, g - lam • w⟫) := by
    have h1 := Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := w)) hdiff
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    rw [inner_smul_right, T.formQuotient_def]
  have hw_dom : w ∈ T.formDomain := (T.mem_formDomain_and_form_eq_of_tendsto hform_lim).1
  refine ⟨hw_dom, fun {v} hv ↦ ?_⟩
  have hlim1 : Tendsto (fun h : ℝ ↦ h⁻¹ * ⟪v, w - T.op h w⟫)
      (nhdsWithin 0 (Ioi 0)) (nhds (T.bilinearForm v w)) :=
    T.tendsto_bilinearFormQuotient hv hw_dom
  have hlim2 : Tendsto (fun h : ℝ ↦ h⁻¹ * ⟪v, w - T.op h w⟫)
      (nhdsWithin 0 (Ioi 0)) (nhds ⟪v, g - lam • w⟫) := by
    have h1 := Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := v)) hdiff
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    rw [inner_smul_right]
  have heq := tendsto_nhds_unique hlim1 hlim2
  rw [inner_sub_right, inner_smul_right] at heq
  linarith

end SymmetricContractionSemigroup

end Resolvent

/-! ### 3. Exponentially-Bounded Semigroups and Post–Widder Inversion -/

section PostWidder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Integrability of $s \mapsto s^k e^{-\lambda s} U_s u$ on $(0, \infty)$ when
$\|U_s\| \le e^{\omega s}$ and $\omega < \lambda$. -/
lemma integrableOn_pow_exp_smul_op {U : ℝ → H →L[ℝ] H} {ω lam : ℝ} (hlam : ω < lam)
    (h_norm : ∀ {t : ℝ}, 0 ≤ t → ‖U t‖ ≤ Real.exp (ω * t))
    (h_cont : ∀ u : H, ContinuousOn (fun t ↦ U t u) (Ici 0)) (k : ℕ) (u : H) :
    IntegrableOn (fun s : ℝ ↦ (s ^ k * Real.exp (-lam * s)) • U s u) (Ioi 0) volume := by
  have hgap : 0 < lam - ω := sub_pos.mpr hlam
  have hcont_f : ContinuousOn (fun s : ℝ ↦ (s ^ k * Real.exp (-lam * s)) • U s u) (Ioi 0) :=
    ((continuous_pow k).mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousOn.smul
        ((h_cont u).mono Ioi_subset_Ici_self)
  refine ((integrableOn_pow_mul_exp_Ioi hgap k).mul_const ‖u‖).mono'
    (hcont_f.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 ≤ s := le_of_lt hs
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hs0 k) (Real.exp_pos _).le)]
  calc s ^ k * Real.exp (-lam * s) * ‖U s u‖
      ≤ s ^ k * Real.exp (-lam * s) * (Real.exp (ω * s) * ‖u‖) :=
        mul_le_mul_of_nonneg_left
          (((U s).le_opNorm u).trans (mul_le_mul_of_nonneg_right (h_norm hs0) (norm_nonneg u)))
          (mul_nonneg (pow_nonneg hs0 k) (Real.exp_pos _).le)
    _ = s ^ k * Real.exp (-(lam - ω) * s) * ‖u‖ := by
        rw [← mul_assoc, mul_assoc (s ^ k), ← Real.exp_add]
        congr 3; ring

/-- Resolvent bounded linear operator $R_\lambda^U u = \int_0^\infty e^{-\lambda s} U_s u\,ds$
for an exponentially-bounded strongly continuous semigroup $U$ and $\lambda > \omega$. -/
noncomputable def opResolventCLM {U : ℝ → H →L[ℝ] H} {ω lam : ℝ} (hlam : ω < lam)
    (h_norm : ∀ {t : ℝ}, 0 ≤ t → ‖U t‖ ≤ Real.exp (ω * t))
    (h_cont : ∀ u : H, ContinuousOn (fun t ↦ U t u) (Ici 0)) : H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) • U s u
      map_add' := fun u v ↦ by
        have hu := integrableOn_pow_exp_smul_op hlam h_norm h_cont 0 u
        have hv := integrableOn_pow_exp_smul_op hlam h_norm h_cont 0 v
        simp only [pow_zero, one_mul] at hu hv
        simpa only [map_add, smul_add] using integral_add hu hv
      map_smul' := fun c u ↦ by
        simp only [RingHom.id_apply, map_smul, smul_comm (Real.exp _) c, integral_smul] }
    (lam - ω)⁻¹ fun u ↦ by
      have hgap : 0 < lam - ω := sub_pos.mpr hlam
      have hu := integrableOn_pow_exp_smul_op hlam h_norm h_cont 0 u
      simp only [pow_zero, one_mul] at hu
      calc ‖∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) • U s u‖
          ≤ ∫ s in Ioi (0 : ℝ), ‖Real.exp (-lam * s) • U s u‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ s in Ioi (0 : ℝ), Real.exp (-(lam - ω) * s) * ‖u‖ := by
            refine setIntegral_mono_on hu.norm
              ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hgap) 0).mul_const ‖u‖)
              measurableSet_Ioi fun s hs ↦ ?_
            have hs0 : 0 ≤ s := le_of_lt hs
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
            calc Real.exp (-lam * s) * ‖U s u‖
                ≤ Real.exp (-lam * s) * (Real.exp (ω * s) * ‖u‖) :=
                  mul_le_mul_of_nonneg_left
                    (((U s).le_opNorm u).trans
                      (mul_le_mul_of_nonneg_right (h_norm hs0) (norm_nonneg u)))
                    (Real.exp_pos _).le
              _ = Real.exp (-(lam - ω) * s) * ‖u‖ := by
                  rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
        _ = (∫ s in Ioi (0 : ℝ), Real.exp (-(lam - ω) * s)) * ‖u‖ := integral_mul_const _ _
        _ = (lam - ω)⁻¹ * ‖u‖ := by
            have h0 := integral_pow_mul_exp_Ioi hgap 0
            simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one,
              one_div] at h0
            rw [h0]

omit [CompleteSpace H] in
/-- Evaluation formula for `opResolventCLM`. -/
lemma opResolventCLM_apply {U : ℝ → H →L[ℝ] H} {ω lam : ℝ} (hlam : ω < lam)
    (h_norm : ∀ {t : ℝ}, 0 ≤ t → ‖U t‖ ≤ Real.exp (ω * t))
    (h_cont : ∀ u : H, ContinuousOn (fun t ↦ U t u) (Ici 0)) (u : H) :
    opResolventCLM hlam h_norm h_cont u =
      ∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) • U s u := rfl

/-- Gamma integral formula for powers of the resolvent:
$(R_\lambda^U)^{n+1} u = \int_0^\infty \frac{s^n}{n!} e^{-\lambda s} U_s u\,ds$. -/
theorem opResolventCLM_pow_apply {U : ℝ → H →L[ℝ] H} {ω lam : ℝ} (_hω : 0 ≤ ω)
    (hlam : ω < lam)
    (h_add : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → U (s + t) = (U s).comp (U t))
    (h_norm : ∀ {t : ℝ}, 0 ≤ t → ‖U t‖ ≤ Real.exp (ω * t))
    (h_cont : ∀ u : H, ContinuousOn (fun t ↦ U t u) (Ici 0)) (n : ℕ) (u : H) :
    ((opResolventCLM hlam h_norm h_cont) ^ (n + 1)) u =
      ∫ s in Ioi (0 : ℝ), ((s ^ n / (n.factorial : ℝ)) * Real.exp (-lam * s)) • U s u := by
  let R := opResolventCLM hlam h_norm h_cont
  have hgap : 0 < lam - ω := sub_pos.mpr hlam
  induction n with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    rfl
  | succ k ih =>
    have hpow : (R ^ (k + 2)) u = R ((R ^ (k + 1)) u) := by
      rw [pow_succ', mul_apply_eq_comp]
    rw [hpow, opResolventCLM_apply, ih]
    have hint_s : IntegrableOn
        (fun s : ℝ ↦ ((s ^ k / (k.factorial : ℝ)) * Real.exp (-lam * s)) • U s u)
        (Ioi 0) volume := by
      have h1 := integrableOn_pow_exp_smul_op hlam h_norm h_cont k u
      have h2 := h1.smul ((k.factorial : ℝ)⁻¹)
      refine IntegrableOn.congr_fun h2 (fun s _ ↦ ?_) measurableSet_Ioi
      dsimp only [Pi.smul_apply]
      rw [smul_smul]; congr 1; ring
    have hpull : ∀ r ∈ Ioi (0 : ℝ),
        Real.exp (-lam * r) • U r
          (∫ s in Ioi (0 : ℝ),
            ((s ^ k / (k.factorial : ℝ)) * Real.exp (-lam * s)) • U s u) =
        ∫ s in Ioi (0 : ℝ),
          ((s ^ k / (k.factorial : ℝ)) * Real.exp (-lam * (r + s))) • U (r + s) u := by
      intro r hr
      rw [← (U r).integral_comp_comm hint_s, ← integral_smul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      rw [map_smul, smul_smul, ← ContinuousLinearMap.comp_apply,
        ← h_add (le_of_lt hr) (le_of_lt hs), ← mul_assoc, mul_comm (Real.exp (-lam * r)),
        mul_assoc, ← Real.exp_add]
      congr 2; exact congrArg Real.exp (by ring)
    rw [setIntegral_congr_fun measurableSet_Ioi hpull]
    let F : ℝ → ℝ → H := fun r s ↦
      ((s ^ k / (k.factorial : ℝ)) * Real.exp (-lam * (r + s))) • U (r + s) u
    have hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Ici 0 ×ˢ Ici 0) := by
      have hscal : Continuous (fun p : ℝ × ℝ ↦
          (p.2 ^ k / (k.factorial : ℝ)) * Real.exp (-lam * (p.1 + p.2))) := by fun_prop
      have hop : ContinuousOn (fun p : ℝ × ℝ ↦ U (p.1 + p.2) u) (Ici 0 ×ˢ Ici 0) :=
        (h_cont u).comp (continuous_fst.add continuous_snd).continuousOn fun p hp ↦
          add_nonneg hp.1 hp.2
      exact hscal.continuousOn.smul hop
    have hF_int : IntegrableOn (fun p : ℝ × ℝ ↦ F p.1 p.2)
        (Ioi 0 ×ˢ Ioi 0) (volume.prod volume) := by
      let g1 : ℝ → ℝ := fun r ↦ Real.exp (-(lam - ω) * r)
      let g2 : ℝ → ℝ := fun s ↦
        ((s ^ k / (k.factorial : ℝ)) * Real.exp (-(lam - ω) * s)) * ‖u‖
      have hg1 : IntegrableOn g1 (Ioi 0) volume :=
        integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hgap) 0
      have hg2 : IntegrableOn g2 (Ioi 0) volume := by
        have h1 := (integrableOn_pow_mul_exp_Ioi hgap k).const_mul ((k.factorial : ℝ)⁻¹)
        have h2 := h1.mul_const ‖u‖
        refine IntegrableOn.congr_fun h2 (fun s _ ↦ ?_) measurableSet_Ioi
        dsimp only [g2]; ring
      have hprod_g : IntegrableOn (fun p : ℝ × ℝ ↦ g1 p.1 * g2 p.2)
          (Ioi 0 ×ˢ Ioi 0) (volume.prod volume) := by
        rw [IntegrableOn, ← Measure.prod_restrict]
        exact hg1.mul_prod hg2
      refine hprod_g.mono'
        ((hF_cont.mono (prod_mono Ioi_subset_Ici_self Ioi_subset_Ici_self)).aestronglyMeasurable
          (measurableSet_Ioi.prod measurableSet_Ioi)) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
      have hp1 : 0 ≤ p.1 := le_of_lt hp.1
      have hp2 : 0 ≤ p.2 := le_of_lt hp.2
      have hfac_nn : 0 ≤ (p.2 ^ k / (k.factorial : ℝ)) * Real.exp (-lam * (p.1 + p.2)) :=
        mul_nonneg (div_nonneg (pow_nonneg hp2 k) (Nat.cast_nonneg _)) (Real.exp_pos _).le
      dsimp only [F, g1, g2]
      rw [norm_smul, Real.norm_of_nonneg hfac_nn]
      calc (p.2 ^ k / (k.factorial : ℝ)) * Real.exp (-lam * (p.1 + p.2)) * ‖U (p.1 + p.2) u‖
          ≤ (p.2 ^ k / (k.factorial : ℝ)) * Real.exp (-lam * (p.1 + p.2)) *
              (Real.exp (ω * (p.1 + p.2)) * ‖u‖) :=
            mul_le_mul_of_nonneg_left
              (((U (p.1 + p.2)).le_opNorm u).trans
                (mul_le_mul_of_nonneg_right (h_norm (add_nonneg hp1 hp2)) (norm_nonneg u)))
              hfac_nn
        _ = Real.exp (-(lam - ω) * p.1) *
              ((p.2 ^ k / (k.factorial : ℝ)) * Real.exp (-(lam - ω) * p.2) * ‖u‖) := by
            have hexp : Real.exp (-lam * (p.1 + p.2)) * Real.exp (ω * (p.1 + p.2)) =
                Real.exp (-(lam - ω) * p.1) * Real.exp (-(lam - ω) * p.2) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            calc (p.2 ^ k / (k.factorial : ℝ)) * Real.exp (-lam * (p.1 + p.2)) *
                  (Real.exp (ω * (p.1 + p.2)) * ‖u‖)
                = (p.2 ^ k / (k.factorial : ℝ)) *
                    (Real.exp (-lam * (p.1 + p.2)) * Real.exp (ω * (p.1 + p.2))) *
                    ‖u‖ := by ring
              _ = (p.2 ^ k / (k.factorial : ℝ)) *
                    (Real.exp (-(lam - ω) * p.1) * Real.exp (-(lam - ω) * p.2)) *
                    ‖u‖ := by rw [hexp]
              _ = Real.exp (-(lam - ω) * p.1) *
                    ((p.2 ^ k / (k.factorial : ℝ)) * Real.exp (-(lam - ω) * p.2) *
                      ‖u‖) := by ring
    have hswap_rs : (∫ r in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), F r s) =
        ∫ s in Ioi (0 : ℝ), ∫ r in Ioi (0 : ℝ), F r s := by
      have h1 : Integrable (Function.uncurry F)
          ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
        rwa [Measure.prod_restrict]
      exact integral_integral_swap h1
    rw [hswap_rs, ← integral_Ioi_integral_Ioc_eq_integral_Ioi_Ioi hF_cont hF_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hpt_t : ∀ s ∈ Ioc (0 : ℝ) t,
        F (t - s) s = (s ^ k / (k.factorial : ℝ)) • (Real.exp (-lam * t) • U t u) := by
      intro s _
      dsimp only [F]
      rw [sub_add_cancel, smul_smul]
    rw [setIntegral_congr_fun measurableSet_Ioc hpt_t, integral_smul_const, smul_smul]
    congr 1
    have hint_pow : ∫ s in Ioc (0 : ℝ) t, s ^ k / (k.factorial : ℝ) =
        t ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      rw [← intervalIntegral.integral_of_le (le_of_lt ht), intervalIntegral.integral_div,
        integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [h1, h2]
    rw [hint_pow]

/-- Exponentially-bounded Post–Widder inversion: for any strongly continuous semigroup $U_t$ with
$U_{s+t} = U_s U_t$, $\|U_t\| \le e^{\omega t}$ ($\omega \ge 0$), $t > 0$, and $N_0 > 2 \omega t$,
$\left(\frac{k + N_0}{t}\, R_{(k + N_0)/t}^U\right)^{k + N_0} u \to U_t u$ in norm as
$k \to \infty$. -/
theorem tendsto_postWidder_shifted {U : ℝ → H →L[ℝ] H} {ω : ℝ} (hω : 0 ≤ ω)
    (h_add : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → U (s + t) = (U s).comp (U t))
    (h_norm : ∀ {t : ℝ}, 0 ≤ t → ‖U t‖ ≤ Real.exp (ω * t))
    (h_cont : ∀ u : H, ContinuousOn (fun t ↦ U t u) (Ici 0))
    {t : ℝ} (ht : 0 < t) (u : H) {N₀ : ℕ} (hN₀ : 2 * ω * t < (N₀ : ℝ))
    (hN₀_pos : 1 ≤ N₀) :
    Tendsto (fun k : ℕ ↦
      ((((k + N₀ : ℝ) / t) • opResolventCLM (U := U) (ω := ω) (lam := (k + N₀ : ℝ) / t)
        (by
          rw [lt_div_iff₀ ht]; linarith [Nat.cast_nonneg (α := ℝ) k])
        h_norm h_cont) ^ (k + N₀)) u)
      atTop (nhds (U t u)) := by
  let g : ℝ → ℕ → ℝ → ℝ := fun a m s ↦
    (a ^ (m + 1) / (m.factorial : ℝ)) * (s ^ m * Real.exp (-a * s))
  have hg_nn : ∀ {a : ℝ}, 0 < a → ∀ m : ℕ, ∀ {s : ℝ}, 0 ≤ s → 0 ≤ g a m s := by
    intro a ha m s hs
    exact mul_nonneg (div_nonneg (pow_nonneg ha.le _) (Nat.cast_nonneg _))
      (mul_nonneg (pow_nonneg hs m) (Real.exp_pos _).le)
  have hg_int : ∀ {a : ℝ}, 0 < a → ∀ m : ℕ, IntegrableOn (g a m) (Ioi 0) volume :=
    fun ha m ↦ (integrableOn_pow_mul_exp_Ioi ha m).const_mul _
  have hg_mass : ∀ {a : ℝ}, 0 < a → ∀ m : ℕ, ∫ s in Ioi (0 : ℝ), g a m s = 1 := by
    intro a ha m
    dsimp only [g]
    rw [integral_const_mul, integral_pow_mul_exp_Ioi ha m]
    have h1 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have h2 : a ^ (m + 1) ≠ 0 := pow_ne_zero _ ha.ne'
    field_simp [h1, h2]
  have hg_var : ∀ {a : ℝ}, 0 < a → ∀ m : ℕ,
      ∫ s in Ioi (0 : ℝ), (s - ((m : ℝ) + 1) / a) ^ 2 * g a m s =
        ((m : ℝ) + 1) / a ^ 2 := by
    intro a ha m
    have h0 := integral_pow_mul_exp_Ioi ha m
    have h1 := integral_pow_mul_exp_Ioi ha (m + 1)
    have h2 := integral_pow_mul_exp_Ioi ha (m + 2)
    let c : ℝ := a ^ (m + 1) / (m.factorial : ℝ)
    set μ : ℝ := ((m : ℝ) + 1) / a
    have hpt : ∀ s : ℝ, (s - μ) ^ 2 * g a m s =
        c * (s ^ (m + 2) * Real.exp (-a * s)) -
          (2 * μ * c) * (s ^ (m + 1) * Real.exp (-a * s)) +
          (μ ^ 2 * c) * (s ^ m * Real.exp (-a * s)) := fun s ↦ by
      dsimp only [g, c]
      rw [pow_succ s m, pow_succ s (m + 1), pow_succ s m]
      ring
    simp_rw [hpt]
    have hi2 := (integrableOn_pow_mul_exp_Ioi ha (m + 2)).const_mul c
    have hi1 := (integrableOn_pow_mul_exp_Ioi ha (m + 1)).const_mul (2 * μ * c)
    have hi0 := (integrableOn_pow_mul_exp_Ioi ha m).const_mul (μ ^ 2 * c)
    have hi21 : IntegrableOn
        (fun s : ℝ ↦ c * (s ^ (m + 2) * Real.exp (-a * s)) -
          2 * μ * c * (s ^ (m + 1) * Real.exp (-a * s))) (Ioi 0) volume := hi2.sub hi1
    rw [integral_add hi21 hi0, integral_sub hi2 hi1,
      integral_const_mul, integral_const_mul, integral_const_mul, h2, h1, h0]
    dsimp only [c, μ]
    have hf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have ha0 : a ≠ 0 := ha.ne'
    rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]
    push_cast
    rw [pow_succ a (m + 2), pow_succ a (m + 1)]
    field_simp [hf, ha0]
    ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (h_cont u t (mem_Ici.mpr ht.le)) (ε / 2) (half_pos hε)
  let Ctail : ℝ :=
    4 * (Real.exp (2 * ω * t) + Real.exp (ω * t)) * ‖u‖ * (4 * t ^ 2 / δ ^ 2) + 1
  have hCtail_pos : 0 < Ctail := by positivity
  let N₁ : ℕ := max (Nat.ceil (4 * Ctail / ε)) (Nat.ceil (4 * ω * t ^ 2 / δ)) + 1
  refine ⟨N₁, fun k hk ↦ ?_⟩
  let m : ℕ := k + N₀ - 1
  have hm_succ : m + 1 = k + N₀ := by omega
  have hm_cast : ((m + 1 : ℕ) : ℝ) = (k : ℝ) + (N₀ : ℝ) := by
    rw [hm_succ, Nat.cast_add]
  have hm_real : (m : ℝ) + 1 = (k : ℝ) + (N₀ : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hm_cast
  let lam : ℝ := ((k : ℝ) + (N₀ : ℝ)) / t
  have h2ω_lt : 2 * ω < lam := by
    dsimp only [lam]; rw [lt_div_iff₀ ht]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hlam_gt : ω < lam := by linarith
  have hlam_pos : 0 < lam := by linarith
  let μ : ℝ := lam - ω
  have hμ_ge : lam / 2 < μ := by dsimp only [μ]; linarith
  have hμ_pos : 0 < μ := by linarith
  have hpow_smul :
      (((lam • opResolventCLM hlam_gt h_norm h_cont) ^ (k + N₀)) u) =
        ∫ s in Ioi (0 : ℝ), g lam m s • U s u := by
    rw [smul_pow, FunLike.coe_smul, Pi.smul_apply, ← hm_succ,
      opResolventCLM_pow_apply hω hlam_gt h_add h_norm h_cont m u, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [smul_smul]
    congr 1
    dsimp only [g]
    ring
  have hUt_int : U t u = ∫ s in Ioi (0 : ℝ), g lam m s • U t u := by
    rw [integral_smul_const, hg_mass hlam_pos m, one_smul]
  have h1_int : IntegrableOn (fun s : ℝ ↦ g lam m s • U s u) (Ioi 0) volume := by
    have hi := (integrableOn_pow_exp_smul_op hlam_gt h_norm h_cont m u).smul
      (lam ^ (m + 1) / (m.factorial : ℝ))
    refine IntegrableOn.congr_fun hi (fun s _ ↦ ?_) measurableSet_Ioi
    dsimp only [Pi.smul_apply, g]; rw [smul_smul]
  have h2_int : IntegrableOn (fun s : ℝ ↦ g lam m s • U t u) (Ioi 0) volume :=
    (hg_int hlam_pos m).smul_const (U t u)
  have hdiff_int : IntegrableOn (fun s : ℝ ↦ g lam m s • (U s u - U t u)) (Ioi 0) volume :=
    IntegrableOn.congr_fun (h1_int.sub h2_int) (fun s _ ↦ (smul_sub _ _ _).symm) measurableSet_Ioi
  have hdiff_eq :
      (((lam • opResolventCLM hlam_gt h_norm h_cont) ^ (k + N₀)) u) - U t u =
        ∫ s in Ioi (0 : ℝ), g lam m s • (U s u - U t u) := by
    rw [hpow_smul]
    conv_lhs => rw [hUt_int]
    rw [← integral_sub h1_int h2_int]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ (smul_sub _ _ _).symm
  have hratio_pow : (lam / μ) ^ (m + 1) ≤ Real.exp (2 * ω * t) := by
    have hx_le : ω / lam ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hlam_pos two_pos]; linarith
    have h1 : lam / μ = (1 - ω / lam)⁻¹ := by
      dsimp only [μ]; field_simp [hlam_pos.ne', hμ_pos.ne']
    have hpos1 : 0 < 1 - ω / lam := by linarith
    have h2 : (1 - ω / lam)⁻¹ ≤ Real.exp (2 * (ω / lam)) := by
      have h3 : (1 - ω / lam)⁻¹ ≤ 1 + 2 * (ω / lam) := by
        rw [inv_le_comm₀ hpos1 (by positivity)]
        have hsq : 0 ≤ 2 * (ω / lam) * (1 / 2 - ω / lam) :=
          mul_nonneg (by positivity) (by linarith)
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        nlinarith
      exact h3.trans (by linarith [Real.add_one_le_exp (2 * (ω / lam))])
    calc (lam / μ) ^ (m + 1)
        ≤ (Real.exp (2 * (ω / lam))) ^ (m + 1) := by
          rw [h1]; exact pow_le_pow_left₀ (inv_nonneg.mpr hpos1.le) h2 (m + 1)
      _ = Real.exp (((m + 1 : ℕ) : ℝ) * (2 * (ω / lam))) := (exp_natCast_mul _ _).symm
      _ = Real.exp (2 * ω * t) := by
          congr 1; rw [hm_cast]; dsimp only [lam]; field_simp [ht.ne', hlam_pos.ne']
  let mμ : ℝ := ((m : ℝ) + 1) / μ
  have hmμ_shift : |mμ - t| ≤ δ / 2 := by
    have hmμ_eq : mμ - t = (ω * t) / μ := by
      dsimp only [mμ, μ]; rw [hm_real]
      have hlam_mul : lam * t = (k : ℝ) + (N₀ : ℝ) := div_mul_cancel₀ _ ht.ne'
      field_simp [hμ_pos.ne']
      linarith
    rw [hmμ_eq, abs_of_nonneg (div_nonneg (mul_nonneg hω ht.le) hμ_pos.le)]
    have hk_ge : 4 * ω * t ^ 2 / δ ≤ (k : ℝ) := by
      have h1 : (Nat.ceil (4 * ω * t ^ 2 / δ) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (le_max_right _ _).trans (Nat.le_succ _ |>.trans hk)
      exact (Nat.le_ceil _).trans h1
    have hμ_lb : 2 * ω * t / δ ≤ μ := by
      have h1 : 2 * ω * t / δ ≤ ((k : ℝ) + (N₀ : ℝ)) / (2 * t) := by
        rw [div_le_div_iff₀ hδ_pos (mul_pos two_pos ht)]
        have hN0_nn : (0 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_nonneg N₀
        have hk' := (div_le_iff₀ hδ_pos).mp hk_ge
        nlinarith
      have h2 : ((k : ℝ) + (N₀ : ℝ)) / (2 * t) = lam / 2 := by
        dsimp only [lam]; ring
      linarith
    rw [div_le_div_iff₀ hμ_pos two_pos]
    have h3 := mul_le_mul_of_nonneg_right hμ_lb hδ_pos.le
    rw [div_mul_cancel₀ _ hδ_pos.ne'] at h3
    linarith
  let major : ℝ → ℝ := fun s ↦
    (ε / 2) * g lam m s +
      (Real.exp (ω * t) * ‖u‖ / δ ^ 2) * ((s - t) ^ 2 * g lam m s) +
      (Real.exp (2 * ω * t) * ‖u‖ / (δ / 2) ^ 2) * ((s - mμ) ^ 2 * g μ m s)
  have hvar_int : ∀ {a : ℝ}, 0 < a → ∀ c₀ : ℝ,
      IntegrableOn (fun s : ℝ ↦ (s - c₀) ^ 2 * g a m s) (Ioi 0) volume := by
    intro a ha c₀
    have hpt : ∀ s : ℝ, (s - c₀) ^ 2 * g a m s =
        (a ^ (m + 1) / (m.factorial : ℝ)) * (s ^ (m + 2) * Real.exp (-a * s)) -
          (2 * c₀ * (a ^ (m + 1) / (m.factorial : ℝ))) *
            (s ^ (m + 1) * Real.exp (-a * s)) +
          (c₀ ^ 2 * (a ^ (m + 1) / (m.factorial : ℝ))) * (s ^ m * Real.exp (-a * s)) := by
      intro s; dsimp only [g]; rw [pow_succ s m, pow_succ s (m + 1), pow_succ s m]; ring
    simp_rw [hpt]
    exact (((integrableOn_pow_mul_exp_Ioi ha (m + 2)).const_mul _).sub
      ((integrableOn_pow_mul_exp_Ioi ha (m + 1)).const_mul _)).add
      ((integrableOn_pow_mul_exp_Ioi ha m).const_mul _)
  have hm1_int : IntegrableOn (fun s ↦ (ε / 2) * g lam m s) (Ioi 0) volume :=
    (hg_int hlam_pos m).const_mul (ε / 2)
  have hm2_int : IntegrableOn
      (fun s ↦ (Real.exp (ω * t) * ‖u‖ / δ ^ 2) * ((s - t) ^ 2 * g lam m s))
      (Ioi 0) volume := (hvar_int hlam_pos t).const_mul _
  have hm3_int : IntegrableOn
      (fun s ↦ (Real.exp (2 * ω * t) * ‖u‖ / (δ / 2) ^ 2) * ((s - mμ) ^ 2 * g μ m s))
      (Ioi 0) volume := (hvar_int hμ_pos mμ).const_mul _
  have hm12_int : IntegrableOn
      (fun s ↦ (ε / 2) * g lam m s +
        (Real.exp (ω * t) * ‖u‖ / δ ^ 2) * ((s - t) ^ 2 * g lam m s))
      (Ioi 0) volume := hm1_int.add hm2_int
  have hmajor_int : IntegrableOn major (Ioi 0) volume := hm12_int.add hm3_int
  have hpt_le : ∀ s ∈ Ioi (0 : ℝ), ‖g lam m s • (U s u - U t u)‖ ≤ major s := by
    intro s hs
    have hs0 : 0 ≤ s := le_of_lt hs
    have hgs_nn : 0 ≤ g lam m s := hg_nn hlam_pos m hs0
    rw [norm_smul, Real.norm_of_nonneg hgs_nn]
    by_cases hclose : |s - t| < δ
    · have hnorm_lt : ‖U s u - U t u‖ ≤ ε / 2 := by
        have h1 := hδ (mem_Ici.mpr hs0) (by rwa [Real.dist_eq])
        rw [dist_eq_norm] at h1
        exact h1.le
      have hnn1 : 0 ≤ (Real.exp (ω * t) * ‖u‖ / δ ^ 2) * ((s - t) ^ 2 * g lam m s) :=
        mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) hgs_nn)
      have hnn2 :
          0 ≤ (Real.exp (2 * ω * t) * ‖u‖ / (δ / 2) ^ 2) * ((s - mμ) ^ 2 * g μ m s) :=
        mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (hg_nn hμ_pos m hs0))
      dsimp only [major]
      nlinarith [mul_le_mul_of_nonneg_left hnorm_lt hgs_nn]
    · push Not at hclose
      have hdiff_le :
          ‖U s u - U t u‖ ≤ (Real.exp (ω * s) + Real.exp (ω * t)) * ‖u‖ := by
        calc ‖U s u - U t u‖ ≤ ‖U s u‖ + ‖U t u‖ := norm_sub_le _ _
          _ ≤ Real.exp (ω * s) * ‖u‖ + Real.exp (ω * t) * ‖u‖ :=
              add_le_add (((U s).le_opNorm u).trans
                (mul_le_mul_of_nonneg_right (h_norm hs0) (norm_nonneg u)))
                (((U t).le_opNorm u).trans
                  (mul_le_mul_of_nonneg_right (h_norm ht.le) (norm_nonneg u)))
          _ = (Real.exp (ω * s) + Real.exp (ω * t)) * ‖u‖ := by ring
      have h1 : g lam m s * (Real.exp (ω * t) * ‖u‖) ≤
          (Real.exp (ω * t) * ‖u‖ / δ ^ 2) * ((s - t) ^ 2 * g lam m s) := by
        have hsq : 1 ≤ (s - t) ^ 2 / δ ^ 2 := by
          rw [one_le_div (sq_pos_of_pos hδ_pos)]
          have h := pow_le_pow_left₀ hδ_pos.le hclose 2
          rwa [sq_abs] at h
        calc g lam m s * (Real.exp (ω * t) * ‖u‖)
            = 1 * (g lam m s * (Real.exp (ω * t) * ‖u‖)) := (one_mul _).symm
          _ ≤ ((s - t) ^ 2 / δ ^ 2) * (g lam m s * (Real.exp (ω * t) * ‖u‖)) :=
              mul_le_mul_of_nonneg_right hsq (mul_nonneg hgs_nn (by positivity))
          _ = (Real.exp (ω * t) * ‖u‖ / δ ^ 2) * ((s - t) ^ 2 * g lam m s) := by ring
      have h2 : g lam m s * (Real.exp (ω * s) * ‖u‖) ≤
          (Real.exp (2 * ω * t) * ‖u‖ / (δ / 2) ^ 2) * ((s - mμ) ^ 2 * g μ m s) := by
        have hshift_eq : g lam m s * Real.exp (ω * s) = (lam / μ) ^ (m + 1) * g μ m s := by
          have hexp : Real.exp (-lam * s) * Real.exp (ω * s) =
              Real.exp (-μ * s) := by
            rw [← Real.exp_add]; congr 1; dsimp only [μ]; ring
          have hμ_ne : μ ^ (m + 1) ≠ 0 := pow_ne_zero _ hμ_pos.ne'
          calc g lam m s * Real.exp (ω * s)
              = lam ^ (m + 1) / (m.factorial : ℝ) *
                  (s ^ m * (Real.exp (-lam * s) * Real.exp (ω * s))) := by
                dsimp only [g]; ring
            _ = lam ^ (m + 1) / (m.factorial : ℝ) * (s ^ m * Real.exp (-μ * s)) := by
                rw [hexp]
            _ = (lam / μ) ^ (m + 1) * g μ m s := by
                dsimp only [g]
                rw [div_pow lam μ]
                field_simp [hμ_ne]
        have hfar : δ / 2 ≤ |s - mμ| := by
          have htri : |s - t| ≤ |s - mμ| + |mμ - t| := by
            simpa only [sub_add_sub_cancel] using abs_add_le (s - mμ) (mμ - t)
          linarith
        have hsq2 : 1 ≤ (s - mμ) ^ 2 / (δ / 2) ^ 2 := by
          rw [one_le_div (sq_pos_of_pos (half_pos hδ_pos))]
          have h := pow_le_pow_left₀ (half_pos hδ_pos).le hfar 2
          rwa [sq_abs] at h
        calc g lam m s * (Real.exp (ω * s) * ‖u‖)
            = (lam / μ) ^ (m + 1) * g μ m s * ‖u‖ := by rw [← mul_assoc, hshift_eq]
          _ ≤ Real.exp (2 * ω * t) * g μ m s * ‖u‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hratio_pow (hg_nn hμ_pos m hs0)) (norm_nonneg u)
          _ = 1 * (Real.exp (2 * ω * t) * ‖u‖ * g μ m s) := by ring
          _ ≤ ((s - mμ) ^ 2 / (δ / 2) ^ 2) * (Real.exp (2 * ω * t) * ‖u‖ * g μ m s) :=
              mul_le_mul_of_nonneg_right hsq2
                (mul_nonneg (by positivity) (hg_nn hμ_pos m hs0))
          _ = (Real.exp (2 * ω * t) * ‖u‖ / (δ / 2) ^ 2) *
                ((s - mμ) ^ 2 * g μ m s) := by ring
      have hnn0 : 0 ≤ (ε / 2) * g lam m s := mul_nonneg (half_pos hε).le hgs_nn
      dsimp only [major]
      calc g lam m s * ‖U s u - U t u‖
          ≤ g lam m s * ((Real.exp (ω * s) + Real.exp (ω * t)) * ‖u‖) :=
            mul_le_mul_of_nonneg_left hdiff_le hgs_nn
        _ = g lam m s * (Real.exp (ω * t) * ‖u‖) +
              g lam m s * (Real.exp (ω * s) * ‖u‖) := by ring
        _ ≤ (ε / 2) * g lam m s +
              (Real.exp (ω * t) * ‖u‖ / δ ^ 2) * ((s - t) ^ 2 * g lam m s) +
              (Real.exp (2 * ω * t) * ‖u‖ / (δ / 2) ^ 2) *
                ((s - mμ) ^ 2 * g μ m s) := by linarith
  have hint_major :
      ∫ s in Ioi (0 : ℝ), major s ≤ ε / 2 + Ctail / ((k : ℝ) + (N₀ : ℝ)) := by
    have ht_eq : t = ((m : ℝ) + 1) / lam := by
      rw [hm_real]; dsimp only [lam]; field_simp [ht.ne', hlam_pos.ne']
    have hvar1 :
        ∫ s in Ioi (0 : ℝ), (s - t) ^ 2 * g lam m s = t ^ 2 / ((k : ℝ) + (N₀ : ℝ)) := by
      conv_lhs => rw [ht_eq]
      rw [hg_var hlam_pos m, hm_real]
      dsimp only [lam]
      have hkN : (0 : ℝ) < (k : ℝ) + (N₀ : ℝ) := by positivity
      field_simp [ht.ne', hkN.ne']
    have hvar2 : ∫ s in Ioi (0 : ℝ), (s - mμ) ^ 2 * g μ m s ≤
        4 * t ^ 2 / ((k : ℝ) + (N₀ : ℝ)) := by
      dsimp only [mμ]
      rw [hg_var hμ_pos m, hm_real]
      have hμ_sq : lam ^ 2 / 4 ≤ μ ^ 2 := by nlinarith [hμ_ge, hlam_pos]
      have hkN : (0 : ℝ) < (k : ℝ) + (N₀ : ℝ) := by positivity
      calc ((k : ℝ) + (N₀ : ℝ)) / μ ^ 2
          ≤ ((k : ℝ) + (N₀ : ℝ)) / (lam ^ 2 / 4) :=
            div_le_div_of_nonneg_left hkN.le (by positivity) hμ_sq
        _ = 4 * t ^ 2 / ((k : ℝ) + (N₀ : ℝ)) := by
            dsimp only [lam]; field_simp [ht.ne', hkN.ne']
    have hsplit_int : ∫ s in Ioi (0 : ℝ), major s =
        (ε / 2) * (∫ s in Ioi (0 : ℝ), g lam m s) +
          (Real.exp (ω * t) * ‖u‖ / δ ^ 2) *
            (∫ s in Ioi (0 : ℝ), (s - t) ^ 2 * g lam m s) +
          (Real.exp (2 * ω * t) * ‖u‖ / (δ / 2) ^ 2) *
            (∫ s in Ioi (0 : ℝ), (s - mμ) ^ 2 * g μ m s) := by
      dsimp only [major]
      rw [integral_add hm12_int hm3_int, integral_add hm1_int hm2_int,
        integral_const_mul (ε / 2),
        integral_const_mul (Real.exp (ω * t) * ‖u‖ / δ ^ 2),
        integral_const_mul (Real.exp (2 * ω * t) * ‖u‖ / (δ / 2) ^ 2)]
    rw [hsplit_int, hg_mass hlam_pos m, mul_one, hvar1]
    have hterm2 := mul_le_mul_of_nonneg_left hvar2
      (show 0 ≤ Real.exp (2 * ω * t) * ‖u‖ / (δ / 2) ^ 2 by positivity)
    have hkN_pos : (0 : ℝ) < (k : ℝ) + (N₀ : ℝ) := by positivity
    have hcomb :
        (Real.exp (ω * t) * ‖u‖ / δ ^ 2) * (t ^ 2 / ((k : ℝ) + (N₀ : ℝ))) +
          (Real.exp (2 * ω * t) * ‖u‖ / (δ / 2) ^ 2) *
            (4 * t ^ 2 / ((k : ℝ) + (N₀ : ℝ))) ≤
          Ctail / ((k : ℝ) + (N₀ : ℝ)) := by
      dsimp only [Ctail]
      have hlhs :
          (Real.exp (ω * t) * ‖u‖ / δ ^ 2) * (t ^ 2 / ((k : ℝ) + (N₀ : ℝ))) +
            (Real.exp (2 * ω * t) * ‖u‖ / (δ / 2) ^ 2) *
              (4 * t ^ 2 / ((k : ℝ) + (N₀ : ℝ))) =
          ((Real.exp (ω * t) + 16 * Real.exp (2 * ω * t)) * ‖u‖ * (t ^ 2 / δ ^ 2)) /
            ((k : ℝ) + (N₀ : ℝ)) := by
        field_simp [hδ_pos.ne', hkN_pos.ne']; ring
      rw [hlhs]
      refine div_le_div_of_nonneg_right ?_ hkN_pos.le
      have hcoeff : Real.exp (ω * t) + 16 * Real.exp (2 * ω * t) ≤
          16 * (Real.exp (2 * ω * t) + Real.exp (ω * t)) := by
        linarith [Real.exp_pos (ω * t)]
      have hfactor : 0 ≤ ‖u‖ * (t ^ 2 / δ ^ 2) := by positivity
      calc (Real.exp (ω * t) + 16 * Real.exp (2 * ω * t)) * ‖u‖ * (t ^ 2 / δ ^ 2)
          = (Real.exp (ω * t) + 16 * Real.exp (2 * ω * t)) *
              (‖u‖ * (t ^ 2 / δ ^ 2)) := by ring
        _ ≤ 16 * (Real.exp (2 * ω * t) + Real.exp (ω * t)) *
              (‖u‖ * (t ^ 2 / δ ^ 2)) :=
            mul_le_mul_of_nonneg_right hcoeff hfactor
        _ ≤ 4 * (Real.exp (2 * ω * t) + Real.exp (ω * t)) * ‖u‖ *
              (4 * t ^ 2 / δ ^ 2) + 1 := by
            have h16 : 16 * (Real.exp (2 * ω * t) + Real.exp (ω * t)) *
                (‖u‖ * (t ^ 2 / δ ^ 2)) =
                4 * (Real.exp (2 * ω * t) + Real.exp (ω * t)) * ‖u‖ *
                  (4 * t ^ 2 / δ ^ 2) := by ring
            linarith
    linarith
  have hkN_large : 4 * Ctail / ε < (k : ℝ) + (N₀ : ℝ) := by
    have h1 : (Nat.ceil (4 * Ctail / ε) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (le_max_left _ _).trans (Nat.le_succ _ |>.trans hk)
    have h2 : (1 : ℝ) ≤ (N₀ : ℝ) := Nat.one_le_cast.mpr hN₀_pos
    linarith [Nat.le_ceil (4 * Ctail / ε)]
  have htail_lt : Ctail / ((k : ℝ) + (N₀ : ℝ)) < ε / 2 := by
    have hkN_pos : (0 : ℝ) < (k : ℝ) + (N₀ : ℝ) := by positivity
    rw [div_lt_iff₀ hkN_pos]
    have h1 := (div_lt_iff₀ hε).mp hkN_large
    linarith
  rw [dist_eq_norm, hdiff_eq]
  calc ‖∫ s in Ioi (0 : ℝ), g lam m s • (U s u - U t u)‖
      ≤ ∫ s in Ioi (0 : ℝ), ‖g lam m s • (U s u - U t u)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ s in Ioi (0 : ℝ), major s :=
        setIntegral_mono_on hdiff_int.norm hmajor_int measurableSet_Ioi hpt_le
    _ ≤ ε / 2 + Ctail / ((k : ℝ) + (N₀ : ℝ)) := hint_major
    _ < ε := by linarith

end PostWidder

end ProbabilityTheory
