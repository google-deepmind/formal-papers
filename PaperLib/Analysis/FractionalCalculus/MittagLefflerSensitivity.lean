module

public import PaperLib.Analysis.SpecialFunctions.MittagLefflerBounds
public import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
public import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Mittag-Leffler Small-Time Remainder and Uniform Negative-Axis Parameter Sensitivity

Develops quantitative small-argument Taylor remainder bounds and uniform negative-axis Lipschitz
continuity estimates in all parameters $(\alpha, \beta, \chi)$ for the one- and two-parameter real
Mittag-Leffler functions $E_{\alpha, \beta}$ and $E_\alpha = E_{\alpha, 1}$, built directly on
`PaperLib.Analysis.SpecialFunctions.MittagLefflerBounds`, `MittagLefflerDecay`, and
`MittagLefflerSectorial`:

1. **Quadratic small-time remainder**: exact algebraic factorization
   $E_\alpha(x) - 1 - \frac{x}{\Gamma(1 + \alpha)} = x^2 E_{\alpha, 2\alpha + 1}(x)$ and
   negative-axis error bound $\lvert E_\alpha(-\xi) - 1 + \xi / \Gamma(1 + \alpha) \rvert \le
   \xi^2 / \Gamma(2\alpha + 1)$ for $0 < \alpha \le 1$ and $\xi \ge 0$.
2. **Uniform second-parameter Lipschitz continuity**: for $0 < \alpha < 1$ and compact
   $[\beta_0, \beta_1] \subset (\alpha, \infty)$, there exists $C > 0$ such that
   $\lvert E_{\alpha, \beta}(-\xi) - E_\alpha(-\xi) \rvert \le C \lvert \beta - 1 \rvert$
   uniformly for all $\beta \in [\beta_0, \beta_1]$ and $\xi \ge 0$, proved via the Beta-integral
   representation `Real.mittagLeffler_eq_integral_beta`.
3. **Uniform first-parameter and radial-scaling Lipschitz continuity**: for compact
   $[\alpha_0, \alpha_1] \subset (0, 1)$, there exists $C > 0$ such that
   $\lvert E_\alpha(-\xi) - E_\beta(-\xi) \rvert \le C \lvert \alpha - \beta \rvert$ uniformly
   for all $\alpha, \beta \in [\alpha_0, \alpha_1]$ and $\xi \ge 0$ (via log-power substitution in
   Pollard's branch-cut integral `Real.mittagLefflerOne_neg_eq_branchCutIntegral`), together with
   the radial ratio estimate for $\lvert E_\alpha(-\chi_2) - E_\alpha(-\chi_1) \rvert$ and the
   combined uniform bound for $\lvert E_\alpha(A t^\alpha) - E_{\hat\alpha}(\hat A t^{\hat\alpha})
   \rvert$ over $t \ge 1$.
4. **Concrete witnesses and sharpness**: evaluation at $\alpha = 1$, $A = -1$ and sharpness showing
   failure of uniform difference bounds when $A > 0$.

## Main declarations

* `Real.mittagLefflerOne_sub_one_sub_div_eq`, `Real.abs_mittagLefflerOne_neg_sub_one_add_le`,
  `Real.abs_mittagLefflerOne_mul_rpow_sub_one_sub_le`: quadratic remainder bounds near zero.
* `Real.exists_abs_mittagLeffler_neg_sub_mittagLefflerOne_le`: uniform negative-axis Lipschitz
  continuity in $\beta$.
* `Real.exists_abs_mittagLefflerOne_neg_sub_le_alpha`, `Real.abs_mittagLefflerOne_neg_sub_of_le`,
  `Real.exists_abs_mittagLefflerOne_neg_mul_rpow_sub_le`: uniform negative-axis Lipschitz
  continuity in $\alpha$, radial difference bound, and combined time-uniform estimate on $[1,
  \infty)$.
* `Real.abs_mittagLefflerOne_one_neg_one_remainder_witness`,
  `Real.not_exists_uniform_mittagLefflerOne_pos_diff_bound`: concrete witness and positive-drift
  sharpness counterexample.

## References

* Pauliina Ilmonen, Milla Laurikkala, Enrica Pirozzi, Luigia Caputo, Lauri Viitasaari,
  *Parameter estimation in generalized fractional neuronal models*, arXiv:2606.09328 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Real

/-! ### Quadratic Small-Argument Remainder -/

/-- Exact two-step shift factorization
$E_\alpha(x) - 1 - \frac{x}{\Gamma(1 + \alpha)} = x^2 E_{\alpha, 2\alpha + 1}(x)$ for
$\alpha > 0$. -/
theorem mittagLefflerOne_sub_one_sub_div_eq {α : ℝ} (hα : 0 < α) (x : ℝ) :
    mittagLefflerOne α x - 1 - x / Real.Gamma (1 + α) =
      x ^ 2 * mittagLeffler α (2 * α + 1) x := by
  have h1 := mittagLeffler_sub_inv_Gamma hα 1 x
  have h2 := mittagLeffler_sub_inv_Gamma hα (α + 1) x
  rw [Real.Gamma_one, inv_one] at h1
  rw [show α + (α + 1) = 2 * α + 1 by ring] at h2
  rw [mittagLefflerOne_def, show 1 + α = α + 1 by ring]
  linear_combination h1 + x * h2

/-- Quadratic remainder bound on the negative half-line: for $0 < \alpha \le 1$ and $\xi \ge 0$,
$\lvert E_\alpha(-\xi) - 1 + \frac{\xi}{\Gamma(1 + \alpha)} \rvert \le
\frac{\xi^2}{\Gamma(2\alpha + 1)}$. -/
theorem abs_mittagLefflerOne_neg_sub_one_add_le {α ξ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hξ : 0 ≤ ξ) :
    |mittagLefflerOne α (-ξ) - 1 + ξ / Real.Gamma (1 + α)| ≤
      ξ ^ 2 / Real.Gamma (2 * α + 1) := by
  have hfac := mittagLefflerOne_sub_one_sub_div_eq hα0 (-ξ)
  have hml_pos : 0 < mittagLeffler α (2 * α + 1) (-ξ) :=
    mittagLeffler_neg_pos hα0 hα1 (by linarith) hξ
  have hml_le : mittagLeffler α (2 * α + 1) (-ξ) ≤ (Real.Gamma (2 * α + 1))⁻¹ :=
    mittagLeffler_neg_le_inv_Gamma hα0 hα1 (by linarith) hξ
  have heq : mittagLefflerOne α (-ξ) - 1 + ξ / Real.Gamma (1 + α) =
      ξ ^ 2 * mittagLeffler α (2 * α + 1) (-ξ) := by
    rw [neg_div, sub_neg_eq_add] at hfac
    simpa [neg_sq] using hfac
  rw [heq, abs_of_nonneg (mul_nonneg (sq_nonneg ξ) hml_pos.le), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hml_le (sq_nonneg ξ)

/-- Time-power quadratic remainder bound: for $0 < \alpha \le 1$, $A \le 0$, and $t \ge 0$,
$\lvert E_\alpha(A t^\alpha) - 1 - \frac{A t^\alpha}{\Gamma(1 + \alpha)} \rvert \le
\frac{A^2}{\Gamma(2\alpha + 1)} t^{2\alpha}$. -/
theorem abs_mittagLefflerOne_mul_rpow_sub_one_sub_le {α A t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hA : A ≤ 0) (ht : 0 ≤ t) :
    |mittagLefflerOne α (A * t ^ α) - 1 - A * t ^ α / Real.Gamma (1 + α)| ≤
      (A ^ 2 / Real.Gamma (2 * α + 1)) * t ^ (2 * α) := by
  set ξ : ℝ := (-A) * t ^ α
  have hξ : 0 ≤ ξ := mul_nonneg (neg_nonneg.mpr hA) (Real.rpow_nonneg ht α)
  have hbd := abs_mittagLefflerOne_neg_sub_one_add_le hα0 hα1 hξ
  have h2α : (t ^ α) ^ 2 = t ^ (2 * α) := by
    rw [← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht]; congr 1; ring
  have hLHS : mittagLefflerOne α (A * t ^ α) - 1 - A * t ^ α / Real.Gamma (1 + α) =
      mittagLefflerOne α (-ξ) - 1 + ξ / Real.Gamma (1 + α) := by
    dsimp only [ξ]; ring_nf
  have hRHS : ξ ^ 2 / Real.Gamma (2 * α + 1) = (A ^ 2 / Real.Gamma (2 * α + 1)) * t ^ (2 * α) := by
    dsimp only [ξ]; rw [mul_pow, neg_sq, h2α]; ring
  rwa [hLHS, ← hRHS]

/-! ### Uniform Negative-Axis Lipschitz Continuity in $\beta$ -/

private lemma betaWeight_deriv {s γ : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hγ : 0 < γ) :
    HasDerivAt (fun x : ℝ ↦ (1 - s) ^ (x - 1) / Real.Gamma x)
      ((1 - s) ^ (γ - 1) * Real.log (1 - s) / Real.Gamma γ -
        (1 - s) ^ (γ - 1) * deriv Real.Gamma γ / Real.Gamma γ ^ 2) γ := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hG : Real.Gamma γ ≠ 0 := (Real.Gamma_pos_of_pos hγ).ne'
  have hp : HasDerivAt (fun x : ℝ ↦ (1 - s) ^ (x - 1))
      ((1 - s) ^ (γ - 1) * Real.log (1 - s)) γ := by
    have hsub : HasDerivAt (fun x : ℝ ↦ x - 1) 1 γ := (hasDerivAt_id γ).sub_const 1
    exact ((hasDerivAt_const γ (1 - s)).rpow hsub h1s).congr_deriv (by simp)
  have hg : HasDerivAt Real.Gamma (deriv Real.Gamma γ) γ :=
    (Real.differentiableAt_Gamma fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).hasDerivAt
  convert hp.div hg hG using 1
  field_simp [hG]

private lemma neg_log_le_div_mul_rpow_neg {u δ : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hδ : 0 < δ) :
    -Real.log u ≤ δ⁻¹ * u ^ (-δ) := by
  have hpow : 0 < u ^ (-δ) := Real.rpow_pos_of_pos hu0 (-δ)
  have hlog := Real.log_le_sub_one_of_pos hpow
  rw [Real.log_rpow hu0] at hlog
  have hmul := mul_le_mul_of_nonneg_left (by linarith : (-δ) * Real.log u ≤ u ^ (-δ))
    (inv_nonneg.mpr hδ.le)
  have hcancel : δ⁻¹ * (-δ * Real.log u) = -Real.log u := by
    field_simp [hδ.ne']
  rwa [hcancel] at hmul

/-- Uniform negative-axis Lipschitz continuity of $E_{\alpha, \beta}(-\xi)$ in $\beta$ near $1$:
for $0 < \alpha < 1$, $\alpha < \beta_0$, and $\beta_1 \in \mathbb{R}$, there exists $C > 0$ such
that $\lvert E_{\alpha, \beta}(-\xi) - E_\alpha(-\xi) \rvert \le C \lvert \beta - 1 \rvert$
for all $\beta \in [\beta_0, \beta_1]$ and all $\xi \ge 0$. -/
theorem exists_abs_mittagLeffler_neg_sub_mittagLefflerOne_le {α β₀ β₁ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ₀ : α < β₀) :
    ∃ C > 0, ∀ β ∈ Icc β₀ β₁, ∀ ξ : ℝ, 0 ≤ ξ →
      |mittagLeffler α β (-ξ) - mittagLefflerOne α (-ξ)| ≤ C * |β - 1| := by
  set c : ℝ := min (β₀ - α) (1 - α)
  set d : ℝ := max (β₁ - α) (1 - α)
  have hc : 0 < c := lt_min (sub_pos.mpr hβ₀) (sub_pos.mpr hα1)
  have hcd : c ≤ d := le_trans (min_le_right _ _) (le_max_right _ _)
  have hcd_mem : Icc c d ⊆ Ioi 0 := fun _ hx ↦ lt_of_lt_of_le hc hx.1
  have hcont_invG : ContinuousOn (fun x : ℝ ↦ (Real.Gamma x)⁻¹) (Icc c d) :=
    fun x hx ↦ ((Real.differentiableAt_Gamma fun m h ↦ by
      have hx0 : 0 < x := hcd_mem hx; linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.inv₀
      (Real.Gamma_pos_of_pos (hcd_mem hx)).ne').continuousWithinAt
  have hcont_derivG : ContinuousOn (fun x : ℝ ↦ deriv Real.Gamma x / Real.Gamma x ^ 2)
      (Icc c d) := by
    have hdG : ContinuousOn (deriv Real.Gamma) (Ioi 0) := by
      have hopen_re : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have hdiff_c : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := fun z hz ↦
        (Complex.differentiableAt_Gamma z fun m hm ↦ by
          have hzre : 0 < z.re := hz
          have hmre := congrArg Complex.re hm
          rw [Complex.neg_re, Complex.natCast_re] at hmre
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          linarith).differentiableWithinAt
      have hcont_dc : ContinuousOn (deriv Complex.Gamma) {z : ℂ | 0 < z.re} :=
        (hdiff_c.analyticOnNhd hopen_re).deriv.continuousOn
      have hderiv_eq : ∀ x ∈ Ioi (0 : ℝ),
          deriv Real.Gamma x = (deriv Complex.Gamma (x : ℂ)).re := fun x hx ↦ by
        have hx_pos : 0 < x := mem_Ioi.mp hx
        have hc := (Complex.differentiableAt_Gamma (x : ℂ) fun m hm ↦ by
          have hmre := congrArg Complex.re hm
          rw [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hmre
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          linarith).hasDerivAt
        have hr : HasDerivAt (fun t : ℝ ↦ (Complex.Gamma (t : ℂ)).re)
            (Complex.re (deriv Complex.Gamma (x : ℂ))) x := by
          rw [← hc.deriv]
          exact hc.real_of_complex
        have hr' : HasDerivAt Real.Gamma (Complex.re (deriv Complex.Gamma (x : ℂ))) x :=
          hr.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
            dsimp only
            rw [Complex.Gamma_ofReal, Complex.ofReal_re])
        exact hr'.deriv
      have hcont_re : ContinuousOn (fun x : ℝ ↦ (deriv Complex.Gamma (x : ℂ)).re) (Ioi 0) :=
        Complex.continuous_re.comp_continuousOn
          (hcont_dc.comp Complex.continuous_ofReal.continuousOn fun x hx ↦ hx)
      exact hcont_re.congr fun x hx ↦ hderiv_eq x hx
    exact (hdG.mono hcd_mem).div ((Real.differentiableOn_Gamma_Ioi.continuousOn.mono hcd_mem).pow 2)
      fun x hx ↦ pow_ne_zero 2 (Real.Gamma_pos_of_pos (hcd_mem hx)).ne'
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_invG
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_derivG
  set M₁' : ℝ := max M₁ 0
  set M₂' : ℝ := max M₂ 0
  let K : ℝ → ℝ := fun s ↦
    (M₁' * (2 / c) * (1 - s) ^ (c / 2 - 1) + M₂' * (1 - s) ^ (c - 1)) * s ^ (α - 1)
  have hK1 : IntegrableOn (fun s : ℝ ↦ (1 - s) ^ (c / 2 - 1) * s ^ (α - 1)) (Ioo 0 1) := by
    refine (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hα0, half_pos hc⟩).congr_fun
      (fun _ _ ↦ mul_comm _ _) measurableSet_Ioo
  have hK2 : IntegrableOn (fun s : ℝ ↦ (1 - s) ^ (c - 1) * s ^ (α - 1)) (Ioo 0 1) := by
    refine (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hα0, hc⟩).congr_fun
      (fun _ _ ↦ mul_comm _ _) measurableSet_Ioo
  have hK_int : IntegrableOn K (Ioo 0 1) := by
    have hsum : IntegrableOn (fun s : ℝ ↦ M₁' * (2 / c) * ((1 - s) ^ (c / 2 - 1) * s ^ (α - 1)) +
        M₂' * ((1 - s) ^ (c - 1) * s ^ (α - 1))) (Ioo 0 1) :=
      (hK1.const_mul (M₁' * (2 / c))).add (hK2.const_mul M₂')
    refine hsum.congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
    dsimp only [K]; ring
  set I_K : ℝ := ∫ s in Ioo (0 : ℝ) 1, K s
  refine ⟨max I_K 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun β hβ ξ hξ ↦ ?_⟩
  have hαβ : α < β := lt_of_lt_of_le hβ₀ hβ.1
  have hβ_int := mittagLeffler_eq_integral_beta hα0 hαβ (-ξ)
  have h1_int := mittagLeffler_eq_integral_beta hα0 hα1 (-ξ)
  have hcongr_int : ∀ {b : ℝ}, α < b →
      (∫ s in (0 : ℝ)..1, (1 - s) ^ (b - α - 1) * s ^ (α - 1) *
        mittagLeffler α α (-ξ * s ^ α)) =
      ∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (b - α - 1) * s ^ (α - 1) *
        mittagLeffler α α (-ξ * s ^ α) := fun {_} _ ↦ by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Ioc_eq_integral_Ioo]
  have hint_prod : ∀ {b : ℝ}, α < b →
      IntegrableOn (fun s : ℝ ↦ ((1 - s) ^ (b - α - 1) / Real.Gamma (b - α)) *
        (s ^ (α - 1) * mittagLeffler α α (-ξ * s ^ α))) (Ioo 0 1) := fun {b} hab ↦ by
    have hbase : IntegrableOn (fun s : ℝ ↦ s ^ (α - 1) * (1 - s) ^ (b - α - 1)) (Ioo 0 1) :=
      TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hα0, sub_pos.mpr hab⟩
    have hcont : ContinuousOn (fun s : ℝ ↦ mittagLeffler α α (-ξ * s ^ α)) (Icc 0 1) :=
      (contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
        (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα0.le))
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ ((1 - s) ^ (b - α - 1) / Real.Gamma (b - α)) *
        (s ^ (α - 1) * mittagLeffler α α (-ξ * s ^ α))) (volume.restrict (Ioo 0 1)) :=
      ((((ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun s hs ↦ Or.inl (sub_ne_zero.mpr (mem_Ioo.mp hs).2.ne')).div_const _).mul
        ((ContinuousOn.rpow_const continuousOn_id
          fun s hs ↦ Or.inl (mem_Ioo.mp hs).1.ne').mul
          (hcont.mono Ioo_subset_Icc_self)))).aestronglyMeasurable measurableSet_Ioo
    refine (hbase.const_mul (max M 0 / Real.Gamma (b - α))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    have hG : 0 < Real.Gamma (b - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hab)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos h1s _),
      abs_of_pos hG, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs.1 _)]
    have hM_le : |mittagLeffler α α (-ξ * s ^ α)| ≤ max M 0 :=
      (hM s (Ioo_subset_Icc_self hs)).trans (le_max_left _ _)
    calc (1 - s) ^ (b - α - 1) / Real.Gamma (b - α) *
          (s ^ (α - 1) * |mittagLeffler α α (-ξ * s ^ α)|)
        ≤ (1 - s) ^ (b - α - 1) / Real.Gamma (b - α) * (s ^ (α - 1) * max M 0) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hM_le (Real.rpow_pos_of_pos hs.1 _).le)
            (div_nonneg (Real.rpow_pos_of_pos h1s _).le hG.le)
      _ = max M 0 / Real.Gamma (b - α) * (s ^ (α - 1) * (1 - s) ^ (b - α - 1)) := by ring
  rw [mittagLefflerOne_def, hβ_int, h1_int, hcongr_int hαβ, hcongr_int hα1,
    ← integral_const_mul, ← integral_const_mul]
  have heq_sub : (∫ s in Ioo (0 : ℝ) 1, (Real.Gamma (β - α))⁻¹ *
        ((1 - s) ^ (β - α - 1) * s ^ (α - 1) * mittagLeffler α α (-ξ * s ^ α))) -
      (∫ s in Ioo (0 : ℝ) 1, (Real.Gamma (1 - α))⁻¹ *
        ((1 - s) ^ (1 - α - 1) * s ^ (α - 1) * mittagLeffler α α (-ξ * s ^ α))) =
      ∫ s in Ioo (0 : ℝ) 1, ((1 - s) ^ (β - α - 1) / Real.Gamma (β - α) -
          (1 - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) *
        (s ^ (α - 1) * mittagLeffler α α (-ξ * s ^ α)) := by
    have hA : IntegrableOn (fun s : ℝ ↦ (Real.Gamma (β - α))⁻¹ *
        ((1 - s) ^ (β - α - 1) * s ^ (α - 1) * mittagLeffler α α (-ξ * s ^ α))) (Ioo 0 1) :=
      (hint_prod hαβ).congr_fun (fun s _ ↦ by ring) measurableSet_Ioo
    have hB : IntegrableOn (fun s : ℝ ↦ (Real.Gamma (1 - α))⁻¹ *
        ((1 - s) ^ (1 - α - 1) * s ^ (α - 1) * mittagLeffler α α (-ξ * s ^ α))) (Ioo 0 1) :=
      (hint_prod hα1).congr_fun (fun s _ ↦ by ring) measurableSet_Ioo
    rw [← integral_sub hA hB]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_; ring
  rw [heq_sub]
  have hpoint : ∀ s ∈ Ioo (0 : ℝ) 1,
      ‖((1 - s) ^ (β - α - 1) / Real.Gamma (β - α) -
          (1 - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) *
        (s ^ (α - 1) * mittagLeffler α α (-ξ * s ^ α))‖ ≤ |β - 1| * K s := fun s hs ↦ by
    set γ₀ : ℝ := 1 - α
    set γ₁ : ℝ := β - α
    set a₀ : ℝ := min γ₀ γ₁
    set b₀ : ℝ := max γ₀ γ₁
    have hγ₀_mem : γ₀ ∈ Icc c d := ⟨min_le_right _ _, le_max_right _ _⟩
    have hγ₁_mem : γ₁ ∈ Icc c d :=
      ⟨(min_le_left _ _).trans (sub_le_sub_right hβ.1 α),
       (sub_le_sub_right hβ.2 α).trans (le_max_left _ _)⟩
    have ha₀_mem : a₀ ∈ Icc c d :=
      ⟨le_min hγ₀_mem.1 hγ₁_mem.1, (min_le_left _ _).trans hγ₀_mem.2⟩
    have hb₀_mem : b₀ ∈ Icc c d :=
      ⟨hγ₀_mem.1.trans (le_max_left _ _), max_le hγ₀_mem.2 hγ₁_mem.2⟩
    have hsub_seg : Icc a₀ b₀ ⊆ Icc c d := Icc_subset_Icc ha₀_mem.1 hb₀_mem.2
    have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
    have h1s_lt : 1 - s < 1 := by linarith [hs.1]
    have h_mvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (f := fun x : ℝ ↦ (1 - s) ^ (x - 1) / Real.Gamma x) (s := Icc a₀ b₀)
      (fun x hx ↦ (betaWeight_deriv hs (hcd_mem (hsub_seg hx))).differentiableAt)
      (fun x hx ↦ by
        have hx_cd := hsub_seg hx
        have hpow_le : (1 - s) ^ (x - 1) ≤ (1 - s) ^ (c - 1) :=
          Real.rpow_le_rpow_of_exponent_ge h1s_pos h1s_lt.le (by linarith [hx_cd.1])
        have hlog_le : (1 - s) ^ (x - 1) * (-Real.log (1 - s)) ≤
            (2 / c) * (1 - s) ^ (c / 2 - 1) := by
          have hl := neg_log_le_div_mul_rpow_neg h1s_pos h1s_lt (half_pos hc)
          have hl' : -Real.log (1 - s) ≤ (2 / c) * (1 - s) ^ (-(c / 2)) := by
            simpa only [one_div, inv_div] using hl
          calc (1 - s) ^ (x - 1) * (-Real.log (1 - s))
              ≤ (1 - s) ^ (c - 1) * ((2 / c) * (1 - s) ^ (-(c / 2))) :=
                mul_le_mul hpow_le hl' (neg_nonneg.mpr (Real.log_nonpos h1s_pos.le h1s_lt.le))
                  (Real.rpow_nonneg h1s_pos.le _)
            _ = (2 / c) * ((1 - s) ^ (c - 1) * (1 - s) ^ (-(c / 2))) := by ring
            _ = (2 / c) * (1 - s) ^ (c / 2 - 1) := by
                rw [← Real.rpow_add h1s_pos]; congr 2; ring
        have hm1 : |(Real.Gamma x)⁻¹| ≤ M₁' :=
          (show |(Real.Gamma x)⁻¹| ≤ M₁ from hM₁ x hx_cd).trans (le_max_left _ _)
        have hm2 : |deriv Real.Gamma x / Real.Gamma x ^ 2| ≤ M₂' :=
          (show |deriv Real.Gamma x / Real.Gamma x ^ 2| ≤ M₂ from hM₂ x hx_cd).trans
            (le_max_left _ _)
        rw [(betaWeight_deriv hs (hcd_mem hx_cd)).deriv, Real.norm_eq_abs]
        calc |(1 - s) ^ (x - 1) * Real.log (1 - s) / Real.Gamma x -
              (1 - s) ^ (x - 1) * deriv Real.Gamma x / Real.Gamma x ^ 2|
            ≤ |(1 - s) ^ (x - 1) * Real.log (1 - s) / Real.Gamma x| +
              |(1 - s) ^ (x - 1) * deriv Real.Gamma x / Real.Gamma x ^ 2| := abs_sub _ _
          _ = |(Real.Gamma x)⁻¹| * ((1 - s) ^ (x - 1) * (-Real.log (1 - s))) +
              |deriv Real.Gamma x / Real.Gamma x ^ 2| * (1 - s) ^ (x - 1) := by
                rw [div_eq_mul_inv, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg h1s_pos.le _),
                  show Real.log (1 - s) = -(-Real.log (1 - s)) by ring, abs_neg,
                  abs_of_nonneg (neg_nonneg.mpr (Real.log_nonpos h1s_pos.le h1s_lt.le)),
                  show (1 - s) ^ (x - 1) * deriv Real.Gamma x / Real.Gamma x ^ 2 =
                    (deriv Real.Gamma x / Real.Gamma x ^ 2) * (1 - s) ^ (x - 1) by ring,
                  abs_mul, abs_of_nonneg (Real.rpow_nonneg h1s_pos.le _)]
                ring
          _ ≤ M₁' * ((2 / c) * (1 - s) ^ (c / 2 - 1)) + M₂' * (1 - s) ^ (c - 1) :=
                add_le_add
                  (mul_le_mul hm1 hlog_le (mul_nonneg (Real.rpow_nonneg h1s_pos.le _)
                    (neg_nonneg.mpr (Real.log_nonpos h1s_pos.le h1s_lt.le))) (le_max_right _ _))
                  (mul_le_mul hm2 hpow_le (Real.rpow_nonneg h1s_pos.le _) (le_max_right _ _))
          _ = M₁' * (2 / c) * (1 - s) ^ (c / 2 - 1) + M₂' * (1 - s) ^ (c - 1) := by ring)
      (convex_Icc a₀ b₀) ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h_mvt
    have h_mvt' : |(1 - s) ^ (β - α - 1) / Real.Gamma (β - α) -
          (1 - s) ^ (1 - α - 1) / Real.Gamma (1 - α)| ≤
        (M₁' * (2 / c) * (1 - s) ^ (c / 2 - 1) + M₂' * (1 - s) ^ (c - 1)) * |β - 1| := by
      have hsub_eq : |γ₀ - γ₁| = |β - 1| := by
        rw [abs_sub_comm]; dsimp only [γ₁, γ₀]; ring_nf
      dsimp only [γ₀, γ₁] at h_mvt
      rw [hsub_eq, abs_sub_comm] at h_mvt
      exact h_mvt
    have hml_bd : |mittagLeffler α α (-ξ * s ^ α)| ≤ 1 := by
      rw [show -ξ * s ^ α = -(ξ * s ^ α) by ring]
      exact abs_mittagLeffler_self_neg_le_one hα0 hα1.le
        (mul_nonneg hξ (Real.rpow_nonneg hs.1.le _))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs.1 _)]
    have hmul_bd :
        (M₁' * (2 / c) * (1 - s) ^ (c / 2 - 1) + M₂' * (1 - s) ^ (c - 1)) * |β - 1| *
          (s ^ (α - 1) * |mittagLeffler α α (-ξ * s ^ α)|) ≤
        ((M₁' * (2 / c) * (1 - s) ^ (c / 2 - 1) + M₂' * (1 - s) ^ (c - 1)) * |β - 1|) *
          (s ^ (α - 1) * 1) := by
      have hsα_nn : 0 ≤ s ^ (α - 1) := Real.rpow_nonneg hs.1.le _
      have hcoef_nn : 0 ≤ M₁' * (2 / c) * (1 - s) ^ (c / 2 - 1) + M₂' * (1 - s) ^ (c - 1) := by
        have hm1_nn : 0 ≤ M₁' := le_max_right _ _
        have hm2_nn : 0 ≤ M₂' := le_max_right _ _
        positivity
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hml_bd hsα_nn)
        (mul_nonneg hcoef_nn (abs_nonneg _))
    calc |(1 - s) ^ (β - α - 1) / Real.Gamma (β - α) -
            (1 - s) ^ (1 - α - 1) / Real.Gamma (1 - α)| *
          (s ^ (α - 1) * |mittagLeffler α α (-ξ * s ^ α)|)
        ≤ ((M₁' * (2 / c) * (1 - s) ^ (c / 2 - 1) + M₂' * (1 - s) ^ (c - 1)) * |β - 1|) *
          (s ^ (α - 1) * |mittagLeffler α α (-ξ * s ^ α)|) :=
            mul_le_mul_of_nonneg_right h_mvt'
              (mul_nonneg (Real.rpow_nonneg hs.1.le _) (abs_nonneg _))
      _ ≤ ((M₁' * (2 / c) * (1 - s) ^ (c / 2 - 1) + M₂' * (1 - s) ^ (c - 1)) * |β - 1|) *
          (s ^ (α - 1) * 1) := hmul_bd
      _ = |β - 1| * K s := by dsimp only [K]; ring
  calc ‖∫ s in Ioo (0 : ℝ) 1, ((1 - s) ^ (β - α - 1) / Real.Gamma (β - α) -
          (1 - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) *
        (s ^ (α - 1) * mittagLeffler α α (-ξ * s ^ α))‖
      ≤ ∫ s in Ioo (0 : ℝ) 1, |β - 1| * K s :=
        norm_integral_le_of_norm_le (hK_int.const_mul |β - 1|)
          ((ae_restrict_mem measurableSet_Ioo).mono hpoint)
    _ = |β - 1| * I_K := integral_const_mul _ _
    _ ≤ max I_K 1 * |β - 1| := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)

/-! ### Uniform Negative-Axis Lipschitz Continuity in $\alpha$ and Radial Scaling -/

private lemma abs_mul_log_mul_exp_neg_le_one {z : ℝ} (hz : 0 < z) :
    |z * Real.log z * Real.exp (-z)| ≤ 1 := by
  rw [abs_mul, abs_mul, abs_of_pos hz, abs_of_pos (Real.exp_pos (-z))]
  rcases le_or_gt z 1 with hz1 | hz1
  · have hlog : |Real.log z| = -Real.log z := abs_of_nonpos (Real.log_nonpos hz.le hz1)
    rw [hlog]
    set y : ℝ := -Real.log z
    have hze : z = Real.exp (-y) := by dsimp [y]; rw [neg_neg, Real.exp_log hz]
    have hexp_le : y ≤ Real.exp (y - 1) := by linarith [Real.add_one_le_exp (y - 1)]
    have hyey : y * Real.exp (-y) ≤ Real.exp (-1) := by
      calc y * Real.exp (-y) ≤ Real.exp (y - 1) * Real.exp (-y) :=
            mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos (-y)).le
        _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
    have he1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    calc z * (-Real.log z) * Real.exp (-z) = (y * Real.exp (-y)) * Real.exp (-z) := by
          rw [← hze]; ring
      _ ≤ Real.exp (-1) * 1 := mul_le_mul hyey (Real.exp_le_one_iff.mpr (by linarith))
          (Real.exp_pos _).le (by positivity)
      _ ≤ 1 := by linarith
  · have hlog : |Real.log z| = Real.log z := abs_of_nonneg (Real.log_nonneg hz1.le)
    rw [hlog]
    have hlog_le : Real.log z ≤ z := by linarith [Real.log_le_sub_one_of_pos hz]
    have hhalf : z / 2 ≤ Real.exp (z / 2 - 1) := by linarith [Real.add_one_le_exp (z / 2 - 1)]
    have hz_sq : z ^ 2 * Real.exp (-z) ≤ 4 * Real.exp (-2) := by
      have hz2 : z ≤ 2 * Real.exp (z / 2 - 1) := by linarith
      have hsq : z ^ 2 ≤ 4 * (Real.exp (z / 2 - 1)) ^ 2 := by
        nlinarith [Real.exp_pos (z / 2 - 1)]
      calc z ^ 2 * Real.exp (-z) ≤ 4 * (Real.exp (z / 2 - 1)) ^ 2 * Real.exp (-z) :=
            mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-z)).le
        _ = 4 * Real.exp (-2) := by
            rw [sq, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    have he2 : 4 * Real.exp (-2) ≤ 1 := by
      have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (4 : ℝ) = 2 * 2 := by norm_num
          _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul h1 h1 zero_le_two (Real.exp_pos 1).le
          _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos 2)]; exact hexp2
    calc z * Real.log z * Real.exp (-z) ≤ z * z * Real.exp (-z) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le hz.le) (Real.exp_pos _).le
      _ = z ^ 2 * Real.exp (-z) := by ring
      _ ≤ 4 * Real.exp (-2) := hz_sq
      _ ≤ 1 := he2

private lemma mittagLefflerOne_neg_eq_inv_w_integral {μ χ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hχ : 0 < χ) :
    mittagLefflerOne μ (-χ) = (Real.sin (π * μ) / (π * μ)) *
      ∫ w in Ioi (0 : ℝ), Real.exp (-((χ * w) ^ (1 / μ))) /
        (w ^ 2 + 2 * w * Real.cos (π * μ) + 1) := by
  rw [mittagLefflerOne_neg_eq_branchCutIntegral hμ0 hμ1 hχ]
  let φ : ℝ → ℝ := fun w ↦ (χ * w) ^ (1 / μ)
  have hφ_deriv : ∀ w ∈ Ioi (0 : ℝ),
      HasDerivWithinAt φ (χ / μ * (χ * w) ^ (1 / μ - 1)) (Ioi 0) w := fun w hw ↦ by
    have hhw : χ * w ≠ 0 := (mul_pos hχ (mem_Ioi.mp hw)).ne'
    have hd : HasDerivAt (fun x : ℝ ↦ (χ * x) ^ (1 / μ))
        ((1 / μ) * (χ * w) ^ (1 / μ - 1) * χ) w :=
      (Real.hasDerivAt_rpow_const (p := 1 / μ) (Or.inl hhw)).comp w
        (by simpa using (hasDerivAt_id w).const_mul χ)
    exact (hd.congr_deriv (by ring)).hasDerivWithinAt
  have hφ_inj : InjOn φ (Ioi 0) := fun x hx y hy hxy ↦ by
    have h1 := congrArg (fun z : ℝ ↦ z ^ μ) hxy
    dsimp only [φ] at h1
    rw [← Real.rpow_mul (mul_pos hχ (mem_Ioi.mp hx)).le,
      ← Real.rpow_mul (mul_pos hχ (mem_Ioi.mp hy)).le, one_div_mul_cancel hμ0.ne',
      Real.rpow_one, Real.rpow_one] at h1
    exact mul_left_cancel₀ hχ.ne' h1
  have hφ_img : φ '' Ioi (0 : ℝ) = Ioi 0 := by
    ext u; constructor
    · rintro ⟨w, hw, rfl⟩; exact Real.rpow_pos_of_pos (mul_pos hχ (mem_Ioi.mp hw)) _
    · intro hu
      refine ⟨u ^ μ / χ, div_pos (Real.rpow_pos_of_pos (mem_Ioi.mp hu) _) hχ, ?_⟩
      dsimp only [φ]
      rw [mul_div_cancel₀ _ hχ.ne', ← Real.rpow_mul (mem_Ioi.mp hu).le,
        mul_one_div_cancel hμ0.ne', Real.rpow_one]
  let G : ℝ → ℝ := fun u ↦
    χ * u ^ (μ - 1) * Real.exp (-u) / (u ^ (2 * μ) + 2 * u ^ μ * χ * Real.cos (π * μ) + χ ^ 2)
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj G
  rw [hφ_img] at hcov
  rw [hcov, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
  have hw0 : 0 < w := mem_Ioi.mp hw
  have hχw : 0 < χ * w := mul_pos hχ hw0
  have hder_pos : 0 < χ / μ * (χ * w) ^ (1 / μ - 1) :=
    mul_pos (div_pos hχ hμ0) (Real.rpow_pos_of_pos hχw _)
  have hφμ : (φ w) ^ μ = χ * w := by
    dsimp only [φ]; rw [← Real.rpow_mul hχw.le, one_div_mul_cancel hμ0.ne', Real.rpow_one]
  have hφ2μ : (φ w) ^ (2 * μ) = χ ^ 2 * w ^ 2 := by
    rw [show 2 * μ = μ * (2 : ℕ) by norm_num; ring, Real.rpow_mul (Real.rpow_nonneg hχw.le _),
      Real.rpow_natCast, hφμ, mul_pow]
  have hpow_prod : (φ w) ^ (μ - 1) * (χ * w) ^ (1 / μ - 1) = 1 := by
    dsimp only [φ]
    rw [← Real.rpow_mul hχw.le, ← Real.rpow_add hχw,
      show 1 / μ * (μ - 1) + (1 / μ - 1) = 0 by field_simp [hμ0.ne']; ring, Real.rpow_zero]
  dsimp only [G]
  rw [smul_eq_mul, abs_of_pos hder_pos, hφμ, hφ2μ]
  have hden_eq : χ ^ 2 * w ^ 2 + 2 * (χ * w) * χ * Real.cos (π * μ) + χ ^ 2 =
      χ ^ 2 * (w ^ 2 + 2 * w * Real.cos (π * μ) + 1) := by ring
  rw [hden_eq]
  have hχ2 : χ ^ 2 ≠ 0 := pow_ne_zero 2 hχ.ne'
  have hden2 : χ ^ 2 * (w ^ 2 + 2 * w * Real.cos (π * μ) + 1) ≠ 0 := by
    have hcos_pos : 0 < 1 + Real.cos (π * μ) := by
      have hlt : Real.cos π < Real.cos (π * μ) :=
        Real.strictAntiOn_cos ⟨by positivity, (mul_le_of_le_one_right Real.pi_pos.le hμ1.le)⟩
          ⟨Real.pi_pos.le, le_rfl⟩ (mul_lt_of_lt_one_right Real.pi_pos hμ1)
      rw [Real.cos_pi] at hlt; linarith
    have hsq : 0 ≤ (1 - Real.cos (π * μ)) / 2 * (w - 1) ^ 2 :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) zero_le_two) (sq_nonneg _)
    have hid : w ^ 2 + 2 * w * Real.cos (π * μ) + 1 =
        (1 + Real.cos (π * μ)) / 2 * (w + 1) ^ 2 + (1 - Real.cos (π * μ)) / 2 * (w - 1) ^ 2 := by
      ring
    have hpos_d : 0 < (1 + Real.cos (π * μ)) / 2 * (w + 1) ^ 2 := by positivity
    have hpos_den : 0 < w ^ 2 + 2 * w * Real.cos (π * μ) + 1 := by linarith
    exact mul_ne_zero (pow_ne_zero 2 hχ.ne') hpos_den.ne'
  calc (Real.sin (π * μ) / π) *
        ((χ / μ * (χ * w) ^ (1 / μ - 1)) *
          (χ * φ w ^ (μ - 1) * Real.exp (-φ w) / (χ ^ 2 * (w ^ 2 + 2 * w * Real.cos (π * μ) + 1))))
      = (Real.sin (π * μ) / (π * μ)) *
          ((φ w ^ (μ - 1) * (χ * w) ^ (1 / μ - 1)) *
            Real.exp (-φ w) / (w ^ 2 + 2 * w * Real.cos (π * μ) + 1)) := by
          field_simp [Real.pi_ne_zero, hμ0.ne', hχ.ne']
    _ = (Real.sin (π * μ) / (π * μ)) *
          (Real.exp (-((χ * w) ^ (1 / μ))) / (w ^ 2 + 2 * w * Real.cos (π * μ) + 1)) := by
        rw [hpow_prod, one_mul]

private lemma one_add_cos_pi_mul_pos {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    0 < 1 + Real.cos (π * μ) := by
  have hpi : 0 < π := Real.pi_pos
  have hlt : Real.cos π < Real.cos (π * μ) :=
    Real.strictAntiOn_cos ⟨mul_nonneg hpi.le hμ0, mul_le_of_le_one_right hpi.le hμ1.le⟩
      ⟨hpi.le, le_rfl⟩ (mul_lt_of_lt_one_right hpi hμ1)
  rw [Real.cos_pi] at hlt; linarith

private noncomputable def alphaLipConst (α₀ α₁ : ℝ) : ℝ :=
  let c₁ : ℝ := (1 + Real.cos (π * α₁)) / 2
  let B₁ : ℝ := (π * α₀ + 1) / (π * α₀ ^ 2)
  B₁ / c₁ + (2 * π / c₁ ^ 2 + 1 / (α₀ * c₁))

private lemma alphaLipConst_pos {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₀₁ : α₀ ≤ α₁) (hα₁ : α₁ < 1) :
    0 < alphaLipConst α₀ α₁ := by
  have hpi : 0 < π := Real.pi_pos
  have hc₁ : 0 < 1 + Real.cos (π * α₁) := one_add_cos_pi_mul_pos (hα₀.le.trans hα₀₁) hα₁
  have hc₁_div : 0 < (1 + Real.cos (π * α₁)) / 2 := half_pos hc₁
  have hB₁ : 0 < (π * α₀ + 1) / (π * α₀ ^ 2) :=
    div_pos (by linarith [mul_pos hpi hα₀]) (mul_pos hpi (sq_pos_of_pos hα₀))
  have hterm : 0 < 2 * π / ((1 + Real.cos (π * α₁)) / 2) ^ 2 +
      1 / (α₀ * ((1 + Real.cos (π * α₁)) / 2)) :=
    add_pos (div_pos (mul_pos zero_lt_two hpi) (sq_pos_of_pos hc₁_div))
      (div_pos one_pos (mul_pos hα₀ hc₁_div))
  exact add_pos (div_pos hB₁ hc₁_div) hterm

private lemma wIntegrand_deriv_bound {α₀ α₁ χ w : ℝ} (hα₀ : 0 < α₀) (hα₀₁ : α₀ ≤ α₁)
    (hα₁ : α₁ < 1) (hχ : 0 < χ) (hw : 0 < w) :
    ∀ μ ∈ Icc α₀ α₁, ∃ f' : ℝ,
      HasDerivAt (fun x : ℝ ↦ (Real.sin (π * x) / (π * x)) *
        (Real.exp (-((χ * w) ^ (1 / x))) / (w ^ 2 + 2 * w * Real.cos (π * x) + 1))) f' μ ∧
      |f'| ≤ alphaLipConst α₀ α₁ / (w + 1) ^ 2 := by
  have hpi : 0 < π := Real.pi_pos
  have hc₁ : 0 < 1 + Real.cos (π * α₁) := one_add_cos_pi_mul_pos (hα₀.le.trans hα₀₁) hα₁
  set c₁ : ℝ := (1 + Real.cos (π * α₁)) / 2
  have hc₁_pos : 0 < c₁ := half_pos hc₁
  set B₁ : ℝ := (π * α₀ + 1) / (π * α₀ ^ 2)
  intro μ hμ
  have hμ0 : 0 < μ := lt_of_lt_of_le hα₀ hμ.1
  have hμ1 : μ < 1 := lt_of_le_of_lt hμ.2 hα₁
  have hχw : 0 < χ * w := mul_pos hχ hw
  have hcos_ge : Real.cos (π * α₁) ≤ Real.cos (π * μ) :=
    Real.antitoneOn_cos ⟨mul_nonneg hpi.le hμ0.le, mul_le_of_le_one_right hpi.le hμ1.le⟩
      ⟨mul_nonneg hpi.le (hα₀.le.trans hα₀₁), mul_le_of_le_one_right hpi.le hα₁.le⟩
      (mul_le_mul_of_nonneg_left hμ.2 hpi.le)
  have hden_ge : c₁ * (w + 1) ^ 2 ≤ w ^ 2 + 2 * w * Real.cos (π * μ) + 1 := by
    have hsq : 0 ≤ (1 - Real.cos (π * μ)) / 2 * (w - 1) ^ 2 :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) zero_le_two) (sq_nonneg _)
    have hid : w ^ 2 + 2 * w * Real.cos (π * μ) + 1 =
        (1 + Real.cos (π * μ)) / 2 * (w + 1) ^ 2 + (1 - Real.cos (π * μ)) / 2 * (w - 1) ^ 2 := by
      ring
    have hle : c₁ * (w + 1) ^ 2 ≤ (1 + Real.cos (π * μ)) / 2 * (w + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right (by dsimp [c₁]; linarith) (sq_nonneg _)
    linarith
  have hden_pos : 0 < w ^ 2 + 2 * w * Real.cos (π * μ) + 1 :=
    lt_of_lt_of_le (mul_pos hc₁_pos (sq_pos_of_pos (by linarith))) hden_ge
  have hpre_deriv : HasDerivAt (fun x : ℝ ↦ Real.sin (π * x) / (π * x))
      ((Real.cos (π * μ) * π * (π * μ) - Real.sin (π * μ) * π) / (π * μ) ^ 2) μ := by
    have hlin : HasDerivAt (fun x : ℝ ↦ π * x) π μ := by
      simpa using (hasDerivAt_id μ).const_mul π
    have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (π * x)) (Real.cos (π * μ) * π) μ :=
      (Real.hasDerivAt_sin (π * μ)).comp μ hlin
    exact hsin.div hlin (mul_ne_zero Real.pi_ne_zero hμ0.ne')
  have hnum_deriv : HasDerivAt (fun x : ℝ ↦ Real.exp (-((χ * w) ^ (1 / x))))
      (Real.exp (-((χ * w) ^ (1 / μ))) * ((χ * w) ^ (1 / μ) * Real.log (χ * w) / μ ^ 2)) μ := by
    have hinv : HasDerivAt (fun x : ℝ ↦ 1 / x) (-(1 / μ ^ 2)) μ := by
      simpa [one_div] using hasDerivAt_inv hμ0.ne'
    have hpow : HasDerivAt (fun x : ℝ ↦ (χ * w) ^ (1 / x))
        ((χ * w) ^ (1 / μ) * Real.log (χ * w) * (-(1 / μ ^ 2))) μ :=
      ((hasDerivAt_const μ (χ * w)).rpow hinv hχw).congr_deriv (by ring)
    exact (hpow.neg.exp).congr_deriv (by
      change Real.exp (-((χ * w) ^ (1 / μ))) *
          -((χ * w) ^ (1 / μ) * Real.log (χ * w) * -(1 / μ ^ 2)) =
        Real.exp (-((χ * w) ^ (1 / μ))) * ((χ * w) ^ (1 / μ) * Real.log (χ * w) / μ ^ 2)
      ring)
  have hden_deriv : HasDerivAt (fun x : ℝ ↦ w ^ 2 + 2 * w * Real.cos (π * x) + 1)
      (-(2 * π * w * Real.sin (π * μ))) μ := by
    have hlin : HasDerivAt (fun x : ℝ ↦ π * x) π μ := by
      simpa using (hasDerivAt_id μ).const_mul π
    have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (π * x)) (-Real.sin (π * μ) * π) μ :=
      (Real.hasDerivAt_cos (π * μ)).comp μ hlin
    refine ((hasDerivAt_const μ (w ^ 2)).add (hcos.const_mul (2 * w)) |>.add_const 1).congr_deriv ?_
    ring
  have htot := hpre_deriv.mul (hnum_deriv.div hden_deriv hden_pos.ne')
  refine ⟨_, htot, ?_⟩
  set D : ℝ := w ^ 2 + 2 * w * Real.cos (π * μ) + 1
  set z : ℝ := (χ * w) ^ (1 / μ)
  have hz_pos : 0 < z := Real.rpow_pos_of_pos hχw _
  have hpre_val_bd : |Real.sin (π * μ) / (π * μ)| ≤ 1 := by
    rw [abs_div, abs_of_pos (mul_pos Real.pi_pos hμ0)]
    exact (div_le_one (mul_pos Real.pi_pos hμ0)).mpr
      ((abs_sin_le_abs).trans (by rw [abs_of_pos (mul_pos Real.pi_pos hμ0)]))
  have hpre_der_bd :
      |(Real.cos (π * μ) * π * (π * μ) - Real.sin (π * μ) * π) / (π * μ) ^ 2| ≤ B₁ := by
    have hnum_le : |Real.cos (π * μ) * π * (π * μ) - Real.sin (π * μ) * π| ≤ π * (π * μ + 1) := by
      calc |Real.cos (π * μ) * π * (π * μ) - Real.sin (π * μ) * π|
          ≤ |Real.cos (π * μ) * π * (π * μ)| + |Real.sin (π * μ) * π| := abs_sub _ _
        _ = |Real.cos (π * μ)| * (π * (π * μ)) + |Real.sin (π * μ)| * π := by
            rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (mul_pos Real.pi_pos hμ0),
              abs_mul, abs_of_pos Real.pi_pos]; ring
        _ ≤ 1 * (π * (π * μ)) + 1 * π := by
            gcongr
            · exact Real.abs_cos_le_one _
            · exact Real.abs_sin_le_one _
        _ = π * (π * μ + 1) := by ring
    rw [abs_div, abs_of_pos (sq_pos_of_pos (mul_pos Real.pi_pos hμ0))]
    calc |Real.cos (π * μ) * π * (π * μ) - Real.sin (π * μ) * π| / (π * μ) ^ 2
        ≤ π * (π * μ + 1) / (π * μ) ^ 2 := div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = (π * μ + 1) / (π * μ ^ 2) := by field_simp [Real.pi_ne_zero, hμ0.ne']
      _ = 1 / μ + 1 / (π * μ ^ 2) := by field_simp [Real.pi_ne_zero, hμ0.ne']
      _ ≤ 1 / α₀ + 1 / (π * α₀ ^ 2) := by
          gcongr
          · exact hμ.1
          · exact hμ.1
      _ = (π * α₀ + 1) / (π * α₀ ^ 2) := by field_simp [Real.pi_ne_zero, hα₀.ne']
  have hnum_der_bd : |Real.exp (-z) * (z * Real.log (χ * w) / μ ^ 2)| ≤ 1 / α₀ := by
    have hlog_eq : Real.log (χ * w) = μ * Real.log z := by
      dsimp only [z]; rw [Real.log_rpow hχw]; field_simp [hμ0.ne']
    rw [hlog_eq]
    have heq_z : Real.exp (-z) * (z * (μ * Real.log z) / μ ^ 2) =
        (z * Real.log z * Real.exp (-z)) / μ := by field_simp [hμ0.ne']
    rw [heq_z, abs_div, abs_of_pos hμ0]
    exact div_le_div₀ zero_le_one (abs_mul_log_mul_exp_neg_le_one hz_pos) hα₀ hμ.1
  have hfrac_val_bd : |Real.exp (-z) / D| ≤ 1 / (c₁ * (w + 1) ^ 2) := by
    rw [abs_div, abs_of_pos hden_pos, abs_of_pos (Real.exp_pos (-z))]
    exact div_le_div₀ zero_le_one (Real.exp_le_one_iff.mpr (by linarith)) (by positivity) hden_ge
  have hfrac_der_bd :
      |((Real.exp (-z) * (z * Real.log (χ * w) / μ ^ 2)) * D -
        Real.exp (-z) * (-(2 * π * w * Real.sin (π * μ)))) / D ^ 2| ≤
      (2 * π / c₁ ^ 2 + 1 / (α₀ * c₁)) / (w + 1) ^ 2 := by
    have hsplit : ((Real.exp (-z) * (z * Real.log (χ * w) / μ ^ 2)) * D -
        Real.exp (-z) * (-(2 * π * w * Real.sin (π * μ)))) / D ^ 2 =
        (Real.exp (-z) * (z * Real.log (χ * w) / μ ^ 2)) / D +
          Real.exp (-z) * (2 * π * w * Real.sin (π * μ)) / D ^ 2 := by
      field_simp [hden_pos.ne']; ring
    rw [hsplit]
    have hA : |(Real.exp (-z) * (z * Real.log (χ * w) / μ ^ 2)) / D| ≤
        1 / (α₀ * c₁) / (w + 1) ^ 2 := by
      rw [abs_div, abs_of_pos hden_pos]
      calc |Real.exp (-z) * (z * Real.log (χ * w) / μ ^ 2)| / D
          ≤ (1 / α₀) / (c₁ * (w + 1) ^ 2) := div_le_div₀ (by positivity) hnum_der_bd
            (by positivity) hden_ge
        _ = 1 / (α₀ * c₁) / (w + 1) ^ 2 := by
            field_simp [hα₀.ne', hc₁_pos.ne', (by positivity : 0 < w + 1)]
    have hB : |Real.exp (-z) * (2 * π * w * Real.sin (π * μ)) / D ^ 2| ≤
        (2 * π / c₁ ^ 2) / (w + 1) ^ 2 := by
      have hw_le : w ≤ (w + 1) ^ 2 := by nlinarith
      rw [abs_div, abs_of_pos (pow_pos hden_pos 2), abs_mul, abs_of_pos (Real.exp_pos (-z)),
        abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * π), abs_of_pos hw]
      calc Real.exp (-z) * (2 * π * w * |Real.sin (π * μ)|) / D ^ 2
          ≤ 1 * (2 * π * (w + 1) ^ 2 * 1) / (c₁ * (w + 1) ^ 2) ^ 2 := by
            gcongr
            · exact Real.exp_le_one_iff.mpr (by linarith)
            · exact Real.abs_sin_le_one _
        _ = (2 * π / c₁ ^ 2) / (w + 1) ^ 2 := by
            field_simp [hc₁_pos.ne', (by positivity : 0 < w + 1)]
    calc |((Real.exp (-z) * (z * Real.log (χ * w) / μ ^ 2)) / D) +
          (Real.exp (-z) * (2 * π * w * Real.sin (π * μ)) / D ^ 2)|
        ≤ |Real.exp (-z) * (z * Real.log (χ * w) / μ ^ 2) / D| +
          |Real.exp (-z) * (2 * π * w * Real.sin (π * μ)) / D ^ 2| := abs_add_le _ _
      _ ≤ 1 / (α₀ * c₁) / (w + 1) ^ 2 + (2 * π / c₁ ^ 2) / (w + 1) ^ 2 := add_le_add hA hB
      _ = (2 * π / c₁ ^ 2 + 1 / (α₀ * c₁)) / (w + 1) ^ 2 := by ring
  calc |(Real.cos (π * μ) * π * (π * μ) - Real.sin (π * μ) * π) / (π * μ) ^ 2 *
          (Real.exp (-z) / D) +
        Real.sin (π * μ) / (π * μ) *
          ((Real.exp (-z) * (z * Real.log (χ * w) / μ ^ 2) * D -
            Real.exp (-z) * (-(2 * π * w * Real.sin (π * μ)))) / D ^ 2)|
      ≤ |(Real.cos (π * μ) * π * (π * μ) - Real.sin (π * μ) * π) / (π * μ) ^ 2 *
            (Real.exp (-z) / D)| +
          |Real.sin (π * μ) / (π * μ) *
            ((Real.exp (-z) * (z * Real.log (χ * w) / μ ^ 2) * D -
              Real.exp (-z) * (-(2 * π * w * Real.sin (π * μ)))) / D ^ 2)| := abs_add_le _ _
    _ = |(Real.cos (π * μ) * π * (π * μ) - Real.sin (π * μ) * π) / (π * μ) ^ 2| *
          |Real.exp (-z) / D| +
        |Real.sin (π * μ) / (π * μ)| *
          |((Real.exp (-z) * (z * Real.log (χ * w) / μ ^ 2) * D -
            Real.exp (-z) * (-(2 * π * w * Real.sin (π * μ)))) / D ^ 2)| := by
          rw [abs_mul, abs_mul]
    _ ≤ B₁ * (1 / (c₁ * (w + 1) ^ 2)) + 1 * ((2 * π / c₁ ^ 2 + 1 / (α₀ * c₁)) / (w + 1) ^ 2) := by
          gcongr
    _ = alphaLipConst α₀ α₁ / (w + 1) ^ 2 := by
          dsimp only [alphaLipConst, c₁, B₁]
          field_simp [Real.pi_ne_zero, hα₀.ne', hc₁_pos.ne', (by positivity : 0 < w + 1)]

/-- Uniform negative-axis Lipschitz continuity of $E_\alpha(-\xi)$ in $\alpha$ on any compact
subinterval $[\alpha_0, \alpha_1] \subset (0, 1)$: there exists $C > 0$ such that
$\lvert E_\alpha(-\xi) - E_\beta(-\xi) \rvert \le C \lvert \alpha - \beta \rvert$ for all
$\alpha, \beta \in [\alpha_0, \alpha_1]$ and all $\xi \ge 0$. -/
theorem exists_abs_mittagLefflerOne_neg_sub_le_alpha {α₀ α₁ : ℝ}
    (hα₀ : 0 < α₀) (hα₀₁ : α₀ ≤ α₁) (hα₁ : α₁ < 1) :
    ∃ C > 0, ∀ α ∈ Icc α₀ α₁, ∀ β ∈ Icc α₀ α₁, ∀ ξ : ℝ, 0 ≤ ξ →
      |mittagLefflerOne α (-ξ) - mittagLefflerOne β (-ξ)| ≤ C * |α - β| := by
  set K : ℝ := alphaLipConst α₀ α₁
  have hK : 0 < K := alphaLipConst_pos hα₀ hα₀₁ hα₁
  have hint_w : IntegrableOn (fun w : ℝ ↦ (w + 1) ^ (-2 : ℝ)) (Ioi 0) := by
    have h0 := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := 1) (by norm_num) zero_lt_one
    have h0_ind : Integrable (fun w : ℝ ↦ (Ioi 1).indicator (fun t : ℝ ↦ t ^ (-2 : ℝ)) w) :=
      (integrable_indicator_iff measurableSet_Ioi).mpr h0
    have hcomp := h0_ind.comp_add_right 1
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine hcomp.congr (ae_of_all _ fun w ↦ ?_)
    dsimp only [Function.comp_apply]
    by_cases hw : 0 < w
    · have h1 : w + 1 ∈ Ioi (1 : ℝ) := by simp; linarith
      rw [indicator_of_mem h1, indicator_of_mem (mem_Ioi.mpr hw)]
    · have h1 : w + 1 ∉ Ioi (1 : ℝ) := fun h ↦ hw (by linarith [mem_Ioi.mp h])
      rw [indicator_of_notMem h1, indicator_of_notMem hw]
  have hint_val : ∫ w in Ioi (0 : ℝ), (w + 1) ^ (-2 : ℝ) = 1 := by
    have h0 := integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := (1 : ℝ)) (by norm_num) zero_lt_one
    have hchg : (∫ x in Ioi (1 : ℝ), x ^ (-2 : ℝ)) = ∫ w in Ioi (0 : ℝ), (w + 1) ^ (-2 : ℝ) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
        ← integral_add_right_eq_self (fun w : ℝ ↦ (Ioi 1).indicator (fun t : ℝ ↦ t ^ (-2 : ℝ)) w) 1]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      change (Ioi (1 : ℝ)).indicator (fun t : ℝ ↦ t ^ (-2 : ℝ)) (w + 1) =
        (Ioi (0 : ℝ)).indicator (fun w : ℝ ↦ (w + 1) ^ (-2 : ℝ)) w
      by_cases hw : 0 < w
      · have h1 : w + 1 ∈ Ioi (1 : ℝ) := by simp; linarith
        rw [indicator_of_mem h1, indicator_of_mem (mem_Ioi.mpr hw)]
      · have h1 : w + 1 ∉ Ioi (1 : ℝ) := fun h ↦ hw (by linarith [mem_Ioi.mp h])
        rw [indicator_of_notMem h1, indicator_of_notMem hw]
    rw [← hchg, h0]
    norm_num
  refine ⟨K, hK, fun α hα β hβ ξ hξ ↦ ?_⟩
  rcases hξ.eq_or_lt with rfl | hξpos
  · simp only [neg_zero, mittagLefflerOne_zero, sub_self, abs_zero]
    positivity
  · have hα0 : 0 < α := lt_of_lt_of_le hα₀ hα.1
    have hα1 : α < 1 := lt_of_le_of_lt hα.2 hα₁
    have hβ0 : 0 < β := lt_of_lt_of_le hα₀ hβ.1
    have hβ1 : β < 1 := lt_of_le_of_lt hβ.2 hα₁
    rw [mittagLefflerOne_neg_eq_inv_w_integral hα0 hα1 hξpos,
      mittagLefflerOne_neg_eq_inv_w_integral hβ0 hβ1 hξpos]
    have hint_mu : ∀ μ ∈ Icc α₀ α₁,
        IntegrableOn (fun w : ℝ ↦ (Real.sin (π * μ) / (π * μ)) *
          (Real.exp (-((ξ * w) ^ (1 / μ))) / (w ^ 2 + 2 * w * Real.cos (π * μ) + 1)))
          (Ioi 0) := fun μ hμ ↦ by
      have hμ0 : 0 < μ := lt_of_lt_of_le hα₀ hμ.1
      have hμ1 : μ < 1 := lt_of_le_of_lt hμ.2 hα₁
      have hcμ : 0 < (1 + Real.cos (π * μ)) / 2 := by
        have hlt : Real.cos π < Real.cos (π * μ) :=
          Real.strictAntiOn_cos ⟨by positivity, mul_le_of_le_one_right Real.pi_pos.le hμ1.le⟩
            ⟨Real.pi_pos.le, le_rfl⟩ (mul_lt_of_lt_one_right Real.pi_pos hμ1)
        rw [Real.cos_pi] at hlt; linarith
      have hden_pos : ∀ w ∈ Ioi (0 : ℝ), 0 < w ^ 2 + 2 * w * Real.cos (π * μ) + 1 := fun w hw ↦ by
        have hsq : 0 ≤ (1 - Real.cos (π * μ)) / 2 * (w - 1) ^ 2 :=
          mul_nonneg (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) zero_le_two) (sq_nonneg _)
        have hid : w ^ 2 + 2 * w * Real.cos (π * μ) + 1 =
            (1 + Real.cos (π * μ)) / 2 * (w + 1) ^ 2 +
              (1 - Real.cos (π * μ)) / 2 * (w - 1) ^ 2 := by ring
        have hw1 : 0 < w + 1 := by linarith [mem_Ioi.mp hw]
        have : 0 < (1 + Real.cos (π * μ)) / 2 * (w + 1) ^ 2 := by positivity
        linarith
      have hmeas : AEStronglyMeasurable (fun w : ℝ ↦ (Real.sin (π * μ) / (π * μ)) *
          (Real.exp (-((ξ * w) ^ (1 / μ))) / (w ^ 2 + 2 * w * Real.cos (π * μ) + 1)))
          (volume.restrict (Ioi 0)) := by
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        refine continuousOn_const.mul ((Real.continuous_exp.comp
          ((Continuous.rpow_const (continuous_const.mul continuous_id)
            fun _ ↦ Or.inr (by positivity)).neg)).continuousOn.div (by fun_prop) fun w hw ↦
          (hden_pos w hw).ne')
      refine (hint_w.const_mul (1 / ((1 + Real.cos (π * μ)) / 2))).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      have hw0 : 0 < w := mem_Ioi.mp hw
      have hden_ge : (1 + Real.cos (π * μ)) / 2 * (w + 1) ^ 2 ≤
          w ^ 2 + 2 * w * Real.cos (π * μ) + 1 := by
        have hsq : 0 ≤ (1 - Real.cos (π * μ)) / 2 * (w - 1) ^ 2 :=
          mul_nonneg (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) zero_le_two) (sq_nonneg _)
        have hid : w ^ 2 + 2 * w * Real.cos (π * μ) + 1 =
            (1 + Real.cos (π * μ)) / 2 * (w + 1) ^ 2 +
              (1 - Real.cos (π * μ)) / 2 * (w - 1) ^ 2 := by ring
        linarith
      have hpre_bd : |Real.sin (π * μ) / (π * μ)| ≤ 1 := by
        rw [abs_div, abs_of_pos (mul_pos Real.pi_pos hμ0)]
        exact (div_le_one (mul_pos Real.pi_pos hμ0)).mpr
          ((abs_sin_le_abs).trans (by rw [abs_of_pos (mul_pos Real.pi_pos hμ0)]))
      have hexp_le : Real.exp (-((ξ * w) ^ (1 / μ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [Real.rpow_nonneg (mul_pos hξpos hw0).le (1 / μ)])
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_div, abs_of_pos (hden_pos w hw),
        show |Real.exp (-((ξ * w) ^ (1 / μ)))| = Real.exp (-((ξ * w) ^ (1 / μ))) from
          abs_of_pos (Real.exp_pos _),
        show (w + 1) ^ (-2 : ℝ) = ((w + 1) ^ 2)⁻¹ by
          rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (by linarith), Real.rpow_natCast]]
      have hdiv_le : Real.exp (-((ξ * w) ^ (1 / μ))) / (w ^ 2 + 2 * w * Real.cos (π * μ) + 1) ≤
          1 / ((1 + Real.cos (π * μ)) / 2 * (w + 1) ^ 2) :=
        div_le_div₀ zero_le_one hexp_le (by positivity) hden_ge
      calc |Real.sin (π * μ)| / |π * μ| *
            (Real.exp (-((ξ * w) ^ (1 / μ))) / (w ^ 2 + 2 * w * Real.cos (π * μ) + 1))
          = |Real.sin (π * μ) / (π * μ)| *
            (Real.exp (-((ξ * w) ^ (1 / μ))) / (w ^ 2 + 2 * w * Real.cos (π * μ) + 1)) := by
              rw [abs_div]
        _ ≤ 1 * (1 / ((1 + Real.cos (π * μ)) / 2 * (w + 1) ^ 2)) :=
            mul_le_mul hpre_bd hdiv_le (div_nonneg (Real.exp_pos _).le (hden_pos w hw).le)
              zero_le_one
        _ = 1 / ((1 + Real.cos (π * μ)) / 2) * ((w + 1) ^ 2)⁻¹ := by
            field_simp [hcμ.ne', (by linarith : 0 < w + 1)]
    have heq_diff : (Real.sin (π * α) / (π * α)) *
          (∫ w in Ioi (0 : ℝ), Real.exp (-((ξ * w) ^ (1 / α))) /
            (w ^ 2 + 2 * w * Real.cos (π * α) + 1)) -
        (Real.sin (π * β) / (π * β)) *
          (∫ w in Ioi (0 : ℝ), Real.exp (-((ξ * w) ^ (1 / β))) /
            (w ^ 2 + 2 * w * Real.cos (π * β) + 1)) =
        ∫ w in Ioi (0 : ℝ),
          ((Real.sin (π * α) / (π * α)) *
              (Real.exp (-((ξ * w) ^ (1 / α))) / (w ^ 2 + 2 * w * Real.cos (π * α) + 1)) -
            (Real.sin (π * β) / (π * β)) *
              (Real.exp (-((ξ * w) ^ (1 / β))) / (w ^ 2 + 2 * w * Real.cos (π * β) + 1))) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hint_mu α hα) (hint_mu β hβ)]
    rw [heq_diff]
    have hpoint : ∀ w ∈ Ioi (0 : ℝ),
        ‖(Real.sin (π * α) / (π * α)) *
            (Real.exp (-((ξ * w) ^ (1 / α))) / (w ^ 2 + 2 * w * Real.cos (π * α) + 1)) -
          (Real.sin (π * β) / (π * β)) *
            (Real.exp (-((ξ * w) ^ (1 / β))) / (w ^ 2 + 2 * w * Real.cos (π * β) + 1))‖ ≤
        (|α - β| * K) * (w + 1) ^ (-2 : ℝ) := fun w hw ↦ by
      have hbd := wIntegrand_deriv_bound hα₀ hα₀₁ hα₁ hξpos (mem_Ioi.mp hw)
      set a₀ : ℝ := min α β
      set b₀ : ℝ := max α β
      have hsub_seg : Icc a₀ b₀ ⊆ Icc α₀ α₁ :=
        Icc_subset_Icc (le_min hα.1 hβ.1) (max_le hα.2 hβ.2)
      have h_mvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
        (f := fun x : ℝ ↦ (Real.sin (π * x) / (π * x)) *
          (Real.exp (-((ξ * w) ^ (1 / x))) / (w ^ 2 + 2 * w * Real.cos (π * x) + 1)))
        (s := Icc a₀ b₀)
        (fun x hx ↦ (hbd x (hsub_seg hx)).choose_spec.1.differentiableAt)
        (fun x hx ↦ by
          obtain ⟨f', hf', hle⟩ := hbd x (hsub_seg hx)
          rw [hf'.deriv, Real.norm_eq_abs]
          exact hle)
        (convex_Icc a₀ b₀) ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at h_mvt
      rw [Real.norm_eq_abs]
      calc |(Real.sin (π * α) / (π * α)) *
              (Real.exp (-((ξ * w) ^ (1 / α))) / (w ^ 2 + 2 * w * Real.cos (π * α) + 1)) -
            (Real.sin (π * β) / (π * β)) *
              (Real.exp (-((ξ * w) ^ (1 / β))) / (w ^ 2 + 2 * w * Real.cos (π * β) + 1))|
          ≤ K / (w + 1) ^ 2 * |α - β| := by
              simpa [abs_sub_comm α β] using h_mvt
        _ = (|α - β| * K) * (w + 1) ^ (-2 : ℝ) := by
            rw [show (w + 1) ^ (-2 : ℝ) = ((w + 1) ^ 2)⁻¹ by
              rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (by linarith [mem_Ioi.mp hw]),
                Real.rpow_natCast]]
            ring
    calc ‖∫ w in Ioi (0 : ℝ),
          ((Real.sin (π * α) / (π * α)) *
              (Real.exp (-((ξ * w) ^ (1 / α))) / (w ^ 2 + 2 * w * Real.cos (π * α) + 1)) -
            (Real.sin (π * β) / (π * β)) *
              (Real.exp (-((ξ * w) ^ (1 / β))) / (w ^ 2 + 2 * w * Real.cos (π * β) + 1)))‖
        ≤ ∫ w in Ioi (0 : ℝ), (|α - β| * K) * (w + 1) ^ (-2 : ℝ) :=
          norm_integral_le_of_norm_le (hint_w.const_mul (|α - β| * K))
            ((ae_restrict_mem measurableSet_Ioi).mono hpoint)
      _ = K * |α - β| := by rw [integral_const_mul, hint_val, mul_one, mul_comm]

/-- Radial relative difference bound for $E_\alpha$ on $(-\infty, 0)$: for $0 < \alpha < 1$ and
$0 < \chi_1 \le \chi_2$,
$\lvert E_\alpha(-\chi_2) - E_\alpha(-\chi_1) \rvert \le
\frac{2}{1 + \cos(\pi\alpha)} \frac{\chi_2 - \chi_1}{\chi_1} E_\alpha(-\chi_1)$. -/
theorem abs_mittagLefflerOne_neg_sub_of_le {α χ₁ χ₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hχ₁ : 0 < χ₁) (hχ₁₂ : χ₁ ≤ χ₂) :
    |mittagLefflerOne α (-χ₂) - mittagLefflerOne α (-χ₁)| ≤
      (2 / (1 + Real.cos (π * α))) * ((χ₂ - χ₁) / χ₁) * mittagLefflerOne α (-χ₁) := by
  have hχ₂ : 0 < χ₂ := lt_of_lt_of_le hχ₁ hχ₁₂
  rw [mittagLefflerOne_neg_eq_branchCutIntegral hα0 hα1 hχ₂,
    mittagLefflerOne_neg_eq_branchCutIntegral hα0 hα1 hχ₁]
  have hsin : 0 < Real.sin (π * α) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by nlinarith [Real.pi_pos])
  have hc : 0 < 1 + Real.cos (π * α) := by
    have hlt : Real.cos π < Real.cos (π * α) :=
      Real.strictAntiOn_cos ⟨by positivity, by nlinarith [Real.pi_pos]⟩
        ⟨Real.pi_pos.le, le_rfl⟩ (by nlinarith [Real.pi_pos])
    rw [Real.cos_pi] at hlt; linarith
  have hden_pos : ∀ (u χ : ℝ), 0 < u → 0 < χ →
      (1 + Real.cos (π * α)) / 2 * (u ^ α + χ) ^ 2 ≤
        u ^ (2 * α) + 2 * u ^ α * χ * Real.cos (π * α) + χ ^ 2 := fun u χ hu _ ↦ by
    have h2 : u ^ (2 * α) = (u ^ α) ^ 2 := by
      rw [← Real.rpow_natCast (u ^ α), ← Real.rpow_mul hu.le]; congr 1; ring
    have hsq : 0 ≤ (1 - Real.cos (π * α)) / 2 * (u ^ α - χ) ^ 2 :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) zero_le_two) (sq_nonneg _)
    have hid : (u ^ α) ^ 2 + 2 * u ^ α * χ * Real.cos (π * α) + χ ^ 2 =
        (1 + Real.cos (π * α)) / 2 * (u ^ α + χ) ^ 2 +
          (1 - Real.cos (π * α)) / 2 * (u ^ α - χ) ^ 2 := by ring
    linarith
  let F : ℝ → ℝ → ℝ := fun χ u ↦
    χ * u ^ (α - 1) * Real.exp (-u) / (u ^ (2 * α) + 2 * u ^ α * χ * Real.cos (π * α) + χ ^ 2)
  have hF_int : ∀ χ > 0, IntegrableOn (F χ) (Ioi 0) := fun χ hχ ↦ by
    have hmeas : AEStronglyMeasurable (F χ) (volume.restrict (Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine (((continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
        fun u hu ↦ Or.inl (mem_Ioi.mp hu).ne')).mul
          (Real.continuous_exp.comp continuous_neg).continuousOn).div
        ((((ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (mem_Ioi.mp hu).ne').add
          (((continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
            fun u hu ↦ Or.inl (mem_Ioi.mp hu).ne')).mul continuousOn_const).mul
            continuousOn_const)).add continuousOn_const))
        fun u hu ↦ ?_)
      have hu0 := mem_Ioi.mp hu
      have hge := hden_pos u χ hu0 hχ
      have hpos : 0 < (1 + Real.cos (π * α)) / 2 * (u ^ α + χ) ^ 2 := by
        have := Real.rpow_pos_of_pos hu0 α; positivity
      linarith
    refine ((Real.GammaIntegral_convergent hα0).const_mul (2 / ((1 + Real.cos (π * α)) * χ))).mono'
      hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hge := hden_pos u χ hu0 hχ
    have hpos : 0 < (1 + Real.cos (π * α)) / 2 * (u ^ α + χ) ^ 2 := by
      have := Real.rpow_pos_of_pos hu0 α; positivity
    have hD_pos : 0 < u ^ (2 * α) + 2 * u ^ α * χ * Real.cos (π * α) + χ ^ 2 := by linarith
    have hsq_le : χ ^ 2 ≤ (u ^ α + χ) ^ 2 := by
      have := Real.rpow_nonneg hu0.le α; nlinarith
    have hge_χ : (1 + Real.cos (π * α)) / 2 * χ ^ 2 ≤
        u ^ (2 * α) + 2 * u ^ α * χ * Real.cos (π * α) + χ ^ 2 := by
      have : (1 + Real.cos (π * α)) / 2 * χ ^ 2 ≤ (1 + Real.cos (π * α)) / 2 * (u ^ α + χ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le (by positivity)
      linarith
    have hnum_nn : 0 ≤ χ * u ^ (α - 1) * Real.exp (-u) :=
      mul_nonneg (mul_nonneg hχ.le (Real.rpow_nonneg hu0.le _)) (Real.exp_pos _).le
    rw [Real.norm_of_nonneg (div_nonneg hnum_nn hD_pos.le)]
    calc χ * u ^ (α - 1) * Real.exp (-u) /
          (u ^ (2 * α) + 2 * u ^ α * χ * Real.cos (π * α) + χ ^ 2)
        ≤ χ * u ^ (α - 1) * Real.exp (-u) / ((1 + Real.cos (π * α)) / 2 * χ ^ 2) :=
          div_le_div_of_nonneg_left hnum_nn (by positivity) hge_χ
      _ = 2 / ((1 + Real.cos (π * α)) * χ) * (Real.exp (-u) * u ^ (α - 1)) := by
          field_simp [hc.ne', hχ.ne']
  rw [← mul_sub, abs_mul, abs_of_pos (div_pos hsin Real.pi_pos),
    ← integral_sub (hF_int χ₂ hχ₂) (hF_int χ₁ hχ₁)]
  set M : ℝ := (2 / (1 + Real.cos (π * α))) * ((χ₂ - χ₁) / χ₁)
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have hpoint : ∀ u ∈ Ioi (0 : ℝ), ‖F χ₂ u - F χ₁ u‖ ≤ M * F χ₁ u := fun u hu ↦ by
    have hu0 : 0 < u := mem_Ioi.mp hu
    set D₁ : ℝ := u ^ (2 * α) + 2 * u ^ α * χ₁ * Real.cos (π * α) + χ₁ ^ 2
    set D₂ : ℝ := u ^ (2 * α) + 2 * u ^ α * χ₂ * Real.cos (π * α) + χ₂ ^ 2
    have hge1 := hden_pos u χ₁ hu0 hχ₁
    have hge2 := hden_pos u χ₂ hu0 hχ₂
    have hD1_pos : 0 < D₁ := lt_of_lt_of_le (by
      have := Real.rpow_pos_of_pos hu0 α; positivity) hge1
    have hD2_pos : 0 < D₂ := lt_of_lt_of_le (by
      have := Real.rpow_pos_of_pos hu0 α; positivity) hge2
    have hsplit : F χ₂ u - F χ₁ u =
        ((χ₂ - χ₁) * (u ^ (2 * α) - χ₁ * χ₂)) / (D₁ * D₂) * (u ^ (α - 1) * Real.exp (-u)) := by
      have hcore : χ₂ / D₂ - χ₁ / D₁ = ((χ₂ - χ₁) * (u ^ (2 * α) - χ₁ * χ₂)) / (D₁ * D₂) := by
        dsimp only [D₁, D₂]
        rw [div_sub_div _ _ hD2_pos.ne' hD1_pos.ne']
        congr 1
        · ring
        · ring
      calc F χ₂ u - F χ₁ u
          = (χ₂ / D₂ - χ₁ / D₁) * (u ^ (α - 1) * Real.exp (-u)) := by
              dsimp only [F, D₁, D₂]; ring
        _ = ((χ₂ - χ₁) * (u ^ (2 * α) - χ₁ * χ₂)) / (D₁ * D₂) *
              (u ^ (α - 1) * Real.exp (-u)) := by
              rw [hcore]
    have hnum_abs : |u ^ (2 * α) - χ₁ * χ₂| ≤ (u ^ α + χ₂) ^ 2 := by
      have h2 : u ^ (2 * α) = (u ^ α) ^ 2 := by
        rw [← Real.rpow_natCast (u ^ α), ← Real.rpow_mul hu0.le]; congr 1; ring
      have huα_nn : 0 ≤ u ^ α := Real.rpow_nonneg hu0.le α
      have h12 : χ₁ * χ₂ ≤ χ₂ ^ 2 := by nlinarith
      rw [h2]
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (mul_nonneg hχ₁.le hχ₂.le)]
        nlinarith)
    have hratio : |u ^ (2 * α) - χ₁ * χ₂| / D₂ ≤ 2 / (1 + Real.cos (π * α)) := by
      have huχ_pos : 0 < (u ^ α + χ₂) ^ 2 := by
        have := Real.rpow_pos_of_pos hu0 α; positivity
      calc |u ^ (2 * α) - χ₁ * χ₂| / D₂
          ≤ (u ^ α + χ₂) ^ 2 / ((1 + Real.cos (π * α)) / 2 * (u ^ α + χ₂) ^ 2) :=
            div_le_div₀ huχ_pos.le hnum_abs (by positivity) hge2
        _ = 2 / (1 + Real.cos (π * α)) := by
            field_simp [hc.ne', huχ_pos.ne']
    rw [Real.norm_eq_abs, hsplit, abs_mul, abs_div, abs_mul, abs_of_pos (mul_pos hD1_pos hD2_pos),
      abs_of_nonneg (sub_nonneg.mpr hχ₁₂),
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos hu0 _) (Real.exp_pos _))]
    calc (χ₂ - χ₁) * |u ^ (2 * α) - χ₁ * χ₂| / (D₁ * D₂) * (u ^ (α - 1) * Real.exp (-u))
        = (|u ^ (2 * α) - χ₁ * χ₂| / D₂) * ((χ₂ - χ₁) / χ₁) *
            (χ₁ * u ^ (α - 1) * Real.exp (-u) / D₁) := by
          field_simp [hχ₁.ne', hD1_pos.ne', hD2_pos.ne']
      _ ≤ (2 / (1 + Real.cos (π * α))) * ((χ₂ - χ₁) / χ₁) * F χ₁ u := by
          gcongr
  have hnorm := norm_integral_le_of_norm_le ((hF_int χ₁ hχ₁).const_mul M)
    ((ae_restrict_mem measurableSet_Ioi).mono hpoint)
  rw [integral_const_mul] at hnorm
  rw [Real.norm_eq_abs] at hnorm
  calc (Real.sin (π * α) / π) * |∫ u in Ioi (0 : ℝ), (F χ₂ u - F χ₁ u)|
      ≤ (Real.sin (π * α) / π) * (M * ∫ u in Ioi (0 : ℝ), F χ₁ u) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = M * ((Real.sin (π * α) / π) * ∫ u in Ioi (0 : ℝ), F χ₁ u) := by ring

/-- Combined time-uniform negative-axis parameter sensitivity on $[1, \infty)$: for any
$[\alpha_0, \alpha_1] \subset (0, 1)$ and $A_0 < 0$, there exists $C > 0$ such that for all
$\alpha, \hat\alpha \in [\alpha_0, \alpha_1]$, $A, \hat A \le A_0$, and $t \ge 1$,
$\lvert E_\alpha(A t^\alpha) - E_{\hat\alpha}(\hat A t^{\hat\alpha}) \rvert \le
C(\lvert A - \hat A \rvert + \lvert \alpha - \hat\alpha \rvert)$. -/
theorem exists_abs_mittagLefflerOne_neg_mul_rpow_sub_le {α₀ α₁ A₀ : ℝ}
    (hα₀ : 0 < α₀) (hα₀₁ : α₀ ≤ α₁) (hα₁ : α₁ < 1) (hA₀ : A₀ < 0) :
    ∃ C > 0, ∀ α ∈ Icc α₀ α₁, ∀ αHat ∈ Icc α₀ α₁, ∀ A ≤ A₀, ∀ AHat ≤ A₀, ∀ t : ℝ, 1 ≤ t →
      |mittagLefflerOne α (A * t ^ α) - mittagLefflerOne αHat (AHat * t ^ αHat)| ≤
        C * (|A - AHat| + |α - αHat|) := by
  obtain ⟨C_ly, hC_ly, hly⟩ := exists_mittagLefflerOne_neg_le_div_Gamma_mul hα₀ hα₀₁ hα₁
  obtain ⟨C_al, hC_al, hal⟩ := exists_abs_mittagLefflerOne_neg_sub_le_alpha hα₀ hα₀₁ hα₁
  have hpi : 0 < π := Real.pi_pos
  have hc₁ : 0 < 1 + Real.cos (π * α₁) := one_add_cos_pi_mul_pos (hα₀.le.trans hα₀₁) hα₁
  have hcont_invG : ContinuousOn (fun x : ℝ ↦ (Real.Gamma (1 - x))⁻¹) (Icc α₀ α₁) :=
    fun x hx ↦ by
      have hx1 : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_lt hx.2 hα₁)
      have hd : DifferentiableAt ℝ Real.Gamma (1 - x) :=
        Real.differentiableAt_Gamma fun m h ↦ by
          have : (m : ℝ) ≥ 0 := Nat.cast_nonneg m
          linarith
      exact ((hd.continuousAt.comp (continuousAt_const.sub continuousAt_id)).inv₀
        (Real.Gamma_pos_of_pos hx1).ne').continuousWithinAt
  obtain ⟨M_G, hM_G⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_invG
  set M_G' : ℝ := max M_G 0
  set K_A : ℝ := (2 / (1 + Real.cos (π * α₁))) / (-A₀)
  have hlog_div : ∀ t : ℝ, 1 ≤ t → Real.log t / t ^ α₀ ≤ (Real.exp 1 * α₀)⁻¹ := fun t ht ↦ by
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hexp1 : α₀ * Real.log t ≤ Real.exp (α₀ * Real.log t - 1) := by
      linarith [Real.add_one_le_exp (α₀ * Real.log t - 1)]
    have hexp2 : Real.exp (α₀ * Real.log t - 1) = t ^ α₀ / Real.exp 1 := by
      rw [Real.exp_sub, Real.rpow_def_of_pos ht0, mul_comm (Real.log t) α₀]
    rw [hexp2] at hexp1
    have hmul : Real.exp 1 * α₀ * Real.log t ≤ t ^ α₀ := by
      have := mul_le_mul_of_nonneg_left hexp1 (Real.exp_pos 1).le
      rwa [mul_div_cancel₀ _ (Real.exp_pos 1).ne', ← mul_assoc] at this
    rw [div_le_iff₀ (Real.rpow_pos_of_pos ht0 _), mul_comm ((Real.exp 1 * α₀)⁻¹),
      ← div_eq_mul_inv, le_div_iff₀ (mul_pos (Real.exp_pos 1) hα₀)]
    linarith
  set K_t2 : ℝ :=
    max ((2 / (1 + Real.cos (π * α₁))) * (C_ly * M_G' / (-A₀)) * Real.exp 1 * (Real.exp 1 * α₀)⁻¹)
      (2 * C_ly * M_G' / (-A₀) * (Real.exp 1 * α₀)⁻¹)
  set C : ℝ := max K_A (K_t2 + C_al) + 1
  have hM_G'_nn : 0 ≤ M_G' := le_max_right _ _
  have hA₀_pos : 0 < -A₀ := neg_pos.mpr hA₀
  have hK_A_nn : 0 ≤ K_A :=
    div_nonneg (div_nonneg zero_le_two hc₁.le) hA₀_pos.le
  have hK_t2_nn : 0 ≤ K_t2 := by
    have hbase : 0 ≤ 2 * C_ly * M_G' / (-A₀) * (Real.exp 1 * α₀)⁻¹ :=
      mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg zero_le_two hC_ly.le) hM_G'_nn) hA₀_pos.le)
        (inv_nonneg.mpr (mul_nonneg (Real.exp_pos 1).le hα₀.le))
    exact hbase.trans (le_max_right _ _)
  refine ⟨C, by dsimp [C]; linarith [le_max_left K_A (K_t2 + C_al)],
    fun α hα αHat hαHat A hA AHat hAHat t ht ↦ ?_⟩
  have hα0 : 0 < α := lt_of_lt_of_le hα₀ hα.1
  have hα1 : α < 1 := lt_of_le_of_lt hα.2 hα₁
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have ht_rpow_pos : ∀ μ : ℝ, 0 < t ^ μ := fun μ ↦ Real.rpow_pos_of_pos ht0 μ
  have hcos_ge : 1 + Real.cos (π * α₁) ≤ 1 + Real.cos (π * α) := by
    have := Real.antitoneOn_cos ⟨mul_nonneg hpi.le hα0.le, mul_le_of_le_one_right hpi.le hα1.le⟩
      ⟨mul_nonneg hpi.le (hα₀.le.trans hα₀₁), mul_le_of_le_one_right hpi.le hα₁.le⟩
      (mul_le_mul_of_nonneg_left hα.2 hpi.le)
    linarith
  have hmlOne_le_one : ∀ χ ≥ 0, mittagLefflerOne α (-χ) ≤ 1 := fun χ hχ ↦ by
    rw [mittagLefflerOne_def]
    calc mittagLeffler α 1 (-χ) ≤ (Real.Gamma 1)⁻¹ :=
          mittagLeffler_neg_le_inv_Gamma hα0 hα1.le hα1.le hχ
      _ = 1 := by simp
  -- Step 1: |E_α(A t^α) - E_α(AHat t^α)| ≤ K_A * |A - AHat|
  have hstep1 : |mittagLefflerOne α (A * t ^ α) - mittagLefflerOne α (AHat * t ^ α)| ≤
      K_A * |A - AHat| := by
    set x₁ : ℝ := min (-A) (-AHat) * t ^ α
    set x₂ : ℝ := max (-A) (-AHat) * t ^ α
    have hx₁_pos : 0 < x₁ := mul_pos (lt_min (by linarith) (by linarith)) (ht_rpow_pos α)
    have hx₁₂ : x₁ ≤ x₂ := mul_le_mul_of_nonneg_right min_le_max (ht_rpow_pos α).le
    have hA0_le : -A₀ ≤ min (-A) (-AHat) := le_min (by linarith) (by linarith)
    have hbd := abs_mittagLefflerOne_neg_sub_of_le hα0 hα1 hx₁_pos hx₁₂
    have heq_set : |mittagLefflerOne α (A * t ^ α) - mittagLefflerOne α (AHat * t ^ α)| =
        |mittagLefflerOne α (-x₂) - mittagLefflerOne α (-x₁)| := by
      rcases le_total (-A) (-AHat) with hle | hle
      · rw [abs_sub_comm]
        simp only [x₁, x₂, min_eq_left hle, max_eq_right hle, neg_mul, neg_neg]
      · simp only [x₁, x₂, min_eq_right hle, max_eq_left hle, neg_mul, neg_neg]
    rw [heq_set]
    have hratio : (x₂ - x₁) / x₁ ≤ |A - AHat| / (-A₀) := by
      have hdiff : x₂ - x₁ = |A - AHat| * t ^ α := by
        dsimp only [x₁, x₂]
        rw [← sub_mul, max_sub_min_eq_abs, abs_sub_comm (-AHat) (-A),
          show (-A) - (-AHat) = -(A - AHat) by ring, abs_neg]
      rw [hdiff]
      dsimp only [x₁]
      rw [mul_div_mul_right _ _ (ht_rpow_pos α).ne']
      exact div_le_div_of_nonneg_left (abs_nonneg _) hA₀_pos hA0_le
    have hcos_inv : 2 / (1 + Real.cos (π * α)) ≤ 2 / (1 + Real.cos (π * α₁)) :=
      div_le_div_of_nonneg_left zero_le_two hc₁ hcos_ge
    have hml_1 : mittagLefflerOne α (-x₁) ≤ 1 := hmlOne_le_one x₁ hx₁_pos.le
    have hml_1_nn : 0 ≤ mittagLefflerOne α (-x₁) := by
      rw [mittagLefflerOne_def]; exact (mittagLeffler_neg_pos hα0 hα1.le hα1.le hx₁_pos.le).le
    have hrat_nn : 0 ≤ |A - AHat| / (-A₀) := div_nonneg (abs_nonneg _) hA₀_pos.le
    have hdiv_nn : 0 ≤ 2 / (1 + Real.cos (π * α₁)) := div_nonneg zero_le_two hc₁.le
    calc |mittagLefflerOne α (-x₂) - mittagLefflerOne α (-x₁)|
        ≤ (2 / (1 + Real.cos (π * α))) * ((x₂ - x₁) / x₁) * mittagLefflerOne α (-x₁) := hbd
      _ ≤ (2 / (1 + Real.cos (π * α₁))) * (|A - AHat| / (-A₀)) * 1 :=
          mul_le_mul (mul_le_mul hcos_inv hratio
            (div_nonneg (sub_nonneg.mpr hx₁₂) hx₁_pos.le) hdiv_nn)
            hml_1 hml_1_nn (mul_nonneg hdiv_nn hrat_nn)
      _ = K_A * |A - AHat| := by dsimp [K_A]; ring
  -- Step 2: |E_α(AHat t^α) - E_α(AHat t^αHat)| ≤ K_t2 * |α - αHat|
  have hstep2 : |mittagLefflerOne α (AHat * t ^ α) - mittagLefflerOne α (AHat * t ^ αHat)| ≤
      K_t2 * |α - αHat| := by
    set y₁ : ℝ := (-AHat) * t ^ (min α αHat)
    set y₂ : ℝ := (-AHat) * t ^ (max α αHat)
    have hy₁_pos : 0 < y₁ := mul_pos (by linarith) (ht_rpow_pos _)
    have hy₁₂ : y₁ ≤ y₂ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ht min_le_max) (by linarith)
    have heq_set : |mittagLefflerOne α (AHat * t ^ α) - mittagLefflerOne α (AHat * t ^ αHat)| =
        |mittagLefflerOne α (-y₂) - mittagLefflerOne α (-y₁)| := by
      rcases le_total α αHat with hle | hle
      · rw [abs_sub_comm]
        simp only [y₁, y₂, min_eq_left hle, max_eq_right hle, neg_mul, neg_neg]
      · simp only [y₁, y₂, min_eq_right hle, max_eq_left hle, neg_mul, neg_neg]
    rw [heq_set]
    have hpow_min : t ^ α₀ ≤ t ^ (min α αHat) :=
      Real.rpow_le_rpow_of_exponent_le ht (le_min hα.1 hαHat.1)
    have hy₁_ge : (-A₀) * t ^ α₀ ≤ y₁ := by
      dsimp only [y₁]
      exact mul_le_mul (by linarith) hpow_min (ht_rpow_pos α₀).le (by linarith)
    have hly_bd : ∀ y : ℝ, (-A₀) * t ^ α₀ ≤ y →
        mittagLefflerOne α (-y) ≤ C_ly * M_G' / (-A₀) * t ^ (-α₀) := fun y hy ↦ by
      have hy0 : 0 ≤ y := le_trans (mul_nonneg (by linarith) (ht_rpow_pos α₀).le) hy
      have hG_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
      have hG_inv_bd : (Real.Gamma (1 - α))⁻¹ ≤ M_G' := by
        have hb := hM_G α hα
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hG_pos)] at hb
        exact hb.trans (le_max_left _ _)
      have hden_pos : 0 < Real.Gamma (1 - α) * ((-A₀) * t ^ α₀) := by positivity
      calc mittagLefflerOne α (-y)
          ≤ C_ly / (Real.Gamma (1 - α) * (1 + y)) := hly α hα y hy0
        _ ≤ C_ly / (Real.Gamma (1 - α) * ((-A₀) * t ^ α₀)) :=
            div_le_div_of_nonneg_left hC_ly.le hden_pos
              (mul_le_mul_of_nonneg_left (by linarith) hG_pos.le)
        _ = C_ly * (Real.Gamma (1 - α))⁻¹ / (-A₀) * t ^ (-α₀) := by
            rw [Real.rpow_neg ht0.le]; field_simp [hG_pos.ne', hA₀_pos.ne',
              (ht_rpow_pos α₀).ne']
        _ ≤ C_ly * M_G' / (-A₀) * t ^ (-α₀) := by gcongr
    have hly_y1 := hly_bd y₁ hy₁_ge
    have hly_y2 := hly_bd y₂ (hy₁_ge.trans hy₁₂)
    by_cases hsmall : |α - αHat| * Real.log t ≤ 1
    · have hbd := abs_mittagLefflerOne_neg_sub_of_le hα0 hα1 hy₁_pos hy₁₂
      have hratio : (y₂ - y₁) / y₁ ≤ Real.exp 1 * (|α - αHat| * Real.log t) := by
        have hy_div : (y₂ - y₁) / y₁ = Real.exp (|α - αHat| * Real.log t) - 1 := by
          have hgap : max α αHat - min α αHat = |α - αHat| := by
            rw [max_sub_min_eq_abs, abs_sub_comm]
          dsimp only [y₁, y₂]
          rw [← mul_sub, mul_div_mul_left _ _ (by linarith : (-AHat) ≠ 0),
            sub_div, div_self (ht_rpow_pos _).ne', ← Real.rpow_sub ht0, hgap,
            Real.rpow_def_of_pos ht0, mul_comm (Real.log t)]
        rw [hy_div]
        have hexp_bound : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → Real.exp u - 1 ≤ Real.exp 1 * u :=
            fun u hu0 hu1 ↦ by
          have h_mvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
            (f := Real.exp) (s := Icc 0 1) (fun x _ ↦ Real.differentiableAt_exp)
            (fun x hx ↦ by
              rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
              exact Real.exp_le_exp.mpr hx.2)
            (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨hu0, hu1⟩
          rw [Real.exp_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero,
            abs_of_nonneg hu0, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hu0))] at h_mvt
          exact h_mvt
        exact hexp_bound (|α - αHat| * Real.log t)
          (mul_nonneg (abs_nonneg _) (Real.log_nonneg ht)) hsmall
      have hcos_inv : 2 / (1 + Real.cos (π * α)) ≤ 2 / (1 + Real.cos (π * α₁)) :=
        div_le_div_of_nonneg_left zero_le_two hc₁ hcos_ge
      have hlog_t := hlog_div t ht
      rw [Real.rpow_neg ht0.le] at hly_y1
      have hml_y1_nn : 0 ≤ mittagLefflerOne α (-y₁) := by
        rw [mittagLefflerOne_def]; exact (mittagLeffler_neg_pos hα0 hα1.le hα1.le hy₁_pos.le).le
      have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht
      calc |mittagLefflerOne α (-y₂) - mittagLefflerOne α (-y₁)|
          ≤ (2 / (1 + Real.cos (π * α))) * ((y₂ - y₁) / y₁) * mittagLefflerOne α (-y₁) := hbd
        _ ≤ (2 / (1 + Real.cos (π * α₁))) * (Real.exp 1 * (|α - αHat| * Real.log t)) *
              (C_ly * M_G' / (-A₀) * (t ^ α₀)⁻¹) := by
            refine mul_le_mul (mul_le_mul hcos_inv hratio
              (div_nonneg (sub_nonneg.mpr hy₁₂) hy₁_pos.le) (by positivity)) hly_y1 hml_y1_nn
              (by positivity)
        _ = (2 / (1 + Real.cos (π * α₁))) * (C_ly * M_G' / (-A₀)) * Real.exp 1 *
              (Real.log t / t ^ α₀) * |α - αHat| := by ring
        _ ≤ (2 / (1 + Real.cos (π * α₁))) * (C_ly * M_G' / (-A₀)) * Real.exp 1 *
              (Real.exp 1 * α₀)⁻¹ * |α - αHat| := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlog_t (by positivity)) (abs_nonneg _)
        _ ≤ K_t2 * |α - αHat| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    · push Not at hsmall
      have hlog_pos : 0 < Real.log t := by
        by_contra hle; push Not at hle
        have : |α - αHat| * Real.log t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) hle
        linarith
      have hinv_log : (Real.log t)⁻¹ < |α - αHat| := by
        rw [inv_lt_iff_one_lt_mul₀ hlog_pos]; simpa [mul_comm] using hsmall
      have hpos1 : 0 < mittagLefflerOne α (-y₁) := by
        rw [mittagLefflerOne_def]; exact mittagLeffler_neg_pos hα0 hα1.le hα1.le hy₁_pos.le
      have hpos2 : 0 < mittagLefflerOne α (-y₂) := by
        rw [mittagLefflerOne_def]
        exact mittagLeffler_neg_pos hα0 hα1.le hα1.le (hy₁_pos.le.trans hy₁₂)
      have hlog_t := hlog_div t ht
      have hpow_le_log : t ^ (-α₀) ≤ (Real.exp 1 * α₀)⁻¹ * |α - αHat| := by
        rw [Real.rpow_neg ht0.le]
        calc (t ^ α₀)⁻¹ = (Real.log t / t ^ α₀) * (Real.log t)⁻¹ := by
              field_simp [hlog_pos.ne']
          _ ≤ (Real.exp 1 * α₀)⁻¹ * |α - αHat| :=
              mul_le_mul hlog_t hinv_log.le (inv_nonneg.mpr hlog_pos.le) (by positivity)
      calc |mittagLefflerOne α (-y₂) - mittagLefflerOne α (-y₁)|
          ≤ |mittagLefflerOne α (-y₂)| + |mittagLefflerOne α (-y₁)| := abs_sub _ _
        _ = mittagLefflerOne α (-y₂) + mittagLefflerOne α (-y₁) := by
            rw [abs_of_pos hpos2, abs_of_pos hpos1]
        _ ≤ C_ly * M_G' / (-A₀) * t ^ (-α₀) + C_ly * M_G' / (-A₀) * t ^ (-α₀) :=
            add_le_add hly_y2 hly_y1
        _ = (2 * C_ly * M_G' / (-A₀)) * t ^ (-α₀) := by ring
        _ ≤ (2 * C_ly * M_G' / (-A₀)) * ((Real.exp 1 * α₀)⁻¹ * |α - αHat|) :=
            mul_le_mul_of_nonneg_left hpow_le_log (by positivity)
        _ = (2 * C_ly * M_G' / (-A₀) * (Real.exp 1 * α₀)⁻¹) * |α - αHat| := by ring
        _ ≤ K_t2 * |α - αHat| := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  -- Step 3: |E_α(AHat t^αHat) - E_αHat(AHat t^αHat)| ≤ C_al * |α - αHat|
  have hstep3 :
      |mittagLefflerOne α (AHat * t ^ αHat) - mittagLefflerOne αHat (AHat * t ^ αHat)| ≤
      C_al * |α - αHat| := by
    have hξ : 0 ≤ (-AHat) * t ^ αHat := mul_nonneg (by linarith) (ht_rpow_pos αHat).le
    have := hal α hα αHat hαHat ((-AHat) * t ^ αHat) hξ
    simpa [show -((-AHat) * t ^ αHat) = AHat * t ^ αHat by ring] using this
  -- Combine all three steps:
  calc |mittagLefflerOne α (A * t ^ α) - mittagLefflerOne αHat (AHat * t ^ αHat)|
      ≤ |mittagLefflerOne α (A * t ^ α) - mittagLefflerOne α (AHat * t ^ α)| +
          |mittagLefflerOne α (AHat * t ^ α) - mittagLefflerOne α (AHat * t ^ αHat)| +
          |mittagLefflerOne α (AHat * t ^ αHat) - mittagLefflerOne αHat (AHat * t ^ αHat)| := by
        have htri1 := abs_sub_le (mittagLefflerOne α (A * t ^ α))
          (mittagLefflerOne α (AHat * t ^ α)) (mittagLefflerOne αHat (AHat * t ^ αHat))
        have htri2 := abs_sub_le (mittagLefflerOne α (AHat * t ^ α))
          (mittagLefflerOne α (AHat * t ^ αHat)) (mittagLefflerOne αHat (AHat * t ^ αHat))
        linarith
    _ ≤ K_A * |A - AHat| + K_t2 * |α - αHat| + C_al * |α - αHat| := by
        gcongr
    _ = K_A * |A - AHat| + (K_t2 + C_al) * |α - αHat| := by ring
    _ ≤ C * |A - AHat| + C * |α - αHat| := by
        have hK_A_le : K_A ≤ C := (le_max_left _ _).trans (by linarith)
        have hK_t_le : K_t2 + C_al ≤ C := (le_max_right _ _).trans (by linarith)
        gcongr
    _ = C * (|A - AHat| + |α - αHat|) := by ring

/-! ### Concrete Witness and Sharpness Counterexample -/

/-- Concrete evaluation witness at $\alpha = 1$, $\xi = 1$:
$\lvert E_1(-1) - 1 + 1 / \Gamma(2) \rvert = e^{-1} \le 1 / \Gamma(3) = 1 / 2$. -/
theorem abs_mittagLefflerOne_one_neg_one_remainder_witness :
    |mittagLefflerOne 1 (-1) - 1 + 1 / Real.Gamma (1 + 1)| = Real.exp (-1) ∧
      Real.exp (-1) ≤ 1 ^ 2 / Real.Gamma (2 * 1 + 1) := by
  have hG2 : Real.Gamma (1 + 1 : ℝ) = 1 := by
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hG3 : Real.Gamma (2 * 1 + 1 : ℝ) = 2 := by
    rw [show (2 : ℝ) * 1 + 1 = 2 + 1 by norm_num, Real.Gamma_add_one two_ne_zero,
      show (2 : ℝ) = 1 + 1 by norm_num, hG2]; norm_num
  have heq : |mittagLefflerOne 1 (-1) - 1 + 1 / Real.Gamma (1 + 1)| = Real.exp (-1) := by
    rw [mittagLefflerOne_one, hG2, div_one, sub_add_cancel, abs_of_pos (Real.exp_pos (-1))]
  refine ⟨heq, ?_⟩
  simpa only [heq] using abs_mittagLefflerOne_neg_sub_one_add_le (α := 1) (ξ := 1)
    one_pos le_rfl zero_le_one

/-- Sharpness witness for the negative-drift condition $A < 0$: at $\alpha = 1$, $E_1(A t)$
grows exponentially when $A > 0$, so no $t$-uniform bound on
$\lvert E_1(A t) - E_1(\hat A t) \rvert$ exists across $t \ge 1$ for $A \neq \hat A$ positive. -/
theorem not_exists_uniform_mittagLefflerOne_pos_diff_bound :
    ¬ ∃ C > 0, ∀ t : ℝ, 1 ≤ t →
      |mittagLefflerOne 1 (2 * t ^ (1 : ℝ)) - mittagLefflerOne 1 (1 * t ^ (1 : ℝ))| ≤
        C * (|(2 : ℝ) - 1| + |(1 : ℝ) - 1|) := by
  rintro ⟨C, hC, hbd⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.log (C + 2) + 1)
  have ht : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hspec := hbd ((n : ℝ) + 1) ht
  simp only [Real.rpow_one, mittagLefflerOne_one, one_mul, sub_self, abs_zero, add_zero,
    show |(2 : ℝ) - 1| = 1 by norm_num, mul_one] at hspec
  have hgt : C + 1 < Real.exp (2 * ((n : ℝ) + 1)) - Real.exp ((n : ℝ) + 1) := by
    have hexp_n : C + 2 < Real.exp ((n : ℝ) + 1) := by
      have hC2 : 0 < C + 2 := by positivity
      rw [← Real.exp_log hC2]
      exact Real.exp_lt_exp.mpr (by linarith)
    have hexp_pos : 1 < Real.exp ((n : ℝ) + 1) := Real.one_lt_exp_iff.mpr (by positivity)
    have hsq : Real.exp (2 * ((n : ℝ) + 1)) = Real.exp ((n : ℝ) + 1) * Real.exp ((n : ℝ) + 1) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsq]
    nlinarith
  have hpos_sub : 0 ≤ Real.exp (2 * ((n : ℝ) + 1)) - Real.exp ((n : ℝ) + 1) := by linarith
  rw [abs_of_nonneg hpos_sub] at hspec
  linarith

end Real
