module

public import PaperLib.Analysis.LaplaceTransform.ExponentialConvex.BilateralStieltjes
public import PaperLib.Analysis.LaplaceTransform.ExponentialConvex.Defs
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Bilateral Laplace–Stieltjes Convergence and Tail Decay in Vertical Strips

This module defines the improper bilateral Riemann–Stieltjes Laplace convergence predicates
`BilateralLaplace.HasBilateralLaplace` and `BilateralLaplace.HasBilateralLaplaceOnStrip`, links
them to `complexTwoSidedLaplace` and `StieltjesFunction`, and establishes half-line integral
convergence and exponential tail decay at $\pm\infty$ (Widder, *The Laplace Transform*,
Chapter II).

## Main declarations

- `BilateralLaplace.HasBilateralLaplace`, `BilateralLaplace.HasBilateralLaplaceOnStrip`,
  `BilateralLaplace.hasBilateralLaplace_reflect_iff`: bilateral Riemann–Stieltjes Laplace
  convergence predicates and reflection symmetry.
- `BilateralLaplace.HasBilateralLaplace.exists_tendsto_atTop_atBot`,
  `BilateralLaplace.hasBilateralLaplace_stieltjesFunction_of_integrable`,
  `BilateralLaplace.hasBilateralLaplace_of_monotone_of_integrable`,
  `BilateralLaplace.hasBilateralLaplace_stieltjesOfMeasure_of_integrable`,
  `BilateralLaplace.isTwoSidedLaplaceRepresentingMeasure_hasBilateralLaplaceOnStrip`,
  `BilateralLaplace.hasBilateralLaplace_of_isTwoSidedLaplaceRepresentingMeasure`: half-line limit
  existence and equivalence with two-sided Laplace Borel measures.
- `BilateralLaplace.HasBilateralLaplace.exists_bound_riemannStieltjesCExp_Ici`,
  `BilateralLaplace.HasBilateralLaplace.exists_bound_riemannStieltjesCExp_Iic`,
  `BilateralLaplace.locallyIntegrable_riemannStieltjesCExp`: uniform bounds and local
  integrability of the half-line primitive $\beta(t) = \int_0^t e^{-c u}\,d\mu(u)$.
- `BilateralLaplace.HasBilateralLaplace.tendsto_atBot_of_pos`,
  `BilateralLaplace.HasBilateralLaplace.tendsto_cexp_sub_limUnder_atBot_of_pos`,
  `BilateralLaplace.HasBilateralLaplace.tendsto_cexp_sub_limUnder_atTop_of_pos`,
  `BilateralLaplace.HasBilateralLaplace.bounded_cexp_sub_limUnder_of_pos`,
  `BilateralLaplace.HasBilateralLaplace.tendsto_atTop_of_neg`,
  `BilateralLaplace.HasBilateralLaplace.tendsto_cexp_sub_limUnder_atBot_of_neg`,
  `BilateralLaplace.HasBilateralLaplace.tendsto_cexp_sub_limUnder_atTop_of_neg`,
  `BilateralLaplace.HasBilateralLaplace.bounded_cexp_sub_limUnder_of_neg`: Widder's limit
  existence at $-\infty$ / $+\infty$ and exponential tail bounds for positive and negative real
  abscissae.

## References

* João Fontinha, Jorge Buescu, Jaouen Ramalho, *Laplace measure transitions and ghosts for
  meromorphic functions*, arXiv:2604.04162 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology Complex Interval NNReal ENNReal

namespace BilateralLaplace

private lemma locallyIntegrable_intervalIntegrable {f : ℝ → ℂ}
    (hf : LocallyIntegrable f volume) (a b : ℝ) : IntervalIntegrable f volume a b :=
  (hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable

/-- The bilateral Riemann–Stieltjes Laplace integral of $\mu : \mathbb{R} \to \mathbb{C}$
converges at $s \in \mathbb{C}$ to $L \in \mathbb{C}$ if
$\int_A^B e^{-s t}\,d\mu(t) \to L$ as $A \to -\infty$ and $B \to +\infty$ independently. -/
def HasBilateralLaplace (μ : ℝ → ℂ) (s L : ℂ) : Prop :=
  Tendsto (fun p : ℝ × ℝ ↦ riemannStieltjesCExp μ s p.1 p.2) (atBot ×ˢ atTop) (𝓝 L)

/-- Definitional characterization of `BilateralLaplace.HasBilateralLaplace`. -/
@[simp, grind =]
theorem hasBilateralLaplace_iff (μ : ℝ → ℂ) (s L : ℂ) :
    HasBilateralLaplace μ s L ↔
      Tendsto (fun p : ℝ × ℝ ↦ riemannStieltjesCExp μ s p.1 p.2) (atBot ×ˢ atTop) (𝓝 L) :=
  Iff.rfl

/-- `F` is the bilateral Laplace–Stieltjes transform of `μ` on the open vertical strip
$\{s \in \mathbb{C} : a < \mathrm{Re}\,s < b\}$. -/
def HasBilateralLaplaceOnStrip (μ : ℝ → ℂ) (a b : EReal) (F : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, a < (s.re : EReal) → (s.re : EReal) < b → HasBilateralLaplace μ s (F s)

/-- Definitional characterization of `BilateralLaplace.HasBilateralLaplaceOnStrip`. -/
@[simp, grind =]
theorem hasBilateralLaplaceOnStrip_iff (μ : ℝ → ℂ) (a b : EReal) (F : ℂ → ℂ) :
    HasBilateralLaplaceOnStrip μ a b F ↔
      ∀ s : ℂ, a < (s.re : EReal) → (s.re : EReal) < b → HasBilateralLaplace μ s (F s) :=
  Iff.rfl

/-- Uniqueness of the limit of `BilateralLaplace.HasBilateralLaplace`. -/
theorem HasBilateralLaplace.unique {μ : ℝ → ℂ} {s L₁ L₂ : ℂ}
    (h₁ : HasBilateralLaplace μ s L₁) (h₂ : HasBilateralLaplace μ s L₂) : L₁ = L₂ :=
  tendsto_nhds_unique
    ((hasBilateralLaplace_iff _ _ _).1 h₁) ((hasBilateralLaplace_iff _ _ _).1 h₂)

/-- Evaluation of `BilateralLaplace.HasBilateralLaplaceOnStrip` at an interior point. -/
theorem HasBilateralLaplaceOnStrip.apply {μ : ℝ → ℂ} {a b : EReal} {F : ℂ → ℂ}
    (hF : HasBilateralLaplaceOnStrip μ a b F) {s : ℂ} (ha : a < (s.re : EReal))
    (hb : (s.re : EReal) < b) : HasBilateralLaplace μ s (F s) :=
  (hasBilateralLaplaceOnStrip_iff _ _ _ _).1 hF s ha hb

/-- Reflection symmetry for `BilateralLaplace.HasBilateralLaplace`: replacing $\mu(t)$ by
$-\mu(-t)$ negates the Laplace variable $s$. -/
theorem hasBilateralLaplace_reflect_iff (μ : ℝ → ℂ) (s L : ℂ) :
    HasBilateralLaplace (fun t ↦ -μ (-t)) (-s) L ↔ HasBilateralLaplace μ s L := by
  have hmap : Tendsto (fun p : ℝ × ℝ ↦ (-p.2, -p.1)) (atBot ×ˢ atTop) (atBot ×ˢ atTop) :=
    (tendsto_neg_atTop_atBot.comp tendsto_snd).prodMk (tendsto_neg_atBot_atTop.comp tendsto_fst)
  refine ⟨fun h ↦ (h.comp hmap).congr fun p ↦ ?_, fun h ↦ (h.comp hmap).congr fun p ↦ ?_⟩
  · dsimp; rw [riemannStieltjesCExp_reflect, neg_neg, neg_neg, neg_neg]
  · dsimp; rw [riemannStieltjesCExp_reflect, neg_neg]

private lemma cauchy_atTop_atBot_of_sub_tendsto {β : ℝ → ℂ} {L : ℂ}
    (htend : Tendsto (fun p : ℝ × ℝ ↦ β p.2 - β p.1) (atBot ×ˢ atTop) (𝓝 L)) :
    Cauchy (map β atTop) ∧ Cauchy (map β atBot) := by
  refine ⟨Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩,
      Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩⟩
  · obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 (htend (Metric.ball_mem_nhds L (half_pos hε)))
    obtain ⟨A₀, hA₀⟩ := mem_atBot_sets.1 hU; obtain ⟨B₀, hB₀⟩ := mem_atTop_sets.1 hV
    refine ⟨β '' Ici B₀, image_mem_map (Ici_mem_atTop B₀), ?_⟩
    rintro _ ⟨B₁, hB₁, rfl⟩ _ ⟨B₂, hB₂, rfl⟩
    have h1 : dist (β B₁ - β A₀) L < ε / 2 := hUV (Set.mk_mem_prod (hA₀ A₀ le_rfl) (hB₀ B₁ hB₁))
    have h2 : dist (β B₂ - β A₀) L < ε / 2 := hUV (Set.mk_mem_prod (hA₀ A₀ le_rfl) (hB₀ B₂ hB₂))
    rw [dist_eq_norm] at h1 h2 ⊢
    rw [show β B₁ - β B₂ = (β B₁ - β A₀ - L) - (β B₂ - β A₀ - L) by ring]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  · obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 (htend (Metric.ball_mem_nhds L (half_pos hε)))
    obtain ⟨A₀, hA₀⟩ := mem_atBot_sets.1 hU; obtain ⟨B₀, hB₀⟩ := mem_atTop_sets.1 hV
    refine ⟨β '' Iic A₀, image_mem_map (Iic_mem_atBot A₀), ?_⟩
    rintro _ ⟨A₁, hA₁, rfl⟩ _ ⟨A₂, hA₂, rfl⟩
    have h1 : dist (β B₀ - β A₁) L < ε / 2 := hUV (Set.mk_mem_prod (hA₀ A₁ hA₁) (hB₀ B₀ le_rfl))
    have h2 : dist (β B₀ - β A₂) L < ε / 2 := hUV (Set.mk_mem_prod (hA₀ A₂ hA₂) (hB₀ B₀ le_rfl))
    rw [dist_eq_norm] at h1 h2 ⊢
    rw [show β A₁ - β A₂ = (β B₀ - β A₂ - L) - (β B₀ - β A₁ - L) by ring]
    exact (norm_sub_le _ _).trans_lt (by linarith)

/-- If the bilateral Laplace–Stieltjes integral of a locally bounded-variation function $\mu$
converges at $s$ to $L$, then both half-line integrals converge with difference $L$. -/
theorem HasBilateralLaplace.exists_tendsto_atTop_atBot {μ : ℝ → ℂ} {s L : ℂ}
    (hμ : LocallyBoundedVariationOn μ univ) (hL : HasBilateralLaplace μ s L) :
    ∃ Lp Lm : ℂ,
      Tendsto (fun B : ℝ ↦ riemannStieltjesCExp μ s 0 B) atTop (𝓝 Lp) ∧
        Tendsto (fun A : ℝ ↦ riemannStieltjesCExp μ s 0 A) atBot (𝓝 Lm) ∧ Lp - Lm = L := by
  let β : ℝ → ℂ := fun t ↦ riemannStieltjesCExp μ s 0 t
  have htend : Tendsto (fun p : ℝ × ℝ ↦ β p.2 - β p.1) (atBot ×ˢ atTop) (𝓝 L) :=
    hL.congr fun p ↦ by
      have h1 := riemannStieltjesCExp_add (s := s) (hμ.intervalIntegrable p.1 0)
        (hμ.intervalIntegrable 0 p.2)
      rw [← h1, riemannStieltjesCExp_swap μ s 0 p.1]; simp only [β]; ring
  have hc := cauchy_atTop_atBot_of_sub_tendsto htend
  obtain ⟨Lp, hLp⟩ := CompleteSpace.complete hc.1
  obtain ⟨Lm, hLm⟩ := CompleteSpace.complete hc.2
  exact ⟨Lp, Lm, hLp, hLm, tendsto_nhds_unique
    ((Filter.Tendsto.comp hLp tendsto_snd).sub (Filter.Tendsto.comp hLm tendsto_fst)) htend⟩

/-- If `S : StieltjesFunction ℝ` integrates $e^{-(\mathrm{Re}\,s) t}$, then its bilateral
Riemann–Stieltjes Laplace integral converges to `complexTwoSidedLaplace S.measure s`. -/
theorem hasBilateralLaplace_stieltjesFunction_of_integrable (S : StieltjesFunction ℝ)
    {s : ℂ} (hint : Integrable (fun t : ℝ ↦ Real.exp (-s.re * t)) S.measure) :
    HasBilateralLaplace (fun t ↦ (S t : ℂ)) s (complexTwoSidedLaplace S.measure s) := by
  rw [hasBilateralLaplace_iff, complexTwoSidedLaplace_apply]
  have hintC : Integrable (fun t : ℝ ↦ Complex.exp (-s * t)) S.measure :=
    Integrable.mono' hint (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-s * t)).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by rw [Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re])
  have hlim : ∀ᵐ t ∂S.measure, Tendsto (fun p : ℝ × ℝ ↦
      (Ioc p.1 p.2).indicator (fun x ↦ Complex.exp (-s * x)) t)
      (atBot ×ˢ atTop) (𝓝 (Complex.exp (-s * t))) := by
    refine Eventually.of_forall fun t ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_fst.eventually (eventually_lt_atBot t)).and
      (tendsto_snd.eventually (eventually_ge_atTop t))] with p hp
    exact (Set.indicator_of_mem (Set.mem_Ioc.2 hp) (fun x ↦ Complex.exp (-s * x))).symm
  have htend_int : Tendsto
      (fun p : ℝ × ℝ ↦ ∫ t in Ioc p.1 p.2, Complex.exp (-s * t) ∂S.measure)
      (atBot ×ˢ atTop) (𝓝 (∫ t : ℝ, Complex.exp (-s * t) ∂S.measure)) := by
    simp_rw [← integral_indicator measurableSet_Ioc]
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ Real.exp (-s.re * t))
      (Eventually.of_forall fun p ↦ hintC.aestronglyMeasurable.indicator measurableSet_Ioc)
      (Eventually.of_forall fun p ↦ Eventually.of_forall fun t ↦ ?_) hint hlim
    by_cases ht : t ∈ Ioc p.1 p.2
    · rw [Set.indicator_of_mem ht, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
    · rw [Set.indicator_of_notMem ht, norm_zero]; exact (Real.exp_pos _).le
  refine htend_int.congr' ?_
  filter_upwards [(tendsto_fst.eventually (eventually_le_atBot 0)).and
    (tendsto_snd.eventually (eventually_ge_atTop 0))] with p hp
  exact (riemannStieltjesCExp_stieltjesFunction_eq S s (hp.1.trans hp.2)).symm

private lemma tendsto_setIntegral_singleton_exp_tail {M : Measure ℝ} {σ : ℝ}
    (hint : Integrable (fun x : ℝ ↦ Real.exp (-σ * x)) M) {s : ℝ → Set ℝ}
    (hs_meas : ∀ t, MeasurableSet (s t)) (hs_sing : ∀ t, {t} ⊆ s t)
    {l : Filter ℝ} [l.IsCountablyGenerated] (hl : ∀ x : ℝ, ∀ᶠ t in l, x ∉ s t) :
    Tendsto (fun t : ℝ ↦ ∫ x in ({t} : Set ℝ), Real.exp (-σ * x) ∂M) l (𝓝 0) := by
  have hlim : ∀ᵐ x ∂M, Tendsto (fun t : ℝ ↦ (s t).indicator (fun y ↦ Real.exp (-σ * y)) x)
      l (𝓝 (0 : ℝ)) := by
    refine Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [hl x] with t ht; exact (Set.indicator_of_notMem ht _).symm
  have htail : Tendsto (fun t : ℝ ↦ ∫ x : ℝ, (s t).indicator (fun y ↦ Real.exp (-σ * y)) x ∂M)
      l (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂M)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ Real.exp (-σ * x))
      (Eventually.of_forall fun t ↦ hint.aestronglyMeasurable.indicator (hs_meas t))
      (Eventually.of_forall fun t ↦ Eventually.of_forall fun x ↦ ?_) hint hlim
    by_cases hx : x ∈ s t
    · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (Real.exp_pos _).le]
    · rw [Set.indicator_of_notMem hx, norm_zero]; exact (Real.exp_pos _).le
  rw [integral_zero] at htail
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (htail.congr fun t ↦ integral_indicator (hs_meas t))
    (fun t ↦ setIntegral_nonneg (measurableSet_singleton t) fun _ _ ↦ (Real.exp_pos _).le)
    fun t ↦ setIntegral_mono_set (hint.integrableOn (s := s t))
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) (Eventually.of_forall (hs_sing t))

/-- For any monotone function $g : \mathbb{R} \to \mathbb{R}$, if $e^{-(\mathrm{Re}\,s) t}$ is
integrable against `hg.stieltjesFunction.measure`, then the bilateral Riemann–Stieltjes Laplace
transform of $g$ converges at $s$ to `complexTwoSidedLaplace hg.stieltjesFunction.measure s`. -/
theorem hasBilateralLaplace_of_monotone_of_integrable {g : ℝ → ℝ} (hg : Monotone g)
    {s : ℂ} (hint : Integrable (fun t : ℝ ↦ Real.exp (-s.re * t)) hg.stieltjesFunction.measure) :
    HasBilateralLaplace (fun t ↦ (g t : ℂ)) s
      (complexTwoSidedLaplace hg.stieltjesFunction.measure s) := by
  let S := hg.stieltjesFunction
  have hS := hasBilateralLaplace_stieltjesFunction_of_integrable S hint
  have hae : (fun t : ℝ ↦ (g t : ℂ)) =ᵐ[volume] fun t : ℝ ↦ (S t : ℂ) := by
    filter_upwards [compl_mem_ae_iff.2 (hg.countable_not_continuousAt.measure_zero volume)]
      with t ht
    have hcont : ContinuousAt g t := by simpa using ht
    simp only [S, Monotone.stieltjesFunction_eq, hcont.continuousWithinAt.rightLim_eq]
  have hdiff_eq : ∀ A B : ℝ,
      riemannStieltjesCExp (fun t ↦ (g t : ℂ)) s A B =
        riemannStieltjesCExp (fun t ↦ (S t : ℂ)) s A B +
          (Complex.exp (-s * B) * ((g B : ℂ) - (S B : ℂ)) -
            Complex.exp (-s * A) * ((g A : ℂ) - (S A : ℂ))) := fun A B ↦ by
    have hint_eq : ∫ t in A..B, Complex.exp (-s * t) * (g t : ℂ) =
        ∫ t in A..B, Complex.exp (-s * t) * (S t : ℂ) :=
      intervalIntegral.integral_congr_ae <| by filter_upwards [hae] with t ht _; rw [ht]
    simp only [riemannStieltjesCExp_apply, hint_eq]; ring
  have hbound : ∀ t : ℝ,
      ‖Complex.exp (-s * t) * ((g t : ℂ) - (S t : ℂ))‖ ≤
        ∫ x in ({t} : Set ℝ), Real.exp (-s.re * x) ∂S.measure := fun t ↦ by
    have hle1 : g t ≤ S t := hg.le_rightLim le_rfl
    have hle2 : Function.leftLim g t ≤ g t := hg.leftLim_le le_rfl
    have hleft : Function.leftLim (S : ℝ → ℝ) t = Function.leftLim g t := by
      rw [show (S : ℝ → ℝ) = Function.rightLim g from funext fun x ↦ hg.stieltjesFunction_eq x]
      exact _root_.leftLim_rightLim (hg.tendsto_leftLim t)
    have hsing : S.measure.real {t} = S t - Function.leftLim g t := by
      rw [Measure.real, S.measure_singleton, hleft,
        ENNReal.toReal_ofReal (sub_nonneg.2 (hle2.trans hle1))]
    have hnorm : ‖(g t : ℂ) - (S t : ℂ)‖ = S t - g t := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 hle1)]
    rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, hnorm,
      integral_singleton, smul_eq_mul, mul_comm (S.measure.real {t})]
    exact mul_le_mul_of_nonneg_left (by linarith [hsing]) (Real.exp_pos _).le
  have hB : Tendsto (fun t : ℝ ↦ Complex.exp (-s * t) * ((g t : ℂ) - (S t : ℂ))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _) hbound <|
      tendsto_setIntegral_singleton_exp_tail hint (fun _ ↦ measurableSet_Ici)
        (fun t _ ht ↦ (mem_singleton_iff.1 ht).ge)
        (fun x ↦ (eventually_gt_atTop x).mono fun _ ht ↦ by simp; linarith)
  have hA : Tendsto (fun t : ℝ ↦ Complex.exp (-s * t) * ((g t : ℂ) - (S t : ℂ))) atBot (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _) hbound <|
      tendsto_setIntegral_singleton_exp_tail hint (fun _ ↦ measurableSet_Iic)
        (fun t _ ht ↦ (mem_singleton_iff.1 ht).le)
        (fun x ↦ (eventually_lt_atBot x).mono fun _ ht ↦ by simp; linarith)
  have hcomb := hS.add ((hB.comp tendsto_snd).sub (hA.comp tendsto_fst))
  rw [sub_zero, add_zero] at hcomb
  exact hcomb.congr fun p ↦ (hdiff_eq p.1 p.2).symm

/-- For any locally finite Borel measure $M$ on $\mathbb{R}$, if $e^{-(\mathrm{Re}\,s) t}$ is
$M$-integrable, then the bilateral Riemann–Stieltjes Laplace transform of `stieltjesOfMeasure M`
converges at $s$ to `complexTwoSidedLaplace M s`. -/
theorem hasBilateralLaplace_stieltjesOfMeasure_of_integrable (M : Measure ℝ)
    [IsLocallyFiniteMeasure M] {s : ℂ}
    (hint : Integrable (fun t : ℝ ↦ Real.exp (-s.re * t)) M) :
    HasBilateralLaplace (fun t ↦ (stieltjesOfMeasure M t : ℂ)) s (complexTwoSidedLaplace M s) := by
  have h := hasBilateralLaplace_stieltjesFunction_of_integrable (stieltjesOfMeasure M)
    (by simpa [measure_stieltjesOfMeasure] using hint)
  simpa [measure_stieltjesOfMeasure] using h

/-- Any locally finite measure $M$ representing $f$ as a two-sided Laplace transform on
$(0, \infty)$ gives a bilateral Laplace–Stieltjes transform of `stieltjesOfMeasure M` on
$\{s \in \mathbb{C} : 0 < \mathrm{Re}\,s\}$ converging to `complexTwoSidedLaplace M`. -/
theorem isTwoSidedLaplaceRepresentingMeasure_hasBilateralLaplaceOnStrip {f : ℝ → ℂ}
    {M : Measure ℝ} [IsLocallyFiniteMeasure M]
    (hM : IsTwoSidedLaplaceRepresentingMeasure f M) :
    HasBilateralLaplaceOnStrip (fun t ↦ (stieltjesOfMeasure M t : ℂ)) 0 ⊤
      (complexTwoSidedLaplace M) := fun s hs0 _ ↦
  hasBilateralLaplace_stieltjesOfMeasure_of_integrable M (hM.integrable (by simpa using hs0))

/-- Evaluation at positive real arguments for a representing two-sided Laplace measure. -/
theorem hasBilateralLaplace_of_isTwoSidedLaplaceRepresentingMeasure {f : ℝ → ℂ}
    {M : Measure ℝ} [IsLocallyFiniteMeasure M]
    (hM : IsTwoSidedLaplaceRepresentingMeasure f M) {t : ℝ} (ht : 0 < t) :
    HasBilateralLaplace (fun u ↦ (stieltjesOfMeasure M u : ℂ)) (t : ℂ) (f t) := by
  rw [hM.apply_eq ht, ← complexTwoSidedLaplace_ofReal]
  exact hasBilateralLaplace_stieltjesOfMeasure_of_integrable M (hM.integrable ht)

/-! ### Widder Chapter II: Half-Line Bounds and Exponential Tail Decay -/

private lemma norm_le_on_Icc_of_locallyBoundedVariationOn {μ : ℝ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ) {a b : ℝ} (hab : a ≤ b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, ‖μ t‖ ≤ M := by
  have hbv : BoundedVariationOn μ (Icc a b) := by
    simpa only [univ_inter] using hμ a b (mem_univ a) (mem_univ b)
  refine ⟨‖μ a‖ + (eVariationOn μ (Icc a b)).toReal, by positivity, fun t ht ↦ ?_⟩
  have hdist := hbv.dist_le ht ⟨le_rfl, hab⟩
  rw [dist_eq_norm] at hdist
  calc ‖μ t‖ = ‖(μ t - μ a) + μ a‖ := by ring_nf
    _ ≤ ‖μ t - μ a‖ + ‖μ a‖ := norm_add_le _ _
    _ ≤ ‖μ a‖ + (eVariationOn μ (Icc a b)).toReal := by linarith

private lemma norm_riemannStieltjesCExp_le_on_Icc {μ : ℝ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ) (c : ℂ) {a b : ℝ} (_hab : a ≤ b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, ‖riemannStieltjesCExp μ c 0 t‖ ≤ M := by
  let lo := min 0 a; let hi := max 0 b
  have hhl : 0 ≤ hi - lo := sub_nonneg.2 ((min_le_left 0 a).trans (le_max_left 0 b))
  obtain ⟨Mμ, hMμ0, hMμ⟩ := norm_le_on_Icc_of_locallyBoundedVariationOn hμ
    ((min_le_left 0 a).trans (le_max_left 0 b))
  let K : ℝ := Real.exp (|c.re| * max |lo| |hi|)
  have hK : ∀ u ∈ Icc lo hi, Real.exp (-c.re * u) ≤ K := fun u hu ↦
    Real.exp_le_exp.2 <| (le_abs_self _).trans <| by
      rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left
        (abs_le_max_abs_abs hu.1 hu.2) (abs_nonneg _)
  refine ⟨K * Mμ + ‖μ 0‖ + ‖c‖ * ((hi - lo) * (K * Mμ)), by positivity, fun t ht ↦ ?_⟩
  have ht_sub : t ∈ Icc lo hi := ⟨(min_le_right 0 a).trans ht.1, ht.2.trans (le_max_right 0 b)⟩
  have h0_sub : (0 : ℝ) ∈ Icc lo hi := ⟨min_le_left 0 a, le_max_left 0 b⟩
  have hbd : ∀ u ∈ Icc lo hi, ‖Complex.exp (-c * u) * μ u‖ ≤ K * Mμ := fun u hu ↦ by
    rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
    exact mul_le_mul (hK u hu) (hMμ u hu) (norm_nonneg _) (by positivity)
  have hmem : ∀ u ∈ uIcc 0 t, u ∈ Icc lo hi := fun u hu ↦ by
    rcases le_total 0 t with h0t | ht0
    · rw [uIcc_of_le h0t] at hu; exact ⟨h0_sub.1.trans hu.1, hu.2.trans ht_sub.2⟩
    · rw [uIcc_of_ge ht0] at hu; exact ⟨ht_sub.1.trans hu.1, hu.2.trans h0_sub.2⟩
  have hint_norm : ‖∫ u in (0 : ℝ)..t, Complex.exp (-c * u) * μ u‖ ≤ (hi - lo) * (K * Mμ) := by
    have hdist : |t - 0| ≤ hi - lo := by
      rw [sub_zero, abs_le]
      exact ⟨by linarith [ht_sub.1, h0_sub.2], by linarith [ht_sub.2, h0_sub.1]⟩
    calc ‖∫ u in (0 : ℝ)..t, Complex.exp (-c * u) * μ u‖ ≤ (K * Mμ) * |t - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const
            fun u hu ↦ hbd u (hmem u (uIoc_subset_uIcc hu))
      _ ≤ (hi - lo) * (K * Mμ) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hdist (by positivity)
  rw [riemannStieltjesCExp_apply]
  have hb0 : ‖Complex.exp (-c * (0 : ℝ)) * μ 0‖ = ‖μ 0‖ := by simp
  calc ‖Complex.exp (-c * t) * μ t - Complex.exp (-c * (0 : ℝ)) * μ 0 +
          c * ∫ u in (0 : ℝ)..t, Complex.exp (-c * u) * μ u‖
      ≤ (‖Complex.exp (-c * t) * μ t‖ + ‖Complex.exp (-c * (0 : ℝ)) * μ 0‖) +
          ‖c‖ * ‖∫ u in (0 : ℝ)..t, Complex.exp (-c * u) * μ u‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_mul _ _).le)
    _ ≤ K * Mμ + ‖μ 0‖ + ‖c‖ * ((hi - lo) * (K * Mμ)) := by
        rw [hb0]; gcongr; exact hbd t ht_sub

/-- Uniform boundedness on $[0, \infty)$ of $t \mapsto \int_0^t e^{-c u}\,d\mu(u)$ when the
bilateral integral converges at $c$. -/
theorem HasBilateralLaplace.exists_bound_riemannStieltjesCExp_Ici {μ : ℝ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ) {c L : ℂ} (hL : HasBilateralLaplace μ c L) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ici (0 : ℝ), ‖riemannStieltjesCExp μ c 0 t‖ ≤ M := by
  obtain ⟨Lp, _, htop, _, _⟩ := hL.exists_tendsto_atTop_atBot hμ
  obtain ⟨B₀, hB₀⟩ := (htop.eventually (Metric.ball_mem_nhds Lp one_pos)).exists_forall_of_atTop
  obtain ⟨M₁, hM₁0, hM₁⟩ := norm_riemannStieltjesCExp_le_on_Icc hμ c (le_max_left 0 B₀)
  refine ⟨max M₁ (‖Lp‖ + 1), le_max_of_le_left hM₁0, fun t ht ↦ ?_⟩
  rcases le_or_gt t (max 0 B₀) with hle | hgt
  · exact (hM₁ t ⟨ht, hle⟩).trans (le_max_left _ _)
  · have hball := hB₀ t ((le_max_right 0 B₀).trans hgt.le)
    rw [dist_eq_norm] at hball
    calc ‖riemannStieltjesCExp μ c 0 t‖ = ‖(riemannStieltjesCExp μ c 0 t - Lp) + Lp‖ := by ring_nf
      _ ≤ ‖riemannStieltjesCExp μ c 0 t - Lp‖ + ‖Lp‖ := norm_add_le _ _
      _ ≤ max M₁ (‖Lp‖ + 1) := by linarith [le_max_right M₁ (‖Lp‖ + 1)]

/-- Uniform boundedness on $(-\infty, 0]$ of $t \mapsto \int_0^t e^{-c u}\,d\mu(u)$ when the
bilateral integral converges at $c$. -/
theorem HasBilateralLaplace.exists_bound_riemannStieltjesCExp_Iic {μ : ℝ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ) {c L : ℂ} (hL : HasBilateralLaplace μ c L) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Iic (0 : ℝ), ‖riemannStieltjesCExp μ c 0 t‖ ≤ M := by
  obtain ⟨_, Lm, _, hbot, _⟩ := hL.exists_tendsto_atTop_atBot hμ
  obtain ⟨A₀, hA₀⟩ := (hbot.eventually (Metric.ball_mem_nhds Lm one_pos)).exists_forall_of_atBot
  obtain ⟨M₁, hM₁0, hM₁⟩ := norm_riemannStieltjesCExp_le_on_Icc hμ c (min_le_left 0 A₀)
  refine ⟨max M₁ (‖Lm‖ + 1), le_max_of_le_left hM₁0, fun t ht ↦ ?_⟩
  rcases le_or_gt (min 0 A₀) t with hle | hlt
  · exact (hM₁ t ⟨hle, ht⟩).trans (le_max_left _ _)
  · have hball := hA₀ t (hlt.le.trans (min_le_right 0 A₀))
    rw [dist_eq_norm] at hball
    calc ‖riemannStieltjesCExp μ c 0 t‖ = ‖(riemannStieltjesCExp μ c 0 t - Lm) + Lm‖ := by ring_nf
      _ ≤ ‖riemannStieltjesCExp μ c 0 t - Lm‖ + ‖Lm‖ := norm_add_le _ _
      _ ≤ max M₁ (‖Lm‖ + 1) := by linarith [le_max_right M₁ (‖Lm‖ + 1)]

/-- Local integrability of $t \mapsto \int_0^t e^{-c u}\,d\mu(u)$ for any locally BV $\mu$. -/
theorem locallyIntegrable_riemannStieltjesCExp {μ : ℝ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ) (c : ℂ) :
    LocallyIntegrable (fun t : ℝ ↦ riemannStieltjesCExp μ c 0 t) volume := by
  have hg : LocallyIntegrable (fun u : ℝ ↦ Complex.exp (-c * u) * μ u) volume :=
    hμ.locallyIntegrable.continuous_mul (by fun_prop)
  have hprim : Continuous fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, Complex.exp (-c * u) * μ u :=
    intervalIntegral.continuous_primitive (locallyIntegrable_intervalIntegrable hg) 0
  have heq : (fun t : ℝ ↦ riemannStieltjesCExp μ c 0 t) =
      fun t : ℝ ↦ (Complex.exp (-c * t) * μ t - μ 0) +
        c * ∫ u in (0 : ℝ)..t, Complex.exp (-c * u) * μ u := by
    ext t; simp [riemannStieltjesCExp_apply]
  rw [heq]
  exact (hg.sub (locallyIntegrable_const (μ 0))).add (continuous_const.mul hprim).locallyIntegrable

private lemma sub_eq_riemannStieltjesCExp_sub {μ : ℝ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ) (c L : ℂ) (A B : ℝ) :
    μ B - μ A =
      Complex.exp (c * B) * (riemannStieltjesCExp μ c 0 B - L) -
        Complex.exp (c * A) * (riemannStieltjesCExp μ c 0 A - L) -
        c * ∫ t in A..B, Complex.exp (c * t) * (riemannStieltjesCExp μ c 0 t - L) := by
  have h1 := riemannStieltjesCExp_iterate hμ.locallyIntegrable c 0 A B
  have hβ_sub := riemannStieltjesCExp_sub_const L (-c)
    (locallyIntegrable_intervalIntegrable (locallyIntegrable_riemannStieltjesCExp hμ c) A B)
  rw [zero_sub, ← hβ_sub] at h1
  conv_lhs at h1 => rw [riemannStieltjesCExp_apply]
  conv_rhs at h1 => rw [riemannStieltjesCExp_apply]
  simp only [neg_neg, neg_zero, zero_mul, Complex.exp_zero, one_mul, add_zero] at h1
  linear_combination -h1

private lemma norm_integral_cexp_mul_le_exp {φ : ℝ → ℂ} {c₀ δ A B : ℝ}
    (hc₀ : 0 < c₀) (hAB : A ≤ B) (_hδ : 0 ≤ δ) (hbd : ∀ t ∈ Ioc A B, ‖φ t‖ ≤ δ) :
    ‖(c₀ : ℂ) * ∫ t in A..B, Complex.exp ((c₀ : ℂ) * t) * φ t‖ ≤
      δ * (Real.exp (c₀ * B) - Real.exp (c₀ * A)) := by
  have hpw : ∀ t ∈ Ioc A B, ‖Complex.exp ((c₀ : ℂ) * t) * φ t‖ ≤ Real.exp (c₀ * t) * δ :=
    fun t ht ↦ by
      rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal]
      exact mul_le_mul_of_nonneg_left (hbd t ht) (Real.exp_pos _).le
  have hexp_int :
      ∫ t in A..B, Real.exp (c₀ * t) = (Real.exp (c₀ * B) - Real.exp (c₀ * A)) / c₀ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ Real.exp (c₀ * t) / c₀) (fun t _ ↦ by
        have hd := (((Real.hasDerivAt_exp (c₀ * t)).comp t
          ((hasDerivAt_id t).const_mul c₀)).div_const c₀)
        convert hd using 1
        · rfl
        · rw [mul_one, mul_div_cancel_right₀ _ hc₀.ne'])
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (c₀ * t)).intervalIntegrable A B)]
    ring
  have hle := intervalIntegral.norm_integral_le_of_norm_le hAB (Eventually.of_forall hpw)
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (c₀ * t) * δ).intervalIntegrable
      (μ := volume) A B)
  rw [intervalIntegral.integral_mul_const, hexp_int] at hle
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc₀.le]
  calc c₀ * ‖∫ t in A..B, Complex.exp ((c₀ : ℂ) * t) * φ t‖
      ≤ c₀ * ((Real.exp (c₀ * B) - Real.exp (c₀ * A)) / c₀ * δ) :=
        mul_le_mul_of_nonneg_left hle hc₀.le
    _ = δ * (Real.exp (c₀ * B) - Real.exp (c₀ * A)) := by field_simp [hc₀.ne']

private lemma tendsto_cexp_neg_mul_atTop {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun t : ℝ ↦ Complex.exp (-z * t)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
  exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hz))

private lemma tendsto_cexp_mul_atBot {c₀ : ℝ} (hc₀ : 0 < c₀) :
    Tendsto (fun t : ℝ ↦ Complex.exp ((c₀ : ℂ) * t)) atBot (𝓝 0) := by
  have h := (tendsto_cexp_neg_mul_atTop (z := (c₀ : ℂ)) (by simpa)).comp tendsto_neg_atBot_atTop
  simpa [Function.comp_def, Complex.ofReal_neg, neg_mul, mul_neg] using h

/-- **One-sided limit existence at $-\infty$ for positive abscissa** (Widder, Ch. II): if $\mu$
has locally bounded variation on $\mathbb{R}$ and its bilateral Laplace–Stieltjes integral
converges at $c_0 > 0$, then $\lim_{t \to -\infty} \mu(t)$ exists. -/
theorem HasBilateralLaplace.tendsto_atBot_of_pos {μ : ℝ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ) {c₀ : ℝ} (hc₀ : 0 < c₀) {L : ℂ}
    (hL : HasBilateralLaplace μ (c₀ : ℂ) L) :
    ∃ l : ℂ, Tendsto μ atBot (𝓝 l) := by
  let β : ℝ → ℂ := fun t ↦ riemannStieltjesCExp μ (c₀ : ℂ) 0 t
  obtain ⟨_, Lm, _, hbot, _⟩ := hL.exists_tendsto_atTop_atBot hμ
  refine CompleteSpace.complete (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩)
  let δ : ℝ := ε / 4; have hδ : 0 < δ := by positivity
  obtain ⟨A₀, hA₀⟩ := (hbot.eventually (Metric.ball_mem_nhds Lm hδ)).exists_forall_of_atBot
  refine ⟨μ '' Iic (min 0 A₀), image_mem_map (Iic_mem_atBot (min 0 A₀)), ?_⟩
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  wlog hAB : A ≤ B generalizing A B
  · rw [dist_comm]; exact this B hB A hA (le_of_not_ge hAB)
  have hB0 : B ≤ 0 := hB.trans (min_le_left 0 A₀)
  have hBA₀ : B ≤ A₀ := hB.trans (min_le_right 0 A₀)
  have hexp : ∀ u : ℝ, u ≤ 0 → ‖Complex.exp ((c₀ : ℂ) * u)‖ ≤ 1 := fun u hu ↦ by
    rw [Complex.norm_exp, Complex.re_mul_ofReal, Complex.ofReal_re, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos hc₀.le hu
  have hβ : ∀ t ≤ A₀, ‖β t - Lm‖ ≤ δ := fun t ht ↦ by
    have h := Metric.mem_ball.1 (hA₀ t ht); rw [dist_eq_norm] at h; exact h.le
  have hβB : ‖β B - Lm‖ ≤ δ := hβ B hBA₀
  have hβA : ‖β A - Lm‖ ≤ δ := hβ A (hAB.trans hBA₀)
  have hint_bd : ‖(c₀ : ℂ) * ∫ t in A..B, Complex.exp ((c₀ : ℂ) * t) * (β t - Lm)‖ ≤ δ := by
    have h1 := norm_integral_cexp_mul_le_exp (φ := fun t ↦ β t - Lm) hc₀ hAB hδ.le
      fun t ht ↦ hβ t (ht.2.trans hBA₀)
    have hB1 : Real.exp (c₀ * B) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hc₀.le hB0)
    exact h1.trans (by nlinarith [Real.exp_pos (c₀ * A)])
  rw [dist_eq_norm, norm_sub_rev, sub_eq_riemannStieltjesCExp_sub hμ (c₀ : ℂ) Lm A B]
  have hnb := (norm_mul _ _).trans_le (mul_le_mul (hexp B hB0) hβB (norm_nonneg _) zero_le_one)
  have hna :=
    (norm_mul _ _).trans_le (mul_le_mul (hexp A (hAB.trans hB0)) hβA (norm_nonneg _) zero_le_one)
  have htri :
      ‖Complex.exp ((c₀ : ℂ) * B) * (β B - Lm) - Complex.exp ((c₀ : ℂ) * A) * (β A - Lm) -
          (c₀ : ℂ) * ∫ t in A..B, Complex.exp ((c₀ : ℂ) * t) * (β t - Lm)‖ ≤
        ‖Complex.exp ((c₀ : ℂ) * B) * (β B - Lm)‖ +
          ‖Complex.exp ((c₀ : ℂ) * A) * (β A - Lm)‖ +
          ‖(c₀ : ℂ) * ∫ t in A..B, Complex.exp ((c₀ : ℂ) * t) * (β t - Lm)‖ := by
    linarith [norm_sub_le (Complex.exp ((c₀ : ℂ) * B) * (β B - Lm) -
        Complex.exp ((c₀ : ℂ) * A) * (β A - Lm))
        ((c₀ : ℂ) * ∫ t in A..B, Complex.exp ((c₀ : ℂ) * t) * (β t - Lm)),
      norm_sub_le (Complex.exp ((c₀ : ℂ) * B) * (β B - Lm))
        (Complex.exp ((c₀ : ℂ) * A) * (β A - Lm))]
  have h3 : 1 * δ + 1 * δ + δ < ε := by simp only [one_mul, δ]; linarith
  linarith

/-- Exponential tail decay at $-\infty$ for positive abscissa $c_0 > 0$:
$e^{-c_0 t}(\mu(t) - \lim_{u \to -\infty}\mu(u)) \to 0$ as $t \to -\infty$. -/
theorem HasBilateralLaplace.tendsto_cexp_sub_limUnder_atBot_of_pos {μ : ℝ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ) {c₀ : ℝ} (hc₀ : 0 < c₀) {L : ℂ}
    (hL : HasBilateralLaplace μ (c₀ : ℂ) L) :
    Tendsto (fun t : ℝ ↦ Complex.exp (-(c₀ : ℂ) * t) * (μ t - limUnder atBot μ))
      atBot (𝓝 0) := by
  obtain ⟨l, hl⟩ := hL.tendsto_atBot_of_pos hμ hc₀
  rw [hl.limUnder_eq]
  let β : ℝ → ℂ := fun t ↦ riemannStieltjesCExp μ (c₀ : ℂ) 0 t
  obtain ⟨_, Lm, _, hbot, _⟩ := hL.exists_tendsto_atTop_atBot hμ
  obtain ⟨M₀, _, hM₀⟩ := hL.exists_bound_riemannStieltjesCExp_Iic hμ
  have hint_Iic : ∀ B : ℝ, B ≤ 0 →
      IntegrableOn (fun t : ℝ ↦ Complex.exp ((c₀ : ℂ) * t) * (β t - Lm)) (Iic B) :=
    fun B hB ↦ Integrable.mono' ((integrableOn_exp_mul_Iic hc₀ B).const_mul (M₀ + ‖Lm‖))
      ((by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp ((c₀ : ℂ) * t)).aestronglyMeasurable.mul
        (((locallyIntegrable_riemannStieltjesCExp hμ (c₀ : ℂ)).aestronglyMeasurable.sub
          aestronglyMeasurable_const).restrict))
      (ae_restrict_of_forall_mem measurableSet_Iic fun t ht ↦ by
        rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.ofReal_re,
          mul_comm (Real.exp (c₀ * t))]
        exact mul_le_mul_of_nonneg_right
          ((norm_sub_le _ _).trans (add_le_add (hM₀ t (ht.trans hB)) le_rfl))
          (Real.exp_pos _).le)
  have hrepr : ∀ B : ℝ, B ≤ 0 →
      μ B - l = Complex.exp ((c₀ : ℂ) * B) * (β B - Lm) -
        (c₀ : ℂ) * ∫ t in Iic B, Complex.exp ((c₀ : ℂ) * t) * (β t - Lm) := fun B hB ↦ by
    have hA_exp : Tendsto (fun A : ℝ ↦ Complex.exp ((c₀ : ℂ) * A) * (β A - Lm)) atBot (𝓝 0) := by
      have hsub : Tendsto (fun A : ℝ ↦ β A - Lm) atBot (𝓝 0) := by
        have h := hbot.sub_const Lm; rw [sub_self] at h; exact h
      have h := (tendsto_cexp_mul_atBot hc₀).mul hsub
      rw [mul_zero] at h; exact h
    have hR1 : Tendsto (fun A : ℝ ↦
        Complex.exp ((c₀ : ℂ) * B) * (β B - Lm) - Complex.exp ((c₀ : ℂ) * A) * (β A - Lm) -
          (c₀ : ℂ) * ∫ t in A..B, Complex.exp ((c₀ : ℂ) * t) * (β t - Lm)) atBot
        (𝓝 (Complex.exp ((c₀ : ℂ) * B) * (β B - Lm) -
          (c₀ : ℂ) * ∫ t in Iic B, Complex.exp ((c₀ : ℂ) * t) * (β t - Lm))) := by
      simpa using (tendsto_const_nhds.sub hA_exp).sub (tendsto_const_nhds.mul
        (intervalIntegral_tendsto_integral_Iic B (hint_Iic B hB) tendsto_id))
    have hL1' := (tendsto_const_nhds.sub hl).congr' (by
      filter_upwards [eventually_le_atBot B] with A _
      exact sub_eq_riemannStieltjesCExp_sub hμ (c₀ : ℂ) Lm A B)
    exact tendsto_nhds_unique hL1' hR1
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨A₁, hA₁⟩ := (hbot.eventually
    (Metric.ball_mem_nhds Lm (div_pos hε (by norm_num : (0 : ℝ) < 3)))).exists_forall_of_atBot
  filter_upwards [eventually_le_atBot (min 0 A₁)] with B hB
  have hB0 : B ≤ 0 := hB.trans (min_le_left 0 A₁)
  have hBA₁ : B ≤ A₁ := hB.trans (min_le_right 0 A₁)
  have hexp_mul : Complex.exp (-(c₀ : ℂ) * B) * Complex.exp ((c₀ : ℂ) * B) = 1 := by
    rw [← Complex.exp_add]; simp
  have hmul : Complex.exp (-(c₀ : ℂ) * B) * (μ B - l) =
      (β B - Lm) - (c₀ : ℂ) * Complex.exp (-(c₀ : ℂ) * B) *
        ∫ t in Iic B, Complex.exp ((c₀ : ℂ) * t) * (β t - Lm) := by
    rw [hrepr B hB0, mul_sub, ← mul_assoc, hexp_mul, one_mul]; ring
  have hbd_int : ‖∫ t in Iic B, Complex.exp ((c₀ : ℂ) * t) * (β t - Lm)‖ ≤
      (ε / 3) * (Real.exp (c₀ * B) / c₀) := by
    have hpw : ∀ t ∈ Iic B, ‖Complex.exp ((c₀ : ℂ) * t) * (β t - Lm)‖ ≤
        (ε / 3) * Real.exp (c₀ * t) := fun t ht ↦ by
      rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.ofReal_re, mul_comm (ε / 3)]
      have hbt := hA₁ t (ht.trans hBA₁)
      rw [dist_eq_norm] at hbt
      exact mul_le_mul_of_nonneg_left hbt.le (Real.exp_pos _).le
    have h := norm_integral_le_of_norm_le ((integrableOn_exp_mul_Iic hc₀ B).const_mul (ε / 3))
      (ae_restrict_of_forall_mem measurableSet_Iic hpw)
    rwa [integral_const_mul, integral_exp_mul_Iic hc₀ B] at h
  rw [dist_zero_right, hmul]
  have h1 : ‖β B - Lm‖ ≤ ε / 3 := by
    have h := hA₁ B hBA₁; rw [dist_eq_norm] at h; exact h.le
  have h2 : ‖(c₀ : ℂ) * Complex.exp (-(c₀ : ℂ) * B) *
      ∫ t in Iic B, Complex.exp ((c₀ : ℂ) * t) * (β t - Lm)‖ ≤ ε / 3 := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc₀.le, Complex.norm_exp,
      Complex.re_mul_ofReal, Complex.neg_re, Complex.ofReal_re]
    calc c₀ * Real.exp (-c₀ * B) * ‖∫ t in Iic B, Complex.exp ((c₀ : ℂ) * t) * (β t - Lm)‖
        ≤ c₀ * Real.exp (-c₀ * B) * ((ε / 3) * (Real.exp (c₀ * B) / c₀)) :=
          mul_le_mul_of_nonneg_left hbd_int (by positivity)
      _ = (ε / 3) * Real.exp (-c₀ * B + c₀ * B) * (c₀ / c₀) := by rw [Real.exp_add]; ring
      _ = ε / 3 := by
          rw [show -c₀ * B + c₀ * B = 0 by ring, Real.exp_zero, div_self hc₀.ne', mul_one, mul_one]
  exact (norm_sub_le _ _).trans_lt (by linarith)

/-- Exponential tail decay at $+\infty$ for positive abscissa $c_0 > 0$:
$e^{-c_0 t}(\mu(t) - \lim_{u \to -\infty}\mu(u)) \to 0$ as $t \to +\infty$. -/
theorem HasBilateralLaplace.tendsto_cexp_sub_limUnder_atTop_of_pos {μ : ℝ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ) {c₀ : ℝ} (hc₀ : 0 < c₀) {L : ℂ}
    (hL : HasBilateralLaplace μ (c₀ : ℂ) L) :
    Tendsto (fun t : ℝ ↦ Complex.exp (-(c₀ : ℂ) * t) * (μ t - limUnder atBot μ))
      atTop (𝓝 0) := by
  let l := limUnder atBot μ
  let β : ℝ → ℂ := fun t ↦ riemannStieltjesCExp μ (c₀ : ℂ) 0 t
  obtain ⟨Lp, _, htop, _, _⟩ := hL.exists_tendsto_atTop_atBot hμ
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨A₀, hA₀⟩ :=
    (htop.eventually (Metric.ball_mem_nhds Lp (by positivity : 0 < ε / 5))).exists_forall_of_atTop
  let A := max 0 A₀; have hA_top : A₀ ≤ A := le_max_right 0 A₀
  have h_id : ∀ B : ℝ,
      Complex.exp (-(c₀ : ℂ) * B) * (μ B - l) =
        Complex.exp (-(c₀ : ℂ) * B) * (μ A - l) + (β B - Lp) -
          Complex.exp (-(c₀ : ℂ) * (B - A)) * (β A - Lp) -
            Complex.exp (-(c₀ : ℂ) * B) *
              ((c₀ : ℂ) * ∫ t in A..B, Complex.exp ((c₀ : ℂ) * t) * (β t - Lp)) := fun B ↦ by
    have hdiff := sub_eq_riemannStieltjesCExp_sub hμ (c₀ : ℂ) Lp A B
    have hexp1 : Complex.exp (-(c₀ : ℂ) * B) * Complex.exp ((c₀ : ℂ) * B) = 1 := by
      rw [← Complex.exp_add]; simp
    have hexp2 : Complex.exp (-(c₀ : ℂ) * B) * Complex.exp ((c₀ : ℂ) * A) =
        Complex.exp (-(c₀ : ℂ) * (B - A)) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc Complex.exp (-(c₀ : ℂ) * B) * (μ B - l)
        = Complex.exp (-(c₀ : ℂ) * B) * (μ A - l) +
            Complex.exp (-(c₀ : ℂ) * B) * (μ B - μ A) := by ring
      _ = _ := by
          rw [hdiff]
          simp only [β, mul_sub, ← mul_assoc, hexp1, one_mul, hexp2]
          ring
  have htend1 : Tendsto (fun B : ℝ ↦ Complex.exp (-(c₀ : ℂ) * B) * (μ A - l)) atTop (𝓝 0) := by
    simpa using (tendsto_cexp_neg_mul_atTop (z := (c₀ : ℂ)) (by simpa)).mul_const (μ A - l)
  have htend2 : Tendsto (fun B : ℝ ↦ Complex.exp (-(c₀ : ℂ) * (B - A)) * (β A - Lp))
      atTop (𝓝 0) := by
    have hshift : Tendsto (fun B : ℝ ↦ B - A) atTop atTop :=
      tendsto_atTop.2 fun b ↦ eventually_atTop.2 ⟨b + A, fun _ hx ↦ by linarith⟩
    have h := (tendsto_cexp_neg_mul_atTop (z := (c₀ : ℂ)) (by simpa)).comp hshift
    simpa [Function.comp_def] using h.mul_const (β A - Lp)
  have hβ : ∀ t, A₀ ≤ t → ‖β t - Lp‖ ≤ ε / 5 := fun t ht ↦ by
    have h := Metric.mem_ball.1 (hA₀ t ht); rw [dist_eq_norm] at h; exact h.le
  filter_upwards [htend1 (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 5)),
    htend2 (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 5)),
    eventually_ge_atTop A] with B hB1 hB2 hBA
  have hβB : ‖β B - Lp‖ ≤ ε / 5 := hβ B (hA_top.trans hBA)
  have hbd_int : ‖Complex.exp (-(c₀ : ℂ) * B) *
      ((c₀ : ℂ) * ∫ t in A..B, Complex.exp ((c₀ : ℂ) * t) * (β t - Lp))‖ ≤ ε / 5 := by
    have h1 := norm_integral_cexp_mul_le_exp (φ := fun t ↦ β t - Lp) (δ := ε / 5) hc₀ hBA
      (by positivity) fun t ht ↦ hβ t (hA_top.trans ht.1.le)
    rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, Complex.ofReal_re]
    calc Real.exp (-c₀ * B) * ‖(c₀ : ℂ) * ∫ t in A..B, Complex.exp ((c₀ : ℂ) * t) * (β t - Lp)‖
        ≤ Real.exp (-c₀ * B) * (ε / 5 * Real.exp (c₀ * B)) :=
          mul_le_mul_of_nonneg_left (h1.trans (by gcongr; linarith [Real.exp_pos (c₀ * A)]))
            (Real.exp_pos _).le
      _ = ε / 5 := by
          rw [mul_left_comm, ← Real.exp_add, show -c₀ * B + c₀ * B = 0 by ring,
            Real.exp_zero, mul_one]
  rw [dist_zero_right, h_id B]
  simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] at hB1 hB2
  have htri :
      ‖Complex.exp (-(c₀ : ℂ) * B) * (μ A - l) + (β B - Lp) -
          Complex.exp (-(c₀ : ℂ) * (B - A)) * (β A - Lp) -
          Complex.exp (-(c₀ : ℂ) * B) *
            ((c₀ : ℂ) * ∫ t in A..B, Complex.exp ((c₀ : ℂ) * t) * (β t - Lp))‖ ≤
        ‖Complex.exp (-(c₀ : ℂ) * B) * (μ A - l)‖ + ‖β B - Lp‖ +
          ‖Complex.exp (-(c₀ : ℂ) * (B - A)) * (β A - Lp)‖ +
          ‖Complex.exp (-(c₀ : ℂ) * B) *
            ((c₀ : ℂ) * ∫ t in A..B, Complex.exp ((c₀ : ℂ) * t) * (β t - Lp))‖ := by
    linarith [norm_sub_le (Complex.exp (-(c₀ : ℂ) * B) * (μ A - l) + (β B - Lp) -
        Complex.exp (-(c₀ : ℂ) * (B - A)) * (β A - Lp))
        (Complex.exp (-(c₀ : ℂ) * B) *
          ((c₀ : ℂ) * ∫ t in A..B, Complex.exp ((c₀ : ℂ) * t) * (β t - Lp))),
      norm_sub_le (Complex.exp (-(c₀ : ℂ) * B) * (μ A - l) + (β B - Lp))
        (Complex.exp (-(c₀ : ℂ) * (B - A)) * (β A - Lp)),
      norm_add_le (Complex.exp (-(c₀ : ℂ) * B) * (μ A - l)) (β B - Lp)]
  linarith

/-- Global boundedness of $t \mapsto e^{-c_0 t}(\mu(t) - \lim_{-\infty}\mu)$ on $\mathbb{R}$
when $c_0 > 0$. -/
theorem HasBilateralLaplace.bounded_cexp_sub_limUnder_of_pos {μ : ℝ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ) {c₀ : ℝ} (hc₀ : 0 < c₀) {L : ℂ}
    (hL : HasBilateralLaplace μ (c₀ : ℂ) L) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ,
      ‖Complex.exp (-(c₀ : ℂ) * t) * (μ t - limUnder atBot μ)‖ ≤ M := by
  let l := limUnder atBot μ
  obtain ⟨B₀, hB₀⟩ := ((hL.tendsto_cexp_sub_limUnder_atTop_of_pos hμ hc₀).eventually
    (Metric.ball_mem_nhds 0 one_pos)).exists_forall_of_atTop
  obtain ⟨A₀, hA₀⟩ := ((hL.tendsto_cexp_sub_limUnder_atBot_of_pos hμ hc₀).eventually
    (Metric.ball_mem_nhds 0 one_pos)).exists_forall_of_atBot
  let lo := min A₀ B₀; let hi := max A₀ B₀
  obtain ⟨Mμ, _, hMμ⟩ := norm_le_on_Icc_of_locallyBoundedVariationOn hμ min_le_max
  let K : ℝ := Real.exp (|c₀| * max |lo| |hi|)
  refine ⟨max 1 (K * (Mμ + ‖l‖)), le_max_of_le_left zero_le_one, fun t ↦ ?_⟩
  rcases le_or_gt t lo with hlo | hlo
  · have h := hA₀ t (hlo.trans (min_le_left A₀ B₀))
    rw [dist_zero_right] at h
    exact h.le.trans (le_max_left _ _)
  · rcases le_or_gt hi t with hhi | hhi
    · have h := hB₀ t (max_le_iff.1 hhi).2
      rw [dist_zero_right] at h
      exact h.le.trans (le_max_left _ _)
    · have ht_Icc : t ∈ Icc lo hi := ⟨hlo.le, hhi.le⟩
      have hexp : ‖Complex.exp (-(c₀ : ℂ) * t)‖ ≤ K := by
        rw [Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, Complex.ofReal_re]
        refine Real.exp_le_exp.2 <| (le_abs_self _).trans <| by
          rw [abs_mul, abs_neg]
          exact mul_le_mul_of_nonneg_left (abs_le_max_abs_abs ht_Icc.1 ht_Icc.2) (abs_nonneg _)
      rw [norm_mul]
      calc ‖Complex.exp (-(c₀ : ℂ) * t)‖ * ‖μ t - l‖
          ≤ K * (‖μ t‖ + ‖l‖) := mul_le_mul hexp (norm_sub_le _ _) (norm_nonneg _) (by positivity)
        _ ≤ K * (Mμ + ‖l‖) := by gcongr; exact hMμ t ht_Icc
        _ ≤ max 1 (K * (Mμ + ‖l‖)) := le_max_right _ _

private lemma locallyBoundedVariationOn_reflect {μ : ℝ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ) :
    LocallyBoundedVariationOn (fun t : ℝ ↦ -μ (-t)) univ := by
  intro a b _ _
  have himg : ∀ p q : ℝ, (fun t : ℝ ↦ -t) '' (univ ∩ Icc p q) = univ ∩ Icc (-q) (-p) :=
    fun p q ↦ by
      ext y; simp only [mem_image, mem_inter_iff, mem_univ, mem_Icc, true_and]
      exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩,
        by rintro ⟨hy1, hy2⟩; exact ⟨-y, ⟨by linarith, by linarith⟩, neg_neg y⟩⟩
  have heq : eVariationOn (fun t : ℝ ↦ -μ (-t)) (univ ∩ Icc a b) =
      eVariationOn μ (univ ∩ Icc (-b) (-a)) := by
    rw [show (fun t : ℝ ↦ -μ (-t)) = (fun z : ℂ ↦ -z) ∘ (μ ∘ fun t : ℝ ↦ -t) from rfl,
      eVariationOn.comp_eq_of_edist_eq (fun _ _ _ _ ↦ edist_neg_neg _ _)]
    refine le_antisymm (eVariationOn.comp_le_of_antitoneOn μ _ (fun _ _ _ _ h ↦ neg_le_neg h)
      (by rw [← himg a b]; exact mapsTo_image _ _)) ?_
    have himg2 : (fun t : ℝ ↦ -t) '' (univ ∩ Icc (-b) (-a)) = univ ∩ Icc a b := by
      simpa only [neg_neg] using himg (-b) (-a)
    rw [← eVariationOn.eq_of_eqOn (by intro y _; simp :
      EqOn ((μ ∘ fun t : ℝ ↦ -t) ∘ fun t : ℝ ↦ -t) μ (univ ∩ Icc (-b) (-a)))]
    exact eVariationOn.comp_le_of_antitoneOn (μ ∘ fun t : ℝ ↦ -t) _ (fun _ _ _ _ h ↦ neg_le_neg h)
      (by rw [← himg2]; exact mapsTo_image _ _)
  change eVariationOn (fun t : ℝ ↦ -μ (-t)) (univ ∩ Icc a b) ≠ ⊤
  rw [heq]; exact hμ (-b) (-a) (mem_univ _) (mem_univ _)

/-- **One-sided limit existence at $+\infty$ for negative abscissa** (Widder, Ch. II): if $\mu$
has locally bounded variation on $\mathbb{R}$ and its bilateral Laplace–Stieltjes integral
converges at $c_0 < 0$, then $\lim_{t \to +\infty} \mu(t)$ exists. -/
theorem HasBilateralLaplace.tendsto_atTop_of_neg {μ : ℝ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ) {c₀ : ℝ} (hc₀ : c₀ < 0) {L : ℂ}
    (hL : HasBilateralLaplace μ (c₀ : ℂ) L) :
    ∃ l : ℂ, Tendsto μ atTop (𝓝 l) := by
  have hL' : HasBilateralLaplace (fun t : ℝ ↦ -μ (-t)) ((-c₀ : ℝ) : ℂ) L := by
    rw [Complex.ofReal_neg]; exact (hasBilateralLaplace_reflect_iff μ (c₀ : ℂ) L).2 hL
  obtain ⟨l', hl'⟩ :=
    hL'.tendsto_atBot_of_pos (locallyBoundedVariationOn_reflect hμ) (neg_pos.2 hc₀)
  exact ⟨-l', by simpa [Function.comp_def] using hl'.neg.comp tendsto_neg_atTop_atBot⟩

private lemma reflect_cexp_sub_limUnder_eq {μ : ℝ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ) {c₀ : ℝ} (hc₀ : c₀ < 0) {L : ℂ}
    (hL : HasBilateralLaplace μ (c₀ : ℂ) L) :
    HasBilateralLaplace (fun t : ℝ ↦ -μ (-t)) ((-c₀ : ℝ) : ℂ) L ∧
      ∀ t : ℝ, Complex.exp (-(c₀ : ℂ) * t) * (μ t - limUnder atTop μ) =
        -(Complex.exp (-((-c₀ : ℝ) : ℂ) * ((-t : ℝ) : ℂ)) *
          ((-μ (-(-t))) - limUnder atBot (fun u : ℝ ↦ -μ (-u)))) := by
  let μ_neg : ℝ → ℂ := fun u ↦ -μ (-u)
  have hL' : HasBilateralLaplace μ_neg ((-c₀ : ℝ) : ℂ) L := by
    rw [Complex.ofReal_neg]; exact (hasBilateralLaplace_reflect_iff μ (c₀ : ℂ) L).2 hL
  obtain ⟨l, hl⟩ := hL.tendsto_atTop_of_neg hμ hc₀
  have hl_neg : Tendsto μ_neg atBot (𝓝 (-l)) := by
    simpa [Function.comp_def, μ_neg] using hl.neg.comp tendsto_neg_atBot_atTop
  refine ⟨hL', fun t ↦ ?_⟩
  rw [hl.limUnder_eq, hl_neg.limUnder_eq]
  simp only [neg_neg, Complex.ofReal_neg, neg_mul, mul_neg]; ring

/-- Exponential tail decay at $-\infty$ for negative abscissa $c_0 < 0$:
$e^{-c_0 t}(\mu(t) - \lim_{u \to +\infty}\mu(u)) \to 0$ as $t \to -\infty$. -/
theorem HasBilateralLaplace.tendsto_cexp_sub_limUnder_atBot_of_neg {μ : ℝ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ) {c₀ : ℝ} (hc₀ : c₀ < 0) {L : ℂ}
    (hL : HasBilateralLaplace μ (c₀ : ℂ) L) :
    Tendsto (fun t : ℝ ↦ Complex.exp (-(c₀ : ℂ) * t) * (μ t - limUnder atTop μ))
      atBot (𝓝 0) := by
  obtain ⟨hL', heq⟩ := reflect_cexp_sub_limUnder_eq hμ hc₀ hL
  have ht := (hL'.tendsto_cexp_sub_limUnder_atTop_of_pos
    (locallyBoundedVariationOn_reflect hμ) (neg_pos.2 hc₀)).neg.comp tendsto_neg_atBot_atTop
  rw [neg_zero] at ht
  exact ht.congr fun t ↦ (heq t).symm

/-- Exponential tail decay at $+\infty$ for negative abscissa $c_0 < 0$:
$e^{-c_0 t}(\mu(t) - \lim_{u \to +\infty}\mu(u)) \to 0$ as $t \to +\infty$. -/
theorem HasBilateralLaplace.tendsto_cexp_sub_limUnder_atTop_of_neg {μ : ℝ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ) {c₀ : ℝ} (hc₀ : c₀ < 0) {L : ℂ}
    (hL : HasBilateralLaplace μ (c₀ : ℂ) L) :
    Tendsto (fun t : ℝ ↦ Complex.exp (-(c₀ : ℂ) * t) * (μ t - limUnder atTop μ))
      atTop (𝓝 0) := by
  obtain ⟨hL', heq⟩ := reflect_cexp_sub_limUnder_eq hμ hc₀ hL
  have ht := (hL'.tendsto_cexp_sub_limUnder_atBot_of_pos
    (locallyBoundedVariationOn_reflect hμ) (neg_pos.2 hc₀)).neg.comp tendsto_neg_atTop_atBot
  rw [neg_zero] at ht
  exact ht.congr fun t ↦ (heq t).symm

/-- Global boundedness of $t \mapsto e^{-c_0 t}(\mu(t) - \lim_{+\infty}\mu)$ on $\mathbb{R}$
when $c_0 < 0$. -/
theorem HasBilateralLaplace.bounded_cexp_sub_limUnder_of_neg {μ : ℝ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ) {c₀ : ℝ} (hc₀ : c₀ < 0) {L : ℂ}
    (hL : HasBilateralLaplace μ (c₀ : ℂ) L) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ,
      ‖Complex.exp (-(c₀ : ℂ) * t) * (μ t - limUnder atTop μ)‖ ≤ M := by
  obtain ⟨hL', heq⟩ := reflect_cexp_sub_limUnder_eq hμ hc₀ hL
  obtain ⟨M, hM0, hM⟩ := hL'.bounded_cexp_sub_limUnder_of_pos
    (locallyBoundedVariationOn_reflect hμ) (neg_pos.2 hc₀)
  exact ⟨M, hM0, fun t ↦ by rw [heq t, norm_neg]; exact hM (-t)⟩

end BilateralLaplace
