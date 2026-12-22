module

public import PaperLib.Analysis.Complex.MobiusPotential
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Measure.InterBall

/-!
# Möbius Logarithmic Potential Uniqueness on the Riemann Sphere

This module proves the Angst–Malicet–Poly uniqueness theorem on the Riemann sphere
$\widehat{\mathbb{C}} = \mathrm{OnePoint}\;\mathbb{C}$: if two Borel probability measures
$\widehat{m}_1, \widehat{m}_2$ on $\mathrm{OnePoint}\;\mathbb{C}$ satisfy
\[
  \int_{\widehat{\mathbb{C}}} \log_- \Bigl|\frac{az + b}{cz + d}\Bigr|\,d\widehat{m}_1(z)
  \;\le\;
  \int_{\widehat{\mathbb{C}}} \log_- \Bigl|\frac{az + b}{cz + d}\Bigr|\,d\widehat{m}_2(z)
\]
for Lebesgue-almost every $(a, b, c, d) \in \mathbb{C}^4$, then $\widehat{m}_1 = \widehat{m}_2$.

The proof integrates both sides against a unitary-invariant standard complex Gaussian measure on
$\mathbb{C}^4$ (which makes $\int \log_- |(az+b)/(cz+d)|\,d\gamma_4(a,b,c,d)$ finite and
independent of $z \in \mathrm{OnePoint}\;\mathbb{C}$), extracts Lebesgue-almost-everywhere
equality and rational radial scaling identities, squeezes sublevel-set measures at all positive
radii via monotone right-continuity, approximates the identity map $(1, -z_0, 0, 1)$ and inversion
$(0, 1, 1, 0)$, and concludes via Besicovitch differentiation on $\mathbb{C}$.

## Main declarations

- `Complex.amp_sphere_measure_eq_of_lintegral_logMinus_le`: uniqueness of probability measures on
  `OnePoint ℂ` from one-sided Lebesgue-almost-everywhere Möbius $\log_-$ potential domination.
- `Complex.amp_sphere_measure_eq_witness_dirac`: non-vacuity witness on equal Dirac measures.
- `Complex.not_amp_sphere_measure_eq_of_one_point_le`: sharpness witness showing a single Möbius
  tuple does not suffice.

## References

* Marcus Michelen, Xuan-Truong Vu, *Almost sure behavior of the zeros of iterated derivatives of
  random polynomials*, arXiv:2307.06788 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace Complex

section AMPUniqueness

private lemma measurable_of_onePoint_cases
    {α : Type*} [MeasurableSpace α]
    {m0 : MeasurableSpace (OnePoint ℂ)} [BorelSpace (OnePoint ℂ)]
    (f : α × OnePoint ℂ → ℝ≥0∞)
    (hcoe : Measurable fun q : α × ℂ ↦ f (q.1, (q.2 : OnePoint ℂ)))
    (hinf : Measurable fun a : α ↦ f (a, OnePoint.infty)) :
    Measurable f := by
  let emb : α × ℂ → α × OnePoint ℂ := Prod.map id ((↑) : ℂ → OnePoint ℂ)
  have hemb : MeasurableEmbedding emb :=
    MeasurableEmbedding.id.prodMap (OnePoint.isOpenEmbedding_coe (X := ℂ)).measurableEmbedding
  intro t ht
  rw [(Set.inter_union_compl (f ⁻¹' t) (Set.range emb)).symm]
  refine MeasurableSet.union ?_ ?_
  · have himg : (f ⁻¹' t) ∩ Set.range emb =
        emb '' ((fun q : α × ℂ ↦ f (q.1, (q.2 : OnePoint ℂ))) ⁻¹' t) := by
      ext ⟨a, z⟩
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_range, Set.mem_image, emb]
      refine ⟨fun ⟨hz, ⟨a', w⟩, hpair⟩ ↦ ?_, fun ⟨⟨a', w⟩, hw, hpair⟩ ↦ ?_⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        exact ⟨(a', w), hz, rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        exact ⟨hw, ⟨a', w⟩, rfl⟩
    rw [himg]
    exact hemb.measurableSet_image.mpr (hcoe ht)
  · have hcompl : (Set.range emb)ᶜ = Set.univ ×ˢ ({OnePoint.infty} : Set (OnePoint ℂ)) := by
      ext ⟨a, z⟩; cases z <;> simp [emb]
    rw [hcompl]
    have heq_inf : (f ⁻¹' t) ∩ (Set.univ ×ˢ ({OnePoint.infty} : Set (OnePoint ℂ))) =
        ((fun q : α × OnePoint ℂ ↦ f (q.1, OnePoint.infty)) ⁻¹' t) ∩
          (Set.univ ×ˢ ({OnePoint.infty} : Set (OnePoint ℂ))) := by
      ext ⟨a, z⟩
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_univ,
        Set.mem_singleton_iff, true_and]
      exact ⟨fun ⟨h, rfl⟩ ↦ ⟨h, rfl⟩, fun ⟨h, rfl⟩ ↦ ⟨h, rfl⟩⟩
    rw [heq_inf]
    exact ((hinf.comp measurable_fst) ht).inter
      (MeasurableSet.univ.prod (measurableSet_singleton OnePoint.infty))

private lemma measurable_mobiusModulus_apply
    {m0 : MeasurableSpace (OnePoint ℂ)} [BorelSpace (OnePoint ℂ)]
    (p : ℂ × ℂ × ℂ × ℂ) :
    Measurable fun z : OnePoint ℂ ↦ mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z := by
  have hm : Measurable fun q : Unit × OnePoint ℂ ↦
      mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 q.2 := by
    refine measurable_of_onePoint_cases _ ?_ ?_
    · simp only [mobiusModulus_apply]; fun_prop
    · simp only [mobiusModulus_infty]; exact measurable_const
  have h1 : Measurable fun z : OnePoint ℂ ↦ ((), z) := measurable_const.prodMk measurable_id
  exact hm.comp h1

private lemma logMinus_div_le (x y : ℝ≥0∞) :
    ENNReal.logMinus (x / y) ≤ ENNReal.logMinus x + ENNReal.logPlus y := by
  rcases eq_or_ne x 0 with rfl | hx0; · simp
  rcases eq_or_ne x ⊤ with rfl | hxtop
  · rcases eq_or_ne y ⊤ with rfl | hytop; · simp
    · rw [ENNReal.top_div_of_ne_top hytop, ENNReal.logMinus_top]; exact bot_le
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [ENNReal.div_zero hx0, ENNReal.logMinus_top]; exact bot_le
  rcases eq_or_ne y ⊤ with rfl | hytop; · simp
  have hx_pos : 0 < x.toReal := ENNReal.toReal_pos hx0 hxtop
  have hy_pos : 0 < y.toReal := ENNReal.toReal_pos hy0 hytop
  rw [← ENNReal.ofReal_toReal hxtop, ← ENNReal.ofReal_toReal hytop,
    ← ENNReal.ofReal_div_of_pos hy_pos, ENNReal.logMinus_ofReal (div_pos hx_pos hy_pos),
    ENNReal.logMinus_ofReal hx_pos, ENNReal.logPlus_def]
  simp only [ENNReal.ofReal_ne_top, ↓reduceIte, ENNReal.toReal_ofReal hy_pos.le]
  split_ifs with hy1
  · have hlogy : 0 ≤ Real.log y.toReal := Real.log_nonneg (ENNReal.one_le_ofReal.mp hy1)
    by_cases hlogx : 0 ≤ -Real.log x.toReal
    · rw [← ENNReal.ofReal_add hlogx hlogy]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.log_div hx_pos.ne' hy_pos.ne']; linarith
    · push Not at hlogx
      rw [ENNReal.ofReal_eq_zero.mpr hlogx.le, zero_add]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.log_div hx_pos.ne' hy_pos.ne']; linarith
  · rw [add_zero]
    refine ENNReal.ofReal_le_ofReal ?_
    have hy_lt1 : y.toReal < 1 := by contrapose! hy1; exact ENNReal.one_le_ofReal.mpr hy1
    have hlogy : Real.log y.toReal < 0 := Real.log_neg hy_pos hy_lt1
    rw [Real.log_div hx_pos.ne' hy_pos.ne']; linarith

private noncomputable def gaussWeight1 (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-Complex.normSq z))

private noncomputable def gaussWeight4 (p : ℂ × ℂ × ℂ × ℂ) : ℝ≥0∞ :=
  gaussWeight1 p.1 * gaussWeight1 p.2.1 * gaussWeight1 p.2.2.1 * gaussWeight1 p.2.2.2

private lemma lintegral_prod_mul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    {f : α → ℝ≥0∞} {g : β → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ p : α × β, f p.1 * g p.2 ∂(μ.prod ν)) = (∫⁻ a, f a ∂μ) * (∫⁻ b, g b ∂ν) := by
  have hinner (a : α) : (∫⁻ b, f a * g b ∂ν) = f a * ∫⁻ b, g b ∂ν := lintegral_const_mul _ hg
  rw [lintegral_prod (fun p : α × β ↦ f p.1 * g p.2)
    ((hf.comp measurable_fst).mul (hg.comp measurable_snd)).aemeasurable]
  simp_rw [hinner]
  exact lintegral_mul_const _ hf

private lemma lintegral_exp_neg_mul_sq_lt_top {b : ℝ} (hb : 0 < b) :
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-b * x ^ 2))) < ⊤ := by
  have hint : (∫⁻ x : ℝ, ‖Real.exp (-b * x ^ 2)‖ₑ) < ⊤ :=
    (integrable_exp_neg_mul_sq hb).hasFiniteIntegral
  simpa only [Real.eNorm_eq_ofReal (Real.exp_nonneg _)] using hint

private lemma lintegral_gaussWeight1_lt_top : (∫⁻ z : ℂ, gaussWeight1 z) < ⊤ := by
  have heq : (∫⁻ z : ℂ, gaussWeight1 z) =
      (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-1 * x ^ 2))) *
      (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-1 * y ^ 2))) := by
    calc (∫⁻ z : ℂ, gaussWeight1 z)
        = ∫⁻ p : ℝ × ℝ, gaussWeight1 (Complex.measurableEquivRealProd.symm p) := by
            rw [← Complex.volume_preserving_equiv_real_prod.lintegral_comp_emb
              Complex.measurableEquivRealProd.measurableEmbedding]
            congr 1
      _ = ∫⁻ p : ℝ × ℝ,
            ENNReal.ofReal (Real.exp (-1 * p.1 ^ 2)) *
            ENNReal.ofReal (Real.exp (-1 * p.2 ^ 2)) := by
            refine lintegral_congr fun p ↦ ?_
            simp only [gaussWeight1, Complex.measurableEquivRealProd_symm_apply,
              Complex.normSq_apply, sq]
            rw [show -(p.1 * p.1 + p.2 * p.2) = -1 * (p.1 * p.1) + -1 * (p.2 * p.2) by ring,
              Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
      _ = _ := by
            have hm : Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-1 * x ^ 2)) := by fun_prop
            rw [Measure.volume_eq_prod]
            exact lintegral_prod_mul hm hm
  rw [heq]
  exact ENNReal.mul_lt_top (lintegral_exp_neg_mul_sq_lt_top zero_lt_one)
    (lintegral_exp_neg_mul_sq_lt_top zero_lt_one)

private lemma lintegral_gaussWeight4_lt_top :
    (∫⁻ p : ℂ × ℂ × ℂ × ℂ, gaussWeight4 p) < ⊤ := by
  have hm1 : Measurable gaussWeight1 := by unfold gaussWeight1; fun_prop
  have hm2 : Measurable fun q : ℂ × ℂ ↦ gaussWeight1 q.1 * gaussWeight1 q.2 := by fun_prop
  have hm3 : Measurable fun q : ℂ × ℂ × ℂ ↦
      gaussWeight1 q.1 * (gaussWeight1 q.2.1 * gaussWeight1 q.2.2) := by fun_prop
  have heq : (∫⁻ p : ℂ × ℂ × ℂ × ℂ, gaussWeight4 p) = (∫⁻ z : ℂ, gaussWeight1 z) ^ 4 := by
    have hrew : ∀ p : ℂ × ℂ × ℂ × ℂ, gaussWeight4 p =
        gaussWeight1 p.1 * (gaussWeight1 p.2.1 * (gaussWeight1 p.2.2.1 * gaussWeight1 p.2.2.2)) :=
      fun _ ↦ by simp only [gaussWeight4, mul_assoc]
    simp_rw [hrew]
    rw [Measure.volume_eq_prod, lintegral_prod_mul hm1 hm3,
      Measure.volume_eq_prod, lintegral_prod_mul hm1 hm2,
      Measure.volume_eq_prod, lintegral_prod_mul hm1 hm1]
    ring
  rw [heq]
  exact ENNReal.pow_lt_top lintegral_gaussWeight1_lt_top

private lemma lintegral_logMinus_norm_mul_gaussWeight1_lt_top :
    (∫⁻ z : ℂ, ENNReal.logMinus (ENNReal.ofReal ‖z‖) * gaussWeight1 z) < ⊤ := by
  have hreal : (∫⁻ x : ℝ, ENNReal.logMinus (ENNReal.ofReal |x|)) < ⊤ := by
    have hs : MeasurableSet {p : ℝ × ℝ | ENNReal.ofReal |p.1| ≤ ENNReal.ofReal p.2} :=
      measurableSet_le (ENNReal.measurable_ofReal.comp (measurable_norm.comp measurable_fst))
        (ENNReal.measurable_ofReal.comp measurable_snd)
    have hmeas : Measurable fun p : ℝ × ℝ ↦
        ({x : ℝ | ENNReal.ofReal |x| ≤ ENNReal.ofReal p.2}.indicator
          (fun _ ↦ ENNReal.ofReal p.2⁻¹) p.1) :=
      (ENNReal.measurable_ofReal.comp (measurable_inv.comp measurable_snd)).indicator hs
    have heq : (∫⁻ x : ℝ, ENNReal.logMinus (ENNReal.ofReal |x|)) =
        ∫⁻ t in Set.Ioo (0 : ℝ) 1,
          volume {x : ℝ | ENNReal.ofReal |x| ≤ ENNReal.ofReal t} * ENNReal.ofReal t⁻¹ := by
      calc (∫⁻ x : ℝ, ENNReal.logMinus (ENNReal.ofReal |x|))
          = ∫⁻ x : ℝ, ∫⁻ t in Set.Ioo (0 : ℝ) 1,
              ({x' : ℝ | ENNReal.ofReal |x'| ≤ ENNReal.ofReal t}.indicator
                (fun _ ↦ ENNReal.ofReal t⁻¹) x) := by
              refine lintegral_congr fun x ↦ ?_
              have h1 := (ENNReal.lintegral_indicator_mul_inv_eq_logMinus
                (x := ENNReal.ofReal |x|) (r := (1 : ℝ)) zero_lt_one).symm
              simpa [Set.indicator_apply] using h1
        _ = ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ x : ℝ,
              ({x' : ℝ | ENNReal.ofReal |x'| ≤ ENNReal.ofReal t}.indicator
                (fun _ ↦ ENNReal.ofReal t⁻¹) x) := by
              rw [lintegral_lintegral_swap
                (f := fun x t ↦ ({x' : ℝ | ENNReal.ofReal |x'| ≤ ENNReal.ofReal t}.indicator
                  (fun _ ↦ ENNReal.ofReal t⁻¹) x))
                hmeas.aemeasurable]
        _ = _ := by
              refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
              have hst : MeasurableSet {x' : ℝ | ENNReal.ofReal |x'| ≤ ENNReal.ofReal t} :=
                measurableSet_le (ENNReal.measurable_ofReal.comp measurable_norm) measurable_const
              rw [lintegral_indicator_const hst, mul_comm]
    rw [heq]
    have hbound : ∫⁻ t in Set.Ioo (0 : ℝ) 1,
        volume {x : ℝ | ENNReal.ofReal |x| ≤ ENNReal.ofReal t} * ENNReal.ofReal t⁻¹ ≤
        ∫⁻ _t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal 2 := by
      refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
      have hsub : {x : ℝ | ENNReal.ofReal |x| ≤ ENNReal.ofReal t} = Set.Icc (-t) t := by
        ext x
        simp only [Set.mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff ht.1.le, abs_le, Set.mem_Icc]
      rw [hsub, Real.volume_Icc, show t - -t = 2 * t by ring,
        ← ENNReal.ofReal_mul (by linarith [ht.1]), mul_assoc, mul_inv_cancel₀ ht.1.ne', mul_one]
    refine lt_of_le_of_lt hbound ?_
    rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
    exact ENNReal.ofReal_lt_top
  have hle : (∫⁻ z : ℂ, ENNReal.logMinus (ENNReal.ofReal ‖z‖) * gaussWeight1 z) ≤
      (∫⁻ x : ℝ, ENNReal.logMinus (ENNReal.ofReal |x|)) *
      (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-1 * y ^ 2))) := by
    calc (∫⁻ z : ℂ, ENNReal.logMinus (ENNReal.ofReal ‖z‖) * gaussWeight1 z)
        = ∫⁻ p : ℝ × ℝ,
            ENNReal.logMinus (ENNReal.ofReal ‖Complex.measurableEquivRealProd.symm p‖) *
            gaussWeight1 (Complex.measurableEquivRealProd.symm p) := by
            rw [← Complex.volume_preserving_equiv_real_prod.lintegral_comp_emb
              Complex.measurableEquivRealProd.measurableEmbedding]
            congr 1
      _ ≤ ∫⁻ p : ℝ × ℝ,
            ENNReal.logMinus (ENNReal.ofReal |p.1|) *
            ENNReal.ofReal (Real.exp (-1 * p.2 ^ 2)) := by
            refine lintegral_mono fun p ↦ mul_le_mul ?_ ?_ zero_le zero_le
            · refine ENNReal.logMinus_antitone (ENNReal.ofReal_le_ofReal ?_)
              simpa using Complex.abs_re_le_norm (Complex.measurableEquivRealProd.symm p)
            · refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
              simp only [Complex.measurableEquivRealProd_symm_apply, Complex.normSq_apply, sq]
              nlinarith
      _ = _ := by
            have hm1 : Measurable fun x : ℝ ↦ ENNReal.logMinus (ENNReal.ofReal |x|) :=
              ENNReal.continuous_logMinus.measurable.comp
                (ENNReal.measurable_ofReal.comp measurable_norm)
            have hm2 : Measurable fun y : ℝ ↦ ENNReal.ofReal (Real.exp (-1 * y ^ 2)) := by fun_prop
            rw [Measure.volume_eq_prod]
            exact lintegral_prod_mul hm1 hm2
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top hreal (lintegral_exp_neg_mul_sq_lt_top zero_lt_one))

private lemma lintegral_logPlus_norm_mul_gaussWeight1_lt_top :
    (∫⁻ z : ℂ, ENNReal.logPlus (ENNReal.ofReal ‖z‖) * gaussWeight1 z) < ⊤ := by
  have hle : (∫⁻ z : ℂ, ENNReal.logPlus (ENNReal.ofReal ‖z‖) * gaussWeight1 z) ≤
      (∫⁻ x : ℝ, ENNReal.ofReal 5 * ENNReal.ofReal (Real.exp (-1 / 2 * x ^ 2))) *
      (∫⁻ y : ℝ, ENNReal.ofReal 1 * ENNReal.ofReal (Real.exp (-1 / 2 * y ^ 2))) := by
    calc (∫⁻ z : ℂ, ENNReal.logPlus (ENNReal.ofReal ‖z‖) * gaussWeight1 z)
        = ∫⁻ p : ℝ × ℝ,
            ENNReal.logPlus (ENNReal.ofReal ‖Complex.measurableEquivRealProd.symm p‖) *
            gaussWeight1 (Complex.measurableEquivRealProd.symm p) := by
            rw [← Complex.volume_preserving_equiv_real_prod.lintegral_comp_emb
              Complex.measurableEquivRealProd.measurableEmbedding]
            congr 1
      _ ≤ ∫⁻ p : ℝ × ℝ,
            (ENNReal.ofReal 5 * ENNReal.ofReal (Real.exp (-1 / 2 * p.1 ^ 2))) *
            (ENNReal.ofReal 1 * ENNReal.ofReal (Real.exp (-1 / 2 * p.2 ^ 2))) := by
            refine lintegral_mono fun p ↦ ?_
            set z := Complex.measurableEquivRealProd.symm p
            have hlp : ENNReal.logPlus (ENNReal.ofReal ‖z‖) ≤
                ENNReal.ofReal (1 + Complex.normSq z) := by
              rw [ENNReal.logPlus_def]
              simp only [ENNReal.ofReal_ne_top, ↓reduceIte, ENNReal.toReal_ofReal (norm_nonneg z)]
              split_ifs with h1
              · refine ENNReal.ofReal_le_ofReal ?_
                by_cases hz0 : ‖z‖ = 0
                · simp [hz0]; linarith [Complex.normSq_nonneg z]
                · have hlog := Real.log_le_sub_one_of_pos
                    (lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz0))
                  rw [Complex.normSq_eq_norm_sq]
                  nlinarith
              · exact bot_le
            have hlhs : ENNReal.logPlus (ENNReal.ofReal ‖z‖) * gaussWeight1 z ≤
                ENNReal.ofReal ((1 + Complex.normSq z) * Real.exp (-Complex.normSq z)) := by
              rw [ENNReal.ofReal_mul (by linarith [Complex.normSq_nonneg z])]
              exact mul_le_mul_left hlp _
            have hrhs : (ENNReal.ofReal 5 * ENNReal.ofReal (Real.exp (-1 / 2 * p.1 ^ 2))) *
                (ENNReal.ofReal 1 * ENNReal.ofReal (Real.exp (-1 / 2 * p.2 ^ 2))) =
                ENNReal.ofReal ((5 * Real.exp (-1 / 2 * p.1 ^ 2)) *
                  (1 * Real.exp (-1 / 2 * p.2 ^ 2))) := by
              rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
                ← ENNReal.ofReal_mul (by positivity)]
            rw [hrhs]
            refine le_trans hlhs (ENNReal.ofReal_le_ofReal ?_)
            have hnsq : Complex.normSq z = p.1 ^ 2 + p.2 ^ 2 := by
              simp [z, Complex.normSq_apply, sq]
            rw [hnsq]
            have hexp_half (u : ℝ) : u ^ 2 * Real.exp (-1 / 2 * u ^ 2) ≤ 2 := by
              have h1 := Real.add_one_le_exp (1 / 2 * u ^ 2)
              have hpos : 0 < Real.exp (1 / 2 * u ^ 2) := Real.exp_pos _
              have hinv : Real.exp (-1 / 2 * u ^ 2) = (Real.exp (1 / 2 * u ^ 2))⁻¹ := by
                rw [← Real.exp_neg]; ring_nf
              rw [hinv]
              have h2 : 1 / 2 * u ^ 2 ≤ Real.exp (1 / 2 * u ^ 2) := by linarith
              calc u ^ 2 * (Real.exp (1 / 2 * u ^ 2))⁻¹
                  = 2 * ((1 / 2 * u ^ 2) * (Real.exp (1 / 2 * u ^ 2))⁻¹) := by ring
                _ ≤ 2 * (Real.exp (1 / 2 * u ^ 2) * (Real.exp (1 / 2 * u ^ 2))⁻¹) := by
                    gcongr
                _ = 2 := by rw [mul_inv_cancel₀ hpos.ne', mul_one]
            have he1 : Real.exp (-1 / 2 * p.1 ^ 2) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith)
            have he2 : Real.exp (-1 / 2 * p.2 ^ 2) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith)
            have hsplit : Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) =
                (Real.exp (-1 / 2 * p.1 ^ 2) * Real.exp (-1 / 2 * p.2 ^ 2)) *
                (Real.exp (-1 / 2 * p.1 ^ 2) * Real.exp (-1 / 2 * p.2 ^ 2)) := by
              rw [← Real.exp_add, ← Real.exp_add]; ring_nf
            rw [hsplit]
            have hp1 : 0 ≤ Real.exp (-1 / 2 * p.1 ^ 2) := Real.exp_nonneg _
            have hp2 : 0 ≤ Real.exp (-1 / 2 * p.2 ^ 2) := Real.exp_nonneg _
            have ht1 : p.1 ^ 2 *
                (Real.exp (-1 / 2 * p.1 ^ 2) * Real.exp (-1 / 2 * p.2 ^ 2)) ≤ 2 := by
              calc p.1 ^ 2 * (Real.exp (-1 / 2 * p.1 ^ 2) * Real.exp (-1 / 2 * p.2 ^ 2))
                  = (p.1 ^ 2 * Real.exp (-1 / 2 * p.1 ^ 2)) * Real.exp (-1 / 2 * p.2 ^ 2) := by ring
                _ ≤ 2 * 1 := mul_le_mul (hexp_half p.1) he2 hp2 (by norm_num)
                _ = 2 := mul_one 2
            have ht2 : p.2 ^ 2 *
                (Real.exp (-1 / 2 * p.1 ^ 2) * Real.exp (-1 / 2 * p.2 ^ 2)) ≤ 2 := by
              calc p.2 ^ 2 * (Real.exp (-1 / 2 * p.1 ^ 2) * Real.exp (-1 / 2 * p.2 ^ 2))
                  = (p.2 ^ 2 * Real.exp (-1 / 2 * p.2 ^ 2)) * Real.exp (-1 / 2 * p.1 ^ 2) := by ring
                _ ≤ 2 * 1 := mul_le_mul (hexp_half p.2) he1 hp1 (by norm_num)
                _ = 2 := mul_one 2
            have hsum : (1 + (p.1 ^ 2 + p.2 ^ 2)) *
                (Real.exp (-1 / 2 * p.1 ^ 2) * Real.exp (-1 / 2 * p.2 ^ 2)) ≤ 5 := by
              have hprod_le1 :
                  Real.exp (-1 / 2 * p.1 ^ 2) * Real.exp (-1 / 2 * p.2 ^ 2) ≤ 1 := by nlinarith
              have hexpnd : (1 + (p.1 ^ 2 + p.2 ^ 2)) *
                  (Real.exp (-1 / 2 * p.1 ^ 2) * Real.exp (-1 / 2 * p.2 ^ 2)) =
                  Real.exp (-1 / 2 * p.1 ^ 2) * Real.exp (-1 / 2 * p.2 ^ 2) +
                  p.1 ^ 2 * (Real.exp (-1 / 2 * p.1 ^ 2) * Real.exp (-1 / 2 * p.2 ^ 2)) +
                  p.2 ^ 2 * (Real.exp (-1 / 2 * p.1 ^ 2) * Real.exp (-1 / 2 * p.2 ^ 2)) := by ring
              linarith
            calc (1 + (p.1 ^ 2 + p.2 ^ 2)) *
                (Real.exp (-1 / 2 * p.1 ^ 2) * Real.exp (-1 / 2 * p.2 ^ 2) *
                  (Real.exp (-1 / 2 * p.1 ^ 2) * Real.exp (-1 / 2 * p.2 ^ 2)))
                = ((1 + (p.1 ^ 2 + p.2 ^ 2)) *
                    (Real.exp (-1 / 2 * p.1 ^ 2) * Real.exp (-1 / 2 * p.2 ^ 2))) *
                  (Real.exp (-1 / 2 * p.1 ^ 2) * Real.exp (-1 / 2 * p.2 ^ 2)) := by ring
              _ ≤ 5 * (Real.exp (-1 / 2 * p.1 ^ 2) * Real.exp (-1 / 2 * p.2 ^ 2)) :=
                  mul_le_mul_of_nonneg_right hsum (mul_nonneg hp1 hp2)
              _ = 5 * Real.exp (-1 / 2 * p.1 ^ 2) * (1 * Real.exp (-1 / 2 * p.2 ^ 2)) := by ring
      _ = _ := by
            have hm1 : Measurable fun x : ℝ ↦
                ENNReal.ofReal 5 * ENNReal.ofReal (Real.exp (-1 / 2 * x ^ 2)) := by fun_prop
            have hm2 : Measurable fun y : ℝ ↦
                ENNReal.ofReal 1 * ENNReal.ofReal (Real.exp (-1 / 2 * y ^ 2)) := by fun_prop
            rw [Measure.volume_eq_prod]
            exact lintegral_prod_mul hm1 hm2
  refine lt_of_le_of_lt hle (ENNReal.mul_lt_top ?_ ?_) <;>
  · rw [lintegral_const_mul _ (by fun_prop)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (by simpa only [neg_div] using
        lintegral_exp_neg_mul_sq_lt_top (by norm_num : (0 : ℝ) < 1 / 2))

private lemma unitaryLie2_coeff_sq (z₀ : ℂ) :
    (((Real.sqrt (1 + Complex.normSq z₀))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (1 + Complex.normSq z₀))⁻¹ : ℝ) : ℂ) *
      ((Complex.normSq z₀ : ℂ) + 1) = 1 := by
  have hs_pos : 0 < Real.sqrt (1 + Complex.normSq z₀) :=
    Real.sqrt_pos.mpr (by linarith [Complex.normSq_nonneg z₀])
  have hs_sq : Real.sqrt (1 + Complex.normSq z₀) ^ 2 = 1 + Complex.normSq z₀ :=
    Real.sq_sqrt (by linarith [Complex.normSq_nonneg z₀])
  exact_mod_cast (show (Real.sqrt (1 + Complex.normSq z₀))⁻¹ *
      (Real.sqrt (1 + Complex.normSq z₀))⁻¹ * (Complex.normSq z₀ + 1) = 1 by
    field_simp [hs_pos.ne']; linarith)

private noncomputable def unitaryLie2 (z₀ : ℂ) : WithLp 2 (ℂ × ℂ) ≃ₗᵢ[ℝ] WithLp 2 (ℂ × ℂ) where
  toFun ab := WithLp.toLp 2
    ((Real.sqrt (1 + Complex.normSq z₀))⁻¹ • (ab.ofLp.1 * z₀ + ab.ofLp.2),
     (Real.sqrt (1 + Complex.normSq z₀))⁻¹ • (-ab.ofLp.1 + ab.ofLp.2 * starRingEnd ℂ z₀))
  invFun uv := WithLp.toLp 2
    ((Real.sqrt (1 + Complex.normSq z₀))⁻¹ • (uv.ofLp.1 * starRingEnd ℂ z₀ - uv.ofLp.2),
     (Real.sqrt (1 + Complex.normSq z₀))⁻¹ • (uv.ofLp.1 + uv.ofLp.2 * z₀))
  map_add' x y := by congr 1; ext <;> simp [add_mul, smul_add] <;> ring
  map_smul' r x := by congr 1; ext <;> simp [Complex.real_smul] <;> ring
  left_inv ab := by
    have hcoeff := unitaryLie2_coeff_sq z₀
    apply (WithLp.equiv 2 (ℂ × ℂ)).injective; ext <;>
    · simp only [WithLp.equiv_apply, Complex.real_smul]
      first
      | linear_combination ab.ofLp.1 * hcoeff -
          ab.ofLp.1 * (((Real.sqrt (1 + Complex.normSq z₀))⁻¹ : ℝ) : ℂ) ^ 2 *
            (Complex.mul_conj z₀).symm
      | linear_combination ab.ofLp.2 * hcoeff -
          ab.ofLp.2 * (((Real.sqrt (1 + Complex.normSq z₀))⁻¹ : ℝ) : ℂ) ^ 2 *
            (Complex.mul_conj z₀).symm
  right_inv uv := by
    have hcoeff := unitaryLie2_coeff_sq z₀
    apply (WithLp.equiv 2 (ℂ × ℂ)).injective; ext <;>
    · simp only [WithLp.equiv_apply, Complex.real_smul]
      first
      | linear_combination uv.ofLp.1 * hcoeff -
          uv.ofLp.1 * (((Real.sqrt (1 + Complex.normSq z₀))⁻¹ : ℝ) : ℂ) ^ 2 *
            (Complex.mul_conj z₀).symm
      | linear_combination uv.ofLp.2 * hcoeff -
          uv.ofLp.2 * (((Real.sqrt (1 + Complex.normSq z₀))⁻¹ : ℝ) : ℂ) ^ 2 *
            (Complex.mul_conj z₀).symm
  norm_map' ab := by
    have hs_sq : Real.sqrt (1 + Complex.normSq z₀) ^ 2 = 1 + Complex.normSq z₀ :=
      Real.sq_sqrt (by linarith [Complex.normSq_nonneg z₀])
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖(Real.sqrt (1 + Complex.normSq z₀))⁻¹ • (ab.ofLp.1 * z₀ + ab.ofLp.2)‖ ^ 2 +
        ‖(Real.sqrt (1 + Complex.normSq z₀))⁻¹ •
          (-ab.ofLp.1 + ab.ofLp.2 * starRingEnd ℂ z₀)‖ ^ 2 =
      ‖ab.ofLp.1‖ ^ 2 + ‖ab.ofLp.2‖ ^ 2
    simp only [← Complex.normSq_eq_norm_sq, norm_smul, Real.norm_eq_abs, sq_abs, mul_pow]
    have hquad : Complex.normSq (ab.ofLp.1 * z₀ + ab.ofLp.2) +
        Complex.normSq (-ab.ofLp.1 + ab.ofLp.2 * starRingEnd ℂ z₀) =
        (1 + Complex.normSq z₀) *
          (Complex.normSq ab.ofLp.1 + Complex.normSq ab.ofLp.2) := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [← mul_add, hquad, ← mul_assoc, inv_pow, hs_sq,
      inv_mul_cancel₀ (by linarith [Complex.normSq_nonneg z₀]), one_mul]

private noncomputable def unitaryMobiusEquiv (z₀ : ℂ) :
    (ℂ × ℂ × ℂ × ℂ) ≃ᵐ (ℂ × ℂ × ℂ × ℂ) :=
  let toLpMeas : (ℂ × ℂ) ≃ᵐ WithLp 2 (ℂ × ℂ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm.toHomeomorph.toMeasurableEquiv
  let u2 : (ℂ × ℂ) ≃ᵐ (ℂ × ℂ) :=
    toLpMeas.trans ((unitaryLie2 z₀).toHomeomorph.toMeasurableEquiv.trans toLpMeas.symm)
  MeasurableEquiv.prodAssoc.symm.trans ((u2.prodCongr u2).trans MeasurableEquiv.prodAssoc)

private lemma unitaryMobiusEquiv_apply (z₀ : ℂ) (p : ℂ × ℂ × ℂ × ℂ) :
    unitaryMobiusEquiv z₀ p =
      ((Real.sqrt (1 + Complex.normSq z₀))⁻¹ • (p.1 * z₀ + p.2.1),
       (Real.sqrt (1 + Complex.normSq z₀))⁻¹ • (-p.1 + p.2.1 * starRingEnd ℂ z₀),
       (Real.sqrt (1 + Complex.normSq z₀))⁻¹ • (p.2.2.1 * z₀ + p.2.2.2),
       (Real.sqrt (1 + Complex.normSq z₀))⁻¹ • (-p.2.2.1 + p.2.2.2 * starRingEnd ℂ z₀)) :=
  rfl

private lemma measurePreserving_unitaryMobiusEquiv_gauss (z₀ : ℂ) :
    MeasurePreserving (unitaryMobiusEquiv z₀)
      (volume.withDensity gaussWeight4) (volume.withDensity gaussWeight4) := by
  have hu2_mp : MeasurePreserving
      (((WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm.toHomeomorph.toMeasurableEquiv).trans
        ((unitaryLie2 z₀).toHomeomorph.toMeasurableEquiv.trans
          ((WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm.toHomeomorph.toMeasurableEquiv).symm))
      volume volume :=
    (WithLp.volume_preserving_toLp ℂ ℂ).trans
      ((unitaryLie2 z₀).measurePreserving.trans (WithLp.volume_preserving_ofLp ℂ ℂ))
  have hvol : MeasurePreserving (unitaryMobiusEquiv z₀) volume volume := by
    rw [Measure.volume_eq_prod]
    conv_lhs => rw [Measure.volume_eq_prod]
    conv_rhs => rw [Measure.volume_eq_prod]
    exact (measurePreserving_prodAssoc volume volume (volume.prod volume)).symm.trans
      ((hu2_mp.prod hu2_mp).trans (measurePreserving_prodAssoc volume volume (volume.prod volume)))
  have hw : ∀ p : ℂ × ℂ × ℂ × ℂ, gaussWeight4 (unitaryMobiusEquiv z₀ p) = gaussWeight4 p := by
    intro p
    have hn1 : ‖unitaryLie2 z₀ (WithLp.toLp 2 (p.1, p.2.1))‖ ^ 2 =
        ‖WithLp.toLp 2 (p.1, p.2.1)‖ ^ 2 := by
      rw [(unitaryLie2 z₀).norm_map]
    have hn2 : ‖unitaryLie2 z₀ (WithLp.toLp 2 (p.2.2.1, p.2.2.2))‖ ^ 2 =
        ‖WithLp.toLp 2 (p.2.2.1, p.2.2.2)‖ ^ 2 := by
      rw [(unitaryLie2 z₀).norm_map]
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2] at hn1 hn2
    change ‖(Real.sqrt (1 + Complex.normSq z₀))⁻¹ • (p.1 * z₀ + p.2.1)‖ ^ 2 +
        ‖(Real.sqrt (1 + Complex.normSq z₀))⁻¹ •
          (-p.1 + p.2.1 * starRingEnd ℂ z₀)‖ ^ 2 =
      ‖p.1‖ ^ 2 + ‖p.2.1‖ ^ 2 at hn1
    change ‖(Real.sqrt (1 + Complex.normSq z₀))⁻¹ • (p.2.2.1 * z₀ + p.2.2.2)‖ ^ 2 +
        ‖(Real.sqrt (1 + Complex.normSq z₀))⁻¹ •
          (-p.2.2.1 + p.2.2.2 * starRingEnd ℂ z₀)‖ ^ 2 =
      ‖p.2.2.1‖ ^ 2 + ‖p.2.2.2‖ ^ 2 at hn2
    simp only [← Complex.normSq_eq_norm_sq] at hn1 hn2
    simp only [gaussWeight4, gaussWeight1, unitaryMobiusEquiv_apply,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 1; congr 1
    linarith
  refine ⟨(unitaryMobiusEquiv z₀).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (unitaryMobiusEquiv z₀).measurable hs,
    withDensity_apply _ ((unitaryMobiusEquiv z₀).measurable hs), withDensity_apply _ hs]
  calc ∫⁻ p in unitaryMobiusEquiv z₀ ⁻¹' s, gaussWeight4 p
      = ∫⁻ p in unitaryMobiusEquiv z₀ ⁻¹' s, gaussWeight4 (unitaryMobiusEquiv z₀ p) :=
          setLIntegral_congr_fun ((unitaryMobiusEquiv z₀).measurable hs)
            fun p _ ↦ (hw p).symm
    _ = ∫⁻ p in s, gaussWeight4 p ∂(volume.map (unitaryMobiusEquiv z₀)) :=
          (setLIntegral_map hs (by unfold gaussWeight4 gaussWeight1; fun_prop)
            (unitaryMobiusEquiv z₀).measurable).symm
    _ = ∫⁻ p in s, gaussWeight4 p := by rw [hvol.map_eq]

private lemma mobiusModulus_unitaryMobiusEquiv_infty (z₀ : ℂ) (p : ℂ × ℂ × ℂ × ℂ) :
    mobiusModulus (unitaryMobiusEquiv z₀ p).1 (unitaryMobiusEquiv z₀ p).2.1
      (unitaryMobiusEquiv z₀ p).2.2.1 (unitaryMobiusEquiv z₀ p).2.2.2 OnePoint.infty =
    mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 (z₀ : OnePoint ℂ) := by
  have hs_pos : 0 < (Real.sqrt (1 + Complex.normSq z₀))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (by linarith [Complex.normSq_nonneg z₀]))
  rw [unitaryMobiusEquiv_apply]
  simp only [mobiusModulus_infty, mobiusModulus_apply, norm_smul,
    Real.norm_of_nonneg hs_pos.le, ENNReal.ofReal_mul hs_pos.le]
  exact ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr hs_pos).ne' ENNReal.ofReal_ne_top

private lemma continuousAt_mobiusModulus_prod {p₀ : ℂ × ℂ × ℂ × ℂ}
    (hdet : p₀.1 * p₀.2.2.2 - p₀.2.1 * p₀.2.2.1 ≠ 0) (z : OnePoint ℂ) :
    ContinuousAt
      (fun q : (ℂ × ℂ × ℂ × ℂ) × OnePoint ℂ ↦
        mobiusModulus q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) (p₀, z) := by
  cases z with
  | coe w₀ =>
    have hemb : Topology.IsOpenEmbedding
        (Prod.map (id : (ℂ × ℂ × ℂ × ℂ) → (ℂ × ℂ × ℂ × ℂ)) ((↑) : ℂ → OnePoint ℂ)) :=
      Topology.IsOpenEmbedding.id.prodMap (OnePoint.isOpenEmbedding_coe (X := ℂ))
    refine (hemb.continuousAt_iff (x := (p₀, w₀))).mp ?_
    have heq : ((fun q : (ℂ × ℂ × ℂ × ℂ) × OnePoint ℂ ↦
          mobiusModulus q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) ∘
          Prod.map id ((↑) : ℂ → OnePoint ℂ)) =
        fun q : (ℂ × ℂ × ℂ × ℂ) × ℂ ↦
          ENNReal.ofReal ‖q.1.1 * q.2 + q.1.2.1‖ /
            ENNReal.ofReal ‖q.1.2.2.1 * q.2 + q.1.2.2.2‖ := by
      ext q; simp [mobiusModulus_apply]
    rw [heq]
    have hf : ContinuousAt (fun q : (ℂ × ℂ × ℂ × ℂ) × ℂ ↦
        ENNReal.ofReal ‖q.1.1 * q.2 + q.1.2.1‖) (p₀, w₀) :=
      (ENNReal.continuous_ofReal.comp (by fun_prop)).continuousAt
    have hg : ContinuousAt (fun q : (ℂ × ℂ × ℂ × ℂ) × ℂ ↦
        ENNReal.ofReal ‖q.1.2.2.1 * q.2 + q.1.2.2.2‖) (p₀, w₀) :=
      (ENNReal.continuous_ofReal.comp (by fun_prop)).continuousAt
    refine ENNReal.Tendsto.div hf ?_ hg (Or.inl ENNReal.ofReal_ne_top)
    by_cases hden0 : p₀.2.2.1 * w₀ + p₀.2.2.2 = 0
    · left
      have hnum0 : p₀.1 * w₀ + p₀.2.1 ≠ 0 := by
        intro h0; apply hdet
        calc p₀.1 * p₀.2.2.2 - p₀.2.1 * p₀.2.2.1
            = p₀.1 * (p₀.2.2.1 * w₀ + p₀.2.2.2) - p₀.2.2.1 * (p₀.1 * w₀ + p₀.2.1) := by ring
          _ = 0 := by rw [hden0, h0]; ring
      exact (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hnum0)).ne'
    · right
      exact (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hden0)).ne'
  | infty =>
    rw [ContinuousAt, nhds_prod_eq, OnePoint.nhds_infty_eq, Filter.prod_sup, Filter.tendsto_sup]
    refine ⟨?_, ?_⟩
    · rw [← Filter.map_id (f := nhds p₀), Filter.prod_map_map_eq, Filter.tendsto_map'_iff]
      rw [Filter.tendsto_iff_forall_eventually_mem]
      intro V hV
      rw [mobiusModulus_infty] at hV
      by_cases hc0 : p₀.2.2.1 = 0
      · have ha0 : p₀.1 ≠ 0 := by
          intro h0; apply hdet; simp [hc0, h0]
        have hd0 : p₀.2.2.2 ≠ 0 := by
          intro h0; apply hdet; simp [hc0, h0]
        rw [hc0, norm_zero, ENNReal.ofReal_zero,
          ENNReal.div_zero (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr ha0)).ne'] at hV
        have hB_ex : ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ Set.Ioi B ⊆ V := by
          rw [ENNReal.nhds_top] at hV
          rcases (Filter.mem_biInf_of_directed
              (s := {a : ℝ≥0∞ | a ≠ ⊤})
              (fun a ha b hb ↦ ⟨max a b, max_ne_top ha hb,
                Filter.principal_mono.mpr (Set.Ioi_subset_Ioi (le_max_left _ _)),
                Filter.principal_mono.mpr (Set.Ioi_subset_Ioi (le_max_right _ _))⟩)
              ⟨0, ENNReal.zero_ne_top⟩).mp hV with ⟨B, hB_ne, hB_sub⟩
          exact ⟨B, hB_ne, Filter.mem_principal.mp hB_sub⟩
        rcases hB_ex with ⟨B, hB_ne, hB_sub⟩
        have hB_fin : ∃ M : ℝ, 0 < M ∧ B ≤ ENNReal.ofReal M := by
          rcases eq_or_ne B 0 with rfl | hB0
          · exact ⟨1, zero_lt_one, bot_le⟩
          · exact ⟨B.toReal + 1, by positivity,
              le_trans (ENNReal.ofReal_toReal hB_ne).ge (ENNReal.ofReal_le_ofReal (by linarith))⟩
        rcases hB_fin with ⟨M, hM_pos, hBM⟩
        let ε₁ : ℝ := ‖p₀.1‖ / 2
        let ε₂ : ℝ := ‖p₀.2.2.2‖ / 2
        let ε₃ : ℝ := ‖p₀.1‖ / (4 * (M + 1))
        let R : ℝ := max 1 ((4 * (M + 1) * (‖p₀.2.1‖ + 1 + (‖p₀.2.2.2‖ + ε₂)) + 2) / ‖p₀.1‖)
        have hε₁ : 0 < ε₁ := by positivity
        have hε₂ : 0 < ε₂ := by positivity
        have hε₃ : 0 < ε₃ := by positivity
        have hU_mem : {p : ℂ × ℂ × ℂ × ℂ |
            ‖p.1 - p₀.1‖ < ε₁ ∧ ‖p.2.1 - p₀.2.1‖ < 1 ∧
            ‖p.2.2.1‖ < ε₃ ∧ ‖p.2.2.2 - p₀.2.2.2‖ < ε₂} ∈ nhds p₀ := by
          refine IsOpen.mem_nhds ?_ (by simp [hc0, hε₁, hε₂, hε₃])
          exact (isOpen_lt (continuous_norm.comp (continuous_fst.sub continuous_const))
              continuous_const).inter
            ((isOpen_lt (continuous_norm.comp
                ((continuous_fst.comp continuous_snd).sub continuous_const))
              continuous_const).inter
              ((isOpen_lt (continuous_norm.comp
                  (continuous_fst.comp (continuous_snd.comp continuous_snd)))
                continuous_const).inter
                (isOpen_lt (continuous_norm.comp
                    ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
                      continuous_const))
                  continuous_const)))
        have hW_mem : {w : ℂ | R < ‖w‖} ∈ Filter.coclosedCompact ℂ := by
          rw [Filter.coclosedCompact_eq_cocompact]
          refine Filter.mem_of_superset (isCompact_closedBall (0 : ℂ) R).compl_mem_cocompact ?_
          intro w hw
          simpa only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le,
            Set.mem_ofPred_eq] using hw
        rw [Filter.eventually_iff, Filter.mem_prod_iff]
        refine ⟨_, hU_mem, _, hW_mem, ?_⟩
        rintro ⟨p, w⟩ ⟨⟨hp1, hp21, hp221, hp222⟩, hwR⟩
        have hw1 : 1 < ‖w‖ := lt_of_le_of_lt (le_max_left _ _) hwR
        have hw_pos : 0 < ‖w‖ := by linarith
        have hnum_lo : ‖p₀.1‖ / 2 * ‖w‖ - (‖p₀.2.1‖ + 1) ≤ ‖p.1 * w + p.2.1‖ := by
          have h1 : ‖p₀.1 * w‖ - (‖(p.1 - p₀.1) * w‖ + ‖p.2.1‖) ≤ ‖p.1 * w + p.2.1‖ := by
            have hid : p.1 * w + p.2.1 = p₀.1 * w + ((p.1 - p₀.1) * w + p.2.1) := by ring
            rw [hid]
            have t1 := norm_sub_norm_le (p₀.1 * w) (-((p.1 - p₀.1) * w + p.2.1))
            rw [norm_neg, sub_neg_eq_add] at t1
            have t2 := norm_add_le ((p.1 - p₀.1) * w) p.2.1
            linarith
          have h2 : ‖p.2.1‖ ≤ ‖p₀.2.1‖ + 1 := by
            have := norm_sub_norm_le p.2.1 p₀.2.1; linarith
          rw [norm_mul, norm_mul] at h1
          have h3 : ‖p.1 - p₀.1‖ * ‖w‖ ≤ ε₁ * ‖w‖ :=
            mul_le_mul_of_nonneg_right hp1.le hw_pos.le
          simp only [ε₁] at h3; linarith
        have hden_hi : ‖p.2.2.1 * w + p.2.2.2‖ ≤ ε₃ * ‖w‖ + (‖p₀.2.2.2‖ + ε₂) := by
          have t1 := norm_add_le (p.2.2.1 * w) p.2.2.2
          rw [norm_mul] at t1
          have t2 : ‖p.2.2.1‖ * ‖w‖ ≤ ε₃ * ‖w‖ :=
            mul_le_mul_of_nonneg_right hp221.le hw_pos.le
          have t3 : ‖p.2.2.2‖ ≤ ‖p₀.2.2.2‖ + ε₂ := by
            have := norm_sub_norm_le p.2.2.2 p₀.2.2.2; linarith
          linarith
        refine hB_sub (lt_of_le_of_lt hBM ?_)
        simp only [Function.comp_apply, id_eq, mobiusModulus_apply]
        by_cases hd0' : p.2.2.1 * w + p.2.2.2 = 0
        · rw [hd0', norm_zero, ENNReal.ofReal_zero,
            ENNReal.div_zero (ENNReal.ofReal_pos.mpr (by
              have : (4 * (M + 1) * (‖p₀.2.1‖ + 1 + (‖p₀.2.2.2‖ + ε₂)) + 2) / ‖p₀.1‖ < ‖w‖ :=
                lt_of_le_of_lt (le_max_right _ _) hwR
              rw [div_lt_iff₀ (norm_pos_iff.mpr ha0)] at this
              nlinarith [norm_nonneg p₀.2.1, norm_nonneg p₀.2.2.2])).ne']
          exact ENNReal.ofReal_lt_top
        · rw [← ENNReal.ofReal_div_of_pos (norm_pos_iff.mpr hd0'),
            ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity),
            lt_div_iff₀ (norm_pos_iff.mpr hd0')]
          have hR2 : (4 * (M + 1) * (‖p₀.2.1‖ + 1 + (‖p₀.2.2.2‖ + ε₂)) + 2) / ‖p₀.1‖ < ‖w‖ :=
            lt_of_le_of_lt (le_max_right _ _) hwR
          rw [div_lt_iff₀ (norm_pos_iff.mpr ha0)] at hR2
          have hMε : M * ε₃ ≤ ‖p₀.1‖ / 4 := by
            simp only [ε₃]
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [norm_nonneg p₀.1]
          nlinarith [norm_nonneg p₀.2.1, norm_nonneg p₀.2.2.2]
      · have hlim_inf : Filter.Tendsto
            (fun q : (ℂ × ℂ × ℂ × ℂ) × ℂ ↦
              ENNReal.ofReal ‖q.1.1 + q.1.2.1 * q.2⁻¹‖ /
                ENNReal.ofReal ‖q.1.2.2.1 + q.1.2.2.2 * q.2⁻¹‖)
            (nhds p₀ ×ˢ Filter.coclosedCompact ℂ)
            (nhds (ENNReal.ofReal ‖p₀.1‖ / ENNReal.ofReal ‖p₀.2.2.1‖)) := by
          have hinv0 : Filter.Tendsto (fun w : ℂ ↦ w⁻¹) (Filter.coclosedCompact ℂ) (nhds 0) := by
            rw [Metric.tendsto_nhds]
            intro ε hε
            refine Filter.mem_of_superset
              ((isCompact_closedBall (0 : ℂ) ε⁻¹).compl_mem_coclosedCompact_of_isClosed
                Metric.isClosed_closedBall) ?_
            intro w hw
            simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_compl_iff, not_le] at hw
            simp only [Set.mem_ofPred_eq, dist_zero_right, norm_inv]
            exact inv_lt_of_inv_lt₀ hε hw
          have h1 : Filter.Tendsto (fun q : (ℂ × ℂ × ℂ × ℂ) × ℂ ↦ q.1.1 + q.1.2.1 * q.2⁻¹)
              (nhds p₀ ×ˢ Filter.coclosedCompact ℂ) (nhds (p₀.1 + p₀.2.1 * 0)) :=
            ((continuous_fst.continuousAt (x := p₀)).tendsto.comp Filter.tendsto_fst).add
              ((((continuous_fst.comp continuous_snd).continuousAt (x := p₀)).tendsto.comp
                  Filter.tendsto_fst).mul
                (hinv0.comp Filter.tendsto_snd))
          have h2 : Filter.Tendsto (fun q : (ℂ × ℂ × ℂ × ℂ) × ℂ ↦ q.1.2.2.1 + q.1.2.2.2 * q.2⁻¹)
              (nhds p₀ ×ˢ Filter.coclosedCompact ℂ) (nhds (p₀.2.2.1 + p₀.2.2.2 * 0)) :=
            (((continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt
                  (x := p₀)).tendsto.comp Filter.tendsto_fst).add
              ((((continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt
                  (x := p₀)).tendsto.comp Filter.tendsto_fst).mul
                (hinv0.comp Filter.tendsto_snd))
          simp only [mul_zero, add_zero] at h1 h2
          exact ENNReal.Tendsto.div
            (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
              (continuous_norm.continuousAt.tendsto.comp h1))
            (Or.inr (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hc0)).ne')
            (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
              (continuous_norm.continuousAt.tendsto.comp h2))
            (Or.inl ENNReal.ofReal_ne_top)
        have hw_ne0 : ∀ᶠ q : (ℂ × ℂ × ℂ × ℂ) × ℂ in nhds p₀ ×ˢ Filter.coclosedCompact ℂ,
            q.2 ≠ 0 := by
          have hw0 : {w : ℂ | w ≠ 0} ∈ Filter.coclosedCompact ℂ := by
            refine Filter.mem_of_superset
              ((isCompact_closedBall (0 : ℂ) 1).compl_mem_coclosedCompact_of_isClosed
                Metric.isClosed_closedBall) ?_
            intro (w : ℂ) hw
            simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_compl_iff, not_le] at hw
            exact norm_pos_iff.mp (by linarith)
          exact Filter.tendsto_snd hw0
        refine (hw_ne0.and (hlim_inf hV)).mono fun q ⟨hw0, hq⟩ ↦ ?_
        have hscale :
            ENNReal.ofReal ‖q.1.1 * q.2 + q.1.2.1‖ / ENNReal.ofReal ‖q.1.2.2.1 * q.2 + q.1.2.2.2‖ =
            ENNReal.ofReal ‖q.1.1 + q.1.2.1 * q.2⁻¹‖ /
              ENNReal.ofReal ‖q.1.2.2.1 + q.1.2.2.2 * q.2⁻¹‖ := by
          have hn1 : ‖q.1.1 * q.2 + q.1.2.1‖ = ‖q.1.1 + q.1.2.1 * q.2⁻¹‖ * ‖q.2‖ := by
            rw [← norm_mul, add_mul, mul_assoc, inv_mul_cancel₀ hw0, mul_one]
          have hn2 : ‖q.1.2.2.1 * q.2 + q.1.2.2.2‖ =
              ‖q.1.2.2.1 + q.1.2.2.2 * q.2⁻¹‖ * ‖q.2‖ := by
            rw [← norm_mul, add_mul, mul_assoc, inv_mul_cancel₀ hw0, mul_one]
          rw [hn1, hn2, ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (norm_nonneg _),
            ENNReal.mul_div_mul_right _ _ (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hw0)).ne'
              ENNReal.ofReal_ne_top]
        have hmem : ENNReal.ofReal ‖q.1.1 * q.2 + q.1.2.1‖ /
            ENNReal.ofReal ‖q.1.2.2.1 * q.2 + q.1.2.2.2‖ ∈ V := by
          rw [hscale]; exact hq
        simpa only [Function.comp_apply, Prod.map_apply, id_eq, mobiusModulus_apply] using hmem
    · have hc0_or : p₀.1 ≠ 0 ∨ p₀.2.2.1 ≠ 0 := by
        by_contra hboth; push Not at hboth; apply hdet; simp [hboth.1, hboth.2]
      have hlim_pure : Filter.Tendsto
          (fun p : ℂ × ℂ × ℂ × ℂ ↦ mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 OnePoint.infty)
          (nhds p₀) (nhds (mobiusModulus p₀.1 p₀.2.1 p₀.2.2.1 p₀.2.2.2 OnePoint.infty)) := by
        simp only [mobiusModulus_infty]
        refine ENNReal.Tendsto.div
          ((ENNReal.continuous_ofReal.comp
            (continuous_norm.comp continuous_fst)).continuousAt.tendsto)
          ?_
          ((ENNReal.continuous_ofReal.comp (continuous_norm.comp
            (continuous_fst.comp (continuous_snd.comp continuous_snd)))).continuousAt.tendsto)
          (Or.inl ENNReal.ofReal_ne_top)
        rcases hc0_or with ha0 | hc0
        · exact Or.inl (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr ha0)).ne'
        · exact Or.inr (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hc0)).ne'
      rw [Filter.tendsto_iff_forall_eventually_mem]
      intro V hV
      rw [Filter.eventually_prod_iff]
      refine ⟨fun p ↦ mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 OnePoint.infty ∈ V,
        hlim_pure hV, fun z ↦ z = OnePoint.infty, Filter.eventually_pure.mpr rfl, ?_⟩
      rintro p hp z rfl
      exact hp

private lemma exists_nhds_ball_mobius_sandwich (z₀ : ℂ) {r' r : ℝ} (hr' : 0 < r') (hrr : r' < r) :
    ∃ U : Set (ℂ × ℂ × ℂ × ℂ), IsOpen U ∧ ((1 : ℂ), -z₀, (0 : ℂ), (1 : ℂ)) ∈ U ∧
      ∀ p ∈ U,
        (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall z₀ r') ⊆
          {z : OnePoint ℂ | mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z ≤
            ENNReal.ofReal ((r' + r) / 2)} ∧
        {z : OnePoint ℂ | mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z ≤
          ENNReal.ofReal ((r' + r) / 2)} ⊆
          (((↑) : ℂ → OnePoint ℂ) '' Metric.ball z₀ r) := by
  let p₀ : ℂ × ℂ × ℂ × ℂ := ((1 : ℂ), -z₀, (0 : ℂ), (1 : ℂ))
  have hdet : p₀.1 * p₀.2.2.2 - p₀.2.1 * p₀.2.2.1 ≠ 0 := by simp [p₀]
  have hK₁ : IsCompact (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall z₀ r') :=
    (isCompact_closedBall z₀ r').image (OnePoint.isOpenEmbedding_coe (X := ℂ)).continuous
  have hK₂ : IsCompact ((((↑) : ℂ → OnePoint ℂ) '' Metric.ball z₀ r)ᶜ) :=
    ((OnePoint.isOpenEmbedding_coe (X := ℂ)).isOpenMap _
      Metric.isOpen_ball).isClosed_compl.isCompact
  have hev₁ : ∀ᶠ p in nhds p₀,
      ∀ z ∈ (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall z₀ r'),
        mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z < ENNReal.ofReal ((r' + r) / 2) := by
    refine hK₁.eventually_forall_of_forall_eventually ?_
    rintro z ⟨w, hw, rfl⟩
    have hcont := continuousAt_mobiusModulus_prod hdet (w : OnePoint ℂ)
    have hval : mobiusModulus p₀.1 p₀.2.1 p₀.2.2.1 p₀.2.2.2 (w : OnePoint ℂ) <
        ENNReal.ofReal ((r' + r) / 2) := by
      simp only [p₀, mobiusModulus_apply, one_mul, zero_mul, zero_add, norm_one, ENNReal.ofReal_one,
        div_one, ← sub_eq_add_neg]
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    exact hcont.eventually (Iio_mem_nhds hval)
  have hev₂ : ∀ᶠ p in nhds p₀,
      ∀ z ∈ ((((↑) : ℂ → OnePoint ℂ) '' Metric.ball z₀ r)ᶜ),
        ENNReal.ofReal ((r' + r) / 2) < mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z := by
    refine hK₂.eventually_forall_of_forall_eventually ?_
    intro z hz
    have hcont := continuousAt_mobiusModulus_prod hdet z
    have hval : ENNReal.ofReal ((r' + r) / 2) <
        mobiusModulus p₀.1 p₀.2.1 p₀.2.2.1 p₀.2.2.2 z := by
      cases z with
      | infty =>
        simp only [p₀, mobiusModulus_infty, norm_one, norm_zero, ENNReal.ofReal_one,
          ENNReal.ofReal_zero, ENNReal.div_zero one_ne_zero]
        exact ENNReal.ofReal_lt_top
      | coe w =>
        have hw : r ≤ ‖w - z₀‖ := by
          rw [Set.mem_compl_iff, Set.mem_image] at hz
          push Not at hz
          have := hz w
          rw [Metric.mem_ball, dist_eq_norm] at this
          exact not_lt.mp fun hlt ↦ this hlt rfl
        simp only [p₀, mobiusModulus_apply, one_mul, zero_mul, zero_add, norm_one,
          ENNReal.ofReal_one, div_one, ← sub_eq_add_neg]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    exact hcont.eventually (Ioi_mem_nhds hval)
  rcases _root_.eventually_nhds_iff.mp (hev₁.and hev₂) with ⟨U, hU_prop, hU_open, hU_mem⟩
  refine ⟨U, hU_open, hU_mem, fun p hp ↦ ?_⟩
  rcases hU_prop p hp with ⟨h1, h2⟩
  refine ⟨fun z hz ↦ (h1 z hz).le, fun z hz ↦ ?_⟩
  by_contra hnot
  exact not_le_of_gt (h2 z hnot) hz

private lemma exists_nhds_infty_mobius_sandwich {r : ℝ} (hr : 0 < r) :
    ∃ U : Set (ℂ × ℂ × ℂ × ℂ), IsOpen U ∧ ((0 : ℂ), (1 : ℂ), (1 : ℂ), (0 : ℂ)) ∈ U ∧
      ∀ p ∈ U,
        OnePoint.infty ∈ {z : OnePoint ℂ |
          mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z ≤ ENNReal.ofReal r} ∧
        {z : OnePoint ℂ | mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z ≤ ENNReal.ofReal r} ⊆
          ({OnePoint.infty} ∪ (((↑) : ℂ → OnePoint ℂ) '' {w : ℂ | (2 * r)⁻¹ < ‖w‖})) := by
  let p₀ : ℂ × ℂ × ℂ × ℂ := ((0 : ℂ), (1 : ℂ), (1 : ℂ), (0 : ℂ))
  have hdet : p₀.1 * p₀.2.2.2 - p₀.2.1 * p₀.2.2.1 ≠ 0 := by simp [p₀]
  have hK : IsCompact (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (0 : ℂ) (2 * r)⁻¹) :=
    (isCompact_closedBall (0 : ℂ) (2 * r)⁻¹).image
      (OnePoint.isOpenEmbedding_coe (X := ℂ)).continuous
  have hev_inf : ∀ᶠ p in nhds p₀,
      mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 OnePoint.infty < ENNReal.ofReal r := by
    have hg : ContinuousAt (fun p : ℂ × ℂ × ℂ × ℂ ↦ (p, (OnePoint.infty : OnePoint ℂ))) p₀ :=
      (continuous_id.prodMk continuous_const).continuousAt
    have hcont : ContinuousAt (fun p : ℂ × ℂ × ℂ × ℂ ↦
        mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 OnePoint.infty) p₀ :=
      ContinuousAt.comp (f := fun p : ℂ × ℂ × ℂ × ℂ ↦ (p, (OnePoint.infty : OnePoint ℂ)))
        (continuousAt_mobiusModulus_prod hdet OnePoint.infty) hg
    have hval :
        mobiusModulus p₀.1 p₀.2.1 p₀.2.2.1 p₀.2.2.2 OnePoint.infty < ENNReal.ofReal r := by
      simp [p₀, mobiusModulus_infty, ENNReal.ofReal_pos.mpr hr]
    exact hcont.eventually (Iio_mem_nhds hval)
  have hev_K : ∀ᶠ p in nhds p₀,
      ∀ z ∈ (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (0 : ℂ) (2 * r)⁻¹),
        ENNReal.ofReal r < mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z := by
    refine hK.eventually_forall_of_forall_eventually ?_
    rintro z ⟨w, hw, rfl⟩
    have hcont := continuousAt_mobiusModulus_prod hdet (w : OnePoint ℂ)
    have hval :
        ENNReal.ofReal r < mobiusModulus p₀.1 p₀.2.1 p₀.2.2.1 p₀.2.2.2 (w : OnePoint ℂ) := by
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      simp only [p₀, mobiusModulus_apply, zero_mul, zero_add, one_mul, add_zero, norm_one,
        ENNReal.ofReal_one]
      by_cases hw0 : w = 0
      · rw [hw0, norm_zero, ENNReal.ofReal_zero, ENNReal.div_zero one_ne_zero]
        exact ENNReal.ofReal_lt_top
      · rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos (norm_pos_iff.mpr hw0)]
        refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).mpr ?_
        rw [lt_div_iff₀ (norm_pos_iff.mpr hw0)]
        have : r * ‖w‖ ≤ r * (2 * r)⁻¹ := mul_le_mul_of_nonneg_left hw hr.le
        have hprod : r * (2 * r)⁻¹ = 1 / 2 := by field_simp
        linarith
    exact hcont.eventually (Ioi_mem_nhds hval)
  rcases _root_.eventually_nhds_iff.mp (hev_inf.and hev_K) with ⟨U, hU_prop, hU_open, hU_mem⟩
  refine ⟨U, hU_open, hU_mem, fun p hp ↦ ?_⟩
  rcases hU_prop p hp with ⟨h1, h2⟩
  refine ⟨h1.le, fun z hz ↦ ?_⟩
  cases z with
  | infty => exact Or.inl rfl
  | coe w =>
    right
    refine ⟨w, ?_, rfl⟩
    by_contra hle
    simp only [Set.mem_ofPred_eq, not_lt] at hle
    have hw : (w : OnePoint ℂ) ∈ (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (0 : ℂ) (2 * r)⁻¹) :=
      ⟨w, by simpa using hle, rfl⟩
    exact not_le_of_gt (h2 _ hw) hz

private lemma volume_pos_of_isOpen_four {U : Set (ℂ × ℂ × ℂ × ℂ)} (hU : IsOpen U)
    (hne : U.Nonempty) : (volume : Measure (ℂ × ℂ × ℂ × ℂ)) U ≠ 0 := by
  rcases hne with ⟨⟨a, b, c, d⟩, hp⟩
  rcases isOpen_prod_iff.mp hU a (b, c, d) hp with ⟨U₁, V₁, hU₁, hV₁, ha, hbcd, hsub₁⟩
  rcases isOpen_prod_iff.mp hV₁ b (c, d) hbcd with ⟨U₂, V₂, hU₂, hV₂, hb, hcd, hsub₂⟩
  rcases isOpen_prod_iff.mp hV₂ c d hcd with ⟨U₃, U₄, hU₃, hU₄, hc, hd, hsub₃⟩
  have hsub : U₁ ×ˢ (U₂ ×ˢ (U₃ ×ˢ U₄)) ⊆ U := fun ⟨x₁, x₂, x₃, x₄⟩ ⟨hx₁, hx₂, hx₃, hx₄⟩ ↦
    hsub₁ ⟨hx₁, hsub₂ ⟨hx₂, hsub₃ ⟨hx₃, hx₄⟩⟩⟩
  intro h0
  have h0' : volume U₁ * (volume U₂ * (volume U₃ * volume U₄)) = 0 := by
    rw [← Measure.prod_prod, ← Measure.volume_eq_prod, ← Measure.prod_prod,
      ← Measure.volume_eq_prod, ← Measure.prod_prod, ← Measure.volume_eq_prod]
    exact measure_mono_null hsub h0
  simp [(hU₁.measure_pos volume ⟨a, ha⟩).ne', (hU₂.measure_pos volume ⟨b, hb⟩).ne',
    (hU₃.measure_pos volume ⟨c, hc⟩).ne', (hU₄.measure_pos volume ⟨d, hd⟩).ne'] at h0'

/-- Measure-theoretic uniqueness on `OnePoint ℂ` from one-sided Lebesgue-a.e. Möbius `log_-`
potential domination (Angst–Malicet–Poly 2023, Lemma 2.7). -/
theorem amp_sphere_measure_eq_of_lintegral_logMinus_le
    (m0 : MeasurableSpace (OnePoint ℂ)) [BorelSpace (OnePoint ℂ)]
    (m₁ m₂ : ProbabilityMeasure (OnePoint ℂ))
    (hle : ∀ᵐ p : ℂ × ℂ × ℂ × ℂ ∂volume,
      (∫⁻ z : OnePoint ℂ, ENNReal.logMinus (mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z)
        ∂(m₁ : Measure (OnePoint ℂ))) ≤
      (∫⁻ z : OnePoint ℂ, ENNReal.logMinus (mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z)
        ∂(m₂ : Measure (OnePoint ℂ)))) :
    m₁ = m₂ := by
  let μ₁ : Measure (OnePoint ℂ) := (m₁ : Measure (OnePoint ℂ))
  let μ₂ : Measure (OnePoint ℂ) := (m₂ : Measure (OnePoint ℂ))
  let Φ : (ℂ × ℂ × ℂ × ℂ) × OnePoint ℂ → ℝ≥0∞ :=
    fun q ↦ ENNReal.logMinus (mobiusModulus q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)
  have hΦ_meas : Measurable Φ := by
    refine measurable_of_onePoint_cases Φ ?_ ?_
    · dsimp only [Φ]; simp only [mobiusModulus_apply]
      exact ENNReal.continuous_logMinus.measurable.comp (by fun_prop)
    · dsimp only [Φ]; simp only [mobiusModulus_infty]
      exact ENNReal.continuous_logMinus.measurable.comp (by fun_prop)
  let γ₄ : Measure (ℂ × ℂ × ℂ × ℂ) := volume.withDensity gaussWeight4
  have hγ₄_fin : IsFiniteMeasure γ₄ :=
    ⟨by simpa [γ₄] using lintegral_gaussWeight4_lt_top⟩
  have hγ₄_const : ∀ z : OnePoint ℂ,
      (∫⁻ p, Φ (p, z) ∂γ₄) = (∫⁻ p, Φ (p, OnePoint.infty) ∂γ₄) := by
    intro z
    cases z with
    | infty => rfl
    | coe z₀ =>
      calc (∫⁻ p, Φ (p, (z₀ : OnePoint ℂ)) ∂γ₄)
          = ∫⁻ p, Φ (unitaryMobiusEquiv z₀ p, OnePoint.infty) ∂γ₄ := by
              refine lintegral_congr fun p ↦ ?_
              dsimp only [Φ]
              rw [mobiusModulus_unitaryMobiusEquiv_infty]
        _ = ∫⁻ p, Φ (p, OnePoint.infty) ∂γ₄ :=
              (measurePreserving_unitaryMobiusEquiv_gauss z₀).lintegral_comp_emb
                (unitaryMobiusEquiv z₀).measurableEmbedding (fun p ↦ Φ (p, OnePoint.infty))
  have hγ₄_lt_top : (∫⁻ p, Φ (p, OnePoint.infty) ∂γ₄) < ⊤ := by
    have hm_gw : Measurable gaussWeight4 := by unfold gaussWeight4 gaussWeight1; fun_prop
    have hm1 : Measurable gaussWeight1 := by unfold gaussWeight1; fun_prop
    have hΦ_inf : Measurable fun p : ℂ × ℂ × ℂ × ℂ ↦ Φ (p, (OnePoint.infty : OnePoint ℂ)) :=
      hΦ_meas.comp (continuous_id.prodMk continuous_const).measurable
    dsimp only [γ₄]
    rw [lintegral_withDensity_eq_lintegral_mul _ hm_gw hΦ_inf]
    have hlm_gw : Measurable fun p : ℂ × ℂ × ℂ × ℂ ↦
        ENNReal.logMinus (ENNReal.ofReal ‖p.1‖) * gaussWeight4 p :=
      (ENNReal.continuous_logMinus.measurable.comp (by fun_prop)).mul hm_gw
    have hle_sum : (∫⁻ p, gaussWeight4 p * Φ (p, OnePoint.infty)) ≤
        (∫⁻ p, ENNReal.logMinus (ENNReal.ofReal ‖p.1‖) * gaussWeight4 p) +
        (∫⁻ p, ENNReal.logPlus (ENNReal.ofReal ‖p.2.2.1‖) * gaussWeight4 p) := by
      rw [← lintegral_add_left hlm_gw]
      refine lintegral_mono fun p ↦ ?_
      rw [mul_comm (gaussWeight4 p), ← add_mul]
      refine mul_le_mul_left ?_ _
      simpa [Φ, mobiusModulus_infty] using
        logMinus_div_le (ENNReal.ofReal ‖p.1‖) (ENNReal.ofReal ‖p.2.2.1‖)
    refine lt_of_le_of_lt hle_sum (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
    · have h1 : (∫⁻ p : ℂ × ℂ × ℂ × ℂ, ENNReal.logMinus (ENNReal.ofReal ‖p.1‖) * gaussWeight4 p) =
          (∫⁻ z : ℂ, ENNReal.logMinus (ENNReal.ofReal ‖z‖) * gaussWeight1 z) *
          (∫⁻ z : ℂ, gaussWeight1 z) ^ 3 := by
        have hlm : Measurable fun z : ℂ ↦
            ENNReal.logMinus (ENNReal.ofReal ‖z‖) * gaussWeight1 z :=
          (ENNReal.continuous_logMinus.measurable.comp (by fun_prop)).mul hm1
        have hm2 : Measurable fun q : ℂ × ℂ ↦ gaussWeight1 q.1 * gaussWeight1 q.2 := by fun_prop
        have hm3 : Measurable fun q : ℂ × ℂ × ℂ ↦
            gaussWeight1 q.1 * (gaussWeight1 q.2.1 * gaussWeight1 q.2.2) := by fun_prop
        have hrew : ∀ p : ℂ × ℂ × ℂ × ℂ,
            ENNReal.logMinus (ENNReal.ofReal ‖p.1‖) * gaussWeight4 p =
            (ENNReal.logMinus (ENNReal.ofReal ‖p.1‖) * gaussWeight1 p.1) *
              (gaussWeight1 p.2.1 * (gaussWeight1 p.2.2.1 * gaussWeight1 p.2.2.2)) :=
          fun _ ↦ by simp only [gaussWeight4]; ring
        simp_rw [hrew]
        rw [Measure.volume_eq_prod, lintegral_prod_mul hlm hm3,
          Measure.volume_eq_prod, lintegral_prod_mul hm1 hm2,
          Measure.volume_eq_prod, lintegral_prod_mul hm1 hm1]
        ring
      rw [h1]
      exact ENNReal.mul_lt_top lintegral_logMinus_norm_mul_gaussWeight1_lt_top
        (ENNReal.pow_lt_top lintegral_gaussWeight1_lt_top)
    · have h2 : (∫⁻ p : ℂ × ℂ × ℂ × ℂ,
          ENNReal.logPlus (ENNReal.ofReal ‖p.2.2.1‖) * gaussWeight4 p) =
          (∫⁻ z : ℂ, gaussWeight1 z) ^ 3 *
          (∫⁻ z : ℂ, ENNReal.logPlus (ENNReal.ofReal ‖z‖) * gaussWeight1 z) := by
        have hlp_m : Measurable ENNReal.logPlus := by
          rw [funext ENNReal.logPlus_def]
          exact Measurable.ite (measurableSet_singleton ⊤) measurable_const
            (Measurable.ite measurableSet_Ici
              (ENNReal.measurable_ofReal.comp (Real.measurable_log.comp ENNReal.measurable_toReal))
              measurable_const)
        have hlp : Measurable fun z : ℂ ↦
            ENNReal.logPlus (ENNReal.ofReal ‖z‖) * gaussWeight1 z :=
          (hlp_m.comp (by fun_prop)).mul hm1
        have hm2 : Measurable fun q : ℂ × ℂ ↦
            (ENNReal.logPlus (ENNReal.ofReal ‖q.1‖) * gaussWeight1 q.1) * gaussWeight1 q.2 :=
          (hlp.comp measurable_fst).mul (hm1.comp measurable_snd)
        have hm3 : Measurable fun q : ℂ × ℂ × ℂ ↦
            gaussWeight1 q.1 *
              ((ENNReal.logPlus (ENNReal.ofReal ‖q.2.1‖) * gaussWeight1 q.2.1) *
                gaussWeight1 q.2.2) :=
          (hm1.comp measurable_fst).mul (hm2.comp measurable_snd)
        have hrew : ∀ p : ℂ × ℂ × ℂ × ℂ,
            ENNReal.logPlus (ENNReal.ofReal ‖p.2.2.1‖) * gaussWeight4 p =
            gaussWeight1 p.1 * (gaussWeight1 p.2.1 *
              ((ENNReal.logPlus (ENNReal.ofReal ‖p.2.2.1‖) * gaussWeight1 p.2.2.1) *
                gaussWeight1 p.2.2.2)) := fun _ ↦ by simp only [gaussWeight4]; ring
        simp_rw [hrew]
        rw [Measure.volume_eq_prod, lintegral_prod_mul hm1 hm3,
          Measure.volume_eq_prod, lintegral_prod_mul hm1 hm2,
          Measure.volume_eq_prod, lintegral_prod_mul hlp hm1]
        ring
      rw [h2]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top lintegral_gaussWeight1_lt_top)
        lintegral_logPlus_norm_mul_gaussWeight1_lt_top
  let F₁ : ℂ × ℂ × ℂ × ℂ → ℝ≥0∞ := fun p ↦ ∫⁻ z, Φ (p, z) ∂μ₁
  let F₂ : ℂ × ℂ × ℂ × ℂ → ℝ≥0∞ := fun p ↦ ∫⁻ z, Φ (p, z) ∂μ₂
  have hF_lint (μ : Measure (OnePoint ℂ)) [IsProbabilityMeasure μ] :
      (∫⁻ p, ∫⁻ z, Φ (p, z) ∂μ ∂γ₄) = ∫⁻ p, Φ (p, OnePoint.infty) ∂γ₄ := by
    rw [lintegral_lintegral_swap (f := fun p z ↦ Φ (p, z)) hΦ_meas.aemeasurable]
    simp_rw [hγ₄_const, lintegral_const, measure_univ, mul_one]
  have hF_eq_γ₄ : F₁ =ᵐ[γ₄] F₂ := by
    refine ae_eq_of_ae_le_of_lintegral_le (withDensity_absolutelyContinuous _ _ hle)
      ?_ hΦ_meas.lintegral_prod_right'.aemeasurable ?_
    · rw [hF_lint μ₁]; exact hγ₄_lt_top.ne
    · rw [hF_lint μ₁, hF_lint μ₂]
  have hF₁_fin_γ₄ : ∀ᵐ p ∂γ₄, F₁ p ≠ ⊤ :=
    (ae_lt_top' hΦ_meas.lintegral_prod_right'.aemeasurable
      (by rw [hF_lint μ₁]; exact hγ₄_lt_top.ne)).mono fun _ hp ↦ hp.ne
  have hvol_ac : (volume : Measure (ℂ × ℂ × ℂ × ℂ)) ≪ γ₄ := by
    intro s hs
    rw [withDensity_apply'] at hs
    have hpos : ∀ p, gaussWeight4 p ≠ 0 := fun _ ↦ by
      simp only [gaussWeight4, gaussWeight1, ne_eq, mul_eq_zero, ENNReal.ofReal_eq_zero, not_or]
      exact ⟨⟨⟨not_le_of_gt (Real.exp_pos _), not_le_of_gt (Real.exp_pos _)⟩,
        not_le_of_gt (Real.exp_pos _)⟩, not_le_of_gt (Real.exp_pos _)⟩
    by_contra hne
    have h_ae : ∀ᵐ p ∂volume.restrict s, gaussWeight4 p = 0 :=
      (lintegral_eq_zero_iff (by unfold gaussWeight4 gaussWeight1; fun_prop)).mp hs
    have h_univ : (volume.restrict s) {p | gaussWeight4 p ≠ 0} = 0 := ae_iff.mp h_ae
    rw [Set.eq_univ_of_forall (s := {p : ℂ × ℂ × ℂ × ℂ | gaussWeight4 p ≠ 0}) hpos,
      Measure.restrict_apply_univ] at h_univ
    exact hne h_univ
  have hF_vol : ∀ᵐ p ∂volume, F₁ p = F₂ p ∧ F₁ p ≠ ⊤ :=
    hvol_ac (hF_eq_γ₄.and hF₁_fin_γ₄)
  let scaleNum : ℚ → ℂ × ℂ × ℂ × ℂ → ℂ × ℂ × ℂ × ℂ :=
    fun q p ↦ (((q : ℝ) : ℂ)⁻¹ * p.1, ((q : ℝ) : ℂ)⁻¹ * p.2.1, p.2.2.1, p.2.2.2)
  have hqmp : ∀ q : ℚ, 0 < q → QuasiMeasurePreserving (scaleNum q) volume volume := by
    intro q hq
    have hq_ne : ((q : ℝ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast hq.ne')
    have hsmul : QuasiMeasurePreserving (fun z : ℂ ↦ ((q : ℝ) : ℂ)⁻¹ * z) volume volume := by
      have : (fun z : ℂ ↦ ((q : ℝ) : ℂ)⁻¹ * z) = ((q : ℝ)⁻¹ • ·) := by
        ext z; simp [Complex.real_smul]
      rw [this]
      exact Measure.quasiMeasurePreserving_smul volume hq_ne
    exact hsmul.prodMap (hsmul.prodMap (QuasiMeasurePreserving.id volume))
  have hF_rat : ∀ᵐ p ∂volume, ∀ q : ℚ, 0 < q →
      F₁ (scaleNum q p) = F₂ (scaleNum q p) ∧ F₁ (scaleNum q p) ≠ ⊤ := by
    rw [ae_all_iff]; intro q; rw [ae_all_iff]; intro hq; exact (hqmp q hq).ae hF_vol
  have hsublevel_eq : ∀ᵐ p : ℂ × ℂ × ℂ × ℂ ∂volume, ∀ t : ℝ, 0 < t →
      μ₁ {z : OnePoint ℂ | mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z ≤ ENNReal.ofReal t} =
      μ₂ {z : OnePoint ℂ | mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z ≤ ENNReal.ofReal t} := by
    refine hF_rat.mono fun p hp ↦ ?_
    have h_int_eq : ∀ q : ℚ, 0 < q →
        (∫⁻ t in Set.Ioo (0 : ℝ) (q : ℝ),
          μ₁ {z | mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z ≤ ENNReal.ofReal t} *
            ENNReal.ofReal t⁻¹) =
        (∫⁻ t in Set.Ioo (0 : ℝ) (q : ℝ),
          μ₂ {z | mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z ≤ ENNReal.ofReal t} *
            ENNReal.ofReal t⁻¹) ∧
        (∫⁻ t in Set.Ioo (0 : ℝ) (q : ℝ),
          μ₁ {z | mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z ≤ ENNReal.ofReal t} *
            ENNReal.ofReal t⁻¹) ≠ ⊤ := by
      intro q hq
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      have hrep (μ : Measure (OnePoint ℂ)) [IsFiniteMeasure μ] :
          (∫⁻ z, Φ (scaleNum q p, z) ∂μ) =
          ∫⁻ t in Set.Ioo (0 : ℝ) (q : ℝ),
            μ {z | mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z ≤ ENNReal.ofReal t} *
              ENNReal.ofReal t⁻¹ := by
        have hm_ind : Measurable fun zt : OnePoint ℂ × ℝ ↦
            ({z : OnePoint ℂ | mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z ≤
              ENNReal.ofReal zt.2}.indicator (fun _ ↦ ENNReal.ofReal zt.2⁻¹) zt.1) := by
          have hs : MeasurableSet {zt : OnePoint ℂ × ℝ |
              mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 zt.1 ≤ ENNReal.ofReal zt.2} :=
            measurableSet_le ((measurable_mobiusModulus_apply p).comp measurable_fst)
              (ENNReal.measurable_ofReal.comp measurable_snd)
          exact (ENNReal.measurable_ofReal.comp (measurable_inv.comp measurable_snd)).indicator hs
        calc (∫⁻ z, Φ (scaleNum q p, z) ∂μ)
            = ∫⁻ z : OnePoint ℂ, (∫⁻ t : ℝ in Set.Ioo (0 : ℝ) (q : ℝ),
                ({z' : OnePoint ℂ | mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z' ≤
                  ENNReal.ofReal t}.indicator (fun _ ↦ ENNReal.ofReal t⁻¹) z) ∂volume) ∂μ := by
                refine lintegral_congr fun z ↦ ?_
                have hnorm : ENNReal.ofReal ‖((q : ℝ) : ℂ)⁻¹‖ = ENNReal.ofReal (q : ℝ)⁻¹ := by
                  rw [← Complex.ofReal_inv, Complex.norm_real,
                    Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le)]
                dsimp only [Φ, scaleNum]
                rw [mobiusModulus_smul_num, hnorm,
                  ← ENNReal.lintegral_indicator_mul_inv_eq_logMinus
                    (x := mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z) (r := (q : ℝ)) hq_pos]
                refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
                simp [Set.indicator_apply]
          _ = ∫⁻ t : ℝ in Set.Ioo (0 : ℝ) (q : ℝ), ∫⁻ z : OnePoint ℂ,
                ({z' : OnePoint ℂ | mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z' ≤
                  ENNReal.ofReal t}.indicator (fun _ ↦ ENNReal.ofReal t⁻¹) z) ∂μ := by
                have _ : SFinite (volume.restrict (Set.Ioo (0 : ℝ) (q : ℝ))) := inferInstance
                rw [lintegral_lintegral_swap
                  (f := fun z t ↦ ({z' : OnePoint ℂ | mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z' ≤
                    ENNReal.ofReal t}.indicator (fun _ ↦ ENNReal.ofReal t⁻¹) z))
                  hm_ind.aemeasurable]
          _ = _ := by
                refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
                have hst : MeasurableSet {z' : OnePoint ℂ |
                    mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z' ≤ ENNReal.ofReal t} :=
                  measurableSet_le (measurable_mobiusModulus_apply p) measurable_const
                rw [lintegral_indicator_const hst, mul_comm]
      rcases hp q hq with ⟨heq_q, hfin_q⟩
      rw [← hrep μ₁, ← hrep μ₂]
      exact ⟨heq_q, hfin_q⟩
    intro t₀ ht₀
    let h₁ : ℝ → ℝ≥0∞ := fun t ↦
      μ₁ {z : OnePoint ℂ | mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z ≤ ENNReal.ofReal t}
    let h₂ : ℝ → ℝ≥0∞ := fun t ↦
      μ₂ {z : OnePoint ℂ | mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z ≤ ENNReal.ofReal t}
    have hmono₁ : Monotone h₁ := fun _ _ hab ↦
      measure_mono fun _ hz ↦ le_trans hz (ENNReal.ofReal_le_ofReal hab)
    have hmono₂ : Monotone h₂ := fun _ _ hab ↦
      measure_mono fun _ hz ↦ le_trans hz (ENNReal.ofReal_le_ofReal hab)
    have hstep : ∀ n : ℕ,
        h₁ t₀ ≤ h₂ (t₀ + 1 / (n + 1 : ℝ)) ∧ h₂ t₀ ≤ h₁ (t₀ + 1 / (n + 1 : ℝ)) := by
      intro n
      rcases exists_rat_btwn (show t₀ < t₀ + 1 / (2 * (n + 1 : ℝ)) by
          have : (0 : ℝ) < 1 / (2 * (n + 1 : ℝ)) := by positivity
          linarith) with ⟨q₁, hq₁_gt, hq₁_lt⟩
      have hq₁_hi : (q₁ : ℝ) < t₀ + 1 / (n + 1 : ℝ) := by
        have : (1 : ℝ) / (2 * (n + 1 : ℝ)) < 1 / (n + 1 : ℝ) := by
          gcongr; linarith [show (0 : ℝ) < (n + 1 : ℝ) by positivity]
        linarith
      rcases exists_rat_btwn hq₁_hi with ⟨q₂, hq₂_gt, hq₂_lt⟩
      have hq₁_pos : (0 : ℚ) < q₁ := by exact_mod_cast (lt_trans ht₀ hq₁_gt)
      have hq₂_pos : (0 : ℚ) < q₂ := by
        exact_mod_cast (lt_trans (lt_trans ht₀ hq₁_gt) hq₂_gt)
      have hsplit (h : ℝ → ℝ≥0∞) :
          (∫⁻ t in Set.Ioo (0 : ℝ) (q₂ : ℝ), h t * ENNReal.ofReal t⁻¹) =
          (∫⁻ t in Set.Ioo (0 : ℝ) (q₁ : ℝ), h t * ENNReal.ofReal t⁻¹) +
          (∫⁻ t in Set.Ico (q₁ : ℝ) (q₂ : ℝ), h t * ENNReal.ofReal t⁻¹) := by
        have hdisj : Disjoint (Set.Ioo (0 : ℝ) (q₁ : ℝ)) (Set.Ico (q₁ : ℝ) (q₂ : ℝ)) :=
          Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx2.1 hx1.2
        rw [← Set.Ioo_union_Ico_eq_Ioo (lt_trans ht₀ hq₁_gt) hq₂_gt.le,
          lintegral_union measurableSet_Ico hdisj]
      rcases h_int_eq q₁ hq₁_pos with ⟨heq₁, hfin₁⟩
      rcases h_int_eq q₂ hq₂_pos with ⟨heq₂, _⟩
      have hsplit₁ := hsplit h₁
      have hsplit₂ := hsplit h₂
      dsimp only [h₁, h₂] at hsplit₁ hsplit₂
      rw [hsplit₁, hsplit₂, heq₁] at heq₂
      have hfin₂ : (∫⁻ t in Set.Ioo (0 : ℝ) (q₁ : ℝ),
          μ₂ {z | mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z ≤ ENNReal.ofReal t} *
            ENNReal.ofReal t⁻¹) ≠ ⊤ := by rw [← heq₁]; exact hfin₁
      have hico_eq :
          (∫⁻ t in Set.Ico (q₁ : ℝ) (q₂ : ℝ), h₁ t * ENNReal.ofReal t⁻¹) =
          (∫⁻ t in Set.Ico (q₁ : ℝ) (q₂ : ℝ), h₂ t * ENNReal.ofReal t⁻¹) :=
        (ENNReal.add_right_inj hfin₂).mp heq₂
      have hw_pos : 0 < ∫⁻ t in Set.Ico (q₁ : ℝ) (q₂ : ℝ), ENNReal.ofReal t⁻¹ := by
        have hvol_pos : 0 < volume (Set.Ico (q₁ : ℝ) (q₂ : ℝ)) := by
          rw [Real.volume_Ico, ENNReal.ofReal_pos]; linarith
        refine lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr
          (inv_pos.mpr (lt_trans (lt_trans ht₀ hq₁_gt) hq₂_gt))).ne' hvol_pos.ne') ?_
        rw [← setLIntegral_const]
        exact setLIntegral_mono' measurableSet_Ico fun t ht ↦
          ENNReal.ofReal_le_ofReal (inv_anti₀ (lt_of_lt_of_le (lt_trans ht₀ hq₁_gt) ht.1) ht.2.le)
      have hw_ne_top : (∫⁻ t in Set.Ico (q₁ : ℝ) (q₂ : ℝ), ENNReal.ofReal t⁻¹) ≠ ⊤ := by
        refine ne_of_lt (lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ico fun t ht ↦
          ENNReal.ofReal_le_ofReal (inv_anti₀ (lt_trans ht₀ hq₁_gt) ht.1)) ?_)
        rw [setLIntegral_const, Real.volume_Ico]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      have h_pair (ha hb : ℝ → ℝ≥0∞) (hmono_a : Monotone ha) (hmono_b : Monotone hb)
          (heq_ab : (∫⁻ t in Set.Ico (q₁ : ℝ) (q₂ : ℝ), ha t * ENNReal.ofReal t⁻¹) =
            (∫⁻ t in Set.Ico (q₁ : ℝ) (q₂ : ℝ), hb t * ENNReal.ofReal t⁻¹)) :
          ha t₀ ≤ hb (t₀ + 1 / (n + 1 : ℝ)) := by
        have hlo : ha t₀ * (∫⁻ t in Set.Ico (q₁ : ℝ) (q₂ : ℝ), ENNReal.ofReal t⁻¹) ≤
            ∫⁻ t in Set.Ico (q₁ : ℝ) (q₂ : ℝ), ha t * ENNReal.ofReal t⁻¹ := by
          rw [← lintegral_const_mul _ (by fun_prop)]
          exact setLIntegral_mono' measurableSet_Ico fun t ht ↦
            mul_le_mul_left (hmono_a (le_trans hq₁_gt.le ht.1)) _
        have hhi : (∫⁻ t in Set.Ico (q₁ : ℝ) (q₂ : ℝ), hb t * ENNReal.ofReal t⁻¹) ≤
            hb (t₀ + 1 / (n + 1 : ℝ)) *
              (∫⁻ t in Set.Ico (q₁ : ℝ) (q₂ : ℝ), ENNReal.ofReal t⁻¹) := by
          rw [← lintegral_const_mul _ (by fun_prop)]
          exact setLIntegral_mono' measurableSet_Ico fun t ht ↦
            mul_le_mul_left (hmono_b (le_trans ht.2.le hq₂_lt.le)) _
        exact (ENNReal.mul_le_mul_iff_left hw_pos.ne' hw_ne_top).mp
          (le_trans (le_trans hlo heq_ab.le) hhi)
      exact ⟨h_pair h₁ h₂ hmono₁ hmono₂ hico_eq, h_pair h₂ h₁ hmono₂ hmono₁ hico_eq.symm⟩
    have ht_lim (μ : Measure (OnePoint ℂ)) [IsFiniteMeasure μ] :
        Tendsto (fun n : ℕ ↦
          μ {z : OnePoint ℂ | mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z ≤
            ENNReal.ofReal (t₀ + 1 / (n + 1 : ℝ))})
          atTop
          (nhds (μ {z : OnePoint ℂ | mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z ≤
            ENNReal.ofReal t₀})) := by
      have hinter :
          {z : OnePoint ℂ | mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z ≤ ENNReal.ofReal t₀} =
          ⋂ n : ℕ, {z : OnePoint ℂ | mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z ≤
            ENNReal.ofReal (t₀ + 1 / (n + 1 : ℝ))} := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        refine ⟨fun hz n ↦
          le_trans hz (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))),
          fun hz ↦ ?_⟩
        by_cases htop : mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z = ⊤
        · have := hz 0; rw [htop] at this; exact absurd this (not_le_of_gt ENNReal.ofReal_lt_top)
        · rw [← ENNReal.ofReal_toReal htop] at hz ⊢
          refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε ↦ ?_)
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
          have h1 : 1 / ((N : ℝ) + 1) < ε := by
            rw [div_lt_iff₀ (by positivity)]; have h1' := (div_lt_iff₀ hε).mp hN; nlinarith
          have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hz N)
          linarith
      rw [hinter]
      refine tendsto_measure_iInter_atTop
        (fun n ↦
          (measurableSet_le (measurable_mobiusModulus_apply p) measurable_const).nullMeasurableSet)
        (fun i j hij z hz ↦ ?_) ⟨0, measure_ne_top μ _⟩
      refine le_trans hz (ENNReal.ofReal_le_ofReal ?_)
      have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      have : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    exact le_antisymm
      (le_of_tendsto_of_tendsto tendsto_const_nhds (ht_lim μ₂)
        (Eventually.of_forall fun n ↦ (hstep n).1))
      (le_of_tendsto_of_tendsto tendsto_const_nhds (ht_lim μ₁)
        (Eventually.of_forall fun n ↦ (hstep n).2))
  have h_ae_dense : ∀ {U : Set (ℂ × ℂ × ℂ × ℂ)}, IsOpen U → U.Nonempty →
      ∃ p ∈ U, ∀ t : ℝ, 0 < t →
        μ₁ {z | mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z ≤ ENNReal.ofReal t} =
        μ₂ {z | mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z ≤ ENNReal.ofReal t} := by
    intro U hU_open hU_ne
    by_contra hempty; push Not at hempty
    have hsub : U ⊆ {p | ∀ t : ℝ, 0 < t →
        μ₁ {z | mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z ≤ ENNReal.ofReal t} =
        μ₂ {z | mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z ≤ ENNReal.ofReal t}}ᶜ := by
      intro p hpU hpG; rcases hempty p hpU with ⟨t, ht, hne⟩; exact hne (hpG t ht)
    exact volume_pos_of_isOpen_four hU_open hU_ne (measure_mono_null hsub (ae_iff.mp hsublevel_eq))
  have hclosed_le : ∀ (z₀ : ℂ) (R : ℝ), 0 < R →
      μ₁ (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall z₀ R) ≤
      μ₂ (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall z₀ R) := by
    intro z₀ R hR
    have hball_le : ∀ r' r : ℝ, 0 < r' → r' < r →
        μ₁ (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall z₀ r') ≤
        μ₂ (((↑) : ℂ → OnePoint ℂ) '' Metric.ball z₀ r) := by
      intro r' r hr' hrr
      rcases exists_nhds_ball_mobius_sandwich z₀ hr' hrr with ⟨U, hU_open, hU_mem, hU_prop⟩
      rcases h_ae_dense hU_open ⟨_, hU_mem⟩ with ⟨p, hpU, hpG⟩
      rcases hU_prop p hpU with ⟨hsub₁, hsub₂⟩
      calc μ₁ (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall z₀ r')
          ≤ μ₁ {z | mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z ≤ ENNReal.ofReal ((r' + r) / 2)} :=
            measure_mono hsub₁
        _ = μ₂ {z | mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z ≤ ENNReal.ofReal ((r' + r) / 2)} :=
            hpG _ (half_pos (add_pos hr' (lt_trans hr' hrr)))
        _ ≤ μ₂ (((↑) : ℂ → OnePoint ℂ) '' Metric.ball z₀ r) := measure_mono hsub₂
    have hopen_ball_le : ∀ r : ℝ, 0 < r →
        μ₁ (((↑) : ℂ → OnePoint ℂ) '' Metric.ball z₀ r) ≤
        μ₂ (((↑) : ℂ → OnePoint ℂ) '' Metric.ball z₀ r) := by
      intro r hr
      let rad : ℕ → ℝ := fun n ↦ r * (1 - 1 / (n + 2 : ℝ))
      have hrad_pos (n : ℕ) : 0 < rad n :=
        mul_pos hr (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith)))
      have hrad_lt (n : ℕ) : rad n < r := mul_lt_of_lt_one_right hr (sub_lt_self _ (by positivity))
      have hunion : (((↑) : ℂ → OnePoint ℂ) '' Metric.ball z₀ r) =
          ⋃ n : ℕ, (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall z₀ (rad n)) := by
        ext z; simp only [Set.mem_image, Metric.mem_ball, Metric.mem_closedBall, Set.mem_iUnion]
        refine ⟨?_, fun ⟨n, w, hw, hzw⟩ ↦ ⟨w, lt_of_le_of_lt hw (hrad_lt n), hzw⟩⟩
        rintro ⟨w, hw, rfl⟩
        obtain ⟨N, hN⟩ := exists_nat_gt (r / (r - dist w z₀))
        refine ⟨N, w, ?_, rfl⟩
        have h1 : r < (N : ℝ) * (r - dist w z₀) := (div_lt_iff₀ (sub_pos.mpr hw)).mp hN
        have h2 : r / ((N : ℝ) + 2) < r - dist w z₀ := by
          rw [div_lt_iff₀ (by positivity)]; nlinarith
        simp only [rad]; linarith [show r * (1 - 1 / ((N : ℝ) + 2)) = r - r / ((N : ℝ) + 2) by ring]
      conv_lhs => rw [hunion]
      let sBall : ℕ → Set (OnePoint ℂ) := fun n ↦
        ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall z₀ (rad n)
      have hlim := tendsto_measure_iUnion_atTop (μ := μ₁) (s := sBall)
        (fun i j hij ↦ Set.image_mono (Metric.closedBall_subset_closedBall (by
          change r * (1 - 1 / ((i : ℝ) + 2)) ≤ r * (1 - 1 / ((j : ℝ) + 2))
          have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
          have hi_nonneg : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
          have : 1 / ((j : ℝ) + 2) ≤ 1 / ((i : ℝ) + 2) :=
            one_div_le_one_div_of_le (by linarith) (by linarith)
          nlinarith)))
      exact le_of_tendsto_of_tendsto hlim tendsto_const_nhds
        (Eventually.of_forall fun n ↦ hball_le (rad n) r (hrad_pos n) (hrad_lt n))
    have hinter : (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall z₀ R) =
        ⋂ n : ℕ, (((↑) : ℂ → OnePoint ℂ) '' Metric.ball z₀ (R + 1 / (n + 1 : ℝ))) := by
      ext z; simp only [Set.mem_image, Metric.mem_closedBall, Metric.mem_ball, Set.mem_iInter]
      refine ⟨fun ⟨w, hw, hzw⟩ n ↦ ⟨w, ?_, hzw⟩, fun hz ↦ ?_⟩
      · exact lt_of_le_of_lt hw (by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity])
      rcases hz 0 with ⟨w, _, rfl⟩
      refine ⟨w, le_of_forall_pos_le_add fun ε hε ↦ ?_, rfl⟩
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      rcases hz N with ⟨w', hw', hww'⟩
      cases OnePoint.coe_injective hww'
      have h1 : 1 / ((N : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hε).mp hN; nlinarith
      linarith
    conv_rhs => rw [hinter]
    let sClosed : ℕ → Set (OnePoint ℂ) := fun n ↦
      ((↑) : ℂ → OnePoint ℂ) '' Metric.ball z₀ (R + 1 / (n + 1 : ℝ))
    have hemb := (OnePoint.isOpenEmbedding_coe (X := ℂ)).measurableEmbedding
    have hlim := tendsto_measure_iInter_atTop (μ := μ₂) (s := sClosed)
      (fun n ↦ (hemb.measurableSet_image.mpr Metric.isOpen_ball.measurableSet).nullMeasurableSet)
      (fun i j hij ↦ Set.image_mono (Metric.ball_subset_ball (by
        have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
        have : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith)))
      ⟨0, measure_ne_top μ₂ _⟩
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall fun n ↦
      (measure_mono (Set.image_mono (Metric.closedBall_subset_ball (by
        linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity])))).trans
        (hopen_ball_le (R + 1 / (n + 1 : ℝ)) (by positivity)))
  have hinfty_le : μ₁ {OnePoint.infty} ≤ μ₂ {OnePoint.infty} := by
    let sInf : ℕ → Set (OnePoint ℂ) := fun n ↦
      {OnePoint.infty} ∪ (((↑) : ℂ → OnePoint ℂ) '' {w : ℂ | (2 * (1 / (n + 1 : ℝ)))⁻¹ < ‖w‖})
    have hstep_inf : ∀ n : ℕ, μ₁ {OnePoint.infty} ≤ μ₂ (sInf n) := by
      intro n
      have hr : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      rcases exists_nhds_infty_mobius_sandwich hr with ⟨U, hU_open, hU_mem, hU_prop⟩
      rcases h_ae_dense hU_open ⟨_, hU_mem⟩ with ⟨p, hpU, hpG⟩
      rcases hU_prop p hpU with ⟨hmem_inf, hsub_inf⟩
      calc μ₁ ({OnePoint.infty} : Set (OnePoint ℂ))
          ≤ μ₁ {z | mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z ≤
              ENNReal.ofReal (1 / (n + 1 : ℝ))} :=
            measure_mono (Set.singleton_subset_iff.mpr hmem_inf)
        _ = μ₂ {z | mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z ≤
              ENNReal.ofReal (1 / (n + 1 : ℝ))} := hpG _ hr
        _ ≤ μ₂ (sInf n) := measure_mono hsub_inf
    have hinter : ({OnePoint.infty} : Set (OnePoint ℂ)) = ⋂ n : ℕ, sInf n := by
      ext z; simp only [sInf, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_union, Set.mem_image,
        Set.mem_ofPred_eq]
      refine ⟨fun h n ↦ Or.inl h, fun hz ↦ ?_⟩
      cases z with
      | infty => rfl
      | coe w =>
        exfalso
        obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖w‖)
        rcases hz N with h | ⟨w', hw', hww'⟩
        · exact absurd h (OnePoint.coe_ne_infty w)
        · cases OnePoint.coe_injective hww'
          have hinv : (2 * (1 / ((N : ℝ) + 1)))⁻¹ = ((N : ℝ) + 1) / 2 := by field_simp
          rw [hinv] at hw'; linarith
    have hemb := (OnePoint.isOpenEmbedding_coe (X := ℂ)).measurableEmbedding
    have hlim := tendsto_measure_iInter_atTop (μ := μ₂) (s := sInf)
      (fun n ↦ (NullMeasurableSet.union (measurableSet_singleton OnePoint.infty).nullMeasurableSet
        (hemb.measurableSet_image.mpr
          (isOpen_lt continuous_const continuous_norm).measurableSet).nullMeasurableSet))
      (fun i j hij ↦ Set.union_subset_union_right _ (Set.image_mono fun w hw ↦ by
        simp only [Set.mem_ofPred_eq] at hw ⊢
        have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
        have hle' : (2 * (1 / ((i : ℝ) + 1)))⁻¹ ≤ (2 * (1 / ((j : ℝ) + 1)))⁻¹ := by
          field_simp; linarith
        exact hle'.trans_lt hw))
      ⟨0, measure_ne_top μ₂ _⟩
    conv_rhs => rw [hinter]
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hstep_inf)
  have hemb := (OnePoint.isOpenEmbedding_coe (X := ℂ)).measurableEmbedding
  let ν₁ : Measure ℂ := μ₁.comap ((↑) : ℂ → OnePoint ℂ)
  let ν₂ : Measure ℂ := μ₂.comap ((↑) : ℂ → OnePoint ℂ)
  have hν_apply (μ : Measure (OnePoint ℂ)) (s : Set ℂ) (hs : MeasurableSet s) :
      μ.comap ((↑) : ℂ → OnePoint ℂ) s = μ (((↑) : ℂ → OnePoint ℂ) '' s) :=
    Measure.comap_apply ((↑) : ℂ → OnePoint ℂ) hemb.injective
      (fun _ ht ↦ hemb.measurableSet_image.mpr ht) _ hs
  have hν₁_fin : IsFiniteMeasure ν₁ :=
    ⟨by rw [hν_apply μ₁ Set.univ MeasurableSet.univ]; exact measure_lt_top μ₁ _⟩
  have hν₂_fin : IsFiniteMeasure ν₂ :=
    ⟨by rw [hν_apply μ₂ Set.univ MeasurableSet.univ]; exact measure_lt_top μ₂ _⟩
  let ν : Measure ℂ := ν₁ + ν₂
  have hrn_le : ν₁.rnDeriv ν ≤ᵐ[ν] ν₂.rnDeriv ν := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν₁ ν, Besicovitch.ae_tendsto_rnDeriv ν₂ ν]
      with x hx₁ hx₂
    refine le_of_tendsto_of_tendsto hx₁ hx₂ ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [Set.mem_Ioi] at hr
    refine ENNReal.div_le_div_right ?_ _
    rw [hν_apply μ₁ _ Metric.isClosed_closedBall.measurableSet,
      hν_apply μ₂ _ Metric.isClosed_closedBall.measurableSet]
    exact hclosed_le x r hr
  have hν_le : ν₁ ≤ ν₂ := by
    have hac₁ : ν₁ ≪ ν := (Measure.le_add_right le_rfl).absolutelyContinuous
    have hac₂ : ν₂ ≪ ν := (Measure.le_add_left le_rfl).absolutelyContinuous
    calc ν₁ = ν.withDensity (ν₁.rnDeriv ν) := (Measure.withDensity_rnDeriv_eq ν₁ ν hac₁).symm
      _ ≤ ν.withDensity (ν₂.rnDeriv ν) := withDensity_mono hrn_le
      _ = ν₂ := Measure.withDensity_rnDeriv_eq ν₂ ν hac₂
  have hrange_compl : (Set.range ((↑) : ℂ → OnePoint ℂ))ᶜ = {OnePoint.infty} := by
    ext z; cases z <;> simp
  have hsum (μ : Measure (OnePoint ℂ)) [IsProbabilityMeasure μ] :
      μ (Set.range ((↑) : ℂ → OnePoint ℂ)) + μ {OnePoint.infty} = 1 := by
    rw [← hrange_compl, measure_add_measure_compl hemb.measurableSet_range]; exact measure_univ
  have hrange_le :
      μ₁ (Set.range ((↑) : ℂ → OnePoint ℂ)) ≤ μ₂ (Set.range ((↑) : ℂ → OnePoint ℂ)) := by
    rw [← Set.image_univ, ← hν_apply μ₁ Set.univ MeasurableSet.univ,
      ← hν_apply μ₂ Set.univ MeasurableSet.univ]; exact hν_le Set.univ
  have hrange_eq :
      μ₁ (Set.range ((↑) : ℂ → OnePoint ℂ)) = μ₂ (Set.range ((↑) : ℂ → OnePoint ℂ)) := by
    have heq_mid : μ₂ (Set.range ((↑) : ℂ → OnePoint ℂ)) + μ₁ {OnePoint.infty} =
        μ₁ (Set.range ((↑) : ℂ → OnePoint ℂ)) + μ₁ {OnePoint.infty} := by
      rw [hsum μ₁]
      exact le_antisymm (by rw [← hsum μ₂]; exact add_le_add_right hinfty_le _)
        (by rw [← hsum μ₁]; exact add_le_add_left hrange_le _)
    exact ((ENNReal.add_left_inj (measure_ne_top μ₁ {OnePoint.infty})).mp heq_mid).symm
  have hν_eq : ν₁ = ν₂ := by
    ext s hs
    have h1 : ν₁ s + ν₁ sᶜ = ν₂ s + ν₂ sᶜ := by
      rw [measure_add_measure_compl hs, measure_add_measure_compl hs,
        hν_apply μ₁ Set.univ MeasurableSet.univ, hν_apply μ₂ Set.univ MeasurableSet.univ,
        Set.image_univ, hrange_eq]
    have hmid : ν₂ s + ν₁ sᶜ = ν₁ s + ν₁ sᶜ :=
      le_antisymm (by rw [h1]; exact add_le_add_right (hν_le sᶜ) _) (add_le_add_left (hν_le s) _)
    exact ((ENNReal.add_left_inj (measure_ne_top ν₁ sᶜ)).mp hmid).symm
  refine Subtype.ext (Measure.ext fun S hS ↦ ?_)
  change μ₁ S = μ₂ S
  have hdisj : Disjoint (S ∩ Set.range ((↑) : ℂ → OnePoint ℂ))
      (S ∩ ({OnePoint.infty} : Set (OnePoint ℂ))) :=
    Set.disjoint_left.mpr fun z hz1 hz2 ↦ by
      rcases hz1.2 with ⟨w, rfl⟩; exact OnePoint.coe_ne_infty w hz2.2
  have himg_eq : S ∩ Set.range ((↑) : ℂ → OnePoint ℂ) =
      ((↑) : ℂ → OnePoint ℂ) '' (((↑) : ℂ → OnePoint ℂ) ⁻¹' S) := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨hz, w, hw⟩ ↦ ⟨w, hw ▸ hz, hw⟩, fun ⟨w, hw, hzw⟩ ↦ ⟨hzw ▸ hw, w, hzw⟩⟩
  have hS_split : S = (S ∩ Set.range ((↑) : ℂ → OnePoint ℂ)) ∪
      (S ∩ ({OnePoint.infty} : Set (OnePoint ℂ))) := by
    rw [← Set.inter_union_distrib_left, ← hrange_compl, Set.union_compl_self, Set.inter_univ]
  rw [hS_split, measure_union hdisj (hS.inter (measurableSet_singleton OnePoint.infty)),
    measure_union hdisj (hS.inter (measurableSet_singleton OnePoint.infty)), himg_eq,
    ← hν_apply μ₁ _ (hemb.measurable hS), ← hν_apply μ₂ _ (hemb.measurable hS)]
  change ν₁ _ + _ = ν₂ _ + _; rw [hν_eq]; congr 1
  rcases Set.subset_singleton_iff_eq.mp
    (Set.inter_subset_right (s := S) (t := ({OnePoint.infty} : Set (OnePoint ℂ)))) with h0 | h1
  · rw [h0]; simp
  · rw [h1]; exact ((ENNReal.add_right_inj
      (measure_ne_top μ₁ (Set.range ((↑) : ℂ → OnePoint ℂ)))).mp
      (by rw [hsum μ₁, ← hsum μ₂, hrange_eq]))

/-- Non-vacuity witness: two equal Dirac measures at `0` satisfy the hypotheses of
`amp_sphere_measure_eq_of_lintegral_logMinus_le`. -/
theorem amp_sphere_measure_eq_witness_dirac
    (m0 : MeasurableSpace (OnePoint ℂ)) [BorelSpace (OnePoint ℂ)] :
    let m : ProbabilityMeasure (OnePoint ℂ) :=
      ⟨Measure.dirac ((0 : ℂ) : OnePoint ℂ), Measure.dirac.isProbabilityMeasure⟩
    (∀ᵐ p : ℂ × ℂ × ℂ × ℂ ∂volume,
      (∫⁻ z : OnePoint ℂ, ENNReal.logMinus (mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z)
        ∂(m : Measure (OnePoint ℂ))) ≤
      (∫⁻ z : OnePoint ℂ, ENNReal.logMinus (mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z)
        ∂(m : Measure (OnePoint ℂ)))) ∧ m = m :=
  ⟨Eventually.of_forall fun _ ↦ le_rfl, by
    have h1 : (Measure.dirac ((0 : ℂ) : OnePoint ℂ)) {((0 : ℂ) : OnePoint ℂ)} = 1 := by
      rw [Measure.dirac_apply' _ isClosed_singleton.measurableSet]; simp
    exact Subtype.ext (Measure.ext fun s _ ↦ by
      rw [← mul_one ((Measure.dirac ((0 : ℂ) : OnePoint ℂ)) s), ← h1])⟩

/-- Sharpness witness: replacing the a.e. quantifier over `(a, b, c, d)` by a single fixed Möbius
tuple fails to enforce `m₁ = m₂`. -/
theorem not_amp_sphere_measure_eq_of_one_point_le
    (m0 : MeasurableSpace (OnePoint ℂ)) [BorelSpace (OnePoint ℂ)] :
    let m₁ : ProbabilityMeasure (OnePoint ℂ) :=
      ⟨Measure.dirac ((2 : ℂ) : OnePoint ℂ), Measure.dirac.isProbabilityMeasure⟩
    let m₂ : ProbabilityMeasure (OnePoint ℂ) :=
      ⟨Measure.dirac ((0 : ℂ) : OnePoint ℂ), Measure.dirac.isProbabilityMeasure⟩
    (∫⁻ z : OnePoint ℂ, ENNReal.logMinus (mobiusModulus 1 0 0 1 z) ∂(m₁ : Measure (OnePoint ℂ))) ≤
    (∫⁻ z : OnePoint ℂ, ENNReal.logMinus (mobiusModulus 1 0 0 1 z) ∂(m₂ : Measure (OnePoint ℂ))) ∧
    m₁ ≠ m₂ := by
  refine ⟨?_, fun heq ↦ ?_⟩
  · have hmeas : Measurable fun z : OnePoint ℂ ↦ ENNReal.logMinus (mobiusModulus 1 0 0 1 z) :=
      (ENNReal.continuous_logMinus.comp (continuous_mobiusModulus (by norm_num))).measurable
    change (∫⁻ z, ENNReal.logMinus (mobiusModulus 1 0 0 1 z)
      ∂(Measure.dirac ((2 : ℂ) : OnePoint ℂ))) ≤ _
    rw [lintegral_dirac' _ hmeas]
    simp [mobiusModulus_apply, ENNReal.logMinus_eq_zero_of_one_le]
  · have hdir := congrArg (fun m : ProbabilityMeasure (OnePoint ℂ) ↦
      (m : Measure (OnePoint ℂ)) {((2 : ℂ) : OnePoint ℂ)}) heq
    simp [Measure.dirac_apply'] at hdir

end AMPUniqueness
end Complex
end
