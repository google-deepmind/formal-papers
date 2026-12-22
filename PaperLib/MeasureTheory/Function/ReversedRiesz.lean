/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.MeasureTheory.Function.SchwarzRearrangement

import PaperLib.MeasureTheory.Function.RieszRearrangement
import PaperLib.MeasureTheory.Function.SymmetricRearrangement
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Radial Potential Monotonicity and the Reversed Riesz Rearrangement Inequality

Establishes radial symmetry and radial nondecreasing monotonicity of positive-exponent power
potentials `x ↦ ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ γ) * F ‖y‖` (`γ > 0`) for radially nonincreasing
profiles `F` on finite-dimensional real inner product spaces, proves the unweighted Ngô–Nguyen
reversed Riesz rearrangement inequality in both extended-nonnegative (`ℝ≥0∞`) and real Bochner
(`ℝ`) forms via complementary layer-cake decomposition and classical Riesz rearrangement, and
provides concrete strictness, positive-equality, and negative-exponent sharpness witnesses on
`ℝ²`.

## Main declarations

- Radial symmetry and monotonicity of positive-exponent power potentials:
  `MeasureTheory.{lintegral_rpow_norm_sub_ball_le_of_norm_le,
  lintegral_rpow_norm_sub_mul_radial_eq_of_norm_eq,
  lintegral_rpow_norm_sub_mul_radial_le_of_norm_le,
  lintegral_rpow_norm_sub_mul_radial_le_of_norm_le_fin,
  lintegral_rpow_norm_sub_mul_schwarzRearrangement_le_of_norm_le,
  lintegral_rpow_norm_sub_mul_schwarzRearrangement_le_of_norm_le_fin}`.
- Unweighted reversed Riesz rearrangement inequality:
  `MeasureTheory.{lintegral_rpow_norm_sub_schwarzRearrangement_le,
  lintegral_rpow_norm_sub_ofReal_schwarzRearrangement_le,
  integral_rpow_norm_sub_schwarzRearrangement_le,
  integral_rpow_norm_sub_schwarzRearrangement_le_of_integrable}`.
- Concrete strictness, equality, and `γ = -1` sharpness witnesses on `ℝ²`:
  `MeasureTheory.{exists_reversed_riesz_fin_two_strict, exists_pos_reversed_riesz_fin_two_eq,
  not_reversed_riesz_neg_rpow_fin_two, exists_radial_potential_strict_and_not_neg}`.

## References

* Tiantian Zhou, Yutian Lei, *Reversed inequality of the Herbst-type and the related
  Euler-Lagrange system*, arXiv:2607.05928 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Metric Set
open scoped ENNReal RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### Radial monotonicity of positive-exponent power potentials -/

section RadialPotentialMonotonicity

private lemma rpow_eq_sq_rpow_half {a : ℝ} (ha : 0 ≤ a) (γ : ℝ) : a ^ γ = (a ^ 2) ^ (γ / 2) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rcases eq_or_ne γ 0 with rfl | hγ
    · simp
    · rw [Real.zero_rpow hγ, zero_pow two_ne_zero, Real.zero_rpow (div_ne_zero hγ two_ne_zero)]
  · rw [← Real.rpow_two a, ← Real.rpow_mul (lt_of_le_of_ne ha (Ne.symm ha0)).le,
      show (2 : ℝ) * (γ / 2) = γ by ring]

private lemma setLIntegral_Ioo_le_of_abs_le {g : ℝ → ℝ≥0∞}
    (hg_even : ∀ u, g (-u) = g u) (hg_mono : ∀ ⦃u v : ℝ⦄, 0 ≤ u → u ≤ v → g u ≤ g v)
    {p₁ q₁ p₂ q₂ : ℝ} (hlen : q₁ - p₁ = q₂ - p₂)
    (huv : ∀ u ∈ Ioo p₁ q₁, ∀ v ∈ Ioo p₂ q₂, |u| ≤ |v|) :
    ∫⁻ u in Ioo p₁ q₁, g u ≤ ∫⁻ v in Ioo p₂ q₂, g v := by
  let d : ℝ := p₂ - p₁
  have hmem : ∀ u : ℝ, u + d ∈ Ioo p₂ q₂ ↔ u ∈ Ioo p₁ q₁ := fun u ↦ by
    simp only [mem_Ioo, d]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith [hlen]
  rw [show ∫⁻ v in Ioo p₂ q₂, g v = ∫⁻ u in Ioo p₁ q₁, g (u + d) by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
      ← (measurePreserving_add_right volume d).lintegral_comp_emb
        (Homeomorph.addRight d).measurableEmbedding ((Ioo p₂ q₂).indicator g)]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ Ioo p₁ q₁
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem ((hmem u).mpr hu)]
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt (hmem u).mp hu)]]
  refine setLIntegral_mono' measurableSet_Ioo fun u hu ↦ ?_
  have habs : ∀ x : ℝ, g x = g |x| := fun x ↦ by
    rcases le_total 0 x with h | h <;> [rw [abs_of_nonneg h]; rw [abs_of_nonpos h, hg_even]]
  rw [habs u, habs (u + d)]; exact hg_mono (abs_nonneg u) (huv u hu (u + d) ((hmem u).mpr hu))

private lemma Ioo_ae_eq_union_Ioo' {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b) :
    (Ioo a b : Set ℝ) =ᵐ[volume] Ioo a m ∪ Ioo m b :=
  ae_eq_set.2 ⟨measure_mono_null (t := {m}) (fun _ ⟨⟨h1, h2⟩, hnot⟩ ↦ by
    simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hnot
    exact le_antisymm (hnot.2.resolve_right (not_le.2 h2)) (hnot.1.resolve_left (not_le.2 h1)))
    (measure_singleton _), by
      rw [Set.sdiff_eq_empty.2
        (union_subset (Ioo_subset_Ioo_right hmb) (Ioo_subset_Ioo_left ham)), measure_empty]⟩

private lemma lintegral_Ioo_even_monotone_shift_le {g : ℝ → ℝ≥0∞}
    (hg_even : ∀ u, g (-u) = g u) (hg_mono : ∀ ⦃u v : ℝ⦄, 0 ≤ u → u ≤ v → g u ≤ g v)
    {a r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    ∫⁻ s in Ioo (-a) a, g (r₁ - s) ≤ ∫⁻ s in Ioo (-a) a, g (r₂ - s) := by
  have hshift : ∀ r : ℝ, ∫⁻ s in Ioo (-a) a, g (r - s) = ∫⁻ u in Ioo (r - a) (r + a), g u := by
    intro r; have hmem : ∀ s : ℝ, r - s ∈ Ioo (r - a) (r + a) ↔ s ∈ Ioo (-a) a := fun s ↦ by
      simp only [mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
      ← (Measure.measurePreserving_sub_left (volume : Measure ℝ) r).lintegral_comp_emb
        (Homeomorph.subLeft r).measurableEmbedding ((Ioo (r - a) (r + a)).indicator g)]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : s ∈ Ioo (-a) a
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem ((hmem s).mpr hs)]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (mt (hmem s).mp hs)]
  rw [hshift r₁, hshift r₂]; rcases le_or_gt (r₁ + a) (r₂ - a) with hdisj | hlap
  · exact setLIntegral_Ioo_le_of_abs_le hg_even hg_mono (by ring) fun u hu v hv ↦
      (abs_le.mpr ⟨by linarith [hu.1, hr₁], hu.2.le⟩).trans
        (le_trans (le_trans hdisj hv.1.le) (le_abs_self v))
  · have hdisj_Ioo : ∀ x y z : ℝ, Disjoint (Ioo x y) (Ioo y z) :=
      fun _ _ _ ↦ Set.disjoint_left.2 fun _ h1 h2 ↦ (h1.2.trans h2.1).false
    rw [setLIntegral_congr (Ioo_ae_eq_union_Ioo' (a := r₁ - a) (m := r₂ - a) (b := r₁ + a)
        (by linarith [hr]) hlap.le), lintegral_union measurableSet_Ioo (hdisj_Ioo _ _ _),
      setLIntegral_congr (Ioo_ae_eq_union_Ioo' (a := r₂ - a) (m := r₁ + a) (b := r₂ + a)
        hlap.le (by linarith [hr])), lintegral_union measurableSet_Ioo (hdisj_Ioo _ _ _),
      add_comm (∫⁻ x in Ioo (r₂ - a) (r₁ + a), g x)]
    exact add_le_add_left (setLIntegral_Ioo_le_of_abs_le hg_even hg_mono (by ring)
      fun u hu v hv ↦ (abs_le.mpr ⟨by linarith [hu.1, hr₁], by linarith [hu.2, hlap]⟩).trans
        (le_trans hv.1.le (le_abs_self v))) _

private lemma measurable_comp_norm_of_antitoneOn {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {F : ℝ → ℝ≥0∞} (hF : AntitoneOn F (Ici 0)) :
    Measurable (fun y : E ↦ F ‖y‖) := by
  have heq : (fun y : E ↦ F ‖y‖) = fun y : E ↦ F (max ‖y‖ 0) :=
    funext fun y ↦ by rw [max_eq_left (norm_nonneg y)]
  have hanti : Antitone (fun r : ℝ ↦ F (max r 0)) := fun r₁ r₂ hr ↦
    hF (by simp) (by simp) (max_le_max hr le_rfl)
  rw [heq]; exact hanti.measurable.comp measurable_norm

private lemma ennreal_eq_lintegral_indicator_Ioi (a : ℝ≥0∞) :
    a = ∫⁻ t in Ioi (0 : ℝ), {v : ℝ | ENNReal.ofReal v < a}.indicator (1 : ℝ → ℝ≥0∞) t := by
  have hm := measurableSet_lt ENNReal.measurable_ofReal (measurable_const (a := a))
  rw [lintegral_indicator_one hm, Measure.restrict_apply hm]
  rcases eq_or_ne a ∞ with rfl | ha
  · rw [show {v : ℝ | ENNReal.ofReal v < ∞} ∩ Ioi (0 : ℝ) = Ioi 0 by ext; simp, Real.volume_Ioi]
  · rw [show {v : ℝ | ENNReal.ofReal v < a} ∩ Ioi (0 : ℝ) = Ioo 0 a.toReal by
      ext v; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, (ENNReal.ofReal_lt_iff_lt_toReal h2.le ha).1 h1⟩,
        fun ⟨h1, h2⟩ ↦ ⟨(ENNReal.ofReal_lt_iff_lt_toReal h1.le ha).2 h2, h1⟩⟩,
      Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal ha]

section GeneralSpaceRadial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Radial monotonicity of positive-exponent power potentials of centered balls under standard
Lean axioms: for `0 < γ`, `R : ℝ`, and `‖x₁‖ ≤ ‖x₂‖`,
`∫⁻ y in ball 0 R, ‖x₁ - y‖ ^ γ ≤ ∫⁻ y in ball 0 R, ‖x₂ - y‖ ^ γ`. -/
theorem lintegral_rpow_norm_sub_ball_le_of_norm_le [Nontrivial E] {γ : ℝ} (hγ : 0 < γ)
    (R : ℝ) {x₁ x₂ : E} (hx : ‖x₁‖ ≤ ‖x₂‖) :
    ∫⁻ y in ball (0 : E) R, ENNReal.ofReal (‖x₁ - y‖ ^ γ) ≤
      ∫⁻ y in ball (0 : E) R, ENNReal.ofReal (‖x₂ - y‖ ^ γ) := by
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.mpr hR]
  obtain ⟨e₀, he₀⟩ := exists_norm_eq E zero_le_one
  have hrot : ∀ x : E, ∫⁻ y in ball (0 : E) R, ENNReal.ofReal (‖x - y‖ ^ γ) =
      ∫⁻ y in ball (0 : E) R, ENNReal.ofReal (‖‖x‖ • e₀ - y‖ ^ γ) := fun x ↦ by
    let T := Submodule.reflection (ℝ ∙ (x - ‖x‖ • e₀))ᗮ
    have hTx : T x = ‖x‖ • e₀ := Submodule.reflection_sub (by simp [norm_smul, he₀])
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
      ← T.measurePreserving.lintegral_comp_emb T.toHomeomorph.measurableEmbedding
        ((ball (0 : E) R).indicator (fun z ↦ ENNReal.ofReal (‖‖x‖ • e₀ - z‖ ^ γ)))]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ ball (0 : E) R
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (by simpa [T.norm_map] using hy),
        ← hTx, ← map_sub, T.norm_map]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (by simpa [T.norm_map] using hy)]
  rw [hrot x₁, hrot x₂]
  have hm_ind : ∀ r : ℝ, Measurable ((ball (0 : E) R).indicator
      (fun y : E ↦ ENNReal.ofReal (‖r • e₀ - y‖ ^ γ))) := fun r ↦
    Measurable.indicator (by fun_prop) measurableSet_ball
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
    TauCeti.lintegral_eq_lintegral_lintegral_line e₀ he₀ (hm_ind ‖x₁‖).aemeasurable,
    TauCeti.lintegral_eq_lintegral_lintegral_line e₀ he₀ (hm_ind ‖x₂‖).aemeasurable]
  refine lintegral_mono fun w ↦ ?_
  rcases le_or_gt (R ^ 2) (‖w‖ ^ 2) with hw | hw
  · have hzero : ∀ r : ℝ, ∫⁻ s : ℝ, (ball (0 : E) R).indicator
        (fun y : E ↦ ENNReal.ofReal (‖r • e₀ - y‖ ^ γ)) ((w : E) + s • e₀) = 0 := fun r ↦
      lintegral_eq_zero_of_ae_eq_zero (.of_forall fun s ↦ by
        simp [show (w : E) + s • e₀ ∉ ball (0 : E) R by
          rw [mem_ball_zero_iff, not_lt, ← sq_le_sq₀ hR.le (norm_nonneg _),
            TauCeti.norm_add_smul_sq e₀ he₀ w s]; linarith [sq_nonneg s]])
    simp [hzero]
  · let a : ℝ := Real.sqrt (R ^ 2 - ‖w‖ ^ 2)
    have ha : 0 < a := Real.sqrt_pos.mpr (sub_pos.mpr hw)
    let g : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal ((‖w‖ ^ 2 + u ^ 2) ^ (γ / 2))
    have heval : ∀ r : ℝ, (∫⁻ s : ℝ, (ball (0 : E) R).indicator
          (fun y : E ↦ ENNReal.ofReal (‖r • e₀ - y‖ ^ γ)) ((w : E) + s • e₀)) =
          ∫⁻ s in Ioo (-a) a, g (r - s) := fun r ↦ by
      rw [← lintegral_indicator measurableSet_Ioo]; refine lintegral_congr fun s ↦ ?_
      have hmem : (w : E) + s • e₀ ∈ ball (0 : E) R ↔ s ∈ Ioo (-a) a := by
        rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) hR.le,
          TauCeti.norm_add_smul_sq e₀ he₀ w s, mem_Ioo]
        have ha2 : a ^ 2 = R ^ 2 - ‖w‖ ^ 2 := Real.sq_sqrt (sub_pos.mpr hw).le
        exact ⟨fun hlt ↦ abs_lt.mp ((sq_lt_sq₀ (abs_nonneg s) ha.le).mp
            (by simpa [sq_abs] using show s ^ 2 < a ^ 2 by linarith)),
          fun hs ↦ by
            have := (sq_lt_sq₀ (abs_nonneg s) ha.le).mpr (abs_lt.mpr hs)
            simp only [sq_abs] at this; linarith⟩
      by_cases hs : s ∈ Ioo (-a) a
      · rw [Set.indicator_of_mem (hmem.mpr hs), Set.indicator_of_mem hs,
          rpow_eq_sq_rpow_half (norm_nonneg _) γ, show ‖r • e₀ - ((w : E) + s • e₀)‖ ^ 2 =
            ‖w‖ ^ 2 + (r - s) ^ 2 by
            rw [show r • e₀ - ((w : E) + s • e₀) = ((-w : (ℝ ∙ e₀)ᗮ) : E) + (r - s) • e₀ by
                rw [Submodule.coe_neg, sub_smul]; abel,
              TauCeti.norm_add_smul_sq e₀ he₀ (-w) (r - s), norm_neg]]
      · rw [Set.indicator_of_notMem (mt hmem.mp hs), Set.indicator_of_notMem hs]
    rw [heval ‖x₁‖, heval ‖x₂‖]
    exact lintegral_Ioo_even_monotone_shift_le (g := g) (fun u ↦ by dsimp only [g]; rw [neg_sq])
      (fun u v hu huv ↦ ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity)
        (by nlinarith) (div_nonneg hγ.le zero_le_two))) (norm_nonneg x₁) hx

/-- Radial symmetry of power potentials: for `F : ℝ → ℝ≥0∞` and `‖x₁‖ = ‖x₂‖`,
`∫⁻ y, ENNReal.ofReal (‖x₁ - y‖ ^ γ) * F ‖y‖ = ∫⁻ y, ENNReal.ofReal (‖x₂ - y‖ ^ γ) * F ‖y‖`. -/
theorem lintegral_rpow_norm_sub_mul_radial_eq_of_norm_eq (γ : ℝ) (F : ℝ → ℝ≥0∞)
    {x₁ x₂ : E} (hx : ‖x₁‖ = ‖x₂‖) :
    ∫⁻ y : E, ENNReal.ofReal (‖x₁ - y‖ ^ γ) * F ‖y‖ =
      ∫⁻ y : E, ENNReal.ofReal (‖x₂ - y‖ ^ γ) * F ‖y‖ := by
  let T := Submodule.reflection (ℝ ∙ (x₁ - x₂))ᗮ
  have hTx : T x₁ = x₂ := Submodule.reflection_sub hx
  rw [← T.measurePreserving.lintegral_comp_emb T.toHomeomorph.measurableEmbedding
    (fun y ↦ ENNReal.ofReal (‖x₂ - y‖ ^ γ) * F ‖y‖)]
  refine lintegral_congr fun y ↦ ?_; rw [← hTx, ← map_sub, T.norm_map, T.norm_map]

/-- Radial monotonicity of positive-exponent power potentials: for `0 < γ` and
`AntitoneOn F (Set.Ici 0)`, `x ↦ ∫⁻ y : E, ENNReal.ofReal (‖x - y‖ ^ γ) * F ‖y‖`
is radially nondecreasing. -/
theorem lintegral_rpow_norm_sub_mul_radial_le_of_norm_le [Nontrivial E] {γ : ℝ} (hγ : 0 < γ)
    {F : ℝ → ℝ≥0∞} (hF : AntitoneOn F (Ici 0)) {x₁ x₂ : E} (hx : ‖x₁‖ ≤ ‖x₂‖) :
    ∫⁻ y : E, ENNReal.ofReal (‖x₁ - y‖ ^ γ) * F ‖y‖ ≤
      ∫⁻ y : E, ENNReal.ofReal (‖x₂ - y‖ ^ γ) * F ‖y‖ := by
  have hF_meas : Measurable (fun y : E ↦ F ‖y‖) := measurable_comp_norm_of_antitoneOn hF
  have hsplit : ∀ x : E, (∫⁻ y : E, ENNReal.ofReal (‖x - y‖ ^ γ) * F ‖y‖) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in {z : E | ENNReal.ofReal t < F ‖z‖},
        ENNReal.ofReal (‖x - y‖ ^ γ) := fun x ↦ by
    let K : E × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (‖x - p.1‖ ^ γ) *
      ({q : E × ℝ | ENNReal.ofReal q.2 < F ‖q.1‖}.indicator 1 p)
    have hKm : Measurable K := (by fun_prop : Measurable fun p : E × ℝ ↦
        ENNReal.ofReal (‖x - p.1‖ ^ γ)).mul (measurable_const.indicator
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
        (hF_meas.comp measurable_fst)))
    have h1 : (∫⁻ y : E, ENNReal.ofReal (‖x - y‖ ^ γ) * F ‖y‖) =
        ∫⁻ y : E, ∫⁻ t in Ioi (0 : ℝ), K (y, t) := lintegral_congr fun y ↦ by
      conv_lhs => rw [ennreal_eq_lintegral_indicator_Ioi (F ‖y‖)]
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        by_cases ht : ENNReal.ofReal t < F ‖y‖ <;> simp [K, ht]
    rw [h1, lintegral_lintegral_swap hKm.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [← lintegral_indicator (measurableSet_lt measurable_const hF_meas)]
    exact lintegral_congr fun y ↦ by by_cases hy : ENNReal.ofReal t < F ‖y‖ <;> simp [K, hy]
  rw [hsplit x₁, hsplit x₂]; refine setLIntegral_mono' measurableSet_Ioi fun t _ ↦ ?_
  let c : ℝ≥0∞ := ENNReal.ofReal t; let S : Set E := {z : E | c < F ‖z‖}
  let A : Set ℝ := {r : ℝ | 0 ≤ r ∧ c < F r}
  change ∫⁻ y in S, ENNReal.ofReal (‖x₁ - y‖ ^ γ) ≤ ∫⁻ y in S, ENNReal.ofReal (‖x₂ - y‖ ^ γ)
  rcases A.eq_empty_or_nonempty with hA_empty | hA_ne
  · have hS : S = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
      have : ‖z‖ ∈ A := ⟨norm_nonneg z, hz⟩; rw [hA_empty] at this; exact this
    rw [hS, setLIntegral_empty, setLIntegral_empty]
  · by_cases hA_bdd : BddAbove A
    · let R : ℝ := sSup A
      have hball_sub : ball (0 : E) R ⊆ S := fun z hz ↦ by
        obtain ⟨r, hr, hzr⟩ := exists_lt_of_lt_csSup hA_ne (mem_ball_zero_iff.mp hz)
        exact lt_of_lt_of_le hr.2 (hF (norm_nonneg z) hr.1 hzr.le)
      have hsub_closed : S ⊆ closedBall (0 : E) R := fun z hz ↦
        mem_closedBall_zero_iff.mpr (le_csSup hA_bdd ⟨norm_nonneg z, hz⟩)
      have hae : S =ᵐ[volume] ball (0 : E) R := ae_eq_set.2 ⟨measure_mono_null (fun z hz ↦
          mem_sphere_zero_iff_norm.mpr
            (le_antisymm (mem_closedBall_zero_iff.mp (hsub_closed hz.1))
              (not_lt.mp fun hlt ↦ hz.2 (mem_ball_zero_iff.mpr hlt))))
          (Measure.addHaar_sphere (volume : Measure E) 0 R),
        measure_mono_null (fun _ hz ↦ absurd (hball_sub hz.1) hz.2) measure_empty⟩
      simp_rw [setLIntegral_congr hae]; exact lintegral_rpow_norm_sub_ball_le_of_norm_le hγ R hx
    · have hS : S = univ := eq_univ_iff_forall.mpr fun z ↦ by
        rw [not_bddAbove_iff] at hA_bdd; obtain ⟨r, hr, hzr⟩ := hA_bdd ‖z‖
        exact lt_of_lt_of_le hr.2 (hF (norm_nonneg z) hr.1 hzr.le)
      rw [hS, Measure.restrict_univ,
        lintegral_sub_left_eq_self (fun z ↦ ENNReal.ofReal (‖z‖ ^ γ)) x₁,
        lintegral_sub_left_eq_self (fun z ↦ ENNReal.ofReal (‖z‖ ^ γ)) x₂]

/-- Radial monotonicity of the positive-exponent power potential of a Schwarz rearrangement:
for `0 < γ` and `g : E → ℝ≥0∞`, `x ↦ ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ γ) * g* y` is
radially nondecreasing. -/
theorem lintegral_rpow_norm_sub_mul_schwarzRearrangement_le_of_norm_le [Nontrivial E]
    {γ : ℝ} (hγ : 0 < γ) (g : E → ℝ≥0∞) {x₁ x₂ : E} (hx : ‖x₁‖ ≤ ‖x₂‖) :
    ∫⁻ y : E, ENNReal.ofReal (‖x₁ - y‖ ^ γ) * TauCeti.schwarzRearrangement volume g y ≤
      ∫⁻ y : E, ENNReal.ofReal (‖x₂ - y‖ ^ γ) * TauCeti.schwarzRearrangement volume g y := by
  obtain ⟨e₀, he₀⟩ := exists_norm_eq E zero_le_one
  let F : ℝ → ℝ≥0∞ := fun r ↦ TauCeti.schwarzRearrangement volume g (r • e₀)
  have hF_anti : AntitoneOn F (Ici 0) := fun r₁ hr₁ r₂ hr₂ hr ↦
    TauCeti.schwarzRearrangement_le_of_norm_le volume g
      (by simpa [norm_smul, he₀, Real.norm_of_nonneg hr₁, Real.norm_of_nonneg hr₂] using hr)
  have hF_eq : ∀ y : E, TauCeti.schwarzRearrangement volume g y = F ‖y‖ := fun y ↦
    TauCeti.schwarzRearrangement_eq_of_norm_eq volume g
      (by rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (norm_nonneg y)])
  simp_rw [hF_eq]; exact lintegral_rpow_norm_sub_mul_radial_le_of_norm_le hγ hF_anti hx

end GeneralSpaceRadial

/-- Euclidean `Fin n` specialization (`1 ≤ n`) of radial monotonicity of positive-exponent power
potentials. -/
theorem lintegral_rpow_norm_sub_mul_radial_le_of_norm_le_fin {n : ℕ} (hn : 1 ≤ n)
    {γ : ℝ} (hγ : 0 < γ) {F : ℝ → ℝ≥0∞} (hF : AntitoneOn F (Ici 0))
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} (hx : ‖x₁‖ ≤ ‖x₂‖) :
    ∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (‖x₁ - y‖ ^ γ) * F ‖y‖ ≤
      ∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (‖x₂ - y‖ ^ γ) * F ‖y‖ :=
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  lintegral_rpow_norm_sub_mul_radial_le_of_norm_le hγ hF hx

/-- Euclidean `Fin n` specialization (`1 ≤ n`) of radial monotonicity for the positive-exponent
power potential of a Schwarz rearrangement. -/
theorem lintegral_rpow_norm_sub_mul_schwarzRearrangement_le_of_norm_le_fin {n : ℕ} (hn : 1 ≤ n)
    {γ : ℝ} (hγ : 0 < γ) (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} (hx : ‖x₁‖ ≤ ‖x₂‖) :
    ∫⁻ y : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (‖x₁ - y‖ ^ γ) * TauCeti.schwarzRearrangement volume g y ≤
      ∫⁻ y : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (‖x₂ - y‖ ^ γ) * TauCeti.schwarzRearrangement volume g y :=
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  lintegral_rpow_norm_sub_mul_schwarzRearrangement_le_of_norm_le hγ g hx

end RadialPotentialMonotonicity

/-! ### Unweighted reversed Riesz rearrangement inequality -/

section ReversedRiesz

private lemma ofReal_rpow_norm_eq_lintegral_Ioi {E : Type*} [NormedAddCommGroup E]
    {γ : ℝ} (hγ : 0 < γ) (z : E) : ENNReal.ofReal (‖z‖ ^ γ) =
      ∫⁻ t in Ioi (0 : ℝ), {w : E | t ≤ ‖w‖}.indicator
        (fun _ ↦ ENNReal.ofReal (γ * t ^ (γ - 1))) z := by
  rcases eq_or_ne ‖z‖ 0 with hz0 | hz_pos
  · have hz' : z = 0 := norm_eq_zero.mp hz0
    subst hz'; rw [norm_zero, Real.zero_rpow hγ.ne', ENNReal.ofReal_zero]
    exact (setLIntegral_eq_zero measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      simp [show (0 : E) ∉ {w : E | t ≤ ‖w‖} by simp [ht]]).symm
  · have hzp : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz_pos)
    rw [show (fun t : ℝ ↦
          {w : E | t ≤ ‖w‖}.indicator (fun _ ↦ ENNReal.ofReal (γ * t ^ (γ - 1))) z) =
        (Iic ‖z‖).indicator (fun t ↦ ENNReal.ofReal (γ * t ^ (γ - 1))) from
        funext fun t ↦ by by_cases htz : t ≤ ‖z‖ <;> simp [htz],
      setLIntegral_indicator measurableSet_Iic,
      show (Iic ‖z‖ ∩ Ioi (0 : ℝ)) = Ioc 0 ‖z‖ by ext t; simp [mem_Ioc, and_comm],
      ← setLIntegral_congr Ioo_ae_eq_Ioc,
      setLIntegral_congr_fun measurableSet_Ioo (fun t _ ↦ ENNReal.ofReal_mul hγ.le),
      lintegral_const_mul _ (by fun_prop),
      TauCeti.lintegral_ofReal_rpow_Ioo (by linarith : -1 < γ - 1) hzp.le,
      sub_add_cancel, ← ENNReal.ofReal_mul hγ.le, mul_div_cancel₀ _ hγ.ne']

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma lintegral_split_ball_add {t : ℝ} {u v : E → ℝ≥0∞} (hu : Measurable u)
    (hv : Measurable v) :
    (∫⁻ x : E, ∫⁻ y : E, {w : E | t ≤ ‖w‖}.indicator (1 : E → ℝ≥0∞) (x - y) * u x * v y) +
      (∫⁻ x : E, ∫⁻ y : E, (ball (0 : E) t).indicator (1 : E → ℝ≥0∞) (x - y) * u x * v y) =
      (∫⁻ x, u x) * (∫⁻ y, v y) := by
  let C : Set E := {w : E | t ≤ ‖w‖}; let B : Set E := ball 0 t
  have hC : MeasurableSet C := isClosed_le continuous_const continuous_norm |>.measurableSet
  have hmC : Measurable (fun x : E ↦
      ∫⁻ y : E, C.indicator (1 : E → ℝ≥0∞) (x - y) * u x * v y) :=
    Measurable.lintegral_prod_right' ((((measurable_const.indicator hC).comp
      (measurable_fst.sub measurable_snd)).mul (hu.comp measurable_fst)).mul
      (hv.comp measurable_snd))
  have hmCy : ∀ x : E, Measurable (fun y : E ↦
      C.indicator (1 : E → ℝ≥0∞) (x - y) * u x * v y) := fun x ↦
    (((measurable_const.indicator hC).comp (measurable_const.sub measurable_id)).mul
      measurable_const).mul hv
  rw [← lintegral_add_left hmC]
  have hadd_x : ∀ x : E, ((∫⁻ y : E, C.indicator (1 : E → ℝ≥0∞) (x - y) * u x * v y) +
      ∫⁻ y : E, B.indicator (1 : E → ℝ≥0∞) (x - y) * u x * v y) = u x * ∫⁻ y, v y := fun x ↦ by
    rw [← lintegral_add_left (hmCy x), ← lintegral_const_mul _ hv]
    refine lintegral_congr fun y ↦ ?_
    by_cases hw : t ≤ ‖x - y‖
    · rw [Set.indicator_of_mem (show x - y ∈ C from hw),
        Set.indicator_of_notMem (by simpa [B, mem_ball_zero_iff] using hw),
        Pi.one_apply, one_mul, zero_mul, zero_mul, add_zero]
    · rw [Set.indicator_of_notMem (show x - y ∉ C from hw),
        Set.indicator_of_mem (by simpa [B, mem_ball_zero_iff] using not_le.mp hw),
        Pi.one_apply, zero_mul, zero_mul, zero_add, one_mul]
  rw [lintegral_congr hadd_x, lintegral_mul_const _ hu]

private lemma lintegral_rpow_norm_sub_schwarzRearrangement_le_of_finite
    {γ : ℝ} (hγ : 0 < γ) {g f : E → ℝ≥0∞} (hg : Measurable g) (hf : Measurable f)
    (hg_fin : ∫⁻ x, g x < ∞) (hf_fin : ∫⁻ y, f y < ∞) :
    ∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (‖x - y‖ ^ γ) *
        TauCeti.schwarzRearrangement volume g x * TauCeti.schwarzRearrangement volume f y ≤
      ∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (‖x - y‖ ^ γ) * g x * f y := by
  let gS := TauCeti.schwarzRearrangement volume g; let fS := TauCeti.schwarzRearrangement volume f
  have hgS : Measurable gS := TauCeti.measurable_schwarzRearrangement volume g
  have hfS : Measurable fS := TauCeti.measurable_schwarzRearrangement volume f
  have hprod_fin : (∫⁻ x, g x) * (∫⁻ y, f y) < ∞ := ENNReal.mul_lt_top hg_fin hf_fin
  have hslice_le : ∀ t : ℝ, 0 < t →
      (∫⁻ x : E, ∫⁻ y : E, {w : E | t ≤ ‖w‖}.indicator (1 : E → ℝ≥0∞) (x - y) * gS x * fS y) ≤
        ∫⁻ x : E, ∫⁻ y : E, {w : E | t ≤ ‖w‖}.indicator (1 : E → ℝ≥0∞) (x - y) * g x * f y := by
    intro t _
    have hsum_orig := lintegral_split_ball_add (t := t) hg hf
    have hsum_rearr := lintegral_split_ball_add (t := t) hgS hfS
    rw [TauCeti.lintegral_schwarzRearrangement volume hg.aemeasurable,
      TauCeti.lintegral_schwarzRearrangement volume hf.aemeasurable] at hsum_rearr
    have hB_le : (∫⁻ x : E, ∫⁻ y : E,
          (ball (0 : E) t).indicator (1 : E → ℝ≥0∞) (x - y) * g x * f y) ≤
        ∫⁻ x : E, ∫⁻ y : E, (ball (0 : E) t).indicator (1 : E → ℝ≥0∞) (x - y) * gS x * fS y := by
      have hBm : Measurable ((ball (0 : E) t).indicator (1 : E → ℝ≥0∞)) :=
        measurable_const.indicator (measurableSet_ball (x := (0 : E)) (ε := t))
      have hriesz := lintegral_riesz_le_schwarzRearrangement hg.aemeasurable
        hBm.aemeasurable hf.aemeasurable
      have hB_self :
          TauCeti.schwarzRearrangement volume ((ball (0 : E) t).indicator (1 : E → ℝ≥0∞)) =
            (ball (0 : E) t).indicator 1 := by
        change TauCeti.schwarzRearrangement volume
            ((ball (0 : E) t).indicator (fun _ ↦ (1 : ℝ≥0∞))) =
          (ball (0 : E) t).indicator (fun _ ↦ (1 : ℝ≥0∞))
        rw [TauCeti.schwarzRearrangement_indicator, ← symmetrizedBall_def,
          symmetrizedBall_eq_ball_of_measure_ball_eq volume rfl]
      change (∫⁻ x : E, ∫⁻ y : E, g x * (ball (0 : E) t).indicator (1 : E → ℝ≥0∞) (x - y) * f y) ≤
        ∫⁻ x : E, ∫⁻ y : E, gS x *
          TauCeti.schwarzRearrangement volume ((ball (0 : E) t).indicator (1 : E → ℝ≥0∞))
            (x - y) * fS y at hriesz
      rw [hB_self] at hriesz
      simpa only [mul_comm ((ball (0 : E) t).indicator (1 : E → ℝ≥0∞) _), mul_assoc] using hriesz
    refine (ENNReal.add_le_add_iff_right
      (lt_of_le_of_lt le_add_self (hsum_rearr.symm ▸ hprod_fin)).ne).mp ?_
    rw [hsum_rearr, ← hsum_orig]; exact add_le_add_right hB_le _
  have htonelli : ∀ {u v : E → ℝ≥0∞}, Measurable u → Measurable v →
      (∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (‖x - y‖ ^ γ) * u x * v y) =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (γ * t ^ (γ - 1)) * ∫⁻ x : E, ∫⁻ y : E,
          {w : E | t ≤ ‖w‖}.indicator (1 : E → ℝ≥0∞) (x - y) * u x * v y := by
    intro u v hu hv
    let K : (E × E) × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (γ * p.2 ^ (γ - 1)) *
      ({q : (E × E) × ℝ | q.2 ≤ ‖q.1.1 - q.1.2‖}.indicator 1 p) * u p.1.1 * v p.1.2
    have hK_meas : Measurable K := (((by fun_prop : Measurable fun p : (E × E) × ℝ ↦
        ENNReal.ofReal (γ * p.2 ^ (γ - 1))).mul (measurable_const.indicator (measurableSet_le
          measurable_snd (continuous_norm.measurable.comp
            (measurable_fst.fst.sub measurable_fst.snd))))).mul
      (hu.comp measurable_fst.fst)).mul (hv.comp measurable_fst.snd)
    have hL : (∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (‖x - y‖ ^ γ) * u x * v y) =
        ∫⁻ xy : E × E, ∫⁻ t in Ioi (0 : ℝ), K (xy, t) := by
      rw [← lintegral_prod (fun p : E × E ↦ ENNReal.ofReal (‖p.1 - p.2‖ ^ γ) * u p.1 * v p.2)
        ((((by fun_prop : Measurable fun p : E × E ↦ ENNReal.ofReal (‖p.1 - p.2‖ ^ γ)).mul
          (hu.comp measurable_fst)).mul (hv.comp measurable_snd)).aemeasurable)]
      refine lintegral_congr fun ⟨x, y⟩ ↦ ?_
      have hm1 : Measurable ((Iic ‖x - y‖).indicator fun t ↦ ENNReal.ofReal (γ * t ^ (γ - 1))) :=
        (by fun_prop : Measurable fun t : ℝ ↦ ENNReal.ofReal (γ * t ^ (γ - 1))).indicator
          measurableSet_Iic
      have hm2 : Measurable (fun t ↦
          (Iic ‖x - y‖).indicator (fun s ↦ ENNReal.ofReal (γ * s ^ (γ - 1))) t * u x) :=
        hm1.mul measurable_const
      rw [ofReal_rpow_norm_eq_lintegral_Ioi hγ (x - y),
        show (fun t : ℝ ↦ {w : E | t ≤ ‖w‖}.indicator
          (fun _ ↦ ENNReal.ofReal (γ * t ^ (γ - 1))) (x - y)) =
          (Iic ‖x - y‖).indicator (fun t ↦ ENNReal.ofReal (γ * t ^ (γ - 1))) from
          funext fun t ↦ by by_cases h : t ≤ ‖x - y‖ <;> simp [h],
        ← lintegral_mul_const (u x) hm1]
      change (∫⁻ t in Ioi 0,
          (Iic ‖x - y‖).indicator (fun t ↦ ENNReal.ofReal (γ * t ^ (γ - 1))) t * u x) * v y = _
      rw [← lintegral_mul_const (v y) hm2]
      exact setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        by_cases ht : t ≤ ‖x - y‖ <;> simp [K, ht]
    rw [hL, lintegral_lintegral_swap hK_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hxy_meas : Measurable (fun xy : E × E ↦
        {w : E | t ≤ ‖w‖}.indicator (1 : E → ℝ≥0∞) (xy.1 - xy.2) * u xy.1 * v xy.2) :=
      (((measurable_const.indicator
          (isClosed_le continuous_const continuous_norm).measurableSet).comp
        (measurable_fst.sub measurable_snd)).mul (hu.comp measurable_fst)).mul
        (hv.comp measurable_snd)
    rw [← lintegral_prod _ hxy_meas.aemeasurable, ← lintegral_const_mul _ hxy_meas]
    exact lintegral_congr fun ⟨x, y⟩ ↦ by by_cases ht : t ≤ ‖x - y‖ <;> simp [K, ht, mul_assoc]
  rw [htonelli hgS hfS, htonelli hg hf]
  exact setLIntegral_mono' measurableSet_Ioi fun t ht ↦ mul_le_mul_right (hslice_le t ht) _

private lemma iSup_schwarzRearrangement_trunc {g : E → ℝ≥0∞} (hg : Measurable g) :
    let gK : ℕ → E → ℝ≥0∞ := fun k x ↦ (ball (0 : E) k).indicator (fun z ↦ min (g z) k) x
    (∀ k, Measurable (gK k)) ∧ (∀ k, ∫⁻ x, gK k x < ∞) ∧ Monotone gK ∧
      (∀ x, ⨆ k : ℕ, TauCeti.schwarzRearrangement volume (gK k) x =
        TauCeti.schwarzRearrangement volume g x) := by
  intro gK
  have hgK_meas : ∀ k, Measurable (gK k) := fun k ↦ (hg.min measurable_const).indicator
    measurableSet_ball
  have hgK_fin : ∀ k, ∫⁻ x, gK k x < ∞ := fun k ↦ (lintegral_mono (fun x ↦ by
    by_cases hx : x ∈ ball (0 : E) k <;> simp [gK, hx] :
    ∀ x, gK k x ≤ (ball (0 : E) k).indicator (fun _ ↦ (k : ℝ≥0∞)) x)).trans_lt (by
      rw [lintegral_indicator measurableSet_ball, setLIntegral_const]
      exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top k) measure_ball_lt_top)
  have hgK_mono : Monotone gK := fun k l hkl x ↦ by
    by_cases hxk : x ∈ ball (0 : E) k
    · simp only [gK, Set.indicator_of_mem hxk,
        Set.indicator_of_mem (ball_subset_ball (Nat.cast_le.mpr hkl) hxk)]
      exact min_le_min le_rfl (Nat.cast_le.mpr hkl)
    · simp [gK, hxk]
  have hgK_sup : ∀ x : E, ⨆ k : ℕ, gK k x = g x := fun x ↦ by
    refine le_antisymm (iSup_le fun k ↦ by
      by_cases hxk : x ∈ ball (0 : E) k <;> simp [gK, hxk]) (le_of_forall_lt fun t ht ↦ ?_)
    obtain ⟨k₁, hk₁⟩ := ENNReal.exists_nat_gt (lt_top_iff_ne_top.mp (lt_of_lt_of_le ht le_top))
    obtain ⟨k₂, hk₂⟩ := exists_nat_gt ‖x‖; let k := max k₁ k₂
    have hxk : x ∈ ball (0 : E) k :=
      mem_ball_zero_iff.mpr (hk₂.trans_le (by exact_mod_cast le_max_right k₁ k₂))
    have hmem : t < gK k x := by
      simpa [gK, hxk] using lt_min ht (hk₁.trans_le (by exact_mod_cast le_max_left k₁ k₂))
    exact lt_of_lt_of_le hmem (le_iSup (fun j ↦ gK j x) k)
  refine ⟨hgK_meas, hgK_fin, hgK_mono, fun x ↦ eq_of_forall_lt_iff fun t ↦ ?_⟩
  rw [lt_iSup_iff, TauCeti.lt_schwarzRearrangement_iff]
  refine ⟨?_, fun hlt ↦ ?_⟩
  · rintro ⟨k, hk⟩; rw [TauCeti.lt_schwarzRearrangement_iff] at hk
    refine hk.trans_le (measure_mono fun y (hy : t < gK k y) ↦ lt_of_lt_of_le hy ?_)
    by_cases hyb : y ∈ ball (0 : E) k <;> simp [gK, hyb]
  · have hunion : {y : E | t < g y} = ⋃ k : ℕ, {y : E | t < gK k y} := by
      ext y; simp only [mem_ofPred_eq, mem_iUnion, ← hgK_sup y, lt_iSup_iff]
    have hset_mono : Monotone fun k : ℕ ↦ {y : E | t < gK k y} :=
      fun k l hkl y hy ↦ lt_of_lt_of_le hy (hgK_mono hkl y)
    rw [hunion, hset_mono.measure_iUnion, lt_iSup_iff] at hlt
    obtain ⟨k, hk⟩ := hlt; exact ⟨k, (TauCeti.lt_schwarzRearrangement_iff volume).mpr hk⟩

/-- Unweighted reversed Riesz rearrangement inequality (`ℝ≥0∞` form): for `0 < γ` and any
nonnegative a.e.-measurable `g, f : E → ℝ≥0∞`, Schwarz rearrangement does not increase
`∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ γ) * g x * f y`. -/
theorem lintegral_rpow_norm_sub_schwarzRearrangement_le {γ : ℝ} (hγ : 0 < γ) {g f : E → ℝ≥0∞}
    (hg : AEMeasurable g volume) (hf : AEMeasurable f volume) :
    ∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (‖x - y‖ ^ γ) *
        TauCeti.schwarzRearrangement volume g x * TauCeti.schwarzRearrangement volume f y ≤
      ∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (‖x - y‖ ^ γ) * g x * f y := by
  let G := hg.mk g; let F := hf.mk f
  have hRHS : (∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (‖x - y‖ ^ γ) * g x * f y) =
      ∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (‖x - y‖ ^ γ) * G x * F y := by
    refine lintegral_congr_ae ?_; filter_upwards [hg.ae_eq_mk] with x hx
    refine lintegral_congr_ae ?_; filter_upwards [hf.ae_eq_mk] with y hy; rw [hx, hy]
  rw [hRHS, TauCeti.schwarzRearrangement_congr_ae volume hg.ae_eq_mk,
    TauCeti.schwarzRearrangement_congr_ae volume hf.ae_eq_mk]
  obtain ⟨hgK_meas, hgK_fin, hgK_mono, hgK_sup⟩ :=
    iSup_schwarzRearrangement_trunc hg.measurable_mk
  obtain ⟨hfK_meas, hfK_fin, hfK_mono, hfK_sup⟩ :=
    iSup_schwarzRearrangement_trunc hf.measurable_mk
  let gK : ℕ → E → ℝ≥0∞ := fun k x ↦ (ball (0 : E) k).indicator (fun z ↦ min (G z) k) x
  let fK : ℕ → E → ℝ≥0∞ := fun k y ↦ (ball (0 : E) k).indicator (fun z ↦ min (F z) k) y
  let gKS : ℕ → E → ℝ≥0∞ := fun k ↦ TauCeti.schwarzRearrangement volume (gK k)
  let fKS : ℕ → E → ℝ≥0∞ := fun k ↦ TauCeti.schwarzRearrangement volume (fK k)
  have hgKS_mono : Monotone gKS := fun _ _ hkl ↦
    TauCeti.schwarzRearrangement_mono volume (hgK_mono hkl)
  have hfKS_mono : Monotone fKS := fun _ _ hkl ↦
    TauCeti.schwarzRearrangement_mono volume (hfK_mono hkl)
  have hprod_sup : ∀ x y : E, (⨆ k : ℕ, ENNReal.ofReal (‖x - y‖ ^ γ) * gKS k x * fKS k y) =
      ENNReal.ofReal (‖x - y‖ ^ γ) *
        TauCeti.schwarzRearrangement volume G x * TauCeti.schwarzRearrangement volume F y := by
    intro x y
    have hmul_sup : (⨆ k : ℕ, gKS k x * fKS k y) = (⨆ k : ℕ, gKS k x) * (⨆ k : ℕ, fKS k y) := by
      refine le_antisymm (iSup_le fun k ↦ mul_le_mul' (le_iSup (fun j ↦ gKS j x) k)
        (le_iSup (fun j ↦ fKS j y) k)) ?_
      rw [ENNReal.iSup_mul]; refine iSup_le fun k ↦ ?_; rw [ENNReal.mul_iSup]
      exact iSup_le fun j ↦ le_trans (mul_le_mul' (hgKS_mono (le_max_left k j) x)
        (hfKS_mono (le_max_right k j) y)) (le_iSup (fun m ↦ gKS m x * fKS m y) (max k j))
    simp_rw [mul_assoc, ← ENNReal.mul_iSup]; rw [hmul_sup, hgK_sup x, hfK_sup y]
  have hinner_meas : ∀ k : ℕ, ∀ x : E, Measurable (fun y : E ↦
      ENNReal.ofReal (‖x - y‖ ^ γ) * gKS k x * fKS k y) := fun k x ↦
    ((by fun_prop : Measurable fun y : E ↦
        ENNReal.ofReal (‖x - y‖ ^ γ)).mul measurable_const).mul
      (TauCeti.measurable_schwarzRearrangement volume (fK k))
  have hinner_mono : ∀ x : E, Monotone (fun k : ℕ ↦ fun y : E ↦
      ENNReal.ofReal (‖x - y‖ ^ γ) * gKS k x * fKS k y) := fun x k l hkl y ↦
    mul_le_mul' (mul_le_mul_right (hgKS_mono hkl x) _) (hfKS_mono hkl y)
  have houter_meas : ∀ k : ℕ, Measurable (fun x : E ↦
      ∫⁻ y : E, ENNReal.ofReal (‖x - y‖ ^ γ) * gKS k x * fKS k y) := fun k ↦
    Measurable.lintegral_prod_right'
      (((by fun_prop : Measurable fun p : E × E ↦ ENNReal.ofReal (‖p.1 - p.2‖ ^ γ)).mul
        ((TauCeti.measurable_schwarzRearrangement volume (gK k)).comp measurable_fst)).mul
        ((TauCeti.measurable_schwarzRearrangement volume (fK k)).comp measurable_snd))
  have hLHS : (∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (‖x - y‖ ^ γ) *
        TauCeti.schwarzRearrangement volume G x * TauCeti.schwarzRearrangement volume F y) =
      ⨆ k : ℕ, ∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (‖x - y‖ ^ γ) * gKS k x * fKS k y := by
    have h1 : ∀ x : E, (∫⁻ y : E, ENNReal.ofReal (‖x - y‖ ^ γ) *
          TauCeti.schwarzRearrangement volume G x * TauCeti.schwarzRearrangement volume F y) =
          ⨆ k : ℕ, ∫⁻ y : E, ENNReal.ofReal (‖x - y‖ ^ γ) * gKS k x * fKS k y := fun x ↦ by
      rw [← lintegral_iSup (fun k ↦ hinner_meas k x) (hinner_mono x)]
      exact lintegral_congr fun y ↦ (hprod_sup x y).symm
    simp_rw [h1]
    rw [← lintegral_iSup houter_meas fun k l hkl x ↦ lintegral_mono (hinner_mono x hkl)]
  rw [hLHS]
  refine iSup_le fun k ↦ (lintegral_rpow_norm_sub_schwarzRearrangement_le_of_finite hγ
    (hgK_meas k) (hfK_meas k) (hgK_fin k) (hfK_fin k)).trans (lintegral_mono fun x ↦
      lintegral_mono fun y ↦ mul_le_mul' (mul_le_mul_right ?_ _) ?_)
  · change gK k x ≤ G x; by_cases hxb : x ∈ ball (0 : E) k <;> simp [gK, hxb]
  · change fK k y ≤ F y; by_cases hyb : y ∈ ball (0 : E) k <;> simp [fK, hyb]

/-- `ENNReal.ofReal` specialization of the unweighted reversed Riesz rearrangement inequality. -/
theorem lintegral_rpow_norm_sub_ofReal_schwarzRearrangement_le {γ : ℝ} (hγ : 0 < γ)
    {g f : E → ℝ} (hg : AEMeasurable g volume) (hf : AEMeasurable f volume) :
    ∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (‖x - y‖ ^ γ) *
        TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (g z)) x *
        TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (f z)) y ≤
      ∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (‖x - y‖ ^ γ) *
        ENNReal.ofReal (g x) * ENNReal.ofReal (f y) :=
  lintegral_rpow_norm_sub_schwarzRearrangement_le hγ
    (ENNReal.measurable_ofReal.comp_aemeasurable hg)
    (ENNReal.measurable_ofReal.comp_aemeasurable hf)

/-- Real-valued Bochner form of the unweighted reversed Riesz rearrangement inequality:
for `0 < γ`, nonnegative a.e.-measurable `g, f : E → ℝ` whose rearrangements `g*, f*` are a.e.
finite, and such that `(x, y) ↦ ‖x - y‖ ^ γ * g x * f y` is jointly integrable,
`∫ x, ∫ y, ‖x - y‖ ^ γ * (g* x).toReal * (f* y).toReal ≤ ∫ x, ∫ y, ‖x - y‖ ^ γ * g x * f y`. -/
theorem integral_rpow_norm_sub_schwarzRearrangement_le {γ : ℝ} (hγ : 0 < γ) {g f : E → ℝ}
    (hg_meas : AEMeasurable g volume) (hf_meas : AEMeasurable f volume)
    (hg_nn : ∀ x, 0 ≤ g x) (hf_nn : ∀ y, 0 ≤ f y)
    (hg_fin : ∀ᵐ x ∂volume,
      TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (g z)) x ≠ ∞)
    (hf_fin : ∀ᵐ y ∂volume,
      TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (f z)) y ≠ ∞)
    (h_int : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ γ * g p.1 * f p.2) (volume.prod volume)) :
    (∫ x : E, ∫ y : E, ‖x - y‖ ^ γ *
        (TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (g z)) x).toReal *
        (TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (f z)) y).toReal) ≤
      ∫ x : E, ∫ y : E, ‖x - y‖ ^ γ * g x * f y := by
  let gS := TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (g z))
  let fS := TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (f z))
  have hgS_meas : Measurable gS := TauCeti.measurable_schwarzRearrangement volume _
  have hfS_meas : Measurable fS := TauCeti.measurable_schwarzRearrangement volume _
  let F_orig : E × E → ℝ := fun p ↦ ‖p.1 - p.2‖ ^ γ * g p.1 * f p.2
  let F_rearr : E × E → ℝ := fun p ↦ ‖p.1 - p.2‖ ^ γ * (gS p.1).toReal * (fS p.2).toReal
  have h_orig_nn : 0 ≤ᵐ[volume.prod volume] F_orig := .of_forall fun p ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hg_nn p.1)) (hf_nn p.2)
  have h_rearr_nn : 0 ≤ᵐ[volume.prod volume] F_rearr := .of_forall fun p ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg
  have h_orig_eq : (∫⁻ x : E, ∫⁻ y : E,
        ENNReal.ofReal (‖x - y‖ ^ γ) * ENNReal.ofReal (g x) * ENNReal.ofReal (f y)) =
      ∫⁻ p : E × E, ENNReal.ofReal (F_orig p) ∂(volume.prod volume) := by
    rw [← lintegral_prod (fun p : E × E ↦
        ENNReal.ofReal (‖p.1 - p.2‖ ^ γ) * ENNReal.ofReal (g p.1) * ENNReal.ofReal (f p.2))
      (((by fun_prop : Measurable fun p : E × E ↦
        ENNReal.ofReal (‖p.1 - p.2‖ ^ γ)).aemeasurable.mul
      (ENNReal.measurable_ofReal.comp_aemeasurable hg_meas).comp_fst).mul
      (ENNReal.measurable_ofReal.comp_aemeasurable hf_meas).comp_snd)]
    exact lintegral_congr fun p ↦ by
      dsimp only [F_orig]
      rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hg_nn p.1)),
        ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
  have h_rearr_eq : (∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (‖x - y‖ ^ γ) * gS x * fS y) =
      ∫⁻ p : E × E, ENNReal.ofReal (F_rearr p) ∂(volume.prod volume) := by
    rw [← lintegral_prod (fun p : E × E ↦ ENNReal.ofReal (‖p.1 - p.2‖ ^ γ) * gS p.1 * fS p.2)
      (((by fun_prop : Measurable fun p : E × E ↦
        ENNReal.ofReal (‖p.1 - p.2‖ ^ γ)).mul (hgS_meas.comp measurable_fst)).mul
        (hfS_meas.comp measurable_snd)).aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hg_fin,
      Measure.quasiMeasurePreserving_snd.ae hf_fin] with p hgp hfp
    dsimp only [F_rearr]
    rw [ENNReal.ofReal_mul
        (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
      ENNReal.ofReal_toReal hgp, ENNReal.ofReal_toReal hfp]
  have hle := lintegral_rpow_norm_sub_ofReal_schwarzRearrangement_le hγ hg_meas hf_meas
  change (∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (‖x - y‖ ^ γ) * gS x * fS y) ≤ _ at hle
  rw [h_orig_eq, h_rearr_eq] at hle
  have h_orig_fin : (∫⁻ p : E × E, ENNReal.ofReal (F_orig p) ∂(volume.prod volume)) ≠ ∞ :=
    ((hasFiniteIntegral_iff_ofReal h_orig_nn).mp h_int.hasFiniteIntegral).ne
  have h_rearr_meas : AEStronglyMeasurable F_rearr (volume.prod volume) :=
    ((((continuous_fst.sub continuous_snd).norm.rpow_const
        fun _ ↦ Or.inr hγ.le).aestronglyMeasurable.mul
      (hgS_meas.ennreal_toReal.comp measurable_fst).aestronglyMeasurable).mul
      (hfS_meas.ennreal_toReal.comp measurable_snd).aestronglyMeasurable)
  rw [← integral_prod F_rearr ((lintegral_ofReal_ne_top_iff_integrable h_rearr_meas h_rearr_nn).mp
      (ne_top_of_le_ne_top h_orig_fin hle)),
    ← integral_prod F_orig h_int, integral_eq_lintegral_of_nonneg_ae h_rearr_nn h_rearr_meas,
    integral_eq_lintegral_of_nonneg_ae h_orig_nn h_int.aestronglyMeasurable]
  exact ENNReal.toReal_mono h_orig_fin hle

/-- Bochner specialization of the unweighted reversed Riesz rearrangement inequality when
`g, f ∈ L¹`. -/
theorem integral_rpow_norm_sub_schwarzRearrangement_le_of_integrable {γ : ℝ} (hγ : 0 < γ)
    {g f : E → ℝ} (hg_int : Integrable g volume) (hf_int : Integrable f volume)
    (hg_nn : ∀ x, 0 ≤ g x) (hf_nn : ∀ y, 0 ≤ f y)
    (h_int : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ γ * g p.1 * f p.2) (volume.prod volume)) :
    (∫ x : E, ∫ y : E, ‖x - y‖ ^ γ *
        (TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (g z)) x).toReal *
        (TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (f z)) y).toReal) ≤
      ∫ x : E, ∫ y : E, ‖x - y‖ ^ γ * g x * f y :=
  integral_rpow_norm_sub_schwarzRearrangement_le hγ hg_int.aemeasurable hf_int.aemeasurable
    hg_nn hf_nn hg_int.ae_schwarzRearrangement_ofReal_ne_top
    hf_int.ae_schwarzRearrangement_ofReal_ne_top h_int

end ReversedRiesz

/-! ### Concrete witnesses and negative-exponent sharpness contrasts on `ℝ²` -/

section Witnesses

private lemma norm_euclideanSpace_single_one {n : ℕ} (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := (PiLp.norm_single 2 _ i 1).trans norm_one

private lemma dist_ge_of_mem_balls {E : Type*} [NormedAddCommGroup E] {c x y : E} {r₁ r₂ : ℝ}
    (hx : x ∈ ball c r₁) (hy : y ∈ ball (0 : E) r₂) : ‖c‖ - r₁ - r₂ ≤ ‖x - y‖ := by
  rw [mem_ball, dist_eq_norm] at hx; rw [mem_ball_zero_iff] at hy
  have htri : ‖c‖ ≤ ‖c - x‖ + ‖x - y‖ + ‖y‖ :=
    calc ‖c‖ = ‖(c - x) + (x - y) + y‖ := by congr 1; abel
      _ ≤ ‖(c - x) + (x - y)‖ + ‖y‖ := norm_add_le _ _
      _ ≤ ‖c - x‖ + ‖x - y‖ + ‖y‖ := add_le_add_left (norm_add_le _ _) _
  rw [norm_sub_rev c x] at htri; linarith

section WitnessHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma lintegral_const_mul_ball_indicators (a : ℝ≥0∞) (A B : Set E)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ x : E, ∫⁻ y : E, a * A.indicator 1 x * B.indicator 1 y = a * (volume A * volume B) := by
  have hmA : Measurable (A.indicator (1 : E → ℝ≥0∞)) := measurable_const.indicator hA
  have hmB : Measurable (B.indicator (1 : E → ℝ≥0∞)) := measurable_const.indicator hB
  simp_rw [show ∀ x : E, ∫⁻ y : E, a * A.indicator 1 x * B.indicator 1 y =
      a * A.indicator 1 x * volume B from fun x ↦ by
    rw [← lintegral_indicator_one hB]; exact lintegral_const_mul (a * A.indicator 1 x) hmB]
  rw [lintegral_mul_const (volume B) (hmA.const_mul a), lintegral_const_mul a hmA,
    lintegral_indicator_one hA, mul_assoc]

private lemma lintegral_balls_rpow_le {A B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {γ C : ℝ} (hpt : ∀ x ∈ A, ∀ y ∈ B, ‖x - y‖ ^ γ ≤ C) :
    ∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (‖x - y‖ ^ γ) * A.indicator 1 x * B.indicator 1 y ≤
      ENNReal.ofReal C * (volume A * volume B) := by
  rw [← lintegral_const_mul_ball_indicators (ENNReal.ofReal C) A B hA hB]
  refine lintegral_mono fun x ↦ lintegral_mono fun y ↦ ?_
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ B
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy]; simp only [Pi.one_apply, mul_one]
    exact ENNReal.ofReal_le_ofReal (hpt x hx y hy)
  · simp [hy]
  · simp [hx]
  · simp [hx]

private lemma lintegral_balls_rpow_ge {A B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {γ C : ℝ} (hpt : ∀ x ∈ A, ∀ᵐ y ∂volume, y ∈ B → C ≤ ‖x - y‖ ^ γ) :
    ENNReal.ofReal C * (volume A * volume B) ≤
      ∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (‖x - y‖ ^ γ) * A.indicator 1 x * B.indicator 1 y := by
  rw [← lintegral_const_mul_ball_indicators (ENNReal.ofReal C) A B hA hB]
  refine lintegral_mono fun x ↦ lintegral_mono_ae ?_
  by_cases hx : x ∈ A
  · filter_upwards [hpt x hx] with y hy; by_cases hyB : y ∈ B
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hyB]; simp only [Pi.one_apply, mul_one]
      exact ENNReal.ofReal_le_ofReal (hy hyB)
    · simp [hyB]
  · exact .of_forall fun y ↦ by simp [hx]

private lemma lintegral_ball_one_rpow_le (x : E) {γ C : ℝ}
    (hpt : ∀ y ∈ ball (0 : E) 1, ‖x - y‖ ^ γ ≤ C) :
    ∫⁻ y : E, ENNReal.ofReal (‖x - y‖ ^ γ) * (ball (0 : E) 1).indicator 1 y ≤
      ENNReal.ofReal C * volume (ball (0 : E) 1) := by
  have hm : Measurable ((ball (0 : E) 1).indicator (1 : E → ℝ≥0∞)) :=
    measurable_const.indicator measurableSet_ball
  rw [← lintegral_indicator_one measurableSet_ball, ← lintegral_const_mul _ hm]
  refine lintegral_mono fun y ↦ ?_; by_cases hy : y ∈ ball (0 : E) 1
  · rw [Set.indicator_of_mem hy, Pi.one_apply, mul_one, mul_one]
    exact ENNReal.ofReal_le_ofReal (hpt y hy)
  · simp [hy]

private lemma lintegral_ball_one_rpow_ge (x : E) {γ C : ℝ}
    (hpt : ∀ᵐ y ∂volume, y ∈ ball (0 : E) 1 → C ≤ ‖x - y‖ ^ γ) :
    ENNReal.ofReal C * volume (ball (0 : E) 1) ≤
      ∫⁻ y : E, ENNReal.ofReal (‖x - y‖ ^ γ) * (ball (0 : E) 1).indicator 1 y := by
  have hm : Measurable ((ball (0 : E) 1).indicator (1 : E → ℝ≥0∞)) :=
    measurable_const.indicator measurableSet_ball
  rw [← lintegral_indicator_one measurableSet_ball, ← lintegral_const_mul _ hm]
  refine lintegral_mono_ae ?_; filter_upwards [hpt] with y hy; by_cases hyB : y ∈ ball (0 : E) 1
  · rw [Set.indicator_of_mem hyB, Pi.one_apply, mul_one, mul_one]
    exact ENNReal.ofReal_le_ofReal (hy hyB)
  · simp [hyB]

private lemma schwarzRearrangement_ball_one (c : E) :
    TauCeti.schwarzRearrangement volume ((ball c 1).indicator (1 : E → ℝ≥0∞)) =
      (ball (0 : E) 1).indicator 1 := by
  change TauCeti.schwarzRearrangement volume ((ball c 1).indicator (fun _ ↦ (1 : ℝ≥0∞))) =
    (ball (0 : E) 1).indicator (fun _ ↦ (1 : ℝ≥0∞))
  rw [TauCeti.schwarzRearrangement_indicator, ← symmetrizedBall_def,
    symmetrizedBall_eq_ball_of_measure_ball_eq volume
      (Measure.addHaar_ball_center volume c 1).symm]

end WitnessHelpers

private lemma fin_two_ball_five_bounds :
    let E := EuclideanSpace ℝ (Fin 2); let c : E := (5 : ℝ) • EuclideanSpace.single 0 1
    let g : E → ℝ≥0∞ := (ball c 1).indicator 1; let f : E → ℝ≥0∞ := (ball (0 : E) 1).indicator 1
    let V := volume (ball (0 : E) 1)
    TauCeti.schwarzRearrangement volume g = f ∧ TauCeti.schwarzRearrangement volume f = f ∧
      0 < V * V ∧ V * V < ∞ ∧ volume (ball c 1) * V = V * V ∧
      (∀ x ∈ ball c 1, ∀ y ∈ ball (0 : E) 1, 3 ≤ ‖x - y‖) ∧
      (∀ x ∈ ball (0 : E) 1, ∀ y ∈ ball (0 : E) 1, ‖x - y‖ ≤ 2) := by
  intro E c g f V; have hc : ‖c‖ = 5 := by
    rw [norm_smul, norm_euclideanSpace_single_one, mul_one, Real.norm_of_nonneg (by norm_num)]
  refine ⟨schwarzRearrangement_ball_one c, schwarzRearrangement_ball_one 0,
    ENNReal.mul_pos (measure_ball_pos (volume : Measure E) 0 zero_lt_one).ne'
      (measure_ball_pos (volume : Measure E) 0 zero_lt_one).ne',
    ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top,
    by rw [Measure.addHaar_ball_center volume c 1],
    fun x hx y hy ↦ by linarith [dist_ge_of_mem_balls hx hy, hc],
    fun x hx y hy ↦ (norm_sub_le x y).trans
      (by linarith [mem_ball_zero_iff.mp hx, mem_ball_zero_iff.mp hy])⟩

/-- Strict-inequality witness for the unweighted reversed Riesz inequality on `ℝ²`: taking
`g = (ball c 1).indicator 1` (`‖c‖ = 5`) and `f = (ball 0 1).indicator 1` with `γ = 2` yields
strictly positive finite integrals with the rearranged integral strictly smaller than the
original integral. -/
theorem exists_reversed_riesz_fin_two_strict :
    ∃ g f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞, Measurable g ∧ Measurable f ∧
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (2 : ℝ)) *
          TauCeti.schwarzRearrangement volume g x * TauCeti.schwarzRearrangement volume f y) <
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (2 : ℝ)) * g x * f y := by
  let E := EuclideanSpace ℝ (Fin 2); let c : E := (5 : ℝ) • EuclideanSpace.single 0 1
  let g : E → ℝ≥0∞ := (ball c 1).indicator 1; let f : E → ℝ≥0∞ := (ball (0 : E) 1).indicator 1
  obtain ⟨hgS, hfS, hV2_pos, hV2_fin, hvol, hsep, hdiam⟩ := fin_two_ball_five_bounds
  refine ⟨g, f, measurable_const.indicator measurableSet_ball,
    measurable_const.indicator measurableSet_ball, ?_⟩
  have hLHS : (∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (‖x - y‖ ^ (2 : ℝ)) *
        TauCeti.schwarzRearrangement volume g x * TauCeti.schwarzRearrangement volume f y) ≤
      ENNReal.ofReal 4 * (volume (ball (0 : E) 1) * volume (ball (0 : E) 1)) := by
    rw [hgS, hfS]; refine lintegral_balls_rpow_le measurableSet_ball measurableSet_ball
      fun x hx y hy ↦ by
        have := hdiam x hx y hy; rw [Real.rpow_two]; nlinarith [norm_nonneg (x - y)]
  have hRHS : ENNReal.ofReal 9 * (volume (ball (0 : E) 1) * volume (ball (0 : E) 1)) ≤
      ∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (‖x - y‖ ^ (2 : ℝ)) * g x * f y := by
    rw [← hvol]; refine lintegral_balls_rpow_ge measurableSet_ball measurableSet_ball
      fun x hx ↦ .of_forall fun y hy ↦ by have := hsep x hx y hy; rw [Real.rpow_two]; nlinarith
  exact hLHS.trans_lt (((ENNReal.mul_lt_mul_iff_left hV2_pos.ne' hV2_fin.ne).mpr
    ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num : (4 : ℝ) < 9))).trans_le hRHS)

/-- Positive equality witness for the unweighted reversed Riesz inequality on `ℝ²`:
`g = f = (ball 0 1).indicator 1` with `γ = 2` achieves positive finite equality. -/
theorem exists_pos_reversed_riesz_fin_two_eq :
    ∃ g f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞, Measurable g ∧ Measurable f ∧
      0 < (∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (2 : ℝ)) * g x * f y) ∧
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (2 : ℝ)) * g x * f y) < ∞ ∧
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (2 : ℝ)) *
          TauCeti.schwarzRearrangement volume g x * TauCeti.schwarzRearrangement volume f y) =
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (2 : ℝ)) * g x * f y := by
  let E := EuclideanSpace ℝ (Fin 2); let f : E → ℝ≥0∞ := (ball (0 : E) 1).indicator 1
  let c : E := (3 / 4 : ℝ) • EuclideanSpace.single 0 1
  have hc : ‖c‖ = 3 / 4 := by
    rw [norm_smul, norm_euclideanSpace_single_one, mul_one, Real.norm_of_nonneg (by norm_num)]
  let A : Set E := ball c (1 / 8); let B : Set E := ball 0 (1 / 4)
  have hA_sub : A ⊆ ball (0 : E) 1 := fun x hx ↦ by
    rw [mem_ball, dist_eq_norm] at hx; rw [mem_ball_zero_iff]
    calc ‖x‖ = ‖(x - c) + c‖ := by congr 1; abel
      _ ≤ ‖x - c‖ + ‖c‖ := norm_add_le _ _
      _ < 1 := by linarith [hc]
  have hpos : 0 < ∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (‖x - y‖ ^ (2 : ℝ)) * f x * f y := by
    have hlow := lintegral_balls_rpow_ge (A := A) (B := B) (γ := 2) (C := 1 / 16)
      measurableSet_ball measurableSet_ball fun x hx ↦ .of_forall fun y hy ↦ by
        have h14 : 1 / 4 ≤ ‖x - y‖ := by linarith [dist_ge_of_mem_balls hx hy, hc]
        rw [Real.rpow_two]; nlinarith
    have hmono : (∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (‖x - y‖ ^ (2 : ℝ)) *
          A.indicator 1 x * B.indicator 1 y) ≤
        ∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (‖x - y‖ ^ (2 : ℝ)) * f x * f y :=
      lintegral_mono fun x ↦ lintegral_mono fun y ↦ mul_le_mul' (mul_le_mul_right
        (Set.indicator_le_indicator_of_subset hA_sub (fun _ ↦ zero_le) x) _)
        (Set.indicator_le_indicator_of_subset
          (ball_subset_ball (by norm_num)) (fun _ ↦ zero_le) y)
    refine lt_of_lt_of_le (by
      dsimp only [A, B]; exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
        (ENNReal.mul_pos (measure_ball_pos (volume : Measure E) c (by norm_num)).ne'
          (measure_ball_pos (volume : Measure E) 0 (by norm_num)).ne').ne') (hlow.trans hmono)
  have hfin : (∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (‖x - y‖ ^ (2 : ℝ)) * f x * f y) < ∞ := by
    refine (lintegral_balls_rpow_le (C := 4) measurableSet_ball measurableSet_ball
      fun x hx y hy ↦ ?_).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top))
    rw [mem_ball_zero_iff] at hx hy
    have hnorm : ‖x - y‖ ≤ 2 := (norm_sub_le x y).trans (by linarith)
    rw [Real.rpow_two]; nlinarith [norm_nonneg (x - y)]
  exact ⟨f, f, measurable_const.indicator measurableSet_ball,
    measurable_const.indicator measurableSet_ball, hpos, hfin,
    by rw [schwarzRearrangement_ball_one (0 : E)]⟩

/-- Hypothesis-sharpness witness (`γ = -1 < 0` reverses the inequality): for `γ = -1`, the
reversed Riesz inequality strictly fails on `ℝ²`, with the rearranged integral strictly larger
than the original integral. -/
theorem not_reversed_riesz_neg_rpow_fin_two :
    ∃ g f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞, Measurable g ∧ Measurable f ∧
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-1 : ℝ)) * g x * f y) <
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-1 : ℝ)) *
          TauCeti.schwarzRearrangement volume g x * TauCeti.schwarzRearrangement volume f y := by
  let E := EuclideanSpace ℝ (Fin 2); let c : E := (5 : ℝ) • EuclideanSpace.single 0 1
  let g : E → ℝ≥0∞ := (ball c 1).indicator 1; let f : E → ℝ≥0∞ := (ball (0 : E) 1).indicator 1
  obtain ⟨hgS, hfS, hV2_pos, hV2_fin, hvol, hsep, hdiam⟩ := fin_two_ball_five_bounds
  refine ⟨g, f, measurable_const.indicator measurableSet_ball,
    measurable_const.indicator measurableSet_ball, ?_⟩
  have hRHS : (∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (‖x - y‖ ^ (-1 : ℝ)) * g x * f y) ≤
      ENNReal.ofReal (1 / 3 : ℝ) * (volume (ball (0 : E) 1) * volume (ball (0 : E) 1)) := by
    rw [← hvol]
    refine lintegral_balls_rpow_le measurableSet_ball measurableSet_ball fun x hx y hy ↦ ?_
    rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) (hsep x hx y hy)
  have hLHS : ENNReal.ofReal (1 / 2 : ℝ) * (volume (ball (0 : E) 1) * volume (ball (0 : E) 1)) ≤
      ∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (‖x - y‖ ^ (-1 : ℝ)) *
        TauCeti.schwarzRearrangement volume g x * TauCeti.schwarzRearrangement volume f y := by
    rw [hgS, hfS]
    refine lintegral_balls_rpow_ge measurableSet_ball measurableSet_ball fun x hx ↦ ?_
    filter_upwards [(volume : Measure E).ae_ne x] with y hyx hy
    rw [Real.rpow_neg_one, one_div]
    exact inv_anti₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hyx.symm)) (hdiam x hx y hy)
  exact hRHS.trans_lt (((ENNReal.mul_lt_mul_iff_left hV2_pos.ne' hV2_fin.ne).mpr
    ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
      (by norm_num : (1 / 3 : ℝ) < 1 / 2))).trans_le hLHS)

/-- Witnesses for radial monotonicity of positive-exponent power potentials and its `γ = -1`
reversal: for `F r = (Iio 1).indicator 1 r` on `ℝ²`, `x₁ = 0`, and `x₂ = (5 : ℝ) • e₀`, the
potential increases strictly for `γ = 2` and decreases strictly for `γ = -1`. -/
theorem exists_radial_potential_strict_and_not_neg :
    ∃ (F : ℝ → ℝ≥0∞) (x₁ x₂ : EuclideanSpace ℝ (Fin 2)),
      AntitoneOn F (Ici 0) ∧ ‖x₁‖ < ‖x₂‖ ∧
      (∫⁻ y, ENNReal.ofReal (‖x₁ - y‖ ^ (2 : ℝ)) * F ‖y‖) <
        (∫⁻ y, ENNReal.ofReal (‖x₂ - y‖ ^ (2 : ℝ)) * F ‖y‖) ∧
      (∫⁻ y, ENNReal.ofReal (‖x₂ - y‖ ^ (-1 : ℝ)) * F ‖y‖) <
        (∫⁻ y, ENNReal.ofReal (‖x₁ - y‖ ^ (-1 : ℝ)) * F ‖y‖) := by
  let E := EuclideanSpace ℝ (Fin 2); let F : ℝ → ℝ≥0∞ := (Iio (1 : ℝ)).indicator 1
  have hF_anti : AntitoneOn F (Ici 0) := fun r₁ _ r₂ _ hr ↦ by
    by_cases h₂ : r₂ < 1 <;> [simp [F, h₂, hr.trans_lt h₂]; simp [F, h₂]]
  let x₁ : E := 0; let x₂ : E := (5 : ℝ) • EuclideanSpace.single 0 1
  have hx₂ : ‖x₂‖ = 5 := by
    rw [norm_smul, norm_euclideanSpace_single_one, mul_one, Real.norm_of_nonneg (by norm_num)]
  have hF_eq : ∀ y : E, F ‖y‖ = (ball (0 : E) 1).indicator 1 y := fun y ↦ by
    dsimp only [F]; by_cases hy : ‖y‖ < 1
    · rw [Set.indicator_of_mem (mem_Iio.mpr hy), Set.indicator_of_mem (mem_ball_zero_iff.mpr hy),
        Pi.one_apply, Pi.one_apply]
    · rw [Set.indicator_of_notMem (mt mem_Iio.mp hy),
        Set.indicator_of_notMem (mt mem_ball_zero_iff.mp hy)]
  let V := volume (ball (0 : E) 1)
  have hV_pos : 0 < V := measure_ball_pos (volume : Measure E) 0 zero_lt_one
  have hV_fin : V < ∞ := measure_ball_lt_top
  refine ⟨F, x₁, x₂, hF_anti, by simp [x₁, hx₂], ?_, ?_⟩
  · simp_rw [hF_eq]
    have h1 := lintegral_ball_one_rpow_le x₁ (γ := (2 : ℝ)) (C := 1) fun y hy ↦ by
      rw [mem_ball_zero_iff] at hy; simp only [x₁, zero_sub, norm_neg, Real.rpow_two]
      nlinarith [norm_nonneg y]
    have h2 := lintegral_ball_one_rpow_ge x₂ (γ := (2 : ℝ)) (C := 16) (.of_forall fun y hy ↦ by
      have h4 : 4 ≤ ‖x₂ - y‖ := by
        have := norm_le_norm_sub_add x₂ y; rw [hx₂] at this; linarith [mem_ball_zero_iff.mp hy]
      rw [Real.rpow_two]; nlinarith)
    exact h1.trans_lt (((ENNReal.mul_lt_mul_iff_left hV_pos.ne' hV_fin.ne).mpr
      ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
        (by norm_num : (1 : ℝ) < 16))).trans_le h2)
  · simp_rw [hF_eq]
    have h1 := lintegral_ball_one_rpow_le x₂ (γ := (-1 : ℝ)) (C := 1 / 4) fun y hy ↦ by
      have h4 : 4 ≤ ‖x₂ - y‖ := by
        have := norm_le_norm_sub_add x₂ y; rw [hx₂] at this; linarith [mem_ball_zero_iff.mp hy]
      rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) h4
    have h2 := lintegral_ball_one_rpow_ge x₁ (γ := (-1 : ℝ)) (C := 1) (by
      filter_upwards [(volume : Measure E).ae_ne 0] with y hy0 hy
      rw [mem_ball_zero_iff] at hy; simp only [x₁, zero_sub, norm_neg, Real.rpow_neg_one]
      exact (one_le_inv₀ (norm_pos_iff.mpr hy0)).mpr hy.le)
    exact h1.trans_lt (((ENNReal.mul_lt_mul_iff_left hV_pos.ne' hV_fin.ne).mpr
      ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
        (by norm_num : (1 / 4 : ℝ) < 1))).trans_le h2)

end Witnesses

end MeasureTheory

end
