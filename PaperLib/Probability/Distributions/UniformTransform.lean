/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.Distributions.Uniform.AddCircle

/-!
# Independence-Preserving Transformations of Uniform Variables

Self-invariance and independence theorems of Deng and George (1992, Theorem 3.2) for two
independent standard uniform random variables `U, V ~ uniformMeasure 0 1`, all proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. The quotient-minimum transformation `(u, v) ↦ min (u / v) ((1 - u) / (1 - v))` satisfies that
   `(min (U / V) ((1 - U) / (1 - V)), V)` has joint law
   `(uniformMeasure 0 1).prod (uniformMeasure 0 1)`, so the transformed variable has law
   `uniformMeasure 0 1` and is independent of `V`.
2. The fractional-part sum transformation `(u, v) ↦ Int.fract (u + v)` preserves
   `(uniformMeasure 0 1).prod (uniformMeasure 0 1)` jointly with `V`, so `Int.fract (U + V)` has
   law `uniformMeasure 0 1` and is independent of `V`.

We also record fiberwise image descriptions on `(0, 1)` used in functional-equation applications
and non-independence counterexamples when `U` and `V` are coupled.

## Main results

- `ProbabilityTheory.map_prod_uniformMeasure_min_div_eq`,
  `ProbabilityTheory.IndepFun.indepFun_min_div_of_uniformMeasure`,
  `ProbabilityTheory.IndepFun.hasLaw_min_div_of_uniformMeasure`:
  Deng–George quotient-minimum transformation for independent uniform `(0, 1)` variables.
- `ProbabilityTheory.map_prod_uniformMeasure_fract_add_eq`,
  `ProbabilityTheory.IndepFun.indepFun_fract_add_of_uniformMeasure`,
  `ProbabilityTheory.IndepFun.hasLaw_fract_add_of_uniformMeasure`:
  fractional-part sum transformation for independent uniform `(0, 1)` variables.
- `ProbabilityTheory.image_Ioo_min_div`, `ProbabilityTheory.image_Ioo_fract_add`:
  exact image sets of the fiber maps `y ↦ min (a / y) ((1 - a) / (1 - y))` and
  `y ↦ Int.fract (a + y)` on `(0, 1)` for `a ∈ (0, 1)`.
- `ProbabilityTheory.not_indepFun_fract_add_self_uniformMeasure`,
  `ProbabilityTheory.not_indepFun_min_div_one_sub_self_uniformMeasure`:
  independence sharpness witnesses when `U` and `V` fail to be independent.

## References

- L.-Y. Deng and E. O. George (1992), Theorem 3.2.
- L. Devroye, *Non-Uniform Random Variate Generation*, Springer, 1986,
  `doi:10.1007/978-1-4613-8643-8`.
- H. A. David and H. N. Nagaraja, *Order Statistics*, Wiley, 2003,
  `doi:10.1002/0471722162`.
- R. Pyke, *Spacings*, J. R. Stat. Soc. Ser. B, 1965,
  `doi:10.1111/j.2517-6161.1965.tb00602.x`.
- M. D. Springer and W. E. Thompson, *The Distribution of Products of Independent Random Variables*,
  SIAM J. Appl. Math., 1966, `doi:10.1137/0114046`.
* Kazuki Okamura, *Non-existence of measurable solutions of certain functional equations via
  probabilistic approaches*, arXiv:2105.09804 (2021) (source licensed under CC BY 4.0).

## Tags

uniform distribution, independence, fractional part, Haar measure
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

open TauCeti.Probability

private theorem uniformMeasure_zero_one_eq_restrict_Ioo :
    uniformMeasure 0 1 = volume.restrict (Ioo (0 : ℝ) 1) := by
  rw [uniformMeasure_eq_smul, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  norm_num

private theorem ae_mem_Ioo_uniformMeasure_zero_one :
    ∀ᵐ x ∂(uniformMeasure 0 1), x ∈ Ioo (0 : ℝ) 1 := by
  rw [uniformMeasure_zero_one_eq_restrict_Ioo]
  exact ae_restrict_mem measurableSet_Ioo

private theorem hasLaw_and_indepFun_of_map_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (hinv : (μ.prod μ).map (fun p : ℝ × ℝ ↦ (F p, p.2)) = μ.prod μ)
    {U V : Ω → ℝ} (hU : HasLaw U μ P) (hV : HasLaw V μ P) (hUV : IndepFun U V P) :
    HasLaw (fun ω ↦ F (U ω, V ω)) μ P ∧ IndepFun (fun ω ↦ F (U ω, V ω)) V P := by
  have := hU.isProbabilityMeasure
  let G : ℝ × ℝ → ℝ × ℝ := fun p ↦ (F p, p.2)
  have hG : Measurable G := hF.prodMk measurable_snd
  have hm : AEMeasurable (fun ω ↦ (U ω, V ω)) P := hU.aemeasurable.prodMk hV.aemeasurable
  have hjoint : HasLaw (fun ω ↦ (F (U ω, V ω), V ω)) (μ.prod μ) P := by
    refine ⟨hG.comp_aemeasurable hm, ?_⟩
    rw [show (fun ω ↦ (F (U ω, V ω), V ω)) = G ∘ (fun ω ↦ (U ω, V ω)) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable hG.aemeasurable hm,
      (hUV.hasLaw_prod hU hV).map_eq]
    exact hinv
  have hF_law : HasLaw (fun ω ↦ F (U ω, V ω)) μ P := by
    simpa [Function.comp_def, measurePreserving_fst.map_eq] using
      (measurePreserving_fst (μ := μ) (ν := μ)).comp_hasLaw hjoint
  exact ⟨hF_law, (indepFun_iff_hasLaw_prodMk_prod hF_law hV).mpr hjoint⟩

private theorem map_prod_fst_snd_eq_prod {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] {f : α × α → α} (hf : Measurable f)
    (h_fiber : ∀ᵐ y ∂μ, μ.map (fun x ↦ f (x, y)) = μ) :
    (μ.prod μ).map (fun p : α × α ↦ (f p, p.2)) = μ.prod μ := by
  let T : α × α → α × α := fun p ↦ (f p, p.2)
  have hT : Measurable T := hf.prodMk measurable_snd
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  have hst : MeasurableSet (s ×ˢ t) := hs.prod ht
  rw [Measure.map_apply hT hst]
  change (μ.prod μ) (T ⁻¹' (s ×ˢ t)) = μ s * μ t
  rw [← lintegral_indicator_one (hT hst)]
  change ∫⁻ p : α × α, (T ⁻¹' (s ×ˢ t)).indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂(μ.prod μ) =
    μ s * μ t
  rw [lintegral_prod_symm _ (measurable_const.indicator (hT hst)).aemeasurable]
  have h_inner : ∀ᵐ y ∂μ,
      (∫⁻ x : α, (T ⁻¹' (s ×ˢ t)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂μ) =
        t.indicator (fun _ ↦ μ s) y := by
    filter_upwards [h_fiber] with y hy
    by_cases hyt : y ∈ t
    · have h_ind : (fun x : α ↦ (T ⁻¹' (s ×ˢ t)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) =
          fun x ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f (x, y)) := by
        ext x
        by_cases hfx : f (x, y) ∈ s <;> simp [T, hfx, hyt]
      rw [h_ind, indicator_of_mem hyt]
      have hmap := lintegral_map (f := s.indicator (fun _ ↦ (1 : ℝ≥0∞)))
        (g := fun x ↦ f (x, y)) (measurable_const.indicator hs)
        (hf.comp (measurable_id.prodMk measurable_const)) (μ := μ)
      rw [← hmap, hy]
      exact lintegral_indicator_one hs
    · have h_ind : (fun x : α ↦ (T ⁻¹' (s ×ˢ t)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) = 0 := by
        ext x
        simp [T, hyt]
      rw [h_ind, indicator_of_notMem hyt]
      exact lintegral_zero
  rw [lintegral_congr_ae h_inner, lintegral_indicator ht, setLIntegral_const, mul_comm]

section QuotientMin

/-- Fiberwise characterization of `{u | min (u / v) ((1 - u) / (1 - v)) ≤ z} ∩ (0, 1)`
for a fixed `v ∈ (0, 1)`. -/
private theorem preimage_min_div_Iic_inter_Ioo {v z : ℝ} (hv : v ∈ Ioo 0 1) :
    {u : ℝ | min (u / v) ((1 - u) / (1 - v)) ≤ z} ∩ Ioo 0 1 =
      if z ≤ 0 then ∅
      else if z < 1 then Ioc 0 (z * v) ∪ Ico (1 - z * (1 - v)) 1
      else Ioo 0 1 := by
  have hv0 : 0 < v := hv.1
  have hv1 : 0 < 1 - v := sub_pos.mpr hv.2
  split_ifs with hz0 hz1
  · ext u
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
    rintro hmin hu0 hu1
    rcases min_le_iff.mp hmin with h | h
    · have : 0 < u / v := div_pos hu0 hv0
      linarith
    · have : 0 < (1 - u) / (1 - v) := div_pos (sub_pos.mpr hu1) hv1
      linarith
  · have hz_pos : 0 < z := lt_of_not_ge hz0
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo, mem_union, mem_Ioc, mem_Ico, min_le_iff,
      div_le_iff₀ hv0, div_le_iff₀ hv1]
    constructor
    · rintro ⟨h | h, hu0, hu1⟩
      · exact Or.inl ⟨hu0, h⟩
      · exact Or.inr ⟨by linarith, hu1⟩
    · rintro (⟨hu0, huz⟩ | ⟨hzu, hu1⟩)
      · have huz1 : u < 1 := lt_of_le_of_lt huz (by nlinarith [hz_pos])
        exact ⟨Or.inl huz, hu0, huz1⟩
      · have hzu0 : 0 < u := lt_of_lt_of_le (by nlinarith [hz_pos]) hzu
        exact ⟨Or.inr (by linarith), hzu0, hu1⟩
  · have hz1_le : 1 ≤ z := not_lt.mp hz1
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo, min_le_iff, div_le_iff₀ hv0,
      div_le_iff₀ hv1, and_iff_right_iff_imp]
    rintro ⟨-, -⟩
    rcases le_or_gt u v with huv | hvu
    · exact Or.inl (by nlinarith [hz1_le])
    · exact Or.inr (by nlinarith [hz1_le])

/-- For every `v ∈ (0, 1)`, the conditional distribution of `u ↦ min (u / v) ((1 - u) / (1 - v))`
under `uniformMeasure 0 1` is again `uniformMeasure 0 1`. -/
private theorem map_uniformMeasure_min_div_of_mem {v : ℝ} (hv : v ∈ Ioo 0 1) :
    (uniformMeasure 0 1).map (fun u : ℝ ↦ min (u / v) ((1 - u) / (1 - v))) =
      uniformMeasure 0 1 := by
  have hmeas : Measurable (fun u : ℝ ↦ min (u / v) ((1 - u) / (1 - v))) := by fun_prop
  refine Measure.ext_of_Iic _ _ fun z ↦ ?_
  rw [Measure.map_apply hmeas measurableSet_Iic]
  conv_lhs =>
    rw [uniformMeasure_zero_one_eq_restrict_Ioo, Measure.restrict_apply' measurableSet_Ioo]
  change volume ({u : ℝ | min (u / v) ((1 - u) / (1 - v)) ≤ z} ∩ Ioo 0 1) =
    (uniformMeasure 0 1) (Iic z)
  rw [preimage_min_div_Iic_inter_Ioo hv, ← ofReal_cdf (uniformMeasure 0 1) z,
    cdf_uniformMeasure zero_lt_one z]
  rcases le_or_gt z 0 with hz0 | hz_pos
  · simp [hz0]
  · have hnot0 : ¬ z ≤ 0 := not_le.mpr hz_pos
    rcases lt_or_ge z 1 with hz1 | hge1
    · have hnot1 : ¬ 1 ≤ z := not_le.mpr hz1
      simp only [hnot0, hnot1, hz1, ite_false, ite_true, sub_zero, div_one]
      have hdisj : Disjoint (Ioc 0 (z * v)) (Ico (1 - z * (1 - v)) 1) := by
        rw [Set.disjoint_left]
        intro u hu1 hu2
        have : z * v < 1 - z * (1 - v) := by linarith
        exact not_le_of_gt (lt_of_le_of_lt hu1.2 this) hu2.1
      rw [measure_union hdisj measurableSet_Ico, Real.volume_Ioc, Real.volume_Ico]
      have hsub1 : z * v - 0 = z * v := sub_zero _
      have hsub2 : 1 - (1 - z * (1 - v)) = z * (1 - v) := by ring
      rw [hsub1, hsub2, ← ENNReal.ofReal_add (mul_nonneg hz_pos.le hv.1.le)
        (mul_nonneg hz_pos.le (sub_nonneg.mpr hv.2.le))]
      congr 1
      ring
    · have hnot_lt1 : ¬ z < 1 := not_lt.mpr hge1
      simp [hnot0, hnot_lt1, hge1, Real.volume_Ioo]

/-- **Deng–George quotient-minimum transformation (product measure form):**
pushing `(uniformMeasure 0 1).prod (uniformMeasure 0 1)` forward by
`(u, v) ↦ (min (u / v) ((1 - u) / (1 - v)), v)` preserves the product measure. -/
theorem map_prod_uniformMeasure_min_div_eq :
    ((uniformMeasure 0 1).prod (uniformMeasure 0 1)).map
        (fun p : ℝ × ℝ ↦ (min (p.1 / p.2) ((1 - p.1) / (1 - p.2)), p.2)) =
      (uniformMeasure 0 1).prod (uniformMeasure 0 1) :=
  map_prod_fst_snd_eq_prod (by fun_prop) <| by
    filter_upwards [ae_mem_Ioo_uniformMeasure_zero_one] with v hv
    exact map_uniformMeasure_min_div_of_mem hv

/-- If `U` and `V` are independent standard uniform random variables on `(0, 1)`, then
`min (U / V) ((1 - U) / (1 - V))` has law `uniformMeasure 0 1`. -/
theorem IndepFun.hasLaw_min_div_of_uniformMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → ℝ} (hU : HasLaw U (uniformMeasure 0 1) P) (hV : HasLaw V (uniformMeasure 0 1) P)
    (hUV : IndepFun U V P) :
    HasLaw (fun ω ↦ min (U ω / V ω) ((1 - U ω) / (1 - V ω))) (uniformMeasure 0 1) P :=
  (hasLaw_and_indepFun_of_map_prod (by fun_prop) map_prod_uniformMeasure_min_div_eq hU hV hUV).1

/-- **Deng–George quotient-minimum theorem:** if `U` and `V` are independent standard uniform
random variables on `(0, 1)`, then `min (U / V) ((1 - U) / (1 - V))` and `V` are
independent. -/
theorem IndepFun.indepFun_min_div_of_uniformMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → ℝ} (hU : HasLaw U (uniformMeasure 0 1) P) (hV : HasLaw V (uniformMeasure 0 1) P)
    (hUV : IndepFun U V P) :
    IndepFun (fun ω ↦ min (U ω / V ω) ((1 - U ω) / (1 - V ω))) V P :=
  (hasLaw_and_indepFun_of_map_prod (by fun_prop) map_prod_uniformMeasure_min_div_eq hU hV hUV).2

end QuotientMin

section FractionalSum

/-- Shearing `(a, b) ↦ (a + b, b)` preserves the product Haar measure on
`AddCircle (1 : ℝ) × AddCircle (1 : ℝ)`. -/
private theorem map_prod_haarAddCircle_add_left :
    ((AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))).prod AddCircle.haarAddCircle).map
        (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦ (p.1 + p.2, p.2)) =
      (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))).prod AddCircle.haarAddCircle :=
  map_prod_fst_snd_eq_prod (measurable_fst.add measurable_snd) <|
    Filter.Eventually.of_forall fun b ↦
      map_add_right_eq_self (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) b

/-- **Fractional-part sum transformation (product measure form):**
pushing `(uniformMeasure 0 1).prod (uniformMeasure 0 1)` forward by
`(u, v) ↦ (Int.fract (u + v), v)` preserves the product measure. -/
theorem map_prod_uniformMeasure_fract_add_eq :
    ((uniformMeasure 0 1).prod (uniformMeasure 0 1)).map
        (fun p : ℝ × ℝ ↦ (Int.fract (p.1 + p.2), p.2)) =
      (uniformMeasure 0 1).prod (uniformMeasure 0 1) := by
  let μ : Measure ℝ := uniformMeasure 0 1
  let ℍ : Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle
  let π : ℝ → AddCircle (1 : ℝ) := (↑)
  let ι : AddCircle (1 : ℝ) → ℝ := fun θ ↦ (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ)
  have hπ : Measurable π := AddCircle.measurable_mk'
  have hι : Measurable ι :=
    measurable_subtypeVal.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable
  have h_map_π : μ.map π = ℍ := by
    have h := TauCeti.Probability.map_coe_uniformMeasure (T := (1 : ℝ)) 0
    rwa [zero_add] at h
  have h_map_ι : ℍ.map ι = μ := by
    have h := TauCeti.Probability.map_coe_equivIco_haarAddCircle (T := (1 : ℝ)) 0
    conv_rhs at h => rw [zero_add]
    exact h
  have h_shear : ((μ.prod μ).map (Prod.map π π)).map
      (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦ (p.1 + p.2, p.2)) = ℍ.prod ℍ := by
    rw [← Measure.map_prod_map μ μ hπ hπ, h_map_π]
    exact map_prod_haarAddCircle_add_left
  have h_back : ((((μ.prod μ).map (Prod.map π π)).map
      (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦ (p.1 + p.2, p.2))).map
        (Prod.map ι ι)) = (ℍ.prod ℍ).map (Prod.map ι ι) :=
    congrArg (Measure.map (Prod.map ι ι)) h_shear
  rw [← Measure.map_prod_map ℍ ℍ hι hι, h_map_ι] at h_back
  have hS : Measurable (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦ (p.1 + p.2, p.2)) :=
    (measurable_fst.add measurable_snd).prodMk measurable_snd
  rw [Measure.map_map (hι.prodMap hι) hS,
    Measure.map_map ((hι.prodMap hι).comp hS) (hπ.prodMap hπ)] at h_back
  have h_ae : (fun p : ℝ × ℝ ↦ ((Prod.map ι ι ∘ fun q : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦
      (q.1 + q.2, q.2)) ∘ Prod.map π π) p) =ᵐ[μ.prod μ]
        (fun p : ℝ × ℝ ↦ (Int.fract (p.1 + p.2), p.2)) := by
    have h_snd_Ioo : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.2 ∈ Ioo (0 : ℝ) 1 :=
      (measurePreserving_snd (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
        ae_mem_Ioo_uniformMeasure_zero_one
    filter_upwards [h_snd_Ioo] with p hp2
    have h1 : ι (π p.1 + π p.2) = Int.fract (p.1 + p.2) := by
      have hm : (π p.1 + π p.2 : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (p.1 + p.2) := rfl
      simpa [ι, hm] using AddCircle.coe_equivIco_mk_apply (p := (1 : ℝ)) (p.1 + p.2)
    have h2 : ι (π p.2) = p.2 := by
      have hp_ico : p.2 ∈ Ico (0 : ℝ) (0 + 1) := by
        simpa [zero_add] using Ioo_subset_Ico_self hp2
      simpa [ι, π] using AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := (0 : ℝ)) hp_ico
    exact Prod.ext h1 h2
  rwa [Measure.map_congr h_ae] at h_back

/-- If `U` and `V` are independent standard uniform random variables on `(0, 1)`, then
`Int.fract (U + V)` has law `uniformMeasure 0 1`. -/
theorem IndepFun.hasLaw_fract_add_of_uniformMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → ℝ} (hU : HasLaw U (uniformMeasure 0 1) P) (hV : HasLaw V (uniformMeasure 0 1) P)
    (hUV : IndepFun U V P) :
    HasLaw (fun ω ↦ Int.fract (U ω + V ω)) (uniformMeasure 0 1) P :=
  (hasLaw_and_indepFun_of_map_prod (by fun_prop) map_prod_uniformMeasure_fract_add_eq hU hV hUV).1

/-- **Deng–George fractional-part sum theorem:** if `U` and `V` are independent standard uniform
random variables on `(0, 1)`, then `Int.fract (U + V)` and `V` are independent. -/
theorem IndepFun.indepFun_fract_add_of_uniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U V : Ω → ℝ} (hU : HasLaw U (uniformMeasure 0 1) P)
    (hV : HasLaw V (uniformMeasure 0 1) P) (hUV : IndepFun U V P) :
    IndepFun (fun ω ↦ Int.fract (U ω + V ω)) V P :=
  (hasLaw_and_indepFun_of_map_prod (by fun_prop) map_prod_uniformMeasure_fract_add_eq hU hV hUV).2

end FractionalSum

section FibersAndWitnesses

/-- For every `a ∈ (0, 1)`, the fiber map `y ↦ min (a / y) ((1 - a) / (1 - y))` maps
`(0, 1)` onto `(min a (1 - a), 1]`. -/
theorem image_Ioo_min_div {a : ℝ} (ha : a ∈ Ioo 0 1) :
    (fun y : ℝ ↦ min (a / y) ((1 - a) / (1 - y))) '' Ioo 0 1 = Ioc (min a (1 - a)) 1 := by
  ext z
  simp only [mem_image, mem_Ioo, mem_Ioc]
  constructor
  · rintro ⟨y, ⟨hy0, hy1⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · have hlt1 : a < a / y := (lt_div_iff₀ hy0).mpr (mul_lt_of_lt_one_right ha.1 hy1)
      have hlt2 : 1 - a < (1 - a) / (1 - y) :=
        (lt_div_iff₀ (sub_pos.mpr hy1)).mpr
          (mul_lt_of_lt_one_right (sub_pos.mpr ha.2) (by linarith))
      exact lt_min (lt_of_le_of_lt (min_le_left _ _) hlt1)
        (lt_of_le_of_lt (min_le_right _ _) hlt2)
    · rcases le_or_gt a y with hay | hya
      · exact (min_le_left _ _).trans ((div_le_one hy0).mpr hay)
      · exact (min_le_right _ _).trans ((div_le_one (sub_pos.mpr hy1)).mpr (by linarith))
  · rintro ⟨hz_gt, hz_le⟩
    rcases eq_or_lt_of_le hz_le with rfl | hz_lt
    · refine ⟨a, ha, ?_⟩
      have ha0 : a ≠ 0 := ha.1.ne'
      have ha1 : 1 - a ≠ 0 := (sub_pos.mpr ha.2).ne'
      simp [ha0, ha1]
    · have hz_pos : 0 < z := lt_trans (lt_min ha.1 (sub_pos.mpr ha.2)) hz_gt
      rcases lt_or_ge a z with hza | haz
      · refine ⟨a / z, ⟨div_pos ha.1 hz_pos, (div_lt_one hz_pos).mpr hza⟩, ?_⟩
        rw [div_div_cancel₀ ha.1.ne']
        refine min_eq_left ?_
        have hpos_den : 0 < 1 - a / z := sub_pos.mpr ((div_lt_one hz_pos).mpr hza)
        rw [le_div_iff₀ hpos_den]
        calc
          z * (1 - a / z) = z - a := by field_simp [hz_pos.ne']
          _ ≤ 1 - a := by linarith [hz_lt]
      · have hz1a : 1 - a < z := (min_lt_iff.mp hz_gt).resolve_left (not_lt.mpr haz)
        have hz1a_lt : (1 - a) / z < 1 := (div_lt_one hz_pos).mpr hz1a
        refine ⟨1 - (1 - a) / z,
          ⟨sub_pos.mpr hz1a_lt, by linarith [div_pos (sub_pos.mpr ha.2) hz_pos]⟩, ?_⟩
        have hsub : 1 - (1 - (1 - a) / z) = (1 - a) / z := by ring
        rw [hsub, div_div_cancel₀ (sub_pos.mpr ha.2).ne']
        refine min_eq_right ?_
        have hpos_den : 0 < 1 - (1 - a) / z := sub_pos.mpr hz1a_lt
        rw [le_div_iff₀ hpos_den]
        calc
          z * (1 - (1 - a) / z) = z - (1 - a) := by field_simp [hz_pos.ne']
          _ ≤ a := by linarith [hz_lt]

/-- For every `a ∈ (0, 1)`, the fiber map `y ↦ Int.fract (a + y)` maps `(0, 1)` onto
`[0, 1) \ {a}`. -/
theorem image_Ioo_fract_add {a : ℝ} (ha : a ∈ Ioo 0 1) :
    (fun y : ℝ ↦ Int.fract (a + y)) '' Ioo 0 1 = Ico 0 1 \ {a} := by
  ext z
  simp only [mem_image, mem_Ioo, mem_sdiff, mem_Ico, mem_singleton_iff]
  constructor
  · rintro ⟨y, ⟨hy0, hy1⟩, hza⟩
    refine ⟨hza ▸ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, fun hza_eq ↦ ?_⟩
    rw [hza_eq] at hza
    obtain ⟨-, -, k, hk⟩ := Int.fract_eq_iff.mp hza
    have hk_eq : (k : ℝ) = y := by linarith
    have hk_gt : (0 : ℤ) < k := by
      exact_mod_cast (show (0 : ℝ) < k by linarith [hy0, hk_eq])
    have hk_lt : k < (1 : ℤ) := by
      exact_mod_cast (show (k : ℝ) < 1 by linarith [hy1, hk_eq])
    omega
  · rintro ⟨⟨hz0, hz1⟩, hza⟩
    rcases lt_trichotomy z a with hlt | heq | hgt
    · refine ⟨z + (1 - a), ⟨by linarith [ha.2], by linarith⟩, ?_⟩
      rw [show a + (z + (1 - a)) = z + (1 : ℕ) by ring, Int.fract_add_natCast,
        Int.fract_eq_self.mpr ⟨hz0, hz1⟩]
    · exact (hza heq).elim
    · refine ⟨z - a, ⟨by linarith, by linarith [ha.1]⟩, ?_⟩
      rw [show a + (z - a) = z by ring, Int.fract_eq_self.mpr ⟨hz0, hz1⟩]

private theorem not_indepFun_id_uniformMeasure_of_preimage {f : ℝ → ℝ}
    (s₁ s₂ : Set ℝ) (hs₂ : MeasurableSet s₂) (hdisj : Disjoint s₁ s₂)
    (hlhs : (f ⁻¹' Iio (1 / 2) ∩ id ⁻¹' Iio (1 / 4)) ∩ Ioo 0 1 = Ioo 0 (1 / 4))
    (hpre1 : (f ⁻¹' Iio (1 / 2)) ∩ Ioo 0 1 = s₁ ∪ s₂)
    (hvol : (volume s₁ + volume s₂).toReal * (1 / 4 : ℝ) ≠ 1 / 4) :
    ¬ IndepFun f id (uniformMeasure 0 1) := by
  intro hind
  have h := hind.measure_inter_preimage_eq_mul measurableSet_Iio measurableSet_Iio
    (s := Iio (1 / 2)) (t := Iio (1 / 4))
  have hpre2 : (id ⁻¹' Iio (1 / 4)) ∩ Ioo (0 : ℝ) 1 = Ioo 0 (1 / 4) := by
    ext u
    simp only [mem_inter_iff, mem_preimage, id_eq, mem_Iio, mem_Ioo]
    constructor <;> intro hu
    · exact ⟨hu.2.1, hu.1⟩
    · exact ⟨hu.2, hu.1, by linarith [hu.2]⟩
  rw [uniformMeasure_zero_one_eq_restrict_Ioo,
    Measure.restrict_apply' measurableSet_Ioo,
    Measure.restrict_apply' measurableSet_Ioo,
    Measure.restrict_apply' measurableSet_Ioo,
    hlhs, hpre1, hpre2, measure_union hdisj hs₂, Real.volume_Ioo] at h
  have hr := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4 - 0)] at hr
  norm_num at hr
  exact hvol (by linarith)

/-- Sharpness witness for independence in `IndepFun.indepFun_fract_add_of_uniformMeasure`:
when `U = V = id` on `(ℝ, uniformMeasure 0 1)`, `Int.fract (U + U)` and `U` are not
independent. -/
theorem not_indepFun_fract_add_self_uniformMeasure :
    ¬ IndepFun (fun u : ℝ ↦ Int.fract (u + u)) id (uniformMeasure 0 1) := by
  refine not_indepFun_id_uniformMeasure_of_preimage (Ioo 0 (1 / 4)) (Ico (1 / 2) (3 / 4))
    measurableSet_Ico ?_ ?_ ?_ ?_
  · rw [Set.disjoint_left]
    intro u hu1 hu2
    linarith [hu1.2, hu2.1]
  · ext u
    simp only [mem_inter_iff, mem_preimage, id_eq, mem_Iio, mem_Ioo]
    constructor
    · rintro ⟨⟨-, hu4⟩, hu0, -⟩
      exact ⟨hu0, hu4⟩
    · rintro ⟨hu0, hu4⟩
      have hu2 : Int.fract (u + u) = u + u := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      exact ⟨⟨by linarith [hu2], hu4⟩, hu0, by linarith⟩
  · ext u
    simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_Ioo, mem_union, mem_Ico]
    constructor
    · rintro ⟨hfr, hu0, hu1⟩
      rcases lt_or_ge (u + u) 1 with h1 | h1
      · left
        have heq : Int.fract (u + u) = u + u := Int.fract_eq_self.mpr ⟨by linarith, h1⟩
        exact ⟨hu0, by linarith [heq]⟩
      · right
        have heq : Int.fract (u + u) = u + u - 1 := by
          have hsub : Int.fract (u + u - (1 : ℕ)) = u + u - 1 := by
            rw [Nat.cast_one, Int.fract_eq_self]
            constructor <;> linarith
          simpa using (Int.fract_sub_natCast (u + u) 1).symm.trans hsub
        exact ⟨by linarith, by linarith [heq]⟩
    · rintro (⟨hu0, hu4⟩ | ⟨hu2, hu34⟩)
      · have heq : Int.fract (u + u) = u + u := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
        exact ⟨by linarith [heq], hu0, by linarith⟩
      · have heq : Int.fract (u + u) = u + u - 1 := by
          have hsub : Int.fract (u + u - (1 : ℕ)) = u + u - 1 := by
            rw [Nat.cast_one, Int.fract_eq_self]
            constructor <;> linarith
          simpa using (Int.fract_sub_natCast (u + u) 1).symm.trans hsub
        exact ⟨by linarith [heq], by linarith, by linarith⟩
  · rw [Real.volume_Ioo, Real.volume_Ico,
      ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    norm_num

/-- Sharpness witness for independence in `IndepFun.indepFun_min_div_of_uniformMeasure`:
for `U = 1 - id` and `V = id` on `(ℝ, uniformMeasure 0 1)` (coupled rather than independent),
`min (U / V) ((1 - U) / (1 - V))` and `V` are not independent. -/
theorem not_indepFun_min_div_one_sub_self_uniformMeasure :
    ¬ IndepFun (fun u : ℝ ↦ min ((1 - u) / u) (u / (1 - u))) id (uniformMeasure 0 1) := by
  refine not_indepFun_id_uniformMeasure_of_preimage (Ioo 0 (1 / 3)) (Ioo (2 / 3) 1)
    measurableSet_Ioo ?_ ?_ ?_ ?_
  · rw [Set.disjoint_left]
    intro u hu1 hu2
    linarith [hu1.2, hu2.1]
  · ext u
    simp only [mem_inter_iff, mem_preimage, id_eq, mem_Iio, mem_Ioo, min_lt_iff]
    constructor
    · rintro ⟨⟨-, hu4⟩, hu0, -⟩
      exact ⟨hu0, hu4⟩
    · rintro ⟨hu0, hu4⟩
      have h1 : u / (1 - u) < 1 / 2 := by
        rw [div_lt_iff₀ (by linarith)]
        linarith
      exact ⟨⟨Or.inr h1, hu4⟩, hu0, by linarith⟩
  · ext u
    simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_Ioo, mem_union, min_lt_iff]
    constructor
    · rintro ⟨h1 | h2, hu0, hu1⟩
      · right
        rw [div_lt_iff₀ hu0] at h1
        exact ⟨by linarith, hu1⟩
      · left
        rw [div_lt_iff₀ (by linarith)] at h2
        exact ⟨hu0, by linarith⟩
    · rintro (⟨hu0, hu3⟩ | ⟨hu23, hu1⟩)
      · have hlt : u / (1 - u) < 1 / 2 := by
          rw [div_lt_iff₀ (by linarith)]
          linarith
        exact ⟨Or.inr hlt, hu0, by linarith⟩
      · have hlt : (1 - u) / u < 1 / 2 := by
          rw [div_lt_iff₀ (by linarith)]
          linarith
        exact ⟨Or.inl hlt, by linarith, hu1⟩
  · rw [Real.volume_Ioo, Real.volume_Ioo,
      ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    norm_num

end FibersAndWitnesses

end ProbabilityTheory
