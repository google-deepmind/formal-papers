module

public import PaperLib.Probability.Concentration.TalagrandDistance
public import PaperLib.Probability.Concentration.TalagrandSharpness

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Talagrand's Convex-Distance Concentration Inequality

This module formalizes a complete proof under standard Lean axioms of
`ProbabilityTheory.talagrand_convexDist_concentration` (Talagrand 1995, Publ. Math. IHÉS 81,
Theorem 4.1.1) via compact inner regularity and product-dimension induction, re-exporting
Talagrand's convex distance and primal–dual convex-hull geometry from `TalagrandDistance` and
sharpness counterexamples from `TalagrandSharpness`, together with consequences in Lean with
standard axioms for
convex Lipschitz observables and base-case proofs for one-coordinate spaces and
arbitrary-dimensional product rectangles.

## Main declarations

* Re-exported from `PaperLib.Probability.Concentration.TalagrandDistance`:
  `ProbabilityTheory.talagrandDisagreementVec`, `ProbabilityTheory.talagrandConvexDist`,
  `ProbabilityTheory.talagrandEnlargement`,
  `ProbabilityTheory.talagrandConvexDist_le_sqrt_hammingDist`,
  `ProbabilityTheory.talagrandConvexDist_lt_top`,
  `ProbabilityTheory.exists_mem_convexHull_disagreementVec_norm_eq`,
  `ProbabilityTheory.talagrandConvexDist_eq_sInf_convexHull`,
  `ProbabilityTheory.le_add_mul_of_mem_talagrandEnlargement_convex`.
* `ProbabilityTheory.talagrand_convexDist_concentration`: Talagrand's convex-distance
  concentration inequality on finite products of standard Borel probability spaces.
* `ProbabilityTheory.talagrand_convexDist_measureReal_compl_le`,
  `ProbabilityTheory.talagrand_convexDist_measureReal_compl_le_two_mul`,
  `ProbabilityTheory.talagrand_convex_lipschitz_upper_tail`,
  `ProbabilityTheory.talagrand_convex_lipschitz_upper_tail_le`,
  `ProbabilityTheory.talagrand_convex_lipschitz_lower_tail`,
  `ProbabilityTheory.talagrand_convex_lipschitz_lower_tail_lt`,
  `ProbabilityTheory.talagrand_convex_lipschitz_median_two_sided`,
  `ProbabilityTheory.talagrand_convex_lipschitz_unitCube_median`: enlargement and convex-Lipschitz
  concentration bounds.
* `ProbabilityTheory.talagrandConvexDist_of_subsingleton`,
  `ProbabilityTheory.measurable_talagrandConvexDist_of_subsingleton`,
  `ProbabilityTheory.talagrand_exp_moment_of_subsingleton`,
  `ProbabilityTheory.talagrand_convexDist_concentration_of_subsingleton`,
  `ProbabilityTheory.talagrandConvexDist_univ_pi`,
  `ProbabilityTheory.measurable_talagrandConvexDist_univ_pi`,
  `ProbabilityTheory.talagrand_exp_moment_univ_pi`,
  `ProbabilityTheory.talagrand_convexDist_concentration_univ_pi`,
  `ProbabilityTheory.talagrandConvexDist_finTwo_bool_witness`,
  `ProbabilityTheory.mem_talagrandEnlargement_finTwo_bool_witness`,
  `ProbabilityTheory.not_mem_talagrandEnlargement_finTwo_bool_witness`: base cases in Lean with
  standard axioms,
  measurability, and nontrivial `Fin 2 → Bool` witnesses.
* Re-exported from `PaperLib.Probability.Concentration.TalagrandSharpness`:
  `ProbabilityTheory.boolHalfCube`, `ProbabilityTheory.uniformBoolProdMeasure`,
  `ProbabilityTheory.realHalfCubeDist`, `ProbabilityTheory.hammingDist_violates_talagrand_of_le`,
  `ProbabilityTheory.nonconvex_lipschitz_properties_realHalfCubeDist`,
  `ProbabilityTheory.nonconvex_lipschitz_violates_talagrand_of_le`,
  `ProbabilityTheory.exists_hammingDist_violates_talagrand`,
  `ProbabilityTheory.exists_nonconvex_lipschitz_violates_talagrand`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Proof (under standard Lean axioms) of Talagrand's Convex-Distance Concentration Inequality
-/

section TalagrandInductionProof

private lemma exp_sub_sq_add_exp_neg_le_two {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    Real.exp (s - s ^ 2) + Real.exp (-s) ≤ 2 := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (u - u ^ 2) + Real.exp (-u)
  have hderiv : ∀ u : ℝ, HasDerivAt g ((1 - 2 * u) * Real.exp (u - u ^ 2) - Real.exp (-u)) u := by
    intro u
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by
      have hmul := (hasDerivAt_id u).mul (hasDerivAt_id u)
      have hfun : (id * id : ℝ → ℝ) = fun x : ℝ ↦ x ^ 2 := funext fun x ↦ by simp [sq]
      have hval : (1 : ℝ) * id u + id u * 1 = 2 * u := by simp [two_mul]
      rwa [hfun, hval] at hmul
    have h1 : HasDerivAt (fun x : ℝ ↦ x - x ^ 2) (1 - 2 * u) u := (hasDerivAt_id u).sub hsq
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (x - x ^ 2))
        (Real.exp (u - u ^ 2) * (1 - 2 * u)) u := (Real.hasDerivAt_exp _).comp u h1
    have h3 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-u) * (-1)) u :=
      (Real.hasDerivAt_exp _).comp u (hasDerivAt_neg u)
    convert h2.add h3 using 1; ring
  have hanti : AntitoneOn g (Set.Icc (0 : ℝ) (1 / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun u _ ↦ (hderiv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hderiv u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    rw [(hderiv u).deriv]
    have hle1 : 1 - 2 * u ≤ Real.exp (-2 * u) := by linarith [Real.add_one_le_exp (-2 * u)]
    have hmul : (1 - 2 * u) * Real.exp (u - u ^ 2) ≤ Real.exp (-2 * u) * Real.exp (u - u ^ 2) :=
      mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le
    have hexp : Real.exp (-2 * u) * Real.exp (u - u ^ 2) ≤ Real.exp (-u) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])
    linarith
  have hle : g s ≤ g 0 := hanti (Set.left_mem_Icc.mpr (by norm_num)) ⟨hs0, hs1⟩ hs0
  dsimp only [g] at hle
  norm_num at hle
  exact hle

private lemma exists_mem_Icc_exp_mul_rpow_le_two_sub {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1, Real.exp ((1 - θ) ^ 2 / 4) * r ^ (-θ) ≤ 2 - r := by
  set s : ℝ := -Real.log r
  have hs0 : 0 ≤ s := neg_nonneg.mpr (Real.log_nonpos hr0.le hr1)
  have hexp_neg_s : Real.exp (-s) = r := by simp [s, Real.exp_log hr0]
  by_cases hs : s ≤ 1 / 2
  · refine ⟨1 - 2 * s, ⟨by linarith, by linarith⟩, ?_⟩
    rw [Real.rpow_def_of_pos hr0, ← Real.exp_add]
    have harg : (1 - (1 - 2 * s)) ^ 2 / 4 + Real.log r * -(1 - 2 * s) = s - s ^ 2 := by
      have : Real.log r = -s := by simp [s]
      rw [this]; ring
    rw [harg]
    linarith [exp_sub_sq_add_exp_neg_le_two hs0 hs]
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    have hhalf := exp_sub_sq_add_exp_neg_le_two (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl
    have hmono : Real.exp (-s) ≤ Real.exp (-(1 / 2 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    simp only [sub_zero, one_pow, neg_zero, Real.rpow_zero, mul_one]
    have hquarter : (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
    rw [hquarter] at hhalf
    linarith

private lemma integral_rpow_mul_rpow_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    {f g : Ω → ℝ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hf : Integrable f ν) (hg : Integrable g ν)
    (hfg : Integrable (fun x ↦ f x ^ θ * g x ^ (1 - θ)) ν)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hA_pos : 0 < ∫ x, f x ∂ν) (hB_pos : 0 < ∫ x, g x ∂ν) :
    ∫ x, f x ^ θ * g x ^ (1 - θ) ∂ν ≤ (∫ x, f x ∂ν) ^ θ * (∫ x, g x ∂ν) ^ (1 - θ) := by
  set A : ℝ := ∫ x, f x ∂ν
  set B : ℝ := ∫ x, g x ∂ν
  have hAB_pos : 0 < A ^ θ * B ^ (1 - θ) :=
    mul_pos (Real.rpow_pos_of_pos hA_pos θ) (Real.rpow_pos_of_pos hB_pos (1 - θ))
  have hpt : ∀ x, f x ^ θ * g x ^ (1 - θ) ≤
      A ^ θ * B ^ (1 - θ) * (θ * (f x / A) + (1 - θ) * (g x / B)) := fun x ↦ by
    have hyoung := Real.geom_mean_le_arith_mean2_weighted hθ0 (sub_nonneg.mpr hθ1)
      (div_nonneg (hf_nn x) hA_pos.le) (div_nonneg (hg_nn x) hB_pos.le) (by ring)
    rw [Real.div_rpow (hf_nn x) hA_pos.le, Real.div_rpow (hg_nn x) hB_pos.le] at hyoung
    have hmul := mul_le_mul_of_nonneg_left hyoung hAB_pos.le
    refine le_trans (le_of_eq ?_) hmul
    field_simp [(Real.rpow_pos_of_pos hA_pos θ).ne', (Real.rpow_pos_of_pos hB_pos (1 - θ)).ne']
  have hrhs_int : Integrable
      (fun x ↦ A ^ θ * B ^ (1 - θ) * (θ * (f x / A) + (1 - θ) * (g x / B))) ν :=
    (((hf.div_const A).const_mul θ).add ((hg.div_const B).const_mul (1 - θ))).const_mul _
  refine (integral_mono hfg hrhs_int hpt).trans_eq ?_
  rw [integral_const_mul, integral_add ((hf.div_const A).const_mul θ)
    ((hg.div_const B).const_mul (1 - θ)), integral_const_mul, integral_const_mul,
    integral_div, integral_div, div_self hA_pos.ne', div_self hB_pos.ne']
  ring

private lemma mul_measureReal_compl_enlargement_le_of_exp_moment
    {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {A : Set (∀ i, α i)} (hA_ne : A.Nonempty)
    (hint : Integrable (fun x ↦ Real.exp ((talagrandConvexDist x A).toReal ^ 2 / 4))
      (Measure.pi μ))
    (hmoment : (Measure.pi μ).real A *
      ∫ x, Real.exp ((talagrandConvexDist x A).toReal ^ 2 / 4) ∂(Measure.pi μ) ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real A * (Measure.pi μ).real (talagrandEnlargement A t)ᶜ ≤
      Real.exp (-(t ^ 2) / 4) := by
  have hsub : (talagrandEnlargement A t)ᶜ ⊆
      {x | Real.exp (t ^ 2 / 4) ≤ Real.exp ((talagrandConvexDist x A).toReal ^ 2 / 4)} := by
    intro x hx
    have ht_lt : t < (talagrandConvexDist x A).toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal ht (talagrandConvexDist_ne_top hA_ne)).mp
        (lt_of_not_ge (by rwa [Set.mem_compl_iff, mem_talagrandEnlargement_iff] at hx))
    exact Real.exp_le_exp.mpr (by linarith [pow_le_pow_left₀ ht ht_lt.le 2])
  have hmarkov : Real.exp (t ^ 2 / 4) * (Measure.pi μ).real (talagrandEnlargement A t)ᶜ ≤
      ∫ x, Real.exp ((talagrandConvexDist x A).toReal ^ 2 / 4) ∂(Measure.pi μ) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
      (mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hint _)
  have hprod : Real.exp (t ^ 2 / 4) *
      ((Measure.pi μ).real A * (Measure.pi μ).real (talagrandEnlargement A t)ᶜ) ≤ 1 := by
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hmarkov measureReal_nonneg).trans hmoment
  simpa [one_div, ← Real.exp_neg, neg_div] using (le_div_iff₀' (Real.exp_pos _)).mpr hprod

private lemma measurable_talagrandConvexDist_of_isCompact
    {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)]
    [∀ i, TopologicalSpace (α i)] [∀ i, T2Space (α i)] [OpensMeasurableSpace (∀ i, α i)]
    {K : Set (∀ i, α i)} (hK : IsCompact K) :
    Measurable (fun x ↦ talagrandConvexDist x K) := by
  classical
  let E : Finset ι → Set (∀ i, α i) := fun S ↦ {x | ∃ y ∈ K, ∀ i, i ∉ S → x i = y i}
  have hE_closed : ∀ S : Finset ι, IsClosed (E S) := fun S ↦ by
    let proj : (∀ i, α i) → (∀ i : {i : ι // i ∉ S}, α i.val) := fun x i ↦ x i.val
    have hcont : Continuous proj := continuous_pi fun i ↦ continuous_apply i.val
    have hEq : E S = proj ⁻¹' (proj '' K) := by
      ext x
      simp only [E, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image, funext_iff, Subtype.forall]
      exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, fun i hi ↦ (h i hi).symm⟩,
        fun ⟨y, hy, h⟩ ↦ ⟨y, hy, fun i hi ↦ (h i hi).symm⟩⟩
    rw [hEq]
    exact (hK.image hcont).isClosed.preimage hcont
  let Φ : (∀ i, α i) → Finset (Finset ι) := fun x ↦ Finset.univ.filter fun S ↦ x ∈ E S
  let ψ : Finset (Finset ι) → ℝ≥0∞ := fun F ↦
    ⨆ w : {w : ι → ℝ≥0 // ∑ i, w i ^ 2 ≤ 1},
      sInf ((fun S : Finset ι ↦ ∑ i ∈ S, (w.val i : ℝ≥0∞)) '' (F : Set (Finset ι)))
  have hfactor : ∀ x, talagrandConvexDist x K = ψ (Φ x) := fun x ↦ by
    rw [talagrandConvexDist_def]
    refine iSup_congr fun w ↦ le_antisymm (le_sInf ?_) (le_sInf ?_)
    · rintro _ ⟨S, hS, rfl⟩
      have hxS : x ∈ E S := (Finset.mem_filter.mp hS).2
      obtain ⟨y, hyK, hy_eq⟩ := hxS
      refine (sInf_le (Set.mem_image_of_mem _ hyK)).trans ?_
      dsimp only
      rw [show (∑ i ∈ S, (w.val i : ℝ≥0∞)) = ∑ i : ι, if i ∈ S then (w.val i : ℝ≥0∞) else 0 by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : i ∈ S
      · by_cases hxy : x i = y i <;> simp [hi, hxy]
      · simp [hi, hy_eq i hi]
    · rintro _ ⟨y, hyK, rfl⟩
      let S : Finset ι := Finset.univ.filter fun i ↦ x i ≠ y i
      have hS_mem : S ∈ (Φ x : Set (Finset ι)) := Finset.mem_coe.mpr <|
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y, hyK, fun i hi ↦ by simpa [S] using hi⟩⟩
      refine (sInf_le (Set.mem_image_of_mem _ hS_mem)).trans_eq ?_
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hxy : x i = y i <;> simp [hxy]
  intro U _
  have hpre : (fun x ↦ talagrandConvexDist x K) ⁻¹' U =
      ⋃ F ∈ (Finset.univ.filter fun F : Finset (Finset ι) ↦ ψ F ∈ U),
        ((⋂ S ∈ F, E S) ∩ (⋂ S ∈ Fᶜ, (E S)ᶜ)) := by
    ext x
    simp only [Set.mem_preimage, hfactor x, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_compl, Set.mem_compl_iff]
    constructor
    · intro hxU
      refine ⟨Φ x, hxU, fun S hS ↦ (Finset.mem_filter.mp hS).2, fun S hS ↦ ?_⟩
      simpa [Φ] using hS
    · rintro ⟨F, hFU, h1, h2⟩
      have hEq : Φ x = F := by
        ext S; simp only [Φ, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hxS ↦ by by_contra hSF; exact h2 S hSF hxS, h1 S⟩
      rwa [hEq]
  rw [hpre]
  refine MeasurableSet.biUnion (Finset.countable_toSet _) fun F _ ↦ MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.biInter (Finset.countable_toSet _) fun S _ ↦ (hE_closed S).measurableSet
  · exact MeasurableSet.biInter (Finset.countable_toSet _) fun S _ ↦
      (hE_closed S).measurableSet.compl

private lemma exp_talagrandConvexDist_le_exp_card_div_four
    {ι : Type*} [Fintype ι] {α : ι → Type*} {K : Set (∀ i, α i)} (hK_ne : K.Nonempty)
    (x : ∀ i, α i) :
    Real.exp ((talagrandConvexDist x K).toReal ^ 2 / 4) ≤
      Real.exp ((Fintype.card ι : ℝ) / 4) := by
  classical
  rcases hK_ne with ⟨y, hy⟩
  have hle : (talagrandConvexDist x K).toReal ≤ Real.sqrt (hammingDist x y : ℝ) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (talagrandConvexDist_le_sqrt_hammingDist (x := x) hy)
    rwa [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h1
  have hsq : (talagrandConvexDist x K).toReal ^ 2 ≤ (Fintype.card ι : ℝ) := by
    have h1 := pow_le_pow_left₀ ENNReal.toReal_nonneg hle 2
    rw [Real.sq_sqrt (Nat.cast_nonneg _)] at h1
    have hham : hammingDist x y ≤ Fintype.card ι := by
      rw [hammingDist]; exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ
    exact h1.trans (by exact_mod_cast hham)
  exact Real.exp_le_exp.mpr (by linarith)

private lemma integrable_exp_talagrandConvexDist_of_isCompact
    {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)]
    [∀ i, TopologicalSpace (α i)] [∀ i, T2Space (α i)] [OpensMeasurableSpace (∀ i, α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {K : Set (∀ i, α i)} (hK : IsCompact K) (hK_ne : K.Nonempty) :
    Integrable (fun x ↦ Real.exp ((talagrandConvexDist x K).toReal ^ 2 / 4)) (Measure.pi μ) := by
  have hmeas : Measurable (fun x ↦ Real.exp ((talagrandConvexDist x K).toReal ^ 2 / 4)) :=
    Real.continuous_exp.measurable.comp
      (((measurable_talagrandConvexDist_of_isCompact hK).ennreal_toReal.pow_const 2).div_const 4)
  exact Integrable.of_bound hmeas.aestronglyMeasurable (Real.exp ((Fintype.card ι : ℝ) / 4))
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact exp_talagrandConvexDist_le_exp_card_div_four hK_ne x)

private lemma exists_insertNth_mem_convexHull_proj {n : ℕ} {α : Fin (n + 1) → Type*}
    {K : Set (∀ i, α i)} (y : α 0) (x' : ∀ j : Fin n, α ((0 : Fin (n + 1)).succAbove j))
    {w : Fin n → ℝ}
    (hw : w ∈ convexHull ℝ
      (talagrandDisagreementVec x' '' {z' | ∃ z₀ : α 0, Fin.insertNth 0 z₀ z' ∈ K})) :
    ∃ c ∈ Set.Icc (0 : ℝ) 1,
      Fin.insertNth (0 : Fin (n + 1)) c w ∈
        convexHull ℝ (talagrandDisagreementVec (Fin.insertNth 0 y x') '' K) := by
  let S : Set (Fin n → ℝ) := {u | ∃ c ∈ Set.Icc (0 : ℝ) 1,
    Fin.insertNth (0 : Fin (n + 1)) c u ∈
      convexHull ℝ (talagrandDisagreementVec (Fin.insertNth 0 y x') '' K)}
  have hsub : talagrandDisagreementVec x' ''
      {z' | ∃ z₀ : α 0, Fin.insertNth 0 z₀ z' ∈ K} ⊆ S := by
    rintro _ ⟨z', ⟨z₀, hzK⟩, rfl⟩
    refine ⟨talagrandDisagreementVec (Fin.insertNth 0 y x') (Fin.insertNth 0 z₀ z') 0,
      ⟨talagrandDisagreementVec_nonneg _ _ 0, talagrandDisagreementVec_le_one _ _ 0⟩, ?_⟩
    refine subset_convexHull ℝ _ ⟨Fin.insertNth 0 z₀ z', hzK, ?_⟩
    ext i
    refine Fin.succAboveCases (0 : Fin (n + 1)) ?_ ?_ i
    · simp
    · intro j
      rw [Fin.insertNth_apply_succAbove]
      have h1 : Fin.insertNth (0 : Fin (n + 1)) y x' ((0 : Fin (n + 1)).succAbove j) = x' j :=
        Fin.insertNth_apply_succAbove 0 y x' j
      have h2 : Fin.insertNth (0 : Fin (n + 1)) z₀ z' ((0 : Fin (n + 1)).succAbove j) = z' j :=
        Fin.insertNth_apply_succAbove 0 z₀ z' j
      by_cases h : x' j = z' j
      · rw [talagrandDisagreementVec_apply_of_eq (by rw [h1, h2, h]),
          talagrandDisagreementVec_apply_of_eq h]
      · rw [talagrandDisagreementVec_apply_of_ne (by rw [h1, h2]; exact h),
          talagrandDisagreementVec_apply_of_ne h]
  have hconv : Convex ℝ S := by
    rintro u₁ ⟨c₁, hc₁, hu₁⟩ u₂ ⟨c₂, hc₂, hu₂⟩ a b ha hb hab
    refine ⟨a * c₁ + b * c₂,
      ⟨add_nonneg (mul_nonneg ha hc₁.1) (mul_nonneg hb hc₂.1), by nlinarith [hc₁.2, hc₂.2]⟩, ?_⟩
    have hEq : Fin.insertNth (0 : Fin (n + 1)) (a * c₁ + b * c₂) (a • u₁ + b • u₂) =
        a • Fin.insertNth (0 : Fin (n + 1)) c₁ u₁ +
          b • Fin.insertNth (0 : Fin (n + 1)) c₂ u₂ := by
      ext i; refine Fin.succAboveCases (0 : Fin (n + 1)) ?_ ?_ i <;> simp
    rw [hEq]
    exact convex_convexHull ℝ _ hu₁ hu₂ ha hb hab
  exact convexHull_min hsub hconv hw

private lemma insertNth_zero_mem_convexHull_slice {n : ℕ} {α : Fin (n + 1) → Type*}
    {K : Set (∀ i, α i)} (y : α 0) (x' : ∀ j : Fin n, α ((0 : Fin (n + 1)).succAbove j))
    {v : Fin n → ℝ}
    (hv : v ∈ convexHull ℝ
      (talagrandDisagreementVec x' '' {z' | Fin.insertNth 0 y z' ∈ K})) :
    Fin.insertNth (0 : Fin (n + 1)) (0 : ℝ) v ∈
      convexHull ℝ (talagrandDisagreementVec (Fin.insertNth 0 y x') '' K) := by
  let S : Set (Fin n → ℝ) := {u |
    Fin.insertNth (0 : Fin (n + 1)) (0 : ℝ) u ∈
      convexHull ℝ (talagrandDisagreementVec (Fin.insertNth 0 y x') '' K)}
  have hsub : talagrandDisagreementVec x' '' {z' | Fin.insertNth 0 y z' ∈ K} ⊆ S := by
    rintro _ ⟨z', hzK, rfl⟩
    refine subset_convexHull ℝ _ ⟨Fin.insertNth 0 y z', hzK, ?_⟩
    ext i
    refine Fin.succAboveCases (0 : Fin (n + 1)) ?_ ?_ i
    · simp
    · intro j
      rw [Fin.insertNth_apply_succAbove]
      have h1 : Fin.insertNth (0 : Fin (n + 1)) y x' ((0 : Fin (n + 1)).succAbove j) = x' j :=
        Fin.insertNth_apply_succAbove 0 y x' j
      have h2 : Fin.insertNth (0 : Fin (n + 1)) y z' ((0 : Fin (n + 1)).succAbove j) = z' j :=
        Fin.insertNth_apply_succAbove 0 y z' j
      by_cases h : x' j = z' j
      · rw [talagrandDisagreementVec_apply_of_eq (by rw [h1, h2, h]),
          talagrandDisagreementVec_apply_of_eq h]
      · rw [talagrandDisagreementVec_apply_of_ne (by rw [h1, h2]; exact h),
          talagrandDisagreementVec_apply_of_ne h]
  have hconv : Convex ℝ S := by
    rintro u₁ hu₁ u₂ hu₂ a b ha hb hab
    have hEq : Fin.insertNth (0 : Fin (n + 1)) (0 : ℝ) (a • u₁ + b • u₂) =
        a • Fin.insertNth (0 : Fin (n + 1)) (0 : ℝ) u₁ +
          b • Fin.insertNth (0 : Fin (n + 1)) (0 : ℝ) u₂ := by
      ext i; refine Fin.succAboveCases (0 : Fin (n + 1)) ?_ ?_ i <;> simp
    simp only [S, Set.mem_ofPred_eq]
    rw [hEq]
    exact convex_convexHull ℝ _ hu₁ hu₂ ha hb hab
  exact convexHull_min hsub hconv hv

private lemma talagrandConvexDist_sq_le_one_add_proj {n : ℕ} {α : Fin (n + 1) → Type*}
    {K : Set (∀ i, α i)} (y : α 0) (x' : ∀ j : Fin n, α ((0 : Fin (n + 1)).succAbove j))
    (hproj_ne : ({z' : ∀ j : Fin n, α ((0 : Fin (n + 1)).succAbove j) |
      ∃ z₀ : α 0, Fin.insertNth 0 z₀ z' ∈ K}).Nonempty) :
    (talagrandConvexDist (Fin.insertNth 0 y x') K).toReal ^ 2 ≤
      1 + (talagrandConvexDist x' {z' | ∃ z₀ : α 0, Fin.insertNth 0 z₀ z' ∈ K}).toReal ^ 2 := by
  set Kproj : Set (∀ j : Fin n, α ((0 : Fin (n + 1)).succAbove j)) :=
    {z' | ∃ z₀ : α 0, Fin.insertNth 0 z₀ z' ∈ K}
  obtain ⟨w, ⟨hwK, hw_eq⟩, _⟩ := exists_mem_convexHull_disagreementVec_norm_eq x' hproj_ne
  obtain ⟨c, hc, hcons⟩ := exists_insertNth_mem_convexHull_proj y x' hwK
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (talagrandConvexDist_le_of_mem_convexHull hcons)
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hle
  have hsq : (talagrandConvexDist (Fin.insertNth 0 y x') K).toReal ^ 2 ≤
      ∑ i, Fin.insertNth (0 : Fin (n + 1)) c w i ^ 2 := by
    have h1 := pow_le_pow_left₀ ENNReal.toReal_nonneg hle 2
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
  have hw_sq : ∑ j, w j ^ 2 = (talagrandConvexDist x' Kproj).toReal ^ 2 := by
    have := congrArg ENNReal.toReal hw_eq
    rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at this
    rw [← this, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rw [Fin.sum_univ_succAbove _ 0] at hsq
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hsq
  nlinarith [hc.1, hc.2]

private lemma talagrandConvexDist_sq_le_convex_comb {n : ℕ} {α : Fin (n + 1) → Type*}
    {K : Set (∀ i, α i)} (y : α 0) (x' : ∀ j : Fin n, α ((0 : Fin (n + 1)).succAbove j))
    (hslice_ne : ({z' : ∀ j : Fin n, α ((0 : Fin (n + 1)).succAbove j) |
      Fin.insertNth 0 y z' ∈ K}).Nonempty)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (talagrandConvexDist (Fin.insertNth 0 y x') K).toReal ^ 2 ≤
      (1 - θ) ^ 2 + θ * (talagrandConvexDist x' {z' | Fin.insertNth 0 y z' ∈ K}).toReal ^ 2 +
        (1 - θ) *
          (talagrandConvexDist x' {z' | ∃ z₀ : α 0, Fin.insertNth 0 z₀ z' ∈ K}).toReal ^ 2 := by
  set Ky : Set (∀ j : Fin n, α ((0 : Fin (n + 1)).succAbove j)) :=
    {z' | Fin.insertNth 0 y z' ∈ K}
  set Kproj : Set (∀ j : Fin n, α ((0 : Fin (n + 1)).succAbove j)) :=
    {z' | ∃ z₀ : α 0, Fin.insertNth 0 z₀ z' ∈ K}
  have hproj_ne : Kproj.Nonempty := hslice_ne.imp fun z' hz' ↦ ⟨y, hz'⟩
  obtain ⟨v, ⟨hvK, hv_eq⟩, _⟩ := exists_mem_convexHull_disagreementVec_norm_eq x' hslice_ne
  obtain ⟨w, ⟨hwK, hw_eq⟩, _⟩ := exists_mem_convexHull_disagreementVec_norm_eq x' hproj_ne
  have hv_cons := insertNth_zero_mem_convexHull_slice y x' hvK
  obtain ⟨c, hc, hw_cons⟩ := exists_insertNth_mem_convexHull_proj y x' hwK
  let z : Fin (n + 1) → ℝ :=
    θ • Fin.insertNth (0 : Fin (n + 1)) (0 : ℝ) v +
      (1 - θ) • Fin.insertNth (0 : Fin (n + 1)) c w
  have hz_mem : z ∈ convexHull ℝ (talagrandDisagreementVec (Fin.insertNth 0 y x') '' K) :=
    convex_convexHull ℝ _ hv_cons hw_cons hθ0 (sub_nonneg.mpr hθ1) (by ring)
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (talagrandConvexDist_le_of_mem_convexHull hz_mem)
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hle
  have hsq : (talagrandConvexDist (Fin.insertNth 0 y x') K).toReal ^ 2 ≤ ∑ i, z i ^ 2 := by
    have h1 := pow_le_pow_left₀ ENNReal.toReal_nonneg hle 2
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
  have hv_sq : ∑ j, v j ^ 2 = (talagrandConvexDist x' Ky).toReal ^ 2 := by
    have := congrArg ENNReal.toReal hv_eq
    rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at this
    rw [← this, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hw_sq : ∑ j, w j ^ 2 = (talagrandConvexDist x' Kproj).toReal ^ 2 := by
    have := congrArg ENNReal.toReal hw_eq
    rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at this
    rw [← this, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hsum_le : ∑ i, z i ^ 2 ≤ (1 - θ) ^ 2 + θ * (∑ j, v j ^ 2) + (1 - θ) * (∑ j, w j ^ 2) := by
    rw [Fin.sum_univ_succAbove _ 0]
    have h0 : z 0 ^ 2 ≤ (1 - θ) ^ 2 := by
      simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.insertNth_apply_same, mul_zero,
        zero_add]
      have hc_sq : c ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2]
      rw [mul_pow]
      nlinarith [sq_nonneg (1 - θ), hc_sq]
    have hrest : ∑ j : Fin n, z ((0 : Fin (n + 1)).succAbove j) ^ 2 ≤
        θ * (∑ j, v j ^ 2) + (1 - θ) * (∑ j, w j ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.insertNth_apply_succAbove]
      nlinarith [sq_nonneg (v j - w j), mul_nonneg hθ0 (sub_nonneg.mpr hθ1)]
    linarith
  rw [hv_sq, hw_sq] at hsum_le
  exact hsq.trans hsum_le

private lemma talagrand_exp_moment_isCompact_fin :
    ∀ (n : ℕ) {α : Fin n → Type*}
      [∀ i, MeasurableSpace (α i)]
      [∀ i, TopologicalSpace (α i)] [∀ i, PolishSpace (α i)] [∀ i, BorelSpace (α i)]
      (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
      {K : Set (∀ i, α i)}, IsCompact K → K.Nonempty →
      (Measure.pi μ).real K *
        ∫ x, Real.exp ((talagrandConvexDist x K).toReal ^ 2 / 4) ∂(Measure.pi μ) ≤ 1 := by
  intro n
  induction n with
  | zero =>
    intro α _ _ _ _ μ _ K _ hK_ne
    obtain ⟨y₀, hy₀⟩ := hK_ne
    have hfun : (fun x : ∀ i : Fin 0, α i ↦
        Real.exp ((talagrandConvexDist x K).toReal ^ 2 / 4)) = fun _ ↦ (1 : ℝ) := by
      ext x
      have hx : x ∈ K := by rwa [show x = y₀ from funext fun i ↦ Fin.elim0 i]
      simp [hx]
    rw [hfun, integral_const, probReal_univ, smul_eq_mul, mul_one, mul_one]
    exact (measureReal_mono (Set.subset_univ K)).trans_eq probReal_univ
  | succ n ih =>
    intro α _ _ _ _ μ _ K hK hK_ne
    by_cases hK0 : (Measure.pi μ).real K = 0
    · rw [hK0, zero_mul]; exact zero_le_one
    have hK_pos : 0 < (Measure.pi μ).real K := lt_of_le_of_ne measureReal_nonneg (Ne.symm hK0)
    let e := MeasurableEquiv.piFinSuccAbove α 0
    have hmp := measurePreserving_piFinSuccAbove μ 0
    have he_symm : ∀ p : α 0 × (∀ j : Fin n, α ((0 : Fin (n + 1)).succAbove j)),
        e.symm p = Fin.insertNth 0 p.1 p.2 := fun _ ↦ rfl
    have he_cont : Continuous e := by
      have hEq : (e : (∀ i, α i) → α 0 × (∀ j : Fin n, α ((0 : Fin (n + 1)).succAbove j))) =
          fun x ↦ (x 0, fun j ↦ x ((0 : Fin (n + 1)).succAbove j)) :=
        funext fun _ ↦ Prod.ext rfl (funext fun _ ↦ rfl)
      rw [hEq]
      exact Continuous.prodMk (continuous_apply 0) (continuous_pi fun j ↦ continuous_apply _)
    set K' : Set (α 0 × (∀ j : Fin n, α ((0 : Fin (n + 1)).succAbove j))) := e '' K
    have hK'_compact : IsCompact K' := hK.image he_cont
    have hK'_closed : IsClosed K' := hK'_compact.isClosed
    have hK'_meas : MeasurableSet K' := hK'_closed.measurableSet
    have hK'_pre : e.symm ⁻¹' K = K' := (e.toEquiv.image_eq_preimage_symm K).symm
    have hK'_iff : ∀ y x', (y, x') ∈ K' ↔ Fin.insertNth 0 y x' ∈ K := fun y x' ↦ by
      rw [← hK'_pre, Set.mem_preimage, he_symm]
    have hK'_real : ((μ 0).prod (Measure.pi fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j))).real
        K' = (Measure.pi μ).real K := by
      rw [Measure.real, Measure.real, ← hK'_pre,
        hmp.symm.measure_preimage hK.isClosed.measurableSet.nullMeasurableSet]
    set Kproj : Set (∀ j : Fin n, α ((0 : Fin (n + 1)).succAbove j)) := Prod.snd '' K'
    have hKproj_eq : Kproj =
        {z' : ∀ j : Fin n, α ((0 : Fin (n + 1)).succAbove j) |
          ∃ z₀ : α 0, Fin.insertNth 0 z₀ z' ∈ K} := by
      ext z'; simp only [Kproj, Set.mem_image, Prod.exists, Set.mem_ofPred_eq]
      exact ⟨fun ⟨y, x', hmem, hEq⟩ ↦ ⟨y, hEq ▸ (hK'_iff y x').mp hmem⟩,
        fun ⟨y, hmem⟩ ↦ ⟨y, z', (hK'_iff y z').mpr hmem, rfl⟩⟩
    have hKproj_compact : IsCompact Kproj := hK'_compact.image continuous_snd
    set q : ℝ := (Measure.pi fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j)).real Kproj
    have hK_le_q : (Measure.pi μ).real K ≤ q := by
      rw [← hK'_real]
      have hsub : K' ⊆ Set.univ ×ˢ Kproj := fun p hp ↦ ⟨Set.mem_univ _, ⟨p, hp, rfl⟩⟩
      refine (measureReal_mono hsub).trans_eq ?_
      rw [Measure.real, Measure.prod_prod, measure_univ, one_mul]; rfl
    have hq_pos : 0 < q := lt_of_lt_of_le hK_pos hK_le_q
    have hKproj_ne : Kproj.Nonempty := by
      by_contra h
      simp only [q, Set.not_nonempty_iff_eq_empty.mp h, measureReal_empty] at hq_pos
      exact lt_irrefl 0 hq_pos
    let Ky : α 0 → Set (∀ j : Fin n, α ((0 : Fin (n + 1)).succAbove j)) :=
      fun y ↦ Prod.mk y ⁻¹' K'
    have hKy_eq : ∀ y, Ky y =
        {z' : ∀ j : Fin n, α ((0 : Fin (n + 1)).succAbove j) | Fin.insertNth 0 y z' ∈ K} :=
      fun y ↦ by ext z'; exact hK'_iff y z'
    have hKy_sub : ∀ y, Ky y ⊆ Kproj := fun y x' hx' ↦ ⟨(y, x'), hx', rfl⟩
    have hKy_compact : ∀ y, IsCompact (Ky y) := fun y ↦
      hKproj_compact.of_isClosed_subset
        (hK'_closed.preimage (continuous_const.prodMk continuous_id)) (hKy_sub y)
    let F : (∀ i : Fin (n + 1), α i) → ℝ :=
      fun x ↦ Real.exp ((talagrandConvexDist x K).toReal ^ 2 / 4)
    have hF_int : Integrable F (Measure.pi μ) :=
      integrable_exp_talagrandConvexDist_of_isCompact μ hK hK_ne
    have hFe_int : Integrable
        (fun p : α 0 × (∀ j : Fin n, α ((0 : Fin (n + 1)).succAbove j)) ↦ F (e.symm p))
        ((μ 0).prod (Measure.pi fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j))) :=
      (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF_int
    have hproj_int : Integrable
        (fun x' ↦ Real.exp ((talagrandConvexDist x' Kproj).toReal ^ 2 / 4))
        (Measure.pi fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j)) :=
      integrable_exp_talagrandConvexDist_of_isCompact
        (fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j)) hKproj_compact hKproj_ne
    have hproj_ih : ∫ x', Real.exp ((talagrandConvexDist x' Kproj).toReal ^ 2 / 4)
        ∂(Measure.pi fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j)) ≤ 1 / q :=
      (le_div_iff₀' hq_pos).mpr
        (ih (fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j)) hKproj_compact hKproj_ne)
    have hfiber : ∀ y : α 0,
        ∫ x', F (e.symm (y, x'))
          ∂(Measure.pi fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j)) ≤
          (1 / q) * (2 -
            (Measure.pi fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j)).real (Ky y) / q) := by
      intro y
      have hFy_int : Integrable (fun x' ↦ F (e.symm (y, x')))
          (Measure.pi fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j)) := by
        have hF_meas : Measurable F := Real.continuous_exp.measurable.comp <|
          ((measurable_talagrandConvexDist_of_isCompact hK).ennreal_toReal.pow_const 2).div_const 4
        exact Integrable.of_bound
          ((hF_meas.comp e.symm.measurable).comp measurable_prodMk_left).aestronglyMeasurable
          (Real.exp (((n + 1 : ℕ) : ℝ) / 4))
          (Filter.Eventually.of_forall fun x' ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            simpa [F] using exp_talagrandConvexDist_le_exp_card_div_four hK_ne (e.symm (y, x')))
      set py : ℝ := (Measure.pi fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j)).real (Ky y)
      by_cases hpy0 : py = 0
      · rw [hpy0, zero_div, sub_zero]
        have hpt : ∀ x', F (e.symm (y, x')) ≤
            Real.exp (1 / 4) * Real.exp ((talagrandConvexDist x' Kproj).toReal ^ 2 / 4) :=
          fun x' ↦ by
            rw [he_symm, ← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have hsq := talagrandConvexDist_sq_le_one_add_proj y x' (hKproj_eq ▸ hKproj_ne)
            rw [← hKproj_eq] at hsq
            linarith
        have h1 : ∫ x', F (e.symm (y, x'))
            ∂(Measure.pi fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j)) ≤
            Real.exp (1 / 4) *
              ∫ x', Real.exp ((talagrandConvexDist x' Kproj).toReal ^ 2 / 4)
                ∂(Measure.pi fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j)) := by
          rw [← integral_const_mul]
          exact integral_mono hFy_int (hproj_int.const_mul _) hpt
        have hexp_le_two : Real.exp (1 / 4) ≤ 2 := by
          have hhalf := exp_sub_sq_add_exp_neg_le_two (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl
          have hquarter : (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
          rw [hquarter] at hhalf
          linarith [Real.exp_pos (-(1 / 2 : ℝ))]
        calc ∫ x', F (e.symm (y, x'))
              ∂(Measure.pi fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j))
            ≤ Real.exp (1 / 4) * (1 / q) :=
              h1.trans (mul_le_mul_of_nonneg_left hproj_ih (Real.exp_pos _).le)
          _ ≤ (1 / q) * 2 := by nlinarith [div_pos zero_lt_one hq_pos]
      · have hpy_pos : 0 < py := lt_of_le_of_ne measureReal_nonneg (Ne.symm hpy0)
        have hpy_le_q : py ≤ q := measureReal_mono (hKy_sub y)
        have hKy_ne : (Ky y).Nonempty := by
          by_contra h
          simp only [py, Set.not_nonempty_iff_eq_empty.mp h, measureReal_empty] at hpy_pos
          exact lt_irrefl 0 hpy_pos
        set r : ℝ := py / q
        have hr0 : 0 < r := div_pos hpy_pos hq_pos
        have hr1 : r ≤ 1 := (div_le_one hq_pos).mpr hpy_le_q
        obtain ⟨θ, ⟨hθ0, hθ1⟩, hθ_bound⟩ := exists_mem_Icc_exp_mul_rpow_le_two_sub hr0 hr1
        let f : (∀ j : Fin n, α ((0 : Fin (n + 1)).succAbove j)) → ℝ :=
          fun x' ↦ Real.exp ((talagrandConvexDist x' (Ky y)).toReal ^ 2 / 4)
        let g : (∀ j : Fin n, α ((0 : Fin (n + 1)).succAbove j)) → ℝ :=
          fun x' ↦ Real.exp ((talagrandConvexDist x' Kproj).toReal ^ 2 / 4)
        have hf_int : Integrable f
            (Measure.pi fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j)) :=
          integrable_exp_talagrandConvexDist_of_isCompact
            (fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j)) (hKy_compact y) hKy_ne
        have hf_meas : Measurable f := Real.continuous_exp.measurable.comp
          (((measurable_talagrandConvexDist_of_isCompact (hKy_compact y)).ennreal_toReal.pow_const
            2).div_const 4)
        have hg_meas : Measurable g := Real.continuous_exp.measurable.comp
          (((measurable_talagrandConvexDist_of_isCompact hKproj_compact).ennreal_toReal.pow_const
            2).div_const 4)
        have hfg_int : Integrable (fun x' ↦ f x' ^ θ * g x' ^ (1 - θ))
            (Measure.pi fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j)) :=
          Integrable.of_bound
            ((hf_meas.pow_const θ).mul (hg_meas.pow_const (1 - θ))).aestronglyMeasurable
            (Real.exp ((n : ℝ) / 4) ^ θ * Real.exp ((n : ℝ) / 4) ^ (1 - θ))
            (Filter.Eventually.of_forall fun x' ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _)
                (Real.rpow_nonneg (Real.exp_pos _).le _))]
              refine mul_le_mul ?_ ?_ (Real.rpow_nonneg (Real.exp_pos _).le _)
                (Real.rpow_nonneg (Real.exp_pos _).le _)
              · exact Real.rpow_le_rpow (Real.exp_pos _).le
                  (by simpa [f] using exp_talagrandConvexDist_le_exp_card_div_four hKy_ne x') hθ0
              · exact Real.rpow_le_rpow (Real.exp_pos _).le
                  (by simpa [g] using exp_talagrandConvexDist_le_exp_card_div_four hKproj_ne x')
                  (sub_nonneg.mpr hθ1))
        have hpt : ∀ x', F (e.symm (y, x')) ≤
            Real.exp ((1 - θ) ^ 2 / 4) * (f x' ^ θ * g x' ^ (1 - θ)) := fun x' ↦ by
          rw [he_symm]
          dsimp only [F, f, g]
          rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hsq := talagrandConvexDist_sq_le_convex_comb y x' (hKy_eq y ▸ hKy_ne) hθ0 hθ1
          rw [← hKy_eq y, ← hKproj_eq] at hsq
          linarith
        have hA_pos : 0 < ∫ x', f x'
            ∂(Measure.pi fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j)) := by
          have h1 : (1 : ℝ) ≤ ∫ x', f x'
              ∂(Measure.pi fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j)) := by
            calc (1 : ℝ)
                = ∫ _x', (1 : ℝ)
                    ∂(Measure.pi fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j)) := by
                  rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
              _ ≤ _ := integral_mono (integrable_const (1 : ℝ)) hf_int
                  (fun _ ↦ Real.one_le_exp (by positivity))
          linarith
        have hB_pos : 0 < ∫ x', g x'
            ∂(Measure.pi fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j)) := by
          have h1 : (1 : ℝ) ≤ ∫ x', g x'
              ∂(Measure.pi fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j)) := by
            calc (1 : ℝ)
                = ∫ _x', (1 : ℝ)
                    ∂(Measure.pi fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j)) := by
                  rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
              _ ≤ _ := integral_mono (integrable_const (1 : ℝ)) hproj_int
                  (fun _ ↦ Real.one_le_exp (by positivity))
          linarith
        have hf_ih : ∫ x', f x'
            ∂(Measure.pi fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j)) ≤ 1 / py :=
          (le_div_iff₀' hpy_pos).mpr
            (ih (fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j)) (hKy_compact y) hKy_ne)
        have hholder := integral_rpow_mul_rpow_le
          (Measure.pi fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j)) hθ0 hθ1 hf_int hproj_int
          hfg_int (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le) hA_pos hB_pos
        have hrpow_prod : (1 / py) ^ θ * (1 / q) ^ (1 - θ) = (1 / q) * r ^ (-θ) := by
          rw [Real.rpow_def_of_pos (div_pos zero_lt_one hpy_pos),
            Real.rpow_def_of_pos (div_pos zero_lt_one hq_pos),
            Real.rpow_def_of_pos hr0, ← Real.exp_add,
            one_div, Real.log_inv, one_div, Real.log_inv]
          have hq_exp : q⁻¹ = Real.exp (-Real.log q) := by
            rw [Real.exp_neg, Real.exp_log hq_pos]
          rw [hq_exp, ← Real.exp_add]
          congr 1
          rw [Real.log_div hpy_pos.ne' hq_pos.ne']
          ring
        calc ∫ x', F (e.symm (y, x'))
              ∂(Measure.pi fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j))
            ≤ Real.exp ((1 - θ) ^ 2 / 4) *
                ∫ x', f x' ^ θ * g x' ^ (1 - θ)
                  ∂(Measure.pi fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j)) := by
              rw [← integral_const_mul]
              exact integral_mono hFy_int (hfg_int.const_mul _) hpt
          _ ≤ Real.exp ((1 - θ) ^ 2 / 4) *
                ((∫ x', f x' ∂(Measure.pi fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j))) ^ θ *
                  (∫ x', g x'
                    ∂(Measure.pi fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j))) ^ (1 - θ)) :=
              mul_le_mul_of_nonneg_left hholder (Real.exp_pos _).le
          _ ≤ Real.exp ((1 - θ) ^ 2 / 4) * ((1 / py) ^ θ * (1 / q) ^ (1 - θ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              exact mul_le_mul
                (Real.rpow_le_rpow hA_pos.le hf_ih hθ0)
                (Real.rpow_le_rpow hB_pos.le hproj_ih (sub_nonneg.mpr hθ1))
                (Real.rpow_nonneg hB_pos.le _)
                (Real.rpow_nonneg (div_pos zero_lt_one hpy_pos).le _)
          _ = (1 / q) * (Real.exp ((1 - θ) ^ 2 / 4) * r ^ (-θ)) := by rw [hrpow_prod]; ring
          _ ≤ (1 / q) * (2 - r) :=
              mul_le_mul_of_nonneg_left hθ_bound (div_pos zero_lt_one hq_pos).le
    have hpy_int : Integrable
        (fun y : α 0 ↦ (Measure.pi fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j)).real (Ky y))
        (μ 0) :=
      Measure.integrable_measure_prodMk_left hK'_meas (measure_ne_top _ _)
    have hpy_integral : ∫ y : α 0,
        (Measure.pi fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j)).real (Ky y) ∂(μ 0) =
        (Measure.pi μ).real K := by
      rw [← hK'_real]
      simp only [Measure.real, Ky]
      rw [integral_toReal (measurable_measure_prodMk_left hK'_meas).aemeasurable
        (Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _), Measure.prod_apply hK'_meas]
    have hrhs_int : Integrable
        (fun y : α 0 ↦ (1 / q) * (2 -
          (Measure.pi fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j)).real (Ky y) / q))
        (μ 0) :=
      ((integrable_const (2 : ℝ)).sub (hpy_int.div_const q)).const_mul (1 / q)
    have hint_le : ∫ x, F x ∂(Measure.pi μ) ≤ (1 / q) * (2 - (Measure.pi μ).real K / q) := by
      rw [← hmp.symm.integral_comp', integral_prod _ hFe_int]
      refine (integral_mono hFe_int.integral_prod_left hrhs_int hfiber).trans_eq ?_
      rw [integral_const_mul, integral_sub (integrable_const (2 : ℝ)) (hpy_int.div_const q),
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_div, hpy_integral]
    have hfinal := mul_le_mul_of_nonneg_left hint_le hK_pos.le
    refine hfinal.trans ?_
    have hsq : 0 ≤ (1 - (Measure.pi μ).real K / q) ^ 2 := sq_nonneg _
    have halg : (Measure.pi μ).real K * ((1 / q) * (2 - (Measure.pi μ).real K / q)) =
        1 - (1 - (Measure.pi μ).real K / q) ^ 2 := by
      field_simp [hq_pos.ne']; ring
    linarith

private lemma talagrandConvexDist_piCongrLeft
    {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι) {α : ι → Type*}
    (x : ∀ j : κ, α (e j)) (K : Set (∀ i, α i)) :
    talagrandConvexDist (Equiv.piCongrLeft α e x) K =
      talagrandConvexDist x (Equiv.piCongrLeft α e ⁻¹' K) := by
  let φ := Equiv.piCongrLeft α e
  have hsum_eq : ∀ (w : ι → ℝ≥0) (y' : ∀ j : κ, α (e j)),
      (∑ i : ι, Set.indicator {k | φ x k ≠ φ y' k} (fun k ↦ (w k : ℝ≥0∞)) i) =
        ∑ j : κ, Set.indicator {k | x k ≠ y' k} (fun k ↦ (w (e k) : ℝ≥0∞)) j := fun w y' ↦ by
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : x j = y' j <;> simp [φ, h]
  rw [talagrandConvexDist_def, talagrandConvexDist_def]
  refine le_antisymm (iSup_le fun w ↦ ?_) (iSup_le fun w' ↦ ?_)
  · let w' : {w' : κ → ℝ≥0 // ∑ j, w' j ^ 2 ≤ 1} :=
      ⟨fun j ↦ w.val (e j), (e.sum_comp (fun i ↦ w.val i ^ 2)).trans_le w.property⟩
    refine le_iSup_of_le w' (le_sInf ?_)
    rintro _ ⟨y', hy', rfl⟩
    have hφy' : φ y' ∈ K := hy'
    refine (sInf_le (Set.mem_image_of_mem _ hφy')).trans_eq (hsum_eq w.val y')
  · let w : {w : ι → ℝ≥0 // ∑ i, w i ^ 2 ≤ 1} :=
      ⟨fun i ↦ w'.val (e.symm i), (e.symm.sum_comp (fun j ↦ w'.val j ^ 2)).trans_le w'.property⟩
    refine le_iSup_of_le w (le_sInf ?_)
    rintro _ ⟨y, hy, rfl⟩
    have hy' : φ.symm y ∈ φ ⁻¹' K := by simpa [Set.mem_preimage] using hy
    refine (sInf_le (Set.mem_image_of_mem _ hy')).trans_eq ?_
    have h1 := hsum_eq w.val (φ.symm y)
    simp only [φ.apply_symm_apply, w, Equiv.symm_apply_apply] at h1
    exact h1.symm

private lemma talagrand_exp_moment_isCompact
    {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)]
    [∀ i, TopologicalSpace (α i)] [∀ i, PolishSpace (α i)] [∀ i, BorelSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {K : Set (∀ i, α i)} (hK : IsCompact K) (hK_ne : K.Nonempty) :
    (Measure.pi μ).real K *
      ∫ x, Real.exp ((talagrandConvexDist x K).toReal ^ 2 / 4) ∂(Measure.pi μ) ≤ 1 := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let φ := MeasurableEquiv.piCongrLeft α e
  have hmp := measurePreserving_piCongrLeft μ e
  have hφ_symm_cont : Continuous φ.symm := by
    have hEq : (φ.symm : (∀ i, α i) → (∀ j : Fin (Fintype.card ι), α (e j))) =
        fun y j ↦ y (e j) :=
      funext fun y ↦ funext fun j ↦ by
        simp [φ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_symm_apply]
    rw [hEq]
    exact continuous_pi fun j ↦ continuous_apply (e j)
  have hK_pre_compact : IsCompact (φ ⁻¹' K) := by
    rw [show φ ⁻¹' K = φ.symm '' K from (φ.symm.toEquiv.image_eq_preimage_symm K).symm]
    exact hK.image hφ_symm_cont
  have hK_pre_ne : (φ ⁻¹' K).Nonempty := by
    obtain ⟨y, hy⟩ := hK_ne
    exact ⟨φ.symm y, by simpa using hy⟩
  have hmeas_eq : (Measure.pi fun j ↦ μ (e j)).real (φ ⁻¹' K) = (Measure.pi μ).real K := by
    rw [Measure.real, Measure.real,
      hmp.measure_preimage hK.isClosed.measurableSet.nullMeasurableSet]
  have hint_eq : ∫ x, Real.exp ((talagrandConvexDist x K).toReal ^ 2 / 4) ∂(Measure.pi μ) =
      ∫ x', Real.exp ((talagrandConvexDist x' (φ ⁻¹' K)).toReal ^ 2 / 4)
        ∂(Measure.pi fun j ↦ μ (e j)) := by
    rw [← hmp.integral_comp']
    refine integral_congr_ae (Filter.Eventually.of_forall fun x' ↦ ?_)
    dsimp only [φ]
    rw [MeasurableEquiv.coe_piCongrLeft, talagrandConvexDist_piCongrLeft e x' K]
  rw [← hmeas_eq, hint_eq]
  exact talagrand_exp_moment_isCompact_fin (Fintype.card ι) (fun j ↦ μ (e j))
    hK_pre_compact hK_pre_ne

private lemma talagrand_convexDist_concentration_polish
    {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)]
    [∀ i, TopologicalSpace (α i)] [∀ i, PolishSpace (α i)] [∀ i, BorelSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {A : Set (∀ i, α i)} (hA : MeasurableSet A) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real A * (Measure.pi μ).real (talagrandEnlargement A t)ᶜ ≤
      Real.exp (-(t ^ 2) / 4) := by
  set P := Measure.pi μ
  set c : ℝ := P.real (talagrandEnlargement A t)ᶜ
  have hc_nn : 0 ≤ c := measureReal_nonneg
  have hcompact_bound : ∀ K ⊆ A, IsCompact K → P.real K * c ≤ Real.exp (-(t ^ 2) / 4) := by
    intro K hKA hK
    by_cases hK_ne : K.Nonempty
    · have hsub : (talagrandEnlargement A t)ᶜ ⊆ (talagrandEnlargement K t)ᶜ :=
        Set.compl_subset_compl.mpr (talagrandEnlargement_mono hKA le_rfl)
      have hc_le : c ≤ P.real (talagrandEnlargement K t)ᶜ := measureReal_mono hsub
      exact (mul_le_mul_of_nonneg_left hc_le measureReal_nonneg).trans
        (mul_measureReal_compl_enlargement_le_of_exp_moment μ hK_ne
          (integrable_exp_talagrandConvexDist_of_isCompact μ hK hK_ne)
          (talagrand_exp_moment_isCompact μ hK hK_ne) ht)
    · rw [Set.not_nonempty_iff_eq_empty.mp hK_ne]; simp [(Real.exp_pos _).le]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hε_pos : (0 : ℝ) < δ / (c + 1) := div_pos hδ (by linarith)
  obtain ⟨K, hKA, hK, hlt⟩ := hA.exists_isCompact_lt_add (μ := P) (measure_ne_top P A)
    (ENNReal.ofReal_pos.mpr hε_pos).ne'
  have hreal_le : P.real A ≤ P.real K + δ / (c + 1) := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top P K, ENNReal.ofReal_ne_top⟩) hlt.le
    rwa [ENNReal.toReal_add (measure_ne_top P K) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hε_pos.le] at h1
  have hmul_le : P.real A * c ≤ P.real K * c + δ * (c / (c + 1)) := by
    have h1 := mul_le_mul_of_nonneg_right hreal_le hc_nn
    linarith [show (δ / (c + 1)) * c = δ * (c / (c + 1)) by ring]
  have hfrac_le : c / (c + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hδ_le : δ * (c / (c + 1)) ≤ δ := by nlinarith
  linarith [hcompact_bound K hKA hK]

end TalagrandInductionProof

/-! ### Talagrand's Concentration Inequality and Convex-Lipschitz Corollaries -/

section TalagrandConcentrationAndCorollaries

/-- **Talagrand's convex-distance concentration inequality** (Talagrand 1995, Publ. Math. IHÉS 81,
Theorem 4.1.1): on any finite product of standard Borel probability spaces, every measurable set
`A` and threshold `t ≥ 0` satisfy
`(Measure.pi μ).real A * (Measure.pi μ).real (talagrandEnlargement A t)ᶜ ≤ exp (-(t ^ 2) / 4)`. -/
theorem talagrand_convexDist_concentration
    {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {A : Set (∀ i, α i)} (hA : MeasurableSet A) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real A * (Measure.pi μ).real (talagrandEnlargement A t)ᶜ ≤
      Real.exp (-(t ^ 2) / 4) :=
  @talagrand_convexDist_concentration_polish ι _ α _
    (fun i ↦ (upgradeStandardBorel (α i)).toTopologicalSpace)
    (fun i ↦ (upgradeStandardBorel (α i)).toPolishSpace)
    (fun i ↦ (upgradeStandardBorel (α i)).toBorelSpace)
    μ _ A hA t ht

/-- Tail-probability form of Talagrand's convex-distance concentration inequality for a measurable
set of positive measure. -/
theorem talagrand_convexDist_measureReal_compl_le
    {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {A : Set (∀ i, α i)} (hA : MeasurableSet A)
    (hA_pos : 0 < (Measure.pi μ).real A) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real (talagrandEnlargement A t)ᶜ ≤
      Real.exp (-(t ^ 2) / 4) / (Measure.pi μ).real A := by
  rw [le_div_iff₀' hA_pos]
  exact talagrand_convexDist_concentration μ hA ht

/-- Talagrand's convex-distance concentration bound for a measurable set of measure at least
`1 / 2`. -/
theorem talagrand_convexDist_measureReal_compl_le_two_mul
    {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {A : Set (∀ i, α i)} (hA : MeasurableSet A)
    (hA_half : 1 / 2 ≤ (Measure.pi μ).real A) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real (talagrandEnlargement A t)ᶜ ≤ 2 * Real.exp (-(t ^ 2) / 4) := by
  have h1 := talagrand_convexDist_concentration μ hA ht
  have h2 := mul_le_mul_of_nonneg_right hA_half
    (measureReal_nonneg (μ := Measure.pi μ) (s := (talagrandEnlargement A t)ᶜ))
  linarith

private lemma measureReal_inter_box_eq {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {a b : ι → ℝ} (hsupp : ∀ i, ∀ᵐ x ∂μ i, x ∈ Set.Icc (a i) (b i))
    (S : Set (ι → ℝ)) :
    (Measure.pi μ).real (S ∩ Set.univ.pi (fun i ↦ Set.Icc (a i) (b i))) =
      (Measure.pi μ).real S := by
  classical
  set B := Set.univ.pi (fun i ↦ Set.Icc (a i) (b i))
  have hB_one : (Measure.pi μ) B = 1 := by
    rw [Measure.pi_pi]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hc : μ i (Set.Icc (a i) (b i))ᶜ = 0 := ae_iff.mp (hsupp i)
    have hadd := measure_add_measure_compl (μ := μ i) (s := Set.Icc (a i) (b i)) measurableSet_Icc
    rw [hc, add_zero, measure_univ] at hadd; exact hadd
  have hBc : (Measure.pi μ) Bᶜ = 0 := by
    rw [measure_compl (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) (measure_ne_top _ _),
      measure_univ, hB_one, tsub_self]
  have hsub : S ⊆ (S ∩ B) ∪ Bᶜ := fun x hx ↦ if h : x ∈ B then Or.inl ⟨hx, h⟩ else Or.inr h
  have heq : (Measure.pi μ) (S ∩ B) = (Measure.pi μ) S := le_antisymm
    (measure_mono Set.inter_subset_left)
    ((measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hBc, add_zero])))
  simp [Measure.real, heq]

section ConvexLipschitz

variable {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
  {a b : ι → ℝ} {D L : ℝ}
  (hsupp : ∀ i, ∀ᵐ x ∂μ i, x ∈ Set.Icc (a i) (b i))
  (hD_pos : 0 < D) (hdiam : ∀ i, b i - a i ≤ D)
  {f : (ι → ℝ) → ℝ} (hf_meas : Measurable f)
  (hf_conv : ConvexOn ℝ (Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) f)
  (hf_lip : ∀ x ∈ Set.univ.pi (fun i ↦ Set.Icc (a i) (b i)),
    ∀ y ∈ Set.univ.pi (fun i ↦ Set.Icc (a i) (b i)),
      |f x - f y| ≤ L * Real.sqrt (∑ i, (x i - y i) ^ 2))
  (hL_pos : 0 < L)

include hsupp hD_pos hdiam hf_meas hf_conv hf_lip hL_pos

/-- **Talagrand's convex Lipschitz upper-tail inequality** (strict deviation): for a product
probability measure on `ι → ℝ` supported on the box `∏ i, [a i, b i]` of coordinate diameter at
most `D > 0` and a measurable convex Euclidean `L`-Lipschitz function `f` (`L > 0`), every
`m : ℝ` and `s ≥ 0` satisfy
`P(f ≤ m) * P(m + s < f) ≤ exp (-(s ^ 2) / (4 * L ^ 2 * D ^ 2))`. -/
theorem talagrand_convex_lipschitz_upper_tail {m s : ℝ} (hs : 0 ≤ s) :
    (Measure.pi μ).real {x | f x ≤ m} * (Measure.pi μ).real {x | m + s < f x} ≤
      Real.exp (-(s ^ 2) / (4 * L ^ 2 * D ^ 2)) := by
  set B := Set.univ.pi (fun i ↦ Set.Icc (a i) (b i))
  set A := {y ∈ B | f y ≤ m}
  have hA_meas : MeasurableSet A :=
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).inter
      (measurableSet_le hf_meas measurable_const)
  have hA_eq : (Measure.pi μ).real A = (Measure.pi μ).real {x | f x ≤ m} := by
    rw [show A = {x | f x ≤ m} ∩ B by ext x; simp [A, and_comm], measureReal_inter_box_eq μ hsupp]
  set t : ℝ := s / (L * D)
  have ht : 0 ≤ t := div_nonneg hs (mul_pos hL_pos hD_pos).le
  have hsub : {x | m + s < f x} ∩ B ⊆ (talagrandEnlargement A t)ᶜ := by
    rintro x ⟨hfx, hxB⟩ hxT
    have hle := le_add_mul_of_mem_talagrandEnlargement_convex hD_pos.le hL_pos.le ht hdiam
      hf_lip (hf_conv.convex_le m) hxB hxT
    have hmul : L * D * t = s := by simp only [t]; field_simp [hL_pos.ne', hD_pos.ne']
    linarith [show m + s < f x from hfx]
  have htail_le : (Measure.pi μ).real {x | m + s < f x} ≤
      (Measure.pi μ).real (talagrandEnlargement A t)ᶜ := by
    rw [← measureReal_inter_box_eq μ hsupp]; exact measureReal_mono hsub
  calc (Measure.pi μ).real {x | f x ≤ m} * (Measure.pi μ).real {x | m + s < f x}
      ≤ (Measure.pi μ).real A * (Measure.pi μ).real (talagrandEnlargement A t)ᶜ := by
        rw [hA_eq]; exact mul_le_mul_of_nonneg_left htail_le measureReal_nonneg
    _ ≤ Real.exp (-(t ^ 2) / 4) := talagrand_convexDist_concentration μ hA_meas ht
    _ = Real.exp (-(s ^ 2) / (4 * L ^ 2 * D ^ 2)) := by
        congr 1; simp only [t]; field_simp [hL_pos.ne', hD_pos.ne']

/-- **Talagrand's convex Lipschitz upper-tail inequality** (weak deviation `m + s ≤ f x`),
obtained from the strict-deviation bound by left-continuity in `s`. -/
theorem talagrand_convex_lipschitz_upper_tail_le {m s : ℝ} (hs : 0 ≤ s) :
    (Measure.pi μ).real {x | f x ≤ m} * (Measure.pi μ).real {x | m + s ≤ f x} ≤
      Real.exp (-(s ^ 2) / (4 * L ^ 2 * D ^ 2)) := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp only [sq, mul_zero, neg_zero, zero_div, Real.exp_zero]
    have h1 : (Measure.pi μ).real {x | f x ≤ m} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have h2 : (Measure.pi μ).real {x | m + 0 ≤ f x} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    nlinarith [measureReal_nonneg (μ := Measure.pi μ) (s := {x | f x ≤ m}),
      measureReal_nonneg (μ := Measure.pi μ) (s := {x | m + 0 ≤ f x})]
  let seq : ℕ → ℝ := fun n ↦ s * (1 - 1 / ((n : ℝ) + 2))
  have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds s) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (Filter.tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hinv
    simpa [seq] using tendsto_const_nhds.mul h1
  have hrhs_tendsto : Filter.Tendsto (fun n : ℕ ↦ Real.exp (-(seq n ^ 2) / (4 * L ^ 2 * D ^ 2)))
      Filter.atTop (nhds (Real.exp (-(s ^ 2) / (4 * L ^ 2 * D ^ 2)))) :=
    ((show Continuous (fun u : ℝ ↦ Real.exp (-(u ^ 2) / (4 * L ^ 2 * D ^ 2))) by
      fun_prop).tendsto s).comp hseq_tendsto
  refine ge_of_tendsto hrhs_tendsto (Filter.Eventually.of_forall fun n ↦ ?_)
  have hpos_den : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hfrac_lt : (1 : ℝ) / ((n : ℝ) + 2) < 1 := (div_lt_one hpos_den).mpr (by linarith)
  have hseq_lt : seq n < s := by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one hpos_den
    nlinarith
  have hsub : {x | m + s ≤ f x} ⊆ {x | m + seq n < f x} := fun x hx ↦ by
    change m + seq n < f x; linarith [show m + s ≤ f x from hx]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) measureReal_nonneg).trans
    (talagrand_convex_lipschitz_upper_tail μ hsupp hD_pos hdiam hf_meas hf_conv hf_lip hL_pos
      (mul_nonneg hs (by linarith)))

/-- **Talagrand's convex Lipschitz lower-tail inequality** (weak deviation):
`P(f ≤ m - s) * P(m ≤ f) ≤ exp (-(s ^ 2) / (4 * L ^ 2 * D ^ 2))`. -/
theorem talagrand_convex_lipschitz_lower_tail {m s : ℝ} (hs : 0 ≤ s) :
    (Measure.pi μ).real {x | f x ≤ m - s} * (Measure.pi μ).real {x | m ≤ f x} ≤
      Real.exp (-(s ^ 2) / (4 * L ^ 2 * D ^ 2)) := by
  simpa [sub_add_cancel] using talagrand_convex_lipschitz_upper_tail_le μ hsupp hD_pos hdiam
    hf_meas hf_conv hf_lip hL_pos (m := m - s) hs

/-- **Talagrand's convex Lipschitz lower-tail inequality** (strict deviation):
`P(f < m - s) * P(m ≤ f) ≤ exp (-(s ^ 2) / (4 * L ^ 2 * D ^ 2))`. -/
theorem talagrand_convex_lipschitz_lower_tail_lt {m s : ℝ} (hs : 0 ≤ s) :
    (Measure.pi μ).real {x | f x < m - s} * (Measure.pi μ).real {x | m ≤ f x} ≤
      Real.exp (-(s ^ 2) / (4 * L ^ 2 * D ^ 2)) :=
  (mul_le_mul_of_nonneg_right (measureReal_mono fun _ hx ↦ le_of_lt (show f _ < m - s from hx))
    measureReal_nonneg).trans
    (talagrand_convex_lipschitz_lower_tail μ hsupp hD_pos hdiam hf_meas hf_conv hf_lip hL_pos hs)

/-- **Talagrand's two-sided concentration about a median** for a convex Euclidean `L`-Lipschitz
function on a product box of coordinate diameter at most `D > 0`. -/
theorem talagrand_convex_lipschitz_median_two_sided {M s : ℝ}
    (hM_le : 1 / 2 ≤ (Measure.pi μ).real {x | f x ≤ M})
    (hM_ge : 1 / 2 ≤ (Measure.pi μ).real {x | M ≤ f x}) (hs : 0 ≤ s) :
    (Measure.pi μ).real {x | s ≤ |f x - M|} ≤
      4 * Real.exp (-(s ^ 2) / (4 * L ^ 2 * D ^ 2)) := by
  have hup := talagrand_convex_lipschitz_upper_tail_le μ hsupp hD_pos hdiam hf_meas
    hf_conv hf_lip hL_pos (m := M) hs
  have hlo := talagrand_convex_lipschitz_lower_tail μ hsupp hD_pos hdiam hf_meas
    hf_conv hf_lip hL_pos (m := M) hs
  have hupper : (Measure.pi μ).real {x | M + s ≤ f x} ≤
      2 * Real.exp (-(s ^ 2) / (4 * L ^ 2 * D ^ 2)) := by
    have := mul_le_mul_of_nonneg_right hM_le
      (measureReal_nonneg (μ := Measure.pi μ) (s := {x | M + s ≤ f x}))
    linarith
  have hlower : (Measure.pi μ).real {x | f x ≤ M - s} ≤
      2 * Real.exp (-(s ^ 2) / (4 * L ^ 2 * D ^ 2)) := by
    have := mul_le_mul_of_nonneg_left hM_ge
      (measureReal_nonneg (μ := Measure.pi μ) (s := {x | f x ≤ M - s}))
    linarith
  have hsub : {x | s ≤ |f x - M|} ⊆ {x | M + s ≤ f x} ∪ {x | f x ≤ M - s} := fun x hx ↦
    (le_abs.mp (show s ≤ |f x - M| from hx)).imp (fun h ↦ show M + s ≤ f x by linarith)
      (fun h ↦ show f x ≤ M - s by linarith)
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (by linarith)

end ConvexLipschitz

/-- **Talagrand's two-sided median concentration on the unit cube `[0, 1]^ι`** for a measurable
convex Euclidean `L`-Lipschitz function. -/
theorem talagrand_convex_lipschitz_unitCube_median
    {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {L M : ℝ}
    (hsupp : ∀ i, ∀ᵐ x ∂μ i, x ∈ Set.Icc (0 : ℝ) 1)
    {f : (ι → ℝ) → ℝ} (hf_meas : Measurable f)
    (hf_conv : ConvexOn ℝ (Set.univ.pi fun _ : ι ↦ Set.Icc (0 : ℝ) 1) f)
    (hf_lip : ∀ x ∈ Set.univ.pi (fun _ : ι ↦ Set.Icc (0 : ℝ) 1),
      ∀ y ∈ Set.univ.pi (fun _ : ι ↦ Set.Icc (0 : ℝ) 1),
        |f x - f y| ≤ L * Real.sqrt (∑ i, (x i - y i) ^ 2))
    (hL_pos : 0 < L)
    (hM_le : 1 / 2 ≤ (Measure.pi μ).real {x | f x ≤ M})
    (hM_ge : 1 / 2 ≤ (Measure.pi μ).real {x | M ≤ f x})
    {s : ℝ} (hs : 0 ≤ s) :
    (Measure.pi μ).real {x | s ≤ |f x - M|} ≤ 4 * Real.exp (-(s ^ 2) / (4 * L ^ 2)) := by
  simpa using talagrand_convex_lipschitz_median_two_sided μ hsupp (D := 1) zero_lt_one
    (fun _ ↦ by norm_num) hf_meas hf_conv hf_lip hL_pos hM_le hM_ge hs

end TalagrandConcentrationAndCorollaries

/-! ### Base-Case (under standard Lean axioms) Witness Theorems and Non-Vacuity -/

section StandardAxiomsBaseCases

private lemma mul_add_one_sub_mul_exp_quarter_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * (p + (1 - p) * Real.exp (1 / 4)) ≤ 1 := by
  have hpos : 0 < Real.exp (1 / 4) := Real.exp_pos _
  have hexp_inv : (3 / 4 : ℝ) ≤ (Real.exp (1 / 4))⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  have hexp_le_two : Real.exp (1 / 4) ≤ 2 := by
    have := (mul_le_mul_of_nonneg_right hexp_inv hpos.le).trans_eq (inv_mul_cancel₀ hpos.ne')
    linarith
  have hsub : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  calc p * (p + (1 - p) * Real.exp (1 / 4)) ≤ p * (p + (1 - p) * 2) := by gcongr
    _ = 1 - (1 - p) ^ 2 := by ring
    _ ≤ 1 := by nlinarith [sq_nonneg (1 - p)]

private lemma integrable_and_integral_ite_exp_quarter {β : Type*} [MeasurableSpace β]
    (ν : Measure β) [IsProbabilityMeasure ν] {S : Set β} [DecidablePred (· ∈ S)]
    (hS : MeasurableSet S) :
    Integrable (fun z ↦ if z ∈ S then (1 : ℝ) else Real.exp (1 / 4)) ν ∧
      ∫ z, (if z ∈ S then (1 : ℝ) else Real.exp (1 / 4)) ∂ν =
        ν.real S + (1 - ν.real S) * Real.exp (1 / 4) := by
  have hge : (fun z ↦ if z ∈ S then (1 : ℝ) else Real.exp (1 / 4)) =
      fun z ↦ S.indicator (fun _ ↦ (1 : ℝ)) z + Sᶜ.indicator (fun _ ↦ Real.exp (1 / 4)) z := by
    ext z; by_cases hz : z ∈ S <;> simp [hz]
  rw [hge]
  refine ⟨((integrable_const (1 : ℝ)).indicator hS).add
    ((integrable_const (Real.exp (1 / 4))).indicator hS.compl), ?_⟩
  rw [integral_add ((integrable_const (1 : ℝ)).indicator hS)
    ((integrable_const (Real.exp (1 / 4))).indicator hS.compl),
    integral_indicator_const _ hS, integral_indicator_const _ hS.compl,
    smul_eq_mul, smul_eq_mul, mul_one, probReal_compl_eq_one_sub hS]

/-- On a `Subsingleton` index type, Talagrand's convex distance to a nonempty set `A` is the
discrete `{0, 1}`-valued distance `0` on `A` and `1` off `A`. -/
theorem talagrandConvexDist_of_subsingleton {ι : Type*} [Fintype ι] [Subsingleton ι]
    {α : ι → Type*} {x : ∀ i, α i} {A : Set (∀ i, α i)} [Decidable (x ∈ A)] (hA : A.Nonempty) :
    talagrandConvexDist x A = if x ∈ A then 0 else 1 := by
  classical
  by_cases hx : x ∈ A
  · simp [hx]
  · simp only [hx, ↓reduceIte]
    rcases hA with ⟨y₀, hy₀⟩
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (show x ≠ y₀ from fun h ↦ hx (h ▸ hy₀))
    have huniv : (Finset.univ : Finset ι) = {i₀} := by ext i; simp [Subsingleton.elim i i₀]
    refine le_antisymm ?_ (le_talagrandConvexDist (fun _ ↦ 1) (by simp [huniv]) fun y hy ↦ ?_)
    · have hham : hammingDist x y₀ = 1 := by
        rw [hammingDist, huniv, Finset.filter_singleton]; simp [hi₀]
      simpa [hham] using talagrandConvexDist_le_sqrt_hammingDist (x := x) hy₀
    · have hxy : x i₀ ≠ y i₀ := fun heq ↦ hx <|
        (funext fun i ↦ by rw [Subsingleton.elim i i₀]; exact heq : x = y) ▸ hy
      simp [huniv, hxy]

/-- On a `Subsingleton` index type, `x ↦ talagrandConvexDist x A` is measurable for every
measurable set `A` (empty or nonempty). -/
theorem measurable_talagrandConvexDist_of_subsingleton
    {ι : Type*} [Fintype ι] [Subsingleton ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {A : Set (∀ i, α i)} (hA : MeasurableSet A) :
    Measurable (fun x ↦ talagrandConvexDist x A) := by
  by_cases hA_ne : A.Nonempty
  · classical
    have hfun : (fun x ↦ talagrandConvexDist x A) = fun x ↦ if x ∈ A then 0 else 1 :=
      funext fun _ ↦ talagrandConvexDist_of_subsingleton hA_ne
    rw [hfun]; exact Measurable.ite hA measurable_const measurable_const
  · rw [Set.not_nonempty_iff_eq_empty.mp hA_ne]; simp

/-- **Base Case (under standard Lean axioms) 1 (exponential moment)**: on a `Subsingleton` index
type, every nonempty
measurable set `A` satisfies Talagrand's exponential moment inequality
`(Measure.pi μ).real A * ∫ x, exp (d_T(x, A)^2 / 4) ≤ 1`. -/
theorem talagrand_exp_moment_of_subsingleton
    {ι : Type*} [Fintype ι] [Subsingleton ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {A : Set (∀ i, α i)} (hA : MeasurableSet A) (hA_ne : A.Nonempty) :
    (Measure.pi μ).real A *
        ∫ x, Real.exp ((talagrandConvexDist x A).toReal ^ 2 / 4) ∂(Measure.pi μ) ≤ 1 := by
  classical
  have hfun : (fun x ↦ Real.exp ((talagrandConvexDist x A).toReal ^ 2 / 4)) =
      fun x ↦ if x ∈ A then (1 : ℝ) else Real.exp (1 / 4) := by
    ext x; rw [talagrandConvexDist_of_subsingleton hA_ne]; by_cases hx : x ∈ A <;> simp [hx]
  rw [hfun, (integrable_and_integral_ite_exp_quarter (Measure.pi μ) hA).2]
  exact mul_add_one_sub_mul_exp_quarter_le_one measureReal_nonneg
    ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)

/-- **Base Case (under standard Lean axioms) 1 (concentration inequality)**: on a `Subsingleton`
index type,
Talagrand's convex-distance concentration inequality holds on arbitrary measurable spaces
without invoking `talagrand_convexDist_concentration`. -/
theorem talagrand_convexDist_concentration_of_subsingleton
    {ι : Type*} [Fintype ι] [Subsingleton ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {A : Set (∀ i, α i)} (hA : MeasurableSet A) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real A * (Measure.pi μ).real (talagrandEnlargement A t)ᶜ ≤
      Real.exp (-(t ^ 2) / 4) := by
  by_cases hA_ne : A.Nonempty
  · classical
    have hfun : (fun x ↦ Real.exp ((talagrandConvexDist x A).toReal ^ 2 / 4)) =
        fun x ↦ if x ∈ A then (1 : ℝ) else Real.exp (1 / 4) := by
      ext x; rw [talagrandConvexDist_of_subsingleton hA_ne]; by_cases hx : x ∈ A <;> simp [hx]
    have hint : Integrable (fun x ↦ Real.exp ((talagrandConvexDist x A).toReal ^ 2 / 4))
        (Measure.pi μ) := by
      rw [hfun]; exact (integrable_and_integral_ite_exp_quarter (Measure.pi μ) hA).1
    exact mul_measureReal_compl_enlargement_le_of_exp_moment μ hA_ne hint
      (talagrand_exp_moment_of_subsingleton μ hA hA_ne) ht
  · rw [Set.not_nonempty_iff_eq_empty.mp hA_ne]; simp [(Real.exp_pos _).le]

/-- Exact formula for Talagrand's convex distance to a nonempty product rectangle `Set.univ.pi B`:
it equals the square root of the number of coordinates where `x i ∉ B i`. -/
theorem talagrandConvexDist_univ_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    {B : ∀ i, Set (α i)} [∀ i, DecidablePred (· ∈ B i)]
    (hB : (Set.univ.pi B).Nonempty) (x : ∀ i, α i) :
    talagrandConvexDist x (Set.univ.pi B) =
      ENNReal.ofReal (Real.sqrt (#{i | x i ∉ B i} : ℝ)) := by
  classical
  rcases hB with ⟨y₀, hy₀⟩
  let yOpt : ∀ i, α i := fun i ↦ if x i ∈ B i then x i else y₀ i
  have hyOpt_mem : yOpt ∈ Set.univ.pi B := fun i _ ↦ by
    dsimp only [yOpt]; split_ifs with hx; exacts [hx, hy₀ i (Set.mem_univ i)]
  have hham : hammingDist x yOpt = #{i | x i ∉ B i} := by
    rw [hammingDist]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, yOpt]
    split_ifs with hx
    · simp [hx]
    · exact ⟨fun _ ↦ hx, fun _ hxy ↦ hx (hxy ▸ hy₀ i (Set.mem_univ i))⟩
  refine le_antisymm
    (by simpa [hham] using talagrandConvexDist_le_sqrt_hammingDist (x := x) hyOpt_mem) ?_
  set k : ℕ := #{i | x i ∉ B i}
  by_cases hk : k = 0
  · simp [hk]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  let c0 : ℝ≥0 := Real.toNNReal (Real.sqrt (k : ℝ))⁻¹
  have hc0 : (c0 : ℝ) = (Real.sqrt (k : ℝ))⁻¹ :=
    Real.coe_toNNReal _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  let w : ι → ℝ≥0 := fun i ↦ if x i ∉ B i then c0 else 0
  have hw_sq : ∑ i : ι, w i ^ 2 ≤ 1 := by
    have hreal : ∑ i : ι, (w i : ℝ) ^ 2 = 1 := by
      have hterm : ∀ i : ι, (w i : ℝ) ^ 2 = if x i ∉ B i then ((k : ℝ))⁻¹ else 0 := fun i ↦ by
        by_cases hx : x i ∉ B i <;> simp [w, hx, hc0, inv_pow, Real.sq_sqrt hk_pos.le]
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ hk_pos.ne'
    exact_mod_cast hreal.le
  refine le_talagrandConvexDist w hw_sq fun y hy ↦ ?_
  rw [weighted_disagreement_eq_ofReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have hterm : ∀ i : ι, (w i : ℝ) * talagrandDisagreementVec x y i =
      if x i ∉ B i then (Real.sqrt (k : ℝ))⁻¹ else 0 := fun i ↦ by
    by_cases hx : x i ∉ B i
    · simp [w, hx, hc0, show x i ≠ y i from fun h ↦ hx (h ▸ hy i (Set.mem_univ i))]
    · simp [w, hx]
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hsqrt_ne : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
  exact le_of_eq (by field_simp [hsqrt_ne]; exact Real.sq_sqrt hk_pos.le)

/-- On any finite product space, `x ↦ talagrandConvexDist x (Set.univ.pi B)` is measurable for
every measurable product rectangle `Set.univ.pi B` (empty or nonempty). -/
theorem measurable_talagrandConvexDist_univ_pi
    {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {B : ∀ i, Set (α i)} (hB_meas : ∀ i, MeasurableSet (B i)) :
    Measurable (fun x ↦ talagrandConvexDist x (Set.univ.pi B)) := by
  by_cases hB_ne : (Set.univ.pi B).Nonempty
  · classical
    have hfun : (fun x ↦ talagrandConvexDist x (Set.univ.pi B)) =
        fun x ↦ ENNReal.ofReal (Real.sqrt (∑ i : ι, if x i ∈ B i then (0 : ℝ) else 1)) := by
      ext x
      rw [talagrandConvexDist_univ_pi hB_ne x, Finset.card_eq_sum_ones, Nat.cast_sum,
        Finset.sum_filter]
      congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hx : x i ∈ B i <;> simp [hx]
    rw [hfun]
    refine ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp ?_)
    exact Finset.measurable_sum _ fun i _ ↦
      Measurable.ite ((hB_meas i).preimage (measurable_pi_apply i))
        measurable_const measurable_const
  · rw [Set.not_nonempty_iff_eq_empty.mp hB_ne]; simp

private lemma exp_talagrandConvexDist_univ_pi_eq_prod
    {ι : Type*} [Fintype ι] {α : ι → Type*} {B : ∀ i, Set (α i)}
    [∀ i, DecidablePred (· ∈ B i)] (hB_ne : (Set.univ.pi B).Nonempty) (x : ∀ i, α i) :
    Real.exp ((talagrandConvexDist x (Set.univ.pi B)).toReal ^ 2 / 4) =
      ∏ i, (if x i ∈ B i then (1 : ℝ) else Real.exp (1 / 4)) := by
  rw [talagrandConvexDist_univ_pi hB_ne x, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _), Finset.card_eq_sum_ones, Nat.cast_sum]
  have hsum : (∑ _i ∈ Finset.univ.filter (fun i ↦ x i ∉ B i), ((1 : ℕ) : ℝ)) / 4 =
      ∑ i : ι, if x i ∈ B i then (0 : ℝ) else 1 / 4 := by
    rw [Finset.sum_div, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hx : x i ∈ B i <;> simp [hx]
  rw [hsum, Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ ↦ by by_cases hx : x i ∈ B i <;> simp [hx]

/-- **Base Case (under standard Lean axioms) 2 (exponential moment)**: on any finite product space,
every nonempty
measurable product rectangle `Set.univ.pi B` satisfies Talagrand's exponential moment inequality
`(Measure.pi μ).real (Set.univ.pi B) * ∫ x, exp (d_T(x, ∏ B_i)^2 / 4) ≤ 1`. -/
theorem talagrand_exp_moment_univ_pi
    {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {B : ∀ i, Set (α i)} (hB_meas : ∀ i, MeasurableSet (B i))
    (hB_ne : (Set.univ.pi B).Nonempty) :
    (Measure.pi μ).real (Set.univ.pi B) *
        ∫ x, Real.exp ((talagrandConvexDist x (Set.univ.pi B)).toReal ^ 2 / 4)
          ∂(Measure.pi μ) ≤ 1 := by
  classical
  let g : ∀ i, α i → ℝ := fun i z ↦ if z ∈ B i then 1 else Real.exp (1 / 4)
  have hpi_real : (Measure.pi μ).real (Set.univ.pi B) = ∏ i, (μ i).real (B i) := by
    simp only [Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
  rw [show (fun x ↦ Real.exp ((talagrandConvexDist x (Set.univ.pi B)).toReal ^ 2 / 4)) =
    fun x ↦ ∏ i, g i (x i) from funext (exp_talagrandConvexDist_univ_pi_eq_prod hB_ne),
    integral_fintype_prod_eq_prod g, hpi_real, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_one₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
  · rw [(integrable_and_integral_ite_exp_quarter (μ i) (hB_meas i)).2]
    have h1 : 0 ≤ 1 - (μ i).real (B i) :=
      sub_nonneg.mpr ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    exact mul_nonneg measureReal_nonneg (by positivity)
  · rw [(integrable_and_integral_ite_exp_quarter (μ i) (hB_meas i)).2]
    exact mul_add_one_sub_mul_exp_quarter_le_one measureReal_nonneg
      ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)

/-- **Base Case (under standard Lean axioms) 2 (concentration inequality)**: on any finite product
space, Talagrand's
convex-distance concentration inequality holds for arbitrary measurable product rectangles
`Set.univ.pi B` without invoking `talagrand_convexDist_concentration`. -/
theorem talagrand_convexDist_concentration_univ_pi
    {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {B : ∀ i, Set (α i)} (hB_meas : ∀ i, MeasurableSet (B i)) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real (Set.univ.pi B) *
        (Measure.pi μ).real (talagrandEnlargement (Set.univ.pi B) t)ᶜ ≤
      Real.exp (-(t ^ 2) / 4) := by
  by_cases hB_ne : (Set.univ.pi B).Nonempty
  · classical
    have hint : Integrable
        (fun x ↦ Real.exp ((talagrandConvexDist x (Set.univ.pi B)).toReal ^ 2 / 4))
        (Measure.pi μ) := by
      rw [show (fun x ↦ Real.exp ((talagrandConvexDist x (Set.univ.pi B)).toReal ^ 2 / 4)) =
        fun x ↦ ∏ i, (if x i ∈ B i then (1 : ℝ) else Real.exp (1 / 4)) from
        funext (exp_talagrandConvexDist_univ_pi_eq_prod hB_ne)]
      exact Integrable.fintype_prod_dep fun i ↦
        (integrable_and_integral_ite_exp_quarter (μ i) (hB_meas i)).1
    exact mul_measureReal_compl_enlargement_le_of_exp_moment μ hB_ne hint
      (talagrand_exp_moment_univ_pi μ hB_meas hB_ne) ht
  · rw [Set.not_nonempty_iff_eq_empty.mp hB_ne]; simp [(Real.exp_pos _).le]

/-- Concrete non-vacuity witness on the nontrivial product `Fin 2 → Bool`: the all-`true` point
lies at Talagrand convex distance `√2` from the singleton `{(false, false)}`. -/
theorem talagrandConvexDist_finTwo_bool_witness :
    talagrandConvexDist (fun _ : Fin 2 ↦ true) ({fun _ : Fin 2 ↦ false} : Set (Fin 2 → Bool)) =
      ENNReal.ofReal (Real.sqrt 2) := by
  classical
  have hpi : ({fun _ : Fin 2 ↦ false} : Set (Fin 2 → Bool)) =
      Set.univ.pi (fun _ : Fin 2 ↦ ({false} : Set Bool)) := by ext y; simp [funext_iff]
  rw [hpi, talagrandConvexDist_univ_pi ⟨fun _ ↦ false, by simp⟩]
  have hcard : #{i : Fin 2 | (true : Bool) ∉ ({false} : Set Bool)} = 2 := by simp
  rw [hcard]; norm_num

/-- Positive enlargement membership witness on `Fin 2 → Bool`. -/
theorem mem_talagrandEnlargement_finTwo_bool_witness :
    (fun _ : Fin 2 ↦ true) ∈
      talagrandEnlargement ({fun _ : Fin 2 ↦ false} : Set (Fin 2 → Bool)) 2 := by
  rw [mem_talagrandEnlargement_iff, talagrandConvexDist_finTwo_bool_witness]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.mpr (by norm_num))

/-- Negative enlargement membership witness on `Fin 2 → Bool`. -/
theorem not_mem_talagrandEnlargement_finTwo_bool_witness :
    (fun _ : Fin 2 ↦ true) ∉
      talagrandEnlargement ({fun _ : Fin 2 ↦ false} : Set (Fin 2 → Bool)) 1 := by
  rw [mem_talagrandEnlargement_iff, talagrandConvexDist_finTwo_bool_witness,
    ENNReal.ofReal_le_ofReal_iff zero_le_one, not_le, Real.lt_sqrt zero_le_one]
  norm_num

end StandardAxiomsBaseCases

end ProbabilityTheory
