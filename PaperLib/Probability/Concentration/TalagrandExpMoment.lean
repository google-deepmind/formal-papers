module

public import PaperLib.Probability.Concentration.TalagrandDistance
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Exponential Moment Inequality for Talagrand's Convex Distance on Compact Sets

This module proves (under standard Lean axioms) Talagrand's exponential moment inequality for
compact subsets of finite products of Polish (and standard Borel) probability spaces via
product-dimension induction, together with measurability and integrability of
`x ↦ talagrandConvexDist x K` for compact sets `K`.

1. **Measurability and boundedness on compact sets**:
   `ProbabilityTheory.measurable_talagrandConvexDist_of_isCompact` and
   `ProbabilityTheory.integrable_exp_talagrandConvexDist_of_isCompact`.
2. **Compact exponential moment inequality (Talagrand 1995, Theorem 4.1.1)**:
   `ProbabilityTheory.talagrand_convexDist_exp_moment_isCompact`, proving
   `(Measure.pi μ).real K * ∫ x, Real.exp ((talagrandConvexDist x K).toReal ^ 2 / 4) ≤ 1`
   for every nonempty compact subset `K` of a finite product of Polish Borel probability spaces.
3. **Concrete `Fin 2 → ℝ` witness**:
   `ProbabilityTheory.talagrand_exp_moment_finTwo_real_witness` verifies the exponential-moment
   bound for symmetric `{0, 1}`-Bernoulli product measures on `Fin 2 → ℝ`.

## Main declarations

* `ProbabilityTheory.measurable_talagrandConvexDist_of_isCompact`
* `ProbabilityTheory.integrable_exp_talagrandConvexDist_of_isCompact`
* `ProbabilityTheory.talagrand_convexDist_exp_moment_isCompact`
* `ProbabilityTheory.talagrand_exp_moment_finTwo_real_witness`

## References

* Sandeep Silwal, *A Concentration Inequality for the Facility Location Problem*,
  arXiv:2012.04488 (2020) (source licensed under CC BY 4.0).
-/

public section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Analytical and Convex-Hull Projection Lemmas -/

section AuxiliaryLemmas

private lemma exp_sub_sq_add_exp_neg_le_two {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    Real.exp (s - s ^ 2) + Real.exp (-s) ≤ 2 := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (u - u ^ 2) + Real.exp (-u)
  have hderiv : ∀ u : ℝ,
      HasDerivAt g ((1 - 2 * u) * Real.exp (u - u ^ 2) - Real.exp (-u)) u := by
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
      (fun u _ ↦ (hderiv u).differentiableAt.differentiableWithinAt) fun u _ ↦ ?_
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

end AuxiliaryLemmas

/-! ### 2. Measurability and Boundedness of `talagrandConvexDist` on Compact Sets -/

section CompactMeasurability

/-- For any compact subset `K` of a finite product of T2 Borel spaces, the convex distance
`x ↦ talagrandConvexDist x K` is Borel measurable. -/
theorem measurable_talagrandConvexDist_of_isCompact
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

/-- For any nonempty compact subset `K` of a finite product of T2 Borel probability spaces,
`x ↦ Real.exp ((talagrandConvexDist x K).toReal ^ 2 / 4)` is integrable under `Measure.pi μ`. -/
theorem integrable_exp_talagrandConvexDist_of_isCompact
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

end CompactMeasurability

/-! ### 3. Talagrand's Exponential Moment Inequality for Compact Sets -/

section ExponentialMoment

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
  have hsum_le : ∑ i, z i ^ 2 ≤
      (1 - θ) ^ 2 + θ * (∑ j, v j ^ 2) + (1 - θ) * (∑ j, w j ^ 2) := by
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
    have hxj : φ x (e j) = x j := Equiv.piCongrLeft_apply_apply α e x j
    have hyj : φ y' (e j) = y' j := Equiv.piCongrLeft_apply_apply α e y' j
    by_cases h : x j = y' j <;> simp [h, hxj, hyj]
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
    simp only [φ, Equiv.apply_symm_apply, w, Equiv.symm_apply_apply] at h1
    exact h1.symm

/-- **Talagrand's exponential moment inequality on compact sets** (Talagrand 1995, Theorem 4.1.1):
for any nonempty compact subset `K` of a finite product of Polish Borel probability spaces,
`(Measure.pi μ).real K * ∫ x, exp ((talagrandConvexDist x K).toReal ^ 2 / 4) ∂(Measure.pi μ) ≤ 1`.
-/
theorem talagrand_convexDist_exp_moment_isCompact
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

/-- Concrete non-vacuity witness for `talagrand_convexDist_exp_moment_isCompact` on the
nontrivial Polish product `Fin 2 → ℝ` under a symmetric `{0, 1}`-Bernoulli product measure. -/
theorem talagrand_exp_moment_finTwo_real_witness :
    let ν : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)
    have : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_two_add_inv_two]⟩
    let μ : Fin 2 → Measure ℝ := fun _ ↦ ν
    let K : Set (Fin 2 → ℝ) := {fun _ ↦ (0 : ℝ)}
    (Measure.pi μ).real K *
      ∫ x, Real.exp ((talagrandConvexDist x K).toReal ^ 2 / 4) ∂(Measure.pi μ) ≤ 1 := by
  intro ν _ μ K
  exact talagrand_convexDist_exp_moment_isCompact μ isCompact_singleton ⟨fun _ ↦ 0, rfl⟩

end ExponentialMoment

end ProbabilityTheory
