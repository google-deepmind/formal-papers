/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Concentration.BoundedDifferences
public import PaperLib.Probability.Concentration.TalagrandCorollaries

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Molloy–Reed Expectation-Centered Talagrand Inequality

This module proves the Molloy–Reed expectation-centered two-sided version of Talagrand's
certifiable concentration inequality on finite heterogeneous product probability spaces
`Measure.pi μ`, together with its `ℕ`-valued specialization, finite discrete-space wrappers,
and sharpness counterexamples.

## Main results

* `ProbabilityTheory.HasBoundedDifferences.abs_sub_le_mul_hammingDist`: uniform coordinatewise
  bounded differences `q` imply `q`-Lipschitzness in `hammingDist`.
* `ProbabilityTheory.talagrand_expectation_two_sided`: Molloy–Reed expectation-centered two-sided
  Talagrand inequality for nonnegative real-valued certifiable observables.
* `ProbabilityTheory.talagrand_expectation_two_sided_nat`: specialization to `ℕ`-valued observables
  certifiable at integer thresholds `k : ℕ`, with `q ≥ 1`, `r₀ ≥ 1`, and `r = 2 * r₀`.
* `ProbabilityTheory.talagrand_expectation_two_sided_discrete`,
  `ProbabilityTheory.talagrand_expectation_two_sided_nat_discrete`: finite discrete-space wrappers.
* `ProbabilityTheory.exists_certifiable_not_boundedDifferences_violates_talagrand`,
  `ProbabilityTheory.exists_boundedDifferences_not_certifiable_violates_talagrand`:
  sharpness counterexamples showing that neither bounded differences nor certifiability can be
  omitted.

## References

* M. Molloy and B. Reed, *Graph Colouring and the Probabilistic Method*, Springer,
  Berlin–Heidelberg, 2002, doi:10.1007/978-3-642-04016-0.
* M. Talagrand, *Concentration of measure and isoperimetric inequalities in product spaces*,
  Publ. Math. Inst. Hautes Études Sci. **81** (1995), 73–205, doi:10.1007/BF02699376.
* M. Talagrand, *Upper and Lower Bounds for Stochastic Processes*, Springer,
  Berlin–Heidelberg, 2014, doi:10.1007/978-3-642-54075-2.
* C. McDiarmid, *On the method of bounded differences*, Surveys in Combinatorics, 1989,
  Cambridge University Press, 1989, doi:10.1017/CBO9781107359949.008.
* C. McDiarmid, *Concentration*, Probabilistic Methods for Algorithmic Discrete Mathematics,
  Springer, Berlin–Heidelberg, 1998, doi:10.1007/978-3-662-12788-9_6.
* Jurgen Aliaj, Michael Molloy, *Adaptable and conflict colouring multigraphs with no cycles of
  length three or four*, arXiv:2107.04253 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Hamming-Lipschitz Bound from Coordinatewise Bounded Differences -/

section HammingLipschitz

/-- Any observable on a finite dependent product with uniform coordinatewise bounded differences
`q` is `q`-Lipschitz with respect to the Hamming distance `hammingDist`. -/
theorem HasBoundedDifferences.abs_sub_le_mul_hammingDist
    {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, DecidableEq (α i)]
    {f : (∀ i, α i) → ℝ} {q : ℝ} (hf : HasBoundedDifferences f (fun _ ↦ q))
    (x y : ∀ i, α i) :
    |f x - f y| ≤ q * (hammingDist x y : ℝ) := by
  rw [hasBoundedDifferences_iff] at hf
  have key : ∀ (s : Finset ι) (u v : ∀ i, α i),
      (∀ l ∉ s, u l = v l) → |f u - f v| ≤ q * (s.card : ℝ) := by
    classical
    intro s; induction s using Finset.induction with
    | empty =>
      intro u v huv; obtain rfl : u = v := funext fun l ↦ huv l (Finset.notMem_empty l); simp
    | @insert i s hi ih =>
      intro u v huv; let u' : ∀ j, α j := Function.update u i (v i)
      have h1 : |f u - f u'| ≤ q := hf i u u' fun l hl ↦ (Function.update_of_ne hl (v i) u).symm
      have h2 : |f u' - f v| ≤ q * (s.card : ℝ) := ih u' v fun l hl ↦ by
        rcases eq_or_ne l i with rfl | hli; · simp [u']
        · simpa [u', hli] using huv l (by simp [hli, hl])
      rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
        ← sub_add_sub_cancel (f u) (f u')]
      exact (abs_add_le _ _).trans (by linarith)
  simpa [hammingDist] using key (Finset.univ.filter fun i ↦ x i ≠ y i) x y (by simp)

end HammingLipschitz

/-! ### 2. Private Layer-Cake and Tail-Comparison Helpers -/

section Helpers

private lemma nonneg_median_le_two_mul_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f P) {M : ℝ} (hM : IsMedian P f M) :
    0 ≤ M ∧ M ≤ 2 * ∫ y, f y ∂P := by
  have hM' := (isMedian_iff P f M).mp hM
  have hM_nn : 0 ≤ M := by
    by_contra hlt
    push Not at hlt
    have hempty : {x | f x ≤ M} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      linarith [hf_nn x]
    linarith [show (1 / 2 : ℝ) ≤ 0 by simpa [hempty] using hM'.1]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hf_nn) hf_int M
  exact ⟨hM_nn, by linarith [mul_le_mul_of_nonneg_left hM'.2 hM_nn]⟩

private lemma integral_pos_part_le_of_cert_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → ℝ} (hg_meas : Measurable g)
    {M E q r c : ℝ} (hq : 0 < q) (hr : 0 < r) (hM : 0 ≤ M) (hME : M ≤ 2 * E) (hc : 0 ≤ c)
    (htail : ∀ u > c, P.real {ω | u ≤ g ω} ≤ 2 * Real.exp (-(u ^ 2) / (4 * q ^ 2 * r * (M + u)))) :
    ∫ ω, max (g ω) 0 ∂P ≤ c + 4 * Real.sqrt Real.pi * q * Real.sqrt (r * E) + 16 * q ^ 2 * r := by
  let gPos : Ω → ℝ := fun ω ↦ max (g ω) 0
  have hgPos_nn : ∀ ω, 0 ≤ gPos ω := fun _ ↦ le_max_right _ _
  set a : ℝ := 8 * q ^ 2 * r
  have ha : 0 < a := by positivity
  have : 0 ≤ E := by linarith
  -- Step 1: Dominate the tail of `(g)_+` by constant `(0, c]`, Gaussian `(c, M]`, and exp pieces.
  let φ₁ : ℝ → ℝ := fun u ↦ if u ≤ c then 1 else 0
  let φ₂ : ℝ → ℝ := fun u ↦ if 0 < M then 2 * Real.exp (-(u ^ 2) / (a * M)) else 0
  let φ₃ : ℝ → ℝ := fun u ↦ 2 * Real.exp (-u / a)
  have hpt : ∀ u > 0, P.real {ω | u ≤ gPos ω} ≤ φ₁ u + φ₂ u + φ₃ u := fun u hu ↦ by
    rw [show {ω | u ≤ gPos ω} = {ω | u ≤ g ω} from by
      ext ω
      simp only [gPos, Set.mem_ofPred_eq, le_max_iff]
      exact ⟨fun h ↦ h.resolve_right (not_le.mpr hu), Or.inl⟩]
    have h1 : 0 ≤ φ₁ u := by dsimp [φ₁]; split_ifs <;> norm_num
    have h2 : 0 ≤ φ₂ u := by dsimp [φ₂]; split_ifs <;> positivity
    have h3 : 0 ≤ φ₃ u := by dsimp [φ₃]; positivity
    by_cases huc : u ≤ c
    · have hφ1 : φ₁ u = 1 := by simp [φ₁, huc]
      linarith [measureReal_le_one (μ := P) (s := {ω | u ≤ g ω})]
    · push Not at huc
      have hbase := htail u huc
      by_cases huM : u ≤ M
      · have hM_pos : 0 < M := lt_of_lt_of_le hu huM
        have hexp : -(u ^ 2) / (4 * q ^ 2 * r * (M + u)) ≤ -(u ^ 2) / (a * M) := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left (sq_nonneg u) (by positivity)
            (by simp only [a]; nlinarith [mul_pos (sq_pos_of_pos hq) hr])
        have hle : 2 * Real.exp (-(u ^ 2) / (4 * q ^ 2 * r * (M + u))) ≤ φ₂ u := by
          simp only [φ₂, hM_pos, ↓reduceIte]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)
        linarith
      · push Not at huM
        have hexp : -(u ^ 2) / (4 * q ^ 2 * r * (M + u)) ≤ -u / a := by
          rw [show -u / a = -(u ^ 2) / (a * u) by field_simp [hu.ne', ha.ne'],
            neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left (sq_nonneg u) (by positivity)
            (by simp only [a]; nlinarith [mul_pos (sq_pos_of_pos hq) hr])
        exact (hbase.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
          (by norm_num))).trans (by linarith)
  -- Step 2: Establish integrability and evaluate/bound the integrals of `φ₁`, `φ₂`, and `φ₃`.
  have hφ₁_eq : φ₁ = (Set.Iic c).indicator (fun _ ↦ (1 : ℝ)) := by ext u; simp [φ₁, Set.indicator]
  have hφ₁_int : IntegrableOn φ₁ (Set.Ioi 0) := by
    rw [hφ₁_eq, integrableOn_indicator_iff
      (measurableSet_Iic : MeasurableSet (Set.Iic c)).nullMeasurableSet, Set.Iic_inter_Ioi,
      integrableOn_const_iff]
    exact Or.inr measure_Ioc_lt_top
  have hφ₁_val : ∫ u in Set.Ioi (0 : ℝ), φ₁ u = c := by
    rw [hφ₁_eq, setIntegral_indicator (measurableSet_Iic : MeasurableSet (Set.Iic c)),
      Set.Ioi_inter_Iic, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hc,
      sub_zero]
  have hφ₂_int : IntegrableOn φ₂ (Set.Ioi 0) := by
    by_cases hM_pos : 0 < M
    · rw [show φ₂ = fun u ↦ 2 * Real.exp (-((a * M)⁻¹) * u ^ 2) by
        ext u; simp only [φ₂, hM_pos, ↓reduceIte]; congr 2; ring]
      exact (integrableOn_Ioi_exp_neg_mul_sq_iff.mpr (inv_pos.mpr (mul_pos ha hM_pos))).const_mul 2
    · rw [show φ₂ = fun _ ↦ (0 : ℝ) by ext u; simp [φ₂, hM_pos]]
      exact integrableOn_zero
  have hφ₂_val : ∫ u in Set.Ioi (0 : ℝ), φ₂ u ≤ 4 * Real.sqrt Real.pi * q * Real.sqrt (r * E) := by
    by_cases hM_pos : 0 < M
    · rw [show φ₂ = fun u ↦ 2 * Real.exp (-((a * M)⁻¹) * u ^ 2) by
        ext u; simp only [φ₂, hM_pos, ↓reduceIte]; congr 2; ring, integral_const_mul,
        integral_gaussian_Ioi (a * M)⁻¹, show 2 * (Real.sqrt (Real.pi / (a * M)⁻¹) / 2) =
          Real.sqrt (Real.pi * (a * M)) by rw [div_inv_eq_mul]; ring]
      calc Real.sqrt (Real.pi * (a * M)) ≤ Real.sqrt (Real.pi * (a * (2 * E))) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hME ha.le) Real.pi_pos.le)
        _ = 4 * Real.sqrt Real.pi * q * Real.sqrt (r * E) := by
            rw [show Real.pi * (a * (2 * E)) = (4 * q) ^ 2 * (Real.pi * (r * E)) by
              simp only [a]; ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
              Real.sqrt_mul Real.pi_pos.le]
            ring
    · rw [show φ₂ = fun _ ↦ (0 : ℝ) by ext u; simp [φ₂, hM_pos], integral_zero]
      positivity
  have hφ₃_eq : φ₃ = fun u ↦ 2 * Real.exp (-(a⁻¹) * u) := by ext u; simp only [φ₃]; congr 2; ring
  have hφ₃_int : IntegrableOn φ₃ (Set.Ioi 0) :=
    hφ₃_eq ▸ (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr ha)) 0).const_mul 2
  have hφ₃_val : ∫ u in Set.Ioi (0 : ℝ), φ₃ u = 16 * q ^ 2 * r := by
    rw [hφ₃_eq, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr ha)) 0,
      mul_zero, Real.exp_zero, neg_div_neg_eq, one_div, inv_inv]
    simp only [a]
    ring
  have hsum_int : IntegrableOn (fun u ↦ φ₁ u + φ₂ u + φ₃ u) (Set.Ioi 0) :=
    (hφ₁_int.add hφ₂_int).add hφ₃_int
  have hsum_val : ∫ u in Set.Ioi (0 : ℝ), (φ₁ u + φ₂ u + φ₃ u) ≤
      c + 4 * Real.sqrt Real.pi * q * Real.sqrt (r * E) + 16 * q ^ 2 * r := by
    have h1 := integral_add (hφ₁_int.add hφ₂_int) hφ₃_int
    have h2 := integral_add hφ₁_int hφ₂_int
    change ∫ u in Set.Ioi (0 : ℝ), ((φ₁ + φ₂) u + φ₃ u) ≤ _
    rw [h1]
    change (∫ u in Set.Ioi (0 : ℝ), (φ₁ u + φ₂ u)) + _ ≤ _
    rw [h2]
    linarith
  -- Step 3: Conclude by the layer-cake formula on `gPos = max g 0`.
  have hsum_nn : ∀ u, (0 : ℝ) ≤ φ₁ u + φ₂ u + φ₃ u := fun u ↦ by
    have h1 : (0 : ℝ) ≤ φ₁ u := by dsimp [φ₁]; split_ifs <;> norm_num
    have h2 : (0 : ℝ) ≤ φ₂ u := by dsimp [φ₂]; split_ifs <;> positivity
    linarith [show (0 : ℝ) ≤ φ₃ u by dsimp [φ₃]; positivity]
  have hlin : ∫⁻ ω, ENNReal.ofReal (gPos ω) ∂P ≤
      ENNReal.ofReal (∫ u in Set.Ioi (0 : ℝ), (φ₁ u + φ₂ u + φ₃ u)) := by
    rw [lintegral_eq_lintegral_meas_le P (Filter.Eventually.of_forall hgPos_nn)
        (hg_meas.max measurable_const).aemeasurable,
      ofReal_integral_eq_lintegral_ofReal hsum_int (Filter.Eventually.of_forall hsum_nn)]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal (hpt u hu)
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hgPos_nn)
    (hg_meas.max measurable_const).aestronglyMeasurable]
  exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin).trans_eq
    (ENNReal.toReal_ofReal (integral_nonneg hsum_nn))).trans hsum_val

private lemma exp_tail_exponent_le {E t M B q r : ℝ}
    (hE : 0 ≤ E) (ht : 0 ≤ t) (hM : 0 ≤ M) (hME : M ≤ 2 * E)
    (hB : 0 < B) (hq : 0 < q) (hr : 0 < r) :
    Real.exp (-((t + B) ^ 2) / (4 * q ^ 2 * r * (M + (t + B)))) ≤
      Real.exp (-(t ^ 2) / (8 * q ^ 2 * r * (E + t))) := by
  refine Real.exp_le_exp.mpr ?_
  rw [neg_div, neg_div, neg_le_neg_iff]
  by_cases hEt : E + t = 0
  · rw [show t = 0 by linarith]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_add]
    positivity
  · have : 0 < E + t := lt_of_le_of_ne (by linarith) (Ne.symm hEt)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : (t + B) ^ 2 * (8 * q ^ 2 * r * (E + t)) -
        t ^ 2 * (4 * q ^ 2 * r * (2 * E + (t + B))) = 4 * q ^ 2 * r *
          (4 * E * B * t + 2 * E * B ^ 2 + t ^ 3 + 3 * B * t ^ 2 + 2 * B ^ 2 * t) := by ring
    linarith [hdiff, mul_le_mul_of_nonneg_left (show 4 * q ^ 2 * r * (M + (t + B)) ≤
        4 * q ^ 2 * r * (2 * E + (t + B)) by gcongr) (sq_nonneg t),
      show 0 ≤ 4 * q ^ 2 * r * (4 * E * B * t + 2 * E * B ^ 2 + t ^ 3 + 3 * B * t ^ 2 +
        2 * B ^ 2 * t) by positivity]

private lemma abs_integral_sub_le_of_pos_neg_parts {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf_int : Integrable f P)
    {M B₀ : ℝ} (hIpos : ∫ x, max (f x - M) 0 ∂P ≤ B₀) (hIneg : ∫ x, max (M - f x) 0 ∂P ≤ B₀) :
    |∫ y, f y ∂P - M| ≤ B₀ := by
  have hsub_int : Integrable (fun x ↦ f x - M) P := hf_int.sub (integrable_const M)
  have hsplit : ∫ y, f y ∂P - M = ∫ x, max (f x - M) 0 ∂P - ∫ x, max (M - f x) 0 ∂P := by
    rw [← integral_sub hsub_int.pos_part (by simpa [neg_sub] using hsub_int.neg_part),
      show (fun x ↦ max (f x - M) 0 - max (M - f x) 0) = fun x ↦ f x - M from funext fun x ↦ by
        rcases le_total (f x) M with h | h <;> simp [sub_nonneg.mpr, sub_nonpos.mpr, h],
      integral_sub hf_int (integrable_const M), integral_const, probReal_univ, one_smul]
  rw [hsplit, abs_le]
  exact ⟨by linarith [integral_nonneg (μ := P) fun x ↦ le_max_right (f x - M) 0],
    by linarith [integral_nonneg (μ := P) fun x ↦ le_max_right (M - f x) 0]⟩

private lemma talagrand_expectation_core
    {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    {q r c : ℝ} (hq_pos : 0 < q) (hr_pos : 0 < r) (hc : 0 ≤ c) (hc_le : 2 * c ≤ q ^ 2 * r)
    (hf_diff : HasBoundedDifferences f (fun _ ↦ q))
    {ψ : ℝ → ℝ} (hcert : IsCertifiable f ψ) (hψ_eq : ∀ s, c ≤ s → 0 < s → ψ s = r * s)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real
        {x | t + 20 * q * Real.sqrt (r * ∫ y, f y ∂(Measure.pi μ)) + 64 * q ^ 2 * r <
          |f x - ∫ y, f y ∂(Measure.pi μ)|} ≤
      4 * Real.exp (-(t ^ 2) / (8 * q ^ 2 * r * (∫ y, f y ∂(Measure.pi μ) + t))) := by
  classical
  -- Step 1: Obtain integrability, a median `M` with `0 ≤ M ≤ 2 * E`, and Hamming-Lipschitzness.
  set P := Measure.pi μ
  set E : ℝ := ∫ y, f y ∂P
  have hf_int : Integrable f P := hf_diff.integrable μ hf_meas
  have hE_nn : 0 ≤ E := integral_nonneg hf_nn
  obtain ⟨M, hM⟩ := exists_isMedian P hf_meas
  obtain ⟨hM_nn, hME⟩ := nonneg_median_le_two_mul_integral hf_nn hf_int hM
  have hf_lip : ∀ x y, |f x - f y| ≤ q * (hammingDist x y : ℝ) :=
    fun x y ↦ hf_diff.abs_sub_le_mul_hammingDist x y
  -- Step 2: Median-centered upper and lower tail bounds from certifiable Talagrand.
  have hup_bound : ∀ u > 0, c ≤ M + u → P.real {x | M + u ≤ f x} ≤
      2 * Real.exp (-(u ^ 2) / (4 * q ^ 2 * r * (M + u))) := fun u hu hcMu ↦ by
    have hMu_pos : 0 < M + u := by linarith
    have hψ_val : ψ (M + u) = r * (M + u) := hψ_eq (M + u) hcMu hMu_pos
    have h1 := talagrand_certifiable_median_upper_tail μ hf_meas hq_pos hf_lip hcert hM hu.le
      (hψ_val ▸ mul_pos hr_pos hMu_pos)
    rw [hψ_val] at h1
    simpa [mul_assoc] using h1
  have hlo_bound : ∀ u > 0, c ≤ M → P.real {x | f x ≤ M - u} ≤
      2 * Real.exp (-(u ^ 2) / (4 * q ^ 2 * r * (M + u))) := fun u hu hcM ↦ by
    by_cases huM : u ≤ M
    · have hM_pos : 0 < M := lt_of_lt_of_le hu huM
      have hψ_val : ψ M = r * M := hψ_eq M hcM hM_pos
      have h1 := talagrand_certifiable_median_lower_tail μ hf_meas hq_pos hf_lip hcert hM
        hu.le (hψ_val ▸ mul_pos hr_pos hM_pos)
      rw [hψ_val] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg u) (by positivity)
        (by nlinarith [mul_pos (sq_pos_of_pos hq_pos) hr_pos])
    · push Not at huM
      rw [show {x | f x ≤ M - u} = ∅ from by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        linarith [hf_nn x], measureReal_empty]
      positivity
  -- Step 3: Integrate the upper and lower tails via layer-cake to bound the median–mean gap.
  have hIpos : ∫ x, max (f x - M) 0 ∂P ≤ 4 * Real.sqrt Real.pi * q * Real.sqrt (r * E) +
      (16 * q ^ 2 * r + c) := by
    have hup_tail : ∀ u > c, P.real {x | u ≤ f x - M} ≤
        2 * Real.exp (-(u ^ 2) / (4 * q ^ 2 * r * (M + u))) := fun u hu ↦ by
      simpa [show {x | u ≤ f x - M} = {x | M + u ≤ f x} by
        ext x; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith] using
        hup_bound u (by linarith) (by linarith)
    linarith [integral_pos_part_le_of_cert_tail (hf_meas.sub_const M) hq_pos hr_pos hM_nn hME hc
      hup_tail]
  have hIneg : ∫ x, max (M - f x) 0 ∂P ≤ 4 * Real.sqrt Real.pi * q * Real.sqrt (r * E) +
      (16 * q ^ 2 * r + c) := by
    by_cases hMc : M ≤ c
    · by_cases hc0 : c = 0
      · rw [show (fun x ↦ max (M - f x) 0) = fun _ ↦ (0 : ℝ) from funext fun x ↦ by
          have : M = 0 := by linarith
          simp [this, hf_nn x], integral_zero]
        positivity
      · have h1 := integral_mono ((integrable_const M).sub hf_int |>.pos_part) (integrable_const c)
          (fun x ↦ max_le (by change M - f x ≤ c; linarith [hf_nn x]) hc)
        change ∫ x, max (M - f x) 0 ∂P ≤ ∫ _x : ∀ i, α i, c ∂P at h1
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
        linarith [show 0 ≤ 4 * Real.sqrt Real.pi * q * Real.sqrt (r * E) + 16 * q ^ 2 * r by
          positivity]
    · push Not at hMc
      have hneg := integral_pos_part_le_of_cert_tail (P := P) (g := fun x ↦ M - f x)
        (measurable_const.sub hf_meas) hq_pos hr_pos hM_nn hME (E := E) le_rfl fun u hu ↦ by
          simpa [show {x | u ≤ M - f x} = {x | f x ≤ M - u} by
            ext x; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith] using
            hlo_bound u hu hMc.le
      linarith
  have hsqrt_pi_le : Real.sqrt Real.pi ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq zero_le_two).symm]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
  have hgap : |E - M| ≤ 8 * q * Real.sqrt (r * E) + (16 * q ^ 2 * r + c) := by
    have hmul : 4 * Real.sqrt Real.pi ≤ 8 := by linarith
    have hcoeff : 4 * Real.sqrt Real.pi * q * Real.sqrt (r * E) ≤ 8 * q * Real.sqrt (r * E) := by
      nlinarith [hmul, mul_nonneg hq_pos.le (Real.sqrt_nonneg (r * E))]
    exact (abs_integral_sub_le_of_pos_neg_parts hf_int hIpos hIneg).trans (by linarith)
  -- Step 4: Shift the deviation threshold from `E` to `M` and compare the tail exponents.
  set B : ℝ := 12 * q * Real.sqrt (r * E) + (48 * q ^ 2 * r - c)
  have hB_ge_c : c ≤ B := by linarith [show 0 ≤ 12 * q * Real.sqrt (r * E) by positivity]
  have hB_pos : 0 < B := by
    linarith [show 0 ≤ 12 * q * Real.sqrt (r * E) by positivity, show 0 < q ^ 2 * r by positivity]
  set u : ℝ := t + B
  have hu_pos : 0 < u := by linarith
  have hsub : {x | t + 20 * q * Real.sqrt (r * E) + 64 * q ^ 2 * r < |f x - E|} ⊆
      {x | u ≤ |f x - M|} := fun x hx ↦ by
    have htri := abs_sub_le (f x) M E
    rw [abs_sub_comm M E] at htri
    have hx' : t + 20 * q * Real.sqrt (r * E) + 64 * q ^ 2 * r < |f x - E| := hx
    change u ≤ |f x - M|
    linarith [hgap]
  have hunion : {x | u ≤ |f x - M|} ⊆ {x | M + u ≤ f x} ∪ {x | f x ≤ M - u} := fun x hx ↦
    (le_abs.mp (show u ≤ |f x - M| from hx)).imp (fun h ↦ show M + u ≤ f x by linarith)
      (fun h ↦ show f x ≤ M - u by linarith)
  have hup_u : P.real {x | M + u ≤ f x} ≤ 2 * Real.exp (-(u ^ 2) / (4 * q ^ 2 * r * (M + u))) :=
    hup_bound u hu_pos (by linarith)
  have hlo_u : P.real {x | f x ≤ M - u} ≤ 2 * Real.exp (-(u ^ 2) / (4 * q ^ 2 * r * (M + u))) := by
    by_cases hcM : c ≤ M
    · exact hlo_bound u hu_pos hcM
    · push Not at hcM
      rw [show {x | f x ≤ M - u} = ∅ from by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        linarith [hf_nn x], measureReal_empty]
      positivity
  calc P.real {x | t + 20 * q * Real.sqrt (r * E) + 64 * q ^ 2 * r < |f x - E|}
      ≤ P.real {x | u ≤ |f x - M|} := measureReal_mono hsub
    _ ≤ P.real ({x | M + u ≤ f x} ∪ {x | f x ≤ M - u}) := measureReal_mono hunion
    _ ≤ P.real {x | M + u ≤ f x} + P.real {x | f x ≤ M - u} := measureReal_union_le _ _
    _ ≤ 4 * Real.exp (-(u ^ 2) / (4 * q ^ 2 * r * (M + u))) := by linarith
    _ ≤ 4 * Real.exp (-(t ^ 2) / (8 * q ^ 2 * r * (E + t))) := mul_le_mul_of_nonneg_left
        (exp_tail_exponent_le hE_nn ht hM_nn hME hB_pos hq_pos hr_pos) (by norm_num)

end Helpers

/-! ### 3. Molloy–Reed Expectation-Centered Talagrand Inequality -/

section MolloyReedMain

/-- **Molloy–Reed expectation-centered two-sided Talagrand inequality**: if `f` on a finite
product of standard Borel probability spaces is measurable, nonnegative, has coordinatewise
bounded differences `q ≥ 0`, and every threshold `0 < s ≤ f x` is certifiable by at most `r * s`
coordinates (`r ≥ 0`), then for all `t ≥ 0`:
`P(|f - E[f]| > t + 20 * q * √(r * E[f]) + 64 * q ^ 2 * r) ≤
  4 * exp (-(t ^ 2) / (8 * q ^ 2 * r * (E[f] + t)))`. -/
theorem talagrand_expectation_two_sided
    {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hf_diff : HasBoundedDifferences f (fun _ ↦ q))
    (hf_cert : ∀ x (s : ℝ), 0 < s → s ≤ f x →
      ∃ J : Finset ι, (J.card : ℝ) ≤ r * s ∧ ∀ y : ∀ i, α i, (∀ i ∈ J, y i = x i) → s ≤ f y)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real
        {x | t + 20 * q * Real.sqrt (r * ∫ y, f y ∂(Measure.pi μ)) + 64 * q ^ 2 * r <
          |f x - ∫ y, f y ∂(Measure.pi μ)|} ≤
      4 * Real.exp (-(t ^ 2) / (8 * q ^ 2 * r * (∫ y, f y ∂(Measure.pi μ) + t))) := by
  rcases hq.eq_or_lt with rfl | hq_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
      div_zero, Real.exp_zero, mul_one]
    exact measureReal_le_one.trans (by norm_num)
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp only [mul_zero, zero_mul, div_zero, Real.exp_zero, mul_one]
    exact measureReal_le_one.trans (by norm_num)
  let ψ : ℝ → ℝ := fun s ↦ if s ≤ 0 then 0 else r * s
  have hcert : IsCertifiable f ψ := (isCertifiable_iff f ψ).mpr fun x s hs ↦ by
    by_cases hs0 : s ≤ 0
    · exact ⟨∅, by simp [ψ, hs0], fun y _ ↦ hs0.trans (hf_nn y)⟩
    · push Not at hs0
      obtain ⟨J, hJ_card, hJ_spec⟩ := hf_cert x s hs0 hs
      exact ⟨J, by simp [ψ, not_le.mpr hs0, hJ_card], hJ_spec⟩
  exact talagrand_expectation_core μ hf_meas hf_nn hq_pos hr_pos le_rfl
    (by simp only [mul_zero]; positivity) hf_diff hcert
    (fun s _ hs_pos ↦ by simp [ψ, not_le.mpr hs_pos]) ht

/-- **Molloy–Reed expectation-centered two-sided Talagrand inequality for `ℕ`-valued observables**:
when `fNat : (∀ i, α i) → ℕ` has `q`-bounded differences (`1 ≤ q`) and every integer threshold
`k ≤ fNat x` is certifiable by at most `r₀ * k` coordinates (`1 ≤ r₀`), the Molloy–Reed bound
holds with `r = (2 * r₀ : ℝ)`. -/
theorem talagrand_expectation_two_sided_nat
    {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {fNat : (∀ i, α i) → ℕ} (hf_meas : Measurable (fun x ↦ (fNat x : ℝ)))
    {q : ℝ} {r₀ : ℕ} (hq : 1 ≤ q) (hr₀ : 1 ≤ r₀)
    (hf_diff : HasBoundedDifferences (fun x ↦ (fNat x : ℝ)) (fun _ ↦ q))
    (hf_cert : ∀ x (k : ℕ), k ≤ fNat x →
      ∃ J : Finset ι, J.card ≤ r₀ * k ∧ ∀ y : ∀ i, α i, (∀ i ∈ J, y i = x i) → k ≤ fNat y)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real
        {x | t + 20 * q * Real.sqrt ((2 * r₀ : ℝ) * ∫ y, (fNat y : ℝ) ∂(Measure.pi μ)) +
            64 * q ^ 2 * (2 * r₀ : ℝ) <
          |(fNat x : ℝ) - ∫ y, (fNat y : ℝ) ∂(Measure.pi μ)|} ≤
      4 * Real.exp (-(t ^ 2) /
        (8 * q ^ 2 * (2 * r₀ : ℝ) * (∫ y, (fNat y : ℝ) ∂(Measure.pi μ) + t))) := by
  let f : (∀ i, α i) → ℝ := fun x ↦ (fNat x : ℝ); set r : ℝ := (2 * r₀ : ℝ)
  have hq_pos : 0 < q := by linarith
  have hr₀_real : (1 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr₀
  have hr_ge_two : 2 ≤ r := by simp only [r]; linarith
  have hq2r_ge_two : 2 ≤ q ^ 2 * r := by nlinarith [hr_ge_two, sq_nonneg q]
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ Nat.cast_nonneg (fNat x)
  let ψ : ℝ → ℝ := fun s ↦ if s ≤ 0 then 0 else if s < 1 then (r₀ : ℝ) else r * s
  have hcert : IsCertifiable f ψ := (isCertifiable_iff f ψ).mpr fun x s hs ↦ by
    by_cases hs0 : s ≤ 0
    · exact ⟨∅, by simp [ψ, hs0], fun y _ ↦ hs0.trans (hf_nn y)⟩
    · push Not at hs0
      by_cases hs1 : s < 1
      · have hfx_pos : 0 < fNat x := by
          by_contra h0; have hfx0 : fNat x = 0 := Nat.eq_zero_of_not_pos h0
          simp only [f, hfx0, Nat.cast_zero] at hs; linarith
        obtain ⟨J, hJ_card, hJ_spec⟩ := hf_cert x 1 hfx_pos
        exact ⟨J, by simp only [ψ, not_le.mpr hs0, hs1, ↓reduceIte]; exact_mod_cast
          (by simpa using hJ_card : J.card ≤ r₀), fun y hy ↦
            hs1.le.trans (show (1 : ℝ) ≤ (fNat y : ℝ) by exact_mod_cast hJ_spec y hy)⟩
      · push Not at hs1
        obtain ⟨J, hJ_card, hJ_spec⟩ := hf_cert x (Nat.ceil s) (Nat.ceil_le.mpr hs)
        refine ⟨J, ?_, fun y hy ↦ (Nat.le_ceil s).trans
          (show (Nat.ceil s : ℝ) ≤ (fNat y : ℝ) by exact_mod_cast hJ_spec y hy)⟩
        have hJ_real : (J.card : ℝ) ≤ (r₀ : ℝ) * (Nat.ceil s : ℝ) := by exact_mod_cast hJ_card
        have hle_rs : (J.card : ℝ) ≤ r * s := calc (J.card : ℝ)
            ≤ (r₀ : ℝ) * (Nat.ceil s : ℝ) := hJ_real
          _ ≤ (r₀ : ℝ) * (2 * s) := mul_le_mul_of_nonneg_left
              (by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ s)]) (by positivity)
          _ = r * s := by simp only [r]; ring
        simpa [ψ, not_le.mpr hs0, not_lt.mpr hs1] using hle_rs
  exact talagrand_expectation_core μ hf_meas hf_nn hq_pos (by linarith) zero_le_one (by linarith)
    hf_diff hcert (fun s hs1 hs_pos ↦ by simp [ψ, not_le.mpr hs_pos, not_lt.mpr hs1]) ht

end MolloyReedMain

/-! ### 4. Discrete Finite Product Wrappers -/

section DiscreteWrappers

/-- **Discrete finite-space Molloy–Reed Talagrand inequality**: wrapper over
`ProbabilityTheory.talagrand_expectation_two_sided` for finite discrete coordinate spaces. -/
theorem talagrand_expectation_two_sided_discrete
    {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, DiscreteMeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf_nn : ∀ x, 0 ≤ f x) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hf_diff : HasBoundedDifferences f (fun _ ↦ q))
    (hf_cert : ∀ x (s : ℝ), 0 < s → s ≤ f x →
      ∃ J : Finset ι, (J.card : ℝ) ≤ r * s ∧ ∀ y : ∀ i, α i, (∀ i ∈ J, y i = x i) → s ≤ f y)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | t + 20 * q * Real.sqrt (r * ∫ y, f y ∂(Measure.pi μ)) +
        64 * q ^ 2 * r < |f x - ∫ y, f y ∂(Measure.pi μ)|} ≤
      4 * Real.exp (-(t ^ 2) / (8 * q ^ 2 * r * (∫ y, f y ∂(Measure.pi μ) + t))) :=
  talagrand_expectation_two_sided μ (measurable_of_finite f) hf_nn hq hr hf_diff hf_cert ht

/-- **Discrete finite-space Molloy–Reed Talagrand inequality (`ℕ`-valued)**: wrapper over
`ProbabilityTheory.talagrand_expectation_two_sided_nat` for finite discrete coordinate spaces. -/
theorem talagrand_expectation_two_sided_nat_discrete
    {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, DiscreteMeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {fNat : (∀ i, α i) → ℕ} {q : ℝ} {r₀ : ℕ} (hq : 1 ≤ q) (hr₀ : 1 ≤ r₀)
    (hf_diff : HasBoundedDifferences (fun x ↦ (fNat x : ℝ)) (fun _ ↦ q))
    (hf_cert : ∀ x (k : ℕ), k ≤ fNat x →
      ∃ J : Finset ι, J.card ≤ r₀ * k ∧ ∀ y : ∀ i, α i, (∀ i ∈ J, y i = x i) → k ≤ fNat y)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real
        {x | t + 20 * q * Real.sqrt ((2 * r₀ : ℝ) * ∫ y, (fNat y : ℝ) ∂(Measure.pi μ)) +
            64 * q ^ 2 * (2 * r₀ : ℝ) <
          |(fNat x : ℝ) - ∫ y, (fNat y : ℝ) ∂(Measure.pi μ)|} ≤
      4 * Real.exp (-(t ^ 2) /
        (8 * q ^ 2 * (2 * r₀ : ℝ) * (∫ y, (fNat y : ℝ) ∂(Measure.pi μ) + t))) :=
  talagrand_expectation_two_sided_nat μ (measurable_of_finite _) hq hr₀ hf_diff hf_cert ht

end DiscreteWrappers

/-! ### 5. Sharpness Counterexamples -/

section WitnessesAndSharpness

private lemma isProbabilityMeasure_boolBit_mr : IsProbabilityMeasure
    ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
  ⟨by simp [ENNReal.inv_two_add_inv_two]⟩

private lemma isProbabilityMeasure_uniformBoolProd_mr (n : ℕ) :
    IsProbabilityMeasure (uniformBoolProdMeasure n) := by
  have := isProbabilityMeasure_boolBit_mr; rw [uniformBoolProdMeasure_def]
  exact Measure.pi.instIsProbabilityMeasure _

private lemma uniformBoolProdMeasure_singleton (n : ℕ) (x : Fin n → Bool) :
    uniformBoolProdMeasure n {x} = ((1 / 2 : ℝ≥0∞)) ^ n := by
  have := isProbabilityMeasure_boolBit_mr
  rw [uniformBoolProdMeasure_def, show ({x} : Set (Fin n → Bool)) = Set.univ.pi (fun i ↦ {x i}) by
    ext y; simp [funext_iff], Measure.pi_pi]
  have hterm : ∀ i : Fin n, ((1 / 2 : ℝ≥0∞) • Measure.dirac true +
      (1 / 2 : ℝ≥0∞) • Measure.dirac false) {x i} = 1 / 2 := fun i ↦ by
    cases x i <;> simp [Measure.dirac_apply' _ (measurableSet_singleton _)]
  simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma integral_uniformBoolProdMeasure (n : ℕ) (h : (Fin n → Bool) → ℝ) :
    ∫ x, h x ∂(uniformBoolProdMeasure n) = ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, h x := by
  have := isProbabilityMeasure_uniformBoolProd_mr n
  rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Measure.real, uniformBoolProdMeasure_singleton, ENNReal.toReal_pow,
    show (1 / 2 : ℝ≥0∞).toReal = (2 : ℝ)⁻¹ by simp, inv_pow, smul_eq_mul]

private lemma uniformBoolProdMeasure_real_finset_mr (n : ℕ) (S : Finset (Fin n → Bool)) :
    (uniformBoolProdMeasure n).real (S : Set (Fin n → Bool)) = (S.card : ℝ) / (2 : ℝ) ^ n := by
  have := isProbabilityMeasure_boolBit_mr
  have hmeas : (uniformBoolProdMeasure n) (S : Set (Fin n → Bool)) =
      (S.card : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞)) ^ n := by
    rw [show (S : Set (Fin n → Bool)) = ⋃ x ∈ S, {x} by ext y; simp, measure_biUnion_finset
      (fun _ _ _ _ hxy ↦ Set.disjoint_singleton.mpr hxy) (fun x _ ↦ measurableSet_singleton x)]
    simp_rw [uniformBoolProdMeasure_singleton, Finset.sum_const, nsmul_eq_mul]
  rw [Measure.real, hmeas, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    show (1 / 2 : ℝ≥0∞).toReal = 1 / 2 by simp, one_div, inv_pow, div_eq_mul_inv]

private lemma hasBoundedDifferences_card_true (n : ℕ) :
    HasBoundedDifferences (fun x : Fin n → Bool ↦ (#{i : Fin n | x i = true} : ℝ)) (fun _ ↦ 1) := by
  rw [hasBoundedDifferences_iff]; intro i x x' hxx'
  have hdiff : ∀ (u v : Fin n → Bool), (∀ j, j ≠ i → u j = v j) →
      (#{j : Fin n | u j = true} : ℝ) ≤ (#{j : Fin n | v j = true} : ℝ) + 1 := fun u v huv ↦ by
    exact_mod_cast (Finset.card_le_card fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hj ⊢
      exact if hji : j = i then Or.inl hji else Or.inr (by rw [← huv j hji]; exact hj)).trans
      (Finset.card_insert_le _ _)
  rw [abs_le]; exact ⟨by linarith [hdiff x' x fun j hj ↦ (hxx' j hj).symm],
    by linarith [hdiff x x' hxx']⟩

/-- **Sharpness counterexample 1 (bounded differences cannot be omitted)**: on `Fin 1 → Bool`
under `uniformBoolProdMeasure 1`, the `1`-certifiable nonnegative function
`f x = if x 0 then 40001 else 1` violates the Molloy–Reed tail bound at `(q, r, t) = (1, 1, 10000)`
when `HasBoundedDifferences` is dropped. -/
theorem exists_certifiable_not_boundedDifferences_violates_talagrand :
    ∃ (f : (Fin 1 → Bool) → ℝ), (∀ x, 0 ≤ f x) ∧
      (∀ x (s : ℝ), 0 < s → s ≤ f x → ∃ J : Finset (Fin 1), (J.card : ℝ) ≤ 1 * s ∧
        ∀ y : Fin 1 → Bool, (∀ i ∈ J, y i = x i) → s ≤ f y) ∧
      ¬ HasBoundedDifferences f (fun _ ↦ 1) ∧
      4 * Real.exp (-((10000 : ℝ) ^ 2) /
          (8 * 1 ^ 2 * 1 * (∫ y, f y ∂(uniformBoolProdMeasure 1) + 10000))) <
        (uniformBoolProdMeasure 1).real
          {x | 10000 + 20 * 1 * Real.sqrt (1 * ∫ y, f y ∂(uniformBoolProdMeasure 1)) +
              64 * 1 ^ 2 * 1 <
            |f x - ∫ y, f y ∂(uniformBoolProdMeasure 1)|} := by
  have := isProbabilityMeasure_boolBit_mr; have := isProbabilityMeasure_uniformBoolProd_mr 1
  let f : (Fin 1 → Bool) → ℝ := fun x ↦ if x 0 then 40001 else 1
  refine ⟨f, fun x ↦ by dsimp [f]; split_ifs <;> norm_num, ?_, ?_, ?_⟩
  · intro x s hs hsf; by_cases hs1 : s ≤ 1
    · exact ⟨∅, by simp [hs.le], fun y _ ↦ hs1.trans (by dsimp [f]; split_ifs <;> norm_num)⟩
    · push Not at hs1
      have hx0 : x 0 = true := by by_contra h; dsimp only [f] at hsf; simp [h] at hsf; linarith
      refine ⟨{0}, by simp; linarith, fun y hy ↦ ?_⟩
      have hy0 : y 0 = true := (hy 0 (Finset.mem_singleton_self 0)).trans hx0
      dsimp only [f] at hsf ⊢; simp only [hy0, hx0, ↓reduceIte] at hsf ⊢; exact hsf
  · intro hbd; rw [hasBoundedDifferences_iff] at hbd
    have h0 := hbd 0 (fun _ ↦ true) (fun _ ↦ false) fun j hj ↦ absurd (Fin.eq_zero j) hj
    simp only [f, ↓reduceIte, Bool.false_eq_true] at h0; norm_num at h0
  · have hE : ∫ y, f y ∂(uniformBoolProdMeasure 1) = 20001 := by
      rw [integral_uniformBoolProdMeasure, Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _
        (fun b ↦ if b then (40001 : ℝ) else 1) (fun x ↦ by simp [f, Equiv.funUnique]),
        Fintype.sum_bool]; norm_num
    have hsqrt : Real.sqrt (1 * (20001 : ℝ)) < 142 := by
      rw [one_mul, Real.sqrt_lt' (by norm_num)]; norm_num
    have huniv : {x : Fin 1 → Bool | (10000 : ℝ) + 20 * 1 * Real.sqrt (1 * 20001) +
        64 * 1 ^ 2 * 1 < |f x - 20001|} = Set.univ := Set.eq_univ_of_forall fun x ↦ by
      change (10000 : ℝ) + 20 * 1 * Real.sqrt (1 * 20001) + 64 * 1 ^ 2 * 1 < |f x - 20001|
      have habs : |f x - 20001| = 20000 := by cases hx0 : x 0 <;> simp [f, hx0] <;> norm_num
      linarith
    rw [hE, huniv, probReal_univ, show -((10000 : ℝ) ^ 2) / (8 * 1 ^ 2 * 1 * (20001 + 10000)) =
      -((10000 : ℝ) ^ 2 / (8 * 1 ^ 2 * 1 * (20001 + 10000))) by ring, Real.exp_neg,
      ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp ((10000 : ℝ) ^ 2 / (8 * 1 ^ 2 * 1 * (20001 + 10000))),
      show (4 : ℝ) ≤ (10000 : ℝ) ^ 2 / (8 * 1 ^ 2 * 1 * (20001 + 10000)) by norm_num]

private noncomputable def centeredBoolSum (n : ℕ) (x : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, if x i then (1 / 2 : ℝ) else (-1 / 2 : ℝ)

private lemma centeredBoolSum_eq_card_sub {m : ℕ} (x : Fin (2 * m) → Bool) :
    centeredBoolSum (2 * m) x = (#{i : Fin (2 * m) | x i = true} : ℝ) - m := by
  have hterm : ∀ i : Fin (2 * m), (if x i then (1 / 2 : ℝ) else -1 / 2) =
      (if x i then (1 : ℝ) else 0) - 1 / 2 := fun i ↦ by cases x i <;> norm_num
  simp_rw [centeredBoolSum, hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; push_cast; ring

private lemma sum_centeredBoolSum_sq_and_pow_four (n : ℕ) :
    (∑ x : Fin n → Bool, centeredBoolSum n x ^ 2 = (2 : ℝ) ^ n * ((n : ℝ) / 4)) ∧
    (∑ x : Fin n → Bool, centeredBoolSum n x ^ 4 ≤ (2 : ℝ) ^ n * (3 * (n : ℝ) ^ 2 / 16)) := by
  induction n with
  | zero => simp [centeredBoolSum]
  | succ n ih =>
    have ht : ∀ x : Fin n → Bool, centeredBoolSum (n + 1) (Fin.insertNth 0 true x) =
        1 / 2 + centeredBoolSum n x := fun x ↦ by simp [centeredBoolSum, Fin.sum_univ_succAbove _ 0]
    have hf : ∀ x : Fin n → Bool, centeredBoolSum (n + 1) (Fin.insertNth 0 false x) =
        -1 / 2 + centeredBoolSum n x := fun x ↦ by
      simp [centeredBoolSum, Fin.sum_univ_succAbove _ 0]
    have hsplit : ∀ h : (Fin (n + 1) → Bool) → ℝ, ∑ x : Fin (n + 1) → Bool, h x =
        ∑ x : Fin n → Bool, (h (Fin.insertNth 0 true x) + h (Fin.insertNth 0 false x)) := fun h ↦ by
      rw [Fintype.sum_equiv (Fin.insertNthEquiv (fun _ ↦ Bool) 0).symm _
        (fun p : Bool × (Fin n → Bool) ↦ h (Fin.insertNth 0 p.1 p.2)) (fun x ↦
          congrArg h ((Fin.insertNthEquiv (fun _ ↦ Bool) 0).apply_symm_apply x).symm),
        Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    refine ⟨?_, ?_⟩
    · rw [hsplit (fun x ↦ centeredBoolSum (n + 1) x ^ 2)]
      simp_rw [ht, hf, show ∀ s : ℝ, ((1 / 2 : ℝ) + s) ^ 2 + (-1 / 2 + s) ^ 2 = 2 * s ^ 2 + 1 / 2
        from fun s ↦ by ring, Finset.sum_add_distrib, ← Finset.mul_sum, ih.1, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    · rw [hsplit (fun x ↦ centeredBoolSum (n + 1) x ^ 4)]
      simp_rw [ht, hf, show ∀ s : ℝ, ((1 / 2 : ℝ) + s) ^ 4 + (-1 / 2 + s) ^ 4 =
        2 * s ^ 4 + 3 * s ^ 2 + 1 / 8 from fun s ↦ by ring, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]; push_cast
      have hdiff : (2 : ℝ) ^ (n + 1) * (3 * ((n : ℝ) + 1) ^ 2 / 16) -
          (2 * ((2 : ℝ) ^ n * (3 * (n : ℝ) ^ 2 / 16)) +
            3 * ((2 : ℝ) ^ n * ((n : ℝ) / 4)) + (2 : ℝ) ^ n * (1 / 8)) = (2 : ℝ) ^ n / 4 := by
        rw [pow_succ]; ring
      nlinarith [ih.1, ih.2, show (0 : ℝ) ≤ (2 : ℝ) ^ n / 4 by positivity]

private def flipBoolTuple (n : ℕ) : (Fin n → Bool) ≃ (Fin n → Bool) :=
  ⟨fun x i ↦ !(x i), fun x i ↦ !(x i),
    fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩

private lemma centeredBoolSum_flipBoolTuple (n : ℕ) (x : Fin n → Bool) :
    centeredBoolSum n (flipBoolTuple n x) = -centeredBoolSum n x := by
  simp only [centeredBoolSum, flipBoolTuple, Equiv.coe_fn_mk, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases Bool.eq_false_or_eq_true (x i) with h | h <;> simp [h] <;> norm_num

private lemma integral_abs_centeredBoolSum_ge {m : ℕ} (hm : 0 < m) :
    (m : ℝ) / (4 * Real.sqrt (3 * (m : ℝ))) ≤
      ∫ x, |centeredBoolSum (2 * m) x| ∂(uniformBoolProdMeasure (2 * m)) := by
  let n : ℕ := 2 * m
  have := isProbabilityMeasure_boolBit_mr
  have := isProbabilityMeasure_uniformBoolProd_mr n
  let P := uniformBoolProdMeasure n
  let Y := centeredBoolSum n
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hY2 : ∫ x, Y x ^ 2 ∂P = (m : ℝ) / 2 := by
    rw [integral_uniformBoolProdMeasure, (sum_centeredBoolSum_sq_and_pow_four n).1]
    field_simp [show (2 : ℝ) ^ n ≠ 0 by positivity]
    push_cast [n]
    ring
  have hY4 : ∫ x, Y x ^ 4 ∂P ≤ 3 * (m : ℝ) ^ 2 / 4 := by
    rw [integral_uniformBoolProdMeasure]
    calc ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, Y x ^ 4
        ≤ ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n * (3 * (n : ℝ) ^ 2 / 16)) :=
          mul_le_mul_of_nonneg_left (sum_centeredBoolSum_sq_and_pow_four n).2 (by positivity)
      _ = 3 * (m : ℝ) ^ 2 / 4 := by
          field_simp [show (2 : ℝ) ^ n ≠ 0 by positivity]
          push_cast [n]
          ring
  let c : ℝ := Real.sqrt (3 * (m : ℝ))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hc_sq : c ^ 2 = 3 * (m : ℝ) := Real.sq_sqrt (by linarith)
  have hY2_le : ∫ x, Y x ^ 2 ∂P ≤ c * ∫ x, |Y x| ∂P + (∫ x, Y x ^ 4 ∂P) / c ^ 2 := by
    have hmono : ∫ x, Y x ^ 2 ∂P ≤ ∫ x, (c * |Y x| + Y x ^ 4 / c ^ 2) ∂P :=
      integral_mono Integrable.of_finite (((Integrable.of_finite :
        Integrable (fun x ↦ |Y x|) P).const_mul c).add
        (Integrable.of_finite : Integrable (fun x ↦ Y x ^ 4 / c ^ 2) P)) fun x ↦ by
        by_cases hxc : |Y x| ≤ c
        · have h1 : Y x ^ 2 ≤ c * |Y x| := by
            rw [← sq_abs (Y x), pow_two]
            exact mul_le_mul_of_nonneg_right hxc (abs_nonneg _)
          linarith [show 0 ≤ Y x ^ 4 / c ^ 2 by positivity]
        · have hdiv : 1 ≤ Y x ^ 2 / c ^ 2 := (one_le_div (sq_pos_of_pos hc_pos)).mpr
            (by rw [← sq_abs (Y x)]; exact pow_le_pow_left₀ hc_pos.le (le_of_not_ge hxc) 2)
          have h2 : Y x ^ 2 ≤ Y x ^ 4 / c ^ 2 := calc Y x ^ 2 = Y x ^ 2 * 1 := (mul_one _).symm
            _ ≤ Y x ^ 2 * (Y x ^ 2 / c ^ 2) := mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
            _ = Y x ^ 4 / c ^ 2 := by ring
          linarith [mul_nonneg hc_pos.le (abs_nonneg (Y x))]
    have hadd := integral_add ((Integrable.of_finite : Integrable (fun x ↦ |Y x|) P).const_mul c)
      (Integrable.of_finite : Integrable (fun x ↦ Y x ^ 4 / c ^ 2) P)
    change ∫ x, (c * |Y x| + Y x ^ 4 / c ^ 2) ∂P = _ at hadd
    rw [hadd, integral_const_mul, integral_div] at hmono
    exact hmono
  have h3 : (∫ x, Y x ^ 4 ∂P) / c ^ 2 ≤ (m : ℝ) / 4 := by
    rw [div_le_iff₀ (sq_pos_of_pos hc_pos), hc_sq]
    linarith
  rw [div_le_iff₀ (by positivity)]
  linarith

private lemma prob_centeredBoolSum_nonpos_ge_half (n : ℕ) :
    1 / 2 ≤ (uniformBoolProdMeasure n).real {x | centeredBoolSum n x ≤ 0} := by
  have := isProbabilityMeasure_boolBit_mr
  have := isProbabilityMeasure_uniformBoolProd_mr n
  let P := uniformBoolProdMeasure n
  let Y := centeredBoolSum n
  have hcard_eq : (Finset.univ.filter fun x : Fin n → Bool ↦ 0 ≤ Y x).card =
      (Finset.univ.filter fun x : Fin n → Bool ↦ Y x ≤ 0).card := Finset.card_bij
    (fun x _ ↦ flipBoolTuple n x)
    (fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Y,
        centeredBoolSum_flipBoolTuple] at hx ⊢
      linarith)
    (fun _ _ _ _ h ↦ (flipBoolTuple n).injective h)
    (fun y hy ↦ ⟨flipBoolTuple n y, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Y,
        centeredBoolSum_flipBoolTuple] at hy ⊢
      linarith,
      (flipBoolTuple n).apply_symm_apply y⟩)
  have hsymm : P.real {x | 0 ≤ Y x} = P.real {x | Y x ≤ 0} := by
    rw [show {x : Fin n → Bool | 0 ≤ Y x} = ((Finset.univ.filter fun x : Fin n → Bool ↦
        0 ≤ Y x) : Set _) by ext x; simp, show {x : Fin n → Bool | Y x ≤ 0} =
        ((Finset.univ.filter fun x : Fin n → Bool ↦ Y x ≤ 0) : Set _) by ext x; simp,
      uniformBoolProdMeasure_real_finset_mr, uniformBoolProdMeasure_real_finset_mr, hcard_eq]
  have h1 : P.real Set.univ ≤ P.real {x | Y x ≤ 0} + P.real {x | 0 ≤ Y x} :=
    (measureReal_mono fun x _ ↦ by simp [le_total (Y x) 0]).trans (measureReal_union_le _ _)
  rw [probReal_univ] at h1
  linarith

private lemma not_certifiable_counterexample_of_le {m : ℕ} (hm : 10 ^ 12 ≤ m) :
    let n : ℕ := 2 * m; let f : (Fin n → Bool) → ℝ := fun x ↦ max 0 (centeredBoolSum n x)
    0 < n ∧ Measurable f ∧ (∀ x, 0 ≤ f x) ∧ HasBoundedDifferences f (fun _ ↦ 1) ∧ ∃ t ≥ 0,
      4 * Real.exp (-(t ^ 2) / (8 * 1 ^ 2 * 1 * (∫ y, f y ∂(uniformBoolProdMeasure n) + t))) <
        (uniformBoolProdMeasure n).real
          {x | t + 20 * 1 * Real.sqrt (1 * ∫ y, f y ∂(uniformBoolProdMeasure n)) +
              64 * 1 ^ 2 * 1 < |f x - ∫ y, f y ∂(uniformBoolProdMeasure n)|} := by
  let n : ℕ := 2 * m
  have hn_pos : 0 < n := by omega
  have := isProbabilityMeasure_boolBit_mr
  have := isProbabilityMeasure_uniformBoolProd_mr n
  let P := uniformBoolProdMeasure n
  let Y := centeredBoolSum n
  let f := fun x ↦ max 0 (Y x)
  -- Step 1: Verify `1`-bounded differences for `f = max 0 Y`.
  have hf_diff : HasBoundedDifferences f (fun _ ↦ 1) := by
    rw [hasBoundedDifferences_iff]
    intro i x x' hxx'
    have hcard := hasBoundedDifferences_card_true n
    rw [hasBoundedDifferences_iff] at hcard
    have hlip : |max 0 (Y x) - max 0 (Y x')| ≤ |Y x - Y x'| := by
      simpa [max_comm] using abs_max_sub_max_le_abs (Y x) (Y x') 0
    exact hlip.trans (by simpa [Y, n, centeredBoolSum_eq_card_sub] using hcard i x x' hxx')
  -- Step 2: Lower-bound `E[f] = E[|Y|] / 2 ≥ 62500` via sign-flip symmetry and the L¹ bound.
  have hm_real : (10 : ℝ) ^ 12 ≤ (m : ℝ) := by exact_mod_cast hm
  have hE_half : 2 * ∫ x, f x ∂P = ∫ x, |Y x| ∂P := by
    have hflip_int : ∫ x, max (0 : ℝ) (-Y x) ∂P = ∫ x, f x ∂P := by
      rw [integral_uniformBoolProdMeasure, integral_uniformBoolProdMeasure,
        show ∑ x : Fin n → Bool, max (0 : ℝ) (-Y x) = ∑ x : Fin n → Bool, f (flipBoolTuple n x)
          from Finset.sum_congr rfl fun x _ ↦ by simp [f, Y, centeredBoolSum_flipBoolTuple],
        Equiv.sum_comp (flipBoolTuple n) f]
    rw [show 2 * ∫ x, f x ∂P = ∫ x, f x ∂P + ∫ x, max (0 : ℝ) (-Y x) ∂P by rw [hflip_int]; ring,
      ← integral_add Integrable.of_finite Integrable.of_finite]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp [f]; rcases le_total (Y x) 0 with h | h <;> simp [abs_of_nonpos, abs_of_nonneg, h])
  have hE_lb : (62500 : ℝ) ≤ ∫ x, f x ∂P := by
    let c : ℝ := Real.sqrt (3 * (m : ℝ))
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
    have hc_sq : c ^ 2 = 3 * (m : ℝ) := Real.sq_sqrt (by linarith)
    have habsY_lb : (m : ℝ) / (4 * c) ≤ ∫ x, |Y x| ∂P :=
      integral_abs_centeredBoolSum_ge (by omega)
    have h1 : (500000 * c) ^ 2 ≤ (m : ℝ) ^ 2 := by nlinarith [hc_sq]
    have h2 : 500000 * c ≤ (m : ℝ) := by
      nlinarith [h1, show 0 ≤ (m : ℝ) + 500000 * c by positivity]
    have h3 : (62500 : ℝ) ≤ (m : ℝ) / (8 * c) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith [show (m : ℝ) / (8 * c) = (1 / 2) * ((m : ℝ) / (4 * c)) by ring, habsY_lb, hE_half]
  -- Step 3: At `t = E[f] / 2`, `{Y ≤ 0}` has mass `≥ 1 / 2` while the tail bound is `< 1 / 2`.
  let E : ℝ := ∫ y, f y ∂P
  let t : ℝ := E / 2
  refine ⟨hn_pos, measurable_of_finite f, fun _ ↦ le_max_left _ _, hf_diff, t, by positivity, ?_⟩
  have hsqrtE : 20 * Real.sqrt E + 64 < E / 2 := by
    have h20 : (20 * Real.sqrt E) ^ 2 = 400 * E := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      ring
    nlinarith [Real.sqrt_nonneg E, show (20 * Real.sqrt E) ^ 2 < (E / 2 - 64) ^ 2 by nlinarith]
  have hprob_lb : (1 / 2 : ℝ) ≤ P.real {x | t + 20 * 1 * Real.sqrt (1 * E) +
      64 * 1 ^ 2 * 1 < |f x - E|} :=
    (prob_centeredBoolSum_nonpos_ge_half n).trans (measureReal_mono fun x hx ↦ by
      change t + 20 * 1 * Real.sqrt (1 * E) + 64 * 1 ^ 2 * 1 < |f x - E|
      rw [show f x = 0 from max_eq_left hx, zero_sub, abs_neg, abs_of_nonneg (by linarith)]
      simp only [one_mul, one_pow, mul_one, t]
      linarith [hsqrtE])
  have hexp_lt : 4 * Real.exp (-(t ^ 2) / (8 * 1 ^ 2 * 1 * (E + t))) < 1 / 2 := by
    have hexp_gt : (8 : ℝ) < Real.exp (t ^ 2 / (8 * 1 ^ 2 * 1 * (E + t))) := by
      rw [show t ^ 2 / (8 * 1 ^ 2 * 1 * (E + t)) = E / 48 by
        simp only [t]; field_simp [show (0 : ℝ) < E by linarith]; ring]
      linarith [Real.add_one_le_exp (E / 48)]
    rw [show -(t ^ 2) / (8 * 1 ^ 2 * 1 * (E + t)) = -(t ^ 2 / (8 * 1 ^ 2 * 1 * (E + t))) by ring,
      Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith
  exact hexp_lt.trans_le hprob_lb

/-- **Sharpness counterexample 2 (certifiability cannot be omitted)**: there exist `n > 0`
(`n = 2 * 10^12`) and a measurable nonnegative `1`-bounded-differences observable
`f x = max 0 (#{i | x i = true} - n / 2)` on `(Fin n → Bool, uniformBoolProdMeasure n)` that
violates the Molloy–Reed tail bound at `(q, r, t) = (1, 1, E[f] / 2)` when certifiability is
dropped. -/
theorem exists_boundedDifferences_not_certifiable_violates_talagrand :
    ∃ (n : ℕ) (_ : 0 < n) (f : (Fin n → Bool) → ℝ),
      Measurable f ∧ (∀ x, 0 ≤ f x) ∧ HasBoundedDifferences f (fun _ ↦ 1) ∧
      ∃ t ≥ 0, 4 * Real.exp (-(t ^ 2) /
          (8 * 1 ^ 2 * 1 * (∫ y, f y ∂(uniformBoolProdMeasure n) + t))) <
        (uniformBoolProdMeasure n).real {x | t + 20 * 1 * Real.sqrt
          (1 * ∫ y, f y ∂(uniformBoolProdMeasure n)) + 64 * 1 ^ 2 * 1 <
          |f x - ∫ y, f y ∂(uniformBoolProdMeasure n)|} := by
  obtain ⟨hn, hm, hnn, hbd, t, ht, hviol⟩ := not_certifiable_counterexample_of_le (m := 10 ^ 12)
    le_rfl
  exact ⟨2 * 10 ^ 12, hn, _, hm, hnn, hbd, t, ht, hviol⟩

end WitnessesAndSharpness

end ProbabilityTheory
