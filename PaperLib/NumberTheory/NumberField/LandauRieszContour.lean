module

public import PaperLib.NumberTheory.NumberField.LandauMellinIntegral
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.PartialZeta.Basic
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.PartialZeta.ModulusOne
public import TauCeti.NumberTheory.LFunctions.Hecke.Basic
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Count.Asymptotic

import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassAnalytic
import PaperLib.NumberTheory.ClassFieldHecke.HeckeIntegral
import PaperLib.NumberTheory.HeckeAnalytic.SecB_1
import PaperLib.NumberTheory.LSeries.PerronRiesz
import PaperLib.NumberTheory.NumberField.LandauAbelSummation
import TauCeti.Analysis.Contour.Residue.VerticalLineShift
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.NumberField.Global.RayClass.Count.TrivialModulus

/-!
# Perron–Riesz Contour Shifts for Ray-Class Ideal Counts

This module establishes the vertical contour-shift identities for the Mellin–Riesz Gamma integral
and the ray-class Riesz sum used in Landau's ideal-counting theorem (Landau 1918, 1949;
Narkiewicz 1974) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `PaperLib.NumberField.norm_normCoeff_unitary_le_dedekind`: bounds the Dirichlet coefficients
  attached to any unitary ideal weight by `dedekindZetaCoeff`.
* `PaperLib.NumberField.landauMellinIntegral_sub_neg_half`: shifts the contour of the
  Mellin–Riesz Gamma integral `landauMellinIntegral ψ r (-1 / 2) y` rightwards to any
  `σ₀ ∈ (0, 1)` across the simple pole at `s = 0`.
* `PaperLib.NumberField.rieszSum_eq_contour_shift_neg_half`: applies Perron–Riesz inversion on
  `Re(s) = 2`, shifts the contour to `Re(s) = -1 / 2` across `s = 1` and `s = 0`, and
  interchanges the dual Dirichlet series with the vertical integral via Fubini's theorem.

## Main results

* `PaperLib.NumberField.norm_normCoeff_unitary_le_dedekind`
* `PaperLib.NumberField.landauMellinIntegral_sub_neg_half`
* `PaperLib.NumberField.rieszSum_eq_contour_shift_neg_half`

## References

* E. Landau, *Über Ideale und Primideale in Idealklassen*, Math. Z. 2 (1918), 52–154.
* E. Landau, *Einführung in die elementare und analytische Theorie der algebraischen Zahlen und
  der Ideale*, 2nd ed., Chelsea Publishing Co., New York, 1949.
* W. Narkiewicz, *Elementary and Analytic Theory of Algebraic Numbers*, Monografie Matematyczne
  57, PWN, Warsaw, 1974.
* Adrian Barquero-Sanchez, Jack Heimrath, Bernd Sing, Nicolás Sirolli, Caylee Spivey, et al.,
  *The distribution of $k$-free ideals in ray class groups*, arXiv:2608.13509 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Asymptotics Complex Filter HeckeAnalytic MeasureTheory PaperLib.ExponentialSum
  PaperLib.LSeries Real Set Topology
open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped BigOperators nonZeroDivisors NumberField

namespace PaperLib.NumberField

open _root_.LSeries (rieszDenom rieszDenom_def rieszDenom_eq_zero_iff norm_rieszDenom_ge_pow_abs_im
  perronRiesz_inversion)

/-! ### Contour integration helpers -/

section ContourHelpers

private lemma integrable_of_continuous_norm_le_rpow {f : ℝ → ℂ}
    (hcont : Continuous f) {T₀ C p : ℝ} (hT₀ : 1 ≤ T₀) (hp : p < -1)
    (hbd : ∀ t : ℝ, T₀ ≤ |t| → ‖f t‖ ≤ C * |t| ^ p) :
    Integrable f := by
  have hT₀_pos : 0 < T₀ := zero_lt_one.trans_le hT₀
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -T₀) (b := T₀)).exists_bound_of_continuousOn
    hcont.continuousOn
  let g (t : ℝ) : ℝ := if |t| ≤ T₀ then M else max C 0 * |t| ^ p
  have hg_Icc : IntegrableOn g (Set.Icc (-T₀) T₀) :=
    (continuousOn_const (c := M)).integrableOn_Icc.congr_fun
      (fun t ht ↦ by simp [g, abs_le.mpr ⟨ht.1, ht.2⟩]) measurableSet_Icc
  have hIoi : IntegrableOn (fun t : ℝ ↦ max C 0 * t ^ p) (Set.Ioi T₀) :=
    (integrableOn_Ioi_rpow_of_lt hp hT₀_pos).const_mul (max C 0)
  have hIio : IntegrableOn (fun t : ℝ ↦ max C 0 * |t| ^ p) (Set.Iio (-T₀)) := by
    have hcomp : IntegrableOn (fun t : ℝ ↦ max C 0 * (-t) ^ p) (Set.Iio (-T₀)) :=
      hIoi.comp_neg.mono_set fun t ht ↦ by
        rw [Set.mem_Iio] at ht; change T₀ < -t; linarith
    exact hcomp.congr_fun (fun t ht ↦ by
      rw [Set.mem_Iio] at ht; rw [abs_of_neg (by linarith)]) measurableSet_Iio
  have hIoi_abs : IntegrableOn (fun t : ℝ ↦ max C 0 * |t| ^ p) (Set.Ioi T₀) :=
    hIoi.congr_fun (fun t ht ↦ by rw [abs_of_pos (lt_trans hT₀_pos ht)]) measurableSet_Ioi
  have hcomp_eq : (Set.Icc (-T₀) T₀)ᶜ = Set.Iio (-T₀) ∪ Set.Ioi T₀ := by
    ext t
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
      not_and, not_le]
    constructor
    · intro h; by_cases ht : t < -T₀
      · exact Or.inl ht
      · exact Or.inr (h (le_of_not_gt ht))
    · rintro (h | h) h1
      · linarith
      · exact h
  have hg_compl : IntegrableOn g (Set.Icc (-T₀) T₀)ᶜ := by
    rw [hcomp_eq]
    refine (hIio.congr_fun (fun t ht ↦ ?_) measurableSet_Iio).union
      (hIoi_abs.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi)
    · rw [Set.mem_Iio] at ht
      have hlt : T₀ < |t| := by rw [abs_of_neg (by linarith)]; linarith
      simp [g, not_le.mpr hlt]
    · rw [Set.mem_Ioi] at ht
      have hlt : T₀ < |t| := by rw [abs_of_pos (lt_trans hT₀_pos ht)]; exact ht
      simp [g, not_le.mpr hlt]
  have hg_int : Integrable g := by
    rw [← integrableOn_univ, ← Set.union_compl_self (Set.Icc (-T₀) T₀)]
    exact hg_Icc.union hg_compl
  refine hg_int.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  dsimp only [g]
  split_ifs with ht
  · exact hM t (abs_le.mp ht)
  · have ht' : T₀ ≤ |t| := (not_le.mp ht).le
    exact (hbd t ht').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg t) _))

private lemma prod_Icc_one_eq_factorial (m : ℕ) : ∏ k ∈ Finset.Icc 1 m, k = m.factorial := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ, mul_comm]

private lemma analyticAt_rieszDenom (r : ℕ) (s : ℂ) : AnalyticAt ℂ (rieszDenom r) s := by
  have heq : rieszDenom r = ∏ j ∈ Finset.range (r + 1), (fun z : ℂ ↦ z + (j : ℂ)) := by
    ext z; rw [rieszDenom_def, Finset.prod_apply]
  rw [heq]
  exact Finset.analyticAt_prod _ fun _ _ ↦ analyticAt_id.add analyticAt_const

end ContourHelpers

/-! ### Mellin contour shift and Perron–Riesz shift to Re(s) = -1 / 2 -/

section ContourShift

private lemma rayClassLFunctionData_dual_gammaFactor_ne_zero
    {K : Type*} [Field K] [NumberField K] (ψ : PrimitiveRayClassCharacter K)
    {w : ℂ} (hw : 0 < w.re) :
    (rayClassLFunctionData ψ).dual.gammaFactor w ≠ 0 := by
  rw [AnalyticLFunctionData.gammaFactor_def]
  refine mul_ne_zero (Multiset.prod_ne_zero ?_) (Multiset.prod_ne_zero ?_)
  · rw [Multiset.mem_map]
    rintro ⟨μ, hμ, h0⟩
    rw [AnalyticLFunctionData.dual_gammaR, Multiset.mem_map] at hμ
    obtain ⟨μ₀, hμ₀, rfl⟩ := hμ
    rw [rayClassLFunctionData_gammaR, Multiset.mem_add, Multiset.mem_replicate,
      Multiset.mem_replicate] at hμ₀
    have hμ₀_re : 0 ≤ μ₀.re := by rcases hμ₀ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
    exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith only [hw, hμ₀_re]) h0
  · rw [Multiset.mem_map]
    rintro ⟨ν, hν, h0⟩
    rw [AnalyticLFunctionData.dual_gammaC, Multiset.mem_map] at hν
    obtain ⟨ν₀, hν₀, rfl⟩ := hν
    rw [rayClassLFunctionData_gammaC, Multiset.mem_replicate] at hν₀
    rw [hν₀.2, map_zero, add_zero] at h0
    rw [Complex.Gammaℂ_def] at h0
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl h2pi)))
      (Complex.Gamma_ne_zero_of_re_pos hw) h0

private lemma heckeLFunctionC_eq_rayClassLFunctionData_of_support_empty
    {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K} (hsupp : 𝔪.support = ∅)
    (χ : RayClassCharacter 𝔪) :
    heckeLFunctionC χ = lFunction (rayClassLFunctionData (PrimitiveRayClassCharacter.of χ)) := by
  rw [rayClassLFunctionData_lFunction_eq_heckeLFunctionC, heckeLFunctionC_def,
    heckeLFunctionC_def]
  set ψ := PrimitiveRayClassCharacter.of χ
  refine meromorphicContinuation_congr (E := ℂ) fun s hs ↦ ?_
  have h_ind := PrimitiveRayClassCharacter.induced_character_of χ
  have hL := RayClassCharacter.LSeries_induced (PrimitiveRayClassCharacter.conductor_of_dvd χ)
    ψ.character hs
  rw [h_ind, RayClassCharacter.eulerCorrection_eq_prod_support, hsupp, Finset.prod_empty,
    mul_one] at hL
  exact hL

private lemma heckeLFunctionC_one_eq_dedekindZetaC_of_support_empty
    {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K} (hsupp : 𝔪.support = ∅) :
    heckeLFunctionC (1 : RayClassCharacter 𝔪) = dedekindZetaC K := by
  rw [heckeLFunctionC_def, dedekindZetaC_def]
  refine meromorphicContinuation_congr (E := ℂ) fun s _ ↦ ?_
  rw [TauCeti.dedekindZeta_eq_LSeries_normCoeff_one K s]
  refine LSeries_congr (fun {n} _ ↦ ?_) s
  rw [normCoeff_eq_sum_absNormFiber, normCoeff_eq_sum_absNormFiber]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [UnitaryIdealWeight.toIdealArithmeticFunction_apply]
  have hIp : (I : Ideal (𝓞 K)).IsPrimeTo ↑𝔪.support :=
    Ideal.isPrimeTo_iff.mpr ⟨mem_nonZeroDivisors_iff_ne_zero.mp I.property,
      fun v hv ↦ by simp [hsupp] at hv⟩
  rw [RayClassCharacter.val_toUnitaryIdealWeight,
    RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _ hIp,
    RayClassCharacter.onIdeals_apply, MonoidHom.one_apply, Units.val_one]
  simp

private lemma support_eq_empty_of_dvd {K : Type*} [Field K] [NumberField K]
    {𝔪₁ 𝔪₂ : Modulus K} (hdvd : 𝔪₁ ∣ 𝔪₂) (h2 : 𝔪₂.support = ∅) :
    𝔪₁.support = ∅ := by
  ext v
  simp only [Finset.notMem_empty, iff_false]
  intro hv
  rw [Modulus.mem_support_iff] at hv
  have hv2 : v ∈ 𝔪₂.support :=
    (Modulus.mem_support_iff 𝔪₂ v).mpr (hv.trans (Modulus.dvd_iff.mp hdvd).1)
  simp [h2] at hv2

/-- Norm bound for the Dirichlet coefficients of an arbitrary unitary ideal weight against
`dedekindZetaCoeff K n`. -/
theorem norm_normCoeff_unitary_le_dedekind {K : Type*} [Field K] [NumberField K]
    (w : UnitaryIdealWeight K) (n : ℕ) :
    ‖(normCoeff K w.toIdealArithmeticFunction) n‖ ≤ (dedekindZetaCoeff K n : ℝ) := by
  refine (UnitaryIdealWeight.norm_normCoeff_le_norm_normCoeff_one K w n).trans ?_
  rw [normCoeff_one_apply]
  split_ifs <;> simp

private lemma lSeriesSummable_normCoeff_unitary_two {K : Type*} [Field K] [NumberField K]
    (w : UnitaryIdealWeight K) :
    LSeriesSummable (normCoeff K w.toIdealArithmeticFunction) (2 : ℂ) := by
  obtain ⟨C_K, _, hS⟩ := exists_sum_dedekindZetaCoeff_Icc_le K
  have htail := (abel_tsum_tail_rpow_neg_le (fun n ↦ Nat.cast_nonneg (dedekindZetaCoeff K n))
    hS (by norm_num : (1 : ℝ) < 2) le_rfl).1
  rw [LSeriesSummable, ← summable_norm_iff, ← summable_nat_add_iff 2]
  rw [← summable_nat_add_iff 2] at htail
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) htail
  have hn1 : 1 < n + 2 := by omega
  have hpos : (n + 2 : ℕ) ≠ 0 := by omega
  rw [LSeries.term_of_ne_zero hpos, norm_div, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos _),
    ite_eq_left_iff.mpr fun h ↦ absurd hn1 h, div_eq_mul_inv,
    show ((2 : ℂ)).re = 2 by norm_num,
    show ((n + 2 : ℕ) : ℝ) ^ (-2 : ℝ) = (((n + 2 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ by
      rw [Real.rpow_neg (Nat.cast_nonneg _)]]
  exact mul_le_mul_of_nonneg_right (norm_normCoeff_unitary_le_dedekind w (n + 2))
    (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma exists_strip_bound_heckeLFunctionC_neg_half_two
    {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K} (hsupp : 𝔪.support = ∅)
    (χ : RayClassCharacter 𝔪) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 2, ∀ t : ℝ, T₀ ≤ |t| →
        ‖heckeLFunctionC χ ((σ : ℂ) + (t : ℂ) * I)‖ ≤
          C * |t| ^ ((Module.finrank ℚ K : ℝ) + 1 / 4) := by
  set ψ := PrimitiveRayClassCharacter.of χ
  have hψ_supp : ψ.conductor.support = ∅ :=
    support_eq_empty_of_dvd (PrimitiveRayClassCharacter.conductor_of_dvd χ) hsupp
  have hL_eq : heckeLFunctionC χ = heckeLFunctionC ψ.character := by
    rw [heckeLFunctionC_eq_rayClassLFunctionData_of_support_empty hsupp χ,
      rayClassLFunctionData_lFunction_eq_heckeLFunctionC]
  have hd_nn : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  have h12 : ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ T₁ : ℝ, 1 ≤ T₁ ∧
      ∀ σ ∈ Set.Icc (1 : ℝ) 2, ∀ t : ℝ, T₁ ≤ |t| →
        ‖heckeLFunctionC ψ.character ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C₁ * |t| ^ (1 / 4 : ℝ) := by
    obtain ⟨C₁, hC₁, T₁, hT₁, hbd⟩ := AnalyticLFunctionData.exists_uniform_strip_bound_lFunction
      (rayClassLFunctionData_hasAverageCoefficientGrowth ψ)
      (rayClassLFunctionData_hasDirichletAgreement ψ)
      (rayClassLFunctionData_hasMeromorphicContinuation ψ)
      (rayClassLFunctionData_hasFunctionalEquation ψ)
      (rayClassLFunctionData_isFiniteOrder ψ)
      (rayClassLFunctionData_hasAtMostSimplePoleAtOne ψ)
      (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 1 / 4)
    refine ⟨C₁, hC₁, T₁, hT₁, fun σ hσ t ht ↦ ?_⟩
    have hmu : Lindelof.lindelofMu (lFunction (rayClassLFunctionData ψ)) σ = 0 := by
      rw [rayClassLFunctionData_lFunction_eq_heckeLFunctionC]
      exact HeckeAnalytic.lindelofMu_heckeLFunctionC_eq_zero_of_one_le ψ.character σ hσ.1
    have h0 := hbd σ hσ t ht
    rw [hmu, zero_add, rayClassLFunctionData_lFunction_eq_heckeLFunctionC] at h0
    exact h0
  have h01 : ∃ C₂ : ℝ, 0 < C₂ ∧ ∃ T₂ : ℝ, 1 ≤ T₂ ∧
      ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, T₂ ≤ |t| →
        ‖heckeLFunctionC ψ.character ((σ : ℂ) + (t : ℂ) * I)‖ ≤
          C₂ * |t| ^ ((Module.finrank ℚ K : ℝ) / 2 + 1 / 4) := by
    obtain ⟨C₂, hC₂, T₂, hT₂, hbd⟩ := exists_uniform_convexity_bound_heckeLFunctionC
      ψ.character (by norm_num : (0 : ℝ) < 1 / 4)
    refine ⟨C₂, hC₂, T₂, hT₂, fun σ hσ t ht ↦ ?_⟩
    have ht1 : 1 ≤ |t| := hT₂.trans ht
    refine (hbd σ hσ t ht).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hC₂.le
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by
      have : (1 - σ) / 2 ≤ 1 / 2 := by linarith [hσ.1]
      nlinarith)
  have hneg10 : ∃ C₃ : ℝ, 0 < C₃ ∧ ∃ T₃ : ℝ, 1 ≤ T₃ ∧
      ∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 0, ∀ t : ℝ, T₃ ≤ |t| →
        ‖heckeLFunctionC ψ.character ((σ : ℂ) + (t : ℂ) * I)‖ ≤
          C₃ * |t| ^ ((Module.finrank ℚ K : ℝ) + 1 / 4) := by
    obtain ⟨_, c₂, T_fe, _, hc₂, hT_fe, hfe_bd⟩ :=
      exists_feFactor_strip_bounds_rayClass ψ (-1 / 2) 0
    set ψ' := PrimitiveRayClassCharacter.of ψ.character⁻¹
    have hinv_eq : heckeLFunctionC ψ.character⁻¹ = lFunction (rayClassLFunctionData ψ') :=
      heckeLFunctionC_eq_rayClassLFunctionData_of_support_empty hψ_supp ψ.character⁻¹
    obtain ⟨C_inv, hC_inv, T_inv, hT_inv, hinv_bd⟩ :=
      AnalyticLFunctionData.exists_uniform_strip_bound_lFunction
        (rayClassLFunctionData_hasAverageCoefficientGrowth ψ')
        (rayClassLFunctionData_hasDirichletAgreement ψ')
        (rayClassLFunctionData_hasMeromorphicContinuation ψ')
        (rayClassLFunctionData_hasFunctionalEquation ψ')
        (rayClassLFunctionData_isFiniteOrder ψ')
        (rayClassLFunctionData_hasAtMostSimplePoleAtOne ψ')
        (by norm_num : (1 : ℝ) ≤ 3 / 2) (by norm_num : (0 : ℝ) < 1 / 4)
    refine ⟨c₂ * C_inv, mul_pos hc₂ hC_inv, max T_fe T_inv,
      le_max_of_le_left hT_fe, fun σ hσ t ht ↦ ?_⟩
    have ht_fe : T_fe ≤ |t| := (le_max_left _ _).trans ht
    have ht_inv : T_inv ≤ |-t| := by rw [abs_neg]; exact (le_max_right _ _).trans ht
    have ht1 : 1 ≤ |t| := (hT_fe.trans ht_fe)
    have him_ne : ((σ : ℂ) + (t : ℂ) * I).im ≠ 0 := by
      simp [abs_pos.mp (lt_of_lt_of_le zero_lt_one ht1)]
    have hpol : (rayClassLFunctionData ψ).polarOrder ((σ : ℂ) + (t : ℂ) * I) = 0 := by
      rw [rayClassLFunctionData_polarOrder]
      split_ifs
      · simp only [FunLike.coe_add, Pi.add_apply]
        have hne0 : ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := fun h0 ↦
          him_ne (by rw [h0]; simp)
        have hne1 : ((σ : ℂ) + (t : ℂ) * I) ≠ 1 := fun h1 ↦
          him_ne (by rw [h1]; simp)
        rw [Finsupp.single_apply, Finsupp.single_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h hne0,
          ite_eq_right_iff.mpr fun h ↦ absurd h hne1, add_zero]
      · rfl
    have hdual_re : 0 < (1 - ((σ : ℂ) + (t : ℂ) * I)).re := by
      simp only [sub_re, one_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero]
      linarith [hσ.2]
    have hfe_eq := heckeLFunctionC_eq_feFactor_mul_inv ψ hpol
      (rayClassLFunctionData_dual_gammaFactor_ne_zero ψ hdual_re)
    have harg_inv : 1 - ((σ : ℂ) + (t : ℂ) * I) =
        (((1 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I) := by
      push_cast; ring
    have hfe_le : ‖(rayClassLFunctionData ψ).feFactor ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        c₂ * |t| ^ (Module.finrank ℚ K : ℝ) := by
      refine (hfe_bd σ hσ t ht_fe).2.trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hc₂.le
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by
        have : 1 / 2 - σ ≤ 1 := by linarith [hσ.1]
        nlinarith)
    have hmu_inv : Lindelof.lindelofMu (lFunction (rayClassLFunctionData ψ')) (1 - σ) = 0 := by
      rw [← hinv_eq]
      exact HeckeAnalytic.lindelofMu_heckeLFunctionC_eq_zero_of_one_le ψ.character⁻¹ (1 - σ)
        (by linarith [hσ.2])
    have hinv_le : ‖heckeLFunctionC ψ.character⁻¹ (1 - ((σ : ℂ) + (t : ℂ) * I))‖ ≤
        C_inv * |t| ^ (1 / 4 : ℝ) := by
      rw [harg_inv, hinv_eq]
      have h0 := hinv_bd (1 - σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩ (-t) ht_inv
      rw [hmu_inv, zero_add, abs_neg] at h0
      exact h0
    rw [hfe_eq, norm_mul]
    refine (mul_le_mul hfe_le hinv_le (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_mul_mul_comm, ← Real.rpow_add (lt_of_lt_of_le zero_lt_one ht1)]
  obtain ⟨C₁, hC₁, T₁, hT₁, hb1⟩ := h12
  obtain ⟨C₂, hC₂, T₂, hT₂, hb2⟩ := h01
  obtain ⟨C₃, hC₃, T₃, hT₃, hb3⟩ := hneg10
  refine ⟨max C₁ (max C₂ C₃), lt_of_lt_of_le hC₁ (le_max_left _ _),
    max T₁ (max T₂ T₃), le_max_of_le_left hT₁, fun σ hσ t ht ↦ ?_⟩
  rw [hL_eq]
  have ht1 : 1 ≤ |t| := hT₁.trans ((le_max_left _ _).trans ht)
  have ht_pos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht1
  rcases le_total σ 0 with hσ0 | h0σ
  · exact (hb3 σ ⟨hσ.1, hσ0⟩ t ((le_max_right _ _).trans ((le_max_right _ _).trans ht))).trans
      (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _))
        (Real.rpow_nonneg ht_pos.le _))
  · rcases le_total σ 1 with hσ1 | h1σ
    · refine (hb2 σ ⟨h0σ, hσ1⟩ t ((le_max_left _ _).trans ((le_max_right _ _).trans ht))).trans ?_
      refine mul_le_mul (le_trans (le_max_left _ _) (le_max_right _ _)) ?_
        (Real.rpow_nonneg ht_pos.le _) (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith only [hd_nn])
    · refine (hb1 σ ⟨h1σ, hσ.2⟩ t ((le_max_left _ _).trans ht)).trans ?_
      refine mul_le_mul (le_max_left _ _) ?_ (Real.rpow_nonneg ht_pos.le _) (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith only [hd_nn])

private lemma residue_heckeLFunctionC_zero {K : Type*} [Field K] [NumberField K]
    {𝔪 : Modulus K} (hsupp : 𝔪.support = ∅) (χ : RayClassCharacter 𝔪)
    {r : ℕ} {x : ℝ} (hx : 0 < x) :
    TauCeti.Contour.residue
        (fun s : ℂ ↦ heckeLFunctionC χ s * (x : ℂ) ^ s / rieszDenom r s) 0 =
      heckeLFunctionC χ 0 / (r.factorial : ℂ) := by
  let Q (s : ℂ) : ℂ := ∏ k ∈ (Finset.range (r + 1)).erase 0, (s + (k : ℂ))
  have hQ_0 : Q 0 = (r.factorial : ℂ) := by
    simp only [Q, zero_add]
    have hprod_eq : ∏ k ∈ (Finset.range (r + 1)).erase 0, (k : ℂ) =
        ∏ k ∈ Finset.Icc 1 r, (k : ℂ) := by
      refine Finset.prod_congr ?_ fun _ _ ↦ rfl
      ext k; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hprod_eq, ← Nat.cast_prod, prod_Icc_one_eq_factorial]
  have hQ_ne : Q 0 ≠ 0 := by rw [hQ_0]; exact Nat.cast_ne_zero.mpr (Nat.factorial_pos r).ne'
  have hQ_ana : AnalyticAt ℂ Q 0 := by
    have heq : Q = ∏ k ∈ (Finset.range (r + 1)).erase 0, (fun s : ℂ ↦ s + (k : ℂ)) := by
      ext s; simp [Q]
    rw [heq]
    exact Finset.analyticAt_prod _ fun _ _ ↦ analyticAt_id.add analyticAt_const
  have hx_ana : AnalyticAt ℂ (fun s : ℂ ↦ (x : ℂ) ^ s) 0 := by
    have heq : (fun s : ℂ ↦ (x : ℂ) ^ s) =
        fun s : ℂ ↦ Complex.exp (Complex.log (x : ℂ) * s) := by
      ext s; rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne')]
    rw [heq]
    exact (analyticAt_const.mul analyticAt_id).cexp
  have hL_ana : AnalyticAt ℂ (heckeLFunctionC χ) 0 := by
    by_cases hχ : χ = 1
    · subst hχ
      rw [heckeLFunctionC_one_eq_dedekindZetaC_of_support_empty hsupp]
      exact analyticOnNhd_dedekindZetaC_compl_one 0 (by norm_num)
    · exact (differentiable_heckeLFunctionC hχ).analyticAt 0
  let g (s : ℂ) : ℂ := heckeLFunctionC χ s * (x : ℂ) ^ s / Q s
  have hg_ana : AnalyticAt ℂ g 0 := (hL_ana.mul hx_ana).div hQ_ana hQ_ne
  have hcongr :
      (fun s : ℂ ↦ heckeLFunctionC χ s * (x : ℂ) ^ s / rieszDenom r s) =ᶠ[nhdsWithin 0 {0}ᶜ]
        fun s : ℂ ↦ g s / (s - 0) ^ (0 + 1) := by
    filter_upwards with s
    have hsplit : rieszDenom r s = s * Q s := by
      rw [rieszDenom_def]
      exact Finset.mul_prod_erase (Finset.range (r + 1)) (fun j ↦ s + (j : ℂ))
        (Finset.mem_range.mpr (Nat.zero_lt_succ r)) |>.symm.trans (by simp [Q])
    rw [hsplit]
    simp only [g, sub_zero, zero_add, pow_one]
    ring
  rw [TauCeti.Contour.residue_congr_nhdsNE hcongr,
    TauCeti.Contour.residue_div_sub_pow_of_analyticAt hg_ana 0]
  simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, g, hQ_0]
  simp [Complex.cpow_zero]

private lemma residue_dedekindZetaC_one {K : Type*} [Field K] [NumberField K]
    (r : ℕ) {x : ℝ} (hx : 0 < x) :
    TauCeti.Contour.residue
        (fun s : ℂ ↦ dedekindZetaC K s * (x : ℂ) ^ s / rieszDenom r s) 1 =
      (NumberField.dedekindZeta_residue K : ℂ) * (x : ℂ) / ((r + 1).factorial : ℂ) := by
  have hr1 : rieszDenom r 1 = ((r + 1).factorial : ℂ) := by
    rw [rieszDenom_def]
    induction r with
    | zero => simp
    | succ r ih =>
        rw [Finset.prod_range_succ, ih, Nat.factorial_succ (r + 1)]
        push_cast; ring
  have hr1_ne : rieszDenom r 1 ≠ 0 := by
    rw [hr1]; exact Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have hr_ana : AnalyticAt ℂ (rieszDenom r) 1 := by
    have heq : rieszDenom r = ∏ j ∈ Finset.range (r + 1), (fun s : ℂ ↦ s + (j : ℂ)) := by
      ext s; rw [rieszDenom_def, Finset.prod_apply]
    rw [heq]
    exact Finset.analyticAt_prod _ fun _ _ ↦ analyticAt_id.add analyticAt_const
  have hx_ana : AnalyticAt ℂ (fun s : ℂ ↦ (x : ℂ) ^ s) 1 := by
    have heq : (fun s : ℂ ↦ (x : ℂ) ^ s) =
        fun s : ℂ ↦ Complex.exp (Complex.log (x : ℂ) * s) := by
      ext s; rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne')]
    rw [heq]
    exact (analyticAt_const.mul analyticAt_id).cexp
  have hzeta_ana : AnalyticAt ℂ (NumberField.Hecke.dedekindZetaMulSubOne K) 1 :=
    NumberField.Hecke.analyticOnNhd_dedekindZetaMulSubOne 1 (by simp)
  let g (s : ℂ) : ℂ :=
    NumberField.Hecke.dedekindZetaMulSubOne K s * (x : ℂ) ^ s / rieszDenom r s
  have hg_ana : AnalyticAt ℂ g 1 := (hzeta_ana.mul hx_ana).div hr_ana hr1_ne
  have hcongr :
      (fun s : ℂ ↦ dedekindZetaC K s * (x : ℂ) ^ s / rieszDenom r s) =ᶠ[nhdsWithin 1 {1}ᶜ]
        fun s : ℂ ↦ g s / (s - 1) ^ (0 + 1) := by
    have hball : Metric.ball (1 : ℂ) (1 / 2) ∈ nhds (1 : ℂ) :=
      Metric.ball_mem_nhds 1 (by norm_num)
    filter_upwards [inter_mem_nhdsWithin {1}ᶜ hball] with s ⟨hs1, hsball⟩
    have hsre : 0 < s.re := by
      have hdist : |s.re - 1| ≤ ‖s - 1‖ := by
        simpa using Complex.abs_re_le_norm (s - 1)
      have hnorm : ‖s - 1‖ < 1 / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hsball
      linarith [abs_le.mp (hdist.trans hnorm.le)]
    have hs0 : s ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hsre; linarith
    have hs1_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hmul := NumberField.Hecke.dedekindZetaMulSubOne_eq_mul (K := K) hs0 hs1
    rw [NumberField.Hecke.dedekindZetaC_eq_dedekindZetaCont hsre hs1]
    simp only [g, zero_add, pow_one]
    rw [hmul]
    field_simp [hs1_ne]
  rw [TauCeti.Contour.residue_congr_nhdsNE hcongr,
    TauCeti.Contour.residue_div_sub_pow_of_analyticAt hg_ana 0]
  simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, g,
    NumberField.Hecke.dedekindZetaMulSubOne_one, Complex.cpow_one, hr1]

/-- Contour shift of `landauMellinIntegral ψ r (-1 / 2) y` across the simple pole at `s = 0`
to any abscissa `σ₀ ∈ (0, 1)`, assuming `Module.finrank ℚ K + 1 ≤ r` and `0 < y`. -/
theorem landauMellinIntegral_sub_neg_half
    {K : Type*} [Field K] [NumberField K] (ψ : PrimitiveRayClassCharacter K)
    {r : ℕ} (hr : Module.finrank ℚ K + 1 ≤ r) {σ₀ y : ℝ}
    (hσ₀_pos : 0 < σ₀) (hσ₀_lt : σ₀ < 1) (hy : 0 < y) :
    landauMellinIntegral ψ r (-1 / 2) y =
      landauMellinIntegral ψ r σ₀ y - (rayClassLFunctionData ψ).feFactor 0 / (r.factorial : ℂ) := by
  let d : ℕ := Module.finrank ℚ K
  let F (s : ℂ) : ℂ := (rayClassLFunctionData ψ).feFactor s * (y : ℂ) ^ s / rieszDenom r s
  let U : Set ℂ := {s : ℂ | -3 / 4 < s.re ∧ s.re < 1}
  have hrectU : ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ σ₀ → s ∈ U := fun s h1 h2 ↦
    ⟨by linarith, lt_of_le_of_lt h2 hσ₀_lt⟩
  let S : Finset ℂ := {0}
  have hS : ∀ ρ ∈ S, (-1 / 2 : ℝ) < ρ.re ∧ ρ.re < σ₀ := fun ρ hρ ↦ by
    rw [Finset.mem_singleton] at hρ
    subst hρ
    exact ⟨by norm_num, hσ₀_pos⟩
  have hF_diff : DifferentiableOn ℂ F (U \ (S : Set ℂ)) := by
    intro s hs
    have hsU : s ∈ U := hs.1
    have hs0 : s ≠ 0 := fun h0 ↦ hs.2 (by simp [S, h0])
    have hfe_diff : DifferentiableAt ℂ (rayClassLFunctionData ψ).feFactor s :=
      (PaperLib.LSeries.analyticAt_rayClassFeFactor_of_re_lt_one ψ hsU.2).differentiableAt
    have hy_diff : DifferentiableAt ℂ (fun z : ℂ ↦ (y : ℂ) ^ z) s :=
      (differentiableAt_const _).cpow differentiableAt_id (Or.inl (by simp [hy]))
    have hr_diff : DifferentiableAt ℂ (rieszDenom r) s :=
      (analyticAt_rieszDenom r s).differentiableAt
    have hr_ne : rieszDenom r s ≠ 0 := by
      intro h0
      obtain ⟨j, _, hj⟩ := (rieszDenom_eq_zero_iff r s).mp h0
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simp only [Nat.cast_zero, neg_zero] at hj; exact hs0 hj
      · have hsre : s.re = -(j : ℝ) := by rw [hj]; simp
        have h1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hjpos
        linarith [hsU.1]
    exact ((hfe_diff.mul hy_diff).div hr_diff hr_ne).differentiableWithinAt
  obtain ⟨_, c₂, T_fe, _, hc₂, hT_fe, hfe_bd⟩ :=
    exists_feFactor_strip_bounds_rayClass ψ (-1 / 2) σ₀
  have hstrip_bd : ∀ σ ∈ Set.Icc (-1 / 2 : ℝ) σ₀, ∀ t : ℝ, T_fe ≤ |t| →
      ‖F ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        (c₂ * max (y ^ (-1 / 2 : ℝ)) (y ^ σ₀)) * |t| ^ (-2 : ℝ) := by
    intro σ hσ t ht
    have ht1 : 1 ≤ |t| := hT_fe.trans ht
    have ht_pos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht1
    have hfe : ‖(rayClassLFunctionData ψ).feFactor ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        c₂ * |t| ^ (d : ℝ) := by
      refine (hfe_bd σ hσ t ht).2.trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hc₂.le
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by
        have h1 : 1 / 2 - σ ≤ 1 := by linarith [hσ.1]
        nlinarith [show (0 : ℝ) ≤ (d : ℝ) by positivity])
    have hcp : ‖(y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)‖ ≤ max (y ^ (-1 / 2 : ℝ)) (y ^ σ₀) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
      have hre : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
      rw [hre]
      rcases le_total y 1 with hy1 | hy1
      · exact (Real.rpow_le_rpow_of_exponent_ge hy hy1 hσ.1).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_exponent_le hy1 hσ.2).trans (le_max_right _ _)
    have hden : |t| ^ (r + 1 : ℕ) ≤ ‖rieszDenom r ((σ : ℂ) + (t : ℂ) * I)‖ := by
      simpa using norm_rieszDenom_ge_pow_abs_im r ((σ : ℂ) + (t : ℂ) * I)
    have hden_pos : 0 < |t| ^ (r + 1 : ℕ) := pow_pos ht_pos _
    have hF_norm : ‖F ((σ : ℂ) + (t : ℂ) * I)‖ =
        ‖(rayClassLFunctionData ψ).feFactor ((σ : ℂ) + (t : ℂ) * I)‖ *
          ‖(y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)‖ /
          ‖rieszDenom r ((σ : ℂ) + (t : ℂ) * I)‖ := by
      simp only [F, norm_div, norm_mul]
    rw [hF_norm]
    refine (div_le_div₀ (by positivity) (mul_le_mul hfe hcp (norm_nonneg _) (by positivity))
      hden_pos hden).trans ?_
    rw [← Real.rpow_natCast |t| (r + 1), div_eq_mul_inv, ← Real.rpow_neg ht_pos.le]
    have hexp_le : (d : ℝ) + -((r + 1 : ℕ) : ℝ) ≤ -2 := by
      have : (d : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hr
      push_cast; linarith
    calc (c₂ * |t| ^ (d : ℝ)) * max (y ^ (-1 / 2 : ℝ)) (y ^ σ₀) * |t| ^ (-((r + 1 : ℕ) : ℝ))
        = (c₂ * max (y ^ (-1 / 2 : ℝ)) (y ^ σ₀)) *
            (|t| ^ (d : ℝ) * |t| ^ (-((r + 1 : ℕ) : ℝ))) := by ring
      _ = (c₂ * max (y ^ (-1 / 2 : ℝ)) (y ^ σ₀)) * |t| ^ ((d : ℝ) + -((r + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_add ht_pos]
      _ ≤ (c₂ * max (y ^ (-1 / 2 : ℝ)) (y ^ σ₀)) * |t| ^ (-2 : ℝ) := by
          gcongr
  have hvert_int : ∀ σ ∈ Set.Icc (-1 / 2 : ℝ) σ₀, σ ≠ 0 →
      Integrable (fun t : ℝ ↦ F ((σ : ℂ) + (t : ℂ) * I)) := fun σ hσ hσ0 ↦ by
    have hcont : Continuous (fun t : ℝ ↦ F ((σ : ℂ) + (t : ℂ) * I)) := by
      have hmem : ∀ t : ℝ, (σ : ℂ) + (t : ℂ) * I ∈ U \ (S : Set ℂ) := fun t ↦ by
        refine ⟨hrectU _ (by simp [hσ.1]) (by simp [hσ.2]), fun hS' ↦ ?_⟩
        simp only [S, Finset.mem_coe, Finset.mem_singleton] at hS'
        have hre := congrArg Complex.re hS'
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, zero_re] at hre
        exact hσ0 hre
      have hcomp : Continuous (fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      exact hF_diff.continuousOn.comp_continuous hcomp hmem
    exact integrable_of_continuous_norm_le_rpow hcont hT_fe (by norm_num) (hstrip_bd σ hσ)
  have hshift := TauCeti.Contour.integral_vertical_sub_eq_two_pi_mul_sum_residue_of_norm_le F
    (by linarith : (-1 / 2 : ℝ) ≤ σ₀) S hS
    (hF_diff.continuousOn.mono fun s hs ↦ ⟨hrectU s hs.1.1 hs.1.2, hs.2⟩)
    (hF_diff.mono fun s hs ↦ ⟨hrectU s hs.1.1.le hs.1.2.le, hs.2⟩)
    (hvert_int σ₀ ⟨by linarith, le_rfl⟩ hσ₀_pos.ne')
    (hvert_int (-1 / 2) ⟨le_rfl, by linarith⟩ (by norm_num))
    (B := fun T : ℝ ↦ (c₂ * max (y ^ (-1 / 2 : ℝ)) (y ^ σ₀)) * T ^ (-2 : ℝ))
    (by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).const_mul
        (c₂ * max (y ^ (-1 / 2 : ℝ)) (y ^ σ₀)))
    ((eventually_ge_atTop T_fe).mono fun T hT σ hσ ↦ by
      have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (hT_fe.trans hT)
      refine ⟨?_, ?_⟩
      · simpa [abs_of_pos hT_pos] using hstrip_bd σ hσ T (by rwa [abs_of_pos hT_pos])
      · have hsub : (σ : ℂ) - (T : ℂ) * I = (σ : ℂ) + ((-T : ℝ) : ℂ) * I := by
          push_cast; ring
        rw [hsub]
        simpa [abs_neg, abs_of_pos hT_pos] using
          hstrip_bd σ hσ (-T) (by rwa [abs_neg, abs_of_pos hT_pos]))
  have hres0 :
      TauCeti.Contour.residue F 0 = (rayClassLFunctionData ψ).feFactor 0 / (r.factorial : ℂ) := by
    have hres := residue_feFactor_mul_cpow_div_rieszDenom ψ
      (Finset.mem_range.mpr (Nat.zero_lt_succ r)) hy
    simp only [Nat.cast_zero, neg_zero] at hres
    have hden_eq : (∏ k ∈ (Finset.range (r + 1)).erase 0, ((0 : ℂ) + (k : ℂ))) =
        (r.factorial : ℂ) := by
      have hprod_eq : ∏ k ∈ (Finset.range (r + 1)).erase 0, ((0 : ℂ) + (k : ℂ)) =
          ∏ k ∈ Finset.Icc 1 r, (k : ℂ) := by
        refine Finset.prod_congr ?_ fun k _ ↦ by simp
        ext k; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega
      rw [hprod_eq, ← Nat.cast_prod, prod_Icc_one_eq_factorial]
    dsimp only [F]
    rw [hres, hden_eq]
    simp
  have h2pi_ne : (2 : ℂ) * (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [Finset.sum_singleton, hres0] at hshift
  have hdiff : landauMellinIntegral ψ r σ₀ y - landauMellinIntegral ψ r (-1 / 2) y =
      (rayClassLFunctionData ψ).feFactor 0 / (r.factorial : ℂ) := by
    rw [landauMellinIntegral_def, landauMellinIntegral_def, ← mul_sub]
    dsimp only [F] at hshift
    push_cast at hshift ⊢
    rw [hshift]
    field_simp [h2pi_ne]
  exact eq_sub_of_add_eq' (add_eq_of_eq_sub hdiff.symm)

/-- Contour shift of the ray-class Riesz sum of order `r = [K : ℚ] + 1` from `Re(s) = 2` to
`Re(s) = -1 / 2` for any modulus `𝔪` with `𝔪.support = ∅` and any `x ≥ 1`. -/
theorem rieszSum_eq_contour_shift_neg_half
    {K : Type*} [Field K] [NumberField K]
    {𝔪 : Modulus K} (hsupp : 𝔪.support = ∅) (c : RayClassGroup 𝔪)
    {x : ℝ} (hx : 1 ≤ x) :
    let r : ℕ := Module.finrank ℚ K + 1
    let _ : Fintype (RayClassGroup 𝔪) := Fintype.ofFinite _
    let _ : Fintype (RayClassCharacter 𝔪) := Fintype.ofFinite _
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (normCoeff K (rayClassCoeff 𝔪 c)) n * (((x - (n : ℝ)) ^ r : ℝ) : ℂ) =
      (rayClassIdealMainTerm 𝔪 : ℂ) / ((r + 1 : ℕ) : ℂ) * (x : ℂ) ^ (r + 1) +
        (((Fintype.card (RayClassGroup 𝔪) : ℂ))⁻¹ *
          ∑ χ : RayClassCharacter 𝔪, (χ c : ℂ)⁻¹ * heckeLFunctionC χ 0) * (x : ℂ) ^ r +
        (r.factorial : ℂ) * ((Fintype.card (RayClassGroup 𝔪) : ℂ))⁻¹ *
          ∑ χ : RayClassCharacter 𝔪, (χ c : ℂ)⁻¹ *
            ∑' n : ℕ, if 1 ≤ n then
              ((normCoeff K
                  (PrimitiveRayClassCharacter.of
                    χ).character⁻¹.toUnitaryIdealWeight.toIdealArithmeticFunction) n /
                (n : ℂ) ^ (r + 1)) *
                ((n * x : ℝ) : ℂ) ^ r *
                landauMellinIntegral (PrimitiveRayClassCharacter.of χ) r (-1 / 2) (n * x)
            else 0 := by
  classical
  dsimp only
  set r : ℕ := Module.finrank ℚ K + 1
  let _ : Fintype (RayClassGroup 𝔪) := Fintype.ofFinite _
  let _ : Fintype (RayClassCharacter 𝔪) := Fintype.ofFinite _
  have hr : 1 ≤ r := by omega
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
  have hLHS_orth :
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (normCoeff K (rayClassCoeff 𝔪 c)) n * (((x - (n : ℝ)) ^ r : ℝ) : ℂ) =
        ((Fintype.card (RayClassGroup 𝔪) : ℂ))⁻¹ *
          ∑ χ : RayClassCharacter 𝔪, (χ c : ℂ)⁻¹ *
            ((x : ℂ) ^ r *
              ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
                (normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) n *
                  (((1 - (n : ℝ) / x) ^ r : ℝ) : ℂ)) := by
    have hterm_eq : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (normCoeff K (rayClassCoeff 𝔪 c)) n * (((x - (n : ℝ)) ^ r : ℝ) : ℂ) =
          ((Fintype.card (RayClassGroup 𝔪) : ℂ))⁻¹ *
            ∑ χ : RayClassCharacter 𝔪, (χ c : ℂ)⁻¹ *
              ((x : ℂ) ^ r *
                ((normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) n *
                  (((1 - (n : ℝ) / x) ^ r : ℝ) : ℂ))) := fun n _ ↦ by
      rw [← rayClassCharacter_normCoeff_orthog hsupp c n]
      have hpow : (((x - (n : ℝ)) ^ r : ℝ) : ℂ) =
          (x : ℂ) ^ r * (((1 - (n : ℝ) / x) ^ r : ℝ) : ℂ) := by
        push_cast
        rw [← mul_pow]
        congr 1
        field_simp [hx_ne]
      rw [hpow, mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      ring
    have hcomm :
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ χ : RayClassCharacter 𝔪, (χ c : ℂ)⁻¹ *
          ((x : ℂ) ^ r *
            ((normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) n *
              (((1 - (n : ℝ) / x) ^ r : ℝ) : ℂ)))) =
        ∑ χ : RayClassCharacter 𝔪, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (χ c : ℂ)⁻¹ *
          ((x : ℂ) ^ r *
            ((normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) n *
              (((1 - (n : ℝ) / x) ^ r : ℝ) : ℂ))) := Finset.sum_comm
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum, hcomm]
    congr 1
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  have hper_shift : ∀ χ : RayClassCharacter 𝔪,
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) n *
            (((1 - (n : ℝ) / x) ^ r : ℝ) : ℂ) =
        (if χ = 1 then
            (NumberField.dedekindZeta_residue K : ℂ) * (x : ℂ) / ((r + 1 : ℕ) : ℂ)
          else 0) +
          heckeLFunctionC χ 0 +
          (r.factorial : ℂ) *
            ∑' n : ℕ, if 1 ≤ n then
              ((normCoeff K
                  (PrimitiveRayClassCharacter.of
                    χ).character⁻¹.toUnitaryIdealWeight.toIdealArithmeticFunction) n /
                (n : ℂ)) *
                landauMellinIntegral (PrimitiveRayClassCharacter.of χ) r (-1 / 2) (n * x)
            else 0 := fun χ ↦ by
    have hper := perronRiesz_inversion hr (by norm_num : (0 : ℝ) < 2) hx_pos
      (lSeriesSummable_normCoeff_unitary_two χ.toUnitaryIdealWeight)
    have hL2 : ∀ t : ℝ,
        LSeries (normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction)
          (((2 : ℝ) : ℂ) + (t : ℂ) * I) = heckeLFunctionC χ (((2 : ℝ) : ℂ) + (t : ℂ) * I) :=
      fun t ↦ by
        have hre : (1 : ℝ) < (((2 : ℝ) : ℂ) + (t : ℂ) * I).re := by
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero]
          norm_num
        exact (heckeLFunctionC_eq_LSeries χ hre).symm
    simp_rw [hL2] at hper
    rw [hper]
    let F (s : ℂ) : ℂ := heckeLFunctionC χ s * (x : ℂ) ^ s / rieszDenom r s
    obtain ⟨C_bd, hC_bd, T₀, hT₀, hstrip⟩ :=
      exists_strip_bound_heckeLFunctionC_neg_half_two hsupp χ
    let S : Finset ℂ := if χ = 1 then {0, 1} else {0}
    let U : Set ℂ := {s : ℂ | -1 < s.re ∧ s.re < 3}
    have hrectU : ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 2 → s ∈ U := fun s h1 h2 ↦
      ⟨by linarith, by linarith⟩
    have hS : ∀ ρ ∈ S, (-1 / 2 : ℝ) < ρ.re ∧ ρ.re < 2 := fun ρ hρ ↦ by
      dsimp only [S] at hρ
      split_ifs at hρ <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hρ
      · rcases hρ with rfl | rfl <;> norm_num
      · subst hρ; norm_num
    have hF_diff : DifferentiableOn ℂ F (U \ (S : Set ℂ)) := by
      intro s hs
      have hsU : s ∈ U := hs.1
      have hsS : s ∉ S := hs.2
      have hs0 : s ≠ 0 := fun h0 ↦ hsS (by dsimp only [S]; split_ifs <;> simp [h0])
      have hL_diff : DifferentiableAt ℂ (heckeLFunctionC χ) s := by
        by_cases hχ1 : χ = 1
        · subst hχ1
          have hs1 : s ≠ 1 := fun h1 ↦ hsS (by dsimp only [S]; simp [h1])
          rw [heckeLFunctionC_one_eq_dedekindZetaC_of_support_empty hsupp]
          exact (analyticOnNhd_dedekindZetaC_compl_one s hs1).differentiableAt
        · exact (differentiable_heckeLFunctionC hχ1) s
      have hx_diff : DifferentiableAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ z) s :=
        (differentiableAt_const _).cpow differentiableAt_id (Or.inl (by simp [hx_pos]))
      have hr_diff : DifferentiableAt ℂ (rieszDenom r) s :=
        (analyticAt_rieszDenom r s).differentiableAt
      have hr_ne : rieszDenom r s ≠ 0 := by
        intro h0
        obtain ⟨j, _, hj⟩ := (rieszDenom_eq_zero_iff r s).mp h0
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · simp only [Nat.cast_zero, neg_zero] at hj; exact hs0 hj
        · have hsre : s.re = -(j : ℝ) := by rw [hj]; simp
          have h1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hjpos
          linarith [hsU.1]
      exact ((hL_diff.mul hx_diff).div hr_diff hr_ne).differentiableWithinAt
    have hstrip_bd : ∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 2, ∀ t : ℝ, T₀ ≤ |t| →
        ‖F ((σ : ℂ) + (t : ℂ) * I)‖ ≤
          (C_bd * max (x ^ (-1 / 2 : ℝ)) (x ^ (2 : ℝ))) * |t| ^ (-7 / 4 : ℝ) := by
      intro σ hσ t ht
      have ht1 : 1 ≤ |t| := hT₀.trans ht
      have ht_pos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht1
      have hcp : ‖(x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)‖ ≤ max (x ^ (-1 / 2 : ℝ)) (x ^ (2 : ℝ)) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
        have hre : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
        rw [hre]
        exact (Real.rpow_le_rpow_of_exponent_le hx hσ.2).trans (le_max_right _ _)
      have hden : |t| ^ (r + 1 : ℕ) ≤ ‖rieszDenom r ((σ : ℂ) + (t : ℂ) * I)‖ := by
        have him : ((σ : ℂ) + (t : ℂ) * I).im = t := by simp
        simpa [him] using norm_rieszDenom_ge_pow_abs_im r ((σ : ℂ) + (t : ℂ) * I)
      have hden_pos : 0 < |t| ^ (r + 1 : ℕ) := pow_pos ht_pos _
      have hL_bd := hstrip σ hσ t ht
      have hF_norm : ‖F ((σ : ℂ) + (t : ℂ) * I)‖ =
          ‖heckeLFunctionC χ ((σ : ℂ) + (t : ℂ) * I)‖ *
            ‖(x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)‖ /
            ‖rieszDenom r ((σ : ℂ) + (t : ℂ) * I)‖ := by
        simp only [F, norm_div, norm_mul]
      rw [hF_norm]
      refine (div_le_div₀ (by positivity) (mul_le_mul hL_bd hcp (norm_nonneg _) (by positivity))
        hden_pos hden).trans_eq ?_
      rw [← Real.rpow_natCast |t| (r + 1), div_eq_mul_inv, ← Real.rpow_neg ht_pos.le]
      have hexp : ((Module.finrank ℚ K : ℝ) + 1 / 4) + -((r + 1 : ℕ) : ℝ) = -7 / 4 := by
        dsimp only [r]; push_cast; ring
      calc (C_bd * |t| ^ ((Module.finrank ℚ K : ℝ) + 1 / 4)) *
            max (x ^ (-1 / 2 : ℝ)) (x ^ (2 : ℝ)) * |t| ^ (-((r + 1 : ℕ) : ℝ))
          = C_bd * max (x ^ (-1 / 2 : ℝ)) (x ^ (2 : ℝ)) *
              (|t| ^ ((Module.finrank ℚ K : ℝ) + 1 / 4) * |t| ^ (-((r + 1 : ℕ) : ℝ))) := by ring
        _ = C_bd * max (x ^ (-1 / 2 : ℝ)) (x ^ (2 : ℝ)) * |t| ^ (-7 / 4 : ℝ) := by
            rw [← Real.rpow_add ht_pos, hexp]
    have hvert_int : ∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 2, σ ≠ 0 → σ ≠ 1 →
        Integrable (fun t : ℝ ↦ F ((σ : ℂ) + (t : ℂ) * I)) := by
      intro σ hσ hσ0 hσ1
      have hcont : Continuous (fun t : ℝ ↦ F ((σ : ℂ) + (t : ℂ) * I)) := by
        have hmem : ∀ t : ℝ, (σ : ℂ) + (t : ℂ) * I ∈ U \ (S : Set ℂ) := fun t ↦ by
          refine ⟨hrectU _ (by simp [hσ.1]) (by simp [hσ.2]), fun hS' ↦ ?_⟩
          dsimp only [S] at hS'
          by_cases hχ1 : χ = 1
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hχ1 h] at hS'
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hS'
            rcases hS' with h | h <;> have hre := congrArg Complex.re h <;>
              simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
                sub_self, add_zero, zero_re, one_re] at hre
            · exact hσ0 hre
            · exact hσ1 hre
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hχ1] at hS'
            simp only [Finset.mem_coe, Finset.mem_singleton] at hS'
            have hre := congrArg Complex.re hS'
            simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
              sub_self, add_zero, zero_re] at hre
            exact hσ0 hre
        have hcomp : Continuous (fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * I) :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        exact hF_diff.continuousOn.comp_continuous hcomp hmem
      exact integrable_of_continuous_norm_le_rpow hcont hT₀ (by norm_num) (hstrip_bd σ hσ)
    have hshift := TauCeti.Contour.integral_vertical_sub_eq_two_pi_mul_sum_residue_of_norm_le F
      (by norm_num : (-1 / 2 : ℝ) ≤ 2) S hS
      (hF_diff.continuousOn.mono fun s hs ↦ ⟨hrectU s hs.1.1 hs.1.2, hs.2⟩)
      (hF_diff.mono fun s hs ↦ ⟨hrectU s hs.1.1.le hs.1.2.le, hs.2⟩)
      (hvert_int 2 ⟨by norm_num, le_rfl⟩ (by norm_num) (by norm_num))
      (hvert_int (-1 / 2) ⟨le_rfl, by norm_num⟩ (by norm_num) (by norm_num))
      (B := fun T : ℝ ↦ (C_bd * max (x ^ (-1 / 2 : ℝ)) (x ^ (2 : ℝ))) * T ^ (-7 / 4 : ℝ))
      (by
        simpa [neg_div] using
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 4)).const_mul
            (C_bd * max (x ^ (-1 / 2 : ℝ)) (x ^ (2 : ℝ))))
      ((eventually_ge_atTop T₀).mono fun T hT σ hσ ↦ by
        have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (hT₀.trans hT)
        refine ⟨?_, ?_⟩
        · simpa [abs_of_pos hT_pos] using hstrip_bd σ hσ T (by rwa [abs_of_pos hT_pos])
        · have hsub : (σ : ℂ) - (T : ℂ) * I = (σ : ℂ) + ((-T : ℝ) : ℂ) * I := by
            push_cast; ring
          rw [hsub]
          simpa [abs_neg, abs_of_pos hT_pos] using
            hstrip_bd σ hσ (-T) (by rwa [abs_neg, abs_of_pos hT_pos]))
    have hshift_2 : ∫ t : ℝ, F (((2 : ℝ) : ℂ) + (t : ℂ) * I) =
        2 * (π : ℂ) * (∑ ρ ∈ S, TauCeti.Contour.residue F ρ) +
          ∫ t : ℝ, F (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) :=
      eq_add_of_sub_eq hshift
    have hres_sum : (r.factorial : ℂ) * ∑ ρ ∈ S, TauCeti.Contour.residue F ρ =
        (if χ = 1 then
            (NumberField.dedekindZeta_residue K : ℂ) * (x : ℂ) / ((r + 1 : ℕ) : ℂ)
          else 0) +
          heckeLFunctionC χ 0 := by
      have hrfac : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos r).ne'
      by_cases hχ1 : χ = 1
      · subst hχ1
        have hS1 : S = {0, 1} := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
        have h01 : (0 : ℂ) ∉ ({1} : Finset ℂ) := by norm_num
        rw [hS1, Finset.sum_insert h01, Finset.sum_singleton,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        have hres0 : TauCeti.Contour.residue F 0 =
            heckeLFunctionC (1 : RayClassCharacter 𝔪) 0 / (r.factorial : ℂ) :=
          residue_heckeLFunctionC_zero hsupp 1 hx_pos
        have hres1 : TauCeti.Contour.residue F 1 =
            (NumberField.dedekindZeta_residue K : ℂ) * (x : ℂ) / ((r + 1).factorial : ℂ) := by
          have hF1 : F = fun s ↦ dedekindZetaC K s * (x : ℂ) ^ s / rieszDenom r s := by
            ext s; simp [F, heckeLFunctionC_one_eq_dedekindZetaC_of_support_empty hsupp]
          rw [hF1]
          exact residue_dedekindZetaC_one r hx_pos
        rw [hres0, hres1, mul_add, mul_div_cancel₀ _ hrfac, Nat.factorial_succ r, Nat.cast_mul,
          mul_div_assoc', mul_comm ((r + 1 : ℕ) : ℂ) (r.factorial : ℂ), ← div_div,
          mul_div_cancel_left₀ _ hrfac, add_comm]
      · have hS0 : S = {0} := ite_eq_right_iff.mpr fun h ↦ absurd h hχ1
        rw [hS0, Finset.sum_singleton, ite_eq_right_iff.mpr fun h ↦ absurd h hχ1, zero_add,
          residue_heckeLFunctionC_zero hsupp χ hx_pos, mul_div_cancel₀ _ hrfac]
    set ψ := PrimitiveRayClassCharacter.of χ
    set b : ℕ → ℂ := ⇑(normCoeff K ψ.character⁻¹.toUnitaryIdealWeight.toIdealArithmeticFunction)
    let f (n : ℕ) (t : ℝ) : ℂ :=
      if 1 ≤ n then
        (b n / (n : ℂ)) *
          ((rayClassLFunctionData ψ).feFactor ((-1 / 2 : ℂ) + (t : ℂ) * I) *
            ((n * x : ℝ) : ℂ) ^ ((-1 / 2 : ℂ) + (t : ℂ) * I) /
            rieszDenom r ((-1 / 2 : ℂ) + (t : ℂ) * I))
      else 0
    have hF_tsum : ∀ t : ℝ, F ((-1 / 2 : ℂ) + (t : ℂ) * I) = ∑' n : ℕ, f n t := fun t ↦ by
      set s : ℂ := (-1 / 2 : ℂ) + (t : ℂ) * I
      have hsre : s.re = -1 / 2 := by simp [s]
      have hs_ne0 : s ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hsre; norm_num at hsre
      have hs_ne1 : s ≠ 1 := fun h1 ↦ by rw [h1, one_re] at hsre; norm_num at hsre
      have hpol : (rayClassLFunctionData ψ).polarOrder s = 0 := by
        rw [rayClassLFunctionData_polarOrder]
        split_ifs
        · simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_apply,
            ite_eq_right_iff.mpr fun h ↦ absurd h hs_ne0,
            ite_eq_right_iff.mpr fun h ↦ absurd h hs_ne1, add_zero]
        · rfl
      have hdual_re : 0 < (1 - s).re := by simp [hsre]; norm_num
      have h1s_gt : 1 < (1 - s).re := by simp [hsre]; norm_num
      have hL_eq : heckeLFunctionC χ s =
          (rayClassLFunctionData ψ).feFactor s * LSeries b (1 - s) := by
        rw [heckeLFunctionC_eq_rayClassLFunctionData_of_support_empty hsupp χ,
          rayClassLFunctionData_lFunction_eq_heckeLFunctionC,
          heckeLFunctionC_eq_feFactor_mul_inv ψ hpol
            (rayClassLFunctionData_dual_gammaFactor_ne_zero ψ hdual_re),
          heckeLFunctionC_eq_LSeries ψ.character⁻¹ h1s_gt]
      have hterm_eq : ∀ n : ℕ,
          ((rayClassLFunctionData ψ).feFactor s * (x : ℂ) ^ s / rieszDenom r s) *
              LSeries.term b (1 - s) n = f n t := fun n ↦ by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [f]
        · have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          simp only [f, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.succ_le_of_lt hn) h,
            LSeries.term_of_ne_zero hn.ne']
          have hcp1 : (n : ℂ) ^ (1 - s) = (n : ℂ) / (n : ℂ) ^ s := by
            rw [Complex.cpow_sub _ _ hn_ne, Complex.cpow_one]
          have hcp2 : (n : ℂ) ^ s * (x : ℂ) ^ s = ((n * x : ℝ) : ℂ) ^ s := by
            rw [Complex.ofReal_mul,
              Complex.ofReal_mul_cpow (Nat.cast_nonneg n),
              Complex.ofReal_natCast]
          have hns_ne : (n : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hn_ne)
          rw [hcp1]
          calc ((rayClassLFunctionData ψ).feFactor s * (x : ℂ) ^ s / rieszDenom r s) *
                (b n / ((n : ℂ) / (n : ℂ) ^ s))
              = (b n / (n : ℂ)) *
                  ((rayClassLFunctionData ψ).feFactor s * ((n : ℂ) ^ s * (x : ℂ) ^ s) /
                    rieszDenom r s) := by
                  field_simp [hn_ne, hns_ne]
            _ = (b n / (n : ℂ)) *
                  ((rayClassLFunctionData ψ).feFactor s * ((n * x : ℝ) : ℂ) ^ s /
                    rieszDenom r s) := by rw [hcp2]
      have hsum_L : Summable (LSeries.term b (1 - s)) := by
        obtain ⟨C_K, _, hS_bd⟩ := exists_sum_dedekindZetaCoeff_Icc_le K
        have htail := (abel_tsum_tail_rpow_neg_le
          (fun m ↦ Nat.cast_nonneg (dedekindZetaCoeff K m)) hS_bd
          (by norm_num : (1 : ℝ) < 3 / 2) le_rfl).1
        rw [← summable_norm_iff, ← summable_nat_add_iff 2]
        rw [← summable_nat_add_iff 2] at htail
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) htail
        have hm1 : 1 < m + 2 := by omega
        simp only [LSeries.term_of_ne_zero (by omega : m + 2 ≠ 0), norm_div,
          Complex.norm_natCast_cpow_of_pos (by omega : 0 < m + 2)]
        rw [show (1 - s).re = 3 / 2 by simp [hsre]; norm_num, div_eq_mul_inv,
          ← Real.rpow_neg (Nat.cast_nonneg _), ite_eq_left_iff.mpr fun h ↦ absurd hm1 h]
        exact mul_le_mul_of_nonneg_right
          (norm_normCoeff_unitary_le_dedekind ψ.character⁻¹.toUnitaryIdealWeight (m + 2))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      dsimp only [F]
      rw [hL_eq, show (rayClassLFunctionData ψ).feFactor s * LSeries b (1 - s) * (x : ℂ) ^ s /
          rieszDenom r s =
          ((rayClassLFunctionData ψ).feFactor s * (x : ℂ) ^ s / rieszDenom r s) *
            (∑' n : ℕ, LSeries.term b (1 - s) n) by rw [LSeries]; ring,
        ← Summable.tsum_mul_left _ hsum_L]
      exact tsum_congr hterm_eq
    have hker_int : Integrable (fun t : ℝ ↦
        (rayClassLFunctionData ψ).feFactor ((-1 / 2 : ℂ) + (t : ℂ) * I) *
          ((1 : ℝ) : ℂ) ^ ((-1 / 2 : ℂ) + (t : ℂ) * I) /
          rieszDenom r ((-1 / 2 : ℂ) + (t : ℂ) * I)) := by
      have hp_lt : (Module.finrank ℚ K : ℝ) * (1 / 2 - (-1 / 2 : ℝ)) - (r + 1 : ℝ) < -1 := by
        dsimp only [r]; push_cast; linarith
      obtain ⟨_, c₂, T_fe, _, hc₂, hT_fe, hfe_bd⟩ :=
        exists_feFactor_strip_bounds_rayClass ψ (-1 / 2) (-1 / 2)
      have hcont : Continuous (fun t : ℝ ↦
          (rayClassLFunctionData ψ).feFactor ((-1 / 2 : ℂ) + (t : ℂ) * I) *
            ((1 : ℝ) : ℂ) ^ ((-1 / 2 : ℂ) + (t : ℂ) * I) /
            rieszDenom r ((-1 / 2 : ℂ) + (t : ℂ) * I)) := by
        have hcomp : Continuous (fun t : ℝ ↦ (-1 / 2 : ℂ) + (t : ℂ) * I) :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        have hfe_c : Continuous (fun t : ℝ ↦
            (rayClassLFunctionData ψ).feFactor ((-1 / 2 : ℂ) + (t : ℂ) * I)) :=
          ContinuousOn.comp_continuous (s := {s : ℂ | s.re < 1}) (fun s hs ↦
            (PaperLib.LSeries.analyticAt_rayClassFeFactor_of_re_lt_one
              ψ hs).continuousAt.continuousWithinAt)
            hcomp (fun t ↦ by
              rw [Set.mem_ofPred_eq]
              have hre : ((-1 / 2 : ℂ) + (t : ℂ) * I).re = -1 / 2 := by simp
              linarith)
        have hden_c : Continuous (fun t : ℝ ↦ rieszDenom r ((-1 / 2 : ℂ) + (t : ℂ) * I)) :=
          (continuous_iff_continuousAt.mpr fun z ↦
            (analyticAt_rieszDenom r z).continuousAt).comp hcomp
        have hden_ne : ∀ t : ℝ, rieszDenom r ((-1 / 2 : ℂ) + (t : ℂ) * I) ≠ 0 := fun t h0 ↦ by
          obtain ⟨j, _, hj⟩ := (rieszDenom_eq_zero_iff r _).mp h0
          have hre : ((-1 / 2 : ℂ) + (t : ℂ) * I).re = -1 / 2 := by simp
          rw [hj] at hre
          simp only [neg_re, natCast_re] at hre
          have h2 : (1 : ℝ) = 2 * (j : ℝ) := by linarith
          exact absurd (by exact_mod_cast h2 : (1 : ℕ) = 2 * j) (by omega)
        have h1_cp : Continuous (fun t : ℝ ↦ ((1 : ℝ) : ℂ) ^ ((-1 / 2 : ℂ) + (t : ℂ) * I)) := by
          simp only [Complex.ofReal_one, Complex.one_cpow]
          exact continuous_const
        exact (hfe_c.mul h1_cp).div hden_c hden_ne
      refine integrable_of_continuous_norm_le_rpow hcont hT_fe (C := c₂)
        (by norm_num : (-2 : ℝ) < -1) fun t ht ↦ ?_
      have ht1 : 1 ≤ |t| := hT_fe.trans ht
      have ht_pos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht1
      have hden : |t| ^ (r + 1 : ℕ) ≤ ‖rieszDenom r ((-1 / 2 : ℂ) + (t : ℂ) * I)‖ := by
        simpa using norm_rieszDenom_ge_pow_abs_im r ((-1 / 2 : ℂ) + (t : ℂ) * I)
      have hfe := (hfe_bd (-1 / 2) ⟨le_rfl, le_rfl⟩ t ht).2
      push_cast at hfe
      rw [Complex.ofReal_one, Complex.one_cpow, mul_one, norm_div]
      refine (div_le_div₀ (by positivity) hfe (pow_pos ht_pos _) hden).trans_eq ?_
      rw [← Real.rpow_natCast |t| (r + 1), div_eq_mul_inv, ← Real.rpow_neg ht_pos.le,
        mul_assoc, ← Real.rpow_add ht_pos]
      have hexp : (Module.finrank ℚ K : ℝ) * (1 / 2 - (-1 / 2 : ℝ)) + -((r + 1 : ℕ) : ℝ) = -2 := by
        dsimp only [r]; push_cast; ring
      rw [hexp]
    have hlint_M : (∫⁻ t : ℝ, ‖(rayClassLFunctionData ψ).feFactor ((-1 / 2 : ℂ) + (t : ℂ) * I) /
        rieszDenom r ((-1 / 2 : ℂ) + (t : ℂ) * I)‖₊ ∂volume) ≠ ⊤ := by
      have hker_int' : Integrable (fun t : ℝ ↦
          (rayClassLFunctionData ψ).feFactor ((-1 / 2 : ℂ) + (t : ℂ) * I) /
            rieszDenom r ((-1 / 2 : ℂ) + (t : ℂ) * I)) := by
        simpa using hker_int
      exact hker_int'.hasFiniteIntegral.ne
    have hFub_cond : ∑' n : ℕ, ∫⁻ t : ℝ, ‖f n t‖₊ ∂volume ≠ ⊤ := by
      let M_enn : ENNReal := ∫⁻ t : ℝ,
        ‖(rayClassLFunctionData ψ).feFactor ((-1 / 2 : ℂ) + (t : ℂ) * I) /
          rieszDenom r ((-1 / 2 : ℂ) + (t : ℂ) * I)‖₊ ∂volume
      have hterm_lint : ∀ n : ℕ,
          ∫⁻ t : ℝ, ‖f n t‖₊ ∂volume =
            ENNReal.ofReal
              (if 1 ≤ n then ‖b n‖ * (n : ℝ) ^ (-3 / 2 : ℝ) * x ^ (-1 / 2 : ℝ) else 0) *
              M_enn := fun n ↦ by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [f]
        · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
          have hnx_pos : (0 : ℝ) < n * x := mul_pos hn_pos hx_pos
          have heq_nnnorm : ∀ t : ℝ, (‖f n t‖₊ : ENNReal) =
              ENNReal.ofReal (‖b n‖ * (n : ℝ) ^ (-3 / 2 : ℝ) * x ^ (-1 / 2 : ℝ)) *
                (‖(rayClassLFunctionData ψ).feFactor ((-1 / 2 : ℂ) + (t : ℂ) * I) /
                  rieszDenom r ((-1 / 2 : ℂ) + (t : ℂ) * I)‖₊ : ENNReal) := fun t ↦ by
            have hnorm_eq : ‖f n t‖ =
                (‖b n‖ * (n : ℝ) ^ (-3 / 2 : ℝ) * x ^ (-1 / 2 : ℝ)) *
                  ‖(rayClassLFunctionData ψ).feFactor ((-1 / 2 : ℂ) + (t : ℂ) * I) /
                    rieszDenom r ((-1 / 2 : ℂ) + (t : ℂ) * I)‖ := by
              simp only [f, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.succ_le_of_lt hn) h,
                norm_mul, norm_div]
              rw [Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnx_pos]
              have hre : ((-1 / 2 : ℂ) + (t : ℂ) * I).re = -1 / 2 := by simp
              rw [hre, Real.mul_rpow hn_pos.le hx_pos.le]
              have hn_split : (n : ℝ)⁻¹ * (n : ℝ) ^ (-1 / 2 : ℝ) = (n : ℝ) ^ (-3 / 2 : ℝ) := by
                rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]
                norm_num
              calc (‖b n‖ / (n : ℝ)) *
                    (‖(rayClassLFunctionData ψ).feFactor ((-1 / 2 : ℂ) + (t : ℂ) * I)‖ *
                      ((n : ℝ) ^ (-1 / 2 : ℝ) * x ^ (-1 / 2 : ℝ)) /
                      ‖rieszDenom r ((-1 / 2 : ℂ) + (t : ℂ) * I)‖)
                  = (‖b n‖ * ((n : ℝ)⁻¹ * (n : ℝ) ^ (-1 / 2 : ℝ)) * x ^ (-1 / 2 : ℝ)) *
                      (‖(rayClassLFunctionData ψ).feFactor ((-1 / 2 : ℂ) + (t : ℂ) * I)‖ /
                        ‖rieszDenom r ((-1 / 2 : ℂ) + (t : ℂ) * I)‖) := by
                      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
                _ = (‖b n‖ * (n : ℝ) ^ (-3 / 2 : ℝ) * x ^ (-1 / 2 : ℝ)) *
                      (‖(rayClassLFunctionData ψ).feFactor ((-1 / 2 : ℂ) + (t : ℂ) * I)‖ /
                        ‖rieszDenom r ((-1 / 2 : ℂ) + (t : ℂ) * I)‖) := by rw [hn_split]
            simp only [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
            rw [hnorm_eq, ENNReal.ofReal_mul (by positivity)]
          simp only [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.succ_le_of_lt hn) h]
          simp_rw [heq_nnnorm]
          exact MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      have hsum_coeff : Summable (fun n : ℕ ↦
          if 1 ≤ n then ‖b n‖ * (n : ℝ) ^ (-3 / 2 : ℝ) * x ^ (-1 / 2 : ℝ) else 0) := by
        obtain ⟨C_K, _, hS_bd⟩ := exists_sum_dedekindZetaCoeff_Icc_le K
        have htail := (abel_tsum_tail_rpow_neg_le
          (fun m ↦ Nat.cast_nonneg (dedekindZetaCoeff K m)) hS_bd
          (by norm_num : (1 : ℝ) < 3 / 2) le_rfl).1
        rw [← summable_nat_add_iff 2]
        rw [← summable_nat_add_iff 2] at htail
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
          (htail.mul_right (x ^ (-1 / 2 : ℝ)))
        have hm1 : 1 < m + 2 := by omega
        have hm0 : 1 ≤ m + 2 := by omega
        simp only [ite_eq_left_iff.mpr fun h ↦ absurd hm0 h,
          ite_eq_left_iff.mpr fun h ↦ absurd hm1 h]
        dsimp only [b]
        have h1 := norm_normCoeff_unitary_le_dedekind ψ.character⁻¹.toUnitaryIdealWeight (m + 2)
        have hexp : -(3 / 2 : ℝ) = -3 / 2 := by norm_num
        rw [hexp]
        gcongr
      simp_rw [hterm_lint]
      rw [ENNReal.tsum_mul_right]
      exact ENNReal.mul_ne_top hsum_coeff.tsum_ofReal_ne_top hlint_M
    have hFub : ∫ t : ℝ, F ((-1 / 2 : ℂ) + (t : ℂ) * I) = ∑' n : ℕ, ∫ t : ℝ, f n t := by
      simp_rw [hF_tsum]
      refine MeasureTheory.integral_tsum (fun n ↦ ?_) hFub_cond
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa [f] using aestronglyMeasurable_const
      · have hnx_pos : 0 < (n : ℝ) * x := mul_pos (Nat.cast_pos.mpr hn) hx_pos
        have hcont_n : Continuous (fun t : ℝ ↦ f n t) := by
          have heq : (fun t : ℝ ↦ f n t) = fun t : ℝ ↦ (b n / (n : ℂ)) *
              (((n * x : ℝ) : ℂ) ^ ((-1 / 2 : ℂ) + (t : ℂ) * I) *
                ((rayClassLFunctionData ψ).feFactor ((-1 / 2 : ℂ) + (t : ℂ) * I) /
                  rieszDenom r ((-1 / 2 : ℂ) + (t : ℂ) * I))) := by
            ext t
            simp only [f, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.succ_le_of_lt hn) h]
            ring
          rw [heq]
          refine continuous_const.mul (Continuous.mul ?_ ?_)
          · have hcomp : Continuous (fun t : ℝ ↦ (-1 / 2 : ℂ) + (t : ℂ) * I) :=
              continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
            have hcp_eq : (fun t : ℝ ↦ ((n * x : ℝ) : ℂ) ^ ((-1 / 2 : ℂ) + (t : ℂ) * I)) =
                fun t : ℝ ↦ Complex.exp (Complex.log ((n * x : ℝ) : ℂ) *
                  ((-1 / 2 : ℂ) + (t : ℂ) * I)) := by
              ext t; rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hnx_pos.ne')]
            rw [hcp_eq]
            exact (continuous_const.mul hcomp).cexp
          · have hcomp : Continuous (fun t : ℝ ↦ (-1 / 2 : ℂ) + (t : ℂ) * I) :=
              continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
            have hfe_c : Continuous (fun t : ℝ ↦
                (rayClassLFunctionData ψ).feFactor ((-1 / 2 : ℂ) + (t : ℂ) * I)) :=
              ContinuousOn.comp_continuous (s := {s : ℂ | s.re < 1}) (fun s hs ↦
                (PaperLib.LSeries.analyticAt_rayClassFeFactor_of_re_lt_one
                  ψ hs).continuousAt.continuousWithinAt)
                hcomp (fun t ↦ by
                  rw [Set.mem_ofPred_eq]
                  have hre : ((-1 / 2 : ℂ) + (t : ℂ) * I).re = -1 / 2 := by simp
                  linarith)
            have hden_c : Continuous (fun t : ℝ ↦ rieszDenom r ((-1 / 2 : ℂ) + (t : ℂ) * I)) :=
              (continuous_iff_continuousAt.mpr fun z ↦
                (analyticAt_rieszDenom r z).continuousAt).comp hcomp
            have hden_ne : ∀ t : ℝ, rieszDenom r ((-1 / 2 : ℂ) + (t : ℂ) * I) ≠ 0 := fun t h0 ↦ by
              obtain ⟨j, _, hj⟩ := (rieszDenom_eq_zero_iff r _).mp h0
              have hre : ((-1 / 2 : ℂ) + (t : ℂ) * I).re = -1 / 2 := by simp
              rw [hj] at hre
              simp only [neg_re, natCast_re] at hre
              have h2 : (1 : ℝ) = 2 * (j : ℝ) := by linarith
              exact absurd (by exact_mod_cast h2 : (1 : ℕ) = 2 * j) (by omega)
            exact hfe_c.div hden_c hden_ne
        exact hcont_n.aestronglyMeasurable
    have h2pi_ne' : (2 : ℂ) * (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have hterm_int : ∀ n : ℕ, ((2 * π : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, f n t =
        if 1 ≤ n then
          (b n / (n : ℂ)) * landauMellinIntegral ψ r (-1 / 2) (n * x)
        else 0 := fun n ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [f]
      · simp only [f, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.succ_le_of_lt hn) h]
        rw [MeasureTheory.integral_const_mul, landauMellinIntegral_def]
        simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
        ring
    rw [hshift_2, mul_add,
      show (r.factorial : ℂ) / ((2 * π : ℝ) : ℂ) *
          (2 * (π : ℂ) * ∑ ρ ∈ S, TauCeti.Contour.residue F ρ) =
          (r.factorial : ℂ) * ∑ ρ ∈ S, TauCeti.Contour.residue F ρ by
        push_cast; field_simp [h2pi_ne'],
      hres_sum,
      show (r.factorial : ℂ) / ((2 * π : ℝ) : ℂ) *
          ∫ t : ℝ, F (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) =
        (r.factorial : ℂ) * (((2 * π : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, F ((-1 / 2 : ℂ) + (t : ℂ) * I)) by
        push_cast; ring,
      hFub, ← tsum_mul_left]
    congr 2
    exact tsum_congr hterm_int
  refine hLHS_orth.trans (Eq.trans ?_ (by rfl))
  simp_rw [hper_shift, mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hterm1 : ((Fintype.card (RayClassGroup 𝔪) : ℂ))⁻¹ *
      ∑ χ : RayClassCharacter 𝔪, (χ c : ℂ)⁻¹ *
        ((x : ℂ) ^ r *
          if χ = 1 then
            (NumberField.dedekindZeta_residue K : ℂ) * (x : ℂ) / ((r + 1 : ℕ) : ℂ)
          else 0) =
      (rayClassIdealMainTerm 𝔪 : ℂ) / ((r + 1 : ℕ) : ℂ) * (x : ℂ) ^ (r + 1) := by
    have heq_sum : ∑ χ : RayClassCharacter 𝔪, (χ c : ℂ)⁻¹ *
        ((x : ℂ) ^ r *
          if χ = 1 then
            (NumberField.dedekindZeta_residue K : ℂ) * (x : ℂ) / ((r + 1 : ℕ) : ℂ)
          else 0) =
        (x : ℂ) ^ (r + 1) * ((NumberField.dedekindZeta_residue K : ℂ) / ((r + 1 : ℕ) : ℂ)) := by
      have hsingle : ∀ χ : RayClassCharacter 𝔪,
          (χ c : ℂ)⁻¹ * ((x : ℂ) ^ r *
            if χ = 1 then
              (NumberField.dedekindZeta_residue K : ℂ) * (x : ℂ) / ((r + 1 : ℕ) : ℂ)
            else 0) =
            if χ = 1 then
              (x : ℂ) ^ (r + 1) * ((NumberField.dedekindZeta_residue K : ℂ) / ((r + 1 : ℕ) : ℂ))
            else 0 := fun χ ↦ by
        by_cases hχ1 : χ = 1
        · subst hχ1; simp [pow_succ]; ring
        · simp [hχ1]
      simp_rw [hsingle]
      simp
    rw [heq_sum, rayClassIdealMainTerm_eq, hsupp, Finset.prod_empty, mul_one,
      Nat.card_eq_fintype_card]
    push_cast
    ring
  have hterm2 : ((Fintype.card (RayClassGroup 𝔪) : ℂ))⁻¹ *
      ∑ χ : RayClassCharacter 𝔪, (χ c : ℂ)⁻¹ * ((x : ℂ) ^ r * heckeLFunctionC χ 0) =
      (((Fintype.card (RayClassGroup 𝔪) : ℂ))⁻¹ *
        ∑ χ : RayClassCharacter 𝔪, (χ c : ℂ)⁻¹ * heckeLFunctionC χ 0) * (x : ℂ) ^ r := by
    have hmul : ∑ χ : RayClassCharacter 𝔪, (χ c : ℂ)⁻¹ * ((x : ℂ) ^ r * heckeLFunctionC χ 0) =
        (∑ χ : RayClassCharacter 𝔪, (χ c : ℂ)⁻¹ * heckeLFunctionC χ 0) * (x : ℂ) ^ r := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun χ _ ↦ by ring
    rw [hmul]
    ring
  have hterm3 : ((Fintype.card (RayClassGroup 𝔪) : ℂ))⁻¹ *
      ∑ χ : RayClassCharacter 𝔪, (χ c : ℂ)⁻¹ *
        ((x : ℂ) ^ r * ((r.factorial : ℂ) *
          ∑' n : ℕ, if 1 ≤ n then
            ((normCoeff K
                (PrimitiveRayClassCharacter.of
                  χ).character⁻¹.toUnitaryIdealWeight.toIdealArithmeticFunction) n / (n : ℂ)) *
              landauMellinIntegral (PrimitiveRayClassCharacter.of χ) r (-1 / 2) (n * x)
          else 0)) =
      (r.factorial : ℂ) * ((Fintype.card (RayClassGroup 𝔪) : ℂ))⁻¹ *
        ∑ χ : RayClassCharacter 𝔪, (χ c : ℂ)⁻¹ *
          ∑' n : ℕ, if 1 ≤ n then
            ((normCoeff K
                (PrimitiveRayClassCharacter.of
                  χ).character⁻¹.toUnitaryIdealWeight.toIdealArithmeticFunction) n /
              (n : ℂ) ^ (r + 1)) *
              ((n * x : ℝ) : ℂ) ^ r *
              landauMellinIntegral (PrimitiveRayClassCharacter.of χ) r (-1 / 2) (n * x)
          else 0 := by
    have hswap : ∀ χ : RayClassCharacter 𝔪,
        (χ c : ℂ)⁻¹ * ((x : ℂ) ^ r * ((r.factorial : ℂ) *
          ∑' n : ℕ, if 1 ≤ n then
            ((normCoeff K
                (PrimitiveRayClassCharacter.of
                  χ).character⁻¹.toUnitaryIdealWeight.toIdealArithmeticFunction) n / (n : ℂ)) *
              landauMellinIntegral (PrimitiveRayClassCharacter.of χ) r (-1 / 2) (n * x)
          else 0)) =
        (r.factorial : ℂ) * ((χ c : ℂ)⁻¹ *
          ∑' n : ℕ, if 1 ≤ n then
            ((normCoeff K
                (PrimitiveRayClassCharacter.of
                  χ).character⁻¹.toUnitaryIdealWeight.toIdealArithmeticFunction) n /
              (n : ℂ) ^ (r + 1)) *
              ((n * x : ℝ) : ℂ) ^ r *
              landauMellinIntegral (PrimitiveRayClassCharacter.of χ) r (-1 / 2) (n * x)
          else 0) := fun χ ↦ by
      rw [mul_left_comm ((x : ℂ) ^ r) (r.factorial : ℂ),
        mul_left_comm (χ c : ℂ)⁻¹ (r.factorial : ℂ)]
      congr 2
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        simp only [Nat.succ_le_of_lt hn, ↓reduceIte]
        push_cast
        rw [mul_pow, pow_succ]
        field_simp [hn_ne]
        ring
    simp_rw [hswap, ← Finset.mul_sum]
    ring
  rw [mul_add, mul_add, hterm1, hterm2, hterm3]

end ContourShift

end PaperLib.NumberField
