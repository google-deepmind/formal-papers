/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeCharacterL
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeContinuation
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.VonMangoldt

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.NumberTheory.ArithmeticDirichletSeries.AbelSummation
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.VonMangoldtCoeff
import TauCeti.NumberTheory.ArithmeticDirichletSeries.HigherPrimePowers
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Boundary
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.DedekindZeta
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Psi
import TauCeti.NumberTheory.LFunctions.PrimeIdealBoundary
import TauCeti.NumberTheory.LSeries.WienerIkehara.SharpCutoff
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent

/-!
# Prime-ideal cancellation for unitary Hecke characters

For every number field `K` (universe-polymorphic `K : Type*`) and every unitary Hecke character
`χ : HeckeCharacter K` (`χ.shift = 0`) that is not a pure imaginary norm power
(`∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * t)`), this file combines:
- analytic continuation on `{s | 0 < s.re}`
  (`exists_analyticOnNhd_eqOn_LSeries_unitaryHeckeCharacter`),
- nonvanishing on `{s | 1 ≤ s.re}` (`unitaryHeckeLFunction_ne_zero_of_one_le_re`),
- the Wiener-Ikehara Tauberian theorem (`LSeries.wienerIkehara`) applied to the nonnegative
  shifted von Mangoldt sums `Λ_K(A) * (1 + Re(c * χ(A)))`,
- higher prime power removal (`standardPrimePowerRemoval`), and
- Abel summation (`primeSummatory_div_log_eq_div_log_add_integral`),

to prove that for any finite set `S` of primes,
`∑_{v ∉ S, N(v) ≤ x} χ(v) = o(x / log x)` as `x → ∞`.
-/

public noncomputable section

open Asymptotics Complex Filter IsDedekindDomain MeasureTheory NumberField Set
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
  Topology
open scoped BigOperators NumberField nonZeroDivisors

namespace TauCeti.LFunctions

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Conjugate weight and logarithmic-derivative series -/

/-- For a unitary Hecke character `χ`, the weight of `χ⁻¹` is the complex conjugate of the weight
of `χ`. -/
private theorem unitaryHeckeWeight_inv_eq_conj (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    unitaryHeckeWeight χ⁻¹ (by rw [HeckeCharacter.shift_inv, hχ, neg_zero]) =
      (unitaryHeckeWeight χ hχ).conj := by
  apply Subtype.ext
  apply MultiplicativeIdealWeight.ext_heightOneSpectrum
  intro v
  rw [UnitaryIdealWeight.val_conj, MultiplicativeIdealWeight.conj_apply]
  have hcond_inv : χ⁻¹.finiteConductor = χ.finiteConductor := by
    rw [HeckeCharacter.finiteConductor_inv]
  by_cases hv : v.asIdeal ∣ χ.finiteConductor
  · have hv_inv : v.asIdeal ∣ χ⁻¹.finiteConductor := hcond_inv.symm ▸ hv
    have hnot : ¬ (finiteConductorModulus χ).IsCoprimeTo v.asIdeal := fun hc ↦
      (Modulus.isCoprimeTo_iff.mp hc).2 v ((Modulus.mem_support_iff _ v).mpr hv) dvd_rfl
    have hnot_inv : ¬ (finiteConductorModulus χ⁻¹).IsCoprimeTo v.asIdeal := fun hc ↦
      (Modulus.isCoprimeTo_iff.mp hc).2 v ((Modulus.mem_support_iff _ v).mpr hv_inv) dvd_rfl
    rw [val_unitaryHeckeWeight, val_unitaryHeckeWeight,
      heckeMultiplicativeWeight_apply_of_not_isCoprimeTo χ hnot,
      heckeMultiplicativeWeight_apply_of_not_isCoprimeTo χ⁻¹ hnot_inv, map_zero]
  · have hv_inv : ¬ v.asIdeal ∣ χ⁻¹.finiteConductor := hcond_inv.symm ▸ hv
    obtain ⟨u, hu⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
    have hu' := v.isUniformizer_iff_valued_eq_exp_neg_one.mp hu
    rw [val_unitaryHeckeWeight, val_unitaryHeckeWeight,
      heckeMultiplicativeWeight_apply_prime χ hv u hu',
      heckeMultiplicativeWeight_apply_prime χ⁻¹ hv_inv u hu',
      HeckeCharacter.finiteComponent_inv]
    change (((χ.finiteComponent v u)⁻¹ : ℂˣ) : ℂ) = _
    rw [Units.val_inv_eq_inv_val]
    have hnorm1 : ‖(χ.finiteComponent v u : ℂ)‖ = 1 := by
      rw [HeckeCharacter.finiteComponent_apply, HeckeCharacter.norm_apply_eq_rpow_shift, hχ,
        Real.rpow_zero]
    exact Complex.inv_eq_conj hnorm1

/-- On `Re s > 1`, the Dirichlet series of the von Mangoldt transform of `unitaryHeckeWeight χ hχ`
converges to `-deriv f s / f s` for any analytic continuation `f` of `L(χ, s)`. -/
private theorem hasSum_idealTerm_vonMangoldtTransform_unitary
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    {f : ℂ → ℂ} (hf_eq : Set.EqOn f
      (LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction))
      {s : ℂ | 1 < s.re})
    {s : ℂ} (hs : 1 < s.re) :
    HasSum (idealTerm K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction.vonMangoldtTransform s)
      (-deriv f s / f s) := by
  set w := unitaryHeckeWeight χ hχ
  have habs : idealAbscissaOfAbsConv K w.val.toIdealArithmeticFunction < s.re :=
    idealAbscissaOfAbsConv_lt_re_of_bounded (C := 1) (fun I ↦ by
      simpa [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] using w.norm_le_one I) hs
  have hsum := IdealArithmeticFunction.summable_idealTerm_vonMangoldtTransform habs
  have hlog := MultiplicativeIdealWeight.logDeriv_LSeries_eq_neg_tsum_vonMangoldtTransform w.val
      habs
  have hopen : {z : ℂ | 1 < z.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  have hderiv_eq : deriv f s =
      deriv (LSeries (normCoeff K w.val.toIdealArithmeticFunction)) s := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hopen] with z hz
    rw [hf_eq hz, UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
  have hf_val : f s = LSeries (normCoeff K w.val.toIdealArithmeticFunction) s := by
    rw [hf_eq hs, UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
  have hval : -deriv f s / f s =
      ∑' I, idealTerm K w.val.toIdealArithmeticFunction.vonMangoldtTransform s I := by
    rw [hderiv_eq, hf_val, neg_div, ← logDeriv_apply, hlog, neg_neg]
  rw [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val, hval]
  exact hsum.hasSum

/-! ### 2. Wiener-Ikehara cancellation for the weighted Chebyshev function -/

/-- For a unitary Hecke character `χ` not equal to `normPow (I * t)`, the von Mangoldt weighted
summatory function satisfies `∑_{N(A) ≤ x} χ(A) Λ_K(A) = o(x)`. -/
theorem isLittleO_idealSummatory_vonMangoldtTransform_unitaryHeckeWeight
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * t)) :
    (fun x : ℝ ↦ idealSummatory K (IdealArithmeticFunction.vonMangoldtTransform
      (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) x) =o[atTop]
      fun x : ℝ ↦ x := by
  set w := unitaryHeckeWeight χ hχ
  have hχ_inv : χ⁻¹.shift = 0 := by rw [HeckeCharacter.shift_inv, hχ, neg_zero]
  have hnt_inv : ∀ t : ℝ, χ⁻¹ ≠ HeckeCharacter.normPow K (Complex.I * t) := by
    intro t ht
    apply hnt (-t)
    have hinv := congrArg Inv.inv ht
    rw [inv_inv, ← HeckeCharacter.normPow_neg] at hinv
    rwa [show -(Complex.I * (t : ℂ)) = Complex.I * ((-t : ℝ) : ℂ) by push_cast; ring] at hinv
  obtain ⟨f, hf_an, hf_eq⟩ := exists_analyticOnNhd_eqOn_LSeries_unitaryHeckeCharacter hχ hnt
  obtain ⟨f_inv, hf_inv_an, hf_inv_eq⟩ :=
    exists_analyticOnNhd_eqOn_LSeries_unitaryHeckeCharacter hχ_inv hnt_inv
  have hf_ne : ∀ s : ℂ, 1 ≤ s.re → f s ≠ 0 := fun _ hs ↦
    unitaryHeckeLFunction_ne_zero_of_one_le_re hχ hnt hf_an hf_eq hs
  have hf_inv_ne : ∀ s : ℂ, 1 ≤ s.re → f_inv s ≠ 0 := fun _ hs ↦
    unitaryHeckeLFunction_ne_zero_of_one_le_re hχ_inv hnt_inv hf_inv_an hf_inv_eq hs
  set B := LFunctions.primeIdealVonMangoldtBoundary K
  have hre_dir (c : ℂ) (hc : ‖c‖ = 1) :
      Tendsto (fun x : ℝ ↦ x⁻¹ * (c * idealSummatory K
          w.toIdealArithmeticFunction.vonMangoldtTransform x).re) atTop (𝓝 0) := by
    let a_id_real : (Ideal (𝓞 K))⁰ → ℝ := fun I ↦
      (IdealArithmeticFunction.vonMangoldt I).re * (1 + (c * w.val (I : Ideal (𝓞 K))).re)
    let a : ℕ → ℝ := fun n ↦ ∑ I ∈ Ideal.absNormFiber (𝓞 K) n, a_id_real I
    have ha_nonneg : 0 ≤ a := fun n ↦ by
      refine Finset.sum_nonneg fun I _ ↦ mul_nonneg ?_ ?_
      · by_cases hpp : IsPrimePow (I : Ideal (𝓞 K))
        · obtain ⟨P, n, hP, hn, hI⟩ := hpp
          have hP0 : P ≠ ⊥ := hP.ne_zero
          rw [IdealArithmeticFunction.vonMangoldt_apply_of_eq_prime_pow hP hn hI,
            Complex.ofReal_re]
          exact Real.log_nonneg (by
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr
              ((Ideal.absNorm_eq_zero_iff (I := P)).not.mpr hP0))
        · rw [IdealArithmeticFunction.vonMangoldt_eq_zero_of_not_isPrimePow hpp, Complex.zero_re]
      · have hle : |(c * w.val (I : Ideal (𝓞 K))).re| ≤ 1 := by
          calc |(c * w.val (I : Ideal (𝓞 K))).re|
              ≤ ‖c * w.val (I : Ideal (𝓞 K))‖ := Complex.abs_re_le_norm _
            _ = ‖c‖ * ‖w.val (I : Ideal (𝓞 K))‖ := norm_mul _ _
            _ ≤ 1 * 1 := by rw [hc]; exact mul_le_mul_of_nonneg_left (w.norm_le_one I) zero_le_one
            _ = 1 := one_mul 1
        linarith [(abs_le.mp hle).1]
    have hvonM_real (I : (Ideal (𝓞 K))⁰) :
        ((IdealArithmeticFunction.vonMangoldt I).re : ℂ) =
          IdealArithmeticFunction.vonMangoldt I := by
      by_cases hpp : IsPrimePow (I : Ideal (𝓞 K))
      · obtain ⟨P, n, hP, hn, hI⟩ := hpp
        rw [IdealArithmeticFunction.vonMangoldt_apply_of_eq_prime_pow hP hn hI,
          Complex.ofReal_re]
      · rw [IdealArithmeticFunction.vonMangoldt_eq_zero_of_not_isPrimePow hpp, Complex.zero_re,
          Complex.ofReal_zero]
    have hw_inv_eq (I : (Ideal (𝓞 K))⁰) :
        (unitaryHeckeWeight χ⁻¹ hχ_inv).val (I : Ideal (𝓞 K)) =
          starRingEnd ℂ (w.val (I : Ideal (𝓞 K))) := by
      rw [unitaryHeckeWeight_inv_eq_conj χ hχ, UnitaryIdealWeight.val_conj,
        MultiplicativeIdealWeight.conj_apply]
    let comb : IdealArithmeticFunction K := fun I ↦
      IdealArithmeticFunction.vonMangoldt I +
        (c / 2) * w.toIdealArithmeticFunction.vonMangoldtTransform I +
        (starRingEnd ℂ c / 2) *
          (unitaryHeckeWeight χ⁻¹ hχ_inv).toIdealArithmeticFunction.vonMangoldtTransform I
    have ha_eq_normCoeff (n : ℕ) : (a n : ℂ) = normCoeff K comb n := by
      dsimp only [a, a_id_real]
      rw [Complex.ofReal_sum, normCoeff_eq_sum_absNormFiber]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [Complex.ofReal_mul, hvonM_real I, Complex.ofReal_add, Complex.ofReal_one]
      have hre_conj : ((c * w.val (I : Ideal (𝓞 K))).re : ℂ) =
          (c * w.val (I : Ideal (𝓞 K)) + starRingEnd ℂ (c * w.val (I : Ideal (𝓞 K)))) / 2 := by
        rw [Complex.add_conj]
        push_cast; ring
      rw [hre_conj, map_mul, ← hw_inv_eq I]
      simp only [comb, IdealArithmeticFunction.vonMangoldtTransform_apply,
        UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
        MultiplicativeIdealWeight.toIdealArithmeticFunction_apply]
      ring
    let F : ℂ → ℂ := fun s ↦
      (-deriv (dedekindZeta K) s / dedekindZeta K s) +
        (c / 2) * (-deriv f s / f s) +
        (starRingEnd ℂ c / 2) * (-deriv f_inv s / f_inv s)
    let G : ℂ → ℂ := fun s ↦
      (if hs : 1 ≤ s.re then B.remainder ⟨s, hs⟩ else 0) +
        (c / 2) * (-deriv f s / f s) +
        (starRingEnd ℂ c / 2) * (-deriv f_inv s / f_inv s)
    have hF : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n ↦ (a n : ℂ)) s (F s) := by
      intro s hs
      have h1 := hasSum_idealTerm_vonMangoldt (K := K) hs
      have h2 := hasSum_idealTerm_vonMangoldtTransform_unitary hχ hf_eq hs
      have h3 := hasSum_idealTerm_vonMangoldtTransform_unitary hχ_inv hf_inv_eq hs
      have hcomb : HasSum (idealTerm K comb s) (F s) := by
        have hsum_all := (h1.add (h2.mul_left (c / 2))).add (h3.mul_left (starRingEnd ℂ c / 2))
        refine hsum_all.congr_fun fun I ↦ ?_
        simp only [comb, idealTerm_def]
        ring
      have hreg := regroupByNorm K hcomb
      rwa [show (fun n ↦ (a n : ℂ)) = ⇑(normCoeff K comb) from funext ha_eq_normCoeff]
    have hG_cont : ContinuousOn G {s : ℂ | 1 ≤ s.re} := by
      have hB_cont : ContinuousOn (fun s : ℂ ↦ if hs : 1 ≤ s.re then B.remainder ⟨s, hs⟩ else 0)
          {s : ℂ | 1 ≤ s.re} := by
        rw [continuousOn_iff_continuous_domRestrict]
        change Continuous (fun s : {s : ℂ // 1 ≤ s.re} ↦ if hs : 1 ≤ (s : ℂ).re then
          B.remainder ⟨s, hs⟩ else 0)
        exact B.continuous_remainder.congr fun s ↦ by simp [s.property]
      have hf_log_cont : ContinuousOn (fun s : ℂ ↦ -deriv f s / f s) {s : ℂ | 1 ≤ s.re} :=
        fun s hs ↦ by
          have hs0 : 0 < s.re := zero_lt_one.trans_le hs
          have h1 : ContinuousAt (deriv f) s := (hf_an.deriv s hs0).continuousAt
          have h2 : ContinuousAt f s := (hf_an s hs0).continuousAt
          exact (h1.neg.div h2 (hf_ne s hs)).continuousWithinAt
      have hf_inv_log_cont :
          ContinuousOn (fun s : ℂ ↦ -deriv f_inv s / f_inv s) {s : ℂ | 1 ≤ s.re} :=
        fun s hs ↦ by
          have hs0 : 0 < s.re := zero_lt_one.trans_le hs
          have h1 : ContinuousAt (deriv f_inv) s := (hf_inv_an.deriv s hs0).continuousAt
          have h2 : ContinuousAt f_inv s := (hf_inv_an s hs0).continuousAt
          exact (h1.neg.div h2 (hf_inv_ne s hs)).continuousWithinAt
      exact (hB_cont.add (continuousOn_const.mul hf_log_cont)).add
        (continuousOn_const.mul hf_inv_log_cont)
    have hGF : ∀ s : ℂ, 1 < s.re → G s = F s - (1 : ℝ) / (s - 1) := by
      intro s hs
      have hB_eq : B.remainder ⟨s, hs.le⟩ = -deriv (dedekindZeta K) s / dedekindZeta K s -
          1 / (s - 1) := by
        have h := B.remainder_eq ⟨s, hs⟩
        have hser : B.series ⟨s, hs⟩ = -deriv (dedekindZeta K) s / dedekindZeta K s :=
          (B.hasSum ⟨s, hs⟩).LSeries_eq.symm.trans
            (LSeriesHasSum_primeVonMangoldtCoeff_univ hs).LSeries_eq
        simpa [hser] using h
      dsimp only [G, F]
      rw [dite_eq_left hs.le, hB_eq, Complex.ofReal_one]
      ring
    have hwi := LSeries.wienerIkehara (a := a) (F := F) (G := G) (κ := 1)
      ha_nonneg hF hG_cont hGF
    have hpsi : Tendsto (fun x : ℝ ↦ x⁻¹ * primePsi K Set.univ x) atTop (𝓝 1) :=
      B.tendsto_inv_mul_primePsi
    have hsum_split (x : ℝ) :
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) =
          primePsi K Set.univ x +
            (c * idealSummatory K w.toIdealArithmeticFunction.vonMangoldtTransform x).re := by
      have hpsi_eq : (primePsi K Set.univ x : ℂ) =
          idealSummatory K IdealArithmeticFunction.vonMangoldt x := by
        rw [primePsi_eq_sum_range, idealSummatory_eq_sum_Icc_normCoeff,
          Nat.range_succ_eq_Icc_zero, ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le _),
          Finset.sum_insert (by simp),
          primeVonMangoldtCoeff_eq_zero_of_not_isPrimePow (K := K) Set.univ (n := 0)
            not_isPrimePow_zero, zero_add, Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun n _ ↦ (normCoeff_vonMangoldt n).symm
      have hre_comb :
          ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n : ℝ) : ℂ) =
            (primePsi K Set.univ x : ℂ) +
              (c / 2) * idealSummatory K w.toIdealArithmeticFunction.vonMangoldtTransform x +
              (starRingEnd ℂ c / 2) * idealSummatory K
                (unitaryHeckeWeight χ⁻¹ hχ_inv).toIdealArithmeticFunction.vonMangoldtTransform
                x := by
        rw [Complex.ofReal_sum]
        simp_rw [ha_eq_normCoeff]
        rw [← idealSummatory_eq_sum_Icc_normCoeff, hpsi_eq]
        simp only [idealSummatory_apply, comb, Finset.sum_add_distrib, Finset.mul_sum]
      have hconj_sum :
          idealSummatory K
            (unitaryHeckeWeight χ⁻¹ hχ_inv).toIdealArithmeticFunction.vonMangoldtTransform x =
          starRingEnd ℂ
            (idealSummatory K w.toIdealArithmeticFunction.vonMangoldtTransform x) := by
        rw [idealSummatory_apply, idealSummatory_apply, map_sum]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        simp only [IdealArithmeticFunction.vonMangoldtTransform_apply,
          UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
          MultiplicativeIdealWeight.toIdealArithmeticFunction_apply, map_mul, hw_inv_eq I]
        congr 1
        rw [← hvonM_real I, Complex.conj_ofReal]
      rw [hconj_sum] at hre_comb
      have hre := congrArg Complex.re hre_comb
      have haux (z : ℂ) :
          ((c / 2) * z + (starRingEnd ℂ c / 2) * starRingEnd ℂ z).re = (c * z).re := by
        have hcz : (c / 2) * z + (starRingEnd ℂ c / 2) * starRingEnd ℂ z = ((c * z).re : ℂ) := by
          rw [show (c / 2) * z + (starRingEnd ℂ c / 2) * starRingEnd ℂ z =
            (c * z + starRingEnd ℂ c * starRingEnd ℂ z) / 2 by ring, ← map_mul, Complex.add_conj]
          push_cast; ring
        rw [hcz, Complex.ofReal_re]
      rw [Complex.ofReal_re, Complex.add_re, Complex.add_re, Complex.ofReal_re, add_assoc,
        ← Complex.add_re, haux] at hre
      exact hre
    have hdiff := hwi.sub hpsi
    rw [sub_self] at hdiff
    refine hdiff.congr fun x ↦ ?_
    rw [hsum_split x]; ring
  have hre1 := hre_dir 1 (by simp)
  have him1 := hre_dir (-Complex.I) (by simp)
  have h0_re : Tendsto (fun x : ℝ ↦ x⁻¹ * (idealSummatory K
      w.toIdealArithmeticFunction.vonMangoldtTransform x).re) atTop (𝓝 0) := by
    simpa using hre1
  have h0_im : Tendsto (fun x : ℝ ↦ x⁻¹ * (idealSummatory K
      w.toIdealArithmeticFunction.vonMangoldtTransform x).im) atTop (𝓝 0) := by
    simpa using him1
  have h0_norm : Tendsto (fun x : ℝ ↦ ‖idealSummatory K
      w.toIdealArithmeticFunction.vonMangoldtTransform x‖ / x) atTop (𝓝 0) := by
    refine squeeze_zero' (by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx; positivity)
      (by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
        have hle := Complex.norm_le_abs_re_add_abs_im
          (idealSummatory K w.toIdealArithmeticFunction.vonMangoldtTransform x)
        calc ‖idealSummatory K w.toIdealArithmeticFunction.vonMangoldtTransform x‖ / x
            ≤ (|(idealSummatory K w.toIdealArithmeticFunction.vonMangoldtTransform x).re| +
                |(idealSummatory K w.toIdealArithmeticFunction.vonMangoldtTransform x).im|) / x :=
              div_le_div_of_nonneg_right hle hx.le
          _ = |x⁻¹ * (idealSummatory K w.toIdealArithmeticFunction.vonMangoldtTransform x).re| +
              |x⁻¹ * (idealSummatory K w.toIdealArithmeticFunction.vonMangoldtTransform x).im| := by
            rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hx)]; ring)
      (by simpa using h0_re.abs.add h0_im.abs)
  exact Asymptotics.isLittleO_norm_left.mp
    ((Asymptotics.isLittleO_iff_tendsto' (by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx h0; linarith)).mpr h0_norm)

/-! ### 3. Prime-power removal and Abel summation -/

/-- Higher prime power removal: from `∑_{N(A) ≤ x} w(A) Λ_K(A) = o(x)` to
`∑_{N(P) ≤ x} w(P) log N(P) = o(x)`. -/
private theorem isLittleO_primeSummatory_log_unitaryHeckeWeight
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * t)) :
    (fun x : ℝ ↦ primeSummatory K
      (fun v ↦ (unitaryHeckeWeight χ hχ).val v.asIdeal *
        (Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℂ)) x) =o[atTop] fun x : ℝ ↦ x := by
  set w := unitaryHeckeWeight χ hχ
  have hpsi_o := isLittleO_idealSummatory_vonMangoldtTransform_unitaryHeckeWeight hχ hnt
  have hrem_o : (fun x : ℝ ↦ primePsi K Set.univ x - primeTheta K Set.univ x) =o[atTop]
      fun x : ℝ ↦ x :=
    hasNegligibleHigherPrimePowers_iff.mp (standardPrimePowerRemoval K Set.univ)
  have hdiff_le (x : ℝ) :
      ‖idealSummatory K w.toIdealArithmeticFunction.vonMangoldtTransform x -
          primeSummatory K
            (fun v ↦ w.val v.asIdeal * (Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℂ)) x‖ ≤
        primePsi K Set.univ x - primeTheta K Set.univ x := by
    have h1 : idealSummatory K w.toIdealArithmeticFunction.vonMangoldtTransform x =
        primePowerSummatory K
          (fun A : IdealPrimePower K ↦ w.val (A : Ideal (𝓞 K)) * (primePowerWeight A : ℂ)) x := by
      refine idealSummatory_eq_primePowerSummatory K
        w.toIdealArithmeticFunction.vonMangoldtTransform
        (fun A : IdealPrimePower K ↦ w.val (A : Ideal (𝓞 K)) * (primePowerWeight A : ℂ))
        (fun A ↦ ?_) (fun I hI ↦ ?_) x
      · rw [IdealArithmeticFunction.vonMangoldtTransform_apply,
          UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
          MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
          vonMangoldt_eq_primePowerWeight A]
      · rw [IdealArithmeticFunction.vonMangoldtTransform_apply,
          IdealArithmeticFunction.vonMangoldt_eq_zero_of_not_isPrimePow hI, mul_zero]
    have h2 : primeSummatory K
        (fun v ↦ w.val v.asIdeal * (Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℂ)) x =
        primePowerSummatory K (fun A : IdealPrimePower K ↦
          if Prime (A : Ideal (𝓞 K)) then w.val (A : Ideal (𝓞 K)) * (primePowerWeight A : ℂ)
          else 0) x := by
      rw [primePowerSummatory_eq_primeSummatory K _ (fun A hA ↦ by simp [hA]) x]
      rw [primeSummatory_apply, primeSummatory_apply]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [ite_eq_left (TauCeti.IdealPrimePower.prime_ofPrime v),
        TauCeti.IdealPrimePower.coe_ofPrime, primePowerWeight_ofPrime]
    rw [h1, h2, primePowerSummatory_apply, primePowerSummatory_apply, ← Finset.sum_sub_distrib,
      primePsi_sub_primeTheta, primePowerSummatory_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A _ ↦ ?_)
    have hmem : A ∈ {A : IdealPrimePower K | primePowerBase A ∈ (Set.univ : Set _)} := trivial
    rw [Set.indicator_of_mem hmem]
    by_cases hA : Prime (A : Ideal (𝓞 K))
    · simp [hA]
    · rw [ite_eq_right hA, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (primePowerWeight_nonneg A), higherPrimePowerWeight_of_not_prime hA]
      exact mul_le_of_le_one_left (primePowerWeight_nonneg A) (w.norm_le_one A.val)
  have hdiff_o : (fun x : ℝ ↦
      idealSummatory K w.toIdealArithmeticFunction.vonMangoldtTransform x -
        primeSummatory K
          (fun v ↦ w.val v.asIdeal * (Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℂ)) x) =o[atTop]
      fun x : ℝ ↦ x := by
    have hbo : (fun x : ℝ ↦
        idealSummatory K w.toIdealArithmeticFunction.vonMangoldtTransform x -
          primeSummatory K
            (fun v ↦ w.val v.asIdeal * (Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℂ)) x) =O[atTop]
        fun x : ℝ ↦ primePsi K Set.univ x - primeTheta K Set.univ x := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards with x
      rw [one_mul, Real.norm_of_nonneg (sub_nonneg.mpr (primeTheta_le_primePsi Set.univ x))]
      exact hdiff_le x
    exact hbo.trans_isLittleO hrem_o
  have hsub := hpsi_o.sub hdiff_o
  exact hsub.congr' (Eventually.of_forall fun x ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)

/-- Abel-summation transfer for `o(x)` real-valued prime weights: if `∑_{N(P) ≤ x} w(P) = o(x)`,
then `∑_{N(P) ≤ x} w(P) / log N(P) = o(x / log x)`. -/
private theorem isLittleO_primeSummatory_div_log_of_isLittleO
    (w : HeightOneSpectrum (𝓞 K) → ℝ)
    (hw : primeSummatory K w =o[atTop] fun x : ℝ ↦ x) :
    primeSummatory K (fun v ↦ w v / Real.log (Ideal.absNorm v.asIdeal : ℝ)) =o[atTop]
      fun x : ℝ ↦ x / Real.log x := by
  have heq : (fun x : ℝ ↦
      primeSummatory K (fun v ↦ w v / Real.log (Ideal.absNorm v.asIdeal : ℝ)) x) =
      fun x ↦ primeSummatory K w x / Real.log x +
        ∫ t in Set.Ioc 2 x, primeSummatory K w t / (t * Real.log t ^ 2) :=
    funext fun x ↦ primeSummatory_div_log_eq_div_log_add_integral K w x
  change (fun x : ℝ ↦ primeSummatory K (fun v ↦ w v / Real.log (Ideal.absNorm v.asIdeal : ℝ)) x)
    =o[atTop] fun x : ℝ ↦ x / Real.log x
  rw [heq]
  have h1 : (fun x : ℝ ↦ primeSummatory K w x / Real.log x) =o[atTop]
      fun x : ℝ ↦ x / Real.log x := by
    simpa only [div_eq_mul_inv] using hw.mul_isBigO (isBigO_refl (fun x : ℝ ↦ (Real.log x)⁻¹) _)
  refine h1.add ?_
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp ((Asymptotics.isLittleO_iff.mp hw) (by positivity :
    0 < ε / 8))
  set M : ℝ := max M₀ 2
  have hM2 : 2 ≤ M := le_max_right _ _
  have hM_bound : ∀ t ≥ M, ‖primeSummatory K w t‖ ≤ (ε / 8) * t := fun t ht ↦ by
    have ht0 : 0 ≤ t := by linarith
    simpa [Real.norm_of_nonneg ht0] using hM₀ t ((le_max_left M₀ 2).trans ht)
  set C : ℝ := ‖∫ t in Set.Ioc 2 M, primeSummatory K w t / (t * Real.log t ^ 2)‖
  have hinv_tendsto : Tendsto (fun x : ℝ ↦ C / (x / Real.log x)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hmul := hdiv.const_mul C
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    field_simp [hlog]
  have hsqrt_tendsto : Tendsto (fun x : ℝ ↦ Real.sqrt x / (x / Real.log x)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hsqrt_top : Tendsto Real.sqrt atTop atTop :=
      tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr ⟨(max b 0) ^ 2, fun x hx ↦
        (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hx)⟩
    have h2 : Tendsto (fun x : ℝ ↦ 2 * (Real.log (Real.sqrt x) / Real.sqrt x)) atTop (𝓝 0) := by
      simpa using (hdiv.comp hsqrt_top).const_mul (2 : ℝ)
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
    have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    rw [Real.log_sqrt hx0.le]
    field_simp [hsx, hlog]
    linarith [hsq]
  have hev_C : ∀ᶠ x in atTop, C ≤ (ε / 4) * (x / Real.log x) := by
    filter_upwards [hinv_tendsto.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 4)),
      Filter.eventually_gt_atTop (1 : ℝ)] with x hx1 hx2
    have hpos : 0 < x / Real.log x := div_pos (zero_lt_one.trans hx2) (Real.log_pos hx2)
    exact ((div_lt_iff₀ hpos).mp hx1).le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hev_sqrt : ∀ᶠ x in atTop,
      ((ε / 8) / Real.log 2 ^ 2) * Real.sqrt x ≤ (ε / 4) * (x / Real.log x) := by
    have hbound : 0 < (ε / 4) / ((ε / 8) / Real.log 2 ^ 2) := by positivity
    filter_upwards [hsqrt_tendsto.eventually (Iio_mem_nhds hbound),
      Filter.eventually_gt_atTop (1 : ℝ)] with x hx1 hx2
    have hpos : 0 < x / Real.log x := div_pos (zero_lt_one.trans hx2) (Real.log_pos hx2)
    have hlt := (div_lt_iff₀ hpos).mp hx1
    have hmul := mul_lt_mul_of_pos_left hlt (by positivity : 0 < (ε / 8) / Real.log 2 ^ 2)
    rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)] at hmul
    exact hmul.le
  filter_upwards [hev_C, hev_sqrt, Filter.eventually_ge_atTop (max (M ^ 2) (Real.exp 2))]
    with x hxC hxS hxM
  have hM2_le : M ^ 2 ≤ x := (le_max_left _ _).trans hxM
  have hexp_le : Real.exp 2 ≤ x := (le_max_right _ _).trans hxM
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr two_pos).trans_le hexp_le
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hlogx_ge : 2 ≤ Real.log x := by
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 2) hexp_le
  have hM_le_sqrt : M ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by linarith) hx0.le]; exact hM2_le
  have hsqrt_le_x : Real.sqrt x ≤ x := by
    rw [Real.sqrt_le_left hx0.le]; nlinarith
  have hM_le_x : M ≤ x := hM_le_sqrt.trans hsqrt_le_x
  have hint_fn (a b : ℝ) (ha : 2 ≤ a) (_hab : a ≤ b) :
      IntegrableOn (fun t : ℝ ↦ primeSummatory K w t / (t * Real.log t ^ 2)) (Set.Ioc a b) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (t * Real.log t ^ 2)⁻¹) (Set.Icc a b) := by
      have hlog : ContinuousOn Real.log (Set.Icc a b) :=
        Real.continuousOn_log.mono fun t ht ↦ by
          have ht2 : 2 ≤ t := ha.trans ht.1
          exact ne_of_gt (by linarith)
      refine (continuousOn_id.mul (hlog.pow 2)).inv₀ fun t ht ↦ ?_
      have ht2 : 2 ≤ t := ha.trans ht.1
      have ht1 : 1 < t := by linarith
      exact mul_ne_zero (by dsimp; linarith) (pow_ne_zero 2 (Real.log_pos ht1).ne')
    have hmul := TauCeti.integrableOn_mul_summatory (N := fun v : HeightOneSpectrum (𝓞 K) ↦
      Ideal.absNorm v.asIdeal) w hcont.integrableOn_Icc
    exact (hmul.mono_set Set.Ioc_subset_Icc_self).congr_fun
      (fun t _ ↦ by rw [div_eq_mul_inv, mul_comm]) measurableSet_Ioc
  have hdisj (a b c : ℝ) : Disjoint (Set.Ioc a b) (Set.Ioc b c) :=
    Set.disjoint_left.mpr fun t ht1 ht2 ↦ absurd (ht1.2.trans_lt ht2.1) (lt_irrefl _)
  have hsplit1 :
      ∫ t in Set.Ioc 2 x, primeSummatory K w t / (t * Real.log t ^ 2) =
        (∫ t in Set.Ioc 2 M, primeSummatory K w t / (t * Real.log t ^ 2)) +
          ∫ t in Set.Ioc M x, primeSummatory K w t / (t * Real.log t ^ 2) := by
    rw [← MeasureTheory.setIntegral_union (hdisj 2 M x) measurableSet_Ioc
      (hint_fn 2 M le_rfl hM2) (hint_fn M x hM2 hM_le_x), Set.Ioc_union_Ioc_eq_Ioc hM2 hM_le_x]
  have hsplit2 :
      ∫ t in Set.Ioc M x, primeSummatory K w t / (t * Real.log t ^ 2) =
        (∫ t in Set.Ioc M (Real.sqrt x), primeSummatory K w t / (t * Real.log t ^ 2)) +
          ∫ t in Set.Ioc (Real.sqrt x) x, primeSummatory K w t / (t * Real.log t ^ 2) := by
    rw [← MeasureTheory.setIntegral_union (hdisj M (Real.sqrt x) x) measurableSet_Ioc
      (hint_fn M (Real.sqrt x) hM2 hM_le_sqrt)
      (hint_fn (Real.sqrt x) x (hM2.trans hM_le_sqrt) hsqrt_le_x),
      Set.Ioc_union_Ioc_eq_Ioc hM_le_sqrt hsqrt_le_x]
  have hb_mid : ‖∫ t in Set.Ioc M (Real.sqrt x), primeSummatory K w t / (t * Real.log t ^ 2)‖ ≤
      ((ε / 8) / Real.log 2 ^ 2) * Real.sqrt x := by
    calc ‖∫ t in Set.Ioc M (Real.sqrt x), primeSummatory K w t / (t * Real.log t ^ 2)‖
        ≤ ∫ t in Set.Ioc M (Real.sqrt x), ‖primeSummatory K w t / (t * Real.log t ^ 2)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Set.Ioc M (Real.sqrt x), (ε / 8) / Real.log 2 ^ 2 := by
          refine MeasureTheory.setIntegral_mono_on (hint_fn M (Real.sqrt x) hM2 hM_le_sqrt).norm
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun t ht ↦ ?_
          have htM : M ≤ t := ht.1.le
          have ht2 : 2 ≤ t := hM2.trans htM
          have ht0 : 0 < t := by linarith
          have hlogt : Real.log 2 ≤ Real.log t := Real.log_le_log two_pos ht2
          have hden_nn : 0 ≤ t * Real.log t ^ 2 := mul_nonneg ht0.le (sq_nonneg _)
          rw [norm_div, Real.norm_of_nonneg hden_nn]
          calc ‖primeSummatory K w t‖ / (t * Real.log t ^ 2)
              ≤ ((ε / 8) * t) / (t * Real.log t ^ 2) :=
                div_le_div_of_nonneg_right (hM_bound t htM) hden_nn
            _ = (ε / 8) / Real.log t ^ 2 := by
                rw [mul_comm (ε / 8) t, mul_div_mul_left _ _ ht0.ne']
            _ ≤ (ε / 8) / Real.log 2 ^ 2 :=
                div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hlog2_pos)
                  (pow_le_pow_left₀ hlog2_pos.le hlogt 2)
      _ = ((ε / 8) / Real.log 2 ^ 2) * (Real.sqrt x - M) := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hM_le_sqrt,
            mul_comm]
      _ ≤ ((ε / 8) / Real.log 2 ^ 2) * Real.sqrt x := by
          refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hb_top : ‖∫ t in Set.Ioc (Real.sqrt x) x, primeSummatory K w t / (t * Real.log t ^ 2)‖ ≤
      (ε / 2) * (x / Real.log x) := by
    calc ‖∫ t in Set.Ioc (Real.sqrt x) x, primeSummatory K w t / (t * Real.log t ^ 2)‖
        ≤ ∫ t in Set.Ioc (Real.sqrt x) x, ‖primeSummatory K w t / (t * Real.log t ^ 2)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Set.Ioc (Real.sqrt x) x, (ε / 2) / Real.log x ^ 2 := by
          refine MeasureTheory.setIntegral_mono_on
            (hint_fn (Real.sqrt x) x (hM2.trans hM_le_sqrt) hsqrt_le_x).norm
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun t ht ↦ ?_
          have ht_sq : Real.sqrt x ≤ t := ht.1.le
          have htM : M ≤ t := hM_le_sqrt.trans ht_sq
          have ht0 : 0 < t := by linarith
          have hlogt : Real.log x / 2 ≤ Real.log t := by
            have h1 : Real.log (Real.sqrt x) ≤ Real.log t :=
              Real.log_le_log (Real.sqrt_pos.mpr hx0) ht_sq
            rwa [Real.log_sqrt hx0.le] at h1
          have hlogx_pos : 0 < Real.log x := by linarith
          have hden_nn : 0 ≤ t * Real.log t ^ 2 := mul_nonneg ht0.le (sq_nonneg _)
          rw [norm_div, Real.norm_of_nonneg hden_nn]
          calc ‖primeSummatory K w t‖ / (t * Real.log t ^ 2)
              ≤ ((ε / 8) * t) / (t * Real.log t ^ 2) :=
                div_le_div_of_nonneg_right (hM_bound t htM) hden_nn
            _ = (ε / 8) / Real.log t ^ 2 := by
                rw [mul_comm (ε / 8) t, mul_div_mul_left _ _ ht0.ne']
            _ ≤ (ε / 8) / (Real.log x / 2) ^ 2 :=
                div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (pow_le_pow_left₀ (by positivity) hlogt 2)
            _ = (ε / 2) / Real.log x ^ 2 := by ring
      _ = ((ε / 2) / Real.log x ^ 2) * (x - Real.sqrt x) := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hsqrt_le_x,
            mul_comm]
      _ ≤ ((ε / 2) / Real.log x ^ 2) * x :=
          mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg x]) (by positivity)
      _ ≤ (ε / 2) * (x / Real.log x) := by
          have hlogx_pos : 0 < Real.log x := by linarith
          have h1 : Real.log x ≤ Real.log x ^ 2 := by nlinarith
          have h2 : (ε / 2) / Real.log x ^ 2 ≤ (ε / 2) / Real.log x :=
            div_le_div_of_nonneg_left (by positivity) hlogx_pos h1
          calc ((ε / 2) / Real.log x ^ 2) * x
              ≤ ((ε / 2) / Real.log x) * x := mul_le_mul_of_nonneg_right h2 hx0.le
            _ = (ε / 2) * (x / Real.log x) := by ring
  rw [hsplit1, hsplit2, Real.norm_of_nonneg (div_nonneg hx0.le (by linarith))]
  calc ‖(∫ t in Set.Ioc 2 M, primeSummatory K w t / (t * Real.log t ^ 2)) +
          ((∫ t in Set.Ioc M (Real.sqrt x), primeSummatory K w t / (t * Real.log t ^ 2)) +
            ∫ t in Set.Ioc (Real.sqrt x) x, primeSummatory K w t / (t * Real.log t ^ 2))‖
      ≤ C + (‖∫ t in Set.Ioc M (Real.sqrt x), primeSummatory K w t / (t * Real.log t ^ 2)‖ +
          ‖∫ t in Set.Ioc (Real.sqrt x) x, primeSummatory K w t / (t * Real.log t ^ 2)‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ (ε / 4) * (x / Real.log x) +
          ((ε / 4) * (x / Real.log x) + (ε / 2) * (x / Real.log x)) :=
        add_le_add hxC (add_le_add (hb_mid.trans hxS) hb_top)
    _ = ε * (x / Real.log x) := by ring

/-- **Prime-ideal cancellation for unitary Hecke characters.** For every number field `K`, every
unitary Hecke character `χ : HeckeCharacter K` (`χ.shift = 0`) that is not a pure imaginary norm
power (`∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * t)`), and every finite set `S` of
height-one primes of `𝓞 K`,
`∑_{v ∉ S, N(v) ≤ x} (unitaryHeckeWeight χ hχ) v.asIdeal = o(x / log x)`. -/
theorem isLittleO_primeSummatory_unitaryHeckeWeight
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * t))
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    (fun x : ℝ ↦ primeSummatory K
      (Sᶜ.indicator fun v ↦ (unitaryHeckeWeight χ hχ).val v.asIdeal) x) =o[atTop]
      fun x : ℝ ↦ x / Real.log x := by
  set w := unitaryHeckeWeight χ hχ
  have hlog_o := isLittleO_primeSummatory_log_unitaryHeckeWeight hχ hnt
  let wRe : HeightOneSpectrum (𝓞 K) → ℝ := fun v ↦
    (w.val v.asIdeal).re * Real.log (Ideal.absNorm v.asIdeal : ℝ)
  let wIm : HeightOneSpectrum (𝓞 K) → ℝ := fun v ↦
    (w.val v.asIdeal).im * Real.log (Ideal.absNorm v.asIdeal : ℝ)
  have hRe_o : primeSummatory K wRe =o[atTop] fun x : ℝ ↦ x := by
    have hproj : ∀ x : ℝ, ‖primeSummatory K wRe x‖ ≤
        ‖primeSummatory K
          (fun v ↦ w.val v.asIdeal * (Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℂ)) x‖ := by
      intro x
      have heq : primeSummatory K wRe x =
          (primeSummatory K (fun v ↦ w.val v.asIdeal *
            (Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℂ)) x).re := by
        rw [primeSummatory_apply, primeSummatory_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [wRe, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rw [heq, Real.norm_eq_abs]
      exact Complex.abs_re_le_norm _
    exact (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ by
      rw [one_mul]; exact hproj x)).trans_isLittleO hlog_o
  have hIm_o : primeSummatory K wIm =o[atTop] fun x : ℝ ↦ x := by
    have hproj : ∀ x : ℝ, ‖primeSummatory K wIm x‖ ≤
        ‖primeSummatory K
          (fun v ↦ w.val v.asIdeal * (Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℂ)) x‖ := by
      intro x
      have heq : primeSummatory K wIm x =
          (primeSummatory K (fun v ↦ w.val v.asIdeal *
            (Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℂ)) x).im := by
        rw [primeSummatory_apply, primeSummatory_apply, Complex.im_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [wIm, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      rw [heq, Real.norm_eq_abs]
      exact Complex.abs_im_le_norm _
    exact (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ by
      rw [one_mul]; exact hproj x)).trans_isLittleO hlog_o
  have hdiv_Re := isLittleO_primeSummatory_div_log_of_isLittleO wRe hRe_o
  have hdiv_Im := isLittleO_primeSummatory_div_log_of_isLittleO wIm hIm_o
  have hfull_o : (fun x : ℝ ↦ primeSummatory K (fun v ↦ w.val v.asIdeal) x) =o[atTop]
      fun x : ℝ ↦ x / Real.log x := by
    have hsplit (x : ℝ) : primeSummatory K (fun v ↦ w.val v.asIdeal) x =
        Complex.ofReal
          (primeSummatory K (fun v ↦ wRe v / Real.log (Ideal.absNorm v.asIdeal : ℝ)) x) +
          Complex.I * Complex.ofReal
            (primeSummatory K (fun v ↦ wIm v / Real.log (Ideal.absNorm v.asIdeal : ℝ)) x) := by
      rw [primeSummatory_apply, primeSummatory_apply, primeSummatory_apply]
      simp_rw [Complex.ofReal_sum]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hlog_ne : Real.log (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 :=
        (log_absNorm_asIdeal_pos v).ne'
      simp only [wRe, wIm, Complex.ofReal_div, Complex.ofReal_mul,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hlog_ne)]
      rw [mul_comm Complex.I]
      exact (Complex.re_add_im _).symm
    have h1 : (fun x : ℝ ↦ Complex.ofReal
        (primeSummatory K (fun v ↦ wRe v / Real.log (Ideal.absNorm v.asIdeal : ℝ)) x)) =o[atTop]
        fun x : ℝ ↦ x / Real.log x := by
      rw [Asymptotics.isLittleO_iff] at hdiv_Re ⊢
      intro c hc
      filter_upwards [hdiv_Re hc] with x hx
      simpa only [Complex.norm_real] using hx
    have h2 : (fun x : ℝ ↦ Complex.I * Complex.ofReal
        (primeSummatory K (fun v ↦ wIm v / Real.log (Ideal.absNorm v.asIdeal : ℝ)) x))
        =o[atTop] fun x : ℝ ↦ x / Real.log x := by
      have h2' : (fun x : ℝ ↦ Complex.ofReal
          (primeSummatory K (fun v ↦ wIm v / Real.log (Ideal.absNorm v.asIdeal : ℝ)) x))
          =o[atTop] fun x : ℝ ↦ x / Real.log x := by
        rw [Asymptotics.isLittleO_iff] at hdiv_Im ⊢
        intro c hc
        filter_upwards [hdiv_Im hc] with x hx
        simpa only [Complex.norm_real] using hx
      exact h2'.const_mul_left Complex.I
    exact (h1.add h2).congr' (Eventually.of_forall fun x ↦ (hsplit x).symm)
      (Eventually.of_forall fun _ ↦ rfl)
  have hdiff_bound (x : ℝ) :
      ‖primeSummatory K (Sᶜ.indicator fun v ↦ w.val v.asIdeal) x -
          primeSummatory K (fun v ↦ w.val v.asIdeal) x‖ ≤ (hS.toFinset.card : ℝ) := by
    rw [primeSummatory_apply, primeSummatory_apply, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun v ↦ if v ∈ hS.toFinset then (1 : ℝ) else 0) fun v _ ↦ ?_).trans ?_)
    · by_cases hv : v ∈ S
      · have hmem : v ∈ hS.toFinset := hS.mem_toFinset.mpr hv
        simp only [hmem, ↓reduceIte, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hv),
          zero_sub, norm_neg]
        exact w.norm_le_one v.asIdeal
      · have hnot : v ∉ hS.toFinset := mt hS.mem_toFinset.mp hv
        simp [hnot, Set.indicator_of_mem (Set.mem_compl hv)]
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast Finset.card_le_card fun v hv ↦ (Finset.mem_filter.mp hv).2
  have hconst_o : (fun _ : ℝ ↦ (hS.toFinset.card : ℝ)) =o[atTop] fun x : ℝ ↦ x / Real.log x := by
    have hdiv : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    rw [Asymptotics.isLittleO_iff_tendsto' (by
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx h0
      exact absurd h0 (div_pos (zero_lt_one.trans hx) (Real.log_pos hx)).ne')]
    have hmul := hdiv.const_mul (hS.toFinset.card : ℝ)
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    field_simp [hlog]
  have hdiff_o : (fun x : ℝ ↦
      primeSummatory K (Sᶜ.indicator fun v ↦ w.val v.asIdeal) x -
        primeSummatory K (fun v ↦ w.val v.asIdeal) x) =o[atTop] fun x : ℝ ↦ x / Real.log x :=
    (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ by
      rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact hdiff_bound x)).trans_isLittleO hconst_o
  exact (hfull_o.add hdiff_o).congr' (Eventually.of_forall fun x ↦ by ring)
    (Eventually.of_forall fun _ ↦ rfl)

/-- **Part 2 Master Theorem**: Prime-ideal cancellation for every unitary Hecke character
`ψ : GlobalNumberFields.HeckeCharacter K` that is not a pure imaginary norm power, expressed
directly in terms of `GlobalNumberFields.primeIdealHeckeSum`. -/
theorem isLittleO_primeIdealHeckeSum_unitary
    (ψ : GlobalNumberFields.HeckeCharacter K)
    (hψ : ψ.shift = 0)
    (hnt : ∀ t : ℝ, ψ ≠ GlobalNumberFields.HeckeCharacter.normPow K (Complex.I * t))
    (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite) :
    (fun x : ℝ ↦ GlobalNumberFields.primeIdealHeckeSum ψ S x) =o[atTop]
      fun x : ℝ ↦ x / Real.log x := by
  have heq : (fun x : ℝ ↦ GlobalNumberFields.primeIdealHeckeSum ψ S x) =
      fun x : ℝ ↦ primeSummatory K
        (Sᶜ.indicator fun v ↦ (unitaryHeckeWeight ψ hψ).val v.asIdeal) x := by
    funext x
    rw [GlobalNumberFields.primeIdealHeckeSum_def]
    congr 2
    funext v
    by_cases hv : v.asIdeal ∣ ψ.finiteConductor
    · have hnot : ¬ (finiteConductorModulus ψ).IsCoprimeTo v.asIdeal := fun hc ↦
        (Modulus.isCoprimeTo_iff.mp hc).2 v ((Modulus.mem_support_iff _ v).mpr hv) dvd_rfl
      rw [GlobalNumberFields.primeIdealHeckeCharVal_of_dvd hv, val_unitaryHeckeWeight,
        heckeMultiplicativeWeight_apply_of_not_isCoprimeTo ψ hnot]
    · obtain ⟨u, hu⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
      rw [GlobalNumberFields.primeIdealHeckeCharVal_eq_of_isUniformizer hv hu,
        val_unitaryHeckeWeight,
        heckeMultiplicativeWeight_apply_prime ψ hv u
          (v.isUniformizer_iff_valued_eq_exp_neg_one.mp hu)]
  rw [heq]
  exact isLittleO_primeSummatory_unitaryHeckeWeight hψ hnt hS

end TauCeti.LFunctions
