/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HigherOrderElliptic.WholeSpaceDuality

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.L1
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.TestFunction
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Whole-Space Variable-Coefficient `W^{k + 1, r}` Distributional Regularity Upgrade

This module builds on `PaperLib.Analysis.HigherOrderElliptic.WholeSpaceDuality` to establish
variable-coefficient small-oscillation `W^{k + 1, r}` existence and regularity upgrade on
`EuclideanSpace ℝ (Fin N)` around strongly elliptic constant-coefficient operators of order `2m`:

* Distributional `W^{k + 1, r}` existence and regularity upgrade
  `exists_complexWkp_succ_of_distributional_wholeSpace` for `0 ≤ k < 2m` via Neumann series on
  `L^r(ℝ^N; ℂ)` with Bessel and resolvent Mihlin–Hörmander multipliers.

Everything is proved unconditionally under standard Lean axioms.

## References

* Jakub Siemianowski, *Brezis--Kato Type Regularity Results for Higher Order Elliptic
  Operators*, arXiv:2202.11408 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace HigherOrderElliptic

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace LineDeriv NNReal SchwartzMap Topology

section DistributionalUpgrade

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

private abbrev TopSet (N : ℕ) : Set (Euc N) := ((⊤ : Opens (Euc N)) : Set (Euc N))

private abbrev vol (N : ℕ) : Measure (Euc N) := volume

private abbrev volTop (N : ℕ) : Measure (Euc N) := volume.restrict (TopSet N)

private lemma vol_eq_restrict_top (N : ℕ) : vol N = volTop N := by simp [vol, volTop, TopSet]

private lemma degree_le_of_le {N : ℕ} {α β : MultiIndex N} (h : α ≤ β) :
    MultiIndex.degree α ≤ MultiIndex.degree β := Finset.sum_le_sum fun i _ ↦ h i

private lemma norm_toLp_top_le_of_ae_norm_le {N : ℕ} {μ : Measure (Euc N)}
    {f : Euc N → ℂ} (hf : MemLp f ⊤ μ) {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    ‖hf.toLp f‖ ≤ C := by
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal hC ?_
  rw [eLpNorm_congr_ae hf.coeFn_toLp, eLpNorm_exponent_top]
  · exact eLpNormEssSup_le_of_ae_bound hbound
  · exact hf.aestronglyMeasurable

private lemma exists_twoSidedInv_one_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (K : E →L[ℂ] E) (hK : ‖K‖ < 1) :
    ∃ S : E →L[ℂ] E,
      (ContinuousLinearMap.id ℂ E + K).comp S = ContinuousLinearMap.id ℂ E ∧
      S.comp (ContinuousLinearMap.id ℂ E + K) = ContinuousLinearMap.id ℂ E := by
  let U : (E →L[ℂ] E)ˣ := Units.oneSub (-K) (by rwa [norm_neg])
  have hU : (U : E →L[ℂ] E) = ContinuousLinearMap.id ℂ E + K := by
    change ContinuousLinearMap.id ℂ E - (-K) = _; rw [sub_neg_eq_add]
  exact ⟨↑U⁻¹, by have h := U.mul_inv; rwa [hU] at h, by have h := U.inv_mul; rwa [hU] at h⟩

private lemma opNorm_mul_holderL_le {N : ℕ} {μ : Measure (Euc N)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : Lp ℂ ⊤ μ) : ‖(ContinuousLinearMap.mul ℂ ℂ).holderL μ ⊤ p p a‖ ≤ ‖a‖ := by
  have hmul : ‖ContinuousLinearMap.mul ℂ ℂ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun x ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ by simp
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun g ↦ ?_
  calc _ ≤ ‖ContinuousLinearMap.mul ℂ ℂ‖ * ‖a‖ * ‖g‖ :=
        ContinuousLinearMap.norm_holder_apply_apply_le _ a g
    _ ≤ 1 * ‖a‖ * ‖g‖ := by gcongr
    _ = ‖a‖ * ‖g‖ := by rw [one_mul]

private lemma integrable_sum_finset {N : ℕ} {ι : Type} (s : Finset ι)
    (F : ι → Euc N → ℂ) (hF : ∀ i ∈ s, Integrable (F i) volume) :
    Integrable (fun x ↦ ∑ i ∈ s, F i x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x from
      funext fun x ↦ Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {N : ℕ} {ι : Type} (s : Finset ι)
    (F : ι → Euc N → ℂ) (hF : ∀ i ∈ s, Integrable (F i) volume) :
    ∫ x, (∑ i ∈ s, F i x) = ∑ i ∈ s, ∫ x, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x from
        funext fun x ↦ Finset.sum_insert ha,
      integral_add (hF a (Finset.mem_insert_self a s))
        (integrable_sum_finset s F fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma locallyIntegrable_lp_vol {N : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] (u : Lp ℂ r (vol N)) :
    LocallyIntegrable (u : Euc N → ℂ) volume := by
  have h1 : LocallyIntegrableOn (castLpₗᵢ (𝕜 := ℂ) (vol_eq_restrict_top N) u : _ → ℂ) univ
      volume := by
    simpa only [volTop, TopSet, Opens.coe_top, Measure.restrict_univ] using
      Lp.locallyIntegrableOn (castLpₗᵢ (𝕜 := ℂ) (vol_eq_restrict_top N) u) Fact.out
  exact locallyIntegrableOn_univ.1 (by
    convert h1 using 1; ext x; exact (coeFn_castLpₗᵢ (vol_eq_restrict_top N) u x).symm)

private lemma integrable_lp_mul_memLp_top_mul_test {N : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (u : Lp ℂ r (vol N)) {a : Euc N → ℂ} (ha : MemLp a ⊤ volume) (ψ : 𝓓((⊤ : Opens (Euc N)), ℂ)) :
    Integrable (fun x ↦ (u : Euc N → ℂ) x * a x * ψ x) volume := by
  let au : Lp ℂ r (vol N) := (ContinuousLinearMap.mul ℂ ℂ).holder r (ha.toLp a) u
  refine (ψ.integrable_bilin (ContinuousLinearMap.mul ℂ ℂ)
    ((locallyIntegrable_lp_vol au).locallyIntegrableOn _)).congr ?_
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := r) (ha.toLp a) u,
    ha.coeFn_toLp] with x hx1 hx2
  simp only [au, ContinuousLinearMap.mul_apply', hx1, hx2]; ring

private lemma integrable_lp_mul_op_test {N m : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (u : Lp ℂ r (vol N)) (s : Finset (MultiIndex N)) (coeff : MultiIndex N → Euc N → ℂ)
    (hcoeff : ∀ β ∈ s, MemLp (coeff β) ⊤ volume) (μ : ℝ) (φ : 𝓓((⊤ : Opens (Euc N)), ℂ)) :
    Integrable (fun x ↦ (u : Euc N → ℂ) x *
      (((-1 : ℂ) ^ m * ∑ β ∈ s, coeff β x * coordMultiDeriv β (φ : Euc N → ℂ) x) +
        (μ : ℂ) ^ (2 * m) * φ x)) volume := by
  have h1 := integrable_sum_finset s _ fun β hβ ↦
    (integrable_lp_mul_memLp_top_mul_test u (hcoeff β hβ)
      (coordMultiDerivTest β φ)).const_mul ((-1 : ℂ) ^ m)
  have h2 := (integrable_lp_mul_memLp_top_mul_test u (memLp_top_const (1 : ℂ)) φ).const_mul
    ((μ : ℂ) ^ (2 * m))
  refine (h1.add h2).congr (.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply, coe_coordMultiDerivTest]
  have hs : ∑ β ∈ s, (-1 : ℂ) ^ m * ((u : _ → ℂ) x * coeff β x * coordMultiDeriv β (φ : _ → ℂ) x) =
      (u : _ → ℂ) x * ((-1 : ℂ) ^ m * ∑ β ∈ s, coeff β x * coordMultiDeriv β (φ : _ → ℂ) x) := by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ by ring
  rw [hs]; ring

private lemma ae_eq_of_integral_mul_complex_testFunction {N : ℕ}
    {f g : Euc N → ℂ} (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (h : ∀ φ : 𝓓((⊤ : Opens (Euc N)), ℂ), ∫ x, f x * φ x = ∫ x, g x * φ x) : f =ᵐ[volume] g := by
  have hzero := isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hf.sub hg).locallyIntegrableOn univ) fun φ hφ hφc _ ↦ by
      let Φ : 𝓓((⊤ : Opens (Euc N)), ℂ) := ⟨fun x ↦ (φ x : ℂ), Complex.ofRealCLM.contDiff.comp hφ,
        hφc.comp_left Complex.ofReal_zero, subset_univ _⟩
      have h1 : Integrable (fun x ↦ Φ x * f x) volume := by
        simpa only [ContinuousLinearMap.mul_apply'] using
          Φ.integrable_bilin (ContinuousLinearMap.mul ℂ ℂ) (hf.locallyIntegrableOn _)
      have h2 : Integrable (fun x ↦ Φ x * g x) volume := by
        simpa only [ContinuousLinearMap.mul_apply'] using
          Φ.integrable_bilin (ContinuousLinearMap.mul ℂ ℂ) (hg.locallyIntegrableOn _)
      rw [show (fun x ↦ φ x • (f - g) x) = fun x ↦ (Φ x * f x) - (Φ x * g x) from
          funext fun x ↦ by
            change (φ x : ℂ) * (f x - g x) = (φ x : ℂ) * f x - (φ x : ℂ) * g x; ring,
        integral_sub h1 h2, integral_congr_ae (.of_forall fun x ↦ mul_comm (Φ x) (f x)),
        integral_congr_ae (.of_forall fun x ↦ mul_comm (Φ x) (g x)), h Φ, sub_self]
  filter_upwards [hzero] with x hx; simpa [sub_eq_zero] using hx (mem_univ x)

private lemma continuous_integral_mul_lp {N : ℕ} {r r' : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ r')]
    (hrr' : r.HolderConjugate r') (h : Lp ℂ r (vol N)) :
    Continuous fun ψ : Lp ℂ r' (volTop N) ↦ ∫ x, (h : Euc N → ℂ) x * (ψ : Euc N → ℂ) x := by
  have : ENNReal.HolderTriple r r' 1 := hrr'
  let h_ν : Lp ℂ r (volTop N) := castLpₗᵢ (𝕜 := ℂ) (vol_eq_restrict_top N) h
  have hmul_norm : ‖ContinuousLinearMap.mul ℂ ℂ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _
    zero_le_one fun x ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ by simp
  have hint : ∀ ψ : Lp ℂ r' (volTop N),
      Integrable (fun x ↦ (h : Euc N → ℂ) x * (ψ : _ → ℂ) x) volume := fun ψ ↦ by
    have hP : Integrable (((ContinuousLinearMap.mul ℂ ℂ).holder 1 h_ν ψ : Lp ℂ 1 (volTop N)) :
        _ → ℂ) volume := by
      simpa only [volTop, TopSet, Opens.coe_top, Measure.restrict_univ] using
        L1.integrable_coeFn ((ContinuousLinearMap.mul ℂ ℂ).holder 1 h_ν ψ)
    have h1 : (((ContinuousLinearMap.mul ℂ ℂ).holder 1 h_ν ψ : Lp ℂ 1 (volTop N)) : _ → ℂ) =ᵐ[vol N]
        fun x ↦ (h_ν : _ → ℂ) x * (ψ : _ → ℂ) x := by
      simpa only [volTop, TopSet, Opens.coe_top, Measure.restrict_univ,
        ContinuousLinearMap.mul_apply'] using (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r :=
          1) h_ν ψ
    exact hP.congr (h1.mono fun x hx ↦ by dsimp only [h_ν] at hx ⊢; rw [hx, coeFn_castLpₗᵢ])
  refine LipschitzWith.continuous (K := ‖h_ν‖₊) (LipschitzWith.of_dist_le_mul fun ψ₁ ψ₂ ↦ ?_)
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub (hint ψ₁) (hint ψ₂)]
  let P : Lp ℂ 1 (volTop N) := (ContinuousLinearMap.mul ℂ ℂ).holder 1 h_ν (ψ₁ - ψ₂)
  have hP_ae : (P : _ → ℂ) =ᵐ[volume] fun x ↦
      (h : _ → ℂ) x * (ψ₁ : _ → ℂ) x - (h : _ → ℂ) x * (ψ₂ : _ → ℂ) x := by
    have h1 : (P : _ → ℂ) =ᵐ[volume] fun x ↦
        (h_ν : _ → ℂ) x * ((ψ₁ - ψ₂ : Lp ℂ r' (volTop N)) : _ → ℂ) x := by
      simpa only [P, volTop, TopSet, Opens.coe_top, Measure.restrict_univ,
        ContinuousLinearMap.mul_apply'] using
        (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 1) h_ν (ψ₁ - ψ₂)
    have hsub : ((ψ₁ - ψ₂ : Lp ℂ r' (volTop N)) : _ → ℂ) =ᵐ[volume] (ψ₁ : _ → ℂ) - (ψ₂ : _ →
      ℂ) := by
      simpa only [volTop, TopSet, Opens.coe_top, Measure.restrict_univ] using Lp.coeFn_sub ψ₁ ψ₂
    filter_upwards [h1, hsub] with x hx1 hx2; rw [hx1, coeFn_castLpₗᵢ, hx2, Pi.sub_apply, mul_sub]
  calc ‖∫ x, ((h : _ → ℂ) x * (ψ₁ : _ → ℂ) x - (h : _ → ℂ) x * (ψ₂ : _ → ℂ) x)‖
      = ‖∫ x, (P : _ → ℂ) x‖ := by rw [integral_congr_ae hP_ae]
    _ ≤ ∫ x, ‖(P : _ → ℂ) x‖ := norm_integral_le_integral_norm _
    _ = ‖P‖ := by
        simpa only [volTop, TopSet, Opens.coe_top, Measure.restrict_univ] using
          (L1.norm_eq_integral_norm P).symm
    _ ≤ ‖ContinuousLinearMap.mul ℂ ℂ‖ * ‖h_ν‖ * ‖ψ₁ - ψ₂‖ :=
        ContinuousLinearMap.norm_holder_apply_apply_le _ h_ν (ψ₁ - ψ₂)
    _ ≤ 1 * ‖h_ν‖ * ‖ψ₁ - ψ₂‖ := by gcongr
    _ = (‖h_ν‖₊ : ℝ) * ‖ψ₁ - ψ₂‖ := by rw [one_mul]; rfl

private lemma one_lt_conjExponent_and_ne_top {r : ℝ≥0∞} (hr1 : 1 < r) (hr_top : r ≠ ⊤) :
    1 < r.conjExponent ∧ r.conjExponent ≠ ⊤ := by
  have hrr' := ENNReal.HolderConjugate.conjExponent hr1.le
  rw [hrr'.conj_eq]
  refine ⟨ENNReal.lt_add_right ENNReal.one_ne_top (ENNReal.inv_pos.2
    (ENNReal.sub_ne_top hr_top)).ne', ?_⟩
  exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 hr1).ne'⟩

private lemma hasTemperateGrowth_mu_sq_add_norm_sq_rpow {N : ℕ} {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    (fun ξ : Euc N ↦ (((μ ^ 2 + ‖ξ‖ ^ 2) ^ ((j : ℝ) / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
  have h1_cd : ContDiff ℝ ∞ (fun ξ : Euc N ↦ (1 + ‖ξ‖ ^ 2) ^ ((j : ℝ) / 2)) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun ξ ↦ by positivity
  have h1_tg_real : (fun ξ : Euc N ↦ (1 + ‖ξ‖ ^ 2) ^ ((j : ℝ) / 2)).HasTemperateGrowth := by
    refine Function.HasTemperateGrowth.of_norm_iteratedFDeriv_le_one_add_norm_sq_rpow
      (m := (j : ℝ)) h1_cd fun k ↦ ?_
    obtain ⟨C, hC⟩ := TauCeti.exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le (E := Euc N)
      ((j : ℝ) / 2) k
    exact ⟨C, fun ξ ↦ by convert hC ξ using 3; ring⟩
  have h1_tg : (fun ξ : Euc N ↦ (((1 + ‖ξ‖ ^ 2) ^ ((j : ℝ) / 2) : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp h1_tg_real
  have hscale : (fun ξ : Euc N ↦ (((μ ^ 2 + ‖ξ‖ ^ 2) ^ ((j : ℝ) / 2) : ℝ) : ℂ)) = fun ξ ↦
      ((μ ^ j : ℝ) : ℂ) * (((1 + ‖(μ⁻¹ • ContinuousLinearMap.id ℝ (Euc N)) ξ‖ ^ 2) ^
        ((j : ℝ) / 2) : ℝ) : ℂ) := funext fun ξ ↦ by
    have hmul : μ ^ 2 + ‖ξ‖ ^ 2 = μ ^ 2 * (1 + ‖μ⁻¹ • ξ‖ ^ 2) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hμ.le), mul_pow]; field_simp [hμ.ne']
    rw [show (μ⁻¹ • ContinuousLinearMap.id ℝ (Euc N)) ξ = μ⁻¹ • ξ by simp, hmul,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast μ 2,
      ← Real.rpow_mul hμ.le, show ((2 : ℕ) : ℝ) * ((j : ℝ) / 2) = (j : ℝ) by push_cast; ring,
      Real.rpow_natCast, Complex.ofReal_mul]
  rw [hscale]
  exact (Function.HasTemperateGrowth.const _).mul
    (h1_tg.comp (μ⁻¹ • ContinuousLinearMap.id ℝ (Euc N)).hasTemperateGrowth)

private def coordListFourierMonomial' {N : ℕ} : List (Fin N) → Euc N → ℂ
  | [], _ => 1
  | j :: js, ξ => (2 * Real.pi * Complex.I) * (ξ j : ℂ) * coordListFourierMonomial' js ξ

private lemma hasTemperateGrowth_coordListFourierMonomial' {N : ℕ} (l : List (Fin N)) :
    (coordListFourierMonomial' l).HasTemperateGrowth := by
  induction l with
  | nil => exact Function.HasTemperateGrowth.const 1
  | cons j js ih => exact ((Function.HasTemperateGrowth.const _).mul
      (Complex.ofRealCLM.comp (EuclideanSpace.proj j)).hasTemperateGrowth).mul ih

private lemma coordListFourierMonomial'_multiIndexCoordList {N : ℕ} (α : MultiIndex N) (ξ : Euc N) :
    coordListFourierMonomial' (multiIndexCoordList α) ξ = coordFourierMonomial α ξ := by
  have happ : ∀ l₁ l₂ : List (Fin N), coordListFourierMonomial' (l₁ ++ l₂) ξ =
      coordListFourierMonomial' l₁ ξ * coordListFourierMonomial' l₂ ξ := fun l₁ l₂ ↦ by
    induction l₁ with
    | nil => simp [coordListFourierMonomial']
    | cons j js ih => simp only [List.cons_append, coordListFourierMonomial', ih]; ring
  have hrep : ∀ (n : ℕ) (i : Fin N), coordListFourierMonomial' (List.replicate n i) ξ =
      (2 * Real.pi * Complex.I) ^ n * ((ξ i : ℂ) ^ n) := fun n i ↦ by
    induction n with
    | zero => simp [coordListFourierMonomial']
    | succ n ih => simp only [List.replicate_succ, coordListFourierMonomial', ih, pow_succ]; ring
  have hflat : ∀ l : List (Fin N),
      coordListFourierMonomial' (l.flatMap fun i ↦ List.replicate (α i) i) ξ =
        (2 * Real.pi * Complex.I) ^ (l.map α).sum * (l.map fun i ↦ (ξ i : ℂ) ^ (α i)).prod := by
    intro l; induction l with
    | nil => simp [coordListFourierMonomial']
    | cons a l ih => rw [List.flatMap_cons, happ, hrep, ih, List.map_cons, List.sum_cons,
        List.map_cons, List.prod_cons, pow_add]; ring
  rw [multiIndexCoordList_def, hflat, coordFourierMonomial_def, monomialSymbol_def,
    MultiIndex.degree_def, ← Fin.sum_univ_def, ← Fin.prod_univ_def]
  simp [Complex.ofReal_prod, Complex.ofReal_pow]

private lemma fourierMultiplierCLM_coordList_apply {N : ℕ} (l : List (Fin N))
    (u : 𝓢'(Euc N, ℂ)) (φ : 𝓓((⊤ : Opens (Euc N)), ℂ)) :
    TemperedDistribution.fourierMultiplierCLM ℂ (coordListFourierMonomial' l) u
        (φ.hasCompactSupport.toSchwartzMap φ.contDiff) =
      (-1 : ℂ) ^ l.length * u ((coordinateDeriv_hasCompactSupport_tsupport φ l).1.toSchwartzMap
        (φ.contDiff.coordinateDeriv l)) := by
  induction l generalizing φ with
  | nil =>
    rw [show coordListFourierMonomial' ([] : List (Fin N)) = fun _ ↦ (1 : ℂ) from rfl,
      TemperedDistribution.fourierMultiplierCLM_const, one_smul, List.length_nil, pow_zero, one_mul]
    congr 1; ext x; simp [TauCeti.coordinateDeriv_nil]
  | cons j js ih =>
    let e : Euc N := EuclideanSpace.single j (1 : ℝ)
    have hmul : coordListFourierMonomial' (j :: js) = coordListFourierMonomial' js *
        (fun ξ : Euc N ↦ (2 * Real.pi * Complex.I) * (ξ j : ℂ)) :=
      funext fun ξ ↦ by simp [coordListFourierMonomial']; ring
    have hlin_tg : (fun ξ : Euc N ↦ (2 * Real.pi * Complex.I) * (ξ j : ℂ)).HasTemperateGrowth :=
      (Function.HasTemperateGrowth.const _).mul
        (Complex.ofRealCLM.comp (EuclideanSpace.proj j)).hasTemperateGrowth
    have hline : ∀ v : 𝓢'(Euc N, ℂ), TemperedDistribution.fourierMultiplierCLM ℂ
        (fun ξ : Euc N ↦ (2 * Real.pi * Complex.I) * (ξ j : ℂ)) v = ∂_{e} v := fun v ↦ by
      rw [TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM,
        show (fun ξ : Euc N ↦ ((inner ℝ ξ e : ℝ) : ℂ)) = fun ξ ↦ (ξ j : ℂ) from
          funext fun ξ ↦ by simp [e, EuclideanSpace.inner_single_right]]
      exact congrArg (fun T ↦ T v) (TemperedDistribution.fourierMultiplierCLM_smul (F := ℂ)
        (g := fun ξ : Euc N ↦ (ξ j : ℂ))
        (Complex.ofRealCLM.comp (EuclideanSpace.proj j)).hasTemperateGrowth
        (2 * Real.pi * Complex.I))
    rw [hmul, ← TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (hasTemperateGrowth_coordListFourierMonomial' js) hlin_tg, hline,
      TemperedDistribution.lineDerivOp_apply_apply, map_neg]
    let dφ : 𝓓((⊤ : Opens (Euc N)), ℂ) := ∂_{e} φ
    rw [show ∂_{e} (φ.hasCompactSupport.toSchwartzMap φ.contDiff) =
        dφ.hasCompactSupport.toSchwartzMap dφ.contDiff by
      ext x; rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, HasCompactSupport.toSchwartzMap_toFun,
        TestFunction.lineDerivOp_apply_eq_fderiv]; rfl, ih dφ, List.length_cons, pow_succ]
    have heq_fn : TauCeti.coordinateDeriv js (dφ : _ → ℂ) =
        TauCeti.coordinateDeriv (j :: js) (φ : _ → ℂ) := funext fun x ↦ by
      have hd : (dφ : _ → ℂ) = TauCeti.coordinateDeriv [j] (φ : _ → ℂ) := funext fun y ↦ by
        simp only [dφ, e, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
        exact TestFunction.lineDerivOp_apply_eq_fderiv φ _ y
      rw [hd, ← TauCeti.coordinateDeriv_append]
      exact coordinateDeriv_perm_eq (by simp) (φ.contDiff.contDiffAt.of_le (by simp))
    rw [show (coordinateDeriv_hasCompactSupport_tsupport dφ js).1.toSchwartzMap
          (dφ.contDiff.coordinateDeriv js) =
        (coordinateDeriv_hasCompactSupport_tsupport φ (j :: js)).1.toSchwartzMap
          (φ.contDiff.coordinateDeriv (j :: js)) by ext x; simp [heq_fn]]; ring

private lemma fourierMultiplierCLM_coordFourierMonomial_apply {N : ℕ} (α : MultiIndex N)
    (u : 𝓢'(Euc N, ℂ)) (φ : 𝓓((⊤ : Opens (Euc N)), ℂ)) :
    TemperedDistribution.fourierMultiplierCLM ℂ (coordFourierMonomial α) u
        (φ.hasCompactSupport.toSchwartzMap φ.contDiff) =
      (-1 : ℂ) ^ MultiIndex.degree α * u ((coordMultiDerivTest α φ).hasCompactSupport.toSchwartzMap
        (coordMultiDerivTest α φ).contDiff) := by
  rw [show coordFourierMonomial α = coordListFourierMonomial' (multiIndexCoordList α) from
      funext fun ξ ↦ (coordListFourierMonomial'_multiIndexCoordList α ξ).symm,
    fourierMultiplierCLM_coordList_apply, length_multiIndexCoordList]; rfl

private lemma lp_toTemperedDistribution_testFunction_eq {N : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (f : Lp ℂ r (vol N)) (φ : 𝓓((⊤ : Opens (Euc N)), ℂ)) :
    ((f : Lp ℂ r (vol N)) : 𝓢'(Euc N, ℂ)) (φ.hasCompactSupport.toSchwartzMap φ.contDiff) =
      ∫ x, (f : Euc N → ℂ) x * φ x := by
  rw [Lp.toTemperedDistribution_apply]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [smul_eq_mul, mul_comm])

private def resLpCLM {N m : ℕ} (hN : 1 ≤ N) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr1 : 1 < r)
    (hr_top : r ≠ ⊤) {c : MultiIndex N → ℂ} (hc : IsStronglyEllipticConst m c) {μ : ℝ}
    (hμ : 0 < μ) (α : MultiIndex N) (j : ℕ) (hαj : MultiIndex.degree α + j ≤ 2 * m) :
    Lp ℂ r (vol N) →L[ℂ] Lp ℂ r (vol N) :=
  have hex := exists_const_norm_iteratedFDeriv_resDerivMultiplier_le hc hαj N
  mihlinLpCLM hN hr1 hr_top (hasTemperateGrowth_resDerivMultiplier hc hμ α j)
    (A := Classical.choose hex *
      Real.toNNReal (μ ^ ((MultiIndex.degree α + j : ℤ) - (2 * m : ℤ))))
    fun k hk ξ hξ ↦ by
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
      exact Classical.choose_spec hex hμ k hk ξ hξ

private lemma toTemperedDistribution_resLpCLM {N m : ℕ} (hN : 1 ≤ N) {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr1 : 1 < r) (hr_top : r ≠ ⊤) {c : MultiIndex N → ℂ} (hc : IsStronglyEllipticConst m c)
    {μ : ℝ} (hμ : 0 < μ) (α : MultiIndex N) (j : ℕ) (hαj : MultiIndex.degree α + j ≤ 2 * m)
    (f : Lp ℂ r (vol N)) :
    ((resLpCLM hN hr1 hr_top hc hμ α j hαj f : Lp ℂ r (vol N)) : 𝓢'(Euc N, ℂ)) =
      TemperedDistribution.fourierMultiplierCLM ℂ (resDerivMultiplier m c μ α j) (f : 𝓢'(Euc N,
        ℂ)) :=
  toTemperedDistribution_mihlinLpCLM hN hr1 hr_top _ _ f

private lemma exists_const_opNorm_resLpCLM_le {N m : ℕ} (hN : 1 ≤ N) {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr1 : 1 < r) (hr_top : r ≠ ⊤) {c : MultiIndex N → ℂ} (hc : IsStronglyEllipticConst m c)
    (j : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {μ : ℝ} (hμ : 0 < μ) (α : MultiIndex N)
      (hαj : MultiIndex.degree α + j ≤ 2 * m),
      ‖resLpCLM (r := r) hN hr1 hr_top hc hμ α j hαj‖ ≤
        C * μ ^ ((MultiIndex.degree α + j : ℤ) - (2 * m : ℤ)) := by
  classical
  obtain ⟨C_M, hC_M⟩ := exists_const_opNorm_mihlinLpCLM_le (N := N) (r := r) hN hr1 hr_top
  let Aα : MultiIndex N → ℝ≥0 := fun α ↦ if h : MultiIndex.degree α + j ≤ 2 * m then
    Classical.choose (exists_const_norm_iteratedFDeriv_resDerivMultiplier_le hc h N) else 0
  let A_max : ℝ≥0 := ∑ α ∈ multiIndicesLe N (2 * m), Aα α
  refine ⟨(C_M : ℝ) * (A_max : ℝ) + 1, by positivity, fun {μ} hμ α hαj ↦ ?_⟩
  let A₀ : ℝ≥0 :=
    Classical.choose (exists_const_norm_iteratedFDeriv_resDerivMultiplier_le hc hαj N)
  have hA_le : (A₀ : ℝ) ≤ (A_max : ℝ) := by
    have h1 : Aα α ≤ A_max := Finset.single_le_sum (f := Aα) (fun _ _ ↦ bot_le)
      (mem_multiIndicesLe.2 (by omega : MultiIndex.degree α ≤ 2 * m))
    simpa [Aα, A₀, hαj] using (NNReal.coe_le_coe.2 h1)
  calc ‖resLpCLM (r := r) hN hr1 hr_top hc hμ α j hαj‖
      ≤ (C_M : ℝ) * ((A₀ *
          Real.toNNReal (μ ^ ((MultiIndex.degree α + j : ℤ) - (2 * m : ℤ))) : ℝ≥0) : ℝ) :=
        hC_M _ _ _ _
    _ = (C_M : ℝ) * (A₀ : ℝ) * μ ^ ((MultiIndex.degree α + j : ℤ) - (2 * m : ℤ)) := by
        rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]; ring
    _ ≤ ((C_M : ℝ) * (A_max : ℝ) + 1) * μ ^ ((MultiIndex.degree α + j : ℤ) - (2 * m : ℤ)) := by
        gcongr; nlinarith [C_M.coe_nonneg]

private def besselLpCLM {N : ℕ} (hN : 1 ≤ N) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr1 : 1 < r)
    (hr_top : r ≠ ⊤) {μ : ℝ} (hμ : 0 < μ) (α : MultiIndex N) (j : ℕ)
    (hαj : MultiIndex.degree α ≤ j) : Lp ℂ r (vol N) →L[ℂ] Lp ℂ r (vol N) :=
  have hex := exists_const_norm_iteratedFDeriv_besselDerivMultiplier_le hαj N
  mihlinLpCLM hN hr1 hr_top (hasTemperateGrowth_besselDerivMultiplier hμ α j)
    (A := Classical.choose hex * Real.toNNReal (μ ^ ((MultiIndex.degree α : ℤ) - (j : ℤ))))
    fun k hk ξ hξ ↦ by
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
      exact Classical.choose_spec hex hμ k hk ξ hξ

private lemma toTemperedDistribution_besselLpCLM {N : ℕ} (hN : 1 ≤ N) {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr1 : 1 < r) (hr_top : r ≠ ⊤) {μ : ℝ} (hμ : 0 < μ) (α : MultiIndex N) (j : ℕ)
    (hαj : MultiIndex.degree α ≤ j) (f : Lp ℂ r (vol N)) :
    ((besselLpCLM hN hr1 hr_top hμ α j hαj f : Lp ℂ r (vol N)) : 𝓢'(Euc N, ℂ)) =
      TemperedDistribution.fourierMultiplierCLM ℂ (besselDerivMultiplier μ α j) (f : 𝓢'(Euc N,
        ℂ)) :=
  toTemperedDistribution_mihlinLpCLM hN hr1 hr_top _ _ f

private lemma exists_const_opNorm_besselLpCLM_le {N : ℕ} (hN : 1 ≤ N) {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr1 : 1 < r) (hr_top : r ≠ ⊤) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : ℝ} (hμ : 0 < μ) (α : MultiIndex N) (hαj : MultiIndex.degree α ≤ j),
      ‖besselLpCLM (r := r) hN hr1 hr_top hμ α j hαj‖ ≤
        C * μ ^ ((MultiIndex.degree α : ℤ) - (j : ℤ)) := by
  classical
  obtain ⟨C_M, hC_M⟩ := exists_const_opNorm_mihlinLpCLM_le (N := N) (r := r) hN hr1 hr_top
  let Aα : MultiIndex N → ℝ≥0 := fun α ↦ if h : MultiIndex.degree α ≤ j then
    Classical.choose (exists_const_norm_iteratedFDeriv_besselDerivMultiplier_le h N) else 0
  let A_max : ℝ≥0 := ∑ α ∈ multiIndicesLe N j, Aα α
  refine ⟨(C_M : ℝ) * (A_max : ℝ) + 1, by positivity, fun {μ} hμ α hαj ↦ ?_⟩
  let A₀ : ℝ≥0 := Classical.choose (exists_const_norm_iteratedFDeriv_besselDerivMultiplier_le hαj N)
  have hA_le : (A₀ : ℝ) ≤ (A_max : ℝ) := by
    have h1 : Aα α ≤ A_max := Finset.single_le_sum (f := Aα) (fun _ _ ↦ bot_le)
      (mem_multiIndicesLe.2 hαj)
    simpa [Aα, A₀, hαj] using (NNReal.coe_le_coe.2 h1)
  calc ‖besselLpCLM (r := r) hN hr1 hr_top hμ α j hαj‖
      ≤ (C_M : ℝ) * ((A₀ * Real.toNNReal (μ ^ ((MultiIndex.degree α : ℤ) - (j : ℤ))) : ℝ≥0) :
          ℝ) := hC_M _ _ _ _
    _ = (C_M : ℝ) * (A₀ : ℝ) * μ ^ ((MultiIndex.degree α : ℤ) - (j : ℤ)) := by
        rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]; ring
    _ ≤ ((C_M : ℝ) * (A_max : ℝ) + 1) * μ ^ ((MultiIndex.degree α : ℤ) - (j : ℤ)) := by
        gcongr; nlinarith [C_M.coe_nonneg]

private lemma memSobolev_resLpCLM {N m k : ℕ} (hN : 1 ≤ N) (hk : k < 2 * m) {r : ℝ≥0∞}
    [Fact (1 ≤ r)] (hr1 : 1 < r) (hr_top : r ≠ ⊤) {c : MultiIndex N → ℂ}
    (hc : IsStronglyEllipticConst m c) {μ : ℝ} (hμ : 0 < μ) (g : Lp ℂ r (vol N)) :
    ∀ (d : ℕ) (α : MultiIndex N) (hαd : MultiIndex.degree α + d ≤ k + 1),
      TemperedDistribution.MemSobolev (d : ℕ) r
        ((resLpCLM hN hr1 hr_top hc hμ α (2 * m - 1 - k) (by omega) g : Lp ℂ r (vol N)) :
          𝓢'(Euc N, ℂ)) := by
  intro d; induction d with
  | zero =>
    intro α _; simp only [CharP.cast_eq_zero]
    exact TemperedDistribution.memSobolev_zero_iff.2 ⟨_, rfl⟩
  | succ d ih =>
    intro α hαd
    rw [Nat.cast_succ, TemperedDistribution.memSobolev_natCast_add_one_iff hr1 hr_top]
    refine ⟨TemperedDistribution.memSobolev_zero_iff.2 ⟨_, rfl⟩, fun v ↦ ?_⟩
    have hline : ∂_{v} ((resLpCLM hN hr1 hr_top hc hμ α (2 * m - 1 - k) (by omega) g :
        Lp ℂ r (vol N)) : 𝓢'(Euc N, ℂ)) = ∑ i : Fin N, (v i : ℂ) •
          ((resLpCLM hN hr1 hr_top hc hμ (α + Pi.single i 1) (2 * m - 1 - k)
            (by rw [MultiIndex.degree_add, MultiIndex.degree_single]; omega) g : Lp ℂ r (vol N)) :
              𝓢'(Euc N, ℂ)) := by
      have htg_in : (fun ξ : Euc N ↦ ((inner ℝ ξ v : ℝ) : ℂ)).HasTemperateGrowth := by
        rw [show (fun ξ : Euc N ↦ ((inner ℝ ξ v : ℝ) : ℂ)) = (Complex.ofRealCLM.comp (innerSL ℝ v))
          from funext fun ξ ↦ by simp [innerSL_apply_apply, real_inner_comm]]
        exact (Complex.ofRealCLM.comp (innerSL ℝ v)).hasTemperateGrowth
      have htg_term : ∀ i : Fin N,
          (fun ξ : Euc N ↦ (v i : ℂ) * coordFourierMonomial (Pi.single i 1) ξ).HasTemperateGrowth :=
        fun i ↦
          (Function.HasTemperateGrowth.const _).mul (hasTemperateGrowth_coordFourierMonomial _)
      have hsym_eq : ((2 * Real.pi * Complex.I) • (fun ξ : Euc N ↦ ((inner ℝ ξ v : ℝ) : ℂ))) =
          fun ξ ↦ ∑ i : Fin N, (v i : ℂ) * coordFourierMonomial (Pi.single i 1) ξ :=
        funext fun ξ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct,
            star_trivial, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [coordFourierMonomial_def, MultiIndex.degree_single, pow_one, monomialSymbol_def,
            Finset.prod_eq_single i (fun b _ hbi ↦ by simp [Pi.single_eq_of_ne hbi])
              (fun h ↦ False.elim (h (Finset.mem_univ i)))]
          simp only [Pi.single_eq_same, pow_one]; ring
      rw [TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM, ← smul_apply,
        ← TemperedDistribution.fourierMultiplierCLM_smul htg_in, hsym_eq,
        TemperedDistribution.fourierMultiplierCLM_sum (F := ℂ) (fun i _ ↦ htg_term i), sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmul_sym : resDerivMultiplier m c μ α (2 * m - 1 - k) *
          coordFourierMonomial (Pi.single i 1) =
          resDerivMultiplier m c μ (α + Pi.single i 1) (2 * m - 1 - k) := funext fun ξ ↦ by
        simp only [Pi.mul_apply, resDerivMultiplier_def, coordFourierMonomial_add]; ring
      rw [toTemperedDistribution_resLpCLM, toTemperedDistribution_resLpCLM,
        show (fun ξ ↦ (v i : ℂ) * coordFourierMonomial (Pi.single i 1) ξ) =
          (v i : ℂ) • coordFourierMonomial (Pi.single i 1) from rfl,
        TemperedDistribution.fourierMultiplierCLM_smul (hasTemperateGrowth_coordFourierMonomial _),
        smul_apply, TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
          (hasTemperateGrowth_resDerivMultiplier hc hμ α (2 * m - 1 - k))
          (hasTemperateGrowth_coordFourierMonomial _), hmul_sym]
    rw [hline]
    have hmem_sum : ∀ s : Finset (Fin N), TemperedDistribution.MemSobolev (d : ℕ) r
        (∑ i ∈ s, (v i : ℂ) • ((resLpCLM hN hr1 hr_top hc hμ (α + Pi.single i 1) (2 * m - 1 - k)
          (by rw [MultiIndex.degree_add, MultiIndex.degree_single]; omega) g : Lp ℂ r (vol N)) :
            𝓢'(Euc N, ℂ))) := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, show (0 : 𝓢'(Euc N, ℂ)) = (0 : ℂ) • ((resLpCLM hN hr1 hr_top hc hμ α
          (2 * m - 1 - k) (by omega) g : Lp ℂ r (vol N)) : 𝓢'(Euc N, ℂ)) by ext ψ; simp]
        exact (ih α (by omega)).smul 0
      | @insert a s ha ihs =>
        rw [Finset.sum_insert ha]
        exact ((ih (α + Pi.single a 1)
          (by rw [MultiIndex.degree_add, MultiIndex.degree_single]; omega)).smul (v a : ℂ)).add ihs
    exact hmem_sum Finset.univ

private lemma exists_complexWkp_of_resLpCLM {N m k : ℕ} (hN : 1 ≤ N) (hk : k < 2 * m)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr1 : 1 < r) (hr_top : r ≠ ⊤) {c : MultiIndex N → ℂ}
    (hc : IsStronglyEllipticConst m c) {μ : ℝ} (hμ : 0 < μ) (g : Lp ℂ r (vol N)) :
    ∃ w : ComplexWkp (vol N) ⊤ r (k + 1),
      ((ComplexWkp.toLp w : Euc N → ℂ) =ᵐ[volume]
        (resLpCLM hN hr1 hr_top hc hμ 0 (2 * m - 1 - k) (by simp; omega) g : _ → ℂ)) ∧
      ∀ (γ : MultiIndex N) (hγ : MultiIndex.degree γ ≤ k + 1),
        (weakMultiDeriv γ hγ w : Euc N → ℂ) =ᵐ[volume]
          (resLpCLM hN hr1 hr_top hc hμ γ (2 * m - 1 - k) (by omega) g : _ → ℂ) := by
  obtain ⟨w, hw⟩ := (memSobolev_natCast_iff_exists_complexWkp hr1 hr_top (k + 1) _).1
    (memSobolev_resLpCLM hN hk hr1 hr_top hc hμ g (k + 1) 0 (by simp))
  refine ⟨w, hw, fun γ hγ ↦ ?_⟩
  have hloc1 : LocallyIntegrable (weakMultiDeriv γ hγ w : _ → ℂ) volume :=
    locallyIntegrableOn_univ.1 (by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.locallyIntegrableOn (weakMultiDeriv γ hγ w) Fact.out)
  refine ae_eq_of_integral_mul_complex_testFunction hloc1 (locallyIntegrable_lp_vol _) fun φ ↦ ?_
  have hmul_sym : resDerivMultiplier m c μ 0 (2 * m - 1 - k) * coordFourierMonomial γ =
      resDerivMultiplier m c μ γ (2 * m - 1 - k) := funext fun ξ ↦ by
    simp only [Pi.mul_apply, resDerivMultiplier_def, coordFourierMonomial_zero, one_mul]; ring
  have htd : ((resLpCLM hN hr1 hr_top hc hμ γ (2 * m - 1 - k) (by omega) g : Lp ℂ r (vol N)) :
        𝓢'(Euc N, ℂ)) = TemperedDistribution.fourierMultiplierCLM ℂ (coordFourierMonomial γ)
      ((resLpCLM hN hr1 hr_top hc hμ 0 (2 * m - 1 - k) (by simp; omega) g : Lp ℂ r (vol N)) :
        𝓢'(Euc N, ℂ)) := by
    rw [toTemperedDistribution_resLpCLM, toTemperedDistribution_resLpCLM,
      TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
        (hasTemperateGrowth_resDerivMultiplier hc hμ 0 (2 * m - 1 - k))
        (hasTemperateGrowth_coordFourierMonomial γ), hmul_sym]
  have hpair := congrArg (fun T : 𝓢'(Euc N, ℂ) ↦
    T (φ.hasCompactSupport.toSchwartzMap φ.contDiff)) htd
  rw [lp_toTemperedDistribution_testFunction_eq, fourierMultiplierCLM_coordFourierMonomial_apply,
    lp_toTemperedDistribution_testFunction_eq] at hpair
  rw [hpair, coe_coordMultiDerivTest,
    ← integral_congr_ae (hw.mono fun x hx ↦ congrArg (· * coordMultiDeriv γ (φ : _ → ℂ) x) hx),
    weakMultiDeriv_ibp γ hγ w φ, ← mul_assoc,
    show (-1 : ℂ) ^ MultiIndex.degree γ * (-1 : ℂ) ^ MultiIndex.degree γ = 1 by
      rw [← mul_pow]; norm_num, one_mul]

private lemma continuous_sum_finset {X : Type*} [TopologicalSpace X] {ι : Type}
    (s : Finset ι) (F : ι → X → ℂ) (hF : ∀ i ∈ s, Continuous (F i)) :
    Continuous fun x ↦ ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x from
      funext fun x ↦ Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma integral_toLp_mul_contDiff_mul_coordMultiDeriv_test {N k : ℕ} {r : ℝ≥0∞}
    [Fact (1 ≤ r)] (hr1 : 1 < r) (hr_top : r ≠ ⊤) (w : ComplexWkp (vol N) ⊤ r (k + 1))
    (β₂ : MultiIndex N) (hβ₂ : MultiIndex.degree β₂ ≤ k + 1)
    {a : Euc N → ℂ} (ha : ContDiff ℝ (MultiIndex.degree β₂) a) (ψ : 𝓓((⊤ : Opens (Euc N)), ℂ)) :
    ∫ x, (ComplexWkp.toLp w : Euc N → ℂ) x * a x * coordMultiDeriv β₂ (ψ : Euc N → ℂ) x =
      (-1 : ℂ) ^ MultiIndex.degree β₂ * ∑ γ ∈ (MultiIndex.iicFinset β₂).attach,
        (β₂.choose γ.val : ℂ) * ∫ x, coordMultiDeriv (β₂ - γ.val) a x *
          (weakMultiDeriv γ.val ((degree_le_of_le
              (MultiIndex.mem_iicFinset_iff.1 γ.property)).trans hβ₂)
            w : Euc N → ℂ) x * ψ x := by
  let r' : ℝ≥0∞ := r.conjExponent
  have hrr' : r.HolderConjugate r' := ENNReal.HolderConjugate.conjExponent hr1.le
  obtain ⟨hr'1, _⟩ := one_lt_conjExponent_and_ne_top hr1 hr_top
  have : Fact (1 ≤ r') := ⟨hr'1.le⟩
  have hcont_pair : ∀ (ϕ : Euc N → ℂ), Continuous ϕ → HasCompactSupport ϕ →
      Continuous fun g : Lp ℂ r (volTop N) ↦ ∫ x, (g : Euc N → ℂ) x * ϕ x := fun ϕ hϕc hϕs ↦ by
    have hmem : MemLp ϕ r' volume := hϕc.memLp_of_hasCompactSupport hϕs
    rw [show (fun g : Lp ℂ r (volTop N) ↦ ∫ x, (g : _ → ℂ) x * ϕ x) =
        fun g : Lp ℂ r (volTop N) ↦ ∫ x, (hmem.toLp ϕ : _ → ℂ) x * (g : _ → ℂ) x from funext fun g ↦
      integral_congr_ae (hmem.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx, mul_comm])]
    exact continuous_integral_mul_lp hrr'.symm (hmem.toLp ϕ)
  have ha_cont : ∀ γ ∈ (MultiIndex.iicFinset β₂).attach,
      Continuous (coordMultiDeriv (β₂ - γ.val) a) := fun γ _ ↦
    (contDiff_iff_contDiffAt.2 fun x ↦ contDiffAt_coordMultiDeriv (k :=
        0) (β₂ - γ.val) ha.contDiffAt
      (by rw [MultiIndex.degree_sub (MultiIndex.mem_iicFinset_iff.1 γ.property)]; omega)).continuous
  let F₁ : ComplexWkp (vol N) ⊤ r (k + 1) → ℂ := fun u ↦
    ∫ x, (ComplexWkp.toLp u : _ → ℂ) x * (a x * coordMultiDeriv β₂ (ψ : _ → ℂ) x)
  let F₂ : ComplexWkp (vol N) ⊤ r (k + 1) → ℂ := fun u ↦ (-1 : ℂ) ^ MultiIndex.degree β₂ *
    ∑ γ ∈ (MultiIndex.iicFinset β₂).attach, (β₂.choose γ.val : ℂ) *
      ∫ x, (weakMultiDeriv γ.val ((degree_le_of_le
          (MultiIndex.mem_iicFinset_iff.1 γ.property)).trans hβ₂)
        u : _ → ℂ) x * (coordMultiDeriv (β₂ - γ.val) a x * ψ x)
  have hF₁_cont : Continuous F₁ :=
    (hcont_pair _ (ha.continuous.mul (contDiff_coordMultiDeriv ψ.contDiff β₂).continuous)
      ((coordMultiDerivTest β₂ ψ).hasCompactSupport.mul_left)).comp ComplexWkp.toLp.continuous
  have hF₂_cont : Continuous F₂ :=
    continuous_const.mul (continuous_sum_finset _ _ fun γ hγ ↦ continuous_const.mul
      ((hcont_pair _ ((ha_cont γ hγ).mul ψ.contDiff.continuous)
        (ψ.hasCompactSupport.mul_left)).comp (weakMultiDeriv γ.val _).continuous))
  have htest : ∀ η : 𝓓((⊤ : Opens (Euc N)), ℂ), F₁ (ComplexWkp.ofComplexTestFunction (k + 1) η) =
      F₂ (ComplexWkp.ofComplexTestFunction (k + 1) η) := fun η ↦ by
    let uη := ComplexWkp.ofComplexTestFunction (μ := vol N) (Ω := ⊤) (p := r) (k + 1) η
    have hto : (ComplexWkp.toLp uη : _ → ℂ) =ᵐ[volume] (η : _ → ℂ) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        ComplexWkp.toLp_ofComplexTestFunction_ae (k + 1) η
    have h1 : F₁ uη = ∫ x, η x * a x * coordMultiDeriv β₂ (ψ : _ → ℂ) x :=
      integral_congr_ae (hto.mono fun x hx ↦ by dsimp only; rw [hx]; ring)
    have hibp := integral_mul_coordMultiDeriv_eq (μ := volume) β₂
      (((η.contDiff.of_le (WithTop.coe_le_coe.2 le_top)).mul ha).contDiffOn) ψ
    have hleib : ∀ x, coordMultiDeriv β₂ (fun y ↦ η y * a y) x * ψ x =
        ∑ γ ∈ (MultiIndex.iicFinset β₂).attach, (β₂.choose γ.val : ℂ) *
          (coordMultiDeriv γ.val (η : _ → ℂ) x * (coordMultiDeriv (β₂ - γ.val) a x * ψ x)) :=
              fun x ↦ by
      change coordMultiDeriv β₂ ((η : _ → ℂ) * a) x * ψ x = _
      rw [coordMultiDeriv_mul_complex β₂
        (η.contDiff.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) ha.contDiffAt,
        Finset.sum_mul, ← Finset.sum_attach (MultiIndex.iicFinset β₂)]
      exact Finset.sum_congr rfl fun γ _ ↦ by ring
    have hint_γ : ∀ γ ∈ (MultiIndex.iicFinset β₂).attach,
        Integrable (fun x ↦ (β₂.choose γ.val : ℂ) * (coordMultiDeriv γ.val (η : _ → ℂ) x *
          (coordMultiDeriv (β₂ - γ.val) a x * ψ x))) volume := fun γ hγ ↦
      (continuous_const.mul ((contDiff_coordMultiDeriv η.contDiff γ.val).continuous.mul
        ((ha_cont γ hγ).mul ψ.contDiff.continuous))).integrable_of_hasCompactSupport
          (((ψ.hasCompactSupport.mul_left).mul_left).mul_left)
    rw [h1, hibp, integral_congr_ae (.of_forall hleib), integral_sum_finset _ _ hint_γ]
    dsimp only [F₂]; congr 1
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [integral_const_mul]; congr 1
    have hcompat : (weakMultiDeriv γ.val
        ((degree_le_of_le (MultiIndex.mem_iicFinset_iff.1 γ.property)).trans hβ₂) uη : _ →
            ℂ) =ᵐ[volume]
        coordMultiDeriv γ.val (η : _ → ℂ) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        weakMultiDeriv_contDiff_compat γ.val _ uη (f := (η : _ → ℂ))
          (η.contDiff.contDiffOn.of_le (WithTop.coe_le_coe.2 le_top))
          (ComplexWkp.toLp_ofComplexTestFunction_ae (k + 1) η)
    exact integral_congr_ae (hcompat.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  have heq := congrFun ((denseRange_ofComplexTestFunction_top hr_top (k + 1)).equalizer
    hF₁_cont hF₂_cont (funext htest)) w
  rw [show ∫ x, (ComplexWkp.toLp w : _ → ℂ) x * a x * coordMultiDeriv β₂ (ψ : _ → ℂ) x = F₁ w from
    integral_congr_ae (.of_forall fun x ↦ mul_assoc _ _ _), heq]
  dsimp only [F₂]; congr 1
  exact Finset.sum_congr rfl fun γ _ ↦ congrArg _ (integral_congr_ae (.of_forall fun x ↦ by ring))

private lemma coordMultiDeriv_sub_const_of_pos {N : ℕ} {δ : MultiIndex N}
    (hδ : 0 < MultiIndex.degree δ) {f : Euc N → ℂ} (hf : ContDiff ℝ (MultiIndex.degree δ) f)
    (C : ℂ) : coordMultiDeriv δ (fun x ↦ f x - C) = coordMultiDeriv δ f := by
  have haux : ∀ (l : List (Fin N)), l ≠ [] → ContDiff ℝ (l.length : ℕ) f →
      TauCeti.coordinateDeriv l (fun x ↦ f x - C) = TauCeti.coordinateDeriv l f := by
    intro l; induction l with
    | nil => intro h; exact False.elim (h rfl)
    | cons j js ih =>
      intro _ hcd; rcases js with _ | ⟨j', js'⟩
      · funext x
        rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
          TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
        exact congrArg (· (EuclideanSpace.single j 1))
          ((hcd.differentiable one_ne_zero x).hasFDerivAt.sub_const C).fderiv
      · have hsub := ih (List.cons_ne_nil _ _) (hcd.of_le (by norm_cast; simp))
        funext x; rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_cons, hsub]
  rw [coordMultiDeriv_def, coordMultiDeriv_def]
  exact haux (multiIndexCoordList δ)
    (fun h ↦ by
      have hl := congrArg List.length h
      rw [length_multiIndexCoordList, List.length_nil] at hl; omega)
    (by simpa [length_multiIndexCoordList] using hf)

private lemma bessel_pair_testFunction {N : ℕ} (hN : 1 ≤ N) {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr1 : 1 < r) (hr_top : r ≠ ⊤) {μ : ℝ} (hμ : 0 < μ) (δ : MultiIndex N) (j : ℕ)
    (hδj : MultiIndex.degree δ ≤ j) (F : Lp ℂ r (vol N)) (φ : 𝓓((⊤ : Opens (Euc N)), ℂ)) :
    TemperedDistribution.fourierMultiplierCLM ℂ
      (fun ξ : Euc N ↦ (((μ ^ 2 + ‖ξ‖ ^ 2) ^ ((j : ℝ) / 2) : ℝ) : ℂ))
      ((besselLpCLM hN hr1 hr_top hμ δ j hδj F : Lp ℂ r (vol N)) : 𝓢'(Euc N, ℂ))
      (φ.hasCompactSupport.toSchwartzMap φ.contDiff) = (-1 : ℂ) ^ MultiIndex.degree δ *
        ∫ x, (F : Euc N → ℂ) x * coordMultiDeriv δ (φ : Euc N → ℂ) x := by
  have hprod : besselDerivMultiplier μ δ j *
      (fun ξ : Euc N ↦ (((μ ^ 2 + ‖ξ‖ ^ 2) ^ ((j : ℝ) / 2) : ℝ) : ℂ)) = coordFourierMonomial δ :=
    funext fun ξ ↦ by
      simp only [Pi.mul_apply, besselDerivMultiplier_def]
      exact div_mul_cancel₀ _
        (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (by positivity) _).ne')
  rw [toTemperedDistribution_besselLpCLM,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (hasTemperateGrowth_besselDerivMultiplier hμ δ j)
      (hasTemperateGrowth_mu_sq_add_norm_sq_rpow hμ j),
    hprod, fourierMultiplierCLM_coordFourierMonomial_apply,
    lp_toTemperedDistribution_testFunction_eq, coe_coordMultiDerivTest]

private lemma const_resolvent_pair_testFunction {N m k : ℕ} (hN : 1 ≤ N)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr1 : 1 < r) (hr_top : r ≠ ⊤) {c : MultiIndex N → ℂ}
    (hc : IsStronglyEllipticConst m c) {μ : ℝ} (hμ : 0 < μ)
    (g : Lp ℂ r (vol N)) (φ : 𝓓((⊤ : Opens (Euc N)), ℂ)) :
    TemperedDistribution.fourierMultiplierCLM ℂ
      (fun ξ : Euc N ↦ (((μ ^ 2 + ‖ξ‖ ^ 2) ^ (((2 * m - 1 - k : ℕ) : ℝ) / 2) : ℝ) : ℂ))
      ((g : Lp ℂ r (vol N)) : 𝓢'(Euc N, ℂ)) (φ.hasCompactSupport.toSchwartzMap φ.contDiff) =
      ∫ x, (resLpCLM hN hr1 hr_top hc hμ 0 (2 * m - 1 - k) (by simp; omega) g : _ → ℂ) x *
        (((-1 : ℂ) ^ m * ∑ β ∈ multiIndicesEq N (2 * m),
            c β * coordMultiDeriv β (φ : Euc N → ℂ) x) + (μ : ℂ) ^ (2 * m) * φ x) := by
  let u := resLpCLM hN hr1 hr_top hc hμ 0 (2 * m - 1 - k) (by simp; omega) g
  have hprod : resDerivMultiplier m c μ 0 (2 * m - 1 - k) * ellipticResDenom m c μ =
      fun ξ ↦ (((μ ^ 2 + ‖ξ‖ ^ 2) ^ (((2 * m - 1 - k : ℕ) : ℝ) / 2) : ℝ) : ℂ) :=
    funext fun ξ ↦ by
      simp only [Pi.mul_apply, resDerivMultiplier_def, coordFourierMonomial_zero, one_mul]
      exact div_mul_cancel₀ _ (ellipticResDenom_ne_zero hc hμ ξ)
  have htd : TemperedDistribution.fourierMultiplierCLM ℂ
      (fun ξ : Euc N ↦ (((μ ^ 2 + ‖ξ‖ ^ 2) ^ (((2 * m - 1 - k : ℕ) : ℝ) / 2) : ℝ) : ℂ))
      ((g : Lp ℂ r (vol N)) : 𝓢'(Euc N, ℂ)) =
      TemperedDistribution.fourierMultiplierCLM ℂ (ellipticResDenom m c μ)
        ((u : Lp ℂ r (vol N)) : 𝓢'(Euc N, ℂ)) := by
    rw [toTemperedDistribution_resLpCLM,
      TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
        (hasTemperateGrowth_resDerivMultiplier hc hμ 0 (2 * m - 1 - k))
        (hasTemperateGrowth_ellipticResDenom m c μ), hprod]
  let g_sum : Euc N → ℂ := fun ξ ↦ ∑ β ∈ multiIndicesEq N (2 * m), c β * coordFourierMonomial β ξ
  have hsym : ellipticResDenom m c μ = ((-1 : ℂ) ^ m • g_sum) + fun _ ↦ (μ : ℂ) ^ (2 * m) :=
    funext fun ξ ↦ by
      have hI : (-1 : ℂ) ^ m * (2 * Real.pi * Complex.I) ^ (2 * m) =
        (2 * Real.pi : ℂ) ^ (2 * m) := by
        rw [mul_pow, pow_mul Complex.I 2 m, Complex.I_sq, mul_left_comm, ← mul_pow]; norm_num
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, g_sum, ellipticResDenom_def,
        constPrincipalSymbol_def]; congr 1
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      rw [coordFourierMonomial_def, mem_multiIndicesEq.1 hβ, ← hI]; ring
  have htg_term : ∀ β ∈ multiIndicesEq N (2 * m),
      (fun ξ : Euc N ↦ c β * coordFourierMonomial β ξ).HasTemperateGrowth :=
    fun β _ ↦ (Function.HasTemperateGrowth.const _).mul (hasTemperateGrowth_coordFourierMonomial β)
  have htg_sum : g_sum.HasTemperateGrowth := Function.HasTemperateGrowth.sum htg_term
  have htg_smul : ((-1 : ℂ) ^ m • g_sum).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const ((-1 : ℂ) ^ m)).mul htg_sum
  let Sφ := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  rw [htd, hsym, TemperedDistribution.fourierMultiplierCLM_add htg_smul
      (Function.HasTemperateGrowth.const _), add_apply,
    TemperedDistribution.fourierMultiplierCLM_smul htg_sum, smul_apply,
    TemperedDistribution.fourierMultiplierCLM_sum (F := ℂ) htg_term, sum_apply,
    TemperedDistribution.fourierMultiplierCLM_const, smul_apply, ContinuousLinearMap.id_apply,
    add_apply, smul_apply, smul_apply, sum_apply, lp_toTemperedDistribution_testFunction_eq]
  have hsum_eval : ∑ β ∈ multiIndicesEq N (2 * m),
      TemperedDistribution.fourierMultiplierCLM ℂ (fun ξ ↦ c β * coordFourierMonomial β ξ)
        ((u : Lp ℂ r (vol N)) : 𝓢'(_, ℂ)) Sφ =
      ∑ β ∈ multiIndicesEq N (2 * m), c β * ∫ x, (u : _ → ℂ) x * coordMultiDeriv β (φ : _ → ℂ) x :=
    Finset.sum_congr rfl fun β hβ ↦ by
      rw [show (fun ξ ↦ c β * coordFourierMonomial β ξ) = c β • coordFourierMonomial β from rfl,
        TemperedDistribution.fourierMultiplierCLM_smul (hasTemperateGrowth_coordFourierMonomial β),
        smul_apply, smul_apply, fourierMultiplierCLM_coordFourierMonomial_apply,
        lp_toTemperedDistribution_testFunction_eq, coe_coordMultiDerivTest, mem_multiIndicesEq.1 hβ,
        show (-1 : ℂ) ^ (2 * m) = 1 by rw [pow_mul]; norm_num, one_mul, smul_eq_mul]
  rw [hsum_eval, smul_eq_mul, smul_eq_mul]
  have hint_sum : ∀ β ∈ multiIndicesEq N (2 * m),
      Integrable (fun x ↦ c β * ((u : _ → ℂ) x * coordMultiDeriv β (φ : _ → ℂ) x)) volume :=
    fun β _ ↦ (integrable_lp_mul_memLp_top_mul_test u (memLp_top_const (c β))
      (coordMultiDerivTest β φ)).congr (.of_forall fun x ↦ by
        dsimp only; rw [coe_coordMultiDerivTest]; ring)
  have hint_φ : Integrable (fun x ↦ (u : _ → ℂ) x * φ x) volume :=
    (integrable_lp_mul_memLp_top_mul_test u (memLp_top_const (1 : ℂ)) φ).congr
      (.of_forall fun x ↦ by dsimp only; ring)
  rw [show ∑ β ∈ multiIndicesEq N (2 * m), c β * ∫ x, (u : _ → ℂ) x * coordMultiDeriv β (φ : _ →
    ℂ) x =
      ∫ x, ∑ β ∈ multiIndicesEq N (2 * m), c β * ((u : _ → ℂ) x * coordMultiDeriv β (φ : _ →
        ℂ) x) by
    rw [integral_sum_finset _ _ hint_sum]
    exact Finset.sum_congr rfl fun β _ ↦ (integral_const_mul _ _).symm,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_sum_finset _ _ hint_sum).const_mul _) (hint_φ.const_mul _)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have h1 : (-1 : ℂ) ^ m * ∑ β ∈ multiIndicesEq N (2 * m),
      c β * ((u : _ → ℂ) x * coordMultiDeriv β (φ : _ → ℂ) x) =
      (u : _ → ℂ) x * ((-1 : ℂ) ^ m * ∑ β ∈ multiIndicesEq N (2 * m),
        c β * coordMultiDeriv β (φ : _ → ℂ) x) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by ring
  dsimp only [u] at h1 ⊢; rw [h1]; ring

private lemma memLp_bTilde_deriv {N m k : ℕ} {c : MultiIndex N → ℂ}
    {b : MultiIndex N → Euc N → ℂ}
    (hb_bdd : ∀ β, MultiIndex.degree β ≤ 2 * m → MemLp (b β) ⊤ (volTop N))
    (hb_cd : ∀ β, 0 < MultiIndex.degree β → MultiIndex.degree β ≤ 2 * m →
      ContDiff ℝ (MultiIndex.degree β) (b β))
    (hb_deriv_bdd : ∀ β, 0 < MultiIndex.degree β → MultiIndex.degree β ≤ 2 * m →
      ∀ γ, γ ≤ β → MemLp (coordMultiDeriv γ (b β)) ⊤ volume)
    (β : MultiIndex N) (hβ : MultiIndex.degree β ≤ 2 * m) (γ : MultiIndex N) :
    MemLp (coordMultiDeriv ((splitMultiIndex β (2 * m - 1 - k)).2 - γ)
      (fun x ↦ b β x - if MultiIndex.degree β = 2 * m then c β else 0)) ⊤ volume := by
  let β₂ := (splitMultiIndex β (2 * m - 1 - k)).2
  by_cases hδ0 : β₂ - γ = 0
  · rw [hδ0, coordMultiDeriv_zero]
    have hb : MemLp (b β) ⊤ volume := by
      simpa only [volTop, TopSet, Opens.coe_top, Measure.restrict_univ] using hb_bdd β hβ
    exact hb.sub (memLp_top_const _)
  · have hδpos : 0 < MultiIndex.degree (β₂ - γ) :=
      Nat.pos_of_ne_zero fun h0 ↦ hδ0 (MultiIndex.eq_zero_of_degree_eq_zero h0)
    have hδle : β₂ - γ ≤ β :=
      le_trans (show β₂ - γ ≤ β₂ from fun i ↦ Nat.sub_le (β₂ i) (γ i)) (splitMultiIndex_snd_le β _)
    have hδdeg_le : MultiIndex.degree (β₂ - γ) ≤ MultiIndex.degree β := degree_le_of_le hδle
    have hβpos : 0 < MultiIndex.degree β := lt_of_lt_of_le hδpos hδdeg_le
    rw [coordMultiDeriv_sub_const_of_pos hδpos ((hb_cd β hβpos hβ).of_le (mod_cast hδdeg_le))]
    exact hb_deriv_bdd β hβpos hβ (β₂ - γ) hδle

private def upgradeTermCLM {N m k : ℕ} (hN : 1 ≤ N) (hk : k < 2 * m) {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr1 : 1 < r) (hr_top : r ≠ ⊤) {c : MultiIndex N → ℂ} (hc : IsStronglyEllipticConst m c)
    {μ : ℝ} (hμ : 0 < μ) (b : MultiIndex N → Euc N → ℂ)
    (haCoeff : ∀ (β : MultiIndex N), MultiIndex.degree β ≤ 2 * m → ∀ γ : MultiIndex N,
      MemLp (coordMultiDeriv ((splitMultiIndex β (2 * m - 1 - k)).2 - γ)
        (fun x ↦ b β x - if MultiIndex.degree β = 2 * m then c β else 0)) ⊤ volume)
    (β : {β // β ∈ multiIndicesLe N (2 * m)})
    (γ : {γ // γ ∈ MultiIndex.iicFinset (splitMultiIndex β.val (2 * m - 1 - k)).2}) :
    Lp ℂ r (vol N) →L[ℂ] Lp ℂ r (vol N) :=
  have hβle : MultiIndex.degree β.val ≤ 2 * m := mem_multiIndicesLe.1 β.property
  have hγdeg : MultiIndex.degree γ.val + (2 * m - 1 - k) ≤ 2 * m := by
    have h1 := degree_le_of_le (MultiIndex.mem_iicFinset_iff.1 γ.property)
    have h2 := degree_splitMultiIndex_snd_le hk hβle; omega
  ((-1 : ℂ) ^ m * (-1 : ℂ) ^ MultiIndex.degree β.val *
      ((splitMultiIndex β.val (2 * m - 1 - k)).2.choose γ.val : ℂ)) •
    (besselLpCLM hN hr1 hr_top hμ (splitMultiIndex β.val (2 * m - 1 - k)).1 (2 * m - 1 - k)
        (degree_splitMultiIndex_fst_le β.val _)).comp
      (((ContinuousLinearMap.mul ℂ ℂ).holderL volume ⊤ r r ((haCoeff β.val hβle γ.val).toLp _)).comp
        (resLpCLM hN hr1 hr_top hc hμ γ.val (2 * m - 1 - k) hγdeg))

private lemma opNorm_upgradeTermCLM_le {N m k : ℕ} (hN : 1 ≤ N) (hk : k < 2 * m) {r : ℝ≥0∞}
    [Fact (1 ≤ r)] (hr1 : 1 < r) (hr_top : r ≠ ⊤) {c : MultiIndex N → ℂ}
    (hc : IsStronglyEllipticConst m c) {C_res C_bes : ℝ} (hC_res_pos : 0 < C_res)
    (hC_bes_pos : 0 < C_bes)
    (hC_res : ∀ {μ : ℝ} (hμ : 0 < μ) (α : MultiIndex N)
      (hαj : MultiIndex.degree α + (2 * m - 1 - k) ≤ 2 * m),
      ‖resLpCLM (r := r) hN hr1 hr_top hc hμ α (2 * m - 1 - k) hαj‖ ≤
        C_res * μ ^ ((MultiIndex.degree α + ((2 * m - 1 - k : ℕ) : ℤ)) - (2 * m : ℤ)))
    (hC_bes : ∀ {μ : ℝ} (hμ : 0 < μ) (α : MultiIndex N) (hαj : MultiIndex.degree α ≤ 2 * m - 1 - k),
      ‖besselLpCLM (r := r) hN hr1 hr_top hμ α (2 * m - 1 - k) hαj‖ ≤
        C_bes * μ ^ ((MultiIndex.degree α : ℤ) - ((2 * m - 1 - k : ℕ) : ℤ)))
    {ε₀ : ℝ} (hε₀_pos : 0 < ε₀) {μ : ℝ} (hμ1 : 1 ≤ μ) (b : MultiIndex N → Euc N → ℂ)
    (hb_osc : ∀ β, MultiIndex.degree β = 2 * m → ∀ᵐ x ∂(vol N), ‖b β x - c β‖ ≤ ε₀)
    (haCoeff : ∀ (β : MultiIndex N), MultiIndex.degree β ≤ 2 * m → ∀ γ : MultiIndex N,
      MemLp (coordMultiDeriv ((splitMultiIndex β (2 * m - 1 - k)).2 - γ)
        (fun x ↦ b β x - if MultiIndex.degree β = 2 * m then c β else 0)) ⊤ volume)
    (β : {β // β ∈ multiIndicesLe N (2 * m)})
    (γ : {γ // γ ∈ MultiIndex.iicFinset (splitMultiIndex β.val (2 * m - 1 - k)).2}) :
    ‖upgradeTermCLM (r := r) hN hk hr1 hr_top hc (lt_of_lt_of_le zero_lt_one hμ1) b haCoeff β γ‖ ≤
      (if MultiIndex.degree β.val = 2 * m ∧ γ.val = (splitMultiIndex β.val (2 * m - 1 - k)).2 then
        C_bes * C_res * ε₀ else 0) +
      (((splitMultiIndex β.val (2 * m - 1 - k)).2).choose γ.val : ℝ) *
        ‖(haCoeff β.val (mem_multiIndicesLe.1 β.property) γ.val).toLp _‖ * (C_bes * C_res / μ) := by
  have hμpos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ1
  let j := 2 * m - 1 - k; let β₁ := (splitMultiIndex β.val j).1; let β₂ :=
      (splitMultiIndex β.val j).2
  have hβle : MultiIndex.degree β.val ≤ 2 * m := mem_multiIndicesLe.1 β.property
  have hγle : γ.val ≤ β₂ := MultiIndex.mem_iicFinset_iff.1 γ.property
  have hγdeg_le : MultiIndex.degree γ.val ≤ MultiIndex.degree β₂ := degree_le_of_le hγle
  have hβ₂le : MultiIndex.degree β₂ ≤ k + 1 := degree_splitMultiIndex_snd_le hk hβle
  have hγdeg : MultiIndex.degree γ.val + j ≤ 2 * m := by dsimp only [j]; omega
  have hadd_deg : MultiIndex.degree β₁ + MultiIndex.degree β₂ = MultiIndex.degree β.val := by
    dsimp only [β₁, β₂]; rw [← MultiIndex.degree_add, splitMultiIndex_add]
  have hbase : ‖upgradeTermCLM (r := r) hN hk hr1 hr_top hc hμpos b haCoeff β γ‖ ≤
      (β₂.choose γ.val : ℝ) * ‖(haCoeff β.val hβle γ.val).toLp _‖ *
        (C_bes * C_res * μ ^ ((MultiIndex.degree β₁ +
          MultiIndex.degree γ.val : ℤ) - (2 * m : ℤ))) := by
    have hpow : μ ^ ((MultiIndex.degree β₁ : ℤ) - (j : ℤ)) *
        μ ^ ((MultiIndex.degree γ.val + (j : ℤ)) - (2 * m : ℤ)) =
        μ ^ ((MultiIndex.degree β₁ + MultiIndex.degree γ.val : ℤ) - (2 * m : ℤ)) := by
      rw [← zpow_add₀ hμpos.ne']; congr 1; ring
    have hinner : ‖(besselLpCLM (r := r) hN hr1 hr_top hμpos β₁ j
        (degree_splitMultiIndex_fst_le β.val j)).comp
        (((ContinuousLinearMap.mul ℂ ℂ).holderL volume ⊤ r r
            ((haCoeff β.val hβle γ.val).toLp _)).comp
          (resLpCLM hN hr1 hr_top hc hμpos γ.val j hγdeg))‖ ≤
        (C_bes * μ ^ ((MultiIndex.degree β₁ : ℤ) - (j : ℤ))) *
          (‖(haCoeff β.val hβle γ.val).toLp _‖ *
            (C_res * μ ^ ((MultiIndex.degree γ.val + (j : ℤ)) - (2 * m : ℤ)))) := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
          (norm_nonneg _)).trans ?_)
      exact mul_le_mul (hC_bes hμpos β₁ (degree_splitMultiIndex_fst_le β.val j))
        (mul_le_mul (opNorm_mul_holderL_le (p := r) ((haCoeff β.val hβle γ.val).toLp _))
          (hC_res hμpos γ.val hγdeg) (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
    rw [upgradeTermCLM, norm_smul, show ‖(-1 : ℂ) ^ m * (-1 : ℂ) ^ MultiIndex.degree β.val *
        (β₂.choose γ.val : ℂ)‖ = (β₂.choose γ.val : ℝ) by simp [norm_pow]]
    calc (β₂.choose γ.val : ℝ) * _
        ≤ (β₂.choose γ.val : ℝ) * ((C_bes * μ ^ ((MultiIndex.degree β₁ : ℤ) - (j : ℤ))) *
            (‖(haCoeff β.val hβle γ.val).toLp _‖ *
              (C_res * μ ^ ((MultiIndex.degree γ.val + (j : ℤ)) - (2 * m : ℤ))))) :=
          mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg _)
      _ = (β₂.choose γ.val : ℝ) * ‖(haCoeff β.val hβle γ.val).toLp _‖ *
            (C_bes * C_res * (μ ^ ((MultiIndex.degree β₁ : ℤ) - (j : ℤ)) *
              μ ^ ((MultiIndex.degree γ.val + (j : ℤ)) - (2 * m : ℤ)))) := by ring
      _ = _ := by rw [hpow]
  by_cases htop : MultiIndex.degree β.val = 2 * m ∧ γ.val = β₂
  · rcases htop with ⟨hdeg, hγeq⟩
    have hcoeff_le : ‖(haCoeff β.val hβle γ.val).toLp _‖ ≤ ε₀ :=
      norm_toLp_top_le_of_ae_norm_le _ hε₀_pos.le (by
        filter_upwards [hb_osc β.val hdeg] with x hx
        have hsub0 : (splitMultiIndex β.val (2 * m - 1 - k)).2 - γ.val = 0 := by
          rw [hγeq]; exact funext fun i ↦ Nat.sub_self _
        simpa [hsub0, hdeg] using hx)
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hdeg, hγeq⟩)]
    refine hbase.trans ?_
    rw [show β₂.choose γ.val = 1 by rw [hγeq, MultiIndex.choose_self], Nat.cast_one, one_mul,
      show (MultiIndex.degree β₁ + MultiIndex.degree γ.val : ℤ) - (2 * m : ℤ) =
          0 by rw [hγeq]; omega,
      zpow_zero, mul_one]
    exact (show ‖(haCoeff β.val hβle γ.val).toLp _‖ * (C_bes * C_res) ≤ C_bes * C_res * ε₀ by
      nlinarith [mul_pos hC_bes_pos hC_res_pos]).trans (le_add_of_nonneg_right (by positivity))
  · have hlt : MultiIndex.degree β₁ + MultiIndex.degree γ.val < 2 * m := by
      by_cases hdeg : MultiIndex.degree β.val = 2 * m
      · have hγlt : MultiIndex.degree γ.val < MultiIndex.degree β₂ :=
          lt_of_le_of_ne hγdeg_le fun heq ↦ htop ⟨hdeg, by
            have h0 := MultiIndex.eq_zero_of_degree_eq_zero
              (by rw [MultiIndex.degree_sub hγle]; omega)
            ext i; have hi : (β₂ - γ.val) i = 0 := congrFun h0 i
            have hgi : γ.val i ≤ β₂ i := hγle i; simp only [Pi.sub_apply] at hi; omega⟩
        omega
      · omega
    have hpow_le : μ ^ ((MultiIndex.degree β₁ + MultiIndex.degree γ.val : ℤ) - (2 * m : ℤ)) ≤ μ⁻¹ :=
      (zpow_le_zpow_right₀ hμ1 (by omega)).trans_eq (zpow_neg_one μ)
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (htop h), zero_add]
    exact hbase.trans ((by gcongr : _ ≤
        (β₂.choose γ.val : ℝ) * ‖(haCoeff β.val hβle γ.val).toLp _‖ *
      (C_bes * C_res * μ⁻¹)).trans_eq (by rw [div_eq_mul_inv]))

private lemma eval_upgradePerturbation_beta {N m k : ℕ} (hN : 1 ≤ N) (hk : k < 2 * m)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr1 : 1 < r) (hr_top : r ≠ ⊤) {c : MultiIndex N → ℂ}
    (hc : IsStronglyEllipticConst m c) {μ : ℝ} (hμ : 0 < μ) (b : MultiIndex N → Euc N → ℂ)
    (hb_cd : ∀ β, 0 < MultiIndex.degree β → MultiIndex.degree β ≤ 2 * m →
      ContDiff ℝ (MultiIndex.degree β) (b β))
    (haCoeff : ∀ (β : MultiIndex N), MultiIndex.degree β ≤ 2 * m → ∀ γ : MultiIndex N,
      MemLp (coordMultiDeriv ((splitMultiIndex β (2 * m - 1 - k)).2 - γ)
        (fun x ↦ b β x - if MultiIndex.degree β = 2 * m then c β else 0)) ⊤ volume)
    (g : Lp ℂ r (vol N)) (w : ComplexWkp (vol N) ⊤ r (k + 1))
    (hw_deriv : ∀ (γ : MultiIndex N) (hγ : MultiIndex.degree γ ≤ k + 1),
      (weakMultiDeriv γ hγ w : Euc N → ℂ) =ᵐ[volume]
        (resLpCLM hN hr1 hr_top hc hμ γ (2 * m - 1 - k) (by omega) g : _ → ℂ))
    (β : {β // β ∈ multiIndicesLe N (2 * m)}) (φ : 𝓓((⊤ : Opens (Euc N)), ℂ)) :
    TemperedDistribution.fourierMultiplierCLM ℂ
      (fun ξ : Euc N ↦ (((μ ^ 2 + ‖ξ‖ ^ 2) ^ (((2 * m - 1 - k : ℕ) : ℝ) / 2) : ℝ) : ℂ))
      ((∑ γ ∈ (MultiIndex.iicFinset (splitMultiIndex β.val (2 * m - 1 - k)).2).attach,
          upgradeTermCLM hN hk hr1 hr_top hc hμ b haCoeff β γ g : Lp ℂ r (vol N)) : 𝓢'(Euc N, ℂ))
      (φ.hasCompactSupport.toSchwartzMap φ.contDiff) =
      (-1 : ℂ) ^ m * ∫ x, (ComplexWkp.toLp w : Euc N → ℂ) x *
        (b β.val x - if MultiIndex.degree β.val = 2 * m then c β.val else 0) *
        coordMultiDeriv β.val (φ : Euc N → ℂ) x := by
  let j := 2 * m - 1 - k; let β₁ := (splitMultiIndex β.val j).1; let β₂ :=
      (splitMultiIndex β.val j).2
  let bTilde_β : Euc N → ℂ :=
      fun x ↦ b β.val x - if MultiIndex.degree β.val = 2 * m then c β.val else 0
  have hβle : MultiIndex.degree β.val ≤ 2 * m := mem_multiIndicesLe.1 β.property
  have hβ₂le : MultiIndex.degree β₂ ≤ k + 1 := degree_splitMultiIndex_snd_le hk hβle
  have hdeg_add : MultiIndex.degree β.val = MultiIndex.degree β₁ + MultiIndex.degree β₂ := by
    dsimp only [β₁, β₂]; rw [← MultiIndex.degree_add, splitMultiIndex_add]
  let B_j : Euc N → ℂ := fun ξ ↦ (((μ ^ 2 + ‖ξ‖ ^ 2) ^ ((j : ℝ) / 2) : ℝ) : ℂ)
  let Sφ := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  rw [Lp.toTemperedDistribution_sum, map_sum, sum_apply]
  have hterm_eval : ∀ γ ∈ (MultiIndex.iicFinset β₂).attach,
      TemperedDistribution.fourierMultiplierCLM ℂ B_j
        ((upgradeTermCLM hN hk hr1 hr_top hc hμ b haCoeff β γ g : Lp ℂ r (vol N)) : 𝓢'(_, ℂ)) Sφ =
        (-1 : ℂ) ^ m * (-1 : ℂ) ^ MultiIndex.degree β₂ * (β₂.choose γ.val : ℂ) *
          ∫ x, coordMultiDeriv (β₂ - γ.val) bTilde_β x *
            (weakMultiDeriv γ.val ((degree_le_of_le
                (MultiIndex.mem_iicFinset_iff.1 γ.property)).trans hβ₂le)
              w : _ → ℂ) x * coordMultiDeriv β₁ (φ : _ → ℂ) x := fun γ _ ↦ by
    have hγdeg_k : MultiIndex.degree γ.val ≤ k + 1 :=
      (degree_le_of_le (MultiIndex.mem_iicFinset_iff.1 γ.property)).trans hβ₂le
    have hγdeg : MultiIndex.degree γ.val + j ≤ 2 * m := by dsimp only [j]; omega
    rw [upgradeTermCLM, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      Lp.toTemperedDistribution_smul, map_smul, smul_apply, smul_eq_mul,
      bessel_pair_testFunction hN hr1 hr_top hμ β₁ j (degree_splitMultiIndex_fst_le β.val j) _ φ]
    have hsign : ((-1 : ℂ) ^ m * (-1 : ℂ) ^ MultiIndex.degree β.val * (β₂.choose γ.val : ℂ)) *
        (-1 : ℂ) ^ MultiIndex.degree β₁ =
        (-1 : ℂ) ^ m * (-1 : ℂ) ^ MultiIndex.degree β₂ * (β₂.choose γ.val : ℂ) := by
      have h1 : (-1 : ℂ) ^ MultiIndex.degree β₁ * (-1 : ℂ) ^ MultiIndex.degree β₁ = 1 := by
        rw [← mul_pow]; norm_num
      rw [hdeg_add, pow_add]; linear_combination
        (-1 : ℂ) ^ m * (-1 : ℂ) ^ MultiIndex.degree β₂ * (β₂.choose γ.val : ℂ) * h1
    rw [← mul_assoc, hsign]; congr 1
    refine integral_congr_ae ?_
    filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := r)
        ((haCoeff β.val hβle γ.val).toLp _) (resLpCLM hN hr1 hr_top hc hμ γ.val j hγdeg g),
      (haCoeff β.val hβle γ.val).coeFn_toLp, hw_deriv γ.val hγdeg_k] with x h1 h2 h3
    change (((ContinuousLinearMap.mul ℂ ℂ).holder r ((haCoeff β.val hβle γ.val).toLp _)
      (resLpCLM hN hr1 hr_top hc hμ γ.val j hγdeg g) : Lp ℂ r (vol N)) : _ → ℂ) x * _ = _
    rw [h1, ContinuousLinearMap.mul_apply', h2, h3]
  rw [Finset.sum_congr rfl hterm_eval,
    show ∑ γ ∈ (MultiIndex.iicFinset β₂).attach, (-1 : ℂ) ^ m * (-1 : ℂ) ^ MultiIndex.degree β₂ *
        (β₂.choose γ.val : ℂ) * ∫ x, coordMultiDeriv (β₂ - γ.val) bTilde_β x *
          (weakMultiDeriv γ.val ((degree_le_of_le
              (MultiIndex.mem_iicFinset_iff.1 γ.property)).trans hβ₂le)
            w : _ → ℂ) x * coordMultiDeriv β₁ (φ : _ → ℂ) x =
      (-1 : ℂ) ^ m * ((-1 : ℂ) ^ MultiIndex.degree β₂ * ∑ γ ∈ (MultiIndex.iicFinset β₂).attach,
        (β₂.choose γ.val : ℂ) * ∫ x, coordMultiDeriv (β₂ - γ.val) bTilde_β x *
          (weakMultiDeriv γ.val ((degree_le_of_le
              (MultiIndex.mem_iicFinset_iff.1 γ.property)).trans hβ₂le)
            w : _ → ℂ) x * coordMultiDeriv β₁ (φ : _ → ℂ) x) by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun γ _ ↦ by ring]
  congr 1
  by_cases hβ0 : MultiIndex.degree β.val = 0
  · have hβeq : β.val = 0 := MultiIndex.eq_zero_of_degree_eq_zero hβ0
    have hβ₁eq : β₁ = 0 := MultiIndex.eq_zero_of_degree_eq_zero (by omega)
    have hβ₂deg0 : MultiIndex.degree β₂ = 0 := by omega
    have hβ₂eq : β₂ = 0 := MultiIndex.eq_zero_of_degree_eq_zero hβ₂deg0
    have hsum0 : ∑ γ ∈ (MultiIndex.iicFinset β₂).attach, (β₂.choose γ.val : ℂ) *
        ∫ x, coordMultiDeriv (β₂ - γ.val) bTilde_β x *
          (weakMultiDeriv γ.val ((degree_le_of_le
              (MultiIndex.mem_iicFinset_iff.1 γ.property)).trans hβ₂le)
            w : _ → ℂ) x * coordMultiDeriv β₁ (φ : _ → ℂ) x =
        ∫ x, (ComplexWkp.toLp w : _ → ℂ) x * bTilde_β x * coordMultiDeriv β.val (φ : _ → ℂ) x := by
      rw [Finset.sum_eq_single ⟨0, MultiIndex.zero_mem_iicFinset β₂⟩]
      · rw [weakMultiDeriv_zero (k + 1) w, show β₂ - (0 : MultiIndex N) = 0 by
            rw [hβ₂eq]; exact funext fun _ ↦ rfl, hβeq, hβ₁eq, MultiIndex.choose_zero_right,
          Nat.cast_one, one_mul, coordMultiDeriv_zero, coordMultiDeriv_zero]
        exact integral_congr_ae (.of_forall fun x ↦ by ring)
      · intro γ _ hne
        have hle : γ.val ≤ β₂ := MultiIndex.mem_iicFinset_iff.1 γ.property
        exact False.elim (hne (Subtype.ext (funext fun i ↦
          Nat.eq_zero_of_le_zero (by simpa [hβ₂eq] using hle i))))
      · intro hmem; exact False.elim (hmem (Finset.mem_attach _ _))
    rw [hsum0, hβ₂deg0, pow_zero, one_mul]
  · have hβpos : 0 < MultiIndex.degree β.val := Nat.pos_of_ne_zero hβ0
    have ha_cd : ContDiff ℝ (MultiIndex.degree β₂) bTilde_β :=
      ((hb_cd β.val hβpos hβle).sub contDiff_const).of_le
        (mod_cast (by omega : MultiIndex.degree β₂ ≤ MultiIndex.degree β.val))
    have hibp := (integral_toLp_mul_contDiff_mul_coordMultiDeriv_test hr1 hr_top w β₂ hβ₂le
      ha_cd (coordMultiDerivTest β₁ φ)).symm
    rw [coe_coordMultiDerivTest] at hibp; rw [hibp]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have hcd_φ : ContDiffAt ℝ ((MultiIndex.degree β₂ : ℕ∞ω) + (MultiIndex.degree β₁ : ℕ∞ω))
        (φ : _ → ℂ) x :=
      φ.contDiff.contDiffAt.of_le (by rw [← Nat.cast_add]; exact WithTop.coe_le_coe.2 le_top)
    dsimp only; rw [← coordMultiDeriv_add_index β₂ β₁ hcd_φ, add_comm β₂ β₁, splitMultiIndex_add]

/-- **Variable-coefficient whole-space `W^{k + 1, r}` distributional regularity upgrade.** For
`0 ≤ k < 2m` and `j = 2m - 1 - k`, let `c` be a strongly elliptic constant-coefficient symbol of
order `2m`. There exists `ε₀ > 0` (depending only on `N, m, k, r, c`) such that for every bounded
variable-coefficient family `b` whose top-order coefficients stay within `ε₀` of `c` a.e. and whose
positive-order coefficients are `C^{|β|}` with bounded derivatives, for all sufficiently large
`μ ≥ μ₀`, any `v ∈ L^r(ℝ^N; ℂ)` solving the distributional equation
`⟨v, (L_b + μ^{2m} I) φ⟩ = ∑_{|δ| ≤ j} ⟨G_δ, D^δ φ⟩` agrees a.e. with an element of
`ComplexWkp volume ⊤ r (k + 1)`. -/
theorem exists_complexWkp_succ_of_distributional_wholeSpace {N m k : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    (hk : k < 2 * m) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr1 : 1 < r) (hr_top : r ≠ ⊤)
    (c : MultiIndex N → ℂ) (hc : IsStronglyEllipticConst m c) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (b : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ),
        (∀ β, MultiIndex.degree β ≤ 2 * m →
          MemLp (b β) ⊤ (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) :
            Set (EuclideanSpace ℝ (Fin N))))) →
        (∀ β, MultiIndex.degree β = 2 * m →
          ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), ‖b β x - c β‖ ≤ ε₀) →
        (∀ β, 0 < MultiIndex.degree β → MultiIndex.degree β ≤ 2 * m →
          ContDiff ℝ (MultiIndex.degree β) (b β)) →
        (∀ β, 0 < MultiIndex.degree β → MultiIndex.degree β ≤ 2 * m →
          ∀ γ, γ ≤ β → MemLp (coordMultiDeriv γ (b β)) ⊤
            (volume : Measure (EuclideanSpace ℝ (Fin N)))) →
      ∃ μ₀ : ℝ, 1 ≤ μ₀ ∧ ∀ {μ : ℝ}, μ₀ ≤ μ →
        ∀ (v : Lp ℂ r (volume : Measure (EuclideanSpace ℝ (Fin N))))
          (G : MultiIndex N → Lp ℂ r (volume : Measure (EuclideanSpace ℝ (Fin N)))),
          (∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℂ),
            ∫ x, (v : EuclideanSpace ℝ (Fin N) → ℂ) x *
              (((-1 : ℂ) ^ m * ∑ β ∈ multiIndicesLe N (2 * m),
                  b β x * coordMultiDeriv β (φ : EuclideanSpace ℝ (Fin N) → ℂ) x) +
                (μ : ℂ) ^ (2 * m) * φ x) =
              ∑ δ ∈ multiIndicesLe N (2 * m - 1 - k),
                ∫ x, (G δ : EuclideanSpace ℝ (Fin N) → ℂ) x *
                  coordMultiDeriv δ (φ : EuclideanSpace ℝ (Fin N) → ℂ) x) →
          ∃ w : ComplexWkp (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ r (k + 1),
            (ComplexWkp.toLp w : EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[volume] v := by
  let j := 2 * m - 1 - k
  obtain ⟨ε_uniq, hε_uniq_pos, huniq⟩ :=
    ae_eq_zero_of_integral_wholeSpaceVarOp_eq_zero (r := r) hN hm hr1 hr_top c hc
  obtain ⟨C_res, hC_res_pos, hC_res⟩ := exists_const_opNorm_resLpCLM_le (r := r) hN hr1 hr_top hc j
  obtain ⟨C_bes, hC_bes_pos, hC_bes⟩ :=
    exists_const_opNorm_besselLpCLM_le (N := N) (r := r) hN hr1 hr_top j
  let n_top : ℝ := ((multiIndicesLe N (2 * m)).card : ℝ) + 1
  have hn_top : 0 < n_top := by positivity
  let ε_neumann : ℝ := 1 / (4 * n_top * C_bes * C_res)
  have hε_neumann_pos : 0 < ε_neumann := by positivity
  let ε₀ : ℝ := min ε_uniq ε_neumann
  have hε₀_pos : 0 < ε₀ := lt_min hε_uniq_pos hε_neumann_pos
  refine ⟨ε₀, hε₀_pos, fun b hb_bdd hb_osc hb_cd hb_deriv_bdd ↦ ?_⟩
  obtain ⟨μ_uniq, _, huniq_op⟩ :=
    huniq b hb_bdd fun β hβ ↦ (hb_osc β hβ).mono fun _ hx ↦ hx.trans (min_le_left _ _)
  have haCoeff := fun β hβ γ ↦ memLp_bTilde_deriv (k := k) (c := c) hb_bdd hb_cd hb_deriv_bdd β hβ γ
  let M_low : ℝ := ∑ β ∈ (multiIndicesLe N (2 * m)).attach,
    ∑ γ ∈ (MultiIndex.iicFinset (splitMultiIndex β.val j).2).attach,
      (((splitMultiIndex β.val j).2).choose γ.val : ℝ) *
        ‖(haCoeff β.val (mem_multiIndicesLe.1 β.property) γ.val).toLp _‖
  have hM_low : 0 ≤ M_low := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  let μ₀ : ℝ := max μ_uniq (max 1 (4 * (M_low + 1) * C_bes * C_res))
  refine ⟨μ₀, (le_max_left _ _).trans (le_max_right _ _), fun {μ} hμ v G hv_pde ↦ ?_⟩
  have hμ_uniq : μ_uniq ≤ μ := (le_max_left _ _).trans hμ
  have hμ1 : 1 ≤ μ := ((le_max_left _ _).trans (le_max_right _ _)).trans hμ
  have hμpos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ1
  let K : Lp ℂ r (vol N) →L[ℂ] Lp ℂ r (vol N) := ∑ β ∈ (multiIndicesLe N (2 * m)).attach,
    ∑ γ ∈ (MultiIndex.iicFinset (splitMultiIndex β.val j).2).attach,
      upgradeTermCLM hN hk hr1 hr_top hc hμpos b haCoeff β γ
  have hK_norm : ‖K‖ ≤ 1 / 2 := by
    have hinner_top : ∀ β : {β // β ∈ multiIndicesLe N (2 * m)},
        ∑ γ ∈ (MultiIndex.iicFinset (splitMultiIndex β.val j).2).attach,
          (if MultiIndex.degree β.val = 2 * m ∧ γ.val = (splitMultiIndex β.val j).2 then
            C_bes * C_res * ε₀ else 0) ≤ C_bes * C_res * ε₀ := fun β ↦ by
      by_cases hdeg : MultiIndex.degree β.val = 2 * m
      · rw [Finset.sum_eq_single ⟨(splitMultiIndex β.val j).2, MultiIndex.self_mem_iicFinset _⟩]
        · simp [hdeg]
        · intro γ _ hne; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne (Subtype.ext h.2))]
        · intro hmem; exact False.elim (hmem (Finset.mem_attach _ _))
      · simp only [hdeg, false_and, ↓reduceIte, Finset.sum_const_zero]; positivity
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun β _ ↦ (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun γ _ ↦ opNorm_upgradeTermCLM_le hN hk hr1 hr_top hc hC_res_pos
        hC_bes_pos hC_res hC_bes hε₀_pos hμ1 b hb_osc haCoeff β γ)).trans ?_)
    calc _ = ∑ β ∈ (multiIndicesLe N (2 * m)).attach,
            (∑ γ ∈ (MultiIndex.iicFinset (splitMultiIndex β.val j).2).attach,
              (if MultiIndex.degree β.val = 2 * m ∧ γ.val = (splitMultiIndex β.val j).2 then
                C_bes * C_res * ε₀ else 0)) + M_low * (C_bes * C_res / μ) := by
          dsimp only [M_low]; simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]; rfl
      _ ≤ ((multiIndicesLe N (2 * m)).card : ℝ) * (C_bes * C_res * ε₀) +
            M_low * (C_bes * C_res / μ) := by
          gcongr; exact (Finset.sum_le_sum fun β _ ↦ hinner_top β).trans_eq
            (by rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul])
      _ ≤ 1 / 4 + 1 / 4 := add_le_add
          (by
            have : ε₀ ≤ ε_neumann := min_le_right _ _
            have : ((multiIndicesLe N (2 * m)).card : ℝ) ≤ n_top := by
              dsimp only [n_top]; linarith
            calc ((multiIndicesLe N (2 * m)).card : ℝ) * (C_bes * C_res * ε₀)
                ≤ n_top * (C_bes * C_res * ε_neumann) := by gcongr
              _ = 1 / 4 := by
                dsimp only [ε_neumann]; field_simp [hn_top.ne', hC_bes_pos.ne', hC_res_pos.ne'])
          (by have : 4 * (M_low + 1) * C_bes * C_res ≤ μ :=
                ((le_max_right _ _).trans (le_max_right _ _)).trans hμ
              rw [mul_div_assoc', div_le_iff₀ hμpos]; nlinarith [mul_pos hC_bes_pos hC_res_pos])
      _ = 1 / 2 := by norm_num
  obtain ⟨S, hS_right, _⟩ := exists_twoSidedInv_one_add K (by linarith)
  let g₀ : Lp ℂ r (vol N) := ∑ δ ∈ (multiIndicesLe N j).attach,
    (-1 : ℂ) ^ MultiIndex.degree δ.val •
      besselLpCLM hN hr1 hr_top hμpos δ.val j (mem_multiIndicesLe.1 δ.property) (G δ.val)
  let g : Lp ℂ r (vol N) := S g₀
  have hg_eq : g + K g = g₀ := by
    simpa [g] using congrArg (fun T : Lp ℂ r (vol N) →L[ℂ] Lp ℂ r (vol N) ↦ T g₀) hS_right
  obtain ⟨w, hw_toLp, hw_deriv⟩ := exists_complexWkp_of_resLpCLM hN hk hr1 hr_top hc hμpos g
  let w_vol : Lp ℂ r (vol N) := castLpₗᵢ (𝕜 := ℂ) (vol_eq_restrict_top N).symm (ComplexWkp.toLp w)
  have hb_vol : ∀ β ∈ multiIndicesLe N (2 * m), MemLp (b β) ⊤ volume := fun β hβ ↦ by
    simpa only [volTop, TopSet, Opens.coe_top, Measure.restrict_univ] using
      hb_bdd β (mem_multiIndicesLe.1 hβ)
  have hw_pde : ∀ φ : 𝓓((⊤ : Opens (Euc N)), ℂ),
      ∫ x, (w_vol : Euc N → ℂ) x * (((-1 : ℂ) ^ m * ∑ β ∈ multiIndicesLe N (2 * m),
          b β x * coordMultiDeriv β (φ : Euc N → ℂ) x) + (μ : ℂ) ^ (2 * m) * φ x) =
        ∑ δ ∈ multiIndicesLe N j, ∫ x, (G δ : Euc N → ℂ) x * coordMultiDeriv δ (φ : Euc N → ℂ) x :=
    fun φ ↦ by
      let B_j : Euc N → ℂ := fun ξ ↦ (((μ ^ 2 + ‖ξ‖ ^ 2) ^ ((j : ℝ) / 2) : ℝ) : ℂ)
      let Sφ := φ.hasCompactSupport.toSchwartzMap φ.contDiff
      have htd_eq := congrArg (fun F : Lp ℂ r (vol N) ↦
        TemperedDistribution.fourierMultiplierCLM ℂ B_j (F : 𝓢'(Euc N, ℂ)) Sφ) hg_eq
      have hrhs : TemperedDistribution.fourierMultiplierCLM ℂ B_j ((g₀ : Lp ℂ r (vol N)) : 𝓢'(_,
        ℂ)) Sφ =
          ∑ δ ∈ multiIndicesLe N j, ∫ x, (G δ : Euc N → ℂ) x * coordMultiDeriv δ (φ : Euc N →
            ℂ) x := by
        dsimp only [g₀]
        rw [Lp.toTemperedDistribution_sum, map_sum, sum_apply,
          ← Finset.sum_attach (multiIndicesLe N j)]
        refine Finset.sum_congr rfl fun δ _ ↦ ?_
        rw [Lp.toTemperedDistribution_smul, map_smul, smul_apply, smul_eq_mul,
          bessel_pair_testFunction hN hr1 hr_top hμpos δ.val j (mem_multiIndicesLe.1 δ.property)
              (G δ.val) φ,
          ← mul_assoc, show (-1 : ℂ) ^ MultiIndex.degree δ.val *
              (-1 : ℂ) ^ MultiIndex.degree δ.val = 1
            by rw [← mul_pow]; norm_num, one_mul]
      have hlhs_g : TemperedDistribution.fourierMultiplierCLM ℂ B_j ((g : Lp ℂ r (vol N)) : 𝓢'(_,
        ℂ)) Sφ =
          ∫ x, (w_vol : _ → ℂ) x * (((-1 : ℂ) ^ m * ∑ β ∈ multiIndicesEq N (2 * m),
            c β * coordMultiDeriv β (φ : _ → ℂ) x) + (μ : ℂ) ^ (2 * m) * φ x) := by
        rw [const_resolvent_pair_testFunction hN hr1 hr_top hc hμpos g φ]
        exact integral_congr_ae (hw_toLp.symm.mono fun x hx ↦ by dsimp only; rw [coeFn_castLpₗᵢ,
          hx])
      have hlhs_K : TemperedDistribution.fourierMultiplierCLM ℂ B_j
          ((K g : Lp ℂ r (vol N)) : 𝓢'(_, ℂ)) Sφ = ∑ β ∈ multiIndicesLe N (2 * m), (-1 : ℂ) ^ m *
            ∫ x, (w_vol : _ → ℂ) x * (b β x - if MultiIndex.degree β = 2 * m then c β else 0) *
              coordMultiDeriv β (φ : _ → ℂ) x := by
        have hKg : K g = ∑ β ∈ (multiIndicesLe N (2 * m)).attach,
            ∑ γ ∈ (MultiIndex.iicFinset (splitMultiIndex β.val j).2).attach,
              upgradeTermCLM hN hk hr1 hr_top hc hμpos b haCoeff β γ g := by
                simp only [K, sum_apply]
        rw [hKg, Lp.toTemperedDistribution_sum, map_sum, sum_apply,
          ← Finset.sum_attach (multiIndicesLe N (2 * m))]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [eval_upgradePerturbation_beta hN hk hr1 hr_top hc hμpos b hb_cd haCoeff g w
          hw_deriv β φ]
        congr 1; exact integral_congr_ae (.of_forall fun x ↦ by simp only [w_vol, coeFn_castLpₗᵢ])
      rw [Lp.toTemperedDistribution_add, map_add, add_apply, hlhs_g, hlhs_K, hrhs] at htd_eq
      rw [← htd_eq]
      have hint_bTilde : ∀ β ∈ multiIndicesLe N (2 * m), Integrable (fun x ↦ (-1 : ℂ) ^ m *
          ((w_vol : _ → ℂ) x * (b β x - if MultiIndex.degree β = 2 * m then c β else 0) *
            coordMultiDeriv β (φ : _ → ℂ) x)) volume := fun β hβ ↦
        (integrable_lp_mul_memLp_top_mul_test w_vol ((hb_vol β hβ).sub (memLp_top_const _))
          (coordMultiDerivTest β φ)).const_mul _
      have hint_c := integrable_lp_mul_op_test (m := m) w_vol (multiIndicesEq N (2 * m))
        (fun β _ ↦ c β) (fun β _ ↦ memLp_top_const _) μ φ
      rw [show ∑ β ∈ multiIndicesLe N (2 * m), (-1 : ℂ) ^ m * ∫ x, (w_vol : _ → ℂ) x *
            (b β x - if MultiIndex.degree β = 2 * m then c β else 0) *
            coordMultiDeriv β (φ : _ → ℂ) x =
          ∫ x, ∑ β ∈ multiIndicesLe N (2 * m), (-1 : ℂ) ^ m * ((w_vol : _ → ℂ) x *
            (b β x - if MultiIndex.degree β = 2 * m then c β else 0) *
            coordMultiDeriv β (φ : _ → ℂ) x) by
        rw [integral_sum_finset _ _ hint_bTilde]
        exact Finset.sum_congr rfl fun β _ ↦ (integral_const_mul _ _).symm,
        ← integral_add hint_c (integrable_sum_finset _ _ hint_bTilde)]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      have hsplit_c : ∑ β ∈ multiIndicesEq N (2 * m), c β * coordMultiDeriv β (φ : _ → ℂ) x =
          ∑ β ∈ multiIndicesLe N (2 * m),
            (if MultiIndex.degree β = 2 * m then c β else 0) * coordMultiDeriv β (φ : _ → ℂ) x := by
        rw [← Finset.sum_subset (multiIndicesEq_subset_le N (2 * m)) fun β _ hne ↦ by
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne (mem_multiIndicesEq.2 h))]; simp]
        exact Finset.sum_congr rfl fun β hβ ↦ by
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (mem_multiIndicesEq.1 hβ))]
      have hcombine : ∑ β ∈ multiIndicesLe N (2 * m), (-1 : ℂ) ^ m * ((w_vol : _ → ℂ) x *
            (b β x - if MultiIndex.degree β = 2 * m then c β else 0) *
            coordMultiDeriv β (φ : _ → ℂ) x) = (w_vol : _ → ℂ) x * ((-1 : ℂ) ^ m *
          ∑ β ∈ multiIndicesLe N (2 * m), (b β x - if MultiIndex.degree β = 2 * m then c β else 0) *
            coordMultiDeriv β (φ : _ → ℂ) x) := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ by ring
      have hadd_b : ∑ β ∈ multiIndicesLe N (2 * m),
            (if MultiIndex.degree β = 2 * m then c β else 0) * coordMultiDeriv β (φ : _ → ℂ) x +
          ∑ β ∈ multiIndicesLe N (2 * m), (b β x - if MultiIndex.degree β = 2 * m then c β else 0) *
            coordMultiDeriv β (φ : _ → ℂ) x =
          ∑ β ∈ multiIndicesLe N (2 * m), b β x * coordMultiDeriv β (φ : _ → ℂ) x := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun β _ ↦ by ring
      dsimp only; rw [hsplit_c, hcombine, ← hadd_b]; ring
  have hdiff_zero : v - w_vol = 0 := huniq_op hμ_uniq (v - w_vol) fun φ ↦ by
    have hsub_ae : (fun x ↦ ((v - w_vol : Lp ℂ r (vol N)) : _ → ℂ) x * (((-1 : ℂ) ^ m *
        ∑ β ∈ multiIndicesLe N (2 * m), b β x * coordMultiDeriv β (φ : _ → ℂ) x) +
        (μ : ℂ) ^ (2 * m) * φ x)) =ᵐ[volume] fun x ↦ (v : _ → ℂ) x * (((-1 : ℂ) ^ m *
          ∑ β ∈ multiIndicesLe N (2 * m), b β x * coordMultiDeriv β (φ : _ → ℂ) x) +
          (μ : ℂ) ^ (2 * m) * φ x) - (w_vol : _ → ℂ) x * (((-1 : ℂ) ^ m *
          ∑ β ∈ multiIndicesLe N (2 * m), b β x * coordMultiDeriv β (φ : _ → ℂ) x) +
          (μ : ℂ) ^ (2 * m) * φ x) := by
      filter_upwards [Lp.coeFn_sub v w_vol] with x hx; rw [hx, Pi.sub_apply, sub_mul]
    rw [integral_congr_ae hsub_ae, integral_sub
        (integrable_lp_mul_op_test (m := m) v (multiIndicesLe N (2 * m)) b hb_vol μ φ)
        (integrable_lp_mul_op_test (m := m) w_vol (multiIndicesLe N (2 * m)) b hb_vol μ φ),
      hv_pde φ, hw_pde φ, sub_self]
  refine ⟨w, ?_⟩
  rw [sub_eq_zero.1 hdiff_zero]
  exact .of_forall fun x ↦ (coeFn_castLpₗᵢ (vol_eq_restrict_top N).symm (ComplexWkp.toLp w) x).symm

end DistributionalUpgrade

end HigherOrderElliptic
