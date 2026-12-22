module

public import PaperLib.Analysis.FractionalSobolev.HarmonicVariationalIFT

import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Topology.Sequences
import PaperLib.Analysis.FractionalSobolev.HarmonicMorseStability
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.Fourier.L2Multiplier.DilationLimit
import TauCeti.Analysis.Fourier.L2Multiplier.L1
import TauCeti.Analysis.Fourier.L2Multiplier.Operator
import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Norm Continuity of the Fractional Harmonic Birman–Schwinger Resolvent

This module establishes under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`)
operator-norm continuity of the fractional Birman–Schwinger resolvent
`s ↦ harmonicResolventLpQ E s q` (`((-Δ)^s + ‖x‖² + 1)^{-1} : L^{q'}(E) →L[ℝ] L^q(E)`) on `[s₀, 1]`
whenever `0 < s₀ ≤ 1` and `IsHarmonicSobolevSubcritical E s₀ q`.

## Main results

* `PaperLib.RealFracSobolev.continuousOn_harmonicResolventLpQ`:
  `ContinuousOn (fun s ↦ harmonicResolventLpQ E s q) (Icc s₀ 1)`.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer-Verlag, Berlin (1995),
  Ch. VI, §§2–3.
* K. Yosida, *Functional Analysis*, 6th ed., Springer-Verlag, Berlin (1980), Ch. IX, §11.
* Hichem Hajaiej, Linjie Song, *Comment on the Uniqueness of the Ground State Solutions of a
  Fractional NLS with a Harmonic Potential*, arXiv:2209.05389 (2022) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real Topology

open TauCeti.RealFracSobolev

namespace PaperLib.RealFracSobolev

section ResolventNormContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def harmonicMono {s' s : ℝ} (hs' : 0 < s') {hs : 0 < s} (hle : s' ≤ s)
    (u : HarmonicFracSobolev E hs) : HarmonicFracSobolev E hs' :=
  ⟨mono hle u.toFracSobolev, by rw [mono_toLp]; exact u.integrable_potential_sq⟩

@[simp]
private theorem harmonicMono_toFracSobolev {s' s : ℝ} (hs' : 0 < s') {hs : 0 < s} (hle : s' ≤ s)
    (u : HarmonicFracSobolev E hs) :
    (harmonicMono hs' hle u).toFracSobolev = mono hle u.toFracSobolev := rfl

private theorem norm_harmonicMono_le {s' s : ℝ} (hs' : 0 < s') {hs : 0 < s} (hle : s' ≤ s)
    (u : HarmonicFracSobolev E hs) :
    ‖harmonicMono hs' hle u‖ ≤ Real.sqrt 2 * ‖u‖ := by
  have hmono := norm_mono_le hs'.le hle u.toFracSobolev
  have hpot_nn : 0 ≤ ∫ x : E, harmonicPot E x * (u.toFracSobolev.toLp x) ^ 2 :=
    integral_nonneg fun x ↦ mul_nonneg (harmonicPot_nonneg x) (sq_nonneg _)
  have hsq_mono : ‖mono hle u.toFracSobolev‖ ^ 2 ≤ 2 * ‖u.toFracSobolev‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hmono 2
    rwa [mul_pow, Real.sq_sqrt zero_le_two] at h1
  have hsq : ‖harmonicMono hs' hle u‖ ^ 2 ≤ (Real.sqrt 2 * ‖u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    simp_rw [InhomogFracSobolev.norm_sq_eq_split, harmonicMono_toFracSobolev, mono_toLp]
    have hnsq := norm_sq_eq (mono hle u.toFracSobolev)
    rw [mono_toLp] at hnsq
    have hnsq_u := norm_sq_eq u.toFracSobolev
    linarith
  exact le_of_sq_le_sq hsq (by positivity)

private theorem harmonicToLpQCLM_harmonicMono [Nontrivial E] {s' s q : ℝ} (hs' : 0 < s')
    {hs : 0 < s} (hle : s' ≤ s) (hq2 : 2 ≤ q)
    (hsub' : ((Module.finrank ℝ E : ℝ) - 2 * s') * q < 2 * (Module.finrank ℝ E : ℝ))
    (hsub : ((Module.finrank ℝ E : ℝ) - 2 * s) * q < 2 * (Module.finrank ℝ E : ℝ))
    [Fact (1 ≤ ENNReal.ofReal q)] (u : HarmonicFracSobolev E hs) :
    harmonicToLpQCLM hs' hq2 hsub' (harmonicMono hs' hle u) =
      harmonicToLpQCLM hs hq2 hsub u := by
  refine Lp.ext ?_
  filter_upwards [harmonicToLpQCLM_ae hs' hq2 hsub' (harmonicMono hs' hle u),
    harmonicToLpQCLM_ae hs hq2 hsub u] with x h1 h2
  rw [h1, h2, harmonicMono_toFracSobolev, mono_toLp]

private theorem norm_harmonicResolventSolution_le [Nontrivial E] {s₀ s q : ℝ}
    (hs₀ : 0 < s₀) (hs : 0 < s) (hle : s₀ ≤ s)
    (hq₀ : IsHarmonicSobolevSubcritical E s₀ q) (hq : IsHarmonicSobolevSubcritical E s q)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (conjPowerExp q))]
    (g : Lp ℝ (ENNReal.ofReal (conjPowerExp q)) (volume : Measure E)) :
    let hlam := lt_trans (by norm_num : (-1 : ℝ) < 0) (harmonicFirstEigenvalue_pos hs)
    let u := (isCoercive_harmonicShiftedFormCLM (E := E) hs hlam).solutionOfFunctional
      (harmonicDualOfLpConj hs hq g)
    ‖u‖ ≤ Real.sqrt 2 * ‖harmonicToLpQCLM (E := E) hs₀ hq₀.1.le hq₀.2‖ * ‖g‖ := by
  intro hlam u
  set J₀ := harmonicToLpQCLM (E := E) hs₀ hq₀.1.le hq₀.2
  have hweak : harmonicShiftedFormCLM hs (-1) u u = harmonicDualOfLpConj hs hq g u :=
    (isCoercive_harmonicShiftedFormCLM (E := E) hs hlam).apply_solutionOfFunctional_eq _ u
  have hnorm_sq : ‖u‖ ^ 2 = harmonicShiftedFormCLM hs (-1) u u := by
    rw [harmonicShiftedFormCLM_self, norm_sq_eq_schrodingerEnergy_add_mass]; ring
  have hdual : harmonicDualOfLpConj hs hq g u =
      ∫ x : E, g x * (J₀ (harmonicMono hs₀ hle u)) x := by
    rw [harmonicDualOfLpConj_apply]
    refine integral_congr_ae ?_
    filter_upwards [harmonicToLpQCLM_ae hs₀ hq₀.1.le hq₀.2 (harmonicMono hs₀ hle u)] with x hx
    rw [hx, harmonicMono_toFracSobolev, mono_toLp]
  have hbd : |∫ x : E, g x * (J₀ (harmonicMono hs₀ hle u)) x| ≤
      ‖g‖ * ‖J₀ (harmonicMono hs₀ hle u)‖ :=
    (integral_lp_conj_pair_bound hq.1 g (J₀ (harmonicMono hs₀ hle u))).2
  have hle_norm : ‖u‖ ^ 2 ≤ (Real.sqrt 2 * ‖J₀‖ * ‖g‖) * ‖u‖ := by
    calc ‖u‖ ^ 2 = harmonicDualOfLpConj hs hq g u := hnorm_sq.trans hweak
      _ = ∫ x : E, g x * (J₀ (harmonicMono hs₀ hle u)) x := hdual
      _ ≤ |∫ x : E, g x * (J₀ (harmonicMono hs₀ hle u)) x| := le_abs_self _
      _ ≤ ‖g‖ * ‖J₀ (harmonicMono hs₀ hle u)‖ := hbd
      _ ≤ ‖g‖ * (‖J₀‖ * ‖harmonicMono hs₀ hle u‖) :=
          mul_le_mul_of_nonneg_left (J₀.le_opNorm _) (norm_nonneg g)
      _ ≤ ‖g‖ * (‖J₀‖ * (Real.sqrt 2 * ‖u‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (norm_harmonicMono_le hs₀ hle u) (norm_nonneg J₀))
            (norm_nonneg g)
      _ = (Real.sqrt 2 * ‖J₀‖ * ‖g‖) * ‖u‖ := by ring
  by_cases hu0 : ‖u‖ = 0
  · rw [hu0]; positivity
  · exact le_of_mul_le_mul_right (by simpa [sq] using hle_norm)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0))


private lemma ofReal_compLp_convolutionLp {k : E → ℝ} (hk : Integrable k volume)
    (f : Lp ℝ 2 (volume : Measure E)) :
    Complex.ofRealCLM.compLp
      (TauCeti.convolutionLp (F := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) k volume f) =
    TauCeti.convolutionLp (F := ℂ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) k volume
      (Complex.ofRealCLM.compLp f) := by
  have hf_re : MemLp f 2 volume := Lp.memLp f
  have hf_c : MemLp (fun x : E ↦ ((f x : ℝ) : ℂ)) 2 volume :=
    Complex.ofRealCLM.comp_memLp' hf_re
  have hre_eq : f = hf_re.toLp f := Lp.ext hf_re.coeFn_toLp.symm
  have him_eq : Complex.ofRealCLM.compLp f = hf_c.toLp (fun x : E ↦ ((f x : ℝ) : ℂ)) :=
    Lp.ext (EventuallyEq.trans (Complex.ofRealCLM.coeFn_compLp f) hf_c.coeFn_toLp.symm)
  refine Lp.ext ?_
  have hL := Complex.ofRealCLM.coeFn_compLp
    (TauCeti.convolutionLp (F := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) k volume f)
  have hL2 := TauCeti.convolutionLp_ae_eq_convolution (F := ℝ)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hk hf_re
  rw [← hre_eq] at hL2
  have hR := TauCeti.convolutionLp_ae_eq_convolution (F := ℂ)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hk hf_c
  rw [him_eq]
  filter_upwards [hL, hL2, hR] with x hx1 hx2 hx3
  rw [hx1, Complex.ofRealCLM_apply, hx2, hx3, convolution_lsmul_swap, convolution_lsmul_swap,
    ← integral_complex_ofReal]
  exact integral_congr_ae (.of_forall fun y ↦ by simp [Complex.real_smul])

private def gaussianRaw (a : ℝ) (x : E) : ℝ := Real.exp (-(a * ‖x‖ ^ 2))

private lemma integrable_gaussianRaw {a : ℝ} (ha : 0 < a) :
    Integrable (gaussianRaw (E := E) a) volume := by
  have hnorm : ∀ x : E,
      ‖SchwartzMap.gaussian (V := E) (b := (a : ℂ)) (by simpa using ha) x‖ =
        gaussianRaw a x := fun x ↦ by
    rw [SchwartzMap.gaussian_apply, Complex.norm_exp, gaussianRaw]
    congr 1; simp [← Complex.ofReal_pow]
  exact (SchwartzMap.gaussian (V := E) (b := (a : ℂ)) (by simpa using ha)).integrable.norm.congr
    (.of_forall hnorm)

private lemma integral_gaussianRaw_pos {a : ℝ} (ha : 0 < a) :
    0 < ∫ x : E, gaussianRaw (E := E) a x := by
  refine (integral_pos_iff_support_of_nonneg_ae (.of_forall fun x ↦ (Real.exp_pos _).le)
    (integrable_gaussianRaw ha)).mpr ?_
  have hsupp : Function.support (fun x : E ↦ Real.exp (-(a * ‖x‖ ^ 2))) = univ := by
    ext x; simp [(Real.exp_pos _).ne']
  change 0 < volume (Function.support (fun x : E ↦ Real.exp (-(a * ‖x‖ ^ 2))))
  rw [hsupp]
  exact Measure.measure_univ_pos.mpr (NeZero.ne (volume : Measure E))

private def gaussianKernel (a : ℝ) (x : E) : ℝ :=
  (∫ y : E, gaussianRaw (E := E) a y)⁻¹ * gaussianRaw a x

private lemma gaussianKernel_nonneg {a : ℝ} (ha : 0 < a) (x : E) :
    0 ≤ gaussianKernel (E := E) a x :=
  mul_nonneg (inv_nonneg.mpr (integral_gaussianRaw_pos ha).le) (Real.exp_pos _).le

private lemma integrable_gaussianKernel {a : ℝ} (ha : 0 < a) :
    Integrable (gaussianKernel (E := E) a) volume :=
  (integrable_gaussianRaw ha).const_mul _

private lemma integral_gaussianKernel {a : ℝ} (ha : 0 < a) :
    ∫ x : E, gaussianKernel (E := E) a x = 1 := by
  simp only [gaussianKernel, integral_const_mul]
  exact inv_mul_cancel₀ (integral_gaussianRaw_pos ha).ne'

private lemma integral_gaussianRaw_eq {a : ℝ} (ha : 0 < a) :
    ∫ x : E, gaussianRaw (E := E) a x = (π / a) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
  have hfn : (fun x : E ↦ (gaussianRaw (E := E) a x : ℂ)) =
      fun x : E ↦ Complex.exp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2) := by
    ext x; rw [gaussianRaw, Complex.ofReal_exp]; push_cast; ring_nf
  have h0 := fourier_gaussian_innerProductSpace (V := E) (b := (a : ℂ)) (by simpa using ha) 0
  rw [← hfn, Real.fourier_eq] at h0
  have hchar0 : (fun v : E ↦ Real.fourierChar (-⟪v, (0 : E)⟫_ℝ) • (gaussianRaw a v : ℂ)) =
      fun v : E ↦ (gaussianRaw a v : ℂ) := by
    ext v; simp
  rw [hchar0, integral_complex_ofReal] at h0
  simp only [norm_zero, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_div, Complex.exp_zero, mul_one] at h0
  have hrhs : (↑π / (a : ℂ)) ^ ((Module.finrank ℝ E : ℂ) / 2) =
      (((π / a) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div,
      show (↑(Module.finrank ℝ E) : ℂ) / 2 = (((Module.finrank ℝ E : ℝ) / 2 : ℝ) : ℂ) from by
        push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity)]
  exact Complex.ofReal_inj.mp (h0.trans hrhs)

private lemma fourier_gaussianKernel {a : ℝ} (ha : 0 < a) (ξ : E) :
    𝓕 (fun x : E ↦ (gaussianKernel (E := E) a x : ℂ)) ξ =
      (Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / a)) : ℂ) := by
  have hfn : (fun x : E ↦ (gaussianRaw (E := E) a x : ℂ)) =
      fun x : E ↦ Complex.exp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2) := by
    ext x; rw [gaussianRaw, Complex.ofReal_exp]; push_cast; ring_nf
  have hf_raw : 𝓕 (fun x : E ↦ (gaussianRaw (E := E) a x : ℂ)) ξ =
      (↑π / (a : ℂ)) ^ ((Module.finrank ℝ E : ℂ) / 2) *
        Complex.exp (-↑π ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (a : ℂ)) := by
    rw [hfn]
    exact fourier_gaussian_innerProductSpace (V := E) (b := (a : ℂ)) (by simpa using ha) ξ
  have hf0 : ((∫ x : E, gaussianRaw (E := E) a x : ℝ) : ℂ) =
      (↑π / (a : ℂ)) ^ ((Module.finrank ℝ E : ℂ) / 2) := by
    rw [integral_gaussianRaw_eq ha, ← Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]
    push_cast; rfl
  have hconst : (fun x : E ↦ (gaussianKernel (E := E) a x : ℂ)) =
      fun x : E ↦ (((∫ y : E, gaussianRaw (E := E) a y)⁻¹ : ℝ) : ℂ) *
        (gaussianRaw (E := E) a x : ℂ) := by
    ext x; simp [gaussianKernel]
  rw [hconst, Real.fourier_eq]
  have heq : (∫ x : E, Real.fourierChar (-⟪x, ξ⟫_ℝ) •
      ((((∫ y : E, gaussianRaw (E := E) a y)⁻¹ : ℝ) : ℂ) *
        (gaussianRaw (E := E) a x : ℂ))) =
      (((∫ y : E, gaussianRaw (E := E) a y)⁻¹ : ℝ) : ℂ) *
        𝓕 (fun x : E ↦ (gaussianRaw (E := E) a x : ℂ)) ξ := by
    rw [Real.fourier_eq, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]; ring
  rw [heq, hf_raw, ← hf0, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (integral_gaussianRaw_pos ha).ne', Complex.ofReal_one, one_mul,
    Complex.ofReal_exp]
  congr 1; push_cast; ring

private lemma integrable_norm_sq_mul_gaussianKernel {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : E ↦ ‖x‖ ^ 2 * gaussianKernel (E := E) a x) volume := by
  have hnorm : ∀ x : E,
      ‖(‖x‖ ^ 2 : ℝ) * SchwartzMap.gaussian (V := E) (b := (a : ℂ)) (by simpa using ha) x‖ =
        ‖x‖ ^ 2 * gaussianRaw (E := E) a x := fun x ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      SchwartzMap.gaussian_apply, Complex.norm_exp, gaussianRaw]
    congr 2; simp [← Complex.ofReal_pow]
  have hint : Integrable (fun x : E ↦ ‖x‖ ^ 2 * gaussianRaw (E := E) a x) volume :=
    ((SchwartzMap.gaussian (V := E) (b := (a : ℂ)) (by simpa using ha)).integrable_pow_mul
      volume 2).congr (.of_forall fun x ↦ by
        dsimp only
        rw [← hnorm x, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)])
  refine (hint.const_mul (∫ y : E, gaussianRaw (E := E) a y)⁻¹).congr (.of_forall fun x ↦ ?_)
  dsimp only [gaussianKernel]; ring

private lemma integral_norm_sq_mul_gaussianKernel_le {a : ℝ} (ha : 1 ≤ a) :
    ∫ x : E, ‖x‖ ^ 2 * gaussianKernel (E := E) a x ≤
      (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2 + 1) := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have ha2 : 0 < a / 2 := half_pos ha0
  have hint_half : Integrable (fun x : E ↦ (2 / a) * gaussianRaw (E := E) (a / 2) x) volume :=
    (integrable_gaussianRaw ha2).const_mul _
  have hpt : ∀ x : E, ‖x‖ ^ 2 * gaussianRaw (E := E) a x ≤
      (2 / a) * gaussianRaw (E := E) (a / 2) x := fun x ↦ by
    have ht : (a / 2) * ‖x‖ ^ 2 + 1 ≤ Real.exp ((a / 2) * ‖x‖ ^ 2) :=
      Real.add_one_le_exp _
    have hmul : (a / 2) * ‖x‖ ^ 2 * Real.exp (-((a / 2) * ‖x‖ ^ 2)) ≤ 1 := by
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
      linarith
    have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-((a / 2) * ‖x‖ ^ 2))).le
    rw [one_mul, mul_assoc, ← Real.exp_add] at hmul2
    have h1 : -((a / 2) * ‖x‖ ^ 2) + -((a / 2) * ‖x‖ ^ 2) = -(a * ‖x‖ ^ 2) := by ring
    rw [h1] at hmul2
    have h2 : (2 / a) * ((a / 2) * ‖x‖ ^ 2 * Real.exp (-(a * ‖x‖ ^ 2))) ≤
        (2 / a) * Real.exp (-((a / 2) * ‖x‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hmul2 (by positivity)
    rw [← mul_assoc, ← mul_assoc, show (2 / a) * (a / 2) = 1 by field_simp [ha0.ne'],
      one_mul] at h2
    exact h2
  have hint_raw : Integrable (fun x : E ↦ ‖x‖ ^ 2 * gaussianRaw (E := E) a x) volume := by
    refine ((integrable_norm_sq_mul_gaussianKernel ha0).const_mul
      (∫ y : E, gaussianRaw (E := E) a y)).congr (.of_forall fun x ↦ ?_)
    dsimp only [gaussianKernel]
    field_simp [(integral_gaussianRaw_pos ha0).ne']
  have hmono_int : ∫ x : E, ‖x‖ ^ 2 * gaussianRaw (E := E) a x ≤
      (2 / a) * ∫ x : E, gaussianRaw (E := E) (a / 2) x := by
    rw [← integral_const_mul]
    exact integral_mono hint_raw hint_half hpt
  have hker : ∫ x : E, ‖x‖ ^ 2 * gaussianKernel (E := E) a x ≤
      (∫ y : E, gaussianRaw (E := E) a y)⁻¹ *
        ((2 / a) * ∫ x : E, gaussianRaw (E := E) (a / 2) x) := by
    have hmul_eq : (fun x : E ↦ ‖x‖ ^ 2 * gaussianKernel (E := E) a x) =
        fun x : E ↦ (∫ y : E, gaussianRaw (E := E) a y)⁻¹ *
          (‖x‖ ^ 2 * gaussianRaw (E := E) a x) := by
      ext x; simp only [gaussianKernel]; ring
    rw [hmul_eq, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hmono_int (inv_nonneg.mpr (integral_gaussianRaw_pos ha0).le)
  refine hker.trans ?_
  rw [integral_gaussianRaw_eq ha0, integral_gaussianRaw_eq ha2]
  have hd : π / (a / 2) = 2 * (π / a) := by ring
  rw [hd, Real.mul_rpow (by positivity) (by positivity)]
  have hinv : ((π / a) ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ *
      ((2 / a) * (2 ^ ((Module.finrank ℝ E : ℝ) / 2) *
        (π / a) ^ ((Module.finrank ℝ E : ℝ) / 2))) =
      (2 / a) * 2 ^ ((Module.finrank ℝ E : ℝ) / 2) := by
    have hp_ne : (π / a) ^ ((Module.finrank ℝ E : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    field_simp [hp_ne]
  rw [hinv]
  have h2a : 2 / a ≤ 2 := div_le_self zero_le_two ha
  calc (2 / a) * 2 ^ ((Module.finrank ℝ E : ℝ) / 2)
      ≤ 2 * 2 ^ ((Module.finrank ℝ E : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right h2a (Real.rpow_nonneg zero_le_two _)
    _ = (2 : ℝ) ^ (1 : ℝ) * 2 ^ ((Module.finrank ℝ E : ℝ) / 2) := by rw [Real.rpow_one]
    _ = (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2 + 1) := by
        rw [← Real.rpow_add zero_lt_two, add_comm]

private lemma exists_gaussianMollify_bound {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (v : HarmonicFracSobolev E hs) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ (a : ℝ), 1 ≤ a → ∃ φ : HarmonicFracSobolev E zero_lt_one,
        φ.toFracSobolev.toLp =
          TauCeti.convolutionLp (F := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
            (gaussianKernel a) volume v.toFracSobolev.toLp ∧
        ‖harmonicMono hs hs₁ φ‖ ≤ C) ∧
      Tendsto (fun n : ℕ ↦
        TauCeti.convolutionLp (F := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
          (gaussianKernel ((n : ℝ) + 1)) volume v.toFracSobolev.toLp)
        atTop (𝓝 v.toFracSobolev.toLp) := by
  let d2 : ℝ := (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2 + 1)
  let M_pot : ℝ := 2 * (∫ x : E, harmonicPot E x * (v.toFracSobolev.toLp x) ^ 2) +
    2 * d2 * ‖v.toFracSobolev.toLp‖ ^ 2
  have hM_pot_nn : 0 ≤ M_pot := by
    have h1 : 0 ≤ ∫ x : E, harmonicPot E x * (v.toFracSobolev.toLp x) ^ 2 :=
      integral_nonneg fun x ↦ mul_nonneg (harmonicPot_nonneg x) (sq_nonneg _)
    positivity
  let C : ℝ := Real.sqrt (v.toFracSobolev.fracSeminormSq + M_pot + ‖v.toFracSobolev.toLp‖ ^ 2)
  refine ⟨C, Real.sqrt_nonneg _, fun a ha ↦ ?_, ?_⟩
  · have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
    let k := gaussianKernel (E := E) a
    have hk_int : Integrable k volume := integrable_gaussianKernel ha0
    have hk_nn : ∀ x : E, 0 ≤ k x := gaussianKernel_nonneg ha0
    have hk_one : ∫ x : E, k x = 1 := integral_gaussianKernel ha0
    let f : Lp ℝ 2 (volume : Measure E) :=
      TauCeti.convolutionLp (F := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) k volume
        v.toFracSobolev.toLp
    have hf_four : (𝓕 (Complex.ofRealCLM.compLp f) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
        fun ξ : E ↦ (Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / a)) : ℂ) * v.toFracSobolev.fourierLp ξ := by
      have h1 := ofReal_compLp_convolutionLp hk_int v.toFracSobolev.toLp
      have h2 := TauCeti.coeFn_fourier_convolutionLp hk_int
        (Complex.ofRealCLM.compLp v.toFracSobolev.toLp)
      filter_upwards [h2] with ξ hξ
      rw [h1, hξ, smul_eq_mul, fourier_gaussianKernel ha0 ξ, fourierLp_def]
    have hmem_sob1 : TemperedDistribution.MemSobolev 1 2
        (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp f)) := by
      rw [memSobolev_iff_memLp_rpow_smul_fourier zero_le_one f]
      have hmeas : AEStronglyMeasurable (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ (1 : ℝ) : ℝ) •
          (𝓕 (Complex.ofRealCLM.compLp f) : Lp ℂ 2 (volume : Measure E)) ξ) volume :=
        ((continuous_const.mul continuous_norm).rpow_const
          (fun _ ↦ Or.inr zero_le_one)).aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
      refine ((Lp.memLp v.toFracSobolev.fourierLp).norm.const_mul (2 * Real.sqrt a)).mono hmeas ?_
      filter_upwards [hf_four] with ξ hξ
      rw [hξ, Real.rpow_one]
      have hu : 2 * π * ‖ξ‖ * Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / a)) ≤ 2 * Real.sqrt a := by
        let u : ℝ := (π / Real.sqrt a) * ‖ξ‖
        have hsqa : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha0.le
        have hexp_le : 2 * u ≤ Real.exp (u ^ 2) := by
          have h1 := Real.add_one_le_exp (u ^ 2)
          have h2 : 0 ≤ (u - 1) ^ 2 := sq_nonneg _
          linarith
        have hu_exp : 2 * u * Real.exp (-(u ^ 2)) ≤ 1 := by
          rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
          exact hexp_le
        have hprod := mul_le_mul_of_nonneg_left hu_exp (Real.sqrt_nonneg a)
        rw [mul_one] at hprod
        have husq : u ^ 2 = π ^ 2 * ‖ξ‖ ^ 2 / a := by
          dsimp only [u]; rw [mul_pow, div_pow, hsqa]; ring
        have h2u : Real.sqrt a * (2 * u) = 2 * π * ‖ξ‖ := by
          dsimp only [u]; field_simp [(Real.sqrt_pos.mpr ha0).ne']
        have hle1 : 2 * π * ‖ξ‖ * Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / a)) ≤ Real.sqrt a := by
          rw [← husq, ← h2u, mul_assoc]; exact hprod
        linarith [Real.sqrt_nonneg a]
      have hLHS : ‖((2 * π * ‖ξ‖ : ℝ)) •
          ((Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / a)) : ℂ) * v.toFracSobolev.fourierLp ξ)‖ =
          (2 * π * ‖ξ‖ * Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / a))) *
            ‖v.toFracSobolev.fourierLp ξ‖ := by
        simp only [norm_smul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
          Real.norm_of_nonneg Real.pi_pos.le, norm_norm,
          Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
      have hRHS : ‖2 * Real.sqrt a * ‖v.toFracSobolev.fourierLp ξ‖‖ =
          2 * Real.sqrt a * ‖v.toFracSobolev.fourierLp ξ‖ :=
        Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))
      rw [hLHS, hRHS]
      exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
    let w₁ : RealFracSobolev E 1 := ⟨f, hmem_sob1⟩
    have hfl_ae : (f : E → ℝ) =ᵐ[volume]
        convolution k (v.toFracSobolev.toLp : E → ℝ) (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
      have hre : v.toFracSobolev.toLp = (Lp.memLp v.toFracSobolev.toLp).toLp v.toFracSobolev.toLp :=
        Lp.ext (Lp.memLp v.toFracSobolev.toLp).coeFn_toLp.symm
      simpa only [← hre] using TauCeti.convolutionLp_ae_eq_convolution (F := ℝ)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hk_int (Lp.memLp v.toFracSobolev.toLp)
    let h₁ : E → ℝ := fun z ↦ harmonicPot E z * (v.toFracSobolev.toLp z) ^ 2
    let h₂ : E → ℝ := fun z ↦ (v.toFracSobolev.toLp z) ^ 2
    let k₂ : E → ℝ := fun y ↦ ‖y‖ ^ 2 * k y
    have hh₁_int : Integrable h₁ volume := v.integrable_potential_sq
    have hh₂_int : Integrable h₂ volume := (Lp.memLp v.toFracSobolev.toLp).integrable_sq
    have hk₂_int : Integrable k₂ volume := integrable_norm_sq_mul_gaussianKernel ha0
    have hc1_int : Integrable (convolution k h₁ (ContinuousLinearMap.lsmul ℝ ℝ) volume) volume :=
      hk_int.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hh₁_int
    have hc2_int : Integrable (convolution k₂ h₂ (ContinuousLinearMap.lsmul ℝ ℝ) volume) volume :=
      hk₂_int.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hh₂_int
    have hae_ex : ∀ᵐ x : E ∂volume,
        ConvolutionExistsAt k h₂ x (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
      hk_int.ae_convolution_exists (ContinuousLinearMap.lsmul ℝ ℝ) hh₂_int
    have hpot_bd_ae : ∀ᵐ x : E ∂volume,
        harmonicPot E x * (f x) ^ 2 ≤
          2 * convolution k h₁ (ContinuousLinearMap.lsmul ℝ ℝ) volume x +
            2 * convolution k₂ h₂ (ContinuousLinearMap.lsmul ℝ ℝ) volume x := by
      have hc1_ex := hk_int.ae_convolution_exists (ContinuousLinearMap.lsmul ℝ ℝ) hh₁_int
      have hc2_ex := hk₂_int.ae_convolution_exists (ContinuousLinearMap.lsmul ℝ ℝ) hh₂_int
      filter_upwards [hfl_ae, hae_ex, hc1_ex, hc2_ex] with x hfx hex_sq hex1 hex2
      rw [hfx, convolution_def]
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      have hex_sq' : Integrable (fun y ↦ k y * (v.toFracSobolev.toLp (x - y)) ^ 2) volume :=
        hex_sq.congr (.of_forall fun y ↦ by simp [h₂])
      have hex_lin : Integrable (fun y ↦ k y * v.toFracSobolev.toLp (x - y)) volume := by
        refine (hk_int.add hex_sq').mono'
          ((hk_int.aestronglyMeasurable).mul
            ((Lp.aestronglyMeasurable v.toFracSobolev.toLp).comp_quasiMeasurePreserving
              (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving))
          (.of_forall fun y ↦ ?_)
        simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk_nn y)]
        have hsq_le : |v.toFracSobolev.toLp (x - y)| ≤ 1 + (v.toFracSobolev.toLp (x - y)) ^ 2 := by
          nlinarith [sq_nonneg (|v.toFracSobolev.toLp (x - y)| - 1),
            sq_abs (v.toFracSobolev.toLp (x - y))]
        exact (mul_le_mul_of_nonneg_left hsq_le (hk_nn y)).trans_eq (by ring)
      set t := ∫ y : E, k y * v.toFracSobolev.toLp (x - y)
      have hcs : t ^ 2 ≤ ∫ y : E, k y * (v.toFracSobolev.toLp (x - y)) ^ 2 := by
        have hnn_int : 0 ≤ ∫ y : E, k y * (v.toFracSobolev.toLp (x - y) - t) ^ 2 :=
          integral_nonneg fun y ↦ mul_nonneg (hk_nn y) (sq_nonneg _)
        have hsub_int : Integrable (fun y ↦ k y * (v.toFracSobolev.toLp (x - y)) ^ 2 -
            2 * t * (k y * v.toFracSobolev.toLp (x - y))) volume :=
          hex_sq'.sub (hex_lin.const_mul (2 * t))
        have hexp : (∫ y : E, k y * (v.toFracSobolev.toLp (x - y) - t) ^ 2) =
            (∫ y : E, k y * (v.toFracSobolev.toLp (x - y)) ^ 2) - 2 * t * t + t ^ 2 * 1 := by
          have hadd_eq : (fun y ↦ k y * (v.toFracSobolev.toLp (x - y) - t) ^ 2) =
              fun y ↦ (k y * (v.toFracSobolev.toLp (x - y)) ^ 2 -
                2 * t * (k y * v.toFracSobolev.toLp (x - y))) + t ^ 2 * k y := by
            ext y; ring
          rw [hadd_eq, integral_add hsub_int (hk_int.const_mul (t ^ 2)),
            integral_sub hex_sq' (hex_lin.const_mul (2 * t)),
            integral_const_mul, integral_const_mul, hk_one]
        linarith
      have hconv1_def : convolution k h₁ (ContinuousLinearMap.lsmul ℝ ℝ) volume x =
          ∫ y : E, k y * h₁ (x - y) := by
        rw [convolution_def]; simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      have hconv2_def : convolution k₂ h₂ (ContinuousLinearMap.lsmul ℝ ℝ) volume x =
          ∫ y : E, k₂ y * h₂ (x - y) := by
        rw [convolution_def]; simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      have hex1' : Integrable (fun y ↦ k y * h₁ (x - y)) volume :=
        hex1.congr (.of_forall fun y ↦ by simp)
      have hex2' : Integrable (fun y ↦ k₂ y * h₂ (x - y)) volume :=
        hex2.congr (.of_forall fun y ↦ by simp)
      rw [hconv1_def, hconv2_def, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hex1'.const_mul 2) (hex2'.const_mul 2)]
      have hmul_pot := mul_le_mul_of_nonneg_left hcs (harmonicPot_nonneg x)
      rw [← integral_const_mul] at hmul_pot
      refine hmul_pot.trans (integral_mono (hex_sq'.const_mul _) ((hex1'.const_mul 2).add
        (hex2'.const_mul 2)) fun y ↦ ?_)
      have hnorm_sq : ‖x‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
        have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
          simpa only [sub_add_cancel] using norm_add_le (x - y) y
        nlinarith [norm_nonneg x, norm_nonneg (x - y), norm_nonneg y,
          sq_nonneg (‖x - y‖ - ‖y‖)]
      dsimp only [h₁, h₂, k₂]
      rw [harmonicPot_apply, harmonicPot_apply]
      have hnn_ky : 0 ≤ k y * (v.toFracSobolev.toLp (x - y)) ^ 2 :=
        mul_nonneg (hk_nn y) (sq_nonneg _)
      have hle := mul_le_mul_of_nonneg_right hnorm_sq hnn_ky
      nlinarith
    have hpot_int : Integrable (fun x : E ↦ harmonicPot E x * (w₁.toLp x) ^ 2) volume := by
      refine ((hc1_int.const_mul 2).add (hc2_int.const_mul 2)).mono'
        (aestronglyMeasurable_harmonicPot.mul ((Lp.aestronglyMeasurable f).pow 2)) ?_
      filter_upwards [hpot_bd_ae] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (harmonicPot_nonneg x) (sq_nonneg _))]
      exact hx
    let φ : HarmonicFracSobolev E zero_lt_one := ⟨w₁, hpot_int⟩
    refine ⟨φ, by dsimp only [φ, w₁, f, k], ?_⟩
    have hpot_bound : ∫ x : E, harmonicPot E x * (w₁.toLp x) ^ 2 ≤ M_pot := by
      have hc1_2 : Integrable
          (fun x ↦ 2 * convolution k h₁ (ContinuousLinearMap.lsmul ℝ ℝ) volume x) volume :=
        hc1_int.const_mul 2
      have hc2_2 : Integrable
          (fun x ↦ 2 * convolution k₂ h₂ (ContinuousLinearMap.lsmul ℝ ℝ) volume x) volume :=
        hc2_int.const_mul 2
      have h1 : ∫ x : E, harmonicPot E x * (w₁.toLp x) ^ 2 ≤
          ∫ x : E, (2 * convolution k h₁ (ContinuousLinearMap.lsmul ℝ ℝ) volume x +
            2 * convolution k₂ h₂ (ContinuousLinearMap.lsmul ℝ ℝ) volume x) :=
        integral_mono_ae hpot_int (hc1_2.add hc2_2) hpot_bd_ae
      rw [integral_add hc1_2 hc2_2, integral_const_mul, integral_const_mul,
        integral_convolution _ hk_int hh₁_int, integral_convolution _ hk₂_int hh₂_int,
        ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.lsmul_apply,
        smul_eq_mul, smul_eq_mul, hk_one, one_mul] at h1
      have hk2_bd := integral_norm_sq_mul_gaussianKernel_le (E := E) ha
      have hh2_eq : ∫ x : E, h₂ x = ‖v.toFracSobolev.toLp‖ ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp [h₂, Real.norm_eq_abs, sq_abs]
      have hh2_nn : 0 ≤ ∫ x : E, h₂ x := integral_nonneg fun x ↦ sq_nonneg _
      dsimp only [h₁, k₂, k] at h1
      rw [hh2_eq] at h1
      refine h1.trans ?_
      dsimp only [M_pot, d2]
      nlinarith
    have hL2_bound : ‖f‖ ≤ ‖v.toFracSobolev.toLp‖ := by
      have hnorm_op := TauCeti.norm_convolutionLp_le (F := ℝ) (E := E) (μ := volume)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) k
      have hk_norm : ∫ y : E, ‖k y‖ = 1 := by
        simpa only [Real.norm_of_nonneg (hk_nn _)] using hk_one
      rw [hk_norm] at hnorm_op
      calc ‖f‖ ≤ ‖TauCeti.convolutionLp (F := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) k volume‖ *
            ‖v.toFracSobolev.toLp‖ :=
          (TauCeti.convolutionLp (F := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) k volume).le_opNorm _
        _ ≤ 1 * ‖v.toFracSobolev.toLp‖ := mul_le_mul_of_nonneg_right hnorm_op (norm_nonneg _)
        _ = ‖v.toFracSobolev.toLp‖ := one_mul _
    have hkin_bound : (harmonicMono hs hs₁ φ).toFracSobolev.fracSeminormSq ≤
        v.toFracSobolev.fracSeminormSq := by
      rw [harmonicMono_toFracSobolev, fracSeminormSq_eq_integral hs.le,
        fracSeminormSq_eq_integral hs.le]
      have hfour_mono : (mono hs₁ w₁).fourierLp = w₁.fourierLp := by
        rw [fourierLp_def, fourierLp_def, mono_toLp]
      have hint_lhs : Integrable (fun ξ : E ↦
          (2 * π * ‖ξ‖) ^ (2 * s) * ‖w₁.fourierLp ξ‖ ^ 2) volume := by
        refine ((Lp.memLp (mono hs₁ w₁).weightedFourier).integrable_norm_rpow two_ne_zero
          ENNReal.ofNat_ne_top).congr ?_
        filter_upwards [weightedFourier_ae hs.le (mono hs₁ w₁)] with ξ hξ
        have hnn : 0 ≤ 2 * π * ‖ξ‖ := by positivity
        rw [hξ, ENNReal.toReal_ofNat, Real.rpow_two, norm_smul,
          Real.norm_of_nonneg (Real.rpow_nonneg hnn _), mul_pow, ← Real.rpow_natCast,
          ← Real.rpow_mul hnn, Nat.cast_ofNat, mul_comm s 2, hfour_mono]
      have hint_rhs : Integrable (fun ξ : E ↦
          (2 * π * ‖ξ‖) ^ (2 * s) * ‖v.toFracSobolev.fourierLp ξ‖ ^ 2) volume := by
        refine ((Lp.memLp v.toFracSobolev.weightedFourier).integrable_norm_rpow two_ne_zero
          ENNReal.ofNat_ne_top).congr ?_
        filter_upwards [weightedFourier_ae hs.le v.toFracSobolev] with ξ hξ
        have hnn : 0 ≤ 2 * π * ‖ξ‖ := by positivity
        rw [hξ, ENNReal.toReal_ofNat, Real.rpow_two, norm_smul,
          Real.norm_of_nonneg (Real.rpow_nonneg hnn _), mul_pow, ← Real.rpow_natCast,
          ← Real.rpow_mul hnn, Nat.cast_ofNat, mul_comm s 2]
      rw [hfour_mono]
      refine integral_mono_ae hint_lhs hint_rhs ?_
      filter_upwards [hf_four] with ξ hξ
      have hξ' : w₁.fourierLp ξ =
          (Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / a)) : ℂ) * v.toFracSobolev.fourierLp ξ := by
        rw [fourierLp_def]; exact hξ
      rw [hξ', norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
      have hexp_le : Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / a)) ^ 2 ≤ 1 := by
        have h1 : Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / a)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        exact pow_le_one₀ (Real.exp_pos _).le h1
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hexp_le)
        (Real.rpow_nonneg (by positivity) _)
    have hnorm_sq : ‖harmonicMono hs hs₁ φ‖ ^ 2 ≤ C ^ 2 := by
      rw [InhomogFracSobolev.norm_sq_eq_split, Real.sq_sqrt (by
        have := fracSeminormSq_nonneg v.toFracSobolev
        positivity)]
      have hL2_sq : ‖(harmonicMono hs hs₁ φ).toFracSobolev.toLp‖ ^ 2 ≤
          ‖v.toFracSobolev.toLp‖ ^ 2 := by
        rw [harmonicMono_toFracSobolev, mono_toLp]
        exact pow_le_pow_left₀ (norm_nonneg _) hL2_bound 2
      have hpot_eq : ∫ x : E, harmonicPot E x * ((harmonicMono hs hs₁ φ).toFracSobolev.toLp x) ^ 2 ≤
          M_pot := by
        simpa only [harmonicMono_toFracSobolev, mono_toLp] using hpot_bound
      linarith
    exact le_of_sq_le_sq hnorm_sq (Real.sqrt_nonneg _)
  · let g_seq : ℕ → Lp ℂ 2 (volume : Measure E) := fun n ↦
      𝓕 (Complex.ofRealCLM.compLp
        (TauCeti.convolutionLp (F := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
          (gaussianKernel ((n : ℝ) + 1)) volume v.toFracSobolev.toLp))
    have hfour_seq : ∀ n : ℕ, (g_seq n : E → ℂ) =ᵐ[volume] fun ξ : E ↦
        (Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / ((n : ℝ) + 1))) : ℂ) * v.toFracSobolev.fourierLp ξ :=
      fun n ↦ by
        have hn : 0 < (n : ℝ) + 1 := by positivity
        have h1 := ofReal_compLp_convolutionLp (integrable_gaussianKernel hn) v.toFracSobolev.toLp
        have h2 := TauCeti.coeFn_fourier_convolutionLp (integrable_gaussianKernel hn)
          (Complex.ofRealCLM.compLp v.toFracSobolev.toLp)
        filter_upwards [h2] with ξ hξ
        dsimp only [g_seq]
        rw [h1, hξ, smul_eq_mul, fourier_gaussianKernel hn ξ, fourierLp_def]
    have hnorm_sq_lim : Tendsto (fun n : ℕ ↦
        ‖TauCeti.convolutionLp (F := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
          (gaussianKernel ((n : ℝ) + 1)) volume v.toFracSobolev.toLp -
          v.toFracSobolev.toLp‖ ^ 2) atTop (𝓝 0) := by
      have heq_norm : ∀ n : ℕ,
          ‖TauCeti.convolutionLp (F := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
            (gaussianKernel ((n : ℝ) + 1)) volume v.toFracSobolev.toLp -
            v.toFracSobolev.toLp‖ ^ 2 =
            ∫ ξ : E, ‖(Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / ((n : ℝ) + 1))) - 1 : ℝ)‖ ^ 2 *
              ‖v.toFracSobolev.fourierLp ξ‖ ^ 2 := fun n ↦ by
        have hofReal_iso : ∀ u : Lp ℝ 2 (volume : Measure E),
            ‖Complex.ofRealCLM.compLp u‖ ^ 2 = ‖u‖ ^ 2 := fun u ↦ by
          rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
          refine integral_congr_ae ?_
          filter_upwards [Complex.ofRealCLM.coeFn_compLp u] with x hx
          rw [hx, Complex.ofRealCLM_apply, Complex.norm_real]
        have h1 : ‖TauCeti.convolutionLp (F := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
            (gaussianKernel ((n : ℝ) + 1)) volume v.toFracSobolev.toLp -
            v.toFracSobolev.toLp‖ ^ 2 =
            ‖g_seq n - v.toFracSobolev.fourierLp‖ ^ 2 := by
          rw [← hofReal_iso]
          change ‖(Complex.ofRealCLM.compLpL 2 (volume : Measure E))
            (TauCeti.convolutionLp (F := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
              (gaussianKernel ((n : ℝ) + 1)) volume v.toFracSobolev.toLp -
              v.toFracSobolev.toLp)‖ ^ 2 = _
          rw [map_sub, ← (Lp.fourierTransformₗᵢ E ℂ).norm_map, map_sub, fourierLp_def]
          rfl
        rw [h1, ← Lp.integral_norm_sq_eq_norm_sq]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (g_seq n) v.toFracSobolev.fourierLp, hfour_seq n]
          with ξ hsub hξ
        rw [hsub, Pi.sub_apply, hξ, ← sub_one_mul, norm_mul, mul_pow,
          show ((Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / ((n : ℝ) + 1))) : ℝ) : ℂ) - 1 =
            ((Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / ((n : ℝ) + 1))) - 1 : ℝ) : ℂ) from by push_cast; rfl,
          Complex.norm_real]
      simp_rw [heq_norm]
      have hbound_int : Integrable (fun ξ : E ↦ 4 * ‖v.toFracSobolev.fourierLp ξ‖ ^ 2) volume :=
        ((Lp.memLp v.toFracSobolev.fourierLp).integrable_norm_rpow two_ne_zero
          ENNReal.ofNat_ne_top).const_mul 4 |>.congr (.of_forall fun ξ ↦ by
            simp [ENNReal.toReal_ofNat])
      have hdom := tendsto_integral_of_dominated_convergence
        (F := fun (n : ℕ) (ξ : E) ↦
          ‖(Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / ((n : ℝ) + 1))) - 1 : ℝ)‖ ^ 2 *
            ‖v.toFracSobolev.fourierLp ξ‖ ^ 2)
        (f := fun _ ↦ (0 : ℝ))
        (fun ξ ↦ 4 * ‖v.toFracSobolev.fourierLp ξ‖ ^ 2)
        (fun n ↦ ?_) hbound_int (fun n ↦ .of_forall fun ξ ↦ ?_) (.of_forall fun ξ ↦ ?_)
      · simpa only [integral_zero] using hdom
      · exact (((Real.continuous_exp.comp
            (((continuous_const.mul (continuous_norm.pow 2)).div_const _).neg)).sub
          continuous_const).norm.pow 2 |>.aestronglyMeasurable).mul
          ((Lp.aestronglyMeasurable _).norm.pow 2)
      · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        have h1 : |Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / ((n : ℝ) + 1))) - 1| ≤ 2 := by
          have ha : Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / ((n : ℝ) + 1))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
          have hb : 0 < Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / ((n : ℝ) + 1))) := Real.exp_pos _
          rw [abs_le]; constructor <;> linarith
        have hsq1 : ‖Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / ((n : ℝ) + 1))) - 1‖ ^ 2 ≤ 4 := by
          rw [Real.norm_eq_abs]
          nlinarith [abs_nonneg (Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / ((n : ℝ) + 1))) - 1)]
        exact mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _)
      · have harg : Tendsto (fun n : ℕ ↦ -(π ^ 2 * ‖ξ‖ ^ 2 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
          simpa using ((tendsto_const_nhds (x := π ^ 2 * ‖ξ‖ ^ 2)).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).neg
        have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / ((n : ℝ) + 1))))
            atTop (𝓝 1) := by
          simpa only [Function.comp_def, Real.exp_zero] using
            (Real.continuous_exp.tendsto 0).comp harg
        have hsub_lim : Tendsto (fun n : ℕ ↦
            ‖Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / ((n : ℝ) + 1))) - 1‖ ^ 2 *
              ‖v.toFracSobolev.fourierLp ξ‖ ^ 2) atTop (𝓝 (‖(1 : ℝ) - 1‖ ^ 2 *
                ‖v.toFracSobolev.fourierLp ξ‖ ^ 2)) :=
          ((hexp_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))).norm.pow 2).mul_const _
        simpa using hsub_lim
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (‖TauCeti.convolutionLp (F := ℝ)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (gaussianKernel ((n : ℝ) + 1)) volume
          v.toFracSobolev.toLp - v.toFracSobolev.toLp‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hnorm_sq_lim
    rw [Real.sqrt_zero] at hsqrt
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (hsqrt.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _))

private lemma eq_zero_of_inner_harmonicMono_eq_zero {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (v : HarmonicFracSobolev E hs)
    (hinner : ∀ φ : HarmonicFracSobolev E zero_lt_one, ⟪v, harmonicMono hs hs₁ φ⟫_ℝ = 0) :
    v = 0 := by
  obtain ⟨C, _, hmol, hlim⟩ := exists_gaussianMollify_bound hs hs₁ v
  have hdata : ∀ n : ℕ, ∃ φ : HarmonicFracSobolev E zero_lt_one,
      φ.toFracSobolev.toLp =
        TauCeti.convolutionLp (F := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
          (gaussianKernel ((n : ℝ) + 1)) volume v.toFracSobolev.toLp ∧
      ‖harmonicMono hs hs₁ φ‖ ≤ C :=
    fun n ↦ hmol ((n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  choose φ hφ_lp hφ_bd using hdata
  obtain ⟨u₀, ψ, hψ, hw⟩ := InhomogFracSobolev.exists_weak_tendsto_subseq
    (u := fun n ↦ harmonicMono hs hs₁ (φ n)) ⟨C, hφ_bd⟩
  have hL2_weak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 2 (volume : Measure E))
      (harmonicMono hs hs₁ (φ (ψ k))).toFracSobolev.toLp) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ 2 (volume : Measure E)) u₀.toFracSobolev.toLp)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hw ⊢
    intro f
    simpa only [ContinuousLinearMap.comp_apply, InhomogFracSobolev.toL2CLM_apply] using
      hw (f.comp (InhomogFracSobolev.toL2CLM hs aestronglyMeasurable_harmonicPot
        harmonicPot_nonneg))
  have hL2_strong : Tendsto (fun k ↦ (harmonicMono hs hs₁ (φ (ψ k))).toFracSobolev.toLp) atTop
      (𝓝 v.toFracSobolev.toLp) := by
    refine (hlim.comp hψ.tendsto_atTop).congr fun k ↦ ?_
    dsimp only [Function.comp_apply]
    rw [harmonicMono_toFracSobolev, mono_toLp, hφ_lp (ψ k)]
  have hu₀_eq_v : u₀ = v := by
    apply InhomogFracSobolev.toFracSobolev_injective
    apply toLp_injective
    have hL2_weak2 : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 2 (volume : Measure E))
        (harmonicMono hs hs₁ (φ (ψ k))).toFracSobolev.toLp) atTop
        (𝓝 (toWeakSpace ℝ (Lp ℝ 2 (volume : Measure E)) v.toFracSobolev.toLp)) :=
      ((toWeakSpaceCLM ℝ (Lp ℝ 2 (volume : Measure E))).continuous.tendsto
        v.toFracSobolev.toLp).comp hL2_strong
    have hweq : toWeakSpace ℝ (Lp ℝ 2 (volume : Measure E)) u₀.toFracSobolev.toLp =
        toWeakSpace ℝ (Lp ℝ 2 (volume : Measure E)) v.toFracSobolev.toLp :=
      tendsto_nhds_unique hL2_weak hL2_weak2
    exact (toWeakSpace ℝ (Lp ℝ 2 (volume : Measure E))).injective hweq
  rw [hu₀_eq_v, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hw
  have hv_norm_sq : ⟪v, v⟫_ℝ = 0 := by
    have hlim0 := hw (innerSL ℝ v)
    rw [innerSL_apply_apply] at hlim0
    have hzero : ∀ k : ℕ, innerSL ℝ v (harmonicMono hs hs₁ (φ (ψ k))) = 0 := fun k ↦ by
      rw [innerSL_apply_apply]; exact hinner (φ (ψ k))
    exact tendsto_nhds_unique hlim0 (tendsto_const_nhds.congr fun k ↦ (hzero k).symm)
  exact inner_self_eq_zero.mp hv_norm_sq

private lemma harmonicShiftedFormCLM_neg_one_eq_inner {s : ℝ} (hs : 0 < s)
    (u v : HarmonicFracSobolev E hs) :
    harmonicShiftedFormCLM hs (-1) u v = ⟪u, v⟫_ℝ := by
  rw [harmonicShiftedFormCLM_apply, inner_eq_harmonicSchrodingerForm_add]
  ring

private lemma harmonicShiftedFormCLM_neg_one_split {s₀ s : ℝ} (hs₀ : 0 < s₀) {hs : 0 < s}
    (hle : s₀ ≤ s) (hs₁ : s ≤ 1) (u : HarmonicFracSobolev E hs)
    (φ : HarmonicFracSobolev E zero_lt_one) :
    harmonicShiftedFormCLM hs (-1) u (harmonicMono hs hs₁ φ) =
      RCLike.re ⟪u.toFracSobolev.weightedFourier,
        (mono hs₁ φ.toFracSobolev).weightedFourier⟫_ℂ +
        (⟪harmonicMono hs₀ hle u, harmonicMono hs₀ (hle.trans hs₁) φ⟫_ℝ -
          RCLike.re ⟪(harmonicMono hs₀ hle u).toFracSobolev.weightedFourier,
            (mono (hle.trans hs₁) φ.toFracSobolev).weightedFourier⟫_ℂ) := by
  rw [harmonicShiftedFormCLM_neg_one_eq_inner hs, InhomogFracSobolev.inner_eq_split,
    InhomogFracSobolev.inner_eq_split, fracDirichletForm_def, fracDirichletForm_def]
  simp only [harmonicMono_toFracSobolev, mono_toLp]
  ring

private lemma tendsto_inner_of_weak_of_strong {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x : ℕ → H} {x₀ : H} {y : ℕ → H} {y₀ : H} {C : ℝ}
    (hx_bd : ∀ n, ‖x n‖ ≤ C)
    (hx_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x₀)))
    (hy_lim : Tendsto y atTop (𝓝 y₀)) :
    Tendsto (fun n ↦ ⟪x n, y n⟫_ℝ) atTop (𝓝 ⟪x₀, y₀⟫_ℝ) := by
  have hx_y₀ : Tendsto (fun n ↦ ⟪x n, y₀⟫_ℝ) atTop (𝓝 ⟪x₀, y₀⟫_ℝ) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hx_weak
    simpa only [innerSL_apply_apply, real_inner_comm] using hx_weak (innerSL ℝ y₀)
  have hdiff : Tendsto (fun n ↦ ⟪x n, y n - y₀⟫_ℝ) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (g := fun n ↦ max C 0 * ‖y n - y₀‖) (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) ?_
    · rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm (x n) (y n - y₀)).trans
        (mul_le_mul_of_nonneg_right ((hx_bd n).trans (le_max_left C 0)) (norm_nonneg _))
    · simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hy_lim).const_mul (max C 0)
  have heq : (fun n ↦ ⟪x n, y n⟫_ℝ) = fun n ↦ ⟪x n, y n - y₀⟫_ℝ + ⟪x n, y₀⟫_ℝ := by
    ext n; rw [inner_sub_right]; ring
  rw [heq]
  simpa only [zero_add] using hdiff.add hx_y₀

private lemma tendsto_re_inner_complex_of_weak_of_strong
    {x : ℕ → Lp ℂ 2 (volume : Measure E)} {x₀ : Lp ℂ 2 (volume : Measure E)}
    {y : ℕ → Lp ℂ 2 (volume : Measure E)} {y₀ : Lp ℂ 2 (volume : Measure E)} {C : ℝ}
    (hx_bd : ∀ n, ‖x n‖ ≤ C)
    (hx_weak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℂ 2 (volume : Measure E)) (x n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℂ 2 (volume : Measure E)) x₀)))
    (hy_lim : Tendsto y atTop (𝓝 y₀)) :
    Tendsto (fun n ↦ RCLike.re ⟪x n, y n⟫_ℂ) atTop (𝓝 (RCLike.re ⟪x₀, y₀⟫_ℂ)) := by
  let reDual (z : Lp ℂ 2 (volume : Measure E)) :
      StrongDual ℝ (Lp ℂ 2 (volume : Measure E)) :=
    Complex.reCLM.comp ((innerSL ℂ z).restrictScalars ℝ)
  have hx_y₀ : Tendsto (fun n ↦ RCLike.re ⟪x n, y₀⟫_ℂ) atTop (𝓝 (RCLike.re ⟪x₀, y₀⟫_ℂ)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hx_weak
    have h := hx_weak (reDual y₀)
    have heq_n : (fun n ↦ reDual y₀ (x n)) = fun n ↦ RCLike.re ⟪x n, y₀⟫_ℂ := funext fun n ↦ by
      change Complex.reCLM (innerSL ℂ y₀ (x n)) = RCLike.re ⟪x n, y₀⟫_ℂ
      rw [innerSL_apply_apply, Complex.reCLM_apply, ← RCLike.re_to_complex, inner_re_symm]
    have heq_0 : reDual y₀ x₀ = RCLike.re ⟪x₀, y₀⟫_ℂ := by
      change Complex.reCLM (innerSL ℂ y₀ x₀) = RCLike.re ⟪x₀, y₀⟫_ℂ
      rw [innerSL_apply_apply, Complex.reCLM_apply, ← RCLike.re_to_complex, inner_re_symm]
    rwa [heq_n, heq_0] at h
  have hdiff : Tendsto (fun n ↦ RCLike.re ⟪x n, y n - y₀⟫_ℂ) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (g := fun n ↦ max C 0 * ‖y n - y₀‖) (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) ?_
    · rw [Real.norm_eq_abs, RCLike.re_to_complex]
      exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (x n) (y n - y₀)).trans
        (mul_le_mul_of_nonneg_right ((hx_bd n).trans (le_max_left C 0)) (norm_nonneg _)))
    · simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hy_lim).const_mul (max C 0)
  have heq : (fun n ↦ RCLike.re ⟪x n, y n⟫_ℂ) =
      fun n ↦ RCLike.re ⟪x n, y n - y₀⟫_ℂ + RCLike.re ⟪x n, y₀⟫_ℂ := by
    ext n; rw [inner_sub_right, map_sub]; ring
  rw [heq]
  simpa only [zero_add] using hdiff.add hx_y₀

private lemma tendsto_weightedFourier_mono {s₁ : ℝ} (hs₁ : 0 < s₁) (hs₁_le : s₁ ≤ 1)
    {s_seq : ℕ → ℝ} (hs_pos : ∀ n, 0 < s_seq n) (hs_le : ∀ n, s_seq n ≤ 1)
    (hs_lim : Tendsto s_seq atTop (𝓝 s₁)) (φ : HarmonicFracSobolev E zero_lt_one) :
    Tendsto (fun n ↦ (mono (hs_le n) φ.toFracSobolev).weightedFourier) atTop
      (𝓝 (mono hs₁_le φ.toFracSobolev).weightedFourier) := by
  have hnorm_sq : Tendsto (fun n ↦
      ‖(mono (hs_le n) φ.toFracSobolev).weightedFourier -
        (mono hs₁_le φ.toFracSobolev).weightedFourier‖ ^ 2) atTop (𝓝 0) := by
    have heq : ∀ n : ℕ,
        ‖(mono (hs_le n) φ.toFracSobolev).weightedFourier -
          (mono hs₁_le φ.toFracSobolev).weightedFourier‖ ^ 2 =
          ∫ ξ : E, ‖(2 * π * ‖ξ‖) ^ s_seq n - (2 * π * ‖ξ‖) ^ s₁‖ ^ 2 *
            ‖φ.toFracSobolev.fourierLp ξ‖ ^ 2 := fun n ↦ by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (mono (hs_le n) φ.toFracSobolev).weightedFourier
          (mono hs₁_le φ.toFracSobolev).weightedFourier,
        weightedFourier_ae (hs_pos n).le (mono (hs_le n) φ.toFracSobolev),
        weightedFourier_ae hs₁.le (mono hs₁_le φ.toFracSobolev)] with ξ hsub h1 h2
      have hfl1 : (mono (hs_le n) φ.toFracSobolev).fourierLp = φ.toFracSobolev.fourierLp := by
        rw [fourierLp_def, fourierLp_def, mono_toLp]
      have hfl2 : (mono hs₁_le φ.toFracSobolev).fourierLp = φ.toFracSobolev.fourierLp := by
        rw [fourierLp_def, fourierLp_def, mono_toLp]
      rw [hsub, Pi.sub_apply, h1, h2, hfl1, hfl2, ← sub_smul, norm_smul, mul_pow]
    simp_rw [heq]
    have hdom_int : Integrable (fun ξ : E ↦
        8 * ‖φ.toFracSobolev.fourierLp ξ‖ ^ 2 +
          8 * ‖φ.toFracSobolev.weightedFourier ξ‖ ^ 2) volume := by
      have hi1 : Integrable (fun ξ : E ↦ ‖φ.toFracSobolev.fourierLp ξ‖ ^ 2) volume :=
        ((Lp.memLp φ.toFracSobolev.fourierLp).integrable_norm_rpow two_ne_zero
          ENNReal.ofNat_ne_top).congr (.of_forall fun ξ ↦ by simp [ENNReal.toReal_ofNat])
      have hi2 : Integrable (fun ξ : E ↦ ‖φ.toFracSobolev.weightedFourier ξ‖ ^ 2) volume :=
        ((Lp.memLp φ.toFracSobolev.weightedFourier).integrable_norm_rpow two_ne_zero
          ENNReal.ofNat_ne_top).congr (.of_forall fun ξ ↦ by simp [ENNReal.toReal_ofNat])
      exact (hi1.const_mul 8).add (hi2.const_mul 8)
    have hdom := tendsto_integral_of_dominated_convergence
      (F := fun n (ξ : E) ↦ ‖(2 * π * ‖ξ‖) ^ s_seq n - (2 * π * ‖ξ‖) ^ s₁‖ ^ 2 *
        ‖φ.toFracSobolev.fourierLp ξ‖ ^ 2)
      (f := fun _ ↦ (0 : ℝ))
      (fun ξ ↦ 8 * ‖φ.toFracSobolev.fourierLp ξ‖ ^ 2 +
        8 * ‖φ.toFracSobolev.weightedFourier ξ‖ ^ 2)
      (fun n ↦ ?_) hdom_int (fun n ↦ ?_) (.of_forall fun ξ ↦ ?_)
    · simpa only [integral_zero] using hdom
    · exact (((((continuous_const.mul continuous_norm).rpow_const
        (fun _ ↦ Or.inr (hs_pos n).le)).sub
        ((continuous_const.mul continuous_norm).rpow_const
        (fun _ ↦ Or.inr hs₁.le))).norm.pow 2).aestronglyMeasurable).mul
        ((Lp.aestronglyMeasurable _).norm.pow 2)
    · filter_upwards [weightedFourier_ae zero_le_one φ.toFracSobolev] with ξ hξ
      have hnn : 0 ≤ 2 * π * ‖ξ‖ := by positivity
      have hwf_norm : ‖φ.toFracSobolev.weightedFourier ξ‖ =
          (2 * π * ‖ξ‖) * ‖φ.toFracSobolev.fourierLp ξ‖ := by
        rw [hξ, norm_smul, Real.rpow_one, Real.norm_of_nonneg hnn]
      have hbd1 : |((2 * π * ‖ξ‖) ^ s_seq n - (2 * π * ‖ξ‖) ^ s₁)| ≤ 2 * (1 + 2 * π * ‖ξ‖) := by
        have hle_gen : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (2 * π * ‖ξ‖) ^ r ≤ 1 + 2 * π * ‖ξ‖ := by
          intro r hr0 hr1
          rcases le_or_gt (2 * π * ‖ξ‖) 1 with ht1 | ht1
          · exact (Real.rpow_le_one hnn ht1 hr0).trans (by linarith)
          · exact (Real.rpow_le_rpow_of_exponent_le ht1.le hr1).trans (by
              rw [Real.rpow_one]; linarith)
        have ha := hle_gen (s_seq n) (hs_pos n).le (hs_le n)
        have hb := hle_gen s₁ hs₁.le hs₁_le
        have hpa : 0 ≤ (2 * π * ‖ξ‖) ^ s_seq n := Real.rpow_nonneg hnn _
        have hpb : 0 ≤ (2 * π * ‖ξ‖) ^ s₁ := Real.rpow_nonneg hnn _
        rw [abs_le]; constructor <;> linarith
      have hbd_sq : ‖(2 * π * ‖ξ‖) ^ s_seq n - (2 * π * ‖ξ‖) ^ s₁‖ ^ 2 ≤
          8 + 8 * (2 * π * ‖ξ‖) ^ 2 := by
        rw [Real.norm_eq_abs]
        have h1 : |((2 * π * ‖ξ‖) ^ s_seq n - (2 * π * ‖ξ‖) ^ s₁)| ^ 2 ≤
            (2 * (1 + 2 * π * ‖ξ‖)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hbd1 2
        nlinarith [sq_nonneg (1 - 2 * π * ‖ξ‖)]
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), hwf_norm, mul_pow]
      nlinarith [mul_le_mul_of_nonneg_right hbd_sq (sq_nonneg ‖φ.toFracSobolev.fourierLp ξ‖)]
    · have ht : Tendsto (fun n ↦ (2 * π * ‖ξ‖) ^ s_seq n) atTop (𝓝 ((2 * π * ‖ξ‖) ^ s₁)) := by
        rcases eq_or_lt_of_le (by positivity : 0 ≤ 2 * π * ‖ξ‖) with h0 | hpos
        · rw [← h0]
          have hfun : (fun n : ℕ ↦ (0 : ℝ) ^ s_seq n) = fun _ ↦ (0 : ℝ) ^ s₁ := funext fun n ↦ by
            rw [Real.zero_rpow (hs_pos n).ne', Real.zero_rpow hs₁.ne']
          rw [hfun]
          exact tendsto_const_nhds
        · exact (continuousAt_const.rpow continuousAt_id (Or.inl hpos.ne')).tendsto.comp hs_lim
      simpa only [sub_self, norm_zero, zero_pow two_ne_zero, zero_mul] using
        ((ht.sub (tendsto_const_nhds (x := (2 * π * ‖ξ‖) ^ s₁))).norm.pow 2).mul_const
          (‖φ.toFracSobolev.fourierLp ξ‖ ^ 2)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
  rw [Real.sqrt_zero] at hsqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (hsqrt.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma rpow_le_one_add_two_pi {R : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {ξ : E} (hξ : ξ ∈ Metric.closedBall (0 : E) (R : ℝ)) :
    (2 * π * ‖ξ‖) ^ r ≤ 1 + 2 * π * (R : ℝ) := by
  have hξR : ‖ξ‖ ≤ (R : ℝ) := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ
  have hnn : 0 ≤ 2 * π * ‖ξ‖ := by positivity
  have hprod_nn : 0 ≤ 2 * π * (R : ℝ) := mul_nonneg (by positivity) (Nat.cast_nonneg R)
  rcases le_or_gt (2 * π * ‖ξ‖) 1 with ht1 | ht1
  · exact (Real.rpow_le_one hnn ht1 hr0).trans (by linarith)
  · exact (Real.rpow_le_rpow_of_exponent_le ht1.le hr1).trans (by
      rw [Real.rpow_one]; nlinarith [Real.pi_pos])

private lemma indicator_rpow_smul_memLp {R : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (g : Lp ℂ 2 (volume : Measure E)) :
    MemLp ((Metric.closedBall (0 : E) (R : ℝ)).indicator
      (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ r : ℝ) • g ξ)) 2 volume := by
  let B : Set E := Metric.closedBall (0 : E) (R : ℝ)
  have hm : AEStronglyMeasurable (B.indicator (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ r : ℝ) • g ξ))
      volume :=
    (((continuous_const.mul continuous_norm).rpow_const
      (fun _ ↦ Or.inr hr0)).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable g)).indicator measurableSet_closedBall
  refine ((Lp.memLp g).const_smul (1 + 2 * π * (R : ℝ))).mono hm (.of_forall fun ξ ↦ ?_)
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  by_cases hξ : ξ ∈ B
  · rw [indicator_of_mem hξ, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact mul_le_mul_of_nonneg_right (rpow_le_one_add_two_pi hr0 hr1 hξ) (norm_nonneg _)
  · rw [indicator_of_notMem hξ, norm_zero]
    positivity

private lemma lift_of_weak_weightedFourier {s₀ s₁ : ℝ} (hs₀ : 0 < s₀) (hs₁_le : s₀ ≤ s₁)
    (hs₁_top : s₁ ≤ 1) {s_seq : ℕ → ℝ} (hs_ge : ∀ n, s₀ ≤ s_seq n)
    (hs_top : ∀ n, s_seq n ≤ 1) (hs_lim : Tendsto s_seq atTop (𝓝 s₁))
    (u_seq : ∀ n, HarmonicFracSobolev E (lt_of_lt_of_le hs₀ (hs_ge n)))
    {C : ℝ} (hu_bd : ∀ n, ‖u_seq n‖ ≤ C)
    (u_star : HarmonicFracSobolev E hs₀)
    (hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ (HarmonicFracSobolev E hs₀)
      (harmonicMono hs₀ (hs_ge n) (u_seq n))) atTop
      (𝓝 (toWeakSpace ℝ (HarmonicFracSobolev E hs₀) u_star)))
    (w_star : Lp ℂ 2 (volume : Measure E))
    (hw_weak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℂ 2 (volume : Measure E))
      (u_seq n).toFracSobolev.weightedFourier) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℂ 2 (volume : Measure E)) w_star))) :
    ∃ u_lift : HarmonicFracSobolev E (lt_of_lt_of_le hs₀ hs₁_le),
      harmonicMono hs₀ hs₁_le u_lift = u_star ∧ u_lift.toFracSobolev.weightedFourier = w_star := by
  have hs₁_pos : 0 < s₁ := lt_of_lt_of_le hs₀ hs₁_le
  let F_map : HarmonicFracSobolev E hs₀ →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
    ((Lp.fourierTransformₗᵢ E ℂ).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).comp
      ((Complex.ofRealCLM.compLpL 2 (volume : Measure E)).comp
        (InhomogFracSobolev.toL2CLM hs₀ aestronglyMeasurable_harmonicPot harmonicPot_nonneg))
  have hF_apply : ∀ u : HarmonicFracSobolev E hs₀, F_map u = u.toFracSobolev.fourierLp := fun u ↦ by
    dsimp only [F_map]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      InhomogFracSobolev.toL2CLM_apply]
    change (Lp.fourierTransformₗᵢ E ℂ) (Complex.ofRealCLM.compLp u.toFracSobolev.toLp) =
      u.toFracSobolev.fourierLp
    rw [fourierLp_def]
    rfl
  have hfour_weak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℂ 2 (volume : Measure E))
      (harmonicMono hs₀ (hs_ge n) (u_seq n)).toFracSobolev.fourierLp) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℂ 2 (volume : Measure E)) u_star.toFracSobolev.fourierLp)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu_weak ⊢
    intro f
    simpa only [ContinuousLinearMap.comp_apply, hF_apply] using hu_weak (f.comp F_map)
  have hfour_bd : ∀ n, ‖(harmonicMono hs₀ (hs_ge n) (u_seq n)).toFracSobolev.fourierLp‖ ≤ C := by
    intro n
    rw [fourierLp_def, harmonicMono_toFracSobolev, mono_toLp]
    change ‖(Lp.fourierTransformₗᵢ E ℂ) (Complex.ofRealCLM.compLp (u_seq n).toFracSobolev.toLp)‖ ≤ C
    rw [(Lp.fourierTransformₗᵢ E ℂ).norm_map]
    have hof : ‖Complex.ofRealCLM.compLp (u_seq n).toFracSobolev.toLp‖ =
        ‖(u_seq n).toFracSobolev.toLp‖ := by
      have hsq : ‖Complex.ofRealCLM.compLp (u_seq n).toFracSobolev.toLp‖ ^ 2 =
          ‖(u_seq n).toFracSobolev.toLp‖ ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
        refine integral_congr_ae ?_
        filter_upwards [Complex.ofRealCLM.coeFn_compLp (u_seq n).toFracSobolev.toLp] with x hx
        rw [hx, Complex.ofRealCLM_apply, Complex.norm_real]
      exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
        (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))
    rw [hof]
    exact (InhomogFracSobolev.norm_toLp_le (u_seq n)).trans (hu_bd n)
  let f_star : E → ℂ := fun ξ ↦ ((2 * π * ‖ξ‖) ^ s₁ : ℝ) • u_star.toFracSobolev.fourierLp ξ
  have hw_ae : w_star =ᵐ[volume] f_star := by
    have hball : ∀ R : ℕ, ∀ᵐ ξ : E ∂volume,
        ξ ∈ Metric.closedBall (0 : E) (R : ℝ) → (w_star : E → ℂ) ξ = f_star ξ := by
      intro R
      let B : Set E := Metric.closedBall (0 : E) (R : ℝ)
      have hB_meas : MeasurableSet B := measurableSet_closedBall
      have hf_star_mem : MemLp (B.indicator f_star) 2 volume :=
        indicator_rpow_smul_memLp hs₁_pos.le hs₁_top u_star.toFracSobolev.fourierLp
      have hη_mem : MemLp (B.indicator (fun ξ ↦ (w_star : E → ℂ) ξ - f_star ξ)) 2 volume := by
        have h1 : MemLp (B.indicator (w_star : E → ℂ)) 2 volume :=
          (Lp.memLp w_star).indicator hB_meas.nullMeasurableSet
        exact (h1.sub hf_star_mem).ae_eq (.of_forall fun ξ ↦ by
          by_cases hξ : ξ ∈ B <;> simp [hξ])
      let η : Lp ℂ 2 (volume : Measure E) := hη_mem.toLp _
      have hη_seq_mem : ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
          MemLp (B.indicator (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ r : ℝ) • η ξ)) 2 volume :=
        fun r hr0 hr1 ↦ indicator_rpow_smul_memLp hr0 hr1 η
      let η_n : ℕ → Lp ℂ 2 (volume : Measure E) :=
        fun n ↦ (hη_seq_mem (s_seq n) (hs₀.le.trans (hs_ge n)) (hs_top n)).toLp _
      let η_star : Lp ℂ 2 (volume : Measure E) :=
        (hη_seq_mem s₁ hs₁_pos.le hs₁_top).toLp _
      have hη_lim : Tendsto η_n atTop (𝓝 η_star) := by
        have hnsq : Tendsto (fun n ↦ ‖η_n n - η_star‖ ^ 2) atTop (𝓝 0) := by
          have heq : ∀ n : ℕ, ‖η_n n - η_star‖ ^ 2 =
              ∫ ξ : E, B.indicator (fun ξ ↦
                ‖(2 * π * ‖ξ‖) ^ s_seq n - (2 * π * ‖ξ‖) ^ s₁‖ ^ 2 * ‖η ξ‖ ^ 2) ξ := fun n ↦ by
            rw [← Lp.integral_norm_sq_eq_norm_sq]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_sub (η_n n) η_star,
              (hη_seq_mem (s_seq n) (hs₀.le.trans (hs_ge n)) (hs_top n)).coeFn_toLp,
              (hη_seq_mem s₁ hs₁_pos.le hs₁_top).coeFn_toLp] with ξ hsub h1 h2
            rw [hsub, Pi.sub_apply, h1, h2]
            by_cases hξ : ξ ∈ B
            · rw [indicator_of_mem hξ, indicator_of_mem hξ, ← sub_smul, norm_smul, mul_pow,
                indicator_of_mem hξ]
            · simp only [indicator_of_notMem hξ, sub_self, norm_zero, zero_pow two_ne_zero]
          simp_rw [heq]
          have hdom_int : Integrable (fun ξ : E ↦
              (2 * (1 + 2 * π * (R : ℝ))) ^ 2 * ‖η ξ‖ ^ 2) volume :=
            (((Lp.memLp η).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).const_mul
              ((2 * (1 + 2 * π * (R : ℝ))) ^ 2)).congr
              (.of_forall fun ξ ↦ by simp [ENNReal.toReal_ofNat])
          have hdom := tendsto_integral_of_dominated_convergence
            (F := fun n (ξ : E) ↦ B.indicator (fun ξ ↦
              ‖(2 * π * ‖ξ‖) ^ s_seq n - (2 * π * ‖ξ‖) ^ s₁‖ ^ 2 * ‖η ξ‖ ^ 2) ξ)
            (f := fun _ ↦ (0 : ℝ))
            (fun ξ ↦ (2 * (1 + 2 * π * (R : ℝ))) ^ 2 * ‖η ξ‖ ^ 2)
            (fun n ↦ ?_) hdom_int (fun n ↦ .of_forall fun ξ ↦ ?_) (.of_forall fun ξ ↦ ?_)
          · simpa only [integral_zero] using hdom
          · exact ((((((continuous_const.mul continuous_norm).rpow_const
              (fun _ ↦ Or.inr (hs₀.le.trans (hs_ge n)))).sub
              ((continuous_const.mul continuous_norm).rpow_const
              (fun _ ↦ Or.inr hs₁_pos.le))).norm.pow 2).aestronglyMeasurable).mul
              ((Lp.aestronglyMeasurable η).norm.pow 2)).indicator hB_meas
          · rw [Real.norm_of_nonneg
              (indicator_nonneg (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) _)]
            by_cases hξ : ξ ∈ B
            · rw [indicator_of_mem hξ]
              have ha := rpow_le_one_add_two_pi (hs₀.le.trans (hs_ge n)) (hs_top n) hξ
              have hb := rpow_le_one_add_two_pi hs₁_pos.le hs₁_top hξ
              have hpa : 0 ≤ (2 * π * ‖ξ‖) ^ s_seq n := Real.rpow_nonneg (by positivity) _
              have hpb : 0 ≤ (2 * π * ‖ξ‖) ^ s₁ := Real.rpow_nonneg (by positivity) _
              have habs : ‖(2 * π * ‖ξ‖) ^ s_seq n - (2 * π * ‖ξ‖) ^ s₁‖ ≤
                  2 * (1 + 2 * π * (R : ℝ)) := by
                rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (norm_nonneg _) habs 2) (sq_nonneg _)
            · rw [indicator_of_notMem hξ]
              positivity
          · by_cases hξ : ξ ∈ B
            · simp_rw [indicator_of_mem hξ]
              have ht : Tendsto (fun n ↦ (2 * π * ‖ξ‖) ^ s_seq n) atTop
                  (𝓝 ((2 * π * ‖ξ‖) ^ s₁)) := by
                rcases eq_or_lt_of_le (by positivity : 0 ≤ 2 * π * ‖ξ‖) with h0 | hpos
                · rw [← h0]
                  have hfun : (fun n : ℕ ↦ (0 : ℝ) ^ s_seq n) = fun _ ↦ (0 : ℝ) ^ s₁ :=
                    funext fun n ↦ by
                      rw [Real.zero_rpow (lt_of_lt_of_le hs₀ (hs_ge n)).ne',
                        Real.zero_rpow hs₁_pos.ne']
                  rw [hfun]
                  exact tendsto_const_nhds
                · exact (continuousAt_const.rpow continuousAt_id
                    (Or.inl hpos.ne')).tendsto.comp hs_lim
              simpa only [sub_self, norm_zero, zero_pow two_ne_zero, zero_mul] using
                ((ht.sub (tendsto_const_nhds (x := (2 * π * ‖ξ‖) ^ s₁))).norm.pow 2).mul_const
                  (‖η ξ‖ ^ 2)
            · simp_rw [indicator_of_notMem hξ]
              exact tendsto_const_nhds
        have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnsq
        rw [Real.sqrt_zero] at hsqrt
        exact tendsto_iff_norm_sub_tendsto_zero.mpr
          (hsqrt.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _))
      have heq_inner : ∀ n : ℕ, ⟪(u_seq n).toFracSobolev.weightedFourier, η⟫_ℝ =
          ⟪(harmonicMono hs₀ (hs_ge n) (u_seq n)).toFracSobolev.fourierLp, η_n n⟫_ℝ := fun n ↦ by
        rw [L2.inner_def (𝕜 := ℝ), L2.inner_def (𝕜 := ℝ)]
        refine integral_congr_ae ?_
        filter_upwards [weightedFourier_ae (hs₀.le.trans (hs_ge n)) (u_seq n).toFracSobolev,
          hη_mem.coeFn_toLp,
          (hη_seq_mem (s_seq n) (hs₀.le.trans (hs_ge n)) (hs_top n)).coeFn_toLp]
          with ξ hwf hη hηn
        have hfl : (harmonicMono hs₀ (hs_ge n) (u_seq n)).toFracSobolev.fourierLp =
            (u_seq n).toFracSobolev.fourierLp := by
          rw [fourierLp_def, fourierLp_def, harmonicMono_toFracSobolev, mono_toLp]
        rw [hwf, hfl, hηn]
        by_cases hξ : ξ ∈ B
        · simp only [indicator_of_mem hξ, inner_smul_left, inner_smul_right, conj_trivial]
        · have hη0 : (η : E → ℂ) ξ = 0 := by rw [hη, indicator_of_notMem hξ]
          simp only [indicator_of_notMem hξ, hη0, inner_zero_right]
      have hlimL : Tendsto (fun n ↦ ⟪(u_seq n).toFracSobolev.weightedFourier, η⟫_ℝ) atTop
          (𝓝 ⟪w_star, η⟫_ℝ) := by
        rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hw_weak
        simpa only [innerSL_apply_apply, real_inner_comm] using hw_weak (innerSL ℝ η)
      have hlimR : Tendsto (fun n ↦
          ⟪(harmonicMono hs₀ (hs_ge n) (u_seq n)).toFracSobolev.fourierLp, η_n n⟫_ℝ) atTop
          (𝓝 ⟪u_star.toFracSobolev.fourierLp, η_star⟫_ℝ) :=
        tendsto_inner_of_weak_of_strong hfour_bd hfour_weak hη_lim
      have heq_lim : ⟪w_star, η⟫_ℝ = ⟪u_star.toFracSobolev.fourierLp, η_star⟫_ℝ :=
        tendsto_nhds_unique (hlimL.congr fun n ↦ heq_inner n) hlimR
      have hdiff_zero : ∫ ξ : E, B.indicator (fun ξ ↦ ‖(w_star : E → ℂ) ξ - f_star ξ‖ ^ 2) ξ =
          0 := by
        have h1 : ⟪w_star, η⟫_ℝ - ⟪u_star.toFracSobolev.fourierLp, η_star⟫_ℝ = 0 :=
          sub_eq_zero.mpr heq_lim
        rw [L2.inner_def (𝕜 := ℝ), L2.inner_def (𝕜 := ℝ),
          ← integral_sub (L2.integrable_inner (𝕜 := ℝ) w_star η)
            (L2.integrable_inner (𝕜 := ℝ) u_star.toFracSobolev.fourierLp η_star)] at h1
        rw [← h1]
        refine integral_congr_ae ?_
        filter_upwards [hη_mem.coeFn_toLp, (hη_seq_mem s₁ hs₁_pos.le hs₁_top).coeFn_toLp]
          with ξ hη hηs
        rw [hηs]
        by_cases hξ : ξ ∈ B
        · simp only [indicator_of_mem hξ, inner_smul_right]
          rw [← real_inner_smul_left, ← inner_sub_left, hη, indicator_of_mem hξ]
          dsimp only [f_star]
          rw [real_inner_self_eq_norm_sq]
        · have hη0 : (η : E → ℂ) ξ = 0 := by rw [hη, indicator_of_notMem hξ]
          simp only [indicator_of_notMem hξ, hη0, inner_zero_right, sub_self]
      have hzero_ae : B.indicator (fun ξ ↦ ‖(w_star : E → ℂ) ξ - f_star ξ‖ ^ 2) =ᵐ[volume] 0 := by
        refine (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun ξ ↦
          indicator_nonneg (fun _ _ ↦ sq_nonneg _) ξ) ?_).mp hdiff_zero
        have hint : Integrable (fun ξ : E ↦
            B.indicator (fun ξ ↦ ‖(w_star : E → ℂ) ξ - f_star ξ‖) ξ ^ 2) volume :=
          (hη_mem.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
            (.of_forall fun ξ ↦ by by_cases hξ : ξ ∈ B <;> simp [hξ, ENNReal.toReal_ofNat])
        exact hint.congr (.of_forall fun ξ ↦ by by_cases hξ : ξ ∈ B <;> simp [hξ])
      filter_upwards [hzero_ae] with ξ hξ hmemB
      change B.indicator (fun ξ ↦ ‖(w_star : E → ℂ) ξ - f_star ξ‖ ^ 2) ξ = 0 at hξ
      rw [indicator_of_mem hmemB] at hξ
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hξ))
    have hall := ae_all_iff.mpr hball
    filter_upwards [hall] with ξ hξ
    obtain ⟨R, hR⟩ := exists_nat_ge ‖ξ‖
    exact hξ R (by simpa [Metric.mem_closedBall, dist_zero_right] using hR)
  have hmem_rpow : MemLp (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ s₁ : ℝ) •
      (𝓕 (Complex.ofRealCLM.compLp u_star.toFracSobolev.toLp) :
        Lp ℂ 2 (volume : Measure E)) ξ) 2 volume := by
    refine (Lp.memLp w_star).ae_eq ?_
    filter_upwards [hw_ae] with ξ hξ
    rw [hξ]; dsimp only [f_star]; rw [fourierLp_def]
  have hmem_sob : TemperedDistribution.MemSobolev s₁ 2
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u_star.toFracSobolev.toLp)) :=
    (memSobolev_iff_memLp_rpow_smul_fourier hs₁_pos.le u_star.toFracSobolev.toLp).mpr hmem_rpow
  let u_frac : RealFracSobolev E s₁ := ⟨u_star.toFracSobolev.toLp, hmem_sob⟩
  let u_lift : HarmonicFracSobolev E hs₁_pos := ⟨u_frac, u_star.integrable_potential_sq⟩
  refine ⟨u_lift, ?_, ?_⟩
  · apply InhomogFracSobolev.toFracSobolev_injective
    apply toLp_injective
    rw [harmonicMono_toFracSobolev, mono_toLp]
  · apply Lp.ext
    filter_upwards [weightedFourier_ae hs₁_pos.le u_frac, hw_ae] with ξ h1 h2
    have hfl : u_frac.fourierLp = u_star.toFracSobolev.fourierLp := by
      rw [fourierLp_def, fourierLp_def]
    rw [h1, hfl, h2]

private lemma eq_clm_of_weak_of_strong {H F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : H →L[ℝ] F) {x : ℕ → H} {x₀ : H} {y : F}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x₀)))
    (hs : Tendsto (fun n ↦ T (x n)) atTop (𝓝 y)) :
    y = T x₀ := by
  have hw1 : Tendsto (fun n ↦ toWeakSpace ℝ F (T (x n))) atTop (𝓝 (toWeakSpace ℝ F y)) :=
    ((toWeakSpaceCLM ℝ F).continuous.tendsto y).comp hs
  have hw2 : Tendsto (fun n ↦ toWeakSpace ℝ F (T (x n))) atTop (𝓝 (toWeakSpace ℝ F (T x₀))) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hw ⊢
    exact fun f ↦ hw (f.comp T)
  exact (toWeakSpace ℝ F).injective (tendsto_nhds_unique hw1 hw2)

/-- **Kato–Yosida fractional Birman–Schwinger resolvent norm continuity**:
`s ↦ harmonicResolventLpQ E s q` (`((-Δ)^s + ‖x‖² + 1)^{-1} : L^{q'}(E) →L[ℝ] L^q(E)`) is
operator-norm continuous on `[s₀, 1]` whenever `0 < s₀ ≤ 1` and
`IsHarmonicSobolevSubcritical E s₀ q`. -/
theorem continuousOn_harmonicResolventLpQ [Nontrivial E] {s₀ q : ℝ} (hs₀ : 0 < s₀)
    (hs₁ : s₀ ≤ 1) (hq₀ : IsHarmonicSobolevSubcritical E s₀ q)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (conjPowerExp q))] :
    ContinuousOn (fun s ↦ harmonicResolventLpQ E s q) (Icc s₀ 1) := by
  intro s₁ hs₁_mem
  by_contra hnot
  rw [Metric.continuousWithinAt_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hstep⟩ := hnot
  have hseq : ∀ n : ℕ, ∃ s ∈ Icc s₀ 1, dist s s₁ < 1 / ((n : ℝ) + 1) ∧
      ε ≤ dist (harmonicResolventLpQ E s q) (harmonicResolventLpQ E s₁ q) :=
    fun n ↦ hstep (1 / ((n : ℝ) + 1)) (by positivity)
  choose s_seq hs_mem hs_dist hs_norm using hseq
  have hs_lim : Tendsto s_seq atTop (𝓝 s₁) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ (hs_dist n).le) ?_)
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hg_exists : ∀ n : ℕ,
      ∃ g : Lp ℝ (ENNReal.ofReal (conjPowerExp q)) (volume : Measure E),
        ‖g‖ ≤ 1 ∧ ε / 2 < ‖(harmonicResolventLpQ E (s_seq n) q -
          harmonicResolventLpQ E s₁ q) g‖ := by
    intro n
    by_contra hle_all
    push Not at hle_all
    have hop_le : ‖harmonicResolventLpQ E (s_seq n) q - harmonicResolventLpQ E s₁ q‖ ≤ ε / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦ ?_
      by_cases hg0 : g = 0
      · simp [hg0]
      · have hgn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg0
        have hunit : ‖(‖g‖⁻¹ : ℝ) • g‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg g),
            inv_mul_cancel₀ hgn]
        have hbd := hle_all ((‖g‖⁻¹ : ℝ) • g) hunit
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg g),
          inv_mul_le_iff₀ (norm_pos_iff.mpr hg0)] at hbd
        linarith
    have hdist := hs_norm n
    rw [dist_eq_norm] at hdist
    linarith
  choose g_seq hg_bd hg_diff using hg_exists
  have hs_pos : ∀ n, 0 < s_seq n := fun n ↦ lt_of_lt_of_le hs₀ (hs_mem n).1
  have hs₁_pos : 0 < s₁ := lt_of_lt_of_le hs₀ hs₁_mem.1
  have hq_n : ∀ n, IsHarmonicSobolevSubcritical E (s_seq n) q :=
    fun n ↦ IsHarmonicSobolevSubcritical.mono_s (hs_mem n).1 hq₀
  have hq₁ : IsHarmonicSobolevSubcritical E s₁ q :=
    IsHarmonicSobolevSubcritical.mono_s hs₁_mem.1 hq₀
  have hlam : ∀ {s : ℝ} (hs : 0 < s), (-1 : ℝ) < harmonicFirstEigenvalue E hs :=
    fun hs ↦ lt_trans (by norm_num : (-1 : ℝ) < 0) (harmonicFirstEigenvalue_pos hs)
  let u_seq : ∀ n, HarmonicFracSobolev E (hs_pos n) := fun n ↦
    (isCoercive_harmonicShiftedFormCLM (E := E) (hs_pos n) (hlam (hs_pos n))).solutionOfFunctional
      (harmonicDualOfLpConj (hs_pos n) (hq_n n) (g_seq n))
  let v_seq : ℕ → HarmonicFracSobolev E hs₁_pos := fun n ↦
    (isCoercive_harmonicShiftedFormCLM (E := E) hs₁_pos (hlam hs₁_pos)).solutionOfFunctional
      (harmonicDualOfLpConj hs₁_pos hq₁ (g_seq n))
  let J₀ := harmonicToLpQCLM (E := E) hs₀ hq₀.1.le hq₀.2
  have hu_bd : ∀ n, ‖u_seq n‖ ≤ Real.sqrt 2 * ‖J₀‖ := fun n ↦ by
    have h := norm_harmonicResolventSolution_le hs₀ (hs_pos n) (hs_mem n).1 hq₀ (hq_n n) (g_seq n)
    exact h.trans (mul_le_mul_of_nonneg_left (hg_bd n) (by positivity) |>.trans (by rw [mul_one]))
  have hv_bd : ∀ n, ‖v_seq n‖ ≤ Real.sqrt 2 * ‖J₀‖ := fun n ↦ by
    have h := norm_harmonicResolventSolution_le hs₀ hs₁_pos hs₁_mem.1 hq₀ hq₁ (g_seq n)
    exact h.trans (mul_le_mul_of_nonneg_left (hg_bd n) (by positivity) |>.trans (by rw [mul_one]))
  let u_tilde : ℕ → HarmonicFracSobolev E hs₀ :=
    fun n ↦ harmonicMono hs₀ (hs_mem n).1 (u_seq n)
  let v_tilde : ℕ → HarmonicFracSobolev E hs₀ :=
    fun n ↦ harmonicMono hs₀ hs₁_mem.1 (v_seq n)
  have hu_tilde_bd : ∀ n, ‖u_tilde n‖ ≤ 2 * ‖J₀‖ := fun n ↦ by
    have h := (norm_harmonicMono_le hs₀ (hs_mem n).1 (u_seq n)).trans
      (mul_le_mul_of_nonneg_left (hu_bd n) (Real.sqrt_nonneg 2))
    rwa [← mul_assoc, Real.mul_self_sqrt zero_le_two] at h
  have hv_tilde_bd : ∀ n, ‖v_tilde n‖ ≤ 2 * ‖J₀‖ := fun n ↦ by
    have h := (norm_harmonicMono_le hs₀ hs₁_mem.1 (v_seq n)).trans
      (mul_le_mul_of_nonneg_left (hv_bd n) (Real.sqrt_nonneg 2))
    rwa [← mul_assoc, Real.mul_self_sqrt zero_le_two] at h
  obtain ⟨u_star, ψ₁, hψ₁, hu_weak⟩ := InhomogFracSobolev.exists_weak_tendsto_subseq
    ⟨2 * ‖J₀‖, hu_tilde_bd⟩
  obtain ⟨v_star, ψ₂, hψ₂, hv_weak⟩ := InhomogFracSobolev.exists_weak_tendsto_subseq
    (u := fun k ↦ v_seq (ψ₁ k)) ⟨Real.sqrt 2 * ‖J₀‖, fun k ↦ hv_bd (ψ₁ k)⟩
  have hwf_ball : ∀ k : ℕ, (u_seq (ψ₁ (ψ₂ k))).toFracSobolev.weightedFourier ∈
      Metric.closedBall (0 : Lp ℂ 2 (volume : Measure E)) (Real.sqrt 2 * ‖J₀‖) := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_weightedFourier_le _).trans
      ((InhomogFracSobolev.norm_toFracSobolev_le _).trans (hu_bd _))
  have hwf_comp : IsCompact (toWeakSpace ℝ (Lp ℂ 2 (volume : Measure E)) ''
      Metric.closedBall (0 : Lp ℂ 2 (volume : Measure E)) (Real.sqrt 2 * ‖J₀‖)) :=
    TauCeti.isCompact_toWeakSpace_closedBall
      TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace 0 _
  obtain ⟨_, ⟨w_star, _, rfl⟩, ψ₃, hψ₃, hw_weak⟩ :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact hwf_comp (fun k ↦ mem_image_of_mem _ (hwf_ball k))
  let ψ : ℕ → ℕ := fun m ↦ ψ₁ (ψ₂ (ψ₃ m))
  have hψ_strict : StrictMono ψ := hψ₁.comp (hψ₂.comp hψ₃)
  have hu_weak' : Tendsto (fun m ↦ toWeakSpace ℝ (HarmonicFracSobolev E hs₀) (u_tilde (ψ m)))
      atTop (𝓝 (toWeakSpace ℝ (HarmonicFracSobolev E hs₀) u_star)) :=
    hu_weak.comp (hψ₂.comp hψ₃).tendsto_atTop
  have hv_weak' : Tendsto (fun m ↦ toWeakSpace ℝ (HarmonicFracSobolev E hs₁_pos) (v_seq (ψ m)))
      atTop (𝓝 (toWeakSpace ℝ (HarmonicFracSobolev E hs₁_pos) v_star)) :=
    hv_weak.comp hψ₃.tendsto_atTop
  obtain ⟨u_lift, hu_lift_mono, hu_lift_wf⟩ :=
    lift_of_weak_weightedFourier hs₀ hs₁_mem.1 hs₁_mem.2
      (fun m ↦ (hs_mem (ψ m)).1) (fun m ↦ (hs_mem (ψ m)).2)
      (hs_lim.comp hψ_strict.tendsto_atTop) (fun m ↦ u_seq (ψ m)) (fun m ↦ hu_bd (ψ m))
      u_star hu_weak' w_star hw_weak
  have hu_eq_v : u_lift = v_star := by
    rw [← sub_eq_zero]
    refine eq_zero_of_inner_harmonicMono_eq_zero hs₁_pos hs₁_mem.2 (u_lift - v_star) fun φ ↦ ?_
    rw [inner_sub_left, sub_eq_zero, ← harmonicShiftedFormCLM_neg_one_eq_inner hs₁_pos,
      ← harmonicShiftedFormCLM_neg_one_eq_inner hs₁_pos]
    have hweak_eq : ∀ m : ℕ,
        harmonicShiftedFormCLM (hs_pos (ψ m)) (-1) (u_seq (ψ m))
          (harmonicMono (hs_pos (ψ m)) (hs_mem (ψ m)).2 φ) =
        harmonicShiftedFormCLM hs₁_pos (-1) (v_seq (ψ m))
          (harmonicMono hs₁_pos hs₁_mem.2 φ) := fun m ↦ by
      rw [(isCoercive_harmonicShiftedFormCLM (E := E) (hs_pos (ψ m))
            (hlam (hs_pos (ψ m)))).apply_solutionOfFunctional_eq,
          (isCoercive_harmonicShiftedFormCLM (E := E) hs₁_pos
            (hlam hs₁_pos)).apply_solutionOfFunctional_eq,
          harmonicDualOfLpConj_apply, harmonicDualOfLpConj_apply]
      simp only [harmonicMono_toFracSobolev, mono_toLp]
    have hlhs_lim : Tendsto (fun m ↦
        harmonicShiftedFormCLM (hs_pos (ψ m)) (-1) (u_seq (ψ m))
          (harmonicMono (hs_pos (ψ m)) (hs_mem (ψ m)).2 φ)) atTop
        (𝓝 (harmonicShiftedFormCLM hs₁_pos (-1) u_lift (harmonicMono hs₁_pos hs₁_mem.2 φ))) := by
      have hsplit : ∀ m : ℕ,
          harmonicShiftedFormCLM (hs_pos (ψ m)) (-1) (u_seq (ψ m))
            (harmonicMono (hs_pos (ψ m)) (hs_mem (ψ m)).2 φ) =
            RCLike.re ⟪(u_seq (ψ m)).toFracSobolev.weightedFourier,
              (mono (hs_mem (ψ m)).2 φ.toFracSobolev).weightedFourier⟫_ℂ +
              (⟪u_tilde (ψ m), harmonicMono hs₀ hs₁ φ⟫_ℝ -
                RCLike.re ⟪(u_tilde (ψ m)).toFracSobolev.weightedFourier,
                  (mono hs₁ φ.toFracSobolev).weightedFourier⟫_ℂ) := fun m ↦ by
        exact harmonicShiftedFormCLM_neg_one_split hs₀ (hs_mem (ψ m)).1 (hs_mem (ψ m)).2
          (u_seq (ψ m)) φ
      have hsplit_lim :
          harmonicShiftedFormCLM hs₁_pos (-1) u_lift (harmonicMono hs₁_pos hs₁_mem.2 φ) =
            RCLike.re ⟪w_star, (mono hs₁_mem.2 φ.toFracSobolev).weightedFourier⟫_ℂ +
              (⟪u_star, harmonicMono hs₀ hs₁ φ⟫_ℝ -
                RCLike.re ⟪u_star.toFracSobolev.weightedFourier,
                  (mono hs₁ φ.toFracSobolev).weightedFourier⟫_ℂ) := by
        have h := harmonicShiftedFormCLM_neg_one_split hs₀ hs₁_mem.1 hs₁_mem.2 u_lift φ
        simpa only [hu_lift_mono, hu_lift_wf] using h
      rw [hsplit_lim]
      simp_rw [hsplit]
      have hwf_bd : ∀ m, ‖(u_seq (ψ m)).toFracSobolev.weightedFourier‖ ≤ Real.sqrt 2 * ‖J₀‖ :=
        fun m ↦ (norm_weightedFourier_le _).trans
          ((InhomogFracSobolev.norm_toFracSobolev_le _).trans (hu_bd (ψ m)))
      have hterm1 : Tendsto (fun m ↦ RCLike.re ⟪(u_seq (ψ m)).toFracSobolev.weightedFourier,
          (mono (hs_mem (ψ m)).2 φ.toFracSobolev).weightedFourier⟫_ℂ) atTop
          (𝓝 (RCLike.re ⟪w_star, (mono hs₁_mem.2 φ.toFracSobolev).weightedFourier⟫_ℂ)) :=
        tendsto_re_inner_complex_of_weak_of_strong hwf_bd hw_weak
          (tendsto_weightedFourier_mono hs₁_pos hs₁_mem.2 (fun m ↦ hs_pos (ψ m))
            (fun m ↦ (hs_mem (ψ m)).2) (hs_lim.comp hψ_strict.tendsto_atTop) φ)
      have hterm2 : Tendsto (fun m ↦ ⟪u_tilde (ψ m), harmonicMono hs₀ hs₁ φ⟫_ℝ) atTop
          (𝓝 ⟪u_star, harmonicMono hs₀ hs₁ φ⟫_ℝ) := by
        rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu_weak'
        simpa only [innerSL_apply_apply, real_inner_comm] using
          hu_weak' (innerSL ℝ (harmonicMono hs₀ hs₁ φ))
      have hterm3 : Tendsto (fun m ↦ RCLike.re ⟪(u_tilde (ψ m)).toFracSobolev.weightedFourier,
          (mono hs₁ φ.toFracSobolev).weightedFourier⟫_ℂ) atTop
          (𝓝 (RCLike.re ⟪u_star.toFracSobolev.weightedFourier,
            (mono hs₁ φ.toFracSobolev).weightedFourier⟫_ℂ)) := by
        let wf_map : HarmonicFracSobolev E hs₀ →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
          weightedFourierCLM.comp
            (InhomogFracSobolev.toFracSobolevCLM hs₀ aestronglyMeasurable_harmonicPot
              harmonicPot_nonneg)
        have hweak_wf : Tendsto (fun m ↦ toWeakSpace ℝ (Lp ℂ 2 (volume : Measure E))
            (u_tilde (ψ m)).toFracSobolev.weightedFourier) atTop
            (𝓝 (toWeakSpace ℝ (Lp ℂ 2 (volume : Measure E))
              u_star.toFracSobolev.weightedFourier)) := by
          rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu_weak' ⊢
          intro f
          simpa only [ContinuousLinearMap.comp_apply, wf_map, weightedFourierCLM_apply,
            InhomogFracSobolev.toFracSobolevCLM_apply] using hu_weak' (f.comp wf_map)
        exact tendsto_re_inner_complex_of_weak_of_strong
          (fun m ↦ (norm_weightedFourier_le _).trans
            ((InhomogFracSobolev.norm_toFracSobolev_le _).trans (hu_tilde_bd (ψ m))))
          hweak_wf tendsto_const_nhds
      exact hterm1.add (hterm2.sub hterm3)
    have hrhs_lim : Tendsto (fun m ↦
        harmonicShiftedFormCLM hs₁_pos (-1) (v_seq (ψ m))
          (harmonicMono hs₁_pos hs₁_mem.2 φ)) atTop
        (𝓝 (harmonicShiftedFormCLM hs₁_pos (-1) v_star (harmonicMono hs₁_pos hs₁_mem.2 φ))) := by
      simp_rw [harmonicShiftedFormCLM_neg_one_eq_inner hs₁_pos]
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hv_weak'
      simpa only [innerSL_apply_apply, real_inner_comm] using
        hv_weak' (innerSL ℝ (harmonicMono hs₁_pos hs₁_mem.2 φ))
    exact tendsto_nhds_unique (hlhs_lim.congr fun m ↦ hweak_eq m) hrhs_lim
  have hv_tilde_weak : Tendsto (fun m ↦ toWeakSpace ℝ (HarmonicFracSobolev E hs₀)
      (v_tilde (ψ m))) atTop (𝓝 (toWeakSpace ℝ (HarmonicFracSobolev E hs₀) u_star)) := by
    let mono_clm : HarmonicFracSobolev E hs₁_pos →L[ℝ] HarmonicFracSobolev E hs₀ :=
      LinearMap.mkContinuous
        { toFun := harmonicMono hs₀ hs₁_mem.1
          map_add' := fun a b ↦ by
            apply InhomogFracSobolev.toFracSobolev_injective
            apply toLp_injective
            simp only [harmonicMono_toFracSobolev, mono_toLp,
              InhomogFracSobolev.toFracSobolev_add, toLp_add]
          map_smul' := fun c a ↦ by
            apply InhomogFracSobolev.toFracSobolev_injective
            apply toLp_injective
            simp only [harmonicMono_toFracSobolev, mono_toLp,
              InhomogFracSobolev.toFracSobolev_smul, toLp_smul, RingHom.id_apply] }
        (Real.sqrt 2) (norm_harmonicMono_le hs₀ hs₁_mem.1)
    rw [← hu_lift_mono, hu_eq_v, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hv_weak'
    intro f
    simpa only [ContinuousLinearMap.comp_apply, mono_clm, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk] using hv_weak' (f.comp mono_clm)
  have hcompJ₀ := isCompactOperator_harmonicToLpQCLM (E := E) hs₀ hq₀.1.le hq₀.2
  obtain ⟨K₁, hK₁, hsub₁⟩ := hcompJ₀.image_closedBall_subset_compact (2 * ‖J₀‖)
  obtain ⟨y₁, _, ψ₄, hψ₄, hy₁_lim⟩ := hK₁.tendsto_subseq fun m ↦
    hsub₁ ⟨u_tilde (ψ m),
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hu_tilde_bd (ψ m)), rfl⟩
  obtain ⟨y₂, _, ψ₅, hψ₅, hy₂_lim⟩ := hK₁.tendsto_subseq fun k ↦
    hsub₁ ⟨v_tilde (ψ (ψ₄ k)),
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hv_tilde_bd (ψ (ψ₄ k))), rfl⟩
  have hy₁_eq : y₁ = J₀ u_star :=
    eq_clm_of_weak_of_strong J₀ (hu_weak'.comp (hψ₄.comp hψ₅).tendsto_atTop)
      (hy₁_lim.comp hψ₅.tendsto_atTop)
  have hy₂_eq : y₂ = J₀ u_star :=
    eq_clm_of_weak_of_strong J₀ (hv_tilde_weak.comp (hψ₄.comp hψ₅).tendsto_atTop) hy₂_lim
  have hdiff_lim : Tendsto (fun k ↦
      ‖J₀ (u_tilde (ψ (ψ₄ (ψ₅ k)))) - J₀ (v_tilde (ψ (ψ₄ (ψ₅ k))))‖) atTop (𝓝 0) := by
    have hsub : Tendsto (fun k ↦
        J₀ (u_tilde (ψ (ψ₄ (ψ₅ k)))) - J₀ (v_tilde (ψ (ψ₄ (ψ₅ k))))) atTop (𝓝 (y₁ - y₂)) :=
      (hy₁_lim.comp hψ₅.tendsto_atTop).sub hy₂_lim
    rw [hy₁_eq, hy₂_eq, sub_self] at hsub
    simpa only [norm_zero] using hsub.norm
  obtain ⟨k, hk⟩ := (hdiff_lim.eventually (gt_mem_nhds (half_pos hε))).exists
  have heq_res : J₀ (u_tilde (ψ (ψ₄ (ψ₅ k)))) - J₀ (v_tilde (ψ (ψ₄ (ψ₅ k)))) =
      (harmonicResolventLpQ E (s_seq (ψ (ψ₄ (ψ₅ k)))) q - harmonicResolventLpQ E s₁ q)
        (g_seq (ψ (ψ₄ (ψ₅ k)))) := by
    let idx := ψ (ψ₄ (ψ₅ k))
    change J₀ (harmonicMono hs₀ (hs_mem idx).1 (u_seq idx)) -
        J₀ (harmonicMono hs₀ hs₁_mem.1 (v_seq idx)) = _
    rw [sub_apply,
      harmonicResolventLpQ_eq (hs_pos idx) (hq_n idx),
      harmonicResolventLpQ_eq hs₁_pos hq₁]
    change _ = harmonicToLpQCLM (hs_pos idx) (hq_n idx).1.le (hq_n idx).2 (u_seq idx) -
      harmonicToLpQCLM hs₁_pos hq₁.1.le hq₁.2 (v_seq idx)
    rw [harmonicToLpQCLM_harmonicMono hs₀ (hs_mem idx).1,
      harmonicToLpQCLM_harmonicMono hs₀ hs₁_mem.1]
  have hbad := hg_diff (ψ (ψ₄ (ψ₅ k)))
  rw [← heq_res] at hbad
  linarith

private theorem continuousOn_harmonicResolventLpQ_witness :
    ∃ (q : ℝ) (_ : Fact (1 ≤ ENNReal.ofReal q))
      (_ : Fact (1 ≤ ENNReal.ofReal (conjPowerExp q))),
      ContinuousOn (fun s ↦ harmonicResolventLpQ ℝ s q) (Icc (1 / 2 : ℝ) 1) := by
  have h1 : Fact (1 ≤ ENNReal.ofReal (3 : ℝ)) := ⟨by norm_num⟩
  have h2 : Fact (1 ≤ ENNReal.ofReal (conjPowerExp (3 : ℝ))) :=
    fact_one_le_conjPowerExp (by norm_num)
  have hsub : IsHarmonicSobolevSubcritical ℝ (1 / 2 : ℝ) 3 := by
    refine ⟨by norm_num, ?_⟩
    simp [Module.finrank_self]
  exact ⟨3, h1, h2, continuousOn_harmonicResolventLpQ (E := ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) hsub⟩

end ResolventNormContinuity

end PaperLib.RealFracSobolev
