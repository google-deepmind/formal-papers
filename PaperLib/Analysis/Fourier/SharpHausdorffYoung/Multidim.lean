/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.SharpHausdorffYoung.GaussianHypercontractivity
public import Mathlib.LinearAlgebra.Matrix.ToLin

import PaperLib.MeasureTheory.Integral.SharpYoung.Tensor
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Slice
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.HausdorffYoung
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Multidimensional Babenko–Beckner Sharp Hausdorff–Young Inequality

This module extends the one-dimensional Babenko–Beckner sharp Hausdorff–Young inequality from
`PaperLib.Analysis.Fourier.SharpHausdorffYoung.GaussianHypercontractivity` to multidimensional
Euclidean spaces `EuclideanSpace ℝ (Fin d)`, coordinate spaces `Fin d → ℝ`, and arbitrary
finite-dimensional real inner product spaces `E`.

For every dimension $d \in \mathbb{N}$, every exponent $1 \le p \le 2$ with Hölder conjugate
$p' = p / (p - 1)$, and every $f \in L^p(\mathbb{R}^d, \mathbb{C})$,

$$\|\mathcal{F} f\|_{L^{p'}(\mathbb{R}^d)} \le C_p^d \|f\|_{L^p(\mathbb{R}^d)},$$

where $C_p = \mathrm{becknerYoungConst}(p) = \bigl(p^{1/p} / (p')^{1/p'}\bigr)^{1/2} \le 1$ (with
$C_p^d < 1$ for $1 < p < 2$ and $d \ge 1$), and equality holds on the $d$-dimensional centered
Gaussian $x \mapsto e^{-\pi \|x\|^2}$.

The inductive step from $d$ to $d + 1$ splits $\mathbb{R}^{d+1}$ via
`EuclideanSpace.consEquivL`, factors the Schwartz Fourier transform into a one-dimensional
transform composed with a $d$-dimensional slice transform via Fubini's theorem, applies the 1D
Babenko–Beckner inequality, exchanges the $L^{p'}$ and $L^p$ norms via Minkowski's integral
inequality (`MeasureTheory.lintegral_rpow_lintegral_le` with $r = p' / p \ge 1$), and invokes the
$d$-dimensional induction hypothesis before extending to $L^p$ by Schwartz density.

## Main declarations

* `MeasureTheory.norm_fourierTransformLp_euclidean_le_becknerYoungConst`,
  `MeasureTheory.eLpNorm_fourierTransformLp_euclidean_le_becknerYoungConst`: sharp Babenko–Beckner
  inequality for `MeasureTheory.fourierTransformLp` on `EuclideanSpace ℝ (Fin d)`.
* `MeasureTheory.Integrable.eLpNorm_fourier_euclidean_le_becknerYoungConst`: sharp Babenko–Beckner
  inequality for the Fourier integral of integrable functions on `EuclideanSpace ℝ (Fin d)`.
* `MeasureTheory.norm_fourierTransformLp_le_becknerYoungConst`,
  `MeasureTheory.eLpNorm_fourierTransformLp_le_becknerYoungConst`,
  `MeasureTheory.Integrable.eLpNorm_fourier_le_becknerYoungConst`: coordinate-free versions on any
  finite-dimensional real inner product space `E` with exponent `Module.finrank ℝ E`.
* `MeasureTheory.fourierTransformPiLp`,
  `MeasureTheory.norm_fourierTransformPiLp_le_becknerYoungConst`,
  `MeasureTheory.eLpNorm_fourierTransformPiLp_le_becknerYoungConst`,
  `MeasureTheory.Integrable.eLpNorm_vectorFourier_pi_le_becknerYoungConst`: coordinate-space
  counterparts on `Fin d → ℝ` (which carries the `L^∞` product norm rather than an inner product).
* `MeasureTheory.eLpNorm_fourier_gaussian_pi_euclidean_eq`: exact $d$-dimensional Gaussian
  extremizer witness for $x \mapsto e^{-\pi \|x\|^2}$ on `EuclideanSpace ℝ (Fin d)`.

## References

* Bivek Gupta, Amit K. Verma, *Short time quaternion quadratic phase Fourier transform and its
  uncertainty principles*, arXiv:2204.09017 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace SchwartzMap BigOperators

/-! ### Section 1: Exponent and Beckner Constant Helpers -/

private lemma becknerYoungConst_nonneg_of_le_two {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    0 ≤ becknerYoungConst p := by
  rcases hp1.eq_or_lt with rfl | hp1'
  · rw [becknerYoungConst_one]
    exact zero_le_one
  · exact (becknerYoungConst_pos hp1').le

private lemma becknerYoungConst_pow_pos {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) (d : ℕ) :
    0 < becknerYoungConst p.toReal ^ d := by
  have h1 : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono (hp₂.trans_lt ENNReal.ofNat_lt_top).ne hp₁
  refine pow_pos ?_ d
  rcases h1.eq_or_lt with h | h
  · rw [← h, becknerYoungConst_one]
    exact one_pos
  · exact becknerYoungConst_pos h

private lemma becknerYoungConst_pow_nonneg {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) (d : ℕ) :
    0 ≤ becknerYoungConst p.toReal ^ d :=
  (becknerYoungConst_pow_pos hp₁ hp₂ d).le

private lemma toReal_le_conjExponent_toReal {p : ℝ≥0∞} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    p.toReal ≤ p.conjExponent.toReal := by
  have hp_ne_top : p ≠ ∞ := (hp2.trans_lt ENNReal.ofNat_lt_top).ne
  have hp_real_1 : 1 < p.toReal := by
    have : (1 : ℝ≥0∞).toReal < p.toReal := ENNReal.toReal_strict_mono hp_ne_top hp1
    simpa using this
  have hp_real_2 : p.toReal ≤ 2 := by
    have : p.toReal ≤ (2 : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.ofNat_ne_top hp2
    simpa using this
  have : Fact (1 ≤ p) := ⟨hp1.le⟩
  have hconj : p.toReal.HolderConjugate p.conjExponent.toReal :=
    ENNReal.HolderConjugate.toReal hp_real_1
  rw [hconj.conjugate_eq, le_div_iff₀ (sub_pos.mpr hp_real_1)]
  nlinarith

private lemma eLpNorm_le_of_opNorm_le_becknerYoungConst_pow {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp₂ : p ≤ 2) (d : ℕ)
    (T : Lp ℂ p μ →L[ℂ] Lp ℂ p.conjExponent ν)
    (hT : ‖T‖ ≤ becknerYoungConst p.toReal ^ d) (f : Lp ℂ p μ) :
    eLpNorm (T f) p.conjExponent ν ≤
      ENNReal.ofReal (becknerYoungConst p.toReal ^ d) * eLpNorm f p μ := by
  have hC_nn : 0 ≤ becknerYoungConst p.toReal ^ d :=
    becknerYoungConst_pow_nonneg hp.out hp₂ d
  have hnorm : ‖T f‖ ≤ becknerYoungConst p.toReal ^ d * ‖f‖ :=
    (ContinuousLinearMap.le_opNorm T f).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg f))
  rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal hC_nn, ← ENNReal.toReal_mul] at hnorm
  refine (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _) ?_).mp hnorm
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)

private lemma eLpNorm_of_ae_fourierTransform_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) (d : ℕ)
    (g : Lp ℂ p μ → Lp ℂ p.conjExponent μ)
    (hg_eLp : ∀ u : Lp ℂ p μ,
      eLpNorm (g u) p.conjExponent μ ≤
        ENNReal.ofReal (becknerYoungConst p.toReal ^ d) * eLpNorm u p μ)
    {f F : α → ℂ} (hfp_ae : ∀ hfp : MemLp f p μ, (g (hfp.toLp f) : α → ℂ) =ᵐ[μ] F) :
    eLpNorm F p.conjExponent μ ≤
      ENNReal.ofReal (becknerYoungConst p.toReal ^ d) * eLpNorm f p μ := by
  by_cases htop : eLpNorm f p μ = ∞
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (becknerYoungConst_pow_pos hp₁ hp₂ d)).ne']
    exact le_top
  · have hfp : MemLp f p μ :=
      (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp₁)).mpr (lt_top_iff_ne_top.mpr htop)
    rw [← eLpNorm_congr_ae (hfp_ae hfp), ← eLpNorm_congr_ae hfp.coeFn_toLp]
    exact hg_eLp (hfp.toLp f)

/-! ### Section 2: Schwartz Slicing and Inductive Step on `EuclideanSpace ℝ (Fin d)` -/

private lemma inner_consEquivL {d : ℕ} (t η : ℝ) (u ζ : EuclideanSpace ℝ (Fin d)) :
    ⟪EuclideanSpace.consEquivL ℝ d (t, u), EuclideanSpace.consEquivL ℝ d (η, ζ)⟫ =
      t * η + ⟪u, ζ⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
    EuclideanSpace.consEquivL_apply_zero, EuclideanSpace.consEquivL_apply_succ]
  ring

private lemma norm_sliceRight_le_integrablePower {d : ℕ}
    (ψ : 𝓢(ℝ × EuclideanSpace ℝ (Fin d), ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (u : EuclideanSpace ℝ (Fin d)),
      ‖ψ (t, u)‖ ≤
        C * (1 + ‖u‖) ^ (-((volume : Measure (EuclideanSpace ℝ (Fin d))).integrablePower : ℝ)) := by
  let K : ℕ := (volume : Measure (EuclideanSpace ℝ (Fin d))).integrablePower
  let S : ℝ := (Finset.Iic (K, 0)).sup (fun n ↦ SchwartzMap.seminorm ℂ n.1 n.2) ψ
  refine ⟨2 ^ K * S, mul_nonneg (by positivity) (apply_nonneg _ _), fun t u ↦ ?_⟩
  have hdecay : (1 + ‖(t, u)‖) ^ K * ‖ψ (t, u)‖ ≤ 2 ^ K * S := by
    simpa [S] using ψ.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (K, 0)) le_rfl le_rfl (t, u)
  have hu_le : (1 + ‖u‖) ^ K * ‖ψ (t, u)‖ ≤ 2 ^ K * S := by
    refine le_trans ?_ hdecay
    gcongr
    exact norm_snd_le (t, u)
  have hu_pos : 0 < 1 + ‖u‖ := by positivity
  change ‖ψ (t, u)‖ ≤ 2 ^ K * S * (1 + ‖u‖) ^ (-(K : ℝ))
  rw [Real.rpow_neg hu_pos.le, Real.rpow_natCast, le_mul_inv_iff₀ (pow_pos hu_pos K)]
  linarith [mul_comm ((1 + ‖u‖) ^ K) ‖ψ (t, u)‖]

private lemma continuous_fourier_sliceRight {d : ℕ}
    (ψ : 𝓢(ℝ × EuclideanSpace ℝ (Fin d), ℂ)) :
    Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
      𝓕 (SchwartzMap.sliceRightCLM ℂ z.1 ψ) z.2) := by
  obtain ⟨C, -, hC⟩ := norm_sliceRight_le_integrablePower ψ
  let K : ℕ := (volume : Measure (EuclideanSpace ℝ (Fin d))).integrablePower
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ C * (1 + ‖u‖) ^ (-(K : ℝ))
  have hbound_int : Integrable bound volume :=
    (Measure.integrable_pow_neg_integrablePower volume).const_mul C
  have hF_eq : (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
      𝓕 (SchwartzMap.sliceRightCLM ℂ z.1 ψ) z.2) =
      fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ∫ u : EuclideanSpace ℝ (Fin d), (Real.fourierChar (-⟪u, z.2⟫) : ℂ) * ψ (z.1, u) := by
    funext z
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [Circle.smul_def, smul_eq_mul, SchwartzMap.sliceRightCLM_apply]
  rw [hF_eq]
  refine continuous_of_dominated
    (F := fun (z : ℝ × EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) ↦
      (Real.fourierChar (-⟪u, z.2⟫) : ℂ) * ψ (z.1, u))
    (bound := bound) ?_ ?_ hbound_int ?_
  · intro z
    exact ((continuous_subtypeVal.comp
      (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg)).mul
      (ψ.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · intro z
    refine ae_of_all _ fun u ↦ ?_
    rw [norm_mul, Circle.norm_coe, one_mul]
    exact hC z.1 u
  · refine ae_of_all _ fun u ↦ ?_
    exact (continuous_subtypeVal.comp
      (Real.continuous_fourierChar.comp (continuous_const.inner continuous_snd).neg)).mul
      (ψ.continuous.comp (continuous_fst.prodMk continuous_const))

private lemma integrable_fourier_sliceRight {d : ℕ}
    (ψ : 𝓢(ℝ × EuclideanSpace ℝ (Fin d), ℂ)) (ζ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun t : ℝ ↦ 𝓕 (SchwartzMap.sliceRightCLM ℂ t ψ) ζ) volume := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ 𝓕 (SchwartzMap.sliceRightCLM ℂ t ψ) ζ) volume :=
    ((continuous_fourier_sliceRight ψ).comp
      (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hint_norm : Integrable (fun t : ℝ ↦ ∫ u : EuclideanSpace ℝ (Fin d), ‖ψ (t, u)‖) volume := by
    have hψ_int : Integrable (ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℂ) (volume.prod volume) := by
      simpa only [Measure.volume_eq_prod] using ψ.integrable
    exact hψ_int.integral_norm_prod_left
  refine hint_norm.mono' hmeas (ae_of_all _ fun t ↦ ?_)
  rw [SchwartzMap.fourier_coe]
  refine (Real.norm_fourier_le_integral_norm (SchwartzMap.sliceRightCLM ℂ t ψ) ζ).trans_eq ?_
  exact integral_congr_ae (ae_of_all _ fun u ↦ by dsimp only; rw [SchwartzMap.sliceRightCLM_apply])

private lemma fourier_schwartz_consEquivL {d : ℕ}
    (φ : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) (η : ℝ) (ζ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) (EuclideanSpace.consEquivL ℝ d (η, ζ)) =
      𝓕 (fun t : ℝ ↦ 𝓕 (SchwartzMap.sliceRightCLM ℂ t
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (EuclideanSpace.consEquivL ℝ d) φ)) ζ) η := by
  let e := EuclideanSpace.consEquivL ℝ d
  let ψ : 𝓢(ℝ × EuclideanSpace ℝ (Fin d), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e φ
  have hmp : MeasurePreserving e volume volume := EuclideanSpace.measurePreserving_consEquivL d
  rw [Real.fourier_eq, ← hmp.integral_comp e.toHomeomorph.measurableEmbedding
    (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ Real.fourierChar (-⟪v, e (η, ζ)⟫) • φ v)]
  have hint : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
      Real.fourierChar (-⟪e z, e (η, ζ)⟫) • ψ z) (volume.prod volume) := by
    have hψ_int : Integrable (ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℂ) (volume.prod volume) := by
      simpa only [Measure.volume_eq_prod] using ψ.integrable
    refine hψ_int.norm.mono' ?_ (ae_of_all _ fun z ↦ ?_)
    · simp_rw [Circle.smul_def, smul_eq_mul]
      exact ((continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
        ((e.continuous.inner continuous_const).neg))).mul ψ.continuous).aestronglyMeasurable
    · rw [Circle.norm_smul]
  have hpoint : (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
      Real.fourierChar (-⟪e z, e (η, ζ)⟫) • φ (e z)) =
      fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
        Real.fourierChar (-⟪e z, e (η, ζ)⟫) • ψ z := rfl
  rw [hpoint, Measure.volume_eq_prod, integral_prod _ hint, Real.fourier_eq]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  have hinner_eq : ∀ u : EuclideanSpace ℝ (Fin d),
      Real.fourierChar (-⟪e (t, u), e (η, ζ)⟫) • ψ (t, u) =
        (Real.fourierChar (-⟪t, η⟫) : ℂ) *
          (Real.fourierChar (-⟪u, ζ⟫) • (SchwartzMap.sliceRightCLM ℂ t ψ) u) := by
    intro u
    rw [inner_consEquivL t η u ζ, mul_comm t η, neg_add, AddChar.map_add_eq_mul,
      mul_smul, Circle.smul_def, smul_eq_mul, SchwartzMap.sliceRightCLM_apply]
    rfl
  simp_rw [hinner_eq, integral_const_mul, SchwartzMap.fourier_coe, Real.fourier_eq,
    Circle.smul_def, smul_eq_mul]
  rfl

private lemma volume_univ_euclidean_zero :
    (volume : Measure (EuclideanSpace ℝ (Fin 0))) Set.univ = 1 := by
  have hmp := PiLp.volume_preserving_toLp (Fin 0)
  rw [← hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet, Set.preimage_univ]
  change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1
  rw [Measure.pi_univ]
  exact Finset.prod_eq_one fun i _ ↦ Fin.elim0 i

private lemma eLpNorm_fourier_schwartz_euclidean_le (d : ℕ) {p : ℝ≥0∞}
    (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    eLpNorm (𝓕 (φ : EuclideanSpace ℝ (Fin d) → ℂ)) p.conjExponent volume ≤
      ENNReal.ofReal (becknerYoungConst p.toReal ^ d) *
        eLpNorm (φ : EuclideanSpace ℝ (Fin d) → ℂ) p volume := by
  rcases hp₁.eq_or_lt with rfl | hp1
  · simp only [ENNReal.toReal_one, becknerYoungConst_one, one_pow, ENNReal.ofReal_one, one_mul]
    exact Integrable.eLpNorm_fourier_le φ.integrable le_rfl hp₂
  have : Fact (1 ≤ p) := ⟨hp₁⟩
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp_ne_top : p ≠ ∞ := (hp₂.trans_lt ENNReal.ofNat_lt_top).ne
  have hp_real_1 : 1 < p.toReal := by
    have : (1 : ℝ≥0∞).toReal < p.toReal := ENNReal.toReal_strict_mono hp_ne_top hp1
    simpa using this
  have hp_real_pos : 0 < p.toReal := zero_lt_one.trans hp_real_1
  let q : ℝ≥0∞ := p.conjExponent
  have hq_ne_zero : q ≠ 0 := (zero_lt_one.trans_le le_self_add).ne'
  have hq_ne_top : q ≠ ∞ :=
    (ENNReal.HolderConjugate.lt_top_iff_one_lt p.conjExponent p |>.mpr hp1).ne
  have hq_real_pos : 0 < q.toReal := ENNReal.toReal_pos hq_ne_zero hq_ne_top
  have hC_nn : 0 ≤ becknerYoungConst p.toReal := (becknerYoungConst_pos hp_real_1).le
  induction d with
  | zero =>
    simp only [pow_zero, ENNReal.ofReal_one, one_mul]
    have hF0 : 𝓕 (φ : EuclideanSpace ℝ (Fin 0) → ℂ) = φ := by
      funext ξ
      rw [Real.fourier_eq]
      have hcongr : (fun v : EuclideanSpace ℝ (Fin 0) ↦
          Real.fourierChar (-⟪v, ξ⟫) • φ v) = fun _ ↦ φ 0 := by
        funext v
        rw [Subsingleton.elim v 0, Subsingleton.elim ξ 0, inner_zero_right, neg_zero,
          AddChar.map_zero_eq_one, one_smul]
      rw [hcongr, integral_const, measureReal_def, volume_univ_euclidean_zero,
        ENNReal.toReal_one, one_smul, Subsingleton.elim ξ 0]
    have heLp_const : ∀ (s : ℝ≥0∞), s ≠ 0 → s ≠ ∞ → 0 < s.toReal →
        eLpNorm (φ : EuclideanSpace ℝ (Fin 0) → ℂ) s volume = ‖φ 0‖ₑ := fun s hs0 hst hsr ↦ by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hs0 hst φ.continuous.aestronglyMeasurable]
      have hc : (fun x : EuclideanSpace ℝ (Fin 0) ↦ ‖φ x‖ₑ ^ s.toReal) =
          fun _ ↦ ‖φ 0‖ₑ ^ s.toReal :=
        funext fun x ↦ by rw [Subsingleton.elim x 0]
      rw [hc, lintegral_const, volume_univ_euclidean_zero, mul_one, ← ENNReal.rpow_mul,
        mul_one_div_cancel hsr.ne', ENNReal.rpow_one]
    rw [hF0, heLp_const q hq_ne_zero hq_ne_top hq_real_pos,
      heLp_const p hp_ne_zero hp_ne_top hp_real_pos]
  | succ d ih =>
    let e := EuclideanSpace.consEquivL ℝ d
    let ψ : 𝓢(ℝ × EuclideanSpace ℝ (Fin d), ℂ) :=
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e φ
    let g : ℝ × EuclideanSpace ℝ (Fin d) → ℂ :=
      fun z ↦ 𝓕 (SchwartzMap.sliceRightCLM ℂ z.1 ψ) z.2
    let r : ℝ := q.toReal / p.toReal
    have hr : 1 ≤ r := (one_le_div hp_real_pos).mpr (toReal_le_conjExponent_toReal hp1 hp₂)
    let F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun z ↦ ‖g z‖ₑ ^ p.toReal
    have hF_meas : Measurable F :=
      ((continuous_eNorm.comp (continuous_fourier_sliceRight ψ)).measurable).pow_const p.toReal
    let C : ℝ≥0∞ := ENNReal.ofReal (becknerYoungConst p.toReal)
    have hmp : MeasurePreserving e volume volume := EuclideanSpace.measurePreserving_consEquivL d
    have hFφ_cont : Continuous (𝓕 (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) :=
      Integrable.continuous_fourier φ.integrable
    have hslice_1d : ∀ ζ : EuclideanSpace ℝ (Fin d),
        ∫⁻ η : ℝ, ‖𝓕 (fun t : ℝ ↦ g (t, ζ)) η‖ₑ ^ q.toReal ≤
          C ^ q.toReal * (∫⁻ t : ℝ, F (t, ζ)) ^ r := fun ζ ↦ by
      have hg_int : Integrable (fun t : ℝ ↦ g (t, ζ)) volume :=
        integrable_fourier_sliceRight ψ ζ
      have hg_meas : AEStronglyMeasurable (fun t : ℝ ↦ g (t, ζ)) volume :=
        hg_int.aestronglyMeasurable
      have h1d := hg_int.eLpNorm_fourier_oneDim_le_becknerYoungConst hp₁ hp₂
      change eLpNorm (𝓕 (fun t : ℝ ↦ g (t, ζ))) q volume ≤
        C * eLpNorm (fun t : ℝ ↦ g (t, ζ)) p volume at h1d
      have h1d_pow := ENNReal.rpow_le_rpow h1d hq_real_pos.le
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne_zero hq_ne_top
          (Integrable.continuous_fourier hg_int).aestronglyMeasurable,
        ← ENNReal.rpow_mul, one_div_mul_cancel hq_real_pos.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ hq_real_pos.le,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_ne_top hg_meas,
        ← ENNReal.rpow_mul, one_div_mul_eq_div] at h1d_pow
      exact h1d_pow
    have hmink := lintegral_rpow_lintegral_le (μ := volume) (ν := volume) hr hF_meas
    have hih_step : ∫⁻ t : ℝ, (∫⁻ ζ : EuclideanSpace ℝ (Fin d), F (t, ζ) ^ r) ^ (1 / r) ≤
        (C ^ d) ^ p.toReal *
          ∫⁻ t : ℝ, ∫⁻ u : EuclideanSpace ℝ (Fin d), ‖ψ (t, u)‖ₑ ^ p.toReal := by
      have hψ_meas :
          Measurable (fun t : ℝ ↦ ∫⁻ u : EuclideanSpace ℝ (Fin d), ‖ψ (t, u)‖ₑ ^ p.toReal) :=
        ((continuous_eNorm.comp ψ.continuous).measurable.pow_const p.toReal).lintegral_prod_right'
      rw [← lintegral_const_mul _ hψ_meas]
      refine lintegral_mono fun t ↦ ?_
      let ψt : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := SchwartzMap.sliceRightCLM ℂ t ψ
      have hih_t := ih ψt
      change eLpNorm (𝓕 (ψt : EuclideanSpace ℝ (Fin d) → ℂ)) q volume ≤
        ENNReal.ofReal (becknerYoungConst p.toReal ^ d) *
          eLpNorm (ψt : EuclideanSpace ℝ (Fin d) → ℂ) p volume at hih_t
      rw [ENNReal.ofReal_pow hC_nn] at hih_t
      have hih_pow := ENNReal.rpow_le_rpow hih_t hp_real_pos.le
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne_zero hq_ne_top
          (Integrable.continuous_fourier ψt.integrable).aestronglyMeasurable,
        ← ENNReal.rpow_mul,
        ENNReal.mul_rpow_of_nonneg _ _ hp_real_pos.le,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_ne_top
          ψt.continuous.aestronglyMeasurable,
        ← ENNReal.rpow_mul, one_div_mul_cancel hp_real_pos.ne', ENNReal.rpow_one] at hih_pow
      have hFr : ∀ ζ : EuclideanSpace ℝ (Fin d), F (t, ζ) ^ r = ‖𝓕 (ψt : _ → ℂ) ζ‖ₑ ^ q.toReal :=
        fun ζ ↦ by
          dsimp only [F, g, ψt, r]
          rw [SchwartzMap.fourier_coe, ← ENNReal.rpow_mul, mul_div_cancel₀ _ hp_real_pos.ne']
      have hψt_norm : (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖ψt x‖ₑ ^ p.toReal) =
          ∫⁻ u : EuclideanSpace ℝ (Fin d), ‖ψ (t, u)‖ₑ ^ p.toReal := by
        simp_rw [ψt, SchwartzMap.sliceRightCLM_apply]
      have hexp : 1 / r = 1 / q.toReal * p.toReal := by
        dsimp only [r]
        field_simp [hp_real_pos.ne', hq_real_pos.ne']
      simp_rw [hFr]
      rw [hexp, ← hψt_norm]
      exact hih_pow
    have hlhs_eq : ∫⁻ ξ : EuclideanSpace ℝ (Fin (d + 1)), ‖𝓕 (φ : _ → ℂ) ξ‖ₑ ^ q.toReal =
        ∫⁻ ζ : EuclideanSpace ℝ (Fin d), ∫⁻ η : ℝ, ‖𝓕 (fun t : ℝ ↦ g (t, ζ)) η‖ₑ ^ q.toReal := by
      have hm :
          Measurable (fun ξ : EuclideanSpace ℝ (Fin (d + 1)) ↦ ‖𝓕 (φ : _ → ℂ) ξ‖ₑ ^ q.toReal) :=
        ((continuous_eNorm.comp hFφ_cont).measurable).pow_const q.toReal
      rw [← hmp.lintegral_comp hm, Measure.volume_eq_prod]
      have hfun : (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖𝓕 (φ : _ → ℂ) (e z)‖ₑ ^ q.toReal) =
          fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖𝓕 (fun t : ℝ ↦ g (t, z.2)) z.1‖ₑ ^ q.toReal :=
        funext fun z ↦ by rw [fourier_schwartz_consEquivL φ z.1 z.2]
      have hm2 : Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
          ‖𝓕 (fun t : ℝ ↦ g (t, z.2)) z.1‖ₑ ^ q.toReal) := by
        rw [← hfun]
        exact hm.comp e.continuous.measurable
      rw [hfun, lintegral_prod_symm _ hm2.aemeasurable]
    have hrhs_eq : ∫⁻ t : ℝ, ∫⁻ u : EuclideanSpace ℝ (Fin d), ‖ψ (t, u)‖ₑ ^ p.toReal =
        ∫⁻ x : EuclideanSpace ℝ (Fin (d + 1)), ‖φ x‖ₑ ^ p.toReal := by
      have hm : Measurable (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ ‖φ x‖ₑ ^ p.toReal) :=
        ((continuous_eNorm.comp φ.continuous).measurable).pow_const p.toReal
      have hmψ : Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖ψ z‖ₑ ^ p.toReal) :=
        hm.comp e.continuous.measurable
      rw [← lintegral_prod _ hmψ.aemeasurable, ← Measure.volume_eq_prod]
      exact hmp.lintegral_comp hm
    have hg_int_meas : Measurable (fun ζ : EuclideanSpace ℝ (Fin d) ↦ (∫⁻ t : ℝ, F (t, ζ)) ^ r) :=
      (hF_meas.lintegral_prod_left').pow_const r
    have hq_split : 1 / q.toReal = (1 / r) * (1 / p.toReal) := by
      dsimp only [r]
      field_simp [hp_real_pos.ne', hq_real_pos.ne']
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne_zero hq_ne_top hFφ_cont.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_ne_top φ.continuous.aestronglyMeasurable,
      ENNReal.ofReal_pow hC_nn, hlhs_eq]
    calc (∫⁻ ζ : EuclideanSpace ℝ (Fin d), ∫⁻ η : ℝ, ‖𝓕 (fun t : ℝ ↦ g (t, ζ)) η‖ₑ ^ q.toReal) ^
          (1 / q.toReal)
        ≤ (∫⁻ ζ : EuclideanSpace ℝ (Fin d), C ^ q.toReal * (∫⁻ t : ℝ, F (t, ζ)) ^ r) ^
            (1 / q.toReal) :=
          ENNReal.rpow_le_rpow (lintegral_mono hslice_1d) (div_pos zero_lt_one hq_real_pos).le
      _ = C * (∫⁻ ζ : EuclideanSpace ℝ (Fin d), (∫⁻ t : ℝ, F (t, ζ)) ^ r) ^ (1 / q.toReal) := by
          rw [lintegral_const_mul _ hg_int_meas,
            ENNReal.mul_rpow_of_nonneg _ _ (div_pos zero_lt_one hq_real_pos).le,
            ← ENNReal.rpow_mul, mul_one_div_cancel hq_real_pos.ne', ENNReal.rpow_one]
      _ = C * ((∫⁻ ζ : EuclideanSpace ℝ (Fin d), (∫⁻ t : ℝ, F (t, ζ)) ^ r) ^ (1 / r)) ^
            (1 / p.toReal) := by
          rw [hq_split, ENNReal.rpow_mul]
      _ ≤ C * (∫⁻ t : ℝ, (∫⁻ ζ : EuclideanSpace ℝ (Fin d), F (t, ζ) ^ r) ^ (1 / r)) ^
            (1 / p.toReal) :=
          mul_le_mul_right (ENNReal.rpow_le_rpow hmink (div_pos zero_lt_one hp_real_pos).le) C
      _ ≤ C * ((C ^ d) ^ p.toReal *
            ∫⁻ t : ℝ, ∫⁻ u : EuclideanSpace ℝ (Fin d), ‖ψ (t, u)‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
          mul_le_mul_right (ENNReal.rpow_le_rpow hih_step (div_pos zero_lt_one hp_real_pos).le) C
      _ = C ^ (d + 1) * (∫⁻ x : EuclideanSpace ℝ (Fin (d + 1)), ‖φ x‖ₑ ^ p.toReal) ^
            (1 / p.toReal) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (div_pos zero_lt_one hp_real_pos).le,
            ← ENNReal.rpow_mul, mul_one_div_cancel hp_real_pos.ne', ENNReal.rpow_one,
            hrhs_eq, ← mul_assoc, pow_succ']

/-! ### Section 3: Babenko–Beckner on `EuclideanSpace ℝ (Fin d)` and General `E` -/

/-- **Coordinate-free Babenko–Beckner sharp Hausdorff–Young inequality (operator norm)**: on any
finite-dimensional real inner product space `E`, for `1 ≤ p ≤ 2`,
`‖fourierTransformLp E p hp₂‖ ≤ becknerYoungConst p.toReal ^ Module.finrank ℝ E`. -/
theorem norm_fourierTransformLp_le_becknerYoungConst {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp₂ : p ≤ 2) :
    ‖fourierTransformLp E p hp₂‖ ≤ becknerYoungConst p.toReal ^ Module.finrank ℝ E := by
  let d : ℕ := Module.finrank ℝ E
  let Ψ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] E := (stdOrthonormalBasis ℝ E).repr.symm
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
  have hq_ne_zero : p.conjExponent ≠ 0 := (zero_lt_one.trans_le le_self_add).ne'
  have hp_ne_top : p ≠ ∞ := (hp₂.trans_lt ENNReal.ofNat_lt_top).ne
  have hC_nn : 0 ≤ becknerYoungConst p.toReal ^ d :=
    becknerYoungConst_pow_nonneg hp.out hp₂ d
  have hdense : DenseRange (SchwartzMap.toLpCLM ℂ (E := E) ℂ p volume) :=
    SchwartzMap.denseRange_toLpCLM hp_ne_top
  refine ContinuousLinearMap.opNorm_le_bound _ hC_nn fun u ↦ ?_
  refine hdense.induction (fun v hv ↦ ?_)
    (isClosed_le (fourierTransformLp E p hp₂).continuous.norm
      (continuous_const.mul continuous_norm)) u
  rcases hv with ⟨φ, rfl⟩
  let ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ Ψ.toContinuousLinearEquiv φ
  have hFψ : 𝓕 (ψ : EuclideanSpace ℝ (Fin d) → ℂ) = 𝓕 (φ : E → ℂ) ∘ Ψ :=
    funext fun ζ ↦ Real.fourier_comp_linearIsometry Ψ φ ζ
  have heLp_F : eLpNorm (𝓕 (φ : E → ℂ)) p.conjExponent volume =
      eLpNorm (𝓕 (ψ : EuclideanSpace ℝ (Fin d) → ℂ)) p.conjExponent volume := by
    rw [hFψ]
    exact (eLpNorm_comp_measurePreserving
      (Integrable.continuous_fourier φ.integrable).aestronglyMeasurable Ψ.measurePreserving).symm
  have heLp_φ : eLpNorm (φ : E → ℂ) p volume =
      eLpNorm (ψ : EuclideanSpace ℝ (Fin d) → ℂ) p volume :=
    (eLpNorm_comp_measurePreserving φ.continuous.aestronglyMeasurable Ψ.measurePreserving).symm
  rw [SchwartzMap.toLpCLM_apply, fourierTransformLp_toLp_schwartz hp₂ φ, Lp.norm_def, Lp.norm_def,
    ← ENNReal.toReal_ofReal hC_nn, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) ?_
  rw [eLpNorm_congr_ae (SchwartzMap.coeFn_toLp (𝓕 φ) hq_ne_zero volume),
    eLpNorm_congr_ae (ae_of_all _ fun ξ ↦ congrFun (SchwartzMap.fourier_coe φ) ξ),
    eLpNorm_congr_ae (SchwartzMap.coeFn_toLp φ hp_ne_zero volume), heLp_F, heLp_φ]
  exact eLpNorm_fourier_schwartz_euclidean_le d hp.out hp₂ ψ

/-- **Coordinate-free Babenko–Beckner sharp Hausdorff–Young inequality (`eLpNorm` on `Lp`)**: on
any finite-dimensional real inner product space `E`, for `1 ≤ p ≤ 2` and `f ∈ L^p(E)`,
`eLpNorm (fourierTransformLp E p hp₂ f) p.conjExponent volume ≤`
`ENNReal.ofReal (becknerYoungConst p.toReal ^ Module.finrank ℝ E) * eLpNorm f p volume`. -/
theorem eLpNorm_fourierTransformLp_le_becknerYoungConst {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp₂ : p ≤ 2) (f : Lp ℂ p (volume : Measure E)) :
    eLpNorm (fourierTransformLp E p hp₂ f) p.conjExponent volume ≤
      ENNReal.ofReal (becknerYoungConst p.toReal ^ Module.finrank ℝ E) * eLpNorm f p volume :=
  eLpNorm_le_of_opNorm_le_becknerYoungConst_pow hp₂ (Module.finrank ℝ E)
    (fourierTransformLp E p hp₂) (norm_fourierTransformLp_le_becknerYoungConst hp₂) f

/-- **Coordinate-free Babenko–Beckner sharp Hausdorff–Young inequality (integrable functions)**: on
any finite-dimensional real inner product space `E`, for `Integrable f` and `1 ≤ p ≤ 2`,
`eLpNorm (𝓕 f) p.conjExponent volume ≤`
`ENNReal.ofReal (becknerYoungConst p.toReal ^ Module.finrank ℝ E) * eLpNorm f p volume`. -/
theorem Integrable.eLpNorm_fourier_le_becknerYoungConst {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℂ} (hf : Integrable f) {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    eLpNorm (𝓕 f) p.conjExponent volume ≤
      ENNReal.ofReal (becknerYoungConst p.toReal ^ Module.finrank ℝ E) * eLpNorm f p volume := by
  have : Fact (1 ≤ p) := ⟨hp₁⟩
  exact eLpNorm_of_ae_fourierTransform_eq hp₁ hp₂ (Module.finrank ℝ E)
    (fourierTransformLp E p hp₂) (eLpNorm_fourierTransformLp_le_becknerYoungConst hp₂)
    fun hfp ↦ fourierTransformLp_eq_fourier_ae hp₂ hf hfp

/-- **Multidimensional Babenko–Beckner sharp Hausdorff–Young inequality (operator norm on
`EuclideanSpace ℝ (Fin d)`)**: for every `d : ℕ` and `1 ≤ p ≤ 2`,
`‖fourierTransformLp (EuclideanSpace ℝ (Fin d)) p hp₂‖ ≤ becknerYoungConst p.toReal ^ d`. -/
theorem norm_fourierTransformLp_euclidean_le_becknerYoungConst (d : ℕ) {p : ℝ≥0∞}
    [hp : Fact (1 ≤ p)] (hp₂ : p ≤ 2) :
    ‖fourierTransformLp (EuclideanSpace ℝ (Fin d)) p hp₂‖ ≤
      becknerYoungConst p.toReal ^ d := by
  simpa only [finrank_euclideanSpace_fin] using
    norm_fourierTransformLp_le_becknerYoungConst (E := EuclideanSpace ℝ (Fin d)) hp₂

/-- **Multidimensional Babenko–Beckner sharp Hausdorff–Young inequality (`eLpNorm` on `Lp` of
`EuclideanSpace ℝ (Fin d)`)**: for every `d : ℕ`, `1 ≤ p ≤ 2`, and `f ∈ L^p(ℝ^d)`,
`eLpNorm (fourierTransformLp (EuclideanSpace ℝ (Fin d)) p hp₂ f) p.conjExponent volume ≤`
`ENNReal.ofReal (becknerYoungConst p.toReal ^ d) * eLpNorm f p volume`. -/
theorem eLpNorm_fourierTransformLp_euclidean_le_becknerYoungConst (d : ℕ) {p : ℝ≥0∞}
    [hp : Fact (1 ≤ p)] (hp₂ : p ≤ 2)
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    eLpNorm (fourierTransformLp (EuclideanSpace ℝ (Fin d)) p hp₂ f) p.conjExponent volume ≤
      ENNReal.ofReal (becknerYoungConst p.toReal ^ d) * eLpNorm f p volume :=
  eLpNorm_le_of_opNorm_le_becknerYoungConst_pow hp₂ d
    (fourierTransformLp (EuclideanSpace ℝ (Fin d)) p hp₂)
    (norm_fourierTransformLp_euclidean_le_becknerYoungConst d hp₂) f

/-- **Multidimensional Babenko–Beckner sharp Hausdorff–Young inequality (integrable functions on
`EuclideanSpace ℝ (Fin d)`)**: for every `f : EuclideanSpace ℝ (Fin d) → ℂ` with `Integrable f`
and every `1 ≤ p ≤ 2`,
`eLpNorm (𝓕 f) p.conjExponent volume ≤`
`ENNReal.ofReal (becknerYoungConst p.toReal ^ d) * eLpNorm f p volume`. -/
theorem Integrable.eLpNorm_fourier_euclidean_le_becknerYoungConst {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : Integrable f) {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    eLpNorm (𝓕 f) p.conjExponent volume ≤
      ENNReal.ofReal (becknerYoungConst p.toReal ^ d) * eLpNorm f p volume := by
  simpa only [finrank_euclideanSpace_fin] using hf.eLpNorm_fourier_le_becknerYoungConst hp₁ hp₂

/-! ### Section 4: Coordinate-Space Formulation on `Fin d → ℝ` -/

private def lpPiToEuclidean (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p (volume : Measure (Fin d → ℝ)) ≃ₗᵢ[ℂ]
      Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (E := ℂ) (p := p)
    (PiLp.volume_preserving_ofLp (Fin d)) (PiLp.volume_preserving_toLp (Fin d))
    (EventuallyEq.of_eq (funext fun _ ↦ rfl))

private def lpEuclideanToPi (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ p (volume : Measure (Fin d → ℝ)) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (E := ℂ) (p := p)
    (PiLp.volume_preserving_toLp (Fin d)) (PiLp.volume_preserving_ofLp (Fin d))
    (EventuallyEq.of_eq (funext fun _ ↦ rfl))

/-- The `L^p` Hausdorff–Young Fourier transform operator on `Fin d → ℝ` for `1 ≤ p ≤ 2`, defined
by conjugating `fourierTransformLp (EuclideanSpace ℝ (Fin d)) p hp₂` along the measure-preserving
isomorphism `WithLp.equiv 2 (Fin d → ℝ)`. -/
def fourierTransformPiLp (d : ℕ) (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (hp₂ : p ≤ 2) :
    Lp ℂ p (volume : Measure (Fin d → ℝ)) →L[ℂ]
      Lp ℂ p.conjExponent (volume : Measure (Fin d → ℝ)) :=
  (lpEuclideanToPi d p.conjExponent).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((fourierTransformLp (EuclideanSpace ℝ (Fin d)) p hp₂).comp
      (lpPiToEuclidean d p).toContinuousLinearEquiv.toContinuousLinearMap)

/-- On `L¹(Fin d → ℝ) ∩ L^p(Fin d → ℝ)`, `fourierTransformPiLp` agrees almost everywhere with
`VectorFourier.fourierIntegral Real.fourierChar volume (dotProductBilin (m := Fin d) ℝ ℝ) f`. -/
theorem fourierTransformPiLp_eq_vectorFourier_ae {d : ℕ} {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (hp₂ : p ≤ 2) {f : (Fin d → ℝ) → ℂ} (hf₁ : Integrable f) (hfp : MemLp f p volume) :
    (fourierTransformPiLp d p hp₂ (hfp.toLp f) : (Fin d → ℝ) → ℂ) =ᵐ[volume]
      VectorFourier.fourierIntegral Real.fourierChar volume
        (dotProductBilin (m := Fin d) ℝ ℝ (A := ℝ)) f := by
  let toLp := (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
  let ofLp := (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
  have hmp_to : MeasurePreserving toLp volume volume := PiLp.volume_preserving_toLp (Fin d)
  have hmp_of : MeasurePreserving ofLp volume volume := PiLp.volume_preserving_ofLp (Fin d)
  let g : EuclideanSpace ℝ (Fin d) → ℂ := f ∘ ofLp
  have hg₁ : Integrable g volume := hmp_of.integrable_comp_of_integrable hf₁
  have hgp : MemLp g p volume := hfp.comp_measurePreserving hmp_of
  have hEp : lpPiToEuclidean d p (hfp.toLp f) = hgp.toLp g := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ hmp_of hmp_to
        (EventuallyEq.of_eq (funext fun _ ↦ rfl)) (hfp.toLp f),
      hmp_of.quasiMeasurePreserving.ae_eq_comp hfp.coeFn_toLp,
      hgp.coeFn_toLp] with x h1 h2 h3
    exact h1.trans (h2.trans h3.symm)
  have hFg_pt : ∀ ξ : Fin d → ℝ, 𝓕 g (toLp ξ) =
      VectorFourier.fourierIntegral Real.fourierChar volume
        (dotProductBilin (m := Fin d) ℝ ℝ (A := ℝ)) f ξ := fun ξ ↦ by
    rw [Real.fourier_eq,
      ← hmp_to.integral_comp (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
        (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.fourierChar (-⟪y, toLp ξ⟫) • g y)]
    rw [VectorFourier.fourierIntegral]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hinner : ⟪toLp x, toLp ξ⟫ = dotProductBilin ℝ ℝ x ξ := by
      simp only [toLp, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        dotProductBilin_apply_apply, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    dsimp only
    rw [hinner]
    rfl
  change ⇑(lpEuclideanToPi d p.conjExponent
    (fourierTransformLp (EuclideanSpace ℝ (Fin d)) p hp₂
      (lpPiToEuclidean d p (hfp.toLp f)))) =ᵐ[volume] _
  rw [hEp]
  filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ hmp_to hmp_of
      (EventuallyEq.of_eq (funext fun _ ↦ rfl))
      (fourierTransformLp (EuclideanSpace ℝ (Fin d)) p hp₂ (hgp.toLp g)),
    hmp_to.quasiMeasurePreserving.ae_eq_comp
      (fourierTransformLp_eq_fourier_ae hp₂ hg₁ hgp)] with ξ h1 h2
  exact h1.trans (h2.trans (hFg_pt ξ))

/-- **Multidimensional Babenko–Beckner sharp Hausdorff–Young inequality (operator norm on
`Fin d → ℝ`)**: for every `d : ℕ` and `1 ≤ p ≤ 2`,
`‖fourierTransformPiLp d p hp₂‖ ≤ becknerYoungConst p.toReal ^ d`. -/
theorem norm_fourierTransformPiLp_le_becknerYoungConst (d : ℕ) {p : ℝ≥0∞}
    [hp : Fact (1 ≤ p)] (hp₂ : p ≤ 2) :
    ‖fourierTransformPiLp d p hp₂‖ ≤ becknerYoungConst p.toReal ^ d := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (becknerYoungConst_pow_nonneg hp.out hp₂ d) fun f ↦ ?_
  simp only [fourierTransformPiLp, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.norm_map]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_right
    (norm_fourierTransformLp_euclidean_le_becknerYoungConst d hp₂) (norm_nonneg f)

/-- **Multidimensional Babenko–Beckner sharp Hausdorff–Young inequality (`eLpNorm` on `Lp` of
`Fin d → ℝ`)**: for every `d : ℕ`, `1 ≤ p ≤ 2`, and `f ∈ L^p(Fin d → ℝ)`,
`eLpNorm (fourierTransformPiLp d p hp₂ f) p.conjExponent volume ≤`
`ENNReal.ofReal (becknerYoungConst p.toReal ^ d) * eLpNorm f p volume`. -/
theorem eLpNorm_fourierTransformPiLp_le_becknerYoungConst (d : ℕ) {p : ℝ≥0∞}
    [hp : Fact (1 ≤ p)] (hp₂ : p ≤ 2) (f : Lp ℂ p (volume : Measure (Fin d → ℝ))) :
    eLpNorm (fourierTransformPiLp d p hp₂ f) p.conjExponent volume ≤
      ENNReal.ofReal (becknerYoungConst p.toReal ^ d) * eLpNorm f p volume :=
  eLpNorm_le_of_opNorm_le_becknerYoungConst_pow hp₂ d (fourierTransformPiLp d p hp₂)
    (norm_fourierTransformPiLp_le_becknerYoungConst d hp₂) f

/-- **Multidimensional Babenko–Beckner sharp Hausdorff–Young inequality (integrable functions on
`Fin d → ℝ`)**: for every `f : (Fin d → ℝ) → ℂ` with `Integrable f` and `1 ≤ p ≤ 2`,
`eLpNorm (VectorFourier.fourierIntegral Real.fourierChar volume`
`(dotProductBilin (m := Fin d) ℝ ℝ) f) p.conjExponent volume ≤`
`ENNReal.ofReal (becknerYoungConst p.toReal ^ d) * eLpNorm f p volume`. -/
theorem Integrable.eLpNorm_vectorFourier_pi_le_becknerYoungConst {d : ℕ}
    {f : (Fin d → ℝ) → ℂ} (hf : Integrable f) {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    eLpNorm (VectorFourier.fourierIntegral Real.fourierChar volume
        (dotProductBilin (m := Fin d) ℝ ℝ (A := ℝ)) f) p.conjExponent volume ≤
      ENNReal.ofReal (becknerYoungConst p.toReal ^ d) * eLpNorm f p volume := by
  have : Fact (1 ≤ p) := ⟨hp₁⟩
  exact eLpNorm_of_ae_fourierTransform_eq hp₁ hp₂ d (fourierTransformPiLp d p hp₂)
    (eLpNorm_fourierTransformPiLp_le_becknerYoungConst d hp₂)
    fun hfp ↦ fourierTransformPiLp_eq_vectorFourier_ae hp₂ hf hfp

/-! ### Section 5: Exact `d`-Dimensional Gaussian Extremizer Witness -/

/-- **Exact Gaussian extremizer for multidimensional Babenko–Beckner**: for every `d : ℕ` and
`1 ≤ p ≤ 2`, the standard `d`-dimensional Gaussian `x ↦ Complex.exp (-π ‖x‖^2)` on
`EuclideanSpace ℝ (Fin d)` is fixed by `𝓕` and achieves equality in the Babenko–Beckner
inequality. -/
theorem eLpNorm_fourier_gaussian_pi_euclidean_eq (d : ℕ) {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    eLpNorm (𝓕 fun x : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2)) p.conjExponent volume =
      ENNReal.ofReal (becknerYoungConst p.toReal ^ d) *
        eLpNorm (fun x : EuclideanSpace ℝ (Fin d) ↦
          Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2)) p volume := by
  let g : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hFg : 𝓕 g = g := by
    funext ξ
    have h := fourier_gaussian_innerProductSpace (V := EuclideanSpace ℝ (Fin d))
      (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos) ξ
    have hg_eq : (fun v : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (-(Real.pi : ℂ) * ‖v‖ ^ 2)) = g :=
      funext fun v ↦ by simp [g]
    rw [hg_eq] at h
    rw [h, div_self hpi_ne, Complex.one_cpow, one_mul]
    dsimp only [g]
    congr 1
    field_simp [hpi_ne]
  have hg_cont : Continuous g := by
    dsimp only [g]
    fun_prop
  have hnorm_g : ∀ x : EuclideanSpace ℝ (Fin d), ‖g x‖ = Real.exp (-Real.pi * ‖x‖ ^ 2) := by
    intro x
    rw [show g x = Complex.exp (((-Real.pi * ‖x‖ ^ 2 : ℝ) : ℂ)) by
      dsimp only [g]; push_cast; ring, Complex.norm_exp, Complex.ofReal_re]
  change eLpNorm (𝓕 g) p.conjExponent volume =
    ENNReal.ofReal (becknerYoungConst p.toReal ^ d) * eLpNorm g p volume
  rw [hFg]
  rcases hp₁.eq_or_lt with rfl | hp1
  · have hconj1 : (1 : ℝ≥0∞).conjExponent = ∞ :=
      ENNReal.HolderConjugate.conjExponent_eq (h := .one_top)
    rw [hconj1, ENNReal.toReal_one, becknerYoungConst_one, one_pow, ENNReal.ofReal_one, one_mul]
    have hL1 : eLpNorm g 1 volume = 1 := by
      have hg_int : Integrable g volume := by
        simpa [g] using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
          (V := EuclideanSpace ℝ (Fin d)) (b := (Real.pi : ℂ))
          (by simpa using Real.pi_pos) 0 (0 : EuclideanSpace ℝ (Fin d))
      rw [eLpNorm_one_eq_lintegral_eNorm hg_cont.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hg_int]
      simp_rw [hnorm_g]
      rw [GaussianFourier.integral_rexp_neg_mul_sq_norm
          (V := EuclideanSpace ℝ (Fin d)) Real.pi_pos,
        div_self Real.pi_ne_zero, Real.one_rpow, ENNReal.ofReal_one]
    have hLinf : eLpNorm g ∞ volume = 1 := by
      rw [eLpNorm_exponent_top hg_cont.aestronglyMeasurable]
      refine le_antisymm ?_ ?_
      · refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun x ↦ ?_)
        rw [← ofReal_norm, ENNReal.ofReal_le_one, hnorm_g]
        exact Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg ‖x‖])
      · by_contra! hlt
        let c : ℝ≥0∞ := eLpNormEssSup g volume
        have hae : ∀ᵐ x ∂volume, ‖g x‖ₑ ≤ c := ae_le_essSup
        have hc_lt : c < 1 := hlt
        have hopen : IsOpen {x : EuclideanSpace ℝ (Fin d) | c < ‖g x‖ₑ} :=
          isOpen_lt continuous_const (continuous_eNorm.comp hg_cont)
        have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈
            {x : EuclideanSpace ℝ (Fin d) | c < ‖g x‖ₑ} := by
          simpa [g] using hc_lt
        have hpos : 0 < volume {x : EuclideanSpace ℝ (Fin d) | c < ‖g x‖ₑ} :=
          hopen.measure_pos volume ⟨0, h0_mem⟩
        have hzero : volume {x : EuclideanSpace ℝ (Fin d) | c < ‖g x‖ₑ} = 0 := by
          simpa only [not_not] using ae_iff.mp (hae.mono fun x hx ↦ not_lt.mpr hx)
        exact hpos.ne' hzero
    rw [hLinf, hL1]
  · have : Fact (1 ≤ p) := ⟨hp₁⟩
    have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans hp1).ne'
    have hp_ne_top : p ≠ ∞ := (hp₂.trans_lt ENNReal.ofNat_lt_top).ne
    have hp_real_1 : 1 < p.toReal := by
      have : (1 : ℝ≥0∞).toReal < p.toReal := ENNReal.toReal_strict_mono hp_ne_top hp1
      simpa using this
    have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_real_1
    have hconj_real : p.toReal.HolderConjugate p.conjExponent.toReal :=
      ENNReal.HolderConjugate.toReal hp_real_1
    have hq_ne_zero : p.conjExponent ≠ 0 := (zero_lt_one.trans_le le_self_add).ne'
    have hq_ne_top : p.conjExponent ≠ ∞ :=
      (ENNReal.HolderConjugate.lt_top_iff_one_lt p.conjExponent p |>.mpr hp1).ne
    have hq_pos : 0 < p.conjExponent.toReal := hconj_real.symm.pos
    have heLp_r : ∀ (r : ℝ≥0∞), r ≠ 0 → r ≠ ∞ → 0 < r.toReal →
        eLpNorm g r volume =
          ENNReal.ofReal ((r.toReal ^ (-(1 / (2 * r.toReal)))) ^ d) := fun r hr0 hrt hsr ↦ by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrt hg_cont.aestronglyMeasurable]
      have hterm : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖g x‖ₑ ^ r.toReal) =
          fun x ↦ ENNReal.ofReal (Real.exp (-(Real.pi * r.toReal) * ‖x‖ ^ 2)) := by
        funext x
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hsr.le,
          hnorm_g, ← Real.exp_mul]
        congr 2
        ring
      have hint_r : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
          Real.exp (-(Real.pi * r.toReal) * ‖x‖ ^ 2)) volume := by
        have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
          (V := EuclideanSpace ℝ (Fin d))
          (b := ((Real.pi * r.toReal : ℝ) : ℂ))
          (by simpa using mul_pos Real.pi_pos hsr) 0 (0 : EuclideanSpace ℝ (Fin d))
        refine h.norm.congr (ae_of_all _ fun x ↦ ?_)
        simp only [zero_mul, add_zero, Complex.norm_exp]
        congr 1
        simp [← Complex.ofReal_pow]
      rw [hterm, ← ofReal_integral_eq_lintegral_ofReal hint_r
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
        GaussianFourier.integral_rexp_neg_mul_sq_norm
          (V := EuclideanSpace ℝ (Fin d)) (mul_pos Real.pi_pos hsr),
        finrank_euclideanSpace_fin,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
      congr 1
      have hdiv : Real.pi / (Real.pi * r.toReal) = r.toReal ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, div_mul_eq_div_div, div_self Real.pi_ne_zero, one_div]
      rw [hdiv, ← Real.rpow_mul hsr.le, ← Real.rpow_mul hsr.le,
        ← Real.rpow_natCast (r.toReal ^ (-(1 / (2 * r.toReal)))) d,
        ← Real.rpow_mul hsr.le]
      congr 1
      field_simp [hsr.ne']
    rw [heLp_r p.conjExponent hq_ne_zero hq_ne_top hq_pos,
      heLp_r p hp_ne_zero hp_ne_top hp_pos]
    have hC_nn : 0 ≤ becknerYoungConst p.toReal := (becknerYoungConst_pos hp_real_1).le
    rw [← ENNReal.ofReal_mul (pow_nonneg hC_nn d), ← mul_pow]
    congr 2
    have hp_half : (p.toReal ^ (1 / p.toReal)) ^ (1 / 2 : ℝ) =
        p.toReal ^ (1 / (2 * p.toReal)) := by
      rw [← Real.rpow_mul hp_pos.le]; congr 1; ring
    have hq_half : (p.conjExponent.toReal ^ (1 / p.conjExponent.toReal)) ^ (1 / 2 : ℝ) =
        p.conjExponent.toReal ^ (1 / (2 * p.conjExponent.toReal)) := by
      rw [← Real.rpow_mul hq_pos.le]; congr 1; ring
    rw [becknerYoungConst_eq_of_holderConjugate hconj_real, Real.sqrt_eq_rpow,
      Real.div_rpow (Real.rpow_nonneg hp_pos.le _) (Real.rpow_nonneg hq_pos.le _),
      hp_half, hq_half, Real.rpow_neg hp_pos.le, Real.rpow_neg hq_pos.le]
    field_simp [(Real.rpow_pos_of_pos hp_pos _).ne', (Real.rpow_pos_of_pos hq_pos _).ne']

end MeasureTheory
