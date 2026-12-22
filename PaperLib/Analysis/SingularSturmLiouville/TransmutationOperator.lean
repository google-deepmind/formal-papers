module

public import PaperLib.Analysis.SingularSturmLiouville.GoursatKernel
public import Mathlib.Analysis.Calculus.DSlope

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Poulsen–Marchenko Transmutation Operator and Transmuted Functions

This module defines the Poulsen–Marchenko integral transmutation operator
`transmutationOperator l q f x = f x + ∫ t in (-x)..x, transmutationKernel l q x t * f t`
for complex-valued potentials `q ∈ L²(0, l)` (`0 ≤ l`), together with the transmuted cosine,
entire sinc, and monomial functions `φ(ρ, x)`, `S(ρ, x)`, and `χ_j(x)`.

We establish linearity, complex-conjugation symmetry, real-valuedness for real potentials, joint
continuity on `[0, l]`, and entire complex differentiability in the spectral parameter `ρ ∈ ℂ`.

## Main declarations

* `SingularSturmLiouville.transmutationOperator`,
  `SingularSturmLiouville.transmutationOperator_def`,
  `SingularSturmLiouville.transmutationOperator_apply`,
  `SingularSturmLiouville.transmutationOperator_zero`: integral transmutation operator `T[f]` and
  left-endpoint evaluation.
* `SingularSturmLiouville.transmutationOperator_zero_fun`,
  `SingularSturmLiouville.transmutationOperator_const_mul`,
  `SingularSturmLiouville.transmutationOperator_add`,
  `SingularSturmLiouville.transmutationOperator_sub`,
  `SingularSturmLiouville.transmutationOperator_conj`,
  `SingularSturmLiouville.continuousOn_symmetricIntervalIntegral`,
  `SingularSturmLiouville.continuousOn_transmutationOperator`: linearity, conjugation symmetry, and
  continuity on `[0, l]`.
* `SingularSturmLiouville.transmutedCos`, `SingularSturmLiouville.transmutedSinc`,
  `SingularSturmLiouville.transmutedMonomial`: transmuted cosine, entire sinc, and monomial
  functions, with continuity, reality, conjugation, and entire analyticity in `ρ`.

## References

* Vladislav V. Kravchenko, L. Estefania Murcia-Lozano, Nikolaos Pallikarakis, *Neumann series of
  Bessel functions in direct and inverse spherically symmetric transmission eigenvalue
  problems*, arXiv:2507.16554 (2025) (source licensed under CC BY 4.0).
-/

open Complex Filter MeasureTheory Set Topology

namespace SingularSturmLiouville

public section

/-! ### Integral Transmutation Operator `T[f]` -/

/-- The Poulsen–Marchenko integral transmutation operator
`transmutationOperator l q f x = f x + ∫ t in (-x)..x, transmutationKernel l q x t * f t`. -/
noncomputable def transmutationOperator (l : ℝ) (q : ℝ → ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  f x + ∫ t in (-x)..x, transmutationKernel l q x t * f t

/-- Function-level defining identity of `transmutationOperator`. -/
theorem transmutationOperator_def (l : ℝ) (q : ℝ → ℂ) (f : ℝ → ℂ) :
    transmutationOperator l q f =
      fun x ↦ f x + ∫ t in (-x)..x, transmutationKernel l q x t * f t := by
  rfl

/-- Pointwise defining identity of `transmutationOperator`. -/
theorem transmutationOperator_apply (l : ℝ) (q : ℝ → ℂ) (f : ℝ → ℂ) (x : ℝ) :
    transmutationOperator l q f x = f x + ∫ t in (-x)..x, transmutationKernel l q x t * f t := by
  rfl

@[simp, grind =]
theorem transmutationOperator_zero (l : ℝ) (q : ℝ → ℂ) (f : ℝ → ℂ) :
    transmutationOperator l q f 0 = f 0 := by
  simp [transmutationOperator_apply]

/-- Application of `transmutationOperator` to the zero function vanishes identically. -/
theorem transmutationOperator_zero_fun (l : ℝ) (q : ℝ → ℂ) (x : ℝ) :
    transmutationOperator l q 0 x = 0 := by
  simp [transmutationOperator_apply]

/-- Homogeneity of `transmutationOperator` under constant complex scalar multiplication. -/
theorem transmutationOperator_const_mul (l : ℝ) (q : ℝ → ℂ) (c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    transmutationOperator l q (fun t ↦ c * f t) x = c * transmutationOperator l q f x := by
  rw [transmutationOperator_apply, transmutationOperator_apply,
    show (fun t ↦ transmutationKernel l q x t * (c * f t)) =
      fun t ↦ c * (transmutationKernel l q x t * f t) by ext t; ring,
    intervalIntegral.integral_const_mul]
  ring

private lemma intervalIntegrable_transmutationKernel_mul {l : ℝ} (hl : 0 ≤ l) {q f : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) (hf : ContinuousOn f (Icc (-l) l))
    {x : ℝ} (hx : x ∈ Icc 0 l) :
    IntervalIntegrable (fun t ↦ transmutationKernel l q x t * f t) volume (-x) x := by
  have hK : ContinuousOn (fun t ↦ transmutationKernel l q x t) (Icc (-x) x) :=
    (continuousOn_transmutationKernel hl hq).comp (continuousOn_const.prodMk continuousOn_id)
      fun t ht ↦ ⟨hx, ht⟩
  have hf_x : ContinuousOn f (Icc (-x) x) := hf.mono (Icc_subset_Icc (by linarith [hx.2]) hx.2)
  exact (hK.mul hf_x).intervalIntegrable_of_Icc (by linarith [hx.1])

/-- Additivity of `transmutationOperator` on functions continuous on `[-l, l]` for
`q ∈ L²(0, l)`. -/
theorem transmutationOperator_add {l : ℝ} (hl : 0 ≤ l) {q f g : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) (hf : ContinuousOn f (Icc (-l) l))
    (hg : ContinuousOn g (Icc (-l) l)) {x : ℝ} (hx : x ∈ Icc 0 l) :
    transmutationOperator l q (fun t ↦ f t + g t) x =
      transmutationOperator l q f x + transmutationOperator l q g x := by
  rw [transmutationOperator_apply, transmutationOperator_apply, transmutationOperator_apply,
    show (fun t ↦ transmutationKernel l q x t * (f t + g t)) =
      fun t ↦ transmutationKernel l q x t * f t + transmutationKernel l q x t * g t by
        ext t; ring,
    intervalIntegral.integral_add (intervalIntegrable_transmutationKernel_mul hl hq hf hx)
      (intervalIntegrable_transmutationKernel_mul hl hq hg hx)]
  ring

/-- Difference linearity of `transmutationOperator` on functions continuous on `[-l, l]` for
`q ∈ L²(0, l)`. -/
theorem transmutationOperator_sub {l : ℝ} (hl : 0 ≤ l) {q f g : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) (hf : ContinuousOn f (Icc (-l) l))
    (hg : ContinuousOn g (Icc (-l) l)) {x : ℝ} (hx : x ∈ Icc 0 l) :
    transmutationOperator l q (fun t ↦ f t - g t) x =
      transmutationOperator l q f x - transmutationOperator l q g x := by
  rw [transmutationOperator_apply, transmutationOperator_apply, transmutationOperator_apply,
    show (fun t ↦ transmutationKernel l q x t * (f t - g t)) =
      fun t ↦ transmutationKernel l q x t * f t - transmutationKernel l q x t * g t by
        ext t; ring,
    intervalIntegral.integral_sub (intervalIntegrable_transmutationKernel_mul hl hq hf hx)
      (intervalIntegrable_transmutationKernel_mul hl hq hg hx)]
  ring

/-- Complex conjugation symmetry of `transmutationOperator`. -/
theorem transmutationOperator_conj (l : ℝ) (q f : ℝ → ℂ) (x : ℝ) :
    starRingEnd ℂ (transmutationOperator l q f x) =
      transmutationOperator l (fun t ↦ starRingEnd ℂ (q t)) (fun t ↦ starRingEnd ℂ (f t)) x := by
  rw [transmutationOperator_apply, transmutationOperator_apply, map_add,
    ← intervalIntegral.intervalIntegral_conj]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [map_mul, transmutationKernel_conj]

/-- Joint continuity of `F` on the characteristic triangle `{(x, t) | 0 ≤ x ≤ l, -x ≤ t ≤ x}`
implies continuity of `x ↦ ∫ t in (-x)..x, F (x, t)` on `[0, l]`. -/
theorem continuousOn_symmetricIntervalIntegral {l : ℝ} {F : ℝ × ℝ → ℂ}
    (hF : ContinuousOn F {p : ℝ × ℝ | p.1 ∈ Icc 0 l ∧ p.2 ∈ Icc (-p.1) p.1}) :
    ContinuousOn (fun x : ℝ ↦ ∫ t in (-x)..x, F (x, t)) (Icc 0 l) := by
  let G (p : ℝ × ℝ) : ℂ := (2 * p.1 : ℝ) • F (p.1, p.1 * (2 * p.2 - 1))
  have hint : ContinuousOn (fun x : ℝ ↦ ∫ u in (0 : ℝ)..1, G (x, u)) (Icc 0 l) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, p.1 * (2 * p.2 - 1))) (Icc 0 l ×ˢ Icc 0 1) :=
      continuous_fst.continuousOn.prodMk
        ((continuous_fst.mul
          ((continuous_const.mul continuous_snd).sub continuous_const)).continuousOn)
    have hG : ContinuousOn G (Icc 0 l ×ˢ Icc 0 1) :=
      ((continuous_const.mul continuous_fst).continuousOn).smul
        (hF.comp hmap fun p hp ↦
          ⟨hp.1, ⟨by nlinarith [hp.1.1, hp.2.1], by nlinarith [hp.1.1, hp.2.2]⟩⟩)
    have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hG
    obtain ⟨δ, hδ, hucδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun y hy hxy ↦ ?_⟩
    have hGy : ContinuousOn (fun u ↦ G (y, u)) (Icc 0 1) :=
      hG.comp (continuousOn_const.prodMk continuousOn_id) fun u hu ↦ ⟨hy, hu⟩
    have hGx : ContinuousOn (fun u ↦ G (x, u)) (Icc 0 1) :=
      hG.comp (continuousOn_const.prodMk continuousOn_id) fun u hu ↦ ⟨hx, hu⟩
    rw [dist_eq_norm, ← intervalIntegral.integral_sub
      (hGy.intervalIntegrable_of_Icc zero_le_one) (hGx.intervalIntegrable_of_Icc zero_le_one)]
    have hle : ‖∫ u in (0 : ℝ)..1, (G (y, u) - G (x, u))‖ ≤
        ∫ u in (0 : ℝ)..1, ‖G (y, u) - G (x, u)‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    have hint_norm : IntervalIntegrable (fun u ↦ ‖G (y, u) - G (x, u)‖) volume 0 1 :=
      (hGy.sub hGx).norm.intervalIntegrable_of_Icc zero_le_one
    have hmono : ∫ u in (0 : ℝ)..1, ‖G (y, u) - G (x, u)‖ ≤ ∫ _ in (0 : ℝ)..1, (ε / 2) := by
      refine intervalIntegral.integral_mono_on zero_le_one hint_norm intervalIntegrable_const ?_
      intro u hu
      rw [← dist_eq_norm]
      refine (hucδ (y, u) ⟨hy, hu⟩ (x, u) ⟨hx, hu⟩ ?_).le
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hxy
    have hconst : ∫ _ in (0 : ℝ)..1, (ε / 2) = ε / 2 := by simp
    exact (hle.trans hmono).trans_lt (by rw [hconst]; exact half_lt_self hε)
  refine hint.congr fun x hx ↦ ?_
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · simp [G]
  · have h2x : 2 * x ≠ 0 := (mul_pos two_pos hx_pos).ne'
    let φ (t : ℝ) : ℂ := F (x, t)
    have hcomp := intervalIntegral.integral_comp_mul_sub (f := φ) h2x x (a := 0) (b := 1)
    have heq : (fun u ↦ G (x, u)) = fun u ↦ (2 * x : ℝ) • φ (2 * x * u - x) := by
      ext u; simp only [G, φ]; ring_nf
    dsimp only
    rw [heq, intervalIntegral.integral_smul]
    simp only [mul_zero, zero_sub, mul_one, show 2 * x - x = x by ring] at hcomp
    rw [hcomp]
    have h2xc : ((2 * x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2x
    simp only [Complex.real_smul, Complex.ofReal_inv]
    rw [← mul_assoc, mul_inv_cancel₀ h2xc, one_mul]

/-- Continuity of `transmutationOperator l q f` on `[0, l]` whenever `q ∈ L²(0, l)` and `f` is
continuous on `[-l, l]`. -/
theorem continuousOn_transmutationOperator {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc (-l) l)) :
    ContinuousOn (transmutationOperator l q f) (Icc 0 l) := by
  have hK := continuousOn_transmutationKernel hl hq
  rw [transmutationOperator_def]
  refine (hf.mono (Icc_subset_Icc (by linarith) le_rfl)).add ?_
  exact continuousOn_symmetricIntervalIntegral
    (hK.mul (hf.comp continuousOn_snd fun p hp ↦ ⟨by linarith [hp.1.2, hp.2.1],
      hp.2.2.trans hp.1.2⟩))

/-! ### Transmuted Cosine, Sinc, and Monomial Functions -/

/-- Cosine-type transmuted Sturm–Liouville solution
`φ(ρ, x) = cos(ρ x) + ∫ t in (-x)..x, K(x, t) cos(ρ t) dt`. -/
noncomputable def transmutedCos (l : ℝ) (q : ℝ → ℂ) (ρ : ℂ) (x : ℝ) : ℂ :=
  transmutationOperator l q (fun t ↦ Complex.cos (ρ * (t : ℂ))) x

/-- Function-level defining identity of `transmutedCos`. -/
theorem transmutedCos_def (l : ℝ) (q : ℝ → ℂ) (ρ : ℂ) :
    transmutedCos l q ρ =
      transmutationOperator l q (fun t ↦ Complex.cos (ρ * (t : ℂ))) := by
  rfl

/-- Pointwise defining identity of `transmutedCos`. -/
theorem transmutedCos_apply (l : ℝ) (q : ℝ → ℂ) (ρ : ℂ) (x : ℝ) :
    transmutedCos l q ρ x =
      Complex.cos (ρ * (x : ℂ)) +
        ∫ t in (-x)..x, transmutationKernel l q x t * Complex.cos (ρ * (t : ℂ)) := by
  rfl

@[simp, grind =]
theorem transmutedCos_zero (l : ℝ) (q : ℝ → ℂ) (ρ : ℂ) :
    transmutedCos l q ρ 0 = 1 := by
  simp [transmutedCos]

/-- Sine-type transmuted Sturm–Liouville solution, extended holomorphically across `ρ = 0` via
`t * dslope Complex.sin 0 (ρ * t)`. -/
noncomputable def transmutedSinc (l : ℝ) (q : ℝ → ℂ) (ρ : ℂ) (x : ℝ) : ℂ :=
  transmutationOperator l q (fun t ↦ (t : ℂ) * dslope Complex.sin 0 (ρ * (t : ℂ))) x

/-- Function-level defining identity of `transmutedSinc`. -/
theorem transmutedSinc_def (l : ℝ) (q : ℝ → ℂ) (ρ : ℂ) :
    transmutedSinc l q ρ =
      transmutationOperator l q (fun t ↦ (t : ℂ) * dslope Complex.sin 0 (ρ * (t : ℂ))) := by
  rfl

/-- Pointwise defining identity of `transmutedSinc`. -/
theorem transmutedSinc_apply (l : ℝ) (q : ℝ → ℂ) (ρ : ℂ) (x : ℝ) :
    transmutedSinc l q ρ x =
      (x : ℂ) * dslope Complex.sin 0 (ρ * (x : ℂ)) +
        ∫ t in (-x)..x,
          transmutationKernel l q x t * ((t : ℂ) * dslope Complex.sin 0 (ρ * (t : ℂ))) := by
  rfl

@[simp, grind =]
theorem transmutedSinc_zero (l : ℝ) (q : ℝ → ℂ) (ρ : ℂ) :
    transmutedSinc l q ρ 0 = 0 := by
  simp [transmutedSinc]

/-- Evaluation of `transmutedSinc` at spectral parameter `ρ = 0`. -/
theorem transmutedSinc_zero_spectral (l : ℝ) (q : ℝ → ℂ) (x : ℝ) :
    transmutedSinc l q 0 x = (x : ℂ) + ∫ t in (-x)..x, transmutationKernel l q x t * (t : ℂ) := by
  simp [transmutedSinc_apply]

/-- For `ρ ≠ 0`, `transmutedSinc l q ρ x` equals
`sin(ρ x) / ρ + ∫ t in (-x)..x, K(x, t) * (sin(ρ t) / ρ) dt`. -/
theorem transmutedSinc_of_ne_zero (l : ℝ) (q : ℝ → ℂ) {ρ : ℂ} (hρ : ρ ≠ 0) (x : ℝ) :
    transmutedSinc l q ρ x =
      Complex.sin (ρ * (x : ℂ)) / ρ +
        ∫ t in (-x)..x, transmutationKernel l q x t * (Complex.sin (ρ * (t : ℂ)) / ρ) := by
  have hmul (t : ℝ) :
      (t : ℂ) * dslope Complex.sin 0 (ρ * (t : ℂ)) = Complex.sin (ρ * (t : ℂ)) / ρ := by
    by_cases ht : (t : ℂ) = 0
    · simp [ht]
    · rw [dslope_of_ne _ (mul_ne_zero hρ ht), slope_def_field]
      simp only [Complex.sin_zero, sub_zero]
      field_simp [hρ, ht]
  simp only [transmutedSinc_apply, hmul]

/-- Transmuted monomial image `χ_j(x) = T[t^j](x) = x^j + ∫_{-x}^x K(x, t) t^j dt`. -/
noncomputable def transmutedMonomial (l : ℝ) (q : ℝ → ℂ) (j : ℕ) (x : ℝ) : ℂ :=
  transmutationOperator l q (fun t ↦ (t : ℂ) ^ j) x

/-- Function-level defining identity of `transmutedMonomial`. -/
theorem transmutedMonomial_def (l : ℝ) (q : ℝ → ℂ) (j : ℕ) :
    transmutedMonomial l q j = transmutationOperator l q (fun t ↦ (t : ℂ) ^ j) := by
  rfl

/-- Pointwise defining identity of `transmutedMonomial`. -/
theorem transmutedMonomial_apply (l : ℝ) (q : ℝ → ℂ) (j : ℕ) (x : ℝ) :
    transmutedMonomial l q j x =
      (x : ℂ) ^ j + ∫ t in (-x)..x, transmutationKernel l q x t * (t : ℂ) ^ j := by
  rfl

@[simp, grind =]
theorem transmutedMonomial_zero_index (l : ℝ) (q : ℝ → ℂ) (x : ℝ) :
    transmutedMonomial l q 0 x = transmutedCos l q 0 x := by
  simp [transmutedMonomial_apply, transmutedCos_apply]

@[simp, grind =]
theorem transmutedMonomial_one_index (l : ℝ) (q : ℝ → ℂ) (x : ℝ) :
    transmutedMonomial l q 1 x = transmutedSinc l q 0 x := by
  simp [transmutedMonomial_apply, transmutedSinc_zero_spectral]

@[simp, grind =]
theorem transmutedMonomial_zero_left (l : ℝ) (q : ℝ → ℂ) (j : ℕ) :
    transmutedMonomial l q j 0 = if j = 0 then 1 else 0 := by
  cases j <;> simp [transmutedMonomial_apply]

/-- Continuity of `transmutedCos l q ρ` on `[0, l]` for `q ∈ L²(0, l)`. -/
theorem continuousOn_transmutedCos {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) (ρ : ℂ) :
    ContinuousOn (transmutedCos l q ρ) (Icc 0 l) :=
  continuousOn_transmutationOperator hl hq
    (Complex.continuous_cos.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn

/-- Continuity of `transmutedSinc l q ρ` on `[0, l]` for `q ∈ L²(0, l)`. -/
theorem continuousOn_transmutedSinc {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) (ρ : ℂ) :
    ContinuousOn (transmutedSinc l q ρ) (Icc 0 l) := by
  have hc : Continuous (dslope Complex.sin 0) :=
    continuous_iff_continuousAt.mpr fun z ↦
      (Complex.analyticOnNhd_sin.dslope 0).continuousOn.continuousAt Filter.univ_mem
  exact continuousOn_transmutationOperator hl hq
    (Complex.continuous_ofReal.mul
      (hc.comp (continuous_const.mul Complex.continuous_ofReal))).continuousOn

/-- Continuity of `transmutedMonomial l q j` on `[0, l]` for `q ∈ L²(0, l)`. -/
theorem continuousOn_transmutedMonomial {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) (j : ℕ) :
    ContinuousOn (transmutedMonomial l q j) (Icc 0 l) :=
  continuousOn_transmutationOperator hl hq (Complex.continuous_ofReal.pow j).continuousOn

/-- Conjugation symmetry of `transmutedCos`. -/
theorem transmutedCos_conj (l : ℝ) (q : ℝ → ℂ) (ρ : ℂ) (x : ℝ) :
    starRingEnd ℂ (transmutedCos l q ρ x) =
      transmutedCos l (fun t ↦ starRingEnd ℂ (q t)) (starRingEnd ℂ ρ) x := by
  rw [transmutedCos_def, transmutationOperator_conj]
  congr 1; ext t
  rw [← Complex.cos_conj, map_mul, Complex.conj_ofReal]

/-- Reality of `transmutedCos` for real potentials and real spectral parameter. -/
theorem transmutedCos_im_eq_zero (l : ℝ) (q : ℝ → ℝ) (ρ x : ℝ) :
    (transmutedCos l (fun t ↦ (q t : ℂ)) (ρ : ℂ) x).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  simpa using transmutedCos_conj l (fun t ↦ (q t : ℂ)) (ρ : ℂ) x

/-- Conjugation symmetry of `transmutedSinc`. -/
theorem transmutedSinc_conj (l : ℝ) (q : ℝ → ℂ) (ρ : ℂ) (x : ℝ) :
    starRingEnd ℂ (transmutedSinc l q ρ x) =
      transmutedSinc l (fun t ↦ starRingEnd ℂ (q t)) (starRingEnd ℂ ρ) x := by
  by_cases hρ : ρ = 0
  · subst hρ
    simp only [map_zero]
    rw [← transmutedMonomial_one_index, ← transmutedMonomial_one_index,
      transmutedMonomial_def, transmutationOperator_conj]
    congr 1; ext t; simp
  · have hρ' : starRingEnd ℂ ρ ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hρ
    rw [transmutedSinc_of_ne_zero l q hρ, transmutedSinc_of_ne_zero l _ hρ', map_add,
      map_div₀, ← Complex.sin_conj, map_mul, Complex.conj_ofReal,
      ← intervalIntegral.intervalIntegral_conj]
    congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [map_mul, transmutationKernel_conj, map_div₀, ← Complex.sin_conj, map_mul,
      Complex.conj_ofReal]

/-- Reality of `transmutedSinc` for real potentials and real spectral parameter. -/
theorem transmutedSinc_im_eq_zero (l : ℝ) (q : ℝ → ℝ) (ρ x : ℝ) :
    (transmutedSinc l (fun t ↦ (q t : ℂ)) (ρ : ℂ) x).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  simpa using transmutedSinc_conj l (fun t ↦ (q t : ℂ)) (ρ : ℂ) x

/-- Entire complex differentiability of `ρ ↦ transmutedCos l q ρ x` for `x ∈ [0, l]`. -/
theorem differentiable_transmutedCos {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) {x : ℝ} (hx : x ∈ Icc 0 l) :
    Differentiable ℂ (fun ρ ↦ transmutedCos l q ρ x) := by
  intro ρ₀
  let F (ρ : ℂ) (t : ℝ) : ℂ := transmutationKernel l q x t * Complex.cos (ρ * (t : ℂ))
  let F' (ρ : ℂ) (t : ℝ) : ℂ := transmutationKernel l q x t * (-(t : ℂ) * Complex.sin (ρ * (t : ℂ)))
  let R : ℝ := ‖ρ₀‖ + 1
  have hK : ContinuousOn (transmutationKernel l q x) (Icc (-x) x) :=
    (continuousOn_transmutationKernel hl hq).comp (continuousOn_const.prodMk continuousOn_id)
      fun t ht ↦ ⟨hx, ht⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hK
  let B : ℝ := max M 0 * (x * Real.exp (R * x))
  have hle_x : -x ≤ x := by linarith [hx.1]
  have huIoc_sub : uIoc (-x) x ⊆ Icc (-x) x :=
    uIoc_subset_uIcc.trans (uIcc_of_le hle_x ▸ Subset.rfl)
  have hderiv : HasDerivAt (fun ρ ↦ ∫ t in (-x)..x, F ρ t) (∫ t in (-x)..x, F' ρ₀ t) ρ₀ := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (bound := fun _ ↦ B) (Metric.ball_mem_nhds ρ₀ one_pos)
      ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
    · exact Eventually.of_forall fun ρ ↦
        ((hK.mul (Complex.continuous_cos.comp
          (continuous_const.mul Complex.continuous_ofReal)).continuousOn).mono
          huIoc_sub).aestronglyMeasurable measurableSet_uIoc
    · exact ((hK.mul (Complex.continuous_cos.comp
        (continuous_const.mul Complex.continuous_ofReal)).continuousOn).mono
        (uIcc_of_le hle_x ▸ Subset.rfl)).intervalIntegrable_of_Icc hle_x
    · exact ((hK.mul ((Complex.continuous_ofReal.neg).mul (Complex.continuous_sin.comp
        (continuous_const.mul Complex.continuous_ofReal))).continuousOn).mono
        huIoc_sub).aestronglyMeasurable measurableSet_uIoc
    · refine Eventually.of_forall fun t ht ρ hρ ↦ ?_
      rw [uIoc_of_le hle_x] at ht
      have htx : |t| ≤ x := abs_le.mpr ⟨ht.1.le, ht.2⟩
      have hρd : ‖ρ - ρ₀‖ < 1 := by simpa [dist_eq_norm] using hρ
      have hρR : ‖ρ‖ ≤ R := calc
        ‖ρ‖ = ‖(ρ - ρ₀) + ρ₀‖ := by ring_nf
        _ ≤ ‖ρ - ρ₀‖ + ‖ρ₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖ρ₀‖ := by linarith
        _ = R := by simp [R, add_comm]
      have hsin : ‖Complex.sin (ρ * (t : ℂ))‖ ≤ Real.exp (R * x) := by
        rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one,
          show (‖(2 : ℂ)‖ : ℝ) = 2 by norm_num]
        have him : |((ρ * (t : ℂ))).im| ≤ R * x := by
          calc |(ρ * (t : ℂ)).im| ≤ ‖ρ * (t : ℂ)‖ := Complex.abs_im_le_norm _
            _ = ‖ρ‖ * |t| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            _ ≤ R * x := by gcongr
        have hb1 : ‖Complex.exp (-(ρ * (t : ℂ)) * Complex.I)‖ ≤ Real.exp (R * x) := by
          rw [Complex.norm_exp, show (-(ρ * (t : ℂ)) * Complex.I).re = (ρ * (t : ℂ)).im by simp]
          exact Real.exp_le_exp.mpr ((le_abs_self _).trans him)
        have hb2 : ‖Complex.exp (ρ * (t : ℂ) * Complex.I)‖ ≤ Real.exp (R * x) := by
          rw [Complex.norm_exp, Complex.mul_I_re]
          exact Real.exp_le_exp.mpr ((neg_le_abs _).trans him)
        calc ‖Complex.exp (-(ρ * (t : ℂ)) * Complex.I) -
              Complex.exp (ρ * (t : ℂ) * Complex.I)‖ / 2
            ≤ (Real.exp (R * x) + Real.exp (R * x)) / 2 := by
              gcongr; exact (norm_sub_le _ _).trans (add_le_add hb1 hb2)
          _ = Real.exp (R * x) := by ring
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      calc ‖transmutationKernel l q x t‖ * (|t| * ‖Complex.sin (ρ * (t : ℂ))‖)
          ≤ max M 0 * (x * Real.exp (R * x)) := by
            have hKt : ‖transmutationKernel l q x t‖ ≤ max M 0 :=
              (hM t ⟨ht.1.le, ht.2⟩).trans (le_max_left M 0)
            have hx0 : 0 ≤ x := hx.1
            have hM0 : 0 ≤ max M 0 := le_max_right M 0
            gcongr
        _ = B := rfl
    · refine Eventually.of_forall fun t _ ρ _ ↦ ?_
      have hc : HasDerivAt (fun z : ℂ ↦ Complex.cos (z * (t : ℂ)))
          (-(t : ℂ) * Complex.sin (ρ * (t : ℂ))) ρ := by
        simpa [Function.comp_def, mul_comm] using
          (Complex.hasDerivAt_cos (ρ * (t : ℂ))).comp ρ ((hasDerivAt_id ρ).mul_const (t : ℂ))
      exact hc.const_mul (transmutationKernel l q x t)
  have hcos : HasDerivAt (fun ρ : ℂ ↦ Complex.cos (ρ * (x : ℂ)))
      (-(x : ℂ) * Complex.sin (ρ₀ * (x : ℂ))) ρ₀ := by
    simpa [Function.comp_def, mul_comm] using
      (Complex.hasDerivAt_cos (ρ₀ * (x : ℂ))).comp ρ₀ ((hasDerivAt_id ρ₀).mul_const (x : ℂ))
  exact (hcos.differentiableAt).add (hderiv.differentiableAt)

/-- Entire complex differentiability of `ρ ↦ transmutedSinc l q ρ x` for `x ∈ [0, l]`. -/
theorem differentiable_transmutedSinc {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) {x : ℝ} (hx : x ∈ Icc 0 l) :
    Differentiable ℂ (fun ρ ↦ transmutedSinc l q ρ x) := by
  intro ρ₀
  let G (ρ : ℂ) (t : ℝ) : ℂ :=
    transmutationKernel l q x t * ((t : ℂ) * dslope Complex.sin 0 (ρ * (t : ℂ)))
  let G' (ρ : ℂ) (t : ℝ) : ℂ :=
    transmutationKernel l q x t * ((t : ℂ) ^ 2 * deriv (dslope Complex.sin 0) (ρ * (t : ℂ)))
  have hK : ContinuousOn (transmutationKernel l q x) (Icc (-x) x) :=
    (continuousOn_transmutationKernel hl hq).comp (continuousOn_const.prodMk continuousOn_id)
      fun t ht ↦ ⟨hx, ht⟩
  have hds_c : Continuous (dslope Complex.sin 0) :=
    continuous_iff_continuousAt.mpr fun z ↦
      (Complex.analyticOnNhd_sin.dslope 0).continuousOn.continuousAt Filter.univ_mem
  let ds' : ℂ → ℂ := deriv (dslope Complex.sin 0)
  have hds_diff : Differentiable ℂ (dslope Complex.sin 0) := fun z ↦
    ((Complex.analyticOnNhd_sin.dslope 0).differentiableOn.differentiableAt Filter.univ_mem)
  have hds'_c : Continuous ds' :=
    continuousOn_univ.mp (Complex.analyticOnNhd_sin.dslope 0).deriv.continuousOn
  have hcompact : IsCompact (Metric.closedBall ρ₀ 1 ×ˢ Icc (-x) x) :=
    (isCompact_closedBall ρ₀ 1).prod isCompact_Icc
  have hF'_c : ContinuousOn (fun p : ℂ × ℝ ↦
      transmutationKernel l q x p.2 * ((p.2 : ℂ) ^ 2 * ds' (p.1 * (p.2 : ℂ))))
      (Metric.closedBall ρ₀ 1 ×ˢ Icc (-x) x) :=
    (hK.comp (continuousOn_snd (s := Metric.closedBall ρ₀ 1 ×ˢ Icc (-x) x)) fun p hp ↦ hp.2).mul
      (((Complex.continuous_ofReal.comp continuous_snd).pow 2).continuousOn.mul
        (hds'_c.comp (continuous_fst.mul
          (Complex.continuous_ofReal.comp continuous_snd))).continuousOn)
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn hF'_c
  have hle_x : -x ≤ x := by linarith [hx.1]
  have huIoc_sub : uIoc (-x) x ⊆ Icc (-x) x :=
    uIoc_subset_uIcc.trans (uIcc_of_le hle_x ▸ Subset.rfl)
  have hderiv : HasDerivAt (fun ρ ↦ ∫ t in (-x)..x, G ρ t)
      (∫ t in (-x)..x, G' ρ₀ t) ρ₀ := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := G')
      (bound := fun _ ↦ max B 0) (Metric.ball_mem_nhds ρ₀ one_pos)
      ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
    · exact Eventually.of_forall fun ρ ↦
        ((hK.mul (Complex.continuous_ofReal.mul
          (hds_c.comp (continuous_const.mul Complex.continuous_ofReal))).continuousOn
          ).mono huIoc_sub).aestronglyMeasurable measurableSet_uIoc
    · exact ((hK.mul (Complex.continuous_ofReal.mul
        (hds_c.comp (continuous_const.mul Complex.continuous_ofReal))).continuousOn).mono
        (uIcc_of_le hle_x ▸ Subset.rfl)).intervalIntegrable_of_Icc hle_x
    · exact ((hK.mul ((Complex.continuous_ofReal.pow 2).mul
        (hds'_c.comp (continuous_const.mul Complex.continuous_ofReal))).continuousOn
        ).mono huIoc_sub).aestronglyMeasurable measurableSet_uIoc
    · refine Eventually.of_forall fun t ht ρ hρ ↦ ?_
      rw [uIoc_of_le hle_x] at ht
      have hρm : ρ ∈ Metric.closedBall ρ₀ 1 :=
        Metric.mem_closedBall.mpr (Metric.mem_ball.mp hρ).le
      exact (hB (ρ, t) ⟨hρm, ⟨ht.1.le, ht.2⟩⟩).trans (le_max_left B 0)
    · refine Eventually.of_forall fun t _ ρ _ ↦ ?_
      have hd1 : HasDerivAt (fun z : ℂ ↦ dslope Complex.sin 0 (z * (t : ℂ)))
          (ds' (ρ * (t : ℂ)) * (t : ℂ)) ρ := by
        simpa [Function.comp_def] using
          ((hds_diff (ρ * (t : ℂ))).hasDerivAt).comp ρ ((hasDerivAt_id ρ).mul_const (t : ℂ))
      exact ((hd1.const_mul (t : ℂ)).const_mul (transmutationKernel l q x t)).congr_deriv (by ring)
  have hmain : HasDerivAt (fun ρ : ℂ ↦ (x : ℂ) * dslope Complex.sin 0 (ρ * (x : ℂ)))
      ((x : ℂ) * (ds' (ρ₀ * (x : ℂ)) * (x : ℂ))) ρ₀ := by
    have hd1 : HasDerivAt (fun z : ℂ ↦ dslope Complex.sin 0 (z * (x : ℂ)))
        (ds' (ρ₀ * (x : ℂ)) * (x : ℂ)) ρ₀ := by
      simpa [Function.comp_def] using
        ((hds_diff (ρ₀ * (x : ℂ))).hasDerivAt).comp ρ₀ ((hasDerivAt_id ρ₀).mul_const (x : ℂ))
    exact hd1.const_mul (x : ℂ)
  exact (hmain.differentiableAt).add (hderiv.differentiableAt)

end

end SingularSturmLiouville
