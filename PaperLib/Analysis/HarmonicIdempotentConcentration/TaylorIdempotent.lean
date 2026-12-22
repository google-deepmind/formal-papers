module

public import Mathlib.Analysis.Fourier.AddCircle

import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Fourier Majorants, Idempotent Trigonometric Polynomials, and Taylor Gap Algebra

This module develops the continuous harmonic-analytic foundations on the additive circle
`AddCircle T` and the unit circle `UnitAddCircle` ($\mathbb{T} = \mathbb{R}/\mathbb{Z}$) underlying
concentration and peaking properties of idempotent trigonometric polynomials:
1. **Hardy–Littlewood Fourier majorants** (`AddCircle.IsFourierMajorant`): integrable functions
   $f, g : \mathrm{AddCircle}\,T \to \mathbb{C}$ whose Fourier coefficients $\widehat{g}(n)$
   are real and satisfy $\|\widehat{f}(n)\| \le \mathrm{Re}\,\widehat{g}(n)$, together with closure
   under pointwise conjugation (`AddCircle.IsFourierMajorant.conj`), $L^2$ and continuous products
   (`AddCircle.IsFourierMajorant.mul_of_memLp_two`,
   `AddCircle.IsFourierMajorant.mul_of_continuous`), and positive powers
   (`AddCircle.IsFourierMajorant.pow_of_continuous`).
2. **Idempotent trigonometric polynomials** (`AddCircle.trigIdempotent`,
   `AddCircle.IsIdempotentTrigPoly`) on `AddCircle T`: finite sums $\sum_{n \in S} e_n(x)$ with
   $0$–$1$ Fourier coefficients, self-majorization, reflection norm symmetry, and Parseval $L^2$
   cardinality identity (`AddCircle.integral_norm_sq_trigIdempotent`).
3. **Frequency-gap predicates and Taylor idempotents** (`AddCircle.HasFreqGapsGt`,
   `AddCircle.taylorIdempotent`, `AddCircle.taylorProdSupport`): one-sided idempotent exponential
   sums $T_H(x) = \sum_{h \in H} e_h(x)$ for $H \subset \mathbb{N}$ on `UnitAddCircle`, frequency
   dilation (`AddCircle.taylorIdempotent_map_mul`), strict $L^p$ positivity, and the
   product-dilation algebra $T_{H_1}(x) T_{H_2}(q \cdot x) = T_{H_{12}}(x)$ with gap preservation
   (`AddCircle.taylorIdempotent_mul_comp_nsmul`, `AddCircle.hasFreqGapsGt_taylorProdSupport`).

## Main declarations

- `AddCircle.IsFourierMajorant`, `AddCircle.isFourierMajorant_self_iff`,
  `AddCircle.IsFourierMajorant.conj`, `AddCircle.IsFourierMajorant.mul_of_memLp_two`,
  `AddCircle.IsFourierMajorant.mul_of_continuous`, `AddCircle.IsFourierMajorant.pow_of_continuous`:
  Hardy–Littlewood Fourier majorants on `AddCircle T` and algebraic closure laws.
- `AddCircle.trigIdempotent`, `AddCircle.fourierCoeff_trigIdempotent`,
  `AddCircle.integral_norm_sq_trigIdempotent`, `AddCircle.IsIdempotentTrigPoly`:
  idempotent trigonometric polynomials on `AddCircle T` and Parseval $L^2$ norm identity.
- `AddCircle.HasFreqGapsGt`, `AddCircle.hasFreqGapsGt_iff_natAbs`,
  `AddCircle.hasFreqGapsGt_map_mul`,
  `AddCircle.taylorIdempotent`, `AddCircle.fourierCoeff_taylorIdempotent`,
  `AddCircle.integral_norm_sq_taylorIdempotent`: frequency-gap sets and Taylor idempotents on
  `UnitAddCircle`.
- `AddCircle.taylorProdSupport`, `AddCircle.card_taylorProdSupport`,
  `AddCircle.taylorIdempotent_mul_comp_nsmul`, `AddCircle.hasFreqGapsGt_taylorProdSupport`:
  product-dilation support, exact cardinality, polynomial factorization, and gap preservation.

## Source correspondence

- `sec:hic-taylor` ↔ Module root
- `def:hic-fourier-majorant` ↔ `AddCircle.IsFourierMajorant`, `AddCircle.isFourierMajorant_iff`,
  `AddCircle.isFourierMajorant_self_iff`, `AddCircle.IsFourierMajorant.integrable_left`,
  `AddCircle.IsFourierMajorant.integrable_right`,
  `AddCircle.IsFourierMajorant.im_fourierCoeff_eq_zero`,
  `AddCircle.IsFourierMajorant.norm_fourierCoeff_le_re`,
  `AddCircle.IsFourierMajorant.re_fourierCoeff_nonneg`
- `prop:hic-fourier-majorant-closure` ↔ `AddCircle.IsFourierMajorant.conj`,
  `AddCircle.IsFourierMajorant.mul_of_memLp_two`, `AddCircle.IsFourierMajorant.mul_of_continuous`,
  `AddCircle.IsFourierMajorant.pow_of_continuous`, `AddCircle.isFourierMajorant_fourier`,
  `AddCircle.exists_isFourierMajorant_unitAddCircle`,
  `AddCircle.exists_not_isFourierMajorant_unitAddCircle`
- `def:hic-taylor-gap-idempotent` ↔ `AddCircle.trigIdempotent`, `AddCircle.trigIdempotent_apply`,
  `AddCircle.trigIdempotent_def`, `AddCircle.IsIdempotentTrigPoly`,
  `AddCircle.isIdempotentTrigPoly_iff`, `AddCircle.isIdempotentTrigPoly_trigIdempotent`,
  `AddCircle.exists_isIdempotentTrigPoly_unitAddCircle`,
  `AddCircle.exists_not_isIdempotentTrigPoly_unitAddCircle`,
  `AddCircle.HasFreqGapsGt`, `AddCircle.hasFreqGapsGt_iff`, `AddCircle.taylorIdempotent`,
  `AddCircle.taylorIdempotent_apply`, `AddCircle.taylorIdempotent_def`,
  `AddCircle.taylorProdSupport`, `AddCircle.taylorProdSupport_def`,
  `AddCircle.taylorProdSupport_empty_left`, `AddCircle.taylorProdSupport_empty_right`,
  `AddCircle.taylorProdSupport_eq_empty_iff`, `AddCircle.taylorProdSupport_singleton`
- `prop:hic-taylor-idempotent-basic` ↔ `AddCircle.continuous_trigIdempotent`,
  `AddCircle.integrable_trigIdempotent`, `AddCircle.memLp_trigIdempotent`,
  `AddCircle.fourierCoeff_trigIdempotent`, `AddCircle.isFourierMajorant_self_trigIdempotent`,
  `AddCircle.norm_trigIdempotent_neg`, `AddCircle.integral_norm_sq_trigIdempotent`,
  `AddCircle.hasFreqGapsGt_iff_natAbs`, `AddCircle.HasFreqGapsGt.mono`,
  `AddCircle.hasFreqGapsGt_empty`, `AddCircle.hasFreqGapsGt_singleton`,
  `AddCircle.exists_hasFreqGapsGt_card_two`, `AddCircle.exists_not_hasFreqGapsGt`,
  `AddCircle.hasFreqGapsGt_map_mul`, `AddCircle.taylorIdempotent_empty`,
  `AddCircle.taylorIdempotent_empty_eq`, `AddCircle.taylorIdempotent_zero`,
  `AddCircle.taylorIdempotent_eq_zero_iff`, `AddCircle.continuous_taylorIdempotent`,
  `AddCircle.integrable_taylorIdempotent`, `AddCircle.memLp_taylorIdempotent`,
  `AddCircle.isIdempotentTrigPoly_taylorIdempotent`, `AddCircle.fourierCoeff_taylorIdempotent`,
  `AddCircle.fourierCoeff_taylorIdempotent_natCast`,
  `AddCircle.fourierCoeff_taylorIdempotent_of_neg`, `AddCircle.norm_taylorIdempotent_le_card`,
  `AddCircle.isFourierMajorant_self_taylorIdempotent`, `AddCircle.taylorIdempotent_map_mul`,
  `AddCircle.norm_taylorIdempotent_neg`, `AddCircle.integral_norm_sq_taylorIdempotent`,
  `AddCircle.integral_norm_rpow_unitAddCircle_eq_intervalIntegral`,
  `AddCircle.integral_norm_rpow_taylorIdempotent_pos`,
  `AddCircle.intervalIntegral_norm_rpow_taylorIdempotent_pos`
- `thm:hic-taylor-product-dilation` ↔ `AddCircle.mem_taylorProdSupport_iff`,
  `AddCircle.taylorProdSupport_nonempty_iff`, `AddCircle.nonempty_taylorProdSupport`,
  `AddCircle.card_taylorProdSupport`, `AddCircle.taylorIdempotent_mul_comp_nsmul`,
  `AddCircle.hasFreqGapsGt_taylorProdSupport`
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace AddCircle

/-! ### Part 1: Hardy–Littlewood Fourier Majorants on `AddCircle T` -/

section FourierMajorant

variable {T : ℝ} [Fact (0 < T)]

private lemma memLp_haarAddCircle_of_continuous {f : AddCircle T → ℂ} (hf : Continuous f)
    (p : ℝ≥0∞) : MemLp f p haarAddCircle :=
  (hf.memLp_top_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    haarAddCircle).mono_exponent le_top

private lemma integrable_haarAddCircle_of_continuous {f : AddCircle T → ℂ} (hf : Continuous f) :
    Integrable f haarAddCircle :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma eq_ofReal_re_of_im_eq_zero {z : ℂ} (hz : z.im = 0) : z = (z.re : ℂ) :=
  Complex.ext (Complex.ofReal_re z.re).symm (hz.trans (Complex.ofReal_im z.re).symm)

private lemma fourierCoeff_conj {f : AddCircle T → ℂ} (hf : Integrable f haarAddCircle) (n : ℤ) :
    fourierCoeff (fun x ↦ starRingEnd ℂ (f x)) n = starRingEnd ℂ (fourierCoeff f (-n)) := by
  have hf1 : MemLp f 1 haarAddCircle := memLp_one_iff_integrable.mpr hf
  have hae : ⇑(star (hf1.toLp f) : Lp ℂ 1 (haarAddCircle (T := T))) =ᵐ[haarAddCircle]
      fun x ↦ starRingEnd ℂ (f x) := by
    filter_upwards [Lp.coeFn_star (hf1.toLp f), hf1.coeFn_toLp] with x hx₁ hx₂
    simpa [Pi.star_apply, RCLike.star_def, hx₂] using hx₁
  rw [← fourierCoeff_congr_ae hae, MeasureTheory.Lp.fourierCoeff_star, RCLike.star_def,
    fourierCoeff_congr_ae hf1.coeFn_toLp]

/-- A function $g : \mathrm{AddCircle}\,T \to \mathbb{C}$ is a *Hardy–Littlewood Fourier majorant*
of $f : \mathrm{AddCircle}\,T \to \mathbb{C}$ if both $f$ and $g$ are Haar-integrable and every
Fourier coefficient $\widehat{g}(n)$ ($n \in \mathbb{Z}$) has zero imaginary part and satisfies
$\|\widehat{f}(n)\| \le \mathrm{Re}\,\widehat{g}(n)$. -/
def IsFourierMajorant (f g : AddCircle T → ℂ) : Prop :=
  Integrable f haarAddCircle ∧ Integrable g haarAddCircle ∧
    ∀ n : ℤ, (fourierCoeff g n).im = 0 ∧ ‖fourierCoeff f n‖ ≤ (fourierCoeff g n).re

/-- Definitional characterization of `AddCircle.IsFourierMajorant`. -/
@[simp, grind =]
theorem isFourierMajorant_iff (f g : AddCircle T → ℂ) :
    IsFourierMajorant f g ↔
      Integrable f haarAddCircle ∧ Integrable g haarAddCircle ∧
        ∀ n : ℤ, (fourierCoeff g n).im = 0 ∧ ‖fourierCoeff f n‖ ≤ (fourierCoeff g n).re :=
  Iff.rfl

/-- Self-majorization characterization: $f$ is a Fourier majorant of itself if and only if $f$ is
Haar-integrable and every Fourier coefficient $\widehat{f}(n)$ is real and non-negative. -/
theorem isFourierMajorant_self_iff (f : AddCircle T → ℂ) :
    IsFourierMajorant f f ↔
      Integrable f haarAddCircle ∧
        ∀ n : ℤ, (fourierCoeff f n).im = 0 ∧ 0 ≤ (fourierCoeff f n).re := by
  refine ⟨fun ⟨hf, _, hcoeff⟩ ↦ ⟨hf, fun n ↦ ⟨(hcoeff n).1, (norm_nonneg _).trans (hcoeff n).2⟩⟩,
    fun ⟨hf, hcoeff⟩ ↦ ⟨hf, hf, fun n ↦ ⟨(hcoeff n).1, ?_⟩⟩⟩
  nth_rw 1 [eq_ofReal_re_of_im_eq_zero (hcoeff n).1]
  rw [Complex.norm_real, Real.norm_of_nonneg (hcoeff n).2]

/-- Haar integrability of the majorized function in `AddCircle.IsFourierMajorant`. -/
theorem IsFourierMajorant.integrable_left {f g : AddCircle T → ℂ}
    (h : IsFourierMajorant f g) : Integrable f haarAddCircle :=
  h.1

/-- Haar integrability of the majorant function in `AddCircle.IsFourierMajorant`. -/
theorem IsFourierMajorant.integrable_right {f g : AddCircle T → ℂ}
    (h : IsFourierMajorant f g) : Integrable g haarAddCircle :=
  h.2.1

/-- Every Fourier coefficient of a Fourier majorant has vanishing imaginary part. -/
theorem IsFourierMajorant.im_fourierCoeff_eq_zero {f g : AddCircle T → ℂ}
    (h : IsFourierMajorant f g) (n : ℤ) : (fourierCoeff g n).im = 0 :=
  (h.2.2 n).1

/-- Modewise Fourier coefficient bound $\|\widehat{f}(n)\| \le \mathrm{Re}\,\widehat{g}(n)$ for
`AddCircle.IsFourierMajorant`. -/
theorem IsFourierMajorant.norm_fourierCoeff_le_re {f g : AddCircle T → ℂ}
    (h : IsFourierMajorant f g) (n : ℤ) : ‖fourierCoeff f n‖ ≤ (fourierCoeff g n).re :=
  (h.2.2 n).2

/-- Every Fourier coefficient of a Fourier majorant has non-negative real part. -/
theorem IsFourierMajorant.re_fourierCoeff_nonneg {f g : AddCircle T → ℂ}
    (h : IsFourierMajorant f g) (n : ℤ) : 0 ≤ (fourierCoeff g n).re :=
  (norm_nonneg _).trans (h.norm_fourierCoeff_le_re n)

/-- Closure of `AddCircle.IsFourierMajorant` under pointwise complex conjugation. -/
theorem IsFourierMajorant.conj {f g : AddCircle T → ℂ} (h : IsFourierMajorant f g) :
    IsFourierMajorant (fun x ↦ starRingEnd ℂ (f x)) (fun x ↦ starRingEnd ℂ (g x)) := by
  refine ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp h.integrable_left,
    Complex.conjCLE.toContinuousLinearMap.integrable_comp h.integrable_right, fun n ↦ ?_⟩
  rw [fourierCoeff_conj h.integrable_left n, fourierCoeff_conj h.integrable_right n,
    Complex.conj_im, Complex.conj_re, RCLike.norm_conj]
  exact ⟨neg_eq_zero.mpr (h.im_fourierCoeff_eq_zero (-n)), h.norm_fourierCoeff_le_re (-n)⟩

/-- **Product closure of `AddCircle.IsFourierMajorant` in $L^2$**: if $f_1, g_1, f_2, g_2 \in L^2$
on `AddCircle T` satisfy `IsFourierMajorant f₁ g₁` and `IsFourierMajorant f₂ g₂`, then $f_1 f_2$ is
majorized by $g_1 g_2$. -/
theorem IsFourierMajorant.mul_of_memLp_two {f₁ g₁ f₂ g₂ : AddCircle T → ℂ}
    (hf₁ : MemLp f₁ 2 haarAddCircle) (hg₁ : MemLp g₁ 2 haarAddCircle)
    (hf₂ : MemLp f₂ 2 haarAddCircle) (hg₂ : MemLp g₂ 2 haarAddCircle)
    (h₁ : IsFourierMajorant f₁ g₁) (h₂ : IsFourierMajorant f₂ g₂) :
    IsFourierMajorant (f₁ * f₂) (g₁ * g₂) := by
  refine ⟨hf₁.integrable_mul hf₂, hg₁.integrable_mul hg₂, fun n ↦ ?_⟩
  let a : ℤ → ℂ := fun m ↦ fourierCoeff f₁ m * fourierCoeff f₂ (n - m)
  let b : ℤ → ℝ := fun m ↦ (fourierCoeff g₁ m).re * (fourierCoeff g₂ (n - m)).re
  have hg_conv : (fun m : ℤ ↦ fourierCoeff g₁ m * fourierCoeff g₂ (n - m)) =
      fun m : ℤ ↦ (b m : ℂ) := by
    ext m
    have hg₁m := eq_ofReal_re_of_im_eq_zero (h₁.im_fourierCoeff_eq_zero m)
    have hg₂m := eq_ofReal_re_of_im_eq_zero (h₂.im_fourierCoeff_eq_zero (n - m))
    rw [hg₁m, hg₂m, ← Complex.ofReal_mul]
  have hsum_g := hg₁.hasSum_fourierCoeff_mul hg₂ n
  rw [hg_conv] at hsum_g
  have him_sum : HasSum (fun _ : ℤ ↦ (0 : ℝ)) (fourierCoeff (g₁ * g₂) n).im := by
    simpa only [Complex.ofReal_im] using Complex.hasSum_im hsum_g
  have hre_sum : HasSum b (fourierCoeff (g₁ * g₂) n).re := by
    simpa only [Complex.ofReal_re] using Complex.hasSum_re hsum_g
  have him_zero : (fourierCoeff (g₁ * g₂) n).im = 0 := him_sum.unique hasSum_zero
  have ha_le : ∀ m : ℤ, ‖a m‖ ≤ b m := fun m ↦ by
    rw [norm_mul]
    exact mul_le_mul (h₁.norm_fourierCoeff_le_re m) (h₂.norm_fourierCoeff_le_re (n - m))
      (norm_nonneg _) (h₁.re_fourierCoeff_nonneg m)
  have hsumm_a : Summable fun m : ℤ ↦ ‖a m‖ :=
    Summable.of_nonneg_of_le (fun m ↦ norm_nonneg _) ha_le hre_sum.summable
  have hsum_f := hf₁.hasSum_fourierCoeff_mul hf₂ n
  refine ⟨him_zero, ?_⟩
  calc ‖fourierCoeff (f₁ * f₂) n‖
    _ = ‖∑' m : ℤ, a m‖ := by rw [hsum_f.tsum_eq]
    _ ≤ ∑' m : ℤ, ‖a m‖ := norm_tsum_le_tsum_norm hsumm_a
    _ ≤ ∑' m : ℤ, b m := hsumm_a.tsum_le_tsum ha_le hre_sum.summable
    _ = (fourierCoeff (g₁ * g₂) n).re := hre_sum.tsum_eq

/-- **Product closure of `AddCircle.IsFourierMajorant` for continuous functions**: if
$f_1, g_1, f_2, g_2 : \mathrm{AddCircle}\,T \to \mathbb{C}$ are continuous and satisfy
`IsFourierMajorant f₁ g₁` and `IsFourierMajorant f₂ g₂`, then
`IsFourierMajorant (f₁ * f₂) (g₁ * g₂)`. -/
theorem IsFourierMajorant.mul_of_continuous {f₁ g₁ f₂ g₂ : AddCircle T → ℂ}
    (hf₁ : Continuous f₁) (hg₁ : Continuous g₁)
    (hf₂ : Continuous f₂) (hg₂ : Continuous g₂)
    (h₁ : IsFourierMajorant f₁ g₁) (h₂ : IsFourierMajorant f₂ g₂) :
    IsFourierMajorant (f₁ * f₂) (g₁ * g₂) :=
  h₁.mul_of_memLp_two (memLp_haarAddCircle_of_continuous hf₁ 2)
    (memLp_haarAddCircle_of_continuous hg₁ 2) (memLp_haarAddCircle_of_continuous hf₂ 2)
    (memLp_haarAddCircle_of_continuous hg₂ 2) h₂

/-- **Positive power closure of `AddCircle.IsFourierMajorant` for continuous functions**: for every
integer $m \ge 1$, if $f, g : \mathrm{AddCircle}\,T \to \mathbb{C}$ are continuous and satisfy
`IsFourierMajorant f g`, then `IsFourierMajorant (f ^ m) (g ^ m)`. -/
theorem IsFourierMajorant.pow_of_continuous {f g : AddCircle T → ℂ} {m : ℕ} (hm : 1 ≤ m)
    (hf : Continuous f) (hg : Continuous g) (h : IsFourierMajorant f g) :
    IsFourierMajorant (f ^ m) (g ^ m) := by
  induction m, hm using Nat.le_induction with
  | base => simpa only [pow_one] using h
  | succ k _ ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul_of_continuous (hf.pow k) (hg.pow k) hf hg h

/-- Every Fourier monomial `fourier n` on `AddCircle T` majorizes itself under
`AddCircle.IsFourierMajorant`. -/
theorem isFourierMajorant_fourier (n : ℤ) :
    IsFourierMajorant (⇑(fourier (T := T) n)) (⇑(fourier (T := T) n)) := by
  rw [isFourierMajorant_self_iff]
  refine ⟨integrable_haarAddCircle_of_continuous (fourier n).continuous, fun m ↦ ?_⟩
  rw [fourierCoeff_fourier, Pi.single_apply]
  split_ifs <;> simp

end FourierMajorant

section FourierMajorantUnit

/-- Nontrivial positive witness for `AddCircle.IsFourierMajorant` on `UnitAddCircle`: the first
harmonic `fourier 1` is nonzero and majorizes itself. -/
theorem exists_isFourierMajorant_unitAddCircle :
    ∃ f g : UnitAddCircle → ℂ, f ≠ 0 ∧ IsFourierMajorant f g := by
  refine ⟨⇑(fourier (T := 1) 1), ⇑(fourier (T := 1) 1), ?_, isFourierMajorant_fourier 1⟩
  intro hzero
  have h0 : fourier (T := 1) 1 0 = 0 := congr_fun hzero 0
  rw [fourier_eval_zero] at h0
  exact one_ne_zero h0

/-- Non-tautology witness for `AddCircle.IsFourierMajorant` on `UnitAddCircle`: the continuous
constant function $-1$ fails to majorize itself since its zeroth Fourier coefficient is $-1 < 0$. -/
theorem exists_not_isFourierMajorant_unitAddCircle :
    ∃ f g : UnitAddCircle → ℂ, Continuous f ∧ Continuous g ∧ ¬ IsFourierMajorant f g := by
  refine ⟨fun _ ↦ (-1 : ℂ), fun _ ↦ (-1 : ℂ), continuous_const, continuous_const, fun h ↦ ?_⟩
  have hnn := h.re_fourierCoeff_nonneg 0
  have hfc : fourierCoeff (fun _ : UnitAddCircle ↦ (-1 : ℂ)) 0 = -1 := by
    rw [fourierCoeff_const, Pi.single_eq_same]
  rw [hfc] at hnn
  norm_num at hnn

end FourierMajorantUnit

/-! ### Part 2: Idempotent Trigonometric Polynomials on `AddCircle T` -/

section TrigIdempotentBasic

variable {T : ℝ}

/-- The idempotent trigonometric polynomial $\sum_{n \in S} e_n(x)$ on `AddCircle T` with finite
frequency support $S \subset \mathbb{Z}$. -/
noncomputable def trigIdempotent (S : Finset ℤ) (x : AddCircle T) : ℂ :=
  ∑ n ∈ S, fourier n x

/-- Pointwise character-sum evaluation of `AddCircle.trigIdempotent`. -/
@[simp, grind =]
lemma trigIdempotent_apply (S : Finset ℤ) (x : AddCircle T) :
    trigIdempotent S x = ∑ n ∈ S, fourier n x :=
  rfl

/-- Explicit function definition of `AddCircle.trigIdempotent`. -/
lemma trigIdempotent_def (S : Finset ℤ) :
    trigIdempotent (T := T) S = fun x ↦ ∑ n ∈ S, fourier n x :=
  rfl

/-- Continuity of `AddCircle.trigIdempotent` on `AddCircle T`. -/
@[fun_prop]
theorem continuous_trigIdempotent (S : Finset ℤ) :
    Continuous (trigIdempotent (T := T) S) := by
  rw [trigIdempotent_def]
  fun_prop

/-- Norm reflection symmetry $\|\sum_{n \in S} e_n(-x)\| = \|\sum_{n \in S} e_n(x)\|$ for
`AddCircle.trigIdempotent` on `AddCircle T`. -/
theorem norm_trigIdempotent_neg (S : Finset ℤ) (x : AddCircle T) :
    ‖trigIdempotent S (-x)‖ = ‖trigIdempotent S x‖ := by
  have hconj : trigIdempotent S (-x) = starRingEnd ℂ (trigIdempotent S x) := by
    rw [trigIdempotent_apply, trigIdempotent_apply, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [fourier_apply, smul_neg, fourier_neg']
  rw [hconj, RCLike.norm_conj]

/-- A function $f : \mathrm{AddCircle}\,T \to \mathbb{C}$ is an *idempotent trigonometric
polynomial* if $f = \sum_{n \in S} e_n$ for some finite frequency subset $S \subset \mathbb{Z}$
(so $f * f = f$ under circle convolution). -/
def IsIdempotentTrigPoly (f : AddCircle T → ℂ) : Prop :=
  ∃ S : Finset ℤ, f = trigIdempotent S

/-- Definitional characterization of `AddCircle.IsIdempotentTrigPoly`. -/
@[simp, grind =]
theorem isIdempotentTrigPoly_iff (f : AddCircle T → ℂ) :
    IsIdempotentTrigPoly f ↔ ∃ S : Finset ℤ, f = trigIdempotent S :=
  Iff.rfl

/-- Every `AddCircle.trigIdempotent` satisfies `AddCircle.IsIdempotentTrigPoly`. -/
theorem isIdempotentTrigPoly_trigIdempotent (S : Finset ℤ) :
    IsIdempotentTrigPoly (trigIdempotent (T := T) S) :=
  ⟨S, rfl⟩

end TrigIdempotentBasic

section TrigIdempotentFourier

variable {T : ℝ} [Fact (0 < T)]

/-- Haar integrability of `AddCircle.trigIdempotent` on `AddCircle T`. -/
theorem integrable_trigIdempotent (S : Finset ℤ) :
    Integrable (trigIdempotent (T := T) S) haarAddCircle :=
  integrable_haarAddCircle_of_continuous (continuous_trigIdempotent S)

/-- $L^p$ membership of `AddCircle.trigIdempotent` on `AddCircle T` for all $p \in [0, \infty]$. -/
theorem memLp_trigIdempotent (S : Finset ℤ) (p : ℝ≥0∞) :
    MemLp (trigIdempotent (T := T) S) p haarAddCircle :=
  memLp_haarAddCircle_of_continuous (continuous_trigIdempotent S) p

/-- Explicit $0$–$1$ Fourier coefficients of `AddCircle.trigIdempotent`: the $n$-th Fourier
coefficient equals $1$ if $n \in S$ and $0$ otherwise. -/
@[simp, grind =]
theorem fourierCoeff_trigIdempotent (S : Finset ℤ) (n : ℤ) :
    fourierCoeff (trigIdempotent (T := T) S) n = if n ∈ S then 1 else 0 := by
  have hfn : trigIdempotent (T := T) S = ∑ m ∈ S, fun x : AddCircle T ↦ fourier m x := by
    ext x
    simp [trigIdempotent_apply]
  rw [hfn, fourierCoeff_sum S (fun m x ↦ fourier m x)
    (fun m _ ↦ integrable_haarAddCircle_of_continuous (fourier m).continuous), Finset.sum_apply]
  simp_rw [fourierCoeff_fourier, Pi.single_apply]
  simp

/-- Every `AddCircle.trigIdempotent` has real non-negative Fourier coefficients, hence majorizes
itself under `AddCircle.IsFourierMajorant`. -/
theorem isFourierMajorant_self_trigIdempotent (S : Finset ℤ) :
    IsFourierMajorant (trigIdempotent (T := T) S) (trigIdempotent (T := T) S) := by
  rw [isFourierMajorant_self_iff]
  refine ⟨integrable_trigIdempotent S, fun n ↦ ?_⟩
  rw [fourierCoeff_trigIdempotent]
  split_ifs <;> simp

/-- Parseval $L^2$ identity for `AddCircle.trigIdempotent`:
$\int_{\mathrm{AddCircle}\,T} \|\sum_{n \in S} e_n(x)\|^2\,d\mu = |S|$. -/
theorem integral_norm_sq_trigIdempotent (S : Finset ℤ) :
    (∫ x : AddCircle T, ‖trigIdempotent S x‖ ^ 2 ∂haarAddCircle) = (S.card : ℝ) := by
  let F : Lp ℂ 2 (haarAddCircle (T := T)) :=
    (memLp_trigIdempotent S 2).toLp (trigIdempotent S)
  have hint : (∫ x : AddCircle T, ‖F x‖ ^ 2 ∂haarAddCircle) =
      ∫ x : AddCircle T, ‖trigIdempotent S x‖ ^ 2 ∂haarAddCircle := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_trigIdempotent S 2).coeFn_toLp] with x hx
    rw [hx]
  rw [← hint, ← tsum_sq_fourierCoeff F]
  have hterm : (fun n : ℤ ↦ ‖fourierCoeff F n‖ ^ 2) =
      fun n : ℤ ↦ if n ∈ S then (1 : ℝ) else 0 := by
    ext n
    rw [fourierCoeff_congr_ae (memLp_trigIdempotent S 2).coeFn_toLp, fourierCoeff_trigIdempotent]
    split_ifs <;> simp
  rw [hterm, tsum_eq_sum (s := S) (fun n hn ↦ by simp [hn]),
    Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ)) (fun n hn ↦ by simp [hn])]
  simp

end TrigIdempotentFourier

section TrigIdempotentUnit

/-- Nontrivial positive witness for `AddCircle.IsIdempotentTrigPoly` on `UnitAddCircle`:
`trigIdempotent {0}` is nonzero and is an idempotent trigonometric polynomial. -/
theorem exists_isIdempotentTrigPoly_unitAddCircle :
    ∃ f : UnitAddCircle → ℂ, f ≠ 0 ∧ IsIdempotentTrigPoly f := by
  refine ⟨trigIdempotent {0}, ?_, isIdempotentTrigPoly_trigIdempotent {0}⟩
  intro hzero
  have h0 : trigIdempotent (T := 1) {0} 0 = 0 := congr_fun hzero 0
  simp at h0

/-- Non-tautology witness for `AddCircle.IsIdempotentTrigPoly` on `UnitAddCircle`: the continuous
constant function $-1$ is not an idempotent trigonometric polynomial since its zeroth Fourier
coefficient is $-1 \notin \{0, 1\}$. -/
theorem exists_not_isIdempotentTrigPoly_unitAddCircle :
    ∃ f : UnitAddCircle → ℂ, Continuous f ∧ ¬ IsIdempotentTrigPoly f := by
  refine ⟨fun _ ↦ (-1 : ℂ), continuous_const, ?_⟩
  rintro ⟨S, hS⟩
  have hfc := congr_arg (fun g : UnitAddCircle → ℂ ↦ fourierCoeff g 0) hS
  simp only [fourierCoeff_const, Pi.single_eq_same, fourierCoeff_trigIdempotent] at hfc
  split_ifs at hfc <;> norm_num at hfc

end TrigIdempotentUnit

/-! ### Part 3: Frequency-Gap Sets, Taylor Idempotents, and Product-Dilation Algebra -/

section TaylorGapAlgebra

/-- A finite subset $H \subset \mathbb{N}$ *has frequency gaps strictly greater than $N$* if
$k + N < k'$ whenever $k, k' \in H$ satisfy $k < k'$. -/
def HasFreqGapsGt (N : ℕ) (H : Finset ℕ) : Prop :=
  ∀ k ∈ H, ∀ k' ∈ H, k < k' → k + N < k'

/-- Definitional characterization of `AddCircle.HasFreqGapsGt`. -/
@[simp, grind =]
theorem hasFreqGapsGt_iff (N : ℕ) (H : Finset ℕ) :
    HasFreqGapsGt N H ↔ ∀ k ∈ H, ∀ k' ∈ H, k < k' → k + N < k' :=
  Iff.rfl

/-- Symmetric characterization of `AddCircle.HasFreqGapsGt` via `Int.natAbs`: $H$ has frequency
gaps strictly greater than $N$ if and only if $N < |k - k'|$ for all distinct $k, k' \in H$. -/
theorem hasFreqGapsGt_iff_natAbs (N : ℕ) (H : Finset ℕ) :
    HasFreqGapsGt N H ↔
      ∀ k ∈ H, ∀ k' ∈ H, k ≠ k' → N < Int.natAbs ((k : ℤ) - (k' : ℤ)) := by
  refine ⟨fun h k hk k' hk' hne ↦ ?_, fun h k hk k' hk' hlt ↦ ?_⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hgap := h k hk k' hk' hlt
      omega
    · have hgap := h k' hk' k hk hgt
      omega
  · have hgap := h k hk k' hk' hlt.ne
    omega

/-- Monotonicity of `AddCircle.HasFreqGapsGt` in the gap threshold and under subset inclusion. -/
theorem HasFreqGapsGt.mono {M N : ℕ} {H₁ H₂ : Finset ℕ} (h : HasFreqGapsGt N H₂)
    (hMN : M ≤ N) (hsub : H₁ ⊆ H₂) :
    HasFreqGapsGt M H₁ := fun k hk k' hk' hlt ↦ by
  have hgap := h k (hsub hk) k' (hsub hk') hlt
  omega

/-- The empty frequency set satisfies `AddCircle.HasFreqGapsGt` for every $N \in \mathbb{N}$. -/
theorem hasFreqGapsGt_empty (N : ℕ) : HasFreqGapsGt N ∅ := by
  simp

/-- Every singleton frequency set $\{a\}$ satisfies `AddCircle.HasFreqGapsGt` for every
$N \in \mathbb{N}$. -/
theorem hasFreqGapsGt_singleton (N a : ℕ) : HasFreqGapsGt N {a} := by
  simp

/-- Nontrivial two-element positive witness for `AddCircle.HasFreqGapsGt`: for every
$N \in \mathbb{N}$, $\{0, N + 1\}$ has cardinality $2$ and frequency gaps strictly greater than
$N$. -/
theorem exists_hasFreqGapsGt_card_two (N : ℕ) :
    ∃ H : Finset ℕ, H.card = 2 ∧ HasFreqGapsGt N H := by
  refine ⟨{0, N + 1}, Finset.card_pair (by omega), ?_⟩
  intro k hk k' hk' hlt
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk hk'
  rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl <;> omega

/-- Non-tautology witness for `AddCircle.HasFreqGapsGt`: for every $N \in \mathbb{N}$, the
two-element set $\{0, 1\}$ fails `AddCircle.HasFreqGapsGt (N + 1)`. -/
theorem exists_not_hasFreqGapsGt (N : ℕ) :
    ∃ H : Finset ℕ, ¬ HasFreqGapsGt (N + 1) H := by
  refine ⟨{0, 1}, fun h ↦ ?_⟩
  have hgap := h 0 (by simp) 1 (by simp) (by omega)
  omega

/-- Multiple-frequency gap amplification: if $N < \nu$, dilating any finite subset
$H \subset \mathbb{N}$
by $h \mapsto \nu h$ yields a frequency set satisfying `AddCircle.HasFreqGapsGt N`. -/
theorem hasFreqGapsGt_map_mul {N ν : ℕ} (hν : N < ν) (H : Finset ℕ) :
    HasFreqGapsGt N (H.map ⟨fun h ↦ ν * h, mul_right_injective₀ (by omega)⟩) := by
  intro k hk k' hk' hlt
  rcases Finset.mem_map.mp hk with ⟨a, _, rfl⟩
  rcases Finset.mem_map.mp hk' with ⟨b, _, rfl⟩
  dsimp only [Function.Embedding.coeFn_mk] at hlt ⊢
  have hab : a + 1 ≤ b := by
    have hlt' : a < b := lt_of_mul_lt_mul_left hlt (Nat.zero_le ν)
    omega
  calc ν * a + N < ν * a + ν := Nat.add_lt_add_left hν (ν * a)
    _ = ν * (a + 1) := by ring
    _ ≤ ν * b := Nat.mul_le_mul_left ν hab

/-- The one-sided Taylor idempotent trigonometric polynomial
$T_H(x) = \sum_{h \in H} e_h(x)$ on `UnitAddCircle` associated to a finite subset
$H \subset \mathbb{N}$. -/
noncomputable def taylorIdempotent (H : Finset ℕ) : UnitAddCircle → ℂ :=
  trigIdempotent (H.map ⟨Nat.cast, Nat.cast_injective⟩)

/-- Pointwise character-sum evaluation of `AddCircle.taylorIdempotent`. -/
@[simp, grind =]
lemma taylorIdempotent_apply (H : Finset ℕ) (x : UnitAddCircle) :
    taylorIdempotent H x = ∑ h ∈ H, fourier (h : ℤ) x := by
  rw [taylorIdempotent, trigIdempotent_apply, Finset.sum_map]
  rfl

/-- Explicit definition of `AddCircle.taylorIdempotent` in terms of `AddCircle.trigIdempotent`. -/
lemma taylorIdempotent_def (H : Finset ℕ) :
    taylorIdempotent H = trigIdempotent (H.map ⟨Nat.cast, Nat.cast_injective⟩) :=
  rfl

/-- The Taylor idempotent of the empty set evaluates to $0$ at every point. -/
theorem taylorIdempotent_empty (x : UnitAddCircle) :
    taylorIdempotent ∅ x = 0 := by
  simp

/-- The unapplied Taylor idempotent of the empty set is the zero function. -/
@[simp]
theorem taylorIdempotent_empty_eq :
    taylorIdempotent ∅ = 0 :=
  funext taylorIdempotent_empty

/-- At $0 \in \mathrm{UnitAddCircle}$, `AddCircle.taylorIdempotent` evaluates to $|H|$. -/
theorem taylorIdempotent_zero (H : Finset ℕ) :
    taylorIdempotent H 0 = (H.card : ℂ) := by
  simp

/-- `AddCircle.taylorIdempotent H` vanishes identically if and only if $H = \emptyset$. -/
@[simp]
theorem taylorIdempotent_eq_zero_iff {H : Finset ℕ} :
    taylorIdempotent H = 0 ↔ H = ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ taylorIdempotent_empty_eq⟩
  have h0 : taylorIdempotent H 0 = 0 := congr_fun h 0
  rw [taylorIdempotent_zero, Nat.cast_eq_zero, Finset.card_eq_zero] at h0
  exact h0

/-- Continuity of `AddCircle.taylorIdempotent` on `UnitAddCircle`. -/
@[fun_prop]
theorem continuous_taylorIdempotent (H : Finset ℕ) :
    Continuous (taylorIdempotent H) := by
  rw [taylorIdempotent_def]
  exact continuous_trigIdempotent _

/-- Haar integrability of `AddCircle.taylorIdempotent` on `UnitAddCircle`. -/
theorem integrable_taylorIdempotent (H : Finset ℕ) :
    Integrable (taylorIdempotent H) haarAddCircle := by
  rw [taylorIdempotent_def]
  exact integrable_trigIdempotent _

/-- $L^p$ membership of `AddCircle.taylorIdempotent` on `UnitAddCircle` for all
$p \in [0, \infty]$. -/
theorem memLp_taylorIdempotent (H : Finset ℕ) (p : ℝ≥0∞) :
    MemLp (taylorIdempotent H) p haarAddCircle := by
  rw [taylorIdempotent_def]
  exact memLp_trigIdempotent _ p

/-- Every `AddCircle.taylorIdempotent` satisfies `AddCircle.IsIdempotentTrigPoly`. -/
theorem isIdempotentTrigPoly_taylorIdempotent (H : Finset ℕ) :
    IsIdempotentTrigPoly (taylorIdempotent H) := by
  rw [taylorIdempotent_def]
  exact isIdempotentTrigPoly_trigIdempotent _

/-- Explicit Fourier coefficients of `AddCircle.taylorIdempotent`: $\widehat{T_H}(n) = 1$ if $n$
lies in the cast image of $H$ in $\mathbb{Z}$, and $0$ otherwise. -/
@[simp, grind =]
theorem fourierCoeff_taylorIdempotent (H : Finset ℕ) (n : ℤ) :
    fourierCoeff (taylorIdempotent H) n =
      if n ∈ H.map ⟨Nat.cast, Nat.cast_injective⟩ then 1 else 0 := by
  rw [taylorIdempotent_def, fourierCoeff_trigIdempotent]

/-- At a non-negative frequency $h \in \mathbb{N}$, $\widehat{T_H}(h) = 1$ if $h \in H$ and $0$
otherwise. -/
theorem fourierCoeff_taylorIdempotent_natCast (H : Finset ℕ) (h : ℕ) :
    fourierCoeff (taylorIdempotent H) (h : ℤ) = if h ∈ H then 1 else 0 := by
  rw [fourierCoeff_taylorIdempotent]
  simp

/-- Every `AddCircle.taylorIdempotent` has vanishing Fourier coefficients at all negative
frequencies $n < 0$. -/
theorem fourierCoeff_taylorIdempotent_of_neg (H : Finset ℕ) {n : ℤ} (hn : n < 0) :
    fourierCoeff (taylorIdempotent H) n = 0 := by
  rw [fourierCoeff_taylorIdempotent, ite_eq_right_iff]
  intro hmem
  rcases Finset.mem_map.mp hmem with ⟨h, _, hnh⟩
  exact False.elim (not_le_of_gt hn (hnh ▸ Int.natCast_nonneg h))

/-- Pointwise triangle-inequality bound $\|T_H(x)\| \le |H|$ for `AddCircle.taylorIdempotent`. -/
theorem norm_taylorIdempotent_le_card (H : Finset ℕ) (x : UnitAddCircle) :
    ‖taylorIdempotent H x‖ ≤ (H.card : ℝ) := by
  rw [taylorIdempotent_apply]
  calc ‖∑ h ∈ H, fourier (h : ℤ) x‖
    _ ≤ ∑ h ∈ H, ‖fourier (h : ℤ) x‖ := norm_sum_le H _
    _ = ∑ _h ∈ H, (1 : ℝ) := Finset.sum_congr rfl fun h _ ↦ by
        rw [fourier_apply, Circle.norm_coe]
    _ = (H.card : ℝ) := by simp

/-- Every `AddCircle.taylorIdempotent` majorizes itself under `AddCircle.IsFourierMajorant`. -/
theorem isFourierMajorant_self_taylorIdempotent (H : Finset ℕ) :
    IsFourierMajorant (taylorIdempotent H) (taylorIdempotent H) := by
  rw [taylorIdempotent_def]
  exact isFourierMajorant_self_trigIdempotent _

private lemma fourier_natCast_nsmul (q h : ℕ) (x : UnitAddCircle) :
    fourier (h : ℤ) (q • x) = fourier ((q * h : ℕ) : ℤ) x := by
  simp only [fourier_apply, ← natCast_zsmul, smul_smul, Nat.cast_mul, mul_comm]

/-- Frequency dilation identity for `AddCircle.taylorIdempotent`: for $\nu > 0$, dilating $H$ by
$h \mapsto \nu h$ evaluates at $x \in \mathrm{UnitAddCircle}$ to $T_H(\nu \cdot x)$. -/
theorem taylorIdempotent_map_mul {ν : ℕ} (hν : 0 < ν) (H : Finset ℕ) (x : UnitAddCircle) :
    taylorIdempotent (H.map ⟨fun h ↦ ν * h, mul_right_injective₀ hν.ne'⟩) x =
      taylorIdempotent H (ν • x) := by
  rw [taylorIdempotent_apply, taylorIdempotent_apply, Finset.sum_map]
  exact Finset.sum_congr rfl fun h _ ↦ (fourier_natCast_nsmul ν h x).symm

/-- Norm reflection symmetry $\|T_H(-x)\| = \|T_H(x)\|$ on `UnitAddCircle`. -/
theorem norm_taylorIdempotent_neg (H : Finset ℕ) (x : UnitAddCircle) :
    ‖taylorIdempotent H (-x)‖ = ‖taylorIdempotent H x‖ := by
  rw [taylorIdempotent_def]
  exact norm_trigIdempotent_neg _ x

/-- Parseval $L^2$ identity for `AddCircle.taylorIdempotent` on `UnitAddCircle`:
$\int_{\mathrm{UnitAddCircle}} \|T_H(x)\|^2\,dx = |H|$. -/
theorem integral_norm_sq_taylorIdempotent (H : Finset ℕ) :
    (∫ x : UnitAddCircle, ‖taylorIdempotent H x‖ ^ 2) = (H.card : ℝ) := by
  have hhaar :=
    integral_haarAddCircle (T := 1) (f := fun x : UnitAddCircle ↦ ‖taylorIdempotent H x‖ ^ 2)
  rw [inv_one, one_smul] at hhaar
  rw [← hhaar, taylorIdempotent_def, integral_norm_sq_trigIdempotent, Finset.card_map]

/-- Period-one fundamental-domain identity on `UnitAddCircle`: for any function
$f : \mathrm{UnitAddCircle} \to \mathbb{C}$ and exponents/endpoints $p, a \in \mathbb{R}$,
$\int_{\mathrm{UnitAddCircle}} \|f(u)\|^p\,du = \int_a^{a+1} \|f(\bar{x})\|^p\,dx$. -/
theorem integral_norm_rpow_unitAddCircle_eq_intervalIntegral (f : UnitAddCircle → ℂ) (p a : ℝ) :
    (∫ u : UnitAddCircle, ‖f u‖ ^ p) = ∫ x in a..(a + 1), ‖f (x : UnitAddCircle)‖ ^ p :=
  (UnitAddCircle.intervalIntegral_preimage a fun u ↦ ‖f u‖ ^ p).symm

/-- Strict positivity of the torus $L^p$ integral
$\int_{\mathrm{UnitAddCircle}} \|T_H(x)\|^p\,dx > 0$
for nonempty $H \subset \mathbb{N}$ and $p > 0$. -/
theorem integral_norm_rpow_taylorIdempotent_pos {H : Finset ℕ} (hH : H.Nonempty)
    {p : ℝ} (hp : 0 < p) :
    0 < ∫ x : UnitAddCircle, ‖taylorIdempotent H x‖ ^ p := by
  have hcont : Continuous fun x : UnitAddCircle ↦ ‖taylorIdempotent H x‖ ^ p :=
    (continuous_taylorIdempotent H).norm.rpow_const fun _ ↦ Or.inr hp.le
  refine (integral_pos_iff_support_of_nonneg (fun x ↦ Real.rpow_nonneg (norm_nonneg _) p)
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr ?_
  refine hcont.isOpen_support.measure_pos volume ⟨0, ?_⟩
  rw [Function.mem_support, taylorIdempotent_zero, Complex.norm_natCast]
  exact (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hH.card_pos) p).ne'

/-- Strict positivity of the unit-interval integral $\int_0^1 \|T_H(\bar{x})\|^p\,dx > 0$ for
nonempty $H \subset \mathbb{N}$ and $p > 0$. -/
theorem intervalIntegral_norm_rpow_taylorIdempotent_pos {H : Finset ℕ} (hH : H.Nonempty)
    {p : ℝ} (hp : 0 < p) :
    0 < ∫ x in (0 : ℝ)..1, ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p := by
  have heq := integral_norm_rpow_unitAddCircle_eq_intervalIntegral (taylorIdempotent H) p 0
  rw [zero_add] at heq
  rw [← heq]
  exact integral_norm_rpow_taylorIdempotent_pos hH hp

/-- Combined frequency support $\{h_1 + q h_2 : h_1 \in H_1,\; h_2 \in H_2\}$ of the dilated
product $T_{H_1}(x) T_{H_2}(q \cdot x)$. -/
def taylorProdSupport (q : ℕ) (H₁ H₂ : Finset ℕ) : Finset ℕ :=
  (H₁ ×ˢ H₂).image fun p ↦ p.1 + q * p.2

/-- Explicit definition of `AddCircle.taylorProdSupport`. -/
lemma taylorProdSupport_def (q : ℕ) (H₁ H₂ : Finset ℕ) :
    taylorProdSupport q H₁ H₂ = (H₁ ×ˢ H₂).image fun p ↦ p.1 + q * p.2 :=
  rfl

/-- Membership characterization for `AddCircle.taylorProdSupport`. -/
@[simp, grind =]
theorem mem_taylorProdSupport_iff {q : ℕ} {H₁ H₂ : Finset ℕ} {m : ℕ} :
    m ∈ taylorProdSupport q H₁ H₂ ↔ ∃ h₁ ∈ H₁, ∃ h₂ ∈ H₂, h₁ + q * h₂ = m := by
  simp only [taylorProdSupport, Finset.mem_image, Finset.mem_product, Prod.exists]
  aesop

/-- `AddCircle.taylorProdSupport` with empty left factor is empty. -/
@[simp]
theorem taylorProdSupport_empty_left (q : ℕ) (H₂ : Finset ℕ) :
    taylorProdSupport q ∅ H₂ = ∅ := by
  simp [taylorProdSupport]

/-- `AddCircle.taylorProdSupport` with empty right factor is empty. -/
@[simp]
theorem taylorProdSupport_empty_right (q : ℕ) (H₁ : Finset ℕ) :
    taylorProdSupport q H₁ ∅ = ∅ := by
  simp [taylorProdSupport]

/-- `AddCircle.taylorProdSupport` is empty if and only if at least one factor is empty. -/
@[simp]
theorem taylorProdSupport_eq_empty_iff {q : ℕ} {H₁ H₂ : Finset ℕ} :
    taylorProdSupport q H₁ H₂ = ∅ ↔ H₁ = ∅ ∨ H₂ = ∅ := by
  simp [taylorProdSupport]

/-- `AddCircle.taylorProdSupport` on singleton factors $\{a\}$ and $\{b\}$ equals $\{a + q b\}$. -/
@[simp]
theorem taylorProdSupport_singleton (q a b : ℕ) :
    taylorProdSupport q {a} {b} = {a + q * b} := by
  simp [taylorProdSupport]

/-- `AddCircle.taylorProdSupport` is nonempty if and only if both factors are nonempty. -/
@[simp]
theorem taylorProdSupport_nonempty_iff {q : ℕ} {H₁ H₂ : Finset ℕ} :
    (taylorProdSupport q H₁ H₂).Nonempty ↔ H₁.Nonempty ∧ H₂.Nonempty := by
  simp [taylorProdSupport]

/-- Nonemptiness of `AddCircle.taylorProdSupport` from nonempty factors. -/
theorem nonempty_taylorProdSupport (q : ℕ) {H₁ H₂ : Finset ℕ}
    (h₁ : H₁.Nonempty) (h₂ : H₂.Nonempty) :
    (taylorProdSupport q H₁ H₂).Nonempty :=
  taylorProdSupport_nonempty_iff.mpr ⟨h₁, h₂⟩

private lemma mul_add_le_mul_of_hasFreqGapsGt {N : ℕ} {H : Finset ℕ}
    (hgap : HasFreqGapsGt N H) (q : ℕ) {b₁ b₂ : ℕ} (hb₁ : b₁ ∈ H) (hb₂ : b₂ ∈ H)
    (hlt : b₁ < b₂) :
    q * b₁ + q * (N + 1) ≤ q * b₂ := by
  have hb_gap : b₁ + (N + 1) ≤ b₂ := by
    have := hgap b₁ hb₁ b₂ hb₂ hlt
    omega
  calc q * b₁ + q * (N + 1) = q * (b₁ + (N + 1)) := by ring
    _ ≤ q * b₂ := Nat.mul_le_mul_left q hb_gap

private lemma injOn_add_mul_of_hasFreqGapsGt {M N q : ℕ} {H₁ H₂ : Finset ℕ}
    (hM : ∀ h ∈ H₁, h < M) (hgap₂ : HasFreqGapsGt N H₂) (hMq : M ≤ q * (N + 1)) :
    Set.InjOn (fun p : ℕ × ℕ ↦ p.1 + q * p.2)
      ((H₁ ×ˢ H₂ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  rintro ⟨a₁, b₁⟩ hab₁ ⟨a₂, b₂⟩ hab₂ heq
  simp only [Finset.mem_coe, Finset.mem_product] at hab₁ hab₂
  dsimp only at heq
  rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
  · have := mul_add_le_mul_of_hasFreqGapsGt hgap₂ q hab₁.2 hab₂.2 hlt
    have := hM a₁ hab₁.1
    omega
  · exact Prod.ext (by omega) rfl
  · have := mul_add_le_mul_of_hasFreqGapsGt hgap₂ q hab₂.2 hab₁.2 hgt
    have := hM a₂ hab₂.1
    omega

/-- Exact cardinality $|H_{12}| = |H_1| \cdot |H_2|$ of `AddCircle.taylorProdSupport` when every
$h \in H_1$ satisfies $h < M$, $H_2$ satisfies `AddCircle.HasFreqGapsGt N H₂`, and
$M \le q (N + 1)$. -/
theorem card_taylorProdSupport {M N q : ℕ} {H₁ H₂ : Finset ℕ}
    (hM : ∀ h ∈ H₁, h < M) (hgap₂ : HasFreqGapsGt N H₂) (hMq : M ≤ q * (N + 1)) :
    (taylorProdSupport q H₁ H₂).card = H₁.card * H₂.card := by
  rw [taylorProdSupport,
    Finset.card_image_of_injOn (injOn_add_mul_of_hasFreqGapsGt hM hgap₂ hMq),
    Finset.card_product]

/-- **Product-dilation identity for Taylor gap idempotents**: if every $h \in H_1$ satisfies
$h < M$, $H_2$ has frequency gaps strictly greater than $N$, and $M \le q (N + 1)$, then
$T_{H_1}(x) T_{H_2}(q \cdot x) = T_{H_{12}}(x)$ where
$H_{12} = \mathrm{taylorProdSupport}\,q\,H_1\,H_2$. -/
theorem taylorIdempotent_mul_comp_nsmul {M N q : ℕ} {H₁ H₂ : Finset ℕ}
    (hM : ∀ h ∈ H₁, h < M) (hgap₂ : HasFreqGapsGt N H₂) (hMq : M ≤ q * (N + 1))
    (x : UnitAddCircle) :
    taylorIdempotent H₁ x * taylorIdempotent H₂ (q • x) =
      taylorIdempotent (taylorProdSupport q H₁ H₂) x := by
  rw [taylorIdempotent_apply, taylorIdempotent_apply, taylorIdempotent_apply,
    taylorProdSupport, Finset.sum_image (injOn_add_mul_of_hasFreqGapsGt hM hgap₂ hMq),
    Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [fourier_natCast_nsmul, ← fourier_add]
  congr 1

/-- **Gap preservation under product-dilation**: if every $h \in H_1$ satisfies $h < M$, $H_1$ has
frequency gaps strictly greater than $G$, $H_2$ has frequency gaps strictly greater than $N$, and
$M + G \le q (N + 1)$, then `AddCircle.taylorProdSupport q H₁ H₂` also has frequency gaps strictly
greater than $G$. -/
theorem hasFreqGapsGt_taylorProdSupport {M N G q : ℕ} {H₁ H₂ : Finset ℕ}
    (hM : ∀ h ∈ H₁, h < M) (hgap₁ : HasFreqGapsGt G H₁) (hgap₂ : HasFreqGapsGt N H₂)
    (hMGq : M + G ≤ q * (N + 1)) :
    HasFreqGapsGt G (taylorProdSupport q H₁ H₂) := by
  intro k hk k' hk' hlt
  rcases mem_taylorProdSupport_iff.mp hk with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
  rcases mem_taylorProdSupport_iff.mp hk' with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
  rcases lt_trichotomy b₁ b₂ with hblt | rfl | hbgt
  · have := mul_add_le_mul_of_hasFreqGapsGt hgap₂ q hb₁ hb₂ hblt
    have := hM a₁ ha₁
    omega
  · have := hgap₁ a₁ ha₁ a₂ ha₂ (by omega)
    omega
  · have := mul_add_le_mul_of_hasFreqGapsGt hgap₂ q hb₂ hb₁ hbgt
    have := hM a₂ ha₂
    omega

end TaylorGapAlgebra

end AddCircle
