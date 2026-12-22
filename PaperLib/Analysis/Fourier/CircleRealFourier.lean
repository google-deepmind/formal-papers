module

public import PaperLib.Analysis.Fourier.CircleRieszProjection
public import TauCeti.Analysis.Sobolev.Circle.Basic

/-!
# Real Trigonometric Fourier Analysis on `AddCircle (2π)`

Real trigonometric cosine and sine modes, real Euler–Fourier coefficients, their bridge to complex
Pontryagin–Fourier coefficients, Parseval's identity, `L²` convergence of real Fourier partial sums,
and uniform and `L²` density of rational trigonometric polynomials on `AddCircle (2 * Real.pi)`,
proved under standard Lean axioms.

The mode definitions specialize `AddCircle.realFourierCos` / `AddCircle.realFourierSin` from
`PaperLib.Analysis.Approximation.HaarSubspace` to period `2 * Real.pi`, and `Integrable`-guarded
bridges connect `realCosCoeff`, `realSinCoeff`, and `realFourierPartialSum` to the general-period
`CircleRieszProjection` carriers (`AddCircle.realCosCoeff`, `AddCircle.realSinCoeff`, and
`AddCircle.realFourierPartialSum`).

## Main definitions

* `PaperLib.AddCircle.realCosMode`, `PaperLib.AddCircle.realSinMode`: real cosine and sine modes on
  `AddCircle (2 * Real.pi)`.
* `PaperLib.AddCircle.realCosCoeff`, `PaperLib.AddCircle.realSinCoeff`: real Euler–Fourier
  coefficients on `AddCircle (2 * Real.pi)`.
* `PaperLib.AddCircle.realFourierPartialSum`: the `N`-th real trigonometric Fourier partial sum.
* `PaperLib.AddCircle.realTrigModeContinuousSet`: the set of real trigonometric harmonics as
  continuous functions.

## Main results

* `PaperLib.AddCircle.fourierCoeff_ofReal_nat`,
  `PaperLib.AddCircle.norm_sq_fourierCoeff_ofReal_add_neg`: complex Fourier bridge and modulus
  identities.
* `PaperLib.AddCircle.hasSum_realFourierCoeff_sq`,
  `PaperLib.AddCircle.integral_sq_eq_realCosCoeff_zero_add_tsum`: real Parseval identity.
* `PaperLib.AddCircle.tendsto_realFourierPartialSum_Lp`,
  `PaperLib.AddCircle.span_rat_realTrigModeContinuousSet_closure_eq_top`: `L²` convergence of real
  Fourier partial sums and uniform density of rational trigonometric polynomials.

## References

* A. Zygmund, *Trigonometric Series*, 3rd ed., Cambridge University Press, 2002,
  ISBN 978-0-521-81805-6.
* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, 1987, ISBN 978-0-07-054234-1.
* Holger Boche, Volker Pohl, H. Vincent Poor, *Arithmetic Complexity of Solutions of the
  Dirichlet Problem*, arXiv:2601.06954 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Complex
open _root_.AddCircle (haarAddCircle integral_haarAddCircle)
open scoped ENNReal NNReal Real InnerProductSpace

namespace PaperLib

namespace AddCircle

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

noncomputable section

/-! ### Part 1: Real Trigonometric Modes -/

/-- The `n`-th real cosine mode `θ ↦ cos (n θ)` on `AddCircle (2 * Real.pi)`,
specializing `AddCircle.realFourierCos (2 * Real.pi)`. -/
@[expose] def realCosMode (n : ℕ) (θ : AddCircle (2 * Real.pi)) : ℝ :=
  _root_.AddCircle.realFourierCos (2 * Real.pi) n θ

/-- The `n`-th real sine mode `θ ↦ sin (n θ)` on `AddCircle (2 * Real.pi)`,
specializing `AddCircle.realFourierSin (2 * Real.pi)`. -/
@[expose] def realSinMode (n : ℕ) (θ : AddCircle (2 * Real.pi)) : ℝ :=
  _root_.AddCircle.realFourierSin (2 * Real.pi) n θ

@[grind =] theorem realCosMode_apply (n : ℕ) (θ : AddCircle (2 * Real.pi)) :
    realCosMode n θ = (AddCircle.fourier (n : ℤ) θ).re := by
  rw [realCosMode, _root_.AddCircle.realFourierCos_apply]

@[grind =] theorem realSinMode_apply (n : ℕ) (θ : AddCircle (2 * Real.pi)) :
    realSinMode n θ = (AddCircle.fourier (n : ℤ) θ).im := by
  rw [realSinMode, _root_.AddCircle.realFourierSin_apply]

private lemma fourier_twoPi_coe_apply (k : ℤ) (t : ℝ) :
    AddCircle.fourier (T := 2 * Real.pi) k (t : AddCircle (2 * Real.pi)) =
      Complex.exp (((k : ℝ) * t : ℝ) * Complex.I) := by
  rw [AddCircle.fourier_coe_apply]; congr 1
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  push_cast; field_simp

@[simp, grind =] theorem realCosMode_coe (n : ℕ) (t : ℝ) :
    realCosMode n (t : AddCircle (2 * Real.pi)) = Real.cos (n * t) := by
  rw [realCosMode_apply, fourier_twoPi_coe_apply, Complex.exp_ofReal_mul_I_re, Int.cast_natCast]

@[simp, grind =] theorem realSinMode_coe (n : ℕ) (t : ℝ) :
    realSinMode n (t : AddCircle (2 * Real.pi)) = Real.sin (n * t) := by
  rw [realSinMode_apply, fourier_twoPi_coe_apply, Complex.exp_ofReal_mul_I_im, Int.cast_natCast]

@[simp] theorem realCosMode_zero (θ : AddCircle (2 * Real.pi)) : realCosMode 0 θ = 1 := by
  simp [realCosMode_apply]

@[simp] theorem realSinMode_zero (θ : AddCircle (2 * Real.pi)) : realSinMode 0 θ = 0 := by
  simp [realSinMode_apply]

theorem abs_realCosMode_le_one (n : ℕ) (θ : AddCircle (2 * Real.pi)) : |realCosMode n θ| ≤ 1 := by
  rw [realCosMode_apply]
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [AddCircle.fourier_apply, Circle.norm_coe])

theorem abs_realSinMode_le_one (n : ℕ) (θ : AddCircle (2 * Real.pi)) : |realSinMode n θ| ≤ 1 := by
  rw [realSinMode_apply]
  exact (Complex.abs_im_le_norm _).trans_eq (by rw [AddCircle.fourier_apply, Circle.norm_coe])

@[fun_prop] theorem continuous_realCosMode (n : ℕ) : Continuous (realCosMode n) :=
  (_root_.AddCircle.realFourierCos (2 * Real.pi) n).continuous

@[fun_prop] theorem continuous_realSinMode (n : ℕ) : Continuous (realSinMode n) :=
  (_root_.AddCircle.realFourierSin (2 * Real.pi) n).continuous

theorem memLp_realCosMode (p : ℝ≥0∞) (n : ℕ) :
    MemLp (realCosMode n) p (haarAddCircle (T := 2 * Real.pi)) :=
  (continuous_realCosMode n).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem memLp_realSinMode (p : ℝ≥0∞) (n : ℕ) :
    MemLp (realSinMode n) p (haarAddCircle (T := 2 * Real.pi)) :=
  (continuous_realSinMode n).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem ofReal_realCosMode (n : ℕ) (θ : AddCircle (2 * Real.pi)) :
    (realCosMode n θ : ℂ) = (AddCircle.fourier (n : ℤ) θ + AddCircle.fourier (-(n : ℤ)) θ) / 2 := by
  rw [realCosMode_apply, AddCircle.fourier_neg, Complex.add_conj]; push_cast; ring

theorem ofReal_realSinMode (n : ℕ) (θ : AddCircle (2 * Real.pi)) :
    (realSinMode n θ : ℂ) =
      (AddCircle.fourier (n : ℤ) θ - AddCircle.fourier (-(n : ℤ)) θ) / (2 * Complex.I) := by
  rw [realSinMode_apply, AddCircle.fourier_neg, Complex.sub_conj]; push_cast
  have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  field_simp

/-! ### Part 2: Real Fourier Coefficients and Complex `fourierCoeff` Bridge -/

/-- The `n`-th real cosine coefficient `aₙ(f) = π⁻¹ ∫_{-π}^{π} f(θ) cos(nθ) dθ`. -/
def realCosCoeff (f : AddCircle (2 * Real.pi) → ℝ) (n : ℕ) : ℝ :=
  2 * ∫ θ, f θ * realCosMode n θ ∂haarAddCircle

/-- The `n`-th real sine coefficient `bₙ(f) = π⁻¹ ∫_{-π}^{π} f(θ) sin(nθ) dθ`. -/
def realSinCoeff (f : AddCircle (2 * Real.pi) → ℝ) (n : ℕ) : ℝ :=
  2 * ∫ θ, f θ * realSinMode n θ ∂haarAddCircle

/-- Haar-integral formula for `realCosCoeff`. -/
theorem realCosCoeff_eq_integral (f : AddCircle (2 * Real.pi) → ℝ) (n : ℕ) :
    realCosCoeff f n = 2 * ∫ θ, f θ * realCosMode n θ ∂haarAddCircle := by rfl

/-- Haar-integral formula for `realSinCoeff`. -/
theorem realSinCoeff_eq_integral (f : AddCircle (2 * Real.pi) → ℝ) (n : ℕ) :
    realSinCoeff f n = 2 * ∫ θ, f θ * realSinMode n θ ∂haarAddCircle := by rfl

/-- The real cosine coefficients of the zero function vanish. -/
@[simp] theorem realCosCoeff_zero_fun (n : ℕ) :
    realCosCoeff (0 : AddCircle (2 * Real.pi) → ℝ) n = 0 := by simp [realCosCoeff]

/-- The real sine coefficients of the zero function vanish. -/
@[simp] theorem realSinCoeff_zero_fun (n : ℕ) :
    realSinCoeff (0 : AddCircle (2 * Real.pi) → ℝ) n = 0 := by simp [realSinCoeff]

theorem realCosCoeff_eq_intervalIntegral (f : AddCircle (2 * Real.pi) → ℝ) (n : ℕ) :
    realCosCoeff f n = Real.pi⁻¹ * ∫ t in -Real.pi..Real.pi,
      f (t : AddCircle (2 * Real.pi)) * Real.cos (n * t) := by
  rw [realCosCoeff, integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring, smul_eq_mul, ← mul_assoc,
    show 2 * (2 * Real.pi)⁻¹ = Real.pi⁻¹ by field_simp]
  exact congr_arg _ (intervalIntegral.integral_congr fun t _ ↦ by simp only [realCosMode_coe])

theorem realSinCoeff_eq_intervalIntegral (f : AddCircle (2 * Real.pi) → ℝ) (n : ℕ) :
    realSinCoeff f n = Real.pi⁻¹ * ∫ t in -Real.pi..Real.pi,
      f (t : AddCircle (2 * Real.pi)) * Real.sin (n * t) := by
  rw [realSinCoeff, integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring, smul_eq_mul, ← mul_assoc,
    show 2 * (2 * Real.pi)⁻¹ = Real.pi⁻¹ by field_simp]
  exact congr_arg _ (intervalIntegral.integral_congr fun t _ ↦ by simp only [realSinMode_coe])

@[simp] theorem realSinCoeff_zero (f : AddCircle (2 * Real.pi) → ℝ) : realSinCoeff f 0 = 0 := by
  simp [realSinCoeff]

theorem realCosCoeff_congr_ae {f g : AddCircle (2 * Real.pi) → ℝ}
    (h : f =ᵐ[haarAddCircle] g) (n : ℕ) : realCosCoeff f n = realCosCoeff g n :=
  congr_arg _ (integral_congr_ae (h.mono fun _ hθ ↦ by rw [hθ]))

theorem realSinCoeff_congr_ae {f g : AddCircle (2 * Real.pi) → ℝ}
    (h : f =ᵐ[haarAddCircle] g) (n : ℕ) : realSinCoeff f n = realSinCoeff g n :=
  congr_arg _ (integral_congr_ae (h.mono fun _ hθ ↦ by rw [hθ]))

private lemma fourier_neg_mul_ofReal (f : AddCircle (2 * Real.pi) → ℝ) (n : ℕ)
    (θ : AddCircle (2 * Real.pi)) :
    AddCircle.fourier (-(n : ℤ)) θ • (f θ : ℂ) =
      ((f θ * realCosMode n θ : ℝ) : ℂ) - ((f θ * realSinMode n θ : ℝ) : ℂ) * Complex.I := by
  rw [smul_eq_mul, AddCircle.fourier_neg, ← Complex.re_add_im (AddCircle.fourier (n : ℤ) θ)]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [← realCosMode_apply, ← realSinMode_apply]
  push_cast; ring

/-- Bridge linking `PaperLib.AddCircle.realCosCoeff` to `_root_.AddCircle.realCosCoeff`
for Haar-integrable functions. -/
theorem realCosCoeff_eq_addCircle_realCosCoeff {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f haarAddCircle) (n : ℕ) :
    realCosCoeff f n = _root_.AddCircle.realCosCoeff f n := by
  have hint : Integrable (fun θ ↦ AddCircle.fourier (-(n : ℤ)) θ • (f θ : ℂ)) haarAddCircle :=
    (hf.ofReal).fourier_smul (-(n : ℤ))
  rw [_root_.AddCircle.realCosCoeff_def, AddCircle.fourierCoeff,
    ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint, realCosCoeff]
  congr 1; refine (integral_congr_ae (ae_of_all _ fun θ ↦ ?_)).symm
  rw [fourier_neg_mul_ofReal, Complex.reCLM_apply]; simp

/-- Bridge linking `PaperLib.AddCircle.realSinCoeff` to `_root_.AddCircle.realSinCoeff`
for Haar-integrable functions. -/
theorem realSinCoeff_eq_addCircle_realSinCoeff {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f haarAddCircle) (n : ℕ) :
    realSinCoeff f n = _root_.AddCircle.realSinCoeff f n := by
  have hint : Integrable (fun θ ↦ AddCircle.fourier (-(n : ℤ)) θ • (f θ : ℂ)) haarAddCircle :=
    (hf.ofReal).fourier_smul (-(n : ℤ))
  rw [_root_.AddCircle.realSinCoeff_def, AddCircle.fourierCoeff,
    ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint,
    show (fun θ ↦ Complex.imCLM (AddCircle.fourier (-(n : ℤ)) θ • (f θ : ℂ))) =
      fun θ ↦ -(f θ * realSinMode n θ) from
      funext fun θ ↦ by rw [fourier_neg_mul_ofReal, Complex.imCLM_apply]; simp,
    integral_neg, realSinCoeff]
  ring

theorem realCosCoeff_add {f g : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f haarAddCircle) (hg : Integrable g haarAddCircle) (n : ℕ) :
    realCosCoeff (f + g) n = realCosCoeff f n + realCosCoeff g n := by
  rw [realCosCoeff_eq_addCircle_realCosCoeff (hf.add hg),
    realCosCoeff_eq_addCircle_realCosCoeff hf, realCosCoeff_eq_addCircle_realCosCoeff hg]
  exact _root_.AddCircle.realCosCoeff_add hf hg n

theorem realSinCoeff_add {f g : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f haarAddCircle) (hg : Integrable g haarAddCircle) (n : ℕ) :
    realSinCoeff (f + g) n = realSinCoeff f n + realSinCoeff g n := by
  rw [realSinCoeff_eq_addCircle_realSinCoeff (hf.add hg),
    realSinCoeff_eq_addCircle_realSinCoeff hf, realSinCoeff_eq_addCircle_realSinCoeff hg]
  exact _root_.AddCircle.realSinCoeff_add hf hg n

theorem realCosCoeff_smul (c : ℝ) (f : AddCircle (2 * Real.pi) → ℝ) (n : ℕ) :
    realCosCoeff (c • f) n = c * realCosCoeff f n := by
  simp only [realCosCoeff, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]; ring

theorem realSinCoeff_smul (c : ℝ) (f : AddCircle (2 * Real.pi) → ℝ) (n : ℕ) :
    realSinCoeff (c • f) n = c * realSinCoeff f n := by
  simp only [realSinCoeff, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]; ring

theorem realCosCoeff_sub {f g : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f haarAddCircle) (hg : Integrable g haarAddCircle) (n : ℕ) :
    realCosCoeff (f - g) n = realCosCoeff f n - realCosCoeff g n := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g, realCosCoeff_add hf (hg.smul _), realCosCoeff_smul]; ring

theorem realSinCoeff_sub {f g : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f haarAddCircle) (hg : Integrable g haarAddCircle) (n : ℕ) :
    realSinCoeff (f - g) n = realSinCoeff f n - realSinCoeff g n := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g, realSinCoeff_add hf (hg.smul _), realSinCoeff_smul]; ring

private lemma fourierCoeff_ofReal_neg (f : AddCircle (2 * Real.pi) → ℝ) (k : ℤ) :
    AddCircle.fourierCoeff (fun θ ↦ (f θ : ℂ)) (-k) =
      star (AddCircle.fourierCoeff (fun θ ↦ (f θ : ℂ)) k) := by
  simp only [AddCircle.fourierCoeff, neg_neg, RCLike.star_def, smul_eq_mul, ← integral_conj]
  congr 1 with θ; rw [map_mul, AddCircle.fourier_neg, Complex.conj_ofReal, Complex.conj_conj]

theorem re_fourierCoeff_ofReal {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f haarAddCircle) (n : ℕ) :
    (AddCircle.fourierCoeff (fun θ ↦ (f θ : ℂ)) (n : ℤ)).re = realCosCoeff f n / 2 := by
  rw [realCosCoeff_eq_addCircle_realCosCoeff hf, _root_.AddCircle.realCosCoeff_def]; ring

theorem im_fourierCoeff_ofReal {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f haarAddCircle) (n : ℕ) :
    (AddCircle.fourierCoeff (fun θ ↦ (f θ : ℂ)) (n : ℤ)).im = -(realSinCoeff f n / 2) := by
  rw [realSinCoeff_eq_addCircle_realSinCoeff hf, _root_.AddCircle.realSinCoeff_def]; ring

theorem fourierCoeff_ofReal_nat {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f haarAddCircle) (n : ℕ) :
    AddCircle.fourierCoeff (fun θ ↦ (f θ : ℂ)) (n : ℤ) =
      ((realCosCoeff f n : ℂ) - (realSinCoeff f n : ℂ) * Complex.I) / 2 := by
  apply Complex.ext
  · rw [re_fourierCoeff_ofReal hf n]; simp
  · rw [im_fourierCoeff_ofReal hf n]; simp; ring

theorem norm_sq_fourierCoeff_ofReal {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f haarAddCircle) (n : ℕ) :
    ‖AddCircle.fourierCoeff (fun θ ↦ (f θ : ℂ)) (n : ℤ)‖ ^ 2 =
      (realCosCoeff f n ^ 2 + realSinCoeff f n ^ 2) / 4 := by
  rw [Complex.sq_norm, Complex.normSq_apply, re_fourierCoeff_ofReal hf n,
    im_fourierCoeff_ofReal hf n]; ring

theorem norm_sq_fourierCoeff_ofReal_add_neg {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f haarAddCircle) (n : ℕ) :
    ‖AddCircle.fourierCoeff (fun θ ↦ (f θ : ℂ)) (n : ℤ)‖ ^ 2 +
        ‖AddCircle.fourierCoeff (fun θ ↦ (f θ : ℂ)) (-(n : ℤ))‖ ^ 2 =
      (realCosCoeff f n ^ 2 + realSinCoeff f n ^ 2) / 2 := by
  rw [fourierCoeff_ofReal_neg, norm_star, norm_sq_fourierCoeff_ofReal hf n]; ring

private lemma fourierCoeff_ofReal_realCosMode (m : ℕ) (k : ℤ) :
    AddCircle.fourierCoeff (fun θ ↦ (realCosMode m θ : ℂ)) k =
      ((Pi.single (M := fun _ : ℤ ↦ ℂ) (m : ℤ) 1 k +
        Pi.single (M := fun _ : ℤ ↦ ℂ) (-(m : ℤ)) 1 k) / 2) := by
  have hint (j : ℤ) :
      Integrable (fun θ : AddCircle (2 * Real.pi) ↦ AddCircle.fourier j θ) haarAddCircle :=
    (map_continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [ofReal_realCosMode, div_eq_mul_inv]
  rw [show (fun θ : AddCircle (2 * Real.pi) ↦
      (AddCircle.fourier (m : ℤ) θ + AddCircle.fourier (-(m : ℤ)) θ) * (2 : ℂ)⁻¹) =
      (2 : ℂ)⁻¹ • (⇑(AddCircle.fourier (m : ℤ)) + ⇑(AddCircle.fourier (-(m : ℤ)))) from
      funext fun θ ↦ by simp [mul_comm],
    AddCircle.fourierCoeff_const_smul, AddCircle.fourierCoeff_add (hint _) (hint _), Pi.add_apply,
    AddCircle.fourierCoeff_fourier (T := 2 * Real.pi),
    AddCircle.fourierCoeff_fourier (T := 2 * Real.pi), smul_eq_mul]
  ring

private lemma fourierCoeff_ofReal_realSinMode (m : ℕ) (k : ℤ) :
    AddCircle.fourierCoeff (fun θ ↦ (realSinMode m θ : ℂ)) k =
      ((Pi.single (M := fun _ : ℤ ↦ ℂ) (m : ℤ) 1 k -
        Pi.single (M := fun _ : ℤ ↦ ℂ) (-(m : ℤ)) 1 k) / (2 * Complex.I)) := by
  have hint (j : ℤ) :
      Integrable (fun θ : AddCircle (2 * Real.pi) ↦ AddCircle.fourier j θ) haarAddCircle :=
    (map_continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [ofReal_realSinMode, div_eq_mul_inv]
  rw [show (fun θ : AddCircle (2 * Real.pi) ↦
      (AddCircle.fourier (m : ℤ) θ - AddCircle.fourier (-(m : ℤ)) θ) * (2 * Complex.I)⁻¹) =
      (2 * Complex.I)⁻¹ •
        (⇑(AddCircle.fourier (m : ℤ)) + (-⇑(AddCircle.fourier (-(m : ℤ))))) from
      funext fun θ ↦ by simp [sub_eq_add_neg, mul_comm],
    AddCircle.fourierCoeff_const_smul, AddCircle.fourierCoeff_add (hint _) (hint _).neg,
    Pi.add_apply,
    show AddCircle.fourierCoeff (-⇑(AddCircle.fourier (T := 2 * Real.pi) (-(m : ℤ)))) k =
      -AddCircle.fourierCoeff (⇑(AddCircle.fourier (T := 2 * Real.pi) (-(m : ℤ)))) k from by
      simpa [neg_smul] using
        AddCircle.fourierCoeff_const_smul
          (⇑(AddCircle.fourier (T := 2 * Real.pi) (-(m : ℤ)))) (-1 : ℂ) k,
    AddCircle.fourierCoeff_fourier (T := 2 * Real.pi),
    AddCircle.fourierCoeff_fourier (T := 2 * Real.pi), smul_eq_mul]
  ring

theorem realCosCoeff_realCosMode (m n : ℕ) :
    realCosCoeff (realCosMode m) n = if m = n then (if m = 0 then 2 else 1) else 0 := by
  have h := re_fourierCoeff_ofReal ((memLp_realCosMode 1 m).integrable le_rfl) n
  rw [fourierCoeff_ofReal_realCosMode] at h
  rw [show realCosCoeff (realCosMode m) n = 2 * ((Pi.single (M := fun _ : ℤ ↦ ℂ) (m : ℤ) 1
    (n : ℤ) + Pi.single (M := fun _ : ℤ ↦ ℂ) (-(m : ℤ)) 1 (n : ℤ)) / 2).re by linarith]
  by_cases hmn : m = n
  · subst hmn; rcases eq_or_ne m 0 with rfl | hm <;> [simp; simp [hm]]
  · simp [hmn, show (n : ℤ) ≠ (m : ℤ) by omega, show (n : ℤ) ≠ -(m : ℤ) by omega]

theorem realSinCoeff_realSinMode {m : ℕ} (_hm : 1 ≤ m) (n : ℕ) :
    realSinCoeff (realSinMode m) n = if m = n then 1 else 0 := by
  have h := im_fourierCoeff_ofReal ((memLp_realSinMode 1 m).integrable le_rfl) n
  rw [fourierCoeff_ofReal_realSinMode] at h
  rw [show realSinCoeff (realSinMode m) n = -2 * ((Pi.single (M := fun _ : ℤ ↦ ℂ) (m : ℤ) 1
    (n : ℤ) - Pi.single (M := fun _ : ℤ ↦ ℂ) (-(m : ℤ)) 1 (n : ℤ)) / (2 * Complex.I)).im by
    linarith]
  by_cases hmn : m = n
  · subst hmn; simp [show (m : ℤ) ≠ -(m : ℤ) by omega]
  · simp [hmn, show (n : ℤ) ≠ (m : ℤ) by omega, show (n : ℤ) ≠ -(m : ℤ) by omega]

@[simp] theorem realCosCoeff_realSinMode (m n : ℕ) : realCosCoeff (realSinMode m) n = 0 := by
  have h := re_fourierCoeff_ofReal ((memLp_realSinMode 1 m).integrable le_rfl) n
  rw [fourierCoeff_ofReal_realSinMode] at h
  rw [show realCosCoeff (realSinMode m) n = 2 * ((Pi.single (M := fun _ : ℤ ↦ ℂ) (m : ℤ) 1
    (n : ℤ) - Pi.single (M := fun _ : ℤ ↦ ℂ) (-(m : ℤ)) 1 (n : ℤ)) / (2 * Complex.I)).re by
    linarith]
  rcases eq_or_ne m n with rfl | hmn
  · rcases eq_or_ne m 0 with rfl | hm <;> [simp; simp [show (m : ℤ) ≠ -(m : ℤ) by omega]]
  · simp [show (n : ℤ) ≠ (m : ℤ) by omega, show (n : ℤ) ≠ -(m : ℤ) by omega]

@[simp] theorem realSinCoeff_realCosMode (m n : ℕ) : realSinCoeff (realCosMode m) n = 0 := by
  have h := im_fourierCoeff_ofReal ((memLp_realCosMode 1 m).integrable le_rfl) n
  rw [fourierCoeff_ofReal_realCosMode] at h
  rw [show realSinCoeff (realCosMode m) n = -2 * ((Pi.single (M := fun _ : ℤ ↦ ℂ) (m : ℤ) 1
    (n : ℤ) + Pi.single (M := fun _ : ℤ ↦ ℂ) (-(m : ℤ)) 1 (n : ℤ)) / 2).im by linarith]
  rcases eq_or_ne m n with rfl | hmn
  · rcases eq_or_ne m 0 with rfl | hm <;> [simp; simp [show (m : ℤ) ≠ -(m : ℤ) by omega]]
  · simp [show (n : ℤ) ≠ (m : ℤ) by omega, show (n : ℤ) ≠ -(m : ℤ) by omega]

theorem realCosCoeff_const (c : ℝ) (n : ℕ) :
    realCosCoeff (fun _ ↦ c) n = if n = 0 then 2 * c else 0 := by
  rw [show (fun _ : AddCircle (2 * Real.pi) ↦ c) = c • realCosMode 0 from by ext θ; simp,
    realCosCoeff_smul, realCosCoeff_realCosMode]
  rcases eq_or_ne n 0 with rfl | hn <;> [simp [mul_comm]; simp [hn, Ne.symm hn]]

@[simp] theorem realSinCoeff_const (c : ℝ) (n : ℕ) : realSinCoeff (fun _ ↦ c) n = 0 := by
  rw [show (fun _ : AddCircle (2 * Real.pi) ↦ c) = c • realCosMode 0 from by ext θ; simp,
    realSinCoeff_smul, realSinCoeff_realCosMode, mul_zero]

/-! ### Part 3: Real Partial Sums, Parseval Identity, and Trigonometric Synthesis -/

/-- The `N`-th real Fourier partial sum `a₀(f)/2 + ∑_{n=1}^N (aₙ(f) cos(nθ) + bₙ(f) sin(nθ))`. -/
def realFourierPartialSum (f : AddCircle (2 * Real.pi) → ℝ) (N : ℕ)
    (θ : AddCircle (2 * Real.pi)) : ℝ :=
  realCosCoeff f 0 / 2 + ∑ n ∈ Finset.range N,
    (realCosCoeff f (n + 1) * realCosMode (n + 1) θ +
      realSinCoeff f (n + 1) * realSinMode (n + 1) θ)

/-- Pointwise expansion of the `N`-th real Fourier partial sum. -/
theorem realFourierPartialSum_apply (f : AddCircle (2 * Real.pi) → ℝ) (N : ℕ)
    (θ : AddCircle (2 * Real.pi)) :
    realFourierPartialSum f N θ = realCosCoeff f 0 / 2 + ∑ n ∈ Finset.range N,
      (realCosCoeff f (n + 1) * realCosMode (n + 1) θ +
        realSinCoeff f (n + 1) * realSinMode (n + 1) θ) := by rfl

/-- Bridge linking `PaperLib.AddCircle.realFourierPartialSum` to
`_root_.AddCircle.realFourierPartialSum` (plus `a₀(f)/2`) for Haar-integrable functions. -/
theorem realFourierPartialSum_eq_addCircle_realFourierPartialSum
    {f : AddCircle (2 * Real.pi) → ℝ} (hf : Integrable f haarAddCircle)
    (N : ℕ) (θ : AddCircle (2 * Real.pi)) :
    realFourierPartialSum f N θ =
      realCosCoeff f 0 / 2 + _root_.AddCircle.realFourierPartialSum (2 * Real.pi) N f θ := by
  rw [realFourierPartialSum_apply, _root_.AddCircle.realFourierPartialSum_apply]
  congr 1
  rw [show Finset.Icc 1 N = Finset.image (fun n : ℕ ↦ n + 1) (Finset.range N) by
    ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]; constructor
    · rintro ⟨h1, hN⟩; exact ⟨k - 1, by omega, by omega⟩
    · rintro ⟨n, hn, rfl⟩; omega,
    Finset.sum_image (fun a _ b _ h ↦ Nat.succ.inj h)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [realCosCoeff_eq_addCircle_realCosCoeff hf, realSinCoeff_eq_addCircle_realSinCoeff hf,
    realCosMode, realSinMode]

@[fun_prop] theorem continuous_realFourierPartialSum (f : AddCircle (2 * Real.pi) → ℝ) (N : ℕ) :
    Continuous (realFourierPartialSum f N) := by unfold realFourierPartialSum; fun_prop

theorem realFourierPartialSum_congr_ae {f g : AddCircle (2 * Real.pi) → ℝ}
    (h : f =ᵐ[haarAddCircle] g) (N : ℕ) :
    realFourierPartialSum f N = realFourierPartialSum g N := by
  ext θ; simp only [realFourierPartialSum, realCosCoeff_congr_ae h, realSinCoeff_congr_ae h]

private lemma realFourierPartialSum_succ (f : AddCircle (2 * Real.pi) → ℝ) (N : ℕ) :
    realFourierPartialSum f (N + 1) = realFourierPartialSum f N +
      (realCosCoeff f (N + 1) • realCosMode (N + 1) +
        realSinCoeff f (N + 1) • realSinMode (N + 1)) := by
  ext θ; simp [realFourierPartialSum, Finset.sum_range_succ]; ring

@[simp] theorem realCosCoeff_realFourierPartialSum (f : AddCircle (2 * Real.pi) → ℝ) (N m : ℕ) :
    realCosCoeff (realFourierPartialSum f N) m = if m ≤ N then realCosCoeff f m else 0 := by
  induction N with
  | zero =>
    rw [show realFourierPartialSum f 0 = fun _ ↦ realCosCoeff f 0 / 2 from by
      ext θ; simp [realFourierPartialSum_apply], realCosCoeff_const]
    rcases m with _ | m <;> [simp; simp]; ring
  | succ N ih =>
    have h1 : Integrable (realFourierPartialSum f N) haarAddCircle :=
      (continuous_realFourierPartialSum f N).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h2 : Integrable (realCosCoeff f (N + 1) • realCosMode (N + 1) +
        realSinCoeff f (N + 1) • realSinMode (N + 1)) haarAddCircle :=
      (((memLp_realCosMode 1 _).integrable le_rfl).smul _).add
        (((memLp_realSinMode 1 _).integrable le_rfl).smul _)
    rw [realFourierPartialSum_succ, realCosCoeff_add h1 h2, ih,
      realCosCoeff_add (((memLp_realCosMode 1 _).integrable le_rfl).smul _)
        (((memLp_realSinMode 1 _).integrable le_rfl).smul _),
      realCosCoeff_smul, realCosCoeff_smul, realCosCoeff_realCosMode, realCosCoeff_realSinMode]
    rcases lt_trichotomy m (N + 1) with hlt | rfl | hgt
    · simp [hlt.le, Nat.lt_succ_iff.mp hlt, hlt.ne']
    · simp
    · simp [show ¬ m ≤ N by omega, show ¬ m ≤ N + 1 by omega, hgt.ne]

@[simp] theorem realSinCoeff_realFourierPartialSum (f : AddCircle (2 * Real.pi) → ℝ) (N m : ℕ) :
    realSinCoeff (realFourierPartialSum f N) m = if m ≤ N then realSinCoeff f m else 0 := by
  induction N with
  | zero =>
    rw [show realFourierPartialSum f 0 = fun _ ↦ realCosCoeff f 0 / 2 from by
      ext θ; simp [realFourierPartialSum_apply], realSinCoeff_const]
    rcases m with _ | m <;> simp
  | succ N ih =>
    have h1 : Integrable (realFourierPartialSum f N) haarAddCircle :=
      (continuous_realFourierPartialSum f N).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h2 : Integrable (realCosCoeff f (N + 1) • realCosMode (N + 1) +
        realSinCoeff f (N + 1) • realSinMode (N + 1)) haarAddCircle :=
      (((memLp_realCosMode 1 _).integrable le_rfl).smul _).add
        (((memLp_realSinMode 1 _).integrable le_rfl).smul _)
    rw [realFourierPartialSum_succ, realSinCoeff_add h1 h2, ih,
      realSinCoeff_add (((memLp_realCosMode 1 _).integrable le_rfl).smul _)
        (((memLp_realSinMode 1 _).integrable le_rfl).smul _),
      realSinCoeff_smul, realSinCoeff_smul, realSinCoeff_realCosMode,
      realSinCoeff_realSinMode (Nat.succ_pos N)]
    rcases lt_trichotomy m (N + 1) with hlt | rfl | hgt
    · simp [hlt.le, Nat.lt_succ_iff.mp hlt, hlt.ne']
    · simp
    · simp [show ¬ m ≤ N by omega, show ¬ m ≤ N + 1 by omega, hgt.ne]

private lemma hasSum_int_split {g : ℤ → ℝ} {s : ℝ} (hg : HasSum g s) :
    HasSum (fun n : ℕ ↦ g (n + 1 : ℤ) + g (-((n + 1 : ℤ)))) (s - g 0) := by
  simpa [Finset.sum_range_one, sub_eq_add_neg, add_assoc] using
    (hasSum_nat_add_iff' 1).mpr hg.nat_add_neg

private lemma tsum_ite_le_eq_tsum_nat_add {a : ℕ → ℝ} (ha_nonneg : ∀ n, 0 ≤ a n)
    (ha : Summable a) (N : ℕ) : (∑' n : ℕ, if N ≤ n then a n else 0) = ∑' k : ℕ, a (k + N) := by
  have hsub : Summable fun n : ℕ ↦ if N ≤ n then a n else 0 :=
    Summable.of_nonneg_of_le (fun n ↦ by by_cases hn : N ≤ n <;> simp [hn, ha_nonneg n])
      (fun n ↦ by by_cases hn : N ≤ n <;> simp [hn, ha_nonneg n]) ha
  have hnat := (hasSum_nat_add_iff' N).mpr hsub.hasSum
  have hzero : ∑ i ∈ Finset.range N, (if N ≤ i then a i else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hi' : ¬ N ≤ i := by rw [Finset.mem_range] at hi; omega
      simp [hi']
  rw [hzero, sub_zero] at hnat; rw [← hnat.tsum_eq]
  exact tsum_congr fun k ↦ by simp [Nat.le_add_left N k]

private lemma tendsto_tsum_nat_add_zero {a : ℕ → ℝ} (ha : Summable a) :
    Filter.Tendsto (fun N : ℕ ↦ ∑' k : ℕ, a (k + N)) Filter.atTop (nhds 0) := by
  have h0' := (tendsto_const_nhds (x := ∑' n : ℕ, a n)).sub ha.hasSum.tendsto_sum_nat
  rw [sub_self] at h0'
  exact h0'.congr fun N ↦ (eq_sub_of_add_eq' (ha.sum_add_tsum_nat_add N)).symm

private lemma realCoeff_sub_realFourierPartialSum {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f haarAddCircle) (N m : ℕ) :
    realCosCoeff (fun θ ↦ f θ - realFourierPartialSum f N θ) m =
      (if N < m then realCosCoeff f m else 0) ∧
    realSinCoeff (fun θ ↦ f θ - realFourierPartialSum f N θ) m =
      (if N < m then realSinCoeff f m else 0) := by
  have hintp : Integrable (realFourierPartialSum f N) haarAddCircle :=
    (continuous_realFourierPartialSum f N).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change realCosCoeff (f - realFourierPartialSum f N) m = _ ∧
    realSinCoeff (f - realFourierPartialSum f N) m = _
  rw [realCosCoeff_sub hf hintp, realSinCoeff_sub hf hintp,
    realCosCoeff_realFourierPartialSum, realSinCoeff_realFourierPartialSum]
  exact ⟨by split_ifs <;> first | omega | ring, by split_ifs <;> first | omega | ring⟩

theorem hasSum_realFourierCoeff_sq {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : MemLp f 2 (haarAddCircle (T := 2 * Real.pi))) :
    HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) * (realCosCoeff f (n + 1) ^ 2 + realSinCoeff f (n + 1) ^ 2))
      (∫ θ, f θ ^ 2 ∂haarAddCircle - realCosCoeff f 0 ^ 2 / 4) := by
  have hfC : MemLp (fun θ ↦ (f θ : ℂ)) 2 (haarAddCircle (T := 2 * Real.pi)) := hf.ofReal
  have hp := AddCircle.hasSum_sq_fourierCoeff (hfC.toLp (fun θ ↦ (f θ : ℂ)))
  have hp' : HasSum (fun k : ℤ ↦ ‖AddCircle.fourierCoeff (fun θ ↦ (f θ : ℂ)) k‖ ^ 2)
      (∫ θ, f θ ^ 2 ∂haarAddCircle) := by
    rw [show (fun k : ℤ ↦ ‖AddCircle.fourierCoeff (hfC.toLp (fun θ ↦ (f θ : ℂ))) k‖ ^ 2) =
        fun k : ℤ ↦ ‖AddCircle.fourierCoeff (fun θ ↦ (f θ : ℂ)) k‖ ^ 2 from
        funext fun k ↦ by rw [AddCircle.fourierCoeff_congr_ae hfC.coeFn_toLp],
      show (∫ t : AddCircle (2 * Real.pi),
          ‖(hfC.toLp (fun θ ↦ (f θ : ℂ))) t‖ ^ 2 ∂haarAddCircle) =
        ∫ θ, f θ ^ 2 ∂haarAddCircle from integral_congr_ae (hfC.coeFn_toLp.mono fun θ hθ ↦ by
          dsimp only; rw [hθ, Complex.norm_real, Real.norm_eq_abs, sq_abs])] at hp
    exact hp
  have hsplit := hasSum_int_split hp'; have hint := hf.integrable one_le_two
  rw [show ‖AddCircle.fourierCoeff (fun θ ↦ (f θ : ℂ)) 0‖ ^ 2 = realCosCoeff f 0 ^ 2 / 4 by
    simpa using norm_sq_fourierCoeff_ofReal hint 0] at hsplit
  refine hsplit.congr_fun fun n ↦ ?_
  have hn := norm_sq_fourierCoeff_ofReal_add_neg hint (n + 1); push_cast at hn ⊢; linarith

theorem integral_sq_eq_realCosCoeff_zero_add_tsum {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : MemLp f 2 (haarAddCircle (T := 2 * Real.pi))) :
    ∫ θ, f θ ^ 2 ∂haarAddCircle = realCosCoeff f 0 ^ 2 / 4 +
      (1 / 2 : ℝ) * ∑' n : ℕ, (realCosCoeff f (n + 1) ^ 2 + realSinCoeff f (n + 1) ^ 2) := by
  have h := (hasSum_realFourierCoeff_sq hf).tsum_eq; rw [tsum_mul_left] at h; linarith

theorem summable_realFourierCoeff_sq {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : MemLp f 2 (haarAddCircle (T := 2 * Real.pi))) :
    Summable fun n : ℕ ↦ realCosCoeff f (n + 1) ^ 2 + realSinCoeff f (n + 1) ^ 2 := by
  simpa [mul_assoc] using (hasSum_realFourierCoeff_sq hf).summable.mul_left 2

theorem ae_eq_zero_of_forall_realFourierCoeff_eq_zero {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f (haarAddCircle (T := 2 * Real.pi)))
    (hc : ∀ n : ℕ, realCosCoeff f n = 0) (hs : ∀ n : ℕ, realSinCoeff f n = 0) :
    f =ᵐ[haarAddCircle] 0 := by
  have hC : ∀ k : ℤ, AddCircle.fourierCoeff (fun θ ↦ (f θ : ℂ)) k = 0 := fun k ↦ by
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · rw [fourierCoeff_ofReal_nat hf n, hc n, hs n]; simp
    · rw [fourierCoeff_ofReal_neg, fourierCoeff_ofReal_nat hf n, hc n, hs n]; simp
  have hfC : MemLp (fun θ ↦ (f θ : ℂ)) 1 (haarAddCircle (T := 2 * Real.pi)) :=
    memLp_one_iff_integrable.mpr hf.ofReal
  have hLp : hfC.toLp (fun θ ↦ (f θ : ℂ)) = 0 := by
    refine _root_.AddCircle.ext_fourierCoeff_Lp (p := 1) fun k ↦ ?_
    rw [AddCircle.fourierCoeff_congr_ae hfC.coeFn_toLp, hC k,
      AddCircle.fourierCoeff_congr_ae (Lp.coeFn_zero ℂ 1 haarAddCircle)]
    simp [AddCircle.fourierCoeff]
  filter_upwards [hfC.coeFn_toLp, Lp.coeFn_zero ℂ 1 haarAddCircle, Lp.ext_iff.mp hLp] with
    θ h1 h2 h3
  have hre : (f θ : ℂ).re = (0 : ℂ).re := congrArg Complex.re (h1.symm.trans (h3.trans h2))
  simpa using hre

theorem eq_zero_of_continuous_of_forall_realFourierCoeff_eq_zero
    {f : AddCircle (2 * Real.pi) → ℝ} (hf : Continuous f)
    (hc : ∀ n : ℕ, realCosCoeff f n = 0) (hs : ∀ n : ℕ, realSinCoeff f n = 0) : f = 0 :=
  (Continuous.ae_eq_iff_eq haarAddCircle hf continuous_zero).mp <|
    ae_eq_zero_of_forall_realFourierCoeff_eq_zero
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hc hs

theorem norm_sub_realFourierPartialSum_Lp_sq
    (f : Lp ℝ 2 (haarAddCircle (T := 2 * Real.pi))) (N : ℕ) :
    ‖f - ContinuousMap.toLp (E := ℝ) 2 (haarAddCircle (T := 2 * Real.pi)) ℝ
        ⟨realFourierPartialSum f N, continuous_realFourierPartialSum f N⟩‖ ^ 2 =
      (1 / 2 : ℝ) * ∑' k : ℕ,
        (realCosCoeff f (k + N + 1) ^ 2 + realSinCoeff f (k + N + 1) ^ 2) := by
  set pN := ContinuousMap.toLp (E := ℝ) 2 (haarAddCircle (T := 2 * Real.pi)) ℝ
    ⟨realFourierPartialSum f N, continuous_realFourierPartialSum f N⟩
  have hae : ⇑(f - pN) =ᵐ[haarAddCircle] fun θ ↦ f θ - realFourierPartialSum f N θ := by
    filter_upwards [Lp.coeFn_sub f pN, ContinuousMap.coeFn_toLp (E := ℝ) (p := 2) (𝕜 := ℝ)
      (haarAddCircle (T := 2 * Real.pi))
      ⟨realFourierPartialSum f N, continuous_realFourierPartialSum f N⟩] with θ h1 h2
    rw [h1, Pi.sub_apply, h2, ContinuousMap.coe_mk]
  have hintf := (Lp.memLp f).integrable one_le_two
  have hc := fun m ↦ (realCoeff_sub_realFourierPartialSum hintf N m).1
  have hs := fun m ↦ (realCoeff_sub_realFourierPartialSum hintf N m).2
  have hint_eq : ∫ θ, (f - pN) θ ^ 2 ∂haarAddCircle =
      ∫ θ, (f θ - realFourierPartialSum f N θ) ^ 2 ∂haarAddCircle :=
    integral_congr_ae (hae.mono fun θ hθ ↦ congrArg (· ^ 2) hθ)
  have hmem : MemLp (fun θ ↦ f θ - realFourierPartialSum f N θ) 2
      (haarAddCircle (T := 2 * Real.pi)) := (Lp.memLp f).sub
    ((continuous_realFourierPartialSum f N).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  rw [← real_inner_self_eq_norm_sq, L2.inner_def,
    show (∫ θ, ⟪(f - pN) θ, (f - pN) θ⟫_ℝ ∂haarAddCircle) =
      ∫ θ, (f - pN) θ ^ 2 ∂haarAddCircle from integral_congr_ae (ae_of_all _ fun _ ↦ by simp [sq]),
    hint_eq, integral_sq_eq_realCosCoeff_zero_add_tsum hmem, hc 0]
  simp only [Nat.not_lt_zero, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, zero_add]
  congr 1
  calc ∑' n : ℕ, (realCosCoeff (fun θ ↦ f θ - realFourierPartialSum f N θ) (n + 1) ^ 2 +
        realSinCoeff (fun θ ↦ f θ - realFourierPartialSum f N θ) (n + 1) ^ 2)
      = ∑' n : ℕ, if N ≤ n then realCosCoeff f (n + 1) ^ 2 + realSinCoeff f (n + 1) ^ 2 else 0 :=
        tsum_congr fun n ↦ by rw [hc (n + 1), hs (n + 1)]; by_cases hn : N ≤ n <;> simp [hn]
    _ = ∑' k : ℕ, (realCosCoeff f (k + N + 1) ^ 2 + realSinCoeff f (k + N + 1) ^ 2) :=
        tsum_ite_le_eq_tsum_nat_add (fun _ ↦ by positivity)
          (summable_realFourierCoeff_sq (Lp.memLp f)) N

theorem tendsto_realFourierPartialSum_Lp (f : Lp ℝ 2 (haarAddCircle (T := 2 * Real.pi))) :
    Filter.Tendsto (fun N ↦ ContinuousMap.toLp (E := ℝ) 2 (haarAddCircle (T := 2 * Real.pi)) ℝ
        ⟨realFourierPartialSum f N, continuous_realFourierPartialSum f N⟩)
      Filter.atTop (nhds f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsub := ((tendsto_tsum_nat_add_zero (summable_realFourierCoeff_sq (Lp.memLp f))).const_mul
    (1 / 2 : ℝ))
  rw [mul_zero] at hsub
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsub
  simp only [Function.comp_def, Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun N ↦ by
    rw [norm_sub_rev, ← norm_sub_realFourierPartialSum_Lp_sq f N, Real.sqrt_sq (norm_nonneg _)]

/-- Generating set `{1} ∪ {cos (n + 1), sin (n + 1)}` in `C(AddCircle (2 * Real.pi), ℝ)`. -/
def realTrigModeContinuousSet : Set (C(AddCircle (2 * Real.pi), ℝ)) :=
  insert (1 : C(AddCircle (2 * Real.pi), ℝ))
    (Set.range (fun n : ℕ ↦ (⟨realCosMode (n + 1), continuous_realCosMode (n + 1)⟩ :
        C(AddCircle (2 * Real.pi), ℝ))) ∪
      Set.range (fun n : ℕ ↦ (⟨realSinMode (n + 1), continuous_realSinMode (n + 1)⟩ :
        C(AddCircle (2 * Real.pi), ℝ))))

/-- Membership characterization for `realTrigModeContinuousSet`. -/
theorem mem_realTrigModeContinuousSet_iff (f : C(AddCircle (2 * Real.pi), ℝ)) :
    f ∈ realTrigModeContinuousSet ↔
      f = 1 ∨
        (∃ n : ℕ, f = ⟨realCosMode (n + 1), continuous_realCosMode (n + 1)⟩) ∨
        (∃ n : ℕ, f = ⟨realSinMode (n + 1), continuous_realSinMode (n + 1)⟩) := by
  simp only [realTrigModeContinuousSet, Set.mem_insert_iff, Set.mem_union, Set.mem_range,
    @eq_comm _ _ f]

private lemma span_rat_topologicalClosure_eq_top_of_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] [ContinuousConstSMul ℚ E] {S : Set E}
    (hS : (Submodule.span ℝ S).topologicalClosure = ⊤) :
    (Submodule.span ℚ S).topologicalClosure = ⊤ := by
  have hq : ∀ (q : ℚ) (x : E), x ∈ closure (Submodule.span ℚ S : Set E) →
      (q : ℝ) • x ∈ closure (Submodule.span ℚ S : Set E) := fun q x hx ↦ by
    rw [Rat.cast_smul_eq_qsmul ℝ]
    exact closure_mono (by rintro _ ⟨y, hy, rfl⟩; exact Submodule.smul_mem _ q hy)
      (image_closure_subset_closure_image (continuous_const_smul q) ⟨x, hx, rfl⟩)
  let C : Submodule ℝ E :=
    { carrier := closure (Submodule.span ℚ S : Set E)
      zero_mem' := subset_closure (Submodule.zero_mem _)
      add_mem' := fun {x y} hx hy ↦ Metric.mem_closure_iff.mpr fun ε hε ↦
        let ⟨a, ha, hxa⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos hε)
        let ⟨b, hb, hyb⟩ := Metric.mem_closure_iff.mp hy (ε / 2) (half_pos hε)
        ⟨a + b, Submodule.add_mem _ ha hb,
          (dist_add_add_le x y a b).trans_lt ((add_lt_add hxa hyb).trans_le (by linarith))⟩
      smul_mem' := fun r x hx ↦ by
        have hr : r ∈ closure (Set.range ((↑) : ℚ → ℝ)) := by
          rw [Rat.denseRange_cast.closure_range]; exact Set.mem_univ r
        exact closure_minimal (by rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩; exact hq q x hx) isClosed_closure
          (image_closure_subset_closure_image
            (continuous_id.smul continuous_const : Continuous fun t : ℝ ↦ t • x) ⟨r, hr, rfl⟩) }
  have hle : Submodule.span ℝ S ≤ C :=
    Submodule.span_le.mpr fun _ hx ↦ subset_closure (Submodule.subset_span hx)
  rw [← Submodule.dense_iff_topologicalClosure_eq_top, dense_iff_closure_eq]
  exact Set.eq_univ_iff_forall.mpr fun x ↦ closure_minimal hle isClosed_closure
    (by rw [← Submodule.topologicalClosure_coe, hS, Submodule.top_coe]; exact Set.mem_univ x)

private def cmRe (x : C(AddCircle (2 * Real.pi), ℂ)) : C(AddCircle (2 * Real.pi), ℝ) :=
  ⟨fun θ ↦ (x θ).re, Complex.continuous_re.comp x.continuous⟩

private def cmIm (x : C(AddCircle (2 * Real.pi), ℂ)) : C(AddCircle (2 * Real.pi), ℝ) :=
  ⟨fun θ ↦ (x θ).im, Complex.continuous_im.comp x.continuous⟩

theorem span_real_realTrigModeContinuousSet_closure_eq_top :
    (Submodule.span ℝ realTrigModeContinuousSet).topologicalClosure = ⊤ := by
  rw [← Submodule.dense_iff_topologicalClosure_eq_top, Metric.dense_iff]
  intro f ε hε
  let fC : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨fun θ ↦ (f θ : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hfC : fC ∈
      (Submodule.span ℂ
        (Set.range (AddCircle.fourier (T := 2 * Real.pi)))).topologicalClosure := by
    rw [AddCircle.span_fourier_closure_eq_top]; exact Submodule.mem_top
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hfC
  obtain ⟨p, hp_mem, hp_dist⟩ := hfC ε hε
  let M := Submodule.span ℝ realTrigModeContinuousSet
  have hzeroM : (0 : C(AddCircle (2 * Real.pi), ℝ)) ∈ M := Submodule.zero_mem M
  have hreIm : ∀ x ∈ Submodule.span ℂ (Set.range (AddCircle.fourier (T := 2 * Real.pi))),
      cmRe x ∈ M ∧ cmIm x ∈ M := by
    intro x hx; refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨k, rfl⟩
      rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩ <;> rcases n with _ | n
      · refine ⟨Submodule.subset_span (Or.inl (by ext θ; simp [cmRe])), ?_⟩
        convert hzeroM using 1; ext θ; simp [cmIm]
      · exact ⟨Submodule.subset_span
            (Or.inr (Or.inl ⟨n, by ext θ; simp [cmRe, realCosMode_apply]⟩)),
          Submodule.subset_span (Or.inr (Or.inr ⟨n, by ext θ; simp [cmIm, realSinMode_apply]⟩))⟩
      · refine ⟨Submodule.subset_span (Or.inl (by ext θ; simp [cmRe])), ?_⟩
        convert hzeroM using 1; ext θ; simp [cmIm]
      · have hmemSin : (⟨realSinMode (n + 1), continuous_realSinMode (n + 1)⟩ :
            C(AddCircle (2 * Real.pi), ℝ)) ∈ M := Submodule.subset_span (Or.inr (Or.inr ⟨n, rfl⟩))
        refine ⟨Submodule.subset_span (Or.inr (Or.inl ⟨n, ?_⟩)), ?_⟩
        · ext θ; simp only [cmRe, ContinuousMap.coe_mk, realCosMode_apply]
          rw [← Int.cast_natCast (n + 1), AddCircle.fourier_neg, Complex.conj_re]
        · convert Submodule.neg_mem M hmemSin using 1
          ext θ; simp only [cmIm, ContinuousMap.coe_mk, neg_apply, realSinMode_apply]
          rw [← Int.cast_natCast (n + 1), AddCircle.fourier_neg, Complex.conj_im]
    · exact ⟨by convert hzeroM using 1; ext θ; simp [cmRe],
        by convert hzeroM using 1; ext θ; simp [cmIm]⟩
    · intro x y _ _ hx hy
      exact ⟨by convert Submodule.add_mem M hx.1 hy.1 using 1; ext θ; rfl,
        by convert Submodule.add_mem M hx.2 hy.2 using 1; ext θ; rfl⟩
    · intro c x _ hx
      refine ⟨?_, ?_⟩
      · convert Submodule.sub_mem M (Submodule.smul_mem M c.re hx.1)
          (Submodule.smul_mem M c.im hx.2) using 1; ext θ; simp [cmRe, cmIm, Complex.mul_re]
      · convert Submodule.add_mem M (Submodule.smul_mem M c.re hx.2)
          (Submodule.smul_mem M c.im hx.1) using 1; ext θ; simp [cmRe, cmIm, Complex.mul_im]
  refine ⟨cmRe p, ?_, (hreIm p hp_mem).1⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
  intro θ; calc |(f - cmRe p) θ| = |((fC - p) θ).re| := by simp [fC, cmRe]
    _ ≤ ‖(fC - p) θ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖fC - p‖ := ContinuousMap.norm_coe_le_norm _ _
    _ < ε := by simpa [dist_eq_norm] using hp_dist

theorem span_rat_realTrigModeContinuousSet_closure_eq_top :
    (Submodule.span ℚ realTrigModeContinuousSet).topologicalClosure = ⊤ :=
  span_rat_topologicalClosure_eq_top_of_real span_real_realTrigModeContinuousSet_closure_eq_top

end

end AddCircle

end PaperLib
