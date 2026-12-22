module

public import PaperLib.Analysis.TorusSobolev.RealFractional

import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.FourierCoeff

/-!
# One-Dimensional Real Spectral Operators and Separation Witnesses on the Unit Torus

Constructs the one-dimensional spectral derivative `derivL`, Helmholtz operator `helmholtzL`,
inverse Helmholtz operator `helmholtzInvL`, and regularized derivative `helmholtzInvDerivL` on
`RealFracSobolev (Fin 1) s` and `PeriodicSobolev 1 1 m`, proves compatibility of `derivL` with
classical differentiation of `realSobolevRep` for `1 / 2 < s`, and exhibits concrete cosine/sine
waves and strict regularity separation witnesses on `UnitAddTorus (Fin 1)`.

## Main declarations

* `UnitAddTorus.RealFracSobolev.derivL`, `UnitAddTorus.RealFracSobolev.helmholtzL`,
  `UnitAddTorus.RealFracSobolev.helmholtzInvL`, `UnitAddTorus.RealFracSobolev.helmholtzInvDerivL`,
  `UnitAddTorus.RealFracSobolev.hasDerivAt_realSobolevRep`.
* `UnitAddTorus.PeriodicSobolev.derivL`, `UnitAddTorus.PeriodicSobolev.helmholtzL`,
  `UnitAddTorus.PeriodicSobolev.helmholtzInvL`.
* `UnitAddTorus.RealFracSobolev.cosWave`, `UnitAddTorus.RealFracSobolev.sinWave`,
  `UnitAddTorus.RealFracSobolev.exists_memRealFracSobolev_not_memRealFracSobolev`,
  `UnitAddTorus.RealFracSobolev.exists_half_not_one_finOne`,
  `UnitAddTorus.RealFracSobolev.exists_one_not_two_finOne`.

## References

* Nilay Duruk Mutlubas, Igor Leite Freire, *The Cauchy problem and continuation of periodic
  solutions for a generalized Camassa-Holm equation*, arXiv:2202.07110 (2022) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate InnerProductSpace Real

namespace UnitAddTorus

section PrivateHelpers

variable {d : Type*} [Fintype d]

private abbrev ofRealLp (f : Lp ℝ 2 (volume : Measure (UnitAddTorus d))) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus d)) :=
  Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus d)) f

private theorem mFourierCoeff_congr_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : UnitAddTorus d → E} (h : f =ᵐ[volume] g) (k : d → ℤ) :
    mFourierCoeff f k = mFourierCoeff g k := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  exact integral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

private theorem mFourierCoeff_add_lp (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus d)))
    (k : d → ℤ) : mFourierCoeff (f + g) k = mFourierCoeff f k + mFourierCoeff g k := by
  rw [mFourierCoeff_congr_ae (Lp.coeFn_add f g)]
  exact mFourierCoeff_add ((Lp.memLp f).integrable one_le_two)
    ((Lp.memLp g).integrable one_le_two) k

private theorem mFourierCoeff_smul_lp (c : ℂ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d)))
    (k : d → ℤ) : mFourierCoeff (c • f) k = c * mFourierCoeff f k := by
  rw [mFourierCoeff_congr_ae (Lp.coeFn_smul c f), mFourierCoeff_smul, smul_eq_mul]

private theorem mFourierCoeff_sub_lp (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus d)))
    (k : d → ℤ) : mFourierCoeff (f - g) k = mFourierCoeff f k - mFourierCoeff g k := by
  rw [sub_eq_add_neg, mFourierCoeff_add_lp, show -g = (-1 : ℂ) • g from (neg_one_smul ℂ g).symm,
    mFourierCoeff_smul_lp, neg_one_mul, ← sub_eq_add_neg]

private theorem val_toFracSobolev_sub {s : ℝ} (u v : RealFracSobolev d s) :
    (u - v).toFracSobolev.val = u.toFracSobolev.val - v.toFracSobolev.val := by
  rw [RealFracSobolev.val_toFracSobolev, RealFracSobolev.val_toFracSobolev,
    RealFracSobolev.val_toFracSobolev, RealFracSobolev.val_sub, map_sub]

private theorem val_toFracSobolev_smul {s : ℝ} (c : ℝ) (u : RealFracSobolev d s) :
    (c • u).toFracSobolev.val = (c : ℂ) • u.toFracSobolev.val := by
  rw [RealFracSobolev.val_toFracSobolev, RealFracSobolev.val_toFracSobolev,
    RealFracSobolev.val_smul]
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (c • u.val), Lp.coeFn_smul c u.val,
    Lp.coeFn_smul (c : ℂ) (ofRealLp u.val), Complex.ofRealCLM.coeFn_compLpL u.val] with
    x h1 h2 h3 h4
  change ofRealLp (c • u.val) x = ((c : ℂ) • ofRealLp u.val) x
  rw [h1, h2, h3]
  simp only [Pi.smul_apply, h4, smul_eq_mul, Complex.ofRealCLM_apply, Complex.ofReal_mul]

private theorem summable_sobolevRep_term_of_real {s : ℝ} (hs : (Fintype.card d : ℝ) / 2 < s)
    {f : Lp ℝ 2 (volume : Measure (UnitAddTorus d))} (hf : MemRealFracSobolev s f)
    (z : UnitAddTorus d) :
    Summable fun n : d → ℤ ↦ mFourierCoeff (ofRealLp f) n * mFourier n z := by
  have hs0 : ((0 : ℕ) : ℝ) + (Fintype.card d : ℝ) / 2 < s := by simpa using hs
  exact (Summable.congr
    (summable_one_add_norm_pow_mul_norm_mFourierCoeff hs0 ((memRealFracSobolev_def s f).1 hf))
    fun n ↦ by simp only [norm_mul, norm_mFourier_apply, mul_one, pow_zero, one_mul]).of_norm

end PrivateHelpers

/-! ### 1. 1D Real Spectral Operators on `RealFracSobolev (Fin 1) s` and `PeriodicSobolev 1 1 m` -/

section SpectralOperators1D

private def freq1DSymbol (k : Fin 1 → ℤ) : ℂ := 2 * Real.pi * Complex.I * (k 0 : ℂ)

private theorem freq1DSymbol_herm (k : Fin 1 → ℤ) :
    freq1DSymbol (-k) = star (freq1DSymbol k) := by
  dsimp only [freq1DSymbol]
  simp only [Pi.neg_apply, Int.cast_neg, RCLike.star_def, map_mul, map_ofNat, conj_ofReal,
    conj_I, map_intCast]; ring

private theorem norm_freq1DSymbol_eq (k : Fin 1 → ℤ) :
    ‖freq1DSymbol k‖ = 2 * Real.pi * |(k 0 : ℝ)| := by
  dsimp only [freq1DSymbol]
  simp only [Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
    Complex.norm_intCast, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]

private theorem norm_freq1DSymbol_le (s : ℝ) (k : Fin 1 → ℤ) :
    ‖freq1DSymbol k‖ ≤ (2 * Real.pi) * torusBracketSq k ^ (((s + 1) - s) / 2) := by
  rw [norm_freq1DSymbol_eq, show (s + 1 - s) / 2 = (1 / 2 : ℝ) by ring, ← Real.sqrt_eq_rpow]
  have hsq : |(k 0 : ℝ)| ^ 2 ≤ torusBracketSq k := by
    rw [sq_abs, torusBracketSq_apply, Fin.sum_univ_one]; linarith
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hsq) (by positivity)

private def helmholtzSymbol (k : Fin 1 → ℤ) : ℂ :=
  ((1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2 : ℝ) : ℂ)

private theorem norm_helmholtzSymbol_le (s : ℝ) (k : Fin 1 → ℤ) :
    ‖helmholtzSymbol k‖ ≤ (2 * Real.pi) ^ 2 * torusBracketSq k ^ (((s + 2) - s) / 2) := by
  dsimp only [helmholtzSymbol]
  have h2pi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 :=
    one_le_pow₀ (by linarith [Real.two_le_pi] : (1 : ℝ) ≤ 2 * Real.pi)
  rw [show (s + 2 - s) / 2 = (1 : ℝ) by ring, Real.rpow_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), torusBracketSq_apply, Fin.sum_univ_one]
  nlinarith [sq_nonneg (k 0 : ℝ)]

private def helmholtzInvSymbol (k : Fin 1 → ℤ) : ℂ :=
  (((1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2)⁻¹ : ℝ) : ℂ)

private theorem norm_helmholtzInvSymbol_le (s : ℝ) (k : Fin 1 → ℤ) :
    ‖helmholtzInvSymbol k‖ ≤ 1 * torusBracketSq k ^ ((s - (s + 2)) / 2) := by
  dsimp only [helmholtzInvSymbol]
  have h2pi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 :=
    one_le_pow₀ (by linarith [Real.two_le_pi] : (1 : ℝ) ≤ 2 * Real.pi)
  rw [show (s - (s + 2)) / 2 = (-1 : ℝ) by ring, Real.rpow_neg_one, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  refine inv_anti₀ (torusBracketSq_pos k) ?_
  rw [torusBracketSq_apply, Fin.sum_univ_one]
  nlinarith [sq_nonneg (k 0 : ℝ)]

private def helmholtzInvDerivSymbol (k : Fin 1 → ℤ) : ℂ :=
  freq1DSymbol k * helmholtzInvSymbol k

private theorem norm_helmholtzInvDerivSymbol_le (s : ℝ) (k : Fin 1 → ℤ) :
    ‖helmholtzInvDerivSymbol k‖ ≤ 1 * torusBracketSq k ^ ((s - (s + 1)) / 2) := by
  dsimp only [helmholtzInvDerivSymbol]
  have h2pi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 :=
    one_le_pow₀ (by linarith [Real.two_le_pi] : (1 : ℝ) ≤ 2 * Real.pi)
  have hden_pos : 0 < 1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2 := by positivity
  rw [show (s - (s + 1)) / 2 = (-(1 / 2 : ℝ)) by ring, Real.rpow_neg (torusBracketSq_pos k).le,
    ← Real.sqrt_eq_rpow, one_mul, norm_mul, norm_freq1DSymbol_eq]
  dsimp only [helmholtzInvSymbol]
  rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hden_pos.le),
    ← div_eq_mul_inv, div_le_iff₀ hden_pos, ← div_eq_inv_mul,
    le_div_iff₀ (Real.sqrt_pos.2 (torusBracketSq_pos k))]
  have hsq : (2 * Real.pi * |(k 0 : ℝ)| * Real.sqrt (torusBracketSq k)) ^ 2 ≤
      (1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (torusBracketSq_pos k).le, mul_pow, mul_pow, sq_abs,
      torusBracketSq_apply, Fin.sum_univ_one]
    have hx : 0 ≤ (k 0 : ℝ) ^ 2 := sq_nonneg _
    nlinarith [sq_nonneg ((2 * Real.pi) ^ 2 * (k 0 : ℝ) ^ 2),
      mul_le_mul_of_nonneg_right h2pi hx, mul_le_mul_of_nonneg_right h2pi (mul_nonneg hx hx)]
  nlinarith [show 0 ≤ 2 * Real.pi * |(k 0 : ℝ)| * Real.sqrt (torusBracketSq k) by positivity]

namespace RealFracSobolev

/-- **1D spectral derivative** `RealFracSobolev (Fin 1) (s + 1) →L[ℝ] RealFracSobolev (Fin 1) s`
for `0 ≤ s`, acting on mode `k` by multiplication by `2π i (k 0)`. -/
def derivL {s : ℝ} (hs : 0 ≤ s) :
    RealFracSobolev (Fin 1) (s + 1) →L[ℝ] RealFracSobolev (Fin 1) s :=
  realMultiplierCLM hs freq1DSymbol freq1DSymbol_herm (norm_freq1DSymbol_le s)

@[simp]
theorem mFourierCoeff_derivL {s : ℝ} (hs : 0 ≤ s) (u : RealFracSobolev (Fin 1) (s + 1))
    (k : Fin 1 → ℤ) :
    mFourierCoeff (derivL hs u).toFracSobolev.val k =
      (2 * Real.pi * Complex.I * (k 0 : ℂ)) * mFourierCoeff u.toFracSobolev.val k := by
  dsimp only [derivL]; rw [mFourierCoeff_realMultiplierCLM]; rfl

theorem torusCosCoeff_derivL {s : ℝ} (hs : 0 ≤ s) (u : RealFracSobolev (Fin 1) (s + 1))
    (k : Fin 1 → ℤ) :
    torusCosCoeff (derivL hs u).val k = -(2 * Real.pi * (k 0 : ℝ)) * torusSinCoeff u.val k := by
  have h := mFourierCoeff_derivL hs u k
  rw [val_toFracSobolev, val_toFracSobolev, mFourierCoeff_ofRealLp, mFourierCoeff_ofRealLp] at h
  have hre := congrArg Complex.re h
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (k 0 : ℂ)) =
      ((2 * Real.pi * (k 0 : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring] at hre
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at hre; linarith

theorem torusSinCoeff_derivL {s : ℝ} (hs : 0 ≤ s) (u : RealFracSobolev (Fin 1) (s + 1))
    (k : Fin 1 → ℤ) :
    torusSinCoeff (derivL hs u).val k = (2 * Real.pi * (k 0 : ℝ)) * torusCosCoeff u.val k := by
  have h := mFourierCoeff_derivL hs u k
  rw [val_toFracSobolev, val_toFracSobolev, mFourierCoeff_ofRealLp, mFourierCoeff_ofRealLp] at h
  have him := congrArg Complex.im h
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (k 0 : ℂ)) =
      ((2 * Real.pi * (k 0 : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring] at him
  simp only [Complex.add_im, Complex.add_re, Complex.ofReal_im, Complex.ofReal_re,
    Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im] at him; linarith

theorem norm_derivL_le {s : ℝ} (hs : 0 ≤ s) (u : RealFracSobolev (Fin 1) (s + 1)) :
    ‖derivL hs u‖ ≤ (2 * Real.pi) * ‖u‖ :=
  norm_realMultiplierCLM_le hs freq1DSymbol freq1DSymbol_herm (norm_freq1DSymbol_le s) u

/-- `L²` skew-adjointness of `derivL`. -/
theorem inner_toL2_derivL_eq {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (u : RealFracSobolev (Fin 1) (s₁ + 1)) (v : RealFracSobolev (Fin 1) (s₂ + 1)) :
    ⟪toL2 hs₁ (derivL hs₁ u), toL2 (by linarith : 0 ≤ s₂ + 1) v⟫_ℝ =
      -⟪toL2 (by linarith : 0 ≤ s₁ + 1) u, toL2 hs₂ (derivL hs₂ v)⟫_ℝ := by
  simp only [toL2_apply]
  refine ((hasSum_inner_torusCoeff (derivL hs₁ u).val v.val).congr_fun fun k ↦ ?_).unique
    (hasSum_inner_torusCoeff u.val (derivL hs₂ v).val).neg
  simp only [RCLike.inner_apply, conj_trivial, torusCosCoeff_derivL, torusSinCoeff_derivL]; ring

/-- **1D Helmholtz operator** `I - ∂²` mapping `RealFracSobolev (Fin 1) (s + 2) →L[ℝ]
RealFracSobolev (Fin 1) s` for `0 ≤ s`. -/
def helmholtzL {s : ℝ} (hs : 0 ≤ s) :
    RealFracSobolev (Fin 1) (s + 2) →L[ℝ] RealFracSobolev (Fin 1) s :=
  realMultiplierCLM hs helmholtzSymbol
    (fun k ↦ by dsimp only [helmholtzSymbol]; simp) (norm_helmholtzSymbol_le s)

@[simp]
theorem mFourierCoeff_helmholtzL {s : ℝ} (hs : 0 ≤ s) (u : RealFracSobolev (Fin 1) (s + 2))
    (k : Fin 1 → ℤ) :
    mFourierCoeff (helmholtzL hs u).toFracSobolev.val k =
      ((1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2 : ℝ) : ℂ) * mFourierCoeff u.toFracSobolev.val k := by
  dsimp only [helmholtzL]; rw [mFourierCoeff_realMultiplierCLM]; rfl

theorem norm_helmholtzL_le {s : ℝ} (hs : 0 ≤ s) (u : RealFracSobolev (Fin 1) (s + 2)) :
    ‖helmholtzL hs u‖ ≤ (2 * Real.pi) ^ 2 * ‖u‖ :=
  norm_realMultiplierCLM_le hs helmholtzSymbol _ (norm_helmholtzSymbol_le s) u

/-- Decomposition `helmholtzL hs u = toLower _ u - derivL hs (derivL _ (toLower _ u))`. -/
theorem helmholtzL_eq_sub_derivL_comp {s : ℝ} (hs : 0 ≤ s)
    (u : RealFracSobolev (Fin 1) (s + 2)) :
    helmholtzL hs u =
      toLower (by linarith : s ≤ s + 2) u -
        derivL hs (derivL (by linarith : 0 ≤ s + 1)
          (toLower (by linarith : (s + 1) + 1 ≤ s + 2) u)) := by
  refine eq_of_mFourierCoeff_eq fun k ↦ ?_
  rw [val_toFracSobolev_sub, mFourierCoeff_sub_lp, mFourierCoeff_helmholtzL,
    mFourierCoeff_derivL, mFourierCoeff_derivL, toFracSobolev_toLower, toFracSobolev_toLower,
    FracSobolev.val_toLower, FracSobolev.val_toLower]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **1D inverse Helmholtz operator** `(I - ∂²)⁻¹ : RealFracSobolev (Fin 1) s →L[ℝ]
RealFracSobolev (Fin 1) (s + 2)`, valid for all `s : ℝ`. -/
def helmholtzInvL (s : ℝ) : RealFracSobolev (Fin 1) s →L[ℝ] RealFracSobolev (Fin 1) (s + 2) :=
  realMultiplierCLMOfLe (le_add_of_nonneg_right zero_le_two) helmholtzInvSymbol
    (fun k ↦ by dsimp only [helmholtzInvSymbol]; simp) (norm_helmholtzInvSymbol_le s)

@[simp]
theorem mFourierCoeff_helmholtzInvL (s : ℝ) (u : RealFracSobolev (Fin 1) s) (k : Fin 1 → ℤ) :
    mFourierCoeff (helmholtzInvL s u).toFracSobolev.val k =
      (((1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2)⁻¹ : ℝ) : ℂ) *
        mFourierCoeff u.toFracSobolev.val k := by
  dsimp only [helmholtzInvL]; rw [mFourierCoeff_realMultiplierCLMOfLe]; rfl

theorem norm_helmholtzInvL_le (s : ℝ) (u : RealFracSobolev (Fin 1) s) :
    ‖helmholtzInvL s u‖ ≤ ‖u‖ := by
  dsimp only [helmholtzInvL]
  simpa only [one_mul] using norm_realMultiplierCLMOfLe_le _ _ _ (norm_helmholtzInvSymbol_le s) u

@[simp]
theorem helmholtzL_helmholtzInvL {s : ℝ} (hs : 0 ≤ s) (u : RealFracSobolev (Fin 1) s) :
    helmholtzL hs (helmholtzInvL s u) = u := by
  refine eq_of_mFourierCoeff_eq fun k ↦ ?_
  rw [mFourierCoeff_helmholtzL, mFourierCoeff_helmholtzInvL, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (by positivity), Complex.ofReal_one, one_mul]

@[simp]
theorem helmholtzInvL_helmholtzL {s : ℝ} (hs : 0 ≤ s) (u : RealFracSobolev (Fin 1) (s + 2)) :
    helmholtzInvL s (helmholtzL hs u) = u := by
  refine eq_of_mFourierCoeff_eq fun k ↦ ?_
  rw [mFourierCoeff_helmholtzInvL, mFourierCoeff_helmholtzL, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (by positivity), Complex.ofReal_one, one_mul]

/-- **1D regularized derivative** `∂ (I - ∂²)⁻¹ : RealFracSobolev (Fin 1) s →L[ℝ]
RealFracSobolev (Fin 1) (s + 1)`, valid for all `s : ℝ`. -/
def helmholtzInvDerivL (s : ℝ) :
    RealFracSobolev (Fin 1) s →L[ℝ] RealFracSobolev (Fin 1) (s + 1) :=
  realMultiplierCLMOfLe (le_add_of_nonneg_right zero_le_one) helmholtzInvDerivSymbol
    (fun k ↦ by
      dsimp only [helmholtzInvDerivSymbol, helmholtzInvSymbol]
      rw [freq1DSymbol_herm, star_mul']; simp [mul_comm])
    (norm_helmholtzInvDerivSymbol_le s)

@[simp]
theorem mFourierCoeff_helmholtzInvDerivL (s : ℝ) (u : RealFracSobolev (Fin 1) s)
    (k : Fin 1 → ℤ) :
    mFourierCoeff (helmholtzInvDerivL s u).toFracSobolev.val k =
      ((2 * Real.pi * Complex.I * (k 0 : ℂ)) *
        (((1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2)⁻¹ : ℝ) : ℂ)) *
        mFourierCoeff u.toFracSobolev.val k := by
  dsimp only [helmholtzInvDerivL]; rw [mFourierCoeff_realMultiplierCLMOfLe]; rfl

theorem norm_helmholtzInvDerivL_le (s : ℝ) (u : RealFracSobolev (Fin 1) s) :
    ‖helmholtzInvDerivL s u‖ ≤ ‖u‖ := by
  dsimp only [helmholtzInvDerivL]
  simpa only [one_mul] using
    norm_realMultiplierCLMOfLe_le _ _ _ (norm_helmholtzInvDerivSymbol_le s) u

/-- **Compatibility of `derivL` with classical derivative**: if `1 / 2 < s` and
`u : RealFracSobolev (Fin 1) (s + 1)`, then `t ↦ realSobolevRep u.val (fun _ ↦ t)` is
differentiable everywhere on `ℝ` with derivative `realSobolevRep (derivL hs u).val (fun _ ↦ x)`. -/
theorem hasDerivAt_realSobolevRep {s : ℝ} (hs : 1 / 2 < s)
    (u : RealFracSobolev (Fin 1) (s + 1)) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ realSobolevRep u.val (fun _ ↦ (t : UnitAddCircle)))
      (realSobolevRep (derivL (by linarith) u).val (fun _ ↦ (x : UnitAddCircle))) x := by
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have hs1 : ((1 : ℕ) : ℝ) + (Fintype.card (Fin 1) : ℝ) / 2 < s + 1 := by
    simp only [Nat.cast_one, Fintype.card_fin]; linarith
  have hmem : MemFracSobolev (s + 1) (ofRealLp u.val) :=
    (memRealFracSobolev_def (s + 1) u.val).1 u.mem
  have hsum : Summable fun k : Fin 1 → ℤ ↦
      (2 * Real.pi) * ((1 + ‖k‖) ^ 1 * ‖mFourierCoeff (ofRealLp u.val) k‖) :=
    (summable_one_add_norm_pow_mul_norm_mFourierCoeff hs1 hmem).mul_left (2 * Real.pi)
  have hfour (k : Fin 1 → ℤ) (y : ℝ) :
      mFourier k (fun _ ↦ (y : UnitAddCircle)) = AddCircle.fourier (k 0) (y : UnitAddCircle) := by
    simp [mFourier]
  have hg : ∀ (k : Fin 1 → ℤ) (t : ℝ),
      HasDerivAt
        (fun y : ℝ ↦
          mFourierCoeff (ofRealLp u.val) k * mFourier k (fun _ ↦ (y : UnitAddCircle)))
        (mFourierCoeff (derivL hs0 u).toFracSobolev.val k *
          mFourier k (fun _ ↦ (t : UnitAddCircle)))
        t := fun k t ↦ by
    have hd := AddCircle.hasDerivAt_fourier 1 (k 0) t
    change HasDerivAt (fun y : ℝ ↦ AddCircle.fourier (k 0) (y : UnitAddCircle))
      (2 * (Real.pi : ℂ) * Complex.I * (k 0 : ℂ) / 1 * AddCircle.fourier (k 0)
          (t : UnitAddCircle)) t at hd
    rw [div_one] at hd
    simp_rw [hfour]
    rw [mFourierCoeff_derivL, val_toFracSobolev u]
    have hmul :
        (2 * Real.pi * Complex.I * (k 0 : ℂ) * mFourierCoeff (ofRealLp u.val) k) *
          AddCircle.fourier (k 0) (t : UnitAddCircle) =
        mFourierCoeff (ofRealLp u.val) k *
          (2 * (Real.pi : ℂ) * Complex.I * (k 0 : ℂ) * AddCircle.fourier (k 0)
              (t : UnitAddCircle)) := by
      ring
    rw [hmul]
    exact hd.const_mul (mFourierCoeff (ofRealLp u.val) k)
  have hg' : ∀ (k : Fin 1 → ℤ) (t : ℝ),
      ‖mFourierCoeff (derivL hs0 u).toFracSobolev.val k *
          mFourier k (fun _ ↦ (t : UnitAddCircle))‖ ≤
        (2 * Real.pi) * ((1 + ‖k‖) ^ 1 * ‖mFourierCoeff (ofRealLp u.val) k‖) := fun k t ↦ by
    rw [mFourierCoeff_derivL, val_toFracSobolev u, norm_mul, norm_mFourier_apply, mul_one]
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
      Complex.norm_intCast, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one, pow_one]
    have hk : |(k 0 : ℝ)| ≤ 1 + ‖k‖ := by
      have h1 : |(k 0 : ℝ)| ≤ ‖k‖ := by simpa [Int.norm_eq_abs] using norm_le_pi_norm k 0
      linarith [norm_nonneg k]
    calc 2 * Real.pi * |(k 0 : ℝ)| * ‖mFourierCoeff (ofRealLp u.val) k‖
        ≤ 2 * Real.pi * (1 + ‖k‖) * ‖mFourierCoeff (ofRealLp u.val) k‖ := by gcongr
      _ = 2 * Real.pi * ((1 + ‖k‖) * ‖mFourierCoeff (ofRealLp u.val) k‖) := by ring
  have hg0 : Summable fun k : Fin 1 → ℤ ↦
      mFourierCoeff (ofRealLp u.val) k * mFourier k (fun _ ↦ ((0 : ℝ) : UnitAddCircle)) :=
    summable_sobolevRep_term_of_real (by simp only [Fintype.card_fin]; linarith) u.mem _
  have htsum := hasDerivAt_tsum hsum hg hg' hg0 x
  have hfun : (fun t : ℝ ↦ realSobolevRep u.val (fun _ ↦ (t : UnitAddCircle))) =
      Complex.reCLM ∘ fun z : ℝ ↦
        ∑' n : Fin 1 → ℤ, mFourierCoeff (ofRealLp u.val) n *
          mFourier n (fun _ ↦ (z : UnitAddCircle)) := by
    ext t; rw [realSobolevRep_apply, sobolevRep_apply]; rfl
  have hval : realSobolevRep (derivL (by linarith) u).val (fun _ ↦ (x : UnitAddCircle)) =
      Complex.reCLM (∑' n : Fin 1 → ℤ, mFourierCoeff (derivL hs0 u).toFracSobolev.val n *
        mFourier n (fun _ ↦ (x : UnitAddCircle))) := by
    rw [realSobolevRep_apply, sobolevRep_apply, ← val_toFracSobolev]; rfl
  rw [hfun, hval]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x htsum

end RealFracSobolev

private theorem complex_real_mul_iff (a b c d r : ℝ) :
    (a : ℂ) + (b : ℂ) * I = (r : ℂ) * ((c : ℂ) + (d : ℂ) * I) ↔ a = r * c ∧ b = r * d := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ by rw [ha, hb]; push_cast; ring⟩
  · have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im] at hre; linarith
  · have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im] at him; linarith

namespace PeriodicSobolev

/-- **1D spectral derivative** `PeriodicSobolev 1 1 (m + 1) →L[ℝ] PeriodicSobolev 1 1 m`. -/
def derivL (m : ℕ) : PeriodicSobolev 1 1 (m + 1) →L[ℝ] PeriodicSobolev 1 1 m :=
  RealFracSobolev.toPeriodicSobolev.comp
    ((RealFracSobolev.derivL (Nat.cast_nonneg m)).comp
      ((RealFracSobolev.toLower (Nat.cast_succ m).ge).comp PeriodicSobolev.toRealFracSobolev))

theorem toRealFracSobolev_derivL {m : ℕ} (u : PeriodicSobolev 1 1 (m + 1)) :
    (derivL m u).toRealFracSobolev =
      RealFracSobolev.derivL (Nat.cast_nonneg m)
        (RealFracSobolev.toLower (Nat.cast_succ m).ge u.toRealFracSobolev) :=
  PeriodicSobolev.toRealFracSobolev_toPeriodicSobolev _

@[simp]
theorem torusCosCoeff_derivL {m : ℕ} (u : PeriodicSobolev 1 1 (m + 1)) (k : Fin 1 → ℤ) :
    torusCosCoeff (derivL m u).val k = -(2 * Real.pi * (k 0 : ℝ)) * torusSinCoeff u.val k := by
  have h := congrArg (fun w : RealFracSobolev (Fin 1) m ↦ torusCosCoeff w.val k)
    (toRealFracSobolev_derivL u)
  simpa only [PeriodicSobolev.val_toRealFracSobolev, torusCosCoeff_periodicL2ToVolCLE,
    torusSinCoeff_periodicL2ToVolCLE, RealFracSobolev.torusCosCoeff_derivL,
    RealFracSobolev.val_toLower] using h

@[simp]
theorem torusSinCoeff_derivL {m : ℕ} (u : PeriodicSobolev 1 1 (m + 1)) (k : Fin 1 → ℤ) :
    torusSinCoeff (derivL m u).val k = (2 * Real.pi * (k 0 : ℝ)) * torusCosCoeff u.val k := by
  have h := congrArg (fun w : RealFracSobolev (Fin 1) m ↦ torusSinCoeff w.val k)
    (toRealFracSobolev_derivL u)
  simpa only [PeriodicSobolev.val_toRealFracSobolev, torusCosCoeff_periodicL2ToVolCLE,
    torusSinCoeff_periodicL2ToVolCLE, RealFracSobolev.torusSinCoeff_derivL,
    RealFracSobolev.val_toLower] using h

/-- **1D Helmholtz operator** `I - ∂²` on `PeriodicSobolev 1 1 (m + 2) →L[ℝ]
PeriodicSobolev 1 1 m`. -/
def helmholtzL (m : ℕ) : PeriodicSobolev 1 1 (m + 2) →L[ℝ] PeriodicSobolev 1 1 m :=
  RealFracSobolev.toPeriodicSobolev.comp
    ((RealFracSobolev.helmholtzL (Nat.cast_nonneg m)).comp
      ((RealFracSobolev.toLower (by push_cast; rfl : (m : ℝ) + 2 ≤ ((m + 2 : ℕ) : ℝ))).comp
        PeriodicSobolev.toRealFracSobolev))

theorem toRealFracSobolev_helmholtzL {m : ℕ} (u : PeriodicSobolev 1 1 (m + 2)) :
    (helmholtzL m u).toRealFracSobolev =
      RealFracSobolev.helmholtzL (Nat.cast_nonneg m)
        (RealFracSobolev.toLower (by push_cast; rfl : (m : ℝ) + 2 ≤ ((m + 2 : ℕ) : ℝ))
          u.toRealFracSobolev) :=
  PeriodicSobolev.toRealFracSobolev_toPeriodicSobolev _

private theorem helmholtzL_coeff_pair {m : ℕ} (u : PeriodicSobolev 1 1 (m + 2)) (k : Fin 1 → ℤ) :
    torusCosCoeff (helmholtzL m u).val k =
        (1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2) * torusCosCoeff u.val k ∧
      torusSinCoeff (helmholtzL m u).val k =
        (1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2) * torusSinCoeff u.val k := by
  have h := congrArg (fun w : RealFracSobolev (Fin 1) m ↦
      mFourierCoeff w.toFracSobolev.val k) (toRealFracSobolev_helmholtzL u)
  rw [RealFracSobolev.mFourierCoeff_helmholtzL, RealFracSobolev.val_toFracSobolev,
    RealFracSobolev.val_toFracSobolev, RealFracSobolev.val_toLower,
    PeriodicSobolev.val_toRealFracSobolev, PeriodicSobolev.val_toRealFracSobolev,
    mFourierCoeff_ofRealLp, mFourierCoeff_ofRealLp,
    torusCosCoeff_periodicL2ToVolCLE, torusCosCoeff_periodicL2ToVolCLE,
    torusSinCoeff_periodicL2ToVolCLE, torusSinCoeff_periodicL2ToVolCLE] at h
  exact (complex_real_mul_iff _ _ _ _ _).1 h

@[simp]
theorem torusCosCoeff_helmholtzL {m : ℕ} (u : PeriodicSobolev 1 1 (m + 2)) (k : Fin 1 → ℤ) :
    torusCosCoeff (helmholtzL m u).val k =
      (1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2) * torusCosCoeff u.val k :=
  (helmholtzL_coeff_pair u k).1

@[simp]
theorem torusSinCoeff_helmholtzL {m : ℕ} (u : PeriodicSobolev 1 1 (m + 2)) (k : Fin 1 → ℤ) :
    torusSinCoeff (helmholtzL m u).val k =
      (1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2) * torusSinCoeff u.val k :=
  (helmholtzL_coeff_pair u k).2

/-- **1D inverse Helmholtz operator** `(I - ∂²)⁻¹ : PeriodicSobolev 1 1 m →L[ℝ]
PeriodicSobolev 1 1 (m + 2)`. -/
def helmholtzInvL (m : ℕ) : PeriodicSobolev 1 1 m →L[ℝ] PeriodicSobolev 1 1 (m + 2) :=
  (RealFracSobolev.toPeriodicSobolev (d := 1) (m := m + 2)).comp
    ((RealFracSobolev.toLower (by push_cast; rfl : ((m + 2 : ℕ) : ℝ) ≤ (m : ℝ) + 2)).comp
      ((RealFracSobolev.helmholtzInvL (m : ℝ)).comp PeriodicSobolev.toRealFracSobolev))

theorem toRealFracSobolev_helmholtzInvL {m : ℕ} (u : PeriodicSobolev 1 1 m) :
    (helmholtzInvL m u).toRealFracSobolev =
      RealFracSobolev.toLower (by push_cast; rfl : ((m + 2 : ℕ) : ℝ) ≤ (m : ℝ) + 2)
        (RealFracSobolev.helmholtzInvL (m : ℝ) u.toRealFracSobolev) :=
  PeriodicSobolev.toRealFracSobolev_toPeriodicSobolev _

private theorem helmholtzInvL_coeff_pair {m : ℕ} (u : PeriodicSobolev 1 1 m) (k : Fin 1 → ℤ) :
    torusCosCoeff (helmholtzInvL m u).val k =
        (1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2)⁻¹ * torusCosCoeff u.val k ∧
      torusSinCoeff (helmholtzInvL m u).val k =
        (1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2)⁻¹ * torusSinCoeff u.val k := by
  have h := congrArg (fun w : RealFracSobolev (Fin 1) ((m + 2 : ℕ) : ℝ) ↦
      mFourierCoeff w.toFracSobolev.val k) (toRealFracSobolev_helmholtzInvL u)
  rw [RealFracSobolev.toFracSobolev_toLower, FracSobolev.val_toLower,
    RealFracSobolev.mFourierCoeff_helmholtzInvL,
    RealFracSobolev.val_toFracSobolev, RealFracSobolev.val_toFracSobolev,
    PeriodicSobolev.val_toRealFracSobolev, PeriodicSobolev.val_toRealFracSobolev,
    mFourierCoeff_ofRealLp, mFourierCoeff_ofRealLp,
    torusCosCoeff_periodicL2ToVolCLE, torusCosCoeff_periodicL2ToVolCLE,
    torusSinCoeff_periodicL2ToVolCLE, torusSinCoeff_periodicL2ToVolCLE] at h
  exact (complex_real_mul_iff _ _ _ _ _).1 h

@[simp]
theorem torusCosCoeff_helmholtzInvL {m : ℕ} (u : PeriodicSobolev 1 1 m) (k : Fin 1 → ℤ) :
    torusCosCoeff (helmholtzInvL m u).val k =
      (1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2)⁻¹ * torusCosCoeff u.val k :=
  (helmholtzInvL_coeff_pair u k).1

@[simp]
theorem torusSinCoeff_helmholtzInvL {m : ℕ} (u : PeriodicSobolev 1 1 m) (k : Fin 1 → ℤ) :
    torusSinCoeff (helmholtzInvL m u).val k =
      (1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2)⁻¹ * torusSinCoeff u.val k :=
  (helmholtzInvL_coeff_pair u k).2

end PeriodicSobolev

end SpectralOperators1D

/-! ### 2. Concrete Cosine/Sine Witnesses and Order-Separation Counterexamples -/

section Witnesses

namespace RealFracSobolev

variable {d : Type*} [Fintype d]

private noncomputable def cosWaveCoeff (k n : d → ℤ) : ℂ := by
  classical
  exact (1 / 2 : ℂ) * (if n = k then 1 else 0) + (1 / 2 : ℂ) * (if n = -k then 1 else 0)

private noncomputable def sinWaveCoeff (k n : d → ℤ) : ℂ := by
  classical
  exact -(Complex.I / 2) * (if n = k then 1 else 0) + (Complex.I / 2) * (if n = -k then 1 else 0)

private theorem cosWaveCoeff_herm (k n : d → ℤ) :
    cosWaveCoeff k (-n) = star (cosWaveCoeff k n) := by
  classical
  dsimp only [cosWaveCoeff]
  have h1 : (-n = k) ↔ (n = -k) := neg_eq_iff_eq_neg
  have h2 : (-n = -k) ↔ (n = k) := neg_inj
  simp only [h1, h2, RCLike.star_def, map_add, map_mul, map_div₀, map_one, map_ofNat]
  split_ifs <;> simp [add_comm]

private theorem sinWaveCoeff_herm (k n : d → ℤ) :
    sinWaveCoeff k (-n) = star (sinWaveCoeff k n) := by
  classical
  dsimp only [sinWaveCoeff]
  have h1 : (-n = k) ↔ (n = -k) := neg_eq_iff_eq_neg
  have h2 : (-n = -k) ↔ (n = k) := neg_inj
  simp only [h1, h2, RCLike.star_def, map_add, map_neg, map_mul, map_div₀, map_ofNat, conj_I]
  split_ifs <;> simp <;> ring

private theorem summable_wave_energy (s : ℝ) (k : d → ℤ) (c : (d → ℤ) → ℂ)
    (hc : ∀ n ∉ ({k, -k} : Finset (d → ℤ)), c n = 0) :
    Summable fun n : d → ℤ ↦ torusBracketSq n ^ s * ‖c n‖ ^ 2 :=
  summable_of_ne_finset_zero (s := {k, -k}) fun n hn ↦ by rw [hc n hn]; simp

/-- **Real cosine mode** `z ↦ Re (mFourier k z)` viewed inside `RealFracSobolev d s`. -/
def cosWave (s : ℝ) (k : d → ℤ) : RealFracSobolev d s :=
  ofRealCoeffs (cosWaveCoeff k) (cosWaveCoeff_herm k)
    (summable_wave_energy s k (cosWaveCoeff k) fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [cosWaveCoeff, hn.1, hn.2])
    (summable_of_ne_finset_zero (s := {k, -k}) fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [cosWaveCoeff, hn.1, hn.2])

/-- **Real sine mode** `z ↦ Im (mFourier k z)` viewed inside `RealFracSobolev d s`. -/
def sinWave (s : ℝ) (k : d → ℤ) : RealFracSobolev d s :=
  ofRealCoeffs (sinWaveCoeff k) (sinWaveCoeff_herm k)
    (summable_wave_energy s k (sinWaveCoeff k) fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [sinWaveCoeff, hn.1, hn.2])
    (summable_of_ne_finset_zero (s := {k, -k}) fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [sinWaveCoeff, hn.1, hn.2])

@[simp]
theorem mFourierCoeff_cosWave (s : ℝ) (k n : d → ℤ) [Decidable (n = k)] [Decidable (n = -k)] :
    mFourierCoeff (cosWave s k).toFracSobolev.val n =
      (1 / 2 : ℂ) * (if n = k then 1 else 0) + (1 / 2 : ℂ) * (if n = -k then 1 else 0) := by
  dsimp only [cosWave]
  rw [mFourierCoeff_ofRealCoeffs]; dsimp only [cosWaveCoeff]; split_ifs <;> rfl

@[simp]
theorem mFourierCoeff_sinWave (s : ℝ) (k n : d → ℤ) [Decidable (n = k)] [Decidable (n = -k)] :
    mFourierCoeff (sinWave s k).toFracSobolev.val n =
      -(Complex.I / 2) * (if n = k then 1 else 0) +
        (Complex.I / 2) * (if n = -k then 1 else 0) := by
  dsimp only [sinWave]
  rw [mFourierCoeff_ofRealCoeffs]; dsimp only [sinWaveCoeff]; split_ifs <;> rfl

theorem cosWave_one_ne_zero (s : ℝ) :
    cosWave s (fun _ : Fin 1 ↦ (1 : ℤ)) ≠ 0 := fun h ↦ by
  have hc := congrArg (fun u : RealFracSobolev (Fin 1) s ↦ mFourierCoeff u.toFracSobolev.val
    (fun _ ↦ 1)) h
  have hne : (fun _ : Fin 1 ↦ (1 : ℤ)) ≠ -(fun _ : Fin 1 ↦ (1 : ℤ)) := fun h0 ↦ by
    have h00 := congrFun h0 0; simp at h00
  rw [mFourierCoeff_cosWave, ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0),
    ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hne)] at hc
  have hz : mFourierCoeff (0 : RealFracSobolev (Fin 1) s).toFracSobolev.val (fun _ ↦ 1) = 0 := by
    rw [val_toFracSobolev, val_zero, map_zero,
      mFourierCoeff_congr_ae (Lp.coeFn_zero ℂ 2 volume),
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]; simp
  rw [hz] at hc; norm_num at hc

/-- Exact Sobolev norm of `cos (2π x)` on `UnitAddTorus (Fin 1)`:
`‖cosWave s (fun _ ↦ 1)‖ = 2 ^ ((s - 1) / 2)`. -/
theorem norm_cosWave_one (s : ℝ) :
    ‖cosWave s (fun _ : Fin 1 ↦ (1 : ℤ))‖ = (2 : ℝ) ^ ((s - 1) / 2) := by
  let k₁ : Fin 1 → ℤ := fun _ ↦ 1
  have hne : k₁ ≠ -k₁ := fun h0 ↦ by have h00 := congrFun h0 0; simp [k₁] at h00
  have hb : torusBracketSq k₁ = 2 := by simp [torusBracketSq_apply, k₁]; norm_num
  have hts : HasSum (fun n : Fin 1 → ℤ ↦ torusBracketSq n ^ s *
        ‖mFourierCoeff (cosWave s k₁).toFracSobolev.val n‖ ^ 2) ((2 : ℝ) ^ (s - 1)) := by
    rw [show (2 : ℝ) ^ (s - 1) = (2 : ℝ) ^ s * (1 / 4 : ℝ) + (2 : ℝ) ^ s * (1 / 4 : ℝ) by
      rw [Real.rpow_sub zero_lt_two, Real.rpow_one]; ring]
    refine ((hasSum_ite_eq k₁ ((2 : ℝ) ^ s * (1 / 4 : ℝ))).add
      (hasSum_ite_eq (-k₁) ((2 : ℝ) ^ s * (1 / 4 : ℝ)))).congr_fun fun n ↦ ?_
    rw [mFourierCoeff_cosWave]
    by_cases hn1 : n = k₁
    · rw [hn1, hb]; simp [hne]; norm_num
    · by_cases hn2 : n = -k₁
      · rw [hn2, torusBracketSq_neg, hb]; simp [hne.symm]; norm_num
      · simp [hn1, hn2]
  have hsq : ‖cosWave s k₁‖ ^ 2 = ((2 : ℝ) ^ ((s - 1) / 2)) ^ 2 := by
    have hns := FracSobolev.hasSum_norm_sq (cosWave s k₁).toFracSobolev
    rw [norm_toFracSobolev] at hns
    rw [hns.unique hts, ← Real.rpow_two ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two]; congr 1; ring
  nlinarith [norm_nonneg (cosWave s k₁), Real.rpow_nonneg zero_le_two ((s - 1) / 2)]

/-- Pointwise evaluation of `cosWave s (fun _ ↦ 1)` recovers `Real.cos (2 * π * x)`. -/
theorem realSobolevRep_cosWave_one {s : ℝ} (_hs : 1 / 2 < s) (x : ℝ) :
    realSobolevRep (cosWave s (fun _ : Fin 1 ↦ (1 : ℤ))).val (fun _ ↦ (x : UnitAddCircle)) =
      Real.cos (2 * Real.pi * x) := by
  let k₁ : Fin 1 → ℤ := fun _ ↦ 1
  have hne : k₁ ≠ -k₁ := fun h0 ↦ by have h00 := congrFun h0 0; simp [k₁] at h00
  let z : UnitAddTorus (Fin 1) := fun _ ↦ (x : UnitAddCircle)
  rw [realSobolevRep_apply, sobolevRep_apply]
  have hfin : ∑' n : Fin 1 → ℤ,
      mFourierCoeff
        (Complex.ofRealCLM.compLpL 2
          (volume : Measure (UnitAddTorus (Fin 1))) (cosWave s k₁).val) n * mFourier n z =
      ∑ n ∈ ({k₁, -k₁} : Finset (Fin 1 → ℤ)),
        mFourierCoeff
          (Complex.ofRealCLM.compLpL 2
            (volume : Measure (UnitAddTorus (Fin 1))) (cosWave s k₁).val) n * mFourier n z :=
    tsum_eq_sum fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      rw [← val_toFracSobolev (cosWave s k₁), mFourierCoeff_cosWave,
        ite_eq_right_iff.mpr fun h ↦ absurd h hn.1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hn.2]; simp
  rw [hfin, Finset.sum_pair hne, ← val_toFracSobolev (cosWave s k₁),
    mFourierCoeff_cosWave, mFourierCoeff_cosWave]
  simp only [↓reduceIte, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne.symm), mul_one, mul_zero, add_zero, zero_add]
  have hconj : mFourier (-k₁) z = conj (mFourier k₁ z) := by
    change mFourier (-k₁) z = star (mFourier k₁ z)
    rw [← ContinuousMap.star_apply, mFourier_neg]; rfl
  rw [hconj, show ((1 / 2 : ℂ) * mFourier k₁ z + (1 / 2 : ℂ) * conj (mFourier k₁ z)).re =
      (mFourier k₁ z).re by simp; ring, TauCeti.UnitAddTorus.mFourier_coe_apply]
  simp only [k₁, Fin.sum_univ_one, Int.cast_one, one_mul]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
    neg_zero, add_zero]

theorem derivL_cosWave_one {s : ℝ} (hs : 0 ≤ s) :
    derivL hs (cosWave (s + 1) (fun _ : Fin 1 ↦ (1 : ℤ))) =
      -(2 * Real.pi) • sinWave s (fun _ : Fin 1 ↦ (1 : ℤ)) := by
  have hne : (fun _ : Fin 1 ↦ (1 : ℤ)) ≠ -(fun _ : Fin 1 ↦ (1 : ℤ)) := fun h0 ↦ by
    have h00 := congrFun h0 0; simp at h00
  refine eq_of_mFourierCoeff_eq fun k ↦ ?_
  rw [mFourierCoeff_derivL, val_toFracSobolev_smul, mFourierCoeff_smul_lp,
    mFourierCoeff_cosWave, mFourierCoeff_sinWave]
  by_cases h1 : k = fun _ ↦ 1
  · subst h1; simp [hne]; ring
  · by_cases h2 : k = -(fun _ ↦ 1)
    · subst h2; simp [hne.symm]; ring
    · simp [h1, h2]

theorem helmholtzL_cosWave_one {s : ℝ} (hs : 0 ≤ s) :
    helmholtzL hs (cosWave (s + 2) (fun _ : Fin 1 ↦ (1 : ℤ))) =
      (1 + (2 * Real.pi) ^ 2) • cosWave s (fun _ : Fin 1 ↦ (1 : ℤ)) := by
  refine eq_of_mFourierCoeff_eq fun k ↦ ?_
  rw [mFourierCoeff_helmholtzL, val_toFracSobolev_smul, mFourierCoeff_smul_lp,
    mFourierCoeff_cosWave, mFourierCoeff_cosWave]
  by_cases h1 : k = fun _ ↦ 1
  · subst h1; simp
  · by_cases h2 : k = -(fun _ ↦ 1)
    · subst h2; simp
    · simp [h1, h2]

theorem helmholtzInvL_cosWave_one (s : ℝ) :
    helmholtzInvL s (cosWave s (fun _ : Fin 1 ↦ (1 : ℤ))) =
      (1 + (2 * Real.pi) ^ 2)⁻¹ • cosWave (s + 2) (fun _ : Fin 1 ↦ (1 : ℤ)) := by
  refine eq_of_mFourierCoeff_eq fun k ↦ ?_
  rw [mFourierCoeff_helmholtzInvL, val_toFracSobolev_smul, mFourierCoeff_smul_lp,
    mFourierCoeff_cosWave, mFourierCoeff_cosWave]
  by_cases h1 : k = fun _ ↦ 1
  · subst h1; simp
  · by_cases h2 : k = -(fun _ ↦ 1)
    · subst h2; simp
    · simp [h1, h2]

/-- **Strict regularity separation** on `UnitAddTorus (Fin 1)`: for any `s₁ < s₂` with
`0 < s₂`, there exists `u : RealFracSobolev (Fin 1) s₁` not belonging to `MemRealFracSobolev s₂`. -/
theorem exists_memRealFracSobolev_not_memRealFracSobolev {s₁ s₂ : ℝ} (hs₂ : 0 < s₂)
    (hlt : s₁ < s₂) :
    ∃ u : RealFracSobolev (Fin 1) s₁, ¬ MemRealFracSobolev s₂ u.val := by
  classical
  let t : ℝ := max s₁ 0
  have ht0 : 0 ≤ t := le_max_right s₁ 0
  have hts₁ : s₁ ≤ t := le_max_left s₁ 0
  have hlt' : t < s₂ := max_lt hlt hs₂
  let mode : ℕ → (Fin 1 → ℤ) := fun n _ ↦ ((2 ^ n : ℕ) : ℤ)
  have hmode_pos (n : ℕ) : 0 < mode n 0 := by simp only [mode]; exact_mod_cast pow_pos zero_lt_two n
  have hmode_inj : Function.Injective mode := fun a b hab ↦ by
    have h0 := congrFun hab 0; simp only [mode] at h0
    exact Nat.pow_right_injective (by norm_num : 1 < 2) (by exact_mod_cast h0)
  have hdisj (n m : ℕ) : mode n ≠ -mode m := fun h ↦ by
    have h0 := congrFun h 0; simp only [Pi.neg_apply] at h0; linarith [hmode_pos n, hmode_pos m]
  have huniq {a b : ℕ} {k : Fin 1 → ℤ} (ha : mode a = k ∨ -mode a = k)
      (hb : mode b = k ∨ -mode b = k) : a = b := by
    rcases ha with rfl | rfl <;> rcases hb with h | h
    · exact hmode_inj h.symm
    · exact absurd h.symm (hdisj a b)
    · exact absurd h (hdisj b a)
    · exact hmode_inj (neg_inj.1 h.symm)
  let amp : ℕ → ℝ := fun n ↦ torusBracketSq (mode n) ^ (-((t + s₂) / 4))
  let c : (Fin 1 → ℤ) → ℝ := fun k ↦
    if h : ∃ n : ℕ, mode n = k ∨ -mode n = k then amp h.choose else 0
  have hc_mode (n : ℕ) : c (mode n) = amp n := by
    simp only [c]; split_ifs with h
    · exact congrArg amp (huniq h.choose_spec (Or.inl rfl))
    · exact absurd ⟨n, Or.inl rfl⟩ h
  have hc_neg_mode (n : ℕ) : c (-mode n) = amp n := by
    simp only [c]; split_ifs with h
    · exact congrArg amp (huniq h.choose_spec (Or.inr rfl))
    · exact absurd ⟨n, Or.inr rfl⟩ h
  have hc_even (k : Fin 1 → ℤ) : c (-k) = c k := by
    have hex : (∃ n : ℕ, mode n = -k ∨ -mode n = -k) ↔ (∃ n : ℕ, mode n = k ∨ -mode n = k) :=
      exists_congr fun n ↦ ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (by rw [h1, neg_neg]))
        (fun h1 ↦ Or.inl (neg_inj.1 h1)),
        fun h ↦ h.elim (fun h1 ↦ Or.inr (by rw [h1]))
          (fun h1 ↦ Or.inl (neg_inj.1 (by rw [h1, neg_neg])))⟩
    by_cases h1 : ∃ n : ℕ, mode n = -k ∨ -mode n = -k
    · have h2 : ∃ n : ℕ, mode n = k ∨ -mode n = k := hex.1 h1
      have h1k : mode h1.choose = k ∨ -mode h1.choose = k :=
        h1.choose_spec.elim (fun h ↦ Or.inr (by rw [h, neg_neg])) (fun h ↦ Or.inl (neg_inj.1 h))
      simp only [c, h1, h2, ↓reduceDIte]
      exact congrArg amp (huniq h1k h2.choose_spec)
    · have h2 : ¬ ∃ n : ℕ, mode n = k ∨ -mode n = k := fun h ↦ h1 (hex.2 h)
      simp only [c, h1, h2, ↓reduceDIte]
  have hbr_ge (n : ℕ) : (4 : ℝ) ^ n ≤ torusBracketSq (mode n) := by
    rw [torusBracketSq_apply, Fin.sum_univ_one]
    simp only [mode, Nat.cast_pow, Nat.cast_ofNat, Int.cast_pow, Int.cast_ofNat]
    rw [← pow_mul, mul_comm n 2, show (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n by rw [pow_mul]; norm_num]
    linarith
  have hamp_sq (n : ℕ) : amp n ^ 2 = torusBracketSq (mode n) ^ (-((t + s₂) / 2)) := by
    dsimp only [amp]; rw [← Real.rpow_two, ← Real.rpow_mul (torusBracketSq_pos _).le]; congr 1; ring
  have hsum_nat : Summable fun n : ℕ ↦ torusBracketSq (mode n) ^ t * amp n ^ 2 := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (torusBracketSq_rpow_nonneg t _) (sq_nonneg _)) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
          (by linarith : -(s₂ - t) < 0)))
    rw [hamp_sq, ← torusBracketSq_rpow_add, show t + -((t + s₂) / 2) = -((s₂ - t) / 2) by ring]
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) (hbr_ge n) (by linarith)).trans_eq ?_
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), Nat.cast_mul, Nat.cast_ofNat,
      show (2 : ℝ) * (n : ℝ) * -((s₂ - t) / 2) = -(s₂ - t) * (n : ℝ) by ring,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hsum_pos : Summable fun k : Fin 1 → ℤ ↦
      if k ∈ Set.range mode then torusBracketSq k ^ t * c k ^ 2 else 0 :=
    (Function.Injective.summable_iff hmode_inj fun k hk ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h hk).1
      (hsum_nat.congr fun n ↦ by
        simp only [Function.comp_apply, Set.mem_range_self, ↓reduceIte, hc_mode])
  have hsum_neg : Summable fun k : Fin 1 → ℤ ↦
      if -k ∈ Set.range mode then torusBracketSq k ^ t * c k ^ 2 else 0 :=
    ((Equiv.neg (Fin 1 → ℤ)).summable_iff.2 hsum_pos).congr fun k ↦ by
      simp only [Function.comp_apply, Equiv.neg_apply, torusBracketSq_neg, hc_even k]
  have hsum_t : Summable fun k : Fin 1 → ℤ ↦ torusBracketSq k ^ t * (c k ^ 2 + (0 : ℝ) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (torusBracketSq_rpow_nonneg t _)
        (by positivity)) (fun k ↦ ?_) (hsum_pos.add hsum_neg)
    by_cases h1 : k ∈ Set.range mode
    · simp only [h1, ↓reduceIte, zero_pow two_ne_zero, add_zero]
      refine le_add_of_nonneg_right ?_
      split_ifs
      · exact mul_nonneg (torusBracketSq_rpow_nonneg t _) (sq_nonneg _)
      · exact le_rfl
    · by_cases h2 : -k ∈ Set.range mode
      · simp only [h1, h2, ↓reduceIte, zero_pow two_ne_zero, add_zero, zero_add, le_refl]
      · have hc0 : c k = 0 := by
          simp only [c]; split_ifs with h
          · obtain ⟨n, hn | hn⟩ := h
            · exact absurd ⟨n, hn⟩ h1
            · exact absurd ⟨n, neg_eq_iff_eq_neg.1 hn⟩ h2
          · rfl
        simp [hc0]
  have hl2 : Summable fun k : Fin 1 → ℤ ↦ c k ^ 2 + (0 : ℝ) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ le_mul_of_one_le_left (by positivity) (one_le_torusBracketSq_rpow ht0 k)) hsum_t
  let u_t : RealFracSobolev (Fin 1) t :=
    ofRealFourierCoeffs c 0 hc_even (fun _ ↦ by simp) hsum_t hl2
  refine ⟨toLower hts₁ u_t, fun hu2 ↦ ?_⟩
  rw [memRealFracSobolev_iff] at hu2
  have hnat2 : Summable fun n : ℕ ↦ torusBracketSq (mode n) ^ s₂ * amp n ^ 2 :=
    (hu2.comp_injective hmode_inj).congr fun n ↦ by
      dsimp only [Function.comp_apply, u_t]
      rw [val_toLower, torusCosCoeff_ofRealFourierCoeffs, torusSinCoeff_ofRealFourierCoeffs,
        hc_mode, Pi.zero_apply, zero_pow two_ne_zero, add_zero]
  have hge1 : ∀ n : ℕ, 1 ≤ torusBracketSq (mode n) ^ s₂ * amp n ^ 2 := fun n ↦ by
    rw [hamp_sq, ← torusBracketSq_rpow_add, show s₂ + -((t + s₂) / 2) = (s₂ - t) / 2 by ring]
    exact one_le_torusBracketSq_rpow (by linarith) (mode n)
  linarith [ge_of_tendsto hnat2.tendsto_atTop_zero (Eventually.of_forall hge1)]

/-- Concrete separation witness on `UnitAddTorus (Fin 1)`: `H^{1/2} \ H^1 ≠ ∅`. -/
theorem exists_half_not_one_finOne :
    ∃ u : RealFracSobolev (Fin 1) (1 / 2), ¬ MemRealFracSobolev 1 u.val :=
  exists_memRealFracSobolev_not_memRealFracSobolev zero_lt_one (by norm_num)

/-- Concrete separation witness on `UnitAddTorus (Fin 1)`: `H^1 \ H^2 ≠ ∅`. -/
theorem exists_one_not_two_finOne :
    ∃ u : RealFracSobolev (Fin 1) 1, ¬ MemRealFracSobolev 2 u.val :=
  exists_memRealFracSobolev_not_memRealFracSobolev zero_lt_two one_lt_two

end RealFracSobolev

end Witnesses

end UnitAddTorus
