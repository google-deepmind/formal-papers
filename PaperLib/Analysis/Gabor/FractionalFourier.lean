module

public import PaperLib.Analysis.Gabor.Symmetry
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Fourier.HilbertBasis

import PaperLib.Analysis.InnerProductSpace.BesselCharacterization

/-!
# Fractional Fourier Transform, STFT Rotation, and Fractional Shift-Invariant Subspaces

This module develops the unitary fractional Fourier transform `Gabor.fractionalFourier θ` on
$L^2(\mathbb{R}, \mathbb{C})$ via spectral multipliers in the Fourier-adapted Hermite basis
`TauCeti.twoPiHermiteHilbertBasis ℂ`, Almeida's short-time Fourier transform rotation theorem via
Bargmann–Fock rotations, and fractional shift-invariant subspaces $V_s^\theta(u)$:

1. **Fractional Fourier transform (`Gabor.fractionalFourier`)**: one-parameter unitary group
   `fractionalFourier_zero`, `fractionalFourier_add`, `fractionalFourier_symm`, special angles
   (`fractionalFourier_pi_div_two`, `fractionalFourier_neg_pi_div_two`, `fractionalFourier_pi`),
   spatial-reflection commutation (`fractionalFourier_reflectLp`), conjugation reversal
   (`star_fractionalFourier`), and global phase invariance (`lpPhaseEquiv_fractionalFourier_iff`).
2. **Bargmann rotation and STFT rotation theorem**: planar rotation `rotPlane` / `rotPlaneEquiv`,
   Bargmann–Fock rotation `fockRotation`, exact Hermite–monomial intertwining
   (`bargmannTransformPi_twoPiHermiteFunctionLp`, `bargmannTransformPi_fractionalFourier`),
   time-frequency / Weyl intertwining (`bargmannTransformPi_timeFreqShiftLp`,
   `fockRotation_weylTranslation`), time-frequency shift rotation
   (`fractionalFourier_timeFreqShiftLp_rot`), and Almeida's STFT rotation formulas (`stft_rot`,
   `norm_stft_rot`).
3. **Fractional Fourier shifts and shift-invariant subspaces**: `fractionalFourierShift`, special
   orders (`θ = 0` recovering `translateLp`, `θ = π / 2` recovering `modulateLp`), shift group
   laws, linear independence (`linearIndependent_fractionalFourierShift`,
   `linearIndependent_fractionalFourierShift_scaled`), closed subspaces `shiftInvariantSubspaceLp`
   and `fractionalShiftInvariantSubspace`, and Banach–Steinhaus Bessel unconditional synthesis
   (`hasSum_fractionalFourierShift_of_isBesselFamily`,
   `hasSum_fractionalFourierShift_of_forall_summable_inner`).
4. **Non-vacuity and separation witnesses**: Hermite eigenrelations
   (`fractionalFourier_gaussianWindowLp`, `fractionalFourier_hermiteWindowOneLp`) and strict
   operator separation (`fractionalFourierShift_one_pi_div_two_ne_translateLp`).

## Main declarations

- Fractional Fourier (`Gabor`): `fractionalFourier`, `fractionalFourier_def`,
  `repr_fractionalFourier`, `fractionalFourier_twoPiHermiteFunctionLp`,
  `hasSum_fractionalFourier`, `fractionalFourier_zero`, `fractionalFourier_zero_apply`,
  `fractionalFourier_add`, `fractionalFourier_symm`, `fractionalFourier_pi_div_two`,
  `fractionalFourier_neg_pi_div_two`, `fractionalFourier_pi`, `fractionalFourier_reflectLp`,
  `star_fractionalFourier`, `lpPhaseEquiv_fractionalFourier_iff`.
- Rotations & STFT (`Gabor`): `rotPlane`, `rotPlane_def`, `rotPlane_apply`, `rotPlane_zero`,
  `rotPlane_add`, `rotPlane_symm`, `rotPlane_pi_div_two`, `rotPlane_pi`, `rotPlaneEquiv`,
  `rotPlaneEquiv_def`, `rotPlaneEquiv_apply`, `rotPlaneEquiv_symm_apply`, `rotPlaneEquiv_symm`,
  `fockRotation`, `fockRotation_def`, `fockRotation_apply`, `fockRotation_zero`,
  `fockRotation_add`, `fockRotation_symm`, `bargmannTransformPi_twoPiHermiteFunctionLp`,
  `bargmannTransformPi_fractionalFourier`, `bargmannTransformPi_timeFreqShiftLp`,
  `fockRotation_weylTranslation`, `fractionalFourier_timeFreqShiftLp_rot`, `stft_rot`,
  `norm_stft_rot`.
- Fractional shifts & subspaces (`Gabor`): `fractionalFourierShift`,
  `fractionalFourierShift_def`, `fractionalFourierShift_apply`,
  `fractionalFourierShift_zero_order`, `fractionalFourierShift_pi_div_two`,
  `fractionalFourierShift_zero_shift`, `fractionalFourierShift_add_shift`,
  `fractionalFourierShift_symm`, `linearIndependent_fractionalFourierShift`,
  `linearIndependent_fractionalFourierShift_scaled`, `shiftInvariantSubspaceLp`,
  `shiftInvariantSubspaceLp_def`, `fractionalShiftInvariantSubspace`,
  `fractionalShiftInvariantSubspace_def`, `fractionalShiftInvariantSubspace_zero_order`,
  `fractionalFourierShift_mem_fractionalShiftInvariantSubspace`,
  `translateLp_mem_shiftInvariantSubspaceLp`, `hasSum_fractionalFourierShift_of_isBesselFamily`,
  `hasSum_fractionalFourierShift_of_forall_summable_inner`.
- Witnesses (`Gabor`): `fractionalFourier_gaussianWindowLp`, `fractionalFourier_hermiteWindowOneLp`,
  `fractionalFourierShift_one_pi_div_two_gaussianWindowLp_ne`,
  `fractionalFourierShift_one_pi_div_two_ne_translateLp`.

## References

* Philipp Grohs, Lukas Liehr, *On foundational discretization barriers in STFT phase retrieval*,
  arXiv:2111.02227 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate Complex

namespace Gabor

/-! ### 1. The Fractional Fourier Transform on `L²(ℝ, ℂ)` -/

private lemma norm_exp_neg_I_mul_nat (θ : ℝ) (n : ℕ) :
    ‖Complex.exp (-Complex.I * (θ : ℂ) * (n : ℂ))‖ = 1 := by
  rw [show -Complex.I * (θ : ℂ) * (n : ℂ) = ((-(θ * (n : ℝ)) : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private def lpPhaseMul (u : ℕ → ℂ) (hu : ∀ n, ‖u n‖ = 1) :
    lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun c := ⟨fun n ↦ u n * c n, (lp.memℓp c).mono' fun n ↦ by rw [norm_mul, hu n, one_mul]⟩
  invFun c := ⟨fun n ↦ (u n)⁻¹ * c n, (lp.memℓp c).mono' fun n ↦ by
    rw [norm_mul, norm_inv, hu n, inv_one, one_mul]⟩
  map_add' c₁ c₂ := lp.ext (funext fun n ↦ mul_add (u n) (c₁ n) (c₂ n))
  map_smul' a c := lp.ext (funext fun n ↦ mul_left_comm (u n) a (c n))
  left_inv c := lp.ext (funext fun n ↦ by
    have hu0 : u n ≠ 0 := by rw [← norm_ne_zero_iff, hu n]; exact one_ne_zero
    simp [inv_mul_cancel_left₀ hu0])
  right_inv c := lp.ext (funext fun n ↦ by
    have hu0 : u n ≠ 0 := by rw [← norm_ne_zero_iff, hu n]; exact one_ne_zero
    simp [mul_inv_cancel_left₀ hu0])
  norm_map' c := by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    refine Real.rpow_left_injOn h2.ne' (norm_nonneg _) (norm_nonneg _) ?_
    dsimp only; rw [lp.norm_rpow_eq_tsum h2, lp.norm_rpow_eq_tsum h2]
    refine tsum_congr fun n ↦ ?_
    change ‖u n * c n‖ ^ (2 : ℝ≥0∞).toReal = ‖c n‖ ^ (2 : ℝ≥0∞).toReal
    rw [norm_mul, hu n, one_mul]

/-- The unitary fractional Fourier transform `F_θ : L²(ℝ, ℂ) ≃ₗᵢ[ℂ] L²(ℝ, ℂ)` of order `θ : ℝ`,
acting on `TauCeti.twoPiHermiteHilbertBasis ℂ` coefficients by the coordinatewise unimodular
multiplier `n ↦ Complex.exp (-Complex.I * (θ : ℂ) * (n : ℂ))`. -/
def fractionalFourier (θ : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (TauCeti.twoPiHermiteHilbertBasis ℂ).repr.trans
    ((lpPhaseMul (fun n : ℕ ↦ Complex.exp (-Complex.I * (θ : ℂ) * (n : ℂ)))
      (norm_exp_neg_I_mul_nat θ)).trans
      (TauCeti.twoPiHermiteHilbertBasis ℂ).repr.symm)

/-- Coefficient formula for `fractionalFourier` in the Fourier-adapted Hermite Hilbert basis. -/
theorem repr_fractionalFourier (θ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) (n : ℕ) :
    (TauCeti.twoPiHermiteHilbertBasis ℂ).repr (fractionalFourier θ f) n =
      Complex.exp (-Complex.I * (θ : ℂ) * (n : ℂ)) *
        (TauCeti.twoPiHermiteHilbertBasis ℂ).repr f n := by
  simp only [fractionalFourier, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- Unconditionally norm-convergent spectral expansion of `fractionalFourier θ f` in the
Fourier-adapted Hermite basis. -/
theorem hasSum_fractionalFourier (θ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun n : ℕ ↦
        (Complex.exp (-Complex.I * (θ : ℂ) * (n : ℂ)) *
          (TauCeti.twoPiHermiteHilbertBasis ℂ).repr f n) •
            TauCeti.twoPiHermiteFunctionLp ℂ n)
      (fractionalFourier θ f) := by
  have hrep := (TauCeti.twoPiHermiteHilbertBasis ℂ).hasSum_repr (fractionalFourier θ f)
  simpa only [TauCeti.coe_twoPiHermiteHilbertBasis, repr_fractionalFourier] using hrep

/-- Definitional spectral series characterization of `Gabor.fractionalFourier`. -/
theorem fractionalFourier_def (θ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    fractionalFourier θ f =
      ∑' n : ℕ,
        (Complex.exp (-Complex.I * (θ : ℂ) * (n : ℂ)) *
          (TauCeti.twoPiHermiteHilbertBasis ℂ).repr f n) •
            TauCeti.twoPiHermiteFunctionLp ℂ n :=
  (hasSum_fractionalFourier θ f).tsum_eq.symm

/-- Eigenrelation of `fractionalFourier` on the Fourier-adapted Hermite functions:
`F_θ Φ_n = exp (-I * θ * n) • Φ_n`. -/
@[simp, grind =]
theorem fractionalFourier_twoPiHermiteFunctionLp (θ : ℝ) (n : ℕ) :
    fractionalFourier θ (TauCeti.twoPiHermiteFunctionLp ℂ n) =
      Complex.exp (-Complex.I * (θ : ℂ) * (n : ℂ)) • TauCeti.twoPiHermiteFunctionLp ℂ n := by
  refine (TauCeti.twoPiHermiteHilbertBasis ℂ).repr.injective (lp.ext (funext fun m ↦ ?_))
  rw [repr_fractionalFourier, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    ← TauCeti.coe_twoPiHermiteHilbertBasis, HilbertBasis.repr_self]
  by_cases hmn : m = n
  · subst hmn; simp
  · simp [lp.single_apply, Pi.single_eq_of_ne hmn]

/-- At order `θ = 0`, `fractionalFourier 0` is the identity equivalence on `L²(ℝ, ℂ)`. -/
@[simp, grind =]
theorem fractionalFourier_zero :
    fractionalFourier 0 = LinearIsometryEquiv.refl ℂ (Lp ℂ 2 (volume : Measure ℝ)) := by
  refine LinearIsometryEquiv.ext fun f ↦
    (TauCeti.twoPiHermiteHilbertBasis ℂ).repr.injective (lp.ext (funext fun n ↦ ?_))
  simp [repr_fractionalFourier]

/-- Applying `fractionalFourier 0` fixes every `f ∈ L²(ℝ, ℂ)`. -/
theorem fractionalFourier_zero_apply (f : Lp ℂ 2 (volume : Measure ℝ)) :
    fractionalFourier 0 f = f := by rw [fractionalFourier_zero]; rfl

/-- Additive one-parameter group law `F_{θ + ξ} f = F_θ (F_ξ f)`. -/
theorem fractionalFourier_add (θ ξ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    fractionalFourier (θ + ξ) f = fractionalFourier θ (fractionalFourier ξ f) := by
  refine (TauCeti.twoPiHermiteHilbertBasis ℂ).repr.injective (lp.ext (funext fun n ↦ ?_))
  simp only [repr_fractionalFourier, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Inverse law `(fractionalFourier θ).symm = fractionalFourier (-θ)`. -/
@[simp, grind =]
theorem fractionalFourier_symm (θ : ℝ) : (fractionalFourier θ).symm = fractionalFourier (-θ) :=
  LinearIsometryEquiv.ext fun f ↦ (fractionalFourier θ).injective (by
    rw [LinearIsometryEquiv.apply_symm_apply, ← fractionalFourier_add, add_neg_cancel,
      fractionalFourier_zero_apply])

/-- At order `θ = π / 2`, `fractionalFourier (π / 2)` coincides with the `L²` Fourier transform. -/
theorem fractionalFourier_pi_div_two :
    fractionalFourier (Real.pi / 2) = Lp.fourierTransformₗᵢ ℝ ℂ := by
  refine LinearIsometryEquiv.ext fun f ↦
    (TauCeti.twoPiHermiteHilbertBasis ℂ).repr.injective (lp.ext (funext fun n ↦ ?_))
  rw [repr_fractionalFourier, show Lp.fourierTransformₗᵢ ℝ ℂ f = 𝓕 f from rfl,
    TauCeti.repr_fourier_twoPiHermiteHilbertBasis]
  congr 1
  rw [show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (n : ℂ) =
      (n : ℂ) * (-((Real.pi / 2 : ℂ) * Complex.I)) by push_cast; ring,
    Complex.exp_natCast_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

/-- At order `θ = -(π / 2)`, `fractionalFourier (-(π / 2))` coincides with the inverse `L²`
Fourier transform. -/
theorem fractionalFourier_neg_pi_div_two :
    fractionalFourier (-(Real.pi / 2)) = (Lp.fourierTransformₗᵢ ℝ ℂ).symm := by
  rw [← fractionalFourier_symm, fractionalFourier_pi_div_two]

private lemma twoPiHermiteFunction_neg (n : ℕ) (x : ℝ) :
    TauCeti.twoPiHermiteFunction n (-x) = (-1) ^ n * TauCeti.twoPiHermiteFunction n x := by
  rw [TauCeti.twoPiHermiteFunction_def, TauCeti.twoPiHermiteFunction_def, mul_neg,
    TauCeti.hermiteFunction_neg]; ring

private lemma reflectLp_twoPiHermiteFunctionLp (n : ℕ) :
    reflectLp (TauCeti.twoPiHermiteFunctionLp ℂ n) =
      (-1 : ℂ) ^ n • TauCeti.twoPiHermiteFunctionLp ℂ n := by
  apply Lp.ext
  have hqmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  filter_upwards [coeFn_reflectLp (TauCeti.twoPiHermiteFunctionLp ℂ n),
    hqmp.ae_eq_comp (TauCeti.coeFn_twoPiHermiteFunctionLp (𝕜 := ℂ) n),
    Lp.coeFn_smul ((-1 : ℂ) ^ n) (TauCeti.twoPiHermiteFunctionLp ℂ n),
    TauCeti.coeFn_twoPiHermiteFunctionLp (𝕜 := ℂ) n] with x h1 h2 h3 h4
  simp only [Function.comp_apply, reflectFun_apply, Pi.smul_apply, smul_eq_mul,
    RCLike.algebraMap_eq_ofReal] at h1 h2 h3 h4
  rw [h1, h2, h3, h4, twoPiHermiteFunction_neg]; push_cast; ring

/-- At order `θ = π`, `fractionalFourier π` coincides with spatial reflection `reflectLp`. -/
theorem fractionalFourier_pi : fractionalFourier Real.pi = reflectLp := by
  refine LinearIsometryEquiv.ext fun f ↦
    (TauCeti.twoPiHermiteHilbertBasis ℂ).repr.injective ?_
  ext n
  have hinner : ⟪TauCeti.twoPiHermiteFunctionLp ℂ n, reflectLp f⟫_ℂ =
      ⟪reflectLp (TauCeti.twoPiHermiteFunctionLp ℂ n), f⟫_ℂ := by
    have h := reflectLp.inner_map_map (reflectLp (TauCeti.twoPiHermiteFunctionLp ℂ n)) f
    rwa [reflectLp_reflectLp] at h
  rw [repr_fractionalFourier, HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    TauCeti.coe_twoPiHermiteHilbertBasis, hinner, reflectLp_twoPiHermiteFunctionLp,
    inner_smul_left, ← TauCeti.coe_twoPiHermiteHilbertBasis, ← HilbertBasis.repr_apply_apply]
  have hexp : Complex.exp (-Complex.I * (Real.pi : ℂ) * (n : ℂ)) = (-1 : ℂ) ^ n := by
    rw [show -Complex.I * (Real.pi : ℂ) * (n : ℂ) = (n : ℂ) * (-(Real.pi * Complex.I)) by ring,
      Complex.exp_natCast_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hconj : starRingEnd ℂ ((-1 : ℂ) ^ n) = (-1 : ℂ) ^ n := by
    simp only [map_pow, map_neg, map_one]
  rw [hexp, hconj]

/-- Spatial reflection commutes with the fractional Fourier transform:
`F_θ (R f) = R (F_θ f)`. -/
theorem fractionalFourier_reflectLp (θ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    fractionalFourier θ (reflectLp f) = reflectLp (fractionalFourier θ f) := by
  rw [← fractionalFourier_pi, ← fractionalFourier_add, ← fractionalFourier_add, add_comm]

private lemma repr_star_twoPiHermiteHilbertBasis (f : Lp ℂ 2 (volume : Measure ℝ)) (n : ℕ) :
    (TauCeti.twoPiHermiteHilbertBasis ℂ).repr (star f) n =
      star ((TauCeti.twoPiHermiteHilbertBasis ℂ).repr f n) := by
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    TauCeti.coe_twoPiHermiteHilbertBasis, L2.inner_def, L2.inner_def,
    Complex.star_def, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star f, TauCeti.coeFn_twoPiHermiteFunctionLp (𝕜 := ℂ) n]
    with x hstar hfn
  rw [hstar, Pi.star_apply, hfn, RCLike.algebraMap_eq_ofReal, RCLike.inner_apply,
    RCLike.inner_apply, starRingEnd_apply, Complex.star_def, map_mul]
  simp [Complex.conj_ofReal, mul_comm]

/-- Complex conjugation reverses the order of the fractional Fourier transform:
`star (F_θ f) = F_{-θ} (star f)`. -/
theorem star_fractionalFourier (θ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    star (fractionalFourier θ f) = fractionalFourier (-θ) (star f) := by
  refine (TauCeti.twoPiHermiteHilbertBasis ℂ).repr.injective ?_
  ext n
  rw [repr_star_twoPiHermiteHilbertBasis, repr_fractionalFourier, repr_fractionalFourier,
    repr_star_twoPiHermiteHilbertBasis, star_mul,
    mul_comm (star ((TauCeti.twoPiHermiteHilbertBasis ℂ).repr f n))]
  congr 1
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.conj_natCast]
  push_cast
  ring

/-- The fractional Fourier transform preserves and reflects global phase equivalence
`LpPhaseEquiv`. -/
theorem lpPhaseEquiv_fractionalFourier_iff (θ : ℝ) (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    LpPhaseEquiv (fractionalFourier θ f) (fractionalFourier θ g) ↔ LpPhaseEquiv f g := by
  rw [lpPhaseEquiv_iff, lpPhaseEquiv_iff]
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨φ, (fractionalFourier θ).injective (by simpa only [map_smul] using hφ)⟩
  · rintro ⟨φ, rfl⟩
    exact ⟨φ, map_smul (fractionalFourier θ) _ g⟩

/-! ### 2. Bargmann Rotation and Almeida's STFT Rotation Theorem -/

/-- Counterclockwise Euclidean rotation of `ℝ × ℝ` by angle `θ : ℝ`. -/
def rotPlane (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * Real.cos θ - p.2 * Real.sin θ, p.1 * Real.sin θ + p.2 * Real.cos θ)

/-- Definitional unfolding of `Gabor.rotPlane`. -/
theorem rotPlane_def (θ : ℝ) (p : ℝ × ℝ) :
    rotPlane θ p =
      (p.1 * Real.cos θ - p.2 * Real.sin θ, p.1 * Real.sin θ + p.2 * Real.cos θ) := by rfl

/-- Pointwise evaluation of `Gabor.rotPlane`. -/
@[simp, grind =]
theorem rotPlane_apply (θ : ℝ) (p : ℝ × ℝ) :
    rotPlane θ p =
      (p.1 * Real.cos θ - p.2 * Real.sin θ, p.1 * Real.sin θ + p.2 * Real.cos θ) := by rfl

/-- Planar rotation by `0` is the identity on `ℝ × ℝ`. -/
theorem rotPlane_zero (p : ℝ × ℝ) : rotPlane 0 p = p := by ext <;> simp

/-- Additive group law for planar rotations: `rotPlane (θ + ξ) p = rotPlane θ (rotPlane ξ p)`. -/
theorem rotPlane_add (θ ξ : ℝ) (p : ℝ × ℝ) :
    rotPlane (θ + ξ) p = rotPlane θ (rotPlane ξ p) := by
  ext <;> simp only [rotPlane_apply, Real.cos_add, Real.sin_add] <;> ring

/-- Inverse rotation law `rotPlane (-θ) (rotPlane θ p) = p`. -/
theorem rotPlane_symm (θ : ℝ) (p : ℝ × ℝ) : rotPlane (-θ) (rotPlane θ p) = p := by
  rw [← rotPlane_add, neg_add_cancel, rotPlane_zero]

/-- Quarter-turn planar rotation: `rotPlane (π / 2) (x, ω) = (-ω, x)`. -/
theorem rotPlane_pi_div_two (p : ℝ × ℝ) : rotPlane (Real.pi / 2) p = (-p.2, p.1) := by ext <;> simp

/-- Half-turn planar rotation: `rotPlane π (x, ω) = (-x, -ω)`. -/
theorem rotPlane_pi (p : ℝ × ℝ) : rotPlane Real.pi p = (-p.1, -p.2) := by ext <;> simp

/-- Counterclockwise rotation of `ℝ × ℝ` by angle `θ` packaged as an `Equiv`. -/
def rotPlaneEquiv (θ : ℝ) : ℝ × ℝ ≃ ℝ × ℝ where
  toFun := rotPlane θ
  invFun := rotPlane (-θ)
  left_inv := rotPlane_symm θ
  right_inv p := by simpa only [neg_neg] using rotPlane_symm (-θ) p

/-- Definitional unfolding of `Gabor.rotPlaneEquiv`. -/
theorem rotPlaneEquiv_def (θ : ℝ) : (rotPlaneEquiv θ : ℝ × ℝ → ℝ × ℝ) = rotPlane θ := by rfl

/-- Pointwise evaluation of `Gabor.rotPlaneEquiv`. -/
@[simp, grind =]
theorem rotPlaneEquiv_apply (θ : ℝ) (p : ℝ × ℝ) : rotPlaneEquiv θ p = rotPlane θ p := by rfl

/-- Pointwise inverse evaluation of `Gabor.rotPlaneEquiv`. -/
theorem rotPlaneEquiv_symm_apply (θ : ℝ) (p : ℝ × ℝ) :
    (rotPlaneEquiv θ).symm p = rotPlane (-θ) p := by rfl

/-- Inversion law `(rotPlaneEquiv θ).symm = rotPlaneEquiv (-θ)`. -/
@[simp]
theorem rotPlaneEquiv_symm (θ : ℝ) : (rotPlaneEquiv θ).symm = rotPlaneEquiv (-θ) := by
  ext p <;> rfl

private lemma one_eq_div_norm_exp_sq (α θ : ℝ) :
    α / ‖Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 = α := by
  rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_pow, div_one]

private def fockCast {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)] (h : α = β) :
    Complex.BargmannFockSpace α ≃ₗᵢ[ℂ] Complex.BargmannFockSpace β where
  toFun f := Complex.BargmannFockSpace.ofEntire f.differentiable (h ▸ f.memLp)
  invFun g := Complex.BargmannFockSpace.ofEntire g.differentiable (h.symm ▸ g.memLp)
  map_add' f₁ f₂ := by subst h; ext z; simp
  map_smul' c f := by subst h; ext z; simp
  left_inv f := by subst h; ext z; simp
  right_inv g := by subst h; ext z; simp
  norm_map' f := by
    subst h
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp [Complex.BargmannFockSpace.norm_sq_eq_integral]

private lemma fockCast_apply {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)] (h : α = β)
    (f : Complex.BargmannFockSpace α) (z : ℂ) : fockCast h f z = f z :=
  Complex.BargmannFockSpace.ofEntire_apply f.differentiable (h ▸ f.memLp) z

/-- Unitary planar rotation `fockRotation α θ : BargmannFockSpace α ≃ₗᵢ[ℂ] BargmannFockSpace α`
acting by `F ↦ (fun z ↦ F (exp (-I * θ) * z))`. -/
def fockRotation (α θ : ℝ) [Fact (0 < α)] :
    Complex.BargmannFockSpace α ≃ₗᵢ[ℂ] Complex.BargmannFockSpace α :=
  have : NeZero (Complex.exp (Complex.I * (θ : ℂ))) := ⟨Complex.exp_ne_zero _⟩
  (Complex.fockDilation α (Complex.exp (Complex.I * (θ : ℂ)))).trans
    (fockCast (one_eq_div_norm_exp_sq α θ))

/-- Function-level characterization of `Gabor.fockRotation`. -/
theorem fockRotation_def (α θ : ℝ) [Fact (0 < α)] (F : Complex.BargmannFockSpace α) :
    (fockRotation α θ F : ℂ → ℂ) = fun z ↦ F (Complex.exp (-Complex.I * (θ : ℂ)) * z) := by
  funext z
  have : NeZero (Complex.exp (Complex.I * (θ : ℂ))) := ⟨Complex.exp_ne_zero _⟩
  rw [fockRotation, LinearIsometryEquiv.trans_apply, fockCast_apply,
    Complex.fockDilation_apply, div_eq_mul_inv, ← Complex.exp_neg, neg_mul, mul_comm z]

/-- Pointwise evaluation of `Gabor.fockRotation`:
`(fockRotation α θ F) z = F (exp (-I * θ) * z)`. -/
@[simp, grind =]
theorem fockRotation_apply (α θ : ℝ) [Fact (0 < α)] (F : Complex.BargmannFockSpace α) (z : ℂ) :
    fockRotation α θ F z = F (Complex.exp (-Complex.I * (θ : ℂ)) * z) :=
  congrFun (fockRotation_def α θ F) z

/-- Fock rotation by `0` is the identity equivalence on `BargmannFockSpace α`. -/
theorem fockRotation_zero (α : ℝ) [Fact (0 < α)] :
    fockRotation α 0 = LinearIsometryEquiv.refl ℂ (Complex.BargmannFockSpace α) := by
  ext F z; simp

/-- Additive group law for Fock rotations:
`fockRotation α (θ + ξ) F = fockRotation α θ (fockRotation α ξ F)`. -/
theorem fockRotation_add (α θ ξ : ℝ) [Fact (0 < α)] (F : Complex.BargmannFockSpace α) :
    fockRotation α (θ + ξ) F = fockRotation α θ (fockRotation α ξ F) := by
  ext z
  simp only [fockRotation_apply, ← mul_assoc, ← Complex.exp_add]
  congr 3; push_cast; ring

/-- Inverse law `(fockRotation α θ).symm = fockRotation α (-θ)`. -/
theorem fockRotation_symm (α θ : ℝ) [Fact (0 < α)] :
    (fockRotation α θ).symm = fockRotation α (-θ) :=
  LinearIsometryEquiv.ext fun F ↦ (fockRotation α θ).injective (by
    rw [LinearIsometryEquiv.apply_symm_apply, ← fockRotation_add, add_neg_cancel, fockRotation_zero]
    rfl)

private lemma dilateLp_sqrt_pi_twoPiHermiteFunctionLp (n : ℕ) :
    dilateLp (Real.sqrt Real.pi) (Real.sqrt_pos.mpr Real.pi_pos)
        (TauCeti.twoPiHermiteFunctionLp ℂ n) =
      Complex.scaledHermiteHilbertBasis n := by
  have hs_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hss_ne : Real.sqrt (Real.sqrt Real.pi) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
  apply Lp.ext
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hs_pos.ne')
  filter_upwards [coeFn_dilateLp hs_pos (TauCeti.twoPiHermiteFunctionLp ℂ n),
    hqmp.ae_eq_comp (TauCeti.coeFn_twoPiHermiteFunctionLp (𝕜 := ℂ) n),
    Complex.coeFn_scaledHermiteHilbertBasis n] with x h1 h1' h2
  simp only [Function.comp_apply, smul_eq_mul, inv_mul_eq_div] at h1'
  rw [h1, dilateFun_apply, h1', h2, Complex.scaledHermiteFunction_def,
    Complex.coe_algebraMap, TauCeti.twoPiHermiteFunction_def]
  have hscale : Real.sqrt (2 * Real.pi) * (x / Real.sqrt Real.pi) = Real.sqrt 2 * x := by
    rw [Real.sqrt_mul zero_le_two]
    field_simp [hs_pos.ne']
  have houter : (Real.sqrt (Real.sqrt Real.pi))⁻¹ * Real.sqrt (Real.sqrt (2 * Real.pi)) =
      Real.sqrt (Real.sqrt 2) := by
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul (Real.sqrt_nonneg 2)]
    field_simp [hss_ne]
  rw [hscale, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1
  rw [← mul_assoc, houter]

private lemma bargmannTransformPi_eq_bargmannTransform_dilate
    (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    bargmannTransformPi f z =
      Complex.bargmannTransform
        (dilateLp (Real.sqrt Real.pi) (Real.sqrt_pos.mpr Real.pi_pos) f)
        ((Real.sqrt Real.pi : ℂ) * z) := by
  have hs_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hs_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hss_ne : Real.sqrt (Real.sqrt Real.pi) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
  have hsq_pi : (Real.sqrt Real.pi : ℂ) ^ 2 = (Real.pi : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  rw [bargmannTransformPi_apply, Complex.bargmannTransform_apply]
  have hdil :
      ∫ x : ℝ, (dilateLp (Real.sqrt Real.pi) hs_pos f : ℝ → ℂ) x *
          Complex.bargmannKernel ((Real.sqrt Real.pi : ℂ) * z) x =
        ∫ x : ℝ, ((Real.sqrt (Real.sqrt Real.pi))⁻¹ : ℂ) * (f : ℝ → ℂ) (x / Real.sqrt Real.pi) *
          Complex.bargmannKernel ((Real.sqrt Real.pi : ℂ) * z) x :=
    integral_congr_ae ((coeFn_dilateLp hs_pos f).mono fun x hx ↦ by
      dsimp only; rw [hx, dilateFun_apply])
  have hcov := Measure.integral_comp_mul_left
    (fun x : ℝ ↦ ((Real.sqrt (Real.sqrt Real.pi))⁻¹ : ℂ) *
      (f : ℝ → ℂ) (x / Real.sqrt Real.pi) *
      Complex.bargmannKernel ((Real.sqrt Real.pi : ℂ) * z) x) (Real.sqrt Real.pi)
  rw [abs_of_pos (inv_pos.mpr hs_pos), Complex.real_smul, Complex.ofReal_inv] at hcov
  have hmul := congrArg (fun w : ℂ ↦ (Real.sqrt Real.pi : ℂ) * w) hcov
  rw [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul] at hmul
  rw [hdil, ← hmul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [mul_div_cancel_left₀ t hs_pos.ne', Complex.bargmannKernel_apply]
  have hexp : 2 * ((Real.sqrt Real.pi * t : ℝ) : ℂ) * ((Real.sqrt Real.pi : ℂ) * z) -
      ((Real.sqrt Real.pi * t : ℝ) : ℂ) ^ 2 - ((Real.sqrt Real.pi : ℂ) * z) ^ 2 / 2 =
      2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 - (Real.pi / 2 : ℂ) * z ^ 2 := by
    push_cast
    linear_combination (2 * (t : ℂ) * z - (t : ℂ) ^ 2 - z ^ 2 / 2) * hsq_pi
  have hconst : (Real.sqrt Real.pi : ℂ) * ((Real.sqrt (Real.sqrt Real.pi))⁻¹ : ℂ) *
      (((2 / Real.pi) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) = (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    rw [Real.div_rpow zero_le_two Real.pi_pos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul Real.pi_pos.le, ← Real.rpow_neg Real.pi_pos.le,
      div_eq_mul_inv ((2 : ℝ) ^ ((1 : ℝ) / 4)), ← Real.rpow_neg Real.pi_pos.le]
    calc Real.pi ^ ((1 : ℝ) / 2) * Real.pi ^ (-((1 : ℝ) / 2 * ((1 : ℝ) / 2))) *
          ((2 : ℝ) ^ ((1 : ℝ) / 4) * Real.pi ^ (-((1 : ℝ) / 4)))
        = (2 : ℝ) ^ ((1 : ℝ) / 4) *
            (Real.pi ^ ((1 : ℝ) / 2) * Real.pi ^ (-((1 : ℝ) / 4)) *
              Real.pi ^ (-((1 : ℝ) / 4))) := by norm_num; ring
      _ = (2 : ℝ) ^ ((1 : ℝ) / 4) *
            Real.pi ^ (((1 : ℝ) / 2) + -((1 : ℝ) / 4) + -((1 : ℝ) / 4)) := by
          rw [← Real.rpow_add Real.pi_pos, ← Real.rpow_add Real.pi_pos]
      _ = (2 : ℝ) ^ ((1 : ℝ) / 4) := by norm_num
  rw [hexp]
  calc (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ((f : ℝ → ℂ) t *
        Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
          (Real.pi / 2 : ℂ) * z ^ 2))
      = ((Real.sqrt Real.pi : ℂ) * ((Real.sqrt (Real.sqrt Real.pi))⁻¹ : ℂ) *
          (((2 / Real.pi) ^ ((1 : ℝ) / 4) : ℝ) : ℂ)) * ((f : ℝ → ℂ) t *
          Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
            (Real.pi / 2 : ℂ) * z ^ 2)) := by rw [hconst]
    _ = _ := by ring

private lemma sqrt_pow_real {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.sqrt x ^ n = Real.sqrt (x ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, ih, Real.sqrt_mul (pow_nonneg hx n)]

/-- The `π`-scaled Bargmann transform maps the `n`-th Fourier-adapted Hermite function to the
`n`-th normalized Fock monomial `Complex.fockMonomial Real.pi n`. -/
theorem bargmannTransformPi_twoPiHermiteFunctionLp (n : ℕ) :
    bargmannTransformPi (TauCeti.twoPiHermiteFunctionLp ℂ n) = Complex.fockMonomial Real.pi n := by
  ext z
  rw [bargmannTransformPi_eq_bargmannTransform_dilate, dilateLp_sqrt_pi_twoPiHermiteFunctionLp,
    Complex.bargmannTransform_scaledHermiteHilbertBasis_eq_fockMonomial,
    Complex.fockMonomial_apply, Complex.fockMonomial_apply, mul_pow,
    ← Complex.ofReal_pow (Real.sqrt Real.pi) n, sqrt_pow_real Real.pi_pos.le,
    ← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
  congr 3
  rw [one_pow, one_div, inv_mul_eq_div]

/-- Bargmann intertwining of the fractional Fourier transform with Bargmann–Fock rotation:
`B_π (F_θ f) = fockRotation π θ (B_π f)`. -/
theorem bargmannTransformPi_fractionalFourier (θ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    bargmannTransformPi (fractionalFourier θ f) =
      fockRotation Real.pi θ (bargmannTransformPi f) := by
  let L₁ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Complex.BargmannFockSpace Real.pi :=
    bargmannTransformPi.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (fractionalFourier θ).toContinuousLinearEquiv.toContinuousLinearMap
  let L₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Complex.BargmannFockSpace Real.pi :=
    (fockRotation Real.pi θ).toContinuousLinearEquiv.toContinuousLinearMap.comp
      bargmannTransformPi.toContinuousLinearEquiv.toContinuousLinearMap
  have hrep := (TauCeti.twoPiHermiteHilbertBasis ℂ).hasSum_repr f
  have h1 := L₁.hasSum hrep
  have h2 := L₂.hasSum hrep
  have hbasis : ∀ n : ℕ, L₁ (TauCeti.twoPiHermiteHilbertBasis ℂ n) =
      L₂ (TauCeti.twoPiHermiteHilbertBasis ℂ n) := fun n ↦ by
    simp only [L₁, L₂, ContinuousLinearMap.comp_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, TauCeti.coe_twoPiHermiteHilbertBasis,
      fractionalFourier_twoPiHermiteFunctionLp, map_smul,
      bargmannTransformPi_twoPiHermiteFunctionLp]
    ext z
    simp only [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, fockRotation_apply,
      Complex.fockMonomial_apply, mul_pow, ← Complex.exp_natCast_mul]
    have hexp : (n : ℂ) * (-Complex.I * (θ : ℂ)) = -Complex.I * (θ : ℂ) * (n : ℂ) := by ring
    rw [hexp]
    ring
  exact show L₁ f = L₂ f from h1.unique (by simpa only [map_smul, hbasis] using h2)

/-- Bargmann intertwining of `timeFreqShiftLp x ω` with Weyl translation on
`BargmannFockSpace Real.pi`:
`B_π (M_ω T_x f) = exp (π * I * x * ω) • weylTranslation π (x - I * ω) (B_π f)`. -/
theorem bargmannTransformPi_timeFreqShiftLp (x ω : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    bargmannTransformPi (timeFreqShiftLp x ω f) =
      Complex.exp (Real.pi * Complex.I * x * ω) •
        Complex.weylTranslation Real.pi ((x : ℂ) - Complex.I * (ω : ℂ))
          (bargmannTransformPi f) := by
  ext z
  rw [bargmannTransformPi_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
    Complex.weylTranslation_apply, bargmannTransformPi_apply]
  have htf :
      ∫ t : ℝ, (timeFreqShiftLp x ω f : ℝ → ℂ) t *
          Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
            (Real.pi / 2 : ℂ) * z ^ 2) =
        ∫ t : ℝ, timeFreqShiftFun x ω (f : ℝ → ℂ) t *
          Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
            (Real.pi / 2 : ℂ) * z ^ 2) :=
    integral_congr_ae ((coeFn_timeFreqShiftLp x ω f).mono fun t ht ↦ by dsimp only; rw [ht])
  rw [htf, ← integral_add_right_eq_self _ x,
    ← integral_const_mul (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ),
    ← integral_const_mul (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ),
    ← integral_mul_const (Complex.exp ((Real.pi : ℂ) *
      starRingEnd ℂ ((x : ℂ) - Complex.I * (ω : ℂ)) * z -
        ((Real.pi / 2 * ‖(x : ℂ) - Complex.I * (ω : ℂ)‖ ^ 2 : ℝ) : ℂ))),
    ← integral_const_mul (Complex.exp (Real.pi * Complex.I * x * ω))]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [timeFreqShiftFun_apply, add_sub_cancel_right]
  have hnorm_sq : ‖(x : ℂ) - Complex.I * (ω : ℂ)‖ ^ 2 = x ^ 2 + ω ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  rw [hnorm_sq]
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * ((t + x : ℝ) : ℂ) +
        (2 * (Real.pi : ℂ) * ((t + x : ℝ) : ℂ) * z - (Real.pi : ℂ) * ((t + x : ℝ) : ℂ) ^ 2 -
          (Real.pi / 2 : ℂ) * z ^ 2) =
      (Real.pi : ℂ) * Complex.I * (x : ℂ) * (ω : ℂ) +
        ((2 * (Real.pi : ℂ) * (t : ℂ) * (z - ((x : ℂ) - Complex.I * (ω : ℂ))) -
          (Real.pi : ℂ) * (t : ℂ) ^ 2 -
          (Real.pi / 2 : ℂ) * (z - ((x : ℂ) - Complex.I * (ω : ℂ))) ^ 2) +
          ((Real.pi : ℂ) * starRingEnd ℂ ((x : ℂ) - Complex.I * (ω : ℂ)) * z -
            ((Real.pi / 2 * (x ^ 2 + ω ^ 2) : ℝ) : ℂ))) := by
    apply Complex.ext <;>
      · simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
          Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, sq]
        ring
  calc (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        (Complex.exp (2 * Real.pi * Complex.I * ω * ↑(t + x)) * (f : ℝ → ℂ) t *
          Complex.exp (2 * Real.pi * ↑(t + x) * z - Real.pi * ↑(t + x) ^ 2 -
            (Real.pi / 2 : ℂ) * z ^ 2))
      = (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (f : ℝ → ℂ) t *
          (Complex.exp (2 * Real.pi * Complex.I * ω * ↑(t + x)) *
            Complex.exp (2 * Real.pi * ↑(t + x) * z - Real.pi * ↑(t + x) ^ 2 -
              (Real.pi / 2 : ℂ) * z ^ 2)) := by ring
    _ = (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (f : ℝ → ℂ) t *
          (Complex.exp (Real.pi * Complex.I * x * ω) *
            (Complex.exp (2 * Real.pi * (t : ℂ) * (z - ((x : ℂ) - Complex.I * (ω : ℂ))) -
                Real.pi * (t : ℂ) ^ 2 -
                (Real.pi / 2 : ℂ) * (z - ((x : ℂ) - Complex.I * (ω : ℂ))) ^ 2) *
              Complex.exp (Real.pi * starRingEnd ℂ ((x : ℂ) - Complex.I * (ω : ℂ)) * z -
                ((Real.pi / 2 * (x ^ 2 + ω ^ 2) : ℝ) : ℂ)))) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, hexp]
    _ = _ := by ring

/-- Rotation equivariance of Weyl translations on `BargmannFockSpace α`:
`fockRotation α θ (W_{α, exp (-I * θ) * w} F) = W_{α, w} (fockRotation α θ F)`. -/
theorem fockRotation_weylTranslation (α θ : ℝ) [Fact (0 < α)] (w : ℂ)
    (F : Complex.BargmannFockSpace α) :
    fockRotation α θ (Complex.weylTranslation α (Complex.exp (-Complex.I * (θ : ℂ)) * w) F) =
      Complex.weylTranslation α w (fockRotation α θ F) := by
  ext z
  simp only [fockRotation_apply, Complex.weylTranslation_apply]
  have hnorm_e : ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hmul_c :
      starRingEnd ℂ (Complex.exp (-Complex.I * (θ : ℂ)) * w) *
          (Complex.exp (-Complex.I * (θ : ℂ)) * z) =
        starRingEnd ℂ w * z := by
    rw [map_mul, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (-Complex.I * (θ : ℂ)) = Complex.I * (θ : ℂ) := by
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
    rw [hconj]
    calc Complex.exp (Complex.I * (θ : ℂ)) * starRingEnd ℂ w *
          (Complex.exp (-Complex.I * (θ : ℂ)) * z)
        = (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ))) *
            (starRingEnd ℂ w * z) := by ring
      _ = starRingEnd ℂ w * z := by
          rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, one_mul]
  rw [← mul_sub, mul_assoc (α : ℂ), hmul_c, ← mul_assoc (α : ℂ), norm_mul, hnorm_e, one_mul]

private lemma rotPlane_complex_eq (θ x ω : ℝ) :
    ((rotPlane θ (x, ω)).1 : ℂ) - Complex.I * ((rotPlane θ (x, ω)).2 : ℂ) =
      Complex.exp (-Complex.I * (θ : ℂ)) * ((x : ℂ) - Complex.I * (ω : ℂ)) := by
  rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;>
    · simp only [rotPlane_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
      ring

/-- Intertwining of the fractional Fourier transform with rotated time-frequency shifts:
`F_θ (M_{ω'} T_{x'} g) = exp (π * I * (x' * ω' - x * ω)) • M_ω T_x (F_θ g)` where
`(x', ω') = rotPlane θ (x, ω)`. -/
theorem fractionalFourier_timeFreqShiftLp_rot (θ x ω : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    fractionalFourier θ (timeFreqShiftLp (rotPlane θ (x, ω)).1 (rotPlane θ (x, ω)).2 g) =
      Complex.exp (Real.pi * Complex.I *
          ((rotPlane θ (x, ω)).1 * (rotPlane θ (x, ω)).2 - x * ω)) •
        timeFreqShiftLp x ω (fractionalFourier θ g) := by
  apply bargmannTransformPi.injective
  rw [map_smul, bargmannTransformPi_fractionalFourier, bargmannTransformPi_timeFreqShiftLp,
    bargmannTransformPi_timeFreqShiftLp, map_smul, rotPlane_complex_eq,
    fockRotation_weylTranslation, ← bargmannTransformPi_fractionalFourier, smul_smul,
    ← Complex.exp_add]
  congr 2
  ring

/-- **Almeida's STFT rotation theorem**:
`V_g f (x cos θ - ω sin θ, x sin θ + ω cos θ) =
exp (-π i x' ω') exp (π i x ω) V_{F_θ g} (F_θ f) (x, ω)`. -/
theorem stft_rot (θ : ℝ) (g f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    stft g f (x * Real.cos θ - ω * Real.sin θ) (x * Real.sin θ + ω * Real.cos θ) =
      Complex.exp (-Real.pi * Complex.I *
          ((x * Real.cos θ - ω * Real.sin θ) * (x * Real.sin θ + ω * Real.cos θ))) *
        Complex.exp (Real.pi * Complex.I * x * ω) *
        stft (fractionalFourier θ g) (fractionalFourier θ f) x ω := by
  have hp1 : x * Real.cos θ - ω * Real.sin θ = (rotPlane θ (x, ω)).1 := rfl
  have hp2 : x * Real.sin θ + ω * Real.cos θ = (rotPlane θ (x, ω)).2 := rfl
  rw [hp1, hp2, stft_apply, stft_apply, ← (fractionalFourier θ).inner_map_map,
    fractionalFourier_timeFreqShiftLp_rot, inner_smul_left, starRingEnd_apply,
    Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, mul_assoc]
  congr 2
  simp only [rotPlane_apply, map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- Modulus invariance in Almeida's STFT rotation theorem:
`‖V_g f (x cos θ - ω sin θ, x sin θ + ω cos θ)‖ = ‖V_{F_θ g} (F_θ f) (x, ω)‖`. -/
theorem norm_stft_rot (θ : ℝ) (g f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    ‖stft g f (x * Real.cos θ - ω * Real.sin θ) (x * Real.sin θ + ω * Real.cos θ)‖ =
      ‖stft (fractionalFourier θ g) (fractionalFourier θ f) x ω‖ := by
  rw [stft_rot, norm_mul, norm_mul,
    show -Real.pi * Complex.I *
        ((x * Real.cos θ - ω * Real.sin θ) * (x * Real.sin θ + ω * Real.cos θ)) =
      ((-Real.pi * ((x * Real.cos θ - ω * Real.sin θ) * (x * Real.sin θ + ω * Real.cos θ)) : ℝ) :
        ℂ) * Complex.I by push_cast; ring,
    show Real.pi * Complex.I * x * ω = ((Real.pi * x * ω : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul, one_mul]

/-! ### 3. Fractional Fourier Shifts and Shift-Invariant Subspaces -/

/-- Unitary fractional Fourier shift `T_τ^θ = F_{-θ} ∘ T_τ ∘ F_θ` on `L²(ℝ, ℂ)`. -/
def fractionalFourierShift (τ θ : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (fractionalFourier θ).trans ((translateLp τ).trans (fractionalFourier (-θ)))

/-- Definitional unfolding of `Gabor.fractionalFourierShift`. -/
theorem fractionalFourierShift_def (τ θ : ℝ) :
    fractionalFourierShift τ θ =
      (fractionalFourier θ).trans ((translateLp τ).trans (fractionalFourier (-θ))) := by rfl

/-- Pointwise evaluation of `Gabor.fractionalFourierShift`:
`T_τ^θ f = F_{-θ} (T_τ (F_θ f))`. -/
@[simp, grind =]
theorem fractionalFourierShift_apply (τ θ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    fractionalFourierShift τ θ f =
      fractionalFourier (-θ) (translateLp τ (fractionalFourier θ f)) := by rfl

/-- At order `θ = 0`, `fractionalFourierShift τ 0` is spatial translation `translateLp τ`. -/
@[simp, grind =]
theorem fractionalFourierShift_zero_order (τ : ℝ) :
    fractionalFourierShift τ 0 = translateLp τ :=
  LinearIsometryEquiv.ext fun f ↦ by simp [fractionalFourierShift_apply]

/-- At order `θ = π / 2`, `fractionalFourierShift τ (π / 2)` is modulation `modulateLp τ`. -/
@[simp, grind =]
theorem fractionalFourierShift_pi_div_two (τ : ℝ) :
    fractionalFourierShift τ (Real.pi / 2) = modulateLp τ :=
  LinearIsometryEquiv.ext fun f ↦ by
    rw [fractionalFourierShift_apply, fractionalFourier_pi_div_two,
      fractionalFourier_neg_pi_div_two, fourierInv_translateLp,
      LinearIsometryEquiv.symm_apply_apply]

/-- Zero fractional shift acts as the identity on `L²(ℝ, ℂ)`. -/
theorem fractionalFourierShift_zero_shift (θ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    fractionalFourierShift 0 θ f = f := by
  rw [fractionalFourierShift_apply, translateLp_zero, ← fractionalFourier_add, neg_add_cancel,
    fractionalFourier_zero_apply]

/-- Additive shift law `T_{τ₁ + τ₂}^θ f = T_{τ₁}^θ (T_{τ₂}^θ f)`. -/
theorem fractionalFourierShift_add_shift (τ₁ τ₂ θ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    fractionalFourierShift (τ₁ + τ₂) θ f =
      fractionalFourierShift τ₁ θ (fractionalFourierShift τ₂ θ f) := by
  rw [fractionalFourierShift_apply, fractionalFourierShift_apply, fractionalFourierShift_apply,
    ← fractionalFourier_add, add_neg_cancel, fractionalFourier_zero_apply, translateLp_add]

/-- Inverse law `(fractionalFourierShift τ θ).symm = fractionalFourierShift (-τ) θ`. -/
@[simp, grind =]
theorem fractionalFourierShift_symm (τ θ : ℝ) :
    (fractionalFourierShift τ θ).symm = fractionalFourierShift (-τ) θ :=
  LinearIsometryEquiv.ext fun f ↦ (fractionalFourierShift τ θ).injective (by
    rw [LinearIsometryEquiv.apply_symm_apply, ← fractionalFourierShift_add_shift, add_neg_cancel,
      fractionalFourierShift_zero_shift])

/-- For any nonzero `u ∈ L²(ℝ, ℂ)` and `θ : ℝ`, the continuous fractional shift family
`{T_τ^θ u}_{τ ∈ ℝ}` is `ℂ`-linearly independent in `L²(ℝ, ℂ)`. -/
theorem linearIndependent_fractionalFourierShift (θ : ℝ)
    {u : Lp ℂ 2 (volume : Measure ℝ)} (hu : u ≠ 0) :
    LinearIndependent ℂ (fun τ : ℝ ↦ fractionalFourierShift τ θ u) := by
  have hFu : fractionalFourier θ u ≠ 0 := fun h ↦
    hu ((fractionalFourier θ).injective (by simpa only [map_zero] using h))
  have htr : LinearIndependent ℂ (fun τ : ℝ ↦ translateLp τ (fractionalFourier θ u)) :=
    linearIndependent_translateLp hFu
  change LinearIndependent ℂ (fun τ : ℝ ↦
    (fractionalFourier (-θ)).toLinearMap (translateLp τ (fractionalFourier θ u)))
  exact htr.map' _ (LinearMap.ker_eq_bot.mpr (fractionalFourier (-θ)).injective)

/-- For any nonzero `u ∈ L²(ℝ, ℂ)`, `θ : ℝ`, and `s ≠ 0`, the discrete fractional shift family
`{T_{s k}^θ u}_{k ∈ ℤ}` is `ℂ`-linearly independent in `L²(ℝ, ℂ)`. -/
theorem linearIndependent_fractionalFourierShift_scaled (θ : ℝ)
    {u : Lp ℂ 2 (volume : Measure ℝ)} (hu : u ≠ 0) {s : ℝ} (hs : s ≠ 0) :
    LinearIndependent ℂ (fun k : ℤ ↦ fractionalFourierShift (s * k) θ u) :=
  (linearIndependent_fractionalFourierShift θ hu).comp (fun k : ℤ ↦ s * (k : ℝ))
    fun _ _ hk ↦ Int.cast_injective (mul_left_cancel₀ hs hk)

/-- The closed `s`-shift-invariant subspace `V_s(u) = span{T_{s k} u : k ∈ ℤ}⁻` in `L²(ℝ, ℂ)`. -/
def shiftInvariantSubspaceLp (s : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  (Submodule.span ℂ (Set.range fun k : ℤ ↦ translateLp (s * k) u)).topologicalClosure

/-- Definitional unfolding of `Gabor.shiftInvariantSubspaceLp`. -/
theorem shiftInvariantSubspaceLp_def (s : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    shiftInvariantSubspaceLp s u =
      (Submodule.span ℂ (Set.range fun k : ℤ ↦ translateLp (s * k) u)).topologicalClosure := by
  rfl

/-- The closed fractional `(s, θ)`-shift-invariant subspace
`V_s^θ(u) = span{T_{s k}^θ u : k ∈ ℤ}⁻` in `L²(ℝ, ℂ)`. -/
def fractionalShiftInvariantSubspace (s θ : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  (Submodule.span ℂ (Set.range fun k : ℤ ↦ fractionalFourierShift (s * k) θ u)).topologicalClosure

/-- Definitional unfolding of `Gabor.fractionalShiftInvariantSubspace`. -/
theorem fractionalShiftInvariantSubspace_def (s θ : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    fractionalShiftInvariantSubspace s θ u =
      (Submodule.span ℂ
        (Set.range fun k : ℤ ↦ fractionalFourierShift (s * k) θ u)).topologicalClosure := by rfl

/-- At order `θ = 0`, `fractionalShiftInvariantSubspace s 0 u` coincides with
`shiftInvariantSubspaceLp s u`. -/
theorem fractionalShiftInvariantSubspace_zero_order (s : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    fractionalShiftInvariantSubspace s 0 u = shiftInvariantSubspaceLp s u := by
  simp only [fractionalShiftInvariantSubspace_def, shiftInvariantSubspaceLp_def,
    fractionalFourierShift_zero_order]

/-- Every discrete fractional shift `T_{s k}^θ u` belongs to
`fractionalShiftInvariantSubspace s θ u`. -/
theorem fractionalFourierShift_mem_fractionalShiftInvariantSubspace
    (s θ : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) (k : ℤ) :
    fractionalFourierShift (s * k) θ u ∈ fractionalShiftInvariantSubspace s θ u :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Every discrete translate `T_{s k} u` belongs to `shiftInvariantSubspaceLp s u`. -/
theorem translateLp_mem_shiftInvariantSubspaceLp
    (s : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) (k : ℤ) :
    translateLp (s * k) u ∈ shiftInvariantSubspaceLp s u :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Unconditional `HasSum` synthesis in `fractionalShiftInvariantSubspace s θ u` from a Bessel
bound on `{T_{s k}^θ u}_{k ∈ ℤ}`. -/
theorem hasSum_fractionalFourierShift_of_isBesselFamily {s θ : ℝ}
    {u : Lp ℂ 2 (volume : Measure ℝ)} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℂ (fun k : ℤ ↦ fractionalFourierShift (s * k) θ u) B)
    {c : ℤ → ℂ} (hc : Summable fun k : ℤ ↦ ‖c k‖ ^ 2) :
    ∃ x ∈ fractionalShiftInvariantSubspace s θ u,
      HasSum (fun k : ℤ ↦ c k • fractionalFourierShift (s * k) θ u) x := by
  simpa only [fractionalShiftInvariantSubspace_def] using
    hv.hasSum_smul_mem_topologicalClosure_span hc

/-- Unconditional `HasSum` synthesis in `fractionalShiftInvariantSubspace s θ u` from weak
`ℓ²`-summability of inner products `k ↦ ‖⟪T_{s k}^θ u, f⟫_ℂ‖ ^ 2` for all `f ∈ L²(ℝ, ℂ)`. -/
theorem hasSum_fractionalFourierShift_of_forall_summable_inner {s θ : ℝ}
    {u : Lp ℂ 2 (volume : Measure ℝ)}
    (hu : ∀ f : Lp ℂ 2 (volume : Measure ℝ),
      Summable fun k : ℤ ↦ ‖⟪fractionalFourierShift (s * k) θ u, f⟫_ℂ‖ ^ 2)
    {c : ℤ → ℂ} (hc : Summable fun k : ℤ ↦ ‖c k‖ ^ 2) :
    ∃ x ∈ fractionalShiftInvariantSubspace s θ u,
      HasSum (fun k : ℤ ↦ c k • fractionalFourierShift (s * k) θ u) x := by
  obtain ⟨B, hv⟩ := InnerProductSpace.isBesselFamily_iff_forall_summable_inner.mpr hu
  exact hasSum_fractionalFourierShift_of_isBesselFamily hv hc

/-! ### 4. Non-vacuity and sharpness witnesses -/

private lemma sqrt_sqrt_two_pi_div :
    Real.sqrt (Real.sqrt (2 * Real.pi)) / Real.sqrt (Real.sqrt Real.pi) =
      (2 : ℝ) ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul (Real.sqrt_nonneg 2),
    mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)).ne',
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two]
  norm_num

private lemma gaussianWindowLp_eq_twoPiHermiteFunctionLp_zero :
    gaussianWindowLp = TauCeti.twoPiHermiteFunctionLp ℂ 0 := by
  apply Lp.ext
  filter_upwards [coeFn_gaussianWindowLp, TauCeti.coeFn_twoPiHermiteFunctionLp (𝕜 := ℂ) 0]
    with x h1 h2
  rw [h1, h2, Complex.coe_algebraMap, gaussianWindow_apply, TauCeti.twoPiHermiteFunction_zero,
    sqrt_sqrt_two_pi_div, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  congr 3
  ring

private lemma hermiteWindowOneLp_eq_twoPiHermiteFunctionLp_one :
    hermiteWindowOneLp = (Real.sqrt Real.pi : ℂ) • TauCeti.twoPiHermiteFunctionLp ℂ 1 := by
  apply Lp.ext
  filter_upwards [coeFn_hermiteWindowOneLp,
    Lp.coeFn_smul (Real.sqrt Real.pi : ℂ) (TauCeti.twoPiHermiteFunctionLp ℂ 1),
    TauCeti.coeFn_twoPiHermiteFunctionLp (𝕜 := ℂ) 1] with t h1 h2 h3
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Complex.coe_algebraMap,
    hermiteWindowOne_apply, TauCeti.twoPiHermiteFunction_def, TauCeti.hermiteFunction_one_eq]
  have hexp : Real.exp (-((Real.sqrt (2 * Real.pi) * t) ^ 2 / 2)) =
      Real.exp (-(Real.pi * t ^ 2)) := by
    congr 1; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have h2_pow : (2 : ℝ) ^ (5 / 4 : ℝ) = (2 : ℝ) ^ (1 / 4 : ℝ) * 2 := by
    rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.rpow_add zero_lt_two, Real.rpow_one]
  have hcoeff : Real.sqrt Real.pi *
      (Real.sqrt (Real.sqrt (2 * Real.pi)) *
        (Real.sqrt 2 * (Real.sqrt (2 * Real.pi) * t) / Real.sqrt (Real.sqrt Real.pi))) =
      (2 : ℝ) ^ (5 / 4 : ℝ) * Real.pi * t := by
    calc Real.sqrt Real.pi *
          (Real.sqrt (Real.sqrt (2 * Real.pi)) *
            (Real.sqrt 2 * (Real.sqrt (2 * Real.pi) * t) / Real.sqrt (Real.sqrt Real.pi)))
        = (Real.sqrt (Real.sqrt (2 * Real.pi)) / Real.sqrt (Real.sqrt Real.pi)) *
            (Real.sqrt 2 * Real.sqrt (2 * Real.pi) * Real.sqrt Real.pi) * t := by ring
      _ = (2 : ℝ) ^ (1 / 4 : ℝ) *
            ((Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt Real.pi)) * Real.sqrt Real.pi) * t := by
          rw [sqrt_sqrt_two_pi_div, Real.sqrt_mul zero_le_two]
      _ = (2 : ℝ) ^ (1 / 4 : ℝ) * ((2 * Real.pi) * 1) * t := by
          rw [← mul_assoc (Real.sqrt 2), Real.mul_self_sqrt zero_le_two, mul_assoc 2,
            Real.mul_self_sqrt Real.pi_pos.le, mul_one]
      _ = (2 : ℝ) ^ (5 / 4 : ℝ) * Real.pi * t := by rw [h2_pow]; ring
  rw [hexp, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  calc (2 : ℝ) ^ (5 / 4 : ℝ) * Real.pi * t * Real.exp (-(Real.pi * t ^ 2))
      = (Real.sqrt Real.pi *
          (Real.sqrt (Real.sqrt (2 * Real.pi)) *
            (Real.sqrt 2 * (Real.sqrt (2 * Real.pi) * t) / Real.sqrt (Real.sqrt Real.pi)))) *
          Real.exp (-(Real.pi * t ^ 2)) := by rw [hcoeff]
    _ = _ := by ring

/-- Fixed-point witness: `gaussianWindowLp` is invariant under `fractionalFourier θ` for every
`θ : ℝ`. -/
theorem fractionalFourier_gaussianWindowLp (θ : ℝ) :
    fractionalFourier θ gaussianWindowLp = gaussianWindowLp := by
  rw [gaussianWindowLp_eq_twoPiHermiteFunctionLp_zero, fractionalFourier_twoPiHermiteFunctionLp]
  simp

/-- Eigenvalue witness: `hermiteWindowOneLp` is an eigenfunction of `fractionalFourier θ` with
eigenvalue `exp (-I * θ)`. -/
theorem fractionalFourier_hermiteWindowOneLp (θ : ℝ) :
    fractionalFourier θ hermiteWindowOneLp =
      Complex.exp (-Complex.I * (θ : ℂ)) • hermiteWindowOneLp := by
  rw [hermiteWindowOneLp_eq_twoPiHermiteFunctionLp_one, map_smul,
    fractionalFourier_twoPiHermiteFunctionLp, Nat.cast_one, mul_one, smul_smul, mul_comm,
    ← smul_smul]

/-- Separation witness on `gaussianWindowLp`: the order-`π / 2` unit fractional shift differs
from unit spatial translation on `gaussianWindowLp`. -/
theorem fractionalFourierShift_one_pi_div_two_gaussianWindowLp_ne :
    fractionalFourierShift 1 (Real.pi / 2) gaussianWindowLp ≠ translateLp 1 gaussianWindowLp := by
  rw [fractionalFourierShift_pi_div_two]
  intro heq
  have hae : (fun x : ℝ ↦ modulateFun 1 gaussianWindow x) =ᵐ[volume]
      fun x : ℝ ↦ translateFun 1 gaussianWindow x := by
    filter_upwards [coeFn_modulateLp 1 gaussianWindowLp,
      coeFn_modulateLp_toLp 1 memLp_two_gaussianWindow,
      coeFn_translateLp 1 gaussianWindowLp,
      coeFn_translateLp_toLp 1 memLp_two_gaussianWindow] with x h1 h2 h3 h4
    rw [gaussianWindowLp_def] at h1 h3
    have hx : (⇑(modulateLp 1 (memLp_two_gaussianWindow.toLp gaussianWindow)) : ℝ → ℂ) x =
        (⇑(translateLp 1 (memLp_two_gaussianWindow.toLp gaussianWindow)) : ℝ → ℂ) x := by
      rw [← gaussianWindowLp_def, heq]
    rw [← h2, hx, h4]
  have hcont_l : Continuous (fun x : ℝ ↦ modulateFun 1 gaussianWindow x) := by
    simp_rw [modulateFun_def]
    exact (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * (1 : ℝ) * (x : ℂ))).mul continuous_gaussianWindow
  have hcont_r : Continuous (fun x : ℝ ↦ translateFun 1 gaussianWindow x) := by
    simp_rw [translateFun_def]
    exact continuous_gaussianWindow.comp (continuous_id.sub continuous_const)
  have hpt := congrArg (fun z : ℂ ↦ ‖z‖)
    (congrFun (Measure.eq_of_ae_eq hae hcont_l hcont_r) 0)
  rw [modulateFun_apply, translateFun_apply, zero_sub, gaussianWindow_neg, norm_mul,
    show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) =
      ((0 : ℝ) : ℂ) * Complex.I by simp,
    Complex.norm_exp_ofReal_mul_I, one_mul, gaussianWindow_apply, gaussianWindow_apply,
    norm_mul, norm_mul, Complex.norm_real, ← Complex.ofReal_neg, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, ← Complex.ofReal_exp, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _), Real.norm_of_nonneg (Real.exp_nonneg _),
    Real.norm_of_nonneg (Real.exp_nonneg _)] at hpt
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos zero_lt_two _
  have hexp := Real.exp_injective (mul_left_cancel₀ hpos.ne' hpt)
  linarith [Real.pi_pos]

/-- Operator separation witness: `fractionalFourierShift 1 (Real.pi / 2) ≠ translateLp 1`. -/
theorem fractionalFourierShift_one_pi_div_two_ne_translateLp :
    fractionalFourierShift 1 (Real.pi / 2) ≠ translateLp 1 := by
  intro heq
  exact fractionalFourierShift_one_pi_div_two_gaussianWindowLp_ne
    (congrArg (fun T : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) ↦
      T gaussianWindowLp) heq)

end Gabor
