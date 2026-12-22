module

public import PaperLib.Analysis.TorusSobolev.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Fourier.Torus.Decay

/-!
# Complex Periodic Sobolev Spaces on Scaled Tori: Operators and Multipliers

This module develops general complex Fourier multipliers, spectral coordinate partial derivatives
`partialDerivL`, the periodic Laplacian `laplacianL`, integration-by-parts and classical-derivative
identities, exact $H^1$ norm decomposition, genuine pointwise character multiplication
`mulCharL2` and `mulCharSobolev`, and concrete non-vacuity and sharpness witnesses on
`UnitAddTorus.TorusSobolev d L m`.

## Main declarations

* `UnitAddTorus.torusMultiplierCLM`, `UnitAddTorus.mFourierCoeff_torusMultiplierCLM`,
  `UnitAddTorus.norm_torusMultiplierCLM_le`, `UnitAddTorus.torusMultiplierCLM_comp`,
  `UnitAddTorus.inner_toL2_torusMultiplierCLM`, `UnitAddTorus.torusHalfMultiplierCLM`:
  order-$2s$ and half-order complex Fourier multipliers on `TorusSobolev`.
* `UnitAddTorus.modeFreqL`, `UnitAddTorus.partialDerivL`,
  `UnitAddTorus.mFourierCoeff_partialDerivL`, `UnitAddTorus.norm_partialDerivL_le`,
  `UnitAddTorus.inner_toL2_partialDerivL_eq`, `UnitAddTorus.inner_toL2_partialDerivL_monomial`,
  `UnitAddTorus.partialDerivL_eq_of_hasDerivAt`,
  `UnitAddTorus.norm_sq_one_eq_L2_add_sum_partialDerivL`:
  coordinate frequency multipliers, partial derivatives, integration by parts, classical
  agreement, and exact $H^1$ norm splitting.
* `UnitAddTorus.laplacianL`, `UnitAddTorus.mFourierCoeff_laplacianL`,
  `UnitAddTorus.laplacianL_eq_sum_partialDerivL`, `UnitAddTorus.inner_toL2_neg_laplacianL`,
  `UnitAddTorus.inner_toL2_sub_laplacianL_eq`: periodic Laplacian and variational identities.
* `UnitAddTorus.mulCharL2`, `UnitAddTorus.coeFn_mulCharL2`, `UnitAddTorus.norm_mulCharL2`,
  `UnitAddTorus.mFourierCoeff_mulCharL2`, `UnitAddTorus.adjoint_mulCharL2`,
  `UnitAddTorus.mulCharSobolev`, `UnitAddTorus.toL2_mulCharSobolev`,
  `UnitAddTorus.mFourierCoeff_mulCharSobolev`: genuine pointwise multiplication by Fourier
  characters on $L^2$ and $H^m$.
* `UnitAddTorus.witness_operators_two_pi_dim2`,
  `UnitAddTorus.exists_L2_not_memTorusSobolev_one`,
  `UnitAddTorus.exists_torusSobolev_one_not_mem_two`: concrete spectral evaluation and strict
  separation witnesses $L^2 \setminus H^1$ and $H^1 \setminus H^2$.

## References

* Loris Arnold, *Behavior of Kreiss bounded $C_0$-semigroups on a Hilbert space*,
  arXiv:2206.10426 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace UnitAddTorus

/-! ### 1. General Complex Fourier Multipliers on `TorusSobolev` -/

section Multipliers

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

omit hL in
private theorem term_bound_of_symbol_bound {m₁ m₂ : ℕ} (σ : (Fin d → ℤ) → ℂ) {C : ℝ}
    (hBound : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * ‖σ k‖ ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ m₁)
    (u : TorusSobolev d L m₁) (k : Fin d → ℤ) :
    (1 + periodicFreqSq L k) ^ m₂ * ‖σ k * mFourierCoeff u.val k‖ ^ 2 ≤
      C ^ 2 * ((1 + periodicFreqSq L k) ^ m₁ * ‖mFourierCoeff u.val k‖ ^ 2) := by
  have hcs : 0 ≤ ‖mFourierCoeff u.val k‖ ^ 2 := sq_nonneg _
  calc
    (1 + periodicFreqSq L k) ^ m₂ * ‖σ k * mFourierCoeff u.val k‖ ^ 2
        = (1 + periodicFreqSq L k) ^ m₂ * ‖σ k‖ ^ 2 * ‖mFourierCoeff u.val k‖ ^ 2 := by
          rw [norm_mul, mul_pow]; ring
    _ ≤ C ^ 2 * (1 + periodicFreqSq L k) ^ m₁ * ‖mFourierCoeff u.val k‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hBound k) hcs
    _ = C ^ 2 * ((1 + periodicFreqSq L k) ^ m₁ * ‖mFourierCoeff u.val k‖ ^ 2) := by ring

private theorem mkComplex_norm_aux {m₁ m₂ : ℕ} (σ : (Fin d → ℤ) → ℂ) {C : ℝ} (hC0 : 0 ≤ C)
    (hBound : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * ‖σ k‖ ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ m₁)
    (u : TorusSobolev d L m₁) (w : TorusSobolev d L m₂)
    (hw : ∀ k, mFourierCoeff w.val k = σ k * mFourierCoeff u.val k) :
    ‖w‖ ≤ C * ‖u‖ := by
  have hsq : ‖w‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun k ↦ ?_) (TorusSobolev.hasSum_norm_sq w)
      ((TorusSobolev.hasSum_norm_sq u).mul_left (C ^ 2))
    rw [hw k]
    have hLd : 0 ≤ L ^ d := pow_nonneg hL.out.le d
    calc L ^ d * (1 + periodicFreqSq L k) ^ m₂ * ‖σ k * mFourierCoeff u.val k‖ ^ 2
        = L ^ d * ((1 + periodicFreqSq L k) ^ m₂ * ‖σ k * mFourierCoeff u.val k‖ ^ 2) := by ring
      _ ≤ L ^ d * (C ^ 2 * ((1 + periodicFreqSq L k) ^ m₁ * ‖mFourierCoeff u.val k‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (term_bound_of_symbol_bound σ hBound u k) hLd
      _ = C ^ 2 * (L ^ d * (1 + periodicFreqSq L k) ^ m₁ * ‖mFourierCoeff u.val k‖ ^ 2) := by ring
  nlinarith [norm_nonneg w, mul_nonneg hC0 (norm_nonneg u)]

private def mkComplexSpectralCLM {m₁ m₂ : ℕ} (σ : (Fin d → ℤ) → ℂ) {C : ℝ} (hC0 : 0 ≤ C)
    (hBound : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * ‖σ k‖ ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ m₁) :
    TorusSobolev d L m₁ →L[ℂ] TorusSobolev d L m₂ :=
  have hsum_u (u : TorusSobolev d L m₁) : Summable fun k : Fin d → ℤ ↦
      (1 + periodicFreqSq L k) ^ m₂ * ‖σ k * mFourierCoeff u.val k‖ ^ 2 :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (one_add_periodicFreqSq_pow_pos L m₂ k).le (sq_nonneg _))
      (term_bound_of_symbol_bound σ hBound u)
      (((memTorusSobolev_iff L m₁ u.val).1 u.mem).mul_left (C ^ 2))
  let f : TorusSobolev d L m₁ → TorusSobolev d L m₂ := fun u ↦
    TorusSobolev.ofFourierCoeffs (fun k ↦ σ k * mFourierCoeff u.val k) (hsum_u u)
  LinearMap.mkContinuous
    { toFun := f
      map_add' := fun u v ↦ TorusSobolev.ext <| eq_of_mFourierCoeff_eq_periodic hL.out fun k ↦ by
        simp only [f, TorusSobolev.val_add, TorusSobolev.mFourierCoeff_ofFourierCoeffs,
          mFourierCoeff_add_periodic hL.out, mul_add]
      map_smul' := fun r u ↦ TorusSobolev.ext <| eq_of_mFourierCoeff_eq_periodic hL.out fun k ↦ by
        simp only [f, RingHom.id_apply, TorusSobolev.val_smul,
          TorusSobolev.mFourierCoeff_ofFourierCoeffs, mFourierCoeff_smul_periodic hL.out]
        ring }
    C fun u ↦ mkComplex_norm_aux σ hC0 hBound u (f u)
      (fun k ↦ TorusSobolev.mFourierCoeff_ofFourierCoeffs _ _ k)

private theorem mFourierCoeff_mkComplexSpectralCLM {m₁ m₂ : ℕ} (σ : (Fin d → ℤ) → ℂ)
    {C : ℝ} (hC0 : 0 ≤ C) (hBound : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * ‖σ k‖ ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ m₁) (u : TorusSobolev d L m₁) (k : Fin d → ℤ) :
    mFourierCoeff (mkComplexSpectralCLM (d := d) (L := L) σ hC0 hBound u).val k =
      σ k * mFourierCoeff u.val k := by
  unfold mkComplexSpectralCLM; exact TorusSobolev.mFourierCoeff_ofFourierCoeffs _ _ k

omit hL in
private theorem symbol_bound_order_two_mul {m s : ℕ} {σ : (Fin d → ℤ) → ℂ} {C : ℝ}
    (hC : ∀ k, ‖σ k‖ ≤ C * (1 + periodicFreqSq L k) ^ s) (k : Fin d → ℤ) :
    (1 + periodicFreqSq L k) ^ m * ‖σ k‖ ^ 2 ≤ C ^ 2 * (1 + periodicFreqSq L k) ^ (m + 2 * s) := by
  have hσ2 : ‖σ k‖ ^ 2 ≤ C ^ 2 * ((1 + periodicFreqSq L k) ^ s) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hC k) 2
  have hpow : (1 + periodicFreqSq L k) ^ (m + 2 * s) =
      (1 + periodicFreqSq L k) ^ m * ((1 + periodicFreqSq L k) ^ s) ^ 2 := by
    rw [pow_add, mul_comm 2 s, pow_mul]
  rw [hpow]
  calc
    (1 + periodicFreqSq L k) ^ m * ‖σ k‖ ^ 2
        ≤ (1 + periodicFreqSq L k) ^ m * (C ^ 2 * ((1 + periodicFreqSq L k) ^ s) ^ 2) :=
          mul_le_mul_of_nonneg_left hσ2 (one_add_periodicFreqSq_pow_pos L m k).le
    _ = C ^ 2 * ((1 + periodicFreqSq L k) ^ m * ((1 + periodicFreqSq L k) ^ s) ^ 2) := by ring

/-- General complex Fourier multiplier of order `2 * s` mapping
`TorusSobolev d L (m + 2 * s) →L[ℂ] TorusSobolev d L m`, multiplying the `k`-th Fourier
coefficient by `σ k`. -/
def torusMultiplierCLM {m s : ℕ} (σ : (Fin d → ℤ) → ℂ)
    (hGrowth : ∃ C : ℝ, ∀ k, ‖σ k‖ ≤ C * (1 + periodicFreqSq L k) ^ s) :
    TorusSobolev d L (m + 2 * s) →L[ℂ] TorusSobolev d L m :=
  mkComplexSpectralCLM σ (le_max_right (Classical.choose hGrowth) 0)
    (symbol_bound_order_two_mul fun k ↦ (Classical.choose_spec hGrowth k).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (one_add_periodicFreqSq_pow_pos L s k).le))

/-- Fourier coefficients of `torusMultiplierCLM`. -/
@[simp]
theorem mFourierCoeff_torusMultiplierCLM {m s : ℕ} (σ : (Fin d → ℤ) → ℂ)
    (hGrowth : ∃ C : ℝ, ∀ k, ‖σ k‖ ≤ C * (1 + periodicFreqSq L k) ^ s)
    (u : TorusSobolev d L (m + 2 * s)) (k : Fin d → ℤ) :
    mFourierCoeff (torusMultiplierCLM (d := d) (L := L) (m := m) σ hGrowth u).val k =
      σ k * mFourierCoeff u.val k := by
  unfold torusMultiplierCLM
  exact mFourierCoeff_mkComplexSpectralCLM _ _ _ u k

/-- Explicit norm bound for `torusMultiplierCLM` from an explicit symbol bound `C ≥ 0`. -/
theorem norm_torusMultiplierCLM_le {m s : ℕ} (σ : (Fin d → ℤ) → ℂ)
    (hGrowth : ∃ C : ℝ, ∀ k, ‖σ k‖ ≤ C * (1 + periodicFreqSq L k) ^ s)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ k, ‖σ k‖ ≤ C * (1 + periodicFreqSq L k) ^ s)
    (u : TorusSobolev d L (m + 2 * s)) :
    ‖torusMultiplierCLM (d := d) (L := L) (m := m) σ hGrowth u‖ ≤ C * ‖u‖ :=
  mkComplex_norm_aux σ hC0 (symbol_bound_order_two_mul hC) u _
    (mFourierCoeff_torusMultiplierCLM σ hGrowth u)

/-- Composition of two complex Fourier multipliers multiplies their symbols. -/
theorem torusMultiplierCLM_comp {m s₁ s₂ : ℕ} (σ₁ σ₂ : (Fin d → ℤ) → ℂ)
    (h₁ : ∃ C : ℝ, ∀ k, ‖σ₁ k‖ ≤ C * (1 + periodicFreqSq L k) ^ s₁)
    (h₂ : ∃ C : ℝ, ∀ k, ‖σ₂ k‖ ≤ C * (1 + periodicFreqSq L k) ^ s₂)
    (h₁₂ : ∃ C : ℝ, ∀ k, ‖σ₁ k * σ₂ k‖ ≤ C * (1 + periodicFreqSq L k) ^ (s₁ + s₂))
    (u : TorusSobolev d L ((m + 2 * s₁) + 2 * s₂)) :
    torusMultiplierCLM (d := d) (L := L) (m := m) σ₁ h₁
        (torusMultiplierCLM (d := d) (L := L) (m := m + 2 * s₁) σ₂ h₂ u) =
      torusMultiplierCLM (d := d) (L := L) (m := m) (fun k ↦ σ₁ k * σ₂ k) h₁₂
        (TorusSobolev.toLower (by omega) u) := by
  apply TorusSobolev.ext
  refine eq_of_mFourierCoeff_eq_periodic hL.out fun k ↦ ?_
  rw [mFourierCoeff_torusMultiplierCLM, mFourierCoeff_torusMultiplierCLM,
    mFourierCoeff_torusMultiplierCLM, TorusSobolev.val_toLower]
  ring

/-- `L²`-adjoint identity for a complex Fourier multiplier. -/
theorem inner_toL2_torusMultiplierCLM {s : ℕ} (σ : (Fin d → ℤ) → ℂ)
    (hGrowth : ∃ C : ℝ, ∀ k, ‖σ k‖ ≤ C * (1 + periodicFreqSq L k) ^ s)
    (hGrowth' : ∃ C : ℝ, ∀ k, ‖conj (σ k)‖ ≤ C * (1 + periodicFreqSq L k) ^ s)
    (u v : TorusSobolev d L (0 + 2 * s)) :
    ⟪TorusSobolev.toL2 (torusMultiplierCLM (d := d) (L := L) (m := 0) σ hGrowth u),
        TorusSobolev.toL2 v⟫_ℂ =
      ⟪TorusSobolev.toL2 u,
        TorusSobolev.toL2
          (torusMultiplierCLM (d := d) (L := L) (m := 0) (fun k ↦ conj (σ k)) hGrowth' v)⟫_ℂ := by
  simp only [TorusSobolev.toL2_apply]
  have h1 := hasSum_inner_complex_periodicBoxMeasure hL.out
    (torusMultiplierCLM (d := d) (L := L) (m := 0) σ hGrowth u).val v.val
  have h2 := hasSum_inner_complex_periodicBoxMeasure hL.out u.val
    (torusMultiplierCLM (d := d) (L := L) (m := 0) (fun k ↦ conj (σ k)) hGrowth' v).val
  refine (h1.congr_fun fun k ↦ ?_).unique h2
  simp only [mFourierCoeff_torusMultiplierCLM, RCLike.inner_apply, map_mul]
  ring

omit hL in
private theorem symbol_bound_half {m : ℕ} {σ : (Fin d → ℤ) → ℂ} {C : ℝ}
    (hC : ∀ k, ‖σ k‖ ^ 2 ≤ C ^ 2 * (1 + periodicFreqSq L k)) (k : Fin d → ℤ) :
    (1 + periodicFreqSq L k) ^ m * ‖σ k‖ ^ 2 ≤ C ^ 2 * (1 + periodicFreqSq L k) ^ (m + 1) := by
  rw [pow_succ]
  calc
    (1 + periodicFreqSq L k) ^ m * ‖σ k‖ ^ 2
        ≤ (1 + periodicFreqSq L k) ^ m * (C ^ 2 * (1 + periodicFreqSq L k)) :=
          mul_le_mul_of_nonneg_left (hC k) (one_add_periodicFreqSq_pow_pos L m k).le
    _ = C ^ 2 * ((1 + periodicFreqSq L k) ^ m * (1 + periodicFreqSq L k)) := by ring

/-- Half-order complex Fourier multiplier mapping
`TorusSobolev d L (m + 1) →L[ℂ] TorusSobolev d L m` when `‖σ k‖² ≤ C² (1 + periodicFreqSq L k)`. -/
def torusHalfMultiplierCLM {m : ℕ} (σ : (Fin d → ℤ) → ℂ)
    (hGrowth : ∃ C : ℝ, ∀ k, ‖σ k‖ ^ 2 ≤ C ^ 2 * (1 + periodicFreqSq L k)) :
    TorusSobolev d L (m + 1) →L[ℂ] TorusSobolev d L m :=
  let C : ℝ := |Classical.choose hGrowth|
  mkComplexSpectralCLM σ (abs_nonneg _) (symbol_bound_half fun k ↦ by
    simpa only [C, sq_abs] using Classical.choose_spec hGrowth k)

/-- Fourier coefficients of `torusHalfMultiplierCLM`. -/
@[simp]
theorem mFourierCoeff_torusHalfMultiplierCLM {m : ℕ} (σ : (Fin d → ℤ) → ℂ)
    (hGrowth : ∃ C : ℝ, ∀ k, ‖σ k‖ ^ 2 ≤ C ^ 2 * (1 + periodicFreqSq L k))
    (u : TorusSobolev d L (m + 1)) (k : Fin d → ℤ) :
    mFourierCoeff (torusHalfMultiplierCLM (d := d) (L := L) (m := m) σ hGrowth u).val k =
      σ k * mFourierCoeff u.val k := by
  unfold torusHalfMultiplierCLM
  exact mFourierCoeff_mkComplexSpectralCLM _ _ _ u k

/-- Explicit norm bound for `torusHalfMultiplierCLM`. -/
theorem norm_torusHalfMultiplierCLM_le {m : ℕ} (σ : (Fin d → ℤ) → ℂ)
    (hGrowth : ∃ C : ℝ, ∀ k, ‖σ k‖ ^ 2 ≤ C ^ 2 * (1 + periodicFreqSq L k))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ k, ‖σ k‖ ^ 2 ≤ C ^ 2 * (1 + periodicFreqSq L k))
    (u : TorusSobolev d L (m + 1)) :
    ‖torusHalfMultiplierCLM (d := d) (L := L) (m := m) σ hGrowth u‖ ≤ C * ‖u‖ :=
  mkComplex_norm_aux σ hC0 (symbol_bound_half hC) u _
    (mFourierCoeff_torusHalfMultiplierCLM σ hGrowth u)

end Multipliers

/-! ### 2. Coordinate Partial Derivatives and Periodic Laplacian -/

section Derivatives

/-- Coordinate frequency multiplier `2π i k_i / L` associated to partial differentiation along
coordinate `i : Fin d` on `[0, L]^d`. -/
def modeFreqL (d : ℕ) (L : ℝ) (i : Fin d) (k : Fin d → ℤ) : ℂ :=
  2 * Real.pi * Complex.I * (k i : ℂ) / (L : ℂ)

/-- Definitional unfolding of `modeFreqL`. -/
theorem modeFreqL_def (d : ℕ) (L : ℝ) (i : Fin d) (k : Fin d → ℤ) :
    modeFreqL d L i k = 2 * Real.pi * Complex.I * (k i : ℂ) / (L : ℂ) := by rfl

/-- Squared norm of `modeFreqL d L i k` equals `(2π k_i / L)²`. -/
theorem norm_sq_modeFreqL (d : ℕ) (L : ℝ) (i : Fin d) (k : Fin d → ℤ) :
    ‖modeFreqL d L i k‖ ^ 2 = (2 * Real.pi * (k i : ℝ) / L) ^ 2 := by
  rw [modeFreqL_def]
  simp only [norm_div, norm_mul, norm_I, Complex.norm_ofNat, Complex.norm_real,
    Complex.norm_intCast, Real.norm_eq_abs, mul_one, div_pow, mul_pow, sq_abs]

/-- `‖modeFreqL d L i k‖ ^ 2 ≤ periodicFreqSq L k`. -/
@[simp]
theorem norm_sq_modeFreqL_le (d : ℕ) (L : ℝ) (i : Fin d) (k : Fin d → ℤ) :
    ‖modeFreqL d L i k‖ ^ 2 ≤ periodicFreqSq L k := by
  rw [norm_sq_modeFreqL, periodicFreqSq_def]
  exact Finset.single_le_sum (f := fun j : Fin d ↦ (2 * Real.pi * (k j : ℝ) / L) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- Sum of squared norms of `modeFreqL d L i k` over coordinates equals `periodicFreqSq L k`. -/
@[simp]
theorem sum_norm_sq_modeFreqL (d : ℕ) (L : ℝ) (k : Fin d → ℤ) :
    ∑ i : Fin d, ‖modeFreqL d L i k‖ ^ 2 = periodicFreqSq L k := by
  simp only [norm_sq_modeFreqL, periodicFreqSq_def]

/-- `modeFreqL` is purely imaginary: `conj (modeFreqL d L i k) = -modeFreqL d L i k`. -/
theorem conj_modeFreqL (d : ℕ) (L : ℝ) (i : Fin d) (k : Fin d → ℤ) :
    conj (modeFreqL d L i k) = -modeFreqL d L i k := by
  rw [modeFreqL_def]
  simp only [map_div₀, map_mul, map_ofNat, conj_ofReal, conj_I, map_intCast]
  ring

/-- Squaring `modeFreqL d L i k` gives `-((2π k_i / L)² : ℂ)`. -/
theorem modeFreqL_sq (d : ℕ) (L : ℝ) (i : Fin d) (k : Fin d → ℤ) :
    modeFreqL d L i k ^ 2 = -(((2 * Real.pi * (k i : ℝ) / L) ^ 2 : ℝ) : ℂ) := by
  rw [modeFreqL_def]
  push_cast
  have hI : Complex.I ^ 2 = (-1 : ℂ) := Complex.I_sq
  calc
    (2 * (Real.pi : ℂ) * Complex.I * (k i : ℂ) / (L : ℂ)) ^ 2
        = Complex.I ^ 2 * (2 * (Real.pi : ℂ) * (k i : ℂ) / (L : ℂ)) ^ 2 := by ring
    _ = -((2 * (Real.pi : ℂ) * (k i : ℂ) / (L : ℂ)) ^ 2) := by rw [hI]; ring

/-- Coordinate partial derivative `∂_i : TorusSobolev d L (m + 1) →L[ℂ] TorusSobolev d L m`,
acting on mode `k` by multiplication by `modeFreqL d L i k = 2π i k_i / L`. -/
def partialDerivL (d : ℕ) (L : ℝ) [Fact (0 < L)] (m : ℕ) (i : Fin d) :
    TorusSobolev d L (m + 1) →L[ℂ] TorusSobolev d L m :=
  torusHalfMultiplierCLM (d := d) (L := L) (m := m) (modeFreqL d L i)
    ⟨1, fun k ↦ by
      rw [one_pow, one_mul]
      exact (norm_sq_modeFreqL_le d L i k).trans (by linarith)⟩

/-- Fourier coefficients of `partialDerivL d L m i u`. -/
@[simp]
theorem mFourierCoeff_partialDerivL {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ} (i : Fin d)
    (u : TorusSobolev d L (m + 1)) (k : Fin d → ℤ) :
    mFourierCoeff (partialDerivL d L m i u).val k = modeFreqL d L i k * mFourierCoeff u.val k := by
  unfold partialDerivL
  exact mFourierCoeff_torusHalfMultiplierCLM _ _ u k

/-- Contraction bound `‖partialDerivL d L m i u‖ ≤ ‖u‖`. -/
theorem norm_partialDerivL_le {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ} (i : Fin d)
    (u : TorusSobolev d L (m + 1)) : ‖partialDerivL d L m i u‖ ≤ ‖u‖ := by
  unfold partialDerivL
  simpa only [one_mul] using norm_torusHalfMultiplierCLM_le (d := d) (L := L) (m := m)
    (modeFreqL d L i) _ zero_le_one
    (fun k ↦ by rw [one_pow, one_mul]; exact (norm_sq_modeFreqL_le d L i k).trans (by linarith)) u

/-- Integration by parts for `partialDerivL` against `v ∈ H^1`:
`⟪toL2 (partialDerivL d L m i u), toL2 v⟫_ℂ = -⟪toL2 u, toL2 (partialDerivL d L 0 i v)⟫_ℂ`. -/
theorem inner_toL2_partialDerivL_eq {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {m : ℕ} (i : Fin d)
    (u : TorusSobolev d L (m + 1)) (v : TorusSobolev d L 1) :
    ⟪TorusSobolev.toL2 (partialDerivL d L m i u), TorusSobolev.toL2 v⟫_ℂ =
      -⟪TorusSobolev.toL2 u, TorusSobolev.toL2 (partialDerivL d L 0 i v)⟫_ℂ := by
  simp only [TorusSobolev.toL2_apply]
  have h1 := hasSum_inner_complex_periodicBoxMeasure hL.out (partialDerivL d L m i u).val v.val
  have h2 :=
    (hasSum_inner_complex_periodicBoxMeasure hL.out u.val (partialDerivL d L 0 i v).val).neg
  refine (h1.congr_fun fun k ↦ ?_).unique h2
  simp only [mFourierCoeff_partialDerivL, RCLike.inner_apply, map_mul, conj_modeFreqL]
  ring

/-- Action of `partialDerivL` on a Fourier monomial `monomial d L (m + 1) k`. -/
@[simp]
theorem partialDerivL_monomial {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {m : ℕ} (i : Fin d)
    (k : Fin d → ℤ) :
    partialDerivL d L m i (TorusSobolev.monomial d L (m + 1) k) =
      modeFreqL d L i k • TorusSobolev.monomial d L m k := by
  apply TorusSobolev.ext
  refine eq_of_mFourierCoeff_eq_periodic hL.out fun n ↦ ?_
  rw [mFourierCoeff_partialDerivL, TorusSobolev.val_smul, mFourierCoeff_smul_periodic hL.out,
    TorusSobolev.mFourierCoeff_monomial, TorusSobolev.mFourierCoeff_monomial]
  by_cases hn : n = k
  · subst hn; simp [Pi.single_eq_same]
  · simp [Pi.single_eq_of_ne hn]

/-- Integration by parts for `partialDerivL` against any Fourier character `mFourier k`. -/
theorem inner_toL2_partialDerivL_monomial {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {m : ℕ}
    (i : Fin d) (u : TorusSobolev d L (m + 1)) (k : Fin d → ℤ) :
    ⟪TorusSobolev.toL2 (partialDerivL d L m i u),
        ContinuousMap.toLp (E := ℂ) 2 (periodicBoxMeasure d L) ℂ (mFourier k)⟫_ℂ =
      -modeFreqL d L i k * ⟪TorusSobolev.toL2 u,
        ContinuousMap.toLp (E := ℂ) 2 (periodicBoxMeasure d L) ℂ (mFourier k)⟫_ℂ := by
  have hmon : ContinuousMap.toLp (E := ℂ) 2 (periodicBoxMeasure d L) ℂ (mFourier k) =
      TorusSobolev.toL2 (TorusSobolev.monomial d L 1 k) :=
    ((TorusSobolev.toL2_apply _).trans (TorusSobolev.val_monomial d L 1 k)).symm
  have hmon0 : TorusSobolev.toL2 (TorusSobolev.monomial d L 0 k) =
      TorusSobolev.toL2 (TorusSobolev.monomial d L 1 k) := by
    simp only [TorusSobolev.toL2_apply, TorusSobolev.val_monomial]
  rw [hmon, inner_toL2_partialDerivL_eq, partialDerivL_monomial, map_smul, inner_smul_right,
    hmon0, neg_mul]

/-- A continuous directional derivative along `L⁻¹ e_i` multiplies `mFourierCoeff` by
`modeFreqL d L i k`. -/
theorem mFourierCoeff_eq_modeFreqL_mul_of_hasDerivAt {d : ℕ} {L : ℝ} (i : Fin d)
    {f g : UnitAddTorus (Fin d) → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ z, HasDerivAt
      (fun t : ℝ ↦ f (z + fun j ↦ ((t * (if j = i then L⁻¹ else 0) : ℝ) : UnitAddCircle)))
      (g z) 0)
    (k : Fin d → ℤ) :
    mFourierCoeff g k = modeFreqL d L i k * mFourierCoeff f k := by
  have h := TauCeti.UnitAddTorus.mFourierCoeff_eq_smul_of_hasDerivAt hf hg hfg k
  rw [smul_eq_mul] at h
  refine h.trans (congrArg (· * mFourierCoeff f k) ?_)
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte, Complex.ofReal_inv, modeFreqL_def]
    ring
  · intro j _ hj; simp [hj]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- If `u : TorusSobolev d L (m + 1)` agrees a.e. with a continuous function `f` whose $i$-th
directional derivative along `L⁻¹ e_i` is continuous `g`, then `partialDerivL d L m i u` agrees
a.e. with `g`. -/
theorem partialDerivL_eq_of_hasDerivAt {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {m : ℕ} (i : Fin d)
    (u : TorusSobolev d L (m + 1)) {f g : UnitAddTorus (Fin d) → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ z, HasDerivAt
      (fun t : ℝ ↦ f (z + fun j ↦ ((t * (if j = i then L⁻¹ else 0) : ℝ) : UnitAddCircle)))
      (g z) 0)
    (hu : (u.val : UnitAddTorus (Fin d) → ℂ) =ᵐ[periodicBoxMeasure d L] f) :
    ((partialDerivL d L m i u).val : UnitAddTorus (Fin d) → ℂ) =ᵐ[periodicBoxMeasure d L] g := by
  let gLp : Lp ℂ 2 (periodicBoxMeasure d L) :=
    ContinuousMap.toLp (E := ℂ) 2 (periodicBoxMeasure d L) ℂ ⟨g, hg⟩
  have hg_ae : (gLp : UnitAddTorus (Fin d) → ℂ) =ᵐ[periodicBoxMeasure d L] g :=
    ContinuousMap.coeFn_toLp (periodicBoxMeasure d L) ⟨g, hg⟩
  have heq : (partialDerivL d L m i u).val = gLp := by
    refine eq_of_mFourierCoeff_eq_periodic hL.out fun k ↦ ?_
    rw [mFourierCoeff_partialDerivL,
      mFourierCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1 hu) k,
      mFourierCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1 hg_ae) k]
    exact (mFourierCoeff_eq_modeFreqL_mul_of_hasDerivAt i hf hg hfg k).symm
  rw [heq]
  exact hg_ae

/-- A continuous function on `UnitAddTorus (Fin d)` with continuous directional derivatives along
every rescaled coordinate axis belongs to `TorusSobolev d L 1`. -/
theorem memTorusSobolev_one_of_hasDerivAt {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    {f : UnitAddTorus (Fin d) → ℂ} (g : Fin d → UnitAddTorus (Fin d) → ℂ)
    (hf : Continuous f) (hg : ∀ i, Continuous (g i))
    (hfg : ∀ i z, HasDerivAt
      (fun t : ℝ ↦ f (z + fun j ↦ ((t * (if j = i then L⁻¹ else 0) : ℝ) : UnitAddCircle)))
      (g i z) 0) :
    MemTorusSobolev L 1 (ContinuousMap.toLp (E := ℂ) 2 (periodicBoxMeasure d L) ℂ ⟨f, hf⟩) := by
  let fLp := ContinuousMap.toLp (E := ℂ) 2 (periodicBoxMeasure d L) ℂ ⟨f, hf⟩
  let gLp (i : Fin d) := ContinuousMap.toLp (E := ℂ) 2 (periodicBoxMeasure d L) ℂ ⟨g i, hg i⟩
  have hf_ae : (fLp : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] f :=
    (ae_periodicBoxMeasure_iff hL.out).1 (ContinuousMap.coeFn_toLp (periodicBoxMeasure d L) _)
  have hg_ae (i : Fin d) : (gLp i : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] g i :=
    (ae_periodicBoxMeasure_iff hL.out).1 (ContinuousMap.coeFn_toLp (periodicBoxMeasure d L) _)
  have hLd_ne : L ^ d ≠ 0 := (pow_pos hL.out d).ne'
  have hsf : Summable fun k : Fin d → ℤ ↦ ‖mFourierCoeff (fLp : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2 :=
    ((hasSum_norm_sq_complex_periodicBoxMeasure hL.out fLp).summable.mul_left
      (L ^ d)⁻¹).congr fun k ↦ by simp only [inv_mul_cancel_left₀ hLd_ne]
  have hsg : Summable fun k : Fin d → ℤ ↦
      ∑ i : Fin d, ‖mFourierCoeff (gLp i : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2 :=
    summable_sum fun i _ ↦
      ((hasSum_norm_sq_complex_periodicBoxMeasure hL.out (gLp i)).summable.mul_left
        (L ^ d)⁻¹).congr fun k ↦ by simp only [inv_mul_cancel_left₀ hLd_ne]
  rw [memTorusSobolev_iff]
  change Summable fun k : Fin d → ℤ ↦
    (1 + periodicFreqSq L k) ^ 1 * ‖mFourierCoeff (fLp : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2
  refine (hsf.add hsg).congr fun k ↦ ?_
  have hcoeff (i : Fin d) :
      mFourierCoeff (gLp i : UnitAddTorus (Fin d) → ℂ) k =
        modeFreqL d L i k * mFourierCoeff (fLp : UnitAddTorus (Fin d) → ℂ) k := by
    rw [mFourierCoeff_congr_ae (hg_ae i) k, mFourierCoeff_congr_ae hf_ae k]
    exact mFourierCoeff_eq_modeFreqL_mul_of_hasDerivAt i hf (hg i) (hfg i) k
  simp_rw [hcoeff, norm_mul, mul_pow, ← Finset.sum_mul, sum_norm_sq_modeFreqL]
  ring

/-- `H¹` inner product splits as `L²` inner product plus sum of coordinate derivative inner
products. -/
theorem inner_one_eq_L2_add_sum_partialDerivL {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    (u v : TorusSobolev d L 1) :
    ⟪u, v⟫_ℂ = ⟪TorusSobolev.toL2 u, TorusSobolev.toL2 v⟫_ℂ +
      ∑ i : Fin d, ⟪TorusSobolev.toL2 (partialDerivL d L 0 i u),
        TorusSobolev.toL2 (partialDerivL d L 0 i v)⟫_ℂ := by
  simp only [TorusSobolev.toL2_apply]
  have hL2 := hasSum_inner_complex_periodicBoxMeasure hL.out u.val v.val
  have hdi (i : Fin d) := hasSum_inner_complex_periodicBoxMeasure hL.out
    (partialDerivL d L 0 i u).val (partialDerivL d L 0 i v).val
  have hdsum := hasSum_sum fun i (_ : i ∈ Finset.univ) ↦ hdi i
  refine (TorusSobolev.hasSum_inner u v).unique ((hL2.add hdsum).congr_fun fun k ↦ ?_)
  have hterm : ∑ i : Fin d, (L ^ d : ℂ) *
        ⟪mFourierCoeff (partialDerivL d L 0 i u).val k,
          mFourierCoeff (partialDerivL d L 0 i v).val k⟫_ℂ =
      (L ^ d : ℂ) * (periodicFreqSq L k : ℂ) *
        ⟪mFourierCoeff u.val k, mFourierCoeff v.val k⟫_ℂ := by
    have hs : ∀ i : Fin d,
        (L ^ d : ℂ) * ⟪mFourierCoeff (partialDerivL d L 0 i u).val k,
            mFourierCoeff (partialDerivL d L 0 i v).val k⟫_ℂ =
          (L ^ d : ℂ) * ((‖modeFreqL d L i k‖ ^ 2 : ℝ) : ℂ) *
            ⟪mFourierCoeff u.val k, mFourierCoeff v.val k⟫_ℂ := fun i ↦ by
      have hz : modeFreqL d L i k * conj (modeFreqL d L i k) =
          ((‖modeFreqL d L i k‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj']; push_cast; rfl
      rw [mFourierCoeff_partialDerivL, mFourierCoeff_partialDerivL, RCLike.inner_apply,
        RCLike.inner_apply, map_mul]
      calc
        (L ^ d : ℂ) * (modeFreqL d L i k * mFourierCoeff v.val k *
            (conj (modeFreqL d L i k) * conj (mFourierCoeff u.val k)))
            = (L ^ d : ℂ) * (modeFreqL d L i k * conj (modeFreqL d L i k)) *
                (mFourierCoeff v.val k * conj (mFourierCoeff u.val k)) := by ring
        _ = (L ^ d : ℂ) * ((‖modeFreqL d L i k‖ ^ 2 : ℝ) : ℂ) *
              (mFourierCoeff v.val k * conj (mFourierCoeff u.val k)) := by rw [hz]
    simp_rw [hs, ← Finset.sum_mul, ← Finset.mul_sum, ← Complex.ofReal_sum, sum_norm_sq_modeFreqL]
  rw [hterm, pow_one]
  ring

/-- Exact `H¹` squared-norm identity:
`‖u‖² = ‖toL2 u‖² + ∑ i, ‖toL2 (partialDerivL d L 0 i u)‖²`. -/
theorem norm_sq_one_eq_L2_add_sum_partialDerivL {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (u : TorusSobolev d L 1) :
    ‖u‖ ^ 2 = ‖TorusSobolev.toL2 u‖ ^ 2 +
      ∑ i : Fin d, ‖TorusSobolev.toL2 (partialDerivL d L 0 i u)‖ ^ 2 := by
  have h := congrArg Complex.re (inner_one_eq_L2_add_sum_partialDerivL u u)
  have hre : Complex.re (⟪TorusSobolev.toL2 u, TorusSobolev.toL2 u⟫_ℂ +
      ∑ i : Fin d, ⟪TorusSobolev.toL2 (partialDerivL d L 0 i u),
        TorusSobolev.toL2 (partialDerivL d L 0 i u)⟫_ℂ) =
      ‖TorusSobolev.toL2 u‖ ^ 2 +
        ∑ i : Fin d, ‖TorusSobolev.toL2 (partialDerivL d L 0 i u)‖ ^ 2 := by
    rw [Complex.add_re, Complex.re_sum, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ inner_self_eq_norm_sq _
  change (RCLike.re ⟪u, u⟫_ℂ) = Complex.re _ at h
  rw [inner_self_eq_norm_sq] at h
  exact h.trans hre

/-- The periodic Laplacian `Δ : TorusSobolev d L (m + 2) →L[ℂ] TorusSobolev d L m`,
acting on wavevector `k` by multiplication by `-periodicFreqSq L k`. -/
def laplacianL (d : ℕ) (L : ℝ) [Fact (0 < L)] (m : ℕ) :
    TorusSobolev d L (m + 2) →L[ℂ] TorusSobolev d L m :=
  torusMultiplierCLM (d := d) (L := L) (m := m) (s := 1)
    (fun k ↦ (-periodicFreqSq L k : ℂ))
    ⟨1, fun k ↦ by
      rw [← Complex.ofReal_neg, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (periodicFreqSq_nonneg L k), one_mul, pow_one]
      linarith⟩

/-- Fourier coefficients of `laplacianL d L m u`. -/
@[simp]
theorem mFourierCoeff_laplacianL {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ}
    (u : TorusSobolev d L (m + 2)) (k : Fin d → ℤ) :
    mFourierCoeff (laplacianL d L m u).val k =
      -(periodicFreqSq L k : ℂ) * mFourierCoeff u.val k := by
  unfold laplacianL; rw [mFourierCoeff_torusMultiplierCLM, neg_mul]

/-- The periodic Laplacian equals the sum of iterated coordinate partial derivatives. -/
theorem laplacianL_eq_sum_partialDerivL {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {m : ℕ}
    (u : TorusSobolev d L (m + 2)) :
    laplacianL d L m u = ∑ i : Fin d, partialDerivL d L m i (partialDerivL d L (m + 1) i u) := by
  classical
  apply TorusSobolev.ext; refine eq_of_mFourierCoeff_eq_periodic hL.out fun k ↦ ?_
  rw [mFourierCoeff_laplacianL]
  have hsum : ∀ s : Finset (Fin d),
      mFourierCoeff (∑ i ∈ s, partialDerivL d L m i (partialDerivL d L (m + 1) i u)).val k =
        (∑ i ∈ s, modeFreqL d L i k ^ 2) * mFourierCoeff u.val k := by
    intro s; induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty, TorusSobolev.val_zero, mFourierCoeff_zero_periodic hL.out,
          zero_mul]
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, TorusSobolev.val_add, mFourierCoeff_add_periodic hL.out,
          mFourierCoeff_partialDerivL, mFourierCoeff_partialDerivL, ih, Finset.sum_insert ha]
        ring
  rw [hsum Finset.univ]; congr 1
  simp only [modeFreqL_sq, Finset.sum_neg_distrib, ← Complex.ofReal_sum, periodicFreqSq_def]

/-- Integration by parts for `-laplacianL`:
`⟪-toL2 (laplacianL d L 0 u), toL2 v⟫_ℂ = ∑ i, ⟪toL2 (∂_i (toLower _ u)), toL2 (∂_i v)⟫_ℂ`. -/
theorem inner_toL2_neg_laplacianL {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    (u : TorusSobolev d L 2) (v : TorusSobolev d L 1) :
    ⟪-TorusSobolev.toL2 (laplacianL d L 0 u), TorusSobolev.toL2 v⟫_ℂ =
      ∑ i : Fin d, ⟪TorusSobolev.toL2 (partialDerivL d L 0 i (TorusSobolev.toLower (by omega) u)),
        TorusSobolev.toL2 (partialDerivL d L 0 i v)⟫_ℂ := by
  rw [laplacianL_eq_sum_partialDerivL, map_sum, inner_neg_left, sum_inner, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_toL2_partialDerivL_eq, neg_neg]
  have hcomm : TorusSobolev.toL2 (partialDerivL d L 1 i u) =
      TorusSobolev.toL2 (partialDerivL d L 0 i (TorusSobolev.toLower (by omega) u)) := by
    simp only [TorusSobolev.toL2_apply]
    refine eq_of_mFourierCoeff_eq_periodic hL.out fun k ↦ ?_
    rw [mFourierCoeff_partialDerivL, mFourierCoeff_partialDerivL, TorusSobolev.val_toLower]
  rw [hcomm]

/-- Variational identity for `I - Δ`:
`⟪toL2 (toLower (by omega) u) - toL2 (laplacianL d L 0 u), toL2 v⟫_ℂ = ⟪toLower _ u, v⟫_ℂ`. -/
theorem inner_toL2_sub_laplacianL_eq {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (u : TorusSobolev d L 2) (v : TorusSobolev d L 1) :
    ⟪TorusSobolev.toL2 (TorusSobolev.toLower (m₁ := 1) (by omega) u) -
        TorusSobolev.toL2 (laplacianL d L 0 u), TorusSobolev.toL2 v⟫_ℂ =
      ⟪TorusSobolev.toLower (m₁ := 1) (by omega) u, v⟫_ℂ := by
  rw [sub_eq_add_neg, inner_add_left, inner_toL2_neg_laplacianL (u := u) (v := v)]
  exact (inner_one_eq_L2_add_sum_partialDerivL (TorusSobolev.toLower (m₁ := 1) (by omega) u)
    v).symm

end Derivatives

/-! ### 3. Pointwise Multiplication by Fourier Characters -/

section CharacterMultiplication

/-- Genuine pointwise multiplication by the Fourier character `mFourier k₀` on
`Lp ℂ 2 (periodicBoxMeasure d L)`. -/
def mulCharL2 (d : ℕ) (L : ℝ) (k₀ : Fin d → ℤ) :
    Lp ℂ 2 (periodicBoxMeasure d L) →L[ℂ] Lp ℂ 2 (periodicBoxMeasure d L) :=
  let φ₀ : Lp ℂ ∞ (periodicBoxMeasure d L) :=
    ContinuousMap.toLp (E := ℂ) ∞ (periodicBoxMeasure d L) ℂ (mFourier k₀)
  LinearMap.mkContinuous
    { toFun := fun h ↦ φ₀ • h
      map_add' := fun h₁ h₂ ↦ Lp.add_smul φ₀ h₁ h₂
      map_smul' := fun c h ↦ by
        simp only [RingHom.id_apply]
        exact (Lp.smul_comm c φ₀ h).symm }
    1 fun h ↦ by
      rw [one_mul]
      refine (Lp.norm_smul_le φ₀ h).trans (mul_le_of_le_one_left (norm_nonneg h) ?_)
      have hbd := ContinuousMap.toLp_norm_le (E := ℂ) (p := ∞) (periodicBoxMeasure d L) (𝕜 := ℂ)
      simp only [ENNReal.toReal_top, inv_zero, Real.rpow_zero] at hbd
      exact ((ContinuousMap.toLp (E := ℂ) ∞ (periodicBoxMeasure d L) ℂ).le_opNorm
        (mFourier k₀)).trans (by simpa [mFourier_norm (n := k₀)] using hbd)

/-- Almost-everywhere pointwise characterization of `mulCharL2 d L k₀ h`. -/
theorem coeFn_mulCharL2 {d : ℕ} {L : ℝ} (k₀ : Fin d → ℤ)
    (h : Lp ℂ 2 (periodicBoxMeasure d L)) :
    ((mulCharL2 d L k₀ h : Lp ℂ 2 (periodicBoxMeasure d L)) : UnitAddTorus (Fin d) → ℂ) =ᵐ[
        periodicBoxMeasure d L]
      fun z ↦ mFourier k₀ z * h z := by
  let φ₀ : Lp ℂ ∞ (periodicBoxMeasure d L) :=
    ContinuousMap.toLp (E := ℂ) ∞ (periodicBoxMeasure d L) ℂ (mFourier k₀)
  filter_upwards [Lp.coeFn_lpSMul (r := 2) φ₀ h,
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (periodicBoxMeasure d L) (mFourier k₀)]
    with z hz1 hz2
  change ((φ₀ • h : Lp ℂ 2 (periodicBoxMeasure d L)) : UnitAddTorus (Fin d) → ℂ) z =
    mFourier k₀ z * h z
  rw [hz1]
  change φ₀ z * h z = mFourier k₀ z * h z
  rw [hz2]

/-- `mulCharL2 d L k₀` is a linear isometry on `Lp ℂ 2 (periodicBoxMeasure d L)`. -/
theorem norm_mulCharL2 {d : ℕ} {L : ℝ} (k₀ : Fin d → ℤ)
    (h : Lp ℂ 2 (periodicBoxMeasure d L)) : ‖mulCharL2 d L k₀ h‖ = ‖h‖ := by
  have hsq : ‖mulCharL2 d L k₀ h‖ ^ 2 = ‖h‖ ^ 2 := by
    have hin : ⟪mulCharL2 d L k₀ h, mulCharL2 d L k₀ h⟫_ℂ = ⟪h, h⟫_ℂ := by
      rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [coeFn_mulCharL2 k₀ h] with z hz
      rw [hz, RCLike.inner_apply, RCLike.inner_apply, map_mul]
      have hunit : mFourier k₀ z * conj (mFourier k₀ z) = 1 := by
        rw [← mFourier_neg, ← mFourier_add, add_neg_cancel, mFourier_zero, one_apply]
      calc mFourier k₀ z * h z * (conj (mFourier k₀ z) * conj (h z))
          = (mFourier k₀ z * conj (mFourier k₀ z)) * (h z * conj (h z)) := by ring
        _ = h z * conj (h z) := by rw [hunit, one_mul]
    have hre := congrArg Complex.re hin
    rwa [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hre
  nlinarith [norm_nonneg (mulCharL2 d L k₀ h), norm_nonneg h]

/-- Multiplying by `mFourier k₀` shifts Fourier coefficients by `k₀`. -/
@[simp] theorem mFourierCoeff_mulCharL2 {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] (k₀ : Fin d → ℤ)
    (h : Lp ℂ 2 (periodicBoxMeasure d L)) (k : Fin d → ℤ) :
    mFourierCoeff (mulCharL2 d L k₀ h) k = mFourierCoeff h (k - k₀) := by
  rw [mFourierCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1 (coeFn_mulCharL2 k₀ h)) k,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only; rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mFourier_add]; congr 2; abel_nf

/-- The Hilbert-space adjoint of `mulCharL2 d L k₀` is `mulCharL2 d L (-k₀)`. -/
theorem adjoint_mulCharL2 {d : ℕ} {L : ℝ} (k₀ : Fin d → ℤ) :
    (mulCharL2 d L k₀).adjoint = mulCharL2 d L (-k₀) := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro u v
  rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_mulCharL2 (-k₀) u, coeFn_mulCharL2 k₀ v] with z hu hv
  rw [hu, hv, RCLike.inner_apply, RCLike.inner_apply, map_mul, mFourier_neg, Complex.conj_conj]
  ring

private theorem one_add_periodicFreqSq_add_le {d : ℕ} (L : ℝ) (k₀ k : Fin d → ℤ) :
    1 + periodicFreqSq L (k + k₀) ≤ (2 + 2 * periodicFreqSq L k₀) * (1 + periodicFreqSq L k) := by
  have hfreq : periodicFreqSq L (k + k₀) ≤ 2 * periodicFreqSq L k + 2 * periodicFreqSq L k₀ := by
    rw [periodicFreqSq_def, periodicFreqSq_def, periodicFreqSq_def, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Pi.add_apply, Int.cast_add]
    have hsplit : 2 * Real.pi * ((k i : ℝ) + (k₀ i : ℝ)) / L =
        2 * Real.pi * (k i : ℝ) / L + 2 * Real.pi * (k₀ i : ℝ) / L := by ring
    rw [hsplit]
    nlinarith [sq_nonneg (2 * Real.pi * (k i : ℝ) / L - 2 * Real.pi * (k₀ i : ℝ) / L)]
  have ha : 0 ≤ periodicFreqSq L k := periodicFreqSq_nonneg L k
  have hb : 0 ≤ periodicFreqSq L k₀ := periodicFreqSq_nonneg L k₀
  nlinarith

private theorem one_add_periodicFreqSq_add_pow_le {d : ℕ} (L : ℝ) (m : ℕ) (k₀ k : Fin d → ℤ) :
    (1 + periodicFreqSq L (k + k₀)) ^ m ≤
      (2 + 2 * periodicFreqSq L k₀) ^ m * (1 + periodicFreqSq L k) ^ m := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by linarith [periodicFreqSq_nonneg L (k + k₀)])
    (one_add_periodicFreqSq_add_le L k₀ k) m

/-- Pointwise multiplication by the Fourier character `mFourier k₀` on `TorusSobolev d L m`. -/
def mulCharSobolev (d : ℕ) (L : ℝ) [hL : Fact (0 < L)] (m : ℕ) (k₀ : Fin d → ℤ) :
    TorusSobolev d L m →L[ℂ] TorusSobolev d L m :=
  let C : ℝ := Real.sqrt ((2 + 2 * periodicFreqSq L k₀) ^ m)
  have hC0 : 0 ≤ C := Real.sqrt_nonneg _
  have hmem (u : TorusSobolev d L m) : MemTorusSobolev L m (mulCharL2 d L k₀ u.val) := by
    rw [memTorusSobolev_iff, ← (Equiv.addRight k₀).summable_iff]
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (one_add_periodicFreqSq_pow_pos L m _).le (sq_nonneg _))
      (fun k ↦ ?_) (((memTorusSobolev_iff L m u.val).1 u.mem).mul_left
        ((2 + 2 * periodicFreqSq L k₀) ^ m))
    dsimp only [Function.comp_apply, Equiv.coe_addRight]
    rw [mFourierCoeff_mulCharL2, add_sub_cancel_right]
    calc
      (1 + periodicFreqSq L (k + k₀)) ^ m * ‖mFourierCoeff u.val k‖ ^ 2
          ≤ (2 + 2 * periodicFreqSq L k₀) ^ m * (1 + periodicFreqSq L k) ^ m *
              ‖mFourierCoeff u.val k‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (one_add_periodicFreqSq_add_pow_le L m k₀ k) (sq_nonneg _)
      _ = (2 + 2 * periodicFreqSq L k₀) ^ m *
            ((1 + periodicFreqSq L k) ^ m * ‖mFourierCoeff u.val k‖ ^ 2) := by ring
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨mulCharL2 d L k₀ u.val, hmem u⟩
      map_add' := fun u v ↦ TorusSobolev.ext (map_add (mulCharL2 d L k₀) u.val v.val)
      map_smul' := fun c u ↦ TorusSobolev.ext (map_smul (mulCharL2 d L k₀) c u.val) }
    C fun u ↦ by
      let w : TorusSobolev d L m := ⟨mulCharL2 d L k₀ u.val, hmem u⟩
      change ‖w‖ ≤ C * ‖u‖
      have hsq : ‖w‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (pow_nonneg (by linarith [periodicFreqSq_nonneg L k₀]) m)]
        have hw_sum := TorusSobolev.hasSum_norm_sq w
        rw [← (Equiv.addRight k₀).hasSum_iff] at hw_sum
        refine hasSum_le (fun k ↦ ?_) hw_sum
          ((TorusSobolev.hasSum_norm_sq u).mul_left ((2 + 2 * periodicFreqSq L k₀) ^ m))
        dsimp only [Function.comp_apply, Equiv.coe_addRight, w]
        rw [mFourierCoeff_mulCharL2, add_sub_cancel_right]
        have hLd : 0 ≤ L ^ d := pow_nonneg hL.out.le d
        calc
          L ^ d * (1 + periodicFreqSq L (k + k₀)) ^ m * ‖mFourierCoeff u.val k‖ ^ 2
              ≤ L ^ d * ((2 + 2 * periodicFreqSq L k₀) ^ m * (1 + periodicFreqSq L k) ^ m) *
                  ‖mFourierCoeff u.val k‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (one_add_periodicFreqSq_add_pow_le L m k₀ k) hLd) (sq_nonneg _)
          _ = (2 + 2 * periodicFreqSq L k₀) ^ m *
                (L ^ d * (1 + periodicFreqSq L k) ^ m * ‖mFourierCoeff u.val k‖ ^ 2) := by ring
      nlinarith [norm_nonneg w, mul_nonneg hC0 (norm_nonneg u)]

/-- `mulCharSobolev` intertwines with `mulCharL2` under `TorusSobolev.toL2`. -/
theorem toL2_mulCharSobolev {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ} (k₀ : Fin d → ℤ)
    (u : TorusSobolev d L m) :
    TorusSobolev.toL2 (mulCharSobolev d L m k₀ u) = mulCharL2 d L k₀ (TorusSobolev.toL2 u) := by
  simp only [TorusSobolev.toL2_apply]
  rfl

/-- Fourier coefficients of `mulCharSobolev d L m k₀ u`. -/
@[simp]
theorem mFourierCoeff_mulCharSobolev {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ} (k₀ : Fin d → ℤ)
    (u : TorusSobolev d L m) (k : Fin d → ℤ) :
    mFourierCoeff (mulCharSobolev d L m k₀ u).val k = mFourierCoeff u.val (k - k₀) :=
  mFourierCoeff_mulCharL2 k₀ u.val k

end CharacterMultiplication

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete evaluation of `laplacianL`, `partialDerivL 0`, `partialDerivL 1`, and
`mulCharL2 ![0, 1]` on `monomial 2 (2 * Real.pi) 2 ![1, 2]`. -/
theorem witness_operators_two_pi_dim2 :
    let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
    let u := TorusSobolev.monomial 2 (2 * Real.pi) 2 ![1, 2]
    laplacianL 2 (2 * Real.pi) 0 u = (-5 : ℂ) • TorusSobolev.monomial 2 (2 * Real.pi) 0 ![1, 2] ∧
      partialDerivL 2 (2 * Real.pi) 1 0 u =
        Complex.I • TorusSobolev.monomial 2 (2 * Real.pi) 1 ![1, 2] ∧
      partialDerivL 2 (2 * Real.pi) 1 1 u =
        (2 * Complex.I) • TorusSobolev.monomial 2 (2 * Real.pi) 1 ![1, 2] ∧
      mulCharL2 2 (2 * Real.pi) ![0, 1] (TorusSobolev.toL2 u) =
        TorusSobolev.toL2 (TorusSobolev.monomial 2 (2 * Real.pi) 2 ![1, 3]) := by
  have h2pi : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hfreq : periodicFreqSq (2 * Real.pi) ![1, 2] = 5 := by
    rw [periodicFreqSq_def, Fin.sum_univ_two]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, hpi]
    norm_num
  have hmode0 : modeFreqL 2 (2 * Real.pi) 0 ![1, 2] = Complex.I := by
    rw [modeFreqL_def]; simp [Matrix.cons_val_zero]
  have hmode1 : modeFreqL 2 (2 * Real.pi) 1 ![1, 2] = 2 * Complex.I := by
    rw [modeFreqL_def]; simp [Matrix.cons_val_one]; field_simp [Real.pi_ne_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply TorusSobolev.ext
    refine eq_of_mFourierCoeff_eq_periodic h2pi.out fun k ↦ ?_
    rw [mFourierCoeff_laplacianL, TorusSobolev.val_smul, mFourierCoeff_smul_periodic h2pi.out,
      TorusSobolev.mFourierCoeff_monomial, TorusSobolev.mFourierCoeff_monomial]
    by_cases hk : k = ![1, 2]
    · subst hk; simp [Pi.single_eq_same, hfreq]
    · simp [Pi.single_eq_of_ne hk]
  · rw [partialDerivL_monomial, hmode0]
  · rw [partialDerivL_monomial, hmode1]
  · refine eq_of_mFourierCoeff_eq_periodic h2pi.out fun k ↦ ?_
    simp only [TorusSobolev.toL2_apply, mFourierCoeff_mulCharL2,
      TorusSobolev.mFourierCoeff_monomial]
    have hsub : k - ![0, 1] = ![1, 2] ↔ k = ![1, 3] := by
      constructor <;> intro h <;> ext i <;> fin_cases i
      · have h0 := congrFun h 0; simpa using h0
      · have h1 := congrFun h 1; simp at h1 ⊢; omega
      · subst h; simp
      · subst h; simp
    by_cases hk : k = ![1, 3]
    · have hk' : k - ![0, 1] = ![1, 2] := hsub.2 hk
      rw [hk', hk, Pi.single_eq_same, Pi.single_eq_same]
    · have hk' : k - ![0, 1] ≠ ![1, 2] := mt hsub.1 hk
      rw [Pi.single_eq_of_ne hk', Pi.single_eq_of_ne hk]

private theorem summable_inv_one_add_sq_fin1 :
    Summable fun k : Fin 1 → ℤ ↦ (1 + (k 0 : ℝ) ^ 2)⁻¹ := by
  have hz : Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2)⁻¹ := by
    refine Summable.of_norm_bounded_eventually
      (Real.summable_one_div_int_pow.2 (by norm_num : 1 < 2)) ?_
    filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with n hn
    rw [Real.norm_of_nonneg (by positivity), one_div]
    exact inv_anti₀ (sq_pos_of_ne_zero (Int.cast_ne_zero.2 hn)) (by linarith)
  exact hz.comp_injective fun a b h ↦ funext fun i ↦ by fin_cases i; exact h

private theorem not_summable_const_one_fin1 : ¬ Summable (fun _ : Fin 1 → ℤ ↦ (1 : ℝ)) := by
  intro h
  have ht := h.tendsto_cofinite_zero
  have h1 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds ht
  norm_num at h1

/-- Explicit `L² \ H¹` separation witness on `d = 1, L = 2 * Real.pi`: the Fourier sequence
`c k = (1 + (k 0)^2)^{-1/2}` defines an element of `Lp ℂ 2 (periodicBoxMeasure 1 (2 * Real.pi))`
that fails `MemTorusSobolev (2 * Real.pi) 1`. -/
theorem exists_L2_not_memTorusSobolev_one :
    ∃ u : Lp ℂ 2 (periodicBoxMeasure 1 (2 * Real.pi)),
      (∀ k : Fin 1 → ℤ,
        mFourierCoeff u k = (((1 + (k 0 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) ∧
      ¬ MemTorusSobolev (2 * Real.pi) 1 u := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  let c : (Fin 1 → ℤ) → ℂ := fun k ↦ (((1 + (k 0 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  have hnorm_sq (k : Fin 1 → ℤ) : ‖c k‖ ^ 2 = (1 + (k 0 : ℝ) ^ 2)⁻¹ := by
    have hpos : 0 < 1 + (k 0 : ℝ) ^ 2 := by positivity
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
      ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    norm_num [Real.rpow_neg_one]
  have hsum : Summable fun k : Fin 1 → ℤ ↦ ‖c k‖ ^ 2 :=
    summable_inv_one_add_sq_fin1.congr fun k ↦ (hnorm_sq k).symm
  refine ⟨ofFourierCoeffsL2 h2pi c hsum, fun k ↦ mFourierCoeff_ofFourierCoeffsL2 h2pi c hsum k, ?_⟩
  rw [memTorusSobolev_iff]
  intro hmem
  apply not_summable_const_one_fin1
  refine hmem.congr fun k ↦ ?_
  have hfreq : periodicFreqSq (2 * Real.pi) k = (k 0 : ℝ) ^ 2 := by
    rw [periodicFreqSq_def, Fin.sum_univ_one]; field_simp [Real.pi_ne_zero]
  rw [mFourierCoeff_ofFourierCoeffsL2, hnorm_sq, hfreq, pow_one,
    mul_inv_cancel₀ (by positivity)]

/-- Explicit `H¹ \ H²` separation witness on `d = 1, L = 2 * Real.pi`: the Fourier sequence
`c k = (1 + (k 0)^2)^{-1}` defines an element of `TorusSobolev 1 (2 * Real.pi) 1` that fails
`MemTorusSobolev (2 * Real.pi) 2`. -/
theorem exists_torusSobolev_one_not_mem_two :
    let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
    ∃ u : TorusSobolev 1 (2 * Real.pi) 1,
      (∀ k : Fin 1 → ℤ, mFourierCoeff u.val k = (((1 + (k 0 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ)) ∧
      ¬ MemTorusSobolev (2 * Real.pi) 2 u.val := by
  have h2pi : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let c : (Fin 1 → ℤ) → ℂ := fun k ↦ (((1 + (k 0 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ)
  have hnorm_sq (k : Fin 1 → ℤ) : ‖c k‖ ^ 2 = ((1 + (k 0 : ℝ) ^ 2) ^ 2)⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow]
  have hfreq (k : Fin 1 → ℤ) : periodicFreqSq (2 * Real.pi) k = (k 0 : ℝ) ^ 2 := by
    rw [periodicFreqSq_def, Fin.sum_univ_one]; field_simp [Real.pi_ne_zero]
  have hsum :
      Summable fun k : Fin 1 → ℤ ↦ (1 + periodicFreqSq (2 * Real.pi) k) ^ 1 * ‖c k‖ ^ 2 := by
    refine summable_inv_one_add_sq_fin1.congr fun k ↦ ?_
    have hpos : (1 + (k 0 : ℝ) ^ 2) ≠ 0 := by positivity
    rw [hfreq, hnorm_sq, pow_one]
    field_simp [hpos]
  refine ⟨TorusSobolev.ofFourierCoeffs c hsum,
    fun k ↦ TorusSobolev.mFourierCoeff_ofFourierCoeffs c hsum k, ?_⟩
  rw [memTorusSobolev_iff]
  intro hmem
  apply not_summable_const_one_fin1
  refine hmem.congr fun k ↦ ?_
  rw [TorusSobolev.mFourierCoeff_ofFourierCoeffs, hfreq, hnorm_sq, mul_inv_cancel₀ (by positivity)]

end Witnesses

end UnitAddTorus

