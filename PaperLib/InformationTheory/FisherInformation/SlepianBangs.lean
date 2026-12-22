module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex Wirtinger Slepian--Bangs Fisher Information Matrix

This module formalizes the complex Slepian--Bangs Fisher information inner product for Gaussian
mean sensitivity matrices and the associated `3 × 3` real Wirtinger Fisher information matrix
for one real parameter and one complex parameter.

## Main declarations

- `InformationTheory.slepianBangsEntry`: Complex Slepian--Bangs inner product
  `tr(dmu1ᴴ * Cinv * dmu2)` for mean derivative matrices `dmu1 dmu2 : Matrix n l ℂ` and
  inverse covariance `Cinv : Matrix n n ℂ`.
- `InformationTheory.slepianBangsFim`: Real `3 × 3` Wirtinger Fisher information matrix
  determined by `F11`, `F12`, and `F22`.
- `InformationTheory.slepianBangsFim_eq_real_slepianBangs`: Entrywise identification of
  `slepianBangsFim` with `2 * Re (slepianBangsEntry Cinv (dmu p) (dmu q))` under the
  Cauchy--Riemann / Wirtinger relation `dmuAlphaI = Complex.I • dmuAlphaR`.
- `InformationTheory.slepianBangsFim_posSemidef`: Positive semidefiniteness of the `3 × 3`
  Wirtinger Fisher information matrix when `Cinv` is positive semidefinite.
- `InformationTheory.slepianBangsEntry_outer_mul`: Closed-form factorization of
  `slepianBangsEntry` for rank-one outer-product mean derivatives `(u ⊗ w) * X` in terms
  of the sample covariance `R = (1 / L) • (X * Xᴴ)`.

## References

* Nithin Babu, Christos Masouros, Constantinos B. Papadias, Yonina C. Eldar, *Precoding for
  Multi-Cell ISAC: from Coordinated Beamforming to Coordinated Multipoint and Bi-Static
  Sensing*, arXiv:2402.18387 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace InformationTheory

open Matrix
open scoped BigOperators ComplexOrder Matrix

section SlepianBangsEntry

variable {n l : Type*} [Fintype n] [Fintype l]

/-- Complex Slepian--Bangs Fisher information entry `tr(dmu1ᴴ * Cinv * dmu2)` for complex
mean sensitivity matrices `dmu1, dmu2 : Matrix n l ℂ` and inverse covariance
`Cinv : Matrix n n ℂ`. -/
@[expose] def slepianBangsEntry (Cinv : Matrix n n ℂ) (dmu1 dmu2 : Matrix n l ℂ) : ℂ :=
  (dmu1ᴴ * Cinv * dmu2).trace

/-- Definitional unfolding of `slepianBangsEntry`. -/
theorem slepianBangsEntry_def (Cinv : Matrix n n ℂ) (dmu1 dmu2 : Matrix n l ℂ) :
    slepianBangsEntry Cinv dmu1 dmu2 = (dmu1ᴴ * Cinv * dmu2).trace := rfl

/-- Left conjugate-linearity of `slepianBangsEntry` under complex scalar multiplication. -/
@[simp] theorem slepianBangsEntry_smul_left (Cinv : Matrix n n ℂ) (c : ℂ)
    (dmu1 dmu2 : Matrix n l ℂ) :
    slepianBangsEntry Cinv (c • dmu1) dmu2 =
      starRingEnd ℂ c * slepianBangsEntry Cinv dmu1 dmu2 := by
  simp [slepianBangsEntry, conjTranspose_smul, Matrix.smul_mul, trace_smul]

/-- Right linearity of `slepianBangsEntry` under complex scalar multiplication. -/
@[simp] theorem slepianBangsEntry_smul_right (Cinv : Matrix n n ℂ) (c : ℂ)
    (dmu1 dmu2 : Matrix n l ℂ) :
    slepianBangsEntry Cinv dmu1 (c • dmu2) = c * slepianBangsEntry Cinv dmu1 dmu2 := by
  simp [slepianBangsEntry, Matrix.mul_smul, trace_smul]

/-- Left linearity of `slepianBangsEntry` under real scalar multiplication. -/
@[simp] theorem slepianBangsEntry_real_smul_left (Cinv : Matrix n n ℂ) (r : ℝ)
    (dmu1 dmu2 : Matrix n l ℂ) :
    slepianBangsEntry Cinv (r • dmu1) dmu2 = (r : ℂ) * slepianBangsEntry Cinv dmu1 dmu2 := by
  rw [← Complex.coe_smul, slepianBangsEntry_smul_left]
  simp

/-- Right linearity of `slepianBangsEntry` under real scalar multiplication. -/
@[simp] theorem slepianBangsEntry_real_smul_right (Cinv : Matrix n n ℂ) (r : ℝ)
    (dmu1 dmu2 : Matrix n l ℂ) :
    slepianBangsEntry Cinv dmu1 (r • dmu2) = (r : ℂ) * slepianBangsEntry Cinv dmu1 dmu2 := by
  rw [← Complex.coe_smul, slepianBangsEntry_smul_right]

/-- Left additivity of `slepianBangsEntry`. -/
theorem slepianBangsEntry_add_left (Cinv : Matrix n n ℂ)
    (dmu1 dmu1' dmu2 : Matrix n l ℂ) :
    slepianBangsEntry Cinv (dmu1 + dmu1') dmu2 =
      slepianBangsEntry Cinv dmu1 dmu2 + slepianBangsEntry Cinv dmu1' dmu2 := by
  simp [slepianBangsEntry, conjTranspose_add, Matrix.add_mul, trace_add]

/-- Right additivity of `slepianBangsEntry`. -/
theorem slepianBangsEntry_add_right (Cinv : Matrix n n ℂ)
    (dmu1 dmu2 dmu2' : Matrix n l ℂ) :
    slepianBangsEntry Cinv dmu1 (dmu2 + dmu2') =
      slepianBangsEntry Cinv dmu1 dmu2 + slepianBangsEntry Cinv dmu1 dmu2' := by
  simp [slepianBangsEntry, Matrix.mul_add, trace_add]

/-- Left finite-sum additivity of `slepianBangsEntry`. -/
theorem slepianBangsEntry_sum_left {ι : Type*} (Cinv : Matrix n n ℂ)
    (s : Finset ι) (f : ι → Matrix n l ℂ) (dmu2 : Matrix n l ℂ) :
    slepianBangsEntry Cinv (∑ i ∈ s, f i) dmu2 =
      ∑ i ∈ s, slepianBangsEntry Cinv (f i) dmu2 := by
  simp [slepianBangsEntry, conjTranspose_sum, Matrix.sum_mul, trace_sum]

/-- Right finite-sum additivity of `slepianBangsEntry`. -/
theorem slepianBangsEntry_sum_right {ι : Type*} (Cinv : Matrix n n ℂ)
    (dmu1 : Matrix n l ℂ) (s : Finset ι) (f : ι → Matrix n l ℂ) :
    slepianBangsEntry Cinv dmu1 (∑ i ∈ s, f i) =
      ∑ i ∈ s, slepianBangsEntry Cinv dmu1 (f i) := by
  simp [slepianBangsEntry, Matrix.mul_sum, trace_sum]

/-- Hermitian symmetry of `slepianBangsEntry` when `Cinv` is Hermitian. -/
theorem slepianBangsEntry_conj {Cinv : Matrix n n ℂ} (hC : Cinv.IsHermitian)
    (dmu1 dmu2 : Matrix n l ℂ) :
    star (slepianBangsEntry Cinv dmu1 dmu2) = slepianBangsEntry Cinv dmu2 dmu1 := by
  rw [slepianBangsEntry_def, slepianBangsEntry_def, ← trace_conjTranspose]
  simp [Matrix.mul_assoc, hC.eq]

/-- Nonnegativity of diagonal Slepian--Bangs entries when `Cinv` is positive semidefinite. -/
theorem slepianBangsEntry_self_nonneg {Cinv : Matrix n n ℂ} (hC : Cinv.PosSemidef)
    (dmu : Matrix n l ℂ) :
    0 ≤ slepianBangsEntry Cinv dmu dmu := by
  rw [slepianBangsEntry_def]
  exact (hC.conjTranspose_mul_mul_same dmu).trace_nonneg

end SlepianBangsEntry

section SlepianBangsFim

/-- Real `3 × 3` Wirtinger Slepian--Bangs Fisher information matrix for one real parameter and
one complex parameter, parametrized by complex entries `F11`, `F12`, and `F22`. -/
@[expose] def slepianBangsFim (F11 F12 F22 : ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (2 : ℝ) • Matrix.of
    ![![F11.re, F12.re, -F12.im],
      ![F12.re, F22.re, -F22.im],
      ![-F12.im, -F22.im, F22.re]]

/-- Definitional unfolding of `slepianBangsFim`. -/
theorem slepianBangsFim_def (F11 F12 F22 : ℂ) :
    slepianBangsFim F11 F12 F22 =
      (2 : ℝ) • Matrix.of
        ![![F11.re, F12.re, -F12.im],
          ![F12.re, F22.re, -F22.im],
          ![-F12.im, -F22.im, F22.re]] := rfl

/-- Entrywise evaluation of `slepianBangsFim`. -/
@[simp] theorem slepianBangsFim_apply (F11 F12 F22 : ℂ) (p q : Fin 3) :
    slepianBangsFim F11 F12 F22 p q =
      2 * ![![F11.re, F12.re, -F12.im] q,
            ![F12.re, F22.re, -F22.im] q,
            ![-F12.im, -F22.im, F22.re] q] p := by
  fin_cases p <;> simp [slepianBangsFim]

/-- Symmetry (Hermiticity) of `slepianBangsFim` for all `F11, F12, F22 : ℂ`. -/
theorem slepianBangsFim_isHermitian (F11 F12 F22 : ℂ) :
    (slepianBangsFim F11 F12 F22).IsHermitian := by
  ext p q
  fin_cases p <;> fin_cases q <;> rfl

/-- Additivity of `slepianBangsFim` in its complex entries. -/
theorem slepianBangsFim_add (F11 F12 F22 G11 G12 G22 : ℂ) :
    slepianBangsFim (F11 + G11) (F12 + G12) (F22 + G22) =
      slepianBangsFim F11 F12 F22 + slepianBangsFim G11 G12 G22 := by
  ext p q
  fin_cases p <;> fin_cases q <;> simp <;> ring

/-- Real scalar homogeneity of `slepianBangsFim`. -/
theorem slepianBangsFim_real_smul (r : ℝ) (F11 F12 F22 : ℂ) :
    slepianBangsFim ((r : ℂ) * F11) ((r : ℂ) * F12) ((r : ℂ) * F22) =
      r • slepianBangsFim F11 F12 F22 := by
  ext p q
  fin_cases p <;> fin_cases q <;> simp <;> ring

/-- Under Hermiticity of `Cinv` and the Wirtinger relation `dmuAlphaI = Complex.I • dmuAlphaR`,
every entry `(p, q)` of `slepianBangsFim` equals `2 * Re (slepianBangsEntry Cinv (dmu p) (dmu q))`
for `dmu := ![dmuTheta, dmuAlphaR, dmuAlphaI]`. -/
theorem slepianBangsFim_eq_real_slepianBangs
    {n l : Type*} [Fintype n] [Fintype l]
    {Cinv : Matrix n n ℂ} (hC : Cinv.IsHermitian)
    {dmuTheta dmuAlphaR dmuAlphaI : Matrix n l ℂ}
    (hW : dmuAlphaI = Complex.I • dmuAlphaR) (p q : Fin 3) :
    let F11 := slepianBangsEntry Cinv dmuTheta dmuTheta
    let F12 := slepianBangsEntry Cinv dmuTheta dmuAlphaR
    let F22 := slepianBangsEntry Cinv dmuAlphaR dmuAlphaR
    let dmu : Fin 3 → Matrix n l ℂ := ![dmuTheta, dmuAlphaR, dmuAlphaI]
    slepianBangsFim F11 F12 F22 p q =
      2 * Complex.re (slepianBangsEntry Cinv (dmu p) (dmu q)) := by
  have h10 : slepianBangsEntry Cinv dmuAlphaR dmuTheta =
      star (slepianBangsEntry Cinv dmuTheta dmuAlphaR) :=
    (slepianBangsEntry_conj hC dmuTheta dmuAlphaR).symm
  have h22_conj : star (slepianBangsEntry Cinv dmuAlphaR dmuAlphaR) =
      slepianBangsEntry Cinv dmuAlphaR dmuAlphaR :=
    slepianBangsEntry_conj hC dmuAlphaR dmuAlphaR
  have h22_im : (slepianBangsEntry Cinv dmuAlphaR dmuAlphaR).im = 0 := by
    have him := congrArg Complex.im h22_conj
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  subst hW
  fin_cases p <;> fin_cases q <;> simp [h10, h22_im]

/-- Positive semidefiniteness of the `3 × 3` Wirtinger Slepian--Bangs Fisher information matrix
when `Cinv` is positive semidefinite and `dmuAlphaI = Complex.I • dmuAlphaR`. -/
theorem slepianBangsFim_posSemidef
    {n l : Type*} [Fintype n] [Fintype l]
    {Cinv : Matrix n n ℂ} (hC : Cinv.PosSemidef)
    {dmuTheta dmuAlphaR dmuAlphaI : Matrix n l ℂ}
    (hW : dmuAlphaI = Complex.I • dmuAlphaR) :
    let F11 := slepianBangsEntry Cinv dmuTheta dmuTheta
    let F12 := slepianBangsEntry Cinv dmuTheta dmuAlphaR
    let F22 := slepianBangsEntry Cinv dmuAlphaR dmuAlphaR
    (slepianBangsFim F11 F12 F22).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (slepianBangsFim_isHermitian _ _ _) fun x ↦ ?_
  let dmu : Fin 3 → Matrix n l ℂ := ![dmuTheta, dmuAlphaR, dmuAlphaI]
  let B : Matrix n l ℂ := ∑ p : Fin 3, (x p : ℂ) • dmu p
  have hB : 0 ≤ (slepianBangsEntry Cinv B B).re := by
    have hnn := slepianBangsEntry_self_nonneg hC B
    exact (Complex.nonneg_iff.mp hnn).1
  have hquad : star x ⬝ᵥ (slepianBangsFim
      (slepianBangsEntry Cinv dmuTheta dmuTheta)
      (slepianBangsEntry Cinv dmuTheta dmuAlphaR)
      (slepianBangsEntry Cinv dmuAlphaR dmuAlphaR) *ᵥ x) =
      2 * (slepianBangsEntry Cinv B B).re := by
    simp only [B, slepianBangsEntry_sum_left, slepianBangsEntry_sum_right,
      slepianBangsEntry_smul_left, slepianBangsEntry_smul_right,
      Complex.re_sum, Complex.conj_ofReal, Complex.re_ofReal_mul,
      Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum,
      slepianBangsFim_eq_real_slepianBangs hC.isHermitian hW]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  rw [hquad]
  positivity

/-- Variant of `slepianBangsFim_posSemidef` taking explicit entry equalities `F11`, `F12`, `F22`. -/
theorem slepianBangsFim_posSemidef_of_eq
    {n l : Type*} [Fintype n] [Fintype l]
    {Cinv : Matrix n n ℂ} (hC : Cinv.PosSemidef)
    {dmuTheta dmuAlphaR dmuAlphaI : Matrix n l ℂ}
    (hW : dmuAlphaI = Complex.I • dmuAlphaR)
    {F11 F12 F22 : ℂ}
    (h11 : F11 = slepianBangsEntry Cinv dmuTheta dmuTheta)
    (h12 : F12 = slepianBangsEntry Cinv dmuTheta dmuAlphaR)
    (h22 : F22 = slepianBangsEntry Cinv dmuAlphaR dmuAlphaR) :
    (slepianBangsFim F11 F12 F22).PosSemidef := by
  subst h11 h12 h22
  exact slepianBangsFim_posSemidef hC hW

end SlepianBangsFim

section OuterMul

/-- Factorization of `slepianBangsEntry` for rank-one outer-product mean derivatives
`(u₁ ⊗ w₁) * X` and `(u₂ ⊗ w₂) * X` when `((1 : ℂ) / (L : ℂ)) • (X * Xᴴ) = R`. -/
theorem slepianBangsEntry_outer_mul
    {n m l : Type*} [Fintype n] [Fintype m] [Fintype l]
    {Cinv : Matrix n n ℂ} {L : ℕ} (hL : (L : ℂ) ≠ 0)
    {X : Matrix m l ℂ} {R : Matrix m m ℂ}
    (hR : ((1 : ℂ) / (L : ℂ)) • (X * Xᴴ) = R)
    {u₁ u₂ : n → ℂ} {w₁ w₂ : m → ℂ} :
    slepianBangsEntry Cinv (Matrix.vecMulVec u₁ w₁ * X) (Matrix.vecMulVec u₂ w₂ * X) =
      (L : ℂ) * (star u₁ ⬝ᵥ (Cinv *ᵥ u₂)) * (star w₁ ⬝ᵥ (R.map star *ᵥ w₂)) := by
  have hXX : X * Xᴴ = (L : ℂ) • R := by
    calc X * Xᴴ = (L : ℂ) • (((1 : ℂ) / (L : ℂ)) • (X * Xᴴ)) := by
          rw [smul_smul, mul_one_div_cancel hL, one_smul]
      _ = (L : ℂ) • R := by rw [hR]
  have hXX_star : (X * Xᴴ).map star = (L : ℂ) • R.map star := by
    ext i j
    simp [hXX]
  rw [slepianBangsEntry_def, vecMulVec_mul, vecMulVec_mul, conjTranspose_vecMulVec,
    vecMulVec_mul, vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_mulVec]
  have hw : star (w₁ ᵥ* X) ⬝ᵥ (w₂ ᵥ* X) = (L : ℂ) * (star w₁ ⬝ᵥ (R.map star *ᵥ w₂)) := by
    have h1 : star (w₁ ᵥ* X) ⬝ᵥ (w₂ ᵥ* X) = star w₁ ⬝ᵥ ((X * Xᴴ).map star *ᵥ w₂) := by
      simp only [dotProduct, vecMul, mulVec, Pi.star_apply, star_sum, star_mul,
        Matrix.map_apply, Matrix.mul_apply, conjTranspose_apply, star_star,
        Finset.sum_mul, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [h1, hXX_star, smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hw]
  ring

end OuterMul

end InformationTheory
