module

public import PaperLib.Analysis.Matrix.StrohFamily
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spectral Projection of Averaged Stroh Matrices and Fu–Mielke Riccati Theory

This module develops the finite-dimensional real-integral spectral-projection theory for the
averaged Stroh matrix `Matrix.fuMielkeAvg` built from `Matrix.StrohFamily`, proving the
Barnett–Lothe identities and existence and uniqueness of the stabilizing solutions to the complex
algebraic Riccati equation and its equivalent quadratic eigenvalue equation.

## Main declarations

- **Spectral projection and Barnett–Lothe identities**:
  `Matrix.fuMielkeAvg_apply_eq_integral`, `Matrix.strohMatrix_no_real_eigenvalue`,
  `Matrix.fuMielkeAvg_mulVec_of_mem_maxGenEigenspace`, `Matrix.fuMielkeAvg_sq`,
  `Matrix.fuMielkeAvg_commute_strohMatrix`, `Matrix.fuMielkeH_posDef`,
  `Matrix.fuMielkeH_inv_mul_fuMielkeS_skew`, `Matrix.surfaceImpedanceMatrix_isHermitian`,
  `Matrix.surfaceImpedanceMatrix_real_quad_pos`, and
  `Matrix.surfaceImpedanceMatrix_trace_re_nonneg`.
- **Fu–Mielke algebraic Riccati and quadratic eigenvalue solver**:
  `Matrix.surfaceImpedanceMatrix_riccati`, `Matrix.surfaceDecayMatrix_quad_eq`,
  `Matrix.surfaceDecayMatrix_spectrum_re_pos`, `Matrix.surfaceDecayMatrix_unique`,
  `Matrix.surfaceImpedanceMatrix_unique`, `Matrix.surfaceImpedanceMatrix_one_one_zero`, and
  `Matrix.surfaceImpedanceMatrix_fin3_one_one_zero`.

## References

* Emilian Bulgariu, Ionel-Dumitrel Ghiba, Hassam Khan, Patrizio Neff, *Rayleigh waves in
  isotropic elastic materials with micro-voids*, arXiv:2309.16147 (2023) (source licensed under
  CC BY 4.0).
-/

public section

open scoped Matrix

namespace Matrix

/-! ### Spectral Action of the Averaged Stroh Matrix -/

section SpectralAction

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma mul_inv_of_posDef {A : Matrix n n ℝ} (hA : A.PosDef) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A (isUnit_iff_isUnit_det A |>.mp hA.isUnit)

private lemma inv_mul_of_posDef {A : Matrix n n ℝ} (hA : A.PosDef) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A (isUnit_iff_isUnit_det A |>.mp hA.isUnit)

private lemma map_ofReal_mul {m l k : Type*} [Fintype l]
    (A : Matrix m l ℝ) (B : Matrix l k ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

private lemma map_ofReal_one {m : Type*} [DecidableEq m] :
    (1 : Matrix m m ℝ).map Complex.ofReal = 1 :=
  Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one

private lemma map_ofReal_neg {m l : Type*} (A : Matrix m l ℝ) :
    (-A).map Complex.ofReal = -A.map Complex.ofReal := by
  ext i j; simp

private lemma map_ofReal_add {m l : Type*} (A B : Matrix m l ℝ) :
    (A + B).map Complex.ofReal = A.map Complex.ofReal + B.map Complex.ofReal := by
  ext i j; simp

private lemma map_ofReal_sub {m l : Type*} (A B : Matrix m l ℝ) :
    (A - B).map Complex.ofReal = A.map Complex.ofReal - B.map Complex.ofReal := by
  ext i j; simp

/-- Entrywise integral representation of `fuMielkeAvg` as the average of `N(θ)` on `[0, π]`. -/
theorem fuMielkeAvg_apply_eq_integral {X Y Z : Matrix n n ℝ}
    (hT : ∀ θ : ℝ, (strohFamilyT X Y Z θ).PosDef) (a b : n ⊕ n) :
    fuMielkeAvg X Y Z a b =
      Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, strohRotatedMatrix X Y Z θ a b := by
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      simp only [fuMielkeAvg_def, fromBlocks_apply₁₁, fuMielkeS_apply,
        strohRotatedMatrix_def, strohMatrix_def, Matrix.neg_apply, intervalIntegral.integral_neg]
      ring
    | inr j =>
      simp only [fuMielkeAvg_def, fromBlocks_apply₁₂, fuMielkeH_apply,
        strohRotatedMatrix_def, strohMatrix_def]
  | inr i =>
    cases b with
    | inl j =>
      simp only [fuMielkeAvg_def, fromBlocks_apply₂₁, Matrix.neg_apply, fuMielkeL_apply,
        strohRotatedMatrix_def, strohMatrix_def]
      ring
    | inr j =>
      simp only [fuMielkeAvg_def, fromBlocks_apply₂₂, transpose_apply, fuMielkeS_apply,
        strohRotatedMatrix_def, strohMatrix_def, Matrix.neg_apply, intervalIntegral.integral_neg]
      have hsymm : ∀ θ, ((strohFamilyT X Y Z θ)⁻¹ * (strohFamilyR X Y Z θ)ᵀ) j i =
          (strohFamilyR X Y Z θ * (strohFamilyT X Y Z θ)⁻¹) i j := fun θ ↦ by
        have hTinv_symm : ((strohFamilyT X Y Z θ)⁻¹)ᵀ = (strohFamilyT X Y Z θ)⁻¹ :=
          (isHermitian_iff_isSymm.mp (hT θ).inv.isHermitian).eq
        calc ((strohFamilyT X Y Z θ)⁻¹ * (strohFamilyR X Y Z θ)ᵀ) j i
            = (((strohFamilyT X Y Z θ)⁻¹ * (strohFamilyR X Y Z θ)ᵀ)ᵀ) i j := rfl
          _ = (strohFamilyR X Y Z θ * ((strohFamilyT X Y Z θ)⁻¹)ᵀ) i j := by
              rw [transpose_mul, transpose_transpose]
          _ = (strohFamilyR X Y Z θ * (strohFamilyT X Y Z θ)⁻¹) i j := by rw [hTinv_symm]
      simp_rw [hsymm]
      ring

/-- The Stroh matrix `N(0)` has no real eigenvalues when `T(θ) ≻ 0` for all `θ`. -/
theorem strohMatrix_no_real_eigenvalue {X Y Z : Matrix n n ℝ}
    (hT : ∀ θ : ℝ, (strohFamilyT X Y Z θ).PosDef) (r : ℝ) :
    (r : ℂ) ∉ spectrum ℂ ((strohMatrix X Y Z).map Complex.ofReal) := by
  set α := Real.arctan r
  set θ := Real.pi / 2 + α
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan r, Real.arctan_lt_pi_div_two r⟩
  have hsin_eq : Real.sin α = r * Real.cos α := by
    have ht : Real.tan α = r := Real.tan_arctan r
    rw [Real.tan_eq_sin_div_cos] at ht
    exact (div_eq_iff hcos_pos.ne').mp ht
  have hc : Real.cos θ = -(r * Real.cos α) := by
    rw [show θ = α + Real.pi / 2 by ring, Real.cos_add_pi_div_two, hsin_eq]
  have hs : Real.sin θ = Real.cos α := by
    rw [show θ = α + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
  have huR : IsUnit (Real.cos θ • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) +
      Real.sin θ • strohMatrix X Y Z) := isUnit_cos_add_sin_strohMatrix hT θ
  have huC : IsUnit ((Real.cos θ • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) +
      Real.sin θ • strohMatrix X Y Z).map Complex.ofReal) := by
    change IsUnit ((Real.cos θ • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) +
      Real.sin θ • strohMatrix X Y Z).map ⇑Complex.ofRealHom)
    simpa only [RingHom.mapMatrix_apply] using huR.map (RingHom.mapMatrix Complex.ofRealHom)
  have hfactor :
      ((Real.cos θ • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) +
          Real.sin θ • strohMatrix X Y Z).map Complex.ofReal) =
        (-(Real.cos α : ℂ)) •
          (algebraMap ℂ (Matrix (n ⊕ n) (n ⊕ n) ℂ) (r : ℂ) -
            (strohMatrix X Y Z).map Complex.ofReal) := by
    ext a b
    simp only [hc, hs, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero,
      smul_eq_mul, Algebra.algebraMap_eq_smul_one, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_neg]
    ring
  rw [hfactor] at huC
  have hu_sub : IsUnit (algebraMap ℂ (Matrix (n ⊕ n) (n ⊕ n) ℂ) (r : ℂ) -
      (strohMatrix X Y Z).map Complex.ofReal) := by
    obtain ⟨B, hB₁, hB₂⟩ := isUnit_iff_exists.mp huC
    refine isUnit_iff_exists.mpr ⟨(-(Real.cos α : ℂ)) • B, ?_, ?_⟩
    · rw [mul_smul_comm, ← smul_mul_assoc, hB₁]
    · rw [smul_mul_assoc, ← mul_smul_comm, hB₂]
  exact spectrum.notMem_iff.mpr hu_sub

private lemma fuMielkeAvg_mulVec_eq_integral {X Y Z : Matrix n n ℝ}
    (hT : ∀ θ : ℝ, (strohFamilyT X Y Z θ).PosDef) (v : (n ⊕ n) → ℂ) (i : n ⊕ n) :
    ((fuMielkeAvg X Y Z).map Complex.ofReal *ᵥ v) i =
      (Real.pi⁻¹ : ℂ) *
        ∫ θ in (0 : ℝ)..Real.pi, ((strohRotatedMatrix X Y Z θ).map Complex.ofReal *ᵥ v) i := by
  have hint : ∀ b : n ⊕ n,
      IntervalIntegrable (fun θ ↦ (strohRotatedMatrix X Y Z θ i b : ℂ) * v b)
        MeasureTheory.volume 0 Real.pi := fun b ↦ by
    have hc : Continuous (fun θ ↦ strohRotatedMatrix X Y Z θ i b) :=
      (continuous_apply b).comp ((continuous_apply i).comp (continuous_strohRotatedMatrix hT))
    exact ((Complex.continuous_ofReal.comp hc).mul continuous_const).intervalIntegrable 0 Real.pi
  simp only [mulVec, dotProduct, Matrix.map_apply]
  rw [intervalIntegral.integral_finsetSum (fun b _ ↦ hint b), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [fuMielkeAvg_apply_eq_integral hT i b, Complex.ofReal_mul, Complex.ofReal_inv]
  have hc : Continuous (fun θ ↦ strohRotatedMatrix X Y Z θ i b) :=
    (continuous_apply b).comp ((continuous_apply i).comp (continuous_strohRotatedMatrix hT))
  have hof : ((∫ θ in (0 : ℝ)..Real.pi, strohRotatedMatrix X Y Z θ i b : ℝ) : ℂ) =
      ∫ θ in (0 : ℝ)..Real.pi, (strohRotatedMatrix X Y Z θ i b : ℂ) := by
    simpa using
      (Complex.ofRealCLM.intervalIntegral_comp_comm (hc.intervalIntegrable 0 Real.pi)).symm
  rw [hof, intervalIntegral.integral_mul_const, mul_assoc]

private lemma mem_spectrum_of_ne_zero_mem_maxGenEigenspace {A : Matrix (n ⊕ n) (n ⊕ n) ℂ}
    {lam : ℂ} {v : (n ⊕ n) → ℂ} (hv0 : v ≠ 0)
    (hv : v ∈ Module.End.maxGenEigenspace (Matrix.mulVecLin A) lam) :
    lam ∈ spectrum ℂ A := by
  rw [Module.End.mem_maxGenEigenspace] at hv
  obtain ⟨k, hk⟩ := hv
  have hnotunit : ¬ IsUnit (algebraMap ℂ (Matrix (n ⊕ n) (n ⊕ n) ℂ) lam - A) := by
    intro hu
    have hu_neg : IsUnit (A - lam • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ)) := by
      have h : A - lam • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) =
          -(algebraMap ℂ (Matrix (n ⊕ n) (n ⊕ n) ℂ) lam - A) := by
        rw [Algebra.algebraMap_eq_smul_one]; abel
      rw [h]
      exact hu.neg
    have hpow_unit : IsUnit ((A - lam • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ)) ^ k) := hu_neg.pow k
    have hpow_eq : ((Matrix.mulVecLin A - lam • (1 : Module.End ℂ ((n ⊕ n) → ℂ))) ^ k) v =
        ((A - lam • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ)) ^ k) *ᵥ v := by
      have hlin : Matrix.mulVecLin A - lam • (1 : Module.End ℂ ((n ⊕ n) → ℂ)) =
          Matrix.mulVecLin (A - lam • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ)) := by
        refine LinearMap.ext fun x ↦ ?_
        ext i; simp
      rw [hlin, ← Matrix.mulVecLin_pow, Matrix.mulVecLin_apply]
    rw [hpow_eq] at hk
    exact hv0 ((Matrix.mulVec_injective_iff_isUnit.mpr hpow_unit) (by simpa using hk))
  exact spectrum.mem_iff.mpr hnotunit

private lemma strohRotatedMatrix_mulVec_genEigenvector {X Y Z : Matrix n n ℝ}
    (hT : ∀ θ : ℝ, (strohFamilyT X Y Z θ).PosDef)
    {lam : ℂ} (hlam : lam.im ≠ 0) {m : ℕ} (hm : 1 ≤ m) {v : (n ⊕ n) → ℂ}
    (hv : (((strohMatrix X Y Z).map Complex.ofReal - lam • 1) ^ m) *ᵥ v = 0) (θ : ℝ) :
    (strohRotatedMatrix X Y Z θ).map Complex.ofReal *ᵥ v =
      (((Real.cos θ : ℂ) * lam - (Real.sin θ : ℂ)) /
          ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * lam)) • v +
        ∑ j ∈ Finset.Ico 1 m,
          ((-1 : ℂ) ^ (j - 1) *
            (((Real.sin θ : ℂ) ^ (j - 1)) /
              ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * lam) ^ (j + 1))) •
            ((((strohMatrix X Y Z).map Complex.ofReal - lam • 1) ^ j) *ᵥ v) := by
  set N₀ := (strohMatrix X Y Z).map Complex.ofReal
  set Nθ := (strohRotatedMatrix X Y Z θ).map Complex.ofReal
  set D := N₀ - lam • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ)
  set c : ℂ := (Real.cos θ : ℂ)
  set s : ℂ := (Real.sin θ : ℂ)
  set α : ℂ := c + s * lam
  have hα : α ≠ 0 := cos_add_sin_mul_ne_zero hlam θ
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [c, s]
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hCS : Nθ * (α • 1 + s • D) = (c * lam - s) • 1 + c • D := by
    have hR := congrArg (fun M ↦ M.map Complex.ofReal)
      (strohRotatedMatrix_mul_cos_add_sin hT θ)
    have hsmulR : ∀ (a : ℝ) (M : Matrix (n ⊕ n) (n ⊕ n) ℝ),
        (a • M).map Complex.ofReal = (a : ℂ) • M.map Complex.ofReal := fun a M ↦ by
      ext i j; simp
    have hC : Nθ * (c • 1 + s • N₀) = c • N₀ - s • 1 := by
      simpa only [Nθ, N₀, c, s, map_ofReal_mul, map_ofReal_add, map_ofReal_sub,
        hsmulR, map_ofReal_one] using hR
    have h1 : α • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) + s • D = c • 1 + s • N₀ := by
      simp only [α, D, add_smul, smul_sub, smul_smul, mul_comm s lam]
      abel
    have h2 : (c * lam - s) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) + c • D = c • N₀ - s • 1 := by
      simp only [D, sub_smul, smul_sub, smul_smul]
      abel
    rw [h1, h2, hC]
  let w : (n ⊕ n) → ℂ := ∑ k ∈ Finset.range m, ((-s) ^ k / α ^ (k + 1)) • ((D ^ k) *ᵥ v)
  have hw : (α • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) + s • D) *ᵥ w = v := by
    have hsum1 : (α • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ)) *ᵥ w =
        ∑ k ∈ Finset.range m, ((-s) ^ k / α ^ k) • ((D ^ k) *ᵥ v) := by
      simp only [w, smul_mulVec, one_mulVec, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      rw [pow_succ']
      field_simp [hα]
    have hsum2 : (s • D) *ᵥ w =
        ∑ k ∈ Finset.range m, (-((-s) ^ (k + 1) / α ^ (k + 1))) • ((D ^ (k + 1)) *ᵥ v) := by
      rw [smul_mulVec, mulVec_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mulVec_smul, mulVec_mulVec, ← pow_succ', smul_smul]
      congr 1
      rw [pow_succ']
      ring
    rw [add_mulVec, hsum1, hsum2, ← Finset.sum_add_distrib]
    have htel : ∑ k ∈ Finset.range m,
        (((-s) ^ k / α ^ k) • ((D ^ k) *ᵥ v) +
          (-((-s) ^ (k + 1) / α ^ (k + 1))) • ((D ^ (k + 1)) *ᵥ v)) =
        (((-s) ^ 0 / α ^ 0) • ((D ^ 0) *ᵥ v)) -
          ((-s) ^ m / α ^ m) • ((D ^ m) *ᵥ v) := by
      simpa only [neg_smul, ← sub_eq_add_neg] using
        (Finset.sum_range_sub' (fun k ↦ ((-s) ^ k / α ^ k) • ((D ^ k) *ᵥ v)) m)
    rw [htel, hv, smul_zero, sub_zero]
    simp
  calc Nθ *ᵥ v
      = Nθ *ᵥ ((α • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) + s • D) *ᵥ w) := by rw [hw]
    _ = (Nθ * (α • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) + s • D)) *ᵥ w := by rw [mulVec_mulVec]
    _ = ((c * lam - s) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) + c • D) *ᵥ w := by rw [hCS]
    _ = ∑ k ∈ Finset.range m, ((c * lam - s) * ((-s) ^ k / α ^ (k + 1))) • ((D ^ k) *ᵥ v) +
          ∑ k ∈ Finset.range m, (c * ((-s) ^ k / α ^ (k + 1))) • ((D ^ (k + 1)) *ᵥ v) := by
        rw [add_mulVec, smul_mulVec, one_mulVec, smul_mulVec, mulVec_sum, Finset.smul_sum,
          Finset.smul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]
        · refine Finset.sum_congr rfl fun k _ ↦ by rw [mulVec_smul, mulVec_mulVec, ← pow_succ',
            smul_smul]
    _ = ((c * lam - s) / α) • v +
          ∑ j ∈ Finset.Ico 1 m,
            ((-1 : ℂ) ^ (j - 1) * (s ^ (j - 1) / α ^ (j + 1))) • ((D ^ j) *ᵥ v) := by
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        have h1 : ∑ k ∈ Finset.range (m' + 1),
              ((c * lam - s) * ((-s) ^ k / α ^ (k + 1))) • ((D ^ k) *ᵥ v) =
            ((c * lam - s) / α) • v +
              ∑ k ∈ Finset.range m',
                ((c * lam - s) * ((-s) ^ (k + 1) / α ^ (k + 2))) • ((D ^ (k + 1)) *ᵥ v) := by
          rw [Finset.sum_range_succ']
          simp only [pow_zero, zero_add, pow_one, one_mul, one_mulVec, div_eq_mul_inv]
          rw [add_comm]
        have h2 : ∑ k ∈ Finset.range (m' + 1),
              (c * ((-s) ^ k / α ^ (k + 1))) • ((D ^ (k + 1)) *ᵥ v) =
            ∑ k ∈ Finset.range m', (c * ((-s) ^ k / α ^ (k + 1))) • ((D ^ (k + 1)) *ᵥ v) := by
          rw [Finset.sum_range_succ, hv, smul_zero, add_zero]
        rw [h1, h2, add_assoc, ← Finset.sum_add_distrib]
        congr 1
        have hIco : Finset.Ico 1 (m' + 1) = (Finset.range m').map
            ⟨Nat.succ, Nat.succ_injective⟩ := by
          ext j
          simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨j - 1, by omega, by omega⟩
          · rintro ⟨k, hk, rfl⟩
            omega
        rw [hIco, Finset.sum_map]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Function.Embedding.coeFn_mk, Nat.succ_sub_one, ← add_smul]
        congr 1
        have hnum : (c * lam - s) * (-s) + c * α = 1 := by
          simp only [α]; linear_combination hcs
        have hneg : (-s) ^ k = (-1 : ℂ) ^ k * s ^ k := by rw [neg_eq_neg_one_mul, mul_pow]
        rw [pow_succ, pow_succ (α) (k + 1)]
        calc (c * lam - s) * ((-s) ^ k * (-s) / (α ^ (k + 1) * α)) + c * ((-s) ^ k / α ^ (k + 1))
            = (((c * lam - s) * (-s) + c * α) * (-s) ^ k) / (α ^ (k + 1) * α) := by
              field_simp [hα]
          _ = (-s) ^ k / (α ^ (k + 1) * α) := by rw [hnum, one_mul]
          _ = (-1 : ℂ) ^ k * (s ^ k / (α ^ (k + 1) * α)) := by rw [hneg]; ring

/-- On every generalized eigenspace of `N(0)` over `ℂ`, `fuMielkeAvg` acts as multiplication by
`i · sgn(Im lam)`. -/
theorem fuMielkeAvg_mulVec_of_mem_maxGenEigenspace {X Y Z : Matrix n n ℝ}
    (hT : ∀ θ : ℝ, (strohFamilyT X Y Z θ).PosDef)
    {lam : ℂ} {v : (n ⊕ n) → ℂ}
    (hv : v ∈ Module.End.maxGenEigenspace
      (Matrix.mulVecLin ((strohMatrix X Y Z).map Complex.ofReal)) lam) :
    (fuMielkeAvg X Y Z).map Complex.ofReal *ᵥ v =
      (if 0 < lam.im then Complex.I else -Complex.I) • v := by
  by_cases hv0 : v = 0
  · simp [hv0]
  have hspec : lam ∈ spectrum ℂ ((strohMatrix X Y Z).map Complex.ofReal) :=
    mem_spectrum_of_ne_zero_mem_maxGenEigenspace hv0 hv
  have hlam : lam.im ≠ 0 := by
    intro him
    have hreal : (lam.re : ℂ) = lam := Complex.ext rfl (by simpa using him.symm)
    exact strohMatrix_no_real_eigenvalue hT lam.re (hreal ▸ hspec)
  rw [Module.End.mem_maxGenEigenspace] at hv
  obtain ⟨m, hm⟩ := hv
  have hm1 : 1 ≤ m := by
    by_contra h
    have hm0 : m = 0 := by omega
    subst hm0
    exact hv0 (by simpa using hm)
  set N₀ := (strohMatrix X Y Z).map Complex.ofReal
  set D := N₀ - lam • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ)
  have hDm : (D ^ m) *ᵥ v = 0 := by
    have hlin : Matrix.mulVecLin N₀ - lam • (1 : Module.End ℂ ((n ⊕ n) → ℂ)) =
        Matrix.mulVecLin D := by
      refine LinearMap.ext fun x ↦ ?_
      ext i; simp [D]
    rw [hlin, ← Matrix.mulVecLin_pow, Matrix.mulVecLin_apply] at hm
    exact hm
  ext i
  rw [fuMielkeAvg_mulVec_eq_integral hT v i]
  have hpt : ∀ θ, ((strohRotatedMatrix X Y Z θ).map Complex.ofReal *ᵥ v) i =
      (((Real.cos θ : ℂ) * lam - (Real.sin θ : ℂ)) /
          ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * lam)) * v i +
        ∑ j ∈ Finset.Ico 1 m,
          ((-1 : ℂ) ^ (j - 1) *
            (((Real.sin θ : ℂ) ^ (j - 1)) /
              ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * lam) ^ (j + 1))) *
            ((D ^ j) *ᵥ v) i := fun θ ↦ by
    have := congrFun (strohRotatedMatrix_mulVec_genEigenvector hT hlam hm1 hDm θ) i
    simpa only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] using this
  simp_rw [hpt]
  have hcont0 : Continuous (fun θ : ℝ ↦
      (((Real.cos θ : ℂ) * lam - (Real.sin θ : ℂ)) /
          ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * lam)) * v i) :=
    (Continuous.div (by fun_prop) (by fun_prop) (cos_add_sin_mul_ne_zero hlam)).mul continuous_const
  have hcontj : ∀ j ∈ Finset.Ico 1 m, Continuous (fun θ : ℝ ↦
      ((-1 : ℂ) ^ (j - 1) *
        (((Real.sin θ : ℂ) ^ (j - 1)) /
           ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * lam) ^ (j + 1))) *
        ((D ^ j) *ᵥ v) i) := fun j _ ↦
    (continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop)
      (fun θ ↦ pow_ne_zero _ (cos_add_sin_mul_ne_zero hlam θ)))).mul continuous_const
  have hint_sum : IntervalIntegrable
      (fun θ ↦ ∑ j ∈ Finset.Ico 1 m,
        ((-1 : ℂ) ^ (j - 1) *
          (((Real.sin θ : ℂ) ^ (j - 1)) /
            ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * lam) ^ (j + 1))) *
          ((D ^ j) *ᵥ v) i)
      MeasureTheory.volume 0 Real.pi :=
    (continuous_finsetSum _ hcontj).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_add (hcont0.intervalIntegrable 0 Real.pi) hint_sum,
    intervalIntegral.integral_finsetSum (fun j hj ↦ (hcontj j hj).intervalIntegrable 0 Real.pi)]
  have hzero : ∀ j ∈ Finset.Ico 1 m,
      ∫ θ in (0 : ℝ)..Real.pi,
        ((-1 : ℂ) ^ (j - 1) *
          (((Real.sin θ : ℂ) ^ (j - 1)) /
            ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * lam) ^ (j + 1))) *
          ((D ^ j) *ᵥ v) i = 0 := fun j hj ↦ by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      integral_mobius_nilpotent_eq_zero hlam (Finset.mem_Ico.mp hj).1]
    simp
  rw [Finset.sum_eq_zero hzero, add_zero, intervalIntegral.integral_mul_const, ← mul_assoc,
    integral_mobius_eq_sign_I hlam]
  rfl

omit [DecidableEq n] in
private lemma eq_of_eq_on_maxGenEigenspaces {A B N : Matrix (n ⊕ n) (n ⊕ n) ℂ}
    (h : ∀ (lam : ℂ) (v : (n ⊕ n) → ℂ),
      v ∈ Module.End.maxGenEigenspace (Matrix.mulVecLin N) lam → A *ᵥ v = B *ᵥ v) :
    A = B := by
  have hker : LinearMap.ker (Matrix.mulVecLin A - Matrix.mulVecLin B) = ⊤ := by
    rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top (Matrix.mulVecLin N)]
    refine iSup_le fun lam v hv ↦ ?_
    simp [LinearMap.mem_ker, h lam v hv]
  have hlin : Matrix.mulVecLin A = Matrix.mulVecLin B := by
    refine LinearMap.ext fun v ↦ ?_
    have hv : v ∈ LinearMap.ker (Matrix.mulVecLin A - Matrix.mulVecLin B) := by rw [hker]; trivial
    simpa [LinearMap.mem_ker, sub_eq_zero] using hv
  exact Matrix.mulVecLin_injective hlin

/-- The averaged Stroh matrix satisfies `N̄² = -I`. -/
theorem fuMielkeAvg_sq {X Y Z : Matrix n n ℝ}
    (hT : ∀ θ : ℝ, (strohFamilyT X Y Z θ).PosDef) :
    fuMielkeAvg X Y Z * fuMielkeAvg X Y Z = -1 := by
  have hC : (fuMielkeAvg X Y Z).map Complex.ofReal *
      (fuMielkeAvg X Y Z).map Complex.ofReal = -1 := by
    refine eq_of_eq_on_maxGenEigenspaces (N := (strohMatrix X Y Z).map Complex.ofReal)
      fun lam v hv ↦ ?_
    have hv1 := fuMielkeAvg_mulVec_of_mem_maxGenEigenspace hT hv
    rw [← mulVec_mulVec, hv1, mulVec_smul, hv1, smul_smul, neg_mulVec, one_mulVec]
    split_ifs <;> simp
  ext a b
  have hab := congrArg (fun M : Matrix (n ⊕ n) (n ⊕ n) ℂ ↦ M a b) hC
  have hmap : ((fuMielkeAvg X Y Z * fuMielkeAvg X Y Z).map Complex.ofReal) a b =
      ((-1 : Matrix (n ⊕ n) (n ⊕ n) ℝ).map Complex.ofReal) a b := by
    rw [map_ofReal_mul, map_ofReal_neg, map_ofReal_one]
    exact hab
  exact Complex.ofReal_injective hmap

/-- The averaged Stroh matrix commutes with the Stroh matrix `N(0)`. -/
theorem fuMielkeAvg_commute_strohMatrix {X Y Z : Matrix n n ℝ}
    (hT : ∀ θ : ℝ, (strohFamilyT X Y Z θ).PosDef) :
    fuMielkeAvg X Y Z * strohMatrix X Y Z = strohMatrix X Y Z * fuMielkeAvg X Y Z := by
  set N₀ := (strohMatrix X Y Z).map Complex.ofReal
  set Nbar := (fuMielkeAvg X Y Z).map Complex.ofReal
  have hC : Nbar * N₀ = N₀ * Nbar := by
    refine eq_of_eq_on_maxGenEigenspaces (N := N₀) fun lam v hv ↦ ?_
    have hNv : N₀ *ᵥ v ∈ Module.End.maxGenEigenspace (Matrix.mulVecLin N₀) lam := by
      rw [Module.End.mem_maxGenEigenspace] at hv ⊢
      obtain ⟨k, hk⟩ := hv
      refine ⟨k, ?_⟩
      have hcomm : Commute (Matrix.mulVecLin N₀ - lam • (1 : Module.End ℂ ((n ⊕ n) → ℂ)))
          (Matrix.mulVecLin N₀) :=
        (Commute.refl _).sub_left (Commute.one_left _ |>.smul_left lam)
      have := hcomm.pow_left k
      change ((Matrix.mulVecLin N₀ - lam • 1) ^ k) (Matrix.mulVecLin N₀ v) = 0
      rw [← mul_apply_eq_comp, this.eq, mul_apply_eq_comp, hk, map_zero]
    rw [← mulVec_mulVec, ← mulVec_mulVec,
      fuMielkeAvg_mulVec_of_mem_maxGenEigenspace hT hNv,
      fuMielkeAvg_mulVec_of_mem_maxGenEigenspace hT hv, mulVec_smul]
  ext a b
  have hab := congrArg (fun M : Matrix (n ⊕ n) (n ⊕ n) ℂ ↦ M a b) hC
  have hmap : ((fuMielkeAvg X Y Z * strohMatrix X Y Z).map Complex.ofReal) a b =
      ((strohMatrix X Y Z * fuMielkeAvg X Y Z).map Complex.ofReal) a b := by
    rw [map_ofReal_mul, map_ofReal_mul]
    exact hab
  exact Complex.ofReal_injective hmap

/-- The Barnett–Lothe matrix `H` is symmetric positive definite. -/
theorem fuMielkeH_posDef {X Y Z : Matrix n n ℝ}
    (hT : ∀ θ : ℝ, (strohFamilyT X Y Z θ).PosDef) :
    (fuMielkeH X Y Z).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [isHermitian_iff_isSymm]
    ext i j
    simp only [transpose_apply, fuMielkeH_apply]
    have hsymm : ∀ θ, (strohFamilyT X Y Z θ)⁻¹ j i = (strohFamilyT X Y Z θ)⁻¹ i j := fun θ ↦
      congrFun (congrFun (isHermitian_iff_isSymm.mp (hT θ).inv.isHermitian).eq i) j
    simp_rw [hsymm]
  · intro w hw
    have hquad : star w ⬝ᵥ (fuMielkeH X Y Z *ᵥ w) =
        Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, star w ⬝ᵥ ((strohFamilyT X Y Z θ)⁻¹ *ᵥ w) := by
      have hTinv := continuous_strohFamilyT_inv hT
      have hterm : ∀ i j : n, IntervalIntegrable
          (fun θ ↦ w i * ((strohFamilyT X Y Z θ)⁻¹ i j * w j))
          MeasureTheory.volume 0 Real.pi := fun i j ↦ by
        have hc : Continuous (fun θ ↦ (strohFamilyT X Y Z θ)⁻¹ i j) :=
          (continuous_apply j).comp ((continuous_apply i).comp hTinv)
        exact (continuous_const.mul (hc.mul continuous_const)).intervalIntegrable 0 Real.pi
      simp only [dotProduct, mulVec, star_trivial, fuMielkeH_apply, Finset.mul_sum]
      rw [intervalIntegral.integral_finsetSum fun i _ ↦
        (continuous_finsetSum _ fun j _ ↦ by
          have hc : Continuous (fun θ ↦ (strohFamilyT X Y Z θ)⁻¹ i j) :=
            (continuous_apply j).comp ((continuous_apply i).comp hTinv)
          exact continuous_const.mul (hc.mul continuous_const)).intervalIntegrable 0 Real.pi]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum fun j _ ↦ hterm i j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
      ring
    rw [hquad]
    have hcont : Continuous (fun θ ↦ star w ⬝ᵥ ((strohFamilyT X Y Z θ)⁻¹ *ᵥ w)) := by
      have hTinv := continuous_strohFamilyT_inv hT
      simp only [dotProduct, mulVec, star_trivial]
      refine continuous_finsetSum _ fun i _ ↦ continuous_const.mul ?_
      refine continuous_finsetSum _ fun j _ ↦ ?_
      exact ((continuous_apply j).comp ((continuous_apply i).comp hTinv)).mul continuous_const
    have hint_pos : 0 < ∫ θ in (0 : ℝ)..Real.pi, star w ⬝ᵥ ((strohFamilyT X Y Z θ)⁻¹ *ᵥ w) :=
      intervalIntegral.integral_pos Real.pi_pos hcont.continuousOn
        (fun θ _ ↦ ((hT θ).inv.dotProduct_mulVec_pos hw).le)
        ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, (hT 0).inv.dotProduct_mulVec_pos hw⟩
    exact mul_pos (inv_pos.mpr Real.pi_pos) hint_pos

/-- `H⁻¹ S` is skew-symmetric. -/
theorem fuMielkeH_inv_mul_fuMielkeS_skew {X Y Z : Matrix n n ℝ}
    (hT : ∀ θ : ℝ, (strohFamilyT X Y Z θ).PosDef) :
    ((fuMielkeH X Y Z)⁻¹ * fuMielkeS X Y Z)ᵀ =
      -((fuMielkeH X Y Z)⁻¹ * fuMielkeS X Y Z) := by
  have hH := fuMielkeH_posDef hT
  have hHinv_symm : ((fuMielkeH X Y Z)⁻¹)ᵀ = (fuMielkeH X Y Z)⁻¹ :=
    (isHermitian_iff_isSymm.mp hH.inv.isHermitian).eq
  have hHinvH : (fuMielkeH X Y Z)⁻¹ * fuMielkeH X Y Z = 1 := inv_mul_of_posDef hH
  have hHHinv : fuMielkeH X Y Z * (fuMielkeH X Y Z)⁻¹ = 1 := mul_inv_of_posDef hH
  have hsq := fuMielkeAvg_sq hT
  have h12 : fuMielkeS X Y Z * fuMielkeH X Y Z +
      fuMielkeH X Y Z * (fuMielkeS X Y Z)ᵀ = 0 := by
    rw [fuMielkeAvg_def, ← fromBlocks_one, fromBlocks_neg, fromBlocks_multiply, neg_zero] at hsq
    simpa only [toBlocks_fromBlocks₁₂] using congrArg Matrix.toBlocks₁₂ hsq
  have h12' : fuMielkeH X Y Z * (fuMielkeS X Y Z)ᵀ =
      -(fuMielkeS X Y Z * fuMielkeH X Y Z) := eq_neg_of_add_eq_zero_right h12
  rw [transpose_mul, hHinv_symm]
  calc (fuMielkeS X Y Z)ᵀ * (fuMielkeH X Y Z)⁻¹
      = ((fuMielkeH X Y Z)⁻¹ * fuMielkeH X Y Z) *
          (fuMielkeS X Y Z)ᵀ * (fuMielkeH X Y Z)⁻¹ := by rw [hHinvH, one_mul]
    _ = (fuMielkeH X Y Z)⁻¹ *
          (fuMielkeH X Y Z * (fuMielkeS X Y Z)ᵀ) * (fuMielkeH X Y Z)⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = (fuMielkeH X Y Z)⁻¹ *
          (-(fuMielkeS X Y Z * fuMielkeH X Y Z)) * (fuMielkeH X Y Z)⁻¹ := by
        rw [h12']
    _ = -((fuMielkeH X Y Z)⁻¹ * fuMielkeS X Y Z *
          (fuMielkeH X Y Z * (fuMielkeH X Y Z)⁻¹)) := by
        simp only [mul_neg, neg_mul, Matrix.mul_assoc]
    _ = -((fuMielkeH X Y Z)⁻¹ * fuMielkeS X Y Z) := by rw [hHHinv, mul_one]

/-- The complex surface impedance matrix `M = H⁻¹ + i H⁻¹ S` is Hermitian. -/
theorem surfaceImpedanceMatrix_isHermitian {X Y Z : Matrix n n ℝ}
    (hT : ∀ θ : ℝ, (strohFamilyT X Y Z θ).PosDef) :
    (surfaceImpedanceMatrix X Y Z).IsHermitian := by
  have hH := fuMielkeH_posDef hT
  have hHinv_symm : ((fuMielkeH X Y Z)⁻¹)ᵀ = (fuMielkeH X Y Z)⁻¹ :=
    (isHermitian_iff_isSymm.mp hH.inv.isHermitian).eq
  have hskew := fuMielkeH_inv_mul_fuMielkeS_skew hT
  change (surfaceImpedanceMatrix X Y Z)ᴴ = surfaceImpedanceMatrix X Y Z
  ext i j
  simp only [surfaceImpedanceMatrix_def, conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
    Complex.conj_I]
  have h1 : (fuMielkeH X Y Z)⁻¹ j i = (fuMielkeH X Y Z)⁻¹ i j :=
    congrFun (congrFun hHinv_symm i) j
  have h2 : ((fuMielkeH X Y Z)⁻¹ * fuMielkeS X Y Z) j i =
      -(((fuMielkeH X Y Z)⁻¹ * fuMielkeS X Y Z) i j) :=
    congrFun (congrFun hskew i) j
  rw [h1, h2, Complex.ofReal_neg]
  ring

/-- The real quadratic form `wᵀ (Re M) w = wᵀ H⁻¹ w` is strictly positive for nonzero real `w`. -/
theorem surfaceImpedanceMatrix_real_quad_pos {X Y Z : Matrix n n ℝ}
    (hT : ∀ θ : ℝ, (strohFamilyT X Y Z θ).PosDef) {w : n → ℝ} (hw : w ≠ 0) :
    0 < (star (Complex.ofReal ∘ w) ⬝ᵥ
      (surfaceImpedanceMatrix X Y Z *ᵥ (Complex.ofReal ∘ w))).re := by
  have hH := fuMielkeH_posDef hT
  have hre : (star (Complex.ofReal ∘ w) ⬝ᵥ
      (surfaceImpedanceMatrix X Y Z *ᵥ (Complex.ofReal ∘ w))).re =
      star w ⬝ᵥ ((fuMielkeH X Y Z)⁻¹ *ᵥ w) := by
    simp only [dotProduct, mulVec, Function.comp_apply, Pi.star_apply, Complex.star_def,
      Complex.conj_ofReal, surfaceImpedanceMatrix_def, Matrix.add_apply, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul, star_trivial, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re, Complex.I_re,
      Complex.I_im, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hre]
  exact hH.inv.dotProduct_mulVec_pos hw

/-- The real part of the trace of `M` is nonnegative. -/
theorem surfaceImpedanceMatrix_trace_re_nonneg {X Y Z : Matrix n n ℝ}
    (hT : ∀ θ : ℝ, (strohFamilyT X Y Z θ).PosDef) :
    0 ≤ (surfaceImpedanceMatrix X Y Z).trace.re := by
  have hH := fuMielkeH_posDef hT
  have htr : (surfaceImpedanceMatrix X Y Z).trace.re = (fuMielkeH X Y Z)⁻¹.trace := by
    simp [Matrix.trace, Matrix.diag, surfaceImpedanceMatrix_def, Complex.re_sum]
  rw [htr]
  exact Finset.sum_nonneg fun i _ ↦ hH.inv.posSemidef.diag_nonneg

end SpectralAction

/-! ### Fu–Mielke Algebraic Riccati and Quadratic Eigenvalue Existence and Uniqueness -/

section Riccati

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma fuMielkeAvg_mulVec_eq_I_iff {X Y Z : Matrix n n ℝ}
    (hT : ∀ θ : ℝ, (strohFamilyT X Y Z θ).PosDef) (u v : n → ℂ) :
    (fuMielkeAvg X Y Z).map Complex.ofReal *ᵥ Sum.elim u v = Complex.I • Sum.elim u v ↔
      v = Complex.I • (surfaceImpedanceMatrix X Y Z *ᵥ u) := by
  set H := fuMielkeH X Y Z
  set S := fuMielkeS X Y Z
  set L := fuMielkeL X Y Z
  set Hℂ := H.map Complex.ofReal
  set Sℂ := S.map Complex.ofReal
  set Lℂ := L.map Complex.ofReal
  set Hinvℂ := (H⁻¹).map Complex.ofReal
  set M := surfaceImpedanceMatrix X Y Z
  have hH := fuMielkeH_posDef hT
  have hHHinv : Hℂ * Hinvℂ = 1 := by
    rw [← map_ofReal_mul, mul_inv_of_posDef hH, map_ofReal_one]
  have hHinvH : Hinvℂ * Hℂ = 1 := by
    rw [← map_ofReal_mul, inv_mul_of_posDef hH, map_ofReal_one]
  have hM_eq : M = Hinvℂ + Complex.I • (Hinvℂ * Sℂ) := by
    dsimp only [M, Hinvℂ, Sℂ, H, S]
    rw [surfaceImpedanceMatrix_def, map_ofReal_mul]
  have hHM : Hℂ * M = 1 + Complex.I • Sℂ := by
    rw [hM_eq, mul_add, mul_smul_comm, ← Matrix.mul_assoc, hHHinv, one_mul]
  have hNbar_eq : (fuMielkeAvg X Y Z).map Complex.ofReal =
      Matrix.fromBlocks Sℂ Hℂ (-Lℂ) Sℂᵀ := by
    ext a b
    cases a <;> cases b <;> simp [fuMielkeAvg_def, Sℂ, Hℂ, Lℂ, S, H, L]
  constructor
  · intro h
    have htop : Sℂ *ᵥ u + Hℂ *ᵥ v = Complex.I • u := by
      ext i
      have hi := congrFun h (Sum.inl i)
      simpa only [hNbar_eq, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
        Sum.elim_inl, Pi.smul_apply] using hi
    have hHv : Hℂ *ᵥ v = Complex.I • u - Sℂ *ᵥ u := eq_sub_of_add_eq' htop
    calc v = (Hinvℂ * Hℂ) *ᵥ v := by rw [hHinvH, one_mulVec]
      _ = Hinvℂ *ᵥ (Complex.I • u - Sℂ *ᵥ u) := by rw [← mulVec_mulVec, hHv]
      _ = Complex.I • (Hinvℂ *ᵥ u) - (Hinvℂ * Sℂ) *ᵥ u := by
          rw [mulVec_sub, mulVec_smul, mulVec_mulVec]
      _ = Complex.I • (M *ᵥ u) := by
          rw [hM_eq, add_mulVec, smul_mulVec, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul,
            sub_eq_add_neg]
  · intro hv
    subst hv
    have hsq := fuMielkeAvg_sq hT
    rw [fuMielkeAvg_def, ← fromBlocks_one, fromBlocks_neg, fromBlocks_multiply, neg_zero] at hsq
    have h11 : S * S - H * L = -1 := by
      simpa only [S, H, L, toBlocks_fromBlocks₁₁, mul_neg, ← sub_eq_add_neg] using
        congrArg Matrix.toBlocks₁₁ hsq
    have h12 : S * H + H * Sᵀ = 0 := by
      simpa only [S, H, toBlocks_fromBlocks₁₂] using congrArg Matrix.toBlocks₁₂ hsq
    have hHLℂ : Hℂ * Lℂ = 1 + Sℂ * Sℂ := by
      have hR : H * L = 1 + S * S := by
        have := congrArg (fun A ↦ A + H * L + 1) h11
        abel_nf at this ⊢; exact this.symm
      dsimp only [Hℂ, Lℂ, Sℂ]
      rw [← map_ofReal_mul, hR, map_ofReal_add, map_ofReal_one, map_ofReal_mul]
    have hHStℂ : Hℂ * Sℂᵀ = -(Sℂ * Hℂ) := by
      have hR : H * Sᵀ = -(S * H) := eq_neg_of_add_eq_zero_right h12
      have hSt : Sℂᵀ = (Sᵀ).map Complex.ofReal := by ext i j; rfl
      rw [hSt]
      dsimp only [Hℂ, Sℂ]
      rw [← map_ofReal_mul, hR, map_ofReal_neg, map_ofReal_mul]
    have htop_mat : Sℂ + Complex.I • (Hℂ * M) = Complex.I • 1 := by
      rw [hHM, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
      abel
    have hbot_mat : -Lℂ + Complex.I • (Sℂᵀ * M) = -M := by
      have hHbot : Hℂ * (-Lℂ + Complex.I • (Sℂᵀ * M)) = Hℂ * (-M) := by
        rw [mul_add, mul_neg, mul_smul_comm, ← Matrix.mul_assoc, hHLℂ, hHStℂ,
          neg_mul, Matrix.mul_assoc Sℂ Hℂ M, hHM, mul_add, mul_one, mul_smul_comm,
          smul_neg, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, mul_neg, hHM]
        abel
      calc -Lℂ + Complex.I • (Sℂᵀ * M)
          = (Hinvℂ * Hℂ) * (-Lℂ + Complex.I • (Sℂᵀ * M)) := by rw [hHinvH, one_mul]
        _ = Hinvℂ * (Hℂ * (-M)) := by rw [Matrix.mul_assoc, hHbot]
        _ = (Hinvℂ * Hℂ) * (-M) := by rw [Matrix.mul_assoc]
        _ = -M := by rw [hHinvH, one_mul]
    rw [hNbar_eq, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    ext a
    cases a with
    | inl i =>
      have htop_vec : Sℂ *ᵥ u + Hℂ *ᵥ (Complex.I • (M *ᵥ u)) = Complex.I • u := by
        calc Sℂ *ᵥ u + Hℂ *ᵥ (Complex.I • (M *ᵥ u))
            = (Sℂ + Complex.I • (Hℂ * M)) *ᵥ u := by
              rw [add_mulVec, smul_mulVec, mulVec_smul, mulVec_mulVec]
          _ = (Complex.I • (1 : Matrix n n ℂ)) *ᵥ u := by rw [htop_mat]
          _ = Complex.I • u := by rw [smul_mulVec, one_mulVec]
      simpa only [Sum.elim_inl, Pi.smul_apply] using congrFun htop_vec i
    | inr i =>
      have hbot_vec : (-Lℂ) *ᵥ u + Sℂᵀ *ᵥ (Complex.I • (M *ᵥ u)) =
          Complex.I • (Complex.I • (M *ᵥ u)) := by
        calc (-Lℂ) *ᵥ u + Sℂᵀ *ᵥ (Complex.I • (M *ᵥ u))
            = (-Lℂ + Complex.I • (Sℂᵀ * M)) *ᵥ u := by
              rw [add_mulVec, smul_mulVec, mulVec_smul, mulVec_mulVec]
          _ = (-M) *ᵥ u := by rw [hbot_mat]
          _ = Complex.I • (Complex.I • (M *ᵥ u)) := by
              rw [smul_smul, Complex.I_mul_I, neg_one_smul, neg_mulVec]
      simpa only [Sum.elim_inr, Pi.smul_apply] using congrFun hbot_vec i

/-- The surface impedance matrix `M` solves the complex algebraic Riccati equation
`(M - i Z) X⁻¹ (M + i Zᵀ) - Y = 0`. -/
theorem surfaceImpedanceMatrix_riccati {X Y Z : Matrix n n ℝ}
    (hT : ∀ θ : ℝ, (strohFamilyT X Y Z θ).PosDef) :
    (surfaceImpedanceMatrix X Y Z - Complex.I • Z.map Complex.ofReal) *
        (X⁻¹).map Complex.ofReal *
        (surfaceImpedanceMatrix X Y Z + Complex.I • (Zᵀ).map Complex.ofReal) -
      Y.map Complex.ofReal = 0 := by
  set M := surfaceImpedanceMatrix X Y Z
  set E := surfaceDecayMatrix X Y Z
  set Xinvℂ := (X⁻¹).map Complex.ofReal
  set Yℂ := Y.map Complex.ofReal
  set Zℂ := Z.map Complex.ofReal
  set ZTℂ := (Zᵀ).map Complex.ofReal
  set N₀ := (strohMatrix X Y Z).map Complex.ofReal
  set Nbar := (fuMielkeAvg X Y Z).map Complex.ofReal
  have hcomm : Nbar * N₀ = N₀ * Nbar := by
    dsimp only [Nbar, N₀]
    rw [← map_ofReal_mul, fuMielkeAvg_commute_strohMatrix hT, map_ofReal_mul]
  have hN₀_eq : N₀ = Matrix.fromBlocks (-(Xinvℂ * ZTℂ)) Xinvℂ
      (Zℂ * Xinvℂ * ZTℂ - Yℂ) (-(Zℂ * Xinvℂ)) := by
    dsimp only [N₀, Xinvℂ, Yℂ, Zℂ, ZTℂ]
    rw [strohMatrix_def, fromBlocks_map, map_ofReal_neg, map_ofReal_neg, map_ofReal_sub,
      map_ofReal_mul, map_ofReal_mul, map_ofReal_mul]
  have htop_eq : ∀ u : n → ℂ,
      (-(Xinvℂ * ZTℂ)) *ᵥ u + Xinvℂ *ᵥ (Complex.I • (M *ᵥ u)) = Complex.I • (E *ᵥ u) := fun u ↦ by
    have hE : Complex.I • E = Complex.I • (Xinvℂ * M) - Xinvℂ * ZTℂ := by
      simp only [E, surfaceDecayMatrix_def, Xinvℂ, ZTℂ, M, mul_add, mul_smul_comm, smul_add,
        smul_smul, Complex.I_mul_I, neg_one_smul, sub_eq_add_neg]
    calc (-(Xinvℂ * ZTℂ)) *ᵥ u + Xinvℂ *ᵥ (Complex.I • (M *ᵥ u))
        = (Complex.I • (Xinvℂ * M) - Xinvℂ * ZTℂ) *ᵥ u := by
          rw [sub_mulVec, smul_mulVec, mulVec_smul, mulVec_mulVec, neg_mulVec]
          abel
      _ = (Complex.I • E) *ᵥ u := by rw [hE]
      _ = Complex.I • (E *ᵥ u) := smul_mulVec _ _ _
  have hbot_vec : ∀ u : n → ℂ,
      (Zℂ * Xinvℂ * ZTℂ - Yℂ) *ᵥ u + (-(Zℂ * Xinvℂ)) *ᵥ (Complex.I • (M *ᵥ u)) =
        Complex.I • (M *ᵥ (Complex.I • (E *ᵥ u))) := by
    intro u
    have h1 : Nbar *ᵥ Sum.elim u (Complex.I • (M *ᵥ u)) =
        Complex.I • Sum.elim u (Complex.I • (M *ᵥ u)) :=
      (fuMielkeAvg_mulVec_eq_I_iff hT u (Complex.I • (M *ᵥ u))).mpr rfl
    have h2 : Nbar *ᵥ (N₀ *ᵥ Sum.elim u (Complex.I • (M *ᵥ u))) =
        Complex.I • (N₀ *ᵥ Sum.elim u (Complex.I • (M *ᵥ u))) := by
      rw [mulVec_mulVec, hcomm, ← mulVec_mulVec, h1, mulVec_smul]
    have h3 : N₀ *ᵥ Sum.elim u (Complex.I • (M *ᵥ u)) =
        Sum.elim (Complex.I • (E *ᵥ u))
          ((Zℂ * Xinvℂ * ZTℂ - Yℂ) *ᵥ u + (-(Zℂ * Xinvℂ)) *ᵥ (Complex.I • (M *ᵥ u))) := by
      rw [hN₀_eq, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, htop_eq u]
    rw [h3] at h2
    exact (fuMielkeAvg_mulVec_eq_I_iff hT _ _).mp h2
  have hbot_mat : Zℂ * Xinvℂ * ZTℂ - Yℂ - Complex.I • (Zℂ * Xinvℂ * M) = -(M * E) := by
    apply Matrix.mulVecLin_injective
    refine LinearMap.ext fun u ↦ ?_
    ext i
    have hu := congrFun (hbot_vec u) i
    have hlhs : ((Zℂ * Xinvℂ * ZTℂ - Yℂ - Complex.I • (Zℂ * Xinvℂ * M)) *ᵥ u) i =
        ((Zℂ * Xinvℂ * ZTℂ - Yℂ) *ᵥ u + (-(Zℂ * Xinvℂ)) *ᵥ (Complex.I • (M *ᵥ u))) i := by
      rw [sub_mulVec, sub_mulVec, smul_mulVec, mulVec_smul, neg_mulVec, mulVec_mulVec]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hrhs : ((-(M * E)) *ᵥ u) i = (Complex.I • (M *ᵥ (Complex.I • (E *ᵥ u)))) i := by
      simp only [neg_mulVec, mulVec_mulVec, mulVec_smul, smul_smul, Complex.I_mul_I,
        neg_one_smul]
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hlhs, hrhs, hu]
  have hric : M * E - Complex.I • (Zℂ * Xinvℂ * M) + Zℂ * Xinvℂ * ZTℂ - Yℂ = 0 := by
    have := congrArg (fun A ↦ M * E + A) hbot_mat
    abel_nf at this ⊢
    exact this
  calc (M - Complex.I • Zℂ) * Xinvℂ * (M + Complex.I • ZTℂ) - Yℂ
      = M * (Xinvℂ * (M + Complex.I • ZTℂ)) -
          Complex.I • (Zℂ * Xinvℂ * (M + Complex.I • ZTℂ)) - Yℂ := by
        simp only [sub_mul, smul_mul_assoc, Matrix.mul_assoc]
    _ = M * E - Complex.I • (Zℂ * Xinvℂ * M) + Zℂ * Xinvℂ * ZTℂ - Yℂ := by
        simp only [E, surfaceDecayMatrix_def, M, Xinvℂ, ZTℂ, mul_add, mul_smul_comm, smul_add,
          smul_smul, Complex.I_mul_I, neg_one_smul]
        abel
    _ = 0 := hric

/-- The surface decay matrix `E = X⁻¹ (M + i Zᵀ)` solves the quadratic eigenvalue equation
`X E² - i (Z + Zᵀ) E - Y = 0`. -/
theorem surfaceDecayMatrix_quad_eq {X Y Z : Matrix n n ℝ}
    (hT : ∀ θ : ℝ, (strohFamilyT X Y Z θ).PosDef) :
    X.map Complex.ofReal * surfaceDecayMatrix X Y Z ^ 2 -
        Complex.I • (Z + Zᵀ).map Complex.ofReal * surfaceDecayMatrix X Y Z -
      Y.map Complex.ofReal = 0 := by
  have hXpos : X.PosDef := by simpa using hT 0
  have hXXinv : X.map Complex.ofReal * (X⁻¹).map Complex.ofReal = 1 := by
    rw [← map_ofReal_mul, mul_inv_of_posDef hXpos, map_ofReal_one]
  have hXE : X.map Complex.ofReal * surfaceDecayMatrix X Y Z =
      surfaceImpedanceMatrix X Y Z + Complex.I • (Zᵀ).map Complex.ofReal := by
    rw [surfaceDecayMatrix_def, ← Matrix.mul_assoc, hXXinv, one_mul]
  have hM : surfaceImpedanceMatrix X Y Z =
      X.map Complex.ofReal * surfaceDecayMatrix X Y Z - Complex.I • (Zᵀ).map Complex.ofReal :=
    eq_sub_of_add_eq hXE.symm
  have hric := surfaceImpedanceMatrix_riccati hT
  calc X.map Complex.ofReal * surfaceDecayMatrix X Y Z ^ 2 -
          Complex.I • (Z + Zᵀ).map Complex.ofReal * surfaceDecayMatrix X Y Z -
        Y.map Complex.ofReal
      = (X.map Complex.ofReal * surfaceDecayMatrix X Y Z -
          Complex.I • (Zᵀ).map Complex.ofReal - Complex.I • Z.map Complex.ofReal) *
          surfaceDecayMatrix X Y Z - Y.map Complex.ofReal := by
        simp only [sq, map_ofReal_add, smul_add, sub_mul, add_mul, smul_mul_assoc,
          Matrix.mul_assoc]
        abel
    _ = (surfaceImpedanceMatrix X Y Z - Complex.I • Z.map Complex.ofReal) *
          (X⁻¹).map Complex.ofReal *
          (surfaceImpedanceMatrix X Y Z + Complex.I • (Zᵀ).map Complex.ofReal) -
        Y.map Complex.ofReal := by
        rw [← hM, surfaceDecayMatrix_def, Matrix.mul_assoc]
    _ = 0 := hric

/-- Every eigenvalue of `surfaceDecayMatrix X Y Z` has strictly positive real part. -/
theorem surfaceDecayMatrix_spectrum_re_pos {X Y Z : Matrix n n ℝ}
    (hT : ∀ θ : ℝ, (strohFamilyT X Y Z θ).PosDef)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (surfaceDecayMatrix X Y Z)) :
    0 < μ.re := by
  set M := surfaceImpedanceMatrix X Y Z
  set E := surfaceDecayMatrix X Y Z
  set N₀ := (strohMatrix X Y Z).map Complex.ofReal
  set Nbar := (fuMielkeAvg X Y Z).map Complex.ofReal
  have hnotinj : ¬ Function.Injective (μ • (1 : Matrix n n ℂ) - E).mulVec := by
    rw [Matrix.mulVec_injective_iff_isUnit, ← Algebra.algebraMap_eq_smul_one]
    exact spectrum.mem_iff.mp hμ
  obtain ⟨u₁, u₂, hu_eq, hu_ne⟩ := Function.not_injective_iff.mp hnotinj
  set u := u₁ - u₂
  have hu0 : u ≠ 0 := sub_ne_zero.mpr hu_ne
  have hEu : E *ᵥ u = μ • u := by
    have h0 : (μ • (1 : Matrix n n ℂ) - E) *ᵥ u = 0 := by
      simp [u, mulVec_sub, hu_eq]
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at h0
    exact h0.symm
  set w : (n ⊕ n) → ℂ := Sum.elim u (Complex.I • (M *ᵥ u))
  have hw0 : w ≠ 0 := by
    intro hw
    apply hu0
    ext i
    simpa [w] using congrFun hw (Sum.inl i)
  have hNbar_w : Nbar *ᵥ w = Complex.I • w :=
    (fuMielkeAvg_mulVec_eq_I_iff hT u (Complex.I • (M *ᵥ u))).mpr rfl
  have hcomm : Nbar * N₀ = N₀ * Nbar := by
    dsimp only [Nbar, N₀]
    rw [← map_ofReal_mul, fuMielkeAvg_commute_strohMatrix hT, map_ofReal_mul]
  have hN₀w : N₀ *ᵥ w = (Complex.I * μ) • w := by
    have hN₀_eq : N₀ = Matrix.fromBlocks (-((X⁻¹).map Complex.ofReal * (Zᵀ).map Complex.ofReal))
        ((X⁻¹).map Complex.ofReal)
        (Z.map Complex.ofReal * (X⁻¹).map Complex.ofReal * (Zᵀ).map Complex.ofReal -
          Y.map Complex.ofReal)
        (-(Z.map Complex.ofReal * (X⁻¹).map Complex.ofReal)) := by
      dsimp only [N₀]
      rw [strohMatrix_def, fromBlocks_map, map_ofReal_neg, map_ofReal_neg, map_ofReal_sub,
        map_ofReal_mul, map_ofReal_mul, map_ofReal_mul]
    have htop : (-((X⁻¹).map Complex.ofReal * (Zᵀ).map Complex.ofReal)) *ᵥ u +
        (X⁻¹).map Complex.ofReal *ᵥ (Complex.I • (M *ᵥ u)) = (Complex.I * μ) • u := by
      have hE : Complex.I • E = Complex.I • ((X⁻¹).map Complex.ofReal * M) -
          (X⁻¹).map Complex.ofReal * (Zᵀ).map Complex.ofReal := by
        simp only [E, surfaceDecayMatrix_def, M, mul_add, mul_smul_comm, smul_add, smul_smul,
          Complex.I_mul_I, neg_one_smul, sub_eq_add_neg]
      calc (-((X⁻¹).map Complex.ofReal * (Zᵀ).map Complex.ofReal)) *ᵥ u +
            (X⁻¹).map Complex.ofReal *ᵥ (Complex.I • (M *ᵥ u))
          = (Complex.I • E) *ᵥ u := by
            rw [hE, sub_mulVec, smul_mulVec, mulVec_smul, mulVec_mulVec, neg_mulVec]; abel
        _ = (Complex.I * μ) • u := by rw [smul_mulVec, hEu, smul_smul]
    have h2 : Nbar *ᵥ (N₀ *ᵥ w) = Complex.I • (N₀ *ᵥ w) := by
      rw [mulVec_mulVec, hcomm, ← mulVec_mulVec, hNbar_w, mulVec_smul]
    have h3 : N₀ *ᵥ w = Sum.elim ((Complex.I * μ) • u)
        ((Z.map Complex.ofReal * (X⁻¹).map Complex.ofReal * (Zᵀ).map Complex.ofReal -
          Y.map Complex.ofReal) *ᵥ u +
          (-(Z.map Complex.ofReal * (X⁻¹).map Complex.ofReal)) *ᵥ (Complex.I • (M *ᵥ u))) := by
      rw [hN₀_eq, fromBlocks_mulVec]
      dsimp only [w]
      rw [Sum.elim_comp_inl, Sum.elim_comp_inr, htop]
    rw [h3] at h2
    have hbot := (fuMielkeAvg_mulVec_eq_I_iff hT _ _).mp h2
    rw [h3, hbot]
    ext a
    cases a with
    | inl i => simp [w]
    | inr i =>
      dsimp only [w, M]
      simp only [Sum.elim_inr, mulVec_smul, Pi.smul_apply, smul_eq_mul]
      ring
  have hw_mem : w ∈ Module.End.maxGenEigenspace (Matrix.mulVecLin N₀) (Complex.I * μ) := by
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨1, ?_⟩
    simp [hN₀w]
  have hact := fuMielkeAvg_mulVec_of_mem_maxGenEigenspace hT hw_mem
  have heq : (if 0 < (Complex.I * μ).im then Complex.I else -Complex.I) • w = Complex.I • w :=
    hact.symm.trans hNbar_w
  have hscalar : (if 0 < (Complex.I * μ).im then Complex.I else -Complex.I) = Complex.I := by
    by_contra hne
    have h0 : ((if 0 < (Complex.I * μ).im then Complex.I else -Complex.I) - Complex.I) • w = 0 := by
      rw [sub_smul, heq, sub_self]
    exact hw0 ((smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne))
  by_contra hle
  have him : (Complex.I * μ).im = μ.re := by simp
  rw [him, ite_eq_right_iff.mpr fun h ↦ (hle h).elim] at hscalar
  have hbad := congrArg Complex.im hscalar
  simp only [Complex.neg_im, Complex.I_im] at hbad
  linarith

/-- Uniqueness of the stabilizing solution to the quadratic eigenvalue equation
`X E² - i (Z + Zᵀ) E - Y = 0` with `Re(spec(E)) > 0`. -/
theorem surfaceDecayMatrix_unique {X Y Z : Matrix n n ℝ}
    (hT : ∀ θ : ℝ, (strohFamilyT X Y Z θ).PosDef)
    {E : Matrix n n ℂ}
    (hEq : X.map Complex.ofReal * E ^ 2 -
        Complex.I • (Z + Zᵀ).map Complex.ofReal * E - Y.map Complex.ofReal = 0)
    (hSpec : ∀ μ ∈ spectrum ℂ E, 0 < μ.re) :
    E = surfaceDecayMatrix X Y Z := by
  have hXpos : X.PosDef := by simpa using hT 0
  have hXinvX : (X⁻¹).map Complex.ofReal * X.map Complex.ofReal = 1 := by
    rw [← map_ofReal_mul, inv_mul_of_posDef hXpos, map_ofReal_one]
  set Xℂ := X.map Complex.ofReal
  set Xinvℂ := (X⁻¹).map Complex.ofReal
  set Yℂ := Y.map Complex.ofReal
  set Zℂ := Z.map Complex.ofReal
  set ZTℂ := (Zᵀ).map Complex.ofReal
  set M' := Xℂ * E - Complex.I • ZTℂ
  set N₀ := (strohMatrix X Y Z).map Complex.ofReal
  set Nbar := (fuMielkeAvg X Y Z).map Complex.ofReal
  have hE_of_M' : Xinvℂ * (M' + Complex.I • ZTℂ) = E := by
    simp only [M', sub_add_cancel, ← Matrix.mul_assoc, hXinvX, one_mul]
  let Φ : (n → ℂ) →ₗ[ℂ] ((n ⊕ n) → ℂ) :=
    { toFun := fun u ↦ Sum.elim u (Complex.I • (M' *ᵥ u))
      map_add' := fun u₁ u₂ ↦ by ext a; cases a <;> simp [mulVec_add]
      map_smul' := fun c u ↦ by
        ext a; cases a <;> simp [mulVec_smul, smul_smul, mul_assoc, mul_comm] }
  have hN₀Φ : ∀ u : n → ℂ, N₀ *ᵥ Φ u = Φ ((Complex.I • E) *ᵥ u) := by
    intro u
    have hN₀_eq : N₀ = Matrix.fromBlocks (-(Xinvℂ * ZTℂ)) Xinvℂ
        (Zℂ * Xinvℂ * ZTℂ - Yℂ) (-(Zℂ * Xinvℂ)) := by
      dsimp only [N₀, Xinvℂ, Yℂ, Zℂ, ZTℂ]
      rw [strohMatrix_def, fromBlocks_map, map_ofReal_neg, map_ofReal_neg, map_ofReal_sub,
        map_ofReal_mul, map_ofReal_mul, map_ofReal_mul]
    have htop_mat : -(Xinvℂ * ZTℂ) + Complex.I • (Xinvℂ * M') = Complex.I • E := by
      rw [← hE_of_M', mul_add, mul_smul_comm, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
      abel
    have hbot_mat : (Zℂ * Xinvℂ * ZTℂ - Yℂ) - Complex.I • (Zℂ * Xinvℂ * M') = -(M' * E) := by
      have h1 : Zℂ * Xinvℂ * M' = Zℂ * E - Complex.I • (Zℂ * Xinvℂ * ZTℂ) := by
        simp only [M', mul_sub, mul_smul_comm, Matrix.mul_assoc, ← Matrix.mul_assoc Xinvℂ Xℂ E,
          hXinvX, one_mul]
      have h2 : M' * E = Xℂ * E ^ 2 - Complex.I • (ZTℂ * E) := by
        simp only [M', sq, sub_mul, smul_mul_assoc, Matrix.mul_assoc]
      have h3 : Xℂ * E ^ 2 - Complex.I • (Zℂ * E) - Complex.I • (ZTℂ * E) - Yℂ = 0 := by
        simpa only [Xℂ, Yℂ, Zℂ, ZTℂ, map_ofReal_add, smul_add, add_mul, smul_mul_assoc,
          sub_add_eq_sub_sub] using hEq
      have h4 : Yℂ = Xℂ * E ^ 2 - Complex.I • (Zℂ * E) - Complex.I • (ZTℂ * E) :=
        (sub_eq_zero.mp h3).symm
      rw [h1, h2, h4, smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul]
      abel
    rw [hN₀_eq]
    change Matrix.fromBlocks (-(Xinvℂ * ZTℂ)) Xinvℂ (Zℂ * Xinvℂ * ZTℂ - Yℂ) (-(Zℂ * Xinvℂ)) *ᵥ
        Sum.elim u (Complex.I • (M' *ᵥ u)) =
      Sum.elim ((Complex.I • E) *ᵥ u) (Complex.I • (M' *ᵥ ((Complex.I • E) *ᵥ u)))
    rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    congr 1
    · calc (-(Xinvℂ * ZTℂ)) *ᵥ u + Xinvℂ *ᵥ (Complex.I • (M' *ᵥ u))
          = (-(Xinvℂ * ZTℂ) + Complex.I • (Xinvℂ * M')) *ᵥ u := by
            rw [add_mulVec, smul_mulVec, mulVec_smul, mulVec_mulVec]
        _ = (Complex.I • E) *ᵥ u := by rw [htop_mat]
    · calc (Zℂ * Xinvℂ * ZTℂ - Yℂ) *ᵥ u + (-(Zℂ * Xinvℂ)) *ᵥ (Complex.I • (M' *ᵥ u))
          = ((Zℂ * Xinvℂ * ZTℂ - Yℂ) - Complex.I • (Zℂ * Xinvℂ * M')) *ᵥ u := by
            rw [mulVec_smul, neg_mulVec, smul_neg, sub_mulVec (Zℂ * Xinvℂ * ZTℂ - Yℂ),
              smul_mulVec, mulVec_mulVec, ← sub_eq_add_neg]
        _ = (-(M' * E)) *ᵥ u := by rw [hbot_mat]
        _ = Complex.I • (M' *ᵥ ((Complex.I • E) *ᵥ u)) := by
            rw [smul_mulVec, mulVec_smul, smul_smul, Complex.I_mul_I, neg_one_smul,
              neg_mulVec, mulVec_mulVec]
  have hpow : ∀ (μ : ℂ) (k : ℕ) (u : n → ℂ),
      ((Matrix.mulVecLin N₀ - (Complex.I * μ) • (1 : Module.End ℂ ((n ⊕ n) → ℂ))) ^ k) (Φ u) =
        Complex.I ^ k • Φ (((Matrix.mulVecLin E - μ • (1 : Module.End ℂ (n → ℂ))) ^ k) u) := by
    intro μ k
    induction k with
    | zero => intro u; simp
    | succ k ih =>
      intro u
      rw [pow_succ' _ k, mul_apply_eq_comp, ih, map_smul,
        pow_succ' (Matrix.mulVecLin E - μ • (1 : Module.End ℂ (n → ℂ))) k, mul_apply_eq_comp,
        pow_succ' Complex.I k, mul_comm Complex.I (Complex.I ^ k),
        mul_smul (Complex.I ^ k) Complex.I]
      congr 1
      set x := ((Matrix.mulVecLin E - μ • (1 : Module.End ℂ (n → ℂ))) ^ k) u
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
        Matrix.mulVecLin_apply, hN₀Φ, smul_mulVec, map_sub, map_smul, smul_sub, smul_smul]
  have hker : LinearMap.ker ((Matrix.mulVecLin Nbar - Complex.I • 1).comp Φ) = ⊤ := by
    rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top (Matrix.mulVecLin E)]
    refine iSup_le fun μ u hu ↦ ?_
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, Matrix.mulVecLin_apply, sub_eq_zero]
    by_cases hu0 : u = 0
    · simp [hu0]
    have hμ_spec : μ ∈ spectrum ℂ E := by
      rw [Module.End.mem_maxGenEigenspace] at hu
      obtain ⟨k, hk⟩ := hu
      rw [spectrum.mem_iff]
      intro hunit
      have hu_neg : IsUnit (E - μ • (1 : Matrix n n ℂ)) := by
        have h : E - μ • (1 : Matrix n n ℂ) = -(algebraMap ℂ (Matrix n n ℂ) μ - E) := by
          rw [Algebra.algebraMap_eq_smul_one]; abel
        rw [h]; exact hunit.neg
      have hpow_eq : ((Matrix.mulVecLin E - μ • (1 : Module.End ℂ (n → ℂ))) ^ k) u =
          ((E - μ • (1 : Matrix n n ℂ)) ^ k) *ᵥ u := by
        have hlin : Matrix.mulVecLin E - μ • (1 : Module.End ℂ (n → ℂ)) =
            Matrix.mulVecLin (E - μ • (1 : Matrix n n ℂ)) := by
          refine LinearMap.ext fun x ↦ ?_
          ext i; simp
        rw [hlin, ← Matrix.mulVecLin_pow, Matrix.mulVecLin_apply]
      rw [hpow_eq] at hk
      exact hu0 ((Matrix.mulVec_injective_iff_isUnit.mpr (hu_neg.pow k)) (by simpa using hk))
    have hμ_pos : 0 < μ.re := hSpec μ hμ_spec
    have hΦ_mem : Φ u ∈ Module.End.maxGenEigenspace (Matrix.mulVecLin N₀) (Complex.I * μ) := by
      rw [Module.End.mem_maxGenEigenspace] at hu ⊢
      obtain ⟨k, hk⟩ := hu
      exact ⟨k, by rw [hpow, hk, map_zero, smul_zero]⟩
    have hact := fuMielkeAvg_mulVec_of_mem_maxGenEigenspace hT hΦ_mem
    have him : (Complex.I * μ).im = μ.re := by simp
    simpa [him, hμ_pos] using hact
  have hM'_eq : M' = surfaceImpedanceMatrix X Y Z := by
    apply Matrix.mulVecLin_injective
    refine LinearMap.ext fun u ↦ ?_
    ext i
    have hu : u ∈ LinearMap.ker ((Matrix.mulVecLin Nbar - Complex.I • 1).comp Φ) := by
      rw [hker]; trivial
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, Matrix.mulVecLin_apply, sub_eq_zero] at hu
    have hbot := (fuMielkeAvg_mulVec_eq_I_iff hT u (Complex.I • (M' *ᵥ u))).mp hu
    have hI : Complex.I * (M' *ᵥ u) i = Complex.I * (surfaceImpedanceMatrix X Y Z *ᵥ u) i := by
      simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hbot i
    exact mul_left_cancel₀ Complex.I_ne_zero hI
  rw [← hE_of_M', hM'_eq, ← surfaceDecayMatrix_def]

/-- Uniqueness of the stabilizing solution to the algebraic Riccati equation
`(M - i Z) X⁻¹ (M + i Zᵀ) - Y = 0` with `Re(spec(X⁻¹ (M + i Zᵀ))) > 0`. -/
theorem surfaceImpedanceMatrix_unique {X Y Z : Matrix n n ℝ}
    (hT : ∀ θ : ℝ, (strohFamilyT X Y Z θ).PosDef)
    {M : Matrix n n ℂ}
    (hRic : (M - Complex.I • Z.map Complex.ofReal) * (X⁻¹).map Complex.ofReal *
        (M + Complex.I • (Zᵀ).map Complex.ofReal) - Y.map Complex.ofReal = 0)
    (hSpec : ∀ μ ∈ spectrum ℂ
        ((X⁻¹).map Complex.ofReal * (M + Complex.I • (Zᵀ).map Complex.ofReal)),
      0 < μ.re) :
    M = surfaceImpedanceMatrix X Y Z := by
  have hXpos : X.PosDef := by simpa using hT 0
  have hXXinv : X.map Complex.ofReal * (X⁻¹).map Complex.ofReal = 1 := by
    rw [← map_ofReal_mul, mul_inv_of_posDef hXpos, map_ofReal_one]
  set E' := (X⁻¹).map Complex.ofReal * (M + Complex.I • (Zᵀ).map Complex.ofReal)
  have hXE' : X.map Complex.ofReal * E' = M + Complex.I • (Zᵀ).map Complex.ofReal := by
    rw [← Matrix.mul_assoc, hXXinv, one_mul]
  have hM_eq : M = X.map Complex.ofReal * E' - Complex.I • (Zᵀ).map Complex.ofReal :=
    eq_sub_of_add_eq hXE'.symm
  have hQuad : X.map Complex.ofReal * E' ^ 2 -
      Complex.I • (Z + Zᵀ).map Complex.ofReal * E' - Y.map Complex.ofReal = 0 := by
    calc X.map Complex.ofReal * E' ^ 2 -
            Complex.I • (Z + Zᵀ).map Complex.ofReal * E' - Y.map Complex.ofReal
        = (X.map Complex.ofReal * E' - Complex.I • (Zᵀ).map Complex.ofReal -
            Complex.I • Z.map Complex.ofReal) * E' - Y.map Complex.ofReal := by
          simp only [sq, map_ofReal_add, smul_add, sub_mul, add_mul, smul_mul_assoc,
            Matrix.mul_assoc]
          abel
      _ = (M - Complex.I • Z.map Complex.ofReal) * (X⁻¹).map Complex.ofReal *
            (M + Complex.I • (Zᵀ).map Complex.ofReal) - Y.map Complex.ofReal := by
          rw [← hM_eq, Matrix.mul_assoc]
      _ = 0 := hRic
  have hE'_eq : E' = surfaceDecayMatrix X Y Z := surfaceDecayMatrix_unique hT hQuad hSpec
  calc M = X.map Complex.ofReal * E' - Complex.I • (Zᵀ).map Complex.ofReal := hM_eq
    _ = X.map Complex.ofReal * surfaceDecayMatrix X Y Z - Complex.I • (Zᵀ).map Complex.ofReal := by
        rw [hE'_eq]
    _ = surfaceImpedanceMatrix X Y Z := by
        rw [surfaceDecayMatrix_def, ← Matrix.mul_assoc, hXXinv, one_mul, add_sub_cancel_right]

end Riccati

/-! ### Concrete Witness -/

section Witness

/-- For `X = I`, `Y = I`, `Z = 0` on any finite index type, the surface impedance matrix is `I`. -/
theorem surfaceImpedanceMatrix_one_one_zero {n : Type*} [Fintype n] [DecidableEq n] :
    surfaceImpedanceMatrix (1 : Matrix n n ℝ) 1 0 = 1 := by
  have hT : ∀ θ : ℝ, strohFamilyT (1 : Matrix n n ℝ) 1 0 θ = 1 := fun θ ↦ by
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq θ]
    ext i j
    simp only [strohFamilyT_def, transpose_zero, add_zero, smul_zero, sub_zero,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← add_mul, hcs, one_mul]
  have hR : ∀ θ : ℝ, strohFamilyR (1 : Matrix n n ℝ) 1 0 θ = 0 := fun θ ↦ by
    simp [strohFamilyR_def]
  have hH : fuMielkeH (1 : Matrix n n ℝ) 1 0 = 1 := by
    ext i j
    simp only [fuMielkeH_apply, hT, inv_one, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul]
  have hS : fuMielkeS (1 : Matrix n n ℝ) 1 0 = 0 := by
    ext i j
    simp [fuMielkeS_apply, hR]
  simp [surfaceImpedanceMatrix_def, hH, hS]

/-- Concrete `3 × 3` witness: `surfaceImpedanceMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 0 = 1`. -/
theorem surfaceImpedanceMatrix_fin3_one_one_zero :
    surfaceImpedanceMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 0 = 1 :=
  surfaceImpedanceMatrix_one_one_zero

end Witness

end Matrix
