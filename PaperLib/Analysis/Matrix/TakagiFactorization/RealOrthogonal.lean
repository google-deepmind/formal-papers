module

public import PaperLib.Analysis.Matrix.TakagiFactorization.Basic
public import TauCeti.Analysis.Matrix.Cayley

import PaperLib.Analysis.Matrix.SimultaneousDiagonalization
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Real-Orthogonal Phase Congruence and Cayley Range on Complex Symmetric Unitary Matrices

This module characterizes the complex symmetric unitary manifold
`Matrix.complexSymmetricUnitarySet n` (`Θᵀ = Θ` and `Θᴴ * Θ = 1`) in two complementary ways:

1. **Unconditional real-orthogonal phase congruence**: Every complex symmetric unitary matrix `Θ`
   factors as `V * diagonal (exp (I * d)) * Vᵀ` for a real orthogonal matrix
   `V ∈ orthogonalGroup n ℝ` and a real phase vector `d : n → ℝ`, obtained by simultaneously
   orthogonally diagonalizing the commuting real symmetric matrices `Re(Θ)` and `Im(Θ)`.
2. **Cayley range of real symmetric matrices**: For `X : Matrix n n ℝ` symmetric,
   `Matrix.cayley (X.map Complex.ofReal)` belongs to `complexSymmetricUnitarySet n` and satisfies
   `IsUnit (1 + cayley (X.map Complex.ofReal)).det`, and conversely every
   `Θ ∈ complexSymmetricUnitarySet n` with `IsUnit (1 + Θ).det` is the Cayley transform of a
   real symmetric matrix. Equivalently, `-Matrix.cayley (X.map Complex.ofReal)` surjects onto
   `{Θ ∈ complexSymmetricUnitarySet n | IsUnit (1 - Θ).det}`.

## Main declarations

* `Matrix.orthogonal_diagonal_exp_mem_complexSymmetricUnitarySet`: real-orthogonal congruence of a
  unit-modulus complex diagonal matrix lies in `complexSymmetricUnitarySet n`.
* `Matrix.exists_orthogonal_diagonal_exp_of_mem_complexSymmetricUnitarySet`,
  `Matrix.mem_complexSymmetricUnitarySet_iff_orthogonal_diagonal_exp`: unconditional equivalence
  between `complexSymmetricUnitarySet n` and real-orthogonal phase congruences.
* `Matrix.cayley_ofReal_mem_complexSymmetricUnitarySet`, `Matrix.one_add_cayley_mul`,
  `Matrix.mem_range_cayley_ofReal_isSymm_iff`: exact image of `Matrix.cayley` on real symmetric
  matrices.
* `Matrix.neg_cayley_ofReal_mem_complexSymmetricUnitarySet`,
  `Matrix.isUnit_det_one_sub_neg_cayley`, `Matrix.mem_range_neg_cayley_ofReal_isSymm_iff`: exact
  image of `-Matrix.cayley` on real symmetric matrices.
* `Matrix.realOrthogonalTakagi_fin_two_witness`,
  `Matrix.cayley_ofReal_isSymm_excluded_witness`: non-diagonal `Fin 2` existence witness and
  eigenvalue `-1` / `+1` exclusion witnesses.

## References

* Matteo Nerini, Shanpu Shen, Bruno Clerckx, *Closed-Form Global Optimization of Beyond Diagonal
  Reconfigurable Intelligent Surfaces*, arXiv:2211.06117 (2022) (source licensed under CC BY
  4.0).
-/

public section

namespace Matrix

open scoped ComplexOrder Matrix

section RealOrthogonalCongruence

private lemma map_ofReal_transpose {n : Type*} (M : Matrix n n ℝ) :
    (Mᵀ).map Complex.ofReal = (M.map Complex.ofReal)ᵀ := by
  ext i j
  rfl

private lemma map_ofReal_one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℝ).map Complex.ofReal = (1 : Matrix n n ℂ) := by
  ext i j
  by_cases h : i = j <;> simp [h, Matrix.one_apply]

private lemma map_ofReal_mul {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

private lemma conjTranspose_map_ofReal {n : Type*} (M : Matrix n n ℝ) :
    (M.map Complex.ofReal)ᴴ = (M.map Complex.ofReal)ᵀ := by
  ext i j
  simp

private lemma isHermitian_map_ofReal_of_isSymm {n : Type*} {X : Matrix n n ℝ} (hX : X.IsSymm) :
    (X.map Complex.ofReal).IsHermitian := by
  ext i j
  simp [conjTranspose_apply, hX.apply i j]

private lemma transpose_map_ofReal_of_isSymm {n : Type*} {X : Matrix n n ℝ} (hX : X.IsSymm) :
    (X.map Complex.ofReal)ᵀ = X.map Complex.ofReal := by
  ext i j
  simp [transpose_apply, hX.apply i j]

private lemma star_mul_self_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    star z * z = 1 := by
  rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
    Complex.ofReal_one]

/-- Orthogonal congruence `V * diagonal (exp (I * d)) * Vᵀ` by a real orthogonal matrix
`V ∈ orthogonalGroup n ℝ` produces a complex symmetric unitary matrix in
`Matrix.complexSymmetricUnitarySet n`. -/
theorem orthogonal_diagonal_exp_mem_complexSymmetricUnitarySet {n : Type*} [Fintype n]
    [DecidableEq n] {V : Matrix n n ℝ} (hV : V ∈ orthogonalGroup n ℝ) (d : n → ℝ) :
    V.map Complex.ofReal *
        diagonal (fun i ↦ Complex.exp (Complex.I * (d i : ℂ))) *
        (V.map Complex.ofReal)ᵀ ∈
      complexSymmetricUnitarySet n := by
  set Vc : Matrix n n ℂ := V.map Complex.ofReal
  set D : Matrix n n ℂ := diagonal (fun i ↦ Complex.exp (Complex.I * (d i : ℂ)))
  have hV_mul : V * Vᵀ = 1 := mem_unitaryGroup_iff.mp hV
  have hV_mul' : Vᵀ * V = 1 := mem_unitaryGroup_iff'.mp hV
  have hVcH : Vcᴴ = Vcᵀ := conjTranspose_map_ofReal V
  have hVcTH : Vcᵀᴴ = Vc := by rw [← hVcH, conjTranspose_conjTranspose]
  have hVc_mul : Vc * Vcᵀ = 1 := by
    rw [← map_ofReal_transpose, ← map_ofReal_mul, hV_mul, map_ofReal_one]
  have hVc_mul' : Vcᵀ * Vc = 1 := by
    rw [← map_ofReal_transpose, ← map_ofReal_mul, hV_mul', map_ofReal_one]
  have hDT : Dᵀ = D := diagonal_transpose _
  have hD_unit : Dᴴ * D = 1 := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    convert diagonal_one using 2
    ext i
    refine star_mul_self_eq_one_of_norm_eq_one ?_
    change ‖Complex.exp (Complex.I * (d i : ℂ))‖ = 1
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  rw [mem_complexSymmetricUnitarySet_iff]
  refine ⟨?_, ?_⟩
  · rw [transpose_mul, transpose_mul, transpose_transpose, hDT, Matrix.mul_assoc]
  · calc (Vc * D * Vcᵀ)ᴴ * (Vc * D * Vcᵀ)
        = (Vc * (Dᴴ * Vcᵀ)) * (Vc * D * Vcᵀ) := by
          rw [conjTranspose_mul, conjTranspose_mul, hVcTH, hVcH]
      _ = Vc * (Dᴴ * (Vcᵀ * Vc) * D) * Vcᵀ := by simp only [Matrix.mul_assoc]
      _ = Vc * (Dᴴ * D) * Vcᵀ := by rw [hVc_mul', Matrix.mul_one]
      _ = 1 := by rw [hD_unit, Matrix.mul_one, hVc_mul]

/-- **Unconditional real-orthogonal phase-congruence factorization**: every complex symmetric
unitary matrix `Θ ∈ complexSymmetricUnitarySet n` factors as
`V.map Complex.ofReal * diagonal (exp (I * d)) * (V.map Complex.ofReal)ᵀ` for some
`V ∈ orthogonalGroup n ℝ` and `d : n → ℝ`. -/
theorem exists_orthogonal_diagonal_exp_of_mem_complexSymmetricUnitarySet {n : Type*} [Fintype n]
    [DecidableEq n] {Θ : Matrix n n ℂ} (hΘ : Θ ∈ complexSymmetricUnitarySet n) :
    ∃ (V : Matrix n n ℝ) (d : n → ℝ),
      V ∈ orthogonalGroup n ℝ ∧
        Θ = V.map Complex.ofReal *
          diagonal (fun i ↦ Complex.exp (Complex.I * (d i : ℂ))) *
          (V.map Complex.ofReal)ᵀ := by
  rw [mem_complexSymmetricUnitarySet_iff] at hΘ
  rcases hΘ with ⟨hT, hUU⟩
  let A : Matrix n n ℝ := Θ.map Complex.re
  let B : Matrix n n ℝ := Θ.map Complex.im
  have hΘ_eq : Θ = A.map Complex.ofReal + Complex.I • B.map Complex.ofReal := by
    ext i j
    simp [A, B, mul_comm Complex.I]
  have hΘH_eq : Θᴴ = A.map Complex.ofReal - Complex.I • B.map Complex.ofReal := by
    ext i j
    have hT_ij : Θ j i = Θ i j := congrFun (congrFun hT i) j
    change star (Θ j i) = (A i j : ℂ) - Complex.I * (B i j : ℂ)
    rw [hT_ij]
    exact Complex.ext (by simp [A]) (by simp [B])
  have hA_symm : A.IsSymm := by
    ext i j
    exact congrArg Complex.re (congrFun (congrFun hT i) j)
  have hB_symm : B.IsSymm := by
    ext i j
    exact congrArg Complex.im (congrFun (congrFun hT i) j)
  have hprod :
      (A.map Complex.ofReal - Complex.I • B.map Complex.ofReal) *
          (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal) = 1 := by
    rw [← hΘH_eq, ← hΘ_eq, hUU]
  have hprod_expand :
      (A.map Complex.ofReal - Complex.I • B.map Complex.ofReal) *
          (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal) =
        (A * A + B * B).map Complex.ofReal +
          Complex.I • (A * B - B * A).map Complex.ofReal := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul,
      ← map_ofReal_mul, ← map_ofReal_mul, ← map_ofReal_mul, ← map_ofReal_mul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.neg_apply, Matrix.map_apply, Complex.ofReal_add, Complex.ofReal_sub]
    ring
  have hAB_re : A * A + B * B = 1 := by
    ext i j
    have h1 := congrArg Complex.re
      (congrFun (congrFun (hprod_expand.symm.trans hprod) i) j)
    have hid : ((1 : Matrix n n ℂ) i j).re = (1 : Matrix n n ℝ) i j := by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    simpa [hid] using h1
  have hAB_im : A * B - B * A = 0 := by
    ext i j
    have h1 := congrArg Complex.im
      (congrFun (congrFun (hprod_expand.symm.trans hprod) i) j)
    have hid : ((1 : Matrix n n ℂ) i j).im = 0 := by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    simpa [hid] using h1
  let W : Bool → Matrix n n ℝ := fun b ↦ bif b then B else A
  have hS : ∀ b, (W b).IsSymm := fun b ↦ by cases b <;> assumption
  have hWcomm : ∀ b₁ b₂, Commute (W b₁) (W b₂) := fun b₁ b₂ ↦ by
    cases b₁ <;> cases b₂
    · exact Commute.refl _
    · exact sub_eq_zero.mp hAB_im
    · exact (sub_eq_zero.mp hAB_im).symm
    · exact Commute.refl _
  obtain ⟨V, lam, hV, _, hdiag, _⟩ := Matrix.IsSymm.exists_orthogonal_simultaneous_diag hS hWcomm
  let μA : n → ℝ := lam false
  let μB : n → ℝ := lam true
  have hVA : Vᵀ * A * V = diagonal μA := hdiag false
  have hVB : Vᵀ * B * V = diagonal μB := hdiag true
  have hVVt : V * Vᵀ = 1 := mem_unitaryGroup_iff.mp hV
  have hVtV : Vᵀ * V = 1 := mem_unitaryGroup_iff'.mp hV
  have hA_diag : A = V * diagonal μA * Vᵀ := by
    calc A = (V * Vᵀ) * A * (V * Vᵀ) := by rw [hVVt, Matrix.one_mul, Matrix.mul_one]
      _ = V * (Vᵀ * A * V) * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = V * diagonal μA * Vᵀ := by rw [hVA]
  have hB_diag : B = V * diagonal μB * Vᵀ := by
    calc B = (V * Vᵀ) * B * (V * Vᵀ) := by rw [hVVt, Matrix.one_mul, Matrix.mul_one]
      _ = V * (Vᵀ * B * V) * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = V * diagonal μB * Vᵀ := by rw [hVB]
  have hconj_sq : Vᵀ * (A * A + B * B) * V =
      diagonal μA * diagonal μA + diagonal μB * diagonal μB := by
    calc Vᵀ * (A * A + B * B) * V
        = Vᵀ * (A * (V * Vᵀ) * A + B * (V * Vᵀ) * B) * V := by
          rw [hVVt, Matrix.mul_one, Matrix.mul_one]
      _ = (Vᵀ * A * V) * (Vᵀ * A * V) + (Vᵀ * B * V) * (Vᵀ * B * V) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = diagonal μA * diagonal μA + diagonal μB * diagonal μB := by rw [hVA, hVB]
  have hdiag_one : diagonal (fun k ↦ μA k ^ 2 + μB k ^ 2) = (1 : Matrix n n ℝ) := by
    have h1 : Vᵀ * (A * A + B * B) * V = 1 := by
      rw [hAB_re, Matrix.mul_one, hVtV]
    rw [hconj_sq, diagonal_mul_diagonal, diagonal_mul_diagonal] at h1
    convert h1 using 1
    ext i j
    by_cases hij : i = j <;> simp [hij, sq]
  have hunit_entry : ∀ k : n, (μA k) ^ 2 + (μB k) ^ 2 = 1 := fun k ↦ by
    have := congrFun (congrFun hdiag_one k) k
    simpa using this
  let d : n → ℝ := fun k ↦ Complex.arg ((μA k : ℂ) + Complex.I * (μB k : ℂ))
  have hdiag_exp : ∀ k : n,
      (μA k : ℂ) + Complex.I * (μB k : ℂ) = Complex.exp (Complex.I * (d k : ℂ)) := by
    intro k
    set z : ℂ := (μA k : ℂ) + Complex.I * (μB k : ℂ)
    have hnorm : ‖z‖ = 1 := by
      have hsq : ‖z‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simpa [z, sq] using hunit_entry k
      nlinarith [norm_nonneg z]
    have hpolar := Complex.norm_mul_exp_arg_mul_I z
    rw [hnorm, Complex.ofReal_one, one_mul, mul_comm (Complex.arg z : ℂ) Complex.I] at hpolar
    exact hpolar.symm
  refine ⟨V, d, hV, ?_⟩
  rw [hΘ_eq, hA_diag, hB_diag, map_ofReal_mul, map_ofReal_mul, map_ofReal_mul, map_ofReal_mul,
    map_ofReal_transpose]
  have hdiagA : (diagonal μA).map Complex.ofReal = diagonal (fun k ↦ (μA k : ℂ)) := by
    ext i j; by_cases h : i = j <;> simp [h]
  have hdiagB : (diagonal μB).map Complex.ofReal = diagonal (fun k ↦ (μB k : ℂ)) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hdiagA, hdiagB]
  set Vc : Matrix n n ℂ := V.map Complex.ofReal
  have hcomb :
      Vc * diagonal (fun k ↦ (μA k : ℂ)) * Vcᵀ +
          Complex.I • (Vc * diagonal (fun k ↦ (μB k : ℂ)) * Vcᵀ) =
        Vc * diagonal (fun k ↦ (μA k : ℂ) + Complex.I * (μB k : ℂ)) * Vcᵀ := by
    have hdiag_lin :
        diagonal (fun k ↦ (μA k : ℂ)) + Complex.I • diagonal (fun k ↦ (μB k : ℂ)) =
          diagonal (fun k ↦ (μA k : ℂ) + Complex.I * (μB k : ℂ)) := by
      ext i j; by_cases h : i = j <;> simp [h]
    calc Vc * diagonal (fun k ↦ (μA k : ℂ)) * Vcᵀ +
            Complex.I • (Vc * diagonal (fun k ↦ (μB k : ℂ)) * Vcᵀ)
        = (Vc * diagonal (fun k ↦ (μA k : ℂ)) +
            Vc * (Complex.I • diagonal (fun k ↦ (μB k : ℂ)))) * Vcᵀ := by
          rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul]
      _ = Vc * (diagonal (fun k ↦ (μA k : ℂ)) +
            Complex.I • diagonal (fun k ↦ (μB k : ℂ))) * Vcᵀ := by
          rw [← Matrix.mul_add]
      _ = Vc * diagonal (fun k ↦ (μA k : ℂ) + Complex.I * (μB k : ℂ)) * Vcᵀ := by
          rw [hdiag_lin]
  rw [hcomb]
  congr 2
  exact congrArg diagonal (funext hdiag_exp)

/-- Equivalence characterizing `Matrix.complexSymmetricUnitarySet n` as the set of real-orthogonal
congruences of diagonal unit-modulus phase matrices. -/
theorem mem_complexSymmetricUnitarySet_iff_orthogonal_diagonal_exp {n : Type*} [Fintype n]
    [DecidableEq n] (Θ : Matrix n n ℂ) :
    Θ ∈ complexSymmetricUnitarySet n ↔
      ∃ (V : Matrix n n ℝ) (d : n → ℝ),
        V ∈ orthogonalGroup n ℝ ∧
          Θ = V.map Complex.ofReal *
            diagonal (fun i ↦ Complex.exp (Complex.I * (d i : ℂ))) *
            (V.map Complex.ofReal)ᵀ :=
  ⟨exists_orthogonal_diagonal_exp_of_mem_complexSymmetricUnitarySet,
    by rintro ⟨V, d, hV, rfl⟩; exact orthogonal_diagonal_exp_mem_complexSymmetricUnitarySet hV d⟩

end RealOrthogonalCongruence

section CayleyRange

/-- The Cayley transform `Matrix.cayley (X.map Complex.ofReal)` of any real symmetric matrix `X`
belongs to `Matrix.complexSymmetricUnitarySet n`. -/
theorem cayley_ofReal_mem_complexSymmetricUnitarySet {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.IsSymm) :
    cayley (X.map Complex.ofReal) ∈ complexSymmetricUnitarySet n := by
  set Xc : Matrix n n ℂ := X.map Complex.ofReal
  have hXH : Xc.IsHermitian := isHermitian_map_ofReal_of_isSymm hX
  have hXT : Xcᵀ = Xc := transpose_map_ofReal_of_isSymm hX
  rw [mem_complexSymmetricUnitarySet_iff_mem_unitaryGroup]
  refine ⟨?_, hXH.cayley_mem_unitaryGroup⟩
  calc (cayley Xc)ᵀ
      = ((1 + Complex.I • Xc) * (1 - Complex.I • Xc)⁻¹)ᵀ := by rw [cayley_def]
    _ = ((1 - Complex.I • Xc)⁻¹)ᵀ * (1 + Complex.I • Xc)ᵀ := transpose_mul _ _
    _ = ((1 - Complex.I • Xc)ᵀ)⁻¹ * (1 + Complex.I • Xc)ᵀ := by rw [transpose_nonsing_inv]
    _ = (1 - Complex.I • Xc)⁻¹ * (1 + Complex.I • Xc) := by
        rw [transpose_sub, transpose_add, transpose_one, transpose_smul, hXT]
    _ = cayley Xc := (cayley_eq_inv_mul Xc).symm

/-- For any Hermitian matrix `A`, `(1 + cayley A) * (1 - I • A) = 2 • 1`. -/
theorem one_add_cayley_mul {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) :
    (1 + cayley A) * (1 - Complex.I • A) = (2 : ℂ) • (1 : Matrix n n ℂ) := by
  rw [Matrix.add_mul, Matrix.one_mul, hA.cayley_mul_one_sub_I_smul]
  ext i j
  by_cases h : i = j
  · subst h; simp; ring
  · simp [Matrix.one_apply_ne h]

/-- Exact range of `Matrix.cayley` on real symmetric matrices: `Θ` equals
`cayley (X.map Complex.ofReal)` for some real symmetric matrix `X` if and only if
`Θ ∈ complexSymmetricUnitarySet n` and `IsUnit (1 + Θ).det`. -/
theorem mem_range_cayley_ofReal_isSymm_iff {n : Type*} [Fintype n] [DecidableEq n]
    (Θ : Matrix n n ℂ) :
    (∃ X : Matrix n n ℝ, X.IsSymm ∧ cayley (X.map Complex.ofReal) = Θ) ↔
      Θ ∈ complexSymmetricUnitarySet n ∧ IsUnit (1 + Θ).det := by
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact ⟨cayley_ofReal_mem_complexSymmetricUnitarySet hX,
      isUnit_det_one_add_cayley (X.map Complex.ofReal)⟩
  · rintro ⟨hΘ, hdet⟩
    rw [mem_complexSymmetricUnitarySet_iff] at hΘ
    rcases hΘ with ⟨hT, hUU⟩
    set M : Matrix n n ℂ := (1 + Θ)⁻¹
    have hM_mul : M * (1 + Θ) = 1 := nonsing_inv_mul _ hdet
    have hmul_M : (1 + Θ) * M = 1 := mul_nonsing_inv _ hdet
    set S : Matrix n n ℂ := (Θ - 1) * M
    have hS_comm : M * (Θ - 1) = S := by
      have hcomm : (Θ - 1) * (1 + Θ) = (1 + Θ) * (Θ - 1) := by
        simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
          Matrix.one_mul, Matrix.mul_one]
        abel
      calc M * (Θ - 1)
          = M * ((Θ - 1) * ((1 + Θ) * M)) := by rw [hmul_M, Matrix.mul_one]
        _ = M * (((Θ - 1) * (1 + Θ)) * M) := by rw [Matrix.mul_assoc]
        _ = M * (((1 + Θ) * (Θ - 1)) * M) := by rw [hcomm]
        _ = (M * (1 + Θ)) * ((Θ - 1) * M) := by simp only [Matrix.mul_assoc]
        _ = (Θ - 1) * M := by rw [hM_mul, Matrix.one_mul]
    have hST : S.IsSymm := by
      have hMT : Mᵀ = M := by
        dsimp only [M]
        rw [transpose_nonsing_inv, transpose_add, transpose_one, hT]
      change Sᵀ = S
      dsimp only [S]
      rw [transpose_mul, hMT, transpose_sub, transpose_one, hT, hS_comm]
    have hdetH : IsUnit (1 + Θᴴ).det := by
      have h1 : (1 + Θ)ᴴ = 1 + Θᴴ := by rw [conjTranspose_add, conjTranspose_one]
      rw [← h1, det_conjTranspose]
      exact hdet.map (starRingEnd ℂ)
    have hMH : Mᴴ = (1 + Θᴴ)⁻¹ := by
      dsimp only [M]
      rw [conjTranspose_nonsing_inv, conjTranspose_add, conjTranspose_one]
    have hMH_mul : Mᴴ * (1 + Θᴴ) = 1 := by rw [hMH]; exact nonsing_inv_mul _ hdetH
    have hmul_MH : (1 + Θᴴ) * Mᴴ = 1 := by rw [hMH]; exact mul_nonsing_inv _ hdetH
    have hSH : Sᴴ = -S := by
      have hmid : (1 + Θᴴ) * (Θ - 1) + (Θᴴ - 1) * (1 + Θ) = 0 := by
        have h1 : (1 + Θᴴ) * (Θ - 1) = Θ - 1 + Θᴴ * Θ - Θᴴ := by
          simp [Matrix.add_mul, Matrix.mul_sub]; abel
        have h2 : (Θᴴ - 1) * (1 + Θ) = Θᴴ + Θᴴ * Θ - 1 - Θ := by
          simp [Matrix.sub_mul, Matrix.mul_add]; abel
        rw [h1, h2, hUU]
        ext i j
        by_cases h : i = j <;> simp [h]
      have hzero : (1 + Θᴴ) * (S + Sᴴ) * (1 + Θ) = 0 := by
        have hS_H : Sᴴ = Mᴴ * (Θᴴ - 1) := by
          dsimp only [S]; rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one]
        calc (1 + Θᴴ) * (S + Sᴴ) * (1 + Θ)
            = ((1 + Θᴴ) * ((Θ - 1) * M) + (1 + Θᴴ) * (Mᴴ * (Θᴴ - 1))) * (1 + Θ) := by
              rw [hS_H]
              congr 1
              exact Matrix.mul_add _ _ _
          _ = ((1 + Θᴴ) * (Θ - 1)) * (M * (1 + Θ)) +
                ((1 + Θᴴ) * Mᴴ) * ((Θᴴ - 1) * (1 + Θ)) := by
              rw [Matrix.add_mul]
              simp only [Matrix.mul_assoc]
          _ = (1 + Θᴴ) * (Θ - 1) + (Θᴴ - 1) * (1 + Θ) := by
              rw [hM_mul, Matrix.mul_one, hmul_MH, Matrix.one_mul]
          _ = 0 := hmid
      have hS_add : S + Sᴴ = 0 := by
        calc S + Sᴴ = Mᴴ * (((1 + Θᴴ) * (S + Sᴴ) * (1 + Θ)) * M) := by
              simp only [Matrix.mul_assoc, hmul_M, Matrix.mul_one]
              rw [← Matrix.mul_assoc, hMH_mul, Matrix.one_mul]
          _ = 0 := by rw [hzero, Matrix.zero_mul, Matrix.mul_zero]
      exact eq_neg_of_add_eq_zero_right hS_add
    set Xc : Matrix n n ℂ := (-Complex.I) • S
    set X : Matrix n n ℝ := Xc.map Complex.re
    have hXc_real : ∀ i j, (Xc i j).im = 0 := by
      intro i j
      have hconj : star (S j i) = -S i j := congrFun (congrFun hSH i) j
      have hsymm : S j i = S i j := (hST.apply j i).symm
      rw [hsymm] at hconj
      have hre : (S i j).re = 0 := by
        have := congrArg Complex.re hconj
        simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at this
        linarith
      change ((-Complex.I) * S i j).im = 0
      simp [Complex.mul_im, hre]
    have hXc_map : X.map Complex.ofReal = Xc := by
      ext i j
      exact Complex.ext rfl (hXc_real i j).symm
    have hX_symm : X.IsSymm := by
      ext i j
      change (Xc j i).re = (Xc i j).re
      have hsymm : S j i = S i j := (hST.apply j i).symm
      simp [Xc, hsymm]
    refine ⟨X, hX_symm, ?_⟩
    have hIX : Complex.I • X.map Complex.ofReal = S := by
      rw [hXc_map]
      ext i j
      change Complex.I * (-Complex.I * S i j) = S i j
      rw [← mul_assoc, mul_neg, Complex.I_mul_I]
      ring
    have hS_mul : S * (1 + Θ) = Θ - 1 := by
      dsimp only [S]; rw [Matrix.mul_assoc, hM_mul, Matrix.mul_one]
    have hplus : (1 + Complex.I • X.map Complex.ofReal) * (1 + Θ) = (2 : ℂ) • Θ := by
      rw [hIX, Matrix.add_mul, Matrix.one_mul, hS_mul]
      ext i j; simp; ring
    have hminus : (1 - Complex.I • X.map Complex.ofReal) * (1 + Θ) =
        (2 : ℂ) • (1 : Matrix n n ℂ) := by
      rw [hIX, Matrix.sub_mul, Matrix.one_mul, hS_mul]
      ext i j; by_cases h : i = j <;> simp [h]; ring
    have hXH : (X.map Complex.ofReal).IsHermitian := isHermitian_map_ofReal_of_isSymm hX_symm
    have hcay := hXH.cayley_mul_one_sub_I_smul
    have hscale : (2 : ℂ) • (cayley (X.map Complex.ofReal) - Θ) = 0 := by
      calc (2 : ℂ) • (cayley (X.map Complex.ofReal) - Θ)
          = (cayley (X.map Complex.ofReal) - Θ) * ((2 : ℂ) • (1 : Matrix n n ℂ)) := by
            rw [Matrix.mul_smul, Matrix.mul_one]
        _ = (cayley (X.map Complex.ofReal) - Θ) * ((1 - Complex.I • X.map Complex.ofReal) *
              (1 + Θ)) := by rw [hminus]
        _ = (cayley (X.map Complex.ofReal) * (1 - Complex.I • X.map Complex.ofReal) -
              Θ * (1 - Complex.I • X.map Complex.ofReal)) * (1 + Θ) := by
            rw [← Matrix.mul_assoc, Matrix.sub_mul]
        _ = ((1 + Complex.I • X.map Complex.ofReal) * (1 + Θ)) -
              Θ * ((1 - Complex.I • X.map Complex.ofReal) * (1 + Θ)) := by
            rw [hcay, Matrix.sub_mul, Matrix.mul_assoc]
        _ = (2 : ℂ) • Θ - Θ * ((2 : ℂ) • (1 : Matrix n n ℂ)) := by rw [hplus, hminus]
        _ = 0 := by rw [Matrix.mul_smul, Matrix.mul_one, sub_self]
    refine sub_eq_zero.mp ?_
    rw [← inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0) (cayley (X.map Complex.ofReal) - Θ),
      hscale, smul_zero]

/-- The negated Cayley transform `-Matrix.cayley (X.map Complex.ofReal)` of any real symmetric
matrix `X` belongs to `Matrix.complexSymmetricUnitarySet n`. -/
theorem neg_cayley_ofReal_mem_complexSymmetricUnitarySet {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.IsSymm) :
    -cayley (X.map Complex.ofReal) ∈ complexSymmetricUnitarySet n := by
  have hmem := cayley_ofReal_mem_complexSymmetricUnitarySet hX
  rw [mem_complexSymmetricUnitarySet_iff] at hmem ⊢
  refine ⟨by rw [transpose_neg, hmem.1], ?_⟩
  rw [conjTranspose_neg, neg_mul_neg, hmem.2]

/-- For any matrix `A`, `1 - (-cayley A)` has invertible determinant. -/
theorem isUnit_det_one_sub_neg_cayley {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    IsUnit (1 - -cayley A).det := by
  rw [sub_neg_eq_add]
  exact isUnit_det_one_add_cayley A

/-- Exact range of `-Matrix.cayley` on real symmetric matrices: `Θ` equals
`-cayley (X.map Complex.ofReal)` for some real symmetric matrix `X` if and only if
`Θ ∈ complexSymmetricUnitarySet n` and `IsUnit (1 - Θ).det`. -/
theorem mem_range_neg_cayley_ofReal_isSymm_iff {n : Type*} [Fintype n] [DecidableEq n]
    (Θ : Matrix n n ℂ) :
    (∃ X : Matrix n n ℝ, X.IsSymm ∧ -cayley (X.map Complex.ofReal) = Θ) ↔
      Θ ∈ complexSymmetricUnitarySet n ∧ IsUnit (1 - Θ).det := by
  have hneg : Θ ∈ complexSymmetricUnitarySet n ↔ -Θ ∈ complexSymmetricUnitarySet n := by
    simp only [mem_complexSymmetricUnitarySet_iff, transpose_neg, conjTranspose_neg, neg_mul_neg,
      neg_inj]
  have hsub : (1 : Matrix n n ℂ) - Θ = 1 + -Θ := sub_eq_add_neg _ _
  have heq : (∃ X : Matrix n n ℝ, X.IsSymm ∧ -cayley (X.map Complex.ofReal) = Θ) ↔
      (∃ X : Matrix n n ℝ, X.IsSymm ∧ cayley (X.map Complex.ofReal) = -Θ) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨X, hX, h⟩; exact ⟨X, hX, by rw [← h, neg_neg]⟩
    · rintro ⟨X, hX, h⟩; exact ⟨X, hX, by rw [h, neg_neg]⟩
  rw [heq, hneg, hsub]
  exact mem_range_cayley_ofReal_isSymm_iff (-Θ)

end CayleyRange

section Witnesses

/-- Non-diagonal `Fin 2` witness: `Θ₀ = Matrix.of ![![0, I], ![I, 0]]` belongs to
`Matrix.complexSymmetricUnitarySet (Fin 2)`, admits an explicit real-orthogonal phase-congruence
factorization, and lies in the Cayley image of real symmetric matrices (`IsUnit (1 + Θ₀).det` and
`IsUnit (1 - Θ₀).det`). -/
theorem realOrthogonalTakagi_fin_two_witness :
    let Θ₀ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![0, Complex.I], ![Complex.I, 0]]
    let X₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    Θ₀ ∈ complexSymmetricUnitarySet (Fin 2) ∧
      X₀.IsSymm ∧ cayley (X₀.map Complex.ofReal) = Θ₀ ∧
      IsUnit (1 + Θ₀).det ∧ IsUnit (1 - Θ₀).det ∧
      ∃ (V : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ),
        V ∈ orthogonalGroup (Fin 2) ℝ ∧
          Θ₀ = V.map Complex.ofReal *
            diagonal (fun i ↦ Complex.exp (Complex.I * (d i : ℂ))) *
            (V.map Complex.ofReal)ᵀ := by
  intro Θ₀ X₀
  have hΘ : Θ₀ ∈ complexSymmetricUnitarySet (Fin 2) := by
    rw [mem_complexSymmetricUnitarySet_iff]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Θ₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hX : X₀.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hcay : cayley (X₀.map Complex.ofReal) = Θ₀ := by
    have hXH : (X₀.map Complex.ofReal).IsHermitian := isHermitian_map_ofReal_of_isSymm hX
    have hden : IsUnit (1 - Complex.I • X₀.map Complex.ofReal).det :=
      hXH.isUnit_det_one_sub_I_smul
    have hmul : (1 + Complex.I • X₀.map Complex.ofReal) =
        Θ₀ * (1 - Complex.I • X₀.map Complex.ofReal) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Θ₀, X₀, Matrix.mul_apply, Fin.sum_univ_two]
    rw [cayley_def, hmul, Matrix.mul_assoc, mul_nonsing_inv _ hden, Matrix.mul_one]
  have hdet_plus : IsUnit (1 + Θ₀).det := by
    rw [← hcay]
    exact isUnit_det_one_add_cayley (X₀.map Complex.ofReal)
  have hdet_minus : IsUnit (1 - Θ₀).det := by
    have h0 : (1 - Θ₀).det = (2 : ℂ) := by
      rw [Matrix.det_fin_two]
      simp [Θ₀]
      norm_num
    rw [h0]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  exact ⟨hΘ, hX, hcay, hdet_plus, hdet_minus,
    exists_orthogonal_diagonal_exp_of_mem_complexSymmetricUnitarySet hΘ⟩

/-- Boundary exclusion witnesses on `Fin 2`: `-1` belongs to `complexSymmetricUnitarySet (Fin 2)`
yet lies outside the range of `Matrix.cayley` on real symmetric matrices; `1` lies outside
`-Matrix.cayley`; and `diagonal ![1, -1]` lies outside both, even though all three admit
real-orthogonal phase-congruence factorizations. -/
theorem cayley_ofReal_isSymm_excluded_witness :
    let D : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(1 : ℂ), -1]
    (-1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ complexSymmetricUnitarySet (Fin 2) ∧
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ complexSymmetricUnitarySet (Fin 2) ∧
      D ∈ complexSymmetricUnitarySet (Fin 2) ∧
      (∀ X : Matrix (Fin 2) (Fin 2) ℝ, X.IsSymm → cayley (X.map Complex.ofReal) ≠ -1) ∧
      (∀ X : Matrix (Fin 2) (Fin 2) ℝ, X.IsSymm → -cayley (X.map Complex.ofReal) ≠ 1) ∧
      (∀ X : Matrix (Fin 2) (Fin 2) ℝ, X.IsSymm →
        cayley (X.map Complex.ofReal) ≠ D ∧ -cayley (X.map Complex.ofReal) ≠ D) := by
  intro D
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ complexSymmetricUnitarySet (Fin 2) := by
    rw [mem_complexSymmetricUnitarySet_iff]; exact ⟨transpose_one, by simp⟩
  have hm1 : (-1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ complexSymmetricUnitarySet (Fin 2) := by
    rw [mem_complexSymmetricUnitarySet_iff]
    exact ⟨by rw [transpose_neg, transpose_one], by simp⟩
  have hD : D ∈ complexSymmetricUnitarySet (Fin 2) := by
    rw [mem_complexSymmetricUnitarySet_iff]
    refine ⟨diagonal_transpose _, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hm1, h1, hD, ?_, ?_, ?_⟩
  · intro X _ heq
    have hu := isUnit_det_one_add_cayley (X.map Complex.ofReal)
    rw [heq, add_neg_cancel, det_zero] at hu
    exact zero_ne_one (isUnit_zero_iff.mp hu)
  · intro X _ heq
    have hu := isUnit_det_one_sub_neg_cayley (X.map Complex.ofReal)
    rw [heq, sub_self, det_zero] at hu
    exact zero_ne_one (isUnit_zero_iff.mp hu)
  · intro X _
    refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
    · have hu := isUnit_det_one_add_cayley (X.map Complex.ofReal)
      rw [heq] at hu
      have h0 : (1 + D).det = 0 := by rw [Matrix.det_fin_two]; simp [D]
      rw [h0] at hu
      exact zero_ne_one (isUnit_zero_iff.mp hu)
    · have hu := isUnit_det_one_sub_neg_cayley (X.map Complex.ofReal)
      rw [heq] at hu
      have h0 : (1 - D).det = 0 := by rw [Matrix.det_fin_two]; simp [D]
      rw [h0] at hu
      exact zero_ne_one (isUnit_zero_iff.mp hu)

end Witnesses

end Matrix
