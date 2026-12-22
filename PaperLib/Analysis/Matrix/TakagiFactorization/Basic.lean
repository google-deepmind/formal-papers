module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.SingularValues

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Autonne–Takagi Factorization and Signal-Subspace Unitary Invariance

This module develops the Autonne–Takagi factorization for complex symmetric matrices (`Tᵀ = T`)
and the invariance of the signal-subspace outer product `U₁ * V₁ᴴ` across arbitrary ordered
singular value decompositions:

1. **Complex symmetric unitary manifold**: `Matrix.complexSymmetricUnitarySet` (`Θᵀ = Θ` and
   `Θᴴ * Θ = 1`), closure under `U * Uᵀ` for unitary `U`, and global phase rotations.
2. **Autonne–Takagi factorization**: `Matrix.exists_takagi_factorization` proves by induction on
   the dimension `n` that every complex symmetric matrix `T : Matrix (Fin n) (Fin n) ℂ` factors as
   `T = U * diagonal d * Uᵀ` with `U : unitaryGroup (Fin n) ℂ` and nonnegative antitone
   real diagonal entries `d`, and `Matrix.singularValues_toEuclideanLin_of_takagi` identifies `d`
   with the ordered singular values `(toEuclideanLin T).singularValues`.
3. **Signal-subspace outer-product invariance**: for a fixed-rank complex symmetric matrix `T`,
   `Matrix.subColsLeft_mul_conjTranspose_eq_of_svd_takagi` proves that `U₁ * V₁ᴴ = W₁ * W₁ᵀ` and
   `U₁ᴴ * V₂.map star = 0` across every ordered SVD `T = U * diagonal σ * Vᴴ` and Takagi
   factorization `T = W * diagonal d * Wᵀ` (even with repeated nonzero singular values), and
   `Matrix.svd_takagi_nullspace_extension_mem_complexSymmetricUnitarySet` proves that
   `U₁ * V₁ᴴ + V₂.map star * Qrot.map star * Qrotᴴ * V₂ᴴ` is complex symmetric and unitary for
   every unitary nullspace rotation `Qrot`.

## Main declarations

- `Matrix.complexSymmetricUnitarySet`, `Matrix.mem_complexSymmetricUnitarySet_iff`,
  `Matrix.mul_transpose_mem_complexSymmetricUnitarySet`.
- `Matrix.exists_takagi_factorization`, `Matrix.singularValues_toEuclideanLin_of_takagi`.
- `Matrix.subColsLeft`, `Matrix.subColsRight`, `Matrix.singularValues_pos_and_zero_of_rank_eq`,
  `Matrix.subColsLeft_mul_conjTranspose_eq_of_svd_takagi`,
  `Matrix.svd_takagi_nullspace_extension_mem_complexSymmetricUnitarySet`,
  `Matrix.trace_conjTranspose_mul_svd_takagi_extension`.
- `Matrix.exists_takagi_factorization_fin_two_witness`,
  `Matrix.not_mem_complexSymmetricUnitarySet_fin_two_witness`.

## References

* Ignacio Santamaria, Jesus Gutierrez, Mohammad Soleymani, Eduard Jorswieck, *Rate Analysis and
  Optimization of LoS Beyond Diagonal RIS-assisted MIMO Systems*, arXiv:2504.07647 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Matrix

section ComplexSymmetricUnitary

/-- The manifold of complex symmetric unitary matrices (`Θᵀ = Θ` and `Θᴴ * Θ = 1`). -/
def complexSymmetricUnitarySet (n : Type*) [Fintype n] [DecidableEq n] : Set (Matrix n n ℂ) :=
  {Θ | Θᵀ = Θ ∧ Θᴴ * Θ = 1}

/-- Definitional expansion of `Matrix.complexSymmetricUnitarySet`. -/
theorem complexSymmetricUnitarySet_def (n : Type*) [Fintype n] [DecidableEq n] :
    complexSymmetricUnitarySet n = {Θ : Matrix n n ℂ | Θᵀ = Θ ∧ Θᴴ * Θ = 1} := rfl

/-- Membership characterization for `Matrix.complexSymmetricUnitarySet`. -/
@[simp, grind =]
theorem mem_complexSymmetricUnitarySet_iff {n : Type*} [Fintype n] [DecidableEq n]
    (Θ : Matrix n n ℂ) :
    Θ ∈ complexSymmetricUnitarySet n ↔ Θᵀ = Θ ∧ Θᴴ * Θ = 1 := Iff.rfl

/-- Equivalent characterization of `Matrix.complexSymmetricUnitarySet` via `unitaryGroup`. -/
theorem mem_complexSymmetricUnitarySet_iff_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    (Θ : Matrix n n ℂ) :
    Θ ∈ complexSymmetricUnitarySet n ↔ Θᵀ = Θ ∧ Θ ∈ unitaryGroup n ℂ := by
  rw [mem_complexSymmetricUnitarySet_iff, mem_unitaryGroup_iff', star_eq_conjTranspose]

/-- For every unitary matrix `U : unitaryGroup n ℂ`, `U * Uᵀ` belongs to
`complexSymmetricUnitarySet n`. -/
theorem mul_transpose_mem_complexSymmetricUnitarySet {n : Type*} [Fintype n] [DecidableEq n]
    (U : unitaryGroup n ℂ) :
    (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᵀ ∈ complexSymmetricUnitarySet n := by
  have hUl : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property
  have hUr : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U.property
  refine ⟨by rw [transpose_mul, transpose_transpose], ?_⟩
  have hT : ((U : Matrix n n ℂ)ᵀ)ᴴ * (U : Matrix n n ℂ)ᵀ = 1 := by
    ext i j
    have hij := congrArg star (congrFun (congrFun hUr i) j)
    simpa [Matrix.mul_apply, conjTranspose_apply, transpose_apply, Matrix.one_apply,
      apply_ite star, mul_comm] using hij
  calc ((U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᵀ)ᴴ * ((U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᵀ)
      = ((U : Matrix n n ℂ)ᵀ)ᴴ * ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
          (U : Matrix n n ℂ)ᵀ := by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hUl, Matrix.mul_one, hT]

end ComplexSymmetricUnitary

section TakagiFactorization

private lemma map_star_eq_conjTranspose_of_symm {m : Type*} {T : Matrix m m ℂ} (hT : Tᵀ = T) :
    T.map star = Tᴴ := by
  ext i j
  calc (T.map star) i j = star (T i j) := rfl
    _ = star ((Tᵀ) j i) := by rw [transpose_apply]
    _ = star (T j i) := by rw [hT]
    _ = Tᴴ i j := rfl

private lemma matrix_map_star_mul {l m p : Type*} [Fintype m]
    (A : Matrix l m ℂ) (B : Matrix m p ℂ) :
    (A * B).map star = A.map star * B.map star := by
  ext i j
  simp [Matrix.mul_apply]

private lemma star_mulVec_eq_map_star {l m : Type*} [Fintype m] (A : Matrix l m ℂ) (v : m → ℂ) :
    star (A *ᵥ v) = A.map star *ᵥ star v := by
  ext i
  simp [mulVec, dotProduct]

private lemma norm_toLp_star {m : Type*} [Fintype m] (v : m → ℂ) :
    ‖WithLp.toLp 2 (star v)‖ = ‖WithLp.toLp 2 v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp [EuclideanSpace.norm_sq_eq]

private lemma norm_toLp_unitary_mulVec {m : Type*} [Fintype m] [DecidableEq m]
    (U : unitaryGroup m ℂ) (v : m → ℂ) :
    ‖WithLp.toLp 2 ((U : Matrix m m ℂ) *ᵥ v)‖ = ‖WithLp.toLp 2 v‖ := by
  have hU : (U : Matrix m m ℂ)ᴴ * (U : Matrix m m ℂ) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hdot : star ((U : Matrix m m ℂ) *ᵥ v) ⬝ᵥ ((U : Matrix m m ℂ) *ᵥ v) = star v ⬝ᵥ v := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU, one_mulVec]
  have hre := congrArg RCLike.re hdot
  simpa only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul,
    ← RCLike.ofReal_pow, map_sum, RCLike.ofReal_re] using hre

private lemma norm_mulVec_le_top_eig {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    (T : Matrix m m ℂ) (x : m → ℂ) :
    let H := Tᴴ * T
    let hH : H.IsHermitian := isHermitian_conjTranspose_mul_self T
    let e0 : m := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))) 0
    ‖WithLp.toLp 2 (T *ᵥ x)‖ ^ 2 ≤ hH.eigenvalues e0 * ‖WithLp.toLp 2 x‖ ^ 2 := by
  intro H hH e0
  have hnorm_sq : ‖WithLp.toLp 2 (T *ᵥ x)‖ ^ 2 = RCLike.re (star x ⬝ᵥ (H *ᵥ x)) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hdot : star (T *ᵥ x) ⬝ᵥ (T *ᵥ x) = star x ⬝ᵥ (H *ᵥ x) := by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
    have hre := congrArg RCLike.re hdot
    simpa only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul,
      ← RCLike.ofReal_pow, map_sum, RCLike.ofReal_re] using hre
  let U : unitaryGroup m ℂ := hH.eigenvectorUnitary
  let y : m → ℂ := (U : Matrix m m ℂ)ᴴ *ᵥ x
  have hy_norm : ‖WithLp.toLp 2 y‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
    rw [← norm_toLp_unitary_mulVec (star U) x]
    rfl
  have hspec : H = (U : Matrix m m ℂ) * diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) *
      (U : Matrix m m ℂ)ᴴ := by
    dsimp only [H, U]
    have hs := hH.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] at hs
    exact hs
  have hquad : RCLike.re (star x ⬝ᵥ (H *ᵥ x)) = ∑ i : m, ‖y i‖ ^ 2 * hH.eigenvalues i := by
    have hdot : star x ⬝ᵥ (H *ᵥ x) =
        star y ⬝ᵥ (diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) *ᵥ y) := by
      rw (occs := .pos [1]) [hspec]
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
      congr 1
      calc star x ᵥ* (U : Matrix m m ℂ)
          = star x ᵥ* ((U : Matrix m m ℂ)ᴴ)ᴴ := by rw [conjTranspose_conjTranspose]
        _ = star y := (star_mulVec (U : Matrix m m ℂ)ᴴ x).symm
    rw [hdot]
    simp only [dotProduct, mulVec_diagonal, Pi.star_apply, RCLike.star_def, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, mul_comm (starRingEnd ℂ (y i)), mul_assoc, RCLike.conj_mul,
      ← RCLike.ofReal_pow]
    change RCLike.re (((hH.eigenvalues i : ℝ) : ℂ) * ((‖y i‖ ^ 2 : ℝ) : ℂ)) =
      ‖y i‖ ^ 2 * hH.eigenvalues i
    rw [← Complex.ofReal_mul, RCLike.re_eq_complex_re, Complex.ofReal_re, mul_comm]
  have heig_le : ∀ i : m, hH.eigenvalues i ≤ hH.eigenvalues e0 := by
    intro i
    simp only [IsHermitian.eigenvalues, e0, Equiv.symm_apply_apply]
    exact hH.eigenvalues₀_antitone (Fin.zero_le _)
  rw [hnorm_sq, hquad, ← hy_norm, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_comm (hH.eigenvalues e0)]
  exact mul_le_mul_of_nonneg_left (heig_le i) (sq_nonneg ‖y i‖)

private def blockDiagMat {n : ℕ} (a0 : ℂ) (Usub : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases a0 (fun _ ↦ 0) j)
      (fun i' ↦ Fin.cases 0 (fun j' ↦ Usub i' j') j) i

private lemma blockDiagMat_mem_unitary {n : ℕ} (Usub : unitaryGroup (Fin n) ℂ) :
    blockDiagMat 1 (Usub : Matrix (Fin n) (Fin n) ℂ) ∈ unitaryGroup (Fin (n + 1)) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  have hU : (Usub : Matrix (Fin n) (Fin n) ℂ)ᴴ * (Usub : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp Usub.property
  ext i j
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp [blockDiagMat, Matrix.mul_apply, Fin.sum_univ_succ]
    | succ j' =>
      simp [blockDiagMat, Matrix.mul_apply, Fin.sum_univ_succ,
        (Fin.succ_ne_zero j').symm]
  | succ i' =>
    induction j using Fin.cases with
    | zero =>
      simp [blockDiagMat, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero]
    | succ j' =>
      have hij := congrFun (congrFun hU i') j'
      simpa [blockDiagMat, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] using hij

private lemma blockDiagMat_mul_diagonal_mul_transpose {n : ℕ}
    (Usub : Matrix (Fin n) (Fin n) ℂ) (s0 : ℂ) (dsub : Fin n → ℂ) :
    blockDiagMat 1 Usub * diagonal (Fin.cons s0 dsub) * (blockDiagMat 1 Usub)ᵀ =
      blockDiagMat s0 (Usub * diagonal dsub * Usubᵀ) := by
  ext i j
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp [blockDiagMat, Matrix.mul_apply, Fin.sum_univ_succ, Function.swap]
    | succ j' =>
      simp only [blockDiagMat, Matrix.mul_apply, Fin.sum_univ_succ, of_apply,
        Fin.cases_zero, Fin.cases_succ, transpose_apply, mul_zero, zero_mul, zero_add]
      exact Finset.sum_eq_zero fun k _ ↦ by
        simp [(Fin.succ_ne_zero k).symm]
  | succ i' =>
    induction j using Fin.cases with
    | zero =>
      simp only [blockDiagMat, Matrix.mul_apply, Fin.sum_univ_succ, of_apply,
        Fin.cases_zero, Fin.cases_succ, transpose_apply, mul_zero, zero_mul, zero_add]
      rw [Finset.sum_eq_zero]
      · simp
      · intro k _
        simp [Fin.succ_ne_zero k]
    | succ j' =>
      simp only [blockDiagMat, Matrix.mul_apply, diagonal_apply, transpose_apply, of_apply,
        Fin.cases_succ, Fin.sum_univ_succ, Fin.succ_inj, Fin.cons_zero, Fin.cons_succ]
      simp [mul_assoc]

/-- **Autonne–Takagi factorization**: every complex symmetric matrix `T : Matrix (Fin n) (Fin n) ℂ`
(`Tᵀ = T`) factors as `T = U * diagonal d * Uᵀ` for some unitary matrix
`U : unitaryGroup (Fin n) ℂ` and nonnegative nonincreasing real diagonal entries `d`. -/
theorem exists_takagi_factorization :
    ∀ {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ), Tᵀ = T →
      ∃ (U : unitaryGroup (Fin n) ℂ) (d : Fin n → ℝ),
        (∀ i, 0 ≤ d i) ∧ Antitone d ∧
        T = (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (d i : ℂ)) *
          (U : Matrix (Fin n) (Fin n) ℂ)ᵀ
  | 0, T, _ => ⟨1, 0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by ext i; exact Fin.elim0 i⟩
  | n + 1, T, hT => by
    let H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Tᴴ * T
    have hH : H.IsHermitian := isHermitian_conjTranspose_mul_self T
    have hHpsd : H.PosSemidef := posSemidef_conjTranspose_mul_self T
    let i0 : Fin (n + 1) :=
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (n + 1))))) 0
    have hlam0_nonneg : 0 ≤ hH.eigenvalues i0 := hHpsd.eigenvalues_nonneg i0
    let s0 : ℝ := Real.sqrt (hH.eigenvalues i0)
    have hs0_nonneg : 0 ≤ s0 := Real.sqrt_nonneg _
    by_cases hs0 : s0 = 0
    · have hlam0_zero : hH.eigenvalues i0 = 0 := by
        have hsq : s0 ^ 2 = hH.eigenvalues i0 := Real.sq_sqrt hlam0_nonneg
        rw [hs0, zero_pow two_ne_zero] at hsq
        exact hsq.symm
      have heig_zero : hH.eigenvalues = 0 := by
        ext j
        have hge : 0 ≤ hH.eigenvalues j := hHpsd.eigenvalues_nonneg j
        have hle : hH.eigenvalues j ≤ hH.eigenvalues i0 := by
          simp only [IsHermitian.eigenvalues, i0, Equiv.symm_apply_apply]
          exact hH.eigenvalues₀_antitone (Fin.zero_le _)
        rw [hlam0_zero] at hle
        exact le_antisymm hle hge
      have hH_zero : H = 0 := hH.eigenvalues_eq_zero_iff.mp heig_zero
      have hT_zero : T = 0 := conjTranspose_mul_self_eq_zero.mp hH_zero
      refine ⟨1, 0, fun _ ↦ le_rfl, fun _ _ _ ↦ le_rfl, ?_⟩
      simp [hT_zero]
    · have hs0_pos : 0 < s0 := lt_of_le_of_ne hs0_nonneg (Ne.symm hs0)
      have hs0_sq : s0 ^ 2 = hH.eigenvalues i0 := Real.sq_sqrt hlam0_nonneg
      let v : Fin (n + 1) → ℂ := ⇑(hH.eigenvectorBasis i0)
      have hv_norm : ‖WithLp.toLp 2 v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i0
      have hv_ne : v ≠ 0 := by
        intro hv0
        have : ‖WithLp.toLp 2 v‖ = 0 := by rw [hv0]; simp [WithLp.toLp_zero]
        linarith
      have hv_eig : H *ᵥ v = ((s0 ^ 2 : ℝ) : ℂ) • v := by
        dsimp only [H, v]
        rw [hs0_sq]
        convert hH.mulVec_eigenvectorBasis i0
      have hTTstar : T * Tᴴ = H.map star := by
        ext i j
        simp only [H, Matrix.mul_apply, map_apply, conjTranspose_apply]
        change (∑ k : Fin (n + 1), T i k * star (T j k)) =
          (starRingEnd ℂ) (∑ k : Fin (n + 1), star (T k i) * T k j)
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_mul, starRingEnd_apply, star_star]
        have hki : T k i = T i k := by simpa [transpose_apply] using congrFun (congrFun hT i) k
        have hkj : T k j = T j k := by simpa [transpose_apply] using congrFun (congrFun hT j) k
        rw [hki, hkj, RCLike.star_def, mul_comm]
      have hT_twice : T *ᵥ star (T *ᵥ v) = ((s0 ^ 2 : ℝ) : ℂ) • star v := by
        rw [star_mulVec_eq_map_star, map_star_eq_conjTranspose_of_symm hT, mulVec_mulVec, hTTstar,
          ← star_mulVec_eq_map_star, hv_eig, star_smul, Complex.star_def, Complex.conj_ofReal]
      let w1 : Fin (n + 1) → ℂ := (s0 : ℂ) • star v + T *ᵥ v
      let w2 : Fin (n + 1) → ℂ := Complex.I • ((s0 : ℂ) • star v - T *ᵥ v)
      have hw1_eig : T *ᵥ star w1 = (s0 : ℂ) • w1 := by
        have hw1s : star w1 = (s0 : ℂ) • v + star (T *ᵥ v) := by
          ext i; simp [w1]
        rw [hw1s, mulVec_add, mulVec_smul, hT_twice]
        ext i
        simp [w1, mul_add, sq]
        ring
      have hw2_eig : T *ᵥ star w2 = (s0 : ℂ) • w2 := by
        have hw2s : star w2 = (-Complex.I) • ((s0 : ℂ) • v - star (T *ᵥ v)) := by
          ext i; simp [w2]
        rw [hw2s, mulVec_smul, mulVec_sub, mulVec_smul, hT_twice]
        ext i
        simp [w2, sq]
        ring
      have hw_or : w1 ≠ 0 ∨ w2 ≠ 0 := by
        by_contra hboth
        push Not at hboth
        have hsum : w1 + (-Complex.I) • w2 = ((2 * s0 : ℝ) : ℂ) • star v := by
          ext i
          simp [w1, w2]
          ring_nf
          rw [Complex.I_sq]
          ring
        rw [hboth.1, hboth.2, smul_zero, add_zero] at hsum
        have h2s : ((2 * s0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
        have hvs0 : star v = 0 := (smul_eq_zero.mp hsum.symm).resolve_left h2s
        exact hv_ne (star_eq_zero.mp hvs0)
      let w : Fin (n + 1) → ℂ := if w1 = 0 then w2 else w1
      have hw_ne : w ≠ 0 := by
        by_cases h1 : w1 = 0
        · simp [w, h1, hw_or.resolve_left (not_not.mpr h1)]
        · simp [w, h1]
      have hw_eig : T *ᵥ star w = (s0 : ℂ) • w := by
        by_cases h1 : w1 = 0
        · simp [w, h1, hw2_eig]
        · simp [w, h1, hw1_eig]
      let nw : ℝ := ‖WithLp.toLp 2 w‖
      have hnw_pos : 0 < nw := norm_pos_iff.mpr fun h0 ↦ hw_ne <| by
        ext i; exact congrFun (congrArg WithLp.ofLp h0) i
      let u0 : Fin (n + 1) → ℂ := ((nw⁻¹ : ℝ) : ℂ) • w
      have hu0_norm : ‖WithLp.toLp 2 u0‖ = 1 := by
        have hu0_lp : WithLp.toLp 2 u0 = ((nw⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 w := rfl
        rw [hu0_lp, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnw_pos.le),
          inv_mul_cancel₀ hnw_pos.ne']
      have hu0_eig : T *ᵥ star u0 = (s0 : ℂ) • u0 := by
        have hu0s : star u0 = ((nw⁻¹ : ℝ) : ℂ) • star w := by
          ext i; simp [u0]
        rw [hu0s, mulVec_smul, hw_eig, smul_comm]
      let f_ext : Fin (n + 1) → EuclideanSpace ℂ (Fin (n + 1)) :=
        fun i ↦ if i = 0 then WithLp.toLp 2 u0 else 0
      have hf_ortho : Orthonormal ℂ (({0} : Set (Fin (n + 1))).domRestrict f_ext) := by
        refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ ?_⟩
        · simp only [Set.mem_singleton_iff] at hi
          subst hi
          simpa [f_ext] using hu0_norm
        · simp only [Set.mem_singleton_iff] at hi hj
          exact absurd (Subtype.ext (hi.trans hj.symm)) hij
      obtain ⟨b, hb0⟩ := hf_ortho.exists_orthonormalBasis_extension_of_card_eq
        (ι := Fin (n + 1)) (by simp)
      have hb0_eq : b 0 = WithLp.toLp 2 u0 := by
        simpa [f_ext] using hb0 0 (Set.mem_singleton 0)
      let Q : unitaryGroup (Fin (n + 1)) ℂ :=
        ⟨(EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis.toMatrix b.toBasis,
          (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩
      let Qm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Q
      have hQl : Qmᴴ * Qm = 1 := by
        simpa only [Qm, star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp Q.property
      have hQr : Qm * Qmᴴ = 1 := by
        simpa only [Qm, star_eq_conjTranspose] using mem_unitaryGroup_iff.mp Q.property
      have hQ_col0 : Qm.col 0 = u0 := by
        ext i
        simp only [Qm, Q, col_apply, Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis,
          EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr, hb0_eq]
      let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Qmᴴ * T * Qm.map star
      have hM_symm : Mᵀ = M := by
        have h1 : (Qm.map star)ᵀ = Qmᴴ := by ext i j; rfl
        have h2 : (Qmᴴ)ᵀ = Qm.map star := by ext i j; simp
        dsimp only [M]
        rw [transpose_mul, transpose_mul, h1, h2, hT]
        simp only [Matrix.mul_assoc]
      have hM_col0 : ∀ i : Fin (n + 1), M i 0 = if i = 0 then (s0 : ℂ) else 0 := by
        intro i
        have hQms : Qm.map star *ᵥ Pi.single 0 1 = star u0 := by
          ext k
          simp [mulVec, dotProduct, ← hQ_col0, Pi.single_apply]
        have hMvec : M *ᵥ Pi.single 0 1 = (s0 : ℂ) • Pi.single 0 1 := by
          calc M *ᵥ Pi.single 0 1
              = Qmᴴ *ᵥ (T *ᵥ (Qm.map star *ᵥ Pi.single 0 1)) := by
                simp only [M, ← mulVec_mulVec]
            _ = Qmᴴ *ᵥ ((s0 : ℂ) • u0) := by
                rw [hQms, hu0_eig]
            _ = (s0 : ℂ) • (Qmᴴ *ᵥ (Qm *ᵥ Pi.single 0 1)) := by
                rw [mulVec_smul, ← hQ_col0, mulVec_single_one]
            _ = (s0 : ℂ) • Pi.single 0 1 := by
                rw [mulVec_mulVec, hQl, one_mulVec]
        have hi := congrFun hMvec i
        simpa [mulVec_single_one, Pi.single_apply] using hi
      have hM_row0 : ∀ j : Fin (n + 1), M 0 j = if j = 0 then (s0 : ℂ) else 0 := by
        intro j
        have hsym : Mᵀ j 0 = M j 0 := congrFun (congrFun hM_symm j) 0
        change M 0 j = M j 0 at hsym
        exact hsym.trans (hM_col0 j)
      let Tsub : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ M i.succ j.succ
      have hTsub_symm : Tsubᵀ = Tsub := by
        ext i j
        exact congrFun (congrFun hM_symm i.succ) j.succ
      obtain ⟨Usub, dsub, hdsub, hdsub_anti, hTsub⟩ := exists_takagi_factorization Tsub hTsub_symm
      have hM_eq : M = blockDiagMat 1 (Usub : Matrix (Fin n) (Fin n) ℂ) *
          diagonal (fun i ↦ (Fin.cons (α := fun _ ↦ ℝ) s0 dsub i : ℂ)) *
          (blockDiagMat 1 (Usub : Matrix (Fin n) (Fin n) ℂ))ᵀ := by
        have hcons : (fun i : Fin (n + 1) ↦ (Fin.cons (α := fun _ ↦ ℝ) s0 dsub i : ℂ)) =
            Fin.cons (α := fun _ ↦ ℂ) (s0 : ℂ) (fun i ↦ (dsub i : ℂ)) := by
          ext i
          cases i using Fin.cases <;> rfl
        rw [hcons, blockDiagMat_mul_diagonal_mul_transpose, ← hTsub]
        ext i j
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => simp [blockDiagMat, hM_col0 0]
          | succ j' => simp [blockDiagMat, hM_row0 j'.succ, Fin.succ_ne_zero]
        | succ i' =>
          induction j using Fin.cases with
          | zero => simp [blockDiagMat, hM_col0 i'.succ, Fin.succ_ne_zero]
          | succ j' => rfl
      let U0 : unitaryGroup (Fin (n + 1)) ℂ :=
        ⟨blockDiagMat 1 (Usub : Matrix (Fin n) (Fin n) ℂ), blockDiagMat_mem_unitary Usub⟩
      let U : unitaryGroup (Fin (n + 1)) ℂ := Q * U0
      let d : Fin (n + 1) → ℝ := Fin.cons s0 dsub
      have hT_eq : T = (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *
          diagonal (fun i ↦ (d i : ℂ)) * (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ᵀ := by
        have hQmT : Qm.map star * Qmᵀ = 1 := by
          have h1 : Qmᵀ = (Qmᴴ).map star := by ext i j; simp
          rw [h1, ← matrix_map_star_mul, hQr]
          ext i j
          simp [Matrix.one_apply]
        calc T = (Qm * Qmᴴ) * T * (Qm.map star * Qmᵀ) := by
              rw [hQr, hQmT, Matrix.one_mul, Matrix.mul_one]
          _ = Qm * M * Qmᵀ := by
              simp only [M, Matrix.mul_assoc]
          _ = (Qm * (U0 : Matrix _ _ ℂ)) * diagonal (fun i ↦ (d i : ℂ)) *
                (Qm * (U0 : Matrix _ _ ℂ))ᵀ := by
              rw [hM_eq, transpose_mul]
              simp only [U0, d, Matrix.mul_assoc]
          _ = (U : Matrix _ _ ℂ) * diagonal (fun i ↦ (d i : ℂ)) * (U : Matrix _ _ ℂ)ᵀ := rfl
      have hd_nonneg : ∀ i, 0 ≤ d i := Fin.cases hs0_nonneg hdsub
      have hd_anti : Antitone d := by
        have h0 : ∀ i : Fin n, dsub i ≤ s0 := fun i ↦ by
          let y : Fin n → ℂ := star ((Usub : Matrix (Fin n) (Fin n) ℂ).col i)
          have hy_norm : ‖WithLp.toLp 2 y‖ = 1 := by
            have hUc : (Usub : Matrix (Fin n) (Fin n) ℂ).col i =
                (Usub : Matrix (Fin n) (Fin n) ℂ) *ᵥ Pi.single i 1 := by
              rw [mulVec_single_one]
            rw [norm_toLp_star, hUc, norm_toLp_unitary_mulVec]
            refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
            rw [EuclideanSpace.norm_sq_eq]
            simp [Pi.single_apply, apply_ite norm]
          have hTsub_y :
              Tsub *ᵥ y = ((dsub i : ℝ) : ℂ) • (Usub : Matrix (Fin n) (Fin n) ℂ).col i := by
            have hUsub_l : (Usub : Matrix (Fin n) (Fin n) ℂ)ᴴ *
                (Usub : Matrix (Fin n) (Fin n) ℂ) = 1 := by
              simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp Usub.property
            have hUc : (Usub : Matrix (Fin n) (Fin n) ℂ).col i =
                (Usub : Matrix (Fin n) (Fin n) ℂ) *ᵥ Pi.single i 1 :=
              (mulVec_single_one _ _).symm
            have hUt_y : (Usub : Matrix (Fin n) (Fin n) ℂ)ᵀ *ᵥ y = Pi.single i 1 := by
              have h1 : (Usub : Matrix (Fin n) (Fin n) ℂ)ᵀ =
                  ((Usub : Matrix (Fin n) (Fin n) ℂ)ᴴ).map star := by
                ext a b; simp
              rw [h1, ← star_mulVec_eq_map_star, hUc, mulVec_mulVec, hUsub_l, one_mulVec]
              ext a
              simp [Pi.single_apply, apply_ite star]
            have hdiag : (diagonal fun k : Fin n ↦ (dsub k : ℂ)) *ᵥ Pi.single i (1 : ℂ) =
                (dsub i : ℂ) • Pi.single i (1 : ℂ) := by
              ext a
              simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
              by_cases h : a = i <;> simp [h]
            rw [hTsub, ← mulVec_mulVec, ← mulVec_mulVec, hUt_y, hdiag]
            rw [mulVec_smul, mulVec_single_one]
          have hTsub_y_norm : ‖WithLp.toLp 2 (Tsub *ᵥ y)‖ = dsub i := by
            have hcol_norm : ‖WithLp.toLp 2 ((Usub : Matrix (Fin n) (Fin n) ℂ).col i)‖ = 1 := by
              simpa [y, norm_toLp_star] using hy_norm
            have hsmul : WithLp.toLp 2 (((dsub i : ℝ) : ℂ) •
                (Usub : Matrix (Fin n) (Fin n) ℂ).col i) =
                ((dsub i : ℝ) : ℂ) • WithLp.toLp 2 ((Usub : Matrix (Fin n) (Fin n) ℂ).col i) := rfl
            rw [hTsub_y, hsmul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hdsub i),
              hcol_norm, mul_one]
          let yext : Fin (n + 1) → ℂ := Fin.cons 0 y
          have hyext_norm : ‖WithLp.toLp 2 yext‖ = 1 := by
            refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
            have hsq : ‖WithLp.toLp 2 yext‖ ^ 2 = ‖WithLp.toLp 2 y‖ ^ 2 := by
              simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, yext]
            rw [hsq, hy_norm, one_pow]
          have hM_yext : M *ᵥ yext = Fin.cons 0 (Tsub *ᵥ y) := by
            ext k
            induction k using Fin.cases with
            | zero => simp [mulVec, dotProduct, yext, hM_row0]
            | succ k' => simp [mulVec, dotProduct, Fin.sum_univ_succ, yext, Tsub, hM_col0 k'.succ]
          have hM_yext_norm : ‖WithLp.toLp 2 (M *ᵥ yext)‖ = dsub i := by
            refine (sq_eq_sq₀ (norm_nonneg _) (hdsub i)).mp ?_
            have hsq : ‖WithLp.toLp 2 (M *ᵥ yext)‖ ^ 2 = ‖WithLp.toLp 2 (Tsub *ᵥ y)‖ ^ 2 := by
              rw [hM_yext]
              simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
            rw [hsq, hTsub_y_norm]
          let x : Fin (n + 1) → ℂ := (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).map star *ᵥ yext
          have hx_norm : ‖WithLp.toLp 2 x‖ = 1 := by
            have hQms : (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).map star ∈
                unitaryGroup (Fin (n + 1)) ℂ := by
              rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
              have hQt : ((Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).map star)ᴴ =
                  (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ᵀ := by
                ext a b; simp [conjTranspose_apply]
              ext a b
              have hab := congrArg star (congrFun (congrFun hQl a) b)
              simpa [Qm, hQt, Matrix.mul_apply, conjTranspose_apply, transpose_apply,
                Matrix.one_apply, apply_ite star, mul_comm] using hab
            rw [norm_toLp_unitary_mulVec ⟨_, hQms⟩ yext, hyext_norm]
          have hTx_eq : T *ᵥ x = (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ (M *ᵥ yext) := by
            calc T *ᵥ x
                = ((Q : Matrix _ _ ℂ) * (Q : Matrix _ _ ℂ)ᴴ) *ᵥ
                    (T *ᵥ ((Q : Matrix _ _ ℂ).map star *ᵥ yext)) := by
                  rw [hQr, one_mulVec]
              _ = (Q : Matrix _ _ ℂ) *ᵥ (M *ᵥ yext) := by
                  simp only [M, Qm, ← mulVec_mulVec]
          have hTx_norm : ‖WithLp.toLp 2 (T *ᵥ x)‖ = dsub i := by
            rw [hTx_eq, norm_toLp_unitary_mulVec Q (M *ᵥ yext), hM_yext_norm]
          have hbound := norm_mulVec_le_top_eig T x
          change ‖WithLp.toLp 2 (T *ᵥ x)‖ ^ 2 ≤
              hH.eigenvalues i0 * ‖WithLp.toLp 2 x‖ ^ 2 at hbound
          rw [hTx_norm, hx_norm, one_pow, mul_one, ← hs0_sq] at hbound
          exact (sq_le_sq₀ (hdsub i) hs0_nonneg).mp hbound
        intro a b hab
        induction a using Fin.cases with
        | zero =>
          induction b using Fin.cases with
          | zero => exact le_rfl
          | succ b' => exact h0 b'
        | succ a' =>
          induction b using Fin.cases with
          | zero => exact absurd hab (Nat.not_succ_le_zero a')
          | succ b' => exact hdsub_anti (Fin.succ_le_succ_iff.mp hab)
      exact ⟨U, d, hd_nonneg, hd_anti, hT_eq⟩

/-- In any Autonne–Takagi factorization `T = U * diagonal d * Uᵀ` with `0 ≤ d` antitone, the
diagonal entries `d i` coincide with the singular values `(toEuclideanLin T).singularValues i`. -/
theorem singularValues_toEuclideanLin_of_takagi {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (U : unitaryGroup (Fin n) ℂ) (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) (hanti : Antitone d)
    (hT : T = (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (d i : ℂ)) *
      (U : Matrix (Fin n) (Fin n) ℂ)ᵀ) (i : Fin n) :
    (toEuclideanLin T).singularValues i = d i := by
  have hUt : (U : Matrix (Fin n) (Fin n) ℂ)ᵀ ∈ unitaryGroup (Fin n) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    have hUr : (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := by
      simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U.property
    ext a b
    have hab := congrArg star (congrFun (congrFun hUr a) b)
    simpa [Matrix.mul_apply, conjTranspose_apply, transpose_apply, Matrix.one_apply,
      apply_ite star, mul_comm] using hab
  exact singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary T d hd hanti U
    ⟨(U : Matrix (Fin n) (Fin n) ℂ)ᵀ, hUt⟩ hT i

end TakagiFactorization

section SignalSubspaceInvariance

/-- Leading `r` columns of an `M × M` matrix (`r ≤ M`). -/
def subColsLeft {M r : ℕ} {α : Type*} (hr : r ≤ M) (U : Matrix (Fin M) (Fin M) α) :
    Matrix (Fin M) (Fin r) α :=
  U.submatrix id (Fin.castLE hr)

/-- Definitional expansion of `Matrix.subColsLeft`. -/
theorem subColsLeft_def {M r : ℕ} {α : Type*} (hr : r ≤ M) (U : Matrix (Fin M) (Fin M) α) :
    subColsLeft hr U = U.submatrix id (Fin.castLE hr) := rfl

/-- Entrywise evaluation of `Matrix.subColsLeft`. -/
@[simp, grind =]
theorem subColsLeft_apply {M r : ℕ} {α : Type*} (hr : r ≤ M) (U : Matrix (Fin M) (Fin M) α)
    (i : Fin M) (k : Fin r) :
    subColsLeft hr U i k = U i (Fin.castLE hr k) := rfl

/-- Trailing `M - r` columns of an `M × M` matrix (`r ≤ M`). -/
def subColsRight {M r : ℕ} {α : Type*} (hr : r ≤ M) (U : Matrix (Fin M) (Fin M) α) :
    Matrix (Fin M) (Fin (M - r)) α :=
  U.submatrix id (fun k : Fin (M - r) ↦ ⟨r + k.val, by omega⟩)

/-- Definitional expansion of `Matrix.subColsRight`. -/
theorem subColsRight_def {M r : ℕ} {α : Type*} (hr : r ≤ M) (U : Matrix (Fin M) (Fin M) α) :
    subColsRight hr U = U.submatrix id (fun k : Fin (M - r) ↦ ⟨r + k.val, by omega⟩) := rfl

/-- Entrywise evaluation of `Matrix.subColsRight`. -/
@[simp, grind =]
theorem subColsRight_apply {M r : ℕ} {α : Type*} (hr : r ≤ M) (U : Matrix (Fin M) (Fin M) α)
    (i : Fin M) (k : Fin (M - r)) :
    subColsRight hr U i k = U i ⟨r + k.val, by omega⟩ := rfl

/-- The leading `r` columns of a unitary matrix are orthonormal: `U₁ᴴ * U₁ = 1`. -/
theorem subColsLeft_conjTranspose_mul_self {M r : ℕ} (hr : r ≤ M)
    (U : unitaryGroup (Fin M) ℂ) :
    (subColsLeft hr (U : Matrix (Fin M) (Fin M) ℂ))ᴴ *
      subColsLeft hr (U : Matrix (Fin M) (Fin M) ℂ) = 1 := by
  have hU : (U : Matrix (Fin M) (Fin M) ℂ)ᴴ * (U : Matrix (Fin M) (Fin M) ℂ) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property
  ext a b
  have hab := congrFun (congrFun hU (Fin.castLE hr a)) (Fin.castLE hr b)
  simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, Fin.ext_iff] using hab

/-- The trailing `M - r` columns of a unitary matrix are orthonormal: `U₂ᴴ * U₂ = 1`. -/
theorem subColsRight_conjTranspose_mul_self {M r : ℕ} (hr : r ≤ M)
    (U : unitaryGroup (Fin M) ℂ) :
    (subColsRight hr (U : Matrix (Fin M) (Fin M) ℂ))ᴴ *
      subColsRight hr (U : Matrix (Fin M) (Fin M) ℂ) = 1 := by
  have hU : (U : Matrix (Fin M) (Fin M) ℂ)ᴴ * (U : Matrix (Fin M) (Fin M) ℂ) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property
  ext a b
  have hab := congrFun (congrFun hU ⟨r + a.val, by omega⟩) ⟨r + b.val, by omega⟩
  simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, Fin.ext_iff] using hab

/-- The leading `r` columns and trailing `M - r` columns of a unitary matrix are mutually
orthogonal: `U₁ᴴ * U₂ = 0`. -/
theorem subColsLeft_conjTranspose_mul_subColsRight {M r : ℕ} (hr : r ≤ M)
    (U : unitaryGroup (Fin M) ℂ) :
    (subColsLeft hr (U : Matrix (Fin M) (Fin M) ℂ))ᴴ *
      subColsRight hr (U : Matrix (Fin M) (Fin M) ℂ) = 0 := by
  have hU : (U : Matrix (Fin M) (Fin M) ℂ)ᴴ * (U : Matrix (Fin M) (Fin M) ℂ) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property
  ext a b
  have hab := congrFun (congrFun hU (Fin.castLE hr a)) ⟨r + b.val, by omega⟩
  have hne : (Fin.castLE hr a : Fin M) ≠ ⟨r + b.val, by omega⟩ := by
    simp only [ne_eq, Fin.ext_iff, Fin.val_castLE]; omega
  rw [Matrix.one_apply_ne hne] at hab
  simpa [Matrix.mul_apply, conjTranspose_apply] using hab

/-- Completeness relation for partitioned columns of a unitary matrix:
`U₁ * U₁ᴴ + U₂ * U₂ᴴ = 1`. -/
theorem subColsLeft_mul_conjTranspose_add_subColsRight {M r : ℕ} (hr : r ≤ M)
    (U : unitaryGroup (Fin M) ℂ) :
    subColsLeft hr (U : Matrix (Fin M) (Fin M) ℂ) *
        (subColsLeft hr (U : Matrix (Fin M) (Fin M) ℂ))ᴴ +
      subColsRight hr (U : Matrix (Fin M) (Fin M) ℂ) *
        (subColsRight hr (U : Matrix (Fin M) (Fin M) ℂ))ᴴ = 1 := by
  have hU : (U : Matrix (Fin M) (Fin M) ℂ) * (U : Matrix (Fin M) (Fin M) ℂ)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U.property
  let e : Fin r ⊕ Fin (M - r) ≃ Fin M :=
    { toFun := Sum.elim (Fin.castLE hr) (fun k : Fin (M - r) ↦ ⟨r + k.val, by omega⟩)
      invFun := fun i ↦ if hi : i.val < r then Sum.inl ⟨i.val, hi⟩ else Sum.inr ⟨i.val -
        r, by omega⟩
      left_inv := by
        rintro (k | k)
        · simp
        · have hnot : ¬ (r + k.val < r) := by omega
          simp [hnot]
      right_inv := by
        intro i
        by_cases hi : i.val < r
        · simp [hi]
        · have hplus : r + (i.val - r) = i.val := by omega
          simp [hi, hplus] }
  ext i j
  have hij := congrFun (congrFun hU i) j
  rw [← hij]
  simp only [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply, subColsLeft_apply,
    subColsRight_apply]
  have hsum_eq : (∑ x : Fin r ⊕ Fin (M - r),
      (U : Matrix _ _ ℂ) i (e x) * star ((U : Matrix _ _ ℂ) j (e x))) =
      ∑ x : Fin M, (U : Matrix _ _ ℂ) i x * star ((U : Matrix _ _ ℂ) j x) :=
    Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  rw [← hsum_eq, Fintype.sum_sum_type]
  simp only [e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]

/-- If `T : Matrix (Fin M) (Fin M) ℂ` has rank `r` and nonnegative singular values `d`,
then `r ≤ M`, `0 < d i` for `i < r`, and `d i = 0` for `r ≤ i`. -/
theorem singularValues_pos_and_zero_of_rank_eq {M r : ℕ} (T : Matrix (Fin M) (Fin M) ℂ)
    {d : Fin M → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hsv : ∀ i : Fin M, (toEuclideanLin T).singularValues i = d i) (hrank : T.rank = r) :
    r ≤ M ∧ (∀ i : Fin M, i.val < r → 0 < d i) ∧ (∀ i : Fin M, r ≤ i.val → d i = 0) := by
  have hfin : Module.finrank ℂ (LinearMap.range (toEuclideanLin T)) = r := by
    rw [← rank_eq_finrank_range_toEuclideanLin, hrank]
  have hrM : r ≤ M := by
    rw [← hfin]
    simpa only [finrank_euclideanSpace_fin] using LinearMap.finrank_range_le (toEuclideanLin T)
  refine ⟨hrM, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · refine lt_of_le_of_ne (hd i) fun h0 ↦ ?_
    have hle : Module.finrank ℂ (LinearMap.range (toEuclideanLin T)) ≤ i.val := by
      rw [← (toEuclideanLin T).singularValues_eq_zero_iff_le_finrank_range, hsv i, h0]
    omega
  · rw [← hsv i, (toEuclideanLin T).singularValues_eq_zero_iff_le_finrank_range, hfin]
    exact hi

private lemma mul_diagonal_eq_subColsLeft_mul {M r : ℕ} (hr : r ≤ M)
    (U V : Matrix (Fin M) (Fin M) ℂ) {d : Fin M → ℝ}
    (hzero : ∀ i : Fin M, r ≤ i.val → d i = 0) :
    U * diagonal (fun i ↦ (d i : ℂ)) * V =
      subColsLeft hr U * diagonal (fun i : Fin r ↦ (d (Fin.castLE hr i) : ℂ)) *
        (subColsLeft hr Vᴴ)ᴴ := by
  ext i j
  simp only [Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, conjTranspose_apply,
    subColsLeft_apply, star_star]
  have hzero' : ∀ a : Fin M, r ≤ a.val → U i a * (d a : ℂ) * V a j = 0 := fun a ha ↦ by
    rw [hzero a ha, Complex.ofReal_zero, mul_zero, zero_mul]
  let e : Fin r ⊕ Fin (M - r) ≃ Fin M :=
    { toFun := Sum.elim (Fin.castLE hr) (fun k : Fin (M - r) ↦ ⟨r + k.val, by omega⟩)
      invFun := fun a ↦ if ha : a.val < r then Sum.inl ⟨a.val, ha⟩ else Sum.inr ⟨a.val -
        r, by omega⟩
      left_inv := by
        rintro (k | k)
        · simp
        · have hnot : ¬ (r + k.val < r) := by omega
          simp [hnot]
      right_inv := by
        intro a
        by_cases ha : a.val < r
        · simp [ha]
        · have hplus : r + (a.val - r) = a.val := by omega
          simp [ha, hplus] }
  have hsum_eq : (∑ x : Fin r ⊕ Fin (M - r), U i (e x) * (d (e x) : ℂ) * V (e x) j) =
      ∑ a : Fin M, U i a * (d a : ℂ) * V a j :=
    Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  rw [← hsum_eq, Fintype.sum_sum_type]
  simp only [e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
  have hright : (∑ k : Fin (M - r),
      U i ⟨r + k.val, by omega⟩ * (d ⟨r + k.val, by omega⟩ : ℂ) *
        V ⟨r + k.val, by omega⟩ j) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ hzero' ⟨r + k.val, by omega⟩ (by simp)
  rw [hright, add_zero]

/-- **Signal-subspace outer-product invariance across arbitrary SVDs**: for a complex symmetric
matrix `T` with ordered SVD `T = U * diagonal σ * Vᴴ` and Autonne–Takagi factorization
`T = W * diagonal d * Wᵀ` having `r ≤ M` strictly positive singular values `d i > 0` (`i < r`)
and zero trailing singular values `d i = 0` (`r ≤ i`), we have:
1. `σ = d`;
2. `U₁ * V₁ᴴ = W₁ * W₁ᵀ`;
3. `U₁ᴴ * V₂.map star = 0`;
4. `V₂ * V₂ᴴ = (W₂ * W₂ᴴ).map star`. -/
theorem subColsLeft_mul_conjTranspose_eq_of_svd_takagi {M r : ℕ} (hr : r ≤ M)
    (T : Matrix (Fin M) (Fin M) ℂ)
    {U V W : unitaryGroup (Fin M) ℂ} {σ d : Fin M → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) (hσ_anti : Antitone σ)
    (hSVD : T = (U : Matrix (Fin M) (Fin M) ℂ) * diagonal (fun i ↦ (σ i : ℂ)) *
      (V : Matrix (Fin M) (Fin M) ℂ)ᴴ)
    (hd : ∀ i, 0 ≤ d i) (hd_anti : Antitone d)
    (hTak : T = (W : Matrix (Fin M) (Fin M) ℂ) * diagonal (fun i ↦ (d i : ℂ)) *
      (W : Matrix (Fin M) (Fin M) ℂ)ᵀ)
    (hpos : ∀ i : Fin M, i.val < r → 0 < d i)
    (hzero : ∀ i : Fin M, r ≤ i.val → d i = 0) :
    σ = d ∧
      subColsLeft hr (U : Matrix (Fin M) (Fin M) ℂ) *
          (subColsLeft hr (V : Matrix (Fin M) (Fin M) ℂ))ᴴ =
        subColsLeft hr (W : Matrix (Fin M) (Fin M) ℂ) *
          (subColsLeft hr (W : Matrix (Fin M) (Fin M) ℂ))ᵀ ∧
      (subColsLeft hr (U : Matrix (Fin M) (Fin M) ℂ))ᴴ *
          (subColsRight hr (V : Matrix (Fin M) (Fin M) ℂ)).map star = 0 ∧
      subColsRight hr (V : Matrix (Fin M) (Fin M) ℂ) *
          (subColsRight hr (V : Matrix (Fin M) (Fin M) ℂ))ᴴ =
        (subColsRight hr (W : Matrix (Fin M) (Fin M) ℂ) *
          (subColsRight hr (W : Matrix (Fin M) (Fin M) ℂ))ᴴ).map star := by
  have hσd : σ = d := by
    ext i
    have hV : (V : Matrix (Fin M) (Fin M) ℂ)ᴴ =
        ((star V : unitaryGroup (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ) := rfl
    rw [hV] at hSVD
    rw [← singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary T σ hσ hσ_anti U
      (star V) hSVD i, singularValues_toEuclideanLin_of_takagi T W d hd hd_anti hTak i]
  rw [hσd] at hSVD
  let U₁ := subColsLeft hr (U : Matrix (Fin M) (Fin M) ℂ)
  let V₁ := subColsLeft hr (V : Matrix (Fin M) (Fin M) ℂ)
  let V₂ := subColsRight hr (V : Matrix (Fin M) (Fin M) ℂ)
  let W₁ := subColsLeft hr (W : Matrix (Fin M) (Fin M) ℂ)
  let W₂ := subColsRight hr (W : Matrix (Fin M) (Fin M) ℂ)
  let d₁ : Fin r → ℝ := fun i ↦ d (Fin.castLE hr i)
  let S₁ : Matrix (Fin r) (Fin r) ℂ := diagonal fun i ↦ (d₁ i : ℂ)
  let S₁inv : Matrix (Fin r) (Fin r) ℂ := diagonal fun i ↦ ((d₁ i)⁻¹ : ℂ)
  have hd₁_pos : ∀ i : Fin r, 0 < d₁ i := fun i ↦ hpos (Fin.castLE hr i) i.isLt
  have hS₁_inv : S₁ * S₁inv = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hd₁_pos i).ne')
  have hS₁inv_mul : S₁inv * S₁ = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hd₁_pos i).ne')
  have hT_U : T = U₁ * S₁ * V₁ᴴ := by
    have hV1 : (subColsLeft hr ((V : Matrix (Fin M) (Fin M) ℂ)ᴴ)ᴴ)ᴴ = V₁ᴴ := by
      ext i j; simp [V₁]
    rw [hSVD]
    simpa only [U₁, S₁, d₁, hV1] using
      mul_diagonal_eq_subColsLeft_mul hr (U : Matrix _ _ ℂ) (V : Matrix _ _ ℂ)ᴴ hzero
  have hT_W : T = W₁ * S₁ * W₁ᵀ := by
    have hW1 : (subColsLeft hr ((W : Matrix (Fin M) (Fin M) ℂ)ᵀ)ᴴ)ᴴ = W₁ᵀ := by
      ext i j; simp [W₁]
    rw [hTak]
    simpa only [W₁, S₁, d₁, hW1] using
      mul_diagonal_eq_subColsLeft_mul hr (W : Matrix _ _ ℂ) (W : Matrix _ _ ℂ)ᵀ hzero
  have hU₁U₁ : U₁ᴴ * U₁ = 1 := subColsLeft_conjTranspose_mul_self hr U
  have hV₁V₁ : V₁ᴴ * V₁ = 1 := subColsLeft_conjTranspose_mul_self hr V
  have hW₁W₁ : W₁ᴴ * W₁ = 1 := subColsLeft_conjTranspose_mul_self hr W
  have hS₁h : S₁ᴴ = S₁ := by
    rw [diagonal_conjTranspose]; congr 1; ext i; simp
  have hgram : U₁ * (S₁ * S₁) * U₁ᴴ = W₁ * (S₁ * S₁) * W₁ᴴ := by
    have h1 : T * Tᴴ = U₁ * (S₁ * S₁) * U₁ᴴ := by
      rw [hT_U, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hS₁h]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V₁ᴴ, hV₁V₁, Matrix.one_mul]
    have h2 : T * Tᴴ = W₁ * (S₁ * S₁) * W₁ᴴ := by
      rw [hT_W, conjTranspose_mul, conjTranspose_mul, hS₁h]
      have hcomm : W₁ᵀ * (W₁ᵀ)ᴴ = 1 := by
        ext a b
        have hab := congrArg star (congrFun (congrFun hW₁W₁ a) b)
        simpa [Matrix.mul_apply, conjTranspose_apply, transpose_apply, Matrix.one_apply,
          apply_ite star, mul_comm] using hab
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc W₁ᵀ, hcomm, Matrix.one_mul]
    exact h1.symm.trans h2
  have hS₁_sq_inv : (S₁ * S₁) * (S₁inv * S₁inv) = 1 := by
    calc (S₁ * S₁) * (S₁inv * S₁inv)
        = S₁ * ((S₁ * S₁inv) * S₁inv) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS₁_inv, Matrix.one_mul, hS₁_inv]
  let P : Matrix (Fin r) (Fin r) ℂ := W₁ᴴ * U₁
  have hU₁_aux : U₁ = W₁ * ((S₁ * S₁) * P * (S₁inv * S₁inv)) := by
    have hgram' : U₁ * (S₁ * S₁ * U₁ᴴ) = W₁ * (S₁ * S₁ * W₁ᴴ) := by
      simpa only [Matrix.mul_assoc] using hgram
    calc U₁ = U₁ * ((S₁ * S₁) * (S₁inv * S₁inv)) := by rw [hS₁_sq_inv, Matrix.mul_one]
      _ = U₁ * ((S₁ * S₁) * ((U₁ᴴ * U₁) * (S₁inv * S₁inv))) := by rw [hU₁U₁, Matrix.one_mul]
      _ = (U₁ * (S₁ * S₁ * U₁ᴴ)) * (U₁ * (S₁inv * S₁inv)) := by simp only [Matrix.mul_assoc]
      _ = (W₁ * (S₁ * S₁ * W₁ᴴ)) * (U₁ * (S₁inv * S₁inv)) := by rw [hgram']
      _ = W₁ * ((S₁ * S₁) * P * (S₁inv * S₁inv)) := by simp only [P, Matrix.mul_assoc]
  have hP_aux : P = (S₁ * S₁) * P * (S₁inv * S₁inv) := by
    calc P = W₁ᴴ * U₁ := rfl
      _ = (W₁ᴴ * W₁) * ((S₁ * S₁) * P * (S₁inv * S₁inv)) := by
          nth_rw 1 [hU₁_aux]; simp only [Matrix.mul_assoc]
      _ = (S₁ * S₁) * P * (S₁inv * S₁inv) := by rw [hW₁W₁, Matrix.one_mul]
  have hU₁_eq : U₁ = W₁ * P := by
    calc U₁ = W₁ * ((S₁ * S₁) * P * (S₁inv * S₁inv)) := hU₁_aux
      _ = W₁ * P := by rw [← hP_aux]
  have hP_comm_sq : P * (S₁ * S₁) = (S₁ * S₁) * P := by
    calc P * (S₁ * S₁)
        = ((S₁ * S₁) * P * (S₁inv * S₁inv)) * (S₁ * S₁) := by nth_rw 1 [hP_aux]
      _ = (S₁ * S₁) * P * ((S₁inv * S₁inv) * (S₁ * S₁)) := by simp only [Matrix.mul_assoc]
      _ = (S₁ * S₁) * P := by
          have hinv_sq : (S₁inv * S₁inv) * (S₁ * S₁) = 1 := by
            calc (S₁inv * S₁inv) * (S₁ * S₁)
                = S₁inv * ((S₁inv * S₁) * S₁) := by simp only [Matrix.mul_assoc]
              _ = 1 := by rw [hS₁inv_mul, Matrix.one_mul, hS₁inv_mul]
          rw [hinv_sq, Matrix.mul_one]
  have hP_comm : P * S₁ = S₁ * P := by
    ext a b
    have hab := congrFun (congrFun hP_comm_sq a) b
    simp only [S₁, Matrix.mul_apply, diagonal_apply, mul_ite, ite_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hab ⊢
    have hpos_ab : 0 < d₁ a + d₁ b := add_pos (hd₁_pos a) (hd₁_pos b)
    have hdiff : P a b * ((d₁ b : ℂ) - (d₁ a : ℂ)) * ((d₁ b : ℂ) + (d₁ a : ℂ)) = 0 := by
      linear_combination hab
    have hsum_ne : ((d₁ b : ℂ) + (d₁ a : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (by linarith)
    have hprod0 := (mul_eq_zero.mp hdiff).resolve_right hsum_ne
    linear_combination hprod0
  have hPV₁h : P * V₁ᴴ = W₁ᵀ := by
    have hTUW : U₁ * (S₁ * V₁ᴴ) = W₁ * (S₁ * W₁ᵀ) := by
      simpa only [Matrix.mul_assoc] using hT_U.symm.trans hT_W
    rw [hU₁_eq] at hTUW
    have hP_comm' : P * (S₁ * V₁ᴴ) = S₁ * (P * V₁ᴴ) := by
      simpa only [Matrix.mul_assoc] using congrArg (· * V₁ᴴ) hP_comm
    calc P * V₁ᴴ
        = (S₁inv * S₁) * (P * V₁ᴴ) := by rw [hS₁inv_mul, Matrix.one_mul]
      _ = S₁inv * (P * (S₁ * V₁ᴴ)) := by rw [Matrix.mul_assoc, ← hP_comm']
      _ = S₁inv * ((W₁ᴴ * W₁) * (P * (S₁ * V₁ᴴ))) := by rw [hW₁W₁, Matrix.one_mul]
      _ = S₁inv * (W₁ᴴ * (W₁ * P * (S₁ * V₁ᴴ))) := by simp only [Matrix.mul_assoc]
      _ = S₁inv * (W₁ᴴ * (W₁ * (S₁ * W₁ᵀ))) := by rw [hTUW]
      _ = (S₁inv * S₁) * W₁ᵀ := by
          simp only [← Matrix.mul_assoc, hW₁W₁, Matrix.one_mul]
      _ = W₁ᵀ := by rw [hS₁inv_mul, Matrix.one_mul]
  have hU₁V₁h : U₁ * V₁ᴴ = W₁ * W₁ᵀ := by
    calc U₁ * V₁ᴴ = (W₁ * P) * V₁ᴴ := by rw [hU₁_eq]
      _ = W₁ * (P * V₁ᴴ) := Matrix.mul_assoc _ _ _
      _ = W₁ * W₁ᵀ := by rw [hPV₁h]
  have hW₁_star : W₁.map star = V₁ * Pᴴ := by
    have h1 := congrArg conjTranspose hPV₁h
    rw [conjTranspose_mul, conjTranspose_conjTranspose] at h1
    have h2 : (W₁ᵀ)ᴴ = W₁.map star := by ext a b; rfl
    exact h2.symm.trans h1.symm
  have hV₁V₂ : V₁ᴴ * V₂ = 0 := subColsLeft_conjTranspose_mul_subColsRight hr V
  have hU₁V₂s : U₁ᴴ * V₂.map star = 0 := by
    have hP_star : P.map star = (Pᴴ)ᵀ := by ext a b; rfl
    have hV₁tV₂s : V₁ᵀ * V₂.map star = 0 := by
      have h1 : V₁ᵀ = (V₁ᴴ).map star := by ext a b; simp [conjTranspose_apply]
      rw [h1, ← matrix_map_star_mul, hV₁V₂]
      ext a b; simp
    calc U₁ᴴ * V₂.map star
        = (W₁ * P)ᴴ * V₂.map star := by rw [hU₁_eq]
      _ = Pᴴ * W₁ᴴ * V₂.map star := by rw [conjTranspose_mul]
      _ = Pᴴ * ((W₁.map star)ᵀ) * V₂.map star := by
          have h1 : (W₁.map star)ᵀ = W₁ᴴ := by ext a b; rfl
          rw [h1]
      _ = Pᴴ * ((V₁ * Pᴴ)ᵀ) * V₂.map star := by rw [hW₁_star]
      _ = Pᴴ * (P.map star * V₁ᵀ) * V₂.map star := by rw [transpose_mul, ← hP_star]
      _ = Pᴴ * P.map star * (V₁ᵀ * V₂.map star) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hV₁tV₂s, Matrix.mul_zero]
  have hPP : P * Pᴴ = 1 := by
    have hW₁s : (W₁.map star)ᴴ * W₁.map star = 1 := by
      ext a b
      have hab := congrArg star (congrFun (congrFun hW₁W₁ a) b)
      simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, apply_ite star] using hab
    have hW₁_star_h : (W₁.map star)ᴴ = P * V₁ᴴ := by
      rw [hW₁_star, conjTranspose_mul, conjTranspose_conjTranspose]
    have h1 : P * Pᴴ = (P * V₁ᴴ) * (V₁ * Pᴴ) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V₁ᴴ, hV₁V₁, Matrix.one_mul]
    rw [h1, ← hW₁_star_h, ← hW₁_star, hW₁s]
  have hV₂V₂h : V₂ * V₂ᴴ = (W₂ * W₂ᴴ).map star := by
    have hcompV : V₁ * V₁ᴴ + V₂ * V₂ᴴ = 1 := subColsLeft_mul_conjTranspose_add_subColsRight hr V
    have hcompW : W₁ * W₁ᴴ + W₂ * W₂ᴴ = 1 := subColsLeft_mul_conjTranspose_add_subColsRight hr W
    have hV₁V₁h : V₁ * V₁ᴴ = (W₁ * W₁ᴴ).map star := by
      have h1 : (W₁ * W₁ᴴ).map star = W₁.map star * (W₁.map star)ᴴ := by
        rw [matrix_map_star_mul]
        exact congrArg (W₁.map star * ·) (by ext a b; simp [conjTranspose_apply])
      have hPhP : Pᴴ * P = 1 := mul_eq_one_comm.mp hPP
      rw [h1, hW₁_star, conjTranspose_mul, conjTranspose_conjTranspose]
      symm
      calc V₁ * (U₁ᴴ * W₁) * (V₁ * (U₁ᴴ * W₁))ᴴ
          = V₁ * Pᴴ * (P * V₁ᴴ) := by simp [P]
        _ = V₁ * ((Pᴴ * P) * V₁ᴴ) := by simp only [Matrix.mul_assoc]
        _ = V₁ * V₁ᴴ := by rw [hPhP, Matrix.one_mul]
    have hcompW_star : (W₁ * W₁ᴴ).map star + (W₂ * W₂ᴴ).map star = 1 := by
      ext a b
      have hab := congrArg star (congrFun (congrFun hcompW a) b)
      rw [Matrix.add_apply, star_add] at hab
      have h_add : ((W₁ * W₁ᴴ).map star + (W₂ * W₂ᴴ).map star) a b =
          star ((W₁ * W₁ᴴ) a b) + star ((W₂ * W₂ᴴ) a b) := rfl
      rw [h_add, hab]
      simp [Matrix.one_apply, apply_ite star]
    rw [← hV₁V₁h] at hcompW_star
    exact add_left_cancel (hcompV.trans hcompW_star.symm)
  exact ⟨hσd, hU₁V₁h, hU₁V₂s, hV₂V₂h⟩

/-- **SVD nullspace unitary extension**: under the hypotheses of
`subColsLeft_mul_conjTranspose_eq_of_svd_takagi`, for any `(M - r) × (M - r)` unitary matrix
`Qrot : unitaryGroup (Fin (M - r)) ℂ`, the matrix
`U₁ * V₁ᴴ + V₂.map star * Qrot.map star * Qrotᴴ * V₂ᴴ` is complex symmetric and unitary. -/
theorem svd_takagi_nullspace_extension_mem_complexSymmetricUnitarySet {M r : ℕ} (hr : r ≤ M)
    (T : Matrix (Fin M) (Fin M) ℂ)
    {U V W : unitaryGroup (Fin M) ℂ} {σ d : Fin M → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) (hσ_anti : Antitone σ)
    (hSVD : T = (U : Matrix (Fin M) (Fin M) ℂ) * diagonal (fun i ↦ (σ i : ℂ)) *
      (V : Matrix (Fin M) (Fin M) ℂ)ᴴ)
    (hd : ∀ i, 0 ≤ d i) (hd_anti : Antitone d)
    (hTak : T = (W : Matrix (Fin M) (Fin M) ℂ) * diagonal (fun i ↦ (d i : ℂ)) *
      (W : Matrix (Fin M) (Fin M) ℂ)ᵀ)
    (hpos : ∀ i : Fin M, i.val < r → 0 < d i)
    (hzero : ∀ i : Fin M, r ≤ i.val → d i = 0)
    (Qrot : unitaryGroup (Fin (M - r)) ℂ) :
    subColsLeft hr (U : Matrix (Fin M) (Fin M) ℂ) *
        (subColsLeft hr (V : Matrix (Fin M) (Fin M) ℂ))ᴴ +
      (subColsRight hr (V : Matrix (Fin M) (Fin M) ℂ)).map star *
        (Qrot : Matrix (Fin (M - r)) (Fin (M - r)) ℂ).map star *
        (Qrot : Matrix (Fin (M - r)) (Fin (M - r)) ℂ)ᴴ *
        (subColsRight hr (V : Matrix (Fin M) (Fin M) ℂ))ᴴ ∈
      complexSymmetricUnitarySet (Fin M) := by
  obtain ⟨_, hU₁V₁h, hU₁V₂s, _⟩ :=
    subColsLeft_mul_conjTranspose_eq_of_svd_takagi hr T hσ hσ_anti hSVD hd hd_anti hTak hpos hzero
  let U₁ := subColsLeft hr (U : Matrix (Fin M) (Fin M) ℂ)
  let V₁ := subColsLeft hr (V : Matrix (Fin M) (Fin M) ℂ)
  let V₂ := subColsRight hr (V : Matrix (Fin M) (Fin M) ℂ)
  let Q : Matrix (Fin (M - r)) (Fin (M - r)) ℂ := Qrot
  let A₁ : Matrix (Fin M) (Fin M) ℂ := U₁ * V₁ᴴ
  let A₂ : Matrix (Fin M) (Fin M) ℂ := V₂.map star * Q.map star * Qᴴ * V₂ᴴ
  have hA₁_symm : A₁ᵀ = A₁ := by
    rw [show A₁ = subColsLeft hr (W : Matrix _ _ ℂ) * (subColsLeft hr (W : Matrix _ _ ℂ))ᵀ from
      hU₁V₁h, transpose_mul, transpose_transpose]
  have hA₂_symm : A₂ᵀ = A₂ := by
    have hQt : (Q.map star)ᵀ = Qᴴ := by ext a b; rfl
    have hQht : (Qᴴ)ᵀ = Q.map star := by ext a b; simp [conjTranspose_apply]
    have hV₂t : (V₂.map star)ᵀ = V₂ᴴ := by ext a b; rfl
    have hV₂ht : (V₂ᴴ)ᵀ = V₂.map star := by ext a b; simp [conjTranspose_apply]
    simp only [A₂, transpose_mul, hV₂ht, hQht, hQt, hV₂t, Matrix.mul_assoc]
  have hU₁U₁ : U₁ᴴ * U₁ = 1 := subColsLeft_conjTranspose_mul_self hr U
  have hV₂V₂ : V₂ᴴ * V₂ = 1 := subColsRight_conjTranspose_mul_self hr V
  have hV₂tV₂s : V₂ᵀ * V₂.map star = 1 := by
    ext a b
    have hab := congrArg star (congrFun (congrFun hV₂V₂ a) b)
    simpa [Matrix.mul_apply, conjTranspose_apply, transpose_apply, Matrix.one_apply,
      apply_ite star, mul_comm] using hab
  have hQl : Qᴴ * Q = 1 := by
    simpa only [Q, star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp Qrot.property
  have hQr : Q * Qᴴ = 1 := by
    simpa only [Q, star_eq_conjTranspose] using mem_unitaryGroup_iff.mp Qrot.property
  have hQtQs : Qᵀ * Q.map star = 1 := by
    ext a b
    have hab := congrArg star (congrFun (congrFun hQl a) b)
    simpa [Matrix.mul_apply, conjTranspose_apply, transpose_apply, Matrix.one_apply,
      apply_ite star, mul_comm] using hab
  have hA₁hA₁ : A₁ᴴ * A₁ = V₁ * V₁ᴴ := by
    calc A₁ᴴ * A₁ = (V₁ * U₁ᴴ) * (U₁ * V₁ᴴ) := by
          simp only [A₁, conjTranspose_mul, conjTranspose_conjTranspose]
      _ = V₁ * (U₁ᴴ * U₁) * V₁ᴴ := by simp only [Matrix.mul_assoc]
      _ = V₁ * V₁ᴴ := by rw [hU₁U₁, Matrix.mul_one]
  have hA₁hA₂ : A₁ᴴ * A₂ = 0 := by
    calc A₁ᴴ * A₂
        = V₁ * (U₁ᴴ * V₂.map star) * Q.map star * Qᴴ * V₂ᴴ := by
          simp only [A₁, A₂, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 0 := by rw [hU₁V₂s, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  have hA₂hA₁ : A₂ᴴ * A₁ = 0 := by
    rw [← conjTranspose_conjTranspose A₁, ← conjTranspose_mul, hA₁hA₂, conjTranspose_zero]
  have hA₂hA₂ : A₂ᴴ * A₂ = V₂ * V₂ᴴ := by
    have hA₂h : A₂ᴴ = V₂ * Q * Qᵀ * V₂ᵀ := by
      have h1 : (V₂.map star)ᴴ = V₂ᵀ := by ext a b; simp [conjTranspose_apply, transpose_apply]
      have h2 : (Q.map star)ᴴ = Qᵀ := by ext a b; simp [conjTranspose_apply, transpose_apply]
      simp only [A₂, conjTranspose_mul, conjTranspose_conjTranspose, h1, h2, Matrix.mul_assoc]
    calc A₂ᴴ * A₂
        = V₂ * Q * Qᵀ * (V₂ᵀ * V₂.map star) * Q.map star * Qᴴ * V₂ᴴ := by
          rw [hA₂h]; simp only [A₂, Matrix.mul_assoc]
      _ = V₂ * Q * (Qᵀ * Q.map star) * Qᴴ * V₂ᴴ := by
          rw [hV₂tV₂s, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V₂ * (Q * Qᴴ) * V₂ᴴ := by
          rw [hQtQs, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V₂ * V₂ᴴ := by rw [hQr, Matrix.mul_one]
  rw [mem_complexSymmetricUnitarySet_iff]
  refine ⟨by rw [transpose_add, hA₁_symm, hA₂_symm], ?_⟩
  calc (A₁ + A₂)ᴴ * (A₁ + A₂)
      = A₁ᴴ * A₁ + A₁ᴴ * A₂ + A₂ᴴ * A₁ + A₂ᴴ * A₂ := by
        rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
    _ = V₁ * V₁ᴴ + 0 + 0 + V₂ * V₂ᴴ := by rw [hA₁hA₁, hA₁hA₂, hA₂hA₁, hA₂hA₂]
    _ = V₁ * V₁ᴴ + V₂ * V₂ᴴ := by abel
    _ = 1 := subColsLeft_mul_conjTranspose_add_subColsRight hr V

/-- Trace pairing `(Tᴴ * Θ̃).trace` for the SVD nullspace unitary extension equals the sum of
the `r` nonzero singular values of `T`. -/
theorem trace_conjTranspose_mul_svd_takagi_extension {M r : ℕ} (hr : r ≤ M)
    (T : Matrix (Fin M) (Fin M) ℂ)
    {U V W : unitaryGroup (Fin M) ℂ} {σ d : Fin M → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) (hσ_anti : Antitone σ)
    (hSVD : T = (U : Matrix (Fin M) (Fin M) ℂ) * diagonal (fun i ↦ (σ i : ℂ)) *
      (V : Matrix (Fin M) (Fin M) ℂ)ᴴ)
    (hd : ∀ i, 0 ≤ d i) (hd_anti : Antitone d)
    (hTak : T = (W : Matrix (Fin M) (Fin M) ℂ) * diagonal (fun i ↦ (d i : ℂ)) *
      (W : Matrix (Fin M) (Fin M) ℂ)ᵀ)
    (hpos : ∀ i : Fin M, i.val < r → 0 < d i)
    (hzero : ∀ i : Fin M, r ≤ i.val → d i = 0)
    (Qrot : unitaryGroup (Fin (M - r)) ℂ) :
    (Tᴴ * (subColsLeft hr (U : Matrix (Fin M) (Fin M) ℂ) *
        (subColsLeft hr (V : Matrix (Fin M) (Fin M) ℂ))ᴴ +
      (subColsRight hr (V : Matrix (Fin M) (Fin M) ℂ)).map star *
        (Qrot : Matrix (Fin (M - r)) (Fin (M - r)) ℂ).map star *
        (Qrot : Matrix (Fin (M - r)) (Fin (M - r)) ℂ)ᴴ *
        (subColsRight hr (V : Matrix (Fin M) (Fin M) ℂ))ᴴ)).trace =
      ∑ i : Fin r, (d (Fin.castLE hr i) : ℂ) := by
  obtain ⟨hσd, _, hU₁V₂s, _⟩ :=
    subColsLeft_mul_conjTranspose_eq_of_svd_takagi hr T hσ hσ_anti hSVD hd hd_anti hTak hpos hzero
  rw [hσd] at hSVD
  let U₁ := subColsLeft hr (U : Matrix (Fin M) (Fin M) ℂ)
  let V₁ := subColsLeft hr (V : Matrix (Fin M) (Fin M) ℂ)
  let V₂ := subColsRight hr (V : Matrix (Fin M) (Fin M) ℂ)
  let Q : Matrix (Fin (M - r)) (Fin (M - r)) ℂ := Qrot
  let S₁ : Matrix (Fin r) (Fin r) ℂ := diagonal fun i ↦ (d (Fin.castLE hr i) : ℂ)
  have hT_U : T = U₁ * S₁ * V₁ᴴ := by
    have hV1 : (subColsLeft hr ((V : Matrix (Fin M) (Fin M) ℂ)ᴴ)ᴴ)ᴴ = V₁ᴴ := by
      ext i j; simp [V₁]
    rw [hSVD]
    simpa only [U₁, S₁, hV1] using
      mul_diagonal_eq_subColsLeft_mul hr (U : Matrix _ _ ℂ) (V : Matrix _ _ ℂ)ᴴ hzero
  have hTh : Tᴴ = V₁ * S₁ * U₁ᴴ := by
    have hS₁h : S₁ᴴ = S₁ := by rw [diagonal_conjTranspose]; congr 1; ext i; simp
    rw [hT_U, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hS₁h,
      Matrix.mul_assoc]
  have hU₁U₁ : U₁ᴴ * U₁ = 1 := subColsLeft_conjTranspose_mul_self hr U
  have hV₁V₁ : V₁ᴴ * V₁ = 1 := subColsLeft_conjTranspose_mul_self hr V
  rw [hTh, Matrix.mul_add, trace_add]
  have h1 : (V₁ * S₁ * U₁ᴴ * (U₁ * V₁ᴴ)).trace = ∑ i : Fin r, (d (Fin.castLE hr i) : ℂ) := by
    calc (V₁ * S₁ * U₁ᴴ * (U₁ * V₁ᴴ)).trace
        = (V₁ * S₁ * (U₁ᴴ * U₁) * V₁ᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (V₁ * (S₁ * V₁ᴴ)).trace := by rw [hU₁U₁, Matrix.mul_one, Matrix.mul_assoc]
      _ = (S₁ * (V₁ᴴ * V₁)).trace := by rw [trace_mul_comm V₁, Matrix.mul_assoc]
      _ = S₁.trace := by rw [hV₁V₁, Matrix.mul_one]
      _ = ∑ i : Fin r, (d (Fin.castLE hr i) : ℂ) := by simp [S₁, trace_diagonal]
  have h2 : (V₁ * S₁ * U₁ᴴ * (V₂.map star * Q.map star * Qᴴ * V₂ᴴ)).trace = 0 := by
    have hmul : V₁ * S₁ * U₁ᴴ * (V₂.map star * Q.map star * Qᴴ * V₂ᴴ) = 0 := by
      calc V₁ * S₁ * U₁ᴴ * (V₂.map star * Q.map star * Qᴴ * V₂ᴴ)
          = V₁ * S₁ * (U₁ᴴ * V₂.map star) * Q.map star * Qᴴ * V₂ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hU₁V₂s, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
    rw [hmul, trace_zero]
  rw [h1, h2, add_zero]

end SignalSubspaceInvariance

section FinTwoWitnesses

/-- Nontrivial `Fin 2` positive witness for Autonne–Takagi factorization and
`complexSymmetricUnitarySet`. -/
theorem exists_takagi_factorization_fin_two_witness :
    let T : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![3, Complex.I], ![Complex.I, 1]]
    Tᵀ = T ∧
      ∃ (U : unitaryGroup (Fin 2) ℂ) (d : Fin 2 → ℝ),
        (∀ i, 0 ≤ d i) ∧ Antitone d ∧
        T = (U : Matrix (Fin 2) (Fin 2) ℂ) * diagonal (fun i ↦ (d i : ℂ)) *
          (U : Matrix (Fin 2) (Fin 2) ℂ)ᵀ ∧
        (U : Matrix (Fin 2) (Fin 2) ℂ) * (U : Matrix (Fin 2) (Fin 2) ℂ)ᵀ ∈
          complexSymmetricUnitarySet (Fin 2) := by
  intro T
  have hT : Tᵀ = T := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T]
  obtain ⟨U, d, hd, hanti, hfac⟩ := exists_takagi_factorization T hT
  exact ⟨hT, U, d, hd, hanti, hfac, mul_transpose_mem_complexSymmetricUnitarySet U⟩

/-- Nontrivial `Fin 2` negative witness showing that unitary matrices need not be complex
symmetric. -/
theorem not_mem_complexSymmetricUnitarySet_fin_two_witness :
    let Θ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![-1, 0]]
    Θ ∈ unitaryGroup (Fin 2) ℂ ∧ Θ ∉ complexSymmetricUnitarySet (Fin 2) := by
  intro Θ
  have hU : Θ ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Θ, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hU, fun hmem ↦ ?_⟩
  have hsym := congrFun (congrFun hmem.1 0) 1
  simp [Θ] at hsym
  norm_num at hsym

end FinTwoWitnesses

end Matrix

