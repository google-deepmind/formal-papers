module

public import PaperLib.Analysis.Matrix.SchattenDuhamel
public import PaperLib.Analysis.Matrix.MatrixSign.PolarFactor
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs

import Mathlib.Tactic.NoncommRing
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Trace Distance, Uhlmann–Jozsa Quantum Fidelity, and the Fuchs–van de Graaf Inequalities

For finite-dimensional matrix algebras `Matrix n n 𝕜` over `[RCLike 𝕜]` (`ℝ` or `ℂ`), this module
develops rectangular Schatten-1 square-root trace formulas, matrix Cauchy–Schwarz inequalities,
isometric invariance and unitary variational characterizations of the Schatten-1 norm, the quantum
trace distance `Matrix.traceDist`, Uhlmann–Jozsa root fidelity `Matrix.rootFidelity` and squared
quantum fidelity `Matrix.quantumFidelity`, the two-sided Fuchs–van de Graaf inequalities relating
trace distance and fidelity on density matrices, closed-form rank-one pure-state formulas, and
concrete `Fin 2` qubit witnesses demonstrating both pure-state equality and mixed-state strictness.

## Main declarations

- **Schatten-1 trace formulas, Cauchy–Schwarz, and unitary variational duality**:
  `Matrix.PosSemidef.schattenNorm_one`, `Matrix.IsDensityMatrix.schattenNorm_one`,
  `Matrix.schattenNorm_one_eq_re_trace_sqrt_conjTranspose_mul`,
  `Matrix.schattenNorm_one_eq_re_trace_sqrt_mul_conjTranspose`,
  `Matrix.re_trace_le_schattenNorm_one`, `Matrix.schattenNorm_one_mul_le_schattenNorm_two`,
  `Matrix.schattenNorm_one_mul_sq_le_re_trace`, `Matrix.sqrt_conj_of_conjTranspose_mul_self`,
  `Matrix.schattenNorm_one_conj_of_conjTranspose_mul_self`,
  `Matrix.exists_unitary_trace_mul_eq_schattenNorm_one`,
  `Matrix.schattenNorm_one_eq_sSup_unitary_re_trace` (re-exporting
  `Matrix.norm_trace_le_schattenNorm_one`).
- **Quantum trace distance**: `Matrix.traceDist`, `Matrix.traceDist_def`, `Matrix.traceDist_self`,
  `Matrix.traceDist_nonneg`, `Matrix.traceDist_comm`, `Matrix.traceDist_eq_zero_iff`,
  `Matrix.traceDist_triangle`, `Matrix.traceDist_conj_of_conjTranspose_mul_self`,
  `Matrix.IsDensityMatrix.traceDist_le_one`.
- **Root fidelity and Uhlmann–Jozsa quantum fidelity**: `Matrix.rootFidelity`,
  `Matrix.rootFidelity_def`, `Matrix.rootFidelity_zero_left`, `Matrix.rootFidelity_zero_right`,
  `Matrix.rootFidelity_nonneg`, `Matrix.rootFidelity_comm`, `Matrix.PosSemidef.rootFidelity_self`,
  `Matrix.IsDensityMatrix.rootFidelity_self`, `Matrix.IsDensityMatrix.rootFidelity_le_one`,
  `Matrix.PosSemidef.rootFidelity_eq_re_trace_sqrt`,
  `Matrix.PosSemidef.rootFidelity_eq_zero_iff_mul_eq_zero`,
  `Matrix.rootFidelity_conj_of_conjTranspose_mul_self`,
  `Matrix.rootFidelity_eq_sSup_unitary_re_trace`, `Matrix.quantumFidelity`,
  `Matrix.quantumFidelity_def`, `Matrix.sqrt_quantumFidelity`, `Matrix.quantumFidelity_zero_left`,
  `Matrix.quantumFidelity_zero_right`, `Matrix.quantumFidelity_nonneg`,
  `Matrix.quantumFidelity_comm`, `Matrix.IsDensityMatrix.quantumFidelity_self`,
  `Matrix.IsDensityMatrix.quantumFidelity_le_one`,
  `Matrix.PosSemidef.quantumFidelity_eq_sq_re_trace_sqrt`,
  `Matrix.PosSemidef.quantumFidelity_eq_zero_iff_mul_eq_zero`,
  `Matrix.quantumFidelity_conj_of_conjTranspose_mul_self`,
  `Matrix.quantumFidelity_eq_sSup_unitary_norm_trace_sq`.
- **Fuchs–van de Graaf inequalities, pure states, and qubit witnesses**:
  `Matrix.IsDensityMatrix.traceDist_le_sqrt_one_sub_quantumFidelity`,
  `Matrix.IsDensityMatrix.one_sub_rootFidelity_le_traceDist`,
  `Matrix.IsDensityMatrix.rootFidelity_eq_one_iff`,
  `Matrix.IsDensityMatrix.quantumFidelity_eq_one_iff`,
  `Matrix.isDensityMatrix_vecMulVec_of_norm_sq`, `Matrix.sqrt_vecMulVec_self`,
  `Matrix.rootFidelity_vecMulVec`, `Matrix.quantumFidelity_vecMulVec`,
  `Matrix.traceDist_vecMulVec`,
  `Matrix.exists_pure_traceDist_eq_sqrt_one_sub_quantumFidelity_fin_two`,
  `Matrix.exists_strict_fuchs_van_de_graaf_fin_two`.

## References

* Ryan O'Donnell, Ramgopal Venkateswaran, *The Quantum Union Bound made easy*, arXiv:2103.07827
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

open PaperLib.Matrix (polarFactor toEuclideanLin_sqrt_conjTranspose_mul_self
  l2_opNorm_polarFactor_le_one)
open scoped PaperLib.Matrix

/-! ### Section 1: Schatten-1 Trace Identities, Cauchy–Schwarz, and Unitary Duality -/

section SchattenOneTrace

variable {𝕜 m n ℓ : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype ℓ]

private lemma posSemidef_cfc_sqrt (A : Matrix n n 𝕜) : (CFC.sqrt A).PosSemidef :=
  nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)

private lemma isHermitian_cfc_sqrt (A : Matrix n n 𝕜) : (CFC.sqrt A).IsHermitian :=
  (posSemidef_cfc_sqrt A).isHermitian

/-- For a positive semidefinite matrix `A`, its Schatten-1 (nuclear) norm equals `re Tr(A)`. -/
theorem PosSemidef.schattenNorm_one [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    schattenNorm 1 A = RCLike.re A.trace := by
  have hid : cfc (id : ℝ → ℝ) A = A := cfc_id' ℝ A hA.isHermitian.isSelfAdjoint
  have htr : RCLike.re A.trace = ∑ i : n, hA.isHermitian.eigenvalues i := by
    have htrK : A.trace = ∑ i : n, (hA.isHermitian.eigenvalues i : 𝕜) := by
      conv_lhs => rw [← hid]
      exact hA.isHermitian.trace_cfc id
    rw [htrK, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ RCLike.ofReal_re _
  rw [Matrix.schattenNorm_one, htr]
  refine Fintype.sum_equiv
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))) _ _ fun k ↦ ?_
  rw [hA.isHermitian.eigenvalues_apply_equivOfCardEq,
    singularValues_toEuclideanLin_of_posSemidef hA]

/-- Every density matrix has Schatten-1 norm equal to `1`. -/
theorem IsDensityMatrix.schattenNorm_one [DecidableEq n] {ρ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) : schattenNorm 1 ρ = 1 := by
  rw [hρ.posSemidef.schattenNorm_one, hρ.re_trace]

/-- For any rectangular matrix `A : Matrix m n 𝕜`, `schattenNorm 1 A = re Tr((Aᴴ * A)^{1/2})`. -/
theorem schattenNorm_one_eq_re_trace_sqrt_conjTranspose_mul [DecidableEq n] (A : Matrix m n 𝕜) :
    schattenNorm 1 A = RCLike.re (CFC.sqrt (Aᴴ * A)).trace := by
  rw [← (posSemidef_cfc_sqrt (Aᴴ * A)).schattenNorm_one, Matrix.schattenNorm_one,
    Matrix.schattenNorm_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toEuclideanLin_sqrt_conjTranspose_mul_self, LinearMap.singularValues_operatorAbs]

/-- For any rectangular matrix `A : Matrix m n 𝕜`, `schattenNorm 1 A = re Tr((A * Aᴴ)^{1/2})`. -/
theorem schattenNorm_one_eq_re_trace_sqrt_mul_conjTranspose [DecidableEq n] (A : Matrix m n 𝕜) :
    schattenNorm 1 A = RCLike.re (CFC.sqrt (A * Aᴴ)).trace := by
  classical
  rw [← schattenNorm_conjTranspose zero_lt_one A,
    schattenNorm_one_eq_re_trace_sqrt_conjTranspose_mul, conjTranspose_conjTranspose]

/-- For every square matrix `A : Matrix n n 𝕜`, `re Tr(A) ≤ schattenNorm 1 A`. -/
theorem re_trace_le_schattenNorm_one [DecidableEq n] (A : Matrix n n 𝕜) :
    RCLike.re A.trace ≤ schattenNorm 1 A :=
  (RCLike.re_le_norm A.trace).trans (norm_trace_le_schattenNorm_one A)

/-- **Matrix Schatten-(1, 2, 2) Cauchy–Schwarz inequality.** For rectangular matrices `A` and `B`,
`schattenNorm 1 (A * B) ≤ schattenNorm 2 A * schattenNorm 2 B`. -/
theorem schattenNorm_one_mul_le_schattenNorm_two [DecidableEq ℓ] [DecidableEq n]
    (A : Matrix m ℓ 𝕜) (B : Matrix ℓ n 𝕜) :
    schattenNorm 1 (A * B) ≤ schattenNorm 2 A * schattenNorm 2 B :=
  schattenNorm_mul_le zero_lt_two zero_lt_two zero_lt_one (by norm_num) A B

/-- **Squared nuclear–trace Cauchy–Schwarz inequality.** For rectangular matrices `A` and `B`,
`schattenNorm 1 (A * B) ^ 2 ≤ re Tr(Aᴴ * A) * re Tr(Bᴴ * B)`. -/
theorem schattenNorm_one_mul_sq_le_re_trace [DecidableEq n]
    (A : Matrix m ℓ 𝕜) (B : Matrix ℓ n 𝕜) :
    schattenNorm 1 (A * B) ^ 2 ≤ RCLike.re (Aᴴ * A).trace * RCLike.re (Bᴴ * B).trace := by
  classical
  calc schattenNorm 1 (A * B) ^ 2
      ≤ (schattenNorm 2 A * schattenNorm 2 B) ^ 2 :=
        pow_le_pow_left₀ (schattenNorm_nonneg 1 _) (schattenNorm_one_mul_le_schattenNorm_two A B) 2
    _ = schattenNorm 2 A ^ 2 * schattenNorm 2 B ^ 2 := mul_pow _ _ 2
    _ = RCLike.re (Aᴴ * A).trace * RCLike.re (Bᴴ * B).trace := by
        rw [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul,
          schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]

/-- The positive semidefinite square root `CFC.sqrt` commutes with isometric conjugation
`A ↦ W * A * Wᴴ` (`Wᴴ * W = 1`). -/
theorem sqrt_conj_of_conjTranspose_mul_self [DecidableEq n] {W : Matrix m n 𝕜} (hW : Wᴴ * W = 1)
    (A : Matrix n n 𝕜) :
    CFC.sqrt (W * A * Wᴴ) = W * CFC.sqrt A * Wᴴ := by
  by_cases hA : A.PosSemidef
  · refine CFC.sqrt_unique ?_ ((posSemidef_cfc_sqrt A).mul_mul_conjTranspose_same W).nonneg
    calc (W * CFC.sqrt A * Wᴴ) * (W * CFC.sqrt A * Wᴴ)
        = W * CFC.sqrt A * (Wᴴ * W) * CFC.sqrt A * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * (CFC.sqrt A * CFC.sqrt A) * Wᴴ := by simp only [hW, Matrix.mul_one, Matrix.mul_assoc]
      _ = W * A * Wᴴ := by rw [CFC.sqrt_mul_sqrt_self A hA.nonneg]
  · have hWA : ¬ (0 ≤ W * A * Wᴴ) := by
      rw [nonneg_iff_posSemidef, posSemidef_conj_iff_of_conjTranspose_mul_self hW]
      exact hA
    have hA0 : ¬ (0 ≤ A) := by rwa [nonneg_iff_posSemidef]
    rw [CFC.sqrt_of_not_nonneg hWA, CFC.sqrt_of_not_nonneg hA0, Matrix.mul_zero,
      Matrix.zero_mul]

/-- Conjugation by an isometry `W` (`Wᴴ * W = 1`) preserves the Schatten-1 norm. -/
theorem schattenNorm_one_conj_of_conjTranspose_mul_self [DecidableEq m] [DecidableEq n]
    {W : Matrix m n 𝕜} (hW : Wᴴ * W = 1) (A : Matrix n n 𝕜) :
    schattenNorm 1 (W * A * Wᴴ) = schattenNorm 1 A := by
  have hgram : (W * A * Wᴴ)ᴴ * (W * A * Wᴴ) = W * (Aᴴ * A) * Wᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose]
    calc W * (Aᴴ * Wᴴ) * (W * A * Wᴴ)
        = W * Aᴴ * (Wᴴ * W) * A * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * (Aᴴ * A) * Wᴴ := by simp only [hW, Matrix.mul_one, Matrix.mul_assoc]
  rw [schattenNorm_one_eq_re_trace_sqrt_conjTranspose_mul,
    schattenNorm_one_eq_re_trace_sqrt_conjTranspose_mul, hgram,
    sqrt_conj_of_conjTranspose_mul_self hW, trace_conj_of_conjTranspose_mul_self hW]

/-- For every square matrix `A : Matrix n n 𝕜`, there exists a unitary matrix `U : unitaryGroup n 𝕜`
attaining `(A * U).trace = schattenNorm 1 A`. -/
theorem exists_unitary_trace_mul_eq_schattenNorm_one [DecidableEq n] (A : Matrix n n 𝕜) :
    ∃ U : unitaryGroup n 𝕜, (A * (U : Matrix n n 𝕜)).trace = (schattenNorm 1 A : 𝕜) := by
  let k := Fintype.card n
  let e : n ≃ Fin k := Fintype.equivFin n
  let E : Matrix (Fin k) n 𝕜 := Matrix.of fun i x ↦ if i = e x then 1 else 0
  have hEEt : E * Eᴴ = 1 := by
    ext i j
    simp only [E, Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.one_apply]
    have hsum : ∑ x : n, (if i = e x then (1 : 𝕜) else 0) * star (if j = e x then (1 : 𝕜) else 0) =
        ∑ m : Fin k, (if i = m then (1 : 𝕜) else 0) * star (if j = m then (1 : 𝕜) else 0) :=
      Fintype.sum_equiv e _ _ fun _ ↦ rfl
    rw [hsum, Fintype.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    · intro m hmi
      have him : i ≠ m := Ne.symm hmi
      simp [him]
  have hEtE : Eᴴ * E = 1 := by
    ext x y
    simp only [E, Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.one_apply]
    rw [Fintype.sum_eq_single (e x)]
    · by_cases hxy : x = y
      · subst hxy; simp
      · have hexy : e x ≠ e y := fun h ↦ hxy (e.injective h)
        simp [hxy, hexy]
    · intro i hi
      simp [hi]
  let A' : Matrix (Fin k) (Fin k) 𝕜 := E * A * Eᴴ
  obtain ⟨W, V, hA'⟩ := exists_unitary_mul_diagonal_mul_unitary A'
  let U' : unitaryGroup (Fin k) 𝕜 := star V * star W
  let Umat : Matrix n n 𝕜 := Eᴴ * (U' : Matrix (Fin k) (Fin k) 𝕜) * E
  have hUmem : Umat ∈ unitaryGroup n 𝕜 := by
    rw [mem_unitaryGroup_iff]
    simp only [Umat, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
    calc (Eᴴ * (U' : Matrix (Fin k) (Fin k) 𝕜) * E) *
          (Eᴴ * ((U' : Matrix (Fin k) (Fin k) 𝕜)ᴴ * E))
        = Eᴴ * (U' : Matrix (Fin k) (Fin k) 𝕜) * (E * Eᴴ) *
            (U' : Matrix (Fin k) (Fin k) 𝕜)ᴴ * E := by simp only [Matrix.mul_assoc]
      _ = Eᴴ * ((U' : Matrix (Fin k) (Fin k) 𝕜) * star (U' : Matrix (Fin k) (Fin k) 𝕜)) * E := by
            simp only [hEEt, Matrix.mul_one, star_eq_conjTranspose, Matrix.mul_assoc]
      _ = Eᴴ * E := by rw [mem_unitaryGroup_iff.mp U'.property, Matrix.mul_one]
      _ = 1 := hEtE
  refine ⟨⟨Umat, hUmem⟩, ?_⟩
  have htr1 : (A * Umat).trace = (A' * (U' : Matrix (Fin k) (Fin k) 𝕜)).trace := by
    dsimp only [Umat, A']
    calc (A * (Eᴴ * (U' : Matrix (Fin k) (Fin k) 𝕜) * E)).trace
        = (A * (Eᴴ * (U' : Matrix (Fin k) (Fin k) 𝕜)) * E).trace := by
            rw [← Matrix.mul_assoc A (Eᴴ * (U' : Matrix (Fin k) (Fin k) 𝕜)) E]
      _ = (E * (A * (Eᴴ * (U' : Matrix (Fin k) (Fin k) 𝕜)))).trace := trace_mul_comm _ E
      _ = (E * A * Eᴴ * (U' : Matrix (Fin k) (Fin k) 𝕜)).trace := by
            simp only [Matrix.mul_assoc]
  set D : Matrix (Fin k) (Fin k) 𝕜 :=
    diagonal (fun i : Fin k ↦ ((toEuclideanLin A').singularValues i : 𝕜))
  have hVinv : (V : Matrix (Fin k) (Fin k) 𝕜) * star (V : Matrix (Fin k) (Fin k) 𝕜) = 1 :=
    mem_unitaryGroup_iff.mp V.property
  have hWinv : star (W : Matrix (Fin k) (Fin k) 𝕜) * (W : Matrix (Fin k) (Fin k) 𝕜) = 1 :=
    mem_unitaryGroup_iff'.mp W.property
  have htr2 : (A' * (U' : Matrix (Fin k) (Fin k) 𝕜)).trace = D.trace := by
    rw [hA']
    change ((W : Matrix _ _ 𝕜) * D * (V : Matrix _ _ 𝕜) *
      (star (V : Matrix _ _ 𝕜) * star (W : Matrix _ _ 𝕜))).trace = D.trace
    calc ((W : Matrix _ _ 𝕜) * D * (V : Matrix _ _ 𝕜) *
            (star (V : Matrix _ _ 𝕜) * star (W : Matrix _ _ 𝕜))).trace
        = ((W : Matrix _ _ 𝕜) * D *
            ((V : Matrix _ _ 𝕜) * star (V : Matrix _ _ 𝕜)) *
            star (W : Matrix _ _ 𝕜)).trace := by simp only [Matrix.mul_assoc]
      _ = (((W : Matrix _ _ 𝕜) * D) * star (W : Matrix _ _ 𝕜)).trace := by
            rw [hVinv, Matrix.mul_one]
      _ = (star (W : Matrix _ _ 𝕜) * ((W : Matrix _ _ 𝕜) * D)).trace :=
            trace_mul_comm ((W : Matrix _ _ 𝕜) * D) (star (W : Matrix _ _ 𝕜))
      _ = (star (W : Matrix _ _ 𝕜) * (W : Matrix _ _ 𝕜) * D).trace := by
            rw [← Matrix.mul_assoc]
      _ = D.trace := by rw [hWinv, Matrix.one_mul]
  have hDtr : D.trace = (schattenNorm 1 A' : 𝕜) := by
    simp only [D, trace_diagonal, Matrix.schattenNorm_one, RCLike.ofReal_sum]
    exact Fintype.sum_equiv (finCongr (Fintype.card_fin k)).symm _ _ fun i ↦ rfl
  have hsch : schattenNorm 1 A' = schattenNorm 1 A :=
    schattenNorm_one_conj_of_conjTranspose_mul_self hEtE A
  rw [htr1, htr2, hDtr, hsch]

/-- **Unitary variational characterization of the Schatten-1 norm.** For any square matrix `A`,
`schattenNorm 1 A = sup_{U ∈ U(n)} re Tr(A * U)`. -/
theorem schattenNorm_one_eq_sSup_unitary_re_trace [DecidableEq n] (A : Matrix n n 𝕜) :
    schattenNorm 1 A =
      sSup { RCLike.re (A * (U : Matrix n n 𝕜)).trace | U : unitaryGroup n 𝕜 } := by
  obtain ⟨U₀, hU₀⟩ := exists_unitary_trace_mul_eq_schattenNorm_one A
  have hbdd : BddAbove { RCLike.re (A * (U : Matrix n n 𝕜)).trace | U : unitaryGroup n 𝕜 } := by
    refine ⟨schattenNorm 1 A, ?_⟩
    rintro _ ⟨U, rfl⟩
    exact (re_trace_le_schattenNorm_one _).trans_eq (schattenNorm_mul_unitary 1 A U)
  refine le_antisymm ?_ (csSup_le ⟨_, 1, rfl⟩ ?_)
  · have hmem : RCLike.re (A * (U₀ : Matrix n n 𝕜)).trace ∈
        { RCLike.re (A * (U : Matrix n n 𝕜)).trace | U : unitaryGroup n 𝕜 } := ⟨U₀, rfl⟩
    have hval : RCLike.re (A * (U₀ : Matrix n n 𝕜)).trace = schattenNorm 1 A := by
      rw [hU₀, RCLike.ofReal_re]
    exact hval ▸ le_csSup hbdd hmem
  · rintro _ ⟨U, rfl⟩
    exact (re_trace_le_schattenNorm_one _).trans_eq (schattenNorm_mul_unitary 1 A U)

end SchattenOneTrace

/-! ### Section 2: Quantum Trace Distance -/

section TraceDist

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The **quantum trace distance** `T(ρ, σ) = ‖ρ - σ‖₁ / 2` between square matrices. -/
def traceDist (ρ σ : Matrix n n 𝕜) : ℝ :=
  schattenNorm 1 (ρ - σ) / 2

/-- Definitional expansion of `Matrix.traceDist`. -/
theorem traceDist_def (ρ σ : Matrix n n 𝕜) :
    traceDist ρ σ = schattenNorm 1 (ρ - σ) / 2 := by rfl

/-- The trace distance from any matrix to itself is zero. -/
@[simp, grind =]
theorem traceDist_self (ρ : Matrix n n 𝕜) : traceDist ρ ρ = 0 := by
  rw [traceDist_def, sub_self, schattenNorm_zero zero_lt_one, zero_div]

/-- Trace distance is nonnegative. -/
theorem traceDist_nonneg (ρ σ : Matrix n n 𝕜) : 0 ≤ traceDist ρ σ :=
  div_nonneg (schattenNorm_nonneg 1 (ρ - σ)) zero_le_two

/-- Trace distance is symmetric. -/
theorem traceDist_comm (ρ σ : Matrix n n 𝕜) : traceDist ρ σ = traceDist σ ρ := by
  have hneg : σ - ρ = (-1 : 𝕜) • (ρ - σ) := by simp
  rw [traceDist_def, traceDist_def, hneg, schattenNorm_smul zero_lt_one (-1 : 𝕜), norm_neg,
    norm_one, one_mul]

/-- Trace distance vanishes if and only if the two matrices are equal. -/
@[simp, grind =]
theorem traceDist_eq_zero_iff {ρ σ : Matrix n n 𝕜} : traceDist ρ σ = 0 ↔ ρ = σ := by
  rw [traceDist_def, div_eq_zero_iff, schattenNorm_eq_zero_iff zero_lt_one, sub_eq_zero]
  norm_num

/-- Triangle inequality for trace distance. -/
theorem traceDist_triangle (ρ σ τ : Matrix n n 𝕜) :
    traceDist ρ τ ≤ traceDist ρ σ + traceDist σ τ := by
  have hsub : ρ - τ = (ρ - σ) + (σ - τ) := (sub_add_sub_cancel ρ σ τ).symm
  have htri := schattenNorm_add_le le_rfl (ρ - σ) (σ - τ)
  rw [← hsub] at htri
  rw [traceDist_def, traceDist_def, traceDist_def]
  linarith

/-- Conjugation by an isometry `W` (`Wᴴ * W = 1`) preserves trace distance. -/
theorem traceDist_conj_of_conjTranspose_mul_self {W : Matrix m n 𝕜} (hW : Wᴴ * W = 1)
    (ρ σ : Matrix n n 𝕜) :
    traceDist (W * ρ * Wᴴ) (W * σ * Wᴴ) = traceDist ρ σ := by
  have hsub : W * ρ * Wᴴ - W * σ * Wᴴ = W * (ρ - σ) * Wᴴ := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  rw [traceDist_def, traceDist_def, hsub, schattenNorm_one_conj_of_conjTranspose_mul_self hW]

/-- Between any two density matrices, the trace distance is at most `1`. -/
theorem IsDensityMatrix.traceDist_le_one {ρ σ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) : traceDist ρ σ ≤ 1 := by
  have hsub : ρ - σ = ρ + (-1 : 𝕜) • σ := by simp [sub_eq_add_neg]
  have hbound : schattenNorm 1 (ρ - σ) ≤ 2 := by
    calc schattenNorm 1 (ρ - σ)
        = schattenNorm 1 (ρ + (-1 : 𝕜) • σ) := by rw [← hsub]
      _ ≤ schattenNorm 1 ρ + schattenNorm 1 ((-1 : 𝕜) • σ) := schattenNorm_add_le le_rfl _ _
      _ = 1 + 1 := by
          rw [hρ.schattenNorm_one, schattenNorm_smul zero_lt_one, norm_neg, norm_one, one_mul,
            hσ.schattenNorm_one]
      _ = 2 := by norm_num
  rw [traceDist_def]
  linarith

end TraceDist

/-! ### Section 3: Uhlmann–Jozsa Root Fidelity and Quantum Fidelity -/

section Fidelity

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The **root fidelity** `√F(ρ, σ) = ‖ρ^{1/2} σ^{1/2}‖₁` between square matrices. -/
def rootFidelity (ρ σ : Matrix n n 𝕜) : ℝ :=
  schattenNorm 1 (CFC.sqrt ρ * CFC.sqrt σ)

/-- Definitional expansion of `Matrix.rootFidelity`. -/
theorem rootFidelity_def (ρ σ : Matrix n n 𝕜) :
    rootFidelity ρ σ = schattenNorm 1 (CFC.sqrt ρ * CFC.sqrt σ) := by rfl

/-- Root fidelity with zero on the left vanishes. -/
@[simp, grind =]
theorem rootFidelity_zero_left (σ : Matrix n n 𝕜) : rootFidelity 0 σ = 0 := by
  rw [rootFidelity_def, CFC.sqrt_zero, Matrix.zero_mul, schattenNorm_zero zero_lt_one]

/-- Root fidelity with zero on the right vanishes. -/
@[simp, grind =]
theorem rootFidelity_zero_right (ρ : Matrix n n 𝕜) : rootFidelity ρ 0 = 0 := by
  rw [rootFidelity_def, CFC.sqrt_zero, Matrix.mul_zero, schattenNorm_zero zero_lt_one]

/-- Root fidelity is nonnegative. -/
theorem rootFidelity_nonneg (ρ σ : Matrix n n 𝕜) : 0 ≤ rootFidelity ρ σ :=
  schattenNorm_nonneg 1 _

/-- Root fidelity is symmetric (`‖ρ^{1/2} σ^{1/2}‖₁ = ‖σ^{1/2} ρ^{1/2}‖₁`). -/
theorem rootFidelity_comm (ρ σ : Matrix n n 𝕜) : rootFidelity ρ σ = rootFidelity σ ρ := by
  rw [rootFidelity_def, rootFidelity_def,
    ← schattenNorm_conjTranspose zero_lt_one (CFC.sqrt ρ * CFC.sqrt σ), conjTranspose_mul,
    (isHermitian_cfc_sqrt ρ).eq, (isHermitian_cfc_sqrt σ).eq]

/-- For a positive semidefinite matrix `ρ`, `rootFidelity ρ ρ = re Tr(ρ)`. -/
theorem PosSemidef.rootFidelity_self {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) :
    rootFidelity ρ ρ = RCLike.re ρ.trace := by
  rw [rootFidelity_def, CFC.sqrt_mul_sqrt_self ρ hρ.nonneg, hρ.schattenNorm_one]

/-- For a density matrix `ρ`, `rootFidelity ρ ρ = 1`. -/
theorem IsDensityMatrix.rootFidelity_self {ρ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) :
    rootFidelity ρ ρ = 1 := by
  rw [hρ.posSemidef.rootFidelity_self, hρ.re_trace]

private lemma rootFidelity_sq_le_mul_re_trace {ρ σ : Matrix n n 𝕜} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) :
    rootFidelity ρ σ ^ 2 ≤ RCLike.re ρ.trace * RCLike.re σ.trace := by
  rw [rootFidelity_def]
  calc schattenNorm 1 (CFC.sqrt ρ * CFC.sqrt σ) ^ 2
      ≤ RCLike.re ((CFC.sqrt ρ)ᴴ * CFC.sqrt ρ).trace *
          RCLike.re ((CFC.sqrt σ)ᴴ * CFC.sqrt σ).trace :=
        schattenNorm_one_mul_sq_le_re_trace (CFC.sqrt ρ) (CFC.sqrt σ)
    _ = RCLike.re ρ.trace * RCLike.re σ.trace := by
        rw [(isHermitian_cfc_sqrt ρ).eq, (isHermitian_cfc_sqrt σ).eq,
          CFC.sqrt_mul_sqrt_self ρ hρ.nonneg, CFC.sqrt_mul_sqrt_self σ hσ.nonneg]

/-- Between any two density matrices, the root fidelity is at most `1`. -/
theorem IsDensityMatrix.rootFidelity_le_one {ρ σ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) : rootFidelity ρ σ ≤ 1 := by
  have hsq : rootFidelity ρ σ ^ 2 ≤ 1 ^ 2 := by
    calc rootFidelity ρ σ ^ 2
        ≤ RCLike.re ρ.trace * RCLike.re σ.trace :=
          rootFidelity_sq_le_mul_re_trace hρ.posSemidef hσ.posSemidef
      _ = 1 ^ 2 := by rw [hρ.re_trace, hσ.re_trace]; norm_num
  exact (sq_le_sq₀ (rootFidelity_nonneg ρ σ) zero_le_one).mp hsq

/-- **Jozsa's asymmetric square-root trace formula for root fidelity.** Whenever `σ` is positive
semidefinite, `rootFidelity ρ σ = re Tr((ρ^{1/2} σ ρ^{1/2})^{1/2})`. -/
theorem PosSemidef.rootFidelity_eq_re_trace_sqrt {ρ σ : Matrix n n 𝕜} (hσ : σ.PosSemidef) :
    rootFidelity ρ σ = RCLike.re (CFC.sqrt (CFC.sqrt ρ * σ * CFC.sqrt ρ)).trace := by
  rw [rootFidelity_def, schattenNorm_one_eq_re_trace_sqrt_mul_conjTranspose]
  have hprod : (CFC.sqrt ρ * CFC.sqrt σ) * (CFC.sqrt ρ * CFC.sqrt σ)ᴴ =
      CFC.sqrt ρ * σ * CFC.sqrt ρ := by
    rw [conjTranspose_mul, (isHermitian_cfc_sqrt ρ).eq, (isHermitian_cfc_sqrt σ).eq]
    calc CFC.sqrt ρ * CFC.sqrt σ * (CFC.sqrt σ * CFC.sqrt ρ)
        = CFC.sqrt ρ * (CFC.sqrt σ * CFC.sqrt σ) * CFC.sqrt ρ := by simp only [Matrix.mul_assoc]
      _ = CFC.sqrt ρ * σ * CFC.sqrt ρ := by rw [CFC.sqrt_mul_sqrt_self σ hσ.nonneg]
  rw [hprod]

/-- For positive semidefinite matrices `ρ` and `σ`, `rootFidelity ρ σ = 0` if and only if
`ρ * σ = 0` (orthogonal supports). -/
theorem PosSemidef.rootFidelity_eq_zero_iff_mul_eq_zero {ρ σ : Matrix n n 𝕜} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) : rootFidelity ρ σ = 0 ↔ ρ * σ = 0 := by
  rw [rootFidelity_def, schattenNorm_eq_zero_iff zero_lt_one]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc ρ * σ = (CFC.sqrt ρ * CFC.sqrt ρ) * (CFC.sqrt σ * CFC.sqrt σ) := by
          rw [CFC.sqrt_mul_sqrt_self ρ hρ.nonneg, CFC.sqrt_mul_sqrt_self σ hσ.nonneg]
      _ = CFC.sqrt ρ * (CFC.sqrt ρ * CFC.sqrt σ) * CFC.sqrt σ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]
  · set X := CFC.sqrt ρ * CFC.sqrt σ
    have hXXt : X * Xᴴ = CFC.sqrt ρ * σ * CFC.sqrt ρ := by
      dsimp only [X]
      rw [conjTranspose_mul, (isHermitian_cfc_sqrt ρ).eq, (isHermitian_cfc_sqrt σ).eq]
      calc CFC.sqrt ρ * CFC.sqrt σ * (CFC.sqrt σ * CFC.sqrt ρ)
          = CFC.sqrt ρ * (CFC.sqrt σ * CFC.sqrt σ) * CFC.sqrt ρ := by simp only [Matrix.mul_assoc]
        _ = CFC.sqrt ρ * σ * CFC.sqrt ρ := by rw [CFC.sqrt_mul_sqrt_self σ hσ.nonneg]
    have hXXt_herm : (X * Xᴴ)ᴴ = X * Xᴴ := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
    have hsq0 : (X * Xᴴ)ᴴ * (X * Xᴴ) = 0 := by
      rw [hXXt_herm, hXXt]
      calc CFC.sqrt ρ * σ * CFC.sqrt ρ * (CFC.sqrt ρ * σ * CFC.sqrt ρ)
          = CFC.sqrt ρ * σ * (CFC.sqrt ρ * CFC.sqrt ρ) * σ * CFC.sqrt ρ := by
              simp only [Matrix.mul_assoc]
        _ = CFC.sqrt ρ * σ * (ρ * σ) * CFC.sqrt ρ := by
              rw [CFC.sqrt_mul_sqrt_self ρ hρ.nonneg, Matrix.mul_assoc (CFC.sqrt ρ * σ) ρ σ]
        _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]
    have hXh0 : (Xᴴ)ᴴ * Xᴴ = 0 := by
      simpa only [conjTranspose_conjTranspose] using conjTranspose_mul_self_eq_zero.mp hsq0
    exact conjTranspose_eq_zero.mp (conjTranspose_mul_self_eq_zero.mp hXh0)

/-- Conjugation by an isometry `W` (`Wᴴ * W = 1`) preserves root fidelity. -/
theorem rootFidelity_conj_of_conjTranspose_mul_self {W : Matrix m n 𝕜} (hW : Wᴴ * W = 1)
    (ρ σ : Matrix n n 𝕜) :
    rootFidelity (W * ρ * Wᴴ) (W * σ * Wᴴ) = rootFidelity ρ σ := by
  rw [rootFidelity_def, rootFidelity_def, sqrt_conj_of_conjTranspose_mul_self hW,
    sqrt_conj_of_conjTranspose_mul_self hW]
  have hmul : (W * CFC.sqrt ρ * Wᴴ) * (W * CFC.sqrt σ * Wᴴ) =
      W * (CFC.sqrt ρ * CFC.sqrt σ) * Wᴴ := by
    calc (W * CFC.sqrt ρ * Wᴴ) * (W * CFC.sqrt σ * Wᴴ)
        = W * CFC.sqrt ρ * (Wᴴ * W) * CFC.sqrt σ * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * (CFC.sqrt ρ * CFC.sqrt σ) * Wᴴ := by simp only [hW, Matrix.mul_one, Matrix.mul_assoc]
  rw [hmul, schattenNorm_one_conj_of_conjTranspose_mul_self hW]

/-- **Uhlmann unitary variational formula for root fidelity.** -/
theorem rootFidelity_eq_sSup_unitary_re_trace (ρ σ : Matrix n n 𝕜) :
    rootFidelity ρ σ =
      sSup { RCLike.re (CFC.sqrt ρ * CFC.sqrt σ * (U : Matrix n n 𝕜)).trace |
        U : unitaryGroup n 𝕜 } := by
  rw [rootFidelity_def]
  exact schattenNorm_one_eq_sSup_unitary_re_trace (CFC.sqrt ρ * CFC.sqrt σ)

/-- The **Uhlmann–Jozsa quantum fidelity** `F(ρ, σ) = (‖ρ^{1/2} σ^{1/2}‖₁)²` (squared fidelity
convention). -/
def quantumFidelity (ρ σ : Matrix n n 𝕜) : ℝ :=
  rootFidelity ρ σ ^ 2

/-- Definitional expansion of `Matrix.quantumFidelity`. -/
theorem quantumFidelity_def (ρ σ : Matrix n n 𝕜) :
    quantumFidelity ρ σ = rootFidelity ρ σ ^ 2 := by rfl

/-- The square root of `quantumFidelity ρ σ` recovers `rootFidelity ρ σ`. -/
@[simp, grind =]
theorem sqrt_quantumFidelity (ρ σ : Matrix n n 𝕜) :
    √(quantumFidelity ρ σ) = rootFidelity ρ σ := by
  rw [quantumFidelity_def, Real.sqrt_sq (rootFidelity_nonneg ρ σ)]

/-- Quantum fidelity with zero on the left vanishes. -/
@[simp, grind =]
theorem quantumFidelity_zero_left (σ : Matrix n n 𝕜) : quantumFidelity 0 σ = 0 := by
  simp [quantumFidelity_def]

/-- Quantum fidelity with zero on the right vanishes. -/
@[simp, grind =]
theorem quantumFidelity_zero_right (ρ : Matrix n n 𝕜) : quantumFidelity ρ 0 = 0 := by
  simp [quantumFidelity_def]

/-- Quantum fidelity is nonnegative. -/
theorem quantumFidelity_nonneg (ρ σ : Matrix n n 𝕜) : 0 ≤ quantumFidelity ρ σ :=
  sq_nonneg _

/-- Quantum fidelity is symmetric (`F(ρ, σ) = F(σ, ρ)`). -/
theorem quantumFidelity_comm (ρ σ : Matrix n n 𝕜) :
    quantumFidelity ρ σ = quantumFidelity σ ρ := by
  rw [quantumFidelity_def, quantumFidelity_def, rootFidelity_comm]

/-- For a density matrix `ρ`, `quantumFidelity ρ ρ = 1`. -/
theorem IsDensityMatrix.quantumFidelity_self {ρ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) :
    quantumFidelity ρ ρ = 1 := by
  rw [quantumFidelity_def, hρ.rootFidelity_self, one_pow]

/-- Between any two density matrices, the quantum fidelity is at most `1`. -/
theorem IsDensityMatrix.quantumFidelity_le_one {ρ σ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) : quantumFidelity ρ σ ≤ 1 := by
  rw [quantumFidelity_def]
  exact (pow_le_pow_left₀ (rootFidelity_nonneg ρ σ) (hρ.rootFidelity_le_one hσ) 2).trans_eq
    (one_pow 2)

/-- **Uhlmann–Jozsa square-root trace formula for quantum fidelity.** Whenever `σ` is positive
semidefinite, `quantumFidelity ρ σ = (re Tr((ρ^{1/2} σ ρ^{1/2})^{1/2}))²`. -/
theorem PosSemidef.quantumFidelity_eq_sq_re_trace_sqrt {ρ σ : Matrix n n 𝕜} (hσ : σ.PosSemidef) :
    quantumFidelity ρ σ = RCLike.re (CFC.sqrt (CFC.sqrt ρ * σ * CFC.sqrt ρ)).trace ^ 2 := by
  rw [quantumFidelity_def, hσ.rootFidelity_eq_re_trace_sqrt]

/-- For positive semidefinite matrices `ρ` and `σ`, `quantumFidelity ρ σ = 0 ↔ ρ * σ = 0`. -/
theorem PosSemidef.quantumFidelity_eq_zero_iff_mul_eq_zero {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    quantumFidelity ρ σ = 0 ↔ ρ * σ = 0 := by
  rw [quantumFidelity_def, sq_eq_zero_iff, hρ.rootFidelity_eq_zero_iff_mul_eq_zero hσ]

/-- Conjugation by an isometry `W` (`Wᴴ * W = 1`) preserves quantum fidelity. -/
theorem quantumFidelity_conj_of_conjTranspose_mul_self {W : Matrix m n 𝕜} (hW : Wᴴ * W = 1)
    (ρ σ : Matrix n n 𝕜) :
    quantumFidelity (W * ρ * Wᴴ) (W * σ * Wᴴ) = quantumFidelity ρ σ := by
  rw [quantumFidelity_def, quantumFidelity_def, rootFidelity_conj_of_conjTranspose_mul_self hW]

/-- **Uhlmann unitary variational formula for squared quantum fidelity:**
`quantumFidelity ρ σ = sup_{U ∈ U(n)} ‖Tr(ρ^{1/2} σ^{1/2} U)‖²`. -/
theorem quantumFidelity_eq_sSup_unitary_norm_trace_sq (ρ σ : Matrix n n 𝕜) :
    quantumFidelity ρ σ =
      sSup { ‖(CFC.sqrt ρ * CFC.sqrt σ * (U : Matrix n n 𝕜)).trace‖ ^ 2 |
        U : unitaryGroup n 𝕜 } := by
  set X := CFC.sqrt ρ * CFC.sqrt σ
  obtain ⟨U₀, hU₀⟩ := exists_unitary_trace_mul_eq_schattenNorm_one X
  have hle (U : unitaryGroup n 𝕜) :
      ‖(X * (U : Matrix n n 𝕜)).trace‖ ^ 2 ≤ quantumFidelity ρ σ := by
    rw [quantumFidelity_def, rootFidelity_def]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_trace_le_schattenNorm_one _).trans_eq (schattenNorm_mul_unitary 1 X U)) 2
  refine le_antisymm ?_ (csSup_le ⟨_, 1, rfl⟩ fun _ ⟨U, hU⟩ ↦ hU ▸ hle U)
  have hval : ‖(X * (U₀ : Matrix n n 𝕜)).trace‖ ^ 2 = quantumFidelity ρ σ := by
    rw [hU₀, RCLike.norm_ofReal, abs_of_nonneg (schattenNorm_nonneg 1 X), quantumFidelity_def,
      rootFidelity_def]
  exact hval ▸ le_csSup ⟨quantumFidelity ρ σ, fun _ ⟨U, hU⟩ ↦ hU ▸ hle U⟩ ⟨U₀, rfl⟩

end Fidelity

/-! ### Section 4: Fuchs–van de Graaf Inequalities, Pure States, and Qubit Witnesses -/

section FuchsVanDeGraaf

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Fuchs–van de Graaf upper bound (1999).** For any density matrices `ρ` and `σ`,
`traceDist ρ σ ≤ √(1 - quantumFidelity ρ σ)`. -/
theorem IsDensityMatrix.traceDist_le_sqrt_one_sub_quantumFidelity {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    traceDist ρ σ ≤ √(1 - quantumFidelity ρ σ) := by
  obtain ⟨U, hU⟩ := exists_unitary_trace_mul_eq_schattenNorm_one (CFC.sqrt ρ * CFC.sqrt σ)
  set A : Matrix n n 𝕜 := CFC.sqrt ρ
  set B : Matrix n n 𝕜 := CFC.sqrt σ * (U : Matrix n n 𝕜)
  have hAh : Aᴴ = A := isHermitian_cfc_sqrt ρ
  have hAAt : A * Aᴴ = ρ := by rw [hAh, CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg]
  have hAtA : Aᴴ * A = ρ := by rw [hAh, CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg]
  have hUUt : (U : Matrix n n 𝕜) * (U : Matrix n n 𝕜)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U.property
  have hUtU : (U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property
  have hBBt : B * Bᴴ = σ := by
    dsimp only [B]
    rw [conjTranspose_mul, (isHermitian_cfc_sqrt σ).eq]
    calc CFC.sqrt σ * (U : Matrix n n 𝕜) * ((U : Matrix n n 𝕜)ᴴ * CFC.sqrt σ)
        = CFC.sqrt σ * ((U : Matrix n n 𝕜) * (U : Matrix n n 𝕜)ᴴ) * CFC.sqrt σ := by
            simp only [Matrix.mul_assoc]
      _ = CFC.sqrt σ * CFC.sqrt σ := by rw [hUUt, Matrix.mul_one]
      _ = σ := CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg
  have htrBtB : RCLike.re (Bᴴ * B).trace = 1 := by
    rw [trace_mul_comm Bᴴ B, hBBt, hσ.re_trace]
  have htrAtB : (Aᴴ * B).trace = (rootFidelity ρ σ : 𝕜) := by
    dsimp only [A, B]
    rw [hAh, ← Matrix.mul_assoc, hU, rootFidelity_def]
  have htrBtA : (Bᴴ * A).trace = (rootFidelity ρ σ : 𝕜) := by
    have hconj : (Bᴴ * A)ᴴ = Aᴴ * B := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [← conjTranspose_conjTranspose (Bᴴ * A), hconj, trace_conjTranspose, htrAtB,
      RCLike.star_def, RCLike.conj_ofReal]
  have hident : (A + B) * (A - B)ᴴ + (A - B) * (A + B)ᴴ = (2 : 𝕜) • (ρ - σ) := by
    rw [conjTranspose_sub, conjTranspose_add, ← hAAt, ← hBBt, two_smul]
    noncomm_ring
  have hnorm1 : 2 * schattenNorm 1 (ρ - σ) ≤
      2 * (schattenNorm 2 (A + B) * schattenNorm 2 (A - B)) := by
    have h2 : ‖(2 : 𝕜)‖ = 2 := by norm_num
    calc 2 * schattenNorm 1 (ρ - σ)
        = schattenNorm 1 ((2 : 𝕜) • (ρ - σ)) := by
            rw [schattenNorm_smul zero_lt_one, h2]
      _ = schattenNorm 1 ((A + B) * (A - B)ᴴ + (A - B) * (A + B)ᴴ) := by rw [hident]
      _ ≤ schattenNorm 1 ((A + B) * (A - B)ᴴ) + schattenNorm 1 ((A - B) * (A + B)ᴴ) :=
            schattenNorm_add_le le_rfl _ _
      _ ≤ schattenNorm 2 (A + B) * schattenNorm 2 (A - B)ᴴ +
            schattenNorm 2 (A - B) * schattenNorm 2 (A + B)ᴴ :=
            add_le_add (schattenNorm_one_mul_le_schattenNorm_two _ _)
              (schattenNorm_one_mul_le_schattenNorm_two _ _)
      _ = 2 * (schattenNorm 2 (A + B) * schattenNorm 2 (A - B)) := by
            rw [schattenNorm_conjTranspose zero_lt_two, schattenNorm_conjTranspose zero_lt_two]
            ring
  have hplus : schattenNorm 2 (A + B) ^ 2 = 2 * (1 + rootFidelity ρ σ) := by
    rw [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]
    have hexp : (A + B)ᴴ * (A + B) = Aᴴ * A + Aᴴ * B + Bᴴ * A + Bᴴ * B := by
      rw [conjTranspose_add]
      noncomm_ring
    rw [hexp, trace_add, trace_add, trace_add, map_add, map_add, map_add, hAtA, hρ.re_trace,
      htrAtB, htrBtA, RCLike.ofReal_re, htrBtB]
    ring
  have hminus : schattenNorm 2 (A - B) ^ 2 = 2 * (1 - rootFidelity ρ σ) := by
    rw [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]
    have hexp : (A - B)ᴴ * (A - B) = Aᴴ * A - Aᴴ * B - Bᴴ * A + Bᴴ * B := by
      rw [conjTranspose_sub]
      noncomm_ring
    rw [hexp, trace_add, trace_sub, trace_sub, map_add, map_sub, map_sub, hAtA, hρ.re_trace,
      htrAtB, htrBtA, RCLike.ofReal_re, htrBtB]
    ring
  have htd_le : traceDist ρ σ ≤ schattenNorm 2 (A + B) * schattenNorm 2 (A - B) / 2 := by
    rw [traceDist_def]
    linarith
  have hsq : traceDist ρ σ ^ 2 ≤ 1 - quantumFidelity ρ σ := by
    calc traceDist ρ σ ^ 2
        ≤ (schattenNorm 2 (A + B) * schattenNorm 2 (A - B) / 2) ^ 2 :=
          pow_le_pow_left₀ (traceDist_nonneg ρ σ) htd_le 2
      _ = schattenNorm 2 (A + B) ^ 2 * schattenNorm 2 (A - B) ^ 2 / 4 := by ring
      _ = 2 * (1 + rootFidelity ρ σ) * (2 * (1 - rootFidelity ρ σ)) / 4 := by rw [hplus, hminus]
      _ = 1 - quantumFidelity ρ σ := by rw [quantumFidelity_def]; ring
  calc traceDist ρ σ = √(traceDist ρ σ ^ 2) := (Real.sqrt_sq (traceDist_nonneg ρ σ)).symm
    _ ≤ √(1 - quantumFidelity ρ σ) := Real.sqrt_le_sqrt hsq

/-- **Fuchs–van de Graaf lower bound (1999).** For any density matrices `ρ` and `σ`,
`1 - rootFidelity ρ σ ≤ traceDist ρ σ`. -/
theorem IsDensityMatrix.one_sub_rootFidelity_le_traceDist {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    1 - rootFidelity ρ σ ≤ traceDist ρ σ := by
  set A : Matrix n n 𝕜 := CFC.sqrt ρ
  set B : Matrix n n 𝕜 := CFC.sqrt σ
  have hA : A.PosSemidef := posSemidef_cfc_sqrt ρ
  have hB : B.PosSemidef := posSemidef_cfc_sqrt σ
  have hAA : A * A = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg
  have hBB : B * B = σ := CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg
  set H : Matrix n n 𝕜 := A - B
  have hH : H.IsHermitian := hA.isHermitian.sub hB.isHermitian
  set S : Matrix n n 𝕜 := polarFactor H
  have hupper : RCLike.re (S * (ρ - σ)).trace ≤ 2 * traceDist ρ σ := by
    calc RCLike.re (S * (ρ - σ)).trace
        ≤ schattenNorm 1 (S * (ρ - σ)) := re_trace_le_schattenNorm_one _
      _ ≤ ‖S‖ * schattenNorm 1 (ρ - σ) := schattenNorm_mul_le_l2_opNorm_mul zero_lt_one S (ρ - σ)
      _ ≤ 1 * schattenNorm 1 (ρ - σ) :=
          mul_le_mul_of_nonneg_right (l2_opNorm_polarFactor_le_one H) (schattenNorm_nonneg 1 _)
      _ = 2 * traceDist ρ σ := by rw [traceDist_def]; ring
  have hanticomm : H * (A + B) + (A + B) * H = (ρ - σ) + (ρ - σ) := by
    dsimp only [H]
    rw [← hAA, ← hBB]
    noncomm_ring
  have hStr : RCLike.re (S * (ρ - σ)).trace =
      RCLike.re (cfc (abs : ℝ → ℝ) H * (A + B)).trace := by
    have h2 : (S * (ρ - σ)).trace + (S * (ρ - σ)).trace =
        (cfc (abs : ℝ → ℝ) H * (A + B)).trace + (cfc (abs : ℝ → ℝ) H * (A + B)).trace := by
      calc (S * (ρ - σ)).trace + (S * (ρ - σ)).trace
          = (S * ((ρ - σ) + (ρ - σ))).trace := by rw [Matrix.mul_add, trace_add]
        _ = (S * (H * (A + B) + (A + B) * H)).trace := by rw [hanticomm]
        _ = (S * H * (A + B)).trace + (S * (A + B) * H).trace := by
              rw [Matrix.mul_add, trace_add, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = (cfc (abs : ℝ → ℝ) H * (A + B)).trace + (H * S * (A + B)).trace := by
              rw [PaperLib.Matrix.IsHermitian.polarFactor_mul_self_eq_cfc_abs hH,
                trace_mul_comm (S * (A + B)) H, Matrix.mul_assoc]
        _ = (cfc (abs : ℝ → ℝ) H * (A + B)).trace + (cfc (abs : ℝ → ℝ) H * (A + B)).trace := by
              rw [PaperLib.Matrix.IsHermitian.mul_polarFactor_eq_cfc_abs hH]
    have hre := congrArg RCLike.re h2
    rw [map_add, map_add] at hre
    linarith
  let U : Matrix n n 𝕜 := hH.eigenvectorUnitary
  have hUtU : Uᴴ * U = 1 := by
    simpa only [U, star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp
        hH.eigenvectorUnitary.property
  have hcfc_tr (f : ℝ → ℝ) (M : Matrix n n 𝕜) :
      RCLike.re (cfc f H * M).trace =
        ∑ i : n, f (hH.eigenvalues i) * RCLike.re ((Uᴴ * M * U) i i) := by
    rw [hH.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    change RCLike.re ((U * diagonal (RCLike.ofReal ∘ f ∘ hH.eigenvalues) * Uᴴ) * M).trace = _
    have hcyc : ((U * diagonal (RCLike.ofReal ∘ f ∘ hH.eigenvalues) * Uᴴ) * M).trace =
        (diagonal (RCLike.ofReal ∘ f ∘ hH.eigenvalues) * (Uᴴ * M * U)).trace := by
      calc ((U * diagonal (RCLike.ofReal ∘ f ∘ hH.eigenvalues) * Uᴴ) * M).trace
          = (U * (diagonal (RCLike.ofReal ∘ f ∘ hH.eigenvalues) * Uᴴ * M)).trace := by
              simp only [Matrix.mul_assoc]
        _ = (diagonal (RCLike.ofReal ∘ f ∘ hH.eigenvalues) * (Uᴴ * M * U)).trace := by
              rw [trace_mul_comm U]
              simp only [Matrix.mul_assoc]
    have hdiag_tr : (diagonal (RCLike.ofReal ∘ f ∘ hH.eigenvalues) * (Uᴴ * M * U)).trace =
        ∑ i : n, (f (hH.eigenvalues i) : 𝕜) * (Uᴴ * M * U) i i := by
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, diagonal_apply]
      rw [Fintype.sum_eq_single i]
      · simp
      · intro j hji
        have hij : i ≠ j := Ne.symm hji
        simp [hij]
    rw [hcyc, hdiag_tr, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.re_ofReal_mul]
  have hUHU : Uᴴ * H * U = diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    have hspec : H = U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := hH.spectral_theorem
    conv_lhs => rw [hspec]
    calc Uᴴ * (U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ) * U
        = (Uᴴ * U) * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (Uᴴ * U) := by
            simp only [Matrix.mul_assoc]
      _ = diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by rw [hUtU, Matrix.one_mul, Matrix.mul_one]
  have hsum_le : RCLike.re (H * H).trace ≤ RCLike.re (cfc (abs : ℝ → ℝ) H * (A + B)).trace := by
    have hid : cfc (id : ℝ → ℝ) H = H := cfc_id' ℝ H hH.isSelfAdjoint
    have hHH : RCLike.re (H * H).trace = ∑ i : n, hH.eigenvalues i ^ 2 := by
      nth_rw 1 [← hid]
      rw [hcfc_tr id H, hUHU]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [sq]
    rw [hHH, hcfc_tr abs (A + B)]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    set a := RCLike.re ((Uᴴ * A * U) i i)
    set b := RCLike.re ((Uᴴ * B * U) i i)
    have ha : 0 ≤ a := RCLike.nonneg_iff.mp (hA.conjTranspose_mul_mul_same U).diag_nonneg |>.1
    have hb : 0 ≤ b := RCLike.nonneg_iff.mp (hB.conjTranspose_mul_mul_same U).diag_nonneg |>.1
    have hab_add : RCLike.re ((Uᴴ * (A + B) * U) i i) = a + b := by
      simp [Matrix.mul_add, Matrix.add_mul, a, b]
    have hab_sub : a - b = hH.eigenvalues i := by
      have hsub : (Uᴴ * A * U) i i - (Uᴴ * B * U) i i = (Uᴴ * H * U) i i := by
        simp [H, Matrix.mul_sub, Matrix.sub_mul]
      have hre := congrArg RCLike.re hsub
      rw [hUHU, diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_re, map_sub] at hre
      exact hre
    rw [hab_add]
    have habs_le : |hH.eigenvalues i| ≤ a + b := by
      rw [← hab_sub]
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg ha, abs_of_nonneg hb])
    calc hH.eigenvalues i ^ 2
        = |hH.eigenvalues i| * |hH.eigenvalues i| := by rw [← sq, sq_abs]
      _ ≤ |hH.eigenvalues i| * (a + b) :=
          mul_le_mul_of_nonneg_left habs_le (abs_nonneg _)
  have hHH_eq : RCLike.re (H * H).trace = 2 - 2 * RCLike.re (A * B).trace := by
    have hexp : H * H = ρ - A * B - B * A + σ := by
      dsimp only [H]
      rw [← hAA, ← hBB]
      noncomm_ring
    rw [hexp, trace_add, trace_sub, trace_sub, map_add, map_sub, map_sub, trace_mul_comm B A,
      hρ.re_trace, hσ.re_trace]
    ring
  have hAB_le : RCLike.re (A * B).trace ≤ rootFidelity ρ σ := by
    rw [rootFidelity_def]
    exact re_trace_le_schattenNorm_one (A * B)
  linarith

/-- Between density matrices, `quantumFidelity ρ σ = 1` if and only if `ρ = σ`. -/
theorem IsDensityMatrix.quantumFidelity_eq_one_iff {ρ σ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) : quantumFidelity ρ σ = 1 ↔ ρ = σ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hρ.quantumFidelity_self⟩
  have htd := hρ.traceDist_le_sqrt_one_sub_quantumFidelity hσ
  rw [h, sub_self, Real.sqrt_zero] at htd
  exact traceDist_eq_zero_iff.mp (le_antisymm htd (traceDist_nonneg ρ σ))

/-- Between density matrices, `rootFidelity ρ σ = 1` if and only if `ρ = σ`. -/
theorem IsDensityMatrix.rootFidelity_eq_one_iff {ρ σ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) : rootFidelity ρ σ = 1 ↔ ρ = σ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hρ.rootFidelity_self⟩
  exact (hρ.quantumFidelity_eq_one_iff hσ).mp (by rw [quantumFidelity_def, h, one_pow])

end FuchsVanDeGraaf

/-! #### Rank-One Pure States and Exact Fidelity / Trace Distance Formulas -/

section PureStatesBasic

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

private lemma star_dotProduct_self_eq_sum_norm_sq (ψ : n → 𝕜) :
    star ψ ⬝ᵥ ψ = ((∑ i : n, ‖ψ i‖ ^ 2 : ℝ) : 𝕜) := by
  rw [dotProduct, RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow]

private lemma vecMulVec_mul_vecMulVec_star (u v w z : n → 𝕜) :
    vecMulVec u (star v) * vecMulVec w (star z) = (star v ⬝ᵥ w) • vecMulVec u (star z) := by
  rw [vecMulVec_mul_vecMulVec]
  ext i j
  simp [vecMulVec_apply, mul_left_comm]

/-- For a unit vector `ψ` (`∑ i, ‖ψ i‖² = 1`), the rank-one projector `vecMulVec ψ (star ψ)` is a
density matrix. -/
theorem isDensityMatrix_vecMulVec_of_norm_sq {ψ : n → 𝕜} (hψ : ∑ i : n, ‖ψ i‖ ^ 2 = 1) :
    (vecMulVec ψ (star ψ)).IsDensityMatrix := by
  let C : Matrix n Unit 𝕜 := Matrix.of fun i _ ↦ ψ i
  have hCC : C * Cᴴ = vecMulVec ψ (star ψ) := by
    ext i j
    simp [C, Matrix.mul_apply, vecMulVec_apply]
  refine isDensityMatrix_iff.mpr ⟨hCC ▸ posSemidef_self_mul_conjTranspose C, ?_⟩
  have htr : (vecMulVec ψ (star ψ)).trace = star ψ ⬝ᵥ ψ := by
    simp [Matrix.trace, vecMulVec_apply, dotProduct, mul_comm]
  rw [htr, star_dotProduct_self_eq_sum_norm_sq, hψ, RCLike.ofReal_one]

/-- A rank-one pure state `vecMulVec ψ (star ψ)` (`∑ i, ‖ψ i‖² = 1`) equals its own positive
semidefinite square root. -/
theorem sqrt_vecMulVec_self {ψ : n → 𝕜} (hψ : ∑ i : n, ‖ψ i‖ ^ 2 = 1) :
    CFC.sqrt (vecMulVec ψ (star ψ)) = vecMulVec ψ (star ψ) := by
  have hP := isDensityMatrix_vecMulVec_of_norm_sq hψ
  refine CFC.sqrt_unique ?_ hP.posSemidef.nonneg
  rw [vecMulVec_mul_vecMulVec_star, star_dotProduct_self_eq_sum_norm_sq, hψ, RCLike.ofReal_one,
    one_smul]

end PureStatesBasic

section PureStatesFidelity

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- For unit vectors `ψ` and `φ`, the root fidelity of their pure states equals `‖star ψ ⬝ᵥ φ‖`. -/
theorem rootFidelity_vecMulVec {ψ φ : n → 𝕜} (hψ : ∑ i : n, ‖ψ i‖ ^ 2 = 1)
    (hφ : ∑ i : n, ‖φ i‖ ^ 2 = 1) :
    rootFidelity (vecMulVec ψ (star ψ)) (vecMulVec φ (star φ)) = ‖star ψ ⬝ᵥ φ‖ := by
  set P := vecMulVec ψ (star ψ)
  set Q := vecMulVec φ (star φ)
  have hP := isDensityMatrix_vecMulVec_of_norm_sq hψ
  have hQ := isDensityMatrix_vecMulVec_of_norm_sq hφ
  have hPQP : P * Q * P = ((‖star ψ ⬝ᵥ φ‖ ^ 2 : ℝ) : 𝕜) • P := by
    dsimp only [P, Q]
    rw [vecMulVec_mul_vecMulVec_star, Matrix.smul_mul, vecMulVec_mul_vecMulVec_star, smul_smul]
    congr 1
    have hstar : star φ ⬝ᵥ ψ = star (star ψ ⬝ᵥ φ) := by
      simp [dotProduct, mul_comm]
    rw [hstar, RCLike.star_def, mul_comm, RCLike.conj_mul, RCLike.ofReal_pow]
  have hPP : P * P = P := by
    dsimp only [P]
    rw [vecMulVec_mul_vecMulVec_star, star_dotProduct_self_eq_sum_norm_sq, hψ, RCLike.ofReal_one,
      one_smul]
  have hsqrt : CFC.sqrt (P * Q * P) = ‖star ψ ⬝ᵥ φ‖ • P := by
    refine CFC.sqrt_unique ?_ (smul_nonneg (norm_nonneg _) hP.posSemidef.nonneg)
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hPP, ← sq, hPQP,
      RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  rw [hQ.posSemidef.rootFidelity_eq_re_trace_sqrt, sqrt_vecMulVec_self hψ, hsqrt, trace_smul,
    hP.trace, RCLike.real_smul_eq_coe_mul, mul_one, RCLike.ofReal_re]

/-- For unit vectors `ψ` and `φ`, the quantum fidelity of their pure states equals
`‖star ψ ⬝ᵥ φ‖²`. -/
theorem quantumFidelity_vecMulVec {ψ φ : n → 𝕜} (hψ : ∑ i : n, ‖ψ i‖ ^ 2 = 1)
    (hφ : ∑ i : n, ‖φ i‖ ^ 2 = 1) :
    quantumFidelity (vecMulVec ψ (star ψ)) (vecMulVec φ (star φ)) = ‖star ψ ⬝ᵥ φ‖ ^ 2 := by
  rw [quantumFidelity_def, rootFidelity_vecMulVec hψ hφ]

/-- **Pure-state Fuchs–van de Graaf equality.** For unit vectors `ψ` and `φ`, the trace distance
between their pure states equals `√(1 - ‖star ψ ⬝ᵥ φ‖²)`. -/
theorem traceDist_vecMulVec {ψ φ : n → 𝕜} (hψ : ∑ i : n, ‖ψ i‖ ^ 2 = 1)
    (hφ : ∑ i : n, ‖φ i‖ ^ 2 = 1) :
    traceDist (vecMulVec ψ (star ψ)) (vecMulVec φ (star φ)) = √(1 - ‖star ψ ⬝ᵥ φ‖ ^ 2) := by
  set P := vecMulVec ψ (star ψ)
  set Q := vecMulVec φ (star φ)
  have hP := isDensityMatrix_vecMulVec_of_norm_sq hψ
  have hQ := isDensityMatrix_vecMulVec_of_norm_sq hφ
  set c : ℝ := ‖star ψ ⬝ᵥ φ‖ ^ 2
  have hc_le : c ≤ 1 := by
    dsimp only [c]
    rw [← quantumFidelity_vecMulVec hψ hφ]
    exact hP.quantumFidelity_le_one hQ
  set s : ℝ := √(1 - c)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg (1 - c)
  rcases eq_or_lt_of_le hs_nonneg with hs0 | hs_pos
  · have htd := hP.traceDist_le_sqrt_one_sub_quantumFidelity hQ
    rw [quantumFidelity_vecMulVec hψ hφ] at htd
    have htd0 : traceDist P Q ≤ 0 := by
      calc traceDist P Q ≤ s := htd
        _ = 0 := hs0.symm
    exact (le_antisymm htd0 (traceDist_nonneg P Q)).trans hs0
  · have hs_sq : s ^ 2 = 1 - c := Real.sq_sqrt (sub_nonneg.mpr hc_le)
    have hPP : P * P = P := by
      dsimp only [P]
      rw [vecMulVec_mul_vecMulVec_star, star_dotProduct_self_eq_sum_norm_sq, hψ, RCLike.ofReal_one,
        one_smul]
    have hQQ : Q * Q = Q := by
      dsimp only [Q]
      rw [vecMulVec_mul_vecMulVec_star, star_dotProduct_self_eq_sum_norm_sq, hφ, RCLike.ofReal_one,
        one_smul]
    have hstar : star φ ⬝ᵥ ψ = star (star ψ ⬝ᵥ φ) := by simp [dotProduct, mul_comm]
    have hprod_scalar : (star ψ ⬝ᵥ φ) * (star φ ⬝ᵥ ψ) = (c : 𝕜) := by
      dsimp only [c]
      rw [hstar, RCLike.star_def, mul_comm, RCLike.conj_mul, RCLike.ofReal_pow]
    have hPQP : P * Q * P = (c : 𝕜) • P := by
      dsimp only [P, Q]
      rw [vecMulVec_mul_vecMulVec_star, Matrix.smul_mul, vecMulVec_mul_vecMulVec_star, smul_smul,
        hprod_scalar]
    have hQPQ : Q * P * Q = (c : 𝕜) • Q := by
      dsimp only [P, Q]
      rw [vecMulVec_mul_vecMulVec_star, Matrix.smul_mul, vecMulVec_mul_vecMulVec_star, smul_smul,
        mul_comm, hprod_scalar]
    have htrPQ : (P * Q).trace = (c : 𝕜) := by
      dsimp only [P, Q]
      rw [vecMulVec_mul_vecMulVec_star, trace_smul, smul_eq_mul]
      have htr : (vecMulVec ψ (star φ)).trace = star φ ⬝ᵥ ψ := by
        simp [Matrix.trace, vecMulVec_apply, dotProduct, mul_comm]
      rw [htr, hprod_scalar]
    set H := P - Q
    have hHh : Hᴴ = H := (hP.isHermitian.sub hQ.isHermitian).eq
    have hHH : H * H = P - P * Q - Q * P + Q := by
      dsimp only [H]
      calc (P - Q) * (P - Q) = P * P - P * Q - Q * P + Q * Q := by noncomm_ring
        _ = P - P * Q - Q * P + Q := by rw [hPP, hQQ]
    have hHHH : H * (H * H) = (s ^ 2 : ℝ) • H := by
      have hPHH : P * (H * H) = ((1 - c : ℝ) : 𝕜) • P := by
        rw [hHH]
        calc P * (P - P * Q - Q * P + Q)
            = P * P - (P * P) * Q - P * Q * P + P * Q := by noncomm_ring
          _ = P - P * Q - (c : 𝕜) • P + P * Q := by rw [hPP, hPQP]
          _ = ((1 : 𝕜) - (c : 𝕜)) • P := by rw [sub_smul, one_smul]; abel
          _ = ((1 - c : ℝ) : 𝕜) • P := by rw [RCLike.ofReal_sub, RCLike.ofReal_one]
      have hQHH : Q * (H * H) = ((1 - c : ℝ) : 𝕜) • Q := by
        rw [hHH]
        calc Q * (P - P * Q - Q * P + Q)
            = Q * P - Q * P * Q - (Q * Q) * P + Q * Q := by noncomm_ring
          _ = Q * P - (c : 𝕜) • Q - Q * P + Q := by rw [hQQ, hQPQ]
          _ = ((1 : 𝕜) - (c : 𝕜)) • Q := by rw [sub_smul, one_smul]; abel
          _ = ((1 - c : ℝ) : 𝕜) • Q := by rw [RCLike.ofReal_sub, RCLike.ofReal_one]
      rw [hs_sq, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      calc (P - Q) * (H * H) = P * (H * H) - Q * (H * H) := Matrix.sub_mul P Q (H * H)
        _ = ((1 - c : ℝ) : 𝕜) • P - ((1 - c : ℝ) : 𝕜) • Q := by rw [hPHH, hQHH]
        _ = ((1 - c : ℝ) : 𝕜) • H := (smul_sub _ P Q).symm
    have hsqrt : CFC.sqrt (Hᴴ * H) = s⁻¹ • (H * H) := by
      have hpos : (H * H).PosSemidef := by
        nth_rw 1 [← hHh]
        exact posSemidef_conjTranspose_mul_self H
      refine CFC.sqrt_unique ?_ (smul_nonneg (inv_nonneg.mpr hs_pos.le) hpos.nonneg)
      rw [hHh, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc H H (H * H), hHHH,
        Matrix.mul_smul, smul_smul]
      have h1 : s⁻¹ * s⁻¹ * s ^ 2 = 1 := by field_simp [hs_pos.ne']
      rw [h1, one_smul]
    have htrHH : RCLike.re (H * H).trace = 2 * s ^ 2 := by
      rw [hHH, trace_add, trace_sub, trace_sub, map_add, map_sub, map_sub, trace_mul_comm Q P,
        htrPQ, hP.re_trace, hQ.re_trace, RCLike.ofReal_re, hs_sq]
      ring
    rw [traceDist_def, schattenNorm_one_eq_re_trace_sqrt_conjTranspose_mul, hsqrt, trace_smul,
      RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, htrHH]
    field_simp [hs_pos.ne']

end PureStatesFidelity

/-! #### Explicit Qubit (`Fin 2`) Witnesses -/

section Witnesses

private lemma schattenNorm_one_diagonal_ofReal {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    (d : m → ℝ) :
    schattenNorm 1 (diagonal (fun i ↦ (d i : 𝕜))) = ∑ i : m, |d i| := by
  let D : Matrix m m 𝕜 := diagonal (fun i ↦ (d i : 𝕜))
  let Dabs : Matrix m m 𝕜 := diagonal (fun i ↦ ((|d i| : ℝ) : 𝕜))
  have hDabs_pos : Dabs.PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro i
    exact_mod_cast abs_nonneg (d i)
  have hsqrt : CFC.sqrt (Dᴴ * D) = Dabs := by
    refine CFC.sqrt_unique ?_ hDabs_pos.nonneg
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Dabs, D, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_apply_eq,
        Pi.star_apply, RCLike.star_def, RCLike.conj_ofReal]
      have hsq : |d i| * |d i| = d i * d i := by rw [← sq, ← sq, sq_abs]
      exact_mod_cast hsq
    · simp [Dabs, D, hij]
  rw [schattenNorm_one_eq_re_trace_sqrt_conjTranspose_mul, hsqrt]
  simp [Dabs, trace_diagonal]

/-- **Pure-state qubit witness attaining Fuchs–van de Graaf upper-bound equality.** For the qubit
states `|0⟩⟨0|` and `|+⟩⟨+|` on `Matrix (Fin 2) (Fin 2) ℂ`, `quantumFidelity = 1 / 2` and
`traceDist = √2 / 2 = √(1 - quantumFidelity)`. -/
theorem exists_pure_traceDist_eq_sqrt_one_sub_quantumFidelity_fin_two :
    ∃ ρ σ : Matrix (Fin 2) (Fin 2) ℂ,
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧
        quantumFidelity ρ σ = 1 / 2 ∧
        traceDist ρ σ = √2 / 2 ∧
        traceDist ρ σ = √(1 - quantumFidelity ρ σ) := by
  let u : Fin 2 → ℂ := ![1, 0]
  let v : Fin 2 → ℂ := ![((√2 / 2 : ℝ) : ℂ), ((√2 / 2 : ℝ) : ℂ)]
  have hsq2 : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have hu : ∑ i : Fin 2, ‖u i‖ ^ 2 = 1 := by
    rw [Fin.sum_univ_two]
    simp [u]
  have hv : ∑ i : Fin 2, ‖v i‖ ^ 2 = 1 := by
    rw [Fin.sum_univ_two]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, hsq2]
    norm_num
  have hdot : ‖star u ⬝ᵥ v‖ = √2 / 2 := by
    rw [dotProduct, Fin.sum_univ_two]
    simp only [u, v, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, star_one, one_mul, star_zero, zero_mul, add_zero,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ √2 / 2)]
  have hsqrt_half : √(1 - (1 / 2 : ℝ)) = √2 / 2 := by
    have hnonneg : (0 : ℝ) ≤ √2 / 2 := by positivity
    rw [show (1 : ℝ) - 1 / 2 = (√2 / 2) ^ 2 by rw [hsq2]; norm_num, Real.sqrt_sq hnonneg]
  refine ⟨vecMulVec u (star u), vecMulVec v (star v),
    isDensityMatrix_vecMulVec_of_norm_sq hu, isDensityMatrix_vecMulVec_of_norm_sq hv, ?_, ?_, ?_⟩
  · rw [quantumFidelity_vecMulVec hu hv, hdot, hsq2]
  · rw [traceDist_vecMulVec hu hv, hdot, hsq2, hsqrt_half]
  · rw [traceDist_vecMulVec hu hv, quantumFidelity_vecMulVec hu hv]

/-- **Mixed-state qubit witness with strict two-sided Fuchs–van de Graaf inequalities.** Between the
maximally mixed qubit state `(1 / 2) • 1` and `|0⟩⟨0|`, `rootFidelity = √2 / 2`,
`quantumFidelity = 1 / 2`, and `1 - √2 / 2 < 1 / 2 = traceDist < √2 / 2 = √(1 - quantumFidelity)`.
-/
theorem exists_strict_fuchs_van_de_graaf_fin_two :
    ∃ ρ σ : Matrix (Fin 2) (Fin 2) ℂ,
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧
        rootFidelity ρ σ = √2 / 2 ∧
        quantumFidelity ρ σ = 1 / 2 ∧
        traceDist ρ σ = 1 / 2 ∧
        1 - rootFidelity ρ σ < traceDist ρ σ ∧
        traceDist ρ σ < √(1 - quantumFidelity ρ σ) := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℝ)⁻¹ • 1
  let ψ₀ : Fin 2 → ℂ := ![1, 0]
  let σ : Matrix (Fin 2) (Fin 2) ℂ := vecMulVec ψ₀ (star ψ₀)
  have hρ : ρ.IsDensityMatrix := by
    simpa [ρ] using (isDensityMatrix_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2))
  have hψ₀ : ∑ i : Fin 2, ‖ψ₀ i‖ ^ 2 = 1 := by
    rw [Fin.sum_univ_two]
    simp [ψ₀]
  have hσ : σ.IsDensityMatrix := isDensityMatrix_vecMulVec_of_norm_sq hψ₀
  have hsq2 : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have hsqrt_ρ : CFC.sqrt ρ = (√2 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    refine CFC.sqrt_unique ?_ (smul_nonneg (by positivity) PosDef.one.posSemidef.nonneg)
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← sq, hsq2]
    norm_num [ρ]
  have hrf : rootFidelity ρ σ = √2 / 2 := by
    rw [rootFidelity_def, hsqrt_ρ, sqrt_vecMulVec_self hψ₀, Matrix.smul_mul, Matrix.one_mul,
      RCLike.real_smul_eq_coe_smul (K := ℂ), schattenNorm_smul zero_lt_one, hσ.schattenNorm_one,
      mul_one, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
  have hqf : quantumFidelity ρ σ = 1 / 2 := by
    rw [quantumFidelity_def, hrf, hsq2]
  have hdiff : ρ - σ =
      diagonal (fun i : Fin 2 ↦ RCLike.ofReal ((![-1 / 2, 1 / 2] : Fin 2 → ℝ) i)) := by
    ext i j
    simp only [ρ, σ, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, vecMulVec_apply,
      Pi.star_apply, diagonal_apply, RCLike.real_smul_eq_coe_mul]
    fin_cases i <;> fin_cases j <;> simp [ψ₀]; norm_num
  have htd : traceDist ρ σ = 1 / 2 := by
    rw [traceDist_def, hdiff, schattenNorm_one_diagonal_ofReal, Fin.sum_univ_two]
    norm_num
  have hlt_sqrt2 : (1 : ℝ) < √2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hsqrt_half : √(1 - (1 / 2 : ℝ)) = √2 / 2 := by
    rw [show (1 : ℝ) - 1 / 2 = (√2 / 2) ^ 2 by rw [hsq2]; norm_num,
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ √2 / 2)]
  refine ⟨ρ, σ, hρ, hσ, hrf, hqf, htd, ?_, ?_⟩
  · rw [hrf, htd]; linarith
  · rw [htd, hqf, hsqrt_half]; linarith

end Witnesses

end Matrix
