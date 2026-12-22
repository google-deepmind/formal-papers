/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.RectangularVandermonde.Subspace
public import Mathlib.Algebra.Polynomial.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Vandermonde Annihilators and Holomorphic Root-MUSIC Polynomials

This module develops Vandermonde steering-vector annihilator characterizations, noise-subspace
orthogonality equivalences, and the holomorphic root-MUSIC polynomial over `ℂ`, building on
`PaperLib.LinearAlgebra.Matrix.RectangularVandermonde.Subspace`. All definitions and results are
established unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.Matrix.rootMusicPoly`: the holomorphic root-MUSIC polynomial
  `P(ζ) = ∑_{m, n < M} (P_n)_{m, n} ζ^{(M - 1) - m + n} ∈ ℂ[ζ]`.

## Main results

* `PaperLib.Matrix.vandermondeVec_mem_range_powerVandermonde_iff`,
  `PaperLib.Matrix.noiseSubspace_conjTranspose_mulVec_vandermondeVec_eq_zero_iff`: Vandermonde
  annihilator characterization `vandermondeVec M w ∈ ran(V_M(z)) ↔ ∃ k, w = z k` for
  `K + 1 ≤ M` and its noise-subspace adjoint formulation
  `E_nᴴ *ᵥ vandermondeVec M w = 0 ↔ ∃ k, w = z k`.
* `PaperLib.Matrix.rootMusicPoly_def`, `PaperLib.Matrix.eval_rootMusicPoly`,
  `PaperLib.Matrix.eval_rootMusicPoly_of_norm_eq_one`,
  `PaperLib.Matrix.natDegree_rootMusicPoly_le`, `PaperLib.Matrix.coeff_rootMusicPoly_mid`,
  `PaperLib.Matrix.exists_root_rootMusicPoly`, `PaperLib.Matrix.exists_root_rootMusicPoly_proj`:
  unit-circle quadratic-form evaluation, degree bound `≤ 2 * (M - 1)`, middle coefficient
  `P_n.trace`, and root existence via the fundamental theorem of algebra.

## References

* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  2012, doi:10.56021/9781421407944.
* H. Krim, P. Forster, and J. G. Proakis, *Operator approach to performance analysis of root-MUSIC
  and root-min-norm*, IEEE Trans. Signal Process. **40** (1992), 1687–1696,
  doi:10.1109/78.143441.
* J. Selva, *Computation of spectral and root MUSIC through real polynomial rooting*, IEEE Trans.
  Signal Process. **53** (2005), 1923–1927, doi:10.1109/tsp.2005.845489.
* Juha Park, Ian P. Roberts, Wonjae Shin, *Beyond Beam Sweeping: One-Shot Satellite Acquisition
  with Doppler-Aware Rainbow Beamforming*, arXiv:2512.22828 (2025) (source licensed under CC BY
  4.0).

## Tags

Vandermonde matrix, root-MUSIC, annihilator, noise subspace, polynomial rooting
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Vandermonde annihilator and holomorphic root-MUSIC polynomial -/

section RootMusic

/-- Over any field `F`, if `K + 1 ≤ M` and `z : Fin K → F` is injective, a Vandermonde steering
vector `vandermondeVec M w` lies in the column space of `powerVandermonde M z` if and only if
`w = z k` for some `k : Fin K`. -/
theorem vandermondeVec_mem_range_powerVandermonde_iff {F : Type*} [Field F] {M K : ℕ}
    (hKM : K + 1 ≤ M) {z : Fin K → F} (hz : Function.Injective z) (w : F) :
    vandermondeVec M w ∈ LinearMap.range (powerVandermonde M z).mulVecLin ↔
      ∃ k : Fin K, w = z k := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    rw [Matrix.mulVecLin_apply] at hx
    by_contra hw
    push Not at hw
    let z' : Fin (K + 1) → F := Fin.snoc z w
    have hz' : Function.Injective z' := by
      intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => rfl
        | cast k => exact False.elim (hw k (by simpa [z'] using hij))
      | cast k₁ =>
        induction j using Fin.lastCases with
        | last => exact False.elim ((hw k₁).symm (by simpa [z'] using hij))
        | cast k₂ => exact congrArg Fin.castSucc (hz (by simpa [z'] using hij))
    let x' : Fin (K + 1) → F := Fin.snoc x (-1)
    have hx' : powerVandermonde M z' *ᵥ x' = 0 := by
      ext m
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
      have hsum : ∑ k : Fin K, powerVandermonde M z' m k.castSucc * x' k.castSucc =
          (powerVandermonde M z *ᵥ x) m := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [z', x']
      rw [hsum, hx]
      simp [z', x', vandermondeVec_apply]
    have h0 := mulVec_powerVandermonde_injective hKM hz' (hx'.trans (mulVec_zero _).symm)
    have hlast : (-1 : F) = 0 := by simpa [x'] using congr_fun h0 (Fin.last K)
    exact neg_ne_zero.mpr one_ne_zero hlast
  · rintro ⟨k, rfl⟩
    exact ⟨Pi.single k 1, mulVec_single_powerVandermonde M z k⟩

/-- If `K + 1 ≤ M`, `z : Fin K → ℂ` is injective, and
`E_n : _root_.Matrix (Fin M) (Fin N_n) ℂ` has Euclidean column space equal to
`(LinearMap.range (Matrix.toEuclideanLin (powerVandermonde M z)))ᗮ`, then
`E_nᴴ *ᵥ vandermondeVec M w = 0` if and only if `w = z k` for some `k : Fin K`. -/
theorem noiseSubspace_conjTranspose_mulVec_vandermondeVec_eq_zero_iff {M K N_n : ℕ}
    (hKM : K + 1 ≤ M) {z : Fin K → ℂ} (hz : Function.Injective z)
    {E_n : _root_.Matrix (Fin M) (Fin N_n) ℂ}
    (hEn : LinearMap.range (Matrix.toEuclideanLin E_n) =
      (LinearMap.range (Matrix.toEuclideanLin (powerVandermonde M z)))ᗮ)
    (w : ℂ) :
    E_nᴴ *ᵥ vandermondeVec M w = 0 ↔ ∃ k : Fin K, w = z k := by
  rw [← vandermondeVec_mem_range_powerVandermonde_iff hKM hz w]
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin M)) :=
    LinearMap.range (Matrix.toEuclideanLin (powerVandermonde M z))
  let vE : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 (vandermondeVec M w)
  have hkernel :
      E_nᴴ *ᵥ vandermondeVec M w = 0 ↔
        ∀ y ∈ LinearMap.range (Matrix.toEuclideanLin E_n), ⟪y, vE⟫_ℂ = 0 := by
    refine ⟨fun hu y hy ↦ ?_, fun hu ↦ ?_⟩
    · rcases hy with ⟨x, rfl⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
      have hdot : star x.ofLp ⬝ᵥ (E_nᴴ *ᵥ vandermondeVec M w) = 0 := by
        rw [hu, dotProduct_zero]
      simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Matrix.conjTranspose_apply,
        vandermondeVec_apply, star_sum, star_mul, Finset.mul_sum, mul_comm, mul_assoc] at hdot ⊢
      rwa [Finset.sum_comm]
    · ext j
      have hj := hu (Matrix.toEuclideanLin E_n (WithLp.toLp 2 (Pi.single j 1)))
        ⟨WithLp.toLp 2 (Pi.single j 1), rfl⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, WithLp.ofLp_toLp] at hj
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hj
  have horth : (∀ y ∈ Wᗮ, ⟪y, vE⟫_ℂ = 0) ↔ vE ∈ W := by
    rw [← Submodule.mem_orthogonal Wᗮ vE, Submodule.orthogonal_orthogonal W]
  have hrange :
      vE ∈ W ↔ vandermondeVec M w ∈ LinearMap.range (powerVandermonde M z).mulVecLin := by
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨x.ofLp, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨WithLp.toLp 2 x, ?_⟩⟩
    · simpa [vE, Matrix.toLpLin_apply] using congrArg WithLp.ofLp hx
    · apply WithLp.ofLp_injective
      simpa [vE, Matrix.toLpLin_apply] using hx
  exact hkernel.trans (by rw [hEn]; exact horth.trans hrange)

/-- The holomorphic root-MUSIC polynomial
`P(ζ) = ∑_{m, n < M} (P_n)_{m, n} ζ^{(M - 1) - m + n} ∈ ℂ[ζ]`. -/
@[expose] def rootMusicPoly (M : ℕ) (P_n : _root_.Matrix (Fin M) (Fin M) ℂ) : Polynomial ℂ :=
  ∑ m : Fin M, ∑ n : Fin M, Polynomial.C (P_n m n) * Polynomial.X ^ (M - 1 - m.val + n.val)

/-- Definitional equation for `PaperLib.Matrix.rootMusicPoly`. -/
theorem rootMusicPoly_def (M : ℕ) (P_n : _root_.Matrix (Fin M) (Fin M) ℂ) :
    rootMusicPoly M P_n =
      ∑ m : Fin M, ∑ n : Fin M, Polynomial.C (P_n m n) * Polynomial.X ^ (M - 1 - m.val + n.val) :=
  rfl

/-- For every nonzero `z : ℂ`,
`(rootMusicPoly M P_n).eval z = z ^ (M - 1) * ∑ m, ∑ n, P_n m n * (z⁻¹) ^ m.1 * z ^ n.1`. -/
theorem eval_rootMusicPoly {M : ℕ} (P_n : _root_.Matrix (Fin M) (Fin M) ℂ) {z : ℂ} (hz : z ≠ 0) :
    (rootMusicPoly M P_n).eval z =
      z ^ (M - 1) * ∑ m : Fin M, ∑ n : Fin M, P_n m n * (z⁻¹) ^ m.val * z ^ n.val := by
  rw [rootMusicPoly_def]
  simp_rw [← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  have hm : m.val ≤ M - 1 := by omega
  have hpow : z ^ (M - 1) * (z⁻¹) ^ m.val = z ^ (M - 1 - m.val) := by
    calc z ^ (M - 1) * (z⁻¹) ^ m.val
        = z ^ ((M - 1 - m.val) + m.val) * (z⁻¹) ^ m.val := by rw [Nat.sub_add_cancel hm]
      _ = z ^ (M - 1 - m.val) * (z ^ m.val * (z⁻¹) ^ m.val) := by rw [pow_add, mul_assoc]
      _ = z ^ (M - 1 - m.val) := by rw [← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]
  calc P_n m n * z ^ (M - 1 - m.val + n.val)
      = P_n m n * (z ^ (M - 1 - m.val) * z ^ n.val) := by rw [pow_add]
    _ = P_n m n * ((z ^ (M - 1) * (z⁻¹) ^ m.val) * z ^ n.val) := by rw [hpow]
    _ = z ^ (M - 1) * (P_n m n * (z⁻¹) ^ m.val * z ^ n.val) := by ring

/-- On the unit circle `‖z‖ = 1`, `(rootMusicPoly M P_n).eval z` equals
`z ^ (M - 1) * (star (vandermondeVec M z) ⬝ᵥ (P_n *ᵥ vandermondeVec M z))`. -/
theorem eval_rootMusicPoly_of_norm_eq_one {M : ℕ} (P_n : _root_.Matrix (Fin M) (Fin M) ℂ) {z : ℂ}
    (hz : ‖z‖ = 1) :
    (rootMusicPoly M P_n).eval z =
      z ^ (M - 1) * (star (vandermondeVec M z) ⬝ᵥ (P_n *ᵥ vandermondeVec M z)) := by
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hconj : star z = z⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    have hmul : star z * z = (‖z‖ : ℂ) ^ 2 := by
      simpa [RCLike.star_def] using RCLike.conj_mul z
    rw [hmul, hz, Complex.ofReal_one, one_pow]
  rw [eval_rootMusicPoly P_n hz_ne]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, vandermondeVec_apply, star_pow, hconj,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- The holomorphic root-MUSIC polynomial `rootMusicPoly M P_n` has degree at most `2 * (M - 1)`. -/
theorem natDegree_rootMusicPoly_le (M : ℕ) (P_n : _root_.Matrix (Fin M) (Fin M) ℂ) :
    (rootMusicPoly M P_n).natDegree ≤ 2 * (M - 1) := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ ↦ ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun n _ ↦ ?_
  calc (Polynomial.C (P_n m n) * Polynomial.X ^ (M - 1 - m.val + n.val)).natDegree
      ≤ (Polynomial.C (P_n m n)).natDegree + (Polynomial.X ^ (M - 1 - m.val + n.val)).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ 0 + (M - 1 - m.val + n.val) := by
        gcongr
        · simp only [Polynomial.natDegree_C, le_refl]
        · exact Polynomial.natDegree_X_pow_le _
    _ ≤ 2 * (M - 1) := by omega

/-- When `1 ≤ M`, the `X ^ (M - 1)` coefficient of `rootMusicPoly M P_n` equals `P_n.trace`. -/
theorem coeff_rootMusicPoly_mid {M : ℕ} (hM : 1 ≤ M) (P_n : _root_.Matrix (Fin M) (Fin M) ℂ) :
    (rootMusicPoly M P_n).coeff (M - 1) = P_n.trace := by
  rw [rootMusicPoly_def]
  simp_rw [← Polynomial.lcoeff_apply, map_sum, Polynomial.lcoeff_apply,
    Polynomial.coeff_C_mul_X_pow]
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hiff (n : Fin M) : M - 1 = M - 1 - m.val + n.val ↔ m = n := by
    rw [Fin.ext_iff]
    omega
  simp_rw [hiff]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- When `2 ≤ M` and `P_n.trace ≠ 0`, `rootMusicPoly M P_n` has at least one complex root. -/
theorem exists_root_rootMusicPoly {M : ℕ} (hM : 2 ≤ M) {P_n : _root_.Matrix (Fin M) (Fin M) ℂ}
    (htr : P_n.trace ≠ 0) :
    ∃ z : ℂ, (rootMusicPoly M P_n).IsRoot z := by
  have hcoeff : (rootMusicPoly M P_n).coeff (M - 1) ≠ 0 := by
    rw [coeff_rootMusicPoly_mid (by omega : 1 ≤ M) P_n]
    exact htr
  have hdeg : 0 < (rootMusicPoly M P_n).natDegree :=
    lt_of_lt_of_le (by omega) (Polynomial.le_natDegree_of_ne_zero hcoeff)
  exact Complex.exists_root (Polynomial.natDegree_pos_iff_degree_pos.mp hdeg)

/-- When `2 ≤ M`, `K < M`, and `E_n : _root_.Matrix (Fin M) (Fin (M - K)) ℂ` satisfies
`E_nᴴ * E_n = 1`, the noise-projector root-MUSIC polynomial `rootMusicPoly M (E_n * E_nᴴ)` has at
least one complex root. -/
theorem exists_root_rootMusicPoly_proj {M K : ℕ} (hM : 2 ≤ M) (hKM : K < M)
    {E_n : _root_.Matrix (Fin M) (Fin (M - K)) ℂ} (hEn : E_nᴴ * E_n = 1) :
    ∃ z : ℂ, (rootMusicPoly M (E_n * E_nᴴ)).IsRoot z := by
  refine exists_root_rootMusicPoly hM ?_
  rw [Matrix.trace_mul_comm, hEn, Matrix.trace_one, Fintype.card_fin]
  exact Nat.cast_ne_zero.mpr (by omega)

end RootMusic

/-! ### 2. Concrete witnesses and sharpness counterexamples -/

section Witnesses

/-- Concrete unit-circle `K = 1` root-MUSIC witness over `ℂ`: for `L = 4, M = 3, K = 1`,
`z = ![Complex.I]`, `s = ![1]`, and orthogonal noise projector
`P_n = 1 - (3⁻¹ : ℂ) • (V_3(i) * V_3(i)ᴴ)`, `smoothedGram 4 3 y` has rank `1`, `P_n.trace = 2`,
`rootMusicPoly 3 P_n` has middle coefficient `2`, degree ≤ `4`, and complex root `Complex.I`. -/
private theorem rootMusicPoly_unit_circle_witness :
    let z : Fin 1 → ℂ := ![Complex.I]
    let s : Fin 1 → ℂ := ![1]
    let y : Fin 4 → ℂ := (powerVandermonde 4 z).mulVec s
    let P_n : _root_.Matrix (Fin 3) (Fin 3) ℂ :=
      1 - ((3 : ℂ)⁻¹) • (powerVandermonde 3 z * (powerVandermonde 3 z)ᴴ)
    (smoothedGram 4 3 y).rank = 1 ∧
      P_n.trace = 2 ∧
      (rootMusicPoly 3 P_n).coeff 2 = 2 ∧
      (rootMusicPoly 3 P_n).natDegree ≤ 4 ∧
      (rootMusicPoly 3 P_n).IsRoot Complex.I ∧
      ∃ ζ : ℂ, (rootMusicPoly 3 P_n).IsRoot ζ := by
  intro z s y P_n
  have hz : Function.Injective z := fun i j _ ↦ by
    obtain rfl : i = 0 := Fin.eq_zero i
    obtain rfl : j = 0 := Fin.eq_zero j
    rfl
  have hs : ∀ k, s k ≠ 0 := fun k ↦ by
    obtain rfl : k = 0 := Fin.eq_zero k
    norm_num [s]
  have htr : P_n.trace = 2 := by
    simp [P_n, Matrix.trace, Matrix.diag, z, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  have hcoeff : (rootMusicPoly 3 P_n).coeff 2 = 2 := by
    rw [coeff_rootMusicPoly_mid (by omega : 1 ≤ 3) P_n, htr]
  have hdeg : (rootMusicPoly 3 P_n).natDegree ≤ 4 :=
    natDegree_rootMusicPoly_le 3 P_n
  have hrootI : (rootMusicPoly 3 P_n).IsRoot Complex.I := by
    rw [Polynomial.IsRoot, eval_rootMusicPoly_of_norm_eq_one P_n Complex.norm_I]
    have hPv : P_n *ᵥ vandermondeVec 3 Complex.I = 0 := by
      ext m
      fin_cases m <;>
        simp [P_n, vandermondeVec_apply, z, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Fin.sum_univ_three] <;>
        ring_nf <;>
        norm_num [Complex.I_sq]
    rw [hPv, dotProduct_zero, mul_zero]
  exact ⟨rank_smoothedGram_eq (by omega) (by omega) (by omega) (by omega) hz hs,
    htr, hcoeff, hdeg, hrootI, ⟨Complex.I, hrootI⟩⟩

/-- Concrete isometric noise-frame root-MUSIC witness: for `M = 3, K = 1` and
`E_n = Matrix.of ![![0, 0], ![1, 0], ![0, 1]] : _root_.Matrix (Fin 3) (Fin 2) ℂ`,
`E_nᴴ * E_n = 1` and `rootMusicPoly 3 (E_n * E_nᴴ)` has a complex root. -/
private theorem rootMusicPoly_proj_existence_witness :
    let E_n : _root_.Matrix (Fin 3) (Fin 2) ℂ := Matrix.of ![![0, 0], ![1, 0], ![0, 1]]
    E_nᴴ * E_n = 1 ∧ ∃ ζ : ℂ, (rootMusicPoly 3 (E_n * E_nᴴ)).IsRoot ζ := by
  intro E_n
  have hEn : E_nᴴ * E_n = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E_n, Matrix.mul_apply, Fin.sum_univ_three]
  exact ⟨hEn, exists_root_rootMusicPoly_proj (by omega : 2 ≤ 3) (by omega : 1 < 3) hEn⟩

/-- Annihilator-dimension sharpness witness: for `M = 2, K = 2` (violating `K + 1 ≤ M`) and
`z = ![1, 2] : Fin 2 → ℚ`, `vandermondeVec 2 3` lies in
`LinearMap.range (powerVandermonde 2 z).mulVecLin` even though `3` is not among `z 0, z 1`. -/
private theorem vandermondeVec_square_range_witness :
    let z : Fin 2 → ℚ := ![1, 2]
    vandermondeVec 2 3 ∈ LinearMap.range (powerVandermonde 2 z).mulVecLin ∧
      ¬ ∃ k : Fin 2, (3 : ℚ) = z k := by
  intro z
  refine ⟨⟨![-1, 2], ?_⟩, ?_⟩
  · ext m
    fin_cases m <;> simp [Matrix.mulVec, dotProduct, vandermondeVec_apply, z] <;> norm_num
  · rintro ⟨k, hk⟩
    fin_cases k <;> norm_num [z] at hk

/-- Nonzero-trace sharpness witness: for `M = 2` and the traceless matrix
`P_n = Matrix.of ![![0, 0], ![1, 0]]`, `P_n.trace = 0`, `rootMusicPoly 2 P_n = 1`, and
`rootMusicPoly 2 P_n` has no complex roots. -/
private theorem rootMusicPoly_traceless_no_root_witness :
    let P_n : _root_.Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![1, 0]]
    P_n.trace = 0 ∧
      rootMusicPoly 2 P_n = 1 ∧
      ¬ ∃ ζ : ℂ, (rootMusicPoly 2 P_n).IsRoot ζ := by
  intro P_n
  have htr : P_n.trace = 0 := by simp [P_n, Matrix.trace, Matrix.diag]
  have hpoly : rootMusicPoly 2 P_n = 1 := by
    simp [rootMusicPoly_def, P_n, Fin.sum_univ_two]
  refine ⟨htr, hpoly, ?_⟩
  rw [hpoly]
  rintro ⟨ζ, hζ⟩
  simp at hζ

end Witnesses

end PaperLib.Matrix
