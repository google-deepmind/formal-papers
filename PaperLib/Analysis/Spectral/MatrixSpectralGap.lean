module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PaperLib.Analysis.Matrix.Interlacing

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Sorted Eigenvalues, Ground-State Energy, Maximum Eigenvalue, and Spectral Gap

For finite Hermitian matrices over an `RCLike` field `𝕜` (`ℝ` or `ℂ`), this module develops the
ground-state energy `groundEnergy`, maximum eigenvalue `maxEigenvalue`, and fundamental spectral
gap `spectralGap` on top of the canonical ascending eigenvalue enumeration
`Matrix.IsHermitian.eigenvaluesInc` (with compatibility abbreviation
`PaperLib.Spectral.eigenvaluesInc`) under standard Lean axioms, together with their variational
Rayleigh bounds, shift/scaling/unitary-congruence symmetries, positive-semidefinite dominance
`(c • 1 - A).PosSemidef`, complex-conjugation invariance, and Weyl operator-norm perturbation
bounds.

## Main definitions

- `PaperLib.Spectral.eigenvaluesInc`: compatibility abbreviation for the canonical ascending
  eigenvalue enumeration `Matrix.IsHermitian.eigenvaluesInc`.
- `PaperLib.Spectral.groundEnergy`: lowest real eigenvalue of `A` (defaulting to `0` on empty index
  types).
- `PaperLib.Spectral.maxEigenvalue`: largest real eigenvalue of `A` (defaulting to `0` on empty
  index types).
- `PaperLib.Spectral.spectralGap`: fundamental spectral gap `λ₁↑(A) - λ₀↑(A)` when
  `1 < Fintype.card n` (defaulting to `0` when `Fintype.card n ≤ 1`).

## Main results

- `PaperLib.Spectral.groundEnergy_mul_norm_sq_le_re_inner`,
  `PaperLib.Spectral.re_inner_le_maxEigenvalue_mul_norm_sq`, and
  `PaperLib.Spectral.posSemidef_smul_one_sub_of_maxEigenvalue_le`: variational bounds and
  positive-semidefiniteness of `c • 1 - A` for `maxEigenvalue hA ≤ c`.
- `PaperLib.Spectral.groundEnergy_conjTranspose_mul_mul_of_unitary`,
  `PaperLib.Spectral.maxEigenvalue_conjTranspose_mul_mul_of_unitary`,
  `PaperLib.Spectral.maxEigenvalue_map_star`, and
  `PaperLib.Spectral.spectralGap_conjTranspose_mul_mul_of_unitary`: unitary-congruence and
  entrywise-conjugation invariance.
- `PaperLib.Spectral.abs_groundEnergy_sub_le_norm` and
  `PaperLib.Spectral.abs_spectralGap_sub_le_two_mul_norm`: Weyl operator-norm perturbation bounds.

## References

- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  Chapter 4, `ISBN 978-0-521-54823-6`.
- H. Weyl, *Das asymptotische Verteilungsgesetz der Eigenwerte linearer partieller
  Differentialgleichungen*, Math. Ann. **71** (1912), 441–479, `doi:10.1007/BF01456804`.
* Chaithanya Rayudu, Takahiro Misawa, Andrew Zhao, Jun Takahashi, *Lee-Yang theorem for
  fermions*, arXiv:2609.23942 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace PaperLib.Spectral

/-! ### 1. Ascending Eigenvalues of Finite Hermitian Matrices -/

section AscendingEigenvalues

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Nondecreasing enumeration `λ₀↑(A) ≤ λ₁↑(A) ≤ ⋯` of the real eigenvalues of a finite Hermitian
matrix `A`, delegating to `Matrix.IsHermitian.eigenvaluesInc`. -/
noncomputable abbrev eigenvaluesInc {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (i : Fin (Fintype.card n)) : ℝ :=
  hA.eigenvaluesInc i

/-- Reversed-index characterization `eigenvaluesInc hA i = hA.eigenvalues₀ i.rev`. -/
theorem eigenvaluesInc_eq_eigenvalues₀_rev {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (i : Fin (Fintype.card n)) : eigenvaluesInc hA i = hA.eigenvalues₀ i.rev :=
  hA.eigenvaluesInc_def i

/-- `eigenvaluesInc hA` depends only on `A`, not on the proof `hA`. -/
theorem eigenvaluesInc_congr {A B : Matrix n n 𝕜} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin (Fintype.card n)) :
    eigenvaluesInc hA i = eigenvaluesInc hB i :=
  congrFun (Matrix.IsHermitian.eigenvaluesInc_congr h hA hB) i

/-- `eigenvaluesInc hA` is monotone nondecreasing. -/
theorem eigenvaluesInc_mono {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    Monotone (eigenvaluesInc hA) :=
  hA.eigenvaluesInc_mono

/-- Every ascending eigenvalue of a positive-semidefinite matrix is nonnegative. -/
theorem eigenvaluesInc_nonneg_of_posSemidef {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    (i : Fin (Fintype.card n)) : 0 ≤ eigenvaluesInc hA.isHermitian i :=
  hA.eigenvaluesInc_nonneg i

omit [Fintype n] in
private lemma isHermitian_add_smul_one {A : Matrix n n 𝕜} (hA : A.IsHermitian) (c : ℝ) :
    (A + (c : 𝕜) • (1 : Matrix n n 𝕜)).IsHermitian :=
  hA.add ((Matrix.isHermitian_one : (1 : Matrix n n 𝕜).IsHermitian).smul
    (isSelfAdjoint_iff.mpr (by rw [RCLike.star_def, RCLike.conj_ofReal])))

omit [Fintype n] [DecidableEq n] in
private lemma isHermitian_smul_real {A : Matrix n n 𝕜} (hA : A.IsHermitian) (c : ℝ) :
    (c • A).IsHermitian :=
  hA.smul (IsSelfAdjoint.all c)

private lemma eigenvaluesInc_zero_eq_zero (i : Fin (Fintype.card n)) :
    (Matrix.isHermitian_zero : (0 : Matrix n n 𝕜).IsHermitian).eigenvaluesInc i = 0 := by
  let hZ : (0 : Matrix n n 𝕜).IsHermitian := Matrix.isHermitian_zero
  rw [Matrix.IsHermitian.eigenvaluesInc_def]
  exact congrFun (hZ.eigenvalues₀_eq_zero_iff.mpr rfl) i.rev

private lemma eigenvalues₀_add_smul_one {A : Matrix n n 𝕜} (hA : A.IsHermitian) (c : ℝ)
    (r : Fin (Fintype.card n)) :
    (isHermitian_add_smul_one hA c).eigenvalues₀ r = hA.eigenvalues₀ r + c := by
  have hsmul : A + (c : 𝕜) • (1 : Matrix n n 𝕜) = A + c • (1 : Matrix n n 𝕜) := by
    congr 1; ext a b
    exact (RCLike.real_smul_eq_coe_smul (K := 𝕜) c ((1 : Matrix n n 𝕜) a b)).symm
  have hAt : (A + c • (1 : Matrix n n 𝕜)).IsHermitian := hsmul ▸ isHermitian_add_smul_one hA c
  rw [Matrix.IsHermitian.eigenvalues₀_congr hsmul (isHermitian_add_smul_one hA c) hAt]
  exact congrFun (hA.eigenvalues₀_add_smul_one c hAt) r

private lemma eigenvaluesInc_add_smul_one {A : Matrix n n 𝕜} (hA : A.IsHermitian) (c : ℝ)
    (i : Fin (Fintype.card n)) :
    (isHermitian_add_smul_one hA c).eigenvaluesInc i = hA.eigenvaluesInc i + c :=
  eigenvalues₀_add_smul_one hA c i.rev

private lemma eigenvalues₀_smul_of_nonneg {A : Matrix n n 𝕜} (hA : A.IsHermitian) {c : ℝ}
    (hc : 0 ≤ c) (r : Fin (Fintype.card n)) :
    (isHermitian_smul_real hA c).eigenvalues₀ r = c * hA.eigenvalues₀ r := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  set w := hT.eigenvectorBasis finrank_euclideanSpace
  set μ : Fin (Fintype.card n) → ℝ := fun s ↦ c * hA.eigenvalues₀ s
  have hw : ∀ s, (c • A).toEuclideanLin (w s) = (μ s : 𝕜) • w s := fun s ↦ by
    have hsmul : c • A = (c : 𝕜) • A := by
      ext a b
      exact RCLike.real_smul_eq_coe_smul (K := 𝕜) c (A a b)
    rw [hsmul, Matrix.toEuclideanLin, map_smul, LinearMap.smul_apply]
    have heig : ((Matrix.toLpLin 2 2) A) (w s) = (hA.eigenvalues₀ s : 𝕜) • w s := by
      simpa only [Matrix.IsHermitian.eigenvalues₀] using
        hT.apply_eigenvectorBasis finrank_euclideanSpace s
    rw [heig, smul_smul]
    simp only [μ, RCLike.ofReal_mul]
  have hμ : Antitone μ := fun _ _ hij ↦
    mul_le_mul_of_nonneg_left (hA.eigenvalues₀_antitone hij) hc
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_smul_real hA c))
    finrank_euclideanSpace w.toBasis hμ hw
  simpa only [Matrix.IsHermitian.eigenvalues₀, μ] using congrFun heq r

private lemma eigenvaluesInc_smul_of_nonneg {A : Matrix n n 𝕜} (hA : A.IsHermitian) {c : ℝ}
    (hc : 0 ≤ c) (i : Fin (Fintype.card n)) :
    (isHermitian_smul_real hA c).eigenvaluesInc i = c * hA.eigenvaluesInc i :=
  eigenvalues₀_smul_of_nonneg hA hc i.rev

/-- Ascending eigenvalues of a monotone real diagonal matrix on `Fin k`. -/
theorem eigenvaluesInc_diagonal {k : ℕ} {d : Fin k → ℝ} (hd : Monotone d)
    (hD : (Matrix.diagonal fun i : Fin k ↦ (d i : 𝕜)).IsHermitian)
    (i : Fin (Fintype.card (Fin k))) :
    eigenvaluesInc hD i = d (Fin.cast (Fintype.card_fin k) i) :=
  hD.eigenvaluesInc_diagonal hd i

/-- Unitary congruence `Uᴴ * A * U` (for square `U` with `Uᴴ * U = 1`) preserves
`eigenvaluesInc`. -/
theorem eigenvaluesInc_conjTranspose_mul_mul_of_unitary {A U : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hU : Uᴴ * U = 1) (i : Fin (Fintype.card n)) :
    eigenvaluesInc (Matrix.isHermitian_conjTranspose_mul_mul U hA) i = eigenvaluesInc hA i :=
  hA.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hU i

end AscendingEigenvalues

/-! ### 2. Ground-State Energy and Maximum Eigenvalue -/

section GroundAndMaxEigenvalue

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Ground-state energy of a finite Hermitian matrix `A`: its smallest real eigenvalue
`hA.eigenvaluesInc ⟨0, _⟩` when `n` is nonempty, and `0` when `n` is empty. -/
noncomputable def groundEnergy {A : Matrix n n 𝕜} (hA : A.IsHermitian) : ℝ :=
  if h : 0 < Fintype.card n then hA.eigenvaluesInc ⟨0, h⟩ else 0

/-- Ground-state energy depends only on the matrix, not on the proof of Hermiticity. -/
theorem groundEnergy_congr {A B : Matrix n n 𝕜} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : groundEnergy hA = groundEnergy hB := by
  subst h; rfl

/-- On a nonempty index type, `groundEnergy` equals the zeroth ascending eigenvalue. -/
theorem groundEnergy_eq_eigenvaluesInc_zero [Nonempty n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) : groundEnergy hA = eigenvaluesInc hA ⟨0, Fintype.card_pos⟩ := by
  rw [groundEnergy]; split_ifs with h
  · rfl
  · exact absurd Fintype.card_pos h

/-- On an empty index type, `groundEnergy` vanishes by convention. -/
@[simp] theorem groundEnergy_of_isEmpty [IsEmpty n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) : groundEnergy hA = 0 := by
  rw [groundEnergy]; split_ifs with h
  · exact absurd h (by simp)
  · rfl

/-- Every ascending eigenvalue of a Hermitian matrix is at least its ground-state energy. -/
theorem groundEnergy_le_eigenvaluesInc {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (i : Fin (Fintype.card n)) : groundEnergy hA ≤ eigenvaluesInc hA i := by
  rw [groundEnergy]; split_ifs with h
  · exact hA.eigenvaluesInc_mono (Fin.mk_le_mk.mpr (Nat.zero_le i.val))
  · exact (h i.pos).elim

/-- Every positive-semidefinite matrix has nonnegative ground-state energy. -/
theorem groundEnergy_nonneg_of_posSemidef {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    0 ≤ groundEnergy hA.isHermitian := by
  rw [groundEnergy]; split_ifs
  · exact hA.eigenvaluesInc_nonneg _
  · exact le_rfl

/-- Ground-state energy of a monotone real diagonal matrix on a nonempty `Fin k`. -/
theorem groundEnergy_diagonal {k : ℕ} {d : Fin k → ℝ} (hd : Monotone d)
    (hD : (Matrix.diagonal fun i : Fin k ↦ (d i : 𝕜)).IsHermitian) (hk : 0 < k) :
    groundEnergy hD = d ⟨0, hk⟩ := by
  rw [groundEnergy]; split_ifs with hpos
  · simpa using hD.eigenvaluesInc_diagonal hd ⟨0, hpos⟩
  · exact absurd (by simpa using hk : 0 < Fintype.card (Fin k)) hpos

/-- The zero Hermitian matrix has ground-state energy `0`. -/
@[simp] theorem groundEnergy_zero :
    groundEnergy (Matrix.isHermitian_zero : (0 : Matrix n n 𝕜).IsHermitian) = 0 := by
  rw [groundEnergy]; split_ifs with h
  · exact eigenvaluesInc_zero_eq_zero ⟨0, h⟩
  · rfl

/-- On a nonempty index type, the identity matrix has ground-state energy `1`. -/
@[simp] theorem groundEnergy_one [Nonempty n] :
    groundEnergy (Matrix.isHermitian_one : (1 : Matrix n n 𝕜).IsHermitian) = 1 := by
  let hI : (1 : Matrix n n 𝕜).IsHermitian := Matrix.isHermitian_one
  have hpos : 0 < Fintype.card n := Fintype.card_pos
  have hcone : (0 : Matrix n n 𝕜) + ((1 : ℝ) : 𝕜) • (1 : Matrix n n 𝕜) = 1 := by simp
  rw [groundEnergy_eq_eigenvaluesInc_zero hI, eigenvaluesInc,
    congrFun (Matrix.IsHermitian.eigenvaluesInc_congr hcone.symm hI
      (isHermitian_add_smul_one Matrix.isHermitian_zero 1)) ⟨0, hpos⟩,
    eigenvaluesInc_add_smul_one Matrix.isHermitian_zero 1 ⟨0, hpos⟩,
    eigenvaluesInc_zero_eq_zero ⟨0, hpos⟩, zero_add]

/-- Unitary congruence `Uᴴ * A * U` preserves `groundEnergy`. -/
theorem groundEnergy_conjTranspose_mul_mul_of_unitary {A U : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hU : Uᴴ * U = 1) :
    groundEnergy (Matrix.isHermitian_conjTranspose_mul_mul U hA) = groundEnergy hA := by
  rw [groundEnergy, groundEnergy]; split_ifs
  · exact hA.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hU _
  · rfl

/-- Adding a real scalar multiple of the identity shifts `groundEnergy` by that scalar on nonempty
index types. -/
theorem groundEnergy_add_smul_one [Nonempty n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (c : ℝ) :
    groundEnergy (hA.add ((Matrix.isHermitian_one : (1 : Matrix n n 𝕜).IsHermitian).smul
      (by rw [isSelfAdjoint_iff, RCLike.star_def, RCLike.conj_ofReal] :
        IsSelfAdjoint (c : 𝕜)))) = groundEnergy hA + c := by
  rw [groundEnergy_eq_eigenvaluesInc_zero, groundEnergy_eq_eigenvaluesInc_zero]
  exact eigenvaluesInc_add_smul_one hA c ⟨0, Fintype.card_pos⟩

/-- Nonnegative real scaling multiplies `groundEnergy` by the scalar factor. -/
theorem groundEnergy_smul_of_nonneg {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {c : ℝ} (hc : 0 ≤ c) :
    groundEnergy (hA.smul (IsSelfAdjoint.all c)) = c * groundEnergy hA := by
  rw [groundEnergy, groundEnergy]; split_ifs
  · exact eigenvaluesInc_smul_of_nonneg hA hc _
  · simp

/-- **Variational Rayleigh lower bound**: `groundEnergy hA * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, A x⟫`. -/
theorem groundEnergy_mul_norm_sq_le_re_inner {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (x : EuclideanSpace 𝕜 n) :
    groundEnergy hA * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  have hsym : RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 = RCLike.re ⟪A.toEuclideanLin x, x⟫_𝕜 := by
    rw [← RCLike.conj_re, inner_conj_symm]
  have hsum : ∑ i : Fin (Fintype.card n), ‖b.repr x i‖ ^ 2 = ‖x‖ ^ 2 := by
    simpa only [b.repr_apply_apply] using b.sum_sq_norm_inner_right x
  rw [hsym, hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace x,
    ← hsum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact (groundEnergy_le_eigenvaluesInc hA i.rev).trans_eq
    (hA.eigenvaluesInc_rev_eq_eigenvalues₀ i)

/-- **Rayleigh quotient lower bound**: on nonzero vectors `x : EuclideanSpace 𝕜 n`,
`groundEnergy hA ≤ RCLike.re ⟪x, A x⟫ / ‖x‖ ^ 2`. -/
theorem groundEnergy_le_rayleigh {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) {x : EuclideanSpace 𝕜 n} (hx : x ≠ 0) :
    groundEnergy hA ≤ RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 / ‖x‖ ^ 2 :=
  (le_div_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))).mpr
    (groundEnergy_mul_norm_sq_le_re_inner hA x)

/-- Tightness of the variational bound: there exists a unit ground-state eigenvector attaining
`groundEnergy hA`. -/
theorem exists_unit_eigenvector_groundEnergy [Nonempty n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) :
    ∃ v : EuclideanSpace 𝕜 n, ‖v‖ = 1 ∧ A.toEuclideanLin v = (groundEnergy hA : 𝕜) • v ∧
      RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜 = groundEnergy hA := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  set i₀ : Fin (Fintype.card n) := ⟨0, Fintype.card_pos⟩
  set v := hT.eigenvectorBasis finrank_euclideanSpace i₀.rev
  have hv1 : ‖v‖ = 1 := (hT.eigenvectorBasis finrank_euclideanSpace).norm_eq_one i₀.rev
  have heig : A.toEuclideanLin v = (groundEnergy hA : 𝕜) • v := by
    rw [groundEnergy_eq_eigenvaluesInc_zero hA, eigenvaluesInc_eq_eigenvalues₀_rev]
    simpa only [Matrix.IsHermitian.eigenvalues₀] using
      hT.apply_eigenvectorBasis finrank_euclideanSpace i₀.rev
  refine ⟨v, hv1, heig, ?_⟩
  rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, hv1]
  simp

/-- **Weyl perturbation bound for ground-state energy**:
`|groundEnergy hA - groundEnergy hB| ≤ ‖A - B‖` in `Matrix.Norms.L2Operator`. -/
theorem abs_groundEnergy_sub_le_norm {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |groundEnergy hA - groundEnergy hB| ≤ ‖A - B‖ := by
  rw [groundEnergy, groundEnergy]; split_ifs with h
  · simpa only [Matrix.IsHermitian.eigenvaluesInc_def] using
      hA.abs_eigenvalues₀_sub_le_norm hB (⟨0, h⟩ : Fin (Fintype.card n)).rev
  · simp

/-- Maximum real eigenvalue of a finite Hermitian matrix `A`:
`hA.eigenvaluesInc (⟨0, _⟩ : Fin (Fintype.card n)).rev` when `n` is nonempty, and `0` when `n` is
empty. -/
noncomputable def maxEigenvalue {A : Matrix n n 𝕜} (hA : A.IsHermitian) : ℝ :=
  if h : 0 < Fintype.card n then
    hA.eigenvaluesInc (⟨0, h⟩ : Fin (Fintype.card n)).rev
  else 0

/-- `maxEigenvalue hA` depends only on `A`, not on the proof `hA`. -/
theorem maxEigenvalue_congr {A B : Matrix n n 𝕜} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : maxEigenvalue hA = maxEigenvalue hB := by
  subst h; rfl

/-- On a nonempty index type, `maxEigenvalue hA = hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩`. -/
theorem maxEigenvalue_eq_eigenvalues₀_zero [Nonempty n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) : maxEigenvalue hA = hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  rw [maxEigenvalue]; split_ifs with h
  · exact hA.eigenvaluesInc_rev_eq_eigenvalues₀ ⟨0, h⟩
  · exact absurd Fintype.card_pos h

/-- On an empty index type, `maxEigenvalue` vanishes by convention. -/
@[simp] theorem maxEigenvalue_of_isEmpty [IsEmpty n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) : maxEigenvalue hA = 0 := by
  rw [maxEigenvalue]; split_ifs with h
  · exact absurd h (by simp)
  · rfl

/-- Every descending eigenvalue `hA.eigenvalues₀ i` is bounded above by `maxEigenvalue hA`. -/
theorem eigenvalues₀_le_maxEigenvalue {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (i : Fin (Fintype.card n)) : hA.eigenvalues₀ i ≤ maxEigenvalue hA := by
  rw [maxEigenvalue]; split_ifs with h
  · rw [hA.eigenvaluesInc_rev_eq_eigenvalues₀]
    exact hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.zero_le i.val))
  · exact (h i.pos).elim

/-- Every ascending eigenvalue `eigenvaluesInc hA i` is bounded above by `maxEigenvalue hA`. -/
theorem eigenvaluesInc_le_maxEigenvalue {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (i : Fin (Fintype.card n)) : eigenvaluesInc hA i ≤ maxEigenvalue hA := by
  rw [maxEigenvalue]; split_ifs with h
  · exact hA.eigenvaluesInc_mono (by simp [Fin.le_def]; omega)
  · exact (h i.pos).elim

/-- `groundEnergy hA ≤ maxEigenvalue hA` unconditionally. -/
theorem groundEnergy_le_maxEigenvalue {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    groundEnergy hA ≤ maxEigenvalue hA := by
  by_cases h : Nonempty n
  · rw [groundEnergy_eq_eigenvaluesInc_zero hA]
    exact eigenvaluesInc_le_maxEigenvalue hA _
  · have : IsEmpty n := not_nonempty_iff.mp h
    simp

/-- Every positive-semidefinite matrix has nonnegative maximum eigenvalue. -/
theorem maxEigenvalue_nonneg_of_posSemidef {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    0 ≤ maxEigenvalue hA.isHermitian :=
  (groundEnergy_nonneg_of_posSemidef hA).trans (groundEnergy_le_maxEigenvalue hA.isHermitian)

/-- The zero matrix has `maxEigenvalue = 0`. -/
@[simp] theorem maxEigenvalue_zero :
    maxEigenvalue (Matrix.isHermitian_zero : (0 : Matrix n n 𝕜).IsHermitian) = 0 := by
  rw [maxEigenvalue]; split_ifs with h
  · exact eigenvaluesInc_zero_eq_zero _
  · rfl

/-- Unitary congruence `Uᴴ * A * U` preserves `maxEigenvalue`. -/
theorem maxEigenvalue_conjTranspose_mul_mul_of_unitary {A U : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hU : Uᴴ * U = 1) :
    maxEigenvalue (Matrix.isHermitian_conjTranspose_mul_mul U hA) = maxEigenvalue hA := by
  rw [maxEigenvalue, maxEigenvalue]; split_ifs
  · exact hA.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hU _
  · rfl

/-- **Variational Rayleigh upper bound**: `RCLike.re ⟪x, A x⟫ ≤ maxEigenvalue hA * ‖x‖ ^ 2`. -/
theorem re_inner_le_maxEigenvalue_mul_norm_sq {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (x : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 ≤ maxEigenvalue hA * ‖x‖ ^ 2 := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  have hsym : RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 = RCLike.re ⟪A.toEuclideanLin x, x⟫_𝕜 := by
    rw [← RCLike.conj_re, inner_conj_symm]
  have hsum : ∑ i : Fin (Fintype.card n), ‖b.repr x i‖ ^ 2 = ‖x‖ ^ 2 := by
    simpa only [b.repr_apply_apply] using b.sum_sq_norm_inner_right x
  rw [hsym, hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace x,
    ← hsum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact eigenvalues₀_le_maxEigenvalue hA i

/-- Whenever `maxEigenvalue hA ≤ c` (with `0 ≤ c` when `n` is empty, or unconditionally when `n` is
nonempty), `(c : 𝕜) • 1 - A` is positive semidefinite. -/
theorem posSemidef_smul_one_sub_of_maxEigenvalue_le {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {c : ℝ} (hc : maxEigenvalue hA ≤ c) :
    ((c : 𝕜) • (1 : Matrix n n 𝕜) - A).PosSemidef := by
  have hH : ((c : 𝕜) • (1 : Matrix n n 𝕜) - A).IsHermitian :=
    ((Matrix.isHermitian_one : (1 : Matrix n n 𝕜).IsHermitian).smul
      (isSelfAdjoint_iff.mpr (by rw [RCLike.star_def, RCLike.conj_ofReal]))).sub hA
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun x ↦ ?_⟩
  by_cases hne : Nonempty n
  · let y : EuclideanSpace 𝕜 n := WithLp.toLp 2 x
    have hinner : RCLike.re (star x ⬝ᵥ (((c : 𝕜) • (1 : Matrix n n 𝕜) - A) *ᵥ x)) =
        c * ‖y‖ ^ 2 - RCLike.re ⟪y, A.toEuclideanLin y⟫_𝕜 := by
      have h1 : star x ⬝ᵥ (((c : 𝕜) • (1 : Matrix n n 𝕜) - A) *ᵥ x) =
          (c : 𝕜) * (star x ⬝ᵥ x) - star x ⬝ᵥ (A *ᵥ x) := by
        rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_smul, smul_eq_mul]
      have h2 : star x ⬝ᵥ x = (‖y‖ : 𝕜) ^ 2 := by
        rw [← inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) y, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct_comm]
      have h3 : star x ⬝ᵥ (A *ᵥ x) = ⟪y, A.toEuclideanLin y⟫_𝕜 := by
        simp [y, PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct,
          RCLike.inner_apply, mul_comm]
      rw [h1, h2, h3, map_sub, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul,
        sub_zero]
      norm_cast
    rw [RCLike.nonneg_iff]
    refine ⟨?_, ?_⟩
    · rw [hinner, sub_nonneg]
      exact (re_inner_le_maxEigenvalue_mul_norm_sq hA y).trans
        (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
    · exact hH.im_star_dotProduct_mulVec_self x
  · have : IsEmpty n := not_nonempty_iff.mp hne
    simp

end GroundAndMaxEigenvalue

section MaxEigenvalueStar

private lemma maxEigenvalue_map_star_rclike {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    maxEigenvalue (show (A.map star).IsHermitian by
      rw [show A.map star = Aᵀ by ext i j; exact hA.apply j i]; exact hA.transpose) =
      maxEigenvalue hA := by
  let hAs : (A.map star).IsHermitian := by
    rw [show A.map star = Aᵀ by ext i j; exact hA.apply j i]; exact hA.transpose
  rw [maxEigenvalue, maxEigenvalue]; split_ifs with h
  · have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    let b := hT.eigenvectorBasis finrank_euclideanSpace
    let conjVec : EuclideanSpace 𝕜 n → EuclideanSpace 𝕜 n :=
      fun v ↦ WithLp.toLp 2 (star (WithLp.ofLp v))
    have horth : Orthonormal 𝕜 (fun s ↦ conjVec (b s)) := by
      rw [orthonormal_iff_ite]
      intro s t
      have hinner : ⟪conjVec (b s), conjVec (b t)⟫_𝕜 = star ⟪b s, b t⟫_𝕜 := by
        simp [conjVec, PiLp.inner_apply, star_sum, mul_comm]
      rw [hinner, orthonormal_iff_ite.mp b.orthonormal s t]
      split_ifs <;> simp
    obtain ⟨w, hw_mem⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
      (ι := Fin (Fintype.card n)) (by rw [finrank_euclideanSpace, Fintype.card_fin])
      (v := fun s ↦ conjVec (b s)) (s := Set.univ)
      (horth.comp Subtype.val Subtype.val_injective)
    have hw : ∀ s, (A.map star).toEuclideanLin (w s) = (hA.eigenvalues₀ s : 𝕜) • w s := fun s ↦ by
      rw [hw_mem s (Set.mem_univ s)]
      have heig : A.toEuclideanLin (b s) = (hA.eigenvalues₀ s : 𝕜) • b s := by
        simpa only [Matrix.toEuclideanLin, Matrix.IsHermitian.eigenvalues₀] using
          hT.apply_eigenvectorBasis finrank_euclideanSpace s
      ext i
      have hi := congrArg (fun v : EuclideanSpace 𝕜 n ↦ star (WithLp.ofLp v i)) heig
      simpa [conjVec, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        RCLike.star_def, RCLike.conj_ofReal] using hi
    have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hAs) finrank_euclideanSpace w.toBasis
      hA.eigenvalues₀_antitone hw
    rw [Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀,
      Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀]
    simpa only [Matrix.IsHermitian.eigenvalues₀] using congrFun heq ⟨0, h⟩
  · rfl

/-- Entrywise complex conjugation `A.map star` of a complex Hermitian matrix `A` is Hermitian and
has the exact same `maxEigenvalue` as `A`. -/
theorem maxEigenvalue_map_star {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    maxEigenvalue (show (A.map star).IsHermitian by
      rw [show A.map star = Aᵀ by ext i j; exact hA.apply j i]; exact hA.transpose) =
      maxEigenvalue hA :=
  maxEigenvalue_map_star_rclike hA

end MaxEigenvalueStar

/-! ### 3. Spectral Gap of Finite Hermitian Matrices -/

section SpectralGap

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Fundamental spectral gap of a finite Hermitian matrix `A`: `λ₁↑(A) - λ₀↑(A)` when
`1 < Fintype.card n`, and `0` when `Fintype.card n ≤ 1`. -/
noncomputable def spectralGap {A : Matrix n n 𝕜} (hA : A.IsHermitian) : ℝ :=
  if h : 1 < Fintype.card n then
    hA.eigenvaluesInc ⟨1, h⟩ - hA.eigenvaluesInc ⟨0, Nat.zero_lt_of_lt h⟩
  else 0

/-- Spectral gap depends only on the matrix, not on the proof of Hermiticity. -/
theorem spectralGap_congr {A B : Matrix n n 𝕜} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : spectralGap hA = spectralGap hB := by
  subst h; rfl

/-- On spaces of dimension greater than `1`, `spectralGap hA` equals `λ₁↑(A) - λ₀↑(A)`. -/
theorem spectralGap_eq_sub_of_one_lt_card (h : 1 < Fintype.card n)
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    spectralGap hA = eigenvaluesInc hA ⟨1, h⟩ - eigenvaluesInc hA ⟨0, Nat.zero_lt_of_lt h⟩ := by
  rw [spectralGap]; split_ifs; rfl

/-- On spaces of dimension at most `1`, the spectral gap vanishes by convention. -/
@[simp] theorem spectralGap_of_card_le_one (hcard : Fintype.card n ≤ 1)
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) : spectralGap hA = 0 := by
  rw [spectralGap]; split_ifs with h
  · omega
  · rfl

/-- The spectral gap of a finite Hermitian matrix is always nonnegative. -/
theorem spectralGap_nonneg {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    0 ≤ spectralGap hA := by
  rw [spectralGap]; split_ifs
  · exact sub_nonneg.mpr (hA.eigenvaluesInc_mono (by simp [Fin.le_def]))
  · exact le_rfl

/-- Spectral gap of a monotone real diagonal matrix on `Fin k` for `1 < k`. -/
theorem spectralGap_diagonal {k : ℕ} {d : Fin k → ℝ} (hd : Monotone d)
    (hD : (Matrix.diagonal fun i : Fin k ↦ (d i : 𝕜)).IsHermitian) (hk : 1 < k) :
    spectralGap hD = d ⟨1, hk⟩ - d ⟨0, Nat.zero_lt_of_lt hk⟩ := by
  rw [spectralGap]; split_ifs with hcard
  · rw [hD.eigenvaluesInc_diagonal hd ⟨1, hcard⟩,
      hD.eigenvaluesInc_diagonal hd ⟨0, Nat.zero_lt_of_lt hcard⟩]
    rfl
  · exact absurd (by simpa using hk : 1 < Fintype.card (Fin k)) hcard

/-- The zero Hermitian matrix has spectral gap `0`. -/
@[simp] theorem spectralGap_zero :
    spectralGap (Matrix.isHermitian_zero : (0 : Matrix n n 𝕜).IsHermitian) = 0 := by
  rw [spectralGap]; split_ifs with h
  · rw [eigenvaluesInc_zero_eq_zero, eigenvaluesInc_zero_eq_zero, sub_self]
  · rfl

/-- The identity Hermitian matrix has spectral gap `0`. -/
@[simp] theorem spectralGap_one :
    spectralGap (Matrix.isHermitian_one : (1 : Matrix n n 𝕜).IsHermitian) = 0 := by
  let hI : (1 : Matrix n n 𝕜).IsHermitian := Matrix.isHermitian_one
  rw [spectralGap]; split_ifs with h
  · have hcone : (0 : Matrix n n 𝕜) + ((1 : ℝ) : 𝕜) • (1 : Matrix n n 𝕜) = 1 := by simp
    rw [congrFun (Matrix.IsHermitian.eigenvaluesInc_congr hcone.symm hI
          (isHermitian_add_smul_one Matrix.isHermitian_zero 1)) ⟨1, h⟩,
      congrFun (Matrix.IsHermitian.eigenvaluesInc_congr hcone.symm hI
          (isHermitian_add_smul_one Matrix.isHermitian_zero 1)) ⟨0, Nat.zero_lt_of_lt h⟩,
      eigenvaluesInc_add_smul_one Matrix.isHermitian_zero 1,
      eigenvaluesInc_add_smul_one Matrix.isHermitian_zero 1,
      eigenvaluesInc_zero_eq_zero, eigenvaluesInc_zero_eq_zero]
    ring
  · rfl

/-- Shifting by a real multiple of the identity leaves `spectralGap` invariant. -/
theorem spectralGap_add_smul_one {A : Matrix n n 𝕜} (hA : A.IsHermitian) (c : ℝ) :
    spectralGap (hA.add ((Matrix.isHermitian_one : (1 : Matrix n n 𝕜).IsHermitian).smul
      (by rw [isSelfAdjoint_iff, RCLike.star_def, RCLike.conj_ofReal] :
        IsSelfAdjoint (c : 𝕜)))) = spectralGap hA := by
  rw [spectralGap, spectralGap]; split_ifs
  · rw [eigenvaluesInc_add_smul_one hA c, eigenvaluesInc_add_smul_one hA c]; ring
  · rfl

/-- Nonnegative real scaling multiplies `spectralGap` by the scalar factor. -/
theorem spectralGap_smul_of_nonneg {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {c : ℝ} (hc : 0 ≤ c) :
    spectralGap (hA.smul (IsSelfAdjoint.all c)) = c * spectralGap hA := by
  rw [spectralGap, spectralGap]; split_ifs
  · rw [eigenvaluesInc_smul_of_nonneg hA hc, eigenvaluesInc_smul_of_nonneg hA hc]; ring
  · simp

/-- Unitary congruence `Uᴴ * A * U` (for square `U` with `Uᴴ * U = 1`) preserves `spectralGap`. -/
theorem spectralGap_conjTranspose_mul_mul_of_unitary {A U : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hU : Uᴴ * U = 1) :
    spectralGap (Matrix.isHermitian_conjTranspose_mul_mul U hA) = spectralGap hA := by
  rw [spectralGap, spectralGap]; split_ifs
  · rw [hA.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hU,
      hA.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hU]
  · rfl

/-- **Weyl perturbation bound for spectral gap**: `|spectralGap hA - spectralGap hB| ≤ 2 * ‖A - B‖`
in the Euclidean operator norm `Matrix.Norms.L2Operator`. -/
theorem abs_spectralGap_sub_le_two_mul_norm {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |spectralGap hA - spectralGap hB| ≤ 2 * ‖A - B‖ := by
  rw [spectralGap, spectralGap]; split_ifs with h
  · have h0 : |hA.eigenvaluesInc ⟨0, Nat.zero_lt_of_lt h⟩ -
        hB.eigenvaluesInc ⟨0, Nat.zero_lt_of_lt h⟩| ≤ ‖A - B‖ := by
      simpa only [Matrix.IsHermitian.eigenvaluesInc_def] using
        hA.abs_eigenvalues₀_sub_le_norm hB
          (⟨0, Nat.zero_lt_of_lt h⟩ : Fin (Fintype.card n)).rev
    have h1 : |hA.eigenvaluesInc ⟨1, h⟩ - hB.eigenvaluesInc ⟨1, h⟩| ≤ ‖A - B‖ := by
      simpa only [Matrix.IsHermitian.eigenvaluesInc_def] using
        hA.abs_eigenvalues₀_sub_le_norm hB (⟨1, h⟩ : Fin (Fintype.card n)).rev
    calc |(hA.eigenvaluesInc ⟨1, h⟩ - hA.eigenvaluesInc ⟨0, Nat.zero_lt_of_lt h⟩) -
          (hB.eigenvaluesInc ⟨1, h⟩ - hB.eigenvaluesInc ⟨0, Nat.zero_lt_of_lt h⟩)|
        = |(hA.eigenvaluesInc ⟨1, h⟩ - hB.eigenvaluesInc ⟨1, h⟩) -
            (hA.eigenvaluesInc ⟨0, Nat.zero_lt_of_lt h⟩ -
              hB.eigenvaluesInc ⟨0, Nat.zero_lt_of_lt h⟩)| := by ring_nf
      _ ≤ |hA.eigenvaluesInc ⟨1, h⟩ - hB.eigenvaluesInc ⟨1, h⟩| +
            |hA.eigenvaluesInc ⟨0, Nat.zero_lt_of_lt h⟩ -
              hB.eigenvaluesInc ⟨0, Nat.zero_lt_of_lt h⟩| := abs_sub _ _
      _ ≤ ‖A - B‖ + ‖A - B‖ := add_le_add h1 h0
      _ = 2 * ‖A - B‖ := (two_mul _).symm
  · simp

/-- Sum of `groundEnergy` and `spectralGap` equals the first excited eigenvalue `λ₁↑(A)` when
`1 < Fintype.card n`. -/
theorem groundEnergy_add_spectralGap_eq_eigenvaluesInc_one {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (h : 1 < Fintype.card n) :
    groundEnergy hA + spectralGap hA = eigenvaluesInc hA ⟨1, h⟩ := by
  have h0 : 0 < Fintype.card n := Nat.zero_lt_of_lt h
  rw [groundEnergy, spectralGap]
  split_ifs
  ring

/-- Every excited ascending eigenvalue (`0 < i.1`) is at least `groundEnergy + spectralGap`. -/
theorem groundEnergy_add_spectralGap_le_eigenvaluesInc {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (i : Fin (Fintype.card n)) (hi : 0 < (i : ℕ)) :
    groundEnergy hA + spectralGap hA ≤ eigenvaluesInc hA i := by
  have hcard : 1 < Fintype.card n := Nat.lt_of_le_of_lt hi i.isLt
  rw [groundEnergy_add_spectralGap_eq_eigenvaluesInc_one hA hcard]
  exact eigenvaluesInc_mono hA (by simp [Fin.le_def]; omega)

/-- On spaces of dimension at least `2`, strict separation `λ₀↑(A) < λ₁↑(A)` is equivalent to
positivity of the spectral gap. -/
theorem eigenvaluesInc_zero_lt_one_iff_spectralGap_pos {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (h : 1 < Fintype.card n) :
    eigenvaluesInc hA ⟨0, Nat.zero_lt_of_lt h⟩ < eigenvaluesInc hA ⟨1, h⟩ ↔
      0 < spectralGap hA := by
  rw [spectralGap]; split_ifs
  exact sub_pos.symm

/-- Positivity of the spectral gap is equivalent to `λ₀↑(A) < λ₁↑(A)` when `1 < Fintype.card n`. -/
theorem spectralGap_pos_iff_eigenvaluesInc_zero_lt_one {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (h : 1 < Fintype.card n) :
    0 < spectralGap hA ↔
      eigenvaluesInc hA ⟨0, Nat.zero_lt_of_lt h⟩ < eigenvaluesInc hA ⟨1, h⟩ :=
  (eigenvaluesInc_zero_lt_one_iff_spectralGap_pos hA h).symm

/-- Positivity of the spectral gap is equivalent to simplicity of the ground-state eigenvalue
(strictly below all excited eigenvalues `i ≠ 0`) when `1 < Fintype.card n`. -/
theorem spectralGap_pos_iff_groundState_simple {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (h : 1 < Fintype.card n) :
    0 < spectralGap hA ↔
      ∀ i : Fin (Fintype.card n), i ≠ ⟨0, Nat.zero_lt_of_lt h⟩ →
        groundEnergy hA < eigenvaluesInc hA i := by
  have h0 : 0 < Fintype.card n := Nat.zero_lt_of_lt h
  have : Nonempty n := Fintype.card_pos_iff.mp h0
  rw [spectralGap_pos_iff_eigenvaluesInc_zero_lt_one hA h]
  refine ⟨fun hlt i hi ↦ ?_, fun hall ↦ ?_⟩
  · have hi0 : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun hval ↦ hi (Fin.ext hval)
    rw [groundEnergy_eq_eigenvaluesInc_zero hA]
    exact lt_of_lt_of_le hlt (eigenvaluesInc_mono hA (by simp [Fin.le_def]; omega))
  · simpa only [groundEnergy_eq_eigenvaluesInc_zero hA] using
      hall ⟨1, h⟩ (Fin.ne_of_val_ne (by simp))

end SpectralGap

/-! ### 4. Private Sanity and Sharpness Witnesses -/

section Witnesses

private lemma mono_neg_one_one : Monotone (![-1, 1] : Fin 2 → ℝ) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all

private lemma isHermitian_diagonal_ofReal {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} (d : Fin k → ℝ) :
    (Matrix.diagonal fun i : Fin k ↦ (d i : 𝕜)).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [RCLike.conj_ofReal]
  · simp [hij, Ne.symm hij]

private theorem exists_spectralGap_pos_fin_two {𝕜 : Type*} [RCLike 𝕜] :
    ∃ (A : Matrix (Fin 2) (Fin 2) 𝕜) (hA : A.IsHermitian),
      groundEnergy hA = -1 ∧ spectralGap hA = 2 ∧ 0 < spectralGap hA := by
  set d : Fin 2 → ℝ := ![-1, 1]
  set A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.diagonal fun i ↦ (d i : 𝕜)
  have hA : A.IsHermitian := isHermitian_diagonal_ofReal d
  refine ⟨A, hA, ?_, ?_, ?_⟩
  · simpa [d] using groundEnergy_diagonal mono_neg_one_one hA (by decide)
  · have hgap := spectralGap_diagonal mono_neg_one_one hA (by decide)
    norm_num [d] at hgap
    exact hgap
  · have hgap := spectralGap_diagonal mono_neg_one_one hA (by decide)
    norm_num [d] at hgap
    linarith

private theorem exists_spectralGap_eq_zero_fin_two {𝕜 : Type*} [RCLike 𝕜] :
    ∃ (A : Matrix (Fin 2) (Fin 2) 𝕜) (hA : A.IsHermitian),
      groundEnergy hA = 0 ∧ spectralGap hA = 0 :=
  ⟨0, Matrix.isHermitian_zero, groundEnergy_zero, spectralGap_zero⟩

end Witnesses

end PaperLib.Spectral
