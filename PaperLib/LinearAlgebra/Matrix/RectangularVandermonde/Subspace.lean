module

public import PaperLib.LinearAlgebra.Matrix.RectangularVandermonde.Basic
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Tactic

/-!
# Spatial-Smoothing Hankel Factorizations and Signal-Subspace Recovery

This module develops Vandermonde steering vectors, Hankel trajectory (spatial-smoothing) matrices,
spatial-smoothing Gram factorizations, exact signal-subspace and rank recovery, and Hermitian
spectral subspace decompositions, building on
`PaperLib.LinearAlgebra.Matrix.RectangularVandermonde.Basic` under standard Lean axioms.

## Main declarations

* `Matrix.vandermondeVec`, `Matrix.vandermondeVec_def`, `Matrix.vandermondeVec_apply`,
  `Matrix.col_powerVandermonde`, `Matrix.mulVec_single_powerVandermonde`: length-`M` Vandermonde
  steering vector `w ↦ (w ^ m)_{m < M}` and identification with the columns of
  `powerVandermonde M z`.
* `Matrix.hankelTrajectory`, `Matrix.hankelTrajectory_def`, `Matrix.hankelTrajectory_apply`,
  `Matrix.hankelTrajectory_apply_of_lt`, `Matrix.hankelTrajectory_apply_of_le`: the
  `M × (L - M + 1)` Hankel trajectory matrix of a length-`L` signal.
* `Matrix.smoothedGram`, `Matrix.smoothedGram_def`, `Matrix.isHermitian_smoothedGram`,
  `Matrix.posSemidef_smoothedGram`: the `M × M` spatial-smoothing Gram matrix `Y * Yᴴ`, its
  Hermitian symmetry, and its positive semidefiniteness.
* `Matrix.hankelTrajectory_mulVec_powerVandermonde`,
  `Matrix.smoothedGram_mulVec_powerVandermonde`: exact Vandermonde–Hankel factorization
  `Y = V_M(z) * diagonal s * V_{L - M + 1}(z)ᵀ` and spatial-smoothing Gram factorization
  `R_y = V_M(z) * R_s * V_M(z)ᴴ`.
* `Matrix.posDef_smoothedSourceGram`, `Matrix.range_smoothedGram_eq`,
  `Matrix.rank_smoothedGram_eq`, `Matrix.smoothedGram_mulVec_eq_zero_iff`: positive definiteness of
  the smoothed source correlation matrix `R_s` for `K ≤ L - M + 1`, exact range recovery
  `ran(R_y) = ran(V_M(z))`, exact rank recovery `rank(R_y) = K`, and noise-subspace kernel
  characterization `R_y *ᵥ u = 0 ↔ V_M(z)ᴴ *ᵥ u = 0` for `K ≤ M ≤ L - K + 1`.
* `Matrix.exists_subspace_eigendecomposition`: Hermitian spectral decomposition of a rank-`K`
  `M × M` complex Hermitian matrix into orthonormal signal-subspace and noise-subspace frames
  `E_s` (`M × K`) and `E_n` (`M × (M - K)`).
* `Matrix.smoothedGram_four_three_two_witness`, `Matrix.smoothedGram_short_snapshot_witness`,
  `Matrix.smoothedGram_zero_amplitude_witness`: concrete `L = 4, M = 3, K = 2` spatial-smoothing
  rank recovery vs rank-`1` sample outer product and sharpness counterexamples.

## References

* Juha Park, Ian P. Roberts, Wonjae Shin, *Beyond Beam Sweeping: One-Shot Satellite Acquisition
  with Doppler-Aware Rainbow Beamforming*, arXiv:2512.22828 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder InnerProductSpace

namespace Matrix

/-! ### 1. Vandermonde steering vectors, Hankel trajectory, and smoothed Gram matrices -/

section Definitions

/-- The length-`M` Vandermonde steering vector at `w : R`, whose `m`-th entry is `w ^ (m : ℕ)`. -/
def vandermondeVec {R : Type*} [CommRing R] (M : ℕ) (w : R) : Fin M → R :=
  fun (m : Fin M) ↦ w ^ (m : ℕ)

/-- Definitional equation for `Matrix.vandermondeVec`. -/
theorem vandermondeVec_def {R : Type*} [CommRing R] (M : ℕ) (w : R) :
    vandermondeVec M w = fun (m : Fin M) ↦ w ^ (m : ℕ) :=
  rfl

/-- Entrywise evaluation of `Matrix.vandermondeVec`. -/
@[simp, grind =]
theorem vandermondeVec_apply {R : Type*} [CommRing R] (M : ℕ) (w : R) (m : Fin M) :
    vandermondeVec M w m = w ^ (m : ℕ) :=
  rfl

/-- The `k`-th column of `powerVandermonde M z` is `vandermondeVec M (z k)`. -/
@[simp]
theorem col_powerVandermonde {R : Type*} [CommRing R] (M : ℕ) {K : ℕ} (z : Fin K → R)
    (k : Fin K) :
    (powerVandermonde M z).col k = vandermondeVec M (z k) :=
  rfl

/-- Multiplying `powerVandermonde M z` by the `k`-th standard basis vector yields
`vandermondeVec M (z k)`. -/
theorem mulVec_single_powerVandermonde {R : Type*} [CommRing R] (M : ℕ) {K : ℕ}
    (z : Fin K → R) (k : Fin K) :
    powerVandermonde M z *ᵥ Pi.single k 1 = vandermondeVec M (z k) := by
  ext m
  simp

/-- The `M × (L - M + 1)` Hankel trajectory (spatial-smoothing) matrix of a length-`L` signal `y`,
whose `(m, i)` entry is `y (m + i)` whenever `m + i < L` (and `0` otherwise). -/
def hankelTrajectory {R : Type*} [Zero R] (L M : ℕ) (y : Fin L → R) :
    Matrix (Fin M) (Fin (L - M + 1)) R :=
  Matrix.of fun m i ↦ if h : m.val + i.val < L then y ⟨m.val + i.val, h⟩ else 0

/-- Definitional equation for `Matrix.hankelTrajectory`. -/
theorem hankelTrajectory_def {R : Type*} [Zero R] (L M : ℕ) (y : Fin L → R) :
    hankelTrajectory L M y =
      Matrix.of fun m i ↦ if h : m.val + i.val < L then y ⟨m.val + i.val, h⟩ else 0 :=
  rfl

/-- Entrywise evaluation of `Matrix.hankelTrajectory`. -/
theorem hankelTrajectory_apply {R : Type*} [Zero R] (L M : ℕ) (y : Fin L → R)
    (m : Fin M) (i : Fin (L - M + 1)) :
    hankelTrajectory L M y m i = if h : m.val + i.val < L then y ⟨m.val + i.val, h⟩ else 0 :=
  rfl

/-- Entrywise evaluation of `Matrix.hankelTrajectory` when `m + i < L`. -/
@[simp]
theorem hankelTrajectory_apply_of_lt {R : Type*} [Zero R] {L M : ℕ} (y : Fin L → R)
    {m : Fin M} {i : Fin (L - M + 1)} (h : m.val + i.val < L) :
    hankelTrajectory L M y m i = y ⟨m.val + i.val, h⟩ :=
  dite_eq_left h

/-- When `M ≤ L`, every index pair `(m, i) : Fin M × Fin (L - M + 1)` satisfies `m + i < L`, so
`hankelTrajectory L M y m i = y ⟨m.val + i.val, _⟩`. -/
theorem hankelTrajectory_apply_of_le {R : Type*} [Zero R] {L M : ℕ} (hML : M ≤ L)
    (y : Fin L → R) (m : Fin M) (i : Fin (L - M + 1)) :
    hankelTrajectory L M y m i = y ⟨m.val + i.val, by omega⟩ :=
  hankelTrajectory_apply_of_lt y (by omega)

/-- The `M × M` spatial-smoothing Gram matrix `Y * Yᴴ` of a length-`L` signal `y` at window
length `M`, where `Y = hankelTrajectory L M y`. -/
def smoothedGram {𝕜 : Type*} [RCLike 𝕜] (L M : ℕ) (y : Fin L → 𝕜) :
    Matrix (Fin M) (Fin M) 𝕜 :=
  hankelTrajectory L M y * (hankelTrajectory L M y)ᴴ

/-- Definitional equation for `Matrix.smoothedGram`. -/
theorem smoothedGram_def {𝕜 : Type*} [RCLike 𝕜] (L M : ℕ) (y : Fin L → 𝕜) :
    smoothedGram L M y = hankelTrajectory L M y * (hankelTrajectory L M y)ᴴ :=
  rfl

/-- Over an `RCLike` field `𝕜`, the spatial-smoothing Gram matrix `smoothedGram L M y` is
Hermitian. -/
theorem isHermitian_smoothedGram {𝕜 : Type*} [RCLike 𝕜] (L M : ℕ) (y : Fin L → 𝕜) :
    (smoothedGram L M y).IsHermitian :=
  isHermitian_mul_conjTranspose_self (hankelTrajectory L M y)

/-- Over an `RCLike` field `𝕜`, the spatial-smoothing Gram matrix `smoothedGram L M y` is
positive semidefinite. -/
theorem posSemidef_smoothedGram {𝕜 : Type*} [RCLike 𝕜] (L M : ℕ) (y : Fin L → 𝕜) :
    (smoothedGram L M y).PosSemidef := by
  simpa [smoothedGram] using posSemidef_conjTranspose_mul_self (hankelTrajectory L M y)ᴴ

end Definitions

/-! ### 2. Exact Vandermonde–Hankel and spatial-smoothing Gram factorizations -/

section Factorization

/-- Over a commutative ring `R`, if `1 ≤ M ≤ L`, the `M × (L - M + 1)` Hankel trajectory matrix of
`powerVandermonde L z *ᵥ s` factors as
`powerVandermonde M z * diagonal s * (powerVandermonde (L - M + 1) z)ᵀ`. -/
theorem hankelTrajectory_mulVec_powerVandermonde {R : Type*} [CommRing R] {L M K : ℕ}
    (hM : 1 ≤ M) (hML : M ≤ L) (z : Fin K → R) (s : Fin K → R) :
    hankelTrajectory L M ((powerVandermonde L z).mulVec s) =
      powerVandermonde M z * diagonal s * (powerVandermonde (L - M + 1) z)ᵀ := by
  ext m i
  have hm : m.val < M := m.isLt
  have hi : i.val < L - M + 1 := i.isLt
  have hM1 : M = (M - 1) + 1 := (Nat.sub_add_cancel hM).symm
  have hlt : m.val + i.val < L := by omega
  rw [hankelTrajectory_apply_of_lt _ hlt, Matrix.mul_apply]
  simp only [Matrix.mulVec, dotProduct, powerVandermonde_apply, Matrix.mul_diagonal,
    Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_add]
  ring

/-- Over an `RCLike` field `𝕜`, if `1 ≤ M ≤ L`, the `M × M` spatial-smoothing Gram matrix of
`powerVandermonde L z *ᵥ s` factors as `V_M(z) * R_s * V_M(z)ᴴ`. -/
theorem smoothedGram_mulVec_powerVandermonde {𝕜 : Type*} [RCLike 𝕜] {L M K : ℕ}
    (hM : 1 ≤ M) (hML : M ≤ L) (z : Fin K → 𝕜) (s : Fin K → 𝕜) :
    smoothedGram L M ((powerVandermonde L z).mulVec s) =
      powerVandermonde M z *
        (diagonal s * (powerVandermonde (L - M + 1) z)ᵀ *
          ((powerVandermonde (L - M + 1) z)ᵀ)ᴴ * (diagonal s)ᴴ) *
        (powerVandermonde M z)ᴴ := by
  rw [smoothedGram_def, hankelTrajectory_mulVec_powerVandermonde hM hML z s]
  simp only [conjTranspose_mul, Matrix.mul_assoc]

end Factorization

/-! ### 3. Signal-subspace, rank, and noise-kernel recovery -/

section SubspaceRecovery

/-- Over an `RCLike` field `𝕜`, if `K ≤ L - M + 1`, `z : Fin K → 𝕜` is injective, and every
amplitude `s k` is nonzero, then the smoothed source correlation matrix
`diagonal s * V_{L - M + 1}(z)ᵀ * (V_{L - M + 1}(z)ᵀ)ᴴ * (diagonal s)ᴴ` is positive definite. -/
theorem posDef_smoothedSourceGram {𝕜 : Type*} [RCLike 𝕜] {L M K : ℕ}
    (hK_snap : K ≤ L - M + 1) {z : Fin K → 𝕜} (hz : Function.Injective z)
    {s : Fin K → 𝕜} (hs : ∀ k, s k ≠ 0) :
    (diagonal s * (powerVandermonde (L - M + 1) z)ᵀ *
      ((powerVandermonde (L - M + 1) z)ᵀ)ᴴ * (diagonal s)ᴴ).PosDef := by
  let W : Matrix (Fin (L - M + 1)) (Fin K) 𝕜 :=
    ((powerVandermonde (L - M + 1) z)ᵀ)ᴴ * (diagonal s)ᴴ
  have hW_eq : W = powerVandermonde (L - M + 1) (star ∘ z) * diagonal (star ∘ s) := by
    ext i k
    simp [W, star_pow]
  have hW_inj : Function.Injective W.mulVec := by
    rw [hW_eq]
    intro x y hxy
    simp only [← mulVec_mulVec] at hxy
    have h1 : diagonal (star ∘ s) *ᵥ x = diagonal (star ∘ s) *ᵥ y :=
      mulVec_powerVandermonde_injective hK_snap (star_injective.comp hz) hxy
    ext k
    have hk := congr_fun h1 k
    simp only [mulVec_diagonal, Function.comp_apply] at hk
    exact mul_left_cancel₀ (star_ne_zero.mpr (hs k)) hk
  have hprod :
      Wᴴ * W = diagonal s * (powerVandermonde (L - M + 1) z)ᵀ *
        ((powerVandermonde (L - M + 1) z)ᵀ)ᴴ * (diagonal s)ᴴ := by
    simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← hprod]
  exact PosDef.conjTranspose_mul_self W hW_inj

/-- Over an `RCLike` field `𝕜`, if `1 ≤ M ≤ L`, `K ≤ M`, `K ≤ L - M + 1`, `z : Fin K → 𝕜` is
injective, and every amplitude `s k` is nonzero, then the column space of `smoothedGram L M y`
equals the column space of `powerVandermonde M z`. -/
theorem range_smoothedGram_eq {𝕜 : Type*} [RCLike 𝕜] {L M K : ℕ}
    (hM : 1 ≤ M) (hML : M ≤ L) (hKM : K ≤ M) (hK_snap : K ≤ L - M + 1)
    {z : Fin K → 𝕜} (hz : Function.Injective z) {s : Fin K → 𝕜} (hs : ∀ k, s k ≠ 0) :
    LinearMap.range (smoothedGram L M ((powerVandermonde L z).mulVec s)).mulVecLin =
      LinearMap.range (powerVandermonde M z).mulVecLin := by
  let V := powerVandermonde M z
  let Rs := diagonal s * (powerVandermonde (L - M + 1) z)ᵀ *
    ((powerVandermonde (L - M + 1) z)ᵀ)ᴴ * (diagonal s)ᴴ
  have hfac : smoothedGram L M ((powerVandermonde L z).mulVec s) = V * Rs * Vᴴ :=
    smoothedGram_mulVec_powerVandermonde hM hML z s
  rw [hfac]
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    refine ⟨Rs *ᵥ (Vᴴ *ᵥ u), ?_⟩
    change V *ᵥ (Rs *ᵥ (Vᴴ *ᵥ u)) = (V * Rs * Vᴴ) *ᵥ u
    exact ((Matrix.mulVec_mulVec u (V * Rs) Vᴴ).symm.trans
      (Matrix.mulVec_mulVec (Vᴴ *ᵥ u) V Rs).symm).symm
  · rintro _ ⟨x, rfl⟩
    have hRs_surj : Function.Surjective Rs.mulVecLin :=
      LinearMap.injective_iff_surjective.mp
        (posDef_smoothedSourceGram hK_snap hz hs).mulVec_injective
    have hG_surj : Function.Surjective (Vᴴ * V).mulVecLin :=
      LinearMap.injective_iff_surjective.mp
        (posDef_conjTranspose_mul_powerVandermonde hKM hz).mulVec_injective
    obtain ⟨w, hw⟩ := hRs_surj x
    obtain ⟨y, hy⟩ := hG_surj w
    rw [Matrix.mulVecLin_apply] at hw hy
    have hVy : Vᴴ *ᵥ (V *ᵥ y) = w := by
      simpa [Matrix.mulVec_mulVec] using hy
    refine ⟨V *ᵥ y, ?_⟩
    change (V * Rs * Vᴴ) *ᵥ (V *ᵥ y) = V *ᵥ x
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVy, hw]

/-- Over an `RCLike` field `𝕜`, under the spatial-smoothing hypotheses `1 ≤ M ≤ L`, `K ≤ M`,
`K ≤ L - M + 1`, `z` injective, and `∀ k, s k ≠ 0`, `smoothedGram L M y` has exact rank `K`. -/
theorem rank_smoothedGram_eq {𝕜 : Type*} [RCLike 𝕜] {L M K : ℕ}
    (hM : 1 ≤ M) (hML : M ≤ L) (hKM : K ≤ M) (hK_snap : K ≤ L - M + 1)
    {z : Fin K → 𝕜} (hz : Function.Injective z) {s : Fin K → 𝕜} (hs : ∀ k, s k ≠ 0) :
    (smoothedGram L M ((powerVandermonde L z).mulVec s)).rank = K := by
  rw [← Matrix.finrank_range_mulVecLin, range_smoothedGram_eq hM hML hKM hK_snap hz hs,
    Matrix.finrank_range_mulVecLin, rank_powerVandermonde hKM hz]

/-- Over an `RCLike` field `𝕜`, under the spatial-smoothing hypotheses `1 ≤ M ≤ L`, `K ≤ M`,
`K ≤ L - M + 1`, `z` injective, and `∀ k, s k ≠ 0`, a vector `u` lies in the kernel of
`smoothedGram L M y` if and only if `(powerVandermonde M z)ᴴ *ᵥ u = 0`. -/
theorem smoothedGram_mulVec_eq_zero_iff {𝕜 : Type*} [RCLike 𝕜] {L M K : ℕ}
    (hM : 1 ≤ M) (hML : M ≤ L) (hKM : K ≤ M) (hK_snap : K ≤ L - M + 1)
    {z : Fin K → 𝕜} (hz : Function.Injective z) {s : Fin K → 𝕜} (hs : ∀ k, s k ≠ 0)
    (u : Fin M → 𝕜) :
    smoothedGram L M ((powerVandermonde L z).mulVec s) *ᵥ u = 0 ↔
      (powerVandermonde M z)ᴴ *ᵥ u = 0 := by
  let V := powerVandermonde M z
  let Rs := diagonal s * (powerVandermonde (L - M + 1) z)ᵀ *
    ((powerVandermonde (L - M + 1) z)ᵀ)ᴴ * (diagonal s)ᴴ
  have hmul :
      smoothedGram L M ((powerVandermonde L z).mulVec s) *ᵥ u = V *ᵥ (Rs *ᵥ (Vᴴ *ᵥ u)) := by
    rw [smoothedGram_mulVec_powerVandermonde hM hML z s]
    change (V * Rs * Vᴴ) *ᵥ u = V *ᵥ (Rs *ᵥ (Vᴴ *ᵥ u))
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hmul]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, mulVec_zero, mulVec_zero]⟩
  have h1 : Rs *ᵥ (Vᴴ *ᵥ u) = 0 :=
    mulVec_powerVandermonde_injective hKM hz (h.trans (mulVec_zero V).symm)
  exact (posDef_smoothedSourceGram hK_snap hz hs).mulVec_injective (h1.trans (mulVec_zero Rs).symm)

end SubspaceRecovery

/-! ### 4. Hermitian spectral subspace eigendecomposition -/

section SpectralSubspace

/-- Every `M × M` complex Hermitian matrix `R` of rank `K` admits an orthonormal spectral
decomposition `R = E_s * diagonal (ofReal ∘ Λ_s) * E_sᴴ + E_n * diagonal (ofReal ∘ Λ_n) * E_nᴴ`
with `E_s` (`M × K`) spanning `range R.mulVecLin` with nonzero eigenvalues `Λ_s` and `E_n`
(`M × (M - K)`) spanning `ker R.mulVecLin` with `Λ_n = 0`. -/
theorem exists_subspace_eigendecomposition {M K : ℕ}
    (R : Matrix (Fin M) (Fin M) ℂ) (hR : R.IsHermitian) (hrk : R.rank = K) :
    ∃ (E_s : Matrix (Fin M) (Fin K) ℂ) (Λ_s : Fin K → ℝ)
      (E_n : Matrix (Fin M) (Fin (M - K)) ℂ) (Λ_n : Fin (M - K) → ℝ),
      E_sᴴ * E_s = 1 ∧
      E_nᴴ * E_n = 1 ∧
      E_sᴴ * E_n = 0 ∧
      R = E_s * diagonal (Complex.ofReal ∘ Λ_s) * E_sᴴ +
        E_n * diagonal (Complex.ofReal ∘ Λ_n) * E_nᴴ ∧
      LinearMap.range E_s.mulVecLin = LinearMap.range R.mulVecLin ∧
      LinearMap.range E_n.mulVecLin = LinearMap.ker R.mulVecLin ∧
      (∀ k, Λ_s k ≠ 0) ∧
      Λ_n = 0 := by
  classical
  let U : Matrix (Fin M) (Fin M) ℂ := hR.eigenvectorUnitary
  let lam : Fin M → ℝ := hR.eigenvalues
  have hspec : R = U * diagonal (Complex.ofReal ∘ lam) * Uᴴ := by
    simpa [U, lam, star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using hR.spectral_theorem
  have hU_left : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using hR.eigenvectorUnitary.prop.1
  have hU_right : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using hR.eigenvectorUnitary.prop.2
  have hs_card : Fintype.card {i : Fin M // lam i ≠ 0} = K := by
    rw [← hR.rank_eq_card_non_zero_eigs, hrk]
  have hn_card : Fintype.card {i : Fin M // ¬ lam i ≠ 0} = M - K := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hs_card]
  let e_s : Fin K ≃ {i : Fin M // lam i ≠ 0} := (Fintype.equivFinOfCardEq hs_card).symm
  let e_n : Fin (M - K) ≃ {i : Fin M // ¬ lam i ≠ 0} := (Fintype.equivFinOfCardEq hn_card).symm
  let σ_s : Fin K → Fin M := fun k ↦ (e_s k).val
  let σ_n : Fin (M - K) → Fin M := fun j ↦ (e_n j).val
  have hσs_inj : Function.Injective σ_s := Subtype.val_injective.comp e_s.injective
  have hσn_inj : Function.Injective σ_n := Subtype.val_injective.comp e_n.injective
  let E_s : Matrix (Fin M) (Fin K) ℂ := U.submatrix id σ_s
  let Λ_s : Fin K → ℝ := fun k ↦ lam (σ_s k)
  let E_n : Matrix (Fin M) (Fin (M - K)) ℂ := U.submatrix id σ_n
  let Λ_n : Fin (M - K) → ℝ := 0
  have hEs_orth : E_sᴴ * E_s = 1 := by
    ext k₁ k₂
    have hUij := congr_fun (congr_fun hU_left (σ_s k₁)) (σ_s k₂)
    simpa [E_s, Matrix.mul_apply, hσs_inj.eq_iff, Matrix.one_apply] using hUij
  have hEn_orth : E_nᴴ * E_n = 1 := by
    ext j₁ j₂
    have hUij := congr_fun (congr_fun hU_left (σ_n j₁)) (σ_n j₂)
    simpa [E_n, Matrix.mul_apply, hσn_inj.eq_iff, Matrix.one_apply] using hUij
  have hEsn_orth : E_sᴴ * E_n = 0 := by
    ext k j
    have hne : σ_s k ≠ σ_n j := fun heq ↦ (e_n j).property (congrArg lam heq ▸ (e_s k).property)
    have hUij := congr_fun (congr_fun hU_left (σ_s k)) (σ_n j)
    simpa [E_s, E_n, Matrix.mul_apply, Matrix.one_apply, hne] using hUij
  have hdiag_zero : diagonal (Complex.ofReal ∘ Λ_n) = 0 := by
    ext j₁ j₂
    simp [Λ_n]
  have hR_simp : R = E_s * diagonal (Complex.ofReal ∘ Λ_s) * E_sᴴ := by
    ext a b
    rw [hspec]
    have hlhs :
        (U * diagonal (Complex.ofReal ∘ lam) * Uᴴ) a b =
          ∑ i : Fin M, U a i * Complex.ofReal (lam i) * star (U b i) := by
      rw [Matrix.mul_apply]
      simp [Matrix.mul_diagonal]
    have hrhs :
        (E_s * diagonal (Complex.ofReal ∘ Λ_s) * E_sᴴ) a b =
          ∑ k : Fin K, E_s a k * Complex.ofReal (Λ_s k) * star (E_s b k) := by
      rw [Matrix.mul_apply]
      simp [Matrix.mul_diagonal]
    rw [hlhs, hrhs]
    have hsplit := (Fintype.sum_subtype_add_sum_subtype (fun i : Fin M ↦ lam i ≠ 0)
      (fun i ↦ U a i * Complex.ofReal (lam i) * star (U b i))).symm
    have hn_zero :
        ∑ i : {i : Fin M // ¬ lam i ≠ 0},
          U a i.val * Complex.ofReal (lam i.val) * star (U b i.val) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hli : lam i.val = 0 := not_not.mp i.property
      simp [hli]
    rw [hsplit, hn_zero, add_zero]
    exact (Equiv.sum_comp e_s (fun i : {i : Fin M // lam i ≠ 0} ↦
      U a i.val * Complex.ofReal (lam i.val) * star (U b i.val))).symm
  have hR_eq : R = E_s * diagonal (Complex.ofReal ∘ Λ_s) * E_sᴴ +
      E_n * diagonal (Complex.ofReal ∘ Λ_n) * E_nᴴ := by
    rw [hdiag_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, hR_simp]
  have hΛs_ne : ∀ k, Λ_s k ≠ 0 := fun k ↦ (e_s k).property
  have hrange_Es : LinearMap.range E_s.mulVecLin = LinearMap.range R.mulVecLin := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      let y : Fin K → ℂ := fun k ↦ (Complex.ofReal (Λ_s k))⁻¹ * x k
      have hEsy : E_sᴴ *ᵥ (E_s *ᵥ y) = y := by
        rw [Matrix.mulVec_mulVec, hEs_orth, one_mulVec]
      refine ⟨E_s *ᵥ y, ?_⟩
      change R *ᵥ (E_s *ᵥ y) = E_s *ᵥ x
      rw [hR_simp, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hEsy]
      congr 1
      ext k
      rw [mulVec_diagonal]
      have hk : Complex.ofReal (Λ_s k) ≠ 0 := Complex.ofReal_ne_zero.mpr (hΛs_ne k)
      simp [y, mul_inv_cancel_left₀ hk]
    · rintro _ ⟨u, rfl⟩
      refine ⟨diagonal (Complex.ofReal ∘ Λ_s) *ᵥ (E_sᴴ *ᵥ u), ?_⟩
      change E_s *ᵥ (diagonal (Complex.ofReal ∘ Λ_s) *ᵥ (E_sᴴ *ᵥ u)) = R *ᵥ u
      rw [hR_simp, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hrange_En : LinearMap.range E_n.mulVecLin = LinearMap.ker R.mulVecLin := by
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      rw [LinearMap.mem_ker]
      change R *ᵥ (E_n *ᵥ w) = 0
      have hEnw : E_sᴴ *ᵥ (E_n *ᵥ w) = 0 := by
        rw [Matrix.mulVec_mulVec, hEsn_orth, zero_mulVec]
      rw [hR_simp, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hEnw,
        mulVec_zero, mulVec_zero]
    · intro u hu
      rw [LinearMap.mem_ker] at hu
      change R *ᵥ u = 0 at hu
      rw [hR_simp, Matrix.mul_assoc, ← Matrix.mulVec_mulVec] at hu
      have h1 : diagonal (Complex.ofReal ∘ Λ_s) *ᵥ (E_sᴴ *ᵥ u) = 0 := by
        have h2 := congrArg (E_sᴴ *ᵥ ·) hu
        rwa [Matrix.mulVec_mulVec, hEs_orth, one_mulVec, mulVec_zero,
          ← Matrix.mulVec_mulVec] at h2
      have hEsu : E_sᴴ *ᵥ u = 0 := by
        ext k
        have hk1 := congr_fun h1 k
        rw [mulVec_diagonal] at hk1
        exact (mul_eq_zero.mp hk1).resolve_left (Complex.ofReal_ne_zero.mpr (hΛs_ne k))
      refine ⟨E_nᴴ *ᵥ u, ?_⟩
      change E_n *ᵥ (E_nᴴ *ᵥ u) = u
      ext m
      have hum : ((U * Uᴴ) *ᵥ u) m = u m := by rw [hU_right, one_mulVec]
      rw [← hum]
      have hswap :
          ((U * Uᴴ) *ᵥ u) m =
            ∑ j : Fin M, U m j * ∑ i : Fin M, star (U i j) * u i := by
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hswap]
      have hsplit := (Fintype.sum_subtype_add_sum_subtype (fun i : Fin M ↦ lam i ≠ 0)
        (fun j ↦ U m j * ∑ i : Fin M, star (U i j) * u i)).symm
      have hs_zero :
          ∑ j : {i : Fin M // lam i ≠ 0},
            U m j.val * ∑ i : Fin M, star (U i j.val) * u i = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        let k : Fin K := e_s.symm j
        have hjk : σ_s k = j.val := congrArg Subtype.val (e_s.apply_symm_apply j)
        have hk0 : (E_sᴴ *ᵥ u) k = 0 := congr_fun hEsu k
        have hsum0 : ∑ i : Fin M, star (U i j.val) * u i = 0 := by
          simpa [E_s, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, hjk] using hk0
        rw [hsum0, mul_zero]
      rw [hsplit, hs_zero, zero_add]
      have hrhs_en :
          (E_n *ᵥ (E_nᴴ *ᵥ u)) m =
            ∑ k : Fin (M - K), U m (σ_n k) * ∑ i : Fin M, star (U i (σ_n k)) * u i := by
        simp [E_n, Matrix.mulVec, dotProduct]
      rw [hrhs_en]
      exact Equiv.sum_comp e_n (fun j : {i : Fin M // ¬ lam i ≠ 0} ↦
        U m j.val * ∑ i : Fin M, star (U i j.val) * u i)
  exact ⟨E_s, Λ_s, E_n, Λ_n, hEs_orth, hEn_orth, hEsn_orth, hR_eq,
    hrange_Es, hrange_En, hΛs_ne, rfl⟩

end SpectralSubspace

/-! ### 5. Concrete witnesses and sharpness counterexamples -/

section Witnesses

/-- Concrete `L = 4, M = 3, K = 2` spatial-smoothing witness over `ℂ`: for distinct nodes
`z = ![1, Complex.I]` and nonzero amplitudes `s = ![1, 1]`, the single-snapshot outer product
`y * yᴴ` has rank `1`, whereas spatial smoothing at window length `M = 3` recovers exact rank `2`
and exact signal subspace `range (powerVandermonde 3 z).mulVecLin`. -/
theorem smoothedGram_four_three_two_witness :
    let z : Fin 2 → ℂ := ![1, Complex.I]
    let s : Fin 2 → ℂ := ![1, 1]
    let y : Fin 4 → ℂ := (powerVandermonde 4 z).mulVec s
    let R_single : Matrix (Fin 4) (Fin 4) ℂ :=
      Matrix.replicateCol (Fin 1) y * (Matrix.replicateCol (Fin 1) y)ᴴ
    R_single.rank = 1 ∧
      (smoothedGram 4 3 y).rank = 2 ∧
      LinearMap.range (smoothedGram 4 3 y).mulVecLin =
        LinearMap.range (powerVandermonde 3 z).mulVecLin := by
  intro z s y R_single
  have hz : Function.Injective z := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have him := congr_arg Complex.im hij
      norm_num [z] at him
    · have him := congr_arg Complex.im hij
      norm_num [z] at him
    · rfl
  have hs : ∀ k, s k ≠ 0 := by
    intro k
    fin_cases k <;> norm_num [s]
  have hsingle_le : R_single.rank ≤ 1 := by
    have h1 := Matrix.rank_mul_le_right (Matrix.replicateCol (Fin 1) y)
      ((Matrix.replicateCol (Fin 1) y)ᴴ)
    have h2 : ((Matrix.replicateCol (Fin 1) y)ᴴ).rank ≤ 1 := by
      simpa using ((Matrix.replicateCol (Fin 1) y)ᴴ).rank_le_height
    exact h1.trans h2
  have hsingle_nz : R_single.rank ≠ 0 := by
    intro hr0
    rw [← Matrix.finrank_range_mulVecLin] at hr0
    have hbot : LinearMap.range R_single.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hr0
    have hmem : R_single *ᵥ Pi.single 0 1 ∈ (⊥ : Submodule ℂ (Fin 4 → ℂ)) :=
      hbot ▸ ⟨Pi.single 0 1, rfl⟩
    have hvec : R_single *ᵥ Pi.single 0 1 = 0 := (Submodule.mem_bot ℂ).mp hmem
    have h00 := congr_fun hvec 0
    simp [R_single, y, z, s, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      at h00
  exact ⟨by omega,
    rank_smoothedGram_eq (by omega) (by omega) (by omega) (by omega) hz hs,
    range_smoothedGram_eq (by omega) (by omega) (by omega) (by omega) hz hs⟩

/-- Snapshot-count sharpness witness: for `L = 3, M = 3, K = 2` (violating `K ≤ L - M + 1`),
`z = ![1, 2]`, and `s = ![1, 1]` over `ℂ`, `smoothedGram 3 3 y` has rank at most `1 < 2`. -/
theorem smoothedGram_short_snapshot_witness :
    let z : Fin 2 → ℂ := ![1, 2]
    let s : Fin 2 → ℂ := ![1, 1]
    (smoothedGram 3 3 ((powerVandermonde 3 z).mulVec s)).rank < 2 := by
  intro z s
  rw [smoothedGram_def]
  have h1 := Matrix.rank_mul_le_right
    (hankelTrajectory 3 3 ((powerVandermonde 3 z).mulVec s))
    ((hankelTrajectory 3 3 ((powerVandermonde 3 z).mulVec s))ᴴ)
  have h2 : ((hankelTrajectory 3 3 ((powerVandermonde 3 z).mulVec s))ᴴ).rank ≤ 1 := by
    simpa using ((hankelTrajectory 3 3 ((powerVandermonde 3 z).mulVec s))ᴴ).rank_le_height
  omega

/-- Nonzero-amplitude sharpness witness: for `L = 4, M = 2, K = 2`, `z = ![1, 2]`, and
`s = ![1, 0]` (violating `∀ k, s k ≠ 0`) over `ℂ`, `smoothedGram 4 2 y` has rank `1 < 2`. -/
theorem smoothedGram_zero_amplitude_witness :
    let z : Fin 2 → ℂ := ![1, 2]
    let s : Fin 2 → ℂ := ![1, 0]
    (smoothedGram 4 2 ((powerVandermonde 4 z).mulVec s)).rank < 2 := by
  intro z s
  let z1 : Fin 1 → ℂ := ![1]
  let s1 : Fin 1 → ℂ := ![1]
  have hy : (powerVandermonde 4 z).mulVec s = (powerVandermonde 4 z1).mulVec s1 := by
    ext ℓ
    simp [Matrix.mulVec, dotProduct, z, s, z1, s1]
  have hz1 : Function.Injective z1 := fun i j _ ↦ by
    obtain rfl : i = 0 := Fin.eq_zero i
    obtain rfl : j = 0 := Fin.eq_zero j
    rfl
  have hs1 : ∀ k, s1 k ≠ 0 := fun k ↦ by
    obtain rfl : k = 0 := Fin.eq_zero k
    norm_num [s1]
  rw [hy, rank_smoothedGram_eq (by omega) (by omega) (by omega) (by omega) hz1 hs1]
  omega

end Witnesses

end Matrix
