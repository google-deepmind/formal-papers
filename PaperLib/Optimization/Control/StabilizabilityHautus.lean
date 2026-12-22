/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Popov–Belevitch–Hautus Stabilizability, Detectability, and Open-Disk Pole Regions

This module develops the Popov–Belevitch–Hautus (PBH) spectral and matrix-rank characterizations
of discrete-time detectability and stabilizability over `ℝ`, together with quantitative open-disk
`α`-stabilizability (`Matrix.IsDiskStabilizable`) and scaled Stein–Lyapunov matrix inequalities.
All results are proved unconditionally under standard Lean axioms:

1. **Reindexing, similarity, and upper block-triangular Schur stability**: invariance of
   `Matrix.IsSchurStable` under bijective index equivalences
   (`Matrix.isSchurStable_submatrix_equiv_iff`), exact reduction of upper block-triangular Schur
   stability to the diagonal blocks (`Matrix.isSchurStable_fromBlocks_zero_botLeft_iff`), and
   equivalence of subtractive and additive feedback conventions
   (`Matrix.isStabilizable_iff_exists_add_mul_isSchurStable`,
   `Matrix.isDetectable_iff_exists_add_mul_isSchurStable`).
2. **Hautus pencil rank and eigenvector duality over arbitrary fields**: full-rank characterizations
   of `fromRows (A - μ • 1) C` via right eigenvectors in `ker C`
   (`Matrix.rank_fromRows_sub_smul_one_eq_card_iff`) and of `fromCols (A - μ • 1) B` via left
   eigenvectors in `ker Bᵀ` (`Matrix.rank_fromCols_sub_smul_one_eq_card_iff`).
3. **PBH detectability and stabilizability over `ℝ`**: right-eigenvector and vertical-pencil rank
   criteria for `Matrix.IsDetectable` (`Matrix.isDetectable_iff_pbh_eigenvector`,
   `Matrix.isDetectable_iff_forall_rank_fromRows`), proved constructively via the Kalman observable
   canonical decomposition and observable detectability, and dual left-eigenvector and
   horizontal-pencil rank criteria for `Matrix.IsStabilizable` (`Matrix.isStabilizable_iff_pbh`,
   `Matrix.isStabilizable_iff_forall_rank_fromCols`).
4. **Open-disk `α`-stabilizability and scaled Stein–Lyapunov inequalities**: definition and basic
   properties of `Matrix.IsDiskStabilizable`, rescaling equivalence with
   `IsStabilizable (α⁻¹ • A) (α⁻¹ • B)` for `0 < α`, complex PBH and Hautus rank criteria on
   `α ≤ ‖μ‖`, the scaled discrete Stein–Lyapunov inequality
   `((α ^ 2) • P - (A + B * K)ᵀ * P * (A + B * K)).PosDef`, the three-way `List.TFAE`
   (`Matrix.isDiskStabilizable_tfae`), and universal `α`-stabilizability of controllable pairs
   (`Matrix.IsControllable.isDiskStabilizable`).
5. **Two-dimensional separation witnesses**: explicit `Fin 2` single-input pairs separating
   `1`-disk stabilizability from controllability
   (`Matrix.exists_isDiskStabilizable_not_isControllable_fin_two`) and separating `1`-disk
   stabilizability from `(1 / 2)`-disk stabilizability
   (`Matrix.exists_isDiskStabilizable_one_not_half_fin_two`).

## Main definitions

- `Matrix.IsDiskStabilizable`: open-disk `α`-stabilizability for a real matrix pair `(A, B)`.

## Main results

- `Matrix.isSchurStable_submatrix_equiv_iff`,
  `Matrix.isSchurStable_fromBlocks_zero_botLeft_iff`,
  `Matrix.isStabilizable_iff_exists_add_mul_isSchurStable`,
  `Matrix.isDetectable_iff_exists_add_mul_isSchurStable`.
- `Matrix.rank_fromRows_sub_smul_one_eq_card_iff`,
  `Matrix.rank_fromCols_sub_smul_one_eq_card_iff`.
- `Matrix.isDetectable_iff_pbh_eigenvector`, `Matrix.isDetectable_iff_forall_rank_fromRows`,
  `Matrix.isStabilizable_iff_pbh`, `Matrix.isStabilizable_iff_forall_rank_fromCols`.
- `Matrix.isDiskStabilizable_def`, `Matrix.isDiskStabilizable_iff`,
  `Matrix.isDiskStabilizable_one_iff_isStabilizable`, `Matrix.IsDiskStabilizable.mono`,
  `Matrix.not_isDiskStabilizable_of_nonpos`,
  `Matrix.isDiskStabilizable_iff_isStabilizable_inv_smul`,
  `Matrix.isDiskStabilizable_iff_pbh`,
  `Matrix.isDiskStabilizable_iff_forall_rank_fromCols`,
  `Matrix.isDiskStabilizable_iff_exists_posDef_lyapunov`,
  `Matrix.isDiskStabilizable_tfae`, `Matrix.IsControllable.isDiskStabilizable`.
- `Matrix.exists_isDiskStabilizable_not_isControllable_fin_two`,
  `Matrix.exists_isDiskStabilizable_one_not_half_fin_two`.

## References

* M. L. J. Hautus, "Controllability and observability conditions of linear autonomous systems",
  *Indagationes Mathematicae* 72 (1969), pp. 443–448.
* R. E. Kalman, "On the general theory of control systems", *Proceedings of the First IFAC
  Congress on Automatic Control*, Moscow, Vol. 1, 1960, pp. 481–492.
* B. D. O. Anderson and J. B. Moore, *Optimal Control: Linear Quadratic Methods*, Prentice-Hall,
  Englewood Cliffs, NJ, 1990, Ch. 2–4 & Appendix C, ISBN 0-13-638560-5.
* P. Lancaster and L. Rodman, *Algebraic Riccati Equations*, Clarendon Press, Oxford, 1995,
  Ch. 1–5, ISBN 978-0-19-853795-3.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  Ch. 2, 5, 7, ISBN 978-0-521-54823-6.
* Amir Shakouri, Marieke Heidema, Henk J. van Waarde, *Robust stabilization of discrete-time
  linear systems requires nonlinear dynamic feedback*, arXiv:2608.19010 (2026) (source licensed
  under CC BY 4.0).

## Tags

stabilizability, detectability, Popov-Belevitch-Hautus, Hautus pencil, Stein inequality,
Schur stability
-/

public section

open Filter
open scoped Topology Matrix

namespace Matrix

/-! ### 1. Reindexing, similarity, and upper block-triangular Schur stability -/

section SchurInvariance

private lemma submatrix_equiv_pow {l n R : Type*} [Fintype l] [DecidableEq l] [Fintype n]
    [DecidableEq n] [Semiring R] (M : Matrix n n R) (e : l ≃ n) (k : ℕ) :
    (M.submatrix e e) ^ k = (M ^ k).submatrix e e := by
  induction k with
  | zero => exact (submatrix_one_equiv e).symm
  | succ k ih => rw [pow_succ, pow_succ, ih, submatrix_mul_equiv _ _ _ e]

private lemma isSchurStable_submatrix_equiv_of_isSchurStable {l n : Type*} [Fintype l]
    [DecidableEq l] [Fintype n] [DecidableEq n] {M : Matrix n n ℝ} (e : l ≃ n)
    (hM : M.IsSchurStable) :
    (M.submatrix e e).IsSchurStable := by
  rw [isSchurStable_iff] at hM ⊢
  have hcont : Continuous (fun X : Matrix n n ℝ ↦ X.submatrix e e) := by fun_prop
  have hlim : Tendsto (fun k : ℕ ↦ (M ^ k).submatrix e e) atTop
      (𝓝 ((0 : Matrix n n ℝ).submatrix e e)) :=
    (hcont.tendsto 0).comp hM
  rw [submatrix_zero] at hlim
  exact hlim.congr fun k ↦ (submatrix_equiv_pow M e k).symm

/-- Bijective coordinate reindexing preserves and reflects discrete-time Schur stability:
`(M.submatrix e e).IsSchurStable ↔ M.IsSchurStable`. -/
theorem isSchurStable_submatrix_equiv_iff {l n : Type*} [Fintype l] [DecidableEq l] [Fintype n]
    [DecidableEq n] {M : Matrix n n ℝ} (e : l ≃ n) :
    (M.submatrix e e).IsSchurStable ↔ M.IsSchurStable := by
  refine ⟨fun h ↦ ?_, isSchurStable_submatrix_equiv_of_isSchurStable e⟩
  have hsymm := isSchurStable_submatrix_equiv_of_isSchurStable e.symm h
  have heq : (M.submatrix e e).submatrix e.symm e.symm = M := by
    ext i j
    simp [submatrix_apply]
  rwa [heq] at hsymm

private lemma conj_pow_of_isUnit_det {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {P : Matrix n n R} (hP : IsUnit P.det) (M : Matrix n n R) (k : ℕ) :
    (P * M * P⁻¹) ^ k = P * (M ^ k) * P⁻¹ := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.mul_one, mul_nonsing_inv P hP]
  | succ k ih =>
    calc
      (P * M * P⁻¹) ^ (k + 1) = (P * (M ^ k) * P⁻¹) * (P * M * P⁻¹) := by rw [pow_succ, ih]
      _ = P * (M ^ k) * (P⁻¹ * P) * M * P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = P * (M ^ (k + 1)) * P⁻¹ := by
        rw [nonsing_inv_mul P hP, Matrix.mul_one, Matrix.mul_assoc P (M ^ k) M, ← pow_succ]

/-- Similarity invariance of discrete-time Schur stability: for any invertible matrix `P`
(`IsUnit P.det`), `P * M * P⁻¹` is Schur stable if and only if `M` is Schur stable. -/
private theorem isSchurStable_conj_iff {n : Type*} [Fintype n] [DecidableEq n] {P M : Matrix n n ℝ}
    (hP : IsUnit P.det) :
    (P * M * P⁻¹).IsSchurStable ↔ M.IsSchurStable := by
  rw [isSchurStable_iff, isSchurStable_iff]
  refine ⟨fun hconj ↦ ?_, fun hM ↦ ?_⟩
  · have hlim : Tendsto (fun k : ℕ ↦ P⁻¹ * ((P * M * P⁻¹) ^ k) * P) atTop
        (𝓝 (P⁻¹ * (0 : Matrix n n ℝ) * P)) :=
      ((tendsto_const_nhds.mul hconj).mul tendsto_const_nhds)
    rw [Matrix.mul_zero, Matrix.zero_mul] at hlim
    refine hlim.congr fun k ↦ ?_
    rw [conj_pow_of_isUnit_det hP M k]
    calc
      P⁻¹ * (P * (M ^ k) * P⁻¹) * P = (P⁻¹ * P) * (M ^ k) * (P⁻¹ * P) := by
        simp only [Matrix.mul_assoc]
      _ = M ^ k := by rw [nonsing_inv_mul P hP, Matrix.one_mul, Matrix.mul_one]
  · have hlim : Tendsto (fun k : ℕ ↦ P * (M ^ k) * P⁻¹) atTop
        (𝓝 (P * (0 : Matrix n n ℝ) * P⁻¹)) :=
      ((tendsto_const_nhds.mul hM).mul tendsto_const_nhds)
    rw [Matrix.mul_zero, Matrix.zero_mul] at hlim
    exact hlim.congr fun k ↦ (conj_pow_of_isUnit_det hP M k).symm

private lemma map_fromBlocks_zero_botLeft {l n R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (M₁ : Matrix l l R) (M₂ : Matrix l n R) (M₃ : Matrix n n R) :
    (fromBlocks M₁ M₂ 0 M₃).map f = fromBlocks (M₁.map f) (M₂.map f) 0 (M₃.map f) := by
  ext (i | j) (i' | j') <;> simp

private lemma map_fromBlocks_zero_topRight {l n R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (M₁ : Matrix l l R) (M₂ : Matrix n l R) (M₃ : Matrix n n R) :
    (fromBlocks M₁ 0 M₂ M₃).map f = fromBlocks (M₁.map f) 0 (M₂.map f) (M₃.map f) := by
  ext (i | j) (i' | j') <;> simp

/-- **Upper block-triangular Schur stability**: a real block matrix `fromBlocks M₁ M₂ 0 M₃` is
Schur stable if and only if both diagonal blocks `M₁` and `M₃` are Schur stable. -/
theorem isSchurStable_fromBlocks_zero_botLeft_iff {l n : Type*} [Fintype l] [DecidableEq l]
    [Fintype n] [DecidableEq n] {M₁ : Matrix l l ℝ} {M₂ : Matrix l n ℝ} {M₃ : Matrix n n ℝ} :
    (fromBlocks M₁ M₂ 0 M₃).IsSchurStable ↔ M₁.IsSchurStable ∧ M₃.IsSchurStable := by
  let φ : ℝ →+* ℂ := Complex.ofRealHom
  refine ⟨fun hblk ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₃⟩ ↦ ?_⟩
  · rw [isSchurStable_iff_forall_mem_spectrum_norm_lt_one] at hblk ⊢
    intro μ hμ
    obtain ⟨v₁, hv₁, hM₁v⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    let v : l ⊕ n → ℂ := Sum.elim v₁ 0
    have hv : v ≠ 0 := by
      intro h0
      apply hv₁
      ext i
      exact congrFun h0 (Sum.inl i)
    have hBv : ((fromBlocks M₁ M₂ 0 M₃).map φ) *ᵥ v = μ • v := by
      rw [map_fromBlocks_zero_botLeft]
      ext (i | j)
      · simpa [v, fromBlocks_mulVec] using congrFun hM₁v i
      · simp [v, fromBlocks_mulVec]
    exact hblk μ (mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, hBv⟩)
  · rw [← isSchurStable_transpose_iff]
    have htr : (fromBlocks M₁ᵀ 0 M₂ᵀ M₃ᵀ).IsSchurStable := by
      simpa [fromBlocks_transpose] using hblk.transpose
    rw [isSchurStable_iff_forall_mem_spectrum_norm_lt_one] at htr ⊢
    intro μ hμ
    obtain ⟨w₃, hw₃, hM₃w⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    let w : l ⊕ n → ℂ := Sum.elim 0 w₃
    have hw : w ≠ 0 := by
      intro h0
      apply hw₃
      ext j
      exact congrFun h0 (Sum.inr j)
    have hBw : ((fromBlocks M₁ᵀ 0 M₂ᵀ M₃ᵀ).map φ) *ᵥ w = μ • w := by
      rw [map_fromBlocks_zero_topRight]
      ext (i | j)
      · simp [w, fromBlocks_mulVec]
      · simpa [w, fromBlocks_mulVec] using congrFun hM₃w j
    exact htr μ (mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨w, hw, hBw⟩)
  · rw [isSchurStable_iff_forall_mem_spectrum_norm_lt_one] at h₁ h₃ ⊢
    intro μ hμ
    obtain ⟨v, hv, hBv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    rw [map_fromBlocks_zero_botLeft] at hBv
    let v₁ : l → ℂ := fun i ↦ v (Sum.inl i)
    let v₃ : n → ℂ := fun j ↦ v (Sum.inr j)
    have hv_eq : v = Sum.elim v₁ v₃ := by
      ext (i | j) <;> rfl
    rw [hv_eq, fromBlocks_mulVec, zero_mulVec, zero_add] at hBv
    have h₃_eq : (M₃.map φ) *ᵥ v₃ = μ • v₃ := by
      ext j
      exact congrFun hBv (Sum.inr j)
    by_cases hv₃ : v₃ = 0
    · have hv₁ : v₁ ≠ 0 := by
        intro hv₁0
        apply hv
        rw [hv_eq, hv₁0, hv₃]
        ext (i | j) <;> rfl
      have h₁_eq : (M₁.map φ) *ᵥ v₁ = μ • v₁ := by
        ext i
        have hi := congrFun hBv (Sum.inl i)
        simpa [hv₃] using hi
      exact h₁ μ (mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v₁, hv₁, h₁_eq⟩)
    · exact h₃ μ (mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v₃, hv₃, h₃_eq⟩)

/-- Sign-neutral characterization of state-feedback stabilizability: `(A, B)` is stabilizable if
and only if there exists `K : Matrix m n ℝ` such that `A + B * K` is Schur stable. -/
theorem isStabilizable_iff_exists_add_mul_isSchurStable {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} :
    IsStabilizable A B ↔ ∃ K : Matrix m n ℝ, (A + B * K).IsSchurStable := by
  rw [isStabilizable_iff]
  refine ⟨fun ⟨K, hK⟩ ↦ ⟨-K, ?_⟩, fun ⟨K, hK⟩ ↦ ⟨-K, ?_⟩⟩
  · rwa [Matrix.mul_neg, ← sub_eq_add_neg]
  · rwa [Matrix.mul_neg, sub_neg_eq_add]

/-- Sign-neutral characterization of output-injection detectability: `(A, C)` is detectable if and
only if there exists `L : Matrix n p ℝ` such that `A + L * C` is Schur stable. -/
theorem isDetectable_iff_exists_add_mul_isSchurStable {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] {A : Matrix n n ℝ} {C : Matrix p n ℝ} :
    IsDetectable A C ↔ ∃ L : Matrix n p ℝ, (A + L * C).IsSchurStable := by
  rw [isDetectable_iff]
  refine ⟨fun ⟨L, hL⟩ ↦ ⟨-L, ?_⟩, fun ⟨L, hL⟩ ↦ ⟨-L, ?_⟩⟩
  · rwa [Matrix.neg_mul, ← sub_eq_add_neg]
  · rwa [Matrix.neg_mul, sub_neg_eq_add]

end SchurInvariance

/-! ### 2. Hautus pencil rank and eigenvector duality over arbitrary fields -/

section PencilRankDuality

variable {K n m p : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- **Vertical Hautus pencil rank duality**: over any field `K`, the stacked observability pencil
`fromRows (A - μ • 1) C` has full column rank `Fintype.card n` if and only if no nonzero right
eigenvector of `A` with eigenvalue `μ` lies in the kernel of `C`. -/
theorem rank_fromRows_sub_smul_one_eq_card_iff (A : Matrix n n K) (C : Matrix p n K) (μ : K) :
    (fromRows (A - μ • 1) C).rank = Fintype.card n ↔
      ∀ v : n → K, v ≠ 0 → A *ᵥ v = μ • v → C *ᵥ v ≠ 0 := by
  let H : Matrix (n ⊕ p) n K := fromRows (A - μ • 1) C
  rw [rank_eq_card_iff_mulVec_injective, ← coe_mulVecLin, ← LinearMap.ker_eq_bot,
    Submodule.eq_bot_iff]
  refine ⟨fun hker v hv hAv hCv ↦ hv (hker v ?_), fun hpbh v hv ↦ ?_⟩
  · rw [LinearMap.mem_ker, mulVecLin_apply]
    ext (i | j)
    · simp [fromRows_mulVec, sub_mulVec, smul_mulVec, hAv]
    · simp [fromRows_mulVec, hCv]
  · by_contra hv_ne
    rw [LinearMap.mem_ker, mulVecLin_apply] at hv
    have hAv : A *ᵥ v = μ • v := by
      apply sub_eq_zero.mp
      ext i
      simpa [H, fromRows_mulVec, sub_mulVec, smul_mulVec] using congrFun hv (Sum.inl i)
    have hCv : C *ᵥ v = 0 := by
      ext j
      simpa [H, fromRows_mulVec] using congrFun hv (Sum.inr j)
    exact hpbh v hv_ne hAv hCv

/-- **Horizontal Hautus pencil rank duality**: over any field `K`, the augmented controllability
pencil `fromCols (A - μ • 1) B` has full row rank `Fintype.card n` if and only if no nonzero left
eigenvector of `A` (`Aᵀ *ᵥ v = μ • v`) lies in the kernel of `Bᵀ`. -/
theorem rank_fromCols_sub_smul_one_eq_card_iff [Finite m] (A : Matrix n n K) (B : Matrix n m K)
    (μ : K) :
    (fromCols (A - μ • 1) B).rank = Fintype.card n ↔
      ∀ v : n → K, v ≠ 0 → Aᵀ *ᵥ v = μ • v → Bᵀ *ᵥ v ≠ 0 := by
  have htr : (fromCols (A - μ • 1) B)ᵀ = fromRows (Aᵀ - μ • 1) Bᵀ := by
    rw [transpose_fromCols, transpose_sub, transpose_smul, transpose_one]
  rw [← rank_transpose, htr, rank_fromRows_sub_smul_one_eq_card_iff]

end PencilRankDuality

/-! ### 3. Popov–Belevitch–Hautus detectability and stabilizability over `ℝ` -/

section RealPBHStabilizability

private lemma mulVec_submatrix_equiv {l n m m' R : Type*} [Fintype l] [Fintype n]
    [CommSemiring R] (M : Matrix m n R) (el : m' ≃ m) (en : l ≃ n) (w : l → R) :
    (M.submatrix el en) *ᵥ w = fun a ↦ (M *ᵥ (w ∘ en.symm)) (el a) := by
  ext a
  simp only [mulVec, dotProduct, submatrix_apply, Function.comp_apply]
  rw [← Equiv.sum_comp en]
  simp

private lemma mulVec_submatrix_id_equiv {l n m R : Type*} [Fintype l] [Fintype n]
    [CommSemiring R] (M : Matrix m n R) (en : l ≃ n) (w : l → R) :
    (M.submatrix id en) *ᵥ w = M *ᵥ (w ∘ en.symm) := by
  ext a
  simp only [mulVec, dotProduct, submatrix_apply, id_eq, Function.comp_apply]
  rw [← Equiv.sum_comp en]
  simp

private lemma fromBlocks_zero_botLeft_pow_mulVec_inr {l r R : Type*} [Fintype l] [DecidableEq l]
    [Fintype r] [DecidableEq r] [CommRing R] (M₁ : Matrix l l R) (M₂ : Matrix l r R)
    (M₃ : Matrix r r R) (k : ℕ) (u₁ : l → R) (u₂ : r → R) :
    ∃ y₁ : l → R,
      ((fromBlocks M₁ M₂ 0 M₃) ^ k) *ᵥ Sum.elim u₁ u₂ = Sum.elim y₁ ((M₃ ^ k) *ᵥ u₂) := by
  induction k with
  | zero =>
    refine ⟨u₁, ?_⟩
    simp
  | succ k ih =>
    obtain ⟨y₁, hy₁⟩ := ih
    refine ⟨M₁ *ᵥ y₁ + M₂ *ᵥ ((M₃ ^ k) *ᵥ u₂), ?_⟩
    rw [pow_succ', ← mulVec_mulVec, hy₁, fromBlocks_mulVec, zero_mulVec, zero_add]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_mulVec, ← pow_succ']

private lemma isObservable_kalman_quotient_of_decomposition {d q : ℕ}
    {A' : Matrix (Fin d) (Fin d) ℝ} {C' : Matrix (Fin q) (Fin d) ℝ}
    {P : Matrix (Fin d) (Fin d) ℝ}
    {M₁ : Matrix (Fin (d - observabilityRank A' C')) (Fin (d - observabilityRank A' C')) ℝ}
    {M₂ : Matrix (Fin (d - observabilityRank A' C')) (Fin (observabilityRank A' C')) ℝ}
    {M₃ : Matrix (Fin (observabilityRank A' C')) (Fin (observabilityRank A' C')) ℝ}
    {G₁ : Matrix (Fin q) (Fin (observabilityRank A' C')) ℝ}
    (hPdet : IsUnit P.det)
    (hA_blk :
      (P * A' * P⁻¹).submatrix
        (kalmanBlockEquiv (by simpa using observabilityRank_le A' C'))
        (kalmanBlockEquiv (by simpa using observabilityRank_le A' C')) =
        fromBlocks M₁ M₂ 0 M₃)
    (hC_blk :
      (C' * P⁻¹).submatrix id
        (kalmanBlockEquiv (by simpa using observabilityRank_le A' C')) =
        fromCols 0 G₁) :
    IsObservable M₃ G₁ := by
  let r := observabilityRank A' C'
  have hr : r ≤ d := by simpa [r] using observabilityRank_le A' C'
  let e : Fin (d - r) ⊕ Fin r ≃ Fin d := kalmanBlockEquiv hr
  have hPPinv : P * P⁻¹ = 1 := mul_nonsing_inv P hPdet
  have hPinvP : P⁻¹ * P = 1 := nonsing_inv_mul P hPdet
  let Mhat : Matrix (Fin (d - r) ⊕ Fin r) (Fin (d - r) ⊕ Fin r) ℝ := fromBlocks M₁ M₂ 0 M₃
  let Ghat : Matrix (Fin q) (Fin (d - r) ⊕ Fin r) ℝ := fromCols 0 G₁
  -- Step 1: Identify `Ghat * Mhat ^ k` with the conjugated observability blocks
  have hGM : ∀ k : ℕ, Ghat * Mhat ^ k = (C' * (A' ^ k) * P⁻¹).submatrix id e := fun k ↦ by
    have hpow : Mhat ^ k = (P * (A' ^ k) * P⁻¹).submatrix e e := by
      dsimp [Mhat]
      rw [← hA_blk, submatrix_equiv_pow _ e k, conj_pow_of_isUnit_det hPdet A' k]
    have hmid : (C' * P⁻¹) * (P * (A' ^ k) * P⁻¹) = C' * (A' ^ k) * P⁻¹ := by
      calc
        (C' * P⁻¹) * (P * (A' ^ k) * P⁻¹) = C' * (P⁻¹ * P) * (A' ^ k) * P⁻¹ := by
          simp only [Matrix.mul_assoc]
        _ = C' * (A' ^ k) * P⁻¹ := by rw [hPinvP, Matrix.mul_one]
    dsimp [Ghat]
    rw [← hC_blk, hpow, submatrix_mul_equiv _ _ _ e, hmid]
  -- Step 2: Transport the unobservable subspace along `P` and compute its finrank
  let ψ : unobservableSubmodule A' C' ≃ₗ[ℝ] unobservableSubmodule Mhat Ghat :=
    { toFun := fun x ↦ ⟨(P *ᵥ x.val) ∘ e, mem_unobservableSubmodule_iff.mpr fun k ↦ by
        have hxk := mem_unobservableSubmodule_iff.mp x.property k
        have he : ((P *ᵥ x.val) ∘ e) ∘ e.symm = P *ᵥ x.val := by ext i; simp
        rw [hGM k, mulVec_submatrix_id_equiv, he, mulVec_mulVec, Matrix.mul_assoc, hPinvP,
          Matrix.mul_one]
        exact hxk⟩
      map_add' := fun x y ↦ by ext s; simp [mulVec_add]
      map_smul' := fun c x ↦ by ext s; simp [mulVec_smul]
      invFun := fun z ↦ ⟨P⁻¹ *ᵥ (z.val ∘ e.symm), mem_unobservableSubmodule_iff.mpr fun k ↦ by
        have hzk := mem_unobservableSubmodule_iff.mp z.property k
        rw [hGM k, mulVec_submatrix_id_equiv] at hzk
        have hPx : P *ᵥ (P⁻¹ *ᵥ (z.val ∘ e.symm)) = z.val ∘ e.symm := by
          rw [mulVec_mulVec, hPPinv, one_mulVec]
        rw [← hPx, mulVec_mulVec, Matrix.mul_assoc, hPinvP, Matrix.mul_one] at hzk
        exact hzk⟩
      left_inv := fun x ↦ by
        ext i
        have he : ((P *ᵥ x.val) ∘ e) ∘ e.symm = P *ᵥ x.val := by ext j; simp
        change (P⁻¹ *ᵥ (((P *ᵥ x.val) ∘ e) ∘ e.symm)) i = x.val i
        rw [he, mulVec_mulVec, hPinvP, one_mulVec]
      right_inv := fun z ↦ by
        ext s
        have hPs : P *ᵥ (P⁻¹ *ᵥ (z.val ∘ e.symm)) = z.val ∘ e.symm := by
          rw [mulVec_mulVec, hPPinv, one_mulVec]
        change ((P *ᵥ (P⁻¹ *ᵥ (z.val ∘ e.symm))) ∘ e) s = z.val s
        simp [hPs] }
  have hdim_Mhat : Module.finrank ℝ (unobservableSubmodule Mhat Ghat) = d - r := by
    rw [← ψ.finrank_eq]
    simpa [r] using finrank_unobservableSubmodule_eq_sub A' C'
  -- Step 3: Split `unobservableSubmodule Mhat Ghat` and conclude `unobservableSubmodule M₃ G₁ = ⊥`
  let θ : ((Fin (d - r) → ℝ) × unobservableSubmodule M₃ G₁) ≃ₗ[ℝ]
      unobservableSubmodule Mhat Ghat :=
    { toFun := fun p ↦ ⟨Sum.elim p.1 p.2.val, mem_unobservableSubmodule_iff.mpr fun k ↦ by
        have hu₂ := mem_unobservableSubmodule_iff.mp p.2.property k
        rw [← mulVec_mulVec]
        obtain ⟨y₁, hy₁⟩ := fromBlocks_zero_botLeft_pow_mulVec_inr M₁ M₂ M₃ k p.1 p.2.val
        rw [hy₁]
        dsimp [Ghat]
        rw [fromCols_mulVec, zero_mulVec, zero_add, Sum.elim_comp_inr, mulVec_mulVec]
        exact hu₂⟩
      map_add' := fun p q ↦ by ext (i | j) <;> rfl
      map_smul' := fun c p ↦ by ext (i | j) <;> rfl
      invFun := fun z ↦
        (fun i ↦ z.val (Sum.inl i),
          ⟨fun j ↦ z.val (Sum.inr j), mem_unobservableSubmodule_iff.mpr fun k ↦ by
            have hzk := mem_unobservableSubmodule_iff.mp z.property k
            have hz_eq : z.val =
                Sum.elim (fun i ↦ z.val (Sum.inl i)) (fun j ↦ z.val (Sum.inr j)) := by
              ext (i | j) <;> rfl
            rw [hz_eq, ← mulVec_mulVec] at hzk
            obtain ⟨y₁, hy₁⟩ := fromBlocks_zero_botLeft_pow_mulVec_inr M₁ M₂ M₃ k
              (fun i ↦ z.val (Sum.inl i)) (fun j ↦ z.val (Sum.inr j))
            rw [hy₁] at hzk
            dsimp [Ghat] at hzk
            rw [fromCols_mulVec, zero_mulVec, zero_add, Sum.elim_comp_inr, mulVec_mulVec] at hzk
            exact hzk⟩)
      left_inv := fun p ↦ by ext <;> rfl
      right_inv := fun z ↦ by ext (i | j) <;> rfl }
  have hdim_prod : (d - r) + Module.finrank ℝ (unobservableSubmodule M₃ G₁) = d - r := by
    have h1 := θ.finrank_eq
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hdim_Mhat]
      at h1
    exact h1
  have hdim_M₃ : Module.finrank ℝ (unobservableSubmodule M₃ G₁) = 0 := by omega
  have hrk_M₃ : observabilityRank M₃ G₁ = Fintype.card (Fin r) := by
    have hsum := finrank_unobservableSubmodule_add_observabilityRank M₃ G₁
    rw [hdim_M₃, zero_add] at hsum
    exact hsum
  exact (observabilityRank_eq_card_iff_isObservable M₃ G₁).mp hrk_M₃

private lemma isSchurStable_kalman_unobservable_of_pbh {d q : ℕ}
    {A' : Matrix (Fin d) (Fin d) ℝ} {C' : Matrix (Fin q) (Fin d) ℝ}
    {P : Matrix (Fin d) (Fin d) ℝ}
    {M₁ : Matrix (Fin (d - observabilityRank A' C')) (Fin (d - observabilityRank A' C')) ℝ}
    {M₂ : Matrix (Fin (d - observabilityRank A' C')) (Fin (observabilityRank A' C')) ℝ}
    {M₃ : Matrix (Fin (observabilityRank A' C')) (Fin (observabilityRank A' C')) ℝ}
    {G₁ : Matrix (Fin q) (Fin (observabilityRank A' C')) ℝ}
    (hpbh : ∀ (μ : ℂ) (w : Fin d → ℂ),
      1 ≤ ‖μ‖ → w ≠ 0 →
        (A'.map (algebraMap ℝ ℂ)) *ᵥ w = μ • w →
        (C'.map (algebraMap ℝ ℂ)) *ᵥ w ≠ 0)
    (hPdet : IsUnit P.det)
    (hA_blk :
      (P * A' * P⁻¹).submatrix
        (kalmanBlockEquiv (by simpa using observabilityRank_le A' C'))
        (kalmanBlockEquiv (by simpa using observabilityRank_le A' C')) =
        fromBlocks M₁ M₂ 0 M₃)
    (hC_blk :
      (C' * P⁻¹).submatrix id
        (kalmanBlockEquiv (by simpa using observabilityRank_le A' C')) =
        fromCols 0 G₁) :
    M₁.IsSchurStable := by
  let r := observabilityRank A' C'
  have hr : r ≤ d := by simpa [r] using observabilityRank_le A' C'
  let e : Fin (d - r) ⊕ Fin r ≃ Fin d := kalmanBlockEquiv hr
  have hPPinv : P * P⁻¹ = 1 := mul_nonsing_inv P hPdet
  have hPinvP : P⁻¹ * P = 1 := nonsing_inv_mul P hPdet
  let Mhat : Matrix (Fin (d - r) ⊕ Fin r) (Fin (d - r) ⊕ Fin r) ℝ := fromBlocks M₁ M₂ 0 M₃
  let Ghat : Matrix (Fin q) (Fin (d - r) ⊕ Fin r) ℝ := fromCols 0 G₁
  rw [isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  intro μ hμ
  by_contra! hμ_ge
  let φ : ℝ →+* ℂ := algebraMap ℝ ℂ
  -- Step 1: Lift a unit-exterior eigenvector `v₁` of `M₁` to a block vector `w`
  obtain ⟨v₁, hv₁, hM₁v⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  let w : Fin (d - r) ⊕ Fin r → ℂ := Sum.elim v₁ 0
  have hw_ne : w ≠ 0 := fun h0 ↦ hv₁ (funext fun i ↦ congrFun h0 (Sum.inl i))
  let Pℂ : Matrix (Fin d) (Fin d) ℂ := P.map φ
  let Pinvℂ : Matrix (Fin d) (Fin d) ℂ := P⁻¹.map φ
  have hPPinvℂ : Pℂ * Pinvℂ = 1 := by
    simpa [Pℂ, Pinvℂ, ← RingHom.mapMatrix_apply, ← map_mul] using congrArg φ.mapMatrix hPPinv
  have hPinvPℂ : Pinvℂ * Pℂ = 1 := by
    simpa [Pℂ, Pinvℂ, ← RingHom.mapMatrix_apply, ← map_mul] using congrArg φ.mapMatrix hPinvP
  let v' : Fin d → ℂ := Pinvℂ *ᵥ (w ∘ e.symm)
  have hv'_ne : v' ≠ 0 := fun hv'0 ↦ by
    have hPv : Pℂ *ᵥ v' = 0 := by rw [hv'0, mulVec_zero]
    have hwe : w ∘ e.symm = 0 := by simpa [v', mulVec_mulVec, hPPinvℂ] using hPv
    exact hw_ne (funext fun s ↦ by simpa using congrFun hwe (e s))
  -- Step 2: Verify `v'` is an eigenvector of `A'` lying in `ker C'` and apply PBH
  have hMhat_w : (Mhat.map φ) *ᵥ w = μ • w := by
    change (M₁.map φ) *ᵥ v₁ = μ • v₁ at hM₁v
    dsimp [Mhat]; rw [map_fromBlocks_zero_botLeft]
    ext (i | j)
    · simpa [w, fromBlocks_mulVec] using congrFun hM₁v i
    · simp [w, fromBlocks_mulVec]
  have hA'_eig : (A'.map φ) *ᵥ v' = μ • v' := by
    have hA_map : ((P * A' * P⁻¹).map φ).submatrix e e = Mhat.map φ := by
      rw [submatrix_map]; exact congrArg (·.map φ) hA_blk
    have hPA : (P * A' * P⁻¹).map φ = Pℂ * (A'.map φ) * Pinvℂ := by
      simp [Pℂ, Pinvℂ, ← RingHom.mapMatrix_apply]
    have hsub := mulVec_submatrix_equiv (Pℂ * (A'.map φ) * Pinvℂ) e e w
    rw [← hPA, hA_map, hMhat_w] at hsub
    have hPAP : (Pℂ * (A'.map φ) * Pinvℂ) *ᵥ (w ∘ e.symm) = μ • (w ∘ e.symm) :=
      funext fun i ↦ by simpa [Pℂ, Pinvℂ, Pi.smul_apply] using (congrFun hsub (e.symm i)).symm
    have hmulPinv := congrArg Pinvℂ.mulVec hPAP
    rw [mulVec_smul] at hmulPinv
    simpa [v', mulVec_mulVec, ← Matrix.mul_assoc, hPinvPℂ] using hmulPinv
  have hGhat_w : (Ghat.map φ) *ᵥ w = 0 := by
    have hG_eq : Ghat.map φ = fromCols 0 (G₁.map φ) := by ext a (i | j) <;> simp [Ghat]
    rw [hG_eq, fromCols_mulVec]; simp [w]
  have hC'_zero : (C'.map φ) *ᵥ v' = 0 := by
    have hC_map : ((C' * P⁻¹).map φ).submatrix id e = Ghat.map φ := by
      rw [submatrix_map]; exact congrArg (·.map φ) hC_blk
    have hCP : (C' * P⁻¹).map φ = (C'.map φ) * Pinvℂ := by ext a j; simp [Pinvℂ, Matrix.mul_apply]
    have hsub := mulVec_submatrix_id_equiv ((C'.map φ) * Pinvℂ) e w
    rw [← hCP, hC_map, hGhat_w, hCP] at hsub
    simpa [v', mulVec_mulVec] using hsub.symm
  exact hpbh μ v' hμ_ge hv'_ne hA'_eig hC'_zero

private lemma isDetectable_fin_of_pbh {d q : ℕ} {A' : Matrix (Fin d) (Fin d) ℝ}
    {C' : Matrix (Fin q) (Fin d) ℝ}
    (hpbh : ∀ (μ : ℂ) (w : Fin d → ℂ),
      1 ≤ ‖μ‖ → w ≠ 0 →
        (A'.map (algebraMap ℝ ℂ)) *ᵥ w = μ • w →
        (C'.map (algebraMap ℝ ℂ)) *ᵥ w ≠ 0) :
    IsDetectable A' C' := by
  let r := observabilityRank A' C'
  have hr : r ≤ d := by simpa [r] using observabilityRank_le A' C'
  let e : Fin (d - r) ⊕ Fin r ≃ Fin d := kalmanBlockEquiv hr
  obtain ⟨P, M₁, M₂, M₃, G₁, hPdet, hA_blk, hC_blk⟩ :=
    exists_kalman_observable_decomposition A' C'
  have hPPinv : P * P⁻¹ = 1 := mul_nonsing_inv P hPdet
  -- Step 1: Stabilize the observable quotient block `(M₃, G₁)` and check `M₁` is Schur stable
  have hM₃_obs : IsObservable M₃ G₁ :=
    isObservable_kalman_quotient_of_decomposition hPdet hA_blk hC_blk
  obtain ⟨L₃, hL₃⟩ := isDetectable_iff.mp hM₃_obs.isDetectable
  have hM₁_stab : M₁.IsSchurStable :=
    isSchurStable_kalman_unobservable_of_pbh hpbh hPdet hA_blk hC_blk
  -- Step 2: Lift the block observer gain `[0; L₃]` back to `(A', C')`
  let Lhat : Matrix (Fin (d - r) ⊕ Fin r) (Fin q) ℝ := fromRows 0 L₃
  let L' : Matrix (Fin d) (Fin q) ℝ := P⁻¹ * Lhat.submatrix e.symm id
  refine isDetectable_iff.mpr ⟨L', ?_⟩
  rw [← isSchurStable_conj_iff hPdet, ← isSchurStable_submatrix_equiv_iff e]
  have hPL : P * L' = Lhat.submatrix e.symm id := by
    dsimp [L']
    rw [← Matrix.mul_assoc, hPPinv, Matrix.one_mul]
  have hLC_blk : ((Lhat.submatrix e.symm id) * (C' * P⁻¹)).submatrix e e =
      fromBlocks 0 0 0 (L₃ * G₁) := by
    have hprod : ((Lhat.submatrix e.symm id) * (C' * P⁻¹)).submatrix e e =
        Lhat * (C' * P⁻¹).submatrix id e := by
      ext s t
      simp [Matrix.mul_apply, submatrix_apply]
    rw [hprod, hC_blk]
    dsimp [Lhat]
    rw [fromRows_mul_fromCols]
    simp
  have htot : (P * (A' - L' * C') * P⁻¹).submatrix e e =
      fromBlocks M₁ M₂ 0 (M₃ - L₃ * G₁) := by
    have hexp : P * (A' - L' * C') * P⁻¹ =
        P * A' * P⁻¹ - (P * L') * (C' * P⁻¹) := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
    rw [hexp, hPL]
    change (P * A' * P⁻¹).submatrix e e -
        ((Lhat.submatrix e.symm id) * (C' * P⁻¹)).submatrix e e =
      fromBlocks M₁ M₂ 0 (M₃ - L₃ * G₁)
    rw [hA_blk, hLC_blk]
    ext (i | j) (i' | j') <;> simp
  rw [htot]
  exact isSchurStable_fromBlocks_zero_botLeft_iff.mpr ⟨hM₁_stab, hL₃⟩

/-- **Popov–Belevitch–Hautus (PBH) eigenvector criterion for discrete-time detectability over
`ℝ`**: `(A, C)` is detectable if and only if no nonzero complex right eigenvector of
`A.map (algebraMap ℝ ℂ)` with eigenvalue modulus `1 ≤ ‖μ‖` lies in the kernel of
`C.map (algebraMap ℝ ℂ)`. -/
theorem isDetectable_iff_pbh_eigenvector {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} :
    IsDetectable A C ↔
      ∀ (μ : ℂ) (v : n → ℂ),
        1 ≤ ‖μ‖ → v ≠ 0 →
          (A.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v →
          (C.map (algebraMap ℝ ℂ)) *ᵥ v ≠ 0 := by
  let φ : ℝ →+* ℂ := algebraMap ℝ ℂ
  refine ⟨fun hdet μ v hμ hv hAv hCv ↦ ?_, fun hpbh ↦ ?_⟩
  · obtain ⟨L, hL⟩ := isDetectable_iff.mp hdet
    have hALCv : ((A - L * C).map φ) *ᵥ v = μ • v := by
      have hmap : (A - L * C).map φ = A.map φ - (L.map φ) * (C.map φ) := by
        ext i j
        simp [Matrix.mul_apply]
      rw [hmap, sub_mulVec, ← mulVec_mulVec, hCv, mulVec_zero, sub_zero]
      exact hAv
    have hmem : μ ∈ spectrum ℂ ((A - L * C).map Complex.ofRealHom) :=
      mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, hALCv⟩
    have hlt : ‖μ‖ < 1 := isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hL μ hmem
    linarith
  · let d := Fintype.card n
    let q := Fintype.card p
    let en : Fin d ≃ n := (Fintype.equivFin n).symm
    let ep : Fin q ≃ p := (Fintype.equivFin p).symm
    let A' : Matrix (Fin d) (Fin d) ℝ := A.submatrix en en
    let C' : Matrix (Fin q) (Fin d) ℝ := C.submatrix ep en
    have hpbh' : ∀ (μ : ℂ) (w : Fin d → ℂ),
        1 ≤ ‖μ‖ → w ≠ 0 →
          (A'.map φ) *ᵥ w = μ • w →
          (C'.map φ) *ᵥ w ≠ 0 := by
      intro μ w hμ hw hA'w hC'w
      let v : n → ℂ := w ∘ en.symm
      have hv : v ≠ 0 := by
        intro hv0
        apply hw
        ext i
        simpa [v] using congrFun hv0 (en i)
      have hAv : (A.map φ) *ᵥ v = μ • v := by
        have hsub := mulVec_submatrix_equiv (A.map φ) en en w
        rw [submatrix_map] at hsub
        change (A'.map φ) *ᵥ w = _ at hsub
        rw [hA'w] at hsub
        ext x
        have hx := congrFun hsub (en.symm x)
        simpa [v] using hx.symm
      have hCv : (C.map φ) *ᵥ v = 0 := by
        have hsub := mulVec_submatrix_equiv (C.map φ) ep en w
        rw [submatrix_map] at hsub
        change (C'.map φ) *ᵥ w = _ at hsub
        rw [hC'w] at hsub
        ext y
        have hy := congrFun hsub (ep.symm y)
        simpa [v] using hy.symm
      exact hpbh μ v hμ hv hAv hCv
    obtain ⟨L', hL'⟩ := isDetectable_iff.mp (isDetectable_fin_of_pbh hpbh')
    let L : Matrix n p ℝ := L'.submatrix en.symm ep.symm
    refine isDetectable_iff.mpr ⟨L, (isSchurStable_submatrix_equiv_iff en).mp ?_⟩
    have hsub_eq : (A - L * C).submatrix en en = A' - L' * C' := by
      ext i j
      simp only [submatrix_apply, Matrix.sub_apply, Matrix.mul_apply, A', C', L]
      congr 1
      rw [← Equiv.sum_comp ep]
      simp
    rwa [hsub_eq]

/-- **Hautus observability pencil rank criterion for discrete-time detectability over `ℝ`**:
`(A, C)` is detectable if and only if `fromRows (A.map (algebraMap ℝ ℂ) - μ • 1) (C.map ...)` has
rank `Fintype.card n` for every `μ : ℂ` with `1 ≤ ‖μ‖`. -/
theorem isDetectable_iff_forall_rank_fromRows {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] {A : Matrix n n ℝ} {C : Matrix p n ℝ} :
    IsDetectable A C ↔
      ∀ μ : ℂ, 1 ≤ ‖μ‖ →
        (fromRows (A.map (algebraMap ℝ ℂ) - μ • 1) (C.map (algebraMap ℝ ℂ))).rank =
          Fintype.card n := by
  rw [isDetectable_iff_pbh_eigenvector]
  refine forall_congr' fun μ ↦ ?_
  rw [rank_fromRows_sub_smul_one_eq_card_iff]
  exact ⟨fun h hμ v hv hAv ↦ h v hμ hv hAv, fun h v hμ hv hAv ↦ h hμ v hv hAv⟩

/-- **Popov–Belevitch–Hautus (PBH) eigenvector criterion for discrete-time stabilizability over
`ℝ`**: `(A, B)` is stabilizable if and only if no nonzero complex left eigenvector of `A`
(`(Aᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v`) with `1 ≤ ‖μ‖` lies in the kernel of
`Bᵀ.map (algebraMap ℝ ℂ)`. -/
theorem isStabilizable_iff_pbh {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} :
    IsStabilizable A B ↔
      ∀ (μ : ℂ) (v : n → ℂ),
        1 ≤ ‖μ‖ → v ≠ 0 →
          (Aᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v →
          (Bᵀ.map (algebraMap ℝ ℂ)) *ᵥ v ≠ 0 := by
  rw [isStabilizable_iff_isDetectable_transpose, isDetectable_iff_pbh_eigenvector]

/-- **Hautus controllability pencil rank criterion for discrete-time stabilizability over `ℝ`**:
`(A, B)` is stabilizable if and only if
`fromCols (A.map (algebraMap ℝ ℂ) - μ • 1) (B.map (algebraMap ℝ ℂ))` has rank `Fintype.card n`
for every `μ : ℂ` with `1 ≤ ‖μ‖`. -/
theorem isStabilizable_iff_forall_rank_fromCols {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} :
    IsStabilizable A B ↔
      ∀ μ : ℂ, 1 ≤ ‖μ‖ →
        (fromCols (A.map (algebraMap ℝ ℂ) - μ • 1) (B.map (algebraMap ℝ ℂ))).rank =
          Fintype.card n := by
  rw [isStabilizable_iff_pbh]
  refine forall_congr' fun μ ↦ ?_
  rw [rank_fromCols_sub_smul_one_eq_card_iff]
  simp only [transpose_map]
  exact ⟨fun h hμ v hv hAv ↦ h v hμ hv hAv, fun h v hμ hv hAv ↦ h hμ v hv hAv⟩

end RealPBHStabilizability

/-! ### 4. Open-disk `α`-stabilizability and scaled Stein–Lyapunov inequalities -/

section DiskStabilizable

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- **Open-disk `α`-stabilizability**: a real pair `(A, B)` is `α`-disk stabilizable if there
exists a state-feedback matrix `K : Matrix m n ℝ` placing every complex eigenvalue of
`(A + B * K).map (algebraMap ℝ ℂ)` strictly inside the open disk `{μ ∈ ℂ | ‖μ‖ < α}`. -/
@[expose]
def IsDiskStabilizable (α : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) : Prop :=
  ∃ K : Matrix m n ℝ, ∀ μ ∈ spectrum ℂ ((A + B * K).map (algebraMap ℝ ℂ)), ‖μ‖ < α

/-- Definitional unfolding of `Matrix.IsDiskStabilizable`. -/
theorem isDiskStabilizable_def (α : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    IsDiskStabilizable α A B =
      ∃ K : Matrix m n ℝ, ∀ μ ∈ spectrum ℂ ((A + B * K).map (algebraMap ℝ ℂ)), ‖μ‖ < α :=
  rfl

/-- `(A, B)` is `α`-disk stabilizable iff `∀ μ ∈ spectrum ℂ ((A + B * K).map ...), ‖μ‖ < α` for
some `K : Matrix m n ℝ`. -/
@[simp, grind =]
theorem isDiskStabilizable_iff {α : ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ} :
    IsDiskStabilizable α A B ↔
      ∃ K : Matrix m n ℝ, ∀ μ ∈ spectrum ℂ ((A + B * K).map (algebraMap ℝ ℂ)), ‖μ‖ < α :=
  Iff.rfl

/-- Unit-disk specialization: `IsDiskStabilizable 1 A B` coincides with standard discrete-time
stabilizability `IsStabilizable A B`. -/
theorem isDiskStabilizable_one_iff_isStabilizable {A : Matrix n n ℝ} {B : Matrix n m ℝ} :
    IsDiskStabilizable 1 A B ↔ IsStabilizable A B := by
  rw [isDiskStabilizable_iff, isStabilizable_iff_exists_add_mul_isSchurStable]
  exact exists_congr fun K ↦ isSchurStable_iff_forall_mem_spectrum_norm_lt_one.symm

/-- Monotonicity of open-disk `α`-stabilizability in the disk radius `α`. -/
theorem IsDiskStabilizable.mono {α₁ α₂ : ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hα : α₁ ≤ α₂) (h : IsDiskStabilizable α₁ A B) :
    IsDiskStabilizable α₂ A B := by
  obtain ⟨K, hK⟩ := isDiskStabilizable_iff.mp h
  exact isDiskStabilizable_iff.mpr ⟨K, fun μ hμ ↦ (hK μ hμ).trans_le hα⟩

/-- On any nonempty state index type `n`, no pair `(A, B)` is `α`-disk stabilizable for `α ≤ 0`. -/
theorem not_isDiskStabilizable_of_nonpos [Nonempty n] {α : ℝ} {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} (hα : α ≤ 0) :
    ¬ IsDiskStabilizable α A B := by
  rintro ⟨K, hK⟩
  let Mℂ : Matrix n n ℂ := (A + B * K).map (algebraMap ℝ ℂ)
  have : Nontrivial (n → ℂ) := Function.nontrivial
  obtain ⟨μ, hμ_eig⟩ := Module.End.exists_eigenvalue Mℂ.mulVecLin
  have hμ_mem : μ ∈ spectrum ℂ Mℂ := by
    rwa [← spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum]
  have hlt : ‖μ‖ < α := hK μ hμ_mem
  linarith [norm_nonneg μ]

private lemma map_smul_algebraMap_complex {ι κ : Type*} (c : ℝ) (M : Matrix ι κ ℝ) :
    (c • M).map (algebraMap ℝ ℂ) = (c : ℂ) • M.map (algebraMap ℝ ℂ) := by
  ext i j
  simp

/-- **Rescaling equivalence for `0 < α`**: `(A, B)` is `α`-disk stabilizable if and only if the
rescaled pair `(α⁻¹ • A, α⁻¹ • B)` is Schur stabilizable. -/
theorem isDiskStabilizable_iff_isStabilizable_inv_smul {α : ℝ} {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} (hα : 0 < α) :
    IsDiskStabilizable α A B ↔ IsStabilizable (α⁻¹ • A) (α⁻¹ • B) := by
  rw [isDiskStabilizable_iff, isStabilizable_iff_exists_add_mul_isSchurStable]
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  refine exists_congr fun K ↦ ?_
  have hcl : α⁻¹ • A + (α⁻¹ • B) * K = α⁻¹ • (A + B * K) := by
    rw [Matrix.smul_mul, smul_add]
  rw [hcl, isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  let Mℂ : Matrix n n ℂ := (A + B * K).map (algebraMap ℝ ℂ)
  change (∀ μ ∈ spectrum ℂ Mℂ, ‖μ‖ < α) ↔
    ∀ ν ∈ spectrum ℂ ((α⁻¹ • (A + B * K)).map (algebraMap ℝ ℂ)), ‖ν‖ < 1
  rw [map_smul_algebraMap_complex]
  refine ⟨fun h ν hν ↦ ?_, fun h μ hμ ↦ ?_⟩
  · obtain ⟨v, hv, hνv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hν
    rw [smul_mulVec] at hνv
    have hMv : Mℂ *ᵥ v = ((α : ℂ) * ν) • v := by
      have hmul := congrArg ((α : ℂ) • ·) hνv
      simp only [smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hα_ne, one_smul] at hmul
      exact hmul
    have hmem : (α : ℂ) * ν ∈ spectrum ℂ Mℂ :=
      mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, hMv⟩
    have hlt := h ((α : ℂ) * ν) hmem
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le] at hlt
    nlinarith
  · obtain ⟨v, hv, hμv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    have hinv_v : (((α⁻¹ : ℝ) : ℂ) • Mℂ) *ᵥ v = (((α⁻¹ : ℝ) : ℂ) * μ) • v := by
      rw [smul_mulVec, hμv, smul_smul]
    have hmem : ((α⁻¹ : ℝ) : ℂ) * μ ∈ spectrum ℂ (((α⁻¹ : ℝ) : ℂ) • Mℂ) :=
      mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, hinv_v⟩
    have hlt := h (((α⁻¹ : ℝ) : ℂ) * μ) hmem
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hα.le)] at hlt
    simpa using (inv_mul_lt_iff₀ hα).mp hlt

/-- **Popov–Belevitch–Hautus left-eigenvector criterion for `α`-disk stabilizability** (`0 < α`):
`(A, B)` is `α`-disk stabilizable if and only if no nonzero complex left eigenvector of `A` with
`α ≤ ‖μ‖` lies in the kernel of `Bᵀ.map (algebraMap ℝ ℂ)`. -/
theorem isDiskStabilizable_iff_pbh {α : ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hα : 0 < α) :
    IsDiskStabilizable α A B ↔
      ∀ (μ : ℂ) (v : n → ℂ),
        α ≤ ‖μ‖ → v ≠ 0 →
          (Aᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v →
          (Bᵀ.map (algebraMap ℝ ℂ)) *ᵥ v ≠ 0 := by
  rw [isDiskStabilizable_iff_isStabilizable_inv_smul hα, isStabilizable_iff_pbh]
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hα_inv_ne : ((α⁻¹ : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_inv]
    exact inv_ne_zero hα_ne
  refine ⟨fun h μ v hμ hv hAv ↦ ?_, fun h ν v hν hv hAv ↦ ?_⟩
  · have hν : 1 ≤ ‖((α⁻¹ : ℝ) : ℂ) * μ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hα.le)]
      exact (le_inv_mul_iff₀ hα).mpr (by simpa using hμ)
    have hAv' : (((α⁻¹ • A)ᵀ).map (algebraMap ℝ ℂ)) *ᵥ v = (((α⁻¹ : ℝ) : ℂ) * μ) • v := by
      rw [transpose_smul, map_smul_algebraMap_complex, smul_mulVec, hAv, smul_smul]
    have hBv' := h (((α⁻¹ : ℝ) : ℂ) * μ) v hν hv hAv'
    rw [transpose_smul, map_smul_algebraMap_complex, smul_mulVec] at hBv'
    exact fun h0 ↦ hBv' (by rw [h0, smul_zero])
  · have hμ : α ≤ ‖(α : ℂ) * ν‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le]
      nlinarith
    have hAv' : (Aᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = ((α : ℂ) * ν) • v := by
      rw [transpose_smul, map_smul_algebraMap_complex, smul_mulVec] at hAv
      have hmul := congrArg ((α : ℂ) • ·) hAv
      simp only [smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hα_ne, one_smul] at hmul
      exact hmul
    have hBv := h ((α : ℂ) * ν) v hμ hv hAv'
    rw [transpose_smul, map_smul_algebraMap_complex, smul_mulVec]
    exact smul_ne_zero hα_inv_ne hBv

/-- **Hautus controllability pencil rank criterion for `α`-disk stabilizability** (`0 < α`):
`(A, B)` is `α`-disk stabilizable if and only if
`fromCols (A.map (algebraMap ℝ ℂ) - μ • 1) (B.map (algebraMap ℝ ℂ))` has rank `Fintype.card n`
for every `μ : ℂ` with `α ≤ ‖μ‖`. -/
theorem isDiskStabilizable_iff_forall_rank_fromCols {α : ℝ} {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} (hα : 0 < α) :
    IsDiskStabilizable α A B ↔
      ∀ μ : ℂ, α ≤ ‖μ‖ →
        (fromCols (A.map (algebraMap ℝ ℂ) - μ • 1) (B.map (algebraMap ℝ ℂ))).rank =
          Fintype.card n := by
  rw [isDiskStabilizable_iff_pbh hα]
  refine forall_congr' fun μ ↦ ?_
  rw [rank_fromCols_sub_smul_one_eq_card_iff]
  simp only [transpose_map]
  exact ⟨fun h hμ v hv hAv ↦ h v hμ hv hAv, fun h v hμ hv hAv ↦ h hμ v hv hAv⟩

/-- **Scaled discrete Stein–Lyapunov characterization of `α`-disk stabilizability** (`0 < α`):
`(A, B)` is `α`-disk stabilizable if and only if there exist `P : Matrix n n ℝ` and
`K : Matrix m n ℝ` such that `P.PosDef` and `((α ^ 2) • P - (A + B * K)ᵀ * P * (A + B * K)).PosDef`.
-/
theorem isDiskStabilizable_iff_exists_posDef_lyapunov {α : ℝ} {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} (hα : 0 < α) :
    IsDiskStabilizable α A B ↔
      ∃ (P : Matrix n n ℝ) (K : Matrix m n ℝ),
        P.PosDef ∧ ((α ^ 2) • P - (A + B * K)ᵀ * P * (A + B * K)).PosDef := by
  rw [isDiskStabilizable_iff_isStabilizable_inv_smul hα,
    isStabilizable_iff_exists_add_mul_isSchurStable]
  have hsq_pos : 0 < α ^ 2 := sq_pos_of_pos hα
  have hinv_sq_pos : 0 < (α ^ 2)⁻¹ := inv_pos.mpr hsq_pos
  have hstein_scale : ∀ (P : Matrix n n ℝ) (K : Matrix m n ℝ),
      steinLinearMap (α⁻¹ • A + (α⁻¹ • B) * K) P =
        (α ^ 2)⁻¹ • ((α ^ 2) • P - (A + B * K)ᵀ * P * (A + B * K)) := by
    intro P K
    have hcl : α⁻¹ • A + (α⁻¹ • B) * K = α⁻¹ • (A + B * K) := by
      rw [Matrix.smul_mul, smul_add]
    rw [hcl, steinLinearMap_apply, transpose_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hα.ne']
  refine ⟨fun ⟨K, hK⟩ ↦ ?_, fun ⟨P, K, hP, hQ⟩ ↦ ⟨K, ?_⟩⟩
  · obtain ⟨P, Q, hP, hQ, hPQ⟩ := isSchurStable_iff_exists_posDef_steinLinearMap.mp hK
    refine ⟨P, K, hP, ?_⟩
    have hscaled : ((α ^ 2) • Q).PosDef := hQ.smul hsq_pos
    have heq : (α ^ 2) • Q = (α ^ 2) • P - (A + B * K)ᵀ * P * (A + B * K) := by
      rw [← hPQ, hstein_scale P K, smul_smul, mul_inv_cancel₀ hsq_pos.ne', one_smul]
    rwa [heq] at hscaled
  · refine isSchurStable_iff_exists_posDef_steinLinearMap.mpr
      ⟨P, steinLinearMap (α⁻¹ • A + (α⁻¹ • B) * K) P, hP, ?_, rfl⟩
    rw [hstein_scale P K]
    exact hQ.smul hinv_sq_pos

/-- **Three-way `List.TFAE` for open-disk `α`-stabilizability** (`0 < α`): equivalence of
1. `IsDiskStabilizable α A B`,
2. the complex Hautus rank condition `∀ μ : ℂ, α ≤ ‖μ‖ → (fromCols ...).rank = Fintype.card n`,
3. the scaled positive-definite Stein–Lyapunov inequality
   `∃ P K, P.PosDef ∧ ((α ^ 2) • P - (A + B * K)ᵀ * P * (A + B * K)).PosDef`. -/
theorem isDiskStabilizable_tfae {α : ℝ} (hα : 0 < α) (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    List.TFAE [
      IsDiskStabilizable α A B,
      ∀ μ : ℂ, α ≤ ‖μ‖ →
        (fromCols (A.map (algebraMap ℝ ℂ) - μ • 1) (B.map (algebraMap ℝ ℂ))).rank =
          Fintype.card n,
      ∃ (P : Matrix n n ℝ) (K : Matrix m n ℝ),
        P.PosDef ∧ ((α ^ 2) • P - (A + B * K)ᵀ * P * (A + B * K)).PosDef] := by
  tfae_have 1 ↔ 2 := isDiskStabilizable_iff_forall_rank_fromCols hα
  tfae_have 1 ↔ 3 := isDiskStabilizable_iff_exists_posDef_lyapunov hα
  tfae_finish

private lemma isControllable_real_pbh {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hctrl : IsControllable A B) (μ : ℂ) (v : n → ℂ) (hv : v ≠ 0)
    (hAv : (Aᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v)
    (hBv : (Bᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = 0) : False := by
  let φ : ℝ →+* ℂ := algebraMap ℝ ℂ
  have hpow : ∀ k : ℕ, (Aᵀ.map φ) ^ k *ᵥ v = (μ ^ k) • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hAv, smul_smul, mul_comm, pow_succ']
  have hterm : ∀ (k : ℕ) (u : m → ℝ), v ⬝ᵥ (φ ∘ ((A ^ k * B) *ᵥ u)) = 0 := by
    intro k u
    have hmap : φ ∘ ((A ^ k * B) *ᵥ u) = ((A ^ k * B).map φ) *ᵥ (φ ∘ u) := by
      ext i
      simp [mulVec, dotProduct, map_sum, map_mul]
    rw [hmap, dotProduct_mulVec, ← mulVec_transpose]
    have htr : ((A ^ k * B).map φ)ᵀ = (Bᵀ.map φ) * (Aᵀ.map φ) ^ k := by
      rw [← transpose_map, transpose_mul, transpose_pow, Matrix.map_mul, Matrix.map_pow]
    rw [htr, ← mulVec_mulVec, hpow k, mulVec_smul, hBv, smul_zero, zero_dotProduct]
  have horth : ∀ x : n → ℝ, v ⬝ᵥ (φ ∘ x) = 0 := by
    intro x
    obtain ⟨N, u, hx⟩ := isControllable_iff_forall_exists_control_zero.mp hctrl x
    rw [controlTrajectory_eq_pow_add_sum, mulVec_zero, zero_add] at hx
    rw [← hx]
    have hsum : φ ∘ (∑ k ∈ Finset.range N, (A ^ (N - 1 - k) * B) *ᵥ u k) =
        ∑ k ∈ Finset.range N, φ ∘ ((A ^ (N - 1 - k) * B) *ᵥ u k) := by
      ext i
      simp [Finset.sum_apply, map_sum]
    rw [hsum, dotProduct_sum]
    exact Finset.sum_eq_zero fun k _ ↦ hterm (N - 1 - k) (u k)
  apply hv
  ext i
  have hi := horth (Pi.single i (1 : ℝ))
  have hsingle : φ ∘ (Pi.single i (1 : ℝ) : n → ℝ) = Pi.single i (1 : ℂ) := by
    ext j
    by_cases hji : j = i <;> simp [hji]
  rw [hsingle, dotProduct_single, mul_one] at hi
  exact hi

/-- Every controllable real pair `(A, B)` is `α`-disk stabilizable for every positive radius
`0 < α`. -/
theorem IsControllable.isDiskStabilizable {α : ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hα : 0 < α) (hctrl : IsControllable A B) :
    IsDiskStabilizable α A B :=
  (isDiskStabilizable_iff_pbh hα).mpr fun μ v _ hv hAv ↦
    isControllable_real_pbh hctrl μ v hv hAv

end DiskStabilizable

/-! ### 5. Explicit `Fin 2` separation witnesses -/

section FinTwoSeparationWitnesses

private lemma diag_two_half_isDiskStabilizable_one_and_uncontrollable_mode :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1 / 2]
    let B : Matrix (Fin 2) (Fin 1) ℝ := of fun i _ ↦ if i = 0 then 1 else 0
    IsDiskStabilizable 1 A B ∧
      ¬ IsControllable A B ∧
      ¬ IsDiskStabilizable (1 / 2) A B := by
  intro A B
  let φ : ℝ →+* ℂ := algebraMap ℝ ℂ
  have h1 : IsDiskStabilizable 1 A B := by
    refine (isDiskStabilizable_iff_pbh zero_lt_one).mpr fun μ v hμ hv hAv hBv ↦ ?_
    have hv0 : v 0 = 0 := by
      have h0 := congrFun hBv 0
      simpa [B, mulVec, dotProduct, Fin.sum_univ_two, Function.swap] using h0
    have hv1 : v 1 ≠ 0 := by
      intro hv1_0
      apply hv
      ext i
      fin_cases i
      · exact hv0
      · exact hv1_0
    have hμ_eq : (1 / 2 : ℂ) * v 1 = μ * v 1 := by
      have h1_eq := congrFun hAv 1
      simpa [A, hv0, mulVec, dotProduct, Fin.sum_univ_two] using h1_eq
    have hμ_val : μ = 1 / 2 := mul_right_cancel₀ hv1 hμ_eq.symm
    rw [hμ_val] at hμ
    have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    linarith
  let e₁ : Fin 2 → ℂ := Pi.single 1 1
  have he₁_ne : e₁ ≠ 0 := by
    intro h0
    have h := congrFun h0 1
    simp [e₁] at h
  have hAe₁ : (Aᵀ.map φ) *ᵥ e₁ = (1 / 2 : ℂ) • e₁ := by
    ext i
    fin_cases i <;> simp [A, φ, e₁, mulVec, dotProduct, Fin.sum_univ_two]
  have hBe₁ : (Bᵀ.map φ) *ᵥ e₁ = 0 := by
    ext j
    fin_cases j
    simp [B, φ, e₁, mulVec, dotProduct, Function.swap]
  have hnctrl : ¬ IsControllable A B := fun hctrl ↦
    isControllable_real_pbh hctrl (1 / 2) e₁ he₁_ne hAe₁ hBe₁
  have hnhalf : ¬ IsDiskStabilizable (1 / 2) A B := fun hhalf ↦ by
    have hge : (1 / 2 : ℝ) ≤ ‖(1 / 2 : ℂ)‖ := by norm_num
    exact (isDiskStabilizable_iff_pbh (by norm_num : (0 : ℝ) < 1 / 2)).mp hhalf
      (1 / 2) e₁ hge he₁_ne hAe₁ hBe₁
  exact ⟨h1, hnctrl, hnhalf⟩

/-- **Explicit `Fin 2` separation between `1`-disk stabilizability and controllability**: there
exists a single-input real pair `(A, B)` on `Fin 2` that is `1`-disk stabilizable (hence
stabilizable) yet not Kalman controllable. -/
theorem exists_isDiskStabilizable_not_isControllable_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ),
      IsDiskStabilizable 1 A B ∧ ¬ IsControllable A B := by
  obtain ⟨h1, hnctrl, -⟩ := diag_two_half_isDiskStabilizable_one_and_uncontrollable_mode
  exact ⟨_, _, h1, hnctrl⟩

/-- **Explicit `Fin 2` separation between disk radii `1` and `1 / 2`**: there exists a single-input
real pair `(A, B)` on `Fin 2` that is `1`-disk stabilizable yet not `(1 / 2)`-disk stabilizable. -/
theorem exists_isDiskStabilizable_one_not_half_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ),
      IsDiskStabilizable 1 A B ∧ ¬ IsDiskStabilizable (1 / 2) A B := by
  obtain ⟨h1, -, hnhalf⟩ := diag_two_half_isDiskStabilizable_one_and_uncontrollable_mode
  exact ⟨_, _, h1, hnhalf⟩

end FinTwoSeparationWitnesses

end Matrix
