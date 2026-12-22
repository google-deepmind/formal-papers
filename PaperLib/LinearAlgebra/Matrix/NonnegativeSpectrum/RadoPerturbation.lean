/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Rado's Characteristic Polynomial Theorem and Brauer's Rank-One Perturbation Theorem

This module develops Rado's characteristic-polynomial invariance theorem for invariant-subspace
perturbations and Brauer's rank-one spectral-shift theorem over arbitrary fields, algebraically
closed fields, and complexifications of real matrices:

1. **Rado's characteristic polynomial theorem** over any field `K`: given `M : Matrix ι ι K`,
   `X : Matrix ι κ K` with injective `X.mulVecLin` (equivalently `X.rank = Fintype.card κ`, or
   `X.rank = r` on `Fin n × Fin r`), `Ω : Matrix κ κ K` with `M * X = X * Ω`, and
   `C : Matrix κ ι K`, restricting `M.mulVecLin` and `(M + X * C).mulVecLin` to the invariant
   subspace `W := LinearMap.range X.mulVecLin` and quotienting by `W` via
   `LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ` yields a common cofactor
   `Q : Polynomial K` with `M.charpoly = Ω.charpoly * Q` and
   `(M + X * C).charpoly = (Ω + C * X).charpoly * Q` (`Matrix.rado_charpoly_exists`), whence
   `(M + X * C).charpoly * Ω.charpoly = M.charpoly * (Ω + C * X).charpoly`
   (`Matrix.rado_charpoly_mul_eq`). This is specialized to `X.rank = r` on `Fin n × Fin r`, to
   diagonal `Ω = Matrix.diagonal d` (`M *ᵥ (fun i ↦ X i k) = d k • (fun i ↦ X i k)`), to
   root-multiset identities over `[Field K]` and `[IsAlgClosed K]`, and to real matrices lifted
   to `ℂ` via `Complex.ofReal`.
2. **Brauer's rank-one perturbation theorem** over any field `K`: specializing Rado's theorem to
   a single nonzero eigenvector `v ≠ 0` with `M *ᵥ v = μ • v` (taking `X = replicateCol (Fin 1) v`,
   `Ω = diagonal (fun _ ↦ μ)`, `C = replicateRow (Fin 1) q`) gives a common cofactor `Q` with
   `M.charpoly = (X - C μ) * Q` and `(M + vecMulVec v q).charpoly = (X - C (μ + v ⬝ᵥ q)) * Q`
   (`Matrix.brauer_charpoly_exists`), the product identity `Matrix.brauer_charpoly_mul_eq`,
   root-multiset replacement lemmas over fields and `[IsAlgClosed K]`, and the real-to-complex
   version (`Matrix.brauer_charpoly_roots_map_ofReal_eq_cons`).
3. **Concrete `Fin 3` non-vacuity and sharpness witnesses**: non-diagonal `3 × 3` witnesses over
   `ℝ`/`ℂ` (including nonreal companion eigenvalues `1 ± i`) verifying the perturbed eigenvalues,
   together with characteristic-free `Fin 3` counterexamples showing necessity of `M * X = X * Ω`,
   `M *ᵥ v = μ • v`, and `v ≠ 0`.

## Main declarations

* `Matrix.mul_eq_mul_diagonal_iff`
* `Matrix.rado_charpoly_exists`, `Matrix.rado_charpoly_mul_eq`,
  `Matrix.rado_charpoly_exists_of_rank_eq_card`, `Matrix.rado_charpoly_mul_eq_of_rank_eq_card`,
  `Matrix.rado_charpoly_exists_of_rank_eq`, `Matrix.rado_charpoly_mul_eq_of_rank_eq`,
  `Matrix.rado_charpoly_exists_diagonal`, `Matrix.rado_charpoly_mul_eq_diagonal`
* `Matrix.rado_charpoly_roots_add_eq`, `Matrix.rado_charpoly_roots_le`,
  `Matrix.rado_exists_charpoly_roots_eq_add`, `Matrix.rado_charpoly_roots_eq_add_of_eq_add`,
  `Matrix.rado_charpoly_roots_eq_sub_add`, `Matrix.rado_exists_charpoly_roots_of_isAlgClosed`,
  `Matrix.rado_charpoly_roots_diagonal_eq_add`,
  `Matrix.rado_exists_charpoly_roots_diagonal_of_isAlgClosed`
* `Matrix.rado_charpoly_exists_map_ofReal`, `Matrix.rado_charpoly_roots_map_ofReal_add_eq`,
  `Matrix.rado_exists_charpoly_roots_map_ofReal`,
  `Matrix.rado_charpoly_roots_map_ofReal_of_eq_add`,
  `Matrix.rado_exists_charpoly_roots_map_ofReal_of_rank_eq`,
  `Matrix.rado_charpoly_roots_map_ofReal_diagonal`
* `Matrix.brauer_charpoly_exists`, `Matrix.brauer_charpoly_mul_eq`,
  `Matrix.brauer_exists_charpoly_roots_cons`,
  `Matrix.brauer_exists_charpoly_roots_cons_of_isAlgClosed`,
  `Matrix.brauer_charpoly_roots_eq_cons`, `Matrix.brauer_charpoly_roots_eq_cons_erase`,
  `Matrix.brauer_charpoly_roots_map_ofReal_eq_cons`,
  `Matrix.brauer_exists_charpoly_roots_map_ofReal_cons`
* `Matrix.rado_fin_three_witness`, `Matrix.brauer_fin_three_complex_witness`,
  `Matrix.rado_sharpness_mul_eq_counterexample`,
  `Matrix.brauer_sharpness_eigenvector_counterexample`,
  `Matrix.brauer_sharpness_ne_zero_counterexample`

## References

* Ana I. Julio, Oscar Rojo, Ricardo L. Soto, *Centrosymmetric nonnegative realization of
  spectra*, arXiv:1902.09354 (2019) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. Diagonal Intertwining Equivalence and Invariant-Subspace Helpers -/

section DiagonalIntertwining

variable {ι κ R : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [CommSemiring R]

/-- Left multiplication by `M` intertwines `X` with `Matrix.diagonal d` if and only if each
column `k ↦ fun i ↦ X i k` of `X` satisfies `M *ᵥ (fun i ↦ X i k) = d k • (fun i ↦ X i k)`. -/
theorem mul_eq_mul_diagonal_iff (M : Matrix ι ι R) (X : Matrix ι κ R) (d : κ → R) :
    M * X = X * diagonal d ↔ ∀ k : κ, M *ᵥ (fun i ↦ X i k) = d k • (fun i ↦ X i k) := by
  refine ⟨fun h k ↦ funext fun i ↦ ?_, fun h ↦ ext fun i k ↦ ?_⟩
  · have hik := congrFun (congrFun h i) k
    rw [Matrix.mul_apply, mul_diagonal] at hik
    simpa [mulVec, dotProduct, mul_comm] using hik
  · have hi := congrFun (h k) i
    rw [Matrix.mul_apply, mul_diagonal]
    simpa [mulVec, dotProduct, mul_comm] using hi

end DiagonalIntertwining

section Helpers

private lemma range_mulVecLin_le_comap {ι κ K : Type*} [Fintype ι] [Fintype κ] [Field K]
    {A : Matrix ι ι K} {X : Matrix ι κ K} {B : Matrix κ κ K} (hAB : A * X = X * B) :
    LinearMap.range X.mulVecLin ≤ (LinearMap.range X.mulVecLin).comap A.mulVecLin := by
  rintro _ ⟨u, rfl⟩
  refine ⟨B *ᵥ u, ?_⟩
  simp [mulVec_mulVec, hAB]

private lemma charpoly_restrict_range_mulVecLin {ι κ K : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] [Field K] {A : Matrix ι ι K} {X : Matrix ι κ K}
    {B : Matrix κ κ K} (hX : Function.Injective X.mulVecLin) (hAB : A * X = X * B)
    (hA : LinearMap.range X.mulVecLin ≤ (LinearMap.range X.mulVecLin).comap A.mulVecLin :=
      range_mulVecLin_le_comap hAB) :
    (A.mulVecLin.restrict hA).charpoly = B.charpoly := by
  classical
  let W : Submodule K (ι → K) := LinearMap.range X.mulVecLin
  let eW : (κ → K) ≃ₗ[K] W := LinearEquiv.ofInjective X.mulVecLin hX
  have hconj : eW.conj B.mulVecLin = A.mulVecLin.restrict hA := by
    refine LinearMap.ext fun w ↦ Subtype.ext ?_
    obtain ⟨u, rfl⟩ := eW.surjective w
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      eW.symm_apply_apply]
    change X *ᵥ (B *ᵥ u) = A *ᵥ (X *ᵥ u)
    rw [mulVec_mulVec, ← hAB, ← mulVec_mulVec]
  rw [← charpoly_mulVecLin B, ← LinearEquiv.charpoly_conj eW B.mulVecLin, hconj]

private lemma mulVecLin_injective_map {ι κ K L : Type*} [Finite ι] [Fintype κ] [Field K]
    [Field L] {X : Matrix ι κ K} (hX : Function.Injective X.mulVecLin) (φ : K →+* L) :
    Function.Injective (X.map φ).mulVecLin := by
  classical
  have := Fintype.ofFinite ι
  change Function.Injective X.mulVec at hX
  change Function.Injective (X.map φ).mulVec
  rw [← rank_eq_card_iff_mulVec_injective] at hX ⊢
  rwa [rank_map]

private lemma map_ofReal_add_mul {ι κ : Type*} [Fintype κ]
    (M : Matrix ι ι ℝ) (X : Matrix ι κ ℝ) (C : Matrix κ ι ℝ) :
    (M + X * C).map Complex.ofReal =
      M.map Complex.ofReal + X.map Complex.ofReal * C.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_ofReal_mul {ι κ ρ : Type*} [Fintype κ]
    (A : Matrix ι κ ℝ) (B : Matrix κ ρ ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

private lemma charpoly_map_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    (M.map Complex.ofReal).charpoly = M.charpoly.map Complex.ofRealHom :=
  charpoly_map M Complex.ofRealHom

private lemma charpoly_diagonal_roots {κ K : Type*} [Fintype κ] [DecidableEq κ] [Field K]
    (d : κ → K) :
    (diagonal d).charpoly.roots = Finset.univ.val.map d := by
  rw [charpoly_diagonal]
  have hprod : (∏ k : κ, (Polynomial.X - Polynomial.C (d k))) =
      ((Finset.univ.val.map d).map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]

end Helpers

/-! ### 2. Rado's Characteristic Polynomial Theorem -/

section RadoField

variable {ι κ K : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Field K]

/-- **Rado's characteristic polynomial theorem** over an arbitrary field `K`: if `X.mulVecLin` is
injective and `M * X = X * Ω`, then restricting and quotienting on the `M`- and
`(M + X * C)`-invariant subspace `W := LinearMap.range X.mulVecLin` produces a common polynomial
factor `Q` such that `M.charpoly = Ω.charpoly * Q` and
`(M + X * C).charpoly = (Ω + C * X).charpoly * Q`. -/
theorem rado_charpoly_exists (M : Matrix ι ι K) (X : Matrix ι κ K) (Ω : Matrix κ κ K)
    (C : Matrix κ ι K) (hX : Function.Injective X.mulVecLin) (hMX : M * X = X * Ω) :
    ∃ Q : Polynomial K,
      M.charpoly = Ω.charpoly * Q ∧ (M + X * C).charpoly = (Ω + C * X).charpoly * Q := by
  let W : Submodule K (ι → K) := LinearMap.range X.mulVecLin
  let f : Module.End K (ι → K) := M.mulVecLin
  let g : Module.End K (ι → K) := (M + X * C).mulVecLin
  have hMXC : (M + X * C) * X = X * (Ω + C * X) := by
    rw [Matrix.add_mul, hMX, Matrix.mul_assoc, Matrix.mul_add]
  have hf : W ≤ W.comap f := range_mulVecLin_le_comap hMX
  have hg : W ≤ W.comap g := range_mulVecLin_le_comap hMXC
  have hrestrict_f : (f.restrict hf).charpoly = Ω.charpoly :=
    charpoly_restrict_range_mulVecLin hX hMX hf
  have hrestrict_g : (g.restrict hg).charpoly = (Ω + C * X).charpoly :=
    charpoly_restrict_range_mulVecLin hX hMXC hg
  have hmapQ : W.mapQ W g hg = W.mapQ W f hf := by
    refine LinearMap.ext fun q ↦ ?_
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W q
    change W.mkQ (g v) = W.mkQ (f v)
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨C *ᵥ v, ?_⟩
    simp [f, g, mulVec_mulVec]
  refine ⟨(W.mapQ W f hf).charpoly, ?_, ?_⟩
  · rw [← charpoly_mulVecLin M, LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W f hf,
      hrestrict_f]
  · rw [← charpoly_mulVecLin (M + X * C),
      LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W g hg, hrestrict_g, hmapQ]

/-- **Product form of Rado's characteristic polynomial theorem** over an arbitrary field `K`:
`(M + X * C).charpoly * Ω.charpoly = M.charpoly * (Ω + C * X).charpoly`. -/
theorem rado_charpoly_mul_eq (M : Matrix ι ι K) (X : Matrix ι κ K) (Ω : Matrix κ κ K)
    (C : Matrix κ ι K) (hX : Function.Injective X.mulVecLin) (hMX : M * X = X * Ω) :
    (M + X * C).charpoly * Ω.charpoly = M.charpoly * (Ω + C * X).charpoly := by
  obtain ⟨Q, hM, hMXC⟩ := rado_charpoly_exists M X Ω C hX hMX
  rw [hMXC, hM]
  ring

/-- **Rado's characteristic polynomial theorem** under the full-column-rank assumption
`X.rank = Fintype.card κ`. -/
theorem rado_charpoly_exists_of_rank_eq_card (M : Matrix ι ι K) (X : Matrix ι κ K)
    (Ω : Matrix κ κ K) (C : Matrix κ ι K) (hX : X.rank = Fintype.card κ) (hMX : M * X = X * Ω) :
    ∃ Q : Polynomial K,
      M.charpoly = Ω.charpoly * Q ∧ (M + X * C).charpoly = (Ω + C * X).charpoly * Q :=
  rado_charpoly_exists M X Ω C ((rank_eq_card_iff_mulVec_injective X).mp hX) hMX

/-- **Product form of Rado's characteristic polynomial theorem** under `X.rank = Fintype.card κ`. -/
theorem rado_charpoly_mul_eq_of_rank_eq_card (M : Matrix ι ι K) (X : Matrix ι κ K)
    (Ω : Matrix κ κ K) (C : Matrix κ ι K) (hX : X.rank = Fintype.card κ) (hMX : M * X = X * Ω) :
    (M + X * C).charpoly * Ω.charpoly = M.charpoly * (Ω + C * X).charpoly :=
  rado_charpoly_mul_eq M X Ω C ((rank_eq_card_iff_mulVec_injective X).mp hX) hMX

/-- **Rado's characteristic polynomial theorem** for `Fin n × Fin r` matrices with `X.rank = r`. -/
theorem rado_charpoly_exists_of_rank_eq {n r : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (X : Matrix (Fin n) (Fin r) K) (Ω : Matrix (Fin r) (Fin r) K) (C : Matrix (Fin r) (Fin n) K)
    (hX : X.rank = r) (hMX : M * X = X * Ω) :
    ∃ Q : Polynomial K,
      M.charpoly = Ω.charpoly * Q ∧ (M + X * C).charpoly = (Ω + C * X).charpoly * Q :=
  rado_charpoly_exists_of_rank_eq_card M X Ω C (by simpa using hX) hMX

/-- **Product form of Rado's theorem** for `Fin n × Fin r` matrices with `X.rank = r`. -/
theorem rado_charpoly_mul_eq_of_rank_eq {n r : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (X : Matrix (Fin n) (Fin r) K) (Ω : Matrix (Fin r) (Fin r) K) (C : Matrix (Fin r) (Fin n) K)
    (hX : X.rank = r) (hMX : M * X = X * Ω) :
    (M + X * C).charpoly * Ω.charpoly = M.charpoly * (Ω + C * X).charpoly :=
  rado_charpoly_mul_eq_of_rank_eq_card M X Ω C (by simpa using hX) hMX

/-- **Diagonal specialization of Rado's theorem** (existential factor form): if `X.mulVecLin` is
injective and each column of `X` is an eigenvector `M *ᵥ (fun i ↦ X i k) = d k • (fun i ↦ X i k)`,
then a common cofactor `Q` links `M.charpoly = (∏ k, (X - C (d k))) * Q` and
`(M + X * C).charpoly = (diagonal d + C * X).charpoly * Q`. -/
theorem rado_charpoly_exists_diagonal (M : Matrix ι ι K) (X : Matrix ι κ K) (d : κ → K)
    (C : Matrix κ ι K) (hX : Function.Injective X.mulVecLin)
    (hcol : ∀ k : κ, M *ᵥ (fun i ↦ X i k) = d k • (fun i ↦ X i k)) :
    ∃ Q : Polynomial K,
      M.charpoly = (∏ k : κ, (Polynomial.X - Polynomial.C (d k))) * Q ∧
        (M + X * C).charpoly = (diagonal d + C * X).charpoly * Q := by
  have hMX : M * X = X * diagonal d := (mul_eq_mul_diagonal_iff M X d).mpr hcol
  simpa only [charpoly_diagonal] using rado_charpoly_exists M X (diagonal d) C hX hMX

/-- **Diagonal specialization of Rado's theorem** (product identity form). -/
theorem rado_charpoly_mul_eq_diagonal (M : Matrix ι ι K) (X : Matrix ι κ K) (d : κ → K)
    (C : Matrix κ ι K) (hX : Function.Injective X.mulVecLin)
    (hcol : ∀ k : κ, M *ᵥ (fun i ↦ X i k) = d k • (fun i ↦ X i k)) :
    (M + X * C).charpoly * (∏ k : κ, (Polynomial.X - Polynomial.C (d k))) =
      M.charpoly * (diagonal d + C * X).charpoly := by
  have hMX : M * X = X * diagonal d := (mul_eq_mul_diagonal_iff M X d).mpr hcol
  simpa only [charpoly_diagonal] using rado_charpoly_mul_eq M X (diagonal d) C hX hMX

/-! ### 3. Root-Multiset and Complexified Versions of Rado's Theorem -/

/-- **Root-multiset balance for Rado's theorem** over any field `K`:
`(M + X * C).charpoly.roots + Ω.charpoly.roots = M.charpoly.roots + (Ω + C * X).charpoly.roots`. -/
theorem rado_charpoly_roots_add_eq (M : Matrix ι ι K) (X : Matrix ι κ K) (Ω : Matrix κ κ K)
    (C : Matrix κ ι K) (hX : Function.Injective X.mulVecLin) (hMX : M * X = X * Ω) :
    (M + X * C).charpoly.roots + Ω.charpoly.roots =
      M.charpoly.roots + (Ω + C * X).charpoly.roots := by
  have hmul := rado_charpoly_mul_eq M X Ω C hX hMX
  have hL : (M + X * C).charpoly * Ω.charpoly ≠ 0 :=
    mul_ne_zero (charpoly_monic _).ne_zero (charpoly_monic _).ne_zero
  have hR : M.charpoly * (Ω + C * X).charpoly ≠ 0 :=
    mul_ne_zero (charpoly_monic _).ne_zero (charpoly_monic _).ne_zero
  have hroots := congrArg Polynomial.roots hmul
  rwa [Polynomial.roots_mul hL, Polynomial.roots_mul hR] at hroots

/-- Under the hypotheses of Rado's theorem, the root multiset of `Ω.charpoly` is a submultiset of
`M.charpoly.roots`. -/
theorem rado_charpoly_roots_le (M : Matrix ι ι K) (X : Matrix ι κ K) (Ω : Matrix κ κ K)
    (hX : Function.Injective X.mulVecLin) (hMX : M * X = X * Ω) :
    Ω.charpoly.roots ≤ M.charpoly.roots := by
  obtain ⟨Q, hM, -⟩ := rado_charpoly_exists M X Ω 0 hX hMX
  exact Polynomial.roots.le_of_dvd (charpoly_monic M).ne_zero ⟨Q, hM⟩

/-- **Existential root-multiset replacement for Rado's theorem** over any field `K`: there exists a
multiset `S` of roots such that `M.charpoly.roots = Ω.charpoly.roots + S` and
`(M + X * C).charpoly.roots = (Ω + C * X).charpoly.roots + S`. -/
theorem rado_exists_charpoly_roots_eq_add (M : Matrix ι ι K) (X : Matrix ι κ K) (Ω : Matrix κ κ K)
    (C : Matrix κ ι K) (hX : Function.Injective X.mulVecLin) (hMX : M * X = X * Ω) :
    ∃ S : Multiset K,
      M.charpoly.roots = Ω.charpoly.roots + S ∧
        (M + X * C).charpoly.roots = (Ω + C * X).charpoly.roots + S := by
  obtain ⟨Q, hM, hMXC⟩ := rado_charpoly_exists M X Ω C hX hMX
  refine ⟨Q.roots, ?_, ?_⟩
  · rw [hM, Polynomial.roots_mul]
    rw [← hM]
    exact (charpoly_monic M).ne_zero
  · rw [hMXC, Polynomial.roots_mul]
    rw [← hMXC]
    exact (charpoly_monic (M + X * C)).ne_zero

/-- If `M.charpoly.roots = Ω.charpoly.roots + S`, then Rado's perturbation replaces
`Ω.charpoly.roots` with `(Ω + C * X).charpoly.roots`, yielding
`(M + X * C).charpoly.roots = (Ω + C * X).charpoly.roots + S`. -/
theorem rado_charpoly_roots_eq_add_of_eq_add (M : Matrix ι ι K) (X : Matrix ι κ K)
    (Ω : Matrix κ κ K) (C : Matrix κ ι K) (hX : Function.Injective X.mulVecLin)
    (hMX : M * X = X * Ω) {S : Multiset K} (hS : M.charpoly.roots = Ω.charpoly.roots + S) :
    (M + X * C).charpoly.roots = (Ω + C * X).charpoly.roots + S := by
  have hadd := rado_charpoly_roots_add_eq M X Ω C hX hMX
  rw [hS, add_comm Ω.charpoly.roots S, add_right_comm S Ω.charpoly.roots] at hadd
  exact (add_right_cancel hadd).trans (add_comm S _)

/-- Explicit multiset-subtraction form of Rado's root replacement (requiring `[DecidableEq K]`):
`(M + X * C).charpoly.roots` equals `(M.charpoly.roots - Ω.charpoly.roots) +
(Ω + C * X).charpoly.roots`. -/
theorem rado_charpoly_roots_eq_sub_add [DecidableEq K] (M : Matrix ι ι K) (X : Matrix ι κ K)
    (Ω : Matrix κ κ K) (C : Matrix κ ι K) (hX : Function.Injective X.mulVecLin)
    (hMX : M * X = X * Ω) :
    (M + X * C).charpoly.roots =
      (M.charpoly.roots - Ω.charpoly.roots) + (Ω + C * X).charpoly.roots := by
  obtain ⟨S, hM, hMXC⟩ := rado_exists_charpoly_roots_eq_add M X Ω C hX hMX
  rw [hM, add_comm Ω.charpoly.roots S, add_tsub_cancel_right, hMXC, add_comm]

/-- Over an algebraically closed field `K`, the preserved root multiset `S` in Rado's theorem has
cardinality `Fintype.card ι - Fintype.card κ`. -/
theorem rado_exists_charpoly_roots_of_isAlgClosed [IsAlgClosed K] (M : Matrix ι ι K)
    (X : Matrix ι κ K) (Ω : Matrix κ κ K) (C : Matrix κ ι K)
    (hX : Function.Injective X.mulVecLin) (hMX : M * X = X * Ω) :
    ∃ S : Multiset K,
      S.card = Fintype.card ι - Fintype.card κ ∧
        M.charpoly.roots = Ω.charpoly.roots + S ∧
        (M + X * C).charpoly.roots = (Ω + C * X).charpoly.roots + S := by
  obtain ⟨S, hM, hMXC⟩ := rado_exists_charpoly_roots_eq_add M X Ω C hX hMX
  refine ⟨S, ?_, hM, hMXC⟩
  have hcardM : M.charpoly.roots.card = Fintype.card ι := by
    rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim]
  have hcardΩ : Ω.charpoly.roots.card = Fintype.card κ := by
    rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim]
  have hsum := congrArg Multiset.card hM
  rw [Multiset.card_add, hcardM, hcardΩ] at hsum
  omega

/-- Diagonal root-replacement form of Rado's theorem over any field `K`: if
`M *ᵥ (fun i ↦ X i k) = d k • (fun i ↦ X i k)` for all `k` and
`M.charpoly.roots = Finset.univ.val.map d + S`, then
`(M + X * C).charpoly.roots = (diagonal d + C * X).charpoly.roots + S`. -/
theorem rado_charpoly_roots_diagonal_eq_add (M : Matrix ι ι K) (X : Matrix ι κ K) (d : κ → K)
    (C : Matrix κ ι K) (hX : Function.Injective X.mulVecLin)
    (hcol : ∀ k : κ, M *ᵥ (fun i ↦ X i k) = d k • (fun i ↦ X i k))
    {S : Multiset K} (hS : M.charpoly.roots = Finset.univ.val.map d + S) :
    (M + X * C).charpoly.roots = (diagonal d + C * X).charpoly.roots + S := by
  have hMX : M * X = X * diagonal d := (mul_eq_mul_diagonal_iff M X d).mpr hcol
  rw [← charpoly_diagonal_roots d] at hS
  exact rado_charpoly_roots_eq_add_of_eq_add M X (diagonal d) C hX hMX hS

/-- Over an algebraically closed field `K`, diagonal Rado root replacement produces the preserved
eigenvalue multiset `S` of cardinality `Fintype.card ι - Fintype.card κ`. -/
theorem rado_exists_charpoly_roots_diagonal_of_isAlgClosed [IsAlgClosed K] (M : Matrix ι ι K)
    (X : Matrix ι κ K) (d : κ → K) (C : Matrix κ ι K) (hX : Function.Injective X.mulVecLin)
    (hcol : ∀ k : κ, M *ᵥ (fun i ↦ X i k) = d k • (fun i ↦ X i k)) :
    ∃ S : Multiset K,
      S.card = Fintype.card ι - Fintype.card κ ∧
        M.charpoly.roots = Finset.univ.val.map d + S ∧
        (M + X * C).charpoly.roots = (diagonal d + C * X).charpoly.roots + S := by
  have hMX : M * X = X * diagonal d := (mul_eq_mul_diagonal_iff M X d).mpr hcol
  obtain ⟨S, hcard, hM, hMXC⟩ := rado_exists_charpoly_roots_of_isAlgClosed M X (diagonal d) C hX hMX
  rw [charpoly_diagonal_roots d] at hM
  exact ⟨S, hcard, hM, hMXC⟩

end RadoField

section RadoRealComplex

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Real-to-complex polynomial factorization for Rado's theorem**: for real matrices `M, X, Ω, C`
with `Function.Injective X.mulVecLin` and `M * X = X * Ω`, lifting entrywise via `Complex.ofReal`
yields a complex polynomial `Q` factoring both `(M.map Complex.ofReal).charpoly` and
`((M + X * C).map Complex.ofReal).charpoly`. -/
theorem rado_charpoly_exists_map_ofReal (M : Matrix ι ι ℝ) (X : Matrix ι κ ℝ) (Ω : Matrix κ κ ℝ)
    (C : Matrix κ ι ℝ) (hX : Function.Injective X.mulVecLin) (hMX : M * X = X * Ω) :
    ∃ Q : Polynomial ℂ,
      (M.map Complex.ofReal).charpoly = (Ω.map Complex.ofReal).charpoly * Q ∧
        ((M + X * C).map Complex.ofReal).charpoly =
          ((Ω + C * X).map Complex.ofReal).charpoly * Q := by
  have hXc : Function.Injective (X.map Complex.ofReal).mulVecLin :=
    mulVecLin_injective_map hX Complex.ofRealHom
  have hMXc : M.map Complex.ofReal * X.map Complex.ofReal =
      X.map Complex.ofReal * Ω.map Complex.ofReal := by
    rw [← map_ofReal_mul, ← map_ofReal_mul, hMX]
  obtain ⟨Q, hMc, hMXCc⟩ := rado_charpoly_exists (M.map Complex.ofReal) (X.map Complex.ofReal)
    (Ω.map Complex.ofReal) (C.map Complex.ofReal) hXc hMXc
  refine ⟨Q, hMc, ?_⟩
  rwa [map_ofReal_add_mul, map_ofReal_add_mul]

/-- **Real-to-complex root-multiset balance for Rado's theorem**. -/
theorem rado_charpoly_roots_map_ofReal_add_eq (M : Matrix ι ι ℝ) (X : Matrix ι κ ℝ)
    (Ω : Matrix κ κ ℝ) (C : Matrix κ ι ℝ) (hX : Function.Injective X.mulVecLin)
    (hMX : M * X = X * Ω) :
    ((M + X * C).map Complex.ofReal).charpoly.roots + (Ω.map Complex.ofReal).charpoly.roots =
      (M.map Complex.ofReal).charpoly.roots + ((Ω + C * X).map Complex.ofReal).charpoly.roots := by
  obtain ⟨Q, hMc, hMXCc⟩ := rado_charpoly_exists_map_ofReal M X Ω C hX hMX
  have hL : ((M + X * C).map Complex.ofReal).charpoly * (Ω.map Complex.ofReal).charpoly ≠ 0 :=
    mul_ne_zero (charpoly_monic _).ne_zero (charpoly_monic _).ne_zero
  have hR : (M.map Complex.ofReal).charpoly * ((Ω + C * X).map Complex.ofReal).charpoly ≠ 0 :=
    mul_ne_zero (charpoly_monic _).ne_zero (charpoly_monic _).ne_zero
  have hmul : ((M + X * C).map Complex.ofReal).charpoly * (Ω.map Complex.ofReal).charpoly =
      (M.map Complex.ofReal).charpoly * ((Ω + C * X).map Complex.ofReal).charpoly := by
    rw [hMXCc, hMc]
    ring
  have hroots := congrArg Polynomial.roots hmul
  rwa [Polynomial.roots_mul hL, Polynomial.roots_mul hR] at hroots

/-- **Real-to-complex existential root-multiset version of Rado's theorem**: there exists a
multiset `S : Multiset ℂ` of cardinality `Fintype.card ι - Fintype.card κ` accounting for the
unchanged complex eigenvalues of `M` under `M ↦ M + X * C`. -/
theorem rado_exists_charpoly_roots_map_ofReal (M : Matrix ι ι ℝ) (X : Matrix ι κ ℝ)
    (Ω : Matrix κ κ ℝ) (C : Matrix κ ι ℝ) (hX : Function.Injective X.mulVecLin)
    (hMX : M * X = X * Ω) :
    ∃ S : Multiset ℂ,
      S.card = Fintype.card ι - Fintype.card κ ∧
        (M.map Complex.ofReal).charpoly.roots = (Ω.map Complex.ofReal).charpoly.roots + S ∧
        ((M + X * C).map Complex.ofReal).charpoly.roots =
          ((Ω + C * X).map Complex.ofReal).charpoly.roots + S := by
  obtain ⟨Q, hMc, hMXCc⟩ := rado_charpoly_exists_map_ofReal M X Ω C hX hMX
  have hMroots : (M.map Complex.ofReal).charpoly.roots =
      (Ω.map Complex.ofReal).charpoly.roots + Q.roots := by
    rw [hMc, Polynomial.roots_mul (hMc ▸ (charpoly_monic _).ne_zero)]
  have hcardM : (M.map Complex.ofReal).charpoly.roots.card = Fintype.card ι := by
    rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim]
  have hcardΩ : (Ω.map Complex.ofReal).charpoly.roots.card = Fintype.card κ := by
    rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim]
  have hsum := congrArg Multiset.card hMroots
  rw [Multiset.card_add, hcardM, hcardΩ] at hsum
  refine ⟨Q.roots, by omega, hMroots, ?_⟩
  rw [hMXCc, Polynomial.roots_mul (hMXCc ▸ (charpoly_monic _).ne_zero)]

/-- **Real-to-complex root-multiset replacement for Rado's theorem**: if
`(M.map Complex.ofReal).charpoly.roots = (Ω.map Complex.ofReal).charpoly.roots + S`, then
`((M + X * C).map Complex.ofReal).charpoly.roots` equals
`((Ω + C * X).map Complex.ofReal).charpoly.roots + S`. -/
theorem rado_charpoly_roots_map_ofReal_of_eq_add (M : Matrix ι ι ℝ) (X : Matrix ι κ ℝ)
    (Ω : Matrix κ κ ℝ) (C : Matrix κ ι ℝ) (hX : Function.Injective X.mulVecLin)
    (hMX : M * X = X * Ω) {S : Multiset ℂ}
    (hS : (M.map Complex.ofReal).charpoly.roots = (Ω.map Complex.ofReal).charpoly.roots + S) :
    ((M + X * C).map Complex.ofReal).charpoly.roots =
      ((Ω + C * X).map Complex.ofReal).charpoly.roots + S := by
  have hadd := rado_charpoly_roots_map_ofReal_add_eq M X Ω C hX hMX
  rw [hS, add_comm (Ω.map Complex.ofReal).charpoly.roots S,
    add_right_comm S (Ω.map Complex.ofReal).charpoly.roots] at hadd
  exact (add_right_cancel hadd).trans (add_comm S _)

/-- **Real-to-complex Rado theorem on `Fin n × Fin r`** under `X.rank = r`. -/
theorem rado_exists_charpoly_roots_map_ofReal_of_rank_eq {n r : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin r) ℝ)
    (Ω : Matrix (Fin r) (Fin r) ℝ) (C : Matrix (Fin r) (Fin n) ℝ)
    (hX : X.rank = r) (hMX : M * X = X * Ω) :
    ∃ S : Multiset ℂ,
      S.card = n - r ∧
        (M.map Complex.ofReal).charpoly.roots = (Ω.map Complex.ofReal).charpoly.roots + S ∧
        ((M + X * C).map Complex.ofReal).charpoly.roots =
          ((Ω + C * X).map Complex.ofReal).charpoly.roots + S := by
  have hXinj : Function.Injective X.mulVecLin :=
    (rank_eq_card_iff_mulVec_injective X).mp (by simpa using hX)
  simpa using rado_exists_charpoly_roots_map_ofReal M X Ω C hXinj hMX

/-- **Real-to-complex diagonal specialization of Rado's theorem**: if
`M *ᵥ (fun i ↦ X i k) = d k • (fun i ↦ X i k)` for all `k` and
`(M.map Complex.ofReal).charpoly.roots = Finset.univ.val.map (fun k ↦ (d k : ℂ)) + S`, then
`((M + X * C).map Complex.ofReal).charpoly.roots` equals
`((diagonal d + C * X).map Complex.ofReal).charpoly.roots + S`. -/
theorem rado_charpoly_roots_map_ofReal_diagonal (M : Matrix ι ι ℝ) (X : Matrix ι κ ℝ)
    (d : κ → ℝ) (C : Matrix κ ι ℝ) (hX : Function.Injective X.mulVecLin)
    (hcol : ∀ k : κ, M *ᵥ (fun i ↦ X i k) = d k • (fun i ↦ X i k)) {S : Multiset ℂ}
    (hS : (M.map Complex.ofReal).charpoly.roots = Finset.univ.val.map (fun k ↦ (d k : ℂ)) + S) :
    ((M + X * C).map Complex.ofReal).charpoly.roots =
      ((diagonal d + C * X).map Complex.ofReal).charpoly.roots + S := by
  have hMX : M * X = X * diagonal d := (mul_eq_mul_diagonal_iff M X d).mpr hcol
  have hdiag : (diagonal d).map Complex.ofReal = diagonal (fun k ↦ (d k : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [← charpoly_diagonal_roots (fun k ↦ (d k : ℂ)), ← hdiag] at hS
  exact rado_charpoly_roots_map_ofReal_of_eq_add M X (diagonal d) C hX hMX hS

end RadoRealComplex

/-! ### 4. Brauer's Rank-One Perturbation Theorem -/

section BrauerHelpers

private lemma replicateCol_finOne_mulVecLin_injective {ι K : Type*} [Field K]
    {v : ι → K} (hv : v ≠ 0) :
    Function.Injective (replicateCol (Fin 1) v).mulVecLin := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  ext k
  fin_cases k
  have hu0 : u 0 • v = 0 := by
    ext i
    have hi := congrFun hu i
    simpa [mulVecLin_apply, mulVec, dotProduct, mul_comm] using hi
  exact (smul_eq_zero.mp hu0).resolve_right hv

private lemma mul_replicateCol_finOne_eq {ι K : Type*} [Fintype ι] [Field K]
    {M : Matrix ι ι K} {v : ι → K} {μ : K} (hMv : M *ᵥ v = μ • v) :
    M * replicateCol (Fin 1) v = replicateCol (Fin 1) v * diagonal (fun _ : Fin 1 ↦ μ) := by
  rw [mul_eq_mul_diagonal_iff]
  intro _
  exact hMv

private lemma add_replicateRow_mul_replicateCol_finOne {ι K : Type*} [Fintype ι] [Field K]
    (v q : ι → K) (μ : K) :
    diagonal (fun _ : Fin 1 ↦ μ) + replicateRow (Fin 1) q * replicateCol (Fin 1) v =
      diagonal (fun _ : Fin 1 ↦ μ + v ⬝ᵥ q) := by
  ext a b
  fin_cases a
  fin_cases b
  simp only [diagonal_apply_eq]
  exact congrArg (μ + ·) (dotProduct_comm q v)

private lemma map_ofReal_add_vecMulVec {ι : Type*} (M : Matrix ι ι ℝ) (v q : ι → ℝ) :
    (M + vecMulVec v q).map Complex.ofReal =
      M.map Complex.ofReal + vecMulVec (Complex.ofReal ∘ v) (Complex.ofReal ∘ q) := by
  ext i j
  simp [vecMulVec_apply]

private lemma ofReal_comp_mulVec {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {v : ι → ℝ} {μ : ℝ}
    (hMv : M *ᵥ v = μ • v) :
    M.map Complex.ofReal *ᵥ (Complex.ofReal ∘ v) = (μ : ℂ) • (Complex.ofReal ∘ v) := by
  ext i
  have hi := congrFun hMv i
  simpa [mulVec, dotProduct] using congrArg Complex.ofReal hi

private lemma ofReal_comp_dotProduct {ι : Type*} [Fintype ι] (v q : ι → ℝ) :
    (Complex.ofReal ∘ v) ⬝ᵥ (Complex.ofReal ∘ q) = ((v ⬝ᵥ q : ℝ) : ℂ) := by
  simp [dotProduct]

end BrauerHelpers

section BrauerField

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- **Brauer's rank-one perturbation theorem** over any field `K`: if `v ≠ 0` and
`M *ᵥ v = μ • v`, then there exists `Q : Polynomial K` such that
`M.charpoly = (X - C μ) * Q` and
`(M + vecMulVec v q).charpoly = (X - C (μ + v ⬝ᵥ q)) * Q`. -/
theorem brauer_charpoly_exists (M : Matrix ι ι K) (v : ι → K) (μ : K) (q : ι → K)
    (hv : v ≠ 0) (hMv : M *ᵥ v = μ • v) :
    ∃ Q : Polynomial K,
      M.charpoly = (Polynomial.X - Polynomial.C μ) * Q ∧
        (M + vecMulVec v q).charpoly = (Polynomial.X - Polynomial.C (μ + v ⬝ᵥ q)) * Q := by
  let Xmat : Matrix ι (Fin 1) K := replicateCol (Fin 1) v
  let Ωmat : Matrix (Fin 1) (Fin 1) K := diagonal (fun _ ↦ μ)
  let Cmat : Matrix (Fin 1) ι K := replicateRow (Fin 1) q
  have hX : Function.Injective Xmat.mulVecLin := replicateCol_finOne_mulVecLin_injective hv
  have hMX : M * Xmat = Xmat * Ωmat := mul_replicateCol_finOne_eq hMv
  obtain ⟨Q, hM, hMXC⟩ := rado_charpoly_exists M Xmat Ωmat Cmat hX hMX
  refine ⟨Q, ?_, ?_⟩
  · simpa [Ωmat, charpoly_diagonal] using hM
  · have hXC : Xmat * Cmat = vecMulVec v q := (vecMulVec_eq (Fin 1) v q).symm
    have hΩCX : Ωmat + Cmat * Xmat = diagonal (fun _ : Fin 1 ↦ μ + v ⬝ᵥ q) :=
      add_replicateRow_mul_replicateCol_finOne v q μ
    simpa [hXC, hΩCX, charpoly_diagonal] using hMXC

/-- **Product form of Brauer's rank-one perturbation theorem** over any field `K`:
`(M + vecMulVec v q).charpoly * (X - C μ) = M.charpoly * (X - C (μ + v ⬝ᵥ q))`. -/
theorem brauer_charpoly_mul_eq (M : Matrix ι ι K) (v : ι → K) (μ : K) (q : ι → K)
    (hv : v ≠ 0) (hMv : M *ᵥ v = μ • v) :
    (M + vecMulVec v q).charpoly * (Polynomial.X - Polynomial.C μ) =
      M.charpoly * (Polynomial.X - Polynomial.C (μ + v ⬝ᵥ q)) := by
  obtain ⟨Q, hM, hMq⟩ := brauer_charpoly_exists M v μ q hv hMv
  rw [hMq, hM]
  ring

/-- **Existential root-multiset form of Brauer's theorem** over any field `K`: there exists a
multiset `S : Multiset K` such that `M.charpoly.roots = μ ::ₘ S` and
`(M + vecMulVec v q).charpoly.roots = (μ + v ⬝ᵥ q) ::ₘ S`. -/
theorem brauer_exists_charpoly_roots_cons (M : Matrix ι ι K) (v : ι → K) (μ : K) (q : ι → K)
    (hv : v ≠ 0) (hMv : M *ᵥ v = μ • v) :
    ∃ S : Multiset K,
      M.charpoly.roots = μ ::ₘ S ∧
        (M + vecMulVec v q).charpoly.roots = (μ + v ⬝ᵥ q) ::ₘ S := by
  obtain ⟨Q, hM, hMq⟩ := brauer_charpoly_exists M v μ q hv hMv
  refine ⟨Q.roots, ?_, ?_⟩
  · rw [hM, Polynomial.roots_mul (hM ▸ (charpoly_monic M).ne_zero),
      Polynomial.roots_X_sub_C, Multiset.singleton_add]
  · rw [hMq, Polynomial.roots_mul (hMq ▸ (charpoly_monic _).ne_zero),
      Polynomial.roots_X_sub_C, Multiset.singleton_add]

/-- Over an algebraically closed field `K`, the preserved eigenvalue multiset `S` in Brauer's
theorem has cardinality `Fintype.card ι - 1`. -/
theorem brauer_exists_charpoly_roots_cons_of_isAlgClosed [IsAlgClosed K] (M : Matrix ι ι K)
    (v : ι → K) (μ : K) (q : ι → K) (hv : v ≠ 0) (hMv : M *ᵥ v = μ • v) :
    ∃ S : Multiset K,
      S.card = Fintype.card ι - 1 ∧
        M.charpoly.roots = μ ::ₘ S ∧
        (M + vecMulVec v q).charpoly.roots = (μ + v ⬝ᵥ q) ::ₘ S := by
  obtain ⟨S, hM, hMq⟩ := brauer_exists_charpoly_roots_cons M v μ q hv hMv
  refine ⟨S, ?_, hM, hMq⟩
  have hcard : M.charpoly.roots.card = Fintype.card ι := by
    rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim]
  have hcons := congrArg Multiset.card hM
  rw [Multiset.card_cons, hcard] at hcons
  omega

/-- **Root-multiset replacement for Brauer's theorem** over any field `K`: if
`M.charpoly.roots = μ ::ₘ S`, then `(M + vecMulVec v q).charpoly.roots = (μ + v ⬝ᵥ q) ::ₘ S`. -/
theorem brauer_charpoly_roots_eq_cons (M : Matrix ι ι K) (v : ι → K) (μ : K) (q : ι → K)
    (hv : v ≠ 0) (hMv : M *ᵥ v = μ • v) {S : Multiset K}
    (hS : M.charpoly.roots = μ ::ₘ S) :
    (M + vecMulVec v q).charpoly.roots = (μ + v ⬝ᵥ q) ::ₘ S := by
  obtain ⟨S', hM, hMq⟩ := brauer_exists_charpoly_roots_cons M v μ q hv hMv
  rw [hS, ← Multiset.singleton_add, ← Multiset.singleton_add] at hM
  obtain rfl := add_left_cancel hM
  exact hMq

/-- Explicit `Multiset.erase` form of Brauer's theorem over any field `K` with `[DecidableEq K]`. -/
theorem brauer_charpoly_roots_eq_cons_erase [DecidableEq K] (M : Matrix ι ι K) (v : ι → K)
    (μ : K) (q : ι → K) (hv : v ≠ 0) (hMv : M *ᵥ v = μ • v) :
    (M + vecMulVec v q).charpoly.roots = (μ + v ⬝ᵥ q) ::ₘ M.charpoly.roots.erase μ := by
  obtain ⟨S, hM, hMq⟩ := brauer_exists_charpoly_roots_cons M v μ q hv hMv
  rw [hM, Multiset.erase_cons_head, hMq]

end BrauerField

section BrauerRealComplex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Real-to-complex root-multiset version of Brauer's theorem**: for real `M, v, μ, q` with
`v ≠ 0` and `M *ᵥ v = μ • v`, if `(M.map Complex.ofReal).charpoly.roots = (μ : ℂ) ::ₘ S`, then
`((M + vecMulVec v q).map Complex.ofReal).charpoly.roots = (μ + v ⬝ᵥ q : ℂ) ::ₘ S`. -/
theorem brauer_charpoly_roots_map_ofReal_eq_cons (M : Matrix ι ι ℝ) (v : ι → ℝ) (μ : ℝ)
    (q : ι → ℝ) (hv : v ≠ 0) (hMv : M *ᵥ v = μ • v) {S : Multiset ℂ}
    (hS : (M.map Complex.ofReal).charpoly.roots = (μ : ℂ) ::ₘ S) :
    ((M + vecMulVec v q).map Complex.ofReal).charpoly.roots = (μ + v ⬝ᵥ q : ℂ) ::ₘ S := by
  have hvc : Complex.ofReal ∘ v ≠ 0 := by
    intro h0
    apply hv
    ext i
    exact Complex.ofReal_injective (congrFun h0 i)
  have h := brauer_charpoly_roots_eq_cons (M.map Complex.ofReal) (Complex.ofReal ∘ v) (μ : ℂ)
    (Complex.ofReal ∘ q) hvc (ofReal_comp_mulVec hMv) hS
  rwa [← map_ofReal_add_vecMulVec, ofReal_comp_dotProduct] at h

/-- **Real-to-complex existential root-multiset version of Brauer's theorem**: there exists a
multiset `S : Multiset ℂ` of cardinality `Fintype.card ι - 1` such that
`(M.map Complex.ofReal).charpoly.roots = (μ : ℂ) ::ₘ S` and
`((M + vecMulVec v q).map Complex.ofReal).charpoly.roots = (μ + v ⬝ᵥ q : ℂ) ::ₘ S`. -/
theorem brauer_exists_charpoly_roots_map_ofReal_cons (M : Matrix ι ι ℝ) (v : ι → ℝ) (μ : ℝ)
    (q : ι → ℝ) (hv : v ≠ 0) (hMv : M *ᵥ v = μ • v) :
    ∃ S : Multiset ℂ,
      S.card = Fintype.card ι - 1 ∧
        (M.map Complex.ofReal).charpoly.roots = (μ : ℂ) ::ₘ S ∧
        ((M + vecMulVec v q).map Complex.ofReal).charpoly.roots = (μ + v ⬝ᵥ q : ℂ) ::ₘ S := by
  have hvc : Complex.ofReal ∘ v ≠ 0 := by
    intro h0
    apply hv
    ext i
    exact Complex.ofReal_injective (congrFun h0 i)
  obtain ⟨S, hcard, hM, hMq⟩ := brauer_exists_charpoly_roots_cons_of_isAlgClosed
    (M.map Complex.ofReal) (Complex.ofReal ∘ v) (μ : ℂ) (Complex.ofReal ∘ q) hvc
    (ofReal_comp_mulVec hMv)
  rw [← map_ofReal_add_vecMulVec, ofReal_comp_dotProduct] at hMq
  exact ⟨S, hcard, hM, hMq⟩

end BrauerRealComplex

/-! ### 5. Concrete `Fin 3` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma charpoly_fin_three_eq {K : Type*} [CommRing K] (A : Matrix (Fin 3) (Fin 3) K) :
    A.charpoly =
      (Polynomial.X - Polynomial.C (A 0 0)) *
        ((Polynomial.X - Polynomial.C (A 1 1)) * (Polynomial.X - Polynomial.C (A 2 2)) -
          Polynomial.C (A 1 2 * A 2 1)) -
      Polynomial.C (A 0 1) *
        (Polynomial.C (A 1 0) * (Polynomial.X - Polynomial.C (A 2 2)) +
          Polynomial.C (A 1 2 * A 2 0)) -
      Polynomial.C (A 0 2) *
        (Polynomial.C (A 1 0 * A 2 1) +
          Polynomial.C (A 2 0) * (Polynomial.X - Polynomial.C (A 1 1))) := by
  rw [charpoly, det_fin_three]
  simp only [charmatrix_apply_eq, charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1),
    charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 2),
    charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0),
    charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 2),
    charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 0),
    charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1), map_mul]
  ring

private lemma shiftThree_charpoly (K : Type*) [Field K] :
    (of (fun i j : Fin 3 ↦ if i.val = j.val + 1 then (1 : K) else 0)).charpoly =
      Polynomial.X ^ 3 := by
  rw [charpoly_fin_three_eq]
  simp
  ring

private lemma cycleThree_charpoly (K : Type*) [Field K] :
    (of (fun i j : Fin 3 ↦
        if i.val = j.val + 1 ∨ (i = 0 ∧ j = 2) then (1 : K) else 0)).charpoly =
      Polynomial.X ^ 3 - 1 := by
  rw [charpoly_fin_three_eq]
  simp
  ring

private lemma roots_X_sub_C_mul_three {K : Type*} [Field K] (a b c : K) :
    ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
      (Polynomial.X - Polynomial.C c)).roots = a ::ₘ b ::ₘ {c} := by
  have hm1 : (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
      (Polynomial.X - Polynomial.C c) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero a) (Polynomial.X_sub_C_ne_zero b))
      (Polynomial.X_sub_C_ne_zero c)
  have hm2 : (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero a) (Polynomial.X_sub_C_ne_zero b)
  rw [Polynomial.roots_mul hm1, Polynomial.roots_mul hm2, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  simp [Multiset.singleton_add]

/-- **Concrete `Fin 3`, `r = 2` non-vacuity witness for Rado's theorem** over `ℝ` and `ℂ`:
for the non-diagonal `3 × 3` matrix `M = [[1, 0, 1], [1, 2, 0], [-3, -3, 6]]` with eigenvalues
`{1, 3, 5}`, the rank-`2` invariant subspace spanned by columns `(1, 0, 1)ᵀ` and `(0, 1, 1)ᵀ`
has `Ω = [[2, 1], [1, 2]]` (eigenvalues `{1, 3}`), and perturbing by `C = [[3, 1, 1], [1, 3, 1]]`
yields the positive matrix `M + X * C = [[4, 1, 2], [2, 5, 1], [1, 1, 8]]` with
`Ω + C * X = [[6, 3], [3, 6]]` and exact perturbed eigenvalues `{3, 9, 5}`. -/
theorem rado_fin_three_witness :
    let M : Matrix (Fin 3) (Fin 3) ℝ := of fun i j ↦
      match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 1
      | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 0
      | 2, 0 => -3 | 2, 1 => -3 | 2, 2 => 6
    let Xmat : Matrix (Fin 3) (Fin 2) ℝ := of fun i j ↦
      match i, j with
      | 0, 0 => 1 | 0, 1 => 0
      | 1, 0 => 0 | 1, 1 => 1
      | 2, 0 => 1 | 2, 1 => 1
    let Ω : Matrix (Fin 2) (Fin 2) ℝ := of fun i j ↦
      match i, j with
      | 0, 0 => 2 | 0, 1 => 1
      | 1, 0 => 1 | 1, 1 => 2
    let Cmat : Matrix (Fin 2) (Fin 3) ℝ := of fun i j ↦
      match i, j with
      | 0, 0 => 3 | 0, 1 => 1 | 0, 2 => 1
      | 1, 0 => 1 | 1, 1 => 3 | 1, 2 => 1
    Xmat.rank = 2 ∧ M * Xmat = Xmat * Ω ∧
      M.charpoly =
        (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 3) *
          (Polynomial.X - Polynomial.C 5) ∧
      (M + Xmat * Cmat).charpoly =
        (Polynomial.X - Polynomial.C 3) * (Polynomial.X - Polynomial.C 9) *
          (Polynomial.X - Polynomial.C 5) ∧
      ((M + Xmat * Cmat).map Complex.ofReal).charpoly.roots =
        (3 : ℂ) ::ₘ (9 : ℂ) ::ₘ {(5 : ℂ)} := by
  intro M Xmat Ω Cmat
  have hXinj : Function.Injective Xmat.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    ext k
    fin_cases k
    · simpa [Xmat, mulVecLin_apply, mulVec, dotProduct] using congrFun hu 0
    · simpa [Xmat, mulVecLin_apply, mulVec, dotProduct] using congrFun hu 1
  have hXrank : Xmat.rank = 2 :=
    ((rank_eq_card_iff_mulVec_injective Xmat).mpr hXinj).trans (Fintype.card_fin 2)
  have hMX : M * Xmat = Xmat * Ω := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Xmat, Ω, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] <;> norm_num
  have hMchar : M.charpoly =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 3) *
        (Polynomial.X - Polynomial.C 5) := by
    rw [charpoly_fin_three_eq]
    simp [M, map_ofNat]
    ring
  have hΩchar : Ω.charpoly = (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 3) := by
    rw [charpoly_fin_two]
    have htr : Ω.trace = 4 := by simp [Ω, trace, Fin.sum_univ_two]; norm_num
    have hdet : Ω.det = 3 := by simp [Ω, det_fin_two]; norm_num
    rw [htr, hdet]
    simp only [map_ofNat, Polynomial.C_1]
    ring
  have hΩCX : Ω + Cmat * Xmat = of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => 6 | 0, 1 => 3
      | 1, 0 => 3 | 1, 1 => 6 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Ω, Cmat, Xmat, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hΩCXchar : (Ω + Cmat * Xmat).charpoly =
      (Polynomial.X - Polynomial.C 3) * (Polynomial.X - Polynomial.C 9) := by
    rw [hΩCX, charpoly_fin_two]
    have htr : (of fun i j : Fin 2 ↦
        match i, j with | 0, 0 => (6 : ℝ) | 0, 1 => 3 | 1, 0 => 3 | 1, 1 => 6).trace = 12 := by
      simp [trace, Fin.sum_univ_two]; norm_num
    have hdet : (of fun i j : Fin 2 ↦
        match i, j with | 0, 0 => (6 : ℝ) | 0, 1 => 3 | 1, 0 => 3 | 1, 1 => 6).det = 27 := by
      simp [det_fin_two]; norm_num
    rw [htr, hdet]
    simp only [map_ofNat]
    ring
  have hprod := rado_charpoly_mul_eq M Xmat Ω Cmat hXinj hMX
  rw [hMchar, hΩchar, hΩCXchar] at hprod
  have hne : (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C 3) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero 1) (Polynomial.X_sub_C_ne_zero 3)
  have hMXCchar : (M + Xmat * Cmat).charpoly =
      (Polynomial.X - Polynomial.C 3) * (Polynomial.X - Polynomial.C 9) *
        (Polynomial.X - Polynomial.C 5) := by
    refine mul_right_cancel₀ hne ?_
    rw [hprod]
    ring
  have hroots : ((M + Xmat * Cmat).map Complex.ofReal).charpoly.roots =
      (3 : ℂ) ::ₘ (9 : ℂ) ::ₘ {(5 : ℂ)} := by
    rw [charpoly_map_ofReal, hMXCchar]
    have hc3 : (Complex.ofRealHom (3 : ℝ) : ℂ) = 3 := map_ofNat _ 3
    have hc9 : (Complex.ofRealHom (9 : ℝ) : ℂ) = 9 := map_ofNat _ 9
    have hc5 : (Complex.ofRealHom (5 : ℝ) : ℂ) = 5 := map_ofNat _ 5
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      hc3, hc9, hc5]
    exact roots_X_sub_C_mul_three (3 : ℂ) 9 5
  exact ⟨hXrank, hMX, hMchar, hMXCchar, hroots⟩

/-- **Concrete `Fin 3` real-to-complex witness for Brauer's theorem** with nonreal companion
eigenvalues: `M = [[1, -1, 1], [1, 1, 1], [0, 0, 3]]` has eigenvalues `{3, 1 + i, 1 - i}` over `ℂ`
and eigenvector `v = ![1, 3, 5]` for `μ = 3`; perturbing by `vecMulVec v ![1, 0, 1]` shifts `3`
to `3 + 6 = 9` while fixing `{1 + i, 1 - i}`. -/
theorem brauer_fin_three_complex_witness :
    let M : Matrix (Fin 3) (Fin 3) ℝ := of fun i j ↦
      match i, j with
      | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => 1
      | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 1
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 3
    let v : Fin 3 → ℝ := ![1, 3, 5]
    let q : Fin 3 → ℝ := ![1, 0, 1]
    v ≠ 0 ∧ M *ᵥ v = (3 : ℝ) • v ∧ (3 : ℝ) + v ⬝ᵥ q = 9 ∧
      (M.map Complex.ofReal).charpoly.roots =
        (3 : ℂ) ::ₘ {(1 + Complex.I : ℂ), 1 - Complex.I} ∧
      ((M + vecMulVec v q).map Complex.ofReal).charpoly.roots =
        (9 : ℂ) ::ₘ {(1 + Complex.I : ℂ), 1 - Complex.I} := by
  intro M v q
  have hv : v ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [v] at h0
  have hMv : M *ᵥ v = (3 : ℝ) • v := by
    ext i
    fin_cases i <;> simp [M, v, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hdot : (3 : ℝ) + v ⬝ᵥ q = 9 := by
    simp [v, q, dotProduct, Fin.sum_univ_three]
    norm_num
  have hMchar : M.charpoly =
      (Polynomial.X - Polynomial.C 3) *
        (Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X + Polynomial.C 2) := by
    rw [charpoly_fin_three_eq]
    simp [M, map_ofNat]
    ring
  have hrootsM : (M.map Complex.ofReal).charpoly.roots =
      (3 : ℂ) ::ₘ {(1 + Complex.I : ℂ), 1 - Complex.I} := by
    rw [charpoly_map_ofReal, hMchar]
    have hquad : (Polynomial.X ^ 2 - Polynomial.C (2 : ℂ) * Polynomial.X + Polynomial.C 2) =
        (Polynomial.X - Polynomial.C (1 + Complex.I)) *
          (Polynomial.X - Polynomial.C (1 - Complex.I)) := by
      rw [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_1]
      have hI2 : (Polynomial.C Complex.I) ^ 2 = -1 := by
        rw [← map_pow, Complex.I_sq, map_neg, map_one]
      have h2 : Polynomial.C (2 : ℂ) = 2 := map_ofNat _ 2
      rw [h2]
      calc Polynomial.X ^ 2 - 2 * Polynomial.X + 2
          = Polynomial.X ^ 2 - 2 * Polynomial.X + (1 - (-1 : Polynomial ℂ)) := by ring
        _ = (Polynomial.X - (1 + Polynomial.C Complex.I)) *
              (Polynomial.X - (1 - Polynomial.C Complex.I)) := by rw [← hI2]; ring
    have hc2 : (Complex.ofRealHom (2 : ℝ) : ℂ) = 2 := map_ofNat _ 2
    have hc3 : (Complex.ofRealHom (3 : ℝ) : ℂ) = 3 := map_ofNat _ 3
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, hc2, hc3]
    rw [hquad, ← mul_assoc]
    simpa [Multiset.insert_eq_cons] using
      roots_X_sub_C_mul_three (3 : ℂ) (1 + Complex.I) (1 - Complex.I)
  have hrootsMq :=
    brauer_charpoly_roots_map_ofReal_eq_cons M v 3 q hv hMv hrootsM
  have hval : ((3 : ℝ) + v ⬝ᵥ q : ℂ) = 9 := by
    have h := congrArg Complex.ofReal hdot
    simpa using h
  rw [hval] at hrootsMq
  exact ⟨hv, hMv, hdot, hrootsM, hrootsMq⟩

/-- **Sharpness counterexample for `M * X = X * Ω` in Rado's theorem** over any field `K`: on
`Fin 3`, `r = 2`, the shift matrix `M` (`e₀ ↦ e₁ ↦ e₂ ↦ 0`), `X` spanning `span(e₀, e₁)`,
`Ω = 0`, and `C = [[0, 0, 1], [0, 0, 0]]` satisfy `Function.Injective X.mulVecLin`, `X.rank = 2`,
and `M * X ≠ X * Ω`, while `(M + X * C).charpoly * Ω.charpoly = (X^3 - 1) * X^2 ≠ X^5` refutes
both the product identity and the common-factor conclusion. -/
theorem rado_sharpness_mul_eq_counterexample (K : Type*) [Field K] :
    ∃ (M : Matrix (Fin 3) (Fin 3) K) (X : Matrix (Fin 3) (Fin 2) K)
      (Ω : Matrix (Fin 2) (Fin 2) K) (C : Matrix (Fin 2) (Fin 3) K),
      Function.Injective X.mulVecLin ∧ X.rank = 2 ∧ M * X ≠ X * Ω ∧
        (M + X * C).charpoly * Ω.charpoly ≠ M.charpoly * (Ω + C * X).charpoly ∧
        ¬ ∃ Q : Polynomial K,
          M.charpoly = Ω.charpoly * Q ∧ (M + X * C).charpoly = (Ω + C * X).charpoly * Q := by
  let M : Matrix (Fin 3) (Fin 3) K := of fun i j ↦ if i.val = j.val + 1 then 1 else 0
  let Xmat : Matrix (Fin 3) (Fin 2) K := of fun i j ↦ if i.val = j.val then 1 else 0
  let Ω : Matrix (Fin 2) (Fin 2) K := 0
  let Cmat : Matrix (Fin 2) (Fin 3) K := of fun i j ↦ if i = 0 ∧ j = 2 then 1 else 0
  have hXinj : Function.Injective Xmat.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    ext k
    fin_cases k
    · simpa [Xmat, mulVecLin_apply, mulVec, dotProduct] using congrFun hu 0
    · simpa [Xmat, mulVecLin_apply, mulVec, dotProduct] using congrFun hu 1
  have hXrank : Xmat.rank = 2 :=
    ((rank_eq_card_iff_mulVec_injective Xmat).mpr hXinj).trans (Fintype.card_fin 2)
  have hMX : M * Xmat ≠ Xmat * Ω := by
    intro h
    have h21 := congrFun (congrFun h 2) 1
    simp [M, Xmat, Ω, Matrix.mul_apply, Fin.sum_univ_three] at h21
  have hCX : Cmat * Xmat = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Cmat, Xmat, Matrix.mul_apply, Fin.sum_univ_three]
  have hMXC : M + Xmat * Cmat =
      of fun i j : Fin 3 ↦ if i.val = j.val + 1 ∨ (i = 0 ∧ j = 2) then (1 : K) else 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Xmat, Cmat, Matrix.mul_apply]
  have hMchar : M.charpoly = Polynomial.X ^ 3 := shiftThree_charpoly K
  have hMXCchar : (M + Xmat * Cmat).charpoly = Polynomial.X ^ 3 - 1 := by
    rw [hMXC]
    exact cycleThree_charpoly K
  have hΩchar : Ω.charpoly = Polynomial.X ^ 2 := by
    simp [Ω]
  have hneq :
      (M + Xmat * Cmat).charpoly * Ω.charpoly ≠ M.charpoly * (Ω + Cmat * Xmat).charpoly := by
    rw [hMXCchar, hMchar, hCX, add_zero, hΩchar]
    intro h
    have h1 := congrArg (Polynomial.eval (1 : K)) h
    simp at h1
  refine ⟨M, Xmat, Ω, Cmat, hXinj, hXrank, hMX, hneq, ?_⟩
  rintro ⟨Q, hQ1, hQ2⟩
  apply hneq
  rw [hQ2, hQ1]
  ring

/-- **Sharpness counterexample for `M *ᵥ v = μ • v` in Brauer's theorem** over any field `K`:
on `Fin 3`, the nilpotent shift `M`, `v = ![1, 0, 0] ≠ 0`, `μ = 0`, and `q = ![0, 0, 1]` satisfy
`M *ᵥ v ≠ μ • v`, while `M + vecMulVec v q` is the `3`-cycle matrix with characteristic
polynomial `X ^ 3 - 1 ≠ X ^ 3`. -/
theorem brauer_sharpness_eigenvector_counterexample (K : Type*) [Field K] :
    ∃ (M : Matrix (Fin 3) (Fin 3) K) (v : Fin 3 → K) (μ : K) (q : Fin 3 → K),
      v ≠ 0 ∧ M *ᵥ v ≠ μ • v ∧
        (M + vecMulVec v q).charpoly * (Polynomial.X - Polynomial.C μ) ≠
          M.charpoly * (Polynomial.X - Polynomial.C (μ + v ⬝ᵥ q)) ∧
        ¬ ∃ Q : Polynomial K,
          M.charpoly = (Polynomial.X - Polynomial.C μ) * Q ∧
            (M + vecMulVec v q).charpoly = (Polynomial.X - Polynomial.C (μ + v ⬝ᵥ q)) * Q := by
  let M : Matrix (Fin 3) (Fin 3) K := of fun i j ↦ if i.val = j.val + 1 then 1 else 0
  let v : Fin 3 → K := ![1, 0, 0]
  let q : Fin 3 → K := ![0, 0, 1]
  have hv : v ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [v] at h0
  have hMv : M *ᵥ v ≠ (0 : K) • v := by
    intro h
    have h1 := congrFun h 1
    simp [M, v, mulVec, dotProduct] at h1
  have hdot : v ⬝ᵥ q = 0 := by
    simp [v, q, dotProduct, Fin.sum_univ_three]
  have hMvq : M + vecMulVec v q =
      of fun i j : Fin 3 ↦ if i.val = j.val + 1 ∨ (i = 0 ∧ j = 2) then (1 : K) else 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, v, q]
  have hneq : (M + vecMulVec v q).charpoly * (Polynomial.X - Polynomial.C (0 : K)) ≠
      M.charpoly * (Polynomial.X - Polynomial.C ((0 : K) + v ⬝ᵥ q)) := by
    rw [hMvq, cycleThree_charpoly K, shiftThree_charpoly K, hdot, add_zero]
    intro h
    have h1 := congrArg (Polynomial.eval (1 : K)) h
    simp at h1
  refine ⟨M, v, 0, q, hv, hMv, hneq, ?_⟩
  rintro ⟨Q, hQ1, hQ2⟩
  apply hneq
  rw [hQ2, hQ1]
  ring

/-- **Sharpness counterexample for `v ≠ 0` in Brauer's theorem** over any field `K`: for
`M = 0` on `Fin 3`, `v = 0`, `μ = 1`, and `q = ![1, 0, 0]`, the eigenvector equation
`M *ᵥ 0 = 1 • 0` holds trivially, yet `(X - C 1)` does not divide `M.charpoly = X ^ 3`. -/
theorem brauer_sharpness_ne_zero_counterexample (K : Type*) [Field K] :
    ∃ (M : Matrix (Fin 3) (Fin 3) K) (μ : K) (q : Fin 3 → K),
      M *ᵥ (0 : Fin 3 → K) = μ • (0 : Fin 3 → K) ∧
        ¬ ∃ Q : Polynomial K,
          M.charpoly = (Polynomial.X - Polynomial.C μ) * Q ∧
            (M + vecMulVec (0 : Fin 3 → K) q).charpoly =
              (Polynomial.X - Polynomial.C (μ + (0 : Fin 3 → K) ⬝ᵥ q)) * Q := by
  refine ⟨0, 1, ![1, 0, 0], by simp, ?_⟩
  rintro ⟨Q, hQ, -⟩
  have h1 := congrArg (Polynomial.eval (1 : K)) hQ
  simp at h1

end Witnesses

end Matrix
