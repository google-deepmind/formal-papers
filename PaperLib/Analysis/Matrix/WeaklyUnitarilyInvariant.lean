/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.SchurConcave
public import PaperLib.Analysis.Matrix.SymmetricGauge
public import PaperLib.Analysis.Matrix.ThompsonTriangle

import PaperLib.Analysis.Matrix.SymmetricNuclearDuality
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Analysis.Convex.PermutationOrbit
import TauCeti.Analysis.InnerProductSpace.SchurHorn
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Li–Tsing Characterization of Weakly Unitarily Invariant Norms and `Fin 2` Witnesses

For finite square matrices over `[RCLike 𝕜]` ($\mathbb{R}$ or $\mathbb{C}$), this module
establishes under standard Lean axioms:

1. **Li–Tsing forward and converse characterization**:
   - `Matrix.exists_isSchurConvex_norm_of_unitarilyConjugationInvariant`: every subadditive,
     $\mathbb{R}$-homogeneous, Hermitian-definite, unitarily conjugation-invariant functional on
     `Matrix (Fin n) (Fin n) 𝕜` induces a definite `TauCeti.IsSchurConvex` norm $\Phi$ on
     `Fin n → ℝ` agreeing with $N$ on eigenvalues of Hermitian matrices.
   - `Matrix.hermitianSchurSeminorm` and
     `Matrix.exists_unitarilyConjugationInvariant_of_isSchurConvex_norm`: conversely, every
     definite `TauCeti.IsSchurConvex` norm $\Phi$ on `Fin n → ℝ` induces a subadditive,
     $\mathbb{R}$-homogeneous, Hermitian-definite, unitarily conjugation-invariant functional
     `N_H A = Φ (eigenvalues₀ (realPart A))`.
2. **Complex circle-supremum extension**:
   - `Matrix.complexWeaklyUnitarilyInvariantSeminorm` and
     `Matrix.exists_complex_unitarilyConjugationInvariant_norm_of_isSchurConvex_norm`: extends any
     definite `TauCeti.IsSchurConvex` norm $\Phi$ on `Fin n → ℝ` to a definite, weakly unitarily
     invariant complex norm $N(A) = \sup_{\theta \in \mathbb{R}} N_H(\mathrm{Re}(e^{i\theta} A))$
     on `Matrix (Fin n) (Fin n) ℂ` agreeing with $\Phi$ on Hermitian spectra.
3. **Non-vacuity and strict separation witnesses on `Fin 2`**:
   - `Matrix.exists_not_abs_add_le_and_unitary_abs_add_le_fin_two`: explicit noncommuting
     `Fin 2` witness where $|A + B| \le |A| + |B|$ fails in the Loewner order while Thompson's
     unitary inequality $|A + B| \le U |A| U^* + V |B| V^*$ holds.
   - `Seminorm.IsSymmetricGauge.exists_quotientGauge_self_lt_fin_two`: explicit `Fin 2` $\ell^1$
     witness where $(f \div f)(x) = 1 < 2 = f(x)$.

## Main declarations

* `Matrix.exists_isSchurConvex_norm_of_unitarilyConjugationInvariant`: forward Li–Tsing reduction
  to Schur-convex norms on Hermitian spectra.
* `Matrix.hermitianSchurSeminorm`, `Matrix.hermitianSchurSeminorm_def`,
  `Matrix.hermitianSchurSeminorm_apply`, `Matrix.hermitianSchurSeminorm_of_isHermitian`,
  `Matrix.hermitianSchurSeminorm_conj_unitary`,
  `Matrix.exists_unitarilyConjugationInvariant_of_isSchurConvex_norm`: Hermitian real-part Schur
  seminorm and converse Li–Tsing theorem over `[RCLike 𝕜]`.
* `Matrix.complexWeaklyUnitarilyInvariantSeminorm`,
  `Matrix.complexWeaklyUnitarilyInvariantSeminorm_def`,
  `Matrix.complexWeaklyUnitarilyInvariantSeminorm_apply`,
  `Matrix.complexWeaklyUnitarilyInvariantSeminorm_of_isHermitian`,
  `Matrix.exists_complex_unitarilyConjugationInvariant_norm_of_isSchurConvex_norm`: circle-supremum
  extension to complex weakly unitarily invariant norms.
* `Matrix.exists_not_abs_add_le_and_unitary_abs_add_le_fin_two`,
  `Seminorm.IsSymmetricGauge.exists_quotientGauge_self_lt_fin_two`: explicit `Fin 2` non-vacuity
  and strict separation witnesses.

## References

* H. A. Issa, B. Mourad, H. Abbas, *New applications to combinatorics and invariant matrix norms
  of an integral representation of natural powers of the numerical values*, arXiv:2106.03810
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Function Module InnerProductSpace
open scoped BigOperators MatrixOrder ComplexOrder

namespace Matrix

/-! ### 1. Li–Tsing Characterization of Weakly Unitarily Invariant Norms -/

section LiTsing

private lemma isHermitian_diagonal_ofReal {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (x : Fin n → ℝ) :
    (diagonal (fun i : Fin n ↦ (x i : 𝕜))).IsHermitian := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij, hij.symm]

private lemma permMatrix_mul_diagonal_mul_conjTranspose {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    σ.permMatrix 𝕜 * diagonal (fun i : Fin n ↦ (x i : 𝕜)) * (σ.permMatrix 𝕜)ᴴ =
      diagonal (fun i : Fin n ↦ ((x ∘ σ) i : 𝕜)) := by
  ext i j
  simp only [Equiv.Perm.permMatrix, Matrix.mul_apply, conjTranspose_permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  rw [Finset.sum_eq_single (σ i) (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij]

private lemma eigenvalues₀_real_smul_perm {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {H : Matrix (Fin n) (Fin n) 𝕜} (hH : H.IsHermitian) (c : ℝ)
    (hcH : (c • H).IsHermitian) :
    ∃ σ : Equiv.Perm (Fin (Fintype.card (Fin n))),
      hcH.eigenvalues₀ = (c • hH.eigenvalues₀) ∘ σ := by
  let T_H := H.toEuclideanLin
  let T_cH := (c • H).toEuclideanLin
  have hT_H : T_H.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hH
  have hT_cH : T_cH.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hcH
  let b := hT_H.eigenvectorBasis finrank_euclideanSpace
  let μ : Fin (Fintype.card (Fin n)) → ℝ := c • hH.eigenvalues₀
  let σ : Equiv.Perm (Fin (Fintype.card (Fin n))) := Tuple.sortDesc μ
  have hb_eig : ∀ i : Fin (Fintype.card (Fin n)),
      T_cH (b (σ i)) = ((μ ∘ σ) i : 𝕜) • b (σ i) := fun i ↦ by
    have heig0 : T_H (b (σ i)) = (hH.eigenvalues₀ (σ i) : 𝕜) • b (σ i) :=
      hT_H.apply_eigenvectorBasis finrank_euclideanSpace (σ i)
    have hTcH_eq : T_cH = (c : 𝕜) • T_H := by
      apply LinearMap.ext; intro x; apply WithLp.ofLp_injective 2; ext j
      change ((c • H) *ᵥ x.ofLp) j = (c : 𝕜) * (H *ᵥ x.ofLp) j
      simp only [mulVec, dotProduct]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.smul_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜) c (H j k), smul_eq_mul,
        mul_assoc]
    rw [hTcH_eq, LinearMap.smul_apply, heig0, smul_smul, ← RCLike.ofReal_mul]; rfl
  exact ⟨σ, hT_cH.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace (b.reindex σ.symm).toBasis
    (Tuple.antitone_sortDesc μ)
    (fun i ↦ by
      simpa only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.reindex_apply, Equiv.symm_symm]
        using hb_eig i)⟩

private lemma eq_zero_of_comp_finCongr_eq_zero {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {H : Matrix (Fin n) (Fin n) 𝕜} (hH : H.IsHermitian)
    (h0 : hH.eigenvalues₀ ∘ finCongr (Fintype.card_fin n).symm = 0) : H = 0 := by
  have heig0 : hH.eigenvalues₀ = 0 := funext fun k ↦ by
    have hk := Equiv.apply_symm_apply (finCongr (Fintype.card_fin n).symm) k
    rw [← hk]; exact congrFun h0 ((finCongr (Fintype.card_fin n).symm).symm k)
  refine hH.eigenvalues_eq_zero_iff.mp (funext fun i ↦ ?_)
  rw [Matrix.IsHermitian.eigenvalues, heig0]; rfl

private lemma phi_realPart_real_smul {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (Φ : Seminorm ℝ (Fin n → ℝ)) (hΦ_schur : TauCeti.IsSchurConvex Φ)
    (c : ℝ) (A : Matrix (Fin n) (Fin n) 𝕜) :
    Φ ((isHermitian_half_add_conjTranspose (c • A)).eigenvalues₀ ∘
        finCongr (Fintype.card_fin n).symm) =
      |c| * Φ ((isHermitian_half_add_conjTranspose A).eigenvalues₀ ∘
        finCongr (Fintype.card_fin n).symm) := by
  have hsm : (1 / 2 : ℝ) • (c • A + (c • A)ᴴ) = c • ((1 / 2 : ℝ) • (A + Aᴴ)) := by
    simp only [conjTranspose_smul, star_trivial, smul_add, smul_comm c (1 / 2 : ℝ)]
  have hcH : (c • ((1 / 2 : ℝ) • (A + Aᴴ))).IsHermitian := by
    rw [← hsm]; exact isHermitian_half_add_conjTranspose (c • A)
  have heig_congr :
      (isHermitian_half_add_conjTranspose (c • A)).eigenvalues₀ = hcH.eigenvalues₀ := by
    have hT : ((1 / 2 : ℝ) • (c • A + (c • A)ᴴ)).toEuclideanLin =
        (c • ((1 / 2 : ℝ) • (A + Aᴴ))).toEuclideanLin := by rw [hsm]
    rw [Matrix.IsHermitian.eigenvalues₀, Matrix.IsHermitian.eigenvalues₀]
    exact LinearMap.IsSymmetric.eigenvalues_congr hT
      (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_half_add_conjTranspose (c • A)))
      (isSymmetric_toEuclideanLin_iff.mpr hcH) finrank_euclideanSpace
  obtain ⟨σ, hσ⟩ := eigenvalues₀_real_smul_perm (isHermitian_half_add_conjTranspose A) c hcH
  let eC : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  let τ : Equiv.Perm (Fin n) := eC.trans (σ.trans eC.symm)
  have hcomp : ((isHermitian_half_add_conjTranspose (c • A)).eigenvalues₀ ∘ eC) =
      (c • ((isHermitian_half_add_conjTranspose A).eigenvalues₀ ∘ eC)) ∘ τ := by
    ext k; simp [heig_congr, hσ, τ, eC]
  have hperm := hΦ_schur.isPermInvariant
  rw [TauCeti.isPermInvariant_iff] at hperm
  rw [hcomp, hperm, map_smul_eq_mul, Real.norm_eq_abs]

private lemma sSup_image_mul_of_nonneg' {c : ℝ} (hc : 0 ≤ c) (S : Set ℝ) :
    sSup ((c * ·) '' S) = c * sSup S := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have himg : ((0 : ℝ) * ·) '' S = {0} := by
        ext z; simp only [Set.mem_image, zero_mul, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨x, hx, h.symm⟩⟩
      rw [himg, csSup_singleton, zero_mul]
  · rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · by_cases hbdd : BddAbove S
      · obtain ⟨M, hM⟩ := hbdd
        have hbdd' : BddAbove ((c * ·) '' S) := ⟨c * M, by
          rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonneg_left (hM hx) hc_pos.le⟩
        refine le_antisymm (csSup_le (hne.image _) ?_) ?_
        · rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonneg_left (le_csSup ⟨M, hM⟩ hx) hc_pos.le
        · rw [← le_div_iff₀' hc_pos]; refine csSup_le hne fun x hx ↦ ?_
          rw [le_div_iff₀' hc_pos]; exact le_csSup hbdd' ⟨x, hx, rfl⟩
      · have hnbdd' : ¬ BddAbove ((c * ·) '' S) := by
          rintro ⟨M, hM⟩; apply hbdd; refine ⟨M / c, fun x hx ↦ ?_⟩
          rw [le_div_iff₀ hc_pos, mul_comm]; exact hM ⟨x, hx, rfl⟩
        rw [Real.sSup_of_not_bddAbove hnbdd', Real.sSup_of_not_bddAbove hbdd, mul_zero]

/-- **Li–Tsing forward characterization**: every subadditive, `ℝ`-homogeneous, Hermitian-definite,
unitarily conjugation-invariant functional `N` on `Matrix (Fin n) (Fin n) 𝕜` induces a
`TauCeti.IsSchurConvex` norm `Φ x = N (diagonal (fun i ↦ (x i : 𝕜)))` on `Fin n → ℝ` such that
`N A = Φ (hA.eigenvalues₀ ∘ finCongr (Fintype.card_fin n).symm)` for every Hermitian `A`. -/
theorem exists_isSchurConvex_norm_of_unitarilyConjugationInvariant
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (N : Matrix (Fin n) (Fin n) 𝕜 → ℝ)
    (h_add : ∀ A B : Matrix (Fin n) (Fin n) 𝕜, N (A + B) ≤ N A + N B)
    (h_smul : ∀ (c : ℝ) (A : Matrix (Fin n) (Fin n) 𝕜), N (c • A) = |c| * N A)
    (h_def : ∀ ⦃A : Matrix (Fin n) (Fin n) 𝕜⦄, A.IsHermitian → N A = 0 → A = 0)
    (h_inv : ∀ (U : unitaryGroup (Fin n) 𝕜) (A : Matrix (Fin n) (Fin n) 𝕜),
      N ((U : Matrix (Fin n) (Fin n) 𝕜) * A * (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ) = N A) :
    ∃ Φ : Seminorm ℝ (Fin n → ℝ),
      (∀ x : Fin n → ℝ, Φ x = 0 → x = 0) ∧
      TauCeti.IsSchurConvex Φ ∧
      ∀ ⦃A : Matrix (Fin n) (Fin n) 𝕜⦄ (hA : A.IsHermitian),
        N A = Φ (hA.eigenvalues₀ ∘ finCongr (Fintype.card_fin n).symm) := by
  let Φ : Seminorm ℝ (Fin n → ℝ) :=
    { toFun := fun x ↦ N (diagonal (fun i ↦ (x i : 𝕜)))
      map_zero' := by
        have h0 : diagonal (fun _ : Fin n ↦ ((0 : ℝ) : 𝕜)) = 0 := by ext i j; simp
        change N (diagonal (fun _ : Fin n ↦ ((0 : ℝ) : 𝕜))) = 0
        rw [h0, ← zero_smul ℝ (0 : Matrix (Fin n) (Fin n) 𝕜), h_smul, abs_zero, zero_mul]
      add_le' := fun x y ↦ by
        have hadd : diagonal (fun i : Fin n ↦ ((x + y) i : 𝕜)) =
            diagonal (fun i : Fin n ↦ (x i : 𝕜)) + diagonal (fun i : Fin n ↦ (y i : 𝕜)) := by
          ext i j
          rcases eq_or_ne i j with rfl | hij
          · simp
          · simp [hij]
        rw [hadd]; exact h_add _ _
      neg' := fun x ↦ by
        have hneg : diagonal (fun i : Fin n ↦ ((-x) i : 𝕜)) =
            (-1 : ℝ) • diagonal (fun i : Fin n ↦ (x i : 𝕜)) := by
          ext i j
          rcases eq_or_ne i j with rfl | hij
          · simp
          · simp [hij]
        rw [hneg, h_smul, abs_neg, abs_one, one_mul]
      smul' := fun c x ↦ by
        have hsm : diagonal (fun i : Fin n ↦ ((c • x) i : 𝕜)) =
            c • diagonal (fun i : Fin n ↦ (x i : 𝕜)) := by
          ext i j
          rcases eq_or_ne i j with rfl | hij
          · simp
          · simp [hij]
        rw [hsm, h_smul, Real.norm_eq_abs] }
  have hΦ_def : ∀ x : Fin n → ℝ, Φ x = 0 → x = 0 := fun x hx ↦ by
    have hdiag0 : diagonal (fun i : Fin n ↦ (x i : 𝕜)) = 0 :=
      h_def (isHermitian_diagonal_ofReal x) hx
    ext i; exact by simpa using congrFun (congrFun hdiag0 i) i
  have hΦ_perm : TauCeti.IsPermInvariant Φ := by
    rw [TauCeti.isPermInvariant_iff]; intro x σ
    change N (diagonal (fun i : Fin n ↦ ((x ∘ σ) i : 𝕜))) =
      N (diagonal (fun i : Fin n ↦ (x i : 𝕜)))
    rw [← permMatrix_mul_diagonal_mul_conjTranspose σ x]
    let P : unitaryGroup (Fin n) 𝕜 := ⟨σ.permMatrix 𝕜, by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_permMatrix,
        ← permMatrix_mul, inv_mul_cancel, permMatrix_one]⟩
    exact h_inv P _
  have hΦ_schur : TauCeti.IsSchurConvex Φ :=
    TauCeti.isSchurConvex_iff_isSchurConvexOn_univ.mpr <|
      Φ.convexOn.isSchurConvexOn_of_isPermInvariantOn TauCeti.isSymmetricSet_univ
        (hΦ_perm.isPermInvariantOn Set.univ)
  refine ⟨Φ, hΦ_def, hΦ_schur, fun A hA ↦ ?_⟩
  have hspec : A = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) 𝕜) *
      diagonal (fun i : Fin n ↦ (hA.eigenvalues i : 𝕜)) *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hA.spectral_theorem
  have hNA : N A = Φ hA.eigenvalues := by
    conv_lhs => rw [hspec]
    exact h_inv hA.eigenvectorUnitary (diagonal (fun i : Fin n ↦ (hA.eigenvalues i : 𝕜)))
  let τ : Equiv.Perm (Fin n) := (finCongr (Fintype.card_fin n).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) :
      Fin (Fintype.card (Fin n)) ≃ Fin n)
  have heig :
      hA.eigenvalues = (hA.eigenvalues₀ ∘ finCongr (Fintype.card_fin n).symm) ∘ τ.symm := by
    ext i; simp [τ, Matrix.IsHermitian.eigenvalues]
  rw [TauCeti.isPermInvariant_iff] at hΦ_perm; rw [hNA, heig, hΦ_perm]

/-- The Hermitian-part Schur seminorm `N_H A` sending `A` to `Φ` evaluated at the nonincreasingly
ordered eigenvalues of `realPart A`. -/
@[expose]
def hermitianSchurSeminorm {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (Φ : Seminorm ℝ (Fin n → ℝ)) (hΦ_schur : TauCeti.IsSchurConvex Φ) :
    Seminorm ℝ (Matrix (Fin n) (Fin n) 𝕜) where
  toFun A := Φ ((isHermitian_half_add_conjTranspose A).eigenvalues₀ ∘
    finCongr (Fintype.card_fin n).symm)
  map_zero' := by
    have h0 : (isHermitian_half_add_conjTranspose (0 : Matrix (Fin n) (Fin n) 𝕜)).eigenvalues₀ =
        0 := by
      ext k
      have hz : (1 / 2 : ℝ) • ((0 : Matrix (Fin n) (Fin n) 𝕜) + 0ᴴ) = 0 := by simp
      have hspec := congrFun ((isHermitian_half_add_conjTranspose
        (0 : Matrix (Fin n) (Fin n) 𝕜)).eigenvalues_eq_zero_iff.mpr hz)
        ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) :
          Fin (Fintype.card (Fin n)) ≃ Fin n) k)
      simpa [Matrix.IsHermitian.eigenvalues] using hspec
    rw [h0]; change Φ 0 = 0; exact map_zero Φ
  add_le' A B := by
    set H_A : Matrix (Fin n) (Fin n) 𝕜 := (1 / 2 : ℝ) • (A + Aᴴ)
    set H_B : Matrix (Fin n) (Fin n) 𝕜 := (1 / 2 : ℝ) • (B + Bᴴ)
    set H_C : Matrix (Fin n) (Fin n) 𝕜 := (1 / 2 : ℝ) • ((A + B) + (A + B)ᴴ)
    have hA : H_A.IsHermitian := isHermitian_half_add_conjTranspose A
    have hB : H_B.IsHermitian := isHermitian_half_add_conjTranspose B
    have hC : H_C.IsHermitian := isHermitian_half_add_conjTranspose (A + B)
    have hC_eq : H_C = H_A + H_B := by
      simp only [H_C, H_A, H_B, conjTranspose_add, smul_add]; abel
    have hn : finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) = Fintype.card (Fin n) :=
      finrank_euclideanSpace
    have hT_C : H_C.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hC
    let e := (hT_C.eigenvectorBasis hn).reindex (finCongr (Fintype.card_fin n))
    let eC : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
    let d_A : Fin n → ℝ := fun k ↦ RCLike.re ⟪H_A.toEuclideanLin (e k), e k⟫_𝕜
    let d_B : Fin n → ℝ := fun k ↦ RCLike.re ⟪H_B.toEuclideanLin (e k), e k⟫_𝕜
    have heig_C : hC.eigenvalues₀ ∘ eC = d_A + d_B := by
      ext k
      have heig_k : RCLike.re ⟪H_C.toEuclideanLin (e k), e k⟫_𝕜 = hC.eigenvalues₀ (eC k) := by
        have h1 : H_C.toEuclideanLin (e k) = (hC.eigenvalues₀ (eC k) : 𝕜) • e k := by
          simp [e, eC, Matrix.IsHermitian.eigenvalues₀]
        have hnorm1 : ⟪e k, e k⟫_𝕜 = 1 :=
          (orthonormal_iff_ite.mp e.orthonormal k k).trans
            (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
        rw [h1, inner_smul_left, hnorm1, mul_one, RCLike.conj_ofReal, RCLike.ofReal_re]
      have hlin_C : H_C.toEuclideanLin = H_A.toEuclideanLin + H_B.toEuclideanLin := by
        apply LinearMap.ext; intro x; apply WithLp.ofLp_injective 2; ext i
        simp [hC_eq, toEuclideanLin, toLpLin_apply]
      rw [Function.comp_apply, ← heig_k, hlin_C, LinearMap.add_apply, inner_add_left, map_add]; rfl
    have hperm := hΦ_schur.isPermInvariant
    rw [TauCeti.isPermInvariant_iff] at hperm
    have hsublevel (w : Fin n → ℝ) (hw : Antitone w) (d : Fin n → ℝ)
        (hd : d ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) ↦ w ∘ σ)) : Φ d ≤ Φ w := by
      have hmaj : TauCeti.MajorizedBy d w := by
        rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq,
          TauCeti.weaklySubmajorizedBy_def]
        have hrado := (TauCeti.mem_convexHull_range_comp_perm_iff hw).mp hd
        refine ⟨fun k ↦ ?_, hrado.2⟩
        rw [TauCeti.decSort_eq_self_of_antitone hw, TauCeti.decSort_eq_comp_sortDesc]
        exact hrado.1 k
      have hconv : Convex ℝ {z : Fin n → ℝ | Φ z ≤ Φ w} := by
        simpa using Φ.convexOn.convex_le (Φ w)
      have hsymm : TauCeti.IsSymmetricSet {z : Fin n → ℝ | Φ z ≤ Φ w} := by
        rw [TauCeti.isSymmetricSet_iff]
        intro z hz σ; rw [Set.mem_ofPred_eq] at hz ⊢; rw [hperm z σ]; exact hz
      exact hmaj.mem_of_convex_of_isSymmetricSet hconv hsymm (by simp)
    have hmem_hull {M : Matrix (Fin n) (Fin n) 𝕜} (hM : M.IsHermitian) :
        (fun k : Fin n ↦ RCLike.re ⟪M.toEuclideanLin (e k), e k⟫_𝕜) ∈
          convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) ↦ (hM.eigenvalues₀ ∘ eC) ∘ σ) := by
      let hTM := isSymmetric_toEuclideanLin_iff.mpr hM
      have hmem := hTM.re_inner_apply_self_mem_convexHull_eigenvalues_comp_perm hn (e.reindex eC)
      have heq_eig : hTM.eigenvalues hn = hM.eigenvalues₀ := rfl
      rw [heq_eig] at hmem
      have himage : LinearMap.funLeft ℝ ℝ eC ''
          Set.range (fun σ : Equiv.Perm (Fin (Fintype.card (Fin n))) ↦ hM.eigenvalues₀ ∘ σ) ⊆
          Set.range (fun σ : Equiv.Perm (Fin n) ↦ (hM.eigenvalues₀ ∘ eC) ∘ σ) := by
        rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩; exact ⟨eC.symm.permCongr σ, by ext k; simp [eC]⟩
      have himg : LinearMap.funLeft ℝ ℝ eC
          (fun k ↦ RCLike.re ⟪M.toEuclideanLin ((e.reindex eC) k), (e.reindex eC) k⟫_𝕜) ∈
          convexHull ℝ (LinearMap.funLeft ℝ ℝ eC '' Set.range
            (fun σ : Equiv.Perm (Fin (Fintype.card (Fin n))) ↦ hM.eigenvalues₀ ∘ σ)) := by
        rw [← LinearMap.image_convexHull]; exact ⟨_, hmem, rfl⟩
      convert convexHull_mono himage himg using 1; ext k; simp [eC]
    have hd_A : Φ d_A ≤ Φ (hA.eigenvalues₀ ∘ eC) :=
      hsublevel _ (fun i j hij ↦ hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hij))
        d_A (hmem_hull hA)
    have hd_B : Φ d_B ≤ Φ (hB.eigenvalues₀ ∘ eC) :=
      hsublevel _ (fun i j hij ↦ hB.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hij))
        d_B (hmem_hull hB)
    calc Φ (hC.eigenvalues₀ ∘ eC) = Φ (d_A + d_B) := by rw [heig_C]
      _ ≤ Φ d_A + Φ d_B := map_add_le_add Φ d_A d_B
      _ ≤ Φ (hA.eigenvalues₀ ∘ eC) + Φ (hB.eigenvalues₀ ∘ eC) := add_le_add hd_A hd_B
  neg' A := by
    have hneg : -A = (-1 : ℝ) • A := by simp
    rw [hneg, phi_realPart_real_smul Φ hΦ_schur (-1 : ℝ) A, abs_neg, abs_one, one_mul]
  smul' c A := by rw [phi_realPart_real_smul Φ hΦ_schur c A, Real.norm_eq_abs]

/-- Unapplied function expansion of `Matrix.hermitianSchurSeminorm`. -/
theorem hermitianSchurSeminorm_def {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (Φ : Seminorm ℝ (Fin n → ℝ)) (hΦ_schur : TauCeti.IsSchurConvex Φ) :
    ⇑(hermitianSchurSeminorm (𝕜 := 𝕜) Φ hΦ_schur) =
      fun A ↦ Φ ((isHermitian_half_add_conjTranspose A).eigenvalues₀ ∘
        finCongr (Fintype.card_fin n).symm) := rfl

/-- Evaluation of `Matrix.hermitianSchurSeminorm` at `A`. -/
@[simp, grind =]
theorem hermitianSchurSeminorm_apply {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (Φ : Seminorm ℝ (Fin n → ℝ)) (hΦ_schur : TauCeti.IsSchurConvex Φ)
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    hermitianSchurSeminorm Φ hΦ_schur A =
      Φ ((isHermitian_half_add_conjTranspose A).eigenvalues₀ ∘
        finCongr (Fintype.card_fin n).symm) := rfl

/-- On a Hermitian matrix `A`, `Matrix.hermitianSchurSeminorm Φ hΦ_schur A` agrees with `Φ`
evaluated at the nonincreasingly ordered eigenvalues `hA.eigenvalues₀` of `A`. -/
theorem hermitianSchurSeminorm_of_isHermitian {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (Φ : Seminorm ℝ (Fin n → ℝ)) (hΦ_schur : TauCeti.IsSchurConvex Φ)
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) :
    hermitianSchurSeminorm Φ hΦ_schur A =
      Φ (hA.eigenvalues₀ ∘ finCongr (Fintype.card_fin n).symm) := by
  rw [hermitianSchurSeminorm_apply]
  have hT : ((1 / 2 : ℝ) • (A + Aᴴ)).toEuclideanLin = A.toEuclideanLin :=
    congrArg Matrix.toEuclideanLin hA.realPart_eq
  have heig : (isHermitian_half_add_conjTranspose A).eigenvalues₀ = hA.eigenvalues₀ := by
    rw [Matrix.IsHermitian.eigenvalues₀, Matrix.IsHermitian.eigenvalues₀]
    exact LinearMap.IsSymmetric.eigenvalues_congr hT
      (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_half_add_conjTranspose A))
      (isSymmetric_toEuclideanLin_iff.mpr hA) finrank_euclideanSpace
  rw [heig]

/-- `Matrix.hermitianSchurSeminorm` is invariant under unitary conjugation `A ↦ U * A * Uᴴ`. -/
theorem hermitianSchurSeminorm_conj_unitary {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (Φ : Seminorm ℝ (Fin n → ℝ)) (hΦ_schur : TauCeti.IsSchurConvex Φ)
    (U : unitaryGroup (Fin n) 𝕜) (A : Matrix (Fin n) (Fin n) 𝕜) :
    hermitianSchurSeminorm Φ hΦ_schur
        ((U : Matrix (Fin n) (Fin n) 𝕜) * A * (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ) =
      hermitianSchurSeminorm Φ hΦ_schur A := by
  simp only [hermitianSchurSeminorm_apply]
  have hconj :
      (1 / 2 : ℝ) • ((U : Matrix (Fin n) (Fin n) 𝕜) * A * (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ +
        ((U : Matrix (Fin n) (Fin n) 𝕜) * A * (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ)ᴴ) =
      (U : Matrix (Fin n) (Fin n) 𝕜) * ((1 / 2 : ℝ) • (A + Aᴴ)) *
        (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
    simpa [realPart_def] using realPart_conj_unitary U A
  have hUHU : ((U : Matrix (Fin n) (Fin n) 𝕜) * ((1 / 2 : ℝ) • (A + Aᴴ)) *
      (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ).IsHermitian := by
    rw [← hconj]; exact isHermitian_half_add_conjTranspose _
  have hT : ((1 / 2 : ℝ) • ((U : Matrix (Fin n) (Fin n) 𝕜) * A *
      (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ +
      ((U : Matrix (Fin n) (Fin n) 𝕜) * A * (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ)ᴴ)).toEuclideanLin =
      ((U : Matrix (Fin n) (Fin n) 𝕜) * ((1 / 2 : ℝ) • (A + Aᴴ)) *
        (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ).toEuclideanLin := by rw [hconj]
  have heig :
      (isHermitian_half_add_conjTranspose
        ((U : Matrix (Fin n) (Fin n) 𝕜) * A * (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ)).eigenvalues₀ =
      hUHU.eigenvalues₀ := by
    rw [Matrix.IsHermitian.eigenvalues₀, Matrix.IsHermitian.eigenvalues₀]
    exact LinearMap.IsSymmetric.eigenvalues_congr hT _
      (isSymmetric_toEuclideanLin_iff.mpr hUHU) finrank_euclideanSpace
  rw [heig, (isHermitian_half_add_conjTranspose A).eigenvalues₀_mul_mul_star U.property hUHU]

/-- **Li–Tsing converse characterization**: every Schur-convex norm `Φ` on `Fin n → ℝ` induces a
subadditive, `ℝ`-homogeneous, Hermitian-definite, unitarily conjugation-invariant functional `N` on
`Matrix (Fin n) (Fin n) 𝕜` with
`N A = Φ (hA.eigenvalues₀ ∘ finCongr (Fintype.card_fin n).symm)` for every Hermitian `A`. -/
theorem exists_unitarilyConjugationInvariant_of_isSchurConvex_norm
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (Φ : Seminorm ℝ (Fin n → ℝ))
    (hΦ_def : ∀ x : Fin n → ℝ, Φ x = 0 → x = 0)
    (hΦ_schur : TauCeti.IsSchurConvex Φ) :
    ∃ N : Matrix (Fin n) (Fin n) 𝕜 → ℝ,
      (∀ A B : Matrix (Fin n) (Fin n) 𝕜, N (A + B) ≤ N A + N B) ∧
      (∀ (c : ℝ) (A : Matrix (Fin n) (Fin n) 𝕜), N (c • A) = |c| * N A) ∧
      (∀ ⦃A : Matrix (Fin n) (Fin n) 𝕜⦄, A.IsHermitian → N A = 0 → A = 0) ∧
      (∀ (U : unitaryGroup (Fin n) 𝕜) (A : Matrix (Fin n) (Fin n) 𝕜),
        N ((U : Matrix (Fin n) (Fin n) 𝕜) * A * (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ) = N A) ∧
      (∀ ⦃A : Matrix (Fin n) (Fin n) 𝕜⦄ (hA : A.IsHermitian),
        N A = Φ (hA.eigenvalues₀ ∘ finCongr (Fintype.card_fin n).symm)) := by
  let N := hermitianSchurSeminorm (𝕜 := 𝕜) Φ hΦ_schur
  refine ⟨N, fun A B ↦ map_add_le_add N A B, fun c A ↦ by rw [map_smul_eq_mul, Real.norm_eq_abs],
    fun A hA hNA ↦ ?_, fun U A ↦ hermitianSchurSeminorm_conj_unitary Φ hΦ_schur U A,
    fun A hA ↦ hermitianSchurSeminorm_of_isHermitian Φ hΦ_schur hA⟩
  rw [hermitianSchurSeminorm_of_isHermitian Φ hΦ_schur hA] at hNA
  exact eq_zero_of_comp_finCongr_eq_zero hA (hΦ_def _ hNA)

private lemma realPart_complex_exp_mul_I_smul {n : ℕ} (θ : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    realPart (Complex.exp (Complex.I * θ) • A) =
      Real.cos θ • realPart A - Real.sin θ • realPart ((-Complex.I) • A) := by
  have hexp : Complex.exp (Complex.I * θ) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    simpa [mul_comm] using Complex.exp_mul_I θ
  ext i j
  simp only [realPart_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.conjTranspose_apply, hexp, Complex.real_smul, smul_eq_mul, star_add, star_mul,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_I, star_neg]
  ring

private lemma bddAbove_complex_circle_hermitianSchur {n : ℕ}
    (Φ : Seminorm ℝ (Fin n → ℝ)) (hΦ_schur : TauCeti.IsSchurConvex Φ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    BddAbove (Set.range fun θ : ℝ ↦
      hermitianSchurSeminorm Φ hΦ_schur (realPart (Complex.exp (Complex.I * θ) • A))) := by
  let N_H := hermitianSchurSeminorm (𝕜 := ℂ) Φ hΦ_schur
  refine ⟨N_H (realPart A) + N_H (realPart ((-Complex.I) • A)), ?_⟩
  rintro _ ⟨θ, rfl⟩
  change N_H (realPart (Complex.exp (Complex.I * θ) • A)) ≤
    N_H (realPart A) + N_H (realPart ((-Complex.I) • A))
  rw [realPart_complex_exp_mul_I_smul θ A, sub_eq_add_neg, ← neg_smul]
  calc N_H (Real.cos θ • realPart A + (-Real.sin θ) • realPart ((-Complex.I) • A))
      ≤ N_H (Real.cos θ • realPart A) + N_H ((-Real.sin θ) • realPart ((-Complex.I) • A)) :=
          map_add_le_add N_H _ _
    _ = |Real.cos θ| * N_H (realPart A) + |Real.sin θ| * N_H (realPart ((-Complex.I) • A)) := by
          simp [map_smul_eq_mul]
    _ ≤ 1 * N_H (realPart A) + 1 * N_H (realPart ((-Complex.I) • A)) := by
          gcongr
          · exact Real.abs_cos_le_one θ
          · exact Real.abs_sin_le_one θ
    _ = N_H (realPart A) + N_H (realPart ((-Complex.I) • A)) := by rw [one_mul, one_mul]

/-- The complex circle-supremum weakly unitarily invariant seminorm
`N A = sup_{θ : ℝ} N_H (realPart (exp(i θ) • A))` extending a Schur-convex seminorm `Φ` on
`Fin n → ℝ` to `Matrix (Fin n) (Fin n) ℂ`. -/
@[expose]
def complexWeaklyUnitarilyInvariantSeminorm {n : ℕ}
    (Φ : Seminorm ℝ (Fin n → ℝ)) (hΦ_schur : TauCeti.IsSchurConvex Φ) :
    Seminorm ℂ (Matrix (Fin n) (Fin n) ℂ) where
  toFun A := sSup (Set.range fun θ : ℝ ↦
    hermitianSchurSeminorm Φ hΦ_schur (realPart (Complex.exp (Complex.I * θ) • A)))
  map_zero' := by
    have hzero : (Set.range fun θ : ℝ ↦ hermitianSchurSeminorm Φ hΦ_schur
        (realPart (Complex.exp (Complex.I * θ) • (0 : Matrix (Fin n) (Fin n) ℂ)))) = {0} := by
      ext z; simp only [smul_zero, realPart_zero, map_zero, Set.mem_range, exists_const,
        Set.mem_singleton_iff, eq_comm]
    rw [hzero, csSup_singleton]
  add_le' A B := by
    let N_H := hermitianSchurSeminorm (𝕜 := ℂ) Φ hΦ_schur
    refine ciSup_le fun θ ↦ ?_; rw [smul_add, realPart_add]
    exact (map_add_le_add N_H _ _).trans (add_le_add
      (le_ciSup (bddAbove_complex_circle_hermitianSchur Φ hΦ_schur A) θ)
      (le_ciSup (bddAbove_complex_circle_hermitianSchur Φ hΦ_schur B) θ))
  neg' A := by
    congr 1; ext z; simp only [Set.mem_range, smul_neg]
    have hneg : ∀ θ : ℝ, realPart (-(Complex.exp (Complex.I * θ) • A)) =
        -realPart (Complex.exp (Complex.I * θ) • A) := fun θ ↦ by
      rw [← neg_one_smul ℝ, realPart_smul, neg_one_smul]
    simp only [hneg, map_neg_eq_map]
  smul' c A := by
    let N_H := hermitianSchurSeminorm (𝕜 := ℂ) Φ hΦ_schur
    rcases eq_or_ne c 0 with rfl | hc
    · have hzero : (Set.range fun θ : ℝ ↦
          N_H (realPart (Complex.exp (Complex.I * θ) • ((0 : ℂ) • A)))) = {0} := by
        ext z; simp only [zero_smul, smul_zero, realPart_zero, map_zero, Set.mem_range,
          exists_const, Set.mem_singleton_iff, eq_comm]
      rw [hzero, csSup_singleton, norm_zero, zero_mul]
    · have hnorm_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      let u : Circle := ⟨c / ‖c‖, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
          div_self hnorm_pos.ne'])⟩
      obtain ⟨φ, hφ⟩ := Circle.exp_surjective u
      have hc_eq : c = (‖c‖ : ℂ) * Complex.exp (Complex.I * φ) := by
        have h1 : (Circle.exp φ : ℂ) = c / ‖c‖ := congrArg Subtype.val hφ
        rw [Circle.coe_exp, mul_comm (φ : ℂ) Complex.I] at h1
        rw [h1, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')]
      have hterm : ∀ θ : ℝ,
          N_H (realPart (Complex.exp (Complex.I * θ) • (c • A))) =
            ‖c‖ * N_H (realPart (Complex.exp (Complex.I * ((θ + φ : ℝ) : ℂ)) • A)) := fun θ ↦ by
        have hexp_mul : Complex.exp (Complex.I * θ) * c =
            (‖c‖ : ℂ) * Complex.exp (Complex.I * ((θ + φ : ℝ) : ℂ)) := by
          conv_lhs => rw [hc_eq]
          push_cast; rw [mul_left_comm, ← Complex.exp_add, mul_add]
        have hsm : ((‖c‖ : ℂ) * Complex.exp (Complex.I * ((θ + φ : ℝ) : ℂ))) • A =
            ‖c‖ • (Complex.exp (Complex.I * ((θ + φ : ℝ) : ℂ)) • A) := by
          ext i j; simp [Complex.real_smul, mul_assoc]
        have hmat : realPart (Complex.exp (Complex.I * θ) • (c • A)) =
            ‖c‖ • realPart (Complex.exp (Complex.I * ((θ + φ : ℝ) : ℂ)) • A) := by
          rw [smul_smul, hexp_mul, hsm, realPart_smul]
        rw [hmat, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hnorm_pos.le]
      have hset : (Set.range fun θ : ℝ ↦
          N_H (realPart (Complex.exp (Complex.I * θ) • (c • A)))) =
          (‖c‖ * ·) '' (Set.range fun θ : ℝ ↦
            N_H (realPart (Complex.exp (Complex.I * θ) • A))) := by
        ext z; simp only [Set.mem_range, Set.mem_image]
        exact ⟨fun ⟨θ, h⟩ ↦ ⟨_, ⟨θ + φ, rfl⟩, h ▸ (hterm θ).symm⟩,
          fun ⟨_, ⟨θ, rfl⟩, h⟩ ↦ ⟨θ - φ, h ▸ by rw [hterm (θ - φ), sub_add_cancel θ φ]⟩⟩
      change sSup (Set.range fun θ : ℝ ↦
        N_H (realPart (Complex.exp (Complex.I * θ) • (c • A)))) = ‖c‖ * sSup _
      rw [hset, sSup_image_mul_of_nonneg' hnorm_pos.le]

/-- Unapplied function expansion of `Matrix.complexWeaklyUnitarilyInvariantSeminorm`. -/
theorem complexWeaklyUnitarilyInvariantSeminorm_def {n : ℕ}
    (Φ : Seminorm ℝ (Fin n → ℝ)) (hΦ_schur : TauCeti.IsSchurConvex Φ) :
    ⇑(complexWeaklyUnitarilyInvariantSeminorm Φ hΦ_schur) =
      fun A ↦ sSup (Set.range fun θ : ℝ ↦
        hermitianSchurSeminorm Φ hΦ_schur (realPart (Complex.exp (Complex.I * θ) • A))) := rfl

/-- Evaluation of `Matrix.complexWeaklyUnitarilyInvariantSeminorm` at `A`. -/
@[simp, grind =]
theorem complexWeaklyUnitarilyInvariantSeminorm_apply {n : ℕ}
    (Φ : Seminorm ℝ (Fin n → ℝ)) (hΦ_schur : TauCeti.IsSchurConvex Φ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    complexWeaklyUnitarilyInvariantSeminorm Φ hΦ_schur A =
      sSup (Set.range fun θ : ℝ ↦
        hermitianSchurSeminorm Φ hΦ_schur (realPart (Complex.exp (Complex.I * θ) • A))) := rfl

/-- On a complex Hermitian matrix `A`, `Matrix.complexWeaklyUnitarilyInvariantSeminorm` agrees
with `Φ` evaluated at the nonincreasingly ordered eigenvalues `hA.eigenvalues₀` of `A`. -/
theorem complexWeaklyUnitarilyInvariantSeminorm_of_isHermitian {n : ℕ}
    (Φ : Seminorm ℝ (Fin n → ℝ)) (hΦ_schur : TauCeti.IsSchurConvex Φ)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    complexWeaklyUnitarilyInvariantSeminorm Φ hΦ_schur A =
      Φ (hA.eigenvalues₀ ∘ finCongr (Fintype.card_fin n).symm) := by
  let N_H := hermitianSchurSeminorm (𝕜 := ℂ) Φ hΦ_schur
  have hterm : ∀ θ : ℝ,
      N_H (realPart (Complex.exp (Complex.I * θ) • A)) = |Real.cos θ| * N_H A := fun θ ↦ by
    have himag : realPart ((-Complex.I) • A) = 0 := by
      ext i j; have hij : star (A j i) = A i j := by simpa using congrFun (congrFun hA.eq i) j
      simp [hij]
    rw [realPart_complex_exp_mul_I_smul θ A, hA.realPart_eq, himag, smul_zero, sub_zero,
      map_smul_eq_mul, Real.norm_eq_abs]
  rw [complexWeaklyUnitarilyInvariantSeminorm_apply]
  refine le_antisymm (ciSup_le fun θ ↦ ?_) ?_
  · rw [hterm θ]
    calc |Real.cos θ| * N_H A ≤ 1 * N_H A :=
          mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (apply_nonneg N_H A)
      _ = Φ (hA.eigenvalues₀ ∘ finCongr (Fintype.card_fin n).symm) := by
          rw [one_mul, hermitianSchurSeminorm_of_isHermitian Φ hΦ_schur hA]
  · have hle := le_ciSup (bddAbove_complex_circle_hermitianSchur Φ hΦ_schur A) (0 : ℝ)
    change N_H (realPart (Complex.exp (Complex.I * (0 : ℝ)) • A)) ≤ _ at hle
    rw [hterm 0, Real.cos_zero, abs_one, one_mul,
      hermitianSchurSeminorm_of_isHermitian Φ hΦ_schur hA] at hle; exact hle

/-- **Li–Tsing full complex extension**: every Schur-convex norm `Φ` on `Fin n → ℝ` extends via
`A ↦ sup_{θ : ℝ} N_H (realPart (exp(i θ) • A))` to a definite, weakly unitarily invariant complex
norm on `Matrix (Fin n) (Fin n) ℂ` agreeing with
`Φ (hA.eigenvalues₀ ∘ finCongr (Fintype.card_fin n).symm)` on all Hermitian matrices. -/
theorem exists_complex_unitarilyConjugationInvariant_norm_of_isSchurConvex_norm
    {n : ℕ} (Φ : Seminorm ℝ (Fin n → ℝ))
    (hΦ_def : ∀ x : Fin n → ℝ, Φ x = 0 → x = 0)
    (hΦ_schur : TauCeti.IsSchurConvex Φ) :
    ∃ N : Seminorm ℂ (Matrix (Fin n) (Fin n) ℂ),
      (∀ A : Matrix (Fin n) (Fin n) ℂ, N A = 0 → A = 0) ∧
      (∀ (U : unitaryGroup (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ),
        N ((U : Matrix (Fin n) (Fin n) ℂ) * A * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) = N A) ∧
      (∀ ⦃A : Matrix (Fin n) (Fin n) ℂ⦄ (hA : A.IsHermitian),
        N A = Φ (hA.eigenvalues₀ ∘ finCongr (Fintype.card_fin n).symm)) := by
  let N := complexWeaklyUnitarilyInvariantSeminorm Φ hΦ_schur
  let N_H := hermitianSchurSeminorm (𝕜 := ℂ) Φ hΦ_schur
  have hNH_def : ∀ ⦃H : Matrix (Fin n) (Fin n) ℂ⦄, H.IsHermitian → N_H H = 0 → H = 0 :=
    fun H hH hNH ↦ by
      rw [hermitianSchurSeminorm_of_isHermitian Φ hΦ_schur hH] at hNH
      exact eq_zero_of_comp_finCongr_eq_zero hH (hΦ_def _ hNH)
  refine ⟨N, fun A hNA ↦ ?_, fun U A ↦ ?_,
    fun A hA ↦ complexWeaklyUnitarilyInvariantSeminorm_of_isHermitian Φ hΦ_schur hA⟩
  · have hθ_zero : ∀ θ : ℝ,
        N_H (realPart (Complex.exp (Complex.I * θ) • A)) = 0 := fun θ ↦
      le_antisymm
        ((le_ciSup (bddAbove_complex_circle_hermitianSchur Φ hΦ_schur A) θ).trans_eq hNA)
        (apply_nonneg N_H _)
    have hre0 : realPart A = 0 := by
      have h0 := hθ_zero 0
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul] at h0
      exact hNH_def (isHermitian_half_add_conjTranspose A) h0
    have him0 : realPart ((-Complex.I) • A) = 0 := by
      have hpi := hθ_zero (-(Real.pi / 2))
      have hexp_pi : Complex.exp (Complex.I * ↑(-(Real.pi / 2))) = -Complex.I := by
        rw [Complex.ofReal_neg, mul_neg, Complex.exp_neg, mul_comm Complex.I _, Complex.exp_mul_I]
        simp
      rw [hexp_pi] at hpi
      exact hNH_def (isHermitian_half_add_conjTranspose ((-Complex.I) • A)) hpi
    ext i j
    have h1 : (2⁻¹ : ℂ) * A i j + (2⁻¹ : ℂ) * star (A j i) = 0 := by
      simpa [Complex.real_smul] using congrFun (congrFun hre0 i) j
    have h2 :
        -((2⁻¹ : ℂ) * (Complex.I * A i j)) + (2⁻¹ : ℂ) * (Complex.I * star (A j i)) = 0 := by
      simpa [Complex.real_smul] using congrFun (congrFun him0 i) j
    calc A i j
        = (2⁻¹ : ℂ) * A i j + (2⁻¹ : ℂ) * A i j := by ring
      _ = ((2⁻¹ : ℂ) * A i j + (2⁻¹ : ℂ) * star (A j i)) +
            Complex.I * (-((2⁻¹ : ℂ) * (Complex.I * A i j)) +
              (2⁻¹ : ℂ) * (Complex.I * star (A j i))) := by
          ring_nf; rw [Complex.I_sq]; ring
      _ = 0 := by rw [h1, h2]; simp
  · simp only [N, complexWeaklyUnitarilyInvariantSeminorm_apply]; congr 2; ext θ
    have hmul : Complex.exp (Complex.I * ↑θ) •
        ((U : Matrix (Fin n) (Fin n) ℂ) * A * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) =
        (U : Matrix (Fin n) (Fin n) ℂ) * (Complex.exp (Complex.I * ↑θ) • A) *
          (U : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
      ext i j; simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_; ring
    rw [hmul, realPart_conj_unitary]
    exact hermitianSchurSeminorm_conj_unitary Φ hΦ_schur U
      (realPart (Complex.exp (Complex.I * ↑θ) • A))

end LiTsing

/-! ### 2. Non-Vacuity and Strict Separation Witnesses on `Fin 2` -/

section Witnesses

open scoped Matrix.Norms.L2Operator

/-- **Failure of the naive Loewner triangle inequality vs. Thompson's inequality (`Fin 2`)**:
for `A = Matrix.of ![![1, 0], ![0, 0]]` and `B = Matrix.of ![![0, 1], ![0, 0]]`, `A` and `B` do
not commute and `CFC.abs (A + B) ≤ CFC.abs A + CFC.abs B` fails in the Loewner order, while
Thompson's unitary inequality `CFC.abs (A + B) ≤ U * CFC.abs A * Uᴴ + V * CFC.abs B * Vᴴ` holds. -/
theorem exists_not_abs_add_le_and_unitary_abs_add_le_fin_two {𝕜 : Type*} [RCLike 𝕜] :
    ∃ A B : Matrix (Fin 2) (Fin 2) 𝕜,
      A * B ≠ B * A ∧
      ¬ (CFC.abs (A + B) ≤ CFC.abs A + CFC.abs B) ∧
      ∃ U V : unitaryGroup (Fin 2) 𝕜,
        CFC.abs (A + B) ≤
          (U : Matrix (Fin 2) (Fin 2) 𝕜) * CFC.abs A * (U : Matrix (Fin 2) (Fin 2) 𝕜)ᴴ +
          (V : Matrix (Fin 2) (Fin 2) 𝕜) * CFC.abs B * (V : Matrix (Fin 2) (Fin 2) 𝕜)ᴴ := by
  let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![(1 : 𝕜), 0], ![0, 0]]
  let B : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![(0 : 𝕜), 1], ![0, 0]]
  have hnoncomm : A * B ≠ B * A := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hA_psd : A.PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [A], fun x ↦ ?_⟩
    simp [A, dotProduct, mulVec, Fin.sum_univ_two, RCLike.conj_mul]
  have habs_A : CFC.abs A = A := abs_of_posSemidef hA_psd
  let E1 : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![(0 : 𝕜), 0], ![0, 1]]
  have hBB_eq : Bᴴ * B = E1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, E1, Matrix.mul_apply, Fin.sum_univ_two]
  have hE1_psd : E1.PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [E1], fun x ↦ ?_⟩
    simp [E1, dotProduct, mulVec, Fin.sum_univ_two, RCLike.conj_mul]
  have hE1_sq : E1 * E1 = E1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E1, Matrix.mul_apply, Fin.sum_univ_two]
  have habs_B : CFC.abs B = E1 := by
    rw [CFC.abs, star_eq_conjTranspose, hBB_eq]; conv_lhs => rw [← hE1_sq]
    exact CFC.sqrt_mul_self _ hE1_psd.nonneg
  have hsum_abs : CFC.abs A + CFC.abs B = (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
    rw [habs_A, habs_B]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, E1]
  have hnot_le : ¬ (CFC.abs (A + B) ≤ CFC.abs A + CFC.abs B) := by
    intro hle; rw [hsum_abs] at hle
    have hmem : CFC.abs (A + B) ∈ Set.Icc (-1 : Matrix (Fin 2) (Fin 2) 𝕜) 1 := by
      refine ⟨?_, hle⟩; rw [Matrix.le_iff, sub_neg_eq_add]
      exact (posSemidef_abs (A + B)).add PosSemidef.one
    have hnorm_le : ‖CFC.abs (A + B)‖ ≤ 1 :=
      (mem_Icc_neg_one_one_iff_isHermitian_l2_opNorm_le_one.mp hmem).2
    let v : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![(1 : 𝕜), 1]
    have hv_norm : ‖v‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [v, Fin.sum_univ_two]; norm_num
    have hAv_norm : ‖(A + B).toEuclideanLin v‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [v, A, B, toLpLin_apply, Fin.sum_univ_two]; norm_num
    have hbound : ‖(CFC.abs (A + B)).toEuclideanLin v‖ ≤ ‖CFC.abs (A + B)‖ * ‖v‖ := by
      simpa [coe_toEuclideanCLM_eq_toEuclideanLin, l2_opNorm_toEuclideanCLM] using
        (toEuclideanCLM (𝕜 := 𝕜) (CFC.abs (A + B))).le_opNorm v
    rw [norm_toEuclideanLin_abs] at hbound
    have hsq_le : ‖(A + B).toEuclideanLin v‖ ^ 2 ≤ (1 * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        (hbound.trans (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg v))) 2
    rw [one_mul, hv_norm, hAv_norm] at hsq_le; norm_num at hsq_le
  exact ⟨A, B, hnoncomm, hnot_le, exists_unitary_abs_add_le A B⟩

end Witnesses

end Matrix

namespace Seminorm.IsSymmetricGauge

/-- **Strict self-quotient separation witness (`Fin 2`)**: for the `ℓ¹` symmetric gauge
`f x = |x 0| + |x 1|` on `Fin 2 → ℝ` and `x = ![1, 1]`, `(f ÷ f) x = 1 < 2 = f x`. -/
theorem exists_quotientGauge_self_lt_fin_two :
    ∃ (f : Seminorm ℝ (Fin 2 → ℝ)) (hf : f.IsSymmetricGauge)
      (hf_pos : ∀ y : Fin 2 → ℝ, y ≠ 0 → 0 < f y) (x : Fin 2 → ℝ),
      (quotientGauge f f hf hf hf_pos) x = 1 ∧
      f x = 2 ∧
      (quotientGauge f f hf hf hf_pos) x < f x := by
  let f : Seminorm ℝ (Fin 2 → ℝ) :=
    (normSeminorm ℝ (PiLp 1 fun _ : Fin 2 ↦ ℝ)).comp
      (WithLp.linearEquiv 1 ℝ (Fin 2 → ℝ)).symm.toLinearMap
  have hf : f.IsSymmetricGauge := Seminorm.isSymmetricGauge_piLp 1
  have hf_apply : ∀ y : Fin 2 → ℝ, f y = |y 0| + |y 1| := fun y ↦ by
    simp [f, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
  have hf_pos : ∀ y : Fin 2 → ℝ, y ≠ 0 → 0 < f y := fun y hy ↦ by
    rw [hf_apply]; by_contra! hle
    have h0 : |y 0| = 0 := by linarith [abs_nonneg (y 0), abs_nonneg (y 1)]
    have h1 : |y 1| = 0 := by linarith [abs_nonneg (y 0), abs_nonneg (y 1)]
    apply hy; ext i; fin_cases i <;> simp [abs_eq_zero.mp h0, abs_eq_zero.mp h1]
  let x : Fin 2 → ℝ := ![1, 1]
  have hfx : f x = 2 := by rw [hf_apply]; norm_num [x]
  have hq : (quotientGauge f f hf hf hf_pos) x = 1 := by
    rw [quotientGauge_apply]
    have hset : { f (fun i ↦ y i * x i) / f y | (y : Fin 2 → ℝ) (_ : y ≠ 0) } = {1} := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; constructor
      · rintro ⟨y, hy, rfl⟩
        have hfyx : f (fun i ↦ y i * x i) = f y := by simp [hf_apply, x]
        rw [hfyx, div_self (hf_pos y hy).ne']
      · rintro rfl
        have hy10 : (![(1 : ℝ), 0] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
          have h1 : (![(1 : ℝ), 0] : Fin 2 → ℝ) 0 = (0 : Fin 2 → ℝ) 0 := congrFun h0 0; simp at h1
        refine ⟨![1, 0], hy10, ?_⟩
        have hfyx : f (fun i ↦ (![(1 : ℝ), 0] : Fin 2 → ℝ) i * x i) = f ![1, 0] := by
          simp [hf_apply, x]
        rw [hfyx, div_self (hf_pos ![1, 0] hy10).ne']
    rw [hset, csSup_singleton]
  exact ⟨f, hf, hf_pos, x, hq, hfx, by linarith⟩

end Seminorm.IsSymmetricGauge
