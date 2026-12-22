/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorSpace.CompletelyPositive
public import Mathlib.Analysis.InnerProductSpace.StarOrder

import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Matrix.Order
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology.Compact

/-!
# Operator Systems, Krein's Positive Extension Theorem, and Arveson's Extension Theorem

This module develops operator systems and positive / completely positive extension theorems on
unital $C^*$-algebras under standard Lean axioms:

1. **Block-operator $C^*$-matrix isomorphism and positivity**: the canonical $*$-algebra
   isomorphism `PaperLib.CStarMatrix.blockCLMStarAlgEquiv` identifying
   `CStarMatrix ι ι (H →L[ℂ] H)` with bounded operators on `PiLp 2 (fun _ : ι ↦ H)`, together with
   the quadratic-form positivity criterion `PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM`.
2. **Operator systems and Krein's positive extension theorem**:
   `PaperLib.Submodule.IsOperatorSystem`, `PaperLib.Submodule.IsCompletelyPositiveOn`, Krein's
   positive linear functional extension theorem on operator systems
   (`PaperLib.Submodule.exists_positive_extension_of_isOperatorSystem`), and its specialization
   along injective unital $*$-homomorphisms
   (`PaperLib.CStarAlgebra.exists_positiveLinearMap_extension`).
3. **Arveson's extension theorem**: finite-dimensional matrix-valued extension
   (`PaperLib.Submodule.exists_cp_extension_cstarMatrix`) via Choi–Jamiołkowski matrix-system
   lifting, general Hilbert-space extension (`PaperLib.Submodule.exists_cp_extension_hilbert`) via
   finite-dimensional compressions and weak-operator Tychonoff compactness, and the unital
   $C^*$-subalgebra / injective $*$-homomorphism forms (`PaperLib.CStarAlgebra.arveson_extension`,
   `PaperLib.CStarAlgebra.arveson_extension_euclideanSpace`).

## Main definitions

- `PaperLib.CStarMatrix.blockCLMStarAlgEquiv`: canonical $*$-algebra isomorphism
  `CStarMatrix ι ι (H →L[ℂ] H) ≃⋆ₐ[ℂ] (PiLp 2 (fun _ : ι ↦ H) →L[ℂ] PiLp 2 (fun _ : ι ↦ H))`.
- `PaperLib.Submodule.IsOperatorSystem`: unital $*$-closed $\mathbb{C}$-submodules of a unital
  $C^*$-algebra.
- `PaperLib.Submodule.IsCompletelyPositiveOn`: complete positivity of a $\mathbb{C}$-linear map
  defined on a submodule of a unital $C^*$-algebra.

## Main results

- `PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM`:
  quadratic-form positivity characterization for finite matrices of Hilbert-space operators on
  `PiLp 2 (fun _ : ι ↦ H)`.
- `PaperLib.Submodule.exists_positive_extension_of_isOperatorSystem`,
  `PaperLib.CStarAlgebra.exists_positiveLinearMap_extension`: Krein's positive functional extension
  theorem on operator systems and along injective unital $*$-homomorphisms.
- `PaperLib.Submodule.exists_cp_extension_cstarMatrix`,
  `PaperLib.Submodule.exists_cp_extension_hilbert`,
  `PaperLib.CStarAlgebra.arveson_extension`,
  `PaperLib.CStarAlgebra.arveson_extension_euclideanSpace`: finite-dimensional and general
  Hilbert-space Arveson extension theorems.

## References

- W. B. Arveson, *Subalgebras of $C^*$-algebras*, Acta Math. **123** (1969), 141–224,
  DOI `10.1007/BF02392388`.
- V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Cambridge Studies in Advanced
  Mathematics **78**, Cambridge University Press, 2002, Chapters 2 and 7,
  DOI `10.1017/CBO9780511546631`.
- N. P. Brown and N. Ozawa, *$C^*$-Algebras and Finite-Dimensional Approximations*, Graduate
  Studies in Mathematics **88**, Amer. Math. Soc., 2008, Chapter 1,
  DOI `10.1090/gsm/088`.
- K. R. Davidson, *$C^*$-Algebras by Example*, Fields Institute Monographs **6**, Amer. Math. Soc.,
  1996, DOI `10.1090/fim/006`.
* Thomas Sinclair, *A short proof of the existence of the injective envelope of an operator
  space*, arXiv:2507.10931 (2025) (source licensed under CC BY 4.0).

## Tags

operator system, Krein extension theorem, Arveson extension theorem, completely positive map,
block operator matrix
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix Topology

namespace PaperLib

/-! ### Section 1: Block-Operator `⋆`-Algebra Isomorphism for `CStarMatrix` -/

namespace CStarMatrix

section BlockCLM

/-- Canonical `⋆`-algebra isomorphism between matrices `CStarMatrix ι ι (H →L[ℂ] H)` of bounded
Hilbert-space operators and bounded operators on the `ℓ²`-direct sum `PiLp 2 (fun _ : ι ↦ H)`. -/
@[expose] def blockCLMStarAlgEquiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ι : Type*) [Fintype ι] [DecidableEq ι] :
    _root_.CStarMatrix ι ι (H →L[ℂ] H) ≃⋆ₐ[ℂ]
      (PiLp 2 (fun _ : ι ↦ H) →L[ℂ] PiLp 2 (fun _ : ι ↦ H)) where
  toFun M := ContinuousLinearMap.blockCLM (_root_.CStarMatrix.ofMatrix.symm M)
  invFun T :=
    let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι ↦ H)
    _root_.CStarMatrix.ofMatrix (Matrix.of fun i j ↦
      ((ContinuousLinearMap.proj (R := ℂ) i).comp e.toContinuousLinearMap).comp
        (T.comp (e.symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.single ℂ (fun _ : ι ↦ H) j))))
  left_inv M := by
    ext i j v
    change (ContinuousLinearMap.blockCLM (_root_.CStarMatrix.ofMatrix.symm M)
      (WithLp.toLp 2 (Pi.single j v))) i = M i j v
    simp only [ContinuousLinearMap.blockCLM_apply, _root_.CStarMatrix.ofMatrix_symm_apply]
    rw [Finset.sum_eq_single j (fun r _ hr ↦ by simp [hr])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp
  right_inv T := by
    ext ξ i
    conv_rhs => rw [show ξ = ∑ j : ι,
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι ↦ H)).symm (Pi.single j (ξ j)) from by
      ext m; simp [Pi.single_apply]]
    simp [map_sum]
  map_mul' M N := by
    ext ξ i
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.blockCLM_apply, _root_.CStarMatrix.ofMatrix_symm_apply,
      _root_.CStarMatrix.mul_apply, _root_.sum_apply, map_sum]
    exact Finset.sum_comm
  map_add' M N := by
    rw [show _root_.CStarMatrix.ofMatrix.symm (M + N) =
      _root_.CStarMatrix.ofMatrix.symm M + _root_.CStarMatrix.ofMatrix.symm N from by ext; rfl,
      ContinuousLinearMap.blockCLM_add]
  map_smul' c M := by
    rw [show _root_.CStarMatrix.ofMatrix.symm (c • M) =
      c • _root_.CStarMatrix.ofMatrix.symm M from by ext; rfl,
      ContinuousLinearMap.blockCLM_smul]
  map_star' M := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro η ξ
    simp only [PiLp.inner_apply, ContinuousLinearMap.blockCLM_apply,
      _root_.CStarMatrix.ofMatrix_symm_apply, _root_.CStarMatrix.star_apply, inner_sum, sum_inner]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      ContinuousLinearMap.adjoint_inner_left (M i j) (ξ.ofLp j) (η.ofLp i)

/-- Evaluation formula for `PaperLib.CStarMatrix.blockCLMStarAlgEquiv`. -/
@[simp] theorem blockCLMStarAlgEquiv_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : _root_.CStarMatrix ι ι (H →L[ℂ] H)) :
    blockCLMStarAlgEquiv (H := H) ι M =
      ContinuousLinearMap.blockCLM (_root_.CStarMatrix.ofMatrix.symm M) := rfl

/-- Positivity of an operator matrix `M : CStarMatrix ι ι (H →L[ℂ] H)` characterized via its
associated block quadratic form on `PiLp 2 (fun _ : ι ↦ H)`. -/
theorem clm_nonneg_iff_blockCLM {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*} [Fintype ι]
    (M : _root_.CStarMatrix ι ι (H →L[ℂ] H)) :
    0 ≤ M ↔ ∀ ξ : PiLp 2 (fun _ : ι ↦ H), 0 ≤ ∑ p : ι, ∑ q : ι, ⟪ξ p, M p q (ξ q)⟫_ℂ := by
  classical
  let e := blockCLMStarAlgEquiv (H := H) ι
  have hiff : 0 ≤ M ↔ 0 ≤ e M := by
    rw [← map_zero e]
    exact (NonUnitalStarAlgHom.map_le_map_iff e.toNonUnitalStarAlgHom e.injective).symm
  rw [hiff, ContinuousLinearMap.le_def, sub_zero, ContinuousLinearMap.isPositive_iff_complex]
  have hinner (ξ : PiLp 2 (fun _ : ι ↦ H)) :
      ⟪ξ, e M ξ⟫_ℂ = ∑ p : ι, ∑ q : ι, ⟪ξ p, M p q (ξ q)⟫_ℂ := by
    simp [PiLp.inner_apply, e]
  refine ⟨fun h ξ ↦ ?_, fun h ξ ↦ ?_⟩
  · obtain ⟨hre, hnonneg⟩ := h ξ
    rw [← hinner ξ, ← inner_conj_symm (𝕜 := ℂ) ξ (e M ξ), ← hre]
    simpa [Complex.le_def] using hnonneg
  · obtain ⟨h1, h2⟩ := Complex.le_def.mp (h ξ)
    have hpos : 0 ≤ ⟪e M ξ, ξ⟫_ℂ := by
      rw [← inner_conj_symm (𝕜 := ℂ) (e M ξ) ξ, hinner ξ, Complex.le_def]
      exact ⟨by simpa only [Complex.conj_re, Complex.zero_re] using h1,
        by simp only [Complex.conj_im, Complex.zero_im, ← h2, neg_zero]⟩
    exact Complex.le_def.mp hpos |> fun ⟨h1, h2⟩ ↦ ⟨Complex.ext rfl h2, h1⟩

end BlockCLM

end CStarMatrix

/-! ### Section 2: Operator Systems, Subspace Complete Positivity, and Krein's Theorem -/

namespace Submodule

section OperatorSystem

variable {A : Type*} [CStarAlgebra A]

/-- A `ℂ`-submodule `S` of a unital C⋆-algebra `A` is an operator system if it contains `1` and is
closed under the involution `star`. -/
@[expose] def IsOperatorSystem (S : _root_.Submodule ℂ A) : Prop :=
  (1 : A) ∈ S ∧ ∀ x ∈ S, star x ∈ S

/-- Definitional characterization of `PaperLib.Submodule.IsOperatorSystem`. -/
theorem isOperatorSystem_def (S : _root_.Submodule ℂ A) :
    IsOperatorSystem S ↔ (1 : A) ∈ S ∧ ∀ x ∈ S, star x ∈ S := Iff.rfl

/-- Characterization of `PaperLib.Submodule.IsOperatorSystem` by membership of `1` and
`star`-closure. -/
@[grind =] theorem isOperatorSystem_iff (S : _root_.Submodule ℂ A) :
    IsOperatorSystem S ↔ (1 : A) ∈ S ∧ ∀ x ∈ S, star x ∈ S := Iff.rfl

/-- An operator system contains the multiplicative identity `1`. -/
theorem IsOperatorSystem.one_mem {S : _root_.Submodule ℂ A} (hS : IsOperatorSystem S) :
    (1 : A) ∈ S := hS.1

/-- An operator system is closed under `star`. -/
theorem IsOperatorSystem.star_mem {S : _root_.Submodule ℂ A} (hS : IsOperatorSystem S) {x : A}
    (hx : x ∈ S) : star x ∈ S := hS.2 x hx

/-- The top submodule `⊤` of any unital C⋆-algebra is an operator system. -/
theorem isOperatorSystem_top : IsOperatorSystem (⊤ : _root_.Submodule ℂ A) :=
  ⟨_root_.Submodule.mem_top, fun _ _ ↦ _root_.Submodule.mem_top⟩

/-- On any nontrivial unital C⋆-algebra, the bottom submodule `⊥` is not an operator system. -/
theorem not_isOperatorSystem_bot [Nontrivial A] : ¬ IsOperatorSystem (⊥ : _root_.Submodule ℂ A) :=
  fun h ↦ one_ne_zero ((_root_.Submodule.mem_bot ℂ).mp h.one_mem)

/-- Positive and negative witnesses for `PaperLib.Submodule.IsOperatorSystem` on `ℂ`. -/
theorem exists_isOperatorSystem_and_not_complex :
    (∃ S : _root_.Submodule ℂ ℂ, IsOperatorSystem S) ∧
      (∃ S : _root_.Submodule ℂ ℂ, ¬ IsOperatorSystem S) :=
  ⟨⟨⊤, isOperatorSystem_top⟩, ⟨⊥, not_isOperatorSystem_bot⟩⟩

end OperatorSystem

section CompletelyPositiveOn

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- A `ℂ`-linear map `φ : S →ₗ[ℂ] B` on a submodule `S` of a unital C⋆-algebra `A` is completely
positive on `S` if every matrix amplification `M ↦ M.map φ` sends matrices positive in
`CStarMatrix (Fin k) (Fin k) A` to positive matrices in `CStarMatrix (Fin k) (Fin k) B`. -/
@[expose] def IsCompletelyPositiveOn (S : _root_.Submodule ℂ A) (φ : S →ₗ[ℂ] B) : Prop :=
  ∀ (k : ℕ) (M : _root_.CStarMatrix (Fin k) (Fin k) S), 0 ≤ M.map S.subtype → 0 ≤ M.map φ

/-- Definitional unfolding of `PaperLib.Submodule.IsCompletelyPositiveOn`. -/
theorem isCompletelyPositiveOn_def (S : _root_.Submodule ℂ A) (φ : S →ₗ[ℂ] B) :
    IsCompletelyPositiveOn S φ ↔
      ∀ (k : ℕ) (M : _root_.CStarMatrix (Fin k) (Fin k) S),
        0 ≤ M.map S.subtype → 0 ≤ M.map φ := Iff.rfl

/-- Characterization of `PaperLib.Submodule.IsCompletelyPositiveOn` at all matrix levels `k : ℕ`. -/
@[grind =] theorem isCompletelyPositiveOn_iff (S : _root_.Submodule ℂ A) (φ : S →ₗ[ℂ] B) :
    IsCompletelyPositiveOn S φ ↔
      ∀ (k : ℕ) (M : _root_.CStarMatrix (Fin k) (Fin k) S),
        0 ≤ M.map S.subtype → 0 ≤ M.map φ := Iff.rfl

/-- Every completely positive map on `S` sends positive elements of `S` to positive elements. -/
theorem IsCompletelyPositiveOn.map_nonneg {S : _root_.Submodule ℂ A} {φ : S →ₗ[ℂ] B}
    (hφ : IsCompletelyPositiveOn S φ) {x : S} (hx : 0 ≤ (x : A)) : 0 ≤ φ x := by
  let M : _root_.CStarMatrix (Fin 1) (Fin 1) S :=
    _root_.CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ x)
  have hM : 0 ≤ M.map S.subtype := _root_.CStarMatrix.nonneg_iff_forall_sum_nonneg.mpr fun v ↦ by
    simpa [Fin.sum_univ_one, M] using star_left_conjugate_nonneg hx (v 0)
  simpa [M] using _root_.CStarMatrix.nonneg_diag_of_nonneg (hφ 1 M hM) 0

/-- Positive and negative witnesses for `PaperLib.Submodule.IsCompletelyPositiveOn` on `ℂ`. -/
theorem exists_isCompletelyPositiveOn_and_not_complex :
    (∃ φ : (⊤ : _root_.Submodule ℂ ℂ) →ₗ[ℂ] ℂ,
        IsCompletelyPositiveOn (⊤ : _root_.Submodule ℂ ℂ) φ) ∧
      (∃ φ : (⊤ : _root_.Submodule ℂ ℂ) →ₗ[ℂ] ℂ,
        ¬ IsCompletelyPositiveOn (⊤ : _root_.Submodule ℂ ℂ) φ) := by
  refine ⟨⟨(⊤ : _root_.Submodule ℂ ℂ).subtype, fun _ _ hM ↦ hM⟩,
    ⟨-(⊤ : _root_.Submodule ℂ ℂ).subtype, fun hneg ↦ ?_⟩⟩
  have h1 : (0 : ℝ) ≤ -1 := by
    simpa [Complex.le_def] using hneg.map_nonneg (x := ⟨1, _root_.Submodule.mem_top⟩) zero_le_one
  linarith

end CompletelyPositiveOn

section Krein

private lemma complex_nonneg_of_selfAdjoint_sub_norm_le {a : ℂ} {M r : ℝ}
    (h1 : 0 ≤ ((M * r : ℝ) : ℂ) - a) (h2 : 0 ≤ ((M * r : ℝ) : ℂ) + a) :
    a.im = 0 ∧ ‖a‖ ≤ M * r := by
  rw [Complex.le_def] at h1 h2
  simp only [Complex.sub_im, Complex.add_im, Complex.sub_re, Complex.add_re,
    Complex.zero_im, Complex.zero_re, Complex.ofReal_im, Complex.ofReal_re] at h1 h2
  have him : a.im = 0 := by linarith
  refine ⟨him, ?_⟩
  rw [show a = (a.re : ℂ) from Complex.ext rfl him, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Krein's positive functional extension theorem**: every positive `ℂ`-linear functional `f` on
an operator system `S ≤ A` of a unital C⋆-algebra `A` extends to a positive continuous `ℂ`-linear
functional `g : A →L[ℂ] ℂ`. -/
theorem exists_positive_extension_of_isOperatorSystem {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (S : _root_.Submodule ℂ A) (hS : IsOperatorSystem S)
    (f : S →ₗ[ℂ] ℂ) (hf : ∀ x : S, 0 ≤ (x : A) → 0 ≤ f x) :
    ∃ g : A →L[ℂ] ℂ, (∀ a : A, 0 ≤ a → 0 ≤ g a) ∧ (∀ x : S, g x = f x) := by
  classical
  let oneS : S := ⟨1, hS.one_mem⟩
  have hone_nonneg : 0 ≤ f oneS := hf oneS zero_le_one
  have hone_re : 0 ≤ (f oneS).re := (Complex.le_def.mp hone_nonneg).1
  have hone_eq : f oneS = ((f oneS).re : ℂ) :=
    Complex.ext rfl (Complex.le_def.mp hone_nonneg).2.symm
  have hsa_bound : ∀ h : S, IsSelfAdjoint (h : A) →
      (f h).im = 0 ∧ ‖f h‖ ≤ (f oneS).re * ‖h‖ := by
    intro h hh
    have hpos1 : 0 ≤ (((‖(h : A)‖ : ℂ) • oneS - h : S) : A) := by
      rw [_root_.Submodule.coe_sub, _root_.Submodule.coe_smul, sub_nonneg]
      simpa [oneS, Algebra.algebraMap_eq_smul_one, Complex.real_smul] using
        hh.le_algebraMap_norm_self
    have hpos2 : 0 ≤ (((‖(h : A)‖ : ℂ) • oneS + h : S) : A) := by
      rw [_root_.Submodule.coe_add, _root_.Submodule.coe_smul]
      have hsub := sub_nonneg.mpr hh.neg_algebraMap_norm_le_self
      rw [sub_neg_eq_add, add_comm] at hsub
      simpa [oneS, Algebra.algebraMap_eq_smul_one, Complex.real_smul] using hsub
    have hf1 := hf _ hpos1
    have hf2 := hf _ hpos2
    rw [map_sub, map_smul, smul_eq_mul, hone_eq, ← Complex.ofReal_mul, mul_comm] at hf1
    rw [map_add, map_smul, smul_eq_mul, hone_eq, ← Complex.ofReal_mul, mul_comm] at hf2
    simpa [_root_.Submodule.norm_coe] using complex_nonneg_of_selfAdjoint_sub_norm_le hf1 hf2
  have hmap_star : ∀ x : S, f ⟨star (x : A), hS.star_mem x.property⟩ = star (f x) := fun x ↦ by
    let xs : S := ⟨star (x : A), hS.star_mem x.property⟩
    let h₁ : S := (2⁻¹ : ℂ) • (x + xs)
    let h₂ : S := (-(2⁻¹ : ℂ) * Complex.I) • (x - xs)
    have hh₁ : IsSelfAdjoint (h₁ : A) := by
      rw [IsSelfAdjoint, _root_.Submodule.coe_smul, _root_.Submodule.coe_add, star_smul, star_add,
        star_star]
      simp [xs, add_comm]
    have hh₂ : IsSelfAdjoint (h₂ : A) := by
      have hc : star (-(2⁻¹ : ℂ) * Complex.I) = -(-(2⁻¹ : ℂ) * Complex.I) := by
        simp [Complex.conj_I]
      rw [IsSelfAdjoint, _root_.Submodule.coe_smul, _root_.Submodule.coe_sub, star_smul, star_sub,
        star_star, hc, neg_smul, ← smul_neg, neg_sub]
    have hI : Complex.I * (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) := by
      rw [show Complex.I * (-(2⁻¹ : ℂ) * Complex.I) = -(2⁻¹ : ℂ) * (Complex.I * Complex.I) by ring,
        Complex.I_mul_I]
      ring
    have hhalf (y : A) : (2⁻¹ : ℂ) • y + (2⁻¹ : ℂ) • y = y := by rw [← add_smul]; norm_num
    have hx_dec : x = h₁ + Complex.I • h₂ := by
      ext
      simp only [h₁, h₂, xs, _root_.Submodule.coe_add, _root_.Submodule.coe_smul,
        _root_.Submodule.coe_sub, smul_add, smul_sub, smul_smul, hI]
      exact (hhalf _).symm.trans (by abel)
    have hxs_dec : xs = h₁ - Complex.I • h₂ := by
      ext
      simp only [h₁, h₂, xs, _root_.Submodule.coe_sub, _root_.Submodule.coe_smul,
        _root_.Submodule.coe_add, smul_add, smul_sub, smul_smul, hI]
      exact (hhalf _).symm.trans (by abel)
    have hs₁ := Complex.conj_eq_iff_im.mpr (hsa_bound h₁ hh₁).1
    have hs₂ := Complex.conj_eq_iff_im.mpr (hsa_bound h₂ hh₂).1
    calc f xs = f (h₁ - Complex.I • h₂) := congrArg f hxs_dec
      _ = star (f h₁) + star Complex.I * star (f h₂) := by
          rw [map_sub, map_smul f Complex.I h₂, smul_eq_mul]
          simp only [Complex.star_def, hs₁, hs₂, Complex.conj_I]; ring
      _ = star (f (h₁ + Complex.I • h₂)) := by
          rw [map_add, map_smul f Complex.I h₂, smul_eq_mul, star_add, star_mul, mul_comm (star _)]
      _ = star (f x) := congrArg (fun y ↦ star (f y)) hx_dec.symm
  have hbound : ∀ x : S, ‖f x‖ ≤ (f oneS).re * ‖x‖ := fun x ↦ by
    by_cases hfx : f x = 0
    · rw [hfx, norm_zero]; exact mul_nonneg hone_re (norm_nonneg x)
    · let c : ℂ := star (f x) / (‖f x‖ : ℂ)
      have hpos_norm : (0 : ℝ) < ‖f x‖ := norm_pos_iff.mpr hfx
      have hc_norm : ‖c‖ = 1 := by
        rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hpos_norm.le,
          div_self hpos_norm.ne']
      have hcfx : c * f x = (‖f x‖ : ℂ) := by
        have hpos : (‖f x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos_norm.ne'
        have hcm : star (f x) * f x = (‖f x‖ : ℂ) ^ 2 := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj']
        rw [show c * f x = (star (f x) * f x) / (‖f x‖ : ℂ) by simp [c, div_mul_eq_mul_div], hcm]
        field_simp [hpos]
      let b : S := c • x
      let h : S := (2⁻¹ : ℂ) • (b + ⟨star (b : A), hS.star_mem b.property⟩)
      have hh : IsSelfAdjoint (h : A) := by
        rw [IsSelfAdjoint, _root_.Submodule.coe_smul, _root_.Submodule.coe_add, star_smul, star_add,
          star_star]
        simp [add_comm]
      have hnorm_h : ‖h‖ ≤ ‖x‖ := by
        change ‖(h : A)‖ ≤ ‖(x : A)‖
        calc ‖(2⁻¹ : ℂ) • ((b : A) + star (b : A))‖
            = (2⁻¹ : ℝ) * ‖(b : A) + star (b : A)‖ := by rw [norm_smul]; norm_num
          _ ≤ (2⁻¹ : ℝ) * (‖(b : A)‖ + ‖star (b : A)‖) := by gcongr; exact norm_add_le _ _
          _ = ‖(x : A)‖ := by simp [b, norm_star, norm_smul, hc_norm]; ring
      have hfh : f h = (‖f x‖ : ℂ) := by
        simp only [h, map_smul, map_add, smul_eq_mul, hmap_star b]
        rw [show f b = (‖f x‖ : ℂ) from by simp [b, hcfx]]
        simp only [RCLike.star_def, Complex.conj_ofReal]; ring
      have hb := (hsa_bound h hh).2
      rw [hfh, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg (f x))] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left hnorm_h hone_re)
  let fL : S →L[ℂ] ℂ := f.mkContinuous (f oneS).re hbound
  obtain ⟨g, hg_ext, hg_norm⟩ := exists_extension_norm_eq S fL
  refine ⟨g, fun a ha ↦ ?_, fun x ↦ hg_ext x⟩
  by_cases hA : Nontrivial A
  · have hnorm_fL : ‖fL‖ = (f oneS).re := by
      refine le_antisymm (LinearMap.mkContinuous_norm_le f hone_re hbound) ?_
      have h1_le := fL.le_opNorm oneS
      rw [show ‖oneS‖ = 1 from norm_one, mul_one] at h1_le
      change ‖f oneS‖ ≤ ‖fL‖ at h1_le
      rwa [hone_eq, Complex.norm_real, Real.norm_of_nonneg hone_re] at h1_le
    have hg1 : (‖g‖ : ℂ) = g 1 := by
      rw [hg_norm, hnorm_fL, hg_ext oneS]; exact hone_eq.symm
    exact (monotone_iff_map_nonneg g).mp
      (ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mpr hg1) a ha
  · have : Subsingleton A := not_nontrivial_iff_subsingleton.mp hA
    rw [Subsingleton.elim a 0, map_zero]

end Krein

/-! ### Section 3: Finite-Dimensional and General Hilbert-Space Arveson Extension -/

section ArvesonFiniteDim

private lemma cstarMatrix_sum_single_nonneg {n k : ℕ} (hn : 0 < n) {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (u : Fin k → Fin n → A) :
    0 ≤ _root_.CStarMatrix.ofMatrix
      (Matrix.of fun i j : Fin n ↦ ∑ r : Fin k, star (u r i) * u r j) := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hsum : _root_.CStarMatrix.ofMatrix
        (Matrix.of fun i j : Fin n ↦ ∑ r, star (u r i) * u r j) =
      ∑ r : Fin k,
        let C : _root_.CStarMatrix (Fin n) (Fin n) A :=
          _root_.CStarMatrix.ofMatrix (Matrix.of fun s j ↦ if s = i₀ then u r j else 0)
        star C * C := by
    ext i j
    simp only [_root_.CStarMatrix.ofMatrix_apply, Matrix.of_apply, _root_.CStarMatrix.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [_root_.CStarMatrix.mul_apply, Finset.sum_eq_single i₀]
    · simp [_root_.CStarMatrix.star_apply]
    · intro s _ hs; simp [_root_.CStarMatrix.star_apply, hs]
    · exact fun hi₀ ↦ absurd (Finset.mem_univ i₀) hi₀
  exact hsum ▸ Finset.sum_nonneg fun _ _ ↦ star_mul_self_nonneg _

/-- **Finite-dimensional Arveson extension theorem**: every completely positive `ℂ`-linear map
`φ : S →ₗ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ` on an operator system `S ≤ A` extends to a
completely positive map `ψ : A →CP CStarMatrix (Fin n) (Fin n) ℂ`. -/
theorem exists_cp_extension_cstarMatrix {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (S : _root_.Submodule ℂ A) (hS : IsOperatorSystem S) (n : ℕ)
    (φ : S →ₗ[ℂ] _root_.CStarMatrix (Fin n) (Fin n) ℂ) (hφ : IsCompletelyPositiveOn S φ) :
    ∃ ψ : A →CP _root_.CStarMatrix (Fin n) (Fin n) ℂ, ∀ x : S, ψ x = φ x := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨⟨0, fun k M _ ↦ ?_⟩, fun x ↦ by ext i; exact i.elim0⟩
    exact (show M.map (0 : A →ₗ[ℂ] _root_.CStarMatrix (Fin 0) (Fin 0) ℂ).toFun = 0 from by
      ext _ _ i; exact i.elim0) ▸ le_rfl
  let MS : _root_.Submodule ℂ (_root_.CStarMatrix (Fin n) (Fin n) A) :=
    { carrier := {M | ∀ i j, M i j ∈ S}, zero_mem' := fun _ _ ↦ S.zero_mem,
      add_mem' := fun hM hN i j ↦ S.add_mem (hM i j) (hN i j),
      smul_mem' := fun c _ hM i j ↦ S.smul_mem c (hM i j) }
  have hMS : IsOperatorSystem MS := ⟨fun i j ↦ by
    by_cases hij : i = j <;> simp [hij, _root_.CStarMatrix.one_apply, hS.one_mem, S.zero_mem],
    fun M hM i j ↦ hS.star_mem (hM j i)⟩
  let sφ : MS →ₗ[ℂ] ℂ :=
    { toFun := fun M ↦ ∑ i : Fin n, ∑ j : Fin n, φ ⟨M.val i j, M.property i j⟩ i j
      map_add' := fun M N ↦ by
        simp_rw [show ∀ i j, (⟨(M + N).val i j, (M + N).property i j⟩ : S) =
          ⟨M.val i j, M.property i j⟩ + ⟨N.val i j, N.property i j⟩ from fun _ _ ↦ rfl, map_add,
          _root_.CStarMatrix.add_apply, Finset.sum_add_distrib]
      map_smul' := fun c M ↦ by
        simp_rw [show ∀ i j, (⟨(c • M).val i j, (c • M).property i j⟩ : S) =
          c • ⟨M.val i j, M.property i j⟩ from fun _ _ ↦ rfl, map_smul,
          _root_.CStarMatrix.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply] }
  have hsφ_pos : ∀ M : MS, 0 ≤ (M : _root_.CStarMatrix (Fin n) (Fin n) A) → 0 ≤ sφ M := by
    intro M hM
    let N : _root_.CStarMatrix (Fin n) (Fin n) S :=
      _root_.CStarMatrix.ofMatrix (Matrix.of fun i j ↦ ⟨M.val i j, M.property i j⟩)
    have hflat : 0 ≤ _root_.CStarMatrix.blockNonUnitalStarAlgEquiv (N.map φ) :=
      (_root_.CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr
        (hφ n N (by rwa [show N.map S.subtype = M from by ext; rfl]))
    let v : Fin n × Fin n → ℂ := fun p ↦ if p.1 = p.2 then 1 else 0
    have hq := (_root_.CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hflat) v
    have hq_eq : (∑ p, ∑ q,
        star (v p) * _root_.CStarMatrix.blockNonUnitalStarAlgEquiv (N.map φ) p q * v q) =
        sφ M := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp only [v, ↓reduceIte, star_one, one_mul, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk.symm])
          (fun hj ↦ absurd (Finset.mem_univ j) hj)]
        simp [N]
      · exact fun k _ hk ↦ Finset.sum_eq_zero fun q _ ↦ by simp [hk.symm, v]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    exact hq_eq ▸ hq
  obtain ⟨s, hs_pos, hs_ext⟩ := exists_positive_extension_of_isOperatorSystem MS hMS sφ hsφ_pos
  let ψL : A →ₗ[ℂ] _root_.CStarMatrix (Fin n) (Fin n) ℂ :=
    { toFun := fun a ↦
        _root_.CStarMatrix.ofMatrix
          (Matrix.of fun i j ↦ s (_root_.CStarMatrix.ofMatrix (Matrix.single i j a)))
      map_add' := fun a b ↦ by
        ext i j
        rw [_root_.CStarMatrix.ofMatrix_apply, Matrix.of_apply,
          show (_root_.CStarMatrix.ofMatrix (Matrix.single i j (a + b)) :
              _root_.CStarMatrix (Fin n) (Fin n) A) =
            _root_.CStarMatrix.ofMatrix (Matrix.single i j a) +
              _root_.CStarMatrix.ofMatrix (Matrix.single i j b)
            from by ext p q; by_cases hp : i = p <;> by_cases hq : j = q <;> simp [hp, hq],
          map_add]
        rfl
      map_smul' := fun c a ↦ by
        ext i j
        rw [_root_.CStarMatrix.ofMatrix_apply, Matrix.of_apply,
          show (_root_.CStarMatrix.ofMatrix (Matrix.single i j (c • a)) :
              _root_.CStarMatrix (Fin n) (Fin n) A) =
            c • _root_.CStarMatrix.ofMatrix (Matrix.single i j a) from by
            ext p q; by_cases hp : i = p <;> by_cases hq : j = q <;> simp [hp, hq],
          map_smul]
        rfl }
  have hψ_cp : ∀ (k : ℕ) (X : _root_.CStarMatrix (Fin k) (Fin k) A), 0 ≤ X → 0 ≤ X.map ψL := by
    intro k X hX
    rw [← _root_.CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
      _root_.CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro w
    obtain ⟨Z, hZ⟩ := _root_.CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX
    have hX_entry (p q : Fin k) : X p q = ∑ r : Fin k, star (Z r p) * Z r q := by
      simpa [_root_.CStarMatrix.mul_apply, _root_.CStarMatrix.star_apply] using
        congrArg (fun M ↦ M p q) hZ
    let u : Fin k → Fin n → A := fun r i ↦ ∑ p : Fin k, w (p, i) • Z r p
    let B : _root_.CStarMatrix (Fin n) (Fin n) A :=
      _root_.CStarMatrix.ofMatrix (Matrix.of fun i j ↦ ∑ r : Fin k, star (u r i) * u r j)
    have hB_eq : B = ∑ p : Fin k, ∑ q : Fin k, ∑ i : Fin n, ∑ j : Fin n,
        (star (w (p, i)) * w (q, j)) • _root_.CStarMatrix.ofMatrix (Matrix.single i j (X p q)) := by
      ext i j
      have hrhs_ij : (∑ p, ∑ q, ∑ a, ∑ b, (star (w (p, a)) * w (q, b)) •
          _root_.CStarMatrix.ofMatrix (Matrix.single a b (X p q))) i j =
            ∑ p : Fin k, ∑ q : Fin k, (star (w (p, i)) * w (q, j)) • X p q := by
        simp only [_root_.CStarMatrix.sum_apply, _root_.CStarMatrix.smul_apply,
          _root_.CStarMatrix.ofMatrix_apply, Matrix.single_apply]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha])
          (fun hi ↦ absurd (Finset.mem_univ i) hi),
          Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb])
            (fun hj ↦ absurd (Finset.mem_univ j) hj)]
        simp
      rw [hrhs_ij]
      simp only [B, _root_.CStarMatrix.ofMatrix_apply, Matrix.of_apply, u, star_sum, star_smul]
      simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hX_entry,
        Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      simp [RCLike.star_def, smul_smul]
    have hform : (∑ p, ∑ q,
        star (w p) * _root_.CStarMatrix.blockNonUnitalStarAlgEquiv (X.map ψL) p q * w q) =
        s B := by
      rw [hB_eq, Fintype.sum_prod_type]
      simp only [map_sum, map_smul, smul_eq_mul, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ ?_
      change star (w (p, i)) * (ψL (X p q)) i j * w (q, j) = _
      simp [ψL]
      ring
    exact hform ▸ hs_pos B (cstarMatrix_sum_single_nonneg hn u)
  refine ⟨⟨ψL, hψ_cp⟩, fun x ↦ ?_⟩
  ext i j
  let M : MS := ⟨_root_.CStarMatrix.ofMatrix (Matrix.single i j (x : A)), fun a b ↦ by
    by_cases ha : i = a <;> by_cases hb : j = b <;> simp [ha, hb, x.property, S.zero_mem]⟩
  change s M = φ x i j
  rw [hs_ext M]
  change (∑ a : Fin n, ∑ b : Fin n, φ ⟨M.val a b, M.property a b⟩ a b) = φ x i j
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [show (⟨M.val i j, M.property i j⟩ : S) = x from by ext; simp [M]]
    · intro b _ hb
      rw [show (⟨M.val i b, M.property i b⟩ : S) = 0 from by ext; simp [M, hb.symm], map_zero]
      rfl
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [show (⟨M.val a b, M.property a b⟩ : S) = 0 from by ext; simp [M, ha.symm], map_zero]
    rfl
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

end ArvesonFiniteDim

section ArvesonHilbert

private lemma toEuclideanRectCLM_ofLp {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (α : Matrix m n ℂ) (v : EuclideanSpace ℂ n) (i : m) :
    (Matrix.toEuclideanRectCLM α v).ofLp i = ∑ j, α i j * v.ofLp j := by
  change (Matrix.toLpLin 2 2 α v).ofLp i = _
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma clusterPt_eq_of_eventually_eq {α β : Type*} [TopologicalSpace β] [T2Space β]
    {l : Filter α} {f : α → β} {c c₀ : β}
    (hcl : ClusterPt c (Filter.map f l)) (hev : ∀ᶠ a in l, f a = c₀) : c = c₀ :=
  have ht : Filter.Tendsto id (Filter.map f l) (𝓝 c₀) :=
    tendsto_const_nhds.congr' (Filter.eventually_map.mpr (hev.mono fun _ h ↦ h.symm))
  tendsto_nhds_unique' hcl (Filter.tendsto_id.mono_left inf_le_left) (ht.mono_left inf_le_right)

private lemma exists_cp_extension_finiteDim_compression {A H : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : _root_.Submodule ℂ A) (hS : IsOperatorSystem S)
    (φ : S →ₗ[ℂ] (H →L[ℂ] H)) (hφ : IsCompletelyPositiveOn S φ) (F : _root_.Submodule ℂ H)
    [FiniteDimensional ℂ F] [CompleteSpace F] :
    ∃ Φ : A →CP (H →L[ℂ] H), (∀ a : A, ‖Φ a‖ ≤ ‖φ ⟨1, hS.one_mem⟩‖ * ‖a‖) ∧
      ∀ s : S, Φ s = F.starProjection.comp ((φ s).comp F.starProjection) := by
  classical
  let b := stdOrthonormalBasis ℂ F
  let compress : (H →L[ℂ] H) →ₗ[ℂ] _root_.CStarMatrix (Fin (Module.finrank ℂ F))
      (Fin (Module.finrank ℂ F)) ℂ :=
    { toFun := fun T ↦
        _root_.CStarMatrix.ofMatrix (Matrix.of fun i j ↦ ⟪(b i : H), T (b j : H)⟫_ℂ)
      map_add' := fun T₁ T₂ ↦ by ext i j; simp
      map_smul' := fun c T ↦ by ext i j; simp }
  have hcompress_cp (k : ℕ) (M : _root_.CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H)) (hM : 0 ≤ M) :
      0 ≤ M.map compress := by
    rw [← _root_.CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
      _root_.CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro w
    let ξ : PiLp 2 (fun _ : Fin k ↦ H) :=
      WithLp.toLp 2 (fun p : Fin k ↦ ∑ i : Fin (Module.finrank ℂ F), w (p, i) • (b i : H))
    have hq := (PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM M).mp hM ξ
    have heq : (∑ p, ∑ q, star (w p) *
          _root_.CStarMatrix.blockNonUnitalStarAlgEquiv (M.map compress) p q * w q) =
          ∑ p : Fin k, ∑ q : Fin k, ⟪ξ p, M p q (ξ q)⟫_ℂ := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [ξ, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        _root_.CStarMatrix.blockNonUnitalStarAlgEquiv_apply, _root_.CStarMatrix.map_apply, compress,
        LinearMap.coe_mk, AddHom.coe_mk, _root_.CStarMatrix.ofMatrix_apply, Matrix.of_apply,
        RCLike.star_def, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    exact heq ▸ hq
  obtain ⟨Ψ, hΨ_ext⟩ := exists_cp_extension_cstarMatrix S hS (Module.finrank ℂ F)
    (compress.comp φ) (fun k M hM ↦ hcompress_cp k (M.map φ) (hφ k M hM))
  let liftOp : _root_.CStarMatrix (Fin (Module.finrank ℂ F)) (Fin (Module.finrank ℂ F)) ℂ →ₗ[ℂ]
      (H →L[ℂ] H) :=
    { toFun := fun C ↦ (F.subtypeL.comp b.repr.symm.toContinuousLinearMap).comp
        ((Matrix.toEuclideanRectCLM (_root_.CStarMatrix.ofMatrix.symm C)).comp
          (b.repr.toContinuousLinearMap.comp F.orthogonalProjectionOnto))
      map_add' := fun C₁ C₂ ↦ by
        ext v
        rw [show _root_.CStarMatrix.ofMatrix.symm (C₁ + C₂) =
          _root_.CStarMatrix.ofMatrix.symm C₁ + _root_.CStarMatrix.ofMatrix.symm C₂ from by
          ext; rfl]
        simp [map_add]
      map_smul' := fun c C ↦ by
        ext v
        rw [show _root_.CStarMatrix.ofMatrix.symm (c • C) =
          c • _root_.CStarMatrix.ofMatrix.symm C from by ext; rfl]
        simp [map_smul] }
  have hlift_inner (u : H) (w : EuclideanSpace ℂ (Fin (Module.finrank ℂ F))) :
      ⟪u, F.subtypeL (b.repr.symm.toContinuousLinearMap w)⟫_ℂ =
        ⟪b.repr (F.orthogonalProjectionOnto u), w⟫_ℂ := by
    have hproj := F.starProjection_inner_eq_zero u
      (F.subtypeL (b.repr.symm.toContinuousLinearMap w)) (_root_.Submodule.coe_mem _)
    rw [inner_sub_left, sub_eq_zero] at hproj
    have h1 : ⟪F.starProjection u, F.subtypeL (b.repr.symm.toContinuousLinearMap w)⟫_ℂ =
        ⟪F.orthogonalProjectionOnto u, b.repr.symm w⟫_ℂ := by
      rw [_root_.Submodule.coe_subtypeL, _root_.Submodule.coe_subtype,
        ← _root_.Submodule.coe_orthogonalProjectionOnto_apply F u, _root_.Submodule.coe_inner]
      rfl
    exact hproj.trans (h1.trans <| by rw [← b.repr.inner_map_map, b.repr.apply_symm_apply])
  have hlift_cp (k : ℕ)
      (M : _root_.CStarMatrix (Fin k) (Fin k)
        (_root_.CStarMatrix (Fin (Module.finrank ℂ F)) (Fin (Module.finrank ℂ F)) ℂ))
      (hM : 0 ≤ M) : 0 ≤ M.map liftOp := by
    rw [PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM]
    intro ξ
    let P := b.repr.toContinuousLinearMap.comp F.orthogonalProjectionOnto
    let w : Fin k × Fin (Module.finrank ℂ F) → ℂ := fun p ↦ P (ξ p.1) p.2
    have hq := (_root_.CStarMatrix.nonneg_iff_forall_sum_nonneg.mp
      ((_root_.CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr hM)) w
    have heq : (∑ p : Fin k, ∑ q : Fin k, ⟪ξ p, liftOp (M p q) (ξ q)⟫_ℂ) =
        ∑ p, ∑ q, star (w p) * _root_.CStarMatrix.blockNonUnitalStarAlgEquiv M p q * w q := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      change ⟪ξ p, F.subtypeL (b.repr.symm.toContinuousLinearMap
        (Matrix.toEuclideanRectCLM (_root_.CStarMatrix.ofMatrix.symm (M p q)) (P (ξ q))))⟫_ℂ = _
      rw [hlift_inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp_rw [toEuclideanRectCLM_ofLp, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      change M p q i j * (P (ξ q)).ofLp j * star ((P (ξ p)).ofLp i) =
        star ((P (ξ p)).ofLp i) * M p q i j * (P (ξ q)).ofLp j
      ring
    exact heq ▸ hq
  let Φ : A →CP (H →L[ℂ] H) :=
    { toLinearMap := liftOp.comp Ψ.toLinearMap
      map_cstarMatrix_nonneg' := fun k M hM ↦ by
        change 0 ≤ M.map (liftOp.comp Ψ.toLinearMap)
        rw [show M.map (liftOp.comp Ψ.toLinearMap) = (M.map Ψ).map liftOp from by ext p q; rfl]
        exact hlift_cp k (M.map Ψ) (Ψ.map_cstarMatrix_nonneg M hM) }
  have hlift_compress (T : H →L[ℂ] H) :
      liftOp (compress T) = F.starProjection.comp (T.comp F.starProjection) := by
    ext v
    apply ext_inner_left ℂ
    intro u
    have hinner := hlift_inner u (Matrix.toEuclideanRectCLM
      (_root_.CStarMatrix.ofMatrix.symm (compress T)) (b.repr (F.orthogonalProjectionOnto v)))
    have hb_coord (x : H) (i : Fin (Module.finrank ℂ F)) :
        (b.repr (F.orthogonalProjectionOnto x)).ofLp i = ⟪(b i : H), x⟫_ℂ :=
      (b.repr_apply_apply (F.orthogonalProjectionOnto x) i).trans
        (F.inner_orthogonalProjectionOnto_eq_of_mem_left (b i) x)
    have hproj_exp (x : H) :
        F.starProjection x = ∑ i : Fin (Module.finrank ℂ F), ⟪(b i : H), x⟫_ℂ • (b i : H) := by
      rw [_root_.Submodule.starProjection_apply, b.orthogonalProjectionOnto_apply_eq_sum]
      simp
    have hlhs : ⟪b.repr (F.orthogonalProjectionOnto u),
          Matrix.toEuclideanRectCLM (_root_.CStarMatrix.ofMatrix.symm (compress T))
            (b.repr (F.orthogonalProjectionOnto v))⟫_ℂ =
        ∑ i, ∑ j, star ⟪(b i : H), u⟫_ℂ * ⟪(b i : H), T (b j : H)⟫_ℂ * ⟪(b j : H), v⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.star_apply, toEuclideanRectCLM_ofLp, hb_coord u i, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h_entry :
          _root_.CStarMatrix.ofMatrix.symm (compress T) i j = ⟪(b i : H), T (b j : H)⟫_ℂ := rfl
      rw [h_entry, hb_coord v j]
      ring
    have hrhs : ⟪u, (F.starProjection.comp (T.comp F.starProjection)) v⟫_ℂ =
        ∑ i, ∑ j, star ⟪(b i : H), u⟫_ℂ * ⟪(b i : H), T (b j : H)⟫_ℂ * ⟪(b j : H), v⟫_ℂ := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ← F.inner_starProjection_left_eq_right u (T (F.starProjection v)),
        hproj_exp u, hproj_exp v, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum, inner_sum]
      simp only [map_smul, inner_smul_left, inner_smul_right, RCLike.star_def]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    exact hinner.trans (hlhs.trans hrhs.symm)
  have hΦ_ext (s : S) : Φ s = F.starProjection.comp ((φ s).comp F.starProjection) := by
    change liftOp (Ψ s) = _
    rw [hΨ_ext s]
    exact hlift_compress (φ s)
  refine ⟨Φ, fun a ↦ ?_, hΦ_ext⟩
  have hnorm1 : ‖Φ 1‖ ≤ ‖φ ⟨1, hS.one_mem⟩‖ := by
    rw [show Φ 1 = Φ (⟨1, hS.one_mem⟩ : S) from rfl, hΦ_ext ⟨1, hS.one_mem⟩]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul F.starProjection_norm_le ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left F.starProjection_norm_le (norm_nonneg _)))
        (norm_nonneg _) zero_le_one).trans_eq (by ring)
  exact (Φ.norm_apply_le a).trans (mul_le_mul_of_nonneg_right hnorm1 (norm_nonneg a))

/-- **Arveson's extension theorem** (Hilbert-space version): every completely positive
`ℂ`-linear map `φ : S →ₗ[ℂ] (H →L[ℂ] H)` from an operator system `S ≤ A` into bounded operators
on a complex Hilbert space `H` extends to a completely positive map `Φ : A →CP (H →L[ℂ] H)`. -/
theorem exists_cp_extension_hilbert {A H : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : _root_.Submodule ℂ A) (hS : IsOperatorSystem S) (φ : S →ₗ[ℂ] (H →L[ℂ] H))
    (hφ : IsCompletelyPositiveOn S φ) :
    ∃ Φ : A →CP (H →L[ℂ] H), ∀ x : S, Φ x = φ x := by
  classical
  let Idx := {K : _root_.Submodule ℂ H // FiniteDimensional ℂ K}
  have : Nonempty Idx := ⟨⟨⊥, inferInstance⟩⟩
  let _ : Preorder Idx := Preorder.lift Subtype.val
  have : IsDirected Idx (· ≤ ·) := ⟨fun F₁ F₂ ↦ by
    have := F₁.property; have := F₂.property
    exact ⟨⟨F₁.val ⊔ F₂.val, inferInstance⟩,
      show F₁.val ≤ F₁.val ⊔ F₂.val from le_sup_left, show F₂.val ≤
          F₁.val ⊔ F₂.val from le_sup_right⟩⟩
  have hex (F : Idx) : ∃ Φ : A →CP (H →L[ℂ] H), (∀ a : A, ‖Φ a‖ ≤ ‖φ ⟨1, hS.one_mem⟩‖ * ‖a‖) ∧
      ∀ s : S, have := F.property; have : CompleteSpace F.val :=
          FiniteDimensional.completeSpace ℂ F.val
        Φ s = F.val.starProjection.comp ((φ s).comp F.val.starProjection) := by
    have := F.property; have : CompleteSpace F.val := FiniteDimensional.completeSpace ℂ F.val
    exact exists_cp_extension_finiteDim_compression S hS φ hφ F.val
  choose ΦF hΦF_bound hΦF_ext using hex
  let Kset (a : A) : Set (H →WOT[ℂ] H) :=
    ContinuousLinearMapWOT.ofCLM '' Metric.closedBall 0 (‖φ ⟨1, hS.one_mem⟩‖ * ‖a‖)
  have hK_cpct : IsCompact (Set.pi Set.univ Kset) := isCompact_univ_pi fun a ↦
    ContinuousLinearMapWOT.isCompact_image_ofCLM_closedBall 0 (‖φ ⟨1, hS.one_mem⟩‖ * ‖a‖)
  let net : Idx → (∀ a : A, H →WOT[ℂ] H) := fun F a ↦ ContinuousLinearMapWOT.ofCLM (ΦF F a)
  have hle_p : Filter.map net Filter.atTop ≤ Filter.principal (Set.pi Set.univ Kset) :=
    Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Filter.Eventually.of_forall fun F a _ ↦
      ⟨ΦF F a, by simp [Metric.mem_closedBall, dist_zero_right, hΦF_bound F a], rfl⟩))
  have : Filter.NeBot (Filter.atTop : Filter Idx) := Filter.atTop_neBot
  obtain ⟨Φ₀, -, hΦ₀_cl⟩ := hK_cpct.exists_clusterPt hle_p
  let Φfun : A → (H →L[ℂ] H) := fun a ↦ ContinuousLinearMapWOT.toCLM (Φ₀ a)
  have hcont_eval (a : A) (x y : H) :
      Continuous fun Ψ : (∀ a : A, H →WOT[ℂ] H) ↦ ⟪x, ContinuousLinearMapWOT.toCLM (Ψ a) y⟫_ℂ :=
    (ContinuousLinearMapWOT.continuous_inner_apply (𝕜 := ℂ) continuous_id y x).comp
      (continuous_apply a)
  have hcl_map {g : (∀ a : A, H →WOT[ℂ] H) → ℂ} (hg : Continuous g) :
      ClusterPt (g Φ₀) (Filter.map (fun F ↦ g (net F)) Filter.atTop) := by
    have h := hΦ₀_cl.map hg.continuousAt Filter.tendsto_map
    rwa [Filter.map_map] at h
  let ΦL : A →ₗ[ℂ] (H →L[ℂ] H) :=
    { toFun := Φfun
      map_add' := fun a b ↦ by
        ext v; apply ext_inner_left ℂ; intro u
        have hg_cl := hcl_map
          ((hcont_eval (a + b) u v).sub ((hcont_eval a u v).add (hcont_eval b u v)))
        have h0 := clusterPt_eq_of_eventually_eq (c₀ := 0) hg_cl
          (Filter.Eventually.of_forall fun F ↦ by simp [net, map_add])
        simpa [Φfun, sub_eq_zero, inner_add_right] using h0
      map_smul' := fun c a ↦ by
        ext v; apply ext_inner_left ℂ; intro u
        have hg_cl := hcl_map
          ((hcont_eval (c • a) u v).sub ((continuous_const (y := c)).mul (hcont_eval a u v)))
        have h0 := clusterPt_eq_of_eventually_eq (c₀ := 0) hg_cl
          (Filter.Eventually.of_forall fun F ↦ by simp [net, map_smul])
        simpa [Φfun, sub_eq_zero, inner_smul_right] using h0 }
  have hΦ_cp : ∀ (k : ℕ) (M : _root_.CStarMatrix (Fin k) (Fin k) A), 0 ≤ M → 0 ≤ M.map ΦL := by
    intro k M hM
    rw [PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM]
    intro ξ
    let qForm (Ψ : ∀ a : A, H →WOT[ℂ] H) : ℂ := ∑ p, ∑ q, ⟪ξ p, (Ψ (M p q)).toCLM (ξ q)⟫_ℂ
    have hg_cl : ClusterPt (qForm Φ₀) (Filter.map (fun F ↦ qForm (net F)) Filter.atTop) :=
      hcl_map (continuous_finsetSum Finset.univ fun p _ ↦
        continuous_finsetSum Finset.univ fun q _ ↦ hcont_eval (M p q) (ξ p) (ξ q))
    have hg_nonneg (F : Idx) : 0 ≤ qForm (net F) := by
      simpa only [qForm, net, ContinuousLinearMapWOT.toCLM_ofCLM,
        _root_.CStarMatrix.map_apply] using
        (PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM (M.map (ΦF F))).mp
          ((ΦF F).map_cstarMatrix_nonneg M hM) ξ
    have hcl_re : ClusterPt (qForm Φ₀).re
        (Filter.map (fun F ↦ (qForm (net F)).re) Filter.atTop) := by
      have h := hg_cl.map Complex.continuous_re.continuousAt Filter.tendsto_map
      rwa [Filter.map_map] at h
    have hcl_im : ClusterPt (qForm Φ₀).im
        (Filter.map (fun F ↦ (qForm (net F)).im) Filter.atTop) := by
      have h := hg_cl.map Complex.continuous_im.continuousAt Filter.tendsto_map
      rwa [Filter.map_map] at h
    refine Complex.le_def.mpr ⟨isClosed_Ici.closure_subset (hcl_re.mem_closure_of_mem
      (s := Set.Ici (0 : ℝ)) (Filter.eventually_map.mpr (Filter.Eventually.of_forall fun F ↦
        (Complex.le_def.mp (hg_nonneg F)).1))),
      (clusterPt_eq_of_eventually_eq hcl_im (Filter.Eventually.of_forall fun F ↦
        (Complex.le_def.mp (hg_nonneg F)).2.symm)).symm⟩
  refine ⟨⟨ΦL, hΦ_cp⟩, fun s ↦ ?_⟩
  ext v; apply ext_inner_left ℂ; intro u
  let F₀ : Idx := ⟨_root_.Submodule.span ℂ ({u, v} : Set H),
    FiniteDimensional.span_of_finite ℂ (Set.toFinite {u, v})⟩
  refine clusterPt_eq_of_eventually_eq (hcl_map (hcont_eval (s : A) u v)) ?_
  filter_upwards [Filter.eventually_ge_atTop F₀] with F hF
  rw [show ContinuousLinearMapWOT.toCLM (net F (s : A)) = ΦF F s from
    ContinuousLinearMapWOT.toCLM_ofCLM _]
  have := F.property; have : CompleteSpace F.val := FiniteDimensional.completeSpace ℂ F.val
  have huP : F.val.starProjection u = u :=
    _root_.Submodule.starProjection_eq_self_iff.mpr (hF (_root_.Submodule.subset_span (by simp)))
  have hvP : F.val.starProjection v = v :=
    _root_.Submodule.starProjection_eq_self_iff.mpr (hF (_root_.Submodule.subset_span (by simp)))
  rw [hΦF_ext F s, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hvP,
    ← F.val.inner_starProjection_left_eq_right u (φ s v), huP]

end ArvesonHilbert

end Submodule

/-! ### Section 4: Extension Along Injective Unital `⋆`-Homomorphisms -/

namespace CStarAlgebra

section StarAlgHomExtension

variable {A B H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in
private lemma isOperatorSystem_range (ι : B →⋆ₐ[ℂ] A) :
    PaperLib.Submodule.IsOperatorSystem (LinearMap.range ι.toLinearMap) :=
  ⟨⟨1, map_one ι⟩, fun _ ⟨b, hb⟩ ↦ ⟨star b, by rw [← hb]; exact map_star ι b⟩⟩

/-- **Krein's extension theorem along an injective unital `⋆`-homomorphism**: any positive linear
functional on a unital C⋆-algebra `B` embedded via an injective unital `⋆`-homomorphism
`ι : B →⋆ₐ[ℂ] A` extends to a positive continuous linear functional on `A`. -/
theorem exists_positiveLinearMap_extension {ι : B →⋆ₐ[ℂ] A} (hι : Function.Injective ι)
    (f : B →ₚ[ℂ] ℂ) :
    ∃ g : A →L[ℂ] ℂ, Monotone g ∧ ∀ b : B, g (ι b) = f b := by
  let S : _root_.Submodule ℂ A := LinearMap.range ι.toLinearMap
  let e : S ≃ₗ[ℂ] B := (LinearEquiv.ofInjective ι.toLinearMap hι).symm
  have he_ι (b : B) : e ⟨ι b, ⟨b, rfl⟩⟩ = b :=
    (LinearEquiv.ofInjective ι.toLinearMap hι).symm_apply_apply b
  have hι_e (x : S) : ι (e x) = x.val :=
    congrArg Subtype.val ((LinearEquiv.ofInjective ι.toLinearMap hι).apply_symm_apply x)
  have hf_pos : ∀ x : S, 0 ≤ (x : A) → 0 ≤ (f.toLinearMap.comp e.toLinearMap) x := by
    intro x hx
    have hxB : 0 ≤ e x :=
      (NonUnitalStarAlgHom.map_le_map_iff ι.toNonUnitalStarAlgHom hι).mp
        (by
          rw [map_zero]
          change 0 ≤ ι (e x)
          rw [hι_e x]
          exact hx)
    exact map_nonneg f hxB
  obtain ⟨g, hg_pos, hg_ext⟩ := PaperLib.Submodule.exists_positive_extension_of_isOperatorSystem
    S (isOperatorSystem_range ι) (f.toLinearMap.comp e.toLinearMap) hf_pos
  refine ⟨g, (monotone_iff_map_nonneg g).mpr hg_pos, fun b ↦ ?_⟩
  have h := hg_ext ⟨ι b, ⟨b, rfl⟩⟩
  change g (ι b) = f.toLinearMap b
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he_ι b] using h

/-- **Arveson's Extension Theorem along an injective unital `⋆`-homomorphism**: any completely
positive map `Φ : B →CP (H →L[ℂ] H)` on a unital C⋆-algebra `B` embedded via an injective unital
`⋆`-homomorphism `ι : B →⋆ₐ[ℂ] A` extends to a completely positive map `Ψ : A →CP (H →L[ℂ] H)`. -/
theorem arveson_extension {ι : B →⋆ₐ[ℂ] A} (hι : Function.Injective ι)
    (Φ : B →CP (H →L[ℂ] H)) :
    ∃ Ψ : A →CP (H →L[ℂ] H), ∀ b : B, Ψ (ι b) = Φ b := by
  let S : _root_.Submodule ℂ A := LinearMap.range ι.toLinearMap
  let e : S ≃ₗ[ℂ] B := (LinearEquiv.ofInjective ι.toLinearMap hι).symm
  have he_ι (b : B) : e ⟨ι b, ⟨b, rfl⟩⟩ = b :=
    (LinearEquiv.ofInjective ι.toLinearMap hι).symm_apply_apply b
  have hι_e (x : S) : ι (e x) = x.val :=
    congrArg Subtype.val ((LinearEquiv.ofInjective ι.toLinearMap hι).apply_symm_apply x)
  let φ : S →ₗ[ℂ] (H →L[ℂ] H) := Φ.toLinearMap.comp e.toLinearMap
  have hφ_cp : PaperLib.Submodule.IsCompletelyPositiveOn S φ := by
    intro k M hM
    let ιM : _root_.CStarMatrix (Fin k) (Fin k) B →⋆ₙₐ[ℂ] _root_.CStarMatrix (Fin k) (Fin k) A :=
      _root_.CStarMatrix.mapₙₐ ι.toNonUnitalStarAlgHom
    have hιM_inj : Function.Injective ιM := fun X Y h ↦ by
      ext i j; exact hι (congrArg (fun Z : _root_.CStarMatrix (Fin k) (Fin k) A ↦ Z i j) h)
    have hMe_map : ιM (M.map e.toLinearMap) = M.map S.subtype := by
      ext i j; exact hι_e (M i j)
    have hMe_pos : 0 ≤ M.map e.toLinearMap :=
      (NonUnitalStarAlgHom.map_le_map_iff ιM hιM_inj).mp
        (by simpa only [map_zero, hMe_map] using hM)
    have hEq : M.map φ = (M.map e.toLinearMap).map Φ := by ext i j; rfl
    rw [hEq]
    exact Φ.map_cstarMatrix_nonneg (M.map e.toLinearMap) hMe_pos
  obtain ⟨Ψ, hΨ_ext⟩ := PaperLib.Submodule.exists_cp_extension_hilbert
    S (isOperatorSystem_range ι) φ hφ_cp
  refine ⟨Ψ, fun b ↦ ?_⟩
  have h := hΨ_ext ⟨ι b, ⟨b, rfl⟩⟩
  change Ψ (ι b) = Φ.toLinearMap b
  simpa only [φ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he_ι b] using h

/-- **Finite-dimensional Arveson extension theorem along an injective unital `⋆`-homomorphism**:
any completely positive map from `B` into bounded operators on `EuclideanSpace ℂ (Fin n)` extends
along an injective unital `⋆`-homomorphism `ι : B →⋆ₐ[ℂ] A` to a completely positive map on `A`. -/
theorem arveson_extension_euclideanSpace {n : ℕ} {ι : B →⋆ₐ[ℂ] A} (hι : Function.Injective ι)
    (Φ : B →CP (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) :
    ∃ Ψ : A →CP (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)),
      ∀ b : B, Ψ (ι b) = Φ b :=
  arveson_extension hι Φ

end StarAlgHomExtension

end CStarAlgebra

end PaperLib

end
