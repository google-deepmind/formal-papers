/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Lie.SymplecticContraction
public import TauCeti.Algebra.Lie.HighestWeight.Verma

import PaperLib.RepresentationTheory.Lie.LocallyNilpotentIrreducible
import PaperLib.RepresentationTheory.Lie.SymplecticExteriorDeriv
import TauCeti.Algebra.Lie.HighestWeight.CompleteReducibility
import TauCeti.Algebra.Lie.HighestWeight.FiniteDimensional
import TauCeti.Algebra.Lie.HighestWeight.Trivial
import TauCeti.Algebra.Lie.Sl2.RangeKer
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Fundamental Representations of the Symplectic Lie Algebra `sp (Fin n) K`

This module constructs concrete realizations of all fundamental irreducible representations
`L(fundWeightOrZero n K k)` (`0 ≤ k ≤ n`) of the symplectic Lie algebra
`LieAlgebra.Symplectic.sp (Fin n) K` over any field `K` of characteristic zero, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. `L(0)` is the one-dimensional trivial representation `⋀[K]^0 (stdSpace n K)` (`k = 0`).
2. `L(ω₀)` is the `2n`-dimensional standard representation `stdSpace n K := Fin n ⊕ Fin n → K`
   (`k = 1`, `0 < n`).
3. `L(ω_{k-1})` (`2 ≤ k ≤ n`) is the kernel of the `sp (Fin n) K`-equivariant symplectic
   contraction homomorphism `symplecticContractHom n K k`.

## Main definitions

* `LieAlgebra.Symplectic.stdBasisZero`: the first standard basis vector `e₀` in `stdSpace n K`
  (`0 < n`).
* `LieAlgebra.Symplectic.topFundWedge`: the fundamental highest weight wedge
  `e₀ ∧ ⋯ ∧ e_{m-1} ∈ ⋀[K]^m (stdSpace n K)` (`m ≤ n`).

## Main results

* `LieAlgebra.Symplectic.isTrivial_irreducibleQuotient_zero`,
  `LieAlgebra.Symplectic.finrank_irreducibleQuotient_zero`,
  `LieAlgebra.Symplectic.nonempty_lieModuleEquiv_irreducibleQuotient_zero_of_isTrivial`,
  `LieAlgebra.Symplectic.isIrreducible_extPowerZero`,
  `LieAlgebra.Symplectic.nonempty_lieModuleEquiv_irreducibleQuotient_extPowerZero`: trivial
  fundamental representation `L(0) ≃ ⋀[K]^0 (stdSpace n K)`.
* `LieAlgebra.Symplectic.isHighestWeightVector_stdBasisZero`,
  `LieAlgebra.Symplectic.isIrreducible_stdSpace`,
  `LieAlgebra.Symplectic.nonempty_lieModuleEquiv_irreducibleQuotient_stdSpace`: irreducibility
  and highest-weight identification `L(ω₀) ≃ stdSpace n K` (`0 < n`).
* `LieAlgebra.Symplectic.topFundWedge_ne_zero`,
  `LieAlgebra.Symplectic.topFundWedge_mem_ker_symplecticContract`,
  `LieAlgebra.Symplectic.isHighestWeightVector_topFundWedge`,
  `LieAlgebra.Symplectic.exists_eq_smul_topFundWedge_of_isHighestWeightVector_ker`,
  `LieAlgebra.Symplectic.eq_fundWeight_of_isHighestWeightVector_ker`: highest-weight property and
  uniqueness of highest weight vectors in `(symplecticContractHom n K k).ker`.
* `LieAlgebra.Symplectic.isIrreducible_ker_symplecticContract`,
  `LieAlgebra.Symplectic.nonempty_lieModuleEquiv_irreducibleQuotient_ker_symplecticContract`,
  `LieAlgebra.Symplectic.isIrreducible_ker_symplecticContract_fin`,
  `LieAlgebra.Symplectic.nonempty_lieModuleEquiv_irreducibleQuotient_fundWeightOrZero`:
  irreducibility of `ker(θ_k)` and identification `L(fundWeightOrZero n K k) ≃ ker(θ_k)` for all
  `k : Fin (n + 1)`.

## References

* Roger W. Carter, *Lie Algebras of Finite and Affine Type*, Cambridge University Press, 2005,
  Theorem 13.28, doi:10.1017/CBO9780511614910.
* William Fulton and Joe Harris, *Representation Theory: A First Course*, Springer, 2004, §17.2,
  doi:10.1007/978-1-4612-0979-9.
* Vyacheslav Futorny, Santanu Tantubay, *Representations of Hamiltonian Lie algebras*,
  arXiv:2503.00749 (2025) (source licensed under CC BY 4.0).

## Tags

symplectic Lie algebra, fundamental representation, highest weight module, exterior power
-/

public section

open Matrix LieAlgebra LieModule Module

namespace LieAlgebra.Symplectic

open scoped LieAlgebra.Symplectic

/-! ## 1. Trivial (`k = 0`) and standard (`k = 1`) fundamental representations -/

section TrivialAndStandard

variable (n : ℕ) (K : Type*) [Field K] [CharZero K]

/-- `L(0)` carries the trivial action of `sp (Fin n) K`. -/
theorem isTrivial_irreducibleQuotient_zero :
    LieModule.IsTrivial (sp (Fin n) K)
      (TauCeti.irreducibleQuotient (spBase n K) (0 : Dual K (diagCartan n K))) :=
  TauCeti.isTrivial_of_isHighestWeightVector_weight_zero_of_isIrreducible
    (TauCeti.isHighestWeightVector_irreducibleQuotientGenerator (spBase n K) 0)

/-- `L(0)` is one-dimensional over `K`. -/
theorem finrank_irreducibleQuotient_zero :
    Module.finrank K
      (TauCeti.irreducibleQuotient (spBase n K) (0 : Dual K (diagCartan n K))) = 1 :=
  TauCeti.finrank_irreducibleQuotient_zero (spBase n K)

omit [CharZero K] in
private lemma isIrreducible_of_finrank_eq_one {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule (sp (Fin n) K) M] (hdim : Module.finrank K M = 1) :
    LieModule.IsIrreducible K (sp (Fin n) K) M := by
  have _ : FiniteDimensional K M := FiniteDimensional.of_finrank_pos (by omega)
  have _ : Nontrivial M := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank K M)
  refine LieModule.IsIrreducible.mk fun N hN ↦ ?_
  rw [← LieSubmodule.toSubmodule_eq_top]
  have hne : N.toSubmodule ≠ ⊥ := fun h ↦ hN ((LieSubmodule.toSubmodule_eq_bot N).mp h)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hspan_le : (K ∙ v) ≤ N.toSubmodule :=
    (Submodule.span_singleton_le_iff_mem v N.toSubmodule).mpr hv
  have hpos : 1 ≤ Module.finrank K N.toSubmodule := by
    rw [← finrank_span_singleton (K := K) hv0]
    exact Submodule.finrank_mono hspan_le
  have hle : Module.finrank K N.toSubmodule ≤ Module.finrank K M := Submodule.finrank_le _
  exact Submodule.eq_top_of_finrank_eq (by omega)

/-- Any one-dimensional trivial `sp (Fin n) K`-module is isomorphic to `L(0)`. -/
theorem nonempty_lieModuleEquiv_irreducibleQuotient_zero_of_isTrivial
    {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule (sp (Fin n) K) M]
    [LieModule K (sp (Fin n) K) M] [LieModule.IsTrivial (sp (Fin n) K) M]
    (hdim : Module.finrank K M = 1) :
    Nonempty
      (TauCeti.irreducibleQuotient (spBase n K) (0 : Dual K (diagCartan n K)) ≃ₗ⁅K,sp (Fin n) K⁆
        M) := by
  have _ : LieModule.IsIrreducible K (sp (Fin n) K) M := isIrreducible_of_finrank_eq_one n K hdim
  have _ : Nontrivial M := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank K M)
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  have hhw : TauCeti.IsHighestWeightVector (spBase n K) (0 : Dual K (diagCartan n K)) v :=
    TauCeti.isHighestWeightVector_iff.mpr ⟨hv,
      fun h ↦ by simp [LieModule.IsTrivial.trivial],
      fun x _ ↦ by simp [LieModule.IsTrivial.trivial]⟩
  exact TauCeti.nonempty_lieModuleEquiv_of_isHighestWeightVector
    (TauCeti.isHighestWeightVector_irreducibleQuotientGenerator (spBase n K) 0) hhw

omit [CharZero K] in
/-- `⋀[K]^0 (stdSpace n K)` is an irreducible `sp (Fin n) K`-module. -/
theorem isIrreducible_extPowerZero :
    LieModule.IsIrreducible K (sp (Fin n) K) (⋀[K]^0 (stdSpace n K)) :=
  isIrreducible_of_finrank_eq_one n K (by rw [exteriorPower.finrank_eq, Nat.choose_zero_right])

/-- `L(0)` is isomorphic to `⋀[K]^0 (stdSpace n K)`. -/
theorem nonempty_lieModuleEquiv_irreducibleQuotient_extPowerZero :
    Nonempty
      (TauCeti.irreducibleQuotient (spBase n K) (0 : Dual K (diagCartan n K)) ≃ₗ⁅K,sp (Fin n) K⁆
        ⋀[K]^0 (stdSpace n K)) :=
  nonempty_lieModuleEquiv_irreducibleQuotient_zero_of_isTrivial n K
    (by rw [exteriorPower.finrank_eq, Nat.choose_zero_right])

/-- The first standard basis vector `e₀ = Pi.single (.inl 0) 1` in `stdSpace n K` (`0 < n`). -/
noncomputable def stdBasisZero (hn : 0 < n) : stdSpace n K :=
  Pi.single (.inl ⟨0, hn⟩) 1

omit [CharZero K] in
/-- `stdBasisZero n K hn` is nonzero. -/
@[simp]
theorem stdBasisZero_ne_zero (hn : 0 < n) : stdBasisZero n K hn ≠ 0 := fun h ↦ by
  have h0 := congrFun h (.inl ⟨0, hn⟩)
  simp [stdBasisZero] at h0

omit [CharZero K] in
private lemma val_diagCartan_eq_diagonal (h : diagCartan n K) :
    ((h : sp (Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
      Matrix.diagonal (Sum.elim ((diagCartanEquiv n K).symm h)
        (-((diagCartanEquiv n K).symm h))) := by
  have hh := congrArg (fun u : diagCartan n K ↦
    ((u : sp (Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K))
    ((diagCartanEquiv n K).apply_symm_apply h)
  rw [val_diagCartanEquiv] at hh; exact hh.symm

omit [CharZero K] in
private lemma mulVec_diagCartan_single_inl (h : diagCartan n K) (i : Fin n) :
    ((h : sp (Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *ᵥ Pi.single (.inl i) 1 =
      eps n K i h • Pi.single (.inl i) 1 := by
  rw [val_diagCartan_eq_diagonal n K h]
  ext p
  by_cases hp : p = .inl i
  · subst hp; simp [Matrix.mulVec_diagonal]
  · simp [Matrix.mulVec_diagonal, Pi.single_eq_of_ne hp]

/-- For `0 < n`, `stdBasisZero n K hn` is a highest weight vector of weight `ω₀ = ε₀` in
`stdSpace n K`. -/
theorem isHighestWeightVector_stdBasisZero (hn : 0 < n) :
    TauCeti.IsHighestWeightVector (spBase n K) (fundWeight n K ⟨0, hn⟩)
      (stdBasisZero n K hn) := by
  refine TauCeti.isHighestWeightVector_iff_forall_rootSpace.mpr
    ⟨stdBasisZero_ne_zero n K hn, fun h ↦ ?_, fun α hα x hx ↦ ?_⟩
  · have hfw : fundWeight n K ⟨0, hn⟩ h = eps n K ⟨0, hn⟩ h := by
      rw [fundWeight_apply]
      have hiic : Finset.Iic (⟨0, hn⟩ : Fin n) = {⟨0, hn⟩} := by
        ext i; simp [Fin.le_def, Fin.ext_iff]
      simp [hiic]
    change ((h : sp (Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *ᵥ
      stdBasisZero n K hn = _
    rw [stdBasisZero, mulVec_diagCartan_single_inl, hfw]
  · rcases (mem_posRoots_spBase_iff n K α).mp hα with ⟨i, j, hij, hlin⟩ | ⟨i, j, _, hlin⟩
    · have hxmem :
          x ∈ (rootSpace (diagCartan n K) (eps n K i - eps n K j : Dual K _)).toSubmodule := by
        change x ∈ rootSpace (diagCartan n K) (eps n K i - eps n K j : Dual K _)
        rw [← hlin]; exact hx
      rw [rootSpace_diff_eq_span n K hij.ne] at hxmem
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxmem
      have hj0 : j ≠ ⟨0, hn⟩ := fun heq ↦ by
        have : i.val < j.val := hij; rw [heq] at this; simp at this
      rw [smul_lie, sp_lie_stdSpace, val_rootVecDiff, Matrix.sub_mulVec, stdBasisZero,
        Matrix.mulVec_single_one, Matrix.mulVec_single_one]
      have hsub :
          (Matrix.single (Sum.inl i : Fin n ⊕ Fin n) (Sum.inl j : Fin n ⊕ Fin n) (1 : K)).col
              (Sum.inl ⟨0, hn⟩) -
            (Matrix.single (Sum.inr j : Fin n ⊕ Fin n) (Sum.inr i : Fin n ⊕ Fin n) (1 : K)).col
              (Sum.inl ⟨0, hn⟩) =
            0 := by
        ext p; simp [hj0]
      rw [hsub, smul_zero]
    · have hxmem :
          x ∈ (rootSpace (diagCartan n K) (eps n K i + eps n K j : Dual K _)).toSubmodule := by
        change x ∈ rootSpace (diagCartan n K) (eps n K i + eps n K j : Dual K _)
        rw [← hlin]; exact hx
      rw [rootSpace_posSum_eq_span n K i j] at hxmem
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxmem
      rw [smul_lie, sp_lie_stdSpace, val_rootVecPosSum, Matrix.add_mulVec, stdBasisZero,
        Matrix.mulVec_single_one, Matrix.mulVec_single_one]
      have hadd :
          (Matrix.single (Sum.inl i : Fin n ⊕ Fin n) (Sum.inr j : Fin n ⊕ Fin n) (1 : K)).col
              (Sum.inl ⟨0, hn⟩) +
            (Matrix.single (Sum.inl j : Fin n ⊕ Fin n) (Sum.inr i : Fin n ⊕ Fin n) (1 : K)).col
              (Sum.inl ⟨0, hn⟩) =
            0 := by
        ext p; simp
      rw [hadd, smul_zero]

omit [CharZero K] in
/-- For `0 < n`, the standard representation `stdSpace n K` is irreducible over `sp (Fin n) K`. -/
theorem isIrreducible_stdSpace (hn : 0 < n) :
    LieModule.IsIrreducible K (sp (Fin n) K) (stdSpace n K) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  infer_instance

/-- For `0 < n`, the irreducible highest weight module `L(ω₀)` is isomorphic to `stdSpace n K`. -/
theorem nonempty_lieModuleEquiv_irreducibleQuotient_stdSpace (hn : 0 < n) :
    Nonempty
      (TauCeti.irreducibleQuotient (spBase n K) (fundWeight n K ⟨0, hn⟩) ≃ₗ⁅K,sp (Fin n) K⁆
        stdSpace n K) := by
  have _ := isIrreducible_stdSpace n K hn
  exact TauCeti.nonempty_lieModuleEquiv_of_isHighestWeightVector
    (TauCeti.isHighestWeightVector_irreducibleQuotientGenerator (spBase n K)
      (fundWeight n K ⟨0, hn⟩))
    (isHighestWeightVector_stdBasisZero n K hn)

end TrivialAndStandard

/-! ## 2. Fundamental representations `ker(θ_k)` (`2 ≤ k ≤ n`) and unified `Fin (n + 1)` API -/

section KernelFundamental

variable (n : ℕ) (K : Type*) [Field K] [CharZero K]

/-- The highest weight vector `e₀ ∧ ⋯ ∧ e_{m-1} ∈ ⋀[K]^m (stdSpace n K)` (`m ≤ n`). -/
noncomputable def topFundWedge (m : ℕ) (hm : m ≤ n) : ⋀[K]^m (stdSpace n K) :=
  exteriorPower.ιMulti K m (fun i : Fin m ↦ Pi.single (.inl (Fin.castLE hm i)) 1)

omit [CharZero K] in
/-- `topFundWedge n K m hm` is nonzero for every `m ≤ n`. -/
theorem topFundWedge_ne_zero (m : ℕ) (hm : m ≤ n) : topFundWedge n K m hm ≠ 0 := by
  rw [topFundWedge, exteriorPower.ιMulti_ne_zero_iff]
  have hcomp :
      (fun i : Fin m ↦ (Pi.single (.inl (Fin.castLE hm i)) (1 : K) : stdSpace n K)) =
        (Pi.basisFun K (Fin n ⊕ Fin n)) ∘ fun i : Fin m ↦ Sum.inl (Fin.castLE hm i) := by
    funext i; simp [Pi.basisFun_apply]
  rw [hcomp]
  refine LinearIndependent.comp (Pi.basisFun K (Fin n ⊕ Fin n)).linearIndependent _ ?_
  intro a b hab
  exact Fin.ext (by simpa using congrArg Fin.val (Sum.inl.inj hab))

omit [CharZero K] in
/-- `topFundWedge n K k hkn` lies in `(symplecticContractHom n K k).ker` for `2 ≤ k ≤ n`. -/
theorem topFundWedge_mem_ker_symplecticContract {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    topFundWedge n K k hkn ∈ (symplecticContractHom n K k).ker := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk2
  rw [LieModuleHom.mem_ker, symplecticContractHom_apply, topFundWedge, symplecticContract_ιMulti]
  refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
  have hdot :
      (Pi.single (.inl (Fin.castLE hkn p)) (1 : K) : stdSpace n K) ⬝ᵥ
        symplecticBar n K (Pi.single (.inl (Fin.castLE hkn q)) 1) = 0 := by
    rw [dotProduct, Fintype.sum_sum_type]; simp [symplecticBar_inl, symplecticBar_inr]
  simp [hdot]

/-- For `1 ≤ k ≤ n`, `topFundWedge n K k hkn` is a highest weight vector of weight `ω_{k-1}`. -/
theorem isHighestWeightVector_topFundWedge {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    TauCeti.IsHighestWeightVector (spBase n K) (fundWeight n K ⟨k - 1, by omega⟩)
      (topFundWedge n K k hkn) := by
  refine TauCeti.isHighestWeightVector_iff_forall_rootSpace.mpr
    ⟨topFundWedge_ne_zero n K k hkn, fun h ↦ ?_, fun α hα x hx ↦ ?_⟩
  · change ⁅(h : sp (Fin n) K), topFundWedge n K k hkn⁆ = _
    rw [topFundWedge, sp_lie_ιMulti]
    have hterm (i : Fin k) :
        exteriorPower.ιMulti K k (Function.update
          (fun r : Fin k ↦ Pi.single (.inl (Fin.castLE hkn r)) (1 : K)) i
          (((h : sp (Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *ᵥ
            Pi.single (.inl (Fin.castLE hkn i)) 1)) =
        eps n K (Fin.castLE hkn i) h •
          exteriorPower.ιMulti K k (fun r : Fin k ↦ Pi.single (.inl (Fin.castLE hkn r)) 1) := by
      rw [mulVec_diagCartan_single_inl, AlternatingMap.map_update_smul, Function.update_eq_self]
    simp_rw [hterm, ← Finset.sum_smul]
    congr 1
    rw [fundWeight_apply]
    let k1 : Fin n := ⟨k - 1, by omega⟩
    have hk1_val : k1.val = k - 1 := rfl
    have hbij :
        (∑ j ∈ Finset.Iic k1, eps n K j h) =
          ∑ i ∈ (Finset.univ : Finset (Fin k)), eps n K (Fin.castLE hkn i) h := by
      refine Finset.sum_bij (fun (j : Fin n) (hj : j ∈ Finset.Iic k1) ↦
        (⟨j.val, by rw [Finset.mem_Iic, Fin.le_def, hk1_val] at hj; omega⟩ : Fin k)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro i _
        exact ⟨Fin.castLE hkn i,
          by simp only [Finset.mem_Iic, Fin.le_def, Fin.val_castLE, hk1_val]; omega,
          Fin.ext rfl⟩
      · intro j _; rfl
    exact hbij.symm
  · rcases (mem_posRoots_spBase_iff n K α).mp hα with ⟨a, b, hab, hlin⟩ | ⟨a, b, _, hlin⟩
    · have hxmem :
          x ∈ (rootSpace (diagCartan n K) (eps n K a - eps n K b : Dual K _)).toSubmodule := by
        change x ∈ rootSpace (diagCartan n K) (eps n K a - eps n K b : Dual K _)
        rw [← hlin]; exact hx
      rw [rootSpace_diff_eq_span n K hab.ne] at hxmem
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxmem
      rw [smul_lie, topFundWedge, sp_lie_ιMulti]
      suffices
          ∑ i : Fin k, exteriorPower.ιMulti K k (Function.update
            (fun r : Fin k ↦ Pi.single (.inl (Fin.castLE hkn r)) (1 : K)) i
            ((rootVecDiff n K a b : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *ᵥ
              Pi.single (.inl (Fin.castLE hkn i)) 1)) = 0 by
        rw [this, smul_zero]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hmv :
          (rootVecDiff n K a b : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *ᵥ
            Pi.single (.inl (Fin.castLE hkn i)) 1 =
          if b = Fin.castLE hkn i then Pi.single (.inl a) 1 else 0 := by
        rw [val_rootVecDiff, Matrix.sub_mulVec, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
        ext p
        by_cases hbi : b = Fin.castLE hkn i
        · subst hbi; simp [Matrix.single_apply, Pi.single_apply, eq_comm]
        · simp [hbi]
      rw [hmv]
      split_ifs with hbi
      · have ha_lt : a.val < k := by
          have : a.val < b.val := hab; rw [hbi] at this; exact lt_trans this i.isLt
        let i₀ : Fin k := ⟨a.val, ha_lt⟩
        have hi₀i : i₀ ≠ i := fun heq ↦ by
          have := congrArg Fin.val heq
          have : a.val < b.val := hab; rw [hbi] at this; simp [i₀] at *; omega
        refine (exteriorPower.ιMulti K k).map_eq_zero_of_eq _ (i := i₀) (j := i) ?_ hi₀i
        rw [Function.update_of_ne hi₀i, Function.update_self]; rfl
      · exact (exteriorPower.ιMulti K k).map_update_zero _ _
    · have hxmem :
          x ∈ (rootSpace (diagCartan n K) (eps n K a + eps n K b : Dual K _)).toSubmodule := by
        change x ∈ rootSpace (diagCartan n K) (eps n K a + eps n K b : Dual K _)
        rw [← hlin]; exact hx
      rw [rootSpace_posSum_eq_span n K a b] at hxmem
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxmem
      rw [smul_lie, topFundWedge, sp_lie_ιMulti]
      suffices
          ∑ i : Fin k, exteriorPower.ιMulti K k (Function.update
            (fun r : Fin k ↦ Pi.single (.inl (Fin.castLE hkn r)) (1 : K)) i
            ((rootVecPosSum n K a b : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *ᵥ
              Pi.single (.inl (Fin.castLE hkn i)) 1)) = 0 by
        rw [this, smul_zero]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hmv :
          (rootVecPosSum n K a b : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *ᵥ
            Pi.single (.inl (Fin.castLE hkn i)) 1 = 0 := by
        rw [val_rootVecPosSum, Matrix.add_mulVec, Matrix.mulVec_single_one,
          Matrix.mulVec_single_one]
        ext p; simp
      rw [hmv]; exact (exteriorPower.ιMulti K k).map_update_zero _ _

private lemma posSum_mem_posRoots_spBase (a b : Fin n) :
    (⟨posSumWeight n K a b, by
        simpa [LieSubalgebra.root] using posSumWeight_isNonZero n K a b⟩ :
        (diagCartan n K).root) ∈
      TauCeti.posRoots (IsKilling.rootSystem (diagCartan n K)) (spBase n K) := by
  classical
  rw [mem_posRoots_spBase_iff]
  rcases le_total a b with hab | hba
  · exact .inr ⟨a, b, hab, by rw [toLinear_posSumWeight]⟩
  · exact .inr ⟨b, a, hba, by rw [toLinear_posSumWeight, add_comm]⟩

private lemma diff_mem_posRoots_spBase {a b : Fin n} (hab : a < b) :
    (⟨diffWeight n K hab.ne, by
        simpa [LieSubalgebra.root] using diffWeight_isNonZero n K hab.ne⟩ :
        (diagCartan n K).root) ∈
      TauCeti.posRoots (IsKilling.rootSystem (diagCartan n K)) (spBase n K) := by
  classical
  rw [mem_posRoots_spBase_iff]
  exact .inl ⟨a, b, hab, by rw [toLinear_diffWeight]⟩

private lemma coe_lie_eq_zero_derivationOfEnd {k : ℕ} {lam : Dual K (diagCartan n K)}
    {v : (symplecticContractHom n K k).ker}
    (hv : TauCeti.IsHighestWeightVector (spBase n K) lam v)
    {α : (diagCartan n K).root} {X : sp (Fin n) K}
    (hα : α ∈ TauCeti.posRoots (IsKilling.rootSystem (diagCartan n K)) (spBase n K))
    (hX : X ∈ rootSpace (diagCartan n K) (α : diagCartan n K → K)) :
    (ExteriorAlgebra.derivationOfEnd K (stdSpace n K)
        (X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K).mulVecLin :
      Module.End K (ExteriorAlgebra K (stdSpace n K)))
      ((v : ⋀[K]^k (stdSpace n K)) : ExteriorAlgebra K (stdSpace n K)) = 0 := by
  have hval := congrArg (fun z : (symplecticContractHom n K k).ker ↦
    ((z : ⋀[K]^k (stdSpace n K)) : ExteriorAlgebra K (stdSpace n K)))
    (hv.lie_eq_zero_of_mem_rootSpace hα hX)
  rw [ExteriorAlgebra.derivationOfEnd_apply_coe, ← Matrix.toLin'_apply', ← spExtLieHom_apply,
    ← sp_lie_extPower_def]
  simpa only [LieSubmodule.coe_bracket, ZeroMemClass.coe_zero] using hval

private lemma eq_of_exchange_powersetCard {α : Type*} [DecidableEq α] {β : Type*}
    {U : Finset α} {s : ℕ} (f : Finset α → β)
    (hexch : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → ∀ B₀ ⊆ U, a ∉ B₀ → b ∉ B₀ → B₀.card + 1 = s →
      f (insert b B₀) = f (insert a B₀))
    {B₁ B₂ : Finset α} (hB₁ : B₁ ∈ U.powersetCard s) (hB₂ : B₂ ∈ U.powersetCard s) :
    f B₁ = f B₂ := by
  have haux : ∀ m : ℕ, ∀ C₁ C₂ : Finset α,
      C₁ ⊆ U → C₂ ⊆ U → C₁.card = s → C₂.card = s → (C₁ \ C₂).card = m → f C₁ = f C₂ := by
    intro m
    induction m with
    | zero =>
      intro C₁ C₂ _ _ hc1 hc2 hm
      exact congrArg f (Finset.eq_of_subset_of_card_le
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hm)) (by omega))
    | succ m ihm =>
      intro C₁ C₂ hC₁ hC₂ hc1 hc2 hm
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (C₁ \ C₂).card)
      have ha1 : a ∈ C₁ := (Finset.mem_sdiff.mp ha).1
      have ha2 : a ∉ C₂ := (Finset.mem_sdiff.mp ha).2
      have hnot_sub : ¬ C₂ ⊆ C₁ := fun hsub ↦
        ha2 (Finset.eq_of_subset_of_card_le hsub (by omega) ▸ ha1)
      obtain ⟨b, hb2, hb1⟩ := Finset.not_subset.mp hnot_sub
      have hab : a ≠ b := fun h ↦ hb1 (h ▸ ha1)
      let B₀ := C₁.erase a
      let C₁' := insert b B₀
      have haB₀ : a ∉ B₀ := Finset.notMem_erase a C₁
      have hbB₀ : b ∉ B₀ := fun h ↦ hb1 (Finset.mem_of_mem_erase h)
      have hB₀U : B₀ ⊆ U := Finset.Subset.trans (Finset.erase_subset a C₁) hC₁
      have hC₁'U : C₁' ⊆ U := Finset.insert_subset_iff.mpr ⟨hC₂ hb2, hB₀U⟩
      have hc0 : B₀.card + 1 = s := by
        have hpos : 0 < C₁.card := Finset.card_pos.mpr ⟨a, ha1⟩
        rw [Finset.card_erase_of_mem ha1]; omega
      have hc1' : C₁'.card = s := by rw [Finset.card_insert_of_notMem hbB₀]; exact hc0
      have hdiff : (C₁' \ C₂).card = m := by
        have heq : C₁' \ C₂ = (C₁ \ C₂).erase a := by
          ext x
          by_cases hxb : x = b
          · subst hxb; simp [C₁', hb2, hb1]
          · by_cases hxa : x = a
            · subst hxa; simp [C₁', B₀, ha2, haB₀, hab]
            · simp [C₁', B₀, hxb, hxa]
        rw [heq, Finset.card_erase_of_mem ha, hm]; omega
      rw [← Finset.insert_erase ha1,
        ← hexch a (hC₁ ha1) b (hC₂ hb2) hab B₀ hB₀U haB₀ hbB₀ hc0]
      exact ihm C₁' C₂ hC₁'U hC₂ hc1' hc2 hdiff
  exact haux (B₁ \ B₂).card B₁ B₂ (Finset.mem_powersetCard.mp hB₁).1
    (Finset.mem_powersetCard.mp hB₂).1 (Finset.mem_powersetCard.mp hB₁).2
    (Finset.mem_powersetCard.mp hB₂).2 rfl

private lemma lefschetzMap_pow_pureLeftWedge_ne_zero (A : Finset (Fin n)) {r : ℕ}
    (hr : r ≤ Aᶜ.card) :
    (lefschetzMap n K ^ r) (pureLeftWedge n K A) ≠ 0 := by
  classical
  obtain ⟨B_ref, hB_ref⟩ := Finset.powersetCard_nonempty.mpr hr
  intro hzero
  have hrep := congrArg (fun w ↦ (extBasis n K).repr w (setAB n A B_ref)) hzero
  rw [lefschetzMap_pow_pureLeftWedge, ← Nat.cast_smul_eq_nsmul K, map_smul,
    _root_.smul_apply, map_zero, zero_apply] at hrep
  have hsum_ne :
      (extBasis n K).repr (∑ B ∈ Aᶜ.powersetCard r,
        (((∏ b ∈ B, pairCenter n K b : Subalgebra.center K _) : ExteriorAlgebra K _) *
          pureLeftWedge n K A)) (setAB n A B_ref) ≠ 0 := by
    rw [← Basis.coord_apply, map_sum, Finset.sum_eq_single B_ref]
    · have hABp : Disjoint A B_ref :=
        Finset.disjoint_left.mpr fun m hmA hmB ↦
          Finset.mem_compl.mp ((Finset.mem_powersetCard.mp hB_ref).1 hmB) hmA
      obtain ⟨u, hu⟩ := prod_pairCenter_mul_pureLeftWedge n K hABp
      rw [hu, Units.smul_def, map_zsmul, Basis.coord_apply, Basis.repr_self,
        Finsupp.single_eq_same, zsmul_one]
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    · intro B hB hne
      have hAB : Disjoint A B :=
        Finset.disjoint_left.mpr fun m hmA hmB ↦
          Finset.mem_compl.mp ((Finset.mem_powersetCard.mp hB).1 hmB) hmA
      obtain ⟨u, hu⟩ := prod_pairCenter_mul_pureLeftWedge n K hAB
      have hset : setAB n A B_ref ≠ setAB n A B :=
        fun h ↦ hne ((setAB_inj_right n).mp h).symm
      rw [hu, Units.smul_def, map_zsmul, Basis.coord_apply, Basis.repr_self,
        Finsupp.single_eq_of_ne hset, zsmul_zero]
    · intro hnotMem; exact absurd hB_ref hnotMem
  rw [smul_eq_mul, mul_eq_zero] at hrep
  exact hsum_ne (hrep.resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))

private lemma eq_filter_lt_of_downward_closed {k : ℕ} (hkn : k ≤ n) {A : Finset (Fin n)}
    (hcard : A.card = k) (hinit : ∀ i j : Fin n, i < j → j ∈ A → i ∈ A) :
    A = Finset.univ.filter (fun i : Fin n ↦ i.val < k) := by
  let A₀ := Finset.univ.filter (fun i : Fin n ↦ i.val < k)
  have hA₀_card : A₀.card = k := by
    have hf_eq : A₀ = Finset.univ.image (Fin.castLE hkn) := by
      ext i; simp only [A₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨r, hr⟩ ↦ by rw [← hr]; exact r.isLt⟩
    rw [hf_eq, Finset.card_image_of_injective _ (Fin.castLE_injective hkn), Finset.card_fin]
  have hsub : A ⊆ A₀ := by
    intro j hj; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ j, ?_⟩
    by_contra hj_ge
    have hle : k ≤ j.val := Nat.le_of_not_lt hj_ge
    have hsub_init : A₀ ⊆ A := fun i hi ↦
      hinit i j (Fin.lt_def.mpr (Nat.lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hle)) hj
    have hj_nmem : j ∉ A₀ := fun h ↦ hj_ge (Finset.mem_filter.mp h).2
    have hle_card : A₀.card < A.card :=
      Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub_init |>.mpr ⟨j, hj, hj_nmem⟩)
    omega
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [hA₀_card, hcard]

/-- Every highest weight vector in `ker(θ_k)` (`k ≤ n`) is a nonzero scalar multiple of
`topFundWedge n K k hkn`. -/
theorem exists_eq_smul_topFundWedge_of_isHighestWeightVector_ker {k : ℕ} (hkn : k ≤ n)
    {lam : Dual K (diagCartan n K)} {v : (symplecticContractHom n K k).ker}
    (hv : TauCeti.IsHighestWeightVector (spBase n K) lam v) :
    ∃ c : K, c ≠ 0 ∧ (v : ⋀[K]^k (stdSpace n K)) = c • topFundWedge n K k hkn := by
  classical
  -- Step 1: Collect the contraction, Cartan, and positive-root identities on `v_ext`.
  let v_ext : ExteriorAlgebra K (stdSpace n K) :=
    ((v : ⋀[K]^k (stdSpace n K)) : ExteriorAlgebra K (stdSpace n K))
  have hv_ne : v_ext ≠ 0 := fun h ↦ hv.ne_zero (Subtype.ext (Subtype.ext h))
  have hv_contract : extAlgContract n K v_ext = 0 := by
    have h := congrArg (fun z : ⋀[K]^(k - 2) (stdSpace n K) ↦
      (z : ExteriorAlgebra K (stdSpace n K))) (LieModuleHom.mem_ker.mp v.property)
    simpa [symplecticContractHom_apply, coe_symplecticContract_apply] using h
  have hv_cartan (m : Fin n) :
      (ExteriorAlgebra.derivationOfEnd K (stdSpace n K)
          ((cartanGenDiag n K m : sp (Fin n) K) :
            Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K).mulVecLin :
        Module.End K (ExteriorAlgebra K (stdSpace n K))) v_ext =
      lam (cartanGenDiag n K m) • v_ext := by
    have hval := congrArg (fun z : (symplecticContractHom n K k).ker ↦
      ((z : ⋀[K]^k (stdSpace n K)) : ExteriorAlgebra K (stdSpace n K)))
      (hv.lie_eq_smul (cartanGenDiag n K m))
    dsimp only [v_ext]
    rw [ExteriorAlgebra.derivationOfEnd_apply_coe, ← Matrix.toLin'_apply', ← spExtLieHom_apply,
      ← sp_lie_extPower_def]
    simpa only [LieSubmodule.coe_bracket, LieSubalgebra.coe_bracket_of_module, SetLike.val_smul,
      Submodule.coe_smul_of_tower] using hval
  have hv_posLong (b : Fin n) :
      (ExteriorAlgebra.derivationOfEnd K (stdSpace n K)
          (rootVecPosLong n K b : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K).mulVecLin :
        Module.End K (ExteriorAlgebra K (stdSpace n K))) v_ext = 0 := by
    have h1 : (posSumWeight n K b b).toLinear = (2 : K) • eps n K b := by
      rw [toLinear_posSumWeight]; ext h; simp [two_mul]
    exact coe_lie_eq_zero_derivationOfEnd n K hv (posSum_mem_posRoots_spBase n K b b)
      (h1 ▸ rootVecPosLong_mem_rootSpace n K b)
  have hv_posSum (a b : Fin n) :
      (ExteriorAlgebra.derivationOfEnd K (stdSpace n K)
          (rootVecPosSum n K a b : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K).mulVecLin :
        Module.End K (ExteriorAlgebra K (stdSpace n K))) v_ext = 0 :=
    coe_lie_eq_zero_derivationOfEnd n K hv (posSum_mem_posRoots_spBase n K a b) <| by
      change rootVecPosSum n K a b ∈ rootSpace (diagCartan n K) (posSumWeight n K a b).toLinear
      rw [toLinear_posSumWeight]
      exact rootVecPosSum_mem_rootSpace n K a b
  have hv_diff {i j : Fin n} (hij : i < j) :
      (ExteriorAlgebra.derivationOfEnd K (stdSpace n K)
          (rootVecDiff n K i j : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K).mulVecLin :
        Module.End K (ExteriorAlgebra K (stdSpace n K))) v_ext = 0 :=
    coe_lie_eq_zero_derivationOfEnd n K hv (diff_mem_posRoots_spBase n K hij) <| by
      change rootVecDiff n K i j ∈ rootSpace (diagCartan n K) (diffWeight n K hij.ne).toLinear
      rw [toLinear_diffWeight]
      exact rootVecDiff_mem_rootSpace n K i j
  -- Step 2: Long positive roots force every `inr b` in the support to be paired with `inl b`.
  have hv_inr (S : Finset (Fin n ⊕ₗ Fin n)) (hS : (extBasis n K).repr v_ext S ≠ 0)
      (b : Fin n) (hbinr : toLex (Sum.inr b) ∈ S) : toLex (Sum.inl b) ∈ S := by
    by_contra hbinl
    have hu := repr_unitExtDeriv_offDiag n K
      (by simp : (Sum.inl b : Fin n ⊕ Fin n) ≠ Sum.inr b) v_ext hbinr hbinl
    have hzero : (extBasis n K).repr (unitExtDeriv n K (.inl b) (.inr b) v_ext)
        (insert (toLex (Sum.inl b)) (S.erase (toLex (Sum.inr b)))) = 0 := by
      rw [← rootVecPosLong_eq_unitExtDeriv, hv_posLong b, map_zero, zero_apply]
    rw [hzero, Units.smul_def, zsmul_eq_mul, eq_comm, mul_eq_zero] at hu
    exact hS (hu.resolve_left (Int.cast_ne_zero.mpr (Units.ne_zero _)))
  -- Step 3: Cartan eigenvalues fix the unmatched set `A` and restrict support to `setAB n A B`.
  let A : Finset (Fin n) := Finset.univ.filter fun m ↦ lam (cartanGenDiag n K m) = 1
  have hv_card (S : Finset (Fin n ⊕ₗ Fin n)) (hS : (extBasis n K).repr v_ext S ≠ 0) :
      S.card = k := by
    by_contra hne
    exact hS (repr_extBasis_eq_zero_of_card_ne n K (v : ⋀[K]^k (stdSpace n K)) hne)
  have hv_match (S : Finset (Fin n ⊕ₗ Fin n)) (hS : (extBasis n K).repr v_ext S ≠ 0)
      (m : Fin n) : toLex (Sum.inl m) ∈ S ∧ toLex (Sum.inr m) ∉ S ↔ m ∈ A := by
    have hc := congrArg (fun w ↦ (extBasis n K).repr w S) (hv_cartan m)
    rw [← Basis.coord_apply, ← Basis.coord_apply] at hc
    conv_lhs at hc => rw [← (extBasis n K).sum_repr v_ext, map_sum, map_sum]
    rw [Fintype.sum_eq_single S (fun S' hS' ↦ by
      rw [map_smul, cartanGenDiag_action_extBasis, map_smul, map_smul, Basis.coord_apply,
        Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hS'), smul_zero, smul_zero])] at hc
    rw [map_smul, cartanGenDiag_action_extBasis, map_smul, map_smul, Basis.coord_apply,
      Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one,
      Basis.coord_apply, map_smul, _root_.smul_apply, smul_eq_mul, mul_comm] at hc
    have heig : lam (cartanGenDiag n K m) =
        (if toLex (Sum.inl m) ∈ S then (1 : K) else 0) -
          if toLex (Sum.inr m) ∈ S then (1 : K) else 0 := (mul_right_cancel₀ hS hc).symm
    have hm_inr := hv_inr S hS m
    by_cases h1 : toLex (Sum.inl m) ∈ S <;> by_cases h2 : toLex (Sum.inr m) ∈ S
    · simp [A, heig, h1, h2]
    · simp [A, heig, h1, h2]
    · exact absurd (hm_inr h2) h1
    · simp [A, heig, h1, h2]
  have hv_setAB (S : Finset (Fin n ⊕ₗ Fin n)) (hS : (extBasis n K).repr v_ext S ≠ 0) :
      ∃ B ∈ Aᶜ.powersetCard ((k - A.card) / 2), S = setAB n A B ∧ A.card + 2 * B.card = k := by
    let B : Finset (Fin n) := Finset.univ.filter fun m ↦ toLex (Sum.inr m) ∈ S
    have hB_compl : B ⊆ Aᶜ := fun m hm ↦ by
      rw [Finset.mem_compl, ← hv_match S hS m]; simp [B] at hm; simp [hm]
    have hS_eq : S = setAB n A B := by
      ext x; obtain ⟨p, rfl⟩ := toLex.surjective x
      rcases p with m | m
      · rw [mem_setAB_inl]
        refine ⟨fun h1 ↦ ?_, fun h ↦ h.elim (fun hmA ↦ ((hv_match S hS m).mpr hmA).1)
          (fun hmB ↦ hv_inr S hS m (Finset.mem_filter.mp hmB).2)⟩
        by_cases h2 : toLex (Sum.inr m) ∈ S
        · exact .inr (by simpa [B] using h2)
        · exact .inl ((hv_match S hS m).mp ⟨h1, h2⟩)
      · simp [B, mem_setAB_inr]
    have hAB : Disjoint A B :=
      Finset.disjoint_left.mpr fun m hmA hmB ↦ Finset.mem_compl.mp (hB_compl hmB) hmA
    have hcard_eq : A.card + 2 * B.card = k := by
      rw [← card_setAB n hAB, ← hS_eq]; exact hv_card S hS
    refine ⟨B, Finset.mem_powersetCard.mpr ⟨hB_compl, by omega⟩, hS_eq, hcard_eq⟩
  -- Step 4: Expand `v_ext` in the basis of central pair products times `pureLeftWedge n K A`.
  set s := (k - A.card) / 2
  have hv_prod_basis (B : Finset (Fin n)) (hB : B ∈ Aᶜ.powersetCard s) :
      ∃ c : K, ∃ u : ℤˣ, (extBasis n K).repr v_ext (setAB n A B) = c * (u : K) ∧
        (((∏ b ∈ B, pairCenter n K b : Subalgebra.center K _) : ExteriorAlgebra K _) *
          pureLeftWedge n K A) = (u : K) • extBasis n K (setAB n A B) := by
    have hAB : Disjoint A B :=
      Finset.disjoint_left.mpr fun m hmA hmB ↦
        Finset.mem_compl.mp ((Finset.mem_powersetCard.mp hB).1 hmB) hmA
    obtain ⟨u, hu⟩ := prod_pairCenter_mul_pureLeftWedge n K hAB
    refine ⟨(extBasis n K).repr v_ext (setAB n A B) * ((u⁻¹ : ℤˣ) : K), u, ?_, ?_⟩
    · rw [mul_assoc]; rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    · rwa [Units.smul_def, ← Int.cast_smul_eq_zsmul K] at hu
  choose d u_B hd_eq hu_eq using hv_prod_basis
  let d' : Finset (Fin n) → K := fun B ↦ if hB : B ∈ Aᶜ.powersetCard s then d B hB else 0
  have hv_expand : v_ext = ∑ B ∈ Aᶜ.powersetCard s, d' B •
      (((∏ b ∈ B, pairCenter n K b : Subalgebra.center K _) : ExteriorAlgebra K _) *
        pureLeftWedge n K A) := by
    conv_lhs => rw [← (extBasis n K).sum_repr v_ext]
    rw [← Finset.sum_add_sum_compl ((Aᶜ.powersetCard s).image (setAB n A))]
    have hother : ∑ S ∈ ((Aᶜ.powersetCard s).image (setAB n A))ᶜ,
        (extBasis n K).repr v_ext S • extBasis n K S = 0 := Finset.sum_eq_zero fun S hS ↦ by
      by_cases hrep : (extBasis n K).repr v_ext S = 0
      · rw [hrep, zero_smul]
      · obtain ⟨B, hB, hSB, _⟩ := hv_setAB S hrep
        exact absurd (Finset.mem_image.mpr ⟨B, hB, hSB.symm⟩) (Finset.mem_compl.mp hS)
    rw [hother, add_zero, Finset.sum_image]
    · refine Finset.sum_congr rfl fun B hB ↦ ?_
      simp only [d', dite_eq_left hB, hu_eq B hB, smul_smul, hd_eq B hB]
    · intro B₁ _ B₂ _ h; exact (setAB_inj_right n).mp h
  have hAk_le : A.card + 2 * s = k := by
    have hne_supp : ((extBasis n K).repr v_ext).support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hempty
      apply hv_ne; rw [← (extBasis n K).sum_repr v_ext, hempty]; simp
    obtain ⟨S₀, hS₀⟩ := hne_supp
    obtain ⟨B₀, _, _, hcard⟩ := hv_setAB S₀ (Finsupp.mem_support_iff.mp hS₀)
    omega
  -- Step 5: Show `s = 0` via exchange invariance of coefficients and Lefschetz contraction.
  have hs_zero : s = 0 := by
    by_contra hs_ne
    have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs_ne
    have hAc : A.card + Aᶜ.card = n := by simp
    obtain ⟨B_ref, hB_ref⟩ := Finset.powersetCard_nonempty.mpr (by omega : s ≤ Aᶜ.card)
    set d₀ : K := d' B_ref
    have hd_const : ∀ B ∈ Aᶜ.powersetCard s, d' B = d₀ := fun B hB ↦
      eq_of_exchange_powersetCard d' (fun a ha b hb hab B₀ hB₀ ha₀ hb₀ hcardB ↦ by
        have hv_eq' : v_ext = ∑ C ∈ Aᶜ.powersetCard (B₀.card + 1), d' C •
            (((∏ x ∈ C, pairCenter n K x : Subalgebra.center K _) : ExteriorAlgebra K _) *
              pureLeftWedge n K A) := by rwa [hcardB]
        exact coeff_pairCenter_eq_const_exchange n hB₀ (Finset.mem_compl.mp ha)
          (Finset.mem_compl.mp hb) hab ha₀ hb₀ d' v_ext hv_eq' (hv_posSum a b)) hB hB_ref
    have hs_fact_v :
        (s.factorial : K) • v_ext = d₀ • (lefschetzMap n K ^ s) (pureLeftWedge n K A) := by
      rw [hv_expand, lefschetzMap_pow_pureLeftWedge, ← Nat.cast_smul_eq_nsmul K, smul_comm d₀,
        Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun B hB ↦ ?_
      rw [hd_const B hB, smul_comm]
    have hcontract_eq := congrArg (extAlgContract n K) hs_fact_v
    rw [map_smul, hv_contract, smul_zero, map_smul,
      extAlgContract_lefschetzMap_pow n K s hs1 A.card (pureLeftWedge_mem_exteriorPower n K A),
      extAlgContract_pureLeftWedge, map_zero, add_zero, smul_smul] at hcontract_eq
    have hL_ne : (lefschetzMap n K ^ (s - 1)) (pureLeftWedge n K A) ≠ 0 :=
      lefschetzMap_pow_pureLeftWedge_ne_zero n K A (by omega)
    have hcoeff_ne : (s : K) * ((n : K) - (A.card : K) - (s : K) + 1) ≠ 0 := by
      have hpos : (0 : ℤ) < (n : ℤ) - (A.card : ℤ) - (s : ℤ) + 1 := by omega
      have heq : (n : K) - (A.card : K) - (s : K) + 1 =
          (((n : ℤ) - (A.card : ℤ) - (s : ℤ) + 1 : ℤ) : K) := by push_cast; ring
      rw [heq]; exact mul_ne_zero (Nat.cast_ne_zero.mpr hs_ne) (Int.cast_ne_zero.mpr hpos.ne')
    have hd0_eq : d₀ = 0 := by
      have hmul0 : (d₀ * ((s : K) * ((n : K) - (A.card : K) - (s : K) + 1))) •
          (lefschetzMap n K ^ (s - 1)) (pureLeftWedge n K A) = 0 := hcontract_eq.symm
      rw [smul_eq_zero] at hmul0
      exact (mul_eq_zero.mp (hmul0.resolve_right hL_ne)).resolve_right hcoeff_ne
    rw [hd0_eq, zero_smul] at hs_fact_v
    exact hv_ne ((smul_eq_zero.mp hs_fact_v).resolve_left (Nat.cast_ne_zero.mpr
      (Nat.factorial_ne_zero _)))
  -- Step 6: Root vectors `X_{ε_i - ε_j}` force `A = {0, ..., k - 1}`, giving `v = c • w_k`.
  have hpow0 : Aᶜ.powersetCard 0 = {∅} := by ext B; simp
  rw [hs_zero, hpow0, Finset.sum_singleton, Finset.prod_empty, Subalgebra.coe_one, one_mul]
    at hv_expand
  have hc_ne : d' ∅ ≠ 0 := fun h ↦ hv_ne (by rw [hv_expand, h, zero_smul])
  have hA_card : A.card = k := by omega
  have hA_init : ∀ i j : Fin n, i < j → j ∈ A → i ∈ A := by
    intro i j hij hj; by_contra hi
    have hj_mem : toLex (Sum.inl j) ∈ setAB n A ∅ := (mem_setAB_inl n).mpr (.inl hj)
    have hi_nmem : toLex (Sum.inl i) ∉ setAB n A ∅ := by simp [hi]
    have hij_ne : (Sum.inl i : Fin n ⊕ Fin n) ≠ Sum.inl j := by simp [hij.ne]
    have hjr_ne : (Sum.inr j : Fin n ⊕ Fin n) ≠ Sum.inr i := by simp [hij.ne']
    have hdiff_act :
        (ExteriorAlgebra.derivationOfEnd K (stdSpace n K)
            (rootVecDiff n K i j : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K).mulVecLin :
          Module.End K (ExteriorAlgebra K (stdSpace n K))) (pureLeftWedge n K A) =
          unitExtDeriv n K (.inl i) (.inl j) (pureLeftWedge n K A) := by
      have hsub (A B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) :
          (A - B).mulVecLin = A.mulVecLin - B.mulVecLin :=
        map_sub (Matrix.mulVecBilin K K) A B
      rw [val_rootVecDiff, hsub, map_sub, AddSubgroupClass.coe_sub,
        LinearMap.sub_apply, derivationOfEnd_single_mulVecLin, derivationOfEnd_single_mulVecLin,
        pureLeftWedge_def, unitExtDeriv_offDiag_extBasis n K hjr_ne]
      have hjr : toLex (Sum.inr j) ∉ setAB n A ∅ := by simp
      simp [hjr]
    have hrep := congrArg (fun w ↦ (extBasis n K).repr w
      (insert (toLex (Sum.inl i)) ((setAB n A ∅).erase (toLex (Sum.inl j))))) (hv_diff hij)
    rw [hv_expand, map_smul, hdiff_act, pureLeftWedge_def,
      unitExtDeriv_offDiag_extBasis n K hij_ne] at hrep
    simp only [hj_mem, hi_nmem, not_false_eq_true, and_self, ↓reduceIte, Units.smul_def,
      map_smul, map_zsmul, _root_.smul_apply, Basis.repr_self, Finsupp.single_eq_same, zsmul_one,
      smul_eq_mul, map_zero, zero_apply] at hrep
    set u := TauCeti.ExteriorAlgebra.basisEraseSign (toLex (Sum.inl j)) (setAB n A ∅) *
      TauCeti.ExteriorAlgebra.basisEraseSign (toLex (Sum.inl i))
        (insert (toLex (Sum.inl i)) ((setAB n A ∅).erase (toLex (Sum.inl j))))
    have hu_ne : ((u : ℤ) : K) ≠ 0 := by
      rcases Int.units_eq_one_or u with h | h <;> rw [h] <;> norm_num
    exact (mul_eq_zero.mp hrep).elim hc_ne hu_ne
  have hA_eq : A = Finset.univ.filter (fun i : Fin n ↦ i.val < k) :=
    eq_filter_lt_of_downward_closed n hkn hA_card hA_init
  refine ⟨d' ∅, hc_ne, Subtype.ext ?_⟩
  rw [Submodule.coe_smul_of_tower]
  change v_ext = d' ∅ • (topFundWedge n K k hkn : ExteriorAlgebra K (stdSpace n K))
  have htop_coe :
      (topFundWedge n K k hkn : ExteriorAlgebra K (stdSpace n K)) =
        ExteriorAlgebra.ιMulti K k (fun r : Fin k ↦ Pi.single (.inl (Fin.castLE hkn r)) 1) :=
    rfl
  rw [htop_coe, ← pureLeftWedge_filter_lt_eq_ιMulti n K hkn, ← hA_eq]
  exact hv_expand

/-- Every highest weight vector in `(symplecticContractHom n K k).ker` (`2 ≤ k ≤ n`) has weight
`fundWeight n K ⟨k - 1, by omega⟩`. -/
theorem eq_fundWeight_of_isHighestWeightVector_ker {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {lam : Dual K (diagCartan n K)} {v : (symplecticContractHom n K k).ker}
    (hv : TauCeti.IsHighestWeightVector (spBase n K) lam v) :
    lam = fundWeight n K ⟨k - 1, by omega⟩ := by
  obtain ⟨c, hc0, hv_eq⟩ := exists_eq_smul_topFundWedge_of_isHighestWeightVector_ker n K hkn hv
  have htop := isHighestWeightVector_topFundWedge n K (by omega : 1 ≤ k) hkn
  refine LinearMap.ext fun h ↦ ?_
  have h2 : ⁅(h : sp (Fin n) K), topFundWedge n K k hkn⁆ =
      fundWeight n K ⟨k - 1, by omega⟩ h • topFundWedge n K k hkn := htop.lie_eq_smul h
  have h1 : (c * fundWeight n K ⟨k - 1, by omega⟩ h) • topFundWedge n K k hkn =
      (c * lam h) • topFundWedge n K k hkn := by
    calc (c * fundWeight n K ⟨k - 1, by omega⟩ h) • topFundWedge n K k hkn
        = c • (fundWeight n K ⟨k - 1, by omega⟩ h • topFundWedge n K k hkn) :=
          mul_smul c (fundWeight n K ⟨k - 1, by omega⟩ h) (topFundWedge n K k hkn)
      _ = c • ⁅(h : sp (Fin n) K), topFundWedge n K k hkn⁆ := by rw [← h2]
      _ = ⁅(h : sp (Fin n) K), c • topFundWedge n K k hkn⁆ :=
          (lie_smul c (h : sp (Fin n) K) (topFundWedge n K k hkn)).symm
      _ = ⁅(h : sp (Fin n) K), (v : ⋀[K]^k (stdSpace n K))⁆ := by rw [hv_eq]
      _ = lam h • (v : ⋀[K]^k (stdSpace n K)) :=
          congrArg (fun z : (symplecticContractHom n K k).ker ↦ (z : ⋀[K]^k (stdSpace n K)))
            (hv.lie_eq_smul h)
      _ = lam h • (c • topFundWedge n K k hkn) := by rw [hv_eq]
      _ = (lam h * c) • topFundWedge n K k hkn :=
          (mul_smul (lam h) c (topFundWedge n K k hkn)).symm
      _ = (c * lam h) • topFundWedge n K k hkn := by rw [mul_comm]
  exact (mul_left_cancel₀ hc0 (smul_left_injective K (topFundWedge_ne_zero n K k hkn) h1)).symm

private lemma forall_exists_pow_toEnd_eq_zero_sp {W : Type*} [AddCommGroup W] [Module K W]
    [LieRingModule (sp (Fin n) K) W] [LieModule K (sp (Fin n) K) W] [FiniteDimensional K W]
    (α : (diagCartan n K).root) (x : sp (Fin n) K)
    (hx : x ∈ rootSpace (diagCartan n K) (α : diagCartan n K → K)) (w : W) :
    ∃ m : ℕ, ((toEnd K (sp (Fin n) K) W x) ^ m) w = 0 := by
  have hα : (α : Weight K (diagCartan n K) (sp (Fin n) K)).IsNonZero :=
    (diagCartan n K).isNonZero_coe_root α
  obtain ⟨h, e, f, t, he, -⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
  have hspan :
      (rootSpace (diagCartan n K) (α : Weight K (diagCartan n K) (sp (Fin n) K))).toSubmodule =
        K ∙ e :=
    IsKilling.toSubmodule_rootSpace_eq_span (α : Weight K (diagCartan n K) (sp (Fin n) K)) hα e
      t.e_ne_zero he
  have hx' :
      x ∈ (rootSpace (diagCartan n K) (α : Weight K (diagCartan n K) (sp (Fin n) K))).toSubmodule :=
    by change x ∈ rootSpace (diagCartan n K) (α : Weight K (diagCartan n K) (sp (Fin n) K))
       simpa only [Weight.coe_coe] using hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hx')
  obtain ⟨m, hm⟩ := t.isNilpotent_toEnd_e (K := K) (M := W)
  exact ⟨m, by rw [map_smul, smul_pow, hm, smul_zero, LinearMap.zero_apply]⟩

/-- For `2 ≤ k ≤ n`, the contraction kernel `(symplecticContractHom n K k).ker` is an
irreducible `sp (Fin n) K`-module. -/
theorem isIrreducible_ker_symplecticContract {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    LieModule.IsIrreducible K (sp (Fin n) K) (symplecticContractHom n K k).ker := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let w_ker : (symplecticContractHom n K k).ker :=
    ⟨topFundWedge n K k hkn, topFundWedge_mem_ker_symplecticContract n K hk2 hkn⟩
  have _ : Nontrivial (symplecticContractHom n K k).ker :=
    ⟨⟨w_ker, 0, fun h ↦ topFundWedge_ne_zero n K k hkn (congrArg Subtype.val h)⟩⟩
  refine LieModule.IsIrreducible.mk fun N hN ↦ ?_
  by_contra hNtop
  obtain ⟨N', hcompl⟩ := TauCeti.exists_isCompl_of_isKilling N
  have hN' : N' ≠ ⊥ := fun hbot ↦ hNtop (eq_top_of_isCompl_bot (hbot ▸ hcompl))
  have mem_of_ne_bot : ∀ P : LieSubmodule K (sp (Fin n) K) (symplecticContractHom n K k).ker,
      P ≠ ⊥ → w_ker ∈ P := fun P hP ↦ by
    have _ : Nontrivial P := (LieSubmodule.nontrivial_iff_ne_bot (N := P)).mpr hP
    obtain ⟨lam, v, hv, -⟩ :=
      exists_isHighestWeightVector_and_isDominantIntegral_of_forall_rootSpace_locallyNilpotent
        (M := P) (spBase n K) (forall_exists_pow_toEnd_eq_zero_sp n K)
    have hv_ker :
        TauCeti.IsHighestWeightVector (spBase n K) lam (v : (symplecticContractHom n K k).ker) :=
      hv.map P.incl (fun h ↦ hv.ne_zero (Subtype.ext h))
    obtain ⟨c, hc, hveq⟩ :=
      exists_eq_smul_topFundWedge_of_isHighestWeightVector_ker n K hkn hv_ker
    have hmem : c⁻¹ • (v : (symplecticContractHom n K k).ker) ∈ P := P.smul_mem _ v.property
    have heq : c⁻¹ • (v : (symplecticContractHom n K k).ker) = w_ker := Subtype.ext <| by
      rw [SetLike.val_smul, hveq, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rwa [heq] at hmem
  have hw_zero : w_ker = 0 :=
    (LieSubmodule.mem_bot w_ker).mp
      (hcompl.disjoint.le_bot ⟨mem_of_ne_bot N hN, mem_of_ne_bot N' hN'⟩)
  exact topFundWedge_ne_zero n K k hkn (congrArg Subtype.val hw_zero)

/-- For `2 ≤ k ≤ n`, `L(ω_{k-1})` is isomorphic to `(symplecticContractHom n K k).ker`. -/
theorem nonempty_lieModuleEquiv_irreducibleQuotient_ker_symplecticContract {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    Nonempty
      (TauCeti.irreducibleQuotient (spBase n K)
          (fundWeight n K ⟨k - 1, by omega⟩) ≃ₗ⁅K,sp (Fin n) K⁆
        (symplecticContractHom n K k).ker) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have _ := isIrreducible_ker_symplecticContract n K hk2 hkn
  let w : (symplecticContractHom n K k).ker :=
    ⟨topFundWedge n K k hkn, topFundWedge_mem_ker_symplecticContract n K hk2 hkn⟩
  have hw :
      TauCeti.IsHighestWeightVector (spBase n K) (fundWeight n K ⟨k - 1, by omega⟩) w :=
    (TauCeti.isHighestWeightVector_coe_iff (P := (symplecticContractHom n K k).ker)).mp <|
      isHighestWeightVector_topFundWedge n K (by omega : 1 ≤ k) hkn
  exact TauCeti.nonempty_lieModuleEquiv_of_isHighestWeightVector
    (TauCeti.isHighestWeightVector_irreducibleQuotientGenerator (spBase n K) _) hw

omit [CharZero K] in
private lemma isIrreducible_of_lieModuleEquiv {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module K M] [Module K N] [LieRingModule (sp (Fin n) K) M] [LieRingModule (sp (Fin n) K) N]
    (e : M ≃ₗ⁅K,sp (Fin n) K⁆ N) [LieModule.IsIrreducible K (sp (Fin n) K) M] :
    LieModule.IsIrreducible K (sp (Fin n) K) N := by
  have _ : Nontrivial M := LieModule.nontrivial_of_isIrreducible K (sp (Fin n) K) M
  have _ : Nontrivial N := e.toEquiv.injective.nontrivial
  refine LieModule.IsIrreducible.mk fun P hP ↦ ?_
  have hcomap : P.comap (e : M →ₗ⁅K,sp (Fin n) K⁆ N) ≠ ⊥ := fun hbot ↦ hP <| by
    rw [eq_bot_iff]; intro y hy
    have hemem : e.symm y ∈ P.comap (e : M →ₗ⁅K,sp (Fin n) K⁆ N) := by
      change e (e.symm y) ∈ P; simpa using hy
    rw [hbot, LieSubmodule.mem_bot] at hemem
    simpa using congrArg e hemem
  have htop : P.comap (e : M →ₗ⁅K,sp (Fin n) K⁆ N) = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left hcomap
  rw [eq_top_iff]; intro y _
  have hemem : e.symm y ∈ P.comap (e : M →ₗ⁅K,sp (Fin n) K⁆ N) := by rw [htop]; trivial
  change e (e.symm y) ∈ P at hemem; simpa using hemem

private noncomputable def kerEquivTopOfEqZero {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module K M] [Module K N] [LieRingModule (sp (Fin n) K) M] [LieRingModule (sp (Fin n) K) N]
    {f : M →ₗ⁅K,sp (Fin n) K⁆ N} (hf : f = 0) :
    f.ker ≃ₗ⁅K,sp (Fin n) K⁆ M :=
  have hker : f.ker = ⊤ := by ext x; simp [hf]
  { toLieModuleHom := f.ker.incl
    invFun := fun m ↦ ⟨m, by rw [hker]; trivial⟩
    left_inv := fun _ ↦ Subtype.ext rfl
    right_inv := fun _ ↦ rfl }

/-- For every `k : Fin (n + 1)`, `(symplecticContractHom n K k.val).ker` is an irreducible
`sp (Fin n) K`-module. -/
theorem isIrreducible_ker_symplecticContract_fin (k : Fin (n + 1)) :
    LieModule.IsIrreducible K (sp (Fin n) K) (symplecticContractHom n K k.val).ker := by
  rcases Nat.lt_trichotomy k.val 1 with hk0 | hk1 | hk2
  · have h0 : k.val = 0 := by omega
    rw [h0]
    have _ := isIrreducible_extPowerZero n K
    exact isIrreducible_of_lieModuleEquiv n K
      (kerEquivTopOfEqZero n K (symplecticContractHom_zero n K)).symm
  · have hn : 0 < n := by have := k.isLt; omega
    rw [hk1]
    have _ := isIrreducible_stdSpace n K hn
    exact isIrreducible_of_lieModuleEquiv n K
      ((kerEquivTopOfEqZero n K (symplecticContractHom_one n K)).trans (spOneEquiv n K)).symm
  · exact isIrreducible_ker_symplecticContract n K (by omega) (Nat.lt_succ_iff.mp k.isLt)

/-- **Fundamental irreducible representations of `sp (Fin n) K`**: for every `k : Fin (n + 1)`,
`L(fundWeightOrZero n K k) ≃ (symplecticContractHom n K k.val).ker`. -/
theorem nonempty_lieModuleEquiv_irreducibleQuotient_fundWeightOrZero (k : Fin (n + 1)) :
    Nonempty
      (TauCeti.irreducibleQuotient (spBase n K) (fundWeightOrZero n K k) ≃ₗ⁅K,sp (Fin n) K⁆
        (symplecticContractHom n K k.val).ker) := by
  rcases Nat.lt_trichotomy k.val 1 with hk0 | hk1 | hk2
  · have hk_zero : k = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    subst hk_zero
    rw [fundWeightOrZero_zero]
    have h0 : (0 : Fin (n + 1)).val = 0 := rfl
    rw [h0]
    obtain ⟨e⟩ := nonempty_lieModuleEquiv_irreducibleQuotient_extPowerZero n K
    exact ⟨e.trans (kerEquivTopOfEqZero n K (symplecticContractHom_zero n K)).symm⟩
  · have hn : 0 < n := by have := k.isLt; omega
    have hk_succ : k = (⟨0, hn⟩ : Fin n).succ := Fin.ext (by simp [hk1])
    rw [hk_succ, fundWeightOrZero_succ]
    have hval1 : (⟨0, hn⟩ : Fin n).succ.val = 1 := rfl
    rw [hval1]
    obtain ⟨e⟩ := nonempty_lieModuleEquiv_irreducibleQuotient_stdSpace n K hn
    exact ⟨e.trans ((kerEquivTopOfEqZero n K (symplecticContractHom_one n K)).trans
      (spOneEquiv n K)).symm⟩
  · have hsucc : k = (⟨k.val - 1, by omega⟩ : Fin n).succ := Fin.ext (by simp; omega)
    rw [hsucc, fundWeightOrZero_succ]
    have heq : (⟨k.val - 1, by omega⟩ : Fin n).succ.val = k.val := by simp; omega
    rw [heq]
    exact nonempty_lieModuleEquiv_irreducibleQuotient_ker_symplecticContract n K (by omega)
      (Nat.lt_succ_iff.mp k.isLt)

end KernelFundamental

end LieAlgebra.Symplectic
