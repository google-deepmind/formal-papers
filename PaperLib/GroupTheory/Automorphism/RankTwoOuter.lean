/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Automorphism.Outer
public import PaperLib.GroupTheory.Automorphism.RoseNorm
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import PaperLib.GroupTheory.Automorphism.NielsenGeneration
import PaperLib.GroupTheory.Braid.ModularQuotient
import PaperLib.GroupTheory.BoundedCohomology.Rademacher
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.Group
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Nielsen's Theorem on Outer Automorphisms of the Free Group of Rank Two

This module identifies the abelianization of `FreeGroup (Fin n)` with `Multiplicative (Fin n → ℤ)`,
constructs the abelianization matrix homomorphisms `FreeGroup.autToGL n` and
`FreeGroup.outAutToGL n` into `Matrix.GeneralLinearGroup (Fin n) ℤ`, and proves Jakob Nielsen's
1917 theorem unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`): for `n = 2`, the abelianization homomorphism
`MulAut (FreeGroup (Fin 2)) →* Matrix.GeneralLinearGroup (Fin 2) ℤ` is surjective with kernel
`MulAut.innerAut (FreeGroup (Fin 2))`, inducing canonical group isomorphisms
`MulAut.OutAut (FreeGroup (Fin 2)) ≃* Matrix.GeneralLinearGroup (Fin 2) ℤ` and
`MulAut.OutAut (FreeGroup (Fin 2)) ≃* MulAut (Group.Abelianization (FreeGroup (Fin 2)))`.

## Main definitions

- `FreeGroup.abelianizationEquiv`: canonical multiplicative isomorphism
  `Group.Abelianization (FreeGroup (Fin n)) ≃* Multiplicative (Fin n → ℤ)` via `FreeGroup.expSum`.
- `FreeGroup.autToGL`: abelianization matrix homomorphism
  `MulAut (FreeGroup (Fin n)) →* Matrix.GeneralLinearGroup (Fin n) ℤ`.
- `FreeGroup.outAutToGL`: outer abelianization matrix homomorphism
  `MulAut.OutAut (FreeGroup (Fin n)) →* Matrix.GeneralLinearGroup (Fin n) ℤ`.
- `MulAut.OutAut.rankTwoEquivGL2Z`: Nielsen's canonical group isomorphism
  `MulAut.OutAut (FreeGroup (Fin 2)) ≃* Matrix.GeneralLinearGroup (Fin 2) ℤ`.
- `MulAut.OutAut.rankTwoEquivAbelianizationAut`: coordinate-free isomorphism
  `MulAut.OutAut (FreeGroup (Fin 2)) ≃* MulAut (Group.Abelianization (FreeGroup (Fin 2)))`.

## Main results

- `FreeGroup.toAdd_abelianizationEquiv_of`: coordinate evaluation of `FreeGroup.abelianizationEquiv`
  via `FreeGroup.expSum`.
- `FreeGroup.toAdd_abelianizationEquiv_abelianizationHom`,
  `FreeGroup.mem_ker_autToGL_iff_mem_ker_abelianizationHom`: compatibility of `FreeGroup.autToGL`
  with `MulAut.abelianizationHom`.
- `FreeGroup.autToGL_two_surjective`: surjectivity of `FreeGroup.autToGL 2`.
- `FreeGroup.outAutToGL_two_bijective`: bijectivity of `FreeGroup.outAutToGL 2`.
- `FreeGroup.ker_autToGL_two`, `FreeGroup.ker_abelianizationHom_two`: identification of the kernel
  of the abelianization action in rank two with `MulAut.innerAut (FreeGroup (Fin 2))`.
- `MulAut.OutAut.toAbelianizationAut_rankTwo_bijective`: bijectivity of the outer action on the
  abelianization of `FreeGroup (Fin 2)`.

## Implementation notes

In rank two, the elementary Nielsen automorphisms generate a 3-strand braid action
`BraidGroup 3 →* MulAut (FreeGroup (Fin 2))`. Modulo inner automorphisms, the generator reflection
normalizes the braid image and produces an index-two union of cosets exhausting all geometric
Whitehead cuts and signed permutations, hence all of `MulAut.OutAut (FreeGroup (Fin 2))`. Passing
to `SL(2, ℤ)` and the modular quotient `BraidGroup 3 →* PSL(2, ℤ)` identifies the kernel and
lifts `GL(2, ℤ)`.

## References

- J. Nielsen, *Die Isomorphismen der allgemeinen, unendlichen Gruppe mit zwei Erzeugenden*,
  Math. Ann. 78 (1917), 385–397. DOI: `10.1007/bf01457113`.
- R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Springer-Verlag, 2001.
  DOI: `10.1007/978-3-642-61896-3`.
- W. Magnus, A. Karrass, and D. Solitar, *Combinatorial Group Theory: Presentations of Groups in
  Terms of Generators and Relations*, Interscience Publishers, 1966.
* Ethan Dlugie, *Braid groups and Burnside groups*, arXiv:2607.13316 (2026) (source licensed
  under CC BY 4.0).

## Tags

free group, outer automorphism group, Nielsen theorem, general linear group, braid group
-/

public section

namespace FreeGroup

/-! ### 1. Abelianization of `FreeGroup (Fin n)` and the Action on `GL (Fin n) ℤ` -/

private noncomputable def abelToVec (n : ℕ) :
    Group.Abelianization (FreeGroup (Fin n)) →* Multiplicative (Fin n → ℤ) :=
  Group.Abelianization.lift FreeGroup.expSum

private lemma abelToVec_of (n : ℕ) (x : FreeGroup (Fin n)) :
    abelToVec n (Group.Abelianization.of x) = FreeGroup.expSum x :=
  Group.Abelianization.lift_apply_of _ _

private def vecToAbel (n : ℕ) :
    Multiplicative (Fin n → ℤ) →* Group.Abelianization (FreeGroup (Fin n)) where
  toFun v := ∏ i : Fin n, Group.Abelianization.of (of i) ^ (Multiplicative.toAdd v i)
  map_one' := by simp
  map_mul' u v := by
    rw [toAdd_mul, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ zpow_add (Group.Abelianization.of (of i)) _ _

/-- Canonical multiplicative isomorphism between `Abelianization (FreeGroup (Fin n))` and
`Multiplicative (Fin n → ℤ)`, sending `Abelianization.of (FreeGroup.of i)` to the standard basis
vector `Multiplicative.ofAdd (Pi.single i 1)`. -/
noncomputable def abelianizationEquiv (n : ℕ) :
    Group.Abelianization (FreeGroup (Fin n)) ≃* Multiplicative (Fin n → ℤ) :=
  MonoidHom.toMulEquiv (abelToVec n) (vecToAbel n)
    (Group.Abelianization.hom_ext _ _ <| FreeGroup.ext_hom _ _ fun j ↦ by
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, abelToVec_of, FreeGroup.expSum_of,
        vecToAbel, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
      rw [Finset.prod_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne hij]
      · intro hj; exact (hj (Finset.mem_univ j)).elim)
    (MonoidHom.ext fun v ↦ Multiplicative.toAdd.injective <| funext fun i ↦ by
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, vecToAbel, MonoidHom.coe_mk,
        OneHom.coe_mk]
      rw [map_prod (abelToVec n), toAdd_prod, Finset.sum_apply, Finset.sum_eq_single i]
      · rw [← map_zpow, abelToVec_of, map_zpow, FreeGroup.expSum_of, toAdd_zpow, toAdd_ofAdd,
          Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      · intro j _ hji
        rw [← map_zpow, abelToVec_of, map_zpow, FreeGroup.expSum_of, toAdd_zpow, toAdd_ofAdd,
          Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hji), smul_eq_mul, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim)

/-- Evaluation of `FreeGroup.abelianizationEquiv` on `Abelianization.of (FreeGroup.of i)`. -/
@[simp, grind =]
theorem abelianizationEquiv_of_of (n : ℕ) (i : Fin n) :
    abelianizationEquiv n (Group.Abelianization.of (of i)) =
      Multiplicative.ofAdd (Pi.single i 1) := by
  simp [abelianizationEquiv, abelToVec_of, FreeGroup.expSum_of]

/-- Coordinate evaluation of `FreeGroup.abelianizationEquiv` on `Abelianization.of x` via
`FreeGroup.expSum`. -/
@[simp, grind =]
theorem toAdd_abelianizationEquiv_of (n : ℕ) (x : FreeGroup (Fin n)) (i : Fin n) :
    Multiplicative.toAdd (abelianizationEquiv n (Group.Abelianization.of x)) i =
      Multiplicative.toAdd (expSum x) i := by
  simp [abelianizationEquiv, abelToVec_of]

/-- Evaluation of `(FreeGroup.abelianizationEquiv n).symm` on a standard basis vector. -/
@[simp, grind =]
theorem abelianizationEquiv_symm_ofAdd_single (n : ℕ) (i : Fin n) (k : ℤ) :
    (abelianizationEquiv n).symm (Multiplicative.ofAdd (Pi.single i k)) =
      Group.Abelianization.of (of i) ^ k := by
  apply (abelianizationEquiv n).injective
  rw [MulEquiv.apply_symm_apply, map_zpow, abelianizationEquiv_of_of, ← ofAdd_zsmul,
    ← Pi.single_smul, zsmul_eq_mul, Int.cast_id, mul_one]

/-- Explicit product formula for `(FreeGroup.abelianizationEquiv n).symm`. -/
theorem abelianizationEquiv_symm_apply (n : ℕ) (v : Multiplicative (Fin n → ℤ)) :
    (abelianizationEquiv n).symm v =
      ∏ i : Fin n, Group.Abelianization.of (of i) ^ (Multiplicative.toAdd v i) := by rfl

private noncomputable def endToMat (n : ℕ) (f : FreeGroup (Fin n) →* FreeGroup (Fin n)) :
    Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j ↦ (expSum (f (of j))).toAdd i

private lemma endToMat_id (n : ℕ) : endToMat n (MonoidHom.id (FreeGroup (Fin n))) = 1 := by
  ext i j
  simp only [endToMat, Matrix.of_apply, MonoidHom.id_apply, Matrix.one_apply, expSum_of,
    toAdd_ofAdd]
  by_cases h : j = i
  · subst h; simp
  · simp [Ne.symm h]

private lemma endToMat_comp (n : ℕ) (f g : FreeGroup (Fin n) →* FreeGroup (Fin n)) :
    endToMat n (f.comp g) = endToMat n f * endToMat n g := by
  ext i j; exact expSum_map_end f i (g (of j))

/-- The abelianization matrix homomorphism `MulAut (FreeGroup (Fin n)) →* GL (Fin n) ℤ`, sending
`φ` to the invertible integer matrix whose `(i, j)` entry is
`(FreeGroup.expSum (φ (of j))).toAdd i`. -/
noncomputable def autToGL (n : ℕ) :
    MulAut (FreeGroup (Fin n)) →* Matrix.GeneralLinearGroup (Fin n) ℤ where
  toFun φ :=
    { val := endToMat n φ.toMonoidHom
      inv := endToMat n φ.symm.toMonoidHom
      val_inv := by
        rw [← endToMat_comp, show φ.toMonoidHom.comp φ.symm.toMonoidHom = MonoidHom.id _ from
          MonoidHom.ext φ.apply_symm_apply, endToMat_id]
      inv_val := by
        rw [← endToMat_comp, show φ.symm.toMonoidHom.comp φ.toMonoidHom = MonoidHom.id _ from
          MonoidHom.ext φ.symm_apply_apply, endToMat_id] }
  map_one' := Units.ext (endToMat_id n)
  map_mul' φ ψ := Units.ext (endToMat_comp n φ.toMonoidHom ψ.toMonoidHom)

/-- Underlying integer matrix of `FreeGroup.autToGL n φ`. -/
@[simp, grind =]
theorem autToGL_apply_matrix (n : ℕ) (φ : MulAut (FreeGroup (Fin n))) :
    (autToGL n φ : Matrix (Fin n) (Fin n) ℤ) =
      Matrix.of fun i j ↦ (expSum (φ (of j))).toAdd i := by rfl

/-- Entrywise formula for `FreeGroup.autToGL n φ`. -/
theorem autToGL_apply_entry (n : ℕ) (φ : MulAut (FreeGroup (Fin n))) (i j : Fin n) :
    (autToGL n φ : Matrix (Fin n) (Fin n) ℤ) i j = (expSum (φ (of j))).toAdd i := by rfl

/-- Inner conjugation `MulAut.conj g` maps to `1` under `FreeGroup.autToGL n`. -/
@[simp, grind =]
theorem autToGL_conj (n : ℕ) (g : FreeGroup (Fin n)) : autToGL n (MulAut.conj g) = 1 := by
  ext i j
  simp only [autToGL_apply_matrix, Matrix.of_apply, MulAut.conj_apply, expSum_conj, Units.val_one,
    Matrix.one_apply, expSum_of, toAdd_ofAdd]
  by_cases h : j = i
  · subst h; simp
  · simp [Ne.symm h]

/-- `MulAut.innerAut (FreeGroup (Fin n))` lies in the kernel of `FreeGroup.autToGL n`. -/
theorem innerAut_le_ker_autToGL (n : ℕ) :
    MulAut.innerAut (FreeGroup (Fin n)) ≤ (autToGL n).ker := by
  rintro _ ⟨g, rfl⟩; exact autToGL_conj n g

/-- Every element of `MulAut.innerAut (FreeGroup (Fin n))` maps to `1` under `FreeGroup.autToGL n`.
-/
@[simp, grind =]
theorem autToGL_innerAut (n : ℕ) (φ : MulAut.innerAut (FreeGroup (Fin n))) :
    autToGL n (φ : MulAut (FreeGroup (Fin n))) = 1 := innerAut_le_ker_autToGL n φ.property

/-- Compatibility of `FreeGroup.autToGL n` and `MulAut.abelianizationHom` along
`FreeGroup.abelianizationEquiv n`: on coordinates, the induced automorphism of
`Abelianization (FreeGroup (Fin n))` acts by left matrix multiplication `mulVec`. -/
theorem toAdd_abelianizationEquiv_abelianizationHom (n : ℕ)
    (φ : MulAut (FreeGroup (Fin n))) (x : Group.Abelianization (FreeGroup (Fin n))) :
    Multiplicative.toAdd (abelianizationEquiv n (MulAut.abelianizationHom _ φ x)) =
      (autToGL n φ : Matrix (Fin n) (Fin n) ℤ).mulVec
        (Multiplicative.toAdd (abelianizationEquiv n x)) := by
  rcases x with ⟨w⟩; ext i
  rw [Group.Abelianization.mk_eq_of, MulAut.abelianizationHom_apply, Group.abelianizationCongr_of,
    toAdd_abelianizationEquiv_of, Matrix.mulVec, dotProduct]
  simpa only [autToGL_apply_entry, toAdd_abelianizationEquiv_of, MulEquiv.coe_toMonoidHom] using
    expSum_map_end φ.toMonoidHom i w

/-- Kernel equivalence between `FreeGroup.autToGL n` and
`MulAut.abelianizationHom (FreeGroup (Fin n))`. -/
theorem mem_ker_autToGL_iff_mem_ker_abelianizationHom (n : ℕ) (φ : MulAut (FreeGroup (Fin n))) :
    φ ∈ (autToGL n).ker ↔ φ ∈ (MulAut.abelianizationHom (FreeGroup (Fin n))).ker := by
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  refine ⟨fun h ↦ MulEquiv.ext fun x ↦ (abelianizationEquiv n).injective <|
    Multiplicative.toAdd.injective ?_, fun h ↦ ?_⟩
  · have hm := toAdd_abelianizationEquiv_abelianizationHom n φ x
    rwa [h, Units.val_one, Matrix.one_mulVec] at hm
  · ext i j
    have hm := congrFun (toAdd_abelianizationEquiv_abelianizationHom n φ
      (Group.Abelianization.of (of j))) i
    rw [DFunLike.congr_fun h (Group.Abelianization.of (of j)), abelianizationEquiv_of_of,
      toAdd_ofAdd, Matrix.mulVec_single_one] at hm
    rw [Units.val_one, Matrix.one_apply, autToGL_apply_matrix, Matrix.of_apply]
    simpa [Pi.single_apply, eq_comm] using hm.symm

/-- The outer abelianization matrix homomorphism
`MulAut.OutAut (FreeGroup (Fin n)) →* Matrix.GeneralLinearGroup (Fin n) ℤ`, descending
`FreeGroup.autToGL n` modulo `MulAut.innerAut (FreeGroup (Fin n))`. -/
noncomputable def outAutToGL (n : ℕ) :
    MulAut.OutAut (FreeGroup (Fin n)) →* Matrix.GeneralLinearGroup (Fin n) ℤ :=
  QuotientGroup.lift (MulAut.innerAut (FreeGroup (Fin n))) (autToGL n) (innerAut_le_ker_autToGL n)

/-- Definitional formula for `FreeGroup.outAutToGL`. -/
theorem outAutToGL_def (n : ℕ) :
    outAutToGL n = QuotientGroup.lift (MulAut.innerAut (FreeGroup (Fin n))) (autToGL n)
      (innerAut_le_ker_autToGL n) := by rfl

/-- Evaluation of `FreeGroup.outAutToGL n` on `QuotientGroup.mk φ`. -/
@[simp, grind =]
theorem outAutToGL_mk (n : ℕ) (φ : MulAut (FreeGroup (Fin n))) :
    outAutToGL n (QuotientGroup.mk φ) = autToGL n φ := by rfl

/-- Evaluation of `FreeGroup.outAutToGL n` on `MulAut.outAutMk (FreeGroup (Fin n)) φ`. -/
@[grind =]
theorem outAutToGL_outAutMk (n : ℕ) (φ : MulAut (FreeGroup (Fin n))) :
    outAutToGL n (MulAut.outAutMk (FreeGroup (Fin n)) φ) = autToGL n φ := by rfl

/-! ### 2. Braid Group Action, Involution Normalization, and Nielsen's Rank-Two Theorem -/

section RankTwo

open ModularGroup TauCeti.ModularGroup
open scoped MatrixGroups

private def elemAlpha : MulAut (FreeGroup (Fin 2)) :=
  MonoidHom.toMulEquiv (lift fun i ↦ if i = 0 then of 0 else of 0 * of 1)
    (lift fun i ↦ if i = 0 then of 0 else (of 0)⁻¹ * of 1)
    (ext_hom _ _ fun i ↦ by fin_cases i <;> simp) (ext_hom _ _ fun i ↦ by fin_cases i <;> simp)

@[simp] private lemma elemAlpha_of_zero : elemAlpha (of 0) = of 0 := by simp [elemAlpha]

@[simp] private lemma elemAlpha_of_one : elemAlpha (of 1) = of 0 * of 1 := by simp [elemAlpha]

@[simp] private lemma elemAlpha_symm_of_zero : elemAlpha.symm (of 0) = of 0 := by simp [elemAlpha]

@[simp] private lemma elemAlpha_symm_of_one : elemAlpha.symm (of 1) = (of 0)⁻¹ * of 1 := by
  simp [elemAlpha]

private def elemBeta : MulAut (FreeGroup (Fin 2)) :=
  MonoidHom.toMulEquiv (lift fun i ↦ if i = 0 then of 0 * (of 1)⁻¹ else of 1)
    (lift fun i ↦ if i = 0 then of 0 * of 1 else of 1)
    (ext_hom _ _ fun i ↦ by fin_cases i <;> simp) (ext_hom _ _ fun i ↦ by fin_cases i <;> simp)

@[simp] private lemma elemBeta_of_zero : elemBeta (of 0) = of 0 * (of 1)⁻¹ := by simp [elemBeta]

@[simp] private lemma elemBeta_of_one : elemBeta (of 1) = of 1 := by simp [elemBeta]

@[simp] private lemma elemBeta_symm_of_zero : elemBeta.symm (of 0) = of 0 * of 1 := by
  simp [elemBeta]

@[simp] private lemma elemBeta_symm_of_one : elemBeta.symm (of 1) = of 1 := by simp [elemBeta]

private lemma elemAlpha_braid_elemBeta :
    elemAlpha * elemBeta * elemAlpha = elemBeta * elemAlpha * elemBeta :=
  mulAut_ext_of fun i ↦ by
    fin_cases i
    · simp only [Fin.zero_eta, MulAut.mul_def, MulEquiv.trans_apply, elemAlpha_of_zero,
        elemBeta_of_zero, _root_.map_mul, _root_.map_inv, elemAlpha_of_one, elemBeta_of_one]; group
    · simp only [Fin.mk_one, MulAut.mul_def, MulEquiv.trans_apply, elemAlpha_of_one,
        elemBeta_of_one, _root_.map_mul, elemBeta_of_zero, _root_.map_inv, elemAlpha_of_zero]; group

private def braid3ToAut : TauCeti.BraidGroup 3 →* MulAut (FreeGroup (Fin 2)) :=
  TauCeti.BraidGroup.liftBraid3 elemAlpha elemBeta elemAlpha_braid_elemBeta

@[simp] private lemma braid3ToAut_sigma_zero :
    braid3ToAut (TauCeti.BraidGroup.sigma (0 : Fin (3 - 1))) = elemAlpha := by simp [braid3ToAut]

@[simp] private lemma braid3ToAut_sigma_one :
    braid3ToAut (TauCeti.BraidGroup.sigma (1 : Fin (3 - 1))) = elemBeta := by simp [braid3ToAut]

private def rotAut : MulAut (FreeGroup (Fin 2)) := signedPermAut (Equiv.swap 0 1) ![false, true]

@[simp] private lemma rotAut_of_zero : rotAut (of 0) = (of 1)⁻¹ := by simp [rotAut, mk_singleton_eq]

@[simp] private lemma rotAut_of_one : rotAut (of 1) = of 0 := by simp [rotAut, mk_singleton_eq]

private def reflAut : MulAut (FreeGroup (Fin 2)) :=
  signedPermAut (Equiv.refl (Fin 2)) ![true, false]

@[simp] private lemma reflAut_of_zero : reflAut (of 0) = of 0 := by simp [reflAut, mk_singleton_eq]

@[simp] private lemma reflAut_of_one : reflAut (of 1) = (of 1)⁻¹ := by
  simp [reflAut, mk_singleton_eq]

private lemma reflAut_sq : reflAut * reflAut = 1 :=
  mulAut_ext_of fun i ↦ by fin_cases i <;> simp [MulAut.mul_def]

private lemma braid3ToAut_halfTwist :
    braid3ToAut (TauCeti.BraidGroup.halfTwist 3) = MulAut.conj (of 0) * rotAut := by
  rw [TauCeti.BraidGroup.halfTwist_three, _root_.map_mul, _root_.map_mul, braid3ToAut_sigma_zero,
    braid3ToAut_sigma_one]
  refine mulAut_ext_of fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, MulAut.mul_def, MulEquiv.trans_apply, elemAlpha_of_zero,
      elemBeta_of_zero, _root_.map_mul, _root_.map_inv, elemAlpha_of_one, rotAut_of_zero,
      MulAut.conj_apply]; group
  · simp only [Fin.mk_one, MulAut.mul_def, MulEquiv.trans_apply, elemAlpha_of_one, _root_.map_mul,
      elemBeta_of_zero, elemBeta_of_one, _root_.map_inv, elemAlpha_of_zero, rotAut_of_one,
      MulAut.conj_apply]; group

private lemma outAutMk_braid3ToAut_halfTwist :
    MulAut.outAutMk (FreeGroup (Fin 2)) (braid3ToAut (TauCeti.BraidGroup.halfTwist 3)) =
      MulAut.outAutMk (FreeGroup (Fin 2)) rotAut := by
  rw [braid3ToAut_halfTwist, _root_.map_mul, MulAut.outAutMk_conj, one_mul]

private lemma rotAut_sq_eq_generatorInversion :
    rotAut ^ 2 = TauCeti.FreeGroup.generatorInversion :=
  mulAut_ext_of fun i ↦ by
    change (rotAut * rotAut) (of i) = _; fin_cases i <;> simp [MulAut.mul_def]

private lemma rotAut_pow_four : rotAut ^ 4 = 1 :=
  mulAut_ext_of fun i ↦ by
    change (rotAut * (rotAut * (rotAut * rotAut))) (of i) = of i
    fin_cases i <;> simp [MulAut.mul_def]

private lemma outAutMk_braid3ToAut_fullTwist_sq :
    MulAut.outAutMk (FreeGroup (Fin 2)) (braid3ToAut (TauCeti.BraidGroup.fullTwist 3)) ^ 2 = 1 := by
  rw [TauCeti.BraidGroup.fullTwist_def, _root_.map_pow, _root_.map_pow,
    outAutMk_braid3ToAut_halfTwist, ← pow_mul, ← _root_.map_pow, rotAut_pow_four, _root_.map_one]

private lemma reflAut_conj_elemAlpha :
    reflAut * elemAlpha * reflAut = MulAut.conj (of 0) * elemAlpha⁻¹ :=
  mulAut_ext_of fun i ↦ by
    fin_cases i
    · simp only [Fin.zero_eta, MulAut.mul_def, MulEquiv.trans_apply, reflAut_of_zero,
        elemAlpha_of_zero, MulAut.inv_def, elemAlpha_symm_of_zero, MulAut.conj_apply]; group
    · simp only [Fin.mk_one, MulAut.mul_def, MulEquiv.trans_apply, reflAut_of_one, _root_.map_inv,
        elemAlpha_of_one, _root_.map_mul, reflAut_of_zero, MulAut.inv_def, elemAlpha_symm_of_one,
        MulAut.conj_apply]; group

private lemma reflAut_conj_elemBeta : reflAut * elemBeta * reflAut = elemBeta⁻¹ :=
  mulAut_ext_of fun i ↦ by
    fin_cases i
    · simp only [Fin.zero_eta, MulAut.mul_def, MulEquiv.trans_apply, reflAut_of_zero,
        elemBeta_of_zero, _root_.map_mul, _root_.map_inv, reflAut_of_one, MulAut.inv_def,
        elemBeta_symm_of_zero]; group
    · simp only [Fin.mk_one, MulAut.mul_def, MulEquiv.trans_apply, reflAut_of_one, _root_.map_inv,
        elemBeta_of_one, MulAut.inv_def, elemBeta_symm_of_one]; group

private def outBraidHom : TauCeti.BraidGroup 3 →* MulAut.OutAut (FreeGroup (Fin 2)) :=
  (MulAut.outAutMk (FreeGroup (Fin 2))).comp braid3ToAut

@[simp] private lemma outBraidHom_apply (b : TauCeti.BraidGroup 3) :
    outBraidHom b = MulAut.outAutMk (FreeGroup (Fin 2)) (braid3ToAut b) := rfl

private lemma outAutMk_reflAut_sq :
    MulAut.outAutMk (FreeGroup (Fin 2)) reflAut *
      MulAut.outAutMk (FreeGroup (Fin 2)) reflAut = 1 := by
  rw [← _root_.map_mul, reflAut_sq, _root_.map_one]

private lemma outAutMk_reflAut_mul_cancel_left (x : MulAut.OutAut (FreeGroup (Fin 2))) :
    MulAut.outAutMk (FreeGroup (Fin 2)) reflAut *
      (MulAut.outAutMk (FreeGroup (Fin 2)) reflAut * x) = x := by
  rw [← mul_assoc, outAutMk_reflAut_sq, one_mul]

private lemma outAutMk_reflAut_inv :
    (MulAut.outAutMk (FreeGroup (Fin 2)) reflAut)⁻¹ =
      MulAut.outAutMk (FreeGroup (Fin 2)) reflAut :=
  inv_eq_of_mul_eq_one_right outAutMk_reflAut_sq

private lemma conj_reflAut_mem_outBraidRange (b : TauCeti.BraidGroup 3) :
    MulAut.outAutMk (FreeGroup (Fin 2)) reflAut * outBraidHom b *
        MulAut.outAutMk (FreeGroup (Fin 2)) reflAut ∈ outBraidHom.range := by
  let c : MulAut (MulAut.OutAut (FreeGroup (Fin 2))) :=
    MulAut.conj (MulAut.outAutMk (FreeGroup (Fin 2)) reflAut)
  have hc (x) : c x = MulAut.outAutMk (FreeGroup (Fin 2)) reflAut * x *
      MulAut.outAutMk (FreeGroup (Fin 2)) reflAut := by
    dsimp only [c]; rw [MulAut.conj_apply, outAutMk_reflAut_inv]
  rw [← hc]
  induction b using TauCeti.BraidGroup.sigma_induction_on with
  | sigma i =>
    fin_cases i
    · refine ⟨(TauCeti.BraidGroup.sigma (0 : Fin (3 - 1)))⁻¹, ?_⟩
      change outBraidHom (TauCeti.BraidGroup.sigma (0 : Fin (3 - 1)))⁻¹ =
        c (outBraidHom (TauCeti.BraidGroup.sigma (0 : Fin (3 - 1))))
      rw [hc, _root_.map_inv, outBraidHom_apply, braid3ToAut_sigma_zero, ← _root_.map_mul,
        ← _root_.map_mul, reflAut_conj_elemAlpha, _root_.map_mul, MulAut.outAutMk_conj, one_mul,
        _root_.map_inv]
    · refine ⟨(TauCeti.BraidGroup.sigma (1 : Fin (3 - 1)))⁻¹, ?_⟩
      change outBraidHom (TauCeti.BraidGroup.sigma (1 : Fin (3 - 1)))⁻¹ =
        c (outBraidHom (TauCeti.BraidGroup.sigma (1 : Fin (3 - 1))))
      rw [hc, _root_.map_inv, outBraidHom_apply, braid3ToAut_sigma_one, ← _root_.map_mul,
        ← _root_.map_mul, reflAut_conj_elemBeta, _root_.map_inv]
  | one => simp
  | mul u v ihu ihv => rw [_root_.map_mul, _root_.map_mul]; exact Subgroup.mul_mem _ ihu ihv
  | inv u ihu => rw [_root_.map_inv, _root_.map_inv]; exact Subgroup.inv_mem _ ihu

private def outIndexTwoSubgroup : Subgroup (MulAut.OutAut (FreeGroup (Fin 2))) where
  carrier := { ψ | (∃ b, ψ = outBraidHom b) ∨
    (∃ b, ψ = MulAut.outAutMk (FreeGroup (Fin 2)) reflAut * outBraidHom b) }
  one_mem' := Or.inl ⟨1, (_root_.map_one outBraidHom).symm⟩
  mul_mem' := by
    rintro x y (⟨b₁, rfl⟩ | ⟨b₁, rfl⟩) (⟨b₂, rfl⟩ | ⟨b₂, rfl⟩)
    · exact Or.inl ⟨b₁ * b₂, (_root_.map_mul outBraidHom b₁ b₂).symm⟩
    · obtain ⟨b₁', hb₁'⟩ := conj_reflAut_mem_outBraidRange b₁
      refine Or.inr ⟨b₁' * b₂, ?_⟩
      rw [_root_.map_mul, hb₁', ← outAutMk_reflAut_mul_cancel_left (outBraidHom b₁ * _)]; group
    · exact Or.inr ⟨b₁ * b₂, by rw [_root_.map_mul, mul_assoc]⟩
    · obtain ⟨b₁', hb₁'⟩ := conj_reflAut_mem_outBraidRange b₁
      exact Or.inl ⟨b₁' * b₂, by rw [_root_.map_mul, hb₁']; group⟩
  inv_mem' := by
    rintro x (⟨b, rfl⟩ | ⟨b, rfl⟩)
    · exact Or.inl ⟨b⁻¹, (_root_.map_inv outBraidHom b).symm⟩
    · obtain ⟨b', hb'⟩ := conj_reflAut_mem_outBraidRange b⁻¹
      exact Or.inr ⟨b', by rw [hb', _root_.map_inv, mul_inv_rev, outAutMk_reflAut_inv,
        mul_assoc (MulAut.outAutMk _ reflAut), outAutMk_reflAut_mul_cancel_left]⟩

private lemma permFinTwo_eq_refl_or_swap :
    ∀ σ : Equiv.Perm (Fin 2), σ = Equiv.refl (Fin 2) ∨ σ = Equiv.swap 0 1 := by decide

private lemma finTwo_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma signedPermAut_mem_outIndexTwoSubgroup (σ : Equiv.Perm (Fin 2)) (ε : Fin 2 → Bool) :
    MulAut.outAutMk (FreeGroup (Fin 2)) (signedPermAut σ ε) ∈ outIndexTwoSubgroup := by
  have hrot : MulAut.outAutMk (FreeGroup (Fin 2)) rotAut ∈ outIndexTwoSubgroup :=
    Or.inl ⟨TauCeti.BraidGroup.halfTwist 3, outAutMk_braid3ToAut_halfTwist.symm⟩
  have hrefl : MulAut.outAutMk (FreeGroup (Fin 2)) reflAut ∈ outIndexTwoSubgroup :=
    Or.inr ⟨1, by simp⟩
  have eqOf (ψ : MulAut (FreeGroup (Fin 2))) (h0 : signedPermAut σ ε (of 0) = ψ (of 0))
      (h1 : signedPermAut σ ε (of 1) = ψ (of 1)) : signedPermAut σ ε = ψ :=
    mulAut_ext_of fun i ↦ by fin_cases i; exacts [h0, h1]
  rcases permFinTwo_eq_refl_or_swap σ with rfl | rfl <;> cases h0 : ε 0 <;> cases h1 : ε 1
  · rw [eqOf (rotAut * rotAut) (by simp [MulAut.mul_def, mk_singleton_eq, h0])
      (by simp [MulAut.mul_def, mk_singleton_eq, h1]), _root_.map_mul]
    exact outIndexTwoSubgroup.mul_mem hrot hrot
  · rw [eqOf (rotAut * (rotAut * reflAut)) (by simp [MulAut.mul_def, mk_singleton_eq, h0])
      (by simp [MulAut.mul_def, mk_singleton_eq, h1]), _root_.map_mul, _root_.map_mul]
    exact outIndexTwoSubgroup.mul_mem hrot (outIndexTwoSubgroup.mul_mem hrot hrefl)
  · rw [eqOf reflAut (by simp [mk_singleton_eq, h0]) (by simp [mk_singleton_eq, h1])]; exact hrefl
  · rw [eqOf 1 (by simp [mk_singleton_eq, h0]) (by simp [mk_singleton_eq, h1]), _root_.map_one]
    exact outIndexTwoSubgroup.one_mem
  · rw [eqOf (rotAut * reflAut) (by simp [MulAut.mul_def, mk_singleton_eq, h0])
      (by simp [MulAut.mul_def, mk_singleton_eq, h1]), _root_.map_mul]
    exact outIndexTwoSubgroup.mul_mem hrot hrefl
  · rw [eqOf rotAut (by simp [mk_singleton_eq, h0]) (by simp [mk_singleton_eq, h1])]; exact hrot
  · rw [eqOf (reflAut * rotAut * reflAut) (by simp [MulAut.mul_def, mk_singleton_eq, h0])
      (by simp [MulAut.mul_def, mk_singleton_eq, h1]), _root_.map_mul, _root_.map_mul]
    exact outIndexTwoSubgroup.mul_mem (outIndexTwoSubgroup.mul_mem hrefl hrot) hrefl
  · rw [eqOf (reflAut * rotAut) (by simp [MulAut.mul_def, mk_singleton_eq, h0])
      (by simp [MulAut.mul_def, mk_singleton_eq, h1]), _root_.map_mul]
    exact outIndexTwoSubgroup.mul_mem hrefl hrot

private lemma whiteheadAut_geom_fin_two_mem_outIndexTwoSubgroup {A : Finset (Fin 2 × Bool)}
    {a : Fin 2 × Bool} (ha : IsGeometricWhiteheadCut A a) :
    MulAut.outAutMk (FreeGroup (Fin 2)) (whiteheadAut A a) ∈ outIndexTwoSubgroup := by
  -- Step 1: Extract the two-element cut `A = {a, b}` with distinct generator indices
  obtain ⟨⟨ha_in, hbar_out⟩, hcard_ge, hcard_le⟩ := (isGeometricWhiteheadCut_iff A a).mp ha
  obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp (by omega : A.card = 2)
  obtain ⟨b, hb_ne, rfl⟩ : ∃ b, b ≠ a ∧ A = {a, b} := by
    rw [hxy_eq] at ha_in
    rcases Finset.mem_insert.mp ha_in with rfl | hy
    · exact ⟨y, hxy.symm, hxy_eq⟩
    · obtain rfl := Finset.mem_singleton.mp hy
      exact ⟨x, hxy, by rw [hxy_eq, Finset.pair_comm]⟩
  have hfst_ne : b.1 ≠ a.1 := fun hfst ↦ by
    rcases (SignedGen.fst_eq_iff_eq_or_eq_bar b a).mp hfst with rfl | hbar
    · exact hb_ne rfl
    · exact hbar_out (hbar ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  -- Step 2: Case-split on generator indices and signs, reducing to `α^{±1}` or `β^{±1}` mod `Inn`
  have hα : MulAut.outAutMk (FreeGroup (Fin 2)) elemAlpha ∈ outIndexTwoSubgroup :=
    Or.inl ⟨TauCeti.BraidGroup.sigma (0 : Fin (3 - 1)), by simp⟩
  have hβ : MulAut.outAutMk (FreeGroup (Fin 2)) elemBeta ∈ outIndexTwoSubgroup :=
    Or.inl ⟨TauCeti.BraidGroup.sigma (1 : Fin (3 - 1)), by simp⟩
  rcases a with ⟨ai, ab⟩; rcases b with ⟨bi, bb⟩
  rcases finTwo_eq_zero_or_one ai with rfl | rfl <;>
    rcases finTwo_eq_zero_or_one bi with rfl | rfl
  · exact (hfst_ne rfl).elim
  · cases ab <;> cases bb
    · have heq : whiteheadAut {(0, false), (1, false)} (0, false) =
          MulAut.conj (of 0)⁻¹ * elemAlpha :=
        mulAut_ext_of fun i ↦ by fin_cases i <;> simp [whiteheadGenImg_def, mk_singleton_eq,
          MulAut.mul_def]
      rw [heq, _root_.map_mul, MulAut.outAutMk_conj, one_mul]; exact hα
    · have heq : whiteheadAut {(0, false), (1, true)} (0, false) = elemAlpha⁻¹ :=
        mulAut_ext_of fun i ↦ by fin_cases i <;> simp [whiteheadGenImg_def, mk_singleton_eq,
          MulAut.inv_def]
      rw [heq, _root_.map_inv]; exact outIndexTwoSubgroup.inv_mem hα
    · have heq : whiteheadAut {(0, true), (1, false)} (0, true) =
          MulAut.conj (of 0) * elemAlpha⁻¹ :=
        mulAut_ext_of fun i ↦ by fin_cases i <;> simp [whiteheadGenImg_def, mk_singleton_eq,
          MulAut.mul_def, MulAut.inv_def]
      rw [heq, _root_.map_mul, MulAut.outAutMk_conj, one_mul, _root_.map_inv]
      exact outIndexTwoSubgroup.inv_mem hα
    · have heq : whiteheadAut {(0, true), (1, true)} (0, true) = elemAlpha :=
        mulAut_ext_of fun i ↦ by fin_cases i <;> simp [whiteheadGenImg_def, mk_singleton_eq]
      rw [heq]; exact hα
  · cases ab <;> cases bb
    · have heq : whiteheadAut {(1, false), (0, false)} (1, false) = elemBeta⁻¹ :=
        mulAut_ext_of fun i ↦ by fin_cases i <;> simp [whiteheadGenImg_def, mk_singleton_eq,
          MulAut.inv_def]
      rw [heq, _root_.map_inv]; exact outIndexTwoSubgroup.inv_mem hβ
    · have heq : whiteheadAut {(1, false), (0, true)} (1, false) =
          elemBeta * (MulAut.conj (of 1))⁻¹ :=
        mulAut_ext_of fun i ↦ by
          fin_cases i
          · simp [whiteheadGenImg_def, mk_singleton_eq, MulAut.mul_def, MulAut.inv_def]
            group
          · simp [whiteheadGenImg_def, MulAut.mul_def, ← _root_.map_inv]
      rw [heq, _root_.map_mul, _root_.map_inv, MulAut.outAutMk_conj, inv_one, mul_one]; exact hβ
    · have heq : whiteheadAut {(1, true), (0, false)} (1, true) = elemBeta :=
        mulAut_ext_of fun i ↦ by fin_cases i <;> simp [whiteheadGenImg_def, mk_singleton_eq]
      rw [heq]; exact hβ
    · have heq : whiteheadAut {(1, true), (0, true)} (1, true) = elemBeta⁻¹ * MulAut.conj (of 1) :=
        mulAut_ext_of fun i ↦ by
          fin_cases i
          · simp [whiteheadGenImg_def, mk_singleton_eq, MulAut.mul_def, MulAut.inv_def]
            group
          · simp [whiteheadGenImg_def, MulAut.mul_def, MulAut.inv_def]
      rw [heq, _root_.map_mul, MulAut.outAutMk_conj, mul_one, _root_.map_inv]
      exact outIndexTwoSubgroup.inv_mem hβ
  · exact (hfst_ne rfl).elim

private lemma outIndexTwoSubgroup_eq_top : outIndexTwoSubgroup = ⊤ := by
  rw [eq_top_iff]; intro ψ _
  obtain ⟨φ, rfl⟩ := MulAut.outAutMk_surjective (FreeGroup (Fin 2)) ψ
  have hle : geometricWhiteheadSubgroup 2 ≤
      outIndexTwoSubgroup.comap (MulAut.outAutMk (FreeGroup (Fin 2))) := by
    rw [geometricWhiteheadSubgroup_def, Subgroup.closure_le]
    rintro η (⟨A, a, ha, rfl⟩ | ⟨σ, ε, rfl⟩)
    · exact whiteheadAut_geom_fin_two_mem_outIndexTwoSubgroup ha
    · exact signedPermAut_mem_outIndexTwoSubgroup σ ε
  exact hle (mem_geometricWhiteheadSubgroup (by decide : 2 ≤ 2) φ)

private lemma outAut_fin_two_cases (ψ : MulAut.OutAut (FreeGroup (Fin 2))) :
    (∃ b, ψ = outBraidHom b) ∨
      (∃ b, ψ = MulAut.outAutMk (FreeGroup (Fin 2)) reflAut * outBraidHom b) := by
  have h : ψ ∈ outIndexTwoSubgroup := by rw [outIndexTwoSubgroup_eq_top]; trivial
  exact h

private lemma autToGL_elemAlpha_coe :
    (autToGL 2 elemAlpha : Matrix (Fin 2) (Fin 2) ℤ) = (T : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T, FreeGroup.expSum_of]

private lemma autToGL_elemBeta_coe :
    (autToGL 2 elemBeta : Matrix (Fin 2) (Fin 2) ℤ) =
      ((tPrime⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.SL2_inv_expl, coe_tPrime, FreeGroup.expSum_of]

private lemma det_autToGL_reflAut : (autToGL 2 reflAut : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by
  have hmat : (autToGL 2 reflAut : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [FreeGroup.expSum_of]
  rw [hmat, Matrix.det_fin_two]; decide

private lemma det_autToGL_braid3ToAut (b : TauCeti.BraidGroup 3) :
    (autToGL 2 (braid3ToAut b) : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
  let dHom : TauCeti.BraidGroup 3 →* ℤˣ :=
    (Matrix.GeneralLinearGroup.det.comp (autToGL 2)).comp braid3ToAut
  change (dHom b : ℤ) = 1
  have htriv : dHom = 1 := TauCeti.BraidGroup.hom_ext fun i ↦ by
    fin_cases i <;> ext
    · change (autToGL 2 (braid3ToAut (TauCeti.BraidGroup.sigma 0)) :
        Matrix (Fin 2) (Fin 2) ℤ).det = 1
      rw [braid3ToAut_sigma_zero, autToGL_elemAlpha_coe]; exact T.property
    · change (autToGL 2 (braid3ToAut (TauCeti.BraidGroup.sigma 1)) :
        Matrix (Fin 2) (Fin 2) ℤ).det = 1
      rw [braid3ToAut_sigma_one, autToGL_elemBeta_coe]; exact (tPrime⁻¹).property
  rw [htriv]; rfl

private noncomputable def braid3ToSL2Z : TauCeti.BraidGroup 3 →* SL(2, ℤ) where
  toFun b := ⟨(autToGL 2 (braid3ToAut b) : Matrix (Fin 2) (Fin 2) ℤ), det_autToGL_braid3ToAut b⟩
  map_one' := Subtype.ext (by simp)
  map_mul' b₁ b₂ := by
    ext i j
    change (autToGL 2 (braid3ToAut (b₁ * b₂)) : Matrix (Fin 2) (Fin 2) ℤ) i j =
      ((autToGL 2 (braid3ToAut b₁) : Matrix (Fin 2) (Fin 2) ℤ) *
        (autToGL 2 (braid3ToAut b₂) : Matrix (Fin 2) (Fin 2) ℤ)) i j
    rw [_root_.map_mul, _root_.map_mul, Units.val_mul]

private lemma toGL_braid3ToSL2Z (b : TauCeti.BraidGroup 3) :
    Matrix.SpecialLinearGroup.toGL (braid3ToSL2Z b) = autToGL 2 (braid3ToAut b) := Units.ext rfl

private lemma pslMk_braid3ToSL2Z (b : TauCeti.BraidGroup 3) :
    (braid3ToSL2Z b : PSL(2, ℤ)) = TauCeti.BraidGroup.toPSL2Z b := by
  let q : SL(2, ℤ) →* PSL(2, ℤ) := QuotientGroup.mk' (Subgroup.center SL(2, ℤ))
  change (q.comp braid3ToSL2Z) b = TauCeti.BraidGroup.toPSL2Z b
  refine DFunLike.congr_fun (TauCeti.BraidGroup.hom_ext fun i ↦ ?_) b
  fin_cases i
  · change (braid3ToSL2Z (TauCeti.BraidGroup.sigma 0) : PSL(2, ℤ)) =
      TauCeti.BraidGroup.toPSL2Z (TauCeti.BraidGroup.sigma 0)
    rw [TauCeti.BraidGroup.toPSL2Z_sigma_zero, rademacherL_def]
    exact congrArg (fun M : SL(2, ℤ) ↦ (M : PSL(2, ℤ))) (Subtype.ext (by
      change (autToGL 2 (braid3ToAut _) : Matrix (Fin 2) (Fin 2) ℤ) = _
      rw [braid3ToAut_sigma_zero, autToGL_elemAlpha_coe]))
  · change (braid3ToSL2Z (TauCeti.BraidGroup.sigma 1) : PSL(2, ℤ)) =
      TauCeti.BraidGroup.toPSL2Z (TauCeti.BraidGroup.sigma 1)
    rw [TauCeti.BraidGroup.toPSL2Z_sigma_one, rademacherR_eq_coe_tPrime, ← QuotientGroup.mk_inv]
    exact congrArg (fun M : SL(2, ℤ) ↦ (M : PSL(2, ℤ))) (Subtype.ext (by
      change (autToGL 2 (braid3ToAut _) : Matrix (Fin 2) (Fin 2) ℤ) = _
      rw [braid3ToAut_sigma_one, autToGL_elemBeta_coe]))

private lemma braid3ToSL2Z_fullTwist :
    braid3ToSL2Z (TauCeti.BraidGroup.fullTwist 3) = -1 := by
  apply Subtype.ext
  change (autToGL 2 (braid3ToAut (TauCeti.BraidGroup.fullTwist 3)) : Matrix (Fin 2) (Fin 2) ℤ) =
    ((-1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
  have hmat : autToGL 2 (braid3ToAut (TauCeti.BraidGroup.fullTwist 3)) =
      autToGL 2 TauCeti.FreeGroup.generatorInversion := by
    rw [← outAutToGL_outAutMk, ← outBraidHom_apply, TauCeti.BraidGroup.fullTwist_def,
      _root_.map_pow, outBraidHom_apply, outAutMk_braid3ToAut_halfTwist, ← _root_.map_pow,
      rotAut_sq_eq_generatorInversion, outAutToGL_outAutMk]
  rw [hmat]; ext i j; fin_cases i <;> fin_cases j <;> simp [FreeGroup.expSum_of]

private lemma neg_one_sl2z_zpow_eq_one_iff_even (m : ℤ) :
    (-1 : SL(2, ℤ)) ^ m = 1 ↔ Even m := by
  have hsq : (-1 : SL(2, ℤ)) ^ (2 : ℤ) = 1 := by decide
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ by rw [hk, ← two_mul, zpow_mul, hsq, one_zpow]⟩
  by_contra hodd
  obtain ⟨k, rfl⟩ := Int.not_even_iff_odd.mp hodd
  rw [zpow_add, zpow_one, zpow_mul, hsq, one_zpow, one_mul] at h
  have h00 := congrArg (fun M : SL(2, ℤ) ↦ (M : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h
  simp at h00

private lemma outAutToGL_two_injective : Function.Injective (outAutToGL 2) := by
  rw [injective_iff_map_eq_one]; intro ψ hψ
  rcases outAut_fin_two_cases ψ with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · have hgl : Matrix.SpecialLinearGroup.toGL (braid3ToSL2Z b) = 1 := by
      rw [toGL_braid3ToSL2Z]; simpa [outBraidHom_apply, outAutToGL_outAutMk] using hψ
    have hsl : braid3ToSL2Z b = 1 := Subtype.ext (Units.ext_iff.mp hgl)
    have hb_ker : b ∈ TauCeti.BraidGroup.toPSL2Z.ker := by
      change TauCeti.BraidGroup.toPSL2Z b = 1
      rw [← pslMk_braid3ToSL2Z, hsl, QuotientGroup.mk_one]
    rw [TauCeti.BraidGroup.ker_toPSL2Z_eq_zpowers_fullTwist, Subgroup.mem_zpowers_iff] at hb_ker
    obtain ⟨m, rfl⟩ := hb_ker
    rw [_root_.map_zpow, braid3ToSL2Z_fullTwist, neg_one_sl2z_zpow_eq_one_iff_even] at hsl
    obtain ⟨r, rfl⟩ := hsl
    rw [← two_mul, zpow_mul, _root_.map_zpow, zpow_two, ← sq, _root_.map_pow, outBraidHom_apply,
      outAutMk_braid3ToAut_fullTwist_sq, one_zpow]
  · have hdet := congrArg (fun M : GL (Fin 2) ℤ ↦ (M : Matrix (Fin 2) (Fin 2) ℤ).det) hψ
    rw [_root_.map_mul, outAutToGL_outAutMk, outBraidHom_apply, outAutToGL_outAutMk, Units.val_mul,
      Units.val_one, Matrix.det_mul, Matrix.det_one, det_autToGL_reflAut,
      det_autToGL_braid3ToAut] at hdet
    omega

private lemma autToGL_two_surjective_sl2z (M : SL(2, ℤ)) :
    ∃ b : TauCeti.BraidGroup 3, autToGL 2 (braid3ToAut b) = Matrix.SpecialLinearGroup.toGL M := by
  obtain ⟨b₀, hb₀⟩ := TauCeti.BraidGroup.toPSL2Z_surjective (M : PSL(2, ℤ))
  rw [← pslMk_braid3ToSL2Z, QuotientGroup.eq,
    Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at hb₀
  rcases hb₀ with hpos | hneg
  · exact ⟨b₀, (toGL_braid3ToSL2Z b₀).symm.trans
      (congrArg Matrix.SpecialLinearGroup.toGL (inv_mul_eq_one.mp hpos))⟩
  · refine ⟨b₀ * TauCeti.BraidGroup.fullTwist 3, ?_⟩
    rw [← toGL_braid3ToSL2Z, _root_.map_mul, braid3ToSL2Z_fullTwist]
    apply congrArg Matrix.SpecialLinearGroup.toGL
    have hM : M = -(braid3ToSL2Z b₀) := by
      simpa [mul_neg_one] using congrArg (braid3ToSL2Z b₀ * ·) hneg
    rw [hM, mul_neg_one]

/-- **Surjectivity in Nielsen's Theorem (1917)**: the abelianization matrix homomorphism
`FreeGroup.autToGL 2 : MulAut (FreeGroup (Fin 2)) →* GL (Fin 2) ℤ` is surjective. -/
theorem autToGL_two_surjective : Function.Surjective (autToGL 2) := by
  intro g
  have hunit : IsUnit (g : Matrix (Fin 2) (Fin 2) ℤ).det := g.det.isUnit
  rcases Int.isUnit_iff.mp hunit with hdet1 | hdet_neg1
  · obtain ⟨b, hb⟩ := autToGL_two_surjective_sl2z ⟨(g : Matrix (Fin 2) (Fin 2) ℤ), hdet1⟩
    exact ⟨braid3ToAut b, hb.trans (Units.ext rfl)⟩
  · set g' : GL (Fin 2) ℤ := autToGL 2 reflAut * g
    have hdet' : (g' : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
      dsimp only [g']; rw [Units.val_mul, Matrix.det_mul, det_autToGL_reflAut, hdet_neg1]; ring
    obtain ⟨b, hb⟩ := autToGL_two_surjective_sl2z ⟨(g' : Matrix (Fin 2) (Fin 2) ℤ), hdet'⟩
    refine ⟨reflAut * braid3ToAut b, ?_⟩
    rw [_root_.map_mul, hb, show Matrix.SpecialLinearGroup.toGL
      (⟨(g' : Matrix (Fin 2) (Fin 2) ℤ), hdet'⟩ : SL(2, ℤ)) = g' from Units.ext rfl]
    dsimp only [g']
    rw [← mul_assoc, ← _root_.map_mul, reflAut_sq, _root_.map_one, one_mul]

/-- **Bijectivity in Nielsen's Theorem (1917)**: the outer abelianization homomorphism
`FreeGroup.outAutToGL 2 : MulAut.OutAut (FreeGroup (Fin 2)) →* GL (Fin 2) ℤ` is bijective. -/
theorem outAutToGL_two_bijective : Function.Bijective (outAutToGL 2) :=
  ⟨outAutToGL_two_injective, fun g ↦
    let ⟨φ, hφ⟩ := autToGL_two_surjective g
    ⟨MulAut.outAutMk (FreeGroup (Fin 2)) φ, hφ⟩⟩

/-- **Kernel in Nielsen's Theorem (1917)**: the kernel of
`FreeGroup.autToGL 2 : MulAut (FreeGroup (Fin 2)) →* GL (Fin 2) ℤ` equals the inner automorphism
subgroup `MulAut.innerAut (FreeGroup (Fin 2))`. -/
theorem ker_autToGL_two : (autToGL 2).ker = MulAut.innerAut (FreeGroup (Fin 2)) := by
  ext φ
  rw [← MulAut.ker_outAutMk, MonoidHom.mem_ker, MonoidHom.mem_ker, ← outAutToGL_outAutMk 2 φ]
  exact ⟨fun h ↦ (injective_iff_map_eq_one (outAutToGL 2)).mp outAutToGL_two_injective _ h,
    fun h ↦ by rw [h, _root_.map_one]⟩

/-- **Abelianization Kernel in Rank Two (Nielsen 1917)**: an automorphism of `FreeGroup (Fin 2)`
acts trivially on `Abelianization (FreeGroup (Fin 2))` if and only if it is inner. -/
theorem ker_abelianizationHom_two :
    (MulAut.abelianizationHom (FreeGroup (Fin 2))).ker = MulAut.innerAut (FreeGroup (Fin 2)) := by
  ext φ; rw [← mem_ker_autToGL_iff_mem_ker_abelianizationHom, ker_autToGL_two]

end RankTwo

end FreeGroup

namespace MulAut.OutAut

/-- **Nielsen's Theorem (1917)**: canonical group isomorphism
`MulAut.OutAut (FreeGroup (Fin 2)) ≃* Matrix.GeneralLinearGroup (Fin 2) ℤ` induced by the action of
$\mathrm{Aut}(F_2)$ on the abelianization $F_2^{\mathrm{ab}} \cong \mathbb{Z}^2$. -/
noncomputable def rankTwoEquivGL2Z :
    MulAut.OutAut (FreeGroup (Fin 2)) ≃* Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  MulEquiv.ofBijective (FreeGroup.outAutToGL 2) FreeGroup.outAutToGL_two_bijective

/-- Underlying homomorphism of `MulAut.OutAut.rankTwoEquivGL2Z`. -/
theorem rankTwoEquivGL2Z_toMonoidHom : rankTwoEquivGL2Z.toMonoidHom = FreeGroup.outAutToGL 2 := by
  rfl

/-- Evaluation of `MulAut.OutAut.rankTwoEquivGL2Z` on `QuotientGroup.mk φ`. -/
@[simp, grind =]
theorem rankTwoEquivGL2Z_mk (φ : MulAut (FreeGroup (Fin 2))) :
    rankTwoEquivGL2Z (QuotientGroup.mk φ) = FreeGroup.autToGL 2 φ := by rfl

/-- Evaluation of `MulAut.OutAut.rankTwoEquivGL2Z` on `MulAut.outAutMk (FreeGroup (Fin 2)) φ`. -/
@[grind =]
theorem rankTwoEquivGL2Z_outAutMk (φ : MulAut (FreeGroup (Fin 2))) :
    rankTwoEquivGL2Z (MulAut.outAutMk (FreeGroup (Fin 2)) φ) = FreeGroup.autToGL 2 φ := by rfl

/-- **Coordinate-free Nielsen's Theorem (1917)**: the canonical outer action homomorphism
`MulAut.OutAut.toAbelianizationAut (FreeGroup (Fin 2))` from `OutAut (FreeGroup (Fin 2))` to
`MulAut (Abelianization (FreeGroup (Fin 2)))` is bijective. -/
theorem toAbelianizationAut_rankTwo_bijective :
    Function.Bijective (MulAut.OutAut.toAbelianizationAut (FreeGroup (Fin 2))) := by
  refine ⟨(injective_iff_map_eq_one _).mpr fun ψ hψ ↦ ?_, fun α ↦ ?_⟩
  -- Step 1: Injectivity via `ker(abelianizationHom) = Inn(F₂)`
  · obtain ⟨φ, rfl⟩ := MulAut.outAutMk_surjective (FreeGroup (Fin 2)) ψ
    change MulAut.OutAut.toAbelianizationAut (FreeGroup (Fin 2)) (QuotientGroup.mk φ) = 1 at hψ
    rw [MulAut.OutAut.toAbelianizationAut_mk] at hψ
    have hker : φ ∈ (MulAut.abelianizationHom (FreeGroup (Fin 2))).ker := hψ
    rwa [FreeGroup.ker_abelianizationHom_two, ← QuotientGroup.eq_one_iff] at hker
  -- Step 2: Surjectivity by conjugating `α` to `GL(2, ℤ)` along `abelianizationEquiv 2`
  · let e := FreeGroup.abelianizationEquiv 2
    let β : Multiplicative (Fin 2 → ℤ) ≃* Multiplicative (Fin 2 → ℤ) := (e.symm.trans α).trans e
    let linEquiv : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
      AddEquiv.toIntLinearEquiv
        { toFun := fun v ↦ Multiplicative.toAdd (β (Multiplicative.ofAdd v))
          invFun := fun v ↦ Multiplicative.toAdd (β.symm (Multiplicative.ofAdd v))
          left_inv := fun v ↦ by simp
          right_inv := fun v ↦ by simp
          map_add' := fun u v ↦ by rw [ofAdd_add, map_mul, toAdd_mul] }
    let M : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
      Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv linEquiv)
    obtain ⟨φ, hφ⟩ := FreeGroup.autToGL_two_surjective M
    refine ⟨MulAut.outAutMk (FreeGroup (Fin 2)) φ, MulEquiv.ext fun x ↦ e.injective <|
      Multiplicative.toAdd.injective ?_⟩
    have hm := FreeGroup.toAdd_abelianizationEquiv_abelianizationHom 2 φ x
    rw [MulAut.abelianizationHom_apply] at hm
    have hM : (M : Matrix (Fin 2) (Fin 2) ℤ).mulVec (Multiplicative.toAdd (e x)) =
        linEquiv (Multiplicative.toAdd (e x)) := by
      have h1 := Matrix.GeneralLinearGroup.toLin_apply M (Multiplicative.toAdd (e x))
      simp only [M, MulEquiv.apply_symm_apply] at h1
      exact h1.symm
    change Multiplicative.toAdd (e (φ.abelianizationCongr x)) = Multiplicative.toAdd (e (α x))
    rw [hm, hφ, hM]
    change Multiplicative.toAdd (β (Multiplicative.ofAdd (Multiplicative.toAdd (e x)))) = _
    simp [β]

/-- Canonical coordinate-free group isomorphism
`MulAut.OutAut (FreeGroup (Fin 2)) ≃* MulAut (Abelianization (FreeGroup (Fin 2)))`. -/
noncomputable def rankTwoEquivAbelianizationAut :
    MulAut.OutAut (FreeGroup (Fin 2)) ≃* MulAut (Group.Abelianization (FreeGroup (Fin 2))) :=
  MulEquiv.ofBijective (MulAut.OutAut.toAbelianizationAut (FreeGroup (Fin 2)))
    toAbelianizationAut_rankTwo_bijective

/-- Evaluation of `MulAut.OutAut.rankTwoEquivAbelianizationAut` on `QuotientGroup.mk φ`. -/
@[simp, grind =]
theorem rankTwoEquivAbelianizationAut_mk (φ : MulAut (FreeGroup (Fin 2))) :
    rankTwoEquivAbelianizationAut (QuotientGroup.mk φ) = φ.abelianizationCongr := by rfl

end MulAut.OutAut

end
