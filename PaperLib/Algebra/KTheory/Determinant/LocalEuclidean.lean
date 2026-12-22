/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.Determinant.Splitting
public import PaperLib.Algebra.KTheory.ReducedK0.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.PicardGroup

import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.StableEquivalent
import TauCeti.Algebra.Category.ModuleCat.Finrank

/-!
# Algebraic `K₀`, `Pic`, and `K₁` for Local Rings and Euclidean Domains

This module develops (under standard Lean axioms) calculations of Picard groups, projective `K₀`,
elementary matrix
generation, special `K₁`, and stabilized determinant isomorphisms over local commutative rings and
Euclidean domains:

1. **Local rings and PIDs (`Pic`, `K₀`, `K̃₀`, and `Aut(K₀)`)**:
   * Triviality of `CommRing.Pic S` for local rings and principal ideal domains
     (`CommRing.Pic.subsingleton_of_isLocalRing`,
     `CommRing.Pic.subsingleton_of_isPrincipalIdealRing`).
   * Freeness of finitely generated projective modules over any local commutative ring `S`, rank
     isomorphism `TauCeti.projectiveFinrankEquivOfLocalRing : K₀(S) ≃+ ℤ` inverse to
     `TauCeti.freeClassHom S`, vanishing `K̃₀(S) = 0`, and automorphism group identification
     `Multiplicative (AddAut K₀(S)) ≃* Multiplicative (ZMod 2)`
     (`TauCeti.exactK0AddAutEquivZModTwoOfLocalRing`).
2. **Elementary generation and `K₁(S) ≃* Sˣ` for local rings and Euclidean domains**:
   * Every matrix `A : GL (Fin n) S` with `det A = 1` over a local commutative ring `S` lies in
     `elementarySubgroup (Fin n) S` (`TauCeti.mem_elementarySubgroup_of_isLocalRing_of_det_eq_one`),
     hence `SK₁(S) = 1` and `TauCeti.AlgebraicK1.detEquivOfLocalRing : K₁(S) ≃* Sˣ`.
   * Every matrix `A : GL (Fin n) S` with `det A = 1` over a Euclidean domain `S` lies in
     `elementarySubgroup (Fin n) S`
     (`TauCeti.mem_elementarySubgroup_of_euclideanDomain_of_det_eq_one`), hence `SK₁(S) = 1` and
     `TauCeti.AlgebraicK1.detEquivOfEuclideanDomain : K₁(S) ≃* Sˣ`.
3. **Concrete `[Nontrivial]` witnesses** on `ℤ`, `ℚ`, and `ℤ_[3]`.

## Main declarations

* `CommRing.Pic.subsingleton_of_isLocalRing`, `CommRing.Pic.subsingleton_of_isPrincipalIdealRing`
* `TauCeti.projectiveFinrankEquivOfLocalRing`,
  `TauCeti.instSubsingletonReducedProjectiveK0OfLocalRing`, `TauCeti.intUnitsMulEquivZModTwo`,
  `TauCeti.exactK0AddAutEquivZModTwoOfLocalRing`
* `TauCeti.mem_elementarySubgroup_of_isLocalRing_of_det_eq_one`,
  `TauCeti.instSubsingletonSpecialK1OfLocalRing`, `TauCeti.AlgebraicK1.detEquivOfLocalRing`
* `TauCeti.mem_elementarySubgroup_of_euclideanDomain_of_det_eq_one`,
  `TauCeti.instSubsingletonSpecialK1OfEuclideanDomain`,
  `TauCeti.AlgebraicK1.detEquivOfEuclideanDomain`

## References

* Shachar Carmeli, Kiran Luecke, *The spectrum of units of algebraic $K$-theory*,
  arXiv:2410.10126 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u

/-! ### 1. standard Lean axioms `Pic`, `K₀`, and `Aut(K₀)` for Local Rings and PIDs -/

namespace CommRing.Pic

/-- Over a local commutative ring `S`, the Picard group `CommRing.Pic S` is trivial. -/
theorem subsingleton_of_isLocalRing (S : Type u) [CommRing S] [IsLocalRing S] :
    Subsingleton (CommRing.Pic S) :=
  inferInstance

/-- Over a principal ideal domain `S` (in particular any Euclidean domain), `CommRing.Pic S` is
trivial. -/
theorem subsingleton_of_isPrincipalIdealRing (S : Type u) [CommRing S] [IsDomain S]
    [IsPrincipalIdealRing S] :
    Subsingleton (CommRing.Pic S) :=
  inferInstance

end CommRing.Pic

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

/-- Over a local commutative ring `S`, every finitely generated projective `S`-module is free. -/
instance instFreeFiniteProjectiveObjOfLocalRing (S : Type u) [CommRing S] [IsLocalRing S]
    (P : (finiteProjectiveModules S).FullSubcategory) :
    Module.Free S P.obj := by
  obtain ⟨hfin, hproj⟩ := finiteProjectiveModules_iff.mp P.property
  exact Module.free_of_flat_of_isLocalRing

/-- Additive invariant on finitely generated projective `S`-modules over a local ring `S` given by
module rank. -/
noncomputable def projectiveFinrankSplitInvariantOfLocalRing (S : Type u)
    [CommRing S] [IsLocalRing S] :
    SplitK0.AdditiveInvariant (finiteProjectiveModules S).FullSubcategory ℤ where
  obj P := (Module.finrank S P.obj : ℤ)
  map_iso _ _ e :=
    congrArg Nat.cast (((finiteProjectiveModules S).ι.mapIso e).toLinearEquiv.finrank_eq)
  map_biprod P Q := by
    have h := (FiniteProjectiveModules.biprodLinearEquiv P Q).finrank_eq.trans Module.finrank_prod
    exact_mod_cast h

/-- Over any local commutative ring `S`, module rank induces a canonical isomorphism
`K₀(S) ≃+ ℤ` inverse to `freeClassHom S`. -/
noncomputable def projectiveFinrankEquivOfLocalRing (S : Type u) [CommRing S] [IsLocalRing S] :
    ExactK0.{u} (finiteProjectiveModulesExactStructure S) ≃+ ℤ :=
  AddMonoidHom.toAddEquiv
    ((SplitK0.lift.{u, u, u + 1, 0} (projectiveFinrankSplitInvariantOfLocalRing S)).comp
      (finiteProjectiveModulesFromSplitEquiv S).symm.toAddMonoidHom)
    (freeClassHom S)
    (ExactK0.hom_ext fun P ↦ by
      have hunit : (freeUnitObj S).obj ≃ₗ[S] S := (eqToIso (freeUnitObj_obj S)).toLinearEquiv
      have hsplit : SplitK0.of.{u} P = Module.finrank S P.obj • SplitK0.of.{u} (freeUnitObj S) :=
        SplitK0.of_eq_nsmul_of_linearEquiv_fin (X := P) (R' := freeUnitObj S)
          (Module.finBasis S P.obj).equivFun hunit
      have hexact :
          (ExactK0.of.{u, u, u + 1} P : ExactK0.{u} (finiteProjectiveModulesExactStructure S)) =
            Module.finrank S P.obj • ExactK0.of.{u, u, u + 1} (freeUnitObj S) := by
        simpa using congrArg (finiteProjectiveModulesFromSplitEquiv S) hsplit
      simpa [projectiveFinrankSplitInvariantOfLocalRing, natCast_zsmul] using hexact.symm)
    (AddMonoidHom.ext_int <| by
      change SplitK0.lift.{u, u, u + 1, 0} (projectiveFinrankSplitInvariantOfLocalRing S)
          ((finiteProjectiveModulesFromSplitEquiv S).symm (freeClassHom S 1)) = 1
      rw [freeClassHom_one, finiteProjectiveModulesFromSplitEquiv_symm_of, SplitK0.lift_of]
      change (Module.finrank S (freeUnitObj S).obj : ℤ) = 1
      rw [freeUnitObj_obj]
      exact congrArg Nat.cast (ModuleCat.finrank_of_self S))

/-- `projectiveFinrankEquivOfLocalRing S` sends `[P]` to `Module.finrank S P.obj`. -/
@[simp] theorem projectiveFinrankEquivOfLocalRing_of (S : Type u) [CommRing S] [IsLocalRing S]
    (P : (finiteProjectiveModules S).FullSubcategory) :
    projectiveFinrankEquivOfLocalRing S (ExactK0.of.{u, u, u + 1} P) =
      (Module.finrank S P.obj : ℤ) := by
  change SplitK0.lift.{u, u, u + 1, 0} (projectiveFinrankSplitInvariantOfLocalRing S)
      ((finiteProjectiveModulesFromSplitEquiv S).symm (ExactK0.of.{u, u, u + 1} P)) = _
  rw [finiteProjectiveModulesFromSplitEquiv_symm_of, SplitK0.lift_of]
  rfl

/-- Inverse of `projectiveFinrankEquivOfLocalRing S` sends `m` to `freeClassHom S m`. -/
@[simp] theorem projectiveFinrankEquivOfLocalRing_symm_apply (S : Type u) [CommRing S]
    [IsLocalRing S] (m : ℤ) :
    (projectiveFinrankEquivOfLocalRing S).symm m = freeClassHom S m :=
  rfl

/-- Inverse additive homomorphism of `projectiveFinrankEquivOfLocalRing S` is `freeClassHom S`. -/
@[simp] theorem projectiveFinrankEquivOfLocalRing_symm_toAddMonoidHom (S : Type u)
    [CommRing S] [IsLocalRing S] :
    ((projectiveFinrankEquivOfLocalRing S).symm : ℤ →+ _) = freeClassHom S := by
  ext; simp

/-- Over a local commutative ring `S`, the reduced projective class group `K̃₀(S)` vanishes. -/
instance instSubsingletonReducedProjectiveK0OfLocalRing (S : Type u) [CommRing S] [IsLocalRing S] :
    Subsingleton (ReducedProjectiveK0 S) := by
  refine ⟨fun a b ↦ ?_⟩
  induction a using ReducedProjectiveK0.induction_on with | mk x =>
  induction b using ReducedProjectiveK0.induction_on with | mk y =>
  obtain ⟨m, rfl⟩ := (projectiveFinrankEquivOfLocalRing S).symm.surjective x
  obtain ⟨n, rfl⟩ := (projectiveFinrankEquivOfLocalRing S).symm.surjective y
  simp

/-- Multiplicative equivalence `ℤˣ ≃* Multiplicative (ZMod 2)` sending `1 ↦ 1` and
`-1 ↦ ofAdd 1`. -/
def intUnitsMulEquivZModTwo : ℤˣ ≃* Multiplicative (ZMod 2) where
  toFun u := if u = 1 then 1 else Multiplicative.ofAdd 1
  invFun z := if Multiplicative.toAdd z = 0 then 1 else -1
  left_inv u := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> decide
  right_inv z := by
    have hz : Multiplicative.toAdd z = 0 ∨ Multiplicative.toAdd z = 1 := by
      have : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      exact this _
    rcases hz with h0 | h1
    · simp only [h0, ↓reduceIte]; exact Multiplicative.toAdd.injective h0.symm
    · simp only [h1, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte,
        show (-1 : ℤˣ) ≠ 1 by decide]
      exact Multiplicative.toAdd.injective h1.symm
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;> decide

/-- Evaluating `intUnitsMulEquivZModTwo` at `u : ℤˣ`. -/
@[simp] theorem intUnitsMulEquivZModTwo_apply (u : ℤˣ) :
    intUnitsMulEquivZModTwo u = if u = 1 then 1 else Multiplicative.ofAdd 1 :=
  rfl

/-- Multiplicative automorphism group of `K₀(S)` for a local commutative ring `S`:
`Multiplicative (AddAut (K₀(S))) ≃* Multiplicative (ZMod 2)`, transporting `AddAut ℤ ≃* ℤˣ`
along `projectiveFinrankEquivOfLocalRing S`. -/
noncomputable def exactK0AddAutEquivZModTwoOfLocalRing (S : Type u) [CommRing S] [IsLocalRing S] :
    Multiplicative (AddAut (ExactK0.{u} (finiteProjectiveModulesExactStructure S))) ≃*
      Multiplicative (ZMod 2) :=
  let e : ExactK0.{u} (finiteProjectiveModulesExactStructure S) ≃+ ℤ :=
    projectiveFinrankEquivOfLocalRing S
  let φ : Multiplicative (AddAut (ExactK0.{u} (finiteProjectiveModulesExactStructure S))) ≃*
      Multiplicative (AddAut ℤ) :=
    AddEquiv.toMultiplicative (AddAut.congr e)
  let ψ : Multiplicative (AddAut ℤ) ≃* ℤˣ :=
    { toFun := fun g ↦
        let g' : AddAut ℤ := Multiplicative.toAdd g
        Units.mk (g' 1) (g'.symm 1)
          (by
            have h1 := g'.apply_symm_apply 1
            have hmul : g' (g'.symm 1) = g' 1 * g'.symm 1 := by
              simpa [smul_eq_mul, mul_comm] using map_zsmul g' (g'.symm 1) 1
            linarith)
          (by
            have h1 := g'.symm_apply_apply 1
            have hmul : g'.symm (g' 1) = g'.symm 1 * g' 1 := by
              simpa [smul_eq_mul, mul_comm] using map_zsmul g'.symm (g' 1) 1
            linarith)
      invFun := fun u ↦ Multiplicative.ofAdd
        { toFun := fun m ↦ (u : ℤ) * m
          invFun := fun m ↦ (↑u⁻¹ : ℤ) * m
          left_inv := fun m ↦ by
            dsimp only
            rw [← mul_assoc, u.inv_mul, one_mul]
          right_inv := fun m ↦ by
            dsimp only
            rw [← mul_assoc, u.mul_inv, one_mul]
          map_add' := fun m n ↦ mul_add _ m n }
      left_inv := fun g ↦ by
        apply Multiplicative.toAdd.injective
        refine AddEquiv.ext fun m ↦ ?_
        change (Multiplicative.toAdd g) 1 * m = (Multiplicative.toAdd g) m
        simpa [smul_eq_mul, mul_comm] using (map_zsmul (Multiplicative.toAdd g) m 1).symm
      right_inv := fun u ↦ by
        ext
        change (u : ℤ) * 1 = (u : ℤ)
        exact mul_one (u : ℤ)
      map_mul' := fun f g ↦ by
        ext
        simp only [toAdd_mul, AddAut.coe_add, Function.comp_apply, Units.val_mul]
        simpa [smul_eq_mul, mul_comm] using
          map_zsmul (Multiplicative.toAdd f) ((Multiplicative.toAdd g) 1) 1 }
  φ.trans (ψ.trans intUnitsMulEquivZModTwo)

end TauCeti

/-! ### 2. standard Lean axioms Elementary Generation & `K₁(S) ≃* Sˣ` for Local Rings and ED -/

namespace TauCeti

open Matrix
open PaperLib.Algebra.KTheory (SpecialK1 glOfUnits glOfUnits_apply mem_specialK1_iff)

private lemma det_eq_one_of_mem_elementarySubgroup {n : Type*} [DecidableEq n] [Fintype n]
    {C : Type*} [CommRing C] {E : GL n C} (hE : E ∈ elementarySubgroup n C) :
    Matrix.GeneralLinearGroup.det E = 1 := by
  have hle : elementarySubgroup n C ≤ (Matrix.GeneralLinearGroup.det : GL n C →* Cˣ).ker := by
    rw [elementarySubgroup_le_iff]
    intro i j hij c
    rw [MonoidHom.mem_ker]
    exact det_transvectionUnit hij c
  exact hle hE

private lemma det_eq_one_fin_one_eq_one {C : Type*} [CommRing C] {A : GL (Fin 1) C}
    (hA : Matrix.GeneralLinearGroup.det A = 1) : A = 1 := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Units.val_one, Matrix.one_apply_eq]
  have hv := congrArg Units.val hA
  simpa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_one] using hv

private lemma blockDiagGL_one_mem_elementarySubgroup {n : ℕ} {C : Type*} [CommRing C]
    (B : GL (Fin n) C) (hB : B ∈ elementarySubgroup (Fin n) C) :
    blockDiagGL (1 : GL (Fin 1) C) B ∈ elementarySubgroup (Fin (1 + n)) C := by
  let e : Fin n ⊕ Fin 1 ≃ Fin (1 + n) := (Equiv.sumComm (Fin n) (Fin 1)).trans finSumFinEquiv
  have hmem : fromBlocksGL (B, (1 : GL (Fin 1) C)) ∈ elementarySubgroup (Fin n ⊕ Fin 1) C :=
    map_elementarySubgroup_le_elementarySubgroup ⟨B, hB, rfl⟩
  have hre : e.reindexGL C (fromBlocksGL (B, (1 : GL (Fin 1) C))) ∈
      elementarySubgroup (Fin (1 + n)) C := by
    rw [← Equiv.map_reindexGL_elementarySubgroup (A := C) e]
    exact ⟨_, hmem, rfl⟩
  convert hre using 1
  ext i j
  rw [coe_blockDiagGL, Equiv.coe_reindexGL, coe_fromBlocksGL]
  simp only [e, Equiv.symm_trans_apply, Equiv.sumComm_symm, Matrix.submatrix_apply,
    Equiv.sumComm_apply]
  rcases finSumFinEquiv.symm i with i₁ | i₂ <;> rcases finSumFinEquiv.symm j with j₁ | j₂ <;>
    simp

private lemma whitehead_blockDiag_mem_elementarySubgroup {n : ℕ} {C : Type*} [CommRing C]
    (u : Cˣ) :
    blockDiagGL (glOfUnits C u)
        (blockDiagGL (glOfUnits C u⁻¹) (1 : GL (Fin n) C)) ∈
      elementarySubgroup (Fin (1 + (1 + n))) C := by
  have hw : fromBlocksGL (glOfUnits C u, (glOfUnits C u)⁻¹) ∈
      elementarySubgroup (Fin 1 ⊕ Fin 1) C :=
    fromBlocksGL_inv_mem_elementarySubgroup (glOfUnits C u)
  let e₂ : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv
  have hw2 : e₂.reindexGL C (fromBlocksGL (glOfUnits C u, (glOfUnits C u)⁻¹)) ∈
      elementarySubgroup (Fin 2) C := by
    rw [← Equiv.map_reindexGL_elementarySubgroup (A := C) e₂]
    exact ⟨_, hw, rfl⟩
  have hblk : fromBlocksGL (e₂.reindexGL C (fromBlocksGL (glOfUnits C u, (glOfUnits C u)⁻¹)),
      (1 : GL (Fin n) C)) ∈ elementarySubgroup (Fin 2 ⊕ Fin n) C :=
    map_elementarySubgroup_le_elementarySubgroup ⟨_, hw2, rfl⟩
  have hfin : (finSumFinEquiv.reindexGL C (fromBlocksGL
      (e₂.reindexGL C (fromBlocksGL (glOfUnits C u, (glOfUnits C u)⁻¹)), (1 : GL (Fin n) C))) :
        GL (Fin (2 + n)) C) ∈ elementarySubgroup (Fin (2 + n)) C := by
    rw [← Equiv.map_reindexGL_elementarySubgroup (A := C)
      (finSumFinEquiv : Fin 2 ⊕ Fin n ≃ Fin (2 + n))]
    exact ⟨_, hblk, rfl⟩
  have hcast : 2 + n = 1 + (1 + n) := by omega
  let e_cast : Fin (2 + n) ≃ Fin (1 + (1 + n)) := finCongr hcast
  have hfin' : e_cast.reindexGL C (finSumFinEquiv.reindexGL C (fromBlocksGL
      (e₂.reindexGL C (fromBlocksGL (glOfUnits C u, (glOfUnits C u)⁻¹)), (1 : GL (Fin n) C)))) ∈
      elementarySubgroup (Fin (1 + (1 + n))) C := by
    rw [← Equiv.map_reindexGL_elementarySubgroup (A := C) e_cast]
    exact ⟨_, hfin, rfl⟩
  have hinv : (glOfUnits C u)⁻¹ = glOfUnits C u⁻¹ := (map_inv (glOfUnits C) u).symm
  convert hfin' using 1
  ext i j
  rw [coe_blockDiagGL, Equiv.coe_reindexGL, Equiv.coe_reindexGL, coe_fromBlocksGL, hinv]
  have h012 : ∀ k : Fin (1 + (1 + n)),
      k = 0 ∨ k = ⟨1, by omega⟩ ∨ ∃ k' : Fin n, (k : ℕ) = k'.val + 2 := by
    intro k
    by_cases h0 : (k : ℕ) = 0
    · exact Or.inl (Fin.ext h0)
    · by_cases h1 : (k : ℕ) = 1
      · exact Or.inr (Or.inl (Fin.ext h1))
      · exact Or.inr (Or.inr ⟨⟨k.val - 2, by omega⟩, by simp; omega⟩)
  have hlhs_0 : finSumFinEquiv.symm (0 : Fin (1 + (1 + n))) = Sum.inl 0 :=
    finSumFinEquiv_symm_apply_castAdd 0
  have hlhs_1 : finSumFinEquiv.symm (⟨1, by omega⟩ : Fin (1 + (1 + n))) =
      Sum.inr (Fin.castAdd n (0 : Fin 1)) := by
    have hnat : (⟨1, by omega⟩ : Fin (1 + (1 + n))) =
        Fin.natAdd 1 (Fin.castAdd n (0 : Fin 1)) := by ext; simp
    rw [hnat, finSumFinEquiv_symm_apply_natAdd]
  have hlhs_2 : ∀ (k : Fin (1 + (1 + n))) (k' : Fin n), (k : ℕ) = k'.val + 2 →
      finSumFinEquiv.symm k = Sum.inr (Fin.natAdd 1 k') := fun k k' hk ↦ by
    have hnat : k = Fin.natAdd 1 (Fin.natAdd 1 k') := by ext; simp [hk]; omega
    rw [hnat, finSumFinEquiv_symm_apply_natAdd]
  have hrhs_0 : finSumFinEquiv.symm (e_cast.symm (0 : Fin (1 + (1 + n)))) =
      Sum.inl (0 : Fin 2) := by
    have hnat : e_cast.symm 0 = Fin.castAdd n (0 : Fin 2) := by ext; simp [e_cast]
    rw [hnat, finSumFinEquiv_symm_apply_castAdd]
  have hrhs_1 : finSumFinEquiv.symm (e_cast.symm (⟨1, by omega⟩ : Fin (1 + (1 + n)))) =
      Sum.inl (1 : Fin 2) := by
    have hnat : e_cast.symm ⟨1, by omega⟩ = Fin.castAdd n (1 : Fin 2) := by
      ext; simp [e_cast]
    rw [hnat, finSumFinEquiv_symm_apply_castAdd]
  have hrhs_2 : ∀ (k : Fin (1 + (1 + n))) (k' : Fin n), (k : ℕ) = k'.val + 2 →
      finSumFinEquiv.symm (e_cast.symm k) = Sum.inr k' := fun k k' hk ↦ by
    have hnat : e_cast.symm k = Fin.natAdd 2 k' := by ext; simp [e_cast, hk]; omega
    rw [hnat, finSumFinEquiv_symm_apply_natAdd]
  have he2_0 : e₂.symm (0 : Fin 2) = Sum.inl 0 := by
    have hnat : (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) := by ext; simp
    rw [hnat, finSumFinEquiv_symm_apply_castAdd]
  have he2_1 : e₂.symm (1 : Fin 2) = Sum.inr 0 := by
    have hnat : (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) := by ext; simp
    rw [hnat, finSumFinEquiv_symm_apply_natAdd]
  have h1n_0 : finSumFinEquiv.symm (Fin.castAdd n (0 : Fin 1)) = Sum.inl 0 :=
    finSumFinEquiv_symm_apply_castAdd 0
  have h1n_k : ∀ k' : Fin n, finSumFinEquiv.symm (Fin.natAdd 1 k') = Sum.inr k' :=
    fun k' ↦ finSumFinEquiv_symm_apply_natAdd k'
  rcases h012 i with rfl | rfl | ⟨i', hi'⟩ <;> rcases h012 j with rfl | rfl | ⟨j', hj'⟩
  · simp [hlhs_0, hrhs_0, he2_0]
  · simp [hlhs_0, hlhs_1, hrhs_0, hrhs_1, he2_0, he2_1]
  · simp [hlhs_0, hlhs_2 _ j' hj', hrhs_0, hrhs_2 _ j' hj']
  · simp [hlhs_1, hlhs_0, hrhs_1, hrhs_0, he2_1, he2_0]
  · simp [hlhs_1, hrhs_1, he2_1, coe_blockDiagGL, h1n_0]
  · simp [hlhs_1, hlhs_2 _ j' hj', hrhs_1, hrhs_2 _ j' hj', coe_blockDiagGL, h1n_0, h1n_k]
  · simp [hlhs_2 _ i' hi', hlhs_0, hrhs_2 _ i' hi', hrhs_0]
  · simp [hlhs_2 _ i' hi', hlhs_1, hrhs_2 _ i' hi', hrhs_1, coe_blockDiagGL, h1n_k, h1n_0]
  · simp [hlhs_2 _ i' hi', hlhs_2 _ j' hj', hrhs_2 _ i' hi', hrhs_2 _ j' hj',
      coe_blockDiagGL, h1n_k]

private lemma mul_transvectionUnit_left_entry {m : ℕ} {C : Type*} [Ring C] {i j : Fin m}
    (hij : i ≠ j) (c : C) (A : GL (Fin m) C) (a b : Fin m) :
    ((transvectionUnit hij c * A : GL (Fin m) C) : Matrix (Fin m) (Fin m) C) a b =
      if a = i then A a b + c * A j b else A a b := by
  rw [Units.val_mul, coe_transvectionUnit_eq_one_add_single, Matrix.add_mul, Matrix.one_mul,
    Matrix.add_apply, Matrix.mul_apply]
  by_cases ha : a = i
  · subst ha
    rw [ite_eq_left rfl, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      rw [single_apply_of_col_ne _ _ hkj.symm, zero_mul]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · rw [ite_eq_right ha]
    have h0 : ∑ k : Fin m, single i j c a k * A k b = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [single_apply_of_row_ne (Ne.symm ha), zero_mul]
    rw [h0, add_zero]

private lemma mul_transvectionUnit_right_entry {m : ℕ} {C : Type*} [Ring C] {i j : Fin m}
    (hij : i ≠ j) (c : C) (A : GL (Fin m) C) (a b : Fin m) :
    ((A * transvectionUnit hij c : GL (Fin m) C) : Matrix (Fin m) (Fin m) C) a b =
      if b = j then A a j + A a i * c else A a b := by
  rw [Units.val_mul, coe_transvectionUnit_eq_one_add_single, Matrix.mul_add, Matrix.mul_one,
    Matrix.add_apply, Matrix.mul_apply]
  by_cases hb : b = j
  · subst hb
    rw [ite_eq_left rfl, Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      rw [single_apply_of_row_ne hki.symm, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · rw [ite_eq_right hb]
    have h0 : ∑ k : Fin m, A a k * single i j c k b = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        have hkj : j ≠ b := Ne.symm hb
        rw [single_apply_of_col_ne _ _ hkj, mul_zero]
    rw [h0, add_zero]

private lemma prod_clear_col0 {m : ℕ} {C : Type*} [CommRing C]
    (u : Cˣ) (A : GL (Fin (m + 1)) C) (h00 : A 0 0 = u) :
    ∃ E ∈ elementarySubgroup (Fin (m + 1)) C,
      (E * A) 0 0 = u ∧ (∀ i : Fin (m + 1), i ≠ 0 → (E * A) i 0 = 0) := by
  have step : ∀ k : ℕ, k ≤ m → ∃ E ∈ elementarySubgroup (Fin (m + 1)) C,
      (E * A) 0 0 = u ∧
      (∀ i : Fin (m + 1), i ≠ 0 → (i : ℕ) ≤ k → (E * A) i 0 = 0) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨1, one_mem _, by simpa using h00, fun i hi0 hi ↦ ?_⟩
      have hi_val : (i : ℕ) = 0 := Nat.le_zero.mp hi
      exact absurd (Fin.ext hi_val) hi0
    | succ k ih =>
      obtain ⟨E, hE, hE00, hEcol⟩ := ih (Nat.le_of_succ_le hk)
      let idx : Fin (m + 1) := ⟨k + 1, by omega⟩
      have hidx0 : idx ≠ 0 := Fin.ne_of_val_ne (by simp [idx])
      let c : C := -((E * A) idx 0 * (u⁻¹ : Cˣ))
      let t := transvectionUnit hidx0 c
      refine ⟨t * E, mul_mem (transvectionUnit_mem_elementarySubgroup hidx0 c) hE, ?_, ?_⟩
      · rw [mul_assoc, mul_transvectionUnit_left_entry, ite_eq_right hidx0.symm]
        exact hE00
      · intro i hi0 hik
        rw [mul_assoc, mul_transvectionUnit_left_entry]
        by_cases hi_idx : i = idx
        · subst hi_idx
          rw [ite_eq_left rfl, hE00]
          simp only [c, neg_mul]
          rw [mul_assoc ((E * A) idx 0), ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one,
            add_neg_cancel]
        · rw [ite_eq_right hi_idx]
          have hik' : (i : ℕ) ≤ k := by
            have hne : (i : ℕ) ≠ k + 1 := fun h ↦ hi_idx (Fin.ext h)
            omega
          exact hEcol i hi0 hik'
  obtain ⟨E, hE, hE00, hEcol⟩ := step m le_rfl
  exact ⟨E, hE, hE00, fun i hi ↦ hEcol i hi (Nat.lt_succ_iff.mp i.isLt)⟩

private lemma prod_clear_row0 {m : ℕ} {C : Type*} [CommRing C]
    (u : Cˣ) (A : GL (Fin (m + 1)) C) (h00 : A 0 0 = u)
    (hcol : ∀ i : Fin (m + 1), i ≠ 0 → A i 0 = 0) :
    ∃ F ∈ elementarySubgroup (Fin (m + 1)) C,
      (A * F) 0 0 = u ∧
      (∀ i : Fin (m + 1), i ≠ 0 → (A * F) i 0 = 0) ∧
      (∀ j : Fin (m + 1), j ≠ 0 → (A * F) 0 j = 0) := by
  have step : ∀ k : ℕ, k ≤ m → ∃ F ∈ elementarySubgroup (Fin (m + 1)) C,
      (A * F) 0 0 = u ∧
      (∀ i : Fin (m + 1), i ≠ 0 → (A * F) i 0 = 0) ∧
      (∀ j : Fin (m + 1), j ≠ 0 → (j : ℕ) ≤ k → (A * F) 0 j = 0) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨1, one_mem _, by simpa using h00, fun i hi ↦ by simpa using hcol i hi,
        fun j hj0 hj ↦ ?_⟩
      have hj_val : (j : ℕ) = 0 := Nat.le_zero.mp hj
      exact absurd (Fin.ext hj_val) hj0
    | succ k ih =>
      obtain ⟨F, hF, hF00, hFcol, hFrow⟩ := ih (Nat.le_of_succ_le hk)
      let jdx : Fin (m + 1) := ⟨k + 1, by omega⟩
      have hjdx0 : (0 : Fin (m + 1)) ≠ jdx := (Fin.ne_of_val_ne (by simp [jdx])).symm
      let c : C := -((u⁻¹ : Cˣ) * (A * F) 0 jdx)
      let t := transvectionUnit hjdx0 c
      refine ⟨F * t, mul_mem hF (transvectionUnit_mem_elementarySubgroup hjdx0 c), ?_, ?_, ?_⟩
      · rw [← mul_assoc, mul_transvectionUnit_right_entry, ite_eq_right hjdx0]
        exact hF00
      · intro i hi0
        rw [← mul_assoc, mul_transvectionUnit_right_entry, ite_eq_right hjdx0]
        exact hFcol i hi0
      · intro j hj0 hjk
        rw [← mul_assoc, mul_transvectionUnit_right_entry]
        by_cases hj_jdx : j = jdx
        · subst hj_jdx
          rw [ite_eq_left rfl, hF00]
          simp only [c, mul_neg, ← mul_assoc]
          have hinv : (u : C) * (u⁻¹ : Cˣ) = 1 := u.mul_inv
          rw [hinv, one_mul, add_neg_cancel]
        · rw [ite_eq_right hj_jdx]
          have hjk' : (j : ℕ) ≤ k := by
            have hne : (j : ℕ) ≠ k + 1 := fun h ↦ hj_jdx (Fin.ext h)
            omega
          exact hFrow j hj0 hjk'
  obtain ⟨F, hF, hF00, hFcol, hFrow⟩ := step m le_rfl
  exact ⟨F, hF, hF00, hFcol, fun j hj ↦ hFrow j hj (Nat.lt_succ_iff.mp j.isLt)⟩

private lemma exists_blockDiag_of_unit_00 {m : ℕ} {C : Type*} [CommRing C]
    (u : Cˣ) (A : GL (Fin (1 + m)) C) (h00 : A 0 0 = u)
    (hcol : ∀ i : Fin (1 + m), i ≠ 0 → A i 0 = 0)
    (hrow : ∀ j : Fin (1 + m), j ≠ 0 → A 0 j = 0) :
    ∃ B : GL (Fin m) C, A = blockDiagGL (glOfUnits C u) B := by
  let Bmat : Matrix (Fin m) (Fin m) C := fun i j ↦ A (Fin.natAdd 1 i) (Fin.natAdd 1 j)
  let Binv : Matrix (Fin m) (Fin m) C :=
    fun i j ↦ (A⁻¹ : GL (Fin (1 + m)) C) (Fin.natAdd 1 i) (Fin.natAdd 1 j)
  have hnat_ne : ∀ k : Fin m, Fin.natAdd 1 k ≠ (0 : Fin (1 + m)) := fun k h ↦ by
    have := congrArg Fin.val h
    simp at this
  have hnat_inj : Function.Injective (Fin.natAdd 1 : Fin m → Fin (1 + m)) := by
    intro a b hab
    ext
    have hval := congrArg Fin.val hab
    simpa [Fin.val_natAdd] using hval
  have hmul_val : Bmat * Binv = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hAinv_gl : (A : Matrix (Fin (1 + m)) (Fin (1 + m)) C) *
        ((A⁻¹ : GL (Fin (1 + m)) C) : Matrix (Fin (1 + m)) (Fin (1 + m)) C) = 1 := by
      simp
    have hAinv := congrFun (congrFun hAinv_gl (Fin.natAdd 1 i)) (Fin.natAdd 1 j)
    rw [Matrix.mul_apply, Matrix.one_apply, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type,
      Fin.sum_univ_one] at hAinv
    have h0 : A (Fin.natAdd 1 i) (finSumFinEquiv (Sum.inl 0)) *
        (A⁻¹ : GL (Fin (1 + m)) C) (finSumFinEquiv (Sum.inl 0)) (Fin.natAdd 1 j) = 0 := by
      have hfst : finSumFinEquiv (Sum.inl (0 : Fin 1)) = (0 : Fin (1 + m)) := by ext; simp
      rw [hfst, hcol (Fin.natAdd 1 i) (hnat_ne i), zero_mul]
    rw [h0, zero_add] at hAinv
    simpa [Bmat, Binv, hnat_inj.eq_iff] using hAinv
  have hmul_inv : Binv * Bmat = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hAinv_gl : ((A⁻¹ : GL (Fin (1 + m)) C) : Matrix (Fin (1 + m)) (Fin (1 + m)) C) *
        (A : Matrix (Fin (1 + m)) (Fin (1 + m)) C) = 1 := by
      simp
    have hAinv := congrFun (congrFun hAinv_gl (Fin.natAdd 1 i)) (Fin.natAdd 1 j)
    rw [Matrix.mul_apply, Matrix.one_apply, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type,
      Fin.sum_univ_one] at hAinv
    have h0 : (A⁻¹ : GL (Fin (1 + m)) C) (Fin.natAdd 1 i) (finSumFinEquiv (Sum.inl 0)) *
        A (finSumFinEquiv (Sum.inl 0)) (Fin.natAdd 1 j) = 0 := by
      have hfst : finSumFinEquiv (Sum.inl (0 : Fin 1)) = (0 : Fin (1 + m)) := by ext; simp
      rw [hfst, hrow (Fin.natAdd 1 j) (hnat_ne j), mul_zero]
    rw [h0, zero_add] at hAinv
    simpa [Bmat, Binv, hnat_inj.eq_iff] using hAinv
  let B : GL (Fin m) C := ⟨Bmat, Binv, hmul_val, hmul_inv⟩
  refine ⟨B, Units.ext (Matrix.ext fun i j ↦ ?_)⟩
  rw [coe_blockDiagGL]
  have h01 : ∀ k : Fin (1 + m), k = 0 ∨ ∃ k' : Fin m, k = Fin.natAdd 1 k' := fun k ↦ by
    by_cases hk : k = 0
    · exact Or.inl hk
    · refine Or.inr ⟨⟨k.val - 1, by omega⟩, Fin.ext ?_⟩
      have hkpos : 0 < k.val := Nat.pos_of_ne_zero fun h ↦ hk (Fin.ext h)
      simp; omega
  have hgl0 : ((glOfUnits C u : GL (Fin 1) C) : Matrix (Fin 1) (Fin 1) C) 0 0 = u := by
    simp [glOfUnits_apply]
  have hsymm_cast0 : finSumFinEquiv.symm (0 : Fin (1 + m)) = Sum.inl 0 :=
    finSumFinEquiv_symm_apply_castAdd 0
  have hsymm_nat : ∀ k' : Fin m, finSumFinEquiv.symm (Fin.natAdd 1 k') = Sum.inr k' :=
    fun k' ↦ finSumFinEquiv_symm_apply_natAdd k'
  rcases h01 i with rfl | ⟨i', rfl⟩ <;> rcases h01 j with rfl | ⟨j', rfl⟩
  · rw [Matrix.submatrix_apply, hsymm_cast0, Matrix.fromBlocks_apply₁₁, hgl0, h00]
  · rw [Matrix.submatrix_apply, hsymm_cast0, hsymm_nat j', Matrix.fromBlocks_apply₁₂]
    exact hrow (Fin.natAdd 1 j') (hnat_ne j')
  · rw [Matrix.submatrix_apply, hsymm_nat i', hsymm_cast0, Matrix.fromBlocks_apply₂₁]
    exact hcol (Fin.natAdd 1 i') (hnat_ne i')
  · rw [Matrix.submatrix_apply, hsymm_nat i', hsymm_nat j', Matrix.fromBlocks_apply₂₂]

private lemma coe_blockDiagGL_mul {m n : ℕ} {C : Type*} [Ring C]
    (X₁ X₂ : GL (Fin m) C) (Y₁ Y₂ : GL (Fin n) C) :
    (blockDiagGL X₁ Y₁ : GL (Fin (m + n)) C) * blockDiagGL X₂ Y₂ =
      blockDiagGL (X₁ * X₂) (Y₁ * Y₂) := by
  rw [blockDiagGL_def, blockDiagGL_def, blockDiagGL_def, ← map_mul,
    ← map_mul (fromBlocksGL : GL (Fin m) C × GL (Fin n) C →* GL (Fin m ⊕ Fin n) C)
      (X₁, Y₁) (X₂, Y₂)]
  rfl

private lemma elementarySubgroup_ind_step {m : ℕ} {C : Type*} [CommRing C]
    (ih : ∀ A' : GL (Fin (m + 1)) C,
      Matrix.GeneralLinearGroup.det A' = 1 → A' ∈ elementarySubgroup (Fin (m + 1)) C)
    (u : Cˣ) (B : GL (Fin (1 + m)) C)
    (hdet : Matrix.GeneralLinearGroup.det (blockDiagGL (glOfUnits C u) B) = 1) :
    blockDiagGL (glOfUnits C u) B ∈ elementarySubgroup (Fin (1 + (1 + m))) C := by
  let W : GL (Fin (1 + (1 + m))) C :=
    blockDiagGL (glOfUnits C u) (blockDiagGL (glOfUnits C u⁻¹) (1 : GL (Fin m) C))
  have hW : W ∈ elementarySubgroup (Fin (1 + (1 + m))) C :=
    whitehead_blockDiag_mem_elementarySubgroup u
  let B' : GL (Fin (1 + m)) C := blockDiagGL (glOfUnits C u) (1 : GL (Fin m) C) * B
  have hprod : W * blockDiagGL (glOfUnits C 1) B' = blockDiagGL (glOfUnits C u) B := by
    dsimp [W, B']
    rw [coe_blockDiagGL_mul, map_one, mul_one]
    congr 1
    rw [← mul_assoc, coe_blockDiagGL_mul, ← map_mul, inv_mul_cancel, map_one]
    have h1 : blockDiagGL (1 : GL (Fin 1) C) (1 : GL (Fin m) C) = 1 :=
      Units.ext (Matrix.ext fun i j ↦ by
        rw [coe_blockDiagGL, Units.val_one, Units.val_one, Matrix.submatrix_apply,
          Matrix.fromBlocks_one]
        simp [Matrix.one_apply])
    have h1' : blockDiagGL (1 : GL (Fin 1) C) (1 * (1 : GL (Fin m) C)) = 1 := by
      simpa only [one_mul] using h1
    rw [h1', one_mul]
  have hdetB' : Matrix.GeneralLinearGroup.det B' = 1 := by
    have h1 : Matrix.GeneralLinearGroup.det (blockDiagGL (glOfUnits C 1) B') = 1 := by
      have hdetW : Matrix.GeneralLinearGroup.det W = 1 :=
        det_eq_one_of_mem_elementarySubgroup hW
      have hd := congrArg Matrix.GeneralLinearGroup.det hprod
      rw [map_mul, hdetW, one_mul, hdet] at hd
      exact hd
    ext
    have h1' := congrArg Units.val h1
    simpa [Matrix.GeneralLinearGroup.val_det_apply, coe_blockDiagGL,
      Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_one] using h1'
  let e_swap : Fin (m + 1) ≃ Fin (1 + m) := finCongr (Nat.add_comm m 1)
  have hB'mem_swap : e_swap.symm.reindexGL C B' ∈ elementarySubgroup (Fin (m + 1)) C := by
    refine ih (e_swap.symm.reindexGL C B') ?_
    ext
    simpa [Matrix.GeneralLinearGroup.val_det_apply, Equiv.coe_reindexGL,
      Matrix.det_submatrix_equiv_self] using congrArg Units.val hdetB'
  have hB'elt : B' ∈ elementarySubgroup (Fin (1 + m)) C := by
    have hmap := Equiv.map_reindexGL_elementarySubgroup (A := C) e_swap
    have heq : e_swap.reindexGL C (e_swap.symm.reindexGL C B') = B' := by
      ext i j; simp
    rw [← heq, ← hmap]
    exact ⟨_, hB'mem_swap, rfl⟩
  have hB'mem : blockDiagGL (glOfUnits C 1) B' ∈ elementarySubgroup (Fin (1 + (1 + m))) C := by
    rw [map_one]
    exact blockDiagGL_one_mem_elementarySubgroup B' hB'elt
  rw [← hprod]
  exact mul_mem hW hB'mem

private lemma reduce_of_exists_unit_00 {m : ℕ} {C : Type*} [CommRing C]
    (ih : ∀ A' : GL (Fin (m + 1)) C,
      Matrix.GeneralLinearGroup.det A' = 1 → A' ∈ elementarySubgroup (Fin (m + 1)) C)
    (A : GL (Fin (m + 2)) C) (hA : Matrix.GeneralLinearGroup.det A = 1)
    (hunit : ∃ E₀ ∈ elementarySubgroup (Fin (m + 2)) C, IsUnit ((E₀ * A) 0 0)) :
    A ∈ elementarySubgroup (Fin (m + 2)) C := by
  obtain ⟨E₀, hE₀, ⟨u, hu⟩⟩ := hunit
  have h00 : (E₀ * A) 0 0 = u := hu.symm
  obtain ⟨E₁, hE₁, h1_00, h1_col⟩ := prod_clear_col0 u (E₀ * A) h00
  obtain ⟨F₁, hF₁, h2_00, h2_col, h2_row⟩ := prod_clear_row0 u (E₁ * (E₀ * A)) h1_00 h1_col
  have hcast : m + 2 = 1 + (1 + m) := by omega
  let e : Fin (m + 2) ≃ Fin (1 + (1 + m)) := finCongr hcast
  let M : GL (Fin (1 + (1 + m))) C := e.reindexGL C (E₁ * (E₀ * A) * F₁)
  have h00M : M 0 0 = u := by simpa [M, e] using h2_00
  have hcolM : ∀ i : Fin (1 + (1 + m)), i ≠ 0 → M i 0 = 0 := fun i hi ↦ by
    have hi' : e.symm i ≠ 0 := fun h ↦ hi (by simpa [e] using congrArg e h)
    simpa [M, e] using h2_col (e.symm i) hi'
  have hrowM : ∀ j : Fin (1 + (1 + m)), j ≠ 0 → M 0 j = 0 := fun j hj ↦ by
    have hj' : e.symm j ≠ 0 := fun h ↦ hj (by simpa [e] using congrArg e h)
    simpa [M, e] using h2_row (e.symm j) hj'
  obtain ⟨B, hB⟩ := exists_blockDiag_of_unit_00 u M h00M hcolM hrowM
  have hdetM : Matrix.GeneralLinearGroup.det M = 1 := by
    have hdetE : Matrix.GeneralLinearGroup.det (E₁ * (E₀ * A) * F₁) = 1 := by
      simp only [map_mul, det_eq_one_of_mem_elementarySubgroup hE₁,
        det_eq_one_of_mem_elementarySubgroup hE₀, det_eq_one_of_mem_elementarySubgroup hF₁,
        hA, mul_one]
    ext
    have h := congrArg Units.val hdetE
    simpa [M, Matrix.GeneralLinearGroup.val_det_apply, Equiv.coe_reindexGL,
      Matrix.det_submatrix_equiv_self] using h
  have hmemM : M ∈ elementarySubgroup (Fin (1 + (1 + m))) C := by
    rw [hB]
    exact elementarySubgroup_ind_step ih u B (hB ▸ hdetM)
  have hmemMid : E₁ * (E₀ * A) * F₁ ∈ elementarySubgroup (Fin (m + 2)) C := by
    have hinv := Equiv.map_reindexGL_elementarySubgroup (A := C) e.symm
    have he : e.symm.reindexGL C M = E₁ * (E₀ * A) * F₁ := by
      ext i j
      simp [M]
    rw [← he, ← hinv]
    exact ⟨M, hmemM, rfl⟩
  have hAeq : A = E₀⁻¹ * E₁⁻¹ * (E₁ * (E₀ * A) * F₁) * F₁⁻¹ := by
    group
  rw [hAeq]
  exact mul_mem (mul_mem (mul_mem (inv_mem hE₀) (inv_mem hE₁)) hmemMid) (inv_mem hF₁)

private lemma exists_unit_col0_of_isLocalRing {m : ℕ} {S : Type*} [CommRing S] [IsLocalRing S]
    (A : GL (Fin (m + 1)) S) :
    ∃ i₀ : Fin (m + 1), IsUnit (A i₀ 0) := by
  by_contra! h
  have hmem : ∀ i : Fin (m + 1), A i 0 ∈ IsLocalRing.maximalIdeal S := fun i ↦
    (IsLocalRing.mem_maximalIdeal (A i 0)).mpr (h i)
  have hdet_mem : (A : Matrix (Fin (m + 1)) (Fin (m + 1)) S).det ∈ IsLocalRing.maximalIdeal S := by
    rw [Matrix.det_succ_column_zero]
    refine Ideal.sum_mem _ fun i _ ↦ ?_
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (hmem i))
  exact (IsLocalRing.notMem_maximalIdeal.mpr A.det.isUnit) hdet_mem

/-- Over any local commutative ring `S`, every matrix `A ∈ GL (Fin n) S` of determinant `1`
belongs to the elementary subgroup `elementarySubgroup (Fin n) S`. -/
theorem mem_elementarySubgroup_of_isLocalRing_of_det_eq_one {S : Type*} [CommRing S]
    [IsLocalRing S] :
    ∀ {n : ℕ} {A : GL (Fin n) S},
      Matrix.GeneralLinearGroup.det A = 1 → A ∈ elementarySubgroup (Fin n) S
  | 0, A, _ => by
    have h1 : A = 1 := Units.ext (Matrix.ext fun i ↦ Fin.elim0 i)
    rw [h1]
    exact one_mem _
  | 1, A, hA => by
    rw [det_eq_one_fin_one_eq_one hA]
    exact one_mem _
  | m + 2, A, hA => by
    refine reduce_of_exists_unit_00
      (fun A' hA' ↦ mem_elementarySubgroup_of_isLocalRing_of_det_eq_one hA') A hA ?_
    obtain ⟨i₀, hi₀⟩ := exists_unit_col0_of_isLocalRing A
    by_cases h0 : IsUnit (A 0 0)
    · exact ⟨1, one_mem _, by simpa using h0⟩
    · have hi₀0 : (0 : Fin (m + 2)) ≠ i₀ := by
        rintro rfl
        exact h0 hi₀
      refine ⟨transvectionUnit hi₀0 1, transvectionUnit_mem_elementarySubgroup hi₀0 1, ?_⟩
      rw [mul_transvectionUnit_left_entry, ite_eq_left rfl, one_mul]
      rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add (a := -A 0 0)
        (b := A 0 0 + A i₀ 0) (by simpa [neg_add_cancel_left] using hi₀) with hneg | hsum
      · exact absurd ((IsUnit.neg_iff (A 0 0)).mp hneg) h0
      · exact hsum

private lemma subsingleton_specialK1_of_det_eq_one_mem_elementary {C : Type*} [CommRing C]
    (hC : ∀ (n : ℕ) (A : GL (Fin n) C),
      Matrix.GeneralLinearGroup.det A = 1 → A ∈ elementarySubgroup (Fin n) C) :
    Subsingleton (SpecialK1 C) := by
  refine subsingleton_of_forall_eq 1 fun ⟨x, hx⟩ ↦ Subtype.ext ?_
  obtain ⟨n, A, rfl⟩ := AlgebraicK1.exists_mk x
  have hdet : Matrix.GeneralLinearGroup.det A = 1 := by
    simpa only [mem_specialK1_iff, PaperLib.Algebra.KTheory.AlgebraicK1.det_mk] using hx
  exact AlgebraicK1.mk_eq_one_of_mem_elementarySubgroup (hC n A hdet)

/-- Over any commutative ring `C` with `Subsingleton (SpecialK1 C)`, the stabilized determinant
induces `AlgebraicK1 C ≃* Cˣ`. -/
noncomputable def AlgebraicK1.detEquivOfSubsingletonSpecialK1 (C : Type*) [CommRing C]
    [Subsingleton (SpecialK1 C)] :
    AlgebraicK1 C ≃* Cˣ where
  toFun := PaperLib.Algebra.KTheory.AlgebraicK1.det C
  invFun := AlgebraicK1.ofUnits C
  left_inv x := by
    have h1 :
        (⟨x * (AlgebraicK1.ofUnits C (PaperLib.Algebra.KTheory.AlgebraicK1.det C x))⁻¹,
            AlgebraicK1.mul_inv_ofUnits_det_mem_specialK1 x⟩ : SpecialK1 C) = 1 :=
      Subsingleton.elim _ 1
    exact (mul_inv_eq_one.mp (congrArg Subtype.val h1)).symm
  right_inv := PaperLib.Algebra.KTheory.AlgebraicK1.det_ofUnits C
  map_mul' := map_mul (PaperLib.Algebra.KTheory.AlgebraicK1.det C)

/-- Over any local commutative ring `S`, the special `K₁`-group vanishes: `SK₁(S) = 1`. -/
instance instSubsingletonSpecialK1OfLocalRing (S : Type*) [CommRing S] [IsLocalRing S] :
    Subsingleton (SpecialK1 S) :=
  subsingleton_specialK1_of_det_eq_one_mem_elementary fun _ _ ↦
    mem_elementarySubgroup_of_isLocalRing_of_det_eq_one

/-- Over any local commutative ring `S`, the stabilized determinant induces a canonical group
isomorphism `K₁(S) ≃* Sˣ`, with inverse `AlgebraicK1.ofUnits S`. -/
noncomputable def AlgebraicK1.detEquivOfLocalRing (S : Type*) [CommRing S] [IsLocalRing S] :
    AlgebraicK1 S ≃* Sˣ :=
  AlgebraicK1.detEquivOfSubsingletonSpecialK1 S

/-- `AlgebraicK1.detEquivOfLocalRing S` evaluates as
`PaperLib.Algebra.KTheory.AlgebraicK1.det S`. -/
@[simp, grind =]
theorem AlgebraicK1.detEquivOfLocalRing_apply (S : Type*) [CommRing S] [IsLocalRing S]
    (x : AlgebraicK1 S) :
    AlgebraicK1.detEquivOfLocalRing S x = PaperLib.Algebra.KTheory.AlgebraicK1.det S x :=
  rfl

/-- Inverse of `AlgebraicK1.detEquivOfLocalRing S` is `AlgebraicK1.ofUnits S`. -/
@[simp, grind =]
theorem AlgebraicK1.detEquivOfLocalRing_symm_apply (S : Type*) [CommRing S] [IsLocalRing S]
    (u : Sˣ) :
    (AlgebraicK1.detEquivOfLocalRing S).symm u = AlgebraicK1.ofUnits S u :=
  rfl

private lemma col0_exists_ne_zero {m : ℕ} {S : Type*} [EuclideanDomain S]
    (A : GL (Fin (m + 1)) S) :
    ∃ i : Fin (m + 1), A i 0 ≠ 0 := by
  by_contra! h
  exact A.det_ne_zero (Matrix.det_eq_zero_of_column_eq_zero 0 h)

private lemma col0_euclidean_reduce {m : ℕ} {S : Type*} [EuclideanDomain S]
    (A : GL (Fin (m + 1)) S) :
    ∃ E ∈ elementarySubgroup (Fin (m + 1)) S, ∃ i₀ : Fin (m + 1),
      (E * A) i₀ 0 ≠ 0 ∧ ∀ i : Fin (m + 1), i ≠ i₀ → (E * A) i 0 = 0 := by
  classical
  let P : S × ℕ → Prop := fun p ↦
    ∀ (B : GL (Fin (m + 1)) S) (j : Fin (m + 1)),
      B j 0 = p.1 → p.1 ≠ 0 →
      (Finset.univ.filter fun k : Fin (m + 1) ↦ B k 0 ≠ 0).card = p.2 →
      ∃ E ∈ elementarySubgroup (Fin (m + 1)) S, ∃ i₀ : Fin (m + 1),
        (E * B) i₀ 0 ≠ 0 ∧ ∀ i : Fin (m + 1), i ≠ i₀ → (E * B) i 0 = 0
  have hwf : WellFounded (Prod.Lex EuclideanDomain.r (· < ·) : S × ℕ → S × ℕ → Prop) :=
    WellFounded.prod_lex EuclideanDomain.r_wellFounded wellFounded_lt
  have hmain : ∀ p, P p := by
    intro p
    refine hwf.induction p ?_
    rintro ⟨x, c⟩ ih B j rfl hx0 hc
    dsimp only at hx0 hc
    by_cases hle : c ≤ 1
    · refine ⟨1, one_mem _, j, by simpa using hx0, fun i hij ↦ ?_⟩
      by_contra hi0
      rw [one_mul] at hi0
      have hjf : j ∈ Finset.univ.filter fun k : Fin (m + 1) ↦ B k 0 ≠ 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩
      have hif : i ∈ Finset.univ.filter fun k : Fin (m + 1) ↦ B k 0 ≠ 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩
      have h1lt : 1 < c := hc ▸ Finset.one_lt_card.mpr ⟨j, hjf, i, hif, hij.symm⟩
      omega
    · have hc1 : 1 < c := by omega
      rw [← hc] at hc1
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have hex : ∃ i : Fin (m + 1), i ≠ j ∧ B i 0 ≠ 0 := by
        by_cases haj : a = j
        · exact ⟨b, haj ▸ hab.symm, hb⟩
        · exact ⟨a, haj, ha⟩
      obtain ⟨i, hij, hi0⟩ := hex
      let q : S := B i 0 / B j 0
      let t := transvectionUnit hij (-q)
      let B' := t * B
      have hB'_i : B' i 0 = B i 0 % B j 0 := by
        dsimp only [B', t]
        rw [mul_transvectionUnit_left_entry, ite_eq_left rfl]
        have hdiv := EuclideanDomain.div_add_mod (B i 0) (B j 0)
        linear_combination -hdiv
      have hB'_oth : ∀ k : Fin (m + 1), k ≠ i → B' k 0 = B k 0 := fun k hk ↦ by
        dsimp only [B', t]
        rw [mul_transvectionUnit_left_entry, ite_eq_right hk]
      by_cases hrem : B' i 0 = 0
      · let c' := (Finset.univ.filter fun k : Fin (m + 1) ↦ B' k 0 ≠ 0).card
        have hsub : (Finset.univ.filter fun k : Fin (m + 1) ↦ B' k 0 ≠ 0) ⊂
            (Finset.univ.filter fun k : Fin (m + 1) ↦ B k 0 ≠ 0) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩, ?_⟩
            simp [hrem]
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            by_cases hki : k = i
            · subst hki; exact absurd hrem hk
            · rwa [← hB'_oth k hki]
        have hclt : c' < c := hc ▸ Finset.card_lt_card hsub
        obtain ⟨E', hE', i₀, hi₀1, hi₀2⟩ := ih (B j 0, c') (Prod.Lex.right _ hclt)
          B' j (hB'_oth j hij.symm) hx0 rfl
        refine ⟨E' * t, mul_mem hE' (transvectionUnit_mem_elementarySubgroup hij (-q)), i₀,
          ?_, fun k hk ↦ ?_⟩
        · simpa only [mul_assoc] using hi₀1
        · simpa only [mul_assoc] using hi₀2 k hk
      · have hrlt : EuclideanDomain.r (B' i 0) (B j 0) := by
          rw [hB'_i]
          exact EuclideanDomain.mod_lt (B i 0) hx0
        let c' := (Finset.univ.filter fun k : Fin (m + 1) ↦ B' k 0 ≠ 0).card
        obtain ⟨E', hE', i₀, hi₀1, hi₀2⟩ := ih (B' i 0, c') (Prod.Lex.left c' c hrlt)
          B' i rfl hrem rfl
        refine ⟨E' * t, mul_mem hE' (transvectionUnit_mem_elementarySubgroup hij (-q)), i₀,
          ?_, fun k hk ↦ ?_⟩
        · simpa only [mul_assoc] using hi₀1
        · simpa only [mul_assoc] using hi₀2 k hk
  obtain ⟨j₀, hj₀⟩ := col0_exists_ne_zero A
  exact hmain (A j₀ 0, (Finset.univ.filter fun k : Fin (m + 1) ↦ A k 0 ≠ 0).card)
    A j₀ rfl hj₀ rfl

/-- Over any Euclidean domain `S`, every matrix `A ∈ GL (Fin n) S` of determinant `1`
belongs to the elementary subgroup `elementarySubgroup (Fin n) S`. -/
theorem mem_elementarySubgroup_of_euclideanDomain_of_det_eq_one {S : Type*} [EuclideanDomain S] :
    ∀ {n : ℕ} {A : GL (Fin n) S},
      Matrix.GeneralLinearGroup.det A = 1 → A ∈ elementarySubgroup (Fin n) S
  | 0, A, _ => by
    have h1 : A = 1 := Units.ext (Matrix.ext fun i ↦ Fin.elim0 i)
    rw [h1]
    exact one_mem _
  | 1, A, hA => by
    rw [det_eq_one_fin_one_eq_one hA]
    exact one_mem _
  | m + 2, A, hA => by
    refine reduce_of_exists_unit_00
      (fun A' hA' ↦ mem_elementarySubgroup_of_euclideanDomain_of_det_eq_one hA') A hA ?_
    obtain ⟨E, hE, i₀, hi₀_ne, hi₀_col⟩ := col0_euclidean_reduce A
    have hdetE : Matrix.GeneralLinearGroup.det (E * A) = 1 := by
      rw [map_mul, det_eq_one_of_mem_elementarySubgroup hE, hA, one_mul]
    have hi₀_unit : IsUnit ((E * A) i₀ 0) := by
      let M : Matrix (Fin (m + 2)) (Fin (m + 2)) S := (E * A : GL (Fin (m + 2)) S)
      have hdet_eq : M.det = (-1) ^ (i₀ : ℕ) * M i₀ 0 *
          (M.submatrix i₀.succAbove Fin.succ).det := by
        rw [Matrix.det_succ_column_zero]
        refine Finset.sum_eq_single i₀ (fun k _ hk ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i₀) h)
        change (-1) ^ (k : ℕ) * (E * A) k 0 * _ = 0
        rw [hi₀_col k hk, mul_zero, zero_mul]
      have h1 : (1 : S) = (-1) ^ (i₀ : ℕ) * (E * A) i₀ 0 *
          (M.submatrix i₀.succAbove Fin.succ).det := by
        simpa [M, Matrix.GeneralLinearGroup.val_det_apply] using
          (congrArg Units.val hdetE).symm.trans hdet_eq
      exact isUnit_of_dvd_one ⟨(-1) ^ (i₀ : ℕ) * (M.submatrix i₀.succAbove Fin.succ).det, by
        linear_combination h1⟩
    by_cases hi₀0 : i₀ = 0
    · subst hi₀0
      exact ⟨E, hE, hi₀_unit⟩
    · have h0i₀ : (0 : Fin (m + 2)) ≠ i₀ := Ne.symm hi₀0
      refine ⟨transvectionUnit h0i₀ 1 * E,
        mul_mem (transvectionUnit_mem_elementarySubgroup h0i₀ 1) hE, ?_⟩
      rw [mul_assoc, mul_transvectionUnit_left_entry, ite_eq_left rfl,
        hi₀_col 0 h0i₀, zero_add, one_mul]
      exact hi₀_unit

/-- Over any Euclidean domain `S`, the special `K₁`-group vanishes: `SK₁(S) = 1`. -/
instance instSubsingletonSpecialK1OfEuclideanDomain (S : Type*) [EuclideanDomain S] :
    Subsingleton (SpecialK1 S) :=
  subsingleton_specialK1_of_det_eq_one_mem_elementary fun _ _ ↦
    mem_elementarySubgroup_of_euclideanDomain_of_det_eq_one

/-- Over any Euclidean domain `S`, the stabilized determinant induces a canonical group
isomorphism `K₁(S) ≃* Sˣ`, with inverse `AlgebraicK1.ofUnits S`. -/
noncomputable def AlgebraicK1.detEquivOfEuclideanDomain (S : Type*) [EuclideanDomain S] :
    AlgebraicK1 S ≃* Sˣ :=
  AlgebraicK1.detEquivOfSubsingletonSpecialK1 S

/-- `AlgebraicK1.detEquivOfEuclideanDomain S` evaluates as
`PaperLib.Algebra.KTheory.AlgebraicK1.det S`. -/
@[simp, grind =]
theorem AlgebraicK1.detEquivOfEuclideanDomain_apply (S : Type*) [EuclideanDomain S]
    (x : AlgebraicK1 S) :
    AlgebraicK1.detEquivOfEuclideanDomain S x = PaperLib.Algebra.KTheory.AlgebraicK1.det S x :=
  rfl

/-- Inverse of `AlgebraicK1.detEquivOfEuclideanDomain S` is `AlgebraicK1.ofUnits S`. -/
@[simp, grind =]
theorem AlgebraicK1.detEquivOfEuclideanDomain_symm_apply (S : Type*) [EuclideanDomain S]
    (u : Sˣ) :
    (AlgebraicK1.detEquivOfEuclideanDomain S).symm u = AlgebraicK1.ofUnits S u :=
  rfl

/-! ### 3. Concrete `[Nontrivial]` Witnesses -/

/-- Concrete `[Nontrivial]` witness for Euclidean domains (`ℤ`, `ℚ`) and local ring `ℤ_[3]`:
trivial Picard groups, vanishing `SK₁`, `K₀(S) ≃+ ℤ`, and nontrivial `K₁` determinant
isomorphisms. -/
theorem witness_localRing_euclidean_k0_k1 :
    Subsingleton (CommRing.Pic ℤ) ∧
    Subsingleton (CommRing.Pic ℚ) ∧
    Subsingleton (CommRing.Pic ℤ_[3]) ∧
    Subsingleton (SpecialK1 ℤ) ∧
    Subsingleton (SpecialK1 ℚ) ∧
    Subsingleton (SpecialK1 ℤ_[3]) ∧
    Subsingleton (ReducedProjectiveK0 ℤ_[3]) ∧
    AlgebraicK1.detEquivOfEuclideanDomain ℤ (AlgebraicK1.ofUnits ℤ (-1)) = -1 ∧
    AlgebraicK1.detEquivOfEuclideanDomain ℚ
      (AlgebraicK1.ofUnits ℚ (Units.mk0 (2 : ℚ) two_ne_zero)) = Units.mk0 (2 : ℚ) two_ne_zero ∧
    projectiveFinrankEquivOfLocalRing ℤ_[3] (ExactK0.of.{0, 0, 1} (freeUnitObj ℤ_[3])) = 1 ∧
    AlgebraicK1.detEquivOfLocalRing ℤ_[3] (AlgebraicK1.ofUnits ℤ_[3] (-1)) = -1 := by
  refine ⟨CommRing.Pic.subsingleton_of_isPrincipalIdealRing ℤ,
    CommRing.Pic.subsingleton_of_isPrincipalIdealRing ℚ,
    CommRing.Pic.subsingleton_of_isLocalRing ℤ_[3],
    inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
  · simp [PaperLib.Algebra.KTheory.AlgebraicK1.det_ofUnits]
  · simp [PaperLib.Algebra.KTheory.AlgebraicK1.det_ofUnits]
  · rw [projectiveFinrankEquivOfLocalRing_of, freeUnitObj_obj, ModuleCat.finrank_of_self,
      Nat.cast_one]
  · simp [PaperLib.Algebra.KTheory.AlgebraicK1.det_ofUnits]

end TauCeti
