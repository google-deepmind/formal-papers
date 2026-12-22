/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RepresentationTheory.Symmetric.TwoRowSpecht.Basic
public import PaperLib.RepresentationTheory.Symmetric.TwoRowSpecht.StandardBasis
public import PaperLib.RepresentationTheory.Symmetric.TwoRowSpecht.SpechtSeries
public import PaperLib.RepresentationTheory.Symmetric.TwoRowSpecht.SimpleHead
public import PaperLib.RepresentationTheory.Symmetric.TwoRowSpecht.JamesSubmodule
public import PaperLib.RepresentationTheory.Symmetric.TwoRowSpecht.OrthogonalTwo
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Nat.ModEq
public import TauCeti.RingTheory.CompositionSeries.Multiplicity

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.RingTheory.CompositionSeries.Additivity

/-!
# Composition Factors of Two-Row Specht Modules for `i ≤ 2`

This module explicitly determines the radical `R^{(m - 2, 2)}` of the two-row Specht module
`S^{(m - 2, 2)}` over an arbitrary field `F` (both `char F ≠ 2` and `char F = 2`), building on the
orthogonal-complement and inclusion-composition results of `OrthogonalTwo`, and proves James's
Theorem 24.15 on the Jordan–Hölder composition multiplicities of two-row Specht modules
`S^{(m - i, i)}` for `i ≤ 2` in all characteristics under standard Lean axioms.

## References

* Joshua E. Ducey, Colby J. Sherwood, *A representation-theoretic computation of the rank of
  $1$-intersection incidence matrices: $2$-subsets vs. $n$-subsets*, arXiv:2205.04660 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Nat

namespace SymmetricGroup

open TauCeti
open scoped SymmetricGroup

/-! ## Section 1: Identification of the Radical `R^{(m - 2, 2)}` in All Characteristics -/

section RadicalTwoClassification

private lemma mem_twoRowSpechtRadical_iff_mem_orthogonal (F : Type*) [Field F] {m i : ℕ}
    (hi : 2 * i < m) (v : (twoRowSpechtSubrep F hi.le).toSubmodule) :
    v ∈ twoRowSpechtRadical F hi ↔
      v.val ∈ TauCeti.orthogonalSubrepresentation (twoRowSpechtSubrep F hi.le) := by
  rw [← Subrepresentation.mem_toSubmodule, twoRowSpechtRadical_toSubmodule,
    Submodule.mem_comap]
  rfl

private lemma isNoetherian_asModule_of_finiteDimensional
    {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ρ : Representation F G V) : IsNoetherian (MonoidAlgebra F G) ρ.asModule := by
  have : Module.Finite F ρ.asModule := Module.Finite.equiv ρ.asModuleEquiv.symm
  exact isNoetherian_of_tower F (isNoetherian_of_isNoetherianRing_of_finite F ρ.asModule)

private lemma isArtinian_asModule_of_finiteDimensional
    {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ρ : Representation F G V) : IsArtinian (MonoidAlgebra F G) ρ.asModule := by
  have : Module.Finite F ρ.asModule := Module.Finite.equiv ρ.asModuleEquiv.symm
  exact isArtinian_of_tower F (inferInstance : IsArtinian F ρ.asModule)

private lemma intertwining_asAlgebraHom {R G V W : Type*} [CommRing R] [Group G]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    {ρ : Representation R G V} {σ : Representation R G W}
    (f : Representation.IntertwiningMap ρ σ) (a : MonoidAlgebra R G) (v : V) :
    f (ρ.asAlgebraHom a v) = σ.asAlgebraHom a (f v) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single g r =>
    have hs : MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : R) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one r]
    rw [hs, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
    congr 1; rw [Representation.asAlgebraHom_single_one, Representation.asAlgebraHom_single_one]
    exact LinearMap.congr_fun (f.isIntertwining' g) v

private lemma quotient_asAlgebraHom_mk {F G V : Type*} [Field F] [Group G]
    [AddCommGroup V] [Module F V] {ρ : Representation F G V} (S : Subrepresentation ρ)
    (a : MonoidAlgebra F G) (u : V) :
    S.quotient.asAlgebraHom a (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk (ρ.asAlgebraHom a u) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single g r =>
    have hs : MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : F) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one r]
    rw [hs, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      Representation.asAlgebraHom_single_one, Representation.asAlgebraHom_single_one]
    change r • S.quotient g ⟦u⟧ = ⟦r • ρ g u⟧
    rw [Subrepresentation.quotient_apply_mk S g u]
    rfl

private noncomputable def repEquivAsModuleEquiv {F G V W : Type*} [Field F] [Group G]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {ρ : Representation F G V} {σ : Representation F G W}
    (e : Representation.Equiv ρ σ) : ρ.asModule ≃ₗ[MonoidAlgebra F G] σ.asModule :=
  { toFun := fun x ↦ σ.asModuleEquiv.symm (e (ρ.asModuleEquiv x))
    invFun := fun y ↦ ρ.asModuleEquiv.symm (e.symm (σ.asModuleEquiv y))
    left_inv := fun x ↦ by
      change ρ.asModuleEquiv.symm (e.symm (σ.asModuleEquiv (σ.asModuleEquiv.symm _))) = x
      rw [LinearEquiv.apply_symm_apply, show e.symm (e (ρ.asModuleEquiv x)) = ρ.asModuleEquiv x
        from e.toLinearEquiv.symm_apply_apply _, LinearEquiv.symm_apply_apply]
    right_inv := fun y ↦ by
      change σ.asModuleEquiv.symm (e (ρ.asModuleEquiv (ρ.asModuleEquiv.symm _))) = y
      rw [LinearEquiv.apply_symm_apply, show e (e.symm (σ.asModuleEquiv y)) = σ.asModuleEquiv y
        from e.toLinearEquiv.apply_symm_apply _, LinearEquiv.symm_apply_apply]
    map_add' := fun x y ↦ by rw [map_add, map_add, map_add]
    map_smul' := fun a x ↦ by
      simp only [RingHom.id_apply]; apply σ.asModuleEquiv.injective
      rw [LinearEquiv.apply_symm_apply, Representation.asModuleEquiv_map_smul,
        Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply]
      exact intertwining_asAlgebraHom e.toIntertwiningMap a (ρ.asModuleEquiv x) }

private noncomputable def quotientAsModuleEquiv {F G V : Type*} [Field F] [Group G]
    [AddCommGroup V] [Module F V] {ρ : Representation F G V} (S : Subrepresentation ρ) :
    S.quotient.asModule ≃ₗ[MonoidAlgebra F G] (ρ.asModule ⧸ S.asSubmodule) := by
  let qMap : ρ.asModule →ₗ[MonoidAlgebra F G] S.quotient.asModule :=
    { toFun := fun x ↦ S.quotient.asModuleEquiv.symm (Submodule.Quotient.mk (ρ.asModuleEquiv x))
      map_add' := fun x y ↦ by rw [map_add, Submodule.Quotient.mk_add, map_add]
      map_smul' := fun a x ↦ by
        simp only [RingHom.id_apply]; apply S.quotient.asModuleEquiv.injective
        rw [LinearEquiv.apply_symm_apply, Representation.asModuleEquiv_map_smul,
          Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply,
          quotient_asAlgebraHom_mk] }
  have hker : LinearMap.ker qMap = S.asSubmodule := by
    ext x
    change S.quotient.asModuleEquiv.symm (Submodule.Quotient.mk (ρ.asModuleEquiv x)) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
    exact (Subrepresentation.mem_asSubmodule_iff (σ := S) (v := ρ.asModuleEquiv x)).symm
  have hsurj : Function.Surjective qMap := fun y ↦ by
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (S.quotient.asModuleEquiv y)
    refine ⟨ρ.asModuleEquiv.symm v, ?_⟩
    change S.quotient.asModuleEquiv.symm
      (Submodule.Quotient.mk (ρ.asModuleEquiv (ρ.asModuleEquiv.symm v))) = y
    rw [LinearEquiv.apply_symm_apply, hv, LinearEquiv.symm_apply_apply]
  exact ((Submodule.quotEquivOfEq _ _ hker).symm.trans
    (LinearMap.quotKerEquivOfSurjective qMap hsurj)).symm

private noncomputable def quotKerRepEquiv {F G V W : Type*} [Field F] [Group G]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {ρ : Representation F G V} {σ : Representation F G W}
    (f : Representation.IntertwiningMap ρ σ) (K : Subrepresentation ρ)
    (hsurj : Function.Surjective f) (hker : LinearMap.ker f.toLinearMap = K.toSubmodule) :
    Representation.Equiv K.quotient σ :=
  let e : (V ⧸ K.toSubmodule) ≃ₗ[F] W :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans
      (LinearMap.quotKerEquivOfSurjective f.toLinearMap hsurj)
  { toLinearEquiv := e
    isIntertwining' := fun g ↦ LinearMap.ext fun q ↦ by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hq := Subrepresentation.quotient_apply_mk K g v
      change e (K.quotient g ⟦v⟧) = σ g (e ⟦v⟧)
      rw [hq]
      have he_mk : ∀ x : V, e ⟦x⟧ = f x := fun x ↦ rfl
      rw [he_mk, he_mk]
      exact LinearMap.congr_fun (f.isIntertwining' g) v }

private noncomputable def simpleHeadEquivQuotient (F : Type*) [Field F] {m i : ℕ}
    (hi : 2 * i < m) :
    Representation.Equiv (twoRowSimpleHead F hi) (twoRowSpechtRadical F hi).quotient :=
  { toLinearEquiv := LinearEquiv.refl F _
    isIntertwining' := fun σ ↦ LinearMap.ext fun q ↦ by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change twoRowSimpleHead F hi σ (Submodule.Quotient.mk v) =
        (twoRowSpechtRadical F hi).quotient σ (Submodule.Quotient.mk v)
      rw [twoRowSimpleHead_apply_mk]
      exact (Subrepresentation.quotient_apply_mk (twoRowSpechtRadical F hi) σ v).symm }

private noncomputable def upInclusionRadicalEquivOfTwoNeZero (F : Type*) [Field F]
    (h2 : (2 : F) ≠ 0) {m : ℕ} (hm : 4 < m) :
    let hm1 : 2 * 1 ≤ m := by omega
    let hm2 : 2 * 2 ≤ m := by omega
    let K : Subrepresentation (permutationModule (R := F) (Nat.Partition.twoRow m 1 hm1)).ρ :=
      ((twoRowInclusionHom F hm2 hm1).comp (twoRowUpInclusionHom F hm1 hm2)).ker
    Representation.Equiv K.toRepresentation
      (twoRowSpechtRadical F (by omega : 2 * 2 < m)).toRepresentation := by
  intro hm1 hm2 K
  have hmem_sp : ∀ g : K.toSubmodule,
      twoRowUpInclusionHom F hm1 hm2 g.val ∈ twoRowSpechtSubrep F hm2 := fun g ↦ by
    rw [twoRowSpechtSubrep_two_eq_ker_inclusion_of_two_ne_zero F h2 hm2]; exact g.property
  have hmem_rad : ∀ g : K.toSubmodule,
      (⟨twoRowUpInclusionHom F hm1 hm2 g.val, hmem_sp g⟩ : (twoRowSpechtSubrep F hm2).toSubmodule) ∈
        twoRowSpechtRadical F (by omega : 2 * 2 < m) := fun g ↦
    (mem_twoRowSpechtRadical_iff_mem_orthogonal F (by omega : 2 * 2 < m) _).mpr
      (twoRowUpInclusionHom_mem_orthogonal_specht F (by omega : 1 < 2) hm2 g.val)
  let f : K.toSubmodule →ₗ[F] (twoRowSpechtRadical F (by omega : 2 * 2 < m)).toSubmodule :=
    { toFun := fun g ↦ ⟨⟨twoRowUpInclusionHom F hm1 hm2 g.val, hmem_sp g⟩, hmem_rad g⟩
      map_add' := fun x y ↦ Subtype.ext <| Subtype.ext <|
        map_add (twoRowUpInclusionHom F hm1 hm2) x.val y.val
      map_smul' := fun c x ↦ Subtype.ext <| Subtype.ext <|
        map_smul (twoRowUpInclusionHom F hm1 hm2) c x.val }
  have hbij : Function.Bijective f := by
    refine ⟨fun x y hxy ↦ Subtype.ext ?_, fun v ↦ ?_⟩
    · exact twoRowUpInclusionHom_one_two_injective_of_two_ne_zero F h2 hm2
        (congrArg (fun z ↦ z.val.val) hxy)
    · have hv_orth : v.val.val ∈ TauCeti.orthogonalSubrepresentation (twoRowSpechtSubrep F hm2) :=
        (mem_twoRowSpechtRadical_iff_mem_orthogonal F (by omega : 2 * 2 < m) v.val).mp v.property
      rw [orthogonal_twoRowSpechtSubrep_two_eq_range_of_two_ne_zero F h2 hm2] at hv_orth
      obtain ⟨g, hg⟩ := hv_orth
      have hg' : twoRowUpInclusionHom F hm1 hm2 g = v.val.val := hg
      have hgK : g ∈ K := by
        change twoRowInclusionHom F hm2 hm1 (twoRowUpInclusionHom F hm1 hm2 g) = 0
        rw [hg']
        have hv_sp : v.val.val ∈ (twoRowInclusionHom F hm2 hm1).ker := by
          rw [← twoRowSpechtSubrep_two_eq_ker_inclusion_of_two_ne_zero F h2 hm2]; exact
              v.val.property
        exact hv_sp
      exact ⟨⟨g, hgK⟩, Subtype.ext (Subtype.ext hg')⟩
  exact
    { toLinearEquiv := LinearEquiv.ofBijective f hbij
      isIntertwining' := fun σ ↦ LinearMap.ext fun g ↦ Subtype.ext <| Subtype.ext <|
        LinearMap.congr_fun ((twoRowUpInclusionHom F hm1 hm2).isIntertwining' σ) g.val }

private lemma charNeTwo_rad_equation_aux (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (hm : 4 < m)
    (g : (permutationModule (R := F) (Nat.Partition.twoRow m 1 (by omega))).V)
    (hker : twoRowInclusionHom F (by omega : 2 * 2 ≤ m) (by omega : 2 * 1 ≤ m)
      (twoRowUpInclusionHom F (by omega : 2 * 1 ≤ m) (by omega : 2 * 2 ≤ m) g) = 0) :
    ((m - 1 : ℕ) : F) *
      tabloidForm (R := F) (Nat.Partition.twoRow m 1 (by omega)) g
        (allOnesPermVec F (by omega : 2 * 1 ≤ m)) = 0 := by
  let hm1 : 2 * 1 ≤ m := by omega
  rw [twoRowInclusionHom_two_one_comp_upInclusion F (by omega) g] at hker
  have hform := congrArg (fun v ↦ tabloidForm (R := F) (Nat.Partition.twoRow m 1 hm1) v
    (allOnesPermVec F hm1)) hker
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    map_zero, LinearMap.zero_apply, tabloidForm_allOnes_allOnes_one F hm1] at hform
  have h2m : ((m - 2 : ℕ) : F) + (m : F) = (2 : F) * ((m - 1 : ℕ) : F) := by
    have hn : (m - 2) + m = 2 * (m - 1) := by omega
    rw [← Nat.cast_add, hn, Nat.cast_mul, Nat.cast_ofNat]
  have hprod : (2 : F) * (((m - 1 : ℕ) : F) *
      tabloidForm (R := F) (Nat.Partition.twoRow m 1 hm1) g (allOnesPermVec F hm1)) = 0 := by
    calc (2 : F) * (((m - 1 : ℕ) : F) *
            tabloidForm (R := F) (Nat.Partition.twoRow m 1 hm1) g (allOnesPermVec F hm1))
        = (((m - 2 : ℕ) : F) + (m : F)) *
            tabloidForm (R := F) (Nat.Partition.twoRow m 1 hm1) g (allOnesPermVec F hm1) := by
          rw [h2m, mul_assoc]
      _ = ((m - 2 : ℕ) : F) *
            tabloidForm (R := F) (Nat.Partition.twoRow m 1 hm1) g (allOnesPermVec F hm1) +
          tabloidForm (R := F) (Nat.Partition.twoRow m 1 hm1) g
            (allOnesPermVec F hm1) * (m : F) := by
          ring
      _ = 0 := hform
  exact (mul_eq_zero.mp hprod).resolve_left h2

/-- When `(2 : F) ≠ 0`, `4 < m`, `((m - 2 : ℕ) : F) ≠ 0`, and `((m - 1 : ℕ) : F) ≠ 0`, the radical
`R^{(m - 2, 2)}` is trivial (`⊥`). -/
theorem twoRowSpechtRadical_two_eq_bot_of_two_ne_zero (F : Type*) [Field F]
    (h2 : (2 : F) ≠ 0) {m : ℕ} (hm : 4 < m)
    (hm2_ne : ((m - 2 : ℕ) : F) ≠ 0) (hm1_ne : ((m - 1 : ℕ) : F) ≠ 0) :
    twoRowSpechtRadical F (by omega : 2 * 2 < m) = ⊥ := by
  let hm1 : 2 * 1 ≤ m := by omega
  let hm2 : 2 * 2 ≤ m := by omega
  let e := upInclusionRadicalEquivOfTwoNeZero F h2 hm
  apply Subrepresentation.toSubmodule_injective
  rw [Subrepresentation.toSubmodule_bot, Submodule.eq_bot_iff]
  intro v hv
  obtain ⟨g, hg⟩ := e.toLinearEquiv.surjective ⟨v, hv⟩
  have hs0 : tabloidForm (R := F) (Nat.Partition.twoRow m 1 hm1) g.val (allOnesPermVec F hm1) = 0 :=
    (mul_eq_zero.mp (charNeTwo_rad_equation_aux F h2 hm g.val g.property)).resolve_left hm1_ne
  have hg_eq : ((m - 2 : ℕ) : F) • g.val = 0 := by
    have h := g.property
    change twoRowInclusionHom F hm2 hm1 (twoRowUpInclusionHom F hm1 hm2 g.val) = 0 at h
    rw [twoRowInclusionHom_two_one_comp_upInclusion F
        (by omega) g.val, hs0, zero_smul, add_zero] at h
    exact h
  have hg0 : g = 0 := Subtype.ext ((smul_eq_zero.mp hg_eq).resolve_left hm2_ne)
  exact congrArg Subtype.val (show (⟨v, hv⟩ : (twoRowSpechtRadical F _).toSubmodule) = 0 by
    rw [← hg, hg0, map_zero])

/-- When `(2 : F) ≠ 0`, `4 < m`, and `((m - 1 : ℕ) : F) = 0`, the radical `R^{(m - 2, 2)}` is
isomorphic to `D^{(m)}`. -/
theorem twoRowSpechtRadical_two_equiv_simpleHead_zero_of_two_ne_zero (F : Type*) [Field F]
    (h2 : (2 : F) ≠ 0) {m : ℕ} (hm : 4 < m) (hm1_eq : ((m - 1 : ℕ) : F) = 0) :
    Nonempty ((twoRowSpechtRadical F (by omega : 2 * 2 < m)).toRepresentation.asModule ≃ₗ[
      MonoidAlgebra F (Equiv.Perm (Fin m))]
      (twoRowSimpleHead F (by omega : 2 * 0 < m)).asModule) := by
  let hm1 : 2 * 1 ≤ m := by omega
  let hm2 : 2 * 2 ≤ m := by omega
  let K : Subrepresentation (permutationModule (R := F) (Nat.Partition.twoRow m 1 hm1)).ρ :=
    ((twoRowInclusionHom F hm2 hm1).comp (twoRowUpInclusionHom F hm1 hm2)).ker
  have hm2_eq : ((m - 2 : ℕ) : F) = -1 := by
    have hn : (m - 2) + 1 = m - 1 := by omega
    have h : ((m - 2 : ℕ) : F) + 1 = 0 := by rw [← Nat.cast_one, ← Nat.cast_add, hn, hm1_eq]
    exact eq_neg_of_add_eq_zero_left h
  have hm_eq : (m : F) = 1 := by
    have hn : (m - 1) + 1 = m := by omega
    rw [← hn, Nat.cast_add, Nat.cast_one, hm1_eq, zero_add]
  have hK : K = allOnesSubrep F hm1 := by
    apply le_antisymm
    · intro g hg
      change twoRowInclusionHom F hm2 hm1 (twoRowUpInclusionHom F hm1 hm2 g) = 0 at hg
      rw [twoRowInclusionHom_two_one_comp_upInclusion F (by omega) g, hm2_eq, neg_one_smul] at hg
      rw [eq_of_neg_add_eq_zero hg]
      exact Submodule.smul_mem _ _ (allOnesPermVec_mem_allOnesSubrep F hm1)
    · rw [← Subrepresentation.toSubmodule_le_toSubmodule, allOnesSubrep_toSubmodule,
        Submodule.span_singleton_le_iff_mem]
      change twoRowInclusionHom F hm2 hm1
        (twoRowUpInclusionHom F hm1 hm2 (allOnesPermVec F hm1)) = 0
      rw [twoRowInclusionHom_two_one_comp_upInclusion F (by omega),
        tabloidForm_allOnes_allOnes_one F hm1, hm2_eq, hm_eq, neg_one_smul, one_smul,
        neg_add_cancel]
  let eK : Representation.Equiv K.toRepresentation (allOnesSubrep F hm1).toRepresentation :=
    { toLinearEquiv := LinearEquiv.ofEq _ _ (congrArg Subrepresentation.toSubmodule hK)
      isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦ rfl }
  exact ⟨repEquivAsModuleEquiv
    (((upInclusionRadicalEquivOfTwoNeZero F h2 hm).symm.trans eK).trans
      (twoRowSimpleHeadZeroEquivAllOnesSubrep F (by omega) hm1).symm)⟩

/-- When `(2 : F) ≠ 0`, `4 < m`, and `((m - 2 : ℕ) : F) = 0`, the radical `R^{(m - 2, 2)}` is
isomorphic to `D^{(m - 1, 1)}`. -/
theorem twoRowSpechtRadical_two_equiv_simpleHead_one_of_two_ne_zero (F : Type*) [Field F]
    (h2 : (2 : F) ≠ 0) {m : ℕ} (hm : 4 < m) (hm2_eq : ((m - 2 : ℕ) : F) = 0) :
    Nonempty ((twoRowSpechtRadical F (by omega : 2 * 2 < m)).toRepresentation.asModule ≃ₗ[
      MonoidAlgebra F (Equiv.Perm (Fin m))]
      (twoRowSimpleHead F (by omega : 2 * 1 < m)).asModule) := by
  let hm1 : 2 * 1 ≤ m := by omega
  let hm2 : 2 * 2 ≤ m := by omega
  let K : Subrepresentation (permutationModule (R := F) (Nat.Partition.twoRow m 1 hm1)).ρ :=
    ((twoRowInclusionHom F hm2 hm1).comp (twoRowUpInclusionHom F hm1 hm2)).ker
  have hK : K = twoRowSpechtSubrep F hm1 := by
    apply Subrepresentation.toSubmodule_injective; ext g
    change twoRowInclusionHom F hm2 hm1 (twoRowUpInclusionHom F hm1 hm2 g) = 0 ↔
      g ∈ twoRowSpechtSubrep F hm1
    rw [twoRowInclusionHom_two_one_comp_upInclusion F (by omega) g, hm2_eq, zero_smul, zero_add,
      smul_eq_zero, mem_twoRowSpechtSubrep_one_iff_tabloidForm_eq_zero F hm1]
    simp [allOnesPermVec_ne_zero F hm1]
  have hm_ne : (m : F) ≠ 0 := by
    have hn : (m - 2) + 2 = m := by omega
    rw [← hn, Nat.cast_add, Nat.cast_ofNat, hm2_eq, zero_add]; exact h2
  have hrad1_bot : (twoRowSpechtRadical F (by omega : 2 * 1 < m)).toSubmodule = ⊥ := by
    rw [twoRowSpechtRadical_one_eq_bot F (by omega) hm_ne, Subrepresentation.toSubmodule_bot]
  let eK : Representation.Equiv K.toRepresentation (twoRowSpechtSubrep F hm1).toRepresentation :=
    { toLinearEquiv := LinearEquiv.ofEq _ _ (congrArg Subrepresentation.toSubmodule hK)
      isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦ rfl }
  let eHead : Representation.Equiv (twoRowSpechtSubrep F hm1).toRepresentation
      (twoRowSimpleHead F (by omega : 2 * 1 < m)) :=
    { toLinearEquiv := (Submodule.quotEquivOfEqBot _ hrad1_bot).symm
      isIntertwining' := fun σ ↦ LinearMap.ext fun v ↦ by
        change Submodule.Quotient.mk ((twoRowSpechtSubrep F hm1).toRepresentation σ v) =
          twoRowSimpleHead F (by omega : 2 * 1 < m) σ (Submodule.Quotient.mk v)
        rw [twoRowSimpleHead_apply_mk] }
  exact ⟨repEquivAsModuleEquiv
    (((upInclusionRadicalEquivOfTwoNeZero F h2 hm).symm.trans eK).trans eHead)⟩

private lemma cast_eq_zero_of_charTwo_even (F : Type*) [Field F] (h2 : (2 : F) = 0) {n : ℕ}
    (hn : n % 2 = 0) : (n : F) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hn
  rw [Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul]

private lemma cast_eq_one_of_charTwo_odd (F : Type*) [Field F] (h2 : (2 : F) = 0) {n : ℕ}
    (hn : n % 2 = 1) : (n : F) = 1 := by
  have heq : 2 * (n / 2) + 1 = n := by omega
  rw [← heq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h2, zero_mul, zero_add]

private lemma choose_two_mod_two (m : ℕ) :
    Nat.choose m 2 % 2 = if m % 4 = 2 ∨ m % 4 = 3 then 1 else 0 := by
  rw [Nat.choose_two_right]
  set q := m / 4
  have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · rcases eq_or_ne q 0 with hq | hq
    · have : m = 0 := by omega
      subst this; decide
    · have hm : m = 4 * q := by omega
      have hmul : m * (m - 1) = 2 * (2 * q * (4 * q - 1)) := by rw [hm]; ring
      rw [hmul, Nat.mul_div_right _ (by decide : 0 < 2), h]; simp [Nat.mul_assoc]
  · have hm : m = 4 * q + 1 := by omega
    have hmul : m * (m - 1) = 2 * (2 * q * (4 * q + 1)) := by
      rw [hm]; simp only [Nat.add_sub_cancel]; ring
    rw [hmul, Nat.mul_div_right _ (by decide : 0 < 2), h]; simp [Nat.mul_assoc]
  · have hm : m = 4 * q + 2 := by omega
    have hsub : m - 1 = 4 * q + 1 := by omega
    have hmul : m * (m - 1) = 2 * ((2 * q + 1) * (4 * q + 1)) := by rw [hsub, hm]; ring
    rw [hmul, Nat.mul_div_right _ (by decide : 0 < 2), ite_eq_left (Or.inl h), Nat.mul_mod]
    have h1 : (2 * q + 1) % 2 = 1 := by omega
    have h2 : (4 * q + 1) % 2 = 1 := by omega
    rw [h1, h2]
  · have hm : m = 4 * q + 3 := by omega
    have hsub : m - 1 = 4 * q + 2 := by omega
    have hmul : m * (m - 1) = 2 * ((4 * q + 3) * (2 * q + 1)) := by rw [hsub, hm]; ring
    rw [hmul, Nat.mul_div_right _ (by decide : 0 < 2), ite_eq_left (Or.inr h), Nat.mul_mod]
    have h1 : (4 * q + 3) % 2 = 1 := by omega
    have h2 : (2 * q + 1) % 2 = 1 := by omega
    rw [h1, h2]

private lemma charTwo_rad_decomp (F : Type*) [Field F] (h2 : (2 : F) = 0) {m : ℕ} (hm : 4 < m)
    (v : (twoRowSpechtRadical F (by omega : 2 * 2 < m)).toSubmodule) :
    let hm1 : 2 * 1 ≤ m := by omega
    let hm2 : 2 * 2 ≤ m := by omega
    ∃ (g : (permutationModule (R := F) (Nat.Partition.twoRow m 1 hm1)).V) (c : F),
      v.val.val = twoRowUpInclusionHom F hm1 hm2 g + c • allOnesPermVec F hm2 ∧
      ((m - 2 : ℕ) : F) • g +
          (tabloidForm (R := F) (Nat.Partition.twoRow m 1 hm1) g
            (allOnesPermVec F hm1) + c * ((m - 1 : ℕ) : F)) •
            allOnesPermVec F hm1 = 0 ∧
      ((m - 1 : ℕ) : F) * tabloidForm (R := F) (Nat.Partition.twoRow m 1 hm1) g
            (allOnesPermVec F hm1) +
          c * (Nat.choose m 2 : F) = 0 := by
  intro hm1 hm2
  let hm0 : 2 * 0 ≤ m := by omega
  have hv_orth : v.val.val ∈ TauCeti.orthogonalSubrepresentation (twoRowSpechtSubrep F hm2) :=
    (mem_twoRowSpechtRadical_iff_mem_orthogonal F (by omega : 2 * 2 < m) v.val).mp v.property
  rw [orthogonal_twoRowSpechtSubrep_two_eq_sup_of_charTwo F h2 hm2,
    ← Subrepresentation.mem_toSubmodule, Subrepresentation.toSubmodule_sup] at hv_orth
  obtain ⟨y, hy, z, hz, hv_eq⟩ := Submodule.mem_sup.mp hv_orth
  obtain ⟨g, rfl⟩ := hy
  rw [allOnesSubrep_toSubmodule, Submodule.mem_span_singleton] at hz
  obtain ⟨c, rfl⟩ := hz
  have hv_eq' : twoRowUpInclusionHom F hm1 hm2 g + c • allOnesPermVec F hm2 = v.val.val := hv_eq
  have hker := twoRowSpechtSubrep_two_eq_ker_inf_ker_of_charTwo F h2 hm2
  have hv_mem : v.val.val ∈ (twoRowInclusionHom F hm2 hm1).ker ⊓
      (twoRowInclusionHom F hm2 hm0).ker := hker ▸ v.val.property
  have h1 : twoRowInclusionHom F hm2 hm1 v.val.val = 0 := hv_mem.1
  have h0 : twoRowInclusionHom F hm2 hm0 v.val.val = 0 := hv_mem.2
  rw [← hv_eq', map_add, map_smul, twoRowInclusionHom_two_one_comp_upInclusion F (by omega) g,
    twoRowInclusionHom_allOnesPermVec F hm2 (by omega : 1 ≤ 2),
    show Nat.choose (m - 1) (2 - 1) = m - 1 from Nat.choose_one_right (m - 1),
    smul_smul, add_assoc, ← add_smul] at h1
  rw [← hv_eq', map_add, map_smul, twoRowInclusionHom_two_zero_comp_upInclusion F (by omega) g,
    twoRowInclusionHom_one_zero_eq_tabloidForm_smul F hm1 g,
    twoRowInclusionHom_allOnesPermVec F hm2 (by omega : 0 ≤ 2),
    Nat.sub_zero, Nat.sub_zero, smul_smul, smul_smul, ← add_smul, smul_eq_zero] at h0
  exact ⟨g, c, hv_eq'.symm, h1, h0.resolve_right (allOnesPermVec_ne_zero F hm0)⟩

/-- When `(2 : F) = 0`, `4 < m`, and `m % 4 = 0`, the radical `R^{(m - 2, 2)}` is isomorphic to
`D^{(m - 1, 1)}`. -/
theorem twoRowSpechtRadical_two_equiv_simpleHead_one_of_charTwo_mod4_eq_zero
    (F : Type*) [Field F] (h2 : (2 : F) = 0) {m : ℕ} (hm : 4 < m) (hmod : m % 4 = 0) :
    Nonempty ((twoRowSpechtRadical F (by omega : 2 * 2 < m)).toRepresentation.asModule ≃ₗ[
      MonoidAlgebra F (Equiv.Perm (Fin m))]
      (twoRowSimpleHead F (by omega : 2 * 1 < m)).asModule) := by
  let hm0 : 2 * 0 ≤ m := by omega
  let hm1 : 2 * 1 ≤ m := by omega
  let hm2 : 2 * 2 ≤ m := by omega
  have hm_cast : (m : F) = 0 := cast_eq_zero_of_charTwo_even F h2 (by omega)
  have hm1_cast : ((m - 1 : ℕ) : F) = 1 := cast_eq_one_of_charTwo_odd F h2 (by omega)
  have hm2_cast : ((m - 2 : ℕ) : F) = 0 := cast_eq_zero_of_charTwo_even F h2 (by omega)
  have hch_cast : (Nat.choose m 2 : F) = 0 :=
    cast_eq_zero_of_charTwo_even F h2 (by rw [choose_two_mod_two]; simp [hmod])
  have hmem_sp : ∀ g : (twoRowSpechtSubrep F hm1).toSubmodule,
      twoRowUpInclusionHom F hm1 hm2 g.val ∈ twoRowSpechtSubrep F hm2 := fun g ↦ by
    have hs0 := (mem_twoRowSpechtSubrep_one_iff_tabloidForm_eq_zero F hm1 g.val).mp g.property
    rw [twoRowSpechtSubrep_two_eq_ker_inf_ker_of_charTwo F h2 hm2]
    refine ⟨?_, ?_⟩
    · change twoRowInclusionHom F hm2 hm1 (twoRowUpInclusionHom F hm1 hm2 g.val) = 0
      rw [twoRowInclusionHom_two_one_comp_upInclusion F (by omega) g.val, hm2_cast, hs0,
        zero_smul, zero_smul, add_zero]
    · change twoRowInclusionHom F hm2 hm0 (twoRowUpInclusionHom F hm1 hm2 g.val) = 0
      rw [twoRowInclusionHom_two_zero_comp_upInclusion F (by omega) g.val,
        twoRowInclusionHom_one_zero_eq_tabloidForm_smul F hm1 g.val, hs0, zero_smul, smul_zero]
  let f : Representation.IntertwiningMap (twoRowSpechtSubrep F hm1).toRepresentation
      (twoRowSpechtRadical F (by omega : 2 * 2 < m)).toRepresentation :=
    { toLinearMap :=
        { toFun := fun g ↦ ⟨⟨twoRowUpInclusionHom F hm1 hm2 g.val, hmem_sp g⟩,
            (mem_twoRowSpechtRadical_iff_mem_orthogonal F (by omega : 2 * 2 < m) _).mpr
              (twoRowUpInclusionHom_mem_orthogonal_specht F (by omega : 1 < 2) hm2 g.val)⟩
          map_add' := fun x y ↦ Subtype.ext <| Subtype.ext <|
            map_add (twoRowUpInclusionHom F hm1 hm2) x.val y.val
          map_smul' := fun c x ↦ Subtype.ext <| Subtype.ext <|
            map_smul (twoRowUpInclusionHom F hm1 hm2) c x.val }
      isIntertwining' := fun σ ↦ LinearMap.ext fun g ↦ Subtype.ext <| Subtype.ext <|
        LinearMap.congr_fun ((twoRowUpInclusionHom F hm1 hm2).isIntertwining' σ) g.val }
  have hsurj : Function.Surjective f := fun v ↦ by
    obtain ⟨g, c, hv_eq, h1, h0⟩ := charTwo_rad_decomp F h2 hm v
    rw [hm1_cast, hch_cast, one_mul, mul_zero, add_zero] at h0
    rw [hm2_cast, hm1_cast, h0, zero_smul, zero_add, zero_add, mul_one c, smul_eq_zero] at h1
    have hc : c = 0 := h1.resolve_right (allOnesPermVec_ne_zero F hm1)
    have hg_sp : g ∈ twoRowSpechtSubrep F hm1 :=
      (mem_twoRowSpechtSubrep_one_iff_tabloidForm_eq_zero F hm1 g).mpr h0
    refine ⟨⟨g, hg_sp⟩, Subtype.ext <| Subtype.ext ?_⟩
    change twoRowUpInclusionHom F hm1 hm2 g = v.val.val
    rw [hv_eq, hc, zero_smul, add_zero]
  have hker : LinearMap.ker f.toLinearMap =
      (twoRowSpechtRadical F (by omega : 2 * 1 < m)).toSubmodule := by
    rw [twoRowSpechtRadical_one_eq_allOnes F (by omega) hm_cast]
    ext g
    change (⟨⟨twoRowUpInclusionHom F hm1 hm2 g.val, hmem_sp g⟩, _⟩ :
      (twoRowSpechtRadical F (by omega : 2 * 2 < m)).toSubmodule) = 0 ↔
      g.val ∈ (allOnesSubrep F hm1).toSubmodule
    rw [Subtype.ext_iff, Subtype.ext_iff]
    change twoRowUpInclusionHom F hm1 hm2 g.val = 0 ↔ g.val ∈ allOnesSubrep F hm1
    rw [← ker_twoRowUpInclusionHom_one_two_eq_allOnes_of_charTwo F h2 hm2]; rfl
  let e := (simpleHeadEquivQuotient F (by omega : 2 * 1 < m)).trans
    (quotKerRepEquiv f (twoRowSpechtRadical F (by omega : 2 * 1 < m)) hsurj hker)
  exact ⟨(repEquivAsModuleEquiv e).symm⟩

/-- When `(2 : F) = 0`, `4 < m`, and `m % 4 = 1`, the radical `R^{(m - 2, 2)}` is isomorphic to
`D^{(m)}`. -/
theorem twoRowSpechtRadical_two_equiv_allOnes_of_charTwo_mod4_eq_one
    (F : Type*) [Field F] (h2 : (2 : F) = 0) {m : ℕ} (hm : 4 < m) (hmod : m % 4 = 1) :
    Nonempty ((twoRowSpechtRadical F (by omega : 2 * 2 < m)).toRepresentation.asModule ≃ₗ[
      MonoidAlgebra F (Equiv.Perm (Fin m))]
      (twoRowSimpleHead F (by omega : 2 * 0 < m)).asModule) := by
  let hm0 : 2 * 0 ≤ m := by omega
  let hm1 : 2 * 1 ≤ m := by omega
  let hm2 : 2 * 2 ≤ m := by omega
  have hm1_cast : ((m - 1 : ℕ) : F) = 0 := cast_eq_zero_of_charTwo_even F h2 (by omega)
  have hm2_cast : ((m - 2 : ℕ) : F) = 1 := cast_eq_one_of_charTwo_odd F h2 (by omega)
  have hch_cast : (Nat.choose m 2 : F) = 0 :=
    cast_eq_zero_of_charTwo_even F h2 (by rw [choose_two_mod_two]; simp [hmod])
  have hones_sp : allOnesPermVec F hm2 ∈ twoRowSpechtSubrep F hm2 := by
    rw [twoRowSpechtSubrep_two_eq_ker_inf_ker_of_charTwo F h2 hm2]
    refine ⟨?_, ?_⟩
    · change twoRowInclusionHom F hm2 hm1 (allOnesPermVec F hm2) = 0
      rw [twoRowInclusionHom_allOnesPermVec F hm2 (by omega : 1 ≤ 2),
        show Nat.choose (m - 1) (2 - 1) = m - 1 from Nat.choose_one_right (m - 1),
        hm1_cast, zero_smul]
    · change twoRowInclusionHom F hm2 hm0 (allOnesPermVec F hm2) = 0
      rw [twoRowInclusionHom_allOnesPermVec F hm2 (by omega : 0 ≤ 2),
        Nat.sub_zero, Nat.sub_zero, hch_cast, zero_smul]
  have hsub : (allOnesSubrep F hm2).toSubmodule ≤ (twoRowSpechtSubrep F hm2).toSubmodule := by
    rw [allOnesSubrep_toSubmodule, Submodule.span_singleton_le_iff_mem]; exact hones_sp
  have hrad_eq : ∀ v : (twoRowSpechtSubrep F hm2).toSubmodule,
      v ∈ twoRowSpechtRadical F (by omega : 2 * 2 < m) ↔ v.val ∈ allOnesSubrep F hm2 := fun v ↦ by
    constructor
    · intro hv
      obtain ⟨g, c, hv_eq, h1, _⟩ := charTwo_rad_decomp F h2 hm ⟨v, hv⟩
      rw [hm2_cast, hm1_cast, one_smul, mul_zero, add_zero] at h1
      have hg_all : g ∈ allOnesSubrep F hm1 := by
        have hadd := congrArg (· + tabloidForm (R := F) (Nat.Partition.twoRow m 1 hm1) g
          (allOnesPermVec F hm1) • allOnesPermVec F hm1) h1
        dsimp only at hadd
        rw [add_assoc, ← two_smul F, show (2 : F) = 0 from h2, zero_smul, add_zero, zero_add]
          at hadd
        rw [hadd]; exact Submodule.smul_mem _ _ (allOnesPermVec_mem_allOnesSubrep F hm1)
      have hup0 : twoRowUpInclusionHom F hm1 hm2 g = 0 := by
        rw [← ker_twoRowUpInclusionHom_one_two_eq_allOnes_of_charTwo F h2 hm2] at hg_all
        exact hg_all
      rw [hv_eq, hup0, zero_add]
      exact Submodule.smul_mem _ c (allOnesPermVec_mem_allOnesSubrep F hm2)
    · intro hv
      rw [← Subrepresentation.mem_toSubmodule, allOnesSubrep_toSubmodule,
        Submodule.mem_span_singleton] at hv
      obtain ⟨c, hc⟩ := hv
      rw [mem_twoRowSpechtRadical_iff_mem_orthogonal, ← hc]
      exact Submodule.smul_mem _ c (allOnesPermVec_mem_orthogonal_specht_two F (by omega))
  let eRad : Representation.Equiv
      (twoRowSpechtRadical F (by omega : 2 * 2 < m)).toRepresentation
      (allOnesSubrep F hm2).toRepresentation :=
    { toLinearEquiv :=
        { toFun := fun v ↦ ⟨v.val.val, (hrad_eq v.val).mp v.property⟩
          invFun := fun w ↦ ⟨⟨w.val, hsub w.property⟩,
              (hrad_eq ⟨w.val, hsub w.property⟩).mpr w.property⟩
          left_inv := fun _ ↦ by ext; rfl
          right_inv := fun _ ↦ by ext; rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦ rfl }
  exact ⟨repEquivAsModuleEquiv
    (eRad.trans (twoRowSimpleHeadZeroEquivAllOnesSubrep F (by omega) hm2).symm)⟩

/-- When `(2 : F) = 0`, `4 < m`, and `m % 4 = 2`, the radical `R^{(m - 2, 2)}` is isomorphic to
the quotient `M^{(m - 1, 1)} / ⟨𝟏_1⟩`. -/
theorem twoRowSpechtRadical_two_equiv_quot_allOnes_of_charTwo_mod4_eq_two
    (F : Type*) [Field F] (h2 : (2 : F) = 0) {m : ℕ} (hm : 4 < m) (hmod : m % 4 = 2) :
    Nonempty ((twoRowSpechtRadical F (by omega : 2 * 2 < m)).toRepresentation.asModule ≃ₗ[
      MonoidAlgebra F (Equiv.Perm (Fin m))]
      (allOnesSubrep F (by omega : 2 * 1 ≤ m)).quotient.asModule) := by
  let hm0 : 2 * 0 ≤ m := by omega
  let hm1 : 2 * 1 ≤ m := by omega
  let hm2 : 2 * 2 ≤ m := by omega
  have hm_cast : (m : F) = 0 := cast_eq_zero_of_charTwo_even F h2 (by omega)
  have hm1_cast : ((m - 1 : ℕ) : F) = 1 := cast_eq_one_of_charTwo_odd F h2 (by omega)
  have hm2_cast : ((m - 2 : ℕ) : F) = 0 := cast_eq_zero_of_charTwo_even F h2 (by omega)
  have hch_cast : (Nat.choose m 2 : F) = 1 :=
    cast_eq_one_of_charTwo_odd F h2 (by rw [choose_two_mod_two]; simp [hmod])
  let s : (permutationModule (R := F) (Nat.Partition.twoRow m 1 hm1)).V →ₗ[F] F :=
    { toFun := fun g ↦ tabloidForm (R := F) (Nat.Partition.twoRow m 1 hm1) g (allOnesPermVec F hm1)
      map_add' := fun x y ↦ by simp
      map_smul' := fun c x ↦ by simp }
  have hs_inv : ∀ (σ : Equiv.Perm (Fin m)) g,
      s ((permutationModule (R := F) (Nat.Partition.twoRow m 1 hm1)).ρ σ g) = s g := fun σ g ↦ by
    change tabloidForm (R := F) (Nat.Partition.twoRow m 1 hm1)
      ((permutationModule (R := F) (Nat.Partition.twoRow m 1 hm1)).ρ σ g) (allOnesPermVec F hm1) =
      tabloidForm (R := F) (Nat.Partition.twoRow m 1 hm1) g (allOnesPermVec F hm1)
    have hfix := perm_smul_allOnesPermVec F hm1 σ
    calc tabloidForm (R := F) (Nat.Partition.twoRow m 1 hm1)
            ((permutationModule (R := F) (Nat.Partition.twoRow m 1 hm1)).ρ σ g)
            (allOnesPermVec F hm1)
        = tabloidForm (R := F) (Nat.Partition.twoRow m 1 hm1)
            ((permutationModule (R := F) (Nat.Partition.twoRow m 1 hm1)).ρ σ g)
            ((permutationModule (R := F) (Nat.Partition.twoRow m 1 hm1)).ρ σ
              (allOnesPermVec F hm1)) := by rw [hfix]
      _ = tabloidForm (R := F) (Nat.Partition.twoRow m 1 hm1) g (allOnesPermVec F hm1) :=
          tabloidForm_invariant (Nat.Partition.twoRow m 1 hm1) σ g (allOnesPermVec F hm1)
  let psi : (permutationModule (R := F) (Nat.Partition.twoRow m 1 hm1)).V →ₗ[F]
      (permutationModule (R := F) (Nat.Partition.twoRow m 2 hm2)).V :=
    (twoRowUpInclusionHom F hm1 hm2).toLinearMap + s.smulRight (allOnesPermVec F hm2)
  have hpsi_sp : ∀ g, psi g ∈ twoRowSpechtSubrep F hm2 := fun g ↦ by
    rw [twoRowSpechtSubrep_two_eq_ker_inf_ker_of_charTwo F h2 hm2]
    refine ⟨?_, ?_⟩
    · change twoRowInclusionHom F hm2 hm1
        (twoRowUpInclusionHom F hm1 hm2 g + s g • allOnesPermVec F hm2) = 0
      rw [map_add, map_smul, twoRowInclusionHom_two_one_comp_upInclusion F (by omega) g,
        twoRowInclusionHom_allOnesPermVec F hm2 (by omega : 1 ≤ 2),
        show Nat.choose (m - 1) (2 - 1) = m - 1 from Nat.choose_one_right (m - 1),
        hm2_cast, hm1_cast, zero_smul, zero_add, one_smul]
      change s g • allOnesPermVec F hm1 + s g • allOnesPermVec F hm1 = 0
      rw [← two_smul F, show (2 : F) = 0 from h2, zero_smul]
    · change twoRowInclusionHom F hm2 hm0
        (twoRowUpInclusionHom F hm1 hm2 g + s g • allOnesPermVec F hm2) = 0
      rw [map_add, map_smul, twoRowInclusionHom_two_zero_comp_upInclusion F (by omega) g,
        twoRowInclusionHom_one_zero_eq_tabloidForm_smul F hm1 g,
        twoRowInclusionHom_allOnesPermVec F hm2 (by omega : 0 ≤ 2),
        Nat.sub_zero, Nat.sub_zero, hm1_cast, hch_cast, one_smul, one_smul]
      change s g • allOnesPermVec F hm0 + s g • allOnesPermVec F hm0 = 0
      rw [← two_smul F, show (2 : F) = 0 from h2, zero_smul]
  have hpsi_orth : ∀ g, psi g ∈ TauCeti.orthogonalSubrepresentation (twoRowSpechtSubrep F hm2) :=
    fun g ↦ Submodule.add_mem _
      (twoRowUpInclusionHom_mem_orthogonal_specht F (by omega : 1 < 2) hm2 g)
      (Submodule.smul_mem _ (s g) (allOnesPermVec_mem_orthogonal_specht_two F (by omega)))
  let f : Representation.IntertwiningMap
      (permutationModule (R := F) (Nat.Partition.twoRow m 1 hm1)).ρ
      (twoRowSpechtRadical F (by omega : 2 * 2 < m)).toRepresentation :=
    { toLinearMap :=
        { toFun := fun g ↦ ⟨⟨psi g, hpsi_sp g⟩,
            (mem_twoRowSpechtRadical_iff_mem_orthogonal F (by omega : 2 * 2 < m) _).mpr
              (hpsi_orth g)⟩
          map_add' := fun x y ↦ Subtype.ext <| Subtype.ext <| map_add psi x y
          map_smul' := fun c x ↦ Subtype.ext <| Subtype.ext <| map_smul psi c x }
      isIntertwining' := fun σ ↦ LinearMap.ext fun g ↦ Subtype.ext <| Subtype.ext <| by
        change twoRowUpInclusionHom F hm1 hm2
            ((permutationModule (R := F) (Nat.Partition.twoRow m 1 hm1)).ρ σ g) +
          s ((permutationModule (R := F) (Nat.Partition.twoRow m 1 hm1)).ρ σ g) •
            allOnesPermVec F hm2 =
          (permutationModule (R := F) (Nat.Partition.twoRow m 2 hm2)).ρ σ
            (twoRowUpInclusionHom F hm1 hm2 g + s g • allOnesPermVec F hm2)
        have hinter := LinearMap.congr_fun ((twoRowUpInclusionHom F hm1 hm2).isIntertwining' σ) g
        dsimp only [LinearMap.comp_apply] at hinter
        rw [map_add, map_smul, perm_smul_allOnesPermVec, hs_inv]
        exact congrArg (· + s g • allOnesPermVec F hm2) hinter }
  have hsurj : Function.Surjective f := fun v ↦ by
    obtain ⟨g, c, hv_eq, _, h0⟩ := charTwo_rad_decomp F h2 hm v
    rw [hm1_cast, hch_cast, one_mul, mul_one c] at h0
    have hc : c = s g := by
      have hadd := congrArg (· + s g) h0
      dsimp only at hadd
      change s g + c + s g = 0 + s g at hadd
      rw [add_right_comm, ← two_mul, h2, zero_mul, zero_add, zero_add] at hadd; exact hadd
    refine ⟨g, Subtype.ext <| Subtype.ext ?_⟩
    change twoRowUpInclusionHom F hm1 hm2 g + s g • allOnesPermVec F hm2 = v.val.val
    rw [hv_eq, hc]
  have hker : LinearMap.ker f.toLinearMap = (allOnesSubrep F hm1).toSubmodule := by
    ext g
    change (⟨⟨psi g, hpsi_sp g⟩, _⟩ :
      (twoRowSpechtRadical F (by omega : 2 * 2 < m)).toSubmodule) = 0 ↔
      g ∈ (allOnesSubrep F hm1).toSubmodule
    rw [Subtype.ext_iff, Subtype.ext_iff]
    change twoRowUpInclusionHom F hm1 hm2 g + s g • allOnesPermVec F hm2 = 0 ↔
      g ∈ allOnesSubrep F hm1
    constructor
    · intro h0
      have hsg : s g = 0 := by
        by_contra hne
        apply allOnesPermVec_not_mem_range_twoRowUpInclusionHom_of_charTwo F h2 hm2
        refine ⟨(s g)⁻¹ • (-g), ?_⟩
        change twoRowUpInclusionHom F hm1 hm2 ((s g)⁻¹ • (-g)) = allOnesPermVec F hm2
        rw [map_smul, map_neg, neg_eq_of_add_eq_zero_right h0, smul_smul, inv_mul_cancel₀ hne,
          one_smul]
      rw [hsg, zero_smul, add_zero] at h0
      rw [← ker_twoRowUpInclusionHom_one_two_eq_allOnes_of_charTwo F h2 hm2]; exact h0
    · intro hg
      rw [← Subrepresentation.mem_toSubmodule, allOnesSubrep_toSubmodule,
        Submodule.mem_span_singleton] at hg
      obtain ⟨d, rfl⟩ := hg
      have h1 : twoRowUpInclusionHom F hm1 hm2 (d • allOnesPermVec F hm1) = 0 := by
        rw [map_smul, twoRowUpInclusionHom_one_two_allOnesPermVec_eq_zero_of_charTwo F h2
          (by omega), smul_zero]
      have h2' : s (d • allOnesPermVec F hm1) = 0 := by
        change tabloidForm (R := F) (Nat.Partition.twoRow m 1 hm1) (d • allOnesPermVec F hm1)
          (allOnesPermVec F hm1) = 0
        rw [map_smul, LinearMap.smul_apply, tabloidForm_allOnes_allOnes_one F hm1,
          hm_cast, smul_zero]
      rw [h1, h2', zero_smul, add_zero]
  exact ⟨(repEquivAsModuleEquiv (quotKerRepEquiv f (allOnesSubrep F hm1) hsurj hker)).symm⟩

/-- When `(2 : F) = 0`, `4 < m`, and `m % 4 = 3`, the radical `R^{(m - 2, 2)}` is trivial (`⊥`). -/
theorem twoRowSpechtRadical_two_eq_bot_of_charTwo_mod4_eq_three
    (F : Type*) [Field F] (h2 : (2 : F) = 0) {m : ℕ} (hm : 4 < m) (hmod : m % 4 = 3) :
    twoRowSpechtRadical F (by omega : 2 * 2 < m) = ⊥ := by
  let hm1 : 2 * 1 ≤ m := by omega
  let hm2 : 2 * 2 ≤ m := by omega
  have hm1_cast : ((m - 1 : ℕ) : F) = 0 := cast_eq_zero_of_charTwo_even F h2 (by omega)
  have hm2_cast : ((m - 2 : ℕ) : F) = 1 := cast_eq_one_of_charTwo_odd F h2 (by omega)
  have hch_cast : (Nat.choose m 2 : F) = 1 :=
    cast_eq_one_of_charTwo_odd F h2 (by rw [choose_two_mod_two]; simp [hmod])
  apply Subrepresentation.toSubmodule_injective
  rw [Subrepresentation.toSubmodule_bot, Submodule.eq_bot_iff]
  intro v hv
  obtain ⟨g, c, hv_eq, h1, h0⟩ := charTwo_rad_decomp F h2 hm ⟨v, hv⟩
  rw [hm1_cast, hch_cast, zero_mul, zero_add, mul_one c] at h0
  rw [hm2_cast, hm1_cast, one_smul, mul_zero, add_zero] at h1
  have hg_all : g ∈ allOnesSubrep F hm1 := by
    have hadd := congrArg (· + tabloidForm (R := F) (Nat.Partition.twoRow m 1 hm1) g
      (allOnesPermVec F hm1) • allOnesPermVec F hm1) h1
    dsimp only at hadd
    rw [add_assoc, ← two_smul F, show (2 : F) = 0 from h2, zero_smul, add_zero, zero_add] at hadd
    rw [hadd]; exact Submodule.smul_mem _ _ (allOnesPermVec_mem_allOnesSubrep F hm1)
  have hup0 : twoRowUpInclusionHom F hm1 hm2 g = 0 := by
    rw [← ker_twoRowUpInclusionHom_one_two_eq_allOnes_of_charTwo F h2 hm2] at hg_all
    exact hg_all
  apply Subtype.ext
  exact hv_eq.trans (by rw [hup0, h0, zero_smul, add_zero]; rfl)

end RadicalTwoClassification

/-! ## Section 5: James's Theorem 24.15 for `i ≤ 2` -/

section JamesTheorem2415

private lemma jordanHolderMultiplicity_specht_eq_radical_of_lt (F : Type*) [Field F] {m i j : ℕ}
    (hij : i < j) (hj : 2 * j < m) :
    TauCeti.jordanHolderMultiplicity (MonoidAlgebra F (Equiv.Perm (Fin m)))
        (twoRowSpechtSubrep F (by omega : 2 * j ≤ m)).toRepresentation.asModule
        (twoRowSimpleHead F (by omega : 2 * i < m)).asModule =
      TauCeti.jordanHolderMultiplicity (MonoidAlgebra F (Equiv.Perm (Fin m)))
        (twoRowSpechtRadical F hj).toRepresentation.asModule
        (twoRowSimpleHead F (by omega : 2 * i < m)).asModule := by
  let hj' : 2 * j ≤ m := by omega
  let hi : 2 * i < m := by omega
  let A := MonoidAlgebra F (Equiv.Perm (Fin m))
  let M := (twoRowSpechtSubrep F hj').toRepresentation.asModule
  let p : Submodule A M := (twoRowSpechtRadical F hj).asSubmodule
  have hne : IsEmpty ((twoRowSimpleHead F hj).asModule ≃ₗ[A]
      (twoRowSimpleHead F hi).asModule) :=
    ⟨fun e ↦ (twoRowSimpleHead_not_equiv_of_lt F hij hj).elim' e.symm⟩
  have hquot0 : TauCeti.jordanHolderMultiplicity A (M ⧸ p)
      (twoRowSimpleHead F hi).asModule = 0 := by
    have := isNoetherian_asModule_of_finiteDimensional (twoRowSimpleHead F hj)
    have := isArtinian_asModule_of_finiteDimensional (twoRowSimpleHead F hj)
    let eQ := (repEquivAsModuleEquiv (simpleHeadEquivQuotient F hj)).trans
      (quotientAsModuleEquiv (twoRowSpechtRadical F hj))
    rw [← TauCeti.jordanHolderMultiplicity_eq_of_linearEquiv eQ]
    exact TauCeti.jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule
      (twoRowSimpleHead F hi).asModule hne
  rw [TauCeti.jordanHolderMultiplicity_eq_submodule_add_quotient p, hquot0, add_zero]
  exact (TauCeti.jordanHolderMultiplicity_eq_of_linearEquiv
    (Subrepresentation.asModuleEquivAsSubmodule (twoRowSpechtRadical F hj)) _).symm

private lemma jordanHolderMultiplicity_radical_eq_zero_of_eq_bot (F : Type*) [Field F] {m j : ℕ}
    (hj : 2 * j < m) (hbot : twoRowSpechtRadical F hj = ⊥)
    (S : Type*) [AddCommGroup S] [Module (MonoidAlgebra F (Equiv.Perm (Fin m))) S] :
    TauCeti.jordanHolderMultiplicity (MonoidAlgebra F (Equiv.Perm (Fin m)))
      (twoRowSpechtRadical F hj).toRepresentation.asModule S = 0 := by
  have hsub : (twoRowSpechtRadical F hj).toSubmodule = ⊥ := by
    rw [hbot, Subrepresentation.toSubmodule_bot]
  have : Subsingleton (twoRowSpechtRadical F hj).toRepresentation.asModule :=
    ⟨fun x y ↦ (twoRowSpechtRadical F hj).toRepresentation.asModuleEquiv.injective <|
      Subtype.ext <| ((Submodule.mem_bot F).mp ((SetLike.ext_iff.mp hsub _).mp
        ((twoRowSpechtRadical F hj).toRepresentation.asModuleEquiv x).property)).trans
      ((Submodule.mem_bot F).mp ((SetLike.ext_iff.mp hsub _).mp
        ((twoRowSpechtRadical F hj).toRepresentation.asModuleEquiv y).property)).symm⟩
  exact TauCeti.jordanHolderMultiplicity_eq_zero_of_subsingleton S

private lemma jordanHolderMultiplicity_quot_allOnes_one_eq_specht_one (F : Type*) [Field F]
    {m : ℕ} (hm : 2 < m) {hm1 : 2 * 1 ≤ m} (S : Type*) [AddCommGroup S]
    [Module (MonoidAlgebra F (Equiv.Perm (Fin m))) S]
    [IsNoetherian (MonoidAlgebra F (Equiv.Perm (Fin m)))
      (allOnesSubrep F hm1).quotient.asModule]
    [IsArtinian (MonoidAlgebra F (Equiv.Perm (Fin m)))
      (allOnesSubrep F hm1).quotient.asModule] :
    TauCeti.jordanHolderMultiplicity (MonoidAlgebra F (Equiv.Perm (Fin m)))
        (allOnesSubrep F hm1).quotient.asModule S =
      TauCeti.jordanHolderMultiplicity (MonoidAlgebra F (Equiv.Perm (Fin m)))
        (twoRowSpechtSubrep F hm1).toRepresentation.asModule S := by
  let hm0 : 2 * 0 ≤ m := by omega
  let A := MonoidAlgebra F (Equiv.Perm (Fin m))
  let ρ₁ := (permutationModule (R := F) (Nat.Partition.twoRow m 1 hm1)).ρ
  have : IsNoetherian A ρ₁.asModule := isNoetherian_asModule_of_finiteDimensional ρ₁
  have : IsArtinian A ρ₁.asModule := isArtinian_asModule_of_finiteDimensional ρ₁
  have : IsNoetherian A (allOnesSubrep F hm1).toRepresentation.asModule :=
    isNoetherian_asModule_of_finiteDimensional _
  have : IsArtinian A (allOnesSubrep F hm1).toRepresentation.asModule :=
    isArtinian_asModule_of_finiteDimensional _
  have : IsNoetherian A (twoRowSpechtSubrep F hm1).quotient.asModule :=
    isNoetherian_asModule_of_finiteDimensional _
  have : IsArtinian A (twoRowSpechtSubrep F hm1).quotient.asModule :=
    isArtinian_asModule_of_finiteDimensional _
  have h1 := TauCeti.jordanHolderMultiplicity_eq_submodule_add_quotient (S := S)
    (allOnesSubrep F hm1).asSubmodule
  have h2 := TauCeti.jordanHolderMultiplicity_eq_submodule_add_quotient (S := S)
    (twoRowSpechtSubrep F hm1).asSubmodule
  have hquot_equiv : Representation.Equiv (twoRowSpechtSubrep F hm1).quotient
      (allOnesSubrep F hm0).toRepresentation := by
    have hsurj : Function.Surjective (twoRowInclusionHom F hm1 hm0) := fun y ↦ by
      have h0 : twoRowSpechtSubrep F hm0 = ⊤ := by
        rw [twoRowSpechtSubrep_def, twoRowSpechtFiltration_zero]
      have hmap := map_spechtFiltration_twoRowInclusionHom F hm1 (by omega : 0 ≤ 1)
      rw [twoRowSpechtFiltration_zero, Subrepresentation.toSubmodule_top, h0,
        Subrepresentation.toSubmodule_top] at hmap
      obtain ⟨x, _, rfl⟩ := Submodule.mem_map.mp (hmap ▸ Submodule.mem_top (x := y))
      exact ⟨x, rfl⟩
    have hker : LinearMap.ker (twoRowInclusionHom F hm1 hm0).toLinearMap =
        (twoRowSpechtSubrep F hm1).toSubmodule := by
      have hk := ker_twoRowInclusionHom_inf_spechtFiltration F hm1 (by omega : 0 + 1 ≤ 1)
      rw [twoRowSpechtFiltration_zero, inf_top_eq, ← twoRowSpechtSubrep_def F hm1] at hk
      exact congrArg Subrepresentation.toSubmodule hk
    have hall0 : (allOnesSubrep F hm0).toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq <| by
      rw [finrank_allOnesSubrep F hm0, finrank_permutationModule_twoRow F m 0 hm0,
        Nat.choose_zero_right]
    let eTop : Representation.Equiv
        (permutationModule (R := F) (Nat.Partition.twoRow m 0 hm0)).ρ
        (allOnesSubrep F hm0).toRepresentation :=
      { toLinearEquiv := Submodule.topEquiv.symm.trans (LinearEquiv.ofEq _ _ hall0.symm)
        isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦ rfl }
    exact (quotKerRepEquiv (twoRowInclusionHom F hm1 hm0) (twoRowSpechtSubrep F hm1)
      hsurj hker).trans eTop
  have heq_pieces :
      TauCeti.jordanHolderMultiplicity A (allOnesSubrep F hm1).asSubmodule S =
        TauCeti.jordanHolderMultiplicity A
          (ρ₁.asModule ⧸ (twoRowSpechtSubrep F hm1).asSubmodule) S := by
    rw [← TauCeti.jordanHolderMultiplicity_eq_of_linearEquiv
          (Subrepresentation.asModuleEquivAsSubmodule (allOnesSubrep F hm1)),
        ← TauCeti.jordanHolderMultiplicity_eq_of_linearEquiv
          (quotientAsModuleEquiv (twoRowSpechtSubrep F hm1))]
    exact TauCeti.jordanHolderMultiplicity_eq_of_linearEquiv
      (repEquivAsModuleEquiv
        (((twoRowSimpleHeadZeroEquivAllOnesSubrep F (by omega) hm1).symm.trans
          (twoRowSimpleHeadZeroEquivAllOnesSubrep F (by omega) hm0)).trans
          hquot_equiv.symm)) S
  change TauCeti.jordanHolderMultiplicity (MonoidAlgebra F (Equiv.Perm (Fin m)))
      (allOnesSubrep F hm1).asSubmodule S =
    TauCeti.jordanHolderMultiplicity (MonoidAlgebra F (Equiv.Perm (Fin m)))
      ((permutationModule (R := F) (Nat.Partition.twoRow m 1 hm1)).ρ.asModule ⧸
        (twoRowSpechtSubrep F hm1).asSubmodule) S at heq_pieces
  rw [← TauCeti.jordanHolderMultiplicity_eq_of_linearEquiv
        (quotientAsModuleEquiv (allOnesSubrep F hm1))] at h1
  rw [← TauCeti.jordanHolderMultiplicity_eq_of_linearEquiv
        (Subrepresentation.asModuleEquivAsSubmodule (twoRowSpechtSubrep F hm1))] at h2
  omega

private lemma cast_sub_eq_zero_iff_modEq (F : Type*) [Field F] {m k : ℕ} (hk : k ≤ m) :
    ((m - k : ℕ) : F) = 0 ↔ m ≡ k [MOD ringChar F] := by
  rw [ringChar.spec F (m - k), ← Nat.modEq_iff_dvd' hk, Nat.ModEq.comm]

private lemma two_eq_zero_iff_ringChar_eq_two (F : Type*) [Field F] :
    (2 : F) = 0 ↔ ringChar F = 2 := by
  change ((2 : ℕ) : F) = 0 ↔ ringChar F = 2
  rw [ringChar.spec F 2]
  constructor
  · intro hdvd
    have hne1 : ringChar F ≠ 1 := CharP.ringChar_ne_one
    have hle : ringChar F ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hne0 : ringChar F ≠ 0 := fun h0 ↦ by rw [h0, zero_dvd_iff] at hdvd; omega
    omega
  · intro h; rw [h]

/-- **James's Theorem 24.15, Part 1**: for `0 < m`, `R^{(m)} = ⊥` and `S^{(m)} ≃ D^{(m)}`. -/
theorem james_thm_24_15_part1 (F : Type*) [Field F] {m : ℕ} (hm : 0 < m) :
    twoRowSpechtRadical F (by omega : 2 * 0 < m) = ⊥ ∧
      Nonempty ((twoRowSpechtSubrep F (by omega : 2 * 0 ≤ m)).toRepresentation.asModule ≃ₗ[
        MonoidAlgebra F (Equiv.Perm (Fin m))]
        (twoRowSimpleHead F (by omega : 2 * 0 < m)).asModule) :=
  ⟨twoRowSpechtRadical_zero_eq_bot F hm,
    ⟨(repEquivAsModuleEquiv (twoRowSimpleHeadZeroEquivSpecht F hm)).symm⟩⟩

/-- **James's Theorem 24.15, Part 2**: for `2 < m`,
`[S^{(m - 1, 1)} : D^{(m)}] = 1` if `m ≡ 0 [MOD ringChar F]`, and `0` otherwise. -/
theorem james_thm_24_15_part2 (F : Type*) [Field F] {m : ℕ} (hm : 2 < m) :
    TauCeti.jordanHolderMultiplicity (MonoidAlgebra F (Equiv.Perm (Fin m)))
      (twoRowSpechtSubrep F (by omega : 2 * 1 ≤ m)).toRepresentation.asModule
      (twoRowSimpleHead F (by omega : 2 * 0 < m)).asModule =
      if m ≡ 0 [MOD ringChar F] then 1 else 0 := by
  classical
  rw [jordanHolderMultiplicity_specht_one_zero F hm]
  have hiff : (m : F) = 0 ↔ m ≡ 0 [MOD ringChar F] := by
    simpa [Nat.sub_zero] using cast_sub_eq_zero_iff_modEq F (Nat.zero_le m)
  simp [hiff]

/-- **James's Theorem 24.15, Part 3**: for `4 < m` over an arbitrary field `F`,
`[S^{(m - 2, 2)} : D^{(m - 1, 1)}] = 1` if `m ≡ 2 [MOD ringChar F]`, and `0` otherwise. -/
theorem james_thm_24_15_part3 (F : Type*) [Field F] {m : ℕ} (hm : 4 < m) :
    TauCeti.jordanHolderMultiplicity (MonoidAlgebra F (Equiv.Perm (Fin m)))
      (twoRowSpechtSubrep F (by omega : 2 * 2 ≤ m)).toRepresentation.asModule
      (twoRowSimpleHead F (by omega : 2 * 1 < m)).asModule =
      if m ≡ 2 [MOD ringChar F] then 1 else 0 := by
  let A := MonoidAlgebra F (Equiv.Perm (Fin m))
  let D1 := (twoRowSimpleHead F (by omega : 2 * 1 < m)).asModule
  let D0 := (twoRowSimpleHead F (by omega : 2 * 0 < m)).asModule
  have hD0_ne_D1 : IsEmpty (D0 ≃ₗ[A] D1) :=
    twoRowSimpleHead_not_equiv_of_lt F (by omega : 0 < 1) (by omega : 2 * 1 < m)
  rw [jordanHolderMultiplicity_specht_eq_radical_of_lt F (by omega : 1 < 2) (by omega : 2 * 2 < m)]
  by_cases h2 : (2 : F) = 0
  · have hch2 : ringChar F = 2 := (two_eq_zero_iff_ringChar_eq_two F).mp h2
    have hmod4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases hmod4 with h0 | h1 | h2' | h3
    · have hcong : m ≡ 2 [MOD ringChar F] := by rw [hch2]; change m % 2 = 2 % 2; omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcong h)]
      obtain ⟨e⟩ := twoRowSpechtRadical_two_equiv_simpleHead_one_of_charTwo_mod4_eq_zero F h2 hm h0
      have : IsSimpleModule A
          (twoRowSpechtRadical F (by omega : 2 * 2 < m)).toRepresentation.asModule :=
        e.isSimpleModule_iff.mpr (isSimpleModule_twoRowSimpleHead F (by omega : 2 * 1 < m))
      exact TauCeti.jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv D1 e
    · have hncong : ¬ m ≡ 2 [MOD ringChar F] := by rw [hch2]; change ¬ m % 2 = 2 % 2; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hncong)]
      obtain ⟨e⟩ := twoRowSpechtRadical_two_equiv_allOnes_of_charTwo_mod4_eq_one F h2 hm h1
      have : IsSimpleModule A
          (twoRowSpechtRadical F (by omega : 2 * 2 < m)).toRepresentation.asModule :=
        e.isSimpleModule_iff.mpr (isSimpleModule_twoRowSimpleHead F (by omega : 2 * 0 < m))
      exact TauCeti.jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule D1
        ⟨fun e' ↦ hD0_ne_D1.elim' (e.symm.trans e')⟩
    · have hcong : m ≡ 2 [MOD ringChar F] := by rw [hch2]; change m % 2 = 2 % 2; omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcong h)]
      obtain ⟨e⟩ :=
        twoRowSpechtRadical_two_equiv_quot_allOnes_of_charTwo_mod4_eq_two F h2 hm h2'
      have := isNoetherian_asModule_of_finiteDimensional
        (allOnesSubrep F (by omega : 2 * 1 ≤ m)).quotient
      have := isArtinian_asModule_of_finiteDimensional
        (allOnesSubrep F (by omega : 2 * 1 ≤ m)).quotient
      rw [TauCeti.jordanHolderMultiplicity_eq_of_linearEquiv e D1,
        jordanHolderMultiplicity_quot_allOnes_one_eq_specht_one F (by omega) D1]
      exact jordanHolderMultiplicity_twoRowSpecht_self F (by omega : 2 * 1 < m)
    · have hncong : ¬ m ≡ 2 [MOD ringChar F] := by rw [hch2]; change ¬ m % 2 = 2 % 2; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hncong)]
      exact jordanHolderMultiplicity_radical_eq_zero_of_eq_bot F (by omega)
        (twoRowSpechtRadical_two_eq_bot_of_charTwo_mod4_eq_three F h2 hm h3) D1
  · by_cases hm2_eq : ((m - 2 : ℕ) : F) = 0
    · have hcong : m ≡ 2 [MOD ringChar F] :=
        (cast_sub_eq_zero_iff_modEq F (by omega : 2 ≤ m)).mp hm2_eq
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcong h)]
      obtain ⟨e⟩ := twoRowSpechtRadical_two_equiv_simpleHead_one_of_two_ne_zero F h2 hm hm2_eq
      have : IsSimpleModule A
          (twoRowSpechtRadical F (by omega : 2 * 2 < m)).toRepresentation.asModule :=
        e.isSimpleModule_iff.mpr (isSimpleModule_twoRowSimpleHead F (by omega : 2 * 1 < m))
      exact TauCeti.jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv D1 e
    · have hncong : ¬ m ≡ 2 [MOD ringChar F] := fun h ↦
        hm2_eq ((cast_sub_eq_zero_iff_modEq F (by omega : 2 ≤ m)).mpr h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hncong)]
      by_cases hm1_eq : ((m - 1 : ℕ) : F) = 0
      · obtain ⟨e⟩ := twoRowSpechtRadical_two_equiv_simpleHead_zero_of_two_ne_zero F h2 hm hm1_eq
        have : IsSimpleModule A
            (twoRowSpechtRadical F (by omega : 2 * 2 < m)).toRepresentation.asModule :=
          e.isSimpleModule_iff.mpr (isSimpleModule_twoRowSimpleHead F (by omega : 2 * 0 < m))
        exact TauCeti.jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule D1
          ⟨fun e' ↦ hD0_ne_D1.elim' (e.symm.trans e')⟩
      · exact jordanHolderMultiplicity_radical_eq_zero_of_eq_bot F (by omega)
          (twoRowSpechtRadical_two_eq_bot_of_two_ne_zero F h2 hm hm2_eq hm1_eq) D1

private lemma jordanHolderMultiplicity_specht_two_zero_of_two_ne_zero (F : Type*) [Field F]
    (h2 : (2 : F) ≠ 0) {m : ℕ} (hm : 4 < m) :
    TauCeti.jordanHolderMultiplicity (MonoidAlgebra F (Equiv.Perm (Fin m)))
      (twoRowSpechtSubrep F (by omega : 2 * 2 ≤ m)).toRepresentation.asModule
      (twoRowSimpleHead F (by omega : 2 * 0 < m)).asModule =
      if m ≡ 1 [MOD ringChar F] then 1 else 0 := by
  let A := MonoidAlgebra F (Equiv.Perm (Fin m))
  let D0 := (twoRowSimpleHead F (by omega : 2 * 0 < m)).asModule
  let D1 := (twoRowSimpleHead F (by omega : 2 * 1 < m)).asModule
  have hD1_ne_D0 : IsEmpty (D1 ≃ₗ[A] D0) :=
    ⟨fun e ↦ (twoRowSimpleHead_not_equiv_of_lt F (by omega : 0 < 1) (by omega : 2 * 1 < m)).elim'
      e.symm⟩
  rw [jordanHolderMultiplicity_specht_eq_radical_of_lt F (by omega : 0 < 2) (by omega : 2 * 2 < m)]
  by_cases hm1_eq : ((m - 1 : ℕ) : F) = 0
  · have hcong : m ≡ 1 [MOD ringChar F] :=
      (cast_sub_eq_zero_iff_modEq F (by omega : 1 ≤ m)).mp hm1_eq
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcong h)]
    obtain ⟨e⟩ := twoRowSpechtRadical_two_equiv_simpleHead_zero_of_two_ne_zero F h2 hm hm1_eq
    have : IsSimpleModule A
        (twoRowSpechtRadical F (by omega : 2 * 2 < m)).toRepresentation.asModule :=
      e.isSimpleModule_iff.mpr (isSimpleModule_twoRowSimpleHead F (by omega : 2 * 0 < m))
    exact TauCeti.jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv D0 e
  · have hncong : ¬ m ≡ 1 [MOD ringChar F] := fun h ↦
      hm1_eq ((cast_sub_eq_zero_iff_modEq F (by omega : 1 ≤ m)).mpr h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hncong)]
    by_cases hm2_eq : ((m - 2 : ℕ) : F) = 0
    · obtain ⟨e⟩ := twoRowSpechtRadical_two_equiv_simpleHead_one_of_two_ne_zero F h2 hm hm2_eq
      have : IsSimpleModule A
          (twoRowSpechtRadical F (by omega : 2 * 2 < m)).toRepresentation.asModule :=
        e.isSimpleModule_iff.mpr (isSimpleModule_twoRowSimpleHead F (by omega : 2 * 1 < m))
      exact TauCeti.jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule D0
        ⟨fun e' ↦ hD1_ne_D0.elim' (e.symm.trans e')⟩
    · exact jordanHolderMultiplicity_radical_eq_zero_of_eq_bot F (by omega)
        (twoRowSpechtRadical_two_eq_bot_of_two_ne_zero F h2 hm hm2_eq hm1_eq) D0

/-- **James's Theorem 24.15, Part 4**: for `4 < m` and `2 < ringChar F`,
`[S^{(m - 2, 2)} : D^{(m)}] = 1` if `m ≡ 1 [MOD ringChar F]`, and `0` otherwise. -/
theorem james_thm_24_15_part4 (F : Type*) [Field F] {m : ℕ} (hm : 4 < m) (hp : 2 < ringChar F) :
    TauCeti.jordanHolderMultiplicity (MonoidAlgebra F (Equiv.Perm (Fin m)))
      (twoRowSpechtSubrep F (by omega : 2 * 2 ≤ m)).toRepresentation.asModule
      (twoRowSimpleHead F (by omega : 2 * 0 < m)).asModule =
      if m ≡ 1 [MOD ringChar F] then 1 else 0 := by
  have h2 : (2 : F) ≠ 0 := fun h ↦ by
    have := (two_eq_zero_iff_ringChar_eq_two F).mp h; omega
  exact jordanHolderMultiplicity_specht_two_zero_of_two_ne_zero F h2 hm

/-- **James's Theorem 24.15, Part 5**: for `4 < m` and `ringChar F = 2`,
`[S^{(m - 2, 2)} : D^{(m)}] = 1` if `m % 4 = 1 ∨ m % 4 = 2`, and `0` otherwise. -/
theorem james_thm_24_15_part5 (F : Type*) [Field F] {m : ℕ} (hm : 4 < m) (hp : ringChar F = 2) :
    TauCeti.jordanHolderMultiplicity (MonoidAlgebra F (Equiv.Perm (Fin m)))
      (twoRowSpechtSubrep F (by omega : 2 * 2 ≤ m)).toRepresentation.asModule
      (twoRowSimpleHead F (by omega : 2 * 0 < m)).asModule =
      if m % 4 = 1 ∨ m % 4 = 2 then 1 else 0 := by
  classical
  have h2 : (2 : F) = 0 := (two_eq_zero_iff_ringChar_eq_two F).mpr hp
  let A := MonoidAlgebra F (Equiv.Perm (Fin m))
  let D0 := (twoRowSimpleHead F (by omega : 2 * 0 < m)).asModule
  let D1 := (twoRowSimpleHead F (by omega : 2 * 1 < m)).asModule
  have hD1_ne_D0 : IsEmpty (D1 ≃ₗ[A] D0) :=
    ⟨fun e ↦ (twoRowSimpleHead_not_equiv_of_lt F (by omega : 0 < 1) (by omega : 2 * 1 < m)).elim'
      e.symm⟩
  rw [jordanHolderMultiplicity_specht_eq_radical_of_lt F (by omega : 0 < 2) (by omega : 2 * 2 < m)]
  have hmod4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hmod4 with h0 | h1 | h2' | h3
  · rw [ite_eq_right_iff.mpr (by omega)]
    obtain ⟨e⟩ := twoRowSpechtRadical_two_equiv_simpleHead_one_of_charTwo_mod4_eq_zero F h2 hm h0
    have : IsSimpleModule A
        (twoRowSpechtRadical F (by omega : 2 * 2 < m)).toRepresentation.asModule :=
      e.isSimpleModule_iff.mpr (isSimpleModule_twoRowSimpleHead F (by omega : 2 * 1 < m))
    exact TauCeti.jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule D0
      ⟨fun e' ↦ hD1_ne_D0.elim' (e.symm.trans e')⟩
  · rw [ite_eq_left_iff.mpr (by intro h; exact absurd (Or.inl h1) h)]
    obtain ⟨e⟩ := twoRowSpechtRadical_two_equiv_allOnes_of_charTwo_mod4_eq_one F h2 hm h1
    have : IsSimpleModule A
        (twoRowSpechtRadical F (by omega : 2 * 2 < m)).toRepresentation.asModule :=
      e.isSimpleModule_iff.mpr (isSimpleModule_twoRowSimpleHead F (by omega : 2 * 0 < m))
    exact TauCeti.jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv D0 e
  · rw [ite_eq_left_iff.mpr (by intro h; exact absurd (Or.inr h2') h)]
    obtain ⟨e⟩ :=
      twoRowSpechtRadical_two_equiv_quot_allOnes_of_charTwo_mod4_eq_two F h2 hm h2'
    have := isNoetherian_asModule_of_finiteDimensional
      (allOnesSubrep F (by omega : 2 * 1 ≤ m)).quotient
    have := isArtinian_asModule_of_finiteDimensional
      (allOnesSubrep F (by omega : 2 * 1 ≤ m)).quotient
    rw [TauCeti.jordanHolderMultiplicity_eq_of_linearEquiv e D0,
      jordanHolderMultiplicity_quot_allOnes_one_eq_specht_one F (by omega) D0,
      jordanHolderMultiplicity_specht_one_zero F (by omega)]
    have hm_cast : (m : F) = 0 := cast_eq_zero_of_charTwo_even F h2 (by omega)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm_cast h)]
  · rw [ite_eq_right_iff.mpr (by omega)]
    exact jordanHolderMultiplicity_radical_eq_zero_of_eq_bot F (by omega)
      (twoRowSpechtRadical_two_eq_bot_of_charTwo_mod4_eq_three F h2 hm h3) D0

/-- In characteristic zero, `[S^{(m - 2, 2)} : D^{(m)}] = 0` for `4 < m`. -/
theorem jordanHolderMultiplicity_specht_two_zero_of_charZero (F : Type*) [Field F] [CharZero F]
    {m : ℕ} (hm : 4 < m) :
    TauCeti.jordanHolderMultiplicity (MonoidAlgebra F (Equiv.Perm (Fin m)))
      (twoRowSpechtSubrep F (by omega : 2 * 2 ≤ m)).toRepresentation.asModule
      (twoRowSimpleHead F (by omega : 2 * 0 < m)).asModule = 0 := by
  have h2 : (2 : F) ≠ 0 := by norm_num
  rw [jordanHolderMultiplicity_specht_two_zero_of_two_ne_zero F h2 hm, ringChar.eq_zero]
  have hn : ¬ m ≡ 1 [MOD 0] := by change ¬ m % 0 = 1 % 0; simp; omega
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]

/-- In characteristic zero, the two-row Specht module `S^{(m - 2, 2)}` is irreducible for
`4 < m`. -/
theorem spechtSubrep_two_isIrreducible_of_charZero (F : Type*) [Field F] [CharZero F]
    {m : ℕ} (hm : 4 < m) :
    Representation.IsIrreducible
      (twoRowSpechtSubrep F (by omega : 2 * 2 ≤ m)).toRepresentation := by
  have h2 : (2 : F) ≠ 0 := by norm_num
  have hm2_ne : ((m - 2 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1_ne : ((m - 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbot := twoRowSpechtRadical_two_eq_bot_of_two_ne_zero F h2 hm hm2_ne hm1_ne
  have hsub_bot : (twoRowSpechtRadical F (by omega : 2 * 2 < m)).toSubmodule = ⊥ := by
    rw [hbot, Subrepresentation.toSubmodule_bot]
  let e : Representation.Equiv (twoRowSimpleHead F (by omega : 2 * 2 < m))
      (twoRowSpechtSubrep F (by omega : 2 * 2 ≤ m)).toRepresentation :=
    { toLinearEquiv := Submodule.quotEquivOfEqBot _ hsub_bot
      isIntertwining' := fun σ ↦ LinearMap.ext fun q ↦ by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        change Submodule.quotEquivOfEqBot _ hsub_bot
            (twoRowSimpleHead F (by omega : 2 * 2 < m) σ (Submodule.Quotient.mk v)) =
          (twoRowSpechtSubrep F (by omega : 2 * 2 ≤ m)).toRepresentation σ
            (Submodule.quotEquivOfEqBot _ hsub_bot (Submodule.Quotient.mk v))
        rw [twoRowSimpleHead_apply_mk]; rfl }
  exact (Representation.irreducible_iff_isSimpleModule_asModule
      (ρ := (twoRowSpechtSubrep F (by omega : 2 * 2 ≤ m)).toRepresentation)).mpr
    ((repEquivAsModuleEquiv e).isSimpleModule_iff.mp
      (isSimpleModule_twoRowSimpleHead F (by omega : 2 * 2 < m)))

end JamesTheorem2415

end SymmetricGroup
