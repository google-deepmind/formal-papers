module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.ExteriorPower
public import TauCeti.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.Tensor.Pi.Basic
public import TauCeti.RepresentationTheory.Tensor.Power

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Hom
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.RepresentationTheory.BaseChange.Semisimple
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple
import PaperLib.RepresentationTheory.Tensor.AlgebraicEnvelope

/-!
# Semisimplicity of Tensor Products in Characteristic Zero (Chevalley's Theorem)

This module proves Chevalley's theorem that the tensor product of finite-dimensional semisimple
representations of an arbitrary group over a field of characteristic zero is again semisimple,
together with base-change equivalence criteria, tensor-power and exterior-power corollaries,
and a characteristic-two counterexample demonstrating sharpness of the characteristic-zero
hypothesis. All results are proved under standard Lean axioms.

## Main Results

* `Representation.rangeAsAlgebraHomBaseChangeEquiv`: canonical `K`-algebra isomorphism
  `K ⊗[k] AlgHom.range ρ.asAlgebraHom ≃ₐ[K] AlgHom.range (ρ.baseChange K).asAlgebraHom`.
* `Representation.isSemisimpleRepresentation_baseChange_iff_of_perfectField`: over a perfect
  field `k`, a finite-dimensional representation is semisimple iff its base change to any field
  extension `K / k` is semisimple (combining base-change descent with `TauCeti`'s
  `Representation.isSemisimpleRepresentation_baseChange`).
* `Representation.isSemisimpleRepresentation_tprod_of_isAlgClosed_of_charZero`: Chevalley's
  theorem over an algebraically closed field of characteristic zero, proved via the linearly
  reductive algebraic envelope of `ρ₁ ⊕ ρ₂`.
* `Representation.isSemisimpleRepresentation_tprod_of_charZero`: Chevalley's theorem over an
  arbitrary field of characteristic zero, obtained by base-changing to `AlgebraicClosure k` and
  descending.
* `Representation.isSemisimpleRepresentation_piTensorProduct_of_charZero`,
  `Representation.isSemisimpleRepresentation_tensorPower_of_charZero`, and
  `Representation.isSemisimpleRepresentation_exteriorPower_of_charZero`: semisimplicity of finite
  tensor products, tensor powers, and exterior powers in characteristic zero.
* `Representation.not_isSemisimpleRepresentation_tprod_standardGL2ZMod2`: sharpness witness in
  characteristic two showing that the tensor square of the irreducible standard representation of
  `GL₂(𝔽₂)` is not semisimple.

## References

* Hongsheng Hu, *On exterior powers of reflection representations*, arXiv:2306.16946 (2023)
  (source licensed under CC BY 4.0).
-/

universe u v w w₁ w₂ x

public section

open scoped MonoidAlgebra TensorProduct TensorPower

namespace Representation

/-! ### Part 1: Semisimplicity Transfer -/

section Transfer

variable {k : Type u} {G : Type v} {V : Type w₁} {W : Type w₂}
variable [Field k] [Monoid G] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Semisimplicity transfers forward along a representation equivalence. -/
theorem isSemisimpleRepresentation_of_equiv {ρ : Representation k G V} {σ : Representation k G W}
    (e : ρ.Equiv σ) (hρ : ρ.IsSemisimpleRepresentation) : σ.IsSemisimpleRepresentation :=
  e.isSemisimpleRepresentation_iff.mp hρ

/-- Every subrepresentation of a semisimple representation is semisimple. -/
theorem isSemisimpleRepresentation_subrepresentation {ρ : Representation k G V}
    (hρ : ρ.IsSemisimpleRepresentation) (S : Subrepresentation ρ) :
    S.toRepresentation.IsSemisimpleRepresentation := by
  rw [isSemisimpleRepresentation_iff_isSemisimpleModule_asModule] at hρ ⊢
  have : IsSemisimpleModule k[G] ρ.asModule := hρ
  exact (S.asModuleEquivAsSubmodule).isSemisimpleModule_iff.mpr
    (IsSemisimpleModule.of_injective S.asSubmodule.subtype Subtype.val_injective)

end Transfer

/-! ### Part 2: Base-Change Ascent and Descent of Semisimplicity -/

section BaseChange

variable {k : Type u} (K : Type w) {G : Type v} {V : Type x}
variable [Field k] [Field K] [Algebra k K] [Monoid G] [AddCommGroup V] [Module k V]

private lemma endBaseChange_mem_range (ρ : Representation k G V)
    (a : AlgHom.range ρ.asAlgebraHom) :
    Module.End.baseChangeHom k K V a.val ∈ AlgHom.range (ρ.baseChange K).asAlgebraHom := by
  rcases a.property with ⟨y, hy⟩
  rw [← hy]
  clear hy
  induction y using MonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero, map_zero]
    exact zero_mem _
  | add y₁ y₂ h₁ h₂ =>
    rw [map_add, map_add]
    exact add_mem h₁ h₂
  | single g r =>
    refine ⟨MonoidAlgebra.single g (algebraMap k K r), ?_⟩
    change (ρ.baseChange K).asAlgebraHom (MonoidAlgebra.single g (algebraMap k K r)) =
      (ρ.asAlgebraHom (MonoidAlgebra.single g r)).baseChange K
    rw [Representation.asAlgebraHom_single, Representation.asAlgebraHom_single]
    ext v
    simp [Representation.baseChange_apply, LinearMap.baseChange_tmul, Algebra.smul_def]

/-- The `k`-algebra map embedding `AlgHom.range ρ.asAlgebraHom` into
`AlgHom.range (ρ.baseChange K).asAlgebraHom`. -/
private noncomputable def rangeBaseChangeIncl (ρ : Representation k G V) :
    AlgHom.range ρ.asAlgebraHom →ₐ[k] AlgHom.range (ρ.baseChange K).asAlgebraHom where
  toFun a := ⟨Module.End.baseChangeHom k K V a.val, endBaseChange_mem_range K ρ a⟩
  map_one' := Subtype.ext (map_one (Module.End.baseChangeHom k K V))
  map_mul' a b := Subtype.ext (map_mul (Module.End.baseChangeHom k K V) a.val b.val)
  map_zero' := Subtype.ext (map_zero (Module.End.baseChangeHom k K V))
  map_add' a b := Subtype.ext (map_add (Module.End.baseChangeHom k K V) a.val b.val)
  commutes' r := by
    apply Subtype.ext
    exact (Module.End.baseChangeHom k K V).commutes r

/-- The canonical `K`-algebra map
`K ⊗[k] AlgHom.range ρ.asAlgebraHom →ₐ[K] AlgHom.range (ρ.baseChange K).asAlgebraHom`. -/
private noncomputable def rangeBaseChangeAlgHom (ρ : Representation k G V) :
    K ⊗[k] AlgHom.range ρ.asAlgebraHom →ₐ[K] AlgHom.range (ρ.baseChange K).asAlgebraHom :=
  Algebra.TensorProduct.lift
    (Algebra.ofId K (AlgHom.range (ρ.baseChange K).asAlgebraHom))
    (rangeBaseChangeIncl K ρ)
    (fun c a ↦ Algebra.commutes c (rangeBaseChangeIncl K ρ a))

private lemma rangeBaseChangeAlgHom_tmul (ρ : Representation k G V)
    (c : K) (a : AlgHom.range ρ.asAlgebraHom) :
    (rangeBaseChangeAlgHom K ρ (c ⊗ₜ[k] a)).val = c • a.val.baseChange K := by
  simp only [rangeBaseChangeAlgHom, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply,
    Algebra.algebraMap_eq_smul_one, rangeBaseChangeIncl, AlgHom.coe_mk, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk, smul_mul_assoc, one_mul]
  rfl

private lemma rangeBaseChangeAlgHom_surjective (ρ : Representation k G V) :
    Function.Surjective (rangeBaseChangeAlgHom K ρ) := by
  rintro ⟨f, y, rfl⟩
  induction y using MonoidAlgebra.induction_linear with
  | zero =>
    exact ⟨0, Subtype.ext (by simp)⟩
  | add y₁ y₂ h₁ h₂ =>
    rcases h₁ with ⟨z₁, hz₁⟩
    rcases h₂ with ⟨z₂, hz₂⟩
    refine ⟨z₁ + z₂, ?_⟩
    apply Subtype.ext
    have h1 := congrArg Subtype.val hz₁
    have h2 := congrArg Subtype.val hz₂
    simp_all [map_add]
  | single g c =>
    refine ⟨c ⊗ₜ[k] ⟨ρ g, ⟨MonoidAlgebra.single g 1, by simp⟩⟩, ?_⟩
    apply Subtype.ext
    rw [rangeBaseChangeAlgHom_tmul]
    simp [Representation.asAlgebraHom_single, Representation.baseChange_apply]

private lemma rangeBaseChangeAlgHom_injective (ρ : Representation k G V) :
    Function.Injective (rangeBaseChangeAlgHom K ρ) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro z hz
  let b := Module.Basis.ofVectorSpace k K
  let eA : K ⊗[k] AlgHom.range ρ.asAlgebraHom ≃ₗ[k]
      (Module.Basis.ofVectorSpaceIndex k K →₀ AlgHom.range ρ.asAlgebraHom) :=
    (TensorProduct.congr b.repr (LinearEquiv.refl k _)).trans
      (TensorProduct.finsuppScalarLeft k (AlgHom.range ρ.asAlgebraHom) _)
  let eV : K ⊗[k] V ≃ₗ[k] (Module.Basis.ofVectorSpaceIndex k K →₀ V) :=
    (TensorProduct.congr b.repr (LinearEquiv.refl k V)).trans
      (TensorProduct.finsuppScalarLeft k V _)
  have heval : ∀ (z' : K ⊗[k] AlgHom.range ρ.asAlgebraHom) (v : V),
      eV ((rangeBaseChangeAlgHom K ρ z').val (1 ⊗ₜ[k] v)) =
        (eA z').mapRange (fun a ↦ a.val v) (by simp) := by
    intro z' v
    induction z' using TensorProduct.inductionOn with
    | tmul c a =>
      rw [rangeBaseChangeAlgHom_tmul, LinearMap.smul_apply, LinearMap.baseChange_tmul,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      ext i
      simp [eV, eA]
    | add z₁ z₂ h₁ h₂ =>
      rw [map_add, Subalgebra.coe_add, LinearMap.add_apply, map_add, h₁, h₂, map_add,
        Finsupp.mapRange_add (by simp)]
  apply eA.injective
  rw [map_zero]
  apply Finsupp.ext
  intro i
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  have hzv : eV ((rangeBaseChangeAlgHom K ρ z).val (1 ⊗ₜ[k] v)) = 0 := by
    rw [hz, ZeroMemClass.coe_zero, LinearMap.zero_apply, map_zero]
  rw [heval z v] at hzv
  exact DFunLike.congr_fun hzv i

/-- Canonical `K`-algebra isomorphism identifying the base change of the enveloping image algebra
`K ⊗[k] AlgHom.range ρ.asAlgebraHom` with the image algebra of `ρ.baseChange K`. -/
noncomputable def rangeAsAlgebraHomBaseChangeEquiv (ρ : Representation k G V) :
    K ⊗[k] AlgHom.range ρ.asAlgebraHom ≃ₐ[K] AlgHom.range (ρ.baseChange K).asAlgebraHom :=
  AlgEquiv.ofBijective (rangeBaseChangeAlgHom K ρ)
    ⟨rangeBaseChangeAlgHom_injective K ρ, rangeBaseChangeAlgHom_surjective K ρ⟩

@[simp]
theorem rangeAsAlgebraHomBaseChangeEquiv_tmul (ρ : Representation k G V)
    (c : K) (a : AlgHom.range ρ.asAlgebraHom) :
    (rangeAsAlgebraHomBaseChangeEquiv K ρ (c ⊗ₜ[k] a)).val = c • a.val.baseChange K :=
  rangeBaseChangeAlgHom_tmul K ρ c a

/-- Characterization of semisimplicity of `ρ.baseChange K` directly in terms of the base-changed
ring `K ⊗[k] AlgHom.range ρ.asAlgebraHom`. -/
private lemma isSemisimpleRepresentation_baseChange_iff_isSemisimpleRing_tensor
    [FiniteDimensional k V] (ρ : Representation k G V) :
    (ρ.baseChange K).IsSemisimpleRepresentation ↔
      IsSemisimpleRing (K ⊗[k] AlgHom.range ρ.asAlgebraHom) := by
  rw [← isSemisimpleRing_range_asAlgebraHom_iff (ρ.baseChange K)]
  exact (rangeAsAlgebraHomBaseChangeEquiv K ρ).toRingEquiv.isSemisimpleRing_iff.symm

/-- Base-change descent of semisimplicity for finite-dimensional algebras: if `K ⊗[k] A` is a
semisimple ring for a field extension `K / k` and a finite-dimensional `k`-algebra `A`, then `A`
is a semisimple ring. -/
private theorem isSemisimpleRing_of_tensorProduct_field {A : Type*} [Ring A] [Algebra k A]
    [FiniteDimensional k A] (h : IsSemisimpleRing (K ⊗[k] A)) : IsSemisimpleRing A := by
  have : IsSemisimpleRing (K ⊗[k] A) := h
  have : IsArtinianRing A := isArtinian_of_tower k inferInstance
  have : Module.Finite K (K ⊗[k] A) := inferInstance
  have : IsArtinianRing (K ⊗[k] A) := isArtinian_of_tower K inferInstance
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson]
  have hJKA : Ring.jacobson (K ⊗[k] A) = ⊥ :=
    (IsArtinianRing.isSemisimpleRing_iff_jacobson (R := K ⊗[k] A)).mp h
  have hNil : IsNilpotent (Ring.jacobson A) := IsArtinianRing.isNilpotent_jacobson A
  let S : Submodule K (K ⊗[k] A) :=
    Submodule.span K {z : K ⊗[k] A | ∃ a ∈ Ring.jacobson A, z = 1 ⊗ₜ[k] a}
  have hmul_left : ∀ z₁ : K ⊗[k] A, ∀ z ∈ S, z₁ * z ∈ S := by
    intro z₁ z hz
    induction z₁ using TensorProduct.inductionOn with
    | tmul c₁ a₁ =>
      refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv ↦ by
        rw [mul_add]; exact S.add_mem hu hv) (fun r u _ hu ↦ by
        rw [mul_smul_comm]; exact S.smul_mem r hu) hz
      rintro _ ⟨a, ha, rfl⟩
      have h1 : (c₁ ⊗ₜ[k] a₁) * (1 ⊗ₜ[k] a) = c₁ • (1 ⊗ₜ[k] (a₁ * a)) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, TensorProduct.smul_tmul',
          smul_eq_mul, mul_one]
      rw [h1]
      exact S.smul_mem c₁ (Submodule.subset_span ⟨a₁ * a, Ideal.mul_mem_left _ a₁ ha, rfl⟩)
    | add a₁ a₂ ha₁ ha₂ => rw [add_mul]; exact S.add_mem ha₁ ha₂
  let J : Ideal (K ⊗[k] A) :=
    { carrier := S
      add_mem' := fun ha hb ↦ S.add_mem ha hb
      zero_mem' := S.zero_mem
      smul_mem' := fun c z hz ↦ hmul_left c z hz }
  have hJ_pow : ∀ n : ℕ, ∀ z ∈ J ^ n,
      z ∈ Submodule.span K {z' : K ⊗[k] A | ∃ a ∈ Ring.jacobson A ^ n, z' = 1 ⊗ₜ[k] a} := by
    intro n
    induction n with
    | zero =>
      intro z hz
      clear hz
      rw [Submodule.pow_zero, Ideal.one_eq_top]
      induction z using TensorProduct.inductionOn with
      | tmul c a =>
        have h1 : c ⊗ₜ[k] a = c • (1 ⊗ₜ[k] a) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [h1]
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨a, Submodule.mem_top, rfl⟩)
      | add z₁ z₂ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
    | succ n ih =>
      intro z hz
      rw [Submodule.pow_succ] at hz
      refine Submodule.mul_induction_on hz ?_ (fun z₁ z₂ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂)
      intro z₁ hz₁ z₂ hz₂
      have hz₁' := ih z₁ hz₁
      have hz₂' : z₂ ∈ S := hz₂
      refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv ↦ by
        rw [add_mul]; exact Submodule.add_mem _ hu hv) (fun r u _ hu ↦ by
        rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu) hz₁'
      rintro _ ⟨a, ha, rfl⟩
      refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv ↦ by
        rw [mul_add]; exact Submodule.add_mem _ hu hv) (fun r u _ hu ↦ by
        rw [mul_smul_comm]; exact Submodule.smul_mem _ r hu) hz₂'
      rintro _ ⟨b, hb, rfl⟩
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      refine Submodule.subset_span ⟨a * b, ?_, rfl⟩
      rw [Submodule.pow_succ]
      exact Submodule.mul_mem_mul ha hb
  have hJ_nil : IsNilpotent J := by
    obtain ⟨n, hn⟩ := hNil
    refine ⟨n, ?_⟩
    rw [Ideal.zero_eq_bot, eq_bot_iff]
    intro z hz
    have hz' := hJ_pow n z hz
    rw [hn, Ideal.zero_eq_bot] at hz'
    have hset : {z' : K ⊗[k] A | ∃ a ∈ (⊥ : Ideal A), z' = 1 ⊗ₜ[k] a} ⊆ {0} := by
      rintro _ ⟨a, ha, rfl⟩
      rw [Submodule.mem_bot] at ha
      simp [ha]
    have hle : Submodule.span K {z' : K ⊗[k] A | ∃ a ∈ (⊥ : Ideal A), z' = 1 ⊗ₜ[k] a} ≤ ⊥ :=
      (Submodule.span_mono hset).trans (by simp)
    exact hle hz'
  have hJ_le : J ≤ Ring.jacobson (K ⊗[k] A) := by
    rw [Ring.jacobson_eq_sInf_isMaximal]
    refine le_sInf ?_
    intro M hM z hz
    by_contra hzM
    have hsup : M ⊔ Ideal.span {z} = ⊤ := by
      by_contra hne
      have hEq : M = M ⊔ Ideal.span {z} := hM.eq_of_le hne le_sup_left
      have hz_in : z ∈ M ⊔ Ideal.span {z} :=
        (le_sup_right : Ideal.span {z} ≤ M ⊔ Ideal.span {z}) (Ideal.subset_span rfl)
      exact hzM (hEq.symm ▸ hz_in)
    have h1 : (1 : K ⊗[k] A) ∈ M ⊔ Ideal.span {z} := hsup ▸ Submodule.mem_top
    obtain ⟨m, hm, w, hw, hmw⟩ := Submodule.mem_sup.mp h1
    obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hyz : y * z ∈ J := J.mul_mem_left y hz
    obtain ⟨n, hn⟩ := hJ_nil
    have hnil_yz : IsNilpotent (y * z) := by
      refine ⟨n, ?_⟩
      have hpow : (y * z) ^ n ∈ J ^ n := Ideal.pow_mem_pow hyz n
      rw [hn, Ideal.zero_eq_bot, Submodule.mem_bot] at hpow
      exact hpow
    have hm_eq : m = 1 + -(y * z) := by
      have := eq_sub_of_add_eq hmw
      simpa [smul_eq_mul, sub_eq_add_neg] using this
    have hu : IsUnit m := hm_eq ▸ hnil_yz.neg.isUnit_one_add
    exact hM.ne_top (Ideal.eq_top_of_isUnit_mem M hm hu)
  rw [eq_bot_iff]
  intro a ha
  rw [Submodule.mem_bot]
  have h1 : (1 : K) ⊗ₜ[k] a ∈ J := Submodule.subset_span ⟨a, ha, rfl⟩
  have h2 : (1 : K) ⊗ₜ[k] a ∈ (⊥ : Ideal (K ⊗[k] A)) := hJKA ▸ hJ_le h1
  rw [Submodule.mem_bot] at h2
  have hinj : Function.Injective (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := A)) :=
    Algebra.TensorProduct.includeRight_injective (algebraMap k K).injective
  exact hinj (by simpa [Algebra.TensorProduct.includeRight_apply] using h2)

/-- Semisimplicity of finite-dimensional representations descends along arbitrary field extensions
in any characteristic. -/
private theorem isSemisimpleRepresentation_of_baseChange [FiniteDimensional k V]
    {ρ : Representation k G V} (h : (ρ.baseChange K).IsSemisimpleRepresentation) :
    ρ.IsSemisimpleRepresentation := by
  have hKA : IsSemisimpleRing (K ⊗[k] AlgHom.range ρ.asAlgebraHom) :=
    (isSemisimpleRepresentation_baseChange_iff_isSemisimpleRing_tensor K ρ).mp h
  have : FiniteDimensional k (AlgHom.range ρ.asAlgebraHom) :=
    Submodule.finiteDimensional_of_le (le_top : (AlgHom.range ρ.asAlgebraHom).toSubmodule ≤ ⊤)
  exact (isSemisimpleRing_range_asAlgebraHom_iff ρ).mp
    (isSemisimpleRing_of_tensorProduct_field K hKA)

/-- Over a perfect field, a finite-dimensional representation is semisimple if and only if its
base change to any extension field is semisimple. -/
theorem isSemisimpleRepresentation_baseChange_iff_of_perfectField [PerfectField k]
    [FiniteDimensional k V] (ρ : Representation k G V) :
    (ρ.baseChange K).IsSemisimpleRepresentation ↔ ρ.IsSemisimpleRepresentation :=
  ⟨isSemisimpleRepresentation_of_baseChange K, fun _ ↦ isSemisimpleRepresentation_baseChange K ρ⟩

/-- In characteristic zero, a finite-dimensional representation is semisimple if and only if its
base change to any extension field is semisimple. -/
theorem isSemisimpleRepresentation_baseChange_iff_of_charZero [CharZero k]
    [FiniteDimensional k V] (ρ : Representation k G V) :
    (ρ.baseChange K).IsSemisimpleRepresentation ↔ ρ.IsSemisimpleRepresentation :=
  isSemisimpleRepresentation_baseChange_iff_of_perfectField K ρ

end BaseChange

/-! ### Part 3: Chevalley's Theorem on Tensor Products -/

section Chevalley

section EquivHelpers

variable {k : Type u} {G : Type v} {V : Type w₁} {W : Type w₂}
variable [CommRing k] [Monoid G] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Transport a representation along a `k`-linear equivalence `e : V ≃ₗ[k] W`. -/
private def transportRepresentation (ρ : Representation k G V) (e : V ≃ₗ[k] W) :
    Representation k G W where
  toFun g := e.toLinearMap ∘ₗ ρ g ∘ₗ e.symm.toLinearMap
  map_one' := by ext y; simp
  map_mul' g₁ g₂ := by ext y; simp

/-- The representation equivalence witnessing `transportRepresentation ρ e`. -/
private def transportRepresentationEquiv (ρ : Representation k G V) (e : V ≃ₗ[k] W) :
    ρ.Equiv (transportRepresentation ρ e) where
  toLinearEquiv := e
  isIntertwining' g := by
    ext v
    simp [transportRepresentation]

/-- Canonical `K`-linear equivalence `K ⊗[k] (V₁ ⊗[k] V₂) ≃ₗ[K] (K ⊗[k] V₁) ⊗[K] (K ⊗[k] V₂)`
intertwining `(ρ₁.tprod ρ₂).baseChange K` with `(ρ₁.baseChange K).tprod (ρ₂.baseChange K)`. -/
noncomputable def tprodBaseChangeEquiv (K : Type w) [CommRing K] [Algebra k K]
    (ρ₁ : Representation k G V) (ρ₂ : Representation k G W) :
    ((ρ₁.tprod ρ₂).baseChange K).Equiv ((ρ₁.baseChange K).tprod (ρ₂.baseChange K)) where
  toLinearEquiv := TensorProduct.AlgebraTensorModule.distribBaseChange k K V W
  isIntertwining' g := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c vw =>
      induction vw using TensorProduct.inductionOn with
      | tmul v y =>
        simp [Representation.baseChange_apply, Representation.tprod_apply,
          LinearMap.baseChange_tmul, TensorProduct.map_tmul]
      | add y₁ y₂ h₁ h₂ =>
        dsimp only [LinearMap.comp_apply] at h₁ h₂ ⊢
        rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, h₁, h₂]
    | add z₁ z₂ h₁ h₂ =>
      dsimp only [LinearMap.comp_apply] at h₁ h₂ ⊢
      rw [map_add, map_add, map_add, map_add, h₁, h₂]

@[simp]
theorem tprodBaseChangeEquiv_tmul (K : Type w) [CommRing K] [Algebra k K]
    (ρ₁ : Representation k G V) (ρ₂ : Representation k G W) (c : K) (v : V) (y : W) :
    tprodBaseChangeEquiv K ρ₁ ρ₂ (c ⊗ₜ[k] (v ⊗ₜ[k] y)) = (c ⊗ₜ[k] v) ⊗ₜ[K] (1 ⊗ₜ[k] y) := by
  change TensorProduct.AlgebraTensorModule.distribBaseChange k K V W (c ⊗ₜ[k] (v ⊗ₜ[k] y)) = _
  simp

end EquivHelpers

/-- Chevalley's theorem over an algebraically closed field of characteristic zero: the tensor
product of two finite-dimensional semisimple representations of a group `G` is semisimple. -/
theorem isSemisimpleRepresentation_tprod_of_isAlgClosed_of_charZero
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {G : Type v} [Group G]
    {V₁ : Type w₁} {V₂ : Type w₂}
    [AddCommGroup V₁] [Module k V₁] [FiniteDimensional k V₁]
    [AddCommGroup V₂] [Module k V₂] [FiniteDimensional k V₂]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    (h₁ : ρ₁.IsSemisimpleRepresentation) (h₂ : ρ₂.IsSemisimpleRepresentation) :
    (ρ₁.tprod ρ₂).IsSemisimpleRepresentation := by
  let n₁ := Module.finrank k V₁
  let n₂ := Module.finrank k V₂
  let b₁ : Module.Basis (Fin n₁) k V₁ := Module.finBasis k V₁
  let b₂ : Module.Basis (Fin n₂) k V₂ := Module.finBasis k V₂
  let τ₁ : Representation k G (Fin n₁ → k) := transportRepresentation ρ₁ b₁.equivFun
  let τ₂ : Representation k G (Fin n₂ → k) := transportRepresentation ρ₂ b₂.equivFun
  let e₁ : ρ₁.Equiv τ₁ := transportRepresentationEquiv ρ₁ b₁.equivFun
  let e₂ : ρ₂.Equiv τ₂ := transportRepresentationEquiv ρ₂ b₂.equivFun
  have hτ₁ : τ₁.IsSemisimpleRepresentation := e₁.isSemisimpleRepresentation_iff.mp h₁
  have hτ₂ : τ₂.IsSemisimpleRepresentation := e₂.isSemisimpleRepresentation_iff.mp h₂
  let eSum : ((Fin n₁ → k) × (Fin n₂ → k)) ≃ₗ[k] (Fin (n₁ + n₂) → k) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin n₁) (Fin n₂) k k).symm.trans
      (LinearEquiv.funCongrLeft k k finSumFinEquiv.symm)
  let τ : Representation k G (Fin (n₁ + n₂) → k) := transportRepresentation (τ₁.prod τ₂) eSum
  let eτ : (τ₁.prod τ₂).Equiv τ := transportRepresentationEquiv (τ₁.prod τ₂) eSum
  have hτ : τ.IsSemisimpleRepresentation :=
    eτ.isSemisimpleRepresentation_iff.mp
      ((isSemisimpleRepresentation_prod_iff τ₁ τ₂).mpr ⟨hτ₁, hτ₂⟩)
  let H := algebraicEnvelope τ
  let _ : TauCeti.Comodule k H (Fin (n₁ + n₂) → k) := algebraicEnvelopeStandardComodule τ
  have hLR : TauCeti.Coalgebra.IsLinearlyReductive.{u, u, u} k H :=
    isLinearlyReductive_algebraicEnvelope_of_isSemisimple_of_charZero hτ
  have hstd : ofAlgebraicEnvelopeComodule τ (Fin (n₁ + n₂) → k) = τ :=
    ofAlgebraicEnvelopeComodule_standard τ
  let inlLin : (Fin n₁ → k) →ₗ[k] (Fin (n₁ + n₂) → k) := eSum.toLinearMap ∘ₗ LinearMap.inl k _ _
  let inrLin : (Fin n₂ → k) →ₗ[k] (Fin (n₁ + n₂) → k) := eSum.toLinearMap ∘ₗ LinearMap.inr k _ _
  have hinl_inj : Function.Injective inlLin :=
    eSum.injective.comp (fun _ _ h ↦ (Prod.mk.inj h).1)
  have hinr_inj : Function.Injective inrLin :=
    eSum.injective.comp (fun _ _ h ↦ (Prod.mk.inj h).2)
  have hinl_inter : ∀ g v,
      ofAlgebraicEnvelopeComodule τ (Fin (n₁ + n₂) → k) g (inlLin v) = inlLin (τ₁ g v) := by
    intro g v
    rw [hstd]
    change eSum ((τ₁.prod τ₂) g (eSum.symm (eSum (v, 0)))) = eSum (τ₁ g v, 0)
    rw [eSum.symm_apply_apply]
    change eSum (τ₁ g v, τ₂ g 0) = eSum (τ₁ g v, 0)
    simp
  have hinr_inter : ∀ g v,
      ofAlgebraicEnvelopeComodule τ (Fin (n₁ + n₂) → k) g (inrLin v) = inrLin (τ₂ g v) := by
    intro g v
    rw [hstd]
    change eSum ((τ₁.prod τ₂) g (eSum.symm (eSum (0, v)))) = eSum (0, τ₂ g v)
    rw [eSum.symm_apply_apply]
    change eSum (τ₁ g 0, τ₂ g v) = eSum (0, τ₂ g v)
    simp
  let R₁ : Subrepresentation (ofAlgebraicEnvelopeComodule τ (Fin (n₁ + n₂) → k)) :=
    { toSubmodule := LinearMap.range inlLin
      apply_mem_toSubmodule := by
        rintro g _ ⟨v, rfl⟩
        exact ⟨τ₁ g v, (hinl_inter g v).symm⟩ }
  let R₂ : Subrepresentation (ofAlgebraicEnvelopeComodule τ (Fin (n₁ + n₂) → k)) :=
    { toSubmodule := LinearMap.range inrLin
      apply_mem_toSubmodule := by
        rintro g _ ⟨v, rfl⟩
        exact ⟨τ₂ g v, (hinr_inter g v).symm⟩ }
  let S₁ : TauCeti.Subcomodule k H (Fin (n₁ + n₂) → k) :=
    (subcomoduleEquivSubrepresentation τ (Fin (n₁ + n₂) → k)).symm R₁
  let S₂ : TauCeti.Subcomodule k H (Fin (n₁ + n₂) → k) :=
    (subcomoduleEquivSubrepresentation τ (Fin (n₁ + n₂) → k)).symm R₂
  have hS₁_sub : S₁.toSubmodule = LinearMap.range inlLin :=
    subcomoduleEquivSubrepresentation_symm_toSubmodule τ (Fin (n₁ + n₂) → k) R₁
  have hS₂_sub : S₂.toSubmodule = LinearMap.range inrLin :=
    subcomoduleEquivSubrepresentation_symm_toSubmodule τ (Fin (n₁ + n₂) → k) R₂
  let _ : TauCeti.Comodule k H S₁ := TauCeti.Subcomodule.instComodule S₁
  let _ : TauCeti.Comodule k H S₂ := TauCeti.Subcomodule.instComodule S₂
  let _ : TauCeti.Comodule k H (S₁ ⊗[k] S₂) :=
    TauCeti.Comodule.tensor (R := k) (C := H) (M := S₁) (N := S₂)
  have hCR : TauCeti.Comodule.IsCompletelyReducible k H (S₁ ⊗[k] S₂) :=
    TauCeti.Coalgebra.IsLinearlyReductive.isCompletelyReducible hLR
  have hSS_ten :=
    (isCompletelyReducible_iff_isSemisimpleRepresentation_ofAlgebraicEnvelopeComodule
      τ (S₁ ⊗[k] S₂)).mp hCR
  rw [ofAlgebraicEnvelopeComodule_tensor τ S₁ S₂] at hSS_ten
  let eqS₁ : τ₁.Equiv (ofAlgebraicEnvelopeComodule τ S₁) :=
    { toLinearEquiv :=
        (LinearEquiv.ofInjective inlLin hinl_inj).trans (LinearEquiv.ofEq _ _ hS₁_sub.symm)
      isIntertwining' := fun g ↦ by
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change inlLin (τ₁ g v) = (ofAlgebraicEnvelopeComodule τ S₁ g
          ⟨inlLin v, (hS₁_sub.symm ▸ (⟨v, rfl⟩ : inlLin v ∈ inlLin.range) :
            inlLin v ∈ S₁.toSubmodule)⟩ : Fin (n₁ + n₂) → k)
        rw [ofAlgebraicEnvelopeComodule_apply, TauCeti.Subcomodule.coe_basePointsRepresentation,
          ← ofAlgebraicEnvelopeComodule_apply]
        exact (hinl_inter g v).symm }
  let eqS₂ : τ₂.Equiv (ofAlgebraicEnvelopeComodule τ S₂) :=
    { toLinearEquiv :=
        (LinearEquiv.ofInjective inrLin hinr_inj).trans (LinearEquiv.ofEq _ _ hS₂_sub.symm)
      isIntertwining' := fun g ↦ by
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change inrLin (τ₂ g v) = (ofAlgebraicEnvelopeComodule τ S₂ g
          ⟨inrLin v, (hS₂_sub.symm ▸ (⟨v, rfl⟩ : inrLin v ∈ inrLin.range) :
            inrLin v ∈ S₂.toSubmodule)⟩ : Fin (n₁ + n₂) → k)
        rw [ofAlgebraicEnvelopeComodule_apply, TauCeti.Subcomodule.coe_basePointsRepresentation,
          ← ofAlgebraicEnvelopeComodule_apply]
        exact (hinr_inter g v).symm }
  exact ((e₁.trans eqS₁).tprod (e₂.trans eqS₂)).isSemisimpleRepresentation_iff.mpr hSS_ten

/-- **Chevalley's theorem**: over any field of characteristic zero, the tensor product of two
finite-dimensional semisimple representations of an arbitrary group `G` is semisimple. -/
theorem isSemisimpleRepresentation_tprod_of_charZero
    {k : Type u} [Field k] [CharZero k]
    {G : Type v} [Group G]
    {V₁ : Type w₁} {V₂ : Type w₂}
    [AddCommGroup V₁] [Module k V₁] [FiniteDimensional k V₁]
    [AddCommGroup V₂] [Module k V₂] [FiniteDimensional k V₂]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    (h₁ : ρ₁.IsSemisimpleRepresentation) (h₂ : ρ₂.IsSemisimpleRepresentation) :
    (ρ₁.tprod ρ₂).IsSemisimpleRepresentation := by
  let K := AlgebraicClosure k
  have : ρ₁.IsSemisimpleRepresentation := h₁
  have : ρ₂.IsSemisimpleRepresentation := h₂
  have h₁K : (ρ₁.baseChange K).IsSemisimpleRepresentation :=
    isSemisimpleRepresentation_baseChange K ρ₁
  have h₂K : (ρ₂.baseChange K).IsSemisimpleRepresentation :=
    isSemisimpleRepresentation_baseChange K ρ₂
  have h12K := isSemisimpleRepresentation_tprod_of_isAlgClosed_of_charZero h₁K h₂K
  have hbc : ((ρ₁.tprod ρ₂).baseChange K).IsSemisimpleRepresentation :=
    (tprodBaseChangeEquiv K ρ₁ ρ₂).isSemisimpleRepresentation_iff.mpr h12K
  exact isSemisimpleRepresentation_of_baseChange K hbc

end Chevalley

/-! ### Part 4: Corollaries and Characteristic-Two Sharpness -/

section Corollaries

variable {k : Type u} {G : Type v}
variable [Field k] [CharZero k] [Group G]

/-- Representation equivalence `piTensorProduct ρ ≃ trivial k G k` for an empty index type. -/
private noncomputable def piTensorProductEmptyEquiv {ι : Type x} [IsEmpty ι]
    {V : ι → Type w} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i, Representation k G (V i)) :
    (Representation.piTensorProduct ρ).Equiv (Representation.trivial k G k) where
  toLinearEquiv := PiTensorProduct.isEmptyEquiv ι
  isIntertwining' g := by
    apply PiTensorProduct.ext
    ext m
    simp [Representation.piTensorProduct_apply, Representation.trivial_apply]

/-- Reindexing equivalence for indexed tensor products of representations. -/
private noncomputable def piTensorProductReindexEquivAux {ι κ : Type*}
    {V : κ → Type w} [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]
    (ρ : ∀ j, Representation k G (V j)) (α : ι ≃ κ) :
    (Representation.piTensorProduct fun i ↦ ρ (α i)).Equiv (Representation.piTensorProduct ρ) :=
  Representation.Equiv.symm
    { toLinearEquiv := PiTensorProduct.reindex k V α.symm
      isIntertwining' := fun g ↦ by
        apply PiTensorProduct.ext
        ext m
        simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap, Representation.piTensorProduct_apply,
          PiTensorProduct.map_tprod, PiTensorProduct.reindex_tprod, Equiv.symm_symm] }

private lemma fin_cons_update_succ {n : ℕ} {V : Fin (n + 1) → Type*}
    [DecidableEq (Fin n)] [DecidableEq (Fin (n + 1))]
    (v₀ : V 0) (m : ∀ i : Fin n, V i.succ) (i : Fin n) (x : V i.succ) :
    Fin.cons v₀ (Function.update m i x) = Function.update (Fin.cons v₀ m) i.succ x := by
  ext j
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · simp [Function.update, (Fin.succ_ne_zero i).symm]
  · by_cases h : j' = i
    · subst h; simp [Function.update]
    · simp [Function.update, h]

private lemma fin_cons_update_zero {n : ℕ} {V : Fin (n + 1) → Type*}
    [DecidableEq (Fin (n + 1))]
    (v₀ x : V 0) (m : ∀ i : Fin n, V i.succ) :
    Fin.cons x m = Function.update (Fin.cons v₀ m) 0 x := by
  ext j
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · simp [Function.update]
  · simp [Function.update]

/-- Splitting off the `0`-th factor of an indexed tensor product over `Fin (n + 1)`. -/
private noncomputable def piTensorProductConsEquiv {n : ℕ} {V : Fin (n + 1) → Type w}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i : Fin (n + 1), Representation k G (V i)) :
    ((ρ 0).tprod (Representation.piTensorProduct fun i : Fin n ↦ ρ i.succ)).Equiv
      (Representation.piTensorProduct ρ) := by
  let toFun : V 0 ⊗[k] (⨂[k] i : Fin n, V i.succ) →ₗ[k] ⨂[k] i : Fin (n + 1), V i :=
    TensorProduct.lift
      { toFun := fun v₀ ↦ PiTensorProduct.lift
          { toFun := fun m ↦ PiTensorProduct.tprod k (Fin.cons v₀ m)
            map_update_add' := fun m i x y ↦ by
              rw [fin_cons_update_succ, fin_cons_update_succ, fin_cons_update_succ,
                MultilinearMap.map_update_add]
            map_update_smul' := fun m i c x ↦ by
              rw [fin_cons_update_succ, fin_cons_update_succ, MultilinearMap.map_update_smul] }
        map_add' := fun x y ↦ by
          apply PiTensorProduct.ext; ext m
          simp only [LinearMap.compMultilinearMap_apply, LinearMap.add_apply,
            PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
          rw [fin_cons_update_zero x (x + y) m, fin_cons_update_zero x x m,
            fin_cons_update_zero x y m, MultilinearMap.map_update_add,
            Function.update_idem, Function.update_idem]
        map_smul' := fun c x ↦ by
          apply PiTensorProduct.ext; ext m
          simp only [LinearMap.compMultilinearMap_apply, LinearMap.smul_apply,
            RingHom.id_apply, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
          rw [fin_cons_update_zero x (c • x) m, fin_cons_update_zero x x m,
            MultilinearMap.map_update_smul, RingHom.id_apply, Function.update_idem] }
  let invFun : (⨂[k] i : Fin (n + 1), V i) →ₗ[k] V 0 ⊗[k] (⨂[k] i : Fin n, V i.succ) :=
    PiTensorProduct.lift
      { toFun := fun m ↦ m 0 ⊗ₜ[k] PiTensorProduct.tprod k (fun i : Fin n ↦ m i.succ)
        map_update_add' := fun m j x y ↦ by
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
          · simp [Function.update, TensorProduct.add_tmul]
          · have h0 : Function.update m i.succ (x + y) 0 = m 0 := by
              simp [Function.update, (Fin.succ_ne_zero i).symm]
            have h0x : Function.update m i.succ x 0 = m 0 := by
              simp [Function.update, (Fin.succ_ne_zero i).symm]
            have h0y : Function.update m i.succ y 0 = m 0 := by
              simp [Function.update, (Fin.succ_ne_zero i).symm]
            have hs : ∀ z : V i.succ, (fun l : Fin n ↦ Function.update m i.succ z l.succ) =
                Function.update (fun l : Fin n ↦ m l.succ) i z := by
              intro z; ext l; by_cases hl : l = i
              · subst hl; simp [Function.update]
              · simp [Function.update, hl]
            rw [h0, h0x, h0y, hs (x + y), hs x, hs y, MultilinearMap.map_update_add,
              TensorProduct.tmul_add]
        map_update_smul' := fun m j c x ↦ by
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
          · simp [Function.update, TensorProduct.smul_tmul']
          · have h0 : Function.update m i.succ (c • x) 0 = m 0 := by
              simp [Function.update, (Fin.succ_ne_zero i).symm]
            have h0x : Function.update m i.succ x 0 = m 0 := by
              simp [Function.update, (Fin.succ_ne_zero i).symm]
            have hs : ∀ z : V i.succ, (fun l : Fin n ↦ Function.update m i.succ z l.succ) =
                Function.update (fun l : Fin n ↦ m l.succ) i z := by
              intro z; ext l; by_cases hl : l = i
              · subst hl; simp [Function.update]
              · simp [Function.update, hl]
            rw [h0, h0x, hs (c • x), hs x, MultilinearMap.map_update_smul,
              TensorProduct.tmul_smul] }
  have hleft : ∀ z, invFun (toFun z) = z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul v₀ t =>
      induction t using PiTensorProduct.induction_on with
      | smul_tprod c m =>
        simp [toFun, invFun, map_smul, TensorProduct.tmul_smul]
      | add t₁ t₂ h₁ h₂ =>
        rw [TensorProduct.tmul_add, map_add, map_add, h₁, h₂]
    | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  have hright : ∀ z, toFun (invFun z) = z := by
    intro z
    induction z using PiTensorProduct.induction_on with
    | smul_tprod c m =>
      rw [map_smul, map_smul]
      congr 1
      have hinv : invFun (PiTensorProduct.tprod k m) =
          m 0 ⊗ₜ[k] PiTensorProduct.tprod k (fun i : Fin n ↦ m i.succ) :=
        PiTensorProduct.lift.tprod m
      rw [hinv]
      simp only [toFun, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
        PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
      exact congrArg (PiTensorProduct.tprod k) (Fin.cons_self_tail m)
    | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  refine
    { toLinearEquiv := LinearEquiv.ofLinearMap toFun invFun
        (LinearMap.ext hright) (LinearMap.ext hleft)
      isIntertwining' := fun g ↦ ?_ }
  apply TensorProduct.ext'
  intro v₀ t
  induction t using PiTensorProduct.induction_on with
  | smul_tprod c m =>
    simp only [LinearEquiv.toLinearMap_ofLinearMap, LinearMap.comp_apply,
      Representation.tprod_apply, TensorProduct.map_tmul, map_smul,
      Representation.piTensorProduct_apply, PiTensorProduct.map_tprod, toFun,
      TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, PiTensorProduct.lift.tprod,
      MultilinearMap.coe_mk]
    congr 1
    apply congrArg (PiTensorProduct.tprod k)
    ext j
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩ <;> simp
  | add t₁ t₂ h₁ h₂ =>
    dsimp only [LinearMap.comp_apply] at h₁ h₂ ⊢
    rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, h₁, h₂]

private theorem isSemisimpleRepresentation_piTensorProduct_fin_of_charZero :
    ∀ {n : ℕ} {V : Fin n → Type w} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
      [∀ i, FiniteDimensional k (V i)] (ρ : ∀ i : Fin n, Representation k G (V i)),
      (∀ i, (ρ i).IsSemisimpleRepresentation) →
      (Representation.piTensorProduct ρ).IsSemisimpleRepresentation
  | 0, V, _, _, _, ρ, _ =>
    (piTensorProductEmptyEquiv ρ).isSemisimpleRepresentation_iff.mpr inferInstance
  | n + 1, V, _, _, _, ρ, hρ => by
    have htail :
        (Representation.piTensorProduct fun i : Fin n ↦ ρ i.succ).IsSemisimpleRepresentation :=
      isSemisimpleRepresentation_piTensorProduct_fin_of_charZero (fun i : Fin n ↦ ρ i.succ)
        (fun i ↦ hρ i.succ)
    have hprod : ((ρ 0).tprod
        (Representation.piTensorProduct fun i : Fin n ↦ ρ i.succ)).IsSemisimpleRepresentation :=
      isSemisimpleRepresentation_tprod_of_charZero (hρ 0) htail
    exact (piTensorProductConsEquiv ρ).isSemisimpleRepresentation_iff.mp hprod

/-- Over a field of characteristic zero, any finite indexed tensor product of finite-dimensional
semisimple representations is semisimple. -/
theorem isSemisimpleRepresentation_piTensorProduct_of_charZero
    {ι : Type x} [Finite ι] {V : ι → Type w}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]
    (ρ : ∀ i, Representation k G (V i))
    (hρ : ∀ i, (ρ i).IsSemisimpleRepresentation) :
    (Representation.piTensorProduct ρ).IsSemisimpleRepresentation := by
  classical
  obtain ⟨n, ⟨α⟩⟩ := Finite.exists_equiv_fin ι
  have hfin :
      (Representation.piTensorProduct fun i : Fin n ↦ ρ (α.symm i)).IsSemisimpleRepresentation :=
    isSemisimpleRepresentation_piTensorProduct_fin_of_charZero
      (fun i : Fin n ↦ ρ (α.symm i)) (fun i ↦ hρ (α.symm i))
  exact (piTensorProductReindexEquivAux ρ α.symm).isSemisimpleRepresentation_iff.mp hfin

/-- Over a field of characteristic zero, every tensor power of a finite-dimensional semisimple
representation is semisimple. -/
theorem isSemisimpleRepresentation_tensorPower_of_charZero
    {V : Type w} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {ρ : Representation k G V} (hρ : ρ.IsSemisimpleRepresentation) (d : ℕ) :
    (ρ.tensorPower d).IsSemisimpleRepresentation := by
  let e : (Representation.piTensorProduct fun _ : Fin d ↦ ρ).Equiv (ρ.tensorPower d) :=
    { toLinearEquiv := LinearEquiv.refl k (⨂[k]^d V)
      isIntertwining' := fun g ↦ by
        rw [Representation.tensorPower_apply, Representation.piTensorProduct_apply]
        rfl }
  exact e.isSemisimpleRepresentation_iff.mp
    (isSemisimpleRepresentation_piTensorProduct_of_charZero (fun _ : Fin d ↦ ρ) (fun _ ↦ hρ))

/-- Over a field of characteristic zero, every exterior power of a finite-dimensional semisimple
representation is semisimple. -/
theorem isSemisimpleRepresentation_exteriorPower_of_charZero
    {V : Type w} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {ρ : Representation k G V} (hρ : ρ.IsSemisimpleRepresentation) (d : ℕ) :
    (ρ.exteriorPower d).IsSemisimpleRepresentation := by
  let q : (ρ.tensorPower d).IntertwiningMap (ρ.exteriorPower d) :=
    { toLinearMap := exteriorPower.fromTensorPower k V d
      isIntertwining' := fun g ↦ by
        rw [Representation.exteriorPower_apply, Representation.tensorPower_apply]
        exact (exteriorPower.map_comp_fromTensorPower (R := k) (n := d) (ρ g)).symm }
  have : (ρ.tensorPower d).IsSemisimpleRepresentation :=
    isSemisimpleRepresentation_tensorPower_of_charZero hρ d
  exact q.isSemisimpleRepresentation_of_surjective
    (exteriorPower.fromTensorPower_surjective (R := k) (M := V) (n := d))

/-- Over a field of characteristic zero, every exterior power of a finite-dimensional irreducible
representation is semisimple. -/
theorem isSemisimpleRepresentation_exteriorPower_of_isIrreducible_of_charZero
    {V : Type w} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {ρ : Representation k G V} (hρ : ρ.IsIrreducible) (d : ℕ) :
    (ρ.exteriorPower d).IsSemisimpleRepresentation := by
  have : ρ.IsIrreducible := hρ
  exact isSemisimpleRepresentation_exteriorPower_of_charZero inferInstance d

end Corollaries

section Sharpness

/-- The standard `2`-dimensional representation of `GL₂(𝔽₂)` on `Fin 2 → ZMod 2`. -/
def standardGL2ZMod2 : Representation (ZMod 2) (GL (Fin 2) (ZMod 2)) (Fin 2 → ZMod 2) where
  toFun g := Matrix.toLin' (g : Matrix (Fin 2) (Fin 2) (ZMod 2))
  map_one' := by ext v; simp
  map_mul' g₁ g₂ := by ext v; simp

@[simp]
theorem standardGL2ZMod2_apply (g : GL (Fin 2) (ZMod 2)) (v : Fin 2 → ZMod 2) :
    standardGL2ZMod2 g v = Matrix.mulVec (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) v := by
  rfl

/-- The coordinate-swap involution `σ = !![0, 1; 1, 0]` in `GL₂(𝔽₂)`. -/
private def swapGL2ZMod2 : GL (Fin 2) (ZMod 2) :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by decide, by decide⟩

/-- The lower-triangular shear `τ' = !![1, 0; 1, 1]` in `GL₂(𝔽₂)`. -/
private def lowerShearGL2ZMod2 : GL (Fin 2) (ZMod 2) :=
  ⟨!![1, 0; 1, 1], !![1, 0; 1, 1], by decide, by decide⟩

/-- The standard `2`-dimensional representation of `GL₂(𝔽₂)` is irreducible. -/
theorem isIrreducible_standardGL2ZMod2 : standardGL2ZMod2.IsIrreducible := by
  refine ⟨fun S ↦ ?_⟩
  rw [or_iff_not_imp_left]
  intro hS
  have hne : ∃ v ∈ S, v ≠ 0 := by
    by_contra h
    push Not at h
    apply hS
    ext v
    rw [Subrepresentation.toSubmodule_bot, Submodule.mem_bot]
    exact ⟨fun hv ↦ h v hv, fun hv ↦ hv ▸ S.toSubmodule.zero_mem⟩
  obtain ⟨v, hvS, hv0⟩ := hne
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have he0 : (![1, 0] : Fin 2 → ZMod 2) ∈ S := by
    have hv_cases : v = ![1, 0] ∨ v = ![0, 1] ∨ v = ![1, 1] := by
      rcases hz2 (v 0) with h0 | h0 <;> rcases hz2 (v 1) with h1 | h1
      · exfalso; apply hv0; ext i; fin_cases i <;> simp [h0, h1]
      · right; left; ext i; fin_cases i <;> simp [h0, h1]
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; right; ext i; fin_cases i <;> simp [h0, h1]
    rcases hv_cases with rfl | rfl | rfl
    · exact hvS
    · have h1 : standardGL2ZMod2 swapGL2ZMod2 ![0, 1] = ![1, 0] := by decide
      rw [← h1]
      exact S.apply_mem_toSubmodule swapGL2ZMod2 hvS
    · have h1 : standardGL2ZMod2 lowerShearGL2ZMod2 ![1, 1] = ![1, 0] := by decide
      rw [← h1]
      exact S.apply_mem_toSubmodule lowerShearGL2ZMod2 hvS
  have he1 : (![0, 1] : Fin 2 → ZMod 2) ∈ S := by
    have h1 : standardGL2ZMod2 swapGL2ZMod2 ![1, 0] = ![0, 1] := by decide
    rw [← h1]
    exact S.apply_mem_toSubmodule swapGL2ZMod2 he0
  ext y
  rw [Subrepresentation.toSubmodule_top]
  simp only [Submodule.mem_top, iff_true]
  have hy : y = y 0 • (![1, 0] : Fin 2 → ZMod 2) + y 1 • (![0, 1] : Fin 2 → ZMod 2) := by
    ext i; fin_cases i <;> simp
  rw [hy]
  exact S.toSubmodule.add_mem (S.toSubmodule.smul_mem (y 0) he0)
    (S.toSubmodule.smul_mem (y 1) he1)

/-- The standard `2`-dimensional representation of `GL₂(𝔽₂)` is semisimple. -/
theorem isSemisimpleRepresentation_standardGL2ZMod2 :
    standardGL2ZMod2.IsSemisimpleRepresentation := by
  have := isIrreducible_standardGL2ZMod2
  infer_instance

/-- Sharpness of characteristic zero in Chevalley's theorem: the tensor square of the irreducible
standard representation of `GL₂(𝔽₂)` over `𝔽₂` is not semisimple. -/
theorem not_isSemisimpleRepresentation_tprod_standardGL2ZMod2 :
    ¬ (standardGL2ZMod2.tprod standardGL2ZMod2).IsSemisimpleRepresentation := by
  let βBilin : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    LinearMap.mk₂ (ZMod 2) (fun v y ↦ v 0 * y 1)
      (fun _ _ _ ↦ add_mul _ _ _) (fun _ _ _ ↦ mul_assoc _ _ _)
      (fun _ _ _ ↦ mul_add _ _ _) (fun _ _ _ ↦ mul_left_comm _ _ _)
  let β : (Fin 2 → ZMod 2) ⊗[ZMod 2] (Fin 2 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    TensorProduct.lift βBilin
  let α : (Fin 2 → ZMod 2) ⊗[ZMod 2] (Fin 2 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    β + β ∘ₗ (standardGL2ZMod2.tprod standardGL2ZMod2) swapGL2ZMod2
  have hβ_tmul : ∀ v y, β (v ⊗ₜ[ZMod 2] y) = v 0 * y 1 := fun _ _ ↦ rfl
  have hα_tmul : ∀ v y, α (v ⊗ₜ[ZMod 2] y) = v 0 * y 1 + v 1 * y 0 := by
    intro v y
    change β (v ⊗ₜ y) + β ((standardGL2ZMod2 swapGL2ZMod2 v) ⊗ₜ
      (standardGL2ZMod2 swapGL2ZMod2 y)) = v 0 * y 1 + v 1 * y 0
    have hsw : ∀ u : Fin 2 → ZMod 2,
        standardGL2ZMod2 swapGL2ZMod2 u 0 = u 1 ∧ standardGL2ZMod2 swapGL2ZMod2 u 1 = u 0 := by
      intro u
      simp [standardGL2ZMod2, swapGL2ZMod2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hβ_tmul, hβ_tmul, (hsw v).1, (hsw y).2]
  have hα_inv : ∀ (g : GL (Fin 2) (ZMod 2)) (z : (Fin 2 → ZMod 2) ⊗[ZMod 2] (Fin 2 → ZMod 2)),
      α ((standardGL2ZMod2.tprod standardGL2ZMod2) g z) = α z := by
    intro g z
    have hdet : (g : Matrix (Fin 2) (Fin 2) (ZMod 2)).det = 1 := by
      have hu : g.det = 1 := Subsingleton.elim g.det 1
      exact congrArg Units.val hu
    rw [Matrix.det_fin_two] at hdet
    induction z using TensorProduct.inductionOn with
    | tmul v y =>
      rw [Representation.tprod_apply, TensorProduct.map_tmul, hα_tmul, hα_tmul]
      simp only [standardGL2ZMod2_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hchar : ∀ a : ZMod 2, a + a = 0 := by decide
      have hneg : ∀ a : ZMod 2, -a = a := by decide
      have hdet' : (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 *
          (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 +
          (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 *
          (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 = 1 := by
        simpa [sub_eq_add_neg, hneg] using hdet
      set a := (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0
      set b := (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1
      set c := (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0
      set d := (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1
      calc
        (a * v 0 + b * v 1) * (c * y 0 + d * y 1) +
            (c * v 0 + d * v 1) * (a * y 0 + b * y 1)
          = (a * c * (v 0 * y 0) + a * c * (v 0 * y 0)) +
              (b * d * (v 1 * y 1) + b * d * (v 1 * y 1)) +
              (a * d + b * c) * (v 0 * y 1 + v 1 * y 0) := by ring
        _ = 0 + 0 + 1 * (v 0 * y 1 + v 1 * y 0) := by rw [hchar, hchar, hdet']
        _ = v 0 * y 1 + v 1 * y 0 := by ring
    | add z₁ z₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, h₁, h₂]
  let S : Subrepresentation (standardGL2ZMod2.tprod standardGL2ZMod2) :=
    { toSubmodule := LinearMap.ker α
      apply_mem_toSubmodule := fun g z hz ↦ by
        rw [LinearMap.mem_ker] at hz ⊢
        rw [hα_inv g z, hz] }
  intro hSS
  obtain ⟨T, hT⟩ := hSS.exists_isCompl S
  have hmem : (![1, 0] : Fin 2 → ZMod 2) ⊗ₜ[ZMod 2] (![0, 1] : Fin 2 → ZMod 2) ∈
      S.toSubmodule ⊔ T.toSubmodule := by
    have hsup : S.toSubmodule ⊔ T.toSubmodule = ⊤ :=
      (Subrepresentation.isCompl_toSubmodule.mpr hT).sup_eq_top
    rw [hsup]
    exact Submodule.mem_top
  obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.mp hmem
  have hαt : α t = 1 := by
    have h1 : α (s + t) = 1 := by
      rw [hst, hα_tmul]
      decide
    rw [map_add, LinearMap.mem_ker.mp hs, zero_add] at h1
    exact h1
  have hfix : (standardGL2ZMod2.tprod standardGL2ZMod2) swapGL2ZMod2 t = t := by
    set d := (standardGL2ZMod2.tprod standardGL2ZMod2) swapGL2ZMod2 t - t
    have hdT : d ∈ T.toSubmodule :=
      T.toSubmodule.sub_mem (T.apply_mem_toSubmodule swapGL2ZMod2 ht) ht
    have hdS : d ∈ S.toSubmodule := by
      rw [LinearMap.mem_ker, map_sub, hα_inv swapGL2ZMod2 t, sub_self]
    have hd0 : d = 0 := by
      have hinf : S.toSubmodule ⊓ T.toSubmodule = ⊥ :=
        (Subrepresentation.isCompl_toSubmodule.mpr hT).inf_eq_bot
      have hbot : d ∈ (⊥ : Submodule (ZMod 2) _) := hinf ▸ ⟨hdS, hdT⟩
      exact (Submodule.mem_bot (R := ZMod 2)).mp hbot
    exact sub_eq_zero.mp hd0
  have hcontra : α t = 0 := by
    change β t + β ((standardGL2ZMod2.tprod standardGL2ZMod2) swapGL2ZMod2 t) = 0
    rw [hfix]
    have hchar : ∀ a : ZMod 2, a + a = 0 := by decide
    exact hchar (β t)
  rw [hαt] at hcontra
  exact one_ne_zero hcontra

end Sharpness

end Representation
