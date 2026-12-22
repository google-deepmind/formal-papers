/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.AlbertAlgebra.CompactHermitian
public import PaperLib.Algebra.Lie.Unitary
public import PaperLib.Geometry.Lie.SymmetricPair
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.RingTheory.IsTensorProduct
public import TauCeti.Algebra.AlbertAlgebra.Compact
public import TauCeti.Algebra.CayleyDickson.Quaternion
public import TauCeti.Algebra.Lie.Derivation.Basic
public import TauCeti.Algebra.Octonion.Simple
public import TauCeti.RepresentationTheory.SU2.StandardBasis

import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Algebra.Lie.BaseChange.Complex
import TauCeti.Algebra.Lie.BaseChange.Hom
import TauCeti.Algebra.Lie.InvariantForm.Positive
import TauCeti.Algebra.Lie.Killing.BaseChange
import TauCeti.Algebra.Lie.SkewAdjoint
import TauCeti.Algebra.Octonion.Derivation
import TauCeti.Data.Fin.Basic
import TauCeti.LinearAlgebra.BilinearForm.SkewAdjoint
import TauCeti.LinearAlgebra.Complex.RealForm

/-!
# Compact Real Forms of Complex Lie Algebras

Real forms, compact real Lie algebras, conjugate-linear Lie involutions, and concrete classical
and exceptional witnesses (`u(N)`, `su(N)`, `su(2)`, `G₂`, and `F₄`).

## Main declarations

* `LieAlgebra.isSimple_of_lieEquiv`, `LieAlgebra.IsRealForm`,
  `LieAlgebra.IsRealForm.lieEquiv`, `LieAlgebra.IsRealForm.finrank_eq`,
  `LieAlgebra.IsRealForm.isKilling_iff`, `LieAlgebra.IsRealForm.isSimple_of_isSimple_complex`.
* `LieAlgebra.IsCompactRealLieAlgebra`, `LieAlgebra.IsCompactRealForm`,
  `LieAlgebra.ConjLieInvolution`, `LieAlgebra.ConjLieInvolution.isRealForm_fixedRealSubalgebra`,
  `LieAlgebra.ConjLieInvolution.isSymmetricDecomposition_fixedRealSubalgebra`.
* `LieAlgebra.isCompactRealForm_unitary`, `LieAlgebra.suSl`, `LieAlgebra.suSlEquivSu`,
  `LieAlgebra.isCompactRealForm_suSl`, `LieAlgebra.killingForm_su_finTwo_self_neg`,
  `LieAlgebra.isCompactRealLieAlgebra_SU2`, `LieAlgebra.killingForm_SU2_self_neg`,
  `LieAlgebra.isCompactRealLieAlgebra_divisionOctonionReal`,
  `LieAlgebra.isCompactRealLieAlgebra_compactAlbertAlgebra`.

## References

* Kieran Calvert, Karmen Grizelj, Andrey Krutov, Pavle Pandžić, *Clifford algebras and
  Littlewood-Richardson coefficients*, arXiv:2411.11663 (2024) (source licensed under CC BY
  4.0).
-/

public section

open scoped TensorProduct

namespace LieAlgebra

section ScopedRealLieAlgebra

/-- Scoped real Lie algebra structure on `SpecialLinear.sl N ℂ`. -/
@[instance_reducible]
noncomputable scoped instance instLieAlgebraRealComplexSl (N : Type*) [Fintype N]
    [DecidableEq N] : LieAlgebra ℝ (SpecialLinear.sl N ℂ) where
  lie_smul r x y := by rw [← algebraMap_smul ℂ r y, lie_smul, algebraMap_smul]

end ScopedRealLieAlgebra

/-! ### 1. Real forms and simplicity transport -/

section RealForms

/-- Transporting `LieAlgebra.IsSimple` across a Lie algebra equivalence `L ≃ₗ⁅R⁆ M`. -/
theorem isSimple_of_lieEquiv {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing M] [LieAlgebra R M] (e : L ≃ₗ⁅R⁆ M) [IsSimple R L] : IsSimple R M := by
  refine ⟨fun J ↦ ?_, fun hab ↦ IsSimple.non_abelian (R := R) (L := L) ⟨fun x y ↦ ?_⟩⟩
  · let I : LieIdeal R L :=
      { toSubmodule := J.toSubmodule.comap e.toLinearMap
        lie_mem := fun {x y} hy ↦ by change e ⁅x, y⁆ ∈ J; rw [e.map_lie]; exact J.lie_mem hy }
    rcases IsSimple.eq_bot_or_eq_top I with hI | hI
    · left; refine eq_bot_iff.mpr fun y hy ↦ (LieSubmodule.mem_bot _).mpr ?_
      have hyI : e.symm y ∈ I := by change e (e.symm y) ∈ J; simpa using hy
      rw [hI, LieSubmodule.mem_bot] at hyI; simpa using congrArg e hyI
    · right; refine eq_top_iff.mpr fun y _ ↦ ?_
      have hyI : e.symm y ∈ I := hI ▸ trivial
      change e (e.symm y) ∈ J at hyI; simpa using hyI
  · exact e.injective (by simpa [e.map_lie] using hab.trivial (e x) (e y))

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [LieAlgebra ℂ L] [IsScalarTower ℝ ℂ L]

/-- A real Lie subalgebra `k ≤ L` of a complex Lie algebra `L` is a **real form** of `L` if the
inclusion `k →ₗ[ℝ] L` exhibits `L` as the complexification `ℂ ⊗[ℝ] k` (`IsBaseChange ℂ`). -/
def IsRealForm (k : LieSubalgebra ℝ L) : Prop :=
  IsBaseChange ℂ k.toSubmodule.subtype

/-- Definitional characterization of `LieAlgebra.IsRealForm`. -/
theorem isRealForm_def {k : LieSubalgebra ℝ L} :
    IsRealForm k ↔ IsBaseChange ℂ k.toSubmodule.subtype := Iff.rfl

/-- `k` is a real form of `L` iff every `x : L` decomposes uniquely as `x₁ + i • x₂`
with `x₁, x₂ ∈ k`. -/
@[simp, grind =]
theorem isRealForm_iff {k : LieSubalgebra ℝ L} :
    IsRealForm k ↔ ∀ x : L, ∃! p : k × k, (p.1 : L) + Complex.I • (p.2 : L) = x :=
  LinearMap.isBaseChange_complex_iff k.toSubmodule.subtype

/-- `k` is a real form of `L` iff `k` and `i • k` are complementary real subspaces of `L`. -/
theorem isRealForm_iff_isCompl {k : LieSubalgebra ℝ L} :
    IsRealForm k ↔
      IsCompl k.toSubmodule (k.toSubmodule.map (DistribSMul.toLinearMap ℝ L Complex.I)) := by
  rw [isRealForm_iff]; refine ⟨fun h ↦ ?_, fun hcompl x ↦ ?_⟩
  · rw [isCompl_iff, disjoint_iff, codisjoint_iff, Submodule.eq_bot_iff, eq_top_iff]
    refine ⟨fun x ⟨hxk, y, hyk, hyx⟩ ↦ ?_, fun x _ ↦ ?_⟩
    · simp only [DistribSMul.toLinearMap_apply] at hyx
      have h0 : (⟨x, hxk⟩ : k).val + Complex.I • (⟨-y, k.neg_mem hyk⟩ : k).val = 0 := by
        change x + Complex.I • (-y) = 0; rw [smul_neg, hyx, add_neg_cancel]
      exact congrArg (fun p : k × k ↦ (p.1 : L))
        ((h 0).unique (y₁ := (⟨x, hxk⟩, ⟨-y, k.neg_mem hyk⟩)) (y₂ := (0, 0)) h0 (by simp))
    · obtain ⟨⟨u, v⟩, huv, -⟩ := h x
      exact huv ▸ Submodule.add_mem_sup u.property ⟨v.val, v.property, rfl⟩
  · have hmem : x ∈ k.toSubmodule ⊔
        k.toSubmodule.map (DistribSMul.toLinearMap ℝ L Complex.I) :=
      hcompl.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨u, hu, _, ⟨v, hv, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hmem
    refine ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl, fun ⟨u', v'⟩ huv' ↦ ?_⟩
    simp only [DistribSMul.toLinearMap_apply] at huv'
    have hdiff : u'.val - u = Complex.I • (v - v'.val) := by
      rw [smul_sub]; linear_combination (norm := module) huv'
    have hu_eq : u'.val = u := sub_eq_zero.mp <| (Submodule.mem_bot ℝ).mp <|
      hcompl.inf_eq_bot ▸ ⟨k.sub_mem u'.property hu, hdiff ▸ ⟨v -
          v'.val, k.sub_mem hv v'.property, rfl⟩⟩
    have hv_eq : v'.val = v := by
      have hI0 : Complex.I • (v - v'.val) = 0 := by rw [← hdiff, hu_eq, sub_self]
      have hI := congrArg (fun z : L ↦ -Complex.I • z) hI0
      simp only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, smul_zero] at hI
      exact (sub_eq_zero.mp hI).symm
    exact Prod.ext (Subtype.ext hu_eq) (Subtype.ext hv_eq)

/-- The canonical complex Lie algebra isomorphism `ℂ ⊗[ℝ] k ≃ₗ⁅ℂ⁆ L` induced by a real form
`k ≤ L`. -/
noncomputable def IsRealForm.lieEquiv {k : LieSubalgebra ℝ L} (hk : IsRealForm k) :
    ℂ ⊗[ℝ] k ≃ₗ⁅ℂ⁆ L :=
  IsBaseChange.lieEquiv (f := k.incl) hk

/-- Evaluation of `IsRealForm.lieEquiv` on a pure tensor `c ⊗ₜ x`. -/
@[simp] theorem IsRealForm.lieEquiv_tmul {k : LieSubalgebra ℝ L} (hk : IsRealForm k) (c : ℂ)
    (x : k) : hk.lieEquiv (c ⊗ₜ[ℝ] x) = c • (x : L) :=
  IsBaseChange.lieEquiv_tmul (f := k.incl) hk c x

/-- The inverse of `IsRealForm.lieEquiv` sends an element `x ∈ k` to `1 ⊗ₜ x`. -/
@[simp] theorem IsRealForm.lieEquiv_symm_coe {k : LieSubalgebra ℝ L} (hk : IsRealForm k)
    (x : k) : hk.lieEquiv.symm (x : L) = 1 ⊗ₜ[ℝ] x :=
  IsBaseChange.lieEquiv_symm_apply (f := k.incl) hk x

/-- A real form `k` of `L` has real dimension equal to the complex dimension of `L`. -/
theorem IsRealForm.finrank_eq {k : LieSubalgebra ℝ L} (hk : IsRealForm k) :
    Module.finrank ℝ k = Module.finrank ℂ L := by
  rw [← hk.lieEquiv.toLinearEquiv.finrank_eq]
  exact (Module.finrank_baseChange (R := ℂ) (S := ℝ) (M' := k)).symm

/-- A real form `k` of `L` has nondegenerate real Killing form iff `L` has nondegenerate complex
Killing form. -/
theorem IsRealForm.isKilling_iff {k : LieSubalgebra ℝ L} [Module.Free ℝ k] (hk : IsRealForm k) :
    IsKilling ℝ k ↔ IsKilling ℂ L := by
  rw [← TauCeti.isKilling_baseChange_iff ℝ ℂ k]
  exact ⟨fun _ ↦ LieAlgebra.isKilling_of_equiv hk.lieEquiv,
    fun _ ↦ LieAlgebra.isKilling_of_equiv hk.lieEquiv.symm⟩

/-- A real form `k` of a simple complex Lie algebra `L` is a simple real Lie algebra. -/
theorem IsRealForm.isSimple_of_isSimple_complex {k : LieSubalgebra ℝ L} (hk : IsRealForm k)
    [IsSimple ℂ L] : IsSimple ℝ k := by
  have _ : IsSimple ℂ (ℂ ⊗[ℝ] k) := isSimple_of_lieEquiv hk.lieEquiv.symm
  refine ⟨fun I ↦ ?_, fun hab ↦ IsSimple.non_abelian (R := ℂ) (L := ℂ ⊗[ℝ] k) ⟨fun x y ↦ ?_⟩⟩
  · rcases IsSimple.eq_bot_or_eq_top (I.baseChange ℂ) with hbot | htop
    · left; refine eq_bot_iff.mpr fun x hx ↦ (LieSubmodule.mem_bot _).mpr ?_
      have hxC : (1 : ℂ) ⊗ₜ[ℝ] x ∈ I.baseChange ℂ := LieSubmodule.tmul_mem_baseChange_of_mem 1 hx
      rw [hbot, LieSubmodule.mem_bot] at hxC; simpa using congrArg (TauCeti.realPart k) hxC
    · right; refine eq_top_iff.mpr fun x _ ↦ ?_
      have hxspan : (1 : ℂ) ⊗ₜ[ℝ] x ∈
          Submodule.span ℂ ((I : Submodule ℝ k).map (TensorProduct.mk ℝ ℂ k 1)) :=
        (LieSubmodule.mem_baseChange_iff (A := ℂ) (N := I)).mp (htop ▸ trivial)
      have hspanR : ∀ v ∈ Submodule.span ℂ
          ((I : Submodule ℝ k).map (TensorProduct.mk ℝ ℂ k 1)),
          TauCeti.realPart k v ∈ I ∧ TauCeti.imaginaryPart k v ∈ I := fun v hv ↦ by
        induction hv using Submodule.span_induction with
        | mem _ hz => obtain ⟨y, hy, rfl⟩ := hz; exact ⟨by simpa using hy, by simp⟩
        | zero => simp
        | add _ _ _ _ hu₁ hu₂ =>
            exact ⟨by rw [map_add]; exact I.add_mem hu₁.1 hu₂.1,
              by rw [map_add]; exact I.add_mem hu₁.2 hu₂.2⟩
        | smul d _ _ hu =>
            rw [TauCeti.realPart_smul, TauCeti.imaginaryPart_smul]
            exact ⟨I.sub_mem (I.smul_mem _ hu.1) (I.smul_mem _ hu.2),
              I.add_mem (I.smul_mem _ hu.2) (I.smul_mem _ hu.1)⟩
      simpa using (hspanR ((1 : ℂ) ⊗ₜ[ℝ] x) hxspan).1
  · induction x using TensorProduct.inductionOn with
    | tmul a u =>
        induction y using TensorProduct.inductionOn with
        | tmul b v =>
            rw [LieAlgebra.ExtendScalars.bracket_tmul, hab.trivial u v, TensorProduct.tmul_zero]
        | add _ _ hy₁ hy₂ => rw [lie_add, hy₁, hy₂, add_zero]
    | add _ _ hx₁ hx₂ => rw [add_lie, hx₁, hx₂, add_zero]

end RealForms

/-! ### 2. Compact real Lie algebras and compact real forms -/

section CompactRealLieAlgebras

/-- A real Lie algebra `k` is a **compact real Lie algebra** (compact reductive type) if it
admits a symmetric positive-definite `ad`-invariant real bilinear form. -/
def IsCompactRealLieAlgebra (k : Type*) [LieRing k] [LieAlgebra ℝ k] : Prop :=
  ∃ B : LinearMap.BilinForm ℝ k, B.IsSymm ∧ B.toQuadraticMap.PosDef ∧ B.lieInvariant k

/-- Definitional characterization of `LieAlgebra.IsCompactRealLieAlgebra`. -/
theorem isCompactRealLieAlgebra_iff {k : Type*} [LieRing k] [LieAlgebra ℝ k] :
    IsCompactRealLieAlgebra k ↔
      ∃ B : LinearMap.BilinForm ℝ k, B.IsSymm ∧ B.toQuadraticMap.PosDef ∧ B.lieInvariant k :=
  Iff.rfl

/-- Transport of `IsCompactRealLieAlgebra` across a real Lie algebra equivalence. -/
theorem isCompactRealLieAlgebra_of_lieEquiv {k₁ k₂ : Type*} [LieRing k₁] [LieAlgebra ℝ k₁]
    [LieRing k₂] [LieAlgebra ℝ k₂] (e : k₁ ≃ₗ⁅ℝ⁆ k₂) (hk : IsCompactRealLieAlgebra k₁) :
    IsCompactRealLieAlgebra k₂ := by
  obtain ⟨B, hsymm, hpos, hinv⟩ := hk
  refine ⟨B.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap, hsymm.compl₁₂ e.symm.toLinearMap,
    B.posDef_toQuadraticMap_compl₁₂ hpos e.symm.toLinearMap e.symm.injective, fun x y z ↦ ?_⟩
  simp only [LinearMap.compl₁₂_apply]
  change B (e.symm ⁅x, y⁆) (e.symm z) = -B (e.symm y) (e.symm ⁅x, z⁆)
  rw [LieEquiv.map_lie, LieEquiv.map_lie]; exact hinv (e.symm x) (e.symm y) (e.symm z)

/-- A finite-dimensional compact real Lie algebra is reductive (`HasCentralRadical`). -/
theorem IsCompactRealLieAlgebra.hasCentralRadical {k : Type*} [LieRing k] [LieAlgebra ℝ k]
    [FiniteDimensional ℝ k] (hk : IsCompactRealLieAlgebra k) : HasCentralRadical ℝ k :=
  let ⟨B, hsymm, hpos, hinv⟩ := hk
  LinearMap.BilinForm.hasCentralRadical_of_anisotropic B hsymm.isRefl hpos.anisotropic hinv

/-- In a finite-dimensional compact real Lie algebra, `center` and `derivedSeries 1` are
complementary ideals. -/
theorem IsCompactRealLieAlgebra.isCompl_center_derivedSeries_one {k : Type*} [LieRing k]
    [LieAlgebra ℝ k] [FiniteDimensional ℝ k] (hk : IsCompactRealLieAlgebra k) :
    IsCompl (center ℝ k) (derivedSeries ℝ k 1) :=
  let ⟨B, hsymm, hpos, hinv⟩ := hk
  LinearMap.BilinForm.isCompl_center_derivedSeries_one_of_anisotropic B hsymm.isRefl
    hpos.anisotropic hinv

/-- The derived ideal of a finite-dimensional compact real Lie algebra is semisimple. -/
theorem IsCompactRealLieAlgebra.isSemisimple_derivedSeries_one {k : Type*} [LieRing k]
    [LieAlgebra ℝ k] [FiniteDimensional ℝ k] (hk : IsCompactRealLieAlgebra k) :
    IsSemisimple ℝ (derivedSeries ℝ k 1) :=
  let ⟨B, hsymm, hpos, hinv⟩ := hk
  LinearMap.BilinForm.isSemisimple_derivedSeries_one_of_anisotropic B hsymm.isRefl
    hpos.anisotropic hinv

/-- The Killing form of a finite-dimensional compact real Lie algebra is nonpositive. -/
theorem IsCompactRealLieAlgebra.killingForm_self_nonpos {k : Type*} [LieRing k] [LieAlgebra ℝ k]
    [FiniteDimensional ℝ k] (hk : IsCompactRealLieAlgebra k) (x : k) :
    killingForm ℝ k x x ≤ 0 :=
  let ⟨B, hsymm, hpos, hinv⟩ := hk
  LinearMap.BilinForm.killingForm_self_nonpos_of_posDef B hsymm hpos hinv x

/-- The diagonal of the Killing form of a finite-dimensional compact real Lie algebra vanishes
precisely on its centre. -/
theorem IsCompactRealLieAlgebra.killingForm_self_eq_zero_iff {k : Type*} [LieRing k]
    [LieAlgebra ℝ k] [FiniteDimensional ℝ k] (hk : IsCompactRealLieAlgebra k) (x : k) :
    killingForm ℝ k x x = 0 ↔ x ∈ center ℝ k :=
  let ⟨B, hsymm, hpos, hinv⟩ := hk
  LinearMap.BilinForm.killingForm_self_eq_zero_iff_of_posDef B hsymm hpos hinv x

/-- On a finite-dimensional semisimple compact real Lie algebra, the Killing form is strictly
negative definite. -/
theorem IsCompactRealLieAlgebra.killingForm_self_neg {k : Type*} [LieRing k] [LieAlgebra ℝ k]
    [FiniteDimensional ℝ k] (hk : IsCompactRealLieAlgebra k) [IsSemisimple ℝ k] {x : k}
    (hx : x ≠ 0) : killingForm ℝ k x x < 0 := by
  obtain ⟨B, hsymm, hpos, hinv⟩ := hk
  refine LinearMap.BilinForm.killingForm_self_neg_of_posDef_of_notMem_center
    B hsymm hpos hinv x ?_
  rw [center_eq_bot]; simpa [LieSubmodule.mem_bot] using hx

/-- Any real Lie algebra with strictly negative-definite Killing form is a compact real Lie
algebra. -/
theorem isCompactRealLieAlgebra_of_killingForm_negDef {k : Type*} [LieRing k] [LieAlgebra ℝ k]
    (hneg : ∀ x : k, x ≠ 0 → killingForm ℝ k x x < 0) :
    IsCompactRealLieAlgebra k := by
  refine ⟨-killingForm ℝ k, LinearMap.BilinForm.isSymm_iff.mpr ⟨fun _ _ ↦ by
    simp [LieModule.traceForm_comm]⟩, (LinearMap.BilinForm.posDef_toQuadraticMap_iff _).mpr
    fun x hx ↦ by simpa using neg_pos.mpr (hneg x hx), fun x y z ↦ ?_⟩
  simp only [LinearMap.neg_apply]; rw [LieModule.traceForm_apply_lie_apply', neg_neg]

/-- A real Lie subalgebra `k ≤ L` of a complex Lie algebra `L` is a **compact real form** if it
is both a real form of `L` and a compact real Lie algebra. -/
def IsCompactRealForm {L : Type*} [LieRing L] [LieAlgebra ℝ L] [LieAlgebra ℂ L]
    [IsScalarTower ℝ ℂ L] (k : LieSubalgebra ℝ L) : Prop :=
  IsRealForm k ∧ IsCompactRealLieAlgebra k

/-- Characterization of `LieAlgebra.IsCompactRealForm`. -/
@[simp, grind =]
theorem isCompactRealForm_iff {L : Type*} [LieRing L] [LieAlgebra ℝ L] [LieAlgebra ℂ L]
    [IsScalarTower ℝ ℂ L] {k : LieSubalgebra ℝ L} :
    IsCompactRealForm k ↔ IsRealForm k ∧ IsCompactRealLieAlgebra k := Iff.rfl

/-- Every compact real form is a real form. -/
theorem IsCompactRealForm.isRealForm {L : Type*} [LieRing L] [LieAlgebra ℝ L] [LieAlgebra ℂ L]
    [IsScalarTower ℝ ℂ L] {k : LieSubalgebra ℝ L} (hk : IsCompactRealForm k) :
    IsRealForm k := hk.1

/-- Every compact real form is a compact real Lie algebra. -/
theorem IsCompactRealForm.isCompactRealLieAlgebra {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [LieAlgebra ℂ L] [IsScalarTower ℝ ℂ L] {k : LieSubalgebra ℝ L} (hk : IsCompactRealForm k) :
    IsCompactRealLieAlgebra k := hk.2

end CompactRealLieAlgebras

/-! ### 3. Conjugate-linear involutions and fixed real forms -/

section ConjInvolution

/-- A **conjugate-linear involutive Lie automorphism** of a complex Lie algebra `L` is an
involutive `starRingEnd ℂ`-semilinear bijection preserving the Lie bracket. -/
@[ext]
structure ConjLieInvolution (L : Type*) [LieRing L] [LieAlgebra ℂ L] where
  /-- Underlying conjugate-linear endomorphism. -/
  toLinearMap : L →ₛₗ[starRingEnd ℂ] L
  /-- Bracket preservation. -/
  map_lie' : ∀ x y : L, toLinearMap ⁅x, y⁆ = ⁅toLinearMap x, toLinearMap y⁆
  /-- Involutivity `θ (θ x) = x`. -/
  involutive' : Function.Involutive toLinearMap

namespace ConjLieInvolution

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

instance : FunLike (ConjLieInvolution L) L L where
  coe θ := θ.toLinearMap
  coe_injective _ _ h := by ext x; exact congrFun h x

/-- Evaluation of `θ` via its underlying conjugate-linear map. -/
@[simp] theorem apply_toLinearMap (θ : ConjLieInvolution L) (x : L) :
    θ.toLinearMap x = θ x := by rfl

/-- `ConjLieInvolution` preserves addition. -/
@[simp] theorem map_add (θ : ConjLieInvolution L) (x y : L) : θ (x + y) = θ x + θ y :=
  θ.toLinearMap.map_add x y

/-- `ConjLieInvolution` preserves negation. -/
@[simp] theorem map_neg (θ : ConjLieInvolution L) (x : L) : θ (-x) = -θ x :=
  θ.toLinearMap.map_neg x

/-- `ConjLieInvolution` maps zero to zero. -/
@[simp] theorem map_zero (θ : ConjLieInvolution L) : θ 0 = 0 := θ.toLinearMap.map_zero

/-- `ConjLieInvolution` is conjugate-linear (`star c • θ x`). -/
@[simp] theorem map_smul (θ : ConjLieInvolution L) (c : ℂ) (x : L) :
    θ (c • x) = star c • θ x := θ.toLinearMap.map_smulₛₗ c x

/-- `ConjLieInvolution` preserves finite sums. -/
@[simp] theorem map_sum {ι : Type*} (θ : ConjLieInvolution L) (s : Finset ι) (f : ι → L) :
    θ (∑ i ∈ s, f i) = ∑ i ∈ s, θ (f i) := _root_.map_sum θ.toLinearMap f s

/-- `ConjLieInvolution` preserves the Lie bracket. -/
@[simp] theorem map_lie (θ : ConjLieInvolution L) (x y : L) : θ ⁅x, y⁆ = ⁅θ x, θ y⁆ :=
  θ.map_lie' x y

/-- `ConjLieInvolution` is involutive. -/
theorem involutive (θ : ConjLieInvolution L) : Function.Involutive θ := θ.involutive'

/-- Applying `θ` twice recovers the input. -/
@[simp] theorem apply_apply (θ : ConjLieInvolution L) (x : L) : θ (θ x) = x := θ.involutive' x

/-- Every conjugate-linear involutive Lie automorphism is bijective. -/
theorem bijective (θ : ConjLieInvolution L) : Function.Bijective θ := θ.involutive.bijective

section RealStructure

variable [LieAlgebra ℝ L] [IsScalarTower ℝ ℂ L]

/-- `ConjLieInvolution` commutes with real scalar multiplication. -/
@[simp] theorem map_real_smul (θ : ConjLieInvolution L) (r : ℝ) (x : L) :
    θ (r • x) = r • θ x := by
  rw [← algebraMap_smul ℂ r x, map_smul, Complex.coe_algebraMap, Complex.star_def,
    Complex.conj_ofReal, ← Complex.coe_algebraMap, algebraMap_smul]

/-- View a conjugate-linear involutive Lie automorphism as an `ℝ`-Lie algebra automorphism. -/
def toRealLieEquiv (θ : ConjLieInvolution L) : L ≃ₗ⁅ℝ⁆ L where
  toFun := θ
  invFun := θ
  left_inv := θ.involutive
  right_inv := θ.involutive
  map_add' := θ.map_add
  map_smul' r x := θ.map_real_smul r x
  map_lie' {x y} := θ.map_lie x y

/-- Underlying function of `ConjLieInvolution.toRealLieEquiv`. -/
@[simp, grind =]
theorem coe_toRealLieEquiv (θ : ConjLieInvolution L) : (θ.toRealLieEquiv : L → L) = θ := by rfl

/-- `ConjLieInvolution.toRealLieEquiv` is involutive in the sense of `LieEquiv.IsInvolutive`. -/
theorem isInvolutive_toRealLieEquiv (θ : ConjLieInvolution L) : θ.toRealLieEquiv.IsInvolutive :=
  θ.involutive

/-- The fixed real Lie subalgebra `{x : L | θ x = x}` of `θ`. -/
def fixedRealSubalgebra (θ : ConjLieInvolution L) : LieSubalgebra ℝ L where
  carrier := {x : L | θ x = x}
  zero_mem' := θ.map_zero
  add_mem' {x y} hx hy := by
    change θ (x + y) = x + y; rw [θ.map_add, show θ x = x from hx, show θ y = y from hy]
  smul_mem' r {x} hx := by
    change θ (r • x) = r • x; rw [θ.map_real_smul, show θ x = x from hx]
  lie_mem' {x y} hx hy := by
    change θ ⁅x, y⁆ = ⁅x, y⁆; rw [θ.map_lie, show θ x = x from hx, show θ y = y from hy]

/-- Definitional carrier of `ConjLieInvolution.fixedRealSubalgebra`. -/
theorem fixedRealSubalgebra_def (θ : ConjLieInvolution L) :
    (θ.fixedRealSubalgebra : Set L) = {x : L | θ x = x} := by rfl

/-- Membership in `θ.fixedRealSubalgebra` is equivalent to `θ x = x`. -/
@[simp, grind =] theorem mem_fixedRealSubalgebra_iff (θ : ConjLieInvolution L) {x : L} :
    x ∈ θ.fixedRealSubalgebra ↔ θ x = x := Iff.rfl

/-- The anti-fixed real submodule `{x : L | θ x = -x}` of `θ`. -/
def antiFixedRealSubmodule (θ : ConjLieInvolution L) : Submodule ℝ L where
  carrier := {x : L | θ x = -x}
  zero_mem' := by change θ 0 = -0; rw [θ.map_zero, neg_zero]
  add_mem' {x y} hx hy := by
    change θ (x + y) = -(x + y); rw [θ.map_add, show θ x = -x from hx, show θ y = -y from hy]
    abel
  smul_mem' r {x} hx := by
    change θ (r • x) = -(r • x); rw [θ.map_real_smul, show θ x = -x from hx, smul_neg]

/-- Definitional carrier of `ConjLieInvolution.antiFixedRealSubmodule`. -/
theorem antiFixedRealSubmodule_def (θ : ConjLieInvolution L) :
    (θ.antiFixedRealSubmodule : Set L) = {x : L | θ x = -x} := by rfl

/-- Membership in `θ.antiFixedRealSubmodule` is equivalent to `θ x = -x`. -/
@[simp, grind =] theorem mem_antiFixedRealSubmodule_iff (θ : ConjLieInvolution L) {x : L} :
    x ∈ θ.antiFixedRealSubmodule ↔ θ x = -x := Iff.rfl

/-- The fixed real subalgebra of a conjugate-linear involutive Lie automorphism is a real form
of `L`. -/
theorem isRealForm_fixedRealSubalgebra (θ : ConjLieInvolution L) :
    IsRealForm θ.fixedRealSubalgebra := by
  rw [isRealForm_def]
  exact LinearMap.isBaseChange_complex_of_conj θ.fixedRealSubalgebra.toSubmodule.subtype
    (K := θ.toLinearMap) θ.involutive Subtype.val_injective (fun x ↦ x.property)
    (fun v hv ↦ ⟨⟨v, hv⟩, rfl⟩)

/-- `(θ.fixedRealSubalgebra, θ.antiFixedRealSubmodule)` is a symmetric Cartan decomposition. -/
theorem isSymmetricDecomposition_fixedRealSubalgebra (θ : ConjLieInvolution L) :
    IsSymmetricDecomposition θ.fixedRealSubalgebra θ.antiFixedRealSubmodule := by
  have hsym := θ.isInvolutive_toRealLieEquiv.isSymmetricDecomposition
    (by norm_num : IsUnit (2 : ℝ))
  have h1 : θ.toRealLieEquiv.toLieHom.fixedSubalgebra = θ.fixedRealSubalgebra := by
    ext x; simp [LieHom.mem_fixedSubalgebra]
  have h2 : θ.toRealLieEquiv.antiFixedSubmodule = θ.antiFixedRealSubmodule := by ext x; simp
  rwa [h1, h2] at hsym

end RealStructure

end ConjLieInvolution

end ConjInvolution

/-! ### 4. Concrete witnesses (`u(N)`, `su(N)`, `su(2)`, `G₂`, and `F₄`) -/

section ConcreteWitnesses

open scoped Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

/-- General skew-adjoint compactness criterion: any real Lie algebra `k` admitting an injective
`ℝ`-Lie algebra homomorphism into `B₀`-skew-adjoint endomorphisms of a positive-definite
symmetric bilinear form `B₀` is a compact real Lie algebra. -/
theorem isCompactRealLieAlgebra_of_lieHom_skewAdjoint {k V : Type*} [LieRing k] [LieAlgebra ℝ k]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {B₀ : LinearMap.BilinForm ℝ V} (hB₀_symm : B₀.IsSymm) (hB₀_pos : B₀.toQuadraticMap.PosDef)
    (f : k →ₗ⁅ℝ⁆ Module.End ℝ V) (hf_inj : Function.Injective f)
    (hf_skew : ∀ x : k, f x ∈ B₀.skewAdjointSubmodule) : IsCompactRealLieAlgebra k := by
  let B : LinearMap.BilinForm ℝ k :=
    LinearMap.mk₂ ℝ (fun x y ↦ -LinearMap.trace ℝ V (f x * f y))
      (fun _ _ _ ↦ by simp [map_add, add_mul]; ring) (fun _ _ _ ↦ by simp [map_smul])
      (fun _ _ _ ↦ by simp [map_add, mul_add]; ring) (fun _ _ _ ↦ by simp [map_smul])
  refine ⟨B, LinearMap.BilinForm.isSymm_iff.mpr ⟨fun x y ↦ by
      simp only [B, LinearMap.mk₂_apply, RingHom.id_apply]; rw [LinearMap.trace_mul_comm]⟩,
    (LinearMap.BilinForm.posDef_toQuadraticMap_iff B).mpr fun x hx ↦ ?_, fun x y z ↦ ?_⟩
  · have hle := B₀.trace_mul_self_nonpos_of_posDef hB₀_symm hB₀_pos (f x) (hf_skew x)
    have hne : LinearMap.trace ℝ V (f x * f x) ≠ 0 := fun h0 ↦ hx <| hf_inj <| by
      rw [(B₀.trace_mul_self_eq_zero_iff_of_posDef hB₀_symm hB₀_pos (f x) (hf_skew x)).mp h0,
        map_zero]
    simpa [B] using neg_pos.mpr (lt_of_le_of_ne hle hne)
  · simp only [B, LinearMap.mk₂_apply, neg_neg, f.map_lie, Ring.lie_def]
    rw [sub_mul, mul_sub, map_sub, map_sub, mul_assoc (f y) (f x) (f z),
      LinearMap.trace_mul_comm ℝ (f x * f y) (f z), ← mul_assoc (f z) (f x) (f y),
      LinearMap.trace_mul_comm ℝ (f y) (f z * f x)]
    ring

/-- Any real Lie subalgebra of `skewAdjointLieSubalgebra B₀` is a compact real Lie algebra. -/
theorem isCompactRealLieAlgebra_of_le_skewAdjoint {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {B₀ : LinearMap.BilinForm ℝ V} (hB₀_symm : B₀.IsSymm)
    (hB₀_pos : B₀.toQuadraticMap.PosDef) (g : LieSubalgebra ℝ (Module.End ℝ V))
    (hg : g ≤ skewAdjointLieSubalgebra B₀) : IsCompactRealLieAlgebra g :=
  isCompactRealLieAlgebra_of_lieHom_skewAdjoint hB₀_symm hB₀_pos g.incl Subtype.val_injective
    fun x ↦ hg x.property

/-- Any real Lie subalgebra `g ≤ Unitary.u N` is a compact real Lie algebra. -/
theorem isCompactRealLieAlgebra_of_le_u {N : Type*} [Fintype N] [DecidableEq N]
    {g : LieSubalgebra ℝ (Matrix N N ℂ)} (hg : g ≤ Unitary.u N) : IsCompactRealLieAlgebra g :=
  ⟨Unitary.traceFormOfLeU hg, Unitary.traceFormOfLeU_symm hg,
    Unitary.traceFormOfLeU_posDef hg, Unitary.traceBilinForm_lieInvariant_of_le_u hg⟩

/-- `Unitary.u N` is a real form of `Matrix N N ℂ`. -/
theorem isRealForm_unitary (N : Type*) [Fintype N] [DecidableEq N] :
    IsRealForm (Unitary.u N) := by
  rw [isRealForm_def]
  exact LinearMap.isBaseChange_complex_of_star_eq_neg (Unitary.u N).toSubmodule.subtype
    Subtype.val_injective (fun A ↦ Unitary.mem_u.mp A.property)
    (fun A hA ↦ ⟨⟨A, Unitary.mem_u.mpr hA⟩, rfl⟩)

/-- `Unitary.u N` is a compact real form of `Matrix N N ℂ`. -/
theorem isCompactRealForm_unitary (N : Type*) [Fintype N] [DecidableEq N] :
    IsCompactRealForm (Unitary.u N) :=
  ⟨isRealForm_unitary N, isCompactRealLieAlgebra_of_le_u (le_refl _)⟩

/-- The compact conjugate-linear Cartan involution `A ↦ -Aᴴ` on `SpecialLinear.sl N ℂ`. -/
noncomputable def slConjInvolution (N : Type*) [Fintype N] [DecidableEq N] :
    ConjLieInvolution (SpecialLinear.sl N ℂ) where
  toLinearMap :=
    { toFun := fun A ↦ ⟨-A.valᴴ, by
        change Matrix.trace (-A.valᴴ) = 0
        rw [Matrix.trace_neg, Matrix.trace_conjTranspose, show A.val.trace = 0 from A.property]
        simp only [star_zero, neg_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [Matrix.conjTranspose_add]; abel)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [Matrix.conjTranspose_smul, smul_neg]) }
  map_lie' A B := Subtype.ext (by
    change -(⁅A, B⁆.val)ᴴ = (-A.valᴴ) * (-B.valᴴ) - (-B.valᴴ) * (-A.valᴴ)
    rw [SpecialLinear.sl_bracket, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul]; noncomm_ring)
  involutive' _ := Subtype.ext (by simp)

/-- Underlying matrix of `slConjInvolution N A` is `-A.1ᴴ`. -/
@[simp] theorem slConjInvolution_apply_val {N : Type*} [Fintype N] [DecidableEq N]
    (A : SpecialLinear.sl N ℂ) :
    ((slConjInvolution N A : SpecialLinear.sl N ℂ) : Matrix N N ℂ) = -(A : Matrix N N ℂ)ᴴ := by
  rfl

/-- The compact real form `su(N) ≤ SpecialLinear.sl N ℂ`. -/
noncomputable def suSl (N : Type*) [Fintype N] [DecidableEq N] :
    LieSubalgebra ℝ (SpecialLinear.sl N ℂ) :=
  (slConjInvolution N).fixedRealSubalgebra

/-- Definitional characterization of `LieAlgebra.suSl`. -/
theorem suSl_def (N : Type*) [Fintype N] [DecidableEq N] :
    suSl N = (slConjInvolution N).fixedRealSubalgebra := by rfl

/-- Membership in `suSl N` means `Aᴴ = -A`. -/
@[simp, grind =] theorem mem_suSl_iff {N : Type*} [Fintype N] [DecidableEq N]
    {A : SpecialLinear.sl N ℂ} :
    A ∈ suSl N ↔ (A : Matrix N N ℂ)ᴴ = -(A : Matrix N N ℂ) := by
  rw [suSl_def, ConjLieInvolution.mem_fixedRealSubalgebra_iff, Subtype.ext_iff,
    slConjInvolution_apply_val, neg_eq_iff_eq_neg]

/-- Canonical real Lie algebra isomorphism `suSl N ≃ₗ⁅ℝ⁆ Unitary.su N`. -/
noncomputable def suSlEquivSu (N : Type*) [Fintype N] [DecidableEq N] :
    suSl N ≃ₗ⁅ℝ⁆ Unitary.su N where
  toFun A := ⟨A.val.val, Unitary.mem_su.mpr ⟨mem_suSl_iff.mp A.property, A.val.property⟩⟩
  invFun B := ⟨⟨B.val, (Unitary.mem_su.mp B.property).2⟩, mem_suSl_iff.mpr
      (Unitary.mem_su.mp B.property).1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {_ _} := rfl

/-- Underlying matrix of `suSlEquivSu N A`. -/
@[simp] theorem coe_suSlEquivSu_apply {N : Type*} [Fintype N] [DecidableEq N]
    (A : suSl N) : ((suSlEquivSu N A : Unitary.su N) : Matrix N N ℂ) = A.val.val := by rfl

/-- Underlying matrix of `(suSlEquivSu N).symm B`. -/
@[simp] theorem coe_suSlEquivSu_symm_apply {N : Type*} [Fintype N] [DecidableEq N]
    (B : Unitary.su N) :
    (((suSlEquivSu N).symm B : suSl N) : SpecialLinear.sl N ℂ).val = B.val := by rfl

/-- `suSl N` is a compact real form of `SpecialLinear.sl N ℂ`. -/
theorem isCompactRealForm_suSl (N : Type*) [Fintype N] [DecidableEq N] :
    IsCompactRealForm (suSl N) :=
  ⟨ConjLieInvolution.isRealForm_fixedRealSubalgebra (slConjInvolution N),
    isCompactRealLieAlgebra_of_lieEquiv (suSlEquivSu N).symm
      (isCompactRealLieAlgebra_of_le_u (Unitary.su_le_u N))⟩

/-- The centre of `Unitary.su (Fin 2)` is trivial. -/
theorem center_su_finTwo_eq_bot : center ℝ (Unitary.su (Fin 2)) = ⊥ := by
  rw [eq_bot_iff]; intro A hA; rw [LieSubmodule.mem_bot]
  have hm1 : (A : Matrix (Fin 2) (Fin 2) ℂ) * Unitary.diagI -
      Unitary.diagI * (A : Matrix (Fin 2) (Fin 2) ℂ) = 0 :=
    congrArg (fun X : Unitary.su (Fin 2) ↦ (X : Matrix (Fin 2) (Fin 2) ℂ))
      (show ⁅A, ⟨Unitary.diagI, Unitary.diagI_mem_su⟩⁆ = 0 by rw [← lie_skew, hA _, neg_zero])
  have hm2 : (A : Matrix (Fin 2) (Fin 2) ℂ) * Unitary.offDiagReal -
      Unitary.offDiagReal * (A : Matrix (Fin 2) (Fin 2) ℂ) = 0 :=
    congrArg (fun X : Unitary.su (Fin 2) ↦ (X : Matrix (Fin 2) (Fin 2) ℂ))
      (show ⁅A, ⟨Unitary.offDiagReal, Unitary.offDiagReal_mem_su⟩⁆ = 0 by
        rw [← lie_skew, hA _, neg_zero])
  have h01 := congrFun (congrFun hm1 0) 1
  have h10 := congrFun (congrFun hm1 1) 0
  have h01' := congrFun (congrFun hm2 0) 1
  simp only [Fin.isValue, Matrix.sub_apply, Matrix.mul_apply, Unitary.diagI_apply, mul_ite,
    mul_neg, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_ne_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, Matrix.zero_apply, neg_mul, sub_neg_eq_add,
    Unitary.offDiagReal_apply, mul_one, Fin.sum_univ_two, zero_ne_one, add_zero, one_mul,
    zero_add] at h01 h10 h01'
  have h01_2 : (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
    have : (-2 * Complex.I) * (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by linear_combination h01
    exact (mul_eq_zero.mp this).resolve_left (by simp [Complex.I_ne_zero])
  have h10_2 : (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
    have : (2 * Complex.I) * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by linear_combination h10
    exact (mul_eq_zero.mp this).resolve_left (by simp [Complex.I_ne_zero])
  have htr : (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 + (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using (Unitary.mem_su.mp A.property).2
  have h00 : (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 :=
    mul_left_cancel₀ (two_ne_zero' ℂ) (by linear_combination htr + h01')
  have h11 : (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := by linear_combination htr - h00
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01_2, h10_2, h11]

/-- The Killing form of `su(2)` (`Unitary.su (Fin 2)`) is strictly negative definite. -/
theorem killingForm_su_finTwo_self_neg {X : Unitary.su (Fin 2)} (hX : X ≠ 0) :
    killingForm ℝ (Unitary.su (Fin 2)) X X < 0 := by
  refine lt_of_le_of_ne (Unitary.killingForm_self_nonpos_of_le_u (Unitary.su_le_u (Fin 2)) X)
    fun h0 ↦ hX ?_
  have hmem := (Unitary.killingForm_self_eq_zero_iff_of_le_u (Unitary.su_le_u (Fin 2)) X).mp h0
  rw [center_su_finTwo_eq_bot, LieSubmodule.mem_bot] at hmem; exact hmem

/-- Canonical isomorphism `TauCeti.SU2.lieAlgebra ≃ₗ⁅ℝ⁆ Unitary.su (Fin 2)`. -/
noncomputable def su2LieEquivSuFinTwo : TauCeti.SU2.lieAlgebra ≃ₗ⁅ℝ⁆ Unitary.su (Fin 2) :=
  LieEquiv.ofBijective
    { toFun := fun X ↦ ⟨TauCeti.SU2.toMatrix X, Unitary.mem_su.mpr
        ((TauCeti.SU2.exists_toMatrix_eq_iff (TauCeti.SU2.toMatrix X)).mp ⟨X, rfl⟩)⟩
      map_add' := fun _ _ ↦ Subtype.ext (TauCeti.SU2.toMatrix.map_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (TauCeti.SU2.toMatrix.map_smul _ _)
      map_lie' := fun {X Y} ↦ Subtype.ext (TauCeti.SU2.toMatrix.map_lie (x := X) (y := Y)) }
    ⟨fun _ _ h ↦ TauCeti.SU2.toMatrix_injective (congrArg Subtype.val h), fun Y ↦ by
      obtain ⟨X, hX⟩ :=
          (TauCeti.SU2.exists_toMatrix_eq_iff Y.val).mpr (Unitary.mem_su.mp Y.property)
      exact ⟨X, Subtype.ext hX⟩⟩

/-- `TauCeti.SU2.lieAlgebra` is a compact real Lie algebra. -/
theorem isCompactRealLieAlgebra_SU2 : IsCompactRealLieAlgebra TauCeti.SU2.lieAlgebra :=
  isCompactRealLieAlgebra_of_lieEquiv su2LieEquivSuFinTwo.symm
    (isCompactRealLieAlgebra_of_le_u (Unitary.su_le_u (Fin 2)))

/-- The Killing form of `TauCeti.SU2.lieAlgebra` is strictly negative definite. -/
theorem killingForm_SU2_self_neg {X : TauCeti.SU2.lieAlgebra} (hX : X ≠ 0) :
    killingForm ℝ TauCeti.SU2.lieAlgebra X X < 0 := by
  rw [← LieAlgebra.killingForm_of_equiv_apply su2LieEquivSuFinTwo X X]
  exact killingForm_su_finTwo_self_neg fun h0 ↦ hX <|
    su2LieEquivSuFinTwo.injective (by simpa using h0)

/-- The real symmetric positive-definite norm bilinear form `(x, y) ↦ trace (x * star y)` on
`TauCeti.DivisionOctonionReal`. -/
def octonionNormBilin : LinearMap.BilinForm ℝ TauCeti.DivisionOctonionReal :=
  LinearMap.mk₂ ℝ (fun x y ↦ TauCeti.CayleyDickson.trace (x * star y))
    (fun _ _ _ ↦ by rw [add_mul, map_add])
    (fun _ _ _ ↦ by rw [smul_mul_assoc, map_smul, smul_eq_mul])
    (fun _ _ _ ↦ by rw [star_add, mul_add, map_add])
    (fun _ _ _ ↦ by rw [TauCeti.CayleyDickson.star_smul, mul_smul_comm, map_smul, smul_eq_mul])

/-- Evaluation formula for `LieAlgebra.octonionNormBilin`. -/
@[simp, grind =] theorem octonionNormBilin_apply (x y : TauCeti.DivisionOctonionReal) :
    octonionNormBilin x y = TauCeti.CayleyDickson.trace (x * star y) := by rfl

/-- `octonionNormBilin` is symmetric. -/
theorem octonionNormBilin_symm : octonionNormBilin.IsSymm :=
  LinearMap.BilinForm.isSymm_iff.mpr ⟨fun x y ↦ TauCeti.CayleyDickson.trace_mul_star_comm x y⟩

/-- `octonionNormBilin` is positive definite. -/
theorem octonionNormBilin_posDef : octonionNormBilin.toQuadraticMap.PosDef :=
  (LinearMap.BilinForm.posDef_toQuadraticMap_iff _).mpr fun x hx ↦ by
    rw [octonionNormBilin_apply, TauCeti.CayleyDickson.trace_mul_star_self]
    exact mul_pos two_pos (TauCeti.CayleyDickson.normSq_pos.mpr hx)

/-- Every derivation of `TauCeti.DivisionOctonionReal` has vanishing trace. -/
theorem trace_derivation_apply_eq_zero_divisionOctonionReal
    (D : TauCeti.derivationLieAlgebra ℝ TauCeti.DivisionOctonionReal)
    (x : TauCeti.DivisionOctonionReal) :
    TauCeti.CayleyDickson.trace ((D : Module.End ℝ TauCeti.DivisionOctonionReal) x) = 0 := by
  have h1 : (D : Module.End ℝ TauCeti.DivisionOctonionReal) 1 = 0 :=
    TauCeti.derivationLieAlgebra.apply_one_eq_zero D
  have him : ∀ y : TauCeti.DivisionOctonionReal, TauCeti.CayleyDickson.trace y = 0 →
      TauCeti.CayleyDickson.trace ((D : Module.End ℝ TauCeti.DivisionOctonionReal) y) = 0 := by
    intro y hy
    by_cases hy0 : y = 0
    · simp [hy0]
    · set d := (D : Module.End ℝ TauCeti.DivisionOctonionReal) y
      have hsq : d * y + y * d = 0 := by
        have h := TauCeti.derivationLieAlgebra.leibniz D y y
        rw [TauCeti.CayleyDickson.mul_self y, hy, zero_smul, zero_sub, map_neg, map_smul,
          h1, smul_zero, neg_zero] at h
        exact h.symm
      have hpol := TauCeti.CayleyDickson.mul_add_mul_comm y d
      rw [add_comm (y * d), hsq, hy, zero_smul, add_zero] at hpol
      have htr := congrArg TauCeti.CayleyDickson.trace hpol
      rw [map_zero, map_add, map_smul, map_smul, hy, smul_zero, zero_add,
        TauCeti.CayleyDickson.trace_one, smul_eq_mul, mul_two] at htr
      have hc0 : TauCeti.CayleyDickson.normSq y + TauCeti.CayleyDickson.normSq d -
          TauCeti.CayleyDickson.normSq (y + d) = 0 := by linarith
      rw [hc0, zero_smul, add_zero] at hpol
      exact (smul_eq_zero.mp hpol.symm).resolve_right hy0
  let x₀ := x - (TauCeti.CayleyDickson.trace x / 2) • (1 : TauCeti.DivisionOctonionReal)
  have hx₀ : TauCeti.CayleyDickson.trace x₀ = 0 := by
    dsimp only [x₀]
    rw [map_sub, map_smul, TauCeti.CayleyDickson.trace_one, smul_eq_mul,
      div_mul_cancel₀ _ two_ne_zero, sub_self]
  have hDx : (D : Module.End ℝ TauCeti.DivisionOctonionReal) x =
      (D : Module.End ℝ TauCeti.DivisionOctonionReal) x₀ := by
    dsimp only [x₀]; rw [map_sub, map_smul, h1, smul_zero, sub_zero]
  rw [hDx]; exact him x₀ hx₀

/-- Compact `G₂` witness: `derivationLieAlgebra ℝ TauCeti.DivisionOctonionReal` is a compact real
Lie algebra. -/
theorem isCompactRealLieAlgebra_divisionOctonionReal :
    IsCompactRealLieAlgebra (TauCeti.derivationLieAlgebra ℝ TauCeti.DivisionOctonionReal) := by
  let _ : FiniteDimensional ℝ (TauCeti.derivationLieAlgebra ℝ TauCeti.DivisionOctonionReal) :=
    Module.Finite.of_injective (TauCeti.derivationLieAlgebra ℝ _).incl.toLinearMap
      Subtype.val_injective
  refine isCompactRealLieAlgebra_of_lieHom_skewAdjoint octonionNormBilin_symm
    octonionNormBilin_posDef (TauCeti.derivationLieAlgebra ℝ _).incl Subtype.val_injective
    fun D ↦ (LinearMap.mem_skewAdjointSubmodule _).mpr fun x y ↦ ?_
  have htr := trace_derivation_apply_eq_zero_divisionOctonionReal D
  have hstar : star ((D : Module.End ℝ _) y) = (D : Module.End ℝ _) (star y) := by
    rw [TauCeti.CayleyDickson.star_eq_trace_smul_one_sub, htr y, zero_smul, zero_sub,
      TauCeti.CayleyDickson.star_eq_trace_smul_one_sub, map_sub, map_smul,
      TauCeti.derivationLieAlgebra.apply_one_eq_zero D, smul_zero, zero_sub]
  simp only [LieSubalgebra.coe_incl, octonionNormBilin_apply]
  rw [Pi.neg_apply, star_neg, mul_neg, map_neg, hstar, eq_neg_iff_add_eq_zero,
    ← map_add, ← TauCeti.derivationLieAlgebra.leibniz, htr]

/-- Symmetry of `TauCeti.CompactAlbertAlgebra.traceBilin ℝ`. -/
theorem compactAlbertTraceBilin_symm : (TauCeti.CompactAlbertAlgebra.traceBilin ℝ).IsSymm :=
  LinearMap.BilinForm.isSymm_iff.mpr ⟨fun A B ↦ by
    simp [TauCeti.CompactAlbertAlgebra.traceBilin_apply, mul_comm]⟩

/-- Positive definiteness of `TauCeti.CompactAlbertAlgebra.traceBilin ℝ`. -/
theorem compactAlbertTraceBilin_posDef :
    (TauCeti.CompactAlbertAlgebra.traceBilin ℝ).toQuadraticMap.PosDef :=
  (LinearMap.BilinForm.posDef_toQuadraticMap_iff _).mpr fun A hA ↦ by
    rw [TauCeti.CompactAlbertAlgebra.traceBilin_apply, ← TauCeti.CompactAlbertAlgebra.trace_mul]
    exact TauCeti.CompactAlbertAlgebra.trace_mul_self_pos hA

private theorem trace_derivation_apply_eq_zero_compactAlbert
    (D : TauCeti.derivationLieAlgebra ℝ (TauCeti.CompactAlbertAlgebra ℝ))
    (A : TauCeti.CompactAlbertAlgebra ℝ) :
    TauCeti.CompactAlbertAlgebra.trace
      ((D : Module.End ℝ (TauCeti.CompactAlbertAlgebra ℝ)) A) = 0 := by
  have hE : ∀ i : Fin 3, TauCeti.CompactAlbertAlgebra.trace
      ((D : Module.End ℝ _) (TauCeti.CompactAlbertAlgebra.diagIdempotent ℝ i)) = 0 := fun i ↦ by
    have h := TauCeti.derivationLieAlgebra.leibniz D
      (TauCeti.CompactAlbertAlgebra.diagIdempotent ℝ i)
      (TauCeti.CompactAlbertAlgebra.diagIdempotent ℝ i)
    simp only [TauCeti.CompactAlbertAlgebra.diagIdempotent_mul_diagIdempotent, ↓reduceIte,
      mul_comm _ (TauCeti.CompactAlbertAlgebra.diagIdempotent ℝ i)] at h
    have hdiag : ((D : Module.End ℝ _)
        (TauCeti.CompactAlbertAlgebra.diagIdempotent ℝ i)).diag = 0 := by
      funext m
      have hm := congrArg (fun X : TauCeti.CompactAlbertAlgebra ℝ ↦ X.diag m) h
      simp only [TauCeti.CompactAlbertAlgebra.add_diag, TauCeti.CompactAlbertAlgebra.mul_diag,
        TauCeti.CompactAlbertAlgebra.diagIdempotent_diag,
        TauCeti.CompactAlbertAlgebra.diagIdempotent_offDiag, Pi.add_apply, Pi.zero_apply,
        map_zero, mul_zero, zero_mul, add_zero] at hm
      rw [Pi.zero_apply]
      rcases eq_or_ne m i with rfl | hmi
      · rw [Pi.single_eq_same, one_mul] at hm; linarith
      · rw [Pi.single_eq_of_ne hmi, zero_mul, add_zero] at hm; exact hm
    simp [TauCeti.CompactAlbertAlgebra.trace_apply, hdiag]
  have hF : ∀ (j : Fin 3) (a : TauCeti.DivisionOctonionReal),
      TauCeti.CompactAlbertAlgebra.trace
        ((D : Module.End ℝ _) (TauCeti.CompactAlbertAlgebra.offDiagSingle j a)) = 0 := by
    intro j a
    have h1 : j + 1 ≠ j := TauCeti.add_one_ne_self (by omega) j
    have hne : j + 2 ≠ j := by
      rw [← TauCeti.add_one_add_one_fin_three j]; exact TauCeti.add_one_add_one_ne_self le_rfl j
    have h21 : j + 2 ≠ j + 1 := by
      rw [← TauCeti.add_one_add_one_fin_three j]
      exact TauCeti.add_one_ne_self (by omega) (j + 1)
    have hE' : TauCeti.CompactAlbertAlgebra.diagIdempotent ℝ (j + 1) *
        TauCeti.CompactAlbertAlgebra.offDiagSingle j a =
        ⅟(2 : ℝ) • TauCeti.CompactAlbertAlgebra.offDiagSingle j a := by
      rw [TauCeti.CompactAlbertAlgebra.diagIdempotent_mul_offDiagSingle, ite_eq_right h1]
    have h := TauCeti.derivationLieAlgebra.leibniz D
      (TauCeti.CompactAlbertAlgebra.diagIdempotent ℝ (j + 1))
      (TauCeti.CompactAlbertAlgebra.offDiagSingle j a)
    rw [hE', map_smul] at h
    set W := (D : Module.End ℝ _) (TauCeti.CompactAlbertAlgebra.offDiagSingle j a)
    have diag_at (m : Fin 3) := congrArg (fun X : TauCeti.CompactAlbertAlgebra ℝ ↦ X.diag m) h
    simp only [TauCeti.CompactAlbertAlgebra.smul_diag, Pi.smul_apply, smul_eq_mul,
      TauCeti.CompactAlbertAlgebra.add_diag, Pi.add_apply, TauCeti.CompactAlbertAlgebra.mul_diag,
      TauCeti.CompactAlbertAlgebra.offDiagSingle_diag,
      TauCeti.CompactAlbertAlgebra.offDiagSingle_offDiag,
      TauCeti.CompactAlbertAlgebra.diagIdempotent_diag,
      TauCeti.CompactAlbertAlgebra.diagIdempotent_offDiag, Pi.zero_apply, zero_mul] at diag_at
    have e0 := diag_at j; have e1 := diag_at (j + 1); have e2 := diag_at (j + 2)
    simp only [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne h1.symm,
      mul_zero, star_zero, map_zero, add_zero, zero_add] at e0
    simp only [TauCeti.add_one_add_one_fin_three j, TauCeti.add_one_add_two_fin_three j,
      Pi.single_eq_of_ne hne, Pi.single_eq_same, one_mul, star_zero, mul_zero, map_zero, add_zero,
      zero_add] at e1
    simp only [TauCeti.add_two_add_one_fin_three j, TauCeti.add_two_add_two_fin_three j,
      Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h21, Pi.single_eq_same, mul_zero, zero_mul,
      star_zero, map_zero, add_zero, zero_add] at e2
    have h2 : ⅟(2 : ℝ) * (2 : ℝ) = 1 := invOf_mul_self (2 : ℝ)
    rw [TauCeti.CompactAlbertAlgebra.trace_apply, TauCeti.sum_fin_three_rotate _ j]
    linear_combination (2 : ℝ) * e0 - (2 : ℝ) * e1 + (2 : ℝ) * e2 +
      (W.diag (j + 1) - W.diag (j + 2) - W.diag j) * h2
  rw [TauCeti.CompactAlbertAlgebra.eq_sum_smul_diagIdempotent_add_sum_offDiagSingle A]
  simp only [Fin.sum_univ_three, map_add, map_smul, smul_eq_mul, hE, hF, mul_zero, add_zero]

/-- Compact `F₄` witness: `derivationLieAlgebra ℝ (TauCeti.CompactAlbertAlgebra ℝ)` is a compact
real Lie algebra. -/
theorem isCompactRealLieAlgebra_compactAlbertAlgebra :
    IsCompactRealLieAlgebra
      (TauCeti.derivationLieAlgebra ℝ (TauCeti.CompactAlbertAlgebra ℝ)) := by
  let _ : FiniteDimensional ℝ (TauCeti.derivationLieAlgebra ℝ (TauCeti.CompactAlbertAlgebra ℝ)) :=
    Module.Finite.of_injective (TauCeti.derivationLieAlgebra ℝ _).incl.toLinearMap
      Subtype.val_injective
  refine isCompactRealLieAlgebra_of_lieHom_skewAdjoint compactAlbertTraceBilin_symm
    compactAlbertTraceBilin_posDef (TauCeti.derivationLieAlgebra ℝ _).incl Subtype.val_injective
    fun D ↦ (LinearMap.mem_skewAdjointSubmodule _).mpr fun A B ↦ ?_
  simp only [LieSubalgebra.coe_incl, Pi.neg_apply, map_neg]
  rw [eq_neg_iff_add_eq_zero, ← TauCeti.CompactAlbertAlgebra.cubicTraceForm_eq_traceBilin,
    ← TauCeti.CompactAlbertAlgebra.cubicTraceForm_eq_traceBilin,
    ← CubicJordan.trace_mul_eq_traceForm, ← CubicJordan.trace_mul_eq_traceForm,
    TauCeti.CompactAlbertAlgebra.cubicTrace_eq_trace,
    TauCeti.CompactAlbertAlgebra.cubicTrace_eq_trace, ← map_add,
    ← TauCeti.derivationLieAlgebra.leibniz, trace_derivation_apply_eq_zero_compactAlbert]

end ConcreteWitnesses

end LieAlgebra
