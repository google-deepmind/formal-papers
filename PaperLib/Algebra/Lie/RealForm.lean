/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Lie.BaseChange
public import TauCeti.Algebra.Lie.BaseChange.Hom
public import TauCeti.LinearAlgebra.Complex.Conjugation
public import TauCeti.LinearAlgebra.Complex.RealForm
public import TauCeti.LinearAlgebra.TotallyReal.Complex

import Mathlib.RingTheory.Finiteness.Descent

/-!
# Real Forms of Complex Vector Spaces and Lie Algebras

Reusable algebraic infrastructure for real forms of complex vector spaces and complex Lie algebras,
conjugation involutions on general complex spaces and on `n → ℂ` and `Matrix n n ℂ`, and
stabilized complex subalgebras.

## Main declarations

* `Submodule.IsRealForm`, `Submodule.isRealForm_def`, `Submodule.isRealForm_iff`,
  `Submodule.isRealForm_iff_isMaximalTotallyReal`, `Submodule.isRealForm_iff_isBaseChange`,
  `Submodule.IsRealForm.complexificationEquiv`, `Submodule.isRealForm_iff_existsUnique`,
  `Submodule.isRealForm_iff_disjoint_and_exists_add`, `Submodule.IsRealForm.complexBasis`,
  `Submodule.IsRealForm.finiteDimensional_iff`, `Submodule.IsRealForm.finrank_eq`,
  `LinearEquiv.isRealForm_map_iff`: real forms of complex vector spaces, base-change equivalence
  with `ℂ ⊗[ℝ] Vℝ`, unique decomposition `x + I • y`, complex bases, and dimension equality.
* `Submodule.isRealForm_of_eq_conjFixed`, `Submodule.isRealForm_realPoints`,
  `Submodule.isRealForm_comap_realPoints_iff`, `Submodule.isRealForm_comap_realPoints`: real-form
  criteria for the real points `TauCeti.realPoints K` of a conjugate-linear involution and
  conjugation-invariant complex subspaces.
* `LieSubalgebra.restrictScalars`, `LieSubalgebra.IsLieRealForm`,
  `LieSubalgebra.isLieRealForm_def`, `LieSubalgebra.isLieRealForm_iff`,
  `LieSubalgebra.IsLieRealForm.complexificationLieEquiv`, `LieSubalgebra.IsLieRealForm.finrank_eq`,
  `LieSubalgebra.IsLieRealFormOf`, `LieSubalgebra.IsLieRealFormOf.complexificationLieEquiv`,
  `LieSubalgebra.IsLieRealFormOf.finrank_eq`, `LieSubalgebra.conjFixedLieSubalgebra`,
  `LieSubalgebra.isLieRealForm_conjFixedLieSubalgebra`,
  `LieSubalgebra.isLieRealFormOf_inf_conjFixedLieSubalgebra_iff`,
  `LieSubalgebra.complexificationInfConjFixedLieEquiv`: Lie real forms of ambient Lie algebras and
  complex Lie subalgebras, scalar restriction, complexification Lie equivalences
  `ℂ ⊗[ℝ] Lℝ ≃ₗ⁅ℂ⁆ H`, fixed Lie subalgebras of conjugate-linear Lie involutions, and the
  invariant complex-subalgebra criterion.
* `LinearMap.matrixVecConjInvolution`, `Submodule.matrixVecRealForm`,
  `Submodule.isRealForm_matrixVecRealForm`, `Submodule.finrank_matrixVecRealForm`,
  `LinearMap.matrixLieConjInvolution`, `LieSubalgebra.matrixLieRealForm`,
  `LieSubalgebra.isLieRealForm_matrixLieRealForm`, `LieSubalgebra.finrank_matrixLieRealForm`,
  `LieSubalgebra.mem_matrixLieRealForm_iff_forall_mulVec_mem`,
  `LieSubalgebra.isLieRealFormOf_inf_matrixLieRealForm_iff`,
  `LieSubalgebra.finrank_inf_matrixLieRealForm_eq`,
  `LieSubalgebra.complexificationInfMatrixRealFormLieEquiv`: conjugation involutions
  `z ↦ J *ᵥ star z` on `n → ℂ` and `A ↦ J * A.map star * J.map star` on `Matrix n n ℂ` for
  `J * J.map star = 1`, their real forms, dimensions, and stabilized complex subalgebras.
* `Submodule.isRealForm_span_one_complex`, `Submodule.not_isRealForm_bot_complex`,
  `Submodule.not_isRealForm_top_complex`, `Submodule.not_isRealForm_proper_fin_two`,
  `LieSubalgebra.isLieRealFormOf_upperBorel2_one`,
  `LieSubalgebra.not_isLieRealFormOf_upperBorel2_swap`: basic examples and counterexamples on
  `ℂ`, `Fin 2 → ℂ`, and the 3-dimensional Borel subalgebra of `gl₂(ℂ)`.

## References

* Hiroyuki Ochiai, *A D-module approach to invariant distributions with finitely many orbits*,
  arXiv:2402.17340 (2024) (source licensed under CC BY 4.0).
-/

public section

open Module
open scoped TensorProduct

/-! ### 1. Real Forms of Complex Vector Spaces -/

namespace Submodule

section VectorSpace

variable {V V' : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup V'] [Module ℝ V'] [Module ℂ V'] [IsScalarTower ℝ ℂ V']

/-- A real submodule `Vℝ` of a complex vector space `V` is a *real form* of `V` when `Vℝ` and
`i • Vℝ` are complementary in `V` over `ℝ`. -/
@[expose] def IsRealForm (Vℝ : Submodule ℝ V) : Prop :=
  IsCompl Vℝ (Vℝ.map ((LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ))

/-- Definitional expansion of `Submodule.IsRealForm`. -/
theorem isRealForm_def (Vℝ : Submodule ℝ V) :
    Vℝ.IsRealForm = IsCompl Vℝ (Vℝ.map ((LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ)) :=
  rfl

/-- Logical characterization of `Submodule.IsRealForm` as complementarity with `i • Vℝ`. -/
theorem isRealForm_iff (Vℝ : Submodule ℝ V) :
    Vℝ.IsRealForm ↔ IsCompl Vℝ (Vℝ.map ((LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ)) :=
  Iff.rfl

/-- `Vℝ.IsRealForm` coincides with `TauCeti.IsMaximalTotallyReal` for multiplication by `i`. -/
theorem isRealForm_iff_isMaximalTotallyReal (Vℝ : Submodule ℝ V) :
    Vℝ.IsRealForm ↔
      TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ) Vℝ :=
  (TauCeti.isMaximalTotallyReal_iff _ _).symm

/-- A real form is maximal totally real with respect to multiplication by `Complex.I`. -/
theorem IsRealForm.isMaximalTotallyReal {Vℝ : Submodule ℝ V} (h : Vℝ.IsRealForm) :
    TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ) Vℝ :=
  (isRealForm_iff_isMaximalTotallyReal Vℝ).mp h

/-- A real form `Vℝ` and its `i`-image `i • Vℝ` are complementary in `V`. -/
theorem IsRealForm.isCompl {Vℝ : Submodule ℝ V} (h : Vℝ.IsRealForm) :
    IsCompl Vℝ (Vℝ.map ((LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ)) :=
  h

/-- A real form `Vℝ` is disjoint from its `i`-image `i • Vℝ`. -/
theorem IsRealForm.disjoint {Vℝ : Submodule ℝ V} (h : Vℝ.IsRealForm) :
    Disjoint Vℝ (Vℝ.map ((LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ)) :=
  h.isCompl.disjoint

/-- The intersection of a real form `Vℝ` with `i • Vℝ` is `⊥`. -/
theorem IsRealForm.inf_eq_bot {Vℝ : Submodule ℝ V} (h : Vℝ.IsRealForm) :
    Vℝ ⊓ Vℝ.map ((LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ) = ⊥ :=
  h.isCompl.inf_eq_bot

/-- A real form `Vℝ` and `i • Vℝ` span `V` over `ℝ`. -/
theorem IsRealForm.sup_eq_top {Vℝ : Submodule ℝ V} (h : Vℝ.IsRealForm) :
    Vℝ ⊔ Vℝ.map ((LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ) = ⊤ :=
  h.isCompl.sup_eq_top

/-- A real form `Vℝ` spans `V` over `ℂ`. -/
theorem IsRealForm.span_complex_eq_top {Vℝ : Submodule ℝ V} (h : Vℝ.IsRealForm) :
    Submodule.span ℂ (Vℝ : Set V) = ⊤ := by
  have hs := h.isMaximalTotallyReal.span_complex_eq_top (v := (Subtype.val : Vℝ → V))
    (by rw [Subtype.range_val, Submodule.span_eq])
  rwa [Subtype.range_val] at hs

/-- A real form `Vℝ` exhibits `V` as the complexification `ℂ ⊗[ℝ] Vℝ`. -/
theorem IsRealForm.isBaseChange {Vℝ : Submodule ℝ V} (h : Vℝ.IsRealForm) :
    IsBaseChange ℂ Vℝ.subtype := by
  refine LinearMap.isBaseChange_complex_of_isMaximalTotallyReal Vℝ.subtype Subtype.val_injective ?_
  rw [Submodule.range_subtype]
  exact h.isMaximalTotallyReal

/-- `Vℝ` is a real form of `V` if and only if the inclusion `Vℝ.subtype` exhibits `V` as the
complexification `ℂ ⊗[ℝ] Vℝ`. -/
theorem isRealForm_iff_isBaseChange (Vℝ : Submodule ℝ V) :
    Vℝ.IsRealForm ↔ IsBaseChange ℂ Vℝ.subtype := by
  refine ⟨IsRealForm.isBaseChange, fun hb ↦ ?_⟩
  have huniq := (LinearMap.isBaseChange_complex_iff Vℝ.subtype).mp hb
  rw [isRealForm_iff, isCompl_iff]
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro z hz ⟨y, hy, hzy⟩
    simp only [LinearMap.restrictScalars_apply, LinearMap.lsmul_apply] at hzy
    have hp := (huniq z).unique (y₁ := (⟨z, hz⟩, 0)) (y₂ := (0, ⟨y, hy⟩))
      (by simp) (by simp [hzy])
    exact congrArg (fun p : Vℝ × Vℝ ↦ (p.1 : V)) hp
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    obtain ⟨p, hp, -⟩ := huniq v
    refine Submodule.mem_sup.mpr ⟨(p.1 : V), p.1.property, Complex.I • (p.2 : V), ⟨p.2,
      p.2.property,
      rfl⟩, hp⟩

/-- Explicit `ℂ`-linear isomorphism `ℂ ⊗[ℝ] Vℝ ≃ₗ[ℂ] V` induced by a real form `Vℝ`. -/
noncomputable def IsRealForm.complexificationEquiv {Vℝ : Submodule ℝ V} (h : Vℝ.IsRealForm) :
    (ℂ ⊗[ℝ] Vℝ) ≃ₗ[ℂ] V :=
  h.isBaseChange.equiv

@[simp, grind =]
theorem IsRealForm.complexificationEquiv_tmul {Vℝ : Submodule ℝ V} (h : Vℝ.IsRealForm)
    (c : ℂ) (x : Vℝ) : h.complexificationEquiv (c ⊗ₜ[ℝ] x) = c • (x : V) :=
  h.isBaseChange.equiv_tmul c x

@[simp]
theorem IsRealForm.complexificationEquiv_symm_coe {Vℝ : Submodule ℝ V} (h : Vℝ.IsRealForm)
    (x : Vℝ) : h.complexificationEquiv.symm (x : V) = 1 ⊗ₜ[ℝ] x :=
  h.isBaseChange.equiv_symm_apply x

/-- `Vℝ` is a real form of `V` if and only if every `v : V` decomposes uniquely as `x + i • y`
with `x, y ∈ Vℝ`. -/
theorem isRealForm_iff_existsUnique (Vℝ : Submodule ℝ V) :
    Vℝ.IsRealForm ↔ ∀ v : V, ∃! p : Vℝ × Vℝ, v = (p.1 : V) + Complex.I • (p.2 : V) := by
  rw [isRealForm_iff_isBaseChange, LinearMap.isBaseChange_complex_iff]
  exact forall_congr' fun v ↦ existsUnique_congr fun p ↦ eq_comm

/-- Every vector of `V` decomposes uniquely as `x + i • y` with `x, y ∈ Vℝ` for a real form `Vℝ`.
-/
theorem IsRealForm.existsUnique_add {Vℝ : Submodule ℝ V} (h : Vℝ.IsRealForm) (v : V) :
    ∃! p : Vℝ × Vℝ, v = (p.1 : V) + Complex.I • (p.2 : V) :=
  (isRealForm_iff_existsUnique Vℝ).mp h v

/-- `Vℝ` is a real form of `V` if and only if `Vℝ` is disjoint from `i • Vℝ` and every `v : V`
is of the form `x + i • y` with `x, y ∈ Vℝ`. -/
theorem isRealForm_iff_disjoint_and_exists_add (Vℝ : Submodule ℝ V) :
    Vℝ.IsRealForm ↔
      Disjoint Vℝ (Vℝ.map ((LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ)) ∧
        ∀ v : V, ∃ x ∈ Vℝ, ∃ y ∈ Vℝ, v = x + Complex.I • y := by
  rw [isRealForm_iff, isCompl_iff, codisjoint_iff, eq_top_iff]
  refine and_congr_right fun _ ↦ ⟨fun h v ↦ ?_, fun h v _ ↦ ?_⟩
  · obtain ⟨x, hx, z, ⟨y, hy, hzy⟩, hxz⟩ := Submodule.mem_sup.mp (h Submodule.mem_top)
    simp only [LinearMap.restrictScalars_apply, LinearMap.lsmul_apply] at hzy
    exact ⟨x, hx, y, hy, hxz.symm.trans (congrArg (x + ·) hzy.symm)⟩
  · obtain ⟨x, hx, y, hy, rfl⟩ := h v
    exact Submodule.mem_sup.mpr ⟨x, hx, Complex.I • y, ⟨y, hy, rfl⟩, rfl⟩

/-- Any real basis of a real form `Vℝ` is a complex basis of `V`. -/
noncomputable def IsRealForm.complexBasis {Vℝ : Submodule ℝ V} (h : Vℝ.IsRealForm)
    {ι : Type*} (b : Basis ι ℝ Vℝ) : Basis ι ℂ V :=
  h.isMaximalTotallyReal.complexBasis b

@[simp]
theorem IsRealForm.complexBasis_apply {Vℝ : Submodule ℝ V} (h : Vℝ.IsRealForm)
    {ι : Type*} (b : Basis ι ℝ Vℝ) (i : ι) : h.complexBasis b i = b i :=
  TauCeti.IsMaximalTotallyReal.complexBasis_apply h.isMaximalTotallyReal b i

/-- A real form `Vℝ` is finite-dimensional over `ℝ` if and only if `V` is finite-dimensional over
`ℂ`. -/
theorem IsRealForm.finiteDimensional_iff {Vℝ : Submodule ℝ V} (h : Vℝ.IsRealForm) :
    FiniteDimensional ℝ Vℝ ↔ FiniteDimensional ℂ V := by
  constructor
  · intro _
    exact Module.Finite.equiv h.complexificationEquiv
  · intro _
    have hfin : FiniteDimensional ℂ (ℂ ⊗[ℝ] Vℝ) :=
      Module.Finite.equiv h.complexificationEquiv.symm
    exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat ℂ

/-- A real form `Vℝ` of a complex vector space `V` has real dimension equal to the complex
dimension of `V`. -/
theorem IsRealForm.finrank_eq {Vℝ : Submodule ℝ V} (h : Vℝ.IsRealForm) :
    Module.finrank ℝ Vℝ = Module.finrank ℂ V :=
  h.isMaximalTotallyReal.finrank_eq_finrank_complex

/-- A `ℂ`-linear equivalence carries real forms to real forms. -/
theorem IsRealForm.map_linearEquiv {Vℝ : Submodule ℝ V} (h : Vℝ.IsRealForm)
    (e : V ≃ₗ[ℂ] V') : (Vℝ.map ((e : V →ₗ[ℂ] V').restrictScalars ℝ)).IsRealForm := by
  rw [isRealForm_iff_isMaximalTotallyReal]
  have hcomm :
      ((LinearMap.lsmul ℂ V' Complex.I).restrictScalars ℝ).comp
          ((e : V →ₗ[ℂ] V').restrictScalars ℝ) =
        ((e : V →ₗ[ℂ] V').restrictScalars ℝ).comp
          ((LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ) :=
    LinearMap.ext fun x ↦ by simp
  refine (LinearEquiv.isMaximalTotallyReal_map_iff (e.restrictScalars ℝ) hcomm).mpr
    h.isMaximalTotallyReal

end VectorSpace

end Submodule

namespace LinearEquiv

variable {V V' : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup V'] [Module ℝ V'] [Module ℂ V'] [IsScalarTower ℝ ℂ V']

/-- A `ℂ`-linear equivalence preserves and reflects real forms. -/
theorem isRealForm_map_iff (e : V ≃ₗ[ℂ] V') (Vℝ : Submodule ℝ V) :
    (Vℝ.map ((e : V →ₗ[ℂ] V').restrictScalars ℝ)).IsRealForm ↔ Vℝ.IsRealForm := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_linearEquiv e⟩
  have h' := h.map_linearEquiv e.symm
  rwa [← Submodule.map_comp, ← LinearMap.restrictScalars_comp, LinearEquiv.comp_coe,
    LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap, LinearMap.restrictScalars_id,
    Submodule.map_id] at h'

end LinearEquiv

/-! ### 2. Conjugate-Linear Involutions and Real Points -/

namespace Submodule

section Conjugation

/-- A real submodule whose elements are precisely the fixed points of a conjugate-linear
involution `K : V →ₗ⋆[ℂ] V` is a real form of `V`, for any compatible real scalar structure on
`V`. -/
theorem isRealForm_of_eq_conjFixed {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V]
    [IsScalarTower ℝ ℂ V] {Vℝ : Submodule ℝ V} {K : V →ₗ⋆[ℂ] V}
    (hK : Function.Involutive K) (hfix : ∀ v ∈ Vℝ, K v = v) (hsurj : ∀ v, K v = v → v ∈ Vℝ) :
    Vℝ.IsRealForm := by
  rw [isRealForm_iff_isBaseChange]
  exact LinearMap.isBaseChange_complex_of_conj Vℝ.subtype hK Subtype.val_injective
    (fun x ↦ hfix x x.property) (fun v hv ↦ ⟨⟨v, hsurj v hv⟩, rfl⟩)

/-- The real points `TauCeti.realPoints K` of a conjugate-linear involution form a real form. -/
theorem isRealForm_realPoints {V : Type*} [AddCommGroup V] [Module ℂ V] {K : V →ₗ⋆[ℂ] V}
    (hK : Function.Involutive K) : (TauCeti.realPoints K).IsRealForm :=
  isRealForm_of_eq_conjFixed hK
    (fun _ hv ↦ TauCeti.mem_realPoints.mp hv)
    (fun _ hv ↦ TauCeti.mem_realPoints.mpr hv)

/-- A complex submodule `W` of `V` has `W ∩ TauCeti.realPoints K` (viewed inside `W`) as a real
form of `W` if and only if `W` is stabilized by `K`. -/
theorem isRealForm_comap_realPoints_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    {K : V →ₗ⋆[ℂ] V} (hK : Function.Involutive K) (W : Submodule ℂ V) :
    ((TauCeti.realPoints K).comap (W.restrictScalars ℝ).subtype).IsRealForm ↔
      ∀ v ∈ W, K v ∈ W := by
  constructor
  · intro hW v hv
    obtain ⟨p, hp, -⟩ := hW.existsUnique_add ⟨v, hv⟩
    have hv' : v = (p.1 : V) + Complex.I • (p.2 : V) := congrArg Subtype.val hp
    have hp1 : K (p.1 : V) = p.1 := TauCeti.mem_realPoints.mp p.1.property
    have hp2 : K (p.2 : V) = p.2 := TauCeti.mem_realPoints.mp p.2.property
    rw [hv', map_add, hp1, map_smulₛₗ, hp2, Complex.conj_I, neg_smul, ← sub_eq_add_neg]
    exact W.sub_mem p.1.val.property (W.smul_mem Complex.I p.2.val.property)
  · intro hW
    let KW : ↥(W.restrictScalars ℝ) →ₗ⋆[ℂ] ↥(W.restrictScalars ℝ) :=
      { toFun := fun v ↦ ⟨K (v : V), hW v v.property⟩
        map_add' := fun u v ↦ Subtype.ext (map_add K (u : V) (v : V))
        map_smul' := fun c v ↦ Subtype.ext (show K (c • (v : V)) =
          (starRingEnd ℂ c) • K (v : V) from map_smulₛₗ K c (v : V)) }
    refine isRealForm_of_eq_conjFixed (K := KW) (fun v ↦ Subtype.ext (hK (v : V))) ?_ ?_
    · intro v hv
      exact Subtype.ext (TauCeti.mem_realPoints.mp hv)
    · intro v hv
      exact TauCeti.mem_realPoints.mpr (congrArg Subtype.val hv)

/-- If a complex submodule `W` is stabilized by a conjugate-linear involution `K`, then
`(TauCeti.realPoints K).comap (W.restrictScalars ℝ).subtype` is a real form of `W`. -/
theorem isRealForm_comap_realPoints {V : Type*} [AddCommGroup V] [Module ℂ V]
    {K : V →ₗ⋆[ℂ] V} (hK : Function.Involutive K) {W : Submodule ℂ V}
    (hW : ∀ v ∈ W, K v ∈ W) :
    ((TauCeti.realPoints K).comap (W.restrictScalars ℝ).subtype).IsRealForm :=
  (isRealForm_comap_realPoints_iff hK W).mpr hW

end Conjugation

end Submodule

/-! ### 3. Real Forms of Complex Lie Algebras -/

namespace LieSubalgebra

section RestrictScalars

/-- Scalar restriction of a Lie subalgebra `H : LieSubalgebra S L` along a compatible scalar ring
`R` acting on `S`. -/
@[expose] def restrictScalars (R : Type*) {S L : Type*} [CommRing R] [CommRing S] [LieRing L]
    [LieAlgebra S L] [LieAlgebra R L] [SMul R S] [IsScalarTower R S L]
    (H : LieSubalgebra S L) : LieSubalgebra R L where
  __ := (H : Submodule S L).restrictScalars R
  lie_mem' := H.lie_mem'

@[simp]
theorem restrictScalars_toSubmodule (R : Type*) {S L : Type*} [CommRing R] [CommRing S]
    [LieRing L] [LieAlgebra S L] [LieAlgebra R L] [SMul R S] [IsScalarTower R S L]
    (H : LieSubalgebra S L) :
    (H.restrictScalars R : Submodule R L) = (H : Submodule S L).restrictScalars R :=
  rfl

@[simp, grind =]
theorem mem_restrictScalars (R : Type*) {S L : Type*} [CommRing R] [CommRing S] [LieRing L]
    [LieAlgebra S L] [LieAlgebra R L] [SMul R S] [IsScalarTower R S L]
    (H : LieSubalgebra S L) (x : L) : x ∈ H.restrictScalars R ↔ x ∈ H :=
  Iff.rfl

@[simp]
theorem restrictScalars_le {R S L : Type*} [CommRing R] [CommRing S] [LieRing L]
    [LieAlgebra S L] [LieAlgebra R L] [SMul R S] [IsScalarTower R S L]
    {H₁ H₂ : LieSubalgebra S L} :
    H₁.restrictScalars R ≤ H₂.restrictScalars R ↔ H₁ ≤ H₂ :=
  Iff.rfl

end RestrictScalars

section LieRealForm

variable {L L' : Type*} [LieRing L] [LieAlgebra ℝ L] [LieAlgebra ℂ L] [IsScalarTower ℝ ℂ L]
  [LieRing L'] [LieAlgebra ℝ L'] [LieAlgebra ℂ L'] [IsScalarTower ℝ ℂ L']

/-- A real Lie subalgebra `Lℝ` of a complex Lie algebra `L` is a *Lie real form* of `L` when its
underlying real submodule is a real form of `L`. -/
@[expose] def IsLieRealForm (Lℝ : LieSubalgebra ℝ L) : Prop :=
  (Lℝ : Submodule ℝ L).IsRealForm

/-- Definitional expansion of `LieSubalgebra.IsLieRealForm`. -/
theorem isLieRealForm_def (Lℝ : LieSubalgebra ℝ L) :
    Lℝ.IsLieRealForm = (Lℝ : Submodule ℝ L).IsRealForm :=
  rfl

/-- Logical characterization of `LieSubalgebra.IsLieRealForm`. -/
theorem isLieRealForm_iff (Lℝ : LieSubalgebra ℝ L) :
    Lℝ.IsLieRealForm ↔ (Lℝ : Submodule ℝ L).IsRealForm :=
  Iff.rfl

/-- The underlying submodule of a Lie real form is a real form of `L`. -/
theorem IsLieRealForm.isRealForm {Lℝ : LieSubalgebra ℝ L} (h : Lℝ.IsLieRealForm) :
    (Lℝ : Submodule ℝ L).IsRealForm :=
  h

/-- A Lie real form `Lℝ` exhibits `L` as the base change `ℂ ⊗[ℝ] Lℝ`. -/
theorem IsLieRealForm.isBaseChange {Lℝ : LieSubalgebra ℝ L} (h : Lℝ.IsLieRealForm) :
    IsBaseChange ℂ (Lℝ.incl : Lℝ →ₗ[ℝ] L) :=
  h.isRealForm.isBaseChange

/-- Explicit complex Lie algebra isomorphism `ℂ ⊗[ℝ] Lℝ ≃ₗ⁅ℂ⁆ L` induced by a Lie real form `Lℝ`.
-/
noncomputable def IsLieRealForm.complexificationLieEquiv {Lℝ : LieSubalgebra ℝ L}
    (h : Lℝ.IsLieRealForm) : (ℂ ⊗[ℝ] Lℝ) ≃ₗ⁅ℂ⁆ L :=
  h.isBaseChange.lieEquiv

@[simp, grind =]
theorem IsLieRealForm.complexificationLieEquiv_tmul {Lℝ : LieSubalgebra ℝ L}
    (h : Lℝ.IsLieRealForm) (c : ℂ) (x : Lℝ) :
    h.complexificationLieEquiv (c ⊗ₜ[ℝ] x) = c • (x : L) :=
  h.isBaseChange.lieEquiv_tmul c x

@[simp]
theorem IsLieRealForm.complexificationLieEquiv_symm_coe {Lℝ : LieSubalgebra ℝ L}
    (h : Lℝ.IsLieRealForm) (x : Lℝ) :
    h.complexificationLieEquiv.symm (x : L) = 1 ⊗ₜ[ℝ] x :=
  h.isBaseChange.lieEquiv_symm_apply x

/-- A Lie real form `Lℝ` is finite-dimensional over `ℝ` if and only if `L` is finite-dimensional
over `ℂ`. -/
theorem IsLieRealForm.finiteDimensional_iff {Lℝ : LieSubalgebra ℝ L} (h : Lℝ.IsLieRealForm) :
    FiniteDimensional ℝ Lℝ ↔ FiniteDimensional ℂ L :=
  h.isRealForm.finiteDimensional_iff

/-- A Lie real form `Lℝ` of a complex Lie algebra `L` has real dimension equal to the complex
dimension of `L`. -/
theorem IsLieRealForm.finrank_eq {Lℝ : LieSubalgebra ℝ L} (h : Lℝ.IsLieRealForm) :
    Module.finrank ℝ Lℝ = Module.finrank ℂ L :=
  h.isRealForm.finrank_eq

/-- A `ℂ`-Lie algebra isomorphism carries Lie real forms to Lie real forms. -/
theorem IsLieRealForm.map_lieEquiv {Lℝ : LieSubalgebra ℝ L} (h : Lℝ.IsLieRealForm)
    (e : L ≃ₗ⁅ℂ⁆ L') :
    (Lℝ.map (⟨(e.toLinearMap.restrictScalars ℝ),
      fun {x y} ↦ e.map_lie x y⟩ : L →ₗ⁅ℝ⁆ L')).IsLieRealForm := by
  rw [isLieRealForm_iff]
  exact h.isRealForm.map_linearEquiv e.toLinearEquiv

/-- A real Lie subalgebra `Lℝ` of `L` is a *Lie real form of* a complex Lie subalgebra `H` of `L`
when `Lℝ ≤ H.restrictScalars ℝ` and the preimage of `Lℝ` in `H` is a real form of `H`. -/
@[expose] def IsLieRealFormOf (Lℝ : LieSubalgebra ℝ L) (H : LieSubalgebra ℂ L) : Prop :=
  Lℝ ≤ H.restrictScalars ℝ ∧
    ((Lℝ : Submodule ℝ L).comap (H.toSubmodule.restrictScalars ℝ).subtype).IsRealForm

/-- Definitional expansion of `LieSubalgebra.IsLieRealFormOf`. -/
theorem isLieRealFormOf_def (Lℝ : LieSubalgebra ℝ L) (H : LieSubalgebra ℂ L) :
    Lℝ.IsLieRealFormOf H =
      (Lℝ ≤ H.restrictScalars ℝ ∧
        ((Lℝ : Submodule ℝ L).comap (H.toSubmodule.restrictScalars ℝ).subtype).IsRealForm) :=
  rfl

/-- Logical characterization of `LieSubalgebra.IsLieRealFormOf`. -/
theorem isLieRealFormOf_iff (Lℝ : LieSubalgebra ℝ L) (H : LieSubalgebra ℂ L) :
    Lℝ.IsLieRealFormOf H ↔
      Lℝ ≤ H.restrictScalars ℝ ∧
        ((Lℝ : Submodule ℝ L).comap (H.toSubmodule.restrictScalars ℝ).subtype).IsRealForm :=
  Iff.rfl

/-- A Lie real form `Lℝ` of `H` is contained in `H`. -/
theorem IsLieRealFormOf.le {Lℝ : LieSubalgebra ℝ L} {H : LieSubalgebra ℂ L}
    (h : Lℝ.IsLieRealFormOf H) : Lℝ ≤ H.restrictScalars ℝ :=
  h.1

/-- The underlying preimage submodule of `Lℝ` inside `H` is a real form of `H`. -/
theorem IsLieRealFormOf.isRealForm_comap {Lℝ : LieSubalgebra ℝ L} {H : LieSubalgebra ℂ L}
    (h : Lℝ.IsLieRealFormOf H) :
    ((Lℝ : Submodule ℝ L).comap (H.toSubmodule.restrictScalars ℝ).subtype).IsRealForm :=
  h.2

private noncomputable def isLieRealFormOfComapEquiv {Lℝ : LieSubalgebra ℝ L} {H : LieSubalgebra ℂ L}
    (hle : Lℝ ≤ H.restrictScalars ℝ) :
    Lℝ ≃ₗ[ℝ] ↥((Lℝ : Submodule ℝ L).comap (H.toSubmodule.restrictScalars ℝ).subtype) where
  toFun x := ⟨⟨(x : L), hle x.property⟩, x.property⟩
  invFun y := ⟨(y : L), y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- When `Lℝ.IsLieRealFormOf H`, the corestricted inclusion `Lℝ →ₗ[ℝ] H` exhibits `H` as the
complexification `ℂ ⊗[ℝ] Lℝ`. -/
theorem IsLieRealFormOf.isBaseChange_codRestrict {Lℝ : LieSubalgebra ℝ L} {H : LieSubalgebra ℂ L}
    (h : Lℝ.IsLieRealFormOf H) :
    IsBaseChange ℂ
      (((Lℝ.incl : Lℝ →ₗ[ℝ] L)).codRestrict (H.toSubmodule.restrictScalars ℝ)
        fun x ↦ h.le x.property) := by
  have hbc := h.isRealForm_comap.isBaseChange
  refine IsBaseChange.of_equiv
    (((isLieRealFormOfComapEquiv h.le).baseChange ℝ ℂ _ _).trans hbc.equiv) fun x ↦ ?_
  apply Subtype.ext
  change (hbc.equiv (1 ⊗ₜ[ℝ] isLieRealFormOfComapEquiv h.le x) : L) = (x : L)
  rw [IsBaseChange.equiv_tmul, one_smul]
  rfl

/-- Explicit complex Lie algebra isomorphism `ℂ ⊗[ℝ] Lℝ ≃ₗ⁅ℂ⁆ H` induced by `Lℝ.IsLieRealFormOf H`.
-/
noncomputable def IsLieRealFormOf.complexificationLieEquiv {Lℝ : LieSubalgebra ℝ L}
    {H : LieSubalgebra ℂ L} (h : Lℝ.IsLieRealFormOf H) : (ℂ ⊗[ℝ] Lℝ) ≃ₗ⁅ℂ⁆ H :=
  h.isBaseChange_codRestrict.lieEquivOfCodRestrict

@[simp, grind =]
theorem IsLieRealFormOf.coe_complexificationLieEquiv_tmul {Lℝ : LieSubalgebra ℝ L}
    {H : LieSubalgebra ℂ L} (h : Lℝ.IsLieRealFormOf H) (c : ℂ) (x : Lℝ) :
    (h.complexificationLieEquiv (c ⊗ₜ[ℝ] x) : L) = c • (x : L) :=
  IsBaseChange.coe_lieEquivOfCodRestrict_tmul _ c x

/-- If `Lℝ.IsLieRealFormOf H`, then `Lℝ` is finite-dimensional over `ℝ` if and only if `H` is
finite-dimensional over `ℂ`. -/
theorem IsLieRealFormOf.finiteDimensional_iff {Lℝ : LieSubalgebra ℝ L} {H : LieSubalgebra ℂ L}
    (h : Lℝ.IsLieRealFormOf H) :
    FiniteDimensional ℝ Lℝ ↔ FiniteDimensional ℂ H := by
  have hsub := h.isRealForm_comap.finiteDimensional_iff
  have heq : FiniteDimensional ℝ Lℝ ↔
      FiniteDimensional ℝ ↥((Lℝ : Submodule ℝ L).comap (H.toSubmodule.restrictScalars ℝ).subtype) :=
    ⟨fun _ ↦ Module.Finite.equiv (isLieRealFormOfComapEquiv h.le),
      fun _ ↦ Module.Finite.equiv (isLieRealFormOfComapEquiv h.le).symm⟩
  have hH : FiniteDimensional ℂ ↥(H.toSubmodule.restrictScalars ℝ) ↔ FiniteDimensional ℂ H :=
    ⟨fun _ ↦ Module.Finite.equiv (H.toSubmodule.restrictScalarsEquiv ℝ),
      fun _ ↦ Module.Finite.equiv (H.toSubmodule.restrictScalarsEquiv ℝ).symm⟩
  exact heq.trans (hsub.trans hH)

/-- A Lie real form `Lℝ` of `H` has real dimension equal to `Module.finrank ℂ H`. -/
theorem IsLieRealFormOf.finrank_eq {Lℝ : LieSubalgebra ℝ L} {H : LieSubalgebra ℂ L}
    (h : Lℝ.IsLieRealFormOf H) :
    Module.finrank ℝ Lℝ = Module.finrank ℂ H := by
  rw [(isLieRealFormOfComapEquiv h.le).finrank_eq, h.isRealForm_comap.finrank_eq]
  change Module.finrank ℂ ↥(H.toSubmodule.restrictScalars ℝ) = Module.finrank ℂ H
  exact (H.toSubmodule.restrictScalarsEquiv ℝ).finrank_eq

/-- `Lℝ` is a Lie real form of `⊤ : LieSubalgebra ℂ L` if and only if `Lℝ.IsLieRealForm`. -/
theorem isLieRealFormOf_top_iff (Lℝ : LieSubalgebra ℝ L) :
    Lℝ.IsLieRealFormOf ⊤ ↔ Lℝ.IsLieRealForm := by
  let e : ↥((⊤ : LieSubalgebra ℂ L).toSubmodule.restrictScalars ℝ) ≃ₗ[ℂ] L :=
    ((⊤ : LieSubalgebra ℂ L).toSubmodule.restrictScalarsEquiv ℝ).trans Submodule.topEquiv
  have hmap : (((Lℝ : Submodule ℝ L).comap
      ((⊤ : LieSubalgebra ℂ L).toSubmodule.restrictScalars ℝ).subtype).map
        ((e : ↥((⊤ : LieSubalgebra ℂ L).toSubmodule.restrictScalars ℝ) →ₗ[ℂ] L).restrictScalars
          ℝ)) = (Lℝ : Submodule ℝ L) := by
    ext x
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
      LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap, e]
    refine ⟨?_, fun hx ↦ ⟨⟨x, Submodule.mem_top⟩, hx, rfl⟩⟩
    rintro ⟨⟨y, _⟩, hy, rfl⟩
    exact hy
  rw [isLieRealFormOf_iff, isLieRealForm_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨le_top, ?_⟩⟩
  · have h' := h.2.map_linearEquiv e
    rwa [hmap] at h'
  · rw [← e.isRealForm_map_iff, hmap]
    exact h

end LieRealForm

section ConjFixedLie

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [LieAlgebra ℂ L] [IsScalarTower ℝ ℂ L]

/-- The real Lie subalgebra `{x | K x = x}` fixed by a bracket-preserving conjugate-linear
endomorphism `K : L →ₗ⋆[ℂ] L`. -/
@[expose] def conjFixedLieSubalgebra (K : L →ₗ⋆[ℂ] L)
    (hlie : ∀ x y : L, K ⁅x, y⁆ = ⁅K x, K y⁆) : LieSubalgebra ℝ L where
  carrier := {x | K x = x}
  zero_mem' := map_zero K
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [map_add, hx, hy]
  smul_mem' r {x} hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [← algebraMap_smul ℂ r x, map_smulₛₗ, Complex.coe_algebraMap, Complex.conj_ofReal, hx,
      ← Complex.coe_algebraMap, algebraMap_smul]
  lie_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [hlie, hx, hy]

@[simp, grind =]
theorem mem_conjFixedLieSubalgebra {K : L →ₗ⋆[ℂ] L}
    (hlie : ∀ x y : L, K ⁅x, y⁆ = ⁅K x, K y⁆) {x : L} :
    x ∈ conjFixedLieSubalgebra K hlie ↔ K x = x :=
  Iff.rfl

/-- The fixed Lie subalgebra of a conjugate-linear Lie involution is a Lie real form. -/
theorem isLieRealForm_conjFixedLieSubalgebra {K : L →ₗ⋆[ℂ] L}
    (hK : Function.Involutive K) (hlie : ∀ x y : L, K ⁅x, y⁆ = ⁅K x, K y⁆) :
    (conjFixedLieSubalgebra K hlie).IsLieRealForm :=
  Submodule.isRealForm_of_eq_conjFixed hK (fun _ hx ↦ hx) (fun _ hx ↦ hx)

/-- For any complex Lie subalgebra `H` of `L` and conjugate-linear Lie involution `K`,
`H.restrictScalars ℝ ⊓ conjFixedLieSubalgebra K hlie` is a Lie real form of `H` if and only if
`H` is stabilized by `K`. -/
theorem isLieRealFormOf_inf_conjFixedLieSubalgebra_iff {K : L →ₗ⋆[ℂ] L}
    (hK : Function.Involutive K) (hlie : ∀ x y : L, K ⁅x, y⁆ = ⁅K x, K y⁆)
    (H : LieSubalgebra ℂ L) :
    (H.restrictScalars ℝ ⊓ conjFixedLieSubalgebra K hlie).IsLieRealFormOf H ↔
      ∀ x ∈ H, K x ∈ H := by
  rw [isLieRealFormOf_iff, and_iff_right inf_le_left]
  constructor
  · intro hW x hx
    obtain ⟨p, hp, -⟩ := hW.existsUnique_add ⟨x, hx⟩
    have hx' : x = (p.1 : L) + Complex.I • (p.2 : L) := congrArg Subtype.val hp
    have hp1 : K (p.1 : L) = p.1 := p.1.property.2
    have hp2 : K (p.2 : L) = p.2 := p.2.property.2
    rw [hx', map_add, hp1, map_smulₛₗ, hp2, Complex.conj_I, neg_smul, ← sub_eq_add_neg]
    exact H.sub_mem p.1.val.property (H.smul_mem Complex.I p.2.val.property)
  · intro hH
    let KH : ↥(H.toSubmodule.restrictScalars ℝ) →ₗ⋆[ℂ] ↥(H.toSubmodule.restrictScalars ℝ) :=
      { toFun := fun x ↦ ⟨K (x : L), hH x x.property⟩
        map_add' := fun x y ↦ Subtype.ext (map_add K (x : L) (y : L))
        map_smul' := fun c x ↦ Subtype.ext (show K (c • (x : L)) =
          (starRingEnd ℂ c) • K (x : L) from map_smulₛₗ K c (x : L)) }
    refine Submodule.isRealForm_of_eq_conjFixed (K := KH) (fun x ↦ Subtype.ext (hK (x : L))) ?_ ?_
    · intro x hx
      exact Subtype.ext hx.2
    · intro x hx
      exact ⟨x.property, congrArg Subtype.val hx⟩

/-- If a complex Lie subalgebra `H` of `L` is stabilized by a conjugate-linear Lie involution `K`,
then `H.restrictScalars ℝ ⊓ conjFixedLieSubalgebra K hlie` is a Lie real form of `H`. -/
theorem isLieRealFormOf_inf_conjFixedLieSubalgebra {K : L →ₗ⋆[ℂ] L}
    (hK : Function.Involutive K) (hlie : ∀ x y : L, K ⁅x, y⁆ = ⁅K x, K y⁆)
    {H : LieSubalgebra ℂ L} (hH : ∀ x ∈ H, K x ∈ H) :
    (H.restrictScalars ℝ ⊓ conjFixedLieSubalgebra K hlie).IsLieRealFormOf H :=
  (isLieRealFormOf_inf_conjFixedLieSubalgebra_iff hK hlie H).mpr hH

/-- When a complex Lie subalgebra `H` of `L` is stabilized by a conjugate-linear Lie involution
`K`, `H.restrictScalars ℝ ⊓ conjFixedLieSubalgebra K hlie` has real dimension equal to
`Module.finrank ℂ H`. -/
theorem finrank_inf_conjFixedLieSubalgebra_eq {K : L →ₗ⋆[ℂ] L}
    (hK : Function.Involutive K) (hlie : ∀ x y : L, K ⁅x, y⁆ = ⁅K x, K y⁆)
    {H : LieSubalgebra ℂ L} (hH : ∀ x ∈ H, K x ∈ H) :
    Module.finrank ℝ ↥(H.restrictScalars ℝ ⊓ conjFixedLieSubalgebra K hlie) =
      Module.finrank ℂ H :=
  (isLieRealFormOf_inf_conjFixedLieSubalgebra hK hlie hH).finrank_eq

/-- Complexification Lie algebra isomorphism
`ℂ ⊗[ℝ] (H.restrictScalars ℝ ⊓ conjFixedLieSubalgebra K hlie) ≃ₗ⁅ℂ⁆ H` for any complex Lie
subalgebra `H` stabilized by a conjugate-linear Lie involution `K`. -/
noncomputable def complexificationInfConjFixedLieEquiv {K : L →ₗ⋆[ℂ] L}
    (hK : Function.Involutive K) (hlie : ∀ x y : L, K ⁅x, y⁆ = ⁅K x, K y⁆)
    {H : LieSubalgebra ℂ L} (hH : ∀ x ∈ H, K x ∈ H) :
    (ℂ ⊗[ℝ] ↥(H.restrictScalars ℝ ⊓ conjFixedLieSubalgebra K hlie)) ≃ₗ⁅ℂ⁆ H :=
  (isLieRealFormOf_inf_conjFixedLieSubalgebra hK hlie hH).complexificationLieEquiv

@[simp, grind =]
theorem coe_complexificationInfConjFixedLieEquiv_tmul {K : L →ₗ⋆[ℂ] L}
    (hK : Function.Involutive K) (hlie : ∀ x y : L, K ⁅x, y⁆ = ⁅K x, K y⁆)
    {H : LieSubalgebra ℂ L} (hH : ∀ x ∈ H, K x ∈ H) (c : ℂ)
    (x : ↥(H.restrictScalars ℝ ⊓ conjFixedLieSubalgebra K hlie)) :
    (complexificationInfConjFixedLieEquiv hK hlie hH (c ⊗ₜ[ℝ] x) : L) = c • (x : L) :=
  IsLieRealFormOf.coe_complexificationLieEquiv_tmul _ c x

end ConjFixedLie

end LieSubalgebra

/-! ### 4. Matrix Vector and Lie Conjugation Involutions -/

section MatrixConjugation

open scoped Matrix

private lemma map_star_map_star {n : Type*} (A : Matrix n n ℂ) :
    (A.map star).map star = A := by
  ext i j
  simp

private lemma map_star_smul {n : Type*} (c : ℂ) (A : Matrix n n ℂ) :
    (c • A).map star = star c • A.map star := by
  ext i j
  simp

section Vec

variable {n : Type*} [Fintype n]

private lemma star_mulVec_eq_map_star (J : Matrix n n ℂ) (z : n → ℂ) :
    star (J *ᵥ z) = J.map star *ᵥ star z := by
  ext i
  simp [Matrix.mulVec, dotProduct]

namespace LinearMap

/-- The conjugate-linear map `z ↦ J *ᵥ star z` on `n → ℂ` determined by `J : Matrix n n ℂ`. -/
@[expose] def matrixVecConjInvolution (J : Matrix n n ℂ) : (n → ℂ) →ₗ⋆[ℂ] (n → ℂ) where
  toFun z := J *ᵥ star z
  map_add' z w := by simp [Matrix.mulVec_add]
  map_smul' c z := by
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

/-- Definitional expansion of `LinearMap.matrixVecConjInvolution`. -/
theorem matrixVecConjInvolution_def (J : Matrix n n ℂ) :
    ⇑(matrixVecConjInvolution J) = fun z ↦ J *ᵥ star z :=
  rfl

/-- Evaluation of `LinearMap.matrixVecConjInvolution J` at a vector `z : n → ℂ`. -/
@[simp, grind =]
theorem matrixVecConjInvolution_apply (J : Matrix n n ℂ) (z : n → ℂ) :
    matrixVecConjInvolution J z = J *ᵥ star z :=
  rfl

variable [DecidableEq n]

/-- When `J * J.map star = 1`, `LinearMap.matrixVecConjInvolution J` is involutive. -/
theorem matrixVecConjInvolution_apply_apply {J : Matrix n n ℂ} (hJ : J * J.map star = 1)
    (z : n → ℂ) :
    matrixVecConjInvolution J (matrixVecConjInvolution J z) = z := by
  simp only [matrixVecConjInvolution_apply, star_mulVec_eq_map_star, star_star,
    Matrix.mulVec_mulVec, hJ, Matrix.one_mulVec]

/-- When `J * J.map star = 1`, `LinearMap.matrixVecConjInvolution J` is an involution. -/
theorem matrixVecConjInvolution_involutive {J : Matrix n n ℂ} (hJ : J * J.map star = 1) :
    Function.Involutive (matrixVecConjInvolution J) :=
  matrixVecConjInvolution_apply_apply hJ

end LinearMap

namespace Submodule

/-- The real subspace `{z : n → ℂ | J *ᵥ star z = z}` fixed by `matrixVecConjInvolution J`. -/
@[expose] noncomputable def matrixVecRealForm (J : Matrix n n ℂ) : Submodule ℝ (n → ℂ) :=
  TauCeti.realPoints (LinearMap.matrixVecConjInvolution J)

/-- Definitional expansion of `Submodule.matrixVecRealForm`. -/
theorem matrixVecRealForm_def (J : Matrix n n ℂ) :
    matrixVecRealForm J = TauCeti.realPoints (LinearMap.matrixVecConjInvolution J) :=
  rfl

/-- Membership in `Submodule.matrixVecRealForm J` is the equation `J *ᵥ star z = z`. -/
@[simp, grind =]
theorem mem_matrixVecRealForm (J : Matrix n n ℂ) (z : n → ℂ) :
    z ∈ matrixVecRealForm J ↔ J *ᵥ star z = z := by
  rw [matrixVecRealForm_def, TauCeti.mem_realPoints, LinearMap.matrixVecConjInvolution_apply]

variable [DecidableEq n]

/-- When `J * J.map star = 1`, `Submodule.matrixVecRealForm J` is a real form of `n → ℂ`. -/
theorem isRealForm_matrixVecRealForm {J : Matrix n n ℂ} (hJ : J * J.map star = 1) :
    (matrixVecRealForm J).IsRealForm :=
  isRealForm_realPoints (LinearMap.matrixVecConjInvolution_involutive hJ)

/-- When `J * J.map star = 1`, `Submodule.matrixVecRealForm J` has real dimension `Fintype.card n`.
-/
theorem finrank_matrixVecRealForm {J : Matrix n n ℂ} (hJ : J * J.map star = 1) :
    Module.finrank ℝ (matrixVecRealForm J) = Fintype.card n := by
  rw [(isRealForm_matrixVecRealForm hJ).finrank_eq, Module.finrank_pi]

end Submodule

end Vec

section Lie

variable {n : Type*} [Fintype n]

private lemma map_star_mul (A B : Matrix n n ℂ) :
    (A * B).map star = A.map star * B.map star := by
  ext i j
  simp [Matrix.mul_apply]

namespace LinearMap

/-- The conjugate-linear map `A ↦ J * A.map star * J.map star` on `Matrix n n ℂ` determined by
`J : Matrix n n ℂ`. -/
@[expose] def matrixLieConjInvolution (J : Matrix n n ℂ) : Matrix n n ℂ →ₗ⋆[ℂ] Matrix n n ℂ where
  toFun A := J * A.map star * J.map star
  map_add' A B := by simp [Matrix.map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by
    simp only [map_star_smul, Matrix.mul_smul, Matrix.smul_mul]
    rfl

/-- Definitional expansion of `LinearMap.matrixLieConjInvolution`. -/
theorem matrixLieConjInvolution_def (J : Matrix n n ℂ) :
    ⇑(matrixLieConjInvolution J) = fun A ↦ J * A.map star * J.map star :=
  rfl

/-- Evaluation of `LinearMap.matrixLieConjInvolution J` at a matrix `A : Matrix n n ℂ`. -/
@[simp, grind =]
theorem matrixLieConjInvolution_apply (J A : Matrix n n ℂ) :
    matrixLieConjInvolution J A = J * A.map star * J.map star :=
  rfl

end LinearMap

variable [DecidableEq n]

private lemma map_star_mul_eq_one {J : Matrix n n ℂ} (hJ : J * J.map star = 1) :
    J.map star * J = 1 := by
  rw [← Matrix.inv_eq_right_inv hJ]
  exact Matrix.nonsing_inv_mul J (Matrix.isUnit_det_of_right_inverse hJ)

namespace LinearMap

/-- When `J * J.map star = 1`, `matrixLieConjInvolution J A = J * A.map star * J⁻¹`. -/
theorem matrixLieConjInvolution_eq_mul_inv {J : Matrix n n ℂ} (hJ : J * J.map star = 1)
    (A : Matrix n n ℂ) :
    matrixLieConjInvolution J A = J * A.map star * J⁻¹ := by
  rw [matrixLieConjInvolution_apply, Matrix.inv_eq_right_inv hJ]

/-- When `J * J.map star = 1`, `LinearMap.matrixLieConjInvolution J` is involutive. -/
theorem matrixLieConjInvolution_apply_apply {J : Matrix n n ℂ} (hJ : J * J.map star = 1)
    (A : Matrix n n ℂ) :
    matrixLieConjInvolution J (matrixLieConjInvolution J A) = A := by
  simp only [matrixLieConjInvolution_apply, map_star_mul, map_star_map_star]
  calc
    J * (J.map star * A * J) * J.map star
      = (J * J.map star) * A * (J * J.map star) := by simp only [Matrix.mul_assoc]
    _ = A := by rw [hJ, Matrix.one_mul, Matrix.mul_one]

/-- When `J * J.map star = 1`, `LinearMap.matrixLieConjInvolution J` is an involution. -/
theorem matrixLieConjInvolution_involutive {J : Matrix n n ℂ} (hJ : J * J.map star = 1) :
    Function.Involutive (matrixLieConjInvolution J) :=
  matrixLieConjInvolution_apply_apply hJ

/-- When `J * J.map star = 1`, `matrixLieConjInvolution J` preserves matrix multiplication. -/
theorem matrixLieConjInvolution_mul {J : Matrix n n ℂ} (hJ : J * J.map star = 1)
    (A B : Matrix n n ℂ) :
    matrixLieConjInvolution J (A * B) =
      matrixLieConjInvolution J A * matrixLieConjInvolution J B := by
  have hJ' := map_star_mul_eq_one hJ
  simp only [matrixLieConjInvolution_apply, map_star_mul]
  calc
    J * (A.map star * B.map star) * J.map star
      = J * A.map star * 1 * B.map star * J.map star := by
          simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = J * A.map star * (J.map star * J) * B.map star * J.map star := by rw [hJ']
    _ = (J * A.map star * J.map star) * (J * B.map star * J.map star) := by
          simp only [Matrix.mul_assoc]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- When `J * J.map star = 1`, `matrixLieConjInvolution J` preserves the commutator Lie bracket.
-/
theorem matrixLieConjInvolution_lie {J : Matrix n n ℂ} (hJ : J * J.map star = 1)
    (A B : Matrix n n ℂ) :
    matrixLieConjInvolution J ⁅A, B⁆ =
      ⁅matrixLieConjInvolution J A, matrixLieConjInvolution J B⁆ := by
  change matrixLieConjInvolution J (A * B - B * A) =
    matrixLieConjInvolution J A * matrixLieConjInvolution J B -
      matrixLieConjInvolution J B * matrixLieConjInvolution J A
  rw [map_sub, matrixLieConjInvolution_mul hJ, matrixLieConjInvolution_mul hJ]

/-- Compatibility of `matrixVecConjInvolution J` and `matrixLieConjInvolution J` under
matrix-vector multiplication. -/
theorem matrixVecConjInvolution_mulVec {J : Matrix n n ℂ} (hJ : J * J.map star = 1)
    (A : Matrix n n ℂ) (z : n → ℂ) :
    matrixVecConjInvolution J (A *ᵥ z) =
      matrixLieConjInvolution J A *ᵥ matrixVecConjInvolution J z := by
  have hJ' := map_star_mul_eq_one hJ
  simp only [matrixVecConjInvolution_apply, matrixLieConjInvolution_apply,
    star_mulVec_eq_map_star, Matrix.mulVec_mulVec]
  rw [Matrix.mul_assoc (J * A.map star) (J.map star) J, hJ', Matrix.mul_one]

end LinearMap

namespace LieSubalgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The real Lie subalgebra `{A : Matrix n n ℂ | J * A.map star * J.map star = A}` fixed by
`LinearMap.matrixLieConjInvolution J` when `J * J.map star = 1`. -/
@[expose] noncomputable def matrixLieRealForm (J : Matrix n n ℂ) (hJ : J * J.map star = 1) :
    LieSubalgebra ℝ (Matrix n n ℂ) :=
  conjFixedLieSubalgebra (LinearMap.matrixLieConjInvolution J)
    (LinearMap.matrixLieConjInvolution_lie hJ)

@[simp]
theorem matrixLieRealForm_toSubmodule (J : Matrix n n ℂ) (hJ : J * J.map star = 1) :
    (matrixLieRealForm J hJ : Submodule ℝ (Matrix n n ℂ)) =
      TauCeti.realPoints (LinearMap.matrixLieConjInvolution J) := by
  ext A
  rw [LieSubalgebra.mem_toSubmodule, matrixLieRealForm, mem_conjFixedLieSubalgebra,
    TauCeti.mem_realPoints]

/-- Membership in `LieSubalgebra.matrixLieRealForm J hJ` is the equation
`J * A.map star * J.map star = A`. -/
@[simp, grind =]
theorem mem_matrixLieRealForm {J : Matrix n n ℂ} (hJ : J * J.map star = 1)
    (A : Matrix n n ℂ) :
    A ∈ matrixLieRealForm J hJ ↔ J * A.map star * J.map star = A :=
  Iff.rfl

/-- Membership in `LieSubalgebra.matrixLieRealForm J hJ` expressed via `J⁻¹`. -/
theorem mem_matrixLieRealForm_iff_mul_inv {J : Matrix n n ℂ} (hJ : J * J.map star = 1)
    (A : Matrix n n ℂ) :
    A ∈ matrixLieRealForm J hJ ↔ J * A.map star * J⁻¹ = A := by
  rw [mem_matrixLieRealForm, Matrix.inv_eq_right_inv hJ]

/-- Matrices in `matrixLieRealForm J hJ` preserve `Submodule.matrixVecRealForm J`. -/
theorem mulVec_mem_matrixVecRealForm_of_mem {J : Matrix n n ℂ} (hJ : J * J.map star = 1)
    {A : Matrix n n ℂ} (hA : A ∈ matrixLieRealForm J hJ)
    {z : n → ℂ} (hz : z ∈ Submodule.matrixVecRealForm J) :
    A *ᵥ z ∈ Submodule.matrixVecRealForm J := by
  rw [Submodule.mem_matrixVecRealForm] at hz ⊢
  change LinearMap.matrixVecConjInvolution J (A *ᵥ z) = A *ᵥ z
  rw [LinearMap.matrixVecConjInvolution_mulVec hJ]
  have hA' : LinearMap.matrixLieConjInvolution J A = A := (mem_matrixLieRealForm hJ A).mp hA
  rw [hA', LinearMap.matrixVecConjInvolution_apply, hz]

/-- A complex matrix `A` belongs to `matrixLieRealForm J hJ` if and only if it maps
`Submodule.matrixVecRealForm J` into itself. -/
theorem mem_matrixLieRealForm_iff_forall_mulVec_mem {J : Matrix n n ℂ} (hJ : J * J.map star = 1)
    (A : Matrix n n ℂ) :
    A ∈ matrixLieRealForm J hJ ↔
      ∀ z ∈ Submodule.matrixVecRealForm J, A *ᵥ z ∈ Submodule.matrixVecRealForm J := by
  refine ⟨fun hA z hz ↦ mulVec_mem_matrixVecRealForm_of_mem hJ hA hz, fun hA ↦ ?_⟩
  have hlin : Matrix.mulVecLin (LinearMap.matrixLieConjInvolution J A) = Matrix.mulVecLin A := by
    refine LinearMap.ext_on (Submodule.isRealForm_matrixVecRealForm hJ).span_complex_eq_top
      fun z hz ↦ ?_
    have hz' : LinearMap.matrixVecConjInvolution J z = z :=
      (Submodule.mem_matrixVecRealForm J z).mp hz
    have hAz : LinearMap.matrixVecConjInvolution J (A *ᵥ z) = A *ᵥ z :=
      (Submodule.mem_matrixVecRealForm J (A *ᵥ z)).mp (hA z hz)
    simp only [Matrix.mulVecLin_apply]
    calc
      LinearMap.matrixLieConjInvolution J A *ᵥ z
        = LinearMap.matrixLieConjInvolution J A *ᵥ LinearMap.matrixVecConjInvolution J z := by
            rw [hz']
      _ = LinearMap.matrixVecConjInvolution J (A *ᵥ z) :=
            (LinearMap.matrixVecConjInvolution_mulVec hJ A z).symm
      _ = A *ᵥ z := hAz
  refine (mem_matrixLieRealForm hJ A).mpr ?_
  ext i j
  have hcol := congrFun (congrArg (fun f : (n → ℂ) →ₗ[ℂ] (n → ℂ) ↦ f (Pi.single j 1)) hlin) i
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single] at hcol
  simpa [Matrix.col_apply] using hcol

/-- `LieSubalgebra.matrixLieRealForm J hJ` is a Lie real form of `Matrix n n ℂ`. -/
theorem isLieRealForm_matrixLieRealForm {J : Matrix n n ℂ} (hJ : J * J.map star = 1) :
    (matrixLieRealForm J hJ).IsLieRealForm :=
  isLieRealForm_conjFixedLieSubalgebra
    (LinearMap.matrixLieConjInvolution_involutive hJ)
    (LinearMap.matrixLieConjInvolution_lie hJ)

/-- `LieSubalgebra.matrixLieRealForm J hJ` has real dimension `Fintype.card n * Fintype.card n`.
-/
theorem finrank_matrixLieRealForm {J : Matrix n n ℂ} (hJ : J * J.map star = 1) :
    Module.finrank ℝ (matrixLieRealForm J hJ) = Fintype.card n * Fintype.card n := by
  rw [(isLieRealForm_matrixLieRealForm hJ).finrank_eq, Module.finrank_matrix, Module.finrank_self,
    mul_one]

/-- A complex Lie subalgebra `H` of `Matrix n n ℂ` has
`H.restrictScalars ℝ ⊓ matrixLieRealForm J hJ` as a Lie real form of `H` if and only if `H` is
stabilized by `LinearMap.matrixLieConjInvolution J`. -/
theorem isLieRealFormOf_inf_matrixLieRealForm_iff {J : Matrix n n ℂ}
    (hJ : J * J.map star = 1) (H : LieSubalgebra ℂ (Matrix n n ℂ)) :
    (H.restrictScalars ℝ ⊓ matrixLieRealForm J hJ).IsLieRealFormOf H ↔
      ∀ A ∈ H, LinearMap.matrixLieConjInvolution J A ∈ H :=
  isLieRealFormOf_inf_conjFixedLieSubalgebra_iff
    (LinearMap.matrixLieConjInvolution_involutive hJ)
    (LinearMap.matrixLieConjInvolution_lie hJ) H

/-- If a complex Lie subalgebra `H` of `Matrix n n ℂ` is stabilized by
`LinearMap.matrixLieConjInvolution J`, then `H.restrictScalars ℝ ⊓ matrixLieRealForm J hJ` is a
Lie real form of `H`. -/
theorem isLieRealFormOf_inf_matrixLieRealForm {J : Matrix n n ℂ}
    (hJ : J * J.map star = 1) {H : LieSubalgebra ℂ (Matrix n n ℂ)}
    (hH : ∀ A ∈ H, LinearMap.matrixLieConjInvolution J A ∈ H) :
    (H.restrictScalars ℝ ⊓ matrixLieRealForm J hJ).IsLieRealFormOf H :=
  (isLieRealFormOf_inf_matrixLieRealForm_iff hJ H).mpr hH

/-- If a complex Lie subalgebra `H` of `Matrix n n ℂ` is stabilized by
`LinearMap.matrixLieConjInvolution J`, then `H.restrictScalars ℝ ⊓ matrixLieRealForm J hJ` has
real dimension equal to `Module.finrank ℂ H`. -/
theorem finrank_inf_matrixLieRealForm_eq {J : Matrix n n ℂ} (hJ : J * J.map star = 1)
    {H : LieSubalgebra ℂ (Matrix n n ℂ)}
    (hH : ∀ A ∈ H, LinearMap.matrixLieConjInvolution J A ∈ H) :
    Module.finrank ℝ ↥(H.restrictScalars ℝ ⊓ matrixLieRealForm J hJ) = Module.finrank ℂ H :=
  finrank_inf_conjFixedLieSubalgebra_eq
    (LinearMap.matrixLieConjInvolution_involutive hJ)
    (LinearMap.matrixLieConjInvolution_lie hJ) hH

/-- Complexification Lie algebra isomorphism
`ℂ ⊗[ℝ] (H.restrictScalars ℝ ⊓ matrixLieRealForm J hJ) ≃ₗ⁅ℂ⁆ H` for a complex Lie subalgebra
`H` of `Matrix n n ℂ` stabilized by `LinearMap.matrixLieConjInvolution J`. -/
noncomputable def complexificationInfMatrixRealFormLieEquiv {J : Matrix n n ℂ}
    (hJ : J * J.map star = 1) {H : LieSubalgebra ℂ (Matrix n n ℂ)}
    (hH : ∀ A ∈ H, LinearMap.matrixLieConjInvolution J A ∈ H) :
    (ℂ ⊗[ℝ] ↥(H.restrictScalars ℝ ⊓ matrixLieRealForm J hJ)) ≃ₗ⁅ℂ⁆ H :=
  complexificationInfConjFixedLieEquiv
    (LinearMap.matrixLieConjInvolution_involutive hJ)
    (LinearMap.matrixLieConjInvolution_lie hJ) hH

@[simp, grind =]
theorem coe_complexificationInfMatrixRealFormLieEquiv_tmul {J : Matrix n n ℂ}
    (hJ : J * J.map star = 1) {H : LieSubalgebra ℂ (Matrix n n ℂ)}
    (hH : ∀ A ∈ H, LinearMap.matrixLieConjInvolution J A ∈ H) (c : ℂ)
    (A : ↥(H.restrictScalars ℝ ⊓ matrixLieRealForm J hJ)) :
    (complexificationInfMatrixRealFormLieEquiv hJ hH (c ⊗ₜ[ℝ] A) : Matrix n n ℂ) =
      c • (A : Matrix n n ℂ) :=
  coe_complexificationInfConjFixedLieEquiv_tmul _ _ hH c A

end LieSubalgebra

end Lie

end MatrixConjugation

/-! ### 5. Basic Examples and Counterexamples -/

section Examples

namespace Submodule

/-- `ℝ ⊆ ℂ` (the real span of `1`) is a real form of `ℂ`. -/
theorem isRealForm_span_one_complex : (Submodule.span ℝ {(1 : ℂ)}).IsRealForm :=
  (isRealForm_iff_isMaximalTotallyReal _).mpr TauCeti.isMaximalTotallyReal_span_one

/-- The zero subspace `⊥` is not a real form of `ℂ`. -/
theorem not_isRealForm_bot_complex : ¬ (⊥ : Submodule ℝ ℂ).IsRealForm := by
  intro h
  have htop := h.sup_eq_top
  rw [Submodule.map_bot, bot_sup_eq] at htop
  exact one_ne_zero ((Submodule.mem_bot ℝ).mp (htop ▸ Submodule.mem_top))

/-- `⊤` as a real subspace of `ℂ` is not a real form of `ℂ` (it fails disjointness from its
`i`-image). -/
theorem not_isRealForm_top_complex : ¬ (⊤ : Submodule ℝ ℂ).IsRealForm := by
  intro h
  have hdisj := h.disjoint
  rw [Submodule.disjoint_def] at hdisj
  exact one_ne_zero (hdisj 1 Submodule.mem_top ⟨-Complex.I, Submodule.mem_top, by simp⟩)

/-- A 1-dimensional real line inside `Fin 2 → ℂ` is totally real (`Disjoint` from its `i`-image)
yet is not a real form of `Fin 2 → ℂ`. -/
theorem not_isRealForm_proper_fin_two :
    ¬ (Submodule.span ℝ {![(1 : ℂ), 0]}).IsRealForm := by
  intro h
  have hrank := h.finrank_eq
  have h1 : Module.finrank ℝ (Submodule.span ℝ {![(1 : ℂ), 0]}) = 1 :=
    finrank_span_singleton (by simp [funext_iff])
  have h2 : Module.finrank ℂ (Fin 2 → ℂ) = 2 := by simp
  rw [h1, h2] at hrank
  omega

end Submodule

namespace LieSubalgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The complex Borel subalgebra of upper-triangular `2 × 2` matrices is stabilized by entrywise
conjugation (`J = 1`), so its intersection with `gl₂(ℝ)` is a Lie real form of the Borel
subalgebra. -/
theorem isLieRealFormOf_upperBorel2_one :
    let upperBorel2 : LieSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
      { carrier := {A : Matrix (Fin 2) (Fin 2) ℂ | A 1 0 = 0}
        zero_mem' := by simp
        add_mem' := fun {A B} hA hB ↦ by change A 1 0 + B 1 0 = 0; rw [hA, hB, add_zero]
        smul_mem' := fun c {A} hA ↦ by change c * A 1 0 = 0; rw [hA, mul_zero]
        lie_mem' := fun {A B} hA hB ↦ by
          have hA' : A 1 0 = 0 := hA
          have hB' : B 1 0 = 0 := hB
          change (A * B - B * A) 1 0 = 0
          simp [Matrix.mul_apply, Fin.sum_univ_two, hA', hB'] }
    (upperBorel2.restrictScalars ℝ ⊓
        matrixLieRealForm 1 (by
          ext i j
          fin_cases i <;> fin_cases j <;> simp)).IsLieRealFormOf
      upperBorel2 := by
  intro upperBorel2
  refine isLieRealFormOf_inf_matrixLieRealForm _ fun A hA ↦ ?_
  have hA' : A 1 0 = 0 := hA
  change (LinearMap.matrixLieConjInvolution 1 A) 1 0 = 0
  simp [hA']

/-- The complex Borel subalgebra of upper-triangular `2 × 2` matrices is not stabilized by
`swap2`-conjugation, so its intersection with `matrixLieRealForm swap2` is not a Lie real form
of the Borel subalgebra. -/
theorem not_isLieRealFormOf_upperBorel2_swap :
    let upperBorel2 : LieSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
      { carrier := {A : Matrix (Fin 2) (Fin 2) ℂ | A 1 0 = 0}
        zero_mem' := by simp
        add_mem' := fun {A B} hA hB ↦ by change A 1 0 + B 1 0 = 0; rw [hA, hB, add_zero]
        smul_mem' := fun c {A} hA ↦ by change c * A 1 0 = 0; rw [hA, mul_zero]
        lie_mem' := fun {A B} hA hB ↦ by
          have hA' : A 1 0 = 0 := hA
          have hB' : B 1 0 = 0 := hB
          change (A * B - B * A) 1 0 = 0
          simp [Matrix.mul_apply, Fin.sum_univ_two, hA', hB'] }
    let swap2 : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1
    ¬ (upperBorel2.restrictScalars ℝ ⊓
        matrixLieRealForm swap2 (by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [swap2, Matrix.mul_apply, Fin.sum_univ_two])).IsLieRealFormOf
        upperBorel2 := by
  intro upperBorel2 swap2
  rw [isLieRealFormOf_inf_matrixLieRealForm_iff _ upperBorel2]
  push Not
  refine ⟨Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ), by simp [upperBorel2], ?_⟩
  intro hmem
  have h10 :
      (LinearMap.matrixLieConjInvolution swap2 (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)))
        1 0 = 0 :=
    hmem
  simp [swap2, Matrix.mul_apply, Fin.sum_univ_two] at h10

end LieSubalgebra

end Examples
