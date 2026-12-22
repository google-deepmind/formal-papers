/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StarAlgebra.AdmissibleGNS.Basic
public import PaperLib.Analysis.StarAlgebra.CStarSeminorm
public import TauCeti.Analysis.CStarAlgebra.State.Space
public import TauCeti.Analysis.InnerProductSpace.HilbertSum

import PaperLib.Analysis.CStarAlgebra.PureState

/-!
# Dixmier–Raikov Duality, the Universal GNS Representation, and Gelfand–Naimark

For a unital complex ⋆-algebra `A`, this module defines the Gelfand–Raikov ⋆-radical
`StarAlgebra.starRadical A`, the ⋆-semisimplicity predicate `StarAlgebra.IsStarSemisimple A`, the
universal GNS Hilbert space `StarAlgebra.UniversalGNSHilbert A` (the `ℓ²`-direct sum of
`φ.1.HilbertGNS` over all admissible quasi-states `φ : StarAlgebra.AdmissibleQuasiState A`), and
(when `[StarAlgebra.IsCStarBounded A]`) the universal GNS ⋆-representation
`StarAlgebra.universalGNSRepresentation A`.

We prove the Dixmier–Raikov enveloping supremum formula equating `StarAlgebra.envelopingSeminorm`
with `‖StarAlgebra.universalGNSRepresentation A a‖`, the supremum of
`‖φ.1.boundedRepresentation φ.2.1 a‖` over admissible quasi-states (and over admissible states when
nonempty), and the supremum of `√(φ.1 (star a * a)).re`; the four-way characterization of
`StarAlgebra.starRadical A` and `StarAlgebra.IsStarSemisimple A`; the noncommutative
Gelfand–Naimark isometric Hilbert-space embedding theorem on unital C⋆-algebras; and the concrete
`ℓ¹(ℤ/2ℤ)` (`StarAlgebra.GroupAlgZ2`) separation witness of a ⋆-semisimple commutative Banach
⋆-algebra with isometric involution whose norm strictly exceeds its enveloping C⋆-seminorm.

## Main declarations

* `StarAlgebra.AdmissibleQuasiState`, `StarAlgebra.AdmissibleState`, `StarAlgebra.starRadical`,
  `StarAlgebra.IsStarSemisimple`, `StarAlgebra.UniversalGNSHilbert`,
  `StarAlgebra.universalGNSRepresentation`: admissible quasi-state/state types, ⋆-radical,
  ⋆-semisimplicity, universal GNS Hilbert space, and universal GNS representation.
* `StarAlgebra.sqrt_re_apply_star_mul_self_le_norm_boundedRepresentation`,
  `StarAlgebra.norm_boundedRepresentation_le_envelopingSeminorm`,
  `StarAlgebra.exists_isAdmissibleQuasiState_sqrt_eq_envelopingSeminorm`,
  `StarAlgebra.envelopingSeminorm_eq_norm_universalGNSRepresentation`,
  `StarAlgebra.envelopingSeminorm_eq_sSup_norm_boundedRepresentation`,
  `StarAlgebra.envelopingSeminorm_eq_sSup_sqrt_re_apply_star_mul_self`,
  `StarAlgebra.nonempty_admissibleState_iff_envelopingSeminorm_one_eq_one`,
  `StarAlgebra.envelopingSeminorm_eq_sSup_admissibleState_norm_boundedRepresentation`,
  `StarAlgebra.envelopingSeminorm_eq_sSup_admissibleState_sqrt`: Dixmier–Raikov enveloping supremum
  formulas.
* `StarAlgebra.tfae_mem_starRadical`, `StarAlgebra.mem_starRadical_iff_envelopingSeminorm_eq_zero`,
  `StarAlgebra.starRadical_eq_kerSubmodule_envelopingSeminorm`, `StarAlgebra.tfae_isStarSemisimple`,
  `StarAlgebra.isStarSemisimple_iff_injective_toEnveloping`,
  `StarAlgebra.isStarSemisimple_iff_injective_universalGNSRepresentation`,
  `StarAlgebra.isStarSemisimple_iff_forall_ne_zero_exists_admissibleQuasiState`: ⋆-radical and
  ⋆-semisimplicity equivalences.
* `StarAlgebra.norm_universalGNSRepresentation_eq_norm`,
  `StarAlgebra.isometry_universalGNSRepresentation`,
  `StarAlgebra.injective_universalGNSRepresentation`,
  `StarAlgebra.instIsStarSemisimpleOfCStarAlgebra`: noncommutative Gelfand–Naimark theorem.
* `StarAlgebra.GroupAlgZ2`, `StarAlgebra.GroupAlgZ2.fourierStarAlgEquiv`,
  `StarAlgebra.GroupAlgZ2.envelopingSeminorm_apply`,
  `StarAlgebra.GroupAlgZ2.instIsStarSemisimple`,
  `StarAlgebra.GroupAlgZ2.envelopingSeminorm_witness_lt_norm`: `ℓ¹(ℤ/2ℤ)` separation witness.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace NNReal lp

namespace StarAlgebra

section Defs
variable (A : Type*) [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

/-- The subtype of Hilbert-admissible quasi-states on a unital complex ⋆-algebra `A`. -/
def AdmissibleQuasiState : Type _ :=
  {φ : TauCeti.StarPositiveFunctional A // φ.IsAdmissibleQuasiState}

/-- The zero positive functional as the basepoint of `AdmissibleQuasiState A`. -/
instance instInhabitedAdmissibleQuasiState : Inhabited (AdmissibleQuasiState A) :=
  ⟨⟨0, TauCeti.StarPositiveFunctional.IsAdmissibleQuasiState.zero⟩⟩

/-- The subtype of Hilbert-admissible states on a unital complex ⋆-algebra `A`. -/
def AdmissibleState : Type _ :=
  {φ : TauCeti.StarPositiveFunctional A // φ.IsAdmissibleState}

variable {A} in
/-- Coercion from `AdmissibleState A` to `AdmissibleQuasiState A`. -/
def AdmissibleState.toQuasiState (φ : AdmissibleState A) : AdmissibleQuasiState A :=
  ⟨φ.val, φ.property.isAdmissibleQuasiState⟩

variable {A} in
/-- The underlying positive functional of `φ.toQuasiState` equals `φ.1`. -/
@[simp, grind =] theorem AdmissibleState.coe_toQuasiState (φ : AdmissibleState A) :
    (φ.toQuasiState).val = φ.val := rfl

/-- The Gelfand–Raikov ⋆-radical `rad_*(A) = ⋂_{φ ∈ Q_adm(A)} N_φ` as a `ℂ`-linear submodule. -/
def starRadical : Submodule ℂ A :=
  ⨅ φ : AdmissibleQuasiState A, φ.val.nullSubmodule

/-- Definitional equality unfolding `starRadical A`. -/
theorem starRadical_def :
    starRadical A = ⨅ φ : AdmissibleQuasiState A, φ.val.nullSubmodule := rfl

variable {A} in
/-- Membership characterization of `starRadical A` via vanishing of `φ.1 (star a * a)`. -/
@[simp, grind =] theorem mem_starRadical_iff {a : A} :
    a ∈ starRadical A ↔ ∀ φ : AdmissibleQuasiState A, φ.val (star a * a) = 0 := by
  rw [starRadical_def, Submodule.mem_iInf]
  exact forall_congr' fun φ ↦
    φ.val.mem_nullSubmodule_iff_apply_star_mul_self_eq_zero a

/-- A unital complex ⋆-algebra `A` is *⋆-semisimple* (or *reduced*) if `starRadical A = ⊥`. -/
class IsStarSemisimple : Prop where
  /-- Vanishing of the Gelfand–Raikov ⋆-radical. -/
  starRadical_eq_bot : starRadical A = ⊥

variable {A} in
/-- Propositional equality unfolding `IsStarSemisimple A`. -/
theorem isStarSemisimple_def : IsStarSemisimple A = (starRadical A = ⊥) :=
  propext ⟨fun h ↦ h.starRadical_eq_bot, fun h ↦ ⟨h⟩⟩

variable {A} in
/-- Characterization of `IsStarSemisimple A` as `starRadical A = ⊥`. -/
@[simp, grind =] theorem isStarSemisimple_iff :
    IsStarSemisimple A ↔ starRadical A = ⊥ := ⟨fun h ↦ h.starRadical_eq_bot, fun h ↦ ⟨h⟩⟩

/-- The universal GNS Hilbert space `⨁_{φ ∈ Q_adm(A)}^{ℓ²} H_φ` of a unital complex ⋆-algebra
`A`. -/
abbrev UniversalGNSHilbert : Type _ :=
  lp (fun φ : AdmissibleQuasiState A ↦ φ.val.HilbertGNS) 2

end Defs

section UniversalGNS
variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

/-- For every admissible quasi-state `φ` on `A` and every `a : A`,
`√(φ (star a * a)).re ≤ ‖φ.boundedRepresentation hφ a‖`. -/
theorem sqrt_re_apply_star_mul_self_le_norm_boundedRepresentation
    {φ : TauCeti.StarPositiveFunctional A} (hφ : φ.IsAdmissibleQuasiState) (a : A) :
    √(φ (star a * a)).re ≤ ‖φ.boundedRepresentation hφ.1 a‖ := by
  have hadm : ∀ x : A, Continuous (φ.leftMul x) := hφ.1
  have h1 : ‖φ.hilbertCyclicVector‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), φ.norm_hilbertCyclicVector_sq]
    exact hφ.2
  have h2 : √(φ (star a * a)).re = ‖φ.boundedRepresentation hadm a φ.hilbertCyclicVector‖ := by
    rw [φ.boundedRepresentation_hilbertCyclicVector hadm a, ← φ.norm_hilbertClassMap_sq,
      Real.sqrt_sq (norm_nonneg _)]
  rw [h2]
  exact ((φ.boundedRepresentation hadm a).le_opNorm φ.hilbertCyclicVector).trans
    (mul_le_of_le_one_right (norm_nonneg _) h1)

/-- For every admissible positive functional `φ` on `A`, `a ↦ ‖φ.boundedRepresentation hφ a‖` is a
C⋆-seminorm on `A`. -/
def gnsCStarSeminorm {φ : TauCeti.StarPositiveFunctional A} (hφ : φ.IsAdmissible) :
    CStarSeminorm A :=
  CStarSeminorm.ofStarHom (φ.boundedRepresentation hφ)

/-- Pointwise evaluation of `gnsCStarSeminorm hφ`. -/
@[simp, grind =] theorem gnsCStarSeminorm_apply {φ : TauCeti.StarPositiveFunctional A}
    (hφ : φ.IsAdmissible) (a : A) :
    gnsCStarSeminorm hφ a = ‖φ.boundedRepresentation hφ a‖ := rfl

variable [IsCStarBounded A]

/-- On a C⋆-bounded unital ⋆-algebra `A`, every Hilbert-admissible positive functional `φ` satisfies
`‖φ.boundedRepresentation hφ a‖ ≤ envelopingSeminorm A a`. -/
theorem norm_boundedRepresentation_le_envelopingSeminorm
    {φ : TauCeti.StarPositiveFunctional A} (hφ : φ.IsAdmissible) (a : A) :
    ‖φ.boundedRepresentation hφ a‖ ≤ envelopingSeminorm A a :=
  norm_starHom_le_envelopingSeminorm (φ.boundedRepresentation hφ) a

omit [StarModule ℂ A] in
/-- Every unital ⋆-homomorphism `π : A →⋆ₐ[ℂ] (K →L[ℂ] K)` into bounded operators on a Hilbert space
satisfies `‖π a‖ ≤ envelopingSeminorm A a`. -/
theorem norm_starAlgHom_le_envelopingSeminorm {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (a : A) :
    ‖π a‖ ≤ envelopingSeminorm A a :=
  norm_starHom_le_envelopingSeminorm π a

/-- For every admissible quasi-state `φ`, `√(φ (star a * a)).re ≤ envelopingSeminorm A a`. -/
theorem sqrt_re_apply_star_mul_self_le_envelopingSeminorm
    {φ : TauCeti.StarPositiveFunctional A} (hφ : φ.IsAdmissibleQuasiState) (a : A) :
    √(φ (star a * a)).re ≤ envelopingSeminorm A a :=
  (sqrt_re_apply_star_mul_self_le_norm_boundedRepresentation hφ a).trans
    (norm_boundedRepresentation_le_envelopingSeminorm hφ.1 a)

variable (A) in
/-- **Universal GNS ⋆-representation** `π_univ : A →⋆ₐ[ℂ] (UniversalGNSHilbert A →L[ℂ]
UniversalGNSHilbert A)` acting coordinatewise by `φ.1.boundedRepresentation φ.2.1 a` on
`UniversalGNSHilbert A`. -/
def universalGNSRepresentation :
    A →⋆ₐ[ℂ] (UniversalGNSHilbert A →L[ℂ] UniversalGNSHilbert A) where
  toFun a :=
    lp.mapCLM 2 (fun φ : AdmissibleQuasiState A ↦ φ.val.boundedRepresentation φ.property.1 a)
      (CStarSeminorm.apply_nonneg (envelopingSeminorm A) a)
      (fun φ ↦ norm_boundedRepresentation_le_envelopingSeminorm φ.property.1 a)
  map_one' := by ext x φ; simp
  map_mul' a b := by ext x φ; simp [mul_apply_eq_comp]
  map_zero' := by ext x φ; simp
  map_add' a b := by ext x φ; simp
  commutes' c := by ext x φ; simp [Algebra.algebraMap_eq_smul_one]
  map_star' a := by
    rw [lp.star_mapCLM
      (fun φ : AdmissibleQuasiState A ↦ φ.val.boundedRepresentation φ.property.1 a)
      (CStarSeminorm.apply_nonneg (envelopingSeminorm A) a)
      (fun φ ↦ norm_boundedRepresentation_le_envelopingSeminorm φ.property.1 a)
      (CStarSeminorm.apply_nonneg (envelopingSeminorm A) (star a))
      (fun φ ↦ by
        rw [← StarHomClass.map_star]
        exact norm_boundedRepresentation_le_envelopingSeminorm φ.property.1 (star a))]
    ext x φ
    simp [StarHomClass.map_star]

/-- Definitional equality unfolding `universalGNSRepresentation A a` as an `lp.mapCLM`. -/
theorem universalGNSRepresentation_def (a : A) :
    universalGNSRepresentation A a =
      lp.mapCLM 2 (fun φ : AdmissibleQuasiState A ↦ φ.val.boundedRepresentation φ.property.1 a)
        (CStarSeminorm.apply_nonneg (envelopingSeminorm A) a)
        (fun φ ↦ norm_boundedRepresentation_le_envelopingSeminorm φ.property.1 a) := rfl

/-- Coordinatewise action of `universalGNSRepresentation A a` on `UniversalGNSHilbert A`. -/
@[simp, grind =] theorem universalGNSRepresentation_apply
    (a : A) (ξ : UniversalGNSHilbert A) (φ : AdmissibleQuasiState A) :
    universalGNSRepresentation A a ξ φ = φ.val.boundedRepresentation φ.property.1 a (ξ φ) := rfl

/-- The operator norm of `universalGNSRepresentation A a` is the supremum of
`‖φ.1.boundedRepresentation φ.2.1 a‖` over `φ : AdmissibleQuasiState A`. -/
theorem norm_universalGNSRepresentation_eq_iSup (a : A) :
    ‖universalGNSRepresentation A a‖ =
      ⨆ φ : AdmissibleQuasiState A, ‖φ.val.boundedRepresentation φ.property.1 a‖ :=
  lp.norm_mapCLM (fun φ : AdmissibleQuasiState A ↦ φ.val.boundedRepresentation φ.property.1 a)
    (CStarSeminorm.apply_nonneg (envelopingSeminorm A) a)
    (fun φ ↦ norm_boundedRepresentation_le_envelopingSeminorm φ.property.1 a)

/-- The set of GNS operator norms over `AdmissibleQuasiState A` is bounded above. -/
theorem bddAbove_range_norm_boundedRepresentation (a : A) :
    BddAbove (Set.range fun φ : AdmissibleQuasiState A ↦ ‖φ.val.boundedRepresentation φ.property.1
        a‖) :=
  ⟨envelopingSeminorm A a, by
    rintro _ ⟨φ, rfl⟩; exact norm_boundedRepresentation_le_envelopingSeminorm φ.property.1 a⟩

/-- The set of `√(φ.1 (star a * a)).re` over `AdmissibleQuasiState A` is bounded above. -/
theorem bddAbove_range_sqrt_re_apply_star_mul_self (a : A) :
    BddAbove (Set.range fun φ : AdmissibleQuasiState A ↦ √(φ.val (star a * a)).re) :=
  ⟨envelopingSeminorm A a, by
    rintro _ ⟨φ, rfl⟩; exact sqrt_re_apply_star_mul_self_le_envelopingSeminorm φ.property a⟩

end UniversalGNS

end StarAlgebra
end
end

public section
noncomputable section

namespace StarAlgebra

section CStarStatePullback
variable {A B : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Pulling back a state `φ ∈ TauCeti.stateSpace B` of a unital C⋆-algebra `B` along a unital
⋆-homomorphism `f : A →⋆ₐ[ℂ] B` yields a Hilbert-admissible state on `A`. -/
def pullBackCStarState (f : A →⋆ₐ[ℂ] B) (φ : WeakDual ℂ B) (hφ : φ ∈ TauCeti.stateSpace B) :
    TauCeti.StarPositiveFunctional A :=
  (TauCeti.StarPositiveFunctional.ofPositiveLinearMap
    (TauCeti.stateToPositiveLinearMap φ hφ)).comp f

/-- Pointwise evaluation of the pulled-back C⋆-state `pullBackCStarState f φ hφ`. -/
@[simp, grind =] theorem pullBackCStarState_apply (f : A →⋆ₐ[ℂ] B) (φ : WeakDual ℂ B)
    (hφ : φ ∈ TauCeti.stateSpace B) (a : A) :
    pullBackCStarState f φ hφ a = φ (f a) := by
  simp [pullBackCStarState]

/-- `pullBackCStarState f φ hφ` is an admissible state on `A`, with GNS operator norm at `a` bounded
by `‖f a‖`. -/
theorem isAdmissibleState_pullBackCStarState [StarModule ℂ A] (f : A →⋆ₐ[ℂ] B) (φ : WeakDual ℂ B)
    (hφ : φ ∈ TauCeti.stateSpace B) :
    (pullBackCStarState f φ hφ).IsAdmissibleState := by
  refine ⟨TauCeti.StarPositiveFunctional.isAdmissible_iff_forall_exists_bound.mpr fun a ↦
    ⟨‖f a‖, norm_nonneg (f a), fun b ↦
      (pullBackCStarState f φ hφ).apply_star_mul_self_le_of_cstar
        (TauCeti.stateToPositiveLinearMap φ hφ) f
        (fun x ↦ (pullBackCStarState_apply f φ hφ x).symm) le_rfl b⟩, ?_⟩
  rw [pullBackCStarState_apply, map_one]
  exact TauCeti.map_one_of_mem_stateSpace hφ

/-- In a nontrivial unital C⋆-algebra `B`, for every self-adjoint element `h : B` there exists a
state `φ ∈ TauCeti.stateSpace B` such that `‖φ h‖ = ‖h‖`. -/
theorem exists_cstarState_norm_apply_eq_norm_of_isSelfAdjoint [Nontrivial B] {h : B}
    (hh : IsSelfAdjoint h) :
    ∃ φ ∈ TauCeti.stateSpace B, ‖φ h‖ = ‖h‖ :=
  have := hh.isStarNormal
  let ⟨φ, hφ, hnorm⟩ := TauCeti.exists_mem_extremePoints_stateSpace_norm_eq h
  ⟨φ, extremePoints_subset hφ, hnorm⟩

/-- In a nontrivial unital C⋆-algebra `B`, for every nonnegative element `y ≥ 0` there exists a
state `φ ∈ TauCeti.stateSpace B` such that `φ y = ‖y‖`. -/
theorem exists_cstarState_apply_eq_norm_of_nonneg [Nontrivial B] {y : B} (hy : 0 ≤ y) :
    ∃ φ ∈ TauCeti.stateSpace B, φ y = (‖y‖ : ℂ) :=
  let ⟨φ, hφ, hval⟩ := TauCeti.exists_mem_extremePoints_stateSpace_apply_eq_norm hy
  ⟨φ, extremePoints_subset hφ, hval⟩

end CStarStatePullback

end StarAlgebra
end
end

@[expose] public section
noncomputable section

open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace NNReal lp

namespace StarAlgebra

section DixmierRaikov
variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A] [IsCStarBounded A]

/-- For every `a : A` with `0 < envelopingSeminorm A a`, there exists an admissible state `ψ` on `A`
such that `√(ψ.1 (star a * a)).re = envelopingSeminorm A a`. -/
theorem exists_admissibleState_sqrt_eq_envelopingSeminorm_of_pos {a : A}
    (ha : 0 < envelopingSeminorm A a) :
    ∃ ψ : AdmissibleState A, √(ψ.val (star a * a)).re = envelopingSeminorm A a := by
  let _ : PartialOrder (EnvelopingCStarAlgebra A) :=
    CStarAlgebra.spectralOrder (EnvelopingCStarAlgebra A)
  have _ : StarOrderedRing (EnvelopingCStarAlgebra A) :=
    CStarAlgebra.spectralOrderedRing (EnvelopingCStarAlgebra A)
  let x : EnvelopingCStarAlgebra A := toEnveloping A a
  have hx : 0 < ‖x‖ := by rwa [norm_toEnveloping]
  have hNT : Nontrivial (EnvelopingCStarAlgebra A) := ⟨⟨x, 0, norm_pos_iff.mp hx⟩⟩
  obtain ⟨φ, hφ, hφy⟩ :=
    exists_cstarState_apply_eq_norm_of_nonneg (star_mul_self_nonneg x)
  let ψ : AdmissibleState A :=
    ⟨pullBackCStarState (toEnveloping A) φ hφ,
      isAdmissibleState_pullBackCStarState (toEnveloping A) φ hφ⟩
  refine ⟨ψ, ?_⟩
  have hval : ψ.val (star a * a) = ((envelopingSeminorm A a ^ 2 : ℝ) : ℂ) := by
    dsimp [ψ]
    rw [pullBackCStarState_apply, map_mul, StarHomClass.map_star, hφy,
      CStarRing.norm_star_mul_self, norm_toEnveloping, sq, Complex.ofReal_mul]
  rw [hval, Complex.ofReal_re, Real.sqrt_sq ha.le]

/-- For every `a : A`, there exists an admissible quasi-state `ψ : AdmissibleQuasiState A` attaining
`√(ψ.1 (star a * a)).re = envelopingSeminorm A a`. -/
theorem exists_isAdmissibleQuasiState_sqrt_eq_envelopingSeminorm (a : A) :
    ∃ ψ : AdmissibleQuasiState A, √(ψ.val (star a * a)).re = envelopingSeminorm A a := by
  rcases eq_or_lt_of_le (CStarSeminorm.apply_nonneg (envelopingSeminorm A) a) with h0 | hpos
  · refine ⟨default, ?_⟩
    rw [← h0, show (default : AdmissibleQuasiState A).val = 0 from rfl]
    simp
  · obtain ⟨ψ, hψ⟩ := exists_admissibleState_sqrt_eq_envelopingSeminorm_of_pos hpos
    exact ⟨ψ.toQuasiState, hψ⟩

/-- **Dixmier–Raikov enveloping supremum formula (universal GNS norm)**:
`envelopingSeminorm A a = ‖universalGNSRepresentation A a‖`. -/
theorem envelopingSeminorm_eq_norm_universalGNSRepresentation (a : A) :
    envelopingSeminorm A a = ‖universalGNSRepresentation A a‖ := by
  refine le_antisymm ?_ (norm_starAlgHom_le_envelopingSeminorm (universalGNSRepresentation A) a)
  obtain ⟨ψ, hψ⟩ := exists_isAdmissibleQuasiState_sqrt_eq_envelopingSeminorm a
  rw [← hψ, norm_universalGNSRepresentation_eq_iSup]
  exact (sqrt_re_apply_star_mul_self_le_norm_boundedRepresentation ψ.property a).trans
    (le_ciSup (bddAbove_range_norm_boundedRepresentation a) ψ)

/-- **Dixmier–Raikov enveloping supremum formula (quasi-state operator norms)**:
`envelopingSeminorm A a = ⨆ φ : AdmissibleQuasiState A, ‖φ.1.boundedRepresentation φ.2.1 a‖`. -/
theorem envelopingSeminorm_eq_iSup_norm_boundedRepresentation (a : A) :
    envelopingSeminorm A a =
      ⨆ φ : AdmissibleQuasiState A, ‖φ.val.boundedRepresentation φ.property.1 a‖ := by
  rw [envelopingSeminorm_eq_norm_universalGNSRepresentation,
    norm_universalGNSRepresentation_eq_iSup]

/-- `sSup` form of the Dixmier–Raikov quasi-state operator-norm formula. -/
theorem envelopingSeminorm_eq_sSup_norm_boundedRepresentation (a : A) :
    envelopingSeminorm A a =
      sSup (Set.range fun φ : AdmissibleQuasiState A ↦ ‖φ.val.boundedRepresentation φ.property.1
          a‖) := by
  rw [envelopingSeminorm_eq_iSup_norm_boundedRepresentation, sSup_range]

/-- **Dixmier–Raikov enveloping supremum formula (quasi-state quadratic root)**:
`envelopingSeminorm A a = ⨆ φ : AdmissibleQuasiState A, √(φ.1 (star a * a)).re`. -/
theorem envelopingSeminorm_eq_iSup_sqrt_re_apply_star_mul_self (a : A) :
    envelopingSeminorm A a =
      ⨆ φ : AdmissibleQuasiState A, √(φ.val (star a * a)).re := by
  refine le_antisymm ?_
    (ciSup_le fun φ ↦ sqrt_re_apply_star_mul_self_le_envelopingSeminorm φ.property a)
  obtain ⟨ψ, hψ⟩ := exists_isAdmissibleQuasiState_sqrt_eq_envelopingSeminorm a
  rw [← hψ]
  exact le_ciSup (bddAbove_range_sqrt_re_apply_star_mul_self a) ψ

/-- `sSup` form of the Dixmier–Raikov quasi-state quadratic-root formula. -/
theorem envelopingSeminorm_eq_sSup_sqrt_re_apply_star_mul_self (a : A) :
    envelopingSeminorm A a =
      sSup (Set.range fun φ : AdmissibleQuasiState A ↦ √(φ.val (star a * a)).re) := by
  rw [envelopingSeminorm_eq_iSup_sqrt_re_apply_star_mul_self, sSup_range]

/-- `AdmissibleState A` is nonempty if and only if `envelopingSeminorm A 1 = 1`. -/
theorem nonempty_admissibleState_iff_envelopingSeminorm_one_eq_one :
    Nonempty (AdmissibleState A) ↔ envelopingSeminorm A 1 = 1 := by
  refine ⟨fun ⟨φ⟩ ↦ le_antisymm (CStarSeminorm.map_one_le_one (envelopingSeminorm A)) ?_,
    fun h1 ↦ ?_⟩
  · have h := sqrt_re_apply_star_mul_self_le_envelopingSeminorm φ.property.isAdmissibleQuasiState 1
    simpa [φ.property.2] using h
  · obtain ⟨ψ, _⟩ := exists_admissibleState_sqrt_eq_envelopingSeminorm_of_pos (a := (1 : A))
      (by linarith)
    exact ⟨ψ⟩

/-- When `AdmissibleState A` is nonempty, `envelopingSeminorm A a` is the supremum of
`‖φ.1.boundedRepresentation φ.2.1 a‖` over admissible states `φ : AdmissibleState A`. -/
theorem envelopingSeminorm_eq_sSup_admissibleState_norm_boundedRepresentation
    [hne : Nonempty (AdmissibleState A)] (a : A) :
    envelopingSeminorm A a =
      sSup (Set.range fun φ : AdmissibleState A ↦ ‖φ.val.boundedRepresentation φ.property.1 a‖) :=
          by
  refine le_antisymm ?_
    (csSup_le (Set.range_nonempty _) (by
      rintro _ ⟨φ, rfl⟩; exact norm_boundedRepresentation_le_envelopingSeminorm φ.property.1 a))
  rcases eq_or_lt_of_le (CStarSeminorm.apply_nonneg (envelopingSeminorm A) a) with h0 | hpos
  · obtain ⟨φ₀⟩ := hne
    rw [← h0]
    exact (norm_nonneg (φ₀.val.boundedRepresentation φ₀.property.1 a)).trans
      (le_csSup ⟨envelopingSeminorm A a, by
        rintro _ ⟨φ, rfl⟩; exact norm_boundedRepresentation_le_envelopingSeminorm φ.property.1 a⟩
        ⟨φ₀, rfl⟩)
  · obtain ⟨ψ, hψ⟩ := exists_admissibleState_sqrt_eq_envelopingSeminorm_of_pos hpos
    rw [← hψ]
    exact (sqrt_re_apply_star_mul_self_le_norm_boundedRepresentation
      ψ.property.isAdmissibleQuasiState a).trans
      (le_csSup ⟨envelopingSeminorm A a, by
        rintro _ ⟨φ, rfl⟩; exact norm_boundedRepresentation_le_envelopingSeminorm φ.property.1 a⟩
        ⟨ψ, rfl⟩)

/-- When `AdmissibleState A` is nonempty, `envelopingSeminorm A a` is the supremum of
`√(φ.1 (star a * a)).re` over admissible states `φ : AdmissibleState A`. -/
theorem envelopingSeminorm_eq_sSup_admissibleState_sqrt
    [hne : Nonempty (AdmissibleState A)] (a : A) :
    envelopingSeminorm A a =
      sSup (Set.range fun φ : AdmissibleState A ↦ √(φ.val (star a * a)).re) := by
  refine le_antisymm ?_
    (csSup_le (Set.range_nonempty _) (by
      rintro _ ⟨φ, rfl⟩
      exact sqrt_re_apply_star_mul_self_le_envelopingSeminorm φ.property.isAdmissibleQuasiState a))
  rcases eq_or_lt_of_le (CStarSeminorm.apply_nonneg (envelopingSeminorm A) a) with h0 | hpos
  · obtain ⟨φ₀⟩ := hne
    rw [← h0]
    exact (Real.sqrt_nonneg _).trans
      (le_csSup ⟨envelopingSeminorm A a, by
        rintro _ ⟨φ, rfl⟩
        exact sqrt_re_apply_star_mul_self_le_envelopingSeminorm φ.property.isAdmissibleQuasiState a⟩
        ⟨φ₀, rfl⟩)
  · obtain ⟨ψ, hψ⟩ := exists_admissibleState_sqrt_eq_envelopingSeminorm_of_pos hpos
    rw [← hψ]
    exact le_csSup ⟨envelopingSeminorm A a, by
      rintro _ ⟨φ, rfl⟩
      exact sqrt_re_apply_star_mul_self_le_envelopingSeminorm φ.property.isAdmissibleQuasiState a⟩
      ⟨ψ, rfl⟩

end DixmierRaikov

section StarRadicalAndSemisimplicity
variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A] [IsCStarBounded A]

/-- **Four-way characterization of the Gelfand–Raikov ⋆-radical (`List.TFAE`)**:
(1) `a ∈ starRadical A`; (2) `envelopingSeminorm A a = 0`; (3) `toEnveloping A a = 0`;
(4) `universalGNSRepresentation A a = 0`. -/
theorem tfae_mem_starRadical (a : A) :
    List.TFAE
      [a ∈ starRadical A,
       envelopingSeminorm A a = 0,
       toEnveloping A a = 0,
       universalGNSRepresentation A a = 0] := by
  tfae_have 1 → 2 := by
    intro ha
    rw [envelopingSeminorm_eq_iSup_sqrt_re_apply_star_mul_self]
    refine le_antisymm (ciSup_le fun φ ↦ ?_)
      (Real.iSup_nonneg fun _ ↦ Real.sqrt_nonneg _)
    rw [mem_starRadical_iff.mp ha φ, Complex.zero_re, Real.sqrt_zero]
  tfae_have 2 → 3 := fun h ↦ toEnveloping_eq_zero_iff.mpr h
  tfae_have 3 → 4 := fun h ↦ norm_eq_zero.mp <| by
    rw [← envelopingSeminorm_eq_norm_universalGNSRepresentation]
    exact toEnveloping_eq_zero_iff.mp h
  tfae_have 4 → 1 := by
    intro h
    rw [mem_starRadical_iff]
    intro φ
    have h0 : envelopingSeminorm A a = 0 := by
      rw [envelopingSeminorm_eq_norm_universalGNSRepresentation, h, norm_zero]
    have hle := sqrt_re_apply_star_mul_self_le_envelopingSeminorm φ.property a
    rw [h0] at hle
    have hsq0 : √(φ.val (star a * a)).re = 0 := le_antisymm hle (Real.sqrt_nonneg _)
    have hre : (φ.val (star a * a)).re = 0 :=
      (Real.sqrt_eq_zero (φ.val.square_nonneg a).1).mp hsq0
    exact Complex.ext hre (φ.val.square_nonneg a).2.symm
  tfae_finish

/-- An element belongs to `starRadical A` iff `envelopingSeminorm A a = 0`. -/
@[grind =] theorem mem_starRadical_iff_envelopingSeminorm_eq_zero {a : A} :
    a ∈ starRadical A ↔ envelopingSeminorm A a = 0 :=
  (tfae_mem_starRadical a).out 1 2

/-- An element belongs to `starRadical A` iff `toEnveloping A a = 0`. -/
theorem mem_starRadical_iff_toEnveloping_eq_zero {a : A} :
    a ∈ starRadical A ↔ toEnveloping A a = 0 :=
  (tfae_mem_starRadical a).out 1 3

/-- An element belongs to `starRadical A` iff `universalGNSRepresentation A a = 0`. -/
theorem mem_starRadical_iff_universalGNSRepresentation_eq_zero {a : A} :
    a ∈ starRadical A ↔ universalGNSRepresentation A a = 0 :=
  (tfae_mem_starRadical a).out 1 4

/-- `starRadical A` coincides with the kernel submodule of `envelopingSeminorm A`. -/
theorem starRadical_eq_kerSubmodule_envelopingSeminorm :
    starRadical A = (envelopingSeminorm A).kerSubmodule := by
  ext a; exact mem_starRadical_iff_envelopingSeminorm_eq_zero

/-- `starRadical A` is closed under the ⋆-involution. -/
theorem star_mem_starRadical {a : A} (ha : a ∈ starRadical A) : star a ∈ starRadical A := by
  rw [starRadical_eq_kerSubmodule_envelopingSeminorm] at ha ⊢
  exact (envelopingSeminorm A).star_mem_kerSubmodule ha

variable (A) in
/-- `starRadical A` bundled as a ⋆-closed two-sided ideal of `A`. -/
def starRadicalTwoSidedIdeal : TwoSidedIdeal A :=
  (envelopingSeminorm A).kerTwoSidedIdeal

/-- Membership in `starRadicalTwoSidedIdeal A` coincides with membership in `starRadical A`. -/
@[simp, grind =] theorem mem_starRadicalTwoSidedIdeal_iff {a : A} :
    a ∈ starRadicalTwoSidedIdeal A ↔ a ∈ starRadical A := by
  rw [starRadicalTwoSidedIdeal, CStarSeminorm.mem_kerTwoSidedIdeal_iff,
    mem_starRadical_iff_envelopingSeminorm_eq_zero]

private theorem exists_cstarState_apply_ne_zero {B : Type*} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {x : B} (hx : x ≠ 0) :
    ∃ φ ∈ TauCeti.stateSpace B, φ x ≠ 0 := by
  by_contra! h
  have hsa : IsSelfAdjoint x :=
    TauCeti.isSelfAdjoint_iff_forall_stateSpace_im_eq_zero.mpr fun φ hφ ↦ by simp [h φ hφ]
  have : Nontrivial B := ⟨⟨x, 0, hx⟩⟩
  obtain ⟨φ, hφ, hnorm⟩ := exists_cstarState_norm_apply_eq_norm_of_isSelfAdjoint hsa
  exact hx (norm_eq_zero.mp (by rw [← hnorm, h φ hφ, norm_zero]))

variable (A) in
/-- **Four-way characterization of ⋆-semisimplicity (`List.TFAE`)**:
(1) `IsStarSemisimple A`; (2) `Function.Injective (toEnveloping A)`;
(3) `Function.Injective (universalGNSRepresentation A)`;
(4) `∀ a : A, a ≠ 0 → ∃ φ : AdmissibleQuasiState A, φ.1 a ≠ 0`. -/
theorem tfae_isStarSemisimple :
    List.TFAE
      [IsStarSemisimple A,
       Function.Injective (toEnveloping A),
       Function.Injective (universalGNSRepresentation A),
       ∀ a : A, a ≠ 0 → ∃ φ : AdmissibleQuasiState A, φ.val a ≠ 0] := by
  tfae_have 1 → 2 := by
    intro h
    rw [toEnveloping_injective_iff]
    intro a ha
    rw [← mem_starRadical_iff_envelopingSeminorm_eq_zero, h.starRadical_eq_bot, Submodule.mem_bot]
        at ha
    exact ha
  tfae_have 2 → 3 := by
    intro hinj
    rw [injective_iff_map_eq_zero]
    intro a ha
    exact hinj (by
      rw [map_zero, toEnveloping_eq_zero_iff,
        envelopingSeminorm_eq_norm_universalGNSRepresentation, ha, norm_zero])
  tfae_have 3 → 4 := by
    intro hinj a ha
    let _ : PartialOrder (EnvelopingCStarAlgebra A) :=
      CStarAlgebra.spectralOrder (EnvelopingCStarAlgebra A)
    have _ : StarOrderedRing (EnvelopingCStarAlgebra A) :=
      CStarAlgebra.spectralOrderedRing (EnvelopingCStarAlgebra A)
    have hxe : toEnveloping A a ≠ 0 := by
      rw [ne_eq, toEnveloping_eq_zero_iff,
        envelopingSeminorm_eq_norm_universalGNSRepresentation, norm_eq_zero]
      exact fun h0 ↦ ha (hinj (by rw [h0, map_zero]))
    obtain ⟨φ, hφ, hφx⟩ := exists_cstarState_apply_ne_zero hxe
    let ψ : AdmissibleState A :=
      ⟨pullBackCStarState (toEnveloping A) φ hφ,
        isAdmissibleState_pullBackCStarState (toEnveloping A) φ hφ⟩
    refine ⟨ψ.toQuasiState, ?_⟩
    change pullBackCStarState (toEnveloping A) φ hφ a ≠ 0
    rwa [pullBackCStarState_apply]
  tfae_have 4 → 1 := by
    intro hsep
    rw [isStarSemisimple_iff, eq_bot_iff]
    intro a ha
    rw [Submodule.mem_bot]
    by_contra ha0
    obtain ⟨φ, hφa⟩ := hsep a ha0
    have hcs := φ.val.norm_apply_sq_le a
    rw [mem_starRadical_iff.mp ha φ, Complex.zero_re, mul_zero] at hcs
    exact hφa (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))))
  tfae_finish

/-- `A` is ⋆-semisimple if and only if `toEnveloping A` is injective. -/
theorem isStarSemisimple_iff_injective_toEnveloping :
    IsStarSemisimple A ↔ Function.Injective (toEnveloping A) :=
  (tfae_isStarSemisimple A).out 1 2

/-- `A` is ⋆-semisimple if and only if `universalGNSRepresentation A` is injective. -/
theorem isStarSemisimple_iff_injective_universalGNSRepresentation :
    IsStarSemisimple A ↔ Function.Injective (universalGNSRepresentation A) :=
  (tfae_isStarSemisimple A).out 1 3

/-- `A` is ⋆-semisimple if and only if `AdmissibleQuasiState A` separates nonzero elements from
`0`. -/
theorem isStarSemisimple_iff_forall_ne_zero_exists_admissibleQuasiState :
    IsStarSemisimple A ↔ ∀ a : A, a ≠ 0 → ∃ φ : AdmissibleQuasiState A, φ.val a ≠ 0 :=
  (tfae_isStarSemisimple A).out 1 4

end StarRadicalAndSemisimplicity

section GelfandNaimark
variable (A : Type*) [CStarAlgebra A]

/-- **Noncommutative Gelfand–Naimark theorem (norm preservation)**: on any unital C⋆-algebra `A`,
`‖universalGNSRepresentation A a‖ = ‖a‖` for all `a : A`. -/
@[simp, grind =] theorem norm_universalGNSRepresentation_eq_norm (a : A) :
    ‖universalGNSRepresentation A a‖ = ‖a‖ := by
  rw [← envelopingSeminorm_eq_norm_universalGNSRepresentation, envelopingSeminorm_eq_norm]

/-- **Noncommutative Gelfand–Naimark theorem (isometry)**: the universal GNS representation of a
unital C⋆-algebra `A` on `UniversalGNSHilbert A` is an isometry. -/
theorem isometry_universalGNSRepresentation :
    Isometry (universalGNSRepresentation A) :=
  AddMonoidHomClass.isometry_of_norm (universalGNSRepresentation A)
    (norm_universalGNSRepresentation_eq_norm A)

/-- **Noncommutative Gelfand–Naimark theorem (injectivity)**: the universal GNS representation of a
unital C⋆-algebra `A` is injective. -/
theorem injective_universalGNSRepresentation :
    Function.Injective (universalGNSRepresentation A) :=
  (isometry_universalGNSRepresentation A).injective

/-- Every unital C⋆-algebra is ⋆-semisimple. -/
instance instIsStarSemisimpleOfCStarAlgebra : IsStarSemisimple A :=
  (isStarSemisimple_iff_injective_universalGNSRepresentation (A := A)).mpr
    (injective_universalGNSRepresentation A)

end GelfandNaimark

section GroupAlgZ2Witness

/-- The group Banach ⋆-algebra `ℓ¹(ℤ/2ℤ)` modeled on `ℂ × ℂ` with convolution multiplication
`(a₀, a₁) * (b₀, b₁) = (a₀ b₀ + a₁ b₁, a₀ b₁ + a₁ b₀)`, coordinatewise conjugation, unit `(1, 0)`,
and `ℓ¹`-norm `‖(a₀, a₁)‖ = ‖a₀‖ + ‖a₁‖`. -/
def GroupAlgZ2 : Type := WithLp 1 (ℂ × ℂ)

namespace GroupAlgZ2

/-- Extract the underlying pair in `ℂ × ℂ` from `GroupAlgZ2`. -/
def toProd : GroupAlgZ2 ≃ ℂ × ℂ := WithLp.equiv 1 (ℂ × ℂ)

/-- Extensionality for `GroupAlgZ2` by comparing coordinates in `ℂ × ℂ`. -/
@[ext] theorem ext {x y : GroupAlgZ2} (h1 : (toProd x).1 = (toProd y).1)
    (h2 : (toProd x).2 = (toProd y).2) : x = y :=
  toProd.injective (Prod.ext h1 h2)

/-- Normed additive group structure on `GroupAlgZ2` inherited from `WithLp 1 (ℂ × ℂ)`. -/
instance instNormedAddCommGroup : NormedAddCommGroup GroupAlgZ2 :=
  inferInstanceAs (NormedAddCommGroup (WithLp 1 (ℂ × ℂ)))

/-- Normed `ℂ`-vector space structure on `GroupAlgZ2` inherited from `WithLp 1 (ℂ × ℂ)`. -/
instance instNormedSpace : NormedSpace ℂ GroupAlgZ2 :=
  inferInstanceAs (NormedSpace ℂ (WithLp 1 (ℂ × ℂ)))

/-- Completeness of `GroupAlgZ2` inherited from `WithLp 1 (ℂ × ℂ)`. -/
instance instCompleteSpace : CompleteSpace GroupAlgZ2 :=
  inferInstanceAs (CompleteSpace (WithLp 1 (ℂ × ℂ)))

/-- Nontriviality of `GroupAlgZ2`. -/
instance instNontrivial : Nontrivial GroupAlgZ2 :=
  inferInstanceAs (Nontrivial (WithLp 1 (ℂ × ℂ)))

/-- `toProd` sends `0` to `(0, 0)`. -/
@[simp, grind =] theorem toProd_zero : GroupAlgZ2.toProd 0 = 0 := rfl

/-- `toProd` preserves addition. -/
@[simp, grind =] theorem toProd_add (x y : GroupAlgZ2) :
    toProd (x + y) = toProd x + toProd y := rfl

/-- `toProd` preserves negation. -/
@[simp, grind =] theorem toProd_neg (x : GroupAlgZ2) : toProd (-x) = -toProd x := rfl

/-- `toProd` preserves subtraction. -/
@[simp, grind =] theorem toProd_sub (x y : GroupAlgZ2) :
    toProd (x - y) = toProd x - toProd y := rfl

/-- `toProd` preserves complex scalar multiplication. -/
@[simp, grind =] theorem toProd_smul (c : ℂ) (x : GroupAlgZ2) :
    toProd (c • x) = c • toProd x := rfl

/-- The `ℓ¹`-norm formula `‖x‖ = ‖(toProd x).1‖ + ‖(toProd x).2‖` on `GroupAlgZ2`. -/
theorem norm_def (x : GroupAlgZ2) : ‖x‖ = ‖(toProd x).1‖ + ‖(toProd x).2‖ := by
  have h : ‖x‖ = (‖(toProd x).1‖ ^ (1 : ℝ≥0∞).toReal + ‖(toProd x).2‖ ^ (1 : ℝ≥0∞).toReal) ^
      (1 / (1 : ℝ≥0∞).toReal) := WithLp.prod_norm_eq_add (p := 1) (by simp) x
  simpa using h

/-- The `ℓ¹`-norm of `toProd.symm (z, w)` equals `‖z‖ + ‖w‖`. -/
@[simp, grind =] theorem norm_toProd_symm (z w : ℂ) : ‖toProd.symm (z, w)‖ = ‖z‖ + ‖w‖ :=
  norm_def (toProd.symm (z, w))

/-- Unit `(1, 0)` of the group algebra `GroupAlgZ2`. -/
instance instOne : One GroupAlgZ2 where
  one := toProd.symm (1, 0)

/-- `toProd` sends the multiplicative identity `1` to `(1, 0)`. -/
@[simp, grind =] theorem toProd_one : toProd 1 = (1, 0) := rfl

/-- Convolution multiplication on `GroupAlgZ2`. -/
instance instMul : Mul GroupAlgZ2 where
  mul x y := toProd.symm
    ((toProd x).1 * (toProd y).1 + (toProd x).2 * (toProd y).2,
     (toProd x).1 * (toProd y).2 + (toProd x).2 * (toProd y).1)

/-- Coordinate formula for convolution multiplication in `GroupAlgZ2`. -/
@[simp, grind =] theorem toProd_mul (x y : GroupAlgZ2) :
    toProd (x * y) =
      ((toProd x).1 * (toProd y).1 + (toProd x).2 * (toProd y).2,
       (toProd x).1 * (toProd y).2 + (toProd x).2 * (toProd y).1) := rfl

/-- Coordinatewise conjugation on `GroupAlgZ2`. -/
instance instStar : Star GroupAlgZ2 where
  star x := toProd.symm (star (toProd x).1, star (toProd x).2)

/-- Coordinate formula for the involution `star` on `GroupAlgZ2`. -/
@[simp, grind =] theorem toProd_star (x : GroupAlgZ2) :
    toProd (star x) = (star (toProd x).1, star (toProd x).2) := rfl

/-- Commutative ring structure on `GroupAlgZ2`. -/
instance instCommRing : CommRing GroupAlgZ2 :=
  { instNormedAddCommGroup.toAddCommGroup with
    mul := (· * ·)
    one := 1
    left_distrib := fun a b c ↦ by ext <;> simp <;> ring
    right_distrib := fun a b c ↦ by ext <;> simp <;> ring
    zero_mul := fun a ↦ by ext <;> simp
    mul_zero := fun a ↦ by ext <;> simp
    mul_assoc := fun a b c ↦ by ext <;> simp <;> ring
    one_mul := fun a ↦ by ext <;> simp
    mul_one := fun a ↦ by ext <;> simp
    mul_comm := fun a b ↦ by ext <;> simp <;> ring }

/-- Normed commutative ring structure on `GroupAlgZ2`. -/
instance instNormedCommRing : NormedCommRing GroupAlgZ2 where
  __ := instCommRing
  __ := instNormedAddCommGroup
  dist_eq x y := instNormedAddCommGroup.dist_eq x y
  norm_mul_le x y := by
    rw [norm_def (x * y), norm_def x, norm_def y, toProd_mul]
    have h1 : ‖(toProd x).1 * (toProd y).1 + (toProd x).2 * (toProd y).2‖ ≤
        ‖(toProd x).1‖ * ‖(toProd y).1‖ + ‖(toProd x).2‖ * ‖(toProd y).2‖ :=
      (norm_add_le _ _).trans (by simp)
    have h2 : ‖(toProd x).1 * (toProd y).2 + (toProd x).2 * (toProd y).1‖ ≤
        ‖(toProd x).1‖ * ‖(toProd y).2‖ + ‖(toProd x).2‖ * ‖(toProd y).1‖ :=
      (norm_add_le _ _).trans (by simp)
    linarith

/-- `‖(1 : GroupAlgZ2)‖ = 1`. -/
instance instNormOneClass : NormOneClass GroupAlgZ2 where
  norm_one := by rw [norm_def (1 : GroupAlgZ2), toProd_one]; simp

/-- Unital `ℂ`-algebra structure on `GroupAlgZ2`. -/
instance instAlgebraComplex : Algebra ℂ GroupAlgZ2 :=
  Algebra.ofModule
    (fun c x y ↦ by ext <;> simp <;> ring)
    (fun c x y ↦ by ext <;> simp <;> ring)

/-- Coordinate formula for the scalar embedding `algebraMap ℂ GroupAlgZ2`. -/
@[simp, grind =] theorem toProd_algebraMap (c : ℂ) :
    toProd (algebraMap ℂ GroupAlgZ2 c) = (c, 0) := by
  rw [Algebra.algebraMap_eq_smul_one]
  ext <;> simp

/-- Normed `ℂ`-algebra structure on `GroupAlgZ2`. -/
instance instNormedAlgebra : NormedAlgebra ℂ GroupAlgZ2 where
  __ := instAlgebraComplex
  norm_smul_le := instNormedSpace.norm_smul_le

/-- `StarRing` structure on `GroupAlgZ2`. -/
instance instStarRing : StarRing GroupAlgZ2 where
  star := star
  star_involutive x := by ext <;> simp
  star_mul x y := by ext <;> simp <;> ring
  star_add x y := by ext <;> simp

/-- `StarModule ℂ` structure on `GroupAlgZ2`. -/
instance instStarModule : StarModule ℂ GroupAlgZ2 where
  star_smul c x := by
    ext
    · change star (c * (toProd x).1) = star c * star (toProd x).1
      rw [star_mul']
    · change star (c * (toProd x).2) = star c * star (toProd x).2
      rw [star_mul']

/-- Isometric involution on `GroupAlgZ2`. -/
instance instNormedStarGroup : NormedStarGroup GroupAlgZ2 where
  norm_star_le x := by rw [norm_def (star x), norm_def x, toProd_star]; simp

/-- The discrete Fourier ⋆-algebra isomorphism `F : GroupAlgZ2 ≃⋆ₐ[ℂ] (ℂ × ℂ)` sending
`(a₀, a₁) ↦ (a₀ + a₁, a₀ - a₁)`. -/
def fourierStarAlgEquiv : GroupAlgZ2 ≃⋆ₐ[ℂ] (ℂ × ℂ) :=
  StarAlgEquiv.ofStarAlgHom
    { toFun := fun x : GroupAlgZ2 ↦ ((toProd x).1 + (toProd x).2, (toProd x).1 - (toProd x).2)
      map_one' := by ext <;> simp
      map_mul' := fun x y ↦ by ext <;> simp <;> ring
      map_zero' := by ext <;> simp
      map_add' := fun x y ↦ by ext <;> simp <;> ring
      commutes' := fun c ↦ by ext <;> simp
      map_star' := fun x ↦ by ext <;> simp }
    { toFun := fun z : ℂ × ℂ ↦ toProd.symm ((2 : ℂ)⁻¹ * (z.1 + z.2), (2 : ℂ)⁻¹ * (z.1 - z.2))
      map_one' := by ext <;> simp; norm_num
      map_mul' := fun z w ↦ by ext <;> simp <;> ring
      map_zero' := by ext <;> simp
      map_add' := fun z w ↦ by ext <;> simp <;> ring
      commutes' := fun c ↦ by ext <;> simp; ring
      map_star' := fun z ↦ by ext <;> simp }
    (by ext z <;> simp <;> ring)
    (by ext x <;> simp <;> ring)

/-- Explicit evaluation formula for the discrete Fourier isomorphism `fourierStarAlgEquiv`. -/
@[simp, grind =] theorem fourierStarAlgEquiv_apply (x : GroupAlgZ2) :
    fourierStarAlgEquiv x = ((toProd x).1 + (toProd x).2, (toProd x).1 - (toProd x).2) := rfl

/-- Exact formula for the enveloping C⋆-seminorm on `GroupAlgZ2`:
`envelopingSeminorm GroupAlgZ2 x = max ‖(toProd x).1 + (toProd x).2‖ ‖(toProd x).1 - (toProd x).2‖`.
-/
theorem envelopingSeminorm_apply (x : GroupAlgZ2) :
    envelopingSeminorm GroupAlgZ2 x =
      max ‖(toProd x).1 + (toProd x).2‖ ‖(toProd x).1 - (toProd x).2‖ := by
  change envelopingSeminorm GroupAlgZ2 x = ‖fourierStarAlgEquiv x‖
  refine le_antisymm
    (envelopingSeminorm_le_iff.mpr fun p ↦ ?_)
    (norm_starHom_le_envelopingSeminorm fourierStarAlgEquiv.toStarAlgHom x)
  have hp : p x =
      (p.comp fourierStarAlgEquiv.symm.toNonUnitalStarAlgHom) (fourierStarAlgEquiv x) := by
    change p x = p (fourierStarAlgEquiv.symm (fourierStarAlgEquiv x))
    rw [fourierStarAlgEquiv.symm_apply_apply]
  rw [hp]
  exact (p.comp fourierStarAlgEquiv.symm.toNonUnitalStarAlgHom).apply_le_norm
    (fourierStarAlgEquiv x)

/-- `GroupAlgZ2` is ⋆-semisimple (`starRadical GroupAlgZ2 = ⊥`). -/
instance instIsStarSemisimple : IsStarSemisimple GroupAlgZ2 := by
  rw [isStarSemisimple_iff_injective_toEnveloping, toEnveloping_injective_iff]
  intro x hx
  apply fourierStarAlgEquiv.injective
  rw [map_zero, ← norm_eq_zero, Prod.norm_def]
  change max ‖(toProd x).1 + (toProd x).2‖ ‖(toProd x).1 - (toProd x).2‖ = 0
  rwa [← envelopingSeminorm_apply]

/-- The element `x = (1, i)` in `GroupAlgZ2`. -/
def witnessElem : GroupAlgZ2 := toProd.symm (1, Complex.I)

/-- Underlying pair `(1, i)` of `witnessElem`. -/
@[simp, grind =] theorem toProd_witnessElem : toProd witnessElem = (1, Complex.I) := rfl

/-- **Separation of `envelopingSeminorm` from the Banach-algebra norm on `GroupAlgZ2`**: at
`x = (1, i)`, `envelopingSeminorm GroupAlgZ2 x = √2 < 2 = ‖x‖` and
`‖star x * x‖ = 2 < 4 = ‖x‖ ^ 2`. -/
theorem envelopingSeminorm_witness_lt_norm :
    envelopingSeminorm GroupAlgZ2 witnessElem = √2 ∧
      ‖witnessElem‖ = 2 ∧
      envelopingSeminorm GroupAlgZ2 witnessElem < ‖witnessElem‖ ∧
      ‖star witnessElem * witnessElem‖ = 2 ∧
      ‖star witnessElem * witnessElem‖ < ‖witnessElem‖ ^ 2 := by
  have h1pI : ‖(1 : ℂ) + Complex.I‖ = √2 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    norm_num
  have h1mI : ‖(1 : ℂ) - Complex.I‖ = √2 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    norm_num
  have henv : envelopingSeminorm GroupAlgZ2 witnessElem = √2 := by
    rw [envelopingSeminorm_apply, toProd_witnessElem, h1pI, h1mI, max_self]
  have hnorm : ‖witnessElem‖ = 2 := by
    rw [norm_def witnessElem, toProd_witnessElem]
    norm_num
  have hsq : star witnessElem * witnessElem = toProd.symm (2, 0) := by
    ext <;> simp; ring
  have hnorm_sq : ‖star witnessElem * witnessElem‖ = 2 := by
    rw [hsq, norm_toProd_symm]
    simp
  have hsqrt_lt : √2 < (2 : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  exact ⟨henv, hnorm, by linarith, hnorm_sq, by nlinarith⟩

end GroupAlgZ2

end GroupAlgZ2Witness

end StarAlgebra
