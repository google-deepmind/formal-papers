module

public import PaperLib.RingTheory.Flat.PureInjective
public import PaperLib.RingTheory.OreLocalization.UniformDimension
public import PaperLib.RingTheory.QuasiFrobenius.Annihilator
public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.RingTheory.LocalRing.Defs

import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Centrally $s$-Unital Ideals, AIP Rings, and Quasi-Baer Rings

This module develops left, right, and centrally $s$-unital ideals in associative rings, together
with left AIP rings, centrally left AIP rings, and quasi-Baer rings:

1. **$s$-Unital and centrally $s$-unital ideals**: `Ideal.IsRightSUnital`, `Ideal.IsLeftSUnital`,
   and `Ideal.IsCentrallySUnital`, Tominaga's finite-subset central local identity
   `Ideal.IsCentrallySUnital.exists_finset_mul_eq`, and Fieldhouse's theorem
   `LinearMap.IsPureMono.isRightSUnital_ideal` that every pure left ideal is right $s$-unital.
2. **AIP, centrally AIP, and quasi-Baer rings**: `Ring.IsLeftAIP`, `Ring.IsCentrallyLeftAIP`,
   and `Ring.IsQuasiBaerRing`, `RingEquiv` invariance, semiprimeness of centrally left AIP rings
   (`Ring.IsCentrallyLeftAIP.toIsSemiprimeRing`), primeness of local left AIP rings
   (`Ring.IsLeftAIP.isPrimeRing_of_isLocalRing`), equivalence with quasi-Baer in the semiprime
   finite-right-uniform-dimension regime
   (`Ring.IsCentrallyLeftAIP.toIsQuasiBaerRing_of_hasFiniteGoldieDim`), and positive and negative
   witnesses over prime rings and `ZMod 4`.

## Main declarations

* `Ideal.IsRightSUnital`, `Ideal.IsLeftSUnital`, `Ideal.IsCentrallySUnital`,
  `Ideal.IsCentrallySUnital.exists_finset_mul_eq`, `LinearMap.IsPureMono.isRightSUnital_ideal`.
* `Ring.IsLeftAIP`, `Ring.IsCentrallyLeftAIP`, `Ring.IsQuasiBaerRing`,
  `RingEquiv.isLeftAIP_iff`, `RingEquiv.isCentrallyLeftAIP_iff`, `RingEquiv.isQuasiBaerRing_iff`.
* `Ring.IsCentrallyLeftAIP.toIsSemiprimeRing`, `Ring.IsLeftAIP.isPrimeRing_of_isLocalRing`,
  `Ring.IsQuasiBaerRing.toIsCentrallyLeftAIP_of_isSemiprimeRing`,
  `Ring.IsCentrallyLeftAIP.toIsQuasiBaerRing_of_hasFiniteGoldieDim`.
* `Ring.isCentrallyLeftAIP_of_isPrimeRing`, `Ring.not_isLeftAIP_zmod_four`,
  `Ring.not_isCentrallyLeftAIP_zmod_four`.

## References

* Shiv Kumar, Ashok Ji Gupta, *Centrally endo-AIP Modules*, arXiv:2209.08519 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace Ideal

section Semiring

variable {R : Type*} [Semiring R]

/-- A left ideal `I` of a semiring `R` is *right $s$-unital* if every element `a ∈ I` admits a
local right identity `e ∈ I` with `a * e = a`. -/
@[expose] def IsRightSUnital (I : Ideal R) : Prop :=
  ∀ a ∈ I, ∃ e ∈ I, a * e = a

/-- Definitional expansion of `Ideal.IsRightSUnital`. -/
theorem isRightSUnital_def (I : Ideal R) :
    I.IsRightSUnital = (∀ a ∈ I, ∃ e ∈ I, a * e = a) :=
  rfl

/-- Logical characterization of `Ideal.IsRightSUnital`. -/
theorem isRightSUnital_iff (I : Ideal R) :
    I.IsRightSUnital ↔ ∀ a ∈ I, ∃ e ∈ I, a * e = a :=
  Iff.rfl

/-- A left ideal `I` of a semiring `R` is *left $s$-unital* if every element `a ∈ I` admits a
local left identity `e ∈ I` with `e * a = a`. -/
@[expose] def IsLeftSUnital (I : Ideal R) : Prop :=
  ∀ a ∈ I, ∃ e ∈ I, e * a = a

/-- Definitional expansion of `Ideal.IsLeftSUnital`. -/
theorem isLeftSUnital_def (I : Ideal R) :
    I.IsLeftSUnital = (∀ a ∈ I, ∃ e ∈ I, e * a = a) :=
  rfl

/-- Logical characterization of `Ideal.IsLeftSUnital`. -/
theorem isLeftSUnital_iff (I : Ideal R) :
    I.IsLeftSUnital ↔ ∀ a ∈ I, ∃ e ∈ I, e * a = a :=
  Iff.rfl

end Semiring

section Ring

variable {R : Type*} [Ring R]

/-- A left ideal `I` of a ring `R` is *centrally $s$-unital* if every element `a ∈ I` admits a
central local identity `z ∈ I ∩ Z(R)` with `a * z = a` (and hence `z * a = a`). -/
@[expose] def IsCentrallySUnital (I : Ideal R) : Prop :=
  ∀ a ∈ I, ∃ z ∈ I, z ∈ Subring.center R ∧ a * z = a

/-- Definitional expansion of `Ideal.IsCentrallySUnital`. -/
theorem isCentrallySUnital_def (I : Ideal R) :
    I.IsCentrallySUnital = (∀ a ∈ I, ∃ z ∈ I, z ∈ Subring.center R ∧ a * z = a) :=
  rfl

/-- Logical characterization of `Ideal.IsCentrallySUnital`. -/
theorem isCentrallySUnital_iff (I : Ideal R) :
    I.IsCentrallySUnital ↔ ∀ a ∈ I, ∃ z ∈ I, z ∈ Subring.center R ∧ a * z = a :=
  Iff.rfl

/-- Every centrally $s$-unital left ideal is right $s$-unital. -/
theorem IsCentrallySUnital.isRightSUnital {I : Ideal R} (hI : I.IsCentrallySUnital) :
    I.IsRightSUnital := by
  rw [isCentrallySUnital_iff] at hI
  rw [isRightSUnital_iff]
  intro a ha
  obtain ⟨z, hzI, _, haz⟩ := hI a ha
  exact ⟨z, hzI, haz⟩

/-- Every centrally $s$-unital left ideal is left $s$-unital. -/
theorem IsCentrallySUnital.isLeftSUnital {I : Ideal R} (hI : I.IsCentrallySUnital) :
    I.IsLeftSUnital := by
  rw [isCentrallySUnital_iff] at hI
  rw [isLeftSUnital_iff]
  intro a ha
  obtain ⟨z, hzI, hzC, haz⟩ := hI a ha
  exact ⟨z, hzI, (Subring.mem_center_iff.mp hzC a).symm.trans haz⟩

/-- The bottom left ideal `⊥` is centrally $s$-unital. -/
theorem isCentrallySUnital_bot : (⊥ : Ideal R).IsCentrallySUnital := by
  rw [isCentrallySUnital_iff]
  intro a ha
  rw [Submodule.mem_bot] at ha
  subst ha
  exact ⟨0, Submodule.zero_mem _, Subring.zero_mem _, zero_mul 0⟩

/-- The top left ideal `⊤` is centrally $s$-unital. -/
theorem isCentrallySUnital_top : (⊤ : Ideal R).IsCentrallySUnital := by
  rw [isCentrallySUnital_iff]
  exact fun a _ ↦ ⟨1, Submodule.mem_top, Subring.one_mem _, mul_one a⟩

/-- **Finite-subset central local identity**: in a centrally $s$-unital left ideal `I` of a ring
`R`, every finite subset `s : Finset R` contained in `I` admits a common central element
`z ∈ I ∩ Z(R)` such that `a * z = a` for all `a ∈ s`. -/
theorem IsCentrallySUnital.exists_finset_mul_eq {I : Ideal R} (hI : I.IsCentrallySUnital)
    (s : Finset R) (hs : (s : Set R) ⊆ I) :
    ∃ z ∈ I, z ∈ Subring.center R ∧ ∀ a ∈ s, a * z = a := by
  classical
  rw [isCentrallySUnital_iff] at hI
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, I.zero_mem, Subring.zero_mem _, fun _ hx ↦ False.elim (Finset.notMem_empty _ hx)⟩
  | @insert a t hat ih =>
    have hts : (t : Set R) ⊆ I :=
      Set.Subset.trans (Finset.coe_subset.mpr (Finset.subset_insert a t)) hs
    have haI : a ∈ I := hs (Finset.mem_coe.mpr (Finset.mem_insert_self a t))
    obtain ⟨z₁, hz₁I, hz₁C, hz₁⟩ := ih hts
    have ha_sub : a - a * z₁ ∈ I := I.sub_mem haI (I.mul_mem_left a hz₁I)
    obtain ⟨z₂, hz₂I, hz₂C, hz₂⟩ := hI (a - a * z₁) ha_sub
    refine ⟨z₁ + z₂ - z₁ * z₂,
      I.sub_mem (I.add_mem hz₁I hz₂I) (I.mul_mem_left z₁ hz₂I),
      Subring.sub_mem _ (Subring.add_mem _ hz₁C hz₂C) (Subring.mul_mem _ hz₁C hz₂C), ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxt
    · calc
        x * (z₁ + z₂ - z₁ * z₂) = x * z₁ + (x - x * z₁) * z₂ := by noncomm_ring
        _ = x * z₁ + (x - x * z₁) := by rw [hz₂]
        _ = x := add_sub_cancel _ _
    · calc
        x * (z₁ + z₂ - z₁ * z₂) = x * z₁ + (x - x * z₁) * z₂ := by noncomm_ring
        _ = x := by rw [hz₁ x hxt, sub_self, zero_mul, add_zero]

end Ring

end Ideal

section PureIdeal

universe u

variable {R : Type u} [Ring R]

/-- **Fieldhouse's purity criterion for one-sided ideals**: every left ideal `I : Ideal R` whose
subtype inclusion `I.subtype : I →ₗ[R] R` is a pure monomorphism (`LinearMap.IsPureMono`) is
right $s$-unital (`I.IsRightSUnital`). -/
theorem LinearMap.IsPureMono.isRightSUnital_ideal {I : Ideal R}
    (hI : LinearMap.IsPureMono I.subtype) : I.IsRightSUnital := by
  rw [Ideal.isRightSUnital_iff]
  intro a ha
  let f : R →ₗ[R] R := LinearMap.mulRight R a
  let g : R →ₗ[R] I :=
    { toFun := fun r ↦ ⟨r * a, I.mul_mem_left r ha⟩
      map_add' := fun r₁ r₂ ↦ Subtype.ext (add_mul r₁ r₂ a)
      map_smul' := fun r₁ r₂ ↦ Subtype.ext (mul_assoc r₁ r₂ a) }
  have hfg : LinearMap.id.comp f = I.subtype.comp g := by
    ext
    simp [f, g]
  obtain ⟨h₀, hh₀⟩ := hI.2 f g ⟨LinearMap.id, hfg⟩
  refine ⟨(h₀ 1 : R), (h₀ 1).property, ?_⟩
  have h1 := congrArg Subtype.val (LinearMap.congr_fun hh₀ 1)
  simp only [LinearMap.comp_apply, f, LinearMap.mulRight_apply, one_mul, g, LinearMap.coe_mk,
    AddHom.coe_mk] at h1
  have h2 : (h₀ (a • (1 : R)) : R) = a := by simpa using h1
  rw [map_smul, SetLike.val_smul, smul_eq_mul] at h2
  exact h2

end PureIdeal

namespace Ring

section Classes

variable (R : Type*) [Ring R]

/-- A ring `R` is a *left AIP ring* if for every two-sided ideal `I` of `R`, the left annihilator
`Ring.leftAnnihilator (I : Set R)` is a right $s$-unital left ideal of `R`. -/
class IsLeftAIP : Prop where
  /-- The left annihilator of every two-sided ideal is right $s$-unital. -/
  isRightSUnital_leftAnnihilator :
    ∀ I : TwoSidedIdeal R, (Ring.leftAnnihilator (I : Set R)).IsRightSUnital

/-- A ring `R` is a *centrally left AIP ring* if for every two-sided ideal `I` of `R`, the left
annihilator `Ring.leftAnnihilator (I : Set R)` is a centrally $s$-unital left ideal of `R`. -/
class IsCentrallyLeftAIP : Prop where
  /-- The left annihilator of every two-sided ideal is centrally $s$-unital. -/
  isCentrallySUnital_leftAnnihilator :
    ∀ I : TwoSidedIdeal R, (Ring.leftAnnihilator (I : Set R)).IsCentrallySUnital

/-- A ring `R` is a *quasi-Baer ring* if for every two-sided ideal `I` of `R`, the left annihilator
`Ring.leftAnnihilator (I : Set R)` is generated as a left ideal by an idempotent element. -/
class IsQuasiBaerRing : Prop where
  /-- The left annihilator of every two-sided ideal is generated by an idempotent. -/
  exists_idempotent_leftAnnihilator :
    ∀ I : TwoSidedIdeal R, ∃ e : R, IsIdempotentElem e ∧
      Ring.leftAnnihilator (I : Set R) = Ideal.span {e}

/-- Definitional expansion of `Ring.IsLeftAIP`. -/
theorem isLeftAIP_def :
    IsLeftAIP R =
      (∀ I : TwoSidedIdeal R, (Ring.leftAnnihilator (I : Set R)).IsRightSUnital) := by
  ext
  exact ⟨fun h ↦ h.isRightSUnital_leftAnnihilator, fun h ↦ ⟨h⟩⟩

/-- Logical characterization of `Ring.IsLeftAIP`. -/
theorem isLeftAIP_iff :
    IsLeftAIP R ↔ ∀ I : TwoSidedIdeal R, (Ring.leftAnnihilator (I : Set R)).IsRightSUnital :=
  ⟨fun h ↦ h.isRightSUnital_leftAnnihilator, fun h ↦ ⟨h⟩⟩

/-- Definitional expansion of `Ring.IsCentrallyLeftAIP`. -/
theorem isCentrallyLeftAIP_def :
    IsCentrallyLeftAIP R =
      (∀ I : TwoSidedIdeal R, (Ring.leftAnnihilator (I : Set R)).IsCentrallySUnital) := by
  ext
  exact ⟨fun h ↦ h.isCentrallySUnital_leftAnnihilator, fun h ↦ ⟨h⟩⟩

/-- Logical characterization of `Ring.IsCentrallyLeftAIP`. -/
theorem isCentrallyLeftAIP_iff :
    IsCentrallyLeftAIP R ↔
      ∀ I : TwoSidedIdeal R, (Ring.leftAnnihilator (I : Set R)).IsCentrallySUnital :=
  ⟨fun h ↦ h.isCentrallySUnital_leftAnnihilator, fun h ↦ ⟨h⟩⟩

/-- Definitional expansion of `Ring.IsQuasiBaerRing`. -/
theorem isQuasiBaerRing_def :
    IsQuasiBaerRing R =
      (∀ I : TwoSidedIdeal R, ∃ e : R, IsIdempotentElem e ∧
        Ring.leftAnnihilator (I : Set R) = Ideal.span {e}) := by
  ext
  exact ⟨fun h ↦ h.exists_idempotent_leftAnnihilator, fun h ↦ ⟨h⟩⟩

/-- Logical characterization of `Ring.IsQuasiBaerRing`. -/
theorem isQuasiBaerRing_iff :
    IsQuasiBaerRing R ↔
      ∀ I : TwoSidedIdeal R, ∃ e : R, IsIdempotentElem e ∧
        Ring.leftAnnihilator (I : Set R) = Ideal.span {e} :=
  ⟨fun h ↦ h.exists_idempotent_leftAnnihilator, fun h ↦ ⟨h⟩⟩

end Classes

private abbrev PrinRightIdeal (R : Type*) [Ring R] (x : R) : Submodule Rᵐᵒᵖ R :=
  LinearMap.range (LinearMap.mulLeft Rᵐᵒᵖ x)

section StructureTheorems

variable {R : Type*} [Ring R]

/-- Every centrally left AIP ring is a left AIP ring. -/
instance IsCentrallyLeftAIP.toIsLeftAIP [hR : IsCentrallyLeftAIP R] : IsLeftAIP R where
  isRightSUnital_leftAnnihilator I :=
    (hR.isCentrallySUnital_leftAnnihilator I).isRightSUnital

/-- **Semiprimeness of centrally left AIP rings**: every centrally left AIP ring is semiprime. -/
instance IsCentrallyLeftAIP.toIsSemiprimeRing [hR : IsCentrallyLeftAIP R] : IsSemiprimeRing R := by
  rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero]
  intro a ha
  let I : TwoSidedIdeal R := TwoSidedIdeal.span {a}
  have haI : a ∈ Ring.leftAnnihilator (I : Set R) := by
    rw [Ring.mem_leftAnnihilator]
    intro s hs
    have hmem : s ∈ TwoSidedIdeal.span ({a} : Set R) := hs
    clear hs
    suffices h : ∀ r : R, (a * r) * s = 0 by simpa using h 1
    induction hmem using TwoSidedIdeal.span_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ha
    | zero => intro _; exact mul_zero _
    | add x y _ _ ihx ihy => intro r; rw [mul_add, ihx r, ihy r, add_zero]
    | neg x _ ihx => intro r; rw [mul_neg, ihx r, neg_zero]
    | left_absorb t x _ ihx =>
      intro r
      rw [← mul_assoc, mul_assoc a r t]
      exact ihx (r * t)
    | right_absorb t x _ ihx =>
      intro r
      rw [← mul_assoc, ihx r, zero_mul]
  have hI_cent := (Ideal.isCentrallySUnital_iff _).mp (hR.isCentrallySUnital_leftAnnihilator I)
  obtain ⟨z, hzL, hzC, haz⟩ := hI_cent a haI
  have hza : z * a = 0 :=
    Ring.mem_leftAnnihilator.mp hzL a (TwoSidedIdeal.subset_span (Set.mem_singleton a))
  calc
    a = a * z := haz.symm
    _ = z * a := Subring.mem_center_iff.mp hzC a
    _ = 0 := hza

/-- **Primeness of local left AIP rings**: every local left AIP ring is a prime ring. -/
theorem IsLeftAIP.isPrimeRing_of_isLocalRing [hR : IsLeftAIP R] [IsLocalRing R] :
    IsPrimeRing R := by
  rw [isPrimeRing_iff_forall_mul_mul_eq_zero]
  refine ⟨inferInstance, fun a b hab ↦ ?_⟩
  by_cases hb : b = 0
  · exact Or.inr hb
  · left
    let I : TwoSidedIdeal R := TwoSidedIdeal.span {b}
    have haI : a ∈ Ring.leftAnnihilator (I : Set R) := by
      rw [Ring.mem_leftAnnihilator]
      intro s hs
      have hmem : s ∈ TwoSidedIdeal.span ({b} : Set R) := hs
      clear hs
      suffices h : ∀ r : R, (a * r) * s = 0 by simpa using h 1
      induction hmem using TwoSidedIdeal.span_induction with
      | mem x hx =>
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact hab
      | zero => intro _; exact mul_zero _
      | add x y _ _ ihx ihy => intro r; rw [mul_add, ihx r, ihy r, add_zero]
      | neg x _ ihx => intro r; rw [mul_neg, ihx r, neg_zero]
      | left_absorb t x _ ihx =>
        intro r
        rw [← mul_assoc, mul_assoc a r t]
        exact ihx (r * t)
      | right_absorb t x _ ihx =>
        intro r
        rw [← mul_assoc, ihx r, zero_mul]
    obtain ⟨z, hzL, haz⟩ := hR.isRightSUnital_leftAnnihilator I a haI
    have hzb : z * b = 0 :=
      Ring.mem_leftAnnihilator.mp hzL b (TwoSidedIdeal.subset_span (Set.mem_singleton b))
    have hnot_unit : ¬ IsUnit z := by
      rintro ⟨u, rfl⟩
      have : (u : R) * b = 0 := hzb
      exact hb (by simpa using congrArg ((↑u⁻¹ : R) * ·) this)
    have hunit : IsUnit (1 - z) :=
      (IsLocalRing.isUnit_or_isUnit_one_sub_self z).resolve_left hnot_unit
    obtain ⟨u, hu⟩ := hunit
    have ha_sub : a * (1 - z) = 0 := by rw [mul_sub, mul_one, haz, sub_self]
    have : a * (u : R) = 0 := by rwa [← hu] at ha_sub
    simpa using congrArg (· * (↑u⁻¹ : R)) this

private lemma central_of_right_semicentral_of_isSemiprimeRing [hSemi : IsSemiprimeRing R]
    {e : R} (he : IsIdempotentElem e) (hsemi : ∀ x : R, e * x * e = e * x) :
    e ∈ Subring.center R := by
  rw [Subring.mem_center_iff]
  intro x
  have hy : (1 - e) * x * e = 0 := by
    apply (isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp hSemi) ((1 - e) * x * e)
    intro r
    have h1 : e * (r * (1 - e)) = 0 := by
      calc
        e * (r * (1 - e)) = e * (r * (1 - e)) * e := (hsemi _).symm
        _ = e * r * ((1 - e) * e) := by noncomm_ring
        _ = 0 := by rw [sub_mul, one_mul, he.eq, sub_self, mul_zero]
    calc
      (1 - e) * x * e * r * ((1 - e) * x * e)
          = (1 - e) * x * (e * (r * (1 - e))) * x * e := by noncomm_ring
      _ = 0 := by rw [h1, mul_zero, zero_mul, zero_mul]
  have h1 : x * e = e * x * e := by
    rw [sub_mul, one_mul, sub_mul] at hy
    exact sub_eq_zero.mp hy
  exact h1.trans (hsemi x)

/-- **Semiprime quasi-Baer rings are centrally left AIP**. -/
theorem IsQuasiBaerRing.toIsCentrallyLeftAIP_of_isSemiprimeRing
    [hQB : IsQuasiBaerRing R] [IsSemiprimeRing R] : IsCentrallyLeftAIP R where
  isCentrallySUnital_leftAnnihilator I := by
    rw [Ideal.isCentrallySUnital_iff]
    obtain ⟨e, he, hI⟩ := hQB.exists_idempotent_leftAnnihilator I
    have heL : e ∈ Ring.leftAnnihilator (I : Set R) := by
      rw [hI]
      exact Ideal.subset_span (Set.mem_singleton e)
    have hsemi : ∀ x : R, e * x * e = e * x := by
      intro x
      have hexL : e * x ∈ Ring.leftAnnihilator (I : Set R) := by
        rw [Ring.mem_leftAnnihilator]
        intro s hs
        rw [mul_assoc]
        exact Ring.mem_leftAnnihilator.mp heL (x * s) (TwoSidedIdeal.mul_mem_left I x s hs)
      rw [hI, Ideal.mem_span_singleton'] at hexL
      obtain ⟨r, hr⟩ := hexL
      calc
        e * x * e = (r * e) * e := by rw [hr]
        _ = r * (e * e) := mul_assoc r e e
        _ = r * e := by rw [he.eq]
        _ = e * x := hr
    have heC : e ∈ Subring.center R := central_of_right_semicentral_of_isSemiprimeRing he hsemi
    intro a ha
    rw [hI, Ideal.mem_span_singleton'] at ha
    obtain ⟨r, rfl⟩ := ha
    refine ⟨e, heL, heC, ?_⟩
    rw [mul_assoc, he.eq]

private lemma prinRightIdeal_ne_bot {x : R} (hx : x ≠ 0) :
    PrinRightIdeal R x ≠ ⊥ := by
  intro hbot
  apply hx
  have hmem : x ∈ PrinRightIdeal R x := ⟨1, mul_one x⟩
  rw [hbot, Submodule.mem_bot] at hmem
  exact hmem

private lemma exists_essential_finset_right_ideal
    (hdim : Module.HasFiniteGoldieDim Rᵐᵒᵖ R) (E : TwoSidedIdeal R)
    (hE : Ring.leftAnnihilator (E : Set R) = ⊥) :
    ∃ l : List R, (∀ x ∈ l, x ≠ 0 ∧ x ∈ E) ∧
      ∀ K : Submodule Rᵐᵒᵖ R, K ≠ ⊥ →
        K ⊓ (⨆ i : Fin l.length, PrinRightIdeal R l[i]) ≠ ⊥ := by
  classical
  by_contra! hno
  have hall : ∀ (l : List R), (∀ x ∈ l, x ≠ 0 ∧ x ∈ E) →
      iSupIndep (fun i : Fin l.length ↦ PrinRightIdeal R l[i]) →
      ∃ x : R, (x ≠ 0 ∧ x ∈ E) ∧
        Disjoint (PrinRightIdeal R x) (⨆ i : Fin l.length, PrinRightIdeal R l[i]) := by
    intro l hlS hlI
    by_contra! hlmax
    obtain ⟨K, hK, hdisj⟩ := hno l hlS
    have hex : ∃ k ∈ K, k ≠ 0 := by
      by_contra! hall0
      apply hK
      ext x
      simp only [Submodule.mem_bot]
      exact ⟨fun hx ↦ hall0 x hx, fun h ↦ h ▸ K.zero_mem⟩
    obtain ⟨k, hkK, hk0⟩ := hex
    have hk_not_annE : k ∉ Ring.leftAnnihilator (E : Set R) := by
      rw [hE, Submodule.mem_bot]
      exact hk0
    rw [Ring.mem_leftAnnihilator] at hk_not_annE
    push Not at hk_not_annE
    obtain ⟨e, heE, hke0⟩ := hk_not_annE
    have hke_mem_K : k * e ∈ K := by simpa using K.smul_mem (MulOpposite.op e) hkK
    have hke_mem_E : k * e ∈ E := TwoSidedIdeal.mul_mem_left E k e heE
    have hnot_disj := hlmax (k * e) ⟨hke0, hke_mem_E⟩
    rw [Submodule.disjoint_def] at hnot_disj
    push Not at hnot_disj
    obtain ⟨y, hy1, hy2, hy0⟩ := hnot_disj
    obtain ⟨r, rfl⟩ := hy1
    apply hy0
    have hmem : (k * e) * r ∈ K ⊓ (⨆ i : Fin l.length, PrinRightIdeal R l[i]) :=
      ⟨by simpa using K.smul_mem (MulOpposite.op r) hke_mem_K, hy2⟩
    rw [hdisj, Submodule.mem_bot] at hmem
    exact hmem
  let State := {l : List R // (∀ x ∈ l, x ≠ 0 ∧ x ∈ E) ∧
    iSupIndep (fun i : Fin l.length ↦ PrinRightIdeal R l[i])}
  let step : State → State := fun ⟨l, hlS, hlI⟩ ↦ by
    let x := Classical.choose (hall l hlS hlI)
    have hx := Classical.choose_spec (hall l hlS hlI)
    refine ⟨x :: l, ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hyl
      · exact hx.1
      · exact hlS y hyl
    · rw [iSupIndep_def]
      intro ⟨i, hi⟩
      cases i with
      | zero =>
        have hsup : (⨆ (j : Fin (x :: l).length) (_ : j ≠ ⟨0, hi⟩),
            PrinRightIdeal R (x :: l)[j]) =
            ⨆ k : Fin l.length, PrinRightIdeal R l[k] := by
          refine le_antisymm ?_ ?_
          · refine iSup₂_le fun ⟨j, hj⟩ hj0 ↦ ?_
            cases j with
            | zero => exact False.elim (hj0 rfl)
            | succ k =>
              exact le_iSup (fun k : Fin l.length ↦ PrinRightIdeal R l[k])
                ⟨k, Nat.lt_of_succ_lt_succ hj⟩
          · refine iSup_le fun k ↦ ?_
            exact le_iSup₂ (f := fun (j : Fin (x :: l).length) (_ : j ≠ ⟨0, hi⟩) ↦
              PrinRightIdeal R (x :: l)[j]) ⟨k + 1, Nat.succ_lt_succ k.isLt⟩ (by simp)
        rw [hsup]
        exact hx.2
      | succ k =>
        have hk : k < l.length := Nat.lt_of_succ_lt_succ hi
        have hother : (⨆ (j : Fin (x :: l).length) (_ : j ≠ ⟨k + 1, hi⟩),
            PrinRightIdeal R (x :: l)[j]) ≤
            PrinRightIdeal R x ⊔ ⨆ (m : Fin l.length) (_ : m ≠ ⟨k, hk⟩),
              PrinRightIdeal R l[m] := by
          refine iSup₂_le fun ⟨j, hj⟩ hjk ↦ ?_
          cases j with
          | zero => exact le_sup_left
          | succ m =>
            have hmk : (⟨m, Nat.lt_of_succ_lt_succ hj⟩ : Fin l.length) ≠ ⟨k, hk⟩ := by
              intro h
              exact hjk (Fin.ext (congrArg (· + 1) (congrArg Fin.val h)))
            exact le_sup_of_le_right (le_iSup₂
              (f := fun (m : Fin l.length) (_ : m ≠ ⟨k, hk⟩) ↦ PrinRightIdeal R l[m])
              ⟨m, Nat.lt_of_succ_lt_succ hj⟩ hmk)
        refine Disjoint.mono_right hother ?_
        rw [disjoint_iff, Submodule.eq_bot_iff]
        intro y hy
        obtain ⟨hyk, hysup⟩ := Submodule.mem_inf.mp hy
        have hyk' : y ∈ PrinRightIdeal R l[(⟨k, hk⟩ : Fin l.length)] := by
          have heq : (x :: l)[k + 1] = l[k] := List.getElem_cons_succ x l k hi
          simpa [heq] using hyk
        rw [Submodule.mem_sup] at hysup
        obtain ⟨u, hu, v, hv, rfl⟩ := hysup
        have hle_all : (⨆ (m : Fin l.length) (_ : m ≠ ⟨k, hk⟩), PrinRightIdeal R l[m]) ≤
            ⨆ m : Fin l.length, PrinRightIdeal R l[m] :=
          iSup₂_le fun m _ ↦ le_iSup (fun m : Fin l.length ↦ PrinRightIdeal R l[m]) m
        have hv_in_all : v ∈ ⨆ m : Fin l.length, PrinRightIdeal R l[m] := hle_all hv
        have huv : u + v ∈ ⨆ m : Fin l.length, PrinRightIdeal R l[m] :=
          le_iSup (fun m : Fin l.length ↦ PrinRightIdeal R l[m]) ⟨k, hk⟩ hyk'
        have hu_in_all : u ∈ ⨆ m : Fin l.length, PrinRightIdeal R l[m] := by
          simpa using Submodule.sub_mem _ huv hv_in_all
        have hu0 : u = 0 := by
          have hbot : u ∈ PrinRightIdeal R x ⊓ ⨆ m : Fin l.length, PrinRightIdeal R l[m] :=
            ⟨hu, hu_in_all⟩
          rw [hx.2.eq_bot, Submodule.mem_bot] at hbot
          exact hbot
        subst hu0
        rw [zero_add] at hyk' ⊢
        have hbot : v ∈ PrinRightIdeal R l[(⟨k, hk⟩ : Fin l.length)] ⊓
            ⨆ (m : Fin l.length) (_ : m ≠ ⟨k, hk⟩), PrinRightIdeal R l[m] := ⟨hyk', hv⟩
        rw [((iSupIndep_def.mp hlI) ⟨k, hk⟩).eq_bot, Submodule.mem_bot] at hbot
        exact hbot
  let seq : ℕ → State :=
    Nat.rec ⟨[], fun _ h ↦ by simp at h, by
      rw [iSupIndep_def]
      intro ⟨_, hi⟩
      simp at hi⟩ (fun _ p ↦ step p)
  have hlen : ∀ n : ℕ, (seq n).val.length = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hstep : (seq (n + 1)).val.length = (seq n).val.length + 1 := rfl
      rw [hstep, ih]
  let f : ℕ → Submodule Rᵐᵒᵖ R := fun n ↦
    PrinRightIdeal R ((seq (n + 1)).val[0]'(by rw [hlen (n + 1)]; exact Nat.zero_lt_succ n))
  have hf_ne : ∀ n : ℕ, f n ≠ ⊥ := by
    intro n
    apply prinRightIdeal_ne_bot
    have hmem : (seq (n + 1)).val[0]'(by rw [hlen (n + 1)]; exact Nat.zero_lt_succ n) ∈
        (seq (n + 1)).val := List.getElem_mem _
    exact ((seq (n + 1)).property.1 _ hmem).1
  have hprefix : ∀ (d k : ℕ),
      (seq (k + 1 + d)).val[d]'(by rw [hlen (k + 1 + d)]; omega) =
        (seq (k + 1)).val[0]'(by rw [hlen (k + 1)]; exact Nat.zero_lt_succ k) := by
    intro d k
    induction d with
    | zero => simp
    | succ d ih =>
      have hidx : k + 1 + (d + 1) = (k + 1 + d) + 1 := by omega
      simp only [hidx]
      have hstep : (seq ((k + 1 + d) + 1)).val =
          Classical.choose (hall (seq (k + 1 + d)).val
            (seq (k + 1 + d)).property.1 (seq (k + 1 + d)).property.2) :: (seq (k + 1 +
                d)).val := rfl
      simp only [hstep]
      rw [List.getElem_cons_succ]
      exact ih
  have hf_indep : iSupIndep f := by
    rw [iSupIndep_def]
    intro i
    rw [disjoint_iff, Submodule.eq_bot_iff]
    intro y hy
    obtain ⟨hyi, hysup⟩ := Submodule.mem_inf.mp hy
    rw [Submodule.mem_iSup_iff_exists_finset] at hysup
    obtain ⟨s, hys⟩ := hysup
    let m := max i (s.sup id) + 1
    have him : i < m := by omega
    have hsm : ∀ j ∈ s, j < m := fun j hj ↦ Nat.lt_succ_of_le
      (le_trans (Finset.le_sup (f := id) hj) (le_max_right i _))
    have hfin : iSupIndep (fun k : Fin m ↦ f k.val) := by
      let emb : Fin m ↪ Fin (seq m).val.length :=
        { toFun := fun k ↦ ⟨m - 1 - k.val, by rw [hlen m]; omega⟩
          inj' := fun a b h ↦ by
            have hv : m - 1 - a.val = m - 1 - b.val := congrArg Fin.val h
            exact Fin.ext (by omega) }
      have heq : (fun k : Fin m ↦ f k.val) =
          (fun j : Fin (seq m).val.length ↦ PrinRightIdeal R (seq m).val[j]) ∘ emb := by
        funext ⟨k, hk⟩
        have hm_eq : m = k + 1 + (m - 1 - k) := by omega
        have h1 : (seq m).val[m - 1 - k]'(by rw [hlen m]; omega) =
            (seq (k + 1)).val[0]'(by rw [hlen (k + 1)]; exact Nat.zero_lt_succ k) := by
          simpa [← hm_eq] using hprefix (m - 1 - k) k
        exact congrArg (PrinRightIdeal R) h1.symm
      rw [heq]
      exact (seq m).property.2.comp emb.injective
    have hdisj := (iSupIndep_def.mp hfin) ⟨i, him⟩
    have hys' : y ∈ ⨆ (k : Fin m) (_ : k ≠ ⟨i, him⟩), f k.val := by
      have hle : (⨆ (j : ℕ) (_ : j ∈ s) (_ : j ≠ i), f j) ≤
          ⨆ (k : Fin m) (_ : k ≠ ⟨i, him⟩), f k.val :=
        iSup₂_le fun j hjs ↦ iSup_le fun hji' ↦
          le_iSup₂ (f := fun (k : Fin m) (_ : k ≠ ⟨i, him⟩) ↦ f k.val)
            ⟨j, hsm j hjs⟩ (fun h ↦ hji' (congrArg Fin.val h))
      exact hle hys
    have hbot : y ∈ f i ⊓ ⨆ (k : Fin m) (_ : k ≠ ⟨i, him⟩), f k.val := ⟨hyi, hys'⟩
    rw [hdisj.eq_bot, Submodule.mem_bot] at hbot
    exact hbot
  exact hdim.not_exists_nat_indep ⟨f, hf_ne, hf_indep⟩

private lemma exists_finset_ann_of_mem_sup_centers
    (L : Ideal R) (C : TwoSidedIdeal R) (J : Ideal R)
    (hJ_def : J = Ring.leftAnnihilator (C : Set R))
    (hC_sub : ∀ z, z ∈ L ∧ z ∈ Subring.center R → z ∈ C)
    {x : R} (hx : x ∈ TwoSidedIdeal.span
      {w : R | (w ∈ L ∧ w ∈ Subring.center R) ∨ (w ∈ J ∧ w ∈ Subring.center R)}) :
    ∃ (sL sJ : Finset R),
      (sL : Set R) ⊆ (L : Set R) ∧ (∀ z ∈ sL, z ∈ Subring.center R) ∧
      (sJ : Set R) ⊆ (J : Set R) ∧ (∀ z ∈ sJ, z ∈ Subring.center R) ∧
      ∀ (uL uJ : R), uL ∈ L → uL ∈ Subring.center R → (∀ z ∈ sL, z * uL = z) →
        uJ ∈ J → uJ ∈ Subring.center R → (∀ z ∈ sJ, z * uJ = z) →
        x * (1 - (uL + uJ)) = 0 := by
  classical
  induction hx using TwoSidedIdeal.span_induction with
  | mem w hw =>
    rcases hw with ⟨hwL, hwC⟩ | ⟨hwJ, hwC⟩
    · refine ⟨{w}, ∅, by simp [Set.singleton_subset_iff.mpr hwL], ?_, by simp, by simp, ?_⟩
      · intro z hz
        rw [Finset.mem_singleton] at hz
        exact hz ▸ hwC
      · intro uL uJ _ _ huL huJJ huJC _
        have hwuL : w * uL = w := huL w (Finset.mem_singleton_self w)
        have hwuJ : w * uJ = 0 := by
          rw [Subring.mem_center_iff.mp huJC w]
          rw [hJ_def] at huJJ
          exact Ring.mem_leftAnnihilator.mp huJJ w (hC_sub w ⟨hwL, hwC⟩)
        calc
          w * (1 - (uL + uJ)) = w - (w * uL + w * uJ) := by rw [mul_sub, mul_one, mul_add]
          _ = 0 := by rw [hwuL, hwuJ, add_zero, sub_self]
    · refine ⟨∅, {w}, by simp, by simp, by simp [Set.singleton_subset_iff.mpr hwJ], ?_, ?_⟩
      · intro z hz
        rw [Finset.mem_singleton] at hz
        exact hz ▸ hwC
      · intro uL uJ huLL huLC _ _ _ huJ
        have hwuL : w * uL = 0 := by
          rw [hJ_def] at hwJ
          exact Ring.mem_leftAnnihilator.mp hwJ uL (hC_sub uL ⟨huLL, huLC⟩)
        have hwuJ : w * uJ = w := huJ w (Finset.mem_singleton_self w)
        calc
          w * (1 - (uL + uJ)) = w - (w * uL + w * uJ) := by rw [mul_sub, mul_one, mul_add]
          _ = 0 := by rw [hwuL, hwuJ, zero_add, sub_self]
  | zero =>
    exact ⟨∅, ∅, by simp, by simp, by simp, by simp, fun _ _ _ _ _ _ _ _ ↦ zero_mul _⟩
  | add a b _ _ iha ihb =>
    obtain ⟨sL₁, sJ₁, hsL₁, hcL₁, hsJ₁, hcJ₁, ha⟩ := iha
    obtain ⟨sL₂, sJ₂, hsL₂, hcL₂, hsJ₂, hcJ₂, hb⟩ := ihb
    refine ⟨sL₁ ∪ sL₂, sJ₁ ∪ sJ₂, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.coe_union]
      exact Set.union_subset hsL₁ hsL₂
    · intro z hz
      rcases Finset.mem_union.mp hz with h | h
      · exact hcL₁ z h
      · exact hcL₂ z h
    · rw [Finset.coe_union]
      exact Set.union_subset hsJ₁ hsJ₂
    · intro z hz
      rcases Finset.mem_union.mp hz with h | h
      · exact hcJ₁ z h
      · exact hcJ₂ z h
    · intro uL uJ huLL huLC huL huJJ huJC huJ
      rw [add_mul,
        ha uL uJ huLL huLC (fun z hz ↦ huL z (Finset.mem_union_left _ hz))
          huJJ huJC (fun z hz ↦ huJ z (Finset.mem_union_left _ hz)),
        hb uL uJ huLL huLC (fun z hz ↦ huL z (Finset.mem_union_right _ hz))
          huJJ huJC (fun z hz ↦ huJ z (Finset.mem_union_right _ hz)),
        add_zero]
  | neg a _ iha =>
    obtain ⟨sL₁, sJ₁, hsL₁, hcL₁, hsJ₁, hcJ₁, ha⟩ := iha
    exact ⟨sL₁, sJ₁, hsL₁, hcL₁, hsJ₁, hcJ₁, fun uL uJ huLL huLC huL huJJ huJC huJ ↦ by
      rw [neg_mul, ha uL uJ huLL huLC huL huJJ huJC huJ, neg_zero]⟩
  | left_absorb r a _ iha =>
    obtain ⟨sL₁, sJ₁, hsL₁, hcL₁, hsJ₁, hcJ₁, ha⟩ := iha
    exact ⟨sL₁, sJ₁, hsL₁, hcL₁, hsJ₁, hcJ₁, fun uL uJ huLL huLC huL huJJ huJC huJ ↦ by
      rw [mul_assoc, ha uL uJ huLL huLC huL huJJ huJC huJ, mul_zero]⟩
  | right_absorb r a _ iha =>
    obtain ⟨sL₁, sJ₁, hsL₁, hcL₁, hsJ₁, hcJ₁, ha⟩ := iha
    exact ⟨sL₁, sJ₁, hsL₁, hcL₁, hsJ₁, hcJ₁, fun uL uJ huLL huLC huL huJJ huJC huJ ↦ by
      rw [mul_assoc, Subring.mem_center_iff.mp
        (Subring.sub_mem _ (Subring.one_mem _) (Subring.add_mem _ huLC huJC)) r,
        ← mul_assoc, ha uL uJ huLL huLC huL huJJ huJC huJ, zero_mul]⟩

/-- **Centrally left AIP rings with finite right uniform dimension are quasi-Baer**. -/
theorem IsCentrallyLeftAIP.toIsQuasiBaerRing_of_hasFiniteGoldieDim
    [hR : IsCentrallyLeftAIP R] (hdim : Module.HasFiniteGoldieDim Rᵐᵒᵖ R) :
    IsQuasiBaerRing R := by
  classical
  refine ⟨fun I ↦ ?_⟩
  let L : Ideal R := Ring.leftAnnihilator (I : Set R)
  have hL : L.IsCentrallySUnital := hR.isCentrallySUnital_leftAnnihilator I
  let C : TwoSidedIdeal R := TwoSidedIdeal.span {z : R | z ∈ L ∧ z ∈ Subring.center R}
  let J : Ideal R := Ring.leftAnnihilator (C : Set R)
  have hJ : J.IsCentrallySUnital := hR.isCentrallySUnital_leftAnnihilator C
  let E : TwoSidedIdeal R :=
    TwoSidedIdeal.span {w : R | (w ∈ L ∧ w ∈ Subring.center R) ∨ (w ∈ J ∧ w ∈ Subring.center R)}
  have hE_left_ann : Ring.leftAnnihilator (E : Set R) = ⊥ := by
    ext x
    simp only [Submodule.mem_bot]
    refine ⟨fun hxE ↦ ?_, fun hx0 ↦ hx0 ▸ Submodule.zero_mem _⟩
    have hxJ : x ∈ J := by
      rw [Ring.mem_leftAnnihilator]
      intro c hc
      have hc' : c ∈ TwoSidedIdeal.span {z : R | z ∈ L ∧ z ∈ Subring.center R} := hc
      refine Ring.mem_leftAnnihilator.mp hxE c ?_
      exact TwoSidedIdeal.span_mono (fun z hz ↦ Or.inl hz) hc'
    have hJ' := (Ideal.isCentrallySUnital_iff _).mp hJ
    obtain ⟨u, huJ, huC, hxu⟩ := hJ' x hxJ
    have hux : u * x = 0 := by
      have huE : u ∈ E := TwoSidedIdeal.subset_span (Or.inr ⟨huJ, huC⟩)
      have := Ring.mem_leftAnnihilator.mp hxE u huE
      rwa [Subring.mem_center_iff.mp huC x] at this
    rw [← hxu, Subring.mem_center_iff.mp huC x, hux]
  obtain ⟨l, hlS, hlI_ess⟩ := exists_essential_finset_right_ideal hdim E hE_left_ann
  choose sL_of sJ_of hsL_sub hcL hsJ_sub hcJ hkill using
    fun (x : R) (hx : x ∈ E) ↦ exists_finset_ann_of_mem_sup_centers L C J rfl
      (fun z hz ↦ TwoSidedIdeal.subset_span hz) hx
  let sL : Finset R :=
    Finset.univ.biUnion fun i : Fin l.length ↦ sL_of l[i] (hlS l[i] (List.getElem_mem _)).2
  let sJ : Finset R :=
    Finset.univ.biUnion fun i : Fin l.length ↦ sJ_of l[i] (hlS l[i] (List.getElem_mem _)).2
  have hsL_all : (sL : Set R) ⊆ (L : Set R) := by
    intro z hz
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and, sL] at hz
    obtain ⟨i, hi⟩ := hz
    exact hsL_sub l[i] _ hi
  have hsJ_all : (sJ : Set R) ⊆ (J : Set R) := by
    intro z hz
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and, sJ] at hz
    obtain ⟨i, hi⟩ := hz
    exact hsJ_sub l[i] _ hi
  obtain ⟨uL, huLL, huLC, huL_id⟩ := hL.exists_finset_mul_eq sL hsL_all
  obtain ⟨uJ, huJJ, huJC, huJ_id⟩ := hJ.exists_finset_mul_eq sJ hsJ_all
  let u : R := uL + uJ
  have huC : u ∈ Subring.center R := Subring.add_mem _ huLC huJC
  have h1uC : 1 - u ∈ Subring.center R := Subring.sub_mem _ (Subring.one_mem _) huC
  have hl_ann : ∀ i : Fin l.length, l[i] * (1 - u) = 0 := by
    intro i
    refine hkill l[i] (hlS l[i] (List.getElem_mem _)).2 uL uJ huLL huLC ?_ huJJ huJC ?_
    · intro z hz
      exact huL_id z (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hz⟩)
    · intro z hz
      exact huJ_id z (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hz⟩)
  let I₀ : Submodule Rᵐᵒᵖ R := ⨆ i : Fin l.length, PrinRightIdeal R l[i]
  let I₀_two : TwoSidedIdeal R := TwoSidedIdeal.span (l.toFinset : Set R)
  have h1u_ann_I₀_two : 1 - u ∈ Ring.leftAnnihilator (I₀_two : Set R) := by
    rw [Ring.mem_leftAnnihilator]
    intro x hx
    change x ∈ TwoSidedIdeal.span (l.toFinset : Set R) at hx
    induction hx using TwoSidedIdeal.span_induction with
    | mem z hz =>
      obtain ⟨i, hi, hzi⟩ := List.getElem_of_mem (List.mem_toFinset.mp hz)
      rw [← hzi, ← Subring.mem_center_iff.mp h1uC l[i]]
      exact hl_ann ⟨i, hi⟩
    | zero => exact mul_zero _
    | add a b _ _ iha ihb => rw [mul_add, iha, ihb, add_zero]
    | neg a _ iha => rw [mul_neg, iha, neg_zero]
    | left_absorb r a _ iha =>
      calc
        (1 - u) * (r * a) = ((1 - u) * r) * a := (mul_assoc _ _ _).symm
        _ = (r * (1 - u)) * a := by rw [Subring.mem_center_iff.mp h1uC r]
        _ = r * ((1 - u) * a) := mul_assoc _ _ _
        _ = 0 := by rw [iha, mul_zero]
    | right_absorb a r _ iha => rw [← mul_assoc, iha, zero_mul]
  have hu_eq_one : u = 1 := by
    suffices h : 1 - u = 0 from (sub_eq_zero.mp h).symm
    by_contra h1u0
    have hnot_disj := hlI_ess (PrinRightIdeal R (1 - u)) (prinRightIdeal_ne_bot h1u0)
    rw [ne_eq, ← disjoint_iff, Submodule.disjoint_def] at hnot_disj
    push Not at hnot_disj
    obtain ⟨y, hy1, hy2, hy0⟩ := hnot_disj
    obtain ⟨r, rfl⟩ := hy1
    have hy_I₀_two : (1 - u) * r ∈ I₀_two := by
      have hle : I₀ ≤
          { carrier := (I₀_two : Set R)
            add_mem' := I₀_two.add_mem
            zero_mem' := I₀_two.zero_mem
            smul_mem' := fun s _ hx ↦ TwoSidedIdeal.mul_mem_right I₀_two _
              (MulOpposite.unop s) hx } := by
        refine iSup_le fun i ↦ ?_
        rintro _ ⟨s, hs⟩
        rw [← hs]
        exact TwoSidedIdeal.mul_mem_right I₀_two _ s
          (TwoSidedIdeal.subset_span (List.mem_toFinset.mpr (List.getElem_mem _)))
      exact hle hy2
    apply hy0
    simp only [LinearMap.mulLeft_apply]
    apply (isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp inferInstance) ((1 - u) * r)
    intro s
    have h1us_ann : ((1 - u) * r) * s * (1 - u) = 0 := by
      have hmem : ((1 - u) * r) * s ∈ I₀_two := TwoSidedIdeal.mul_mem_right I₀_two _ s hy_I₀_two
      rw [Subring.mem_center_iff.mp h1uC (((1 - u) * r) * s)]
      exact Ring.mem_leftAnnihilator.mp h1u_ann_I₀_two _ hmem
    calc
      ((1 - u) * r) * s * ((1 - u) * r)
          = (((1 - u) * r) * s * (1 - u)) * r := (mul_assoc _ _ _).symm
      _ = 0 := by rw [h1us_ann, zero_mul]
  have huL_mem_C : uL ∈ C := TwoSidedIdeal.subset_span ⟨huLL, huLC⟩
  have huLJ_zero : uL * uJ = 0 := by
    rw [Subring.mem_center_iff.mp huJC uL]
    exact Ring.mem_leftAnnihilator.mp huJJ uL huL_mem_C
  have huL_idem : IsIdempotentElem uL := by
    calc
      uL * uL = uL * uL + uL * uJ := by rw [huLJ_zero, add_zero]
      _ = uL * u := (mul_add uL uL uJ).symm
      _ = uL * 1 := by rw [hu_eq_one]
      _ = uL := mul_one uL
  refine ⟨uL, huL_idem, le_antisymm ?_ ?_⟩
  · intro a ha
    have hL' := (Ideal.isCentrallySUnital_iff _).mp hL
    obtain ⟨z, hzL, hzC, haz⟩ := hL' a ha
    have hzC_mem : z ∈ C := TwoSidedIdeal.subset_span ⟨hzL, hzC⟩
    have hzuJ : z * uJ = 0 := by
      rw [Subring.mem_center_iff.mp huJC z]
      exact Ring.mem_leftAnnihilator.mp huJJ z hzC_mem
    have hzuL : z * uL = z := by
      calc
        z * uL = z * uL + z * uJ := by rw [hzuJ, add_zero]
        _ = z * u := (mul_add z uL uJ).symm
        _ = z * 1 := by rw [hu_eq_one]
        _ = z := mul_one z
    rw [Ideal.mem_span_singleton']
    refine ⟨a, ?_⟩
    calc
      a * uL = (a * z) * uL := by rw [haz]
      _ = a * (z * uL) := mul_assoc a z uL
      _ = a * z := by rw [hzuL]
      _ = a := haz
  · rw [Ideal.span_singleton_le_iff_mem]
    exact huLL

/-- Every prime ring is centrally left AIP (`Ring.IsCentrallyLeftAIP`). -/
theorem isCentrallyLeftAIP_of_isPrimeRing [hP : IsPrimeRing R] : IsCentrallyLeftAIP R where
  isCentrallySUnital_leftAnnihilator I := by
    by_cases hI : I = ⊥
    · subst hI
      rw [Ideal.isCentrallySUnital_iff]
      intro a _
      exact ⟨1, by simp, Subring.one_mem _, mul_one a⟩
    · have hzero : Ring.leftAnnihilator (I : Set R) = ⊥ := by
        ext a
        simp only [Submodule.mem_bot]
        refine ⟨fun ha ↦ ?_, fun h ↦ h ▸ Submodule.zero_mem _⟩
        have hex : ∃ b ∈ I, b ≠ 0 := by
          by_contra! hall0
          apply hI
          ext x
          simp only [TwoSidedIdeal.mem_bot]
          exact ⟨fun hx ↦ hall0 x hx, fun h ↦ h ▸ I.zero_mem⟩
        obtain ⟨b, hbI, hb0⟩ := hex
        have hab : ∀ r : R, a * r * b = 0 := by
          intro r
          rw [mul_assoc]
          exact Ring.mem_leftAnnihilator.mp ha (r * b) (TwoSidedIdeal.mul_mem_left I r b hbI)
        exact ((isPrimeRing_iff_forall_mul_mul_eq_zero.mp hP).2 a b hab).resolve_right hb0
      rw [hzero]
      exact Ideal.isCentrallySUnital_bot

end StructureTheorems

end Ring

section RingEquiv

private lemma mem_leftAnnihilator_comap {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S)
    (J : TwoSidedIdeal S) (x : R) :
    x ∈ Ring.leftAnnihilator ((J.comap e.toRingHom : TwoSidedIdeal R) : Set R) ↔
      e x ∈ Ring.leftAnnihilator (J : Set S) := by
  simp only [Ring.mem_leftAnnihilator, SetLike.mem_coe, TwoSidedIdeal.mem_comap]
  refine ⟨fun h s hs ↦ ?_, fun h r hr ↦ ?_⟩
  · have h1 := congrArg e (h (e.symm s) (by simpa using hs))
    simpa using h1
  · apply e.injective
    simpa using h (e r) hr

/-- A ring equivalence `e : R ≃+* S` preserves and reflects `Ring.IsLeftAIP`. -/
theorem RingEquiv.isLeftAIP_iff {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    Ring.IsLeftAIP R ↔ Ring.IsLeftAIP S := by
  rw [Ring.isLeftAIP_iff, Ring.isLeftAIP_iff]
  refine ⟨fun h J a ha ↦ ?_, fun h I a ha ↦ ?_⟩
  · obtain ⟨z, hz, haz⟩ := h (J.comap e.toRingHom) (e.symm a)
      ((mem_leftAnnihilator_comap e J (e.symm a)).mpr (by simpa using ha))
    exact ⟨e z, (mem_leftAnnihilator_comap e J z).mp hz, by simpa using congrArg e haz⟩
  · obtain ⟨z, hz, haz⟩ := h (I.comap e.symm.toRingHom) (e a)
      ((mem_leftAnnihilator_comap e.symm I (e a)).mpr (by simpa using ha))
    exact ⟨e.symm z, (mem_leftAnnihilator_comap e.symm I z).mp hz,
      by simpa using congrArg e.symm haz⟩

/-- A ring equivalence `e : R ≃+* S` preserves and reflects `Ring.IsCentrallyLeftAIP`. -/
theorem RingEquiv.isCentrallyLeftAIP_iff {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    Ring.IsCentrallyLeftAIP R ↔ Ring.IsCentrallyLeftAIP S := by
  rw [Ring.isCentrallyLeftAIP_iff, Ring.isCentrallyLeftAIP_iff]
  refine ⟨fun h J ↦ ?_, fun h I ↦ ?_⟩
  · rw [Ideal.isCentrallySUnital_iff]
    intro a ha
    have hJ' := (Ideal.isCentrallySUnital_iff _).mp (h (J.comap e.toRingHom))
    obtain ⟨z, hz, hzC, haz⟩ := hJ' (e.symm a)
      ((mem_leftAnnihilator_comap e J (e.symm a)).mpr (by simpa using ha))
    refine ⟨e z, (mem_leftAnnihilator_comap e J z).mp hz, ?_, by simpa using congrArg e haz⟩
    rw [Subring.mem_center_iff]
    intro s
    simpa using congrArg e (Subring.mem_center_iff.mp hzC (e.symm s))
  · rw [Ideal.isCentrallySUnital_iff]
    intro a ha
    have hI' := (Ideal.isCentrallySUnital_iff _).mp (h (I.comap e.symm.toRingHom))
    obtain ⟨z, hz, hzC, haz⟩ := hI' (e a)
      ((mem_leftAnnihilator_comap e.symm I (e a)).mpr (by simpa using ha))
    refine ⟨e.symm z, (mem_leftAnnihilator_comap e.symm I z).mp hz, ?_,
      by simpa using congrArg e.symm haz⟩
    rw [Subring.mem_center_iff]
    intro r
    simpa using congrArg e.symm (Subring.mem_center_iff.mp hzC (e r))

/-- A ring equivalence `e : R ≃+* S` preserves and reflects `Ring.IsQuasiBaerRing`. -/
theorem RingEquiv.isQuasiBaerRing_iff {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    Ring.IsQuasiBaerRing R ↔ Ring.IsQuasiBaerRing S := by
  rw [Ring.isQuasiBaerRing_iff, Ring.isQuasiBaerRing_iff]
  refine ⟨fun h J ↦ ?_, fun h I ↦ ?_⟩
  · obtain ⟨u, hu, hJ⟩ := h (J.comap e.toRingHom)
    refine ⟨e u, hu.map e, ?_⟩
    ext b
    rw [← e.apply_symm_apply b, ← mem_leftAnnihilator_comap e J (e.symm b), hJ,
      Ideal.mem_span_singleton', Ideal.mem_span_singleton']
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨e r, by simpa using congrArg e hr⟩,
      fun ⟨s, hs⟩ ↦ ⟨e.symm s, by simpa using congrArg e.symm hs⟩⟩
  · obtain ⟨u, hu, hI⟩ := h (I.comap e.symm.toRingHom)
    refine ⟨e.symm u, hu.map e.symm, ?_⟩
    ext a
    rw [← e.symm_apply_apply a, ← mem_leftAnnihilator_comap e.symm I (e a), hI,
      Ideal.mem_span_singleton', Ideal.mem_span_singleton']
    exact ⟨fun ⟨s, hs⟩ ↦ ⟨e.symm s, by simpa using congrArg e.symm hs⟩,
      fun ⟨r, hr⟩ ↦ ⟨e r, by simpa using congrArg e hr⟩⟩

end RingEquiv

namespace Ring

/-- The ring `ZMod 4` is not left AIP (and hence not centrally left AIP): for the principal
two-sided ideal `(2)`, `2 ∈ leftAnnihilator (2)` satisfies `2 * z ≠ 2` for every
`z ∈ leftAnnihilator (2)`. -/
theorem not_isLeftAIP_zmod_four : ¬ IsLeftAIP (ZMod 4) := by
  intro h
  obtain ⟨z, hzL, hz2⟩ := h.isRightSUnital_leftAnnihilator (TwoSidedIdeal.span {(2 : ZMod 4)}) 2 (by
    rw [Ring.mem_leftAnnihilator]
    intro s hs
    have hmem : s ∈ TwoSidedIdeal.span ({(2 : ZMod 4)} : Set (ZMod 4)) := hs
    clear hs
    induction hmem using TwoSidedIdeal.span_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst hx
      decide
    | zero => decide
    | add a b _ _ iha ihb => rw [mul_add, iha, ihb, add_zero]
    | neg a _ iha => rw [mul_neg, iha, neg_zero]
    | left_absorb r a _ iha =>
      have : (2 : ZMod 4) * r = r * 2 := by ring
      rw [← mul_assoc, this, mul_assoc, iha, mul_zero]
    | right_absorb a r _ iha => rw [← mul_assoc, iha, zero_mul])
  have hz_mul2 : z * 2 = 0 :=
    Ring.mem_leftAnnihilator.mp hzL 2 (TwoSidedIdeal.subset_span (Set.mem_singleton 2))
  have h2z : (2 : ZMod 4) * z = 0 := by
    calc
      (2 : ZMod 4) * z = z * 2 := by ring
      _ = 0 := hz_mul2
  rw [h2z] at hz2
  revert hz2
  decide

/-- The ring `ZMod 4` is not centrally left AIP. -/
theorem not_isCentrallyLeftAIP_zmod_four : ¬ IsCentrallyLeftAIP (ZMod 4) :=
  fun h ↦ not_isLeftAIP_zmod_four h.toIsLeftAIP

end Ring
