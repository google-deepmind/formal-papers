module

public import PaperLib.RingTheory.Idempotents.CleanExchange

import Mathlib.Algebra.Group.Pi.Units
import TauCeti.RingTheory.Idempotents.Corner.Jacobson
import TauCeti.RingTheory.Idempotents.Jacobson
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Uniquely Clean Rings and Trivial Square-Zero Extensions

This module develops the theory of uniquely clean elements (`Ring.IsUniquelyCleanElem`) and
uniquely clean rings (`Ring.IsUniquelyCleanRing`) following Nicholson and Zhou (2004). An element
`x` of an associative unital ring `R` is *uniquely clean* if there is a unique idempotent `e : R`
such that `x - e` is a unit (equivalently, a unique pair `(e, u)` with `e² = e` and `u ∈ Rˣ`
satisfying `e + u = x`), and `R` is *uniquely clean* if every element of `R` is uniquely clean.

1. **Definitions, symmetry, and permanence**: `Ring.IsUniquelyCleanElem`,
   `Ring.IsUniquelyCleanRing`, involution `x ↦ 1 - x`, invariance under ring isomorphisms, and
   characterizations on binary and arbitrary direct products.
2. **Idempotent centrality, corners, and units modulo the Jacobson radical**: every idempotent `e`
   for which `e + 1` is uniquely clean is central (via left and right Peirce shears), so every
   uniquely clean ring is abelian (`Ring.IsIdempotentCentral`) and strongly clean
   (`Ring.IsStronglyCleanRing`), passes to corners (`he.Corner`), every unit `u` satisfies
   `u - 1 ∈ Ring.jacobson R`, and `(2 : R) ∈ Ring.jacobson R`.
3. **Boolean and Jacobson-radical characterizations**: every `BooleanRing` is uniquely clean with
   vanishing Jacobson radical, `Ring.IsUniquelyCleanRing R ∧ Ring.jacobson R = ⊥` holds if and only
   if every element of `R` is idempotent, and `R` is uniquely clean if and only if `R` is abelian
   and every element differs from a (necessarily unique) idempotent by an element of
   `Ring.jacobson R`.
4. **Trivial square-zero extensions**: `TrivSqZeroExt R V` is uniquely clean if and only if `R` is
   uniquely clean and every idempotent `e : R` acts centrally on `V` (`MulOpposite.op e • v =
   e • v`), specializing to `TrivSqZeroExt R R`, rings whose only idempotents are `0` and `1`,
   descent to `R` along `TrivSqZeroExt.fstHom`, and a sharp counterexample over `ZMod 2 × ZMod 2`.
5. **Nontrivial witnesses**: positive witnesses `ZMod 2`, `ZMod 4`, and `DualNumber (ZMod 2)`, and
   negative witnesses `ZMod 3`, `Matrix (Fin 2) (Fin 2) (ZMod 2)`, and `ℤ`.

## Main declarations

* `Ring.IsUniquelyCleanElem`, `Ring.isUniquelyCleanElem_def`, `Ring.isUniquelyCleanElem_iff`,
  `Ring.isUniquelyCleanElem_iff_existsUnique_pair`, `Ring.IsUniquelyCleanElem.isCleanElem`,
  `Ring.IsUniquelyCleanElem.one_sub`.
* `Ring.IsUniquelyCleanRing`, `Ring.isUniquelyCleanRing_iff`,
  `Ring.IsUniquelyCleanRing.ofSubsingleton`, `Ring.IsUniquelyCleanRing.isIdempotentCentral`,
  `Ring.IsUniquelyCleanRing.toIsStronglyCleanRing`,
  `IsIdempotentElem.isUniquelyCleanRing_corner_of_mem_center`,
  `IsIdempotentElem.isUniquelyCleanRing_corner`, `RingEquiv.isUniquelyCleanRing_iff`,
  `Prod.isUniquelyCleanRing_iff`, `Pi.isUniquelyCleanRing_iff`.
* `Ring.IsUniquelyCleanRing.sub_one_mem_jacobson_of_isUnit`,
  `Ring.two_mem_jacobson_of_isUniquelyCleanRing`.
* `BooleanRing.ofIsIdempotentElem`, `BooleanRing.jacobson_eq_bot`,
  `BooleanRing.toIsUniquelyCleanRing`,
  `Ring.isUniquelyCleanRing_and_jacobson_eq_bot_iff_forall_isIdempotentElem`.
* `Ring.isUniquelyCleanRing_iff_isIdempotentCentral_and_existsUnique_sub_mem_jacobson`,
  `Ring.isUniquelyCleanRing_iff_isIdempotentCentral_and_exists_sub_mem_jacobson`.
* `TrivSqZeroExt.isUniquelyCleanRing_iff`, `TrivSqZeroExt.isUniquelyCleanRing_self`,
  `TrivSqZeroExt.isUniquelyCleanRing_of_idempotent_eq_zero_or_one`,
  `TrivSqZeroExt.isUniquelyCleanRing_base_of_trivSqZeroExt`,
  `TrivSqZeroExt.SkewZModTwo`, `TrivSqZeroExt.not_isUniquelyCleanRing_skewZModTwo`.
* `ZMod.isUniquelyCleanRing_two`, `ZMod.isUniquelyCleanRing_four`,
  `DualNumber.isUniquelyCleanRing_zmod_two`, `ZMod.not_isUniquelyCleanRing_three`,
  `Matrix.not_isUniquelyCleanRing_fin_two_zmod_two`, `Int.not_isUniquelyCleanRing`.

## References

* Arash Javan, Ahmad Moussavi, Peter Danchev, *Generalizing Semi-$n$-Potent Rings*,
  arXiv:2501.14632 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Ring

/-! ### 1. Definitions, Symmetry, and Permanence -/

section Defs
variable {R : Type*} [Ring R]
/-- An element `x` of a ring `R` is *uniquely clean* if there exists a unique idempotent `e : R`
such that `x - e` is a unit. -/
@[expose] def IsUniquelyCleanElem (x : R) : Prop :=
  ∃! e : R, IsIdempotentElem e ∧ IsUnit (x - e)

/-- Definitional equality for `Ring.IsUniquelyCleanElem`. -/
theorem isUniquelyCleanElem_def (x : R) :
    IsUniquelyCleanElem x = (∃! e : R, IsIdempotentElem e ∧ IsUnit (x - e)) := rfl

/-- Unfolding equivalence for `Ring.IsUniquelyCleanElem`. -/
@[simp, grind =] theorem isUniquelyCleanElem_iff {x : R} :
    IsUniquelyCleanElem x ↔ ∃! e : R, IsIdempotentElem e ∧ IsUnit (x - e) := Iff.rfl

/-- An element `x : R` is uniquely clean if and only if there is a unique pair `(e, u)` consisting
of an idempotent `e` and a unit `u : Rˣ` satisfying `(e : R) + u = x`. -/
theorem isUniquelyCleanElem_iff_existsUnique_pair {x : R} :
    IsUniquelyCleanElem x ↔
      ∃! eu : {e : R // IsIdempotentElem e} × Rˣ, (eu.1 : R) + eu.2 = x := by
  rw [isUniquelyCleanElem_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨e, ⟨he, hu⟩, huniq⟩
    refine ⟨(⟨e, he⟩, hu.unit), ?_, ?_⟩
    · simp only [IsUnit.unit_spec, add_sub_cancel]
    · rintro ⟨⟨e', he'⟩, u'⟩ hsum
      have hu' : IsUnit (x - e') := by
        have hsub : x - e' = (u' : R) := (eq_sub_iff_add_eq'.mpr hsum).symm
        exact hsub ▸ u'.isUnit
      have he_eq : e' = e := huniq e' ⟨he', hu'⟩
      subst he_eq
      refine Prod.ext rfl (Units.ext ?_)
      simp only [IsUnit.unit_spec]
      exact eq_sub_iff_add_eq'.mpr hsum
  · rintro ⟨⟨⟨e, he⟩, u⟩, hsum, huniq⟩
    refine ⟨e, ⟨he, ?_⟩, ?_⟩
    · have hsub : x - e = (u : R) := (eq_sub_iff_add_eq'.mpr hsum).symm
      exact hsub ▸ u.isUnit
    · rintro e' ⟨he', hu'⟩
      have heq := huniq (⟨e', he'⟩, hu'.unit) (by simp only [IsUnit.unit_spec, add_sub_cancel])
      exact congrArg (fun p : {e : R // IsIdempotentElem e} × Rˣ ↦ (p.1 : R)) heq

/-- Every uniquely clean element is clean. -/
theorem IsUniquelyCleanElem.isCleanElem {x : R} (hx : IsUniquelyCleanElem x) : IsCleanElem x := by
  obtain ⟨e, ⟨he, hu⟩, _⟩ := isUniquelyCleanElem_iff.mp hx
  exact isCleanElem_iff.mpr ⟨e, x - e, he, hu, (add_sub_cancel e x).symm⟩

/-- `Ring.IsUniquelyCleanElem` is preserved under `x ↦ 1 - x`. -/
theorem IsUniquelyCleanElem.one_sub {x : R} (hx : IsUniquelyCleanElem x) :
    IsUniquelyCleanElem (1 - x) := by
  obtain ⟨e, ⟨he, hu⟩, huniq⟩ := isUniquelyCleanElem_iff.mp hx
  refine isUniquelyCleanElem_iff.mpr ⟨1 - e, ⟨he.one_sub, ?_⟩, ?_⟩
  · have hsub : 1 - x - (1 - e) = -(x - e) := by abel
    exact hsub ▸ hu.neg
  · rintro f ⟨hf, huf⟩
    have hsub : x - (1 - f) = -(1 - x - f) := by abel
    have h1f : 1 - f = e := huniq (1 - f) ⟨hf.one_sub, hsub ▸ huf.neg⟩
    exact (sub_sub_cancel 1 f).symm.trans (congrArg (1 - ·) h1f)

/-- Equivalence of `Ring.IsUniquelyCleanElem` at `1 - x` and `x`. -/
theorem isUniquelyCleanElem_one_sub_iff {x : R} :
    IsUniquelyCleanElem (1 - x) ↔ IsUniquelyCleanElem x :=
  ⟨fun h ↦ sub_sub_cancel 1 x ▸ h.one_sub, IsUniquelyCleanElem.one_sub⟩

/-- Zero is uniquely clean in every ring `R` (with unique idempotent `1`). -/
theorem isUniquelyCleanElem_zero : IsUniquelyCleanElem (0 : R) := by
  refine isUniquelyCleanElem_iff.mpr ⟨1, ⟨IsIdempotentElem.one, ?_⟩, ?_⟩
  · simpa only [zero_sub] using isUnit_one.neg
  · rintro e ⟨he, hue⟩
    have hu : IsUnit e := by
      have hneg : (-e : R) = 0 - e := (zero_sub e).symm
      have hnegu : IsUnit (-e) := hneg ▸ hue
      exact (neg_neg e) ▸ hnegu.neg
    exact (IsIdempotentElem.iff_eq_one_of_isUnit hu).mp he

/-- One is uniquely clean in every ring `R` (with unique idempotent `0`). -/
theorem isUniquelyCleanElem_one : IsUniquelyCleanElem (1 : R) := by
  simpa only [sub_zero] using (isUniquelyCleanElem_zero (R := R)).one_sub

variable (R) in
/-- A ring `R` is *uniquely clean* (Nicholson–Zhou) if every element of `R` is uniquely clean. -/
class IsUniquelyCleanRing : Prop where
  /-- Every element of `R` is uniquely the sum of an idempotent and a unit. -/
  isUniquelyCleanElem : ∀ x : R, IsUniquelyCleanElem x

/-- Characterization of `Ring.IsUniquelyCleanRing`. -/
@[grind =]
theorem isUniquelyCleanRing_iff : IsUniquelyCleanRing R ↔ ∀ x : R, IsUniquelyCleanElem x :=
  ⟨fun h ↦ h.isUniquelyCleanElem, fun h ↦ ⟨h⟩⟩

/-- Every subsingleton ring is uniquely clean. -/
instance (priority := 100) IsUniquelyCleanRing.ofSubsingleton [Subsingleton R] :
    IsUniquelyCleanRing R where
  isUniquelyCleanElem x :=
    ⟨0, ⟨IsIdempotentElem.zero, Subsingleton.elim (x - 0) 1 ▸ isUnit_one⟩,
      fun e _ ↦ Subsingleton.elim e 0⟩
end Defs
end Ring

namespace IsIdempotentElem
/-- **Nicholson–Zhou centrality lemma**: if `e : R` is idempotent and `e + 1` is uniquely clean,
then `e` lies in `Subsemiring.center R`. -/
theorem mem_center_of_isUniquelyCleanElem_add_one {R : Type*} [Ring R] {e : R}
    (he : IsIdempotentElem e) (h : Ring.IsUniquelyCleanElem (e + 1)) :
    e ∈ Subsemiring.center R := by
  obtain ⟨e₀, _, huniq⟩ := Ring.isUniquelyCleanElem_iff.mp h
  have he_uniq : e₀ = e := (huniq e ⟨he, by simpa only [add_sub_cancel_left] using isUnit_one⟩).symm
  subst he_uniq
  refine Subsemiring.mem_center_iff.mpr fun r ↦ ?_
  have hleft_idem : IsIdempotentElem (leftShear e₀ r) := he.isIdempotentElem_leftShear r
  have hleft_unit : IsUnit (e₀ + 1 - leftShear e₀ r) := by
    have hsum : e₀ + 1 - leftShear e₀ r = ↑(he.leftShearUnit (-r)) := by
      rw [leftShear_def, val_leftShearUnit]
      noncomm_ring
    exact hsum ▸ (he.leftShearUnit (-r)).isUnit
  have hleft_eq : leftShear e₀ r = e₀ := huniq _ ⟨hleft_idem, hleft_unit⟩
  have hright_idem : IsIdempotentElem (rightShear e₀ r) := he.isIdempotentElem_rightShear r
  have hright_unit : IsUnit (e₀ + 1 - rightShear e₀ r) := by
    have hsum : e₀ + 1 - rightShear e₀ r = ↑(he.rightShearUnit (-r)) := by
      rw [rightShear_def, val_rightShearUnit]
      noncomm_ring
    exact hsum ▸ (he.rightShearUnit (-r)).isUnit
  have hright_eq : rightShear e₀ r = e₀ := huniq _ ⟨hright_idem, hright_unit⟩
  rw [leftShear_def] at hleft_eq
  rw [rightShear_def] at hright_eq
  have h1 : e₀ * r * (1 - e₀) = 0 := add_left_cancel (hleft_eq.trans (add_zero e₀).symm)
  have h2 : (1 - e₀) * r * e₀ = 0 := add_left_cancel (hright_eq.trans (add_zero e₀).symm)
  have hdiff : r * e₀ - e₀ * r = (1 - e₀) * r * e₀ - e₀ * r * (1 - e₀) := by noncomm_ring
  exact sub_eq_zero.mp (by rw [hdiff, h1, h2, sub_zero])
end IsIdempotentElem

namespace Ring
section Centrality
variable {R : Type*} [Ring R]
/-- Every idempotent in a uniquely clean ring is central (`Ring.IsIdempotentCentral`). -/
instance (priority := 100) IsUniquelyCleanRing.isIdempotentCentral [IsUniquelyCleanRing R] :
    IsIdempotentCentral R where
  mem_center_of_isIdempotentElem _ he :=
    he.mem_center_of_isUniquelyCleanElem_add_one (IsUniquelyCleanRing.isUniquelyCleanElem _)

/-- In an abelian (`Ring.IsIdempotentCentral`) ring, every uniquely clean element is strongly
clean. -/
theorem IsUniquelyCleanElem.isStronglyCleanElem [IsIdempotentCentral R] {x : R}
    (hx : IsUniquelyCleanElem x) : IsStronglyCleanElem x :=
  (isExchangeElem_tfae x).out 2 1 |>.mp hx.isCleanElem

/-- Every uniquely clean ring is strongly clean. -/
instance (priority := 100) IsUniquelyCleanRing.toIsStronglyCleanRing [IsUniquelyCleanRing R] :
    IsStronglyCleanRing R where
  isStronglyCleanElem x := (IsUniquelyCleanRing.isUniquelyCleanElem x).isStronglyCleanElem

end Centrality
end Ring

namespace IsIdempotentElem
variable {R : Type*} [Ring R]

/-- For any central idempotent `e` in a uniquely clean ring `R`, the corner ring `he.Corner`
(`e R e`) is uniquely clean. -/
theorem isUniquelyCleanRing_corner_of_mem_center [Ring.IsUniquelyCleanRing R]
    {e : R} (he : IsIdempotentElem e) (hc : e ∈ Subring.center R) :
    Ring.IsUniquelyCleanRing he.Corner := by
  have hclean : Ring.IsCleanRing he.Corner :=
    Ring.IsCleanRing.of_surjective (he.compressAlgHom ℕ hc).toRingHom
      (he.compressAlgHom_surjective ℕ hc)
  refine Ring.isUniquelyCleanRing_iff.mpr fun y ↦ ?_
  obtain ⟨f, u, hf, hu, hsum⟩ := Ring.isCleanElem_iff.mp (hclean.isCleanElem y)
  have hyf : y - f = u := (eq_sub_of_add_eq' hsum.symm).symm
  refine Ring.isUniquelyCleanElem_iff.mpr
    ⟨f, ⟨hf, hyf.symm ▸ hu⟩, fun g ⟨hg, hug⟩ ↦ Subtype.ext ?_⟩
  have hufR : IsUnit ((1 - e + y.val) - f.val) :=
    (show 1 - e + (y - f).val = (1 - e + y.val) - f.val by rw [Corner.val_sub]; abel) ▸
      he.isUnit_corner_iff.mp (hyf.symm ▸ hu)
  have hugR : IsUnit ((1 - e + y.val) - g.val) :=
    (show 1 - e + (y - g).val = (1 - e + y.val) - g.val by rw [Corner.val_sub]; abel) ▸
      he.isUnit_corner_iff.mp hug
  exact (Ring.isUniquelyCleanElem_iff.mp
    (Ring.IsUniquelyCleanRing.isUniquelyCleanElem (1 - e + y.val))).unique
    ⟨congrArg Subtype.val hg.eq, hugR⟩ ⟨congrArg Subtype.val hf.eq, hufR⟩

/-- Every idempotent corner `he.Corner` of a uniquely clean ring `R` is uniquely clean. -/
theorem isUniquelyCleanRing_corner [Ring.IsUniquelyCleanRing R] {e : R}
    (he : IsIdempotentElem e) : Ring.IsUniquelyCleanRing he.Corner :=
  isUniquelyCleanRing_corner_of_mem_center he (Ring.IsIdempotentCentral.mem_subring_center he)
end IsIdempotentElem

namespace RingEquiv
variable {R S : Type*} [Ring R] [Ring S]
/-- Ring isomorphisms preserve and reflect `Ring.IsUniquelyCleanElem`. -/
theorem isUniquelyCleanElem_iff (σ : R ≃+* S) {x : R} :
    Ring.IsUniquelyCleanElem (σ x) ↔ Ring.IsUniquelyCleanElem x := by
  simp only [Ring.isUniquelyCleanElem_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨e, ⟨he, hu⟩, huniq⟩
    refine ⟨σ.symm e, ⟨he.map σ.symm, ?_⟩, ?_⟩
    · have hsub : x - σ.symm e = σ.symm (σ x - e) := by rw [map_sub, σ.symm_apply_apply]
      exact hsub ▸ hu.map σ.symm
    · rintro f ⟨hf, huf⟩
      have hsub : σ x - σ f = σ (x - f) := (map_sub σ x f).symm
      have hfe : σ f = e := huniq (σ f) ⟨hf.map σ, hsub ▸ huf.map σ⟩
      exact (σ.symm_apply_apply f).symm.trans (congrArg σ.symm hfe)
  · rintro ⟨e, ⟨he, hu⟩, huniq⟩
    refine ⟨σ e, ⟨he.map σ, (map_sub σ x e) ▸ hu.map σ⟩, ?_⟩
    rintro f ⟨hf, huf⟩
    have hsub : x - σ.symm f = σ.symm (σ x - f) := by rw [map_sub, σ.symm_apply_apply]
    have hfe : σ.symm f = e := huniq (σ.symm f) ⟨hf.map σ.symm, hsub ▸ huf.map σ.symm⟩
    exact (σ.apply_symm_apply f).symm.trans (congrArg σ hfe)

/-- Isomorphism invariance of `Ring.IsUniquelyCleanRing`. -/
theorem isUniquelyCleanRing_iff (σ : R ≃+* S) :
    Ring.IsUniquelyCleanRing R ↔ Ring.IsUniquelyCleanRing S := by
  simp only [Ring.isUniquelyCleanRing_iff]
  exact ⟨fun h y ↦ σ.apply_symm_apply y ▸ σ.isUniquelyCleanElem_iff.mpr (h (σ.symm y)),
    fun h x ↦ σ.isUniquelyCleanElem_iff.mp (h (σ x))⟩
end RingEquiv

namespace Prod
variable {R S : Type*} [Ring R] [Ring S]
/-- An element `(x₁, x₂) : R × S` is uniquely clean if and only if both coordinates `x₁` and `x₂`
are uniquely clean. -/
theorem isUniquelyCleanElem_iff {x : R × S} :
    Ring.IsUniquelyCleanElem x ↔ Ring.IsUniquelyCleanElem x.1 ∧ Ring.IsUniquelyCleanElem x.2 := by
  simp only [Ring.isUniquelyCleanElem_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨e, ⟨he, hu⟩, huniq⟩
    have he1 : IsIdempotentElem e.1 := congrArg Prod.fst he.eq
    have he2 : IsIdempotentElem e.2 := congrArg Prod.snd he.eq
    obtain ⟨hu1, hu2⟩ := Prod.isUnit_iff.mp hu
    refine ⟨⟨e.1, ⟨he1, hu1⟩, fun f₁ ⟨hf₁, huf₁⟩ ↦ ?_⟩,
        ⟨e.2, ⟨he2, hu2⟩, fun f₂ ⟨hf₂, huf₂⟩ ↦ ?_⟩⟩
    · have hfe := huniq (f₁, e.2) ⟨Prod.ext hf₁.eq he2.eq, Prod.isUnit_iff.mpr ⟨huf₁, hu2⟩⟩
      exact congrArg Prod.fst hfe
    · have hfe := huniq (e.1, f₂) ⟨Prod.ext he1.eq hf₂.eq, Prod.isUnit_iff.mpr ⟨hu1, huf₂⟩⟩
      exact congrArg Prod.snd hfe
  · rintro ⟨⟨e₁, ⟨he₁, hu₁⟩, huniq₁⟩, ⟨e₂, ⟨he₂, hu₂⟩, huniq₂⟩⟩
    refine ⟨(e₁, e₂), ⟨Prod.ext he₁.eq he₂.eq, Prod.isUnit_iff.mpr ⟨hu₁, hu₂⟩⟩, ?_⟩
    rintro ⟨f₁, f₂⟩ ⟨hf, huf⟩
    obtain ⟨huf₁, huf₂⟩ := Prod.isUnit_iff.mp huf
    exact Prod.ext (huniq₁ f₁ ⟨congrArg Prod.fst hf.eq, huf₁⟩)
      (huniq₂ f₂ ⟨congrArg Prod.snd hf.eq, huf₂⟩)
end Prod

namespace Ring
/-- Binary products of uniquely clean rings are uniquely clean. -/
instance (priority := 100) instIsUniquelyCleanRingProd {R S : Type*} [Ring R] [Ring S]
    [IsUniquelyCleanRing R] [IsUniquelyCleanRing S] : IsUniquelyCleanRing (R × S) where
  isUniquelyCleanElem x := Prod.isUniquelyCleanElem_iff.mpr
    ⟨IsUniquelyCleanRing.isUniquelyCleanElem x.1, IsUniquelyCleanRing.isUniquelyCleanElem x.2⟩
end Ring

namespace Prod
variable {R S : Type*} [Ring R] [Ring S]
/-- A binary product `R × S` of rings is uniquely clean if and only if both factors are uniquely
clean. -/
@[simp, grind =] theorem isUniquelyCleanRing_iff :
    Ring.IsUniquelyCleanRing (R × S) ↔ Ring.IsUniquelyCleanRing R ∧ Ring.IsUniquelyCleanRing S := by
  refine ⟨fun h ↦ ⟨Ring.isUniquelyCleanRing_iff.mpr fun r ↦ ?_,
      Ring.isUniquelyCleanRing_iff.mpr fun s ↦ ?_⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
  · exact (Prod.isUniquelyCleanElem_iff.mp (h.isUniquelyCleanElem (r, (0 : S)))).1
  · exact (Prod.isUniquelyCleanElem_iff.mp (h.isUniquelyCleanElem ((0 : R), s))).2
end Prod

namespace Pi
/-- An element `x : ∀ i, A i` of a direct product of rings is uniquely clean if and only if each
coordinate `x i` is uniquely clean. -/
theorem isUniquelyCleanElem_iff {ι : Type*} {A : ι → Type*} [∀ i, Ring (A i)]
    {x : ∀ i, A i} : Ring.IsUniquelyCleanElem x ↔ ∀ i, Ring.IsUniquelyCleanElem (x i) := by
  classical
  simp only [Ring.isUniquelyCleanElem_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨e, ⟨he, hu⟩, huniq⟩ i
    have hei : ∀ j, IsIdempotentElem (e j) := Pi.isIdempotentElem_iff.mp he
    have hui : ∀ j, IsUnit (x j - e j) := Pi.isUnit_iff.mp hu
    refine ⟨e i, ⟨hei i, hui i⟩, fun y ⟨hy, huy⟩ ↦ ?_⟩
    have hfun : Function.update e i y = e := by
      refine huniq (Function.update e i y) ⟨Pi.isIdempotentElem_iff.mpr fun j ↦ ?_,
        Pi.isUnit_iff.mpr fun j ↦ ?_⟩
      · by_cases hj : j = i
        · subst hj; simpa only [Function.update_self] using hy
        · simpa only [Function.update_of_ne hj] using hei j
      · by_cases hj : j = i
        · subst hj; simpa only [Pi.sub_apply, Function.update_self] using huy
        · simpa only [Pi.sub_apply, Function.update_of_ne hj] using hui j
    simpa only [Function.update_self] using congrFun hfun i
  · intro h
    choose e he huniq using h
    refine ⟨e, ⟨Pi.isIdempotentElem_iff.mpr fun i ↦ (he i).1,
      Pi.isUnit_iff.mpr fun i ↦ (he i).2⟩, fun f ⟨hf, huf⟩ ↦ funext fun i ↦ ?_⟩
    exact huniq i (f i) ⟨Pi.isIdempotentElem_iff.mp hf i, Pi.isUnit_iff.mp huf i⟩
end Pi

namespace Ring
/-- Arbitrary direct products of uniquely clean rings are uniquely clean. -/
instance (priority := 100) instIsUniquelyCleanRingPi {ι : Type*} {A : ι → Type*} [∀ i, Ring (A i)]
    [∀ i, IsUniquelyCleanRing (A i)] : IsUniquelyCleanRing (∀ i, A i) where
  isUniquelyCleanElem x :=
    Pi.isUniquelyCleanElem_iff.mpr fun i ↦ IsUniquelyCleanRing.isUniquelyCleanElem (x i)
end Ring

namespace Pi
/-- An indexed product `∀ i, A i` of rings is uniquely clean if and only if every factor `A i` is
uniquely clean. -/
@[simp] theorem isUniquelyCleanRing_iff {ι : Type*} {A : ι → Type*} [∀ i, Ring (A i)] :
    Ring.IsUniquelyCleanRing (∀ i, A i) ↔ ∀ i, Ring.IsUniquelyCleanRing (A i) := by
  classical
  refine ⟨fun h i ↦ Ring.isUniquelyCleanRing_iff.mpr fun x ↦ ?_, fun _ ↦ inferInstance⟩
  have hx := Pi.isUniquelyCleanElem_iff.mp (h.isUniquelyCleanElem (Pi.single i x)) i
  simpa only [Pi.single_eq_same] using hx
end Pi

/-! ### 2. Units Modulo the Jacobson Radical -/

namespace Ring
section JacobsonUnits
variable {R : Type*} [Ring R]
/-- **Nicholson–Zhou unit-radical lemma**: in a uniquely clean ring `R`, every unit `u` satisfies
`u - 1 ∈ Ring.jacobson R`. -/
theorem IsUniquelyCleanRing.sub_one_mem_jacobson_of_isUnit [IsUniquelyCleanRing R] {u : R}
    (hu : IsUnit u) : u - 1 ∈ Ring.jacobson R := by
  refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun r ↦ ?_
  suffices h : ∀ s : R, IsUnit (1 - s * (u - 1)) by
    have heq : 1 + r * (u - 1) = 1 - (-r) * (u - 1) := by noncomm_ring
    exact heq ▸ h (-r)
  intro s
  obtain ⟨e, ⟨he, hv⟩, _⟩ :=
    isUniquelyCleanElem_iff.mp (IsUniquelyCleanRing.isUniquelyCleanElem (1 - s * (u - 1)))
  let v : Rˣ := hv.unit
  have hv_eq : 1 - s * (u - 1) - e = (v : R) := rfl
  have he_comm : ∀ y : R, y * e = e * y :=
    fun y ↦ (IsIdempotentCentral.commute_of_isIdempotentElem he y).symm.eq
  have he_sr : e * s * (1 - u) = e * (v : R) := by
    have hmul : e * (1 - s * (u - 1) - e) = e * (v : R) := congrArg (e * ·) hv_eq
    have hexp : e * (1 - s * (u - 1) - e) = e * s * (1 - u) := by
      calc e * (1 - s * (u - 1) - e) = (e - e * e) - e * s * (u - 1) := by noncomm_ring
        _ = - (e * s * (u - 1)) := by rw [he.eq, sub_self, zero_sub]
        _ = e * s * (1 - u) := by noncomm_ring
    exact hexp.symm.trans hmul
  let x₀ : R := (1 - e) + e * (1 - u)
  let l₀ : R := (1 - e) + e * ↑v⁻¹ * s
  have hl₀x₀ : l₀ * x₀ = 1 := by
    have ht1 : (1 - e) * (1 - e) = 1 - e := he.one_sub.eq
    have ht2 : (1 - e) * (e * (1 - u)) = 0 := by
      rw [← mul_assoc, he.one_sub_mul_self, zero_mul]
    have ht3 : (e * ↑v⁻¹ * s) * (1 - e) = 0 := by
      calc (e * ↑v⁻¹ * s) * (1 - e)
          = (↑v⁻¹ * s * e) * (1 - e) := by rw [mul_assoc e (↑v⁻¹) s, ← he_comm (↑v⁻¹ * s)]
        _ = ↑v⁻¹ * s * (e * (1 - e)) := mul_assoc _ _ _
        _ = 0 := by rw [he.mul_one_sub_self, mul_zero]
    have ht4 : (e * ↑v⁻¹ * s) * (e * (1 - u)) = e := by
      calc (e * ↑v⁻¹ * s) * (e * (1 - u))
          = ((↑v⁻¹ * e) * s) * (e * (1 - u)) := by rw [← he_comm ↑v⁻¹]
        _ = ↑v⁻¹ * (e * ((s * e) * (1 - u))) := by simp only [mul_assoc]
        _ = ↑v⁻¹ * (e * ((e * s) * (1 - u))) := by rw [he_comm s]
        _ = ↑v⁻¹ * (e * (e * (v : R))) := by rw [he_sr]
        _ = ↑v⁻¹ * ((v : R) * e) := by
            rw [← mul_assoc e e (v : R), he.eq, ← he_comm (v : R)]
        _ = (↑v⁻¹ * (v : R)) * e := (mul_assoc _ _ _).symm
        _ = e := by rw [v.inv_mul, one_mul]
    calc ((1 - e) + e * ↑v⁻¹ * s) * ((1 - e) + e * (1 - u))
        = (1 - e) * (1 - e) + (1 - e) * (e * (1 - u)) +
            ((e * ↑v⁻¹ * s) * (1 - e) + (e * ↑v⁻¹ * s) * (e * (1 - u))) := by noncomm_ring
      _ = (1 - e) + 0 + (0 + e) := by rw [ht1, ht2, ht3, ht4]
      _ = 1 := by abel
  have _ : IsDedekindFiniteMonoid R := IsIdempotentCentral.isDedekindFiniteMonoid R
  have hx₀_unit : IsUnit x₀ := isUnit_iff_exists.mpr ⟨l₀, mul_eq_one_symm hl₀x₀, hl₀x₀⟩
  let u₀ : Rˣ := hu.unit
  let r₀ : R := (1 - e) - e * ↑u₀⁻¹
  have hsub_x₀ : x₀ - e = (1 - e) - e * u := by
    change (1 - e) + e * (1 - u) - e = (1 - e) - e * u
    noncomm_ring
  have hmul_u : ((1 - e) - e * u) * r₀ = 1 := by
    have ht1 : (1 - e) * (1 - e) = 1 - e := he.one_sub.eq
    have ht2 : (1 - e) * (e * ↑u₀⁻¹) = 0 := by
      rw [← mul_assoc, he.one_sub_mul_self, zero_mul]
    have ht3 : (e * u) * (1 - e) = 0 := by
      calc (e * u) * (1 - e) = (u * e) * (1 - e) := by rw [he_comm u]
        _ = u * (e * (1 - e)) := mul_assoc _ _ _
        _ = 0 := by rw [he.mul_one_sub_self, mul_zero]
    have ht4 : (e * u) * (e * ↑u₀⁻¹) = e := by
      calc (e * u) * (e * ↑u₀⁻¹) = (u * e) * (e * ↑u₀⁻¹) := by rw [he_comm u]
        _ = u * ((e * e) * ↑u₀⁻¹) := by simp only [mul_assoc]
        _ = (u * e) * ↑u₀⁻¹ := by rw [he.eq, ← mul_assoc]
        _ = (e * u) * ↑u₀⁻¹ := by rw [he_comm u]
        _ = e * ((u : R) * ↑u₀⁻¹) := mul_assoc _ _ _
        _ = e := by rw [show u = (u₀ : R) from rfl, u₀.mul_inv, mul_one]
    calc ((1 - e) - e * u) * ((1 - e) - e * ↑u₀⁻¹)
        = (1 - e) * (1 - e) - (1 - e) * (e * ↑u₀⁻¹) -
            ((e * u) * (1 - e) - (e * u) * (e * ↑u₀⁻¹)) := by noncomm_ring
      _ = (1 - e) - 0 - (0 - e) := by rw [ht1, ht2, ht3, ht4]
      _ = 1 := by abel
  have hx₀e_unit : IsUnit (x₀ - e) := by
    rw [hsub_x₀]
    exact isUnit_iff_exists.mpr ⟨r₀, hmul_u, mul_eq_one_symm hmul_u⟩
  obtain ⟨e₁, _, huniq_x₀⟩ :=
    isUniquelyCleanElem_iff.mp (IsUniquelyCleanRing.isUniquelyCleanElem x₀)
  have he_zero : e = 0 := by
    have h0 : (0 : R) = e₁ :=
      huniq_x₀ 0 ⟨IsIdempotentElem.zero, by simpa only [sub_zero] using hx₀_unit⟩
    have he' : e = e₁ := huniq_x₀ e ⟨he, hx₀e_unit⟩
    exact he'.trans h0.symm
  rw [he_zero, sub_zero] at hv_eq
  exact hv_eq ▸ v.isUnit

/-- In any uniquely clean ring `R`, `(2 : R)` belongs to the Jacobson radical `Ring.jacobson R`. -/
theorem two_mem_jacobson_of_isUniquelyCleanRing [IsUniquelyCleanRing R] :
    (2 : R) ∈ Ring.jacobson R := by
  have hneg : (-1 : R) - 1 ∈ Ring.jacobson R :=
    IsUniquelyCleanRing.sub_one_mem_jacobson_of_isUnit isUnit_one.neg
  have heq : (2 : R) = -((-1 : R) - 1) := by
    rw [sub_eq_add_neg, neg_add, neg_neg, ← one_add_one_eq_two]
  exact heq ▸ (Ring.jacobson R).neg_mem hneg
end JacobsonUnits
end Ring

/-! ### 3. Boolean Rings and Jacobson-Radical Characterizations -/

namespace BooleanRing
/-- Construct a `BooleanRing` instance on any ring `R` in which every element is idempotent. -/
@[expose, instance_reducible]
def ofIsIdempotentElem (R : Type*) [Ring R] (h : ∀ x : R, IsIdempotentElem x) : BooleanRing R :=
  { ‹Ring R› with isIdempotentElem := h }

/-- Every Boolean ring has trivial Jacobson radical `Ring.jacobson B = ⊥`. -/
theorem jacobson_eq_bot {B : Type*} [BooleanRing B] : Ring.jacobson B = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Ideal.mem_bot]
  exact (BooleanRing.isIdempotentElem x).eq_zero_of_mem_jacobson hx

/-- Every Boolean ring is uniquely clean. -/
instance (priority := 100) toIsUniquelyCleanRing {B : Type*} [BooleanRing B] :
    Ring.IsUniquelyCleanRing B where
  isUniquelyCleanElem x := by
    refine Ring.isUniquelyCleanElem_iff.mpr ⟨x - 1, ⟨BooleanRing.isIdempotentElem _, ?_⟩, ?_⟩
    · simpa only [sub_sub_cancel] using isUnit_one
    · rintro e ⟨_, hu⟩
      have h1 : x - e = 1 :=
        (IsIdempotentElem.iff_eq_one_of_isUnit hu).mp (BooleanRing.isIdempotentElem (x - e))
      exact eq_sub_iff_add_eq'.mpr (eq_add_of_sub_eq h1).symm
end BooleanRing

namespace Ring
section BooleanAndJacobson
variable {R : Type*} [Ring R]
/-- **Nicholson–Zhou Boolean characterization**: a ring `R` is uniquely clean with vanishing
Jacobson radical `Ring.jacobson R = ⊥` if and only if every element of `R` is idempotent (so `R` is
Boolean). -/
theorem isUniquelyCleanRing_and_jacobson_eq_bot_iff_forall_isIdempotentElem :
    IsUniquelyCleanRing R ∧ Ring.jacobson R = ⊥ ↔ ∀ x : R, IsIdempotentElem x := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨huc, hjac⟩ x
    have hu_eq : ∀ u : R, IsUnit u → u = 1 := fun u hu ↦ by
      have hmem : u - 1 ∈ Ring.jacobson R := IsUniquelyCleanRing.sub_one_mem_jacobson_of_isUnit hu
      rw [hjac, Ideal.mem_bot, sub_eq_zero] at hmem
      exact hmem
    have h2 : (2 : R) = 0 := by
      have hmem : (2 : R) ∈ Ring.jacobson R := two_mem_jacobson_of_isUniquelyCleanRing
      rwa [hjac, Ideal.mem_bot] at hmem
    obtain ⟨e, ⟨he, hu⟩, _⟩ := isUniquelyCleanElem_iff.mp (huc.isUniquelyCleanElem x)
    have hxe : x - e = 1 := hu_eq (x - e) hu
    have hx : x = e + 1 := (eq_add_of_sub_eq hxe).trans (add_comm 1 e)
    rw [IsIdempotentElem, hx]
    calc (e + 1) * (e + 1) = e * e + 2 * e + 1 := by noncomm_ring
      _ = e + 0 * e + 1 := by rw [he.eq, h2]
      _ = e + 1 := by rw [zero_mul, add_zero]
  · let _ : BooleanRing R := BooleanRing.ofIsIdempotentElem R h
    exact ⟨BooleanRing.toIsUniquelyCleanRing, BooleanRing.jacobson_eq_bot⟩

/-- In an abelian (`Ring.IsIdempotentCentral`) ring, idempotents congruent modulo `Ring.jacobson R`
are equal. -/
theorem _root_.IsIdempotentElem.eq_of_sub_mem_jacobson [IsIdempotentCentral R] {e f : R}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (h : e - f ∈ Ring.jacobson R) :
    e = f :=
  he.eq_of_commute_of_sub_mem_jacobson hf
    (IsIdempotentCentral.commute_of_isIdempotentElem he f) h

/-- In an abelian (`Ring.IsIdempotentCentral`) ring `R`, `R` is uniquely clean if and only if
every element differs from an idempotent by an element of `Ring.jacobson R`. -/
theorem isUniquelyCleanRing_iff_exists_sub_mem_jacobson [IsIdempotentCentral R] :
    IsUniquelyCleanRing R ↔ ∀ x : R, ∃ e : R, IsIdempotentElem e ∧ x - e ∈ Ring.jacobson R := by
  refine ⟨fun huc x ↦ ?_, fun hex ↦ ?_⟩
  · obtain ⟨e₀, ⟨he₀, hu₀⟩, _⟩ := isUniquelyCleanElem_iff.mp (huc.isUniquelyCleanElem x)
    have h1 : x - e₀ - 1 ∈ Ring.jacobson R :=
      IsUniquelyCleanRing.sub_one_mem_jacobson_of_isUnit hu₀
    have h2 : (2 : R) ∈ Ring.jacobson R := two_mem_jacobson_of_isUniquelyCleanRing
    have heq : x - (1 - e₀) = (x - e₀ - 1) + 2 * e₀ := by noncomm_ring
    refine ⟨1 - e₀, he₀.one_sub, ?_⟩
    rw [heq]
    exact (Ring.jacobson R).add_mem h1 ((Ring.jacobson R).mul_mem_right e₀ h2)
  · have hsq : ∀ y : R, y ^ 2 - y ∈ Ring.jacobson R := fun y ↦ by
      obtain ⟨e, he, hy⟩ := hex y
      have heq : y ^ 2 - y = e * (y - e) + (y - e) * e + (y - e) * (y - e) - (y - e) := by
        calc y ^ 2 - y = y * y - y := by rw [pow_two]
          _ = ((y - e) + e) * ((y - e) + e) - ((y - e) + e) := by rw [sub_add_cancel]
          _ = e * (y - e) + (y - e) * e + (y - e) * (y - e) - (y - e) + (e * e - e) := by
              noncomm_ring
          _ = e * (y - e) + (y - e) * e + (y - e) * (y - e) - (y - e) := by
              rw [he.eq, sub_self, add_zero]
      rw [heq]
      exact (Ring.jacobson R).sub_mem
        ((Ring.jacobson R).add_mem
          ((Ring.jacobson R).add_mem
            ((Ring.jacobson R).mul_mem_left e hy)
            ((Ring.jacobson R).mul_mem_right e hy))
          ((Ring.jacobson R).mul_mem_left (y - e) hy))
        hy
    have h2 : (2 : R) ∈ Ring.jacobson R := by
      have hneg1 : (-1 : R) ^ 2 - (-1 : R) = 2 := by norm_num
      exact hneg1 ▸ hsq (-1)
    refine isUniquelyCleanRing_iff.mpr fun x ↦ isUniquelyCleanElem_iff.mpr ?_
    obtain ⟨e, he, hxe⟩ := hex x
    have hunit : IsUnit (x - (1 - e)) := by
      have hmem : x - e + 2 * e ∈ Ring.jacobson R :=
        (Ring.jacobson R).add_mem hxe ((Ring.jacobson R).mul_mem_right e h2)
      have h1 : IsUnit (1 + (-1 : R) * (x - e + 2 * e)) :=
        TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hmem (-1)
      have heq : x - (1 - e) = -(1 + (-1 : R) * (x - e + 2 * e)) := by noncomm_ring
      exact heq ▸ h1.neg
    refine ⟨1 - e, ⟨he.one_sub, hunit⟩, ?_⟩
    rintro f ⟨hf, huf⟩
    let u : R := x - f
    have hu_mem : u - 1 ∈ Ring.jacobson R := by
      let uUnit : Rˣ := huf.unit
      have hmul : ↑uUnit⁻¹ * (u ^ 2 - u) = u - 1 := by
        calc ↑uUnit⁻¹ * (u ^ 2 - u) = (↑uUnit⁻¹ * (uUnit : R)) * u - ↑uUnit⁻¹ * (uUnit : R) := by
              rw [pow_two, mul_sub, ← mul_assoc]; rfl
          _ = u - 1 := by rw [uUnit.inv_mul, one_mul]
      exact hmul ▸ (Ring.jacobson R).mul_mem_left (↑uUnit⁻¹) (hsq u)
    have hxf1 : x - (1 - f) ∈ Ring.jacobson R := by
      have heq : x - (1 - f) = (u - 1) + 2 * f := by dsimp [u]; noncomm_ring
      rw [heq]
      exact (Ring.jacobson R).add_mem hu_mem ((Ring.jacobson R).mul_mem_right f h2)
    have he1f : e - (1 - f) ∈ Ring.jacobson R := by
      have heq : e - (1 - f) = (x - (1 - f)) - (x - e) := by abel
      exact heq ▸ (Ring.jacobson R).sub_mem hxf1 hxe
    exact (he.eq_of_sub_mem_jacobson hf.one_sub he1f).symm |> fun h ↦ by
      rw [← sub_sub_cancel 1 f, ← h]

/-- **Nicholson–Zhou Jacobson characterization** (existential form): `R` is uniquely clean if and
only if `R` is abelian and every element differs from an idempotent by an element of
`Ring.jacobson R`. -/
theorem isUniquelyCleanRing_iff_isIdempotentCentral_and_exists_sub_mem_jacobson :
    IsUniquelyCleanRing R ↔
      IsIdempotentCentral R ∧ ∀ x : R, ∃ e : R, IsIdempotentElem e ∧ x - e ∈ Ring.jacobson R :=
  ⟨fun _ ↦ ⟨inferInstance, isUniquelyCleanRing_iff_exists_sub_mem_jacobson.mp ‹_›⟩,
    fun ⟨_, h⟩ ↦ isUniquelyCleanRing_iff_exists_sub_mem_jacobson.mpr h⟩

/-- **Nicholson–Zhou Jacobson characterization** (unique form): `R` is uniquely clean if and only
if `R` is abelian and every element differs from a unique idempotent by an element of
`Ring.jacobson R`. -/
theorem isUniquelyCleanRing_iff_isIdempotentCentral_and_existsUnique_sub_mem_jacobson :
    IsUniquelyCleanRing R ↔
      IsIdempotentCentral R ∧ ∀ x : R, ∃! e : R, IsIdempotentElem e ∧ x - e ∈ Ring.jacobson R := by
  rw [isUniquelyCleanRing_iff_isIdempotentCentral_and_exists_sub_mem_jacobson]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ⟨?_, ?_⟩
  · rintro ⟨e, he, hxe⟩
    refine ⟨e, ⟨he, hxe⟩, fun f ⟨hf, hxf⟩ ↦ ?_⟩
    have hdiff : f - e ∈ Ring.jacobson R := by
      have heq : f - e = (x - e) - (x - f) := by abel
      exact heq ▸ (Ring.jacobson R).sub_mem hxe hxf
    exact hf.eq_of_sub_mem_jacobson he hdiff
  · rintro ⟨e, he, _⟩
    exact ⟨e, he⟩
end BooleanAndJacobson
end Ring

/-! ### 4. Trivial Square-Zero Extensions -/

namespace TrivSqZeroExt
section General
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] [Module Rᵐᵒᵖ V]
  [SMulCommClass R Rᵐᵒᵖ V]
omit [SMulCommClass R Rᵐᵒᵖ V] in
/-- If `R` is uniquely clean and every idempotent `e : R` acts centrally on `V`
(`MulOpposite.op e • v = e • v`), then every idempotent of `TrivSqZeroExt R V` has zero module
component (`e.snd = 0`). -/
theorem isIdempotentElem_snd_eq_zero_of_isUniquelyCleanRing [Ring.IsUniquelyCleanRing R]
    (hcomm : ∀ e : R, IsIdempotentElem e → ∀ v : V, MulOpposite.op e • v = e • v)
    {e : TrivSqZeroExt R V} (he : IsIdempotentElem e) : e.snd = 0 := by
  have he_fst : IsIdempotentElem e.fst := congrArg fst he.eq
  have hsnd : e.snd = e.fst • e.snd + MulOpposite.op e.fst • e.snd := by
    simpa only [snd_mul] using congrArg snd he.eq.symm
  rw [hcomm e.fst he_fst e.snd] at hsnd
  have hact : (1 - (2 : R) * e.fst) • e.snd = 0 := by
    have h2 : (2 : R) • (e.fst • e.snd) = e.fst • e.snd + e.fst • e.snd := two_smul R _
    calc (1 - (2 : R) * e.fst) • e.snd = (1 : R) • e.snd - ((2 : R) * e.fst) • e.snd :=
          sub_smul 1 (2 * e.fst) e.snd
      _ = e.snd - (2 : R) • (e.fst • e.snd) := by rw [one_smul, mul_smul]
      _ = e.snd - (e.fst • e.snd + e.fst • e.snd) := by rw [h2]
      _ = 0 := sub_eq_zero.mpr hsnd
  have h2jac : (2 : R) ∈ Ring.jacobson R := Ring.two_mem_jacobson_of_isUniquelyCleanRing
  have hu : IsUnit (1 - (2 : R) * e.fst) := by
    have h1 := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp h2jac) (-e.fst)
    have heq : 1 + (-e.fst) * (2 : R) = 1 - (2 : R) * e.fst := by
      rw [neg_mul, ← sub_eq_add_neg, mul_two, two_mul]
    exact heq ▸ h1
  let u : Rˣ := hu.unit
  calc e.snd = ((↑u⁻¹ : R) * (u : R)) • e.snd := by rw [u.inv_mul, one_smul]
    _ = (↑u⁻¹ : R) • ((1 - (2 : R) * e.fst) • e.snd) := by rw [mul_smul]; rfl
    _ = 0 := by rw [hact, smul_zero]

/-- Descent to the base ring: if `TrivSqZeroExt R V` is uniquely clean, then `R` is uniquely clean
(via `TrivSqZeroExt.fstHom ℕ R V`). -/
theorem isUniquelyCleanRing_base_of_trivSqZeroExt
    [Ring.IsUniquelyCleanRing (TrivSqZeroExt R V)] : Ring.IsUniquelyCleanRing R := by
  refine Ring.isUniquelyCleanRing_iff.mpr fun r ↦ Ring.isUniquelyCleanElem_iff.mpr ?_
  obtain ⟨e, ⟨he, hu⟩, huniq⟩ := Ring.isUniquelyCleanElem_iff.mp
    (Ring.IsUniquelyCleanRing.isUniquelyCleanElem (inl r : TrivSqZeroExt R V))
  let π : TrivSqZeroExt R V →+* R := (fstHom ℕ R V).toRingHom
  refine ⟨π e, ⟨he.map π, ?_⟩, fun f ⟨hf, huf⟩ ↦ ?_⟩
  · have hsub : r - π e = (inl r - e).fst := by rw [fst_sub, fst_inl]; rfl
    exact hsub ▸ (isUnit_iff_isUnit_fst.mp hu)
  · have hfinl : (inl f : TrivSqZeroExt R V) = e :=
      huniq (inl f) ⟨hf.map (inlHom R V), by rw [← inl_sub, isUnit_inl_iff]; exact huf⟩
    exact (fst_inl V f).symm.trans (congrArg π hfinl)

/-- **Nicholson–Zhou extension theorem**: `TrivSqZeroExt R V` is uniquely clean if and only if
`R` is uniquely clean and every idempotent `e : R` acts centrally on `V`. -/
theorem isUniquelyCleanRing_iff :
    Ring.IsUniquelyCleanRing (TrivSqZeroExt R V) ↔
      Ring.IsUniquelyCleanRing R ∧
        ∀ e : R, IsIdempotentElem e → ∀ v : V, MulOpposite.op e • v = e • v := by
  refine ⟨fun h ↦ ⟨isUniquelyCleanRing_base_of_trivSqZeroExt (R := R) (V := V), fun e he v ↦ ?_⟩,
    fun ⟨hR, hcomm⟩ ↦ ?_⟩
  · have hcent : (inl e : TrivSqZeroExt R V) ∈ Subsemiring.center (TrivSqZeroExt R V) :=
      Ring.IsIdempotentCentral.mem_center_of_isIdempotentElem (he.map (inlHom R V))
    have hmul := (Subsemiring.mem_center_iff.mp hcent) (inr v)
    rw [inl_mul_inr, inr_mul_inl] at hmul
    exact inr_injective hmul
  · refine Ring.isUniquelyCleanRing_iff.mpr fun x ↦ Ring.isUniquelyCleanElem_iff.mpr ?_
    obtain ⟨e₀, ⟨he₀, hu₀⟩, huniq⟩ :=
      Ring.isUniquelyCleanElem_iff.mp (hR.isUniquelyCleanElem x.fst)
    refine ⟨inl e₀, ⟨he₀.map (inlHom R V), ?_⟩, fun f ⟨hf, huf⟩ ↦ ?_⟩
    · rw [isUnit_iff_isUnit_fst, fst_sub, fst_inl]
      exact hu₀
    · have hfsnd : f.snd = 0 := isIdempotentElem_snd_eq_zero_of_isUniquelyCleanRing hcomm hf
      have hffst : f.fst = e₀ :=
        huniq f.fst ⟨hf.map (fstHom ℕ R V).toRingHom,
          by simpa only [fst_sub] using isUnit_iff_isUnit_fst.mp huf⟩
      exact TrivSqZeroExt.ext hffst hfsnd

/-- Sufficiency form of the Nicholson–Zhou trivial square-zero extension theorem. -/
theorem isUniquelyCleanRing_of_forall_op_smul_eq [Ring.IsUniquelyCleanRing R]
    (hcomm : ∀ e : R, IsIdempotentElem e → ∀ v : V, MulOpposite.op e • v = e • v) :
    Ring.IsUniquelyCleanRing (TrivSqZeroExt R V) :=
  isUniquelyCleanRing_iff.mpr ⟨‹_›, hcomm⟩

/-- When `[IsCentralScalar R V]`, `TrivSqZeroExt R V` is uniquely clean whenever `R` is. -/
theorem isUniquelyCleanRing_of_isCentralScalar [Ring.IsUniquelyCleanRing R] [IsCentralScalar R V] :
    Ring.IsUniquelyCleanRing (TrivSqZeroExt R V) :=
  isUniquelyCleanRing_of_forall_op_smul_eq fun e _ v ↦ op_smul_eq_smul e v

/-- For any uniquely clean ring `R`, `TrivSqZeroExt R R` (in particular `DualNumber R`) is uniquely
clean. -/
instance isUniquelyCleanRing_self [Ring.IsUniquelyCleanRing R] :
    Ring.IsUniquelyCleanRing (TrivSqZeroExt R R) :=
  isUniquelyCleanRing_of_forall_op_smul_eq fun _ he v ↦
    (Ring.IsIdempotentCentral.commute_of_isIdempotentElem he v).symm.eq

/-- If `R` is uniquely clean and has no idempotents other than `0` and `1`, then
`TrivSqZeroExt R V` is uniquely clean for every `(R, R)`-bimodule `V`. -/
theorem isUniquelyCleanRing_of_idempotent_eq_zero_or_one [Ring.IsUniquelyCleanRing R]
    (hidem : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) :
    Ring.IsUniquelyCleanRing (TrivSqZeroExt R V) :=
  isUniquelyCleanRing_of_forall_op_smul_eq fun e he v ↦ by
    rcases hidem e he with rfl | rfl
    · simp only [MulOpposite.op_zero, zero_smul]
    · simp only [MulOpposite.op_one, one_smul]
end General

/-! #### Sharpness Witness: Uniquely Clean Base with Non-Central Bimodule Action -/

/-- The additive group `ZMod 2` equipped with the asymmetric `(ZMod 2 × ZMod 2)`-bimodule action
`(a, b) • v = a * v` and `MulOpposite.op (a, b) • v = b * v`. -/
@[ext]
structure SkewZModTwo : Type where
  /-- Underlying element of `ZMod 2`. -/
  val : ZMod 2
  deriving DecidableEq
namespace SkewZModTwo
instance : Zero SkewZModTwo := ⟨⟨0⟩⟩

instance : Add SkewZModTwo := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

instance : Neg SkewZModTwo := ⟨fun x ↦ ⟨-x.val⟩⟩

instance : Sub SkewZModTwo := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

@[simp, grind =] theorem val_zero : (0 : SkewZModTwo).val = 0 := rfl

@[simp, grind =] theorem val_add (x y : SkewZModTwo) : (x + y).val = x.val + y.val := rfl

@[simp, grind =] theorem val_neg (x : SkewZModTwo) : (-x).val = -x.val := rfl

@[simp, grind =] theorem val_sub (x y : SkewZModTwo) : (x - y).val = x.val - y.val := rfl

instance : AddCommGroup SkewZModTwo where
  add_assoc a b c := by ext; exact add_assoc a.val b.val c.val
  zero_add a := by ext; exact zero_add a.val
  add_zero a := by ext; exact add_zero a.val
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg a.val b.val
  neg_add_cancel a := by ext; exact neg_add_cancel a.val
  add_comm a b := by ext; exact add_comm a.val b.val

instance : Module (ZMod 2 × ZMod 2) SkewZModTwo where
  smul r x := ⟨r.1 * x.val⟩
  one_smul x := by ext; exact one_mul x.val
  mul_smul r s x := by ext; exact mul_assoc r.1 s.1 x.val
  smul_zero r := by ext; exact mul_zero r.1
  smul_add r x y := by ext; exact mul_add r.1 x.val y.val
  add_smul r s x := by ext; exact add_mul r.1 s.1 x.val
  zero_smul x := by ext; exact zero_mul x.val

instance : Module (ZMod 2 × ZMod 2)ᵐᵒᵖ SkewZModTwo where
  smul r x := ⟨r.unop.2 * x.val⟩
  one_smul x := by ext; exact one_mul x.val
  mul_smul r s x := by
    ext
    change (r * s).unop.2 * x.val = r.unop.2 * (s.unop.2 * x.val)
    rw [MulOpposite.unop_mul]
    change s.unop.2 * r.unop.2 * x.val = _
    ring
  smul_zero r := by ext; exact mul_zero r.unop.2
  smul_add r x y := by ext; exact mul_add r.unop.2 x.val y.val
  add_smul r s x := by ext; exact add_mul r.unop.2 s.unop.2 x.val
  zero_smul x := by ext; exact zero_mul x.val

instance : SMulCommClass (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2)ᵐᵒᵖ SkewZModTwo where
  smul_comm r s x := by
    ext
    change r.1 * (s.unop.2 * x.val) = s.unop.2 * (r.1 * x.val)
    ring

@[simp, grind =]
theorem val_smul (r : ZMod 2 × ZMod 2) (x : SkewZModTwo) : (r • x).val = r.1 * x.val := rfl

@[simp, grind =]
theorem val_op_smul (r : ZMod 2 × ZMod 2) (x : SkewZModTwo) :
    (MulOpposite.op r • x).val = r.2 * x.val := rfl
end SkewZModTwo
end TrivSqZeroExt

/-! ### 5. Nontrivial Positive and Negative Witnesses -/

namespace ZMod
/-- `ZMod 2` is a uniquely clean ring (being a Boolean ring). -/
instance isUniquelyCleanRing_two : Ring.IsUniquelyCleanRing (ZMod 2) := by
  let _ : BooleanRing (ZMod 2) :=
    BooleanRing.ofIsIdempotentElem (ZMod 2) fun x ↦ show x * x = x by revert x; decide
  exact BooleanRing.toIsUniquelyCleanRing

/-- `ZMod 4` is a non-Boolean uniquely clean ring (`2 ≠ 0`, `Ring.jacobson (ZMod 4) ≠ ⊥`). -/
instance isUniquelyCleanRing_four : Ring.IsUniquelyCleanRing (ZMod 4) := by
  refine Ring.isUniquelyCleanRing_iff.mpr fun x ↦ Ring.isUniquelyCleanElem_iff.mpr ?_
  have hsub : ∀ e : ZMod 4, IsIdempotentElem e → e = 0 ∨ e = 1 :=
    fun e he ↦ (by decide : ∀ e : ZMod 4, e * e = e → e = 0 ∨ e = 1) e he.eq
  have hu1 : IsUnit (1 : ZMod 4) := isUnit_one
  have hu3 : IsUnit (3 : ZMod 4) := ⟨⟨3, 3, by decide, by decide⟩, rfl⟩
  have hnu0 : ¬ IsUnit (0 : ZMod 4) := by
    rintro ⟨u, hu⟩
    have h01 : (0 : ZMod 4) = 1 := by
      calc (0 : ZMod 4) = 0 * (↑u⁻¹ : ZMod 4) := (zero_mul _).symm
        _ = (u : ZMod 4) * ↑u⁻¹ := by rw [hu]
        _ = 1 := u.mul_inv
    exact (by decide : (0 : ZMod 4) ≠ 1) h01
  have hnu2 : ¬ IsUnit (2 : ZMod 4) := fun h ↦ by
    obtain ⟨w, hw, _⟩ := isUnit_iff_exists.mp h
    have hfalse : ¬ ∃ y : ZMod 4, (2 : ZMod 4) * y = 1 := by decide
    exact hfalse ⟨w, hw⟩
  have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by revert x; decide
  rcases hcases with rfl | rfl | rfl | rfl
  · refine ⟨1, ⟨IsIdempotentElem.one, ?_⟩, fun e ⟨he, hue⟩ ↦ ?_⟩
    · simpa only [zero_sub, show -(1 : ZMod 4) = 3 by decide] using hu3
    · rcases hsub e he with rfl | rfl
      · exact absurd (by simpa only [sub_zero] using hue) hnu0
      · rfl
  · refine ⟨0, ⟨IsIdempotentElem.zero, by simpa only [sub_zero] using hu1⟩, fun e ⟨he, hue⟩ ↦ ?_⟩
    rcases hsub e he with rfl | rfl
    · rfl
    · exact absurd (by simpa only [sub_self] using hue) hnu0
  · refine ⟨1, ⟨IsIdempotentElem.one, by
      simpa only [show (2 : ZMod 4) - 1 = 1 by decide] using hu1⟩, fun e ⟨he, hue⟩ ↦ ?_⟩
    rcases hsub e he with rfl | rfl
    · exact absurd (by simpa only [sub_zero] using hue) hnu2
    · rfl
  · refine ⟨0, ⟨IsIdempotentElem.zero, by simpa only [sub_zero] using hu3⟩, fun e ⟨he, hue⟩ ↦ ?_⟩
    rcases hsub e he with rfl | rfl
    · rfl
    · exact absurd (by
        simpa only [show (3 : ZMod 4) - 1 = 2 by decide] using hue) hnu2

/-- `ZMod 3` is strongly clean yet *not* uniquely clean: `2 = 0 + 2 = 1 + 1` admits two distinct
idempotent-unit decompositions. -/
theorem not_isUniquelyCleanRing_three : ¬ Ring.IsUniquelyCleanRing (ZMod 3) := by
  intro h
  obtain ⟨e, _, huniq⟩ :=
    Ring.isUniquelyCleanElem_iff.mp (h.isUniquelyCleanElem (2 : ZMod 3))
  have hu2 : IsUnit (2 : ZMod 3) := isUnit_iff_exists.mpr ⟨2, by decide, by decide⟩
  have h0 : (0 : ZMod 3) = e :=
    huniq 0 ⟨IsIdempotentElem.zero, by simpa only [sub_zero] using hu2⟩
  have h1 : (1 : ZMod 3) = e := huniq 1 ⟨IsIdempotentElem.one,
    by simpa only [show (2 : ZMod 3) - 1 = 1 by decide] using isUnit_one⟩
  exact (by decide : (0 : ZMod 3) ≠ 1) (h0.trans h1.symm)
end ZMod

namespace DualNumber
/-- The dual numbers `(ZMod 2)[ε]` form a non-Boolean uniquely clean ring with nonzero nilpotent
elements. -/
theorem isUniquelyCleanRing_zmod_two : Ring.IsUniquelyCleanRing (DualNumber (ZMod 2)) :=
  TrivSqZeroExt.isUniquelyCleanRing_self
end DualNumber

namespace TrivSqZeroExt
/-- Sharpness witness for `TrivSqZeroExt.isUniquelyCleanRing_iff`: the base ring `ZMod 2 × ZMod 2`
is uniquely clean. -/
theorem isUniquelyCleanRing_zmod_two_prod : Ring.IsUniquelyCleanRing (ZMod 2 × ZMod 2) :=
  inferInstance

/-- Sharpness witness: the idempotent `inl (1, 0)` of `TrivSqZeroExt (ZMod 2 × ZMod 2) SkewZModTwo`
does not lie in the center (`inl (1, 0) * inr ⟨1⟩ ≠ inr ⟨1⟩ * inl (1, 0)`). -/
theorem not_mem_center_inl_one_zero_skewZModTwo :
    (inl (1, 0) : TrivSqZeroExt (ZMod 2 × ZMod 2) SkewZModTwo) ∉
      Subsemiring.center (TrivSqZeroExt (ZMod 2 × ZMod 2) SkewZModTwo) := by
  intro hcent
  have hcomm := (Subsemiring.mem_center_iff.mp hcent) (inr ⟨1⟩)
  rw [inl_mul_inr, inr_mul_inl] at hcomm
  have hsnd := congrArg (fun x : TrivSqZeroExt (ZMod 2 × ZMod 2) SkewZModTwo ↦ x.snd.val) hcomm
  simp only [snd_inr, SkewZModTwo.val_op_smul, SkewZModTwo.val_smul, zero_mul, one_mul] at hsnd
  exact (by decide : (0 : ZMod 2) ≠ 1) hsnd

/-- Sharpness witness: even though `ZMod 2 × ZMod 2` is uniquely clean, the trivial square-zero
extension `TrivSqZeroExt (ZMod 2 × ZMod 2) SkewZModTwo` is *not* uniquely clean. -/
theorem not_isUniquelyCleanRing_skewZModTwo :
    ¬ Ring.IsUniquelyCleanRing (TrivSqZeroExt (ZMod 2 × ZMod 2) SkewZModTwo) := by
  intro h
  have _ : Ring.IsIdempotentCentral (TrivSqZeroExt (ZMod 2 × ZMod 2) SkewZModTwo) :=
    Ring.IsUniquelyCleanRing.isIdempotentCentral
  have he : IsIdempotentElem (inl (1, 0) : TrivSqZeroExt (ZMod 2 × ZMod 2) SkewZModTwo) :=
    (show IsIdempotentElem ((1, 0) : ZMod 2 × ZMod 2) from Prod.ext (mul_one 1) (mul_zero 0)).map
      (inlHom _ _)
  exact not_mem_center_inl_one_zero_skewZModTwo
    (Ring.IsIdempotentCentral.mem_center_of_isIdempotentElem he)
end TrivSqZeroExt

namespace Matrix
/-- `Matrix (Fin 2) (Fin 2) (ZMod 2)` is clean and has `2 = 0`, yet is *not* uniquely clean because
it possesses non-central idempotents. -/
theorem not_isUniquelyCleanRing_fin_two_zmod_two :
    ¬ Ring.IsUniquelyCleanRing (Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  intro h
  have _ : Ring.IsIdempotentCentral (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    Ring.IsUniquelyCleanRing.isIdempotentCentral
  let E₀ : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 0 1
  let E₀₁ : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 1 1
  have he : IsIdempotentElem E₀ := by
    dsimp [IsIdempotentElem, E₀]
    rw [Matrix.single_mul_single_same, one_mul]
  have hcomm := (Ring.IsIdempotentCentral.commute_of_isIdempotentElem he E₀₁).eq
  dsimp [E₀, E₀₁] at hcomm
  rw [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne (h := by decide),
    one_mul] at hcomm
  have h01 := congrFun (congrFun hcomm 0) 1
  simp only [Matrix.single_apply_same, Matrix.zero_apply] at h01
  exact (by decide : (1 : ZMod 2) ≠ 0) h01
end Matrix

namespace Int
/-- `ℤ` is not a uniquely clean ring (it is not even clean). -/
theorem not_isUniquelyCleanRing : ¬ Ring.IsUniquelyCleanRing ℤ :=
  fun _ ↦ Int.not_isCleanRing inferInstance
end Int
