module

public import PaperLib.AlgebraicGeometry.MotivicIntegrationLogarithmic.LogMonoid.Characteristic
public import Mathlib.Algebra.Polynomial.Basic

import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Kato Logarithmic Structures, Logification, and Neat Charts

This module develops the ring-theoretic foundations of Kato's logarithmic geometry over arbitrary
commutative multiplicative monoids and semirings, the universal logification pushout, neat and
all-unit characteristic monoid criteria, and the univariate monomial pre-logarithmic structure on
`A[X]`.

1. **Kato pre-logarithmic and logarithmic structures** (`MonoidHom.IsLogStructure`): a monoid
   homomorphism `α : M →* R` is a logarithmic structure if its image contains all units `Rˣ` and
   `α` is injective on `α⁻¹(Rˣ)`. We prove the unit-reflection and unit-group bijection
   characterization (`MonoidHom.isLogStructure_iff_isUnit_and_bijective_unitsMap`), construct the
   induced multiplicative equivalence `MonoidHom.IsLogStructure.unitsEquiv : Mˣ ≃* Rˣ`, establish
   that the unit inclusion `Units.coeHom R : Rˣ →* R` is the trivial logarithmic structure
   (`MonoidHom.isLogStructure_unitsCoeHom`), and exhibit the monomial pre-logarithmic structure
   `Polynomial.monomialPreLog : Multiplicative ℕ →* Polynomial A` together with the non-tautology
   witness `Polynomial.not_isLogStructure_monomialPreLog_int` on `ℤ[X]`.
2. **Kato logification and its universal property** (`MonoidHom.logifyCon`,
   `MonoidHom.Logification`, `MonoidHom.toLogification`, `MonoidHom.unitsToLogification`,
   `MonoidHom.logify`, `MonoidHom.logifyLiftEquiv`): pushing out `M ← α⁻¹(Rˣ) → Rˣ` via the
   multiplicative congruence `MonoidHom.logifyCon` on `M × Rˣ` produces a logarithmic structure
   `α.logify : α.Logification →* R` (`MonoidHom.isLogStructure_logify`) satisfying the left-adjoint
   universal equivalence `MonoidHom.logifyLiftEquiv` with respect to every logarithmic structure
   `β : N →* R`.
3. **Neat charts and all-unit triviality** (`MonoidHom.IsNeatChart`,
   `MonoidHom.IsNeatChart.isSharp`, `MonoidHom.IsNeatChart.characteristicEquiv`,
   `MonoidHom.subsingleton_characteristicMonoid_logification_of_forall_isUnit`): when
   `α : Multiplicative P →* R` maps no nonzero element of `P` to a unit of `R`, `P` is sharp and
   `α.toLogification` induces an explicit additive isomorphism
   `P ≃+ AddCommMonoid.CharacteristicMonoid (Additive α.Logification)`; at the opposite extreme, if
   every element of `M` maps to a unit of `R`, the characteristic monoid of `α.Logification` is a
   subsingleton.

## Main declarations

- `MonoidHom.IsLogStructure`, `MonoidHom.isLogStructure_iff_isUnit_and_bijective_unitsMap`,
  `MonoidHom.IsLogStructure.unitsEquiv`, `MonoidHom.isLogStructure_unitsCoeHom`: Kato logarithmic
  structures, unit-group characterization, and the trivial logarithmic structure `Rˣ →* R`.
- `MonoidHom.logifyCon`, `MonoidHom.Logification`, `MonoidHom.toLogification`,
  `MonoidHom.unitsToLogification`, `MonoidHom.logify`, `MonoidHom.isLogStructure_logify`,
  `MonoidHom.logifyLiftEquiv`: Kato logification quotient, structure morphism, and universal
  adjunction equivalence.
- `MonoidHom.IsNeatChart`, `MonoidHom.IsNeatChart.isSharp`,
  `MonoidHom.IsNeatChart.characteristicEquiv`,
  `MonoidHom.subsingleton_characteristicMonoid_logification_of_forall_isUnit`,
  `MonoidHom.not_isNeatChart_one`: neat chart isomorphism onto the characteristic monoid,
  all-units triviality, and a non-neatness witness on nontrivial monoids.
- `Polynomial.monomialPreLog`, `Polynomial.not_isLogStructure_monomialPreLog_int`,
  `Polynomial.isNeatChart_monomialPreLog`: univariate monomial pre-logarithmic structure
  `n ↦ X ^ n`, non-logarithmicity over `ℤ`, and neatness over nontrivial semirings.
-/

@[expose] public section

namespace MonoidHom

section IsLogStructure

variable {M N R : Type*} [CommMonoid M] [CommMonoid N] [CommMonoid R]

/-- A multiplicative monoid homomorphism `α : M →* R` is a *Kato logarithmic structure* on `R` if
every unit `u : Rˣ` lies in the image of `α` and `α` is injective on `α⁻¹(Rˣ)`. Because only the
multiplicative structure `(R, ·, 1)` participates, this definition applies directly to commutative
monoids as well as commutative semirings and rings. -/
def IsLogStructure (α : M →* R) : Prop :=
  (∀ u : Rˣ, ∃ m : M, α m = u) ∧
    ∀ ⦃m₁ m₂ : M⦄, IsUnit (α m₁) → IsUnit (α m₂) → α m₁ = α m₂ → m₁ = m₂

/-- Definitional equality for `MonoidHom.IsLogStructure`. -/
theorem isLogStructure_def (α : M →* R) :
    α.IsLogStructure =
      ((∀ u : Rˣ, ∃ m : M, α m = u) ∧
        ∀ ⦃m₁ m₂ : M⦄, IsUnit (α m₁) → IsUnit (α m₂) → α m₁ = α m₂ → m₁ = m₂) :=
  rfl

/-- Unfolding characterization of `MonoidHom.IsLogStructure`. -/
@[grind =]
theorem isLogStructure_iff {α : M →* R} :
    α.IsLogStructure ↔
      (∀ u : Rˣ, ∃ m : M, α m = u) ∧
        ∀ ⦃m₁ m₂ : M⦄, IsUnit (α m₁) → IsUnit (α m₂) → α m₁ = α m₂ → m₁ = m₂ :=
  Iff.rfl

/-- Every unit `u : Rˣ` admits a preimage in `M` under a logarithmic structure `α : M →* R`. -/
theorem IsLogStructure.exists_eq_unit {α : M →* R} (hα : α.IsLogStructure) (u : Rˣ) :
    ∃ m : M, α m = u :=
  hα.1 u

/-- A logarithmic structure `α : M →* R` is injective on elements mapping to units of `R`. -/
theorem IsLogStructure.injOn_isUnit {α : M →* R} (hα : α.IsLogStructure)
    {m₁ m₂ : M} (hm₁ : IsUnit (α m₁)) (hm₂ : IsUnit (α m₂)) (h : α m₁ = α m₂) : m₁ = m₂ :=
  hα.2 hm₁ hm₂ h

/-- **Unit characterization of Kato logarithmic structures**: a monoid homomorphism `α : M →* R` is
a logarithmic structure if and only if `α⁻¹(Rˣ) = Mˣ` (`∀ m, IsUnit (α m) ↔ IsUnit m`) and the
induced homomorphism `Units.map α : Mˣ →* Rˣ` on unit groups is bijective. -/
theorem isLogStructure_iff_isUnit_and_bijective_unitsMap (α : M →* R) :
    α.IsLogStructure ↔ (∀ m : M, IsUnit (α m) ↔ IsUnit m) ∧ Function.Bijective (Units.map α) := by
  constructor
  · rintro ⟨hsurj, hinj⟩
    have hunit : ∀ m : M, IsUnit (α m) ↔ IsUnit m := fun m ↦ by
      refine ⟨fun hm ↦ ?_, fun hm ↦ hm.map α⟩
      obtain ⟨u, hu⟩ := hm
      obtain ⟨m', hm'⟩ := hsurj u⁻¹
      have hprod : α (m * m') = α 1 := by
        rw [map_mul, map_one, ← hu, hm', Units.mul_inv]
      have hm1 : m * m' = 1 :=
        hinj (hprod.symm ▸ (map_one α).symm ▸ isUnit_one) ((map_one α).symm ▸ isUnit_one) hprod
      exact .of_mul_eq_one m' hm1
    refine ⟨hunit, ⟨fun u₁ u₂ h ↦ ?_, fun u ↦ ?_⟩⟩
    · apply Units.ext
      exact hinj (u₁.isUnit.map α) (u₂.isUnit.map α) (congrArg Units.val h)
    · obtain ⟨m, hm⟩ := hsurj u
      have hm_unit : IsUnit m := (hunit m).mp (hm ▸ u.isUnit)
      refine ⟨hm_unit.unit, Units.ext ?_⟩
      simpa using hm
  · rintro ⟨hunit, hbij⟩
    refine ⟨fun u ↦ ?_, fun m₁ m₂ hm₁ hm₂ heq ↦ ?_⟩
    · obtain ⟨v, rfl⟩ := hbij.2 u
      exact ⟨v, rfl⟩
    · have hu₁ : IsUnit m₁ := (hunit m₁).mp hm₁
      have hu₂ : IsUnit m₂ := (hunit m₂).mp hm₂
      have hmap : Units.map α hu₁.unit = Units.map α hu₂.unit := Units.ext (by simpa using heq)
      exact congrArg Units.val (hbij.1 hmap)

/-- A logarithmic structure `α : M →* R` reflects and preserves units: `IsUnit (α m) ↔ IsUnit m`. -/
theorem IsLogStructure.isUnit_iff {α : M →* R} (hα : α.IsLogStructure) (m : M) :
    IsUnit (α m) ↔ IsUnit m :=
  ((isLogStructure_iff_isUnit_and_bijective_unitsMap α).mp hα).1 m

/-- A logarithmic structure `α : M →* R` induces a bijective homomorphism `Units.map α : Mˣ →* Rˣ`
between unit groups. -/
theorem IsLogStructure.bijective_unitsMap {α : M →* R} (hα : α.IsLogStructure) :
    Function.Bijective (Units.map α) :=
  ((isLogStructure_iff_isUnit_and_bijective_unitsMap α).mp hα).2

/-- The canonical multiplicative equivalence `Mˣ ≃* Rˣ` induced on unit groups by a logarithmic
structure `α : M →* R`. -/
noncomputable def IsLogStructure.unitsEquiv {α : M →* R} (hα : α.IsLogStructure) : Mˣ ≃* Rˣ :=
  MulEquiv.ofBijective (Units.map α) hα.bijective_unitsMap

/-- Applying `IsLogStructure.unitsEquiv` agrees with `Units.map α`. -/
@[simp, grind =]
theorem IsLogStructure.unitsEquiv_apply {α : M →* R} (hα : α.IsLogStructure) (u : Mˣ) :
    hα.unitsEquiv u = Units.map α u :=
  rfl

/-- Applying `α` to the underlying element of `hα.unitsEquiv.symm u` recovers `(u : R)`. -/
@[simp, grind =]
theorem IsLogStructure.map_unitsEquiv_symm {α : M →* R} (hα : α.IsLogStructure) (u : Rˣ) :
    α (hα.unitsEquiv.symm u : M) = u := by
  change ((Units.map α) (hα.unitsEquiv.symm u) : R) = u
  rw [← hα.unitsEquiv_apply, MulEquiv.apply_symm_apply]

/-- Precomposing a logarithmic structure `α : M →* R` with a multiplicative equivalence `e : N ≃* M`
preserves `IsLogStructure`. -/
theorem IsLogStructure.comp_mulEquiv {α : M →* R} (hα : α.IsLogStructure) (e : N ≃* M) :
    (α.comp e.toMonoidHom).IsLogStructure := by
  refine ⟨fun u ↦ ?_, fun n₁ n₂ hn₁ hn₂ heq ↦ e.injective (hα.injOn_isUnit hn₁ hn₂ heq)⟩
  obtain ⟨m, hm⟩ := hα.exists_eq_unit u
  exact ⟨e.symm m, by simpa using hm⟩

/-- Equivalence invariance of `MonoidHom.IsLogStructure` under domain isomorphisms `e : N ≃* M`. -/
theorem isLogStructure_comp_mulEquiv_iff (α : M →* R) (e : N ≃* M) :
    (α.comp e.toMonoidHom).IsLogStructure ↔ α.IsLogStructure :=
  ⟨fun h ↦ by simpa [MonoidHom.comp_assoc] using h.comp_mulEquiv e.symm,
   fun h ↦ h.comp_mulEquiv e⟩

end IsLogStructure

/-- **Trivial logarithmic structure**: for every commutative monoid `R`, the canonical unit
inclusion `Units.coeHom R : Rˣ →* R` is a logarithmic structure on `R`. -/
theorem isLogStructure_unitsCoeHom (R : Type*) [CommMonoid R] :
    (Units.coeHom R).IsLogStructure :=
  ⟨fun u ↦ ⟨u, rfl⟩, fun _ _ _ _ h ↦ Units.ext h⟩

section Logification

variable {M N R : Type*} [CommMonoid M] [CommMonoid N] [CommMonoid R]

/-- The multiplicative congruence on `M × Rˣ` defining Kato logification of `α : M →* R`:
`(m₁, u₁)` and `(m₂, u₂)` are related iff there exist `h₁, h₂ : M` with `IsUnit (α h₁)` and
`IsUnit (α h₂)` such that `m₁ * h₁ = m₂ * h₂` in `M` and `u₁ * α h₂ = u₂ * α h₁` in `R`. -/
def logifyCon (α : M →* R) : Con (M × Rˣ) where
  r x y := ∃ h₁ h₂ : M, IsUnit (α h₁) ∧ IsUnit (α h₂) ∧
    x.1 * h₁ = y.1 * h₂ ∧ (x.2 : R) * α h₂ = (y.2 : R) * α h₁
  iseqv := {
    refl x := ⟨1, 1, by simp, by simp, rfl, rfl⟩
    symm := by
      rintro x y ⟨h₁, h₂, hu₁, hu₂, hm, hr⟩
      exact ⟨h₂, h₁, hu₂, hu₁, hm.symm, hr.symm⟩
    trans := by
      rintro x y z ⟨h₁, h₂, hu₁, hu₂, hm₁, hr₁⟩ ⟨k₂, k₃, vk₂, vk₃, hm₂, hr₂⟩
      refine ⟨h₁ * k₂, h₂ * k₃, (map_mul α h₁ k₂).symm ▸ hu₁.mul vk₂,
        (map_mul α h₂ k₃).symm ▸ hu₂.mul vk₃, ?_, ?_⟩
      · calc
          x.1 * (h₁ * k₂) = (x.1 * h₁) * k₂ := (mul_assoc _ _ _).symm
          _ = (y.1 * h₂) * k₂ := by rw [hm₁]
          _ = h₂ * (y.1 * k₂) := by ac_rfl
          _ = h₂ * (z.1 * k₃) := by rw [hm₂]
          _ = z.1 * (h₂ * k₃) := by ac_rfl
      · calc
          (x.2 : R) * α (h₂ * k₃) = ((x.2 : R) * α h₂) * α k₃ := by rw [map_mul, mul_assoc]
          _ = ((y.2 : R) * α h₁) * α k₃ := by rw [hr₁]
          _ = α h₁ * ((y.2 : R) * α k₃) := by ac_rfl
          _ = α h₁ * ((z.2 : R) * α k₂) := by rw [hr₂]
          _ = (z.2 : R) * α (h₁ * k₂) := by rw [map_mul]; ac_rfl
  }
  mul' := by
    rintro w x y z ⟨h₁, h₂, hu₁, hu₂, hm₁, hr₁⟩ ⟨k₁, k₂, vk₁, vk₂, hm₂, hr₂⟩
    refine ⟨h₁ * k₁, h₂ * k₂, (map_mul α h₁ k₁).symm ▸ hu₁.mul vk₁,
      (map_mul α h₂ k₂).symm ▸ hu₂.mul vk₂, ?_, ?_⟩
    · calc
        (w.1 * y.1) * (h₁ * k₁) = (w.1 * h₁) * (y.1 * k₁) := by ac_rfl
        _ = (x.1 * h₂) * (z.1 * k₂) := by rw [hm₁, hm₂]
        _ = (x.1 * z.1) * (h₂ * k₂) := by ac_rfl
    · calc
        (((w.2 * y.2 : Rˣ) : R) * α (h₂ * k₂))
          = ((w.2 : R) * α h₂) * ((y.2 : R) * α k₂) := by rw [Units.val_mul, map_mul]; ac_rfl
        _ = ((x.2 : R) * α h₁) * ((z.2 : R) * α k₁) := by rw [hr₁, hr₂]
        _ = ((x.2 * z.2 : Rˣ) : R) * α (h₁ * k₁) := by rw [Units.val_mul, map_mul]; ac_rfl

/-- Unfolding characterization of the Kato logification congruence `MonoidHom.logifyCon`. -/
@[grind =]
theorem logifyCon_rel (α : M →* R) {x y : M × Rˣ} :
    α.logifyCon x y ↔ ∃ h₁ h₂ : M, IsUnit (α h₁) ∧ IsUnit (α h₂) ∧
      x.1 * h₁ = y.1 * h₂ ∧ (x.2 : R) * α h₂ = (y.2 : R) * α h₁ :=
  Iff.rfl

/-- The *Kato logification* (or *associated logarithmic monoid*) `Mᵃ` of a pre-logarithmic structure
`α : M →* R`, realized as the commutative monoid quotient `(M × Rˣ) ⧸ α.logifyCon` pushing out
`M ← α⁻¹(Rˣ) → Rˣ`. -/
def Logification (α : M →* R) : Type _ := α.logifyCon.Quotient

/-- Commutative monoid structure on `MonoidHom.Logification α` inherited from `α.logifyCon`. -/
instance instCommMonoidLogification (α : M →* R) : CommMonoid α.Logification :=
  inferInstanceAs (CommMonoid α.logifyCon.Quotient)

/-- The canonical monoid homomorphism `ι_α : M →* α.Logification` sending `m ↦ [(m, 1)]`. -/
def toLogification (α : M →* R) : M →* α.Logification :=
  α.logifyCon.mk'.comp (MonoidHom.inl M Rˣ)

/-- Definitional equality for `MonoidHom.toLogification`. -/
theorem toLogification_def (α : M →* R) :
    α.toLogification = α.logifyCon.mk'.comp (MonoidHom.inl M Rˣ) :=
  rfl

/-- The canonical unit-inclusion homomorphism `Rˣ →* α.Logification` sending `u ↦ [(1, u)]`. -/
def unitsToLogification (α : M →* R) : Rˣ →* α.Logification :=
  α.logifyCon.mk'.comp (MonoidHom.inr M Rˣ)

/-- Definitional equality for `MonoidHom.unitsToLogification`. -/
theorem unitsToLogification_def (α : M →* R) :
    α.unitsToLogification = α.logifyCon.mk'.comp (MonoidHom.inr M Rˣ) :=
  rfl

/-- Multiplying `α.toLogification m` and `α.unitsToLogification u` represents the class `[(m, u)]`
in `α.Logification`. -/
@[grind =]
theorem toLogification_mul_unitsToLogification (α : M →* R) (m : M) (u : Rˣ) :
    α.toLogification m * α.unitsToLogification u = α.logifyCon.mk' (m, u) := by
  change α.logifyCon.mk' ((m, 1) * (1, u)) = α.logifyCon.mk' (m, u)
  simp

/-- Every element of `α.Logification` decomposes as `α.toLogification m * α.unitsToLogification u`
for some `m : M` and `u : Rˣ`. -/
theorem exists_rep_logification (α : M →* R) (q : α.Logification) :
    ∃ (m : M) (u : Rˣ), α.toLogification m * α.unitsToLogification u = q := by
  obtain ⟨⟨m, u⟩, rfl⟩ := Con.mk'_surjective q
  exact ⟨m, u, α.toLogification_mul_unitsToLogification m u⟩

namespace Logification

/-- Two homomorphisms out of `α.Logification` agree if and only if they agree on both
`α.toLogification` and `α.unitsToLogification`. -/
@[ext]
theorem hom_ext {Q : Type*} [CommMonoid Q] {α : M →* R}
    {f g : α.Logification →* Q}
    (hm : f.comp α.toLogification = g.comp α.toLogification)
    (hu : f.comp α.unitsToLogification = g.comp α.unitsToLogification) : f = g := by
  ext q
  obtain ⟨m, u, rfl⟩ := α.exists_rep_logification q
  rw [map_mul, map_mul,
    show f (α.toLogification m) = g (α.toLogification m) from DFunLike.congr_fun hm m,
    show f (α.unitsToLogification u) = g (α.unitsToLogification u) from DFunLike.congr_fun hu u]

end Logification

/-- Pushout gluing relation in `α.Logification`: if `α m` equals a unit `(u : R)`, then
`α.toLogification m` agrees with `α.unitsToLogification u`. -/
theorem toLogification_eq_unitsToLogification_of_eq (α : M →* R) {m : M} {u : Rˣ}
    (h : α m = u) : α.toLogification m = α.unitsToLogification u := by
  change α.logifyCon.mk' (m, 1) = α.logifyCon.mk' (1, u)
  refine α.logifyCon.eq.mpr ⟨1, m, by simp, h.symm ▸ u.isUnit, by simp, ?_⟩
  change ((1 : Rˣ) : R) * α m = (u : R) * α 1
  rw [Units.val_one, one_mul, map_one, mul_one, h]

/-- If `hu : IsUnit (α m)`, then `α.toLogification m` equals `α.unitsToLogification hu.unit`. -/
@[grind =]
theorem toLogification_eq_unitsToLogification_of_isUnit (α : M →* R) {m : M}
    (hu : IsUnit (α m)) : α.toLogification m = α.unitsToLogification hu.unit :=
  α.toLogification_eq_unitsToLogification_of_eq hu.unit_spec.symm

/-- The *Kato logified structure morphism* `αᵃ : α.Logification →* R` descending `(m, u) ↦ α m * u`.
Well-definedness cancels the unit factor `α h₁ * α h₂` from `α.logifyCon`. -/
def logify (α : M →* R) : α.Logification →* R :=
  α.logifyCon.lift
    ((α.comp (MonoidHom.fst M Rˣ)) * ((Units.coeHom R).comp (MonoidHom.snd M Rˣ)))
    fun x y ⟨h₁, h₂, hu₁, hu₂, hm, hr⟩ ↦ by
      change α x.1 * (x.2 : R) = α y.1 * (y.2 : R)
      apply (hu₁.mul hu₂).mul_left_inj.mp
      calc
        (α x.1 * (x.2 : R)) * (α h₁ * α h₂)
          = (α x.1 * α h₁) * ((x.2 : R) * α h₂) := by ac_rfl
        _ = α (x.1 * h₁) * ((x.2 : R) * α h₂) := by rw [map_mul]
        _ = α (y.1 * h₂) * ((y.2 : R) * α h₁) := by rw [hm, hr]
        _ = (α y.1 * α h₂) * ((y.2 : R) * α h₁) := by rw [map_mul]
        _ = (α y.1 * (y.2 : R)) * (α h₁ * α h₂) := by ac_rfl

/-- Evaluation of `α.logify` on `α.logifyCon.mk' (m, u)`. -/
@[grind =]
theorem logify_mk' (α : M →* R) (m : M) (u : Rˣ) :
    α.logify (α.logifyCon.mk' (m, u)) = α m * (u : R) :=
  rfl

/-- Evaluating `α.logify` along `α.toLogification` recovers `α m`. -/
@[simp, grind =]
theorem logify_toLogification (α : M →* R) (m : M) :
    α.logify (α.toLogification m) = α m := by
  change α m * ((1 : Rˣ) : R) = α m
  rw [Units.val_one, mul_one]

/-- Composing `α.logify` with `α.toLogification` recovers `α`. -/
@[simp]
theorem logify_comp_toLogification (α : M →* R) :
    α.logify.comp α.toLogification = α :=
  MonoidHom.ext α.logify_toLogification

/-- Evaluating `α.logify` along `α.unitsToLogification` recovers `(u : R)`. -/
@[simp, grind =]
theorem logify_unitsToLogification (α : M →* R) (u : Rˣ) :
    α.logify (α.unitsToLogification u) = u := by
  change α 1 * (u : R) = u
  rw [map_one, one_mul]

/-- Composing `α.logify` with `α.unitsToLogification` recovers `Units.coeHom R`. -/
@[simp]
theorem logify_comp_unitsToLogification (α : M →* R) :
    α.logify.comp α.unitsToLogification = Units.coeHom R :=
  MonoidHom.ext α.logify_unitsToLogification

/-- **Kato logification produces a logarithmic structure**: for every pre-logarithmic homomorphism
`α : M →* R`, the induced map `α.logify : α.Logification →* R` satisfies `IsLogStructure`. -/
theorem isLogStructure_logify (α : M →* R) : α.logify.IsLogStructure := by
  refine ⟨fun u ↦ ⟨α.unitsToLogification u, α.logify_unitsToLogification u⟩, ?_⟩
  intro q₁ q₂ hq₁ hq₂ heq
  obtain ⟨m₁, u₁, rfl⟩ := α.exists_rep_logification q₁
  obtain ⟨m₂, u₂, rfl⟩ := α.exists_rep_logification q₂
  rw [map_mul, logify_toLogification, logify_unitsToLogification] at hq₁ hq₂
  rw [map_mul, map_mul, logify_toLogification, logify_toLogification,
    logify_unitsToLogification, logify_unitsToLogification] at heq
  have hm₁ : IsUnit (α m₁) := (IsUnit.mul_right_iff u₁.isUnit).mp hq₁
  have hm₂ : IsUnit (α m₂) := (IsUnit.mul_right_iff u₂.isUnit).mp hq₂
  rw [α.toLogification_eq_unitsToLogification_of_isUnit hm₁,
    α.toLogification_eq_unitsToLogification_of_isUnit hm₂, ← map_mul, ← map_mul]
  congr 1
  apply Units.ext
  simpa only [Units.val_mul, IsUnit.unit_spec] using heq

/-- **Universal property of Kato logification**: for every pre-logarithmic structure `α : M →* R`
and every logarithmic structure `β : N →* R`, precomposing with `α.toLogification : M →*
α.Logification` defines a bijection `{g : α.Logification →* N // β.comp g = α.logify} ≃
{f : M →* N // β.comp f = α}`, exhibiting logification as left adjoint to the forgetful functor
from logarithmic structures to pre-logarithmic structures over `R`. -/
noncomputable def logifyLiftEquiv (α : M →* R) {β : N →* R} (hβ : β.IsLogStructure) :
    {g : α.Logification →* N // β.comp g = α.logify} ≃ {f : M →* N // β.comp f = α} where
  toFun g := ⟨g.val.comp α.toLogification, by
    ext m
    simpa using DFunLike.congr_fun g.property (α.toLogification m)⟩
  invFun f := ⟨α.logifyCon.lift
    ((f.val.comp (MonoidHom.fst M Rˣ)) *
      ((Units.coeHom N).comp (hβ.unitsEquiv.symm.toMonoidHom.comp (MonoidHom.snd M Rˣ))))
    (fun x y ⟨h₁, h₂, hu₁, hu₂, hm, hr⟩ ↦ by
      change f.val x.1 * (hβ.unitsEquiv.symm x.2 : N) = f.val y.1 * (hβ.unitsEquiv.symm y.2 : N)
      have hbf : ∀ m : M, β (f.val m) = α m := fun m ↦ DFunLike.congr_fun f.property m
      have hf₁ : IsUnit (f.val h₁) := (hβ.isUnit_iff _).mp (hbf h₁ ▸ hu₁)
      have hf₂ : IsUnit (f.val h₂) := (hβ.isUnit_iff _).mp (hbf h₂ ▸ hu₂)
      apply (hf₁.mul hf₂).mul_left_inj.mp
      have huv : (hβ.unitsEquiv.symm x.2 : N) * f.val h₂ =
          (hβ.unitsEquiv.symm y.2 : N) * f.val h₁ := by
        apply hβ.injOn_isUnit
        · rw [map_mul, hβ.map_unitsEquiv_symm, hbf]
          exact x.2.isUnit.mul hu₂
        · rw [map_mul, hβ.map_unitsEquiv_symm, hbf]
          exact y.2.isUnit.mul hu₁
        · rw [map_mul, map_mul, hβ.map_unitsEquiv_symm, hβ.map_unitsEquiv_symm, hbf, hbf, hr]
      calc
        (f.val x.1 * (hβ.unitsEquiv.symm x.2 : N)) * (f.val h₁ * f.val h₂)
          = (f.val x.1 * f.val h₁) * ((hβ.unitsEquiv.symm x.2 : N) * f.val h₂) := by ac_rfl
        _ = f.val (x.1 * h₁) * ((hβ.unitsEquiv.symm x.2 : N) * f.val h₂) := by rw [map_mul]
        _ = f.val (y.1 * h₂) * ((hβ.unitsEquiv.symm y.2 : N) * f.val h₁) := by rw [hm, huv]
        _ = (f.val y.1 * f.val h₂) * ((hβ.unitsEquiv.symm y.2 : N) * f.val h₁) := by rw [map_mul]
        _ = (f.val y.1 * (hβ.unitsEquiv.symm y.2 : N)) * (f.val h₁ * f.val h₂) := by ac_rfl),
    by
      refine Logification.hom_ext ?_ ?_
      · ext m
        change β (f.val m * (hβ.unitsEquiv.symm 1 : N)) = α.logify (α.toLogification m)
        rw [map_one, Units.val_one, mul_one, logify_toLogification]
        exact DFunLike.congr_fun f.property m
      · ext u
        change β (f.val 1 * (hβ.unitsEquiv.symm u : N)) = α.logify (α.unitsToLogification u)
        rw [map_one, one_mul, hβ.map_unitsEquiv_symm, logify_unitsToLogification]⟩
  left_inv g := by
    apply Subtype.ext
    refine Logification.hom_ext ?_ ?_
    · ext m
      change g.val (α.toLogification m) * (hβ.unitsEquiv.symm 1 : N) = g.val (α.toLogification m)
      rw [map_one, Units.val_one, mul_one]
    · ext u
      change g.val (α.toLogification 1) * (hβ.unitsEquiv.symm u : N) =
          g.val (α.unitsToLogification u)
      rw [map_one, map_one, one_mul]
      have hbg : β (g.val (α.unitsToLogification u)) = (u : R) := by
        simpa using DFunLike.congr_fun g.property (α.unitsToLogification u)
      exact hβ.injOn_isUnit (hβ.map_unitsEquiv_symm u ▸ u.isUnit) (hbg ▸ u.isUnit)
        ((hβ.map_unitsEquiv_symm u).trans hbg.symm)
  right_inv f := by
    ext m
    change f.val m * (hβ.unitsEquiv.symm 1 : N) = f.val m
    rw [map_one, Units.val_one, mul_one]

/-- Forward action of `MonoidHom.logifyLiftEquiv`: precomposition with `α.toLogification`. -/
@[simp, grind =]
theorem logifyLiftEquiv_apply_coe (α : M →* R) {β : N →* R} (hβ : β.IsLogStructure)
    (g : {g : α.Logification →* N // β.comp g = α.logify}) :
    ((α.logifyLiftEquiv hβ g).val : M →* N) = g.val.comp α.toLogification :=
  rfl

/-- Evaluating `(α.logifyLiftEquiv hβ).symm f` on `α.toLogification m` recovers `f.1 m`. -/
@[simp, grind =]
theorem logifyLiftEquiv_symm_toLogification (α : M →* R) {β : N →* R} (hβ : β.IsLogStructure)
    (f : {f : M →* N // β.comp f = α}) (m : M) :
    ((α.logifyLiftEquiv hβ).symm f).val (α.toLogification m) = f.val m := by
  change f.val m * (hβ.unitsEquiv.symm 1 : N) = f.val m
  rw [map_one, Units.val_one, mul_one]

/-- Evaluating `(α.logifyLiftEquiv hβ).symm f` on `α.unitsToLogification u` gives the unique unit
lift `(hβ.unitsEquiv.symm u : N)`. -/
@[simp, grind =]
theorem logifyLiftEquiv_symm_unitsToLogification (α : M →* R) {β : N →* R}
    (hβ : β.IsLogStructure) (f : {f : M →* N // β.comp f = α}) (u : Rˣ) :
    ((α.logifyLiftEquiv hβ).symm f).val (α.unitsToLogification u) = (hβ.unitsEquiv.symm u : N) := by
  change f.val 1 * (hβ.unitsEquiv.symm u : N) = (hβ.unitsEquiv.symm u : N)
  rw [map_one, one_mul]

end Logification

section NeatCharts

variable {P M R : Type*} [AddCommMonoid P] [CommMonoid M] [CommMonoid R]

private lemma isAddUnit_ofMul_iff {Q : Type*} [Monoid Q] {q : Q} :
    IsAddUnit (Additive.ofMul q) ↔ IsUnit q := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · refine ⟨⟨u.val.toMul, u.neg.toMul, ?_, ?_⟩, congrArg Additive.toMul hu⟩
    · exact congrArg Additive.toMul u.val_neg
    · exact congrArg Additive.toMul u.neg_val
  · refine ⟨⟨Additive.ofMul u.val, Additive.ofMul u.inv, ?_, ?_⟩, congrArg Additive.ofMul hu⟩
    · exact congrArg Additive.ofMul u.val_inv
    · exact congrArg Additive.ofMul u.inv_val

private lemma isUnit_ofAdd_iff {Q : Type*} [AddMonoid Q] {q : Q} :
    IsUnit (Multiplicative.ofAdd q) ↔ IsAddUnit q := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · refine ⟨⟨u.val.toAdd, u.inv.toAdd, ?_, ?_⟩, congrArg Multiplicative.toAdd hu⟩
    · exact congrArg Multiplicative.toAdd u.val_inv
    · exact congrArg Multiplicative.toAdd u.inv_val
  · refine ⟨⟨Multiplicative.ofAdd u.val, Multiplicative.ofAdd u.neg, ?_, ?_⟩,
      congrArg Multiplicative.ofAdd hu⟩
    · exact congrArg Multiplicative.ofAdd u.val_neg
    · exact congrArg Multiplicative.ofAdd u.neg_val

/-- A multiplicative pre-logarithmic chart `α : Multiplicative P →* R` from an additive commutative
monoid `P` is *neat* (at the identity stratum) if `0 : P` is the only element mapping to a unit in
`R`, i.e., `IsUnit (α (Multiplicative.ofAdd p)) → p = 0` for all `p : P`. -/
def IsNeatChart (α : Multiplicative P →* R) : Prop :=
  ∀ ⦃p : P⦄, IsUnit (α (Multiplicative.ofAdd p)) → p = 0

/-- Definitional equality for `MonoidHom.IsNeatChart`. -/
theorem isNeatChart_def (α : Multiplicative P →* R) :
    α.IsNeatChart = ∀ ⦃p : P⦄, IsUnit (α (Multiplicative.ofAdd p)) → p = 0 :=
  rfl

/-- Unfolding characterization of `MonoidHom.IsNeatChart`. -/
@[grind =]
theorem isNeatChart_iff {α : Multiplicative P →* R} :
    α.IsNeatChart ↔ ∀ ⦃p : P⦄, IsUnit (α (Multiplicative.ofAdd p)) → p = 0 :=
  Iff.rfl

/-- On a neat chart `α : Multiplicative P →* R`, `α (Multiplicative.ofAdd p)` is a unit in `R` if
and only if `p = 0`. -/
theorem IsNeatChart.isUnit_iff_eq_zero {α : Multiplicative P →* R} (hα : α.IsNeatChart) (p : P) :
    IsUnit (α (Multiplicative.ofAdd p)) ↔ p = 0 :=
  ⟨fun hp ↦ hα hp, fun hp ↦ by rw [hp, ofAdd_zero, map_one]; exact isUnit_one⟩

/-- The domain `P` of any neat pre-logarithmic chart `α : Multiplicative P →* R` is sharp
(`AddMonoid.IsSharp P`). -/
theorem IsNeatChart.isSharp {α : Multiplicative P →* R} (hα : α.IsNeatChart) :
    AddMonoid.IsSharp P :=
  AddMonoid.isSharp_iff.mpr fun {_} hp ↦ hα ((isUnit_ofAdd_iff.mpr hp).map α)

/-- **Characteristic monoid of a neat chart**: if `α : Multiplicative P →* R` is a neat
pre-logarithmic chart, then composing `α.toLogification` with the sharpening map
`AddCommMonoid.toCharacteristic` yields a canonical additive isomorphism
`P ≃+ AddCommMonoid.CharacteristicMonoid (Additive α.Logification)`. -/
noncomputable def IsNeatChart.characteristicEquiv {α : Multiplicative P →* R}
    (hα : α.IsNeatChart) :
    P ≃+ AddCommMonoid.CharacteristicMonoid (Additive α.Logification) :=
  AddEquiv.ofBijective
    ((AddCommMonoid.toCharacteristic (Additive α.Logification)).comp
      α.toLogification.toAdditiveRight)
    (by
      constructor
      · intro p₁ p₂ h
        change AddCommMonoid.toCharacteristic (Additive α.Logification)
            (Additive.ofMul (α.toLogification (Multiplicative.ofAdd p₁))) =
          AddCommMonoid.toCharacteristic (Additive α.Logification)
            (Additive.ofMul (α.toLogification (Multiplicative.ofAdd p₂))) at h
        rw [AddCommMonoid.toCharacteristic_eq_iff] at h
        obtain ⟨u, hu⟩ := h
        have hu_mul : IsUnit u.val.toMul := by
          rw [← isAddUnit_ofMul_iff, ofMul_toMul]
          exact u.isAddUnit
        have hlog_u : IsUnit (α.logify u.val.toMul) := hu_mul.map α.logify
        let w : Rˣ := hlog_u.unit
        have hw : u.val.toMul = α.unitsToLogification w := by
          refine (isLogStructure_logify α).injOn_isUnit hlog_u ?_ ?_
          · rw [logify_unitsToLogification]
            exact w.isUnit
          · rw [logify_unitsToLogification, IsUnit.unit_spec]
        have hmul : α.toLogification (Multiplicative.ofAdd p₁) * u.val.toMul =
            α.toLogification (Multiplicative.ofAdd p₂) :=
          congrArg Additive.toMul hu
        rw [hw, toLogification_mul_unitsToLogification] at hmul
        change α.logifyCon.mk' (Multiplicative.ofAdd p₁, w) =
          α.logifyCon.mk' (Multiplicative.ofAdd p₂, 1) at hmul
        obtain ⟨h₁, h₂, hu₁, hu₂, hm, _⟩ := α.logifyCon.eq.mp hmul
        have hh₁ : h₁ = 1 := by
          rw [← ofAdd_toAdd h₁] at hu₁ ⊢
          rw [hα hu₁, ofAdd_zero]
        have hh₂ : h₂ = 1 := by
          rw [← ofAdd_toAdd h₂] at hu₂ ⊢
          rw [hα hu₂, ofAdd_zero]
        rw [hh₁, hh₂, mul_one, mul_one] at hm
        exact Multiplicative.ofAdd.injective hm
      · intro c
        obtain ⟨a, rfl⟩ := AddCommMonoid.toCharacteristic_surjective c
        obtain ⟨m, u, hmu⟩ := α.exists_rep_logification a.toMul
        refine ⟨m.toAdd, ?_⟩
        change AddCommMonoid.toCharacteristic (Additive α.Logification)
            (Additive.ofMul (α.toLogification (Multiplicative.ofAdd m.toAdd))) =
          AddCommMonoid.toCharacteristic (Additive α.Logification) a
        have hu_unit : IsUnit (α.unitsToLogification u) :=
          (Group.isUnit u).map α.unitsToLogification
        rw [ofAdd_toAdd, ← ofMul_toMul a, ← hmu, ofMul_mul, map_add,
          AddCommMonoid.toCharacteristic_eq_zero_iff.mpr (isAddUnit_ofMul_iff.mpr hu_unit),
          add_zero])

/-- Forward evaluation of `IsNeatChart.characteristicEquiv` sends `p : P` to the sharpening class of
`Additive.ofMul (α.toLogification (Multiplicative.ofAdd p))`. -/
@[simp, grind =]
theorem IsNeatChart.characteristicEquiv_apply {α : Multiplicative P →* R} (hα : α.IsNeatChart)
    (p : P) :
    hα.characteristicEquiv p =
      AddCommMonoid.toCharacteristic (Additive α.Logification)
        (Additive.ofMul (α.toLogification (Multiplicative.ofAdd p))) :=
  rfl

/-- Inverse evaluation of `IsNeatChart.characteristicEquiv` on the sharpening class of
`Additive.ofMul (α.toLogification (Multiplicative.ofAdd p))` recovers `p`. -/
@[simp, grind =]
theorem IsNeatChart.characteristicEquiv_symm_toCharacteristic {α : Multiplicative P →* R}
    (hα : α.IsNeatChart) (p : P) :
    hα.characteristicEquiv.symm
      (AddCommMonoid.toCharacteristic (Additive α.Logification)
        (Additive.ofMul (α.toLogification (Multiplicative.ofAdd p)))) = p :=
  hα.characteristicEquiv.symm_apply_apply p

/-- **All-units triviality criterion**: if a pre-logarithmic structure `α : M →* R` maps every
element of `M` to a unit in `R`, then every element of `α.Logification` is a unit and the additive
characteristic monoid `AddCommMonoid.CharacteristicMonoid (Additive α.Logification)` has at most
one element. -/
theorem subsingleton_characteristicMonoid_logification_of_forall_isUnit
    {α : M →* R} (h : ∀ m : M, IsUnit (α m)) :
    Subsingleton (AddCommMonoid.CharacteristicMonoid (Additive α.Logification)) := by
  refine Subsingleton.intro fun a b ↦ ?_
  have hzero : ∀ c : AddCommMonoid.CharacteristicMonoid (Additive α.Logification), c = 0 := by
    intro c
    obtain ⟨x, rfl⟩ := AddCommMonoid.toCharacteristic_surjective c
    obtain ⟨m, u, hmu⟩ := α.exists_rep_logification x.toMul
    rw [AddCommMonoid.toCharacteristic_eq_zero_iff, ← ofMul_toMul x, isAddUnit_ofMul_iff,
      ← hmu, ← (isLogStructure_logify α).isUnit_iff, map_mul, logify_toLogification,
      logify_unitsToLogification]
    exact (h m).mul u.isUnit
  exact (hzero a).trans (hzero b).symm

end NeatCharts

/-- **Non-tautology witness for `MonoidHom.IsNeatChart`**: for any nontrivial additive commutative
monoid `P` and commutative monoid `R`, the trivial homomorphism `1 : Multiplicative P →* R` is
**not** a neat chart because every nonzero `p : P` maps to the unit `1 : R`. -/
theorem not_isNeatChart_one {P R : Type*} [AddCommMonoid P] [Nontrivial P] [CommMonoid R] :
    ¬ (1 : Multiplicative P →* R).IsNeatChart := by
  intro h
  obtain ⟨p, hp⟩ := exists_ne (0 : P)
  exact hp (h (by simp))

end MonoidHom

namespace Polynomial

/-- The univariate monomial pre-logarithmic structure `Multiplicative ℕ →* Polynomial A` sending
`m ↦ X ^ Multiplicative.toAdd m` on the polynomial semiring `A[X]`. -/
noncomputable def monomialPreLog (A : Type*) [CommSemiring A] :
    Multiplicative ℕ →* Polynomial A where
  toFun m := Polynomial.X ^ Multiplicative.toAdd m
  map_one' := by simp
  map_mul' m₁ m₂ := by simp [pow_add]

/-- Definitional evaluation of `Polynomial.monomialPreLog`. -/
theorem monomialPreLog_def (A : Type*) [CommSemiring A] (m : Multiplicative ℕ) :
    monomialPreLog A m = Polynomial.X ^ Multiplicative.toAdd m :=
  rfl

/-- Evaluating `Polynomial.monomialPreLog A` at `Multiplicative.ofAdd n` produces `X ^ n`. -/
@[simp, grind =]
theorem monomialPreLog_apply (A : Type*) [CommSemiring A] (n : ℕ) :
    monomialPreLog A (Multiplicative.ofAdd n) = Polynomial.X ^ n :=
  rfl

/-- **Non-tautology witness for `MonoidHom.IsLogStructure`**: the monomial pre-logarithmic
homomorphism `Multiplicative ℕ →* Polynomial ℤ`, `n ↦ X ^ n`, is **not** a Kato logarithmic
structure on `ℤ[X]` because the unit `-1 ∈ ℤ[X]ˣ` has no monomial preimage `X ^ n`. -/
theorem not_isLogStructure_monomialPreLog_int :
    ¬ (monomialPreLog ℤ).IsLogStructure := by
  intro h
  obtain ⟨m, hm⟩ := h.exists_eq_unit (-1 : (Polynomial ℤ)ˣ)
  have hev : Polynomial.eval 1 (monomialPreLog ℤ m) = Polynomial.eval 1 (-1 : Polynomial ℤ) :=
    congrArg (Polynomial.eval 1) hm
  rw [monomialPreLog_def, Polynomial.eval_pow, Polynomial.eval_X, one_pow, Polynomial.eval_neg,
    Polynomial.eval_one] at hev
  omega

/-- Over any nontrivial commutative semiring `A`, the univariate monomial chart
`Polynomial.monomialPreLog A : Multiplicative ℕ →* Polynomial A` is neat. -/
theorem isNeatChart_monomialPreLog (A : Type*) [CommSemiring A] [Nontrivial A] :
    (monomialPreLog A).IsNeatChart := by
  intro n hu
  by_contra hn
  have hev_unit : IsUnit (Polynomial.eval 0 (monomialPreLog A (Multiplicative.ofAdd n))) :=
    hu.map (Polynomial.evalRingHom 0)
  rw [monomialPreLog_apply, Polynomial.eval_pow, Polynomial.eval_X, zero_pow hn] at hev_unit
  exact not_isUnit_zero hev_unit

end Polynomial
