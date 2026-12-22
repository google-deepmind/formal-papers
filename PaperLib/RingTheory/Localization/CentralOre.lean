module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.Ideal.Prime
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.OreLocalization.Ring

import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Ideal.Maps

/-!
# Central Submonoids, Left Ore Localizations, and Simultaneous Polynomial Lifting

Every multiplicative submonoid `S` contained in the center `Submonoid.center A` of a monoid `A`
satisfies the left Ore condition constructively (`OreLocalization.oreSetOfLeCenter`), with Ore
numerator `oreNum r s = r` and Ore denominator `oreDenom r s = s`. In particular, images of
submonoids along `algebraMap` from a commutative base semiring, images of submonoids of
`Subring.center A`, powers of central elements, and prime-ideal complements
`Subring.centerPrimeComplSubmonoid m` inside `Subring.center A` canonically carry left
`OreLocalization.OreSet` structures.

For arbitrary left Ore denominator inclusions `S₁ ≤ S₂` over a semiring `A`, the universal property
of Ore localization induces canonical factoring homomorphisms
`OreLocalization.submonoidLeRingHom : OreLocalization S₁ A →+* OreLocalization S₂ A` and
`OreLocalization.submonoidLePolyRingHom`. Specializing to a central element `s ∉ m` at a prime
ideal `m` of `Subring.center A` yields central away-to-prime factoring `A → A_s → A_m` together
with common central denominator clearing (`OreLocalization.exists_polynomial_map_eq_C_mul`) and
simultaneous lifting of finite families in `A_m[X]` to `A_s[X]`
(`OreLocalization.exists_center_notMem_away_poly_eq_family`), and injectivity under left
cancellativity (`OreLocalization.submonoidLeRingHom_injective`,
`OreLocalization.centerAwayToAtPrimeRingHom_injective`). Over the noncommutative matrix ring
`Matrix (Fin 2) (Fin 2) ℤ`, `Matrix.intRingEquivSubringCenterFinTwo` identifies the center with
scalar matrices, and at the prime ideal `2ℤ · I_2` and central element `3 • 1` both central Ore
localizations are nontrivial, noncommutative, and linked by an injective away-to-prime factoring
homomorphism.

## Main declarations
- `Submonoid.map_algebraMap_le_center`, `Submonoid.map_subringCenter_le_center`,
  `Submonoid.powers_le_center_of_mem_center`: central submonoid inclusion criteria via
  `Submonoid.center`.
- `Subring.centerPrimeComplSubmonoid`, `Subring.mem_centerPrimeComplSubmonoid_iff`,
  `Subring.powers_le_centerPrimeComplSubmonoid`, `Subring.centerPrimeComplSubmonoid_le_center`:
  the central prime-complement submonoid `Z(A) \ m ⊆ A`.
- `OreLocalization.oreSetOfLeCenter`, `OreLocalization.oreSetMapAlgebraMap`,
  `OreLocalization.oreSetMapSubringCenter`, `OreLocalization.oreSetPowersSubringCenter`,
  `OreLocalization.oreSetCenterPrimeComplSubmonoid`: canonical `OreLocalization.OreSet` structures
  on central submonoids.
- `OreLocalization.exists_polynomial_map_eq_C_mul`: common central denominator clearing for
  polynomials over a central Ore localization.
- `OreLocalization.submonoidLeRingHom`, `OreLocalization.submonoidLeRingHom_injective`,
  `OreLocalization.submonoidLePolyRingHom`, `OreLocalization.centerAwayToAtPrimeRingHom`,
  `OreLocalization.centerAwayToAtPrimeRingHom_injective`,
  `OreLocalization.centerAwayToAtPrimePolyRingHom`,
  `OreLocalization.exists_center_notMem_away_poly_eq_family`: Ore submonoid-inclusion homomorphisms,
  injectivity under left cancellativity, central factoring `A → A_s → A_m`, and simultaneous
  finite-family polynomial lifting.
- `Matrix.exists_mul_ne_comm_fin_two_int`, `Matrix.center_ne_top_fin_two_int`,
  `Matrix.mem_subringCenter_fin_two_int_iff`, `Matrix.intRingEquivSubringCenterFinTwo`,
  `Matrix.twoCenterIdealFinTwoInt`, `Matrix.threeCenterFinTwoInt`,
  `Matrix.threeCenterFinTwoInt_notMem_twoCenterIdeal`,
  `OreLocalization.nontrivial_powers_threeCenterFinTwoInt`,
  `OreLocalization.nontrivial_centerPrimeCompl_twoCenterIdealFinTwoInt`,
  `OreLocalization.exists_mul_ne_comm_powers_threeCenterFinTwoInt`,
  `OreLocalization.exists_mul_ne_comm_centerPrimeCompl_twoCenterIdealFinTwoInt`,
  `OreLocalization.centerAwayToAtPrimeRingHom_threeCenterFinTwoInt_injective`: concrete center
  isomorphism, nontriviality, noncommutativity, and injective away-to-prime factoring witnesses on
  `Matrix (Fin 2) (Fin 2) ℤ`.
-/

@[expose] public section

/-! ### Central submonoids and prime complements in `Subring.center` -/

namespace Submonoid

/-- In any algebra `A` over a commutative semiring `C`, the image of any submonoid `S` of `C`
under `algebraMap C A` is contained in `Submonoid.center A`. -/
theorem map_algebraMap_le_center {C A : Type*} [CommSemiring C] [Semiring A] [Algebra C A]
    (S : Submonoid C) :
    S.map (algebraMap C A).toMonoidHom ≤ Submonoid.center A := by
  rintro _ ⟨c, _, rfl⟩
  exact Submonoid.mem_center_iff.mpr fun a ↦ (Algebra.commutes c a).symm

/-- In any ring `A`, the image of any submonoid `S` of `Subring.center A` under the subtype
inclusion is contained in `Submonoid.center A`. -/
theorem map_subringCenter_le_center {A : Type*} [Ring A] (S : Submonoid (Subring.center A)) :
    S.map (Subring.center A).subtype.toMonoidHom ≤ Submonoid.center A := by
  rintro _ ⟨c, _, rfl⟩
  exact c.property

/-- In any monoid `A`, if `s ∈ Submonoid.center A`, then `Submonoid.powers s` is contained in
`Submonoid.center A`. -/
theorem powers_le_center_of_mem_center {A : Type*} [Monoid A] {s : A}
    (hs : s ∈ Submonoid.center A) :
    Submonoid.powers s ≤ Submonoid.center A :=
  Submonoid.powers_le.mpr hs

end Submonoid

namespace Subring

variable {A : Type*} [Ring A]

/-- The central multiplicative submonoid `Z(A) \ m ⊆ A` associated to a prime ideal `m` of
`Subring.center A`. -/
def centerPrimeComplSubmonoid (m : Ideal (Subring.center A)) [m.IsPrime] : Submonoid A :=
  m.primeCompl.map (Subring.center A).subtype.toMonoidHom

/-- Explicit `Submonoid.map` presentation of `Subring.centerPrimeComplSubmonoid`. -/
theorem centerPrimeComplSubmonoid_def (m : Ideal (Subring.center A)) [m.IsPrime] :
    centerPrimeComplSubmonoid m = m.primeCompl.map (Subring.center A).subtype.toMonoidHom :=
  rfl

/-- Membership characterization for `Subring.centerPrimeComplSubmonoid m`: an element `x : A`
belongs to `Z(A) \ m` if and only if it is the coercion of some `c : Subring.center A` with
`c ∉ m`. -/
@[grind =]
theorem mem_centerPrimeComplSubmonoid_iff (m : Ideal (Subring.center A)) [m.IsPrime] {x : A} :
    x ∈ centerPrimeComplSubmonoid m ↔ ∃ c : Subring.center A, c ∉ m ∧ (c : A) = x :=
  Submonoid.mem_map

/-- A central element `c : Subring.center A` belongs to `Subring.centerPrimeComplSubmonoid m` if
and only if `c ∉ m`. -/
@[grind =]
theorem coe_mem_centerPrimeComplSubmonoid_iff (m : Ideal (Subring.center A)) [m.IsPrime]
    {c : Subring.center A} :
    (c : A) ∈ centerPrimeComplSubmonoid m ↔ c ∉ m := by
  rw [mem_centerPrimeComplSubmonoid_iff]
  exact ⟨fun ⟨d, hd, hcd⟩ ↦ Subtype.ext hcd ▸ hd, fun hc ↦ ⟨c, hc, rfl⟩⟩

/-- If `s ∈ Subring.center A` satisfies `s ∉ m` for a prime ideal `m` of `Subring.center A`, then
`Submonoid.powers (s : A)` is contained in `Subring.centerPrimeComplSubmonoid m`. -/
theorem powers_le_centerPrimeComplSubmonoid {s : Subring.center A}
    {m : Ideal (Subring.center A)} [m.IsPrime] (hs : s ∉ m) :
    Submonoid.powers (s : A) ≤ centerPrimeComplSubmonoid m :=
  Submonoid.powers_le.mpr <| (coe_mem_centerPrimeComplSubmonoid_iff m).mpr hs

/-- For any prime ideal `m` of `Subring.center A`, `Subring.centerPrimeComplSubmonoid m` is
contained in `Submonoid.center A`. -/
theorem centerPrimeComplSubmonoid_le_center (m : Ideal (Subring.center A)) [m.IsPrime] :
    centerPrimeComplSubmonoid m ≤ Submonoid.center A :=
  Submonoid.map_subringCenter_le_center m.primeCompl

end Subring

/-! ### Left `OreSet` structures and common denominator clearing for central submonoids -/

namespace OreLocalization

/-- Constructive left `OreLocalization.OreSet` structure on any submonoid `S` contained in
`Submonoid.center A` of a monoid `A`. -/
@[instance_reducible]
def oreSetOfLeCenter {A : Type*} [Monoid A] {S : Submonoid A} (hS : S ≤ Submonoid.center A) :
    OreLocalization.OreSet S where
  ore_right_cancel r₁ r₂ s h :=
    ⟨s, by
      rw [← Submonoid.mem_center_iff.mp (hS s.property) r₁,
        ← Submonoid.mem_center_iff.mp (hS s.property) r₂, h]⟩
  oreNum r _ := r
  oreDenom _ s := s
  ore_eq r s := (Submonoid.mem_center_iff.mp (hS s.property) r).symm

/-- For the central left Ore structure `OreLocalization.oreSetOfLeCenter`, the Ore numerator
`oreNum r s` is simply `r`. -/
@[simp, grind =]
theorem oreSetOfLeCenter_oreNum {A : Type*} [Monoid A] {S : Submonoid A}
    (hS : S ≤ Submonoid.center A) (r : A) (s : S) :
    @OreLocalization.oreNum A _ S (oreSetOfLeCenter hS) r s = r :=
  rfl

/-- For the central left Ore structure `OreLocalization.oreSetOfLeCenter`, the Ore denominator
`oreDenom r s` is simply `s`. -/
@[simp, grind =]
theorem oreSetOfLeCenter_oreDenom {A : Type*} [Monoid A] {S : Submonoid A}
    (hS : S ≤ Submonoid.center A) (r : A) (s : S) :
    @OreLocalization.oreDenom A _ S (oreSetOfLeCenter hS) r s = s :=
  rfl

/-- Canonical left `OreLocalization.OreSet` structure on the image of any submonoid `S` of a
commutative semiring `C` under `algebraMap C A`. -/
@[instance_reducible]
def oreSetMapAlgebraMap {C A : Type*} [CommSemiring C] [Semiring A] [Algebra C A]
    (S : Submonoid C) :
    OreLocalization.OreSet (S.map (algebraMap C A).toMonoidHom) :=
  oreSetOfLeCenter (Submonoid.map_algebraMap_le_center S)

/-- Canonical left `OreLocalization.OreSet` structure on the image of any submonoid of
`Subring.center A` in a ring `A`. -/
@[instance_reducible]
def oreSetMapSubringCenter {A : Type*} [Ring A] (S : Submonoid (Subring.center A)) :
    OreLocalization.OreSet (S.map (Subring.center A).subtype.toMonoidHom) :=
  oreSetOfLeCenter (Submonoid.map_subringCenter_le_center S)

/-- Canonical left `OreLocalization.OreSet` structure on `Submonoid.powers (s : A)` for any central
element `s : Subring.center A`. -/
@[instance_reducible]
def oreSetPowersSubringCenter {A : Type*} [Ring A] (s : Subring.center A) :
    OreLocalization.OreSet (Submonoid.powers (s : A)) :=
  oreSetOfLeCenter (Submonoid.powers_le_center_of_mem_center s.property)

/-- Canonical left `OreLocalization.OreSet` structure on `Subring.centerPrimeComplSubmonoid m` at
any prime ideal `m` of `Subring.center A`. -/
@[instance_reducible]
def oreSetCenterPrimeComplSubmonoid {A : Type*} [Ring A] (m : Ideal (Subring.center A))
    [m.IsPrime] :
    OreLocalization.OreSet (Subring.centerPrimeComplSubmonoid m) :=
  oreSetOfLeCenter (Subring.centerPrimeComplSubmonoid_le_center m)

/-- Common central denominator clearing for polynomials over a central Ore localization: for any
semiring `A`, central left Ore submonoid `S ≤ Submonoid.center A`, and polynomial
`F : Polynomial (OreLocalization S A)`, there exist `u : S` and `f : Polynomial A` such that
`Polynomial.C (OreLocalization.numeratorRingHom (u : A)) * F =
Polynomial.map OreLocalization.numeratorRingHom f`. -/
theorem exists_polynomial_map_eq_C_mul {A : Type*} [Semiring A] {S : Submonoid A}
    [OreLocalization.OreSet S] (hS : S ≤ Submonoid.center A)
    (F : Polynomial (OreLocalization S A)) :
    ∃ (u : S) (f : Polynomial A),
      Polynomial.C (OreLocalization.numeratorRingHom (u : A)) * F =
        Polynomial.map (OreLocalization.numeratorRingHom (S := S)) f := by
  refine Polynomial.induction_on' F ?_ ?_
  · rintro p q ⟨u₁, f₁, hf₁⟩ ⟨u₂, f₂, hf₂⟩
    refine ⟨u₁ * u₂, Polynomial.C (u₂ : A) * f₁ + Polynomial.C (u₁ : A) * f₂, ?_⟩
    have hcomm : (u₁ : A) * (u₂ : A) = (u₂ : A) * (u₁ : A) :=
      (Submonoid.mem_center_iff.mp (hS u₁.property) (u₂ : A)).symm
    have hp : Polynomial.C (OreLocalization.numeratorRingHom ((u₁ * u₂ : S) : A)) * p =
        Polynomial.map (OreLocalization.numeratorRingHom (S := S))
          (Polynomial.C (u₂ : A) * f₁) := by
      rw [Submonoid.coe_mul, hcomm, map_mul, Polynomial.C_mul, mul_assoc, hf₁,
        Polynomial.map_mul, Polynomial.map_C]
    have hq : Polynomial.C (OreLocalization.numeratorRingHom ((u₁ * u₂ : S) : A)) * q =
        Polynomial.map (OreLocalization.numeratorRingHom (S := S))
          (Polynomial.C (u₁ : A) * f₂) := by
      rw [Submonoid.coe_mul, map_mul, Polynomial.C_mul, mul_assoc, hf₂,
        Polynomial.map_mul, Polynomial.map_C]
    rw [mul_add, hp, hq, ← Polynomial.map_add]
  · intro n x
    induction x using OreLocalization.ind with | _ r s =>
    refine ⟨s, Polynomial.monomial n r, ?_⟩
    rw [Polynomial.C_mul_monomial, Polynomial.map_monomial,
      OreLocalization.numeratorRingHom_apply, OreLocalization.mul_cancel,
      ← OreLocalization.numeratorRingHom_apply]

/-! ### Submonoid-inclusion homomorphisms and central away-to-prime factoring -/

section SubmonoidLe

variable {A : Type*} [Semiring A]

/-- Canonical ring homomorphism `OreLocalization S₁ A →+* OreLocalization S₂ A` between left Ore
localizations of a semiring `A` induced by an inclusion of Ore denominator submonoids `S₁ ≤ S₂`. -/
def submonoidLeRingHom {S₁ S₂ : Submonoid A} [OreLocalization.OreSet S₁]
    [OreLocalization.OreSet S₂] (hS : S₁ ≤ S₂) :
    OreLocalization S₁ A →+* OreLocalization S₂ A :=
  OreLocalization.universalHom (OreLocalization.numeratorRingHom (S := S₂))
    { toFun := fun s ↦ OreLocalization.numeratorUnit ⟨(s : A), hS s.property⟩
      map_one' := Units.ext (map_one (OreLocalization.numeratorRingHom (S := S₂)))
      map_mul' := fun x y ↦
        Units.ext (map_mul (OreLocalization.numeratorRingHom (S := S₂)) (x : A) (y : A)) }
    fun _ ↦ rfl

/-- Explicit `OreLocalization.universalHom` presentation of `OreLocalization.submonoidLeRingHom`. -/
theorem submonoidLeRingHom_def {S₁ S₂ : Submonoid A} [OreLocalization.OreSet S₁]
    [OreLocalization.OreSet S₂] (hS : S₁ ≤ S₂) :
    submonoidLeRingHom hS =
      OreLocalization.universalHom (OreLocalization.numeratorRingHom (S := S₂))
        { toFun := fun s ↦ OreLocalization.numeratorUnit ⟨(s : A), hS s.property⟩
          map_one' := Units.ext (map_one (OreLocalization.numeratorRingHom (S := S₂)))
          map_mul' := fun x y ↦
            Units.ext (map_mul (OreLocalization.numeratorRingHom (S := S₂)) (x : A) (y : A)) }
        fun _ ↦ rfl :=
  rfl

/-- `OreLocalization.submonoidLeRingHom` maps `OreLocalization.numeratorRingHom a` to
`OreLocalization.numeratorRingHom a`. -/
@[grind =]
theorem submonoidLeRingHom_numeratorRingHom {S₁ S₂ : Submonoid A} [OreLocalization.OreSet S₁]
    [OreLocalization.OreSet S₂] (hS : S₁ ≤ S₂) (a : A) :
    submonoidLeRingHom hS (OreLocalization.numeratorRingHom (S := S₁) a) =
      OreLocalization.numeratorRingHom (S := S₂) a :=
  OreLocalization.universalHom_commutes _ _ _

/-- Composing `OreLocalization.submonoidLeRingHom` with `OreLocalization.numeratorRingHom` on
`S₁` equals `OreLocalization.numeratorRingHom` on `S₂`. -/
@[simp, grind =]
theorem submonoidLeRingHom_comp_numeratorRingHom {S₁ S₂ : Submonoid A} [OreLocalization.OreSet S₁]
    [OreLocalization.OreSet S₂] (hS : S₁ ≤ S₂) :
    (submonoidLeRingHom hS).comp (OreLocalization.numeratorRingHom (S := S₁)) =
      OreLocalization.numeratorRingHom (S := S₂) :=
  RingHom.ext (submonoidLeRingHom_numeratorRingHom hS)

/-- `OreLocalization.submonoidLeRingHom` maps an Ore fraction `r /ₒ s` to `r /ₒ ⟨s, hS s.2⟩`. -/
@[simp, grind =]
theorem submonoidLeRingHom_oreDiv {S₁ S₂ : Submonoid A} [OreLocalization.OreSet S₁]
    [OreLocalization.OreSet S₂] (hS : S₁ ≤ S₂) (r : A) (s : S₁) :
    submonoidLeRingHom hS (r /ₒ s) = r /ₒ ⟨(s : A), hS s.property⟩ := by
  change (((OreLocalization.numeratorUnit (R := A) (S :=
    S₂) ⟨(s : A), hS s.property⟩)⁻¹ : Units _) :
      OreLocalization S₂ A) * OreLocalization.numeratorRingHom (S := S₂) r = _
  change ((1 : A) /ₒ (⟨(s : A), hS s.property⟩ : S₂)) * (r /ₒ (1 : S₂)) = _
  rw [OreLocalization.one_div_mul, one_mul]

/-- Uniqueness of `OreLocalization.submonoidLeRingHom` among ring homomorphisms commuting with
`OreLocalization.numeratorRingHom`. -/
theorem submonoidLeRingHom_unique {S₁ S₂ : Submonoid A} [OreLocalization.OreSet S₁]
    [OreLocalization.OreSet S₂] (hS : S₁ ≤ S₂)
    (φ : OreLocalization S₁ A →+* OreLocalization S₂ A)
    (hφ : ∀ a : A, φ (OreLocalization.numeratorRingHom (S := S₁) a) =
      OreLocalization.numeratorRingHom (S := S₂) a) :
    φ = submonoidLeRingHom hS :=
  OreLocalization.universalHom_unique _ _ _ φ hφ

/-- If `S₁ ≤ S₂` are left Ore denominator submonoids of a semiring `A` and every element of `S₂` is
left-cancellative on `A`, then `OreLocalization.submonoidLeRingHom` is injective. -/
theorem submonoidLeRingHom_injective {S₁ S₂ : Submonoid A} [OreLocalization.OreSet S₁]
    [OreLocalization.OreSet S₂] (hS : S₁ ≤ S₂)
    (hreg : ∀ t : S₂, ∀ a b : A, (t : A) * a = (t : A) * b → a = b) :
    Function.Injective (submonoidLeRingHom hS) := by
  intro x y hxy
  induction x using OreLocalization.ind with | _ r₁ s₁ =>
  induction y using OreLocalization.ind with | _ r₂ s₂ =>
  rw [submonoidLeRingHom_oreDiv, submonoidLeRingHom_oreDiv, OreLocalization.oreDiv_eq_iff] at hxy
  rcases hxy with ⟨u, v, hr, hs⟩
  simp only [Submonoid.smul_def, smul_eq_mul] at hr hs
  rcases OreLocalization.oreCondition (s₂ : A) s₁ with ⟨w, t, ht⟩
  rcases OreLocalization.oreCondition (t : A) u with ⟨p, q, hpq⟩
  have hps : p * v * (s₁ : A) = (q : A) * w * (s₁ : A) := by
    calc p * v * (s₁ : A)
        = p * (v * (s₁ : A)) := mul_assoc _ _ _
      _ = p * ((u : A) * (s₂ : A)) := by rw [← hs]
      _ = (p * (u : A)) * (s₂ : A) := (mul_assoc _ _ _).symm
      _ = ((q : A) * (t : A)) * (s₂ : A) := by rw [← hpq]
      _ = (q : A) * ((t : A) * (s₂ : A)) := mul_assoc _ _ _
      _ = (q : A) * (w * (s₁ : A)) := by rw [ht]
      _ = (q : A) * w * (s₁ : A) := (mul_assoc _ _ _).symm
  rcases OreLocalization.ore_right_cancel (p * v) ((q : A) * w) s₁ hps with ⟨z, hz⟩
  have hr' : (q : A) * ((t : A) * r₂) = (q : A) * (w * r₁) := by
    have hz_s2 : ((⟨(z : A), hS z.property⟩ : S₂) : A) * ((q : A) * ((t : A) * r₂)) =
        ((⟨(z : A), hS z.property⟩ : S₂) : A) * ((q : A) * (w * r₁)) := by
      calc (z : A) * ((q : A) * ((t : A) * r₂))
          = (z : A) * (((q : A) * (t : A)) * r₂) := by rw [mul_assoc (q : A)]
        _ = (z : A) * ((p * (u : A)) * r₂) := by rw [hpq]
        _ = (z : A) * (p * ((u : A) * r₂)) := by rw [mul_assoc p]
        _ = (z : A) * (p * (v * r₁)) := by rw [hr]
        _ = ((z : A) * (p * v)) * r₁ := by rw [← mul_assoc (p : A), ← mul_assoc]
        _ = ((z : A) * ((q : A) * w)) * r₁ := by rw [hz]
        _ = (z : A) * ((q : A) * (w * r₁)) := by rw [mul_assoc (z : A), mul_assoc (q : A)]
    exact hreg ⟨(z : A), hS z.property⟩ _ _ hz_s2
  have htr : (t : A) * r₂ = w * r₁ := hreg q _ _ hr'
  exact OreLocalization.oreDiv_eq_iff.mpr ⟨t, w, htr, ht⟩

/-- Polynomial ring homomorphism
`Polynomial (OreLocalization S₁ A) →+* Polynomial (OreLocalization S₂ A)` induced by `S₁ ≤ S₂`. -/
noncomputable def submonoidLePolyRingHom {S₁ S₂ : Submonoid A} [OreLocalization.OreSet S₁]
    [OreLocalization.OreSet S₂] (hS : S₁ ≤ S₂) :
    Polynomial (OreLocalization S₁ A) →+* Polynomial (OreLocalization S₂ A) :=
  Polynomial.mapRingHom (submonoidLeRingHom hS)

/-- Explicit `Polynomial.mapRingHom` presentation of `OreLocalization.submonoidLePolyRingHom`. -/
theorem submonoidLePolyRingHom_def {S₁ S₂ : Submonoid A} [OreLocalization.OreSet S₁]
    [OreLocalization.OreSet S₂] (hS : S₁ ≤ S₂) :
    submonoidLePolyRingHom (A := A) hS = Polynomial.mapRingHom (submonoidLeRingHom hS) :=
  rfl

/-- `OreLocalization.submonoidLePolyRingHom` fixes the indeterminate `Polynomial.X`. -/
@[simp, grind =]
theorem submonoidLePolyRingHom_X {S₁ S₂ : Submonoid A} [OreLocalization.OreSet S₁]
    [OreLocalization.OreSet S₂] (hS : S₁ ≤ S₂) :
    submonoidLePolyRingHom (A := A) hS Polynomial.X = Polynomial.X :=
  Polynomial.map_X (submonoidLeRingHom hS)

/-- `OreLocalization.submonoidLePolyRingHom` acts on constant polynomials `Polynomial.C x` by
`OreLocalization.submonoidLeRingHom`. -/
@[simp, grind =]
theorem submonoidLePolyRingHom_C {S₁ S₂ : Submonoid A} [OreLocalization.OreSet S₁]
    [OreLocalization.OreSet S₂] (hS : S₁ ≤ S₂) (x : OreLocalization S₁ A) :
    submonoidLePolyRingHom hS (Polynomial.C x) = Polynomial.C (submonoidLeRingHom hS x) :=
  Polynomial.map_C (submonoidLeRingHom hS)

/-- Composing `OreLocalization.submonoidLePolyRingHom` with `Polynomial.mapRingHom` of
`OreLocalization.numeratorRingHom` on `S₁` equals the map on `S₂`. -/
@[simp, grind =]
theorem submonoidLePolyRingHom_comp_mapRingHom {S₁ S₂ : Submonoid A} [OreLocalization.OreSet S₁]
    [OreLocalization.OreSet S₂] (hS : S₁ ≤ S₂) :
    (submonoidLePolyRingHom (A := A) hS).comp
        (Polynomial.mapRingHom (OreLocalization.numeratorRingHom (S := S₁))) =
      Polynomial.mapRingHom (OreLocalization.numeratorRingHom (S := S₂)) :=
  RingHom.ext fun _ ↦ by simp [submonoidLePolyRingHom_def]

end SubmonoidLe

section CenterAwayToAtPrime

variable {A : Type*} [Ring A]

/-- Canonical central Ore localization ring homomorphism `A_s →+* A_m` for an associative ring `A`,
central element `s : Subring.center A`, and prime ideal `m` of `Subring.center A` with `s ∉ m`. -/
def centerAwayToAtPrimeRingHom {s : Subring.center A} {m : Ideal (Subring.center A)} [m.IsPrime]
    (hs : s ∉ m) [OreLocalization.OreSet (Submonoid.powers (s : A))]
    [OreLocalization.OreSet (Subring.centerPrimeComplSubmonoid m)] :
    OreLocalization (Submonoid.powers (s : A)) A →+*
      OreLocalization (Subring.centerPrimeComplSubmonoid m) A :=
  submonoidLeRingHom (Subring.powers_le_centerPrimeComplSubmonoid hs)

/-- Explicit `submonoidLeRingHom` presentation of `OreLocalization.centerAwayToAtPrimeRingHom`. -/
theorem centerAwayToAtPrimeRingHom_def {s : Subring.center A} {m : Ideal (Subring.center A)}
    [m.IsPrime] (hs : s ∉ m) [OreLocalization.OreSet (Submonoid.powers (s : A))]
    [OreLocalization.OreSet (Subring.centerPrimeComplSubmonoid m)] :
    centerAwayToAtPrimeRingHom hs =
      submonoidLeRingHom (A := A) (Subring.powers_le_centerPrimeComplSubmonoid hs) :=
  rfl

/-- `OreLocalization.centerAwayToAtPrimeRingHom` commutes pointwise with
`OreLocalization.numeratorRingHom`, factoring `A → A_s → A_m`. -/
@[grind =]
theorem centerAwayToAtPrimeRingHom_numeratorRingHom {s : Subring.center A}
    {m : Ideal (Subring.center A)} [m.IsPrime] (hs : s ∉ m)
    [OreLocalization.OreSet (Submonoid.powers (s : A))]
    [OreLocalization.OreSet (Subring.centerPrimeComplSubmonoid m)] (a : A) :
    centerAwayToAtPrimeRingHom hs (OreLocalization.numeratorRingHom a) =
      OreLocalization.numeratorRingHom a :=
  submonoidLeRingHom_numeratorRingHom _ a

/-- Composing `OreLocalization.centerAwayToAtPrimeRingHom` with `OreLocalization.numeratorRingHom`
on `Submonoid.powers s` equals `OreLocalization.numeratorRingHom` on `Z(A) \ m`. -/
@[simp, grind =]
theorem centerAwayToAtPrimeRingHom_comp_numeratorRingHom {s : Subring.center A}
    {m : Ideal (Subring.center A)} [m.IsPrime] (hs : s ∉ m)
    [OreLocalization.OreSet (Submonoid.powers (s : A))]
    [OreLocalization.OreSet (Subring.centerPrimeComplSubmonoid m)] :
    (centerAwayToAtPrimeRingHom hs).comp
        (OreLocalization.numeratorRingHom (S := Submonoid.powers (s : A))) =
      OreLocalization.numeratorRingHom (S := Subring.centerPrimeComplSubmonoid m) :=
  submonoidLeRingHom_comp_numeratorRingHom _

/-- If `s ∈ Z(A) \ m` at a prime ideal `m` of `Subring.center A` and every element of
`Subring.centerPrimeComplSubmonoid m` is left-cancellative on `A`, then
`OreLocalization.centerAwayToAtPrimeRingHom` is injective. -/
theorem centerAwayToAtPrimeRingHom_injective {s : Subring.center A}
    {m : Ideal (Subring.center A)} [m.IsPrime] (hs : s ∉ m)
    [OreLocalization.OreSet (Submonoid.powers (s : A))]
    [OreLocalization.OreSet (Subring.centerPrimeComplSubmonoid m)]
    (hreg : ∀ t : Subring.centerPrimeComplSubmonoid m, ∀ a b : A,
      (t : A) * a = (t : A) * b → a = b) :
    Function.Injective (centerAwayToAtPrimeRingHom hs) :=
  submonoidLeRingHom_injective (Subring.powers_le_centerPrimeComplSubmonoid hs) hreg

/-- Canonical polynomial central Ore localization ring homomorphism `A_s[X] →+* A_m[X]` when
`s ∈ Z(A) \ m`. -/
noncomputable def centerAwayToAtPrimePolyRingHom {s : Subring.center A}
    {m : Ideal (Subring.center A)} [m.IsPrime] (hs : s ∉ m)
    [OreLocalization.OreSet (Submonoid.powers (s : A))]
    [OreLocalization.OreSet (Subring.centerPrimeComplSubmonoid m)] :
    Polynomial (OreLocalization (Submonoid.powers (s : A)) A) →+*
      Polynomial (OreLocalization (Subring.centerPrimeComplSubmonoid m) A) :=
  submonoidLePolyRingHom (Subring.powers_le_centerPrimeComplSubmonoid hs)

/-- Explicit `submonoidLePolyRingHom` presentation of
`OreLocalization.centerAwayToAtPrimePolyRingHom`. -/
theorem centerAwayToAtPrimePolyRingHom_def {s : Subring.center A} {m : Ideal (Subring.center A)}
    [m.IsPrime] (hs : s ∉ m) [OreLocalization.OreSet (Submonoid.powers (s : A))]
    [OreLocalization.OreSet (Subring.centerPrimeComplSubmonoid m)] :
    centerAwayToAtPrimePolyRingHom hs =
      submonoidLePolyRingHom (A := A) (Subring.powers_le_centerPrimeComplSubmonoid hs) :=
  rfl

/-- `OreLocalization.centerAwayToAtPrimePolyRingHom` fixes the indeterminate `Polynomial.X`. -/
@[simp, grind =]
theorem centerAwayToAtPrimePolyRingHom_X {s : Subring.center A} {m : Ideal (Subring.center A)}
    [m.IsPrime] (hs : s ∉ m) [OreLocalization.OreSet (Submonoid.powers (s : A))]
    [OreLocalization.OreSet (Subring.centerPrimeComplSubmonoid m)] :
    centerAwayToAtPrimePolyRingHom hs Polynomial.X = Polynomial.X :=
  submonoidLePolyRingHom_X _

/-- `OreLocalization.centerAwayToAtPrimePolyRingHom` acts on constant polynomials `Polynomial.C x`
by `OreLocalization.centerAwayToAtPrimeRingHom`. -/
@[simp, grind =]
theorem centerAwayToAtPrimePolyRingHom_C {s : Subring.center A} {m : Ideal (Subring.center A)}
    [m.IsPrime] (hs : s ∉ m) [OreLocalization.OreSet (Submonoid.powers (s : A))]
    [OreLocalization.OreSet (Subring.centerPrimeComplSubmonoid m)]
    (x : OreLocalization (Submonoid.powers (s : A)) A) :
    centerAwayToAtPrimePolyRingHom hs (Polynomial.C x) =
      Polynomial.C (centerAwayToAtPrimeRingHom hs x) :=
  submonoidLePolyRingHom_C _ x

/-- Composing `OreLocalization.centerAwayToAtPrimePolyRingHom` with `Polynomial.mapRingHom` of
`OreLocalization.numeratorRingHom` on `Submonoid.powers s` equals the map on `Z(A) \ m`. -/
@[simp, grind =]
theorem centerAwayToAtPrimePolyRingHom_comp_mapRingHom {s : Subring.center A}
    {m : Ideal (Subring.center A)} [m.IsPrime] (hs : s ∉ m)
    [OreLocalization.OreSet (Submonoid.powers (s : A))]
    [OreLocalization.OreSet (Subring.centerPrimeComplSubmonoid m)] :
    (centerAwayToAtPrimePolyRingHom hs).comp
        (Polynomial.mapRingHom
          (OreLocalization.numeratorRingHom (S := Submonoid.powers (s : A)))) =
      Polynomial.mapRingHom
        (OreLocalization.numeratorRingHom (S := Subring.centerPrimeComplSubmonoid m)) :=
  submonoidLePolyRingHom_comp_mapRingHom _

/-- Simultaneous polynomial lifting from `A_m[X]` to `A_s[X]`: for any associative ring `A`, prime
(in particular maximal) ideal `m` of `Subring.center A`, and finite family `F : ι → A_m[X]`, there
exists a single central element `s ∈ Z(A) \ m` such that every `F i` lifts along
`OreLocalization.centerAwayToAtPrimePolyRingHom` to `A_s[X]`. -/
theorem exists_center_notMem_away_poly_eq_family {ι : Type*} [Finite ι]
    (m : Ideal (Subring.center A)) [m.IsPrime]
    [OreLocalization.OreSet (Subring.centerPrimeComplSubmonoid m)]
    (F : ι → Polynomial (OreLocalization (Subring.centerPrimeComplSubmonoid m) A)) :
    ∃ (s : Subring.center A) (hs : s ∉ m),
      ∀ [OreLocalization.OreSet (Submonoid.powers (s : A))],
        ∃ G : ι → Polynomial (OreLocalization (Submonoid.powers (s : A)) A),
          ∀ i, centerAwayToAtPrimePolyRingHom hs (G i) = F i := by
  cases nonempty_fintype ι
  have hcent := Subring.centerPrimeComplSubmonoid_le_center m
  have hex : ∀ i : ι, ∃ (c : Subring.center A) (_ : c ∉ m) (f : Polynomial A),
      Polynomial.C (OreLocalization.numeratorRingHom
        (S := Subring.centerPrimeComplSubmonoid m) (c : A)) * F i =
      Polynomial.map (OreLocalization.numeratorRingHom
        (S := Subring.centerPrimeComplSubmonoid m)) f := by
    intro i
    obtain ⟨u, f, hf⟩ := exists_polynomial_map_eq_C_mul hcent (F i)
    rcases (Subring.mem_centerPrimeComplSubmonoid_iff m).mp u.property with ⟨c, hcm, hcu⟩
    rw [← hcu] at hf
    exact ⟨c, hcm, f, hf⟩
  choose c hc f hf using hex
  let s : Subring.center A := ∏ i : ι, c i
  have hsm : s ∉ m := m.primeCompl.prod_mem fun i _ ↦ hc i
  refine ⟨s, hsm, fun {_} ↦ ?_⟩
  classical
  let d : ι → Subring.center A := fun i ↦ ∏ j ∈ Finset.univ.erase i, c j
  have hcd : ∀ i : ι, (s : A) = (d i : A) * (c i : A) := by
    intro i
    have hprod : s = d i * c i :=
      (Finset.mul_prod_erase Finset.univ c (Finset.mem_univ i)).symm.trans (mul_comm (c i) (d i))
    exact congrArg Subtype.val hprod
  let s_pow : Submonoid.powers (s : A) := ⟨(s : A), 1, pow_one (s : A)⟩
  let G : ι → Polynomial (OreLocalization (Submonoid.powers (s : A)) A) := fun i ↦
    Polynomial.C ((1 : A) /ₒ s_pow) *
      Polynomial.map (OreLocalization.numeratorRingHom (S := Submonoid.powers (s : A)))
        (Polynomial.C (d i : A) * f i)
  refine ⟨G, fun i ↦ ?_⟩
  let s_m : Subring.centerPrimeComplSubmonoid m :=
    ⟨(s : A), (Subring.coe_mem_centerPrimeComplSubmonoid_iff m).mpr hsm⟩
  have hunit_s : IsUnit (Polynomial.C
      (OreLocalization.numeratorRingHom (S := Subring.centerPrimeComplSubmonoid m) (s : A))) :=
    (OreLocalization.numeratorUnit s_m).isUnit.map Polynomial.C
  refine hunit_s.mul_right_inj.mp ?_
  have hmapG : centerAwayToAtPrimePolyRingHom hsm (G i) =
      Polynomial.C ((1 : A) /ₒ s_m) *
        Polynomial.map
          (OreLocalization.numeratorRingHom (S := Subring.centerPrimeComplSubmonoid m))
          (Polynomial.C (d i : A) * f i) := by
    simp only [G, centerAwayToAtPrimePolyRingHom_def, submonoidLePolyRingHom_def,
      Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C,
      submonoidLeRingHom_oreDiv, submonoidLeRingHom_numeratorRingHom,
      Polynomial.map_map, submonoidLeRingHom_comp_numeratorRingHom]
    rfl
  have hs_eq : (s : A) = (s_m : A) := rfl
  rw [hmapG, ← mul_assoc, ← Polynomial.C_mul]
  conv_lhs =>
    rw [hs_eq, OreLocalization.numeratorRingHom_apply, OreLocalization.mul_cancel,
      ← OreLocalization.numeratorRingHom_apply, map_one]
  rw [Polynomial.C_1, one_mul, Polynomial.map_mul, Polynomial.map_C, hcd i, map_mul,
    Polynomial.C_mul, mul_assoc, hf i]

end CenterAwayToAtPrime

end OreLocalization

/-! ### Concrete noncommutative central Ore localization witnesses on `Matrix (Fin 2) (Fin 2) ℤ` -/

/-- Noncommutativity witness: `Matrix (Fin 2) (Fin 2) ℤ` contains noncommuting matrices. -/
theorem Matrix.exists_mul_ne_comm_fin_two_int :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℤ, X * Y ≠ Y * X := by
  let X : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let Y : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨X, Y, fun h ↦ ?_⟩
  have h00 : (X * Y) 0 0 = (Y * X) 0 0 := congrArg (fun M ↦ M 0 0) h
  simp [X, Y, Matrix.mul_apply] at h00

/-- Non-tautology witness: `Submonoid.center (Matrix (Fin 2) (Fin 2) ℤ)` is a proper submonoid. -/
theorem Matrix.center_ne_top_fin_two_int :
    Submonoid.center (Matrix (Fin 2) (Fin 2) ℤ) ≠ ⊤ := by
  intro htop
  obtain ⟨X, Y, hXY⟩ := Matrix.exists_mul_ne_comm_fin_two_int
  have hX : X ∈ Submonoid.center (Matrix (Fin 2) (Fin 2) ℤ) := htop ▸ Submonoid.mem_top X
  exact hXY (Submonoid.mem_center_iff.mp hX Y).symm

/-- The scalar matrix `2 • 1` belongs to `Subring.center (Matrix (Fin 2) (Fin 2) ℤ)`. -/
theorem Matrix.two_smul_one_mem_subringCenter_fin_two_int :
    2 • (1 : Matrix (Fin 2) (Fin 2) ℤ) ∈ Subring.center (Matrix (Fin 2) (Fin 2) ℤ) :=
  Subring.mem_center_iff.mpr fun M ↦ by rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-- The powers of `2 • (1 : Matrix (Fin 2) (Fin 2) ℤ)` form a central submonoid of
`Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem Matrix.powers_two_smul_one_le_center_fin_two_int :
    Submonoid.powers (2 • (1 : Matrix (Fin 2) (Fin 2) ℤ)) ≤
      Submonoid.center (Matrix (Fin 2) (Fin 2) ℤ) :=
  Submonoid.powers_le_center_of_mem_center Matrix.two_smul_one_mem_subringCenter_fin_two_int

namespace OreLocalization

/-- Canonical central `OreLocalization.OreSet` instance on the powers of
`2 • (1 : Matrix (Fin 2) (Fin 2) ℤ)`. -/
scoped instance instOreSetPowersTwoSmulOneMatrixFinTwoInt :
    OreLocalization.OreSet (Submonoid.powers (2 • (1 : Matrix (Fin 2) (Fin 2) ℤ))) :=
  OreLocalization.oreSetPowersSubringCenter
    ⟨2 • 1, Matrix.two_smul_one_mem_subringCenter_fin_two_int⟩

end OreLocalization

section MatrixWitnesses

open scoped OreLocalization

/-- Concrete `Nontrivial` witness: localizing the noncommutative ring `Matrix (Fin 2) (Fin 2) ℤ` at
the central Ore submonoid `Submonoid.powers (2 • 1)` produces a nontrivial ring. -/
theorem OreLocalization.nontrivial_powers_two_smul_one_matrix_fin_two_int :
    Nontrivial
      (OreLocalization (Submonoid.powers (2 • (1 : Matrix (Fin 2) (Fin 2) ℤ)))
        (Matrix (Fin 2) (Fin 2) ℤ)) := by
  refine OreLocalization.nontrivial_iff.mpr ?_
  rintro ⟨n, hn⟩
  dsimp only at hn
  rw [smul_pow, one_pow] at hn
  have h00 : (((2 ^ n) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) 0 0) = 0 :=
    congrArg (fun M ↦ M 0 0) hn
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, nsmul_eq_mul, mul_one] at h00
  exact pow_ne_zero n (by decide : (2 : ℤ) ≠ 0) (by exact_mod_cast h00)

/-- Noncommutativity witness in the central Ore localization of `Matrix (Fin 2) (Fin 2) ℤ` at
`Submonoid.powers (2 • 1)`. -/
theorem OreLocalization.exists_mul_ne_comm_powers_two_smul_one_matrix_fin_two_int :
    ∃ x y :
      OreLocalization (Submonoid.powers (2 • (1 : Matrix (Fin 2) (Fin 2) ℤ)))
        (Matrix (Fin 2) (Fin 2) ℤ),
      x * y ≠ y * x := by
  have hreg : Submonoid.powers (2 • (1 : Matrix (Fin 2) (Fin 2) ℤ)) ≤
      nonZeroDivisorsLeft (Matrix (Fin 2) (Fin 2) ℤ) := by
    rintro _ ⟨n, rfl⟩ Z hZ
    dsimp only at hZ
    rw [smul_pow, one_pow, smul_mul_assoc, one_mul] at hZ
    ext i j
    have hij : ((2 ^ n) • Z) i j = 0 := congrArg (fun M ↦ M i j) hZ
    simp only [Matrix.smul_apply, nsmul_eq_mul, mul_eq_zero] at hij
    rcases hij with h2 | hZij
    · exact False.elim (pow_ne_zero n (by decide : (2 : ℤ) ≠ 0) (by exact_mod_cast h2))
    · exact hZij
  have hinj := OreLocalization.numeratorHom_inj hreg
  obtain ⟨X, Y, hXY⟩ := Matrix.exists_mul_ne_comm_fin_two_int
  refine ⟨OreLocalization.numeratorRingHom X, OreLocalization.numeratorRingHom Y, ?_⟩
  rw [← map_mul, ← map_mul]
  exact fun h ↦ hXY (hinj h)

/-- Any integer scalar matrix `n • 1` belongs to `Subring.center (Matrix (Fin 2) (Fin 2) ℤ)`. -/
theorem Matrix.smul_one_mem_subringCenter_fin_two_int (n : ℤ) :
    n • (1 : Matrix (Fin 2) (Fin 2) ℤ) ∈ Subring.center (Matrix (Fin 2) (Fin 2) ℤ) :=
  Subring.mem_center_iff.mpr fun M ↦ by
    rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-- Scalar-matrix characterization of `Subring.center (Matrix (Fin 2) (Fin 2) ℤ)`: a `2 × 2`
integer matrix `M` is central if and only if `M = (M 0 0) • 1`. -/
theorem Matrix.mem_subringCenter_fin_two_int_iff {M : Matrix (Fin 2) (Fin 2) ℤ} :
    M ∈ Subring.center (Matrix (Fin 2) (Fin 2) ℤ) ↔ M = M 0 0 • 1 := by
  refine ⟨fun hM ↦ ?_, fun hM ↦ hM ▸ Matrix.smul_one_mem_subringCenter_fin_two_int (M 0 0)⟩
  have hcomm : ∀ i j : Fin 2, Commute (Matrix.single i j (1 : ℤ)) M :=
    fun i j ↦ Subring.mem_center_iff.mp hM (Matrix.single i j 1)
  rcases Matrix.mem_range_scalar_iff_commute_single'.mpr hcomm with ⟨r, rfl⟩
  rw [Matrix.scalar_apply]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- Canonical ring isomorphism `ℤ ≃+* Subring.center (Matrix (Fin 2) (Fin 2) ℤ)` sending `n : ℤ`
to the scalar matrix `n • 1` and a central matrix `M` to its `(0, 0)` entry. -/
def Matrix.intRingEquivSubringCenterFinTwo :
    ℤ ≃+* Subring.center (Matrix (Fin 2) (Fin 2) ℤ) where
  toFun n := ⟨n • 1, Matrix.smul_one_mem_subringCenter_fin_two_int n⟩
  invFun M := M.val 0 0
  left_inv n := by simp
  right_inv M := Subtype.ext (Matrix.mem_subringCenter_fin_two_int_iff.mp M.property).symm
  map_mul' m n := Subtype.ext (by simp [mul_smul])
  map_add' m n := Subtype.ext (add_smul m n (1 : Matrix (Fin 2) (Fin 2) ℤ))

/-- Forward evaluation of `Matrix.intRingEquivSubringCenterFinTwo` sends `n : ℤ` to the central
scalar matrix `⟨n • 1, _⟩`. -/
@[simp, grind =]
theorem Matrix.intRingEquivSubringCenterFinTwo_apply (n : ℤ) :
    Matrix.intRingEquivSubringCenterFinTwo n =
      ⟨n • 1, Matrix.smul_one_mem_subringCenter_fin_two_int n⟩ :=
  rfl

/-- Underlying matrix of `Matrix.intRingEquivSubringCenterFinTwo n` is `n • 1`. -/
@[simp, grind =]
theorem Matrix.coe_intRingEquivSubringCenterFinTwo_apply (n : ℤ) :
    (Matrix.intRingEquivSubringCenterFinTwo n : Matrix (Fin 2) (Fin 2) ℤ) = n • 1 :=
  rfl

/-- Inverse evaluation of `Matrix.intRingEquivSubringCenterFinTwo` extracts the `(0, 0)` entry. -/
@[simp, grind =]
theorem Matrix.intRingEquivSubringCenterFinTwo_symm_apply
    (M : Subring.center (Matrix (Fin 2) (Fin 2) ℤ)) :
    Matrix.intRingEquivSubringCenterFinTwo.symm M = M.val 0 0 :=
  rfl

/-- The prime ideal `2ℤ · I_2` inside `Subring.center (Matrix (Fin 2) (Fin 2) ℤ)`. -/
def Matrix.twoCenterIdealFinTwoInt :
    Ideal (Subring.center (Matrix (Fin 2) (Fin 2) ℤ)) :=
  Ideal.span ({Matrix.intRingEquivSubringCenterFinTwo 2} :
    Set (Subring.center (Matrix (Fin 2) (Fin 2) ℤ)))

/-- Explicit `Ideal.span` presentation of `Matrix.twoCenterIdealFinTwoInt`. -/
theorem Matrix.twoCenterIdealFinTwoInt_def :
    Matrix.twoCenterIdealFinTwoInt =
      Ideal.span ({Matrix.intRingEquivSubringCenterFinTwo 2} :
        Set (Subring.center (Matrix (Fin 2) (Fin 2) ℤ))) :=
  rfl

/-- A central matrix `M : Subring.center (Matrix (Fin 2) (Fin 2) ℤ)` belongs to
`Matrix.twoCenterIdealFinTwoInt` if and only if `2 ∣ M.1 0 0`. -/
@[simp, grind =]
theorem Matrix.mem_twoCenterIdealFinTwoInt_iff
    {M : Subring.center (Matrix (Fin 2) (Fin 2) ℤ)} :
    M ∈ Matrix.twoCenterIdealFinTwoInt ↔ 2 ∣ M.val 0 0 := by
  rw [Matrix.twoCenterIdealFinTwoInt, Ideal.mem_span_singleton]
  refine ⟨?_, fun ⟨c, hc⟩ ↦ ⟨Matrix.intRingEquivSubringCenterFinTwo c, ?_⟩⟩
  · rintro ⟨c, hM⟩
    have hsymm := congrArg Matrix.intRingEquivSubringCenterFinTwo.symm hM
    rw [map_mul, RingEquiv.symm_apply_apply] at hsymm
    exact ⟨c.val 0 0, hsymm⟩
  · apply Matrix.intRingEquivSubringCenterFinTwo.symm.injective
    rw [map_mul, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
    exact hc

namespace Matrix

/-- Primality of `Matrix.twoCenterIdealFinTwoInt` inside
`Subring.center (Matrix (Fin 2) (Fin 2) ℤ)`, transported along
`Matrix.intRingEquivSubringCenterFinTwo` from `Ideal.span {(2 : ℤ)}`. -/
scoped instance instIsPrimeTwoCenterIdealFinTwoInt :
    Matrix.twoCenterIdealFinTwoInt.IsPrime := by
  have h2 : (Ideal.span ({(2 : ℤ)} : Set ℤ)).IsPrime :=
    (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr
      (Nat.prime_iff_prime_int.mp Nat.prime_two)
  have hmap : Ideal.map Matrix.intRingEquivSubringCenterFinTwo (Ideal.span ({(2 : ℤ)} : Set ℤ)) =
      Matrix.twoCenterIdealFinTwoInt := by
    rw [Matrix.twoCenterIdealFinTwoInt, Ideal.map_span, Set.image_singleton]; rfl
  rw [← hmap]
  exact Ideal.map_isPrime_of_equiv Matrix.intRingEquivSubringCenterFinTwo

end Matrix

open scoped Matrix

/-- `Matrix.twoCenterIdealFinTwoInt` is a proper ideal of
`Subring.center (Matrix (Fin 2) (Fin 2) ℤ)`. -/
theorem Matrix.twoCenterIdealFinTwoInt_ne_top :
    Matrix.twoCenterIdealFinTwoInt ≠ ⊤ :=
  Ideal.IsPrime.ne_top inferInstance

/-- The central scalar matrix `3 • 1` in `Subring.center (Matrix (Fin 2) (Fin 2) ℤ)`. -/
def Matrix.threeCenterFinTwoInt : Subring.center (Matrix (Fin 2) (Fin 2) ℤ) :=
  Matrix.intRingEquivSubringCenterFinTwo 3

/-- Explicit presentation of `Matrix.threeCenterFinTwoInt` via
`Matrix.intRingEquivSubringCenterFinTwo`. -/
theorem Matrix.threeCenterFinTwoInt_def :
    Matrix.threeCenterFinTwoInt = Matrix.intRingEquivSubringCenterFinTwo 3 :=
  rfl

/-- Underlying matrix of `Matrix.threeCenterFinTwoInt` is `3 • 1`. -/
@[simp, grind =]
theorem Matrix.coe_threeCenterFinTwoInt :
    (Matrix.threeCenterFinTwoInt : Matrix (Fin 2) (Fin 2) ℤ) = 3 • 1 :=
  rfl

/-- The central scalar matrix `3 • 1` does not belong to `Matrix.twoCenterIdealFinTwoInt`. -/
theorem Matrix.threeCenterFinTwoInt_notMem_twoCenterIdeal :
    Matrix.threeCenterFinTwoInt ∉ Matrix.twoCenterIdealFinTwoInt := by
  rw [Matrix.mem_twoCenterIdealFinTwoInt_iff]
  change ¬ ((2 : ℤ) ∣ 3)
  omega

namespace OreLocalization

/-- Canonical central `OreLocalization.OreSet` instance on the powers of `3 • 1` in
`Matrix (Fin 2) (Fin 2) ℤ`. -/
scoped instance instOreSetPowersThreeCenterFinTwoInt :
    OreLocalization.OreSet
      (Submonoid.powers (Matrix.threeCenterFinTwoInt : Matrix (Fin 2) (Fin 2) ℤ)) :=
  OreLocalization.oreSetPowersSubringCenter Matrix.threeCenterFinTwoInt

/-- Canonical central `OreLocalization.OreSet` instance on
`Subring.centerPrimeComplSubmonoid Matrix.twoCenterIdealFinTwoInt` in
`Matrix (Fin 2) (Fin 2) ℤ`. -/
scoped instance instOreSetCenterPrimeComplTwoCenterIdealFinTwoInt :
    OreLocalization.OreSet
      (Subring.centerPrimeComplSubmonoid Matrix.twoCenterIdealFinTwoInt) :=
  OreLocalization.oreSetCenterPrimeComplSubmonoid Matrix.twoCenterIdealFinTwoInt

end OreLocalization

/-- Every nonzero integer scalar matrix `k • 1` (`k ≠ 0`) is a left non-zero-divisor in
`Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem Matrix.smul_one_mem_nonZeroDivisorsLeft_fin_two_int {k : ℤ} (hk : k ≠ 0) :
    k • (1 : Matrix (Fin 2) (Fin 2) ℤ) ∈ nonZeroDivisorsLeft (Matrix (Fin 2) (Fin 2) ℤ) := by
  intro Z hZ
  rw [smul_mul_assoc, one_mul] at hZ
  ext i j
  have hij : (k • Z) i j = 0 := congrArg (fun M ↦ M i j) hZ
  simp only [Matrix.smul_apply, zsmul_eq_mul, mul_eq_zero] at hij
  exact hij.resolve_left hk

/-- Every element of `Subring.centerPrimeComplSubmonoid Matrix.twoCenterIdealFinTwoInt` is a left
non-zero-divisor in `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem Matrix.centerPrimeCompl_twoCenterIdeal_le_nonZeroDivisorsLeft_fin_two_int :
    Subring.centerPrimeComplSubmonoid Matrix.twoCenterIdealFinTwoInt ≤
      nonZeroDivisorsLeft (Matrix (Fin 2) (Fin 2) ℤ) := by
  rintro _ ⟨c, hcm, rfl⟩
  have hc0 : c.val 0 0 ≠ 0 := fun h0 ↦
    hcm (Matrix.mem_twoCenterIdealFinTwoInt_iff.mpr ⟨0, by rw [h0, mul_zero]⟩)
  change (c : Matrix (Fin 2) (Fin 2) ℤ) ∈ nonZeroDivisorsLeft (Matrix (Fin 2) (Fin 2) ℤ)
  rw [Matrix.mem_subringCenter_fin_two_int_iff.mp c.property]
  exact Matrix.smul_one_mem_nonZeroDivisorsLeft_fin_two_int hc0

/-- Every power of `3 • 1` is a left non-zero-divisor in `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem Matrix.powers_threeCenter_le_nonZeroDivisorsLeft_fin_two_int :
    Submonoid.powers (Matrix.threeCenterFinTwoInt : Matrix (Fin 2) (Fin 2) ℤ) ≤
      nonZeroDivisorsLeft (Matrix (Fin 2) (Fin 2) ℤ) :=
  (Subring.powers_le_centerPrimeComplSubmonoid
    Matrix.threeCenterFinTwoInt_notMem_twoCenterIdeal).trans
    Matrix.centerPrimeCompl_twoCenterIdeal_le_nonZeroDivisorsLeft_fin_two_int

/-- Concrete `Nontrivial` witness for the principal central Ore localization `A_s` of
`Matrix (Fin 2) (Fin 2) ℤ` at `s = 3 • 1`. -/
theorem OreLocalization.nontrivial_powers_threeCenterFinTwoInt :
    Nontrivial
      (OreLocalization (Submonoid.powers (Matrix.threeCenterFinTwoInt : Matrix (Fin 2) (Fin 2) ℤ))
        (Matrix (Fin 2) (Fin 2) ℤ)) :=
  OreLocalization.nontrivial_iff.mpr fun h0 ↦
    zero_notMem_nonZeroDivisorsLeft
      (Matrix.powers_threeCenter_le_nonZeroDivisorsLeft_fin_two_int h0)

/-- Concrete `Nontrivial` witness for the central prime Ore localization `A_m` of
`Matrix (Fin 2) (Fin 2) ℤ` at `m = Matrix.twoCenterIdealFinTwoInt`. -/
theorem OreLocalization.nontrivial_centerPrimeCompl_twoCenterIdealFinTwoInt :
    Nontrivial
      (OreLocalization (Subring.centerPrimeComplSubmonoid Matrix.twoCenterIdealFinTwoInt)
        (Matrix (Fin 2) (Fin 2) ℤ)) :=
  OreLocalization.nontrivial_iff.mpr fun h0 ↦
    zero_notMem_nonZeroDivisorsLeft
      (Matrix.centerPrimeCompl_twoCenterIdeal_le_nonZeroDivisorsLeft_fin_two_int h0)

/-- Noncommutativity witness for the principal central Ore localization `A_s` of
`Matrix (Fin 2) (Fin 2) ℤ` at `s = 3 • 1`. -/
theorem OreLocalization.exists_mul_ne_comm_powers_threeCenterFinTwoInt :
    ∃ x y :
      OreLocalization (Submonoid.powers (Matrix.threeCenterFinTwoInt : Matrix (Fin 2) (Fin 2) ℤ))
        (Matrix (Fin 2) (Fin 2) ℤ),
      x * y ≠ y * x := by
  have hinj := OreLocalization.numeratorHom_inj
    Matrix.powers_threeCenter_le_nonZeroDivisorsLeft_fin_two_int
  obtain ⟨X, Y, hXY⟩ := Matrix.exists_mul_ne_comm_fin_two_int
  refine ⟨OreLocalization.numeratorRingHom X, OreLocalization.numeratorRingHom Y, ?_⟩
  rw [← map_mul, ← map_mul]
  exact fun h ↦ hXY (hinj h)

/-- Noncommutativity witness for the central prime Ore localization `A_m` of
`Matrix (Fin 2) (Fin 2) ℤ` at `m = Matrix.twoCenterIdealFinTwoInt`. -/
theorem OreLocalization.exists_mul_ne_comm_centerPrimeCompl_twoCenterIdealFinTwoInt :
    ∃ x y :
      OreLocalization (Subring.centerPrimeComplSubmonoid Matrix.twoCenterIdealFinTwoInt)
        (Matrix (Fin 2) (Fin 2) ℤ),
      x * y ≠ y * x := by
  have hinj := OreLocalization.numeratorHom_inj
    Matrix.centerPrimeCompl_twoCenterIdeal_le_nonZeroDivisorsLeft_fin_two_int
  obtain ⟨X, Y, hXY⟩ := Matrix.exists_mul_ne_comm_fin_two_int
  refine ⟨OreLocalization.numeratorRingHom X, OreLocalization.numeratorRingHom Y, ?_⟩
  rw [← map_mul, ← map_mul]
  exact fun h ↦ hXY (hinj h)

/-- Injectivity of the central Ore away-to-prime factoring homomorphism `ρ_{s, m} : A_s →+* A_m` on
`Matrix (Fin 2) (Fin 2) ℤ` for `s = 3 • 1` and `m = 2ℤ · I_2`. -/
theorem OreLocalization.centerAwayToAtPrimeRingHom_threeCenterFinTwoInt_injective :
    Function.Injective
      (OreLocalization.centerAwayToAtPrimeRingHom
        Matrix.threeCenterFinTwoInt_notMem_twoCenterIdeal) := by
  refine OreLocalization.centerAwayToAtPrimeRingHom_injective
    Matrix.threeCenterFinTwoInt_notMem_twoCenterIdeal fun t a b hab ↦ ?_
  have hsub : (t : Matrix (Fin 2) (Fin 2) ℤ) * (a - b) = 0 := by
    rw [mul_sub, hab, sub_self]
  exact sub_eq_zero.mp
    (Matrix.centerPrimeCompl_twoCenterIdeal_le_nonZeroDivisorsLeft_fin_two_int t.property (a -
      b) hsub)

end MatrixWitnesses
