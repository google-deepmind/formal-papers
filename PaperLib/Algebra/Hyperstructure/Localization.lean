module

public import PaperLib.Algebra.Hyperstructure.Hyperideal
public import PaperLib.Algebra.Hyperstructure.Product
public import Mathlib.Algebra.Group.Submonoid.Membership

import Mathlib.Order.Zorn

/-!
# Unital Morphisms, Radicals, and Localization of Krasner Hyperrings

This module develops unital good homomorphisms of Krasner hyperrings, quotient universal
properties, integral hyperdomains, prime/maximal/radical/nilradical hyperideals, chain and local
conditions, and multiplicative submonoid localization `S⁻¹ R` (`KrasnerLocalization S`):

1. **Unital good homomorphisms and quotient universal property (`UnitalKrasnerHom`,
   `Hyperideal.liftQ`, `Hyperideal.liftUnitalQ`)**: identity-preserving good Krasner homomorphisms,
   canonical instances (`RingHom.toUnitalKrasnerHom`, `Hyperideal.mkUnitalQ`,
   `KrasnerProd.fstUnitalHom`, `KrasnerProd.sndUnitalHom`, `KrasnerEquiv.toUnitalKrasnerHom`),
   quotient universal property on `R ⧸ I`, injectivity/surjectivity criteria, and the First
   Isomorphism Theorem `Hyperideal.quotientKerEquivOfSurjective`.
2. **Hyperdomains, prime/maximal/radical/nilradical hyperideals, and chain/local predicates
   (`IsKrasnerDomain`, `Hyperideal`)**: integral hyperdomains, principal hyperideal generation
   `Hyperideal.span_singleton_eq_range_mul`, elementwise primality `Hyperideal.isPrime_iff_mem_mul`,
   `Hyperideal.IsMaximal.isPrime`, radical and nilradical hyperideals with Krull's intersection
   theorem `Hyperideal.radical_eq_sInf`, and `Hyperideal.IsNoetherian`, `Hyperideal.IsArtinian`,
   and `Hyperideal.IsLocal`.
3. **Localization of commutative Krasner hyperrings (`KrasnerLocalization`)**: fraction congruence
   `krasnerLocRel` and quotient `KrasnerLocalization S`, `CommKrasnerHyperring` structure,
   canonical localization map `KrasnerLocalization.mkHom`, unit inversion `isUnit_mk`, universal
   property `KrasnerLocalization.lift`, hyperfield of fractions `instKrasnerHyperfieldFraction`,
   extended hyperideals `mapIdeal`, nilradical compatibility, prime order isomorphism
   `primeOrderIso`, and a concrete witness on `DiscreteHyper ℤ` at `Submonoid.powers ⟨2⟩`.

## Main declarations
- `UnitalKrasnerHom`, `RingHom.toUnitalKrasnerHom`, `Hyperideal.mkUnitalQ`,
  `KrasnerProd.fstUnitalHom`, `KrasnerProd.sndUnitalHom`, `KrasnerEquiv.toUnitalKrasnerHom`,
  `KrasnerEquiv.ofBijective`, `Hyperideal.liftQ`, `Hyperideal.liftUnitalQ`,
  `Hyperideal.liftQ_injective_iff`, `Hyperideal.liftQ_surjective_iff`,
  `Hyperideal.quotientKerEquivOfSurjective`.
- `IsKrasnerDomain`, `KrasnerHyperfield.toIsKrasnerDomain`, `DiscreteHyper.instIsKrasnerDomain`,
  `Hyperideal.span_singleton_eq_range_mul`, `Hyperideal.isPrime_iff_mem_mul`,
  `Hyperideal.IsMaximal.isPrime`, `Hyperideal.radical`, `Hyperideal.radical_eq_sInf`,
  `Hyperideal.nilradical`, `Hyperideal.nilradical_eq_sInf`, `Hyperideal.IsNoetherian`,
  `Hyperideal.IsArtinian`, `Hyperideal.IsLocal`.
- `krasnerLocRel`, `krasnerLocSetoid`, `KrasnerLocalization`, `KrasnerLocalization.mk`,
  `KrasnerLocalization.instCommKrasnerHyperring`, `KrasnerLocalization.mkHom`,
  `KrasnerLocalization.isUnit_mk`, `KrasnerLocalization.lift`,
  `KrasnerLocalization.nonZeroSubmonoid`, `KrasnerLocalization.instKrasnerHyperfieldFraction`,
  `KrasnerLocalization.mapIdeal`, `KrasnerLocalization.mapIdeal_eq_top_iff`,
  `KrasnerLocalization.nilradical_eq_mapIdeal`, `KrasnerLocalization.primeOrderIso`,
  `exists_krasnerLocalization_discreteHyper_int_powers_two`.

## References

* Reza Ameri, Behnam Afshar, *Zariski topology of (Krasner) hyperrings*, arXiv:2502.15748 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w

/-! ### Section 1: Unital Good Homomorphisms and Quotient Universal Property -/

/-- Bundled unital good homomorphism of Krasner hyperrings: a `KrasnerHom` preserving `1`. -/
@[ext] structure UnitalKrasnerHom (R : Type u) (S : Type v) [HyperAdd R] [Zero R] [Mul R] [One R]
    [HyperAdd S] [Zero S] [Mul S] [One S] extends KrasnerHom R S where
  /-- Preservation of the multiplicative identity `1`. -/
  map_one' : toFun 1 = 1

namespace UnitalKrasnerHom

/-- Identity unital good Krasner homomorphism on `R`. -/
protected def id (R : Type u) [HyperAdd R] [Zero R] [Mul R] [One R] : UnitalKrasnerHom R R :=
  ⟨KrasnerHom.id R, rfl⟩

section Basic
variable {R : Type u} {S : Type v} {T : Type w} [HyperAdd R] [Zero R] [Mul R] [One R]
  [HyperAdd S] [Zero S] [Mul S] [One S] [HyperAdd T] [Zero T] [Mul T] [One T]

/-- `FunLike` coercion for `UnitalKrasnerHom`. -/
instance instFunLike : FunLike (UnitalKrasnerHom R S) R S where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with | mk f _ => cases g with | mk g _ => congr; exact DFunLike.coe_injective h

@[simp] theorem coe_toKrasnerHom (f : UnitalKrasnerHom R S) : ⇑f.toKrasnerHom = f := rfl

@[simp, grind =] theorem map_zero (f : UnitalKrasnerHom R S) : f 0 = 0 := f.map_zero'

@[simp, grind =] theorem map_one (f : UnitalKrasnerHom R S) : f 1 = 1 := f.map_one'

@[simp, grind =] theorem map_mul (f : UnitalKrasnerHom R S) (x y : R) : f (x * y) = f x * f y :=
  f.map_mul' x y

@[simp, grind =] theorem image_hadd (f : UnitalKrasnerHom R S) (x y : R) :
    f '' HyperAdd.hadd x y = HyperAdd.hadd (f x) (f y) := f.toKrasnerHom.image_hadd x y

@[simp, grind =] theorem id_apply (x : R) : UnitalKrasnerHom.id R x = x := rfl

/-- Composition of unital good Krasner homomorphisms. -/
protected def comp (g : UnitalKrasnerHom S T) (f : UnitalKrasnerHom R S) :
    UnitalKrasnerHom R T where
  toKrasnerHom := g.toKrasnerHom.comp f.toKrasnerHom
  map_one' := by change g (f 1) = 1; simp

@[simp, grind =] theorem comp_apply (g : UnitalKrasnerHom S T) (f : UnitalKrasnerHom R S) (x : R) :
    g.comp f x = g (f x) := rfl

end Basic

section Polygroup
variable {R : Type u} {S : Type v} [Polygroup R] [Mul R] [One R] [Polygroup S] [Mul S] [One S]

@[simp, grind =] theorem map_neg (f : UnitalKrasnerHom R S) (x : R) : f (-x) = -f x :=
  f.toKrasnerHom.map_neg x

end Polygroup
end UnitalKrasnerHom

/-- Every unital `RingHom` induces a `UnitalKrasnerHom` between discrete Krasner hyperrings. -/
def RingHom.toUnitalKrasnerHom {R : Type u} {S : Type v} [Semiring R] [Semiring S] (φ : R →+* S) :
    UnitalKrasnerHom (DiscreteHyper R) (DiscreteHyper S) :=
  ⟨φ.toKrasnerHom, DiscreteHyper.ext φ.map_one⟩

lemma RingHom.toUnitalKrasnerHom_def {R : Type u} {S : Type v} [Semiring R] [Semiring S]
    (φ : R →+* S) :
    φ.toUnitalKrasnerHom = ⟨φ.toKrasnerHom, DiscreteHyper.ext φ.map_one⟩ := rfl

@[simp, grind =] theorem RingHom.toUnitalKrasnerHom_apply {R : Type u} {S : Type v}
    [Semiring R] [Semiring S] (φ : R →+* S) (x : DiscreteHyper R) :
    φ.toUnitalKrasnerHom x = ⟨φ x.val⟩ := rfl

/-- First coordinate projection `KrasnerProd R S → R` as a `UnitalKrasnerHom`. -/
def KrasnerProd.fstUnitalHom {R : Type u} {S : Type v} [HyperAdd R] [Zero R] [Mul R] [One R]
    [AddMartyHypergroup S] [Zero S] [Mul S] [One S] : UnitalKrasnerHom (KrasnerProd R S) R :=
  ⟨KrasnerProd.fstHom, rfl⟩

lemma KrasnerProd.fstUnitalHom_def {R : Type u} {S : Type v} [HyperAdd R] [Zero R] [Mul R] [One R]
    [AddMartyHypergroup S] [Zero S] [Mul S] [One S] :
    (KrasnerProd.fstUnitalHom : UnitalKrasnerHom (KrasnerProd R S) R) =
      ⟨KrasnerProd.fstHom, rfl⟩ := rfl

@[simp, grind =] theorem KrasnerProd.fstUnitalHom_apply {R : Type u} {S : Type v}
    [HyperAdd R] [Zero R] [Mul R] [One R] [AddMartyHypergroup S] [Zero S] [Mul S] [One S]
    (p : KrasnerProd R S) : KrasnerProd.fstUnitalHom p = p.fst := rfl

/-- Second coordinate projection `KrasnerProd R S → S` as a `UnitalKrasnerHom`. -/
def KrasnerProd.sndUnitalHom {R : Type u} {S : Type v} [AddMartyHypergroup R] [Zero R] [Mul R]
    [One R] [HyperAdd S] [Zero S] [Mul S] [One S] : UnitalKrasnerHom (KrasnerProd R S) S :=
  ⟨KrasnerProd.sndHom, rfl⟩

lemma KrasnerProd.sndUnitalHom_def {R : Type u} {S : Type v} [AddMartyHypergroup R] [Zero R] [Mul R]
    [One R] [HyperAdd S] [Zero S] [Mul S] [One S] :
    (KrasnerProd.sndUnitalHom : UnitalKrasnerHom (KrasnerProd R S) S) =
      ⟨KrasnerProd.sndHom, rfl⟩ := rfl

@[simp, grind =] theorem KrasnerProd.sndUnitalHom_apply {R : Type u} {S : Type v}
    [AddMartyHypergroup R] [Zero R] [Mul R] [One R] [HyperAdd S] [Zero S] [Mul S] [One S]
    (p : KrasnerProd R S) : KrasnerProd.sndUnitalHom p = p.snd := rfl

/-- Underlying `UnitalKrasnerHom` of a `KrasnerEquiv` between unital Krasner hyperstructures. -/
def KrasnerEquiv.toUnitalKrasnerHom {R : Type u} {S : Type v} [HyperAdd R] [MonoidWithZero R]
    [HyperAdd S] [MonoidWithZero S] (e : KrasnerEquiv R S) : UnitalKrasnerHom R S :=
  ⟨e.toKrasnerHom, e.map_one⟩

@[simp] theorem KrasnerEquiv.coe_toUnitalKrasnerHom {R : Type u} {S : Type v}
    [HyperAdd R] [MonoidWithZero R] [HyperAdd S] [MonoidWithZero S] (e : KrasnerEquiv R S) :
    ⇑e.toUnitalKrasnerHom = e := rfl

/-- Any bijective good `KrasnerHom` upgrades to a `KrasnerEquiv`. -/
noncomputable def KrasnerEquiv.ofBijective {R : Type u} {S : Type v} [HyperAdd R] [Zero R] [Mul R]
    [HyperAdd S] [Zero S] [Mul S] (f : KrasnerHom R S) (hf : Function.Bijective f) :
    KrasnerEquiv R S where
  toEquiv := Equiv.ofBijective f hf
  map_zero' := f.map_zero
  image_hadd' := f.image_hadd
  map_mul' := f.map_mul

@[simp, grind =] theorem KrasnerEquiv.ofBijective_apply {R : Type u} {S : Type v}
    [HyperAdd R] [Zero R] [Mul R] [HyperAdd S] [Zero S] [Mul S]
    (f : KrasnerHom R S) (hf : Function.Bijective f) (x : R) :
    KrasnerEquiv.ofBijective f hf x = f x := rfl

namespace Hyperideal

/-- Canonical surjective unital good Krasner homomorphism `R → R ⧸ I`. -/
def mkUnitalQ {R : Type u} [KrasnerHyperring R] (I : Hyperideal R) :
    UnitalKrasnerHom R (R ⧸ I) :=
  ⟨mkQ I, rfl⟩

lemma mkUnitalQ_def {R : Type u} [KrasnerHyperring R] (I : Hyperideal R) :
    mkUnitalQ I = ⟨mkQ I, rfl⟩ := rfl

@[simp, grind =] theorem mkUnitalQ_apply {R : Type u} [KrasnerHyperring R] (I : Hyperideal R)
    (x : R) : mkUnitalQ I x = mkQ I x := rfl

section QuotientUniversal
variable {R : Type u} {S : Type v} [NonUnitalKrasnerHyperring R] [NonUnitalKrasnerHyperring S]

/-- Universal quotient descent for `KrasnerHom` along `I ≤ ker φ`. -/
def liftQ (I : Hyperideal R) (φ : KrasnerHom R S) (hI : I ≤ ker φ) : KrasnerHom (R ⧸ I) S where
  toFun := _root_.Quotient.lift φ fun x y (hxy : I.toAddSubhypergroup.quotientRel x y) ↦ by
    rcases AddSubhypergroup.quotientRel_iff.mp hxy with ⟨k, hk, hkI⟩
    have h0 : (0 : S) ∈ φ '' HyperAdd.hadd x (-y) := ⟨k, hk, mem_ker.mp (hI hkI)⟩
    rw [φ.image_hadd, φ.map_neg, Polygroup.zero_mem_hadd_iff, neg_inj] at h0
    exact h0.symm
  map_zero' := φ.map_zero
  image_hadd' := _root_.Quotient.ind₂ fun x y ↦ by
    change (_root_.Quotient.lift φ _) '' (⇑(mkQ I) '' HyperAdd.hadd x y) =
      HyperAdd.hadd (φ x) (φ y)
    rw [Set.image_image]
    exact φ.image_hadd x y
  map_mul' := _root_.Quotient.ind₂ fun x y ↦ φ.map_mul x y

@[simp, grind =] theorem liftQ_mkQ (I : Hyperideal R) (φ : KrasnerHom R S) (hI : I ≤ ker φ)
    (x : R) : liftQ I φ hI (mkQ I x) = φ x := rfl

/-- `liftQ I φ hI` is injective if and only if `ker φ ≤ I`. -/
theorem liftQ_injective_iff (I : Hyperideal R) (φ : KrasnerHom R S) (hI : I ≤ ker φ) :
    Function.Injective (liftQ I φ hI) ↔ ker φ ≤ I := by
  refine ⟨fun hinj x hx ↦ mkQ_eq_zero_iff.mp (hinj (by simp [mem_ker.mp hx])), fun hle ↦ ?_⟩
  refine _root_.Quotient.ind₂ fun x y hxy ↦ ?_
  have h0 : (0 : S) ∈ φ '' HyperAdd.hadd x (-y) := by
    rw [φ.image_hadd, φ.map_neg, Polygroup.zero_mem_hadd_iff, neg_inj]
    exact hxy.symm
  rcases h0 with ⟨k, hk, hφk⟩
  exact _root_.Quotient.sound (AddSubhypergroup.quotientRel_iff.mpr ⟨k, hk, hle (mem_ker.mpr hφk)⟩)

/-- `liftQ I φ hI` is surjective if and only if `φ` is surjective. -/
theorem liftQ_surjective_iff (I : Hyperideal R) (φ : KrasnerHom R S) (hI : I ≤ ker φ) :
    Function.Surjective (liftQ I φ hI) ↔ Function.Surjective φ :=
  ⟨fun h y ↦ let ⟨q, hq⟩ := h y; _root_.Quotient.inductionOn q (fun x hx ↦ ⟨x, hx⟩) hq,
    fun h y ↦ let ⟨x, hx⟩ := h y; ⟨mkQ I x, hx⟩⟩

/-- **Surjective First Isomorphism Theorem**: a surjective `KrasnerHom` induces a `KrasnerEquiv`
from `R ⧸ ker φ` onto `S`. -/
noncomputable def quotientKerEquivOfSurjective (φ : KrasnerHom R S)
    (hφ : Function.Surjective φ) : KrasnerEquiv (R ⧸ ker φ) S :=
  KrasnerEquiv.ofBijective (liftQ (ker φ) φ le_rfl)
    ⟨(liftQ_injective_iff (ker φ) φ le_rfl).mpr le_rfl,
      (liftQ_surjective_iff (ker φ) φ le_rfl).mpr hφ⟩

@[simp, grind =] theorem quotientKerEquivOfSurjective_apply_mkQ (φ : KrasnerHom R S)
    (hφ : Function.Surjective φ) (x : R) :
    quotientKerEquivOfSurjective φ hφ (mkQ (ker φ) x) = φ x := rfl

end QuotientUniversal

/-- Universal quotient descent for `UnitalKrasnerHom` along `I ≤ ker φ.toKrasnerHom`. -/
def liftUnitalQ {R : Type u} {S : Type v} [KrasnerHyperring R] [KrasnerHyperring S]
    (I : Hyperideal R) (φ : UnitalKrasnerHom R S) (hI : I ≤ ker φ.toKrasnerHom) :
    UnitalKrasnerHom (R ⧸ I) S where
  toKrasnerHom := liftQ I φ.toKrasnerHom hI
  map_one' := φ.map_one

@[grind =] theorem liftUnitalQ_mkUnitalQ {R : Type u} {S : Type v}
    [KrasnerHyperring R] [KrasnerHyperring S] (I : Hyperideal R) (φ : UnitalKrasnerHom R S)
    (hI : I ≤ ker φ.toKrasnerHom) (x : R) :
    liftUnitalQ I φ hI (mkUnitalQ I x) = φ x := rfl

end Hyperideal

/-! ### Section 2: Krasner Domains, Prime/Maximal/Radical Hyperideals, and Chain Conditions -/

/-- A commutative Krasner hyperring is an integral hyperdomain (`IsKrasnerDomain`) if it is
nontrivial (`1 ≠ 0`) and has no nonzero zero divisors. -/
class IsKrasnerDomain (R : Type u) [CommKrasnerHyperring R] : Prop extends
    Nontrivial R, NoZeroDivisors R

/-- Every Krasner hyperfield is an integral hyperdomain. -/
instance KrasnerHyperfield.toIsKrasnerDomain {K : Type u} [KrasnerHyperfield K] :
    IsKrasnerDomain K := {}

/-- The discrete lift of an ordinary commutative integral domain is a Krasner hyperdomain. -/
instance DiscreteHyper.instIsKrasnerDomain {R : Type u} [CommRing R] [IsDomain R] :
    IsKrasnerDomain (DiscreteHyper R) where
  eq_zero_or_eq_zero_of_mul_eq_zero h :=
    (mul_eq_zero.mp (congrArg DiscreteHyper.val h)).imp DiscreteHyper.ext DiscreteHyper.ext

namespace Hyperideal

section ChainAndLocal
/-- A non-unital Krasner hyperring is Noetherian if its hyperideals satisfy ACC
(`WellFoundedGT`). -/
def IsNoetherian (R : Type u) [NonUnitalKrasnerHyperring R] : Prop := WellFoundedGT (Hyperideal R)

lemma isNoetherian_def (R : Type u) [NonUnitalKrasnerHyperring R] :
    IsNoetherian R = WellFoundedGT (Hyperideal R) := rfl

@[grind =] theorem isNoetherian_iff (R : Type u) [NonUnitalKrasnerHyperring R] :
    IsNoetherian R ↔ WellFoundedGT (Hyperideal R) := Iff.rfl

/-- A non-unital Krasner hyperring is Artinian if its hyperideals satisfy DCC
(`WellFoundedLT`). -/
def IsArtinian (R : Type u) [NonUnitalKrasnerHyperring R] : Prop := WellFoundedLT (Hyperideal R)

lemma isArtinian_def (R : Type u) [NonUnitalKrasnerHyperring R] :
    IsArtinian R = WellFoundedLT (Hyperideal R) := rfl

@[grind =] theorem isArtinian_iff (R : Type u) [NonUnitalKrasnerHyperring R] :
    IsArtinian R ↔ WellFoundedLT (Hyperideal R) := Iff.rfl

/-- A unital Krasner hyperring is local if it possesses a unique maximal two-sided hyperideal. -/
def IsLocal (R : Type u) [KrasnerHyperring R] : Prop := ∃! M : Hyperideal R, M.IsMaximal

lemma isLocal_def (R : Type u) [KrasnerHyperring R] :
    IsLocal R = ∃! M : Hyperideal R, M.IsMaximal := rfl

@[grind =] theorem isLocal_iff (R : Type u) [KrasnerHyperring R] :
    IsLocal R ↔ ∃! M : Hyperideal R, M.IsMaximal := Iff.rfl

end ChainAndLocal

section CommRadical
variable {R : Type u} [CommKrasnerHyperring R] {I J P : Hyperideal R} {a b x : R}

/-- Principal two-sided hyperideal generated by `a` equals `Set.range (· * a)`. -/
theorem span_singleton_eq_range_mul (a : R) :
    (span ({a} : Set R) : Set R) = Set.range (· * a) := by
  let S : Hyperideal R :=
    { carrier := Set.range (· * a)
      zero_mem' := ⟨0, zero_mul a⟩
      hadd_subset' := by
        rintro _ _ ⟨r₁, rfl⟩ ⟨r₂, rfl⟩ z hz
        rw [← NonUnitalKrasnerHyperring.hadd_mul] at hz
        rcases hz with ⟨r, -, rfl⟩; exact ⟨r, rfl⟩
      neg_mem' := by rintro _ ⟨r, rfl⟩; exact ⟨-r, NonUnitalKrasnerHyperring.neg_mul r a⟩
      mul_left_mem' := by rintro s _ ⟨r, rfl⟩; exact ⟨s * r, mul_assoc s r a⟩
      mul_right_mem' := by
        rintro _ s ⟨r, rfl⟩; exact ⟨r * s, show (r * s) * a = (r * a) * s by ac_rfl⟩ }
  exact Set.Subset.antisymm
    (span_le.mpr (Set.singleton_subset_iff.mpr (show a ∈ S from ⟨1, one_mul a⟩)))
    (by rintro _ ⟨r, rfl⟩; exact (span {a}).mul_left_mem r (subset_span (Set.mem_singleton a)))

@[simp, grind =] theorem mem_span_singleton : x ∈ span ({a} : Set R) ↔ ∃ r : R, r * a = x := by
  rw [← SetLike.mem_coe, span_singleton_eq_range_mul]; rfl

private lemma mul_mem_mul_ideal (ha : a ∈ I) (hb : b ∈ J) : a * b ∈ I * J :=
  mem_mul_iff.mpr ⟨[(a, b)], List.cons_ne_nil _ _, fun p hp ↦ by
    rw [List.mem_singleton] at hp; subst hp; exact ⟨ha, hb⟩, by simp⟩

/-- Elementwise characterization of prime hyperideals over a commutative Krasner hyperring. -/
theorem isPrime_iff_mem_mul :
    P.IsPrime ↔ P ≠ ⊤ ∧ ∀ a b : R, a * b ∈ P → a ∈ P ∨ b ∈ P := by
  refine ⟨fun ⟨hTop, hmul⟩ ↦ ⟨hTop, fun a b hab ↦ ?_⟩,
    fun ⟨hTop, hmul⟩ ↦ ⟨hTop, fun {I J} hIJ ↦ ?_⟩⟩
  · have hle : span ({a} : Set R) * span ({b} : Set R) ≤ P := by
      rintro z ⟨l, _, hl, hz⟩
      refine P.haddList_subset (fun w hw ↦ ?_) hz
      rcases List.mem_map.mp hw with ⟨p, hp, rfl⟩
      obtain ⟨r₁, hr₁⟩ := mem_span_singleton.mp (hl p hp).1
      obtain ⟨r₂, hr₂⟩ := mem_span_singleton.mp (hl p hp).2
      have heq : p.1 * p.2 = (r₁ * r₂) * (a * b) := by rw [← hr₁, ← hr₂]; ac_rfl
      rw [heq]; exact P.mul_left_mem (r₁ * r₂) hab
    exact (hmul hle).imp (fun h ↦ h (subset_span (Set.mem_singleton a)))
      (fun h ↦ h (subset_span (Set.mem_singleton b)))
  · by_cases hIP : I ≤ P
    · exact Or.inl hIP
    · right
      have hnot : ¬ ∀ a ∈ I, a ∈ P := fun h ↦ hIP fun a ha ↦ h a ha
      push Not at hnot
      obtain ⟨a, haI, haP⟩ := hnot
      exact fun b hbJ ↦ (hmul a b (hIJ (mul_mem_mul_ideal haI hbJ))).resolve_left haP

/-- Every maximal hyperideal of a commutative Krasner hyperring is prime. -/
theorem IsMaximal.isPrime {M : Hyperideal R} (hM : M.IsMaximal) : M.IsPrime := by
  refine isPrime_iff_mem_mul.mpr ⟨hM.1, fun a b hab ↦ ?_⟩
  by_cases ha : a ∈ M
  · exact Or.inl ha
  · right
    have hlt : M < M ⊔ span ({a} : Set R) := lt_of_le_of_ne le_sup_left fun h ↦
      ha (h ▸ (le_sup_right : span ({a} : Set R) ≤ M ⊔ span {a})
        (subset_span (Set.mem_singleton a)))
    rcases mem_sup_iff.mp ((hM.2 _ hlt) ▸ trivial : (1 : R) ∈ M ⊔ span {a}) with
      ⟨m, hm, u, hu, h1mu⟩
    obtain ⟨r, rfl⟩ := mem_span_singleton.mp hu
    have hb : b ∈ (· * b) '' HyperAdd.hadd m (r * a) := ⟨1, h1mu, one_mul b⟩
    rw [NonUnitalKrasnerHyperring.hadd_mul] at hb
    exact M.hadd_subset (M.mul_right_mem b hm) (by rw [mul_assoc]; exact M.mul_left_mem r hab) hb

private lemma mem_haddList_flatMap {H : Type*} [Polygroup H] {α : Type*} (f : α → List H)
    (g : α → H) : ∀ {l : List α} {w : H}, (∀ a ∈ l, g a ∈ haddList (f a)) →
    w ∈ haddList (l.map g) → w ∈ haddList (l.flatMap f)
  | [], w, _, hw => hw
  | [a], w, hg, hw => by
    have hga : w = g a := by simpa [haddList_def] using hw
    simpa [hga] using hg a List.mem_cons_self
  | a :: b :: xs, w, hg, hw => by
    rw [List.map_cons, Polygroup.haddList_cons] at hw
    rcases mem_haddLeft_iff.mp hw with ⟨v, hv, hwv⟩
    have hv' := mem_haddList_flatMap f g (fun x hx ↦ hg x (List.mem_cons_of_mem a hx)) hv
    rw [List.flatMap_cons, Polygroup.haddList_append]
    exact mem_haddSet_iff.mpr ⟨g a, hg a List.mem_cons_self, v, hv', hwv⟩

private lemma exists_pow_mem_haddList_of_mem_hadd {x y z : R} (hz : z ∈ HyperAdd.hadd x y) :
    ∀ k : ℕ, ∃ l : List R, (∀ w ∈ l, ∃ i j : ℕ, i + j = k ∧ w = x ^ i * y ^ j) ∧ z ^ k ∈ haddList l
  | 0 => ⟨[1], fun w hw ↦ by
      rw [List.mem_singleton] at hw; exact ⟨0, 0, rfl, by simp [hw]⟩, by simp⟩
  | k + 1 => by
    obtain ⟨l, hl, hzk⟩ := exists_pow_mem_haddList_of_mem_hadd hz k
    let f : R → List R := fun w ↦ [w * x, w * y]
    refine ⟨l.flatMap f, fun u hu ↦ ?_, ?_⟩
    · rcases List.mem_flatMap.mp hu with ⟨w, hw, huw⟩
      obtain ⟨i, j, hij, rfl⟩ := hl w hw
      simp only [f, List.mem_cons, List.not_mem_nil, or_false] at huw
      rcases huw with rfl | rfl
      · exact ⟨i + 1, j, by omega, by rw [pow_succ]; ac_rfl⟩
      · exact ⟨i, j + 1, by omega, by rw [pow_succ]; ac_rfl⟩
    · have hzk1 : z ^ (k + 1) ∈ (· * z) '' haddList l := ⟨z ^ k, hzk, (pow_succ z k).symm⟩
      rw [NonUnitalKrasnerHyperring.image_mul_right_haddList] at hzk1
      refine mem_haddList_flatMap f (· * z) (fun w _ ↦ ?_) hzk1
      have hwz : w * z ∈ (w * ·) '' HyperAdd.hadd x y := ⟨z, hz, rfl⟩
      rw [NonUnitalKrasnerHyperring.mul_hadd] at hwz
      simpa [f, Polygroup.haddList_cons] using hwz

lemma neg_pow_eq (x : R) : ∀ n : ℕ, (-x) ^ n = x ^ n ∨ (-x) ^ n = -(x ^ n)
  | 0 => Or.inl (by simp)
  | n + 1 => (neg_pow_eq x n).elim
      (fun h ↦ Or.inr (by rw [pow_succ, pow_succ, h, NonUnitalKrasnerHyperring.mul_neg]))
      (fun h ↦ Or.inl (by rw [pow_succ, pow_succ, h, NonUnitalKrasnerHyperring.neg_mul_neg]))

/-- Radical hyperideal `√I = {x : R | ∃ n : ℕ, x ^ n ∈ I}` in a commutative Krasner hyperring. -/
def radical (I : Hyperideal R) : Hyperideal R where
  carrier := {x : R | ∃ n : ℕ, x ^ n ∈ I}
  zero_mem' := ⟨1, by simp⟩
  hadd_subset' {x y} hx hy z hz := by
    rcases hx with ⟨n, hxn⟩; rcases hy with ⟨m, hym⟩
    obtain ⟨l, hl, hzk⟩ := exists_pow_mem_haddList_of_mem_hadd hz (n + m)
    refine ⟨n + m, I.haddList_subset (fun w hw ↦ ?_) hzk⟩
    obtain ⟨i, j, hij, rfl⟩ := hl w hw
    rcases Nat.le_or_le n i with hni | hmi
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hni
      rw [pow_add, mul_assoc]; exact I.mul_right_mem _ hxn
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : m ≤ j)
      rw [pow_add]; exact I.mul_left_mem _ (I.mul_right_mem _ hym)
  neg_mem' {x} hx := let ⟨n, hxn⟩ := hx
    ⟨n, (neg_pow_eq x n).elim (fun h ↦ h ▸ hxn) (fun h ↦ h ▸ I.neg_mem hxn)⟩
  mul_left_mem' r {x} hx := let ⟨n, hxn⟩ := hx
    ⟨n, by rw [mul_pow]; exact I.mul_left_mem (r ^ n) hxn⟩
  mul_right_mem' {x} r hx := let ⟨n, hxn⟩ := hx
    ⟨n, by rw [mul_pow]; exact I.mul_right_mem (r ^ n) hxn⟩

@[simp, grind =] theorem mem_radical_iff : x ∈ radical I ↔ ∃ n : ℕ, x ^ n ∈ I := Iff.rfl

theorem le_radical : I ≤ radical I := fun x hx ↦ ⟨1, by simpa using hx⟩

theorem radical_mono (h : I ≤ J) : radical I ≤ radical J := fun _ ⟨n, hn⟩ ↦ ⟨n, h hn⟩

theorem radical_idem : radical (radical I) = radical I :=
  le_antisymm (fun x ⟨m, n, hmn⟩ ↦ ⟨m * n, by rwa [pow_mul]⟩) le_radical

theorem radical_inf : radical (I ⊓ J) = radical I ⊓ radical J :=
  le_antisymm (le_inf (radical_mono inf_le_left) (radical_mono inf_le_right))
    fun x ⟨⟨n, hxn⟩, ⟨m, hxm⟩⟩ ↦ ⟨n + m, by rw [pow_add]; exact I.mul_right_mem _ hxn,
      by rw [pow_add]; exact J.mul_left_mem _ hxm⟩

theorem radical_mul : radical (I * J) = radical I ⊓ radical J := by
  refine le_antisymm ((radical_mono mul_le_inf).trans radical_inf.le) fun x hx ↦ ?_
  rw [← radical_inf] at hx; obtain ⟨n, hxn⟩ := hx
  exact ⟨n + n, by rw [pow_add]; exact mul_mem_mul_ideal hxn.1 hxn.2⟩

theorem IsPrime.radical (hP : P.IsPrime) : radical P = P := by
  refine le_antisymm (fun x ⟨n, hn⟩ ↦ ?_) le_radical
  induction n with
  | zero => exact absurd (eq_top_iff_one_mem.mpr (by simpa using hn)) hP.1
  | succ n ih => rw [pow_succ] at hn; exact ((isPrime_iff_mem_mul.mp hP).2 _ _ hn).elim ih id

theorem radical_eq_top_iff : radical I = ⊤ ↔ I = ⊤ :=
  ⟨fun h ↦ eq_top_iff_one_mem.mpr (by
    obtain ⟨n, hn⟩ := mem_radical_iff.mp (h ▸ mem_top (1 : R))
    simpa only [one_pow] using hn), fun h ↦ by rw [h]; exact top_unique le_radical⟩

/-- **Krull's radical intersection theorem**: `√I` equals the intersection of all prime
hyperideals containing `I`. -/
theorem radical_eq_sInf (I : Hyperideal R) :
    radical I = sInf {P : Hyperideal R | P.IsPrime ∧ I ≤ P} := by
  refine le_antisymm (le_sInf fun P ⟨hP, hIP⟩ ↦ hP.radical ▸ radical_mono hIP) fun x hx ↦ ?_
  by_contra hnx
  let Sub := {J : Hyperideal R // I ≤ J ∧ ∀ n : ℕ, x ^ n ∉ J}
  have : Nonempty Sub := ⟨⟨I, le_rfl, fun n hn ↦ hnx ⟨n, hn⟩⟩⟩
  obtain ⟨Psub, hmax⟩ := zorn_le_nonempty (α := Sub)
    fun c hchain ⟨J₀, hJ₀⟩ ↦
      let c' : Set (Hyperideal R) := Subtype.val '' c
      let ub : Hyperideal R :=
        { toAddSubhypergroup := AddSubhypergroup.chainUnion c' Hyperideal.toAddSubhypergroup
            (by rintro _ ⟨J₁, h₁, rfl⟩ _ ⟨J₂, h₂, rfl⟩; exact hchain.total h₁ h₂)
            ⟨J₀, hJ₀, rfl⟩
          mul_left_mem' := fun r _ ha ↦
            let ⟨J, hJ, haJ⟩ := Set.mem_iUnion₂.mp ha
            Set.mem_iUnion₂.mpr ⟨J, hJ, J.mul_left_mem r haJ⟩
          mul_right_mem' := fun r ha ↦
            let ⟨J, hJ, haJ⟩ := Set.mem_iUnion₂.mp ha
            Set.mem_iUnion₂.mpr ⟨J, hJ, J.mul_right_mem r haJ⟩ }
      have hub : I ≤ ub ∧ ∀ n : ℕ, x ^ n ∉ ub :=
        ⟨J₀.property.1.trans fun _ hy ↦ Set.mem_iUnion₂.mpr ⟨J₀.val, ⟨J₀, hJ₀, rfl⟩, hy⟩,
         fun n hn ↦ let ⟨_, ⟨J, _, rfl⟩, hnJ⟩ := Set.mem_iUnion₂.mp hn; J.property.2 n hnJ⟩
      ⟨⟨ub, hub⟩, fun J hJ _ hy ↦ Set.mem_iUnion₂.mpr ⟨J.val, ⟨J, hJ, rfl⟩, hy⟩⟩
  let P := Psub.val
  have hIP : I ≤ P := Psub.property.1
  have hxP : ∀ n : ℕ, x ^ n ∉ P := Psub.property.2
  have hPprime : P.IsPrime := by
    refine isPrime_iff_mem_mul.mpr ⟨fun htop ↦ hxP 0 (htop ▸ trivial), fun a b hab ↦ ?_⟩
    by_contra! hnot
    have hlt_a : P < P ⊔ span ({a} : Set R) := lt_of_le_of_ne le_sup_left fun h ↦
      hnot.1 (h ▸ (le_sup_right : span ({a} : Set R) ≤ P ⊔ span {a})
        (subset_span (Set.mem_singleton a)))
    have hlt_b : P < P ⊔ span ({b} : Set R) := lt_of_le_of_ne le_sup_left fun h ↦
      hnot.2 (h ▸ (le_sup_right : span ({b} : Set R) ≤ P ⊔ span {b})
        (subset_span (Set.mem_singleton b)))
    have hna : ∃ n : ℕ, x ^ n ∈ P ⊔ span ({a} : Set R) := by
      by_contra! h
      exact hlt_a.not_ge
        (hmax (b := ⟨P ⊔ span ({a} : Set R), hIP.trans le_sup_left, h⟩) hlt_a.le)
    have hnb : ∃ m : ℕ, x ^ m ∈ P ⊔ span ({b} : Set R) := by
      by_contra! h
      exact hlt_b.not_ge
        (hmax (b := ⟨P ⊔ span ({b} : Set R), hIP.trans le_sup_left, h⟩) hlt_b.le)
    rcases hna with ⟨n, hn⟩; rcases hnb with ⟨m, hm⟩
    rcases mem_sup_iff.mp hn with ⟨p₁, hp₁, u, hu, hxn⟩
    rcases mem_sup_iff.mp hm with ⟨p₂, hp₂, v, hv, hxm⟩
    obtain ⟨r₁, rfl⟩ := mem_span_singleton.mp hu; obtain ⟨r₂, rfl⟩ := mem_span_singleton.mp hv
    have h1 : x ^ n * x ^ m ∈ (· * x ^ m) '' HyperAdd.hadd p₁ (r₁ * a) := ⟨x ^ n, hxn, rfl⟩
    rw [NonUnitalKrasnerHyperring.hadd_mul] at h1
    have h2 : (r₁ * a) * x ^ m ∈ ((r₁ * a) * ·) '' HyperAdd.hadd p₂ (r₂ * b) := ⟨x ^ m, hxm, rfl⟩
    rw [NonUnitalKrasnerHyperring.mul_hadd] at h2
    have h3 : (r₁ * a) * (r₂ * b) ∈ P := by
      rw [show (r₁ * a) * (r₂ * b) = (r₁ * r₂) * (a * b) by ac_rfl]; exact P.mul_left_mem _ hab
    exact hxP (n + m) (by
      rw [pow_add]
      exact P.hadd_subset (P.mul_right_mem _ hp₁) (P.hadd_subset (P.mul_left_mem _ hp₂) h3 h2) h1)
  have hx_mem : x ∈ P := (sInf_le ⟨hPprime, hIP⟩ : sInf {P | P.IsPrime ∧ I ≤ P} ≤ P) hx
  exact hxP 1 (by simpa using hx_mem)

end CommRadical

/-- Nilradical hyperideal `nilradical R = radical ⊥` of a commutative Krasner hyperring. -/
protected def nilradical (R : Type u) [CommKrasnerHyperring R] : Hyperideal R := radical ⊥

lemma nilradical_def (R : Type u) [CommKrasnerHyperring R] :
    Hyperideal.nilradical R = radical ⊥ := rfl

@[simp, grind =] theorem mem_nilradical_iff {R : Type u} [CommKrasnerHyperring R] {x : R} :
    x ∈ Hyperideal.nilradical R ↔ ∃ n : ℕ, x ^ n = 0 := by
  simp [nilradical_def]

theorem nilradical_eq_sInf (R : Type u) [CommKrasnerHyperring R] :
    Hyperideal.nilradical R = sInf {P : Hyperideal R | P.IsPrime} := by
  rw [nilradical_def, radical_eq_sInf]; congr 1; ext P; simp

end Hyperideal

/-! ### Section 3: Localization of Commutative Krasner Hyperrings -/

section LocalizationRel
variable {R : Type u} [CommMonoid R]

/-- Fraction equivalence relation `(r₁, s₁) ~ (r₂, s₂)` on `R × S`. -/
def krasnerLocRel (S : Submonoid R) (a b : R × S) : Prop :=
  ∃ u : S, (u : R) * (a.1 * b.2) = (u : R) * (b.1 * a.2)

lemma krasnerLocRel_def (S : Submonoid R) (a b : R × S) :
    krasnerLocRel S a b = ∃ u : S, (u : R) * (a.1 * b.2) = (u : R) * (b.1 * a.2) := rfl

@[grind =] lemma krasnerLocRel_iff {S : Submonoid R} {a b : R × S} :
    krasnerLocRel S a b ↔ ∃ u : S, (u : R) * (a.1 * b.2) = (u : R) * (b.1 * a.2) := Iff.rfl

lemma krasnerLocRel_refl (S : Submonoid R) (a : R × S) : krasnerLocRel S a a := ⟨1, rfl⟩

lemma krasnerLocRel_symm {S : Submonoid R} {a b : R × S} (h : krasnerLocRel S a b) :
    krasnerLocRel S b a := let ⟨u, hu⟩ := h; ⟨u, hu.symm⟩

lemma krasnerLocRel_trans {S : Submonoid R} {a b c : R × S}
    (hab : krasnerLocRel S a b) (hbc : krasnerLocRel S b c) : krasnerLocRel S a c := by
  rcases hab with ⟨u, hu⟩; rcases hbc with ⟨v, hv⟩
  refine ⟨u * v * b.2, ?_⟩
  calc ((u * v * b.2 : S) : R) * (a.1 * c.2)
      = (v : R) * (c.2 : R) * ((u : R) * (a.1 * b.2)) := by simp; ac_rfl
    _ = (v : R) * (c.2 : R) * ((u : R) * (b.1 * a.2)) := by rw [hu]
    _ = (u : R) * (a.2 : R) * ((v : R) * (b.1 * c.2)) := by ac_rfl
    _ = (u : R) * (a.2 : R) * ((v : R) * (c.1 * b.2)) := by rw [hv]
    _ = ((u * v * b.2 : S) : R) * (c.1 * a.2) := by simp; ac_rfl

/-- Setoid on `R × S` induced by `krasnerLocRel S`. -/
def krasnerLocSetoid (S : Submonoid R) : Setoid (R × S) :=
  ⟨krasnerLocRel S, krasnerLocRel_refl S, krasnerLocRel_symm, krasnerLocRel_trans⟩

/-- Localization `S⁻¹ R` of a commutative monoid or Krasner hyperring `R` at `S : Submonoid R`. -/
def KrasnerLocalization (S : Submonoid R) : Type u := Quotient (krasnerLocSetoid S)

end LocalizationRel

namespace KrasnerLocalization

section MonoidAPI
variable {R : Type u} [CommMonoid R]

/-- Canonical fraction constructor `r / s` in `KrasnerLocalization S`. -/
def mk (S : Submonoid R) (r : R) (s : S) : KrasnerLocalization S := Quotient.mk'' (r, s)

lemma mk_def (S : Submonoid R) (r : R) (s : S) : mk S r s = Quotient.mk'' (r, s) := rfl

@[elab_as_elim] protected theorem ind {S : Submonoid R} {P : KrasnerLocalization S → Prop}
    (h : ∀ (r : R) (s : S), P (mk S r s)) (q : KrasnerLocalization S) : P q :=
  Quotient.ind (fun p ↦ h p.1 p.2) q

@[elab_as_elim] protected theorem ind₂ {S : Submonoid R}
    {P : KrasnerLocalization S → KrasnerLocalization S → Prop}
    (h : ∀ (r₁ : R) (s₁ : S) (r₂ : R) (s₂ : S), P (mk S r₁ s₁) (mk S r₂ s₂))
    (q₁ q₂ : KrasnerLocalization S) : P q₁ q₂ :=
  Quotient.ind₂ (fun p₁ p₂ ↦ h p₁.1 p₁.2 p₂.1 p₂.2) q₁ q₂

@[elab_as_elim] protected theorem ind₃ {S : Submonoid R}
    {P : KrasnerLocalization S → KrasnerLocalization S → KrasnerLocalization S → Prop}
    (h : ∀ (r₁ : R) (s₁ : S) (r₂ : R) (s₂ : S) (r₃ : R) (s₃ : S),
      P (mk S r₁ s₁) (mk S r₂ s₂) (mk S r₃ s₃))
    (q₁ q₂ q₃ : KrasnerLocalization S) : P q₁ q₂ q₃ :=
  Quotient.inductionOn₃ q₁ q₂ q₃ fun p₁ p₂ p₃ ↦ h p₁.1 p₁.2 p₂.1 p₂.2 p₃.1 p₃.2

@[grind =] theorem mk_eq_mk_iff {S : Submonoid R} {r₁ r₂ : R} {s₁ s₂ : S} :
    mk S r₁ s₁ = mk S r₂ s₂ ↔ ∃ u : S, (u : R) * (r₁ * s₂) = (u : R) * (r₂ * s₁) :=
  Quotient.eq''

theorem mk_mul_cancel (S : Submonoid R) (r : R) (s u : S) :
    mk S (r * u) (s * u) = mk S r s :=
  mk_eq_mk_iff.mpr ⟨1, by simp; ac_rfl⟩

instance instOne (S : Submonoid R) : One (KrasnerLocalization S) := ⟨mk S 1 1⟩

@[simp, grind =] theorem mk_self (S : Submonoid R) (s : S) : mk S (s : R) s = 1 :=
  mk_eq_mk_iff.mpr ⟨1, by simp [mul_comm]⟩

instance instMul (S : Submonoid R) : Mul (KrasnerLocalization S) where
  mul := Quotient.lift₂ (fun a b : R × S ↦ mk S (a.1 * b.1) (a.2 * b.2))
    fun a₁ b₁ a₂ b₂ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦ Quotient.sound ⟨u₁ * u₂, by
      calc ((u₁ * u₂ : S) : R) * ((a₁.1 * b₁.1) * (a₂.2 * b₂.2))
          = ((u₁ : R) * (a₁.1 * a₂.2)) * ((u₂ : R) * (b₁.1 * b₂.2)) := by simp; ac_rfl
        _ = ((u₁ : R) * (a₂.1 * a₁.2)) * ((u₂ : R) * (b₂.1 * b₁.2)) := by rw [hu₁, hu₂]
        _ = ((u₁ * u₂ : S) : R) * ((a₂.1 * b₂.1) * (a₁.2 * b₁.2)) := by simp; ac_rfl⟩

@[simp, grind =] theorem mk_mul (S : Submonoid R) (r₁ r₂ : R) (s₁ s₂ : S) :
    mk S r₁ s₁ * mk S r₂ s₂ = mk S (r₁ * r₂) (s₁ * s₂) := rfl

end MonoidAPI

section Hyperring
variable {R : Type u} [CommKrasnerHyperring R]

instance instZero (S : Submonoid R) : Zero (KrasnerLocalization S) := ⟨mk S 0 1⟩

@[simp, grind =] theorem mk_zero (S : Submonoid R) (s : S) : mk S 0 s = 0 :=
  mk_eq_mk_iff.mpr ⟨1, by simp⟩

theorem mk_eq_zero_iff {S : Submonoid R} {r : R} {s : S} :
    mk S r s = 0 ↔ ∃ u : S, (u : R) * r = 0 := by
  change mk S r s = mk S 0 1 ↔ _; rw [mk_eq_mk_iff]; simp

instance instNeg (S : Submonoid R) : Neg (KrasnerLocalization S) where
  neg := Quotient.map (fun a : R × S ↦ (-a.1, a.2)) fun a b ⟨u, hu⟩ ↦ ⟨u, by
    calc (u : R) * ((-a.1) * b.2) = -((u : R) * (a.1 * b.2)) := by simp
      _ = -((u : R) * (b.1 * a.2)) := by rw [hu]
      _ = (u : R) * ((-b.1) * a.2) := by simp⟩

@[simp, grind =] theorem neg_mk (S : Submonoid R) (r : R) (s : S) : -mk S r s = mk S (-r) s := rfl

instance instHyperAdd (S : Submonoid R) : HyperAdd (KrasnerLocalization S) where
  hadd :=
    let hsub : ∀ {a₁ a₂ b₁ b₂ : R × S}, krasnerLocRel S a₁ a₂ → krasnerLocRel S b₁ b₂ →
        {q | ∃ z ∈ HyperAdd.hadd (a₁.1 * b₁.2) (b₁.1 * a₁.2), q = mk S z (a₁.2 * b₁.2)} ⊆
          {q | ∃ z ∈ HyperAdd.hadd (a₂.1 * b₂.2) (b₂.1 * a₂.2), q = mk S z (a₂.2 * b₂.2)} := by
      rintro a₁ a₂ b₁ b₂ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ _ ⟨z, hz, rfl⟩
      let w : R := (u₁ : R) * u₂ * a₂.2 * b₂.2
      let c : R := (u₁ : R) * u₂ * a₁.2 * b₁.2
      have hwz : w * z ∈ HyperAdd.hadd (w * (a₁.1 * b₁.2)) (w * (b₁.1 * a₁.2)) := by
        rw [← NonUnitalKrasnerHyperring.mul_hadd]; exact ⟨z, hz, rfl⟩
      have h1 : w * (a₁.1 * b₁.2) = c * (a₂.1 * b₂.2) := by
        calc w * (a₁.1 * b₁.2)
            = ((u₁ : R) * (a₁.1 * a₂.2)) * ((u₂ : R) * b₁.2 * b₂.2) := by dsimp [w]; ac_rfl
          _ = ((u₁ : R) * (a₂.1 * a₁.2)) * ((u₂ : R) * b₁.2 * b₂.2) := by rw [hu₁]
          _ = c * (a₂.1 * b₂.2) := by dsimp [c]; ac_rfl
      have h2 : w * (b₁.1 * a₁.2) = c * (b₂.1 * a₂.2) := by
        calc w * (b₁.1 * a₁.2)
            = ((u₂ : R) * (b₁.1 * b₂.2)) * ((u₁ : R) * a₁.2 * a₂.2) := by dsimp [w]; ac_rfl
          _ = ((u₂ : R) * (b₂.1 * b₁.2)) * ((u₁ : R) * a₁.2 * a₂.2) := by rw [hu₂]
          _ = c * (b₂.1 * a₂.2) := by dsimp [c]; ac_rfl
      rw [h1, h2, ← NonUnitalKrasnerHyperring.mul_hadd] at hwz
      rcases hwz with ⟨z', hz', hcz'⟩
      refine ⟨z', hz', mk_eq_mk_iff.mpr ⟨u₁ * u₂, ?_⟩⟩
      calc ((u₁ * u₂ : S) : R) * (z * (a₂.2 * b₂.2)) = w * z := by dsimp [w]; ac_rfl
        _ = c * z' := hcz'.symm
        _ = ((u₁ * u₂ : S) : R) * (z' * (a₁.2 * b₁.2)) := by dsimp [c]; ac_rfl
    Quotient.lift₂
      (fun a b : R × S ↦ {q | ∃ z ∈ HyperAdd.hadd (a.1 * b.2) (b.1 * a.2), q = mk S z (a.2 * b.2)})
      fun _ _ _ _ ha hb ↦ Set.Subset.antisymm (hsub ha hb)
        (hsub (krasnerLocRel_symm ha) (krasnerLocRel_symm hb))

@[simp, grind =] theorem mem_hadd_mk_iff {S : Submonoid R} {r₁ r₂ : R} {s₁ s₂ : S}
    {q : KrasnerLocalization S} :
    q ∈ HyperAdd.hadd (mk S r₁ s₁) (mk S r₂ s₂) ↔
      ∃ z ∈ HyperAdd.hadd (r₁ * s₂) (r₂ * s₁), q = mk S z (s₁ * s₂) := Iff.rfl

/-- Commutative Krasner hyperring structure on `KrasnerLocalization S`. -/
instance instCommKrasnerHyperring (S : Submonoid R) :
    CommKrasnerHyperring (KrasnerLocalization S) :=
  have hmul_hadd : ∀ x y z : KrasnerLocalization S,
      (x * ·) '' HyperAdd.hadd y z = HyperAdd.hadd (x * y) (x * z) :=
    KrasnerLocalization.ind₃ fun r₁ s₁ r₂ s₂ r₃ s₃ ↦ by
      ext q
      simp only [Set.mem_image, mem_hadd_mk_iff, mk_mul]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        have hw : (r₁ * s₁) * z ∈ ((r₁ * s₁) * ·) '' HyperAdd.hadd (r₂ * s₃) (r₃ * s₂) :=
          ⟨z, hz, rfl⟩
        rw [NonUnitalKrasnerHyperring.mul_hadd,
          show r₁ * ↑s₁ * (r₂ * ↑s₃) = r₁ * r₂ * (↑s₁ * ↑s₃) by ac_rfl,
          show r₁ * ↑s₁ * (r₃ * ↑s₂) = r₁ * r₃ * (↑s₁ * ↑s₂) by ac_rfl,
          ← Submonoid.coe_mul, ← Submonoid.coe_mul] at hw
        refine ⟨(r₁ * s₁) * z, hw, ?_⟩
        change mk S (r₁ * z) (s₁ * (s₂ * s₃)) = mk S ((r₁ * s₁) * z) ((s₁ * s₂) * (s₁ * s₃))
        rw [show (r₁ * s₁) * z = (r₁ * z) * s₁ by ac_rfl,
          show (s₁ * s₂) * (s₁ * s₃) = (s₁ * (s₂ * s₃)) * s₁ by ac_rfl, mk_mul_cancel]
      · rintro ⟨w, hw, rfl⟩
        rw [Submonoid.coe_mul, Submonoid.coe_mul,
          show r₁ * r₂ * (↑s₁ * ↑s₃) = r₁ * ↑s₁ * (r₂ * ↑s₃) by ac_rfl,
          show r₁ * r₃ * (↑s₁ * ↑s₂) = r₁ * ↑s₁ * (r₃ * ↑s₂) by ac_rfl,
          ← NonUnitalKrasnerHyperring.mul_hadd] at hw
        rcases hw with ⟨z, hz, rfl⟩
        refine ⟨mk S z (s₂ * s₃), ⟨z, hz, rfl⟩, ?_⟩
        change mk S (r₁ * z) (s₁ * (s₂ * s₃)) = mk S ((r₁ * s₁) * z) ((s₁ * s₂) * (s₁ * s₃))
        rw [show (r₁ * s₁) * z = (r₁ * z) * s₁ by ac_rfl,
          show (s₁ * s₂) * (s₁ * s₃) = (s₁ * (s₂ * s₃)) * s₁ by ac_rfl, mk_mul_cancel]
  have hmul_comm : ∀ x y : KrasnerLocalization S, x * y = y * x :=
    KrasnerLocalization.ind₂ fun r₁ s₁ r₂ s₂ ↦ by simp only [mk_mul, mul_comm]
  { toZero := instZero S
    toOne := instOne S
    toNeg := instNeg S
    toMul := instMul S
    toHyperAdd := instHyperAdd S
    hadd_nonempty := KrasnerLocalization.ind₂ fun r₁ s₁ r₂ s₂ ↦
      let ⟨z, hz⟩ := Polygroup.hadd_nonempty (r₁ * s₂) (r₂ * s₁)
      ⟨mk S z (s₁ * s₂), z, hz, rfl⟩
    hadd_assoc := KrasnerLocalization.ind₃ fun r₁ s₁ r₂ s₂ r₃ s₃ ↦ by
      ext q
      simp only [mem_haddRight_iff, mem_haddLeft_iff]
      have hL : (∃ u, u ∈ HyperAdd.hadd (mk S r₁ s₁) (mk S r₂ s₂) ∧
            q ∈ HyperAdd.hadd u (mk S r₃ s₃)) ↔
          ∃ y ∈ haddRight (HyperAdd.hadd (r₁ * s₂ * s₃) (r₂ * s₁ * s₃)) (r₃ * (s₁ * s₂)),
            q = mk S y (s₁ * s₂ * s₃) := by
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, y, hy, rfl⟩
          have hxs : x * s₃ ∈ (· * (s₃ : R)) '' HyperAdd.hadd (r₁ * s₂) (r₂ * s₁) := ⟨x, hx, rfl⟩
          rw [NonUnitalKrasnerHyperring.hadd_mul] at hxs
          exact ⟨y, mem_haddRight_iff.mpr ⟨x * s₃, hxs, hy⟩, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          rcases mem_haddRight_iff.mp hy with ⟨x', hx', hy'⟩
          rw [← NonUnitalKrasnerHyperring.hadd_mul] at hx'
          rcases hx' with ⟨x, hx, rfl⟩
          exact ⟨mk S x (s₁ * s₂), ⟨x, hx, rfl⟩, y, hy', rfl⟩
      have hR : (∃ v, v ∈ HyperAdd.hadd (mk S r₂ s₂) (mk S r₃ s₃) ∧
            q ∈ HyperAdd.hadd (mk S r₁ s₁) v) ↔
          ∃ y ∈ haddLeft (r₁ * (s₂ * s₃)) (HyperAdd.hadd (r₂ * s₃ * s₁) (r₃ * s₂ * s₁)),
            q = mk S y (s₁ * (s₂ * s₃)) := by
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, y, hy, rfl⟩
          have hws : w * s₁ ∈ (· * (s₁ : R)) '' HyperAdd.hadd (r₂ * s₃) (r₃ * s₂) := ⟨w, hw, rfl⟩
          rw [NonUnitalKrasnerHyperring.hadd_mul] at hws
          exact ⟨y, mem_haddLeft_iff.mpr ⟨w * s₁, hws, hy⟩, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          rcases mem_haddLeft_iff.mp hy with ⟨w', hw', hy'⟩
          rw [← NonUnitalKrasnerHyperring.hadd_mul] at hw'
          rcases hw' with ⟨w, hw, rfl⟩
          exact ⟨mk S w (s₂ * s₃), ⟨w, hw, rfl⟩, y, hy', rfl⟩
      rw [hL, hR, Polygroup.hadd_assoc, mul_assoc r₁ s₂ s₃, mul_right_comm r₂ s₁ s₃,
        show r₃ * ((s₁ : R) * s₂) = r₃ * s₂ * s₁ by ac_rfl, mul_assoc s₁ s₂ s₃]
    zero_hadd := KrasnerLocalization.ind fun r s ↦ by
      ext q
      change q ∈ HyperAdd.hadd (mk S 0 1) (mk S r s) ↔ q = mk S r s
      rw [mem_hadd_mk_iff]
      simp only [zero_mul, Submonoid.coe_one, mul_one, Polygroup.zero_hadd,
        Set.mem_singleton_iff, one_mul]
      exact ⟨fun ⟨z, hz, hq⟩ ↦ by subst z; exact hq, fun hq ↦ ⟨r, rfl, hq⟩⟩
    hadd_zero := KrasnerLocalization.ind fun r s ↦ by
      ext q
      change q ∈ HyperAdd.hadd (mk S r s) (mk S 0 1) ↔ q = mk S r s
      rw [mem_hadd_mk_iff]
      simp only [zero_mul, Submonoid.coe_one, mul_one, Polygroup.hadd_zero,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨z, hz, hq⟩ ↦ by subst z; exact hq, fun hq ↦ ⟨r, rfl, hq⟩⟩
    mem_hadd_rev {q₁ q₂ q₃} hz := by
      refine KrasnerLocalization.ind₂ (fun r₁ s₁ r₂ s₂ hz ↦ ?_) q₁ q₂ hz
      rcases mem_hadd_mk_iff.mp hz with ⟨z, hz', rfl⟩
      have hrev := Polygroup.mem_hadd_rev hz'
      refine ⟨?_, ?_⟩
      · rw [neg_mk, mem_hadd_mk_iff]
        have hzs : r₁ * s₂ * s₂ ∈ (· * (s₂ : R)) '' HyperAdd.hadd z (-(r₂ * s₁)) :=
          ⟨r₁ * s₂, hrev.1, rfl⟩
        rw [NonUnitalKrasnerHyperring.hadd_mul,
          show -(r₂ * (s₁ : R)) * s₂ = (-r₂) * ((s₁ * s₂ : S) : R) by
            simp [mul_assoc]] at hzs
        refine ⟨r₁ * s₂ * s₂, hzs, ?_⟩
        rw [mul_assoc r₁ s₂ s₂, ← Submonoid.coe_mul, mul_assoc s₁ s₂ s₂, mk_mul_cancel]
      · rw [neg_mk, mem_hadd_mk_iff]
        have hzs : r₂ * s₁ * s₁ ∈ (· * (s₁ : R)) '' HyperAdd.hadd (-(r₁ * s₂)) z :=
          ⟨r₂ * s₁, hrev.2, rfl⟩
        rw [NonUnitalKrasnerHyperring.hadd_mul,
          show -(r₁ * (s₂ : R)) * s₁ = (-r₁) * ((s₁ * s₂ : S) : R) by
            simp; ac_rfl] at hzs
        refine ⟨r₂ * s₁ * s₁, hzs, ?_⟩
        rw [mul_assoc r₂ s₁ s₁, ← Submonoid.coe_mul, ← mul_assoc s₁ s₁ s₂,
          mul_comm (s₁ * s₁) s₂, mk_mul_cancel]
    hadd_comm := KrasnerLocalization.ind₂ fun r₁ s₁ r₂ s₂ ↦ by
      ext q
      simp only [mem_hadd_mk_iff, AddCanonicalHypergroup.hadd_comm (r₁ * s₂) (r₂ * s₁),
        mul_comm s₁ s₂]
    zero_mul := KrasnerLocalization.ind fun _ _ ↦ mk_eq_mk_iff.mpr ⟨1, by simp⟩
    mul_zero := KrasnerLocalization.ind fun _ _ ↦ mk_eq_mk_iff.mpr ⟨1, by simp⟩
    mul_assoc := KrasnerLocalization.ind₃ fun _ _ _ _ _ _ ↦ by simp only [mk_mul, mul_assoc]
    one_mul := KrasnerLocalization.ind fun r s ↦ by
      change mk S (1 * r) (1 * s) = mk S r s; simp
    mul_one := KrasnerLocalization.ind fun r s ↦ by
      change mk S (r * 1) (s * 1) = mk S r s; simp
    mul_comm := hmul_comm
    npow n := Quotient.map (fun a : R × S ↦ (a.1 ^ n, a.2 ^ n)) fun a b ⟨u, hu⟩ ↦ ⟨u ^ n, by
      have hpow : ∀ (x : S) (k : ℕ), ((x ^ k : S) : R) = (x : R) ^ k := fun x k ↦ by
        induction k with | zero => simp | succ k ih => simp [pow_succ, ih]
      dsimp only
      rw [hpow u n, hpow b.2 n, hpow a.2 n, ← mul_pow, ← mul_pow, hu, mul_pow, mul_pow]⟩
    npow_zero := KrasnerLocalization.ind fun r s ↦ by
      change mk S (r ^ 0) (s ^ 0) = mk S 1 1; simp
    npow_succ n := KrasnerLocalization.ind fun r s ↦ by
      change mk S (r ^ (n + 1)) (s ^ (n + 1)) = mk S (r ^ n) (s ^ n) * mk S r s
      rw [mk_mul, pow_succ, pow_succ]
    mul_hadd := hmul_hadd
    hadd_mul := fun x y z ↦ by
      have himg : (· * z) '' HyperAdd.hadd x y = (z * ·) '' HyperAdd.hadd x y := by
        congr 1; ext w; exact hmul_comm w z
      rw [himg, hmul_hadd z x y, hmul_comm z x, hmul_comm z y] }

@[simp, grind =] theorem mk_pow (S : Submonoid R) (r : R) (s : S) (n : ℕ) :
    mk S r s ^ n = mk S (r ^ n) (s ^ n) := rfl

theorem mk_mul_mk_self (S : Submonoid R) (r : R) (s : S) :
    mk S r s * mk S (s : R) 1 = mk S r 1 := by
  rw [mk_mul, mul_one]; exact mk_eq_mk_iff.mpr ⟨1, by simp⟩

/-- `s / 1` is a unit in `KrasnerLocalization S` for every `s : S`. -/
theorem isUnit_mk (S : Submonoid R) (s : S) : IsUnit (mk S (s : R) 1) :=
  ⟨⟨mk S (s : R) 1, mk S 1 s, by
      rw [mk_mul, mul_one, one_mul]; exact mk_self S s,
    by rw [mk_mul, one_mul, mul_one]; exact mk_self S s⟩, rfl⟩

/-- Canonical localization map `r ↦ r / 1` as a `UnitalKrasnerHom`. -/
def mkHom (S : Submonoid R) : UnitalKrasnerHom R (KrasnerLocalization S) where
  toFun r := mk S r 1
  map_zero' := rfl
  map_one' := rfl
  map_mul' x y := by rw [mk_mul, mul_one]
  image_hadd' x y := by
    ext q
    simp only [Set.mem_image, mem_hadd_mk_iff, Submonoid.coe_one, mul_one]
    exact exists_congr fun z ↦ and_congr_right fun _ ↦ eq_comm

lemma mkHom_def (S : Submonoid R) : (mkHom S : R → KrasnerLocalization S) = fun r ↦ mk S r 1 := rfl

@[simp, grind =] theorem mkHom_apply (S : Submonoid R) (r : R) : mkHom S r = mk S r 1 := rfl

/-- Universal property of `KrasnerLocalization S`: any `UnitalKrasnerHom R T` inverting `S`
factors uniquely through `mkHom S`. -/
noncomputable def lift {T : Type v} [KrasnerHyperring T] (S : Submonoid R)
    (φ : UnitalKrasnerHom R T) (hφ : ∀ s : S, IsUnit (φ s)) :
    UnitalKrasnerHom (KrasnerLocalization S) T :=
  let uVal : S → T := fun s ↦ ↑(hφ s).unit
  let uInv : S → T := fun s ↦ ↑(hφ s).unit⁻¹
  have huVal_eq : ∀ s : S, uVal s = φ s := fun s ↦ (hφ s).unit_spec
  have hu_mul_inv : ∀ s : S, uVal s * uInv s = 1 := fun s ↦ Units.mul_inv (hφ s).unit
  have hinv_mul_u : ∀ s : S, uInv s * uVal s = 1 := fun s ↦ Units.inv_mul (hφ s).unit
  have hcomm_inv : ∀ (r : R) (s : S), uInv s * φ r = φ r * uInv s := fun r s ↦ by
    have hc : φ r * uVal s = uVal s * φ r := by
      rw [huVal_eq, ← φ.map_mul, mul_comm, φ.map_mul]
    calc uInv s * φ r
        = uInv s * (φ r * (uVal s * uInv s)) := by rw [hu_mul_inv, mul_one]
      _ = uInv s * ((φ r * uVal s) * uInv s) := by simp only [mul_assoc]
      _ = uInv s * ((uVal s * φ r) * uInv s) := by rw [hc]
      _ = (uInv s * uVal s) * φ r * uInv s := by simp only [mul_assoc]
      _ = φ r * uInv s := by rw [hinv_mul_u, one_mul]
  have hinv_mul : ∀ s₁ s₂ : S, uInv (s₁ * s₂) = uInv s₁ * uInv s₂ := fun s₁ s₂ ↦ by
    have hu : (hφ (s₁ * s₂)).unit = (hφ s₂).unit * (hφ s₁).unit := Units.ext (by
      change φ (s₁ * s₂) = φ s₂ * φ s₁; rw [mul_comm, φ.map_mul])
    change (↑(hφ (s₁ * s₂)).unit⁻¹ : T) = uInv s₁ * uInv s₂
    rw [hu, mul_inv_rev, Units.val_mul]
  let fn : KrasnerLocalization S → T := Quotient.lift (fun a : R × S ↦ φ a.1 * uInv a.2)
    fun a b ⟨u, hu⟩ ↦ by
      have hφu : (↑(hφ u).unit : T) * (φ a.1 * uVal b.2) =
          (↑(hφ u).unit : T) * (φ b.1 * uVal a.2) := by
        dsimp only [uVal]; simp only [(hφ _).unit_spec, ← φ.map_mul, hu]
      have hcancel := (Units.mul_right_inj (hφ u).unit).mp hφu
      calc φ a.1 * uInv a.2
          = (φ a.1 * uVal b.2) * uInv b.2 * uInv a.2 := by
              rw [mul_assoc (φ a.1), hu_mul_inv, mul_one]
        _ = (φ b.1 * uVal a.2) * uInv b.2 * uInv a.2 := by rw [hcancel]
        _ = φ b.1 * (uVal a.2 * uInv b.2) * uInv a.2 := by simp only [mul_assoc]
        _ = φ b.1 * (uInv b.2 * uVal a.2) * uInv a.2 := by
              rw [huVal_eq a.2, ← hcomm_inv]
        _ = φ b.1 * (uInv b.2 * (uVal a.2 * uInv a.2)) := by simp only [mul_assoc]
        _ = φ b.1 * uInv b.2 := by rw [hu_mul_inv, mul_one]
  { toFun := fn
    map_zero' := by change φ 0 * uInv 1 = 0; simp
    map_one' := by
      change φ 1 * uInv 1 = 1
      have h1 : (hφ 1).unit = 1 := Units.ext (by change φ 1 = 1; exact φ.map_one)
      change φ 1 * (↑(hφ 1).unit⁻¹ : T) = 1
      rw [h1]; simp
    map_mul' := KrasnerLocalization.ind₂ fun r₁ s₁ r₂ s₂ ↦ by
      change φ (r₁ * r₂) * uInv (s₁ * s₂) = (φ r₁ * uInv s₁) * (φ r₂ * uInv s₂)
      rw [φ.map_mul, hinv_mul]
      calc (φ r₁ * φ r₂) * (uInv s₁ * uInv s₂)
          = φ r₁ * (φ r₂ * uInv s₁) * uInv s₂ := by simp only [mul_assoc]
        _ = φ r₁ * (uInv s₁ * φ r₂) * uInv s₂ := by rw [hcomm_inv]
        _ = (φ r₁ * uInv s₁) * (φ r₂ * uInv s₂) := by simp only [mul_assoc]
    image_hadd' := KrasnerLocalization.ind₂ fun r₁ s₁ r₂ s₂ ↦ by
      have ha1 : φ r₁ * uInv s₁ = φ (r₁ * s₂) * uInv (s₁ * s₂) := by
        calc φ r₁ * uInv s₁
            = φ r₁ * (uVal s₂ * uInv s₂) * uInv s₁ := by rw [hu_mul_inv, mul_one]
          _ = (φ r₁ * uVal s₂) * (uInv s₂ * uInv s₁) := by simp only [mul_assoc]
          _ = (φ r₁ * φ s₂) * (uInv s₁ * uInv s₂) := by
                rw [huVal_eq, ← hinv_mul, mul_comm s₂ s₁, hinv_mul]
          _ = φ (r₁ * s₂) * uInv (s₁ * s₂) := by rw [φ.map_mul, hinv_mul]
      have ha2 : φ r₂ * uInv s₂ = φ (r₂ * s₁) * uInv (s₁ * s₂) := by
        calc φ r₂ * uInv s₂
            = φ r₂ * (uVal s₁ * uInv s₁) * uInv s₂ := by rw [hu_mul_inv, mul_one]
          _ = (φ r₂ * uVal s₁) * (uInv s₁ * uInv s₂) := by simp only [mul_assoc]
          _ = (φ r₂ * φ s₁) * (uInv s₁ * uInv s₂) := by rw [huVal_eq]
          _ = φ (r₂ * s₁) * uInv (s₁ * s₂) := by rw [φ.map_mul, hinv_mul]
      change fn '' HyperAdd.hadd (mk S r₁ s₁) (mk S r₂ s₂) =
        HyperAdd.hadd (φ r₁ * uInv s₁) (φ r₂ * uInv s₂)
      rw [ha1, ha2, ← NonUnitalKrasnerHyperring.hadd_mul, ← φ.image_hadd, Set.image_image]
      ext t
      simp only [Set.mem_image, mem_hadd_mk_iff]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, ht⟩; exact ⟨z, hz, ht⟩
      · rintro ⟨z, hz, ht⟩; exact ⟨mk S z (s₁ * s₂), ⟨z, hz, rfl⟩, ht⟩ }

@[simp, grind =] theorem lift_mk {T : Type v} [KrasnerHyperring T] (S : Submonoid R)
    (φ : UnitalKrasnerHom R T) (hφ : ∀ s : S, IsUnit (φ s)) (r : R) (s : S) :
    lift S φ hφ (mk S r s) = φ r * ↑(hφ s).unit⁻¹ := rfl

@[simp, grind =] theorem lift_comp_mkHom {T : Type v} [KrasnerHyperring T] (S : Submonoid R)
    (φ : UnitalKrasnerHom R T) (hφ : ∀ s : S, IsUnit (φ s)) :
    (lift S φ hφ).comp (mkHom S) = φ := by
  ext r; change φ r * ↑(hφ 1).unit⁻¹ = φ r
  have h1 : (hφ 1).unit = 1 := Units.ext (by change φ 1 = 1; exact φ.map_one)
  rw [h1]; simp

theorem lift_unique {T : Type v} [KrasnerHyperring T] {S : Submonoid R}
    {φ : UnitalKrasnerHom R T} (hφ : ∀ s : S, IsUnit (φ s))
    {ψ : UnitalKrasnerHom (KrasnerLocalization S) T} (hψ : ψ.comp (mkHom S) = φ) :
    ψ = lift S φ hφ := by
  ext q; refine KrasnerLocalization.ind (fun r s ↦ ?_) q
  have hψr : ψ (mk S r 1) = φ r := DFunLike.congr_fun hψ r
  have hψs : ψ (mk S (s : R) 1) = ↑(hφ s).unit :=
    (DFunLike.congr_fun hψ (s : R)).trans (hφ s).unit_spec.symm
  calc ψ (mk S r s) = ψ (mk S r s) * 1 := (mul_one _).symm
    _ = (ψ (mk S r s) * ψ (mk S (s : R) 1)) * ↑(hφ s).unit⁻¹ := by
          rw [mul_assoc, hψs, Units.mul_inv, mul_one]
    _ = ψ (mk S r 1) * ↑(hφ s).unit⁻¹ := by rw [← ψ.map_mul, mk_mul_mk_self]
    _ = lift S φ hφ (mk S r s) := by rw [hψr, lift_mk]

/-- Extended hyperideal `S⁻¹ I` of `KrasnerLocalization S` generated by `I : Hyperideal R`. -/
def mapIdeal (S : Submonoid R) (I : Hyperideal R) : Hyperideal (KrasnerLocalization S) where
  carrier := {q | ∃ a ∈ I, ∃ s : S, q = mk S a s}
  zero_mem' := ⟨0, I.zero_mem, 1, by
    change (0 : KrasnerLocalization S) = mk S 0 1; exact (mk_zero S 1).symm⟩
  hadd_subset' {q₁ q₂} hq₁ hq₂ q hq := by
    rcases hq₁ with ⟨a₁, ha₁, s₁, rfl⟩; rcases hq₂ with ⟨a₂, ha₂, s₂, rfl⟩
    rcases mem_hadd_mk_iff.mp (show q ∈ HyperAdd.hadd (mk S a₁ s₁) (mk S a₂ s₂) from hq) with
      ⟨z, hz, rfl⟩
    exact ⟨z, I.hadd_subset (I.mul_right_mem s₂ ha₁) (I.mul_right_mem s₁ ha₂) hz, s₁ * s₂, rfl⟩
  neg_mem' {q} hq := let ⟨a, ha, s, heq⟩ := hq
    ⟨-a, I.neg_mem ha, s, by rw [heq]; rfl⟩
  mul_left_mem' := KrasnerLocalization.ind fun r t {q} hq ↦
    let ⟨a, ha, s, heq⟩ := hq
    ⟨r * a, I.mul_left_mem r ha, t * s, by rw [heq]; rfl⟩
  mul_right_mem' {q} r hq := let ⟨a, ha, s, heq⟩ := hq
    KrasnerLocalization.ind (fun u t ↦
      ⟨a * u, I.mul_right_mem u ha, s * t, by rw [heq]; rfl⟩) r

@[simp, grind =] theorem mem_mapIdeal {S : Submonoid R} {I : Hyperideal R}
    {q : KrasnerLocalization S} :
    q ∈ mapIdeal S I ↔ ∃ a ∈ I, ∃ s : S, q = mk S a s := Iff.rfl

theorem mk_mem_mapIdeal {S : Submonoid R} {I : Hyperideal R} {a : R} (ha : a ∈ I) (s : S) :
    mk S a s ∈ mapIdeal S I := ⟨a, ha, s, rfl⟩

theorem mk_mem_mapIdeal_iff {S : Submonoid R} {I : Hyperideal R} {r : R} {s : S} :
    mk S r s ∈ mapIdeal S I ↔ ∃ u : S, (u : R) * r ∈ I := by
  refine ⟨fun ⟨a, ha, t, heq⟩ ↦ ?_, fun ⟨u, huI⟩ ↦ ?_⟩
  · rcases mk_eq_mk_iff.mp heq with ⟨u, hu⟩
    refine ⟨u * t, ?_⟩
    have hmul : ((u * t : S) : R) * r = ((u : R) * s) * a := by
      calc ((u * t : S) : R) * r = (u : R) * (r * t) := by simp [mul_left_comm, mul_comm]
        _ = (u : R) * (a * s) := hu
        _ = ((u : R) * s) * a := by simp [mul_left_comm, mul_comm]
    rw [hmul]; exact I.mul_left_mem _ ha
  · exact ⟨(u : R) * r, huI, u * s, mk_eq_mk_iff.mpr ⟨1, by simp [mul_left_comm, mul_comm]⟩⟩

theorem mapIdeal_mono (S : Submonoid R) {I J : Hyperideal R} (h : I ≤ J) :
    mapIdeal S I ≤ mapIdeal S J := fun _ ⟨a, ha, s, hq⟩ ↦ ⟨a, h ha, s, hq⟩

theorem mapIdeal_eq_top_iff (S : Submonoid R) (I : Hyperideal R) :
    mapIdeal S I = ⊤ ↔ ¬ Disjoint (I : Set R) S := by
  rw [Hyperideal.eq_top_iff_one_mem, Set.not_disjoint_iff]
  refine ⟨fun h1 ↦ ?_, fun ⟨s, hsI, hsS⟩ ↦ ?_⟩
  · rcases mem_mapIdeal.mp h1 with ⟨a, haI, s, heq⟩
    have heq' : mk S 1 1 = mk S a s := heq
    rcases mk_eq_mk_iff.mp heq' with ⟨u, hu⟩
    have hus : ((u * s : S) : R) = (u : R) * a := by
      simpa only [Submonoid.coe_mul, one_mul, OneMemClass.coe_one, mul_one] using hu
    exact ⟨((u * s : S) : R), hus ▸ I.mul_left_mem u haI, (u * s).property⟩
  · have h1 : (1 : KrasnerLocalization S) = mk S s ⟨s, hsS⟩ := (mk_self S ⟨s, hsS⟩).symm
    rw [h1]; exact mk_mem_mapIdeal hsI ⟨s, hsS⟩

theorem nilradical_eq_mapIdeal (S : Submonoid R) :
    Hyperideal.nilradical (KrasnerLocalization S) = mapIdeal S (Hyperideal.nilradical R) := by
  ext q; refine KrasnerLocalization.ind (fun r s ↦ ?_) q
  change mk S r s ∈ Hyperideal.nilradical (KrasnerLocalization S) ↔
    mk S r s ∈ mapIdeal S (Hyperideal.nilradical R)
  rw [Hyperideal.mem_nilradical_iff, mk_mem_mapIdeal_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨u, n, hun⟩ ↦ ⟨n, ?_⟩⟩
  · rw [mk_pow, mk_eq_zero_iff] at hn; rcases hn with ⟨u, hu⟩
    refine ⟨u, n + 1, ?_⟩
    calc ((u : R) * r) ^ (n + 1)
        = ((u : R) ^ n * r) * ((u : R) * r ^ n) := by rw [mul_pow, pow_succ, pow_succ]; ac_rfl
      _ = 0 := by rw [hu, mul_zero]
  · rw [mk_pow, mk_eq_zero_iff]
    exact ⟨u ^ n, by
      have hpow : ((u ^ n : S) : R) = (u : R) ^ n := by
        clear hun
        induction n with
        | zero => simp
        | succ k ih => rw [pow_succ, Submonoid.coe_mul, ih, pow_succ]
      rw [hpow, ← mul_pow, hun]⟩

/-- Underlying non-unital `KrasnerHom` of `mkHom S`. -/
def locKrasnerHom (S : Submonoid R) : KrasnerHom R (KrasnerLocalization S) where
  toFun r := mk S r 1
  map_zero' := (mkHom S).map_zero
  image_hadd' := (mkHom S).image_hadd
  map_mul' := (mkHom S).map_mul

lemma mapIdeal_comap_eq {S : Submonoid R} (Q : Hyperideal (KrasnerLocalization S)) :
    mapIdeal S (Hyperideal.comap (locKrasnerHom S) Q) = Q := by
  refine le_antisymm ?_ fun q hq ↦ KrasnerLocalization.ind (fun r s hq ↦ ?_) q hq
  · rintro _ ⟨a, ha, s, rfl⟩
    rw [show mk S a s = mk S a 1 * mk S 1 s by rw [mk_mul, mul_one, one_mul]]
    exact Q.mul_right_mem _ ha
  · refine mk_mem_mapIdeal ?_ s
    change mk S r 1 ∈ Q; rw [← mk_mul_mk_self S r s]; exact Q.mul_right_mem _ hq

lemma mapIdeal_isPrime {S : Submonoid R} {P : Hyperideal R} (hP : P.IsPrime)
    (hdisj : Disjoint (P : Set R) S) : (mapIdeal S P).IsPrime := by
  refine Hyperideal.isPrime_iff_mem_mul.mpr
    ⟨fun htop ↦ (mapIdeal_eq_top_iff S P).mp htop hdisj, ?_⟩
  refine KrasnerLocalization.ind₂ fun r₁ s₁ r₂ s₂ hab ↦ ?_
  change mk S (r₁ * r₂) (s₁ * s₂) ∈ mapIdeal S P at hab
  rw [mk_mem_mapIdeal_iff] at hab; rcases hab with ⟨u, hu⟩
  rcases (Hyperideal.isPrime_iff_mem_mul.mp hP).2 u (r₁ * r₂) hu with huP | hrP
  · exact False.elim (Set.disjoint_left.mp hdisj huP u.property)
  · exact ((Hyperideal.isPrime_iff_mem_mul.mp hP).2 r₁ r₂ hrP).imp
      (fun h ↦ mk_mem_mapIdeal h s₁) (fun h ↦ mk_mem_mapIdeal h s₂)

lemma comap_mkHom_isPrime {S : Submonoid R}
    {Q : Hyperideal (KrasnerLocalization S)} (hQ : Q.IsPrime) :
    (Hyperideal.comap (locKrasnerHom S) Q).IsPrime := by
  refine Hyperideal.isPrime_iff_mem_mul.mpr ⟨fun htop ↦ hQ.1 ?_, fun a b hab ↦ ?_⟩
  · have h1 : (1 : R) ∈ Hyperideal.comap (locKrasnerHom S) Q := by rw [htop]; trivial
    exact Hyperideal.eq_top_iff_one_mem.mpr h1
  · have hab' : mk S a 1 * mk S b 1 ∈ Q := by rw [mk_mul, mul_one]; exact hab
    exact (Hyperideal.isPrime_iff_mem_mul.mp hQ).2 (mk S a 1) (mk S b 1) hab'

lemma comap_mkHom_disjoint {S : Submonoid R}
    {Q : Hyperideal (KrasnerLocalization S)} (hQ : Q.IsPrime) :
    Disjoint (Hyperideal.comap (locKrasnerHom S) Q : Set R) (S : Set R) := by
  rw [Set.disjoint_left]
  intro s hsP hsS
  have h1 : (1 : KrasnerLocalization S) ∈ Q := by
    have hmul : mk S s 1 * mk S 1 ⟨s, hsS⟩ = 1 := by
      rw [mk_mul, mul_one, one_mul]; exact mk_self S ⟨s, hsS⟩
    exact hmul ▸ Q.mul_right_mem _ hsP
  exact hQ.1 (Hyperideal.eq_top_iff_one_mem.mpr h1)

lemma comap_mapIdeal_eq {S : Submonoid R} {P : Hyperideal R} (hP : P.IsPrime)
    (hdisj : Disjoint (P : Set R) S) :
    Hyperideal.comap (locKrasnerHom S) (mapIdeal S P) = P := by
  ext x; change mk S x 1 ∈ mapIdeal S P ↔ x ∈ P
  rw [mk_mem_mapIdeal_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hx ↦ ⟨1, by simpa using hx⟩⟩
  rcases (Hyperideal.isPrime_iff_mem_mul.mp hP).2 u x hu with huP | hxP
  · exact False.elim (Set.disjoint_left.mp hdisj huP u.property)
  · exact hxP

/-- Order isomorphism between prime hyperideals of `R` disjoint from `S` and prime hyperideals
of `KrasnerLocalization S`. -/
def primeOrderIso (S : Submonoid R) :
    {P : Hyperideal R // P.IsPrime ∧ Disjoint (P : Set R) S} ≃o
      {Q : Hyperideal (KrasnerLocalization S) // Q.IsPrime} where
  toFun P := ⟨mapIdeal S P.val, mapIdeal_isPrime P.property.1 P.property.2⟩
  invFun Q := ⟨Hyperideal.comap (locKrasnerHom S) Q.val,
    comap_mkHom_isPrime Q.property, comap_mkHom_disjoint Q.property⟩
  left_inv P := Subtype.ext (comap_mapIdeal_eq P.property.1 P.property.2)
  right_inv Q := Subtype.ext (mapIdeal_comap_eq Q.val)
  map_rel_iff' {P₁ P₂} :=
    ⟨fun h ↦ by
      have h' : Hyperideal.comap (locKrasnerHom S) (mapIdeal S P₁.val) ≤
          Hyperideal.comap (locKrasnerHom S) (mapIdeal S P₂.val) := fun _ hx ↦ h hx
      rwa [comap_mapIdeal_eq P₁.property.1 P₁.property.2, comap_mapIdeal_eq P₂.property.1
          P₂.property.2] at h',
    fun h ↦ mapIdeal_mono S h⟩

end Hyperring

/-- Multiplicative submonoid of nonzero elements in an integral Krasner hyperdomain. -/
def nonZeroSubmonoid (R : Type u) [CommKrasnerHyperring R] [IsKrasnerDomain R] :
    Submonoid R where
  carrier := {x : R | x ≠ 0}
  one_mem' := one_ne_zero
  mul_mem' ha hb := mul_ne_zero ha hb

@[simp, grind =] theorem mem_nonZeroSubmonoid {R : Type u} [CommKrasnerHyperring R]
    [IsKrasnerDomain R] {x : R} : x ∈ nonZeroSubmonoid R ↔ x ≠ 0 := Iff.rfl

private lemma domain_mul_left_cancel {R : Type u} [CommKrasnerHyperring R] [IsKrasnerDomain R]
    {u a b : R} (hu0 : u ≠ 0) (h : u * a = u * b) : a = b := by
  have h0 : (0 : R) ∈ (u * ·) '' HyperAdd.hadd a (-b) := by
    rw [NonUnitalKrasnerHyperring.mul_hadd, NonUnitalKrasnerHyperring.mul_neg, h]
    exact Polygroup.zero_mem_hadd_neg (u * b)
  rcases h0 with ⟨z, hz, huz⟩
  have hz0 : z = 0 := (mul_eq_zero.mp huz).resolve_left hu0
  rw [hz0, Polygroup.zero_mem_hadd_iff, neg_inj] at hz
  exact hz.symm

/-- Hyperfield of fractions `KrasnerLocalization (nonZeroSubmonoid R)` of a Krasner domain. -/
noncomputable instance instKrasnerHyperfieldFraction {R : Type u} [CommKrasnerHyperring R]
    [IsKrasnerDomain R] : KrasnerHyperfield (KrasnerLocalization (nonZeroSubmonoid R)) :=
  let S := nonZeroSubmonoid R
  let invFn : R × S → KrasnerLocalization S := fun a ↦
    by classical exact if ha : a.1 = 0 then 0 else mk S a.2.val ⟨a.1, ha⟩
  let invMap : KrasnerLocalization S → KrasnerLocalization S :=
    Quotient.lift invFn fun a b ⟨u, hu⟩ ↦ by
      classical
      have hab : a.1 * b.2 = b.1 * a.2 := domain_mul_left_cancel u.property hu
      dsimp only [invFn]
      split_ifs with ha hb hb
      · rfl
      · exfalso; exact hb ((mul_eq_zero.mp
          (by rw [← hab, ha, zero_mul])).resolve_right a.2.property)
      · exfalso; exact ha ((mul_eq_zero.mp (by rw [hab, hb, zero_mul])).resolve_right b.2.property)
      · exact mk_eq_mk_iff.mpr ⟨1, by
          simp only [OneMemClass.coe_one, one_mul]
          rw [mul_comm (a.2 : R) b.1, mul_comm (b.2 : R) a.1, hab]⟩
  { instCommKrasnerHyperring S with
    inv := invMap
    exists_pair_ne := ⟨1, 0, fun h ↦ by
      rcases mk_eq_mk_iff.mp h with ⟨u, hu⟩
      simp only [OneMemClass.coe_one, mul_one, mul_zero] at hu; exact u.property hu⟩
    inv_zero := by
      classical
      change invFn (0, 1) = 0
      dsimp only [invFn]; split_ifs with h
      · rfl
      · exact absurd rfl h
    mul_inv_cancel := KrasnerLocalization.ind fun r s hq ↦ by
      classical
      have hr : r ≠ 0 := fun hr0 ↦ hq (by change mk S r s = mk S 0 1; rw [hr0]; exact mk_zero S s)
      change mk S r s * invFn (r, s) = 1
      dsimp only [invFn]
      split_ifs with h
      · exact absurd h hr
      · rw [mk_mul]; exact mk_eq_mk_iff.mpr ⟨1, by simp [mul_comm]⟩ }

end KrasnerLocalization

section ConcreteWitness

private lemma discreteHyper_int_powers_two_eq
    {u : Submonoid.powers (⟨(2 : ℤ)⟩ : DiscreteHyper ℤ)} {a b : ℤ}
    (h : (u : DiscreteHyper ℤ) * ⟨a⟩ = (u : DiscreteHyper ℤ) * ⟨b⟩) : a = b := by
  rcases (Submonoid.mem_powers_iff (u : DiscreteHyper ℤ) ⟨(2 : ℤ)⟩).mp u.property with ⟨k, hk⟩
  have hval := congrArg DiscreteHyper.val h
  have hpow : (u : DiscreteHyper ℤ).val = (2 : ℤ) ^ k := by
    rw [← hk]; clear hk; induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, DiscreteHyper.val_mul, ih]; rfl
  rw [DiscreteHyper.val_mul, DiscreteHyper.val_mul, hpow] at hval
  exact mul_left_cancel₀ (pow_ne_zero k (by decide)) hval

/-- Concrete nontrivial localization witness on `DiscreteHyper ℤ` at `Submonoid.powers ⟨2⟩`. -/
theorem exists_krasnerLocalization_discreteHyper_int_powers_two :
    let S := Submonoid.powers (⟨(2 : ℤ)⟩ : DiscreteHyper ℤ)
    Nontrivial (KrasnerLocalization S) ∧ ¬ IsUnit (⟨(2 : ℤ)⟩ : DiscreteHyper ℤ) ∧
      IsUnit (KrasnerLocalization.mkHom S ⟨(2 : ℤ)⟩) ∧
      Function.Injective (KrasnerLocalization.mkHom S) ∧
      ∃ q : KrasnerLocalization S, q ∉ Set.range (KrasnerLocalization.mkHom S) := by
  let S := Submonoid.powers (⟨(2 : ℤ)⟩ : DiscreteHyper ℤ)
  have h10 : (1 : KrasnerLocalization S) ≠ 0 := fun h ↦ by
    rcases KrasnerLocalization.mk_eq_mk_iff.mp h with ⟨u, hu⟩
    have hu' : (u : DiscreteHyper ℤ) * ⟨1⟩ = (u : DiscreteHyper ℤ) * ⟨0⟩ := by
      simpa only [DiscreteHyper.mk_one, DiscreteHyper.mk_zero, OneMemClass.coe_one, mul_one,
        mul_zero] using hu
    exact absurd (discreteHyper_int_powers_two_eq hu') (by decide)
  have hnotunit : ¬ IsUnit (⟨(2 : ℤ)⟩ : DiscreteHyper ℤ) := by
    rintro ⟨u, hu⟩
    have hmul : (u : DiscreteHyper ℤ) * (↑u⁻¹ : DiscreteHyper ℤ) = 1 := Units.mul_inv u
    rw [hu] at hmul
    have hval := congrArg DiscreteHyper.val hmul
    change (2 : ℤ) * (↑u⁻¹ : DiscreteHyper ℤ).val = 1 at hval; omega
  have hinj : Function.Injective (KrasnerLocalization.mkHom S) := by
    rintro ⟨a⟩ ⟨b⟩ h
    simp only [KrasnerLocalization.mkHom_apply] at h
    rcases KrasnerLocalization.mk_eq_mk_iff.mp h with ⟨u, hu⟩
    simp only [OneMemClass.coe_one, mul_one] at hu
    exact DiscreteHyper.ext (discreteHyper_int_powers_two_eq hu)
  refine ⟨⟨⟨1, 0, h10⟩⟩, hnotunit,
    by simpa only [KrasnerLocalization.mkHom_apply] using
      KrasnerLocalization.isUnit_mk S ⟨⟨(2 : ℤ)⟩, Submonoid.mem_powers _⟩,
    hinj, KrasnerLocalization.mk S ⟨1⟩ ⟨⟨(2 : ℤ)⟩, Submonoid.mem_powers _⟩, ?_⟩
  rintro ⟨⟨n⟩, hn⟩
  simp only [KrasnerLocalization.mkHom_apply] at hn
  rcases KrasnerLocalization.mk_eq_mk_iff.mp hn with ⟨u, hu⟩
  have heq : n * 2 = 1 * 1 := discreteHyper_int_powers_two_eq hu
  omega

end ConcreteWitness

end
