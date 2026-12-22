module

public import PaperLib.RingTheory.BigCohenMacaulay.CyclicPurity
public import Mathlib.Algebra.DualNumber
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Order.CompleteSublattice
public import TauCeti.Algebra.CharP.Frobenius.PowRingHom
public import TauCeti.RingTheory.Frobenius.Splitting

/-!
# Frobenius Splittings of Commutative Rings: Permanence, Localization, and Compatible Ideals

For a prime `p` and commutative ring `R`, a Frobenius splitting (`TauCeti.FrobeniusSplitting R p`)
is an additive map `σ : R → R` with `(p : R) = 0`, `σ(a^p b) = a σ(b)`, and `σ(1) = 1`. We develop
iterates, quotient uniqueness, `p`-perfect uniqueness under `(p : A) = 0`, `Ring.IsFrobeniusSplit`,
permanence, localization, the complete sublattice and prime stability of compatible ideals,
`Polynomial.perfectSplitting k p`, and `[Nontrivial]` witnesses.

## Main declarations

* `TauCeti.FrobeniusSplitting`: `pow_toAddMonoidHom_apply`, `iterate_apply_pow_mul`,
  `iterate_apply_one`, `iterate_apply_pow_eq`, `pow_pow_injective`, `pow_injective`,
  `IsCompatible.quotient_fn_unique`, `IsCompatible.quotient_unique`,
  `IsCompatible.isCompatible_map_quotient_mk_iff`, `ofPerfectOfNatCastEqZero`,
  `pow_ofPerfectOfNatCastEqZero_apply`, `ofPerfectOfNatCastEqZero_eq_ofPerfect`,
  `isCompatible_ofPerfectOfNatCastEqZero_iff`, `eq_of_perfectRing`,
  `uniqueOfPerfectOfNatCastEqZero`, `instUniqueOfPerfect`.
* `Ring`: `IsFrobeniusSplit`, `isFrobeniusSplit_iff`, `IsFrobeniusSplit.of_splitting`,
  `IsFrobeniusSplit.splitting`, `IsFrobeniusSplit.char_eq_zero`, `IsFrobeniusSplit.isReduced`,
  `IsFrobeniusSplit.of_perfectRing`, `IsFrobeniusSplit.of_perfectRing_of_natCast_eq_zero`,
  `IsFrobeniusSplit.of_subsingleton`, `IsFrobeniusSplit.of_isLinearlySplit`,
  `IsFrobeniusSplit.quotient`, `isFrobeniusSplit_prod_iff`, `isFrobeniusSplit_pi_iff`,
  `IsFrobeniusSplit.of_isLocalization`; `RingEquiv.isFrobeniusSplit_iff`.
* `TauCeti.FrobeniusSplitting`: `ofSubsingleton`, `equivCongr`, `isCompatible_equivCongr_iff`,
  `ofLinearRetraction`, `ofIsLinearlySplit`, `prod`, `fst`, `snd`, `prodEquiv`, `pi`, `projPi`,
  `piEquiv`, `localization`, `localization_mk'`, `localization_algebraMap`, `localization_unique`,
  `IsCompatible.map_localization`, `compatibleSublattice`, `isCompatible_annihilator`,
  `isCompatible_of_mem_associatedPrimes_self`; `IsCompatible`: `sInf`, `sSup`, `iSup`,
  `radical_mul_eq_inf`, `colon`, `of_mem_associatedPrimes`, `of_mem_minimalPrimes_of_finite`,
  `of_mem_minimalPrimes`.
* `Polynomial`: `perfectSplitting`, `coeff_perfectSplitting`,
  `isCompatible_perfectSplitting_span_X`, `zmodSplitting`, `isCompatible_zmodSplitting_span_X`,
  `isMaximal_span_X_sub_one_zmod`, `not_isCompatible_zmodSplitting_span_X_sub_one`,
  `isFrobeniusSplit_zmod_nontrivial`; `DualNumber.not_isFrobeniusSplit_zmod_nontrivial`.
-/

@[expose] public section

/-! ### 1. Iterates, quotient uniqueness, perfect rings, and `Ring.IsFrobeniusSplit` -/

namespace TauCeti.FrobeniusSplitting

section Subsingleton

variable (R : Type*) [CommRing R] [Subsingleton R] (p : ℕ) [Fact p.Prime]

/-- The unique Frobenius splitting of a subsingleton (zero) commutative ring at prime `p`. -/
def ofSubsingleton : FrobeniusSplitting R p :=
  ⟨Subsingleton.elim _ _, 0, fun _ _ ↦ Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- Definitional formula for `TauCeti.FrobeniusSplitting.ofSubsingleton`. -/
theorem ofSubsingleton_def : (ofSubsingleton R p : R → R) = 0 := rfl

/-- Evaluation of `TauCeti.FrobeniusSplitting.ofSubsingleton` on any element is `0`. -/
@[simp, grind =] theorem ofSubsingleton_apply (r : R) : ofSubsingleton R p r = 0 := rfl

/-- On a subsingleton ring, there is a unique Frobenius splitting. -/
instance instUniqueOfSubsingleton : Unique (FrobeniusSplitting R p) :=
  ⟨⟨ofSubsingleton R p⟩, fun _ ↦ ext fun _ ↦ Subsingleton.elim _ _⟩

end Subsingleton

section BasicConsequences

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]

/-- Applying `(σ.toAddMonoidHom : AddMonoid.End R) ^ e` equals the `e`-fold iterate `(⇑σ)^[e]`. -/
@[simp, grind =]
theorem pow_toAddMonoidHom_apply (σ : FrobeniusSplitting R p) (e : ℕ) (a : R) :
    (@HPow.hPow (AddMonoid.End R) ℕ (AddMonoid.End R) _ σ.toAddMonoidHom e) a = (⇑σ)^[e] a := rfl

/-- Iterated `p^{-e}`-linearity of `(⇑σ)^[e]`: `(⇑σ)^[e] (a ^ (p ^ e) * b) = a * (⇑σ)^[e] b`. -/
@[grind =]
theorem iterate_apply_pow_mul (σ : FrobeniusSplitting R p) (e : ℕ) (a b : R) :
    (⇑σ)^[e] (a ^ (p ^ e) * b) = a * (⇑σ)^[e] b := by
  induction e generalizing a b with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_succ_apply, pow_succ, pow_mul, σ.map_pow_mul, ih,
      Function.iterate_succ_apply]

/-- Normalization of `(⇑σ)^[e]` at `1`: `(⇑σ)^[e] 1 = 1`. -/
@[grind =]
theorem iterate_apply_one (σ : FrobeniusSplitting R p) (e : ℕ) : (⇑σ)^[e] 1 = 1 :=
  Function.iterate_fixed (map_one σ) e

/-- Iterated retraction law: `(⇑σ)^[e] (a ^ (p ^ e)) = a` for all `e : ℕ` and `a : R`. -/
@[grind =]
theorem iterate_apply_pow_eq (σ : FrobeniusSplitting R p) (e : ℕ) (a : R) :
    (⇑σ)^[e] (a ^ (p ^ e)) = a := by
  simpa only [mul_one, σ.iterate_apply_one] using σ.iterate_apply_pow_mul e a 1

/-- For any `σ : FrobeniusSplitting R p` (including `R = {0}`), `a ↦ a ^ (p ^ e)` is injective. -/
theorem pow_pow_injective (σ : FrobeniusSplitting R p) (e : ℕ) :
    Function.Injective (fun a : R ↦ a ^ (p ^ e)) :=
  Function.LeftInverse.injective (σ.iterate_apply_pow_eq e)

/-- For any `σ : FrobeniusSplitting R p` (including `R = {0}`), `a ↦ a ^ p` is injective. -/
theorem pow_injective (σ : FrobeniusSplitting R p) : Function.Injective (fun a : R ↦ a ^ p) :=
  Function.LeftInverse.injective σ.apply_pow

/-- `⇑hI.quotient` is the unique map `(R ⧸ I) → (R ⧸ I)` descended from `σ` along `mk I`. -/
theorem IsCompatible.quotient_fn_unique {σ : FrobeniusSplitting R p} {I : Ideal R}
    (hI : σ.IsCompatible I) {f : (R ⧸ I) → (R ⧸ I)}
    (hf : ∀ r : R, f (Ideal.Quotient.mk I r) = Ideal.Quotient.mk I (σ r)) : f = ⇑hI.quotient := by
  funext q; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q; rw [hf, hI.quotient_mk]

/-- `hI.quotient` is the unique Frobenius splitting on `R ⧸ I` commuting with `Quotient.mk I`. -/
theorem IsCompatible.quotient_unique {σ : FrobeniusSplitting R p} {I : Ideal R}
    (hI : σ.IsCompatible I) {τ : FrobeniusSplitting (R ⧸ I) p}
    (hτ : ∀ r : R, τ (Ideal.Quotient.mk I r) = Ideal.Quotient.mk I (σ r)) : τ = hI.quotient :=
  ext (congr_fun (hI.quotient_fn_unique hτ))

/-- For `σ`-compatible `I ≤ J`, `J / I` is `hI.quotient`-compatible iff `J` is `σ`-compatible. -/
theorem IsCompatible.isCompatible_map_quotient_mk_iff {σ : FrobeniusSplitting R p} {I : Ideal R}
    (hI : σ.IsCompatible I) {J : Ideal R} (hIJ : I ≤ J) :
    hI.quotient.IsCompatible (J.map (Ideal.Quotient.mk I)) ↔ σ.IsCompatible J := by
  rw [hI.quotient_isCompatible_iff, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_of_le_left hIJ]

end BasicConsequences

section PerfectOfNatCastEqZero

variable {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime]

private lemma bijective_powRingHom (hp : (p : A) = 0) [PerfectRing A p] :
    Function.Bijective (TauCeti.powRingHom A p hp) :=
  (funext (TauCeti.powRingHom_apply hp) : ⇑(TauCeti.powRingHom A p hp) = fun x : A ↦ x ^ p) ▸
    PerfectRing.bijective_frobenius

/-- Canonical inverse-Frobenius splitting on any `p`-perfect commutative ring `A` satisfying
`(p : A) = 0` (including `A = {0}`), built from `TauCeti.powRingHom A p hp`. -/
noncomputable def ofPerfectOfNatCastEqZero (hp : (p : A) = 0) [PerfectRing A p] :
    FrobeniusSplitting A p :=
  have hbij : Function.Bijective (TauCeti.powRingHom A p hp) := by exact bijective_powRingHom hp
  let e : A ≃+* A := RingEquiv.ofBijective (TauCeti.powRingHom A p hp) hbij
  { char_eq_zero := hp, toAddMonoidHom := e.symm.toAddMonoidHom, map_one' := e.symm.map_one
    map_pow_mul' := fun a b ↦ (e.symm.map_mul (a ^ p) b).trans <|
      congrArg (· * e.symm b)
        (by rw [← TauCeti.powRingHom_apply hp a]; exact e.symm_apply_apply a) }

/-- Definitional formula for `TauCeti.FrobeniusSplitting.ofPerfectOfNatCastEqZero`. -/
theorem ofPerfectOfNatCastEqZero_def (hp : (p : A) = 0) [PerfectRing A p] :
    (ofPerfectOfNatCastEqZero hp : A → A) =
      ⇑(RingEquiv.ofBijective (TauCeti.powRingHom A p hp)
        (by exact bijective_powRingHom hp)).symm := rfl

/-- Applying `ofPerfectOfNatCastEqZero hp` extracts the unique `p`-th root in `A`. -/
@[simp, grind =]
theorem pow_ofPerfectOfNatCastEqZero_apply (hp : (p : A) = 0) [PerfectRing A p] (a : A) :
    (ofPerfectOfNatCastEqZero hp a) ^ p = a := by
  rw [← TauCeti.powRingHom_apply hp]
  exact (RingEquiv.ofBijective (TauCeti.powRingHom A p hp)
    (bijective_powRingHom hp)).apply_symm_apply a

/-- When `[CharP A p]` holds, `ofPerfectOfNatCastEqZero hp` coincides with `ofPerfect`. -/
theorem ofPerfectOfNatCastEqZero_eq_ofPerfect [CharP A p] (hp : (p : A) = 0) [PerfectRing A p] :
    ofPerfectOfNatCastEqZero hp = ofPerfect := by
  ext a; apply (PerfectRing.bijective_frobenius (R := A) (p := p)).1
  dsimp only; rw [pow_ofPerfectOfNatCastEqZero_apply, ofPerfect_apply, frobeniusEquiv_symm_pow_p]

/-- On a `p`-perfect ring with `(p : A) = 0`, compatibility with inverse Frobenius ↔ radical. -/
@[simp, grind =]
theorem isCompatible_ofPerfectOfNatCastEqZero_iff (hp : (p : A) = 0) [PerfectRing A p]
    (I : Ideal A) : (ofPerfectOfNatCastEqZero hp).IsCompatible I ↔ I.IsRadical := by
  refine ⟨fun h ↦ h.isRadical, fun h ↦ (isCompatible_iff _ I).mpr fun a ha ↦ ?_⟩
  apply (Ideal.isRadical_iff_pow_one_lt p (Fact.out : p.Prime).one_lt).mp h
  rwa [pow_ofPerfectOfNatCastEqZero_apply]

/-- Any two Frobenius splittings at `p` on a `p`-perfect commutative ring `A` are equal. -/
theorem eq_of_perfectRing [PerfectRing A p] (σ τ : FrobeniusSplitting A p) : σ = τ := by
  ext y; obtain ⟨x, rfl⟩ := (PerfectRing.bijective_frobenius (R := A) (p := p)).2 y
  rw [σ.apply_pow, τ.apply_pow]

/-- Unique Frobenius splitting on a `p`-perfect ring with `(p : A) = 0` (including `A = {0}`). -/
@[instance_reducible]
noncomputable def uniqueOfPerfectOfNatCastEqZero (hp : (p : A) = 0) [PerfectRing A p] :
    Unique (FrobeniusSplitting A p) :=
  ⟨⟨ofPerfectOfNatCastEqZero hp⟩, fun σ ↦ eq_of_perfectRing σ _⟩

/-- On a `p`-perfect ring of prime characteristic `p`, `ofPerfect` is the unique splitting. -/
noncomputable instance instUniqueOfPerfect [CharP A p] [PerfectRing A p] :
    Unique (FrobeniusSplitting A p) := ⟨⟨ofPerfect⟩, fun σ ↦ eq_of_perfectRing σ _⟩

end PerfectOfNatCastEqZero

end TauCeti.FrobeniusSplitting

namespace Ring

section Basic

variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime]

/-- Mixin typeclass asserting that `R` admits a Frobenius splitting at prime `p`. -/
class IsFrobeniusSplit : Prop where
  /-- Existence of a Frobenius splitting on `R` at prime `p`. -/
  nonempty_splitting : Nonempty (TauCeti.FrobeniusSplitting R p)

/-- Equivalence between `Ring.IsFrobeniusSplit R p` and `Nonempty (TauCeti.FrobeniusSplitting R p)`.
-/
@[simp, grind =]
theorem isFrobeniusSplit_iff :
    IsFrobeniusSplit R p ↔ Nonempty (TauCeti.FrobeniusSplitting R p) :=
  ⟨fun h ↦ h.nonempty_splitting, fun h ↦ ⟨h⟩⟩

variable {R p} in
/-- Construct `Ring.IsFrobeniusSplit R p` from an explicit `TauCeti.FrobeniusSplitting R p`. -/
theorem IsFrobeniusSplit.of_splitting (σ : TauCeti.FrobeniusSplitting R p) :
    IsFrobeniusSplit R p := ⟨⟨σ⟩⟩

/-- Chosen Frobenius splitting on a ring satisfying `Ring.IsFrobeniusSplit R p`. -/
noncomputable def IsFrobeniusSplit.splitting [IsFrobeniusSplit R p] :
    TauCeti.FrobeniusSplitting R p := (IsFrobeniusSplit.nonempty_splitting (R := R) (p := p)).some

/-- Definitional formula for `Ring.IsFrobeniusSplit.splitting`. -/
theorem IsFrobeniusSplit.splitting_def [IsFrobeniusSplit R p] :
    IsFrobeniusSplit.splitting R p =
      (IsFrobeniusSplit.nonempty_splitting (R := R) (p := p)).some := rfl

/-- In any Frobenius-split ring at prime `p`, the natural cast `(p : R)` vanishes. -/
theorem IsFrobeniusSplit.char_eq_zero [IsFrobeniusSplit R p] : (p : R) = 0 :=
  (IsFrobeniusSplit.splitting R p).char_eq_zero

/-- Every Frobenius-split commutative ring is reduced. -/
theorem IsFrobeniusSplit.isReduced [IsFrobeniusSplit R p] : IsReduced R :=
  (IsFrobeniusSplit.splitting R p).isReduced

variable {R p} in
/-- Every subsingleton (zero) commutative ring is Frobenius split at every prime `p`. -/
instance IsFrobeniusSplit.of_subsingleton [Subsingleton R] : IsFrobeniusSplit R p :=
  .of_splitting (.ofSubsingleton R p)

/-- Every perfect commutative ring of prime characteristic `p` is Frobenius split at `p`. -/
instance IsFrobeniusSplit.of_perfectRing [CharP R p] [PerfectRing R p] :
    IsFrobeniusSplit R p := .of_splitting .ofPerfect

end Basic

/-- Every perfect commutative ring with `(p : R) = 0` (including `R = {0}`) is Frobenius split. -/
theorem IsFrobeniusSplit.of_perfectRing_of_natCast_eq_zero {R : Type*} [CommRing R] {p : ℕ}
    [Fact p.Prime] (hchar : (p : R) = 0) [PerfectRing R p] : IsFrobeniusSplit R p :=
  .of_splitting (.ofPerfectOfNatCastEqZero hchar)

end Ring

/-! ### 2. Permanence, linearly split descent, and product decompositions -/

namespace TauCeti.FrobeniusSplitting

section EquivCongr

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] {p : ℕ} [Fact p.Prime]

/-- Transport Frobenius splittings across a ring isomorphism `e : R ≃+* S`. -/
def equivCongr (e : R ≃+* S) : FrobeniusSplitting R p ≃ FrobeniusSplitting S p where
  toFun σ :=
    { char_eq_zero := by rw [← map_natCast e p, σ.char_eq_zero, map_zero]
      toAddMonoidHom := { toFun := fun s ↦ e (σ (e.symm s)), map_zero' := by simp
                          map_add' := fun x y ↦ by simp [map_add] }
      map_pow_mul' a b := by
        change e (σ (e.symm (a ^ p * b))) = a * e (σ (e.symm b))
        rw [map_mul, map_pow, σ.map_pow_mul, map_mul, e.apply_symm_apply]
      map_one' := by simp }
  invFun τ :=
    { char_eq_zero := by rw [← map_natCast e.symm p, τ.char_eq_zero, map_zero]
      toAddMonoidHom := { toFun := fun r ↦ e.symm (τ (e r)), map_zero' := by simp
                          map_add' := fun x y ↦ by simp [map_add] }
      map_pow_mul' a b := by
        change e.symm (τ (e (a ^ p * b))) = a * e.symm (τ (e b))
        rw [map_mul, map_pow, τ.map_pow_mul, map_mul, e.symm_apply_apply]
      map_one' := by simp }
  left_inv σ := by ext r; change e.symm (e (σ (e.symm (e r)))) = σ r; simp
  right_inv τ := by ext s; change e (e.symm (τ (e (e.symm s)))) = τ s; simp

/-- Definitional unfolding of `equivCongr e σ` as a function `S → S`. -/
theorem equivCongr_def (e : R ≃+* S) (σ : FrobeniusSplitting R p) :
    (equivCongr e σ : S → S) = fun s ↦ e (σ (e.symm s)) := rfl

/-- Evaluation of the transported splitting `equivCongr e σ` at `s : S`. -/
@[simp, grind =] theorem equivCongr_apply (e : R ≃+* S) (σ : FrobeniusSplitting R p) (s : S) :
    equivCongr e σ s = e (σ (e.symm s)) := rfl

/-- The inverse of `equivCongr e` is `equivCongr e.symm`. -/
@[simp, grind =] theorem equivCongr_symm (e : R ≃+* S) :
    (equivCongr (p := p) e).symm = equivCongr e.symm := rfl

/-- Transporting along `RingEquiv.refl R` is the identity equivalence on Frobenius splittings. -/
@[simp] theorem equivCongr_refl :
    equivCongr (p := p) (RingEquiv.refl R) = Equiv.refl (FrobeniusSplitting R p) := by ext σ r; rfl

/-- Transporting Frobenius splittings along composed ring isomorphisms composes the equivalences. -/
theorem equivCongr_trans (e₁ : R ≃+* S) (e₂ : S ≃+* T) :
    equivCongr (p := p) (e₁.trans e₂) = (equivCongr e₁).trans (equivCongr e₂) := by ext σ t; rfl

/-- An ideal `J` of `S` is compatible with `σ.equivCongr e` iff its comap along `e` is
`σ`-compatible. -/
@[simp, grind =]
theorem isCompatible_equivCongr_iff (e : R ≃+* S) (σ : FrobeniusSplitting R p) (J : Ideal S) :
    (σ.equivCongr e).IsCompatible J ↔ σ.IsCompatible (J.comap e.toRingHom) := by
  rw [isCompatible_iff, isCompatible_iff]
  exact ⟨fun h r hr ↦ by simpa [equivCongr_apply] using h (e r) hr, fun h s hs ↦ by
    simpa [equivCongr_apply] using h (e.symm s) (show e (e.symm s) ∈ J by simpa using hs)⟩

end EquivCongr

section LinearRetraction

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {p : ℕ} [Fact p.Prime]

/-- Descend `σ : FrobeniusSplitting S p` to `R` along `φ : S →ₗ[R] R` with `φ 1 = 1`. -/
def ofLinearRetraction (φ : S →ₗ[R] R) (hφ : φ 1 = 1) (σ : FrobeniusSplitting S p) :
    FrobeniusSplitting R p where
  char_eq_zero := by
    have halg : ∀ r : R, φ (algebraMap R S r) = r := fun r ↦ by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, hφ, smul_eq_mul, mul_one]
    rw [← halg (p : R), map_natCast, σ.char_eq_zero, map_zero]
  toAddMonoidHom :=
    { toFun := fun r ↦ φ (σ (algebraMap R S r)), map_zero' := by simp
      map_add' := fun x y ↦ by simp [map_add] }
  map_pow_mul' a b := by
    change φ (σ (algebraMap R S (a ^ p * b))) = a * φ (σ (algebraMap R S b))
    rw [map_mul, map_pow, σ.map_pow_mul, ← Algebra.smul_def, map_smul, smul_eq_mul]
  map_one' := by change φ (σ (algebraMap R S 1)) = 1; rw [map_one, map_one, hφ]

/-- Definitional unfolding of `ofLinearRetraction φ hφ σ` as a function `R → R`. -/
theorem ofLinearRetraction_def (φ : S →ₗ[R] R) (hφ : φ 1 = 1) (σ : FrobeniusSplitting S p) :
    (ofLinearRetraction φ hφ σ : R → R) = fun r ↦ φ (σ (algebraMap R S r)) := rfl

/-- Evaluation of `ofLinearRetraction φ hφ σ` at `r : R`. -/
@[simp, grind =] theorem ofLinearRetraction_apply (φ : S →ₗ[R] R) (hφ : φ 1 = 1)
    (σ : FrobeniusSplitting S p) (r : R) :
    ofLinearRetraction φ hφ σ r = φ (σ (algebraMap R S r)) := rfl

variable (R S) in
/-- Descend a Frobenius splitting from a linearly split `R`-algebra `S` to `R`. -/
noncomputable def ofIsLinearlySplit [Algebra.IsLinearlySplit R S] (σ : FrobeniusSplitting S p) :
    FrobeniusSplitting R p :=
  ofLinearRetraction (Algebra.IsLinearlySplit.retraction R S)
    (Algebra.IsLinearlySplit.retraction_one R S) σ

variable (R S) in
/-- Definitional unfolding of `ofIsLinearlySplit R S σ`. -/
theorem ofIsLinearlySplit_def [Algebra.IsLinearlySplit R S] (σ : FrobeniusSplitting S p) :
    ofIsLinearlySplit R S σ = ofLinearRetraction (Algebra.IsLinearlySplit.retraction R S)
      (Algebra.IsLinearlySplit.retraction_one R S) σ := rfl

variable (R S) in
/-- Evaluation of `ofIsLinearlySplit R S σ` at `r : R`. -/
@[simp, grind =]
theorem ofIsLinearlySplit_apply [Algebra.IsLinearlySplit R S] (σ : FrobeniusSplitting S p)
    (r : R) : ofIsLinearlySplit R S σ r =
      Algebra.IsLinearlySplit.retraction R S (σ (algebraMap R S r)) := rfl

end LinearRetraction

section Prod

variable {R S : Type*} [CommRing R] [CommRing S] {p : ℕ} [hp : Fact p.Prime]

/-- Coordinatewise Frobenius splitting `(r, s) ↦ (σ r, τ s)` on `R × S`. -/
def prod (σ : FrobeniusSplitting R p) (τ : FrobeniusSplitting S p) :
    FrobeniusSplitting (R × S) p where
  char_eq_zero := Prod.ext σ.char_eq_zero τ.char_eq_zero
  toAddMonoidHom :=
    { toFun := fun x ↦ (σ x.1, τ x.2), map_zero' := Prod.ext (map_zero σ) (map_zero τ)
      map_add' := fun x y ↦ Prod.ext (map_add σ x.1 y.1) (map_add τ x.2 y.2) }
  map_pow_mul' a b := Prod.ext (σ.map_pow_mul a.1 b.1) (τ.map_pow_mul a.2 b.2)
  map_one' := Prod.ext (map_one σ) (map_one τ)

/-- Definitional unfolding of `prod σ τ` as a function `R × S → R × S`. -/
theorem prod_def (σ : FrobeniusSplitting R p) (τ : FrobeniusSplitting S p) :
    (prod σ τ : R × S → R × S) = fun x ↦ (σ x.1, τ x.2) := rfl

/-- Evaluation of the product Frobenius splitting `prod σ τ` at `x : R × S`. -/
@[simp, grind =] theorem prod_apply (σ : FrobeniusSplitting R p) (τ : FrobeniusSplitting S p)
    (x : R × S) : prod σ τ x = (σ x.1, τ x.2) := rfl

/-- First-factor Frobenius splitting `r ↦ (ω (r, 0)).1` extracted from `ω` on `R × S`. -/
def fst (ω : FrobeniusSplitting (R × S) p) : FrobeniusSplitting R p where
  char_eq_zero := congrArg Prod.fst ω.char_eq_zero
  toAddMonoidHom :=
    { toFun := fun r ↦ (ω (r, 0)).1
      map_zero' := by rw [Prod.mk_zero_zero, map_zero, Prod.fst_zero]
      map_add' := fun r₁ r₂ ↦ by
        rw [(by ext <;> simp : (r₁ + r₂, (0 : S)) = (r₁, 0) + (r₂, 0)), map_add, Prod.fst_add] }
  map_pow_mul' a b := by
    change (ω (a ^ p * b, 0)).1 = a * (ω (b, 0)).1
    rw [(by ext <;> simp [zero_pow hp.out.ne_zero] : (a ^ p * b, (0 : S)) = (a, 0) ^ p * (b, 0)),
      ω.map_pow_mul, Prod.fst_mul]
  map_one' := by
    change (ω (1, 0)).1 = 1
    rw [(by ext <;> simp [zero_pow hp.out.ne_zero] : ((1 : R), (0 : S)) = (1, 0) ^ p * 1),
      ω.map_pow_mul, map_one, Prod.fst_mul, Prod.fst_one, mul_one]

/-- Definitional unfolding of `fst ω` as a function `R → R`. -/
theorem fst_def (ω : FrobeniusSplitting (R × S) p) : (fst ω : R → R) = fun r ↦ (ω (r, 0)).1 := rfl

/-- Evaluation of the first-factor splitting `fst ω` at `r : R`. -/
@[simp, grind =] theorem fst_apply (ω : FrobeniusSplitting (R × S) p) (r : R) :
    fst ω r = (ω (r, 0)).1 := rfl

/-- Second-factor Frobenius splitting `s ↦ (ω (0, s)).2` extracted from `ω` on `R × S`. -/
def snd (ω : FrobeniusSplitting (R × S) p) : FrobeniusSplitting S p :=
  (ω.equivCongr (RingEquiv.prodComm (R := R) (S := S))).fst

/-- Definitional unfolding of `snd ω` as a function `S → S`. -/
theorem snd_def (ω : FrobeniusSplitting (R × S) p) : (snd ω : S → S) = fun s ↦ (ω (0, s)).2 := rfl

/-- Evaluation of the second-factor splitting `snd ω` at `s : S`. -/
@[simp, grind =] theorem snd_apply (ω : FrobeniusSplitting (R × S) p) (s : S) :
    snd ω s = (ω (0, s)).2 := rfl

/-- Extracting the first factor of `prod σ τ` recovers `σ`. -/
@[simp, grind =] theorem fst_prod (σ : FrobeniusSplitting R p) (τ : FrobeniusSplitting S p) :
    fst (prod σ τ) = σ := by ext r; simp

/-- Extracting the second factor of `prod σ τ` recovers `τ`. -/
@[simp, grind =] theorem snd_prod (σ : FrobeniusSplitting R p) (τ : FrobeniusSplitting S p) :
    snd (prod σ τ) = τ := by ext s; simp

private lemma fst_zero_left (ω : FrobeniusSplitting (R × S) p) (s : S) : (ω (0, s)).1 = 0 := by
  have h := congrArg Prod.fst (ω.map_pow_mul (1, 0) (0, s))
  rw [(by ext <;> simp [zero_pow hp.out.ne_zero] : ((1 : R), (0 : S)) ^ p * (0, s) = 0),
    map_zero, Prod.fst_zero, Prod.fst_mul, one_mul] at h
  exact h.symm

/-- Every Frobenius splitting `ω` on `R × S` decomposes as `prod (fst ω) (snd ω)`. -/
@[simp, grind =]
theorem prod_fst_snd (ω : FrobeniusSplitting (R × S) p) : prod (fst ω) (snd ω) = ω := by
  ext ⟨r, s⟩
  · rw [prod_apply, fst_apply]
    conv_rhs => rw [(by ext <;> simp : (r, s) = (r, 0) + (0, s)), map_add, Prod.fst_add,
      fst_zero_left ω s, add_zero]
  · rw [prod_apply, snd_apply]
    have hr0 : (ω (r, 0)).2 = 0 := by simpa using fst_zero_left (ω.equivCongr RingEquiv.prodComm) r
    conv_rhs => rw [(by ext <;> simp : (r, s) = (r, 0) + (0, s)), map_add, Prod.snd_add, hr0,
      zero_add]

/-- Bijection between pairs of Frobenius splittings on `R, S` and splittings on `R × S`. -/
def prodEquiv : FrobeniusSplitting R p × FrobeniusSplitting S p ≃ FrobeniusSplitting (R × S) p :=
  ⟨fun x ↦ prod x.1 x.2, fun ω ↦ (fst ω, snd ω), fun x ↦ Prod.ext (fst_prod x.1 x.2)
    (snd_prod x.1 x.2), prod_fst_snd⟩

/-- Forward evaluation of `prodEquiv` on a pair of Frobenius splittings. -/
@[simp, grind =] theorem prodEquiv_apply (x : FrobeniusSplitting R p × FrobeniusSplitting S p) :
    prodEquiv x = prod x.1 x.2 := rfl

/-- Inverse evaluation of `prodEquiv` on a Frobenius splitting of `R × S`. -/
@[simp, grind =] theorem prodEquiv_symm_apply (ω : FrobeniusSplitting (R × S) p) :
    prodEquiv.symm ω = (fst ω, snd ω) := rfl

end Prod

section Pi

variable {ι : Type*} {A : ι → Type*} [∀ i, CommRing (A i)] {p : ℕ} [hp : Fact p.Prime]

/-- Coordinatewise Frobenius splitting `f ↦ fun i ↦ σ i (f i)` on `∀ i : ι, A i`. -/
def pi (σ : ∀ i, FrobeniusSplitting (A i) p) : FrobeniusSplitting (∀ i, A i) p where
  char_eq_zero := funext fun i ↦ (σ i).char_eq_zero
  toAddMonoidHom :=
    { toFun := fun f i ↦ σ i (f i), map_zero' := funext fun i ↦ map_zero (σ i)
      map_add' := fun f g ↦ funext fun i ↦ map_add (σ i) (f i) (g i) }
  map_pow_mul' f g := funext fun i ↦ (σ i).map_pow_mul (f i) (g i)
  map_one' := funext fun i ↦ map_one (σ i)

/-- Definitional unfolding of `pi σ` as a function `(∀ i, A i) → ∀ i, A i`. -/
theorem pi_def (σ : ∀ i, FrobeniusSplitting (A i) p) :
    (pi σ : (∀ i, A i) → ∀ i, A i) = fun f i ↦ σ i (f i) := rfl

/-- Evaluation of the product Frobenius splitting `pi σ` at `f` and coordinate `i`. -/
@[simp, grind =] theorem pi_apply (σ : ∀ i, FrobeniusSplitting (A i) p) (f : ∀ i, A i) (i : ι) :
    pi σ f i = σ i (f i) := rfl

/-- Extract a Frobenius splitting on `A j` from any Frobenius splitting `ω` on `∀ i, A i`. -/
noncomputable def projPi (ω : FrobeniusSplitting (∀ i, A i) p) (j : ι) :
    FrobeniusSplitting (A j) p := by
  classical exact
    { char_eq_zero := by simpa using congr_fun ω.char_eq_zero j
      toAddMonoidHom :=
        { toFun := fun x ↦ ω (Pi.single j x) j, map_zero' := by simp [Pi.single_zero]
          map_add' := fun x y ↦ by simp [Pi.single_add, map_add] }
      map_pow_mul' := fun a b ↦ by
        have hmul : (Pi.single j a : ∀ i, A i) ^ p * Pi.single j b = Pi.single j (a ^ p * b) := by
          ext i; by_cases hij : i = j
          · subst hij; simp
          · simp [Pi.single_eq_of_ne hij]
        simpa [hmul] using congr_fun (ω.map_pow_mul (Pi.single j a) (Pi.single j b)) j
      map_one' := by
        have h1 : (Pi.single j (1 : A j) : ∀ i, A i) ^ p * 1 = Pi.single j 1 := by
          ext i; by_cases hij : i = j
          · subst hij; simp
          · simp [Pi.single_eq_of_ne hij, zero_pow hp.out.ne_zero]
        simpa [h1] using congr_fun (ω.map_pow_mul (Pi.single j (1 : A j)) 1) j }

/-- Definitional unfolding of `projPi ω j` as a function `A j → A j`. -/
theorem projPi_def (ω : FrobeniusSplitting (∀ i, A i) p) (j : ι) :
    (projPi ω j : A j → A j) = fun x ↦ ω (@Pi.single ι A _ (Classical.decEq ι) j x) j := rfl

/-- Evaluation of the factor splitting `projPi ω j` at `x : A j`. -/
theorem projPi_apply [inst : DecidableEq ι] (ω : FrobeniusSplitting (∀ i, A i) p) (j : ι)
    (x : A j) : projPi ω j x = ω (Pi.single j x) j := by
  change ω (@Pi.single ι A _ (Classical.decEq ι) j x) j = ω (@Pi.single ι A _ inst j x) j
  rw [Subsingleton.elim (Classical.decEq ι) inst]

/-- Projecting `pi σ` onto the `j`-th factor recovers `σ j`. -/
@[simp, grind =]
theorem projPi_pi (σ : ∀ i, FrobeniusSplitting (A i) p) (j : ι) : projPi (pi σ) j = σ j := by
  classical ext x; rw [projPi_apply, pi_apply, Pi.single_eq_same]

/-- Over finite `ι`, splittings on `∀ i, A i` correspond bijectively to factor families. -/
noncomputable def piEquiv [Finite ι] :
    (∀ i, FrobeniusSplitting (A i) p) ≃ FrobeniusSplitting (∀ i, A i) p where
  toFun := pi
  invFun ω j := projPi ω j
  left_inv σ := funext (projPi_pi σ)
  right_inv ω := by
    classical
    cases nonempty_fintype ι
    ext f j; rw [pi_apply, projPi_apply]
    have hf : f = ∑ i : ι, Pi.single i (f i) := by ext k; simp [Finset.sum_apply]
    conv_rhs => rw [hf, map_sum]
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single j]; swap; · exact fun hj ↦ absurd (Finset.mem_univ j) hj
    intro i _ hij
    have hzero : (Pi.single j (1 : A j) : ∀ k, A k) ^ p * Pi.single i (f i) = 0 := by
      ext k; by_cases hkj : k = j
      · subst hkj; simp [Pi.single_eq_of_ne hij.symm]
      · simp [Pi.single_eq_of_ne hkj, zero_pow hp.out.ne_zero]
    have h := congr_fun (ω.map_pow_mul (Pi.single j (1 : A j)) (Pi.single i (f i))) j
    rw [hzero, map_zero] at h; simpa using h.symm

/-- Forward evaluation of `piEquiv` on a family of Frobenius splittings. -/
@[simp, grind =] theorem piEquiv_apply [Finite ι] (σ : ∀ i, FrobeniusSplitting (A i) p) :
    piEquiv σ = pi σ := rfl

/-- Inverse evaluation of `piEquiv` on a Frobenius splitting of `∀ i, A i` at coordinate `j`. -/
@[simp, grind =] theorem piEquiv_symm_apply [Finite ι] (ω : FrobeniusSplitting (∀ i, A i) p)
    (j : ι) : piEquiv.symm ω j = projPi ω j := rfl

end Pi

end TauCeti.FrobeniusSplitting

/-- Ring isomorphisms preserve `Ring.IsFrobeniusSplit`. -/
theorem RingEquiv.isFrobeniusSplit_iff {R S : Type*} [CommRing R] [CommRing S] {p : ℕ}
    [Fact p.Prime] (e : R ≃+* S) : Ring.IsFrobeniusSplit R p ↔ Ring.IsFrobeniusSplit S p :=
  (Ring.isFrobeniusSplit_iff R p).trans <|
    (TauCeti.FrobeniusSplitting.equivCongr e).nonempty_congr.trans
      (Ring.isFrobeniusSplit_iff S p).symm

namespace Ring

/-- Direct-summand (`Algebra.IsLinearlySplit`) subalgebras descend Frobenius splittings. -/
theorem IsFrobeniusSplit.of_isLinearlySplit (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsLinearlySplit R S] (p : ℕ) [Fact p.Prime] [IsFrobeniusSplit S p] :
    IsFrobeniusSplit R p :=
  .of_splitting (.ofIsLinearlySplit R S (IsFrobeniusSplit.splitting S p))

/-- `R × S` is Frobenius split at `p` iff both `R` and `S` are Frobenius split at `p`. -/
@[grind =]
theorem isFrobeniusSplit_prod_iff {R S : Type*} [CommRing R] [CommRing S] (p : ℕ) [Fact p.Prime] :
    IsFrobeniusSplit (R × S) p ↔ IsFrobeniusSplit R p ∧ IsFrobeniusSplit S p :=
  ⟨fun ⟨⟨ω⟩⟩ ↦ ⟨⟨⟨ω.fst⟩⟩, ⟨⟨ω.snd⟩⟩⟩, fun ⟨⟨⟨σ⟩⟩, ⟨⟨τ⟩⟩⟩ ↦ ⟨⟨σ.prod τ⟩⟩⟩

/-- Binary products of Frobenius-split commutative rings are Frobenius split. -/
instance instIsFrobeniusSplitProd {R S : Type*} [CommRing R] [CommRing S] {p : ℕ} [Fact p.Prime]
    [IsFrobeniusSplit R p] [IsFrobeniusSplit S p] : IsFrobeniusSplit (R × S) p :=
  (isFrobeniusSplit_prod_iff p).mpr ⟨‹_›, ‹_›⟩

/-- An arbitrary product `∀ i : ι, A i` is Frobenius split at `p` iff every `A i` is. -/
theorem isFrobeniusSplit_pi_iff {ι : Type*} {A : ι → Type*} [∀ i, CommRing (A i)] (p : ℕ)
    [Fact p.Prime] : IsFrobeniusSplit (∀ i, A i) p ↔ ∀ i, IsFrobeniusSplit (A i) p :=
  ⟨fun ⟨⟨ω⟩⟩ i ↦ ⟨⟨ω.projPi i⟩⟩, fun h ↦ ⟨⟨.pi fun i ↦ (h i).splitting (A i) p⟩⟩⟩

/-- Arbitrary products of Frobenius-split commutative rings are Frobenius split. -/
instance instIsFrobeniusSplitPi {ι : Type*} {A : ι → Type*} [∀ i, CommRing (A i)] {p : ℕ}
    [Fact p.Prime] [∀ i, IsFrobeniusSplit (A i) p] : IsFrobeniusSplit (∀ i, A i) p :=
  (isFrobeniusSplit_pi_iff p).mpr inferInstance

/-- Every quotient `R ⧸ I` by a `σ`-compatible ideal `I` is Frobenius split at `p`. -/
theorem IsFrobeniusSplit.quotient {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] {I : Ideal R}
    {σ : TauCeti.FrobeniusSplitting R p} (hI : σ.IsCompatible I) :
    IsFrobeniusSplit (R ⧸ I) p := .of_splitting hI.quotient

end Ring

/-! ### 3. Localization of Frobenius splittings -/

namespace TauCeti.FrobeniusSplitting

section Localization

variable {R : Type*} [CommRing R] {p : ℕ} [hp : Fact p.Prime]

private lemma localization_mk'_wellDefined (M : Submonoid R) (S : Type*) [CommRing S] [Algebra R S]
    [IsLocalization M S] (σ : FrobeniusSplitting R p) {r₁ r₂ : R} {m₁ m₂ : M}
    (h : IsLocalization.mk' S r₁ m₁ = IsLocalization.mk' S r₂ m₂) :
    IsLocalization.mk' S (σ ((m₁ : R) ^ (p - 1) * r₁)) m₁ =
      IsLocalization.mk' S (σ ((m₂ : R) ^ (p - 1) * r₂)) m₂ := by
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M S).mp ((IsLocalization.mk'_eq_iff_eq).mp h)
  refine (IsLocalization.mk'_eq_iff_eq).mpr ((IsLocalization.eq_iff_exists M S).mpr ⟨c, ?_⟩)
  have heq : ((c : R) * (m₂ : R)) ^ p * ((m₁ : R) ^ (p - 1) * r₁) =
      ((c : R) * (m₁ : R)) ^ p * ((m₂ : R) ^ (p - 1) * r₂) := by
    rw [mul_pow, mul_pow, ← pow_sub_one_mul hp.out.ne_zero (c : R),
      ← pow_sub_one_mul hp.out.ne_zero (m₁ : R), ← pow_sub_one_mul hp.out.ne_zero (m₂ : R)]
    linear_combination (c : R) ^ (p - 1) * (m₁ : R) ^ (p - 1) * (m₂ : R) ^ (p - 1) * hc
  have hσ := congrArg σ heq; rw [σ.map_pow_mul, σ.map_pow_mul] at hσ
  linear_combination hσ

/-- Extension of `σ` to any localization `S` at `M` via `r / m ↦ σ (m ^ (p - 1) * r) / m`. -/
noncomputable def localization (σ : FrobeniusSplitting R p) (M : Submonoid R) (S : Type*)
    [CommRing S] [Algebra R S] [IsLocalization M S] : FrobeniusSplitting S p :=
  let locFun : S → S := fun z ↦
    let r := (IsLocalization.exists_mk'_eq M z).choose
    let m := (IsLocalization.exists_mk'_eq M z).choose_spec.choose
    IsLocalization.mk' S (σ ((m : R) ^ (p - 1) * r)) m
  have hmk : ∀ (r : R) (m : M), locFun (IsLocalization.mk' S r m) =
      IsLocalization.mk' S (σ ((m : R) ^ (p - 1) * r)) m := by
    intro r m
    exact localization_mk'_wellDefined M S σ
      (IsLocalization.exists_mk'_eq M (IsLocalization.mk' S r m)).choose_spec.choose_spec
  { char_eq_zero := by rw [← map_natCast (algebraMap R S) p, σ.char_eq_zero, map_zero]
    toAddMonoidHom :=
      { toFun := locFun
        map_zero' := by
          rw [← map_zero (algebraMap R S), ← IsLocalization.mk'_one (M := M) S 0, hmk]; simp
        map_add' := fun z₁ z₂ ↦ by
          obtain ⟨r₁, m₁, rfl⟩ := IsLocalization.exists_mk'_eq M z₁
          obtain ⟨r₂, m₂, rfl⟩ := IsLocalization.exists_mk'_eq M z₂
          rw [← IsLocalization.mk'_add, hmk, hmk, hmk, ← IsLocalization.mk'_add,
            IsLocalization.mk'_eq_iff_eq]; congr 1
          have hexp : (((m₁ * m₂ : M) : R) ^ (p - 1) * (r₁ * (m₂ : R) + r₂ * (m₁ : R))) =
              (m₂ : R) ^ p * ((m₁ : R) ^ (p - 1) * r₁) +
                (m₁ : R) ^ p * ((m₂ : R) ^ (p - 1) * r₂) := by
            rw [Submonoid.coe_mul, mul_pow, ← pow_sub_one_mul hp.out.ne_zero (m₁ : R),
              ← pow_sub_one_mul hp.out.ne_zero (m₂ : R)]; ring
          rw [hexp, map_add, σ.map_pow_mul, σ.map_pow_mul, Submonoid.coe_mul]; ring }
    map_pow_mul' := fun a b ↦ by
      obtain ⟨r₁, m₁, rfl⟩ := IsLocalization.exists_mk'_eq M a
      obtain ⟨r₂, m₂, rfl⟩ := IsLocalization.exists_mk'_eq M b
      change locFun (IsLocalization.mk' S r₁ m₁ ^ p * IsLocalization.mk' S r₂ m₂) =
        IsLocalization.mk' S r₁ m₁ * locFun (IsLocalization.mk' S r₂ m₂)
      rw [← IsLocalization.mk'_pow, ← IsLocalization.mk'_mul, hmk, hmk, ← IsLocalization.mk'_mul,
        IsLocalization.mk'_eq_iff_eq]; congr 1
      have hexp : (((m₁ ^ p * m₂ : M) : R) ^ (p - 1) * (r₁ ^ p * r₂)) =
          ((m₁ : R) ^ (p - 1) * r₁) ^ p * ((m₂ : R) ^ (p - 1) * r₂) := by
        rw [Submonoid.coe_mul, SubmonoidClass.coe_pow, mul_pow, mul_pow, ← pow_mul, mul_comm p]
        ring
      rw [hexp, σ.map_pow_mul]
      calc
        (m₁ : R) * (m₂ : R) * ((m₁ : R) ^ (p - 1) * r₁ * σ ((m₂ : R) ^ (p - 1) * r₂)) =
            ((m₁ : R) ^ (p - 1) * (m₁ : R)) * (m₂ : R) * (r₁ * σ ((m₂ : R) ^ (p - 1) * r₂)) := by
          ring
        _ = (((m₁ ^ p * m₂ : M) : R) * (r₁ * σ ((m₂ : R) ^ (p - 1) * r₂))) := by
          rw [pow_sub_one_mul hp.out.ne_zero (m₁ : R), Submonoid.coe_mul, SubmonoidClass.coe_pow]
    map_one' := by
      change locFun 1 = 1
      rw [← map_one (algebraMap R S), ← IsLocalization.mk'_one (M := M) S 1, hmk]; simp }

/-- Evaluation of the localized splitting `σ.localization M S` on a fraction `mk' S r m`. -/
@[simp, grind =]
theorem localization_mk' (σ : FrobeniusSplitting R p) (M : Submonoid R) (S : Type*) [CommRing S]
    [Algebra R S] [IsLocalization M S] (r : R) (m : M) :
    σ.localization M S (IsLocalization.mk' S r m) =
      IsLocalization.mk' S (σ ((m : R) ^ (p - 1) * r)) m :=
  localization_mk'_wellDefined M S σ
    (IsLocalization.exists_mk'_eq M (IsLocalization.mk' S r m)).choose_spec.choose_spec

/-- The localized splitting `σ.localization M S` commutes with `algebraMap R S`. -/
@[simp, grind =]
theorem localization_algebraMap (σ : FrobeniusSplitting R p) (M : Submonoid R) (S : Type*)
    [CommRing S] [Algebra R S] [IsLocalization M S] (r : R) :
    σ.localization M S (algebraMap R S r) = algebraMap R S (σ r) := by
  rw [← IsLocalization.mk'_one (M := M) S r, localization_mk', Submonoid.coe_one, one_pow, one_mul,
    IsLocalization.mk'_one]

/-- `σ.localization M S` is the unique splitting on `S` commuting with `algebraMap R S`. -/
theorem localization_unique (σ : FrobeniusSplitting R p) (M : Submonoid R) (S : Type*)
    [CommRing S] [Algebra R S] [IsLocalization M S] {τ : FrobeniusSplitting S p}
    (hτ : ∀ r : R, τ (algebraMap R S r) = algebraMap R S (σ r)) : τ = σ.localization M S := by
  ext z; obtain ⟨r, m, rfl⟩ := IsLocalization.exists_mk'_eq M z
  rw [localization_mk']; apply (IsLocalization.map_units S m).mul_left_cancel
  have hspec : algebraMap R S ((m : R) ^ (p - 1) * r) =
      (algebraMap R S (m : R)) ^ p * IsLocalization.mk' S r m := by
    rw [map_mul, map_pow, ← pow_sub_one_mul hp.out.ne_zero (algebraMap R S (m : R)), mul_assoc,
      IsLocalization.mk'_spec' S r m]
  rw [IsLocalization.mk'_spec' S _ m, ← hτ, hspec, τ.map_pow_mul]

/-- Extension `I.map (algebraMap R S)` of a `σ`-compatible ideal `I` is localization-compatible. -/
theorem IsCompatible.map_localization {σ : FrobeniusSplitting R p} {I : Ideal R}
    (hI : σ.IsCompatible I) (M : Submonoid R) (S : Type*) [CommRing S] [Algebra R S]
    [IsLocalization M S] : (σ.localization M S).IsCompatible (I.map (algebraMap R S)) := by
  rw [isCompatible_iff]; intro z hz
  obtain ⟨⟨⟨r, hr⟩, m⟩, hzm⟩ := (IsLocalization.mem_map_algebraMap_iff M S).mp hz
  rw [IsLocalization.eq_mk'_iff_mul_eq.mpr hzm, localization_mk']
  exact (IsLocalization.mem_map_algebraMap_iff M S).mpr
    ⟨⟨⟨σ ((m : R) ^ (p - 1) * r), (σ.isCompatible_iff I).mp hI _ (I.mul_mem_left _ hr)⟩, m⟩,
      IsLocalization.mk'_spec S _ m⟩

end Localization

end TauCeti.FrobeniusSplitting

namespace Ring

/-- Every localization `S` of a Frobenius-split commutative ring `R` is Frobenius split. -/
theorem IsFrobeniusSplit.of_isLocalization {R : Type*} [CommRing R] (M : Submonoid R) (S : Type*)
    [CommRing S] [Algebra R S] [IsLocalization M S] {p : ℕ} [Fact p.Prime]
    [IsFrobeniusSplit R p] : IsFrobeniusSplit S p :=
  .of_splitting ((IsFrobeniusSplit.splitting R p).localization M S)

/-- `Localization M` of a Frobenius-split commutative ring `R` is Frobenius split. -/
instance instIsFrobeniusSplitLocalization {R : Type*} [CommRing R] (M : Submonoid R) {p : ℕ}
    [Fact p.Prime] [IsFrobeniusSplit R p] : IsFrobeniusSplit (Localization M) p :=
  IsFrobeniusSplit.of_isLocalization M (Localization M)

/-- `Localization.AtPrime P` of a Frobenius-split commutative ring `R` is Frobenius split. -/
instance instIsFrobeniusSplitLocalizationAtPrime {R : Type*} [CommRing R] (P : Ideal R)
    [P.IsPrime] {p : ℕ} [Fact p.Prime] [IsFrobeniusSplit R p] :
    IsFrobeniusSplit (Localization.AtPrime P) p :=
  IsFrobeniusSplit.of_isLocalization P.primeCompl (Localization.AtPrime P)

end Ring

/-! ### 4. Complete sublattice structure, colon stability, and prime compatibility -/

namespace TauCeti.FrobeniusSplitting

section CompatibleLatticeAndPrimes

variable {R : Type*} [CommRing R] {p : ℕ} [hp : Fact p.Prime]

private lemma isCompatible_finsetSup (σ : FrobeniusSplitting R p) {s : Finset (Ideal R)}
    (hs : ∀ I ∈ s, σ.IsCompatible I) : σ.IsCompatible (s.sup id) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert J t _ ih =>
    rw [Finset.sup_insert]
    exact (hs J (Finset.mem_insert_self J t)).sup (ih fun I hI ↦ hs I (Finset.mem_insert_of_mem hI))

namespace IsCompatible

/-- Arbitrary set infima of `σ`-compatible ideals are `σ`-compatible. -/
theorem sInf {σ : FrobeniusSplitting R p} {S : Set (Ideal R)} (hS : ∀ I ∈ S, σ.IsCompatible I) :
    σ.IsCompatible (InfSet.sInf S) := by
  rw [sInf_eq_iInf]; exact .iInf fun I ↦ .iInf fun hI ↦ hS I hI

/-- Arbitrary set suprema (sums) of `σ`-compatible ideals are `σ`-compatible. -/
theorem sSup {σ : FrobeniusSplitting R p} {S : Set (Ideal R)} (hS : ∀ I ∈ S, σ.IsCompatible I) :
    σ.IsCompatible (SupSet.sSup S) := by
  rw [isCompatible_iff]; intro a ha
  obtain ⟨s, hsS, has⟩ := Submodule.mem_sSup_iff_exists_finset.mp ha
  have hsup : (⨆ I ∈ s, (I : Ideal R)) = s.sup id := (Finset.sup_eq_iSup s id).symm
  rw [hsup] at has
  exact Finset.sup_le (fun I hI ↦ le_sSup (hsS hI))
    ((σ.isCompatible_iff _).mp (isCompatible_finsetSup σ fun I hI ↦ hS I (hsS hI)) a has)

/-- Arbitrary indexed suprema (sums) of `σ`-compatible ideals are `σ`-compatible. -/
theorem iSup {ι : Sort*} {σ : FrobeniusSplitting R p} {I : ι → Ideal R}
    (hI : ∀ i, σ.IsCompatible (I i)) : σ.IsCompatible (⨆ i, I i) := by
  rw [← sSup_range]; refine IsCompatible.sSup (σ := σ) ?_; rintro _ ⟨i, rfl⟩; exact hI i

/-- For `σ`-compatible ideals `I, J`, `(I * J).radical = I ⊓ J`. -/
theorem radical_mul_eq_inf {σ : FrobeniusSplitting R p} {I J : Ideal R}
    (hI : σ.IsCompatible I) (hJ : σ.IsCompatible J) : (I * J).radical = I ⊓ J := by
  rw [Ideal.radical_mul, hI.isRadical.radical, hJ.isRadical.radical]

/-- If `I` is `σ`-compatible, then `I.colon J` is `σ`-compatible for every ideal `J`. -/
theorem colon {σ : FrobeniusSplitting R p} {I : Ideal R} (hI : σ.IsCompatible I) (J : Ideal R) :
    σ.IsCompatible (I.colon J) := by
  rw [isCompatible_iff]; intro a ha; rw [Submodule.mem_colon] at ha ⊢; intro x hx
  rw [smul_eq_mul, mul_comm, ← σ.map_pow_mul]
  apply (σ.isCompatible_iff I).mp hI; rw [mul_comm, ← smul_eq_mul]
  exact ha (x ^ p) (J.pow_mem_of_mem hx p hp.out.pos)

end IsCompatible

/-- The `CompleteSublattice (Ideal R)` of ideals compatible with a Frobenius splitting `σ`. -/
def compatibleSublattice (σ : FrobeniusSplitting R p) : CompleteSublattice (Ideal R) :=
  CompleteSublattice.mk' {I : Ideal R | σ.IsCompatible I}
    (fun _ hs ↦ IsCompatible.sSup (σ := σ) hs) (fun _ hs ↦ IsCompatible.sInf (σ := σ) hs)

/-- The underlying set of `compatibleSublattice σ` consists of all `σ`-compatible ideals. -/
theorem compatibleSublattice_def (σ : FrobeniusSplitting R p) :
    (compatibleSublattice σ : Set (Ideal R)) = {I : Ideal R | σ.IsCompatible I} := rfl

/-- Membership in `compatibleSublattice σ` is equivalent to `σ`-compatibility. -/
@[simp, grind =] theorem mem_compatibleSublattice_iff (σ : FrobeniusSplitting R p) (I : Ideal R) :
    I ∈ compatibleSublattice σ ↔ σ.IsCompatible I := Iff.rfl

/-- Ideals compatible with `σ` form a `CompleteLattice` under inclusion. -/
instance instCompleteLatticeSubtypeIsCompatible (σ : FrobeniusSplitting R p) :
    CompleteLattice {I : Ideal R // σ.IsCompatible I} :=
  (compatibleSublattice σ).instCompleteLattice

/-- For every ideal `J` of `R`, `J.annihilator` is compatible with every Frobenius splitting `σ`. -/
theorem isCompatible_annihilator (σ : FrobeniusSplitting R p) (J : Ideal R) :
    σ.IsCompatible J.annihilator := by
  rw [← Submodule.bot_colon]; exact (σ.isCompatible_bot).colon J

/-- Every associated prime of `R ⧸ I` over a `σ`-compatible ideal `I` is `σ`-compatible. -/
theorem IsCompatible.of_mem_associatedPrimes {σ : FrobeniusSplitting R p} {I : Ideal R}
    (hI : σ.IsCompatible I) {P : Ideal R} (hP : P ∈ associatedPrimes R (R ⧸ I)) :
    σ.IsCompatible P := by
  obtain ⟨_, q, rfl⟩ := hP; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hcol : (⊥ : Submodule R (R ⧸ I)).colon {Ideal.Quotient.mk I x} =
      I.colon (Ideal.span {x}) := by
    ext r; rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Ideal.mem_colon_span_singleton]
    exact Ideal.Quotient.eq_zero_iff_mem
  rw [hcol, (hI.colon (Ideal.span {x})).isRadical.radical]; exact hI.colon (Ideal.span {x})

/-- Every associated prime of `R` as an `R`-module is compatible with every `σ`. -/
theorem isCompatible_of_mem_associatedPrimes_self (σ : FrobeniusSplitting R p) {P : Ideal R}
    (hP : P ∈ associatedPrimes R R) : σ.IsCompatible P := by
  obtain ⟨_, x, rfl⟩ := hP
  have hcol : (⊥ : Submodule R R).colon {x} = (⊥ : Ideal R).colon (Ideal.span {x}) := by ext r; simp
  rw [hcol, ((σ.isCompatible_bot).colon (Ideal.span {x})).isRadical.radical]
  exact (σ.isCompatible_bot).colon (Ideal.span {x})

/-- For `σ`-compatible `I` with `I.minimalPrimes.Finite`, minimal primes over `I` are compatible. -/
theorem IsCompatible.of_mem_minimalPrimes_of_finite {σ : FrobeniusSplitting R p} {I : Ideal R}
    (hI : σ.IsCompatible I) (hfin : I.minimalPrimes.Finite) {P : Ideal R}
    (hP : P ∈ I.minimalPrimes) : σ.IsCompatible P := by
  classical
  let s : Finset (Ideal R) := hfin.toFinset
  have hsInf : (s.erase P).inf id ⊓ P = I := by
    calc
      (s.erase P).inf id ⊓ P = id P ⊓ (s.erase P).inf id := inf_comm _ _
      _ = s.inf id := by rw [← Finset.inf_insert, Finset.insert_erase (hfin.mem_toFinset.mpr hP)]
      _ = ⨅ Q ∈ I.minimalPrimes, Q := by simp [s, Finset.inf_eq_iInf]
      _ = I := by rw [← sInf_eq_iInf, Ideal.sInf_minimalPrimes, hI.isRadical.radical]
  by_cases hle : (s.erase P).inf id ≤ P
  · obtain ⟨Q, hQ, hQP⟩ := (Ideal.IsPrime.inf_le' hP.1.1).mp hle
    have hQm : Q ∈ I.minimalPrimes := hfin.mem_toFinset.mp (Finset.mem_of_mem_erase hQ)
    exact absurd (le_antisymm (hP.2 hQm.1 hQP) hQP ▸ hQ) (Finset.notMem_erase P s)
  · obtain ⟨x, hx, hxP⟩ := not_le_iff_exists_mem_notMem.mp hle
    have hcol : I.colon (Ideal.span {x}) = P := le_antisymm
      (fun r hr ↦ (hP.1.1.mem_or_mem
        (by rw [Ideal.mem_colon_span_singleton, ← hsInf] at hr; exact hr.2)).resolve_right hxP)
      (fun r hr ↦ by
        rw [Ideal.mem_colon_span_singleton, ← hsInf]
        exact ⟨((s.erase P).inf id).mul_mem_left r hx, P.mul_mem_right x hr⟩)
    exact hcol ▸ hI.colon (Ideal.span {x})

/-- Over a Noetherian ring, minimal primes over a `σ`-compatible ideal are `σ`-compatible. -/
theorem IsCompatible.of_mem_minimalPrimes [IsNoetherianRing R] {σ : FrobeniusSplitting R p}
    {I : Ideal R} (hI : σ.IsCompatible I) {P : Ideal R} (hP : P ∈ I.minimalPrimes) :
    σ.IsCompatible P :=
  hI.of_mem_minimalPrimes_of_finite (Ideal.finite_minimalPrimes_of_isNoetherianRing R I) hP

end CompatibleLatticeAndPrimes

end TauCeti.FrobeniusSplitting

/-! ### 5. Univariate Cartier splitting over perfect rings and `[Nontrivial]` witnesses -/

namespace Polynomial

private lemma coeff_perfectCartierSum (k : Type*) [CommRing k] (p : ℕ) [hp : Fact p.Prime]
    [ExpChar k p] [PerfectRing k p] (g : Polynomial k) (m : ℕ) :
    (∑ j ∈ Finset.range (g.natDegree + 1),
        monomial j ((frobeniusEquiv k p).symm (g.coeff (p * j)))).coeff m =
      (frobeniusEquiv k p).symm (g.coeff (p * m)) := by
  rw [← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hm
  · rfl
  · have hlt : g.natDegree < p * m := by
      have : 1 * m ≤ p * m := Nat.mul_le_mul_right m hp.out.pos; omega
    rw [coeff_eq_zero_of_natDegree_lt hlt, map_zero]

/-- **Univariate degree-`0` Cartier Frobenius splitting** on `Polynomial k` over a `p`-perfect
ring `k` (`[ExpChar k p]`), sending `g` to `∑ m, monomial m ((frobeniusEquiv k p).symm _)`. -/
noncomputable def perfectSplitting (k : Type*) [CommRing k] (p : ℕ) [hp : Fact p.Prime]
    [ExpChar k p] [PerfectRing k p] : TauCeti.FrobeniusSplitting (Polynomial k) p :=
  let cFun : Polynomial k → Polynomial k := fun g ↦
    ∑ m ∈ Finset.range (g.natDegree + 1), monomial m ((frobeniusEquiv k p).symm (g.coeff (p * m)))
  { char_eq_zero := by
      have : CharP k p := (expChar_prime_iff k hp.out).mp ‹_›
      exact CharP.cast_eq_zero (Polynomial k) p
    toAddMonoidHom :=
      { toFun := cFun
        map_zero' := by
          ext m; rw [coeff_perfectCartierSum k p 0 m, coeff_zero, map_zero, coeff_zero]
        map_add' := fun g₁ g₂ ↦ by
          ext m; rw [coeff_perfectCartierSum k p (g₁ + g₂) m, coeff_add, coeff_add, map_add,
            coeff_perfectCartierSum k p g₁ m, coeff_perfectCartierSum k p g₂ m] }
    map_pow_mul' := fun f g ↦ by
      ext m; change (cFun (f ^ p * g)).coeff m = (f * cFun g).coeff m
      rw [coeff_perfectCartierSum, ← map_frobenius_expand (R := k) p f, coeff_mul, coeff_mul,
        map_sum]
      let emb : ℕ × ℕ ↪ ℕ × ℕ := ⟨fun uv ↦ (p * uv.1, p * uv.2), fun uv₁ uv₂ h ↦ by
        injection h with h₁ h₂; ext <;> exact mul_right_injective₀ hp.out.ne_zero ‹_›⟩
      have hsub : (Finset.antidiagonal m).map emb ⊆ Finset.antidiagonal (p * m) := by
        intro ij hij; rcases Finset.mem_map.mp hij with ⟨uv, huv, rfl⟩
        rw [Finset.mem_antidiagonal] at huv ⊢; exact (mul_add p uv.1 uv.2).symm.trans (huv ▸ rfl)
      rw [← Finset.sum_subset hsub (fun ij hij hnot ↦ by
        have hndvd : ¬ p ∣ ij.1 := by
          rintro ⟨u, hu⟩; rw [Finset.mem_antidiagonal] at hij
          have hu_le : u ≤ m := Nat.le_of_mul_le_mul_left (by omega : p * u ≤ p * m) hp.out.pos
          have hj2 : ij.2 = p * (m - u) := by
            have := mul_add p u (m - u); rw [Nat.add_sub_of_le hu_le, ← hij, hu] at this; omega
          exact hnot (Finset.mem_map.mpr ⟨(u, m - u),
            Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le hu_le), Prod.ext hu.symm hj2.symm⟩)
        rw [coeff_map, coeff_expand hp.out.pos, ite_eq_right hndvd, map_zero, zero_mul, map_zero]),
        Finset.sum_map]
      refine Finset.sum_congr rfl fun uv _ ↦ ?_
      change (frobeniusEquiv k p).symm
          ((Polynomial.map (frobenius k p) (expand k p f)).coeff (p * uv.1) * g.coeff (p * uv.2)) =
        f.coeff uv.1 * (cFun g).coeff uv.2
      rw [coeff_map, coeff_expand_mul' hp.out.pos, map_mul, frobeniusEquiv_symm_apply_frobenius,
        coeff_perfectCartierSum]
    map_one' := by
      ext m; change (cFun 1).coeff m = (1 : Polynomial k).coeff m; rw [coeff_perfectCartierSum]
      rcases eq_or_ne m 0 with rfl | hm <;> simp [coeff_one, *, mul_ne_zero hp.out.ne_zero] }

/-- Definitional sum formula for `Polynomial.perfectSplitting k p g`. -/
theorem perfectSplitting_def (k : Type*) [CommRing k] (p : ℕ) [Fact p.Prime] [ExpChar k p]
    [PerfectRing k p] (g : Polynomial k) : perfectSplitting k p g =
      ∑ m ∈ Finset.range (g.natDegree + 1),
        monomial m ((frobeniusEquiv k p).symm (g.coeff (p * m))) := rfl

/-- The `m`-th coefficient of `perfectSplitting k p g` is the `p`-th root of `g.coeff (p * m)`. -/
@[simp, grind =]
theorem coeff_perfectSplitting (k : Type*) [CommRing k] (p : ℕ) [Fact p.Prime] [ExpChar k p]
    [PerfectRing k p] (g : Polynomial k) (m : ℕ) :
    (perfectSplitting k p g).coeff m = (frobeniusEquiv k p).symm (g.coeff (p * m)) :=
  coeff_perfectCartierSum k p g m

/-- `perfectSplitting k p` acts on constants `C c` by taking the inverse Frobenius of `c`. -/
@[simp, grind =]
theorem perfectSplitting_C (k : Type*) [CommRing k] (p : ℕ) [hp : Fact p.Prime] [ExpChar k p]
    [PerfectRing k p] (c : k) :
    perfectSplitting k p (C c) = C ((frobeniusEquiv k p).symm c) := by
  ext m; rw [coeff_perfectSplitting]
  rcases eq_or_ne m 0 with rfl | hm <;> simp [coeff_C, *, mul_ne_zero hp.out.ne_zero]

/-- `perfectSplitting k p` maps `monomial (p * m) c` to `monomial m ((frobeniusEquiv k p).symm c)`.
-/
@[simp, grind =]
theorem perfectSplitting_monomial_mul (k : Type*) [CommRing k] (p : ℕ) [hp : Fact p.Prime]
    [ExpChar k p] [PerfectRing k p] (m : ℕ) (c : k) :
    perfectSplitting k p (monomial (p * m) c) = monomial m ((frobeniusEquiv k p).symm c) := by
  ext j; rw [coeff_perfectSplitting, coeff_monomial_apply, coeff_monomial_apply]
  simp only [(mul_right_injective₀ hp.out.ne_zero).eq_iff]; split_ifs <;> simp

/-- `perfectSplitting k p` annihilates the indeterminate `X`. -/
@[simp, grind =]
theorem perfectSplitting_X (k : Type*) [CommRing k] (p : ℕ) [hp : Fact p.Prime] [ExpChar k p]
    [PerfectRing k p] : perfectSplitting k p X = 0 := by
  ext m
  rw [coeff_perfectSplitting, coeff_zero,
    coeff_X_of_ne_one fun h ↦ hp.out.ne_one (Nat.eq_one_of_mul_eq_one_right h), map_zero]

/-- `Polynomial.perfectSplitting k p` compatibly splits the ideal `(X)` of `Polynomial k`. -/
theorem isCompatible_perfectSplitting_span_X (k : Type*) [CommRing k] (p : ℕ) [Fact p.Prime]
    [ExpChar k p] [PerfectRing k p] :
    (perfectSplitting k p).IsCompatible (Ideal.span {Polynomial.X}) := by
  rw [TauCeti.FrobeniusSplitting.isCompatible_iff]; intro g hg
  rw [Ideal.mem_span_singleton, X_dvd_iff] at hg ⊢
  rw [coeff_perfectSplitting, mul_zero, hg, map_zero]

/-- **Univariate Cartier Frobenius splitting** on `(ZMod p)[X]` (`perfectSplitting (ZMod p) p`). -/
noncomputable def zmodSplitting (p : ℕ) [Fact p.Prime] :
    TauCeti.FrobeniusSplitting (Polynomial (ZMod p)) p := perfectSplitting (ZMod p) p

/-- Definitional unfolding of `Polynomial.zmodSplitting p`. -/
theorem zmodSplitting_def (p : ℕ) [Fact p.Prime] :
    zmodSplitting p = perfectSplitting (ZMod p) p := rfl

private lemma frobeniusEquiv_symm_zmod (p : ℕ) [Fact p.Prime] (c : ZMod p) :
    (frobeniusEquiv (ZMod p) p).symm c = c :=
  (frobeniusEquiv (ZMod p) p).injective <| by
    rw [RingEquiv.apply_symm_apply, coe_frobeniusEquiv, frobenius_def, ZMod.pow_card]

/-- The `m`-th coefficient of `zmodSplitting p g` is `g.coeff (p * m)`. -/
@[simp, grind =] theorem coeff_zmodSplitting (p : ℕ) [Fact p.Prime] (g : Polynomial (ZMod p))
    (m : ℕ) : (zmodSplitting p g).coeff m = g.coeff (p * m) := by
  rw [zmodSplitting_def, coeff_perfectSplitting, frobeniusEquiv_symm_zmod]

/-- `zmodSplitting p` fixes every constant polynomial `C c`. -/
@[simp, grind =] theorem zmodSplitting_C (p : ℕ) [Fact p.Prime] (c : ZMod p) :
    zmodSplitting p (C c) = C c := by
  rw [zmodSplitting_def, perfectSplitting_C, frobeniusEquiv_symm_zmod]

/-- `zmodSplitting p` maps `monomial (p * m) c` to `monomial m c`. -/
@[simp, grind =] theorem zmodSplitting_monomial_mul (p : ℕ) [Fact p.Prime] (m : ℕ) (c : ZMod p) :
    zmodSplitting p (monomial (p * m) c) = monomial m c := by
  rw [zmodSplitting_def, perfectSplitting_monomial_mul, frobeniusEquiv_symm_zmod]

/-- `zmodSplitting p` annihilates the indeterminate `X`. -/
@[simp, grind =] theorem zmodSplitting_X (p : ℕ) [Fact p.Prime] : zmodSplitting p X = 0 :=
  perfectSplitting_X (ZMod p) p

/-- `Polynomial.zmodSplitting p` compatibly splits the maximal ideal `(X)` of `(ZMod p)[X]`. -/
theorem isCompatible_zmodSplitting_span_X (p : ℕ) [Fact p.Prime] :
    (zmodSplitting p).IsCompatible (Ideal.span {Polynomial.X}) :=
  isCompatible_perfectSplitting_span_X (ZMod p) p

/-- The ideal `Ideal.span {Polynomial.X - 1}` of `Polynomial (ZMod p)` is maximal. -/
theorem isMaximal_span_X_sub_one_zmod (p : ℕ) [Fact p.Prime] :
    (Ideal.span {(Polynomial.X : Polynomial (ZMod p)) - 1}).IsMaximal :=
  (map_one Polynomial.C : Polynomial.C (1 : ZMod p) = 1) ▸
    PrincipalIdealRing.isMaximal_of_irreducible (Polynomial.irreducible_X_sub_C 1)

/-- `Ideal.span {X - 1}` is maximal (hence radical) yet not `zmodSplitting p`-compatible. -/
theorem not_isCompatible_zmodSplitting_span_X_sub_one (p : ℕ) [Fact p.Prime] :
    ¬ (zmodSplitting p).IsCompatible (Ideal.span {(Polynomial.X : Polynomial (ZMod p)) - 1}) := by
  intro hcompat
  have himg := (zmodSplitting p).isCompatible_iff _ |>.mp hcompat _ (Ideal.subset_span rfl)
  rw [map_sub, zmodSplitting_X, map_one, zero_sub, neg_mem_iff, ← Ideal.eq_top_iff_one] at himg
  exact (isMaximal_span_X_sub_one_zmod p).ne_top himg

/-- Positive `[Nontrivial]` witness: `Polynomial (ZMod p)` is nontrivial and Frobenius split. -/
theorem isFrobeniusSplit_zmod_nontrivial (p : ℕ) [Fact p.Prime] :
    Nontrivial (Polynomial (ZMod p)) ∧ Ring.IsFrobeniusSplit (Polynomial (ZMod p)) p :=
  ⟨inferInstance, .of_splitting (zmodSplitting p)⟩

end Polynomial

namespace DualNumber

/-- Negative `[Nontrivial]` witness: `DualNumber (ZMod p)` has `(p : _) = 0` and is not split. -/
theorem not_isFrobeniusSplit_zmod_nontrivial (p : ℕ) [Fact p.Prime] :
    Nontrivial (DualNumber (ZMod p)) ∧ (p : DualNumber (ZMod p)) = 0 ∧
      ¬ Ring.IsFrobeniusSplit (DualNumber (ZMod p)) p := by
  refine ⟨inferInstance, by ext <;> [simp; rfl], fun hsplit ↦ ?_⟩
  have hred : IsReduced (DualNumber (ZMod p)) := hsplit.isReduced (DualNumber (ZMod p)) p
  have hnil : IsNilpotent (DualNumber.eps : DualNumber (ZMod p)) := ⟨2, DualNumber.eps_pow_two⟩
  exact one_ne_zero (congrArg TrivSqZeroExt.snd hnil.eq_zero |>.symm.trans DualNumber.snd_eps).symm

end DualNumber
