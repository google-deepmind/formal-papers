module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.FieldTheory.GaloisGroups.CycleTypes.Basic
public import TauCeti.RingTheory.Polynomial.FactorDegrees

import PaperLib.FieldTheory.GaloisGroups.JordanCriterion
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.IrreducibleRing
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.SpecificDegree
import TauCeti.FieldTheory.GaloisGroups.Discriminant.Basic
import TauCeti.FieldTheory.GaloisGroups.Orbits
import TauCeti.FieldTheory.GaloisGroups.Parity
import TauCeti.FieldTheory.GaloisGroups.Reduction
import TauCeti.GroupTheory.Perm.PermCongr

/-!
# Non-Monic Dedekind Reduction via Monicization

This module defines polynomial monicization `f.monicize = X^n + ∑ i < n, aᵢ aₙ^{n-1-i} X^i` and
extends Dedekind's modular reduction criterion to non-monic integral polynomials over `ℚ`.

## Main declarations

* `Polynomial.monicize`, `Polynomial.monicize_comp_C_mul_X`, `Polynomial.map_monicize`,
  `Polynomial.irreducible_monicize_iff`, `Polynomial.factorDegrees_monicize_eq`,
  `Polynomial.not_dvd_discr_monicize`, `Polynomial.irreducible_map_rat_of_irreducible_map_zmod`:
  monicization `aₙ^{n - 1} f(X / aₙ)` and preservation of irreducibility, good primes, and modular
  factor degrees.
* `Polynomial.Gal.rootSetMonicizeEquiv`, `Polynomial.Gal.galMonicizeMulEquiv`,
  `Polynomial.Gal.natCard_gal_monicize`, `Polynomial.Gal.cycleTypes_monicize`,
  `Polynomial.Gal.alternatingGroup_le_range_galActionHom_monicize_iff`,
  `Polynomial.Gal.surjective_galActionHom_monicize_iff`: root bijection `r ↦ aₙ r`, Galois group
  isomorphism, and invariance of alternating/symmetric Galois images.
* `Polynomial.Gal.alternatingGroup_le_range_galActionHom_of_not_dvd_discr_of_prime_dvd_lcm`,
  `Polynomial.Gal.alternatingGroup_le_range_galActionHom_of_monic_of_prime_dvd_lcm`,
  `Polynomial.Gal.surjective_galActionHom_of_not_dvd_discr_of_prime_dvd_lcm_of_irreducible_map`:
  non-monic and monic Dedekind-Jordan criteria over `ℚ`, with non-monic quintic witnesses.

## References

* John Cullinan, *On the Irreducibility of the Krawtchouck Polynomials*, arXiv:2212.07539 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Polynomial Equiv Equiv.Perm MulAction

/-! ### Part 1: Monicization over commutative rings, fields, and `ZMod p` -/

namespace Polynomial

section Monicize

variable {R : Type*} [CommRing R]

/-- The monicization `aₙ^{n - 1} f(X / aₙ)` of a polynomial `f` of degree `n` with leading
coefficient `aₙ`. When `1 ≤ f.natDegree`, `f.monicize` is monic of the same degree and satisfies
`f.monicize.comp (C f.leadingCoeff * X) = C (f.leadingCoeff ^ (f.natDegree - 1)) * f`. -/
noncomputable def monicize (f : R[X]) : R[X] :=
  X ^ f.natDegree + ∑ i ∈ Finset.range f.natDegree,
    C (f.coeff i * f.leadingCoeff ^ (f.natDegree - 1 - i)) * X ^ i

/-- Defining formula for `Polynomial.monicize`. -/
theorem monicize_def (f : R[X]) :
    f.monicize = X ^ f.natDegree + ∑ i ∈ Finset.range f.natDegree,
      C (f.coeff i * f.leadingCoeff ^ (f.natDegree - 1 - i)) * X ^ i := by rfl

/-- For `i < f.natDegree`, the `i`-th coefficient of `f.monicize` is
`f.coeff i * f.leadingCoeff ^ (f.natDegree - 1 - i)`. -/
theorem coeff_monicize_of_lt (f : R[X]) {i : ℕ} (hi : i < f.natDegree) :
    f.monicize.coeff i = f.coeff i * f.leadingCoeff ^ (f.natDegree - 1 - i) := by
  rw [monicize_def, coeff_add, coeff_X_pow, ite_eq_right hi.ne, zero_add, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]; simp_rw [eq_comm (a := i)]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hi)]

/-- For `f.natDegree < i`, the `i`-th coefficient of `f.monicize` vanishes. -/
theorem coeff_monicize_of_natDegree_lt (f : R[X]) {i : ℕ} (hi : f.natDegree < i) :
    f.monicize.coeff i = 0 := by
  rw [monicize_def, coeff_add, coeff_X_pow, ite_eq_right hi.ne', zero_add, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]; simp_rw [eq_comm (a := i)]
  rw [Finset.sum_ite_eq', ite_eq_right (by simp; omega)]

/-- The coefficient of `f.monicize` in degree `f.natDegree` is `1`. -/
theorem coeff_monicize_natDegree (f : R[X]) : f.monicize.coeff f.natDegree = 1 := by
  rw [monicize_def, coeff_add, coeff_X_pow_self, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]; simp_rw [eq_comm (a := f.natDegree)]
  rw [Finset.sum_ite_eq', ite_eq_right (by simp), add_zero]

/-- Monicization preserves the degree of any polynomial over a commutative ring. -/
@[simp]
theorem natDegree_monicize (f : R[X]) : f.monicize.natDegree = f.natDegree := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim f.monicize f]
  · refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦
      coeff_monicize_of_natDegree_lt f hi) (le_natDegree_of_ne_zero ?_)
    rw [coeff_monicize_natDegree]; exact one_ne_zero

/-- The leading coefficient of `f.monicize` is `1`. -/
theorem leadingCoeff_monicize (f : R[X]) : f.monicize.leadingCoeff = 1 := by
  rw [leadingCoeff, natDegree_monicize, coeff_monicize_natDegree]

/-- Every monicized polynomial is monic. -/
@[simp]
theorem monic_monicize (f : R[X]) : f.monicize.Monic := leadingCoeff_monicize f

/-- Substituting `aₙ * X` into `f.monicize` recovers `aₙ ^ (n - 1) * f` whenever
`1 ≤ f.natDegree`. -/
theorem monicize_comp_C_mul_X {f : R[X]} (hf : 1 ≤ f.natDegree) :
    f.monicize.comp (C f.leadingCoeff * X) = C (f.leadingCoeff ^ (f.natDegree - 1)) * f := by
  set n := f.natDegree; set a := f.leadingCoeff
  have hn : n = (n - 1) + 1 := (Nat.sub_add_cancel hf).symm
  rw [monicize_def, add_comp, X_pow_comp, sum_comp, mul_pow, ← C_pow]
  have hsum : ∑ x ∈ Finset.range n,
      (C (f.coeff x * a ^ (n - 1 - x)) * X ^ x).comp (C a * X) =
      C (a ^ (n - 1)) * ∑ x ∈ Finset.range n, C (f.coeff x) * X ^ x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxlt : x < n := Finset.mem_range.mp hx
    rw [mul_comp, C_comp, X_pow_comp, mul_pow, ← C_pow, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
    congr 2; rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega), mul_comm]
  have hlead : C (a ^ n) * X ^ n = C (a ^ (n - 1)) * (C a * X ^ n) := by
    rw [← mul_assoc, ← C_mul, ← pow_succ, ← hn]
  rw [hsum, hlead, add_comm, ← mul_add]
  congr 1
  conv_rhs => rw [f.as_sum_range, Finset.sum_range_succ]
  simp only [← C_mul_X_pow_eq_monomial]; rfl

/-- Mapping coefficients along a ring homomorphism that does not kill `f.leadingCoeff` commutes
with `monicize`. -/
theorem map_monicize {S : Type*} [CommRing S] (φ : R →+* S)
    {f : R[X]} (hlc : φ f.leadingCoeff ≠ 0) :
    f.monicize.map φ = (f.map φ).monicize := by
  rw [monicize_def, monicize_def, natDegree_map_of_leadingCoeff_ne_zero φ hlc,
    leadingCoeff_map_of_leadingCoeff_ne_zero φ hlc, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    map_mul, map_pow, coeff_map]

end Monicize

section MonicizeField

private noncomputable def rescaleRingEquiv {F : Type*} [Field F] {c : F} (hc : c ≠ 0) :
    F[X] ≃+* F[X] where
  toFun g := g.comp (C c * X)
  invFun g := g.comp (C c⁻¹ * X)
  left_inv g := by
    dsimp only; rw [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
      mul_inv_cancel₀ hc, C_1, one_mul, comp_X]
  right_inv g := by
    dsimp only; rw [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
      inv_mul_cancel₀ hc, C_1, one_mul, comp_X]
  map_mul' g h := mul_comp g h (C c * X)
  map_add' _ _ := Polynomial.add_comp

private theorem rescaleRingEquiv_symm_natDegree {F : Type*} [Field F] {c : F} (hc : c ≠ 0)
    (g : F[X]) : ((rescaleRingEquiv hc).symm g).natDegree = g.natDegree := by
  change (g.comp (C c⁻¹ * X)).natDegree = g.natDegree
  rw [natDegree_comp, natDegree_C_mul_X c⁻¹ (inv_ne_zero hc), mul_one]

/-- Over a field `F`, `f.monicize` is irreducible if and only if `f` is irreducible, whenever
`1 ≤ f.natDegree`. -/
theorem irreducible_monicize_iff {F : Type*} [Field F] {f : F[X]} (hf : 1 ≤ f.natDegree) :
    Irreducible f.monicize ↔ Irreducible f := by
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr fun h ↦ by simp [h] at hf
  rw [← MulEquiv.irreducible_iff (rescaleRingEquiv hlc).toMulEquiv]
  change Irreducible (f.monicize.comp (C f.leadingCoeff * X)) ↔ Irreducible f
  rw [monicize_comp_C_mul_X hf]
  exact irreducible_isUnit_mul (isUnit_C.mpr (pow_ne_zero _ hlc).isUnit)

/-- If `f` splits over an extension `E` of `F` and `1 ≤ f.natDegree`, then `f.monicize` also
splits over `E`. -/
theorem splits_map_monicize_of_splits_map {F E : Type*} [Field F] [Field E] [Algebra F E]
    {f : F[X]} (hf : 1 ≤ f.natDegree) (hsp : (f.map (algebraMap F E)).Splits) :
    (f.monicize.map (algebraMap F E)).Splits := by
  have hlc : algebraMap F E f.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap F E).injective).mpr
      (leadingCoeff_ne_zero.mpr fun h ↦ by simp [h] at hf)
  rw [map_monicize (algebraMap F E) hlc]
  set g := f.map (algebraMap F E)
  have hgdeg : 1 ≤ g.natDegree :=
    (natDegree_map_eq_of_injective (algebraMap F E).injective f).symm ▸ hf
  have hglc : g.leadingCoeff ≠ 0 :=
    leadingCoeff_map_of_leadingCoeff_ne_zero (algebraMap F E) hlc ▸ hlc
  rw [splits_iff_comp_splits_of_natDegree_eq_one (natDegree_C_mul_X g.leadingCoeff hglc),
    monicize_comp_C_mul_X hgdeg]
  exact (Splits.C _).mul hsp

end MonicizeField

section MonicizeZMod

open UniqueFactorizationMonoid TauCeti

/-- For an integral polynomial `f` of positive degree whose leading coefficient is not divisible
by a prime `p`, `f.monicize` has the same factor degrees modulo `p` as `f`. -/
theorem factorDegrees_monicize_eq (f : ℤ[X]) (p : ℕ) [Fact p.Prime]
    (hf : 1 ≤ f.natDegree) (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff) :
    f.monicize.factorDegrees p = f.factorDegrees p := by
  classical
  let φ := Int.castRingHom (ZMod p)
  have hlc' : φ f.leadingCoeff ≠ 0 := by simpa [φ, ZMod.intCast_zmod_eq_zero_iff_dvd] using hlc
  rw [factorDegrees_def, map_monicize φ hlc']
  set g := f.map φ
  have hg1 : 1 ≤ g.natDegree := (natDegree_map_of_leadingCoeff_ne_zero φ hlc').symm ▸ hf
  have hglc : g.leadingCoeff ≠ 0 := leadingCoeff_map_of_leadingCoeff_ne_zero φ hlc' ▸ hlc'
  let Φ := rescaleRingEquiv hglc
  set t := normalizedFactors g
  obtain ⟨u, hu⟩ := _root_.UniqueFactorizationMonoid.prod_normalizedFactors
    (leadingCoeff_ne_zero.mp hglc)
  have ht_ne : t ≠ 0 := fun ht0 ↦ by
    change t.prod * ↑u = g at hu; rw [ht0, Multiset.prod_zero, one_mul] at hu
    obtain ⟨a, _, ha_eq⟩ := Polynomial.isUnit_iff.mp u.isUnit
    have hdeg0 : g.natDegree = 0 := by rw [← hu, ← ha_eq, natDegree_C]
    omega
  obtain ⟨q₀, hq₀_mem⟩ := Multiset.exists_mem_of_ne_zero ht_ne
  let t' := t.erase q₀
  have ht_eq : t = q₀ ::ₘ t' := (Multiset.cons_erase hq₀_mem).symm
  let c := C (g.leadingCoeff ^ (g.natDegree - 1))
  let q₀' := c * Φ.symm ((u : (ZMod p)[X]) * q₀)
  have hq₀'_irr : Irreducible q₀' :=
    (irreducible_isUnit_mul (isUnit_C.mpr (pow_ne_zero _ hglc).isUnit)).mpr
      ((MulEquiv.irreducible_iff Φ.symm.toMulEquiv).mpr
        ((irreducible_isUnit_mul u.isUnit).mpr (irreducible_of_normalized_factor q₀ hq₀_mem)))
  let s : Multiset (ZMod p)[X] := q₀' ::ₘ t'.map Φ.symm
  have hs_irr : ∀ q ∈ s, Irreducible q := fun q hq ↦ by
    rcases Multiset.mem_cons.mp hq with rfl | hq
    · exact hq₀'_irr
    · obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hq
      exact (MulEquiv.irreducible_iff Φ.symm.toMulEquiv).mpr
        (irreducible_of_normalized_factor r (Multiset.mem_of_mem_erase hr))
  have hs_prod : g.monicize = s.prod := by
    apply Φ.injective
    rw [show Φ g.monicize = C (g.leadingCoeff ^ (g.natDegree - 1)) * g from
      monicize_comp_C_mul_X hg1]
    change c * g = Φ s.prod; rw [← hu]; change c * (t.prod * ↑u) = Φ s.prod
    rw [ht_eq, Multiset.prod_cons, ← mul_assoc, Multiset.prod_cons q₀' (t'.map Φ.symm), Φ.map_mul]
    have hq₀'_eq : Φ q₀' = Φ c * ((u : (ZMod p)[X]) * q₀) := by
      dsimp [q₀']; rw [Φ.map_mul, Φ.apply_symm_apply]
    have ht'_eq : Φ (t'.map Φ.symm).prod = t'.prod := by
      change Φ.toMonoidHom (t'.map Φ.symm).prod = t'.prod; rw [map_multiset_prod, Multiset.map_map]
      exact congrArg Multiset.prod
        ((Multiset.map_congr rfl fun r _ ↦ Φ.apply_symm_apply r).trans (Multiset.map_id t'))
    rw [hq₀'_eq, show Φ c = c from C_comp, ht'_eq]; ring
  have hfd_eq : Multiset.map Polynomial.natDegree (normalizedFactors g.monicize) =
      s.map Polynomial.natDegree := by
    rw [hs_prod, normalizedFactors_prod_eq s hs_irr, Multiset.map_map]
    exact Multiset.map_congr rfl fun _ _ ↦ Polynomial.natDegree_normalize
  obtain ⟨a, ha_unit, ha_eq⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hq₀'_deg : q₀'.natDegree = q₀.natDegree := by
    dsimp [q₀', c]; rw [natDegree_C_mul (pow_ne_zero _ hglc), rescaleRingEquiv_symm_natDegree,
      ← ha_eq, natDegree_C_mul ha_unit.ne_zero]
  have ht'_deg : (t'.map Φ.symm).map Polynomial.natDegree = t'.map Polynomial.natDegree := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun r _ ↦ rescaleRingEquiv_symm_natDegree hglc r
  rw [hfd_eq, Multiset.map_cons, hq₀'_deg, ht'_deg, ← Multiset.map_cons, ← ht_eq, factorDegrees_def]

/-- If `p` is a prime dividing neither `f.leadingCoeff` nor `f.discr`, and `1 ≤ f.natDegree`,
then `p` does not divide `f.monicize.discr`. -/
theorem not_dvd_discr_monicize (f : ℤ[X]) (p : ℕ) [Fact p.Prime]
    (hf : 1 ≤ f.natDegree) (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff) (hd : ¬ (p : ℤ) ∣ f.discr) :
    ¬ (p : ℤ) ∣ f.monicize.discr := by
  rw [← (monic_monicize f).separable_map_zmod_iff_not_dvd_discr p,
    PerfectField.separable_iff_squarefree]
  let φ := Int.castRingHom (ZMod p)
  have hlc' : φ f.leadingCoeff ≠ 0 := by simpa [φ, ZMod.intCast_zmod_eq_zero_iff_dvd] using hlc
  rw [map_monicize φ hlc']
  set g := f.map φ
  have hglc : g.leadingCoeff ≠ 0 := leadingCoeff_map_of_leadingCoeff_ne_zero φ hlc' ▸ hlc'
  let Φ := rescaleRingEquiv hglc
  have hsq : Squarefree g :=
    PerfectField.separable_iff_squarefree.mp ((f.separable_map_zmod_iff_not_dvd_discr p hlc).mpr hd)
  intro x hxx
  have hxx' : Φ x * Φ x ∣ Φ g.monicize := Φ.map_mul x x ▸ Φ.toRingHom.map_dvd hxx
  rw [show Φ g.monicize = C (g.leadingCoeff ^ (g.natDegree - 1)) * g from
    monicize_comp_C_mul_X ((natDegree_map_of_leadingCoeff_ne_zero φ hlc').symm ▸ hf)] at hxx'
  obtain ⟨u, hu⟩ := hsq (Φ x) ((isUnit_C.mpr (pow_ne_zero _ hglc).isUnit).dvd_mul_left.mp hxx')
  refine ⟨⟨Φ.symm (u : (ZMod p)[X]), Φ.symm ((u⁻¹ : (ZMod p)[X]ˣ) : (ZMod p)[X]), ?_, ?_⟩,
    Φ.injective (by simp [hu])⟩
  · rw [← Φ.symm.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Φ.symm.map_one]
  · rw [← Φ.symm.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Φ.symm.map_one]

/-- If an integral polynomial of positive degree has leading coefficient indivisible by `p` and is
irreducible modulo `p`, then its rational base change is irreducible over `ℚ`. -/
theorem irreducible_map_rat_of_irreducible_map_zmod {f : ℤ[X]} (hf : 1 ≤ f.natDegree)
    (p : ℕ) [Fact p.Prime] (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff)
    (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  have hlc_mod : Int.castRingHom (ZMod p) f.leadingCoeff ≠ 0 := by
    simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hlc
  have hirr_mon_mod : Irreducible (f.monicize.map (Int.castRingHom (ZMod p))) := by
    rw [map_monicize (Int.castRingHom (ZMod p)) hlc_mod,
      irreducible_monicize_iff ((natDegree_map_of_leadingCoeff_ne_zero _ hlc_mod).symm ▸ hf)]
    exact hirr
  have hirr_mon_Q : Irreducible (f.monicize.map (Int.castRingHom ℚ)) :=
    (monic_monicize f).irreducible_iff_irreducible_map_fraction_map.mp
      (Polynomial.Monic.irreducible_of_irreducible_map
        (Int.castRingHom (ZMod p)) f.monicize (monic_monicize f) hirr_mon_mod)
  have hlcQ : (Int.castRingHom ℚ) f.leadingCoeff ≠ 0 :=
    Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr fun h ↦ by simp [h] at hf)
  have hfQ1 : 1 ≤ (f.map (Int.castRingHom ℚ)).natDegree :=
    (natDegree_map_eq_of_injective
      (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective) f).symm ▸ hf
  rwa [map_monicize (Int.castRingHom ℚ) hlcQ, irreducible_monicize_iff hfQ1] at hirr_mon_Q

end MonicizeZMod

end Polynomial

/-! ### Part 2: Galois action invariance under monicization -/

namespace Polynomial.Gal

section MonicizeGal

private theorem algebraMap_leadingCoeff_ne_zero {F : Type*} [Field F] {f : F[X]}
    (hf : 1 ≤ f.natDegree) (E : Type*) [Field E] [Algebra F E] :
    algebraMap F E f.leadingCoeff ≠ 0 :=
  (map_ne_zero_iff _ (algebraMap F E).injective).mpr
    (leadingCoeff_ne_zero.mpr fun h ↦ by simp [h] at hf)

/-- Explicit bijection `r ↦ algebraMap F E f.leadingCoeff * r` from the root set of `f` in `E`
to the root set of `f.monicize` in `E`, for any polynomial `f : F[X]` with `1 ≤ f.natDegree`. -/
noncomputable def rootSetMonicizeEquiv {F : Type*} [Field F] (f : F[X])
    (hf : 1 ≤ f.natDegree) (E : Type*) [Field E] [Algebra F E] :
    f.rootSet E ≃ f.monicize.rootSet E where
  toFun r := ⟨algebraMap F E f.leadingCoeff * r, by
    rw [mem_rootSet]; refine ⟨(monic_monicize f).ne_zero, ?_⟩
    have hcomp := congrArg (aeval (r : E)) (monicize_comp_C_mul_X hf)
    rw [aeval_comp, map_mul, aeval_C, aeval_X, map_mul, aeval_C, map_pow,
      (mem_rootSet.mp r.property).2, mul_zero] at hcomp
    exact hcomp⟩
  invFun s := ⟨(algebraMap F E f.leadingCoeff)⁻¹ * s, by
    have hf0 : f ≠ 0 := fun h ↦ by simp [h] at hf
    have hlc := algebraMap_leadingCoeff_ne_zero hf E
    rw [mem_rootSet]; refine ⟨hf0, ?_⟩
    have hcomp := congrArg (aeval ((algebraMap F E f.leadingCoeff)⁻¹ * s))
      (monicize_comp_C_mul_X hf)
    rw [aeval_comp, map_mul, aeval_C, aeval_X, mul_inv_cancel_left₀ hlc,
        (mem_rootSet.mp s.property).2,
      map_mul, aeval_C, map_pow, eq_comm, mul_eq_zero] at hcomp
    exact hcomp.resolve_left (pow_ne_zero _ hlc)⟩
  left_inv r := Subtype.ext (inv_mul_cancel_left₀ (algebraMap_leadingCoeff_ne_zero hf E) (r : E))
  right_inv s := Subtype.ext (mul_inv_cancel_left₀ (algebraMap_leadingCoeff_ne_zero hf E) (s : E))

@[simp]
theorem coe_rootSetMonicizeEquiv_apply {F : Type*} [Field F] (f : F[X])
    (hf : 1 ≤ f.natDegree) (E : Type*) [Field E] [Algebra F E] (r : f.rootSet E) :
    ((rootSetMonicizeEquiv f hf E r : f.monicize.rootSet E) : E) =
      algebraMap F E f.leadingCoeff * r := by rfl

@[simp]
theorem coe_rootSetMonicizeEquiv_symm_apply {F : Type*} [Field F] (f : F[X])
    (hf : 1 ≤ f.natDegree) (E : Type*) [Field E] [Algebra F E] (s : f.monicize.rootSet E) :
    (((rootSetMonicizeEquiv f hf E).symm s : f.rootSet E) : E) =
      (algebraMap F E f.leadingCoeff)⁻¹ * s := by rfl

/-- The root bijection `rootSetMonicizeEquiv` intertwines the restricted Galois actions of any
common splitting extension `E / F`. -/
theorem galActionHom_restrict_rootSetMonicizeEquiv {F : Type*} [Field F] (f : F[X])
    (hf : 1 ≤ f.natDegree) (E : Type*) [Field E] [Algebra F E]
    [Fact ((f.map (algebraMap F E)).Splits)]
    [Fact ((f.monicize.map (algebraMap F E)).Splits)]
    (φ : Gal(E/F)) (r : f.rootSet E) :
    Gal.galActionHom f.monicize E (Gal.restrict f.monicize E φ)
        (rootSetMonicizeEquiv f hf E r) =
      rootSetMonicizeEquiv f hf E (Gal.galActionHom f E (Gal.restrict f E φ) r) := by
  apply Subtype.ext
  rw [Gal.galActionHom_restrict, coe_rootSetMonicizeEquiv_apply,
    coe_rootSetMonicizeEquiv_apply, Gal.galActionHom_restrict, map_mul, AlgEquiv.commutes]

/-- In any normal splitting extension `E / F`, the permutation image of `f.monicize` is the
transport of the permutation image of `f` along `rootSetMonicizeEquiv`. -/
theorem range_galActionHom_monicize_eq_map {F : Type*} [Field F] (f : F[X])
    (hf : 1 ≤ f.natDegree) (E : Type*) [Field E] [Algebra F E] [Normal F E]
    [Fact ((f.map (algebraMap F E)).Splits)]
    [Fact ((f.monicize.map (algebraMap F E)).Splits)] :
    (Gal.galActionHom f.monicize E).range =
      (Gal.galActionHom f E).range.map
        (Equiv.permCongrHom (rootSetMonicizeEquiv f hf E)).toMonoidHom := by
  let e := rootSetMonicizeEquiv f hf E
  have hcomp : (Gal.galActionHom f.monicize E).comp (Gal.restrict f.monicize E) =
      (Equiv.permCongrHom e).toMonoidHom.comp
        ((Gal.galActionHom f E).comp (Gal.restrict f E)) :=
    MonoidHom.ext fun φ ↦ Equiv.ext fun y ↦ by
      simpa [e] using galActionHom_restrict_rootSetMonicizeEquiv f hf E φ (e.symm y)
  have hg : (Gal.galActionHom f.monicize E).range =
      ((Gal.galActionHom f.monicize E).comp (Gal.restrict f.monicize E)).range := by
    rw [MonoidHom.range_comp,
      MonoidHom.range_eq_top.mpr (Gal.restrict_surjective f.monicize E), ← MonoidHom.range_eq_map]
  rw [hg, hcomp, MonoidHom.range_comp, MonoidHom.range_comp,
    MonoidHom.range_eq_top.mpr (Gal.restrict_surjective f E), ← MonoidHom.range_eq_map]

/-- Canonical group isomorphism `f.Gal ≃* f.monicize.Gal` for any polynomial `f : F[X]` with
`1 ≤ f.natDegree`. -/
noncomputable def galMonicizeMulEquiv {F : Type*} [Field F] (f : F[X])
    (hf : 1 ≤ f.natDegree) : f.Gal ≃* f.monicize.Gal := by
  let K := AlgebraicClosure F
  let hsp₁ : Fact ((f.map (algebraMap F K)).Splits) := ⟨IsAlgClosed.splits _⟩
  let hsp₂ : Fact ((f.monicize.map (algebraMap F K)).Splits) := ⟨IsAlgClosed.splits _⟩
  let φ₁ : Gal(K/F) →* f.Gal := @Gal.restrict F _ f K _ _ hsp₁
  let φ₂ : Gal(K/F) →* f.monicize.Gal := @Gal.restrict F _ f.monicize K _ _ hsp₂
  have hsurj₁ : Function.Surjective φ₁ := @Gal.restrict_surjective F _ f K _ _ hsp₁ _
  have hsurj₂ : Function.Surjective φ₂ := @Gal.restrict_surjective F _ f.monicize K _ _ hsp₂ _
  let e := rootSetMonicizeEquiv f hf K
  have hinter : ∀ ψ : Gal(K/F),
      e.permCongr (@Gal.galActionHom F _ f K _ _ hsp₁ (φ₁ ψ)) =
        @Gal.galActionHom F _ f.monicize K _ _ hsp₂ (φ₂ ψ) := fun ψ ↦
    Equiv.ext fun y ↦ by
      simpa [e, φ₁, φ₂] using
        (@galActionHom_restrict_rootSetMonicizeEquiv F _ f hf K _ _ hsp₁ hsp₂ ψ (e.symm y)).symm
  have hker : φ₁.ker = φ₂.ker := by
    ext ψ; rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · apply @Gal.galActionHom_injective F _ f.monicize K _ _ hsp₂
      rw [← hinter ψ, h1, map_one]; exact Equiv.Perm.ext fun _ ↦ by simp
    · apply @Gal.galActionHom_injective F _ f K _ _ hsp₁
      apply e.permCongr.injective
      rw [hinter ψ, h2, map_one]; exact Equiv.Perm.ext fun _ ↦ by simp
  exact (QuotientGroup.quotientKerEquivOfSurjective φ₁ hsurj₁).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ₂ hsurj₂))

/-- Monicization preserves the order of the Galois group of `f` whenever `1 ≤ f.natDegree`. -/
theorem natCard_gal_monicize {F : Type*} [Field F] (f : F[X]) (hf : 1 ≤ f.natDegree) :
    Nat.card f.monicize.Gal = Nat.card f.Gal :=
  (Nat.card_congr (galMonicizeMulEquiv f hf).toEquiv).symm

/-- Monicization preserves the intrinsic set of Galois cycle types of `f` whenever
`1 ≤ f.natDegree`. -/
theorem cycleTypes_monicize {F : Type*} [Field F] (f : F[X]) (hf : 1 ≤ f.natDegree) :
    Gal.cycleTypes f.monicize = Gal.cycleTypes f := by
  classical
  let K := AlgebraicClosure F
  let hsp₁ : Fact ((f.map (algebraMap F K)).Splits) := ⟨IsAlgClosed.splits _⟩
  let hsp₂ : Fact ((f.monicize.map (algebraMap F K)).Splits) := ⟨IsAlgClosed.splits _⟩
  have hinter : ∀ ψ : Gal(K/F), (rootSetMonicizeEquiv f hf K).permCongr
      (@Gal.galActionHom F _ f K _ _ hsp₁ (@Gal.restrict F _ f K _ _ hsp₁ ψ)) =
      @Gal.galActionHom F _ f.monicize K _ _ hsp₂
        (@Gal.restrict F _ f.monicize K _ _ hsp₂ ψ) := fun ψ ↦
    Equiv.ext fun y ↦ by
      simpa using (@galActionHom_restrict_rootSetMonicizeEquiv F _ f hf K _ _ hsp₁ hsp₂ ψ
        ((rootSetMonicizeEquiv f hf K).symm y)).symm
  rw [@Gal.cycleTypes_eq F _ f.monicize K _ _ hsp₂, @Gal.cycleTypes_eq F _ f K _ _ hsp₁]
  ext t; simp only [Set.mem_range]
  refine ⟨fun ⟨τ, hτ⟩ ↦ ?_, fun ⟨σ, hσ⟩ ↦ ?_⟩
  · obtain ⟨ψ, rfl⟩ := (@Gal.restrict_surjective F _ f.monicize K _ _ hsp₂ _) τ
    exact ⟨@Gal.restrict F _ f K _ _ hsp₁ ψ,
      by rw [← hτ, ← hinter ψ, Equiv.Perm.fullCycleType_permCongr]⟩
  · obtain ⟨ψ, rfl⟩ := (@Gal.restrict_surjective F _ f K _ _ hsp₁ _) σ
    exact ⟨@Gal.restrict F _ f.monicize K _ _ hsp₂ ψ,
      by rw [← hσ, ← hinter ψ, Equiv.Perm.fullCycleType_permCongr]⟩

private theorem alternatingGroup_map_permCongrHom {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) :
    (alternatingGroup α).map e.permCongrHom.toMonoidHom = alternatingGroup β := by
  ext σ; simp only [Subgroup.mem_map_equiv, Equiv.Perm.mem_alternatingGroup]
  change Equiv.Perm.sign (e.symm.permCongr σ) = 1 ↔ Equiv.Perm.sign σ = 1
  rw [Equiv.Perm.sign_permCongr]

private theorem range_galActionHom_eq_map_rootsEquivRoots {F : Type*} [Field F] (g : F[X])
    (K E : Type*) [Field K] [Algebra F K] [Field E] [Algebra F E]
    [Fact ((g.map (algebraMap F K)).Splits)] [Fact ((g.map (algebraMap F E)).Splits)] :
    (Gal.galActionHom g E).range =
      (Gal.galActionHom g K).range.map (Gal.rootsEquivRoots g K E).permCongrHom.toMonoidHom := by
  ext σ; simp only [MonoidHom.mem_range, Subgroup.mem_map]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨_, ⟨x, rfl⟩, hx ▸ (Gal.galActionHom_eq_permCongr g K E x).symm⟩,
    fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦ ⟨x, (Gal.galActionHom_eq_permCongr g K E x).trans hx⟩⟩

/-- The Galois image of `f` contains the alternating group on its roots in `E` if and only if
the Galois image of `f.monicize` contains the alternating group on its roots in `E`. -/
theorem alternatingGroup_le_range_galActionHom_monicize_iff {F : Type*} [Field F]
    (f : F[X]) (hf : 1 ≤ f.natDegree) (E : Type*) [Field E] [DecidableEq E] [Algebra F E]
    [Fact ((f.map (algebraMap F E)).Splits)] [Fact ((f.monicize.map (algebraMap F E)).Splits)] :
    alternatingGroup (f.rootSet E) ≤ (Gal.galActionHom f E).range ↔
      alternatingGroup (f.monicize.rootSet E) ≤ (Gal.galActionHom f.monicize E).range := by
  classical
  let K := AlgebraicClosure F
  let : Fact ((f.map (algebraMap F K)).Splits) := ⟨IsAlgClosed.splits _⟩
  let : Fact ((f.monicize.map (algebraMap F K)).Splits) := ⟨IsAlgClosed.splits _⟩
  rw [range_galActionHom_eq_map_rootsEquivRoots f K E,
    ← alternatingGroup_map_permCongrHom (Gal.rootsEquivRoots f K E),
    Subgroup.map_le_map_iff_of_injective (Gal.rootsEquivRoots f K E).permCongrHom.injective,
    range_galActionHom_eq_map_rootsEquivRoots f.monicize K E,
    ← alternatingGroup_map_permCongrHom (Gal.rootsEquivRoots f.monicize K E),
    Subgroup.map_le_map_iff_of_injective
      (Gal.rootsEquivRoots f.monicize K E).permCongrHom.injective,
    range_galActionHom_monicize_eq_map f hf K,
    ← alternatingGroup_map_permCongrHom (rootSetMonicizeEquiv f hf K),
    Subgroup.map_le_map_iff_of_injective (rootSetMonicizeEquiv f hf K).permCongrHom.injective]

private theorem range_galActionHom_le_alternatingGroup_monicize_iff {F : Type*} [Field F]
    (f : F[X]) (hf : 1 ≤ f.natDegree) (E : Type*) [Field E] [DecidableEq E] [Algebra F E]
    [Fact ((f.map (algebraMap F E)).Splits)] [Fact ((f.monicize.map (algebraMap F E)).Splits)] :
    (Gal.galActionHom f E).range ≤ alternatingGroup (f.rootSet E) ↔
      (Gal.galActionHom f.monicize E).range ≤ alternatingGroup (f.monicize.rootSet E) := by
  classical
  let K := AlgebraicClosure F
  let : Fact ((f.map (algebraMap F K)).Splits) := ⟨IsAlgClosed.splits _⟩
  let : Fact ((f.monicize.map (algebraMap F K)).Splits) := ⟨IsAlgClosed.splits _⟩
  rw [range_galActionHom_eq_map_rootsEquivRoots f K E,
    ← alternatingGroup_map_permCongrHom (Gal.rootsEquivRoots f K E),
    Subgroup.map_le_map_iff_of_injective (Gal.rootsEquivRoots f K E).permCongrHom.injective,
    range_galActionHom_eq_map_rootsEquivRoots f.monicize K E,
    ← alternatingGroup_map_permCongrHom (Gal.rootsEquivRoots f.monicize K E),
    Subgroup.map_le_map_iff_of_injective
      (Gal.rootsEquivRoots f.monicize K E).permCongrHom.injective,
    range_galActionHom_monicize_eq_map f hf K,
    ← alternatingGroup_map_permCongrHom (rootSetMonicizeEquiv f hf K),
    Subgroup.map_le_map_iff_of_injective (rootSetMonicizeEquiv f hf K).permCongrHom.injective]

/-- The Galois group of `f` acts as the full symmetric group on its roots in `E` if and only if
the Galois group of `f.monicize` does. -/
theorem surjective_galActionHom_monicize_iff {F : Type*} [Field F]
    (f : F[X]) (hf : 1 ≤ f.natDegree) (E : Type*) [Field E] [Algebra F E]
    [Fact ((f.map (algebraMap F E)).Splits)] [Fact ((f.monicize.map (algebraMap F E)).Splits)] :
    Function.Surjective (Gal.galActionHom f E) ↔
      Function.Surjective (Gal.galActionHom f.monicize E) := by
  have hbij₁ := Nat.bijective_iff_injective_and_card (Gal.galActionHom f E)
  have hbij₂ := Nat.bijective_iff_injective_and_card (Gal.galActionHom f.monicize E)
  have hperm := Nat.card_congr (Equiv.permCongr (rootSetMonicizeEquiv f hf E)).symm
  refine ⟨fun h₁ ↦ (hbij₂.mpr ⟨Gal.galActionHom_injective f.monicize E, ?_⟩).2,
    fun h₂ ↦ (hbij₁.mpr ⟨Gal.galActionHom_injective f E, ?_⟩).2⟩
  · rw [natCard_gal_monicize f hf, (hbij₁.mp ⟨Gal.galActionHom_injective f E, h₁⟩).2, hperm]
  · rw [← natCard_gal_monicize f hf,
      (hbij₂.mp ⟨Gal.galActionHom_injective f.monicize E, h₂⟩).2, hperm]

end MonicizeGal

/-! ### Part 3: Non-monic Dedekind-Jordan criteria and witnesses -/

open TauCeti

attribute [local instance] Gal.splits_ℚ_ℂ

/-- **Non-monic Dedekind-Jordan criterion.** For an irreducible integral polynomial `f` (not
assumed monic), if `p` is a prime dividing neither `f.leadingCoeff` nor `f.discr`, and `ℓ` is a
prime with `f.natDegree < 2 * ℓ`, `ℓ + 3 ≤ f.natDegree`, and `ℓ ∣ (f.factorDegrees p).lcm`, then
the Galois group of `f` over `ℚ` contains the alternating group on its complex roots. -/
theorem alternatingGroup_le_range_galActionHom_of_not_dvd_discr_of_prime_dvd_lcm
    {f : ℤ[X]} (hirr : Irreducible f) (p : ℕ) [Fact p.Prime]
    (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff) (hd : ¬ (p : ℤ) ∣ f.discr)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hlt : f.natDegree < 2 * ℓ) (hle : ℓ + 3 ≤ f.natDegree)
    (hdvd : ℓ ∣ (f.factorDegrees p).lcm) :
    alternatingGroup ((f.map (Int.castRingHom ℚ)).rootSet ℂ) ≤
      (Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ).range := by
  have h2ℓ : 2 ≤ ℓ := hℓ.two_le; have hf1 : 1 ≤ f.natDegree := by omega
  have hprim : f.IsPrimitive := isPrimitive_iff_isUnit_of_C_dvd.mpr fun r ⟨q, hq⟩ ↦ by
    rcases hirr.isUnit_or_isUnit hq with hu | hu
    · exact isUnit_C.mp hu
    · obtain ⟨c, _, rfl⟩ := Polynomial.isUnit_iff.mp hu
      rw [hq, ← C_mul, natDegree_C] at hf1; omega
  set fQ := f.map (Int.castRingHom ℚ)
  have hirrQ : Irreducible fQ :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hirr
  have hfQ_deg : fQ.natDegree = f.natDegree := natDegree_map_eq_of_injective Int.cast_injective f
  have hcard : Nat.card (fQ.rootSet ℂ) = f.natDegree := by
    rw [Nat.card_eq_fintype_card, card_rootSet_eq_natDegree hirrQ.separable Fact.out, hfQ_deg]
  have hmem_mon := factorDegrees_mem_cycleTypes (monic_monicize f) p
    (not_dvd_discr_monicize f p hf1 hlc hd)
  rw [factorDegrees_monicize_eq f p hf1 hlc,
    map_monicize (Int.castRingHom ℚ) (Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hirr.ne_zero)),
    Gal.cycleTypes_monicize fQ (hfQ_deg ▸ hf1)] at hmem_mon
  obtain ⟨σ, hσG, hσct⟩ := (Gal.mem_cycleTypes_iff_exists_mem_range fQ ℂ).mp hmem_mon
  have hσord : ℓ ∣ orderOf σ := by
    rwa [← Equiv.Perm.lcm_parts_partition, ← Equiv.Perm.fullCycleType_def, hσct]
  exact Equiv.Perm.alternatingGroup_le_of_isPretransitive_of_prime_dvd_orderOf
    (isPretransitive_range_galActionHom ℂ hirrQ) hℓ (hcard ▸ hlt) (hcard ▸ hle) hσG hσord

/-- **Monic Dedekind-Jordan criterion.** For an irreducible monic integral polynomial `f`, if
`p` is a prime not dividing `f.discr` and `ℓ` is a prime with `f.natDegree < 2 * ℓ`,
`ℓ + 3 ≤ f.natDegree`, and `ℓ ∣ (f.factorDegrees p).lcm`, then the Galois group of `f` over `ℚ`
contains the alternating group on its complex roots. -/
theorem alternatingGroup_le_range_galActionHom_of_monic_of_prime_dvd_lcm
    {f : ℤ[X]} (hf : f.Monic) (hirr : Irreducible f) (p : ℕ) [Fact p.Prime]
    (hd : ¬ (p : ℤ) ∣ f.discr) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hlt : f.natDegree < 2 * ℓ) (hle : ℓ + 3 ≤ f.natDegree)
    (hdvd : ℓ ∣ (f.factorDegrees p).lcm) :
    alternatingGroup ((f.map (Int.castRingHom ℚ)).rootSet ℂ) ≤
      (Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ).range :=
  alternatingGroup_le_range_galActionHom_of_not_dvd_discr_of_prime_dvd_lcm hirr p
    (by rw [hf.leadingCoeff]; exact_mod_cast (Fact.out : p.Prime).not_dvd_one) hd ℓ hℓ hlt hle hdvd

/-- **Non-monic Dedekind-Jordan criterion for `Sₙ` via an even-degree irreducible reduction.**
If `f : ℤ[X]` has even degree `n` with `ℓ ∣ (f.factorDegrees p).lcm` at a good prime `p` for
`ℓ < n < 2 * ℓ` (`ℓ + 3 ≤ n`) and is irreducible modulo some prime `q ∤ f.leadingCoeff`, then
`Gal(f/ℚ)` acts as the full symmetric group on the complex roots of `f` and `f.discr` is not a
square in `ℚ`. -/
theorem surjective_galActionHom_of_not_dvd_discr_of_prime_dvd_lcm_of_irreducible_map
    {f : ℤ[X]} (hirr : Irreducible f) (heven : Even f.natDegree)
    (q : ℕ) [Fact q.Prime] (hlcq : ¬ (q : ℤ) ∣ f.leadingCoeff)
    (hirrq : Irreducible (f.map (Int.castRingHom (ZMod q))))
    (p : ℕ) [Fact p.Prime] (hlcp : ¬ (p : ℤ) ∣ f.leadingCoeff) (hdp : ¬ (p : ℤ) ∣ f.discr)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hlt : f.natDegree < 2 * ℓ) (hle : ℓ + 3 ≤ f.natDegree)
    (hdvd : ℓ ∣ (f.factorDegrees p).lcm) :
    Function.Surjective (Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ) ∧
      ¬ IsSquare ((f.map (Int.castRingHom ℚ)).discr) := by
  have h2ℓ : 2 ≤ ℓ := hℓ.two_le; have hf2 : 2 ≤ f.natDegree := by omega
  have hf1 : 1 ≤ f.natDegree := by omega
  have hA := alternatingGroup_le_range_galActionHom_of_not_dvd_discr_of_prime_dvd_lcm
    hirr p hlcp hdp ℓ hℓ hlt hle hdvd
  set fQ := f.map (Int.castRingHom ℚ)
  have hfQ1 : 1 ≤ fQ.natDegree := (natDegree_map_eq_of_injective
    (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective) f).symm ▸ hf1
  have hlcq' : Int.castRingHom (ZMod q) f.leadingCoeff ≠ 0 := by
    simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hlcq
  have hirr_mon_q : Irreducible (f.monicize.map (Int.castRingHom (ZMod q))) := by
    rw [map_monicize (Int.castRingHom (ZMod q)) hlcq',
      irreducible_monicize_iff ((natDegree_map_of_leadingCoeff_ne_zero _ hlcq').symm ▸ hf1)]
    exact hirrq
  have hnotA_mon : ¬ (Gal.galActionHom (f.monicize.map (Int.castRingHom ℚ)) ℂ).range ≤
      alternatingGroup ((f.monicize.map (Int.castRingHom ℚ)).rootSet ℂ) := fun hle ↦
    not_irreducible_map_of_even_natDegree_of_range_le_alternatingGroup
      (monic_monicize f) (by simpa using hf2) (by simpa using heven) hle q hirr_mon_q
  have hnotA : ¬ (Gal.galActionHom fQ ℂ).range ≤ alternatingGroup (fQ.rootSet ℂ) := fun hleA ↦ by
    classical
    refine hnotA_mon ?_
    rw [map_monicize (Int.castRingHom ℚ)
      (Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hirr.ne_zero))]
    exact (range_galActionHom_le_alternatingGroup_monicize_iff fQ hfQ1 ℂ).mp hleA
  have hirrQ : Irreducible fQ := irreducible_map_rat_of_irreducible_map_zmod hf1 q hlcq hirrq
  refine ⟨(MonoidHom.range_eq_top).mp
    (Equiv.Perm.eq_top_of_alternatingGroup_le_of_not_le hA hnotA), ?_⟩
  rwa [hirrQ.separable.isSquare_discr_iff_sign_eq_one (by simp),
    Gal.sign_eq_one_iff_range_le_alternatingGroup fQ ℂ]

private theorem zmod5_unit_two : IsUnit (2 : ZMod 5) := by decide

private theorem zmod5_quintic_root : ∀ x : ZMod 5, x ^ 5 + 4 * x + 3 ≠ 0 := by decide

private theorem zmod5_quintic_quad :
    ∀ a b : ZMod 5, ¬ (a ^ 4 - 3 * a ^ 2 * b + b ^ 2 + 4 = 0 ∧
      a ^ 3 * b - 2 * a * b ^ 2 + 3 = 0) := by decide

private theorem zmod7_unit_two : IsUnit (2 : ZMod 7) := by decide

private theorem zmod7_quad_ne_zero : ∀ x : ZMod 7, x ^ 2 + 2 * x + 5 ≠ 0 := by decide

private theorem zmod7_cubic_ne_zero : ∀ x : ZMod 7, x ^ 3 + 5 * x ^ 2 + 6 * x + 5 ≠ 0 := by decide

/-- The non-monic quintic `2 * X ^ 5 - X - 1` factors over `ℚ` as
`(X - 1) * (2 * X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + 2 * X + 1)`; because `1` is fixed by every
`ℚ`-automorphism, its Galois action on complex roots is not surjective onto `S₅`. -/
theorem not_surjective_galActionHom_two_mul_X_pow_five_sub_X_sub_one :
    ¬ Function.Surjective
      (Gal.galActionHom ((2 * X ^ 5 - X - 1 : ℤ[X]).map (Int.castRingHom ℚ)) ℂ) := by
  set fQ : ℚ[X] := (2 * X ^ 5 - X - 1 : ℤ[X]).map (Int.castRingHom ℚ)
  have hfQ_eq : fQ = C 2 * X ^ 5 - X - C 1 := by
    dsimp [fQ]; simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_one]; rw [← C_ofNat, ← C_1]
  have hfQ0 : fQ ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : ℚ[X] ↦ p.eval 0) h0; rw [hfQ_eq] at hc; simp at hc
  have hr1_eval : aeval (1 : ℂ) fQ = 0 := by
    rw [hfQ_eq]; simp only [map_sub, map_mul, aeval_C, map_pow, aeval_X]; norm_num
  let r₁ : fQ.rootSet ℂ := ⟨1, (Polynomial.mem_rootSet_of_ne hfQ0).mpr hr1_eval⟩
  let g : ℚ[X] := C 2 * X ^ 4 + C 2 * X ^ 3 + C 2 * X ^ 2 + C 2 * X + C 1
  have hfac : fQ = (X - C 1) * g := by rw [hfQ_eq]; dsimp [g]; simp only [map_ofNat, map_one]; ring
  have hg_deg : g.natDegree = 4 := by dsimp [g]; compute_degree!
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ g
    (natDegree_pos_iff_degree_pos.mp (by omega)).ne'
  have hz_ne : z ≠ 1 := by
    rintro rfl; dsimp [g] at hz
    simp only [map_add, map_mul, aeval_C, map_pow, aeval_X] at hz; norm_num at hz
  let r₂ : fQ.rootSet ℂ := ⟨z, (Polynomial.mem_rootSet_of_ne hfQ0).mpr
    (by rw [hfac, map_mul, hz, mul_zero])⟩
  intro hsurj; obtain ⟨σ, hσ⟩ := hsurj (Equiv.swap r₁ r₂)
  have hfix : (Gal.galActionHom fQ ℂ σ r₁ : ℂ) = 1 := by
    have hr1' : (1 : fQ.SplittingField) ∈ fQ.rootSet fQ.SplittingField := by
      rw [Polynomial.mem_rootSet_of_ne hfQ0, hfQ_eq]
      simp only [map_sub, map_mul, aeval_C, map_pow, aeval_X]; norm_num
    have hmap : Gal.rootsEquivRootsAux fQ ℂ ⟨1, hr1'⟩ = r₁ :=
      Subtype.ext (map_one (IsScalarTower.toAlgHom ℚ fQ.SplittingField ℂ))
    rw [← hmap, Gal.galActionHom, MulAction.toPermHom_apply, MulAction.toPerm_apply,
      Gal.smul_def, Equiv.symm_apply_apply]
    change (IsScalarTower.toAlgHom ℚ fQ.SplittingField ℂ) (σ (1 : fQ.SplittingField)) = 1
    rw [map_one σ, map_one]
  exact hz_ne ((show (Gal.galActionHom fQ ℂ σ r₁ : ℂ) = z by
    rw [hσ, Equiv.swap_apply_left]).symm.trans hfix)

/-- **Non-monic quintic witness.** The non-monic quintic `2 * X ^ 5 + 3 * X + 1` has full Galois
group `S₅` over `ℚ`, proved via non-monic Dedekind reduction modulo `5` and modulo `7`. -/
theorem surjective_galActionHom_two_mul_X_pow_five_add_three_mul_X_add_one :
    Function.Surjective
      (Gal.galActionHom ((2 * X ^ 5 + 3 * X + 1 : ℤ[X]).map (Int.castRingHom ℚ)) ℂ) := by
  set f : ℤ[X] := 2 * X ^ 5 + 3 * X + 1
  have hf_eq : f = C 2 * X ^ 5 + C 3 * X + C 1 := by dsimp [f]; rw [← C_ofNat, ← C_ofNat, ← C_1]
  set fQ : ℚ[X] := f.map (Int.castRingHom ℚ)
  have hf_deg : f.natDegree = 5 := by rw [hf_eq]; compute_degree!
  have hlc : f.leadingCoeff = 2 := by rw [leadingCoeff, hf_deg, hf_eq]; compute_degree!
  have hf1 : 1 ≤ f.natDegree := by omega
  have h5_prime : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h7_prime : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h5_nlc : ¬ ((5 : ℕ) : ℤ) ∣ f.leadingCoeff := by rw [hlc]; decide
  have h7_nlc : ¬ ((7 : ℕ) : ℤ) ∣ f.leadingCoeff := by rw [hlc]; decide
  have hirr5 : Irreducible (f.map (Int.castRingHom (ZMod 5))) := by
    have hmap5 : f.map (Int.castRingHom (ZMod 5)) =
        C (2 : ZMod 5) * (X ^ 5 + C (4 : ZMod 5) * X + C (3 : ZMod 5)) := by
      rw [hf_eq]; simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C]
      rw [show (Int.castRingHom (ZMod 5)) 2 = 2 from rfl,
        show (Int.castRingHom (ZMod 5)) 3 = 3 from rfl,
        show (Int.castRingHom (ZMod 5)) 1 = 1 from rfl,
        show (C (1 : ZMod 5) : (ZMod 5)[X]) = C 2 * C 3 by rw [← C_mul]; congr 1,
        show (C (3 : ZMod 5) : (ZMod 5)[X]) = C 2 * C 4 by rw [← C_mul]; congr 1]; ring
    rw [hmap5]; exact (irreducible_isUnit_mul (isUnit_C.mpr zmod5_unit_two)).mpr
      (irreducible_X_pow_five_add_C_mul_X_add_C zmod5_quintic_root zmod5_quintic_quad)
  have hirrQ : Irreducible fQ := irreducible_map_rat_of_irreducible_map_zmod hf1 5 h5_nlc hirr5
  let q₂ : (ZMod 7)[X] := X ^ 2 + C 2 * X + C 5
  let q₃ : (ZMod 7)[X] := X ^ 3 + C 5 * X ^ 2 + C 6 * X + C 5
  have hq₂_deg : q₂.natDegree = 2 := by dsimp [q₂]; compute_degree!
  have hq₃_deg : q₃.natDegree = 3 := by dsimp [q₃]; compute_degree!
  have hq₂_irr : Irreducible q₂ :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hq₂_deg]; decide)
      fun x hx ↦ zmod7_quad_ne_zero x (by simpa [q₂] using hx)
  have hq₃_irr : Irreducible q₃ :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hq₃_deg]; decide)
      fun x hx ↦ zmod7_cubic_ne_zero x (by simpa [q₃] using hx)
  have hmap7 : f.map (Int.castRingHom (ZMod 7)) =
      ({C 2 * q₂, q₃} : Multiset (ZMod 7)[X]).prod := by
    rw [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton, hf_eq]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C]
    rw [show (Int.castRingHom (ZMod 7)) 2 = 2 from rfl,
      show (Int.castRingHom (ZMod 7)) 3 = 3 from rfl,
      show (Int.castRingHom (ZMod 7)) 1 = 1 from rfl]; ring_nf
    have hc0 : (C (1 : ZMod 7) : (ZMod 7)[X]) = C 2 * C 5 * C 5 := by simp only [← C_mul]; congr 1
    have hc1 : (C (3 : ZMod 7) : (ZMod 7)[X]) = C 2 * C 2 * C 5 + C 2 * C 5 * C 6 := by
      simp only [← C_mul, ← C_add]; congr 1
    have hc2 : (0 : (ZMod 7)[X]) = C 2 * C 5 + C 2 * C 2 * C 6 + C 2 * C 5 * C 5 := by
      rw [← C_0]; simp only [← C_mul, ← C_add]; congr 1
    have hc3 : (0 : (ZMod 7)[X]) = C 2 * C 6 + C 2 * C 2 * C 5 + C 2 * C 5 := by
      rw [← C_0]; simp only [← C_mul, ← C_add]; congr 1
    have hc4 : (0 : (ZMod 7)[X]) = C 2 * C 5 + C 2 * C 2 := by
      rw [← C_0]; simp only [← C_mul, ← C_add]; congr 1
    linear_combination hc0 + X * hc1 + X ^ 2 * hc2 + X ^ 3 * hc3 + X ^ 4 * hc4
  have h2q₂_irr : Irreducible (C 2 * q₂) :=
    (irreducible_isUnit_mul (isUnit_C.mpr zmod7_unit_two)).mpr hq₂_irr
  have h2q₂_deg : (C 2 * q₂).natDegree = 2 := by
    rw [natDegree_C_mul zmod7_unit_two.ne_zero, hq₂_deg]
  have hfd7 : f.factorDegrees 7 = {2, 3} := by
    rw [factorDegrees_eq_map_natDegree_of_map_eq_prod _ hmap7]
    · simp [h2q₂_deg, hq₃_deg]
    · rintro r hr; rcases Multiset.mem_cons.mp hr with rfl | hr
      · exact h2q₂_irr
      · rw [Multiset.mem_singleton.mp hr]; exact hq₃_irr
  have h7_ndiscr : ¬ ((7 : ℕ) : ℤ) ∣ f.discr := by
    rw [← f.separable_map_zmod_iff_not_dvd_discr 7 h7_nlc, PerfectField.separable_iff_squarefree]
    refine squarefree_map_of_nodup_factorDegrees ?_ (by rw [hfd7]; decide)
    rw [hmap7, Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton]
    exact mul_ne_zero h2q₂_irr.ne_zero hq₃_irr.ne_zero
  have hfQ1 : 1 ≤ fQ.natDegree := by
    rw [natDegree_map_eq_of_injective
      (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective) f, hf_deg]; decide
  rw [Gal.surjective_galActionHom_monicize_iff fQ hfQ1 ℂ]
  have hmon_map : f.monicize.map (Int.castRingHom ℚ) = fQ.monicize :=
    map_monicize (Int.castRingHom ℚ) (by rw [hlc]; norm_num)
  rw [← hmon_map]
  refine surjective_galActionHom_of_prime_natDegree (monic_monicize f)
    (hmon_map ▸ (irreducible_monicize_iff hfQ1).mpr hirrQ)
    (by rw [natDegree_monicize, hf_deg]; exact Nat.prime_five) 7
    (not_dvd_discr_monicize f 7 hf1 h7_nlc h7_ndiscr) ?_ ?_ <;>
    rw [factorDegrees_monicize_eq f 7 hf1 h7_nlc, hfd7]
  · decide
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro k (rfl | rfl) hk; exacts [absurd rfl hk, ⟨1, by decide⟩]

end Polynomial.Gal
