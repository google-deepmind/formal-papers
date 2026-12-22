module

public import PaperLib.InformationTheory.Coding.Bonisoli
public import PaperLib.InformationTheory.Coding.CyclicEvaluation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.GaussSum

import PaperLib.NumberTheory.GaussSum.TraceExponentialSum
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality
import TauCeti.NumberTheory.GaussSum.Basic

/-!
# Irreducible Cyclic Codes, Gauss Sums, and McEliece's Weight Bound

This module develops the character-sum theory of irreducible cyclic codes over finite fields:

1. **Modulus of finite-field Gauss sums**: `TauCeti.norm_gaussSum_sq`, `TauCeti.norm_gaussSum_rpow`
   (alongside `TauCeti.norm_gaussSum` from `TauCeti.NumberTheory.GaussSum.Basic`), showing
   `|g(χ, ψ)|^2 = |E|` and `|g(χ, ψ)| = |E|^(1/2)` for any nontrivial multiplicative character `χ`
   and primitive additive character `ψ` on a finite field `E`.
2. **Irreducible factors of cyclotomic polynomials over finite fields**:
   `TauCeti.exists_monic_irreducible_dvd_cyclotomic`,
   `TauCeti.modEq_pow_natDegree_of_irreducible_dvd_cyclotomic`, and
   `TauCeti.natDegree_le_of_modEq_one_of_irreducible_dvd_cyclotomic`.
3. **Delsarte's trace representation and McEliece's zero-count bound**:
   identifying the irreducible cyclic code `cyclicCodeOfGenPoly m ((X ^ m - 1) / h)` (`h ∣ Φ_m`)
   with the trace cyclic evaluation code on `E = AdjoinRoot h` at `ζ = (AdjoinRoot.root h)⁻¹`, and
   proving McEliece's Gauss-sum deviation bound `TauCeti.abs_ncard_zeroCoords_sub_le` (plus
   explicit `k`-parameter and `Fintype.card` / `hammingNorm` forms).
4. **Equidistant irreducible cyclic codes**: the arithmetic order criterion
   `TauCeti.coprime_and_order_of_geom_eq` and `TauCeti.real_geom_div_eq_iff_nat_geom_div_eq`,
   together with `TauCeti.isEquidistantCode_cyclicCodeOfGenPoly_div_of_geom_eq`, establishing
   degree `k`, dimension `k`, cyclicity, equidistance, and exact Hamming weights and zero counts
   under `(r ^ k - 1) / (r - 1) = m / Nat.gcd m (r - 1)`.
5. **Concrete `[Nontrivial]` witnesses**: the binary `[7, 3]_2` simplex cyclic code of constant
   weight `4` and `3` zeros, and a non-equidistant `[5, 4]_2` cyclic code where McEliece's error
   bound is strictly positive.

## Main declarations

* `TauCeti.norm_gaussSum_sq`, `TauCeti.norm_gaussSum_rpow`.
* `TauCeti.exists_monic_irreducible_dvd_cyclotomic`,
  `TauCeti.modEq_pow_natDegree_of_irreducible_dvd_cyclotomic`,
  `TauCeti.natDegree_le_of_modEq_one_of_irreducible_dvd_cyclotomic`.
* `TauCeti.cyclicCodeOfGenPoly_div_eq_cyclicEvalCode_trace_adjoinRoot`,
  `TauCeti.abs_ncard_zeroCoords_sub_le`,
  `TauCeti.abs_ncard_zeroCoords_sub_le_of_natDegree_eq`,
  `TauCeti.abs_card_zeroCoords_sub_le`,
  `TauCeti.abs_card_sub_hammingNorm_sub_le`.
* `TauCeti.coprime_and_order_of_geom_eq`,
  `TauCeti.real_geom_div_eq_iff_nat_geom_div_eq`,
  `TauCeti.isEquidistantCode_cyclicCodeOfGenPoly_div_of_geom_eq`.
* `TauCeti.exists_equidistant_cyclicCode_seven_three_zmod_two`,
  `TauCeti.exists_non_equidistant_mceliece_pos_rhs_zmod_two`.

## References

* Ademir Hujdurović, Klavdija Kutnar, Bojan Kuzma, Dragan Marušič, Štefko Miklavič, et al., *On
  intersection density of transitive groups of degree a product of two odd primes*,
  arXiv:2107.09327 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset Polynomial

namespace TauCeti

/-! ### Modulus of finite-field Gauss sums -/

section GaussSumNorm

/-- For a finite field `E`, a nontrivial multiplicative character `χ : MulChar E ℂ`, and a
primitive additive character `ψ : AddChar E ℂ`, the squared norm of `gaussSum χ ψ` equals
`Fintype.card E`. -/
theorem norm_gaussSum_sq {E : Type*} [Field E] [Fintype E] {χ : MulChar E ℂ} (hχ : χ ≠ 1)
    {ψ : AddChar E ℂ} (hψ : ψ.IsPrimitive) :
    ‖gaussSum χ ψ‖ ^ 2 = (Fintype.card E : ℝ) := by
  rw [TauCeti.norm_gaussSum hχ hψ, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Exponent-`1/2` form of `TauCeti.norm_gaussSum`:
`‖gaussSum χ ψ‖ = (#E : ℝ) ^ ((1 : ℝ) / 2)`. -/
theorem norm_gaussSum_rpow {E : Type*} [Field E] [Fintype E] {χ : MulChar E ℂ} (hχ : χ ≠ 1)
    {ψ : AddChar E ℂ} (hψ : ψ.IsPrimitive) :
    ‖gaussSum χ ψ‖ = (Fintype.card E : ℝ) ^ ((1 : ℝ) / 2) := by
  rw [TauCeti.norm_gaussSum hχ hψ, Real.sqrt_eq_rpow]

end GaussSumNorm

/-! ### Irreducible factors of cyclotomic polynomials over finite fields -/

section CyclotomicFactors

private lemma prime_pow_card_and_coprime {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hcop : Nat.Coprime (Fintype.card F) m) :
    ∃ p s : ℕ, p.Prime ∧ 0 < s ∧ Fintype.card F = p ^ s ∧ p.Coprime m := by
  obtain ⟨p, hchar, ⟨s, hspos⟩, hp, hcard⟩ := FiniteField.card' F
  have hps : p.Coprime m := (Nat.coprime_pow_left_iff hspos p m).mp (hcard ▸ hcop)
  exact ⟨p, s, hp, hspos, hcard, hps⟩

/-- Over a finite field `F` and for `m > 0`, `Polynomial.cyclotomic m F` admits at least one
monic irreducible factor in `F[X]`. -/
theorem exists_monic_irreducible_dvd_cyclotomic {F : Type*} [Field F] {m : ℕ} (hm : 0 < m) :
    ∃ h : F[X], h.Monic ∧ Irreducible h ∧ h ∣ Polynomial.cyclotomic m F := by
  have hdeg : 0 < (Polynomial.cyclotomic m F).natDegree := by
    rw [Polynomial.natDegree_cyclotomic]
    exact Nat.totient_pos.mpr hm
  obtain ⟨g, hgirr, hgdvd⟩ := Polynomial.exists_irreducible_of_natDegree_pos hdeg
  have hlc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hgirr.ne_zero
  refine ⟨g * C g.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hgirr.ne_zero,
    irreducible_mul_leadingCoeff_inv.mpr hgirr, ?_⟩
  obtain ⟨q, hq⟩ := hgdvd
  refine ⟨q * C g.leadingCoeff, ?_⟩
  calc
    Polynomial.cyclotomic m F = g * q := hq
    _ = g * (C g.leadingCoeff⁻¹ * C g.leadingCoeff) * q := by
        simp [← C_mul, hlc]
    _ = g * C g.leadingCoeff⁻¹ * (q * C g.leadingCoeff) := by ring

private lemma natDegree_eq_orderOf_of_irreducible_dvd_cyclotomic {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime (Fintype.card F) m) {h : F[X]}
    (hh_irred : Irreducible h) (hh_dvd : h ∣ Polynomial.cyclotomic m F) :
    h.natDegree = orderOf (ZMod.unitOfCoprime (Fintype.card F) hcop) := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨p, s, hp, _, hcard, hpm⟩ := prime_pow_card_and_coprime hcop
  have : Fact p.Prime := ⟨hp⟩
  have h1 := Polynomial.natDegree_of_dvd_cyclotomic_of_irreducible hcard hpm hh_dvd hh_irred
  have hunit : ZMod.unitOfCoprime (Fintype.card F) hcop =
      ZMod.unitOfCoprime (p ^ s) (hpm.pow_left s) := by
    apply Units.ext
    simp [ZMod.coe_unitOfCoprime, hcard]
  rw [h1, hunit]

/-- For a finite field `F`, `m > 0` with `Nat.Coprime (Fintype.card F) m`, and any irreducible
factor `h ∣ Polynomial.cyclotomic m F`, we have `Fintype.card F ^ h.natDegree ≡ 1 [MOD m]`. -/
theorem modEq_pow_natDegree_of_irreducible_dvd_cyclotomic {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime (Fintype.card F) m) {h : F[X]}
    (hh_irred : Irreducible h) (hh_dvd : h ∣ Polynomial.cyclotomic m F) :
    Fintype.card F ^ h.natDegree ≡ 1 [MOD m] := by
  have hdeg := natDegree_eq_orderOf_of_irreducible_dvd_cyclotomic hm hcop hh_irred hh_dvd
  have hpow : (ZMod.unitOfCoprime (Fintype.card F) hcop) ^ h.natDegree = 1 := by
    rw [hdeg, pow_orderOf_eq_one]
  have hval := congrArg (fun u : (ZMod m)ˣ ↦ (u : ZMod m)) hpow
  simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one, ← Nat.cast_pow]
    at hval
  rw [← ZMod.natCast_eq_natCast_iff]
  simpa using hval

/-- Minimality of `h.natDegree`: under `0 < m` and `Nat.Coprime (Fintype.card F) m`, any `i > 0`
satisfying `Fintype.card F ^ i ≡ 1 [MOD m]` satisfies `h.natDegree ≤ i` for every irreducible
factor `h ∣ Polynomial.cyclotomic m F`. -/
theorem natDegree_le_of_modEq_one_of_irreducible_dvd_cyclotomic {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime (Fintype.card F) m) {h : F[X]}
    (hh_irred : Irreducible h) (hh_dvd : h ∣ Polynomial.cyclotomic m F)
    {i : ℕ} (hi : 0 < i) (hmod : Fintype.card F ^ i ≡ 1 [MOD m]) :
    h.natDegree ≤ i := by
  have hdeg := natDegree_eq_orderOf_of_irreducible_dvd_cyclotomic hm hcop hh_irred hh_dvd
  have hpow : (ZMod.unitOfCoprime (Fintype.card F) hcop) ^ i = 1 := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one, ← Nat.cast_pow]
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  rw [hdeg]
  exact Nat.le_of_dvd hi (orderOf_dvd_of_pow_eq_one hpow)

end CyclotomicFactors

/-! ### Delsarte trace representation and McEliece's zero-count bound -/

section DelsarteAndMcEliece

private lemma neZero_cast_of_coprime {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hcop : Nat.Coprime (Fintype.card F) m) : NeZero (m : F) := by
  obtain ⟨p, _, hp, _, hcard, hpm⟩ := prime_pow_card_and_coprime hcop
  have : Fact p.Prime := ⟨hp⟩
  have hchar : CharP F p := charP_of_card_eq_prime_pow hcard
  have hndvd : ¬ p ∣ m := fun hdvd ↦ hp.not_dvd_one (hpm.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)
  exact ⟨fun h0 ↦ hndvd ((CharP.cast_eq_zero_iff F p m).mp h0)⟩

private lemma isPrimitiveRoot_adjoinRoot_inv {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hm : 0 < m) (hcop : Nat.Coprime (Fintype.card F) m) {h : F[X]} [Fact (Irreducible h)]
    (hh_dvd : h ∣ Polynomial.cyclotomic m F) :
    IsPrimitiveRoot ((AdjoinRoot.root h)⁻¹ : AdjoinRoot h) m := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero (m : F) := neZero_cast_of_coprime hcop
  have : NeZero (m : AdjoinRoot h) := by
    refine ⟨fun h0 ↦ ?_⟩
    have hm0 : ((m : F) : AdjoinRoot h) = 0 := by simpa only [map_natCast] using h0
    exact NeZero.ne (m : F) ((algebraMap F (AdjoinRoot h)).injective (hm0.trans (map_zero _).symm))
  have hroot_cyc : (Polynomial.cyclotomic m (AdjoinRoot h)).IsRoot (AdjoinRoot.root h) := by
    rw [Polynomial.IsRoot.def, ← Polynomial.map_cyclotomic _ (algebraMap F (AdjoinRoot h)),
      Polynomial.eval_map, ← Polynomial.aeval_def]
    exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hh_dvd (by simp)
  have hprim : IsPrimitiveRoot (AdjoinRoot.root h) m :=
    (Polynomial.isRoot_cyclotomic_iff).mp hroot_cyc
  exact hprim.inv

/-- **Delsarte's trace representation** for an irreducible cyclic code
`cyclicCodeOfGenPoly m ((X ^ m - 1) / h)`: for `0 < m`, `Nat.Coprime (Fintype.card F) m`, and a
monic irreducible factor `h ∣ Φ_m`, the code equals `cyclicEvalCode m ζ (Algebra.trace F E)` at
`E = AdjoinRoot h` and `ζ = (AdjoinRoot.root h)⁻¹`, and `cyclicEvalMap m ζ (Algebra.trace F E)` is
injective. -/
theorem cyclicCodeOfGenPoly_div_eq_cyclicEvalCode_trace_adjoinRoot {F : Type*} [Field F]
    [Fintype F] {m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime (Fintype.card F) m) {h : F[X]}
    [Fact (Irreducible h)] (hh_monic : h.Monic) (hh_dvd : h ∣ Polynomial.cyclotomic m F) :
    let E := AdjoinRoot h
    let ζ : E := (AdjoinRoot.root h)⁻¹
    IsPrimitiveRoot ζ m ∧
      Function.Injective (cyclicEvalMap m ζ (Algebra.trace F E)) ∧
      cyclicCodeOfGenPoly m ((X ^ m - 1) / h) = cyclicEvalCode m ζ (Algebra.trace F E) := by
  have hh_irred : Irreducible h := Fact.out
  have : NeZero m := ⟨hm.ne'⟩
  have : FiniteDimensional F (AdjoinRoot h) := hh_monic.finite_adjoinRoot
  have : Finite (AdjoinRoot h) := Module.finite_of_finite F
  have : Algebra.IsSeparable F (AdjoinRoot h) := inferInstance
  set E := AdjoinRoot h
  set α : E := AdjoinRoot.root h
  set ζ : E := α⁻¹
  have hζ : IsPrimitiveRoot ζ m := isPrimitiveRoot_adjoinRoot_inv hm hcop hh_dvd
  have hζpow : ζ ^ m = 1 := hζ.pow_eq_one
  have hα_ne : α ≠ 0 := by
    intro h0
    have hpow := hζ.pow_eq_one
    rw [show ζ = 0 by simp [ζ, h0], zero_pow hm.ne'] at hpow
    exact zero_ne_one hpow
  have hζ_ne : ζ ≠ 0 := inv_ne_zero hα_ne
  have hadj : IntermediateField.adjoin F ({ζ} : Set E) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hα_mem : α ∈ IntermediateField.adjoin F ({ζ} : Set E) := by
      have hinv : ζ⁻¹ = α := inv_inv α
      rw [← hinv]
      exact inv_mem (IntermediateField.subset_adjoin F ({ζ} : Set E) rfl)
    have hAdjoin_alg : Algebra.adjoin F ({α} : Set E) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
      rw [← AdjoinRoot.aeval_eq (f := h) p]
      exact Polynomial.aeval_mem_adjoin_singleton F α
    have hy_alg : y ∈ Algebra.adjoin F ({α} : Set E) := hAdjoin_alg ▸ Algebra.mem_top
    have hle : Algebra.adjoin F ({α} : Set E) ≤
        (IntermediateField.adjoin F ({ζ} : Set E)).toSubalgebra :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr hα_mem)
    exact hle hy_alg
  have hinj : Function.Injective (cyclicEvalMap m ζ (Algebra.trace F E)) :=
    cyclicEvalMap_trace_injective hζpow hadj
  have hh_Xm : h ∣ (X ^ m - 1 : F[X]) :=
    hh_dvd.trans (Polynomial.cyclotomic.dvd_X_pow_sub_one m F)
  have hh0 : h ≠ 0 := hh_monic.ne_zero
  have hh_rev_root : Polynomial.aeval ζ h.reverse = 0 := by
    rw [aeval_reverse_eq_pow_mul h hζ_ne, inv_inv, show α = AdjoinRoot.root h from rfl,
      AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, mul_zero]
  have hh_rev_deg : h.reverse.natDegree = h.natDegree :=
    natDegree_reverse_of_dvd_X_pow_sub_one hh_Xm
  have hmin_dvd_rev : minpoly F ζ ∣ h.reverse := minpoly.dvd F ζ hh_rev_root
  have hmin_irred : Irreducible (minpoly F ζ) :=
    minpoly.irreducible (Algebra.IsIntegral.isIntegral ζ)
  have hh_rev_irred : Irreducible h.reverse := by
    have hdeg_pos : 0 < h.reverse.natDegree := by
      rw [hh_rev_deg]
      exact hh_irred.natDegree_pos
    have hfin_E : Module.finrank F E = h.natDegree := finrank_quotient_span_eq_natDegree
    have hmin_deg_eq : (minpoly F ζ).natDegree = h.natDegree := by
      rw [← hfin_E, ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral ζ), hadj,
        IntermediateField.finrank_top']
    have hassoc := Polynomial.associated_of_dvd_of_natDegree_le hmin_dvd_rev
      (ne_zero_of_natDegree_gt hdeg_pos) (by rw [hh_rev_deg, hmin_deg_eq])
    exact hassoc.irreducible hmin_irred
  have hc0 : h.coeff 0 ≠ 0 := by
    have : h.eval 0 ≠ 0 := by
      obtain ⟨q, hq⟩ := hh_Xm
      intro h0
      have hev := congrArg (Polynomial.eval 0) hq
      simp only [eval_sub, eval_pow, eval_X, eval_one, eval_mul, h0, zero_mul,
        zero_pow hm.ne', zero_sub] at hev
      exact one_ne_zero (neg_eq_zero.mp hev)
    simpa [coeff_zero_eq_eval_zero] using this
  let hstar : F[X] := C (h.coeff 0)⁻¹ * h.reverse
  have hhstar_monic : hstar.Monic := by
    change (C (h.coeff 0)⁻¹ * h.reverse).Monic
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff,
      Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hc0), inv_mul_cancel₀ hc0]
  have hhstar_irred : Irreducible hstar := by
    have hu : IsUnit (C (h.coeff 0)⁻¹ : F[X]) := isUnit_C.mpr (inv_ne_zero hc0).isUnit
    exact (associated_unit_mul_left h.reverse (C (h.coeff 0)⁻¹) hu).symm.irreducible
      hh_rev_irred
  have hhstar_root : Polynomial.aeval ζ hstar = 0 := by
    simp only [hstar, map_mul, hh_rev_root, mul_zero]
  have hcode_eq : cyclicEvalCode m ζ (Algebra.trace F E) =
      cyclicCodeOfGenPoly m ((X ^ m - 1) / hstar.reverse) :=
    cyclicEvalCode_trace_eq_cyclicCodeOfGenPoly_div_reverse_of_irreducible hζpow
      hhstar_monic hhstar_irred hhstar_root
  have hhstar_rev : hstar.reverse = C (h.coeff 0)⁻¹ * h := by
    have hrev_rev : h.reverse.reverse = h := by
      ext k
      rw [coeff_reverse, coeff_reverse, hh_rev_deg, revAt_invol]
    have hmul_rev : (C (h.coeff 0)⁻¹ * h.reverse).reverse =
        (C (h.coeff 0)⁻¹).reverse * h.reverse.reverse :=
      Polynomial.reverse_mul_of_domain _ _
    rw [hrev_rev, Polynomial.reverse_C] at hmul_rev
    exact hmul_rev
  have hdiv_eq : ((X ^ m - 1) / hstar.reverse) = C (h.coeff 0) * ((X ^ m - 1) / h) := by
    rw [hhstar_rev]
    have h1 : (C (h.coeff 0)⁻¹ : F[X]) * C (h.coeff 0) = 1 := by
      rw [← C_mul, inv_mul_cancel₀ hc0, C_1]
    have hquot : (C (h.coeff 0)⁻¹ * h) * (C (h.coeff 0) * ((X ^ m - 1) / h)) = X ^ m - 1 := by
      calc
        (C (h.coeff 0)⁻¹ * h) * (C (h.coeff 0) * ((X ^ m - 1) / h))
            = (C (h.coeff 0)⁻¹ * C (h.coeff 0)) * (h * ((X ^ m - 1) / h)) := by ring
        _ = 1 * (X ^ m - 1) := by rw [h1, EuclideanDomain.mul_div_cancel' hh0 hh_Xm]
        _ = X ^ m - 1 := one_mul _
    have hdiv_mul : (C (h.coeff 0)⁻¹ * h) * ((X ^ m - 1) / (C (h.coeff 0)⁻¹ * h)) = X ^ m - 1 := by
      apply EuclideanDomain.mul_div_cancel' (mul_ne_zero (C_ne_zero.mpr (inv_ne_zero hc0)) hh0)
      have hu : IsUnit (C (h.coeff 0)⁻¹ : F[X]) := isUnit_C.mpr (inv_ne_zero hc0).isUnit
      exact ((associated_unit_mul_left h (C (h.coeff 0)⁻¹) hu).dvd_iff_dvd_left).mpr hh_Xm
    have hch_ne : (C (h.coeff 0)⁻¹ * h : F[X]) ≠ 0 :=
      mul_ne_zero (C_ne_zero.mpr (inv_ne_zero hc0)) hh0
    exact mul_left_cancel₀ hch_ne (hdiv_mul.trans hquot.symm)
  have hfinal : cyclicCodeOfGenPoly m ((X ^ m - 1) / h) =
      cyclicEvalCode m ζ (Algebra.trace F E) := by
    rw [hcode_eq, hdiv_eq, ← cyclicCodeOfGenPoly_C_mul_unit m (Units.mk0 (h.coeff 0) hc0)
      ((X ^ m - 1) / h)]
    rfl
  exact ⟨hζ, hinj, hfinal⟩

private lemma card_pow_eq_one_of_isCyclic {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    [IsCyclic G] (m : ℕ) :
    (Finset.univ.filter fun x : G ↦ x ^ m = 1).card = Nat.gcd m (Fintype.card G) := by
  let φ : G →* G := powMonoidHom m
  have hker_eq : (Finset.univ.filter fun x : G ↦ x ^ m = 1).card = Fintype.card φ.ker := by
    rw [Fintype.card_subtype]
    rfl
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hord_g : orderOf g = Fintype.card G := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
  have hrange_eq : φ.range = Subgroup.zpowers (g ^ m) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
      rw [← hj]
      change (g ^ j) ^ m ∈ Subgroup.zpowers (g ^ m)
      rw [← zpow_natCast (g ^ j) m, ← zpow_mul, mul_comm j (m : ℤ), zpow_mul, zpow_natCast]
      exact Subgroup.zpow_mem_zpowers (g ^ m) j
    · rw [Subgroup.zpowers_le]
      exact ⟨g, rfl⟩
  have hrange_card : Nat.card φ.range = Fintype.card G / Nat.gcd m (Fintype.card G) := by
    rw [hrange_eq, Nat.card_zpowers, orderOf_pow, hord_g, Nat.gcd_comm]
  have hprod : Fintype.card φ.ker * Nat.card φ.range = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card (α := φ.ker), ← Nat.card_eq_fintype_card (α := G)]
    have hcp := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    have hq := Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
    rw [hq, mul_comm] at hcp
    exact hcp.symm
  have hdvd_g : Nat.gcd m (Fintype.card G) ∣ Fintype.card G := Nat.gcd_dvd_right m (Fintype.card G)
  rw [hrange_card] at hprod
  have hprod2 : Nat.gcd m (Fintype.card G) * (Fintype.card G / Nat.gcd m (Fintype.card G)) =
      Fintype.card G := Nat.mul_div_cancel' hdvd_g
  rw [hker_eq]
  exact Nat.mul_right_cancel (by rw [← hrange_card]; exact Nat.card_pos) (hprod.trans hprod2.symm)

private lemma exists_pow_eq_inv_of_dvd_card_units {E : Type*} [Field E] [Fintype E]
    {m N : ℕ} (hm : 0 < m) (hmN : m * N = Fintype.card E - 1) {u : E} (hu : u ^ m = 1) :
    ∃ x : Eˣ, (x : E) ^ N = u := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hord : orderOf g = m * N := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
      hmN]
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, zero_pow hm.ne'] at hu; exact zero_ne_one hu
  let u' : Eˣ := Units.mk0 u hu0
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hg u')
  have hord_dvd : (orderOf g : ℤ) ∣ (m : ℤ) * j := by
    rw [orderOf_dvd_iff_zpow_eq_one, mul_comm (m : ℤ) j, zpow_mul, hj]
    ext
    simp only [zpow_natCast, Units.val_one]
    exact hu
  rw [hord] at hord_dvd
  have hj_div : (N : ℤ) ∣ j := by
    have hm_ne : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm.ne'
    obtain ⟨t, ht⟩ := hord_dvd
    refine ⟨t, mul_left_cancel₀ hm_ne ?_⟩
    calc
      (m : ℤ) * j = ((m * N : ℕ) : ℤ) * t := ht
      _ = (m : ℤ) * ((N : ℤ) * t) := by push_cast; ring
  obtain ⟨t, rfl⟩ := hj_div
  refine ⟨g ^ t, ?_⟩
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm t (N : ℤ), hj]
  rfl

private lemma card_ker_powMonoidHom_of_primitive {E : Type*} [Field E] [Fintype E]
    {m N : ℕ} (hm : 0 < m) (hmN : m * N = Fintype.card E - 1) {ζ : E}
    (hζ : IsPrimitiveRoot ζ m) :
    Nat.card (powMonoidHom (α := Eˣ) N).ker = N := by
  classical
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by
    have hp := hζ.pow_eq_one
    rw [h0, zero_pow hm.ne'] at hp
    exact zero_ne_one hp
  let φ : Eˣ →* Eˣ := powMonoidHom N
  have hk_mul : Nat.card φ.ker * Nat.card φ.range = Fintype.card Eˣ := by
    have hcp := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    have hq := Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
    rw [Nat.card_eq_fintype_card] at hcp
    rw [hq, mul_comm] at hcp
    exact hcp.symm
  have hsub_eq : φ.range = Subgroup.zpowers (Units.mk0 ζ hζ_ne) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      have hxm : ((x : E) ^ N) ^ m = 1 := by
        rw [← pow_mul, mul_comm N m, hmN, ← Units.val_pow_eq_pow_val,
          ← Fintype.card_units (α := E), pow_card_eq_one, Units.val_one]
      have : NeZero m := ⟨hm.ne'⟩
      obtain ⟨j, _, hj_eq⟩ := hζ.eq_pow_of_pow_eq_one hxm
      have hpx : φ x = (Units.mk0 ζ hζ_ne) ^ j := by
        ext; simpa [φ, Units.val_pow_eq_pow_val] using hj_eq.symm
      rw [hpx]
      exact Subgroup.npow_mem_zpowers _ _
    · rw [Subgroup.zpowers_le]
      obtain ⟨x, hx⟩ := exists_pow_eq_inv_of_dvd_card_units hm hmN hζ.pow_eq_one
      refine ⟨x, Units.ext ?_⟩
      simpa [φ, Units.val_pow_eq_pow_val] using hx
  have hrange_card : Nat.card φ.range = m := by
    rw [hsub_eq, Nat.card_zpowers, ← orderOf_units]
    exact hζ.eq_orderOf.symm
  rw [hrange_card, Fintype.card_units, ← hmN] at hk_mul
  exact Nat.mul_right_cancel hm (hk_mul.trans (mul_comm m N))

private lemma card_fiber_hom_eq_card_ker {G H : Type*} [Group G] [Group H] [Fintype G]
    [DecidableEq H] (φ : G →* H) (x₀ : G) :
    (Finset.univ.filter fun x : G ↦ φ x = φ x₀).card = Nat.card φ.ker := by
  classical
  rw [← Fintype.card_coe (s := Finset.univ.filter fun x : G ↦ φ x = φ x₀),
    Nat.card_eq_fintype_card]
  refine Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x * x₀⁻¹, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [MonoidHom.mem_ker, map_mul, map_inv, hx, mul_inv_cancel]⟩
      invFun := fun ⟨k, hk⟩ ↦ ⟨k * x₀, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [map_mul, MonoidHom.mem_ker.mp hk, one_mul]⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (inv_mul_cancel_right x x₀)
      right_inv := fun ⟨k, _⟩ ↦ Subtype.ext (mul_inv_cancel_right k x₀) }

private lemma mceliece_zeroCoords_mul_eq_filter {F E : Type*} [Field F] [DecidableEq F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F E] {m N : ℕ} (hm : 0 < m)
    (hmN : m * N = Fintype.card E - 1) {ζ : E} (hζ : IsPrimitiveRoot ζ m) (γ : E) :
    (N * (zeroCoords (cyclicEvalMap m ζ (Algebra.trace F E) γ)).ncard : ℕ) =
      (Finset.univ.filter fun x : Eˣ ↦ Algebra.trace F E (γ * (x : E) ^ N) = 0).card := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by
    have hp := hζ.pow_eq_one
    rw [h0, zero_pow hm.ne'] at hp
    exact zero_ne_one hp
  have hex : ∀ x : Eˣ, ∃ j : Fin m, (x : E) ^ N = ζ ^ (j : ℕ) := fun x ↦ by
    have hxm : ((x : E) ^ N) ^ m = 1 := by
      rw [← pow_mul, mul_comm N m, hmN, ← Units.val_pow_eq_pow_val,
        ← Fintype.card_units (α := E), pow_card_eq_one, Units.val_one]
    obtain ⟨j, hj, hj_eq⟩ := hζ.eq_pow_of_pow_eq_one hxm
    exact ⟨⟨j, hj⟩, hj_eq.symm⟩
  let powZeta : Eˣ → Fin m := fun x ↦ Classical.choose (hex x)
  have hpowZeta_spec (x : Eˣ) : (x : E) ^ N = ζ ^ ((powZeta x : Fin m) : ℕ) :=
    Classical.choose_spec (hex x)
  have hpowZeta_fiber (j : Fin m) :
      (Finset.univ.filter fun x : Eˣ ↦ powZeta x = j).card = N := by
    let φ : Eˣ →* Eˣ := powMonoidHom N
    have hfilter_eq : (Finset.univ.filter fun x : Eˣ ↦ powZeta x = j) =
        Finset.univ.filter fun x : Eˣ ↦ φ x = Units.mk0 (ζ ^ (j : ℕ)) (pow_ne_zero _ hζ_ne) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Units.ext_iff, φ,
        powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0]
      constructor
      · intro hpx; rw [hpowZeta_spec x, hpx]
      · intro hxp
        rw [hpowZeta_spec x] at hxp
        exact Fin.ext (hζ.pow_inj (powZeta x).isLt j.isLt hxp)
    rw [hfilter_eq]
    obtain ⟨x₀, hx₀⟩ := exists_pow_eq_inv_of_dvd_card_units hm hmN (show (ζ ^ (j : ℕ)) ^ m = 1 by
      rw [← pow_mul, mul_comm (j : ℕ) m, pow_mul, hζ.pow_eq_one, one_pow])
    have hx₀' : φ x₀ = Units.mk0 (ζ ^ (j : ℕ)) (pow_ne_zero _ hζ_ne) :=
      Units.ext (by simpa [φ, Units.val_pow_eq_pow_val] using hx₀)
    rw [← hx₀', card_fiber_hom_eq_card_ker φ x₀]
    exact card_ker_powMonoidHom_of_primitive hm hmN hζ
  have hfilter_eq : (Finset.univ.filter fun x : Eˣ ↦ Algebra.trace F E (γ * (x : E) ^ N) = 0) =
      (zeroCoords (cyclicEvalMap m ζ (Algebra.trace F E) γ)).toFinset.biUnion
        (fun j ↦ Finset.univ.filter fun x : Eˣ ↦ powZeta x = j) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Set.mem_toFinset, mem_zeroCoords]
    constructor
    · intro hx
      refine ⟨powZeta x, ?_, rfl⟩
      rw [cyclicEvalMap_apply, ← hpowZeta_spec x]
      exact hx
    · rintro ⟨j, hj, hpx⟩
      rw [hpowZeta_spec x, hpx]
      exact hj
  rw [hfilter_eq, Finset.card_biUnion]
  · simp only [hpowZeta_fiber, Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card',
      Set.toFinset_card, mul_comm]
  · intro j₁ _ j₂ _ hne s hs₁ hs₂ x hx
    have hx₁ := (Finset.mem_filter.mp (hs₁ hx)).2
    have hx₂ := (Finset.mem_filter.mp (hs₂ hx)).2
    exact absurd (hx₁.symm.trans hx₂) hne

private lemma mceliece_card_quotient_rel {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {m N : ℕ} (hm : 0 < m)
    (hmN : m * N = Fintype.card E - 1) {ζ : E} (hζ : IsPrimitiveRoot ζ m) :
    let ιF : Fˣ →* Eˣ := Units.map (algebraMap F E).toMonoidHom
    let Φ : Fˣ × Eˣ →* Eˣ :=
      (ιF.comp (MonoidHom.fst Fˣ Eˣ)) * ((powMonoidHom N).comp (MonoidHom.snd Fˣ Eˣ))
    (Fintype.card F - 1) * Nat.card (Eˣ ⧸ Φ.range) =
      Nat.gcd m (Fintype.card F - 1) * N ∧
    Nat.card Φ.ker = (Fintype.card F - 1) * Nat.card (Eˣ ⧸ Φ.range) := by
  classical
  let ιF : Fˣ →* Eˣ := Units.map (algebraMap F E).toMonoidHom
  have hιF_inj : Function.Injective ιF := fun a₁ a₂ h ↦
    Units.ext ((algebraMap F E).injective (congrArg Units.val h))
  let Φ : Fˣ × Eˣ →* Eˣ :=
    (ιF.comp (MonoidHom.fst Fˣ Eˣ)) * ((powMonoidHom N).comp (MonoidHom.snd Fˣ Eˣ))
  let M : Subgroup Eˣ := Φ.range
  let Q := Eˣ ⧸ M
  have h1 : Nat.card Φ.ker * Nat.card M = (Fintype.card F - 1) * Fintype.card Eˣ := by
    have hcp := Subgroup.card_eq_card_quotient_mul_card_subgroup Φ.ker
    have hq := Nat.card_congr (QuotientGroup.quotientKerEquivRange Φ).toEquiv
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_units] at hcp
    rw [hq] at hcp
    rw [mul_comm]
    exact hcp.symm
  have h2 : Nat.card M * Nat.card Q = Fintype.card Eˣ := by
    have hcp := Subgroup.card_eq_card_quotient_mul_card_subgroup M
    rw [Nat.card_eq_fintype_card] at hcp
    exact (mul_comm _ _).trans hcp.symm
  have hM_pos : 0 < Nat.card M := Nat.card_pos
  have hker_eq_prod : Nat.card Φ.ker = (Fintype.card F - 1) * Nat.card Q :=
    Nat.mul_right_cancel hM_pos (by rw [h1, ← h2]; ring)
  have hker_card : Nat.card Φ.ker = Nat.gcd m (Fintype.card F - 1) * N := by
    have hfib : ∀ a : Fˣ,
        (a ^ m = 1 → (Finset.univ.filter fun x : Eˣ ↦ x ^ N = (ιF a)⁻¹).card = N) ∧
        (a ^ m ≠ 1 → (Finset.univ.filter fun x : Eˣ ↦ x ^ N = (ιF a)⁻¹).card = 0) := by
      intro a
      have ha_m : (((ιF a)⁻¹ : Eˣ) : E) ^ m = 1 ↔ a ^ m = 1 := by
        rw [← Units.val_pow_eq_pow_val, inv_pow, Units.val_inv_eq_inv_val, inv_eq_one,
          ← map_pow]
        constructor
        · intro h1
          exact hιF_inj (Units.ext (by simpa using h1))
        · intro h1
          rw [h1, map_one, Units.val_one]
      constructor
      · intro ha1
        obtain ⟨x₀, hx₀⟩ := exists_pow_eq_inv_of_dvd_card_units hm hmN (ha_m.mpr ha1)
        have hx₀' : (powMonoidHom N) x₀ = (ιF a)⁻¹ :=
          Units.ext (by simpa [Units.val_pow_eq_pow_val] using hx₀)
        have hfeq : (Finset.univ.filter fun x : Eˣ ↦ x ^ N = (ιF a)⁻¹) =
            Finset.univ.filter fun x : Eˣ ↦ powMonoidHom N x = powMonoidHom N x₀ := by
          ext x; simp [hx₀']
        rw [hfeq, card_fiber_hom_eq_card_ker (powMonoidHom N) x₀]
        exact card_ker_powMonoidHom_of_primitive hm hmN hζ
      · intro hne
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _ hxp
        apply hne
        rw [← ha_m]
        have : (((ιF a)⁻¹ : Eˣ) : E) ^ m = ((x ^ N : Eˣ) : E) ^ m := by rw [hxp]
        rw [this, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm N m, hmN,
          ← Units.val_pow_eq_pow_val, ← Fintype.card_units (α := E), pow_card_eq_one, Units.val_one]
    have hker_eq : Nat.card Φ.ker =
        ∑ a : Fˣ, (Finset.univ.filter fun x : Eˣ ↦ x ^ N = (ιF a)⁻¹).card := by
      rw [Nat.card_eq_fintype_card]
      have hcoe : (Finset.univ.filter fun p : Fˣ × Eˣ ↦ p ∈ Φ.ker).card = Fintype.card Φ.ker := by
        rw [Fintype.card_subtype]
      rw [← hcoe, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have heq : (a, x) ∈ Φ.ker ↔ x ^ N = (ιF a)⁻¹ := by
        rw [MonoidHom.mem_ker, show Φ (a, x) = ιF a * x ^ N from rfl]
        constructor
        · intro h
          calc
            x ^ N = 1 * x ^ N := (one_mul _).symm
            _ = ((ιF a)⁻¹ * ιF a) * x ^ N := by rw [inv_mul_cancel]
            _ = (ιF a)⁻¹ * (ιF a * x ^ N) := by group
            _ = (ιF a)⁻¹ := by rw [h, mul_one]
        · intro h
          rw [h, mul_inv_cancel]
      simp [heq]
    have ha_m_count : (Finset.univ.filter fun a : Fˣ ↦ a ^ m = 1).card =
        Nat.gcd m (Fintype.card F - 1) := by
      rw [← Fintype.card_units (α := F)]
      exact card_pow_eq_one_of_isCyclic m
    rw [hker_eq]
    have hterm_eq : ∀ a : Fˣ,
        (Finset.univ.filter fun x : Eˣ ↦ x ^ N = (ιF a)⁻¹).card =
          if a ^ m = 1 then N else 0 := fun a ↦ by
      by_cases ha : a ^ m = 1
      · rw [ite_eq_left ha]; exact (hfib a).1 ha
      · rw [ite_eq_right ha]; exact (hfib a).2 ha
    simp_rw [hterm_eq]
    rw [Finset.sum_ite, Finset.sum_const, smul_eq_mul, Finset.sum_const_zero, add_zero, ha_m_count]
  exact ⟨hker_eq_prod.symm.trans hker_card, hker_eq_prod⟩

private lemma mceliece_double_sum_eq {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [DecidableEq F] [DecidableEq E] [Algebra F E] {N : ℕ}
    (Φ : Fˣ × Eˣ →* Eˣ)
    (hΦ_apply : ∀ (a : Fˣ) (x : Eˣ), ((Φ (a, x) : Eˣ) : E) = algebraMap F E (a : F) * (x : E) ^ N)
    (ψE : AddChar E ℂ) (γ : E)
    (hker_prod : Nat.card Φ.ker = (Fintype.card F - 1) * Nat.card (Eˣ ⧸ Φ.range)) :
    let Q := Eˣ ⧸ Φ.range
    let mkQ : Eˣ →* Q := QuotientGroup.mk' Φ.range
    ∑ a : Fˣ, ∑ x : Eˣ, ψE (algebraMap F E (a : F) * γ * (x : E) ^ N) =
      ((Fintype.card F - 1 : ℕ) : ℂ) *
        ∑ φ : Q →* ℂˣ, ∑ v : Eˣ, ((φ (mkQ v) : ℂˣ) : ℂ) * ψE (γ * (v : E)) := by
  classical
  let M : Subgroup Eˣ := Φ.range
  let Q := Eˣ ⧸ M
  let mkQ : Eˣ →* Q := QuotientGroup.mk' M
  have hQ_has : HasEnoughRootsOfUnity ℂ (Monoid.exponent Q) := by
    have : NeZero (Monoid.exponent Q) := ⟨(Monoid.exponent_pos_of_exists (Nat.card Q)
      Nat.card_pos fun _ ↦ pow_card_eq_one').ne'⟩
    exact HasEnoughRootsOfUnity.of_card_le (Complex.card_rootsOfUnity (Monoid.exponent Q)).ge
  change ∑ a : Fˣ, ∑ x : Eˣ, ψE (algebraMap F E (a : F) * γ * (x : E) ^ N) =
      ((Fintype.card F - 1 : ℕ) : ℂ) *
        ∑ φ : Q →* ℂˣ, ∑ v : Eˣ, ((φ (mkQ v) : ℂˣ) : ℂ) * ψE (γ * (v : E))
  rw [← Fintype.sum_prod_type']
  have hterm : ∀ p : Fˣ × Eˣ,
      ψE (algebraMap F E (p.1 : F) * γ * (p.2 : E) ^ N) = ψE (γ * (Φ p : E)) := fun p ↦ by
    congr 1; rw [hΦ_apply p.1 p.2]; ring
  simp_rw [hterm]
  have hfib_sum : ∀ v : Eˣ,
      ∑ p ∈ Finset.univ.filter (fun p : Fˣ × Eˣ ↦ Φ p = v), ψE (γ * (Φ p : E)) =
        ((Fintype.card F - 1 : ℕ) : ℂ) *
          ∑ φ : Q →* ℂˣ, ((φ (mkQ v) : ℂˣ) : ℂ) * ψE (γ * (v : E)) := by
    intro v
    have horth := CommGroup.sum_monoidHom_apply_eq_ite (G := Q) (M := ℂ) (mkQ v)
    have hsum_q : (∑ φ : Q →* ℂˣ, ((φ (mkQ v) : ℂˣ) : ℂ) * ψE (γ * (v : E))) =
        (if mkQ v = 1 then (Nat.card Q : ℂ) else 0) * ψE (γ * (v : E)) := by
      rw [← Finset.sum_mul, horth]
    rw [hsum_q]
    by_cases hv : v ∈ M
    · have hmk : mkQ v = 1 := (QuotientGroup.eq_one_iff v).mpr hv
      rw [ite_eq_left hmk]
      obtain ⟨p₀, hp₀⟩ := hv
      have hp_card : (Finset.univ.filter (fun p : Fˣ × Eˣ ↦ Φ p = v)).card = Nat.card Φ.ker := by
        rw [← hp₀]
        exact card_fiber_hom_eq_card_ker Φ p₀
      have hconst : ∑ p ∈ Finset.univ.filter (fun p : Fˣ × Eˣ ↦ Φ p = v), ψE (γ * (Φ p : E)) =
          ∑ _p ∈ Finset.univ.filter (fun p : Fˣ × Eˣ ↦ Φ p = v), ψE (γ * (v : E)) :=
        Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
      rw [hconst, Finset.sum_const, hp_card, hker_prod, nsmul_eq_mul, Nat.cast_mul]
      ring
    · have hmk : mkQ v ≠ 1 := mt (QuotientGroup.eq_one_iff v).mp hv
      rw [ite_eq_right hmk, zero_mul, mul_zero]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      exact absurd ⟨p, (Finset.mem_filter.mp hp).2⟩ hv
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fˣ × Eˣ)))
    (t := (Finset.univ : Finset Eˣ)) (g := Φ) (fun _ _ ↦ Finset.mem_univ _)
    (fun p ↦ ψE (γ * (Φ p : E)))]
  simp_rw [hfib_sum, ← Finset.mul_sum]
  congr 1
  exact Finset.sum_comm

private lemma norm_sum_units_char_mul_traceAddChar {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] {p : ℕ} [Fact p.Prime] [CharP E p] {Q : Type*} [CommGroup Q] (mkQ : Eˣ →* Q)
    {φ : Q →* ℂˣ} (hφ1 : φ ≠ 1) (hsurj : Function.Surjective mkQ) {γ : E} (hγ0 : γ ≠ 0) :
    ‖∑ v : Eˣ, ((φ (mkQ v) : ℂˣ) : ℂ) * FiniteField.traceAddChar p E (γ * (v : E))‖ =
      (Fintype.card E : ℝ) ^ ((1 : ℝ) / 2) := by
  classical
  let ψE : AddChar E ℂ := FiniteField.traceAddChar p E
  have hψE_prim : ψE.IsPrimitive := FiniteField.isPrimitive_traceAddChar p E
  let χ : MulChar E ℂ := MulChar.ofUnitHom (φ.comp mkQ)
  have hχ_ne : χ ≠ 1 := by
    intro h1
    apply hφ1
    ext q
    obtain ⟨v, rfl⟩ := hsurj q
    have hx := congrArg (fun f : MulChar E ℂ ↦ f (v : E)) h1
    simpa [χ] using hx
  let uγ : Eˣ := Units.mk0 γ hγ0
  have hsum_eq :
      ∑ v : Eˣ, ((φ (mkQ v) : ℂˣ) : ℂ) * ψE (γ * (v : E)) = χ⁻¹ γ * gaussSum χ ψE := by
    have hbi : (∑ v : Eˣ, ((φ (mkQ v) : ℂˣ) : ℂ) * ψE (γ * (v : E))) =
        χ⁻¹ γ * ∑ w : Eˣ, χ (w : E) * ψE (w : E) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft uγ) _ _ fun v ↦ ?_
      have hmul_val : ((Equiv.mulLeft uγ v : Eˣ) : E) = γ * (v : E) := rfl
      change ((φ (mkQ v) : ℂˣ) : ℂ) * ψE (γ * (v : E)) =
        χ⁻¹ γ * (χ ((Equiv.mulLeft uγ v : Eˣ) : E) * ψE ((Equiv.mulLeft uγ v : Eˣ) : E))
      rw [hmul_val]
      have hφv : ((φ (mkQ v) : ℂˣ) : ℂ) = χ (v : E) := by simp [χ]
      have hunit : χ⁻¹ γ * χ (γ * (v : E)) = χ (v : E) := by
        have hne : χ γ ≠ 0 := MulChar.apply_ne_zero_iff.mpr uγ.isUnit
        rw [map_mul, ← mul_assoc, MulChar.inv_apply_eq_inv', inv_mul_cancel₀ hne, one_mul]
      rw [hφv, ← mul_assoc, hunit]
    rw [hbi]
    congr 1
    rw [gaussSum]
    have h0 := Finset.add_sum_erase (Finset.univ : Finset E)
      (fun w : E ↦ χ w * ψE w) (Finset.mem_univ (0 : E))
    rw [MulChar.map_zero χ, zero_mul, zero_add] at h0
    rw [← h0]
    exact Finset.sum_bij (fun w : Eˣ ↦ fun _ ↦ (w : E))
      (fun w _ ↦ Finset.mem_erase.mpr ⟨Units.ne_zero w, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Units.ext h)
      (fun w hw ↦ ⟨Units.mk0 w (Finset.mem_erase.mp hw).1, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_eq, norm_mul]
  have hχ_inv_norm : ‖χ⁻¹ γ‖ = 1 := by
    rw [MulChar.inv_apply_eq_inv', norm_inv]
    have hpow : ‖χ γ‖ ^ Fintype.card Eˣ = 1 := by
      have hγ_pow : γ ^ Fintype.card Eˣ = 1 := by
        have h1 := pow_card_eq_one (x := uγ)
        have h2 := congrArg Units.val h1
        rw [Units.val_pow_eq_pow_val, Units.val_one] at h2
        exact h2
      rw [← norm_pow, ← map_pow, hγ_pow, map_one, norm_one]
    rw [(pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp hpow, inv_one]
  rw [hχ_inv_norm, one_mul, norm_gaussSum_rpow hχ_ne hψE_prim]

private lemma mceliece_triangle_bound {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {p : ℕ} [Fact p.Prime] [CharP E p] {Q : Type*} [CommGroup Q] [Finite Q]
    [DecidableEq (Q →* ℂˣ)]
    (mkQ : Eˣ →* Q) (hsurj : Function.Surjective mkQ) {γ : E} (hγ0 : γ ≠ 0)
    [HasEnoughRootsOfUnity ℂ (Monoid.exponent Q)] :
    ‖∑ φ ∈ Finset.univ.erase (1 : Q →* ℂˣ),
        ∑ v : Eˣ, ((φ (mkQ v) : ℂˣ) : ℂ) * FiniteField.traceAddChar p E (γ * (v : E))‖ ≤
      ((Nat.card Q : ℝ) - 1) * (Fintype.card E : ℝ) ^ ((1 : ℝ) / 2) := by
  classical
  have hle_sum :
      ‖∑ φ ∈ Finset.univ.erase (1 : Q →* ℂˣ),
          ∑ v : Eˣ, ((φ (mkQ v) : ℂˣ) : ℂ) * FiniteField.traceAddChar p E (γ * (v : E))‖ ≤
        ∑ φ ∈ Finset.univ.erase (1 : Q →* ℂˣ),
          ‖∑ v : Eˣ, ((φ (mkQ v) : ℂˣ) : ℂ) * FiniteField.traceAddChar p E (γ * (v : E))‖ :=
    norm_sum_le _ _
  have hconst_sum :
      (∑ φ ∈ Finset.univ.erase (1 : Q →* ℂˣ),
          ‖∑ v : Eˣ, ((φ (mkQ v) : ℂˣ) : ℂ) * FiniteField.traceAddChar p E (γ * (v : E))‖) =
        (((Finset.univ.erase (1 : Q →* ℂˣ)).card : ℕ) : ℝ) *
          (Fintype.card E : ℝ) ^ ((1 : ℝ) / 2) := by
    trans ∑ _φ ∈ Finset.univ.erase (1 : Q →* ℂˣ), (Fintype.card E : ℝ) ^ ((1 : ℝ) / 2)
    · refine Finset.sum_congr rfl fun φ hφ ↦ ?_
      exact norm_sum_units_char_mul_traceAddChar mkQ (Finset.mem_erase.mp hφ).1 hsurj hγ0
    · rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_dual : Fintype.card (Q →* ℂˣ) = Nat.card Q := by
    rw [← Nat.card_eq_fintype_card]
    exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Q ℂ
  have hcard_erase : (((Finset.univ.erase (1 : Q →* ℂˣ)).card : ℕ) : ℝ) =
      (Nat.card Q : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (1 : Q →* ℂˣ)), Finset.card_univ,
      hcard_dual, Nat.cast_sub Nat.card_pos, Nat.cast_one]
  rw [hconst_sum, hcard_erase] at hle_sum
  exact hle_sum

private lemma traceAddChar_mul_trace {F E : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] [Module.Finite F E] {p : ℕ} [Fact p.Prime] [CharP F p] [CharP E p]
    (a : F) (y : E) :
    FiniteField.traceAddChar p F (a * Algebra.trace F E y) =
      FiniteField.traceAddChar p E (algebraMap F E a * y) := by
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let _ : Algebra (ZMod p) E := ZMod.algebra E p
  have : IsScalarTower (ZMod p) F E := IsScalarTower.of_algebraMap_eq fun x ↦ by
    change algebraMap (ZMod p) E x = algebraMap F E (algebraMap (ZMod p) F x)
    exact DFunLike.congr_fun
      (Subsingleton.elim (algebraMap (ZMod p) E) ((algebraMap F E).comp (algebraMap (ZMod p) F))) x
  have htr : Algebra.trace (ZMod p) F (a * Algebra.trace F E y) =
      Algebra.trace (ZMod p) E (algebraMap F E a * y) := by
    have hsm : Algebra.trace (ZMod p) F (a * Algebra.trace F E y) =
        Algebra.trace (ZMod p) F (Algebra.trace F E (algebraMap F E a * y)) := by
      rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
    exact hsm.trans (Algebra.trace_trace (R := ZMod p) (S := F) (T := E) (algebraMap F E a * y))
  simp only [FiniteField.traceAddChar_apply, htr]

/-- **McEliece's Gauss-sum zero-count bound** for an irreducible cyclic code: for `0 < m`,
`Nat.Coprime (Fintype.card F) m`, and a monic irreducible factor `h ∣ Polynomial.cyclotomic m F`,
every nonzero codeword `c ∈ cyclicCodeOfGenPoly m ((X ^ m - 1) / h)` satisfies
`|Z(c) - ((r ^ (k - 1) - 1) * m) / (r ^ k - 1)| ≤
(1 - 1 / r) * (gcd(m, r - 1) / (r - 1) - m / (r ^ k - 1)) * r ^ (k / 2)`,
where `r = Fintype.card F` and `k = h.natDegree`. -/
theorem abs_ncard_zeroCoords_sub_le {F : Type*} [Field F] [Fintype F] {m : ℕ} (hm : 0 < m)
    (hcop : Nat.Coprime (Fintype.card F) m) {h : F[X]} (hh_monic : h.Monic)
    (hh_irred : Irreducible h) (hh_dvd : h ∣ Polynomial.cyclotomic m F)
    {c : Fin m → F} (hc : c ∈ cyclicCodeOfGenPoly m ((X ^ m - 1) / h)) (hc0 : c ≠ 0) :
    |((zeroCoords c).ncard : ℝ) -
        (((Fintype.card F : ℝ) ^ (h.natDegree - 1) - 1) * (m : ℝ)) /
          ((Fintype.card F : ℝ) ^ h.natDegree - 1)| ≤
      (1 - 1 / (Fintype.card F : ℝ)) *
        ((Nat.gcd m (Fintype.card F - 1) : ℝ) / ((Fintype.card F : ℝ) - 1) -
          (m : ℝ) / ((Fintype.card F : ℝ) ^ h.natDegree - 1)) *
        (Fintype.card F : ℝ) ^ ((h.natDegree : ℝ) / 2) := by
  classical
  have : Fact (Irreducible h) := ⟨hh_irred⟩
  have : NeZero m := ⟨hm.ne'⟩
  rcases prime_pow_card_and_coprime hcop with ⟨p, _, hp, _, hcard, _⟩
  have : Fact p.Prime := ⟨hp⟩
  have : CharP F p := charP_of_card_eq_prime_pow hcard
  have : Algebra (ZMod p) F := ZMod.algebra F p
  set E := AdjoinRoot h
  have : FiniteDimensional F E := hh_monic.finite_adjoinRoot
  have : Finite E := Module.finite_of_finite F
  have : Fintype E := Fintype.ofFinite E
  have : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  have : Algebra (ZMod p) E := inferInstance
  have : IsScalarTower (ZMod p) F E := inferInstance
  have hk_pos : 0 < h.natDegree := hh_irred.natDegree_pos
  have hfin_FE : Module.finrank F E = h.natDegree := finrank_quotient_span_eq_natDegree
  have hcard_E : Fintype.card E = Fintype.card F ^ h.natDegree := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F),
      Nat.card_eq_fintype_card, hfin_FE]
  have hr_gt : 1 < Fintype.card F := Fintype.one_lt_card
  have hr_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hr1_pos : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hr_gt)
  have hrk_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ h.natDegree - 1 := by
    have : (1 : ℝ) < (Fintype.card F : ℝ) ^ h.natDegree := by
      exact_mod_cast one_lt_pow₀ hr_gt hk_pos.ne'
    linarith
  have hm_dvd : m ∣ Fintype.card F ^ h.natDegree - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ Fintype.card_pos)).mp
      (modEq_pow_natDegree_of_irreducible_dvd_cyclotomic hm hcop hh_irred hh_dvd).symm
  set N : ℕ := (Fintype.card F ^ h.natDegree - 1) / m
  have hmN : m * N = Fintype.card F ^ h.natDegree - 1 := Nat.mul_div_cancel' hm_dvd
  have hmN_E : m * N = Fintype.card E - 1 := hmN.trans (by rw [hcard_E])
  have hN_pos : 0 < N := by
    have hrk1 : 1 < Fintype.card F ^ h.natDegree := one_lt_pow₀ hr_gt hk_pos.ne'
    exact Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hrk1) hm_dvd) hm
  have hN_real : (N : ℝ) = ((Fintype.card F : ℝ) ^ h.natDegree - 1) / (m : ℝ) := by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hnat : (m : ℝ) * (N : ℝ) = (Fintype.card F : ℝ) ^ h.natDegree - 1 := by
      have hsub : ((Fintype.card F ^ h.natDegree - 1 : ℕ) : ℝ) =
          (Fintype.card F : ℝ) ^ h.natDegree - 1 := by
        rw [Nat.cast_sub (Nat.one_le_pow _ _ Fintype.card_pos), Nat.cast_pow, Nat.cast_one]
      rw [← Nat.cast_mul, hmN, hsub]
    field_simp [hm_ne]
    linarith
  obtain ⟨hζ, _, hcode_eq⟩ :=
    cyclicCodeOfGenPoly_div_eq_cyclicEvalCode_trace_adjoinRoot hm hcop hh_monic hh_dvd
  set ζ : E := (AdjoinRoot.root h)⁻¹
  rw [hcode_eq, mem_cyclicEvalCode_iff] at hc
  obtain ⟨γ, hγ_eq⟩ := hc
  have hγ0 : γ ≠ 0 := fun h0 ↦ hc0 (by rw [← hγ_eq, h0, map_zero])
  have hNZ : (N * (zeroCoords c).ncard : ℕ) =
      (Finset.univ.filter fun x : Eˣ ↦ Algebra.trace F E (γ * (x : E) ^ N) = 0).card := by
    rw [← hγ_eq]
    exact mceliece_zeroCoords_mul_eq_filter (F := F) (E := E) hm hmN_E hζ γ
  set ψF : AddChar F ℂ := FiniteField.traceAddChar p F
  set ψE : AddChar E ℂ := FiniteField.traceAddChar p E
  have hψ_tower (a : F) (y : E) :
      ψF (a * Algebra.trace F E y) = ψE (algebraMap F E a * y) :=
    traceAddChar_mul_trace a y
  have hcard_mul_NZ :
      ((Fintype.card F * (N * (zeroCoords c).ncard) : ℕ) : ℂ) =
        ((Fintype.card F ^ h.natDegree - 1 : ℕ) : ℂ) +
          ∑ a : Fˣ, ∑ x : Eˣ, ψE (algebraMap F E (a : F) * γ * (x : E) ^ N) := by
    have hstep1 : ((Fintype.card F * (N * (zeroCoords c).ncard) : ℕ) : ℂ) =
        ∑ x : Eˣ, ∑ a : F, ψF (a * Algebra.trace F E (γ * (x : E) ^ N)) := by
      rw [hNZ, Nat.cast_mul, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hsf := FiniteField.sum_traceAddChar_mul p (Algebra.trace F E (γ * (x : E) ^ N))
      simp_rw [mul_comm (Algebra.trace F E (γ * (x : E) ^ N))] at hsf
      rw [hsf]
      by_cases htr : Algebra.trace F E (γ * (x : E) ^ N) = 0
      · simp [htr]
      · simp [htr]
    rw [hstep1]
    have hsplit : ∀ x : Eˣ,
        (∑ a : F, ψF (a * Algebra.trace F E (γ * (x : E) ^ N))) =
          1 + ∑ a : Fˣ, ψE (algebraMap F E (a : F) * γ * (x : E) ^ N) := fun x ↦ by
      have h0 := Finset.add_sum_erase (Finset.univ : Finset F)
        (fun a : F ↦ ψF (a * Algebra.trace F E (γ * (x : E) ^ N))) (Finset.mem_univ (0 : F))
      rw [zero_mul, AddChar.map_zero_eq_one] at h0
      rw [← h0]
      congr 1
      refine Finset.sum_bij (fun a ha ↦ Units.mk0 a (Finset.mem_erase.mp ha).1)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Units.val h)
        (fun u _ ↦ ⟨(u : F), Finset.mem_erase.mpr ⟨Units.ne_zero u, Finset.mem_univ _⟩,
          Units.ext rfl⟩)
        (fun a _ ↦ ?_)
      simp only [Units.val_mk0, hψ_tower, mul_assoc]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_units, hcard_E, nsmul_eq_mul, mul_one]
    congr 1
    exact Finset.sum_comm
  let ιF : Fˣ →* Eˣ := Units.map (algebraMap F E).toMonoidHom
  let Φ : Fˣ × Eˣ →* Eˣ :=
    (ιF.comp (MonoidHom.fst Fˣ Eˣ)) * ((powMonoidHom N).comp (MonoidHom.snd Fˣ Eˣ))
  let M : Subgroup Eˣ := Φ.range
  let Q := Eˣ ⧸ M
  let mkQ : Eˣ →* Q := QuotientGroup.mk' M
  have ⟨hQ_card_rel, hker_prod⟩ := mceliece_card_quotient_rel (F := F) (E := E) hm hmN_E hζ
  have hQ_has : HasEnoughRootsOfUnity ℂ (Monoid.exponent Q) := by
    have : NeZero (Monoid.exponent Q) := ⟨(Monoid.exponent_pos_of_exists (Nat.card Q)
      Nat.card_pos fun _ ↦ pow_card_eq_one').ne'⟩
    exact HasEnoughRootsOfUnity.of_card_le (Complex.card_rootsOfUnity (Monoid.exponent Q)).ge
  have hΦ_apply (a : Fˣ) (x : Eˣ) :
      ((Φ (a, x) : Eˣ) : E) = algebraMap F E (a : F) * (x : E) ^ N := by
    simp [Φ, ιF, Units.val_pow_eq_pow_val]
  have hchar_double_sum :
      ∑ a : Fˣ, ∑ x : Eˣ, ψE (algebraMap F E (a : F) * γ * (x : E) ^ N) =
        ((Fintype.card F - 1 : ℕ) : ℂ) *
          ∑ φ : Q →* ℂˣ, ∑ v : Eˣ, ((φ (mkQ v) : ℂˣ) : ℂ) * ψE (γ * (v : E)) :=
    mceliece_double_sum_eq Φ hΦ_apply ψE γ hker_prod
  have htriv : ∑ v : Eˣ, (((1 : Q →* ℂˣ) (mkQ v) : ℂˣ) : ℂ) * ψE (γ * (v : E)) = -1 := by
    simp only [MonoidHom.one_apply, Units.val_one, one_mul]
    exact (FiniteField.sum_units_traceAddChar_mul p γ).trans (ite_eq_right hγ0)
  have hpow_E : (Fintype.card E : ℝ) ^ ((1 : ℝ) / 2) =
      (Fintype.card F : ℝ) ^ ((h.natDegree : ℝ) / 2) := by
    rw [hcard_E, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le,
      mul_div_assoc', mul_one]
  have hmain_complex :
      ((Fintype.card F * (N * (zeroCoords c).ncard) : ℕ) : ℂ) -
          ((Fintype.card F : ℂ) * ((Fintype.card F : ℂ) ^ (h.natDegree - 1) - 1)) =
        ((Fintype.card F - 1 : ℕ) : ℂ) *
          ∑ φ ∈ Finset.univ.erase (1 : Q →* ℂˣ),
            ∑ v : Eˣ, ((φ (mkQ v) : ℂˣ) : ℂ) * ψE (γ * (v : E)) := by
    rw [hcard_mul_NZ, hchar_double_sum]
    have hsplit_Q := Finset.add_sum_erase (Finset.univ : Finset (Q →* ℂˣ))
      (fun φ ↦ ∑ v : Eˣ, ((φ (mkQ v) : ℂˣ) : ℂ) * ψE (γ * (v : E))) (Finset.mem_univ (1 : Q →* ℂˣ))
    rw [htriv] at hsplit_Q
    rw [← hsplit_Q]
    have hr_eq : (Fintype.card F : ℂ) * (Fintype.card F : ℂ) ^ (h.natDegree - 1) =
        (Fintype.card F : ℂ) ^ h.natDegree := by
      rw [← pow_succ', Nat.sub_add_cancel hk_pos]
    have hsub1 : ((Fintype.card F ^ h.natDegree - 1 : ℕ) : ℂ) =
        (Fintype.card F : ℂ) ^ h.natDegree - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ Fintype.card_pos), Nat.cast_pow, Nat.cast_one]
    have hsub2 : ((Fintype.card F - 1 : ℕ) : ℂ) = (Fintype.card F : ℂ) - 1 := by
      rw [Nat.cast_sub hr_gt.le, Nat.cast_one]
    rw [hsub1, hsub2, ← hr_eq]
    ring
  have hnorm_lhs :
      ‖((Fintype.card F * (N * (zeroCoords c).ncard) : ℕ) : ℂ) -
          ((Fintype.card F : ℂ) * ((Fintype.card F : ℂ) ^ (h.natDegree - 1) - 1))‖ =
        |(Fintype.card F : ℝ) * (N : ℝ) * ((zeroCoords c).ncard : ℝ) -
          (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) ^ (h.natDegree - 1) - 1)| := by
    have hcast : ((Fintype.card F * (N * (zeroCoords c).ncard) : ℕ) : ℂ) -
        ((Fintype.card F : ℂ) * ((Fintype.card F : ℂ) ^ (h.natDegree - 1) - 1)) =
        (((Fintype.card F : ℝ) * (N : ℝ) * ((zeroCoords c).ncard : ℝ) -
          (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) ^ (h.natDegree - 1) - 1) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  have hnorm_rhs :
      ‖((Fintype.card F - 1 : ℕ) : ℂ) *
          ∑ φ ∈ Finset.univ.erase (1 : Q →* ℂˣ),
            ∑ v : Eˣ, ((φ (mkQ v) : ℂˣ) : ℂ) * ψE (γ * (v : E))‖ ≤
        ((Fintype.card F : ℝ) - 1) * ((Nat.card Q : ℝ) - 1) *
          (Fintype.card F : ℝ) ^ ((h.natDegree : ℝ) / 2) := by
    rw [norm_mul]
    have hnorm_r1 : ‖((Fintype.card F - 1 : ℕ) : ℂ)‖ = (Fintype.card F : ℝ) - 1 := by
      rw [Nat.cast_sub hr_gt.le, Nat.cast_one]
      have hcast : ((Fintype.card F : ℂ) - 1) = (((Fintype.card F : ℝ) - 1 : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr1_pos]
    rw [hnorm_r1, mul_assoc]
    have htb : ‖∑ φ ∈ Finset.univ.erase (1 : Q →* ℂˣ),
        ∑ v : Eˣ, ((φ (mkQ v) : ℂˣ) : ℂ) * ψE (γ * (v : E))‖ ≤
        ((Nat.card Q : ℝ) - 1) * (Fintype.card F : ℝ) ^ ((h.natDegree : ℝ) / 2) := by
      have htb0 := mceliece_triangle_bound (E := E) (Q := Q) mkQ
        (QuotientGroup.mk'_surjective M) hγ0
      rw [hpow_E] at htb0
      exact htb0
    exact mul_le_mul_of_nonneg_left htb hr1_pos.le
  have hraw :
      |(Fintype.card F : ℝ) * (N : ℝ) * ((zeroCoords c).ncard : ℝ) -
          (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) ^ (h.natDegree - 1) - 1)| ≤
        ((Fintype.card F : ℝ) - 1) * ((Nat.card Q : ℝ) - 1) *
          (Fintype.card F : ℝ) ^ ((h.natDegree : ℝ) / 2) := by
    rw [← hnorm_lhs, hmain_complex]
    exact hnorm_rhs
  have hrN_pos : (0 : ℝ) < (Fintype.card F : ℝ) * (N : ℝ) :=
    mul_pos hr_pos (Nat.cast_pos.mpr hN_pos)
  have hdiv := div_le_div_of_nonneg_right hraw hrN_pos.le
  have hLHS_eq :
      |(Fintype.card F : ℝ) * (N : ℝ) * ((zeroCoords c).ncard : ℝ) -
          (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) ^ (h.natDegree - 1) - 1)| /
          ((Fintype.card F : ℝ) * (N : ℝ)) =
        |((zeroCoords c).ncard : ℝ) -
          (((Fintype.card F : ℝ) ^ (h.natDegree - 1) - 1) * (m : ℝ)) /
            ((Fintype.card F : ℝ) ^ h.natDegree - 1)| := by
    rw [← abs_of_pos hrN_pos, ← abs_div, abs_of_pos hrN_pos]
    congr 1
    rw [hN_real]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hr_ne : (Fintype.card F : ℝ) ≠ 0 := hr_pos.ne'
    have hrk_ne : (Fintype.card F : ℝ) ^ h.natDegree - 1 ≠ 0 := hrk_pos.ne'
    field_simp [hm_ne, hr_ne, hrk_ne]
  have hRHS_eq :
      (((Fintype.card F : ℝ) - 1) * ((Nat.card Q : ℝ) - 1) *
          (Fintype.card F : ℝ) ^ ((h.natDegree : ℝ) / 2)) /
          ((Fintype.card F : ℝ) * (N : ℝ)) =
        (1 - 1 / (Fintype.card F : ℝ)) *
          ((Nat.gcd m (Fintype.card F - 1) : ℝ) / ((Fintype.card F : ℝ) - 1) -
            (m : ℝ) / ((Fintype.card F : ℝ) ^ h.natDegree - 1)) *
          (Fintype.card F : ℝ) ^ ((h.natDegree : ℝ) / 2) := by
    have hQ_real : ((Fintype.card F : ℝ) - 1) * (Nat.card Q : ℝ) =
        (Nat.gcd m (Fintype.card F - 1) : ℝ) * (N : ℝ) := by
      have hcast : (((Fintype.card F - 1) * Nat.card Q : ℕ) : ℝ) =
          ((Nat.gcd m (Fintype.card F - 1) * N : ℕ) : ℝ) := congrArg Nat.cast hQ_card_rel
      push_cast [Nat.cast_sub hr_gt.le] at hcast
      exact hcast
    have hr_ne : (Fintype.card F : ℝ) ≠ 0 := hr_pos.ne'
    have hr1_ne : (Fintype.card F : ℝ) - 1 ≠ 0 := hr1_pos.ne'
    have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN_pos).ne'
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hrk_ne : (Fintype.card F : ℝ) ^ h.natDegree - 1 ≠ 0 := hrk_pos.ne'
    rw [show (1 - 1 / (Fintype.card F : ℝ)) = ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) by
      field_simp [hr_ne]]
    rw [show (m : ℝ) / ((Fintype.card F : ℝ) ^ h.natDegree - 1) = 1 / (N : ℝ) by
      rw [hN_real]; field_simp [hm_ne, hrk_ne]]
    calc
      (((Fintype.card F : ℝ) - 1) * ((Nat.card Q : ℝ) - 1) *
          (Fintype.card F : ℝ) ^ ((h.natDegree : ℝ) / 2)) /
          ((Fintype.card F : ℝ) * (N : ℝ))
          = ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) *
              (((Nat.card Q : ℝ) - 1) / (N : ℝ)) *
              (Fintype.card F : ℝ) ^ ((h.natDegree : ℝ) / 2) := by ring
      _ = ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) *
            ((Nat.gcd m (Fintype.card F - 1) : ℝ) / ((Fintype.card F : ℝ) - 1) - 1 / (N : ℝ)) *
            (Fintype.card F : ℝ) ^ ((h.natDegree : ℝ) / 2) := by
          congr 2
          field_simp [hr1_ne, hN_ne]
          linarith
  rw [hLHS_eq, hRHS_eq] at hdiv
  exact hdiv

/-- Explicit-degree `k` variant of `TauCeti.abs_ncard_zeroCoords_sub_le`. -/
theorem abs_ncard_zeroCoords_sub_le_of_natDegree_eq {F : Type*} [Field F] [Fintype F] {k m : ℕ}
    (hm : 0 < m) (hcop : Nat.Coprime (Fintype.card F) m) {h : F[X]} (hh_monic : h.Monic)
    (hh_irred : Irreducible h) (hh_dvd : h ∣ Polynomial.cyclotomic m F)
    (hk : h.natDegree = k) {c : Fin m → F}
    (hc : c ∈ cyclicCodeOfGenPoly m ((X ^ m - 1) / h)) (hc0 : c ≠ 0) :
    |((zeroCoords c).ncard : ℝ) -
        (((Fintype.card F : ℝ) ^ (k - 1) - 1) * (m : ℝ)) /
          ((Fintype.card F : ℝ) ^ k - 1)| ≤
      (1 - 1 / (Fintype.card F : ℝ)) *
        ((Nat.gcd m (Fintype.card F - 1) : ℝ) / ((Fintype.card F : ℝ) - 1) -
          (m : ℝ) / ((Fintype.card F : ℝ) ^ k - 1)) *
        (Fintype.card F : ℝ) ^ ((k : ℝ) / 2) := by
  subst hk
  exact abs_ncard_zeroCoords_sub_le hm hcop hh_monic hh_irred hh_dvd hc hc0

/-- `Fintype.card ↥(zeroCoords c)` variant of McEliece's bound when `[DecidableEq F]` is
available. -/
theorem abs_card_zeroCoords_sub_le {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (hm : 0 < m) (hcop : Nat.Coprime (Fintype.card F) m) {h : F[X]} (hh_monic : h.Monic)
    (hh_irred : Irreducible h) (hh_dvd : h ∣ Polynomial.cyclotomic m F)
    {c : Fin m → F} (hc : c ∈ cyclicCodeOfGenPoly m ((X ^ m - 1) / h)) (hc0 : c ≠ 0) :
    |((Fintype.card ↥(zeroCoords c) : ℕ) : ℝ) -
        (((Fintype.card F : ℝ) ^ (h.natDegree - 1) - 1) * (m : ℝ)) /
          ((Fintype.card F : ℝ) ^ h.natDegree - 1)| ≤
      (1 - 1 / (Fintype.card F : ℝ)) *
        ((Nat.gcd m (Fintype.card F - 1) : ℝ) / ((Fintype.card F : ℝ) - 1) -
          (m : ℝ) / ((Fintype.card F : ℝ) ^ h.natDegree - 1)) *
        (Fintype.card F : ℝ) ^ ((h.natDegree : ℝ) / 2) := by
  rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
  exact abs_ncard_zeroCoords_sub_le hm hcop hh_monic hh_irred hh_dvd hc hc0

/-- Hamming-weight form of McEliece's bound using `m - hammingNorm c` via
`TauCeti.card_zeroCoords`. -/
theorem abs_card_sub_hammingNorm_sub_le {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (hm : 0 < m) (hcop : Nat.Coprime (Fintype.card F) m) {h : F[X]} (hh_monic : h.Monic)
    (hh_irred : Irreducible h) (hh_dvd : h ∣ Polynomial.cyclotomic m F)
    {c : Fin m → F} (hc : c ∈ cyclicCodeOfGenPoly m ((X ^ m - 1) / h)) (hc0 : c ≠ 0) :
    |(((m - hammingNorm c : ℕ) : ℝ)) -
        (((Fintype.card F : ℝ) ^ (h.natDegree - 1) - 1) * (m : ℝ)) /
          ((Fintype.card F : ℝ) ^ h.natDegree - 1)| ≤
      (1 - 1 / (Fintype.card F : ℝ)) *
        ((Nat.gcd m (Fintype.card F - 1) : ℝ) / ((Fintype.card F : ℝ) - 1) -
          (m : ℝ) / ((Fintype.card F : ℝ) ^ h.natDegree - 1)) *
        (Fintype.card F : ℝ) ^ ((h.natDegree : ℝ) / 2) := by
  have hcz := card_zeroCoords c
  rw [Fintype.card_fin] at hcz
  rw [← hcz]
  exact abs_card_zeroCoords_sub_le hm hcop hh_monic hh_irred hh_dvd hc hc0

end DelsarteAndMcEliece

/-! ### Equidistant order criterion and corollary -/

section EquidistantOrder

/-- **Order criterion from the projective length relation**: if `r` is a prime power and `k, m > 0`
satisfy `(r ^ k - 1) / (r - 1) = m / Nat.gcd m (r - 1)`, then `Nat.Coprime m r`,
`r ^ k ≡ 1 [MOD m]`, and `k ≤ i` for every `i > 0` with `r ^ i ≡ 1 [MOD m]`. -/
theorem coprime_and_order_of_geom_eq {r k m : ℕ} (hr : IsPrimePow r) (hk : 0 < k) (hm : 0 < m)
    (heq : (r ^ k - 1) / (r - 1) = m / Nat.gcd m (r - 1)) :
    Nat.Coprime m r ∧ r ^ k ≡ 1 [MOD m] ∧ ∀ i : ℕ, 0 < i → r ^ i ≡ 1 [MOD m] → k ≤ i := by
  have hr_gt : 1 < r := hr.one_lt
  set d := Nat.gcd m (r - 1)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left (r - 1) hm
  have hd_dvd_m : d ∣ m := Nat.gcd_dvd_left m (r - 1)
  have hd_dvd_r1 : d ∣ r - 1 := Nat.gcd_dvd_right m (r - 1)
  have hr1_dvd_rk1 : r - 1 ∣ r ^ k - 1 := Nat.sub_one_dvd_pow_sub_one r k
  have hgeom : (r ^ k - 1) / (r - 1) = ∑ j ∈ Finset.range k, r ^ j :=
    (Nat.geomSum_eq hr_gt k).symm
  have hm_eq : m = d * ∑ j ∈ Finset.range k, r ^ j := by
    calc
      m = d * (m / d) := (Nat.mul_div_cancel' hd_dvd_m).symm
      _ = d * ((r ^ k - 1) / (r - 1)) := by rw [heq]
      _ = d * ∑ j ∈ Finset.range k, r ^ j := by rw [hgeom]
  have hcop : Nat.Coprime m r := by
    rw [hm_eq]
    refine Nat.Coprime.mul_left ?_ ?_
    · have hr1_cop : Nat.Coprime (r - 1) r := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        have hg_dvd_sub : Nat.gcd (r - 1) r ∣ r - (r - 1) :=
          Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
        rw [Nat.sub_sub_self hr_gt.le] at hg_dvd_sub
        exact hne (Nat.dvd_one.mp hg_dvd_sub)
      exact hr1_cop.coprime_dvd_left hd_dvd_r1
    · rcases k with _ | k'
      · exact absurd rfl hk.ne'
      · rw [Finset.sum_range_succ']
        simp only [pow_zero]
        have hdvd_tail : r ∣ ∑ x ∈ Finset.range k', r ^ (x + 1) := by
          refine Finset.dvd_sum fun j _ ↦ ?_
          rw [pow_succ']
          exact dvd_mul_right r (r ^ j)
        obtain ⟨t, ht⟩ := hdvd_tail
        rw [ht]
        exact ((Nat.coprime_mul_left_add_right r 1 t).mpr (Nat.coprime_one_right r)).symm
  have hmod_k : r ^ k ≡ 1 [MOD m] := by
    rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' (Nat.one_le_pow k r hr_gt.le)]
    obtain ⟨q, hq⟩ := hd_dvd_r1
    refine ⟨q, ?_⟩
    calc
      r ^ k - 1 = (r - 1) * ((r ^ k - 1) / (r - 1)) := (Nat.mul_div_cancel' hr1_dvd_rk1).symm
      _ = (d * q) * (m / d) := by rw [heq, hq]
      _ = (d * (m / d)) * q := by ring
      _ = m * q := by rw [Nat.mul_div_cancel' hd_dvd_m]
  have hmin : ∀ i : ℕ, 0 < i → r ^ i ≡ 1 [MOD m] → k ≤ i := by
    intro i hi hmodi
    have hm_dvd_i : m ∣ r ^ i - 1 :=
      (Nat.modEq_iff_dvd' (Nat.one_le_pow i r hr_gt.le)).mp hmodi.symm
    have hr1_dvd_i : r - 1 ∣ r ^ i - 1 := Nat.sub_one_dvd_pow_sub_one r i
    have hlcm_dvd : Nat.lcm m (r - 1) ∣ r ^ i - 1 := Nat.lcm_dvd hm_dvd_i hr1_dvd_i
    have hlcm_eq : Nat.lcm m (r - 1) = r ^ k - 1 := by
      apply Nat.mul_left_cancel hd_pos
      rw [Nat.gcd_mul_lcm]
      calc
        m * (r - 1) = (d * (m / d)) * (r - 1) := by rw [Nat.mul_div_cancel' hd_dvd_m]
        _ = d * ((r ^ k - 1) / (r - 1) * (r - 1)) := by rw [heq]; ring
        _ = d * (r ^ k - 1) := by rw [Nat.div_mul_cancel hr1_dvd_rk1]
    rw [hlcm_eq] at hlcm_dvd
    have hi_pos : 0 < r ^ i - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ hr_gt hi.ne')
    have hle_sub : r ^ k - 1 ≤ r ^ i - 1 := Nat.le_of_dvd hi_pos hlcm_dvd
    have hpow_le : r ^ k ≤ r ^ i := by
      have hk1 : 1 ≤ r ^ k := Nat.one_le_pow k r hr_gt.le
      have hi1 : 1 ≤ r ^ i := Nat.one_le_pow i r hr_gt.le
      omega
    exact (Nat.pow_le_pow_iff_right hr_gt).mp hpow_le
  exact ⟨hcop, hmod_k, hmin⟩

/-- Equivalence between the real and natural-division projective length equations when `1 < r` and
`0 < m`. -/
theorem real_geom_div_eq_iff_nat_geom_div_eq {r k m : ℕ} (hr : 1 < r) (hm : 0 < m) :
    (((r : ℝ) ^ k - 1) / ((r : ℝ) - 1) = (m : ℝ) / (Nat.gcd m (r - 1) : ℝ)) ↔
      (r ^ k - 1) / (r - 1) = m / Nat.gcd m (r - 1) := by
  have hr1_pos : 0 < r - 1 := Nat.sub_pos_of_lt hr
  have hd_pos : 0 < Nat.gcd m (r - 1) := Nat.gcd_pos_of_pos_left (r - 1) hm
  have hr1_dvd : r - 1 ∣ r ^ k - 1 := Nat.sub_one_dvd_pow_sub_one r k
  have hd_dvd : Nat.gcd m (r - 1) ∣ m := Nat.gcd_dvd_left m (r - 1)
  have hLHS : (((r : ℝ) ^ k - 1) / ((r : ℝ) - 1)) = (((r ^ k - 1) / (r - 1) : ℕ) : ℝ) := by
    rw [← Nat.cast_pow, ← Nat.cast_one, ← Nat.cast_sub (Nat.one_le_pow k r hr.le),
      ← Nat.cast_sub hr.le, Nat.cast_div hr1_dvd (Nat.cast_ne_zero.mpr hr1_pos.ne')]
  have hRHS : ((m : ℝ) / (Nat.gcd m (r - 1) : ℝ)) = ((m / Nat.gcd m (r - 1) : ℕ) : ℝ) :=
    (Nat.cast_div hd_dvd (Nat.cast_ne_zero.mpr hd_pos.ne')).symm
  rw [hLHS, hRHS, Nat.cast_inj]

/-- **Equidistant irreducible cyclic code theorem**: if `F` is a finite field of size `r`,
`k, m > 0` satisfy `(r ^ k - 1) / (r - 1) = m / gcd(m, r - 1)`, and `h ∣ Φ_m` is monic
irreducible over `F`, then `C = cyclicCodeOfGenPoly m ((X ^ m - 1) / h)` is an equidistant cyclic
`[m, k]_r` code of constant nonzero weight `m * (r ^ k - r ^ (k - 1)) / (r ^ k - 1) =
gcd(m, r - 1) * r ^ (k - 1)` and constant zero count `(r ^ (k - 1) - 1) * m / (r ^ k - 1)`. -/
theorem isEquidistantCode_cyclicCodeOfGenPoly_div_of_geom_eq {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (heq : (Fintype.card F ^ k - 1) / (Fintype.card F - 1) =
      m / Nat.gcd m (Fintype.card F - 1))
    {h : F[X]} (hh_monic : h.Monic) (hh_irred : Irreducible h)
    (hh_dvd : h ∣ Polynomial.cyclotomic m F) :
    let r := Fintype.card F
    let C := cyclicCodeOfGenPoly m ((X ^ m - 1) / h)
    h.natDegree = k ∧
      Module.finrank F C = k ∧
      IsCyclicCode C ∧
      IsEquidistantCode C (m * (r ^ k - r ^ (k - 1)) / (r ^ k - 1)) ∧
      m * (r ^ k - r ^ (k - 1)) / (r ^ k - 1) = Nat.gcd m (r - 1) * r ^ (k - 1) ∧
      m * (r ^ k - r ^ (k - 1)) / (r ^ k - 1) =
        m - (∑ j ∈ Finset.range (k - 1), r ^ j) * Nat.gcd m (r - 1) ∧
      (∀ c ∈ C, c ≠ 0 →
        (zeroCoords c).ncard = (r ^ (k - 1) - 1) * m / (r ^ k - 1) ∧
        (hammingNorm c : ℝ) = (m : ℝ) * ((r : ℝ) ^ k - (r : ℝ) ^ (k - 1)) / ((r : ℝ) ^ k - 1)) := by
  dsimp only
  set r := Fintype.card F
  set C := cyclicCodeOfGenPoly m ((X ^ m - 1) / h)
  have : NeZero m := ⟨hm.ne'⟩
  have hr_prime_pow : IsPrimePow r := FiniteField.isPrimePow_card F
  have hr_gt : 1 < r := Fintype.one_lt_card
  obtain ⟨hcop_mr, hmod_k, hmin⟩ := coprime_and_order_of_geom_eq hr_prime_pow hk hm heq
  have hcop_rm : Nat.Coprime r m := hcop_mr.symm
  have hdeg_pos : 0 < h.natDegree := hh_irred.natDegree_pos
  have hmod_deg : r ^ h.natDegree ≡ 1 [MOD m] :=
    modEq_pow_natDegree_of_irreducible_dvd_cyclotomic hm hcop_rm hh_irred hh_dvd
  have hle_k : h.natDegree ≤ k :=
    natDegree_le_of_modEq_one_of_irreducible_dvd_cyclotomic hm hcop_rm hh_irred hh_dvd hk hmod_k
  have hk_le : k ≤ h.natDegree := hmin h.natDegree hdeg_pos hmod_deg
  have hdeg_eq : h.natDegree = k := le_antisymm hle_k hk_le
  have hh_Xm : h ∣ (X ^ m - 1 : F[X]) :=
    hh_dvd.trans (Polynomial.cyclotomic.dvd_X_pow_sub_one m F)
  set g : F[X] := (X ^ m - 1) / h
  have hg_dvd : g ∣ (X ^ m - 1 : F[X]) :=
    ⟨h, (EuclideanDomain.mul_div_cancel' hh_monic.ne_zero hh_Xm).symm.trans (mul_comm _ _)⟩
  have hcyc : IsCyclicCode C := isCyclicCode_cyclicCodeOfGenPoly hg_dvd
  have hdeg_sum : h.natDegree + g.natDegree = m := by
    have hg0 : g ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hg_dvd
    rw [← natDegree_mul hh_monic.ne_zero hg0,
      EuclideanDomain.mul_div_cancel' hh_monic.ne_zero hh_Xm, ← C_1, natDegree_X_pow_sub_C]
  have hfin : Module.finrank F C = k := by
    rw [finrank_cyclicCodeOfGenPoly hg_dvd]
    omega
  set d := Nat.gcd m (r - 1)
  have hd_dvd_m : d ∣ m := Nat.gcd_dvd_left m (r - 1)
  have hr1_dvd_rk1 : r - 1 ∣ r ^ k - 1 := Nat.sub_one_dvd_pow_sub_one r k
  have hm_mul_r1 : m * (r - 1) = d * (r ^ k - 1) := by
    calc
      m * (r - 1) = (d * (m / d)) * (r - 1) := by rw [Nat.mul_div_cancel' hd_dvd_m]
      _ = d * ((r ^ k - 1) / (r - 1) * (r - 1)) := by rw [heq]; ring
      _ = d * (r ^ k - 1) := by rw [Nat.div_mul_cancel hr1_dvd_rk1]
  have hrk1_pos : 0 < r ^ k - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ hr_gt hk.ne')
  have hrk_eq : r ^ k = r * r ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  have hwt_div1 : m * (r ^ k - r ^ (k - 1)) / (r ^ k - 1) = d * r ^ (k - 1) := by
    apply Nat.div_eq_of_eq_mul_left hrk1_pos
    calc
      m * (r ^ k - r ^ (k - 1)) = m * (r * r ^ (k - 1) - 1 * r ^ (k - 1)) := by
          rw [← hrk_eq, one_mul]
      _ = m * ((r - 1) * r ^ (k - 1)) := by rw [Nat.sub_mul]
      _ = (m * (r - 1)) * r ^ (k - 1) := by ring
      _ = (d * (r ^ k - 1)) * r ^ (k - 1) := by rw [hm_mul_r1]
      _ = d * r ^ (k - 1) * (r ^ k - 1) := by ring
  have hm_eq_sum : m = (∑ j ∈ Finset.range (k - 1), r ^ j) * d + d * r ^ (k - 1) := by
    have hgeom : (r ^ k - 1) / (r - 1) = ∑ j ∈ Finset.range k, r ^ j :=
      (Nat.geomSum_eq hr_gt k).symm
    have hsplit_sum : ∑ j ∈ Finset.range k, r ^ j =
        (∑ j ∈ Finset.range (k - 1), r ^ j) + r ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, Finset.sum_range_succ]
    calc
      m = d * (m / d) := (Nat.mul_div_cancel' hd_dvd_m).symm
      _ = d * ((r ^ k - 1) / (r - 1)) := by rw [heq]
      _ = d * ((∑ j ∈ Finset.range (k - 1), r ^ j) + r ^ (k - 1)) := by rw [hgeom, hsplit_sum]
      _ = (∑ j ∈ Finset.range (k - 1), r ^ j) * d + d * r ^ (k - 1) := by ring
  have hwt_div2 : m * (r ^ k - r ^ (k - 1)) / (r ^ k - 1) =
      m - (∑ j ∈ Finset.range (k - 1), r ^ j) * d := by
    rw [hwt_div1]
    omega
  have hgeom1 : (∑ j ∈ Finset.range (k - 1), r ^ j) * (r - 1) = r ^ (k - 1) - 1 := by
    have hr1_dvd_k1 : r - 1 ∣ r ^ (k - 1) - 1 := Nat.sub_one_dvd_pow_sub_one r (k - 1)
    rw [Nat.geomSum_eq hr_gt (k - 1), Nat.div_mul_cancel hr1_dvd_k1]
  have hzero_nat : (r ^ (k - 1) - 1) * m / (r ^ k - 1) =
      (∑ j ∈ Finset.range (k - 1), r ^ j) * d := by
    apply Nat.div_eq_of_eq_mul_left hrk1_pos
    calc
      (r ^ (k - 1) - 1) * m = ((∑ j ∈ Finset.range (k - 1), r ^ j) * (r - 1)) * m := by
          rw [hgeom1]
      _ = (∑ j ∈ Finset.range (k - 1), r ^ j) * (m * (r - 1)) := by ring
      _ = (∑ j ∈ Finset.range (k - 1), r ^ j) * (d * (r ^ k - 1)) := by rw [hm_mul_r1]
      _ = (∑ j ∈ Finset.range (k - 1), r ^ j) * d * (r ^ k - 1) := by ring
  have hrhs_zero : (d : ℝ) / ((r : ℝ) - 1) - (m : ℝ) / ((r : ℝ) ^ k - 1) = 0 := by
    have hr1_ne : (r : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hr_gt.ne')
    have hrk1_ne : (r : ℝ) ^ k - 1 ≠ 0 := sub_ne_zero.mpr (by
      exact_mod_cast (one_lt_pow₀ hr_gt hk.ne').ne')
    have hmul : (d : ℝ) * ((r : ℝ) ^ k - 1) = (m : ℝ) * ((r : ℝ) - 1) := by
      have hcast : ((d * (r ^ k - 1) : ℕ) : ℝ) = ((m * (r - 1) : ℕ) : ℝ) :=
        congrArg Nat.cast hm_mul_r1.symm
      push_cast [Nat.cast_sub (Nat.one_le_pow k r hr_gt.le), Nat.cast_sub hr_gt.le] at hcast
      exact hcast
    field_simp [hr1_ne, hrk1_ne]
    linarith
  have hzero_real_eq :
      ((((r : ℝ) ^ (k - 1) - 1) * (m : ℝ)) / ((r : ℝ) ^ k - 1)) =
        (((r ^ (k - 1) - 1) * m / (r ^ k - 1) : ℕ) : ℝ) := by
    have hrk1_dvd_zm : r ^ k - 1 ∣ (r ^ (k - 1) - 1) * m := by
      refine ⟨(∑ j ∈ Finset.range (k - 1), r ^ j) * d, ?_⟩
      calc
        (r ^ (k - 1) - 1) * m = ((∑ j ∈ Finset.range (k - 1), r ^ j) * (r - 1)) * m := by
            rw [hgeom1]
        _ = (∑ j ∈ Finset.range (k - 1), r ^ j) * (m * (r - 1)) := by ring
        _ = (∑ j ∈ Finset.range (k - 1), r ^ j) * (d * (r ^ k - 1)) := by rw [hm_mul_r1]
        _ = (r ^ k - 1) * ((∑ j ∈ Finset.range (k - 1), r ^ j) * d) := by ring
    rw [Nat.cast_div hrk1_dvd_zm (Nat.cast_ne_zero.mpr hrk1_pos.ne'), Nat.cast_mul,
      Nat.cast_sub (Nat.one_le_pow _ _ hr_gt.le), Nat.cast_pow, Nat.cast_one,
      Nat.cast_sub (Nat.one_le_pow _ _ hr_gt.le), Nat.cast_pow, Nat.cast_one]
  have hcw : ∀ c ∈ C, c ≠ 0 →
      (zeroCoords c).ncard = (r ^ (k - 1) - 1) * m / (r ^ k - 1) ∧
      (hammingNorm c : ℝ) = (m : ℝ) * ((r : ℝ) ^ k - (r : ℝ) ^ (k - 1)) / ((r : ℝ) ^ k - 1) := by
    intro c hc hc0
    have hbd := abs_ncard_zeroCoords_sub_le_of_natDegree_eq hm hcop_rm hh_monic hh_irred hh_dvd
      hdeg_eq hc hc0
    rw [hrhs_zero, mul_zero, zero_mul, abs_nonpos_iff, sub_eq_zero, hzero_real_eq,
      Nat.cast_inj] at hbd
    refine ⟨hbd, ?_⟩
    have hcz := card_zeroCoords c
    rw [Fintype.card_fin, Set.fintypeCard_eq_ncard, hbd] at hcz
    have hle_m : hammingNorm c ≤ m := by
      have := hammingNorm_le_card_fintype (x := c)
      simpa using this
    have hwt_nat : hammingNorm c = m - (r ^ (k - 1) - 1) * m / (r ^ k - 1) := by omega
    rw [hwt_nat, hzero_nat, ← hwt_div2, hwt_div1]
    have hrk1_neR : (r : ℝ) ^ k - 1 ≠ 0 := by
      have : (1 : ℝ) < (r : ℝ) ^ k := by exact_mod_cast one_lt_pow₀ hr_gt hk.ne'
      linarith
    have hm_mul_r1_R : (m : ℝ) * ((r : ℝ) - 1) = (d : ℝ) * ((r : ℝ) ^ k - 1) := by
      have hcast : ((m * (r - 1) : ℕ) : ℝ) = ((d * (r ^ k - 1) : ℕ) : ℝ) :=
        congrArg Nat.cast hm_mul_r1
      push_cast [Nat.cast_sub (Nat.one_le_pow k r hr_gt.le), Nat.cast_sub hr_gt.le] at hcast
      exact hcast
    have hrk_R : (r : ℝ) ^ k = (r : ℝ) * (r : ℝ) ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    rw [Nat.cast_mul, Nat.cast_pow]
    field_simp [hrk1_neR]
    calc
      (d : ℝ) * (r : ℝ) ^ (k - 1) * ((r : ℝ) ^ k - 1)
          = ((d : ℝ) * ((r : ℝ) ^ k - 1)) * (r : ℝ) ^ (k - 1) := by ring
      _ = ((m : ℝ) * ((r : ℝ) - 1)) * (r : ℝ) ^ (k - 1) := by rw [hm_mul_r1_R]
      _ = (m : ℝ) * ((r : ℝ) * (r : ℝ) ^ (k - 1) - (r : ℝ) ^ (k - 1)) := by ring
      _ = (m : ℝ) * ((r : ℝ) ^ k - (r : ℝ) ^ (k - 1)) := by rw [← hrk_R]
  have hequi : IsEquidistantCode C (m * (r ^ k - r ^ (k - 1)) / (r ^ k - 1)) := by
    rw [isEquidistantCode_iff]
    intro c hc hc0
    have hcz := card_zeroCoords c
    rw [Fintype.card_fin, Set.fintypeCard_eq_ncard, (hcw c hc hc0).1, hzero_nat] at hcz
    have hle_m : hammingNorm c ≤ m := by
      have := hammingNorm_le_card_fintype (x := c)
      simpa using this
    rw [hwt_div2]
    omega
  exact ⟨hdeg_eq, hfin, hcyc, hequi, hwt_div1, hwt_div2, hcw⟩

end EquidistantOrder

/-! ### Concrete `[Nontrivial]` witnesses -/

section ConcreteWitnesses

/-- Concrete `[Nontrivial]` equidistant witness: the binary cyclic `[7, 3]_2` simplex code with
parity-check polynomial `h = X ^ 3 + X + 1 ∣ Φ_7(X)` over `ZMod 2` satisfies
`(2 ^ 3 - 1) / (2 - 1) = 7 / gcd(7, 1)`, is cyclic of dimension `3`, and is equidistant of
constant nonzero Hamming weight `4` and `3` zero coordinates. -/
theorem exists_equidistant_cyclicCode_seven_three_zmod_two :
    ∃ h : (ZMod 2)[X],
      h.Monic ∧
      Irreducible h ∧
      h ∣ Polynomial.cyclotomic 7 (ZMod 2) ∧
      h.natDegree = 3 ∧
      Module.finrank (ZMod 2) (cyclicCodeOfGenPoly 7 ((X ^ 7 - 1) / h)) = 3 ∧
      IsCyclicCode (cyclicCodeOfGenPoly 7 ((X ^ 7 - 1) / h)) ∧
      IsEquidistantCode (cyclicCodeOfGenPoly 7 ((X ^ 7 - 1) / h)) 4 ∧
      (∀ c ∈ cyclicCodeOfGenPoly 7 ((X ^ 7 - 1) / h), c ≠ 0 → (zeroCoords c).ncard = 3) := by
  have heq : (Fintype.card (ZMod 2) ^ 3 - 1) / (Fintype.card (ZMod 2) - 1) =
      7 / Nat.gcd 7 (Fintype.card (ZMod 2) - 1) := by decide
  obtain ⟨h, hh_monic, hh_irred, hh_dvd⟩ :=
    exists_monic_irreducible_dvd_cyclotomic (F := ZMod 2) (m := 7) (by decide)
  obtain ⟨hdeg, hfin, hcyc, hequi, _, _, hcw⟩ :=
    isEquidistantCode_cyclicCodeOfGenPoly_div_of_geom_eq (F := ZMod 2) (k := 3) (m := 7)
      (by decide) (by decide) heq hh_monic hh_irred hh_dvd
  have hwt_val : 7 * (Fintype.card (ZMod 2) ^ 3 - Fintype.card (ZMod 2) ^ (3 - 1)) /
      (Fintype.card (ZMod 2) ^ 3 - 1) = 4 := by decide
  have hzero_val : (Fintype.card (ZMod 2) ^ (3 - 1) - 1) * 7 /
      (Fintype.card (ZMod 2) ^ 3 - 1) = 3 := by decide
  refine ⟨h, hh_monic, hh_irred, hh_dvd, hdeg, hfin, hcyc, ?_, fun c hc hc0 ↦ ?_⟩
  · simpa [hwt_val] using hequi
  · simpa [hzero_val] using (hcw c hc hc0).1

/-- Concrete non-equidistant witness over `ZMod 2` at `m = 5`: `Φ_5 = X ^ 4 + X ^ 3 + X ^ 2 + X + 1`
is irreducible of degree `k = 4`, `(2 ^ 4 - 1) / (2 - 1) ≠ 5 / gcd(5, 1)`, and McEliece's
deviation bound has strictly positive right-hand side `(1 - 1/2) * (1 - 5/15) * 4 = 4/3 > 0`. -/
theorem exists_non_equidistant_mceliece_pos_rhs_zmod_two :
    ∃ h : (ZMod 2)[X],
      h.Monic ∧
      Irreducible h ∧
      h ∣ Polynomial.cyclotomic 5 (ZMod 2) ∧
      h.natDegree = 4 ∧
      (0 : ℝ) <
        (1 - 1 / (Fintype.card (ZMod 2) : ℝ)) *
          ((Nat.gcd 5 (Fintype.card (ZMod 2) - 1) : ℝ) / ((Fintype.card (ZMod 2) : ℝ) - 1) -
            (5 : ℝ) / ((Fintype.card (ZMod 2) : ℝ) ^ h.natDegree - 1)) *
          (Fintype.card (ZMod 2) : ℝ) ^ ((h.natDegree : ℝ) / 2) := by
  obtain ⟨h, hh_monic, hh_irred, hh_dvd⟩ :=
    exists_monic_irreducible_dvd_cyclotomic (F := ZMod 2) (m := 5) (by decide)
  have hcop : Nat.Coprime (Fintype.card (ZMod 2)) 5 := by decide
  have hpos : 0 < h.natDegree := hh_irred.natDegree_pos
  have hmod : Fintype.card (ZMod 2) ^ h.natDegree ≡ 1 [MOD 5] :=
    modEq_pow_natDegree_of_irreducible_dvd_cyclotomic (by decide) hcop hh_irred hh_dvd
  have hle : h.natDegree ≤ 4 :=
    natDegree_le_of_modEq_one_of_irreducible_dvd_cyclotomic (by decide) hcop hh_irred hh_dvd
      (by decide : 0 < 4) (by decide)
  have hdeg : h.natDegree = 4 := by
    rw [ZMod.card] at hmod
    have hd_cases : h.natDegree = 1 ∨ h.natDegree = 2 ∨ h.natDegree = 3 ∨ h.natDegree = 4 := by
      omega
    rcases hd_cases with hd | hd | hd | hd
    · exfalso; rw [hd] at hmod; exact absurd hmod (by decide)
    · exfalso; rw [hd] at hmod; exact absurd hmod (by decide)
    · exfalso; rw [hd] at hmod; exact absurd hmod (by decide)
    · exact hd
  refine ⟨h, hh_monic, hh_irred, hh_dvd, hdeg, ?_⟩
  rw [hdeg, ZMod.card]
  norm_num

end ConcreteWitnesses

end TauCeti
