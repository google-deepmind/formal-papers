module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsRealClosed.Real

import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.Algebra.QuadraticAlgebra.Star
import TauCeti.FieldTheory.Galois.Hilbert90
import TauCeti.FieldTheory.RealClosure.AlgebraicClosed
import TauCeti.FieldTheory.RealClosure.QuadraticExtension

/-!
# The Artin–Schreier Finite-Codimension Theorem and Absolute Galois Group of Real Closed Fields

This module formalizes the full characteristic-free 1927 Artin–Schreier finite-codimension theorem
together with the absolute Galois structure of real closed fields:

1. **Separability and Galois property of finite algebraic closures**: if `C` is an algebraically
   closed field of finite dimension over a subfield `R` (with no characteristic assumption on `R`
   or `C`), then `C / R` is separable (`IsAlgClosed.isSeparable_of_finiteDimensional`) and Galois
   (`IsAlgClosed.isGalois_of_finiteDimensional`).
2. **Elimination of odd prime cyclic Galois degrees**: if `[C : F]` is prime with `C` algebraically
   closed, both Artin–Schreier theory in characteristic `p` and Kummer theory via Hilbert's
   Theorem 90 in characteristic different from `p` rule out every odd prime degree, forcing
   `[C : F] = 2`, `IsRealClosed F`, and `CharZero F` (`IsAlgClosed.finrank_eq_two_of_prime`,
   `IsAlgClosed.isRealClosed_of_finrank_prime`, `IsAlgClosed.charZero_of_finrank_prime`).
3. **Artin–Schreier finite-codimension classification and rigidity**: no real closed field has a
   subfield of codimension `2` (`IsRealClosed.finrank_ne_two`), so Cauchy's theorem and Sylow's
   theorem force `[C : R] ∈ {1, 2}` (`IsAlgClosed.finrank_eq_one_or_two`) and establish the
   four-way equivalence (`IsAlgClosed.artin_schreier_tfae`) between `1 < [C : R]`, `[C : R] = 2`,
   `¬ IsAlgClosed R`, and `IsRealClosed R`. In positive characteristic, an algebraically closed
   field has no proper finite-codimension subfield (`IsAlgClosed.finrank_eq_one_of_charP`,
   `IsAlgClosed.isAlgClosed_of_finiteDimensional_of_charP`,
   `IsAlgClosed.eq_top_of_finiteDimensional_of_charP`); likewise, a real closed field has no proper
   finite-codimension subfield (`IsRealClosed.finrank_eq_one_of_finiteDimensional`,
   `IsRealClosed.surjective_algebraMap_of_finiteDimensional`,
   `IsRealClosed.eq_top_of_finiteDimensional`).
4. **Absolute Galois group of real closed fields**: any algebraically closed algebraic extension
   `C` of a real closed field `R` is finite-dimensional of degree `2`, Galois, and has cyclic
   automorphism group of order `2` (`IsRealClosed.finiteDimensional_of_isAlgClosed`,
   `IsRealClosed.finrank_of_isAlgClosed`, `IsRealClosed.isGalois_of_isAlgClosed`,
   `IsRealClosed.card_algEquiv_of_isAlgClosed`, `IsRealClosed.isCyclic_algEquiv_of_isAlgClosed`),
   with explicit conjugation isomorphism `IsRealClosed.quadraticAlgebraAutMulEquiv` identifying
   `Gal(R[i]/R)` with `Multiplicative (ZMod 2)` via `QuadraticAlgebra.starAlgEquiv`.

## Main declarations

- `IsAlgClosed.isSeparable_of_finiteDimensional`, `IsAlgClosed.isGalois_of_finiteDimensional`:
  every finite-dimensional algebraically closed extension `C / R` is separable and Galois.
- `IsAlgClosed.finrank_eq_two_of_prime`, `IsAlgClosed.isRealClosed_of_finrank_prime`,
  `IsAlgClosed.charZero_of_finrank_prime`:
  a prime-degree algebraically closed extension `C / F` has degree `2`, with `F` real closed of
  characteristic zero.
- `IsRealClosed.finrank_ne_two`:
  no real closed field is a degree-`2` extension of a subfield.
- `IsAlgClosed.finrank_eq_one_or_two`, `IsAlgClosed.finrank_eq_two_of_ne_one`,
  `IsAlgClosed.isRealClosed_of_finrank_ne_one`, `IsAlgClosed.charZero_of_finrank_ne_one`,
  `IsAlgClosed.artin_schreier_tfae`:
  the characteristic-free Artin–Schreier finite-codimension theorem and its four-way `List.TFAE`.
- `IsAlgClosed.finrank_eq_one_of_charP`, `IsAlgClosed.isAlgClosed_of_finiteDimensional_of_charP`,
  `IsAlgClosed.eq_top_of_finiteDimensional_of_charP`:
  positive-characteristic finite-codimension rigidity for algebraically closed fields.
- `IsRealClosed.finrank_eq_one_of_finiteDimensional`,
  `IsRealClosed.surjective_algebraMap_of_finiteDimensional`,
  `IsRealClosed.eq_top_of_finiteDimensional`:
  finite-codimension rigidity for real closed fields.
- `IsRealClosed.finiteDimensional_of_isAlgClosed`, `IsRealClosed.finrank_of_isAlgClosed`,
  `IsRealClosed.isGalois_of_isAlgClosed`, `IsRealClosed.card_algEquiv_of_isAlgClosed`,
  `IsRealClosed.isCyclic_algEquiv_of_isAlgClosed`:
  degree and Galois structure of any algebraically closed algebraic extension of a real closed
  field.
- `QuadraticAlgebra.starAlgEquiv_mul_self`,
  `QuadraticAlgebra.algEquiv_eq_one_or_eq_starAlgEquiv`, `QuadraticAlgebra.starAlgEquiv_ne_one`,
  `IsRealClosed.quadraticAlgebraAutMulEquiv`,
  `IsRealClosed.quadraticAlgebraAutMulEquiv_def`,
  `IsRealClosed.quadraticAlgebraAutMulEquiv_apply`,
  `IsRealClosed.quadraticAlgebraAutMulEquiv_starAlgEquiv`,
  `IsRealClosed.quadraticAlgebraAutMulEquiv_symm_apply`,
  `IsRealClosed.quadraticAlgebraAutMulEquiv_symm_ofAdd_one`,
  `IsRealClosed.quadraticAlgebraAutMulEquiv_eq_ofAdd_one_iff`:
  explicit order-`2` Galois group isomorphism `Gal(R[i]/R) ≃* Multiplicative (ZMod 2)`.
- `IsRealClosed.finrank_and_card_algEquiv_complex`,
  `IsAlgClosed.exists_subfield_finrank_eq_two_complex`,
  `IsAlgClosed.not_exists_subfield_finrank_eq_two_zmod`,
  `IsAlgClosed.not_exists_subfield_finrank_eq_two_zmod_two`:
  nontrivial characteristic-zero and separating positive-characteristic witnesses.
-/

@[expose] public section

open Polynomial IntermediateField

/-! ### Separability and Galois property of finite algebraic closures -/

namespace IsAlgClosed

/-- An algebraically closed field cannot be a nontrivial finite purely inseparable extension of a
subfield: repeated `p`-th root extraction in positive characteristic would produce elements of
arbitrarily large minimal-polynomial degree. -/
private lemma surjective_algebraMap_of_isPurelyInseparable {E C : Type*} [Field E] [Field C]
    [Algebra E C] [IsAlgClosed C] [FiniteDimensional E C] [IsPurelyInseparable E C] :
    Function.Surjective (algebraMap E C) := by
  obtain ⟨q, _⟩ := ExpChar.exists E
  rcases expChar_is_prime_or_one E q with hq | rfl
  · by_contra hsurj
    have ⟨x, hx⟩ : ∃ x : C, x ∉ (algebraMap E C).range := by
      simpa [Function.Surjective, eq_comm] using hsurj
    have : ExpChar C q := expChar_of_injective_algebraMap (algebraMap E C).injective q
    obtain ⟨m, b, hminx⟩ := IsPurelyInseparable.minpoly_eq_X_pow_sub_C E q x
    have hm0 : m ≠ 0 := by
      rintro rfl
      have hroot := minpoly.aeval E x
      rw [hminx, pow_zero, pow_one, map_sub, aeval_X, aeval_C, sub_eq_zero] at hroot
      exact hx ⟨b, hroot.symm⟩
    let a : C := x ^ q ^ (m - 1)
    have haq : a ^ q = algebraMap E C b := by
      have hroot := minpoly.aeval E x
      rw [hminx, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at hroot
      calc
        a ^ q = x ^ (q ^ (m - 1) * q) := (pow_mul x _ q).symm
        _ = x ^ q ^ m := by rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm0)]
        _ = algebraMap E C b := hroot
    have ha_notMem : a ∉ (algebraMap E C).range := by
      rintro ⟨a₀, ha₀⟩
      have hkx : aeval x (X ^ q ^ (m - 1) - Polynomial.C a₀ : E[X]) = 0 := by
        rw [map_sub, map_pow, aeval_X, aeval_C, ha₀, sub_self]
      have hdvd := minpoly.dvd E x hkx
      have hmon : (X ^ q ^ (m - 1) - Polynomial.C a₀ : E[X]).Monic :=
        monic_X_pow_sub_C a₀ (pow_ne_zero _ hq.ne_zero)
      have hle := natDegree_le_of_dvd hdvd hmon.ne_zero
      rw [hminx, natDegree_X_pow_sub_C, natDegree_X_pow_sub_C] at hle
      have hlt : q ^ (m - 1) < q ^ m :=
        Nat.pow_lt_pow_right hq.one_lt (Nat.sub_lt (Nat.pos_of_ne_zero hm0) Nat.zero_lt_one)
      exact hlt.not_ge hle
    let k : ℕ := Module.finrank E C + 1
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap E C b) (pow_pos hq.pos k)
    have hzk : z ^ q ^ (k - 1) = a := by
      apply frobenius_inj C q
      simp only [frobenius_def]
      calc
        (z ^ q ^ (k - 1)) ^ q = z ^ (q ^ (k - 1) * q) := (pow_mul z _ q).symm
        _ = z ^ q ^ k := by rw [← pow_succ, Nat.sub_add_cancel (Nat.succ_pos _)]
        _ = algebraMap E C b := hz
        _ = a ^ q := haq.symm
    obtain ⟨s, w, hminz⟩ := IsPurelyInseparable.minpoly_eq_X_pow_sub_C E q z
    have hzs : z ^ q ^ s = algebraMap E C w := by
      have hroot := minpoly.aeval E z
      rwa [hminz, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at hroot
    have hks : k ≤ s := by
      by_contra! hsk
      have hle : s ≤ k - 1 := Nat.le_sub_one_of_lt hsk
      refine ha_notMem ⟨w ^ q ^ (k - 1 - s), ?_⟩
      rw [map_pow, ← hzs, ← pow_mul, ← pow_add, Nat.add_sub_of_le hle, hzk]
    have hdeg_le : (minpoly E z).natDegree ≤ Module.finrank E C := minpoly.natDegree_le z
    rw [hminz, natDegree_X_pow_sub_C] at hdeg_le
    have hpow_le : q ^ k ≤ Module.finrank E C :=
      (Nat.pow_le_pow_right hq.pos hks).trans hdeg_le
    have hlt_pow : Module.finrank E C < q ^ k :=
      (Nat.lt_succ_self _).trans (Nat.lt_pow_self hq.one_lt)
    exact hlt_pow.not_ge hpow_le
  · have : CharZero E := charZero_of_expChar_one' E
    exact IsPurelyInseparable.surjective_algebraMap_of_isSeparable E C

section FiniteAlgClosed

variable {R C : Type*} [Field R] [Field C] [Algebra R C] [IsAlgClosed C] [FiniteDimensional R C]

/-- Every finite-dimensional algebraically closed extension `C / R` is separable, with no
characteristic assumption on `R` or `C`. -/
theorem isSeparable_of_finiteDimensional : Algebra.IsSeparable R C := by
  let E := separableClosure R C
  have : Algebra.IsAlgebraic R C := Algebra.IsAlgebraic.of_finite R C
  have hsurj := surjective_algebraMap_of_isPurelyInseparable (E := E) (C := C)
  have htop : E = ⊤ := top_unique fun x _ ↦ by
    obtain ⟨y, rfl⟩ := hsurj x
    exact y.property
  exact (separableClosure.eq_top_iff R C).mp htop

/-- Every finite-dimensional algebraically closed extension `C / R` is a Galois extension, with no
characteristic assumption on `R` or `C`. -/
theorem isGalois_of_finiteDimensional : IsGalois R C :=
  have : Algebra.IsSeparable R C := isSeparable_of_finiteDimensional
  have : IsAlgClosure R C := { isAlgClosed := ‹_›, isAlgebraic := .of_finite R C }
  { to_isSeparable := ‹_›, to_normal := inferInstance }

end FiniteAlgClosed

/-! ### Elimination of odd prime cyclic Galois degrees -/

private lemma mem_range_algebraMap_of_eq_of_generator {F C : Type*} [Field F] [Field C]
    [Algebra F C] [FiniteDimensional F C] [IsGalois F C] {σ : C ≃ₐ[F] C}
    (hσ : ∀ τ : C ≃ₐ[F] C, τ ∈ Subgroup.zpowers σ) {x : C} (hx : σ x = x) :
    x ∈ (algebraMap F C).range := by
  have hfin : IsOfFinOrder σ := isOfFinOrder_of_finite σ
  have hpow (k : ℕ) : (σ ^ k) x = x := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hx]
  have hmem : x ∈ IntermediateField.fixedField (⊤ : Subgroup (C ≃ₐ[F] C)) := by
    intro ⟨τ, _⟩
    obtain ⟨k, rfl⟩ := hfin.mem_powers_iff_mem_zpowers.2 (hσ τ)
    exact hpow k
  rwa [IsGalois.fixedField_top, IntermediateField.mem_bot] at hmem

private lemma trace_eq_sum_range_zpowers {F C : Type*} [Field F] [Field C] [Algebra F C]
    [FiniteDimensional F C] [IsGalois F C] {σ : C ≃ₐ[F] C}
    (hσ : ∀ τ : C ≃ₐ[F] C, τ ∈ Subgroup.zpowers σ) (y : C) :
    algebraMap F C (Algebra.trace F C y) =
      ∑ k ∈ Finset.range (Module.finrank F C), (σ ^ k) y := by
  classical
  have hfin : IsOfFinOrder σ := isOfFinOrder_of_finite σ
  have hord : orderOf σ = Module.finrank F C := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank]
  rw [trace_eq_sum_automorphisms, ← hord, Finset.sum_range]
  symm
  exact Fintype.sum_equiv ((finEquivZPowers hfin).trans (Equiv.subtypeUnivEquiv hσ)) _ _
    fun j ↦ by simp [finEquivZPowers_apply]

private lemma norm_eq_prod_range_zpowers {F C : Type*} [Field F] [Field C] [Algebra F C]
    [FiniteDimensional F C] [IsGalois F C] {σ : C ≃ₐ[F] C}
    (hσ : ∀ τ : C ≃ₐ[F] C, τ ∈ Subgroup.zpowers σ) (y : C) :
    algebraMap F C (Algebra.norm F y) =
      ∏ k ∈ Finset.range (Module.finrank F C), (σ ^ k) y := by
  classical
  have hfin : IsOfFinOrder σ := isOfFinOrder_of_finite σ
  have hord : orderOf σ = Module.finrank F C := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank]
  rw [Algebra.norm_eq_prod_automorphisms, ← hord, Finset.prod_range]
  symm
  exact Fintype.prod_equiv ((finEquivZPowers hfin).trans (Equiv.subtypeUnivEquiv hσ)) _ _
    fun j ↦ by simp [finEquivZPowers_apply]

/-- No algebraically closed field has a subfield of prime codimension `p` in characteristic `p`. -/
private lemma false_of_finrank_prime_charP {F C : Type*} [Field F] [Field C] [Algebra F C]
    [IsAlgClosed C] [FiniteDimensional F C] [IsGalois F C] {p : ℕ} (hp : p.Prime)
    (hdim : Module.finrank F C = p) [CharP F p] : False := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP C p := charP_of_injective_algebraMap (algebraMap F C).injective p
  have hcard : Nat.card (C ≃ₐ[F] C) = p := by rw [IsGalois.card_aut_eq_finrank, hdim]
  have : IsCyclic (C ≃ₐ[F] C) := isCyclic_of_prime_card hcard
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := C ≃ₐ[F] C)
  obtain ⟨y, hy⟩ := Algebra.trace_surjective F C 1
  have hsum_y : ∑ k ∈ Finset.range p, (σ ^ k) y = 1 := by
    rw [← hdim, ← trace_eq_sum_range_zpowers hσ y, hy, map_one]
  let S : C := ∑ k ∈ Finset.range p, (k : C) * (σ ^ k) y
  have hS : S = σ S + 1 := by
    let f : ℕ → C := fun j ↦ (j : C) * (σ ^ j) y
    have h1 : ∑ j ∈ Finset.range (p + 1), f j = S := by
      rw [Finset.sum_range_succ]
      simp [f, S, CharP.cast_eq_zero]
    have h2 : ∑ j ∈ Finset.range (p + 1), f j = σ S + 1 := by
      rw [Finset.sum_range_succ']
      have hmap : ∑ k ∈ Finset.range p, f (k + 1) =
          σ S + σ (∑ k ∈ Finset.range p, (σ ^ k) y) := by
        simp only [f, S, Nat.cast_add, Nat.cast_one, add_mul, one_mul, Finset.sum_add_distrib,
          map_sum, map_mul, map_natCast, pow_succ']
        rfl
      rw [hmap, hsum_y, map_one]
      simp [f]
    exact h1.symm.trans h2
  let x : C := -S
  have hσx : σ x = x + 1 := by
    simp only [x, map_neg]
    linear_combination hS
  have hfix : σ (x ^ p - x) = x ^ p - x := by
    rw [map_sub, map_pow, hσx, add_pow_char, one_pow]
    ring
  obtain ⟨a₀, ha₀⟩ := mem_range_algebraMap_of_eq_of_generator hσ hfix
  obtain ⟨u, hu⟩ := Algebra.trace_surjective F C a₀
  have hmon : (X ^ p - X - Polynomial.C u : C[X]).Monic := by
    have hlt : (X + Polynomial.C u : C[X]).degree < ↑p := by
      rw [degree_X_add_C]
      exact_mod_cast hp.one_lt
    convert monic_X_pow_sub hlt using 1
    ring
  have hdeg_ne : (X ^ p - X - Polynomial.C u : C[X]).degree ≠ 0 := by
    rw [degree_eq_natDegree hmon.ne_zero, natDegree_sub_C, natDegree_X_pow_sub_X hp.one_lt]
    exact_mod_cast hp.ne_zero
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (X ^ p - X - Polynomial.C u : C[X]) hdeg_ne
  simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hz
  let w : C := algebraMap F C (Algebra.trace F C z)
  have hw : w ^ p - w = x ^ p - x := by
    simp only [w, trace_eq_sum_range_zpowers hσ z, hdim, sum_pow_char]
    rw [← Finset.sum_sub_distrib]
    have hterm : ∑ k ∈ Finset.range p, (((σ ^ k) z) ^ p - (σ ^ k) z) =
        ∑ k ∈ Finset.range p, (σ ^ k) u := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← map_pow, ← map_sub, hz]
    rw [hterm, ← hdim, ← trace_eq_sum_range_zpowers hσ u, hu, ha₀, hdim]
  have hpow_self : (x - w) ^ p = x - w := by
    rw [sub_pow_char]
    linear_combination -hw
  have hbot : x - w ∈ (⊥ : Subfield C) := (Subfield.mem_bot_iff_pow_eq_self C p).mpr hpow_self
  rw [← ZMod.fieldRange_castHom_eq_bot p] at hbot
  obtain ⟨c, hc⟩ := hbot
  have hσ_diff : σ (x - w) = x - w := by
    rw [← hc, ZMod.castHom_apply, ZMod.cast_eq_val, map_natCast]
  have hσ_diff' : σ (x - w) = (x - w) + 1 := by
    simp only [w, map_sub, hσx, AlgEquiv.commutes]
    ring
  have h10 : (1 : C) = 0 := by linear_combination hσ_diff - hσ_diff'
  exact one_ne_zero h10

/-- No algebraically closed field has a subfield of odd prime codimension `p` in characteristic
different from `p`. -/
private lemma false_of_finrank_odd_prime_charNe {F C : Type*} [Field F] [Field C] [Algebra F C]
    [IsAlgClosed C] [FiniteDimensional F C] [IsGalois F C] {p : ℕ} (hp : p.Prime)
    (hodd : Odd p) (hdim : Module.finrank F C = p) (hpF : (p : F) ≠ 0) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hpC : (p : C) ≠ 0 := by
    intro h0
    exact hpF ((algebraMap F C).injective (by simpa using h0))
  have hcard : Nat.card (C ≃ₐ[F] C) = p := by rw [IsGalois.card_aut_eq_finrank, hdim]
  have : IsCyclic (C ≃ₐ[F] C) := isCyclic_of_prime_card hcard
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := C ≃ₐ[F] C)
  let qF : F[X] := ∑ i ∈ Finset.range p, X ^ i
  have hqF_mul : (X - 1) * qF = X ^ p - 1 := by
    rw [mul_comm]
    exact geom_sum_mul X p
  have hqF_ne : qF ≠ 0 := by
    have hmon : (X ^ p - 1 : F[X]).Monic := by
      rw [← C_1]
      exact monic_X_pow_sub_C 1 hp.ne_zero
    exact fun h0 ↦ hmon.ne_zero (by rw [← hqF_mul, h0, mul_zero])
  have hqF_natDeg : qF.natDegree = p - 1 := by
    have hne1 : (X - 1 : F[X]) ≠ 0 := X_sub_C_ne_zero 1
    have hdeg := congrArg Polynomial.natDegree hqF_mul
    have hdeg1 : (X - 1 : F[X]).natDegree = 1 := by compute_degree!
    have hdegp : (X ^ p - 1 : F[X]).natDegree = p := by
      rw [← C_1, natDegree_X_pow_sub_C]
    rw [natDegree_mul hne1 hqF_ne, hdeg1, hdegp] at hdeg
    omega
  have hqF_deg_ne : qF.degree ≠ 0 := by
    have hp2 : 2 < p :=
      lt_of_le_of_ne hp.two_le (by rintro rfl; exact Nat.not_odd_iff.mpr (by decide) hodd)
    exact ne_of_gt (natDegree_pos_iff_degree_pos.mp (by rw [hqF_natDeg]; omega))
  obtain ⟨ζ, hζ_eval⟩ := IsAlgClosed.exists_aeval_eq_zero C qF hqF_deg_ne
  have hζp : ζ ^ p = 1 := by
    have hmul := congrArg (aeval ζ) hqF_mul
    simp only [map_mul, map_sub, map_pow, map_one, aeval_X, hζ_eval, mul_zero] at hmul
    exact sub_eq_zero.mp hmul.symm
  have hζ1 : ζ ≠ 1 := by
    rintro rfl
    simp only [qF, map_sum, map_pow, aeval_X, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_one] at hζ_eval
    exact hpC hζ_eval
  have hζ_prim : IsPrimitiveRoot ζ p := by
    rw [IsPrimitiveRoot.iff hp.pos]
    refine ⟨hζp, fun l hl0 hlp hl1 ↦ ?_⟩
    have hdvd_p : orderOf ζ ∣ p := orderOf_dvd_of_pow_eq_one hζp
    have hdvd_l : orderOf ζ ∣ l := orderOf_dvd_of_pow_eq_one hl1
    rcases hp.eq_one_or_self_of_dvd _ hdvd_p with h1 | hp'
    · exact hζ1 (orderOf_eq_one_iff.mp h1)
    · rw [hp'] at hdvd_l
      exact hlp.not_ge (Nat.le_of_dvd hl0 hdvd_l)
  have hζ_mem : ζ ∈ (algebraMap F C).range := by
    have hdvd := minpoly.dvd F ζ hζ_eval
    have hle := (natDegree_le_of_dvd hdvd hqF_ne).trans_eq hqF_natDeg
    have hint : IsIntegral F ζ := Algebra.IsIntegral.isIntegral ζ
    have hdvd_dim : (minpoly F ζ).natDegree ∣ p := by
      rw [← hdim, ← IntermediateField.adjoin.finrank hint]
      exact ⟨Module.finrank F⟮ζ⟯ C, (Module.finrank_mul_finrank F F⟮ζ⟯ C).symm⟩
    rcases hp.eq_one_or_self_of_dvd _ hdvd_dim with hdeg1 | hdegp
    · exact minpoly.mem_range_of_degree_eq_one F ζ
        ((degree_eq_iff_natDegree_eq_of_pos Nat.zero_lt_one).mpr hdeg1)
    · rw [hdegp] at hle
      have := hp.pos
      omega
  obtain ⟨ζ₀, hζ₀⟩ := hζ_mem
  have hζ₀_pow : ζ₀ ^ p = 1 :=
    (algebraMap F C).injective (by rw [map_pow, hζ₀, hζp, map_one])
  have hnorm_ζ : Algebra.norm F ζ = 1 := by
    rw [← hζ₀, Algebra.norm_algebraMap, hdim, hζ₀_pow]
  let ζu : Cˣ := Units.mk0 ζ (hζ_prim.ne_zero hp.ne_zero)
  obtain ⟨xu, hxu⟩ := (TauCeti.exists_smul_div_eq_iff_norm_eq_one hσ (x := ζu)).mpr hnorm_ζ
  let x : C := xu
  have hx0 : x ≠ 0 := xu.ne_zero
  have hσx : σ x = ζ * x := by
    have hval := congrArg Units.val hxu
    simp only [AlgEquiv.smul_units_def, Units.val_div_eq_div_val, Units.coe_map,
      MonoidHom.coe_ofClass, ζu, Units.val_mk0] at hval
    exact (div_eq_iff hx0).mp hval
  have hx_notMem : x ∉ (algebraMap F C).range := by
    rintro ⟨x₀, hx₀⟩
    rw [← hx₀, AlgEquiv.commutes] at hσx
    exact hζ1 (mul_right_cancel₀ (hx₀ ▸ hx0) (by simpa using hσx.symm))
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x hp.pos
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hx0 (by simpa [hp.ne_zero] using hy.symm)
  let w : C := algebraMap F C (Algebra.norm F y)
  have hw0 : w ≠ 0 := by
    simp [w, Algebra.norm_ne_zero_iff.mpr hy0]
  have hσ_pow (k : ℕ) : (σ ^ k) x = ζ ^ k * x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, hσx, ← hζ₀, map_pow, AlgEquiv.commutes]
      simp only [hζ₀, pow_succ]
      ring
  have hwp : w ^ p = x ^ p := by
    calc
      w ^ p = algebraMap F C ((Algebra.norm F y) ^ p) := (map_pow _ _ _).symm
      _ = algebraMap F C (Algebra.norm F (y ^ p)) := by rw [← map_pow]
      _ = algebraMap F C (Algebra.norm F x) := by rw [hy]
      _ = ∏ k ∈ Finset.range p, (σ ^ k) x := by rw [norm_eq_prod_range_zpowers hσ x, hdim]
      _ = ∏ k ∈ Finset.range p, (ζ ^ k * x) := Finset.prod_congr rfl fun k _ ↦ hσ_pow k
      _ = (∏ k ∈ Finset.range p, ζ ^ k) * x ^ p := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      _ = ζ ^ (∑ k ∈ Finset.range p, k) * x ^ p := by rw [Finset.prod_pow_eq_pow_sum]
      _ = x ^ p := by
        obtain ⟨m, hm⟩ : Even (p - 1) := Nat.Odd.sub_odd hodd odd_one
        have hsum : ∑ k ∈ Finset.range p, k = p * m := by
          rw [Finset.sum_range_id, hm, ← two_mul, ← mul_assoc, mul_comm p 2, mul_assoc,
            Nat.mul_div_right _ two_pos]
        rw [hsum, pow_mul, hζp, one_pow, one_mul]
  have hdiv_pow : (x / w) ^ p = 1 := by
    rw [div_pow, ← hwp, div_self (pow_ne_zero p hw0)]
  obtain ⟨i, _, hi⟩ := hζ_prim.eq_pow_of_pow_eq_one hdiv_pow
  refine hx_notMem ⟨ζ₀ ^ i * Algebra.norm F y, ?_⟩
  rw [map_mul, map_pow, hζ₀, hi]
  exact div_mul_cancel₀ x hw0

section PrimeDegree

variable {F C : Type*} [Field F] [Field C] [Algebra F C] [IsAlgClosed C] [FiniteDimensional F C]

/-- If an algebraically closed field `C` has prime degree over a subfield `F`, then that prime
degree must be `2`. -/
theorem finrank_eq_two_of_prime (hp : (Module.finrank F C).Prime) :
    Module.finrank F C = 2 := by
  have : IsGalois F C := isGalois_of_finiteDimensional
  rcases hp.eq_two_or_odd' with h2 | hodd
  · exact h2
  · by_cases hpF : ((Module.finrank F C : ℕ) : F) = 0
    · have hchar_dvd : ringChar F ∣ Module.finrank F C :=
        (CharP.cast_eq_zero_iff F _ _).mp hpF
      rcases hp.eq_one_or_self_of_dvd _ hchar_dvd with h1 | hchar
      · exact (CharP.char_ne_one F (ringChar F) h1).elim
      · have : CharP F (Module.finrank F C) := hchar ▸ ringChar.charP F
        exact (false_of_finrank_prime_charP hp rfl).elim
    · exact (false_of_finrank_odd_prime_charNe hp hodd rfl hpF).elim

/-- If an algebraically closed field `C` has prime degree over a subfield `F`, then `F` is real
closed. -/
theorem isRealClosed_of_finrank_prime (hp : (Module.finrank F C).Prime) : IsRealClosed F := by
  have : Algebra.IsQuadraticExtension F C := ⟨finrank_eq_two_of_prime hp⟩
  exact TauCeti.RealClosure.isRealClosed_of_isAlgClosed_of_isQuadraticExtension (R := F) (K := C)

/-- If an algebraically closed field `C` has prime degree over a subfield `F`, then `F` has
characteristic zero. -/
theorem charZero_of_finrank_prime (hp : (Module.finrank F C).Prime) : CharZero F := by
  have := isRealClosed_of_finrank_prime hp
  infer_instance

end PrimeDegree

end IsAlgClosed

/-! ### Full Artin–Schreier finite-codimension theorem and rigidity corollaries -/

namespace IsRealClosed

/-- No real closed field `F` is a degree-`2` extension of any field `E`. -/
theorem finrank_ne_two {E F : Type*} [Field E] [Field F] [Algebra E F] [IsRealClosed F] :
    Module.finrank E F ≠ 2 := by
  intro h2
  have : CharZero E := ⟨fun m n h ↦
    Nat.cast_injective (R := F) (by simpa using congrArg (algebraMap E F) h)⟩
  have : Algebra.IsQuadraticExtension E F := ⟨h2⟩
  obtain ⟨a, b, ⟨e⟩⟩ :=
    Algebra.IsQuadraticExtension.exists_algEquiv_quadraticAlgebra (R := E) (A := F)
  let τ : F ≃ₐ[E] F := (e.trans QuadraticAlgebra.starAlgEquiv).trans e.symm
  let z : QuadraticAlgebra E a b := ⟨-b, 2⟩
  have hz0 : z ≠ 0 := by
    intro h0
    exact two_ne_zero (congrArg QuadraticAlgebra.im h0)
  have hstar_z : star z = -z := by
    apply QuadraticAlgebra.ext
    · simp only [z, QuadraticAlgebra.re_star, QuadraticAlgebra.re_neg]
      ring
    · simp [z]
  let α : F := e.symm z
  have hα0 : α ≠ 0 := by simpa [α] using hz0
  have hτα : τ α = -α := by
    simp [τ, α, hstar_z]
  have ⟨u, hu⟩ : IsSquare α := by
    rcases IsRealClosed.isSquare_or_isSquare_neg α with hsq | ⟨v, hv⟩
    · exact hsq
    · refine ⟨τ v, ?_⟩
      have h1 : τ (-α) = τ (v * v) := congrArg τ hv
      rw [map_neg, hτα, neg_neg, map_mul] at h1
      exact h1
  have ⟨v, hv⟩ : IsSquare (-α) := ⟨τ u, by rw [← hτα, hu, map_mul]⟩
  have hneg1 : IsSquare (-1 : F) := by
    refine ⟨v / u, ?_⟩
    rw [div_mul_div_comm, ← hv, ← hu, neg_div_self hα0]
  exact (Fact.out : ¬ IsSquare (-1 : F)) hneg1

end IsRealClosed

namespace IsAlgClosed

section ArtinSchreierCodim

variable {R C : Type*} [Field R] [Field C] [Algebra R C] [IsAlgClosed C] [FiniteDimensional R C]

/-- **Artin–Schreier Finite-Codimension Theorem (degree dichotomy).** If `C` is algebraically
closed and finite-dimensional over a field `R` (with no characteristic assumption on `R` or `C`),
then `[C : R] = 1` or `[C : R] = 2`. -/
theorem finrank_eq_one_or_two : Module.finrank R C = 1 ∨ Module.finrank R C = 2 := by
  have : IsGalois R C := isGalois_of_finiteDimensional
  have hcard_eq : Nat.card (C ≃ₐ[R] C) = Module.finrank R C := IsGalois.card_aut_eq_finrank R C
  have hpos : 0 < Nat.card (C ≃ₐ[R] C) := hcard_eq.symm ▸ Module.finrank_pos
  have : Finite (C ≃ₐ[R] C) := (Nat.card_pos_iff.mp hpos).2
  have h2grp : IsPGroup 2 (C ≃ₐ[R] C) := by
    rw [isPGroup_iff_card_dvd_pow, Nat.exists_dvd_pow_iff hpos.ne' two_ne_zero]
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ Nat.card (C ≃ₐ[R] C) := Nat.dvd_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hp_prime⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hdvd
    let H : Subgroup (C ≃ₐ[R] C) := Subgroup.zpowers g
    have hH : Module.finrank (IntermediateField.fixedField H) C = p := by
      rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, hg]
    have hp2 := finrank_eq_two_of_prime (F := IntermediateField.fixedField H) (C := C)
      (hH.symm ▸ hp_prime)
    rw [hH.symm.trans hp2]
    exact Nat.Prime.mem_primeFactors' Nat.prime_two dvd_rfl
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := h2grp.exists_card_dvd_pow
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hn
  rcases k with _ | _ | k
  · exact Or.inl (by rw [← hcard_eq, hk, pow_zero])
  · exact Or.inr (by rw [← hcard_eq, hk, pow_one])
  · exfalso
    have hdvd4 : 2 ^ 2 ∣ Nat.card (C ≃ₐ[R] C) := hk ▸ Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := C ≃ₐ[R] C) 2 hdvd4
    obtain ⟨N, hN, hNH⟩ := Sylow.exists_subgroup_card_pow_prime_le Nat.prime_two H
      (n := 1) (by rw [hH]; decide)
    let E := IntermediateField.fixedField H
    let F := IntermediateField.fixedField N
    have hEF : E ≤ F := IntermediateField.fixedField_antitone hNH
    let : Algebra E F := (IntermediateField.inclusion hEF).toAlgebra
    have : IsScalarTower E F C := IsScalarTower.of_algebraMap_eq' rfl
    have hFC : Module.finrank F C = 2 := by
      rw [IntermediateField.finrank_fixedField_eq_card, hN, pow_one]
    have hEC : Module.finrank E C = 4 := by
      rw [IntermediateField.finrank_fixedField_eq_card, hH]
      norm_num
    have hEF_dim : Module.finrank E F = 2 := by
      have hmul := Module.finrank_mul_finrank E F C
      rw [hFC, hEC] at hmul
      omega
    have : Algebra.IsQuadraticExtension F C := ⟨hFC⟩
    have : IsRealClosed F :=
      TauCeti.RealClosure.isRealClosed_of_isAlgClosed_of_isQuadraticExtension (R := F) (K := C)
    exact IsRealClosed.finrank_ne_two hEF_dim

/-- If an algebraically closed field `C` is a nontrivial finite extension of `R`, then
`[C : R] = 2`. -/
theorem finrank_eq_two_of_ne_one (h : Module.finrank R C ≠ 1) : Module.finrank R C = 2 :=
  (finrank_eq_one_or_two (R := R) (C := C)).resolve_left h

/-- If an algebraically closed field `C` is a nontrivial finite extension of `R`, then `R` is real
closed. -/
theorem isRealClosed_of_finrank_ne_one (h : Module.finrank R C ≠ 1) : IsRealClosed R := by
  have : Algebra.IsQuadraticExtension R C := ⟨finrank_eq_two_of_ne_one h⟩
  exact TauCeti.RealClosure.isRealClosed_of_isAlgClosed_of_isQuadraticExtension (R := R) (K := C)

/-- If an algebraically closed field `C` is a nontrivial finite extension of `R`, then `R` has
characteristic zero. -/
theorem charZero_of_finrank_ne_one (h : Module.finrank R C ≠ 1) : CharZero R := by
  have := isRealClosed_of_finrank_ne_one h
  infer_instance

end ArtinSchreierCodim

private lemma isAlgClosed_of_finrank_eq_one {R C : Type*} [Field R] [Field C] [Algebra R C]
    [IsAlgClosed C] (h1 : Module.finrank R C = 1) : IsAlgClosed R := by
  have hsurj := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h1).2
  refine IsAlgClosed.of_exists_root R fun p _ hp ↦ ?_
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_aeval_eq_zero C p (ne_of_gt hp.degree_pos)
  obtain ⟨x, rfl⟩ := hsurj y
  exact ⟨x, (algebraMap R C).injective (by simpa [aeval_algebraMap_apply] using hy)⟩

/-- **Artin–Schreier Finite-Codimension Theorem (`List.TFAE`).** For any field `R` and any
finite-dimensional algebraically closed extension `C / R` (without characteristic assumptions),
the following are equivalent:
1. `1 < Module.finrank R C`;
2. `Module.finrank R C = 2`;
3. `¬ IsAlgClosed R`;
4. `IsRealClosed R`. -/
theorem artin_schreier_tfae (R C : Type*) [Field R] [Field C] [Algebra R C] [IsAlgClosed C]
    [FiniteDimensional R C] :
    List.TFAE [
      1 < Module.finrank R C,
      Module.finrank R C = 2,
      ¬ IsAlgClosed R,
      IsRealClosed R ] := by
  tfae_have 1 → 2 := fun h ↦ finrank_eq_two_of_ne_one h.ne'
  tfae_have 2 → 4 := fun h ↦ isRealClosed_of_finrank_ne_one (C := C) (by omega)
  tfae_have 4 → 3 := by
    intro _ h3
    exact (Fact.out : ¬ IsSquare (-1 : R)) (@IsAlgClosed.isSquare R _ h3 (-1))
  tfae_have 3 → 1 := fun hnot ↦ by
    have hpos : 0 < Module.finrank R C := Module.finrank_pos
    by_contra! hle
    exact hnot (isAlgClosed_of_finrank_eq_one (C := C) (by omega))
  tfae_finish

/-- In positive characteristic `p ≠ 0`, any finite-dimensional algebraically closed extension
`C / R` has degree `1`. -/
theorem finrank_eq_one_of_charP {R C : Type*} [Field R] [Field C] [Algebra R C] [IsAlgClosed C]
    [FiniteDimensional R C] {p : ℕ} [CharP C p] (hp : p ≠ 0) : Module.finrank R C = 1 := by
  by_contra hne
  have : CharZero R := charZero_of_finrank_ne_one hne
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap R C).injective
  exact hp (CharP.eq C ‹CharP C p› (CharP.ofCharZero C))

/-- In positive characteristic `p ≠ 0`, any base field `R` of a finite-dimensional algebraically
closed field `C` is already algebraically closed. -/
theorem isAlgClosed_of_finiteDimensional_of_charP {R C : Type*} [Field R] [Field C] [Algebra R C]
    [IsAlgClosed C] [FiniteDimensional R C] {p : ℕ} [CharP C p] (hp : p ≠ 0) : IsAlgClosed R :=
  isAlgClosed_of_finrank_eq_one (finrank_eq_one_of_charP (R := R) (C := C) hp)

/-- In positive characteristic `p ≠ 0`, an algebraically closed field `C` has no proper subfield
over which `C` is finite-dimensional. -/
theorem eq_top_of_finiteDimensional_of_charP {C : Type*} [Field C] [IsAlgClosed C] {p : ℕ}
    [CharP C p] (hp : p ≠ 0) (K : Subfield C) [FiniteDimensional K C] : K = ⊤ := by
  have h1 : Module.finrank K C = 1 := finrank_eq_one_of_charP hp
  have hsurj := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h1).2
  exact top_unique fun x _ ↦ by
    obtain ⟨y, rfl⟩ := hsurj x
    exact y.property

end IsAlgClosed

namespace IsRealClosed

section RealClosedRigidity

variable {E F : Type*} [Field E] [Field F] [Algebra E F] [IsRealClosed F] [FiniteDimensional E F]

/-- Every finite-dimensional real closed extension `F / E` is trivial (`[F : E] = 1`): adjoining
`√-1` to `F` produces an algebraically closed extension of `E` of degree `2 * [F : E] ≤ 2`. -/
theorem finrank_eq_one_of_finiteDimensional : Module.finrank E F = 1 := by
  open scoped TauCeti.RealClosure in
  let C := QuadraticAlgebra F (-1) 0
  have hFC : Module.finrank F C = 2 := QuadraticAlgebra.finrank_eq_two (-1 : F) 0
  have : FiniteDimensional F C := Module.finite_of_finrank_eq_succ hFC
  have : FiniteDimensional E C := FiniteDimensional.trans E F C
  have hmul : Module.finrank E F * 2 = Module.finrank E C := by
    rw [← hFC, Module.finrank_mul_finrank E F C]
  have hEC : Module.finrank E C = 2 :=
    IsAlgClosed.finrank_eq_two_of_ne_one (by omega)
  omega

/-- If a real closed field `F` is finite-dimensional over a field `E`, then `algebraMap E F` is
surjective. -/
theorem surjective_algebraMap_of_finiteDimensional : Function.Surjective (algebraMap E F) :=
  (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp finrank_eq_one_of_finiteDimensional).2

end RealClosedRigidity

/-- A real closed field `F` has no proper subfield `K` over which `F` is finite-dimensional. -/
theorem eq_top_of_finiteDimensional {F : Type*} [Field F] [IsRealClosed F] (K : Subfield F)
    [FiniteDimensional K F] : K = ⊤ :=
  top_unique fun x _ ↦ by
    obtain ⟨y, rfl⟩ := surjective_algebraMap_of_finiteDimensional (E := K) (F := F) x
    exact y.property

end IsRealClosed

/-! ### Conjugation on quadratic algebras and the Galois group of real closed fields -/

namespace QuadraticAlgebra

section CommRing

variable {R : Type*} [CommRing R] {a b : R}

/-- The bundled quadratic conjugation `starAlgEquiv` has order dividing `2` in the automorphism
group of `QuadraticAlgebra R a b`. -/
@[simp, grind =]
theorem starAlgEquiv_mul_self :
    (starAlgEquiv : QuadraticAlgebra R a b ≃ₐ[R] _) * starAlgEquiv = 1 := by
  apply AlgEquiv.ext
  intro z
  simp

end CommRing

section NeZeroTwo

variable {R : Type*} [CommRing R] [NeZero (2 : R)] {a : R}

/-- Over any commutative ring with `2 ≠ 0`, the quadratic conjugation `starAlgEquiv` on
`QuadraticAlgebra R a 0` is nontrivial. -/
theorem starAlgEquiv_ne_one : (starAlgEquiv : QuadraticAlgebra R a 0 ≃ₐ[R] _) ≠ 1 := by
  intro h
  have him := congrArg (fun σ : QuadraticAlgebra R a 0 ≃ₐ[R] _ ↦ (σ omega).im) h
  simp only [starAlgEquiv_apply, im_star, im_omega, AlgEquiv.one_apply] at him
  exact NeZero.ne (2 : R) (by linear_combination -him)

end NeZeroTwo

section Field

variable {K : Type*} [Field K] {r : K} [Fact (¬ IsSquare r)]

/-- Every `K`-algebra automorphism of the quadratic extension `QuadraticAlgebra K r 0` (`r` not a
square in `K`) is either the identity or `starAlgEquiv`. -/
theorem algEquiv_eq_one_or_eq_starAlgEquiv
    (σ : QuadraticAlgebra K r 0 ≃ₐ[K] QuadraticAlgebra K r 0) :
    σ = 1 ∨ σ = starAlgEquiv := by
  rcases AlgHom.eq_id_or_eq_starAlgEquiv σ.toAlgHom with h | h
  · exact Or.inl (AlgEquiv.coe_toAlgHom_injective h)
  · exact Or.inr (AlgEquiv.coe_toAlgHom_injective h)

end Field

end QuadraticAlgebra

namespace IsRealClosed

section AlgClosure

open scoped TauCeti.RealClosure

variable {R C : Type*} [Field R] [IsRealClosed R] [Field C] [Algebra R C]
  [Algebra.IsAlgebraic R C] [IsAlgClosed C]

/-- Internal `R`-algebra equivalence identifying `QuadraticAlgebra R (-1) 0` with any algebraically
closed algebraic extension `C / R`. -/
private noncomputable def quadraticAlgebraEquiv : QuadraticAlgebra R (-1) 0 ≃ₐ[R] C :=
  have : FiniteDimensional R (QuadraticAlgebra R (-1) 0) :=
    Module.finite_of_finrank_eq_succ (QuadraticAlgebra.finrank_eq_two (-1 : R) 0)
  have : IsAlgClosure R (QuadraticAlgebra R (-1) 0) :=
    { isAlgClosed := inferInstance, isAlgebraic := .of_finite _ _ }
  have : IsAlgClosure R C := { isAlgClosed := ‹_›, isAlgebraic := ‹_› }
  IsAlgClosure.equiv R (QuadraticAlgebra R (-1) 0) C

/-- Any algebraically closed algebraic extension `C` of a real closed field `R` is
finite-dimensional over `R`. -/
theorem finiteDimensional_of_isAlgClosed : FiniteDimensional R C :=
  Module.Finite.equiv (quadraticAlgebraEquiv (R := R) (C := C)).toLinearEquiv

/-- Any algebraically closed algebraic extension `C` of a real closed field `R` has degree `2`
over `R`. -/
theorem finrank_of_isAlgClosed : Module.finrank R C = 2 :=
  (quadraticAlgebraEquiv (R := R) (C := C)).toLinearEquiv.finrank_eq.symm.trans
    (QuadraticAlgebra.finrank_eq_two (-1 : R) 0)

/-- Any algebraically closed algebraic extension `C` of a real closed field `R` is Galois over
`R`. -/
theorem isGalois_of_isAlgClosed : IsGalois R C := by
  have := finiteDimensional_of_isAlgClosed (R := R) (C := C)
  exact IsAlgClosed.isGalois_of_finiteDimensional

/-- The Galois group `C ≃ₐ[R] C` of any algebraically closed algebraic extension `C` of a real
closed field `R` has cardinality `2`. -/
theorem card_algEquiv_of_isAlgClosed : Nat.card (C ≃ₐ[R] C) = 2 := by
  have := finiteDimensional_of_isAlgClosed (R := R) (C := C)
  have := isGalois_of_isAlgClosed (R := R) (C := C)
  rw [IsGalois.card_aut_eq_finrank, finrank_of_isAlgClosed]

/-- The Galois group `C ≃ₐ[R] C` of any algebraically closed algebraic extension `C` of a real
closed field `R` is cyclic. -/
theorem isCyclic_algEquiv_of_isAlgClosed : IsCyclic (C ≃ₐ[R] C) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  isCyclic_of_prime_card (card_algEquiv_of_isAlgClosed (R := R) (C := C))

end AlgClosure

section ExplicitQuadraticAut

/-- Explicit multiplicative group isomorphism identifying the `R`-automorphism group of the
complexification `QuadraticAlgebra R (-1) 0` of a real closed field `R` with
`Multiplicative (ZMod 2)`, sending `1` to `1` and `QuadraticAlgebra.starAlgEquiv` to
`Multiplicative.ofAdd 1`. -/
noncomputable def quadraticAlgebraAutMulEquiv (R : Type*) [Field R] [IsRealClosed R] :
    (QuadraticAlgebra R (-1) 0 ≃ₐ[R] QuadraticAlgebra R (-1) 0) ≃* Multiplicative (ZMod 2) where
  toFun σ := @ite _ (σ = 1) (Classical.propDecidable _) 1 (Multiplicative.ofAdd 1)
  invFun c := if c = 1 then 1 else QuadraticAlgebra.starAlgEquiv
  left_inv σ := by
    rcases QuadraticAlgebra.algEquiv_eq_one_or_eq_starAlgEquiv σ with rfl | rfl
    · simp
    · simp [QuadraticAlgebra.starAlgEquiv_ne_one]
  right_inv c := by
    rcases (by decide : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1) c with
      rfl | rfl
    · simp
    · simp [show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide,
        QuadraticAlgebra.starAlgEquiv_ne_one]
  map_mul' σ τ := by
    rcases QuadraticAlgebra.algEquiv_eq_one_or_eq_starAlgEquiv σ with rfl | rfl <;>
      rcases QuadraticAlgebra.algEquiv_eq_one_or_eq_starAlgEquiv τ with rfl | rfl
    · simp
    · simp [QuadraticAlgebra.starAlgEquiv_ne_one]
    · simp [QuadraticAlgebra.starAlgEquiv_ne_one]
    · simp only [QuadraticAlgebra.starAlgEquiv_ne_one, ↓reduceIte,
        QuadraticAlgebra.starAlgEquiv_mul_self, ← ofAdd_add]
      rfl

/-- Definitional formula for `IsRealClosed.quadraticAlgebraAutMulEquiv`. -/
theorem quadraticAlgebraAutMulEquiv_def (R : Type*) [Field R] [IsRealClosed R]
    (σ : QuadraticAlgebra R (-1) 0 ≃ₐ[R] QuadraticAlgebra R (-1) 0) :
    quadraticAlgebraAutMulEquiv R σ =
      @ite _ (σ = 1) (Classical.propDecidable _) 1 (Multiplicative.ofAdd 1) :=
  rfl

/-- Explicit forward formula for `IsRealClosed.quadraticAlgebraAutMulEquiv` under any `Decidable`
instance on `σ = 1`. -/
theorem quadraticAlgebraAutMulEquiv_apply {R : Type*} [Field R] [IsRealClosed R]
    (σ : QuadraticAlgebra R (-1) 0 ≃ₐ[R] QuadraticAlgebra R (-1) 0) [Decidable (σ = 1)] :
    quadraticAlgebraAutMulEquiv R σ = if σ = 1 then 1 else Multiplicative.ofAdd 1 := by
  rw [quadraticAlgebraAutMulEquiv_def]
  congr

/-- Explicit inverse formula for `IsRealClosed.quadraticAlgebraAutMulEquiv`. -/
theorem quadraticAlgebraAutMulEquiv_symm_apply {R : Type*} [Field R] [IsRealClosed R]
    (c : Multiplicative (ZMod 2)) :
    (quadraticAlgebraAutMulEquiv R).symm c =
      if c = 1 then 1 else QuadraticAlgebra.starAlgEquiv :=
  rfl

/-- The inverse of `IsRealClosed.quadraticAlgebraAutMulEquiv` maps the nontrivial element
`Multiplicative.ofAdd 1` to conjugation `QuadraticAlgebra.starAlgEquiv`. -/
@[simp, grind =]
theorem quadraticAlgebraAutMulEquiv_symm_ofAdd_one (R : Type*) [Field R] [IsRealClosed R] :
    (quadraticAlgebraAutMulEquiv R).symm (Multiplicative.ofAdd 1) =
      QuadraticAlgebra.starAlgEquiv := by
  have hne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  simp [quadraticAlgebraAutMulEquiv_symm_apply, hne]

/-- `IsRealClosed.quadraticAlgebraAutMulEquiv` maps conjugation `QuadraticAlgebra.starAlgEquiv` to
the generator `Multiplicative.ofAdd 1` of `Multiplicative (ZMod 2)`. -/
@[simp, grind =]
theorem quadraticAlgebraAutMulEquiv_starAlgEquiv (R : Type*) [Field R] [IsRealClosed R] :
    quadraticAlgebraAutMulEquiv R QuadraticAlgebra.starAlgEquiv = Multiplicative.ofAdd 1 := by
  rw [← quadraticAlgebraAutMulEquiv_symm_ofAdd_one R, MulEquiv.apply_symm_apply]

/-- An automorphism of `QuadraticAlgebra R (-1) 0` maps to `Multiplicative.ofAdd 1` under
`IsRealClosed.quadraticAlgebraAutMulEquiv` if and only if it is `QuadraticAlgebra.starAlgEquiv`. -/
@[simp, grind =]
theorem quadraticAlgebraAutMulEquiv_eq_ofAdd_one_iff {R : Type*} [Field R] [IsRealClosed R]
    (σ : QuadraticAlgebra R (-1) 0 ≃ₐ[R] QuadraticAlgebra R (-1) 0) :
    quadraticAlgebraAutMulEquiv R σ = Multiplicative.ofAdd 1 ↔
      σ = QuadraticAlgebra.starAlgEquiv := by
  rw [← (quadraticAlgebraAutMulEquiv R).eq_symm_apply, quadraticAlgebraAutMulEquiv_symm_ofAdd_one]

end ExplicitQuadraticAut

/-! ### Non-vacuity and separating witnesses -/

/-- Characteristic-zero non-vacuity witness on `ℂ / ℝ`: `[ℂ : ℝ] = 2`, `ℝ` is real closed,
`ℂ / ℝ` is Galois, and `#Gal(ℂ/ℝ) = 2`. -/
theorem finrank_and_card_algEquiv_complex :
    Module.finrank ℝ ℂ = 2 ∧ IsRealClosed ℝ ∧ IsGalois ℝ ℂ ∧ Nat.card (ℂ ≃ₐ[ℝ] ℂ) = 2 := by
  have hdim : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have : Algebra.IsAlgebraic ℝ ℂ := Algebra.IsAlgebraic.of_finite ℝ ℂ
  exact ⟨hdim, inferInstance, isGalois_of_isAlgClosed, card_algEquiv_of_isAlgClosed⟩

end IsRealClosed

namespace IsAlgClosed

/-- Characteristic-zero subfield witness: `ℂ` contains a subfield `K` (the image of `ℝ`) of
codimension `2` which is real closed. -/
theorem exists_subfield_finrank_eq_two_complex :
    ∃ K : Subfield ℂ, Module.finrank K ℂ = 2 ∧ IsRealClosed K := by
  let L : IntermediateField ℝ ℂ := ⊥
  have hL : Module.finrank L.toSubfield ℂ = 2 := by
    have hmul := Module.finrank_mul_finrank ℝ L ℂ
    rw [IntermediateField.finrank_bot, one_mul, Complex.finrank_real_complex] at hmul
    exact hmul
  have : FiniteDimensional L.toSubfield ℂ := Module.finite_of_finrank_eq_succ hL
  exact ⟨L.toSubfield, hL, isRealClosed_of_finrank_ne_one (C := ℂ) (by omega)⟩

/-- Separating positive-characteristic witness: for every prime `p`, unlike `ℂ`, the algebraically
closed field `AlgebraicClosure (ZMod p)` admits no subfield of codimension `2`. -/
theorem not_exists_subfield_finrank_eq_two_zmod (p : ℕ) [hp : Fact p.Prime] :
    ¬ ∃ K : Subfield (AlgebraicClosure (ZMod p)),
      Module.finrank K (AlgebraicClosure (ZMod p)) = 2 := by
  rintro ⟨K, hK⟩
  have : FiniteDimensional K (AlgebraicClosure (ZMod p)) := Module.finite_of_finrank_eq_succ hK
  have : CharP (AlgebraicClosure (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective p
  have h1 := finrank_eq_one_of_charP (R := K) (C := AlgebraicClosure (ZMod p)) hp.out.ne_zero
  omega

/-- Separating characteristic-two witness: unlike `ℂ`, the algebraically closed field
`AlgebraicClosure (ZMod 2)` admits no subfield of codimension `2`. -/
theorem not_exists_subfield_finrank_eq_two_zmod_two :
    ¬ ∃ K : Subfield (AlgebraicClosure (ZMod 2)),
      Module.finrank K (AlgebraicClosure (ZMod 2)) = 2 :=
  not_exists_subfield_finrank_eq_two_zmod 2

end IsAlgClosed
