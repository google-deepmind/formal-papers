module

public import PaperLib.FieldTheory.Finite.FrobeniusOrder.Structure
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import PaperLib.FieldTheory.Finite.CyclotomicFactorization
import PaperLib.FieldTheory.Finite.PrimitiveNormalAsymptotics
import PaperLib.FieldTheory.Finite.PrimitiveNormalWitnesses
import PaperLib.FieldTheory.Finite.SmallFieldSieve
import PaperLib.FieldTheory.Finite.FrobeniusOrder.Counting
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# The Primitive Normal Basis Theorem over Finite Fields

This module establishes the dictionary between multiplicatively primitive / additively normal
elements and `PaperLib.FiniteField.IsMFree` / `PaperLib.FiniteField.IsGFree` over finite fields,
proves the degree-$1$ base case, proves the full Primitive Normal Basis Theorem of
Lenstra--Schoof (1987) and Cohen--Huczynska (2003) unconditionally under standard Lean axioms, and
records explicit $\mathbb{F}_4 / \mathbb{F}_2$ witnesses and separation / field-hypothesis
sharpness counterexamples:

1. **Characterizations (`PaperLib.FiniteField.isPrimitiveRoot_card_sub_one_iff_isMFree`,
   `PaperLib.FiniteField.isGFree_X_pow_finrank_sub_one_iff_isNormalElement`)**: over any finite
   field extension $E / F$, an element $\alpha \in E$ is primitive ($\mathrm{IsPrimitiveRoot}\,
   \alpha\,(|E| - 1)$) if and only if it is multiplicatively $(|E| - 1)$-free, and normal over $F$
   ($\mathrm{IsNormalElement}\,F\,\alpha$) if and only if it is additively
   $(X^{[E : F]} - 1)$-free over $F$.
2. **Degree-$1$ base case
   (`PaperLib.FiniteField.exists_isPrimitiveRoot_and_isNormalElement_of_finrank_eq_one`)**:
   direct proof via a cyclic generator of $E^\times$ when $[E : F] = 1$.
3. **Primitive Normal Basis Theorem
   (`PaperLib.FiniteField.exists_isPrimitiveRoot_and_isNormalElement`,
   `PaperLib.FiniteField.exists_isMFree_and_isGFree`)**: every finite field extension $E / F$
   admits an element $\alpha \in E$ that is simultaneously primitive and normal over $F$,
   equivalently simultaneously $(|E| - 1)$-free and $(X^{[E : F]} - 1)$-free, proved
   unconditionally under standard Lean axioms by combining the degree-$1$ and degree-$2$ theorems
   with asymptotic character-sum / fifth-power bounds (`PrimitiveNormalAsymptotics`), small-field
   sieve certificates (`SmallFieldSieve`), and explicit witnesses (`PrimitiveNormalWitnesses`).
4. **Small-field witnesses and sharpness counterexamples**: the $\mathbb{F}_4 / \mathbb{F}_2$
   existence witness
   (`PaperLib.FiniteField.exists_isPrimitiveRoot_and_isNormalElement_galoisField_two_two`),
   separation of primitivity and normality in $\mathbb{F}_{16} / \mathbb{F}_2$ and
   $\mathbb{F}_5 / \mathbb{F}_5$, and failure of primitive-root existence when the field assumption
   is relaxed to finite commutative rings such as $\mathbb{Z}/4\mathbb{Z}$ or
   $\mathbb{F}_2 \times \mathbb{F}_2$.

## Main declarations

* `PaperLib.FiniteField.isPrimitiveRoot_card_sub_one_iff_isMFree`: equivalence between primitive
  roots of order `Nat.card E - 1` and `PaperLib.FiniteField.IsMFree (Nat.card E - 1)`.
* `PaperLib.FiniteField.isGFree_X_pow_finrank_sub_one_iff_isNormalElement`: equivalence between
  `PaperLib.FiniteField.IsGFree F (X ^ Module.finrank F E - 1)` and `FiniteField.IsNormalElement F`.
* `PaperLib.FiniteField.exists_isPrimitiveRoot_and_isNormalElement_of_finrank_eq_one`: degree-$1$
  base case.
* `PaperLib.FiniteField.exists_isPrimitiveRoot_and_isNormalElement`: the Primitive Normal Basis
  Theorem (Lenstra--Schoof 1987; Cohen--Huczynska 2003).
* `PaperLib.FiniteField.exists_isMFree_and_isGFree`: equivalent $(|E| - 1)$-free and
  $(X^{[E : F]} - 1)$-free formulation.
* `PaperLib.FiniteField.exists_isPrimitiveRoot_and_isNormalElement_galoisField_two_two`: concrete
  $\mathbb{F}_4 / \mathbb{F}_2$ witness.
* `PaperLib.FiniteField.exists_isPrimitiveRoot_and_not_isNormalElement_zmod_two_deg_four`,
  `PaperLib.FiniteField.isNormalElement_and_not_isPrimitiveRoot_one`,
  `PaperLib.FiniteField.exists_isNormalElement_and_not_isPrimitiveRoot_zmod_two_deg_four`,
  `PaperLib.FiniteField.not_exists_isPrimitiveRoot_zmod_four`,
  `PaperLib.FiniteField.not_exists_isPrimitiveRoot_zmod_two_prod`: unconditional separation and
  field-hypothesis sharpness counterexamples.

## References

* Shikhamoni Nath, Arpan Chandra Mazumder, Dhiren Kumar Basnet, *Primitive normal pairs with
  prescribed traces over finite fields*, arXiv:2405.19068 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Polynomial

namespace PaperLib.FiniteField

open _root_.FiniteField

universe u v

/-! ### 1. Equivalences Between Primitive / Normal and $m$-Free / $g$-Free Elements -/

section Equivalences

/-- Over any finite field `E`, an element `α : E` is a primitive root of order `Nat.card E - 1`
if and only if `α` is multiplicatively `(Nat.card E - 1)`-free. -/
theorem isPrimitiveRoot_card_sub_one_iff_isMFree {E : Type*} [Field E] [Finite E] {α : E} :
    IsPrimitiveRoot α (Nat.card E - 1) ↔ IsMFree (Nat.card E - 1) α := by
  let N : ℕ := Nat.card E - 1
  have hN_pos : 0 < N := Nat.sub_pos_of_lt Finite.one_lt_card
  have _ : NeZero N := ⟨hN_pos.ne'⟩
  rw [isMFree_iff]
  constructor
  · intro h
    have hα0 : α ≠ 0 := by
      intro h0
      have hpow := h.pow_eq_one
      rw [h0, zero_pow hN_pos.ne'] at hpow
      exact zero_ne_one hpow
    refine ⟨hα0, dvd_rfl, fun d hd β hβ ↦ ?_⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hN_pos
    have hβ0 : β ≠ 0 := fun h0 ↦ hα0 (by rw [← hβ, h0, zero_pow hd_pos.ne'])
    have hβN : β ^ N = 1 := by
      let _ := Fintype.ofFinite E
      have h1 := FiniteField.pow_card_sub_one_eq_one β hβ0
      rwa [← Nat.card_eq_fintype_card] at h1
    have hα_pow : α ^ (N / d) = 1 := by
      rw [← hβ, ← pow_mul, Nat.mul_div_cancel' hd, hβN]
    have hN_dvd : N ∣ N / d := h.dvd_of_pow_eq_one (N / d) hα_pow
    have hdiv_pos : 0 < N / d := Nat.div_pos (Nat.le_of_dvd hN_pos hd) hd_pos
    have hN_le : N ≤ N / d := Nat.le_of_dvd hdiv_pos hN_dvd
    have hmul_le : d * N ≤ N := by
      calc d * N ≤ d * (N / d) := Nat.mul_le_mul_left d hN_le
        _ = N := Nat.mul_div_cancel' hd
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd_pos) with h1 | hgt
    · exact h1.symm
    · exfalso
      nlinarith
  · rintro ⟨hα0, _, hfree⟩
    let u : Eˣ := Units.mk0 α hα0
    have huN : orderOf u ∣ N := by
      rw [orderOf_dvd_iff_pow_eq_one]
      ext
      simp only [Units.val_pow_eq_pow_val, Units.val_one]
      let _ := Fintype.ofFinite E
      have h1 := FiniteField.pow_card_sub_one_eq_one α hα0
      rwa [← Nat.card_eq_fintype_card] at h1
    have hord_u : orderOf u = N := by
      by_contra hne
      have hdiv_gt : 1 < N / orderOf u := by
        by_contra hle'
        have hmul : N ≤ orderOf u * 1 := by
          calc N = orderOf u * (N / orderOf u) := (Nat.mul_div_cancel' huN).symm
            _ ≤ orderOf u * 1 := Nat.mul_le_mul_left _ (by omega)
        exact hne (le_antisymm (Nat.le_of_dvd hN_pos huN) (by simpa using hmul))
      obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd hdiv_gt.ne'
      have hp_dvd_N : p ∣ N := hp_dvd.trans (Nat.div_dvd_of_dvd huN)
      have hord_dvd_div : orderOf u ∣ N / p := by
        obtain ⟨k, hk⟩ := hp_dvd
        have hN_eq : N = orderOf u * (N / orderOf u) := (Nat.mul_div_cancel' huN).symm
        rw [hk] at hN_eq
        have hmul : p * (orderOf u * k) = N := by
          calc p * (orderOf u * k) = orderOf u * (p * k) := by ring
            _ = N := hN_eq.symm
        have hdiv_eq : N / p = orderOf u * k := by
          rw [← hmul, Nat.mul_div_right _ hp.pos]
        exact ⟨k, hdiv_eq⟩
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
      have hpow_g : (g ^ m) ^ (N / p) = 1 := by
        rw [hm, ← orderOf_dvd_iff_pow_eq_one]
        exact hord_dvd_div
      have hord_g : orderOf g = N := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units]
      have hdvd_z : (orderOf g : ℤ) ∣ m * ((N / p : ℕ) : ℤ) := by
        rw [orderOf_dvd_iff_zpow_eq_one, zpow_mul, zpow_natCast]
        exact hpow_g
      rw [hord_g] at hdvd_z
      have hN_eq_z : (N : ℤ) = (p : ℤ) * ((N / p : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' hp_dvd_N).symm
      have hdiv_pos_z : (0 : ℤ) < ((N / p : ℕ) : ℤ) := by
        exact_mod_cast Nat.div_pos (Nat.le_of_dvd hN_pos hp_dvd_N) hp.pos
      have hp_dvd_m : (p : ℤ) ∣ m := by
        rw [hN_eq_z] at hdvd_z
        exact Int.dvd_of_mul_dvd_mul_right hdiv_pos_z.ne' hdvd_z
      obtain ⟨k, rfl⟩ := hp_dvd_m
      let β : E := ((g ^ k : Eˣ) : E)
      have hβp : β ^ p = α := by
        have hpow : (g ^ k) ^ p = u := by
          rw [← hm, ← zpow_natCast, ← zpow_mul, mul_comm]
        exact congrArg Units.val hpow
      exact hp.ne_one (hfree p hp_dvd_N β hβp)
    have hord_α : orderOf α = N := by
      calc orderOf α = orderOf (u : E) := rfl
        _ = orderOf u := orderOf_units
        _ = N := hord_u
    exact IsPrimitiveRoot.iff_orderOf.mpr hord_α

/-- Over any finite extension `E / F` of finite fields, an element `α : E` is additively
`(X ^ Module.finrank F E - 1)`-free over `F` if and only if it is a normal element of `E / F`. -/
theorem isGFree_X_pow_finrank_sub_one_iff_isNormalElement
    (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E] {α : E} :
    IsGFree F (X ^ Module.finrank F E - 1) α ↔ IsNormalElement F α := by
  classical
  have : FiniteDimensional F E := Module.Finite.of_finite
  set M : F[X] := X ^ Module.finrank F E - 1
  have hM0 : M ≠ 0 := X_pow_sub_C_ne_zero Module.finrank_pos 1
  have hM_mon : M.Monic := monic_X_pow_sub_one Module.finrank_pos.ne'
  rw [isGFree_iff, ← fqOrder_eq_X_pow_finrank_sub_one_iff]
  constructor
  · rintro ⟨_, hfree⟩
    set f : F[X] := fqOrder F α
    have hf_mon : f.Monic := fqOrder_monic (F := F) α
    have hf_dvd : f ∣ M := fqOrder_dvd_X_pow_finrank_sub_one (F := F) α
    set h : F[X] := M /ₘ f
    have hfh : f * h = M := by
      have hm := modByMonic_add_div M f
      rwa [(modByMonic_eq_zero_iff_dvd hf_mon).mpr hf_dvd, zero_add] at hm
    have hh_mon : h.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hfh
      rw [leadingCoeff_mul, hf_mon.leadingCoeff, hM_mon.leadingCoeff, one_mul] at hlc
      exact hlc
    have hh_dvd : h ∣ M := ⟨f, by rw [mul_comm, hfh]⟩
    have hh0 : h ≠ 0 := hh_mon.ne_zero
    have hdiv_eq : M /ₘ normalize h = f := by
      rw [hh_mon.normalize_eq_self]
      have hhm : h * (M /ₘ h) = M := by
        have hm := modByMonic_add_div M h
        rwa [(modByMonic_eq_zero_iff_dvd hh_mon).mpr hh_dvd, zero_add] at hm
      have hmul : h * (M /ₘ h) = h * f := by
        rw [hhm, ← hfh, mul_comm]
      exact mul_left_cancel₀ hh0 hmul
    have hmem : α ∈ {a : E | fqOrder F a ∣ M /ₘ normalize h} := by
      rw [Set.mem_ofPred_eq, hdiv_eq]
    rw [← range_frobeniusLinearMap_eq_setOf_fqOrder_dvd hh_dvd] at hmem
    obtain ⟨β, hβ⟩ := hmem
    have hβ' : (let _ := Fintype.ofFinite F;
        Polynomial.aeval (frobeniusLinearMap F E) h β = α) := by
      convert hβ
    have hh1 : h = 1 := hfree h hh_mon hh_dvd β hβ'
    calc f = f * 1 := (mul_one f).symm
      _ = f * h := by rw [hh1]
      _ = M := hfh
  · intro hfq
    refine ⟨dvd_rfl, fun h hh_mon hh_dvd β hβ ↦ ?_⟩
    obtain ⟨g, hg⟩ := hh_dvd
    have hmin' : minpoly F (frobeniusLinearMap F E) = M := minpoly_frobeniusLinearMap F E
    have hfq' : fqOrder F α = M := hfq
    have hβ' : Polynomial.aeval (frobeniusLinearMap F E) h β = α := by
      convert hβ
    have haeval_g : Polynomial.aeval (frobeniusLinearMap F E) g α = 0 := by
      rw [← hβ', ← mul_apply_eq_comp, ← map_mul, mul_comm g h, ← hg, ← hmin', minpoly.aeval,
        LinearMap.zero_apply]
    have hdvd_g : M ∣ g := by
      rw [← hfq']
      exact fqOrder_dvd_iff.mpr haeval_g
    have hg0 : g ≠ 0 := right_ne_zero_of_mul (hg ▸ hM0)
    have hdeg_sum : M.natDegree = h.natDegree + g.natDegree := by
      rw [hg, natDegree_mul hh_mon.ne_zero hg0]
    have hdeg_le : M.natDegree ≤ g.natDegree := Polynomial.natDegree_le_of_dvd hdvd_g hg0
    exact hh_mon.natDegree_eq_zero.mp (by omega)

end Equivalences

/-! ### 2. The Primitive Normal Basis Theorem -/

section PrimitiveNormalBasisTheorem

/-- Base case `[E : F] = 1` under standard Lean axioms: every degree-`1` extension of a finite
field admits an element that is both primitive and normal. -/
theorem exists_isPrimitiveRoot_and_isNormalElement_of_finrank_eq_one
    (F : Type u) (E : Type v) [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]
    (hdeg : Module.finrank F E = 1) :
    ∃ α : E, IsPrimitiveRoot α (Nat.card E - 1) ∧ IsNormalElement F α := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Eˣ)
  let α : E := (u : E)
  have hord_u : orderOf u = Nat.card E - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_units]
  have hord_α : orderOf α = Nat.card E - 1 := by
    calc orderOf α = orderOf (u : E) := rfl
      _ = orderOf u := orderOf_units
      _ = Nat.card E - 1 := hord_u
  have hprim : IsPrimitiveRoot α (Nat.card E - 1) := IsPrimitiveRoot.iff_orderOf.mpr hord_α
  have hnorm : IsNormalElement F α := by
    rw [isNormalElement_def]
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    have hi : ∀ j : Fin (Module.finrank F E), j = i := fun j ↦ Fin.ext (by omega)
    have h0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
    rw [h0]
    have hsum : g ⟨0, by omega⟩ • α = 0 := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩] at hg
      · rw [frobeniusOrbitTuple_apply, Fin.val_mk, pow_zero, pow_one] at hg
        exact hg
      · intro j _ hji
        exact absurd ((hi j).trans h0) hji
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    exact (smul_eq_zero.mp hsum).resolve_right u.ne_zero
  exact ⟨α, hprim, hnorm⟩

private lemma exists_primitive_normal_of_isMFree_and_isGFree
    {F : Type u} {E : Type v} [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]
    (h : ∃ α : E, IsMFree (Nat.card E - 1) α ∧ IsGFree F (X ^ Module.finrank F E - 1) α) :
    ∃ x : E, IsPrimitiveRoot x (Nat.card E - 1) ∧ IsNormalElement F x := by
  obtain ⟨α, hm, hg⟩ := h
  exact ⟨α, isPrimitiveRoot_card_sub_one_iff_isMFree.mpr hm,
    (isGFree_X_pow_finrank_sub_one_iff_isNormalElement F).mp hg⟩

/-- **Primitive Normal Basis Theorem**: every finite field extension $E / F$ admits an element
$x \in E$ that is simultaneously primitive ($\mathrm{IsPrimitiveRoot}\,x\,(|E| - 1)$)
and normal over $F$ ($\mathrm{IsNormalElement}\,F\,x$).

Following H. W. Lenstra Jr. and R. J. Schoof, *Primitive normal bases for finite fields*,
Math. Comp. **48** (1987), 217--231, and S. D. Cohen and S. Huczynska, *The primitive normal basis
theorem---without a computer*, J. London Math. Soc. (2) **67** (2003), 41--56, proved
unconditionally under standard Lean axioms. -/
theorem exists_isPrimitiveRoot_and_isNormalElement
    (F : Type u) (E : Type v) [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E] :
    ∃ x : E, IsPrimitiveRoot x (Nat.card E - 1) ∧ IsNormalElement F x := by
  have : FiniteDimensional F E := Module.Finite.of_finite
  have hpos : 0 < Module.finrank F E := Module.finrank_pos
  by_cases h1 : Module.finrank F E = 1
  · exact exists_isPrimitiveRoot_and_isNormalElement_of_finrank_eq_one F E h1
  · by_cases h2 : Module.finrank F E = 2
    · exact exists_isPrimitiveRoot_and_isNormalElement_of_finrank_eq_two h2
    · have h3 : 3 ≤ Module.finrank F E := by omega
      by_cases hcard : 10 ^ 22 < Nat.card E
      · exact exists_primitive_normal_of_isMFree_and_isGFree
          (exists_isMFree_and_isGFree_of_card_gt F E hpos hcard)
      · have hcard_le : Nat.card E ≤ 10 ^ 22 := by omega
        by_cases hq25 : 25 ≤ Nat.card F
        · exact exists_primitive_normal_of_isMFree_and_isGFree
            (exists_isMFree_and_isGFree_of_base_card_ge_25 F E hq25 h3 hcard_le)
        · have hq24 : Nat.card F ≤ 24 := by omega
          by_cases hcut : nCut (Nat.card F) ≤ Module.finrank F E
          · exact exists_primitive_normal_of_isMFree_and_isGFree
              (exists_isMFree_and_isGFree_of_small_base_large_finrank F E hq24 hcut hcard_le)
          · have hcut' : Module.finrank F E < match Nat.card F with
                | 2 => 41 | 3 => 26 | 4 => 21 | 5 => 17 | 7 => 14 | 8 => 13 | 9 => 13
                | 11 => 12 | 13 => 11 | 16 => 10 | 17 => 10 | 19 => 9 | 23 => 8 | _ => 0 := by
              rw [nCut_def] at hcut
              interval_cases hq : Nat.card F <;> simp_all
            by_cases h43 : Nat.card F = 4 ∧ Module.finrank F E = 3
            · exact exists_isPrimitiveRoot_and_isNormalElement_of_card_four_finrank_three
                F E h43.1 h43.2
            · by_cases h34 : Nat.card F = 3 ∧ Module.finrank F E = 4
              · exact exists_isPrimitiveRoot_and_isNormalElement_of_card_three_finrank_four
                  F E h34.1 h34.2
              · by_cases h54 : Nat.card F = 5 ∧ Module.finrank F E = 4
                · exact exists_isPrimitiveRoot_and_isNormalElement_of_card_five_finrank_four
                    F E h54.1 h54.2
                · exact exists_primitive_normal_of_isMFree_and_isGFree
                    (exists_isMFree_and_isGFree_of_small_base_small_finrank
                      F E hq24 h3 hcut' h43 h34 h54)

/-- Every finite field extension $E / F$ admits an element $\alpha \in E$ that is simultaneously
multiplicatively $(|E| - 1)$-free and additively $(X^{[E : F]} - 1)$-free over $F$. -/
theorem exists_isMFree_and_isGFree
    (F : Type u) (E : Type v) [Field F] [Finite F] [Field E] [Finite E] [Algebra F E] :
    ∃ α : E, IsMFree (Nat.card E - 1) α ∧ IsGFree F (X ^ Module.finrank F E - 1) α := by
  let _ := Fintype.ofFinite F
  obtain ⟨α, hprim, hnorm⟩ := exists_isPrimitiveRoot_and_isNormalElement F E
  exact ⟨α, isPrimitiveRoot_card_sub_one_iff_isMFree.mp hprim,
    (isGFree_X_pow_finrank_sub_one_iff_isNormalElement F).mpr hnorm⟩

end PrimitiveNormalBasisTheorem

/-! ### 3. Small-Field Witnesses and Sharpness Counterexamples -/

section BaseAndSharpness

/-- Concrete witness under standard Lean axioms: `GaloisField 2 2` over `ZMod 2` contains an
element that is simultaneously primitive (`IsPrimitiveRoot α 3`) and normal. -/
theorem exists_isPrimitiveRoot_and_isNormalElement_galoisField_two_two :
    ∃ α : GaloisField 2 2,
      IsPrimitiveRoot α (Nat.card (GaloisField 2 2) - 1) ∧ IsNormalElement (ZMod 2) α := by
  classical
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hcard : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 two_ne_zero
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := GaloisField.finrank 2 two_ne_zero
  let S₁ : Finset (GaloisField 2 2) := Finset.univ.filter fun α ↦ IsMFree 3 α
  let S₂ : Finset (GaloisField 2 2) := Finset.univ.filter fun α ↦
    IsGFree (ZMod 2) (X ^ 2 - 1) α
  let T : Finset (GaloisField 2 2) := Finset.univ \ {(0 : GaloisField 2 2), 1}
  have hS₁_sub : S₁ ⊆ T := by
    intro α hα
    have hm : IsMFree 3 α := (Finset.mem_filter.mp hα).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ α, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl)
    · exact (isMFree_iff.mp hm).1 rfl
    · exact not_isMFree_three_one_galoisField_two_two hm
  have hS₂_sub : S₂ ⊆ T := by
    intro α hα
    have hg : IsGFree (ZMod 2) (X ^ 2 - 1) α := (Finset.mem_filter.mp hα).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ α, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl)
    · exact not_isGFree_X_sq_sub_one_zero_galoisField_two_two hg
    · have hg' : IsGFree (ZMod 2) (X ^ Module.finrank (ZMod 2) (GaloisField 2 2) - 1)
          (1 : GaloisField 2 2) := by rwa [hfin]
      have hn : IsNormalElement (ZMod 2) (1 : GaloisField 2 2) :=
        (isGFree_X_pow_finrank_sub_one_iff_isNormalElement (ZMod 2)).mp hg'
      exact not_isKNormal_zero_one_galoisField_two_two ((isKNormal_zero_iff (ZMod 2)).mpr hn)
  have hT_card : T.card = 2 := by
    have h01 : (0 : GaloisField 2 2) ≠ 1 := zero_ne_one
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_pair h01, Finset.card_univ,
      ← Nat.card_eq_fintype_card, hcard]
  have hS₁_card : S₁.card = 2 := by
    have heq : {α : GaloisField 2 2 // IsMFree 3 α} ≃ {α : GaloisField 2 2 // α ∈ S₁} :=
      Equiv.subtypeEquivRight fun α ↦ by simp [S₁]
    rw [← Fintype.card_coe S₁, ← Nat.card_eq_fintype_card, ← Nat.card_congr heq]
    exact natCard_isMFree_three_galoisField_two_two
  have hS₂_card : S₂.card = 2 := by
    have heq : {α : GaloisField 2 2 // IsGFree (ZMod 2) (X ^ 2 - 1) α} ≃
        {α : GaloisField 2 2 // α ∈ S₂} :=
      Equiv.subtypeEquivRight fun α ↦ by simp [S₂]
    rw [← Fintype.card_coe S₂, ← Nat.card_eq_fintype_card, ← Nat.card_congr heq]
    exact natCard_isGFree_X_sq_sub_one_galoisField_two_two
  have hS₁_eq : S₁ = T := Finset.eq_of_subset_of_card_le hS₁_sub (by omega)
  have hS₂_eq : S₂ = T := Finset.eq_of_subset_of_card_le hS₂_sub (by omega)
  obtain ⟨α, hα⟩ := Finset.card_pos.mp (by omega : 0 < S₁.card)
  have hα2 : α ∈ S₂ := by rwa [hS₂_eq, ← hS₁_eq]
  have hm : IsMFree (Nat.card (GaloisField 2 2) - 1) α := by
    rw [hcard]; exact (Finset.mem_filter.mp hα).2
  have hg : IsGFree (ZMod 2) (X ^ Module.finrank (ZMod 2) (GaloisField 2 2) - 1) α := by
    rw [hfin]; exact (Finset.mem_filter.mp hα2).2
  exact ⟨α, isPrimitiveRoot_card_sub_one_iff_isMFree.mpr hm,
    (isGFree_X_pow_finrank_sub_one_iff_isNormalElement (ZMod 2)).mp hg⟩

private lemma eq_X_sq_add_X_add_one_zmod_two {p : (ZMod 2)[X]} (hp_mon : p.Monic)
    (hp_deg : p.natDegree = 2) (hp0 : p.eval 0 ≠ 0) (hp1 : p.eval 1 ≠ 0) :
    p = X ^ 2 + X + 1 := by
  have hc0 : p.coeff 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero] at hp0
    generalize p.coeff 0 = y at hp0
    fin_cases y <;> [exact absurd rfl hp0; rfl]
  have hlc : p.coeff 2 = 1 := by simpa [hp_deg] using hp_mon.coeff_natDegree
  have hc1 : p.coeff 1 = 1 := by
    have hev1 : p.eval 1 = p.coeff 0 + p.coeff 1 + p.coeff 2 := by
      rw [eval_eq_sum_range, hp_deg, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      simp [add_assoc]
    rw [hev1, hc0, hlc] at hp1
    generalize p.coeff 1 = y at hp1
    fin_cases y <;> [exact absurd (by decide) hp1; rfl]
  ext i
  rcases Nat.lt_trichotomy i 2 with hi | rfl | hi
  · interval_cases i
    · simp [hc0]
    · rw [hc1, coeff_add, coeff_add, coeff_X_pow, coeff_X, coeff_one]; decide
  · rw [hlc, coeff_add, coeff_add, coeff_X_pow, coeff_X, coeff_one]; decide
  · have hdeg2 : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by
      rw [show (X ^ 2 + X + 1 : (ZMod 2)[X]) = X ^ 2 + (X + 1) by ring]; compute_degree!
    have hi_hp : p.natDegree < i := by rw [hp_deg]; exact hi
    have hi_sq : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree < i := by rw [hdeg2]; exact hi
    rw [coeff_eq_zero_of_natDegree_lt hi_hp, coeff_eq_zero_of_natDegree_lt hi_sq]

private lemma irreducible_deg_four_zmod_two_of_ne_sq {f : (ZMod 2)[X]} (hf_mon : f.Monic)
    (hf_deg : f.natDegree = 4) (hf0 : f.eval 0 ≠ 0) (hf1 : f.eval 1 ≠ 0)
    (hf_ne : f ≠ (X ^ 2 + X + 1) ^ 2) : Irreducible f := by
  have hf_nz : f ≠ 0 := hf_mon.ne_zero
  have hno_root : ∀ x : ZMod 2, f.eval x ≠ 0 := fun x ↦ by fin_cases x <;> assumption
  have hno_deg1 : ∀ q : (ZMod 2)[X], q ∣ f → q.natDegree ≠ 1 := by
    intro q hqf hq1
    have hq_nz : q ≠ 0 := fun h0 ↦ hf_nz (zero_dvd_iff.mp (h0 ▸ hqf))
    have hqlc : q.leadingCoeff = 1 := by
      generalize h : q.leadingCoeff = c
      have hne0 : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq_nz
      fin_cases c <;> [exact absurd h hne0; rfl]
    let r : ZMod 2 := -q.coeff 0
    have hqr : q.eval r = 0 := by
      rw [eval_eq_sum_range, hq1, Finset.sum_range_succ, Finset.sum_range_one]
      have hq_c1 : q.coeff 1 = 1 := by
        rw [← hq1]; exact hqlc
      simp only [pow_zero, mul_one, pow_one, hq_c1, one_mul, r]
      exact add_neg_cancel _
    have hfr : f.eval r = 0 := eval_eq_zero_of_dvd_of_eval_eq_zero hqf hqr
    exact hno_root r hfr
  refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hf_nz)
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hf_nz)
  have hsum : a.natDegree + b.natDegree = 4 := by
    rw [← natDegree_mul ha0 hb0, ← hab, hf_deg]
  have ha_ne1 : a.natDegree ≠ 1 := hno_deg1 a ⟨b, hab⟩
  have hb_ne1 : b.natDegree ≠ 1 := hno_deg1 b ⟨a, by rw [mul_comm, hab]⟩
  have hdeg_cases : a.natDegree = 0 ∨ b.natDegree = 0 ∨ (a.natDegree = 2 ∧ b.natDegree = 2) := by
    omega
  rcases hdeg_cases with ha0_deg | hb0_deg | ⟨ha2, hb2⟩
  · left
    rw [eq_C_of_natDegree_eq_zero ha0_deg]
    exact isUnit_C.mpr (Ne.isUnit fun h0 ↦ hf_nz (by
      rw [hab, eq_C_of_natDegree_eq_zero ha0_deg, h0, map_zero, zero_mul]))
  · right
    rw [eq_C_of_natDegree_eq_zero hb0_deg]
    exact isUnit_C.mpr (Ne.isUnit fun h0 ↦ hf_nz (by
      rw [hab, eq_C_of_natDegree_eq_zero hb0_deg, h0, map_zero, mul_zero]))
  · exfalso
    have ha_mon : a.Monic := by
      generalize h : a.leadingCoeff = c
      have hne0 : a.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr ha0
      fin_cases c <;> [exact absurd h hne0; exact h]
    have hb_mon : b.Monic := by
      generalize h : b.leadingCoeff = c
      have hne0 : b.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hb0
      fin_cases c <;> [exact absurd h hne0; exact h]
    have ha_eq : a = X ^ 2 + X + 1 := eq_X_sq_add_X_add_one_zmod_two ha_mon ha2
      (fun h0 ↦ hf0 (by rw [hab, eval_mul, h0, zero_mul]))
      (fun h1 ↦ hf1 (by rw [hab, eval_mul, h1, zero_mul]))
    have hb_eq : b = X ^ 2 + X + 1 := eq_X_sq_add_X_add_one_zmod_two hb_mon hb2
      (fun h0 ↦ hf0 (by rw [hab, eval_mul, h0, mul_zero]))
      (fun h1 ↦ hf1 (by rw [hab, eval_mul, h1, mul_zero]))
    exact hf_ne (by rw [hab, ha_eq, hb_eq, ← sq])

private lemma sq_X_sq_add_X_add_one_zmod_two :
    (X ^ 2 + X + 1 : (ZMod 2)[X]) ^ 2 = X ^ 4 + X ^ 2 + 1 := by
  have h2p : (2 : (ZMod 2)[X]) = 0 := by
    rw [show (2 : (ZMod 2)[X]) = C 2 from rfl, show (2 : ZMod 2) = 0 from by decide, map_zero]
  linear_combination (X ^ 3 + X ^ 2 + X) * h2p

/-- Separation witness under standard Lean axioms: over `ZMod 2`, there exists a degree-`4`
extension containing a primitive element (`IsPrimitiveRoot α 15`) that is not normal (the root of
`X ^ 4 + X + 1` has trace `0`). -/
theorem exists_isPrimitiveRoot_and_not_isNormalElement_zmod_two_deg_four :
    ∃ (E : Type) (_ : Field E) (_ : Finite E) (_ : Algebra (ZMod 2) E),
      Module.finrank (ZMod 2) E = 4 ∧
        ∃ α : E, IsPrimitiveRoot α (Nat.card E - 1) ∧ ¬ IsNormalElement (ZMod 2) α := by
  let f : (ZMod 2)[X] := X ^ 4 + X + 1
  have hf_mon : f.Monic := by
    rw [show f = X ^ 4 + (X + 1) by ring]
    exact monic_X_pow_add (by
      have hdeg : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by simp
      have h' : (X + 1 : (ZMod 2)[X]).degree ≤ (1 : ℕ) :=
        degree_le_natDegree.trans (by simp [hdeg])
      exact lt_of_le_of_lt h' (by simp))
  have hf_deg : f.natDegree = 4 := by
    rw [show f = X ^ 4 + (X + 1) by ring]; compute_degree!
  have hf_irr : Irreducible f := by
    refine irreducible_deg_four_zmod_two_of_ne_sq hf_mon hf_deg
      (by simp only [f, eval_add, eval_pow, eval_X, eval_one]; decide)
      (by simp only [f, eval_add, eval_pow, eval_X, eval_one]; decide) ?_
    intro heq
    rw [sq_X_sq_add_X_add_one_zmod_two] at heq
    have hcoeff := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 2) heq
    simp [f, coeff_X] at hcoeff
  let _ : Fact (Irreducible f) := ⟨hf_irr⟩
  let E := AdjoinRoot f
  let pb := AdjoinRoot.powerBasis hf_mon.ne_zero
  have hfin : Module.finrank (ZMod 2) E = 4 := by
    have h1 := pb.finrank
    rwa [AdjoinRoot.powerBasis_dim hf_mon.ne_zero, hf_deg] at h1
  let _ : Finite E := Finite.of_equiv (Fin pb.dim → ZMod 2) pb.basis.equivFun.toEquiv.symm
  have hcard : Nat.card E = 16 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := E), Nat.card_zmod, hfin]
    decide
  refine ⟨E, inferInstance, inferInstance, inferInstance, hfin, AdjoinRoot.root f, ?_, ?_⟩
  · let α : E := AdjoinRoot.root f
    have h2 : (2 : E) = 0 := by
      rw [← map_ofNat (algebraMap (ZMod 2) E) 2, show (2 : ZMod 2) = 0 from by decide, map_zero]
    have h4 : α ^ 4 = α + 1 := by
      have h0 : α ^ 4 + α + 1 = 0 := by
        simpa [f, α] using AdjoinRoot.eval₂_root f
      linear_combination h0 - (α + 1) * h2
    have h5 : α ^ 5 = α ^ 2 + α := by
      calc α ^ 5 = α ^ 4 * α := by ring
        _ = (α + 1) * α := by rw [h4]
        _ = α ^ 2 + α := by ring
    have h8 : α ^ 8 = α ^ 2 + 1 := by
      calc α ^ 8 = (α ^ 4) ^ 2 := by ring
        _ = (α + 1) ^ 2 := by rw [h4]
        _ = α ^ 2 + 1 + 2 * α := by ring
        _ = α ^ 2 + 1 := by rw [h2, zero_mul, add_zero]
    have h15 : α ^ 15 = 1 := by
      calc α ^ 15 = α ^ 8 * α ^ 4 * α ^ 3 := by ring
        _ = (α ^ 2 + 1) * (α + 1) * α ^ 3 := by rw [h8, h4]
        _ = (α ^ 4) * α ^ 2 + α ^ 5 + α ^ 4 + α ^ 3 := by ring
        _ = ((α + 1) * α ^ 2) + (α ^ 2 + α) + (α + 1) + α ^ 3 := by rw [h4, h5]
        _ = 1 + 2 * α ^ 3 + 2 * α ^ 2 + 2 * α := by ring
        _ = 1 := by rw [h2]; ring
    have h3_ne : α ^ 3 ≠ 1 := by
      intro h3
      have hmk : AdjoinRoot.mk f (X ^ 3 - 1) = 0 := by
        simp [α, map_sub, map_pow, map_one, AdjoinRoot.mk_X, h3]
      have hdvd : f ∣ X ^ 3 - 1 := AdjoinRoot.mk_eq_zero.mp hmk
      have hdeg3 : (X ^ 3 - 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
      have hnz3 : (X ^ 3 - 1 : (ZMod 2)[X]) ≠ 0 := X_pow_sub_C_ne_zero (by decide) 1
      have hle := Polynomial.natDegree_le_of_dvd hdvd hnz3
      omega
    have h5_ne : α ^ 5 ≠ 1 := by
      intro h5_one
      rw [h5] at h5_one
      have hmk : AdjoinRoot.mk f (X ^ 2 + X - 1) = 0 := by
        simp [α, map_add, map_sub, map_pow, map_one, AdjoinRoot.mk_X, h5_one]
      have hdvd : f ∣ X ^ 2 + X - 1 := AdjoinRoot.mk_eq_zero.mp hmk
      have hdeg2 : (X ^ 2 + X - 1 : (ZMod 2)[X]).natDegree = 2 := by
        rw [show (X ^ 2 + X - 1 : (ZMod 2)[X]) = X ^ 2 + (X - 1) by ring]; compute_degree!
      have hnz2 : (X ^ 2 + X - 1 : (ZMod 2)[X]) ≠ 0 := by
        intro h0
        have := congrArg Polynomial.natDegree h0
        rw [hdeg2, natDegree_zero] at this
        omega
      have hle := Polynomial.natDegree_le_of_dvd hdvd hnz2
      omega
    have hord15 : orderOf α = 15 := by
      have hdvd : orderOf α ∣ 15 := orderOf_dvd_of_pow_eq_one h15
      have hpos : 0 < orderOf α := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, zero_dvd_iff] at hdvd; omega
      have hle : orderOf α ≤ 15 := Nat.le_of_dvd (by decide) hdvd
      have hpow := pow_orderOf_eq_one α
      by_contra hne
      have hlt : orderOf α < 15 := lt_of_le_of_ne hle hne
      have hdvd_mem : orderOf α = 1 ∨ orderOf α = 3 ∨ orderOf α = 5 := by
        interval_cases orderOf α
        all_goals first | decide | (exfalso; revert hdvd; decide)
      rcases hdvd_mem with h1 | h3 | h5
      · rw [h1, pow_one] at hpow
        exact h3_ne (by rw [hpow, one_pow])
      · exact h3_ne (by rwa [h3] at hpow)
      · exact h5_ne (by rwa [h5] at hpow)
    rw [hcard]
    exact IsPrimitiveRoot.iff_orderOf.mpr hord15
  · intro hnorm
    have htr := hnorm.trace_ne_zero (ZMod 2)
    have hmap := sum_frobeniusOrbitTuple_eq_algebraMap_trace (ZMod 2) E (AdjoinRoot.root f)
    have h0 : algebraMap (ZMod 2) E (Algebra.trace (ZMod 2) E (AdjoinRoot.root f)) = 0 := by
      rw [← hmap, hfin, Fin.sum_univ_four]
      let α : E := AdjoinRoot.root f
      have h2 : (2 : E) = 0 := by
        rw [← map_ofNat (algebraMap (ZMod 2) E) 2, show (2 : ZMod 2) = 0 from by decide, map_zero]
      have h4 : α ^ 4 = α + 1 := by
        have h0 : α ^ 4 + α + 1 = 0 := by simpa [f, α] using AdjoinRoot.eval₂_root f
        linear_combination h0 - (α + 1) * h2
      have h8 : α ^ 8 = α ^ 2 + 1 := by
        calc α ^ 8 = (α ^ 4) ^ 2 := by ring
          _ = (α + 1) ^ 2 := by rw [h4]
          _ = α ^ 2 + 1 + 2 * α := by ring
          _ = α ^ 2 + 1 := by rw [h2, zero_mul, add_zero]
      simp only [frobeniusOrbitTuple_apply, ZMod.card,
        show ((0 : Fin 4) : ℕ) = 0 from rfl, show ((1 : Fin 4) : ℕ) = 1 from rfl,
        show ((2 : Fin 4) : ℕ) = 2 from rfl, show ((3 : Fin 4) : ℕ) = 3 from rfl,
        pow_zero, pow_one, show (2 : ℕ) ^ 2 = 4 by decide, show (2 : ℕ) ^ 3 = 8 by decide]
      change α + α ^ 2 + α ^ 4 + α ^ 8 = 0
      calc α + α ^ 2 + α ^ 4 + α ^ 8
          = α + α ^ 2 + (α + 1) + (α ^ 2 + 1) := by rw [h4, h8]
        _ = (α + α ^ 2 + 1) * 2 := by ring
        _ = 0 := by rw [h2, mul_zero]
    exact htr ((algebraMap (ZMod 2) E).injective (h0.trans (map_zero _).symm))

/-- Separation witness under standard Lean axioms: over `ZMod p` for any prime `p > 2`, `1` is
normal over `ZMod p` yet not primitive (`IsPrimitiveRoot 1 (p - 1)` fails). -/
theorem isNormalElement_and_not_isPrimitiveRoot_one (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    IsNormalElement (ZMod p) (1 : ZMod p) ∧
      ¬ IsPrimitiveRoot (1 : ZMod p) (Nat.card (ZMod p) - 1) := by
  constructor
  · rw [isNormalElement_def]
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    have hfr : Module.finrank (ZMod p) (ZMod p) = 1 := Module.finrank_self (ZMod p)
    have hi : ∀ j : Fin (Module.finrank (ZMod p) (ZMod p)), j = i := fun j ↦
      Fin.ext (by have hj := j.isLt; have hi' := i.isLt; omega)
    rw [Finset.sum_eq_single i] at hg
    · simpa [frobeniusOrbitTuple_apply] using hg
    · intro j _ hji
      exact absurd (hi j) hji
    · intro hnot
      exact absurd (Finset.mem_univ i) hnot
  · intro h
    rw [Nat.card_zmod] at h
    have hdvd : p - 1 ∣ 1 := h.dvd_of_pow_eq_one 1 (one_pow 1)
    have hle : p - 1 ≤ 1 := Nat.le_of_dvd one_pos hdvd
    omega

/-- Separation witness under standard Lean axioms in degree `> 1`: over `ZMod 2`, there exists a
degree-`4` extension containing a normal element that is not primitive (a root of
`X ^ 4 + X ^ 3 + X ^ 2 + X + 1` is normal yet has multiplicative order `5 ≠ 15`). -/
theorem exists_isNormalElement_and_not_isPrimitiveRoot_zmod_two_deg_four :
    ∃ (E : Type) (_ : Field E) (_ : Finite E) (_ : Algebra (ZMod 2) E),
      Module.finrank (ZMod 2) E = 4 ∧
        ∃ α : E, IsNormalElement (ZMod 2) α ∧ ¬ IsPrimitiveRoot α (Nat.card E - 1) := by
  let f : (ZMod 2)[X] := X ^ 4 + X ^ 3 + X ^ 2 + X + 1
  have hf_mon : f.Monic := by
    rw [show f = X ^ 4 + (X ^ 3 + X ^ 2 + X + 1) by ring]
    exact monic_X_pow_add (by
      rw [show (X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]) = X ^ 3 + (X ^ 2 + X + 1) by ring]
      compute_degree!)
  have hf_deg : f.natDegree = 4 := by
    rw [show f = X ^ 4 + (X ^ 3 + X ^ 2 + X + 1) by ring]; compute_degree!
  have hf_irr : Irreducible f := by
    refine irreducible_deg_four_zmod_two_of_ne_sq hf_mon hf_deg
      (by simp only [f, eval_add, eval_pow, eval_X, eval_one]; decide)
      (by simp only [f, eval_add, eval_pow, eval_X, eval_one]; decide) ?_
    intro heq
    rw [sq_X_sq_add_X_add_one_zmod_two] at heq
    have hcoeff := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 3) heq
    simp [f, coeff_X] at hcoeff
  let _ : Fact (Irreducible f) := ⟨hf_irr⟩
  let E := AdjoinRoot f
  let pb := AdjoinRoot.powerBasis hf_mon.ne_zero
  have hfin : Module.finrank (ZMod 2) E = 4 := by
    have h1 := pb.finrank
    rwa [AdjoinRoot.powerBasis_dim hf_mon.ne_zero, hf_deg] at h1
  let _ : Finite E := Finite.of_equiv (Fin pb.dim → ZMod 2) pb.basis.equivFun.toEquiv.symm
  have hcard : Nat.card E = 16 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := E), Nat.card_zmod, hfin]
    decide
  let α : E := AdjoinRoot.root f
  have hf_zero : α ^ 4 + α ^ 3 + α ^ 2 + α + 1 = 0 := by
    simpa [f, α] using AdjoinRoot.eval₂_root f
  have h5 : α ^ 5 = 1 := by
    have hmul : (α - 1) * (α ^ 4 + α ^ 3 + α ^ 2 + α + 1) = α ^ 5 - 1 := by ring
    rw [hf_zero, mul_zero, eq_comm, sub_eq_zero] at hmul
    exact hmul
  refine ⟨E, inferInstance, inferInstance, inferInstance, hfin, α, ?_, ?_⟩
  · rw [isNormalElement_def]
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    have h2 : (2 : E) = 0 := by
      rw [← map_ofNat (algebraMap (ZMod 2) E) 2, show (2 : ZMod 2) = 0 from by decide, map_zero]
    have h4 : α ^ 4 = α ^ 3 + α ^ 2 + α + 1 := by
      linear_combination hf_zero - (α ^ 3 + α ^ 2 + α + 1) * h2
    have h8 : α ^ 8 = α ^ 3 := by
      calc α ^ 8 = α ^ 5 * α ^ 3 := by ring
        _ = 1 * α ^ 3 := by rw [h5]
        _ = α ^ 3 := one_mul _
    let c : Fin 4 → ZMod 2 := fun j ↦ g (finCongr hfin.symm j)
    have hsum4 : ∑ j : Fin 4,
        c j • frobeniusOrbitTuple (ZMod 2) E (Module.finrank (ZMod 2) E) α
          (finCongr hfin.symm j) = 0 := by
      rw [Fintype.sum_equiv (finCongr hfin.symm) _
        (fun k ↦ g k • frobeniusOrbitTuple (ZMod 2) E (Module.finrank (ZMod 2) E) α k)
        (fun _ ↦ rfl)]
      exact hg
    rw [Fin.sum_univ_four] at hsum4
    simp only [frobeniusOrbitTuple_apply, ZMod.card, finCongr_apply, Fin.val_cast,
      show ((0 : Fin 4) : ℕ) = 0 from rfl, show ((1 : Fin 4) : ℕ) = 1 from rfl,
      show ((2 : Fin 4) : ℕ) = 2 from rfl, show ((3 : Fin 4) : ℕ) = 3 from rfl,
      pow_zero, pow_one, show (2 : ℕ) ^ 2 = 4 by decide,
      show (2 : ℕ) ^ 3 = 8 by decide, Algebra.smul_def] at hsum4
    change (algebraMap (ZMod 2) E (c 0)) * α + (algebraMap (ZMod 2) E (c 1)) * α ^ 2 +
      (algebraMap (ZMod 2) E (c 2)) * α ^ 4 + (algebraMap (ZMod 2) E (c 3)) * α ^ 8 = 0 at hsum4
    rw [h4, h8] at hsum4
    let P : (ZMod 2)[X] := C (c 2) + C (c 0 + c 2) * X + C (c 1 + c 2) * X ^ 2 +
      C (c 2 + c 3) * X ^ 3
    have hmk : AdjoinRoot.mk f P = 0 := by
      simp only [P, map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      change (algebraMap (ZMod 2) E) (c 2) +
            ((algebraMap (ZMod 2) E) (c 0) + (algebraMap (ZMod 2) E) (c 2)) * α +
            ((algebraMap (ZMod 2) E) (c 1) + (algebraMap (ZMod 2) E) (c 2)) * α ^ 2 +
            ((algebraMap (ZMod 2) E) (c 2) + (algebraMap (ZMod 2) E) (c 3)) * α ^ 3 = 0
      calc (algebraMap (ZMod 2) E) (c 2) +
            ((algebraMap (ZMod 2) E) (c 0) + (algebraMap (ZMod 2) E) (c 2)) * α +
            ((algebraMap (ZMod 2) E) (c 1) + (algebraMap (ZMod 2) E) (c 2)) * α ^ 2 +
            ((algebraMap (ZMod 2) E) (c 2) + (algebraMap (ZMod 2) E) (c 3)) * α ^ 3
          = (algebraMap (ZMod 2) E (c 0)) * α + (algebraMap (ZMod 2) E (c 1)) * α ^ 2 +
              (algebraMap (ZMod 2) E (c 2)) * (α ^ 3 + α ^ 2 + α + 1) +
              (algebraMap (ZMod 2) E (c 3)) * α ^ 3 := by ring
        _ = 0 := hsum4
    have hdvd : f ∣ P := AdjoinRoot.mk_eq_zero.mp hmk
    have hP0 : P = 0 := by
      by_contra hnz
      have hle : f.natDegree ≤ P.natDegree := Polynomial.natDegree_le_of_dvd hdvd hnz
      have hPdeg : P.natDegree ≤ 3 := by
        dsimp only [P]
        compute_degree!
      omega
    have hc2 : c 2 = 0 := by
      have h0 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) hP0
      simpa [P] using h0
    have hc0 : c 0 = 0 := by
      have h1 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 1) hP0
      simp only [P, coeff_add, coeff_C, coeff_mul_X, coeff_C_mul_X_pow, coeff_zero] at h1
      simpa [hc2] using h1
    have hc1 : c 1 = 0 := by
      have h2' := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 2) hP0
      simp only [P, coeff_add, coeff_C, coeff_mul_X, coeff_C_mul_X_pow, coeff_zero] at h2'
      simpa [hc2] using h2'
    have hc3 : c 3 = 0 := by
      have h3' := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 3) hP0
      simp only [P, coeff_add, coeff_C, coeff_mul_X, coeff_C_mul_X_pow, coeff_zero] at h3'
      simpa [hc2] using h3'
    have hi_eq : c (finCongr hfin i) = 0 := by
      generalize finCongr hfin i = k
      fin_cases k <;> assumption
    simpa [c] using hi_eq
  · intro hprim
    rw [hcard] at hprim
    exact absurd (hprim.dvd_of_pow_eq_one 5 h5) (by decide)

/-- Hypothesis-sharpness counterexample under standard Lean axioms: dropping `[Field E]` to allow
finite commutative rings like `ZMod 4` falsifies even the existence of a primitive root of order
`Nat.card E - 1 = 3`. -/
theorem not_exists_isPrimitiveRoot_zmod_four :
    ¬ ∃ α : ZMod 4, IsPrimitiveRoot α (Nat.card (ZMod 4) - 1) := by
  rintro ⟨α, hα⟩
  rw [Nat.card_zmod] at hα
  have h1 : α ^ 3 = 1 := hα.pow_eq_one
  fin_cases α
  · exact absurd h1 (by decide)
  · exact absurd (hα.dvd_of_pow_eq_one 1 (one_pow 1)) (by decide)
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)

/-- Hypothesis-sharpness counterexample under standard Lean axioms: dropping `[Field E]` over
`ZMod 2` to allow finite semisimple algebras like `ZMod 2 × ZMod 2` falsifies the existence of a
primitive root of order `Nat.card E - 1 = 3`. -/
theorem not_exists_isPrimitiveRoot_zmod_two_prod :
    ¬ ∃ α : ZMod 2 × ZMod 2, IsPrimitiveRoot α (Nat.card (ZMod 2 × ZMod 2) - 1) := by
  rintro ⟨α, hα⟩
  have hcard : Nat.card (ZMod 2 × ZMod 2) = 4 := by
    rw [Nat.card_prod, Nat.card_zmod]
  rw [hcard] at hα
  have h1 : α ^ 1 = 1 := by
    have h3 : α ^ 3 = 1 := hα.pow_eq_one
    have hpow : α ^ 3 = α := by
      rcases α with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> decide
    rwa [hpow, ← pow_one α] at h3
  exact absurd (hα.dvd_of_pow_eq_one 1 h1) (by decide)

end BaseAndSharpness

end PaperLib.FiniteField
