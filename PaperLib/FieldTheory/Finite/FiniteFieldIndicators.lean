module

public import PaperLib.FieldTheory.Finite.FrobeniusOrder.Counting
public import PaperLib.NumberTheory.MulChar.Orthogonality
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.NumberTheory.MulChar.Basic

import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Additive Character Frobenius Orders and Finite Field Freeness Indicators

This module develops the additive-character $F_q$-order theory over finite field extensions,
proves exact character-order fiber counts for both multiplicative and additive characters, and
establishes the Vinogradov and Cohen--Huczynska characteristic indicator identities for
multiplicative `IsMFree` and additive `IsGFree` elements under standard Lean axioms.

## Main declarations

* `PaperLib.FiniteField.charFqOrder`, `PaperLib.FiniteField.charFqOrder_def`,
  `PaperLib.FiniteField.charFqOrder_dvd_iff`,
  `PaperLib.FiniteField.charFqOrder_dvd_X_pow_finrank_sub_one`,
  `PaperLib.FiniteField.charFqOrder_monic`, `PaperLib.FiniteField.charFqOrder_eq_one_iff`:
  additive-character Frobenius orders.
* `PaperLib.FiniteField.natCard_charFqOrder_eq`,
  `PaperLib.FiniteField.natCard_mulChar_orderOf_eq`:
  exact character-order fiber counts.
* `PaperLib.FiniteField.eFreeIndicator`, `PaperLib.FiniteField.eFreeIndicator_def`,
  `PaperLib.FiniteField.eFreeIndicator_zero`, `PaperLib.FiniteField.eFreeIndicator_eq_indicator`:
  Vinogradov multiplicative characteristic indicator for `IsMFree`.
* `PaperLib.FiniteField.gFreeMoebius`, `PaperLib.FiniteField.gFreeMoebius_def`,
  `PaperLib.FiniteField.gFreeMoebius_one`,
  `PaperLib.FiniteField.sum_monicDivisors_gFreeMoebius`,
  `PaperLib.FiniteField.gFreeIndicator`, `PaperLib.FiniteField.gFreeIndicator_def`,
  `PaperLib.FiniteField.gFreeIndicator_eq_indicator`:
  polynomial Möbius function and Cohen--Huczynska additive characteristic indicator for `IsGFree`.

## References

* Shikhamoni Nath, Arpan Chandra Mazumder, Dhiren Kumar Basnet, *Primitive normal pairs with
  prescribed traces over finite fields*, arXiv:2405.19068 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Polynomial

namespace PaperLib.FiniteField

open _root_.FiniteField
open PaperLib.Polynomial

/-! ### 1. Additive Character Frobenius Order and Fiber Counts -/

section CharFqOrder

private def charAnnihilator (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (ψ : AddChar E ℂ) : Ideal F[X] where
  carrier := {f : F[X] | ∀ β : E, ψ (Polynomial.aeval (frobeniusLinearMap F E) f β) = 1}
  zero_mem' β := by simp
  add_mem' hf hg β := by
    rw [map_add, LinearMap.add_apply, ψ.map_add_eq_mul, hf β, hg β, mul_one]
  smul_mem' c f hf β := by
    rw [smul_eq_mul, mul_comm, map_mul, mul_apply_eq_comp]
    exact hf _

/-- The $F_q$-order (additive Frobenius order) of a complex additive character `ψ : AddChar E ℂ`
over a finite subfield `F`, defined as the monic generator of the ideal of polynomials `f : F[X]`
such that `ψ (f(φ)(β)) = 1` for all `β : E`. -/
noncomputable def charFqOrder (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (ψ : AddChar E ℂ) : F[X] :=
  let _ := Classical.decEq F
  normalize (Submodule.IsPrincipal.generator (charAnnihilator F ψ))

/-- Definitional unfolding of `PaperLib.FiniteField.charFqOrder`. -/
theorem charFqOrder_def (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (ψ : AddChar E ℂ) :
    charFqOrder F ψ = (let _ := Classical.decEq F
      normalize (Submodule.IsPrincipal.generator
        ({ carrier := {f : F[X] | ∀ β : E, ψ (Polynomial.aeval (frobeniusLinearMap F E) f β) = 1}
           zero_mem' := fun β ↦ by simp
           add_mem' := fun hf hg β ↦ by
             rw [map_add, LinearMap.add_apply, ψ.map_add_eq_mul, hf β, hg β, mul_one]
           smul_mem' := fun c f hf β ↦ by
             rw [smul_eq_mul, mul_comm, map_mul,
               mul_apply_eq_comp]; exact hf _ } : Ideal F[X]))) := by
  rfl

/-- Divisibility characterization of `PaperLib.FiniteField.charFqOrder`: `charFqOrder F ψ ∣ f` if
and only if `ψ (f(φ)(β)) = 1` for all `β : E`. -/
@[grind =]
theorem charFqOrder_dvd_iff {F : Type*} {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {ψ : AddChar E ℂ} {f : F[X]} :
    charFqOrder F ψ ∣ f ↔
      ∀ β : E, ψ (Polynomial.aeval (frobeniusLinearMap F E) f β) = 1 := by
  classical
  rw [charFqOrder, normalize_dvd_iff, ← Submodule.IsPrincipal.mem_iff_generator_dvd]; rfl

/-- For every finite extension `E / F` of finite fields and every `ψ : AddChar E ℂ`,
`charFqOrder F ψ` divides `X ^ Module.finrank F E - 1`. -/
theorem charFqOrder_dvd_X_pow_finrank_sub_one {F : Type*} {E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (ψ : AddChar E ℂ) :
    charFqOrder F ψ ∣ X ^ Module.finrank F E - 1 := by
  have : FiniteDimensional F E := Module.Finite.of_finite
  rw [charFqOrder_dvd_iff]; intro β
  rw [← minpoly_frobeniusLinearMap F E, minpoly.aeval, LinearMap.zero_apply, ψ.map_zero_eq_one]

/-- For every finite extension `E / F` of finite fields and every `ψ : AddChar E ℂ`,
`charFqOrder F ψ` is monic. -/
theorem charFqOrder_monic {F : Type*} {E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (ψ : AddChar E ℂ) :
    (charFqOrder F ψ).Monic := by
  classical
  have : FiniteDimensional F E := Module.Finite.of_finite
  have hdvd := charFqOrder_dvd_X_pow_finrank_sub_one (F := F) ψ
  have hP0 : (X ^ Module.finrank F E - 1 : F[X]) ≠ 0 :=
    X_pow_sub_C_ne_zero Module.finrank_pos 1
  refine monic_normalize fun h0 ↦ hP0 (zero_dvd_iff.mp ?_)
  rwa [show charFqOrder F ψ = 0 by simp [charFqOrder, h0]] at hdvd

/-- An additive character `ψ : AddChar E ℂ` has `charFqOrder F ψ = 1` if and only if `ψ = 1`. -/
@[simp]
theorem charFqOrder_eq_one_iff {F : Type*} {E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] {ψ : AddChar E ℂ} :
    charFqOrder F ψ = 1 ↔ ψ = 1 := by
  constructor
  · intro h1
    have hdvd : charFqOrder F ψ ∣ 1 := h1 ▸ dvd_rfl
    rw [charFqOrder_dvd_iff] at hdvd
    ext β; simpa using hdvd β
  · rintro rfl
    exact (charFqOrder_monic (F := F) (1 : AddChar E ℂ)).eq_one_of_isUnit
      (isUnit_of_dvd_one (charFqOrder_dvd_iff.mpr fun _ ↦ rfl))

private noncomputable def charOrderSubgroup (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (h : F[X]) : AddSubgroup E :=
  (Polynomial.aeval (frobeniusLinearMap F E) h).toAddMonoidHom.range

private noncomputable def charOrderDvdEquiv (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (h : F[X]) :
    {ψ : AddChar E ℂ // charFqOrder F ψ ∣ h} ≃ AddChar (E ⧸ charOrderSubgroup F h) ℂ where
  toFun := fun ⟨ψ, hψ⟩ ↦
    AddChar.toAddMonoidHomEquiv.symm <|
      QuotientAddGroup.lift (charOrderSubgroup F h) ψ.toAddMonoidHom fun y hy ↦ by
        obtain ⟨β, rfl⟩ := hy
        have h1 := charFqOrder_dvd_iff.mp hψ β
        change Additive.ofMul (ψ (Polynomial.aeval (frobeniusLinearMap F E) h β)) = 0
        simp [h1]
  invFun := fun χ ↦
    ⟨χ.compAddMonoidHom (QuotientAddGroup.mk' (charOrderSubgroup F h)),
      charFqOrder_dvd_iff.mpr fun β ↦ by
        change χ (QuotientAddGroup.mk' (charOrderSubgroup F h)
          (Polynomial.aeval (frobeniusLinearMap F E) h β)) = 1
        have hmem :
            Polynomial.aeval (frobeniusLinearMap F E) h β ∈ charOrderSubgroup F h := ⟨β, rfl⟩
        have hq0 : QuotientAddGroup.mk' (charOrderSubgroup F h)
            (Polynomial.aeval (frobeniusLinearMap F E) h β) = 0 :=
          (QuotientAddGroup.eq_zero_iff _).mpr hmem
        rw [hq0, χ.map_zero_eq_one]⟩
  left_inv := fun ⟨ψ, _⟩ ↦ Subtype.ext <| by ext x; rfl
  right_inv := fun χ ↦ by
    ext q; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (charOrderSubgroup F h) q; rfl

private theorem natCard_quotient_charOrderSubgroup {F : Type*} {E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] {h : F[X]}
    (hh_dvd : h ∣ X ^ Module.finrank F E - 1) :
    Nat.card (E ⧸ charOrderSubgroup F h) = Nat.card F ^ h.natDegree := by
  have : FiniteDimensional F E := Module.Finite.of_finite
  let K : AddSubgroup E := charOrderSubgroup F h
  have hcard_K : Nat.card K = Nat.card F ^ (Module.finrank F E - h.natDegree) := by
    have hr := natCard_range_frobeniusLinearMap (F := F) (E := E) hh_dvd
    rwa [Nat.card_congr (Equiv.refl _ : K ≃
      {a : E // ∃ b : E, Polynomial.aeval (frobeniusLinearMap F E) h b = a})]
  have hdeg_le : h.natDegree ≤ Module.finrank F E := by
    have hle := Polynomial.natDegree_le_of_dvd hh_dvd (X_pow_sub_C_ne_zero Module.finrank_pos 1)
    rwa [show (X ^ Module.finrank F E - 1 : F[X]).natDegree = Module.finrank F E by
      simpa using natDegree_X_pow_sub_C (n := Module.finrank F E) (1 : F)] at hle
  have hmul_idx := K.index_mul_card
  rw [hcard_K, Module.natCard_eq_pow_finrank (K := F) (V := E),
    show Nat.card F ^ Module.finrank F E =
      Nat.card F ^ h.natDegree * Nat.card F ^ (Module.finrank F E - h.natDegree) by
        rw [← pow_add, Nat.add_sub_cancel' hdeg_le]] at hmul_idx
  rw [← K.index_eq_card]
  exact mul_right_cancel₀ (pow_pos Nat.card_pos _).ne' hmul_idx

private theorem natCard_charFqOrder_dvd_eq {F : Type*} {E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] {h : F[X]} (_hh_mon : h.Monic)
    (hh_dvd : h ∣ X ^ Module.finrank F E - 1) :
    Nat.card {ψ : AddChar E ℂ // charFqOrder F ψ ∣ h} = Nat.card F ^ h.natDegree := by
  classical
  have _ : Fintype (E ⧸ charOrderSubgroup F h) := Fintype.ofFinite _
  have hcard_char : Nat.card (AddChar (E ⧸ charOrderSubgroup F h) ℂ) =
      Nat.card (E ⧸ charOrderSubgroup F h) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, AddChar.card_eq]
  rw [Nat.card_congr (charOrderDvdEquiv F h), hcard_char,
    natCard_quotient_charOrderSubgroup hh_dvd]

/-- **Exact Additive Character Frobenius-Order Fiber Count**: for every finite extension `E / F`
of finite fields and every monic divisor `h ∣ X ^ Module.finrank F E - 1`, the number of
complex additive characters `ψ : AddChar E ℂ` with `charFqOrder F ψ = h` equals
`eulerTotient h`. -/
theorem natCard_charFqOrder_eq {F : Type*} {E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] {h : F[X]} (hh_mon : h.Monic)
    (hh_dvd : h ∣ X ^ Module.finrank F E - 1) :
    Nat.card {ψ : AddChar E ℂ // charFqOrder F ψ = h} = eulerTotient h := by
  classical
  have hmain : ∀ n : ℕ, ∀ g : F[X], g.natDegree = n → g.Monic →
      g ∣ X ^ Module.finrank F E - 1 →
      Nat.card {ψ : AddChar E ℂ // charFqOrder F ψ = g} = eulerTotient g := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rintro g rfl hg_mon hg_dvd
      let _ : Fintype (AddChar E ℂ) := Fintype.ofFinite _
      let S := Finset.univ.filter fun ψ : AddChar E ℂ ↦ charFqOrder F ψ ∣ g
      have hmaps : ∀ ψ ∈ S, charFqOrder F ψ ∈ g.monicDivisors := fun ψ hψ ↦
        (mem_monicDivisors hg_mon.ne_zero).mpr
          ⟨charFqOrder_monic (F := F) ψ, (Finset.mem_filter.mp hψ).2⟩
      have hpart := Finset.card_eq_sum_card_fiberwise (f := charFqOrder F) hmaps
      have hS_card : S.card = Nat.card F ^ g.natDegree := by
        have heqv : {ψ : AddChar E ℂ // charFqOrder F ψ ∣ g} ≃ S :=
          Equiv.subtypeEquivRight fun ψ ↦ by simp [S]
        rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← Nat.card_congr heqv]
        exact natCard_charFqOrder_dvd_eq hg_mon hg_dvd
      have hfib_eq : ∀ d ∈ g.monicDivisors,
          (S.filter fun ψ ↦ charFqOrder F ψ = d).card =
            Nat.card {ψ : AddChar E ℂ // charFqOrder F ψ = d} := fun d hd ↦ by
        have hflt : S.filter (fun ψ ↦ charFqOrder F ψ = d) =
            Finset.univ.filter fun ψ ↦ charFqOrder F ψ = d := by
          ext ψ; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨_, h2⟩ ↦ h2, fun h2 ↦ ⟨h2 ▸ ((mem_monicDivisors hg_mon.ne_zero).mp hd).2, h2⟩⟩
        have heqv : {ψ : AddChar E ℂ // charFqOrder F ψ = d} ≃
            Finset.univ.filter (fun ψ : AddChar E ℂ ↦ charFqOrder F ψ = d) :=
          Equiv.subtypeEquivRight fun ψ ↦ by simp
        rw [hflt, ← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr heqv]
      have hg_mem : g ∈ g.monicDivisors := (mem_monicDivisors hg_mon.ne_zero).mpr ⟨hg_mon, dvd_rfl⟩
      rw [Finset.sum_congr rfl hfib_eq, ← Finset.add_sum_erase g.monicDivisors _ hg_mem] at hpart
      have hsum_tot := sum_monicDivisors_eulerTotient hg_mon.ne_zero
      rw [← Finset.add_sum_erase g.monicDivisors _ hg_mem] at hsum_tot
      have herase : ∑ d ∈ g.monicDivisors.erase g,
          Nat.card {ψ : AddChar E ℂ // charFqOrder F ψ = d} =
          ∑ d ∈ g.monicDivisors.erase g, eulerTotient d :=
        Finset.sum_congr rfl fun d hd ↦ by
          obtain ⟨hd_mon, hd_dvd⟩ :=
            (mem_monicDivisors hg_mon.ne_zero).mp (Finset.mem_of_mem_erase hd)
          have hd_lt : d.natDegree < g.natDegree :=
            lt_of_le_of_ne (natDegree_le_of_dvd hd_dvd hg_mon.ne_zero) fun hdeg ↦
              Finset.ne_of_mem_erase hd
                (eq_of_monic_of_dvd_of_natDegree_le hd_mon hg_mon hd_dvd hdeg.ge).symm
          exact ih d.natDegree hd_lt d rfl hd_mon (hd_dvd.trans hg_dvd)
      rw [hS_card, ← hsum_tot, herase] at hpart
      exact add_right_cancel hpart.symm
  exact hmain h.natDegree h rfl hh_mon hh_dvd

/-- **Exact Multiplicative Character Order Fiber Count**: for any finite field `E` and any
divisor `d ∣ Nat.card E - 1`, the number of complex multiplicative characters `χ : MulChar E ℂ`
with `orderOf χ = d` equals `d.totient`. -/
theorem natCard_mulChar_orderOf_eq {E : Type*} [Field E] [Finite E] {d : ℕ}
    (hd : d ∣ Nat.card E - 1) :
    Nat.card {χ : MulChar E ℂ // orderOf χ = d} = d.totient := by
  classical
  let _ : NeZero (Monoid.exponent Eˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent Eˣ) := MulChar.hasEnoughRootsOfUnity_complex _
  obtain ⟨e⟩ := MulChar.nonempty_mulEquiv_units (M := E) (R := ℂ)
  let _ := Fintype.ofFinite Eˣ
  have hd' : d ∣ Fintype.card Eˣ := by rwa [← Nat.card_eq_fintype_card, Nat.card_units]
  have heqv : {χ : MulChar E ℂ // orderOf χ = d} ≃ {u : Eˣ // orderOf u = d} :=
    { toFun := fun ⟨χ, hχ⟩ ↦ ⟨e χ, by
        rwa [← MulEquiv.coe_toMonoidHom, orderOf_injective e.toMonoidHom e.injective]⟩
      invFun := fun ⟨u, hu⟩ ↦ ⟨e.symm u, by
        rwa [← MulEquiv.coe_toMonoidHom, orderOf_injective e.symm.toMonoidHom e.symm.injective]⟩
      left_inv := fun ⟨χ, _⟩ ↦ Subtype.ext (e.symm_apply_apply χ)
      right_inv := fun ⟨u, _⟩ ↦ Subtype.ext (e.apply_symm_apply u) }
  rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact IsCyclic.card_orderOf_eq_totient hd'

end CharFqOrder

/-! ### 2. Vinogradov and Cohen--Huczynska Characteristic Indicators -/

section Indicators

/-- The Vinogradov multiplicative characteristic indicator for `IsMFree e x` over a finite field
`E`. For `e ∣ Nat.card E - 1` and `x ≠ 0`, `eFreeIndicator E e x` evaluates to `1` if
`IsMFree e x` and `0` otherwise. -/
noncomputable def eFreeIndicator (E : Type*) [Field E] [Fintype E] (e : ℕ) (x : E) : ℂ :=
  let _ : Fintype (MulChar E ℂ) := Fintype.ofFinite _
  ((e.totient : ℂ) / (e : ℂ)) *
    ∑ d ∈ e.divisors, ((ArithmeticFunction.moebius d : ℂ) / (d.totient : ℂ)) *
      ∑ χ ∈ @Finset.filter (MulChar E ℂ) (fun χ ↦ orderOf χ = d) (Classical.decPred _)
        Finset.univ, χ x

/-- Definitional unfolding of `PaperLib.FiniteField.eFreeIndicator`. -/
theorem eFreeIndicator_def (E : Type*) [Field E] [Fintype E] (e : ℕ) (x : E) :
    eFreeIndicator E e x =
      let _ : Fintype (MulChar E ℂ) := Fintype.ofFinite _
      ((e.totient : ℂ) / (e : ℂ)) *
        ∑ d ∈ e.divisors, ((ArithmeticFunction.moebius d : ℂ) / (d.totient : ℂ)) *
          ∑ χ ∈ @Finset.filter (MulChar E ℂ) (fun χ ↦ orderOf χ = d) (Classical.decPred _)
            Finset.univ, χ x := by
  rfl

/-- At `x = 0`, the multiplicative characteristic indicator vanishes. -/
@[simp]
theorem eFreeIndicator_zero (E : Type*) [Field E] [Fintype E] (e : ℕ) :
    eFreeIndicator E e 0 = 0 := by
  classical
  simp [eFreeIndicator, MulChar.map_zero]

private lemma sum_powerset_neg_one_eq_ite {α : Type*} [DecidableEq α] (S : Finset α) :
    ∑ T ∈ S.powerset, (-1 : ℂ) ^ T.card = if S = ∅ then 1 else 0 := by
  have h := Finset.prod_one_add S (f := fun _ ↦ (-1 : ℂ))
  rw [Finset.sum_congr rfl fun T _ ↦ Finset.prod_const (-1 : ℂ)] at h
  by_cases hS : S = ∅
  · simp [hS]
  · obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.mp hS
    rw [ite_eq_right hS, ← h]; exact Finset.prod_eq_zero ha (by ring)

private lemma sum_powerset_double_cancel {α : Type*} [DecidableEq α]
    (I Ic : Finset α) (hIc : Ic ⊆ I) (φ N : α → ℂ)
    (hφ : ∀ p ∈ I, φ p ≠ 0) (hN : ∀ p ∈ I, N p ≠ 0) (hrel : ∀ p ∈ I, φ p + 1 = N p) :
    (∏ p ∈ I, φ p / N p) *
      ∑ T ∈ I.powerset, ((-1 : ℂ) ^ T.card / ∏ p ∈ T, φ p) *
        ∑ A ∈ T.powerset, (if A ⊆ Ic then (-1 : ℂ) ^ (T \ A).card * ∏ p ∈ A, N p else 0) =
      if Ic = ∅ then 1 else 0 := by
  have hinner : ∀ T ∈ I.powerset,
      ∑ A ∈ T.powerset, (if A ⊆ Ic then (-1 : ℂ) ^ (T \ A).card * ∏ p ∈ A, N p else 0) =
        ∏ p ∈ T, ((if p ∈ Ic then N p else 0) - 1) := fun T _ ↦ by
    simp_rw [sub_eq_add_neg]; rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [show ∏ _ ∈ T \ A, (-1 : ℂ) = (-1 : ℂ) ^ (T \ A).card by simp, mul_comm]
    by_cases hA : A ⊆ Ic
    · rw [ite_eq_left hA]; congr 1
      exact Finset.prod_congr rfl fun p hp ↦ (ite_eq_left (hA hp)).symm
    · rw [ite_eq_right hA]; obtain ⟨p, hpA, hpIc⟩ := Finset.not_subset.mp hA
      rw [Finset.prod_eq_zero hpA (ite_eq_right hpIc), zero_mul]
  have houter : ∀ T ∈ I.powerset,
      ((-1 : ℂ) ^ T.card / ∏ p ∈ T, φ p) * ∏ p ∈ T, ((if p ∈ Ic then N p else 0) - 1) =
        ∏ p ∈ T, ((1 - if p ∈ Ic then N p else 0) / φ p) := fun T _ ↦ by
    rw [show (-1 : ℂ) ^ T.card = ∏ _ ∈ T, (-1 : ℂ) by simp,
      ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ ↦ by ring
  rw [Finset.sum_congr rfl fun T hT ↦ by rw [hinner T hT, houter T hT], ← Finset.prod_one_add,
    ← Finset.prod_mul_distrib]
  have hprod : ∏ p ∈ I, (φ p / N p) * (1 + (1 - if p ∈ Ic then N p else 0) / φ p) =
      ∏ p ∈ I, if p ∈ Ic then (0 : ℂ) else 1 := Finset.prod_congr rfl fun p hp ↦ by
    have hpφ := hφ p hp; have hpN := hN p hp; have hpr := hrel p hp
    by_cases hpIc : p ∈ Ic
    · rw [ite_eq_left hpIc, ite_eq_left hpIc,
        show 1 + (1 - N p) / φ p = 0 by rw [← hpr]; field_simp [hpφ]; ring, mul_zero]
    · rw [ite_eq_right hpIc, ite_eq_right hpIc,
        show 1 + (1 - (0 : ℂ)) / φ p = N p / φ p by rw [← hpr]; field_simp [hpφ]; ring]
      field_simp [hpφ, hpN]
  rw [hprod]
  by_cases hIc0 : Ic = ∅
  · rw [ite_eq_left hIc0]
    exact Finset.prod_eq_one fun p _ ↦ ite_eq_right (hIc0 ▸ Finset.notMem_empty p)
  · rw [ite_eq_right hIc0]; obtain ⟨p, hp⟩ := Finset.ne_empty_iff_nonempty.mp hIc0
    exact Finset.prod_eq_zero (hIc hp) (ite_eq_left hp)

private lemma nat_totient_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, Nat.Prime p) :
    (∏ p ∈ T, p).totient = ∏ p ∈ T, (p - 1) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    have hp_pr := hT p (Finset.mem_insert_self p T)
    have hT_pr : ∀ q ∈ T, Nat.Prime q := fun q hq ↦ hT q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes hp_pr (hT_pr q hq)).mpr fun heq ↦ hp (heq ▸ hq)
    rw [Finset.prod_insert hp, Nat.totient_mul hcop, Nat.totient_prime hp_pr,
      ih hT_pr, Finset.prod_insert hp]

private lemma moebius_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, Nat.Prime p) :
    ArithmeticFunction.moebius (∏ p ∈ T, p) = (-1 : ℤ) ^ T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    have hp_pr := hT p (Finset.mem_insert_self p T)
    have hT_pr : ∀ q ∈ T, Nat.Prime q := fun q hq ↦ hT q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes hp_pr (hT_pr q hq)).mpr fun heq ↦ hp (heq ▸ hq)
    rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime hp_pr, ih hT_pr, pow_succ']

private lemma prime_dvd_finset_prod {p : ℕ} (hp : Nat.Prime p) :
    ∀ {T : Finset ℕ}, p ∣ ∏ q ∈ T, q → ∃ q ∈ T, p ∣ q := fun {T} ↦ by
  classical
  induction T using Finset.induction_on with
  | empty => simp [hp.ne_one]
  | @insert a T ha ih =>
    rw [Finset.prod_insert ha]; intro hd
    rcases hp.dvd_mul.mp hd with hpa | hpT
    · exact ⟨a, Finset.mem_insert_self a T, hpa⟩
    · obtain ⟨q, hq, hpq⟩ := ih hpT; exact ⟨q, Finset.mem_insert_of_mem hq, hpq⟩

private lemma prod_primes_injOn {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    Set.InjOn (fun T : Finset ℕ ↦ ∏ p ∈ T, p) (P.powerset : Set (Finset ℕ)) := by
  intro T₁ hT₁ T₂ hT₂ heq; simp only [Finset.mem_coe, Finset.mem_powerset] at hT₁ hT₂; ext p
  have hp_mem : ∀ T : Finset ℕ, T ⊆ P → (p ∈ T ↔ Nat.Prime p ∧ p ∣ ∏ q ∈ T, q) := fun T hTP ↦
    ⟨fun hp ↦ ⟨hP p (hTP hp), Finset.dvd_prod_of_mem _ hp⟩, fun ⟨hp_pr, hdvd⟩ ↦ by
      obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp_pr hdvd
      rwa [(Nat.prime_dvd_prime_iff_eq hp_pr (hP q (hTP hq))).mp hpq]⟩
  dsimp only at heq; rw [hp_mem T₁ hT₁, hp_mem T₂ hT₂, heq]

private lemma image_prod_primeFactors_powerset {e : ℕ} (he : 0 < e) :
    e.primeFactors.powerset.image (fun T : Finset ℕ ↦ ∏ p ∈ T, p) =
      e.divisors.filter Squarefree := by
  ext d; simp only [Finset.mem_image, Finset.mem_powerset, Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨T, hTP, rfl⟩
    have hT_dvd : ∏ p ∈ T, p ∣ ∏ p ∈ e.primeFactors, p := by
      rw [← Finset.prod_sdiff hTP]; exact dvd_mul_left _ _
    exact ⟨⟨hT_dvd.trans e.prod_primeFactors_dvd, he.ne'⟩,
      e.squarefree_prod_primeFactors.squarefree_of_dvd hT_dvd⟩
  · rintro ⟨⟨hd_dvd, _⟩, hd_sq⟩
    exact ⟨d.primeFactors, Nat.primeFactors_mono hd_dvd he.ne',
      Nat.prod_primeFactors_of_squarefree hd_sq⟩

private lemma exists_pow_unit_iff_dvd_div_orderOf {E : Type*} [Field E] [Finite E]
    {m : ℕ} (hm : m ∣ Nat.card E - 1) {x : E} (hx : x ≠ 0) :
    (∃ u : Eˣ, u ^ m = Units.mk0 x hx) ↔ m ∣ (Nat.card E - 1) / orderOf x := by
  let N := Nat.card E - 1
  have hN_pos : 0 < N := by change 0 < Nat.card E - 1; rw [← Nat.card_units]; exact Nat.card_pos
  let v : Eˣ := Units.mk0 x hx
  have hm_eq : m * (N / m) = N := Nat.mul_div_cancel' hm
  have hNm_pos : 0 < N / m :=
    Nat.div_pos (Nat.le_of_dvd hN_pos hm) (Nat.pos_of_dvd_of_pos hm hN_pos)
  have hord_dvd_N : orderOf x ∣ N := by
    have hu := orderOf_dvd_natCard v; rwa [Nat.card_units, ← orderOf_units] at hu
  have hpow_iff : (∃ u : Eˣ, u ^ m = v) ↔ v ^ (N / m) = 1 := by
    constructor
    · rintro ⟨u, hu⟩
      rw [← hu, ← pow_mul, hm_eq]
      change u ^ (Nat.card E - 1) = 1
      rw [← Nat.card_units E]; exact pow_card_eq_one'
    · intro hv
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
      have hord_g : orderOf g = N := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units]
      obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff v g).mp
        ((isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.mpr (hg v))
      rw [← hk, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hord_g] at hv
      have hmk : m ∣ k := (Nat.mul_dvd_mul_iff_right hNm_pos).mp (by rwa [hm_eq])
      exact ⟨g ^ (k / m), by rw [← pow_mul, Nat.div_mul_cancel hmk, hk]⟩
  rw [hpow_iff, ← orderOf_dvd_iff_pow_eq_one, (orderOf_units (y := v)).symm]
  exact ⟨fun h ↦ Nat.dvd_div_of_mul_dvd ((mul_comm m (orderOf x)) ▸ Nat.mul_dvd_of_dvd_div hm h),
    fun h ↦ Nat.dvd_div_of_mul_dvd ((mul_comm (orderOf x) m) ▸ Nat.mul_dvd_of_dvd_div hord_dvd_N h)⟩

private lemma sum_eFree_mul_sum_divisors {E : Type*} [Field E] [Finite E]
    {e : ℕ} (he : e ∣ Nat.card E - 1) {x : E} (hx : x ≠ 0) :
    let _ : Fintype (MulChar E ℂ) := Fintype.ofFinite _
    ∀ d : ℕ, d ∣ e →
      (∑ χ : MulChar E ℂ with orderOf χ = d, χ x) =
        ∑ m ∈ d.divisors, (ArithmeticFunction.moebius (d / m) : ℂ) *
          (if m ∣ (Nat.card E - 1) / orderOf x then (m : ℂ) else 0) := by
  classical
  intro _ d hd
  let N := Nat.card E - 1
  have hN_pos : 0 < N := by change 0 < Nat.card E - 1; rw [← Nat.card_units]; exact Nat.card_pos
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (hd.trans he) hN_pos
  let f : ℕ → ℂ := fun k ↦ ∑ χ : MulChar E ℂ with orderOf χ = k, χ x
  let F : ℕ → ℂ := fun m ↦ ∑ χ ∈ MulChar.torsionFinset E ℂ m, χ x
  have hF_eq_sum : ∀ m : ℕ, 0 < m → F m = ∑ k ∈ m.divisors, f k := fun m hm ↦ by
    have hmaps : ∀ χ ∈ MulChar.torsionFinset E ℂ m, orderOf χ ∈ m.divisors := fun χ hχ ↦
      Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one (MulChar.mem_torsionFinset.mp hχ), hm.ne'⟩
    dsimp only [F]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (f := fun χ : MulChar E ℂ ↦ χ x)]
    refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext χ; simp only [Finset.mem_filter, MulChar.mem_torsionFinset, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h2⟩ ↦ h2, fun h2 ↦
      ⟨by rw [← orderOf_dvd_iff_pow_eq_one, h2]; exact Nat.dvd_of_mem_divisors hk, h2⟩⟩
  have hF_eval : ∀ m : ℕ, m ∣ N → F m = if m ∣ N / orderOf x then (m : ℂ) else 0 := fun m hm ↦ by
    let v : Eˣ := Units.mk0 x hx
    let _ : Fintype E := Fintype.ofFinite E
    let _ : NeZero (Monoid.exponent Eˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
    let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent Eˣ) := MulChar.hasEnoughRootsOfUnity_complex _
    have hcard_m : (MulChar.torsionFinset E ℂ m).card = m := by
      rw [MulChar.card_torsionFinset_complex, ← Nat.card_eq_fintype_card]; exact Nat.gcd_eq_left hm
    have hsum_unit := MulChar.sum_torsionFinset_unit (M := E) (R := ℂ) m v
    change F m = _ at hsum_unit; rw [hsum_unit, hcard_m]
    have heqv := exists_pow_unit_iff_dvd_div_orderOf hm hx
    by_cases hpow : ∃ u : Eˣ, u ^ m = v
    · rw [ite_eq_left hpow, ite_eq_left (heqv.mp hpow)]
    · rw [ite_eq_right hpow, ite_eq_right (mt heqv.mpr hpow)]
  have hinv : f d = ∑ m ∈ d.divisors, (ArithmeticFunction.moebius (d / m) : ℂ) * F m := by
    have hanti := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℂ) (f := f) (g := F)).mp
      (fun m hm ↦ (hF_eq_sum m hm).symm) d hd_pos
    rw [← hanti]
    refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp; rw [Nat.mem_divisorsAntidiagonal] at hp
      exact Nat.mem_divisors.mpr ⟨⟨a, by rw [mul_comm, hp.1]⟩, hp.2⟩
    · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hbeq
      dsimp only at hbeq; subst hbeq; rw [Nat.mem_divisorsAntidiagonal] at hp₁ hp₂
      have hb0 : b₁ ≠ 0 := fun h0 ↦ hd_pos.ne' (by rw [← hp₁.1, h0, mul_zero])
      exact Prod.ext (mul_right_cancel₀ hb0 (hp₁.1.trans hp₂.1.symm)) rfl
    · intro m hm
      exact ⟨(d / m, m), Nat.mem_divisorsAntidiagonal.mpr
        ⟨Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hm), hd_pos.ne'⟩, rfl⟩
    · rintro ⟨a, b⟩ hp; rw [Nat.mem_divisorsAntidiagonal] at hp
      have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h0 ↦ hd_pos.ne' (by rw [← hp.1, h0, mul_zero])
      dsimp only; rw [Nat.div_eq_of_eq_mul_left hb_pos hp.1.symm]
  change f d = _; rw [hinv]
  exact Finset.sum_congr rfl fun m hm ↦ by
    rw [hF_eval m ((Nat.dvd_of_mem_divisors hm).trans (hd.trans he))]

/-- **Vinogradov Characteristic Indicator Identity**: for any finite field `E`, any divisor
`e ∣ Nat.card E - 1`, and any nonzero element `x : E`, `eFreeIndicator E e x` equals `1` if
`IsMFree e x` and `0` otherwise. -/
theorem eFreeIndicator_eq_indicator {E : Type*} [Field E] [Fintype E]
    {e : ℕ} (he : e ∣ Nat.card E - 1) {x : E} (hx : x ≠ 0) :
    eFreeIndicator E e x = @ite ℂ (IsMFree e x) (Classical.propDecidable _) 1 0 := by
  classical
  let N := Nat.card E - 1
  have hN_pos : 0 < N := by change 0 < Nat.card E - 1; rw [← Nat.card_units]; exact Nat.card_pos
  have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he hN_pos
  let t : ℕ := N / orderOf x
  let P := e.primeFactors
  have hP_pr : ∀ p ∈ P, Nat.Prime p := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  let Pt := P.filter (· ∣ t)
  have hPt_iff : ∀ A : Finset ℕ, A ⊆ P → ((∏ p ∈ A, p) ∣ t ↔ A ⊆ Pt) := fun A hAP ↦ by
    refine ⟨fun hd p hp ↦ Finset.mem_filter.mpr ⟨hAP hp, (Finset.dvd_prod_of_mem _ hp).trans hd⟩,
      fun hAPt ↦ ?_⟩
    clear he_pos
    induction A using Finset.induction_on with
    | empty => simp
    | @insert p A hp ih =>
      rw [Finset.prod_insert hp]
      have hp_mem := Finset.mem_filter.mp (hAPt (Finset.mem_insert_self p A))
      have hA_sub : A ⊆ Pt := fun q hq ↦ hAPt (Finset.mem_insert_of_mem hq)
      have hcop : Nat.Coprime p (∏ q ∈ A, q) := Nat.Coprime.prod_right fun q hq ↦
        (Nat.coprime_primes (hP_pr p hp_mem.1) (hP_pr q (Finset.mem_filter.mp (hA_sub hq)).1)).mpr
          fun heq ↦ hp (heq ▸ hq)
      exact hcop.mul_dvd_of_dvd_of_dvd hp_mem.2
        (ih (Finset.Subset.trans (Finset.subset_insert _ _) hAP) hA_sub)
  have hsum_sub : eFreeIndicator E e x = ((e.totient : ℂ) / (e : ℂ)) *
      ∑ d ∈ e.divisors.filter Squarefree, ((ArithmeticFunction.moebius d : ℂ) / (d.totient : ℂ)) *
        ∑ m ∈ d.divisors, (ArithmeticFunction.moebius (d / m) : ℂ) *
          (if m ∣ t then (m : ℂ) else 0) := by
    unfold eFreeIndicator; dsimp only; congr 1
    refine (Finset.sum_filter_of_ne (p := Squarefree) fun d _ hf0 ↦ ?_).symm.trans ?_
    · by_contra hnsq
      exact hf0 (by simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq])
    · refine Finset.sum_congr rfl fun d hd ↦ ?_; congr 1; dsimp only [t, N]
      have hsub := sum_eFree_mul_sum_divisors he hx d
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)
      refine (Finset.sum_congr ?_ fun _ _ ↦ rfl).trans hsub; ext χ; simp
  have htot_e : ((e.totient : ℂ) / (e : ℂ)) = ∏ p ∈ P, (((p : ℂ) - 1) / (p : ℂ)) := by
    have hC := congrArg (Rat.cast : ℚ → ℂ) (Nat.totient_eq_mul_prod_factors (n := e))
    push_cast at hC; rw [hC, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr he_pos.ne')]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hP_pr p hp).ne_zero; field_simp [hp0]
  have hterm : ∀ T ∈ P.powerset,
      ((ArithmeticFunction.moebius (∏ p ∈ T, p) : ℂ) / ((∏ p ∈ T, p).totient : ℂ)) *
        ∑ m ∈ (∏ p ∈ T, p).divisors, (ArithmeticFunction.moebius ((∏ p ∈ T, p) / m) : ℂ) *
          (if m ∣ t then (m : ℂ) else 0) =
      ((-1 : ℂ) ^ T.card / ∏ p ∈ T, ((p : ℂ) - 1)) * ∑ A ∈ T.powerset,
        if A ⊆ Pt then (-1 : ℂ) ^ (T \ A).card * ∏ p ∈ A, (p : ℂ) else 0 := fun T hTP ↦ by
    have hTP' : T ⊆ P := Finset.mem_powerset.mp hTP
    have hT_pr : ∀ p ∈ T, Nat.Prime p := fun p hp ↦ hP_pr p (hTP' hp)
    have hd_pos : 0 < ∏ p ∈ T, p := Finset.prod_pos fun p hp ↦ (hT_pr p hp).pos
    have hd_sq : Squarefree (∏ p ∈ T, p) := e.squarefree_prod_primeFactors.squarefree_of_dvd
      (by rw [← Finset.prod_sdiff hTP']; exact dvd_mul_left _ _)
    have hpf_eq : (∏ p ∈ T, p).primeFactors = T := by
      ext p; rw [Nat.mem_primeFactors]
      refine ⟨fun ⟨hp_pr, hp_dvd, _⟩ ↦ ?_,
        fun hp ↦ ⟨hT_pr p hp, Finset.dvd_prod_of_mem _ hp, hd_pos.ne'⟩⟩
      obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp_pr hp_dvd
      rwa [(Nat.prime_dvd_prime_iff_eq hp_pr (hT_pr q hq)).mp hpq]
    have himg_A : T.powerset.image (fun A : Finset ℕ ↦ ∏ p ∈ A, p) = (∏ p ∈ T, p).divisors := by
      have him := image_prod_primeFactors_powerset hd_pos
      have hflt : (∏ p ∈ T, p).divisors.filter Squarefree = (∏ p ∈ T, p).divisors :=
        Finset.filter_true_of_mem fun m hm ↦ hd_sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hm)
      rwa [hpf_eq, hflt] at him
    rw [← himg_A, Finset.sum_image (prod_primes_injOn hT_pr), moebius_prod_primes hT_pr,
      nat_totient_prod_primes hT_pr, show ((∏ p ∈ T, (p - 1) : ℕ) : ℂ) = ∏ p ∈ T, ((p : ℂ) - 1) by
        push_cast; exact Finset.prod_congr rfl fun p hp ↦ by
          rw [Nat.cast_sub (hT_pr p hp).one_lt.le, Nat.cast_one]]
    congr 1; · push_cast; rfl
    · refine Finset.sum_congr rfl fun A hAT ↦ ?_; have hAT' : A ⊆ T := Finset.mem_powerset.mp hAT
      rw [Nat.div_eq_of_eq_mul_left (Finset.prod_pos fun p hp ↦ (hT_pr p (hAT' hp)).pos)
        (Finset.prod_sdiff hAT').symm,
        moebius_prod_primes fun p hp ↦ hT_pr p (Finset.sdiff_subset hp)]
      simp_rw [hPt_iff A (hAT'.trans hTP')]
      by_cases hA : A ⊆ Pt <;> [ (rw [ite_eq_left hA, ite_eq_left hA]; push_cast; rfl); simp [hA] ]
  rw [hsum_sub, ← image_prod_primeFactors_powerset he_pos,
    Finset.sum_image (prod_primes_injOn hP_pr), Finset.sum_congr rfl hterm, htot_e,
    sum_powerset_double_cancel P Pt (Finset.filter_subset _ _)
      (fun p ↦ (p : ℂ) - 1) (fun p ↦ (p : ℂ))
      (fun p hp ↦ sub_ne_zero.mpr (by exact_mod_cast (hP_pr p hp).one_lt.ne'))
      (fun p hp ↦ Nat.cast_ne_zero.mpr (hP_pr p hp).ne_zero) (fun _ _ ↦ by ring)]
  have hfree_iff : Pt = ∅ ↔ IsMFree e x := by
    rw [Finset.eq_empty_iff_forall_notMem, isMFree_iff]; constructor
    · intro hno; refine ⟨hx, he, fun d hd β hβ ↦ ?_⟩; by_contra hd1
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd he_pos
      obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
      have hβ0 : β ≠ 0 := fun h0 ↦ hx (by rw [← hβ, h0, zero_pow hd_pos.ne'])
      have ⟨k, hk⟩ := hp_dvd
      have hp_u : ∃ u : Eˣ, u ^ p = Units.mk0 x hx := ⟨Units.mk0 (β ^ k) (pow_ne_zero k hβ0),
        Units.ext (by simp [← pow_mul, mul_comm, ← hk, hβ])⟩
      exact hno p (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd.trans hd,
        he_pos.ne'⟩,
        (exists_pow_unit_iff_dvd_div_orderOf ((hp_dvd.trans hd).trans he) hx).mp hp_u⟩)
    · rintro ⟨_, _, hfree⟩ p hp; obtain ⟨hp_P, hp_t⟩ := Finset.mem_filter.mp hp
      have hp_dvd : p ∣ e := Nat.dvd_of_mem_primeFactors hp_P
      obtain ⟨u, hu⟩ := (exists_pow_unit_iff_dvd_div_orderOf (hp_dvd.trans he) hx).mpr hp_t
      exact (hP_pr p hp_P).ne_one (hfree p hp_dvd (u : E) (by simpa using congrArg Units.val hu))
  by_cases hPt : Pt = ∅
  · rw [ite_eq_left hPt, ite_eq_left (hfree_iff.mp hPt)]
  · rw [ite_eq_right hPt, ite_eq_right (mt hfree_iff.mpr hPt)]

/-- The polynomial Möbius function on `F[X]`: equals `(-1)^r` if `h` is monic and squarefree with
`r` monic irreducible factors, and `0` otherwise. -/
noncomputable def gFreeMoebius {F : Type*} [Field F] (h : F[X]) : ℤ :=
  @ite ℤ (h.Monic ∧ Squarefree h) (Classical.propDecidable _)
    ((-1 : ℤ) ^ (@Finset.filter F[X] Irreducible (Classical.decPred _) h.monicDivisors).card) 0

/-- Definitional unfolding of `PaperLib.FiniteField.gFreeMoebius`. -/
theorem gFreeMoebius_def {F : Type*} [Field F] (h : F[X]) :
    gFreeMoebius h = @ite ℤ (h.Monic ∧ Squarefree h) (Classical.propDecidable _)
      ((-1 : ℤ) ^ (@Finset.filter F[X] Irreducible (Classical.decPred _) h.monicDivisors).card)
      0 := by
  rfl

/-- At `h = 1`, `gFreeMoebius 1 = 1`. -/
@[simp]
theorem gFreeMoebius_one {F : Type*} [Field F] : gFreeMoebius (1 : F[X]) = 1 := by
  classical
  unfold gFreeMoebius; rw [ite_eq_left ⟨monic_one, squarefree_one⟩]
  have hflt : @Finset.filter F[X] Irreducible (Classical.decPred _) (1 : F[X]).monicDivisors = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun r hr ↦ by
      rw [Finset.mem_filter, mem_monicDivisors one_ne_zero] at hr
      exact hr.2.not_isUnit (isUnit_of_dvd_one hr.1.2)
  rw [hflt, Finset.card_empty, pow_zero]

/-- The Cohen--Huczynska additive characteristic indicator for `IsGFree F g x` over a finite
extension `E / F` of finite fields. For `g ∣ X ^ Module.finrank F E - 1` and `x : E`,
`gFreeIndicator F g x` evaluates to `1` if `IsGFree F g x` and `0` otherwise. -/
noncomputable def gFreeIndicator (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] (g : F[X]) (x : E) : ℂ :=
  let _ := Classical.decEq E
  let _ := Classical.decEq F
  ((eulerTotient g : ℂ) / (Nat.card F : ℂ) ^ g.natDegree) *
    ∑ h ∈ g.monicDivisors, ((gFreeMoebius h : ℂ) / (eulerTotient h : ℂ)) *
      ∑ ψ ∈ @Finset.filter (AddChar E ℂ) (fun ψ ↦ charFqOrder F ψ = h)
        (Classical.decPred _) Finset.univ, ψ x

/-- Definitional unfolding of `PaperLib.FiniteField.gFreeIndicator`. -/
theorem gFreeIndicator_def (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] (g : F[X]) (x : E) :
    gFreeIndicator F g x =
      let _ := Classical.decEq E
      let _ := Classical.decEq F
      ((eulerTotient g : ℂ) / (Nat.card F : ℂ) ^ g.natDegree) *
        ∑ h ∈ g.monicDivisors, ((gFreeMoebius h : ℂ) / (eulerTotient h : ℂ)) *
          ∑ ψ ∈ @Finset.filter (AddChar E ℂ) (fun ψ ↦ charFqOrder F ψ = h)
            (Classical.decPred _) Finset.univ, ψ x := by
  rfl

private lemma monic_irreducible_coprime_prod {F : Type*} [Field F] {T : Finset F[X]}
    (hT : ∀ p ∈ T, p.Monic ∧ Irreducible p) {q : F[X]} (hq : q.Monic ∧ Irreducible q)
    (hqn : q ∉ T) : IsCoprime q (∏ p ∈ T, p) :=
  IsCoprime.prod_right fun p hp ↦ (hq.2.isCoprime_or_dvd p).resolve_right fun hdvd ↦ hqn <| by
    rwa [eq_of_monic_of_associated hq.1 (hT p hp).1 (hq.2.associated_of_dvd (hT p hp).2 hdvd)]

private lemma prod_monic_irreducibles_spec {F : Type*} [Field F] {T : Finset F[X]}
    (hT : ∀ p ∈ T, p.Monic ∧ Irreducible p) :
    (∏ p ∈ T, p).Monic ∧ Squarefree (∏ p ∈ T, p) ∧
      (@Finset.filter F[X] Irreducible (Classical.decPred _)
        (∏ p ∈ T, p).monicDivisors = T) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨monic_one, squarefree_one, Finset.eq_empty_iff_forall_notMem.mpr fun r hr ↦ ?_⟩
    rw [Finset.prod_empty, Finset.mem_filter, mem_monicDivisors one_ne_zero] at hr
    exact hr.2.not_isUnit (isUnit_of_dvd_one hr.1.2)
  | @insert p T hp ih =>
    have hp_s := hT p (Finset.mem_insert_self p T)
    have hT_s : ∀ q ∈ T, q.Monic ∧ Irreducible q := fun q hq ↦ hT q (Finset.mem_insert_of_mem hq)
    obtain ⟨hTm, hTsq, hTfilt⟩ := ih hT_s
    have hmon : (∏ q ∈ insert p T, q).Monic := by rw [Finset.prod_insert hp]; exact hp_s.1.mul hTm
    refine ⟨hmon, ?_, ?_⟩
    · rw [Finset.prod_insert hp]
      exact squarefree_mul_iff.mpr
        ⟨(monic_irreducible_coprime_prod hT_s hp_s hp).isRelPrime, hp_s.2.squarefree, hTsq⟩
    · ext r; simp only [Finset.mem_filter, mem_monicDivisors hmon.ne_zero, Finset.mem_insert]
      rw [Finset.prod_insert hp]; constructor
      · rintro ⟨⟨hr_m, hr_d⟩, hr_i⟩
        rcases hr_i.prime.dvd_or_dvd hr_d with hrp | hrT
        · exact Or.inl (eq_of_monic_of_associated hr_m hp_s.1
            (hr_i.associated_of_dvd hp_s.2 hrp))
        · right; rw [← hTfilt, Finset.mem_filter, mem_monicDivisors hTm.ne_zero]
          exact ⟨⟨hr_m, hrT⟩, hr_i⟩
      · rintro (rfl | hrT)
        · exact ⟨⟨hp_s.1, dvd_mul_right _ _⟩, hp_s.2⟩
        · have hr_mem : r ∈ T := hrT
          rw [← hTfilt, Finset.mem_filter, mem_monicDivisors hTm.ne_zero] at hr_mem
          exact ⟨⟨hr_mem.1.1, dvd_mul_of_dvd_right hr_mem.1.2 _⟩, hr_mem.2⟩

private lemma prod_monic_irreducibles_injOn {F : Type*} [Field F] {I : Finset F[X]}
    (hI : ∀ p ∈ I, p.Monic ∧ Irreducible p) :
    Set.InjOn (fun T : Finset F[X] ↦ ∏ p ∈ T, p) (I.powerset : Set (Finset F[X])) := by
  classical
  intro T₁ hT₁ T₂ hT₂ heq; simp only [Finset.mem_coe, Finset.mem_powerset] at hT₁ hT₂
  have h1 := (prod_monic_irreducibles_spec fun p hp ↦ hI p (hT₁ hp)).2.2
  have h2 := (prod_monic_irreducibles_spec fun p hp ↦ hI p (hT₂ hp)).2.2
  dsimp only at heq; rw [← h1, heq, h2]

private lemma image_prod_monic_irreducibles_powerset {F : Type*} [Field F] [DecidableEq F]
    {f : F[X]} (hf : f ≠ 0) :
    (@Finset.filter F[X] Irreducible (Classical.decPred _) f.monicDivisors).powerset.image
        (fun T : Finset F[X] ↦ ∏ p ∈ T, p) =
      @Finset.filter F[X] Squarefree (Classical.decPred _) f.monicDivisors := by
  classical
  let I := @Finset.filter F[X] Irreducible (Classical.decPred _) f.monicDivisors
  have hI : ∀ p ∈ I, p.Monic ∧ Irreducible p := fun p hp ↦ by
    rw [Finset.mem_filter, mem_monicDivisors hf] at hp; exact ⟨hp.1.1, hp.2⟩
  ext h; simp only [Finset.mem_image, Finset.mem_powerset, Finset.mem_filter, mem_monicDivisors hf]
  constructor
  · rintro ⟨T, hTI, rfl⟩
    have hT : ∀ p ∈ T, p.Monic ∧ Irreducible p := fun p hp ↦ hI p (hTI hp)
    have hTdvd : ∏ p ∈ T, p ∣ f := by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert p T hp ih =>
        rw [Finset.prod_insert hp]
        have hT_s : ∀ q ∈ T, q.Monic ∧ Irreducible q :=
          fun q hq ↦ hT q (Finset.mem_insert_of_mem hq)
        exact (monic_irreducible_coprime_prod hT_s (hT p (Finset.mem_insert_self p T)) hp).mul_dvd
          ((mem_monicDivisors hf).mp (Finset.mem_filter.mp (hTI (Finset.mem_insert_self p T))).1).2
          (ih (fun q hq ↦ hTI (Finset.mem_insert_of_mem hq)) hT_s)
    obtain ⟨hTm, hTsq, _⟩ := prod_monic_irreducibles_spec hT; exact ⟨⟨hTm, hTdvd⟩, hTsq⟩
  · rintro ⟨⟨hm, hdvd⟩, hsq⟩
    have hind : ∀ n : ℕ, ∀ g : F[X], g.natDegree = n → g.Monic → Squarefree g → g ∣ f →
        ∃ T ⊆ I, ∏ p ∈ T, p = g := fun n ↦ by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        rintro g rfl hg_m hg_sq hg_dvd
        by_cases hg1 : g = 1
        · exact ⟨∅, Finset.empty_subset _, by simp [hg1]⟩
        · obtain ⟨p, hp_i, hp_d⟩ := WfDvdMonoid.exists_irreducible_factor
            (fun hu ↦ hg1 (hg_m.eq_one_of_isUnit hu)) hg_m.ne_zero
          let q := normalize p; have hq_m : q.Monic := monic_normalize hp_i.ne_zero
          have hq_i : Irreducible q := (normalize_associated p).symm.irreducible hp_i
          have hq_d : q ∣ g := (normalize_associated p).dvd.trans hp_d
          have ⟨g', hg'⟩ := hq_d; have hg'_m : g'.Monic := hq_m.of_mul_monic_left (hg' ▸ hg_m)
          have hq_deg : 0 < q.natDegree :=
            natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hq_i)
          have hg_deg : g.natDegree = q.natDegree + g'.natDegree := by
            rw [hg', natDegree_mul hq_m.ne_zero hg'_m.ne_zero]
          obtain ⟨T', hT'_sub, hT'_prod⟩ := ih g'.natDegree (by omega) g' rfl hg'_m
            (hg_sq.squarefree_of_dvd (hg' ▸ dvd_mul_left g' q))
            ((hg' ▸ dvd_mul_left g' q).trans hg_dvd)
          have hq_nm : q ∉ T' := fun hqT ↦ hq_i.not_isUnit (hg_sq q <| by
            rw [hg']; exact mul_dvd_mul_left q (hT'_prod ▸ Finset.dvd_prod_of_mem _ hqT))
          refine ⟨insert q T', Finset.insert_subset (Finset.mem_filter.mpr
            ⟨(mem_monicDivisors hf).mpr ⟨hq_m, hq_d.trans hg_dvd⟩, hq_i⟩) hT'_sub, ?_⟩
          rw [Finset.prod_insert hq_nm, hT'_prod, ← hg']
    exact hind h.natDegree h rfl hm hsq hdvd

private lemma eulerTotient_prod_monic_irreducibles {F : Type*} [Field F]
    {T : Finset F[X]} (hT : ∀ p ∈ T, p.Monic ∧ Irreducible p) :
    eulerTotient (∏ p ∈ T, p) = ∏ p ∈ T, eulerTotient p := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    have hT_s : ∀ q ∈ T, q.Monic ∧ Irreducible q := fun q hq ↦ hT q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp, Finset.prod_insert hp, eulerTotient_mul_of_isCoprime
      (monic_irreducible_coprime_prod hT_s (hT p (Finset.mem_insert_self p T)) hp), ih hT_s]

private lemma gFreeMoebius_prod_monic_irreducibles {F : Type*} [Field F]
    {T : Finset F[X]} (hT : ∀ p ∈ T, p.Monic ∧ Irreducible p) :
    gFreeMoebius (∏ p ∈ T, p) = (-1 : ℤ) ^ T.card := by
  classical
  obtain ⟨hm, hsq, hfilt⟩ := prod_monic_irreducibles_spec hT
  unfold gFreeMoebius; rw [ite_eq_left ⟨hm, hsq⟩, hfilt]

private lemma exists_irreducible_pow_coprime {F : Type*} [Field F] {q : F[X]}
    (hq : q.Monic ∧ Irreducible q) :
    ∀ n : ℕ, ∀ f : F[X], f.natDegree = n → f ≠ 0 → q ∣ f →
      ∃ k : ℕ, ∃ r : F[X], 1 ≤ k ∧ f = q ^ k * r ∧ ¬ q ∣ r := fun n ↦ by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro f rfl hf0 hqf; obtain ⟨f', hf'⟩ := hqf
    have hf'0 : f' ≠ 0 := right_ne_zero_of_mul (hf' ▸ hf0)
    by_cases hqf' : q ∣ f'
    · have hq_deg : 0 < q.natDegree :=
        natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hq.2)
      have hf_deg : f.natDegree = q.natDegree + f'.natDegree := by
        rw [hf', natDegree_mul hq.1.ne_zero hf'0]
      obtain ⟨k, r, _, hfr, hnot⟩ := ih f'.natDegree (by omega) f' rfl hf'0 hqf'
      exact ⟨k + 1, r, by omega, by rw [hf', hfr, pow_succ', mul_assoc], hnot⟩
    · exact ⟨1, f', le_rfl, by simpa using hf', hqf'⟩

private lemma eulerTotient_div_polyNorm_eq_prod {F : Type*} [Field F] [Finite F]
    {f : F[X]} (hf : f ≠ 0) :
    ((eulerTotient f : ℂ) / (Nat.card F : ℂ) ^ f.natDegree) =
      ∏ p ∈ (@Finset.filter F[X] Irreducible (Classical.decPred _) f.monicDivisors),
        ((eulerTotient p : ℂ) / (Nat.card F : ℂ) ^ p.natDegree) := by
  classical
  have hmain : ∀ n : ℕ, ∀ g : F[X], g.natDegree = n → g ≠ 0 →
      ((eulerTotient g : ℂ) / (Nat.card F : ℂ) ^ g.natDegree) =
        ∏ p ∈ g.monicDivisors.filter Irreducible,
          ((eulerTotient p : ℂ) / (Nat.card F : ℂ) ^ p.natDegree) := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rintro g rfl hg0
      by_cases hgu : IsUnit g
      · have hflt : g.monicDivisors.filter Irreducible = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun r hr ↦ by
            rw [Finset.mem_filter, mem_monicDivisors hg0] at hr
            exact hr.2.not_isUnit (isUnit_of_dvd_unit hr.1.2 hgu)
        simp [natDegree_eq_zero_of_isUnit hgu,
          eulerTotient_of_associated (associated_one_iff_isUnit.mpr hgu), eulerTotient_one, hflt]
      · obtain ⟨p, hp_i, hp_d⟩ := WfDvdMonoid.exists_irreducible_factor hgu hg0
        let q := normalize p; have hq_m : q.Monic := monic_normalize hp_i.ne_zero
        have hq_i : Irreducible q := (normalize_associated p).symm.irreducible hp_i
        obtain ⟨k, r, hk, hgr, hnot⟩ := exists_irreducible_pow_coprime ⟨hq_m, hq_i⟩
          g.natDegree g rfl hg0 ((normalize_associated p).dvd.trans hp_d)
        have hr0 : r ≠ 0 := right_ne_zero_of_mul (hgr ▸ hg0)
        have hqk0 : q ^ k ≠ 0 := pow_ne_zero k hq_m.ne_zero
        have hcop : IsCoprime (q ^ k) r := ((hq_i.isCoprime_or_dvd r).resolve_right hnot).pow_left
        have hq_deg : 0 < q.natDegree :=
          natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hq_i)
        have hr_lt : r.natDegree < g.natDegree := by
          rw [hgr, natDegree_mul hqk0 hr0, natDegree_pow]; have := Nat.mul_pos hk hq_deg; omega
        have hqk_ratio : (eulerTotient (q ^ k) : ℂ) / (Nat.card F : ℂ) ^ (q ^ k).natDegree =
            (eulerTotient q : ℂ) / (Nat.card F : ℂ) ^ q.natDegree := by
          have hq_eul : eulerTotient q = Nat.card F ^ q.natDegree - 1 := by
            simpa using eulerTotient_irreducible_pow hq_i le_rfl
          rw [eulerTotient_irreducible_pow hq_i hk, hq_eul, natDegree_pow,
            Nat.cast_sub (Nat.pow_le_pow_right Nat.card_pos
              (Nat.mul_le_mul_right _ (Nat.sub_le k 1))),
            Nat.cast_sub (Nat.one_le_pow _ _ Nat.card_pos)]
          push_cast
          have hmul : k * q.natDegree = (k - 1) * q.natDegree + q.natDegree := by
            have hk' := (Nat.sub_add_cancel hk).symm; conv_lhs => rw [hk', add_mul, one_mul]
          rw [hmul, pow_add]; field_simp [Nat.cast_ne_zero.mpr (Nat.card_pos (α := F)).ne']
        have hfilt : g.monicDivisors.filter Irreducible =
            insert q (r.monicDivisors.filter Irreducible) := by
          ext s; simp only [Finset.mem_filter, mem_monicDivisors hg0, mem_monicDivisors hr0,
            Finset.mem_insert]; rw [hgr]; constructor
          · rintro ⟨⟨hsm, hsd⟩, hsirr⟩
            rcases hsirr.prime.dvd_or_dvd hsd with hsqk | hsr
            · exact Or.inl (eq_of_monic_of_associated hsm hq_m
                (hsirr.associated_of_dvd hq_i (hsirr.prime.dvd_of_dvd_pow hsqk)))
            · exact Or.inr ⟨⟨hsm, hsr⟩, hsirr⟩
          · rintro (rfl | ⟨⟨hsm, hsr⟩, hsirr⟩)
            · exact ⟨⟨hq_m, (dvd_pow_self q (by omega)).trans (dvd_mul_right _ r)⟩, hq_i⟩
            · exact ⟨⟨hsm, hsr.trans (dvd_mul_left r _)⟩, hsirr⟩
        have hq_nr : q ∉ r.monicDivisors.filter Irreducible := fun hqr ↦
          hnot ((mem_monicDivisors hr0).mp (Finset.mem_filter.mp hqr).1).2
        rw [hgr, eulerTotient_mul_of_isCoprime hcop, natDegree_mul hqk0 hr0, pow_add]; push_cast
        rw [mul_div_mul_comm, hqk_ratio, ih r.natDegree hr_lt r rfl hr0, ← hgr, hfilt,
          Finset.prod_insert hq_nr]
  exact hmain f.natDegree f rfl hf

/-- **Polynomial Möbius Inversion Sum**: for any monic polynomial `k : F[X]`, the sum of
`gFreeMoebius r` over all monic divisors `r ∣ k` is `1` if `k = 1` and `0` otherwise. -/
theorem sum_monicDivisors_gFreeMoebius {F : Type*} [Field F] {k : F[X]} (hk : k.Monic) :
    ∑ r ∈ k.monicDivisors, (gFreeMoebius r : ℂ) =
      @ite ℂ (k = 1) (Classical.propDecidable _) 1 0 := by
  classical
  let _ := Classical.decEq F
  let I := k.monicDivisors.filter Irreducible
  have hI : ∀ p ∈ I, p.Monic ∧ Irreducible p := fun p hp ↦ by
    rw [Finset.mem_filter, mem_monicDivisors hk.ne_zero] at hp; exact ⟨hp.1.1, hp.2⟩
  have hflt : ∑ r ∈ k.monicDivisors, (gFreeMoebius r : ℂ) =
      ∑ r ∈ k.monicDivisors.filter Squarefree, (gFreeMoebius r : ℂ) :=
    (Finset.sum_filter_of_ne fun r hr hf0 ↦ by
      by_contra hnsq; exact hf0 (by simp [gFreeMoebius, ((mem_monicDivisors hk.ne_zero).mp hr).1,
        hnsq])).symm
  rw [hflt, ← image_prod_monic_irreducibles_powerset hk.ne_zero,
    Finset.sum_image (prod_monic_irreducibles_injOn hI)]
  have hcongr : ∑ T ∈ I.powerset, (gFreeMoebius (∏ p ∈ T, p) : ℂ) =
      ∑ T ∈ I.powerset, (-1 : ℂ) ^ T.card := Finset.sum_congr rfl fun T hT ↦ by
    rw [gFreeMoebius_prod_monic_irreducibles fun p hp ↦ hI p (Finset.mem_powerset.mp hT hp)]
    push_cast; rfl
  rw [hcongr, sum_powerset_neg_one_eq_ite]
  have hI_empty : I = ∅ ↔ k = 1 := by
    constructor
    · intro h0; by_contra hk1
      obtain ⟨p, hp_i, hp_d⟩ :=
        WfDvdMonoid.exists_irreducible_factor (fun hu ↦ hk1 (hk.eq_one_of_isUnit hu)) hk.ne_zero
      have hmem : normalize p ∈ I := Finset.mem_filter.mpr ⟨(mem_monicDivisors hk.ne_zero).mpr
        ⟨monic_normalize hp_i.ne_zero, (normalize_associated p).dvd.trans hp_d⟩,
        (normalize_associated p).symm.irreducible hp_i⟩
      exact Finset.notMem_empty _ (h0 ▸ hmem)
    · rintro rfl; refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
      rw [Finset.mem_filter, mem_monicDivisors one_ne_zero] at hp
      exact hp.2.not_isUnit (isUnit_of_dvd_one hp.1.2)
  by_cases hI0 : I = ∅
  · rw [ite_eq_left hI0, ite_eq_left (hI_empty.mp hI0)]
  · rw [ite_eq_right hI0, ite_eq_right (mt hI_empty.mpr hI0)]

private lemma divByMonic_mul_cancel {F : Type*} [Field F] {h d : F[X]}
    (hd_mon : d.Monic) (hd : d ∣ h) : d * (h /ₘ d) = h := by
  have hrem := modByMonic_add_div h d
  rwa [(modByMonic_eq_zero_iff_dvd hd_mon).mpr hd, zero_add] at hrem

private lemma divByMonic_monic {F : Type*} [Field F] {h d : F[X]}
    (hh_mon : h.Monic) (hd_mon : d.Monic) (hd : d ∣ h) : (h /ₘ d).Monic :=
  hd_mon.of_mul_monic_left ((divByMonic_mul_cancel hd_mon hd).symm ▸ hh_mon)

private lemma divByMonic_divByMonic {F : Type*} [Field F] {h d : F[X]}
    (hh_mon : h.Monic) (hd_mon : d.Monic) (hd : d ∣ h) : h /ₘ (h /ₘ d) = d := by
  have hmul : (h /ₘ d) * d = h := by rw [mul_comm, divByMonic_mul_cancel hd_mon hd]
  conv_lhs => lhs; rw [← hmul]
  exact mul_divByMonic_cancel_left d (divByMonic_monic hh_mon hd_mon hd)

private lemma exists_aeval_frob_iff_dvd {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] {m : F[X]} (hm_mon : m.Monic) (hm_dvd : m ∣ X ^ Module.finrank F E - 1)
    (x : E) :
    x ∈ charOrderSubgroup F m ↔ m ∣ (X ^ Module.finrank F E - 1) /ₘ fqOrder F x := by
  classical
  have : FiniteDimensional F E := Module.Finite.of_finite
  set P_E : F[X] := X ^ Module.finrank F E - 1
  have hPE_cx : fqOrder F x * (P_E /ₘ fqOrder F x) = P_E :=
    divByMonic_mul_cancel (fqOrder_monic (F := F) x) (fqOrder_dvd_X_pow_finrank_sub_one x)
  have hPE_m := divByMonic_mul_cancel hm_mon hm_dvd
  have hx_mem : x ∈ charOrderSubgroup F m ↔ fqOrder F x ∣ P_E /ₘ normalize m := by
    simpa [charOrderSubgroup] using congrArg (x ∈ ·)
      (range_frobeniusLinearMap_eq_setOf_fqOrder_dvd (F := F) (E := E) hm_dvd)
  rw [hx_mem, hm_mon.normalize_eq_self]; constructor
  · intro hq; have h1 : m * fqOrder F x ∣ m * (P_E /ₘ m) := mul_dvd_mul_left m hq
    rw [hPE_m, ← hPE_cx] at h1
    exact (mul_dvd_mul_iff_left (fqOrder_monic (F :=
      F) x).ne_zero).mp (by simpa [mul_comm] using h1)
  · intro hmc; have h1 : m * fqOrder F x ∣ fqOrder F x * (P_E /ₘ fqOrder F x) := by
      rw [mul_comm]; exact mul_dvd_mul_left (fqOrder F x) hmc
    rw [hPE_cx, ← hPE_m] at h1; exact (mul_dvd_mul_iff_left hm_mon.ne_zero).mp h1

private lemma sum_gFree_mul_sum_monicDivisors {F : Type*} {E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] {g : F[X]}
    (hg : g ∣ X ^ Module.finrank F E - 1) (x : E) :
    ∀ h ∈ g.monicDivisors,
      (∑ ψ ∈ @Finset.filter (AddChar E ℂ) (fun ψ ↦ charFqOrder F ψ = h)
          (Classical.decPred _) Finset.univ, ψ x) =
        ∑ m ∈ h.monicDivisors, (gFreeMoebius (h /ₘ m) : ℂ) *
          @ite ℂ (m ∣ (X ^ Module.finrank F E - 1) /ₘ fqOrder F x) (Classical.propDecidable _)
            ((Nat.card F : ℂ) ^ m.natDegree) 0 := by
  classical
  intro h hh; have : FiniteDimensional F E := Module.Finite.of_finite
  set P_E : F[X] := X ^ Module.finrank F E - 1
  have hg0 : g ≠ 0 := fun h0 ↦
    X_pow_sub_C_ne_zero Module.finrank_pos (1 : F) (zero_dvd_iff.mp (h0 ▸ hg))
  set c_x : F[X] := P_E /ₘ fqOrder F x
  obtain ⟨hh_mon, hh_dvd_g⟩ := (mem_monicDivisors hg0).mp hh
  let f : F[X] → ℂ := fun d ↦ ∑ ψ ∈ @Finset.filter (AddChar E ℂ)
    (fun ψ ↦ charFqOrder F ψ = d) (Classical.decPred _) Finset.univ, ψ x
  let F_sum : F[X] → ℂ := fun m ↦ ∑ ψ ∈ @Finset.filter (AddChar E ℂ)
    (fun ψ ↦ charFqOrder F ψ ∣ m) (Classical.decPred _) Finset.univ, ψ x
  have hF_eq_sum : ∀ m : F[X], m.Monic → F_sum m = ∑ d ∈ m.monicDivisors, f d := fun m hm ↦ by
    have hmaps : ∀ ψ ∈ Finset.univ.filter (fun ψ : AddChar E ℂ ↦ charFqOrder F ψ ∣ m),
        charFqOrder F ψ ∈ m.monicDivisors := fun ψ hψ ↦
      (mem_monicDivisors hm.ne_zero).mpr ⟨charFqOrder_monic (F := F) ψ, (Finset.mem_filter.mp hψ).2⟩
    dsimp only [F_sum]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (f := fun ψ : AddChar E ℂ ↦ ψ x)]
    refine Finset.sum_congr rfl fun d hd ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext ψ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h2⟩ ↦ h2, fun h2 ↦ ⟨h2 ▸ ((mem_monicDivisors hm.ne_zero).mp hd).2, h2⟩⟩
  have hF_eval : ∀ m : F[X], m.Monic → m ∣ P_E →
      F_sum m = if m ∣ c_x then (Nat.card F : ℂ) ^ m.natDegree else 0 := fun m hm_mon hm_dvd ↦ by
    let Sψ_dvd := @Finset.filter (AddChar E ℂ) (fun ψ ↦ charFqOrder F ψ ∣ m)
      (Classical.decPred _) Finset.univ
    let heqv := charOrderDvdEquiv F (E := E) m
    let heqv_sub : {ψ : AddChar E ℂ // charFqOrder F ψ ∣ m} ≃ Sψ_dvd :=
      Equiv.subtypeEquivRight fun _ ↦ by simp [Sψ_dvd]
    have hsum_char : F_sum m = ∑ χ : AddChar (E ⧸ charOrderSubgroup F m) ℂ,
        χ (QuotientAddGroup.mk' (charOrderSubgroup F m) x) := by
      have h1 : F_sum m = ∑ ψ : {ψ : AddChar E ℂ // charFqOrder F ψ ∣ m}, ψ.val x := by
        dsimp only [F_sum]
        rw [← Finset.sum_coe_sort Sψ_dvd]
        exact (Fintype.sum_equiv heqv_sub (fun ψ ↦ ψ.val x) (fun ψ ↦ ψ.val x) fun ⟨_, _⟩ ↦ rfl).symm
      rw [h1]; exact Fintype.sum_equiv heqv _ _ fun ⟨ψ, _⟩ ↦ by simp [heqv, charOrderDvdEquiv]
    let _ : Fintype (E ⧸ charOrderSubgroup F m) := Fintype.ofFinite _
    rw [hsum_char, AddChar.sum_apply_eq_ite]
    have hq_zero : QuotientAddGroup.mk' (charOrderSubgroup F m) x = 0 ↔ m ∣ c_x :=
      (QuotientAddGroup.eq_zero_iff x).trans (exists_aeval_frob_iff_dvd hm_mon hm_dvd x)
    have hcard_q : (Fintype.card (E ⧸ charOrderSubgroup F m) : ℂ) =
        (Nat.card F : ℂ) ^ m.natDegree := by
      rw [← Nat.card_eq_fintype_card, natCard_quotient_charOrderSubgroup hm_dvd]; push_cast; rfl
    by_cases hmc : m ∣ c_x
    · rw [ite_eq_left (hq_zero.mpr hmc), ite_eq_left hmc, hcard_q]
    · rw [ite_eq_right (mt hq_zero.mp hmc), ite_eq_right hmc]
  have hinv : f h = ∑ m ∈ h.monicDivisors, (gFreeMoebius (h /ₘ m) : ℂ) * F_sum m := by
    have h1 : ∑ m ∈ h.monicDivisors, (gFreeMoebius (h /ₘ m) : ℂ) * F_sum m =
        ∑ m ∈ h.monicDivisors, ∑ d ∈ m.monicDivisors, (gFreeMoebius (h /ₘ m) : ℂ) * f d :=
      Finset.sum_congr rfl fun m hm ↦ by
        rw [hF_eq_sum m ((mem_monicDivisors hh_mon.ne_zero).mp hm).1, Finset.mul_sum]
    have h2 : (∑ m ∈ h.monicDivisors, ∑ d ∈ m.monicDivisors,
          (gFreeMoebius (h /ₘ m) : ℂ) * f d) =
        ∑ d ∈ h.monicDivisors, f d * ∑ r ∈ (h /ₘ d).monicDivisors, (gFreeMoebius r : ℂ) := by
      let _ := Classical.decEq F
      have hinner' : ∀ m ∈ h.monicDivisors,
          ∑ d ∈ m.monicDivisors, (gFreeMoebius (h /ₘ m) : ℂ) * f d =
            ∑ d ∈ h.monicDivisors, if d ∣ m then (gFreeMoebius (h /ₘ m) : ℂ) * f d else 0 := by
        intro m hm; obtain ⟨hm_mon, hm_dvd⟩ := (mem_monicDivisors hh_mon.ne_zero).mp hm
        rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext d; simp only [Finset.mem_filter, mem_monicDivisors hh_mon.ne_zero,
          mem_monicDivisors hm_mon.ne_zero]
        exact ⟨fun ⟨hd_m, hdm⟩ ↦ ⟨⟨hd_m, hdm.trans hm_dvd⟩, hdm⟩,
          fun ⟨⟨hd_m, _⟩, hdm⟩ ↦ ⟨hd_m, hdm⟩⟩
      rw [Finset.sum_congr rfl hinner', Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      obtain ⟨hd_mon, hd_dvd⟩ := (mem_monicDivisors hh_mon.ne_zero).mp hd
      have hhd_eq := divByMonic_mul_cancel hd_mon hd_dvd
      have hhd_mon := divByMonic_monic hh_mon hd_mon hd_dvd
      have hfilt : h.monicDivisors.filter (d ∣ ·) = (h /ₘ d).monicDivisors.image (h /ₘ ·) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_image, mem_monicDivisors hh_mon.ne_zero,
          mem_monicDivisors hhd_mon.ne_zero]; constructor
        · rintro ⟨⟨hm_mon, hm_dvd⟩, hdm⟩
          have hdm' : d * (h /ₘ m) ∣ d * (h /ₘ d) := by
            calc d * (h /ₘ m) ∣ m * (h /ₘ m) := mul_dvd_mul_right hdm _
              _ = h := divByMonic_mul_cancel hm_mon hm_dvd
              _ = d * (h /ₘ d) := hhd_eq.symm
          exact ⟨h /ₘ m, ⟨divByMonic_monic hh_mon hm_mon hm_dvd,
            (mul_dvd_mul_iff_left hd_mon.ne_zero).mp hdm'⟩,
            divByMonic_divByMonic hh_mon hm_mon hm_dvd⟩
        · rintro ⟨r, ⟨hr_mon, hr_dvd⟩, rfl⟩
          have hr_h : r ∣ h := hr_dvd.trans ⟨d, by rw [mul_comm, hhd_eq]⟩
          have hhr_eq := divByMonic_mul_cancel hr_mon hr_h
          have hdr : d * r ∣ (h /ₘ r) * r := by
            rw [mul_comm (h /ₘ r), hhr_eq, ← hhd_eq]; exact mul_dvd_mul_left d hr_dvd
          exact ⟨⟨divByMonic_monic hh_mon hr_mon hr_h, ⟨r, by rw [mul_comm, hhr_eq]⟩⟩,
            (mul_dvd_mul_iff_right hr_mon.ne_zero).mp hdr⟩
      have hinj : Set.InjOn (h /ₘ ·) ((h /ₘ d).monicDivisors : Set F[X]) :=
        fun r₁ hr₁ r₂ hr₂ heq ↦ by
        obtain ⟨hr1_m, hr1_d⟩ := (mem_monicDivisors hhd_mon.ne_zero).mp hr₁
        obtain ⟨hr2_m, hr2_d⟩ := (mem_monicDivisors hhd_mon.ne_zero).mp hr₂
        have hreq := congrArg (h /ₘ ·) heq
        rwa [divByMonic_divByMonic hh_mon hr1_m (hr1_d.trans ⟨d, by rw [mul_comm, hhd_eq]⟩),
          divByMonic_divByMonic hh_mon hr2_m (hr2_d.trans ⟨d, by rw [mul_comm, hhd_eq]⟩)] at hreq
      rw [← Finset.sum_filter, hfilt, Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      obtain ⟨hr_mon, hr_dvd⟩ := (mem_monicDivisors hhd_mon.ne_zero).mp hr
      rw [divByMonic_divByMonic hh_mon hr_mon (hr_dvd.trans ⟨d, by rw [mul_comm, hhd_eq]⟩),
        mul_comm]
    have hcoll : ∑ d ∈ h.monicDivisors, f d *
          ∑ r ∈ (h /ₘ d).monicDivisors, (gFreeMoebius r : ℂ) =
        ∑ d ∈ h.monicDivisors, (if d = h then f d else 0) :=
      Finset.sum_congr rfl fun d hd ↦ by
        obtain ⟨hd_mon, hd_dvd⟩ := (mem_monicDivisors hh_mon.ne_zero).mp hd
        rw [sum_monicDivisors_gFreeMoebius (divByMonic_monic hh_mon hd_mon hd_dvd)]
        by_cases heq : d = h
        · have hself : h /ₘ h = 1 := by
            simpa [mul_one] using mul_divByMonic_cancel_left (1 : F[X]) hh_mon
          rw [heq, hself, ite_eq_left rfl, ite_eq_left rfl, mul_one]
        · have hne1 : h /ₘ d ≠ 1 := fun h1 ↦
            heq (by simpa [h1, mul_one] using divByMonic_mul_cancel hd_mon hd_dvd)
          rw [ite_eq_right hne1, ite_eq_right heq, mul_zero]
    rw [h1, h2, hcoll, Finset.sum_ite_eq',
      ite_eq_left ((mem_monicDivisors hh_mon.ne_zero).mpr ⟨hh_mon, dvd_rfl⟩)]
  change f h = _; rw [hinv]
  exact Finset.sum_congr rfl fun m hm ↦ by
    obtain ⟨hm_mon, hm_dvd⟩ := (mem_monicDivisors hh_mon.ne_zero).mp hm
    rw [hF_eval m hm_mon (hm_dvd.trans (hh_dvd_g.trans hg))]

/-- **Cohen--Huczynska Additive Characteristic Indicator Identity**: for any finite extension
`E / F` of finite fields, any divisor `g ∣ X ^ Module.finrank F E - 1`, and any element `x : E`,
`gFreeIndicator F g x` equals `1` if `IsGFree F g x` and `0` otherwise. -/
theorem gFreeIndicator_eq_indicator {F : Type*} {E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E]
    {g : F[X]} (hg : g ∣ X ^ Module.finrank F E - 1) (x : E) :
    gFreeIndicator F g x = @ite ℂ (IsGFree F g x) (Classical.propDecidable _) 1 0 := by
  classical
  let _ := Classical.decEq F
  have : FiniteDimensional F E := Module.Finite.of_finite
  set P_E : F[X] := X ^ Module.finrank F E - 1
  have hg0 : g ≠ 0 := fun h0 ↦
    X_pow_sub_C_ne_zero Module.finrank_pos (1 : F) (zero_dvd_iff.mp (h0 ▸ hg))
  set c_x : F[X] := P_E /ₘ fqOrder F x
  let I := g.monicDivisors.filter Irreducible
  let D_g := @Finset.filter F[X] Squarefree (Classical.decPred _) g.monicDivisors
  have hI : ∀ p ∈ I, p.Monic ∧ Irreducible p := fun p hp ↦ by
    rw [Finset.mem_filter, mem_monicDivisors hg0] at hp; exact ⟨hp.1.1, hp.2⟩
  let Ic := I.filter (· ∣ c_x)
  have hIc_iff : ∀ A : Finset F[X], A ⊆ I → ((∏ p ∈ A, p) ∣ c_x ↔ A ⊆ Ic) := fun A hAI ↦ by
    refine ⟨fun hd p hp ↦ Finset.mem_filter.mpr ⟨hAI hp, (Finset.dvd_prod_of_mem _ hp).trans hd⟩,
      fun hAIc ↦ ?_⟩
    induction A using Finset.induction_on with
    | empty => simp
    | @insert p A hp ih =>
      rw [Finset.prod_insert hp]
      have hp_mem := Finset.mem_filter.mp (hAIc (Finset.mem_insert_self p A))
      have hA_sub : A ⊆ Ic := fun q hq ↦ hAIc (Finset.mem_insert_of_mem hq)
      exact (monic_irreducible_coprime_prod
        (fun q hq ↦ hI q (Finset.mem_filter.mp (hA_sub hq)).1) (hI p hp_mem.1) hp).mul_dvd
        hp_mem.2 (ih (Finset.Subset.trans (Finset.subset_insert _ _) hAI) hA_sub)
  have hsum_sub : gFreeIndicator F g x =
      ((eulerTotient g : ℂ) / (Nat.card F : ℂ) ^ g.natDegree) *
        ∑ h ∈ D_g, ((gFreeMoebius h : ℂ) / (eulerTotient h : ℂ)) *
          ∑ m ∈ h.monicDivisors, (gFreeMoebius (h /ₘ m) : ℂ) *
            (if m ∣ c_x then (Nat.card F : ℂ) ^ m.natDegree else 0) := by
    unfold gFreeIndicator; dsimp only; congr 1
    refine (Finset.sum_filter_of_ne (p := Squarefree) fun h hh hf0 ↦ ?_).symm.trans ?_
    · by_contra hnsq; exact hf0 (by simp [gFreeMoebius, ((mem_monicDivisors hg0).mp hh).1, hnsq])
    · refine Finset.sum_congr rfl fun h hh ↦ ?_; congr 1; dsimp only [c_x, P_E]
      have hsub := sum_gFree_mul_sum_monicDivisors hg x h (Finset.mem_filter.mp hh).1
      refine (Finset.sum_congr ?_ fun _ _ ↦ rfl).trans hsub; ext ψ; simp
  have hsum_img : ∑ h ∈ D_g, ((gFreeMoebius h : ℂ) / (eulerTotient h : ℂ)) *
        ∑ m ∈ h.monicDivisors, (gFreeMoebius (h /ₘ m) : ℂ) *
          (if m ∣ c_x then (Nat.card F : ℂ) ^ m.natDegree else 0) =
      ∑ T ∈ I.powerset, ((gFreeMoebius (∏ p ∈ T, p) : ℂ) / (eulerTotient (∏ p ∈ T, p) : ℂ)) *
        ∑ m ∈ (∏ p ∈ T, p).monicDivisors, (gFreeMoebius ((∏ p ∈ T, p) /ₘ m) : ℂ) *
          (if m ∣ c_x then (Nat.card F : ℂ) ^ m.natDegree else 0) := by
    change ∑ h ∈ @Finset.filter F[X] Squarefree (Classical.decPred _) g.monicDivisors, _ = _
    rw [← image_prod_monic_irreducibles_powerset hg0,
      Finset.sum_image (prod_monic_irreducibles_injOn hI)]
  have hterm : ∀ T ∈ I.powerset,
      ((gFreeMoebius (∏ p ∈ T, p) : ℂ) / (eulerTotient (∏ p ∈ T, p) : ℂ)) *
        ∑ m ∈ (∏ p ∈ T, p).monicDivisors, (gFreeMoebius ((∏ p ∈ T, p) /ₘ m) : ℂ) *
          (if m ∣ c_x then (Nat.card F : ℂ) ^ m.natDegree else 0) =
      ((-1 : ℂ) ^ T.card / ∏ p ∈ T, (eulerTotient p : ℂ)) * ∑ A ∈ T.powerset,
        if A ⊆ Ic then (-1 : ℂ) ^ (T \ A).card * ∏ p ∈ A,
          (Nat.card F : ℂ) ^ p.natDegree else 0 := fun T hTI ↦ by
    have hTI' : T ⊆ I := Finset.mem_powerset.mp hTI
    have hT : ∀ p ∈ T, p.Monic ∧ Irreducible p := fun p hp ↦ hI p (hTI' hp)
    obtain ⟨hTm, hTsq, hTfilt⟩ := prod_monic_irreducibles_spec hT
    have himg_A : T.powerset.image (fun A : Finset F[X] ↦ ∏ p ∈ A, p) =
        (∏ p ∈ T, p).monicDivisors := by
      have him := image_prod_monic_irreducibles_powerset hTm.ne_zero
      have hflt : (@Finset.filter F[X] Squarefree (Classical.decPred _)
            (∏ p ∈ T, p).monicDivisors) = (∏ p ∈ T, p).monicDivisors :=
        Finset.filter_true_of_mem fun m hm ↦
          hTsq.squarefree_of_dvd ((mem_monicDivisors hTm.ne_zero).mp hm).2
      rwa [hTfilt, hflt] at him
    rw [← himg_A, Finset.sum_image (prod_monic_irreducibles_injOn hT),
      gFreeMoebius_prod_monic_irreducibles hT, eulerTotient_prod_monic_irreducibles hT]
    push_cast; congr 1; refine Finset.sum_congr rfl fun A hAT ↦ ?_
    have hAT' : A ⊆ T := Finset.mem_powerset.mp hAT
    have hA : ∀ p ∈ A, p.Monic ∧ Irreducible p := fun p hp ↦ hT p (hAT' hp)
    have hdiv_eq : (∏ p ∈ T, p) /ₘ (∏ p ∈ A, p) = ∏ p ∈ T \ A, p := by
      rw [← Finset.prod_sdiff hAT', mul_comm (∏ p ∈ T \ A, p)]
      exact mul_divByMonic_cancel_left _ (prod_monic_irreducibles_spec hA).1
    rw [hdiv_eq, gFreeMoebius_prod_monic_irreducibles fun p hp ↦ hT p (Finset.sdiff_subset hp)]
    simp_rw [hIc_iff A (hAT'.trans hTI')]
    by_cases hA_ic : A ⊆ Ic
    · rw [ite_eq_left hA_ic, ite_eq_left hA_ic,
        Polynomial.natDegree_prod_of_monic A (fun p ↦ p) fun p hp ↦ (hA p hp).1,
        Finset.prod_pow_eq_pow_sum]; push_cast; rfl
    · simp [hA_ic]
  have hrel : ∀ p ∈ I, (eulerTotient p : ℂ) + 1 = (Nat.card F : ℂ) ^ p.natDegree := fun p hp ↦ by
    have hp_eul := eulerTotient_irreducible_pow (hI p hp).2 le_rfl
    simp only [pow_one, one_mul, Nat.sub_self, zero_mul, pow_zero] at hp_eul
    rw [hp_eul, Nat.cast_sub (Nat.one_le_pow _ _ Nat.card_pos), Nat.cast_one]; push_cast; ring
  rw [hsum_sub, hsum_img, Finset.sum_congr rfl hterm, eulerTotient_div_polyNorm_eq_prod hg0,
    sum_powerset_double_cancel I Ic (Finset.filter_subset _ _)
      (fun p ↦ (eulerTotient p : ℂ)) (fun p ↦ (Nat.card F : ℂ) ^ p.natDegree)
      (fun p hp ↦ Nat.cast_ne_zero.mpr (eulerTotient_pos (hI p hp).2.ne_zero).ne')
      (fun _ _ ↦ pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) hrel]
  have hfree_iff : Ic = ∅ ↔ IsGFree F g x := by
    rw [Finset.eq_empty_iff_forall_notMem, isGFree_iff]
    have hft : Fintype.ofFinite F = ‹Fintype F› := Subsingleton.elim _ _
    constructor
    · intro hno; refine ⟨hg, fun h hh_mon hh_dvd β hβ ↦ ?_⟩; dsimp only at hβ; rw [hft] at hβ
      have hhc : h ∣ c_x := (exists_aeval_frob_iff_dvd hh_mon (hh_dvd.trans hg) x).mp ⟨β, hβ⟩
      by_contra hh1
      obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor
        (fun hu ↦ hh1 (hh_mon.eq_one_of_isUnit hu)) hh_mon.ne_zero
      let q := normalize p; have hq_dvd : q ∣ h := (normalize_associated p).dvd.trans hp_dvd
      exact hno q (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨(mem_monicDivisors hg0).mpr ⟨monic_normalize hp_irr.ne_zero, hq_dvd.trans hh_dvd⟩,
          (normalize_associated p).symm.irreducible hp_irr⟩, hq_dvd.trans hhc⟩)
    · rintro ⟨_, hfree⟩ p hp; obtain ⟨hp_I, hp_c⟩ := Finset.mem_filter.mp hp
      obtain ⟨⟨hp_mon, hp_g⟩, hp_irr⟩ := by rwa [Finset.mem_filter, mem_monicDivisors hg0] at hp_I
      obtain ⟨β, hβ⟩ := (exists_aeval_frob_iff_dvd hp_mon (hp_g.trans hg) x).mpr hp_c
      exact hp_irr.ne_one (hfree p hp_mon hp_g β (by dsimp only; rw [hft]; exact hβ))
  by_cases hIc : Ic = ∅
  · rw [ite_eq_left hIc, ite_eq_left (hfree_iff.mp hIc)]
  · rw [ite_eq_right hIc, ite_eq_right (mt hfree_iff.mpr hIc)]

end Indicators

end PaperLib.FiniteField
