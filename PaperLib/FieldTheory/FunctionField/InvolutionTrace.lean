module

public import PaperLib.FieldTheory.FunctionField.InvolutionPlaces
public import Mathlib.Algebra.Ring.NegOnePow
public import TauCeti.FieldTheory.FunctionField.Differential.CanonicalDivisor
public import TauCeti.FieldTheory.FunctionField.Differential.Cotrace

import Mathlib.Algebra.Field.NegOnePow
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.Different.Divisor
import TauCeti.FieldTheory.FunctionField.Different.Hurwitz
import TauCeti.FieldTheory.FunctionField.Different.Tame
import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.Divisor.RatFunc
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Uniqueness
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Trace of an Involution on Riemann–Roch Spaces of Function Fields

This file establishes the Lefschetz-style trace formulas for a `k`-algebra involution
`σ : F ≃ₐ[k] F` acting on Riemann–Roch spaces `riemannRochSpace D` of an algebraic function field
`F / k` over an algebraically closed constant field `k` with `2 ≠ 0`, under standard Lean axioms.

## Main results

* `PaperLib.FunctionField.two_mul_genus_sub_two_involution`: Riemann–Hurwitz formula for
  `F / F^σ`.
* `PaperLib.FunctionField.two_mul_degree_posDivisor`,
  `PaperLib.FunctionField.two_mul_degree_negDivisor`,
  `PaperLib.FunctionField.two_mul_degree_posDivisor_sub_negDivisor`: degree identities for the
  `±1` eigenspace divisors `D_+` and `D_-`.
* `PaperLib.FunctionField.trace_riemannRochInvolution_of_highDegree`:
  `Tr(σ | L(D)) = 2⁻¹ * ∑_{P ∈ Ram(σ)} (-1)^{D(P)}` whenever `2 g_F - 1 ≤ deg(D)`.
* `PaperLib.FunctionField.trace_riemannRochInvolution_weilDifferentialCotrace`:
  `Tr(σ | L(div(Cotr(ω₀)))) = 1 - 2⁻¹ * #(Ram(σ))` for every nonzero `ω₀` on `F^σ`,
  handling both ramified and unramified (`r = 0`) covers.

## References

* M. Rosen, *Number Theory in Function Fields*, Springer GTM 210, 2002, ISBN 978-0-387-95335-9.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Springer GTM 254, 2009.
-/

public section

open TauCeti
open scoped IntermediateField

namespace PaperLib.FunctionField

section HighDegreeAndCanonicalTrace

open AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private theorem isTame_fixedField_of_involution [IsAlgClosed k] [NeZero (2 : k)]
    (hF : IsFunctionField k F) (σ : F ≃ₐ[k] F) (hσ2 : ∀ x, σ (σ x) = x)
    (hσne : σ ≠ AlgEquiv.refl) [Finite (Subgroup.zpowers σ)] (P : Place k F) :
    Place.IsTame k (IntermediateField.fixedField (Subgroup.zpowers σ)) P := by
  set E := IntermediateField.fixedField (Subgroup.zpowers σ)
  set Q := P.restrict k E
  have hPdeg : P.degree = 1 := Place.degree_eq_one_of_isAlgClosed_of_isFunctionField P hF
  have hrel : Place.relativeDegree k E P = 1 := by
    have hmul := Place.degree_eq_degree_restrict_mul_relativeDegree k E P
    rw [hPdeg] at hmul
    exact (mul_eq_one.mp hmul.symm).2
  have hfin : Module.finrank Q.ResidueField P.ResidueField = 1 := by
    rw [← Place.relativeDegree_def k E P, hrel]
  have hsep : Algebra.IsSeparable Q.ResidueField P.ResidueField := by
    have : FiniteDimensional Q.ResidueField P.ResidueField :=
      Module.finite_of_finrank_eq_succ hfin
    have hsurj : Function.Surjective (algebraMap Q.ResidueField P.ResidueField) := by
      have htop : LinearMap.range (Algebra.linearMap Q.ResidueField P.ResidueField) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          rw [LinearMap.finrank_range_of_inj (algebraMap Q.ResidueField P.ResidueField).injective,
            Module.finrank_self, hfin])
      intro y
      have hy : y ∈ LinearMap.range (Algebra.linearMap Q.ResidueField P.ResidueField) := by
        rw [htop]
        trivial
      exact hy
    refine ⟨fun y ↦ ?_⟩
    obtain ⟨a, rfl⟩ := hsurj y
    change (minpoly Q.ResidueField (algebraMap Q.ResidueField P.ResidueField a)).Separable
    rw [minpoly.eq_X_sub_C]
    exact Polynomial.separable_X_sub_C
  have he_ne : ((Place.ramificationIdx E P : ℕ) : Q.ResidueField) ≠ 0 := by
    rcases ramificationIdx_involution_eq_one_or_two σ hσ2 hσne P with h1 | h2
    · rw [h1, Nat.cast_one]
      exact one_ne_zero
    · rw [h2, Nat.cast_two]
      have h2k : (2 : k) ≠ 0 := NeZero.ne (2 : k)
      rw [← map_ofNat (algebraMap k Q.ResidueField) 2]
      exact (map_ne_zero_iff (algebraMap k Q.ResidueField)
        (algebraMap k Q.ResidueField).injective).mpr h2k
  exact (Place.isTame_iff_isSeparable_residueField k E P).mpr ⟨hsep, he_ne⟩

private theorem tameDifferent_involution_eq_ofFinset
    (hF : IsFunctionField k F) (σ : F ≃ₐ[k] F) (hσ2 : ∀ x, σ (σ x) = x)
    (hσne : σ ≠ AlgEquiv.refl) [Finite (Subgroup.zpowers σ)] :
    Divisor.tameDifferent k F (fixedField_of_involution hF σ hσ2) =
      WeilDivisor.ofFinset (ramifiedPlaces σ hσ2 hF) := by
  classical
  apply WeilDivisor.ext
  intro P
  rw [Divisor.coeff_tameDifferent, WeilDivisor.coeff_ofFinset]
  rcases ramificationIdx_involution_eq_one_or_two σ hσ2 hσne P with h1 | h2
  · have hnot : P ∉ ramifiedPlaces σ hσ2 hF := by
      rw [mem_ramifiedPlaces_iff]; omega
    simp only [h1, Nat.cast_one, sub_self, hnot, ↓reduceIte]
  · have hmem : P ∈ ramifiedPlaces σ hσ2 hF :=
      (mem_ramifiedPlaces_iff σ hσ2 hF).mpr h2
    simp only [h2, Nat.cast_ofNat, hmem, ↓reduceIte]
    norm_num

private theorem different_involution_eq_ofFinset [IsAlgClosed k] [NeZero (2 : k)]
    (hF : IsFunctionField k F) (σ : F ≃ₐ[k] F) (hσ2 : ∀ x, σ (σ x) = x)
    (hσne : σ ≠ AlgEquiv.refl) [Finite (Subgroup.zpowers σ)] :
    Divisor.different k F (fixedField_of_involution hF σ hσ2) =
      WeilDivisor.ofFinset (ramifiedPlaces σ hσ2 hF) := by
  have hE := fixedField_of_involution hF σ hσ2
  rw [← (Divisor.tameDifferent_eq_different_iff k F hE).mpr
    (fun P ↦ isTame_fixedField_of_involution hF σ hσ2 hσne P)]
  exact tameDifferent_involution_eq_ofFinset hF σ hσ2 hσne

/-- **Riemann–Hurwitz formula for a function-field involution**: over an algebraically closed
constant field `k` with `2 ≠ 0`, `2 g_F - 2 = 2 (2 g_E - 2) + #(ramifiedPlaces)`. -/
theorem two_mul_genus_sub_two_involution [IsAlgClosed k] [NeZero (2 : k)]
    (hF : IsFunctionField k F) (σ : F ≃ₐ[k] F) (hσ2 : ∀ x, σ (σ x) = x)
    (hσne : σ ≠ AlgEquiv.refl) :
    2 * (genus k F : ℤ) - 2 =
      2 * (2 * (genus k (IntermediateField.fixedField (Subgroup.zpowers σ)) : ℤ) - 2) +
        ((ramifiedPlaces σ hσ2 hF).card : ℤ) := by
  have : Finite (Subgroup.zpowers σ) := finite_zpowers_of_involution σ hσ2
  have hE : IsFunctionField k (IntermediateField.fixedField (Subgroup.zpowers σ)) :=
    fixedField_of_involution hF σ hσ2
  have : Algebra.IsSeparable (IntermediateField.fixedField (Subgroup.zpowers σ)) F :=
    isSeparable_fixedField_of_involution σ hσ2
  have hexE : IsIntegrallyClosedIn k (IntermediateField.fixedField (Subgroup.zpowers σ)) :=
    TauCeti.isIntegrallyClosedIn_of_isAlgClosed
  have hexF : IsIntegrallyClosedIn k F := TauCeti.isIntegrallyClosedIn_of_isAlgClosed
  have hhurw := TauCeti.hurwitz_genus_formula hE hF hexE hexF
  rw [Module.finrank_self, Nat.cast_one, one_mul, one_mul,
    finrank_fixedField_of_involution σ hσ2 hσne,
    different_involution_eq_ofFinset hF σ hσ2 hσne,
    Divisor.degree_eq_weilDivisorDegree_of_isAlgClosed hF,
    WeilDivisor.degree_ofFinset] at hhurw
  exact hhurw

private theorem coeff_sum_ramifiedPlaces_ite (σ : F ≃ₐ[k] F) (hσ2 : ∀ x, σ (σ x) = x)
    (hF : IsFunctionField k F) [DecidablePred (· ∈ ramifiedPlaces σ hσ2 hF)]
    (f : Place k F → ℤ) (P : Place k F) :
    (∑ Q ∈ ramifiedPlaces σ hσ2 hF, (f Q • WeilDivisor.ofPoint Q) P) =
      if P ∈ ramifiedPlaces σ hσ2 hF then f P else 0 := by
  by_cases hP : P ∈ ramifiedPlaces σ hσ2 hF
  · simp only [hP, ↓reduceIte]
    rw [Finset.sum_eq_single P]
    · change f P * WeilDivisor.coeff (WeilDivisor.ofPoint P) P = f P
      rw [WeilDivisor.coeff_ofPoint_self, mul_one]
    · intro Q _ hQP
      change f Q * WeilDivisor.coeff (WeilDivisor.ofPoint Q) P = 0
      rw [WeilDivisor.coeff_ofPoint_of_ne hQP.symm, mul_zero]
    · intro hnot
      exact absurd hP hnot
  · simp only [hP, ↓reduceIte]
    refine Finset.sum_eq_zero fun Q hQ ↦ ?_
    have hQP : Q ≠ P := fun h ↦ hP (h ▸ hQ)
    change f Q * WeilDivisor.coeff (WeilDivisor.ofPoint Q) P = 0
    rw [WeilDivisor.coeff_ofPoint_of_ne hQP.symm, mul_zero]

/-- Degree identity for `posDivisor`: `2 deg(D_+) = deg(D) - #{P ∈ Ram : D(P) odd}`. -/
theorem two_mul_degree_posDivisor [IsAlgClosed k] (hF : IsFunctionField k F)
    (σ : F ≃ₐ[k] F) (hσ2 : ∀ x, σ (σ x) = x) (hσne : σ ≠ AlgEquiv.refl)
    (D : Divisor k F) (hD : Finsupp.domCongr (Place.mapEquiv σ) D = D) :
    2 * Divisor.degree (posDivisor σ hσ2 hF D) =
      Divisor.degree D -
        ∑ P ∈ ramifiedPlaces σ hσ2 hF, (if Even (D.coeff P) then (0 : ℤ) else 1) := by
  classical
  have : Finite (Subgroup.zpowers σ) := finite_zpowers_of_involution σ hσ2
  set E := IntermediateField.fixedField (Subgroup.zpowers σ)
  have hE : IsFunctionField k E := fixedField_of_involution hF σ hσ2
  have hconorm : 2 * Divisor.degree (posDivisor σ hσ2 hF D) =
      Divisor.degree (Divisor.conorm k F (posDivisor σ hσ2 hF D)) := by
    rw [Divisor.degree_conorm_of_finrank_eq_one (k' := k) (F := E) (F' := F)
        hE (Module.finrank_self k),
      finrank_fixedField_of_involution σ hσ2 hσne]
    rfl
  have hdiff : D - Divisor.conorm k F (posDivisor σ hσ2 hF D) =
      ∑ P ∈ ramifiedPlaces σ hσ2 hF,
        (if Even (D.coeff P) then (0 : ℤ) else 1) • WeilDivisor.ofPoint P := by
    apply WeilDivisor.ext
    intro P
    rw [WeilDivisor.coeff_sub, Divisor.coeff_conorm, coeff_posDivisor σ hσ2 hF hD rfl]
    change _ = (∑ Q ∈ ramifiedPlaces σ hσ2 hF,
      (if Even (D.coeff Q) then (0 : ℤ) else 1) • WeilDivisor.ofPoint Q) P
    rw [sum_apply, coeff_sum_ramifiedPlaces_ite]
    rcases ramificationIdx_involution_eq_one_or_two σ hσ2 hσne P with h1 | h2
    · have hnot : P ∉ ramifiedPlaces σ hσ2 hF := by
        rw [mem_ramifiedPlaces_iff]; omega
      simp only [h1, Nat.cast_one, one_mul, Int.ediv_one, hnot, ↓reduceIte]
      exact sub_self _
    · have hmem : P ∈ ramifiedPlaces σ hσ2 hF :=
        (mem_ramifiedPlaces_iff σ hσ2 hF).mpr h2
      simp only [h2, hmem, ↓reduceIte]
      change D.coeff P - 2 * (D.coeff P / 2) = if Even (D.coeff P) then 0 else 1
      rcases Int.even_or_odd (D.coeff P) with hev | hodd
      · obtain ⟨m, hm⟩ := hev
        simp only [show Even (D.coeff P) from ⟨m, hm⟩, ↓reduceIte]
        omega
      · have hne : ¬ Even (D.coeff P) := Int.not_even_iff_odd.mpr hodd
        obtain ⟨m, hm⟩ := hodd
        simp only [hne, ↓reduceIte]
        omega
  have hdeg_diff := congrArg (Divisor.degree (k := k) (F := F)) hdiff
  rw [Divisor.degree_sub, map_sum] at hdeg_diff
  have hsum_deg : ∑ P ∈ ramifiedPlaces σ hσ2 hF,
      Divisor.degree ((if Even (D.coeff P) then (0 : ℤ) else 1) • WeilDivisor.ofPoint P) =
      ∑ P ∈ ramifiedPlaces σ hσ2 hF, (if Even (D.coeff P) then (0 : ℤ) else 1) := by
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [Divisor.degree_zsmul, Divisor.degree_ofPoint,
      Place.degree_eq_one_of_isAlgClosed_of_isFunctionField P hF, Nat.cast_one, mul_one]
  rw [hsum_deg] at hdeg_diff
  omega

/-- Degree identity for `negDivisor`: `2 deg(D_-) = deg(D) - #{P ∈ Ram : D(P) even}`. -/
theorem two_mul_degree_negDivisor [IsAlgClosed k] [NeZero (2 : k)] (hF : IsFunctionField k F)
    (σ : F ≃ₐ[k] F) (hσ2 : ∀ x, σ (σ x) = x) (hσne : σ ≠ AlgEquiv.refl)
    {u : Fˣ} (hu : σ (u : F) = -(u : F))
    (D : Divisor k F) (hD : Finsupp.domCongr (Place.mapEquiv σ) D = D) :
    2 * Divisor.degree (negDivisor σ hσ2 hF u D) =
      Divisor.degree D -
        ∑ P ∈ ramifiedPlaces σ hσ2 hF, (if Even (D.coeff P) then (1 : ℤ) else 0) := by
  classical
  have : Finite (Subgroup.zpowers σ) := finite_zpowers_of_involution σ hσ2
  set E := IntermediateField.fixedField (Subgroup.zpowers σ)
  have hE : IsFunctionField k E := fixedField_of_involution hF σ hσ2
  have hconorm : 2 * Divisor.degree (negDivisor σ hσ2 hF u D) =
      Divisor.degree (Divisor.conorm k F (negDivisor σ hσ2 hF u D)) := by
    rw [Divisor.degree_conorm_of_finrank_eq_one (k' := k) (F := E) (F' := F)
        hE (Module.finrank_self k),
      finrank_fixedField_of_involution σ hσ2 hσne]
    rfl
  have hdiff : D + Divisor.principal hF u - Divisor.conorm k F (negDivisor σ hσ2 hF u D) =
      ∑ P ∈ ramifiedPlaces σ hσ2 hF,
        (if Even (D.coeff P) then (1 : ℤ) else 0) • WeilDivisor.ofPoint P := by
    apply WeilDivisor.ext
    intro P
    rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_add, Divisor.coeff_principal,
      Divisor.coeff_conorm, coeff_negDivisor σ hσ2 hF hu hD rfl]
    change _ = (∑ Q ∈ ramifiedPlaces σ hσ2 hF,
      (if Even (D.coeff Q) then (1 : ℤ) else 0) • WeilDivisor.ofPoint Q) P
    rw [sum_apply, coeff_sum_ramifiedPlaces_ite]
    rcases ramificationIdx_involution_eq_one_or_two σ hσ2 hσne P with h1 | h2
    · have hnot : P ∉ ramifiedPlaces σ hσ2 hF := by
        rw [mem_ramifiedPlaces_iff]; omega
      simp only [h1, Nat.cast_one, one_mul, Int.ediv_one, hnot, ↓reduceIte]
      exact sub_self _
    · have hmem : P ∈ ramifiedPlaces σ hσ2 hF :=
        (mem_ramifiedPlaces_iff σ hσ2 hF).mpr h2
      have hodd : Odd (P.ord (u : F)) :=
        odd_ord_skew_of_ramificationIdx_eq_two σ hσ2 hσne hu h2
      obtain ⟨k₀, hk₀⟩ := hodd
      simp only [h2, hmem, ↓reduceIte]
      change D.coeff P + P.ord (u : F) - 2 * ((D.coeff P + P.ord (u : F)) / 2) =
        if Even (D.coeff P) then 1 else 0
      rcases Int.even_or_odd (D.coeff P) with hev | hoddD
      · obtain ⟨m, hm⟩ := hev
        simp only [show Even (D.coeff P) from ⟨m, hm⟩, ↓reduceIte]
        omega
      · have hne : ¬ Even (D.coeff P) := Int.not_even_iff_odd.mpr hoddD
        obtain ⟨m, hm⟩ := hoddD
        simp only [hne, ↓reduceIte]
        omega
  have hdeg_diff := congrArg (Divisor.degree (k := k) (F := F)) hdiff
  rw [Divisor.degree_sub, Divisor.degree_add, Divisor.degree_principal hF u] at hdeg_diff
  rw [add_zero, map_sum] at hdeg_diff
  have hsum_deg : ∑ P ∈ ramifiedPlaces σ hσ2 hF,
      Divisor.degree ((if Even (D.coeff P) then (1 : ℤ) else 0) • WeilDivisor.ofPoint P) =
      ∑ P ∈ ramifiedPlaces σ hσ2 hF, (if Even (D.coeff P) then (1 : ℤ) else 0) := by
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [Divisor.degree_zsmul, Divisor.degree_ofPoint,
      Place.degree_eq_one_of_isAlgClosed_of_isFunctionField P hF, Nat.cast_one, mul_one]
  rw [hsum_deg] at hdeg_diff
  omega

/-- Degree difference identity: `2 (deg(D_+) - deg(D_-)) = ∑_{P ∈ Ram} (-1)^{D(P)}`. -/
theorem two_mul_degree_posDivisor_sub_negDivisor [IsAlgClosed k] [NeZero (2 : k)]
    (hF : IsFunctionField k F) (σ : F ≃ₐ[k] F) (hσ2 : ∀ x, σ (σ x) = x)
    (hσne : σ ≠ AlgEquiv.refl) {u : Fˣ} (hu : σ (u : F) = -(u : F))
    (D : Divisor k F) (hD : Finsupp.domCongr (Place.mapEquiv σ) D = D) :
    2 * (Divisor.degree (posDivisor σ hσ2 hF D) - Divisor.degree (negDivisor σ hσ2 hF u D)) =
      ∑ P ∈ ramifiedPlaces σ hσ2 hF, ((D.coeff P).negOnePow : ℤ) := by
  have hpos := two_mul_degree_posDivisor hF σ hσ2 hσne D hD
  have hneg := two_mul_degree_negDivisor hF σ hσ2 hσne hu D hD
  have hsum : (∑ P ∈ ramifiedPlaces σ hσ2 hF, (if Even (D.coeff P) then (1 : ℤ) else 0)) -
      (∑ P ∈ ramifiedPlaces σ hσ2 hF, (if Even (D.coeff P) then (0 : ℤ) else 1)) =
      ∑ P ∈ ramifiedPlaces σ hσ2 hF, ((D.coeff P).negOnePow : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rcases Int.even_or_odd (D.coeff P) with hev | hodd
    · simp only [hev, ↓reduceIte, Int.negOnePow_even _ hev, Units.val_one]; norm_num
    · have hne : ¬ Even (D.coeff P) := Int.not_even_iff_odd.mpr hodd
      simp only [hne, ↓reduceIte, Int.negOnePow_odd _ hodd, Units.val_neg, Units.val_one]; norm_num
  omega

/-- **High-degree trace formula on `L(D)`**: over an algebraically closed field `k` with `2 ≠ 0`,
for any `σ`-invariant divisor `D` with `2 g_F - 1 ≤ deg(D)`,
`Tr(σ | L(D)) = 2⁻¹ * ∑_{P ∈ Ram(σ)} (-1)^{D(P)}`. -/
theorem trace_riemannRochInvolution_of_highDegree [IsAlgClosed k] [NeZero (2 : k)]
    (hF : IsFunctionField k F) (σ : F ≃ₐ[k] F) (hσ2 : ∀ x, σ (σ x) = x)
    (hσne : σ ≠ AlgEquiv.refl) (D : Divisor k F)
    (hD : Finsupp.domCongr (Place.mapEquiv σ) D = D)
    (hdeg : 2 * (genus k F : ℤ) - 1 ≤ Divisor.degree D) :
    LinearMap.trace k (riemannRochSpace D) (riemannRochInvolution σ D hD) =
      (2 : k)⁻¹ * ∑ P ∈ ramifiedPlaces σ hσ2 hF, (-1 : k) ^ D.coeff P := by
  obtain ⟨u, hu⟩ := exists_skew_unit_of_involution σ hσ2 hσne
  have : Finite (Subgroup.zpowers σ) := finite_zpowers_of_involution σ hσ2
  let E := IntermediateField.fixedField (Subgroup.zpowers σ)
  have hE : IsFunctionField k E := fixedField_of_involution hF σ hσ2
  have hexE : IsIntegrallyClosedIn k E := TauCeti.isIntegrallyClosedIn_of_isAlgClosed
  have hhurw := two_mul_genus_sub_two_involution hF σ hσ2 hσne
  have hpos2 := two_mul_degree_posDivisor hF σ hσ2 hσne D hD
  have hneg2 := two_mul_degree_negDivisor hF σ hσ2 hσne hu D hD
  have hle_pos : 2 * (genus k E : ℤ) - 1 ≤ Divisor.degree (posDivisor σ hσ2 hF D) := by
    have hsum_le : (∑ P ∈ ramifiedPlaces σ hσ2 hF,
        (if Even (D.coeff P) then (0 : ℤ) else 1)) ≤
        ((ramifiedPlaces σ hσ2 hF).card : ℤ) := by
      calc ∑ P ∈ ramifiedPlaces σ hσ2 hF, (if Even (D.coeff P) then (0 : ℤ) else 1)
          ≤ ∑ _P ∈ ramifiedPlaces σ hσ2 hF, (1 : ℤ) :=
            Finset.sum_le_sum fun P _ ↦ by split_ifs <;> omega
        _ = ((ramifiedPlaces σ hσ2 hF).card : ℤ) := by simp
    dsimp only [E] at *
    omega
  have hle_neg : 2 * (genus k E : ℤ) - 1 ≤ Divisor.degree (negDivisor σ hσ2 hF u D) := by
    have hsum_le : (∑ P ∈ ramifiedPlaces σ hσ2 hF,
        (if Even (D.coeff P) then (1 : ℤ) else 0)) ≤
        ((ramifiedPlaces σ hσ2 hF).card : ℤ) := by
      calc ∑ P ∈ ramifiedPlaces σ hσ2 hF, (if Even (D.coeff P) then (1 : ℤ) else 0)
          ≤ ∑ _P ∈ ramifiedPlaces σ hσ2 hF, (1 : ℤ) :=
            Finset.sum_le_sum fun P _ ↦ by split_ifs <;> omega
        _ = ((ramifiedPlaces σ hσ2 hF).card : ℤ) := by simp
    dsimp only [E] at *
    omega
  have hdim_pos :=
    Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hE hexE hle_pos
  have hdim_neg :=
    Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hE hexE hle_neg
  have htr := trace_riemannRochInvolution_eq_dim_sub_dim hF σ hσ2 hσne hu D hD
  have htr_int : LinearMap.trace k (riemannRochSpace D) (riemannRochInvolution σ D hD) =
      (((Divisor.degree (posDivisor σ hσ2 hF D) -
        Divisor.degree (negDivisor σ hσ2 hF u D) : ℤ)) : k) := by
    have hsub_z : ((Divisor.dim (posDivisor σ hσ2 hF D) : ℤ) -
        (Divisor.dim (negDivisor σ hσ2 hF u D) : ℤ)) =
        Divisor.degree (posDivisor σ hσ2 hF D) - Divisor.degree (negDivisor σ hσ2 hF u D) := by
      omega
    have hsub_k := congrArg (Int.cast (R := k)) hsub_z
    rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at hsub_k
    rw [htr, hsub_k, ← Int.cast_sub]
  have h2deg := two_mul_degree_posDivisor_sub_negDivisor hF σ hσ2 hσne hu D hD
  have h2k : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  have h2deg_k := congrArg (Int.cast (R := k)) h2deg
  push_cast at h2deg_k
  have hcast_sum : (∑ P ∈ ramifiedPlaces σ hσ2 hF, (((D.coeff P).negOnePow : ℤ) : k)) =
      ∑ P ∈ ramifiedPlaces σ hσ2 hF, (-1 : k) ^ D.coeff P := by
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    exact Int.cast_negOnePow k (D.coeff P)
  rw [hcast_sum] at h2deg_k
  rw [htr_int, eq_inv_mul_iff_mul_eq₀ h2k, Int.cast_sub]
  exact h2deg_k

private theorem domCongr_conorm_add_tameDifferent
    (hF : IsFunctionField k F) (σ : F ≃ₐ[k] F) (hσ2 : ∀ x, σ (σ x) = x)
    [Finite (Subgroup.zpowers σ)]
    (K_E : Divisor k (IntermediateField.fixedField (Subgroup.zpowers σ))) :
    Finsupp.domCongr (Place.mapEquiv σ)
        (Divisor.conorm k F K_E +
          Divisor.tameDifferent k F (fixedField_of_involution hF σ hσ2)) =
      Divisor.conorm k F K_E +
        Divisor.tameDifferent k F (fixedField_of_involution hF σ hσ2) := by
  rw [domCongr_mapEquiv_eq_self_iff]
  intro P
  rw [WeilDivisor.coeff_add, WeilDivisor.coeff_add, Divisor.coeff_conorm,
    Divisor.coeff_conorm, Divisor.coeff_tameDifferent, Divisor.coeff_tameDifferent,
    ramificationIdx_mapEquiv_involution, restrict_mapEquiv_involution]

/-- **Canonical cotrace divisor invariance**: if `K_F` is the Weil differential divisor of the
cotrace of a nonzero differential on the fixed field `E`, then `K_F` is `σ`-invariant. -/
theorem domCongr_weilDifferentialDivisor_weilDifferentialCotrace [IsAlgClosed k] [NeZero (2 : k)]
    (hF : IsFunctionField k F) (σ : F ≃ₐ[k] F) (hσ2 : ∀ x, σ (σ x) = x)
    (hσne : σ ≠ AlgEquiv.refl) [Finite (Subgroup.zpowers σ)]
    (ω₀ : ↥(weilDifferentialSpace k (IntermediateField.fixedField (Subgroup.zpowers σ))))
    (hω₀ : ω₀ ≠ 0) :
    Finsupp.domCongr (Place.mapEquiv σ)
        (weilDifferentialDivisor hF TauCeti.isIntegrallyClosedIn_of_isAlgClosed
          (weilDifferentialCotrace k F
            (fixedField_of_involution hF σ hσ2) hF ω₀).property
          (Subtype.coe_ne_coe.mpr
            ((weilDifferentialCotrace_eq_zero_iff
              (fixedField_of_involution hF σ hσ2) hF).not.mpr hω₀))) =
      weilDifferentialDivisor hF TauCeti.isIntegrallyClosedIn_of_isAlgClosed
        (weilDifferentialCotrace k F
          (fixedField_of_involution hF σ hσ2) hF ω₀).property
        (Subtype.coe_ne_coe.mpr
          ((weilDifferentialCotrace_eq_zero_iff
            (fixedField_of_involution hF σ hσ2) hF).not.mpr hω₀)) := by
  have hE := fixedField_of_involution hF σ hσ2
  have hexE : IsIntegrallyClosedIn k (IntermediateField.fixedField (Subgroup.zpowers σ)) :=
    TauCeti.isIntegrallyClosedIn_of_isAlgClosed
  have hexF : IsIntegrallyClosedIn k F := TauCeti.isIntegrallyClosedIn_of_isAlgClosed
  have hK := weilDifferentialDivisor_weilDifferentialCotrace hE hF hexE hexF ω₀ hω₀
  have hdiff_eq : Divisor.different k F hE = Divisor.tameDifferent k F hE :=
    ((Divisor.tameDifferent_eq_different_iff k F hE).mpr
      (fun P ↦ isTame_fixedField_of_involution hF σ hσ2 hσne P)).symm
  rw [weilDifferentialDivisor_congr hF TauCeti.isIntegrallyClosedIn_of_isAlgClosed rfl _ _
    (weilDifferentialCotrace k F hE hF ω₀).property
    (Subtype.coe_ne_coe.mpr ((weilDifferentialCotrace_eq_zero_iff hE hF).not.mpr hω₀))]
  rw [hK, hdiff_eq]
  exact domCongr_conorm_add_tameDifferent hF σ hσ2 _

private theorem trace_riemannRochInvolution_canonical_core [IsAlgClosed k] [NeZero (2 : k)]
    (hF : IsFunctionField k F) (σ : F ≃ₐ[k] F) (hσ2 : ∀ x, σ (σ x) = x)
    (hσne : σ ≠ AlgEquiv.refl) [Finite (Subgroup.zpowers σ)]
    (K_E : Divisor k (IntermediateField.fixedField (Subgroup.zpowers σ)))
    (K_F : Divisor k F) (hK_inv : Finsupp.domCongr (Place.mapEquiv σ) K_F = K_F)
    (hK : K_F = Divisor.conorm k F K_E +
      Divisor.tameDifferent k F (fixedField_of_involution hF σ hσ2))
    (hdegKF : Divisor.degree K_F = 2 * (genus k F : ℤ) - 2)
    (hdimKE : Divisor.dim K_E = genus k (IntermediateField.fixedField (Subgroup.zpowers σ)))
    (hdegKE : Divisor.degree K_E =
      2 * (genus k (IntermediateField.fixedField (Subgroup.zpowers σ)) : ℤ) - 2)
    (hrrKE : K_E.IsRiemannRochDivisor
      (genus k (IntermediateField.fixedField (Subgroup.zpowers σ)))) :
    LinearMap.trace k (riemannRochSpace K_F) (riemannRochInvolution σ K_F hK_inv) =
      1 - (2 : k)⁻¹ * ((ramifiedPlaces σ hσ2 hF).card : k) := by
  let E := IntermediateField.fixedField (Subgroup.zpowers σ)
  have hE := fixedField_of_involution hF σ hσ2
  have hexE : IsIntegrallyClosedIn k E := TauCeti.isIntegrallyClosedIn_of_isAlgClosed
  have hpos_eq : posDivisor σ hσ2 hF K_F = K_E := by
    apply WeilDivisor.ext
    intro Q
    set P := placeOver σ hσ2 hF Q
    have hPQ : P.restrict k E = Q := restrict_placeOver σ hσ2 hF Q
    rw [coeff_posDivisor σ hσ2 hF hK_inv hPQ, hK, WeilDivisor.coeff_add,
      Divisor.coeff_conorm, Divisor.coeff_tameDifferent, hPQ]
    rcases ramificationIdx_involution_eq_one_or_two σ hσ2 hσne P with h1 | h2
    · rw [h1]; norm_num
    · rw [h2]
      change (2 * K_E.coeff Q + (2 - 1 : ℤ)) / 2 = K_E.coeff Q
      omega
  have hdim_pos : Divisor.dim (posDivisor σ hσ2 hF K_F) = genus k E := by
    rw [hpos_eq, hdimKE]
  obtain ⟨u, hu⟩ := exists_skew_unit_of_involution σ hσ2 hσne
  have hneg2 : 2 * Divisor.degree (negDivisor σ hσ2 hF u K_F) =
      Divisor.degree K_F -
        ∑ P ∈ ramifiedPlaces σ hσ2 hF, (if Even (K_F.coeff P) then (1 : ℤ) else 0) :=
    two_mul_degree_negDivisor hF σ hσ2 hσne hu K_F hK_inv
  have hsum_zero : ∑ P ∈ ramifiedPlaces σ hσ2 hF,
      (if Even (K_F.coeff P) then (1 : ℤ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun P hP ↦ ?_
    rw [mem_ramifiedPlaces_iff] at hP
    have hKP : K_F.coeff P = 2 * K_E.coeff (P.restrict k E) + 1 := by
      rw [hK, WeilDivisor.coeff_add, Divisor.coeff_conorm, Divisor.coeff_tameDifferent, hP]
      dsimp only [E]
      omega
    have hodd : Odd (K_F.coeff P) := ⟨K_E.coeff (P.restrict k E), by rw [hKP]⟩
    have hne : ¬ Even (K_F.coeff P) := Int.not_even_iff_odd.mpr hodd
    simp only [hne, ↓reduceIte]
  have hhurw := two_mul_genus_sub_two_involution hF σ hσ2 hσne
  have hdeg_neg2 : 2 * Divisor.degree (negDivisor σ hσ2 hF u K_F) =
      2 * (2 * (genus k E : ℤ) - 2) + ((ramifiedPlaces σ hσ2 hF).card : ℤ) := by
    change 2 * Divisor.degree (negDivisor σ hσ2 hF u K_F) =
      2 * (2 * (genus k (IntermediateField.fixedField (Subgroup.zpowers σ)) : ℤ) - 2) +
        ((ramifiedPlaces σ hσ2 hF).card : ℤ)
    omega
  have htr := trace_riemannRochInvolution_eq_dim_sub_dim hF σ hσ2 hσne hu K_F hK_inv
  have h2k : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  by_cases hne : (ramifiedPlaces σ hσ2 hF).Nonempty
  · have hcard_pos : 1 ≤ (ramifiedPlaces σ hσ2 hF).card := Finset.Nonempty.card_pos hne
    have hle_neg : 2 * (genus k E : ℤ) - 1 ≤ Divisor.degree (negDivisor σ hσ2 hF u K_F) := by
      omega
    have hdim_neg :=
      Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hE hexE hle_neg
    have h2tr_z : 2 * ((Divisor.dim (posDivisor σ hσ2 hF K_F) : ℤ) -
        (Divisor.dim (negDivisor σ hσ2 hF u K_F) : ℤ)) =
        2 - ((ramifiedPlaces σ hσ2 hF).card : ℤ) := by
      omega
    have h2tr_k := congrArg (Int.cast (R := k)) h2tr_z
    push_cast at h2tr_k
    rw [htr, eq_sub_iff_add_eq]
    apply mul_left_cancel₀ h2k
    calc (2 : k) * ((Divisor.dim (posDivisor σ hσ2 hF K_F) : k) -
            (Divisor.dim (negDivisor σ hσ2 hF u K_F) : k) +
          (2 : k)⁻¹ * ((ramifiedPlaces σ hσ2 hF).card : k))
        = (2 : k) * ((Divisor.dim (posDivisor σ hσ2 hF K_F) : k) -
            (Divisor.dim (negDivisor σ hσ2 hF u K_F) : k)) +
          ((ramifiedPlaces σ hσ2 hF).card : k) := by
          rw [mul_add, ← mul_assoc, mul_inv_cancel₀ h2k, one_mul]
      _ = 2 - ((ramifiedPlaces σ hσ2 hF).card : k) +
          ((ramifiedPlaces σ hσ2 hF).card : k) := by rw [h2tr_k]
      _ = (2 : k) * 1 := by ring
  · have hemp : ramifiedPlaces σ hσ2 hF = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hcard0 : (ramifiedPlaces σ hσ2 hF).card = 0 := by rw [hemp, Finset.card_empty]
    have hgE_pos : 1 ≤ genus k E := by
      change 1 ≤ genus k (IntermediateField.fixedField (Subgroup.zpowers σ))
      omega
    have hdeg_neg_eq : Divisor.degree (negDivisor σ hσ2 hF u K_F) = 2 * (genus k E : ℤ) - 2 := by
      omega
    have hrr := (Divisor.isRiemannRochDivisor_iff.mp hrrKE) (negDivisor σ hσ2 hF u K_F)
    have hdim_sub_zero : Divisor.dim (K_E - negDivisor σ hσ2 hF u K_F) = 0 := by
      by_contra hpos
      have h1 : 1 ≤ Divisor.dim (K_E - negDivisor σ hσ2 hF u K_F) := Nat.pos_of_ne_zero hpos
      have hne_bot : riemannRochSpace (K_E - negDivisor σ hσ2 hF u K_F) ≠ ⊥ :=
        (Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hE _).mp h1
      obtain ⟨a, ha_mem, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      let z : Eˣ := Units.mk0 a ha0
      have hnonneg : 0 ≤ Divisor.principal hE z + (K_E - negDivisor σ hσ2 hF u K_F) := by
        rw [WeilDivisor.nonneg_iff]
        intro Q
        rw [WeilDivisor.coeff_add, WeilDivisor.coeff_sub, Divisor.coeff_principal]
        have haQ := (mem_riemannRochSpace_iff_neg_le_ord ha0).mp ha_mem Q
        rw [WeilDivisor.coeff_sub] at haQ
        change 0 ≤ Q.ord a + (K_E.coeff Q - (negDivisor σ hσ2 hF u K_F).coeff Q)
        omega
      have hdeg0 : Divisor.degree (Divisor.principal hE z + (K_E - negDivisor σ hσ2 hF u K_F)) =
          0 := by
        rw [Divisor.degree_add, Divisor.degree_principal hE z, zero_add, Divisor.degree_sub,
          hdegKE, hdeg_neg_eq, sub_self]
      rw [Divisor.degree_eq_weilDivisorDegree_of_isAlgClosed hE] at hdeg0
      have hzero := WeilDivisor.eq_zero_of_degree_eq_zero hnonneg hdeg0
      have hprin : Divisor.principal hE z = negDivisor σ hσ2 hF u K_F - K_E := by
        apply WeilDivisor.ext
        intro Q
        have hQ := congrArg (fun D : Divisor k E ↦ D.coeff Q) hzero
        rw [WeilDivisor.coeff_add, WeilDivisor.coeff_sub, WeilDivisor.coeff_zero] at hQ
        rw [WeilDivisor.coeff_sub]
        omega
      have hcon :
          Divisor.conorm k F (negDivisor σ hσ2 hF u K_F - K_E) = Divisor.principal hF u := by
        apply WeilDivisor.ext
        intro P
        have hP_unram : Place.ramificationIdx E P = 1 := by
          have hPnot : P ∉ ramifiedPlaces σ hσ2 hF := by rw [hemp]; simp
          rw [mem_ramifiedPlaces_iff] at hPnot
          rcases ramificationIdx_involution_eq_one_or_two σ hσ2 hσne P with h1 | h2
          · exact h1
          · exact absurd h2 hPnot
        rw [Divisor.coeff_conorm, WeilDivisor.coeff_sub,
          coeff_negDivisor σ hσ2 hF hu hK_inv rfl, hK, WeilDivisor.coeff_add,
          Divisor.coeff_conorm, Divisor.coeff_tameDifferent, hP_unram, Divisor.coeff_principal]
        simp only [Nat.cast_one, one_mul, sub_self, add_zero, Int.ediv_one, add_sub_cancel_left]
      have hprin_eq : Divisor.principal hF (Units.map (algebraMap E F : E →* F) z) =
          Divisor.principal hF u := by
        rw [← Divisor.conorm_principal k F hE hF z, hprin, hcon]
      obtain ⟨c, hc⟩ :=
        Divisor.exists_units_algebraMap_mul_of_principal_eq_of_isAlgClosed hF hprin_eq
      have haσ : σ (algebraMap E F a) = algebraMap E F a :=
        (IntermediateField.mem_fixedField_zpowers_iff σ _).mp a.property
      have hneg_a : σ (algebraMap E F a) = -algebraMap E F a := by
        change σ ((Units.map (algebraMap E F : E →* F) z : Fˣ) : F) = _
        rw [hc, map_mul, AlgEquiv.commutes, hu, mul_neg, ← hc]
        rfl
      have h2a : (2 : F) * algebraMap E F a = 0 := by
        have heq : algebraMap E F a = -algebraMap E F a := haσ.symm.trans hneg_a
        linear_combination heq
      have h2F : (2 : F) ≠ 0 := by
        rw [← map_ofNat (algebraMap k F) 2]
        exact (map_ne_zero_iff (algebraMap k F) (algebraMap k F).injective).mpr h2k
      exact ((map_ne_zero_iff (algebraMap E F) (algebraMap E F).injective).mpr ha0)
        ((mul_eq_zero.mp h2a).resolve_left h2F)
    rw [hdim_sub_zero, hdeg_neg_eq, Nat.cast_zero, add_zero] at hrr
    have hdim_neg_eq : (Divisor.dim (negDivisor σ hσ2 hF u K_F) : ℤ) = (genus k E : ℤ) - 1 := by
      omega
    rw [htr, hcard0, Nat.cast_zero, mul_zero, sub_zero]
    have hdiff_z : (Divisor.dim (posDivisor σ hσ2 hF K_F) : ℤ) -
        (Divisor.dim (negDivisor σ hσ2 hF u K_F) : ℤ) = 1 := by
      omega
    have hdiff_k := congrArg (Int.cast (R := k)) hdiff_z
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_one] at hdiff_k
    exact hdiff_k

/-- **Canonical cotrace trace formula**: for a nonzero Weil differential `ω₀` on the fixed field `E`
of an involution `σ`, `Tr(σ | L(div(Cotr(ω₀)))) = 1 - 2⁻¹ * #(ramifiedPlaces)`. -/
theorem trace_riemannRochInvolution_weilDifferentialCotrace [IsAlgClosed k] [NeZero (2 : k)]
    (hF : IsFunctionField k F) (σ : F ≃ₐ[k] F) (hσ2 : ∀ x, σ (σ x) = x)
    (hσne : σ ≠ AlgEquiv.refl) [Finite (Subgroup.zpowers σ)]
    (ω₀ : ↥(weilDifferentialSpace k (IntermediateField.fixedField (Subgroup.zpowers σ))))
    (hω₀ : ω₀ ≠ 0) :
    let K_F := weilDifferentialDivisor hF TauCeti.isIntegrallyClosedIn_of_isAlgClosed
      (weilDifferentialCotrace k F
        (fixedField_of_involution hF σ hσ2) hF ω₀).property
      (Subtype.coe_ne_coe.mpr
        ((weilDifferentialCotrace_eq_zero_iff
          (fixedField_of_involution hF σ hσ2) hF).not.mpr hω₀))
    LinearMap.trace k (riemannRochSpace K_F)
        (riemannRochInvolution σ K_F
          (domCongr_weilDifferentialDivisor_weilDifferentialCotrace hF σ hσ2 hσne ω₀ hω₀)) =
      1 - (2 : k)⁻¹ * ((ramifiedPlaces σ hσ2 hF).card : k) := by
  intro K_F
  have hE := fixedField_of_involution hF σ hσ2
  have hexE : IsIntegrallyClosedIn k (IntermediateField.fixedField (Subgroup.zpowers σ)) :=
    TauCeti.isIntegrallyClosedIn_of_isAlgClosed
  have hexF : IsIntegrallyClosedIn k F := TauCeti.isIntegrallyClosedIn_of_isAlgClosed
  have hω₀' : (ω₀ : Module.Dual k
      ↥(repartitionSpace k (IntermediateField.fixedField (Subgroup.zpowers σ)))) ≠ 0 :=
    Subtype.coe_ne_coe.mpr hω₀
  have hK_raw := weilDifferentialDivisor_weilDifferentialCotrace hE hF hexE hexF ω₀ hω₀
  have hdiff_eq : Divisor.different k F hE = Divisor.tameDifferent k F hE :=
    ((Divisor.tameDifferent_eq_different_iff k F hE).mpr
      (fun P ↦ isTame_fixedField_of_involution hF σ hσ2 hσne P)).symm
  have hK : K_F = Divisor.conorm k F (weilDifferentialDivisor hE hexE ω₀.property hω₀') +
      Divisor.tameDifferent k F hE := by
    rw [show K_F = weilDifferentialDivisor hF hexF (weilDifferentialCotrace k F hE hF ω₀).property
      (Subtype.coe_ne_coe.mpr ((weilDifferentialCotrace_eq_zero_iff hE hF).not.mpr hω₀)) from
        weilDifferentialDivisor_congr hF TauCeti.isIntegrallyClosedIn_of_isAlgClosed rfl _ _ _ _,
      hK_raw, hdiff_eq]
  exact trace_riemannRochInvolution_canonical_core hF σ hσ2 hσne
    (weilDifferentialDivisor hE hexE ω₀.property hω₀') K_F
    (domCongr_weilDifferentialDivisor_weilDifferentialCotrace hF σ hσ2 hσne ω₀ hω₀)
    hK (degree_weilDifferentialDivisor hF TauCeti.isIntegrallyClosedIn_of_isAlgClosed _ _)
    (dim_weilDifferentialDivisor hE hexE ω₀.property hω₀')
    (degree_weilDifferentialDivisor hE hexE ω₀.property hω₀')
    (isRiemannRochDivisor_weilDifferentialDivisor hE hexE ω₀.property hω₀')

end HighDegreeAndCanonicalTrace

section InvolutionWitness

open AlgebraicGeometry

/- Non-degenerate witness on `RatFunc ℂ` under the involution `σ(X) = -X`:
`σ` has exactly two ramified places (`0` and `∞`), and `Tr(σ | L(2 • ∞)) = 1`,
`Tr(σ | L(1 • ∞)) = 0`. -/
example :
    let σ : RatFunc ℂ ≃ₐ[ℂ] RatFunc ℂ :=
      IsFractionRing.algEquivOfAlgEquiv
        (AlgEquiv.ofAlgHom
          (Polynomial.aeval (-Polynomial.X : Polynomial ℂ))
          (Polynomial.aeval (-Polynomial.X : Polynomial ℂ))
          (Polynomial.algHom_ext (by simp))
          (Polynomial.algHom_ext (by simp)))
    let D₂ : Divisor ℂ (RatFunc ℂ) := (2 : ℤ) • WeilDivisor.ofPoint (Place.infty ℂ)
    let D₁ : Divisor ℂ (RatFunc ℂ) := (1 : ℤ) • WeilDivisor.ofPoint (Place.infty ℂ)
    (∃ hD₂ : Finsupp.domCongr (Place.mapEquiv σ) D₂ = D₂,
      LinearMap.trace ℂ (riemannRochSpace D₂) (riemannRochInvolution σ D₂ hD₂) = 1) ∧
    (∃ hD₁ : Finsupp.domCongr (Place.mapEquiv σ) D₁ = D₁,
      LinearMap.trace ℂ (riemannRochSpace D₁) (riemannRochInvolution σ D₁ hD₁) = 0) := by
  classical
  let negPoly : Polynomial ℂ ≃ₐ[ℂ] Polynomial ℂ :=
    AlgEquiv.ofAlgHom
      (Polynomial.aeval (-Polynomial.X : Polynomial ℂ))
      (Polynomial.aeval (-Polynomial.X : Polynomial ℂ))
      (Polynomial.algHom_ext (by simp))
      (Polynomial.algHom_ext (by simp))
  let σ : RatFunc ℂ ≃ₐ[ℂ] RatFunc ℂ := IsFractionRing.algEquivOfAlgEquiv negPoly
  have hσX : σ (RatFunc.X : RatFunc ℂ) = -(RatFunc.X : RatFunc ℂ) := by
    change IsFractionRing.algEquivOfAlgEquiv negPoly
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X) = _
    rw [IsFractionRing.algEquivOfAlgEquiv_algebraMap]
    simp [negPoly, RatFunc.algebraMap_X]
  have hσ2 : ∀ x : RatFunc ℂ, σ (σ x) = x := by
    intro x
    have hinv : negPoly.symm = negPoly := rfl
    change (IsFractionRing.algEquivOfAlgEquiv negPoly)
      ((IsFractionRing.algEquivOfAlgEquiv negPoly) x) = x
    conv_lhs => arg 1; rw [← hinv, ← IsFractionRing.algEquivOfAlgEquiv_symm negPoly]
    exact AlgEquiv.apply_symm_apply _ x
  have hσne : σ ≠ AlgEquiv.refl := fun h ↦ by
    have hX := congrArg (fun e : RatFunc ℂ ≃ₐ[ℂ] RatFunc ℂ ↦ e (RatFunc.X : RatFunc ℂ)) h
    rw [hσX] at hX
    change -(RatFunc.X : RatFunc ℂ) = RatFunc.X at hX
    have h2X : (2 : RatFunc ℂ) * RatFunc.X = 0 := by linear_combination -hX
    exact (mul_eq_zero.mp h2X).elim (by norm_num) RatFunc.X_ne_zero
  have hσ_infty : Place.mapEquiv σ (Place.infty ℂ) = Place.infty ℂ := by
    rw [← Place.X_notMem_integers_iff_eq_infty]
    intro hmem
    have hsymm : σ.symm = σ := AlgEquiv.ext fun x ↦ (σ.symm_apply_eq).mpr (hσ2 x).symm
    have hnegX : -(RatFunc.X : RatFunc ℂ) ∈ (Place.infty ℂ).integers := by
      rwa [Place.mapEquiv_apply, Place.mem_integers_map_iff, hsymm, hσX] at hmem
    have hX : (RatFunc.X : RatFunc ℂ) ∈ (Place.infty ℂ).integers := by
      simpa using neg_mem hnegX
    exact (Place.X_notMem_integers_iff_eq_infty.mpr rfl) hX
  have hσ_zero : Place.mapEquiv σ (Place.adicOfIrreducible (Polynomial.irreducible_X (R := ℂ))) =
      Place.adicOfIrreducible (Polynomial.irreducible_X (R := ℂ)) := by
    have hsymm : σ.symm = σ := AlgEquiv.ext fun x ↦ (σ.symm_apply_eq).mpr (hσ2 x).symm
    set P₀ := Place.adicOfIrreducible (Polynomial.irreducible_X (R := ℂ))
    have hdeg1 : (Place.mapEquiv σ P₀).degree = 1 :=
      Place.degree_eq_one_of_isAlgClosed_of_isFunctionField _ (IsFunctionField.ratFunc ℂ)
    rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hdeg1 with hinf | ⟨a, ha⟩
    · exfalso
      have hX_mem : (RatFunc.X : RatFunc ℂ) ∈ P₀.integers :=
        Place.X_mem_integers_adicOfIrreducible _
      have hX_not : (RatFunc.X : RatFunc ℂ) ∉ (Place.mapEquiv σ P₀).integers := by
        rw [hinf]
        exact Place.X_notMem_integers_iff_eq_infty.mpr rfl
      apply hX_not
      rw [Place.mapEquiv_apply, Place.mem_integers_map_iff, hsymm, hσX]
      exact neg_mem hX_mem
    · have ha0 : a = 0 := by
        have hlt1 : P₀.valuation (RatFunc.X : RatFunc ℂ) < 1 := by
          have hord : P₀.ord (RatFunc.X : RatFunc ℂ) = 1 := by
            have := TauCeti.Divisor.coeff_principal (IsFunctionField.ratFunc ℂ)
              (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) P₀
            rw [TauCeti.Divisor.principal_X, WeilDivisor.coeff_sub,
              WeilDivisor.coeff_ofPoint_self,
              WeilDivisor.coeff_ofPoint_of_ne (Place.adicOfIrreducible_ne_infty _),
              sub_zero] at this
            exact this.symm
          rw [P₀.valuation_eq_exp_neg_ord RatFunc.X_ne_zero, hord]
          simp
        have hlt2 :
            (Place.mapEquiv σ P₀).valuation (RatFunc.X - algebraMap ℂ (RatFunc ℂ) a) < 1 := by
          rw [ha]
          have hord : (Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)).ord
              (RatFunc.X - algebraMap ℂ (RatFunc ℂ) a) = 1 := by
            have hu := Place.isUniformizer_adicOfIrreducible (Polynomial.irreducible_X_sub_C a)
            rw [Place.isUniformizer_iff_ord_eq_one] at hu
            simp only [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C] at hu
            exact hu
          have hne0 : (RatFunc.X - algebraMap ℂ (RatFunc ℂ) a : RatFunc ℂ) ≠ 0 := by
            intro h
            have h0 := congrArg (fun x : RatFunc ℂ ↦
              (Place.infty ℂ).valuation x) (sub_eq_zero.mp h)
            have hx : (Place.infty ℂ).valuation (RatFunc.X : RatFunc ℂ) = WithZero.exp 1 := by
              rw [Place.valuation_infty_apply RatFunc.X_ne_zero]; simp
            have hc : (Place.infty ℂ).valuation (algebraMap ℂ (RatFunc ℂ) a) ≤ 1 := by
              by_cases ha' : a = 0
              · simp [ha']
              · rw [(Place.infty ℂ).isTrivialOn.eq_one a ha']
            rw [hx] at h0
            rw [← h0] at hc
            exact not_lt_of_ge hc (by simp)
          rw [Place.valuation_eq_exp_neg_ord _ hne0, hord]
          simp
        have hlt2' : (Place.map σ P₀).valuation
            (σ (-(RatFunc.X : RatFunc ℂ) - algebraMap ℂ (RatFunc ℂ) a)) < 1 := by
          have heq : σ (-(RatFunc.X : RatFunc ℂ) - algebraMap ℂ (RatFunc ℂ) a) =
              RatFunc.X - algebraMap ℂ (RatFunc ℂ) a := by
            rw [map_sub, map_neg, hσX, neg_neg, AlgEquiv.commutes]
          rw [heq, ← Place.mapEquiv_apply]
          exact hlt2
        rw [Place.valuation_map_apply] at hlt2'
        have hlt_a : P₀.valuation (algebraMap ℂ (RatFunc ℂ) a) < 1 := by
          have heq : algebraMap ℂ (RatFunc ℂ) a =
              -(RatFunc.X : RatFunc ℂ) -
                (-(RatFunc.X : RatFunc ℂ) - algebraMap ℂ (RatFunc ℂ) a) := by ring
          rw [heq]
          exact lt_of_le_of_lt (P₀.valuation.map_sub_le (le_max_left _ _) (le_max_right _ _))
            (max_lt (by rw [Valuation.map_neg]; exact hlt1) hlt2')
        by_contra hne
        have h1 : P₀.valuation (algebraMap ℂ (RatFunc ℂ) a) = 1 := P₀.isTrivialOn.eq_one a hne
        rw [h1] at hlt_a
        exact lt_irrefl 1 hlt_a
      subst ha0
      rw [ha, Place.adicOfIrreducible_eq_adicOfIrreducible_iff]
      simp
  have hram_eq : ramifiedPlaces σ hσ2 (IsFunctionField.ratFunc ℂ) =
      {Place.infty ℂ, Place.adicOfIrreducible (Polynomial.irreducible_X (R := ℂ))} := by
    have : Finite (Subgroup.zpowers σ) := finite_zpowers_of_involution σ hσ2
    ext P
    rw [mem_ramifiedPlaces_iff,
      ← mapEquiv_involution_eq_self_iff_ramificationIdx_eq_two
        (IsFunctionField.ratFunc ℂ) σ hσ2 hσne P,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hfix
      have hdeg1 : P.degree = 1 :=
        Place.degree_eq_one_of_isAlgClosed_of_isFunctionField P (IsFunctionField.ratFunc ℂ)
      rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hdeg1 with rfl | ⟨a, rfl⟩
      · exact Or.inl rfl
      · right
        have ha0 : a = 0 := by
          set Pa := Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)
          have hne0 : (RatFunc.X - algebraMap ℂ (RatFunc ℂ) a : RatFunc ℂ) ≠ 0 := by
            intro h
            have h0 := congrArg (fun x : RatFunc ℂ ↦
              (Place.infty ℂ).valuation x) (sub_eq_zero.mp h)
            have hx : (Place.infty ℂ).valuation (RatFunc.X : RatFunc ℂ) = WithZero.exp 1 := by
              rw [Place.valuation_infty_apply RatFunc.X_ne_zero]; simp
            have hc : (Place.infty ℂ).valuation (algebraMap ℂ (RatFunc ℂ) a) ≤ 1 := by
              by_cases ha' : a = 0
              · simp [ha']
              · rw [(Place.infty ℂ).isTrivialOn.eq_one a ha']
            rw [hx] at h0; rw [← h0] at hc; exact not_lt_of_ge hc (by simp)
          have hord : Pa.ord (RatFunc.X - algebraMap ℂ (RatFunc ℂ) a) = 1 := by
            have hu := Place.isUniformizer_adicOfIrreducible (Polynomial.irreducible_X_sub_C a)
            rw [Place.isUniformizer_iff_ord_eq_one] at hu
            simp only [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C] at hu
            exact hu
          have hlt1 : Pa.valuation (RatFunc.X - algebraMap ℂ (RatFunc ℂ) a) < 1 := by
            rw [Pa.valuation_eq_exp_neg_ord hne0, hord]; simp
          have hlt2 : Pa.valuation (-(RatFunc.X : RatFunc ℂ) - algebraMap ℂ (RatFunc ℂ) a) < 1 := by
            have hv : (Place.map σ Pa).valuation
                (σ (-(RatFunc.X : RatFunc ℂ) - algebraMap ℂ (RatFunc ℂ) a)) < 1 := by
              have heq : σ (-(RatFunc.X : RatFunc ℂ) - algebraMap ℂ (RatFunc ℂ) a) =
                  RatFunc.X - algebraMap ℂ (RatFunc ℂ) a := by
                rw [map_sub, map_neg, hσX, neg_neg, AlgEquiv.commutes]
              rw [heq, ← Place.mapEquiv_apply, hfix]
              exact hlt1
            rwa [Place.valuation_map_apply] at hv
          have hlt2a : Pa.valuation (algebraMap ℂ (RatFunc ℂ) (2 * a)) < 1 := by
            have heq : algebraMap ℂ (RatFunc ℂ) (2 * a) =
                -(RatFunc.X - algebraMap ℂ (RatFunc ℂ) a) -
                  (-(RatFunc.X : RatFunc ℂ) - algebraMap ℂ (RatFunc ℂ) a) := by
              rw [map_mul, map_ofNat]
              ring
            rw [heq]
            exact lt_of_le_of_lt (Pa.valuation.map_sub_le (le_max_left _ _) (le_max_right _ _))
              (max_lt (by rw [Valuation.map_neg]; exact hlt1) hlt2)
          by_contra ha_ne
          have h2a_ne : (2 * a : ℂ) ≠ 0 := mul_ne_zero (by norm_num) ha_ne
          have h1 := Pa.isTrivialOn.eq_one (2 * a) h2a_ne
          rw [h1] at hlt2a
          exact lt_irrefl 1 hlt2a
        subst ha0
        rw [Place.adicOfIrreducible_eq_adicOfIrreducible_iff]
        simp
    · rintro (rfl | rfl)
      · exact hσ_infty
      · exact hσ_zero
  have hdisj : Place.infty ℂ ≠ Place.adicOfIrreducible (Polynomial.irreducible_X (R := ℂ)) :=
    (Place.adicOfIrreducible_ne_infty _).symm
  let D₂ : Divisor ℂ (RatFunc ℂ) := (2 : ℤ) • WeilDivisor.ofPoint (Place.infty ℂ)
  let D₁ : Divisor ℂ (RatFunc ℂ) := (1 : ℤ) • WeilDivisor.ofPoint (Place.infty ℂ)
  have hD₂ : Finsupp.domCongr (Place.mapEquiv σ) D₂ = D₂ := by
    rw [domCongr_mapEquiv_eq_self_iff]
    intro P
    by_cases hP : P = Place.infty ℂ
    · subst hP; rw [hσ_infty]
    · have hσP : Place.mapEquiv σ P ≠ Place.infty ℂ := fun h ↦
        hP ((Place.mapEquiv σ).injective (h.trans hσ_infty.symm))
      simp only [D₂, WeilDivisor.coeff_zsmul]
      rw [WeilDivisor.coeff_ofPoint_of_ne hP, WeilDivisor.coeff_ofPoint_of_ne hσP]
  have hD₁ : Finsupp.domCongr (Place.mapEquiv σ) D₁ = D₁ := by
    rw [domCongr_mapEquiv_eq_self_iff]
    intro P
    by_cases hP : P = Place.infty ℂ
    · subst hP; rw [hσ_infty]
    · have hσP : Place.mapEquiv σ P ≠ Place.infty ℂ := fun h ↦
        hP ((Place.mapEquiv σ).injective (h.trans hσ_infty.symm))
      simp only [D₁, WeilDivisor.coeff_zsmul]
      rw [WeilDivisor.coeff_ofPoint_of_ne hP, WeilDivisor.coeff_ofPoint_of_ne hσP]
  have hg : genus ℂ (RatFunc ℂ) = 0 := genus_ratFunc ℂ
  have hdeg₂ : 2 * (genus ℂ (RatFunc ℂ) : ℤ) - 1 ≤ Divisor.degree D₂ := by
    rw [hg, Divisor.degree_zsmul, Divisor.degree_ofPoint, Place.degree_infty]; norm_num
  have hdeg₁ : 2 * (genus ℂ (RatFunc ℂ) : ℤ) - 1 ≤ Divisor.degree D₁ := by
    rw [hg, Divisor.degree_zsmul, Divisor.degree_ofPoint, Place.degree_infty]; norm_num
  refine ⟨⟨hD₂, ?_⟩, ⟨hD₁, ?_⟩⟩
  · rw [trace_riemannRochInvolution_of_highDegree (IsFunctionField.ratFunc ℂ) σ hσ2 hσne D₂ hD₂
      hdeg₂, hram_eq, Finset.sum_pair hdisj]
    have hc1 : D₂.coeff (Place.infty ℂ) = 2 := by
      simp [D₂, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self]
    have hc2 : D₂.coeff (Place.adicOfIrreducible (Polynomial.irreducible_X (R := ℂ))) = 0 := by
      simp [D₂, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hdisj.symm]
    rw [hc1, hc2]
    norm_num
  · rw [trace_riemannRochInvolution_of_highDegree (IsFunctionField.ratFunc ℂ) σ hσ2 hσne D₁ hD₁
      hdeg₁, hram_eq, Finset.sum_pair hdisj]
    have hc1 : D₁.coeff (Place.infty ℂ) = 1 := by
      simp [D₁, WeilDivisor.coeff_ofPoint_self]
    have hc2 : D₁.coeff (Place.adicOfIrreducible (Polynomial.irreducible_X (R := ℂ))) = 0 := by
      simp [D₁, WeilDivisor.coeff_ofPoint_of_ne hdisj.symm]
    rw [hc1, hc2]
    norm_num

end InvolutionWitness

end PaperLib.FunctionField
