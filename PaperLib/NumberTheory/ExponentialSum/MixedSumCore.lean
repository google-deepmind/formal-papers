module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.MulChar.Basic

import PaperLib.NumberTheory.ExponentialSum.ArtinSchreierBound
import PaperLib.NumberTheory.ExponentialSum.MonicLSeries
import PaperLib.NumberTheory.ExponentialSum.KummerCover
import PaperLib.NumberTheory.FunctionField.ZetaSeries
import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.RingTheory.Valuation.Discrete.PowerSubSelf

/-!
# Curve-RH Core Bounds for Mixed Rational Character Sums over Finite Fields

This module proves the two curve-Riemann-Hypothesis core bounds for mixed multiplicative-additive
rational character sums over an arbitrary finite field $F$ (`[Field F] [Fintype F]`):

1. **Pure multiplicative core (`ExponentialSum.norm_sum_mulChar_mul_add_inv_le_of_ne_one`)**:
   for $\psi_2 \ne 1$,
   $$
     \left\|\sum_{x \in F^\times} \psi_1(x) \psi_2(x + x^{-1})\right\|
       \le (\mathrm{char}\,F = 2 ? 1 : 2)\,\sqrt{|F|}.
   $$
2. **Mixed Artin–Schreier core (`norm_sum_addChar_kloosterman_mul_mulChar_le_of_ne_one`)**:
   for $\psi_2 \ne 1$, $\chi \ne 1$, $u \ne 0$, and arbitrary $v \in F$,
   $$
     \left\|\sum_{x \in F^\times} \chi(u x + v x^{-1}) \psi_1(x) \psi_2(x + x^{-1})\right\|
       \le D\,\sqrt{|F|},
   $$
   where $D = (\mathrm{char}\,F = 2 ? 2 : 3)$ if $v = 0$ and $D = (\mathrm{char}\,F = 2 ? 3 : 4)$
   if $v \ne 0$.

## Main declarations

- `ExponentialSum.norm_addChar_eq_one`
- `ExponentialSum.norm_sum_mulChar_mul_add_inv_le_of_ne_one`
- `ExponentialSum.norm_sum_addChar_kloosterman_mul_mulChar_le_of_ne_one`
-/

@[expose] public section

open Polynomial Finset TauCeti
open scoped BigOperators IntermediateField PowerSeries

namespace ExponentialSum

/-! ### 1. Bad-place finsets, Galois ramification, and Curve RH root helpers -/

section GlobalHelpers

variable {F : Type*} [Field F]

private lemma norm_traceAddChar_eq_one (p : ℕ) [Fact p.Prime] [CharP F p] (x : F) :
    ‖(FiniteField.traceAddChar p F x : ℂ)‖ = 1 := by
  have hpow : (FiniteField.traceAddChar p F x : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero F p, zero_mul,
      AddChar.map_zero_eq_one]
  have hn : ‖(FiniteField.traceAddChar p F x : ℂ)‖ ^ p = 1 := by
    rw [← norm_pow, hpow, norm_one]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (pow_lt_one₀ (norm_nonneg _) hlt (Fact.out : p.Prime).ne_zero).ne hn
  · exact (one_lt_pow₀ hgt (Fact.out : p.Prime).ne_zero).ne' hn

/-- Every complex-valued additive character of a finite field takes unit-modulus values. -/
theorem norm_addChar_eq_one [Finite F] (χ : AddChar F ℂ) (x : F) : ‖(χ x : ℂ)‖ = 1 := by
  set p := ringChar F
  have _ : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have _ : CharP F p := ringChar.charP F
  obtain ⟨c, rfl, _⟩ := exists_mulShift_traceAddChar_eq p χ
  exact norm_traceAddChar_eq_one p (c * x)

private lemma kummer_char_pair_ne_one_of_mem_Ico {η : MulChar F ℂ} {c₁ c₂ j : ℕ}
    (hgcd : Nat.gcd (orderOf η) (Nat.gcd c₁ c₂) = 1) (hj : j ∈ Ico 1 (orderOf η)) :
    ((η ^ c₂) ^ j ≠ 1) ∨ ((η ^ c₁) ^ j ≠ 1) := by
  by_contra h; push Not at h; obtain ⟨h2, h1⟩ := h
  rw [← pow_mul] at h1 h2
  have hd1 : orderOf η ∣ c₁ * j := orderOf_dvd_of_pow_eq_one h1
  have hd2 : orderOf η ∣ c₂ * j := orderOf_dvd_of_pow_eq_one h2
  have hdg : orderOf η ∣ Nat.gcd c₁ c₂ * j := by
    rw [← Nat.gcd_mul_right]; exact Nat.dvd_gcd hd1 hd2
  have hdj : orderOf η ∣ j := Nat.Coprime.dvd_of_dvd_mul_left hgcd hdg
  have ⟨hj1, hjd⟩ := mem_Ico.mp hj
  have := Nat.le_of_dvd (by omega) hdj; omega

variable [Fintype F]

variable (F) in
private noncomputable def badPlacesFinset :
    Finset (Place F (RatFunc F)) := by
  classical
  let _ := Classical.decEq (Place F (RatFunc F))
  refine insert (Place.infty F) (insert (Place.adicOfIrreducible (irreducible_X (R := F))) ?_)
  exact ((monicIrredsLe F 2).filter (fun q ↦ q ∣ (X ^ 2 + 1 : F[X]))).attach.image fun q ↦
    Place.adicOfIrreducible (mem_monicIrredsLe.mp (mem_filter.mp q.property).1).2.1

private lemma mem_badPlacesFinset_iff (P : Place F (RatFunc F)) :
    P ∈ badPlacesFinset F ↔ P ∈ ratFuncBadPlaces F := by
  classical
  simp only [badPlacesFinset, mem_insert, mem_image, mem_attach, true_and, Subtype.exists,
    mem_filter, mem_monicIrredsLe, mem_ratFuncBadPlaces_iff]
  constructor
  · rintro (rfl | rfl | ⟨q, ⟨⟨_, hqi, _⟩, hdvd⟩, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨q, hqi, hdvd, rfl⟩)
  · rintro (rfl | rfl | ⟨q, hqi, hdvd, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · refine Or.inr (Or.inr ?_)
      set q' : F[X] := q * C q.leadingCoeff⁻¹
      have hq'm : q'.Monic := monic_mul_leadingCoeff_inv hqi.ne_zero
      have hass : Associated q' q := by
        have hu : IsUnit (C q.leadingCoeff⁻¹ : F[X]) :=
          isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hqi.ne_zero)))
        exact ⟨hu.unit⁻¹, by simp [q', mul_assoc]⟩
      have hq'i : Irreducible q' := hass.symm.irreducible hqi
      have hq'd : q' ∣ X ^ 2 + 1 := hass.dvd_iff_dvd_left.mpr hdvd
      have hq'deg : q'.natDegree ≤ 2 := by
        have h := natDegree_le_of_dvd hq'd monic_X_sq_add_one.ne_zero
        rwa [natDegree_X_sq_add_one] at h
      exact ⟨q', ⟨⟨hq'm, hq'i, hq'deg⟩, hq'd⟩,
        (Place.adicOfIrreducible_eq_adicOfIrreducible_iff hq'i hqi).mpr hass⟩

private lemma norm_le_sqrt_of_eval_zetaPoly {K : Type*} [Field K] [Algebra F K]
    (hK : IsFunctionField F K) (hex : IsIntegrallyClosedIn F K) {ω : ℂ}
    (h0 : ((zetaPolynomial F K).map (Int.castRingHom ℂ)).eval ω⁻¹ = 0) :
    ‖ω‖ ≤ Real.sqrt (Fintype.card F) := by
  have haev : aeval ω⁻¹ (zetaPolynomial F K) = 0 := by
    rw [aeval_def, ← eval_map]; exact h0
  have hnorm := norm_eq_inv_sqrt_of_aeval_zetaPolynomial_eq_zero hK hex haev
  rw [norm_inv, inv_inj, Nat.card_eq_fintype_card] at hnorm
  exact hnorm.le

private lemma norm_le_sqrt_of_eval_one_sub_C_mul_X_pow {d : ℕ} (hd : 0 < d) {ζ ω : ℂ}
    (hζ : ‖ζ‖ = 1) (h0 : (1 - C ζ * (X : ℂ[X]) ^ d).eval ω⁻¹ = 0) :
    ‖ω‖ ≤ Real.sqrt (Fintype.card F) := by
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X, sub_eq_zero] at h0
  have h1 : ‖ω⁻¹‖ ^ d = 1 := by
    have hn := congrArg norm h0.symm
    rwa [norm_mul, hζ, one_mul, norm_pow, norm_one] at hn
  have hnorm_inv : ‖ω⁻¹‖ = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (pow_lt_one₀ (norm_nonneg _) hlt hd.ne').ne h1
    · exact (one_lt_pow₀ hgt hd.ne').ne' h1
  rw [norm_inv, inv_eq_one] at hnorm_inv
  exact hnorm_inv ▸ Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α := F))

private lemma kummer_ramificationIdx_not_dvd_char {d c₁ c₂ : ℕ}
    (hd_pos : 0 < d) (hd : d ∣ Fintype.card F - 1)
    [Fact (Irreducible (X ^ d - C (ratFuncKummerElement F c₁ c₂) : (RatFunc F)[X]))]
    (Q : Place F (AdjoinRoot (X ^ d - C (ratFuncKummerElement F c₁ c₂) : (RatFunc F)[X]))) :
    ¬ ringChar F ∣ Q.ramificationIdx (RatFunc F) := by
  set u := ratFuncKummerElement F c₁ c₂
  let K := AdjoinRoot (X ^ d - C u : (RatFunc F)[X])
  set y : K := AdjoinRoot.root (X ^ d - C u : (RatFunc F)[X])
  have _ : NeZero d := ⟨hd_pos.ne'⟩
  have hmon : (X ^ d - C u : (RatFunc F)[X]).Monic := monic_X_pow_sub_C u hd_pos.ne'
  have hy_pow : y ^ d = algebraMap (RatFunc F) K u := by
    have h0 := AdjoinRoot.eval₂_root (X ^ d - C u : (RatFunc F)[X])
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h0; exact sub_eq_zero.mp h0
  have hgen : (RatFunc F)⟮y⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
  have _ : FiniteDimensional (RatFunc F) K := (AdjoinRoot.powerBasis hmon.ne_zero).finite
  have hfin : Module.finrank (RatFunc F) K = d := by
    rw [(AdjoinRoot.powerBasis hmon.ne_zero).finrank, AdjoinRoot.powerBasis_dim hmon.ne_zero,
      natDegree_X_pow_sub_C]
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_dvd_card_sub_one (F := F) hd_pos hd
  have hζ_rf : IsPrimitiveRoot (algebraMap F (RatFunc F) ζ) d :=
    hζ.map_of_injective (algebraMap F (RatFunc F)).injective
  have _ : IsGalois (RatFunc F) K := isGalois_of_pow_eq_of_adjoin_eq_top hζ_rf hy_pow hgen
  have hfund := Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank
    (k := F) (F := RatFunc F) Q
  have hedvd : Q.ramificationIdx (RatFunc F) ∣ d := by
    have h1 : Q.ramificationIdx (RatFunc F) ∣ Module.finrank (RatFunc F) K := by
      rw [← hfund]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    rwa [hfin] at h1
  intro hpe
  exact natCast_ne_zero_of_dvd_card_sub_one hd ((ringChar.spec F d).mpr (hpe.trans hedvd))

private lemma good_finite_place_trace_sum_ratFunc (χ : AddChar F ℂ) (u v : F) {n : ℕ} (hn : 0 < n) :
    let hF : IsFunctionField F (RatFunc F) := IsFunctionField.ratFunc F
    let fF : RatFunc F := RatFunc.C u * RatFunc.X + RatFunc.C v * RatFunc.X⁻¹
    let _ := Classical.decEq (Place F (RatFunc F))
    (∑ P ∈ (Place.finite_setOf_degree_le hF n).toFinset.filter (· ∉ badPlacesFinset F),
      if P.degree ∣ n then
        (P.degree : ℂ) * (χ (((n / P.degree : ℕ) : F) * placeFieldTraceEval P fF) : ℂ) else 0) =
      monicTraceSum (ratMixedWeight 1 1 χ u v) n := by
  intro hF fF hdec; classical
  let _ : DecidableEq (Place F (RatFunc F)) := hdec
  set T_F := (Place.finite_setOf_degree_le hF n).toFinset.filter (· ∉ badPlacesFinset F)
  let toPoly : Place F (RatFunc F) → F[X] := fun P ↦
    match (Place.ratFuncEquivMonicIrreducible F).symm P with
    | none => 0 | some q => q.val
  have htoPoly : ∀ P : Place F (RatFunc F), P ∉ badPlacesFinset F →
      ∃ (q : F[X]) (_ : q.Monic) (hqi : Irreducible q),
        toPoly P = q ∧ P = Place.adicOfIrreducible hqi := fun P hP ↦ by
    have hPbad := mt (mem_badPlacesFinset_iff P).mpr hP
    have hne : P ≠ Place.infty F := fun h ↦ hPbad (Or.inl h)
    rcases hopt : (Place.ratFuncEquivMonicIrreducible F).symm P with _ | ⟨q, hqm, hqi⟩
    · have := congrArg (Place.ratFuncEquivMonicIrreducible F) hopt
      rw [Equiv.apply_symm_apply, Place.ratFuncEquivMonicIrreducible_none] at this
      exact absurd this hne
    · have := congrArg (Place.ratFuncEquivMonicIrreducible F) hopt
      rw [Equiv.apply_symm_apply, Place.ratFuncEquivMonicIrreducible_some] at this
      exact ⟨q, hqm, hqi, by simp [toPoly, hopt], this⟩
  rw [monicTraceSum_def, ← sum_fiberwise_of_maps_to (t := monicIrredsLe F n) (g := toPoly)
    fun P hP ↦ by
      obtain ⟨hPdeg, hPnot⟩ := mem_filter.mp hP
      obtain ⟨q, hqm, hqi, hto, hPeq⟩ := htoPoly P hPnot
      rw [hto, mem_monicIrredsLe]
      exact ⟨hqm, hqi, by
        rw [← Place.degree_adicOfIrreducible hqi, ← hPeq]
        exact (Set.Finite.mem_toFinset _).mp hPdeg⟩]
  refine sum_congr rfl fun q hq ↦ ?_
  obtain ⟨hqm, hqi, hqle⟩ := mem_monicIrredsLe.mp hq
  set P := Place.adicOfIrreducible hqi
  have hP_deg : P.degree = q.natDegree := Place.degree_adicOfIrreducible hqi
  have hq_pos : 0 < q.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hqi)
  by_cases hbad : q.coeff 0 = 0 ∨ q ∣ (X ^ 2 + 1 : F[X])
  · have hPbad : P ∈ badPlacesFinset F := (mem_badPlacesFinset_iff P).mpr <| by
      rcases hbad with h0 | hdvd
      · refine Or.inr (Or.inl ?_)
        have hXdvd : (X : F[X]) ∣ q := by
          simpa only [map_zero, sub_zero] using
            dvd_iff_isRoot.mpr (show q.IsRoot 0 by rwa [IsRoot, ← coeff_zero_eq_eval_zero])
        have hqX : q = X := eq_of_monic_of_associated hqm monic_X
          ((irreducible_X.associated_of_dvd hqi hXdvd).symm)
        subst hqX; rfl
      · exact Or.inr (Or.inr ⟨q, hqi, hdvd, rfl⟩)
    have hempty : T_F.filter (fun P' ↦ toPoly P' = q) = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro P' hP'
      obtain ⟨hP'T, hto⟩ := mem_filter.mp hP'
      have hP'not : P' ∉ badPlacesFinset F := (mem_filter.mp hP'T).2
      obtain ⟨q', _, _, hto', hP'eq⟩ := htoPoly P' hP'not
      have : q' = q := hto'.symm.trans hto; subst this
      exact hP'not (hP'eq ▸ hPbad)
    have hw0 : ratMixedWeight 1 1 χ u v q = 0 := by
      rcases hbad with h0 | hdvd
      · rw [ratMixedWeight_def, ite_eq_left h0]
      · exact ratMixedWeight_of_dvd_X_sq_add_one 1 1 χ u v hqm hqi hdvd
    rw [hempty, sum_empty]
    by_cases hqn : q.natDegree ∣ n
    · simp [hqn, hw0, zero_pow (Nat.div_pos (Nat.le_of_dvd hn hqn) hq_pos).ne']
    · simp [hqn]
  · push Not at hbad; obtain ⟨hq0, hqX2⟩ := hbad
    have hPgood : P ∉ badPlacesFinset F := by
      rw [mem_badPlacesFinset_iff]
      rintro (hinf | h0 | ⟨q', hq'i, hq'd, hq'eq⟩)
      · exact Place.adicOfIrreducible_ne_infty hqi hinf
      · have hass := (Place.adicOfIrreducible_eq_adicOfIrreducible_iff hqi irreducible_X).mp h0
        exact hq0 (by simp [eq_of_monic_of_associated hqm monic_X hass])
      · have hass := (Place.adicOfIrreducible_eq_adicOfIrreducible_iff hqi hq'i).mp hq'eq
        exact hqX2 (hass.dvd_iff_dvd_left.mpr hq'd)
    have hsing : T_F.filter (fun P' ↦ toPoly P' = q) = {P} := by
      ext P'; simp only [mem_filter, mem_singleton, T_F, Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨⟨_, hP'good⟩, hto⟩
        obtain ⟨q', _, _, hto', hP'eq⟩ := htoPoly P' hP'good
        have : q' = q := hto'.symm.trans hto; subst this; exact hP'eq
      · rintro rfl
        refine ⟨⟨by change P.degree ≤ n; rw [hP_deg]; exact hqle, hPgood⟩, ?_⟩
        simp only [toPoly, show P = Place.adicOfIrreducible hqi from rfl,
          Place.ratFuncEquivMonicIrreducible_symm_adicOfIrreducible F ⟨q, hqm, hqi⟩]
    rw [hsing, sum_singleton, hP_deg]
    by_cases hqn : q.natDegree ∣ n
    · simp only [hqn, ↓reduceIte]
      have htr := placeFieldTraceEval_linear_inv_adicOfIrreducible hqm hqi hq0 u v
      have htriv : ratMixedWeight 1 1 χ u v q =
          (χ (u * (-q.nextCoeff) + v * (-(q.coeff 1) * (q.coeff 0)⁻¹)) : ℂ) := by
        have h1 : (-1 : F) ^ q.natDegree * q.coeff 0 ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hq0
        have h2 : evalXSqAddOneNorm q ≠ 0 :=
          mt (evalXSqAddOneNorm_eq_zero_iff_dvd hqm hqi).mp hqX2
        rw [ratMixedWeight_def, ite_eq_right hq0, inv_one, mul_one,
          MulChar.one_apply (isUnit_iff_ne_zero.mpr h1),
          MulChar.one_apply (isUnit_iff_ne_zero.mpr h2), one_mul, one_mul]
      rw [htr, htriv, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    · simp [hqn]

end GlobalHelpers

section PowerSeriesHelpers

private lemma map_zetaSeries_complex_eq_seqZeta {F L : Type*} [Field F] [Finite F] [Field L]
    [Algebra F L] (hL : IsFunctionField F L) :
    PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F L) =
      PowerSeries.seqZeta (fun n ↦ (placeDegreeDivSum F L n : ℂ)) := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [show PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F L) =
      PowerSeries.map (Rat.castHom ℂ) (PowerSeries.map (Int.castRingHom ℚ) (zetaSeries F L)) by
        ext k; simp, map_zetaSeries_eq_seqZeta hL, ZMod.map_ratCast_seqZeta]
  exact PowerSeries.seqZeta_congr fun _ _ ↦ by simp

private lemma prod_eulerFactor_complex_eq_seqZeta {ι : Type*} (S : Finset ι) (deg : ι → ℕ)
    (hpos : ∀ i ∈ S, 0 < deg i) :
    (∏ i ∈ S, PowerSeries.eulerFactor ℂ (deg i)) =
      PowerSeries.seqZeta (fun n ↦ ∑ i ∈ S, if deg i ∣ n then (deg i : ℂ) else 0) := by
  rw [PowerSeries.seqZeta_sum]; refine prod_congr rfl fun i hi ↦ ?_
  rw [← show PowerSeries.map (Rat.castHom ℂ) (PowerSeries.eulerFactor ℚ (deg i)) =
      PowerSeries.eulerFactor ℂ (deg i) by ext k; simp [PowerSeries.coeff_eulerFactor],
    PowerSeries.eulerFactor_eq_seqZeta (hpos i hi), ZMod.map_ratCast_seqZeta]
  exact PowerSeries.seqZeta_congr fun _ _ ↦ by split_ifs <;> simp

private lemma prod_twistedEulerFactor_eq_seqZeta {ι : Type*} (S : Finset ι) (deg : ι → ℕ)
    (ζ : ι → ℂ) (hpos : ∀ i ∈ S, 0 < deg i) :
    (∏ i ∈ S, twistedEulerFactor (deg i) (ζ i)) =
      PowerSeries.seqZeta (fun n ↦ ∑ i ∈ S, if deg i ∣ n then (deg i : ℂ) * (ζ i) ^ (n / deg i)
        else 0) := by
  rw [PowerSeries.seqZeta_sum]
  exact prod_congr rfl fun i hi ↦ twistedEulerFactor_eq_seqZeta (hpos i hi) (ζ i)

private lemma prod_twistedEulerFactor_mul_one_sub {ι : Type*} (S : Finset ι) (deg : ι → ℕ)
    (ζ : ι → ℂ) (hpos : ∀ i ∈ S, 0 < deg i) :
    (∏ i ∈ S, twistedEulerFactor (deg i) (ζ i)) *
      (∏ i ∈ S, (1 - PowerSeries.C (ζ i) * PowerSeries.X ^ deg i)) = 1 := by
  rw [← prod_mul_distrib]
  exact prod_eq_one fun i hi ↦ twistedEulerFactor_mul_one_sub (hpos i hi) (ζ i)

end PowerSeriesHelpers

/-! ### 2. Curve-RH proofs for `ψ₂ ≠ 1` (pure multiplicative and mixed Artin–Schreier cases) -/

section CurveRHBounds

variable {F : Type*} [Field F] [Fintype F]

/-- Pure multiplicative curve-RH core bound ($u = v = 0$, $\psi_2 \ne 1$):
$\|\sum_{x \ne 0} \psi_1(x) \psi_2(x + x^{-1})\| \le (\mathrm{char}\,F = 2 ? 1 : 2)\sqrt{|F|}$. -/
theorem norm_sum_mulChar_mul_add_inv_le_of_ne_one [DecidableEq F]
    (ψ₁ : MulChar F ℂ) {ψ₂ : MulChar F ℂ} (hψ₂ : ψ₂ ≠ 1) :
    ‖∑ x ∈ univ.erase (0 : F), ψ₁ x * ψ₂ (x + x⁻¹)‖ ≤
      ((if ringChar F = 2 then 1 else 2 : ℕ) : ℝ) * Real.sqrt (Fintype.card F) := by
  classical
  obtain ⟨η, c₁, c₂, hd_ge2, rfl, rfl, hgcd⟩ :=
    exists_cyclic_pair_decomposition (ψ₁ := ψ₁) (Or.inr hψ₂)
  set d := orderOf η; have hd_pos : 0 < d := by omega
  have hd_dvd := orderOf_mulChar_dvd_card_sub_one η
  set uK := ratFuncKummerElement F c₁ c₂
  have _ : Fact (Irreducible (X ^ d - C uK : (RatFunc F)[X])) :=
    ⟨irreducible_X_pow_sub_C_ratFuncKummer hd_pos hd_dvd hgcd⟩
  let K := AdjoinRoot (X ^ d - C uK : (RatFunc F)[X])
  have hmonK : (X ^ d - C uK : (RatFunc F)[X]).Monic := monic_X_pow_sub_C uK hd_pos.ne'
  have _ : FiniteDimensional (RatFunc F) K := (AdjoinRoot.powerBasis hmonK.ne_zero).finite
  have hF : IsFunctionField F (RatFunc F) := IsFunctionField.ratFunc F
  have hK : IsFunctionField F K := hF.finite_extension
  have hexK : IsIntegrallyClosedIn F K :=
    isIntegrallyClosedIn_adjoinRoot_ratFuncKummer hd_pos hd_dvd hgcd
  set S_F : Finset (Place F (RatFunc F)) := badPlacesFinset F
  set S_K : Finset (Place F K) :=
    S_F.biUnion fun P ↦
      (Place.finite_setOf_restrict_eq F (RatFunc F) (k' := F) (F' := K) P).toFinset
  have hmem_SK : ∀ Q : Place F K, Q ∈ S_K ↔ Q.restrict F (RatFunc F) ∈ ratFuncBadPlaces F := by
    intro Q
    simp only [S_K, mem_biUnion, Set.Finite.mem_toFinset, S_F, mem_badPlacesFinset_iff]
    exact ⟨fun ⟨P, hP, hQr⟩ ↦ hQr ▸ hP, fun h ↦ ⟨Q.restrict F (RatFunc F), h, rfl⟩⟩
  have hSF_pos : ∀ P ∈ S_F, 0 < P.degree := fun P _ ↦ P.one_le_degree_of_isFunctionField hF
  have hSK_pos : ∀ Q ∈ S_K, 0 < Q.degree := fun Q _ ↦ Q.one_le_degree_of_isFunctionField hK
  have hseq_eq : ∀ {n : ℕ}, 0 < n →
      (placeDegreeDivSum F K n : ℂ) + (∑ P ∈ S_F, if P.degree ∣ n then (P.degree : ℂ) else 0) =
      (placeDegreeDivSum F (RatFunc F) n : ℂ) +
        (∑ Q ∈ S_K, if Q.degree ∣ n then (Q.degree : ℂ) else 0) +
        ∑ j ∈ Ico 1 d, monicTraceSum (ratMixedWeight ((η ^ c₁) ^ j) ((η ^ c₂) ^ j) 1 0 0) n := by
    intro n hn
    have hKsum : (placeDegreeDivSum F K n : ℂ) =
        (∑ Q ∈ S_K, if Q.degree ∣ n then (Q.degree : ℂ) else 0) +
        monicTraceSum (ratMixedWeight (1 : MulChar F ℂ) 1 1 (0 : F) 0) n +
        ∑ j ∈ Ico 1 d, monicTraceSum (ratMixedWeight ((η ^ c₁) ^ j) ((η ^ c₂) ^ j) 1 0 0) n := by
      have hsupp : (Function.support fun Q : Place F K ↦ if Q.degree ∣ n then Q.degree else 0) ⊆
          ((Place.finite_setOf_degree_le hK n).toFinset : Set (Place F K)) := fun Q hQ ↦ by
        simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hQ
        exact (Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hQ.1)
      rw [placeDegreeDivSum_def, finsum_eq_sum_of_support_subset _ hsupp, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_zero]
      rw [← sum_filter_add_sum_filter_not _ (· ∈ S_K),
        sum_subset (fun _ hQ ↦ (mem_filter.mp hQ).2) (fun Q hQ hnot ↦ by
          by_cases hdvd : Q.degree ∣ n
          · exact absurd (mem_filter.mpr
              ⟨(Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hdvd), hQ⟩) hnot
          · simp [hdvd]), add_assoc]
      congr 1
      have hk := kummer_good_finite_place_trace_sum (η := η) (c₁ := c₁) (c₂ := c₂)
        (1 : AddChar F ℂ) (0 : F) (0 : F) hn
      simp only [one_apply, mul_one] at hk
      refine Eq.trans ?_ hk
      refine sum_bij (fun Q _ ↦ Q) (fun Q hQ ↦ ?_) (fun _ _ _ _ h ↦ h) (fun Q hQ ↦ ⟨Q, ?_, rfl⟩)
        (fun _ _ ↦ rfl)
      · obtain ⟨h1, h2⟩ := mem_filter.mp hQ
        exact (@mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨h1, (hmem_SK Q).not.mp h2⟩
      · obtain ⟨h1, h2⟩ := (@mem_filter _ _ (Classical.decPred _) _ _).mp hQ
        exact mem_filter.mpr ⟨h1, (hmem_SK Q).not.mpr h2⟩
    have hFsum : (placeDegreeDivSum F (RatFunc F) n : ℂ) =
        (∑ P ∈ S_F, if P.degree ∣ n then (P.degree : ℂ) else 0) +
        monicTraceSum (ratMixedWeight (1 : MulChar F ℂ) 1 1 (0 : F) 0) n := by
      have hsupp : (Function.support fun P : Place F (RatFunc F) ↦
          if P.degree ∣ n then P.degree else 0) ⊆
          ((Place.finite_setOf_degree_le hF n).toFinset : Set (Place F (RatFunc F))) :=
        fun P hP ↦ by
          simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hP
          exact (Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hP.1)
      rw [placeDegreeDivSum_def, finsum_eq_sum_of_support_subset _ hsupp, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_zero]
      rw [← sum_filter_add_sum_filter_not _ (· ∈ S_F),
        sum_subset (fun _ hP ↦ (mem_filter.mp hP).2) (fun P hP hnot ↦ by
          by_cases hdvd : P.degree ∣ n
          · exact absurd (mem_filter.mpr
              ⟨(Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hdvd), hP⟩) hnot
          · simp [hdvd])]
      congr 1
      have hf := good_finite_place_trace_sum_ratFunc (F := F) (1 : AddChar F ℂ) (0 : F) (0 : F) hn
      simp only [one_apply, mul_one] at hf
      exact hf
    rw [hKsum, hFsum]; ring
  have hZ_rel :
      PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F K) *
          (∏ P ∈ S_F, PowerSeries.eulerFactor ℂ P.degree) =
        PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F (RatFunc F)) *
          (∏ Q ∈ S_K, PowerSeries.eulerFactor ℂ Q.degree) *
          ∏ j ∈ Ico 1 d, ratMixedLSeries ((η ^ c₁) ^ j) ((η ^ c₂) ^ j) 1 0 0 := by
    rw [map_zetaSeries_complex_eq_seqZeta hK, map_zetaSeries_complex_eq_seqZeta hF,
      prod_eulerFactor_complex_eq_seqZeta S_F Place.degree hSF_pos,
      prod_eulerFactor_complex_eq_seqZeta S_K Place.degree hSK_pos]
    simp_rw [ratMixedLSeries_eq_seqZeta]
    rw [← PowerSeries.seqZeta_sum, ← PowerSeries.seqZeta_add_apply, ← PowerSeries.seqZeta_add_apply,
      ← PowerSeries.seqZeta_add_apply]
    exact PowerSeries.seqZeta_congr fun n hn ↦ hseq_eq (Nat.pos_of_ne_zero hn)
  set D : ℕ := if ringChar F = 2 then 1 else 2
  have hcoe_L : ∀ j ∈ Ico 1 d,
      ((ratMixedLPoly ((η ^ c₁) ^ j) ((η ^ c₂) ^ j) 1 0 0 D : ℂ[X]) : PowerSeries ℂ) =
        ratMixedLSeries ((η ^ c₁) ^ j) ((η ^ c₂) ^ j) 1 0 0 := fun j hj ↦ by
    refine coe_ratMixedLPoly_eq_of_forall_coeff_eq_zero _ _ _ _ _ _ fun n hn ↦ ?_
    have hchar : ((η ^ c₂) ^ j ≠ 1) ∨ (((η ^ c₁) ^ j ≠ 1) ∧ ((0 = (0 : F) ∧ 0 = (0 : F)) ∨
        (1 : AddChar F ℂ) ≠ 1)) := by
      rcases kummer_char_pair_ne_one_of_mem_Ico hgcd hj with h2 | h1
      · exact Or.inl h2
      · exact Or.inr ⟨h1, Or.inl ⟨rfl, rfl⟩⟩
    refine coeff_ratMixedLSeries_eq_zero hchar ?_
    by_cases hc2 : ringChar F = 2
    · exact Or.inr (Or.inr (Or.inr
        ⟨by dsimp [D] at hn; rw [ite_eq_left hc2] at hn; omega, hc2, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨by dsimp [D] at hn; rw [ite_eq_right hc2] at hn; omega,
        Or.inr ⟨rfl, rfl⟩⟩))
  have hLK_coe : (((zetaPolynomial F K).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
      (1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X) *
        PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F K) := by
    rw [show (((zetaPolynomial F K).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
        PowerSeries.map (Int.castRingHom ℂ) (clearedZetaSeries F K) by
        rw [← coe_zetaPolynomial hK (exists_divisor_degree_eq_one hK hexK)]; ext k; simp,
      clearedZetaSeries_def]
    simp only [map_mul, map_sub, map_one, PowerSeries.map_X, map_natCast]
  have hLF_coe : (1 : PowerSeries ℂ) =
      (1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X) *
        PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F (RatFunc F)) := by
    have h1 := congrArg (PowerSeries.map (Int.castRingHom ℂ)) (clearedZetaSeries_ratFunc (k := F))
    rw [map_one, clearedZetaSeries_def] at h1
    simpa only [map_mul, map_sub, map_one, PowerSeries.map_X, map_natCast] using h1.symm
  have hpoly_ps :
      (((zetaPolynomial F K).map (Int.castRingHom ℂ) *
          ∏ Q ∈ S_K, (1 - (X : ℂ[X]) ^ Q.degree) : ℂ[X]) : PowerSeries ℂ) =
      (((∏ P ∈ S_F, (1 - (X : ℂ[X]) ^ P.degree)) *
          ∏ j ∈ Ico 1 d, ratMixedLPoly ((η ^ c₁) ^ j) ((η ^ c₂) ^ j) 1 0 0 D : ℂ[X]) :
        PowerSeries ℂ) := by
    change coeToPowerSeries.ringHom _ = coeToPowerSeries.ringHom _
    simp only [map_mul, map_prod, map_sub, map_one, map_pow, coeToPowerSeries.ringHom_apply, coe_X]
    rw [prod_congr rfl hcoe_L, hLK_coe]
    calc _ = (1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X) *
            (PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F K) *
              (∏ P ∈ S_F, PowerSeries.eulerFactor ℂ P.degree)) *
            (∏ P ∈ S_F, (1 - PowerSeries.X ^ P.degree)) *
            (∏ Q ∈ S_K, (1 - PowerSeries.X ^ Q.degree)) := by
              have h1 := PowerSeries.prod_eulerFactor_mul_prod ℂ S_F Place.degree hSF_pos
              have hmul : (∏ P ∈ S_F, PowerSeries.eulerFactor ℂ P.degree) *
                  ∏ P ∈ S_F, (1 - PowerSeries.X ^ P.degree) = 1 := h1
              calc _ = (1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X) *
                    PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F K) *
                    ((∏ P ∈ S_F, PowerSeries.eulerFactor ℂ P.degree) *
                      ∏ P ∈ S_F, (1 - PowerSeries.X ^ P.degree)) *
                    ∏ Q ∈ S_K, (1 - PowerSeries.X ^ Q.degree) := by rw [hmul, mul_one]
                _ = _ := by ring
      _ = ((1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X) *
            PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F (RatFunc F))) *
          ((∏ Q ∈ S_K, PowerSeries.eulerFactor ℂ Q.degree) *
            (∏ Q ∈ S_K, (1 - PowerSeries.X ^ Q.degree))) *
          (∏ P ∈ S_F, (1 - PowerSeries.X ^ P.degree)) *
          (∏ j ∈ Ico 1 d, ratMixedLSeries ((η ^ c₁) ^ j) ((η ^ c₂) ^ j) 1 0 0) := by
            rw [hZ_rel]; ring
      _ = _ := by
            rw [← hLF_coe, PowerSeries.prod_eulerFactor_mul_prod ℂ S_K Place.degree hSK_pos,
              one_mul, one_mul]
  set P := ratMixedLPoly (η ^ c₁) (η ^ c₂) 1 0 0 D
  have hP_dvd : P ∣ (zetaPolynomial F K).map (Int.castRingHom ℂ) *
      ∏ Q ∈ S_K, (1 - (X : ℂ[X]) ^ Q.degree) := by
    rw [coe_injective ℂ hpoly_ps]
    have hdvd := dvd_prod_of_mem
      (fun j ↦ ratMixedLPoly ((η ^ c₁) ^ j) ((η ^ c₂) ^ j) 1 0 0 D)
      (mem_Ico.mpr ⟨le_rfl, hd_ge2⟩)
    rw [pow_one, pow_one] at hdvd; exact hdvd.mul_left _
  have hD_pos : 1 ≤ D := by dsimp [D]; split_ifs <;> omega
  have hP_c1 : P.coeff 1 = ∑ x ∈ univ.erase (0 : F), (η ^ c₁) x * (η ^ c₂) (x + x⁻¹) := by
    rw [coeff_one_ratMixedLPoly _ _ _ _ _ hD_pos]
    exact sum_congr rfl fun _ _ ↦ by simp
  rw [← hP_c1]
  refine norm_coeff_one_le_of_roots_bound (Real.sqrt_nonneg _)
    (coeff_zero_ratMixedLPoly _ _ _ _ _ _)
    (natDegree_ratMixedLPoly_le _ _ _ _ _ _) fun ω _ hω_eval ↦ ?_
  obtain ⟨R, hR⟩ := hP_dvd
  have hev : ((zetaPolynomial F K).map (Int.castRingHom ℂ) *
      ∏ Q ∈ S_K, (1 - (X : ℂ[X]) ^ Q.degree)).eval ω⁻¹ = 0 := by
    rw [hR, eval_mul, hω_eval, zero_mul]
  rcases mul_eq_zero.mp (by rwa [eval_mul] at hev) with hLK0 | hbad0
  · exact norm_le_sqrt_of_eval_zetaPoly hK hexK hLK0
  · rw [eval_prod, prod_eq_zero_iff] at hbad0; obtain ⟨Q, hQ, hQ0⟩ := hbad0
    exact norm_le_sqrt_of_eval_one_sub_C_mul_X_pow (hSK_pos Q hQ) (by simp : ‖(1 : ℂ)‖ = 1)
      (by simpa only [C_1, one_mul] using hQ0)

private lemma kummer_artinSchreier_trace_relation
    (p : ℕ) [Fact p.Prime] [CharP F p]
    {η : MulChar F ℂ} {c₁ c₂ : ℕ}
    [Fact (Irreducible (X ^ orderOf η - C (ratFuncKummerElement F c₁ c₂) : (RatFunc F)[X]))]
    (c u v : F) (SfF : Finset (Place F (RatFunc F)))
    (hSfF_sub : SfF ⊆ badPlacesFinset F)
    (n : ℕ) (hn : 0 < n) :
    let d := orderOf η
    let uK := ratFuncKummerElement F c₁ c₂
    let K := AdjoinRoot (X ^ d - C uK : (RatFunc F)[X])
    let _ : FiniteDimensional (RatFunc F) K :=
      (AdjoinRoot.powerBasis (monic_X_pow_sub_C uK (orderOf_mulChar_pos η).ne').ne_zero).finite
    let _ := Classical.decEq (Place F (RatFunc F))
    let _ := Classical.decEq (Place F K)
    let fF : RatFunc F := RatFunc.C (c * u) * RatFunc.X + RatFunc.C (c * v) * RatFunc.X⁻¹
    let fK : K := algebraMap (RatFunc F) K fF
    let SfK : Finset (Place F K) := SfF.biUnion fun P ↦
      (Place.finite_setOf_restrict_eq F (RatFunc F) (k' := F) (F' := K) P).toFinset
    let S_badF : Finset (Place F (RatFunc F)) := badPlacesFinset F
    let S_badK : Finset (Place F K) := S_badF.biUnion fun P ↦
      (Place.finite_setOf_restrict_eq F (RatFunc F) (k' := F) (F' := K) P).toFinset
    let R_F := S_badF \ SfF
    let R_K := S_badK \ SfK
    let ζF : Place F (RatFunc F) → ℂ := fun P ↦
      (FiniteField.traceAddChar p F (placeFieldTraceEval P fF) : ℂ)
    let ζK : Place F K → ℂ := fun Q ↦
      (FiniteField.traceAddChar p F (placeFieldTraceEval Q fK) : ℂ)
    artinSchreierFieldTraceSum p SfK fK 1 n +
      (∑ P ∈ R_F, if P.degree ∣ n then (P.degree : ℂ) * (ζF P) ^ (n / P.degree) else 0) =
    artinSchreierFieldTraceSum p SfF fF 1 n +
      (∑ Q ∈ R_K, if Q.degree ∣ n then (Q.degree : ℂ) * (ζK Q) ^ (n / Q.degree) else 0) +
      ∑ j ∈ Ico 1 d, monicTraceSum
        (ratMixedWeight ((η ^ c₁) ^ j) ((η ^ c₂) ^ j) ((FiniteField.traceAddChar p F).mulShift c)
          u v) n := by
  classical
  intro d uK K _ hdecF hdecK fF fK SfK S_badF S_badK R_F R_K ζF ζK
  let hF : IsFunctionField F (RatFunc F) := IsFunctionField.ratFunc F
  let hK : IsFunctionField F K := hF.finite_extension
  let _ : DecidableEq (Place F (RatFunc F)) := hdecF
  let _ : DecidableEq (Place F K) := hdecK
  have hmem_SfK : ∀ Q : Place F K, Q ∈ SfK ↔ Q.restrict F (RatFunc F) ∈ SfF := fun Q ↦ by
    simp only [SfK, mem_biUnion, Set.Finite.mem_toFinset]
    exact ⟨fun ⟨P, hP, hQr⟩ ↦ hQr ▸ hP, fun h ↦ ⟨Q.restrict F (RatFunc F), h, rfl⟩⟩
  have hmem_SbadK : ∀ Q : Place F K, Q ∈ S_badK ↔ Q.restrict F (RatFunc F) ∈ ratFuncBadPlaces F :=
    fun Q ↦ by
      simp only [S_badK, mem_biUnion, Set.Finite.mem_toFinset, S_badF, mem_badPlacesFinset_iff]
      exact ⟨fun ⟨P, hP, hQr⟩ ↦ hQr ▸ hP, fun h ↦ ⟨Q.restrict F (RatFunc F), h, rfl⟩⟩
  have hSfK_sub : SfK ⊆ S_badK := fun Q hQ ↦
    (hmem_SbadK Q).mpr ((mem_badPlacesFinset_iff _).mp (hSfF_sub ((hmem_SfK Q).mp hQ)))
  have h_one_val : (1 : ZMod p).val = 1 := by
    have _ : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩; exact ZMod.val_one p
  have hfF_scale : fF = algebraMap F (RatFunc F) c *
      (RatFunc.C u * RatFunc.X + RatFunc.C v * RatFunc.X⁻¹) := by
    change RatFunc.C (c * u) * RatFunc.X + RatFunc.C (c * v) * RatFunc.X⁻¹ =
      RatFunc.C c * (RatFunc.C u * RatFunc.X + RatFunc.C v * RatFunc.X⁻¹)
    simp only [map_mul]; ring
  have hfK_scale : fK = algebraMap F K c *
      algebraMap (RatFunc F) K (RatFunc.C u * RatFunc.X + RatFunc.C v * RatFunc.X⁻¹) := by
    change algebraMap (RatFunc F) K fF = _
    rw [hfF_scale, map_mul, ← IsScalarTower.algebraMap_apply F (RatFunc F) K]
  have hK_split : artinSchreierFieldTraceSum p SfK fK 1 n =
      (∑ Q ∈ R_K, if Q.degree ∣ n then (Q.degree : ℂ) * (ζK Q) ^ (n / Q.degree) else 0) +
      monicTraceSum (ratMixedWeight (1 : MulChar F ℂ) 1
        ((FiniteField.traceAddChar p F).mulShift c) u v) n +
      ∑ j ∈ Ico 1 d, monicTraceSum
        (ratMixedWeight ((η ^ c₁) ^ j) ((η ^ c₂) ^ j) ((FiniteField.traceAddChar p F).mulShift c)
          u v) n := by
    let SdegK := (Place.finite_setOf_degree_le hK n).toFinset
    have hsupp : (Function.support fun Q : Place F K ↦
        if Q ∉ SfK ∧ Q.degree ∣ n then
          (Q.degree : ℂ) * (FiniteField.traceAddChar p F (placeFieldTraceEval Q fK)) ^
            ((1 : ZMod p).val * (n / Q.degree)) else 0) ⊆
        (SdegK : Set (Place F K)) := by
      intro Q hQ
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hQ
      exact mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hQ.1.2))
    rw [artinSchreierFieldTraceSum_def, finsum_eq_sum_of_support_subset _ hsupp]
    have hsimpK : (∑ Q ∈ SdegK,
        if Q ∉ SfK ∧ Q.degree ∣ n then
          (Q.degree : ℂ) * (FiniteField.traceAddChar p F (placeFieldTraceEval Q fK)) ^
            ((1 : ZMod p).val * (n / Q.degree)) else 0) =
        ∑ Q ∈ SdegK.filter (· ∉ SfK),
          if Q.degree ∣ n then (Q.degree : ℂ) * (ζK Q) ^ (n / Q.degree) else 0 := by
      rw [← sum_filter_add_sum_filter_not SdegK (· ∉ SfK)]
      have hz : (∑ Q ∈ SdegK.filter (fun Q ↦ ¬ Q ∉ SfK),
          if Q ∉ SfK ∧ Q.degree ∣ n then
            (Q.degree : ℂ) * (FiniteField.traceAddChar p F (placeFieldTraceEval Q fK)) ^
              ((1 : ZMod p).val * (n / Q.degree)) else 0) = 0 :=
        sum_eq_zero fun Q hQ ↦ by simp [(mem_filter.mp hQ).2]
      rw [hz, add_zero]
      exact sum_congr rfl fun Q hQ ↦ by
        simp only [(mem_filter.mp hQ).2, not_false_eq_true, true_and, h_one_val, one_mul, ζK]
    rw [hsimpK, ← sum_filter_add_sum_filter_not _ (· ∈ S_badK), add_assoc]
    congr 1
    · refine sum_subset (fun Q hQ ↦ by
        obtain ⟨hQ1, hQ2⟩ := mem_filter.mp hQ
        exact mem_sdiff.mpr ⟨hQ2, (mem_filter.mp hQ1).2⟩) fun Q hQ hnot ↦ ?_
      by_cases hdvd : Q.degree ∣ n
      · exfalso; apply hnot
        obtain ⟨hQ1, hQ2⟩ := mem_sdiff.mp hQ
        exact mem_filter.mpr ⟨mem_filter.mpr
          ⟨(Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hdvd), hQ2⟩, hQ1⟩
      · simp [hdvd]
    · have hk := kummer_good_finite_place_trace_sum (η := η) (c₁ := c₁) (c₂ := c₂)
        ((FiniteField.traceAddChar p F).mulShift c) u v hn
      refine Eq.trans ?_ hk
      refine sum_bij (fun Q _ ↦ Q) (fun Q hQ ↦ ?_) (fun _ _ _ _ h ↦ h) (fun Q hQ ↦ ⟨Q, ?_, rfl⟩)
        (fun Q _ ↦ ?_)
      · obtain ⟨h12, h2⟩ := mem_filter.mp hQ
        obtain ⟨h1, _⟩ := mem_filter.mp h12
        exact (@mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨h1, (hmem_SbadK Q).not.mp h2⟩
      · obtain ⟨h1, h2⟩ := (@mem_filter _ _ (Classical.decPred _) _ _).mp hQ
        have h2' : Q ∉ S_badK := (hmem_SbadK Q).not.mpr h2
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨h1, fun hSf ↦ h2' (hSfK_sub hSf)⟩, h2'⟩
      · split_ifs with hdvd
        · congr 1
          dsimp only [ζK]
          rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, hfK_scale,
            placeFieldTraceEval_smul Q c, AddChar.mulShift_apply]
          congr 1; ring
        · rfl
  have hF_split : artinSchreierFieldTraceSum p SfF fF 1 n =
      (∑ P ∈ R_F, if P.degree ∣ n then (P.degree : ℂ) * (ζF P) ^ (n / P.degree) else 0) +
      monicTraceSum (ratMixedWeight (1 : MulChar F ℂ) 1
        ((FiniteField.traceAddChar p F).mulShift c) u v) n := by
    let SdegF := (Place.finite_setOf_degree_le hF n).toFinset
    have hsupp : (Function.support fun P : Place F (RatFunc F) ↦
        if P ∉ SfF ∧ P.degree ∣ n then
          (P.degree : ℂ) * (FiniteField.traceAddChar p F (placeFieldTraceEval P fF)) ^
            ((1 : ZMod p).val * (n / P.degree)) else 0) ⊆
        (SdegF : Set (Place F (RatFunc F))) := by
      intro P hP
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hP
      exact mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hP.1.2))
    rw [artinSchreierFieldTraceSum_def, finsum_eq_sum_of_support_subset _ hsupp]
    have hsimpF : (∑ P ∈ SdegF,
        if P ∉ SfF ∧ P.degree ∣ n then
          (P.degree : ℂ) * (FiniteField.traceAddChar p F (placeFieldTraceEval P fF)) ^
            ((1 : ZMod p).val * (n / P.degree)) else 0) =
        ∑ P ∈ SdegF.filter (· ∉ SfF),
          if P.degree ∣ n then (P.degree : ℂ) * (ζF P) ^ (n / P.degree) else 0 := by
      rw [← sum_filter_add_sum_filter_not SdegF (· ∉ SfF)]
      have hz : (∑ P ∈ SdegF.filter (fun P ↦ ¬ P ∉ SfF),
          if P ∉ SfF ∧ P.degree ∣ n then
            (P.degree : ℂ) * (FiniteField.traceAddChar p F (placeFieldTraceEval P fF)) ^
              ((1 : ZMod p).val * (n / P.degree)) else 0) = 0 :=
        sum_eq_zero fun P hP ↦ by simp [(mem_filter.mp hP).2]
      rw [hz, add_zero]
      exact sum_congr rfl fun P hP ↦ by
        simp only [(mem_filter.mp hP).2, not_false_eq_true, true_and, h_one_val, one_mul, ζF]
    rw [hsimpF, ← sum_filter_add_sum_filter_not _ (· ∈ S_badF)]
    congr 1
    · refine sum_subset (fun P hP ↦ by
        obtain ⟨hP1, hP2⟩ := mem_filter.mp hP
        exact mem_sdiff.mpr ⟨hP2, (mem_filter.mp hP1).2⟩) fun P hP hnot ↦ ?_
      by_cases hdvd : P.degree ∣ n
      · exfalso; apply hnot
        obtain ⟨hP1, hP2⟩ := mem_sdiff.mp hP
        exact mem_filter.mpr ⟨mem_filter.mpr
          ⟨(Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hdvd), hP2⟩, hP1⟩
      · simp [hdvd]
    · have hf := good_finite_place_trace_sum_ratFunc
        ((FiniteField.traceAddChar p F).mulShift c) u v hn
      refine Eq.trans ?_ hf
      refine sum_bij (fun P _ ↦ P) (fun P hP ↦ ?_) (fun _ _ _ _ h ↦ h) (fun P hP ↦ ⟨P, ?_, rfl⟩)
        (fun P _ ↦ ?_)
      · obtain ⟨h12, h2⟩ := mem_filter.mp hP
        obtain ⟨h1, _⟩ := mem_filter.mp h12
        exact mem_filter.mpr ⟨h1, h2⟩
      · obtain ⟨h1, h2⟩ := mem_filter.mp hP
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨h1, fun hSf ↦ h2 (hSfF_sub hSf)⟩, h2⟩
      · split_ifs with hdvd
        · congr 1
          dsimp only [ζF]
          rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, hfF_scale,
            placeFieldTraceEval_smul P c, AddChar.mulShift_apply]
          congr 1; ring
        · rfl
  rw [hK_split, hF_split]; ring

omit [Fintype F] in
private lemma kloosterman_ratFunc_poles_and_reg [DecidableEq (Place F (RatFunc F))]
    {c u : F} (hc : c ≠ 0) (hu : u ≠ 0) (v : F) [Decidable (v = 0)]
    {SfF : Finset (Place F (RatFunc F))}
    (hSfF : SfF = if v = 0 then {Place.infty F}
      else {Place.infty F, Place.adicOfIrreducible (irreducible_X (R := F))}) :
    let fF : RatFunc F := RatFunc.C (c * u) * RatFunc.X + RatFunc.C (c * v) * RatFunc.X⁻¹
    (∀ P ∈ SfF, P.ord fF = -(1 : ℕ)) ∧
      (∀ P : Place F (RatFunc F), P ∉ SfF → fF ∈ P.integers) := by
  intro fF
  subst hSfF
  set Pinf : Place F (RatFunc F) := Place.infty F
  set P0 : Place F (RatFunc F) := Place.adicOfIrreducible (irreducible_X (R := F))
  have hcu : c * u ≠ 0 := mul_ne_zero hc hu
  have hord_Pinf : Pinf.ord fF = -1 := by
    rw [Place.ord_infty]
    have hCu : (RatFunc.C (c * u) : RatFunc F) ≠ 0 :=
      (map_ne_zero (algebraMap F (RatFunc F))).mpr hcu
    have h1 : (RatFunc.C (c * u) * RatFunc.X : RatFunc F).intDegree = 1 := by
      rw [RatFunc.intDegree_mul hCu RatFunc.X_ne_zero, RatFunc.intDegree_C,
        RatFunc.intDegree_X]; omega
    by_cases hv : v = 0
    · rw [show fF = RatFunc.C (c * u) * RatFunc.X by simp [fF, hv], h1]
    · have hcv : c * v ≠ 0 := mul_ne_zero hc hv
      have hCv : (RatFunc.C (c * v) : RatFunc F) ≠ 0 :=
        (map_ne_zero (algebraMap F (RatFunc F))).mpr hcv
      have h2 : (RatFunc.C (c * v) * RatFunc.X⁻¹ : RatFunc F).intDegree = -1 := by
        rw [RatFunc.intDegree_mul hCv (inv_ne_zero RatFunc.X_ne_zero),
          RatFunc.intDegree_C, RatFunc.intDegree_inv, RatFunc.intDegree_X]; omega
      have hne0 : fF ≠ 0 := by
        intro hf0
        have : RatFunc.C (c * u) * RatFunc.X = -(RatFunc.C (c * v) * RatFunc.X⁻¹) :=
          eq_neg_of_add_eq_zero_left hf0
        have := congrArg RatFunc.intDegree this
        rw [RatFunc.intDegree_neg, h1, h2] at this; omega
      have hadd' : (RatFunc.C (c * u) * RatFunc.X : RatFunc F).intDegree ≤
          max (RatFunc.C (c * v) * RatFunc.X⁻¹ : RatFunc F).intDegree fF.intDegree := by
        have hsub : fF - RatFunc.C (c * v) * RatFunc.X⁻¹ = RatFunc.C (c * u) * RatFunc.X := by
          simp [fF]
        have hle := RatFunc.intDegree_add_le (x := -RatFunc.C (c * v) * RatFunc.X⁻¹) (y := fF) (by
          rw [neg_mul, neg_add_eq_sub, hsub]
          exact mul_ne_zero hCu RatFunc.X_ne_zero)
        rw [neg_mul, neg_add_eq_sub, hsub, RatFunc.intDegree_neg] at hle
        exact hle
      have hadd1 := RatFunc.intDegree_add_le (x := RatFunc.C (c * u) * RatFunc.X)
        (y := RatFunc.C (c * v) * RatFunc.X⁻¹) hne0
      have hle_f : fF.intDegree ≤ 1 := by
        rw [show fF = RatFunc.C (c * u) * RatFunc.X + RatFunc.C (c * v) * RatFunc.X⁻¹ from rfl]
        omega
      have hge_f : 1 ≤ fF.intDegree := by omega
      omega
  have hord_P0 : v ≠ 0 → P0.ord fF = -1 := fun hv ↦ by
    have hcv : c * v ≠ 0 := mul_ne_zero hc hv
    have hCu : (RatFunc.C (c * u) : RatFunc F) ≠ 0 :=
      (map_ne_zero (algebraMap F (RatFunc F))).mpr hcu
    have hCv : (RatFunc.C (c * v) : RatFunc F) ≠ 0 :=
      (map_ne_zero (algebraMap F (RatFunc F))).mpr hcv
    have h1 : P0.ord (RatFunc.C (c * u) * RatFunc.X) = 1 := by
      rw [P0.ord_mul hCu RatFunc.X_ne_zero,
        show RatFunc.C (c * u) = algebraMap F (RatFunc F) (c * u) from rfl,
        P0.ord_algebraMap, Place.ord_adicOfIrreducible_X_self]; omega
    have h2 : P0.ord (RatFunc.C (c * v) * RatFunc.X⁻¹) = -1 := by
      rw [P0.ord_mul hCv (inv_ne_zero RatFunc.X_ne_zero),
        show RatFunc.C (c * v) = algebraMap F (RatFunc F) (c * v) from rfl,
        P0.ord_algebraMap, P0.ord_inv, Place.ord_adicOfIrreducible_X_self]; omega
    have hne :
        P0.ord (RatFunc.C (c * u) * RatFunc.X) ≠ P0.ord (RatFunc.C (c * v) * RatFunc.X⁻¹) := by
      omega
    rw [show fF = RatFunc.C (c * u) * RatFunc.X + RatFunc.C (c * v) * RatFunc.X⁻¹ from rfl,
      P0.ord_add_eq_min_of_ord_ne (mul_ne_zero hCu RatFunc.X_ne_zero)
        (mul_ne_zero hCv (inv_ne_zero RatFunc.X_ne_zero)) hne, h1, h2]
    rfl
  refine ⟨fun P hP ↦ ?_, fun P hP ↦ ?_⟩
  · by_cases hv : v = 0
    · simp only [hv, ↓reduceIte, mem_singleton] at hP; subst hP; exact hord_Pinf
    · simp only [hv, ↓reduceIte, mem_insert, mem_singleton] at hP
      rcases hP with rfl | rfl
      · exact hord_Pinf
      · exact hord_P0 hv
  · rcases Place.eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨q, hqi, rfl⟩
    · exact absurd (by by_cases hv : v = 0 <;> simp [hv, Pinf]) hP
    · have hX : (RatFunc.X : RatFunc F) ∈ (Place.adicOfIrreducible hqi).integers := by
        rw [Place.mem_integers_iff_ord_nonneg,
          show (RatFunc.X : RatFunc F) = algebraMap F[X] (RatFunc F) X from rfl,
          Place.ord_adicOfIrreducible_algebraMap hqi]; exact Nat.cast_nonneg _
      have hterm1 : RatFunc.C (c * u) * RatFunc.X ∈ (Place.adicOfIrreducible hqi).integers :=
        mul_mem ((Place.adicOfIrreducible hqi).algebraMap_mem_integers (c * u)) hX
      by_cases hv : v = 0
      · simpa [fF, hv] using hterm1
      · refine add_mem hterm1 (mul_mem
          ((Place.adicOfIrreducible hqi).algebraMap_mem_integers (c * v)) ?_)
        have hnqX : ¬ Associated q (X : F[X]) := fun hass ↦ hP <| by
          simp only [hv, ↓reduceIte, mem_insert, mem_singleton]
          exact Or.inr
            ((Place.adicOfIrreducible_eq_adicOfIrreducible_iff hqi irreducible_X).mpr hass)
        rw [Place.mem_integers_iff_ord_nonneg, Place.ord_inv,
          Place.ord_adicOfIrreducible_X_of_not_associated hqi hnqX, neg_zero]

private lemma exists_poly_artinSchreierFieldLSeries_one
    (p : ℕ) [Fact p.Prime] [CharP F p] {K : Type*} [Field K] [Algebra F K]
    (hK : IsFunctionField F K) (hexK : IsIntegrallyClosedIn F K)
    (SfK : Finset (Place F K)) (mK : Place F K → ℕ) (hSfK : SfK.Nonempty) {fK : K}
    (hord_SfK : ∀ Q ∈ SfK, Q.ord fK = -(mK Q : ℤ))
    (hprime_SfK : ∀ Q ∈ SfK, ¬ p ∣ mK Q)
    (hreg_SfK : ∀ Q : Place F K, Q ∉ SfK → fK ∈ Q.integers) :
    ∃ PK1 : ℂ[X],
      ((PK1 : ℂ[X]) : PowerSeries ℂ) = artinSchreierFieldLSeries p SfK fK 1 ∧
      ∀ {ω : ℂ}, PK1.eval ω⁻¹ = 0 → ‖ω‖ ≤ Real.sqrt (Fintype.card F) := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨Q₀, hQ₀⟩ := hSfK
  have hm0 : 1 ≤ mK Q₀ := by
    by_contra h0
    have hz0 : mK Q₀ = 0 := by omega
    exact hprime_SfK Q₀ hQ₀ (hz0 ▸ dvd_zero p)
  have _ : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  have hord₀_neg : Q₀.ord fK < 0 := by rw [hord_SfK Q₀ hQ₀]; omega
  have hord₀_ndvd : ¬ (p : ℤ) ∣ Q₀.ord fK := by
    rw [hord_SfK Q₀ hQ₀, dvd_neg]; exact_mod_cast hprime_SfK Q₀ hQ₀
  have _ : Fact (Irreducible (X ^ p - X - C fK : K[X])) :=
    ⟨ArtinSchreier.irreducible_X_pow_sub_X_sub_C p <|
      ne_pow_sub_self_of_exists_reduced_artinSchreier_pole (v := Q₀.valuation) p
        ⟨0, by simpa only [zero_pow hp.ne_zero, sub_self, sub_zero, Place.ord_valuation]
            using hord₀_neg,
          by simpa only [zero_pow hp.ne_zero, sub_self, sub_zero, Place.ord_valuation]
            using hord₀_ndvd⟩⟩
  let E := AdjoinRoot (X ^ p - X - C fK : K[X])
  set z : E := AdjoinRoot.root (X ^ p - X - C fK : K[X])
  have hz : z ^ p - z = algebraMap K E fK := ArtinSchreier.root_pow_sub_root_of_dvd dvd_rfl
  have hgenE : K⟮z⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
  let _ := ArtinSchreier.isSplittingField hz hgenE
  have _ : FiniteDimensional K E := IsSplittingField.finiteDimensional E (X ^ p - X - C fK)
  have hE : IsFunctionField F E := hK.finite_extension
  have hexE : IsIntegrallyClosedIn F E :=
    isIntegrallyClosedIn_of_exists_reduced_artinSchreier_pole hK hexK p hgenE hz Q₀
      ⟨0, by simpa only [zero_pow hp.ne_zero, sub_self, sub_zero] using hord₀_neg,
        by simpa only [zero_pow hp.ne_zero, sub_self, sub_zero] using hord₀_ndvd⟩
  set M_K_int : ℤ := 2 * (genus F K : ℤ) - 2 + ∑ Q ∈ SfK, ((mK Q : ℤ) + 1) * (Q.degree : ℤ)
  have hMK_nn : 0 ≤ M_K_int := by
    have ht := single_le_sum (f := fun Q ↦ ((mK Q : ℤ) + 1) * (Q.degree : ℤ))
      (fun Q _ ↦ mul_nonneg (by positivity) (Nat.cast_nonneg _)) hQ₀
    have h2 : (2 : ℤ) ≤ ((mK Q₀ : ℤ) + 1) * (Q₀.degree : ℤ) := by
      nlinarith [Q₀.one_le_degree_of_isFunctionField hK]
    omega
  set M_K : ℕ := M_K_int.toNat
  let PK : ZMod p → ℂ[X] := fun a ↦
    ∑ i ∈ range (M_K + 1), monomial i (PowerSeries.coeff i (artinSchreierFieldLSeries p SfK fK a))
  have hPK_coe : ∀ a : ZMod p, a ≠ 0 →
      ((PK a : ℂ[X]) : PowerSeries ℂ) = artinSchreierFieldLSeries p SfK fK a := fun a ha ↦ by
    ext n; rw [coeff_coe]
    simp only [PK, finsetSum_coeff, coeff_monomial_apply, sum_ite_eq, mem_range, Nat.lt_succ_iff]
    split_ifs with hle
    · rfl
    · exact (coeff_artinSchreierFieldLSeries_eq_zero_of_gt p hK hexK SfK mK ⟨Q₀, hQ₀⟩
        hord_SfK hprime_SfK hreg_SfK ha (by omega)).symm
  have hPK1_dvd : PK 1 ∣ (zetaPolynomial F E).map (Int.castRingHom ℂ) := by
    have hpoly : (zetaPolynomial F E).map (Int.castRingHom ℂ) =
        (zetaPolynomial F K).map (Int.castRingHom ℂ) * ∏ a ∈ univ.erase (0 : ZMod p), PK a :=
      coe_injective ℂ <| by
        rw [zetaPolynomial_artinSchreierField_eq_prod p hK hexK hgenE hz SfK mK ⟨Q₀, hQ₀⟩
          hord_SfK hprime_SfK hreg_SfK]
        change _ = coeToPowerSeries.ringHom _
        rw [map_mul, map_prod]
        exact congrArg _ (prod_congr rfl fun a ha ↦ (hPK_coe a (mem_erase.mp ha).1).symm)
    rw [hpoly]
    exact (dvd_prod_of_mem PK (mem_erase.mpr ⟨one_ne_zero, mem_univ 1⟩)).mul_left _
  refine ⟨PK 1, hPK_coe 1 one_ne_zero, fun {ω} h0 ↦ ?_⟩
  obtain ⟨R, hR⟩ := hPK1_dvd
  have hev : ((zetaPolynomial F E).map (Int.castRingHom ℂ)).eval ω⁻¹ = 0 := by
    rw [hR, eval_mul, h0, zero_mul]
  exact norm_le_sqrt_of_eval_zetaPoly hE hexE hev

/-- Mixed Artin–Schreier curve-RH core bound ($u \ne 0$, $\chi \ne 1$, $\psi_2 \ne 1$, arbitrary
$v \in F$): bound is $(\mathrm{char}\,F = 2 ? 2 : 3)\sqrt{|F|}$ if $v = 0$ and
$(\mathrm{char}\,F = 2 ? 3 : 4)\sqrt{|F|}$ if $v \ne 0$. -/
theorem norm_sum_addChar_kloosterman_mul_mulChar_le_of_ne_one [DecidableEq F]
    (ψ₁ : MulChar F ℂ) {ψ₂ : MulChar F ℂ} (hψ₂ : ψ₂ ≠ 1) {χ : AddChar F ℂ} (hχ : χ ≠ 1)
    {u : F} (hu : u ≠ 0) (v : F) :
    let D : ℕ := if v = 0 then (if ringChar F = 2 then 2 else 3)
      else (if ringChar F = 2 then 3 else 4)
    ‖∑ x ∈ univ.erase (0 : F), (χ (u * x + v * x⁻¹) : ℂ) * ψ₁ x * ψ₂ (x + x⁻¹)‖ ≤
      (D : ℝ) * Real.sqrt (Fintype.card F) := by
  classical
  intro D
  set p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : CharP F p := ringChar.charP F
  obtain ⟨c, rfl, hc_iff⟩ := exists_mulShift_traceAddChar_eq p χ
  have hc : c ≠ 0 := hc_iff.mpr hχ
  obtain ⟨η, c₁, c₂, hd_ge2, rfl, rfl, hgcd⟩ :=
    exists_cyclic_pair_decomposition (ψ₁ := ψ₁) (Or.inr hψ₂)
  set d := orderOf η; have hd_pos : 0 < d := by omega
  have hd_dvd := orderOf_mulChar_dvd_card_sub_one η
  set uK := ratFuncKummerElement F c₁ c₂
  have _ : Fact (Irreducible (X ^ d - C uK : (RatFunc F)[X])) :=
    ⟨irreducible_X_pow_sub_C_ratFuncKummer hd_pos hd_dvd hgcd⟩
  let K := AdjoinRoot (X ^ d - C uK : (RatFunc F)[X])
  have hmonK : (X ^ d - C uK : (RatFunc F)[X]).Monic := monic_X_pow_sub_C uK hd_pos.ne'
  have _ : FiniteDimensional (RatFunc F) K := (AdjoinRoot.powerBasis hmonK.ne_zero).finite
  have hF : IsFunctionField F (RatFunc F) := IsFunctionField.ratFunc F
  have hK : IsFunctionField F K := hF.finite_extension
  have hexK : IsIntegrallyClosedIn F K :=
    isIntegrallyClosedIn_adjoinRoot_ratFuncKummer hd_pos hd_dvd hgcd
  set fF : RatFunc F := RatFunc.C (c * u) * RatFunc.X + RatFunc.C (c * v) * RatFunc.X⁻¹
  set fK : K := algebraMap (RatFunc F) K fF
  set Pinf : Place F (RatFunc F) := Place.infty F
  set P0 : Place F (RatFunc F) := Place.adicOfIrreducible (irreducible_X (R := F))
  set SfF : Finset (Place F (RatFunc F)) := if v = 0 then {Pinf} else {Pinf, P0}
  have hSfF_ne : SfF.Nonempty := by by_cases hv : v = 0 <;> simp [SfF, hv]
  obtain ⟨hord_SfF, hreg_SfF⟩ := kloosterman_ratFunc_poles_and_reg hc hu v (SfF := SfF) rfl
  set SfK : Finset (Place F K) :=
    SfF.biUnion fun P ↦
      (Place.finite_setOf_restrict_eq F (RatFunc F) (k' := F) (F' := K) P).toFinset
  have hmem_SfK : ∀ Q : Place F K, Q ∈ SfK ↔ Q.restrict F (RatFunc F) ∈ SfF := fun Q ↦ by
    simp only [SfK, mem_biUnion, Set.Finite.mem_toFinset]
    exact ⟨fun ⟨P, hP, hQr⟩ ↦ hQr ▸ hP, fun h ↦ ⟨Q.restrict F (RatFunc F), h, rfl⟩⟩
  have hSfK_ne : SfK.Nonempty := by
    obtain ⟨Qinf, hQinf⟩ := Place.restrict_surjective_of_finiteDimensional (k' := F) (F' := K)
      hF hK Pinf
    dsimp only at hQinf
    exact ⟨Qinf, (hmem_SfK Qinf).mpr (by rw [hQinf]; by_cases hv : v = 0 <;> simp [SfF, hv])⟩
  set mK : Place F K → ℕ := fun Q ↦ Q.ramificationIdx (RatFunc F)
  have hord_SfK : ∀ Q ∈ SfK, Q.ord fK = -(mK Q : ℤ) := fun Q hQ ↦ by
    rw [Place.ord_algebraMap_restrict F (RatFunc F) Q fF,
      hord_SfF _ ((hmem_SfK Q).mp hQ), Nat.cast_one, mul_neg_one]
  have hprime_SfK : ∀ Q ∈ SfK, ¬ p ∣ mK Q := fun Q _ ↦
    kummer_ramificationIdx_not_dvd_char hd_pos hd_dvd Q
  have hreg_SfK : ∀ Q : Place F K, Q ∉ SfK → fK ∈ Q.integers := fun Q hQ ↦ by
    rw [← Place.mem_integers_restrict_iff F (RatFunc F) Q fF]
    exact hreg_SfF _ (mt (hmem_SfK Q).mpr hQ)
  obtain ⟨PK1, hPK1_coe, hPK1_bound⟩ := exists_poly_artinSchreierFieldLSeries_one p hK hexK
    SfK mK hSfK_ne hord_SfK hprime_SfK hreg_SfK
  obtain ⟨PF, hPF_coe, _⟩ := exists_poly_artinSchreierFieldLSeries_one p hF
    isIntegrallyClosedIn_ratFunc SfF (fun _ ↦ 1) hSfF_ne hord_SfF (fun _ _ ↦ hp.not_dvd_one)
    hreg_SfF
  set S_badF : Finset (Place F (RatFunc F)) := badPlacesFinset F
  set S_badK : Finset (Place F K) :=
    S_badF.biUnion fun P ↦
      (Place.finite_setOf_restrict_eq F (RatFunc F) (k' := F) (F' := K) P).toFinset
  set R_F : Finset (Place F (RatFunc F)) := S_badF \ SfF
  set R_K : Finset (Place F K) := S_badK \ SfK
  have hSfF_sub : SfF ⊆ S_badF := fun P hP ↦ (mem_badPlacesFinset_iff P).mpr <| by
    by_cases hv : v = 0
    · simp only [SfF, hv, ↓reduceIte, mem_singleton] at hP; subst hP; exact Or.inl rfl
    · simp only [SfF, hv, ↓reduceIte, mem_insert, mem_singleton] at hP
      rcases hP with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  have hRF_pos : ∀ P ∈ R_F, 0 < P.degree := fun P _ ↦ P.one_le_degree_of_isFunctionField hF
  have hRK_pos : ∀ Q ∈ R_K, 0 < Q.degree := fun Q _ ↦ Q.one_le_degree_of_isFunctionField hK
  set ζF : Place F (RatFunc F) → ℂ := fun P ↦
    (FiniteField.traceAddChar p F (placeFieldTraceEval P fF) : ℂ)
  set ζK : Place F K → ℂ := fun Q ↦
    (FiniteField.traceAddChar p F (placeFieldTraceEval Q fK) : ℂ)
  have hL_rel :
      artinSchreierFieldLSeries p SfK fK 1 * (∏ P ∈ R_F, twistedEulerFactor P.degree (ζF P)) =
        artinSchreierFieldLSeries p SfF fF 1 * (∏ Q ∈ R_K, twistedEulerFactor Q.degree (ζK Q)) *
          ∏ j ∈ Ico 1 d, ratMixedLSeries ((η ^ c₁) ^ j) ((η ^ c₂) ^ j)
            ((FiniteField.traceAddChar p F).mulShift c) u v := by
    rw [artinSchreierFieldLSeries_def, artinSchreierFieldLSeries_def,
      prod_twistedEulerFactor_eq_seqZeta R_F Place.degree ζF hRF_pos,
      prod_twistedEulerFactor_eq_seqZeta R_K Place.degree ζK hRK_pos]
    simp_rw [ratMixedLSeries_eq_seqZeta]
    rw [← PowerSeries.seqZeta_sum, ← PowerSeries.seqZeta_add_apply, ← PowerSeries.seqZeta_add_apply,
      ← PowerSeries.seqZeta_add_apply]
    refine PowerSeries.seqZeta_congr fun n hn ↦ ?_
    simpa only [show orderOf η = d from rfl] using
      kummer_artinSchreier_trace_relation p c u v SfF hSfF_sub n (Nat.pos_of_ne_zero hn)
  have hcoe_L : ∀ j ∈ Ico 1 d,
      ((ratMixedLPoly ((η ^ c₁) ^ j) ((η ^ c₂) ^ j)
          ((FiniteField.traceAddChar p F).mulShift c) u v D : ℂ[X]) : PowerSeries ℂ) =
        ratMixedLSeries ((η ^ c₁) ^ j) ((η ^ c₂) ^ j)
          ((FiniteField.traceAddChar p F).mulShift c) u v := fun j hj ↦ by
    refine coe_ratMixedLPoly_eq_of_forall_coeff_eq_zero _ _ _ _ _ _ fun n hn ↦ ?_
    have hchar : ((η ^ c₂) ^ j ≠ 1) ∨ (((η ^ c₁) ^ j ≠ 1) ∧
        ((u = 0 ∧ v = 0) ∨ (FiniteField.traceAddChar p F).mulShift c ≠ 1)) := by
      rcases kummer_char_pair_ne_one_of_mem_Ico hgcd hj with h2 | h1
      · exact Or.inl h2
      · exact Or.inr ⟨h1, Or.inr hχ⟩
    refine coeff_ratMixedLSeries_eq_zero hchar ?_
    dsimp [D] at hn
    by_cases hv : v = 0
    · rw [ite_eq_left hv] at hn
      by_cases hc2 : ringChar F = 2
      · rw [ite_eq_left hc2] at hn
        exact Or.inr (Or.inr (Or.inl ⟨by omega, Or.inl ⟨hc2, Or.inr hv⟩⟩))
      · rw [ite_eq_right hc2] at hn; exact Or.inr (Or.inl ⟨by omega, Or.inr (Or.inr hv)⟩)
    · rw [ite_eq_right hv] at hn
      by_cases hc2 : ringChar F = 2
      · rw [ite_eq_left hc2] at hn; exact Or.inr (Or.inl ⟨by omega, Or.inl hc2⟩)
      · rw [ite_eq_right hc2] at hn; exact Or.inl (by omega)
  have hpoly_ps :
      ((PK1 * ∏ Q ∈ R_K, (1 - C (ζK Q) * (X : ℂ[X]) ^ Q.degree) : ℂ[X]) : PowerSeries ℂ) =
      ((PF * (∏ P ∈ R_F, (1 - C (ζF P) * (X : ℂ[X]) ^ P.degree)) *
          ∏ j ∈ Ico 1 d, ratMixedLPoly ((η ^ c₁) ^ j) ((η ^ c₂) ^ j)
            ((FiniteField.traceAddChar p F).mulShift c) u v D : ℂ[X]) : PowerSeries ℂ) := by
    change coeToPowerSeries.ringHom _ = coeToPowerSeries.ringHom _
    simp only [map_mul, map_prod, map_sub, map_one, map_pow, coeToPowerSeries.ringHom_apply,
      coe_C, coe_X]
    rw [hPK1_coe, hPF_coe, prod_congr rfl hcoe_L]
    calc _ = (artinSchreierFieldLSeries p SfK fK 1 *
            (∏ P ∈ R_F, twistedEulerFactor P.degree (ζF P))) *
            (∏ P ∈ R_F, (1 - PowerSeries.C (ζF P) * PowerSeries.X ^ P.degree)) *
            (∏ Q ∈ R_K, (1 - PowerSeries.C (ζK Q) * PowerSeries.X ^ Q.degree)) := by
              have hmul : (∏ P ∈ R_F, twistedEulerFactor P.degree (ζF P)) *
                  (∏ P ∈ R_F, (1 - PowerSeries.C (ζF P) * PowerSeries.X ^ P.degree)) = 1 :=
                prod_twistedEulerFactor_mul_one_sub R_F Place.degree ζF hRF_pos
              calc _ = artinSchreierFieldLSeries p SfK fK 1 *
                    ((∏ P ∈ R_F, twistedEulerFactor P.degree (ζF P)) *
                      (∏ P ∈ R_F, (1 - PowerSeries.C (ζF P) * PowerSeries.X ^ P.degree))) *
                    (∏ Q ∈ R_K, (1 - PowerSeries.C (ζK Q) * PowerSeries.X ^ Q.degree)) := by
                      rw [hmul, mul_one]
                _ = _ := by ring
      _ = artinSchreierFieldLSeries p SfF fF 1 *
          ((∏ Q ∈ R_K, twistedEulerFactor Q.degree (ζK Q)) *
            (∏ Q ∈ R_K, (1 - PowerSeries.C (ζK Q) * PowerSeries.X ^ Q.degree))) *
          (∏ P ∈ R_F, (1 - PowerSeries.C (ζF P) * PowerSeries.X ^ P.degree)) *
          (∏ j ∈ Ico 1 d, ratMixedLSeries ((η ^ c₁) ^ j) ((η ^ c₂) ^ j)
            ((FiniteField.traceAddChar p F).mulShift c) u v) := by
              rw [hL_rel]; ring
      _ = _ := by
            have hmul : (∏ Q ∈ R_K, twistedEulerFactor Q.degree (ζK Q)) *
                (∏ Q ∈ R_K, (1 - PowerSeries.C (ζK Q) * PowerSeries.X ^ Q.degree)) = 1 :=
              prod_twistedEulerFactor_mul_one_sub R_K Place.degree ζK hRK_pos
            calc _ = artinSchreierFieldLSeries p SfF fF 1 *
                  ((∏ Q ∈ R_K, twistedEulerFactor Q.degree (ζK Q)) *
                    (∏ Q ∈ R_K, (1 - PowerSeries.C (ζK Q) * PowerSeries.X ^ Q.degree))) *
                  (∏ P ∈ R_F, (1 - PowerSeries.C (ζF P) * PowerSeries.X ^ P.degree)) *
                  (∏ j ∈ Ico 1 d, ratMixedLSeries ((η ^ c₁) ^ j) ((η ^ c₂) ^ j)
                    ((FiniteField.traceAddChar p F).mulShift c) u v) := rfl
              _ = _ := by rw [hmul, mul_one]
  set P := ratMixedLPoly (η ^ c₁) (η ^ c₂) ((FiniteField.traceAddChar p F).mulShift c) u v D
  have hP_dvd : P ∣ PK1 * ∏ Q ∈ R_K, (1 - C (ζK Q) * (X : ℂ[X]) ^ Q.degree) := by
    rw [coe_injective ℂ hpoly_ps]
    have hdvd := dvd_prod_of_mem
      (fun j ↦ ratMixedLPoly ((η ^ c₁) ^ j) ((η ^ c₂) ^ j)
        ((FiniteField.traceAddChar p F).mulShift c) u v D)
      (mem_Ico.mpr ⟨le_rfl, hd_ge2⟩)
    rw [pow_one, pow_one] at hdvd; exact hdvd.mul_left _
  have hD_pos : 1 ≤ D := by dsimp [D]; split_ifs <;> omega
  have hP_c1 : P.coeff 1 = ∑ x ∈ univ.erase (0 : F),
      (((FiniteField.traceAddChar p F).mulShift c) (u * x + v * x⁻¹) : ℂ) *
        (η ^ c₁) x * (η ^ c₂) (x + x⁻¹) :=
    coeff_one_ratMixedLPoly _ _ _ _ _ hD_pos
  rw [← hP_c1]
  refine norm_coeff_one_le_of_roots_bound (Real.sqrt_nonneg _)
    (coeff_zero_ratMixedLPoly _ _ _ _ _ _)
    (natDegree_ratMixedLPoly_le _ _ _ _ _ _) fun ω _ hω_eval ↦ ?_
  obtain ⟨R, hR⟩ := hP_dvd
  have hev : (PK1 * ∏ Q ∈ R_K, (1 - C (ζK Q) * (X : ℂ[X]) ^ Q.degree)).eval ω⁻¹ = 0 := by
    rw [hR, eval_mul, hω_eval, zero_mul]
  rcases mul_eq_zero.mp (by rwa [eval_mul] at hev) with hLE0 | hbad0
  · exact hPK1_bound hLE0
  · rw [eval_prod, prod_eq_zero_iff] at hbad0; obtain ⟨Q, hQ, hQ0⟩ := hbad0
    exact norm_le_sqrt_of_eval_one_sub_C_mul_X_pow (hRK_pos Q hQ)
      (norm_traceAddChar_eq_one p _) hQ0

end CurveRHBounds

end ExponentialSum
