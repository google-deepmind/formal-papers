module

public import PaperLib.NumberTheory.UnitEquation.WronskianDivisibility
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import TauCeti.RingTheory.Polynomial.Factors
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Generalized $k$-Term Wronskian Mason–Stothers Inequality

This module establishes the generalized $k$-term polynomial Mason–Stothers inequality over an
arbitrary field via Hasse–Schmidt Wronskians, together with characteristic-zero rank and
algebraically closed root-count specializations, recovery of the classical three-term bound, and
sharpness witnesses. All results in this module are proved under standard Lean axioms:

1. **Generalized Mason–Stothers inequality**
   (`Polynomial.natDegree_add_choose_two_le_choose_two_mul_natDegree_radical`,
   `Polynomial.natDegree_add_choose_two_le_choose_two_mul_natDegree_radical_of_finrank`,
   `Polynomial.one_le_natDegree_radical_of_sum_eq_zero`,
   `Polynomial.natDegree_le_choose_two_mul_natDegree_radical_sub_one`): for setwise coprime
   polynomials `p₀ + ⋯ + p_{k-1} = 0` (`2 ≤ k`) spanning dimension `k - 1` in characteristic zero
   (or having nonvanishing `(k - 1) × (k - 1)` Hasse Wronskian in arbitrary characteristic),
   `(p i).natDegree + (k - 1).choose 2 ≤ (k - 1).choose 2 * (radical (∏ j, p j)).natDegree`, and
   in subtraction form `(p i).natDegree ≤ (k - 1).choose 2 * ((radical (∏ j, p j)).natDegree - 1)`
   unconditionally in `k : ℕ`.
2. **Algebraically closed root-count form and three-term specialization**
   (`Polynomial.ideal_span_eq_top_iff_not_exists_isRoot`,
   `Polynomial.natDegree_radical_eq_natCard_isRoot`,
   `Polynomial.natDegree_le_choose_two_mul_natCard_isRoot_sub_one`,
   `Polynomial.natDegree_add_one_le_natDegree_radical_of_three_terms`): over algebraically closed
   fields, setwise coprimality agrees with having no common root and `(radical f).natDegree`
   equals `Nat.card {a : K // f.IsRoot a}`; in characteristic zero, `k = 3` recovers the
   classical three-term Mason–Stothers degree bound under setwise coprimality.
3. **Four-term equality and hypothesis sharpness**
   (`Polynomial.exists_generalizedMason_four_term_eq_rat`,
   `Polynomial.exists_not_generalizedMason_of_not_coprime`,
   `Polynomial.exists_not_generalizedMason_of_charP`,
   `Polynomial.exists_not_generalizedMason_of_finrank_lt`): a sharp `k = 4` equality witness over
   `ℚ[X]`, together with counterexamples demonstrating the necessity of setwise coprimality,
   characteristic zero (in characteristic `5`), and span dimension `k - 1` (at `k = 4` over
   `ℚ[X]`).

## Main declarations

* `Polynomial.natDegree_add_choose_two_le_choose_two_mul_natDegree_radical`
* `Polynomial.natDegree_add_choose_two_le_choose_two_mul_natDegree_radical_of_finrank`
* `Polynomial.one_le_natDegree_radical_of_sum_eq_zero`
* `Polynomial.natDegree_le_choose_two_mul_natDegree_radical_sub_one`
* `Polynomial.ideal_span_eq_top_iff_not_exists_isRoot`
* `Polynomial.natDegree_radical_eq_natCard_isRoot`
* `Polynomial.natDegree_le_choose_two_mul_natCard_isRoot_sub_one`
* `Polynomial.natDegree_add_one_le_natDegree_radical_of_three_terms`
* `Polynomial.exists_generalizedMason_four_term_eq_rat`
* `Polynomial.exists_not_generalizedMason_of_not_coprime`
* `Polynomial.exists_not_generalizedMason_of_charP`
* `Polynomial.exists_not_generalizedMason_of_finrank_lt`

## References

* Alexandru Crăciun, *Linear independence of powers for polynomials*, arXiv:2507.10163 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace Polynomial

open UniqueFactorizationMonoid

/-- Scoped classical `StrongNormalizedGCDMonoid` instance on a field `K` at low priority inside
`namespace Polynomial` so that `radical` and `normalizedFactors` on `K[X]` are available
without adding `[DecidableEq K]` to public signatures and without polluting global typeclass
synthesis. -/
noncomputable scoped instance (priority := 50) instStrongNormalizedGCDMonoidOfFieldGenMason
    {K : Type*} [Field K] : StrongNormalizedGCDMonoid K :=
  @CommGroupWithZero.instStrongNormalizedGCDMonoid K _ (Classical.decEq K)

section GeneralizedMason

open scoped Polynomial

/-- **Generalized Mason–Stothers inequality (arbitrary characteristic, Wronskian form).** If
`p : Fin (m + 2) → K[X]` is setwise coprime (`Ideal.span (Set.range p) = ⊤`), sums to zero, and
has nonvanishing `(m + 1) × (m + 1)` Hasse Wronskian `hasseWronskian (p ∘ Fin.succ) ≠ 0`, then
for every `i : Fin (m + 2)`,
`(p i).natDegree + (m + 1).choose 2 ≤ (m + 1).choose 2 * (radical (∏ j, p j)).natDegree`. -/
theorem natDegree_add_choose_two_le_choose_two_mul_natDegree_radical
    {K : Type*} [Field K] {m : ℕ} {p : Fin (m + 2) → K[X]}
    (hsum : ∑ i, p i = 0) (hcop : Ideal.span (Set.range p) = ⊤)
    (hwronsk : hasseWronskian (p ∘ Fin.succ) ≠ 0) (i : Fin (m + 2)) :
    (p i).natDegree + (m + 1).choose 2 ≤
      (m + 1).choose 2 * (radical (∏ j, p j)).natDegree := by
  classical
  have hp0 : ∀ j : Fin (m + 2), p j ≠ 0 :=
    ne_zero_of_sum_eq_zero_of_hasseWronskian_ne_zero hsum hwronsk
  let W : K[X] := hasseWronskian (p ∘ Fin.succ)
  let P : K[X] := ∏ j : Fin (m + 2), p j
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hp0 j
  have hW_ne : W ≠ 0 := hwronsk
  let c : ℕ := (m + 1).choose 2
  have hq_dvd_W : ∀ q ∈ primeFactors P, q ^ ((normalizedFactors P).count q - c) ∣ W := by
    intro q hq
    have hq_mem : q ∈ normalizedFactors P := mem_primeFactors.mp hq
    have hq_irr : Irreducible q := irreducible_of_normalized_factor q hq_mem
    have hnot_all : ∃ r : Fin (m + 2), ¬ q ∣ p r := by
      by_contra hall
      push Not at hall
      exact hq_irr.not_isUnit
        ((ideal_span_range_eq_top_iff_forall_isUnit_of_dvd p).mp hcop q hall)
    obtain ⟨r, hr⟩ := hnot_all
    let e : Fin (m + 1) → ℕ := fun l ↦ (normalizedFactors (p (r.succAbove l))).count q
    have he_dvd : ∀ l : Fin (m + 1), q ^ e l ∣ p (r.succAbove l) := by
      intro l
      have hne_l : p (r.succAbove l) ≠ 0 := hp0 _
      have hq_ne : q ≠ 0 := hq_irr.ne_zero
      rw [dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero _ hq_ne) hne_l,
        Multiset.le_iff_count]
      intro a
      rw [normalizedFactors_pow, normalizedFactors_irreducible hq_irr, Multiset.nsmul_singleton]
      have hnorm_q : normalize q = q := normalize_normalized_factor q hq_mem
      rw [hnorm_q, Multiset.count_replicate]
      split_ifs with ha
      · subst ha; exact le_rfl
      · exact Nat.zero_le _
    have hdvd_Wr : q ^ ((∑ l, e l) - c) ∣ hasseWronskian (p ∘ r.succAbove) :=
      pow_sum_sub_choose_two_dvd_hasseWronskian q (p ∘ r.succAbove) e he_dvd
    have hassoc : Associated (hasseWronskian (p ∘ r.succAbove)) W := by
      simpa [W, Fin.succAbove_zero] using
        associated_hasseWronskian_succAbove_of_sum_eq_zero hsum r 0
    have hcount_r : (normalizedFactors (p r)).count q = 0 :=
      Multiset.count_eq_zero_of_notMem fun hqr ↦ hr (dvd_of_mem_normalizedFactors hqr)
    have hcount_prod : ∀ s : Finset (Fin (m + 1)),
        (normalizedFactors (∏ l ∈ s, p (r.succAbove l))).count q =
          ∑ l ∈ s, (normalizedFactors (p (r.succAbove l))).count q := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert l s hls ih =>
        rw [Finset.prod_insert hls, normalizedFactors_mul (hp0 _)
          (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hp0 _), Multiset.count_add, ih,
          Finset.sum_insert hls]
    have hcount_P : (normalizedFactors P).count q = ∑ l : Fin (m + 1), e l := by
      have hP_split : P = p r * ∏ l : Fin (m + 1), p (r.succAbove l) :=
        Fin.prod_univ_succAbove p r
      have hprod_ne : (∏ l : Fin (m + 1), p (r.succAbove l)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun l _ ↦ hp0 _
      rw [hP_split, normalizedFactors_mul (hp0 r) hprod_ne, Multiset.count_add, hcount_r, zero_add]
      exact hcount_prod Finset.univ
    rw [hcount_P]
    exact hdvd_Wr.trans hassoc.dvd
  let D : K[X] := ∏ q ∈ primeFactors P, q ^ ((normalizedFactors P).count q - c)
  have hD_dvd_W : D ∣ W := by
    refine Finset.prod_dvd_of_isRelPrime (fun q₁ hq₁ q₂ hq₂ hne ↦ ?_) hq_dvd_W
    exact (pairwise_primeFactors_isRelPrime hq₁ hq₂ hne).pow
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq ↦
    pow_ne_zero _ (irreducible_of_normalized_factor q (mem_primeFactors.mp hq)).ne_zero
  have hRHS_ne : D * (radical P) ^ c ≠ 0 := mul_ne_zero hD_ne (pow_ne_zero c radical_ne_zero)
  have hP_dvd : P ∣ D * (radical P) ^ c := by
    rw [dvd_iff_normalizedFactors_le_normalizedFactors hP0 hRHS_ne, Multiset.le_iff_count]
    intro q
    by_cases hq : q ∈ normalizedFactors P
    · have hq_pf : q ∈ primeFactors P := mem_primeFactors.mpr hq
      have hq_irr : Irreducible q := irreducible_of_normalized_factor q hq
      have hq_pow_dvd : q ^ ((normalizedFactors P).count q - c + c) ∣ D * (radical P) ^ c := by
        rw [pow_add]
        refine mul_dvd_mul (Finset.dvd_prod_of_mem _ hq_pf) (pow_dvd_pow_of_dvd ?_ c)
        exact (dvd_radical_iff_of_irreducible hq_irr hP0).mpr (dvd_of_mem_normalizedFactors hq)
      have hcount_le := (dvd_iff_normalizedFactors_le_normalizedFactors
        (pow_ne_zero _ hq_irr.ne_zero) hRHS_ne).mp hq_pow_dvd
      have hq_le := Multiset.le_iff_count.mp hcount_le q
      rw [normalizedFactors_pow, normalizedFactors_irreducible hq_irr, Multiset.nsmul_singleton,
        normalize_normalized_factor q hq, Multiset.count_replicate_self] at hq_le
      omega
    · rw [Multiset.count_eq_zero_of_notMem hq]
      exact Nat.zero_le _
  let Wi : K[X] := hasseWronskian (p ∘ i.succAbove)
  have hassoc_i : Associated Wi W := by
    simpa [Wi, W, Fin.succAbove_zero] using
      associated_hasseWronskian_succAbove_of_sum_eq_zero hsum i 0
  have hWi_ne : Wi ≠ 0 := fun h0 ↦ hW_ne (hassoc_i.eq_zero_iff.mp h0)
  have hWi_deg : Wi.natDegree = W.natDegree :=
    natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hassoc_i)
  have hW_deg_le : W.natDegree + c ≤ ∑ l : Fin (m + 1), (p (i.succAbove l)).natDegree := by
    rw [← hWi_deg]
    exact natDegree_hasseWronskian_add_choose_two_le_sum hWi_ne
  have hD_deg_le : D.natDegree ≤ W.natDegree := natDegree_le_of_dvd hD_dvd_W hW_ne
  have hP_deg_le : P.natDegree ≤ D.natDegree + c * (radical P).natDegree := by
    calc P.natDegree
        ≤ (D * (radical P) ^ c).natDegree := natDegree_le_of_dvd hP_dvd hRHS_ne
      _ ≤ D.natDegree + ((radical P) ^ c).natDegree := natDegree_mul_le
      _ ≤ D.natDegree + c * (radical P).natDegree :=
        Nat.add_le_add_left natDegree_pow_le D.natDegree
  have hP_deg_eq : P.natDegree = (p i).natDegree +
      ∑ l : Fin (m + 1), (p (i.succAbove l)).natDegree := by
    have hP_split : P = p i * ∏ l : Fin (m + 1), p (i.succAbove l) := Fin.prod_univ_succAbove p i
    have hprod_ne : (∏ l : Fin (m + 1), p (i.succAbove l)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l _ ↦ hp0 _
    rw [hP_split, natDegree_mul (hp0 i) hprod_ne, natDegree_prod _ _ fun l _ ↦ hp0 _]
  dsimp only [c, P] at hP_deg_le hP_deg_eq hW_deg_le
  omega

/-- **Generalized Mason–Stothers inequality (`char zero`, span-dimension form).** Over a field
`K` of characteristic zero, if `2 ≤ k` and `p : Fin k → K[X]` is setwise coprime, sums to zero,
and spans a subspace of dimension `k - 1` over `K`, then for every `i : Fin k`,
`(p i).natDegree + (k - 1).choose 2 ≤ (k - 1).choose 2 * (radical (∏ j, p j)).natDegree`. -/
theorem natDegree_add_choose_two_le_choose_two_mul_natDegree_radical_of_finrank
    {K : Type*} [Field K] [CharZero K] {k : ℕ} (hk : 2 ≤ k)
    {p : Fin k → K[X]} (hsum : ∑ i, p i = 0)
    (hdim : Module.finrank K (Submodule.span K (Set.range p)) = k - 1)
    (hcop : Ideal.span (Set.range p) = ⊤) (i : Fin k) :
    (p i).natDegree + (k - 1).choose 2 ≤
      (k - 1).choose 2 * (radical (∏ j, p j)).natDegree := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hli := linearIndependent_succAbove_of_sum_eq_zero_of_finrank hsum (hdim.trans (by omega)) 0
  have hwronsk : hasseWronskian (p ∘ Fin.succ) ≠ 0 :=
    hasseWronskian_ne_zero_of_linearIndependent (by simpa only [Fin.succAbove_zero] using hli)
  exact natDegree_add_choose_two_le_choose_two_mul_natDegree_radical hsum hcop hwronsk i

/-- When `3 ≤ k` under the hypotheses of generalized Mason–Stothers, the product `∏ j, p j`
has at least one prime factor: `1 ≤ (radical (∏ j, p j)).natDegree`. -/
theorem one_le_natDegree_radical_of_sum_eq_zero
    {K : Type*} [Field K] [CharZero K] {k : ℕ} (hk : 3 ≤ k)
    {p : Fin k → K[X]} (hsum : ∑ i, p i = 0)
    (hdim : Module.finrank K (Submodule.span K (Set.range p)) = k - 1)
    (hcop : Ideal.span (Set.range p) = ⊤) :
    1 ≤ (radical (∏ j, p j)).natDegree := by
  have hbound := natDegree_add_choose_two_le_choose_two_mul_natDegree_radical_of_finrank
    (by omega) hsum hdim hcop ⟨0, by omega⟩
  have hchoose : 1 ≤ (k - 1).choose 2 := Nat.choose_pos (by omega)
  by_contra hrad
  have hrad0 : (radical (∏ j, p j)).natDegree = 0 := by omega
  rw [hrad0, mul_zero] at hbound
  omega

/-- Subtraction form of the generalized Mason–Stothers inequality: over a field `K` of
characteristic zero, any setwise coprime family `p : Fin k → K[X]` summing to zero and spanning a
subspace of dimension `k - 1` over `K` satisfies
`(p i).natDegree ≤ (k - 1).choose 2 * ((radical (∏ j, p j)).natDegree - 1)`. -/
theorem natDegree_le_choose_two_mul_natDegree_radical_sub_one
    {K : Type*} [Field K] [CharZero K] {k : ℕ}
    {p : Fin k → K[X]} (hsum : ∑ i, p i = 0)
    (hdim : Module.finrank K (Submodule.span K (Set.range p)) = k - 1)
    (hcop : Ideal.span (Set.range p) = ⊤) (i : Fin k) :
    (p i).natDegree ≤ (k - 1).choose 2 * ((radical (∏ j, p j)).natDegree - 1) := by
  rcases k with _ | _ | m
  · exact i.elim0
  · have hp0 : p 0 = 0 := by rwa [Fin.sum_univ_one] at hsum
    have hu : IsUnit (0 : K[X]) :=
      (ideal_span_range_eq_top_iff_forall_isUnit_of_dvd p).mp hcop 0 fun j ↦ by
        fin_cases j
        change (0 : K[X]) ∣ p 0
        rw [hp0]
    exact absurd hu not_isUnit_zero
  · have hk : 2 ≤ m + 2 := by omega
    have hbound := natDegree_add_choose_two_le_choose_two_mul_natDegree_radical_of_finrank
      hk hsum hdim hcop i
    rcases eq_or_ne m 0 with rfl | hm
    · have hc0 : (0 + 2 - 1).choose 2 = 0 := by decide
      simp only [hc0, zero_mul, add_zero] at hbound ⊢
      omega
    · have hrad_pos : 1 ≤ (radical (∏ j, p j)).natDegree :=
        one_le_natDegree_radical_of_sum_eq_zero (by omega) hsum hdim hcop
      have hsub : (m + 2 - 1).choose 2 * ((radical (∏ j, p j)).natDegree - 1) =
          (m + 2 - 1).choose 2 * (radical (∏ j, p j)).natDegree - (m + 2 - 1).choose 2 := by
        rw [Nat.mul_sub, mul_one]
      change (p i).natDegree ≤
        (m + 2 - 1).choose 2 * ((radical (∏ j, p j)).natDegree - 1)
      rw [hsub]
      exact Nat.le_sub_of_add_le hbound

end GeneralizedMason

section AlgClosedAndThreeTerm

open scoped Polynomial

/-- Over an algebraically closed field `K`, a family `p : ι → K[X]` generates the unit ideal `⊤`
if and only if the polynomials `p i` have no common root in `K`. -/
theorem ideal_span_eq_top_iff_not_exists_isRoot {K : Type*} [Field K] [IsAlgClosed K]
    {ι : Type*} (p : ι → K[X]) :
    Ideal.span (Set.range p) = ⊤ ↔ ∀ a : K, ∃ i, ¬ (p i).IsRoot a := by
  classical
  constructor
  · intro htop a
    by_contra hall
    push Not at hall
    exact (irreducible_X_sub_C a).not_isUnit
      ((ideal_span_range_eq_top_iff_forall_isUnit_of_dvd p).mp htop (X - C a)
        fun i ↦ dvd_iff_isRoot.mpr (hall i))
  · intro hroot
    rw [ideal_span_range_eq_top_iff_forall_isUnit_of_dvd]
    intro d hdvd
    by_contra hd_nunit
    by_cases hd0 : d = 0
    · obtain ⟨i, hi⟩ := hroot 0
      obtain ⟨c, hc⟩ := hdvd i
      exact hi (by simp [hc, hd0])
    · have hd_deg : d.degree ≠ 0 := fun h0 ↦ hd_nunit (isUnit_iff_degree_eq_zero.mpr h0)
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_root d hd_deg
      obtain ⟨i, hi⟩ := hroot a
      exact hi (ha.dvd (hdvd i))

/-- Over an algebraically closed field `K`, the degree of `radical f` of a nonzero polynomial
`f : K[X]` equals the number `Nat.card {a : K // f.IsRoot a}` of distinct roots of `f` in `K`. -/
theorem natDegree_radical_eq_natCard_isRoot {K : Type*} [Field K] [IsAlgClosed K]
    {f : K[X]} (hf : f ≠ 0) :
    (radical f).natDegree = Nat.card {a : K // f.IsRoot a} := by
  let g : K[X] := radical f
  have hg0 : g ≠ 0 := radical_ne_zero
  have hsq : Squarefree g := squarefree_radical
  have hfin : Finite g.Factors := Factors.finite hg0
  let _ : Fintype g.Factors := Fintype.ofFinite g.Factors
  have hassoc := Factors.associated_prod hsq
  have hdeg_g : g.natDegree = ∑ p : g.Factors, (p : K[X]).natDegree := by
    rw [← natDegree_prod _ _ fun p _ ↦ p.ne_zero]
    exact (natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hassoc)).symm
  have hp_deg : ∀ p : g.Factors, (p : K[X]).natDegree = 1 := fun p ↦
    natDegree_eq_of_degree_eq_some
      (@IsAlgClosed.degree_eq_one_of_irreducible K _ _ _ p.irreducible)
  have hcard_fac : g.natDegree = Fintype.card g.Factors := by
    rw [hdeg_g]
    have hsum : ∑ p : g.Factors, (p : K[X]).natDegree = ∑ _ : g.Factors, 1 :=
      Finset.sum_congr rfl fun p _ ↦ hp_deg p
    rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  let e1 : g.Factors ≃ {p : g.Factors // (p : K[X]).natDegree = 1} :=
    (Equiv.subtypeUnivEquiv hp_deg).symm
  let e2 : {x : K // g.eval x = 0} ≃ {a : K // f.IsRoot a} :=
    Equiv.subtypeEquivRight fun a ↦ by
      change g.IsRoot a ↔ f.IsRoot a
      rw [← dvd_iff_isRoot, ← dvd_iff_isRoot]
      exact dvd_radical_iff_of_irreducible (irreducible_X_sub_C a) hf
  have htot : g.Factors ≃ {a : K // f.IsRoot a} := e1.trans (Factors.linearEquivRoots.trans e2)
  rw [hcard_fac, ← Nat.card_eq_fintype_card, Nat.card_congr htot]

/-- Generalized Mason–Stothers inequality over an algebraically closed field of characteristic
zero, stated directly in terms of having no common root and the distinct root count
`Nat.card {a : K // (∏ j, p j).IsRoot a}`. -/
theorem natDegree_le_choose_two_mul_natCard_isRoot_sub_one
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {k : ℕ}
    {p : Fin k → K[X]} (hsum : ∑ i, p i = 0)
    (hdim : Module.finrank K (Submodule.span K (Set.range p)) = k - 1)
    (hno_root : ∀ a : K, ∃ i, ¬ (p i).IsRoot a) (i : Fin k) :
    (p i).natDegree ≤
      (k - 1).choose 2 * (Nat.card {a : K // (∏ j, p j).IsRoot a} - 1) := by
  rcases k with _ | _ | m
  · exact i.elim0
  · have hp0 : p 0 = 0 := by rwa [Fin.sum_univ_one] at hsum
    obtain ⟨j, hj⟩ := hno_root 0
    fin_cases j
    exact absurd (by simp [hp0] : (p 0).IsRoot 0) hj
  · have hcop : Ideal.span (Set.range p) = ⊤ :=
      (ideal_span_eq_top_iff_not_exists_isRoot p).mpr hno_root
    have hne : ∀ j : Fin (m + 2), p j ≠ 0 :=
      ne_zero_of_sum_eq_zero_of_finrank hsum (hdim.trans (by omega))
    have hP0 : (∏ j : Fin (m + 2), p j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hne j
    have hbound := natDegree_le_choose_two_mul_natDegree_radical_sub_one hsum hdim hcop i
    rwa [natDegree_radical_eq_natCard_isRoot hP0] at hbound

private theorem span_three_eq_span_two {K : Type*} [Field K] {a b c : K[X]}
    (hsum : a + b + c = 0) :
    Submodule.span K (Set.range ![a, b, c]) = Submodule.span K (Set.range ![a, b]) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
    · have hc : c = -(a + b) := eq_neg_of_add_eq_zero_right hsum
      dsimp only [Matrix.cons_val]
      rw [hc]
      exact neg_mem
        (add_mem (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩))
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩

/-- Recovery of the classical three-term Mason–Stothers inequality from the `k = 3` case of
generalized Mason–Stothers under setwise coprimality `Ideal.span {a, b, c} = ⊤`. -/
theorem natDegree_add_one_le_natDegree_radical_of_three_terms
    {K : Type*} [Field K] [CharZero K] {a b c : K[X]}
    (hsum : a + b + c = 0) (hcop : Ideal.span ({a, b, c} : Set K[X]) = ⊤)
    (hpos : 0 < max (max a.natDegree b.natDegree) c.natDegree) :
    max (max a.natDegree b.natDegree) c.natDegree + 1 ≤
      (radical (a * b * c)).natDegree := by
  classical
  let p : Fin 3 → K[X] := ![a, b, c]
  have hrng : Set.range p = {a, b, c} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [p]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hsum_p : ∑ i : Fin 3, p i = 0 := by
    simpa only [Fin.sum_univ_three, p, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, add_assoc] using hsum
  have hcop_p : Ideal.span (Set.range p) = ⊤ := by rwa [hrng]
  have hdim_le : Module.finrank K (Submodule.span K (Set.range p)) ≤ 2 := by
    rw [span_three_eq_span_two hsum]
    refine (finrank_span_le_card (R := K) (Set.range ![a, b])).trans ?_
    rw [Set.toFinset_range]
    exact Finset.card_image_le.trans (by simp)
  have hdim_gt_one : 1 < Module.finrank K (Submodule.span K (Set.range p)) := by
    by_contra hle
    have hle1 : Module.finrank K (Submodule.span K (Set.range p)) ≤ 1 := by omega
    have : Module.Finite K (Submodule.span K (Set.range p)) :=
      Module.Finite.span_of_finite K (Set.finite_range p)
    have hx_absurd : ∀ x ∈ ({a, b, c} : Set K[X]), 0 < x.natDegree → False := by
      intro x hx hdeg
      have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
      have hx_mem : x ∈ Submodule.span K (Set.range p) :=
        Submodule.subset_span (hrng ▸ hx)
      have hdvd_y : ∀ y ∈ ({a, b, c} : Set K[X]), x ∣ y := by
        intro y hy
        have hy_mem : y ∈ Submodule.span K (Set.range p) :=
          Submodule.subset_span (hrng ▸ hy)
        have hnli : ¬ LinearIndependent K ![x, y] := by
          intro hli
          have hsub : Submodule.span K (Set.range ![x, y]) ≤ Submodule.span K (Set.range p) := by
            rw [Submodule.span_le]
            rintro _ ⟨j, rfl⟩
            fin_cases j <;> assumption
          have h2 : Module.finrank K (Submodule.span K (Set.range ![x, y])) = 2 := by
            simpa using finrank_span_eq_card hli
          have hle2 := h2 ▸ Submodule.finrank_mono hsub
          omega
        obtain ⟨f, hfsum, j₀, hj₀⟩ := Fintype.not_linearIndependent_iff.mp hnli
        rw [Fin.sum_univ_two] at hfsum
        have hf1 : f 1 ≠ 0 := by
          intro hf1_0
          rw [hf1_0, zero_smul, add_zero] at hfsum
          have hf0 : f 0 = 0 := (smul_eq_zero.mp hfsum).resolve_right hx0
          fin_cases j₀ <;> simp_all
        refine ⟨C (-f 0 / f 1), ?_⟩
        have hlin : f 1 • y = -(f 0 • x) := eq_neg_of_add_eq_zero_right hfsum
        have hy_eq : y = (-f 0 / f 1) • x := by
          calc y = (f 1)⁻¹ • (f 1 • y) := by rw [inv_smul_smul₀ hf1]
            _ = (f 1)⁻¹ • (-(f 0 • x)) := by rw [hlin]
            _ = (-f 0 / f 1) • x := by
              rw [smul_neg, smul_smul, ← neg_smul, div_eq_inv_mul, mul_neg]
        rw [hy_eq, smul_eq_C_mul]
        ring
      have hunit : IsUnit x :=
        (ideal_span_range_eq_top_iff_forall_isUnit_of_dvd p).mp hcop_p x
          fun j ↦ hdvd_y (p j) (hrng ▸ ⟨j, rfl⟩)
      have hdeg0 := natDegree_eq_zero_of_isUnit hunit
      omega
    rcases lt_max_iff.mp hpos with hab | hc
    · rcases lt_max_iff.mp hab with ha | hb
      · exact hx_absurd a (Set.mem_insert a _) ha
      · exact hx_absurd b (Set.mem_insert_of_mem a (Set.mem_insert b _)) hb
    · exact hx_absurd c
        (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b (Set.mem_singleton c))) hc
  have hdim : Module.finrank K (Submodule.span K (Set.range p)) = 2 := by omega
  have hbound : ∀ i : Fin 3, (p i).natDegree + 1 ≤ (radical (a * b * c)).natDegree := by
    intro i
    have h0 := natDegree_add_choose_two_le_choose_two_mul_natDegree_radical_of_finrank
      (by omega : 2 ≤ 3) hsum_p (by simpa using hdim) hcop_p i
    have hprod : (∏ j : Fin 3, p j) = a * b * c := by
      simp [p, Fin.prod_univ_three, mul_assoc]
    rw [hprod] at h0
    simpa using h0
  have ha := hbound 0
  have hb := hbound 1
  have hc := hbound 2
  change a.natDegree + 1 ≤ _ at ha
  change b.natDegree + 1 ≤ _ at hb
  change c.natDegree + 1 ≤ _ at hc
  omega

end AlgClosedAndThreeTerm

section Witnesses

open scoped Polynomial

/-- Exact `k = 4` equality witness over `ℚ[X]`: the tuple `![X ^ 3, -(X - 1) ^ 3,
-(3 * X * (X - 1)), -1]` sums to zero, spans dimension `3`, is setwise coprime, and achieves
`(p 0).natDegree + (4 - 1).choose 2 = (4 - 1).choose 2 * (radical (∏ j, p j)).natDegree` (with
`3 + 3 = 3 * 2`). -/
theorem exists_generalizedMason_four_term_eq_rat :
    ∃ p : Fin 4 → ℚ[X],
      ∑ i, p i = 0 ∧
      Module.finrank ℚ (Submodule.span ℚ (Set.range p)) = 3 ∧
      Ideal.span (Set.range p) = ⊤ ∧
      (p 0).natDegree + (4 - 1).choose 2 =
        (4 - 1).choose 2 * (radical (∏ j, p j)).natDegree := by
  classical
  let p : Fin 4 → ℚ[X] := ![X ^ 3, -(X - 1) ^ 3, -(3 * X * (X - 1)), -1]
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · simp only [p, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · let q : Fin 3 → ℚ[X] := ![p 0, p 2, p 3]
    have hspan : Submodule.span ℚ (Set.range p) = Submodule.span ℚ (Set.range q) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact Submodule.subset_span ⟨0, rfl⟩
        · have hp1 : p 1 = -(p 0 + p 2 + p 3) := by
            simp only [p, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            ring
          change p 1 ∈ _
          rw [hp1]
          exact neg_mem (add_mem (add_mem (Submodule.subset_span ⟨0, rfl⟩)
            (Submodule.subset_span ⟨1, rfl⟩)) (Submodule.subset_span ⟨2, rfl⟩))
        · exact Submodule.subset_span ⟨1, rfl⟩
        · exact Submodule.subset_span ⟨2, rfl⟩
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact Submodule.subset_span ⟨0, rfl⟩
        · exact Submodule.subset_span ⟨2, rfl⟩
        · exact Submodule.subset_span ⟨3, rfl⟩
    have hnz : ∀ j : Fin 3, q j ≠ 0 := by
      intro j
      fin_cases j
      · exact pow_ne_zero 3 X_ne_zero
      · exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) X_ne_zero)
          (by simpa only [C_1] using X_sub_C_ne_zero (1 : ℚ)))
      · exact neg_ne_zero.mpr one_ne_zero
    have hdeg_xsub1 : (X - 1 : ℚ[X]).natDegree = 1 := by
      rw [← map_one C]
      exact natDegree_X_sub_C (1 : ℚ)
    have hinj : Function.Injective fun j : Fin 3 ↦ (q j).natDegree := by
      intro i j hij
      have h0 : (q 0).natDegree = 3 := natDegree_X_pow 3
      have h1 : (q 1).natDegree = 2 := by
        change (-(3 * X * (X - 1) : ℚ[X])).natDegree = 2
        rw [natDegree_neg, mul_assoc, show (3 : ℚ[X]) = C 3 from rfl,
          natDegree_C_mul (by norm_num : (3 : ℚ) ≠ 0),
          natDegree_mul X_ne_zero (by simpa only [C_1] using X_sub_C_ne_zero (1 : ℚ)),
          natDegree_X, hdeg_xsub1]
      have h2 : (q 2).natDegree = 0 := by simp [q, p]
      fin_cases i <;> fin_cases j <;> simp_all
    have hli : LinearIndependent ℚ q :=
      linearIndependent_iff_hasseWronskian_ne_zero.mpr
        (hasseWronskian_ne_zero_of_injective_natDegree hnz hinj)
    rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]
  · rw [Ideal.eq_top_iff_one]
    have hm1 : (-1 : ℚ[X]) ∈ Ideal.span (Set.range p) := Ideal.subset_span ⟨3, rfl⟩
    simpa only [neg_neg] using (Ideal.span (Set.range p)).neg_mem hm1
  · have hprod : ∏ j : Fin 4, p j = C (-3 : ℚ) * (X ^ 4 * (X - 1) ^ 4) := by
      simp only [p, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, map_neg, map_ofNat]
      ring
    have hcop_x : IsCoprime (X ^ 4 : ℚ[X]) ((X - 1) ^ 4) :=
      IsCoprime.pow ⟨1, -1, by ring⟩
    have hmonic_xsub1 : (X - 1 : ℚ[X]).Monic := by
      simpa only [C_1] using monic_X_sub_C (1 : ℚ)
    have hrad : radical (∏ j : Fin 4, p j) = X * (X - 1) := by
      rw [hprod, radical_mul_of_isUnit_left (isUnit_C.mpr (by norm_num : (-3 : ℚ) ≠ 0).isUnit),
        radical_mul hcop_x.isRelPrime, radical_pow _ (by decide), radical_pow _ (by decide),
        radical_of_prime irreducible_X.prime,
        radical_of_prime (by simpa only [C_1] using (irreducible_X_sub_C (1 : ℚ)).prime),
        monic_X.normalize_eq_self, hmonic_xsub1.normalize_eq_self]
    have hdeg_p0 : (p 0).natDegree = 3 := natDegree_X_pow 3
    have hdeg_xsub1 : (X - 1 : ℚ[X]).natDegree = 1 := by
      rw [← map_one C]
      exact natDegree_X_sub_C (1 : ℚ)
    have hdeg_rad : (radical (∏ j : Fin 4, p j)).natDegree = 2 := by
      rw [hrad, natDegree_mul X_ne_zero (by simpa only [C_1] using X_sub_C_ne_zero (1 : ℚ)),
        natDegree_X, hdeg_xsub1]
    rw [hdeg_p0, hdeg_rad]
    decide

/-- Sharpness of setwise coprimality: over any field `K`, multiplying `X - (X - 1) - 1 = 0` by
`X ^ 3` yields nonzero polynomials spanning dimension `2` and summing to zero whose common factor
breaks generalized Mason–Stothers. -/
theorem exists_not_generalizedMason_of_not_coprime
    (K : Type*) [Field K] :
    ∃ p : Fin 3 → K[X],
      (∀ i, p i ≠ 0) ∧
      ∑ i, p i = 0 ∧
      Module.finrank K (Submodule.span K (Set.range p)) = 2 ∧
      Ideal.span (Set.range p) ≠ ⊤ ∧
      ¬ ((p 0).natDegree + (3 - 1).choose 2 ≤
        (3 - 1).choose 2 * (radical (∏ j, p j)).natDegree) := by
  classical
  let p : Fin 3 → K[X] := ![X ^ 4, -(X ^ 3 * (X - 1)), -(X ^ 3)]
  refine ⟨p, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact pow_ne_zero 4 X_ne_zero
    · exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 3 X_ne_zero)
        (by simpa only [C_1] using X_sub_C_ne_zero (1 : K)))
    · exact neg_ne_zero.mpr (pow_ne_zero 3 X_ne_zero)
  · simp only [p, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · have hspan : Submodule.span K (Set.range p) = Submodule.span K (Set.range ![p 0, p 2]) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact Submodule.subset_span ⟨0, rfl⟩
        · have hp1 : p 1 = -(p 0 + p 2) := by
            simp only [p, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            ring
          change p 1 ∈ _
          rw [hp1]
          exact neg_mem
            (add_mem (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩))
        · exact Submodule.subset_span ⟨1, rfl⟩
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact Submodule.subset_span ⟨0, rfl⟩
        · exact Submodule.subset_span ⟨2, rfl⟩
    have hli : LinearIndependent K ![p 0, p 2] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_two] at hc
      have h0 : c 0 = 0 := by
        have hc4 := congrArg (fun f : K[X] ↦ f.coeff 4) hc
        simpa [p, smul_eq_C_mul] using hc4
      have h1 : c 1 = 0 := by
        have hc3 := congrArg (fun f : K[X] ↦ f.coeff 3) hc
        simp only [h0, zero_smul, zero_add, p, Fin.isValue, Matrix.cons_val,
          AddMonoidAlgebra.coeff_smul_apply, coeff_neg, coeff_X_pow, smul_eq_mul, coeff_zero] at hc3
        simpa using hc3
      intro i
      fin_cases i <;> assumption
    rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]
  · intro htop
    have hdvd : ∀ i : Fin 3, (X : K[X]) ∣ p i := fun i ↦ by
      fin_cases i
      · exact dvd_pow_self X (by decide)
      · exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_pow_self X (by decide)) _)
      · exact dvd_neg.mpr (dvd_pow_self X (by decide))
    exact irreducible_X.not_isUnit
      ((ideal_span_range_eq_top_iff_forall_isUnit_of_dvd p).mp htop X hdvd)
  · have hprod : ∏ j : Fin 3, p j = X ^ 10 * (X - 1) := by
      simp only [p, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    have hrad_dvd : radical (∏ j : Fin 3, p j) ∣ X * (X - 1) := by
      rw [hprod]
      exact radical_mul_dvd.trans (mul_dvd_mul (radical_pow_dvd.trans radical_dvd_self)
        radical_dvd_self)
    have hne_rhs : (X * (X - 1) : K[X]) ≠ 0 :=
      mul_ne_zero X_ne_zero (by simpa only [C_1] using X_sub_C_ne_zero (1 : K))
    have hdeg_xsub1 : (X - 1 : K[X]).natDegree = 1 := by
      rw [← map_one C]
      exact natDegree_X_sub_C (1 : K)
    have hrad_deg : (radical (∏ j : Fin 3, p j)).natDegree ≤ 2 := by
      refine (natDegree_le_of_dvd hrad_dvd hne_rhs).trans ?_
      rw [natDegree_mul X_ne_zero (by simpa only [C_1] using X_sub_C_ne_zero (1 : K)),
        natDegree_X, hdeg_xsub1]
    have hp0_deg : (p 0).natDegree = 4 := natDegree_X_pow 4
    have hchoose : (3 - 1).choose 2 = 1 := by decide
    rw [hp0_deg, hchoose]
    omega

/-- Sharpness of characteristic zero: over any field `K` of characteristic `5` (for instance
`ZMod 5`), the Frobenius identity `X ^ 5 + (1 - X) ^ 5 - 1 = 0` yields a `k = 3`, setwise coprime,
dimension-`2` counterexample to the generalized Mason–Stothers degree bound. -/
theorem exists_not_generalizedMason_of_charP
    (K : Type*) [Field K] [CharP K 5] :
    ∃ p : Fin 3 → K[X],
      ∑ i, p i = 0 ∧
      Module.finrank K (Submodule.span K (Set.range p)) = 2 ∧
      Ideal.span (Set.range p) = ⊤ ∧
      ¬ ((p 0).natDegree + (3 - 1).choose 2 ≤
        (3 - 1).choose 2 * (radical (∏ j, p j)).natDegree) := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let p : Fin 3 → K[X] := ![X ^ 5, (1 - X) ^ 5, -1]
  have hfrob : (1 - X : K[X]) ^ 5 = 1 - X ^ 5 := by
    rw [sub_pow_char (1 : K[X]) X, one_pow]
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · simp only [p, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hfrob]
    ring
  · have hspan : Submodule.span K (Set.range p) = Submodule.span K (Set.range ![p 0, p 2]) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact Submodule.subset_span ⟨0, rfl⟩
        · have hp1 : p 1 = -(p 0 + p 2) := by
            simp only [p, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val, hfrob]
            ring
          change p 1 ∈ _
          rw [hp1]
          exact neg_mem
            (add_mem (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩))
        · exact Submodule.subset_span ⟨1, rfl⟩
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact Submodule.subset_span ⟨0, rfl⟩
        · exact Submodule.subset_span ⟨2, rfl⟩
    have hli : LinearIndependent K ![p 0, p 2] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_two] at hc
      have h0 : c 0 = 0 := by
        have hc5 := congrArg (fun f : K[X] ↦ f.coeff 5) hc
        simpa [p, smul_eq_C_mul] using hc5
      have h1 : c 1 = 0 := by
        have hc0 := congrArg (fun f : K[X] ↦ f.coeff 0) hc
        simp only [h0, zero_smul, zero_add, p, Fin.isValue, Matrix.cons_val,
          AddMonoidAlgebra.coeff_smul_apply, coeff_neg,
          (AddMonoidAlgebra.coeff_one_zero (M := ℕ)), mul_neg, mul_one, smul_eq_mul, coeff_zero,
          neg_eq_zero] at hc0
        exact hc0
      intro i
      fin_cases i <;> assumption
    rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]
  · rw [Ideal.eq_top_iff_one]
    have hm1 : (-1 : K[X]) ∈ Ideal.span (Set.range p) := Ideal.subset_span ⟨2, rfl⟩
    simpa only [neg_neg] using (Ideal.span (Set.range p)).neg_mem hm1
  · have hprod : Associated (∏ j : Fin 3, p j) (X ^ 5 * (1 - X) ^ 5) := by
      have heq : ∏ j : Fin 3, p j = -(X ^ 5 * (1 - X) ^ 5) := by
        simp only [p, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        ring
      rw [heq]
      exact Associated.rfl.neg_left
    have hrad_dvd : radical (∏ j : Fin 3, p j) ∣ X * (1 - X) := by
      rw [radical_eq_of_associated hprod]
      exact radical_mul_dvd.trans (mul_dvd_mul (radical_pow_dvd.trans radical_dvd_self)
        (radical_pow_dvd.trans radical_dvd_self))
    have h1x_ne : (1 - X : K[X]) ≠ 0 := by
      intro h0
      have hc := congrArg (fun f : K[X] ↦ f.coeff 0) h0
      simp at hc
    have hne_rhs : (X * (1 - X) : K[X]) ≠ 0 := mul_ne_zero X_ne_zero h1x_ne
    have hdeg_1subx : (1 - X : K[X]).natDegree = 1 := by
      rw [← neg_sub X 1, natDegree_neg, ← map_one C]
      exact natDegree_X_sub_C (1 : K)
    have hrad_deg : (radical (∏ j : Fin 3, p j)).natDegree ≤ 2 := by
      refine (natDegree_le_of_dvd hrad_dvd hne_rhs).trans ?_
      rw [natDegree_mul X_ne_zero h1x_ne, natDegree_X, hdeg_1subx]
    have hp0_deg : (p 0).natDegree = 5 := natDegree_X_pow 5
    have hchoose : (3 - 1).choose 2 = 1 := by decide
    rw [hp0_deg, hchoose]
    omega

/-- Sharpness of the span-dimension condition `finrank = k - 1`: over `ℚ[X]`, `![X ^ 2, -(X ^ 2),
1, -1]` has four nonzero terms summing to zero and generating `⊤`, yet spans dimension `2 < 3` and
violates generalized Mason–Stothers. -/
theorem exists_not_generalizedMason_of_finrank_lt :
    ∃ p : Fin 4 → ℚ[X],
      (∀ i, p i ≠ 0) ∧
      ∑ i, p i = 0 ∧
      Module.finrank ℚ (Submodule.span ℚ (Set.range p)) < 3 ∧
      Ideal.span (Set.range p) = ⊤ ∧
      ¬ ((p 0).natDegree + (4 - 1).choose 2 ≤
        (4 - 1).choose 2 * (radical (∏ j, p j)).natDegree) := by
  classical
  let p : Fin 4 → ℚ[X] := ![X ^ 2, -(X ^ 2), 1, -1]
  refine ⟨p, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact pow_ne_zero 2 X_ne_zero
    · exact neg_ne_zero.mpr (pow_ne_zero 2 X_ne_zero)
    · exact one_ne_zero
    · exact neg_ne_zero.mpr one_ne_zero
  · simp only [p, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · have hspan : Submodule.span ℚ (Set.range p) = Submodule.span ℚ (Set.range ![p 0, p 2]) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact Submodule.subset_span ⟨0, rfl⟩
        · exact neg_mem (Submodule.subset_span ⟨0, rfl⟩)
        · exact Submodule.subset_span ⟨1, rfl⟩
        · exact neg_mem (Submodule.subset_span ⟨1, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact Submodule.subset_span ⟨0, rfl⟩
        · exact Submodule.subset_span ⟨2, rfl⟩
    rw [hspan]
    refine (finrank_span_le_card (R := ℚ) (Set.range ![p 0, p 2])).trans_lt ?_
    rw [Set.toFinset_range]
    exact Finset.card_image_le.trans_lt (by simp)
  · rw [Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨2, rfl⟩
  · have hprod : Associated (∏ j : Fin 4, p j) (X ^ 4) := by
      have heq : ∏ j : Fin 4, p j = X ^ 4 := by
        simp only [p, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        ring
      rw [heq]
    have hrad_dvd : radical (∏ j : Fin 4, p j) ∣ X := by
      rw [radical_eq_of_associated hprod]
      exact radical_pow_dvd.trans radical_dvd_self
    have hrad_deg : (radical (∏ j : Fin 4, p j)).natDegree ≤ 1 := by
      refine (natDegree_le_of_dvd hrad_dvd X_ne_zero).trans ?_
      rw [natDegree_X]
    have hp0_deg : (p 0).natDegree = 2 := natDegree_X_pow 2
    have hchoose : (4 - 1).choose 2 = 3 := by decide
    rw [hp0_deg, hchoose]
    omega

end Witnesses

end Polynomial
