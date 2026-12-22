module

public import PaperLib.FieldTheory.GaloisGroups.Alternating
public import PaperLib.Meta.Megatheorem
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Interval

import PaperLib.NumberTheory.Sieve.LargeSieve
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Tactic.Positivity
import TauCeti.FieldTheory.GaloisGroups.Reduction
import TauCeti.RingTheory.Polynomial.FactorDegrees
import TauCeti.RingTheory.Polynomial.Monic.Irreducible
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Probabilistic Galois Group Bounds for Random Monic Integral Polynomials in Boxes

This module proves Gallagher's large-sieve probabilistic Galois bound under standard Lean axioms
(using the multidimensional prime large sieve `PaperLib.prime_large_sieve_box`, finite-field
factorization-type counting, Dedekind reduction, Jordan's recognition criterion, and the prime
number theorem), states the Bary-Soroker–Koukoulopoulos–Kozma external pillar (`megatheorem`),
derives an unconditioned `@[megatheorem_corollary]` box bound, and proves unconditional base cases
and hypothesis-sharpness counterexamples under standard Lean axioms:

1. **Gallagher's large-sieve probabilistic Galois bound (proved under standard Lean axioms)**:
   - `PaperLib.Polynomial.gallagher_large_sieve_galois`: Gallagher's large-sieve bound
     (Gallagher 1973; Kowalski 2008, Theorem 4.2) stating that there exists an absolute constant
     `C > 0` such that for all `n ≥ 1`, `a : ℤ`, and `L ≥ 2`, the proportion of monic degree-`n`
     polynomials with coefficients in `(a, a + L] ∩ ℤ` failing to have full symmetric Galois group
     over `ℚ` is at most `C * n ^ 3 * Real.log L / Real.sqrt L`.
2. **Canonical external pillar (`megatheorem`)**:
   - `PaperLib.Polynomial.bkk_containsAlternating_of_const_ne_zero`: the
     Bary-Soroker–Koukoulopoulos–Kozma large Galois group theorem (*Invent. Math.* 233(3), 2023,
     Theorem 1(a) and Theorem 8) stating that there exist absolute constants `C > 0` and `c > 0`
     such that for all `n ≥ 1`, `a : ℤ`, and `L ≥ 33730` whose box `(a, a + L] ∩ ℤ` lies inside
     `[-exp(n ^ (1 / 3)), exp(n ^ (1 / 3))]`, the proportion of monic degree-`n` box polynomials
     with nonzero constant term (`c 0 ≠ 0`) whose Galois group over `ℚ` fails to contain the
     alternating group is at most `C * n ^ (-c)`.
3. **Unconditioned `@[megatheorem_corollary]` box bound**:
   - `PaperLib.Polynomial.card_box_not_containsAlternatingGaloisGroup_le_bkk`: combines the
     `c 0 ≠ 0` pillar with the elementary `c 0 = 0` hyperplane count (`≤ 1 / L`) to bound the
     unconditioned proportion of box polynomials failing `ContainsAlternatingGaloisGroup`
     by `1 / L + C * n ^ (-c)`.
4. **Unconditional base cases and sharpness counterexamples under standard Lean axioms**:
   - Base case `n = 1` (`PaperLib.Polynomial.card_box_not_hasFullSymmetricGaloisGroup_one_eq_zero`,
     `PaperLib.Polynomial.card_box_not_containsAlternatingGaloisGroup_one_eq_zero`): every
     degree-`1` monic polynomial over `ℚ` has full symmetric (and alternating-containing) Galois
     group, so the exceptional box count is `0`.
   - Gallagher sharpness at `L = 1` (`PaperLib.Polynomial.gallagher_sharpness_L_eq_one`): at
     `n = 2`, `a = -1`, `L = 1`, the exceptional fraction is `1` while
     `C * 2 ^ 3 * Real.log 1 / Real.sqrt 1 = 0 < 1` for every `C : ℝ`, showing `2 ≤ L` cannot be
     weakened to `1 ≤ L`.
   - BKK sharpness without `c 0 ≠ 0` (`PaperLib.Polynomial.bkk_sharpness_const_zero`,
     `PaperLib.Polynomial.not_exists_bkk_bound_without_const_ne_zero`): at `a = -1`, `L = 33730`,
     for every `n ≥ 3`, the exceptional fraction without `c 0 ≠ 0` is at least `1 / 33730`,
     refuting any `O(n ^ (-c))` upper bound (`c > 0`) when `c 0 ≠ 0` is omitted.

## Main declarations

* `PaperLib.Polynomial.gallagher_large_sieve_galois`,
  `PaperLib.Polynomial.bkk_containsAlternating_of_const_ne_zero`.
* `PaperLib.Polynomial.card_box_not_containsAlternatingGaloisGroup_le_bkk`.
* `PaperLib.Polynomial.card_box_not_hasFullSymmetricGaloisGroup_one_eq_zero`,
  `PaperLib.Polynomial.card_box_not_containsAlternatingGaloisGroup_one_eq_zero`,
  `PaperLib.Polynomial.gallagher_sharpness_L_eq_one`,
  `PaperLib.Polynomial.bkk_sharpness_const_zero`,
  `PaperLib.Polynomial.not_exists_bkk_bound_without_const_ne_zero`.

## References

* Lior Bary-Soroker, Noam Goldgraber, *Full Galois groups of polynomials with slowly growing
  coefficients*, arXiv:2404.13559 (2025) (source licensed under CC BY 4.0).
-/

public section

open Polynomial
open scoped BigOperators

namespace PaperLib.Polynomial

/-! ### 1. Proof of Gallagher's Large-Sieve Probabilistic Galois Bound -/

section GallagherProof

/-- Every linear monic polynomial `X + C c` over `ℚ` has full symmetric Galois group. -/
private lemma hasFullSymmetricGaloisGroup_X_add_C_rat (c : ℚ) :
    HasFullSymmetricGaloisGroup (X + C c : ℚ[X]) := by
  have hsep : (X + C c : ℚ[X]).Separable := by
    simpa [sub_neg_eq_add] using separable_X_sub_C (x := -c)
  rw [hasFullSymmetricGaloisGroup_iff_natCard_gal_eq_factorial_natDegree hsep]
  have hdeg : (X + C c : ℚ[X]).natDegree = 1 := natDegree_X_add_C c
  have hsplit : (X + C c : ℚ[X]).Splits := Splits.X_add_C c
  have : Unique (X + C c : ℚ[X]).Gal := Gal.uniqueGalOfSplits (X + C c : ℚ[X]) hsplit
  rw [hdeg, Nat.factorial_one, Nat.card_unique]

private lemma sum_pow_le_half_pow {p d : ℕ} (hp : 3 ≤ p) (hd : 1 ≤ d) :
    2 * ∑ k ∈ Finset.Icc 1 (d / 2), p ^ k ≤ p ^ d := by
  by_cases hd1 : d = 1
  · subst hd1; simp
  · set m := d / 2
    have hgeom : (p - 1) * ∑ k ∈ Finset.Icc 1 m, p ^ k + p = p ^ (m + 1) := by
      clear hd hd1
      induction m with
      | zero => simp
      | succ k ih =>
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), mul_add]
        have hstep : (p - 1) * p ^ (k + 1) + p ^ (k + 1) = p ^ (k + 1 + 1) := by
          rw [← add_one_mul, Nat.sub_add_cancel (by omega), ← pow_succ']
        omega
    have hpow_le : p ^ (m + 1) ≤ p ^ d := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul := Nat.mul_le_mul_right (∑ k ∈ Finset.Icc 1 m, p ^ k) (by omega : 2 ≤ p - 1)
    omega

private lemma card_monicIrreduciblesOfDegree_lower {p d : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (hd : 1 ≤ d) :
    p ^ d ≤ 2 * d * (monicIrreduciblesOfDegree (ZMod p) d).ncard := by
  classical
  have hp : p.Prime := Fact.out
  let F := GaloisField p d
  let _ : Fintype F := Fintype.ofFinite F
  have hFcard : Fintype.card F = p ^ d := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p d (by omega)
  have hFfinrank : Module.finrank (ZMod p) F = d := GaloisField.finrank p (by omega)
  let A : Finset F := Finset.univ.filter fun α : F ↦ (minpoly (ZMod p) α).natDegree = d
  let B : Finset F := Finset.univ.filter fun α : F ↦ (minpoly (ZMod p) α).natDegree < d
  have hdiv : ∀ α : F, (minpoly (ZMod p) α).natDegree ∣ d ∧ 1 ≤ (minpoly (ZMod p) α).natDegree := by
    intro α
    let K : IntermediateField (ZMod p) F := IntermediateField.adjoin (ZMod p) ({α} : Set F)
    have hint : IsIntegral (ZMod p) α := Algebra.IsIntegral.isIntegral α
    have hKfin : Module.finrank (ZMod p) K = (minpoly (ZMod p) α).natDegree :=
      IntermediateField.adjoin.finrank hint
    have hmul : Module.finrank (ZMod p) K * Module.finrank K F = Module.finrank (ZMod p) F :=
      Module.finrank_mul_finrank (ZMod p) K F
    rw [hKfin, hFfinrank] at hmul
    refine ⟨⟨Module.finrank K F, hmul.symm⟩, ?_⟩
    exact minpoly.natDegree_pos hint
  have hpart : Fintype.card F = A.card + B.card := by
    have hunion : A ∪ B = Finset.univ := by
      ext α; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      have := Nat.le_of_dvd (by omega) (hdiv α).1; omega
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun α hA hB ↦ by
      simp only [A, B, Finset.mem_filter] at hA hB; omega
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj]
  have hB_le : B.card ≤ ∑ k ∈ Finset.Icc 1 (d / 2), p ^ k := by
    let U : Finset F := (Finset.Icc 1 (d / 2)).biUnion fun k ↦
      (X ^ (p ^ k) - X : F[X]).roots.toFinset
    have hB_sub : B ⊆ U := by
      intro α hα
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hα
      set k := (minpoly (ZMod p) α).natDegree
      have hkdvd : k ∣ d := (hdiv α).1
      have hkpos : 1 ≤ k := (hdiv α).2
      have hk_le : k ≤ d / 2 := by
        obtain ⟨q, hq⟩ := hkdvd
        have hq2 : 2 ≤ q := by nlinarith
        have h2k : 2 * k ≤ d := by nlinarith
        omega
      rw [Finset.mem_biUnion]
      refine ⟨k, Finset.mem_Icc.mpr ⟨hkpos, hk_le⟩, ?_⟩
      let K : IntermediateField (ZMod p) F := IntermediateField.adjoin (ZMod p) ({α} : Set F)
      have hint : IsIntegral (ZMod p) α := Algebra.IsIntegral.isIntegral α
      have hKfin : Module.finrank (ZMod p) K = k := IntermediateField.adjoin.finrank hint
      let _ : Fintype K := Fintype.ofFinite K
      have hKcard : Fintype.card K = p ^ k := by
        rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, hKfin]
      let αK : K := ⟨α, IntermediateField.mem_adjoin_simple_self (ZMod p) α⟩
      have hpowK : αK ^ (p ^ k) = αK := by
        rw [← hKcard]
        exact FiniteField.pow_card αK
      have hpowF : α ^ (p ^ k) = α := by
        have := congrArg (fun x : K ↦ (x : F)) hpowK
        simpa [αK] using this
      have hne : (X ^ (p ^ k) - X : F[X]) ≠ 0 := by
        apply Polynomial.X_pow_sub_X_ne_zero
        exact Nat.one_lt_pow (by omega) hp.one_lt
      rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
      simp [hpowF]
    calc B.card ≤ U.card := Finset.card_le_card hB_sub
      _ ≤ ∑ k ∈ Finset.Icc 1 (d / 2), ((X ^ (p ^ k) - X : F[X]).roots.toFinset).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ k ∈ Finset.Icc 1 (d / 2), p ^ k := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          calc ((X ^ (p ^ k) - X : F[X]).roots.toFinset).card
              ≤ (X ^ (p ^ k) - X : F[X]).roots.card := Multiset.toFinset_card_le _
            _ ≤ (X ^ (p ^ k) - X : F[X]).natDegree := Polynomial.card_roots' _
            _ = p ^ k := Polynomial.natDegree_X_pow_sub_X (Nat.one_lt_pow (by omega) hp.one_lt)
  let I : Finset (ZMod p)[X] := (finite_monicIrreduciblesOfDegree (ZMod p) d).toFinset
  have hI_card : I.card = (monicIrreduciblesOfDegree (ZMod p) d).ncard := by
    rw [Set.ncard_eq_toFinset_card _ (finite_monicIrreduciblesOfDegree (ZMod p) d)]
  have hA_le : A.card ≤ d * I.card := by
    have hmaps : ∀ α ∈ A, minpoly (ZMod p) α ∈ I := by
      intro α hα
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hα
      rw [Set.Finite.mem_toFinset, mem_monicIrreduciblesOfDegree_iff]
      have hint : IsIntegral (ZMod p) α := Algebra.IsIntegral.isIntegral α
      exact ⟨minpoly.monic hint, minpoly.irreducible hint, hα⟩
    have hfib : ∀ g ∈ I, (A.filter fun α ↦ minpoly (ZMod p) α = g).card ≤ d := by
      intro g hg
      rw [Set.Finite.mem_toFinset, mem_monicIrreduciblesOfDegree_iff] at hg
      have hgne : g.map (algebraMap (ZMod p) F) ≠ 0 := (hg.1.map _).ne_zero
      have hsub : (A.filter fun α ↦ minpoly (ZMod p) α = g) ⊆
          (g.map (algebraMap (ZMod p) F)).roots.toFinset := by
        intro α hα
        rw [Finset.mem_filter] at hα
        rw [Multiset.mem_toFinset, mem_roots hgne, IsRoot.def, eval_map, ← aeval_def, ← hα.2]
        exact minpoly.aeval (ZMod p) α
      calc (A.filter fun α ↦ minpoly (ZMod p) α = g).card
          ≤ ((g.map (algebraMap (ZMod p) F)).roots.toFinset).card := Finset.card_le_card hsub
        _ ≤ (g.map (algebraMap (ZMod p) F)).roots.card := Multiset.toFinset_card_le _
        _ ≤ (g.map (algebraMap (ZMod p) F)).natDegree := Polynomial.card_roots' _
        _ = d := by rw [hg.1.natDegree_map, hg.2.2]
    calc A.card = ∑ g ∈ I, (A.filter fun α ↦ minpoly (ZMod p) α = g).card :=
          Finset.card_eq_sum_card_fiberwise hmaps
      _ ≤ ∑ _g ∈ I, d := Finset.sum_le_sum hfib
      _ = d * I.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have h2B : 2 * B.card ≤ p ^ d :=
    (Nat.mul_le_mul_left 2 hB_le).trans (sum_pow_le_half_pow hp3 hd)
  have h2A : p ^ d ≤ 2 * A.card := by omega
  rw [← hI_card]
  calc p ^ d ≤ 2 * A.card := h2A
    _ ≤ 2 * (d * I.card) := Nat.mul_le_mul_left 2 hA_le
    _ = 2 * d * I.card := by ring

private lemma card_coeffs_of_poly_set {p n : ℕ} [Fact p.Prime]
    (P : (ZMod p)[X] → Prop) [DecidablePred fun v : Fin n → ZMod p ↦ P (monicOfFinCoeffs n v)]
    (T : Finset (ZMod p)[X])
    (hT : ∀ g ∈ T, g.Monic ∧ g.natDegree = n ∧ P g) :
    T.card ≤
      ((Finset.univ : Finset (Fin n → ZMod p)).filter fun v ↦ P (monicOfFinCoeffs n v)).card := by
  let toCoeffs : (ZMod p)[X] → (Fin n → ZMod p) := fun g i ↦ g.coeff i.val
  have hmaps : T.image toCoeffs ⊆
      (Finset.univ : Finset (Fin n → ZMod p)).filter fun v ↦ P (monicOfFinCoeffs n v) := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨g, hgT, rfl⟩ := hv
    obtain ⟨hmon, hdeg, hP⟩ := hT g hgT
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have heq : monicOfFinCoeffs n (toCoeffs g) = g := by
      ext k
      rw [coeff_monicOfFinCoeffs]
      split_ifs with h1 h2
      · rfl
      · subst h2; rw [← hdeg, hmon.coeff_natDegree]
      · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
    rwa [heq]
  have hinj : Set.InjOn toCoeffs (T : Set (ZMod p)[X]) := by
    intro g₁ hg₁ g₂ hg₂ heq
    obtain ⟨hm₁, hd₁, _⟩ := hT g₁ hg₁
    obtain ⟨hm₂, hd₂, _⟩ := hT g₂ hg₂
    ext k
    by_cases hk : k < n
    · exact congr_fun heq ⟨k, hk⟩
    · by_cases hkn : k = n
      · subst hkn; rw [← hd₁, hm₁.coeff_natDegree, hd₁, ← hd₂, hm₂.coeff_natDegree]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
  calc T.card = (T.image toCoeffs).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Finset.card_le_card hmaps

private lemma card_omega1_lower {p n : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hn : 1 ≤ n)
    [DecidablePred fun v : Fin n → ZMod p ↦ Irreducible (monicOfFinCoeffs n v)] :
    p ^ n ≤ 12 * n *
      ((Finset.univ : Finset (Fin n → ZMod p)).filter fun v ↦
        Irreducible (monicOfFinCoeffs n v)).card := by
  let I := (finite_monicIrreduciblesOfDegree (ZMod p) n).toFinset
  have hcard_le := card_coeffs_of_poly_set (fun g ↦ Irreducible g) I (by
    intro g hg
    rw [Set.Finite.mem_toFinset, mem_monicIrreduciblesOfDegree_iff] at hg
    exact ⟨hg.1, hg.2.2, hg.2.1⟩)
  have hI : p ^ n ≤ 2 * n * I.card := by
    rw [← Set.ncard_eq_toFinset_card _ (finite_monicIrreduciblesOfDegree (ZMod p) n)]
    exact card_monicIrreduciblesOfDegree_lower hp3 hn
  calc p ^ n ≤ 2 * n * I.card := hI
    _ ≤ 12 * n * I.card := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := Nat.mul_le_mul_left _ hcard_le

private lemma eq_of_X_sub_C_eq {p : ℕ} {a b : ZMod p}
    (h : (X - C a : (ZMod p)[X]) = X - C b) : a = b := by
  have hc := congrArg (fun r : (ZMod p)[X] ↦ r.coeff 0) h
  simpa using hc

private lemma normalizedFactors_mul_two {p : ℕ} [Fact p.Prime] {f g : (ZMod p)[X]}
    (hfm : f.Monic) (hfi : Irreducible f) (hgm : g.Monic) (hgi : Irreducible g) :
    UniqueFactorizationMonoid.normalizedFactors (f * g) = {f, g} := by
  rw [UniqueFactorizationMonoid.normalizedFactors_mul hfm.ne_zero hgm.ne_zero,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hfi,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hgi,
    Monic.normalize_eq_self hfm, Monic.normalize_eq_self hgm]
  rfl

private lemma card_omega2_lower {p n : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hn : 3 ≤ n) :
    p ^ n ≤ 12 * n *
      ((Finset.univ : Finset (Fin n → ZMod p)).filter fun v ↦
        (UniqueFactorizationMonoid.normalizedFactors (monicOfFinCoeffs n v)).map
          Polynomial.natDegree = {1, n - 1}).card := by
  let I := (finite_monicIrreduciblesOfDegree (ZMod p) (n - 1)).toFinset
  let f : (ZMod p) × (ZMod p)[X] → (ZMod p)[X] := fun ah ↦ (X - C ah.1) * ah.2
  let T := ((Finset.univ : Finset (ZMod p)) ×ˢ I).image f
  have hT_props : ∀ g ∈ T, g.Monic ∧ g.natDegree = n ∧
      (UniqueFactorizationMonoid.normalizedFactors g).map Polynomial.natDegree = {1, n - 1} := by
    intro g hg
    rw [Finset.mem_image] at hg
    obtain ⟨⟨a, h⟩, hah, rfl⟩ := hg
    rw [Finset.mem_product] at hah
    have hh := (Set.Finite.mem_toFinset _).mp hah.2
    rw [mem_monicIrreduciblesOfDegree_iff] at hh
    have hm1 : (X - C a : (ZMod p)[X]).Monic := monic_X_sub_C a
    have hirr1 : Irreducible (X - C a : (ZMod p)[X]) := irreducible_X_sub_C a
    have hnf : UniqueFactorizationMonoid.normalizedFactors ((X - C a) * h) = {X - C a, h} :=
      normalizedFactors_mul_two hm1 hirr1 hh.1 hh.2.1
    refine ⟨hm1.mul hh.1, ?_, ?_⟩
    · rw [hm1.natDegree_mul hh.1, natDegree_X_sub_C, hh.2.2]; omega
    · rw [hnf]; simp [hh.2.2]
  have hinj : Set.InjOn f ↑((Finset.univ : Finset (ZMod p)) ×ˢ I) := by
    rintro ⟨a₁, h₁⟩ h1 ⟨a₂, h₂⟩ h2 heq
    simp only [I, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
      Set.Finite.mem_toFinset, mem_monicIrreduciblesOfDegree_iff] at h1 h2
    have hnf1 := normalizedFactors_mul_two (monic_X_sub_C a₁) (irreducible_X_sub_C a₁) h1.1 h1.2.1
    have hnf2 := normalizedFactors_mul_two (monic_X_sub_C a₂) (irreducible_X_sub_C a₂) h2.1 h2.2.1
    have hms : ({X - C a₁, h₁} : Multiset (ZMod p)[X]) = {X - C a₂, h₂} := by
      rw [← hnf1, ← hnf2]; exact congrArg _ heq
    have hmem1 : X - C a₁ ∈ ({X - C a₂, h₂} : Multiset (ZMod p)[X]) := by
      rw [← hms]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem1
    have hlin : X - C a₁ = X - C a₂ := by
      rcases hmem1 with h | h
      · exact h
      · have hd := congrArg Polynomial.natDegree h
        rw [natDegree_X_sub_C, h2.2.2] at hd
        omega
    have ha : a₁ = a₂ := eq_of_X_sub_C_eq hlin
    subst ha
    have hh : h₁ = h₂ := by
      have := (Multiset.cons_inj_right (X - C a₁)).mp hms
      simpa using this
    exact Prod.ext rfl hh
  have hTcard : T.card = p * I.card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_univ, ZMod.card]
  have hcard_le := card_coeffs_of_poly_set
    (fun g ↦ (UniqueFactorizationMonoid.normalizedFactors g).map Polynomial.natDegree = {1, n - 1})
    T hT_props
  have hI : p ^ (n - 1) ≤ 2 * (n - 1) * I.card := by
    rw [← Set.ncard_eq_toFinset_card _ (finite_monicIrreduciblesOfDegree (ZMod p) (n - 1))]
    exact card_monicIrreduciblesOfDegree_lower hp3 (by omega)
  have hpn : p ^ n = p * p ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ']
  calc p ^ n = p * p ^ (n - 1) := hpn
    _ ≤ p * (2 * (n - 1) * I.card) := Nat.mul_le_mul_left p hI
    _ = 2 * (n - 1) * (p * I.card) := by ring
    _ ≤ 12 * n * T.card := by rw [hTcard]; exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := Nat.mul_le_mul_left _ hcard_le


private lemma normalizedFactors_mul_three {p : ℕ} [Fact p.Prime] {f g h : (ZMod p)[X]}
    (hfm : f.Monic) (hfi : Irreducible f) (hgm : g.Monic) (hgi : Irreducible g)
    (hhm : h.Monic) (hhi : Irreducible h) :
    UniqueFactorizationMonoid.normalizedFactors (f * g * h) = {f, g, h} := by
  rw [UniqueFactorizationMonoid.normalizedFactors_mul (hfm.mul hgm).ne_zero hhm.ne_zero,
    UniqueFactorizationMonoid.normalizedFactors_mul hfm.ne_zero hgm.ne_zero,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hfi,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hgi,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hhi,
    Monic.normalize_eq_self hfm, Monic.normalize_eq_self hgm, Monic.normalize_eq_self hhm]
  ext x; simp

private lemma map_monicOfFinCoeffs_zmod (n p : ℕ) (v : Fin n → ℤ) :
    (monicOfFinCoeffs n v).map (Int.castRingHom (ZMod p)) =
      monicOfFinCoeffs n (fun j ↦ (v j : ZMod p)) := by
  ext k
  simp only [coeff_map, coeff_monicOfFinCoeffs]
  split_ifs <;> simp

private lemma card_omega3_lower {p n : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hn : 3 ≤ n)
    [DecidablePred fun v : Fin n → ZMod p ↦
      Squarefree (monicOfFinCoeffs n v) ∧
      ((UniqueFactorizationMonoid.normalizedFactors (monicOfFinCoeffs n v)).map
        Polynomial.natDegree).count 2 = 1 ∧
      ∀ k ∈ (UniqueFactorizationMonoid.normalizedFactors (monicOfFinCoeffs n v)).map
        Polynomial.natDegree, k ≠ 2 → Odd k] :
    p ^ n ≤ 12 * n *
      ((Finset.univ : Finset (Fin n → ZMod p)).filter fun v ↦
        Squarefree (monicOfFinCoeffs n v) ∧
        ((UniqueFactorizationMonoid.normalizedFactors (monicOfFinCoeffs n v)).map
          Polynomial.natDegree).count 2 = 1 ∧
        ∀ k ∈ (UniqueFactorizationMonoid.normalizedFactors (monicOfFinCoeffs n v)).map
          Polynomial.natDegree, k ≠ 2 → Odd k).card := by
  let P3 : (ZMod p)[X] → Prop := fun g ↦
    Squarefree g ∧
    ((UniqueFactorizationMonoid.normalizedFactors g).map Polynomial.natDegree).count 2 = 1 ∧
    ∀ k ∈ (UniqueFactorizationMonoid.normalizedFactors g).map Polynomial.natDegree, k ≠ 2 → Odd k
  let I2 := (finite_monicIrreduciblesOfDegree (ZMod p) 2).toFinset
  have hI2 : p ^ 2 ≤ 4 * I2.card := by
    have := card_monicIrreduciblesOfDegree_lower (p := p) (d := 2) hp3 (by omega)
    rw [Set.ncard_eq_toFinset_card _ (finite_monicIrreduciblesOfDegree (ZMod p) 2)] at this
    simpa [I2] using this
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hodd
  · -- Even n = m + m, so either n = 4 (m = 2) or n ≥ 6 (m ≥ 3)
    by_cases hm2 : m = 2
    · subst hm2
      -- n = 4: q * (X - a) * (X - b) with a ≠ b
      let D := ((Finset.univ : Finset (ZMod p)) ×ˢ (Finset.univ : Finset (ZMod p))).filter
        fun ab ↦ ab.1 ≠ ab.2
      let f : (ZMod p)[X] × ((ZMod p) × (ZMod p)) → (ZMod p)[X] :=
        fun qab ↦ qab.1 * (X - C qab.2.1) * (X - C qab.2.2)
      let T := (I2 ×ˢ D).image f
      have hT_props : ∀ g ∈ T, g.Monic ∧ g.natDegree = 2 + 2 ∧ P3 g := by
        intro g hg
        rw [Finset.mem_image] at hg
        obtain ⟨⟨q, a, b⟩, hmem, rfl⟩ := hg
        rw [Finset.mem_product, Set.Finite.mem_toFinset, mem_monicIrreduciblesOfDegree_iff,
          Finset.mem_filter] at hmem
        obtain ⟨⟨hqm, hqi, hqd⟩, ⟨_, hab⟩⟩ := hmem
        have hm1 : (X - C a : (ZMod p)[X]).Monic := monic_X_sub_C a
        have hm2 : (X - C b : (ZMod p)[X]).Monic := monic_X_sub_C b
        have hnf : UniqueFactorizationMonoid.normalizedFactors (q * (X - C a) * (X - C b)) =
            {q, X - C a, X - C b} :=
          normalizedFactors_mul_three hqm hqi hm1 (irreducible_X_sub_C a) hm2
            (irreducible_X_sub_C b)
        have hnodup : (UniqueFactorizationMonoid.normalizedFactors
            (q * (X - C a) * (X - C b))).Nodup := by
          rw [hnf]
          have h1 : q ≠ X - C a := fun h ↦ by
            have := congrArg Polynomial.natDegree h; rw [hqd, natDegree_X_sub_C] at this; omega
          have h2 : q ≠ X - C b := fun h ↦ by
            have := congrArg Polynomial.natDegree h; rw [hqd, natDegree_X_sub_C] at this; omega
          have h3 : (X - C a : (ZMod p)[X]) ≠ X - C b := fun h ↦ hab (eq_of_X_sub_C_eq h)
          simp [h1, h2, h3]
        refine ⟨(hqm.mul hm1).mul hm2, ?_, ?_, ?_, ?_⟩
        · rw [(hqm.mul hm1).natDegree_mul hm2, hqm.natDegree_mul hm1, hqd,
            natDegree_X_sub_C, natDegree_X_sub_C]
        · exact (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors
            ((hqm.mul hm1).mul hm2).ne_zero).mpr hnodup
        · rw [hnf]; simp [hqd]
        · intro k hk hk2
          rw [hnf] at hk
          simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
            Multiset.mem_cons, Multiset.mem_singleton, hqd, natDegree_X_sub_C] at hk
          rcases hk with rfl | rfl | rfl
          · exact absurd rfl hk2
          · exact odd_one
          · exact odd_one
      have hfib : ∀ g ∈ T, ((I2 ×ˢ D).filter fun x ↦ f x = g).card ≤ 2 := by
        intro g hg
        rw [Finset.mem_image] at hg
        obtain ⟨⟨q0, a0, b0⟩, hmem0, rfl⟩ := hg
        rw [Finset.mem_product, Set.Finite.mem_toFinset, mem_monicIrreduciblesOfDegree_iff,
          Finset.mem_filter] at hmem0
        obtain ⟨⟨hq0m, hq0i, hq0d⟩, ⟨_, ha0b0⟩⟩ := hmem0
        have hsub : ((I2 ×ˢ D).filter fun x ↦ f x = f (q0, a0, b0)) ⊆
            {(q0, a0, b0), (q0, b0, a0)} := by
          rintro ⟨q, a, b⟩ hx
          rw [Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset,
            mem_monicIrreduciblesOfDegree_iff, Finset.mem_filter] at hx
          obtain ⟨⟨⟨hqm, hqi, hqd⟩, ⟨_, hab⟩⟩, hfeq⟩ := hx
          have hnf1 : UniqueFactorizationMonoid.normalizedFactors (f (q, a, b)) =
              {q, X - C a, X - C b} :=
            normalizedFactors_mul_three hqm hqi (monic_X_sub_C a) (irreducible_X_sub_C a)
              (monic_X_sub_C b) (irreducible_X_sub_C b)
          have hnf0 : UniqueFactorizationMonoid.normalizedFactors (f (q0, a0, b0)) =
              {q0, X - C a0, X - C b0} :=
            normalizedFactors_mul_three hq0m hq0i (monic_X_sub_C a0) (irreducible_X_sub_C a0)
              (monic_X_sub_C b0) (irreducible_X_sub_C b0)
          have hms : ({q, X - C a, X - C b} : Multiset (ZMod p)[X]) = {q0, X - C a0, X - C b0} := by
            rw [← hnf1, ← hnf0, hfeq]
          have hq_mem : q ∈ ({q0, X - C a0, X - C b0} : Multiset (ZMod p)[X]) := by
            rw [← hms]; simp
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hq_mem
          have hqq : q = q0 := by
            rcases hq_mem with h | h | h
            · exact h
            · have := congrArg Polynomial.natDegree h; rw [hqd, natDegree_X_sub_C] at this; omega
            · have := congrArg Polynomial.natDegree h; rw [hqd, natDegree_X_sub_C] at this; omega
          subst hqq
          have hms' : ({X - C a, X - C b} : Multiset (ZMod p)[X]) = {X - C a0, X - C b0} :=
            (Multiset.cons_inj_right q).mp hms
          have ha_mem : X - C a ∈ ({X - C a0, X - C b0} : Multiset (ZMod p)[X]) := by
            rw [← hms']; simp
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha_mem
          rw [Finset.mem_insert, Finset.mem_singleton]
          rcases ha_mem with ha0 | hb0
          · have haeq : a = a0 := eq_of_X_sub_C_eq ha0
            subst haeq
            have hbeq' : X - C b = X - C b0 := by
              simpa using (Multiset.cons_inj_right (X - C a)).mp hms'
            have hbeq : b = b0 := eq_of_X_sub_C_eq hbeq'
            subst hbeq; exact Or.inl rfl
          · have haeq : a = b0 := eq_of_X_sub_C_eq hb0
            subst haeq
            have hms'' : ({X - C a, X - C b} : Multiset (ZMod p)[X]) = {X - C a, X - C a0} := by
              rw [hms', Multiset.pair_comm]
            have hbeq' : X - C b = X - C a0 := by
              simpa using (Multiset.cons_inj_right (X - C a)).mp hms''
            have hbeq : b = a0 := eq_of_X_sub_C_eq hbeq'
            subst hbeq
            exact Or.inr rfl
        calc ((I2 ×ˢ D).filter fun x ↦ f x = f (q0, a0, b0)).card
            ≤ ({(q0, a0, b0), (q0, b0, a0)} : Finset _).card := Finset.card_le_card hsub
          _ ≤ 2 := Finset.card_le_two
      have hTcard_ge : I2.card * D.card ≤ 2 * T.card := by
        have h1 : (I2 ×ˢ D).card = ∑ g ∈ T, ((I2 ×ˢ D).filter fun x ↦ f x = g).card :=
          Finset.card_eq_sum_card_fiberwise (fun x hx ↦ Finset.mem_image_of_mem f hx)
        rw [Finset.card_product] at h1
        calc I2.card * D.card = ∑ g ∈ T, ((I2 ×ˢ D).filter fun x ↦ f x = g).card := h1
          _ ≤ ∑ _g ∈ T, 2 := Finset.sum_le_sum hfib
          _ = 2 * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hDcard : D.card = p * (p - 1) := by
        have hdiag : (Finset.univ ×ˢ Finset.univ : Finset (ZMod p × ZMod p)).filter
            (fun ab ↦ ab.1 = ab.2) = Finset.univ.image (fun a : ZMod p ↦ (a, a)) := by
          ext ⟨a, b⟩; simp [eq_comm]
        have hsum := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ ×ˢ Finset.univ : Finset (ZMod p × ZMod p))) (p := fun ab ↦ ab.1 = ab.2)
        rw [hdiag, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
          Finset.card_product, Finset.card_univ, ZMod.card] at hsum
        have hD_eq : D = (Finset.univ ×ˢ Finset.univ : Finset (ZMod p × ZMod p)).filter
            (fun ab ↦ ¬ ab.1 = ab.2) := rfl
        rw [← hD_eq] at hsum
        have : p * (p - 1) + p = p * p := by rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
        omega
      have hcard_le := card_coeffs_of_poly_set P3 T hT_props
      have hp2_le : 2 * p ^ 2 ≤ 3 * D.card := by
        rw [hDcard]
        have h1 : p * (p - 1) + p = p ^ 2 := by
          rw [← mul_add_one, Nat.sub_add_cancel (by omega), sq]
        have : 3 * p ≤ p ^ 2 := by nlinarith
        omega
      calc p ^ (2 + 2) = p ^ 2 * p ^ 2 := by ring
        _ ≤ (4 * I2.card) * p ^ 2 := Nat.mul_le_mul_right _ hI2
        _ = 2 * I2.card * (2 * p ^ 2) := by ring
        _ ≤ 2 * I2.card * (3 * D.card) := Nat.mul_le_mul_left _ hp2_le
        _ = 6 * (I2.card * D.card) := by ring
        _ ≤ 6 * (2 * T.card) := Nat.mul_le_mul_left 6 hTcard_ge
        _ = 12 * T.card := by ring
        _ ≤ 12 * (2 + 2) * T.card := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := Nat.mul_le_mul_left _ hcard_le
    · -- Even n = m + m ≥ 6 (so m ≥ 3): q * (X - a) * h with deg h = n - 3 ≥ 3 odd
      have hm3 : 3 ≤ m := by omega
      let Im := (finite_monicIrreduciblesOfDegree (ZMod p) (m + m - 3)).toFinset
      have hIm : p ^ (m + m - 3) ≤ 2 * (m + m - 3) * Im.card := by
        rw [← Set.ncard_eq_toFinset_card _ (finite_monicIrreduciblesOfDegree (ZMod p) (m + m - 3))]
        exact card_monicIrreduciblesOfDegree_lower hp3 (by omega)
      let f : (ZMod p)[X] × ((ZMod p) × (ZMod p)[X]) → (ZMod p)[X] :=
        fun qah ↦ qah.1 * (X - C qah.2.1) * qah.2.2
      let T := (I2 ×ˢ ((Finset.univ : Finset (ZMod p)) ×ˢ Im)).image f
      have hT_props : ∀ g ∈ T, g.Monic ∧ g.natDegree = m + m ∧ P3 g := by
        intro g hg
        rw [Finset.mem_image] at hg
        obtain ⟨⟨q, a, h⟩, hmem, rfl⟩ := hg
        simp only [I2, Im, Finset.mem_product, Finset.mem_univ, true_and, Set.Finite.mem_toFinset,
          mem_monicIrreduciblesOfDegree_iff] at hmem
        obtain ⟨⟨hqm, hqi, hqd⟩, ⟨hhm, hhi, hhd⟩⟩ := hmem
        have hma : (X - C a : (ZMod p)[X]).Monic := monic_X_sub_C a
        have hnf : UniqueFactorizationMonoid.normalizedFactors (q * (X - C a) * h) =
            {q, X - C a, h} :=
          normalizedFactors_mul_three hqm hqi hma (irreducible_X_sub_C a) hhm hhi
        have hnodup : (UniqueFactorizationMonoid.normalizedFactors (q * (X - C a) * h)).Nodup := by
          rw [hnf]
          have h1 : q ≠ X - C a := fun he ↦ by
            have := congrArg Polynomial.natDegree he; rw [hqd, natDegree_X_sub_C] at this; omega
          have h2 : q ≠ h := fun he ↦ by
            have := congrArg Polynomial.natDegree he; rw [hqd, hhd] at this; omega
          have h3 : (X - C a : (ZMod p)[X]) ≠ h := fun he ↦ by
            have := congrArg Polynomial.natDegree he; rw [natDegree_X_sub_C, hhd] at this; omega
          simp [h1, h2, h3]
        refine ⟨(hqm.mul hma).mul hhm, ?_, ?_, ?_, ?_⟩
        · rw [(hqm.mul hma).natDegree_mul hhm, hqm.natDegree_mul hma, hqd, natDegree_X_sub_C, hhd]
          omega
        · exact (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors
            ((hqm.mul hma).mul hhm).ne_zero).mpr hnodup
        · rw [hnf]
          have hne3 : 2 ≠ m + m - 3 := by omega
          simp [hqd, hhd, hne3]
        · intro k hk hk2
          rw [hnf] at hk
          simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
            Multiset.mem_cons, Multiset.mem_singleton, hqd, natDegree_X_sub_C, hhd] at hk
          rcases hk with rfl | rfl | rfl
          · exact absurd rfl hk2
          · exact odd_one
          · exact ⟨m - 2, by omega⟩
      have hinj : Set.InjOn f ↑(I2 ×ˢ ((Finset.univ : Finset (ZMod p)) ×ˢ Im)) := by
        rintro ⟨q₁, a₁, h₁⟩ h1 ⟨q₂, a₂, h₂⟩ h2 heq
        simp only [I2, Im, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
          Set.Finite.mem_toFinset, mem_monicIrreduciblesOfDegree_iff] at h1 h2
        have hnf1 : UniqueFactorizationMonoid.normalizedFactors (f (q₁, a₁, h₁)) =
            {q₁, X - C a₁, h₁} :=
          normalizedFactors_mul_three h1.1.1 h1.1.2.1 (monic_X_sub_C a₁) (irreducible_X_sub_C a₁)
            h1.2.1 h1.2.2.1
        have hnf2 : UniqueFactorizationMonoid.normalizedFactors (f (q₂, a₂, h₂)) =
            {q₂, X - C a₂, h₂} :=
          normalizedFactors_mul_three h2.1.1 h2.1.2.1 (monic_X_sub_C a₂) (irreducible_X_sub_C a₂)
            h2.2.1 h2.2.2.1
        have hms : ({q₁, X - C a₁, h₁} : Multiset (ZMod p)[X]) = {q₂, X - C a₂, h₂} := by
          rw [← hnf1, ← hnf2, heq]
        have hq : q₁ = q₂ := by
          have hm : q₁ ∈ ({q₂, X - C a₂, h₂} : Multiset (ZMod p)[X]) := by rw [← hms]; simp
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
          rcases hm with h | h | h
          · exact h
          · have := congrArg Polynomial.natDegree h; rw [h1.1.2.2, natDegree_X_sub_C] at this; omega
          · have := congrArg Polynomial.natDegree h; rw [h1.1.2.2, h2.2.2.2] at this; omega
        subst hq
        have hms' : ({X - C a₁, h₁} : Multiset (ZMod p)[X]) = {X - C a₂, h₂} :=
          (Multiset.cons_inj_right q₁).mp hms
        have hlin : X - C a₁ = X - C a₂ := by
          have hm : X - C a₁ ∈ ({X - C a₂, h₂} : Multiset (ZMod p)[X]) := by rw [← hms']; simp
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
          rcases hm with h | h
          · exact h
          · have := congrArg Polynomial.natDegree h; rw [natDegree_X_sub_C, h2.2.2.2] at this; omega
        have ha : a₁ = a₂ := eq_of_X_sub_C_eq hlin
        subst ha
        have hh : h₁ = h₂ := by
          have := (Multiset.cons_inj_right (X - C a₁)).mp hms'; simpa using this
        subst hh
        rfl
      have hTcard : T.card = I2.card * (p * Im.card) := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_product,
          Finset.card_univ, ZMod.card]
      have hcard_le := card_coeffs_of_poly_set P3 T hT_props
      have hpow : p ^ (m + m) = p ^ 2 * p * p ^ (m + m - 3) := by
        rw [← pow_succ, ← pow_add]
        congr 1; omega
      calc p ^ (m + m) = p ^ 2 * p * p ^ (m + m - 3) := hpow
        _ ≤ (4 * I2.card) * p * (2 * (m + m - 3) * Im.card) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right p hI2) hIm
        _ = 8 * (m + m - 3) * (I2.card * (p * Im.card)) := by ring
        _ ≤ 12 * (m + m) * T.card := by rw [hTcard]; exact Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := Nat.mul_le_mul_left _ hcard_le
  · -- Odd n ≥ 3: q * h with deg q = 2, deg h = n - 2 (odd!)
    let Ih := (finite_monicIrreduciblesOfDegree (ZMod p) (n - 2)).toFinset
    have hIh : p ^ (n - 2) ≤ 2 * (n - 2) * Ih.card := by
      rw [← Set.ncard_eq_toFinset_card _ (finite_monicIrreduciblesOfDegree (ZMod p) (n - 2))]
      exact card_monicIrreduciblesOfDegree_lower hp3 (by omega)
    let f : (ZMod p)[X] × (ZMod p)[X] → (ZMod p)[X] := fun qh ↦ qh.1 * qh.2
    let T := (I2 ×ˢ Ih).image f
    have hodd_sub : Odd (n - 2) := by
      obtain ⟨k, rfl⟩ := hodd
      exact ⟨k - 1, by omega⟩
    have hne2 : n - 2 ≠ 2 := by
      intro h
      rw [h] at hodd_sub
      exact (by decide : ¬ Odd 2) hodd_sub
    have hT_props : ∀ g ∈ T, g.Monic ∧ g.natDegree = n ∧ P3 g := by
      intro g hg
      rw [Finset.mem_image] at hg
      obtain ⟨⟨q, h⟩, hmem, rfl⟩ := hg
      simp only [I2, Ih, Finset.mem_product, Set.Finite.mem_toFinset,
        mem_monicIrreduciblesOfDegree_iff] at hmem
      obtain ⟨⟨hqm, hqi, hqd⟩, ⟨hhm, hhi, hhd⟩⟩ := hmem
      have hnf := normalizedFactors_mul_two hqm hqi hhm hhi
      have hnodup : (UniqueFactorizationMonoid.normalizedFactors (q * h)).Nodup := by
        rw [hnf]
        have hqh : q ≠ h := fun he ↦ hne2 (by
          have := congrArg Polynomial.natDegree he; rw [hqd, hhd] at this; exact this.symm)
        simp [hqh]
      refine ⟨hqm.mul hhm, ?_, ?_, ?_, ?_⟩
      · rw [hqm.natDegree_mul hhm, hqd, hhd]; omega
      · exact (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors
          (hqm.mul hhm).ne_zero).mpr hnodup
      · rw [hnf]; simp [hqd, hhd, hne2.symm]
      · intro k hk hk2
        rw [hnf] at hk
        simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
          Multiset.mem_cons, Multiset.mem_singleton, hqd, hhd] at hk
        rcases hk with rfl | rfl
        · exact absurd rfl hk2
        · exact hodd_sub
    have hinj : Set.InjOn f ↑(I2 ×ˢ Ih) := by
      rintro ⟨q₁, h₁⟩ h1 ⟨q₂, h₂⟩ h2 heq
      simp only [I2, Ih, Finset.mem_coe, Finset.mem_product, Set.Finite.mem_toFinset,
        mem_monicIrreduciblesOfDegree_iff] at h1 h2
      have hnf1 := normalizedFactors_mul_two h1.1.1 h1.1.2.1 h1.2.1 h1.2.2.1
      have hnf2 := normalizedFactors_mul_two h2.1.1 h2.1.2.1 h2.2.1 h2.2.2.1
      have hms : ({q₁, h₁} : Multiset (ZMod p)[X]) = {q₂, h₂} := by
        rw [← hnf1, ← hnf2]; exact congrArg _ heq
      have hq : q₁ = q₂ := by
        have hm : q₁ ∈ ({q₂, h₂} : Multiset (ZMod p)[X]) := by rw [← hms]; simp
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
        rcases hm with h | h
        · exact h
        · exfalso; apply hne2
          have := congrArg Polynomial.natDegree h; rw [h1.1.2.2, h2.2.2.2] at this; exact this.symm
      subst hq
      have hh : h₁ = h₂ := by
        have := (Multiset.cons_inj_right q₁).mp hms; simpa using this
      exact Prod.ext rfl hh
    have hTcard : T.card = I2.card * Ih.card := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_product]
    have hcard_le := card_coeffs_of_poly_set P3 T hT_props
    have hpow : p ^ n = p ^ 2 * p ^ (n - 2) := by
      rw [← pow_add]; congr 1; omega
    calc p ^ n = p ^ 2 * p ^ (n - 2) := hpow
      _ ≤ (4 * I2.card) * (2 * (n - 2) * Ih.card) := Nat.mul_le_mul hI2 hIh
      _ = 8 * (n - 2) * (I2.card * Ih.card) := by ring
      _ ≤ 12 * n * T.card := by rw [hTcard]; exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := Nat.mul_le_mul_left _ hcard_le

private lemma hasFullSymmetric_of_irreducible_two {v : Fin 2 → ℤ} {p : ℕ} [Fact p.Prime]
    (hirr : Irreducible ((monicOfFinCoeffs 2 v).map (Int.castRingHom (ZMod p)))) :
    HasFullSymmetricGaloisGroup ((monicOfFinCoeffs 2 v).map (Int.castRingHom ℚ)) := by
  let _ := @Gal.splits_ℚ_ℂ ((monicOfFinCoeffs 2 v).map (Int.castRingHom ℚ))
  set f : ℤ[X] := monicOfFinCoeffs 2 v
  have hf : f.Monic := monicOfFinCoeffs_monic 2 v
  have hdeg : f.natDegree = 2 := natDegree_monicOfFinCoeffs 2 v
  have hirrZ : Irreducible f :=
    Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod p)) f hf hirr
  have hirrQ : Irreducible (f.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf.isPrimitive).mp hirrZ
  have hsepQ : (f.map (Int.castRingHom ℚ)).Separable := hirrQ.separable
  have hdiscr : ¬ (p : ℤ) ∣ f.discr :=
    (hf.separable_map_zmod_iff_not_dvd_discr p).mp (PerfectField.separable_of_irreducible hirr)
  have hfdeg : f.factorDegrees p = {2} := by
    rw [← hdeg, hf.factorDegrees_eq_singleton_iff_irreducible p]
    exact hirr
  have hsurj := TauCeti.surjective_galActionHom_of_prime_natDegree hf hirrQ (hdeg ▸ Nat.prime_two)
    p hdiscr (by rw [hfdeg]; decide) (by
      intro k hk hk2
      rw [hfdeg, Multiset.mem_singleton] at hk
      exact absurd hk hk2)
  exact (hasFullSymmetricGaloisGroup_iff_separable_and_surjective_galActionHom ℂ).mpr ⟨hsepQ, hsurj⟩

private lemma hasFullSymmetric_of_three_primes {n : ℕ} {v : Fin n → ℤ}
    {p₁ p₂ p₃ : ℕ} [Fact p₁.Prime] [Fact p₂.Prime] [Fact p₃.Prime]
    (h1 : Irreducible ((monicOfFinCoeffs n v).map (Int.castRingHom (ZMod p₁))))
    (h2 : (UniqueFactorizationMonoid.normalizedFactors
      ((monicOfFinCoeffs n v).map (Int.castRingHom (ZMod p₂)))).map Polynomial.natDegree =
      {1, n - 1})
    (h3_sq : Squarefree ((monicOfFinCoeffs n v).map (Int.castRingHom (ZMod p₃))))
    (h3_cnt : ((UniqueFactorizationMonoid.normalizedFactors
      ((monicOfFinCoeffs n v).map (Int.castRingHom (ZMod p₃)))).map
        Polynomial.natDegree).count 2 = 1)
    (h3_odd : ∀ k ∈ (UniqueFactorizationMonoid.normalizedFactors
      ((monicOfFinCoeffs n v).map (Int.castRingHom (ZMod p₃)))).map Polynomial.natDegree,
      k ≠ 2 → Odd k) :
    HasFullSymmetricGaloisGroup ((monicOfFinCoeffs n v).map (Int.castRingHom ℚ)) := by
  let _ := @Gal.splits_ℚ_ℂ ((monicOfFinCoeffs n v).map (Int.castRingHom ℚ))
  set f : ℤ[X] := monicOfFinCoeffs n v
  have hf : f.Monic := monicOfFinCoeffs_monic n v
  have hdeg : f.natDegree = n := natDegree_monicOfFinCoeffs n v
  have hirrZ : Irreducible f :=
    Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod p₁)) f hf h1
  have hirrQ : Irreducible (f.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf.isPrimitive).mp hirrZ
  have hsepQ : (f.map (Int.castRingHom ℚ)).Separable := hirrQ.separable
  have hfd2 : f.factorDegrees p₂ = {1, f.natDegree - 1} := by
    rw [factorDegrees_def, hdeg]; exact h2
  have hdiscr3 : ¬ (p₃ : ℤ) ∣ f.discr :=
    (hf.separable_map_zmod_iff_not_dvd_discr p₃).mp
      (PerfectField.separable_iff_squarefree.mpr h3_sq)
  have hsurj := TauCeti.surjective_galActionHom_of_factorDegrees hf hirrQ p₂ hfd2 p₃ hdiscr3
    (by rw [factorDegrees_def]; exact h3_cnt) (by rw [factorDegrees_def]; exact h3_odd)
  exact (hasFullSymmetricGaloisGroup_iff_separable_and_surjective_galActionHom ℂ).mpr ⟨hsepQ, hsurj⟩

private lemma exists_odd_primes_lower_bound :
    ∃ Q0 : ℕ, 4 ≤ Q0 ∧ ∀ Q : ℕ, Q0 ≤ Q →
      (Q : ℝ) / (2 * Real.log (Q : ℝ)) ≤ (((Nat.primesLE Q).erase 2).card : ℝ) := by
  have htend : Filter.Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x))
      Filter.atTop (nhds 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (by
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
      exact div_ne_zero (by linarith) (Real.log_pos hx).ne')).mp Nat.isEquivalent_primeCounting
  have h34 := (tendsto_order.mp htend).1 (3 / 4) (by norm_num)
  have hdiv_tend : Filter.Tendsto (fun x : ℝ ↦ x / Real.log x) Filter.atTop Filter.atTop := by
    have hlog : (fun x : ℝ ↦ Real.log x) =o[Filter.atTop] (fun x : ℝ ↦ x) := by
      simpa using isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)
    have hpos : ∀ᶠ x : ℝ in Filter.atTop, 0 < Real.log x / x := by
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
      exact div_pos (Real.log_pos hx) (by linarith)
    refine (Filter.Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ hlog.tendsto_div_nhds_zero hpos)).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x _; simp [inv_div]
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp (h34.and (hdiv_tend.eventually_gt_atTop 4))
  refine ⟨max 4 (Nat.ceil X0), le_max_left _ _, fun Q hQ ↦ ?_⟩
  have hQ4 : 4 ≤ Q := (le_max_left _ _).trans hQ
  obtain ⟨h1, h2⟩ := hX0 (Q : ℝ)
    ((Nat.le_ceil X0).trans (by exact_mod_cast (le_max_right 4 _).trans hQ))
  rw [Nat.floor_natCast] at h1
  have h1' : (3 / 4 : ℝ) * ((Q : ℝ) / Real.log (Q : ℝ)) < (Nat.primeCounting Q : ℝ) :=
    (lt_div_iff₀ (by linarith)).mp h1
  have h2mem : 2 ∈ Nat.primesLE Q := Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩
  have hcard : (((Nat.primesLE Q).erase 2).card : ℝ) = (Nat.primeCounting Q : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem h2mem, Nat.primesLE_card_eq_primeCounting]
    have hpc1 : 1 ≤ Nat.primeCounting Q :=
      Nat.primesLE_card_eq_primeCounting Q ▸ Finset.card_pos.mpr ⟨2, h2mem⟩
    simpa using Nat.cast_sub (R := ℝ) hpc1
  have hhalf : (Q : ℝ) / (2 * Real.log (Q : ℝ)) = (1 / 2 : ℝ) * ((Q : ℝ) / Real.log (Q : ℝ)) := by
    ring
  rw [hcard, hhalf]; linarith

/-- **Gallagher's large-sieve probabilistic Galois bound.**
There exists an absolute constant `C > 0` such that for every degree `n ≥ 1`, every shift
`a : ℤ`, and every interval length `L ≥ 2`, the proportion of monic degree-`n` integral
polynomials with coefficients in `(a, a + L] ∩ ℤ` whose Galois group over `ℚ` is not the full
symmetric group `S_n` is at most `C * n ^ 3 * Real.log L / Real.sqrt L`.

References:
* P. X. Gallagher (1973), *The large sieve and probabilistic Galois theory*,
  Proc. Sympos. Pure Math. Vol. XXIV, Amer. Math. Soc., pp. 91–101.
* E. Kowalski (2008), *The Large Sieve and its Applications*, Cambridge Tracts in Math. 175,
  Cambridge Univ. Press, Theorem 4.2. -/
theorem gallagher_large_sieve_galois :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (a : ℤ) (L : ℕ), 1 ≤ n → 2 ≤ L →
      let _ := Classical.decPred fun c : Fin n → ℤ ↦
        ¬ HasFullSymmetricGaloisGroup ((monicOfFinCoeffs n c).map (Int.castRingHom ℚ))
      (((Fintype.piFinset (fun _ : Fin n ↦ Finset.Ioc a (a + L))).filter fun c ↦
        ¬ HasFullSymmetricGaloisGroup
          ((monicOfFinCoeffs n c).map (Int.castRingHom ℚ))).card : ℝ) / (L : ℝ) ^ n ≤
        C * (n : ℝ) ^ 3 * Real.log (L : ℝ) / Real.sqrt (L : ℝ) := by
  obtain ⟨Q0, hQ0_ge, hPNT⟩ := exists_odd_primes_lower_bound
  let K : ℕ := 64 * Q0 ^ 2
  let C0 : ℝ := max 3456 (Real.sqrt (K : ℝ) / Real.log 2)
  have hCpos : 0 < C0 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C0, hCpos, fun n a L hn hL ↦ ?_⟩
  classical
  let B : Finset (Fin n → ℤ) := Fintype.piFinset (fun _ : Fin n ↦ Finset.Ioc a (a + (L : ℤ)))
  let Sbad : Finset (Fin n → ℤ) := B.filter fun c ↦
    ¬ HasFullSymmetricGaloisGroup ((monicOfFinCoeffs n c).map (Int.castRingHom ℚ))
  suffices hbound :
      (Sbad.card : ℝ) / (L : ℝ) ^ n ≤
        C0 * (n : ℝ) ^ 3 * Real.log (L : ℝ) / Real.sqrt (L : ℝ) by
    convert hbound
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hLn_pos : (0 : ℝ) < (L : ℝ) ^ n := pow_pos hLpos n
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogL : Real.log 2 ≤ Real.log (L : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hL)
  have hlogL_pos : 0 < Real.log (L : ℝ) := lt_of_lt_of_le hlog2 hlogL
  have hsqrtL_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hLpos
  by_cases hn1 : n = 1
  · subst hn1
    have hzero : Sbad.card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c _ hnot
      apply hnot
      have hlin : (monicOfFinCoeffs 1 c).map (Int.castRingHom ℚ) = X + C ((c 0 : ℤ) : ℚ) := by
        rw [monicOfFinCoeffs_def, monicOfCoeffs_def]; simp
      rw [hlin]
      exact hasFullSymmetricGaloisGroup_X_add_C_rat ((c 0 : ℤ) : ℚ)
    rw [hzero, Nat.cast_zero, zero_div]
    positivity
  have hn2 : 2 ≤ n := by omega
  by_cases hLsmall : L < K * n ^ 6
  · have hBcard : B.card = L ^ n := by
      simp only [B, Fintype.card_piFinset, Int.card_Ioc, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      have : (a + (L : ℤ) - a).toNat = L := by omega
      rw [this]
    have hlhs_le : (Sbad.card : ℝ) / (L : ℝ) ^ n ≤ 1 := by
      rw [div_le_one hLn_pos]
      have hcard : Sbad.card ≤ L ^ n := (Finset.card_filter_le B _).trans_eq hBcard
      exact_mod_cast hcard
    have hsqrt_le : Real.sqrt (L : ℝ) ≤ Real.sqrt (K : ℝ) * (n : ℝ) ^ 3 := by
      have hLle : (L : ℝ) ≤ (K : ℝ) * ((n : ℝ) ^ 3) ^ 2 := by
        have h1 : L ≤ K * (n ^ 3) ^ 2 := by
          have : (n ^ 3) ^ 2 = n ^ 6 := by ring
          rw [this]; omega
        exact_mod_cast h1
      calc Real.sqrt (L : ℝ) ≤ Real.sqrt ((K : ℝ) * ((n : ℝ) ^ 3) ^ 2) := Real.sqrt_le_sqrt hLle
        _ = Real.sqrt (K : ℝ) * Real.sqrt (((n : ℝ) ^ 3) ^ 2) :=
            Real.sqrt_mul (Nat.cast_nonneg K) _
        _ = Real.sqrt (K : ℝ) * (n : ℝ) ^ 3 := by rw [Real.sqrt_sq (by positivity)]
    have hCK : Real.sqrt (K : ℝ) ≤ C0 * Real.log 2 := (div_le_iff₀ hlog2).mp (le_max_right _ _)
    have hone_le : 1 ≤ C0 * (n : ℝ) ^ 3 * Real.log (L : ℝ) / Real.sqrt (L : ℝ) := by
      rw [le_div_iff₀ hsqrtL_pos, one_mul]
      calc Real.sqrt (L : ℝ) ≤ Real.sqrt (K : ℝ) * (n : ℝ) ^ 3 := hsqrt_le
        _ ≤ (C0 * Real.log 2) * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hCK (by positivity)
        _ ≤ (C0 * Real.log (L : ℝ)) * (n : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogL hCpos.le) (by positivity)
        _ = C0 * (n : ℝ) ^ 3 * Real.log (L : ℝ) := by ring
    exact hlhs_le.trans hone_le
  have hLbig : K * n ^ 6 ≤ L := Nat.le_of_not_lt hLsmall
  let Q : ℕ := Nat.sqrt (L / (16 * n ^ 2))
  have hQ0_le_Q : Q0 ≤ Q := by
    apply Nat.le_sqrt.mpr
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have hn4 : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n (by omega)
    have hmul : Q0 * Q0 * (16 * n ^ 2) ≤ 64 * Q0 ^ 2 * n ^ 6 := by
      have h1 : Q0 * Q0 * (16 * n ^ 2) = 16 * Q0 ^ 2 * n ^ 2 := by ring
      have h2 : 64 * Q0 ^ 2 * n ^ 6 = (16 * Q0 ^ 2 * n ^ 2) * (4 * n ^ 4) := by ring
      rw [h1, h2]; exact Nat.le_mul_of_pos_right _ (by omega)
    exact hmul.trans hLbig
  have hQ4 : 4 ≤ Q := hQ0_ge.trans hQ0_le_Q
  have hQ2 : 2 ≤ Q := by omega
  have h16 : 16 * n ^ 2 * Q ^ 2 ≤ L :=
    (Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.sqrt_le _)).trans (Nat.mul_div_le L _)
  have hQ_le_L : Q ≤ L := by
    have : Q ≤ Q ^ 2 := by nlinarith
    have : 1 ≤ 16 * n ^ 2 := by nlinarith
    nlinarith
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hlogQ_le : Real.log (Q : ℝ) ≤ Real.log (L : ℝ) :=
    Real.log_le_log hQpos (by exact_mod_cast hQ_le_L)
  have hlogQ_pos : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Q))
  have hsqrtL_le : Real.sqrt (L : ℝ) ≤ 8 * (n : ℝ) * (Q : ℝ) := by
    have hlt : L / (16 * n ^ 2) < (Q + 1) ^ 2 := by
      rw [sq (Q + 1)]; exact Nat.lt_succ_sqrt _
    have hL_le : L ≤ 16 * n ^ 2 * (Q + 1) ^ 2 := by
      have := Nat.div_add_mod L (16 * n ^ 2); have := Nat.mod_lt L (by positivity : 0 < 16 * n ^ 2)
      nlinarith
    have hL_le2 : L ≤ (8 * n * Q) ^ 2 := by
      calc L ≤ 16 * n ^ 2 * (Q + 1) ^ 2 := hL_le
        _ ≤ 16 * n ^ 2 * (2 * Q) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
        _ = (8 * n * Q) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt (by exact_mod_cast hL_le2)).trans_eq (Real.sqrt_sq (by positivity))
  let P : Finset ℕ := (Nat.primesLE Q).erase 2
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp ↦
    (Nat.mem_primesLE.mp (Finset.mem_of_mem_erase hp)).2
  have hP_le : ∀ p ∈ P, p ≤ Q := fun p hp ↦ (Nat.mem_primesLE.mp (Finset.mem_of_mem_erase hp)).1
  have hP_ge3 : ∀ p ∈ P, 3 ≤ p := fun p hp ↦ by
    have := (Finset.mem_erase.mp hp).1; have := (hP_prime p hp).two_le; omega
  have hP_card : (Q : ℝ) / (2 * Real.log (Q : ℝ)) ≤ (P.card : ℝ) := hPNT Q hQ0_le_Q
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := lt_of_lt_of_le (by positivity) hP_card
  have hsieve_step : ∀ (S : Finset (Fin n → ℤ)) (Ω : ∀ p : ℕ, Finset (Fin n → ZMod p)),
      S ⊆ B → (∀ p ∈ P, ∀ m ∈ S, (fun j ↦ (m j : ZMod p)) ∉ Ω p) →
      (∀ p ∈ P, p ^ n ≤ 12 * n * (Ω p).card) →
      (S.card : ℝ) / (L : ℝ) ^ n ≤ 72 * (n : ℝ) / (P.card : ℝ) := by
    intro S Ω hSB havoid hdens
    have hsum_ge : (P.card : ℝ) / (12 * (n : ℝ)) ≤ ∑ p ∈ P, ((Ω p).card : ℝ) / (p : ℝ) ^ n := by
      have hterm : ∀ p ∈ P, (1 : ℝ) / (12 * (n : ℝ)) ≤ ((Ω p).card : ℝ) / (p : ℝ) ^ n := by
        intro p hp
        have hp_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (hP_prime p hp).pos) n
        rw [div_le_div_iff₀ (by positivity) hp_pos, one_mul]
        have h1 : ((p ^ n : ℕ) : ℝ) ≤ ((12 * n * (Ω p).card : ℕ) : ℝ) :=
          Nat.cast_le.mpr (hdens p hp)
        push_cast at h1; linarith
      calc (P.card : ℝ) / (12 * (n : ℝ)) = ∑ _p ∈ P, (1 : ℝ) / (12 * (n : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ p ∈ P, ((Ω p).card : ℝ) / (p : ℝ) ^ n := Finset.sum_le_sum hterm
    have hsum_pos : 0 < ∑ p ∈ P, ((Ω p).card : ℝ) / (p : ℝ) ^ n :=
      lt_of_lt_of_le (by positivity) hsum_ge
    calc (S.card : ℝ) / (L : ℝ) ^ n ≤ 6 / ∑ p ∈ P, ((Ω p).card : ℝ) / (p : ℝ) ^ n :=
          PaperLib.prime_large_sieve_box hn hQ2 h16 a P hP_prime hP_le S hSB Ω havoid hsum_pos
      _ ≤ 6 / ((P.card : ℝ) / (12 * (n : ℝ))) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hsum_ge
      _ = 72 * (n : ℝ) / (P.card : ℝ) := by field_simp [hP_pos.ne']; ring
  let Ω1 : ∀ p : ℕ, Finset (Fin n → ZMod p) := fun p ↦
    if hp : p.Prime then
      let _ : Fact p.Prime := ⟨hp⟩
      Finset.univ.filter fun v ↦ Irreducible (monicOfFinCoeffs n v)
    else ∅
  have hdens1 : ∀ p ∈ P, p ^ n ≤ 12 * n * (Ω1 p).card := fun p hp ↦ by
    have hp' := hP_prime p hp; let _ : Fact p.Prime := ⟨hp'⟩
    simp only [Ω1, hp', ↓reduceDIte]; exact card_omega1_lower (hP_ge3 p hp) hn
  have hfrac_le : (Sbad.card : ℝ) / (L : ℝ) ^ n ≤ 216 * (n : ℝ) / (P.card : ℝ) := by
    by_cases hn2eq : n = 2
    · subst hn2eq
      have havoid1 : ∀ p ∈ P, ∀ m ∈ Sbad, (fun j ↦ (m j : ZMod p)) ∉ Ω1 p := by
        intro p hp m hm hmem
        have hp' := hP_prime p hp; let _ : Fact p.Prime := ⟨hp'⟩
        simp only [Ω1, hp', ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        rw [← map_monicOfFinCoeffs_zmod] at hmem
        exact (Finset.mem_filter.mp hm).2 (hasFullSymmetric_of_irreducible_two hmem)
      exact (hsieve_step Sbad Ω1 (Finset.filter_subset _ B) havoid1 hdens1).trans
        (div_le_div_of_nonneg_right (by norm_num) hP_pos.le)
    · have hn3 : 3 ≤ n := by omega
      let Ω2 : ∀ p : ℕ, Finset (Fin n → ZMod p) := fun p ↦
        if hp : p.Prime then
          let _ : Fact p.Prime := ⟨hp⟩
          Finset.univ.filter fun v ↦
            (UniqueFactorizationMonoid.normalizedFactors (monicOfFinCoeffs n v)).map
              Polynomial.natDegree = {1, n - 1}
        else ∅
      let Ω3 : ∀ p : ℕ, Finset (Fin n → ZMod p) := fun p ↦
        if hp : p.Prime then
          let _ : Fact p.Prime := ⟨hp⟩
          Finset.univ.filter fun v ↦ Squarefree (monicOfFinCoeffs n v) ∧
            ((UniqueFactorizationMonoid.normalizedFactors (monicOfFinCoeffs n v)).map
              Polynomial.natDegree).count 2 = 1 ∧
            ∀ k ∈ (UniqueFactorizationMonoid.normalizedFactors (monicOfFinCoeffs n v)).map
              Polynomial.natDegree, k ≠ 2 → Odd k
        else ∅
      let S1 := B.filter fun m ↦ ∀ p ∈ P, (fun j ↦ (m j : ZMod p)) ∉ Ω1 p
      let S2 := B.filter fun m ↦ ∀ p ∈ P, (fun j ↦ (m j : ZMod p)) ∉ Ω2 p
      let S3 := B.filter fun m ↦ ∀ p ∈ P, (fun j ↦ (m j : ZMod p)) ∉ Ω3 p
      have hsub : Sbad ⊆ S1 ∪ (S2 ∪ S3) := by
        intro m hm
        obtain ⟨hmB, hmNot⟩ := Finset.mem_filter.mp hm
        by_contra hnot
        simp only [Finset.mem_union, S1, S2, S3, Finset.mem_filter, hmB, true_and] at hnot
        push Not at hnot
        obtain ⟨⟨p₁, hp₁, h1⟩, ⟨p₂, hp₂, h2⟩, ⟨p₃, hp₃, h3⟩⟩ := hnot
        have hp₁' := hP_prime p₁ hp₁; let _ : Fact p₁.Prime := ⟨hp₁'⟩
        have hp₂' := hP_prime p₂ hp₂; let _ : Fact p₂.Prime := ⟨hp₂'⟩
        have hp₃' := hP_prime p₃ hp₃; let _ : Fact p₃.Prime := ⟨hp₃'⟩
        simp only [Ω1, hp₁', ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at h1
        simp only [Ω2, hp₂', ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at h2
        simp only [Ω3, hp₃', ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at h3
        rw [← map_monicOfFinCoeffs_zmod] at h1 h2 h3
        exact hmNot (hasFullSymmetric_of_three_primes h1 h2 h3.1 h3.2.1 h3.2.2)
      have h1 := hsieve_step S1 Ω1 (Finset.filter_subset _ B)
        (fun p hp m hm ↦ (Finset.mem_filter.mp hm).2 p hp) hdens1
      have h2 := hsieve_step S2 Ω2 (Finset.filter_subset _ B)
        (fun p hp m hm ↦ (Finset.mem_filter.mp hm).2 p hp) (fun p hp ↦ by
          have hp' := hP_prime p hp; let _ : Fact p.Prime := ⟨hp'⟩
          simp only [Ω2, hp', ↓reduceDIte]; exact card_omega2_lower (hP_ge3 p hp) hn3)
      have h3 := hsieve_step S3 Ω3 (Finset.filter_subset _ B)
        (fun p hp m hm ↦ (Finset.mem_filter.mp hm).2 p hp) (fun p hp ↦ by
          have hp' := hP_prime p hp; let _ : Fact p.Prime := ⟨hp'⟩
          simp only [Ω3, hp', ↓reduceDIte]; exact card_omega3_lower (hP_ge3 p hp) hn3)
      have hcardR : (Sbad.card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) := by
        have hle : Sbad.card ≤ S1.card + S2.card + S3.card := by
          have := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_left (Finset.card_union_le _ _) _))
          omega
        exact_mod_cast hle
      have hdiv := div_le_div_of_nonneg_right hcardR hLn_pos.le
      rw [add_div, add_div] at hdiv
      have h3sum : 72 * (n : ℝ) / (P.card : ℝ) + 72 * (n : ℝ) / (P.card : ℝ) +
          72 * (n : ℝ) / (P.card : ℝ) = 216 * (n : ℝ) / (P.card : ℝ) := by ring
      linarith
  calc (Sbad.card : ℝ) / (L : ℝ) ^ n ≤ 216 * (n : ℝ) / (P.card : ℝ) := hfrac_le
    _ ≤ 216 * (n : ℝ) / ((Q : ℝ) / (2 * Real.log (Q : ℝ))) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hP_card
    _ = 432 * (n : ℝ) * Real.log (Q : ℝ) / (Q : ℝ) := by
        field_simp [hQpos.ne', hlogQ_pos.ne']; ring
    _ ≤ 432 * (n : ℝ) * Real.log (L : ℝ) / (Q : ℝ) :=
        div_le_div_of_nonneg_right (by nlinarith) hQpos.le
    _ ≤ 3456 * (n : ℝ) ^ 2 * Real.log (L : ℝ) / Real.sqrt (L : ℝ) := by
        rw [div_le_div_iff₀ hQpos hsqrtL_pos]
        have h1 : 432 * (n : ℝ) * Real.log (L : ℝ) * Real.sqrt (L : ℝ) ≤
            432 * (n : ℝ) * Real.log (L : ℝ) * (8 * (n : ℝ) * (Q : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrtL_le (by positivity)
        linarith
    _ ≤ C0 * (n : ℝ) ^ 3 * Real.log (L : ℝ) / Real.sqrt (L : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hsqrtL_pos.le
        have hC1 : (3456 : ℝ) ≤ C0 := le_max_left _ _
        have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hn23 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
        calc 3456 * (n : ℝ) ^ 2 * Real.log (L : ℝ)
            ≤ C0 * (n : ℝ) ^ 2 * Real.log (L : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 (sq_nonneg _)) hlogL_pos.le
          _ ≤ C0 * (n : ℝ) ^ 3 * Real.log (L : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn23 hCpos.le) hlogL_pos.le

end GallagherProof

/-! ### 2. Canonical External Probabilistic Galois Pillar (`megatheorem`) -/

section Pillars

/-- **Bary-Soroker–Koukoulopoulos–Kozma large Galois group theorem.**
There exist absolute constants `C > 0` and `c > 0` such that for every degree `n ≥ 1`, every
shift `a : ℤ`, and every interval length `L ≥ 33730` whose support `(a, a + L] ∩ ℤ` satisfies
`|k| ≤ exp(n ^ (1 / 3))` for all `k ∈ (a, a + L] ∩ ℤ`, the proportion of monic degree-`n`
integral polynomials with coefficients in `(a, a + L] ∩ ℤ` having nonzero constant term
(`v 0 ≠ 0`) and failing to contain the alternating group `A_n` in their Galois group over `ℚ`
is at most `C * n ^ (-c)`.

Reference:
* L. Bary-Soroker, D. Koukoulopoulos, and G. Kozma (2023), *Irreducibility of random
  polynomials: general measures*, Invent. Math. 233(3), 1041–1120, Theorem 1(a) and Theorem 8. -/
public megatheorem bkk_containsAlternating_of_const_ne_zero :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (hn : 1 ≤ n) (a : ℤ) (L : ℕ), 33730 ≤ L →
        (∀ k ∈ Finset.Ioc a (a + (L : ℤ)), |(k : ℝ)| ≤ Real.exp ((n : ℝ) ^ ((1 : ℝ) / 3))) →
        let _ := Classical.decPred fun v : Fin n → ℤ ↦
          v ⟨0, hn⟩ ≠ 0 ∧
            ¬ ContainsAlternatingGaloisGroup ((monicOfFinCoeffs n v).map (Int.castRingHom ℚ))
        (((Fintype.piFinset (fun _ : Fin n ↦ Finset.Ioc a (a + L))).filter fun v ↦
          v ⟨0, hn⟩ ≠ 0 ∧
            ¬ ContainsAlternatingGaloisGroup
              ((monicOfFinCoeffs n v).map (Int.castRingHom ℚ))).card : ℝ) / (L : ℝ) ^ n ≤
          C * (n : ℝ) ^ (-c)

end Pillars

/-! ### 3. Unconditioned Finite-Box `@[megatheorem_corollary]` Bound -/

section PillarCorollaries

/-- Upper bound `≤ L ^ (n - 1)` on the number of box vectors `v ∈ (a, a + L]^n` with `v 0 = 0`. -/
private lemma card_box_const_eq_zero_le {n : ℕ} (hn : 1 ≤ n) (a : ℤ) (L : ℕ) :
    ((Fintype.piFinset (fun _ : Fin n ↦ Finset.Ioc a (a + (L : ℤ)))).filter
      fun v : Fin n → ℤ ↦ v ⟨0, hn⟩ = 0).card ≤ L ^ (n - 1) := by
  let S : Finset ℤ := Finset.Ioc a (a + (L : ℤ))
  have hScard : S.card = L := by simp only [S, Int.card_Ioc]; omega
  let B0 : Finset (Fin n → ℤ) :=
    Fintype.piFinset (fun i : Fin n ↦ if i.val = 0 then ({0} : Finset ℤ) else S)
  have hsub :
      (Fintype.piFinset (fun _ : Fin n ↦ S)).filter (fun v : Fin n → ℤ ↦ v ⟨0, hn⟩ = 0) ⊆ B0 := by
    intro v hv
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hv
    rw [Fintype.mem_piFinset]
    intro i
    by_cases hi0 : i.val = 0
    · have hieq : i = ⟨0, hn⟩ := Fin.ext hi0; simp [hieq, hv.2]
    · simp [hi0, hv.1 i]
  have hB0_card : B0.card = L ^ (n - 1) := by
    rw [Fintype.card_piFinset]
    have hprod : ∏ i : Fin n, (if i.val = 0 then ({0} : Finset ℤ) else S).card =
        ∏ i : Fin n, if i = ⟨0, hn⟩ then 1 else L := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi0 : i.val = 0
      · have hieq : i = ⟨0, hn⟩ := Fin.ext hi0; simp [hieq]
      · have hine : i ≠ ⟨0, hn⟩ := fun h ↦ hi0 (congrArg Fin.val h); simp [hi0, hine, hScard]
    rw [hprod, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 1
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ ¬ i = ⟨0, hn⟩) =
        Finset.univ.erase ⟨0, hn⟩ := by
      ext i; simp
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  exact hB0_card ▸ Finset.card_le_card hsub

/-- **Unconditioned finite-box BKK alternating-group bound.**
Combining `bkk_containsAlternating_of_const_ne_zero` with the elementary hyperplane bound
`#{v ∈ (a, a + L]^n | v 0 = 0} ≤ L ^ (n - 1)` bounds the unconditioned proportion of box
polynomials failing `ContainsAlternatingGaloisGroup` by `1 / L + C * n ^ (-c)`. -/
@[megatheorem_corollary]
theorem card_box_not_containsAlternatingGaloisGroup_le_bkk :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (a : ℤ) (L : ℕ), 33730 ≤ L →
        (∀ k ∈ Finset.Ioc a (a + (L : ℤ)), |(k : ℝ)| ≤ Real.exp ((n : ℝ) ^ ((1 : ℝ) / 3))) →
        let _ := Classical.decPred fun v : Fin n → ℤ ↦
          ¬ ContainsAlternatingGaloisGroup ((monicOfFinCoeffs n v).map (Int.castRingHom ℚ))
        (((Fintype.piFinset (fun _ : Fin n ↦ Finset.Ioc a (a + L))).filter fun v ↦
          ¬ ContainsAlternatingGaloisGroup
            ((monicOfFinCoeffs n v).map (Int.castRingHom ℚ))).card : ℝ) / (L : ℝ) ^ n ≤
          1 / (L : ℝ) + C * (n : ℝ) ^ (-c) := by
  obtain ⟨C, hCpos, c, hcpos, hBKK⟩ := bkk_containsAlternating_of_const_ne_zero
  refine ⟨C, hCpos, c, hcpos, fun n hn a L hL hbox ↦ ?_⟩
  classical
  let B : Finset (Fin n → ℤ) := Fintype.piFinset (fun _ : Fin n ↦ Finset.Ioc a (a + (L : ℤ)))
  let A0 : Finset (Fin n → ℤ) := B.filter fun v ↦ v ⟨0, hn⟩ = 0
  let A1 : Finset (Fin n → ℤ) := B.filter fun v ↦
    v ⟨0, hn⟩ ≠ 0 ∧ ¬ ContainsAlternatingGaloisGroup
      ((monicOfFinCoeffs n v).map (Int.castRingHom ℚ))
  have hsub : (B.filter fun v ↦
      ¬ ContainsAlternatingGaloisGroup ((monicOfFinCoeffs n v).map (Int.castRingHom ℚ))) ⊆
      A0 ∪ A1 := by
    intro v hv
    rw [Finset.mem_filter] at hv
    rw [Finset.mem_union]
    by_cases hv0 : v ⟨0, hn⟩ = 0
    · exact Or.inl (Finset.mem_filter.mpr ⟨hv.1, hv0⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hv.1, hv0, hv.2⟩)
  have hcard :
      (B.filter fun v ↦
        ¬ ContainsAlternatingGaloisGroup ((monicOfFinCoeffs n v).map (Int.castRingHom ℚ))).card ≤
        A0.card + A1.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le A0 A1)
  have hLpos : (0 : ℝ) < (L : ℝ) := by
    have : 0 < L := by omega
    exact_mod_cast this
  have hLn_pos : (0 : ℝ) < (L : ℝ) ^ n := pow_pos hLpos n
  have hA0_div : (A0.card : ℝ) / (L : ℝ) ^ n ≤ 1 / (L : ℝ) := by
    have hA0_le : (A0.card : ℝ) ≤ (L : ℝ) ^ (n - 1) := by
      exact_mod_cast card_box_const_eq_zero_le hn a L
    have hpow : (L : ℝ) ^ n = (L : ℝ) * (L : ℝ) ^ (n - 1) := by
      cases n with
      | zero => omega
      | succ m => simp only [Nat.add_sub_cancel, pow_succ']
    rw [hpow, div_le_div_iff₀ (mul_pos hLpos (pow_pos hLpos _)) hLpos]
    nlinarith
  have hA1_div : (A1.card : ℝ) / (L : ℝ) ^ n ≤ C * (n : ℝ) ^ (-c) := by
    convert hBKK n hn a L hL hbox
  have hcardR :
      ((B.filter fun v ↦
        ¬ ContainsAlternatingGaloisGroup
          ((monicOfFinCoeffs n v).map (Int.castRingHom ℚ))).card : ℝ) ≤
        (A0.card : ℝ) + (A1.card : ℝ) := by
    exact_mod_cast hcard
  have hdiv :
      ((B.filter fun v ↦
        ¬ ContainsAlternatingGaloisGroup
          ((monicOfFinCoeffs n v).map (Int.castRingHom ℚ))).card : ℝ) / (L : ℝ) ^ n ≤
        (A0.card : ℝ) / (L : ℝ) ^ n + (A1.card : ℝ) / (L : ℝ) ^ n := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hcardR hLn_pos.le
  have hcomb :
      ((B.filter fun v ↦
        ¬ ContainsAlternatingGaloisGroup
          ((monicOfFinCoeffs n v).map (Int.castRingHom ℚ))).card : ℝ) / (L : ℝ) ^ n ≤
        1 / (L : ℝ) + C * (n : ℝ) ^ (-c) :=
    hdiv.trans (add_le_add hA0_div hA1_div)
  convert hcomb

end PillarCorollaries

/-! ### 4. Base Cases and Hypothesis-Sharpness Counterexamples Under Standard Lean Axioms -/

section BaseCasesAndSharpness

/-- **Unconditional base case (`n = 1`) for Gallagher's bound.** For every `a : ℤ` and `L : ℕ`,
every degree-`1` monic polynomial in the box `(a, a + L] ∩ ℤ` has full symmetric Galois group
over `ℚ`, so the exceptional box count is `0` under standard Lean axioms. -/
theorem card_box_not_hasFullSymmetricGaloisGroup_one_eq_zero (a : ℤ) (L : ℕ)
    [DecidablePred fun c : Fin 1 → ℤ ↦
      ¬ HasFullSymmetricGaloisGroup ((monicOfFinCoeffs 1 c).map (Int.castRingHom ℚ))] :
    ((Fintype.piFinset (fun _ : Fin 1 ↦ Finset.Ioc a (a + L))).filter fun c ↦
      ¬ HasFullSymmetricGaloisGroup
        ((monicOfFinCoeffs 1 c).map (Int.castRingHom ℚ))).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _ hnot
  apply hnot
  have hlin : (monicOfFinCoeffs 1 c).map (Int.castRingHom ℚ) = X + C ((c 0 : ℤ) : ℚ) := by
    rw [monicOfFinCoeffs_def, monicOfCoeffs_def]
    simp
  rw [hlin]
  exact hasFullSymmetricGaloisGroup_X_add_C_rat ((c 0 : ℤ) : ℚ)

/-- **Unconditional base case (`n = 1`) for the alternating-group bound.** For every `a : ℤ` and
`L : ℕ`, every degree-`1` monic polynomial in `(a, a + L] ∩ ℤ` satisfies
`ContainsAlternatingGaloisGroup`, so the exceptional box count is `0` under standard Lean
axioms. -/
theorem card_box_not_containsAlternatingGaloisGroup_one_eq_zero (a : ℤ) (L : ℕ)
    [DecidablePred fun c : Fin 1 → ℤ ↦
      ¬ ContainsAlternatingGaloisGroup ((monicOfFinCoeffs 1 c).map (Int.castRingHom ℚ))] :
    ((Fintype.piFinset (fun _ : Fin 1 ↦ Finset.Ioc a (a + L))).filter fun c ↦
      ¬ ContainsAlternatingGaloisGroup
        ((monicOfFinCoeffs 1 c).map (Int.castRingHom ℚ))).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _ hnot
  apply hnot
  have hlin : (monicOfFinCoeffs 1 c).map (Int.castRingHom ℚ) = X + C ((c 0 : ℤ) : ℚ) := by
    rw [monicOfFinCoeffs_def, monicOfCoeffs_def]
    simp
  rw [hlin]
  exact (hasFullSymmetricGaloisGroup_X_add_C_rat ((c 0 : ℤ) : ℚ)).containsAlternatingGaloisGroup

/-- **Sharpness counterexample for Gallagher's `2 ≤ L` hypothesis.** At `n = 2`, `a = -1`,
and `L = 1`, the unique box polynomial is `X ^ 2` (which is inseparable and hence fails
`HasFullSymmetricGaloisGroup`), so the exceptional proportion equals `1`, whereas
`C * 2 ^ 3 * Real.log 1 / Real.sqrt 1 = 0 < 1` for every `C : ℝ`. -/
theorem gallagher_sharpness_L_eq_one (C : ℝ)
    [DecidablePred fun c : Fin 2 → ℤ ↦
      ¬ HasFullSymmetricGaloisGroup ((monicOfFinCoeffs 2 c).map (Int.castRingHom ℚ))] :
    C * (2 : ℝ) ^ 3 * Real.log (1 : ℕ) / Real.sqrt (1 : ℕ) <
      (((Fintype.piFinset (fun _ : Fin 2 ↦ Finset.Ioc (-1 : ℤ) ((-1 : ℤ) + (1 : ℕ)))).filter
        fun c ↦ ¬ HasFullSymmetricGaloisGroup
          ((monicOfFinCoeffs 2 c).map (Int.castRingHom ℚ))).card : ℝ) / ((1 : ℕ) : ℝ) ^ 2 := by
  have hIoc : Finset.Ioc (-1 : ℤ) ((-1 : ℤ) + (1 : ℕ)) = {0} := by
    ext k
    simp only [Finset.mem_Ioc, Finset.mem_singleton]
    omega
  have hzero_in : (0 : Fin 2 → ℤ) ∈
      Fintype.piFinset (fun _ : Fin 2 ↦ Finset.Ioc (-1 : ℤ) ((-1 : ℤ) + (1 : ℕ))) := by
    rw [Fintype.mem_piFinset]
    intro i
    rw [hIoc]
    simp
  have hpoly : (monicOfFinCoeffs 2 (0 : Fin 2 → ℤ)).map (Int.castRingHom ℚ) = (X ^ 2 : ℚ[X]) := by
    ext k
    simp only [coeff_map, coeff_monicOfFinCoeffs, coeff_X_pow]
    split_ifs with h1 h2
    · omega
    · simp
    · simp
    · simp
  have hnot_sym :
      ¬ HasFullSymmetricGaloisGroup
        ((monicOfFinCoeffs 2 (0 : Fin 2 → ℤ)).map (Int.castRingHom ℚ)) := by
    rw [hpoly]
    exact not_hasFullSymmetricGaloisGroup_X_pow 2 le_rfl
  have hmem_filt : (0 : Fin 2 → ℤ) ∈
      (Fintype.piFinset (fun _ : Fin 2 ↦ Finset.Ioc (-1 : ℤ) ((-1 : ℤ) + (1 : ℕ)))).filter
        fun c ↦ ¬ HasFullSymmetricGaloisGroup
          ((monicOfFinCoeffs 2 c).map (Int.castRingHom ℚ)) :=
    Finset.mem_filter.mpr ⟨hzero_in, hnot_sym⟩
  have hpos : (1 : ℝ) ≤
      (((Fintype.piFinset (fun _ : Fin 2 ↦ Finset.Ioc (-1 : ℤ) ((-1 : ℤ) + (1 : ℕ)))).filter
        fun c ↦ ¬ HasFullSymmetricGaloisGroup
          ((monicOfFinCoeffs 2 c).map (Int.castRingHom ℚ))).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, hmem_filt⟩
  have hlhs : C * (2 : ℝ) ^ 3 * Real.log (1 : ℕ) / Real.sqrt (1 : ℕ) = 0 := by simp
  rw [hlhs]
  have hden : (((1 : ℕ) : ℝ) ^ 2) = 1 := by norm_num
  rw [hden, div_one]
  linarith

/-- If `n ≥ 3` and `c 0 = 0`, then `monicOfFinCoeffs n c` mapped to `ℚ[X]` does not satisfy
`ContainsAlternatingGaloisGroup`: `0` is a rational root fixed by every Galois automorphism,
whereas the alternating group on `n ≥ 3` points has no global fixed point. -/
private lemma not_containsAlternatingGaloisGroup_of_const_eq_zero {n : ℕ} (hn : 3 ≤ n)
    {c : Fin n → ℤ} (hc0 : c ⟨0, by omega⟩ = 0) :
    ¬ ContainsAlternatingGaloisGroup ((monicOfFinCoeffs n c).map (Int.castRingHom ℚ)) := by
  classical
  set f : ℚ[X] := (monicOfFinCoeffs n c).map (Int.castRingHom ℚ)
  let _ : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) :=
    ⟨IsSplittingField.splits f.SplittingField f⟩
  intro hA
  have hsep : f.Separable := hA.separable
  have hdeg : f.natDegree = n := by simp [f]
  have h0_mem : (0 : f.SplittingField) ∈ f.rootSet f.SplittingField := by
    rw [mem_rootSet_of_ne hsep.ne_zero, aeval_def, eval₂_at_zero, coeff_map,
      coeff_monicOfFinCoeffs]
    have h0 : 0 < n := by omega
    simp [h0, hc0]
  let r0 : f.rootSet f.SplittingField := ⟨0, h0_mem⟩
  have hcard : 3 ≤ Fintype.card (f.rootSet f.SplittingField) := by
    rw [card_rootSet_eq_natDegree hsep (IsSplittingField.splits f.SplittingField f), hdeg]
    exact hn
  have hne_exists : ∃ r1 r2 : f.rootSet f.SplittingField, r0 ≠ r1 ∧ r0 ≠ r2 ∧ r1 ≠ r2 := by
    have hcard_erase : 2 ≤ (Finset.univ.erase r0).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r0), Finset.card_univ]
      omega
    obtain ⟨r1, hr1, r2, hr2, hr12⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase r0).card)
    rw [Finset.mem_erase] at hr1 hr2
    exact ⟨r1, r2, hr1.1.symm, hr2.1.symm, hr12⟩
  obtain ⟨r1, r2, h01, h02, h12⟩ := hne_exists
  let τ : Equiv.Perm (f.rootSet f.SplittingField) := Equiv.swap r0 r1 * Equiv.swap r1 r2
  have hτ_even : τ ∈ alternatingGroup (f.rootSet f.SplittingField) := by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap h12]
    decide
  have hτ_range : τ ∈ (Gal.galActionHom f f.SplittingField).range :=
    hA.alternatingGroup_le (by convert hτ_even)
  obtain ⟨σ, hσ⟩ := hτ_range
  have hfix : (Gal.galActionHom f f.SplittingField σ) r0 = r0 := by
    obtain ⟨ϕ, rfl⟩ := Gal.restrict_surjective f f.SplittingField σ
    apply Subtype.ext
    rw [Gal.galActionHom_restrict]
    exact map_zero ϕ
  have hmove : τ r0 = r1 := by
    simp [τ, Equiv.swap_apply_of_ne_of_ne h01 h02]
  rw [hσ] at hfix
  exact h01 (hmove.symm.trans hfix).symm

/-- **Sharpness lower bound for the `c 0 ≠ 0` hypothesis in the BKK theorem.**
For every `n ≥ 3` and every `L ≥ 1` with `0 ∈ Finset.Ioc a (a + L)` (in particular `a = -1`,
`L = 33730`), the proportion of box polynomials failing `ContainsAlternatingGaloisGroup` (without
conditioning on `c 0 ≠ 0`) is at least `1 / L`. -/
theorem bkk_sharpness_const_zero (n : ℕ) (hn : 3 ≤ n) (a : ℤ) (L : ℕ) (hL : 0 < L)
    (h0mem : (0 : ℤ) ∈ Finset.Ioc a (a + (L : ℤ)))
    [DecidablePred fun c : Fin n → ℤ ↦
      ¬ ContainsAlternatingGaloisGroup ((monicOfFinCoeffs n c).map (Int.castRingHom ℚ))] :
    (1 : ℝ) / (L : ℝ) ≤
      (((Fintype.piFinset (fun _ : Fin n ↦ Finset.Ioc a (a + L))).filter fun c ↦
        ¬ ContainsAlternatingGaloisGroup
          ((monicOfFinCoeffs n c).map (Int.castRingHom ℚ))).card : ℝ) / (L : ℝ) ^ n := by
  let S : Finset ℤ := Finset.Ioc a (a + L)
  have hScard : S.card = L := by
    simp only [S, Int.card_Ioc]
    omega
  let B0 : Finset (Fin n → ℤ) :=
    Fintype.piFinset (fun i : Fin n ↦ if i.val = 0 then ({0} : Finset ℤ) else S)
  have hB0_sub : B0 ⊆ (Fintype.piFinset (fun _ : Fin n ↦ S)).filter fun c ↦
      ¬ ContainsAlternatingGaloisGroup ((monicOfFinCoeffs n c).map (Int.castRingHom ℚ)) := by
    intro c hc
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    rw [Fintype.mem_piFinset] at hc
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hi := hc i
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceIte, Finset.mem_singleton] at hi
        rwa [hi]
      · simp only [hi0, ↓reduceIte] at hi
        exact hi
    · have hc0 := hc ⟨0, by omega⟩
      simp only [↓reduceIte, Finset.mem_singleton] at hc0
      exact not_containsAlternatingGaloisGroup_of_const_eq_zero hn hc0
  have hB0_card : B0.card = L ^ (n - 1) := by
    rw [Fintype.card_piFinset]
    have hprod : ∏ i : Fin n, (if i.val = 0 then ({0} : Finset ℤ) else S).card =
        ∏ i : Fin n, if i = ⟨0, by omega⟩ then 1 else L := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi0 : i.val = 0
      · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi0
        simp [hieq]
      · have hine : i ≠ ⟨0, by omega⟩ := fun h ↦ hi0 (congrArg Fin.val h)
        simp [hi0, hine, hScard]
    rw [hprod, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 1
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ ¬ i = ⟨0, by omega⟩) =
        Finset.univ.erase ⟨0, by omega⟩ := by
      ext i
      simp
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hcard_le : (L ^ (n - 1) : ℕ) ≤
      ((Fintype.piFinset (fun _ : Fin n ↦ S)).filter fun c ↦
        ¬ ContainsAlternatingGaloisGroup ((monicOfFinCoeffs n c).map (Int.castRingHom ℚ))).card :=
    hB0_card ▸ Finset.card_le_card hB0_sub
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hpow : (L : ℝ) ^ n = (L : ℝ) * (L : ℝ) ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp only [Nat.add_sub_cancel, pow_succ']
  rw [hpow]
  have hcardR : (L : ℝ) ^ (n - 1) ≤
      (((Fintype.piFinset (fun _ : Fin n ↦ S)).filter fun c ↦
        ¬ ContainsAlternatingGaloisGroup
          ((monicOfFinCoeffs n c).map (Int.castRingHom ℚ))).card : ℝ) := by
    exact_mod_cast hcard_le
  have h1 : (1 : ℝ) / (L : ℝ) = (L : ℝ) ^ (n - 1) / ((L : ℝ) * (L : ℝ) ^ (n - 1)) := by
    have hne : (L : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ hLpos.ne'
    field_simp
  rw [h1]
  exact div_le_div_of_nonneg_right hcardR (by positivity)

/-- **Refutation of an unconditioned `C * n ^ (-c)` bound at fixed `L = 33730`.**
No constants `C > 0` and `c > 0` can bound the unconditioned exceptional proportion
(without `c 0 ≠ 0`) on `(-1, 33729] ∩ ℤ` by `C * n ^ (-c)` uniformly for all `n ≥ 1` satisfying
`∀ k ∈ Finset.Ioc (-1) 33729, |k| ≤ exp(n ^ (1 / 3))`. -/
theorem not_exists_bkk_bound_without_const_ne_zero :
    ¬ ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ), 1 ≤ n →
        (∀ k ∈ Finset.Ioc (-1 : ℤ) ((-1 : ℤ) + (33730 : ℕ)),
          |(k : ℝ)| ≤ Real.exp ((n : ℝ) ^ ((1 : ℝ) / 3))) →
        let _ := Classical.decPred fun v : Fin n → ℤ ↦
          ¬ ContainsAlternatingGaloisGroup ((monicOfFinCoeffs n v).map (Int.castRingHom ℚ))
        (((Fintype.piFinset (fun _ : Fin n ↦
            Finset.Ioc (-1 : ℤ) ((-1 : ℤ) + (33730 : ℕ)))).filter fun v ↦
          ¬ ContainsAlternatingGaloisGroup
            ((monicOfFinCoeffs n v).map (Int.castRingHom ℚ))).card : ℝ) /
            ((33730 : ℕ) : ℝ) ^ n ≤ C * (n : ℝ) ^ (-c) := by
  rintro ⟨C, hCpos, c, hcpos, hbound⟩
  classical
  have h33730_le : (33730 : ℝ) ≤ Real.exp 16 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have he16 : (Real.exp 1) ^ (16 : ℕ) = Real.exp 16 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    calc (33730 : ℝ) ≤ (2 : ℝ) ^ (16 : ℕ) := by norm_num
      _ ≤ (Real.exp 1) ^ (16 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 16
      _ = Real.exp 16 := he16
  obtain ⟨m, hm⟩ := exists_nat_gt ((33730 * C) ^ (1 / c))
  let n : ℕ := max (16 ^ 3) (m + 1)
  have hn3 : 3 ≤ n := le_trans (by norm_num : 3 ≤ 16 ^ 3) (le_max_left _ _)
  have hn1 : 1 ≤ n := by omega
  have h16_le : (16 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have h16_cube : (16 : ℝ) ^ (3 : ℕ) ≤ (n : ℝ) := by
      have : (16 ^ 3 : ℕ) ≤ n := le_max_left _ _
      exact_mod_cast this
    have hrpow : ((16 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = 16 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← hrpow]
    exact Real.rpow_le_rpow (by positivity) h16_cube (by norm_num)
  have hbox : ∀ k ∈ Finset.Ioc (-1 : ℤ) ((-1 : ℤ) + (33730 : ℕ)),
      |(k : ℝ)| ≤ Real.exp ((n : ℝ) ^ ((1 : ℝ) / 3)) := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    have habs : |(k : ℝ)| ≤ (33730 : ℝ) := by
      rw [abs_le]
      constructor
      · have : (0 : ℤ) ≤ k := by omega
        have : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
        linarith
      · have : k ≤ 33730 := by omega
        exact_mod_cast this
    exact habs.trans (h33730_le.trans (Real.exp_le_exp.mpr h16_le))
  have hup := hbound n hn1 hbox
  have h0mem : (0 : ℤ) ∈ Finset.Ioc (-1 : ℤ) ((-1 : ℤ) + (33730 : ℕ)) := by
    rw [Finset.mem_Ioc]
    omega
  have hlo := bkk_sharpness_const_zero n hn3 (-1) 33730 (by norm_num) h0mem
  have hle : (1 : ℝ) / (33730 : ℝ) ≤ C * (n : ℝ) ^ (-c) := by
    have hlo' : (1 : ℝ) / ((33730 : ℕ) : ℝ) ≤ C * (n : ℝ) ^ (-c) := by
      convert hlo.trans (by convert hup)
    simpa using hlo'
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_lt_n : ((33730 * C) ^ (1 / c)) < (n : ℝ) := by
    have hm1 : (m : ℝ) < (n : ℝ) := by
      have : m < n := by omega
      exact_mod_cast this
    exact hm.trans hm1
  have hpow_lt : 33730 * C < (n : ℝ) ^ c := by
    have h1 : ((33730 * C) ^ (1 / c)) ^ c < (n : ℝ) ^ c :=
      Real.rpow_lt_rpow (by positivity) hm_lt_n hcpos
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hcpos.ne', Real.rpow_one] at h1
    exact h1
  have hnc_pos : (0 : ℝ) < (n : ℝ) ^ c := Real.rpow_pos_of_pos hn_pos c
  have hlt : C * (n : ℝ) ^ (-c) < 1 / (33730 : ℝ) := by
    rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv, div_lt_div_iff₀ hnc_pos (by norm_num)]
    linarith
  linarith

end BaseCasesAndSharpness

end PaperLib.Polynomial
