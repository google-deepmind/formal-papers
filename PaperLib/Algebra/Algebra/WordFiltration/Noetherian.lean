module

public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.Algebra.WordFiltration.Rees

import Mathlib.RingTheory.Noetherian.Basic

/-!
# Noncommutative Hilbert Basis Theorem and Rees Noetherian Equivalence

Let `f : M →ₗ[R] A` be a linear generating family of an associative `R`-algebra `A` over a
commutative ring `R`, with associated graded algebra
`TauCeti.Algebra.wordFiltration.AssociatedGraded f` and Rees algebra
`TauCeti.Algebra.wordFiltration.Rees f` inside `A[X]`.

This module establishes, under standard Lean axioms, the noncommutative Hilbert basis theorem and
the exact equivalence of left Noetherianity between `Rees f` and `AssociatedGraded f`, with
neither commutativity nor exhaustivity hypotheses on `A` or `f`:

1. **Noncommutative Hilbert basis theorem (`PaperLib.Polynomial.isNoetherianRing_of_ring`)**:
   for any left-Noetherian ring `B` (not assumed commutative), the polynomial ring `B[X]` in one
   central indeterminate `X` is left Noetherian, proved via uniform stabilization of the doubly
   monotone family of bounded-degree leading-coefficient left ideals `L_d(I) ⊆ B`.
2. **Exact Rees Noetherian equivalence
   (`PaperLib.Algebra.wordFiltration.isNoetherianRing_rees_iff`)**: `Rees f` is left Noetherian
   if and only if `AssociatedGraded f` is left Noetherian. The forward implication descends along
   the surjective homomorphism `reesSymbol f : Rees f →ₐ[R] AssociatedGraded f`; the reverse
   implication equips `Rees f` with an exhaustive increasing multiplicative weight filtration whose
   weighted symbols embed nested left ideals of `Rees f` into `(AssociatedGraded f)[X]`.

## Main definitions

None (this module proves structural Noetherianity theorems on `Polynomial B`,
`TauCeti.Algebra.wordFiltration.Rees f`, and `TauCeti.Algebra.wordFiltration.AssociatedGraded f`).

## Main results

* `PaperLib.Polynomial.isNoetherianRing_of_ring`: noncommutative Hilbert basis theorem for `B[X]`
  over a left-Noetherian associative ring `B`.
* `PaperLib.Algebra.wordFiltration.isNoetherianRing_associatedGraded_of_isNoetherianRing_rees`:
  left Noetherianity descends from `Rees f` to `AssociatedGraded f`.
* `PaperLib.Algebra.wordFiltration.isNoetherianRing_rees_of_isNoetherianRing_associatedGraded`:
  left Noetherianity lifts from `AssociatedGraded f` to `Rees f`.
* `PaperLib.Algebra.wordFiltration.isNoetherianRing_rees_iff`:
  `IsNoetherianRing (Rees f) ↔ IsNoetherianRing (AssociatedGraded f)`.

## References

* John C. McConnell and J. Chris Robson, *Noncommutative Noetherian Rings*, American Mathematical
  Society, 2001, `doi:10.1090/gsm/030`.
* Constantin Năstăsescu and Freddy Van Oystaeyen, *Methods of Graded Rings*, Springer, 2004,
  `doi:10.1007/b94904`.
* Huishi Li and Freddy Van Oystaeyen, *Zariskian Filtrations*, Kluwer Academic Publishers, 1996,
  `doi:10.1007/978-94-015-8759-4`.
* T. Y. Lam, *A First Course in Noncommutative Rings*, Springer, 2001,
  `doi:10.1007/978-1-4419-8616-0`.
* David Eisenbud, *Commutative Algebra*, Springer, 1995, `doi:10.1007/978-1-4612-5350-1`.
* Per Bäck, Patrik Lundström, Johan Öinert, Johan Richter, *Ore extensions of abelian groups
  with operators*, arXiv:2410.16761 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped DirectSum
open Polynomial DirectSum

namespace PaperLib.Polynomial

section NoncommHilbertBasis

variable {B : Type*} [Ring B]

/-- The left ideal of degree-`d` coefficients of polynomials in `I` of degree at most `d`. -/
private def leadingCoeffLE (I : Ideal B[X]) (d : ℕ) : Ideal B where
  carrier := {b : B | ∃ p ∈ I, (∀ k, d < k → p.coeff k = 0) ∧ p.coeff d = b}
  zero_mem' := ⟨0, I.zero_mem, fun _ _ ↦ coeff_zero _, coeff_zero d⟩
  add_mem' := by
    rintro _ _ ⟨p, hpI, hpdeg, rfl⟩ ⟨q, hqI, hqdeg, rfl⟩
    refine ⟨p + q, I.add_mem hpI hqI, fun k hk ↦ ?_, coeff_add p q d⟩
    rw [coeff_add, hpdeg k hk, hqdeg k hk, add_zero]
  smul_mem' := by
    rintro c _ ⟨p, hpI, hpdeg, rfl⟩
    refine ⟨C c * p, I.mul_mem_left (C c) hpI, fun k hk ↦ ?_, ?_⟩
    · rw [coeff_C_mul, hpdeg k hk, mul_zero]
    · rw [coeff_C_mul, smul_eq_mul]

private theorem leadingCoeffLE_mono (I : Ideal B[X]) : Monotone (leadingCoeffLE I) := by
  intro d e hde b hb
  rcases hb with ⟨p, hpI, hpdeg, rfl⟩
  refine ⟨X ^ (e - d) * p, I.mul_mem_left (X ^ (e - d)) hpI, fun k hk ↦ ?_, ?_⟩
  · rw [_root_.Polynomial.X_pow_mul]
    by_cases hk' : e - d ≤ k
    · rw [(Nat.sub_add_cancel hk').symm, coeff_mul_X_pow]
      exact hpdeg _ (by omega)
    · rw [← _root_.Polynomial.X_pow_mul, coeff_X_pow_mul', ite_eq_right hk']
  · rw [_root_.Polynomial.X_pow_mul]
    simpa only [Nat.add_sub_of_le hde] using coeff_mul_X_pow p (e - d) d

private theorem leadingCoeffLE_mono_ideal {I J : Ideal B[X]} (hIJ : I ≤ J) (d : ℕ) :
    leadingCoeffLE I d ≤ leadingCoeffLE J d := by
  rintro b ⟨p, hpI, hpdeg, rfl⟩
  exact ⟨p, hIJ hpI, hpdeg, rfl⟩

private theorem eq_of_le_of_leadingCoeffLE_le {I J : Ideal B[X]} (hIJ : I ≤ J)
    (hlead : ∀ d, leadingCoeffLE J d ≤ leadingCoeffLE I d) : I = J := by
  refine le_antisymm hIJ ?_
  have hdeg : ∀ (n : ℕ) (p : B[X]), p ∈ J → (∀ k, n < k → p.coeff k = 0) → p ∈ I := by
    intro n
    induction n with
    | zero =>
      intro p hpJ hpdeg
      obtain ⟨q, hqI, hqdeg, hq0⟩ := hlead 0 ⟨p, hpJ, hpdeg, rfl⟩
      have hpq : p = q := by
        ext k
        cases k with
        | zero => exact hq0.symm
        | succ k => rw [hpdeg (k + 1) (Nat.succ_pos k), hqdeg (k + 1) (Nat.succ_pos k)]
      exact hpq ▸ hqI
    | succ n ih =>
      intro p hpJ hpdeg
      obtain ⟨q, hqI, hqdeg, hqn⟩ := hlead (n + 1) ⟨p, hpJ, hpdeg, rfl⟩
      have hdiff : p - q ∈ I := ih (p - q) (J.sub_mem hpJ (hIJ hqI)) fun k hk ↦ by
        rw [coeff_sub]
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hk'
        · rw [hqn, sub_self]
        · rw [hpdeg k hk', hqdeg k hk', sub_zero]
      simpa only [sub_add_cancel] using I.add_mem hdiff hqI
  exact fun p hpJ ↦ hdeg p.natDegree p hpJ fun _ hk ↦ coeff_eq_zero_of_natDegree_lt hk

/-- **Noncommutative Hilbert basis theorem**: the polynomial ring `B[X]` over a left-Noetherian
ring `B` is left Noetherian, without assuming that `B` is commutative. -/
theorem isNoetherianRing_of_ring [IsNoetherianRing B] : IsNoetherianRing B[X] := by
  rw [isNoetherianRing_iff, ← monotone_stabilizes_iff_noetherian]
  intro c
  have hnoeth : IsNoetherian B B := isNoetherianRing_iff.mp ‹_›
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr hnoeth
    (⟨fun m ↦ leadingCoeffLE (c m) m, fun i j hij ↦
      (leadingCoeffLE_mono_ideal (c.monotone hij) i).trans (leadingCoeffLE_mono (c j) hij)⟩ :
      ℕ →o Ideal B)
  have hrow_stab (d : ℕ) := monotone_stabilizes_iff_noetherian.mpr hnoeth
    (⟨fun m ↦ leadingCoeffLE (c m) d, fun i j hij ↦
      leadingCoeffLE_mono_ideal (c.monotone hij) d⟩ : ℕ →o Ideal B)
  choose M hM using hrow_stab
  let N₀ := max N ((Finset.range N).sup M)
  refine ⟨N₀, fun m hm ↦ eq_of_le_of_leadingCoeffLE_le (c.monotone hm) fun d ↦ ?_⟩
  rcases lt_or_ge d N with hd | hd
  · have hMd : M d ≤ N₀ := le_trans (Finset.le_sup (Finset.mem_range.mpr hd)) (le_max_right _ _)
    exact le_of_eq ((hM d m (hMd.trans hm)).symm.trans (hM d N₀ hMd))
  · exact (leadingCoeffLE_mono (c m) (le_max_left d m)).trans <|
      (leadingCoeffLE_mono_ideal (c.monotone (le_max_right d m)) (max d m)).trans <|
      (le_of_eq (hN (max d m) (hd.trans (le_max_left d m))).symm).trans <|
      (leadingCoeffLE_mono_ideal (c.monotone (le_max_left N _)) N).trans
        (leadingCoeffLE_mono (c N₀) hd)

end NoncommHilbertBasis

end PaperLib.Polynomial

namespace PaperLib.Algebra.wordFiltration

open TauCeti (coeffSubalgebra mem_coeffSubalgebra_iff)
open TauCeti.Algebra TauCeti.Algebra.wordFiltration

section WeightedNoetherian

variable {R M A : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
  [Ring A] [Algebra R A] (f : M →ₗ[R] A)

/-- The `n`-th step of the exhaustive weight filtration on `Rees f`: polynomials of `X`-degree at
most `n` whose `k`-th coefficient lies in `wordFiltration f (n - k)` for every `k ≤ n`. -/
private noncomputable def reesWeightStep (n : ℕ) : Submodule R (Rees f) where
  carrier := {p : Rees f | (∀ k, n < k → (p : A[X]).coeff k = 0) ∧
    ∀ k ≤ n, (p : A[X]).coeff k ∈ wordFiltration f (n - k)}
  zero_mem' := ⟨fun _ _ ↦ coeff_zero _, fun _ _ ↦ by simp⟩
  add_mem' {p q} hp hq :=
    ⟨fun k hk ↦ by rw [Subalgebra.coe_add, coeff_add, hp.1 k hk, hq.1 k hk, add_zero],
      fun k hk ↦ by rw [Subalgebra.coe_add, coeff_add]; exact add_mem (hp.2 k hk) (hq.2 k hk)⟩
  smul_mem' r p hp :=
    ⟨fun k hk ↦ by
      rw [Subalgebra.coe_smul, AddMonoidAlgebra.coeff_smul_apply, hp.1 k hk, smul_zero],
      fun k hk ↦ by
        rw [Subalgebra.coe_smul, AddMonoidAlgebra.coeff_smul_apply]
        exact Submodule.smul_mem _ r (hp.2 k hk)⟩

private theorem exists_mem_reesWeightStep (p : Rees f) : ∃ n, p ∈ reesWeightStep f n := by
  refine ⟨2 * (p : A[X]).natDegree, fun k hk ↦ coeff_eq_zero_of_natDegree_lt (by omega),
    fun k hk ↦ ?_⟩
  rcases le_or_gt k (p : A[X]).natDegree with hkd | hkd
  · exact wordFiltration_mono f (by omega) (mem_coeffSubalgebra_iff.mp p.property k)
  · rw [coeff_eq_zero_of_natDegree_lt hkd]
    exact Submodule.zero_mem _

private theorem coeff_mem_wordFiltration_of_weight {n d : ℕ} {p : Rees f}
    (hp : p ∈ reesWeightStep f n) (hd : d ≤ n) :
    (p : A[X]).coeff (n - d) ∈ wordFiltration f d := by
  have hsub : n - (n - d) = d := by omega
  simpa only [hsub] using hp.2 (n - d) (Nat.sub_le n d)

/-- Weighted projection extracting the weight-`n` homogeneous part of a polynomial in
`(AssociatedGraded f)[X]`, where `X` has weight `1` and `GradedPiece f d` has weight `2 * d`. -/
private noncomputable def reesPolyWeightProj (n : ℕ) :
    (AssociatedGraded f)[X] →+ (AssociatedGraded f)[X] where
  toFun P := ∑ d ∈ (Finset.range (n + 1)).attach,
    if 2 * d.val ≤ n then
      Polynomial.monomial (n - 2 * d.val)
        (DirectSum.of (GradedPiece f) d.val ((P.coeff (n - 2 * d.val)) d.val))
    else 0
  map_zero' := by
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    split_ifs
    · rw [coeff_zero, DirectSum.zero_apply, map_zero, Polynomial.monomial_zero_right]
    · rfl
  map_add' P Q := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs
    · rw [coeff_add, DirectSum.add_apply, map_add, map_add]
    · simp

private theorem coeff_reesPolyWeightProj (n : ℕ) (P : (AssociatedGraded f)[X]) (e d : ℕ) :
    ((reesPolyWeightProj f n P).coeff e) d =
      if e + 2 * d = n then (P.coeff e) d else 0 := by
  change ((∑ x ∈ (Finset.range (n + 1)).attach,
    if 2 * x.val ≤ n then
      Polynomial.monomial (n - 2 * x.val)
        (DirectSum.of (GradedPiece f) x.val ((P.coeff (n - 2 * x.val)) x.val))
    else 0).coeff e) d = _
  rw [Polynomial.finsetSum_coeff, DFinsupp.finsetSum_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨d, Finset.mem_range.mpr (by omega)⟩]
    · have hd2 : 2 * d ≤ n := by omega
      have he_eq : n - 2 * d = e := by omega
      simp only [hd2, ↓reduceIte, he_eq, coeff_monomial_same, DirectSum.of_eq_same]
    · rintro ⟨d', hd'⟩ _ hne
      have hd'_ne : d' ≠ d := fun heq ↦ hne (Subtype.ext heq)
      split_ifs
      · rw [coeff_monomial, Finsupp.single_apply]
        split_ifs
        · exact DirectSum.of_eq_of_ne (β := GradedPiece f) d' d _ hd'_ne.symm
        · rfl
      · rfl
    · exact fun hnot ↦ absurd (Finset.mem_attach _ _) hnot
  · refine Finset.sum_eq_zero fun ⟨d', hd'⟩ _ ↦ ?_
    change ((if 2 * d' ≤ n then
      Polynomial.monomial (n - 2 * d')
        (DirectSum.of (GradedPiece f) d' ((P.coeff (n - 2 * d')) d'))
      else 0).coeff e) d = 0
    split_ifs
    · rw [coeff_monomial, Finsupp.single_apply]
      split_ifs
      · exact DirectSum.of_eq_of_ne (β := GradedPiece f) d' d _ (by omega)
      · rfl
    · rfl

private theorem reesPolyWeightProj_monomial_of (n e₁ d₁ : ℕ) (x : GradedPiece f d₁) :
    reesPolyWeightProj f n (Polynomial.monomial e₁ (DirectSum.of (GradedPiece f) d₁ x)) =
      if e₁ + 2 * d₁ = n then
        Polynomial.monomial e₁ (DirectSum.of (GradedPiece f) d₁ x)
      else 0 := by
  ext e d
  rw [coeff_reesPolyWeightProj]
  split_ifs with h1 h2 h2
  · rfl
  · rw [coeff_zero, DirectSum.zero_apply, coeff_monomial, Finsupp.single_apply]
    split_ifs
    · exact DirectSum.of_eq_of_ne (β := GradedPiece f) d₁ d _ (by omega)
    · rfl
  · rw [coeff_monomial, Finsupp.single_apply]
    split_ifs
    · exact (DirectSum.of_eq_of_ne (β := GradedPiece f) d₁ d _ (by omega)).symm
    · rfl
  · rw [coeff_zero, DirectSum.zero_apply]

/-- The raw polynomial sending `e ↦ of (n - e) [p.coeff (n - (n - e))]` for `2 * d ≤ n`. -/
private noncomputable def reesWeightRawPoly (n : ℕ) (p : reesWeightStep f n) :
    (AssociatedGraded f)[X] :=
  ∑ d ∈ (Finset.range (n + 1)).attach,
    if hd : 2 * d.val ≤ n then
      Polynomial.monomial (n - 2 * d.val)
        (DirectSum.of (GradedPiece f) d.val
          (Submodule.Quotient.mk
            ⟨(p.val : A[X]).coeff (n - d.val),
              coeff_mem_wordFiltration_of_weight f p.property (by omega)⟩))
    else 0

/-- The weighted symbol map from `reesWeightStep f n` into `(AssociatedGraded f)[X]`. -/
private noncomputable def reesWeightSymbol (n : ℕ) :
    reesWeightStep f n →+ (AssociatedGraded f)[X] where
  toFun p := reesPolyWeightProj f n (reesWeightRawPoly f n p)
  map_zero' := by
    have h0 : reesWeightRawPoly f n 0 = 0 := by
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      split_ifs
      · have hmk :
            (⟨((0 : reesWeightStep f n).val : A[X]).coeff (n - d.val),
              coeff_mem_wordFiltration_of_weight f (0 : reesWeightStep f n).property (by omega)⟩ :
              wordFiltration f d.val) = 0 := Subtype.ext (coeff_zero _)
        rw [hmk, Submodule.Quotient.mk_zero, map_zero, Polynomial.monomial_zero_right]
      · rfl
    rw [h0, map_zero]
  map_add' p q := by
    have hadd : reesWeightRawPoly f n (p + q) =
        reesWeightRawPoly f n p + reesWeightRawPoly f n q := by
      simp only [reesWeightRawPoly, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      split_ifs
      · rw [← map_add, ← map_add, ← Submodule.Quotient.mk_add]
        congr 3
      · simp
    rw [hadd, map_add]

private theorem reesWeightSymbol_eq_raw (n : ℕ) (p : reesWeightStep f n) :
    reesWeightSymbol f n p = reesWeightRawPoly f n p := by
  change reesPolyWeightProj f n (reesWeightRawPoly f n p) = _
  simp only [reesWeightRawPoly, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs with hd
  · rw [reesPolyWeightProj_monomial_of, ite_eq_left (by omega)]
  · exact map_zero _

private theorem coeff_reesWeightSymbol (n : ℕ) (p : reesWeightStep f n) (e d : ℕ) :
    ((reesWeightSymbol f n p).coeff e) d =
      if h : e + 2 * d = n then
        Submodule.Quotient.mk ⟨(p.val : A[X]).coeff (n - d),
          coeff_mem_wordFiltration_of_weight f p.property (by omega)⟩
      else 0 := by
  change ((reesPolyWeightProj f n (reesWeightRawPoly f n p)).coeff e) d = _
  rw [coeff_reesPolyWeightProj]
  split_ifs with h
  · rw [reesWeightRawPoly, Polynomial.finsetSum_coeff, DFinsupp.finsetSum_apply]
    rw [Finset.sum_eq_single ⟨d, Finset.mem_range.mpr (by omega)⟩]
    · have hd2 : 2 * d ≤ n := by omega
      have he_eq : n - 2 * d = e := by omega
      simp only [hd2, ↓reduceDIte, he_eq, coeff_monomial_same, DirectSum.of_eq_same]
    · rintro ⟨d', hd'⟩ _ hne
      have hd'_ne : d' ≠ d := fun heq ↦ hne (Subtype.ext heq)
      split_ifs
      · rw [coeff_monomial, Finsupp.single_apply]
        split_ifs
        · exact DirectSum.of_eq_of_ne (β := GradedPiece f) d' d _ hd'_ne.symm
        · rfl
      · rfl
    · exact fun hnot ↦ absurd (Finset.mem_attach _ _) hnot
  · rfl

private theorem reesPolyWeightProj_reesWeightSymbol (m n : ℕ) (p : reesWeightStep f m) :
    reesPolyWeightProj f n (reesWeightSymbol f m p) =
      if n = m then reesWeightSymbol f m p else 0 := by
  by_cases hnm : n = m
  · subst hnm
    rw [ite_eq_left rfl]
    ext e d
    rw [coeff_reesPolyWeightProj]
    split_ifs with h1
    · rfl
    · rw [coeff_reesWeightSymbol, dite_eq_right h1]
  · rw [ite_eq_right hnm]
    ext e d
    rw [coeff_reesPolyWeightProj, coeff_zero, DirectSum.zero_apply]
    split_ifs with h1
    · rw [coeff_reesWeightSymbol, dite_eq_right (by omega)]
    · rfl

private theorem reesWeightSymbol_zero_eq_zero {p : reesWeightStep f 0}
    (h0 : reesWeightSymbol f 0 p = 0) : (p : Rees f) = 0 := by
  apply Subtype.ext
  ext k
  rcases eq_or_ne k 0 with rfl | hk
  · have hc : ((reesWeightSymbol f 0 p).coeff 0) 0 = 0 := by
      rw [h0, coeff_zero, DirectSum.zero_apply]
    rw [coeff_reesWeightSymbol] at hc
    simp only [add_zero, mul_zero, ↓reduceDIte, gradedPiece_mk_eq_zero_iff,
      wordFiltrationPrevious_zero, Submodule.mem_bot] at hc
    exact hc
  · exact p.property.1 k (Nat.pos_of_ne_zero hk)

private theorem mem_reesWeightStep_of_symbol_succ_eq_zero {m : ℕ} {p : reesWeightStep f (m + 1)}
    (h0 : reesWeightSymbol f (m + 1) p = 0) : (p : Rees f) ∈ reesWeightStep f m := by
  have hcomp (e d : ℕ) : ((reesWeightSymbol f (m + 1) p).coeff e) d = 0 := by
    rw [h0, coeff_zero, DirectSum.zero_apply]
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk) with hk' | rfl
    · exact p.property.1 k hk'
    · have hc := hcomp (m + 1) 0
      rw [coeff_reesWeightSymbol] at hc
      simp only [mul_zero, add_zero, ↓reduceDIte, gradedPiece_mk_eq_zero_iff,
        wordFiltrationPrevious_zero, Submodule.mem_bot, Nat.sub_zero] at hc
      exact hc
  · by_cases h2 : 2 * (m + 1 - k) ≤ m + 1
    · have hc := hcomp (2 * k - (m + 1)) (m + 1 - k)
      rw [coeff_reesWeightSymbol] at hc
      have heq : 2 * k - (m + 1) + 2 * (m + 1 - k) = m + 1 := by omega
      simp only [heq, ↓reduceDIte, gradedPiece_mk_eq_zero_iff] at hc
      have hmem : (p.val : A[X]).coeff (m + 1 - (m + 1 - k)) ∈
          wordFiltrationPrevious f (m + 1 - k) := hc
      have hsub1 : m + 1 - (m + 1 - k) = k := by omega
      have hsub2 : m + 1 - k = (m - k) + 1 := by omega
      rwa [hsub1, hsub2, wordFiltrationPrevious_succ] at hmem
    · exact wordFiltration_mono f (by omega) (mem_coeffSubalgebra_iff.mp p.val.property k)

private noncomputable def reesLiftMonomial (e₁ d₁ : ℕ) (x : wordFiltration f d₁) : Rees f :=
  coeffSubalgebra.monomial (wordFiltration f) (e₁ + d₁) x.val
    (wordFiltration_mono f (Nat.le_add_left d₁ e₁) x.property)

private theorem coe_reesLiftMonomial_mul_coeff (e₁ d₁ : ℕ) (x : wordFiltration f d₁)
    (p : Rees f) (k : ℕ) :
    ((reesLiftMonomial f e₁ d₁ x * p : Rees f) : A[X]).coeff k =
      if e₁ + d₁ ≤ k then x.val * (p : A[X]).coeff (k - (e₁ + d₁)) else 0 := by
  rw [Subalgebra.coe_mul, reesLiftMonomial, coeffSubalgebra.coe_monomial,
    ← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, Polynomial.X_pow_mul,
    coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp

private theorem monomial_mul_mem_reesWeightStep {e₁ d₁ m n : ℕ}
    (hn : e₁ + 2 * d₁ + m = n) (x : wordFiltration f d₁) (p : reesWeightStep f m) :
    reesLiftMonomial f e₁ d₁ x * p.val ∈ reesWeightStep f n := by
  subst hn
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [coe_reesLiftMonomial_mul_coeff]
    split_ifs
    · rw [p.property.1 _ (by omega), mul_zero]
    · rfl
  · rw [coe_reesLiftMonomial_mul_coeff]
    split_ifs
    · rcases le_or_gt (k - (e₁ + d₁)) m with hkm | hkm
      · exact wordFiltration_mono f (by omega)
          (mul_mem_wordFiltration f x.property (p.property.2 (k - (e₁ + d₁)) hkm))
      · rw [p.property.1 _ hkm, mul_zero]
        exact Submodule.zero_mem _
    · exact Submodule.zero_mem _

private theorem reesWeightSymbol_monomial_mul {e₁ d₁ m n : ℕ}
    (hn : e₁ + 2 * d₁ + m = n) (x : wordFiltration f d₁) (p : reesWeightStep f m) :
    reesWeightSymbol f n
      ⟨reesLiftMonomial f e₁ d₁ x * p.val, monomial_mul_mem_reesWeightStep f hn x p⟩ =
      Polynomial.monomial e₁ (DirectSum.of (GradedPiece f) d₁ (Submodule.Quotient.mk x)) *
        reesWeightSymbol f m p := by
  subst hn
  rw [reesWeightSymbol_eq_raw f m p, reesWeightRawPoly, Finset.mul_sum]
  ext e d
  rw [coeff_reesWeightSymbol, Polynomial.finsetSum_coeff, DFinsupp.finsetSum_apply]
  have hterm_zero {c : ℕ} (hc2 : 2 * c ≤ m) (hne : d ≠ d₁ + c) :
      ((Polynomial.monomial e₁ (DirectSum.of (GradedPiece f) d₁ (Submodule.Quotient.mk x)) *
        Polynomial.monomial (m - 2 * c)
          (DirectSum.of (GradedPiece f) c
            (Submodule.Quotient.mk
              ⟨(p.val : A[X]).coeff (m - c),
                coeff_mem_wordFiltration_of_weight f p.property (by omega)⟩))).coeff e) d = 0 := by
    rw [monomial_mul_monomial, associatedGraded_of_mul_of, coeff_monomial, Finsupp.single_apply]
    split_ifs
    · exact DirectSum.of_eq_of_ne (β := GradedPiece f) (d₁ + c) d _ hne
    · rfl
  split_ifs with h
  · by_cases hvalid : d₁ ≤ d ∧ 2 * (d - d₁) ≤ m
    · obtain ⟨hd₁d, hd₂_le⟩ := hvalid
      rw [Finset.sum_eq_single ⟨d - d₁, Finset.mem_range.mpr (by omega)⟩]
      · simp only [hd₂_le, ↓reduceDIte, monomial_mul_monomial,
          associatedGraded_of_mul_of, gradedMul_apply_mk]
        have he_eq : e₁ + (m - 2 * (d - d₁)) = e := by omega
        rw [he_eq, coeff_monomial_same]
        have hcast {c : ℕ} (hdc : d = d₁ + c) (hc2 : 2 * c ≤ m)
            (hmem1 : ((reesLiftMonomial f e₁ d₁ x * p.val : Rees f) : A[X]).coeff
              (e₁ + 2 * d₁ + m - d) ∈ wordFiltration f d) :
            (Submodule.Quotient.mk
              ⟨((reesLiftMonomial f e₁ d₁ x * p.val : Rees f) : A[X]).coeff
                (e₁ + 2 * d₁ + m - d), hmem1⟩ : GradedPiece f d) =
              (DirectSum.of (GradedPiece f) (d₁ + c)
                (Submodule.Quotient.mk ⟨x.val * (p.val : A[X]).coeff (m - c),
                  mul_mem_wordFiltration f x.property
                    (coeff_mem_wordFiltration_of_weight f p.property (by omega))⟩)) d := by
          subst hdc
          rw [DirectSum.of_eq_same]
          apply congrArg Submodule.Quotient.mk
          apply Subtype.ext
          dsimp only
          rw [coe_reesLiftMonomial_mul_coeff, ite_eq_left (by omega)]
          congr 2
          omega
        exact hcast (Nat.add_sub_of_le hd₁d).symm hd₂_le _
      · rintro ⟨c, hc⟩ _ hne
        dsimp only
        split_ifs with hc2
        · refine hterm_zero hc2 fun heq ↦ hne (Subtype.ext ?_)
          change c = d - d₁
          omega
        · rw [mul_zero, coeff_zero, DirectSum.zero_apply]
      · exact fun hnot ↦ absurd (Finset.mem_attach _ _) hnot
    · have hlhs0 :
          (Submodule.Quotient.mk
            ⟨((reesLiftMonomial f e₁ d₁ x * p.val : Rees f) : A[X]).coeff
              (e₁ + 2 * d₁ + m - d),
              coeff_mem_wordFiltration_of_weight f
                (monomial_mul_mem_reesWeightStep f rfl x p) (by omega)⟩ :
            GradedPiece f d) = 0 := by
        rw [gradedPiece_mk_eq_zero_iff]
        dsimp only
        rw [coe_reesLiftMonomial_mul_coeff]
        split_ifs with hle
        · rcases lt_or_ge d d₁ with hdd₁ | hd₁d
          · rw [p.property.1 _ (by omega), mul_zero]
            exact Submodule.zero_mem _
          · set j := e₁ + 2 * d₁ + m - d - (e₁ + d₁)
            have hpj_prev : (p.val : A[X]).coeff j ∈ wordFiltrationPrevious f (d - d₁) := by
              cases hdd : d - d₁ with
              | zero => omega
              | succ c =>
                rw [wordFiltrationPrevious_succ]
                exact wordFiltration_mono f (by omega) (mem_coeffSubalgebra_iff.mp p.val.property j)
            have hmul_prev := mul_mem_wordFiltrationPrevious_right f x.property hpj_prev
            rwa [Nat.add_sub_of_le hd₁d] at hmul_prev
        · exact Submodule.zero_mem _
      rw [hlhs0]
      symm
      refine Finset.sum_eq_zero fun ⟨c, hc⟩ _ ↦ ?_
      dsimp only
      split_ifs with hc2
      · exact hterm_zero hc2 (by omega)
      · rw [mul_zero, coeff_zero, DirectSum.zero_apply]
  · symm
    refine Finset.sum_eq_zero fun ⟨c, hc⟩ _ ↦ ?_
    dsimp only
    split_ifs with hc2
    · rw [monomial_mul_monomial, associatedGraded_of_mul_of, coeff_monomial, Finsupp.single_apply]
      split_ifs
      · exact DirectSum.of_eq_of_ne (β := GradedPiece f) (d₁ + c) d _ (by omega)
      · rfl
    · rw [mul_zero, coeff_zero, DirectSum.zero_apply]

private theorem reesPolyWeightProj_sum_extend {P : (AssociatedGraded f)[X]} {N K : ℕ}
    (hNK : N ≤ K) (hN : ∑ n ∈ Finset.range N, reesPolyWeightProj f n P = P) :
    ∑ n ∈ Finset.range K, reesPolyWeightProj f n P = P := by
  have hsub : ∑ n ∈ Finset.range N, reesPolyWeightProj f n P =
      ∑ n ∈ Finset.range K, reesPolyWeightProj f n P := by
    refine Finset.sum_subset (Finset.range_mono hNK) fun n _ hn ↦ ?_
    have hn' : N ≤ n := not_lt.mp (fun hlt ↦ hn (Finset.mem_range.mpr hlt))
    ext e d
    rw [coeff_reesPolyWeightProj, coeff_zero, DirectSum.zero_apply]
    split_ifs with h
    · rw [← hN, Polynomial.finsetSum_coeff, DFinsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have := Finset.mem_range.mp hm
      rw [coeff_reesPolyWeightProj, ite_eq_right (by omega)]
    · rfl
  exact hsub.symm.trans hN

private theorem reesPolyWeightProj_sum_eq (P : (AssociatedGraded f)[X]) :
    ∃ N : ℕ, ∑ n ∈ Finset.range N, reesPolyWeightProj f n P = P := by
  refine Polynomial.induction_on' P ?_ ?_
  · rintro P₁ P₂ ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, ?_⟩
    simp_rw [map_add]
    rw [Finset.sum_add_distrib, reesPolyWeightProj_sum_extend f (le_max_left N₁ N₂) hN₁,
      reesPolyWeightProj_sum_extend f (le_max_right N₁ N₂) hN₂]
  · intro e₁ x
    refine DirectSum.induction_on x (⟨0, by simp⟩) (fun d₁ y ↦ ⟨e₁ + 2 * d₁ + 1, ?_⟩) ?_
    · rw [Finset.sum_eq_single (e₁ + 2 * d₁)]
      · rw [reesPolyWeightProj_monomial_of, ite_eq_left rfl]
      · exact fun n _ hne ↦ by rw [reesPolyWeightProj_monomial_of, ite_eq_right hne.symm]
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
    · rintro x₁ x₂ ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩
      refine ⟨max N₁ N₂, ?_⟩
      rw [map_add]
      simp_rw [AddMonoidHom.map_add]
      rw [Finset.sum_add_distrib, reesPolyWeightProj_sum_extend f (le_max_left N₁ N₂) hN₁,
        reesPolyWeightProj_sum_extend f (le_max_right N₁ N₂) hN₂]

private noncomputable def reesWeightSymbolSubgroup (I : Ideal (Rees f)) (n : ℕ) :
    AddSubmonoid (AssociatedGraded f)[X] where
  carrier := {Q | ∃ p : reesWeightStep f n, (p : Rees f) ∈ I ∧ reesWeightSymbol f n p = Q}
  zero_mem' := ⟨0, I.zero_mem, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨p, hpI, rfl⟩ ⟨q, hqI, rfl⟩
    exact ⟨p + q, I.add_mem hpI hqI, map_add _ p q⟩

private theorem reesPolyWeightProj_mul_mem_symbolSubgroup (I : Ideal (Rees f))
    (m n : ℕ) (P : (AssociatedGraded f)[X]) {p : reesWeightStep f m} (hp : (p : Rees f) ∈ I) :
    reesPolyWeightProj f n (P * reesWeightSymbol f m p) ∈ reesWeightSymbolSubgroup f I n := by
  refine Polynomial.induction_on' P
    (fun P₁ P₂ h₁ h₂ ↦ by rw [add_mul, map_add]; exact add_mem h₁ h₂) fun e₁ x ↦ ?_
  refine DirectSum.induction_on x
    (by rw [Polynomial.monomial_zero_right, zero_mul, map_zero]; exact zero_mem _)
    (fun d₁ y ↦ ?_)
    (fun x₁ x₂ hx₁ hx₂ ↦ by rw [map_add, add_mul, map_add]; exact add_mem hx₁ hx₂)
  induction y using Submodule.Quotient.induction_on with
  | _ a =>
    by_cases hn : e₁ + 2 * d₁ + m = n
    · rw [← reesWeightSymbol_monomial_mul f hn a p, reesPolyWeightProj_reesWeightSymbol,
        ite_eq_left rfl]
      exact ⟨_, I.mul_mem_left _ hp, rfl⟩
    · have hzero :
          reesPolyWeightProj f n
            (Polynomial.monomial e₁ (DirectSum.of (GradedPiece f) d₁ (Submodule.Quotient.mk a)) *
              reesWeightSymbol f m p) = 0 := by
        rw [← reesWeightSymbol_monomial_mul f rfl a p, reesPolyWeightProj_reesWeightSymbol,
          ite_eq_right (Ne.symm hn)]
      rw [hzero]
      exact zero_mem _

private noncomputable def reesWeightComponentIdeal (I : Ideal (Rees f)) :
    Ideal (AssociatedGraded f)[X] where
  carrier := {P | ∀ n, reesPolyWeightProj f n P ∈ reesWeightSymbolSubgroup f I n}
  zero_mem' n := by rw [map_zero]; exact zero_mem _
  add_mem' {P Q} hP hQ n := by rw [map_add]; exact add_mem (hP n) (hQ n)
  smul_mem' C P hP n := by
    rw [smul_eq_mul]
    obtain ⟨N, hN⟩ := reesPolyWeightProj_sum_eq f P
    rw [← hN, Finset.mul_sum, map_sum]
    refine sum_mem fun m _ ↦ ?_
    obtain ⟨p, hpI, hsym⟩ := hP m
    rw [← hsym]
    exact reesPolyWeightProj_mul_mem_symbolSubgroup f I m n C hpI

private noncomputable def reesWeightIdeal (I : Ideal (Rees f)) :
    Ideal (AssociatedGraded f)[X] :=
  Ideal.span {z | ∃ (n : ℕ) (p : reesWeightStep f n), (p : Rees f) ∈ I ∧
    z = reesWeightSymbol f n p}

private theorem reesWeightIdeal_mono {I J : Ideal (Rees f)} (hIJ : I ≤ J) :
    reesWeightIdeal f I ≤ reesWeightIdeal f J :=
  Ideal.span_mono fun _ ⟨n, p, hp, hz⟩ ↦ ⟨n, p, hIJ hp, hz⟩

private theorem reesWeightIdeal_le_componentIdeal (I : Ideal (Rees f)) :
    reesWeightIdeal f I ≤ reesWeightComponentIdeal f I := by
  rw [reesWeightIdeal, Ideal.span_le]
  rintro _ ⟨m, p, hpI, rfl⟩ n
  rw [reesPolyWeightProj_reesWeightSymbol]
  split_ifs with hnm
  · subst hnm
    exact ⟨p, hpI, rfl⟩
  · exact zero_mem _

private theorem eq_of_le_of_reesWeightIdeal_le {I J : Ideal (Rees f)} (hIJ : I ≤ J)
    (h : reesWeightIdeal f J ≤ reesWeightIdeal f I) : I = J := by
  refine le_antisymm hIJ ?_
  have hsub (n : ℕ) : reesWeightSymbolSubgroup f J n ≤ reesWeightSymbolSubgroup f I n := by
    rintro _ ⟨p, hpJ, rfl⟩
    have hcomp := reesWeightIdeal_le_componentIdeal f I (h (Ideal.subset_span ⟨n, p, hpJ, rfl⟩)) n
    rwa [reesPolyWeightProj_reesWeightSymbol, ite_eq_left rfl] at hcomp
  have hdiff_sym {n : ℕ} (q p : reesWeightStep f n)
      (hsym : reesWeightSymbol f n q = reesWeightSymbol f n p) :
      reesWeightSymbol f n (q - p) = 0 := by
    have hcan : q - p + p = q := Subtype.ext (sub_add_cancel (q : Rees f) p)
    exact add_right_cancel (by rw [← map_add, hcan, hsym, zero_add])
  have hstep : ∀ (n : ℕ) (p : Rees f), p ∈ J → p ∈ reesWeightStep f n → p ∈ I := by
    intro n
    induction n with
    | zero =>
      intro p hpJ hp0
      obtain ⟨q, hqI, hsym⟩ := hsub 0 ⟨⟨p, hp0⟩, hpJ, rfl⟩
      have hqI' : (q : Rees f) ∈ I := hqI
      have hsub0 : (q : Rees f) - p = 0 :=
        reesWeightSymbol_zero_eq_zero f (hdiff_sym q ⟨p, hp0⟩ hsym)
      exact (sub_eq_zero.mp hsub0) ▸ hqI'
    | succ m ih =>
      intro p hpJ hpm
      obtain ⟨q, hqI, hsym⟩ := hsub (m + 1) ⟨⟨p, hpm⟩, hpJ, rfl⟩
      have hqI' : (q : Rees f) ∈ I := hqI
      have hprev := mem_reesWeightStep_of_symbol_succ_eq_zero f (hdiff_sym q ⟨p, hpm⟩ hsym)
      simpa only [sub_sub_cancel] using I.sub_mem hqI' (ih _ (J.sub_mem (hIJ hqI') hpJ) hprev)
  intro p hpJ
  obtain ⟨n, hn⟩ := exists_mem_reesWeightStep f p
  exact hstep n p hpJ hn

/-- **Rees Noetherian transfer**: if the associated graded ring `AssociatedGraded f` is left
Noetherian, then the Rees algebra `Rees f` is left Noetherian (with neither commutativity nor
exhaustivity hypotheses on `A` or `f`). -/
theorem isNoetherianRing_rees_of_isNoetherianRing_associatedGraded
    [IsNoetherianRing (AssociatedGraded f)] : IsNoetherianRing (Rees f) := by
  have hpoly : IsNoetherianRing (AssociatedGraded f)[X] :=
    PaperLib.Polynomial.isNoetherianRing_of_ring
  rw [isNoetherianRing_iff, ← monotone_stabilizes_iff_noetherian]
  intro c
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr (isNoetherianRing_iff.mp hpoly)
    (⟨fun m ↦ reesWeightIdeal f (c m), fun _ _ hij ↦
      reesWeightIdeal_mono f (c.monotone hij)⟩ : ℕ →o Ideal (AssociatedGraded f)[X])
  exact ⟨N, fun m hm ↦
    eq_of_le_of_reesWeightIdeal_le f (c.monotone hm) (le_of_eq (hN m hm).symm)⟩

/-- **Rees-to-graded Noetherian descent**: if the Rees algebra `Rees f` is left Noetherian, then
the associated graded ring `AssociatedGraded f` is left Noetherian. -/
theorem isNoetherianRing_associatedGraded_of_isNoetherianRing_rees
    [IsNoetherianRing (Rees f)] : IsNoetherianRing (AssociatedGraded f) :=
  isNoetherianRing_of_surjective (Rees f) (AssociatedGraded f)
    (reesSymbol f).toRingHom (reesSymbol_surjective f)

/-- **Rees Noetherian equivalence**: the Rees algebra `Rees f` is left Noetherian if and only if
the associated graded ring `AssociatedGraded f` is left Noetherian (without commutativity or
exhaustivity assumptions on `A` or `f`). -/
theorem isNoetherianRing_rees_iff :
    IsNoetherianRing (Rees f) ↔ IsNoetherianRing (AssociatedGraded f) :=
  ⟨fun _ ↦ isNoetherianRing_associatedGraded_of_isNoetherianRing_rees f,
    fun _ ↦ isNoetherianRing_rees_of_isNoetherianRing_associatedGraded f⟩

end WeightedNoetherian

end PaperLib.Algebra.wordFiltration
