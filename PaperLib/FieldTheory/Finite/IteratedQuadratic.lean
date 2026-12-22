module

public import PaperLib.Algebra.Polynomial.SelfReciprocal
public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Iterated Quadratic Extensions of $\mathbb{F}_2$ and Wiedemann's Polynomials

This module formalizes Meyn's irreducibility criterion for the Joukowsky reciprocal lift over
$\mathbb{F}_2$, Wiedemann's sequence of iterated self-reciprocal irreducible polynomials over
$\mathbb{F}_2$, the associated quadratic extension tower of finite fields of degree $2^{n+1}$ over
$\mathbb{F}_2$, Fermat-number multiplicative-order divisibility and Wiedemann's open root-order
conjecture, and the block-matrix representation over $\mathbb{F}_2$.

## Main declarations

* `Polynomial.irreducible_reverse`: reversal preserves irreducibility of polynomials with nonzero
  constant coefficient over a field.
* `Polynomial.aeval_reciprocalLift_of_ne_zero`, `Polynomial.eval_reciprocalLift_of_ne_zero`,
  `Polynomial.coeff_one_reciprocalLift_succ`,
  `Polynomial.IsSelfReciprocal.coeff_one_reciprocalLift`: Joukowsky evaluation and linear-term
  coefficient formulas for `Polynomial.reciprocalLift`.
* `Polynomial.irreducible_reciprocalLift_zmod_two_iff`: Meyn's criterion characterizing when
  `reciprocalLift Q.natDegree Q` is irreducible over `ZMod 2` via `Q.coeff 1 = 1`, illustrated by
  the cubic examples `Polynomial.irreducible_reciprocalLift_X_cube_add_X_add_one` and
  `Polynomial.not_irreducible_reciprocalLift_X_cube_add_X_sq_add_one`.
* `Polynomial.wiedemannPoly`: Wiedemann's iterated self-reciprocal polynomials over `ZMod 2`, with
  `Polynomial.natDegree_wiedemannPoly`, `Polynomial.monic_wiedemannPoly`,
  `Polynomial.coeff_zero_wiedemannPoly`, `Polynomial.coeff_one_wiedemannPoly`,
  `Polynomial.isSelfReciprocal_wiedemannPoly`, and Wiedemann's irreducibility theorem
  `Polynomial.irreducible_wiedemannPoly`.
* `FiniteField.WiedemannTower`, `FiniteField.wiedemannStepAlgHom`,
  `Polynomial.root_wiedemannPoly_pow_fermat`: the explicit quadratic extension tower and Fermat
  exponent identity `AdjoinRoot.root (wiedemannPoly n) ^ (2 ^ (2 ^ n) + 1) = 1`.
* `Polynomial.WiedemannConjectureAt`, `Polynomial.WiedemannConjecture`,
  `Polynomial.wiedemannConjectureAt_of_prime_fermat`, and unconditional proofs for $0 \le n \le 4$
  (`Polynomial.wiedemannConjectureAt_zero` through `Polynomial.wiedemannConjectureAt_four`).
* `Matrix.wiedemannSplitEquiv`, `Matrix.wiedemannMat`, `Matrix.wiedemannMatAlgHom`,
  `Matrix.isUnit_upperRightBlock_wiedemannMat_pow_iff`,
  `Matrix.isUnit_upperRightBlock_wiedemannMat_pow_of_wiedemannConjectureAt`: recursive symmetric
  block matrices over `ZMod 2`, injective field-to-matrix algebra embedding, and characterization
  of upper-right block invertibility of powers via `AdjoinRoot.root (wiedemannPoly n) ^ k ≠ 1`.

## References

* Douglas H. Wiedemann, *An iterated quadratic extension of GF(2)*, The Fibonacci Quarterly **26**
  (1988), no. 4, 290–295.
* Helmut Meyn, *On the construction of irreducible self-reciprocal polynomials over finite fields*,
  Applicable Algebra in Engineering, Communication and Computing **1** (1990), 43–53.
* Victor Gonzalez Avella, Jakub Czartowski, Dardo Goyeneche, Karol Życzkowski, *Cyclic
  measurements and simplified quantum state tomography*, arXiv:2404.18847 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Polynomial Matrix

/-! ### 1. Joukowsky Reciprocal Lift Evaluation and Meyn's Criterion over $\mathbb{F}_2$ -/

private lemma zmodTwoAlg_add_self {A : Type*} [Ring A] [Algebra (ZMod 2) A] (x : A) :
    x + x = 0 := by
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  calc x + x = algebraMap (ZMod 2) A (1 + 1) * x := by rw [map_add, map_one, add_mul, one_mul]
    _ = 0 := by rw [h11, map_zero, zero_mul]

private lemma zmodTwoAlg_neg {A : Type*} [Ring A] [Algebra (ZMod 2) A] (x : A) : -x = x :=
  (eq_neg_iff_add_eq_zero.mpr (zmodTwoAlg_add_self x)).symm

private lemma zmodTwoAlg_sub {A : Type*} [Ring A] [Algebra (ZMod 2) A] (x y : A) :
    x - y = x + y := by rw [sub_eq_add_neg, zmodTwoAlg_neg]

private lemma zmodTwoAlg_add_sq {A : Type*} [CommRing A] [Algebra (ZMod 2) A] (a b : A) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  calc (a + b) ^ 2 = a ^ 2 + (a * b + a * b) + b ^ 2 := by ring
    _ = a ^ 2 + b ^ 2 := by rw [zmodTwoAlg_add_self, add_zero]

private lemma zmodTwoAlg_add_two_pow {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (a b : A) (k : ℕ) : (a + b) ^ (2 ^ k) = a ^ (2 ^ k) + b ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, zmodTwoAlg_add_sq, ← pow_mul, ← pow_mul, ← pow_succ]

private lemma adjoinRoot_aeval_self {R : Type*} [CommRing R] (f : R[X]) :
    Polynomial.aeval (AdjoinRoot.root f) f = 0 := by
  rw [Polynomial.aeval_def]; exact AdjoinRoot.eval₂_root f

private lemma adjoinRoot_mk_eq_aeval {R : Type*} [CommRing R] (f p : R[X]) :
    AdjoinRoot.mk f p = Polynomial.aeval (AdjoinRoot.root f) p := (AdjoinRoot.aeval_eq p).symm

namespace Polynomial

section ReciprocalLiftGeneral

/-- Over any field `K`, if `f : K[X]` is irreducible with `f.coeff 0 ≠ 0`, then `f.reverse` is
irreducible. -/
theorem irreducible_reverse {K : Type*} [Field K] {f : K[X]} (hf : Irreducible f)
    (hf0 : f.coeff 0 ≠ 0) : Irreducible f.reverse := by
  have htrail : f.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr hf0)
  have hdeg : f.reverse.natDegree = f.natDegree := by
    rw [reverse_natDegree, htrail, Nat.sub_zero]
  have hrev_rev : f.reverse.reverse = f := by
    rw [Polynomial.reverse, hdeg, Polynomial.reverse, reflect_reflect]
  refine ⟨fun hu ↦ hf.not_isUnit ?_, fun a b hab ↦ ?_⟩
  · have hd0 : f.natDegree = 0 := hdeg ▸ natDegree_eq_zero_of_isUnit hu
    rw [eq_C_of_natDegree_eq_zero hd0]
    exact isUnit_C.mpr (IsUnit.mk0 _ hf0)
  · have hc0 : (a * b).coeff 0 ≠ 0 := by
      rw [← hab, coeff_zero_reverse]; exact leadingCoeff_ne_zero.mpr hf.ne_zero
    rw [mul_coeff_zero] at hc0
    have ha0 : a.coeff 0 ≠ 0 := left_ne_zero_of_mul hc0
    have hb0 : b.coeff 0 ≠ 0 := right_ne_zero_of_mul hc0
    have hmul : f = a.reverse * b.reverse := by
      rw [← hrev_rev, hab, reverse_mul_of_domain]
    rcases hf.isUnit_or_isUnit hmul with hua | hub
    · left
      have hda : a.natDegree = 0 := by
        have ht : a.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr ha0)
        have hd := natDegree_eq_zero_of_isUnit hua
        rwa [reverse_natDegree, ht, Nat.sub_zero] at hd
      rw [eq_C_of_natDegree_eq_zero hda]
      exact isUnit_C.mpr (IsUnit.mk0 _ ha0)
    · right
      have hdb : b.natDegree = 0 := by
        have ht : b.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr hb0)
        have hd := natDegree_eq_zero_of_isUnit hub
        rwa [reverse_natDegree, ht, Nat.sub_zero] at hd
      rw [eq_C_of_natDegree_eq_zero hdb]
      exact isUnit_C.mpr (IsUnit.mk0 _ hb0)

/-- Joukowsky evaluation identity: for `Q : R[X]` with `Q.natDegree ≤ m` and any nonzero `x` in an
`R`-field `L`, `aeval x (reciprocalLift m Q) = x ^ m * aeval (x + x⁻¹) Q`. -/
theorem aeval_reciprocalLift_of_ne_zero {R L : Type*} [CommRing R] [Field L] [Algebra R L]
    {m : ℕ} {Q : R[X]} (hQ : Q.natDegree ≤ m) {x : L} (hx : x ≠ 0) :
    aeval x (reciprocalLift m Q) = x ^ m * aeval (x + x⁻¹) Q := by
  rw [reciprocalLift_apply, map_sum, aeval_def,
    eval₂_eq_sum_range' (algebraMap R L) (Nat.lt_succ_of_le hQ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsq : x ^ 2 + 1 = x * (x + x⁻¹) := by
    rw [mul_add, ← sq, mul_inv_cancel₀ hx]
  simp only [map_mul, map_pow, map_add, map_one, aeval_C, aeval_X, hsq, mul_pow]
  calc algebraMap R L (Q.coeff j) * x ^ (m - j) * (x ^ j * (x + x⁻¹) ^ j)
      = (x ^ (m - j) * x ^ j) * (algebraMap R L (Q.coeff j) * (x + x⁻¹) ^ j) := by ring
    _ = x ^ m * (algebraMap R L (Q.coeff j) * (x + x⁻¹) ^ j) := by
        rw [← pow_add, Nat.sub_add_cancel hle]

/-- Field evaluation form of the Joukowsky reciprocal lift: for `Q : K[X]` with `Q.natDegree ≤ m`
and nonzero `x : K`, `(reciprocalLift m Q).eval x = x ^ m * Q.eval (x + x⁻¹)`. -/
theorem eval_reciprocalLift_of_ne_zero {K : Type*} [Field K] {m : ℕ} {Q : K[X]}
    (hQ : Q.natDegree ≤ m) {x : K} (hx : x ≠ 0) :
    (reciprocalLift m Q).eval x = x ^ m * Q.eval (x + x⁻¹) := by
  simpa only [coe_aeval_eq_eval] using aeval_reciprocalLift_of_ne_zero hQ hx

private lemma coeff_one_X_sq_add_one_pow {R : Type*} [CommRing R] (k : ℕ) :
    ((X ^ 2 + 1 : R[X]) ^ k).coeff 1 = 0 := by
  induction k with
  | zero => simp [coeff_one]
  | succ k ih =>
    have hmul : (((X ^ 2 + 1 : R[X]) ^ k) * X ^ 2).coeff 1 = 0 := by
      rw [sq, ← mul_assoc, coeff_mul_X, coeff_mul_X_zero]
    rw [pow_succ, mul_add, mul_one, coeff_add, hmul, ih, add_zero]

/-- For every `m : ℕ` and `Q : R[X]`, the linear coefficient of `reciprocalLift (m + 1) Q` equals
`Q.coeff m`. -/
@[simp, grind =]
theorem coeff_one_reciprocalLift_succ {R : Type*} [CommRing R] (m : ℕ) (Q : R[X]) :
    (reciprocalLift (m + 1) Q).coeff 1 = Q.coeff m := by
  rw [reciprocalLift_succ, coeff_add, coeff_X_mul, coeff_zero_reciprocalLift, coeff_C_mul,
    coeff_one_X_sq_add_one_pow, mul_zero, add_zero]

/-- If `Q : R[X]` is self-reciprocal of positive degree `m`, then `reciprocalLift m Q` preserves
the linear coefficient `Q.coeff 1`. -/
theorem IsSelfReciprocal.coeff_one_reciprocalLift {R : Type*} [CommRing R] {m : ℕ} {Q : R[X]}
    (hQ : Q.IsSelfReciprocal) (hdeg : Q.natDegree = m) (hm : 1 ≤ m) :
    (reciprocalLift m Q).coeff 1 = Q.coeff 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [coeff_one_reciprocalLift_succ]
  have h1 : Q.coeff 1 = Q.coeff (Q.natDegree - 1) := hQ.coeff_natDegree_sub (hdeg ▸ hm)
  rw [h1, hdeg, Nat.add_sub_cancel]

end ReciprocalLiftGeneral

section MeynCriterion

private lemma monic_of_ne_zero_zmod_two {f : (ZMod 2)[X]} (hf : f ≠ 0) : f.Monic := by
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) f.leadingCoeff with h0 | h1
  · exact absurd h0 hlc
  · rw [Monic]; exact h1

private lemma zmod_two_eq_zero_of_ne_one {c : ZMod 2} (hc : c ≠ 1) : c = 0 := by
  fin_cases c <;> first | rfl | exact absurd rfl hc

private lemma finrank_adjoinRoot_zmod_two {f : (ZMod 2)[X]} (hf : f ≠ 0) :
    Module.finrank (ZMod 2) (AdjoinRoot f) = f.natDegree := by
  rw [(AdjoinRoot.powerBasis hf).finrank, AdjoinRoot.powerBasis_dim]

private lemma trace_sq_zmod_two {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F] (x : F) :
    Algebra.trace (ZMod 2) F (x ^ 2) = Algebra.trace (ZMod 2) F x := by
  let _ : Fintype F := Fintype.ofFinite F
  apply (algebraMap (ZMod 2) F).injective
  rw [FiniteField.algebraMap_trace_eq_sum_pow, FiniteField.algebraMap_trace_eq_sum_pow]
  have hcardK : Nat.card (ZMod 2) = 2 := by simp
  rw [hcardK]
  set d := Module.finrank (ZMod 2) F
  have hcardF : Fintype.card F = 2 ^ d := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F), hcardK]
  have hpowF : x ^ (2 ^ d) = x := by rw [← hcardF]; exact FiniteField.pow_card x
  have hconv : ∑ i ∈ Finset.range d, (x ^ 2) ^ (2 ^ i) = ∑ i ∈ Finset.range d, x ^ (2 ^ (i + 1)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, ← pow_succ']
  rw [hconv]
  have h1 := Finset.sum_range_succ (fun i ↦ x ^ (2 ^ i)) d
  have h2 := Finset.sum_range_succ' (fun i ↦ x ^ (2 ^ i)) d
  have h20 : x ^ (2 ^ 0) = x := by simp
  rw [hpowF] at h1
  rw [h20] at h2
  exact add_right_cancel (h2.symm.trans h1)

private lemma trace_inv_sq_adjoinRoot_zmod_two {Q : (ZMod 2)[X]} [Fact (Irreducible Q)]
    (hm : 1 ≤ Q.natDegree) (hQ0 : Q.coeff 0 = 1) :
    Algebra.trace (ZMod 2) (AdjoinRoot Q) ((AdjoinRoot.root Q)⁻¹ ^ 2) = Q.coeff 1 := by
  have hQ_irr : Irreducible Q := Fact.out
  have hQ_mon : Q.Monic := monic_of_ne_zero_zmod_two hQ_irr.ne_zero
  have : Module.Finite (ZMod 2) (AdjoinRoot Q) := hQ_mon.finite_adjoinRoot
  have : Finite (AdjoinRoot Q) := Module.finite_of_finite (ZMod 2)
  set K := AdjoinRoot Q
  set r : K := AdjoinRoot.root Q
  have hr0 : r ≠ 0 := by
    intro h0
    have hae : aeval r Q = 0 := adjoinRoot_aeval_self Q
    rw [h0, aeval_def, eval₂_at_zero, hQ0, map_one] at hae
    exact one_ne_zero hae
  rw [trace_sq_zmod_two]
  have hQ0_ne : Q.coeff 0 ≠ 0 := by rw [hQ0]; exact one_ne_zero
  have hrev_irr : Irreducible Q.reverse := irreducible_reverse hQ_irr hQ0_ne
  have hrev_mon : Q.reverse.Monic := monic_of_ne_zero_zmod_two hrev_irr.ne_zero
  have htrail : Q.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr hQ0_ne)
  have hrev_deg : Q.reverse.natDegree = Q.natDegree := by
    rw [reverse_natDegree, htrail, Nat.sub_zero]
  have hrev_aeval : aeval r⁻¹ Q.reverse = 0 := by
    rw [aeval_def, eval₂_inv_reverse_eq_zero_iff Q (algebraMap (ZMod 2) K) hr0, ← aeval_def]
    exact adjoinRoot_aeval_self Q
  have hmin : minpoly (ZMod 2) r⁻¹ = Q.reverse :=
    (minpoly.eq_of_irreducible_of_monic hrev_irr hrev_aeval hrev_mon).symm
  let E : IntermediateField (ZMod 2) K := IntermediateField.adjoin (ZMod 2) {r⁻¹}
  have hfinK : Module.finrank (ZMod 2) K = Q.natDegree := finrank_adjoinRoot_zmod_two hQ_irr.ne_zero
  have hfinE : Module.finrank (ZMod 2) E = Q.natDegree := by
    rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite (ZMod 2) r⁻¹), hmin, hrev_deg]
  have hmul := Module.finrank_mul_finrank (ZMod 2) E K
  rw [hfinE, hfinK] at hmul
  have hrel : Module.finrank E K = 1 :=
    mul_left_cancel₀ (by omega : Q.natDegree ≠ 0) (hmul.trans (mul_one _).symm)
  rw [trace_eq_finrank_mul_minpoly_nextCoeff (K := ZMod 2) (L := K) r⁻¹]
  change (Module.finrank E K : ZMod 2) * -(minpoly (ZMod 2) r⁻¹).nextCoeff = Q.coeff 1
  rw [hrel, Nat.cast_one, one_mul, zmodTwoAlg_neg, hmin,
    nextCoeff_of_natDegree_pos (by omega : 0 < Q.reverse.natDegree), hrev_deg, coeff_reverse,
    revAt_le (Nat.sub_le _ _)]
  congr 1
  omega

private lemma exists_quad_root_of_deg_lt {Q g : (ZMod 2)[X]} [Fact (Irreducible Q)]
    [Fact (Irreducible g)] (hdeg_lt : g.natDegree < 2 * Q.natDegree)
    (φ : AdjoinRoot Q →ₐ[ZMod 2] AdjoinRoot g)
    (hφ_root : φ (AdjoinRoot.root Q) = AdjoinRoot.root g + (AdjoinRoot.root g)⁻¹)
    (hquadβ : AdjoinRoot.root g ^ 2 +
      (AdjoinRoot.root g + (AdjoinRoot.root g)⁻¹) * AdjoinRoot.root g + 1 = 0) :
    ∃ γ : AdjoinRoot Q, γ ^ 2 + AdjoinRoot.root Q * γ + 1 = 0 := by
  have hQ_irr : Irreducible Q := Fact.out
  have hg_irr : Irreducible g := Fact.out
  let _ : Module.Finite (ZMod 2) (AdjoinRoot Q) :=
    (monic_of_ne_zero_zmod_two hQ_irr.ne_zero).finite_adjoinRoot
  let _ : Finite (AdjoinRoot Q) := Module.finite_of_finite (ZMod 2)
  let _ : Module.Finite (ZMod 2) (AdjoinRoot g) :=
    (monic_of_ne_zero_zmod_two hg_irr.ne_zero).finite_adjoinRoot
  let _ : Finite (AdjoinRoot g) := Module.finite_of_finite (ZMod 2)
  set L := AdjoinRoot g
  set β : L := AdjoinRoot.root g
  set α : L := β + β⁻¹
  let algKL : Algebra (AdjoinRoot Q) L := φ.toRingHom.toAlgebra
  let _ : IsScalarTower (ZMod 2) (AdjoinRoot Q) L :=
    IsScalarTower.of_algebraMap_eq fun z ↦ (φ.commutes z).symm
  have hβ2 : β * β = α * β + 1 := by
    calc β * β = β ^ 2 + ((α * β + 1) + (α * β + 1)) := by
          rw [← sq, zmodTwoAlg_add_self, add_zero]
      _ = (β ^ 2 + α * β + 1) + (α * β + 1) := by ring
      _ = α * β + 1 := by rw [hquadβ, zero_add]
  have hpow : ∀ k : ℕ, β ^ k ∈ Submodule.span (AdjoinRoot Q) ({1, β} : Set L) := by
    intro k
    induction k with
    | zero => rw [pow_zero]; exact Submodule.subset_span (Set.mem_insert 1 {β})
    | succ k ihk =>
      rw [pow_succ]
      rcases Submodule.mem_span_pair.mp ihk with ⟨a, b, hab⟩
      rw [← hab, add_mul]
      have h1 : a • (1 : L) * β = a • β := by rw [smul_mul_assoc, one_mul]
      have h2 : b • β * β = (b * AdjoinRoot.root Q) • β + b • (1 : L) := by
        change φ b * β * β = φ (b * AdjoinRoot.root Q) * β + φ b * 1
        rw [mul_assoc, hβ2, mul_add, mul_one, map_mul, hφ_root, mul_assoc]
      rw [h1, h2]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem 1 rfl)))
        (Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem 1 rfl)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert 1 {β}))))
  have hall : ∀ x : L, x ∈ Submodule.span (AdjoinRoot Q) ({1, β} : Set L) := by
    intro x
    induction x using AdjoinRoot.induction_on with
    | ih p =>
      rw [adjoinRoot_mk_eq_aeval]
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
      | monomial n c =>
        rw [aeval_monomial, ← Algebra.smul_def]
        have hmem := Submodule.smul_mem (Submodule.span (AdjoinRoot Q) ({1, β} : Set L))
          (algebraMap (ZMod 2) (AdjoinRoot Q) c) (hpow n)
        rwa [IsScalarTower.algebraMap_smul (AdjoinRoot Q) c (β ^ n)] at hmem
  have hspan : Submodule.span (AdjoinRoot Q) ({1, β} : Set L) = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ hall x
  have hfin_le : Module.finrank (AdjoinRoot Q) L ≤ 2 := by
    calc Module.finrank (AdjoinRoot Q) L
        = Module.finrank (AdjoinRoot Q) (⊤ : Submodule (AdjoinRoot Q) L) :=
          (finrank_top _ _).symm
      _ = Module.finrank (AdjoinRoot Q) (Submodule.span (AdjoinRoot Q) ({1, β} : Set L)) := by
          rw [hspan]
      _ ≤ ({1, β} : Finset L).card := by simpa using finrank_span_le_card ({1, β} : Set L)
      _ ≤ 2 := Finset.card_insert_le 1 {β}
  have hmul_fin := Module.finrank_mul_finrank (ZMod 2) (AdjoinRoot Q) L
  rw [finrank_adjoinRoot_zmod_two hQ_irr.ne_zero,
    finrank_adjoinRoot_zmod_two hg_irr.ne_zero] at hmul_fin
  have hpos_rel : 0 < Module.finrank (AdjoinRoot Q) L := Module.finrank_pos
  have hrel1 : Module.finrank (AdjoinRoot Q) L = 1 := by nlinarith
  let _ : Fintype (AdjoinRoot Q) := Fintype.ofFinite (AdjoinRoot Q)
  let _ : Fintype L := Fintype.ofFinite L
  have hcard_eq : Fintype.card (AdjoinRoot Q) = Fintype.card L := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := ZMod 2) (V := AdjoinRoot Q),
      Module.natCard_eq_pow_finrank (K := ZMod 2) (V := L),
      finrank_adjoinRoot_zmod_two hQ_irr.ne_zero, finrank_adjoinRoot_zmod_two hg_irr.ne_zero]
    congr 1; nlinarith
  have hsurj : Function.Surjective φ :=
    ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨φ.injective, hcard_eq⟩).2
  obtain ⟨γ, hγ⟩ := hsurj β
  refine ⟨γ, φ.injective ?_⟩
  change φ (γ ^ 2 + AdjoinRoot.root Q * γ + 1) = φ 0
  rw [map_add, map_add, map_pow, map_mul, map_one, map_zero, hγ, hφ_root]
  exact hquadβ

/-- **Meyn's irreducibility criterion over $\mathbb{F}_2$** (Meyn 1990, Lemma 3 / Theorem 1):
for an irreducible polynomial `Q : (ZMod 2)[X]` of degree `Q.natDegree ≥ 1` with `Q.coeff 0 = 1`,
its Joukowsky reciprocal lift `reciprocalLift Q.natDegree Q` of degree `2 * Q.natDegree` is
irreducible over `ZMod 2` if and only if `Q.coeff 1 = 1`. -/
theorem irreducible_reciprocalLift_zmod_two_iff {Q : (ZMod 2)[X]} (hQ : Irreducible Q)
    (hm : 1 ≤ Q.natDegree) (hQ0 : Q.coeff 0 = 1) :
    Irreducible (reciprocalLift Q.natDegree Q) ↔ Q.coeff 1 = 1 := by
  have : Fact (Irreducible Q) := ⟨hQ⟩
  have hQ_mon : Q.Monic := monic_of_ne_zero_zmod_two hQ.ne_zero
  set m := Q.natDegree
  set P := reciprocalLift m Q
  have hP_deg : P.natDegree = 2 * m := natDegree_reciprocalLift rfl
  have hP_mon : P.Monic := monic_reciprocalLift hQ_mon rfl
  have hP0 : P.coeff 0 = 1 := by rw [coeff_zero_reciprocalLift_eq_leadingCoeff rfl, hQ_mon]
  let _ : Module.Finite (ZMod 2) (AdjoinRoot Q) := hQ_mon.finite_adjoinRoot
  let _ : Finite (AdjoinRoot Q) := Module.finite_of_finite (ZMod 2)
  have hr0 : (AdjoinRoot.root Q : AdjoinRoot Q) ≠ 0 := by
    intro h0
    have hae : aeval (AdjoinRoot.root Q) Q = 0 := adjoinRoot_aeval_self Q
    rw [h0, aeval_def, eval₂_at_zero, hQ0, map_one] at hae
    exact one_ne_zero hae
  constructor
  · intro hP_irr
    by_contra hc1
    have hc0 : Q.coeff 1 = 0 := zmod_two_eq_zero_of_ne_one hc1
    have htr : Algebra.trace (ZMod 2) (AdjoinRoot Q) ((AdjoinRoot.root Q)⁻¹ ^ 2) = 0 := by
      rw [trace_inv_sq_adjoinRoot_zmod_two hm hQ0, hc0]
    obtain ⟨y, hy⟩ :=
      (FiniteField.trace_eq_zero_iff_exists_pow_natCard_sub
        (K := ZMod 2) (L := AdjoinRoot Q) ((AdjoinRoot.root Q)⁻¹ ^ 2)).mp htr
    have hcard2 : Nat.card (ZMod 2) = 2 := by simp
    rw [hcard2, zmodTwoAlg_sub] at hy
    set r : AdjoinRoot Q := AdjoinRoot.root Q
    set γ : AdjoinRoot Q := y * r
    have hquad : γ ^ 2 + r * γ + 1 = 0 := by
      have hmul := congr_arg (· * r ^ 2) hy
      have hr2 : r⁻¹ ^ 2 * r ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hr0, one_pow]
      rw [add_mul, hr2] at hmul
      calc γ ^ 2 + r * γ + 1
          = (y ^ 2 * r ^ 2 + y * r ^ 2) + 1 := by simp only [γ]; ring
        _ = 1 + 1 := by rw [hmul]
        _ = 0 := zmodTwoAlg_add_self 1
    have hγ0 : γ ≠ 0 := by
      intro h0; rw [h0, zero_pow two_ne_zero, mul_zero, zero_add, zero_add] at hquad
      exact one_ne_zero hquad
    have hsum : γ + γ⁻¹ = r := by
      apply mul_right_cancel₀ hγ0
      rw [add_mul, inv_mul_cancel₀ hγ0]
      have hchar : γ ^ 2 + 1 = r * γ := by
        calc γ ^ 2 + 1 = (γ ^ 2 + 1) + (r * γ + r * γ) := by
              rw [zmodTwoAlg_add_self, add_zero]
          _ = (γ ^ 2 + r * γ + 1) + r * γ := by ring
          _ = r * γ := by rw [hquad, zero_add]
      simpa only [sq] using hchar
    have haeP : aeval γ P = 0 := by
      rw [aeval_reciprocalLift_of_ne_zero le_rfl hγ0, hsum, adjoinRoot_aeval_self, mul_zero]
    have hdvd : minpoly (ZMod 2) γ ∣ P := minpoly.dvd (ZMod 2) γ haeP
    have hmin_int : IsIntegral (ZMod 2) γ := IsIntegral.of_finite (ZMod 2) γ
    have hmin_irr : Irreducible (minpoly (ZMod 2) γ) := minpoly.irreducible hmin_int
    obtain ⟨u, hu⟩ := hmin_irr.associated_of_dvd hP_irr hdvd
    have hdeg_eq : (minpoly (ZMod 2) γ).natDegree = 2 * m := by
      have hu_deg : (u : (ZMod 2)[X]).natDegree = 0 := natDegree_eq_zero_of_isUnit u.isUnit
      have hmul_deg := natDegree_mul hmin_irr.ne_zero u.ne_zero
      rw [hu, hu_deg, add_zero, hP_deg] at hmul_deg
      exact hmul_deg.symm
    have hdeg_le : (minpoly (ZMod 2) γ).natDegree ≤ m := by
      let Eγ : IntermediateField (ZMod 2) (AdjoinRoot Q) :=
        IntermediateField.adjoin (ZMod 2) {γ}
      have hmulγ := Module.finrank_mul_finrank (ZMod 2) Eγ (AdjoinRoot Q)
      rw [IntermediateField.adjoin.finrank hmin_int,
        finrank_adjoinRoot_zmod_two hQ.ne_zero] at hmulγ
      have hposγ : 0 < Module.finrank Eγ (AdjoinRoot Q) := Module.finrank_pos
      nlinarith
    omega
  · intro hc1
    have hP_not_unit : ¬ IsUnit P := by
      intro hu; have hd := natDegree_eq_zero_of_isUnit hu; omega
    obtain ⟨g, hg_irr, hg_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hP_not_unit hP_mon.ne_zero
    have : Fact (Irreducible g) := ⟨hg_irr⟩
    set L := AdjoinRoot g
    set β : L := AdjoinRoot.root g
    have haeP : aeval β P = 0 := by
      obtain ⟨q, hq⟩ := hg_dvd
      rw [hq, map_mul, adjoinRoot_aeval_self, zero_mul]
    have hβ0 : β ≠ 0 := by
      intro h0
      rw [h0, aeval_def, eval₂_at_zero, hP0, map_one] at haeP
      exact one_ne_zero haeP
    set α : L := β + β⁻¹
    have haeQ : aeval α Q = 0 := by
      rw [aeval_reciprocalLift_of_ne_zero le_rfl hβ0] at haeP
      exact (mul_eq_zero.mp haeP).resolve_left (pow_ne_zero m hβ0)
    set φ : AdjoinRoot Q →ₐ[ZMod 2] L := AdjoinRoot.liftAlgHom Q (Algebra.ofId (ZMod 2) L) α haeQ
    have hφ_root : φ (AdjoinRoot.root Q) = α := AdjoinRoot.liftAlgHom_root Q _ α haeQ
    have hquadβ : β ^ 2 + α * β + 1 = 0 := by
      calc β ^ 2 + (β + β⁻¹) * β + 1
          = (β ^ 2 + β ^ 2) + (β⁻¹ * β + 1) := by ring
        _ = 0 := by rw [inv_mul_cancel₀ hβ0, zmodTwoAlg_add_self, zmodTwoAlg_add_self, add_zero]
    by_cases hdeg_lt : g.natDegree < 2 * m
    · exfalso
      obtain ⟨γ, hquadγ⟩ := exists_quad_root_of_deg_lt hdeg_lt φ hφ_root hquadβ
      set r : AdjoinRoot Q := AdjoinRoot.root Q
      set u : AdjoinRoot Q := γ * r⁻¹
      have hu : u ^ 2 - u = r⁻¹ ^ 2 := by
        rw [zmodTwoAlg_sub]
        have hr1 : r * r⁻¹ = 1 := mul_inv_cancel₀ hr0
        have hqr : γ ^ 2 + r * γ = 1 := by
          calc γ ^ 2 + r * γ = (γ ^ 2 + r * γ + 1) + 1 := by
                rw [add_assoc, zmodTwoAlg_add_self, add_zero]
            _ = 1 := by rw [hquadγ, zero_add]
        calc (γ * r⁻¹) ^ 2 + γ * r⁻¹
            = γ ^ 2 * r⁻¹ ^ 2 + γ * 1 * r⁻¹ := by ring
          _ = γ ^ 2 * r⁻¹ ^ 2 + γ * (r * r⁻¹) * r⁻¹ := by rw [hr1]
          _ = (γ ^ 2 + r * γ) * r⁻¹ ^ 2 := by ring
          _ = r⁻¹ ^ 2 := by rw [hqr, one_mul]
      have htr0 : Algebra.trace (ZMod 2) (AdjoinRoot Q) (r⁻¹ ^ 2) = 0 := by
        have hcard2 : Nat.card (ZMod 2) = 2 := by simp
        exact (FiniteField.trace_eq_zero_iff_exists_pow_natCard_sub
          (K := ZMod 2) (L := AdjoinRoot Q) (r⁻¹ ^ 2)).mpr ⟨u, by rwa [hcard2]⟩
      rw [trace_inv_sq_adjoinRoot_zmod_two hm hQ0, hc1] at htr0
      exact one_ne_zero htr0
    · obtain ⟨q, hq⟩ := hg_dvd
      have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hP_mon.ne_zero)
      have hdeg_add : P.natDegree = g.natDegree + q.natDegree := by
        rw [hq, natDegree_mul hg_irr.ne_zero hq0]
      have hq_deg : q.natDegree = 0 := by omega
      have hq_mon : q.Monic := monic_of_ne_zero_zmod_two hq0
      have hq_eq1 : q = 1 := by
        rw [eq_C_of_natDegree_eq_zero hq_deg]
        have hc : q.coeff 0 = 1 := by rw [← hq_deg]; exact hq_mon
        rw [hc, C_1]
      rw [hq, hq_eq1, mul_one]
      exact hg_irr

private lemma irreducible_cubic_zmod_two {f : (ZMod 2)[X]} (hd : f.natDegree = 3)
    (he0 : f.eval 0 ≠ 0) (he1 : f.eval 1 ≠ 0) : Irreducible f := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hd
  refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hf0)
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hf0)
  have hsum : a.natDegree + b.natDegree = 3 := by rw [← natDegree_mul ha0 hb0, ← hab, hd]
  by_cases ha_deg : a.natDegree = 0
  · left
    rw [eq_C_of_natDegree_eq_zero ha_deg]
    exact isUnit_C.mpr (IsUnit.mk0 _ (by rwa [eq_C_of_natDegree_eq_zero ha_deg, C_ne_zero] at ha0))
  · by_cases hb_deg : b.natDegree = 0
    · right
      rw [eq_C_of_natDegree_eq_zero hb_deg]
      exact isUnit_C.mpr
        (IsUnit.mk0 _ (by rwa [eq_C_of_natDegree_eq_zero hb_deg, C_ne_zero] at hb0))
    · exfalso
      have hlin : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
      have hno_root : ∀ g : (ZMod 2)[X], g ∣ f → g.natDegree = 1 → False := by
        intro g hgf hg1
        have hg0 : g ≠ 0 := by rintro rfl; simp at hg1
        have hg_mon : g.Monic := monic_of_ne_zero_zmod_two hg0
        have hform : g = X + C (g.coeff 0) := by
          ext k
          rcases k with _ | _ | k
          · simp
          · have hlc : g.coeff 1 = 1 := by rw [← hg1]; exact hg_mon
            simp [hlc]
          · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_add,
              coeff_eq_zero_of_natDegree_lt (natDegree_X_le.trans_lt (by omega)),
              coeff_C_of_ne_zero (by omega), add_zero]
        have hr : g.eval (g.coeff 0) = 0 := by
          have hev : (X + C (g.coeff 0)).eval (g.coeff 0) = 0 := by
            rw [eval_add, eval_X, eval_C, zmodTwoAlg_add_self]
          rwa [← hform] at hev
        obtain ⟨r, rfl⟩ := hgf
        have hfr : (g * r).eval (g.coeff 0) = 0 := by rw [eval_mul, hr, zero_mul]
        revert he0 he1 hfr
        generalize g.coeff 0 = c
        intro he0 he1 hfr
        fin_cases c
        · exact he0 hfr
        · exact he1 hfr
      rcases hlin with ha1 | hb1
      · exact hno_root a ⟨b, hab⟩ ha1
      · exact hno_root b ⟨a, hab.trans (mul_comm a b)⟩ hb1

/-- Example illustrating Meyn's criterion: `X ^ 3 + X + 1 : (ZMod 2)[X]` is irreducible with
`coeff 1 = 1`, so its degree-`6` Joukowsky reciprocal lift `X ^ 6 + X ^ 3 + 1` is irreducible
over `ZMod 2`. -/
theorem irreducible_reciprocalLift_X_cube_add_X_add_one :
    Irreducible (reciprocalLift 3 (X ^ 3 + X + 1 : (ZMod 2)[X])) := by
  set Q : (ZMod 2)[X] := X ^ 3 + X + 1
  have hd : Q.natDegree = 3 := by dsimp only [Q]; compute_degree!
  have hQ : Irreducible Q := irreducible_cubic_zmod_two hd (by simp [Q])
    (by dsimp only [Q]; rw [eval_add, eval_add, eval_pow, eval_X, eval_one]; decide)
  have hc0 : Q.coeff 0 = 1 := by simp [Q]
  have hc1 : Q.coeff 1 = 1 := by simp [Q, coeff_one]
  change Irreducible (reciprocalLift 3 Q)
  rw [← hd]
  exact (irreducible_reciprocalLift_zmod_two_iff hQ (by omega) hc0).mpr hc1

/-- Example illustrating the necessity of `coeff 1 = 1` in Meyn's criterion:
`X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]` is irreducible with `coeff 0 = 1` and `coeff 1 = 0`, so its
degree-`6` Joukowsky reciprocal lift is reducible over `ZMod 2`. -/
theorem not_irreducible_reciprocalLift_X_cube_add_X_sq_add_one :
    ¬ Irreducible (reciprocalLift 3 (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X])) := by
  set Q : (ZMod 2)[X] := X ^ 3 + X ^ 2 + 1
  have hd : Q.natDegree = 3 := by dsimp only [Q]; compute_degree!
  have hQ : Irreducible Q := irreducible_cubic_zmod_two hd (by simp [Q])
    (by dsimp only [Q]; rw [eval_add, eval_add, eval_pow, eval_pow, eval_X, eval_one]; decide)
  have hc0 : Q.coeff 0 = 1 := by simp [Q]
  have hc1 : Q.coeff 1 = 0 := by simp [Q, coeff_one]
  change ¬ Irreducible (reciprocalLift 3 Q)
  rw [← hd, irreducible_reciprocalLift_zmod_two_iff hQ (by omega) hc0, hc1]
  exact zero_ne_one

end MeynCriterion

/-! ### 2. Wiedemann's Iterated Self-Reciprocal Polynomials and Irreducibility -/

section WiedemannPoly

/-- **Wiedemann's iterated self-reciprocal polynomial sequence** over `ZMod 2` (Wiedemann 1988):
`wiedemannPoly 0 = X ^ 2 + X + 1`, and `wiedemannPoly (n + 1)` is the Joukowsky reciprocal lift
`reciprocalLift (2 ^ (n + 1)) (wiedemannPoly n)` of degree `2 ^ (n + 2)`. -/
noncomputable def wiedemannPoly : ℕ → (ZMod 2)[X]
  | 0 => X ^ 2 + X + 1
  | n + 1 => reciprocalLift (2 ^ (n + 1)) (wiedemannPoly n)

/-- Base case `n = 0` of `Polynomial.wiedemannPoly`. -/
@[simp, grind =]
theorem wiedemannPoly_zero : wiedemannPoly 0 = X ^ 2 + X + 1 := by rfl

/-- Step recurrence for `Polynomial.wiedemannPoly` via `Polynomial.reciprocalLift`. -/
@[simp, grind =]
theorem wiedemannPoly_succ (n : ℕ) :
    wiedemannPoly (n + 1) = reciprocalLift (2 ^ (n + 1)) (wiedemannPoly n) := by rfl

/-- Explicit expansion of `wiedemannPoly 1`: the fifth cyclotomic polynomial
`X ^ 4 + X ^ 3 + X ^ 2 + X + 1` over `ZMod 2`. -/
theorem wiedemannPoly_one : wiedemannPoly 1 = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
  rw [wiedemannPoly_succ, pow_one, wiedemannPoly_zero, reciprocalLift_two]
  have hc2 : (X ^ 2 + X + 1 : (ZMod 2)[X]).coeff 2 = 1 := by simp [coeff_one, coeff_X]
  have hc1 : (X ^ 2 + X + 1 : (ZMod 2)[X]).coeff 1 = 1 := by simp [coeff_one]
  have hc0 : (X ^ 2 + X + 1 : (ZMod 2)[X]).coeff 0 = 1 := by simp
  have h2 : (1 + 2 * 1 : ZMod 2) = 1 := by decide
  rw [hc2, hc1, hc0, h2, C_1]
  ring

/-- Explicit expansion of `wiedemannPoly 2` of degree `8` over `ZMod 2`. -/
theorem wiedemannPoly_two :
    wiedemannPoly 2 = X ^ 8 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 2 + X + 1 := by
  rw [wiedemannPoly_succ, show 2 ^ (1 + 1) = 4 by rfl, wiedemannPoly_one, reciprocalLift_succ 3,
    reciprocalLift_three]
  set Q : (ZMod 2)[X] := X ^ 4 + X ^ 3 + X ^ 2 + X + 1
  have hc4 : Q.coeff 4 = 1 := by simp [Q, coeff_one, coeff_X]
  have hc3 : Q.coeff 3 = 1 := by simp [Q, coeff_one, coeff_X]
  have hc2 : Q.coeff 2 = 1 := by simp [Q, coeff_one, coeff_X]
  have hc1 : Q.coeff 1 = 1 := by simp [Q, coeff_one]
  have hc0 : Q.coeff 0 = 1 := by simp [Q]
  have h3 : (1 + 3 * 1 : ZMod 2) = 0 := by decide
  have h2 : (1 + 2 * 1 : ZMod 2) = 1 := by decide
  rw [hc4, hc3, hc2, hc1, hc0, h3, h2, C_0, C_1]
  have hpow4 : ((X ^ 2 + 1 : (ZMod 2)[X]) ^ 4) = X ^ 8 + 1 := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, zmodTwoAlg_add_two_pow, ← pow_mul, one_pow,
      show 2 * 2 ^ 2 = 8 by norm_num]
  rw [hpow4]; ring

/-- For every `n : ℕ`, `(wiedemannPoly n).natDegree = 2 ^ (n + 1)`. -/
@[simp, grind =]
theorem natDegree_wiedemannPoly (n : ℕ) : (wiedemannPoly n).natDegree = 2 ^ (n + 1) := by
  induction n with
  | zero => rw [wiedemannPoly_zero]; compute_degree!
  | succ n ih => rw [wiedemannPoly_succ, natDegree_reciprocalLift ih]; ring

/-- For every `n : ℕ`, `wiedemannPoly n` is monic. -/
theorem monic_wiedemannPoly (n : ℕ) : (wiedemannPoly n).Monic := by
  induction n with
  | zero =>
    rw [wiedemannPoly_zero]
    exact monic_of_ne_zero_zmod_two (by intro h; have := congr_arg (eval 0) h; simp at this)
  | succ n ih =>
    rw [wiedemannPoly_succ]
    exact monic_reciprocalLift ih (natDegree_wiedemannPoly n)

/-- For every `n : ℕ`, `wiedemannPoly n ≠ 0`. -/
theorem wiedemannPoly_ne_zero (n : ℕ) : wiedemannPoly n ≠ 0 :=
  (monic_wiedemannPoly n).ne_zero

/-- For every `n : ℕ`, `(wiedemannPoly n).coeff 0 = 1`. -/
@[simp, grind =]
theorem coeff_zero_wiedemannPoly (n : ℕ) : (wiedemannPoly n).coeff 0 = 1 := by
  induction n with
  | zero => simp [wiedemannPoly_zero]
  | succ n _ =>
    rw [wiedemannPoly_succ, coeff_zero_reciprocalLift_eq_leadingCoeff (natDegree_wiedemannPoly n),
      monic_wiedemannPoly n]

/-- For every `n : ℕ`, `wiedemannPoly n` is self-reciprocal (`Polynomial.IsSelfReciprocal`). -/
theorem isSelfReciprocal_wiedemannPoly (n : ℕ) : (wiedemannPoly n).IsSelfReciprocal := by
  induction n with
  | zero =>
    have h1 : wiedemannPoly 0 = reciprocalLift 1 (X + 1) := by
      rw [wiedemannPoly_zero, reciprocalLift_one]; simp [coeff_one]
    rw [h1]
    exact isSelfReciprocal_reciprocalLift (by rw [← C_1, natDegree_X_add_C])
  | succ n _ =>
    rw [wiedemannPoly_succ]
    exact isSelfReciprocal_reciprocalLift (natDegree_wiedemannPoly n)

/-- For every `n : ℕ`, `(wiedemannPoly n).coeff 1 = 1`. -/
@[simp, grind =]
theorem coeff_one_wiedemannPoly (n : ℕ) : (wiedemannPoly n).coeff 1 = 1 := by
  induction n with
  | zero => simp [wiedemannPoly_zero, coeff_one]
  | succ n ih =>
    rw [wiedemannPoly_succ,
      (isSelfReciprocal_wiedemannPoly n).coeff_one_reciprocalLift (natDegree_wiedemannPoly n)
        (Nat.one_le_two_pow), ih]

/-- For every `n : ℕ`, the next-to-leading coefficient `(wiedemannPoly n).coeff (2 ^ (n + 1) - 1)`
equals `1`. -/
theorem coeff_pred_natDegree_wiedemannPoly (n : ℕ) :
    (wiedemannPoly n).coeff (2 ^ (n + 1) - 1) = 1 := by
  have h1 : 1 ≤ (wiedemannPoly n).natDegree := by
    rw [natDegree_wiedemannPoly]; exact Nat.one_le_two_pow
  have hsr := (isSelfReciprocal_wiedemannPoly n).coeff_natDegree_sub h1
  rw [natDegree_wiedemannPoly, coeff_one_wiedemannPoly] at hsr
  exact hsr.symm

/-- For every `n : ℕ`, `(wiedemannPoly n).eval 0 = 1`. -/
@[simp, grind =]
theorem eval_zero_wiedemannPoly (n : ℕ) : (wiedemannPoly n).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_wiedemannPoly]

/-- For every `n : ℕ`, `(wiedemannPoly n).eval 1 = 1`. -/
@[simp, grind =]
theorem eval_one_wiedemannPoly (n : ℕ) : (wiedemannPoly n).eval 1 = 1 := by
  cases n with
  | zero => rw [wiedemannPoly_zero, eval_add, eval_add, eval_pow, eval_X, eval_one]; decide
  | succ n =>
    rw [wiedemannPoly_succ,
      eval_reciprocalLift_of_ne_zero (natDegree_wiedemannPoly n).le one_ne_zero,
      inv_one, zmodTwoAlg_add_self, one_pow, one_mul, eval_zero_wiedemannPoly]

/-- **Wiedemann's irreducibility theorem** (Wiedemann 1988, Theorem 1; Meyn 1990, Theorem 4):
for every `n : ℕ`, `wiedemannPoly n` is irreducible in `(ZMod 2)[X]`. -/
theorem irreducible_wiedemannPoly (n : ℕ) : Irreducible (wiedemannPoly n) := by
  induction n with
  | zero =>
    have hd : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by rw [← C_1, natDegree_X_add_C]
    have h1 : wiedemannPoly 0 = reciprocalLift (X + 1 : (ZMod 2)[X]).natDegree (X + 1) := by
      rw [hd, wiedemannPoly_zero, reciprocalLift_one]; simp [coeff_one]
    have hX1_irr : Irreducible (X + 1 : (ZMod 2)[X]) := by
      have hsub : (X + 1 : (ZMod 2)[X]) = X - C 1 := by rw [zmodTwoAlg_sub, C_1]
      rw [hsub]; exact irreducible_X_sub_C 1
    rw [h1, irreducible_reciprocalLift_zmod_two_iff hX1_irr (by omega) (by simp)]
    simp [coeff_one]
  | succ n ih =>
    rw [wiedemannPoly_succ, ← natDegree_wiedemannPoly n,
      irreducible_reciprocalLift_zmod_two_iff ih
        (by rw [natDegree_wiedemannPoly]; exact Nat.one_le_two_pow)
        (coeff_zero_wiedemannPoly n)]
    exact coeff_one_wiedemannPoly n

/-- Canonical `Fact` instance registering irreducibility of `Polynomial.wiedemannPoly n` so that
`AdjoinRoot (wiedemannPoly n)` automatically carries its `Field` structure. -/
instance instFactIrreducibleWiedemannPoly (n : ℕ) : Fact (Irreducible (wiedemannPoly n)) :=
  ⟨irreducible_wiedemannPoly n⟩

end WiedemannPoly

end Polynomial

/-! ### 3. The Iterated Quadratic Field Tower and Wiedemann's Conjecture -/

namespace Polynomial

/-- Every quotient field `AdjoinRoot (wiedemannPoly n)` is finite. -/
instance instFiniteAdjoinRootWiedemannPoly (n : ℕ) : Finite (AdjoinRoot (wiedemannPoly n)) :=
  have : Module.Finite (ZMod 2) (AdjoinRoot (wiedemannPoly n)) :=
    (monic_wiedemannPoly n).finite_adjoinRoot
  Module.finite_of_finite (ZMod 2)

/-- The extension degree of `AdjoinRoot (wiedemannPoly n)` over `ZMod 2` equals `2 ^ (n + 1)`. -/
@[simp]
theorem finrank_adjoinRoot_wiedemannPoly (n : ℕ) :
    Module.finrank (ZMod 2) (AdjoinRoot (wiedemannPoly n)) = 2 ^ (n + 1) := by
  rw [(AdjoinRoot.powerBasis (wiedemannPoly_ne_zero n)).finrank, AdjoinRoot.powerBasis_dim,
    natDegree_wiedemannPoly]

/-- The cardinality of `AdjoinRoot (wiedemannPoly n)` equals `2 ^ (2 ^ (n + 1))`. -/
@[simp, grind =]
theorem natCard_adjoinRoot_wiedemannPoly (n : ℕ) :
    Nat.card (AdjoinRoot (wiedemannPoly n)) = 2 ^ (2 ^ (n + 1)) := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := AdjoinRoot (wiedemannPoly n)),
    finrank_adjoinRoot_wiedemannPoly]
  simp

/-- The canonical root `AdjoinRoot.root (wiedemannPoly n)` is nonzero. -/
theorem root_wiedemannPoly_ne_zero (n : ℕ) : AdjoinRoot.root (wiedemannPoly n) ≠ 0 := by
  intro h0
  have hae : aeval (AdjoinRoot.root (wiedemannPoly n)) (wiedemannPoly n) = 0 :=
    adjoinRoot_aeval_self (wiedemannPoly n)
  rw [h0, aeval_def, eval₂_at_zero, coeff_zero_wiedemannPoly, map_one] at hae
  exact one_ne_zero hae

/-- The canonical root `AdjoinRoot.root (wiedemannPoly n)` is distinct from `1`. -/
theorem root_wiedemannPoly_ne_one (n : ℕ) : AdjoinRoot.root (wiedemannPoly n) ≠ 1 := by
  intro h1
  have hae : aeval (AdjoinRoot.root (wiedemannPoly n)) (wiedemannPoly n) = 0 :=
    adjoinRoot_aeval_self (wiedemannPoly n)
  have hev : aeval (1 : AdjoinRoot (wiedemannPoly n)) (wiedemannPoly n) = 1 := by
    rw [← map_one (algebraMap (ZMod 2) (AdjoinRoot (wiedemannPoly n))), aeval_algebraMap_apply,
      coe_aeval_eq_eval, eval_one_wiedemannPoly, map_one]
  rw [h1, hev] at hae
  exact one_ne_zero hae

end Polynomial

namespace FiniteField

/-- Level `n` of Wiedemann's iterated quadratic extension tower over `ZMod 2`, defined as the
finite field `AdjoinRoot (Polynomial.wiedemannPoly n)` of cardinality `2 ^ (2 ^ (n + 1))`. -/
abbrev WiedemannTower (n : ℕ) : Type := AdjoinRoot (Polynomial.wiedemannPoly n)

/-- Definitional unfolding of `FiniteField.WiedemannTower`. -/
theorem wiedemannTower_def (n : ℕ) :
    WiedemannTower n = AdjoinRoot (Polynomial.wiedemannPoly n) := rfl

private lemma wiedemannStep_root_aeval (n : ℕ) :
    let β := AdjoinRoot.root (Polynomial.wiedemannPoly (n + 1))
    Polynomial.aeval (β + β⁻¹) (Polynomial.wiedemannPoly n) = 0 := by
  intro β
  have hβ0 : β ≠ 0 := Polynomial.root_wiedemannPoly_ne_zero (n + 1)
  have hae : Polynomial.aeval β (Polynomial.wiedemannPoly (n + 1)) = 0 :=
    adjoinRoot_aeval_self (Polynomial.wiedemannPoly (n + 1))
  change Polynomial.aeval β (Polynomial.reciprocalLift (2 ^ (n + 1))
    (Polynomial.wiedemannPoly n)) = 0 at hae
  rw [Polynomial.aeval_reciprocalLift_of_ne_zero (Polynomial.natDegree_wiedemannPoly n).le hβ0]
    at hae
  exact (mul_eq_zero.mp hae).resolve_left (pow_ne_zero _ hβ0)

/-- The explicit quadratic tower embedding `WiedemannTower n →ₐ[ZMod 2] WiedemannTower (n + 1)`
sending `AdjoinRoot.root (wiedemannPoly n)` to `β + β⁻¹`, where
`β = AdjoinRoot.root (wiedemannPoly (n + 1))`. -/
noncomputable def wiedemannStepAlgHom (n : ℕ) :
    AdjoinRoot (Polynomial.wiedemannPoly n) →ₐ[ZMod 2]
      AdjoinRoot (Polynomial.wiedemannPoly (n + 1)) :=
  let β := AdjoinRoot.root (Polynomial.wiedemannPoly (n + 1))
  AdjoinRoot.liftAlgHom (Polynomial.wiedemannPoly n)
    (Algebra.ofId (ZMod 2) (AdjoinRoot (Polynomial.wiedemannPoly (n + 1))))
    (β + β⁻¹)
    (by
      change Polynomial.aeval (β + β⁻¹) (Polynomial.wiedemannPoly n) = 0
      exact wiedemannStep_root_aeval n)

/-- `FiniteField.wiedemannStepAlgHom n` sends `AdjoinRoot.root (wiedemannPoly n)` to `β + β⁻¹`. -/
@[simp, grind =]
theorem wiedemannStepAlgHom_root (n : ℕ) :
    wiedemannStepAlgHom n (AdjoinRoot.root (Polynomial.wiedemannPoly n)) =
      AdjoinRoot.root (Polynomial.wiedemannPoly (n + 1)) +
        (AdjoinRoot.root (Polynomial.wiedemannPoly (n + 1)))⁻¹ := by
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

end FiniteField

namespace Polynomial

/-- For every `n : ℕ`, the root `β_n = AdjoinRoot.root (wiedemannPoly n)` in the field of
cardinality `2 ^ (2 ^ (n + 1))` has relative norm `1` over the quadratic subfield of cardinality
`2 ^ (2 ^ n)`, satisfying `β_n ^ (2 ^ (2 ^ n) + 1) = 1`. -/
theorem root_wiedemannPoly_pow_fermat (n : ℕ) :
    AdjoinRoot.root (wiedemannPoly n) ^ (2 ^ (2 ^ n) + 1) = 1 := by
  cases n with
  | zero =>
    set β := AdjoinRoot.root (wiedemannPoly 0)
    have hae : aeval β (wiedemannPoly 0) = 0 := adjoinRoot_aeval_self (wiedemannPoly 0)
    change aeval β (X ^ 2 + X + 1) = 0 at hae
    rw [map_add, map_add, map_pow, aeval_X, map_one] at hae
    have hmul : (β + 1) * (β ^ 2 + β + 1) = β ^ 3 + 1 := by
      calc (β + 1) * (β ^ 2 + β + 1)
          = β ^ 3 + (β ^ 2 + β ^ 2) + (β + β) + 1 := by ring
        _ = β ^ 3 + 1 := by simp [zmodTwoAlg_add_self]
    rw [hae, mul_zero] at hmul
    calc β ^ (2 ^ (2 ^ 0) + 1)
        = (β ^ 3 + 1) + 1 := by
          change β ^ 3 = (β ^ 3 + 1) + 1
          rw [add_assoc, zmodTwoAlg_add_self, add_zero]
      _ = 1 := by rw [← hmul, zero_add]
  | succ n =>
    set L := AdjoinRoot (wiedemannPoly (n + 1))
    set β : L := AdjoinRoot.root (wiedemannPoly (n + 1))
    set q : ℕ := 2 ^ (2 ^ (n + 1))
    have hβ0 : β ≠ 0 := root_wiedemannPoly_ne_zero (n + 1)
    set α : L := β + β⁻¹
    have hα_img : FiniteField.wiedemannStepAlgHom n (AdjoinRoot.root (wiedemannPoly n)) = α :=
      FiniteField.wiedemannStepAlgHom_root n
    have hα_pow : α ^ q = α := by
      let _ : Fintype (AdjoinRoot (wiedemannPoly n)) := Fintype.ofFinite _
      have hcard : Fintype.card (AdjoinRoot (wiedemannPoly n)) = q := by
        rw [← Nat.card_eq_fintype_card, natCard_adjoinRoot_wiedemannPoly]
      rw [← hα_img, ← map_pow, ← hcard, FiniteField.pow_card]
    have hsum_eq : β ^ q + (β ^ q)⁻¹ = β + β⁻¹ := by
      calc β ^ q + (β ^ q)⁻¹
          = β ^ (2 ^ (2 ^ (n + 1))) + (β⁻¹) ^ (2 ^ (2 ^ (n + 1))) := by rw [inv_pow]
        _ = (β + β⁻¹) ^ (2 ^ (2 ^ (n + 1))) := (zmodTwoAlg_add_two_pow β β⁻¹ (2 ^ (n + 1))).symm
        _ = β + β⁻¹ := hα_pow
    have hfac : (β ^ q - β) * (β * β ^ q - 1) = 0 := by
      have hβq0 : β ^ q ≠ 0 := pow_ne_zero q hβ0
      have h1 : β * β ^ q * (β ^ q + (β ^ q)⁻¹) = β * (β ^ q) ^ 2 + β := by
        calc β * β ^ q * (β ^ q + (β ^ q)⁻¹)
            = β * (β ^ q) ^ 2 + β * (β ^ q * (β ^ q)⁻¹) := by ring
          _ = β * (β ^ q) ^ 2 + β := by rw [mul_inv_cancel₀ hβq0, mul_one]
      have h2 : β * β ^ q * (β + β⁻¹) = β ^ 2 * β ^ q + β ^ q := by
        calc β * β ^ q * (β + β⁻¹)
            = β ^ 2 * β ^ q + (β * β⁻¹) * β ^ q := by ring
          _ = β ^ 2 * β ^ q + β ^ q := by rw [mul_inv_cancel₀ hβ0, one_mul]
      have h3 : (β * (β ^ q) ^ 2 + β) - (β ^ 2 * β ^ q + β ^ q) = 0 := by
        rw [← h1, ← h2, hsum_eq, sub_self]
      calc (β ^ q - β) * (β * β ^ q - 1)
          = (β * (β ^ q) ^ 2 + β) - (β ^ 2 * β ^ q + β ^ q) := by ring
        _ = 0 := h3
    rcases mul_eq_zero.mp hfac with hfix | hprod
    · exfalso
      have hβq : β ^ q = β := sub_eq_zero.mp hfix
      let σ : L →ₐ[ZMod 2] L :=
        { toFun := fun x ↦ x ^ q
          map_one' := one_pow q
          map_mul' := fun x y ↦ mul_pow x y q
          map_zero' := zero_pow (by positivity)
          map_add' := fun x y ↦ zmodTwoAlg_add_two_pow x y (2 ^ (n + 1))
          commutes' := fun z ↦ by
            rw [← map_pow]
            congr 1
            have hz : ∀ k : ℕ, z ^ (2 ^ k) = z := by
              intro k; induction k with
              | zero => simp
              | succ k ih =>
                rw [pow_succ, pow_mul, ih]
                exact ((by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) z).elim
                  (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
            exact hz (2 ^ (n + 1)) }
      have hσ_id : σ = AlgHom.id (ZMod 2) L := by
        apply AdjoinRoot.algHom_ext
        exact hβq
      have hall : ∀ x : L, x ^ q = x := fun x ↦ congr_arg (· x) hσ_id
      let _ : Fintype L := Fintype.ofFinite L
      let _ : DecidableEq L := Classical.decEq L
      have hq_pos : 1 < q := one_lt_pow₀ one_lt_two (pos_iff_ne_zero.mp (by positivity))
      have hpoly_ne : (X ^ q - X : L[X]) ≠ 0 := by
        intro h0
        have hc := congr_arg (fun p : L[X] ↦ p.coeff q) h0
        rw [coeff_sub, coeff_X_pow_self,
          coeff_eq_zero_of_natDegree_lt (natDegree_X_le.trans_lt hq_pos),
          sub_zero, coeff_zero] at hc
        exact one_ne_zero hc
      have hsub : (Finset.univ : Finset L) ⊆ (X ^ q - X : L[X]).roots.toFinset := by
        intro x _
        rw [Multiset.mem_toFinset, mem_roots hpoly_ne, IsRoot.def, eval_sub, eval_pow, eval_X,
          hall x, sub_self]
      have hcard_le : Fintype.card L ≤ q := by
        calc Fintype.card L = (Finset.univ : Finset L).card := rfl
          _ ≤ (X ^ q - X : L[X]).roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ (X ^ q - X : L[X]).roots.card := Multiset.toFinset_card_le _
          _ ≤ (X ^ q - X : L[X]).natDegree := card_roots' _
          _ ≤ q := by
              refine (natDegree_sub_le _ _).trans (max_le (natDegree_X_pow_le q) ?_)
              exact natDegree_X_le.trans hq_pos.le
      have hcardL : Fintype.card L = q * q := by
        rw [← Nat.card_eq_fintype_card, natCard_adjoinRoot_wiedemannPoly]
        change 2 ^ (2 ^ (n + 2)) = 2 ^ (2 ^ (n + 1)) * 2 ^ (2 ^ (n + 1))
        rw [← pow_add, ← two_mul, ← pow_succ']
      have hqq : q < q * q := lt_mul_of_one_lt_right (Nat.pos_of_ne_zero (by positivity)) hq_pos
      omega
    · rw [pow_succ', sub_eq_zero.mp hprod]

/-- The multiplicative order of `AdjoinRoot.root (wiedemannPoly n)` divides the `n`-th Fermat
number `2 ^ (2 ^ n) + 1`. -/
theorem orderOf_root_wiedemannPoly_dvd_fermat (n : ℕ) :
    orderOf (AdjoinRoot.root (wiedemannPoly n)) ∣ 2 ^ (2 ^ n) + 1 :=
  orderOf_dvd_of_pow_eq_one (root_wiedemannPoly_pow_fermat n)

/-- The multiplicative order of `AdjoinRoot.root (wiedemannPoly n)` is strictly greater than `1`. -/
theorem one_lt_orderOf_root_wiedemannPoly (n : ℕ) :
    1 < orderOf (AdjoinRoot.root (wiedemannPoly n)) := by
  have hpos : 0 < orderOf (AdjoinRoot.root (wiedemannPoly n)) :=
    Nat.pos_of_dvd_of_pos (orderOf_root_wiedemannPoly_dvd_fermat n) (Nat.succ_pos _)
  have hne1 : orderOf (AdjoinRoot.root (wiedemannPoly n)) ≠ 1 := by
    rw [Ne, orderOf_eq_one_iff]; exact root_wiedemannPoly_ne_one n
  omega

/-- **Wiedemann's conjecture at level `n`** (Wiedemann 1988, p. 293): the root
`AdjoinRoot.root (wiedemannPoly n)` in the finite field `AdjoinRoot (wiedemannPoly n)` of
cardinality `2 ^ (2 ^ (n + 1))` has exact multiplicative order equal to the `n`-th Fermat number
`2 ^ (2 ^ n) + 1`. -/
def WiedemannConjectureAt (n : ℕ) : Prop :=
  orderOf (AdjoinRoot.root (wiedemannPoly n)) = 2 ^ (2 ^ n) + 1

/-- Definitional unfolding of `Polynomial.WiedemannConjectureAt`. -/
theorem wiedemannConjectureAt_def (n : ℕ) :
    WiedemannConjectureAt n =
      (orderOf (AdjoinRoot.root (wiedemannPoly n)) = 2 ^ (2 ^ n) + 1) := by rfl

/-- Equivalence characterization of `Polynomial.WiedemannConjectureAt`. -/
@[simp, grind =] theorem wiedemannConjectureAt_iff {n : ℕ} :
    WiedemannConjectureAt n ↔ orderOf (AdjoinRoot.root (wiedemannPoly n)) = 2 ^ (2 ^ n) + 1 := by
  rfl

/-- **Wiedemann's conjecture** (Wiedemann 1988, p. 293): for every `n : ℕ`, the canonical root of
`wiedemannPoly n` in `AdjoinRoot (wiedemannPoly n)` has multiplicative order `2 ^ (2 ^ n) + 1`. -/
def WiedemannConjecture : Prop := ∀ n : ℕ, WiedemannConjectureAt n

/-- Definitional unfolding of `Polynomial.WiedemannConjecture`. -/
theorem wiedemannConjecture_def : WiedemannConjecture = ∀ n : ℕ, WiedemannConjectureAt n := by rfl

/-- Equivalence characterization of `Polynomial.WiedemannConjecture`. -/
theorem wiedemannConjecture_iff :
    WiedemannConjecture ↔ ∀ n : ℕ, WiedemannConjectureAt n := by rfl

/-- Whenever the `n`-th Fermat number `2 ^ (2 ^ n) + 1` is prime, `WiedemannConjectureAt n` holds
unconditionally. -/
theorem wiedemannConjectureAt_of_prime_fermat {n : ℕ} (hp : Nat.Prime (2 ^ (2 ^ n) + 1)) :
    WiedemannConjectureAt n := by
  rw [wiedemannConjectureAt_iff]
  rcases hp.eq_one_or_self_of_dvd _ (orderOf_root_wiedemannPoly_dvd_fermat n) with h1 | hself
  · exact absurd h1 (one_lt_orderOf_root_wiedemannPoly n).ne'
  · exact hself

/-- Unconditional verification of `WiedemannConjectureAt 0` ($F_0 = 3$). -/
theorem wiedemannConjectureAt_zero : WiedemannConjectureAt 0 :=
  wiedemannConjectureAt_of_prime_fermat (by norm_num)

/-- Unconditional verification of `WiedemannConjectureAt 1` ($F_1 = 5$). -/
theorem wiedemannConjectureAt_one : WiedemannConjectureAt 1 :=
  wiedemannConjectureAt_of_prime_fermat (by norm_num)

/-- Unconditional verification of `WiedemannConjectureAt 2` ($F_2 = 17$). -/
theorem wiedemannConjectureAt_two : WiedemannConjectureAt 2 :=
  wiedemannConjectureAt_of_prime_fermat (by norm_num)

/-- Unconditional verification of `WiedemannConjectureAt 3` ($F_3 = 257$). -/
theorem wiedemannConjectureAt_three : WiedemannConjectureAt 3 :=
  wiedemannConjectureAt_of_prime_fermat (by norm_num)

/-- Unconditional verification of `WiedemannConjectureAt 4` ($F_4 = 65537$). -/
theorem wiedemannConjectureAt_four : WiedemannConjectureAt 4 :=
  wiedemannConjectureAt_of_prime_fermat (by norm_num)

end Polynomial

/-! ### 4. Recursive Symmetric Block Matrices over $\mathbb{F}_2$ and Block-Power Invertibility -/

namespace Matrix

/-- The canonical index equivalence `Fin (2 ^ n) ⊕ Fin (2 ^ n) ≃ Fin (2 ^ (n + 1))` splitting
`Fin (2 ^ (n + 1))` into its lower and upper halves of size `2 ^ n`. -/
def wiedemannSplitEquiv (n : ℕ) : Fin (2 ^ n) ⊕ Fin (2 ^ n) ≃ Fin (2 ^ (n + 1)) :=
  finSumFinEquiv.trans (finCongr (by ring))

/-- Definitional unfolding of `Matrix.wiedemannSplitEquiv`. -/
theorem wiedemannSplitEquiv_def (n : ℕ) :
    wiedemannSplitEquiv n = finSumFinEquiv.trans (finCongr (by ring)) := by rfl

/-- **Wiedemann's recursive symmetric block matrix** `wiedemannMat n` of size `2 ^ n × 2 ^ n`
over `ZMod 2`: `wiedemannMat 0 = 1` and
`wiedemannMat (n + 1) = [[wiedemannMat n, 1], [1, 0]]`. -/
def wiedemannMat : (n : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)
  | 0 => 1
  | n + 1 =>
      reindex (wiedemannSplitEquiv n) (wiedemannSplitEquiv n)
        (fromBlocks (wiedemannMat n) 1 1 0)

/-- Base case `n = 0` of `Matrix.wiedemannMat`. -/
@[simp, grind =]
theorem wiedemannMat_zero : wiedemannMat 0 = 1 := by rfl

/-- Block step recurrence for `Matrix.wiedemannMat`. -/
theorem wiedemannMat_succ (n : ℕ) :
    wiedemannMat (n + 1) =
      reindex (wiedemannSplitEquiv n) (wiedemannSplitEquiv n)
        (fromBlocks (wiedemannMat n) 1 1 0) := by rfl

/-- Every matrix `wiedemannMat n` is symmetric. -/
theorem isSymm_wiedemannMat (n : ℕ) : (wiedemannMat n).IsSymm := by
  induction n with
  | zero => exact isSymm_one
  | succ n ih =>
    rw [wiedemannMat_succ, IsSymm, transpose_reindex, fromBlocks_transpose, ih.eq, transpose_one,
      transpose_zero]

private def diagBlockAlgHom (m : Type*) [Fintype m] [DecidableEq m] (R : Type*) [CommRing R] :
    Matrix m m R →ₐ[R] Matrix (m ⊕ m) (m ⊕ m) R where
  toFun A := fromBlocks A 0 0 A
  map_one' := fromBlocks_one
  map_mul' A B := by simp [fromBlocks_multiply]
  map_zero' := fromBlocks_zero
  map_add' A B := by simp [fromBlocks_add]
  commutes' r := by ext (i | i) (j | j) <;> simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]

private lemma aeval_reindex_eq {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (e : m ≃ n) (M : Matrix m m (ZMod 2)) (p : (ZMod 2)[X]) :
    Polynomial.aeval (reindex e e M) p = reindex e e (Polynomial.aeval M p) := by
  let φ := reindexAlgEquiv (ZMod 2) (ZMod 2) e
  change Polynomial.aeval (φ M) p = φ (Polynomial.aeval M p)
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | monomial k c => simp

private lemma reindex_pow_eq {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (e : m ≃ n) (M : Matrix m m (ZMod 2)) (k : ℕ) :
    (reindex e e M) ^ k = reindex e e (M ^ k) :=
  (map_pow (reindexAlgEquiv (ZMod 2) (ZMod 2) e) M k).symm

/-- Every matrix `wiedemannMat (n + 1)` is a root of `Polynomial.wiedemannPoly n`. -/
theorem aeval_wiedemannMat_succ (n : ℕ) :
    Polynomial.aeval (wiedemannMat (n + 1)) (Polynomial.wiedemannPoly n) = 0 := by
  induction n with
  | zero =>
    rw [wiedemannMat_succ, aeval_reindex_eq, Polynomial.wiedemannPoly_zero]
    suffices h :
        Polynomial.aeval (fromBlocks (wiedemannMat 0) 1 1 0)
          (Polynomial.X ^ 2 + Polynomial.X + 1 : (ZMod 2)[X]) = 0 by
      rw [h]; rfl
    have h2 : (1 + 1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) = 0 := zmodTwoAlg_add_self _
    rw [map_add, map_add, map_pow, Polynomial.aeval_X, map_one, wiedemannMat_zero, sq,
      fromBlocks_multiply, ← fromBlocks_one, fromBlocks_add, fromBlocks_add]
    simp [h2, fromBlocks_zero]
  | succ n ih =>
    rw [wiedemannMat_succ, aeval_reindex_eq, Polynomial.wiedemannPoly_succ]
    set B := wiedemannMat (n + 1)
    set M : Matrix (Fin (2 ^ (n + 1)) ⊕ Fin (2 ^ (n + 1)))
        (Fin (2 ^ (n + 1)) ⊕ Fin (2 ^ (n + 1))) (ZMod 2) := fromBlocks B 1 1 0
    set Δ := diagBlockAlgHom (Fin (2 ^ (n + 1))) (ZMod 2)
    have h12 : (1 + 1 : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) (ZMod 2)) = 0 :=
      zmodTwoAlg_add_self _
    have hΔ : Δ B = fromBlocks B 0 0 B := rfl
    have hM_sq : M ^ 2 + 1 = M * Δ B := by
      rw [sq, hΔ]
      dsimp only [M]
      rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_add, fromBlocks_multiply]
      simp [add_assoc, h12]
    have hcomm : Commute M (Δ B) := by
      change fromBlocks B 1 1 0 * fromBlocks B 0 0 B = fromBlocks B 0 0 B * fromBlocks B 1 1 0
      simp [fromBlocks_multiply]
    suffices h0 : Polynomial.aeval M
        (Polynomial.reciprocalLift (2 ^ (n + 1)) (Polynomial.wiedemannPoly n)) = 0 by
      rw [h0]; rfl
    set Q := Polynomial.wiedemannPoly n
    rw [Polynomial.reciprocalLift_apply, map_sum]
    have hsum :
        (∑ j ∈ Finset.range (2 ^ (n + 1) + 1),
          Polynomial.aeval M
            (Polynomial.C (Q.coeff j) * Polynomial.X ^ (2 ^ (n + 1) - j) *
              (Polynomial.X ^ 2 + 1) ^ j)) =
        M ^ (2 ^ (n + 1)) * Δ (Polynomial.aeval B Q) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' (algebraMap (ZMod 2) _)
        (Nat.lt_succ_of_le (Polynomial.natDegree_wiedemannPoly n).le),
        map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hle : j ≤ 2 ^ (n + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [map_mul, map_mul, map_pow, map_pow, map_add, map_pow, map_one, Polynomial.aeval_C,
        Polynomial.aeval_X, hM_sq, hcomm.mul_pow, ← map_pow Δ, map_mul Δ, Δ.commutes,
        ← mul_assoc (M ^ (2 ^ (n + 1))), ← Algebra.commutes _ (M ^ (2 ^ (n + 1))),
        mul_assoc (algebraMap (ZMod 2) _ _), mul_assoc, ← mul_assoc (M ^ (2 ^ (n + 1) - j)),
        ← pow_add, Nat.sub_add_cancel hle]
    rw [hsum, ih, map_zero, mul_zero]

/-- The injective `ZMod 2`-algebra embedding of the finite field `AdjoinRoot (wiedemannPoly n)`
into `2 ^ (n + 1) × 2 ^ (n + 1)` matrices over `ZMod 2` sending `root` to `wiedemannMat (n + 1)`. -/
noncomputable def wiedemannMatAlgHom (n : ℕ) :
    AdjoinRoot (Polynomial.wiedemannPoly n) →ₐ[ZMod 2]
      Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) (ZMod 2) :=
  let f := Polynomial.wiedemannPoly n
  let ev : (ZMod 2)[X] →ₐ[ZMod 2] Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) (ZMod 2) :=
    Polynomial.aeval (wiedemannMat (n + 1))
  have hker : ∀ p ∈ Ideal.span ({f} : Set (ZMod 2)[X]), ev p = 0 := by
    intro p hp
    rw [Ideal.mem_span_singleton] at hp
    obtain ⟨q, rfl⟩ := hp
    rw [map_mul, show ev f = 0 from aeval_wiedemannMat_succ n, zero_mul]
  { toRingHom := Ideal.Quotient.lift (Ideal.span ({f} : Set (ZMod 2)[X])) ev.toRingHom hker
    commutes' := fun r ↦ by
      change Ideal.Quotient.lift _ ev.toRingHom hker (AdjoinRoot.mk f (Polynomial.C r)) = _
      exact ev.commutes r }

/-- `Matrix.wiedemannMatAlgHom n` maps `AdjoinRoot.root (wiedemannPoly n)` to
`wiedemannMat (n + 1)`. -/
@[simp, grind =]
theorem wiedemannMatAlgHom_root (n : ℕ) :
    wiedemannMatAlgHom n (AdjoinRoot.root (Polynomial.wiedemannPoly n)) =
      wiedemannMat (n + 1) := by
  change Polynomial.aeval (wiedemannMat (n + 1)) Polynomial.X = wiedemannMat (n + 1)
  exact Polynomial.aeval_X _

/-- `Matrix.wiedemannMatAlgHom n` is injective. -/
theorem wiedemannMatAlgHom_injective (n : ℕ) :
    Function.Injective (wiedemannMatAlgHom n) :=
  (wiedemannMatAlgHom n).toRingHom.injective

/-- The multiplicative order of `wiedemannMat (n + 1)` in `Matrix (Fin (2 ^ (n + 1))) ... (ZMod 2)`
coincides with the multiplicative order of `AdjoinRoot.root (wiedemannPoly n)`. -/
theorem orderOf_wiedemannMat_succ (n : ℕ) :
    orderOf (wiedemannMat (n + 1)) = orderOf (AdjoinRoot.root (Polynomial.wiedemannPoly n)) := by
  rw [← wiedemannMatAlgHom_root]
  exact orderOf_injective (wiedemannMatAlgHom n).toMonoidHom (wiedemannMatAlgHom_injective n) _

/-- Every matrix in the image of `Matrix.wiedemannMatAlgHom n` is symmetric. -/
theorem isSymm_wiedemannMatAlgHom (n : ℕ) (x : AdjoinRoot (Polynomial.wiedemannPoly n)) :
    (wiedemannMatAlgHom n x).IsSymm := by
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    rw [adjoinRoot_mk_eq_aeval]
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add, map_add]
      exact ih₁.add ih₂
    | monomial k c =>
      rw [Polynomial.aeval_monomial, map_mul, (wiedemannMatAlgHom n).commutes c,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_pow, wiedemannMatAlgHom_root]
      have hpow : ((wiedemannMat (n + 1)) ^ k).IsSymm := by
        induction k with
        | zero => rw [pow_zero]; exact isSymm_one
        | succ k ihk =>
          rw [IsSymm]
          calc (wiedemannMat (n + 1) ^ (k + 1))ᵀ
              = (wiedemannMat (n + 1) * wiedemannMat (n + 1) ^ k)ᵀ :=
                congrArg Matrix.transpose (pow_succ' _ _)
            _ = (wiedemannMat (n + 1) ^ k)ᵀ * (wiedemannMat (n + 1))ᵀ := transpose_mul _ _
            _ = wiedemannMat (n + 1) ^ k * wiedemannMat (n + 1) := by
                rw [ihk.eq, (isSymm_wiedemannMat (n + 1)).eq]
            _ = wiedemannMat (n + 1) ^ (k + 1) := (pow_succ _ _).symm
      exact hpow.smul c

private def unitCompanionMat {K : Type*} [Zero K] [One K] (α : K) :
    Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) K :=
  fromBlocks (Matrix.of fun _ _ ↦ α) 1 1 0

private lemma companion_block_pow_rel {K L : Type*} [Field K] [Field L] [Algebra (ZMod 2) L]
    (ι : K →+* L) {α : K} {β : L} (hquad : β ^ 2 + ι α * β + 1 = 0) (k : ℕ) :
    let C := unitCompanionMat α
    ι ((C ^ k) (Sum.inr ()) (Sum.inl ())) * β + ι ((C ^ k) (Sum.inr ()) (Sum.inr ())) = β ^ k ∧
      ι ((C ^ k) (Sum.inl ()) (Sum.inl ())) * β + ι ((C ^ k) (Sum.inl ()) (Sum.inr ())) =
        β ^ (k + 1) := by
  have hβ2 : β ^ 2 = ι α * β + 1 := by
    calc β ^ 2 = β ^ 2 + ((ι α * β + 1) + (ι α * β + 1)) := by
          rw [zmodTwoAlg_add_self, add_zero]
      _ = (β ^ 2 + ι α * β + 1) + (ι α * β + 1) := by ring
      _ = ι α * β + 1 := by rw [hquad, zero_add]
  set C := unitCompanionMat α
  have hC11 : C (Sum.inl ()) (Sum.inl ()) = α := rfl
  have hC12 : C (Sum.inl ()) (Sum.inr ()) = 1 := rfl
  have hC21 : C (Sum.inr ()) (Sum.inl ()) = 1 := rfl
  have hC22 : C (Sum.inr ()) (Sum.inr ()) = 0 := rfl
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨ih2, ih1⟩
    have hentry_inr_inl : (C ^ (k + 1)) (Sum.inr ()) (Sum.inl ()) =
        (C ^ k) (Sum.inl ()) (Sum.inl ()) := by
      rw [pow_succ', Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique,
        Finset.sum_singleton, Finset.sum_singleton, hC21, hC22, one_mul, zero_mul, add_zero]
    have hentry_inr_inr : (C ^ (k + 1)) (Sum.inr ()) (Sum.inr ()) =
        (C ^ k) (Sum.inl ()) (Sum.inr ()) := by
      rw [pow_succ', Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique,
        Finset.sum_singleton, Finset.sum_singleton, hC21, hC22, one_mul, zero_mul, add_zero]
    have hentry_inl_inl : (C ^ (k + 1)) (Sum.inl ()) (Sum.inl ()) =
        α * (C ^ k) (Sum.inl ()) (Sum.inl ()) + (C ^ k) (Sum.inr ()) (Sum.inl ()) := by
      rw [pow_succ', Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique,
        Finset.sum_singleton, Finset.sum_singleton, hC11, hC12, one_mul]
    have hentry_inl_inr : (C ^ (k + 1)) (Sum.inl ()) (Sum.inr ()) =
        α * (C ^ k) (Sum.inl ()) (Sum.inr ()) + (C ^ k) (Sum.inr ()) (Sum.inr ()) := by
      rw [pow_succ', Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique,
        Finset.sum_singleton, Finset.sum_singleton, hC11, hC12, one_mul]
    refine ⟨?_, ?_⟩
    · rw [hentry_inr_inl, hentry_inr_inr]
      exact ih1
    · rw [hentry_inl_inl, hentry_inl_inr, map_add, map_add, map_mul, map_mul]
      calc (ι α * ι ((C ^ k) (Sum.inl ()) (Sum.inl ())) +
            ι ((C ^ k) (Sum.inr ()) (Sum.inl ()))) * β +
            (ι α * ι ((C ^ k) (Sum.inl ()) (Sum.inr ())) +
              ι ((C ^ k) (Sum.inr ()) (Sum.inr ())))
          = ι α * (ι ((C ^ k) (Sum.inl ()) (Sum.inl ())) * β +
              ι ((C ^ k) (Sum.inl ()) (Sum.inr ()))) +
            (ι ((C ^ k) (Sum.inr ()) (Sum.inl ())) * β +
              ι ((C ^ k) (Sum.inr ()) (Sum.inr ()))) := by ring
        _ = ι α * β ^ (k + 1) + β ^ k := by rw [ih1, ih2]
        _ = β ^ k * (ι α * β + 1) := by rw [pow_succ]; ring
        _ = β ^ (k + 2) := by rw [← hβ2, ← pow_add]

private lemma eq_one_of_pow_succ_eq_one_of_pow_eq_self {L : Type*} [Field L] [Algebra (ZMod 2) L]
    {z : L} {q : ℕ} (h1 : z ^ (q + 1) = 1) (h2 : z ^ q = z) : z = 1 := by
  have hsq : z ^ 2 = 1 := by
    calc z ^ 2 = z ^ q * z := by rw [h2, sq]
      _ = z ^ (q + 1) := (pow_succ z q).symm
      _ = 1 := h1
  have h0 : (z + 1) ^ 2 = 0 := by
    rw [zmodTwoAlg_add_sq, hsq, one_pow, zmodTwoAlg_add_self]
  have hz1 : z + 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp h0
  calc z = (z + 1) + 1 := by rw [add_assoc, zmodTwoAlg_add_self, add_zero]
    _ = 1 := by rw [hz1, zero_add]

private lemma companion_upperRight_ne_zero_iff {K L : Type*} [Field K] [Finite K] [Field L]
    [Algebra (ZMod 2) L] (ι : K →+* L) {α : K} {β : L} {q : ℕ}
    (hquad : β ^ 2 + ι α * β + 1 = 0) (hcardK : Nat.card K = q)
    (hnot_mem : ∀ z : K, ι z ≠ β) (hfermat : β ^ (q + 1) = 1) (k : ℕ) :
    ((unitCompanionMat α) ^ k) (Sum.inl ()) (Sum.inr ()) ≠ 0 ↔ β ^ k ≠ 1 := by
  set C := unitCompanionMat α
  have hsymmC : (C ^ k) (Sum.inl ()) (Sum.inr ()) = (C ^ k) (Sum.inr ()) (Sum.inl ()) := by
    have hCk : (C ^ k).IsSymm := by
      have hC : C.IsSymm := by ext (i | i) (j | j) <;> rfl
      induction k with
      | zero => rw [pow_zero]; exact isSymm_one
      | succ k ihk =>
        rw [pow_succ, IsSymm, transpose_mul, hC.eq, ihk.eq, ← (Commute.refl C).pow_right k,
          ← pow_succ']
    exact congr_fun (congr_fun hCk.eq (Sum.inr ())) (Sum.inl ())
  rw [hsymmC, ne_eq, ne_eq, not_iff_not]
  set b : K := (C ^ k) (Sum.inr ()) (Sum.inl ())
  set d : K := (C ^ k) (Sum.inr ()) (Sum.inr ())
  have hrel : ι b * β + ι d = β ^ k := (companion_block_pow_rel ι hquad k).1
  constructor
  · intro hb0
    rw [hb0, map_zero, zero_mul, zero_add] at hrel
    have hd_pow : (β ^ k) ^ q = β ^ k := by
      let _ : Fintype K := Fintype.ofFinite K
      have hcard' : Fintype.card K = q := by rw [← Nat.card_eq_fintype_card, hcardK]
      rw [← hrel, ← map_pow, ← hcard', FiniteField.pow_card]
    have hf_pow : (β ^ k) ^ (q + 1) = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hfermat, one_pow]
    exact eq_one_of_pow_succ_eq_one_of_pow_eq_self hf_pow hd_pow
  · intro hk1
    by_contra hb0
    rw [hk1] at hrel
    have hβ : ι ((d + 1) * b⁻¹) = β := by
      rw [map_mul, map_add, map_one, map_inv₀]
      have hd1 : ι d + 1 = ι b * β := by
        calc ι d + 1 = (ι d + 1) + (ι b * β + ι b * β) := by
              rw [zmodTwoAlg_add_self, add_zero]
          _ = (ι b * β + ι d) + 1 + ι b * β := by ring
          _ = ι b * β := by rw [hrel, zmodTwoAlg_add_self, zero_add]
      rw [hd1, mul_right_comm, mul_inv_cancel₀ ((map_ne_zero ι).mpr hb0), one_mul]
    exact hnot_mem ((d + 1) * b⁻¹) hβ

/-- **Matrix-field bridge for Wiedemann block powers**: for every `n, k : ℕ`, the upper-right
`2 ^ n × 2 ^ n` block of `wiedemannMat (n + 1) ^ k` is invertible (`IsUnit`) if and only if
`AdjoinRoot.root (wiedemannPoly n) ^ k ≠ 1` in `AdjoinRoot (wiedemannPoly n)`. -/
theorem isUnit_upperRightBlock_wiedemannMat_pow_iff (n k : ℕ) :
    IsUnit ((wiedemannMat (n + 1) ^ k).submatrix
        (wiedemannSplitEquiv n ∘ Sum.inl) (wiedemannSplitEquiv n ∘ Sum.inr)) ↔
      AdjoinRoot.root (Polynomial.wiedemannPoly n) ^ k ≠ 1 := by
  have hpow_reind : ∀ (m : ℕ) (M : Matrix (Fin (2 ^ m) ⊕ Fin (2 ^ m))
        (Fin (2 ^ m) ⊕ Fin (2 ^ m)) (ZMod 2)),
      ((reindex (wiedemannSplitEquiv m) (wiedemannSplitEquiv m) M) ^ k).submatrix
        (wiedemannSplitEquiv m ∘ Sum.inl) (wiedemannSplitEquiv m ∘ Sum.inr) =
        (M ^ k).toBlocks₁₂ := by
    intro m M
    rw [reindex_pow_eq]
    ext i j
    simp [submatrix_apply, reindex_apply, toBlocks₁₂]
  cases n with
  | zero =>
    rw [wiedemannMat_succ, hpow_reind 0]
    set L := AdjoinRoot (Polynomial.wiedemannPoly 0)
    set β : L := AdjoinRoot.root (Polynomial.wiedemannPoly 0)
    have hquad : β ^ 2 + (algebraMap (ZMod 2) L 1) * β + 1 = 0 := by
      have hae : Polynomial.aeval β (Polynomial.wiedemannPoly 0) = 0 :=
        adjoinRoot_aeval_self (Polynomial.wiedemannPoly 0)
      simpa [Polynomial.wiedemannPoly_zero] using hae
    let eUnit : Fin 1 ⊕ Fin 1 ≃ Unit ⊕ Unit := Equiv.sumCongr finOneEquiv finOneEquiv
    have hMC : (fromBlocks (wiedemannMat 0) 1 1 0 :
          Matrix (Fin (2 ^ 0) ⊕ Fin (2 ^ 0)) (Fin (2 ^ 0) ⊕ Fin (2 ^ 0)) (ZMod 2)) =
        reindex eUnit.symm eUnit.symm (unitCompanionMat (1 : ZMod 2)) := by
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> rfl
    have hblk : ((fromBlocks (wiedemannMat 0) 1 1 0 :
          Matrix (Fin (2 ^ 0) ⊕ Fin (2 ^ 0)) (Fin (2 ^ 0) ⊕ Fin (2 ^ 0)) (ZMod 2)) ^ k).toBlocks₁₂ =
        Matrix.of fun _ _ : Fin 1 ↦ ((unitCompanionMat (1 : ZMod 2)) ^ k) (Sum.inl ())
          (Sum.inr ()) := by
      rw [hMC, reindex_pow_eq]
      ext i j; fin_cases i; fin_cases j; rfl
    rw [hblk]
    set c : ZMod 2 := ((unitCompanionMat (1 : ZMod 2)) ^ k) (Sum.inl ()) (Sum.inr ())
    have hunit_iff : IsUnit (Matrix.of fun _ _ : Fin 1 ↦ c) ↔ c ≠ 0 := by
      constructor
      · intro hu hc0
        rw [hc0] at hu
        have hmat0 : (Matrix.of fun _ _ : Fin 1 ↦ (0 : ZMod 2)) = 0 := by
          ext i j; rfl
        rw [hmat0] at hu
        exact not_isUnit_zero hu
      · intro hc0
        have hc1 : c = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) c hc0
        have hmat1 : (Matrix.of fun _ _ : Fin 1 ↦ (1 : ZMod 2)) = 1 := by
          ext i j; fin_cases i; fin_cases j; rfl
        rw [hc1, hmat1]
        exact isUnit_one
    have hnot_mem : ∀ z : ZMod 2, algebraMap (ZMod 2) L z ≠ β := by
      intro z hz
      have hcardL := Polynomial.natCard_adjoinRoot_wiedemannPoly 0
      have hsurj : Function.Surjective (Algebra.ofId (ZMod 2) L) := fun x ↦ by
        induction x using AdjoinRoot.induction_on with
        | ih p =>
          refine ⟨p.eval z, ?_⟩
          rw [adjoinRoot_mk_eq_aeval, Algebra.ofId_apply]
          change algebraMap (ZMod 2) L (p.eval z) = Polynomial.aeval β p
          rw [← hz, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval]
      have hle := Nat.card_le_card_of_surjective _ hsurj
      rw [Nat.card_zmod, hcardL] at hle
      norm_num at hle
    rw [hunit_iff]
    exact companion_upperRight_ne_zero_iff (algebraMap (ZMod 2) L) hquad (by simp) hnot_mem
      (Polynomial.root_wiedemannPoly_pow_fermat 0) k
  | succ n =>
    rw [wiedemannMat_succ, hpow_reind (n + 1)]
    set K := AdjoinRoot (Polynomial.wiedemannPoly n)
    set L := AdjoinRoot (Polynomial.wiedemannPoly (n + 1))
    set α : K := AdjoinRoot.root (Polynomial.wiedemannPoly n)
    set β : L := AdjoinRoot.root (Polynomial.wiedemannPoly (n + 1))
    set ι : K →ₐ[ZMod 2] L := FiniteField.wiedemannStepAlgHom n
    set φ := wiedemannMatAlgHom n
    have hβ0 : β ≠ 0 := Polynomial.root_wiedemannPoly_ne_zero (n + 1)
    have hquad : β ^ 2 + ι α * β + 1 = 0 := by
      rw [FiniteField.wiedemannStepAlgHom_root]
      calc β ^ 2 + (β + β⁻¹) * β + 1
          = (β ^ 2 + β ^ 2) + (β⁻¹ * β + 1) := by ring
        _ = 0 := by rw [inv_mul_cancel₀ hβ0, zmodTwoAlg_add_self, zmodTwoAlg_add_self, add_zero]
    let blockLift : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) K →+*
        Matrix (Fin (2 ^ (n + 1)) ⊕ Fin (2 ^ (n + 1)))
          (Fin (2 ^ (n + 1)) ⊕ Fin (2 ^ (n + 1))) (ZMod 2) :=
      { toFun := fun X ↦
          fromBlocks (φ (X (Sum.inl ()) (Sum.inl ()))) (φ (X (Sum.inl ()) (Sum.inr ())))
            (φ (X (Sum.inr ()) (Sum.inl ()))) (φ (X (Sum.inr ()) (Sum.inr ())))
        map_one' := by simp [fromBlocks_one]
        map_zero' := by simp [fromBlocks_zero]
        map_add' := fun X Y ↦ by simp [fromBlocks_add]
        map_mul' := fun X Y ↦ by
          simp only [fromBlocks_multiply, Matrix.mul_apply, Fintype.sum_sum_type,
            Finset.univ_unique, Finset.sum_singleton, map_add, map_mul] }
    let M : Matrix (Fin (2 ^ (n + 1)) ⊕ Fin (2 ^ (n + 1)))
        (Fin (2 ^ (n + 1)) ⊕ Fin (2 ^ (n + 1))) (ZMod 2) :=
      fromBlocks (wiedemannMat (n + 1)) 1 1 0
    have hMC : M = blockLift (unitCompanionMat α) := by
      have hroot : φ α = wiedemannMat (n + 1) := wiedemannMatAlgHom_root n
      change M = fromBlocks (φ α) (φ 1) (φ 1) (φ 0)
      rw [hroot, map_one, map_zero]
    have hblk : (M ^ k).toBlocks₁₂ =
        φ (((unitCompanionMat α) ^ k) (Sum.inl ()) (Sum.inr ())) := by
      rw [hMC, ← map_pow]; rfl
    rw [hblk]
    set c : K := ((unitCompanionMat α) ^ k) (Sum.inl ()) (Sum.inr ())
    have hunit_iff : IsUnit (φ c) ↔ c ≠ 0 := by
      refine ⟨fun hu hc0 ↦ ?_, fun hc0 ↦ (IsUnit.mk0 c hc0).map φ.toMonoidHom⟩
      rw [hc0, map_zero] at hu; exact not_isUnit_zero hu
    have hnot_mem : ∀ z : K, ι z ≠ β := by
      intro z hz
      have hsurj : Function.Surjective ι := fun x ↦ by
        induction x using AdjoinRoot.induction_on with
        | ih p =>
          refine ⟨Polynomial.aeval z p, ?_⟩
          rw [adjoinRoot_mk_eq_aeval]
          induction p using Polynomial.induction_on' with
          | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
          | monomial m a =>
            rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul,
              AlgHom.commutes, map_pow, hz]
      have hle := Nat.card_le_card_of_surjective ι hsurj
      rw [Polynomial.natCard_adjoinRoot_wiedemannPoly,
        Polynomial.natCard_adjoinRoot_wiedemannPoly] at hle
      have hlt : 2 ^ (2 ^ (n + 1)) < 2 ^ (2 ^ (n + 2)) :=
        Nat.pow_lt_pow_right one_lt_two (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))
      exact absurd hle (Nat.not_le_of_gt hlt)
    rw [hunit_iff]
    exact companion_upperRight_ne_zero_iff ι.toRingHom hquad
      (Polynomial.natCard_adjoinRoot_wiedemannPoly n) hnot_mem
      (Polynomial.root_wiedemannPoly_pow_fermat (n + 1)) k

/-- Under `Polynomial.WiedemannConjectureAt n`, for every `1 ≤ k ≤ 2 ^ (2 ^ n)`, the upper-right
`2 ^ n × 2 ^ n` block of `wiedemannMat (n + 1) ^ k` is invertible. -/
theorem isUnit_upperRightBlock_wiedemannMat_pow_of_wiedemannConjectureAt {n k : ℕ}
    (hW : Polynomial.WiedemannConjectureAt n) (hk0 : 0 < k) (hk : k ≤ 2 ^ (2 ^ n)) :
    IsUnit ((wiedemannMat (n + 1) ^ k).submatrix
      (wiedemannSplitEquiv n ∘ Sum.inl) (wiedemannSplitEquiv n ∘ Sum.inr)) := by
  rw [isUnit_upperRightBlock_wiedemannMat_pow_iff]
  intro hpow1
  have hdvd : orderOf (AdjoinRoot.root (Polynomial.wiedemannPoly n)) ∣ k :=
    orderOf_dvd_of_pow_eq_one hpow1
  rw [hW] at hdvd
  have hle := Nat.le_of_dvd hk0 hdvd
  omega

end Matrix
