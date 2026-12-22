/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Data.Finset.CountingToolbox.FilterIntervals
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.Totient

import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Brualdi–Newman Enumeration of Congruence-Constrained Weak Compositions

This module defines the finite set `Combinatorics.congruenceWeakCompositions n` of weak
compositions $(x_0, \dots, x_{n-1}) \in \mathbb{N}^n$ of $n$ into $n$ nonnegative parts
satisfying $\sum_{i=0}^{n-1} i \, x_i \equiv 0 \pmod n$, bridges it to
`Finset.CountingToolbox.weakCompositions n n`, and proves the Brualdi–Newman (1970) enumeration
formula for $F(n) = |\mathrm{congruenceWeakCompositions}(n)|$:
$$F(n) = \frac{1}{n} \sum_{d \mid n} \binom{2d - 1}{d} \varphi(n / d) \qquad (n > 0).$$

## Main declarations

- `Combinatorics.congruenceWeakCompositions`, `Combinatorics.congruenceWeakCompositions_def`,
  `Combinatorics.mem_congruenceWeakCompositions`,
  `Combinatorics.congruenceWeakCompositions_subset_weakCompositions`: finite set of
  congruence-constrained weak compositions of $n$ and its inclusion into
  `Finset.CountingToolbox.weakCompositions n n`.
- `Combinatorics.congruenceWeakCompositionCount`,
  `Combinatorics.congruenceWeakCompositionCount_def`: cardinality $F(n)$ of
  `Combinatorics.congruenceWeakCompositions n`.
- `Combinatorics.mul_congruenceWeakCompositionCount_eq`,
  `Combinatorics.congruenceWeakCompositionCount_eq`: Brualdi–Newman enumeration theorem over
  $\mathbb{N}$ and $\mathbb{R}$.
- `Combinatorics.congruenceWeakCompositionCount_three`: concrete evaluation $F(3) = 4$.

## Reference

R. A. Brualdi and M. H. A. Newman, "An enumeration problem for a congruence equation",
*J. Res. Nat. Bur. Standards Sect. B* **74B** (1970), 37–40.

## References

* Benjamin Bairrington, *Bonded Trajectories of the $3x+\gamma$ Problem*, arXiv:2310.07071
  (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics

open scoped BigOperators Polynomial

/-- The finite set of weak compositions `(x₀, ..., x_{n-1}) : Fin n → ℕ` of `n` into `n`
nonnegative parts satisfying $\sum_{i=0}^{n-1} i \, x_i \equiv 0 \pmod n$. -/
def congruenceWeakCompositions (n : ℕ) : Finset (Fin n → ℕ) :=
  (Finset.CountingToolbox.weakCompositions n n).filter
    fun x ↦ (∑ i : Fin n, i.val * x i) % n = 0

/-- Definitional expansion of `congruenceWeakCompositions`. -/
theorem congruenceWeakCompositions_def (n : ℕ) :
    congruenceWeakCompositions n =
      (Finset.CountingToolbox.weakCompositions n n).filter
        fun x ↦ (∑ i : Fin n, i.val * x i) % n = 0 := by
  rfl

/-- Membership characterization for `congruenceWeakCompositions`. -/
@[simp, grind =]
theorem mem_congruenceWeakCompositions {n : ℕ} {x : Fin n → ℕ} :
    x ∈ congruenceWeakCompositions n ↔
      (∑ i : Fin n, x i = n) ∧ (∑ i : Fin n, i.val * x i) % n = 0 := by
  rw [congruenceWeakCompositions_def, Finset.mem_filter,
    Finset.CountingToolbox.mem_weakCompositions]

/-- Every congruence-constrained weak composition of `n` belongs to
`Finset.CountingToolbox.weakCompositions n n`. -/
theorem congruenceWeakCompositions_subset_weakCompositions (n : ℕ) :
    congruenceWeakCompositions n ⊆ Finset.CountingToolbox.weakCompositions n n := by
  rw [congruenceWeakCompositions_def]
  exact Finset.filter_subset _ _

/-- The Brualdi–Newman count $F(n) = |\mathrm{congruenceWeakCompositions}(n)|$. -/
def congruenceWeakCompositionCount (n : ℕ) : ℕ :=
  (congruenceWeakCompositions n).card

/-- Definitional expansion of `congruenceWeakCompositionCount`. -/
theorem congruenceWeakCompositionCount_def (n : ℕ) :
    congruenceWeakCompositionCount n = (congruenceWeakCompositions n).card := by
  rfl

private lemma sum_pow_root_of_unity {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (m : ℕ) :
    ∑ t ∈ Finset.range n, (ζ ^ t) ^ m = if n ∣ m then (n : ℂ) else 0 := by
  have hswap : ∀ t : ℕ, (ζ ^ t) ^ m = (ζ ^ m) ^ t := fun t ↦ by
    rw [← pow_mul, mul_comm, pow_mul]
  simp_rw [hswap]
  by_cases hnm : n ∣ m
  · simp [hnm, (hζ.pow_eq_one_iff_dvd m).mpr hnm]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnm]
    have hne : ζ ^ m - 1 ≠ 0 := sub_ne_zero.mpr (mt (hζ.pow_eq_one_iff_dvd m).mp hnm)
    have hmul : (∑ t ∈ Finset.range n, (ζ ^ m) ^ t) * (ζ ^ m - 1) = 0 := by
      rw [geom_sum_mul, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right hne

private def EqUpTo (m : ℕ) (P Q : ℂ[X]) : Prop :=
  ∀ k ≤ m, P.coeff k = Q.coeff k

private lemma eqUpTo_mul {m : ℕ} {P₁ P₂ Q₁ Q₂ : ℂ[X]} (hP : EqUpTo m P₁ P₂)
    (hQ : EqUpTo m Q₁ Q₂) : EqUpTo m (P₁ * Q₁) (P₂ * Q₂) := fun k hk ↦ by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hab : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
  rw [hP ij.1 (by omega), hQ ij.2 (by omega)]

private lemma eqUpTo_prod {ι : Type*} (s : Finset ι) (m : ℕ) (f g : ι → ℂ[X])
    (h : ∀ i ∈ s, EqUpTo m (f i) (g i)) : EqUpTo m (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun _ _ ↦ rfl
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact eqUpTo_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma coeff_eq_of_eqUpTo_mul_one {m : ℕ} {A B C : ℂ[X]} (hAB : EqUpTo m (A * B) 1)
    (hAC : EqUpTo m (A * C) 1) : B.coeff m = C.coeff m := by
  have h1 : EqUpTo m (B * (A * C)) (B * 1) := eqUpTo_mul (fun _ _ ↦ rfl) hAC
  have h2 : EqUpTo m ((A * B) * C) (1 * C) := eqUpTo_mul hAB (fun _ _ ↦ rfl)
  rw [show B * (A * C) = (A * B) * C by ring, mul_one] at h1
  rw [one_mul] at h2
  exact (h1 m le_rfl).symm.trans (h2 m le_rfl)

private lemma coeff_prod_geom_eq_sum_weakCompositions {n : ℕ} (α : Fin n → ℂ) :
    (∏ i : Fin n, ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (α i ^ k) * Polynomial.X ^ k).coeff n =
      ∑ x ∈ Finset.CountingToolbox.weakCompositions n n, ∏ i : Fin n, α i ^ x i := by
  rw [Finset.prod_univ_sum, Polynomial.finsetSum_coeff]
  have hterm : ∀ x : Fin n → ℕ,
      (∏ i : Fin n, (Polynomial.C (α i ^ x i) * Polynomial.X ^ x i)).coeff n =
        if ∑ i : Fin n, x i = n then ∏ i : Fin n, α i ^ x i else 0 := fun x ↦ by
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [eq_comm (a := n)]
  simp_rw [hterm]
  rw [Finset.CountingToolbox.weakCompositions_def, Finset.sum_filter]

private lemma nthRootsFinset_eq_image_range {d : ℕ} (hd : 0 < d) {ω : ℂ}
    (hω : IsPrimitiveRoot ω d) :
    Polynomial.nthRootsFinset d (1 : ℂ) = (Finset.range d).image (fun r ↦ ω ^ r) := by
  have : NeZero d := ⟨hd.ne'⟩
  ext z
  simp only [Polynomial.mem_nthRootsFinset hd, Finset.mem_image, Finset.mem_range]
  refine ⟨fun hz ↦ ?_, fun ⟨r, _, hr⟩ ↦ ?_⟩
  · obtain ⟨r, hr, rfl⟩ := hω.eq_pow_of_pow_eq_one hz
    exact ⟨r, hr, rfl⟩
  · rw [← hr, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]

private lemma prod_one_sub_pow_mul_X_range {d : ℕ} (hd : 0 < d) {ω : ℂ}
    (hω : IsPrimitiveRoot ω d) :
    ∏ r ∈ Finset.range d, (1 - Polynomial.C (ω ^ r) * Polynomial.X) =
      1 - (Polynomial.X : ℂ[X]) ^ d := by
  have hX_pow : (Polynomial.X : ℂ[X]) ^ d - 1 =
      ∏ r ∈ Finset.range d, (Polynomial.X - Polynomial.C (ω ^ r)) := by
    rw [Polynomial.X_pow_sub_one_eq_prod hd hω, nthRootsFinset_eq_image_range hd hω,
      Finset.prod_image]
    exact fun a ha b hb hab ↦ hω.pow_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
  have h_all : ∀ x : ℂ,
      (∏ r ∈ Finset.range d, (1 - Polynomial.C (ω ^ r) * Polynomial.X)).eval x =
        (1 - (Polynomial.X : ℂ[X]) ^ d).eval x := fun x ↦ by
    by_cases hx : x = 0
    · subst hx
      simp [Polynomial.eval_prod, zero_pow hd.ne']
    · rw [Polynomial.eval_prod]
      have hfac : ∀ r : ℕ,
          (1 - Polynomial.C (ω ^ r) * Polynomial.X).eval x = x * (x⁻¹ - ω ^ r) := fun r ↦ by
        simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        rw [mul_sub, mul_inv_cancel₀ hx, mul_comm x (ω ^ r)]
      simp_rw [hfac]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      have heval_inv : ∏ r ∈ Finset.range d, (x⁻¹ - ω ^ r) = (x⁻¹) ^ d - 1 := by
        simpa [Polynomial.eval_prod] using (congrArg (Polynomial.eval x⁻¹) hX_pow).symm
      rw [heval_inv, mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ hx, one_pow]
      simp
  have hset : {x : ℂ |
      (∏ r ∈ Finset.range d, (1 - Polynomial.C (ω ^ r) * Polynomial.X)).eval x =
        (1 - (Polynomial.X : ℂ[X]) ^ d).eval x} = Set.univ :=
    Set.eq_univ_of_forall h_all
  exact Polynomial.eq_of_infinite_eval_eq _ _ (hset ▸ Set.infinite_univ)

private lemma prod_one_sub_pow_mul_X_fin {n d : ℕ} (hd : 0 < d) (hdvd : d ∣ n) {ω : ℂ}
    (hω : IsPrimitiveRoot ω d) :
    ∏ i : Fin n, (1 - Polynomial.C (ω ^ i.val) * Polynomial.X) =
      (1 - (Polynomial.X : ℂ[X]) ^ d) ^ (n / d) := by
  rw [Fin.prod_univ_eq_prod_range (fun m ↦ 1 - Polynomial.C (ω ^ m) * Polynomial.X)]
  conv_lhs => rw [← Nat.div_mul_cancel hdvd]
  suffices hq : ∀ q : ℕ, ∏ m ∈ Finset.range (q * d), (1 - Polynomial.C (ω ^ m) * Polynomial.X) =
      (1 - (Polynomial.X : ℂ[X]) ^ d) ^ q from hq (n / d)
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Finset.prod_range_add, ih, pow_succ]
    congr 1
    refine (Finset.prod_congr rfl fun r _ ↦ ?_).trans (prod_one_sub_pow_mul_X_range hd hω)
    rw [pow_add, mul_comm q d, pow_mul, hω.pow_eq_one, one_pow, one_mul]

private noncomputable def negBinomTrunc (s M : ℕ) : ℂ[X] :=
  ∑ m ∈ Finset.range (M + 1), Polynomial.C (Nat.choose (s + m) m : ℂ) * Polynomial.X ^ m

private lemma coeff_negBinomTrunc (s M k : ℕ) :
    (negBinomTrunc s M).coeff k = if k ≤ M then (Nat.choose (s + k) k : ℂ) else 0 := by
  rw [negBinomTrunc, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k ≤ M
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, Finset.sum_eq_single k]
    · simp
    · exact fun _ _ hmk ↦ ite_eq_right_iff.mpr fun hkm ↦ absurd hkm.symm hmk
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmk : k ≠ m := by have := Finset.mem_range.mp hm; omega
    simp [hmk]

private lemma eqUpTo_one_sub_X_pow_mul_negBinomTrunc (s M : ℕ) :
    EqUpTo M ((1 - Polynomial.X) ^ (s + 1) * negBinomTrunc s M) 1 := by
  induction s with
  | zero =>
    intro k hk
    have hgeom : negBinomTrunc 0 M = ∑ m ∈ Finset.range (M + 1), (Polynomial.X : ℂ[X]) ^ m :=
      Finset.sum_congr rfl fun m _ ↦ by simp [Nat.choose_self]
    rw [zero_add, pow_one, hgeom, mul_comm, geom_sum_mul_neg, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow]
    simp [show k ≠ M + 1 by omega]
  | succ s ih =>
    have hstep :
        EqUpTo M ((1 - Polynomial.X) * negBinomTrunc (s + 1) M) (negBinomTrunc s M) := by
      intro k hk
      rw [sub_mul, one_mul, Polynomial.coeff_sub]
      cases k with
      | zero => simp [coeff_negBinomTrunc]
      | succ k =>
        rw [Polynomial.coeff_X_mul, coeff_negBinomTrunc, coeff_negBinomTrunc, coeff_negBinomTrunc]
        simp only [hk, show k ≤ M by omega, ↓reduceIte]
        have hchoose : Nat.choose (s + 1 + (k + 1)) (k + 1) =
            Nat.choose (s + 1 + k) k + Nat.choose (s + (k + 1)) (k + 1) := by
          simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
            Nat.choose_succ_succ (s + k + 1) k
        rw [hchoose]
        push_cast
        ring
    rw [show (1 - (Polynomial.X : ℂ[X])) ^ (s + 2) * negBinomTrunc (s + 1) M =
      (1 - Polynomial.X) ^ (s + 1) * ((1 - Polynomial.X) * negBinomTrunc (s + 1) M) by ring]
    exact fun k hk ↦ (eqUpTo_mul (fun _ _ ↦ rfl) hstep k hk).trans (ih k hk)

private lemma sum_weakCompositions_primitiveRoot {n d : ℕ} (hn : 0 < n) (hdvd : d ∣ n) {ω : ℂ}
    (hω : IsPrimitiveRoot ω d) :
    ∑ x ∈ Finset.CountingToolbox.weakCompositions n n, ∏ i : Fin n, (ω ^ i.val) ^ x i =
      (Nat.choose (2 * (n / d) - 1) (n / d) : ℂ) := by
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn
  set q : ℕ := n / d
  have hqd : q * d = n := Nat.div_mul_cancel hdvd
  have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hqd; omega
  set A : ℂ[X] := ∏ i : Fin n, (1 - Polynomial.C (ω ^ i.val) * Polynomial.X)
  set B : ℂ[X] := ∏ i : Fin n,
    ∑ k ∈ Finset.range (n + 1), Polynomial.C ((ω ^ i.val) ^ k) * Polynomial.X ^ k
  set C : ℂ[X] := Polynomial.expand ℂ d (negBinomTrunc (q - 1) q)
  rw [← coeff_prod_geom_eq_sum_weakCompositions (fun i : Fin n ↦ ω ^ i.val)]
  change B.coeff n = _
  have hAB : EqUpTo n (A * B) 1 := by
    dsimp only [A, B]
    rw [← Finset.prod_mul_distrib]
    conv_rhs => rw [show (1 : ℂ[X]) = ∏ _ : Fin n, (1 : ℂ[X]) by simp]
    refine eqUpTo_prod Finset.univ n _ _ fun i _ k hk ↦ ?_
    have hterm : ∑ m ∈ Finset.range (n + 1), Polynomial.C ((ω ^ i.val) ^ m) * Polynomial.X ^ m =
        ∑ m ∈ Finset.range (n + 1), (Polynomial.C (ω ^ i.val) * Polynomial.X) ^ m :=
      Finset.sum_congr rfl fun m _ ↦ by rw [mul_pow, map_pow]
    rw [hterm, mul_comm (1 - _), geom_sum_mul_neg, mul_pow, ← map_pow, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [show k ≠ n + 1 by omega]
  have hAC : EqUpTo n (A * C) 1 := by
    have hexp : A * C =
        Polynomial.expand ℂ d ((1 - Polynomial.X) ^ (q - 1 + 1) * negBinomTrunc (q - 1) q) := by
      rw [map_mul, map_pow, map_sub, map_one, Polynomial.expand_X, Nat.sub_add_cancel hq_pos,
        ← prod_one_sub_pow_mul_X_fin hd hdvd hω]
    rw [hexp]
    have hbase := eqUpTo_one_sub_X_pow_mul_negBinomTrunc (q - 1) q
    intro k hk
    rw [Polynomial.coeff_expand hd]
    by_cases hdk : d ∣ k
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdk h,
        hbase (k / d) (Nat.div_le_div_right hk), Polynomial.coeff_one, Polynomial.coeff_one]
      obtain ⟨m, rfl⟩ := hdk
      rw [Nat.mul_div_cancel_left m hd]
      simp [hd.ne']
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdk, Polynomial.coeff_one]
      simp [show k ≠ 0 from fun h0 ↦ hdk (h0 ▸ dvd_zero d)]
  rw [coeff_eq_of_eqUpTo_mul_one hAB hAC]
  dsimp only [C]
  rw [Polynomial.coeff_expand hd, ite_eq_left_iff.mpr fun h ↦ absurd hdvd h,
    coeff_negBinomTrunc (q - 1) q q, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
    show q - 1 + q = 2 * q - 1 by omega]

/-- **Brualdi–Newman theorem** (natural-number form): for $n > 0$,
$n \, F(n) = \sum_{d \mid n} \binom{2d - 1}{d} \varphi(n / d)$. -/
theorem mul_congruenceWeakCompositionCount_eq {n : ℕ} (hn : 0 < n) :
    n * congruenceWeakCompositionCount n =
      ∑ d ∈ n.divisors, Nat.choose (2 * d - 1) d * Nat.totient (n / d) := by
  set ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  let F : ℂ → ℂ := fun ω ↦
    ∑ x ∈ Finset.CountingToolbox.weakCompositions n n, ∏ i : Fin n, (ω ^ i.val) ^ x i
  have hfilt_eq : congruenceWeakCompositions n =
      (Finset.CountingToolbox.weakCompositions n n).filter
        (fun x ↦ n ∣ ∑ i : Fin n, i.val * x i) := by
    rw [congruenceWeakCompositions_def]
    exact Finset.filter_congr fun x _ ↦ Nat.dvd_iff_mod_eq_zero.symm
  have hfilter : ((n * congruenceWeakCompositionCount n : ℕ) : ℂ) =
      ∑ t ∈ Finset.range n, F (ζ ^ t) := by
    rw [Nat.cast_mul, congruenceWeakCompositionCount_def, hfilt_eq, Finset.card_filter,
      Nat.cast_sum, Finset.mul_sum]
    have hterm : ∀ x ∈ Finset.CountingToolbox.weakCompositions n n,
        (n : ℂ) * ((if n ∣ ∑ i : Fin n, i.val * x i then 1 else 0 : ℕ) : ℂ) =
          ∑ t ∈ Finset.range n, ∏ i : Fin n, ((ζ ^ t) ^ i.val) ^ x i := fun x _ ↦ by
      have hpow : ∀ t : ℕ, ∏ i : Fin n, ((ζ ^ t) ^ i.val) ^ x i =
          (ζ ^ t) ^ (∑ i : Fin n, i.val * x i) := fun t ↦ by
        simp_rw [← pow_mul (ζ ^ t)]
        exact Finset.prod_pow_eq_pow_sum Finset.univ (fun i : Fin n ↦ i.val * x i) (ζ ^ t)
      simp_rw [hpow]
      rw [sum_pow_root_of_unity hζ]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hroots : ∑ t ∈ Finset.range n, F (ζ ^ t) =
      ∑ d ∈ n.divisors, ∑ ω ∈ primitiveRoots d ℂ, F ω := by
    have h1 : ∑ t ∈ Finset.range n, F (ζ ^ t) =
        ∑ ω ∈ Polynomial.nthRootsFinset n (1 : ℂ), F ω := by
      rw [nthRootsFinset_eq_image_range hn hζ, Finset.sum_image]
      exact fun a ha b hb hab ↦ hζ.pow_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
    rw [h1, IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots, Finset.sum_biUnion]
    exact fun d₁ _ d₂ _ hne ↦ IsPrimitiveRoot.disjoint hne
  have hdiv_sum : ∑ d ∈ n.divisors, ∑ ω ∈ primitiveRoots d ℂ, F ω =
      ∑ d ∈ n.divisors, (Nat.choose (2 * d - 1) d : ℂ) * (Nat.totient (n / d) : ℂ) := by
    have h1 : ∑ d ∈ n.divisors, ∑ ω ∈ primitiveRoots d ℂ, F ω =
        ∑ d ∈ n.divisors, (Nat.totient d : ℂ) * (Nat.choose (2 * (n / d) - 1) (n / d) : ℂ) :=
      Finset.sum_congr rfl fun d hd ↦ by
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        have hconst : ∀ ω ∈ primitiveRoots d ℂ,
            F ω = (Nat.choose (2 * (n / d) - 1) (n / d) : ℂ) := fun ω hω ↦
          sum_weakCompositions_primitiveRoot hn (Nat.dvd_of_mem_divisors hd)
            ((mem_primitiveRoots hd_pos).mp hω)
        rw [Finset.sum_congr rfl hconst, Finset.sum_const,
          IsPrimitiveRoot.card_primitiveRoots (Complex.isPrimitiveRoot_exp d hd_pos.ne'),
          nsmul_eq_mul]
    let g : ℕ → ℕ → ℂ := fun a b ↦ (Nat.totient a : ℂ) * (Nat.choose (2 * b - 1) b : ℂ)
    refine h1.trans (((Nat.sum_divisorsAntidiagonal g (n := n)).symm.trans
      (Nat.sum_divisorsAntidiagonal' g (n := n))).trans (Finset.sum_congr rfl fun d _ ↦ ?_))
    dsimp only [g]
    ring
  have hcomplex : ((n * congruenceWeakCompositionCount n : ℕ) : ℂ) =
      ((∑ d ∈ n.divisors, Nat.choose (2 * d - 1) d * Nat.totient (n / d) : ℕ) : ℂ) := by
    rw [hfilter, hroots, hdiv_sum, Nat.cast_sum]
    exact Finset.sum_congr rfl fun d _ ↦ (Nat.cast_mul _ _).symm
  exact Nat.cast_injective hcomplex

/-- **Brualdi–Newman theorem** over $\mathbb{R}$: for $n > 0$,
$F(n) = \frac{1}{n} \sum_{d \mid n} \binom{2d - 1}{d} \varphi(n / d)$. -/
theorem congruenceWeakCompositionCount_eq {n : ℕ} (hn : 0 < n) :
    (congruenceWeakCompositionCount n : ℝ) =
      (1 / (n : ℝ)) *
        ∑ d ∈ n.divisors, (Nat.choose (2 * d - 1) d : ℝ) * (Nat.totient (n / d) : ℝ) := by
  have hnat := congrArg (Nat.cast (R := ℝ)) (mul_congruenceWeakCompositionCount_eq hn)
  push_cast at hnat
  rwa [one_div, eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.mpr hn.ne')]

/-- Concrete verification $F(3) = 4$, witnessing $(3, 0, 0)$, $(0, 3, 0)$, $(0, 0, 3)$,
and $(1, 1, 1)$. -/
theorem congruenceWeakCompositionCount_three : congruenceWeakCompositionCount 3 = 4 := by
  have h := mul_congruenceWeakCompositionCount_eq (n := 3) (by decide)
  have hsum :
      ∑ d ∈ (3 : ℕ).divisors, Nat.choose (2 * d - 1) d * Nat.totient (3 / d) = 12 := by
    decide
  omega

end Combinatorics
