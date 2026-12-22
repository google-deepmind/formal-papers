/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Sieve.LinearFormSieve
public import PaperLib.NumberTheory.Sieve.SelbergMultiplicative

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient

/-!
# Dimension-Three Selberg Sieve Bounds and Uniform Three-Linear-Form Upper Bounds

Cubic hyperbola lower bounds for squarefree reciprocal products, the dimension-three ($\kappa = 3$)
Selberg denominator lower bound under `Nat.HasSelbergPrimeDensity`, and explicit
discriminant-uniform Selberg $\Lambda^2$ upper bounds for three integer linear forms
$L_i(n) = a_i n + b_i$ ($i = 0, 1, 2$). All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Nat.threeFormSiftingProd`: three-form sifting product
  $P_3(E_0, z) = \prod_{1 \le p \le z,\, p \text{ prime},\, p \nmid 6 E_0} p$.

## Main results

- `PaperLib.Finset.cube_sum_squarefree_prod_inv_sub_one_le`: cubic hyperbola inequality comparing
  the cube of $\sum_{1 \le d < y} \prod_{p \mid d} (p - 1)^{-1}$ over squarefree $d$ coprime to $S$
  against the dimension-three model factor $(3 p^2 - 3 p + 1) / (p - 1)^3$.
- `PaperLib.Nat.hasSelbergPrimeDensity_three_div_nat`,
  `PaperLib.Nat.HasSelbergPrimeDensity.exists_pos_mul_log_cube_le_sum_selberg`: dimension-three
  ($\kappa = 3$) logarithmic lower bound $c (\log z)^3 \le \sum_{d \mid P,\, d < z} h(d)$.
- `PaperLib.Nat.squarefree_threeFormSiftingProd`,
  `PaperLib.Nat.prime_dvd_threeFormSiftingProd_iff`,
  `PaperLib.Nat.five_le_of_prime_dvd_threeFormSiftingProd`: squarefreeness and prime-divisor
  characterizations for `PaperLib.Nat.threeFormSiftingProd`.
- `PaperLib.Int.linearFormSolutionCount_eq_of_prime`,
  `PaperLib.Int.linearFormSolutionCount_three_eq_three_of_prime`,
  `PaperLib.Int.linearFormSolutionCount_three_eq_tauThree`: exact local root count $\rho(p) = g$
  away from the linear-form discriminant and squarefree evaluation $\rho(d) = \tau_3(d)$.
- `PaperLib.Nat.three_mul_sq_sub_three_mul_add_one_div_cube_le`,
  `PaperLib.Int.totient_div_cube_mul_log_add_one_cube_le_selbergSum_three`,
  `PaperLib.Int.totient_div_cube_mul_log_cube_le_selbergSum_three`: pointwise Euler-factor
  domination and explicit cubic logarithmic lower bounds on the three-form Selberg denominator.
- `PaperLib.Nat.sum_Icc_tauThree_div_le`,
  `PaperLib.Int.sum_divisors_threeFormSiftingProd_lcm_le`: $\tau_3$-harmonic upper bound and
  remainder double-sum estimate.
- `PaperLib.Int.linearFormsSiftedCount_three_le`,
  `PaperLib.Int.linearFormsPrimeCount_three_le`: explicit universal Selberg upper bounds for three
  integer linear forms with nonzero discriminant.

## References

- J. Friedlander and H. Iwaniec, *Opera de Cribro*, Amer. Math. Soc. Colloq. Publ. **57**,
  American Mathematical Society, 2010, `doi:10.1090/coll/057`.
- M. B. Nathanson, *Additive Number Theory: The Classical Bases*, Graduate Texts in Mathematics
  **164**, Springer, 1996, `doi:10.1007/978-1-4757-3845-2`.
- A. Selberg, *Lectures on sieves*, in *Collected Papers*, Vol. II, World Scientific, 2002,
  `doi:10.1142/9789812776600_0013`.
* Alex Kontorovich, Xin Zhang, *On the Local-Global Conjecture for Combinatorial Period Lengths
  of Closed Billiards on the Regular Pentagon*, arXiv:2409.10682 (2024) (source licensed under
  CC BY 4.0).

## Tags

Selberg sieve, dimension three, linear forms, sifting, prime tuples, divisor function
-/

public section

namespace PaperLib

namespace Finset

private lemma sum_cube_eq_sum_triple {α : Type*} (s : _root_.Finset α) (f : α → ℝ) :
    (∑ d ∈ s, f d) ^ 3 = ∑ t ∈ s ×ˢ s ×ˢ s, f t.1 * f t.2.1 * f t.2.2 := by
  symm
  rw [_root_.Finset.sum_product]
  simp_rw [_root_.Finset.sum_product, mul_assoc, ← _root_.Finset.mul_sum,
    ← _root_.Finset.sum_mul]
  ring

private lemma squarefree_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (a.lcm b) := by
  have hlcm0 : a.lcm b ≠ 0 := _root_.Nat.lcm_ne_zero ha.ne_zero hb.ne_zero
  refine _root_.Nat.squarefree_iff_prime_squarefree.mpr fun p hp hpp ↦ ?_
  have hfac : 2 ≤ (a.lcm b).factorization p :=
    (hp.pow_dvd_iff_le_factorization hlcm0).mp (by simpa [sq] using hpp)
  rw [_root_.Nat.factorization_lcm ha.ne_zero hb.ne_zero, Finsupp.sup_apply] at hfac
  have := ha.natFactorization_le_one p
  have := hb.natFactorization_le_one p
  omega

private lemma prime_dvd_prod_attach_ite_iff {S : _root_.Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (P : ∀ p ∈ S, Bool) {q : ℕ} (hq : q ∈ S) :
    q ∣ (∏ p ∈ S.attach, if P p.val p.property then p.val else 1) ↔ P q hq = true := by
  have hq_pr : q.Prime := hS q hq
  refine ⟨fun hdvd ↦ ?_, fun htrue ↦ ?_⟩
  · rcases (hq_pr.prime.dvd_finsetProd_iff _).mp hdvd with ⟨⟨p, hp⟩, _, hqp⟩
    cases hP : P p hp
    · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hqp
      exact (hq_pr.not_dvd_one hqp).elim
    · simp only [hP, ↓reduceIte] at hqp
      have hpq : q = p := ((hS p hp).dvd_iff_eq hq_pr.ne_one).mp hqp |>.symm
      subst hpq; exact hP
  · have hmem : (⟨q, hq⟩ : {p // p ∈ S}) ∈ S.attach := _root_.Finset.mem_attach S ⟨q, hq⟩
    have hdvd := _root_.Finset.dvd_prod_of_mem
      (fun p : {p // p ∈ S} ↦ if P p.val p.property then p.val else 1) hmem
    simpa [htrue] using hdvd

private lemma prod_attach_ite_dvd_prod {S : _root_.Finset ℕ} (P : ∀ p ∈ S, Bool) :
    (∏ p ∈ S.attach, if P p.val p.property then p.val else 1) ∣ ∏ p ∈ S, p := by
  rw [← _root_.Finset.prod_attach S (fun p ↦ p)]
  refine _root_.Finset.prod_dvd_prod_of_dvd _ _ fun p _ ↦ ?_
  by_cases h : P p.val p.property = true <;> simp [h]

private def maskProd (S : _root_.Finset ℕ) (sel : Bool × Bool × Bool → Bool)
    (f : ∀ p ∈ S, Bool × Bool × Bool) : ℕ :=
  ∏ p ∈ S.attach, if sel (f p.val p.property) then p.val else 1

private lemma maskProd_dvd {m : ℕ} (hm_sq : Squarefree m) (sel : Bool × Bool × Bool → Bool)
    (f : ∀ p ∈ m.primeFactors, Bool × Bool × Bool) :
    maskProd m.primeFactors sel f ∣ m :=
  (prod_attach_ite_dvd_prod (fun p hp ↦ sel (f p hp))).trans
    (dvd_of_eq (_root_.Nat.prod_primeFactors_of_squarefree hm_sq))

private lemma mem_primeFactors_maskProd_iff {m : ℕ} (hm_sq : Squarefree m)
    (sel : Bool × Bool × Bool → Bool) (f : ∀ p ∈ m.primeFactors, Bool × Bool × Bool) (q : ℕ) :
    q ∈ (maskProd m.primeFactors sel f).primeFactors ↔
      ∃ hq : q ∈ m.primeFactors, sel (f q hq) = true := by
  have hdvd : maskProd m.primeFactors sel f ∣ m := maskProd_dvd hm_sq sel f
  have hne : maskProd m.primeFactors sel f ≠ 0 := ne_zero_of_dvd_ne_zero hm_sq.ne_zero hdvd
  have hS : ∀ p ∈ m.primeFactors, p.Prime := fun _ hp ↦ _root_.Nat.prime_of_mem_primeFactors hp
  refine ⟨fun hq ↦ ?_, fun ⟨hq, ht⟩ ↦ ?_⟩
  · have hqS : q ∈ m.primeFactors := _root_.Nat.primeFactors_mono hdvd hm_sq.ne_zero hq
    exact ⟨hqS, (prime_dvd_prod_attach_ite_iff hS (fun p hp ↦ sel (f p hp)) hqS).mp
      (_root_.Nat.dvd_of_mem_primeFactors hq)⟩
  · exact _root_.Nat.mem_primeFactors.mpr ⟨hS q hq,
      (prime_dvd_prod_attach_ite_iff hS (fun p hp ↦ sel (f p hp)) hq).mpr ht, hne⟩

private lemma prod_primeFactors_maskProd {m : ℕ} (hm_sq : Squarefree m) (x : ℕ → ℝ)
    (sel : Bool × Bool × Bool → Bool) (f : ∀ p ∈ m.primeFactors, Bool × Bool × Bool) :
    (∏ q ∈ (maskProd m.primeFactors sel f).primeFactors, x q) =
      ∏ p ∈ m.primeFactors.attach, if sel (f p.val p.property) then x p.val else 1 := by
  rw [← _root_.Finset.prod_filter
    (p := fun p : {p // p ∈ m.primeFactors} ↦ sel (f p.val p.property) = true)]
  refine (_root_.Finset.prod_bij (fun p _ ↦ p.val)
    (fun p hp ↦ (mem_primeFactors_maskProd_iff hm_sq sel f p.val).mpr
      ⟨p.property, (_root_.Finset.mem_filter.mp hp).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun q hq ↦ by
      rcases (mem_primeFactors_maskProd_iff hm_sq sel f q).mp hq with ⟨hqS, ht⟩
      exact ⟨⟨q, hqS⟩, _root_.Finset.mem_filter.mpr
        ⟨_root_.Finset.mem_attach m.primeFactors ⟨q, hqS⟩, ht⟩, rfl⟩)
    fun _ _ ↦ rfl).symm

private lemma sum_lcm_triple_eq_prod {m : ℕ} (hm_sq : Squarefree m) (x : ℕ → ℝ) :
    (∑ t ∈ (m.divisors ×ˢ m.divisors ×ˢ m.divisors).filter
        (fun t : ℕ × ℕ × ℕ ↦ (t.1.lcm t.2.1).lcm t.2.2 = m),
      (∏ p ∈ t.1.primeFactors, x p) * (∏ p ∈ t.2.1.primeFactors, x p) *
        (∏ p ∈ t.2.2.primeFactors, x p)) =
      ∏ p ∈ m.primeFactors, (3 * x p + 3 * x p ^ 2 + x p ^ 3) := by
  classical
  let S : _root_.Finset ℕ := m.primeFactors
  have hS : ∀ p ∈ S, p.Prime := fun _ hp ↦ _root_.Nat.prime_of_mem_primeFactors hp
  have hprodS : (∏ p ∈ S, p) = m := _root_.Nat.prod_primeFactors_of_squarefree hm_sq
  -- Step 1: Expand the local product over nonempty boolean indicator triples on `S`.
  let T : _root_.Finset (Bool × Bool × Bool) := _root_.Finset.univ.erase (false, false, false)
  let w : ℝ → Bool × Bool × Bool → ℝ := fun r b ↦
    (if b.1 then r else 1) * (if b.2.1 then r else 1) * (if b.2.2 then r else 1)
  have hw_sum : ∀ r : ℝ, (∑ b ∈ T, w r b) = 3 * r + 3 * r ^ 2 + r ^ 3 := fun r ↦ by
    have hT : T = {(true, false, false), (false, true, false), (false, false, true),
        (true, true, false), (true, false, true), (false, true, true), (true, true, true)} := by
      decide
    rw [hT]
    simp only [_root_.Finset.sum_insert, _root_.Finset.sum_singleton, _root_.Finset.mem_insert,
      _root_.Finset.mem_singleton, Prod.mk.injEq, Bool.true_eq_false, Bool.false_eq_true,
      and_false, false_and, or_self, not_false_eq_true, w, ↓reduceIte]
    ring
  rw [_root_.Finset.prod_congr rfl fun p _ ↦ (hw_sum (x p)).symm, _root_.Finset.prod_sum]
  -- Step 2: Biject indicator functions `f : ∀ p ∈ S, T` onto lcm-`m` divisor triples.
  let Φ : (∀ p ∈ S, Bool × Bool × Bool) → ℕ × ℕ × ℕ :=
    fun f ↦ (maskProd S (fun b ↦ b.1) f, maskProd S (fun b ↦ b.2.1) f,
      maskProd S (fun b ↦ b.2.2) f)
  refine (_root_.Finset.sum_bij (fun f _ ↦ Φ f) (fun f hf ↦ ?_) (fun f₁ _ f₂ _ heq ↦ ?_)
    (fun t ht ↦ ?_) fun f _ ↦ ?_).symm
  · dsimp only [Φ]
    refine _root_.Finset.mem_filter.mpr ⟨_root_.Finset.mem_product.mpr ⟨_root_.Nat.mem_divisors.mpr
      ⟨maskProd_dvd hm_sq (fun b ↦ b.1) f, hm_sq.ne_zero⟩, _root_.Finset.mem_product.mpr
        ⟨_root_.Nat.mem_divisors.mpr ⟨maskProd_dvd hm_sq (fun b ↦ b.2.1) f, hm_sq.ne_zero⟩,
          _root_.Nat.mem_divisors.mpr
            ⟨maskProd_dvd hm_sq (fun b ↦ b.2.2) f, hm_sq.ne_zero⟩⟩⟩, ?_⟩
    let L := ((maskProd S (fun b ↦ b.1) f).lcm (maskProd S (fun b ↦ b.2.1) f)).lcm
      (maskProd S (fun b ↦ b.2.2) f)
    have hLm : L ∣ m := _root_.Nat.lcm_dvd
      (_root_.Nat.lcm_dvd (maskProd_dvd hm_sq (fun b ↦ b.1) f)
        (maskProd_dvd hm_sq (fun b ↦ b.2.1) f))
      (maskProd_dvd hm_sq (fun b ↦ b.2.2) f)
    have hL_sq : Squarefree L := hm_sq.squarefree_of_dvd hLm
    change L = m
    rw [← _root_.Nat.prod_primeFactors_of_squarefree hL_sq, ← hprodS]
    refine congrArg (fun s : _root_.Finset ℕ ↦ ∏ p ∈ s, p) (_root_.Finset.Subset.antisymm
      (_root_.Nat.primeFactors_mono hLm hm_sq.ne_zero) fun q hq ↦ ?_)
    have hqT : f q hq ∈ T := _root_.Finset.mem_pi.mp hf q hq
    have hne : f q hq ≠ (false, false, false) := (_root_.Finset.mem_erase.mp hqT).1
    have hq_or : (f q hq).1 = true ∨ (f q hq).2.1 = true ∨ (f q hq).2.2 = true := by
      rcases hfq : f q hq with ⟨b₁, b₂, b₃⟩
      cases b₁ <;> cases b₂ <;> cases b₃ <;> simp [hfq] at hne ⊢
    have hqL : q ∣ L := by
      rcases hq_or with h1 | h2 | h3
      · exact ((prime_dvd_prod_attach_ite_iff hS (fun p hp ↦ (f p hp).1) hq).mpr h1).trans
          ((_root_.Nat.dvd_lcm_left _ _).trans (_root_.Nat.dvd_lcm_left _ _))
      · exact ((prime_dvd_prod_attach_ite_iff hS (fun p hp ↦ (f p hp).2.1) hq).mpr h2).trans
          ((_root_.Nat.dvd_lcm_right _ _).trans (_root_.Nat.dvd_lcm_left _ _))
      · exact ((prime_dvd_prod_attach_ite_iff hS (fun p hp ↦ (f p hp).2.2) hq).mpr h3).trans
          (_root_.Nat.dvd_lcm_right _ _)
    exact _root_.Nat.mem_primeFactors.mpr ⟨hS q hq, hqL, hL_sq.ne_zero⟩
  · funext q hq
    have h1 : maskProd S (fun b ↦ b.1) f₁ = maskProd S (fun b ↦ b.1) f₂ :=
      congrArg Prod.fst heq
    have h2 : maskProd S (fun b ↦ b.2.1) f₁ = maskProd S (fun b ↦ b.2.1) f₂ :=
      congrArg (fun y ↦ y.2.1) heq
    have h3 : maskProd S (fun b ↦ b.2.2) f₁ = maskProd S (fun b ↦ b.2.2) f₂ :=
      congrArg (fun y ↦ y.2.2) heq
    dsimp only [maskProd] at h1 h2 h3
    have hb1 : (f₁ q hq).1 = (f₂ q hq).1 := Bool.eq_iff_iff.mpr <| by
      rw [← prime_dvd_prod_attach_ite_iff hS (fun p hp ↦ (f₁ p hp).1) hq, h1,
        prime_dvd_prod_attach_ite_iff hS (fun p hp ↦ (f₂ p hp).1) hq]
    have hb2 : (f₁ q hq).2.1 = (f₂ q hq).2.1 := Bool.eq_iff_iff.mpr <| by
      rw [← prime_dvd_prod_attach_ite_iff hS (fun p hp ↦ (f₁ p hp).2.1) hq, h2,
        prime_dvd_prod_attach_ite_iff hS (fun p hp ↦ (f₂ p hp).2.1) hq]
    have hb3 : (f₁ q hq).2.2 = (f₂ q hq).2.2 := Bool.eq_iff_iff.mpr <| by
      rw [← prime_dvd_prod_attach_ite_iff hS (fun p hp ↦ (f₁ p hp).2.2) hq, h3,
        prime_dvd_prod_attach_ite_iff hS (fun p hp ↦ (f₂ p hp).2.2) hq]
    exact Prod.ext hb1 (Prod.ext hb2 hb3)
  · rcases _root_.Finset.mem_filter.mp ht with ⟨ht_prod, hlcm⟩
    rcases _root_.Finset.mem_product.mp ht_prod with ⟨hd1, hd23⟩
    rcases _root_.Finset.mem_product.mp hd23 with ⟨hd2, hd3⟩
    have h1m := _root_.Nat.dvd_of_mem_divisors hd1
    have h2m := _root_.Nat.dvd_of_mem_divisors hd2
    have h3m := _root_.Nat.dvd_of_mem_divisors hd3
    let f : ∀ p ∈ S, Bool × Bool × Bool :=
      fun p _ ↦ (decide (p ∣ t.1), decide (p ∣ t.2.1), decide (p ∣ t.2.2))
    refine ⟨f, _root_.Finset.mem_pi.mpr fun p hp ↦ _root_.Finset.mem_erase.mpr
      ⟨?_, _root_.Finset.mem_univ _⟩, ?_⟩
    · intro hfff
      have h1f : ¬ p ∣ t.1 := of_decide_eq_false (congrArg Prod.fst hfff)
      have h2f : ¬ p ∣ t.2.1 := of_decide_eq_false (congrArg (fun y ↦ y.2.1) hfff)
      have h3f : ¬ p ∣ t.2.2 := of_decide_eq_false (congrArg (fun y ↦ y.2.2) hfff)
      have hpm : p ∣ (t.1.lcm t.2.1).lcm t.2.2 :=
        hlcm.symm ▸ _root_.Nat.dvd_of_mem_primeFactors hp
      have hmul : (t.1.lcm t.2.1).lcm t.2.2 ∣ t.1 * t.2.1 * t.2.2 :=
        (_root_.Nat.lcm_dvd_mul _ _).trans (mul_dvd_mul_right (_root_.Nat.lcm_dvd_mul _ _) _)
      have hpr := hS p hp
      rcases hpr.dvd_mul.mp (hpm.trans hmul) with h12 | h3
      · exact (hpr.dvd_mul.mp h12).elim h1f h2f
      · exact h3f h3
    · have hcomp : ∀ (sel : Bool × Bool × Bool → Bool) (d : ℕ), d ∣ m →
          (∀ q (hq : q ∈ S), sel (f q hq) = decide (q ∣ d)) → maskProd S sel f = d :=
        fun sel d hdm hsel ↦ by
        rw [← _root_.Nat.prod_primeFactors_of_squarefree
            (hm_sq.squarefree_of_dvd (maskProd_dvd hm_sq sel f)),
          ← _root_.Nat.prod_primeFactors_of_squarefree (hm_sq.squarefree_of_dvd hdm)]
        refine congrArg (fun s : _root_.Finset ℕ ↦ ∏ p ∈ s, p) (_root_.Finset.ext fun q ↦ ?_)
        rw [mem_primeFactors_maskProd_iff hm_sq sel f q]
        refine ⟨fun ⟨hqS, htrue⟩ ↦ ?_, fun hqd ↦ ?_⟩
        · rw [hsel q hqS, decide_eq_true_eq] at htrue
          exact _root_.Nat.mem_primeFactors.mpr
            ⟨hS q hqS, htrue, (hm_sq.squarefree_of_dvd hdm).ne_zero⟩
        · have hqS : q ∈ S := _root_.Nat.primeFactors_mono hdm hm_sq.ne_zero hqd
          exact ⟨hqS, by
            rw [hsel q hqS, decide_eq_true_eq]; exact _root_.Nat.dvd_of_mem_primeFactors hqd⟩
      exact Prod.ext (hcomp (fun b ↦ b.1) t.1 h1m fun _ _ ↦ rfl)
        (Prod.ext (hcomp (fun b ↦ b.2.1) t.2.1 h2m fun _ _ ↦ rfl)
          (hcomp (fun b ↦ b.2.2) t.2.2 h3m fun _ _ ↦ rfl))
  · dsimp only [Φ, w]
    rw [prod_primeFactors_maskProd hm_sq x (fun b ↦ b.1) f,
      prod_primeFactors_maskProd hm_sq x (fun b ↦ b.2.1) f,
      prod_primeFactors_maskProd hm_sq x (fun b ↦ b.2.2) f,
      ← _root_.Finset.prod_mul_distrib, ← _root_.Finset.prod_mul_distrib]

/-- Cubic hyperbola lower bound for the $\kappa = 3$ model factor on squarefree integers coprime
to a finite set $S$ of primes. -/
theorem cube_sum_squarefree_prod_inv_sub_one_le {S : _root_.Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (y : ℝ) :
    (∑ d ∈ (_root_.Finset.Ico 1 ⌈y⌉₊).filter
        (fun d : ℕ ↦ Squarefree d ∧ ∀ p ∈ S, ¬ p ∣ d),
      ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 1))) ^ 3 ≤
    ∑ m ∈ (_root_.Finset.Ico 1 ⌈y ^ 3⌉₊).filter
        (fun m : ℕ ↦ Squarefree m ∧ ∀ p ∈ S, ¬ p ∣ m),
      ∏ p ∈ m.primeFactors, ((3 * (p : ℝ) ^ 2 - 3 * (p : ℝ) + 1) / ((p : ℝ) - 1) ^ 3) := by
  -- Step 1: Handle the degenerate range `y ≤ 0` where the left-hand sum is empty.
  by_cases hy : y ≤ 0
  · rw [_root_.Nat.ceil_eq_zero.mpr hy]
    simp only [_root_.Finset.Ico_eq_empty_of_le (_root_.Nat.zero_le 1),
      _root_.Finset.filter_empty, _root_.Finset.sum_empty, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    refine _root_.Finset.sum_nonneg fun m _ ↦ _root_.Finset.prod_nonneg fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (_root_.Nat.prime_of_mem_primeFactors hp).two_le
    exact div_nonneg (by nlinarith) (pow_nonneg (by linarith) 3)
  -- Step 2: Expand the cube over triples `(t.1, t.2.1, t.2.2)` and fiber by `lcm`.
  let Dy := (_root_.Finset.Ico 1 ⌈y⌉₊).filter fun d : ℕ ↦ Squarefree d ∧ ∀ p ∈ S, ¬ p ∣ d
  let f₁ : ℕ → ℝ := fun d ↦ ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 1))
  rw [sum_cube_eq_sum_triple Dy f₁, ← _root_.Finset.sum_fiberwise_of_maps_to
    (t := (_root_.Finset.Ico 1 ⌈y ^ 3⌉₊).filter
      fun m : ℕ ↦ Squarefree m ∧ ∀ p ∈ S, ¬ p ∣ m)
    (g := fun t : ℕ × ℕ × ℕ ↦ (t.1.lcm t.2.1).lcm t.2.2) fun t ht ↦ ?_]
  -- Step 3: Enlarge each fiber to all divisor triples of `m` and evaluate the Euler factor.
  · refine _root_.Finset.sum_le_sum fun m hm ↦ ?_
    have hm_sq := (_root_.Finset.mem_filter.mp hm).2.1
    have hf₁_nn : ∀ d, 0 ≤ f₁ d := fun d ↦ _root_.Finset.prod_nonneg fun p hp ↦
      div_nonneg zero_le_one
        (by linarith [(show (2 : ℝ) ≤ p by
          exact_mod_cast (_root_.Nat.prime_of_mem_primeFactors hp).two_le)])
    have hsub : (Dy ×ˢ Dy ×ˢ Dy).filter (fun t : ℕ × ℕ × ℕ ↦ (t.1.lcm t.2.1).lcm t.2.2 = m) ⊆
        (m.divisors ×ˢ m.divisors ×ˢ m.divisors).filter
          fun t : ℕ × ℕ × ℕ ↦ (t.1.lcm t.2.1).lcm t.2.2 = m := fun t ht ↦ by
      have hlcm := (_root_.Finset.mem_filter.mp ht).2
      exact _root_.Finset.mem_filter.mpr ⟨_root_.Finset.mem_product.mpr
        ⟨_root_.Nat.mem_divisors.mpr
            ⟨hlcm ▸ (_root_.Nat.dvd_lcm_left _ _).trans (_root_.Nat.dvd_lcm_left _ _),
              hm_sq.ne_zero⟩,
          _root_.Finset.mem_product.mpr
            ⟨_root_.Nat.mem_divisors.mpr
                ⟨hlcm ▸ (_root_.Nat.dvd_lcm_right _ _).trans (_root_.Nat.dvd_lcm_left _ _),
                  hm_sq.ne_zero⟩,
              _root_.Nat.mem_divisors.mpr
                ⟨hlcm ▸ _root_.Nat.dvd_lcm_right _ _, hm_sq.ne_zero⟩⟩⟩, hlcm⟩
    refine (_root_.Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦
      mul_nonneg (mul_nonneg (hf₁_nn t.1) (hf₁_nn t.2.1)) (hf₁_nn t.2.2)).trans ?_
    rw [sum_lcm_triple_eq_prod hm_sq (fun p ↦ 1 / ((p : ℝ) - 1))]
    refine le_of_eq (_root_.Finset.prod_congr rfl fun p hp ↦ ?_)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (_root_.Nat.prime_of_mem_primeFactors hp).two_le
    field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]; ring
  · rcases _root_.Finset.mem_product.mp ht with ⟨ht1, ht23⟩
    rcases _root_.Finset.mem_product.mp ht23 with ⟨ht2, ht3⟩
    rcases _root_.Finset.mem_filter.mp ht1 with ⟨hI1, hsq1, hS1⟩
    rcases _root_.Finset.mem_filter.mp ht2 with ⟨hI2, hsq2, hS2⟩
    rcases _root_.Finset.mem_filter.mp ht3 with ⟨hI3, hsq3, hS3⟩
    rcases _root_.Finset.mem_Ico.mp hI1 with ⟨h1_1, h1_lt⟩
    rcases _root_.Finset.mem_Ico.mp hI2 with ⟨h1_2, h2_lt⟩
    rcases _root_.Finset.mem_Ico.mp hI3 with ⟨h1_3, h3_lt⟩
    have hlcm_sq : Squarefree ((t.1.lcm t.2.1).lcm t.2.2) :=
      squarefree_lcm (squarefree_lcm hsq1 hsq2) hsq3
    have hlcm_dvd : (t.1.lcm t.2.1).lcm t.2.2 ∣ t.1 * t.2.1 * t.2.2 :=
      (_root_.Nat.lcm_dvd_mul _ _).trans (mul_dvd_mul_right (_root_.Nat.lcm_dvd_mul _ _) _)
    refine _root_.Finset.mem_filter.mpr ⟨_root_.Finset.mem_Ico.mpr
      ⟨_root_.Nat.one_le_iff_ne_zero.mpr hlcm_sq.ne_zero,
        _root_.Nat.lt_ceil.mpr ((_root_.Nat.cast_le.mpr
          (_root_.Nat.le_of_dvd (mul_pos (mul_pos h1_1 h1_2) h1_3) hlcm_dvd)).trans_lt ?_)⟩,
      hlcm_sq, fun p hpS hpd ↦ ?_⟩
    · rw [_root_.Nat.cast_mul, _root_.Nat.cast_mul, pow_three]
      have h12 : (t.1 : ℝ) * (t.2.1 : ℝ) < y * y :=
        mul_lt_mul'' (_root_.Nat.lt_ceil.mp h1_lt) (_root_.Nat.lt_ceil.mp h2_lt)
          (_root_.Nat.cast_nonneg _) (_root_.Nat.cast_nonneg _)
      exact (mul_lt_mul'' h12 (_root_.Nat.lt_ceil.mp h3_lt)
        (by positivity) (_root_.Nat.cast_nonneg _)).trans_eq (by ring)
    · rcases (hS p hpS).prime.dvd_mul.mp (hpd.trans hlcm_dvd) with h12 | h3
      · exact ((hS p hpS).prime.dvd_mul.mp h12).elim (hS1 p hpS) (hS2 p hpS)
      · exact hS3 p hpS h3

end Finset

namespace Nat

open _root_.Nat (HasSelbergPrimeDensity tauThree tauThree_prime tauThree_mul_of_coprime
  tauThree_eq_three_pow_of_squarefree tauThree_eq_card_triples sum_Icc_inv_le_log_add_one)

/-- Concrete $\kappa = 3$ witness: $g(n) = 3 / n$ outside $\{2, 3\}$. -/
lemma hasSelbergPrimeDensity_three_div_nat :
    HasSelbergPrimeDensity {2, 3} (fun n : ℕ ↦ 3 / (n : ℝ)) 3 0 2 := by
  refine ⟨le_rfl, one_lt_two, fun p hp hp23 ↦ ?_⟩
  simp only [_root_.Finset.mem_insert, _root_.Finset.mem_singleton, not_or] at hp23
  have hp2 := hp.two_le
  exact ⟨div_pos (by norm_num) (by exact_mod_cast hp.pos),
    (div_lt_one (by exact_mod_cast hp.pos)).mpr (by exact_mod_cast (by omega : 3 < p)), by simp⟩

private lemma sum_squarefree_prod_le_sum_selberg_mul_exp
    {S : _root_.Finset ℕ} {g f₀ h : ℕ → ℝ} {κ C θ B z : ℝ} {P : ℕ}
    (hg : HasSelbergPrimeDensity S g κ C θ) (hP : Squarefree P) (hPS : ∀ p ∈ S, ¬ p ∣ P)
    (hh : ∀ d : ℕ, d ∣ P → h d = ∏ p ∈ d.primeFactors, (g p / (1 - g p)))
    (hf₀_nn : ∀ p : ℕ, p.Prime → p ∉ S → 0 ≤ f₀ p)
    (hPz : ∀ p : ℕ, p.Prime → (p : ℝ) < z → p ∉ S → p ∣ P)
    (hB : ∀ (h' : ℕ → ℝ) (z' : ℝ),
      (∀ p : ℕ, p.Prime → (p : ℝ) < z' → p ∉ S → h' p = g p / (1 - g p)) →
      (∑ p ∈ (_root_.Finset.range ⌈z'⌉₊).filter (fun p : ℕ ↦ p.Prime ∧ p ∉ S), |f₀ p - h' p|) ≤
        B) :
    (∑ d ∈ (_root_.Finset.Ico 1 ⌈z⌉₊).filter (fun d : ℕ ↦ Squarefree d ∧ ∀ p ∈ S, ¬ p ∣ d),
      ∏ p ∈ d.primeFactors, f₀ p) ≤
      (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z), h d) * Real.exp B := by
  let gP : ℕ → ℝ := fun p ↦ if p ∣ P then g p else 1 / 2
  let s : BoundingSieve := {
    support := ∅
    prodPrimes := P
    prodPrimes_squarefree := hP
    weights := fun _ ↦ 0
    weights_nonneg := fun _ ↦ le_rfl
    totalMass := 0
    nu := ArithmeticFunction.prodPrimeFactors gP
    nu_mult := by arith_mult
    nu_pos_of_prime := fun p hp hpP ↦ by
      rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
        _root_.Finset.prod_singleton]
      simp [hpP, (hg.2.2 p hp fun hm ↦ hPS p hm hpP).1]
    nu_lt_one_of_prime := fun p hp hpP ↦ by
      rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
        _root_.Finset.prod_singleton]
      simp [hpP, (hg.2.2 p hp fun hm ↦ hPS p hm hpP).2.1]
  }
  have hh_eq : ∀ d : ℕ, d ∣ P → h d = s.selbergTerms d := fun d hdP ↦ by
    have hd_sq : Squarefree d := hP.squarefree_of_dvd hdP
    rw [hh d hdP, BoundingSieve.selbergTerms_apply]
    have hnu_d : s.nu d = ∏ p ∈ d.primeFactors, g p := by
      dsimp [s]
      rw [ArithmeticFunction.prodPrimeFactors_apply hd_sq.ne_zero]
      exact _root_.Finset.prod_congr rfl fun p hp ↦ by
        simp [(_root_.Nat.dvd_of_mem_primeFactors hp).trans hdP]
    have hinv : (∏ p ∈ d.primeFactors, (1 - s.nu p)⁻¹) =
        ∏ p ∈ d.primeFactors, (1 - g p)⁻¹ :=
      _root_.Finset.prod_congr rfl fun p hp ↦ by
        have hp_pr := _root_.Nat.prime_of_mem_primeFactors hp
        dsimp [s]
        rw [ArithmeticFunction.prodPrimeFactors_apply hp_pr.ne_zero, hp_pr.primeFactors,
          _root_.Finset.prod_singleton]
        simp [(_root_.Nat.dvd_of_mem_primeFactors hp).trans hdP]
    rw [hnu_d, hinv, ← _root_.Finset.prod_mul_distrib]
    exact _root_.Finset.prod_congr rfl fun p _ ↦ div_eq_mul_inv (g p) (1 - g p)
  rw [show (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z), h d) = s.selbergStrictSum z from
    _root_.Finset.sum_congr rfl fun d hd ↦
      hh_eq d (_root_.Nat.dvd_of_mem_divisors (_root_.Finset.mem_filter.mp hd).1)]
  exact (s.sum_squarefree_prod_le_selbergStrictSum_mul_exp hf₀_nn hPz).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hB s.selbergTerms z fun p hp hpz hpS ↦ by
      have hpP := hPz p hp hpz hpS
      rw [← hh_eq p hpP, hh p hpP, hp.primeFactors, _root_.Finset.prod_singleton]))
      (_root_.Finset.sum_nonneg fun d hd ↦
        (s.selbergTerms_pos
          (_root_.Nat.dvd_of_mem_divisors (_root_.Finset.mem_filter.mp hd).1)).le))

/-- Dimension-three ($\kappa = 3$) Selberg denominator lower bound
$c (\log z)^3 \le \sum_{d \mid P,\, d < z} h(d)$. -/
theorem HasSelbergPrimeDensity.exists_pos_mul_log_cube_le_sum_selberg
    {S : _root_.Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {g : ℕ → ℝ} {C θ : ℝ}
    (hg : HasSelbergPrimeDensity S g 3 C θ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {P : ℕ}, Squarefree P → (∀ p ∈ S, ¬ p ∣ P) →
      ∀ {h : ℕ → ℝ}, (∀ d : ℕ, d ∣ P → h d = ∏ p ∈ d.primeFactors, (g p / (1 - g p))) →
      ∀ {z : ℝ}, 1 ≤ z → (∀ p : ℕ, p.Prime → (p : ℝ) < z → p ∉ S → p ∣ P) →
      c * (Real.log z) ^ 3 ≤ ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z), h d := by
  -- Step 1: Bound the tail difference between the cubic model factor and `3 / p`.
  let f₀ : ℕ → ℝ := fun p ↦ (3 * (p : ℝ) ^ 2 - 3 * (p : ℝ) + 1) / ((p : ℝ) - 1) ^ 3
  have hf₀_diff : ∀ p : ℕ, p.Prime → p ∉ S → |f₀ p - 3 / (p : ℝ)| ≤ 48 / (p : ℝ) ^ (2 : ℝ) :=
    fun p hp _ ↦ by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hp_pos : (0 : ℝ) < p := by linarith
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hden_pos : 0 < (p : ℝ) * ((p : ℝ) - 1) ^ 3 := mul_pos hp_pos (pow_pos hp1_pos 3)
      have hnum_pos : 0 < 6 * (p : ℝ) ^ 2 - 8 * (p : ℝ) + 3 := by nlinarith
      have hnum_le : 6 * (p : ℝ) ^ 2 - 8 * (p : ℝ) + 3 ≤ 6 * (p : ℝ) ^ 2 := by linarith
      have hden_ge : (p : ℝ) ^ 4 / 8 ≤ (p : ℝ) * ((p : ℝ) - 1) ^ 3 := by
        have hhalf : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
        have hcube : ((p : ℝ) / 2) ^ 3 ≤ ((p : ℝ) - 1) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hhalf 3
        calc (p : ℝ) ^ 4 / 8 = (p : ℝ) * ((p : ℝ) / 2) ^ 3 := by ring
          _ ≤ (p : ℝ) * ((p : ℝ) - 1) ^ 3 := mul_le_mul_of_nonneg_left hcube hp_pos.le
      rw [show f₀ p - 3 / (p : ℝ) = (6 * (p : ℝ) ^ 2 - 8 * (p : ℝ) + 3) /
          ((p : ℝ) * ((p : ℝ) - 1) ^ 3) by
            dsimp [f₀]; field_simp [hp_pos.ne', hp1_pos.ne']; ring,
        abs_of_pos (div_pos hnum_pos hden_pos), Real.rpow_two]
      exact (div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge).trans_eq <| by
        field_simp [hp_pos.ne']; ring
  -- Step 2: Obtain the convergent tail constant `B` and define `c = (E^3 / 27) * exp(-B)`.
  rcases hg.exists_sum_abs_model_sub_le (by norm_num) (by norm_num) hf₀_diff with ⟨B, _, hB⟩
  let E : ℝ := ∏ p ∈ S, (1 - 1 / (p : ℝ))
  have hE_pos : 0 < E := _root_.Finset.prod_pos fun p hp ↦ by
    linarith [one_div_le_one_div_of_le two_pos (by exact_mod_cast (hS p hp).two_le : (2 : ℝ) ≤ p)]
  refine ⟨(E ^ 3 / 27) * Real.exp (-B), by positivity, fun {P} hP hPS {h} hh {z} hz hPz ↦ ?_⟩
  have hf₀_nn : ∀ p : ℕ, p.Prime → p ∉ S → 0 ≤ f₀ p := fun p hp _ ↦ by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    exact div_nonneg (by nlinarith) (pow_nonneg (by linarith) 3)
  -- Step 3: Cube the sifted harmonic bound at `y = z^(1/3)` and compare with `sum h(d)`.
  let y : ℝ := z ^ (1 / 3 : ℝ)
  have hy1 : 1 ≤ y := Real.one_le_rpow hz (by norm_num)
  have hy_cube : y ^ 3 = z := by
    dsimp only [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hz)]
    norm_num
  have h1_chain := (mul_le_mul_of_nonneg_left (Real.log_le_sum_Ico_inv hy1) hE_pos.le).trans
    ((_root_.Finset.prod_one_sub_inv_mul_sum_Ico_le_sum_Ico_coprime S hS y).trans
      (_root_.Finset.sum_Ico_coprime_inv_le_sum_squarefree_prod_inv_sub_one S y))
  have hcube_chain : (E * Real.log y) ^ 3 ≤
      (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z), h d) * Real.exp B :=
    (pow_le_pow_left₀ (mul_nonneg hE_pos.le (Real.log_nonneg hy1)) h1_chain 3).trans
      ((PaperLib.Finset.cube_sum_squarefree_prod_inv_sub_one_le hS y).trans
        ((by rw [hy_cube] :
          (∑ m ∈ (_root_.Finset.Ico 1 ⌈y ^ 3⌉₊).filter
            (fun m : ℕ ↦ Squarefree m ∧ ∀ p ∈ S, ¬ p ∣ m),
            ∏ p ∈ m.primeFactors, f₀ p) = _).le.trans
          (sum_squarefree_prod_le_sum_selberg_mul_exp hg hP hPS hh hf₀_nn hPz hB)))
  calc (E ^ 3 / 27) * Real.exp (-B) * (Real.log z) ^ 3
      = (E * Real.log y) ^ 3 * Real.exp (-B) := by
          dsimp only [y]; rw [Real.log_rpow (zero_lt_one.trans_le hz)]; ring
    _ ≤ ((∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z), h d) * Real.exp B) *
          Real.exp (-B) :=
        mul_le_mul_of_nonneg_right hcube_chain (Real.exp_pos _).le
    _ = ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z), h d := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Sifting product $P_3(E_0, z) = \prod_{1 \le p \le z,\; p\text{ prime},\; p \nmid 6 E_0} p$
for three-linear-form Selberg sieves with discriminant magnitude $E_0$. -/
@[expose] def threeFormSiftingProd (E₀ z : ℕ) : ℕ :=
  ∏ p ∈ (_root_.Finset.Icc 1 z).filter (fun p : ℕ ↦ p.Prime ∧ ¬ p ∣ 6 * E₀), p

/-- Definitional unfolding of `PaperLib.Nat.threeFormSiftingProd`. -/
lemma threeFormSiftingProd_def (E₀ z : ℕ) :
    threeFormSiftingProd E₀ z =
      ∏ p ∈ (_root_.Finset.Icc 1 z).filter (fun p : ℕ ↦ p.Prime ∧ ¬ p ∣ 6 * E₀), p := rfl

/-- At sifting level $z = 0$, `PaperLib.Nat.threeFormSiftingProd` equals $1$. -/
@[simp, grind =] lemma threeFormSiftingProd_zero (E₀ : ℕ) : threeFormSiftingProd E₀ 0 = 1 := by
  simp [threeFormSiftingProd_def]

/-- Being a product of distinct primes, `PaperLib.Nat.threeFormSiftingProd` is squarefree. -/
theorem squarefree_threeFormSiftingProd (E₀ z : ℕ) : Squarefree (threeFormSiftingProd E₀ z) :=
  _root_.Finset.squarefree_prod_of_pairwise_isCoprime
    (fun _ hp _ hq hne ↦ _root_.Nat.coprime_iff_isRelPrime.mp
      ((_root_.Nat.coprime_primes (_root_.Finset.mem_filter.mp hp).2.1
        (_root_.Finset.mem_filter.mp hq).2.1).mpr hne))
    (fun _ hp ↦ (_root_.Finset.mem_filter.mp hp).2.1.squarefree)

/-- Characterization of prime divisibility for `PaperLib.Nat.threeFormSiftingProd`. -/
theorem prime_dvd_threeFormSiftingProd_iff {E₀ z p : ℕ} (hp : p.Prime) :
    p ∣ threeFormSiftingProd E₀ z ↔ p ≤ z ∧ ¬ p ∣ 6 * E₀ := by
  rw [threeFormSiftingProd_def]
  refine ⟨fun hpP ↦ ?_, fun ⟨hpz, hp6⟩ ↦ _root_.Finset.dvd_prod_of_mem id
    (_root_.Finset.mem_filter.mpr ⟨_root_.Finset.mem_Icc.mpr ⟨hp.one_le, hpz⟩, hp, hp6⟩)⟩
  rcases (hp.prime.dvd_finsetProd_iff id).mp hpP with ⟨q, hqS, hpq⟩
  rcases _root_.Finset.mem_filter.mp hqS with ⟨hqI, hq_pr, hq6⟩
  have heq : p = q := ((hq_pr.dvd_iff_eq hp.ne_one).mp hpq).symm
  exact heq ▸ ⟨(_root_.Finset.mem_Icc.mp hqI).2, hq6⟩

/-- Every prime divisor $p$ of `PaperLib.Nat.threeFormSiftingProd` satisfies $p \ge 5$. -/
theorem five_le_of_prime_dvd_threeFormSiftingProd {E₀ z p : ℕ} (hp : p.Prime)
    (hpP : p ∣ threeFormSiftingProd E₀ z) : 5 ≤ p := by
  have hp6 := ((prime_dvd_threeFormSiftingProd_iff hp).mp hpP).2
  have hne2 : p ≠ 2 := fun h2 ↦ hp6 ⟨3 * E₀, by rw [h2]; ring⟩
  have hne3 : p ≠ 3 := fun h3 ↦ hp6 ⟨2 * E₀, by rw [h3]; ring⟩
  have hne4 : p ≠ 4 := fun h4 ↦ by subst h4; exact (by decide : ¬ _root_.Nat.Prime 4) hp
  have hp2 := hp.two_le; omega

/-- No prime divisor $p$ of `PaperLib.Nat.threeFormSiftingProd E₀ z` divides `E₀`. -/
theorem not_dvd_of_prime_dvd_threeFormSiftingProd {E₀ z p : ℕ} (hp : p.Prime)
    (hpP : p ∣ threeFormSiftingProd E₀ z) : ¬ p ∣ E₀ := fun hdvd ↦
  ((prime_dvd_threeFormSiftingProd_iff hp).mp hpP).2 (dvd_mul_of_dvd_right hdvd 6)

/-- Every prime divisor $p$ of `PaperLib.Nat.threeFormSiftingProd E₀ z` satisfies `p ≤ z`. -/
theorem le_of_prime_dvd_threeFormSiftingProd {E₀ z p : ℕ} (hp : p.Prime)
    (hpP : p ∣ threeFormSiftingProd E₀ z) : p ≤ z :=
  ((prime_dvd_threeFormSiftingProd_iff hp).mp hpP).1

/-- Pointwise Euler-factor domination $\frac{3 p^2 - 3 p + 1}{(p - 1)^3} \le \frac{3}{p - 3}$ for
every integer $p \ge 4$. -/
theorem three_mul_sq_sub_three_mul_add_one_div_cube_le {p : ℕ} (hp : 4 ≤ p) :
    (3 * (p : ℝ) ^ 2 - 3 * (p : ℝ) + 1) / ((p : ℝ) - 1) ^ 3 ≤ 3 / ((p : ℝ) - 3) := by
  have hp4 : (4 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp3_pos : (0 : ℝ) < (p : ℝ) - 3 := by linarith
  rw [div_le_div_iff₀ (pow_pos hp1_pos 3) hp3_pos]
  nlinarith

/-- Harmonic-cube bound $\sum_{d = 1}^z \frac{\tau_3(d)}{d} \le (1 + \log z)^3$ for $z \ge 1$. -/
theorem sum_Icc_tauThree_div_le {z : ℕ} (hz : 1 ≤ z) :
    (∑ d ∈ _root_.Finset.Icc 1 z, (tauThree d : ℝ) / (d : ℝ)) ≤ (1 + Real.log (z : ℝ)) ^ 3 := by
  let I : _root_.Finset ℕ := _root_.Finset.Icc 1 z
  let T : _root_.Finset (ℕ × ℕ × ℕ) := I ×ˢ I ×ˢ I
  have hcube : (∑ k ∈ I, (k : ℝ)⁻¹) ^ 3 =
      ∑ t ∈ T, (t.1 : ℝ)⁻¹ * (t.2.1 : ℝ)⁻¹ * (t.2.2 : ℝ)⁻¹ :=
    PaperLib.Finset.sum_cube_eq_sum_triple I (fun k ↦ (k : ℝ)⁻¹)
  have hfib : (∑ d ∈ I, (tauThree d : ℝ) / (d : ℝ)) =
      ∑ t ∈ T.filter (fun t : ℕ × ℕ × ℕ ↦ t.1 * t.2.1 * t.2.2 ≤ z),
        (t.1 : ℝ)⁻¹ * (t.2.1 : ℝ)⁻¹ * (t.2.2 : ℝ)⁻¹ := by
    rw [← _root_.Finset.sum_fiberwise_of_maps_to (t := I)
      (g := fun t : ℕ × ℕ × ℕ ↦ t.1 * t.2.1 * t.2.2) fun t ht ↦ by
        rcases _root_.Finset.mem_filter.mp ht with ⟨htT, hle⟩
        rcases _root_.Finset.mem_product.mp htT with ⟨h1, h23⟩
        rcases _root_.Finset.mem_product.mp h23 with ⟨h2, h3⟩
        exact _root_.Finset.mem_Icc.mpr ⟨_root_.Nat.mul_pos (_root_.Nat.mul_pos
          (_root_.Finset.mem_Icc.mp h1).1 (_root_.Finset.mem_Icc.mp h2).1)
          (_root_.Finset.mem_Icc.mp h3).1, hle⟩]
    refine _root_.Finset.sum_congr rfl fun d hd ↦ ?_
    rcases _root_.Finset.mem_Icc.mp hd with ⟨hd1, hdz⟩
    have hset : (T.filter (fun t : ℕ × ℕ × ℕ ↦ t.1 * t.2.1 * t.2.2 ≤ z)).filter
        (fun t : ℕ × ℕ × ℕ ↦ t.1 * t.2.1 * t.2.2 = d) =
        (d.divisors ×ˢ d.divisors ×ˢ d.divisors).filter
          fun t : ℕ × ℕ × ℕ ↦ t.1 * t.2.1 * t.2.2 = d := by
      ext ⟨a, b, c⟩
      simp only [T, I, _root_.Finset.mem_filter, _root_.Finset.mem_product,
        _root_.Finset.mem_Icc, _root_.Nat.mem_divisors]
      refine ⟨fun ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩, _⟩, hmul⟩ ↦ ?_,
        fun ⟨⟨⟨had, _⟩, ⟨hbd, _⟩, ⟨hcd, _⟩⟩, hmul⟩ ↦ ?_⟩
      · refine ⟨⟨⟨⟨b * c, by rw [← hmul]; ring⟩, by omega⟩,
          ⟨⟨a * c, by rw [← hmul]; ring⟩, by omega⟩,
          ⟨⟨a * b, by rw [← hmul]; ring⟩, by omega⟩⟩, hmul⟩
      · have ha1 : 1 ≤ a := _root_.Nat.pos_of_dvd_of_pos had hd1
        have hb1 : 1 ≤ b := _root_.Nat.pos_of_dvd_of_pos hbd hd1
        have hc1 : 1 ≤ c := _root_.Nat.pos_of_dvd_of_pos hcd hd1
        exact ⟨⟨⟨⟨ha1, (_root_.Nat.le_of_dvd hd1 had).trans hdz⟩,
          ⟨hb1, (_root_.Nat.le_of_dvd hd1 hbd).trans hdz⟩,
          ⟨hc1, (_root_.Nat.le_of_dvd hd1 hcd).trans hdz⟩⟩, hmul.symm ▸ hdz⟩, hmul⟩
    rw [hset, tauThree_eq_card_triples hd1, div_eq_mul_inv,
      ← nsmul_eq_mul, ← _root_.Finset.sum_const]
    refine _root_.Finset.sum_congr rfl fun t ht ↦ ?_
    have hmul : (t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ) = (d : ℝ) := by
      exact_mod_cast (_root_.Finset.mem_filter.mp ht).2
    rw [← hmul, mul_inv, mul_inv]
  have hle_cube : (∑ d ∈ I, (tauThree d : ℝ) / (d : ℝ)) ≤ (∑ k ∈ I, (k : ℝ)⁻¹) ^ 3 := by
    rw [hfib, hcube]
    exact _root_.Finset.sum_le_sum_of_subset_of_nonneg (_root_.Finset.filter_subset _ _)
      fun _ _ _ ↦ by positivity
  exact hle_cube.trans (pow_le_pow_left₀ (_root_.Finset.sum_nonneg fun _ _ ↦ by positivity)
    ((sum_Icc_inv_le_log_add_one hz).trans_eq (add_comm _ _)) 3)

end Nat

namespace Int

open _root_.Int (linearFormDiscriminant linearFormDiscriminant_def linearFormSolutionCount
  linearFormSolutionCount_eq_card_zmod linearFormSolutionCount_mul_of_coprime
  linearFormsBoundingSieve linearFormsBoundingSieve_nu linearFormsBoundingSieve_prodPrimes
  linearFormNu_apply linearFormsSiftedCount linearFormsSiftedCount_le_div_selbergSum_add
  linearFormsPrimeCount linearFormsPrimeCount_le_mul_add_siftedCount_of_dvd_le)

/-- For any prime $p$ not dividing the linear-form discriminant $|E(a, b)|$ of $g$ integer linear
forms, the congruence $\prod_{i=0}^{g-1} (a_i n + b_i) \equiv 0 \pmod p$ has exactly $g$
solutions in $\mathbb{Z}/p\mathbb{Z}$. -/
theorem linearFormSolutionCount_eq_of_prime (g : ℕ) {a b : Fin g → ℤ} {p : ℕ}
    (hp : p.Prime) (hpE : ¬ p ∣ (linearFormDiscriminant g a b).natAbs) :
    linearFormSolutionCount g a b p = g := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [linearFormSolutionCount_eq_card_zmod]
  have hE_ne : (linearFormDiscriminant g a b : ZMod p) ≠ 0 := fun h0 ↦
    hpE (_root_.Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0))
  rw [linearFormDiscriminant_def, _root_.Int.cast_mul, _root_.Int.cast_prod,
    _root_.Int.cast_prod] at hE_ne
  have ha_ne : ∀ i : Fin g, (a i : ZMod p) ≠ 0 := fun i ↦
    _root_.Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hE_ne) i (_root_.Finset.mem_univ i)
  have hdet_ne : ∀ {i j : Fin g}, i < j →
      (a i : ZMod p) * (b j : ZMod p) - (a j : ZMod p) * (b i : ZMod p) ≠ 0 :=
    fun {i j} hij ↦ by
      have h := _root_.Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hE_ne) ⟨(i, j), hij⟩
        (_root_.Finset.mem_univ _)
      simpa [_root_.Int.cast_sub, _root_.Int.cast_mul] using h
  let r : Fin g → ZMod p := fun i ↦ -(b i : ZMod p) * (a i : ZMod p)⁻¹
  have hdet_of_eq : ∀ {i j : Fin g}, r i = r j →
      (a i : ZMod p) * (b j : ZMod p) - (a j : ZMod p) * (b i : ZMod p) = 0 :=
    fun {i j} heq ↦ by
      have hmul : (a i : ZMod p) * (a j : ZMod p) * r i =
          (a i : ZMod p) * (a j : ZMod p) * r j :=
        congrArg ((a i : ZMod p) * (a j : ZMod p) * ·) heq
      have hlhs : (a i : ZMod p) * (a j : ZMod p) * r i = -(a j : ZMod p) * (b i : ZMod p) := by
        dsimp only [r]
        calc (a i : ZMod p) * (a j : ZMod p) * (-(b i : ZMod p) * (a i : ZMod p)⁻¹)
            = -((a j : ZMod p) * (b i : ZMod p) * ((a i : ZMod p) * (a i : ZMod p)⁻¹)) := by
                ring
          _ = -(a j : ZMod p) * (b i : ZMod p) := by
              rw [mul_inv_cancel₀ (ha_ne i), mul_one]; ring
      have hrhs : (a i : ZMod p) * (a j : ZMod p) * r j = -(a i : ZMod p) * (b j : ZMod p) := by
        dsimp only [r]
        calc (a i : ZMod p) * (a j : ZMod p) * (-(b j : ZMod p) * (a j : ZMod p)⁻¹)
            = -((a i : ZMod p) * (b j : ZMod p) * ((a j : ZMod p) * (a j : ZMod p)⁻¹)) := by
                ring
          _ = -(a i : ZMod p) * (b j : ZMod p) := by
              rw [mul_inv_cancel₀ (ha_ne j), mul_one]; ring
      rw [hlhs, hrhs] at hmul
      exact sub_eq_zero.mpr (by linear_combination hmul)
  have hr_inj : Function.Injective r := fun i j heq ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hdet_ne hlt (hdet_of_eq heq)
    · exact hdet_ne hgt (hdet_of_eq heq.symm)
  have hset : (_root_.Finset.univ : _root_.Finset (ZMod p)).filter
      (fun x : ZMod p ↦ ∏ i : Fin g, ((a i : ZMod p) * x + (b i : ZMod p)) = 0) =
      _root_.Finset.univ.image r := by
    ext x
    simp only [_root_.Finset.mem_filter, _root_.Finset.mem_univ, true_and,
      _root_.Finset.prod_eq_zero_iff, _root_.Finset.mem_image]
    refine exists_congr fun i ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have h1 : (a i : ZMod p) * x = -(b i : ZMod p) := eq_neg_of_add_eq_zero_left hx
      dsimp only [r]
      rw [← h1, mul_comm (a i : ZMod p) x, mul_assoc, mul_inv_cancel₀ (ha_ne i), mul_one]
    · rw [← hx]; dsimp only [r]
      calc (a i : ZMod p) * (-(b i : ZMod p) * (a i : ZMod p)⁻¹) + (b i : ZMod p)
          = -(b i : ZMod p) * ((a i : ZMod p) * (a i : ZMod p)⁻¹) + (b i : ZMod p) := by ring
        _ = 0 := by rw [mul_inv_cancel₀ (ha_ne i), mul_one, neg_add_cancel]
  rw [hset, _root_.Finset.card_image_of_injective _ hr_inj, _root_.Finset.card_univ,
    Fintype.card_fin]

/-- For three integer linear forms and any prime $p$ not dividing $|E(a, b)|$, the local
congruence count satisfies $\rho(p) = 3$. -/
theorem linearFormSolutionCount_three_eq_three_of_prime {a b : Fin 3 → ℤ} {p : ℕ}
    (hp : p.Prime) (hpE : ¬ p ∣ (linearFormDiscriminant 3 a b).natAbs) :
    linearFormSolutionCount 3 a b p = 3 :=
  linearFormSolutionCount_eq_of_prime 3 hp hpE

/-- Concrete witness for `PaperLib.Int.linearFormSolutionCount_three_eq_three_of_prime`: the
three linear forms $n$, $2 n - 3$, and $3 n - 8$ have discriminant $-1008$ (not divisible by $5$)
and exactly $3$ roots modulo $5$. -/
theorem linearFormSolutionCount_three_example_five :
    linearFormSolutionCount 3 ![1, 2, 3] ![0, -3, -8] 5 = 3 :=
  linearFormSolutionCount_three_eq_three_of_prime (by decide : _root_.Nat.Prime 5) (by decide)

/-- Sharpness witness showing the non-divisibility hypothesis is needed: for $n$, $2 n - 3$, and
$3 n - 8$, the prime $7$ divides the discriminant $|{-1008}|$ and the local root count drops to
$2$. -/
theorem linearFormSolutionCount_three_example_seven :
    linearFormSolutionCount 3 ![1, 2, 3] ![0, -3, -8] 7 = 2 := by
  decide

/-- For every squarefree $d \in \mathbb{N}$ whose prime factors do not divide $|E(a, b)|$,
Chinese Remainder Theorem multiplicativity gives $\rho(d) = \tau_3(d)$. -/
theorem linearFormSolutionCount_three_eq_tauThree {a b : Fin 3 → ℤ} {d : ℕ}
    (hd : Squarefree d)
    (hcop : ∀ p ∈ d.primeFactors, ¬ p ∣ (linearFormDiscriminant 3 a b).natAbs) :
    linearFormSolutionCount 3 a b d = _root_.Nat.tauThree d := by
  have hpf : ∀ S : _root_.Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ (linearFormDiscriminant 3 a b).natAbs) →
      linearFormSolutionCount 3 a b (∏ p ∈ S, p) = _root_.Nat.tauThree (∏ p ∈ S, p) := fun S ↦ by
    induction S using _root_.Finset.cons_induction with
    | empty => intro _; simp
    | cons p T hpT ih =>
      intro hST
      have hp_i := hST p (_root_.Finset.mem_cons_self p T)
      have hT_i : ∀ q ∈ T, q.Prime ∧ ¬ q ∣ (linearFormDiscriminant 3 a b).natAbs :=
        fun q hq ↦ hST q (_root_.Finset.mem_cons_of_mem hq)
      have hcop_pT : p.Coprime (∏ q ∈ T, q) := _root_.Nat.Coprime.prod_right fun q hq ↦
        (_root_.Nat.coprime_primes hp_i.1 (hT_i q hq).1).mpr fun heq ↦ hpT (heq ▸ hq)
      rw [_root_.Finset.prod_cons, linearFormSolutionCount_mul_of_coprime _ _ _ hcop_pT,
        linearFormSolutionCount_three_eq_three_of_prime hp_i.1 hp_i.2, ih hT_i,
        _root_.Nat.tauThree_mul_of_coprime hcop_pT, _root_.Nat.tauThree_prime hp_i.1]
  have key := hpf d.primeFactors fun p hp ↦ ⟨_root_.Nat.prime_of_mem_primeFactors hp, hcop p hp⟩
  rwa [_root_.Nat.prod_primeFactors_of_squarefree hd] at key

/-- Positivity $\rho(p) > 0$ for every prime divisor $p$ of
`PaperLib.Nat.threeFormSiftingProd`. -/
theorem linearFormSolutionCount_three_pos_of_dvd {a b : Fin 3 → ℤ} {z p : ℕ} (hp : p.Prime)
    (hpP : p ∣ PaperLib.Nat.threeFormSiftingProd (linearFormDiscriminant 3 a b).natAbs z) :
    0 < linearFormSolutionCount 3 a b p := by
  rw [linearFormSolutionCount_three_eq_three_of_prime hp
    (PaperLib.Nat.not_dvd_of_prime_dvd_threeFormSiftingProd hp hpP)]; decide

/-- Strict upper bound $\rho(p) < p$ for every prime divisor $p$ of
`PaperLib.Nat.threeFormSiftingProd`. -/
theorem linearFormSolutionCount_three_lt_of_dvd {a b : Fin 3 → ℤ} {z p : ℕ} (hp : p.Prime)
    (hpP : p ∣ PaperLib.Nat.threeFormSiftingProd (linearFormDiscriminant 3 a b).natAbs z) :
    linearFormSolutionCount 3 a b p < p := by
  have hp5 := PaperLib.Nat.five_le_of_prime_dvd_threeFormSiftingProd hp hpP
  rw [linearFormSolutionCount_three_eq_three_of_prime hp
    (PaperLib.Nat.not_dvd_of_prime_dvd_threeFormSiftingProd hp hpP)]; omega

private lemma totient_div_eq_prod_primeFactors {q : ℕ} (hq : q ≠ 0) :
    (q.totient : ℝ) / (q : ℝ) = ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) := by
  have htot : (q.totient : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) := by
    simpa [one_div] using congrArg (Rat.cast : ℚ → ℝ) (_root_.Nat.totient_eq_mul_prod_factors q)
  have hq_ne : (q : ℝ) ≠ 0 := _root_.Nat.cast_ne_zero.mpr hq
  rw [htot, mul_div_cancel_left₀ _ hq_ne]

private lemma selbergTerms_three_eq {a b : Fin 3 → ℤ} (y : ℝ) (z : ℕ) {m : ℕ}
    (hmP : m ∣ PaperLib.Nat.threeFormSiftingProd (linearFormDiscriminant 3 a b).natAbs z) :
    (linearFormsBoundingSieve 3 a b y
      (PaperLib.Nat.threeFormSiftingProd (linearFormDiscriminant 3 a b).natAbs z)
      (PaperLib.Nat.squarefree_threeFormSiftingProd _ z)
      (fun _ hp hpP ↦ linearFormSolutionCount_three_pos_of_dvd hp hpP)
      (fun _ hp hpP ↦ linearFormSolutionCount_three_lt_of_dvd hp hpP)).selbergTerms m =
      ∏ p ∈ m.primeFactors, (3 / ((p : ℝ) - 3)) := by
  let E₀ := (linearFormDiscriminant 3 a b).natAbs
  let P := PaperLib.Nat.threeFormSiftingProd E₀ z
  let s := linearFormsBoundingSieve 3 a b y P (PaperLib.Nat.squarefree_threeFormSiftingProd E₀ z)
    (fun _ hp hpP ↦ linearFormSolutionCount_three_pos_of_dvd hp hpP)
    (fun _ hp hpP ↦ linearFormSolutionCount_three_lt_of_dvd hp hpP)
  have hm_sq : Squarefree m :=
    (PaperLib.Nat.squarefree_threeFormSiftingProd E₀ z).squarefree_of_dvd hmP
  have hm_prod : (∏ p ∈ m.primeFactors, p) = m := _root_.Nat.prod_primeFactors_of_squarefree hm_sq
  have hnu_m : s.nu m = ∏ p ∈ m.primeFactors, (3 / (p : ℝ)) := by
    rw [linearFormsBoundingSieve_nu, linearFormNu_apply,
      ite_eq_right_iff.mpr (hm_sq.ne_zero · |>.elim),
      linearFormSolutionCount_three_eq_tauThree hm_sq fun p hp ↦
        PaperLib.Nat.not_dvd_of_prime_dvd_threeFormSiftingProd
          (_root_.Nat.prime_of_mem_primeFactors hp)
          ((_root_.Nat.dvd_of_mem_primeFactors hp).trans hmP),
      _root_.Nat.tauThree_eq_three_pow_of_squarefree hm_sq, _root_.Nat.cast_pow,
      _root_.Nat.cast_ofNat, ← _root_.Finset.prod_const,
      show (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) by
        simpa only [_root_.Nat.cast_prod] using (congrArg (_root_.Nat.cast : ℕ → ℝ) hm_prod).symm,
      ← _root_.Finset.prod_div_distrib]
  have hinv_m : (∏ p ∈ m.primeFactors, (1 - s.nu p)⁻¹) =
      ∏ p ∈ m.primeFactors, (1 - 3 / (p : ℝ))⁻¹ :=
    _root_.Finset.prod_congr rfl fun p hp ↦ by
      have hp_pr := _root_.Nat.prime_of_mem_primeFactors hp
      have hpP := (_root_.Nat.dvd_of_mem_primeFactors hp).trans hmP
      rw [linearFormsBoundingSieve_nu, linearFormNu_apply,
        ite_eq_right_iff.mpr (hp_pr.ne_zero · |>.elim),
        linearFormSolutionCount_three_eq_three_of_prime hp_pr
          (PaperLib.Nat.not_dvd_of_prime_dvd_threeFormSiftingProd hp_pr hpP),
        _root_.Nat.cast_ofNat]
  rw [BoundingSieve.selbergTerms_apply, hnu_m, hinv_m, ← _root_.Finset.prod_mul_distrib]
  refine _root_.Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_pr := _root_.Nat.prime_of_mem_primeFactors hp
  have hp5 : (5 : ℝ) ≤ p := by
    exact_mod_cast PaperLib.Nat.five_le_of_prime_dvd_threeFormSiftingProd hp_pr
      ((_root_.Nat.dvd_of_mem_primeFactors hp).trans hmP)
  have hp_ne : (p : ℝ) ≠ 0 := by linarith
  have hp3_ne : (p : ℝ) - 3 ≠ 0 := by linarith
  have hsub_ne : (1 : ℝ) - 3 / (p : ℝ) ≠ 0 := by
    rw [show (1 : ℝ) - 3 / (p : ℝ) = ((p : ℝ) - 3) / (p : ℝ) by field_simp]
    exact div_ne_zero hp3_ne hp_ne
  field_simp [hp_ne, hp3_ne, hsub_ne]

/-- Direct Selberg denominator lower bound with $\log(z + 1)^3$ for three integer linear forms
with nonzero discriminant $E(a, b) \ne 0$. -/
theorem totient_div_cube_mul_log_add_one_cube_le_selbergSum_three {a b : Fin 3 → ℤ}
    (hE : linearFormDiscriminant 3 a b ≠ 0) (y : ℝ) (z : ℕ) :
    (((6 * (linearFormDiscriminant 3 a b).natAbs).totient : ℝ) /
        ((6 * (linearFormDiscriminant 3 a b).natAbs : ℕ) : ℝ)) ^ 3 *
      (Real.log ((z : ℝ) + 1)) ^ 3 / 27 ≤
    (linearFormsBoundingSieve 3 a b y
      (PaperLib.Nat.threeFormSiftingProd (linearFormDiscriminant 3 a b).natAbs z)
      (PaperLib.Nat.squarefree_threeFormSiftingProd _ z)
      (fun _ hp hpP ↦ linearFormSolutionCount_three_pos_of_dvd hp hpP)
      (fun _ hp hpP ↦ linearFormSolutionCount_three_lt_of_dvd hp hpP)).selbergSum z := by
  -- Step 1: Set `q = 6 |E(a, b)|` and apply the sifted harmonic bound at `u = (z + 1)^(1/3)`.
  let E₀ : ℕ := (linearFormDiscriminant 3 a b).natAbs
  let q : ℕ := 6 * E₀
  have hq0 : q ≠ 0 := mul_ne_zero (by decide) (_root_.Int.natAbs_ne_zero.mpr hE)
  let S : _root_.Finset ℕ := q.primeFactors
  have hS : ∀ p ∈ S, p.Prime := fun _ hp ↦ _root_.Nat.prime_of_mem_primeFactors hp
  let P : ℕ := PaperLib.Nat.threeFormSiftingProd E₀ z
  have hP_sq : Squarefree P := PaperLib.Nat.squarefree_threeFormSiftingProd E₀ z
  let s := linearFormsBoundingSieve 3 a b y P hP_sq
    (fun _ hp hpP ↦ linearFormSolutionCount_three_pos_of_dvd hp hpP)
    (fun _ hp hpP ↦ linearFormSolutionCount_three_lt_of_dvd hp hpP)
  let u : ℝ := ((z : ℝ) + 1) ^ (1 / 3 : ℝ)
  have hz1_ge : (1 : ℝ) ≤ (z : ℝ) + 1 := by linarith [_root_.Nat.cast_nonneg (α := ℝ) z]
  have hu1 : 1 ≤ u := Real.one_le_rpow hz1_ge (by norm_num)
  have hu_cube : u ^ 3 = (z : ℝ) + 1 := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hE_eq : (∏ p ∈ S, (1 - 1 / (p : ℝ))) = (q.totient : ℝ) / (q : ℝ) :=
    (totient_div_eq_prod_primeFactors hq0).symm
  have hE_nn : 0 ≤ (q.totient : ℝ) / (q : ℝ) := by positivity
  have hstep1 : ((q.totient : ℝ) / (q : ℝ)) * Real.log u ≤
      ∑ d ∈ (_root_.Finset.Ico 1 ⌈u⌉₊).filter (fun d : ℕ ↦ Squarefree d ∧ ∀ p ∈ S, ¬ p ∣ d),
        ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 1)) := by
    rw [← hE_eq]
    exact (mul_le_mul_of_nonneg_left (Real.log_le_sum_Ico_inv hu1) (hE_eq.symm ▸ hE_nn)).trans
      ((_root_.Finset.prod_one_sub_inv_mul_sum_Ico_le_sum_Ico_coprime S hS u).trans
        (_root_.Finset.sum_Ico_coprime_inv_le_sum_squarefree_prod_inv_sub_one S u))
  -- Step 2: Apply the cubic hyperbola inequality and simplify `⌈u^3⌉₊ = z + 1`.
  have hstep2 : (((q.totient : ℝ) / (q : ℝ)) * Real.log u) ^ 3 ≤
      ∑ m ∈ (_root_.Finset.Ico 1 ⌈u ^ 3⌉₊).filter
        (fun m : ℕ ↦ Squarefree m ∧ ∀ p ∈ S, ¬ p ∣ m),
        ∏ p ∈ m.primeFactors, ((3 * (p : ℝ) ^ 2 - 3 * (p : ℝ) + 1) / ((p : ℝ) - 1) ^ 3) :=
    (pow_le_pow_left₀ (mul_nonneg hE_nn (Real.log_nonneg hu1)) hstep1 3).trans
      (PaperLib.Finset.cube_sum_squarefree_prod_inv_sub_one_le hS u)
  have hceil : ⌈u ^ 3⌉₊ = z + 1 := by
    rw [hu_cube, show (z : ℝ) + 1 = ((z + 1 : ℕ) : ℝ) by push_cast; ring, _root_.Nat.ceil_natCast]
  -- Step 3: Embed coprime squarefrees in `[1, z]` into `P.divisors` and dominate Euler factors.
  have hsub : (_root_.Finset.Ico 1 (z + 1)).filter
        (fun m : ℕ ↦ Squarefree m ∧ ∀ p ∈ S, ¬ p ∣ m) ⊆
      P.divisors.filter (· ≤ z) := fun m hm ↦ by
    rcases _root_.Finset.mem_filter.mp hm with ⟨hI, hm_sq, hmS⟩
    rcases _root_.Finset.mem_Ico.mp hI with ⟨hm1, hmz⟩
    have hm_le : m ≤ z := by omega
    have hmP : m ∣ P := by
      rw [← _root_.Nat.prod_primeFactors_of_squarefree hm_sq]
      refine (_root_.Finset.prod_dvd_prod_of_subset _ _ id fun p hp ↦ ?_).trans
        (_root_.Nat.prod_primeFactors_dvd P)
      have hp_pr := _root_.Nat.prime_of_mem_primeFactors hp
      have hpm := _root_.Nat.dvd_of_mem_primeFactors hp
      have hp_not_q : ¬ p ∣ q := fun hpq ↦
        hmS p (_root_.Nat.mem_primeFactors.mpr ⟨hp_pr, hpq, hq0⟩) hpm
      exact _root_.Nat.mem_primeFactors.mpr
        ⟨hp_pr, (PaperLib.Nat.prime_dvd_threeFormSiftingProd_iff hp_pr).mpr
          ⟨(_root_.Nat.le_of_dvd hm1 hpm).trans hm_le, hp_not_q⟩, hP_sq.ne_zero⟩
    exact _root_.Finset.mem_filter.mpr ⟨_root_.Nat.mem_divisors.mpr ⟨hmP, hP_sq.ne_zero⟩, hm_le⟩
  have hstep3 : (∑ m ∈ (_root_.Finset.Ico 1 (z + 1)).filter
      (fun m : ℕ ↦ Squarefree m ∧ ∀ p ∈ S, ¬ p ∣ m),
        ∏ p ∈ m.primeFactors, ((3 * (p : ℝ) ^ 2 - 3 * (p : ℝ) + 1) / ((p : ℝ) - 1) ^ 3)) ≤
      s.selbergSum z := by
    rw [BoundingSieve.selbergSum_def, linearFormsBoundingSieve_prodPrimes]
    refine (_root_.Finset.sum_le_sum fun m hm ↦ ?_).trans
      (_root_.Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ ↦
        (s.selbergTerms_pos (_root_.Nat.dvd_of_mem_divisors
          (_root_.Finset.mem_filter.mp hm).1)).le)
    have hmP : m ∣ P := _root_.Nat.dvd_of_mem_divisors (_root_.Finset.mem_filter.mp (hsub hm)).1
    rw [selbergTerms_three_eq y z hmP]
    refine _root_.Finset.prod_le_prod₀ (fun p hp ↦ ?_) fun p hp ↦ ?_
    · have hp2 : (2 : ℝ) ≤ p := by
        exact_mod_cast (_root_.Nat.prime_of_mem_primeFactors hp).two_le
      exact div_nonneg (by nlinarith) (pow_nonneg (by linarith) 3)
    · have hp5 := PaperLib.Nat.five_le_of_prime_dvd_threeFormSiftingProd
        (_root_.Nat.prime_of_mem_primeFactors hp)
        ((_root_.Nat.dvd_of_mem_primeFactors hp).trans hmP)
      exact PaperLib.Nat.three_mul_sq_sub_three_mul_add_one_div_cube_le (by omega)
  have hlhs : ((q.totient : ℝ) / (q : ℝ)) ^ 3 * (Real.log ((z : ℝ) + 1)) ^ 3 / 27 =
      (((q.totient : ℝ) / (q : ℝ)) * Real.log u) ^ 3 := by
    dsimp only [u]; rw [Real.log_rpow (by positivity)]; ring
  rw [hlhs]
  rw [hceil] at hstep2
  exact hstep2.trans hstep3

/-- Direct Selberg denominator lower bound with $(\log z)^3$ for three integer linear forms with
nonzero discriminant $E(a, b) \ne 0$. -/
theorem totient_div_cube_mul_log_cube_le_selbergSum_three {a b : Fin 3 → ℤ}
    (hE : linearFormDiscriminant 3 a b ≠ 0) (y : ℝ) (z : ℕ) :
    (((6 * (linearFormDiscriminant 3 a b).natAbs).totient : ℝ) /
        ((6 * (linearFormDiscriminant 3 a b).natAbs : ℕ) : ℝ)) ^ 3 *
      (Real.log (z : ℝ)) ^ 3 / 27 ≤
    (linearFormsBoundingSieve 3 a b y
      (PaperLib.Nat.threeFormSiftingProd (linearFormDiscriminant 3 a b).natAbs z)
      (PaperLib.Nat.squarefree_threeFormSiftingProd _ z)
      (fun _ hp hpP ↦ linearFormSolutionCount_three_pos_of_dvd hp hpP)
      (fun _ hp hpP ↦ linearFormSolutionCount_three_lt_of_dvd hp hpP)).selbergSum z := by
  have hlog : (Real.log (z : ℝ)) ^ 3 ≤ (Real.log ((z : ℝ) + 1)) ^ 3 := by
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    · exact pow_le_pow_left₀ (Real.log_natCast_nonneg z)
        (Real.log_le_log (by positivity) (by linarith)) 3
  refine le_trans ?_ (totient_div_cube_mul_log_add_one_cube_le_selbergSum_three hE y z)
  gcongr

/-- Remainder double-sum bound for three integer linear forms: for $z \ge 1$ and
$P = P_3(|E(a, b)|, z)$,
$\sum_{d_1 \mid P,\, d_1 \le z} \sum_{d_2 \mid P,\, d_2 \le z} \rho(\mathrm{lcm}(d_1, d_2)) \le
z^2 (1 + \log(2 z))^6$. -/
theorem sum_divisors_threeFormSiftingProd_lcm_le (a b : Fin 3 → ℤ) {z : ℕ} (hz : 1 ≤ z) :
    (∑ d₁ ∈ (PaperLib.Nat.threeFormSiftingProd
          (linearFormDiscriminant 3 a b).natAbs z).divisors.filter (fun d : ℕ ↦ d ≤ z),
      ∑ d₂ ∈ (PaperLib.Nat.threeFormSiftingProd
          (linearFormDiscriminant 3 a b).natAbs z).divisors.filter (fun d : ℕ ↦ d ≤ z),
        (linearFormSolutionCount 3 a b (d₁.lcm d₂) : ℝ)) ≤
      (z : ℝ) ^ 2 * (1 + Real.log (2 * (z : ℝ))) ^ 6 := by
  let E₀ : ℕ := (linearFormDiscriminant 3 a b).natAbs
  let P : ℕ := PaperLib.Nat.threeFormSiftingProd E₀ z
  have hP_sq : Squarefree P := PaperLib.Nat.squarefree_threeFormSiftingProd E₀ z
  have hpt : ∀ d₁ ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z),
      ∀ d₂ ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z),
        (linearFormSolutionCount 3 a b (d₁.lcm d₂) : ℝ) ≤
          (_root_.Nat.tauThree d₁ : ℝ) * (_root_.Nat.tauThree d₂ : ℝ) := fun d₁ hd₁ d₂ hd₂ ↦ by
    have hd1P := _root_.Nat.dvd_of_mem_divisors (_root_.Finset.mem_filter.mp hd₁).1
    have hd2P := _root_.Nat.dvd_of_mem_divisors (_root_.Finset.mem_filter.mp hd₂).1
    have hlcmP : d₁.lcm d₂ ∣ P := _root_.Nat.lcm_dvd hd1P hd2P
    have hsq1 : Squarefree d₁ := hP_sq.squarefree_of_dvd hd1P
    have hsq2 : Squarefree d₂ := hP_sq.squarefree_of_dvd hd2P
    have hsql : Squarefree (d₁.lcm d₂) := hP_sq.squarefree_of_dvd hlcmP
    rw [linearFormSolutionCount_three_eq_tauThree hsql fun p hp ↦
        PaperLib.Nat.not_dvd_of_prime_dvd_threeFormSiftingProd
          (_root_.Nat.prime_of_mem_primeFactors hp)
          ((_root_.Nat.dvd_of_mem_primeFactors hp).trans hlcmP),
      _root_.Nat.tauThree_eq_three_pow_of_squarefree hsql,
      _root_.Nat.tauThree_eq_three_pow_of_squarefree hsq1,
      _root_.Nat.tauThree_eq_three_pow_of_squarefree hsq2]
    have hsub : (d₁.lcm d₂).primeFactors ⊆ d₁.primeFactors ∪ d₂.primeFactors := fun p hp ↦ by
      have hp_pr := _root_.Nat.prime_of_mem_primeFactors hp
      have hpmul := (_root_.Nat.dvd_of_mem_primeFactors hp).trans (_root_.Nat.lcm_dvd_mul d₁ d₂)
      rcases hp_pr.dvd_mul.mp hpmul with h1 | h2
      · exact _root_.Finset.mem_union_left _
          (_root_.Nat.mem_primeFactors.mpr ⟨hp_pr, h1, hsq1.ne_zero⟩)
      · exact _root_.Finset.mem_union_right _
          (_root_.Nat.mem_primeFactors.mpr ⟨hp_pr, h2, hsq2.ne_zero⟩)
    have hcard : (d₁.lcm d₂).primeFactors.card ≤ d₁.primeFactors.card + d₂.primeFactors.card :=
      (_root_.Finset.card_le_card hsub).trans (_root_.Finset.card_union_le _ _)
    exact_mod_cast (_root_.Nat.pow_le_pow_right (by decide : 0 < 3) hcard).trans_eq (pow_add 3 _ _)
  have hsum_d : (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z), (_root_.Nat.tauThree d : ℝ)) ≤
      (z : ℝ) * (1 + Real.log (z : ℝ)) ^ 3 := by
    calc (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z), (_root_.Nat.tauThree d : ℝ))
        ≤ ∑ d ∈ _root_.Finset.Icc 1 z, (_root_.Nat.tauThree d : ℝ) :=
          _root_.Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ _root_.Finset.mem_Icc.mpr
            ⟨_root_.Nat.pos_of_mem_divisors (_root_.Finset.mem_filter.mp hd).1,
              (_root_.Finset.mem_filter.mp hd).2⟩)
            fun _ _ _ ↦ by positivity
      _ ≤ ∑ d ∈ _root_.Finset.Icc 1 z, (z : ℝ) * ((_root_.Nat.tauThree d : ℝ) / (d : ℝ)) :=
          _root_.Finset.sum_le_sum fun d hd ↦ by
            have hd_pos : (0 : ℝ) < d := by exact_mod_cast (_root_.Finset.mem_Icc.mp hd).1
            have hd_le : (d : ℝ) ≤ z := by exact_mod_cast (_root_.Finset.mem_Icc.mp hd).2
            rw [mul_div_assoc', le_div_iff₀ hd_pos, mul_comm (z : ℝ)]
            exact mul_le_mul_of_nonneg_left hd_le (_root_.Nat.cast_nonneg _)
      _ = (z : ℝ) * ∑ d ∈ _root_.Finset.Icc 1 z, (_root_.Nat.tauThree d : ℝ) / (d : ℝ) :=
          (_root_.Finset.mul_sum _ _ _).symm
      _ ≤ (z : ℝ) * (1 + Real.log (z : ℝ)) ^ 3 :=
          mul_le_mul_of_nonneg_left (PaperLib.Nat.sum_Icc_tauThree_div_le hz)
            (_root_.Nat.cast_nonneg z)
  have hlog_le : 1 + Real.log (z : ℝ) ≤ 1 + Real.log (2 * (z : ℝ)) := by
    have hz_pos : (0 : ℝ) < z := by exact_mod_cast hz
    linarith [Real.log_le_log hz_pos (by linarith : (z : ℝ) ≤ 2 * (z : ℝ))]
  calc (∑ d₁ ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z),
          ∑ d₂ ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z),
            (linearFormSolutionCount 3 a b (d₁.lcm d₂) : ℝ))
      ≤ (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z), (_root_.Nat.tauThree d : ℝ)) ^ 2 := by
        refine (_root_.Finset.sum_le_sum fun d₁ hd₁ ↦
          _root_.Finset.sum_le_sum (hpt d₁ hd₁)).trans_eq ?_
        rw [sq, _root_.Finset.sum_mul]
        exact _root_.Finset.sum_congr rfl fun _ _ ↦ (_root_.Finset.mul_sum _ _ _).symm
    _ ≤ ((z : ℝ) * (1 + Real.log (z : ℝ)) ^ 3) ^ 2 :=
        pow_le_pow_left₀ (_root_.Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_d 2
    _ = (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 6 := by ring
    _ ≤ (z : ℝ) ^ 2 * (1 + Real.log (2 * (z : ℝ))) ^ 6 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith [Real.log_natCast_nonneg z]) hlog_le 6) (sq_nonneg _)

private lemma three_mul_z_add_linearFormsSiftedCount_three_le {a b : Fin 3 → ℤ}
    (hE : linearFormDiscriminant 3 a b ≠ 0) {y : ℝ} (hy : 3 ≤ y) :
    3 * (⌊y ^ (1 / 4 : ℝ)⌋₊ : ℝ) +
      (linearFormsSiftedCount 3 a b y
        (PaperLib.Nat.threeFormSiftingProd
          (linearFormDiscriminant 3 a b).natAbs ⌊y ^ (1 / 4 : ℝ)⌋₊) : ℝ) ≤
      (2 : ℝ) ^ 34 *
        (((6 * (linearFormDiscriminant 3 a b).natAbs : ℕ) : ℝ) /
          (6 * (linearFormDiscriminant 3 a b).natAbs).totient) ^ 3 *
        (y / (Real.log y) ^ 3) := by
  -- Step 1: Set `q = 6 |E(a, b)|` and `z = ⌊y^(1/4)⌋₊ ≥ 1`, and lower-bound `selbergSum z`.
  have hy_pos : 0 < y := by linarith
  have hlog1 : 1 ≤ Real.log y :=
    (Real.le_log_iff_exp_le hy_pos).mpr (Real.exp_one_lt_three.le.trans hy)
  have hlog_pos : 0 < Real.log y := by linarith
  let E₀ : ℕ := (linearFormDiscriminant 3 a b).natAbs
  let q : ℕ := 6 * E₀
  have hq_pos : 1 ≤ q := _root_.Nat.mul_pos (by decide) (_root_.Int.natAbs_pos.mpr hE)
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast _root_.Nat.totient_pos.mpr hq_pos
  have hq_rpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hphi_ge1 : 1 ≤ ((q : ℝ) / q.totient) ^ 3 :=
    one_le_pow₀ ((one_le_div hphi_pos).mpr (by exact_mod_cast _root_.Nat.totient_le q))
  let R : ℝ := y ^ (1 / 4 : ℝ)
  have hR1 : 1 < R := Real.one_lt_rpow (by linarith) (by norm_num)
  let z : ℕ := ⌊R⌋₊
  have hz1 : 1 ≤ z := _root_.Nat.le_floor (by exact_mod_cast hR1.le)
  have hz_le_R : (z : ℝ) ≤ R := _root_.Nat.floor_le (by positivity)
  let P : ℕ := PaperLib.Nat.threeFormSiftingProd E₀ z
  let s := linearFormsBoundingSieve 3 a b y P (PaperLib.Nat.squarefree_threeFormSiftingProd E₀ z)
    (fun _ hp hpP ↦ linearFormSolutionCount_three_pos_of_dvd hp hpP)
    (fun _ hp hpP ↦ linearFormSolutionCount_three_lt_of_dvd hp hpP)
  have hS_pos : 0 < s.selbergSum z := zero_lt_one.trans_le (s.one_le_selbergSum hz1)
  have hlog_z1 : Real.log y / 4 ≤ Real.log ((z : ℝ) + 1) := by
    have hlt := Real.log_lt_log (by positivity) (_root_.Nat.lt_floor_add_one R)
    dsimp only [R] at hlt; rw [Real.log_rpow hy_pos] at hlt; linarith
  have hmain : y / s.selbergSum z ≤
      1728 * ((q : ℝ) / q.totient) ^ 3 * (y / (Real.log y) ^ 3) := by
    have hlow : ((q.totient : ℝ) / q) ^ 3 * (Real.log y) ^ 3 / 1728 ≤ s.selbergSum z := by
      have hcube : (Real.log y) ^ 3 / 64 ≤ (Real.log ((z : ℝ) + 1)) ^ 3 :=
        ((show (Real.log y) ^ 3 / 64 = (Real.log y / 4) ^ 3 by ring).trans_le
          (pow_le_pow_left₀ (by positivity) hlog_z1 3))
      have hbase := totient_div_cube_mul_log_add_one_cube_le_selbergSum_three hE y z
      have hmul := mul_le_mul_of_nonneg_left hcube (by positivity : 0 ≤ ((q.totient : ℝ) / q) ^ 3)
      have hdiv := div_le_div_of_nonneg_right hmul (by norm_num : (0 : ℝ) ≤ 27)
      exact (by ring : ((q.totient : ℝ) / q) ^ 3 * (Real.log y) ^ 3 / 1728 =
        ((q.totient : ℝ) / q) ^ 3 * ((Real.log y) ^ 3 / 64) / 27).le.trans (hdiv.trans hbase)
    rw [div_le_iff₀ hS_pos]
    calc y = (1728 * ((q : ℝ) / q.totient) ^ 3 * (y / (Real.log y) ^ 3)) *
          (((q.totient : ℝ) / q) ^ 3 * (Real.log y) ^ 3 / 1728) := by
            field_simp [hphi_pos.ne', hq_rpos.ne', hlog_pos.ne']
      _ ≤ (1728 * ((q : ℝ) / q.totient) ^ 3 * (y / (Real.log y) ^ 3)) * s.selbergSum z :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
  -- Step 2: Bound the sifting-loss and remainder terms via `(log y)^9 ≤ 2^9 * 9! * sqrt y`.
  have herr : 3 * (z : ℝ) + (z : ℝ) ^ 2 * (1 + Real.log (2 * (z : ℝ))) ^ 6 ≤
      12448235520 * ((q : ℝ) / q.totient) ^ 3 * (y / (Real.log y) ^ 3) := by
    have hz_sq_sqrt : (z : ℝ) ^ 2 ≤ Real.sqrt y :=
      (pow_le_pow_left₀ (_root_.Nat.cast_nonneg z) hz_le_R 2).trans_eq <| by
        dsimp only [R]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le, Real.sqrt_eq_rpow]
        norm_num
    have hz_sqrt : (z : ℝ) ≤ Real.sqrt y :=
      (le_self_pow₀ (by exact_mod_cast hz1 : (1 : ℝ) ≤ z) (by decide)).trans hz_sq_sqrt
    have hlog_2z : 1 + Real.log (2 * (z : ℝ)) ≤ 2 * Real.log y := by
      rw [Real.log_mul (by norm_num) (by exact_mod_cast (by omega : z ≠ 0))]
      have hlogz : Real.log z ≤ Real.log y / 4 :=
        (Real.log_le_log (by exact_mod_cast hz1) hz_le_R).trans_eq <| by
          dsimp only [R]; rw [Real.log_rpow hy_pos]; ring
      linarith [Real.log_two_lt_d9]
    have h1log_nn : 0 ≤ 1 + Real.log (2 * (z : ℝ)) := by
      linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * z) : (1 : ℝ) ≤ 2 * z)]
    have hpoly : 3 * (z : ℝ) + (z : ℝ) ^ 2 * (1 + Real.log (2 * (z : ℝ))) ^ 6 ≤
        67 * Real.sqrt y * (Real.log y) ^ 6 := by
      have ht2 : (z : ℝ) ^ 2 * (1 + Real.log (2 * (z : ℝ))) ^ 6 ≤
          Real.sqrt y * (64 * (Real.log y) ^ 6) :=
        mul_le_mul hz_sq_sqrt ((pow_le_pow_left₀ h1log_nn hlog_2z 6).trans_eq (by ring))
          (pow_nonneg h1log_nn 6) (Real.sqrt_nonneg y)
      have ht1 : 3 * (z : ℝ) ≤ 3 * Real.sqrt y * (Real.log y) ^ 6 :=
        (by linarith only [hz_sqrt] : 3 * (z : ℝ) ≤ 3 * Real.sqrt y * 1).trans
          (mul_le_mul_of_nonneg_left (one_le_pow₀ hlog1) (by positivity))
      linarith only [ht1, ht2]
    have hexp9 : (Real.log y) ^ 9 ≤ 185794560 * Real.sqrt y := by
      have h1 := Real.pow_div_factorial_le_exp (Real.log y / 2) (by positivity) 9
      rw [show Real.exp (Real.log y / 2) = Real.sqrt y by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy_pos]; congr 1; ring,
        div_pow, show (9 : ℕ).factorial = 362880 by decide, _root_.Nat.cast_ofNat] at h1
      linarith [(div_le_iff₀ (by norm_num)).mp ((div_le_iff₀ (by norm_num)).mp h1)]
    have hy_bound : 67 * Real.sqrt y * (Real.log y) ^ 6 ≤
        12448235520 * (y / (Real.log y) ^ 3) := by
      rw [mul_div_assoc', le_div_iff₀ (pow_pos hlog_pos 3)]
      calc 67 * Real.sqrt y * (Real.log y) ^ 6 * (Real.log y) ^ 3
          = 67 * Real.sqrt y * (Real.log y) ^ 9 := by ring
        _ ≤ 67 * Real.sqrt y * (185794560 * Real.sqrt y) :=
            mul_le_mul_of_nonneg_left hexp9 (by positivity)
        _ = 12448235520 * (Real.sqrt y * Real.sqrt y) := by ring
        _ = 12448235520 * y := by rw [Real.mul_self_sqrt hy_pos.le]
    exact (hpoly.trans hy_bound).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hphi_ge1 (by norm_num : (0 : ℝ) ≤ 12448235520))
        (by positivity : 0 ≤ y / (Real.log y) ^ 3))
  -- Step 3: Combine main and remainder bounds via the unconditional Selberg inequality.
  have hsift := linearFormsSiftedCount_le_div_selbergSum_add 3 a b y P
    (PaperLib.Nat.squarefree_threeFormSiftingProd E₀ z)
    (fun _ hp hpP ↦ linearFormSolutionCount_three_pos_of_dvd hp hpP)
    (fun _ hp hpP ↦ linearFormSolutionCount_three_lt_of_dvd hp hpP) hz1
  rw [max_eq_left hy_pos.le] at hsift
  have hrem := sum_divisors_threeFormSiftingProd_lcm_le a b hz1
  have hcomb : 3 * (z : ℝ) + (linearFormsSiftedCount 3 a b y P : ℝ) ≤
      (1728 + 12448235520) * ((q : ℝ) / q.totient) ^ 3 * (y / (Real.log y) ^ 3) := by
    dsimp only [s] at hmain
    linarith only [hsift, hmain, hrem, herr]
  exact hcomb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (1728 + 12448235520 : ℝ) ≤ 2 ^ 34) (by positivity))
    (by positivity))

/-- Uniform explicit Selberg upper bound for the sifted count of three integer linear forms with
nonzero discriminant $E(a, b) \ne 0$: for every real $y \ge 3$, with
$z = \lfloor y^{1/4} \rfloor_+$ and $P = P_3(|E(a, b)|, z)$,
$S(\mathcal{A}_{a, b}(y), P) \le 2^{34} \left(\frac{6 |E(a, b)|}{\varphi(6 |E(a, b)|)}\right)^3
\frac{y}{(\log y)^3}$. -/
theorem linearFormsSiftedCount_three_le {a b : Fin 3 → ℤ}
    (hE : linearFormDiscriminant 3 a b ≠ 0) {y : ℝ} (hy : 3 ≤ y) :
    (linearFormsSiftedCount 3 a b y
      (PaperLib.Nat.threeFormSiftingProd
        (linearFormDiscriminant 3 a b).natAbs ⌊y ^ (1 / 4 : ℝ)⌋₊) : ℝ) ≤
      (2 : ℝ) ^ 34 *
        (((6 * (linearFormDiscriminant 3 a b).natAbs : ℕ) : ℝ) /
          (6 * (linearFormDiscriminant 3 a b).natAbs).totient) ^ 3 *
        (y / (Real.log y) ^ 3) := by
  have h := three_mul_z_add_linearFormsSiftedCount_three_le hE hy
  linarith [show (0 : ℝ) ≤ 3 * (⌊y ^ (1 / 4 : ℝ)⌋₊ : ℝ) by positivity]

/-- Uniform explicit Selberg upper bound for the simultaneous prime count of three integer linear
forms with nonzero discriminant $E(a, b) \ne 0$: for every real $y \ge 3$,
$\mathcal{N}(3, a, b; y) \le 2^{34} \left(\frac{6 |E(a, b)|}{\varphi(6 |E(a, b)|)}\right)^3
\frac{y}{(\log y)^3}$. -/
theorem linearFormsPrimeCount_three_le {a b : Fin 3 → ℤ}
    (hE : linearFormDiscriminant 3 a b ≠ 0) {y : ℝ} (hy : 3 ≤ y) :
    (linearFormsPrimeCount 3 a b y : ℝ) ≤
      (2 : ℝ) ^ 34 *
        (((6 * (linearFormDiscriminant 3 a b).natAbs : ℕ) : ℝ) /
          (6 * (linearFormDiscriminant 3 a b).natAbs).totient) ^ 3 *
        (y / (Real.log y) ^ 3) := by
  have ha : ∀ i : Fin 3, a i ≠ 0 := fun i ↦ by
    rw [linearFormDiscriminant_def] at hE
    exact _root_.Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hE) i (_root_.Finset.mem_univ i)
  have hred : (linearFormsPrimeCount 3 a b y : ℝ) ≤ 3 * (⌊y ^ (1 / 4 : ℝ)⌋₊ : ℝ) +
      (linearFormsSiftedCount 3 a b y (PaperLib.Nat.threeFormSiftingProd
        (linearFormDiscriminant 3 a b).natAbs ⌊y ^ (1 / 4 : ℝ)⌋₊) : ℝ) := by
    exact_mod_cast linearFormsPrimeCount_le_mul_add_siftedCount_of_dvd_le 3 ha y
      fun _ hp hpP ↦ PaperLib.Nat.le_of_prime_dvd_threeFormSiftingProd hp hpP
  exact hred.trans (three_mul_z_add_linearFormsSiftedCount_three_le hE hy)

end Int

end PaperLib
