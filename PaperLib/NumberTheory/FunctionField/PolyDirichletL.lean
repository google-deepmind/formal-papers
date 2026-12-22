/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldL
public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldPNT
public import PaperLib.NumberTheory.FunctionField.ClosedPoint
public import PaperLib.NumberTheory.FunctionField.PolyArith
public import PaperLib.NumberTheory.FunctionField.PolyDirichletChar
public import PaperLib.NumberTheory.FunctionField.PolyPrimeSums
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Weil Riemann Hypothesis for Polynomial Dirichlet $L$-Functions and Explicit Prime Sum Bounds

This module builds on `PaperLib.NumberTheory.FunctionField.PolyDirichletChar` to prove the
Weil Riemann Hypothesis for polynomial Dirichlet $L$-polynomials over finite fields $\mathbb{F}_q$
and the resulting explicit character sum bounds over monic irreducible polynomials:

1. **Logarithmic-derivative recurrence and Euler factorization**: relates the coefficients
   `Polynomial.dirichletLCoeff χ k` to `Polynomial.dirichletWeightedPrimeSum χ k` and proves the
   exact factorization identity `Polynomial.dirichletCharLPoly_eq_heckeCompleteLPoly_mul` connecting
   `Polynomial.dirichletCharLPoly χ` to `TauCeti.FunctionField.heckeCompleteLPoly` via the idelic
   Hecke character `Polynomial.idelicHeckeCharOfDirichlet`.
2. **Weil Riemann Hypothesis (`Polynomial.norm_root_dirichletLRecipPoly_eq_one_or_sqrt`,
   `Polynomial.re_eq_zero_or_half_of_dirichletL_eq_zero`)**: every reciprocal root $\alpha$ of
   `dirichletCharLPoly χ` ($\deg F \ge 1$, $\chi \neq 1$) satisfies $\|\alpha\| = 1$ or
   $\|\alpha\| = \sqrt{q}$, so every zero $s \in \mathbb{C}$ of `dirichletL χ s` satisfies
   $\mathrm{Re}(s) = 0$ or $\mathrm{Re}(s) = 1/2$ (in particular `dirichletL χ s ≠ 0` for
   $\mathrm{Re}(s) > 1/2$).
3. **Explicit prime polynomial character sum bounds**:
   `Polynomial.norm_sum_monicIrredPolysOfNatDegree_dirichletEval_le_sharp` and
   `Polynomial.norm_sum_monicIrredPolysOfNatDegree_dirichletEval_le`, showing
   $$\left\|\sum_{\substack{P\text{ monic irred} \\ \deg P = k}} \chi(P)\right\| \le
     \left(\deg F - 1 + \zeta_{\mathbb{F}_q[X]}(2)\right)\frac{q^{k/2}}{k} \le
     (\deg F + 1)\frac{q^{k/2}}{k} \le 2\,\deg F\,\frac{q^{k/2}}{k}.$$
4. **Non-vacuity witnesses over $\mathbb{F}_3$**: explicit primitive Dirichlet characters modulo
   $X$ and $X^2 + 1$.

## References

* M. Rosen, *Number Theory in Function Fields*, GTM 210, Springer, 2002, Chapter 4.
* A. Weil, *Sur les courbes algébriques et les variétés qui s'en déduisent*, Hermann, 1948.
* Allysa Lumley, *Complex Moments and the distribution of Values of $L(1,\chi_D)$ over Function
  Fields with Applications to Class Numbers*, arXiv:1804.09847 (2018) (source licensed under CC
  BY 4.0).
-/

public section

open TauCeti TauCeti.FunctionField AlgebraicGeometry IsDedekindDomain
open scoped BigOperators nonZeroDivisors WithZero ValuativeRel

namespace Polynomial

/-! ### 1. Factorization Identity, Weil RH, and Explicit Prime Sum Bounds -/

section Helpers

private lemma monic_multiset_prod_dirL {Fq : Type*} [Field Fq] (M : Multiset Fq[X])
    (hM : ∀ p ∈ M, p.Monic) : M.prod.Monic := by
  induction M using Multiset.induction_on with
  | empty => simp [monic_one]
  | cons p s ih =>
    rw [Multiset.prod_cons]
    exact (hM p (Multiset.mem_cons_self p s)).mul
      (ih fun q hq ↦ hM q (Multiset.mem_cons_of_mem hq))

private lemma natDegree_multiset_prod_dirL {Fq : Type*} [Field Fq] (M : Multiset Fq[X])
    (hM : ∀ p ∈ M, p.Monic) : M.prod.natDegree = (M.map natDegree).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    have hp := hM p (Multiset.mem_cons_self p s)
    have hs := monic_multiset_prod_dirL s fun q hq ↦ hM q (Multiset.mem_cons_of_mem hq)
    rw [Multiset.prod_cons, natDegree_mul hp.ne_zero hs.ne_zero, Multiset.map_cons,
      Multiset.sum_cons, ih fun q hq ↦ hM q (Multiset.mem_cons_of_mem hq)]

private lemma sum_map_natDegree_eq_sum_count {Fq : Type*} [Semiring Fq] [DecidableEq Fq]
    (M : Multiset Fq[X]) :
    (M.map natDegree).sum = ∑ P ∈ M.toFinset, M.count P * P.natDegree := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.toFinset_cons]
    by_cases ha : a ∈ t.toFinset
    · rw [Finset.insert_eq_of_mem ha, ← Finset.add_sum_erase _ _ ha]
      conv_rhs => rw [← Finset.add_sum_erase _ _ ha]
      simp only [Multiset.count_cons_self, Nat.succ_mul]
      have hrest : ∑ x ∈ t.toFinset.erase a, Multiset.count x (a ::ₘ t) * x.natDegree =
          ∑ x ∈ t.toFinset.erase a, Multiset.count x t * x.natDegree :=
        Finset.sum_congr rfl fun x hx ↦ by
          rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
      rw [hrest]; omega
    · have ha' : a ∉ t := mt Multiset.mem_toFinset.mpr ha
      rw [Finset.sum_insert ha, Multiset.count_cons_self, Multiset.count_eq_zero.mpr ha',
        zero_add, one_mul]
      congr 1; exact Finset.sum_congr rfl fun x hx ↦ by
        rw [Multiset.count_cons_of_ne (fun hxa ↦ ha (by subst hxa; exact hx))]

private lemma multiset_sum_norm_le_bound (S : Multiset ℂ) (B : ℝ)
    (hS : ∀ α ∈ S, ‖α‖ ≤ B) : (S.map norm).sum ≤ (S.card : ℝ) * B := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_succ]
    calc ‖a‖ + (t.map norm).sum
        ≤ B + (t.card : ℝ) * B :=
          add_le_add (hS a (Multiset.mem_cons_self _ _))
            (ih fun x hx ↦ hS x (Multiset.mem_cons_of_mem hx))
      _ = ((t.card : ℝ) + 1) * B := by ring

end Helpers

section WeilRHAndCharSumGRH

variable {Fq : Type*} [Field Fq] [Finite Fq]

/-- Weighted prime-polynomial character sum
$S_k(\chi) = \sum_{d \mid k} d \sum_{P\text{ monic irred},\,\deg P = d} \chi(P)^{k/d}$. -/
@[expose] noncomputable def dirichletWeightedPrimeSum {F : Fq[X]} (χ : DirichletChar ℂ F)
    (k : ℕ) : ℂ :=
  ∑ d ∈ k.divisors, (d : ℂ) *
    ∑ P ∈ monicIrredPolysOfNatDegree Fq d, dirichletEval χ P ^ (k / d)

lemma dirichletWeightedPrimeSum_def {F : Fq[X]} (χ : DirichletChar ℂ F) (k : ℕ) :
    dirichletWeightedPrimeSum χ k =
      ∑ d ∈ k.divisors, (d : ℂ) *
        ∑ P ∈ monicIrredPolysOfNatDegree Fq d, dirichletEval χ P ^ (k / d) := rfl

/-- The finite set of monic irreducible divisors of `F : Fq[X]`. -/
noncomputable def monicIrredDivisors (F : Fq[X]) : Finset Fq[X] := by
  classical
  exact ((Finset.Icc 1 F.natDegree).biUnion (monicIrredPolysOfNatDegree Fq)).filter (· ∣ F)

lemma mem_monicIrredDivisors {F : Fq[X]} (hF : F ≠ 0) {P : Fq[X]} :
    P ∈ monicIrredDivisors F ↔ P.Monic ∧ Irreducible P ∧ P ∣ F := by
  classical
  rw [monicIrredDivisors, Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨d, _, hPd⟩, hPF⟩
    obtain ⟨hPm, hPi, _⟩ := (mem_monicIrredPolysOfNatDegree d).mp hPd
    exact ⟨hPm, hPi, hPF⟩
  · rintro ⟨hPm, hPi, hPF⟩
    exact ⟨⟨P.natDegree, Finset.mem_Icc.mpr
      ⟨hPi.natDegree_pos, natDegree_le_of_dvd hPF hF⟩,
      (mem_monicIrredPolysOfNatDegree _).mpr ⟨hPm, hPi, rfl⟩⟩, hPF⟩

/-- Value of `heckePlaceValue` at `Place.adicOfIrreducible hP` (or `0` when `P` is not
irreducible). -/
noncomputable def heckePlaceValueAtPoly
    (ξ : FunctionFieldIdeleGroup Fq (RatFunc Fq) →* Circle) (P : Fq[X]) : ℂ := by
  classical
  exact if hP : Irreducible P then
    heckePlaceValue (IsFunctionField.ratFunc Fq) ξ (Place.adicOfIrreducible hP)
  else 0

@[simp] lemma heckePlaceValueAtPoly_of_irreducible
    (ξ : FunctionFieldIdeleGroup Fq (RatFunc Fq) →* Circle) {P : Fq[X]}
    (hP : Irreducible P) :
    heckePlaceValueAtPoly ξ P =
      heckePlaceValue (IsFunctionField.ratFunc Fq) ξ (Place.adicOfIrreducible hP) := by
  classical rw [heckePlaceValueAtPoly]; split_ifs; rfl

theorem mul_dirichletLCoeff_eq_sum {F : Fq[X]} (χ : DirichletChar ℂ F) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℂ) * dirichletLCoeff χ k =
      ∑ m ∈ Finset.Icc 1 k, dirichletWeightedPrimeSum χ m * dirichletLCoeff χ (k - m) := by
  classical
  have hk_ne : k ≠ 0 := Nat.ne_of_gt hk
  let U_k := (Finset.Icc 1 k).biUnion (monicIrredPolysOfNatDegree Fq)
  let M_k := monicPolysOfNatDegree Fq k
  have hP_prop : ∀ P ∈ U_k, P.Monic ∧ Irreducible P ∧ 1 ≤ P.natDegree ∧ P.natDegree ≤ k := by
    intro P hP; obtain ⟨d, hd, hPd⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨hPm, hPi, _⟩ := (mem_monicIrredPolysOfNatDegree d).mp hPd
    have := Finset.mem_Icc.mp hd; exact ⟨hPm, hPi, by omega, by omega⟩
  have hpow_dvd_iff {f P : Fq[X]} (hf : f ∈ M_k) (hP : P ∈ U_k) (j : ℕ) :
      P ^ j ∣ f ↔ j ≤ (UniqueFactorizationMonoid.normalizedFactors f).count P := by
    obtain ⟨hPm, hPi, _, _⟩ := hP_prop P hP
    have hfm := ((mem_monicPolysOfNatDegree k).mp hf).1
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero j hPm.ne_zero) hfm.ne_zero, UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hPi, hPm.normalize_eq_self,
      Multiset.nsmul_singleton, Multiset.le_iff_count]
    exact ⟨fun h ↦ by simpa using h P, fun hj Q ↦ by
      by_cases hQP : Q = P
      · subst hQP; simpa using hj
      · simp [Multiset.count_replicate, Ne.symm hQP]⟩
  have hLHS1 : (k : ℂ) * dirichletLCoeff χ k =
      ∑ f ∈ M_k, ∑ P ∈ U_k, ∑ j ∈ Finset.Icc 1 k,
        if P ^ j ∣ f then (P.natDegree : ℂ) * dirichletEval χ f else 0 := by
    rw [dirichletLCoeff_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun f hf ↦ ?_
    obtain ⟨hfm, hfdeg⟩ := (mem_monicPolysOfNatDegree k).mp hf
    let M := UniqueFactorizationMonoid.normalizedFactors f
    have hM_mon : ∀ p ∈ M, p.Monic ∧ Irreducible p := fun p hp ↦
      ⟨(normalize_eq_self_iff_monic (UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors
          hp)).mp (UniqueFactorizationMonoid.normalize_normalized_factor p hp),
        UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp⟩
    have hf_eq : f = M.prod := eq_of_monic_of_associated hfm
      (monic_multiset_prod_dirL M fun p hp ↦ (hM_mon p hp).1)
      (UniqueFactorizationMonoid.prod_normalizedFactors hfm.ne_zero).symm
    have hM_sub : M.toFinset ⊆ U_k := fun p hp ↦ by
      have hm := Multiset.mem_toFinset.mp hp; have ⟨hpm, hpi⟩ := hM_mon p hm
      exact Finset.mem_biUnion.mpr ⟨p.natDegree, Finset.mem_Icc.mpr ⟨hpi.natDegree_pos,
        hfdeg ▸ natDegree_le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hm)
          hfm.ne_zero⟩, (mem_monicIrredPolysOfNatDegree _).mpr ⟨hpm, hpi, rfl⟩⟩
    have hdeg_f : (k : ℂ) = ∑ P ∈ U_k, (M.count P : ℂ) * (P.natDegree : ℂ) := by
      have hN : k = ∑ P ∈ M.toFinset, M.count P * P.natDegree := by
        rw [← hfdeg, hf_eq, natDegree_multiset_prod_dirL M fun p hp ↦ (hM_mon p hp).1,
          sum_map_natDegree_eq_sum_count]
      have hsum_sub : ∑ P ∈ M.toFinset, (M.count P : ℂ) * (P.natDegree : ℂ) =
          ∑ P ∈ U_k, (M.count P : ℂ) * (P.natDegree : ℂ) :=
        Finset.sum_subset hM_sub fun P _ hPn ↦ by
          rw [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hPn),
            Nat.cast_zero, zero_mul]
      rw [hN]; push_cast; exact hsum_sub
    rw [hdeg_f, Finset.sum_mul]; refine Finset.sum_congr rfl fun P hP ↦ ?_
    obtain ⟨_, _, hP1, _⟩ := hP_prop P hP
    have hcnt_le : M.count P ≤ k := by
      by_cases hPm : P ∈ M
      · have hle : M.count P * P.natDegree ≤ k := by
          rw [← hfdeg, hf_eq, natDegree_multiset_prod_dirL M fun p hp ↦ (hM_mon p hp).1,
            sum_map_natDegree_eq_sum_count]
          exact Finset.single_le_sum (f := fun Q ↦ M.count Q * Q.natDegree)
            (fun _ _ ↦ Nat.zero_le _) (Multiset.mem_toFinset.mpr hPm)
        nlinarith
      · rw [Multiset.count_eq_zero_of_notMem hPm]; exact Nat.zero_le _
    dsimp only [M] at hcnt_le
    have hfilt : (Finset.Icc 1 k).filter (fun j ↦ P ^ j ∣ f) = Finset.Icc 1 (M.count P) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc, hpow_dvd_iff hf hP j]
      dsimp only [M]; omega
    rw [← Finset.sum_filter (p := fun j ↦ P ^ j ∣ f), hfilt, Finset.sum_const, Nat.card_Icc,
      show M.count P + 1 - 1 = M.count P by omega, nsmul_eq_mul]; ring
  have hswap : (∑ f ∈ M_k, ∑ P ∈ U_k, ∑ j ∈ Finset.Icc 1 k,
        if P ^ j ∣ f then (P.natDegree : ℂ) * dirichletEval χ f else 0) =
      ∑ P ∈ U_k, ∑ j ∈ (Finset.Icc 1 k).filter (fun j ↦ j * P.natDegree ≤ k),
        ((P.natDegree : ℂ) * dirichletEval χ P ^ j) *
          dirichletLCoeff χ (k - j * P.natDegree) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun P hP ↦ ?_
    rw [Finset.sum_comm]
    have hj_eq : ∀ j ∈ Finset.Icc 1 k,
        (∑ x ∈ M_k, if P ^ j ∣ x then (P.natDegree : ℂ) * dirichletEval χ x else 0) =
          if j * P.natDegree ≤ k then
            ((P.natDegree : ℂ) * dirichletEval χ P ^ j) *
              dirichletLCoeff χ (k - j * P.natDegree)
          else 0 := fun j _ ↦ by
      obtain ⟨hPm, _, _, _⟩ := hP_prop P hP
      by_cases hjk : j * P.natDegree ≤ k
      · rw [ite_eq_left hjk, ← Finset.sum_filter, dirichletLCoeff_def, Finset.mul_sum]
        refine (Finset.sum_bij (fun h _ ↦ P ^ j * h) ?_ ?_ ?_ ?_).symm
        · intro h hh; obtain ⟨hhm, hhd⟩ := (mem_monicPolysOfNatDegree _).mp hh
          exact Finset.mem_filter.mpr ⟨(mem_monicPolysOfNatDegree _).mpr ⟨(hPm.pow j).mul hhm, by
            rw [natDegree_mul (pow_ne_zero j hPm.ne_zero) hhm.ne_zero, hPm.natDegree_pow]; omega⟩,
            dvd_mul_right _ _⟩
        · intro _ _ _ _ heq; exact mul_left_cancel₀ (pow_ne_zero j hPm.ne_zero) heq
        · intro f hf; obtain ⟨hfm_mem, h, rfl⟩ := Finset.mem_filter.mp hf
          obtain ⟨hfm, hfd⟩ := (mem_monicPolysOfNatDegree _).mp hfm_mem
          have hh_ne : h ≠ 0 := right_ne_zero_of_mul hfm.ne_zero
          have hh_mon : h.Monic := by
            have hlc : (P ^ j * h).leadingCoeff = 1 := hfm.leadingCoeff
            rw [leadingCoeff_mul, (hPm.pow j).leadingCoeff, one_mul] at hlc
            exact hlc
          exact ⟨h, (mem_monicPolysOfNatDegree _).mpr ⟨hh_mon, by
            have := natDegree_mul (pow_ne_zero j hPm.ne_zero) hh_ne
            rw [hfd, hPm.natDegree_pow] at this; omega⟩, rfl⟩
        · intro h _; rw [dirichletEval_mul, dirichletEval_pow]; ring
      · rw [ite_eq_right hjk]; refine Finset.sum_eq_zero fun x hx ↦ ?_
        obtain ⟨hxm, hxd⟩ := (mem_monicPolysOfNatDegree k).mp hx
        rw [ite_eq_right fun hdvd ↦ hjk (by
          have hle := natDegree_le_of_dvd hdvd hxm.ne_zero
          rw [hPm.natDegree_pow, hxd] at hle; exact hle)]
    rw [Finset.sum_congr rfl hj_eq, ← Finset.sum_filter]
  let S_pair := (U_k ×ˢ Finset.Icc 1 k).filter fun x ↦ x.2 * x.1.natDegree ≤ k
  have hS_pair : (∑ P ∈ U_k, ∑ j ∈ (Finset.Icc 1 k).filter (fun j ↦ j * P.natDegree ≤ k),
      ((P.natDegree : ℂ) * dirichletEval χ P ^ j) *
        dirichletLCoeff χ (k - j * P.natDegree)) =
      ∑ x ∈ S_pair, ((x.1.natDegree : ℂ) * dirichletEval χ x.1 ^ x.2) *
        dirichletLCoeff χ (k - x.2 * x.1.natDegree) := by
    conv_rhs => dsimp only [S_pair]; rw [Finset.sum_filter, Finset.sum_product]
    simp_rw [← Finset.sum_filter]
  rw [hLHS1, hswap, hS_pair]
  have hmaps : ∀ x ∈ S_pair, x.2 * x.1.natDegree ∈ Finset.Icc 1 k := fun x hx ↦ by
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hx.1.2.1 (hP_prop x.1 hx.1.1).2.2.1, hx.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := S_pair) (t := Finset.Icc 1 k)
    (g := fun x : Fq[X] × ℕ ↦ x.2 * x.1.natDegree) hmaps]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_b := Finset.mem_Icc.mp hm
  have hfact : ∑ x ∈ S_pair.filter (fun x ↦ x.2 * x.1.natDegree = m),
      ((x.1.natDegree : ℂ) * dirichletEval χ x.1 ^ x.2) *
        dirichletLCoeff χ (k - x.2 * x.1.natDegree) =
      (∑ x ∈ S_pair.filter (fun x ↦ x.2 * x.1.natDegree = m),
        (x.1.natDegree : ℂ) * dirichletEval χ x.1 ^ x.2) * dirichletLCoeff χ (k - m) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
  rw [hfact]; congr 1
  have hmaps2 : ∀ x ∈ S_pair.filter (fun x ↦ x.2 * x.1.natDegree = m),
      x.1.natDegree ∈ m.divisors := fun x hx ↦
    Nat.mem_divisors.mpr ⟨⟨x.2, by linarith [(Finset.mem_filter.mp hx).2]⟩, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to (t := m.divisors) (g := fun x : Fq[X] × ℕ ↦ x.1.natDegree)
    hmaps2, dirichletWeightedPrimeSum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd := (Nat.mem_divisors.mp hd).1
  have hd_pos := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
  rw [Finset.mul_sum]; refine Finset.sum_bij (fun x _ ↦ x.1) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hx
    exact (mem_monicIrredPolysOfNatDegree _).mpr
      ⟨(hP_prop x.1 hx.1.1.1.1).1, (hP_prop x.1 hx.1.1.1.1).2.1, hx.2⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [Finset.mem_filter, Finset.mem_filter] at hx₁ hx₂
    have hm1 := hx₁.1.2; have hm2 := hx₂.1.2
    rw [hx₁.2] at hm1; rw [hx₂.2] at hm2
    exact Prod.ext heq (Nat.eq_of_mul_eq_mul_right hd_pos (hm1.trans hm2.symm))
  · intro P hP; obtain ⟨_, _, hPd⟩ := (mem_monicIrredPolysOfNatDegree d).mp hP
    have hmul : m / d * P.natDegree = m := by rw [hPd, Nat.div_mul_cancel hd_dvd]
    refine ⟨(P, m / d), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨⟨⟨Finset.mem_biUnion.mpr ⟨d, Finset.mem_Icc.mpr
        ⟨hd_pos, (Nat.le_of_dvd (by omega) hd_dvd).trans hm_b.2⟩, hP⟩,
      Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd_pos,
        (Nat.div_le_self m d).trans hm_b.2⟩⟩, hmul.le.trans hm_b.2⟩, hmul⟩, hPd⟩
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_filter] at hx
    have hxm := hx.1.2
    rw [hx.2] at hxm ⊢
    rw [show x.2 = m / d from (Nat.div_eq_of_eq_mul_left hd_pos hxm.symm).symm]

private lemma X_mul_derivative_dirichletLSeries {F : Fq[X]} (χ : DirichletChar ℂ F) :
    PowerSeries.X * PowerSeries.derivative (dirichletLSeries χ) =
      dirichletLSeries χ *
        PowerSeries.mk (fun k ↦ if k = 0 then 0 else dirichletWeightedPrimeSum χ k) := by
  let Wser : PowerSeries ℂ :=
    PowerSeries.mk fun k ↦ if k = 0 then 0 else dirichletWeightedPrimeSum χ k
  ext n; rcases n with _ | k
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
      coeff_dirichletLSeries, mul_comm,
      show ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) from (Nat.cast_succ k).symm,
      mul_dirichletLCoeff_eq_sum χ (Nat.succ_pos k),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i (dirichletLSeries χ) * PowerSeries.coeff j Wser) (k + 1),
      Finset.sum_range_succ]
    simp only [Nat.sub_self, Wser, PowerSeries.coeff_mk, ite_true, mul_zero, add_zero]
    refine Finset.sum_bij (fun m _ ↦ k + 1 - m)
      (fun m hm ↦ by rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega)
      (fun _ hm₁ _ hm₂ _ ↦ by rw [Finset.mem_Icc] at hm₁ hm₂; omega)
      (fun i hi ↦ ⟨k + 1 - i,
        Finset.mem_Icc.mpr ⟨by rw [Finset.mem_range] at hi; omega, by omega⟩,
        by rw [Finset.mem_range] at hi; omega⟩) (fun m hm ↦ ?_)
    rw [Finset.mem_Icc] at hm
    rw [show k + 1 - (k + 1 - m) = m by omega, coeff_dirichletLSeries,
      ite_eq_right (by omega), mul_comm]

private lemma X_mul_derivative_one_sub_C_mul_X_pow (c : ℂ) {d : ℕ} (hd : 1 ≤ d) :
    PowerSeries.X * PowerSeries.derivative (1 - PowerSeries.C c * PowerSeries.X ^ d) =
      -(1 - PowerSeries.C c * PowerSeries.X ^ d) *
        (PowerSeries.mk fun k ↦ if k = 0 ∨ ¬ d ∣ k then 0 else (d : ℂ) * c ^ (k / d)) := by
  let M : PowerSeries ℂ :=
    PowerSeries.mk fun k ↦ if k = 0 ∨ ¬ d ∣ k then 0 else (d : ℂ) * c ^ (k / d)
  have hLHS : PowerSeries.X * PowerSeries.derivative (1 - PowerSeries.C c * PowerSeries.X ^ d) =
      -(PowerSeries.C ((d : ℂ) * c) * PowerSeries.X ^ d) := by
    rw [map_sub, PowerSeries.derivative_one, zero_sub, Derivation.leibniz,
      PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul, PowerSeries.derivative_pow,
      PowerSeries.derivative_X, mul_one, ← map_natCast PowerSeries.C d]
    calc PowerSeries.X * -(PowerSeries.C c * (PowerSeries.C (d : ℂ) * PowerSeries.X ^ (d - 1)))
        = -(PowerSeries.C c * PowerSeries.C (d : ℂ) *
            (PowerSeries.X * PowerSeries.X ^ (d - 1))) := by ring
      _ = -(PowerSeries.C ((d : ℂ) * c) * PowerSeries.X ^ d) := by
          rw [← pow_succ', Nat.sub_add_cancel hd, map_mul]; ring
  rw [hLHS]; ext n; rcases n with _ | m
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_neg, map_mul, map_pow,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
      zero_pow (by omega : d ≠ 0), mul_zero, neg_zero, map_mul,
      PowerSeries.constantCoeff_mk, ite_eq_left (Or.inl rfl), mul_zero]
  · have hRHS : PowerSeries.coeff (m + 1) (-(1 - PowerSeries.C c * PowerSeries.X ^ d) * M) =
        -(PowerSeries.coeff (m + 1) M -
          if d ≤ m + 1 then c * PowerSeries.coeff (m + 1 - d) M else 0) := by
      rw [neg_mul, map_neg, sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul]
      congr 2; split_ifs with hdm
      · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hdm
        rw [hr, PowerSeries.coeff_X_pow_mul, Nat.add_sub_cancel]
      · rw [PowerSeries.coeff_X_pow_mul', ite_eq_right hdm, mul_zero]
    rw [map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, hRHS]
    by_cases hdm : d ≤ m + 1
    · rw [ite_eq_left hdm, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      rcases eq_or_lt_of_le hdm with heq | hlt
      · simp [heq]
      · have hne0 : m + 1 - d ≠ 0 := by omega
        have hdvd_iff : d ∣ (m + 1) ↔ d ∣ (m + 1 - d) :=
          ⟨fun ⟨q, hq⟩ ↦ ⟨q - 1, by rw [Nat.mul_sub_one]; omega⟩,
           fun ⟨q, hq⟩ ↦ ⟨q + 1, by rw [Nat.mul_add, mul_one]; omega⟩⟩
        by_cases hdvd : d ∣ (m + 1)
        · have hquot : (m + 1) / d = (m + 1 - d) / d + 1 := by
            obtain ⟨q, hq⟩ := hdvd; have hq1 : 1 ≤ q := by nlinarith
            rw [hq, show d * q - d = d * (q - 1) by rw [Nat.mul_sub_one],
              Nat.mul_div_right _ hd, Nat.mul_div_right _ hd]; omega
          simp [hdvd, hdvd_iff.mp hdvd, hne0, hlt.ne', hquot, pow_succ', mul_left_comm]
        · simp [hdvd, mt hdvd_iff.mpr hdvd, hlt.ne']
    · have hnd : ¬ d ∣ (m + 1) := fun h ↦ hdm (Nat.le_of_dvd (by omega) h)
      dsimp only [M]
      rw [PowerSeries.coeff_mk, ite_eq_left (Or.inr hnd), ite_eq_right hdm,
        ite_eq_right (show m + 1 ≠ d by omega), sub_zero, neg_zero, mul_zero, neg_zero]

private lemma heckeWeightedPlaceSum_sub_dirichletWeightedPrimeSum {F : Fq[X]}
    (hF : 1 ≤ F.natDegree) (χ : DirichletChar ℂ F) {k : ℕ} (hk : 1 ≤ k) :
    let hK := IsFunctionField.ratFunc Fq
    let hF0 : F ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
    let ξ := idelicHeckeCharOfDirichlet hF0 χ
    heckeWeightedPlaceSum hK ξ k - dirichletWeightedPrimeSum χ k =
      heckePlaceValue hK ξ (Place.infty Fq) ^ k +
        ∑ P ∈ monicIrredDivisors F,
          if P.natDegree ∣ k then
            (P.natDegree : ℂ) * heckePlaceValueAtPoly ξ P ^ (k / P.natDegree)
          else 0 := by
  classical
  intro hK hF0 ξ
  have hdvd_eq (d : ℕ) :
      ∑ v ∈ placesOfDegreeFinset hK d, heckePlaceValue hK ξ v ^ (k / d) =
        (if d = 1 then heckePlaceValue hK ξ (Place.infty Fq) ^ k else 0) +
          ∑ P ∈ monicIrredPolysOfNatDegree Fq d, heckePlaceValueAtPoly ξ P ^ (k / d) := by
    have hbij : ∑ v ∈ (placesOfDegreeFinset hK d).erase (Place.infty Fq),
        heckePlaceValue hK ξ v ^ (k / d) =
        ∑ P ∈ monicIrredPolysOfNatDegree Fq d, heckePlaceValueAtPoly ξ P ^ (k / d) := by
      refine (Finset.sum_bij (fun P hP ↦ Place.adicOfIrreducible
          ((mem_monicIrredPolysOfNatDegree d).mp hP).2.1) ?_ ?_ ?_ ?_).symm
      · intro P hP; obtain ⟨_, hPi, hPd⟩ := (mem_monicIrredPolysOfNatDegree d).mp hP
        exact Finset.mem_erase.mpr
          ⟨by rw [Place.adicOfIrreducible_def]; exact Place.ofPrime_ne_infty Fq _,
            (mem_placesOfDegreeFinset_iff hK).mpr (by rw [Place.degree_adicOfIrreducible, hPd])⟩
      · intro P₁ hP₁ P₂ hP₂ heq
        obtain ⟨hPm₁, hPi₁, _⟩ := (mem_monicIrredPolysOfNatDegree d).mp hP₁
        obtain ⟨hPm₂, hPi₂, _⟩ := (mem_monicIrredPolysOfNatDegree d).mp hP₂
        exact eq_of_monic_of_associated hPm₁ hPm₂
          ((Place.adicOfIrreducible_eq_adicOfIrreducible_iff hPi₁ hPi₂).mp heq)
      · intro v hv; obtain ⟨hv_ne, hv_d⟩ := Finset.mem_erase.mp hv
        cases hq : (Place.ratFuncEquivMonicIrreducible Fq).symm v with
        | none =>
          exact absurd (by simpa using congrArg (Place.ratFuncEquivMonicIrreducible Fq) hq) hv_ne
        | some q =>
          have hqv : Place.adicOfIrreducible q.property.2 = v := by
            rw [← Place.ratFuncEquivMonicIrreducible_some Fq q, ← hq, Equiv.apply_symm_apply]
          refine ⟨q.val, (mem_monicIrredPolysOfNatDegree d).mpr ⟨q.property.1, q.property.2, ?_⟩,
              hqv⟩
          rw [← Place.degree_adicOfIrreducible q.property.2, hqv,
            (mem_placesOfDegreeFinset_iff hK).mp hv_d]
      · intro P hP
        rw [heckePlaceValueAtPoly_of_irreducible ξ ((mem_monicIrredPolysOfNatDegree d).mp hP).2.1]
    rw [← hbij]; by_cases hd1 : d = 1
    · subst hd1
      rw [ite_eq_left rfl, Nat.div_one,
        ← Finset.add_sum_erase _ _ ((mem_placesOfDegreeFinset_iff hK).mpr (Place.degree_infty Fq))]
    · rw [ite_eq_right hd1, zero_add, Finset.erase_eq_self.mpr fun hm ↦ by
        have hdeg := (mem_placesOfDegreeFinset_iff hK).mp hm
        rw [Place.degree_infty] at hdeg; exact hd1 hdeg.symm]
  have hsum_deg :
      (∑ d ∈ k.divisors, (d : ℂ) *
          ∑ v ∈ placesOfDegreeFinset hK d, heckePlaceValue hK ξ v ^ (k / d)) =
        (∑ d ∈ k.divisors, (d : ℂ) *
          (if d = 1 then heckePlaceValue hK ξ (Place.infty Fq) ^ k else 0)) +
          ∑ d ∈ k.divisors, (d : ℂ) *
            ∑ P ∈ monicIrredPolysOfNatDegree Fq d, heckePlaceValueAtPoly ξ P ^ (k / d) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [hdvd_eq d, mul_add]
  rw [heckeWeightedPlaceSum_def, dirichletWeightedPrimeSum, hsum_deg]
  have hinf_sum : (∑ d ∈ k.divisors, (d : ℂ) *
      if d = 1 then heckePlaceValue hK ξ (Place.infty Fq) ^ k else 0) =
      heckePlaceValue hK ξ (Place.infty Fq) ^ k := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro d _ hd1; simp [hd1]
    · intro h1; exact absurd (Nat.one_mem_divisors.mpr (by omega : k ≠ 0)) h1
  rw [hinf_sum, add_sub_assoc]; congr 1; rw [← Finset.sum_sub_distrib]
  have hdiff_d (d : ℕ) (hd : d ∈ k.divisors) :
      (d : ℂ) * ∑ P ∈ monicIrredPolysOfNatDegree Fq d, heckePlaceValueAtPoly ξ P ^ (k / d) -
        (d : ℂ) * ∑ P ∈ monicIrredPolysOfNatDegree Fq d, dirichletEval χ P ^ (k / d) =
      ∑ P ∈ (monicIrredPolysOfNatDegree Fq d).filter (· ∈ monicIrredDivisors F),
        (d : ℂ) * heckePlaceValueAtPoly ξ P ^ (k / d) := by
    have hd_pos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hk
    have hkd_ne : k / d ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd hk (Nat.mem_divisors.mp hd).1) hd_pos).ne'
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_filter_add_sum_filter_not (monicIrredPolysOfNatDegree Fq d)
        (· ∈ monicIrredDivisors F)]
    have h1 : ∑ P ∈ (monicIrredPolysOfNatDegree Fq d).filter (· ∈ monicIrredDivisors F),
        (d : ℂ) * (heckePlaceValueAtPoly ξ P ^ (k / d) - dirichletEval χ P ^ (k / d)) =
        ∑ P ∈ (monicIrredPolysOfNatDegree Fq d).filter (· ∈ monicIrredDivisors F),
          (d : ℂ) * heckePlaceValueAtPoly ξ P ^ (k / d) := Finset.sum_congr rfl fun P hP ↦ by
      obtain ⟨_, hPi, hPF⟩ := (mem_monicIrredDivisors hF0).mp (Finset.mem_filter.mp hP).2
      have h0 : dirichletEval χ P = 0 := (dirichletEval_eq_zero_iff χ P).mpr fun hcop ↦
        hPi.not_isUnit (hcop.isUnit_of_dvd' dvd_rfl hPF)
      simp [h0, zero_pow hkd_ne]
    have h2 : ∑ P ∈ (monicIrredPolysOfNatDegree Fq d).filter (· ∉ monicIrredDivisors F),
        (d : ℂ) * (heckePlaceValueAtPoly ξ P ^ (k / d) - dirichletEval χ P ^ (k / d)) = 0 :=
      Finset.sum_eq_zero fun P hP ↦ by
        obtain ⟨hPm, hPi, _⟩ := (mem_monicIrredPolysOfNatDegree d).mp (Finset.mem_filter.mp hP).1
        have hndvd : ¬ P ∣ F := fun hPF ↦
          (Finset.mem_filter.mp hP).2 ((mem_monicIrredDivisors hF0).mpr ⟨hPm, hPi, hPF⟩)
        rw [heckePlaceValueAtPoly_of_irreducible ξ hPi,
          heckePlaceValue_adicOfIrreducible_of_not_dvd hF0 χ hPm hPi hndvd, sub_self, mul_zero]
    rw [h1, h2, add_zero]
  rw [Finset.sum_congr rfl fun d hd ↦ hdiff_d d hd]
  conv_lhs => rw [Finset.sum_sigma']
  rw [← Finset.sum_filter (p := fun P : Fq[X] ↦ P.natDegree ∣ k)]
  refine Finset.sum_bij (fun x _ ↦ x.2) ?_ ?_ ?_ ?_
  · rintro ⟨d, P⟩ hx
    have hmem := (Finset.mem_sigma.mp hx).2
    have hPm := (Finset.mem_filter.mp hmem).1
    have hPd := ((mem_monicIrredPolysOfNatDegree d).mp hPm).2.2
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hmem).2, hPd ▸ (Nat.mem_divisors.mp (Finset.mem_sigma.mp hx).1).1⟩
  · rintro ⟨d₁, P₁⟩ hx₁ ⟨d₂, P₂⟩ hx₂ (rfl : P₁ = P₂)
    have h1 := ((mem_monicIrredPolysOfNatDegree d₁).mp
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₁).2).1).2.2
    have h2 := ((mem_monicIrredPolysOfNatDegree d₂).mp
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₂).2).1).2.2
    have hd_eq : d₁ = d₂ := h1.symm.trans h2
    subst hd_eq; rfl
  · intro P hP
    obtain ⟨hPS, hPd⟩ := Finset.mem_filter.mp hP
    obtain ⟨hPm, hPi, _⟩ := (mem_monicIrredDivisors hF0).mp hPS
    exact ⟨⟨P.natDegree, P⟩, Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hPd, by omega⟩,
      Finset.mem_filter.mpr ⟨(mem_monicIrredPolysOfNatDegree _).mpr ⟨hPm, hPi, rfl⟩, hPS⟩⟩, rfl⟩
  · rintro ⟨d, P⟩ hx
    have hmem := (Finset.mem_sigma.mp hx).2
    have hPd : P.natDegree = d :=
      ((mem_monicIrredPolysOfNatDegree d).mp (Finset.mem_filter.mp hmem).1).2.2
    dsimp only; rw [hPd]

private lemma eq_of_mul_derivative_eq {A B : PowerSeries ℂ} (hA0 : PowerSeries.coeff 0 A = 1)
    (hB0 : PowerSeries.coeff 0 B = 1)
    (h : B * PowerSeries.derivative A = A * PowerSeries.derivative B) : A = B := by
  have hrec : ∀ n : ℕ, PowerSeries.coeff n A = PowerSeries.coeff n B := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => exact hA0.trans hB0.symm
      | succ m =>
        have hc := congrArg (PowerSeries.coeff m) h
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j ↦ PowerSeries.coeff i B * PowerSeries.coeff j (PowerSeries.derivative A)) m,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j ↦ PowerSeries.coeff i A * PowerSeries.coeff j (PowerSeries.derivative B)) m,
          Finset.sum_range_succ', Finset.sum_range_succ'] at hc
        simp only [Nat.sub_zero, hB0, hA0, one_mul] at hc
        have htail : (∑ x ∈ Finset.range m,
              PowerSeries.coeff (x + 1) B *
                PowerSeries.coeff (m - (x + 1)) (PowerSeries.derivative A)) =
            ∑ x ∈ Finset.range m,
              PowerSeries.coeff (x + 1) A *
                PowerSeries.coeff (m - (x + 1)) (PowerSeries.derivative B) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hxm := Finset.mem_range.mp hx
          rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, ih (x + 1) (by omega),
            ih (m - (x + 1) + 1) (by omega)]
        rw [htail, add_left_cancel_iff, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
          at hc
        exact mul_right_cancel₀ (Nat.cast_add_one_ne_zero m) hc
  ext n; exact hrec n

private lemma coe_finset_prod_polynomial {ι : Type*} (T : Finset ι) (g : ι → Polynomial ℂ) :
    (((∏ x ∈ T, g x : Polynomial ℂ) : PowerSeries ℂ)) = ∏ x ∈ T, (g x : PowerSeries ℂ) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, coe_mul, ih]

private lemma coeff_zero_sum_mk_zero (T : Multiset ℂ) :
    PowerSeries.coeff 0
      (T.map fun α ↦ PowerSeries.mk fun n ↦ if n = 0 then 0 else α ^ n).sum = 0 := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp only [Multiset.map_cons, Multiset.sum_cons, map_add,
      PowerSeries.coeff_mk, ↓reduceIte, zero_add, ih]

/-- Exact relation between `dirichletCharLPoly χ` and `heckeCompleteLPoly hK ξ_χ`
(`1 ≤ F.natDegree`, `χ ≠ 1`): they agree up to the local Euler factor at `∞` and those at prime
factors of `F`. -/
theorem dirichletCharLPoly_eq_heckeCompleteLPoly_mul {F : Fq[X]} (hF : 1 ≤ F.natDegree)
    {χ : DirichletChar ℂ F} (hχ : χ ≠ 1) :
    let hK := IsFunctionField.ratFunc Fq
    let hF0 : F ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
    let ξ := idelicHeckeCharOfDirichlet hF0 χ
    dirichletCharLPoly χ =
      heckeCompleteLPoly hK ξ *
        (1 - C (heckePlaceValue hK ξ (Place.infty Fq)) * X) *
        ∏ P ∈ monicIrredDivisors F, (1 - C (heckePlaceValueAtPoly ξ P) * X ^ P.natDegree) := by
  classical
  intro hK hF0 ξ
  have hξ := isIdelicHeckeChar_idelicHeckeCharOfDirichlet hF0 χ
  have hnot := not_isNormTwist_idelicHeckeCharOfDirichlet hF0 hχ
  let L_poly : PowerSeries ℂ := (dirichletCharLPoly χ : PowerSeries ℂ)
  let L_hec : PowerSeries ℂ := (heckeCompleteLPoly hK ξ : PowerSeries ℂ)
  let S_F := monicIrredDivisors F
  let E_fin : Polynomial ℂ := ∏ P ∈ S_F, (1 - C (heckePlaceValueAtPoly ξ P) * X ^ P.natDegree)
  let E_poly : Polynomial ℂ := (1 - C (heckePlaceValue hK ξ (Place.infty Fq)) * X) * E_fin
  let W_poly : PowerSeries ℂ :=
    PowerSeries.mk fun k ↦ if k = 0 then 0 else dirichletWeightedPrimeSum χ k
  let W_hec : PowerSeries ℂ :=
    PowerSeries.mk fun k ↦ if k = 0 then 0 else heckeWeightedPlaceSum hK ξ k
  have hLpoly_deriv : PowerSeries.X * PowerSeries.derivative L_poly = L_poly * W_poly := by
    rw [show L_poly = dirichletLSeries χ from coe_dirichletCharLPoly hF0 hχ]
    exact X_mul_derivative_dirichletLSeries χ
  have hLhec_deriv : PowerSeries.X * PowerSeries.derivative L_hec = L_hec * W_hec := by
    set S := (heckeCompleteLRecipPoly hK ξ).roots
    let Lprod : PowerSeries ℂ := (S.map fun α ↦ 1 - PowerSeries.C α * PowerSeries.X).prod
    have hL_eq : L_hec = Lprod := by
      dsimp [L_hec]; rw [heckeCompleteLPoly_eq_prod_roots hK isIntegrallyClosedIn_ratFunc hξ hnot]
      have hcoe (T : Multiset ℂ) :
          (((T.map fun α ↦ 1 - C α * X).prod : Polynomial ℂ) : PowerSeries ℂ) =
            (T.map fun α ↦ 1 - PowerSeries.C α * PowerSeries.X).prod := by
        induction T using Multiset.induction_on with
        | empty => simp
        | cons a t ih =>
          simp only [Multiset.map_cons, Multiset.prod_cons, coe_mul, ih]
          congr 1; simp [coe_sub, coe_mul, coe_C, coe_X]
      exact hcoe S
    let Rser : PowerSeries ℂ :=
      (S.map fun α ↦ PowerSeries.mk fun n ↦ if n = 0 then 0 else α ^ n).sum
    have hprod_deriv : PowerSeries.X * PowerSeries.derivative Lprod = -Lprod * Rser := by
      have hsingle (c : ℂ) :
          PowerSeries.X * PowerSeries.derivative (1 - PowerSeries.C c * PowerSeries.X) =
            -(1 - PowerSeries.C c * PowerSeries.X) *
              PowerSeries.mk (fun r ↦ if r = 0 then 0 else c ^ r) := by
        simpa using X_mul_derivative_one_sub_C_mul_X_pow c (d := 1) le_rfl
      have hgen (T : Multiset ℂ) :
          PowerSeries.X *
              PowerSeries.derivative (T.map fun c ↦ 1 - PowerSeries.C c * PowerSeries.X).prod =
            -(T.map fun c ↦ 1 - PowerSeries.C c * PowerSeries.X).prod *
              (T.map fun c ↦ PowerSeries.mk fun r ↦ if r = 0 then 0 else c ^ r).sum := by
        induction T using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          let pa : PowerSeries ℂ := 1 - PowerSeries.C a * PowerSeries.X
          let ps : PowerSeries ℂ := (s.map fun c ↦ 1 - PowerSeries.C c * PowerSeries.X).prod
          simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
          change PowerSeries.X * PowerSeries.derivative (pa * ps) =
            -(pa * ps) * ((PowerSeries.mk fun r ↦ if r = 0 then 0 else a ^ r) + _)
          rw [Derivation.leibniz, smul_eq_mul]
          calc PowerSeries.X * (pa * PowerSeries.derivative ps + ps * PowerSeries.derivative pa)
              = (PowerSeries.X * PowerSeries.derivative pa) * ps +
                  pa * (PowerSeries.X * PowerSeries.derivative ps) := by ring
            _ = _ := by rw [hsingle a, ih]; dsimp only [pa, ps]; ring
      exact hgen S
    have hW_eq : W_hec = -Rser := by
      ext k; rcases k with _ | m
      · dsimp only [W_hec, Rser]
        rw [PowerSeries.coeff_mk, ite_eq_left rfl, map_neg, coeff_zero_sum_mk_zero, neg_zero]
      · have hRcoeff (T : Multiset ℂ) :
            PowerSeries.coeff (m + 1)
                (T.map fun α ↦ PowerSeries.mk fun n ↦ if n = 0 then 0 else α ^ n).sum =
              (T.map (· ^ (m + 1))).sum := by
          induction T using Multiset.induction_on with
          | empty => simp
          | cons a t ih => simp only [Multiset.map_cons, Multiset.sum_cons, map_add,
              PowerSeries.coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, ih]
        simp only [W_hec, Rser, PowerSeries.coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte, map_neg, hRcoeff S]
        exact heckeWeightedPlaceSum_eq_neg_sum_roots hK isIntegrallyClosedIn_ratFunc hξ hnot
          (Nat.succ_pos m)
    rw [hL_eq, hprod_deriv, hW_eq]; ring
  let F_ser (T : Finset Fq[X]) : PowerSeries ℂ :=
    ∏ P ∈ T, (1 - PowerSeries.C (heckePlaceValueAtPoly ξ P) * PowerSeries.X ^ P.natDegree)
  let W_T (T : Finset Fq[X]) : PowerSeries ℂ :=
    ∑ P ∈ T, PowerSeries.mk fun k ↦ if k = 0 ∨ ¬ P.natDegree ∣ k then 0 else
      (P.natDegree : ℂ) * heckePlaceValueAtPoly ξ P ^ (k / P.natDegree)
  have hF_deriv : ∀ T : Finset Fq[X], T ⊆ S_F →
      PowerSeries.X * PowerSeries.derivative (F_ser T) = -F_ser T * W_T T := fun T hT ↦ by
    induction T using Finset.induction_on with
    | empty => simp [F_ser, W_T]
    | @insert P s hPs ih =>
      have hP_deg : 1 ≤ P.natDegree :=
        ((mem_monicIrredDivisors hF0).mp (hT (Finset.mem_insert_self P s))).2.1.natDegree_pos
      have hs_sub : s ⊆ S_F := fun x hx ↦ hT (Finset.mem_insert_of_mem hx)
      dsimp only [F_ser, W_T]
      rw [Finset.prod_insert hPs, Finset.sum_insert hPs, Derivation.leibniz, smul_eq_mul]
      calc PowerSeries.X * ((1 - PowerSeries.C _ * PowerSeries.X ^ P.natDegree) * _ + _ * _)
          = (PowerSeries.X *
              PowerSeries.derivative (1 - PowerSeries.C (heckePlaceValueAtPoly ξ P) *
                PowerSeries.X ^ P.natDegree)) * F_ser s +
              (1 - PowerSeries.C (heckePlaceValueAtPoly ξ P) * PowerSeries.X ^ P.natDegree) *
                (PowerSeries.X * PowerSeries.derivative (F_ser s)) := by ring
        _ = _ := by
          rw [X_mul_derivative_one_sub_C_mul_X_pow _ hP_deg, ih hs_sub]
          dsimp only [F_ser, W_T]; ring
  have hE_eq : (E_poly : PowerSeries ℂ) =
      (1 - PowerSeries.C (heckePlaceValue hK ξ (Place.infty Fq)) * PowerSeries.X) * F_ser S_F := by
    dsimp [E_poly, E_fin, F_ser]
    rw [coe_mul, coe_finset_prod_polynomial]
    congr 1
    · simp [coe_sub, coe_mul, coe_C, coe_X]
    · exact Finset.prod_congr rfl fun P _ ↦ by simp [coe_sub, coe_mul, coe_C, coe_X, coe_pow]
  have hWE_eq : PowerSeries.mk (fun k ↦ if k = 0 then 0 else
      heckePlaceValue hK ξ (Place.infty Fq) ^ k) + W_T S_F = W_hec - W_poly := by
    ext k; rcases k with _ | m
    · simp [W_T, W_hec, W_poly]
    · simp only [map_add, map_sub, map_sum, PowerSeries.coeff_mk, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte, false_or, W_T, W_hec, W_poly]
      have hsum_k := heckeWeightedPlaceSum_sub_dirichletWeightedPrimeSum hF χ (Nat.succ_pos m)
      dsimp only at hsum_k
      rw [hsum_k]; congr 1; refine Finset.sum_congr rfl fun P _ ↦ ?_
      split_ifs <;> rfl
  have hE_deriv : PowerSeries.X * PowerSeries.derivative (E_poly : PowerSeries ℂ) =
      -(E_poly : PowerSeries ℂ) * (W_hec - W_poly) := by
    rw [hE_eq]
    let pinf : PowerSeries ℂ :=
      1 - PowerSeries.C (heckePlaceValue hK ξ (Place.infty Fq)) * PowerSeries.X
    change PowerSeries.X * PowerSeries.derivative (pinf * F_ser S_F) =
      -(pinf * F_ser S_F) * (W_hec - W_poly)
    rw [Derivation.leibniz, smul_eq_mul]
    calc PowerSeries.X * (pinf * PowerSeries.derivative (F_ser S_F) +
            F_ser S_F * PowerSeries.derivative pinf)
        = (PowerSeries.X * PowerSeries.derivative pinf) * F_ser S_F +
            pinf * (PowerSeries.X * PowerSeries.derivative (F_ser S_F)) := by ring
      _ = -(pinf * F_ser S_F) *
            ((PowerSeries.mk fun k ↦ if k = 0 ∨ ¬ (1 : ℕ) ∣ k then 0 else
              (1 : ℂ) * heckePlaceValue hK ξ (Place.infty Fq) ^ (k / 1)) + W_T S_F) := by
          have h1 := X_mul_derivative_one_sub_C_mul_X_pow (heckePlaceValue hK ξ (Place.infty Fq))
            (d := 1) le_rfl
          rw [pow_one] at h1
          dsimp only [pinf]
          rw [h1, hF_deriv S_F (Finset.Subset.refl S_F), Nat.cast_one]; ring
      _ = _ := by
          congr 2; rw [← hWE_eq]; congr 1; ext k; cases k <;> simp
  have hLE_deriv : PowerSeries.X * PowerSeries.derivative (L_hec * (E_poly : PowerSeries ℂ)) =
      (L_hec * (E_poly : PowerSeries ℂ)) * W_poly := by
    rw [Derivation.leibniz, smul_eq_mul]
    calc PowerSeries.X * (L_hec * PowerSeries.derivative (E_poly : PowerSeries ℂ) +
            (E_poly : PowerSeries ℂ) * PowerSeries.derivative L_hec)
        = (PowerSeries.X * PowerSeries.derivative L_hec) * (E_poly : PowerSeries ℂ) +
            L_hec * (PowerSeries.X * PowerSeries.derivative (E_poly : PowerSeries ℂ)) := by ring
      _ = (L_hec * W_hec) * (E_poly : PowerSeries ℂ) +
            L_hec * (-(E_poly : PowerSeries ℂ) * (W_hec - W_poly)) := by rw [hLhec_deriv, hE_deriv]
      _ = (L_hec * (E_poly : PowerSeries ℂ)) * W_poly := by ring
  have hmul_deriv : (L_hec * (E_poly : PowerSeries ℂ)) * PowerSeries.derivative L_poly =
      L_poly * PowerSeries.derivative (L_hec * (E_poly : PowerSeries ℂ)) := by
    refine mul_left_cancel₀ PowerSeries.X_ne_zero ?_
    calc PowerSeries.X * ((L_hec * (E_poly : PowerSeries ℂ)) * PowerSeries.derivative L_poly)
        = (L_hec * (E_poly : PowerSeries ℂ)) *
            (PowerSeries.X * PowerSeries.derivative L_poly) := by ring
      _ = (L_hec * (E_poly : PowerSeries ℂ)) * (L_poly * W_poly) := by rw [hLpoly_deriv]
      _ = L_poly * ((L_hec * (E_poly : PowerSeries ℂ)) * W_poly) := by ring
      _ = L_poly * (PowerSeries.X * PowerSeries.derivative
            (L_hec * (E_poly : PowerSeries ℂ))) := by rw [← hLE_deriv]
      _ = PowerSeries.X * (L_poly * PowerSeries.derivative
            (L_hec * (E_poly : PowerSeries ℂ))) := by ring
  have hL0 : PowerSeries.coeff 0 L_poly = 1 := by rw [coeff_coe, coeff_zero_dirichletCharLPoly hF χ]
  have hLE0 : PowerSeries.coeff 0 (L_hec * (E_poly : PowerSeries ℂ)) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coe, coeff_coe,
      coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero,
      heckeCompleteLPoly_eq_prod_roots hK isIntegrallyClosedIn_ratFunc hξ hnot, eval_multiset_prod]
    have h1 : ((heckeCompleteLRecipPoly hK ξ).roots.map fun α ↦ 1 - C α * X).map (eval 0) =
        (heckeCompleteLRecipPoly hK ξ).roots.map fun _ ↦ (1 : ℂ) := by
      rw [Multiset.map_map]; exact Multiset.map_congr rfl fun _ _ ↦ by simp
    rw [h1, Multiset.map_const', Multiset.prod_replicate, one_pow, one_mul]
    simp only [E_poly, E_fin, eval_mul, eval_sub, eval_one, eval_C, eval_X, mul_zero, sub_zero,
      one_mul, eval_prod]
    exact Finset.prod_eq_one fun P hP ↦ by
      have hPi := ((mem_monicIrredDivisors hF0).mp hP).2.1
      simp [hPi.natDegree_pos.ne']
  have hser := eq_of_mul_derivative_eq hL0 hLE0 hmul_deriv
  have hser' : (dirichletCharLPoly χ : PowerSeries ℂ) =
      ((heckeCompleteLPoly hK ξ * E_poly : Polynomial ℂ) : PowerSeries ℂ) := by
    simpa [L_poly, L_hec, coe_mul] using hser
  have hpoly : dirichletCharLPoly χ = heckeCompleteLPoly hK ξ * E_poly :=
    Polynomial.coe_injective ℂ hser'
  simpa [E_poly, E_fin, S_F, mul_assoc] using hpoly

/-- **Weil Riemann Hypothesis for polynomial Dirichlet $L$-functions**: every reciprocal root `α`
of `dirichletCharLPoly χ` satisfies `‖α‖ = 1` or `‖α‖ = √q`. -/
theorem norm_root_dirichletLRecipPoly_eq_one_or_sqrt {F : Fq[X]} (hF : 1 ≤ F.natDegree)
    {χ : DirichletChar ℂ F} (hχ : χ ≠ 1) {α : ℂ}
    (hα : α ∈ (dirichletLRecipPoly χ).roots) :
    ‖α‖ = 1 ∨ ‖α‖ = Real.sqrt (Nat.card Fq) := by
  let hK := IsFunctionField.ratFunc Fq
  let hF0 : F ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  let ξ := idelicHeckeCharOfDirichlet hF0 χ
  have hξ := isIdelicHeckeChar_idelicHeckeCharOfDirichlet hF0 χ
  have hnot := not_isNormTwist_idelicHeckeCharOfDirichlet hF0 hχ
  have hR_eval : (dirichletLRecipPoly χ).eval α = 0 :=
    (mem_roots (monic_and_natDegree_dirichletLRecipPoly hF χ).1.ne_zero).mp hα
  have hα0 : α ≠ 0 := fun h0 ↦ by
    rw [h0, ← coeff_zero_eq_eval_zero] at hR_eval
    rw [dirichletLRecipPoly_def, coeff_zero_reverse, leadingCoeff_eq_zero] at hR_eval
    exact dirichletCharLPoly_ne_zero hF χ hR_eval
  have hL_eval : (dirichletCharLPoly χ).eval α⁻¹ = 0 := by
    have h := eval_reverse_eq_pow_mul_eval_inv_complex (dirichletCharLPoly χ) hα0
    change (dirichletLRecipPoly χ).eval α = _ at h
    rw [hR_eval] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hα0)
  rw [dirichletCharLPoly_eq_heckeCompleteLPoly_mul hF hχ, eval_mul, eval_mul, mul_eq_zero,
    mul_eq_zero] at hL_eval
  rcases hL_eval with (hhec | hinf) | hfin
  · have hrev0 : (heckeCompleteLRecipPoly hK ξ).eval α = 0 := by
      rw [heckeCompleteLRecipPoly_def, eval_reverse_eq_pow_mul_eval_inv_complex _ hα0, hhec,
        mul_zero]
    have hmem : α ∈ (heckeCompleteLRecipPoly hK ξ).roots :=
      (mem_roots (heckeCompleteLRecipPoly_monic_and_degree hK
        isIntegrallyClosedIn_ratFunc hξ hnot).1.ne_zero).mpr hrev0
    exact Or.inr
      (norm_root_heckeCompleteLRecipPoly_eq_sqrt hK isIntegrallyClosedIn_ratFunc hξ hnot hmem)
  · left
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, sub_eq_zero] at hinf
    rw [heckePlaceValue_infty_idelicHeckeCharOfDirichlet] at hinf
    by_cases htriv : IsTrivialOnConstants χ
    · rw [ite_eq_left htriv, one_mul] at hinf
      have hnorm := congrArg norm hinf.symm
      rw [norm_one, norm_inv] at hnorm; exact inv_eq_one.mp hnorm
    · rw [ite_eq_right htriv, zero_mul] at hinf; exact absurd hinf.symm zero_ne_one
  · left
    rw [eval_prod, Finset.prod_eq_zero_iff] at hfin
    obtain ⟨P, hPS, hP0⟩ := hfin
    obtain ⟨_, hPi, _⟩ := (mem_monicIrredDivisors hF0).mp hPS
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X, sub_eq_zero] at hP0
    rw [heckePlaceValueAtPoly_of_irreducible _ hPi] at hP0
    have hnorm := congrArg norm hP0.symm
    rw [norm_mul, norm_pow, norm_one] at hnorm
    have hc1 : ‖heckePlaceValue hK ξ (Place.adicOfIrreducible hPi)‖ = 1 := by
      by_contra hlt
      have hc0 : heckePlaceValue hK ξ (Place.adicOfIrreducible hPi) = 0 := by
        rw [heckePlaceValue_def] at hlt ⊢; split_ifs at hlt ⊢ <;> simp_all
      change ‖heckePlaceValue hK ξ (Place.adicOfIrreducible hPi)‖ * ‖α⁻¹‖ ^ P.natDegree = 1
        at hnorm
      rw [hc0, norm_zero, zero_mul] at hnorm; exact zero_ne_one hnorm
    change ‖heckePlaceValue hK ξ (Place.adicOfIrreducible hPi)‖ * ‖α⁻¹‖ ^ P.natDegree = 1 at hnorm
    rw [hc1, one_mul, norm_inv] at hnorm
    have hα_inv : ‖α‖⁻¹ = 1 :=
      (pow_eq_one_iff_of_nonneg (inv_nonneg.mpr (norm_nonneg α)) hPi.natDegree_pos.ne').mp hnorm
    exact inv_eq_one.mp hα_inv

/-- **Weil Riemann Hypothesis (analytic form)**: every zero `s ∈ ℂ` of `dirichletL χ s`
(`1 ≤ F.natDegree`, `χ ≠ 1`) satisfies `s.re = 0` or `s.re = 1 / 2`. -/
theorem re_eq_zero_or_half_of_dirichletL_eq_zero {F : Fq[X]} (hF : 1 ≤ F.natDegree)
    {χ : DirichletChar ℂ F} (hχ : χ ≠ 1) {s : ℂ} (hs : dirichletL χ s = 0) :
    s.re = 0 ∨ s.re = 1 / 2 := by
  have hF0 : F ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  rw [dirichletL_eq_eval hF0 hχ, dirichletCharLPoly_eq_prod_roots hF χ, eval_multiset_prod,
    Multiset.prod_eq_zero_iff] at hs
  obtain ⟨p, hp, hp0⟩ := Multiset.mem_map.mp hs
  obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hp
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, sub_eq_zero] at hp0
  have hnorm1 : ‖α * (Nat.card Fq : ℂ) ^ (-s)‖ = 1 := by rw [← hp0, norm_one]
  have hq_pos : (0 : ℝ) < (Nat.card Fq : ℝ) := by exact_mod_cast Nat.card_pos (α := Fq)
  have hq_gt1 : (1 : ℝ) < (Nat.card Fq : ℝ) := by exact_mod_cast Finite.one_lt_card (α := Fq)
  rw [norm_mul, show (Nat.card Fq : ℂ) = ((Nat.card Fq : ℝ) : ℂ) from rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos hq_pos, Complex.neg_re] at hnorm1
  rcases norm_root_dirichletLRecipPoly_eq_one_or_sqrt hF hχ hα with h1 | hsq
  · left
    rw [h1, one_mul] at hnorm1
    have hlog := congrArg Real.log hnorm1
    rw [Real.log_rpow hq_pos, Real.log_one, mul_eq_zero] at hlog
    linarith [hlog.resolve_right (Real.log_pos hq_gt1).ne']
  · right
    rw [hsq, Real.sqrt_eq_rpow, ← Real.rpow_add hq_pos] at hnorm1
    have hlog := congrArg Real.log hnorm1
    rw [Real.log_rpow hq_pos, Real.log_one, mul_eq_zero] at hlog
    linarith [hlog.resolve_right (Real.log_pos hq_gt1).ne']

/-- Nonvanishing of `dirichletL χ s` for `1 / 2 < s.re` (`1 ≤ F.natDegree`, `χ ≠ 1`), in
particular `dirichletL χ 1 ≠ 0`. -/
theorem dirichletL_ne_zero_of_re_gt_half {F : Fq[X]} (hF : 1 ≤ F.natDegree)
    {χ : DirichletChar ℂ F} (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    dirichletL χ s ≠ 0 := fun h0 ↦ by
  rcases re_eq_zero_or_half_of_dirichletL_eq_zero hF hχ h0 with h | h <;> linarith

theorem dirichletWeightedPrimeSum_eq_neg_sum_roots {F : Fq[X]} (hF : 1 ≤ F.natDegree)
    {χ : DirichletChar ℂ F} (hχ : χ ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    dirichletWeightedPrimeSum χ k =
      -(((dirichletLRecipPoly χ).roots.map (· ^ k)).sum) := by
  have hF0 : F ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  set S := (dirichletLRecipPoly χ).roots
  let Lser : PowerSeries ℂ := dirichletLSeries χ
  let Wser : PowerSeries ℂ :=
    PowerSeries.mk fun n ↦ if n = 0 then 0 else dirichletWeightedPrimeSum χ n
  let Lprod : PowerSeries ℂ := (S.map fun α ↦ 1 - PowerSeries.C α * PowerSeries.X).prod
  have hL_eq : Lser = Lprod := by
    dsimp only [Lser]
    rw [← coe_dirichletCharLPoly hF0 hχ, dirichletCharLPoly_eq_prod_roots hF χ]
    have hcoe (T : Multiset ℂ) :
        (((T.map fun α ↦ 1 - C α * X).prod : Polynomial ℂ) : PowerSeries ℂ) =
          (T.map fun α ↦ 1 - PowerSeries.C α * PowerSeries.X).prod := by
      induction T using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, coe_mul, ih]
        congr 1; simp [coe_sub, coe_mul, coe_C, coe_X]
    exact hcoe S
  let Rser : PowerSeries ℂ :=
    (S.map fun α ↦ PowerSeries.mk fun n ↦ if n = 0 then 0 else α ^ n).sum
  have hprod_deriv : PowerSeries.X * PowerSeries.derivative Lprod = -Lprod * Rser := by
    have hsingle (c : ℂ) :
        PowerSeries.X * PowerSeries.derivative (1 - PowerSeries.C c * PowerSeries.X) =
          -(1 - PowerSeries.C c * PowerSeries.X) *
            PowerSeries.mk (fun r ↦ if r = 0 then 0 else c ^ r) := by
      simpa using X_mul_derivative_one_sub_C_mul_X_pow c (d := 1) le_rfl
    have hgen (T : Multiset ℂ) :
        PowerSeries.X *
            PowerSeries.derivative (T.map fun c ↦ 1 - PowerSeries.C c * PowerSeries.X).prod =
          -(T.map fun c ↦ 1 - PowerSeries.C c * PowerSeries.X).prod *
            (T.map fun c ↦ PowerSeries.mk fun r ↦ if r = 0 then 0 else c ^ r).sum := by
      induction T using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        let pa : PowerSeries ℂ := 1 - PowerSeries.C a * PowerSeries.X
        let ps : PowerSeries ℂ := (s.map fun c ↦ 1 - PowerSeries.C c * PowerSeries.X).prod
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
        change PowerSeries.X * PowerSeries.derivative (pa * ps) =
          -(pa * ps) * ((PowerSeries.mk fun r ↦ if r = 0 then 0 else a ^ r) + _)
        rw [Derivation.leibniz, smul_eq_mul]
        calc PowerSeries.X * (pa * PowerSeries.derivative ps + ps * PowerSeries.derivative pa)
            = (PowerSeries.X * PowerSeries.derivative pa) * ps +
                pa * (PowerSeries.X * PowerSeries.derivative ps) := by ring
          _ = _ := by rw [hsingle a, ih]; dsimp only [pa, ps]; ring
    exact hgen S
  have hLprod_ne : Lprod ≠ 0 := fun h0 ↦ by
    have hc0 : PowerSeries.coeff 0 Lprod = 1 := by rw [← hL_eq]; simp [Lser]
    rw [h0, map_zero] at hc0; exact zero_ne_one hc0
  have hW_eq : Wser = -Rser := mul_left_cancel₀ hLprod_ne (by
    dsimp only [Lser] at hL_eq
    rw [← hL_eq, ← X_mul_derivative_dirichletLSeries χ, hL_eq, hprod_deriv]; ring)
  have hk_ne : k ≠ 0 := by omega
  have hRcoeff (T : Multiset ℂ) :
      PowerSeries.coeff k (T.map fun α ↦ PowerSeries.mk fun n ↦ if n = 0 then 0 else α ^ n).sum =
        (T.map (· ^ k)).sum := by
    induction T using Multiset.induction_on with
    | empty => simp
    | cons a t ih => simp only [Multiset.map_cons, Multiset.sum_cons, map_add, PowerSeries.coeff_mk,
        ite_eq_right hk_ne, ih]
  simpa only [Wser, Rser, PowerSeries.coeff_mk, ite_eq_right hk_ne, map_neg, hRcoeff S] using
    congrArg (PowerSeries.coeff k) hW_eq

theorem norm_dirichletWeightedPrimeSum_le {F : Fq[X]} (hF : 1 ≤ F.natDegree)
    {χ : DirichletChar ℂ F} (hχ : χ ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    ‖dirichletWeightedPrimeSum χ k‖ ≤
      ((F.natDegree : ℝ) - 1) * (Nat.card Fq : ℝ) ^ ((k : ℝ) / 2) := by
  rw [dirichletWeightedPrimeSum_eq_neg_sum_roots hF hχ hk, norm_neg]
  set S := (dirichletLRecipPoly χ).roots
  have hq_pos : (0 : ℝ) < (Nat.card Fq : ℝ) := by exact_mod_cast Nat.card_pos (α := Fq)
  have hq_ge1 : (1 : ℝ) ≤ (Nat.card Fq : ℝ) := by exact_mod_cast Nat.card_pos (α := Fq)
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (Nat.card Fq) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hq_ge1
  have hpow_sqrt : (Real.sqrt (Nat.card Fq)) ^ k = (Nat.card Fq : ℝ) ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; congr 1; ring
  have htri : ‖(S.map (· ^ k)).sum‖ ≤ ((S.map (· ^ k)).map norm).sum := norm_multiset_sum_le _
  have hle :
      ((S.map (· ^ k)).map norm).sum ≤ (S.card : ℝ) * (Nat.card Fq : ℝ) ^ ((k : ℝ) / 2) := by
    rw [← Multiset.card_map (· ^ k) S]
    refine multiset_sum_norm_le_bound _ _ fun x hx ↦ ?_
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hx
    rw [norm_pow, ← hpow_sqrt]
    rcases norm_root_dirichletLRecipPoly_eq_one_or_sqrt hF hχ hα with h1 | hsq
    · exact pow_le_pow_left₀ (norm_nonneg _) (h1.le.trans hsqrt_ge1) k
    · rw [hsq]
  have hcard : (S.card : ℝ) ≤ (F.natDegree : ℝ) - 1 := by
    rw [(monic_and_natDegree_dirichletLRecipPoly hF χ).2.2]
    have hdeg : (dirichletCharLPoly χ).natDegree ≤ F.natDegree - 1 :=
      natDegree_dirichletCharLPoly_le hF χ
    have : ((dirichletCharLPoly χ).natDegree : ℝ) ≤ ((F.natDegree - 1 : ℕ) : ℝ) := by
      exact_mod_cast hdeg
    rwa [Nat.cast_sub hF, Nat.cast_one] at this
  exact htri.trans (hle.trans (mul_le_mul_of_nonneg_right hcard (by positivity)))

private lemma sum_properDivisors_mul_piPoly_le (k : ℕ) :
    ∑ d ∈ k.properDivisors, (d : ℝ) * (piPoly Fq d : ℝ) ≤
      zetaPolyAtTwo Fq * (Nat.card Fq : ℝ) ^ ((k : ℝ) / 2) := by
  have hq2 : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := by exact_mod_cast Finite.one_lt_card (α := Fq)
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq0 : 0 < q := by linarith
  have hzeta_nn : 0 ≤ zetaPolyAtTwo Fq := by
    rw [zetaPolyAtTwo_eq_div]; exact div_nonneg hq0.le (by linarith)
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [Nat.properDivisors_zero, Finset.sum_empty, CharP.cast_eq_zero, zero_div, Real.rpow_zero,
      mul_one]
    exact hzeta_nn
  let M := k / 2
  have hsub : k.properDivisors ⊆ Finset.Icc 1 M := fun d hd ↦ by
    obtain ⟨m, hm1, hk_eq⟩ := (Nat.mem_properDivisors_iff_exists hk0).mp hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 ↦ hk0 (by simp [hk_eq, h0]),
      (Nat.le_div_iff_mul_le (by norm_num)).mpr (by rw [hk_eq]; nlinarith)⟩
  have h1 : ∑ d ∈ k.properDivisors, (d : ℝ) * (piPoly Fq d : ℝ) ≤
      ∑ d ∈ Finset.Icc 1 M, q ^ d := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      (Finset.sum_le_sum fun d hd ↦ ?_)
    have hnat := nat_mul_piPoly_le (F := Fq) (Finset.mem_Icc.mp hd).1
    dsimp only [q]; exact_mod_cast hnat
  have hgeom : ∑ d ∈ Finset.Icc 1 M, q ^ d ≤ (q / (q - 1)) * q ^ M := by
    have hIcc : insert 0 (Finset.Icc 1 M) = Finset.range (M + 1) := by
      ext d; simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_range]; omega
    have hs := Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 M) (f := fun d ↦ q ^ d)
    rw [hIcc, pow_zero] at hs
    rw [show ∑ d ∈ Finset.Icc 1 M, q ^ d = (∑ d ∈ Finset.range (M + 1), q ^ d) - 1 by linarith,
      geom_sum_eq (by linarith : q ≠ 1), show q / (q - 1) * q ^ M = q ^ (M + 1) / (q - 1) by
        rw [pow_succ']; ring]
    have hsub1 : 0 < q - 1 := by linarith
    rw [show (q ^ (M + 1) - 1) / (q - 1) - 1 = (q ^ (M + 1) - 1 - (q - 1)) / (q - 1) by
      field_simp [hsub1.ne']]
    exact div_le_div_of_nonneg_right (by linarith) hsub1.le
  have hqM : q ^ M ≤ q ^ ((k : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    have h2M : (2 : ℝ) * (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.mul_div_le k 2
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hzeta : q / (q - 1) ≤ zetaPolyAtTwo Fq := by rw [zetaPolyAtTwo_eq_div]
  exact h1.trans (hgeom.trans (mul_le_mul hzeta hqM (by positivity) hzeta_nn))

/-- **Sharp prime polynomial character sum bound** over `Fq[X]`:
$$\left\|\sum_{\substack{P\text{ monic irred} \\ \deg P = k}} \chi(P)\right\| \le
  \left(\deg F - 1 + \zeta_{\mathbb{F}_q[X]}(2)\right) \frac{q^{k/2}}{k}.$$ -/
theorem norm_sum_monicIrredPolysOfNatDegree_dirichletEval_le_sharp {F : Fq[X]}
    (hF : 1 ≤ F.natDegree) {χ : DirichletChar ℂ F} (hχ : χ ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    ‖∑ P ∈ monicIrredPolysOfNatDegree Fq k, dirichletEval χ P‖ ≤
      ((F.natDegree : ℝ) - 1 + zetaPolyAtTwo Fq) *
        ((Nat.card Fq : ℝ) ^ ((k : ℝ) / 2) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_ne : k ≠ 0 := by omega
  have hk_mem : k ∈ k.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hk_ne⟩
  have hsplit : (k : ℂ) * ∑ P ∈ monicIrredPolysOfNatDegree Fq k, dirichletEval χ P =
      dirichletWeightedPrimeSum χ k -
        ∑ d ∈ k.properDivisors, (d : ℂ) *
          ∑ P ∈ monicIrredPolysOfNatDegree Fq d, dirichletEval χ P ^ (k / d) := by
    have herase : k.divisors.erase k = k.properDivisors := by
      ext d; rw [Finset.mem_erase, Nat.mem_divisors, Nat.mem_properDivisors]
      exact ⟨fun ⟨hne, hd, _⟩ ↦ ⟨hd, lt_of_le_of_ne (Nat.le_of_dvd hk hd) hne⟩,
        fun ⟨hd, hlt⟩ ↦ ⟨hlt.ne, hd, hk_ne⟩⟩
    rw [dirichletWeightedPrimeSum, ← Finset.add_sum_erase _ _ hk_mem, Nat.div_self hk, herase]
    simp only [pow_one]; ring
  have htail : ‖∑ d ∈ k.properDivisors, (d : ℂ) *
        ∑ P ∈ monicIrredPolysOfNatDegree Fq d, dirichletEval χ P ^ (k / d)‖ ≤
      zetaPolyAtTwo Fq * (Nat.card Fq : ℝ) ^ ((k : ℝ) / 2) := by
    have hF0 : F ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun d _ ↦ ?_).trans
      (sum_properDivisors_mul_piPoly_le (Fq := Fq) k))
    rw [norm_mul, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine (norm_sum_le _ _).trans ?_
    calc ∑ P ∈ monicIrredPolysOfNatDegree Fq d, ‖dirichletEval χ P ^ (k / d)‖
        ≤ ∑ _ ∈ monicIrredPolysOfNatDegree Fq d, (1 : ℝ) := Finset.sum_le_sum fun P _ ↦ by
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_dirichletEval_le_one hF0 χ P)
      _ = (piPoly Fq d : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← piPoly_def]
  have hmul_norm : (k : ℝ) *
      ‖∑ P ∈ monicIrredPolysOfNatDegree Fq k, dirichletEval χ P‖ ≤
      ((F.natDegree : ℝ) - 1 + zetaPolyAtTwo Fq) * (Nat.card Fq : ℝ) ^ ((k : ℝ) / 2) := by
    nth_rw 1 [← Complex.norm_natCast k]
    rw [← norm_mul, hsplit]
    calc ‖dirichletWeightedPrimeSum χ k - _‖
        ≤ ‖dirichletWeightedPrimeSum χ k‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ ((F.natDegree : ℝ) - 1) * (Nat.card Fq : ℝ) ^ ((k : ℝ) / 2) +
            zetaPolyAtTwo Fq * (Nat.card Fq : ℝ) ^ ((k : ℝ) / 2) :=
          add_le_add (norm_dirichletWeightedPrimeSum_le hF hχ hk) htail
      _ = _ := by ring
  rw [← mul_div_assoc, le_div_iff₀ hk_pos, mul_comm]; exact hmul_norm

/-- **Explicit prime polynomial character sum bound**:
$\left\|\sum_{\deg P = k} \chi(P)\right\| \le (\deg F + 1) \frac{q^{k/2}}{k}$. -/
theorem norm_sum_monicIrredPolysOfNatDegree_dirichletEval_le {F : Fq[X]}
    (hF : 1 ≤ F.natDegree) {χ : DirichletChar ℂ F} (hχ : χ ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    ‖∑ P ∈ monicIrredPolysOfNatDegree Fq k, dirichletEval χ P‖ ≤
      ((F.natDegree : ℝ) + 1) * ((Nat.card Fq : ℝ) ^ ((k : ℝ) / 2) / (k : ℝ)) := by
  have hz := zetaPolyAtTwo_le_two Fq
  have hq : (0 : ℝ) ≤ (Nat.card Fq : ℝ) ^ ((k : ℝ) / 2) / (k : ℝ) := by positivity
  exact (norm_sum_monicIrredPolysOfNatDegree_dirichletEval_le_sharp hF hχ hk).trans
    (mul_le_mul_of_nonneg_right (by linarith) hq)

/-- **Two-times-degree prime polynomial character sum bound**:
$\left\|\sum_{\deg P = k} \chi(P)\right\| \le 2\, \deg F\, \frac{q^{k/2}}{k}$. -/
theorem norm_sum_monicIrredPolysOfNatDegree_dirichletEval_le_two_mul {F : Fq[X]}
    (hF : 1 ≤ F.natDegree) {χ : DirichletChar ℂ F} (hχ : χ ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    ‖∑ P ∈ monicIrredPolysOfNatDegree Fq k, dirichletEval χ P‖ ≤
      2 * (F.natDegree : ℝ) * ((Nat.card Fq : ℝ) ^ ((k : ℝ) / 2) / (k : ℝ)) := by
  have hF1 : (1 : ℝ) ≤ (F.natDegree : ℝ) := by exact_mod_cast hF
  have hq : (0 : ℝ) ≤ (Nat.card Fq : ℝ) ^ ((k : ℝ) / 2) / (k : ℝ) := by positivity
  exact (norm_sum_monicIrredPolysOfNatDegree_dirichletEval_le hF hχ hk).trans
    (mul_le_mul_of_nonneg_right (by linarith) hq)

/-- Degree-`1` prime polynomial character sum bound:
$\left\|\sum_{a \in \mathbb{F}_q} \chi(X + a)\right\| \le (\deg F - 1)\sqrt{q}$. -/
theorem norm_sum_monicIrredPolysOfNatDegree_one_dirichletEval_le {F : Fq[X]}
    (hF : 1 ≤ F.natDegree) {χ : DirichletChar ℂ F} (hχ : χ ≠ 1) :
    ‖∑ P ∈ monicIrredPolysOfNatDegree Fq 1, dirichletEval χ P‖ ≤
      ((F.natDegree : ℝ) - 1) * Real.sqrt (Nat.card Fq) := by
  have h := norm_dirichletWeightedPrimeSum_le hF hχ (k := 1) le_rfl
  simpa [dirichletWeightedPrimeSum, Real.sqrt_eq_rpow] using h

/-- **General Weil Riemann Hypothesis reciprocal-root factorization for Dirichlet
$L$-polynomials**: for any $F \in \mathbb{F}_q[X]$ of degree $\ge 1$ and any nontrivial
Dirichlet character $\chi \ne 1$ modulo $F$, there exists a multiset $R$ of at most $\deg F - 1$
nonzero complex numbers with $\|\alpha\| \le \sqrt{q}$ such that
$$\mathcal{L}(u, \chi) = \prod_{\alpha \in R} (1 - \alpha u).$$ -/
theorem exists_reciprocalRoots_dirichletCharLPoly {F : Fq[X]} (hF : 1 ≤ F.natDegree)
    {χ : DirichletChar ℂ F} (hχ : χ ≠ 1) :
    ∃ R : Multiset ℂ, R.card ≤ F.natDegree - 1 ∧
      (∀ α ∈ R, α ≠ 0 ∧ ‖α‖ ≤ Real.sqrt (Nat.card Fq)) ∧
      dirichletCharLPoly χ = (R.map fun α ↦ 1 - C α * X).prod := by
  refine ⟨(dirichletLRecipPoly χ).roots, ?_, ?_, dirichletCharLPoly_eq_prod_roots hF χ⟩
  · rw [(monic_and_natDegree_dirichletLRecipPoly hF χ).2.2]
    exact natDegree_dirichletCharLPoly_le hF χ
  · intro α hα
    have hα0 : α ≠ 0 := by
      have hR_eval : (dirichletLRecipPoly χ).eval α = 0 :=
        (mem_roots (monic_and_natDegree_dirichletLRecipPoly hF χ).1.ne_zero).mp hα
      intro h0
      rw [h0, ← coeff_zero_eq_eval_zero, dirichletLRecipPoly_def, coeff_zero_reverse,
        leadingCoeff_eq_zero] at hR_eval
      exact dirichletCharLPoly_ne_zero hF χ hR_eval
    have hq_ge : (1 : ℝ) ≤ Real.sqrt (Nat.card Fq) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.card_pos (α := Fq))
    refine ⟨hα0, ?_⟩
    rcases norm_root_dirichletLRecipPoly_eq_one_or_sqrt hF hχ hα with h1 | hsq
    · linarith
    · exact hsq.le

/-- **General Weil bound for Dirichlet $L$-polynomial coefficients**: for $F \in \mathbb{F}_q[X]$
with $\deg F \ge 1$, $\chi \ne 1$, and all $n \in \mathbb{N}$,
$$\|[u^n] \mathcal{L}(u, \chi)\| \le \binom{\deg F - 1}{n} q^{n / 2}.$$ -/
theorem norm_coeff_dirichletCharLPoly_le {F : Fq[X]} (hF : 1 ≤ F.natDegree)
    {χ : DirichletChar ℂ F} (hχ : χ ≠ 1) (n : ℕ) :
    ‖(dirichletCharLPoly χ).coeff n‖ ≤
      ((F.natDegree - 1).choose n : ℝ) * (Real.sqrt (Nat.card Fq)) ^ n := by
  obtain ⟨R, hR_card, hR_bound, hR_prod⟩ := exists_reciprocalRoots_dirichletCharLPoly hF hχ
  have hcoeff_bound : ∀ (S : Multiset ℂ) (k : ℕ),
      (∀ α ∈ S, ‖α‖ ≤ Real.sqrt (Nat.card Fq)) →
      ‖(S.map fun α ↦ 1 - C α * X).prod.coeff k‖ ≤
        (S.card.choose k : ℝ) * (Real.sqrt (Nat.card Fq)) ^ k := by
    intro S k hS
    induction S using Multiset.induction generalizing k with
    | empty =>
      cases k with
      | zero => simp
      | succ m => simp [coeff_one]
    | cons α S ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, sub_mul, one_mul]
      have hα_le : ‖α‖ ≤ Real.sqrt (Nat.card Fq) := hS α (Multiset.mem_cons_self α S)
      have hS_le : ∀ β ∈ S, ‖β‖ ≤ Real.sqrt (Nat.card Fq) :=
        fun β hβ ↦ hS β (Multiset.mem_cons_of_mem hβ)
      cases k with
      | zero =>
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, coeff_sub,
          show C α * X * (S.map fun β ↦ 1 - C β * X).prod =
            C α * ((S.map fun β ↦ 1 - C β * X).prod * X) by ring,
          coeff_C_mul, coeff_mul_X_zero, mul_zero, sub_zero]
        simpa using ih 0 hS_le
      | succ m =>
        rw [Nat.choose_succ_succ, Nat.cast_add, add_mul, coeff_sub,
          show C α * X * (S.map fun β ↦ 1 - C β * X).prod =
            C α * ((S.map fun β ↦ 1 - C β * X).prod * X) by ring,
          coeff_C_mul, coeff_mul_X]
        have h1 := ih (m + 1) hS_le
        have h2 := ih m hS_le
        have hmul : ‖α‖ * ‖(S.map fun β ↦ 1 - C β * X).prod.coeff m‖ ≤
            (S.card.choose m : ℝ) * (Real.sqrt (Nat.card Fq)) ^ (m + 1) := by
          calc ‖α‖ * ‖(S.map fun β ↦ 1 - C β * X).prod.coeff m‖
              ≤ Real.sqrt (Nat.card Fq) *
                  ((S.card.choose m : ℝ) * (Real.sqrt (Nat.card Fq)) ^ m) :=
                mul_le_mul hα_le h2 (norm_nonneg _) (Real.sqrt_nonneg _)
            _ = (S.card.choose m : ℝ) * (Real.sqrt (Nat.card Fq)) ^ (m + 1) := by
                rw [pow_succ]; ring
        have htri :
            ‖(S.map fun β ↦ 1 - C β * X).prod.coeff (m + 1) -
              α * (S.map fun β ↦ 1 - C β * X).prod.coeff m‖ ≤
            ‖(S.map fun β ↦ 1 - C β * X).prod.coeff (m + 1)‖ +
              ‖α‖ * ‖(S.map fun β ↦ 1 - C β * X).prod.coeff m‖ := by
          rw [← norm_mul]; exact norm_sub_le _ _
        linarith
  rw [hR_prod]
  exact (hcoeff_bound R n fun α hα ↦ (hR_bound α hα).2).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose n hR_card))
      (pow_nonneg (Real.sqrt_nonneg _) n))

/-- **General Weil bound for monic character sums**: for every $F \in \mathbb{F}_q[X]$ of degree
$\ge 1$, every nontrivial character $\chi \ne 1$ modulo $F$, and every $n \in \mathbb{N}$,
$$\Bigl\|\sum_{\substack{f \in \mathbb{F}_q[X]\text{ monic} \\ \deg f = n}} \chi(f)\Bigr\|
  \le \binom{\deg F - 1}{n} q^{n / 2}.$$ -/
theorem norm_dirichletLCoeff_le {F : Fq[X]} (hF : 1 ≤ F.natDegree)
    {χ : DirichletChar ℂ F} (hχ : χ ≠ 1) (n : ℕ) :
    ‖dirichletLCoeff χ n‖ ≤
      ((F.natDegree - 1).choose n : ℝ) * (Real.sqrt (Nat.card Fq)) ^ n := by
  by_cases hn : n < F.natDegree
  · have hc := coeff_dirichletCharLPoly χ n
    rw [ite_eq_left hn] at hc
    rw [← hc]
    exact norm_coeff_dirichletCharLPoly_le hF hχ n
  · have hF0 : F ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
    rw [dirichletLCoeff_eq_zero_of_ne_one hF0 hχ (not_lt.mp hn), norm_zero]
    positivity

end WeilRHAndCharSumGRH

/-! ### 2. Concrete Non-Vacuity Witnesses over $\mathbb{F}_3$ -/

section Witnesses

private lemma zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma zmod3_units_mul (u v : (ZMod 3)ˣ) :
    (if u * v = 1 then (1 : ℂˣ) else -1) =
      (if u = 1 then (1 : ℂˣ) else -1) * (if v = 1 then (1 : ℂˣ) else -1) := by
  have hu : u = 1 ∨ u = -1 := by
    rcases zmod3_cases (u : ZMod 3) with h0 | h1 | h2
    · exact absurd h0 u.ne_zero
    · left; exact Units.ext h1
    · right; exact Units.ext (h2.trans (by decide))
  have hv : v = 1 ∨ v = -1 := by
    rcases zmod3_cases (v : ZMod 3) with h0 | h1 | h2
    · exact absurd h0 v.ne_zero
    · left; exact Units.ext h1
    · right; exact Units.ext (h2.trans (by decide))
  have h12 : (1 : ZMod 3) ≠ -1 := by decide
  have hm1 : (-1 : (ZMod 3)ˣ) ≠ 1 := fun h ↦ h12.symm (congrArg Units.val h)
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [hm1]

private lemma poly_X_sq_add_one_irred_zmod3 : Irreducible (X ^ 2 + 1 : (ZMod 3)[X]) := by
  have hdeg : (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) ?_
  intro r hr
  rw [IsRoot.def, eval_add, eval_pow, eval_X, eval_one] at hr
  rcases zmod3_cases r with rfl | rfl | rfl <;> revert hr <;> decide

/-- Explicit primitive quadratic Dirichlet character modulo $X$ over $\mathbb{F}_3$ (nontrivial
on constants) and explicit primitive quadratic character modulo $X^2 + 1$ over $\mathbb{F}_3$
(trivial on constants, with $L(u, \chi) = 1 - u$). -/
private theorem exists_primitive_dirichlet_witnesses_zmod3 :
    (∃ χ₁ : DirichletChar ℂ (X : (ZMod 3)[X]),
      1 ≤ (X : (ZMod 3)[X]).natDegree ∧ χ₁ ≠ 1 ∧ IsPrimitiveDirichletChar χ₁ ∧
        ¬ IsTrivialOnConstants χ₁ ∧ dirichletCharLPoly χ₁ = 1 ∧
        finiteConductor (IsFunctionField.ratFunc (ZMod 3)) (ZMod 3)[X]
          (idelicHeckeCharOfDirichlet X_ne_zero χ₁) = Ideal.span {X}) ∧
    (∃ χ₂ : DirichletChar ℂ (X ^ 2 + 1 : (ZMod 3)[X]),
      1 ≤ (X ^ 2 + 1 : (ZMod 3)[X]).natDegree ∧ χ₂ ≠ 1 ∧ IsPrimitiveDirichletChar χ₂ ∧
        IsTrivialOnConstants χ₂ ∧ dirichletCharLPoly χ₂ = 1 - X ∧
        (1 : ℂ) ∈ (dirichletLRecipPoly χ₂).roots) := by
  classical
  let eX : ((ZMod 3)[X] ⧸ Ideal.span {(X : (ZMod 3)[X])}) →+* ZMod 3 :=
    Ideal.Quotient.lift (Ideal.span {(X : (ZMod 3)[X])}) (evalRingHom 0) fun p hp ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp; simp
  let uHom : (ZMod 3)ˣ →* ℂˣ :=
    { toFun := fun u ↦ if u = 1 then 1 else -1
      map_one' := by simp
      map_mul' := zmod3_units_mul }
  let χ₁ : DirichletChar ℂ (X : (ZMod 3)[X]) :=
    MulChar.ofUnitHom (uHom.comp (Units.map eX.toMonoidHom))
  have hχ₁_c2 : dirichletEval χ₁ (C 2) = -1 := by
    let u2 : (ZMod 3)ˣ := Units.mk0 2 (by decide)
    have hcu : IsUnit (Ideal.Quotient.mk (Ideal.span {(X : (ZMod 3)[X])}) (C (u2 : ZMod 3))) :=
      (Ideal.Quotient.mk _).isUnit_map (isUnit_C.mpr u2.isUnit)
    have hu2_ne : u2 ≠ 1 := fun h ↦ absurd (congrArg Units.val h) (by decide)
    rw [dirichletEval_def, show (2 : ZMod 3) = (u2 : ZMod 3) from rfl, ← hcu.unit_spec,
      MulChar.ofUnitHom_coe]
    have heX2 : Units.map eX.toMonoidHom hcu.unit = u2 := Units.ext (by simp [eX, u2])
    rw [MonoidHom.comp_apply, heX2]; simp [uHom, hu2_ne]
  have hχ₁_ne : χ₁ ≠ 1 := fun h1 ↦ by
    have h := congrArg (fun χ : DirichletChar ℂ (X : (ZMod 3)[X]) ↦ dirichletEval χ (C 2)) h1
    rw [hχ₁_c2, dirichletEval_def, MulChar.one_apply (isUnit_C.mpr (by decide) |>.map _)] at h
    norm_num at h
  have hχ₁_nt : ¬ IsTrivialOnConstants χ₁ := fun ht ↦ by
    have h := (isTrivialOnConstants_def χ₁).mp ht (Units.mk0 2 (by decide))
    change dirichletEval χ₁ (C 2) = 1 at h
    rw [hχ₁_c2] at h; norm_num at h
  have hχ₁_prim : IsPrimitiveDirichletChar χ₁ := (isPrimitiveDirichletChar_iff χ₁).mpr
    fun G hfac ↦ by
      rw [factorsThrough_iff] at hfac
      obtain ⟨hGX, ψ, hψ⟩ := hfac
      rcases irreducible_X.dvd_iff.mp hGX with hG1 | hXG
      · exfalso; apply hχ₁_ne; rw [hψ]
        have _ : Subsingleton ((ZMod 3)[X] ⧸ Ideal.span {G}) := by
          rw [Ideal.span_singleton_eq_top.mpr hG1]; exact Ideal.Quotient.subsingleton_iff.mpr rfl
        ext u; rw [MulChar.one_apply_coe, changeDirichletLevel_apply_unit,
          Subsingleton.elim (quotSpanUnitsMap hGX u) 1, Units.val_one, map_one]
      · exact hXG.dvd
  have hχ₁_L : dirichletCharLPoly χ₁ = 1 := by
    rw [dirichletCharLPoly_def, natDegree_X, Finset.range_one, Finset.sum_singleton,
      dirichletLCoeff_zero, monomial_zero_left, map_one]
  let F₂ : (ZMod 3)[X] := X ^ 2 + 1
  have hF₂_deg : (F₂ : (ZMod 3)[X]).natDegree = 2 := by
    dsimp only [F₂]; rw [natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]
  have hF₂_irred : Irreducible F₂ := poly_X_sq_add_one_irred_zmod3
  have _ : Fact (Irreducible F₂) := ⟨hF₂_irred⟩
  let K9 := (ZMod 3)[X] ⧸ Ideal.span {F₂}
  let _ : Field K9 := Ideal.Quotient.field (Ideal.span {F₂})
  have _ : Finite K9 := finite_quotient_span_of_ne_zero hF₂_irred.ne_zero
  let _ : Fintype K9 := Fintype.ofFinite K9
  have hcard9 : Fintype.card K9 = 9 := by
    rw [Fintype.card_eq_nat_card, natCard_quotient_span_eq_polyNorm hF₂_irred.ne_zero,
      polyNorm_of_ne_zero hF₂_irred.ne_zero, hF₂_deg, Nat.card_zmod]; norm_num
  have hcard8 : Fintype.card K9ˣ = 8 := by rw [Fintype.card_units (α := K9), hcard9]
  have hpow4_sq : ∀ u : K9ˣ, u ^ 4 = 1 ∨ u ^ 4 = -1 := fun u ↦ by
    have h8 : ((u ^ 4 : K9ˣ) ^ 2 : K9ˣ) = 1 := by
      rw [← pow_mul, show 4 * 2 = 8 by norm_num, ← hcard8, pow_card_eq_one]
    have hK9 := congrArg Units.val h8
    rw [Units.val_pow_eq_pow_val, Units.val_one] at hK9
    rcases sq_eq_one_iff.mp hK9 with h1 | h1
    · left; exact Units.ext h1
    · right; exact Units.ext h1
  have h3_zero : (3 : (ZMod 3)[X]) = 0 := by
    have h3z : (3 : ZMod 3) = 0 := rfl
    rw [show (3 : (ZMod 3)[X]) = C (3 : ZMod 3) from rfl, h3z, map_zero]
  let χ₂ : DirichletChar ℂ F₂ := MulChar.ofUnitHom
    { toFun := fun u ↦ if u ^ 4 = 1 then (1 : ℂˣ) else -1
      map_one' := by simp
      map_mul' := fun u v ↦ by
        have h1m : (-1 : K9ˣ) ≠ 1 := fun h ↦ by
          have := congrArg (fun x : K9ˣ ↦ (x : K9)) h
          rw [Units.val_neg, Units.val_one, neg_eq_iff_add_eq_zero, one_add_one_eq_two] at this
          have h3 : (3 : K9) = 0 := by
            change Ideal.Quotient.mk (Ideal.span {F₂}) (3 : (ZMod 3)[X]) = 0
            rw [h3_zero, map_zero]
          have h10 : (1 : K9) = 0 := by linear_combination h3 - this
          exact one_ne_zero h10
        rw [mul_pow]
        rcases hpow4_sq u with hu | hu <;> rcases hpow4_sq v with hv | hv <;>
          simp [hu, hv, ite_eq_right h1m] }
  have hcop_lin : ∀ a : ZMod 3, IsCoprime (X + C a : (ZMod 3)[X]) F₂ := fun a ↦ by
    have hndvd : ¬ F₂ ∣ (X + C a : (ZMod 3)[X]) := fun hdvd ↦ by
      have hle := natDegree_le_of_dvd hdvd (monic_X_add_C a).ne_zero
      rw [hF₂_deg, natDegree_X_add_C a] at hle; omega
    exact (hF₂_irred.coprime_iff_not_dvd.mpr hndvd).symm
  have hX1_val : dirichletEval χ₂ (X + 1) = -1 := by
    have hcop : IsCoprime (X + 1 : (ZMod 3)[X]) F₂ := by simpa using hcop_lin 1
    have hu := isUnit_quotient_mk_span_iff_isCoprime.mpr hcop
    have hne : hu.unit ^ 4 ≠ 1 := fun h4 ↦ by
      have hm : (X + 1 : (ZMod 3)[X]) ^ 4 - 1 ∈ Ideal.span {F₂} := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_pow, ← hu.unit_spec,
          ← Units.val_pow_eq_pow_val, h4, Units.val_one, sub_self]
      have hring : (X + 1 : (ZMod 3)[X]) ^ 4 + 1 =
          F₂ * (X ^ 2 + X + 2) + 3 * (X ^ 3 + X ^ 2 + X) := by dsimp [F₂]; ring
      have hadd : (X + 1 : (ZMod 3)[X]) ^ 4 + 1 ∈ Ideal.span {F₂} :=
        Ideal.mem_span_singleton.mpr ⟨X ^ 2 + X + 2, by rw [hring, h3_zero, zero_mul, add_zero]⟩
      have h2mem : (2 : (ZMod 3)[X]) ∈ Ideal.span {F₂} :=
        (show (2 : (ZMod 3)[X]) = ((X + 1) ^ 4 + 1) - ((X + 1) ^ 4 - 1) by ring) ▸
          Ideal.sub_mem _ hadd hm
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp h2mem
      have h2ne : (2 : (ZMod 3)[X]) ≠ 0 := fun h0 ↦
        absurd (by simpa using congrArg (eval 0) h0) (by decide)
      have hq0 : q ≠ 0 := fun hq0 ↦ h2ne (by rw [hq0, mul_zero] at hq; exact hq)
      have hdeg := congrArg natDegree hq
      rw [natDegree_mul hF₂_irred.ne_zero hq0, hF₂_deg,
        show (2 : (ZMod 3)[X]).natDegree = 0 from natDegree_ofNat 2] at hdeg
      omega
    rw [dirichletEval_def, ← hu.unit_spec, MulChar.ofUnitHom_coe]
    change ((if hu.unit ^ 4 = 1 then (1 : ℂˣ) else -1 : ℂˣ) : ℂ) = -1
    rw [ite_eq_right hne]; simp
  have hχ₂_ne : χ₂ ≠ 1 := fun h1 ↦ by
    have h := congrArg (fun χ ↦ dirichletEval χ (X + 1)) h1
    have hcop : IsCoprime (X + 1 : (ZMod 3)[X]) F₂ := by simpa using hcop_lin 1
    rw [hX1_val, dirichletEval_def,
      MulChar.one_apply (isUnit_quotient_mk_span_iff_isCoprime.mpr hcop)] at h
    norm_num at h
  have hX0_val : dirichletEval χ₂ X = 1 := by
    have hu := isUnit_quotient_mk_span_iff_isCoprime.mpr (by simpa using hcop_lin 0)
    have heq4 : hu.unit ^ 4 = 1 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_one, hu.unit_spec, ← map_pow,
        ← map_one (Ideal.Quotient.mk (Ideal.span {F₂})), Ideal.Quotient.eq]
      exact Ideal.mem_span_singleton.mpr ⟨X ^ 2 - 1, by dsimp [F₂]; ring⟩)
    rw [dirichletEval_def, ← hu.unit_spec, MulChar.ofUnitHom_coe]
    change ((if hu.unit ^ 4 = 1 then (1 : ℂˣ) else -1 : ℂˣ) : ℂ) = 1
    rw [ite_eq_left heq4]; simp
  have hX2_val : dirichletEval χ₂ (X + 2) = -1 := by
    have hu := isUnit_quotient_mk_span_iff_isCoprime.mpr (by simpa using hcop_lin 2)
    have hne : hu.unit ^ 4 ≠ 1 := fun h4 ↦ by
      have hm : (X + 2 : (ZMod 3)[X]) ^ 4 - 1 ∈ Ideal.span {F₂} := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_pow,
          show (2 : (ZMod 3)[X]) = C (2 : ZMod 3) from rfl, ← hu.unit_spec,
          ← Units.val_pow_eq_pow_val, h4, Units.val_one, sub_self]
      have hring : (X + 2 : (ZMod 3)[X]) ^ 4 + 1 =
          F₂ * (X ^ 2 + 2 * X + 2) + 3 * (2 * X ^ 3 + 7 * X ^ 2 + 10 * X + 5) := by
        dsimp [F₂]; ring
      have hadd : (X + 2 : (ZMod 3)[X]) ^ 4 + 1 ∈ Ideal.span {F₂} :=
        Ideal.mem_span_singleton.mpr ⟨X ^ 2 + 2 * X + 2, by rw [hring, h3_zero, zero_mul, add_zero]⟩
      have h2mem : (2 : (ZMod 3)[X]) ∈ Ideal.span {F₂} :=
        (show (2 : (ZMod 3)[X]) = ((X + 2) ^ 4 + 1) - ((X + 2) ^ 4 - 1) by ring) ▸
          Ideal.sub_mem _ hadd hm
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp h2mem
      have h2ne : (2 : (ZMod 3)[X]) ≠ 0 := fun h0 ↦
        absurd (by simpa using congrArg (eval 0) h0) (by decide)
      have hq0 : q ≠ 0 := fun hq0 ↦ h2ne (by rw [hq0, mul_zero] at hq; exact hq)
      have hdeg := congrArg natDegree hq
      rw [natDegree_mul hF₂_irred.ne_zero hq0, hF₂_deg,
        show (2 : (ZMod 3)[X]).natDegree = 0 from natDegree_ofNat 2] at hdeg
      omega
    rw [dirichletEval_def, show (2 : (ZMod 3)[X]) = C (2 : ZMod 3) from rfl, ← hu.unit_spec,
      MulChar.ofUnitHom_coe]
    change ((if hu.unit ^ 4 = 1 then (1 : ℂˣ) else -1 : ℂˣ) : ℂ) = -1
    rw [ite_eq_right hne]; simp
  have hset : monicPolysOfNatDegree (ZMod 3) 1 = {X, X + 1, X + 2} := by
    ext f; rw [mem_monicPolysOfNatDegree]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hfm, hfd⟩
      have hfx : f = X + C (f.coeff 0) := by
        ext n; rcases n with _ | _ | k
        · simp
        · have hlc : f.leadingCoeff = 1 := hfm.leadingCoeff
          rw [leadingCoeff, hfd] at hlc
          rw [coeff_add, coeff_X_one, coeff_C_succ, add_zero, hlc]
        · have hk_lt : f.natDegree < k + 2 := by omega
          rw [coeff_eq_zero_of_natDegree_lt hk_lt, coeff_add, coeff_X_of_ne_one (by omega),
            coeff_C_succ, zero_add]
      rcases zmod3_cases (f.coeff 0) with h0 | h0 | h0
      · left; rw [hfx, h0, map_zero, add_zero]
      · right; left; rw [hfx, h0, map_one]
      · right; right; rw [hfx, h0]; rfl
    · rintro (rfl | rfl | rfl)
      · exact ⟨monic_X, natDegree_X⟩
      · exact ⟨monic_X_add_C 1, natDegree_X_add_C 1⟩
      · exact ⟨monic_X_add_C (2 : ZMod 3), natDegree_X_add_C (2 : ZMod 3)⟩
  have hne01 : (X : (ZMod 3)[X]) ∉ ({X + 1, X + 2} : Finset (ZMod 3)[X]) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ absurd (congrArg (·.coeff 0) h) (by simp),
      fun h ↦ absurd (congrArg (·.coeff 0) h) (by
        simp only [coeff_X_zero, coeff_add, coeff_ofNat_zero, zero_add]; decide)⟩
  have hne12 : (X + 1 : (ZMod 3)[X]) ∉ ({X + 2} : Finset (ZMod 3)[X]) := by
    simp only [Finset.mem_singleton]
    intro h
    have h0 := congrArg (eval 0) h
    simp only [eval_add, eval_X, eval_one, eval_ofNat, zero_add] at h0
    exact absurd h0 (by decide)
  have hcoeff1 : dirichletLCoeff χ₂ 1 = -1 := by
    rw [dirichletLCoeff_def, hset, Finset.sum_insert hne01, Finset.sum_insert hne12,
      Finset.sum_singleton, hX0_val, hX1_val, hX2_val]; ring
  have hL₂ : dirichletCharLPoly χ₂ = 1 - X := by
    rw [dirichletCharLPoly_def, hF₂_deg, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton, dirichletLCoeff_zero, hcoeff1, monomial_zero_left, map_one,
      ← C_mul_X_eq_monomial]
    simp; ring
  refine ⟨⟨χ₁, by simp, hχ₁_ne, hχ₁_prim, hχ₁_nt, hχ₁_L,
    finiteConductor_eq_of_isPrimitiveDirichletChar X_ne_zero hχ₁_prim⟩,
    ⟨χ₂, by change 1 ≤ F₂.natDegree; rw [hF₂_deg]; decide, hχ₂_ne, ?_, ?_, hL₂, ?_⟩⟩
  · exact (isPrimitiveDirichletChar_iff χ₂).mpr fun G hfac ↦ by
      rw [factorsThrough_iff] at hfac
      obtain ⟨hGF, ψ, hψ⟩ := hfac
      rcases hF₂_irred.dvd_iff.mp hGF with hG1 | hFG
      · exfalso; apply hχ₂_ne; rw [hψ]
        have _ : Subsingleton ((ZMod 3)[X] ⧸ Ideal.span {G}) := by
          rw [Ideal.span_singleton_eq_top.mpr hG1]; exact Ideal.Quotient.subsingleton_iff.mpr rfl
        ext u; rw [MulChar.one_apply_coe, changeDirichletLevel_apply_unit,
          Subsingleton.elim (quotSpanUnitsMap hGF u) 1, Units.val_one, map_one]
      · exact hFG.dvd
  · exact (isTrivialOnConstants_def χ₂).mpr fun c ↦ by
      have hc : IsUnit (Ideal.Quotient.mk (Ideal.span {F₂}) (C (c : ZMod 3))) :=
        (Ideal.Quotient.mk _).isUnit_map (isUnit_C.mpr c.isUnit)
      rw [dirichletEval_def, ← hc.unit_spec, MulChar.ofUnitHom_coe]
      have hc4 : hc.unit ^ 4 = 1 := Units.ext (by
        change (Ideal.Quotient.mk (Ideal.span {F₂}) (C (c : ZMod 3))) ^ 4 = 1
        rw [← map_pow, ← C.map_pow]
        have hcz : (c : ZMod 3) ^ 4 = 1 := by
          rcases zmod3_cases (c : ZMod 3) with h0 | h1 | h2
          · exact absurd h0 c.ne_zero
          · rw [h1, one_pow]
          · rw [h2]; decide
        rw [hcz, C_1, map_one])
      change ((if hc.unit ^ 4 = 1 then (1 : ℂˣ) else -1 : ℂˣ) : ℂ) = 1
      rw [ite_eq_left hc4]; simp
  · rw [dirichletLRecipPoly_def, hL₂]
    refine (mem_roots ?_).mpr ?_
    · have hmon : (dirichletLRecipPoly χ₂).Monic :=
        (monic_and_natDegree_dirichletLRecipPoly (F := F₂) (by omega) χ₂).1
      rw [dirichletLRecipPoly_def, hL₂] at hmon
      exact hmon.ne_zero
    · rw [IsRoot.def, eval_reverse_eq_pow_mul_eval_inv_complex _ one_ne_zero]; simp

end Witnesses

end Polynomial
