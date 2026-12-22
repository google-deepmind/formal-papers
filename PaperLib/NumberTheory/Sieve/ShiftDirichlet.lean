module

public import PaperLib.Dynamics.NilfactorGowers.PrimeSieveBox

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.Monoid

/-!
# Sieve Dirichlet Series and Fourier–Laplace Identity for One-Variable Shifts

This module develops the local congruence bounds, absolute summability, Euler-product convergence,
and exact multivariate Fourier–Laplace integral representation for the Goldston–Yıldırım sieve
Dirichlet series along pairwise distinct one-variable integer shifts $y \mapsto W(y + h_i) + b_0$.

## Main declarations

* `Dynamics.shiftDiffPrimeSet`, `Dynamics.shiftDiffPrimeSet_def`,
  `Dynamics.mem_shiftDiffPrimeSet_iff`.
* `Dynamics.shiftSingularSum`, `Dynamics.shiftSingularSum_def`,
  `Dynamics.shiftSingularSum_nonneg`.
* `Dynamics.oneCoordForm`, `Dynamics.oneCoordForm_def`,
  `Dynamics.localBetaPrime_shift_eq_zero`, `Dynamics.localBetaPrime_shift_le_inv`.
* `Dynamics.summable_norm_sieveDirichletTerm_shift`,
  `Dynamics.norm_sieveDirichletSum_shift_le`,
  `Dynamics.tendsto_prod_localEulerFactor_shift`,
  `Dynamics.sum_localBeta_gyCutoff_shift_eq_integral`.

## References

* Péter P. Varjú, Max Wenqiang Xu, *A random polynomial with multiplicative coefficients is
  almost surely irreducible*, arXiv:2511.04240 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open Filter MeasureTheory Set Real Complex
open scoped BigOperators Topology

/-! ### Section 1: Singular-Series Prime Set for Pairwise Distinct Shifts -/

/-- The finite set of primes strictly greater than $w$ that divide $|h_i - h_j|$ for at least one
pair of distinct indices $i \ne j$ in `Fin t`. -/
def shiftDiffPrimeSet (w : ℕ) {t : ℕ} (h : Fin t → ℤ) : Finset ℕ :=
  ((Finset.univ : Finset (Fin t)).offDiag.biUnion fun ij ↦
    (h ij.1 - h ij.2).natAbs.primeFactors).filter (w < ·)

/-- Definitional unfolding of `Dynamics.shiftDiffPrimeSet`. -/
theorem shiftDiffPrimeSet_def (w : ℕ) {t : ℕ} (h : Fin t → ℤ) :
    shiftDiffPrimeSet w h =
      ((Finset.univ : Finset (Fin t)).offDiag.biUnion fun ij ↦
        (h ij.1 - h ij.2).natAbs.primeFactors).filter (w < ·) := by
  unfold shiftDiffPrimeSet
  rfl

/-- Membership characterization for `Dynamics.shiftDiffPrimeSet`. -/
@[simp, grind =]
theorem mem_shiftDiffPrimeSet_iff {w t : ℕ} {h : Fin t → ℤ} {p : ℕ} :
    p ∈ shiftDiffPrimeSet w h ↔
      w < p ∧ ∃ i j : Fin t, i ≠ j ∧ p ∈ (h i - h j).natAbs.primeFactors := by
  simp only [shiftDiffPrimeSet_def, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_offDiag,
    Finset.mem_univ, true_and, Prod.exists]
  tauto

/-- Reciprocal sum $\sum_{p \in \mathrm{shiftDiffPrimeSet}(w, h)} p^{-1}$ measuring local prime
collisions above $w$ among the shifts $h_i$. -/
noncomputable def shiftSingularSum (w : ℕ) {t : ℕ} (h : Fin t → ℤ) : ℝ :=
  ∑ p ∈ shiftDiffPrimeSet w h, (p : ℝ)⁻¹

/-- Definitional unfolding of `Dynamics.shiftSingularSum`. -/
theorem shiftSingularSum_def (w : ℕ) {t : ℕ} (h : Fin t → ℤ) :
    shiftSingularSum w h = ∑ p ∈ shiftDiffPrimeSet w h, (p : ℝ)⁻¹ := by
  unfold shiftSingularSum
  rfl

/-- `Dynamics.shiftSingularSum` is nonnegative. -/
theorem shiftSingularSum_nonneg (w : ℕ) {t : ℕ} (h : Fin t → ℤ) :
    0 ≤ shiftSingularSum w h :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-! ### Section 2: Local Densities and Dirichlet Series for One-Variable Shifts -/

/-- Unit one-variable linear-form matrix assigning coefficient $1$ to every index in `Fin t`. -/
def oneCoordForm (t : ℕ) : Fin t → Fin 1 → ℤ := fun _ _ ↦ 1

/-- Definitional unfolding of `Dynamics.oneCoordForm`. -/
theorem oneCoordForm_def (t : ℕ) : oneCoordForm t = fun _ _ ↦ (1 : ℤ) := by
  unfold oneCoordForm
  rfl

private lemma oneCoordForm_nz {t : ℕ} (i : Fin t) : ∃ a : Fin 1, oneCoordForm t i a ≠ 0 :=
  ⟨0, one_ne_zero⟩

private lemma oneCoordForm_le {t : ℕ} (i : Fin t) (a : Fin 1) : |oneCoordForm t i a| ≤ (1 : ℤ) := by
  simp [oneCoordForm]

/-- At any prime $p \nmid W$ outside `shiftDiffPrimeSet w h` (when all primes $\le w$ divide $W$),
any subset $S$ of size at least $2$ has vanishing one-variable congruence density. -/
theorem localBetaPrime_shift_eq_zero {t w W b₀ : ℕ} {h : Fin t → ℤ}
    (hh : Function.Injective h) (hW_dvd : ∀ r, r.Prime → r ≤ w → r ∣ W)
    {p : ℕ} (hp : p.Prime) (hpW : ¬ p ∣ W) (hp_not : p ∉ shiftDiffPrimeSet w h)
    {S : Finset (Fin t)} (hS : 2 ≤ S.card) :
    localBetaPrime (oneCoordForm t) W b₀ 1 (-h) p S = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hwp : w < p := by
    by_contra hle
    exact hpW (hW_dvd p hp (not_lt.mp hle))
  have hdiff_ne : (h i - h j).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr (hh.ne hij))
  have hndvd_nat : ¬ p ∣ (h i - h j).natAbs := by
    intro hdvd
    apply hp_not
    rw [mem_shiftDiffPrimeSet_iff]
    exact ⟨hwp, i, j, hij, Nat.mem_primeFactors.mpr ⟨hp, hdvd, hdiff_ne⟩⟩
  have hndvd_int : ¬ (p : ℤ) ∣ (h i - h j) := fun hdvd ↦ hndvd_nat (Int.natCast_dvd.mp hdvd)
  have hdiff_zmod : ((h i - h j : ℤ) : ZMod p) ≠ 0 := fun hz ↦
    hndvd_int ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz)
  have hW_ne : (W : ZMod p) ≠ 0 := fun hz ↦ hpW ((ZMod.natCast_eq_zero_iff W p).mp hz)
  rw [localBetaPrime_def, dite_eq_right hp.ne_zero]
  dsimp only
  have hempty : Finset.univ.filter (fun v : Fin 1 → ZMod p ↦
      ∀ r ∈ S, (W : ZMod p) * (∑ a : Fin 1, (oneCoordForm t r a : ZMod p) * v a) + (b₀ : ZMod p) -
        (W : ZMod p) * ((1 : ℕ) : ZMod p) * ((-h) r : ZMod p) = 0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro v _ hv
    have hvi := hv i hi
    have hvj := hv j hj
    simp only [oneCoordForm, Fin.sum_univ_one, Int.cast_one, one_mul, Nat.cast_one, mul_one,
      Pi.neg_apply, Int.cast_neg, mul_neg, sub_neg_eq_add] at hvi hvj
    have hsub : (W : ZMod p) * ((h i - h j : ℤ) : ZMod p) = 0 := by
      rw [Int.cast_sub, mul_sub]
      calc (W : ZMod p) * (h i : ZMod p) - (W : ZMod p) * (h j : ZMod p)
          = ((W : ZMod p) * v 0 + (b₀ : ZMod p) + (W : ZMod p) * (h i : ZMod p)) -
              ((W : ZMod p) * v 0 + (b₀ : ZMod p) + (W : ZMod p) * (h j : ZMod p)) := by ring
        _ = 0 - 0 := by rw [hvi, hvj]
        _ = 0 := sub_self 0
    exact mul_ne_zero hW_ne hdiff_zmod hsub
  rw [hempty]
  simp

/-- At any prime $p \nmid W$ and any nonempty index set $S$, the one-variable shift congruence
density is at most $p^{-1}$. -/
theorem localBetaPrime_shift_le_inv {t W b₀ : ℕ} (h : Fin t → ℤ)
    {p : ℕ} (hp : p.Prime) (hpW : ¬ p ∣ W) {S : Finset (Fin t)} (hS : S.Nonempty) :
    localBetaPrime (oneCoordForm t) W b₀ 1 (-h) p S ≤ (p : ℝ)⁻¹ := by
  obtain ⟨i₀, hi₀⟩ := hS
  have hsub : ({i₀} : Finset (Fin t)) ⊆ S := Finset.singleton_subset_iff.mpr hi₀
  calc localBetaPrime (oneCoordForm t) W b₀ 1 (-h) p S
      ≤ localBetaPrime (oneCoordForm t) W b₀ 1 (-h) p {i₀} :=
        localBetaPrime_mono _ W b₀ 1 (-h) p hsub
    _ = (p : ℝ)⁻¹ :=
        localBetaPrime_singleton (L := 1) (oneCoordForm t) b₀ 1 (-h) hp hpW i₀
          (oneCoordForm_nz i₀) (oneCoordForm_le i₀) hp.one_lt

private lemma sum_inv_sq_primesBelow_gt_le {w : ℕ} (hw : 1 ≤ w) (K : ℕ) :
    ∑ p ∈ (Nat.primesBelow K).filter (w < ·), ((p : ℝ) ^ 2)⁻¹ ≤ (w : ℝ)⁻¹ := by
  set M := max K (w + 1)
  have hsub : (Nat.primesBelow K).filter (w < ·) ⊆ Finset.Ico (w + 1) M := by
    intro p hp
    simp only [Finset.mem_filter, Nat.mem_primesBelow, Finset.mem_Ico] at hp ⊢
    exact ⟨by omega, lt_of_lt_of_le hp.1.1 (le_max_left K (w + 1))⟩
  have hstep1 : ∑ p ∈ (Nat.primesBelow K).filter (w < ·), ((p : ℝ) ^ 2)⁻¹ ≤
      ∑ n ∈ Finset.Ico (w + 1) M, ((n : ℝ) ^ 2)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hstep2 : ∑ n ∈ Finset.Ico (w + 1) M, ((n : ℝ) ^ 2)⁻¹ ≤
      ∑ n ∈ Finset.Ico (w + 1) M, (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn2 : 2 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hdiff : ((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹ = (((n - 1 : ℕ) : ℝ) * (n : ℝ))⁻¹ := by
      have hsub1 : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
        have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
        linarith
      rw [inv_sub_inv hn1_pos.ne' hn_pos.ne', hsub1, one_div]
    rw [hdiff]
    refine inv_anti₀ (mul_pos hn1_pos hn_pos) ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le n 1)) hn_pos.le
  have htelesc : ∑ n ∈ Finset.Ico (w + 1) M, (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) =
      (w : ℝ)⁻¹ - ((M - 1 : ℕ) : ℝ)⁻¹ := by
    have hle : w ≤ M - 1 := by omega
    have hbij : ∑ n ∈ Finset.Ico (w + 1) M, (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) =
        ∑ k ∈ Finset.Ico w (M - 1), ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) := by
      refine Finset.sum_bij (fun n _ ↦ n - 1) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
      · intro n₁ hn₁ n₂ hn₂ heq; simp only [Finset.mem_Ico] at hn₁ hn₂; omega
      · intro k hk; simp only [Finset.mem_Ico] at hk
        exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel k 1⟩
      · intro n hn; have hn1 : 1 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
        rw [Nat.sub_add_cancel hn1]
    rw [hbij]
    simpa [sub_eq_add_neg, add_comm] using Finset.sum_Ico_sub (fun k : ℕ ↦ -((k : ℝ)⁻¹)) hle
  have hnonneg : (0 : ℝ) ≤ ((M - 1 : ℕ) : ℝ)⁻¹ := by positivity
  linarith

private lemma sum_inv_sq_primesBelow_le_one' (K : ℕ) :
    ∑ p ∈ Nat.primesBelow K, ((p : ℝ) ^ 2)⁻¹ ≤ 1 := by
  have heq : (Nat.primesBelow K).filter (1 < ·) = Nat.primesBelow K :=
    Finset.filter_true_of_mem fun p hp ↦ (Nat.prime_of_mem_primesBelow hp).one_lt
  have h := sum_inv_sq_primesBelow_gt_le (w := 1) le_rfl K
  rw [heq] at h
  simpa using h

private def shiftPairSupport {t : ℕ} (ee : (Fin t → Fin 2) × (Fin t → Fin 2)) : Finset (Fin t) :=
  Finset.univ.filter fun i : Fin t ↦ ee.1 i = 1 ∨ ee.2 i = 1

private lemma fin2_eq_zero_of_ne_one' {x : Fin 2} (hx : x ≠ 1) : x = 0 :=
  Fin.ext (by have := x.isLt; have : x.val ≠ 1 := fun h ↦ hx (Fin.ext h); omega)

private lemma fin2_eq_one_of_ne_zero' {x : Fin 2} (hx : x ≠ 0) : x = 1 :=
  Fin.ext (by have := x.isLt; have : x.val ≠ 0 := fun h ↦ hx (Fin.ext h); omega)

private lemma card_fin2_pairs' (t : ℕ) :
    (Finset.univ : Finset ((Fin t → Fin 2) × (Fin t → Fin 2))).card = 4 ^ t := by
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    ← mul_pow]
  norm_num

private lemma sum_fin2_pairs_split' {t : ℕ} {α : Type*} [AddCommMonoid α]
    (term : (Fin t → Fin 2) × (Fin t → Fin 2) → α) :
    (∑ e : Fin t → Fin 2, ∑ e' : Fin t → Fin 2, term (e, e')) =
      (∑ ee ∈ Finset.univ.filter (fun ee ↦ (shiftPairSupport ee).card = 0), term ee) +
      (∑ ee ∈ Finset.univ.filter (fun ee ↦ (shiftPairSupport ee).card = 1), term ee) +
      (∑ ee ∈ Finset.univ.filter (fun ee ↦ 2 ≤ (shiftPairSupport ee).card), term ee) := by
  rw [← Fintype.sum_prod_type]
  have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun ee ↦ (shiftPairSupport ee).card = 0) term).symm
  have h2 := (Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun ee ↦ ¬ (shiftPairSupport ee).card = 0))
    (fun ee ↦ (shiftPairSupport ee).card = 1) term).symm
  rw [h1, h2, ← add_assoc]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr ?_ fun _ _ ↦ rfl)
  · refine congrArg₂ (· + ·) rfl (Finset.sum_congr ?_ fun _ _ ↦ rfl)
    ext ee; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · ext ee; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

private lemma filter_shiftPairSupport_card_zero (t : ℕ) :
    Finset.univ.filter
      (fun ee : (Fin t → Fin 2) × (Fin t → Fin 2) ↦ (shiftPairSupport ee).card = 0) =
      {(fun _ : Fin t ↦ (0 : Fin 2), fun _ : Fin t ↦ (0 : Fin 2))} := by
  ext ⟨e, e'⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff, shiftPairSupport, Prod.mk.injEq, funext_iff]
  constructor
  · intro h
    exact ⟨fun i ↦ fin2_eq_zero_of_ne_one' fun hi ↦ (@h i trivial) (Or.inl hi),
      fun i ↦ fin2_eq_zero_of_ne_one' fun hi ↦ (@h i trivial) (Or.inr hi)⟩
  · rintro ⟨h1, h2⟩ i _; simp [h1 i, h2 i]

private lemma filter_shiftPairSupport_eq_singleton {t : ℕ} (i : Fin t) :
    Finset.univ.filter (fun ee : (Fin t → Fin 2) × (Fin t → Fin 2) ↦ shiftPairSupport ee = {i}) =
      {(fun j ↦ if j = i then (1 : Fin 2) else 0, fun _ ↦ (0 : Fin 2)),
       (fun _ ↦ (0 : Fin 2), fun j ↦ if j = i then (1 : Fin 2) else 0),
       (fun j ↦ if j = i then (1 : Fin 2) else 0,
        fun j ↦ if j = i then (1 : Fin 2) else 0)} := by
  ext ⟨e, e'⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq, funext_iff]
  constructor
  · intro hSe
    have hzero : ∀ j, j ≠ i → e j = 0 ∧ e' j = 0 := by
      intro j hji
      have hj : j ∉ shiftPairSupport (e, e') := by rw [hSe]; simp [hji]
      simp only [shiftPairSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
      exact ⟨fin2_eq_zero_of_ne_one' hj.1, fin2_eq_zero_of_ne_one' hj.2⟩
    have hi : e i = 1 ∨ e' i = 1 := by
      have : i ∈ shiftPairSupport (e, e') := by rw [hSe]; exact Finset.mem_singleton_self i
      exact (Finset.mem_filter.mp this).2
    have h2c : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
    rcases h2c (e i) with h1 | h1 <;> rcases h2c (e' i) with h2 | h2
    · simp_all
    · right; left; constructor <;> intro j <;> by_cases hj : j = i
      · subst hj; simp [h1]
      · simp [(hzero j hj).1]
      · subst hj; simp [h2]
      · simp [hj, (hzero j hj).2]
    · left; constructor <;> intro j <;> by_cases hj : j = i
      · subst hj; simp [h1]
      · simp [hj, (hzero j hj).1]
      · subst hj; simp [h2]
      · simp [(hzero j hj).2]
    · right; right; constructor <;> intro j <;> by_cases hj : j = i
      · subst hj; simp [h1]
      · simp [hj, (hzero j hj).1]
      · subst hj; simp [h2]
      · simp [hj, (hzero j hj).2]
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
    · ext j; simp only [shiftPairSupport, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      rw [h1 j, h2 j]; by_cases hj : j = i <;> simp [hj]

private lemma sum_filter_shiftPairSupport_card_one {t : ℕ} {α : Type*} [AddCommMonoid α]
    (term : (Fin t → Fin 2) × (Fin t → Fin 2) → α) :
    (∑ ee ∈ Finset.univ.filter (fun ee ↦ (shiftPairSupport ee).card = 1), term ee) =
      ∑ i : Fin t, ∑ ee ∈ Finset.univ.filter (fun ee ↦ shiftPairSupport ee = {i}), term ee := by
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext ee
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.card_eq_one]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ee hi hj
    exact hij (Finset.singleton_injective
      ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2))

private lemma rpow_neg_one_add_lt_one' {p : ℕ} (hp : 1 < p) {σ : ℝ} (hσ : 0 < σ) :
    (p : ℝ) ^ (-(1 + σ)) < 1 :=
  calc (p : ℝ) ^ (-(1 + σ))
      < (p : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hp) (by linarith)
    _ = 1 := Real.rpow_zero _

private lemma localNormFactor_shift_le {t w W b₀ : ℕ} {h : Fin t → ℤ}
    (hh : Function.Injective h) (hW_dvd : ∀ r, r.Prime → r ≤ w → r ∣ W)
    {p : ℕ} (hp : p.Prime) (hpW : ¬ p ∣ W)
    {σ : ℝ} (hσ : 0 < σ) {z z' : Fin t → ℂ}
    (hz : ∀ i, σ ≤ (z i).re) (hz' : ∀ i, σ ≤ (z' i).re) :
    (∑ e : Fin t → Fin 2, ∑ e' : Fin t → Fin 2,
      localBetaPrime (oneCoordForm t) W b₀ 1 (-h) p
        (Finset.univ.filter fun i : Fin t ↦ e i = 1 ∨ e' i = 1) *
        ∏ i : Fin t, (if e i = 1 then (p : ℝ) ^ (-(z i).re) else 1) *
          (if e' i = 1 then (p : ℝ) ^ (-(z' i).re) else 1)) ≤
      (1 - (p : ℝ) ^ (-(1 + σ)))⁻¹ ^ (3 * t) *
        Real.exp ((4 : ℝ) ^ t *
          (if p ∈ shiftDiffPrimeSet w h then (p : ℝ)⁻¹ else ((p : ℝ) ^ 2)⁻¹)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  let term : (Fin t → Fin 2) × (Fin t → Fin 2) → ℝ := fun ee ↦
    localBetaPrime (oneCoordForm t) W b₀ 1 (-h) p (shiftPairSupport ee) *
      ∏ i : Fin t, (if ee.1 i = 1 then (p : ℝ) ^ (-(z i).re) else 1) *
        (if ee.2 i = 1 then (p : ℝ) ^ (-(z' i).re) else 1)
  change (∑ e : Fin t → Fin 2, ∑ e' : Fin t → Fin 2, term (e, e')) ≤ _
  rw [sum_fin2_pairs_split']
  have h0 : ∑ ee ∈ Finset.univ.filter (fun ee ↦ (shiftPairSupport ee).card = 0), term ee = 1 := by
    rw [filter_shiftPairSupport_card_zero, Finset.sum_singleton]
    have hS0 : shiftPairSupport (fun _ : Fin t ↦ (0 : Fin 2), fun _ : Fin t ↦ (0 : Fin 2)) = ∅ := by
      simp [shiftPairSupport]
    simp [term, hS0, localBetaPrime_empty (oneCoordForm t) W b₀ 1 (-h) hp.ne_zero]
  have h1 : ∑ ee ∈ Finset.univ.filter (fun ee ↦ (shiftPairSupport ee).card = 1), term ee ≤
      3 * (t : ℝ) * (p : ℝ) ^ (-(1 + σ)) := by
    rw [sum_filter_shiftPairSupport_card_one]
    have hle_i : ∀ i : Fin t,
        ∑ ee ∈ Finset.univ.filter (fun ee ↦ shiftPairSupport ee = {i}), term ee ≤
          3 * (p : ℝ) ^ (-(1 + σ)) := by
      intro i
      have hbeta : localBetaPrime (oneCoordForm t) W b₀ 1 (-h) p {i} = (p : ℝ)⁻¹ :=
        localBetaPrime_singleton (L := 1) (oneCoordForm t) b₀ 1 (-h) hp hpW i
          (oneCoordForm_nz i) (oneCoordForm_le i) hp.one_lt
      have hsub3 : (Finset.univ.filter (fun ee ↦ shiftPairSupport ee = {i})).card ≤ 3 := by
        rw [filter_shiftPairSupport_eq_singleton i]
        exact le_trans (Finset.card_insert_le _ _)
          (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)
      have hterm_le : ∀ ee ∈ Finset.univ.filter (fun ee ↦ shiftPairSupport ee = {i}),
          term ee ≤ (p : ℝ) ^ (-(1 + σ)) := by
        intro ee hee
        have hSe := (Finset.mem_filter.mp hee).2
        simp only [term, hSe, hbeta]
        have hprod_eq :
            ∏ j : Fin t, (if ee.1 j = 1 then (p : ℝ) ^ (-(z j).re) else 1) *
              (if ee.2 j = 1 then (p : ℝ) ^ (-(z' j).re) else 1) =
            (if ee.1 i = 1 then (p : ℝ) ^ (-(z i).re) else 1) *
              (if ee.2 i = 1 then (p : ℝ) ^ (-(z' i).re) else 1) := by
          refine Finset.prod_eq_single i (fun j _ hji ↦ ?_)
            (fun hm ↦ (hm (Finset.mem_univ i)).elim)
          have hj : j ∉ shiftPairSupport ee := by rw [hSe]; simp [hji]
          simp only [shiftPairSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
          simp [hj.1, hj.2]
        rw [hprod_eq]
        have hi_in : ee.1 i = 1 ∨ ee.2 i = 1 := by
          have : i ∈ shiftPairSupport ee := by rw [hSe]; exact Finset.mem_singleton_self i
          exact (Finset.mem_filter.mp this).2
        have hpz : (p : ℝ) ^ (-(z i).re) ≤ (p : ℝ) ^ (-σ) :=
          Real.rpow_le_rpow_of_exponent_le hp_ge1 (neg_le_neg (hz i))
        have hpz' : (p : ℝ) ^ (-(z' i).re) ≤ (p : ℝ) ^ (-σ) :=
          Real.rpow_le_rpow_of_exponent_le hp_ge1 (neg_le_neg (hz' i))
        have hpz_le1 : (p : ℝ) ^ (-(z i).re) ≤ 1 :=
          (Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith [hz i])).trans_eq (Real.rpow_zero _)
        have hpz'_le1 : (p : ℝ) ^ (-(z' i).re) ≤ 1 :=
          (Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith [hz' i])).trans_eq
            (Real.rpow_zero _)
        have hfac_le : (if ee.1 i = 1 then (p : ℝ) ^ (-(z i).re) else 1) *
            (if ee.2 i = 1 then (p : ℝ) ^ (-(z' i).re) else 1) ≤ (p : ℝ) ^ (-σ) := by
          rcases hi_in with h1 | h2
          · simp only [h1, ↓reduceIte]
            by_cases h2' : ee.2 i = 1
            · simp only [h2', ↓reduceIte]
              exact (mul_le_mul_of_nonneg_left hpz'_le1 (by positivity)).trans
                ((mul_one _).trans_le hpz)
            · simp [h2', hpz]
          · simp only [h2, ↓reduceIte]
            by_cases h1' : ee.1 i = 1
            · simp only [h1', ↓reduceIte]
              exact (mul_le_mul_of_nonneg_right hpz_le1 (by positivity)).trans
                ((one_mul _).trans_le hpz')
            · simp [h1', hpz']
        have hpow_eq : (p : ℝ)⁻¹ * (p : ℝ) ^ (-σ) = (p : ℝ) ^ (-(1 + σ)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hp_pos]; congr 1; ring
        rw [← hpow_eq]
        exact mul_le_mul_of_nonneg_left hfac_le (by positivity)
      calc ∑ ee ∈ Finset.univ.filter (fun ee ↦ shiftPairSupport ee = {i}), term ee
          ≤ ∑ _ee ∈ Finset.univ.filter (fun ee ↦ shiftPairSupport ee = {i}),
              (p : ℝ) ^ (-(1 + σ)) := Finset.sum_le_sum hterm_le
        _ ≤ 3 * (p : ℝ) ^ (-(1 + σ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsub3) (by positivity)
    calc ∑ i : Fin t, ∑ ee ∈ Finset.univ.filter (fun ee ↦ shiftPairSupport ee = {i}), term ee
        ≤ ∑ _i : Fin t, 3 * (p : ℝ) ^ (-(1 + σ)) := Finset.sum_le_sum fun i _ ↦ hle_i i
      _ = 3 * (t : ℝ) * (p : ℝ) ^ (-(1 + σ)) := by simp; ring
  set b_p : ℝ := if p ∈ shiftDiffPrimeSet w h then (p : ℝ)⁻¹ else ((p : ℝ) ^ 2)⁻¹
  have hb_p_nn : 0 ≤ b_p := by dsimp [b_p]; split_ifs <;> positivity
  have h2 : ∑ ee ∈ Finset.univ.filter (fun ee ↦ 2 ≤ (shiftPairSupport ee).card), term ee ≤
      (4 : ℝ) ^ t * b_p := by
    have hterm_le : ∀ ee ∈ Finset.univ.filter (fun ee ↦ 2 ≤ (shiftPairSupport ee).card),
        term ee ≤ b_p := by
      intro ee hee
      have hcard := (Finset.mem_filter.mp hee).2
      have hbeta : localBetaPrime (oneCoordForm t) W b₀ 1 (-h) p (shiftPairSupport ee) ≤ b_p := by
        dsimp only [b_p]
        split_ifs with hmem
        · exact localBetaPrime_shift_le_inv h hp hpW (Finset.card_pos.mp (by omega))
        · rw [localBetaPrime_shift_eq_zero hh hW_dvd hp hpW hmem hcard]; positivity
      have hprod_le1 : ∏ i : Fin t, (if ee.1 i = 1 then (p : ℝ) ^ (-(z i).re) else 1) *
          (if ee.2 i = 1 then (p : ℝ) ^ (-(z' i).re) else 1) ≤ 1 := by
        refine Finset.prod_le_one₀ (fun i _ ↦ by split_ifs <;> positivity) fun i _ ↦ ?_
        have ha : (if ee.1 i = 1 then (p : ℝ) ^ (-(z i).re) else 1) ≤ 1 := by
          split_ifs
          · exact (Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith [hz i])).trans_eq
              (Real.rpow_zero _)
          · exact le_rfl
        have hb : (if ee.2 i = 1 then (p : ℝ) ^ (-(z' i).re) else 1) ≤ 1 := by
          split_ifs
          · exact (Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith [hz' i])).trans_eq
              (Real.rpow_zero _)
          · exact le_rfl
        have hb_nn : 0 ≤ (if ee.2 i = 1 then (p : ℝ) ^ (-(z' i).re) else 1) := by
          split_ifs <;> positivity
        nlinarith
      calc term ee ≤ localBetaPrime (oneCoordForm t) W b₀ 1 (-h) p (shiftPairSupport ee) * 1 :=
            mul_le_mul_of_nonneg_left hprod_le1 (localBetaPrime_nonneg _ _ _ _ _ _ _)
        _ = localBetaPrime (oneCoordForm t) W b₀ 1 (-h) p (shiftPairSupport ee) := mul_one _
        _ ≤ b_p := hbeta
    calc ∑ ee ∈ Finset.univ.filter (fun ee ↦ 2 ≤ (shiftPairSupport ee).card), term ee
        ≤ ∑ _ee ∈ Finset.univ.filter (fun ee ↦ 2 ≤ (shiftPairSupport ee).card), b_p :=
          Finset.sum_le_sum hterm_le
      _ ≤ (4 : ℝ) ^ t * b_p := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hle : (Finset.univ.filter (fun ee : (Fin t → Fin 2) × (Fin t → Fin 2) ↦
              2 ≤ (shiftPairSupport ee).card)).card ≤ 4 ^ t := by
            rw [← card_fin2_pairs' t]; exact Finset.card_filter_le _ _
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hb_p_nn
  set x : ℝ := (p : ℝ) ^ (-(1 + σ))
  set y : ℝ := (4 : ℝ) ^ t * b_p
  have hx_nn : 0 ≤ x := by positivity
  have hx_lt1 : x < 1 := rpow_neg_one_add_lt_one' hp.one_lt hσ
  have h1mx_pos : 0 < 1 - x := sub_pos.mpr hx_lt1
  have hbern : 1 + 3 * (t : ℝ) * x ≤ (1 + x) ^ (3 * t) := by
    have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ x) (3 * t)
    simpa [Nat.cast_mul] using hb
  have h1px_ge1 : (1 : ℝ) ≤ (1 + x) ^ (3 * t) := one_le_pow₀ (by linarith)
  have hinv : 1 + x ≤ (1 - x)⁻¹ := by rw [← one_div, le_div_iff₀ h1mx_pos]; nlinarith
  have hy_exp : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hy_nn : 0 ≤ y := mul_nonneg (by positivity) hb_p_nn
  calc _ ≤ 1 + 3 * (t : ℝ) * x + y := by linarith
    _ ≤ (1 + x) ^ (3 * t) * (1 + y) := by nlinarith
    _ ≤ (1 - x)⁻¹ ^ (3 * t) * Real.exp y :=
        mul_le_mul (pow_le_pow_left₀ (by linarith) hinv _) hy_exp (by positivity) (by positivity)

private lemma norm_prod_inv_one_sub_le' {σ : ℝ} (hσ : 0 < σ) (K : ℕ) :
    ∏ p ∈ Nat.primesBelow K, (1 - (p : ℝ) ^ (-(1 + σ)))⁻¹ ≤ 1 + σ + σ⁻¹ := by
  have hge1 : ∀ n, ∀ p ∈ Nat.primesBelow n, 1 ≤ (1 - (p : ℝ) ^ (-(1 + σ)))⁻¹ := by
    intro n p hp
    have hpr := Nat.prime_of_mem_primesBelow hp
    have hlt1 := rpow_neg_one_add_lt_one' hpr.one_lt hσ
    have hle1 : 1 - (p : ℝ) ^ (-(1 + σ)) ≤ 1 := by
      linarith [show (0 : ℝ) ≤ (p : ℝ) ^ (-(1 + σ)) by positivity]
    exact (one_le_inv₀ (sub_pos.mpr hlt1)).mpr hle1
  have hmono : ∀ n ≥ K,
      ∏ p ∈ Nat.primesBelow K, (1 - (p : ℝ) ^ (-(1 + σ)))⁻¹ ≤
        ∏ p ∈ Nat.primesBelow n, (1 - (p : ℝ) ^ (-(1 + σ)))⁻¹ := by
    intro n hn
    have hsub : Nat.primesBelow K ⊆ Nat.primesBelow n := Nat.primesBelow_mono hn
    rw [← Finset.prod_sdiff hsub]
    have h1 : 1 ≤ ∏ p ∈ Nat.primesBelow n \ Nat.primesBelow K,
        (1 - (p : ℝ) ^ (-(1 + σ)))⁻¹ := by
      simpa using Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one)
        (fun p hp ↦ hge1 n p (Finset.mem_sdiff.mp hp).1)
    have h2 : 0 ≤ ∏ p ∈ Nat.primesBelow K, (1 - (p : ℝ) ^ (-(1 + σ)))⁻¹ :=
      Finset.prod_nonneg fun p hp ↦ zero_le_one.trans (hge1 K p hp)
    nlinarith
  have hre : 1 < (1 + (σ : ℂ)).re := by simp [hσ]
  have htend_C := riemannZeta_eulerProduct hre
  have htend_R : Tendsto (fun n ↦ ∏ p ∈ Nat.primesBelow n, (1 - (p : ℝ) ^ (-(1 + σ)))⁻¹)
      atTop (𝓝 ‖riemannZeta (1 + (σ : ℂ))‖) := by
    refine htend_C.norm.congr fun n ↦ ?_
    rw [norm_prod]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpr := Nat.prime_of_mem_primesBelow hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    have hexp : -(1 + (σ : ℂ)) = ((-(1 + σ) : ℝ) : ℂ) := by push_cast; rfl
    have hcpow : (p : ℂ) ^ (-(1 + (σ : ℂ))) = ((p : ℝ) ^ (-(1 + σ)) : ℝ) := by
      rw [← Complex.ofReal_natCast, hexp, ← Complex.ofReal_cpow hp_pos.le]
    rw [hcpow, norm_inv]
    have hlt1 := rpow_neg_one_add_lt_one' hpr.one_lt hσ
    have hsub_C : (1 : ℂ) - ((p : ℝ) ^ (-(1 + σ)) : ℝ) =
        ((1 - (p : ℝ) ^ (-(1 + σ)) : ℝ) : ℂ) := by push_cast; rfl
    rw [hsub_C, Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr hlt1).le]
  have hle_zeta := ge_of_tendsto htend_R (eventually_atTop.mpr ⟨K, hmono⟩)
  have hzeta_le : ‖riemannZeta (1 + (σ : ℂ))‖ ≤ 1 + σ + σ⁻¹ := by
    have h1 := norm_riemannZeta_one_add_sub_inv_le (s := (σ : ℂ)) (by simpa using hσ)
    have hnorm1σ : ‖(1 : ℂ) + (σ : ℂ)‖ = 1 + σ := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    rw [hnorm1σ] at h1
    have htri := norm_sub_norm_le (riemannZeta (1 + (σ : ℂ))) ((σ : ℂ)⁻¹)
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hσ.le] at htri
    linarith
  exact hle_zeta.trans hzeta_le

private lemma mem_sqfreePairFinset_of_mem_finset' {t : ℕ}
    {s : Finset ((Fin t → ℕ) × (Fin t → ℕ))}
    {dd : (Fin t → ℕ) × (Fin t → ℕ)} {K : ℕ}
    (hdds : dd ∈ s) (hsq : ∀ i, Squarefree (dd.1 i) ∧ Squarefree (dd.2 i))
    (hK : 1 + s.sup (fun dd ↦ Finset.univ.sup fun i : Fin t ↦ max (dd.1 i) (dd.2 i)) ≤ K) :
    dd ∈ sqfreePairFinset (Nat.primesBelow K) t := by
  rw [mem_sqfreePairFinset_iff (fun p hp ↦ Nat.prime_of_mem_primesBelow hp)]
  refine ⟨hsq, fun i ↦ ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩⟩
  · refine Nat.mem_primesBelow.mpr ⟨?_, Nat.prime_of_mem_primeFactors hp⟩
    have h1 : p ≤ dd.1 i := Nat.le_of_mem_primeFactors hp
    have h2 : dd.1 i ≤ Finset.univ.sup fun j : Fin t ↦ max (dd.1 j) (dd.2 j) :=
      le_trans (le_max_left _ _)
        (Finset.le_sup (f := fun j : Fin t ↦ max (dd.1 j) (dd.2 j)) (Finset.mem_univ i))
    have h3 : Finset.univ.sup (fun j : Fin t ↦ max (dd.1 j) (dd.2 j)) ≤
        s.sup fun dd ↦ Finset.univ.sup fun j : Fin t ↦ max (dd.1 j) (dd.2 j) :=
      Finset.le_sup (f := fun dd ↦ Finset.univ.sup fun j : Fin t ↦ max (dd.1 j) (dd.2 j)) hdds
    omega
  · refine Nat.mem_primesBelow.mpr ⟨?_, Nat.prime_of_mem_primeFactors hp⟩
    have h1 : p ≤ dd.2 i := Nat.le_of_mem_primeFactors hp
    have h2 : dd.2 i ≤ Finset.univ.sup fun j : Fin t ↦ max (dd.1 j) (dd.2 j) :=
      le_trans (le_max_right _ _)
        (Finset.le_sup (f := fun j : Fin t ↦ max (dd.1 j) (dd.2 j)) (Finset.mem_univ i))
    have h3 : Finset.univ.sup (fun j : Fin t ↦ max (dd.1 j) (dd.2 j)) ≤
        s.sup fun dd ↦ Finset.univ.sup fun j : Fin t ↦ max (dd.1 j) (dd.2 j) :=
      Finset.le_sup (f := fun dd ↦ Finset.univ.sup fun j : Fin t ↦ max (dd.1 j) (dd.2 j)) hdds
    omega

private lemma sum_norm_sqfree_shift_le {t w W b₀ : ℕ} {h : Fin t → ℤ}
    (hh : Function.Injective h) (hW_dvd : ∀ r, r.Prime → r ≤ w → r ∣ W)
    (hbW : Nat.Coprime b₀ W) {σ : ℝ} (hσ : 0 < σ) {z z' : Fin t → ℂ}
    (hz : ∀ i, σ ≤ (z i).re) (hz' : ∀ i, σ ≤ (z' i).re) (K : ℕ) :
    ∑ dd ∈ sqfreePairFinset (Nat.primesBelow K) t,
        ‖sieveDirichletTerm (oneCoordForm t) W b₀ 1 (-h) z z' dd‖ ≤
      (1 + σ + σ⁻¹) ^ (3 * t) *
        Real.exp ((4 : ℝ) ^ t + (4 : ℝ) ^ t * shiftSingularSum w h) := by
  rw [sum_norm_sqfree_eq_prod _ W b₀ 1 (-h) z z' (fun p hp ↦ Nat.prime_of_mem_primesBelow hp)]
  let b_fn : ℕ → ℝ := fun p ↦ if p ∈ shiftDiffPrimeSet w h then (p : ℝ)⁻¹ else ((p : ℝ) ^ 2)⁻¹
  have hfac : ∀ p ∈ Nat.primesBelow K,
      (∑ e : Fin t → Fin 2, ∑ e' : Fin t → Fin 2,
        localBetaPrime (oneCoordForm t) W b₀ 1 (-h) p
          (Finset.univ.filter fun i : Fin t ↦ e i = 1 ∨ e' i = 1) *
          ∏ i : Fin t, (if e i = 1 then (p : ℝ) ^ (-(z i).re) else 1) *
            (if e' i = 1 then (p : ℝ) ^ (-(z' i).re) else 1)) ≤
      (1 - (p : ℝ) ^ (-(1 + σ)))⁻¹ ^ (3 * t) * Real.exp ((4 : ℝ) ^ t * b_fn p) := by
    intro p hp
    have hpr := Nat.prime_of_mem_primesBelow hp
    by_cases hpW : p ∣ W
    · have h1 : (∑ e : Fin t → Fin 2, ∑ e' : Fin t → Fin 2,
          localBetaPrime (oneCoordForm t) W b₀ 1 (-h) p
            (Finset.univ.filter fun i : Fin t ↦ e i = 1 ∨ e' i = 1) *
            ∏ i : Fin t, (if e i = 1 then (p : ℝ) ^ (-(z i).re) else 1) *
              (if e' i = 1 then (p : ℝ) ^ (-(z' i).re) else 1)) = 1 := by
        rw [Finset.sum_eq_single (fun _ : Fin t ↦ (0 : Fin 2))]
        · rw [Finset.sum_eq_single (fun _ : Fin t ↦ (0 : Fin 2))]
          · simp [localBetaPrime_empty (oneCoordForm t) W b₀ 1 (-h) hpr.ne_zero]
          · intro e' _ he'
            have hne : (Finset.univ.filter fun i : Fin t ↦
                (0 : Fin 2) = 1 ∨ e' i = 1).Nonempty := by
              have hex : ∃ i, e' i ≠ 0 := by
                by_contra hall; push Not at hall; exact he' (funext hall)
              obtain ⟨i, hi⟩ := hex
              exact ⟨i, Finset.mem_filter.mpr
                ⟨Finset.mem_univ i, Or.inr (fin2_eq_one_of_ne_zero' hi)⟩⟩
            rw [localBetaPrime_of_dvd_W (oneCoordForm t) 1 (-h) hpr hpW hbW hne]
            simp
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro e _ he
          refine Finset.sum_eq_zero fun e' _ ↦ ?_
          have hne : (Finset.univ.filter fun i : Fin t ↦ e i = 1 ∨ e' i = 1).Nonempty := by
            have hex : ∃ i, e i ≠ 0 := by
              by_contra hall; push Not at hall; exact he (funext hall)
            obtain ⟨i, hi⟩ := hex
            exact ⟨i, Finset.mem_filter.mpr
              ⟨Finset.mem_univ i, Or.inl (fin2_eq_one_of_ne_zero' hi)⟩⟩
          rw [localBetaPrime_of_dvd_W (oneCoordForm t) 1 (-h) hpr hpW hbW hne]
          simp
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [h1]
      have hlt1 := rpow_neg_one_add_lt_one' hpr.one_lt hσ
      have hge1 : 1 ≤ (1 - (p : ℝ) ^ (-(1 + σ)))⁻¹ :=
        (one_le_inv₀ (sub_pos.mpr hlt1)).mpr
          (by linarith [show (0 : ℝ) ≤ (p : ℝ) ^ (-(1 + σ)) by positivity])
      have hpow1 : 1 ≤ (1 - (p : ℝ) ^ (-(1 + σ)))⁻¹ ^ (3 * t) := one_le_pow₀ hge1
      have hbp_nn : 0 ≤ b_fn p := by dsimp [b_fn]; split_ifs <;> positivity
      have hexp1 : 1 ≤ Real.exp ((4 : ℝ) ^ t * b_fn p) :=
        Real.one_le_exp (mul_nonneg (by positivity) hbp_nn)
      nlinarith
    · exact localNormFactor_shift_le hh hW_dvd hpr hpW hσ hz hz'
  have hsum_bp : ∑ p ∈ Nat.primesBelow K, b_fn p ≤ 1 + shiftSingularSum w h := by
    have hle_pt : ∀ p ∈ Nat.primesBelow K,
        b_fn p ≤ ((p : ℝ) ^ 2)⁻¹ +
          (if p ∈ shiftDiffPrimeSet w h then (p : ℝ)⁻¹ else 0) := by
      intro p _
      dsimp only [b_fn]
      split_ifs
      · linarith [show (0 : ℝ) ≤ ((p : ℝ) ^ 2)⁻¹ by positivity]
      · simp
    have hsub_sum : ∑ p ∈ Nat.primesBelow K,
          (if p ∈ shiftDiffPrimeSet w h then (p : ℝ)⁻¹ else 0) ≤ shiftSingularSum w h := by
      rw [← Finset.sum_filter, shiftSingularSum_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun p hp ↦ (Finset.mem_filter.mp hp).2) (fun _ _ _ ↦ by positivity)
    calc ∑ p ∈ Nat.primesBelow K, b_fn p
        ≤ ∑ p ∈ Nat.primesBelow K, (((p : ℝ) ^ 2)⁻¹ +
            (if p ∈ shiftDiffPrimeSet w h then (p : ℝ)⁻¹ else 0)) :=
          Finset.sum_le_sum hle_pt
      _ = (∑ p ∈ Nat.primesBelow K, ((p : ℝ) ^ 2)⁻¹) +
            ∑ p ∈ Nat.primesBelow K, (if p ∈ shiftDiffPrimeSet w h then (p : ℝ)⁻¹ else 0) :=
          Finset.sum_add_distrib
      _ ≤ 1 + shiftSingularSum w h := add_le_add (sum_inv_sq_primesBelow_le_one' K) hsub_sum
  calc ∏ p ∈ Nat.primesBelow K, _
      ≤ ∏ p ∈ Nat.primesBelow K,
          ((1 - (p : ℝ) ^ (-(1 + σ)))⁻¹ ^ (3 * t) * Real.exp ((4 : ℝ) ^ t * b_fn p)) :=
        Finset.prod_le_prod₀
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (localBetaPrime_nonneg _ _ _ _ _ _ _)
              (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> positivity)) hfac
    _ = (∏ p ∈ Nat.primesBelow K, (1 - (p : ℝ) ^ (-(1 + σ)))⁻¹) ^ (3 * t) *
          Real.exp ((4 : ℝ) ^ t * ∑ p ∈ Nat.primesBelow K, b_fn p) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow, ← Real.exp_sum, ← Finset.mul_sum]
    _ ≤ (1 + σ + σ⁻¹) ^ (3 * t) *
          Real.exp ((4 : ℝ) ^ t + (4 : ℝ) ^ t * shiftSingularSum w h) := by
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        · refine pow_le_pow_left₀ (Finset.prod_nonneg fun p hp ↦ ?_)
            (norm_prod_inv_one_sub_le' hσ K) _
          exact inv_nonneg.mpr
            (sub_pos.mpr (rpow_neg_one_add_lt_one' (Nat.prime_of_mem_primesBelow hp).one_lt hσ)).le
        · refine Real.exp_le_exp.mpr ?_
          have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ t := by positivity
          nlinarith

/-- Absolute summability of `sieveDirichletTerm` for pairwise distinct one-variable shifts on
$\mathrm{Re}(z_i), \mathrm{Re}(z'_i) \ge \sigma > 0$. -/
theorem summable_norm_sieveDirichletTerm_shift {t w W b₀ : ℕ} {h : Fin t → ℤ}
    (hh : Function.Injective h) (hW_dvd : ∀ r, r.Prime → r ≤ w → r ∣ W)
    (hbW : Nat.Coprime b₀ W) {σ : ℝ} (hσ : 0 < σ) {z z' : Fin t → ℂ}
    (hz : ∀ i, σ ≤ (z i).re) (hz' : ∀ i, σ ≤ (z' i).re) :
    Summable fun dd ↦ ‖sieveDirichletTerm (oneCoordForm t) W b₀ 1 (-h) z z' dd‖ := by
  refine summable_of_sum_le (fun _ ↦ norm_nonneg _)
    (c := (1 + σ + σ⁻¹) ^ (3 * t) *
      Real.exp ((4 : ℝ) ^ t + (4 : ℝ) ^ t * shiftSingularSum w h)) fun s ↦ ?_
  have hsub : ∑ dd ∈ s, ‖sieveDirichletTerm (oneCoordForm t) W b₀ 1 (-h) z z' dd‖ ≤
      ∑ dd ∈ sqfreePairFinset
        (Nat.primesBelow
          (1 + s.sup fun dd ↦ Finset.univ.sup fun i : Fin t ↦ max (dd.1 i) (dd.2 i))) t,
        ‖sieveDirichletTerm (oneCoordForm t) W b₀ 1 (-h) z z' dd‖ := by
    rw [← Finset.sum_filter_add_sum_filter_not s
      (fun dd ↦ ∀ i, Squarefree (dd.1 i) ∧ Squarefree (dd.2 i))]
    have hzero : ∑ dd ∈ s.filter (fun dd ↦ ¬ ∀ i, Squarefree (dd.1 i) ∧ Squarefree (dd.2 i)),
        ‖sieveDirichletTerm (oneCoordForm t) W b₀ 1 (-h) z z' dd‖ = 0 :=
      Finset.sum_eq_zero fun dd hdd ↦ by
        rw [sieveDirichletTerm_of_not_squarefree _ W b₀ 1 (-h) z z' (Finset.mem_filter.mp hdd).2,
          norm_zero]
    rw [hzero, add_zero]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun dd hdd ↦ mem_sqfreePairFinset_of_mem_finset' (Finset.mem_filter.mp hdd).1
        (Finset.mem_filter.mp hdd).2 le_rfl) fun _ _ _ ↦ norm_nonneg _
  exact hsub.trans (sum_norm_sqfree_shift_le hh hW_dvd hbW hσ hz hz' _)

/-- Global upper bound on `sieveDirichletSum` for pairwise distinct one-variable shifts,
incorporating the singular-series factor $\exp(4^t \cdot \mathrm{shiftSingularSum}(w, h))$. -/
theorem norm_sieveDirichletSum_shift_le {t w W b₀ : ℕ} {h : Fin t → ℤ}
    (hh : Function.Injective h) (hW_dvd : ∀ r, r.Prime → r ≤ w → r ∣ W)
    (hbW : Nat.Coprime b₀ W) {σ : ℝ} (hσ : 0 < σ) {z z' : Fin t → ℂ}
    (hz : ∀ i, σ ≤ (z i).re) (hz' : ∀ i, σ ≤ (z' i).re) :
    ‖sieveDirichletSum (oneCoordForm t) W b₀ 1 (-h) z z'‖ ≤
      (1 + σ + σ⁻¹) ^ (3 * t) *
        Real.exp ((4 : ℝ) ^ t + (4 : ℝ) ^ t * shiftSingularSum w h) := by
  have hsum := summable_norm_sieveDirichletTerm_shift hh hW_dvd hbW hσ hz hz'
  rw [sieveDirichletSum_def]
  refine (norm_tsum_le_tsum_norm hsum).trans
    (le_of_tendsto hsum.hasSum (eventually_atTop.mpr ⟨∅, fun s _ ↦ ?_⟩))
  rw [← Finset.sum_filter_add_sum_filter_not s
    (fun dd ↦ ∀ i, Squarefree (dd.1 i) ∧ Squarefree (dd.2 i))]
  have hzero : ∑ dd ∈ s.filter (fun dd ↦ ¬ ∀ i, Squarefree (dd.1 i) ∧ Squarefree (dd.2 i)),
      ‖sieveDirichletTerm (oneCoordForm t) W b₀ 1 (-h) z z' dd‖ = 0 :=
    Finset.sum_eq_zero fun dd hdd ↦ by
      rw [sieveDirichletTerm_of_not_squarefree _ W b₀ 1 (-h) z z' (Finset.mem_filter.mp hdd).2,
        norm_zero]
  rw [hzero, add_zero]
  exact (Finset.sum_le_sum_of_subset_of_nonneg
    (fun dd hdd ↦ mem_sqfreePairFinset_of_mem_finset' (Finset.mem_filter.mp hdd).1
      (Finset.mem_filter.mp hdd).2 le_rfl) fun _ _ _ ↦ norm_nonneg _).trans
    (sum_norm_sqfree_shift_le hh hW_dvd hbW hσ hz hz' _)

/-- Convergence of finite Euler products to `sieveDirichletSum` for pairwise distinct
one-variable shifts. -/
theorem tendsto_prod_localEulerFactor_shift {t w W b₀ : ℕ} {h : Fin t → ℤ}
    (hh : Function.Injective h) (hW_dvd : ∀ r, r.Prime → r ≤ w → r ∣ W)
    (hbW : Nat.Coprime b₀ W) {σ : ℝ} (hσ : 0 < σ) {z z' : Fin t → ℂ}
    (hz : ∀ i, σ ≤ (z i).re) (hz' : ∀ i, σ ≤ (z' i).re) :
    Tendsto (fun K ↦ ∏ p ∈ Nat.primesBelow K,
        localEulerFactor (oneCoordForm t) W b₀ 1 (-h) p z z')
      atTop (𝓝 (sieveDirichletSum (oneCoordForm t) W b₀ 1 (-h) z z')) := by
  have hsum := (summable_norm_sieveDirichletTerm_shift hh hW_dvd hbW hσ hz hz').of_norm
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hhas := hsum.hasSum
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hhas
  obtain ⟨F, hF⟩ := hhas ε hε
  let K₀ : ℕ := 1 + F.sup fun dd ↦ Finset.univ.sup fun i : Fin t ↦ max (dd.1 i) (dd.2 i)
  refine ⟨K₀, fun K hK ↦ ?_⟩
  rw [← sum_sqfree_eq_prod_localEulerFactor _ W b₀ 1 (-h) z z'
    (fun p hp ↦ Nat.prime_of_mem_primesBelow hp)]
  set S := sqfreePairFinset (Nat.primesBelow K) t
  have heq : ∑ dd ∈ S, sieveDirichletTerm (oneCoordForm t) W b₀ 1 (-h) z z' dd =
      ∑ dd ∈ S ∪ F, sieveDirichletTerm (oneCoordForm t) W b₀ 1 (-h) z z' dd := by
    refine Finset.sum_subset Finset.subset_union_left fun dd hdd hnot ↦ ?_
    have hddF : dd ∈ F := (Finset.mem_union.mp hdd).resolve_left hnot
    by_contra hnz_term
    have hsq : ∀ i, Squarefree (dd.1 i) ∧ Squarefree (dd.2 i) := by
      by_contra hnsq
      exact hnz_term (sieveDirichletTerm_of_not_squarefree _ W b₀ 1 (-h) z z' hnsq)
    exact hnot (mem_sqfreePairFinset_of_mem_finset' hddF hsq hK)
  rw [heq, sieveDirichletSum_def]
  exact hF (S ∪ F) Finset.subset_union_right

/-- Exact multivariate Fourier–Laplace integral representation of the truncated sieve sum for
pairwise distinct one-variable shifts. -/
theorem sum_localBeta_gyCutoff_shift_eq_integral {t m w W b₀ R : ℕ} {h : Fin t → ℤ}
    (hh : Function.Injective h) (hm : 1 ≤ m) (hR : 2 ≤ R)
    (hW_dvd : ∀ r, r.Prime → r ≤ w → r ∣ W) (hbW : Nat.Coprime b₀ W) :
    ∑ dd ∈ (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R) ×ˢ
        (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R),
      (localBeta (oneCoordForm t) W b₀ 1 (-h) dd.1 dd.2 : ℂ) *
        ∏ i : Fin t,
          ((ArithmeticFunction.moebius (dd.1 i) : ℂ) *
            (gyCutoff m (Real.log (dd.1 i : ℝ) / Real.log (R : ℝ)) : ℂ)) *
          ((ArithmeticFunction.moebius (dd.2 i) : ℂ) *
            (gyCutoff m (Real.log (dd.2 i : ℝ) / Real.log (R : ℝ)) : ℂ)) =
    ∫ ξ : Fin t → ℝ × ℝ,
      (∏ i : Fin t, gyWeight m (ξ i).1 * gyWeight m (ξ i).2) *
        sieveDirichletSum (oneCoordForm t) W b₀ 1 (-h)
          (fun i ↦ gyScaledFreq R (ξ i).1) (fun i ↦ gyScaledFreq R (ξ i).2) := by
  have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  set σ : ℝ := (Real.log (R : ℝ))⁻¹
  have hσ : 0 < σ := inv_pos.mpr hlogR
  let F : ((Fin t → ℕ) × (Fin t → ℕ)) → (Fin t → ℝ × ℝ) → ℂ := fun dd ξ ↦
    (∏ i : Fin t, gyWeight m (ξ i).1 * gyWeight m (ξ i).2) *
      sieveDirichletTerm (oneCoordForm t) W b₀ 1 (-h)
        (fun i ↦ gyScaledFreq R (ξ i).1) (fun i ↦ gyScaledFreq R (ξ i).2) dd
  let G : ((Fin t → ℕ) × (Fin t → ℕ)) → ℂ := fun dd ↦
    (localBeta (oneCoordForm t) W b₀ 1 (-h) dd.1 dd.2 : ℂ) *
      ∏ i : Fin t,
        ((ArithmeticFunction.moebius (dd.1 i) : ℂ) *
          (gyCutoff m (Real.log (dd.1 i : ℝ) / Real.log (R : ℝ)) : ℂ)) *
        ((ArithmeticFunction.moebius (dd.2 i) : ℂ) *
          (gyCutoff m (Real.log (dd.2 i : ℝ) / Real.log (R : ℝ)) : ℂ))
  have hterm_eq : ∀ dd : (Fin t → ℕ) × (Fin t → ℕ), G dd = ∫ ξ : Fin t → ℝ × ℝ, F dd ξ := by
    intro dd
    by_cases hsq : ∀ i, Squarefree (dd.1 i) ∧ Squarefree (dd.2 i)
    · let fac : Fin t → ℝ × ℝ → ℂ := fun i p ↦
        ((ArithmeticFunction.moebius (dd.1 i) : ℂ) *
          (gyWeight m p.1 * (dd.1 i : ℂ) ^ (-gyScaledFreq R p.1))) *
        ((ArithmeticFunction.moebius (dd.2 i) : ℂ) *
          (gyWeight m p.2 * (dd.2 i : ℂ) ^ (-gyScaledFreq R p.2)))
      have hF_rew : ∀ ξ : Fin t → ℝ × ℝ, F dd ξ =
          (localBeta (oneCoordForm t) W b₀ 1 (-h) dd.1 dd.2 : ℂ) *
            ∏ i : Fin t, fac i (ξ i) := fun ξ ↦ by
        simp only [F, fac, sieveDirichletTerm_def]
        rw [mul_left_comm, ← Finset.prod_mul_distrib]
        exact congrArg _ (Finset.prod_congr rfl fun _ _ ↦ by ring)
      simp_rw [hF_rew]
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_fintype_prod_volume_eq_prod (E := fun _ : Fin t ↦ ℝ × ℝ) fac]
      dsimp only [G]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hpair : ∫ p : ℝ × ℝ, fac i p =
          (∫ x : ℝ, (ArithmeticFunction.moebius (dd.1 i) : ℂ) *
            (gyWeight m x * (dd.1 i : ℂ) ^ (-gyScaledFreq R x))) *
          (∫ y : ℝ, (ArithmeticFunction.moebius (dd.2 i) : ℂ) *
            (gyWeight m y * (dd.2 i : ℂ) ^ (-gyScaledFreq R y))) :=
        MeasureTheory.integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
          (fun x : ℝ ↦ (ArithmeticFunction.moebius (dd.1 i) : ℂ) *
            (gyWeight m x * (dd.1 i : ℂ) ^ (-gyScaledFreq R x)))
          (fun y : ℝ ↦ (ArithmeticFunction.moebius (dd.2 i) : ℂ) *
            (gyWeight m y * (dd.2 i : ℂ) ^ (-gyScaledFreq R y)))
      rw [hpair, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        ← gyCutoff_log_div_eq_integral hm hR (Nat.pos_of_ne_zero (hsq i).1.ne_zero),
        ← gyCutoff_log_div_eq_integral hm hR (Nat.pos_of_ne_zero (hsq i).2.ne_zero)]
    · simp [G, F, localBeta_def, hsq,
        sieveDirichletTerm_of_not_squarefree (oneCoordForm t) W b₀ 1 (-h) _ _ hsq]
  set Sfin : Finset ((Fin t → ℕ) × (Fin t → ℕ)) :=
    (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R) ×ˢ
      (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R)
  have hG_zero_outside : ∀ dd, dd ∉ Sfin → G dd = 0 := by
    intro dd hnot
    by_cases hsq : ∀ i, Squarefree (dd.1 i) ∧ Squarefree (dd.2 i)
    · have hpos : ∀ i, 1 ≤ dd.1 i ∧ 1 ≤ dd.2 i := fun i ↦
        ⟨Nat.pos_of_ne_zero (hsq i).1.ne_zero, Nat.pos_of_ne_zero (hsq i).2.ne_zero⟩
      have hex : ∃ i : Fin t, R < dd.1 i ∨ R < dd.2 i := by
        by_contra hall; push Not at hall; apply hnot
        exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
          Finset.mem_Icc.mpr ⟨(hpos i).1, (hall i).1⟩,
          Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ⟨(hpos i).2, (hall i).2⟩⟩
      obtain ⟨i₀, hi₀⟩ := hex
      have hfac0 : ((ArithmeticFunction.moebius (dd.1 i₀) : ℂ) *
            (gyCutoff m (Real.log (dd.1 i₀ : ℝ) / Real.log (R : ℝ)) : ℂ)) *
          ((ArithmeticFunction.moebius (dd.2 i₀) : ℂ) *
            (gyCutoff m (Real.log (dd.2 i₀ : ℝ) / Real.log (R : ℝ)) : ℂ)) = 0 := by
        rcases hi₀ with hgt | hgt
        · have hge1 : 1 ≤ Real.log (dd.1 i₀ : ℝ) / Real.log (R : ℝ) :=
            (le_div_iff₀ hlogR).mpr ((one_mul _).trans_le
              (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hgt.le)))
          simp [gyCutoff_eq_zero_of_ge_one hm hge1]
        · have hge1 : 1 ≤ Real.log (dd.2 i₀ : ℝ) / Real.log (R : ℝ) :=
            (le_div_iff₀ hlogR).mpr ((one_mul _).trans_le
              (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hgt.le)))
          simp [gyCutoff_eq_zero_of_ge_one hm hge1]
      dsimp only [G]
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hfac0, mul_zero]
    · simp [G, localBeta_def, hsq]
  have hnorm_F : ∀ dd ξ, ‖F dd ξ‖ =
      (∏ i : Fin t, ‖gyWeight m (ξ i).1‖ * ‖gyWeight m (ξ i).2‖) *
        ‖sieveDirichletTerm (oneCoordForm t) W b₀ 1 (-h)
          (fun _ ↦ (σ : ℂ)) (fun _ ↦ (σ : ℂ)) dd‖ := by
    intro dd ξ
    by_cases hsq : ∀ i, Squarefree (dd.1 i) ∧ Squarefree (dd.2 i)
    · have hnorm_term : ∀ (z z' : Fin t → ℂ),
          (∀ i, (z i).re = σ ∧ (z' i).re = σ) →
          ‖sieveDirichletTerm (oneCoordForm t) W b₀ 1 (-h) z z' dd‖ =
            localBeta (oneCoordForm t) W b₀ 1 (-h) dd.1 dd.2 *
              ∏ i : Fin t, (dd.1 i : ℝ) ^ (-σ) * (dd.2 i : ℝ) ^ (-σ) := by
        intro z z' hz
        rw [sieveDirichletTerm_def, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (localBeta_nonneg _ _ _ _ _ _ _), norm_prod]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have h1 : ∀ (n : ℕ) (w : ℂ), Squarefree n → w.re = σ →
            ‖(ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-w)‖ = (n : ℝ) ^ (-σ) := by
          intro n w hnsq hw
          rw [norm_mul, ArithmeticFunction.moebius_apply_of_squarefree hnsq]
          simp only [Int.cast_pow, Int.cast_neg, Int.cast_one, norm_pow, norm_neg, norm_one,
            one_pow, one_mul]
          rw [← Complex.ofReal_natCast,
            Complex.norm_cpow_eq_rpow_re_of_pos
              (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnsq.ne_zero)),
            Complex.neg_re, hw]
        rw [norm_mul, h1 _ _ (hsq i).1 (hz i).1, h1 _ _ (hsq i).2 (hz i).2]
      dsimp only [F]
      rw [norm_mul, norm_prod]; simp_rw [norm_mul]
      rw [hnorm_term _ _ (fun i ↦ ⟨gyScaledFreq_re hR _, gyScaledFreq_re hR _⟩),
        hnorm_term _ _ (fun _ ↦ ⟨by simp, by simp⟩)]
    · simp [F, sieveDirichletTerm_of_not_squarefree (oneCoordForm t) W b₀ 1 (-h) _ _ hsq]
  have hF_int : ∀ dd, Integrable (F dd) := by
    intro dd
    refine ((integrable_gyWeight_prod hm t).mul_const
      ‖sieveDirichletTerm (oneCoordForm t) W b₀ 1 (-h)
        (fun _ ↦ (σ : ℂ)) (fun _ ↦ (σ : ℂ)) dd‖).mono' ?_ ?_
    · by_cases hsq : ∀ i, Squarefree (dd.1 i) ∧ Squarefree (dd.2 i)
      · refine Continuous.aestronglyMeasurable ?_
        have hc1 : Continuous fun ξ : Fin t → ℝ × ℝ ↦
            ∏ i : Fin t, gyWeight m (ξ i).1 * gyWeight m (ξ i).2 :=
          continuous_finsetProd _ fun i _ ↦
            ((continuous_gyWeight m).comp
              (continuous_fst.comp (continuous_apply i :
                Continuous fun ξ : Fin t → ℝ × ℝ ↦ ξ i))).mul
              ((continuous_gyWeight m).comp
                (continuous_snd.comp (continuous_apply i :
                  Continuous fun ξ : Fin t → ℝ × ℝ ↦ ξ i)))
        have hc2 : Continuous fun ξ : Fin t → ℝ × ℝ ↦
            sieveDirichletTerm (oneCoordForm t) W b₀ 1 (-h)
              (fun i ↦ gyScaledFreq R (ξ i).1) (fun i ↦ gyScaledFreq R (ξ i).2) dd := by
          simp only [sieveDirichletTerm_def]
          refine continuous_const.mul (continuous_finsetProd _ fun i _ ↦ ?_)
          have h1 := (continuous_natCast_cpow_neg_gyScaledFreq
            (R := R) (Nat.pos_of_ne_zero (hsq i).1.ne_zero)).comp
            (continuous_fst.comp (continuous_apply i : Continuous fun ξ : Fin t → ℝ × ℝ ↦ ξ i))
          have h2 := (continuous_natCast_cpow_neg_gyScaledFreq
            (R := R) (Nat.pos_of_ne_zero (hsq i).2.ne_zero)).comp
            (continuous_snd.comp (continuous_apply i : Continuous fun ξ : Fin t → ℝ × ℝ ↦ ξ i))
          exact (continuous_const.mul h1).mul (continuous_const.mul h2)
        exact hc1.mul hc2
      · have hzero : F dd = 0 := funext fun ξ ↦ by
          simp [F, sieveDirichletTerm_of_not_squarefree (oneCoordForm t) W b₀ 1 (-h) _ _ hsq]
        rw [hzero]; exact aestronglyMeasurable_const
    · filter_upwards with ξ; rw [hnorm_F dd ξ]
  have hF_sum : Summable fun dd ↦ ∫ ξ : Fin t → ℝ × ℝ, ‖F dd ξ‖ := by
    have heq : (fun dd ↦ ∫ ξ : Fin t → ℝ × ℝ, ‖F dd ξ‖) =
        fun dd ↦ (∫ x : ℝ, ‖gyWeight m x‖) ^ (2 * t) *
          ‖sieveDirichletTerm (oneCoordForm t) W b₀ 1 (-h)
            (fun _ ↦ (σ : ℂ)) (fun _ ↦ (σ : ℂ)) dd‖ := by
      ext dd; simp_rw [hnorm_F dd]
      rw [MeasureTheory.integral_mul_const, integral_norm_gyWeight_prod hm t]
    rw [heq]
    exact (summable_norm_sieveDirichletTerm_shift hh hW_dvd hbW hσ
      (fun _ ↦ by simp) (fun _ ↦ by simp)).mul_left _
  have htsum_eq := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hfin_eq : ∑ dd ∈ Sfin, G dd = ∑' dd, G dd := (tsum_eq_sum hG_zero_outside).symm
  rw [hfin_eq]
  simp_rw [hterm_eq]
  rw [htsum_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only [F]; rw [tsum_mul_left, sieveDirichletSum_def]


end Dynamics
