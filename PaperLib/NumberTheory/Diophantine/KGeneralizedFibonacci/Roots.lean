module

public import PaperLib.NumberTheory.AlgebraicIntegers.PisotSalem
public import PaperLib.NumberTheory.Diophantine.KGeneralizedFibonacci.Discriminant
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import TauCeti.NumberTheory.Pisot.Basic

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.Polynomial.Irreducible.Basic
import TauCeti.Analysis.Polynomial.Irreducible.Complex
import TauCeti.Analysis.Polynomial.Order

/-!
# Dominant Root, Root Localization, and Pisot Property of $k$-Generalized Fibonacci Polynomials

This module studies the complex and real roots of the $k$-generalized Fibonacci characteristic
polynomial $g_k(X) = X^k - \sum_{i=0}^{k-1} X^i \in \mathbb{Z}[X]$ for $k \ge 2$.

We construct the dominant real root $\alpha_k = \mathrm{PaperLib.Real.kGenFibDomRoot}\ k \in
(2(1 - 2^{-k}), 2)$ via the intermediate value theorem, prove uniqueness in $(1, \infty)$ using
the monotonicity intervals of $x^k (2 - x)$, localize every other complex root strictly inside the
open unit disk $\{z \in \mathbb{C} : \|z\| < 1\}$ via Rouché's theorem (`TauCeti.rouche_add`),
deduce irreducibility of $g_k$ over $\mathbb{Z}$ and $\mathbb{Q}$, identify $\alpha_k$ as a Pisot
(hence Perron, non-Salem) algebraic integer with minimal polynomial $g_k$, and establish
nonvanishing of the coefficient denominator $2 + (k + 1)(z - 2)$ at all complex roots of $g_k$.

## Main declarations

- `PaperLib.Real.kGenFibDomRoot`, `PaperLib.Real.kGenFibDomRoot_of_lt_two`,
  `PaperLib.Real.kGenFibDomRoot_zero`, `PaperLib.Real.kGenFibDomRoot_one`,
  `PaperLib.Real.kGenFibDomRoot_mem_Ioo`, `PaperLib.Real.three_halves_lt_kGenFibDomRoot`,
  `PaperLib.Real.one_lt_kGenFibDomRoot`, `PaperLib.Real.kGenFibDomRoot_lt_two`,
  `PaperLib.Real.kGenFibDomRoot_pos`, `PaperLib.Real.isRoot_kGenFibDomRoot`,
  `PaperLib.Real.aeval_kGenFibDomRoot`, `PaperLib.Real.kGenFibDomRoot_pow_eq_sum`,
  `PaperLib.Real.kGenFibDomRoot_pow_mul_two_sub_eq_one`,
  `PaperLib.Real.kGenFibDomRoot_pow_succ_eq`,
  `PaperLib.Real.eq_kGenFibDomRoot_of_isRoot_of_one_lt`,
  `PaperLib.Real.kGenFibDomRoot_two_eq_goldenRatio`, `PaperLib.Real.kGenFibDomRoot_lt_succ`:
  existence, bounds, uniqueness on $(1, \infty)$, monotonicity in $k$, and golden-ratio
  specialization of $\alpha_k$.
- `PaperLib.Complex.norm_ne_one_of_isRoot_kGenFibCharPoly`,
  `PaperLib.Complex.norm_lt_one_of_isRoot_kGenFibCharPoly_ne`,
  `PaperLib.Complex.norm_lt_one_of_mem_roots_kGenFibCharPoly_ne`,
  `PaperLib.Complex.ofReal_kGenFibDomRoot_mem_roots_kGenFibCharPoly`,
  `PaperLib.Complex.norm_lt_ofReal_kGenFibDomRoot_of_isRoot_ne`,
  `PaperLib.Complex.isRoot_kGenFibCharPoly_ne_zero`: strict unit-disk localization of all
  subdominant complex roots via Rouché's theorem.
- `PaperLib.Polynomial.card_outer_roots_kGenFibCharPoly`,
  `PaperLib.Polynomial.irreducible_kGenFibCharPoly`,
  `PaperLib.Polynomial.irreducible_map_rat_kGenFibCharPoly`,
  `PaperLib.Polynomial.nodup_roots_kGenFibCharPoly_map`,
  `PaperLib.Polynomial.nodup_roots_kGenFibCharPoly`: irreducibility of $g_k$ over $\mathbb{Z}$ and
  $\mathbb{Q}$ and root distinctness in characteristic zero.
- `PaperLib.Real.isIntegral_kGenFibDomRoot`, `PaperLib.Real.minpoly_int_kGenFibDomRoot`,
  `PaperLib.Real.minpoly_rat_kGenFibDomRoot`, `PaperLib.Real.isPisot_kGenFibDomRoot`,
  `PaperLib.Real.isPerron_kGenFibDomRoot`, `PaperLib.Real.not_isSalem_kGenFibDomRoot`,
  `PaperLib.Real.not_isPisot_kGenFibDomRoot_zero`,
  `PaperLib.Real.not_isPisot_kGenFibDomRoot_one`: minimal polynomials, Pisot/Perron properties, and
  boundary witnesses at $k < 2$.
- `PaperLib.Real.two_mul_div_succ_lt_kGenFibDomRoot`,
  `PaperLib.Real.two_add_succ_mul_kGenFibDomRoot_sub_two_pos`,
  `PaperLib.Complex.two_add_succ_mul_sub_two_ne_zero_of_isRoot_kGenFibCharPoly`: nonvanishing and
  positivity of the generalized Binet denominator $2 + (k + 1)(z - 2)$ at all complex roots of
  $g_k$.

## References

* Herbert Batte, Florian Luca, *The Discriminant of the Characteristic Polynomial of the $k$th
  Fibonacci sequence is not a member of the $k$th Lucas sequence*, arXiv:2504.02514 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open _root_.Polynomial PaperLib.Polynomial

section CompanionIdentities

private lemma sub_one_mul_eval_kGenFibCharPoly {R : Type*} [CommRing R] (f : ℤ →+* R)
    (k : ℕ) (x : R) :
    (x - 1) * ((kGenFibCharPoly k).map f).eval x = x ^ (k + 1) - 2 * x ^ k + 1 := by
  have hmap := congrArg (Polynomial.map f) (X_sub_one_mul_kGenFibCharPoly k)
  have heval := congrArg (Polynomial.eval x) hmap
  simpa [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_ofNat, Polynomial.map_X, Polynomial.map_one, eval_mul, eval_sub, eval_add,
    eval_pow, eval_ofNat, eval_X, eval_one] using heval

private lemma sub_one_mul_eval_kGenFibCharPoly_eq_one_sub {R : Type*} [CommRing R] (f : ℤ →+* R)
    (k : ℕ) (x : R) :
    (x - 1) * ((kGenFibCharPoly k).map f).eval x = 1 - x ^ k * (2 - x) := by
  rw [sub_one_mul_eval_kGenFibCharPoly f k x, pow_succ']
  ring

private lemma isRoot_kGenFibCharPoly_iff_pow_mul_two_sub_eq_one {k : ℕ} {x : ℝ} (hx : 1 < x) :
    ((kGenFibCharPoly k).map (Int.castRingHom ℝ)).IsRoot x ↔ x ^ k * (2 - x) = 1 := by
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx.ne'
  rw [IsRoot.def]
  constructor
  · intro h
    have hmul := sub_one_mul_eval_kGenFibCharPoly_eq_one_sub (Int.castRingHom ℝ) k x
    rw [h, mul_zero] at hmul
    linarith
  · intro h
    have hmul := sub_one_mul_eval_kGenFibCharPoly_eq_one_sub (Int.castRingHom ℝ) k x
    rw [h, sub_self, mul_eq_zero] at hmul
    exact hmul.resolve_left hx1

end CompanionIdentities

section RealDomRoot

private lemma two_mul_lt_two_pow {k : ℕ} (hk : 3 ≤ k) : 2 * k < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h8 : 8 ≤ 2 ^ k :=
      (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by omega) hk)
    calc
      2 * (k + 1) = 2 * k + 2 := by omega
      _ < 2 ^ k + 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by rw [pow_succ']; omega

private lemma three_halves_le_lowerBound {k : ℕ} (hk : 2 ≤ k) :
    (3 / 2 : ℝ) ≤ 2 * (1 - (2 : ℝ)⁻¹ ^ k) := by
  have hpow : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  linarith [show (2 : ℝ)⁻¹ ^ 2 = (1 / 4 : ℝ) by norm_num]

private lemma lowerBound_lt_two (k : ℕ) : 2 * (1 - (2 : ℝ)⁻¹ ^ k) < 2 := by
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
  linarith

private lemma eval_kGenFibCharPoly_lowerBound_neg {k : ℕ} (hk : 2 ≤ k) :
    ((kGenFibCharPoly k).map (Int.castRingHom ℝ)).eval (2 * (1 - (2 : ℝ)⁻¹ ^ k)) < 0 := by
  set L : ℝ := 2 * (1 - (2 : ℝ)⁻¹ ^ k)
  have hL_gt1 : 1 < L := lt_of_lt_of_le (by norm_num) (three_halves_le_lowerBound hk)
  have hL_sub1_pos : 0 < L - 1 := sub_pos.mpr hL_gt1
  have hmul := sub_one_mul_eval_kGenFibCharPoly_eq_one_sub (Int.castRingHom ℝ) k L
  have hpow_eq : L ^ k * (2 - L) = 2 * (1 - (2 : ℝ)⁻¹ ^ k) ^ k := by
    have h2L : 2 - L = 2 * (2 : ℝ)⁻¹ ^ k := by dsimp [L]; ring
    rw [show L ^ k = 2 ^ k * (1 - (2 : ℝ)⁻¹ ^ k) ^ k by dsimp [L]; rw [mul_pow], h2L]
    have h22 : (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
    calc
      2 ^ k * (1 - (2 : ℝ)⁻¹ ^ k) ^ k * (2 * (2 : ℝ)⁻¹ ^ k)
          = 2 * (2 ^ k * (2 : ℝ)⁻¹ ^ k) * (1 - (2 : ℝ)⁻¹ ^ k) ^ k := by ring
      _ = 2 * (1 - (2 : ℝ)⁻¹ ^ k) ^ k := by rw [h22, mul_one]
  have hgt_one : 1 < 2 * (1 - (2 : ℝ)⁻¹ ^ k) ^ k := by
    rcases eq_or_lt_of_le hk with rfl | hk3
    · norm_num
    · have hge : -2 ≤ -(2 : ℝ)⁻¹ ^ k := by
        have hle : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have hbern : 1 + (k : ℝ) * (-(2 : ℝ)⁻¹ ^ k) ≤ (1 + (-(2 : ℝ)⁻¹ ^ k)) ^ k :=
        one_add_mul_le_pow hge k
      have hk_lt : 2 * (k : ℝ) < 2 ^ k := by exact_mod_cast two_mul_lt_two_pow hk3
      have h2k_pos : (0 : ℝ) < 2 ^ k := by positivity
      have hmul_lt : (k : ℝ) * (2 : ℝ)⁻¹ ^ k < 1 / 2 := by
        rw [inv_pow, ← div_eq_mul_inv, div_lt_iff₀ h2k_pos]
        linarith
      have h12 : (1 / 2 : ℝ) < (1 - (2 : ℝ)⁻¹ ^ k) ^ k := by
        have hsub : 1 - (2 : ℝ)⁻¹ ^ k = 1 + (-(2 : ℝ)⁻¹ ^ k) := sub_eq_add_neg _ _
        rw [hsub]
        linarith
      linarith
  have : (L - 1) * ((kGenFibCharPoly k).map (Int.castRingHom ℝ)).eval L < 0 := by
    rw [hmul, hpow_eq]
    linarith
  by_contra! hnonneg
  have := mul_nonneg hL_sub1_pos.le hnonneg
  linarith

private lemma eval_kGenFibCharPoly_two (k : ℕ) :
    ((kGenFibCharPoly k).map (Int.castRingHom ℝ)).eval 2 = 1 := by
  have hmul := sub_one_mul_eval_kGenFibCharPoly (Int.castRingHom ℝ) k (2 : ℝ)
  have h2 : (2 : ℝ) ^ (k + 1) - 2 * (2 : ℝ) ^ k + 1 = 1 := by rw [pow_succ']; ring
  rw [h2, show (2 : ℝ) - 1 = 1 by norm_num, one_mul] at hmul
  exact hmul

private lemma exists_kGenFibDomRoot {k : ℕ} (hk : 2 ≤ k) :
    ∃ α ∈ Set.Ioo (2 * (1 - (2 : ℝ)⁻¹ ^ k)) 2,
      ((kGenFibCharPoly k).map (Int.castRingHom ℝ)).IsRoot α := by
  set L : ℝ := 2 * (1 - (2 : ℝ)⁻¹ ^ k)
  set P : ℝ[X] := (kGenFibCharPoly k).map (Int.castRingHom ℝ)
  have hLt : L < 2 := lowerBound_lt_two k
  have hcont : ContinuousOn (fun x : ℝ ↦ P.eval x) (Set.Icc L 2) := P.continuous.continuousOn
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (P.eval L) (P.eval 2) :=
    ⟨eval_kGenFibCharPoly_lowerBound_neg hk, by rw [eval_kGenFibCharPoly_two]; norm_num⟩
  obtain ⟨α, hα_mem, hα_eq⟩ := intermediate_value_Ioo hLt.le hcont h0_mem
  exact ⟨α, hα_mem, hα_eq⟩

namespace PaperLib.Real

/-- The dominant real root $\alpha_k \in (2(1 - 2^{-k}), 2)$ of the $k$-generalized Fibonacci
characteristic polynomial $g_k(X)$ for $k \ge 2$ (with boundary value `0` for `k < 2`). -/
noncomputable def kGenFibDomRoot (k : ℕ) : ℝ :=
  if hk : 2 ≤ k then Classical.choose (exists_kGenFibDomRoot hk) else 0

/-- For `k < 2`, `PaperLib.Real.kGenFibDomRoot k` takes the boundary value `0`. -/
theorem kGenFibDomRoot_of_lt_two {k : ℕ} (hk : k < 2) : kGenFibDomRoot k = 0 :=
  dite_eq_right (not_le_of_gt hk)

/-- Boundary value `PaperLib.Real.kGenFibDomRoot 0 = 0`. -/
@[simp, grind =]
theorem kGenFibDomRoot_zero : kGenFibDomRoot 0 = 0 :=
  kGenFibDomRoot_of_lt_two (by decide)

/-- Boundary value `PaperLib.Real.kGenFibDomRoot 1 = 0`. -/
@[simp, grind =]
theorem kGenFibDomRoot_one : kGenFibDomRoot 1 = 0 :=
  kGenFibDomRoot_of_lt_two (by decide)

/-- For `2 ≤ k`, `PaperLib.Real.kGenFibDomRoot k` lies in `(2 * (1 - (2 : ℝ)⁻¹ ^ k), 2)`. -/
theorem kGenFibDomRoot_mem_Ioo {k : ℕ} (hk : 2 ≤ k) :
    kGenFibDomRoot k ∈ Set.Ioo (2 * (1 - (2 : ℝ)⁻¹ ^ k)) 2 := by
  rw [kGenFibDomRoot, dite_eq_left hk]
  exact (Classical.choose_spec (exists_kGenFibDomRoot hk)).1

/-- Sharp lower bound `3 / 2 < PaperLib.Real.kGenFibDomRoot k` for all `2 ≤ k`. -/
theorem three_halves_lt_kGenFibDomRoot {k : ℕ} (hk : 2 ≤ k) :
    (3 / 2 : ℝ) < kGenFibDomRoot k :=
  lt_of_le_of_lt (three_halves_le_lowerBound hk) (kGenFibDomRoot_mem_Ioo hk).1

/-- Strict lower bound `1 < PaperLib.Real.kGenFibDomRoot k` for all `2 ≤ k`. -/
theorem one_lt_kGenFibDomRoot {k : ℕ} (hk : 2 ≤ k) : 1 < kGenFibDomRoot k :=
  lt_trans (by norm_num) (three_halves_lt_kGenFibDomRoot hk)

/-- Strict upper bound `PaperLib.Real.kGenFibDomRoot k < 2` for all `2 ≤ k`. -/
theorem kGenFibDomRoot_lt_two {k : ℕ} (hk : 2 ≤ k) : kGenFibDomRoot k < 2 :=
  (kGenFibDomRoot_mem_Ioo hk).2

/-- Positivity `0 < PaperLib.Real.kGenFibDomRoot k` for all `2 ≤ k`. -/
theorem kGenFibDomRoot_pos {k : ℕ} (hk : 2 ≤ k) : 0 < kGenFibDomRoot k :=
  zero_lt_one.trans (one_lt_kGenFibDomRoot hk)

/-- For `2 ≤ k`, `PaperLib.Real.kGenFibDomRoot k` is a real root of
`PaperLib.Polynomial.kGenFibCharPoly k`. -/
theorem isRoot_kGenFibDomRoot {k : ℕ} (hk : 2 ≤ k) :
    ((PaperLib.Polynomial.kGenFibCharPoly k).map (_root_.Int.castRingHom ℝ)).IsRoot
      (kGenFibDomRoot k) := by
  rw [kGenFibDomRoot, dite_eq_left hk]
  exact (Classical.choose_spec (exists_kGenFibDomRoot hk)).2

/-- For `2 ≤ k`,
`Polynomial.aeval (PaperLib.Real.kGenFibDomRoot k) (PaperLib.Polynomial.kGenFibCharPoly k) = 0`. -/
theorem aeval_kGenFibDomRoot {k : ℕ} (hk : 2 ≤ k) :
    _root_.Polynomial.aeval (kGenFibDomRoot k) (PaperLib.Polynomial.kGenFibCharPoly k) = 0 := by
  rw [aeval_def, eval₂_eq_eval_map]
  exact isRoot_kGenFibDomRoot hk

/-- Defining power identity `α^k = ∑ i ∈ Finset.range k, α^i` for
`α = PaperLib.Real.kGenFibDomRoot k`. -/
theorem kGenFibDomRoot_pow_eq_sum {k : ℕ} (hk : 2 ≤ k) :
    kGenFibDomRoot k ^ k = ∑ i ∈ Finset.range k, kGenFibDomRoot k ^ i := by
  have hroot := isRoot_kGenFibDomRoot hk
  rw [IsRoot.def, kGenFibCharPoly_map] at hroot
  simp only [eval_sub, eval_pow, eval_X, eval_finsetSum] at hroot
  exact sub_eq_zero.mp hroot

/-- Companion relation `α^k * (2 - α) = 1` for `α = PaperLib.Real.kGenFibDomRoot k` (`2 ≤ k`). -/
theorem kGenFibDomRoot_pow_mul_two_sub_eq_one {k : ℕ} (hk : 2 ≤ k) :
    kGenFibDomRoot k ^ k * (2 - kGenFibDomRoot k) = 1 :=
  (isRoot_kGenFibCharPoly_iff_pow_mul_two_sub_eq_one (one_lt_kGenFibDomRoot hk)).mp
    (isRoot_kGenFibDomRoot hk)

/-- Shifted companion identity `α^(k + 1) = 2 * α^k - 1` for
`α = PaperLib.Real.kGenFibDomRoot k`. -/
theorem kGenFibDomRoot_pow_succ_eq {k : ℕ} (hk : 2 ≤ k) :
    kGenFibDomRoot k ^ (k + 1) = 2 * kGenFibDomRoot k ^ k - 1 := by
  have h := kGenFibDomRoot_pow_mul_two_sub_eq_one hk
  rw [pow_succ']
  linarith

end PaperLib.Real

private lemma hasDerivAt_pow_mul_two_sub (k : ℕ) (hk : 2 ≤ k) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ k * (2 - t))
      (x ^ (k - 1) * (2 * (k : ℝ) - ((k : ℝ) + 1) * x)) x := by
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ k) ((k : ℝ) * x ^ (k - 1)) x :=
    hasDerivAt_pow k x
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 - t) (-1) x := by
    simpa using (hasDerivAt_const x (2 : ℝ)).fun_sub (hasDerivAt_id' x)
  have hmul := hpow.fun_mul hlin
  convert hmul using 1
  have hx : x ^ k = x ^ (k - 1) * x := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [hx]
  ring

private lemma one_lt_two_mul_div_succ {k : ℕ} (hk : 2 ≤ k) :
    (1 : ℝ) < 2 * (k : ℝ) / ((k : ℝ) + 1) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [one_lt_div hk1]
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

private lemma strictMonoOn_pow_mul_two_sub {k : ℕ} (hk : 2 ≤ k) :
    StrictMonoOn (fun t : ℝ ↦ t ^ k * (2 - t)) (Set.Icc 1 (2 * (k : ℝ) / ((k : ℝ) + 1))) := by
  set c : ℝ := 2 * (k : ℝ) / ((k : ℝ) + 1)
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ k * (2 - t)) (Set.Icc 1 c) :=
    ((continuous_pow k).mul (continuous_const.sub continuous_id)).continuousOn
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 1 c)
    (f' := fun x ↦ x ^ (k - 1) * (2 * (k : ℝ) - ((k : ℝ) + 1) * x)) hcont (fun x _ ↦ ?_) ?_
  · exact (hasDerivAt_pow_mul_two_sub k hk x).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx_pos : 0 < x := zero_lt_one.trans hx.1
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlt : ((k : ℝ) + 1) * x < 2 * (k : ℝ) := by
      have h1 := (lt_div_iff₀ hk1_pos).mp hx.2
      linarith
    exact mul_pos (pow_pos hx_pos _) (sub_pos.mpr hlt)

private lemma strictAntiOn_pow_mul_two_sub {k : ℕ} (hk : 2 ≤ k) :
    StrictAntiOn (fun t : ℝ ↦ t ^ k * (2 - t)) (Set.Ici (2 * (k : ℝ) / ((k : ℝ) + 1))) := by
  set c : ℝ := 2 * (k : ℝ) / ((k : ℝ) + 1)
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ k * (2 - t)) (Set.Ici c) :=
    ((continuous_pow k).mul (continuous_const.sub continuous_id)).continuousOn
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici c)
    (f' := fun x ↦ x ^ (k - 1) * (2 * (k : ℝ) - ((k : ℝ) + 1) * x)) hcont (fun x _ ↦ ?_) ?_
  · exact (hasDerivAt_pow_mul_two_sub k hk x).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx_gt1 : 1 < x := (one_lt_two_mul_div_succ hk).trans hx
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hgt : 2 * (k : ℝ) < ((k : ℝ) + 1) * x := by
      have h1 := (div_lt_iff₀ hk1_pos).mp hx
      linarith
    exact mul_neg_of_pos_of_neg (pow_pos (zero_lt_one.trans hx_gt1) _) (sub_neg.mpr hgt)

private lemma two_mul_div_succ_lt_of_one_lt_of_pow_mul_two_sub_eq_one {k : ℕ} (hk : 2 ≤ k)
    {x : ℝ} (hx : 1 < x) (hpow : x ^ k * (2 - x) = 1) :
    2 * (k : ℝ) / ((k : ℝ) + 1) < x := by
  set c : ℝ := 2 * (k : ℝ) / ((k : ℝ) + 1)
  by_contra hle
  push Not at hle
  have h1_mem : (1 : ℝ) ∈ Set.Icc 1 c := ⟨le_rfl, (one_lt_two_mul_div_succ hk).le⟩
  have hx_mem : x ∈ Set.Icc 1 c := ⟨hx.le, hle⟩
  have hlt := (strictMonoOn_pow_mul_two_sub hk) h1_mem hx_mem hx
  have h1_val : (1 : ℝ) ^ k * (2 - 1) = 1 := by norm_num
  linarith

namespace PaperLib.Real

/-- Strict lower bound `2 * k / (k + 1) < PaperLib.Real.kGenFibDomRoot k` for all `2 ≤ k`. -/
theorem two_mul_div_succ_lt_kGenFibDomRoot {k : ℕ} (hk : 2 ≤ k) :
    2 * (k : ℝ) / ((k : ℝ) + 1) < kGenFibDomRoot k :=
  two_mul_div_succ_lt_of_one_lt_of_pow_mul_two_sub_eq_one hk (one_lt_kGenFibDomRoot hk)
    (kGenFibDomRoot_pow_mul_two_sub_eq_one hk)

/-- Positivity of the real generalized Binet denominator `2 + (k + 1) * (α_k - 2)` for `2 ≤ k`. -/
theorem two_add_succ_mul_kGenFibDomRoot_sub_two_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < 2 + ((k : ℝ) + 1) * (kGenFibDomRoot k - 2) := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlt := (div_lt_iff₀ hk1_pos).mp (two_mul_div_succ_lt_kGenFibDomRoot hk)
  linarith

/-- Uniqueness of the dominant real root: for `2 ≤ k`, `PaperLib.Real.kGenFibDomRoot k` is the
unique root of `PaperLib.Polynomial.kGenFibCharPoly k` in `(1, ∞)`. -/
theorem eq_kGenFibDomRoot_of_isRoot_of_one_lt {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 1 < x)
    (hroot : ((PaperLib.Polynomial.kGenFibCharPoly k).map (_root_.Int.castRingHom ℝ)).IsRoot x) :
    x = kGenFibDomRoot k := by
  have hpow : x ^ k * (2 - x) = 1 :=
    (isRoot_kGenFibCharPoly_iff_pow_mul_two_sub_eq_one hx).mp hroot
  have hx_mem : x ∈ Set.Ici (2 * (k : ℝ) / ((k : ℝ) + 1)) :=
    (two_mul_div_succ_lt_of_one_lt_of_pow_mul_two_sub_eq_one hk hx hpow).le
  have hα_mem : kGenFibDomRoot k ∈ Set.Ici (2 * (k : ℝ) / ((k : ℝ) + 1)) :=
    (two_mul_div_succ_lt_kGenFibDomRoot hk).le
  exact (strictAntiOn_pow_mul_two_sub hk).injOn hx_mem hα_mem
    (hpow.trans (kGenFibDomRoot_pow_mul_two_sub_eq_one hk).symm)

/-- At `k = 2`, the dominant real root `PaperLib.Real.kGenFibDomRoot 2` is the golden ratio. -/
@[simp]
theorem kGenFibDomRoot_two_eq_goldenRatio : kGenFibDomRoot 2 = _root_.Real.goldenRatio := by
  symm
  refine eq_kGenFibDomRoot_of_isRoot_of_one_lt (by decide) _root_.Real.one_lt_goldenRatio ?_
  rw [IsRoot.def, kGenFibCharPoly_two]
  simp only [_root_.Polynomial.map_sub, _root_.Polynomial.map_pow, _root_.Polynomial.map_X,
    _root_.Polynomial.map_one, eval_sub, eval_pow, eval_X, eval_one]
  linarith [_root_.Real.goldenRatio_sq]

/-- Strict monotonicity `PaperLib.Real.kGenFibDomRoot k < PaperLib.Real.kGenFibDomRoot (k + 1)`
for `2 ≤ k`. -/
theorem kGenFibDomRoot_lt_succ {k : ℕ} (hk : 2 ≤ k) :
    kGenFibDomRoot k < kGenFibDomRoot (k + 1) := by
  set α : ℝ := kGenFibDomRoot k
  have hα1 : 1 < α := one_lt_kGenFibDomRoot hk
  have hα_lt2 : α < 2 := kGenFibDomRoot_lt_two hk
  have hpow : α ^ (k + 1) * (2 - α) = α := by
    rw [pow_succ', mul_assoc, kGenFibDomRoot_pow_mul_two_sub_eq_one hk, mul_one]
  have hmul :
      (α - 1) * ((kGenFibCharPoly (k + 1)).map (_root_.Int.castRingHom ℝ)).eval α = 1 - α := by
    rw [sub_one_mul_eval_kGenFibCharPoly_eq_one_sub, hpow]
  have heval_neg : ((kGenFibCharPoly (k + 1)).map (_root_.Int.castRingHom ℝ)).eval α < 0 := by
    have :
        (α - 1) * ((kGenFibCharPoly (k + 1)).map (_root_.Int.castRingHom ℝ)).eval α < 0 := by
      rw [hmul]; linarith
    by_contra! hnonneg
    have := mul_nonneg (sub_pos.mpr hα1).le hnonneg
    linarith
  have hcont : ContinuousOn
      (fun x : ℝ ↦ ((kGenFibCharPoly (k + 1)).map (_root_.Int.castRingHom ℝ)).eval x)
      (Set.Icc α 2) :=
    ((kGenFibCharPoly (k + 1)).map (_root_.Int.castRingHom ℝ)).continuous.continuousOn
  have h0_mem : (0 : ℝ) ∈ Set.Ioo
      (((kGenFibCharPoly (k + 1)).map (_root_.Int.castRingHom ℝ)).eval α)
      (((kGenFibCharPoly (k + 1)).map (_root_.Int.castRingHom ℝ)).eval 2) :=
    ⟨heval_neg, by rw [eval_kGenFibCharPoly_two]; norm_num⟩
  obtain ⟨β, hβ_mem, hβ_root⟩ := intermediate_value_Ioo hα_lt2.le hcont h0_mem
  have hβ_eq : β = kGenFibDomRoot (k + 1) :=
    eq_kGenFibDomRoot_of_isRoot_of_one_lt (by omega) (hα1.trans hβ_mem.1) hβ_root
  rw [← hβ_eq]
  exact hβ_mem.1

end PaperLib.Real

end RealDomRoot

section ComplexLocalization

private lemma eval_map_ofReal_int (p : ℤ[X]) (x : ℝ) :
    (p.map (Int.castRingHom ℂ)).eval (x : ℂ) =
      Complex.ofRealHom ((p.map (Int.castRingHom ℝ)).eval x) := by
  have hc : Int.castRingHom ℂ = Complex.ofRealHom.comp (Int.castRingHom ℝ) :=
    RingHom.ext fun _ ↦ by simp
  rw [eval_map, eval_map, hc]
  exact (Polynomial.hom_eval₂ p (Int.castRingHom ℝ) Complex.ofRealHom x).symm

private lemma complex_eq_one_of_norm_eq_one_of_norm_add_one_eq_two {w : ℂ}
    (hw1 : ‖w‖ = 1) (hw2 : ‖w + 1‖ = 2) : w = 1 := by
  have hsq1 : w.re ^ 2 + w.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq w
    rw [Complex.normSq_apply, hw1, one_pow] at h
    linarith [h]
  have hsq2 : (w.re + 1) ^ 2 + w.im ^ 2 = 4 := by
    have h := Complex.normSq_eq_norm_sq (w + 1)
    rw [Complex.normSq_apply, hw2] at h
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero] at h
    linarith [h]
  have hre : w.re = 1 := by linarith
  have him : w.im = 0 := by nlinarith
  exact Complex.ext hre him

namespace PaperLib.Complex

/-- For `2 ≤ k`, no complex root of `PaperLib.Polynomial.kGenFibCharPoly k` lies on the unit
circle. -/
theorem norm_ne_one_of_isRoot_kGenFibCharPoly {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : ((PaperLib.Polynomial.kGenFibCharPoly k).map (_root_.Int.castRingHom ℂ)).IsRoot z) :
    ‖z‖ ≠ 1 := by
  intro hnorm
  have hmul := sub_one_mul_eval_kGenFibCharPoly (_root_.Int.castRingHom ℂ) k z
  rw [IsRoot.def.mp hz, mul_zero] at hmul
  have hz_eq : z ^ (k + 1) + 1 = 2 * z ^ k := by linear_combination -hmul
  have hnorm_add : ‖z ^ (k + 1) + 1‖ = 2 := by
    rw [hz_eq, norm_mul, _root_.Complex.norm_ofNat, norm_pow, hnorm, one_pow, mul_one]
  have hnorm_pow : ‖z ^ (k + 1)‖ = 1 := by rw [norm_pow, hnorm, one_pow]
  have hpow_succ_eq_one : z ^ (k + 1) = 1 :=
    complex_eq_one_of_norm_eq_one_of_norm_add_one_eq_two hnorm_pow hnorm_add
  have hpow_eq_one : z ^ k = 1 := by
    rw [hpow_succ_eq_one] at hz_eq
    have h2 : (2 : ℂ) * z ^ k = 2 * 1 := by linear_combination -hz_eq
    exact mul_left_cancel₀ two_ne_zero h2
  have hz1 : z = 1 := by
    have hstep : z * z ^ k = 1 := by rw [← pow_succ', hpow_succ_eq_one]
    simpa [hpow_eq_one] using hstep
  subst hz1
  have heval1 : ((kGenFibCharPoly k).map (_root_.Int.castRingHom ℂ)).eval 1 = 0 :=
    IsRoot.def.mp hz
  have heval1_int : ((kGenFibCharPoly k).map (_root_.Int.castRingHom ℂ)).eval 1 =
      (1 - (k : ℤ) : ℂ) := by
    rw [show (1 : ℂ) = (_root_.Int.castRingHom ℂ) 1 by simp, eval_map, eval₂_at_apply,
      eval_one_kGenFibCharPoly]
    simp
  rw [heval1_int, sub_eq_zero] at heval1
  have hk_eq : (1 : ℝ) = (k : ℝ) := by
    have hre := congrArg _root_.Complex.re heval1
    simpa using hre
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

end PaperLib.Complex

private lemma finsum_ball_analyticOrderNatAt_eval {P : ℂ[X]} (hP : P ≠ 0) {R : ℝ}
    [DecidablePred (· ∈ Metric.ball (0 : ℂ) R)]
    {a : ℂ} (ha : a ∈ Metric.closedBall 0 R) (hPa : P.eval a ≠ 0) :
    (∑ᶠ z ∈ Metric.ball (0 : ℂ) R, analyticOrderNatAt (fun w ↦ P.eval w) z) =
      (P.roots.filter (· ∈ Metric.ball (0 : ℂ) R)).card := by
  have hA : AnalyticOnNhd ℂ (fun w ↦ P.eval w) (Metric.closedBall 0 R) :=
    fun w _ ↦ (AnalyticOnNhd.eval_polynomial P) w (Set.mem_univ _)
  obtain ⟨S, hS_iff, hS_sum⟩ :=
    hA.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum ha hPa
  rw [hS_sum]
  have hcongr : ∑ z ∈ S, analyticOrderNatAt (fun w ↦ P.eval w) z =
      ∑ z ∈ S, (P.roots.filter (· ∈ Metric.ball (0 : ℂ) R)).count z := by
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hzb : z ∈ Metric.ball (0 : ℂ) R := (hS_iff z).mp hz |>.1
    have hord := Polynomial.analyticOrderAt_eval hP z
    have hnat : analyticOrderNatAt (fun w ↦ P.eval w) z = P.rootMultiplicity z := by
      simp [analyticOrderNatAt, hord]
    rw [hnat, ← Polynomial.count_roots P, Multiset.count_filter_of_pos hzb]
  rw [hcongr]
  refine Multiset.sum_count_eq_card fun z hz ↦ ?_
  rw [Multiset.mem_filter] at hz
  exact (hS_iff z).mpr ⟨hz.2, (mem_roots hP).mp hz.1⟩

private lemma rouche_ball_roots_count {k : ℕ} (hk : 2 ≤ k) {ε : ℝ}
    [DecidablePred (· ∈ Metric.ball (0 : ℂ) (1 + ε))]
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / (2 * (k : ℝ))) :
    (((X - 1 : ℂ[X]) * (kGenFibCharPoly k).map (Int.castRingHom ℂ)).roots.filter
      (· ∈ Metric.ball (0 : ℂ) (1 + ε))).card = k := by
  set R : ℝ := 1 + ε
  have hR_pos : 0 < R := by dsimp [R]; linarith
  set fP : ℂ[X] := C (-2 : ℂ) * X ^ k
  set H : ℂ[X] := (X - 1) * (kGenFibCharPoly k).map (Int.castRingHom ℂ)
  have hfP_ne : fP ≠ 0 := by
    apply mul_ne_zero (C_ne_zero.mpr (by norm_num)) (pow_ne_zero k X_ne_zero)
  have hH_eq : H = X ^ (k + 1) - 2 * X ^ k + 1 := by
    have hmap := congrArg (Polynomial.map (Int.castRingHom ℂ)) (X_sub_one_mul_kGenFibCharPoly k)
    simpa [H, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_ofNat, Polynomial.map_X, Polynomial.map_one] using hmap
  have hH_mon : H.Monic := by
    have h1 : (X - 1 : ℂ[X]).Monic := by rw [← map_one C]; exact monic_X_sub_C 1
    exact h1.mul ((monic_kGenFibCharPoly k).map _)
  have hH_ne : H ≠ 0 := hH_mon.ne_zero
  set gP : ℂ[X] := X ^ (k + 1) + 1
  set f : ℂ → ℂ := fun z ↦ fP.eval z
  set g : ℂ → ℂ := fun z ↦ gP.eval z
  have hf_an : AnalyticOnNhd ℂ f (Metric.closedBall 0 R) :=
    fun z _ ↦ (AnalyticOnNhd.eval_polynomial fP) z (Set.mem_univ _)
  have hg_an : AnalyticOnNhd ℂ g (Metric.closedBall 0 R) :=
    fun z _ ↦ (AnalyticOnNhd.eval_polynomial gP) z (Set.mem_univ _)
  have hR_bound : R ^ (k + 1) + 1 < 2 * R ^ k := by
    have h1m_pos : 0 < 1 - ε := by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h14 : 1 / (2 * (k : ℝ)) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    have hbern : 1 + (k : ℝ) * ε ≤ (1 + ε) ^ k :=
      one_add_mul_le_pow (by linarith) k
    have hmul_pos : 0 < (k : ℝ) - 1 - (k : ℝ) * ε := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hke : (k : ℝ) * ε ≤ 1 / 2 := by
        calc
          (k : ℝ) * ε ≤ (k : ℝ) * (1 / (2 * (k : ℝ))) := mul_le_mul_of_nonneg_left hε_le hk_pos.le
          _ = 1 / 2 := by field_simp
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hprod_gt : 1 < (1 + ε) ^ k * (1 - ε) := by
      calc
        1 < 1 + ε * ((k : ℝ) - 1 - (k : ℝ) * ε) := by linarith [mul_pos hε_pos hmul_pos]
        _ = (1 + (k : ℝ) * ε) * (1 - ε) := by ring
        _ ≤ (1 + ε) ^ k * (1 - ε) := mul_le_mul_of_nonneg_right hbern h1m_pos.le
    have : R ^ k * (2 - R) = (1 + ε) ^ k * (1 - ε) := by
      dsimp [R]
      ring
    rw [pow_succ']
    linarith
  have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖g z‖ < ‖f z‖ := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have hgz : ‖g z‖ ≤ R ^ (k + 1) + 1 := by
      dsimp [g, gP]
      rw [eval_add, eval_pow, eval_X, eval_one]
      calc
        ‖z ^ (k + 1) + 1‖ ≤ ‖z ^ (k + 1)‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = R ^ (k + 1) + 1 := by rw [norm_pow, hz, norm_one]
    have hfz : ‖f z‖ = 2 * R ^ k := by
      dsimp [f, fP]
      rw [eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow, hz]
    linarith
  have hrouche := TauCeti.rouche_add hf_an hg_an hsphere
  have hfg_eq : (fun w ↦ f w + g w) = (fun w ↦ H.eval w) := by
    ext w
    dsimp [f, fP, g, gP]
    rw [hH_eq]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_ofNat]
    ring
  rw [hfg_eq] at hrouche
  have ha_mem : (R : ℂ) ∈ Metric.closedBall (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
  have hfa_ne : f (R : ℂ) ≠ 0 := by
    apply norm_ne_zero_iff.mp
    have hRm : (R : ℂ) ∈ Metric.sphere (0 : ℂ) R := by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
    have h0 := hsphere (R : ℂ) hRm
    exact (lt_of_le_of_lt (norm_nonneg _) h0).ne'
  have hHa_ne : H.eval (R : ℂ) ≠ 0 := by
    apply norm_ne_zero_iff.mp
    have hRm : (R : ℂ) ∈ Metric.sphere (0 : ℂ) R := by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
    have h0 := hsphere (R : ℂ) hRm
    have hsub : f (R : ℂ) + g (R : ℂ) = H.eval (R : ℂ) := congrFun hfg_eq (R : ℂ)
    rw [← hsub]
    have hpos_diff : 0 < ‖f (R : ℂ)‖ - ‖g (R : ℂ)‖ := sub_pos.mpr h0
    exact (lt_of_lt_of_le hpos_diff (norm_sub_le_norm_add _ _)).ne'
  have hLHS := finsum_ball_analyticOrderNatAt_eval hfP_ne ha_mem hfa_ne
  have hRHS := finsum_ball_analyticOrderNatAt_eval hH_ne ha_mem hHa_ne
  rw [hLHS, hRHS] at hrouche
  have hfP_roots : fP.roots = k • {(0 : ℂ)} := by
    dsimp [fP]
    rw [roots_C_mul _ (by norm_num : (-2 : ℂ) ≠ 0), roots_X_pow]
  have hfP_card : (fP.roots.filter (· ∈ Metric.ball (0 : ℂ) R)).card = k := by
    have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := by
      simpa [Metric.mem_ball, dist_zero_right] using hR_pos
    rw [hfP_roots, Multiset.filter_eq_self.mpr (fun z hz ↦ by
        rw [Multiset.mem_nsmul] at hz
        rw [Multiset.mem_singleton.mp hz.2]
        exact h0_mem),
      Multiset.card_nsmul, Multiset.card_singleton, mul_one]
  convert hrouche.symm.trans hfP_card

private lemma norm_lt_one_add_of_isRoot_kGenFibCharPoly_ne {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : ((kGenFibCharPoly k).map (Int.castRingHom ℂ)).IsRoot z)
    (hne : z ≠ (PaperLib.Real.kGenFibDomRoot k : ℂ))
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / (2 * (k : ℝ))) :
    ‖z‖ < 1 + ε := by
  classical
  set H : ℂ[X] := (X - 1) * (kGenFibCharPoly k).map (Int.castRingHom ℂ)
  have h1 : (X - 1 : ℂ[X]).Monic := by rw [← map_one C]; exact monic_X_sub_C 1
  have hH_mon : H.Monic := h1.mul ((monic_kGenFibCharPoly k).map _)
  have hH_ne : H ≠ 0 := hH_mon.ne_zero
  have hH_deg : H.natDegree = k + 1 := by
    rw [show H = (X - 1) * (kGenFibCharPoly k).map (Int.castRingHom ℂ) from rfl,
      h1.natDegree_mul ((monic_kGenFibCharPoly k).map _),
      show (X - 1 : ℂ[X]).natDegree = 1 by rw [← map_one C, natDegree_X_sub_C],
      (monic_kGenFibCharPoly k).natDegree_map (Int.castRingHom ℂ),
      natDegree_kGenFibCharPoly, add_comm]
  have hH_card : H.roots.card = k + 1 := by
    rw [IsAlgClosed.splits H |>.natDegree_eq_card_roots.symm, hH_deg]
  have hball_card := rouche_ball_roots_count hk hε_pos hε_le
  have hout_card : (H.roots.filter (fun w ↦ w ∉ Metric.ball (0 : ℂ) (1 + ε))).card = 1 := by
    have hsplit := congrArg Multiset.card
      (Multiset.filter_add_not (· ∈ Metric.ball (0 : ℂ) (1 + ε)) H.roots)
    rw [Multiset.card_add, hH_card, hball_card] at hsplit
    omega
  have hα_root : (PaperLib.Real.kGenFibDomRoot k : ℂ) ∈ H.roots := by
    rw [mem_roots hH_ne, IsRoot.def, show H = (X - 1) * (kGenFibCharPoly k).map
        (Int.castRingHom ℂ) from rfl, eval_mul, mul_eq_zero]
    right
    rw [eval_map_ofReal_int, IsRoot.def.mp (PaperLib.Real.isRoot_kGenFibDomRoot hk), map_zero]
  have hα_not : (PaperLib.Real.kGenFibDomRoot k : ℂ) ∉ Metric.ball (0 : ℂ) (1 + ε) := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg
      (PaperLib.Real.kGenFibDomRoot_pos hk).le, not_lt]
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hε_bound : ε ≤ 1 / 4 :=
      hε_le.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
    have hα_gt : (3 / 2 : ℝ) < PaperLib.Real.kGenFibDomRoot k :=
      PaperLib.Real.three_halves_lt_kGenFibDomRoot hk
    linarith
  have hα_out : (PaperLib.Real.kGenFibDomRoot k : ℂ) ∈
      H.roots.filter (fun w ↦ w ∉ Metric.ball (0 : ℂ) (1 + ε)) :=
    Multiset.mem_filter.mpr ⟨hα_root, hα_not⟩
  have hfilt_eq : H.roots.filter (fun w ↦ w ∉ Metric.ball (0 : ℂ) (1 + ε)) =
      {(PaperLib.Real.kGenFibDomRoot k : ℂ)} := by
    obtain ⟨w, hw⟩ := Multiset.card_eq_one.mp hout_card
    rw [hw] at hα_out
    rw [Multiset.mem_singleton] at hα_out
    rw [hw, hα_out]
  have hz_root : z ∈ H.roots := by
    rw [mem_roots hH_ne, IsRoot.def, show H = (X - 1) * (kGenFibCharPoly k).map
        (Int.castRingHom ℂ) from rfl, eval_mul, IsRoot.def.mp hz, mul_zero]
  by_contra hnot
  have hz_out : z ∈ H.roots.filter (fun w ↦ w ∉ Metric.ball (0 : ℂ) (1 + ε)) :=
    Multiset.mem_filter.mpr ⟨hz_root, by simpa [Metric.mem_ball, dist_zero_right] using hnot⟩
  rw [hfilt_eq, Multiset.mem_singleton] at hz_out
  exact hne hz_out

namespace PaperLib.Complex

/-- For `2 ≤ k`, every complex root `z ≠ PaperLib.Real.kGenFibDomRoot k` of
`PaperLib.Polynomial.kGenFibCharPoly k` lies strictly inside the open unit disk `‖z‖ < 1`. -/
theorem norm_lt_one_of_isRoot_kGenFibCharPoly_ne {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : ((PaperLib.Polynomial.kGenFibCharPoly k).map (_root_.Int.castRingHom ℂ)).IsRoot z)
    (hne : z ≠ (PaperLib.Real.kGenFibDomRoot k : ℂ)) :
    ‖z‖ < 1 := by
  have hle : ‖z‖ ≤ 1 := by
    by_contra! hgt
    set ε : ℝ := min (1 / (2 * (k : ℝ))) ((‖z‖ - 1) / 2)
    have hε_pos : 0 < ε := lt_min (by positivity) (by linarith)
    have hlt := norm_lt_one_add_of_isRoot_kGenFibCharPoly_ne hk hz hne hε_pos (min_le_left _ _)
    have hle2 : ε ≤ (‖z‖ - 1) / 2 := min_le_right _ _
    linarith
  exact lt_of_le_of_ne hle (norm_ne_one_of_isRoot_kGenFibCharPoly hk hz)

/-- For `2 ≤ k`, `(PaperLib.Real.kGenFibDomRoot k : ℂ)` belongs to the complex roots multiset of
`PaperLib.Polynomial.kGenFibCharPoly k`. -/
theorem ofReal_kGenFibDomRoot_mem_roots_kGenFibCharPoly {k : ℕ} (hk : 2 ≤ k) :
    (PaperLib.Real.kGenFibDomRoot k : ℂ) ∈
      ((PaperLib.Polynomial.kGenFibCharPoly k).map (_root_.Int.castRingHom ℂ)).roots := by
  have hne : (PaperLib.Polynomial.kGenFibCharPoly k).map (_root_.Int.castRingHom ℂ) ≠ 0 :=
    ((PaperLib.Polynomial.monic_kGenFibCharPoly k).map _).ne_zero
  rw [mem_roots hne, IsRoot.def, eval_map_ofReal_int,
    IsRoot.def.mp (PaperLib.Real.isRoot_kGenFibDomRoot hk), map_zero]

/-- For `2 ≤ k`, every root `z ≠ PaperLib.Real.kGenFibDomRoot k` in the complex roots multiset of
`PaperLib.Polynomial.kGenFibCharPoly k` satisfies `‖z‖ < 1`. -/
theorem norm_lt_one_of_mem_roots_kGenFibCharPoly_ne {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : z ∈ ((PaperLib.Polynomial.kGenFibCharPoly k).map (_root_.Int.castRingHom ℂ)).roots)
    (hne : z ≠ (PaperLib.Real.kGenFibDomRoot k : ℂ)) :
    ‖z‖ < 1 :=
  norm_lt_one_of_isRoot_kGenFibCharPoly_ne hk (isRoot_of_mem_roots hz) hne

/-- For `2 ≤ k`, every complex root `z ≠ PaperLib.Real.kGenFibDomRoot k` of
`PaperLib.Polynomial.kGenFibCharPoly k` satisfies `‖z‖ < PaperLib.Real.kGenFibDomRoot k`. -/
theorem norm_lt_ofReal_kGenFibDomRoot_of_isRoot_ne {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : ((PaperLib.Polynomial.kGenFibCharPoly k).map (_root_.Int.castRingHom ℂ)).IsRoot z)
    (hne : z ≠ (PaperLib.Real.kGenFibDomRoot k : ℂ)) :
    ‖z‖ < PaperLib.Real.kGenFibDomRoot k :=
  (norm_lt_one_of_isRoot_kGenFibCharPoly_ne hk hz hne).trans
    (PaperLib.Real.one_lt_kGenFibDomRoot hk)

/-- Every complex root of `PaperLib.Polynomial.kGenFibCharPoly k` is nonzero (for all `k : ℕ`). -/
theorem isRoot_kGenFibCharPoly_ne_zero (k : ℕ) {z : ℂ}
    (hz : ((PaperLib.Polynomial.kGenFibCharPoly k).map (_root_.Int.castRingHom ℂ)).IsRoot z) :
    z ≠ 0 := by
  rintro rfl
  have hev := IsRoot.def.mp hz
  rw [← coeff_zero_eq_eval_zero, coeff_map, PaperLib.Polynomial.coeff_kGenFibCharPoly] at hev
  cases k with
  | zero => simp at hev
  | succ k => simp at hev

/-- Nonvanishing of the generalized Binet denominator `2 + (k + 1) * (z - 2)` at every complex
root `z` of `PaperLib.Polynomial.kGenFibCharPoly k` for `2 ≤ k`. -/
theorem two_add_succ_mul_sub_two_ne_zero_of_isRoot_kGenFibCharPoly {k : ℕ} (hk : 2 ≤ k)
    {z : ℂ}
    (hz : ((PaperLib.Polynomial.kGenFibCharPoly k).map (_root_.Int.castRingHom ℂ)).IsRoot z) :
    2 + ((k : ℂ) + 1) * (z - 2) ≠ 0 := by
  by_cases hne : z = (PaperLib.Real.kGenFibDomRoot k : ℂ)
  · subst hne
    have hpos := PaperLib.Real.two_add_succ_mul_kGenFibDomRoot_sub_two_pos hk
    rw [show (2 : ℂ) + ((k : ℂ) + 1) * ((PaperLib.Real.kGenFibDomRoot k : ℂ) - 2) =
        ((2 + ((k : ℝ) + 1) * (PaperLib.Real.kGenFibDomRoot k - 2) : ℝ) : ℂ) by
          push_cast; rfl,
      _root_.Complex.ofReal_ne_zero]
    exact hpos.ne'
  · intro h0
    have hk1_ne : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast _root_.Nat.succ_ne_zero k
    have hz_eq : z = 2 * (k : ℂ) / ((k : ℂ) + 1) := by
      apply mul_left_cancel₀ hk1_ne
      rw [mul_div_cancel₀ _ hk1_ne]
      linear_combination h0
    have hnorm_lt : ‖z‖ < 1 := norm_lt_one_of_isRoot_kGenFibCharPoly_ne hk hz hne
    have hnorm_eq : ‖z‖ = 2 * (k : ℝ) / ((k : ℝ) + 1) := by
      rw [hz_eq, norm_div, norm_mul, _root_.Complex.norm_ofNat, _root_.Complex.norm_natCast]
      have hden : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
        rw [show (k : ℂ) + 1 = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
          _root_.Complex.norm_real, _root_.Real.norm_of_nonneg (by positivity)]
      rw [hden]
    have h1_lt : 1 < 2 * (k : ℝ) / ((k : ℝ) + 1) := one_lt_two_mul_div_succ hk
    linarith

end PaperLib.Complex

end ComplexLocalization

section IrreducibilityAndPisot

namespace PaperLib.Polynomial

/-- Distinctness of complex roots of `PaperLib.Polynomial.kGenFibCharPoly k` over any
characteristic-zero field `K` (`2 ≤ k`). -/
theorem nodup_roots_kGenFibCharPoly_map {K : Type*} [Field K] [CharZero K]
    (f : ℤ →+* K) {k : ℕ} (hk : 2 ≤ k) :
    ((kGenFibCharPoly k).map f).roots.Nodup := by
  have hsepℚ : ((kGenFibCharPoly k).map (_root_.Int.castRingHom ℚ)).Separable :=
    separable_map_kGenFibCharPoly hk
  have hf_eq : f = (Rat.castHom K).comp (_root_.Int.castRingHom ℚ) :=
    RingHom.ext fun _ ↦ by simp
  rw [hf_eq, ← _root_.Polynomial.map_map]
  exact _root_.Polynomial.nodup_roots (_root_.Polynomial.Separable.map hsepℚ)

/-- Distinctness of complex roots of `PaperLib.Polynomial.kGenFibCharPoly k` over `ℂ` (`2 ≤ k`). -/
theorem nodup_roots_kGenFibCharPoly {k : ℕ} (hk : 2 ≤ k) :
    ((kGenFibCharPoly k).map (_root_.Int.castRingHom ℂ)).roots.Nodup :=
  nodup_roots_kGenFibCharPoly_map (_root_.Int.castRingHom ℂ) hk

/-- For `2 ≤ k`, `PaperLib.Polynomial.kGenFibCharPoly k` has exactly one complex root (counted
with multiplicity) outside the open unit disk. -/
theorem card_outer_roots_kGenFibCharPoly {k : ℕ} (hk : 2 ≤ k) :
    (((kGenFibCharPoly k).map (_root_.Int.castRingHom ℂ)).roots.filter
      fun z ↦ 1 ≤ ‖z‖).card = 1 := by
  classical
  set P : ℂ[X] := (kGenFibCharPoly k).map (_root_.Int.castRingHom ℂ)
  have hnodup : P.roots.Nodup := nodup_roots_kGenFibCharPoly hk
  have hfilt_eq : P.roots.filter (fun z ↦ 1 ≤ ‖z‖) = {(PaperLib.Real.kGenFibDomRoot k : ℂ)} := by
    refine (Multiset.Nodup.ext (hnodup.filter _) (Multiset.nodup_singleton _)).mpr fun z ↦ ?_
    rw [Multiset.mem_filter, Multiset.mem_singleton]
    constructor
    · rintro ⟨hz, hz1⟩
      by_contra hne
      exact (PaperLib.Complex.norm_lt_one_of_mem_roots_kGenFibCharPoly_ne hk hz hne).not_ge hz1
    · rintro rfl
      refine ⟨PaperLib.Complex.ofReal_kGenFibDomRoot_mem_roots_kGenFibCharPoly hk, ?_⟩
      rw [_root_.Complex.norm_real,
        _root_.Real.norm_of_nonneg (PaperLib.Real.kGenFibDomRoot_pos hk).le]
      exact (PaperLib.Real.one_lt_kGenFibDomRoot hk).le
  rw [hfilt_eq, Multiset.card_singleton]

/-- Irreducibility of `PaperLib.Polynomial.kGenFibCharPoly k` over `ℤ` for all `2 ≤ k`. -/
theorem irreducible_kGenFibCharPoly {k : ℕ} (hk : 2 ≤ k) :
    Irreducible (kGenFibCharPoly k) := by
  have h0 : (kGenFibCharPoly k).coeff 0 ≠ 0 := by
    rw [coeff_kGenFibCharPoly, ite_eq_right (by omega), ite_eq_left (by omega)]
    norm_num
  exact (monic_kGenFibCharPoly k).irreducible_of_card_filter_complex_roots_one_le_norm_eq_one
    h0 (card_outer_roots_kGenFibCharPoly hk)

/-- Irreducibility of `PaperLib.Polynomial.kGenFibCharPoly k` over `ℚ` for all `2 ≤ k`. -/
theorem irreducible_map_rat_kGenFibCharPoly {k : ℕ} (hk : 2 ≤ k) :
    Irreducible ((kGenFibCharPoly k).map (_root_.Int.castRingHom ℚ)) := by
  have hmon := monic_kGenFibCharPoly k
  have hirr := irreducible_kGenFibCharPoly hk
  exact hmon.irreducible_iff_irreducible_map_fraction_map.mp hirr

end PaperLib.Polynomial

namespace PaperLib.Real

/-- For every `k : ℕ`, `PaperLib.Real.kGenFibDomRoot k` is an algebraic integer. -/
theorem isIntegral_kGenFibDomRoot (k : ℕ) : IsIntegral ℤ (kGenFibDomRoot k) := by
  by_cases hk : 2 ≤ k
  · exact ⟨PaperLib.Polynomial.kGenFibCharPoly k, PaperLib.Polynomial.monic_kGenFibCharPoly k,
      aeval_kGenFibDomRoot hk⟩
  · rw [kGenFibDomRoot_of_lt_two (not_le.mp hk)]
    exact isIntegral_zero

/-- The minimal polynomial of `PaperLib.Real.kGenFibDomRoot k` over `ℤ` is
`PaperLib.Polynomial.kGenFibCharPoly k` for all `2 ≤ k`. -/
theorem minpoly_int_kGenFibDomRoot {k : ℕ} (hk : 2 ≤ k) :
    minpoly ℤ (kGenFibDomRoot k) = PaperLib.Polynomial.kGenFibCharPoly k :=
  minpoly_int_eq_of_irreducible_rat (PaperLib.Polynomial.monic_kGenFibCharPoly k)
    (PaperLib.Polynomial.irreducible_map_rat_kGenFibCharPoly hk) (aeval_kGenFibDomRoot hk)

/-- The minimal polynomial of `PaperLib.Real.kGenFibDomRoot k` over `ℚ` is
`(PaperLib.Polynomial.kGenFibCharPoly k).map (Int.castRingHom ℚ)` for all `2 ≤ k`. -/
theorem minpoly_rat_kGenFibDomRoot {k : ℕ} (hk : 2 ≤ k) :
    minpoly ℚ (kGenFibDomRoot k) =
      (PaperLib.Polynomial.kGenFibCharPoly k).map (_root_.Int.castRingHom ℚ) := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (isIntegral_kGenFibDomRoot k),
    minpoly_int_kGenFibDomRoot hk]
  rfl

/-- For every `2 ≤ k`, `PaperLib.Real.kGenFibDomRoot k` is a Pisot number. -/
theorem isPisot_kGenFibDomRoot {k : ℕ} (hk : 2 ≤ k) :
    TauCeti.IsPisot (kGenFibDomRoot k) := by
  refine TauCeti.IsPisot.of_monic (PaperLib.Polynomial.monic_kGenFibCharPoly k)
    (aeval_kGenFibDomRoot hk) (one_lt_kGenFibDomRoot hk) fun z hz hne ↦ ?_
  rw [aroots_def] at hz
  exact PaperLib.Complex.norm_lt_one_of_mem_roots_kGenFibCharPoly_ne hk hz hne

/-- For every `2 ≤ k`, `PaperLib.Real.kGenFibDomRoot k` is a Perron number. -/
theorem isPerron_kGenFibDomRoot {k : ℕ} (hk : 2 ≤ k) : (kGenFibDomRoot k).IsPerron :=
  (isPisot_kGenFibDomRoot hk).isPerron

/-- For every `2 ≤ k`, `PaperLib.Real.kGenFibDomRoot k` is not a Salem number. -/
theorem not_isSalem_kGenFibDomRoot {k : ℕ} (hk : 2 ≤ k) : ¬ (kGenFibDomRoot k).IsSalem :=
  (isPisot_kGenFibDomRoot hk).not_isSalem

/-- The boundary value `PaperLib.Real.kGenFibDomRoot 0 = 0` is not a Pisot number. -/
theorem not_isPisot_kGenFibDomRoot_zero : ¬ TauCeti.IsPisot (kGenFibDomRoot 0) := by
  intro h
  have h1 := h.one_lt
  rw [kGenFibDomRoot_zero] at h1
  linarith

/-- The boundary value `PaperLib.Real.kGenFibDomRoot 1 = 0` is not a Pisot number. -/
theorem not_isPisot_kGenFibDomRoot_one : ¬ TauCeti.IsPisot (kGenFibDomRoot 1) := by
  intro h
  have h1 := h.one_lt
  rw [kGenFibDomRoot_one] at h1
  linarith

end PaperLib.Real

end IrreducibilityAndPisot
