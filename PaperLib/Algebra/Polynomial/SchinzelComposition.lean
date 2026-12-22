module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Schinzel Composition Reducibility for Integer Polynomials

This module proves Schinzel's composition reducibility theorem for integer polynomials of degree
larger than two completely under standard Lean axioms, together with Taylor coefficient-positivity
translations, an explicit universal cubic identity, and sharpness counterexamples at degrees two
and one.

For any polynomial $f \in \mathbb{Z}[X]$ of degree $d > 2$ with positive leading coefficient, there
exists $h \in \mathbb{Z}[X]$ of degree $d - 1$ with positive leading coefficient such that
$f(h(X))$ admits a primitive factor $g \in \mathbb{Z}[X]$ of degree $d$ (and hence a proper
nonconstant factorization in $\mathbb{Z}[X]$, since $\deg(f \circ h) = d(d - 1) > d$).

## Main declarations

* `Polynomial.schinzel_lemma_ten`: Schinzel's composition reducibility theorem for integer
  polynomials of degree $d > 2$ with strictly positive coefficients.
* `Polynomial.exists_pos_coeff_comp_X_add_C`: any integer polynomial with positive leading
  coefficient has strictly positive coefficients after translating by $X + m$ for all sufficiently
  large $m \in \mathbb{N}$.
* `Polynomial.exists_comp_dvd_of_two_lt_natDegree`: constructive extension of Schinzel's
  composition reducibility to arbitrary $f \in \mathbb{Z}[X]$ of degree $d > 2$ with positive
  leading coefficient.
* `Polynomial.exists_proper_factor_comp_of_two_lt_natDegree`: existence of a proper nonconstant
  factor $g \mid f(h(X))$ in $\mathbb{Z}[X]$ whenever $\deg f > 2$ and the leading coefficient of
  $f$ is positive.
* `Polynomial.exists_comp_dvd_of_natDegree_eq_three`: explicit universal cubic factorization for
  every $f \in \mathbb{Z}[X]$ with `f.natDegree = 3` and `0 < f.leadingCoeff`.
* `Polynomial.not_exists_proper_factor_comp_X_sq_add_X_add_one`: sharpness counterexample at
  $d = 2$ showing that $f = X^2 + X + 1$ has strictly positive coefficients yet
  $(X^2 + X + 1) \circ h$ has no proper nonconstant factor in $\mathbb{Z}[X]$ for any linear
  $h \in \mathbb{Z}[X]$.
* `Polynomial.not_exists_comp_dvd_X_add_one`: sharpness counterexample at $d = 1$ showing that
  $f = X + 1$ has strictly positive coefficients yet admits no degree-$0$ polynomial
  $h \in \mathbb{Z}[X]$ with positive leading coefficient and degree-$1$ divisor of
  $(X + 1) \circ h$.

## References

* Thanh Nguyen Cung, Son Duong Hong, *On the largest prime divisor of polynomial and related
  problem*, arXiv:2503.07793 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Polynomial

/-! ### 1. Constructive General-Degree Schinzel Composition Reducibility -/

private lemma schinzel_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (i : ℕ) :
    (∑ j ∈ s, f j).coeff i = ∑ j ∈ s, (f j).coeff i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih => simp [Finset.sum_insert hnot]

private lemma isPrimitive_of_coeff_zero_eq_one {p : ℤ[X]} (hp : p.coeff 0 = 1) :
    p.IsPrimitive := by
  intro r hr
  have hr0 : r ∣ p.coeff 0 := by
    obtain ⟨q, hq⟩ := hr
    have h0 := congr_arg (fun t : ℤ[X] ↦ t.coeff 0) hq
    simp only [coeff_C_mul] at h0
    exact ⟨q.coeff 0, h0⟩
  rw [hp] at hr0
  exact isUnit_of_dvd_one hr0

private lemma taylor_eval_eq_sum_scaled {f : ℤ[X]} {j : ℕ} (hj : j ≤ f.natDegree)
    (m₀ u : ℤ) (hm₀ : m₀ ≠ 0) :
    (hasseDeriv j (f.map (Int.castRingHom ℚ))).eval (-(u : ℚ) / (m₀ : ℚ)) *
        (m₀ : ℚ) ^ (f.natDegree - j) =
      ((∑ r ∈ Finset.range (f.natDegree - j + 1),
        (hasseDeriv j f).coeff r * (-u) ^ r * m₀ ^ (f.natDegree - j - r) : ℤ) : ℚ) := by
  have hm₀q : (m₀ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm₀
  have hdeg : (hasseDeriv j (f.map (Int.castRingHom ℚ))).natDegree ≤ f.natDegree - j := by
    refine (natDegree_hasseDeriv_le _ j).trans ?_
    have hmap := natDegree_map_le (f := Int.castRingHom ℚ) (p := f)
    omega
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_mul]
  push_cast
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ f.natDegree - j := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  rw [hasseDeriv_map, coeff_map, eq_intCast]
  have hpow : (-(u : ℚ) / (m₀ : ℚ)) ^ r * (m₀ : ℚ) ^ (f.natDegree - j) =
      (-(u : ℚ)) ^ r * (m₀ : ℚ) ^ (f.natDegree - j - r) := by
    have hsplit : f.natDegree - j = r + (f.natDegree - j - r) := (Nat.add_sub_cancel' hr_le).symm
    conv_lhs => rw [hsplit, pow_add, div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero r hm₀q)]
  rw [mul_assoc, hpow]
  ring

private lemma exists_schinzel_shift_param_pos (f : ℤ[X]) (hd : 2 < f.natDegree)
    (hlc : 0 < f.leadingCoeff) :
    ∃ k : ℕ, 0 < (-1 : ℤ) ^ f.natDegree *
      ∑ r ∈ Finset.range (f.natDegree + 1),
        f.coeff r * (-( (((f.natDegree : ℤ) - 1) * f.leadingCoeff) * (k : ℤ) +
          f.coeff (f.natDegree - 1) )) ^ r *
          (((f.natDegree : ℤ) - 1) * f.leadingCoeff) ^ (f.natDegree - r) := by
  set d := f.natDegree
  set a := f.leadingCoeff
  set b := f.coeff (d - 1)
  set m₀ : ℤ := ((d : ℤ) - 1) * a
  have hm₀_pos : 0 < m₀ := by
    have hd1 : (2 : ℤ) ≤ (d : ℤ) - 1 := by omega
    nlinarith
  set B : ℤ := ∑ r ∈ Finset.range d, |f.coeff r| * m₀ ^ (d - r)
  have hB_nn : 0 ≤ B :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hm₀_pos.le _)
  set k : ℕ := B.toNat + b.natAbs + 2
  refine ⟨k, ?_⟩
  set u : ℤ := m₀ * (k : ℤ) + b
  have hu_ge : B + 2 ≤ u := by
    have h1 : B ≤ (B.toNat : ℤ) := Int.self_le_toNat B
    have h2 : -(b.natAbs : ℤ) ≤ b := neg_le_of_abs_le (le_of_eq (Int.abs_eq_natAbs b))
    have hk_eq : (k : ℤ) = (B.toNat : ℤ) + (b.natAbs : ℤ) + 2 := by
      simp [k]
    have hm₀2 : (2 : ℤ) ≤ m₀ := by
      have hd1 : (2 : ℤ) ≤ (d : ℤ) - 1 := by omega
      nlinarith
    have hmk : 2 * ((B.toNat : ℤ) + (b.natAbs : ℤ) + 2) ≤ m₀ * (k : ℤ) := by
      rw [← hk_eq]
      exact mul_le_mul_of_nonneg_right hm₀2 (Nat.cast_nonneg k)
    linarith
  have hu_pos : 0 < u := by linarith
  have hlow : |∑ r ∈ Finset.range d, f.coeff r * (-u) ^ r * m₀ ^ (d - r)| ≤ B * u ^ (d - 1) := by
    calc |∑ r ∈ Finset.range d, f.coeff r * (-u) ^ r * m₀ ^ (d - r)|
      _ ≤ ∑ r ∈ Finset.range d, |f.coeff r * (-u) ^ r * m₀ ^ (d - r)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r ∈ Finset.range d, |f.coeff r| * u ^ r * m₀ ^ (d - r) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos hu_pos,
          abs_of_pos (pow_pos hm₀_pos (d - r))]
      _ ≤ ∑ r ∈ Finset.range d, |f.coeff r| * u ^ (d - 1) * m₀ ^ (d - r) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hr_le : r ≤ d - 1 := by
          have := Finset.mem_range.mp hr
          omega
        have hpow : u ^ r ≤ u ^ (d - 1) := pow_le_pow_right₀ (by linarith) hr_le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)) (pow_nonneg hm₀_pos.le _)
      _ = B * u ^ (d - 1) := by
        simp only [B, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
  have htop : (B + 1) * u ^ (d - 1) < a * u ^ d := by
    have hBu : (B + 1) * u ^ (d - 1) < u * u ^ (d - 1) :=
      mul_lt_mul_of_pos_right (by linarith) (pow_pos hu_pos (d - 1))
    have hud : u * u ^ (d - 1) = u ^ d := by
      have hd1 : d = (d - 1) + 1 := by omega
      conv_rhs => rw [hd1, pow_succ']
    have ha1 : 1 ≤ a := hlc
    have hle : u ^ d ≤ a * u ^ d := le_mul_of_one_le_left (pow_nonneg hu_pos.le d) ha1
    linarith
  rw [Finset.sum_range_succ, mul_add]
  have hlead_term : (-1 : ℤ) ^ d * (f.coeff d * (-u) ^ d * m₀ ^ (d - d)) = a * u ^ d := by
    rw [Nat.sub_self, pow_zero, mul_one]
    have hfcd : f.coeff d = a := rfl
    rw [hfcd]
    calc (-1 : ℤ) ^ d * (a * (-u) ^ d)
      _ = a * ((-1 : ℤ) ^ d * (-u) ^ d) := by ring
      _ = a * ((-1 : ℤ) * (-u)) ^ d := by rw [← mul_pow]
      _ = a * u ^ d := by simp
  have htail_abs :
      |(-1 : ℤ) ^ d * ∑ r ∈ Finset.range d, f.coeff r * (-u) ^ r * m₀ ^ (d - r)| ≤
        B * u ^ (d - 1) := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hlow
  have htail_low : -(B * u ^ (d - 1)) ≤
      (-1 : ℤ) ^ d * ∑ r ∈ Finset.range d, f.coeff r * (-u) ^ r * m₀ ^ (d - r) :=
    (abs_le.mp htail_abs).1
  rw [hlead_term]
  have hpow_nn : 0 ≤ u ^ (d - 1) := pow_nonneg hu_pos.le (d - 1)
  linarith

/-- **Constructive Schinzel composition reducibility for general integer polynomials**: for any
`f : ℤ[X]` of degree `d > 2` with positive leading coefficient (without sign restrictions on
lower-degree coefficients), there exist explicit `h, g : ℤ[X]` with `h.natDegree = d - 1`,
`0 < h.leadingCoeff`, `g.natDegree = d`, and `g ∣ f.comp h` in `ℤ[X]`. -/
theorem exists_comp_dvd_of_two_lt_natDegree {f : ℤ[X]} (hd : 2 < f.natDegree)
    (hlc : 0 < f.leadingCoeff) :
    ∃ h g : ℤ[X], h.natDegree = f.natDegree - 1 ∧ 0 < h.leadingCoeff ∧
      g.natDegree = f.natDegree ∧ g ∣ f.comp h := by
  set d : ℕ := f.natDegree
  set a : ℤ := f.leadingCoeff
  set b : ℤ := f.coeff (d - 1)
  set m₀ : ℤ := ((d : ℤ) - 1) * a
  have hm₀_pos : 0 < m₀ := by
    have hd1 : (2 : ℤ) ≤ (d : ℤ) - 1 := by omega
    nlinarith
  set M : ℤ := m₀ ^ 2 * a
  have hM_pos : 0 < M := mul_pos (pow_pos hm₀_pos 2) hlc
  obtain ⟨k, hk_pos⟩ := exists_schinzel_shift_param_pos f hd hlc
  set u : ℤ := m₀ * (k : ℤ) + b
  set qCoeff : ℕ → ℤ := fun j ↦
    (-1 : ℤ) ^ (d - j) *
      (∑ r ∈ Finset.range (d - j + 1), (hasseDeriv j f).coeff r * (-u) ^ r * m₀ ^ (d - j - r)) *
      (m₀ * a) ^ (d - j - 2)
  have hq0_pos : 0 < qCoeff 0 := by
    simp only [qCoeff, Nat.sub_zero, hasseDeriv_zero]
    exact mul_pos hk_pos (pow_pos (mul_pos hm₀_pos hlc) (d - 2))
  set c₀ : ℤ := ((d : ℤ) - 1) * (k : ℤ)
  set c₁ : ℤ := ((d : ℤ) * (k : ℤ) * m₀ + b) * m₀ * a
  set h : ℤ[X] := C c₀ + ∑ j ∈ Finset.range (d - 1), C (qCoeff j) * X ^ (d - 1 - j)
  set g : ℤ[X] := 1 + C c₁ * X + C M * X * (h - C c₀)
  have hh_coeff_top : h.coeff (d - 1) = qCoeff 0 := by
    have hc0 : (C c₀ : ℤ[X]).coeff (d - 1) = 0 := by
      rw [coeff_C, ite_eq_right_iff]
      intro h0
      omega
    rw [coeff_add, hc0, zero_add, schinzel_sum_coeff, Finset.sum_eq_single 0
      (fun j hj hjn ↦ ?_) (fun h0 ↦ absurd (Finset.mem_range.mpr (by omega)) h0)]
    · simp only [Nat.sub_zero, coeff_C_mul, coeff_X_pow, ite_true, mul_one]
    · have hj_lt : j < d - 1 := Finset.mem_range.mp hj
      simp only [coeff_C_mul, coeff_X_pow]
      split_ifs with h_eq
      · omega
      · simp
  have hh_deg : h.natDegree = d - 1 := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero (by rw [hh_coeff_top]; exact hq0_pos.ne'))
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
    exact (natDegree_C_mul_le _ _).trans (by simp)
  have hh_lc : 0 < h.leadingCoeff := by
    rw [leadingCoeff, hh_deg, hh_coeff_top]
    exact hq0_pos
  have hg_sub : C M * X * (h - C c₀) =
      ∑ j ∈ Finset.range (d - 1), C (M * qCoeff j) * X ^ (d - j) := by
    have hh_sub : h - C c₀ = ∑ j ∈ Finset.range (d - 1), C (qCoeff j) * X ^ (d - 1 - j) := by
      simp [h]
    rw [hh_sub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < d - 1 := Finset.mem_range.mp hj
    have hexp : d - 1 - j + 1 = d - j := by omega
    calc C M * X * (C (qCoeff j) * X ^ (d - 1 - j))
      _ = (C M * C (qCoeff j)) * (X ^ (d - 1 - j) * X) := by ring
      _ = C (M * qCoeff j) * X ^ (d - j) := by rw [← C_mul, ← pow_succ, hexp]
  have hg_coeff0 : g.coeff 0 = 1 := by
    have hcx0 : (C c₁ * X : ℤ[X]).coeff 0 = 0 := by simp
    have hsum0 : (∑ j ∈ Finset.range (d - 1), C (M * qCoeff j) * X ^ (d - j)).coeff 0 = 0 := by
      rw [schinzel_sum_coeff, Finset.sum_eq_zero]
      intro j hj
      have hj_lt : j < d - 1 := Finset.mem_range.mp hj
      have hxp0 : (X ^ (d - j) : ℤ[X]).coeff 0 = 0 := by
        rw [coeff_X_pow]
        exact ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by omega))
      rw [coeff_C_mul, hxp0, mul_zero]
    dsimp only [g]
    rw [hg_sub, coeff_add, coeff_add, AddMonoidAlgebra.coeff_one_zero, hcx0, hsum0, add_zero,
      add_zero]
  have hg_coeff_top : g.coeff d = M * qCoeff 0 := by
    have h1d : (1 : ℤ[X]).coeff d = 0 := by
      rw [coeff_one]
      exact ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by omega))
    have hcxd : (C c₁ * X : ℤ[X]).coeff d = 0 := by
      rw [coeff_C_mul_X]
      exact ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by omega))
    dsimp only [g]
    rw [hg_sub, coeff_add, coeff_add, h1d, hcxd, zero_add, zero_add, schinzel_sum_coeff,
      Finset.sum_eq_single 0 (fun j hj hjn ↦ ?_)
        (fun h0 ↦ absurd (Finset.mem_range.mpr (by omega)) h0)]
    · rw [Nat.sub_zero, coeff_C_mul, coeff_X_pow_self, mul_one]
    · have hj_lt : j < d - 1 := Finset.mem_range.mp hj
      have hxpd : (X ^ (d - j) : ℤ[X]).coeff d = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [natDegree_X_pow]; omega)
      rw [coeff_C_mul, hxpd, mul_zero]
  have hg_deg : g.natDegree = d := by
    refine le_antisymm ?_
      (le_natDegree_of_ne_zero (by rw [hg_coeff_top]; exact (mul_pos hM_pos hq0_pos).ne'))
    dsimp only [g]
    rw [hg_sub]
    refine (natDegree_add_le _ _).trans
      (max_le ((natDegree_add_le _ _).trans (max_le (by simp) ?_)) ?_)
    · exact (natDegree_C_mul_le _ _).trans (by simp; omega)
    · refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
      exact (natDegree_C_mul_le _ _).trans (by simp)
  have hg_prim : g.IsPrimitive := isPrimitive_of_coeff_zero_eq_one hg_coeff0
  refine ⟨h, g, hh_deg, hh_lc, hg_deg, ?_⟩
  rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast g (f.comp h) hg_prim]
  set φ : ℤ →+* ℚ := Int.castRingHom ℚ
  set fQ : ℚ[X] := f.map φ
  set gQ : ℚ[X] := g.map φ
  set hQ : ℚ[X] := h.map φ
  set K : ℚ := (u : ℚ) / (m₀ : ℚ)
  have hm₀q_ne : (m₀ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm₀_pos.ne'
  have haq_ne : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hlc.ne'
  have hMq_ne : (M : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hM_pos.ne'
  have hTaylor : fQ =
      ∑ j ∈ Finset.range (d + 1), C ((hasseDeriv j fQ).eval (-K)) * (X + C K) ^ j := by
    have hsum := sum_taylor_eq fQ (-K)
    have ht_deg : (taylor (-K) fQ).natDegree ≤ d := by
      rw [natDegree_taylor]
      exact natDegree_map_le
    rw [sum_over_range' _ (by simp) (d + 1) (Nat.lt_succ_of_le ht_deg)] at hsum
    conv_lhs => rw [← hsum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [taylor_coeff, map_neg, sub_neg_eq_add]
  have hcomp_eq : fQ.comp hQ =
      ∑ j ∈ Finset.range (d + 1), C ((hasseDeriv j fQ).eval (-K)) * (hQ + C K) ^ j := by
    conv_lhs => rw [hTaylor]
    simp only [sum_comp, mul_comp, C_comp, pow_comp, add_comp, X_comp]
  have hgQ_eq : gQ = 1 + C (c₁ : ℚ) * X + C (M : ℚ) * X * (hQ - C (c₀ : ℚ)) := by
    simp [gQ, g, hQ, φ]
  have hMX_rel : C (M : ℚ) * X * (hQ + C K) = gQ - 1 := by
    have hc1_eq : (c₁ : ℚ) = (M : ℚ) * ((c₀ : ℚ) + K) := by
      have hm_eq : (m₀ : ℚ) = ((d : ℚ) - 1) * (a : ℚ) := by push_cast [m₀]; ring
      have hK_eq : K = (k : ℚ) + (b : ℚ) / (m₀ : ℚ) := by
        simp only [K, u]
        push_cast
        rw [add_div, mul_div_cancel_left₀ _ hm₀q_ne]
      rw [hK_eq]
      push_cast [c₁, c₀, M]
      field_simp [hm₀q_ne]
      ring
    rw [hgQ_eq, hc1_eq]
    simp only [map_mul, map_add]
    ring
  have hpow_mul : (C (M : ℚ) * X) ^ d * fQ.comp hQ =
      ∑ j ∈ Finset.range (d + 1),
        C ((hasseDeriv j fQ).eval (-K)) * (C (M : ℚ) * X) ^ (d - j) * (gQ - 1) ^ j := by
    rw [hcomp_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hsplit : (C (M : ℚ) * X) ^ d = (C (M : ℚ) * X) ^ (d - j) * (C (M : ℚ) * X) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hj_le]
    calc (C (M : ℚ) * X) ^ d * (C ((hasseDeriv j fQ).eval (-K)) * (hQ + C K) ^ j)
      _ = C ((hasseDeriv j fQ).eval (-K)) *
            ((C (M : ℚ) * X) ^ (d - j) * ((C (M : ℚ) * X) ^ j * (hQ + C K) ^ j)) := by
          rw [hsplit]; ring
      _ = C ((hasseDeriv j fQ).eval (-K)) * (C (M : ℚ) * X) ^ (d - j) *
            (C (M : ℚ) * X * (hQ + C K)) ^ j := by rw [← mul_pow]; ring
      _ = C ((hasseDeriv j fQ).eval (-K)) * (C (M : ℚ) * X) ^ (d - j) * (gQ - 1) ^ j := by
          rw [hMX_rel]
  let Rrem : ℚ[X] := ∑ j ∈ Finset.range (d + 1),
    C ((hasseDeriv j fQ).eval (-K)) * (C (M : ℚ) * X) ^ (d - j) * (-1 : ℚ[X]) ^ j
  have hdvd_diff : gQ ∣ (C (M : ℚ) * X) ^ d * fQ.comp hQ - Rrem := by
    rw [hpow_mul, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun j _ ↦ ?_
    have hfac : C ((hasseDeriv j fQ).eval (-K)) * (C (M : ℚ) * X) ^ (d - j) * (gQ - 1) ^ j -
        C ((hasseDeriv j fQ).eval (-K)) * (C (M : ℚ) * X) ^ (d - j) * (-1 : ℚ[X]) ^ j =
        C ((hasseDeriv j fQ).eval (-K)) * (C (M : ℚ) * X) ^ (d - j) *
          ((gQ - 1) ^ j - (-1 : ℚ[X]) ^ j) := by ring
    rw [hfac]
    have hdvd_pow : gQ ∣ (gQ - 1) ^ j - (-1 : ℚ[X]) ^ j := by
      have hsub : (gQ - 1 : ℚ[X]) - (-1 : ℚ[X]) = gQ := by ring
      exact dvd_trans (dvd_of_eq hsub.symm) (sub_dvd_pow_sub_pow (gQ - 1) (-1) j)
    exact dvd_mul_of_dvd_right hdvd_pow _
  have hRrem_eq : Rrem = C ((-1 : ℚ) ^ d * (a : ℚ)) * gQ := by
    have hRrem_split : Rrem =
        C ((hasseDeriv d fQ).eval (-K)) * (C (M : ℚ) * X) ^ (d - d) * (-1 : ℚ[X]) ^ d +
        (C ((hasseDeriv (d - 1) fQ).eval (-K)) * (C (M : ℚ) * X) ^ (d - (d - 1)) *
          (-1 : ℚ[X]) ^ (d - 1) +
        ∑ j ∈ Finset.range (d - 1),
          C ((hasseDeriv j fQ).eval (-K)) * (C (M : ℚ) * X) ^ (d - j) * (-1 : ℚ[X]) ^ j) := by
      dsimp only [Rrem]
      rw [Finset.sum_range_succ]
      have hd_eq : d = (d - 1) + 1 := by omega
      conv_lhs =>
        arg 1
        arg 1
        rw [hd_eq]
      rw [Finset.sum_range_succ]
      ring
    have hterm_d : (hasseDeriv d fQ).eval (-K) = (a : ℚ) := by
      have hdeg_d : (hasseDeriv d fQ).natDegree = 0 := by
        have hle := natDegree_hasseDeriv_le fQ d
        have hmap : fQ.natDegree ≤ d := natDegree_map_le
        omega
      rw [eq_C_of_natDegree_eq_zero hdeg_d, eval_C, show fQ = f.map φ from rfl,
        hasseDeriv_map, coeff_map, eq_intCast, hasseDeriv_coeff, Nat.zero_add,
        Nat.choose_self, Nat.cast_one, one_mul]
      rfl
    have hterm_d1 : (hasseDeriv (d - 1) fQ).eval (-K) = -(a : ℚ) * ((c₁ : ℚ) / (M : ℚ)) := by
      have hdeg_d1 : (hasseDeriv (d - 1) fQ).natDegree ≤ 1 := by
        have hle := natDegree_hasseDeriv_le fQ (d - 1)
        have hmap : fQ.natDegree ≤ d := natDegree_map_le
        omega
      rw [eq_X_add_C_of_natDegree_le_one hdeg_d1, show fQ = f.map φ from rfl]
      simp only [eval_add, eval_mul, eval_C, eval_X, hasseDeriv_map, coeff_map, eq_intCast,
        hasseDeriv_coeff]
      have hsub1 : 1 + (d - 1) = d := by omega
      have hsub0 : 0 + (d - 1) = d - 1 := by omega
      rw [hsub1, hsub0, show Nat.choose d (d - 1) = d by
        rw [← Nat.choose_symm (by omega : d - 1 ≤ d),
          Nat.sub_sub_self (by omega), Nat.choose_one_right], Nat.choose_self]
      have hm_eq : (m₀ : ℚ) = ((d : ℚ) - 1) * (a : ℚ) := by push_cast [m₀]; ring
      have hK_eq : K = (k : ℚ) + (b : ℚ) / (m₀ : ℚ) := by
        simp only [K, u]; push_cast; rw [add_div, mul_div_cancel_left₀ _ hm₀q_ne]
      rw [hK_eq]
      have hfcd : f.coeff d = a := rfl
      have hfcb : f.coeff (d - 1) = b := rfl
      rw [hfcd, hfcb]
      push_cast [c₁, M]
      field_simp [hm₀q_ne, haq_ne]
      rw [hm_eq]
      ring
    have hterm_low : ∀ j ∈ Finset.range (d - 1),
        C ((hasseDeriv j fQ).eval (-K)) * (C (M : ℚ) * X) ^ (d - j) * (-1 : ℚ[X]) ^ j =
        C ((-1 : ℚ) ^ d * (a : ℚ)) * (C ((M : ℚ) * (qCoeff j : ℚ)) * X ^ (d - j)) := by
      intro j hj
      have hj_lt : j < d - 1 := Finset.mem_range.mp hj
      have hj_le : j ≤ d := by omega
      have hev := taylor_eval_eq_sum_scaled hj_le m₀ u hm₀_pos.ne'
      have hev_neg : -(u : ℚ) / (m₀ : ℚ) = -K := by simp only [K, neg_div]
      rw [hev_neg] at hev
      have hq_rat : (qCoeff j : ℚ) = (-1 : ℚ) ^ (d - j) *
          ((hasseDeriv j fQ).eval (-K) * (m₀ : ℚ) ^ (d - j)) *
          ((m₀ : ℚ) * (a : ℚ)) ^ (d - j - 2) := by
        simp only [qCoeff, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
        rw [← hev]
      have hM_split : (M : ℚ) ^ (d - j) =
          (m₀ : ℚ) ^ (d - j) * ((m₀ : ℚ) * (a : ℚ)) ^ (d - j - 2) * (M : ℚ) * (a : ℚ) := by
        have he1 : 2 * (d - j) = (d - j) + (d - j - 2) + 2 := by omega
        have he2 : d - j = (d - j - 2) + 2 := by omega
        have ha_pow : (a : ℚ) ^ (d - j) = (a : ℚ) ^ (d - j - 2) * (a : ℚ) ^ 2 := by
          rw [← pow_add, ← he2]
        calc (M : ℚ) ^ (d - j)
          _ = ((m₀ : ℚ) ^ 2 * (a : ℚ)) ^ (d - j) := by push_cast [M]; rfl
          _ = (m₀ : ℚ) ^ (2 * (d - j)) * (a : ℚ) ^ (d - j) := by rw [mul_pow, ← pow_mul]
          _ = ((m₀ : ℚ) ^ (d - j) * (m₀ : ℚ) ^ (d - j - 2) * (m₀ : ℚ) ^ 2) *
                ((a : ℚ) ^ (d - j - 2) * (a : ℚ) ^ 2) := by
              rw [he1, pow_add, pow_add, ha_pow]
          _ = (m₀ : ℚ) ^ (d - j) * ((m₀ : ℚ) * (a : ℚ)) ^ (d - j - 2) *
                ((m₀ : ℚ) ^ 2 * (a : ℚ)) * (a : ℚ) := by rw [mul_pow]; ring
          _ = (m₀ : ℚ) ^ (d - j) * ((m₀ : ℚ) * (a : ℚ)) ^ (d - j - 2) * (M : ℚ) * (a : ℚ) := by
              push_cast [M]; rfl
      have hneg_pow : (-1 : ℚ) ^ j * (-1 : ℚ) ^ (d - j) = (-1 : ℚ) ^ d := by
        rw [← pow_add, Nat.add_sub_cancel' hj_le]
      have hneg_sq : (-1 : ℚ) ^ (d - j) * (-1 : ℚ) ^ (d - j) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      have hcoeff_eq : (hasseDeriv j fQ).eval (-K) * (M : ℚ) ^ (d - j) * (-1 : ℚ) ^ j =
          (-1 : ℚ) ^ d * (a : ℚ) * ((M : ℚ) * (qCoeff j : ℚ)) := by
        rw [hq_rat, hM_split]
        calc (hasseDeriv j fQ).eval (-K) *
              ((m₀ : ℚ) ^ (d - j) * ((m₀ : ℚ) * (a : ℚ)) ^ (d - j - 2) * (M : ℚ) * (a : ℚ)) *
              (-1 : ℚ) ^ j
          _ = (((-1 : ℚ) ^ (d - j) * (-1 : ℚ) ^ (d - j)) * (-1 : ℚ) ^ j) *
                ((hasseDeriv j fQ).eval (-K) * (m₀ : ℚ) ^ (d - j) *
                  ((m₀ : ℚ) * (a : ℚ)) ^ (d - j - 2) * (M : ℚ) * (a : ℚ)) := by
            rw [hneg_sq]; ring
          _ = (-1 : ℚ) ^ d * (a : ℚ) *
                ((M : ℚ) * ((-1 : ℚ) ^ (d - j) *
                  ((hasseDeriv j fQ).eval (-K) * (m₀ : ℚ) ^ (d - j)) *
                  ((m₀ : ℚ) * (a : ℚ)) ^ (d - j - 2))) := by
            have hd1 : (-1 : ℚ) ^ (d - j) * (-1 : ℚ) ^ j = (-1 : ℚ) ^ d := by
              rw [mul_comm, hneg_pow]
            calc (((-1 : ℚ) ^ (d - j) * (-1 : ℚ) ^ (d - j)) * (-1 : ℚ) ^ j) *
                  ((hasseDeriv j fQ).eval (-K) * (m₀ : ℚ) ^ (d - j) *
                    ((m₀ : ℚ) * (a : ℚ)) ^ (d - j - 2) * (M : ℚ) * (a : ℚ))
              _ = ((-1 : ℚ) ^ (d - j) * (-1 : ℚ) ^ j) * (-1 : ℚ) ^ (d - j) *
                    ((hasseDeriv j fQ).eval (-K) * (m₀ : ℚ) ^ (d - j) *
                      ((m₀ : ℚ) * (a : ℚ)) ^ (d - j - 2) * (M : ℚ) * (a : ℚ)) := by ring
              _ = (-1 : ℚ) ^ d * (a : ℚ) *
                    ((M : ℚ) * ((-1 : ℚ) ^ (d - j) *
                      ((hasseDeriv j fQ).eval (-K) * (m₀ : ℚ) ^ (d - j)) *
                      ((m₀ : ℚ) * (a : ℚ)) ^ (d - j - 2))) := by
                rw [hd1]; ring
      rw [mul_pow, ← C_pow]
      have hcast_neg : (-1 : ℚ[X]) ^ j = C ((-1 : ℚ) ^ j) := by simp
      rw [hcast_neg]
      calc C ((hasseDeriv j fQ).eval (-K)) * (C ((M : ℚ) ^ (d - j)) * X ^ (d - j)) *
            C ((-1 : ℚ) ^ j)
        _ = (C ((hasseDeriv j fQ).eval (-K)) * C ((M : ℚ) ^ (d - j)) * C ((-1 : ℚ) ^ j)) *
              X ^ (d - j) := by ring
        _ = C ((hasseDeriv j fQ).eval (-K) * (M : ℚ) ^ (d - j) * (-1 : ℚ) ^ j) *
              X ^ (d - j) := by simp only [← C_mul]
        _ = C ((-1 : ℚ) ^ d * (a : ℚ) * ((M : ℚ) * (qCoeff j : ℚ))) * X ^ (d - j) := by
          rw [hcoeff_eq]
        _ = C ((-1 : ℚ) ^ d * (a : ℚ)) * (C ((M : ℚ) * (qCoeff j : ℚ)) * X ^ (d - j)) := by
          rw [C_mul, mul_assoc]
    have hgQ_exp : gQ = 1 + C (c₁ : ℚ) * X +
        ∑ j ∈ Finset.range (d - 1), C ((M : ℚ) * (qCoeff j : ℚ)) * X ^ (d - j) := by
      have hg_exp : g = 1 + C c₁ * X +
          ∑ j ∈ Finset.range (d - 1), C (M * qCoeff j) * X ^ (d - j) := by
        dsimp only [g]
        rw [hg_sub]
      rw [show gQ = g.map φ from rfl, hg_exp]
      simp [Polynomial.map_sum, φ]
    rw [hRrem_split, hterm_d, hterm_d1, Nat.sub_self, pow_zero, mul_one,
      show d - (d - 1) = 1 by omega, pow_one]
    rw [Finset.sum_congr rfl hterm_low, ← Finset.mul_sum, hgQ_exp]
    have hpow_d1 : (-1 : ℚ[X]) ^ (d - 1) = C ((-1 : ℚ) ^ (d - 1)) := by simp
    have hpow_d : (-1 : ℚ[X]) ^ d = C ((-1 : ℚ) ^ d) := by simp
    have hneg_d : (-1 : ℚ) ^ d = -((-1 : ℚ) ^ (d - 1)) := by
      have hd_eq : d = (d - 1) + 1 := by omega
      conv_lhs => rw [hd_eq, pow_succ]
      ring
    rw [hpow_d1, hpow_d]
    have hmid : C (-(a : ℚ) * ((c₁ : ℚ) / (M : ℚ))) * (C (M : ℚ) * X) * C ((-1 : ℚ) ^ (d - 1)) =
        C ((-1 : ℚ) ^ d * (a : ℚ)) * (C (c₁ : ℚ) * X) := by
      have h1 : -(a : ℚ) * ((c₁ : ℚ) / (M : ℚ)) * (M : ℚ) * (-1 : ℚ) ^ (d - 1) =
          (-1 : ℚ) ^ d * (a : ℚ) * (c₁ : ℚ) := by
        rw [hneg_d]
        field_simp [hMq_ne]
      calc C (-(a : ℚ) * ((c₁ : ℚ) / (M : ℚ))) * (C (M : ℚ) * X) * C ((-1 : ℚ) ^ (d - 1))
        _ = (C (-(a : ℚ) * ((c₁ : ℚ) / (M : ℚ))) * C (M : ℚ) * C ((-1 : ℚ) ^ (d - 1))) *
              X := by ring
        _ = C (-(a : ℚ) * ((c₁ : ℚ) / (M : ℚ)) * (M : ℚ) * (-1 : ℚ) ^ (d - 1)) * X := by
              simp only [← C_mul]
        _ = C ((-1 : ℚ) ^ d * (a : ℚ) * (c₁ : ℚ)) * X := by rw [h1]
        _ = C ((-1 : ℚ) ^ d * (a : ℚ)) * (C (c₁ : ℚ) * X) := by rw [C_mul, mul_assoc]
    rw [hmid]
    simp only [← C_mul]
    rw [mul_comm (a : ℚ) ((-1 : ℚ) ^ d)]
    ring
  have hdvd_mul : gQ ∣ (C (M : ℚ) * X) ^ d * fQ.comp hQ := by
    rw [hRrem_eq] at hdvd_diff
    simpa [sub_add_cancel] using dvd_add hdvd_diff (dvd_mul_left gQ (C ((-1 : ℚ) ^ d * (a : ℚ))))
  have hcop_X : IsCoprime gQ X := by
    have hg_unit : gQ = 1 + X * (C (c₁ : ℚ) + C (M : ℚ) * (hQ - C (c₀ : ℚ))) := by
      rw [hgQ_eq]
      ring
    refine ⟨1, -(C (c₁ : ℚ) + C (M : ℚ) * (hQ - C (c₀ : ℚ))), ?_⟩
    rw [hg_unit]
    ring
  have hcop_M : IsCoprime gQ (C (M : ℚ)) :=
    ⟨0, C ((M : ℚ)⁻¹), by rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hMq_ne, C_1]⟩
  have hcop_pow : IsCoprime gQ ((C (M : ℚ) * X) ^ d) :=
    (hcop_M.mul_right hcop_X).pow_right
  rw [Polynomial.map_comp]
  exact hcop_pow.dvd_of_dvd_mul_left hdvd_mul

/-- **Schinzel's composition reducibility theorem** (A. Schinzel, *Acta Arith.* 13 (1967),
177--236, Lemma 10): for any integer polynomial `f : ℤ[X]` of degree `d > 2` with strictly positive
coefficients `0 < f.coeff i` (`i ≤ d`), there exists `h : ℤ[X]` of degree `d - 1` with
`0 < h.leadingCoeff` such that `f.comp h` admits a factor `g : ℤ[X]` of degree `d` in `ℤ[X]`. -/
theorem schinzel_lemma_ten {f : ℤ[X]} (hd : 2 < f.natDegree)
    (hpos : ∀ i ≤ f.natDegree, 0 < f.coeff i) :
    ∃ h g : ℤ[X], h.natDegree = f.natDegree - 1 ∧ 0 < h.leadingCoeff ∧
      g.natDegree = f.natDegree ∧ g ∣ f.comp h :=
  exists_comp_dvd_of_two_lt_natDegree hd (hpos f.natDegree le_rfl)

/-! ### 2. Positive Coefficient Translation and Proper Factor Corollary -/

private lemma eventually_eval_pos_of_leadingCoeff_pos {p : ℤ[X]} (hp : 0 < p.leadingCoeff) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → 0 < p.eval (m : ℤ) := by
  rcases Nat.eq_zero_or_pos p.natDegree with hd0 | hdpos
  · refine ⟨0, fun m _ ↦ ?_⟩
    rw [eq_C_of_natDegree_eq_zero hd0, eval_C]
    simpa [leadingCoeff, hd0] using hp
  · let d := p.natDegree
    let B : ℕ := ∑ j ∈ Finset.range d, (p.coeff j).natAbs
    refine ⟨B + 1, fun m hm ↦ ?_⟩
    have hm1 : (1 : ℤ) ≤ (m : ℤ) := by omega
    have hmB : (B : ℤ) + 1 ≤ (m : ℤ) := by exact_mod_cast hm
    have hlow : -((B : ℤ) * (m : ℤ) ^ (d - 1)) ≤
        ∑ j ∈ Finset.range d, p.coeff j * (m : ℤ) ^ j := by
      have hsum_eq : -((B : ℤ) * (m : ℤ) ^ (d - 1)) =
          ∑ j ∈ Finset.range d, -(((p.coeff j).natAbs : ℤ) * (m : ℤ) ^ (d - 1)) := by
        simp [B, Finset.sum_mul, Finset.sum_neg_distrib]
      rw [hsum_eq]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjd : j ≤ d - 1 := by
        have := Finset.mem_range.mp hj
        omega
      have hpow_nonneg : (0 : ℤ) ≤ (m : ℤ) ^ j := pow_nonneg (by omega) j
      have hpow_le : (m : ℤ) ^ j ≤ (m : ℤ) ^ (d - 1) := pow_le_pow_right₀ hm1 hjd
      have h1 : -(((p.coeff j).natAbs : ℤ) * (m : ℤ) ^ (d - 1)) ≤
          -(((p.coeff j).natAbs : ℤ) * (m : ℤ) ^ j) := by
        nlinarith [Nat.cast_nonneg (α := ℤ) (p.coeff j).natAbs]
      have h2 : -((p.coeff j).natAbs : ℤ) ≤ p.coeff j :=
        neg_le_of_abs_le (le_of_eq (Int.abs_eq_natAbs _))
      have h3 : -(((p.coeff j).natAbs : ℤ) * (m : ℤ) ^ j) ≤ p.coeff j * (m : ℤ) ^ j := by
        nlinarith
      exact h1.trans h3
    have hpow_pos : (0 : ℤ) < (m : ℤ) ^ (d - 1) := pow_pos (by omega) (d - 1)
    have htop : ((B : ℤ) + 1) * (m : ℤ) ^ (d - 1) ≤ p.leadingCoeff * (m : ℤ) ^ d := by
      have hmpow : (m : ℤ) ^ d = (m : ℤ) * (m : ℤ) ^ (d - 1) := by
        conv_lhs => rw [show d = d - 1 + 1 by omega]
        rw [pow_succ']
      rw [hmpow]
      have h1 : ((B : ℤ) + 1) * (m : ℤ) ^ (d - 1) ≤ (m : ℤ) * (m : ℤ) ^ (d - 1) :=
        mul_le_mul_of_nonneg_right hmB hpow_pos.le
      have hlc1 : (1 : ℤ) ≤ p.leadingCoeff := hp
      have hm_nonneg : (0 : ℤ) ≤ (m : ℤ) * (m : ℤ) ^ (d - 1) := by positivity
      have h2 : (m : ℤ) * (m : ℤ) ^ (d - 1) ≤ p.leadingCoeff * ((m : ℤ) * (m : ℤ) ^ (d - 1)) :=
        le_mul_of_one_le_left hm_nonneg hlc1
      exact h1.trans h2
    rw [eval_eq_sum_range, Finset.sum_range_succ]
    change 0 < (∑ j ∈ Finset.range d, p.coeff j * (m : ℤ) ^ j) + p.leadingCoeff * (m : ℤ) ^ d
    linarith

private lemma leadingCoeff_hasseDeriv_pos {f : ℤ[X]} (hlc : 0 < f.leadingCoeff)
    {i : ℕ} (hi : i ≤ f.natDegree) :
    0 < (hasseDeriv i f).leadingCoeff := by
  have hc_pos : 0 < (hasseDeriv i f).coeff (f.natDegree - i) := by
    rw [hasseDeriv_coeff, Nat.sub_add_cancel hi, ← leadingCoeff]
    exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hi)) hlc
  have hdeg : (hasseDeriv i f).natDegree = f.natDegree - i :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_hasseDeriv_le f i) hc_pos.ne'
  rwa [leadingCoeff, hdeg]

/-- For any integer polynomial `f : ℤ[X]` with positive leading coefficient, translating by
`X + C m` renders every coefficient up to `f.natDegree` strictly positive for all sufficiently
large `m : ℕ`. -/
theorem exists_pos_coeff_comp_X_add_C {f : ℤ[X]} (hlc : 0 < f.leadingCoeff) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ i ≤ f.natDegree, 0 < (f.comp (X + C (m : ℤ))).coeff i := by
  classical
  have hex : ∀ i ∈ Finset.range (f.natDegree + 1),
      ∃ N : ℕ, ∀ m : ℕ, N ≤ m → 0 < (hasseDeriv i f).eval (m : ℤ) := by
    intro i hi
    exact eventually_eval_pos_of_leadingCoeff_pos
      (leadingCoeff_hasseDeriv_pos hlc (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  choose N_fn hN_fn using hex
  refine ⟨(Finset.range (f.natDegree + 1)).sup fun i ↦
    if h : i ∈ Finset.range (f.natDegree + 1) then N_fn i h else 0, fun m hm i hi ↦ ?_⟩
  have himem : i ∈ Finset.range (f.natDegree + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
  have hle : N_fn i himem ≤ m := by
    refine le_trans ?_ hm
    have hsup := Finset.le_sup (f := fun j ↦
      if h : j ∈ Finset.range (f.natDegree + 1) then N_fn j h else 0) himem
    simpa [himem] using hsup
  rw [← taylor_apply, taylor_coeff]
  exact hN_fn i himem m hle

/-- Every integer polynomial `f : ℤ[X]` of degree `d > 2` with positive leading coefficient admits
a composition `f.comp h` with `h.natDegree = d - 1` and `0 < h.leadingCoeff` having a proper
nonconstant factor `g` in `ℤ[X]`. -/
theorem exists_proper_factor_comp_of_two_lt_natDegree {f : ℤ[X]} (hd : 2 < f.natDegree)
    (hlc : 0 < f.leadingCoeff) :
    ∃ h g : ℤ[X], h.natDegree = f.natDegree - 1 ∧ 0 < h.leadingCoeff ∧
      1 ≤ g.natDegree ∧ g.natDegree < (f.comp h).natDegree ∧ g ∣ f.comp h := by
  obtain ⟨h, g, hh_deg, hh_lc, hg_deg, hdvd⟩ := exists_comp_dvd_of_two_lt_natDegree hd hlc
  refine ⟨h, g, hh_deg, hh_lc, ?_, ?_, hdvd⟩
  · omega
  · rw [natDegree_comp, hg_deg, hh_deg]
    have hsub : 2 ≤ f.natDegree - 1 := by omega
    nlinarith

/-! ### 3. Constructive Cubic Base Case (`d = 3`) Under Standard Lean Axioms -/

private lemma eq_cubic_of_natDegree_le_three {p : ℤ[X]} (hp : p.natDegree ≤ 3) :
    p = C (p.coeff 3) * X ^ 3 + C (p.coeff 2) * X ^ 2 +
      C (p.coeff 1) * X + C (p.coeff 0) := by
  ext n
  rcases le_or_gt n 3 with hn | hn
  · interval_cases n <;>
      simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X] <;>
      norm_num
  · have h0 : p.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hn)
    have h1 : (C (p.coeff 3) * X ^ 3 + C (p.coeff 2) * X ^ 2 +
        C (p.coeff 1) * X + C (p.coeff 0)).coeff n = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt natDegree_cubic_le hn)
    rw [h0, h1]

private lemma cubic_comp_factorization_identity (a b c d : ℤ) :
    let P := 1 + b + a * c + a ^ 2 * d
    let R := 3 + 2 * b + a * c
    let h₁ : ℤ[X] := C (-a * P) * X ^ 2 + C (2 * P - R) * X + C (-a * d)
    let L₂ : ℤ[X] := C (a * P) * X + C (R - P)
    let g₁ : ℤ[X] := (1 - C a * X) * L₂ ^ 2 - C (b + 3) * L₂ + C P
    let g₂ : ℤ[X] := C (a * P) * X ^ 3 + C (R - 3 * P) * X ^ 2 +
      C (3 * a * d + c) * X + C (-d)
    (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).comp h₁ = g₁ * g₂ := by
  intro P R h₁ L₂ g₁ g₂
  simp only [add_comp, mul_comp, pow_comp, C_comp, X_comp]
  simp only [h₁, L₂, g₁, g₂, P, R, map_neg, map_add, map_sub, map_mul, map_pow, map_one,
    map_ofNat]
  ring

/-- **Constructive cubic base case (`d = 3`)**: for every integer polynomial `f : ℤ[X]` of degree
`3` with `0 < f.leadingCoeff`, there exist explicit polynomials `h g : ℤ[X]` with
`h.natDegree = 2`, `0 < h.leadingCoeff`, `g.natDegree = 3`, and `g ∣ f.comp h`. -/
theorem exists_comp_dvd_of_natDegree_eq_three {f : ℤ[X]} (hd : f.natDegree = 3)
    (hlc : 0 < f.leadingCoeff) :
    ∃ h g : ℤ[X], h.natDegree = 2 ∧ 0 < h.leadingCoeff ∧
      g.natDegree = 3 ∧ g ∣ f.comp h := by
  let a := f.coeff 3
  let b₀ := f.coeff 2
  let c₀ := f.coeff 1
  let d₀ := f.coeff 0
  have ha : 0 < a := by simpa [a, leadingCoeff, hd] using hlc
  let M : ℤ := |b₀| + a * |c₀| + a ^ 2 * |d₀|
  let K : ℤ := M + 2
  let b : ℤ := -3 * a * K + b₀
  let c : ℤ := 3 * a * K ^ 2 - 2 * b₀ * K + c₀
  let d : ℤ := -a * K ^ 3 + b₀ * K ^ 2 - c₀ * K + d₀
  let P : ℤ := 1 + b + a * c + a ^ 2 * d
  let R : ℤ := 3 + 2 * b + a * c
  have hP_neg : P < 0 := by
    let u : ℤ := a * K - 1
    have hM_nonneg : 0 ≤ M := by positivity
    have hu_ge : M + 1 ≤ u := by
      dsimp [u, K]
      nlinarith
    have hu1 : 1 ≤ u := by linarith
    have hu_sq : u ≤ u ^ 2 := by nlinarith
    have h1_sq : 1 ≤ u ^ 2 := by nlinarith
    have hP_eq : P = -u ^ 3 + b₀ * u ^ 2 - a * c₀ * u + a ^ 2 * d₀ := by
      dsimp [P, b, c, d, u]
      ring
    have hb_le : b₀ * u ^ 2 ≤ |b₀| * u ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self b₀) (by positivity)
    have hc_le : -(a * c₀ * u) ≤ a * |c₀| * u ^ 2 := by
      have h1 : -c₀ ≤ |c₀| := neg_le_abs c₀
      have h2 : -(a * c₀) ≤ a * |c₀| := by nlinarith
      have h3 : -(a * c₀) * u ≤ (a * |c₀|) * u := mul_le_mul_of_nonneg_right h2 (by linarith)
      have h4 : (a * |c₀|) * u ≤ (a * |c₀|) * u ^ 2 :=
        mul_le_mul_of_nonneg_left hu_sq (by positivity)
      linarith
    have hd_le : a ^ 2 * d₀ ≤ a ^ 2 * |d₀| * u ^ 2 := by
      have h1 : a ^ 2 * d₀ ≤ a ^ 2 * |d₀| :=
        mul_le_mul_of_nonneg_left (le_abs_self d₀) (by positivity)
      have h2 : a ^ 2 * |d₀| * 1 ≤ a ^ 2 * |d₀| * u ^ 2 :=
        mul_le_mul_of_nonneg_left h1_sq (by positivity)
      linarith
    have hsum_le : b₀ * u ^ 2 - a * c₀ * u + a ^ 2 * d₀ ≤ (u - 1) * u ^ 2 := by
      have hM_u : M * u ^ 2 ≤ (u - 1) * u ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hM_def : |b₀| * u ^ 2 + a * |c₀| * u ^ 2 + a ^ 2 * |d₀| * u ^ 2 = M * u ^ 2 := by
        dsimp [M]; ring
      linarith
    rw [hP_eq]
    nlinarith
  have haP_pos : 0 < -a * P := by nlinarith
  have haP_ne : a * P ≠ 0 := by nlinarith
  let h₁ : ℤ[X] := C (-a * P) * X ^ 2 + C (2 * P - R) * X + C (-a * d)
  let h : ℤ[X] := C (-a * P) * X ^ 2 + C (2 * P - R) * X + C (-a * d - K)
  let L₂ : ℤ[X] := C (a * P) * X + C (R - P)
  let g₁ : ℤ[X] := (1 - C a * X) * L₂ ^ 2 - C (b + 3) * L₂ + C P
  let g₂ : ℤ[X] := C (a * P) * X ^ 3 + C (R - 3 * P) * X ^ 2 +
    C (3 * a * d + c) * X + C (-d)
  refine ⟨h, g₂, natDegree_quadratic haP_pos.ne', ?_, natDegree_cubic haP_ne, ?_⟩
  · rw [leadingCoeff_quadratic haP_pos.ne']
    exact haP_pos
  · have hf_eq : f = C a * X ^ 3 + C b₀ * X ^ 2 + C c₀ * X + C d₀ :=
      eq_cubic_of_natDegree_le_three hd.le
    have hshift : f.comp h =
        (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).comp h₁ := by
      have hh_eq : h = h₁ - C K := by
        simp [h, h₁, map_sub]
        ring
      rw [hf_eq, hh_eq]
      simp only [add_comp, mul_comp, pow_comp, C_comp, X_comp]
      simp only [b, c, d, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
      ring
    rw [hshift, cubic_comp_factorization_identity a b c d]
    exact ⟨g₁, mul_comm g₁ g₂⟩

/-! ### 4. Degree-Sharpness Counterexamples (`d = 2` and `d = 1`) Under Standard Lean Axioms -/

/-- **Quadratic sharpness (`d = 2`)**: the quadratic polynomial `X ^ 2 + X + 1 : ℤ[X]` has degree
`2` and strictly positive coefficients `0 < (X ^ 2 + X + 1).coeff i` for all `i ≤ 2`, yet for
every linear polynomial `h : ℤ[X]` (`h.natDegree = 1`), the composition
`(X ^ 2 + X + 1).comp h` admits no proper nonconstant factor in `ℤ[X]`. -/
theorem not_exists_proper_factor_comp_X_sq_add_X_add_one :
    (X ^ 2 + X + 1 : ℤ[X]).natDegree = 2 ∧
      (∀ i ≤ 2, 0 < (X ^ 2 + X + 1 : ℤ[X]).coeff i) ∧
      ∀ h : ℤ[X], h.natDegree = 1 →
        ¬ ∃ g : ℤ[X], 1 ≤ g.natDegree ∧
          g.natDegree < ((X ^ 2 + X + 1 : ℤ[X]).comp h).natDegree ∧
          g ∣ (X ^ 2 + X + 1 : ℤ[X]).comp h := by
  have hf_deg : (X ^ 2 + X + 1 : ℤ[X]).natDegree = 2 := by
    simpa using (natDegree_quadratic (a := (1 : ℤ)) (b := 1) (c := 1) one_ne_zero)
  refine ⟨hf_deg, ?_, ?_⟩
  · intro i hi
    interval_cases i <;> simp [coeff_one, coeff_X_pow, coeff_X]
  · intro h hh_deg ⟨g, hg_lo, hg_hi, q, hfq⟩
    have hcomp_deg : ((X ^ 2 + X + 1 : ℤ[X]).comp h).natDegree = 2 := by
      rw [natDegree_comp, hf_deg, hh_deg, mul_one]
    have hg_deg : g.natDegree = 1 := by omega
    have hg_eq : g = C (g.coeff 1) * X + C (g.coeff 0) :=
      eq_X_add_C_of_natDegree_le_one hg_deg.le
    have ha_ne : g.coeff 1 ≠ 0 := by
      have : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by
        intro hg0
        simp [hg0] at hg_deg)
      simpa [leadingCoeff, hg_deg] using this
    have ha_real : ((g.coeff 1 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha_ne
    let x₀ : ℝ := -((g.coeff 0 : ℤ) : ℝ) / ((g.coeff 1 : ℤ) : ℝ)
    have hg_eval : aeval x₀ g = 0 := by
      rw [hg_eq, map_add, map_mul, aeval_C, aeval_X, aeval_C]
      simp only [eq_intCast, x₀]
      rw [mul_div_cancel₀ _ ha_real, neg_add_cancel]
    have hrhs : aeval x₀ ((X ^ 2 + X + 1 : ℤ[X]).comp h) = 0 := by
      rw [hfq, map_mul, hg_eval, zero_mul]
    have hlhs : 0 < aeval x₀ ((X ^ 2 + X + 1 : ℤ[X]).comp h) := by
      have hcomp_eval : aeval x₀ ((X ^ 2 + X + 1 : ℤ[X]).comp h) =
          (aeval x₀ h) ^ 2 + aeval x₀ h + 1 := by
        simp [add_comp, pow_comp]
      rw [hcomp_eval]
      nlinarith [sq_nonneg (aeval x₀ h + 1 / 2)]
    linarith

/-- **Linear sharpness (`d = 1`)**: the linear polynomial `X + 1 : ℤ[X]` has degree `1` and
strictly positive coefficients `0 < (X + 1).coeff i` for all `i ≤ 1`, yet there exist no
`h g : ℤ[X]` with `h.natDegree = 0`, `0 < h.leadingCoeff`, `g.natDegree = 1`, and
`g ∣ (X + 1).comp h`. -/
theorem not_exists_comp_dvd_X_add_one :
    (X + 1 : ℤ[X]).natDegree = 1 ∧
      (∀ i ≤ 1, 0 < (X + 1 : ℤ[X]).coeff i) ∧
      ¬ ∃ h g : ℤ[X], h.natDegree = 0 ∧ 0 < h.leadingCoeff ∧
        g.natDegree = 1 ∧ g ∣ (X + 1 : ℤ[X]).comp h := by
  have hf_deg : (X + 1 : ℤ[X]).natDegree = 1 := by
    simp
  refine ⟨hf_deg, ?_, ?_⟩
  · intro i hi
    interval_cases i <;> simp [coeff_one]
  · rintro ⟨h, g, hh_deg, hh_lc, hg_deg, hdvd⟩
    have hh_eq : h = C (h.coeff 0) := eq_C_of_natDegree_eq_zero hh_deg
    have hc_pos : 0 < h.coeff 0 := by simpa [leadingCoeff, hh_deg] using hh_lc
    have hcomp_eq : (X + 1 : ℤ[X]).comp h = C (h.coeff 0 + 1) := by
      rw [hh_eq]
      simp [add_comp, map_add]
    have hcomp_ne : (X + 1 : ℤ[X]).comp h ≠ 0 := by
      rw [hcomp_eq, Ne, C_eq_zero]
      omega
    have hle : g.natDegree ≤ ((X + 1 : ℤ[X]).comp h).natDegree :=
      natDegree_le_of_dvd hdvd hcomp_ne
    rw [hcomp_eq, natDegree_C] at hle
    omega

end Polynomial
