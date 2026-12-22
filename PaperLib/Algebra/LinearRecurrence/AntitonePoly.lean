module

public import PaperLib.Algebra.LinearRecurrence.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Antitone Recurrence Polynomials and Positive Dominant Roots

This module defines antitone recurrence polynomials
`antitoneRecurrencePoly m a = X ^ m - ∑ j : Fin m, C (a j) * X ^ (m - 1 - j)`
and establishes the real-root localization half of the Wu–Zhang (2013) theorem: for `2 ≤ m`,
nonincreasing positive coefficients `a : Fin m → ℝ` (`a₀ ≥ a₁ ≥ ⋯ ≥ a_{m-1} > 0`), and
`1 < ∑ j, a j`, the polynomial `antitoneRecurrencePoly m a` admits a unique positive real root
`α = antitoneDominantRoot m a`, satisfying `max 1 (a 0) < α < a 0 + 1`.

## Main declarations

* `Polynomial.antitoneRecurrencePoly`, `Polynomial.antitoneRecurrencePoly_def`,
  `Polynomial.monic_antitoneRecurrencePoly`, `Polynomial.antitoneRecurrencePoly_ne_zero`,
  `Polynomial.natDegree_antitoneRecurrencePoly`, `Polynomial.eval_antitoneRecurrencePoly`,
  `Polynomial.map_antitoneRecurrencePoly`, `Polynomial.eval_one_antitoneRecurrencePoly`,
  `Polynomial.eval_zero_antitoneRecurrencePoly`,
  `Polynomial.sub_one_mul_antitoneRecurrencePoly`: basic polynomial structure, evaluation,
  ring-homomorphism functoriality, and `(X - 1)` telescoping identity.
* `LinearRecurrence.antitoneRecurrence`, `LinearRecurrence.charPoly_antitoneRecurrence`: the
  order-`m` linear recurrence with characteristic polynomial `antitoneRecurrencePoly m a`.
* `Polynomial.one_lt_sum_of_antitone_of_one_le`,
  `Polynomial.existsUnique_pos_isRoot_antitoneRecurrencePoly`,
  `Polynomial.antitoneDominantRoot`, `Polynomial.antitoneDominantRoot_def`,
  `Polynomial.antitoneDominantRoot_of_not`, `Polynomial.antitoneDominantRoot_pos`,
  `Polynomial.isRoot_antitoneDominantRoot`, `Polynomial.antitoneDominantRoot_unique`,
  `Polynomial.one_lt_antitoneDominantRoot`, `Polynomial.lt_antitoneDominantRoot`,
  `Polynomial.antitoneDominantRoot_lt_add_one`: existence, uniqueness, and sharp interval bounds
  `max 1 (a 0) < α < a 0 + 1` for the unique positive real root.

## References

* Gersica Freitas, Alessandra Kreutz, Jean Lelis, Elaine Silva, *On the Sequences of
  $(q,k)$-Generalized Fibonacci Numbers*, arXiv:2211.08941 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Finset Polynomial

namespace Polynomial

section AntitonePoly

variable {R : Type*} [CommRing R]

/-- The monic recurrence polynomial
`X ^ m - ∑ j : Fin m, C (a j) * X ^ (m - 1 - (j : ℕ))` associated with coefficient vector
`a : Fin m → R`. -/
noncomputable def antitoneRecurrencePoly (m : ℕ) (a : Fin m → R) : R[X] :=
  X ^ m - ∑ j : Fin m, C (a j) * X ^ (m - 1 - (j : ℕ))

/-- Definitional formula for `Polynomial.antitoneRecurrencePoly`. -/
theorem antitoneRecurrencePoly_def (m : ℕ) (a : Fin m → R) :
    antitoneRecurrencePoly m a = X ^ m - ∑ j : Fin m, C (a j) * X ^ (m - 1 - (j : ℕ)) :=
  rfl

/-- `Polynomial.antitoneRecurrencePoly m a` is monic over any commutative ring. -/
theorem monic_antitoneRecurrencePoly (m : ℕ) (a : Fin m → R) :
    (antitoneRecurrencePoly m a).Monic := by
  rw [antitoneRecurrencePoly_def]
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · refine (monic_X_pow m).sub_of_left ?_
    have hlt : (∑ j : Fin m, C (a j) * X ^ (m - 1 - (j : ℕ))).degree < (X ^ m : R[X]).degree := by
      refine (degree_sum_le Finset.univ _).trans_lt ?_
      rw [Finset.sup_lt_iff]
      · intro j _
        refine (degree_C_mul_X_pow_le (m - 1 - (j : ℕ)) (a j)).trans_lt ?_
        rw [degree_X_pow]
        have hj := j.isLt
        exact_mod_cast (by omega : m - 1 - (j : ℕ) < m)
      · rw [degree_X_pow]
        exact WithBot.bot_lt_coe m
    exact hlt

/-- Over a nontrivial commutative ring, `Polynomial.antitoneRecurrencePoly m a` is nonzero. -/
@[simp]
theorem antitoneRecurrencePoly_ne_zero [Nontrivial R] (m : ℕ) (a : Fin m → R) :
    antitoneRecurrencePoly m a ≠ 0 :=
  (monic_antitoneRecurrencePoly m a).ne_zero

/-- Over a nontrivial commutative ring, `Polynomial.antitoneRecurrencePoly m a` has natural
degree `m`. -/
@[simp]
theorem natDegree_antitoneRecurrencePoly [Nontrivial R] (m : ℕ) (a : Fin m → R) :
    (antitoneRecurrencePoly m a).natDegree = m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [antitoneRecurrencePoly_def]
  · rw [antitoneRecurrencePoly_def]
    have hlt : (∑ j : Fin m, C (a j) * X ^ (m - 1 - (j : ℕ))).degree < (X ^ m : R[X]).degree := by
      refine (degree_sum_le Finset.univ _).trans_lt ?_
      rw [Finset.sup_lt_iff]
      · intro j _
        refine (degree_C_mul_X_pow_le (m - 1 - (j : ℕ)) (a j)).trans_lt ?_
        rw [degree_X_pow]
        have hj := j.isLt
        exact_mod_cast (by omega : m - 1 - (j : ℕ) < m)
      · rw [degree_X_pow]
        exact WithBot.bot_lt_coe m
    have hdeg := degree_sub_eq_left_of_degree_lt hlt
    rw [degree_X_pow] at hdeg
    exact natDegree_eq_of_degree_eq_some hdeg

/-- Evaluation formula for `Polynomial.antitoneRecurrencePoly m a`. -/
@[simp, grind =]
theorem eval_antitoneRecurrencePoly (m : ℕ) (a : Fin m → R) (x : R) :
    (antitoneRecurrencePoly m a).eval x =
      x ^ m - ∑ j : Fin m, a j * x ^ (m - 1 - (j : ℕ)) := by
  simp [antitoneRecurrencePoly_def, eval_finsetSum]

/-- Mapping `Polynomial.antitoneRecurrencePoly` along a ring homomorphism `φ : R →+* S`. -/
@[simp]
theorem map_antitoneRecurrencePoly {S : Type*} [CommRing S] (φ : R →+* S) (m : ℕ)
    (a : Fin m → R) :
    (antitoneRecurrencePoly m a).map φ = antitoneRecurrencePoly m (fun j ↦ φ (a j)) := by
  simp [antitoneRecurrencePoly_def, Polynomial.map_sum]

/-- Evaluation of `Polynomial.antitoneRecurrencePoly m a` at `1` equals `1 - ∑ j, a j`. -/
theorem eval_one_antitoneRecurrencePoly (m : ℕ) (a : Fin m → R) :
    (antitoneRecurrencePoly m a).eval 1 = 1 - ∑ j : Fin m, a j := by
  simp

/-- At `x = 0`, for `1 ≤ m`, `Polynomial.antitoneRecurrencePoly m a` evaluates to
`-a ⟨m - 1, _⟩`. -/
theorem eval_zero_antitoneRecurrencePoly {m : ℕ} (hm : 1 ≤ m) (a : Fin m → R) :
    (antitoneRecurrencePoly m a).eval 0 = -a ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by
  rw [eval_antitoneRecurrencePoly, zero_pow (Nat.pos_iff_ne_zero.mp hm), zero_sub,
    Finset.sum_eq_single ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩]
  · simp
  · intro j _ hj
    have hne : m - 1 - (j : ℕ) ≠ 0 := by
      have hj_lt := j.isLt
      have hj_ne : (j : ℕ) ≠ m - 1 := fun h ↦ hj (Fin.ext h)
      omega
    simp [zero_pow hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- Telescoping identity for `(X - 1) * antitoneRecurrencePoly (n + 1) a`:
`(X - 1) * antitoneRecurrencePoly (n + 1) a =
X ^ (n + 2) - C (a 0 + 1) * X ^ (n + 1) +
  ∑ j : Fin n, C (a j.castSucc - a j.succ) * X ^ (n - (j : ℕ)) + C (a (Fin.last n))`. -/
theorem sub_one_mul_antitoneRecurrencePoly (n : ℕ) (a : Fin (n + 1) → R) :
    (X - 1) * antitoneRecurrencePoly (n + 1) a =
      X ^ (n + 2) - C (a 0 + 1) * X ^ (n + 1) +
        ∑ j : Fin n, C (a j.castSucc - a j.succ) * X ^ (n - (j : ℕ)) + C (a (Fin.last n)) := by
  rw [antitoneRecurrencePoly_def, sub_mul, one_mul, mul_sub]
  have hS1 : X * ∑ j : Fin (n + 1), C (a j) * X ^ (n + 1 - 1 - (j : ℕ)) =
      C (a 0) * X ^ (n + 1) + ∑ j : Fin n, C (a j.succ) * X ^ (n - (j : ℕ)) := by
    rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum]
    congr 1
    · simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero]
      rw [mul_left_comm, ← pow_succ']
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Fin.val_succ, Nat.add_sub_cancel]
      have hj : (j : ℕ) + 1 ≤ n := j.isLt
      rw [mul_left_comm, ← pow_succ']
      congr 2
      omega
  have hS2 : ∑ j : Fin (n + 1), C (a j) * X ^ (n + 1 - 1 - (j : ℕ)) =
      (∑ j : Fin n, C (a j.castSucc) * X ^ (n - (j : ℕ))) + C (a (Fin.last n)) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Nat.add_sub_cancel, Fin.val_last, Nat.sub_self, pow_zero, mul_one]
  have hdiff : (∑ j : Fin n, C (a j.castSucc) * X ^ (n - (j : ℕ))) -
        (∑ j : Fin n, C (a j.succ) * X ^ (n - (j : ℕ))) =
      ∑ j : Fin n, C (a j.castSucc - a j.succ) * X ^ (n - (j : ℕ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sub, sub_mul]
  have hpow : (X : R[X]) * X ^ (n + 1) = X ^ (n + 2) := by
    ring
  rw [hpow, hS1, hS2, map_add, add_mul, map_one, one_mul, ← hdiff]
  abel

end AntitonePoly

end Polynomial

namespace LinearRecurrence

section AntitoneRecurrence

variable {R : Type*} [CommRing R]

/-- The order-`m` linear recurrence `u (n + m) = ∑ j : Fin m, a (m - 1 - j) * u (n + j)` whose
characteristic polynomial is `Polynomial.antitoneRecurrencePoly m a`. -/
def antitoneRecurrence (m : ℕ) (a : Fin m → R) : LinearRecurrence R where
  order := m
  coeffs i := a ⟨m - 1 - (i : ℕ), by have := i.isLt; omega⟩

/-- Characteristic polynomial of `LinearRecurrence.antitoneRecurrence m a` equals
`Polynomial.antitoneRecurrencePoly m a`. -/
@[simp]
theorem charPoly_antitoneRecurrence (m : ℕ) (a : Fin m → R) :
    (antitoneRecurrence m a).charPoly = Polynomial.antitoneRecurrencePoly m a := by
  rw [charPoly, Polynomial.antitoneRecurrencePoly_def, Polynomial.monomial_one_right_eq_X_pow]
  dsimp only [antitoneRecurrence]
  congr 1
  simp only [← Polynomial.C_mul_X_pow_eq_monomial]
  refine Finset.sum_bij (fun i _ ↦ ⟨m - 1 - (i : ℕ), by have := i.isLt; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ _ i₂ _ h ↦ Fin.ext (by
      have hv := congrArg Fin.val h
      have h1 := i₁.isLt
      have h2 := i₂.isLt
      dsimp only at hv
      omega))
    (fun j _ ↦ ⟨⟨m - 1 - (j : ℕ), by have := j.isLt; omega⟩, Finset.mem_univ _, Fin.ext (by
      have hj := j.isLt
      dsimp only
      omega)⟩)
    (fun i _ ↦ by
      have hi := i.isLt
      dsimp only
      congr 2
      omega)

end AntitoneRecurrence

end LinearRecurrence

namespace Polynomial

section WuZhangReal

/-- Any antitone function `a : Fin m → ℝ` with `2 ≤ m` and `1 ≤ a ⟨m - 1, _⟩` satisfies
`1 < ∑ j : Fin m, a j`. -/
theorem one_lt_sum_of_antitone_of_one_le {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℝ}
    (ha_anti : Antitone a) (ha_one : 1 ≤ a ⟨m - 1, by omega⟩) :
    1 < ∑ j : Fin m, a j := by
  have ha_ge_one : ∀ j : Fin m, 1 ≤ a j := fun j ↦
    ha_one.trans (ha_anti (Fin.mk_le_mk.mpr (by have := j.isLt; omega)))
  have hsum_ge : (m : ℝ) ≤ ∑ j : Fin m, a j := by
    calc
      (m : ℝ) = ∑ _j : Fin m, (1 : ℝ) := by simp
      _ ≤ ∑ j : Fin m, a j := Finset.sum_le_sum fun j _ ↦ ha_ge_one j
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

private lemma a_pos_of_antitone {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℝ}
    (ha_anti : Antitone a) (ha_pos : 0 < a ⟨m - 1, by omega⟩) (j : Fin m) : 0 < a j :=
  ha_pos.trans_le (ha_anti (Fin.mk_le_mk.mpr (by have := j.isLt; omega)))

private lemma eval_div_pow_strictMono {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℝ}
    (ha_anti : Antitone a) (ha_pos : 0 < a ⟨m - 1, by omega⟩) {x y : ℝ}
    (hx : 0 < x) (hxy : x < y) :
    (antitoneRecurrencePoly m a).eval x / x ^ m <
      (antitoneRecurrencePoly m a).eval y / y ^ m := by
  have hy : 0 < y := hx.trans hxy
  have hrew (t : ℝ) (ht : 0 < t) :
      (antitoneRecurrencePoly m a).eval t / t ^ m =
        1 - ∑ j : Fin m, a j / t ^ ((j : ℕ) + 1) := by
    rw [eval_antitoneRecurrencePoly, sub_div, div_self (pow_ne_zero m ht.ne'),
      div_eq_mul_inv, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := j.isLt
    have hpow : t ^ m = t ^ (m - 1 - (j : ℕ)) * t ^ ((j : ℕ) + 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [← div_eq_mul_inv, hpow, mul_comm (t ^ (m - 1 - (j : ℕ))) _,
      mul_div_mul_right _ _ (pow_ne_zero _ ht.ne')]
  rw [hrew x hx, hrew y hy, sub_lt_sub_iff_left]
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
  · have ha_j : 0 < a j := a_pos_of_antitone hm ha_anti ha_pos j
    exact div_le_div_of_nonneg_left ha_j.le (pow_pos hx _)
      (pow_le_pow_left₀ hx.le hxy.le ((j : ℕ) + 1))
  · have ha0 : 0 < a ⟨0, by omega⟩ := a_pos_of_antitone hm ha_anti ha_pos ⟨0, by omega⟩
    simpa only [Fin.val_zero, zero_add, pow_one] using
      div_lt_div_of_pos_left ha0 hx hxy

private lemma eval_at_a0_neg {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℝ}
    (ha_anti : Antitone a) (ha_pos : 0 < a ⟨m - 1, by omega⟩) :
    (antitoneRecurrencePoly m a).eval (a ⟨0, by omega⟩) < 0 := by
  let a0 := a ⟨0, by omega⟩
  have ha0_pos : 0 < a0 := a_pos_of_antitone hm ha_anti ha_pos ⟨0, by omega⟩
  rw [eval_antitoneRecurrencePoly,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin m))]
  have h0 : a ⟨0, by omega⟩ * a0 ^ (m - 1 - ((⟨0, by omega⟩ : Fin m) : ℕ)) = a0 ^ m := by
    simp only [Nat.sub_zero]
    rw [mul_comm, ← pow_succ, show m - 1 + 1 = m by omega]
  rw [h0]
  have hsum_pos : 0 < ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, a j * a0 ^ (m - 1 - (j : ℕ)) :=
    Finset.sum_pos (fun j _ ↦
      mul_pos (a_pos_of_antitone hm ha_anti ha_pos j) (pow_pos ha0_pos _))
      ⟨⟨m - 1, by omega⟩, Finset.mem_erase.mpr
        ⟨Fin.ne_of_val_ne (show m - 1 ≠ 0 by omega), Finset.mem_univ _⟩⟩
  linarith

private lemma eval_at_a0_add_one_pos {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℝ}
    (ha_anti : Antitone a) (ha_pos : 0 < a ⟨m - 1, by omega⟩) :
    0 < (antitoneRecurrencePoly m a).eval (a ⟨0, by omega⟩ + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
  let a0 := a ⟨0, by omega⟩
  have ha0_pos : 0 < a0 := a_pos_of_antitone hm ha_anti ha_pos ⟨0, by omega⟩
  have hid := congrArg (eval (a0 + 1)) (sub_one_mul_antitoneRecurrencePoly n a)
  simp only [eval_mul, eval_sub, eval_X, eval_one, eval_add, eval_pow, eval_C,
    eval_finsetSum] at hid
  have hcancel : (a0 + 1) ^ (n + 2) - (a 0 + 1) * (a0 + 1) ^ (n + 1) = 0 := by
    have h0 : a 0 = a0 := rfl
    rw [h0, pow_succ']
    ring
  have hsum_nonneg :
      0 ≤ ∑ j : Fin n, (a j.castSucc - a j.succ) * (a0 + 1) ^ (n - (j : ℕ)) := by
    refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (pow_nonneg (by linarith) _)
    exact sub_nonneg.mpr (ha_anti (Fin.castSucc_le_succ j))
  have hlast : a (Fin.last n) = a ⟨(n + 1) - 1, by omega⟩ := rfl
  have hprod_pos : 0 < a0 * (antitoneRecurrencePoly (n + 1) a).eval (a0 + 1) := by
    have h1 : a0 + 1 - 1 = a0 := by ring
    rw [h1] at hid
    rw [hid, hcancel, zero_add, hlast]
    linarith
  exact (mul_pos_iff_of_pos_left ha0_pos).mp hprod_pos

/-- **Wu–Zhang positive root existence and uniqueness**: for `2 ≤ m`, nonincreasing positive
`a : Fin m → ℝ` with `1 < ∑ j, a j`, the polynomial `antitoneRecurrencePoly m a` has a unique
positive real root `α`, and it satisfies `1 < α`, `a ⟨0, _⟩ < α`, and `α < a ⟨0, _⟩ + 1`. -/
theorem existsUnique_pos_isRoot_antitoneRecurrencePoly {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℝ}
    (ha_anti : Antitone a) (ha_pos : 0 < a ⟨m - 1, by omega⟩) (ha_sum : 1 < ∑ j : Fin m, a j) :
    ∃! α : ℝ, 0 < α ∧ (antitoneRecurrencePoly m a).IsRoot α := by
  let lo : ℝ := max 1 (a ⟨0, by omega⟩)
  let hi : ℝ := a ⟨0, by omega⟩ + 1
  have hlo_pos : 0 < lo := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlo_lt_hi : lo < hi := by
    dsimp only [lo, hi]
    rw [max_lt_iff]
    exact ⟨by linarith [a_pos_of_antitone hm ha_anti ha_pos ⟨0, by omega⟩], by linarith⟩
  have hlo_neg : (antitoneRecurrencePoly m a).eval lo < 0 := by
    dsimp only [lo]
    rcases le_total 1 (a ⟨0, by omega⟩) with h | h
    · rw [max_eq_right h]
      exact eval_at_a0_neg hm ha_anti ha_pos
    · rw [max_eq_left h, eval_one_antitoneRecurrencePoly]
      linarith
  have hhi_pos : 0 < (antitoneRecurrencePoly m a).eval hi :=
    eval_at_a0_add_one_pos hm ha_anti ha_pos
  have hcont : ContinuousOn (fun x : ℝ ↦ (antitoneRecurrencePoly m a).eval x) (Set.Icc lo hi) := by
    simp_rw [eval_antitoneRecurrencePoly]
    refine (continuousOn_pow m).sub ?_
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact (continuousOn_const.mul (continuousOn_pow _)).add ih
  obtain ⟨α, hα_mem, hα_root⟩ := intermediate_value_Icc hlo_lt_hi.le hcont ⟨hlo_neg.le, hhi_pos.le⟩
  dsimp only at hα_root
  have hα_pos : 0 < α := lt_of_lt_of_le hlo_pos hα_mem.1
  refine ⟨α, ⟨hα_pos, hα_root⟩, fun β ⟨hβ_pos, hβ_root⟩ ↦ ?_⟩
  rcases lt_trichotomy β α with hlt | rfl | hgt
  · have hm_lt := eval_div_pow_strictMono hm ha_anti ha_pos hβ_pos hlt
    rw [hβ_root.eq_zero, hα_root, zero_div, zero_div] at hm_lt
    exact False.elim (lt_irrefl (0 : ℝ) hm_lt)
  · rfl
  · have hm_lt := eval_div_pow_strictMono hm ha_anti ha_pos hα_pos hgt
    rw [hβ_root.eq_zero, hα_root, zero_div, zero_div] at hm_lt
    exact False.elim (lt_irrefl (0 : ℝ) hm_lt)

/-- The unique positive real dominant root of `Polynomial.antitoneRecurrencePoly m a` when
`2 ≤ m`, `Antitone a`, `0 < a ⟨m - 1, _⟩`, and `1 < ∑ j, a j` (defaulting to `0` otherwise). -/
noncomputable def antitoneDominantRoot (m : ℕ) (a : Fin m → ℝ) : ℝ :=
  if h : ∃ (_ : 2 ≤ m), Antitone a ∧ 0 < a ⟨m - 1, by omega⟩ ∧ 1 < ∑ j : Fin m, a j then
    (existsUnique_pos_isRoot_antitoneRecurrencePoly h.1 h.2.1 h.2.2.1 h.2.2.2).choose
  else 0

/-- Definitional unfolding of `Polynomial.antitoneDominantRoot`. -/
theorem antitoneDominantRoot_def (m : ℕ) (a : Fin m → ℝ) :
    antitoneDominantRoot m a =
      if h : ∃ (_ : 2 ≤ m), Antitone a ∧ 0 < a ⟨m - 1, by omega⟩ ∧ 1 < ∑ j : Fin m, a j then
        (existsUnique_pos_isRoot_antitoneRecurrencePoly h.1 h.2.1 h.2.2.1 h.2.2.2).choose
      else 0 :=
  rfl

/-- Off the Wu–Zhang hypothesis domain, `Polynomial.antitoneDominantRoot` defaults to `0`. -/
theorem antitoneDominantRoot_of_not {m : ℕ} {a : Fin m → ℝ}
    (h : ¬ ∃ (_ : 2 ≤ m), Antitone a ∧ 0 < a ⟨m - 1, by omega⟩ ∧ 1 < ∑ j : Fin m, a j) :
    antitoneDominantRoot m a = 0 := by
  rw [antitoneDominantRoot_def, dite_eq_right (fun h' ↦ absurd h' h)]

section DominantRootProps

variable {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℝ}
  (ha_anti : Antitone a) (ha_pos : 0 < a ⟨m - 1, by omega⟩) (ha_sum : 1 < ∑ j : Fin m, a j)

include hm ha_anti ha_pos ha_sum in
private theorem antitoneDominantRoot_spec :
    0 < antitoneDominantRoot m a ∧
      (antitoneRecurrencePoly m a).IsRoot (antitoneDominantRoot m a) ∧
      ∀ β : ℝ, 0 < β → (antitoneRecurrencePoly m a).IsRoot β → β = antitoneDominantRoot m a := by
  have h : ∃ (_ : 2 ≤ m), Antitone a ∧ 0 < a ⟨m - 1, by omega⟩ ∧ 1 < ∑ j : Fin m, a j :=
    ⟨hm, ha_anti, ha_pos, ha_sum⟩
  rw [antitoneDominantRoot_def, dite_eq_left h]
  have hspec :=
    (existsUnique_pos_isRoot_antitoneRecurrencePoly h.1 h.2.1 h.2.2.1 h.2.2.2).choose_spec
  exact ⟨hspec.1.1, hspec.1.2, fun β hβ₁ hβ₂ ↦ hspec.2 β ⟨hβ₁, hβ₂⟩⟩

include hm ha_anti ha_pos ha_sum in
/-- Under the Wu–Zhang hypotheses, `Polynomial.antitoneDominantRoot m a` is strictly positive. -/
theorem antitoneDominantRoot_pos : 0 < antitoneDominantRoot m a :=
  (antitoneDominantRoot_spec hm ha_anti ha_pos ha_sum).1

include hm ha_anti ha_pos ha_sum in
/-- Under the Wu–Zhang hypotheses, `Polynomial.antitoneDominantRoot m a` is a root of
`Polynomial.antitoneRecurrencePoly m a`. -/
theorem isRoot_antitoneDominantRoot :
    (antitoneRecurrencePoly m a).IsRoot (antitoneDominantRoot m a) :=
  (antitoneDominantRoot_spec hm ha_anti ha_pos ha_sum).2.1

include hm ha_anti ha_pos ha_sum in
/-- Uniqueness of the positive real root of `Polynomial.antitoneRecurrencePoly m a`. -/
theorem antitoneDominantRoot_unique {β : ℝ} (hβ : 0 < β)
    (hroot : (antitoneRecurrencePoly m a).IsRoot β) :
    β = antitoneDominantRoot m a :=
  (antitoneDominantRoot_spec hm ha_anti ha_pos ha_sum).2.2 β hβ hroot

include hm ha_anti ha_pos ha_sum in
/-- Under the Wu–Zhang hypotheses, `1 < antitoneDominantRoot m a`. -/
theorem one_lt_antitoneDominantRoot : 1 < antitoneDominantRoot m a := by
  have hpos := antitoneDominantRoot_pos hm ha_anti ha_pos ha_sum
  have hroot := isRoot_antitoneDominantRoot hm ha_anti ha_pos ha_sum
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with h1 | hlt
  · have hev := eval_one_antitoneRecurrencePoly m a
    rw [← h1, hroot.eq_zero] at hev
    linarith
  · have hmono := eval_div_pow_strictMono hm ha_anti ha_pos hpos hlt
    rw [hroot.eq_zero, zero_div, eval_one_antitoneRecurrencePoly, one_pow, div_one] at hmono
    linarith

include hm ha_anti ha_pos ha_sum in
/-- Under the Wu–Zhang hypotheses, `a ⟨0, _⟩ < antitoneDominantRoot m a`. -/
theorem lt_antitoneDominantRoot : a ⟨0, by omega⟩ < antitoneDominantRoot m a := by
  have hpos := antitoneDominantRoot_pos hm ha_anti ha_pos ha_sum
  have hroot := isRoot_antitoneDominantRoot hm ha_anti ha_pos ha_sum
  have ha0_pos : 0 < a ⟨0, by omega⟩ := a_pos_of_antitone hm ha_anti ha_pos ⟨0, by omega⟩
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with h0 | hlt
  · have hneg := eval_at_a0_neg hm ha_anti ha_pos
    rw [← h0, hroot.eq_zero] at hneg
    exact lt_irrefl 0 hneg
  · have hmono := eval_div_pow_strictMono hm ha_anti ha_pos hpos hlt
    rw [hroot.eq_zero, zero_div] at hmono
    have hneg_div : (antitoneRecurrencePoly m a).eval (a ⟨0, by omega⟩) /
        a ⟨0, by omega⟩ ^ m < 0 :=
      div_neg_of_neg_of_pos (eval_at_a0_neg hm ha_anti ha_pos) (pow_pos ha0_pos m)
    linarith

include hm ha_anti ha_pos ha_sum in
/-- Under the Wu–Zhang hypotheses, `antitoneDominantRoot m a < a ⟨0, _⟩ + 1`. -/
theorem antitoneDominantRoot_lt_add_one : antitoneDominantRoot m a < a ⟨0, by omega⟩ + 1 := by
  have hpos := antitoneDominantRoot_pos hm ha_anti ha_pos ha_sum
  have hroot := isRoot_antitoneDominantRoot hm ha_anti ha_pos ha_sum
  have hhi_pos : 0 < a ⟨0, by omega⟩ + 1 := by
    linarith [a_pos_of_antitone hm ha_anti ha_pos ⟨0, by omega⟩]
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with h0 | hlt
  · have hhi := eval_at_a0_add_one_pos hm ha_anti ha_pos
    rw [h0, hroot.eq_zero] at hhi
    exact lt_irrefl 0 hhi
  · have hmono := eval_div_pow_strictMono hm ha_anti ha_pos hhi_pos hlt
    rw [hroot.eq_zero, zero_div] at hmono
    have hpos_div : 0 < (antitoneRecurrencePoly m a).eval (a ⟨0, by omega⟩ + 1) /
        (a ⟨0, by omega⟩ + 1) ^ m :=
      div_pos (eval_at_a0_add_one_pos hm ha_anti ha_pos) (pow_pos hhi_pos m)
    linarith

end DominantRootProps

end WuZhangReal

end Polynomial
