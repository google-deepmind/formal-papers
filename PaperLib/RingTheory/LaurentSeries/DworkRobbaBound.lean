module

public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Basic

import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import TauCeti.RingTheory.PowerSeries.HasseDeriv.Basic
import TauCeti.RingTheory.PowerSeries.OpenDisc.Topology
import TauCeti.RingTheory.PowerSeries.TateAlgebra

/-!
# Dwork–Robba Effective Coefficient Bounds

This module proves the Dwork–Robba effective polynomial coefficient bound for invertible open-disc
solutions of bounded linear first-order differential systems over ultrametric fields
containing `ℚ_[p]`, under standard Lean axioms.

## Main Results

* `LaurentSeries.DworkRobba.norm_coeff_le_of_deriv_eq_mul`: for `U ∈ GL_n(𝒪(D(0, 1)))` with
  `U(0) = 1` and `U' = B * U` where all coefficients of `B` have norm at most `M ≥ 1`, every
  coefficient `m` of `U_{i, j}` satisfies `‖(U i j).coeff m‖ ≤ M ^ (n - 1) * (m + 1) ^ (n - 1)`.
* `LaurentSeries.DworkRobba.norm_coeff_le_of_deriv_eq_neg_mul`: the dual right-multiplication
  system `U' = -(U * B)`.
* `LaurentSeries.DworkRobba.norm_coeff_le_of_shiftedEulerDeriv_eq_mul`: the shifted Euler system
  `(1 + X) * U' = B * U`.
* `LaurentSeries.DworkRobba.norm_coeff_le_of_shiftedEulerDeriv_eq_neg_mul`: the dual shifted Euler
  system `(1 + X) * U' = -(U * B)`.

## References

* B. Dwork and P. Robba, *Effective p-adic bounds for solutions of homogeneous linear differential
  equations*, Trans. Amer. Math. Soc. 259 (1980), 559–577.
* K. S. Kedlaya, *p-adic Differential Equations*, Cambridge Studies in Advanced Mathematics 125,
  Cambridge University Press, 2010, Theorem 18.2.1.
-/

open scoped NNReal PowerSeries

public section

namespace LaurentSeries.DworkRobba

universe u

section AbstractValuedDiffField

variable {F : Type*} [Field F]

private lemma deriv_one (D : F →+ F) (hD : ∀ x y, D (x * y) = D x * y + x * D y) :
    D 1 = 0 := by
  have h := hD 1 1
  simp only [one_mul, mul_one] at h
  exact left_eq_add.mp h

private lemma deriv_natCast (D : F →+ F) (hD : ∀ x y, D (x * y) = D x * y + x * D y) (n : ℕ) :
    D (n : F) = 0 := by
  rw [← nsmul_one, map_nsmul, deriv_one D hD, smul_zero]

private lemma deriv_div_eq (D : F →+ F) (hD : ∀ x y, D (x * y) = D x * y + x * D y)
    {x y : F} (hy : y ≠ 0) :
    y * D (x / y) = D x - (D y / y) * x := by
  have h := hD y (x / y)
  rw [mul_div_cancel₀ x hy] at h
  have h1 : D y * (x / y) = (D y / y) * x := by ring
  linear_combination -h + h1

private lemma deriv_iterate_const_mul (D : F →+ F)
    (hD : ∀ x y, D (x * y) = D x * y + x * D y)
    {c : F} (hc : D c = 0) (x : F) (k : ℕ) : (D^[k]) (c * x) = c * (D^[k]) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply, hD, hc, zero_mul, zero_add]
    exact ih _

private noncomputable def hasseOp (D : F →+ F) (k : ℕ) (x : F) : F :=
  (D^[k]) x / (k.factorial : F)

private lemma hasseOp_zero (D : F →+ F) (x : F) : hasseOp D 0 x = x := by
  simp [hasseOp]

private lemma hasseOp_one (D : F →+ F) (x : F) : hasseOp D 1 x = D x := by
  simp [hasseOp]

private lemma hasseOp_succ (D : F →+ F) (k : ℕ) (x : F) :
    hasseOp D (k + 1) x = ((k + 1 : ℕ) : F)⁻¹ * hasseOp D k (D x) := by
  simp only [hasseOp, Function.iterate_succ_apply, Nat.factorial_succ, Nat.cast_mul]
  ring

private lemma deriv_iterate_mul (D : F →+ F) (hD : ∀ x y, D (x * y) = D x * y + x * D y)
    (m : ℕ) (x y : F) :
    (D^[m]) (x * y) = ∑ j ∈ Finset.range (m + 1),
      (m.choose j : F) * (D^[m - j]) x * (D^[j]) y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    have hstep : ∀ j ∈ Finset.range (m + 1),
        D ((m.choose j : F) * (D^[m - j]) x * (D^[j]) y) =
        (m.choose j : F) * (D^[m - j + 1]) x * (D^[j]) y +
        (m.choose j : F) * (D^[m - j]) x * (D^[j + 1]) y := by
      intro j _
      rw [hD, hD, deriv_natCast D hD, zero_mul, zero_add,
        Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul,
      Nat.sub_zero, Nat.sub_self, Function.iterate_zero_apply]
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul,
      Nat.sub_zero, Nat.sub_self, Function.iterate_zero_apply]
    have hmid : ∑ j ∈ Finset.range m,
        ((m.choose (j + 1) : F) * (D^[m - (j + 1) + 1]) x * (D^[j + 1]) y) +
        ∑ j ∈ Finset.range m,
        ((m.choose j : F) * (D^[m - j]) x * (D^[j + 1]) y) =
        ∑ j ∈ Finset.range m,
        (((m + 1).choose (j + 1) : F) * (D^[m + 1 - (j + 1)]) x * (D^[j + 1]) y) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hsub1 : m - (j + 1) + 1 = m - j := by omega
      have hsub2 : m + 1 - (j + 1) = m - j := by omega
      rw [hsub1, hsub2, Nat.choose_succ_succ, Nat.cast_add]
      ring
    linear_combination hmid

private lemma hasseOp_mul [CharZero F] (D : F →+ F) (hD : ∀ x y, D (x * y) = D x * y + x * D y)
    (m : ℕ) (x y : F) :
    hasseOp D m (x * y) = ∑ j ∈ Finset.range (m + 1), hasseOp D (m - j) x * hasseOp D j y := by
  simp only [hasseOp, deriv_iterate_mul D hD, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hj
  have hfac : (m.choose j : F) * (j.factorial : F) * ((m - j).factorial : F) =
      (m.factorial : F) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have hch0 : (m.choose j : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hj).ne'
  have hmj0 : ((m - j).factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hj0 : (j.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [← hfac]
  field_simp [hch0, hmj0, hj0]

private def constSubfield (D : F →+ F) (hD : ∀ x y, D (x * y) = D x * y + x * D y) :
    Subfield F where
  carrier := {c : F | D c = 0}
  zero_mem' := map_zero D
  one_mem' := deriv_one D hD
  add_mem' ha hb := by
    change D _ = 0
    rw [map_add, ha, hb, add_zero]
  neg_mem' ha := by
    change D _ = 0
    rw [map_neg, ha, neg_zero]
  mul_mem' ha hb := by
    change D _ = 0
    rw [hD, ha, hb, zero_mul, mul_zero, add_zero]
  inv_mem' {a} ha := by
    change D a⁻¹ = 0
    by_cases h0 : a = 0
    · simp [h0]
    · have h1 : D (a * a⁻¹) = 0 := by rw [mul_inv_cancel₀ h0, deriv_one D hD]
      rw [hD, ha, zero_mul, zero_add] at h1
      exact (mul_eq_zero.mp h1).resolve_left h0

private lemma val_sub_le_max (v : Valuation F ℝ≥0) (x y : F) :
    v (x - y) ≤ max (v x) (v y) := by
  rw [sub_eq_add_neg]
  exact le_trans (v.map_add_le_max' x (-y)) (by simp)

private lemma val_sum_le (v : Valuation F ℝ≥0) {ι : Type*} (s : Finset ι)
    (f : ι → F) {b : ℝ≥0} (hb : ∀ i ∈ s, v (f i) ≤ b) :
    v (∑ i ∈ s, f i) ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (v.map_add_le_max' _ _)
      (max_le (hb a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)))

private lemma val_ne_zero_of_ne_zero (v : Valuation F ℝ≥0) {x : F} (hx : x ≠ 0) :
    v x ≠ 0 := by
  intro h0
  have h1 : v (x * x⁻¹) = 1 := by rw [mul_inv_cancel₀ hx, map_one]
  rw [map_mul, h0, zero_mul] at h1
  exact zero_ne_one h1

private lemma val_div_eq (v : Valuation F ℝ≥0) (x y : F) :
    v (x / y) = v x / v y := by
  by_cases hy : y = 0
  · simp [hy]
  · rw [div_eq_mul_inv, map_mul, map_inv₀, div_eq_mul_inv]

private noncomputable def wronskianOp (D : F →+ F) {d : ℕ}
    (y : Fin (d + 1) → F) : ℕ → F → F
  | 0, z => z
  | i + 1, z =>
    if h : i < d + 1 then
      let w := wronskianOp D y i z
      let p := wronskianOp D y i (y ⟨i, h⟩)
      D w - (D p / p) * w
    else 0

private lemma wronskianOp_zero (D : F →+ F) {d : ℕ} (y : Fin (d + 1) → F) (z : F) :
    wronskianOp D y 0 z = z := rfl

private lemma wronskianOp_succ (D : F →+ F) {d : ℕ} (y : Fin (d + 1) → F)
    {i : ℕ} (hi : i < d + 1) (z : F) :
    wronskianOp D y (i + 1) z =
      D (wronskianOp D y i z) -
        (D (wronskianOp D y i (y ⟨i, hi⟩)) / wronskianOp D y i (y ⟨i, hi⟩)) *
          wronskianOp D y i z := by
  simp [wronskianOp, hi]

private lemma linearIndependent_reduced (D : F →+ F) (hD : ∀ x y, D (x * y) = D x * y + x * D y)
    {d : ℕ} {y : Fin (d + 2) → F} (hy : LinearIndependent (constSubfield D hD) y) :
    LinearIndependent (constSubfield D hD) (fun k : Fin (d + 1) ↦ D (y k.succ / y 0)) := by
  rw [Fintype.linearIndependent_iff] at hy ⊢
  intro g hg
  have hy0 : y 0 ≠ 0 := by
    intro h0
    have := hy (Pi.single 0 1) (by simp [h0]) 0
    simp at this
  set c : F := - ∑ k : Fin (d + 1), (g k : F) * (y k.succ / y 0)
  have hcD : D c = 0 := by
    simp only [c, map_neg, map_sum, neg_eq_zero]
    have hterm : ∀ k : Fin (d + 1),
        D ((g k : F) * (y k.succ / y 0)) = (g k : F) * D (y k.succ / y 0) := by
      intro k
      rw [hD, (g k).property, zero_mul, zero_add]
    simp_rw [hterm]
    exact hg
  let f : Fin (d + 2) → constSubfield D hD := Fin.cons ⟨c, hcD⟩ g
  have hf : ∑ i : Fin (d + 2), f i • y i = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [f, Fin.cons_zero, Fin.cons_succ]
    change c * y 0 + ∑ k : Fin (d + 1), (g k : F) * y k.succ = 0
    have hmul : (∑ k : Fin (d + 1), (g k : F) * (y k.succ / y 0)) * y 0 =
        ∑ k : Fin (d + 1), (g k : F) * y k.succ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc, div_mul_cancel₀ _ hy0]
    simp only [c, neg_mul, hmul, neg_add_cancel]
  intro k
  exact hy f hf k.succ

private lemma wronskianOp_succ_reduced_aux (D : F →+ F)
    (hD : ∀ x y, D (x * y) = D x * y + x * D y)
    {d : ℕ} {y : Fin (d + 2) → F} (hy0 : y 0 ≠ 0)
    (hne' : ∀ k : Fin (d + 1),
      wronskianOp D (fun j : Fin (d + 1) ↦ D (y j.succ / y 0)) k.val (D (y k.succ / y 0)) ≠ 0)
    {i : ℕ} (hi : i ≤ d) (z : F) :
    wronskianOp D y (i + 1) z =
      y 0 * wronskianOp D (fun k : Fin (d + 1) ↦ D (y k.succ / y 0)) i (D (z / y 0)) := by
  let y' : Fin (d + 1) → F := fun k ↦ D (y k.succ / y 0)
  change wronskianOp D y (i + 1) z = y 0 * wronskianOp D y' i (D (z / y 0))
  induction i generalizing z with
  | zero =>
    rw [wronskianOp_succ D y (by omega), wronskianOp_zero, wronskianOp_zero]
    exact (deriv_div_eq D hD hy0).symm
  | succ i ihi =>
    have hi' : i ≤ d := by omega
    rw [wronskianOp_succ D y (by omega), wronskianOp_succ D y' (by omega),
      ihi hi' z, ihi hi' (y ⟨i + 1, by omega⟩)]
    have hyeq : D (y ⟨i + 1, by omega⟩ / y 0) = y' ⟨i, by omega⟩ := rfl
    rw [hyeq]
    set A := wronskianOp D y' i (D (z / y 0))
    set B := wronskianOp D y' i (y' ⟨i, by omega⟩)
    have hB : B ≠ 0 := hne' ⟨i, by omega⟩
    rw [hD (y 0) A, hD (y 0) B]
    field_simp [hy0, hB]
    ring

private lemma wronskianOp_ne_zero (D : F →+ F) (hD : ∀ x y, D (x * y) = D x * y + x * D y) :
    ∀ {d : ℕ} (y : Fin (d + 1) → F), LinearIndependent (constSubfield D hD) y →
      ∀ i : Fin (d + 1), wronskianOp D y i.val (y i) ≠ 0 := by
  intro d
  induction d with
  | zero =>
    intro y hy i
    fin_cases i
    dsimp only [Fin.zero_eta, Fin.val_zero]
    rw [wronskianOp_zero]
    exact hy.ne_zero 0
  | succ d ih =>
    intro y hy
    have hy0 : y 0 ≠ 0 := hy.ne_zero 0
    have hne' := ih _ (linearIndependent_reduced D hD hy)
    intro i
    cases i using Fin.cases with
    | zero =>
      rw [Fin.val_zero, wronskianOp_zero]
      exact hy0
    | succ k =>
      rw [Fin.val_succ, wronskianOp_succ_reduced_aux D hD hy0 hne' (Nat.lt_succ_iff.mp k.isLt)]
      exact mul_ne_zero hy0 (hne' k)

private lemma wronskianOp_succ_reduced (D : F →+ F) (hD : ∀ x y, D (x * y) = D x * y + x * D y)
    {d : ℕ} {y : Fin (d + 2) → F} (hy : LinearIndependent (constSubfield D hD) y)
    {i : ℕ} (hi : i ≤ d) (z : F) :
    wronskianOp D y (i + 1) z =
      y 0 * wronskianOp D (fun k : Fin (d + 1) ↦ D (y k.succ / y 0)) i (D (z / y 0)) :=
  wronskianOp_succ_reduced_aux D hD (hy.ne_zero 0)
    (wronskianOp_ne_zero D hD _ (linearIndependent_reduced D hD hy)) hi z

private lemma wronskianOp_coeff_decomp [CharZero F] (D : F →+ F)
    (hD : ∀ x y, D (x * y) = D x * y + x * D y)
    (v : Valuation F ℝ≥0) (C : ℝ≥0)
    (hD_hasse : ∀ (k : ℕ) (x : F), v (hasseOp D k x) ≤ C ^ k * v x)
    (hv_nat : ∀ k : ℕ, k ≠ 0 → (v (k : F))⁻¹ ≤ (k : ℝ≥0)) :
    ∀ {d : ℕ} (y : Fin (d + 1) → F), LinearIndependent (constSubfield D hD) y →
      ∀ m : ℕ, ∃ c : Fin (d + 1) → F,
        (∀ i : Fin (d + 1), m < i.val → c i = 0) ∧
        (∀ i : Fin (d + 1), i.val ≤ m → v (c i) ≤ (m : ℝ≥0) ^ i.val * C ^ (m - i.val)) ∧
        ∀ z ∈ Submodule.span (constSubfield D hD) (Set.range y),
          hasseOp D m z = ∑ i : Fin (d + 1), c i * wronskianOp D y i.val z := by
  intro d
  induction d with
  | zero =>
    intro y hy m
    have hy0 : y 0 ≠ 0 := hy.ne_zero 0
    refine ⟨fun _ ↦ hasseOp D m (y 0) / y 0, fun i hi ↦ by fin_cases i; omega, ?_, ?_⟩
    · intro i _
      fin_cases i
      simp only [pow_zero, one_mul, Nat.sub_zero, val_div_eq]
      exact (div_le_iff₀ (pos_iff_ne_zero.mpr (val_ne_zero_of_ne_zero v hy0))).mpr (hD_hasse m _)
    · intro z hz
      rw [Submodule.mem_span_range_iff_exists_fun] at hz
      rcases hz with ⟨a, rfl⟩
      rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.val_zero, wronskianOp_zero]
      change hasseOp D m ((a 0 : F) * y 0) = (hasseOp D m (y 0) / y 0) * ((a 0 : F) * y 0)
      rw [hasseOp, deriv_iterate_const_mul D hD (a 0).property]; simp only [hasseOp]
      field_simp [hy0]
  | succ d ih =>
    intro y hy m
    have hy0 : y 0 ≠ 0 := hy.ne_zero 0
    have hvy0 : 0 < v (y 0) := pos_iff_ne_zero.mpr (val_ne_zero_of_ne_zero v hy0)
    let y' : Fin (d + 1) → F := fun k ↦ D (y k.succ / y 0)
    have hy' : LinearIndependent (constSubfield D hD) y' := linearIndependent_reduced D hD hy
    choose c' hc'_zero hc'_bound hc'_eq using fun k ↦ ih y' hy' k
    let c0 : F := hasseOp D m (y 0) / y 0
    let c_succ : Fin (d + 1) → F := fun r ↦
      ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : F)⁻¹ * (hasseOp D (m - 1 - k) (y 0) / y 0) * c' k r
    refine ⟨Fin.cons c0 c_succ, ?_, ?_, ?_⟩
    · intro i hi
      cases i using Fin.cases with
      | zero => simp at hi
      | succ r =>
        rw [Fin.val_succ] at hi; simp only [Fin.cons_succ, c_succ]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_range] at hk; rw [hc'_zero k r (by omega), mul_zero]
    · intro i hi
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, Fin.val_zero, pow_zero, one_mul, Nat.sub_zero, c0, val_div_eq]
        exact (div_le_iff₀ hvy0).mpr (hD_hasse m (y 0))
      | succ r =>
        simp only [Fin.cons_succ, Fin.val_succ, c_succ]
        refine val_sum_le v (Finset.range m) _ fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        by_cases hkr : k < r.val
        · rw [hc'_zero k r hkr, mul_zero, map_zero]; exact zero_le
        · push Not at hkr
          rw [map_mul, map_mul, map_inv₀, val_div_eq]
          have h1 := hv_nat (k + 1) (Nat.succ_ne_zero k)
          have h2 : v (hasseOp D (m - 1 - k) (y 0)) / v (y 0) ≤ C ^ (m - 1 - k) :=
            (div_le_iff₀ hvy0).mpr (hD_hasse (m - 1 - k) (y 0))
          calc (v ((k + 1 : ℕ) : F))⁻¹ * (v (hasseOp D (m - 1 - k) (y 0)) / v (y 0)) *
                v (c' k r)
              ≤ ((k + 1 : ℕ) : ℝ≥0) * C ^ (m - 1 - k) * ((k : ℝ≥0) ^ r.val * C ^ (k - r.val)) :=
                mul_le_mul' (mul_le_mul' h1 h2) (hc'_bound k r hkr)
            _ = (((k + 1 : ℕ) : ℝ≥0) * (k : ℝ≥0) ^ r.val) * (C ^ (m - 1 - k) * C ^ (k -
                r.val)) := by
                ring
            _ ≤ ((m : ℝ≥0) * (m : ℝ≥0) ^ r.val) * C ^ (m - (r.val + 1)) := by
                rw [← pow_add, show m - 1 - k + (k - r.val) = m - (r.val + 1) by omega]
                exact mul_le_mul' (mul_le_mul' (by exact_mod_cast Nat.succ_le_of_lt hk)
                  (pow_le_pow_left (by exact_mod_cast le_of_lt hk) _)) le_rfl
            _ = (m : ℝ≥0) ^ (r.val + 1) * C ^ (m - (r.val + 1)) := by rw [pow_succ']
    · intro z hz
      have hspan : D (z / y 0) ∈ Submodule.span (constSubfield D hD) (Set.range y') := by
        rw [Submodule.mem_span_range_iff_exists_fun] at hz ⊢
        rcases hz with ⟨a, rfl⟩
        refine ⟨fun k ↦ a k.succ, ?_⟩
        symm
        rw [Fin.sum_univ_succ, add_div]
        change D ((a 0 : F) * y 0 / y 0 + (∑ k : Fin (d + 1), (a k.succ : F) * y k.succ) / y 0) =
          ∑ k : Fin (d + 1), (a k.succ : F) * y' k
        rw [mul_div_cancel_right₀ _ hy0, map_add, (a 0).property, zero_add,
          Finset.sum_div, map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [mul_div_assoc, hD, (a k.succ).property, zero_mul, zero_add]
      have hleib : hasseOp D m z = c0 * z +
          ∑ k ∈ Finset.range m,
            ((k + 1 : ℕ) : F)⁻¹ * hasseOp D (m - 1 - k) (y 0) * hasseOp D k (D (z / y 0)) := by
        have h1 := hasseOp_mul D hD m (y 0) (z / y 0)
        rw [mul_div_cancel₀ z hy0, Finset.sum_range_succ'] at h1
        rw [h1, add_comm]
        refine congrArg₂ (· + ·) (by simp only [Nat.sub_zero, hasseOp_zero, c0]; ring)
          (Finset.sum_congr rfl fun k _ ↦ by
            rw [show m - (k + 1) = m - 1 - k by omega, hasseOp_succ]; ring)
      rw [hleib, Fin.sum_univ_succ, Fin.cons_zero, Fin.val_zero, wronskianOp_zero]
      congr 1
      have hsub : ∀ k ∈ Finset.range m,
          ((k + 1 : ℕ) : F)⁻¹ * hasseOp D (m - 1 - k) (y 0) * hasseOp D k (D (z / y 0)) =
          ∑ r : Fin (d + 1),
            (((k + 1 : ℕ) : F)⁻¹ * (hasseOp D (m - 1 - k) (y 0) / y 0) * c' k r) *
              wronskianOp D y (r.val + 1) z := fun k _ ↦ by
        rw [hc'_eq k _ hspan, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hred := wronskianOp_succ_reduced D hD hy (Nat.lt_succ_iff.mp r.isLt) z
        change ((k + 1 : ℕ) : F)⁻¹ * hasseOp D (m - 1 - k) (y 0) *
            (c' k r * wronskianOp D y' r.val (D (z / y 0))) = _
        rw [hred]
        change ((k + 1 : ℕ) : F)⁻¹ * hasseOp D (m - 1 - k) (y 0) *
            (c' k r * wronskianOp D y' r.val (D (z / y 0))) =
          ((k + 1 : ℕ) : F)⁻¹ * (hasseOp D (m - 1 - k) (y 0) / y 0) * c' k r *
            (y 0 * wronskianOp D y' r.val (D (z / y 0)))
        field_simp [hy0]
      rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ by
        simp only [Fin.cons_succ, Fin.val_succ, c_succ, Finset.sum_mul]

private lemma wronskianOp_as_deriv_sum (D : F →+ F)
    (hD : ∀ x y, D (x * y) = D x * y + x * D y)
    (v : Valuation F ℝ≥0) (C : ℝ≥0)
    (hD_hasse : ∀ (k : ℕ) (x : F), v (hasseOp D k x) ≤ C ^ k * v x)
    {d : ℕ} (y : Fin (d + 1) → F) (hy : LinearIndependent (constSubfield D hD) y) :
    ∀ (i : ℕ), i ≤ d → ∃ q : ℕ → F,
      (∀ j, i < j → q j = 0) ∧
      (∀ j, j ≤ i → v (q j) ≤ C ^ (i - j)) ∧
      ∀ z : F, wronskianOp D y i z = ∑ j ∈ Finset.range (i + 1), q j * (D^[j]) z := by
  have hD_one : ∀ x : F, v (D x) ≤ C * v x := fun x ↦ by
    simpa [hasseOp_one, pow_one] using hD_hasse 1 x
  have hne := wronskianOp_ne_zero D hD y hy
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨fun j ↦ if j = 0 then 1 else 0, fun j hj ↦ by simp [Nat.ne_of_gt hj],
      fun j hj ↦ by rw [Nat.eq_zero_of_le_zero hj]; simp, fun z ↦ by simp [wronskianOp_zero]⟩
  | succ i ih =>
    intro hi
    rcases ih (by omega) with ⟨q, hq_zero, hq_bound, hq_eq⟩
    let a : F := D (wronskianOp D y i (y ⟨i, by omega⟩)) / wronskianOp D y i (y ⟨i, by omega⟩)
    have ha : v a ≤ C := by
      have hvp0 : 0 < v (wronskianOp D y i (y ⟨i, by omega⟩)) :=
        pos_iff_ne_zero.mpr (val_ne_zero_of_ne_zero v (hne ⟨i, by omega⟩))
      rw [val_div_eq]; exact (div_le_iff₀ hvp0).mpr (hD_one _)
    let q' : ℕ → F := fun j ↦
      (if j ≤ i then D (q j) - a * q j else 0) + (if 1 ≤ j then q (j - 1) else 0)
    refine ⟨q', fun j hj ↦ by simp [q', show ¬ j ≤ i by omega, hq_zero (j - 1) (by omega)],
      ?_, ?_⟩
    · intro j hj
      refine le_trans (v.map_add_le_max' _ _) (max_le ?_ ?_)
      · split_ifs with hji
        · refine le_trans (val_sub_le_max v _ _) (max_le ?_ ?_)
          · calc v (D (q j)) ≤ C * v (q j) := hD_one (q j)
              _ ≤ C * C ^ (i - j) := mul_le_mul' le_rfl (hq_bound j hji)
              _ = C ^ (i + 1 - j) := by rw [← pow_succ', show i - j + 1 = i + 1 - j by omega]
          · rw [map_mul]
            calc v a * v (q j) ≤ C * C ^ (i - j) := mul_le_mul' ha (hq_bound j hji)
              _ = C ^ (i + 1 - j) := by rw [← pow_succ', show i - j + 1 = i + 1 - j by omega]
        · simp
      · split_ifs with hj1
        · rw [← show i - (j - 1) = i + 1 - j by omega]; exact hq_bound (j - 1) (by omega)
        · simp
    · intro z
      rw [wronskianOp_succ D y (by omega), hq_eq z, map_sum, Finset.mul_sum]
      have hterm : ∀ j ∈ Finset.range (i + 1),
          D (q j * (D^[j]) z) = D (q j) * (D^[j]) z + q j * (D^[j + 1]) z := fun j _ ↦ by
        rw [hD, Function.iterate_succ_apply']
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, add_sub_right_comm,
        ← Finset.sum_sub_distrib]
      have hA : ∑ j ∈ Finset.range (i + 1), (D (q j) * (D^[j]) z - a * (q j * (D^[j]) z)) =
          ∑ j ∈ Finset.range (i + 2),
            (if j ≤ i then D (q j) - a * q j else 0) * (D^[j]) z := by
        symm
        rw [Finset.sum_range_succ]
        simp only [show ¬ (i + 1 ≤ i) by omega, ↓reduceIte, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), ↓reduceIte]; ring
      have hB : ∑ j ∈ Finset.range (i + 1), q j * (D^[j + 1]) z =
          ∑ j ∈ Finset.range (i + 2), (if 1 ≤ j then q (j - 1) else 0) * (D^[j]) z := by
        symm; rw [Finset.sum_range_succ']; simp
      rw [hA, hB, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [q', add_mul]

private lemma abstract_dwork_robba [CharZero F] (D : F →+ F)
    (hD : ∀ x y, D (x * y) = D x * y + x * D y)
    (v : Valuation F ℝ≥0) (C : ℝ≥0) (hC : 1 ≤ C)
    (hD_hasse : ∀ (k : ℕ) (x : F), v (hasseOp D k x) ≤ C ^ k * v x)
    (hv_nat : ∀ k : ℕ, k ≠ 0 → (v (k : F))⁻¹ ≤ (k : ℝ≥0))
    {d : ℕ} (y : Fin (d + 1) → F) (hy : LinearIndependent (constSubfield D hD) y) (m : ℕ) :
    ∃ coeff : Fin (d + 1) → F,
      (∀ j : Fin (d + 1), v (coeff j) ≤ ((m + 1 : ℕ) : ℝ≥0) ^ d * C ^ m) ∧
      ∀ z ∈ Submodule.span (constSubfield D hD) (Set.range y),
        hasseOp D m z = ∑ j : Fin (d + 1), coeff j * (D^[j.val]) z := by
  rcases wronskianOp_coeff_decomp D hD v C hD_hasse hv_nat y hy m with
    ⟨c, hc_zero, hc_bound, hc_eq⟩
  choose q hq_zero hq_bound hq_eq using
    fun i : Fin (d + 1) ↦ wronskianOp_as_deriv_sum D hD v C hD_hasse y hy i.val
      (Nat.lt_succ_iff.mp i.isLt)
  refine ⟨fun j ↦ ∑ i : Fin (d + 1), c i * q i j.val, ?_, ?_⟩
  · intro j
    refine val_sum_le v Finset.univ _ fun i _ ↦ ?_
    by_cases him : m < i.val
    · rw [hc_zero i him, zero_mul, map_zero]; exact zero_le
    · by_cases hij : i.val < j.val
      · rw [hq_zero i j.val hij, mul_zero, map_zero]; exact zero_le
      · push Not at him hij
        rw [map_mul]
        calc v (c i) * v (q i j.val)
            ≤ ((m : ℝ≥0) ^ i.val * C ^ (m - i.val)) * C ^ (i.val - j.val) :=
              mul_le_mul' (hc_bound i him) (hq_bound i j.val hij)
          _ = (m : ℝ≥0) ^ i.val * C ^ (m - j.val) := by
              rw [mul_assoc, ← pow_add, show m - i.val + (i.val - j.val) = m - j.val by omega]
          _ ≤ ((m + 1 : ℕ) : ℝ≥0) ^ d * C ^ m := by
              refine mul_le_mul' (le_trans (pow_le_pow_left (by exact_mod_cast Nat.le_succ m) _)
                (pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos m) (Nat.lt_succ_iff.mp i.isLt)))
                (pow_le_pow_right₀ hC (Nat.sub_le m j.val))
  · intro z hz
    rw [hc_eq z hz]
    have hrewrite : ∀ i : Fin (d + 1),
        c i * wronskianOp D y i.val z = ∑ j : Fin (d + 1), c i * q i j.val * (D^[j.val]) z :=
            fun i ↦ by
      rw [hq_eq i z, Finset.mul_sum,
        Fin.sum_univ_eq_sum_range (fun j ↦ c i * q i j * (D^[j]) z) (d + 1)]
      have hsub := Finset.sum_subset (f := fun j ↦ c i * q i j * (D^[j]) z)
        (Finset.range_mono (Nat.succ_le_succ (Nat.lt_succ_iff.mp i.isLt)))
        (fun j _ hj ↦ by rw [hq_zero i j (not_lt.mp (Finset.mem_range.not.mp hj)), mul_zero,
          zero_mul])
      rw [← hsub]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hrewrite]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm

end AbstractValuedDiffField

section FractionFieldDeriv

variable {R : Type*} [CommRing R] [IsDomain R]
variable {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]

private lemma algebraMap_ne_zero_of_mem_nzd {s : R} (hs : s ∈ nonZeroDivisors R) :
    algebraMap R F s ≠ 0 := fun h0 ↦
  nonZeroDivisors.ne_zero hs
    ((IsFractionRing.injective R F).eq_iff.mp (by rw [map_zero]; exact h0))

private noncomputable def extendDerivFun (d : R →+ R) (x : F) : F :=
  let h := IsFractionRing.div_surjective (A := R) x
  let a := h.choose
  let b := h.choose_spec.choose
  (algebraMap R F (d a) * algebraMap R F b - algebraMap R F a * algebraMap R F (d b)) /
    (algebraMap R F b) ^ 2

private lemma extendDerivFun_div (d : R →+ R) (hd : ∀ a b, d (a * b) = d a * b + a * d b)
    (a : R) {b : R} (hb : b ∈ nonZeroDivisors R) :
    extendDerivFun (F := F) d (algebraMap R F a / algebraMap R F b) =
      (algebraMap R F (d a) * algebraMap R F b - algebraMap R F a * algebraMap R F (d b)) /
        (algebraMap R F b) ^ 2 := by
  let ι : R →+* F := algebraMap R F
  dsimp only [extendDerivFun]
  set h := IsFractionRing.div_surjective (A := R) (ι a / ι b)
  set a' := h.choose
  set b' := h.choose_spec.choose
  have hb' : b' ∈ nonZeroDivisors R := h.choose_spec.choose_spec.1
  have hdiv : ι a' / ι b' = ι a / ι b := h.choose_spec.choose_spec.2
  have hb0 : ι b ≠ 0 := algebraMap_ne_zero_of_mem_nzd hb
  have hb'0 : ι b' ≠ 0 := algebraMap_ne_zero_of_mem_nzd hb'
  have hι_eq : ι a' * ι b = ι a * ι b' := (div_eq_div_iff hb'0 hb0).mp hdiv
  have heq : a' * b = a * b' :=
    IsFractionRing.injective R F (by simpa only [map_mul] using hι_eq)
  have hdeq : d a' * b + a' * d b = d a * b' + a * d b' := by
    have := congr_arg d heq
    rwa [hd, hd] at this
  have hι_deq : ι (d a') * ι b + ι a' * ι (d b) = ι (d a) * ι b' + ι a * ι (d b') := by
    simpa only [map_add, map_mul] using congr_arg ι hdeq
  rw [div_eq_div_iff (pow_ne_zero 2 hb'0) (pow_ne_zero 2 hb0)]
  linear_combination ι b' * ι b * hι_deq - (ι (d b') * ι b + ι (d b) * ι b') * hι_eq

private lemma extendDerivFun_zero (d : R →+ R) (hd : ∀ a b, d (a * b) = d a * b + a * d b) :
    extendDerivFun (F := F) d 0 = 0 := by
  have h0 : (0 : F) = algebraMap R F 0 / algebraMap R F 1 := by simp
  rw [h0, extendDerivFun_div d hd 0 (Submonoid.one_mem _)]
  simp

private lemma extendDerivFun_add (d : R →+ R) (hd : ∀ a b, d (a * b) = d a * b + a * d b)
    (x y : F) :
    extendDerivFun (F := F) d (x + y) =
      extendDerivFun (F := F) d x + extendDerivFun (F := F) d y := by
  rcases IsFractionRing.div_surjective (A := R) x with ⟨a₁, b₁, hb₁, rfl⟩
  rcases IsFractionRing.div_surjective (A := R) y with ⟨a₂, b₂, hb₂, rfl⟩
  have hb₁0 : algebraMap R F b₁ ≠ 0 := algebraMap_ne_zero_of_mem_nzd hb₁
  have hb₂0 : algebraMap R F b₂ ≠ 0 := algebraMap_ne_zero_of_mem_nzd hb₂
  have hsum : algebraMap R F a₁ / algebraMap R F b₁ + algebraMap R F a₂ / algebraMap R F b₂ =
      algebraMap R F (a₁ * b₂ + a₂ * b₁) / algebraMap R F (b₁ * b₂) := by
    simp only [map_add, map_mul]
    field_simp [hb₁0, hb₂0]
  rw [hsum, extendDerivFun_div d hd _ (Submonoid.mul_mem _ hb₁ hb₂),
    extendDerivFun_div d hd _ hb₁, extendDerivFun_div d hd _ hb₂]
  simp only [map_add, map_mul, hd]
  field_simp [hb₁0, hb₂0]
  ring

private noncomputable def extendDeriv (d : R →+ R)
    (hd : ∀ a b, d (a * b) = d a * b + a * d b) : F →+ F where
  toFun := extendDerivFun (F := F) d
  map_zero' := extendDerivFun_zero d hd
  map_add' := extendDerivFun_add d hd

private lemma extendDeriv_algebraMap (d : R →+ R)
    (hd : ∀ a b, d (a * b) = d a * b + a * d b) (a : R) :
    extendDeriv (F := F) d hd (algebraMap R F a) = algebraMap R F (d a) := by
  have hd1 : d 1 = 0 := by
    have h := hd 1 1
    simp only [one_mul, mul_one] at h
    exact left_eq_add.mp h
  change extendDerivFun (F := F) d (algebraMap R F a) = _
  have h1 : algebraMap R F a = algebraMap R F a / algebraMap R F 1 := by simp
  rw [h1, extendDerivFun_div d hd a (Submonoid.one_mem _)]
  simp [hd1]

private lemma extendDeriv_mul (d : R →+ R)
    (hd : ∀ a b, d (a * b) = d a * b + a * d b) (x y : F) :
    extendDeriv (F := F) d hd (x * y) =
      extendDeriv (F := F) d hd x * y + x * extendDeriv (F := F) d hd y := by
  change extendDerivFun (F := F) d (x * y) =
    extendDerivFun (F := F) d x * y + x * extendDerivFun (F := F) d y
  rcases IsFractionRing.div_surjective (A := R) x with ⟨a₁, b₁, hb₁, rfl⟩
  rcases IsFractionRing.div_surjective (A := R) y with ⟨a₂, b₂, hb₂, rfl⟩
  have hb₁0 : algebraMap R F b₁ ≠ 0 := algebraMap_ne_zero_of_mem_nzd hb₁
  have hb₂0 : algebraMap R F b₂ ≠ 0 := algebraMap_ne_zero_of_mem_nzd hb₂
  have hprod : (algebraMap R F a₁ / algebraMap R F b₁) *
        (algebraMap R F a₂ / algebraMap R F b₂) =
      algebraMap R F (a₁ * a₂) / algebraMap R F (b₁ * b₂) := by
    simp only [map_mul]
    field_simp [hb₁0, hb₂0]
  rw [hprod, extendDerivFun_div d hd _ (Submonoid.mul_mem _ hb₁ hb₂),
    extendDerivFun_div d hd _ hb₁, extendDerivFun_div d hd _ hb₂]
  simp only [map_add, map_mul, hd]
  field_simp [hb₁0, hb₂0]
  ring

private lemma extendDeriv_iterate_algebraMap (d : R →+ R)
    (hd : ∀ a b, d (a * b) = d a * b + a * d b) (k : ℕ) (a : R) :
    ((extendDeriv (F := F) d hd)^[k]) (algebraMap R F a) =
      algebraMap R F ((d^[k]) a) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply, extendDeriv_algebraMap]
    exact ih _

end FractionFieldDeriv

section TateFractionField

variable {K : Type u} [NormedField K] [IsUltrametricDist K]

private lemma norm_sum_le_of_forall {ι : Type*} (s : Finset ι) (f : ι → K) {b : ℝ}
    (hb0 : 0 ≤ b) (hb : ∀ i ∈ s, ‖f i‖ ≤ b) :
    ‖∑ i ∈ s, f i‖ ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _)
      (max_le (hb a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)))

private lemma norm_coeff_hasseDeriv_mul_pow_le {r : ℝ} (hr : 0 < r) (f : K⟦X⟧) (k n : ℕ) :
    ‖(PowerSeries.hasseDeriv k f).coeff n‖ * r ^ n ≤
      r⁻¹ ^ k * (‖f.coeff (n + k)‖ * r ^ (n + k)) := by
  rw [PowerSeries.coeff_hasseDeriv, norm_mul]
  have hchoose : ‖(((n + k).choose k : ℕ) : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K _
  calc ‖(((n + k).choose k : ℕ) : K)‖ * ‖f.coeff (n + k)‖ * r ^ n
      ≤ 1 * ‖f.coeff (n + k)‖ * r ^ n := by gcongr
    _ = r⁻¹ ^ k * (‖f.coeff (n + k)‖ * r ^ (n + k)) := by
        rw [one_mul, pow_add, inv_pow]
        have hrk : r ^ k ≠ 0 := pow_ne_zero k hr.ne'
        field_simp [hrk]

private lemma isRestricted_hasseDeriv {r : ℝ} (hr : 0 < r) {f : K⟦X⟧}
    (hf : f.IsRestricted r) (k : ℕ) : (PowerSeries.hasseDeriv k f).IsRestricted r := by
  rw [PowerSeries.isRestricted_iff, Nat.cofinite_eq_atTop] at hf ⊢
  refine squeeze_zero (fun n ↦ by positivity) (norm_coeff_hasseDeriv_mul_pow_le hr f k) ?_
  simpa [mul_zero] using (hf.comp (Filter.tendsto_add_atTop_nat k)).const_mul (r⁻¹ ^ k)

private lemma gaussVal_hasseDeriv_le {r : ℝ} (hr : 0 < r)
    (f : PowerSeries.IsRestricted.subring (R := K) r) (k : ℕ) :
    (TauCeti.PowerSeries.gaussValuation (R := K) hr
        ⟨PowerSeries.hasseDeriv k (f : K⟦X⟧), isRestricted_hasseDeriv hr f.property k⟩ : ℝ) ≤
      r⁻¹ ^ k * (TauCeti.PowerSeries.gaussValuation (R := K) hr f : ℝ) := by
  have : Fact (0 < r) := ⟨hr⟩
  rw [← TauCeti.PowerSeries.nnnorm_eq_gaussValuation,
    ← TauCeti.PowerSeries.nnnorm_eq_gaussValuation,
    coe_nnNorm, coe_nnNorm, TauCeti.PowerSeries.norm_le_iff]
  intro n
  exact le_trans (norm_coeff_hasseDeriv_mul_pow_le hr (f : K⟦X⟧) k n)
    (mul_le_mul_of_nonneg_left
      (TauCeti.PowerSeries.norm_coeff_mul_pow_le f (n + k)) (by positivity))

private lemma isRestricted_derivative {r : ℝ} (hr : 0 < r) {f : K⟦X⟧}
    (hf : f.IsRestricted r) : (PowerSeries.derivative f).IsRestricted r := by
  rw [← PowerSeries.hasseDeriv_one_apply]; exact isRestricted_hasseDeriv hr hf 1

private noncomputable def restrictedDerivHom {r : ℝ} (hr : 0 < r) :
    PowerSeries.IsRestricted.subring (R := K) r →+
      PowerSeries.IsRestricted.subring (R := K) r where
  toFun f := ⟨PowerSeries.derivative (f : K⟦X⟧), isRestricted_derivative hr f.property⟩
  map_zero' := Subtype.ext (map_zero PowerSeries.derivative)
  map_add' f g := Subtype.ext (map_add PowerSeries.derivative (f : K⟦X⟧) (g : K⟦X⟧))

private lemma restrictedDerivHom_mul {r : ℝ} (hr : 0 < r)
    (f g : PowerSeries.IsRestricted.subring (R := K) r) :
    restrictedDerivHom hr (f * g) =
      restrictedDerivHom hr f * g + f * restrictedDerivHom hr g := by
  apply Subtype.ext
  change PowerSeries.derivative ((f : K⟦X⟧) * (g : K⟦X⟧)) =
    PowerSeries.derivative (f : K⟦X⟧) * (g : K⟦X⟧) +
      (f : K⟦X⟧) * PowerSeries.derivative (g : K⟦X⟧)
  rw [PowerSeries.derivative.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm (g : K⟦X⟧)]

private lemma coe_restrictedDerivHom_iterate {r : ℝ} (hr : 0 < r) (k : ℕ)
    (f : PowerSeries.IsRestricted.subring (R := K) r) :
    ((((restrictedDerivHom hr)^[k]) f : PowerSeries.IsRestricted.subring (R := K) r) : K⟦X⟧) =
      ((PowerSeries.derivative (R := K))^[k]) (f : K⟦X⟧) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    exact ih (restrictedDerivHom hr f)

private noncomputable def fracVal {r : ℝ} (hr : 0 < r)
    (Fr : Type*) [Field Fr]
    [Algebra (PowerSeries.IsRestricted.subring (R := K) r) Fr]
    [IsFractionRing (PowerSeries.IsRestricted.subring (R := K) r) Fr] :
    Valuation Fr ℝ≥0 :=
  (TauCeti.PowerSeries.gaussValuation (R := K) hr).extendToLocalization
    (fun x hx ↦ by
      change TauCeti.PowerSeries.gaussValuation (R := K) hr x ≠ 0
      rw [ne_eq, TauCeti.PowerSeries.gaussValuation_eq_zero_iff hr]
      exact nonZeroDivisors.ne_zero hx)
    Fr

private lemma fracVal_algebraMap {r : ℝ} (hr : 0 < r)
    {Fr : Type*} [Field Fr]
    [Algebra (PowerSeries.IsRestricted.subring (R := K) r) Fr]
    [IsFractionRing (PowerSeries.IsRestricted.subring (R := K) r) Fr]
    (f : PowerSeries.IsRestricted.subring (R := K) r) :
    fracVal (K := K) hr Fr (algebraMap (PowerSeries.IsRestricted.subring (R := K) r) Fr f) =
      TauCeti.PowerSeries.gaussValuation (R := K) hr f := by
  rw [fracVal, Valuation.extendToLocalization_apply_map_apply]

private lemma charZero_isRestricted_fracRing [CharZero K] (r : ℝ)
    (Fr : Type*) [Field Fr]
    [Algebra (PowerSeries.IsRestricted.subring (R := K) r) Fr]
    [IsFractionRing (PowerSeries.IsRestricted.subring (R := K) r) Fr] :
    CharZero Fr := by
  refine ⟨fun a b h ↦ ?_⟩
  have h1 : algebraMap (PowerSeries.IsRestricted.subring (R := K) r) Fr (a : _) =
      algebraMap (PowerSeries.IsRestricted.subring (R := K) r) Fr (b : _) := by
    simpa only [map_natCast] using h
  have h2 := IsFractionRing.injective (PowerSeries.IsRestricted.subring (R := K) r) Fr h1
  have h3 : ((a : K⟦X⟧)) = ((b : K⟦X⟧)) := by simpa using congr_arg Subtype.val h2
  have h4 : (a : K) = (b : K) := by simpa using congr_arg PowerSeries.constantCoeff h3
  exact Nat.cast_injective h4

private lemma fracVal_hasseOp_algebraMap {r : ℝ} (hr : 0 < r) [CharZero K]
    {Fr : Type*} [Field Fr]
    [Algebra (PowerSeries.IsRestricted.subring (R := K) r) Fr]
    [IsFractionRing (PowerSeries.IsRestricted.subring (R := K) r) Fr]
    (k : ℕ) (f : PowerSeries.IsRestricted.subring (R := K) r) :
    fracVal (K := K) hr Fr
      (hasseOp (extendDeriv (F := Fr) (restrictedDerivHom (K := K) hr)
          (restrictedDerivHom_mul (K := K) hr)) k
        (algebraMap (PowerSeries.IsRestricted.subring (R := K) r) Fr f)) ≤
      (Real.toNNReal r⁻¹) ^ k *
        fracVal (K := K) hr Fr
          (algebraMap (PowerSeries.IsRestricted.subring (R := K) r) Fr f) := by
  have : CharZero Fr := charZero_isRestricted_fracRing (K := K) r Fr
  let g : PowerSeries.IsRestricted.subring (R := K) r :=
    ⟨PowerSeries.hasseDeriv k (f : K⟦X⟧), isRestricted_hasseDeriv hr f.property k⟩
  have hg : ((k.factorial : ℕ) : PowerSeries.IsRestricted.subring (R := K) r) * g =
      ((restrictedDerivHom hr)^[k]) f := by
    apply Subtype.ext
    rw [coe_restrictedDerivHom_iterate, ← PowerSeries.factorial_smul_hasseDeriv]
    simp [g, nsmul_eq_mul]
  have hhasse : hasseOp (extendDeriv (F := Fr) (restrictedDerivHom (K := K) hr)
        (restrictedDerivHom_mul (K := K) hr)) k
        (algebraMap (PowerSeries.IsRestricted.subring (R := K) r) Fr f) =
      algebraMap (PowerSeries.IsRestricted.subring (R := K) r) Fr g := by
    rw [hasseOp, extendDeriv_iterate_algebraMap, ← hg, map_mul, map_natCast]
    have hfac0 : (k.factorial : Fr) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [mul_div_cancel_left₀ _ hfac0]
  rw [hhasse, fracVal_algebraMap, fracVal_algebraMap, ← NNReal.coe_le_coe,
    NNReal.coe_mul, NNReal.coe_pow, Real.coe_toNNReal r⁻¹ (inv_nonneg.mpr hr.le)]
  exact gaussVal_hasseDeriv_le hr f k

private lemma fracVal_hasseOp_le {r : ℝ} (hr : 0 < r) [CharZero K]
    {Fr : Type*} [Field Fr]
    [Algebra (PowerSeries.IsRestricted.subring (R := K) r) Fr]
    [IsFractionRing (PowerSeries.IsRestricted.subring (R := K) r) Fr] :
    ∀ (k : ℕ) (x : Fr),
      fracVal (K := K) hr Fr
        (hasseOp (extendDeriv (F := Fr) (restrictedDerivHom (K := K) hr)
          (restrictedDerivHom_mul (K := K) hr)) k x) ≤
        (Real.toNNReal r⁻¹) ^ k * fracVal (K := K) hr Fr x := by
  have : CharZero Fr := charZero_isRestricted_fracRing (K := K) r Fr
  let D : Fr →+ Fr :=
    extendDeriv (restrictedDerivHom (K := K) hr) (restrictedDerivHom_mul (K := K) hr)
  let hD : ∀ x y, D (x * y) = D x * y + x * D y :=
    extendDeriv_mul (restrictedDerivHom (K := K) hr) (restrictedDerivHom_mul (K := K) hr)
  let v : Valuation Fr ℝ≥0 := fracVal (K := K) hr Fr
  let C : ℝ≥0 := Real.toNNReal r⁻¹
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x
    rcases IsFractionRing.div_surjective (A := PowerSeries.IsRestricted.subring (R := K) r) x
      with ⟨a, b, hb, rfl⟩
    set aF : Fr := algebraMap (PowerSeries.IsRestricted.subring (R := K) r) Fr a
    set bF : Fr := algebraMap (PowerSeries.IsRestricted.subring (R := K) r) Fr b
    have hbF0 : bF ≠ 0 := algebraMap_ne_zero_of_mem_nzd hb
    have hvbF : 0 < v bF := pos_iff_ne_zero.mpr (val_ne_zero_of_ne_zero v hbF0)
    have hmul : aF = bF * (aF / bF) := (mul_div_cancel₀ aF hbF0).symm
    have hleib := hasseOp_mul D hD k bF (aF / bF)
    rw [← hmul, Finset.sum_range_succ, Nat.sub_self, hasseOp_zero] at hleib
    have hrel : bF * hasseOp D k (aF / bF) =
        hasseOp D k aF - ∑ j ∈ Finset.range k, hasseOp D (k - j) bF * hasseOp D j (aF / bF) :=
      eq_sub_of_add_eq' hleib.symm
    have hbound : v (bF * hasseOp D k (aF / bF)) ≤ C ^ k * v bF * v (aF / bF) := by
      rw [hrel]
      refine le_trans (val_sub_le_max v _ _) (max_le ?_ ?_)
      · calc v (hasseOp D k aF) ≤ C ^ k * v aF := fracVal_hasseOp_algebraMap (K := K) hr k a
          _ = C ^ k * (v bF * v (aF / bF)) := by rw [← map_mul, ← hmul]
          _ = C ^ k * v bF * v (aF / bF) := by ring
      · refine val_sum_le v (Finset.range k) _ fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [map_mul]
        calc v (hasseOp D (k - j) bF) * v (hasseOp D j (aF / bF))
            ≤ (C ^ (k - j) * v bF) * (C ^ j * v (aF / bF)) :=
              mul_le_mul' (fracVal_hasseOp_algebraMap (K := K) hr (k - j) b) (ih j hj (aF / bF))
          _ = (C ^ (k - j) * C ^ j) * v bF * v (aF / bF) := by ring
          _ = C ^ k * v bF * v (aF / bF) := by
              rw [← pow_add, Nat.sub_add_cancel (le_of_lt hj)]
    rw [map_mul] at hbound
    have hbound' : v bF * v (hasseOp D k (aF / bF)) ≤ v bF * (C ^ k * v (aF / bF)) := by
      calc v bF * v (hasseOp D k (aF / bF)) ≤ C ^ k * v bF * v (aF / bF) := hbound
        _ = v bF * (C ^ k * v (aF / bF)) := by ring
    exact le_of_mul_le_mul_left hbound' hvbF

private lemma fracVal_nat_inv_le (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {r : ℝ} (hr : 0 < r)
    {Fr : Type*} [Field Fr]
    [Algebra (PowerSeries.IsRestricted.subring (R := K) r) Fr]
    [IsFractionRing (PowerSeries.IsRestricted.subring (R := K) r) Fr]
    (k : ℕ) (hk : k ≠ 0) :
    (fracVal (K := K) hr Fr (k : Fr))⁻¹ ≤ (k : ℝ≥0) := by
  have hcast : (k : Fr) =
      algebraMap (PowerSeries.IsRestricted.subring (R := K) r) Fr
        ⟨PowerSeries.C (k : K), PowerSeries.isRestricted_C r (k : K)⟩ := by
    rw [← map_natCast (algebraMap (PowerSeries.IsRestricted.subring (R := K) r) Fr)]
    congr 1
  rw [hcast, fracVal_algebraMap, TauCeti.PowerSeries.gaussValuation_C,
    ← NNReal.coe_le_coe, NNReal.coe_inv, coe_nnNorm, NNReal.coe_natCast]
  have halg : (k : K) = algebraMap ℚ_[p] K (k : ℚ_[p]) := by simp
  rw [halg, norm_algebraMap', Padic.norm_natCast_eq_zpow hk, zpow_neg, zpow_natCast, inv_inv,
    Nat.padicValNat_def]
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hk) (pow_multiplicity_dvd p k)

omit [IsUltrametricDist K] in
private lemma isRestricted_of_norm_coeff_le {r M : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {f : K⟦X⟧} (hf : ∀ m, ‖f.coeff m‖ ≤ M) : f.IsRestricted r := by
  rw [PowerSeries.isRestricted_iff, Nat.cofinite_eq_atTop]
  have hlim : Filter.Tendsto (fun n ↦ M * r ^ n) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul M
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hlim
  exact mul_le_mul_of_nonneg_right (hf n) (pow_nonneg hr0.le n)

private lemma gaussVal_mk_le {r M : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hM0 : 0 ≤ M)
    {f : K⟦X⟧} (hf : ∀ m, ‖f.coeff m‖ ≤ M) :
    (TauCeti.PowerSeries.gaussValuation (R := K) hr0
      ⟨f, isRestricted_of_norm_coeff_le hr0 hr1 hf⟩ : ℝ) ≤ M := by
  have : Fact (0 < r) := ⟨hr0⟩
  rw [← TauCeti.PowerSeries.nnnorm_eq_gaussValuation, coe_nnNorm, TauCeti.PowerSeries.norm_le_iff]
  intro n
  calc ‖f.coeff n‖ * r ^ n ≤ M * r ^ n := mul_le_mul_of_nonneg_right (hf n) (pow_nonneg hr0.le n)
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr0.le hr1.le) hM0
    _ = M := mul_one M

private lemma norm_coeff_zero_le_gaussVal {r : ℝ} (hr0 : 0 < r)
    (f : PowerSeries.IsRestricted.subring (R := K) r) :
    ‖(f : K⟦X⟧).coeff 0‖ ≤ (TauCeti.PowerSeries.gaussValuation (R := K) hr0 f : ℝ) := by
  have : Fact (0 < r) := ⟨hr0⟩
  rw [← TauCeti.PowerSeries.nnnorm_eq_gaussValuation, coe_nnNorm]
  simpa using TauCeti.PowerSeries.norm_coeff_mul_pow_le f 0

end TateFractionField

section MatrixSystem

variable {K : Type u} [NormedField K]

private noncomputable def iterMatrix {n : ℕ} (B : Matrix (Fin n) (Fin n) K⟦X⟧) :
    ℕ → Matrix (Fin n) (Fin n) K⟦X⟧
  | 0 => 1
  | k + 1 => (iterMatrix B k).map PowerSeries.derivative + iterMatrix B k * B

private lemma matrix_map_derivative_mul {n : ℕ} (A C : Matrix (Fin n) (Fin n) K⟦X⟧) :
    (A * C).map PowerSeries.derivative =
      A.map PowerSeries.derivative * C + A * C.map PowerSeries.derivative := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [PowerSeries.derivative.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm (C l j)]

private lemma norm_coeff_derivative_le [IsUltrametricDist K] (f : K⟦X⟧) (m : ℕ) :
    ‖(PowerSeries.derivative f).coeff m‖ ≤ ‖f.coeff (m + 1)‖ := by
  rw [PowerSeries.coeff_derivative, norm_mul]
  have h1 : ‖((m + 1 : ℕ) : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K (m + 1)
  have hcast : ((m : K) + 1) = ((m + 1 : ℕ) : K) := by push_cast; rfl
  rw [hcast]
  calc ‖f.coeff (m + 1)‖ * ‖((m + 1 : ℕ) : K)‖ ≤ ‖f.coeff (m + 1)‖ * 1 := by gcongr
    _ = ‖f.coeff (m + 1)‖ := mul_one _

private lemma norm_coeff_mul_le [IsUltrametricDist K] {f g : K⟦X⟧} {M₁ M₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hf : ∀ m, ‖f.coeff m‖ ≤ M₁) (hg : ∀ m, ‖g.coeff m‖ ≤ M₂) (m : ℕ) :
    ‖(f * g).coeff m‖ ≤ M₁ * M₂ := by
  rw [PowerSeries.coeff_mul]
  refine norm_sum_le_of_forall _ _ (mul_nonneg hM₁ hM₂) fun pq _ ↦ ?_
  rw [norm_mul]
  exact mul_le_mul (hf pq.1) (hg pq.2) (norm_nonneg _) hM₁

private lemma norm_coeff_iterMatrix_le [IsUltrametricDist K] {n : ℕ} {M : ℝ} (hM : 1 ≤ M)
    (B : Matrix (Fin n) (Fin n) K⟦X⟧) (hB : ∀ i j m, ‖(B i j).coeff m‖ ≤ M) :
    ∀ k i j m, ‖(iterMatrix B k i j).coeff m‖ ≤ M ^ k := by
  have hM0 : 0 ≤ M := le_trans zero_le_one hM
  intro k
  induction k with
  | zero =>
    intro i j m
    simp only [iterMatrix, pow_zero]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.one_apply_eq, PowerSeries.coeff_one]
      split_ifs <;> simp
    · simp [Matrix.one_apply_ne hij]
  | succ k ih =>
    intro i j m
    simp only [iterMatrix, Matrix.add_apply, Matrix.map_apply, map_add]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)
    · calc ‖(PowerSeries.derivative (iterMatrix B k i j)).coeff m‖
          ≤ ‖(iterMatrix B k i j).coeff (m + 1)‖ := norm_coeff_derivative_le _ m
        _ ≤ M ^ k := ih i j (m + 1)
        _ ≤ M ^ (k + 1) := by
            rw [pow_succ]
            exact le_mul_of_one_le_right (pow_nonneg hM0 k) hM
    · simp only [Matrix.mul_apply, map_sum]
      refine norm_sum_le_of_forall Finset.univ _ (pow_nonneg hM0 (k + 1)) fun l _ ↦ ?_
      rw [pow_succ]
      exact norm_coeff_mul_le (pow_nonneg hM0 k) hM0 (ih i l) (hB l j) m

private lemma map_derivative_iterate_eq_iterMatrix_mul {n : ℕ}
    (B : Matrix (Fin n) (Fin n) K⟦X⟧)
    (U : Matrix (Fin n) (Fin n) K⟦X⟧)
    (hU : U.map PowerSeries.derivative = B * U) :
    ∀ k, U.map ((PowerSeries.derivative (R := K))^[k]) = iterMatrix B k * U := by
  intro k
  induction k with
  | zero =>
    refine Matrix.ext fun i j ↦ ?_
    simp [iterMatrix]
  | succ k ih =>
    have hcomp : U.map ((PowerSeries.derivative (R := K))^[k + 1]) =
        (U.map ((PowerSeries.derivative (R := K))^[k])).map PowerSeries.derivative := by
      refine Matrix.ext fun i j ↦ ?_
      rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, Function.iterate_succ_apply']
    rw [hcomp, ih, matrix_map_derivative_mul, hU, ← Matrix.mul_assoc, ← Matrix.add_mul]
    rfl

private lemma coeff_zero_iterMatrix_eq_factorial_mul {n : ℕ}
    (B : Matrix (Fin n) (Fin n) K⟦X⟧)
    (U : Matrix (Fin n) (Fin n) K⟦X⟧)
    (hU0 : U.map PowerSeries.constantCoeff = 1)
    (hU : U.map PowerSeries.derivative = B * U) (m : ℕ) (i j : Fin n) :
    (iterMatrix B m i j).coeff 0 = (m.factorial : K) * (U i j).coeff m := by
  have h1 := map_derivative_iterate_eq_iterMatrix_mul B U hU m
  have h2 : (U.map ((PowerSeries.derivative (R := K))^[m])).map PowerSeries.constantCoeff =
      (iterMatrix B m).map PowerSeries.constantCoeff := by
    rw [h1, Matrix.map_mul, hU0, Matrix.mul_one]
  have h3 := congr_fun (congr_fun h2 i) j
  simp only [Matrix.map_apply] at h3
  rw [PowerSeries.coeff_zero_eq_constantCoeff, ← h3, ← PowerSeries.coeff_zero_eq_constantCoeff,
    ← PowerSeries.factorial_smul_hasseDeriv, map_nsmul, PowerSeries.coeff_hasseDeriv,
    zero_add, Nat.choose_self, Nat.cast_one, one_mul, nsmul_eq_mul]

private lemma norm_coeff_le_of_radius [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {n : ℕ} {M : ℝ} (hM : 1 ≤ M)
    (B : Matrix (Fin n) (Fin n) K⟦X⟧)
    (hB : ∀ i j m, ‖(B i j).coeff m‖ ≤ M)
    (U : (Matrix (Fin n) (Fin n) (PowerSeries.OnOpenDisc.subring K 1))ˣ)
    (hU0 : (U.val.map fun g ↦ PowerSeries.constantCoeff (g : K⟦X⟧)) = 1)
    (hU : (U.val.map fun g ↦ PowerSeries.derivative (g : K⟦X⟧)) =
      B * (U.val.map Subtype.val))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (Fr : Type u) [Field Fr]
    [Algebra (PowerSeries.IsRestricted.subring (R := K) r) Fr]
    [IsFractionRing (PowerSeries.IsRestricted.subring (R := K) r) Fr]
    (α β : Fin n) (m : ℕ) :
    ‖((U.val α β : PowerSeries.OnOpenDisc.subring K 1) : K⟦X⟧).coeff m‖ ≤
      M ^ (n - 1) * ((m + 1 : ℕ) : ℝ) ^ (n - 1) * (r⁻¹) ^ m := by
  classical
  have : CharZero K := ⟨fun a b h ↦
    Nat.cast_injective ((algebraMap ℚ_[p] K).injective (by simpa using h))⟩
  have : CharZero Fr := charZero_isRestricted_fracRing (K := K) r Fr
  let Rr := PowerSeries.IsRestricted.subring (R := K) r
  let Dr : Fr →+ Fr :=
    extendDeriv (restrictedDerivHom (K := K) hr0) (restrictedDerivHom_mul (K := K) hr0)
  let hDr : ∀ x y, Dr (x * y) = Dr x * y + x * Dr y :=
    extendDeriv_mul (restrictedDerivHom (K := K) hr0) (restrictedDerivHom_mul (K := K) hr0)
  let vr : Valuation Fr ℝ≥0 := fracVal (K := K) hr0 Fr
  let Cr : ℝ≥0 := Real.toNNReal r⁻¹
  have hCr_coe : (Cr : ℝ) = r⁻¹ := Real.coe_toNNReal r⁻¹ (inv_nonneg.mpr hr0.le)
  have hCr : 1 ≤ Cr := by
    rw [← NNReal.coe_le_coe, NNReal.coe_one, hCr_coe]
    exact (one_le_inv₀ hr0).mpr hr1.le
  let φ : PowerSeries.OnOpenDisc.subring K 1 →+* Fr :=
    (algebraMap Rr Fr).comp (TauCeti.PowerSeries.OnOpenDisc.restrict (R := K) ⟨r, ⟨hr0, hr1⟩⟩)
  let UF : Matrix (Fin n) (Fin n) Fr := U.val.map φ
  let UinvF : Matrix (Fin n) (Fin n) Fr := U.inv.map φ
  have hUF_mul : UF * UinvF = 1 := by
    rw [← Matrix.map_mul, U.val_inv, Matrix.map_one φ (map_zero φ) (map_one φ)]
  let hBr : ∀ k i j, (iterMatrix B k i j).IsRestricted r := fun k i j ↦
    isRestricted_of_norm_coeff_le hr0 hr1 (norm_coeff_iterMatrix_le hM B hB k i j)
  let BF : ℕ → Matrix (Fin n) (Fin n) Fr := fun k i j ↦
    algebraMap Rr Fr ⟨iterMatrix B k i j, hBr k i j⟩
  have hU_coe : (U.val.map Subtype.val).map PowerSeries.derivative =
      B * (U.val.map Subtype.val) := by
    rw [Matrix.map_map]; exact hU
  have hU0_coe : (U.val.map Subtype.val).map PowerSeries.constantCoeff = 1 := by
    rw [Matrix.map_map]; exact hU0
  have hDr_UF : ∀ k γ, ((Dr)^[k]) (UF α γ) = ∑ l : Fin n, BF k α l * UF l γ := by
    intro k γ
    have hentry := congr_fun (congr_fun
      (map_derivative_iterate_eq_iterMatrix_mul B (U.val.map Subtype.val) hU_coe k) α) γ
    simp only [Matrix.map_apply, Matrix.mul_apply] at hentry
    change ((Dr)^[k]) (algebraMap Rr Fr
      (TauCeti.PowerSeries.OnOpenDisc.restrict ⟨r, ⟨hr0, hr1⟩⟩ (U.val α γ))) = _
    rw [extendDeriv_iterate_algebraMap]
    have hsub : ((restrictedDerivHom hr0)^[k])
        (TauCeti.PowerSeries.OnOpenDisc.restrict ⟨r, ⟨hr0, hr1⟩⟩ (U.val α γ)) =
        ∑ l : Fin n, ⟨iterMatrix B k α l, hBr k α l⟩ *
          TauCeti.PowerSeries.OnOpenDisc.restrict ⟨r, ⟨hr0, hr1⟩⟩ (U.val l γ) := by
      apply Subtype.ext
      rw [coe_restrictedDerivHom_iterate, TauCeti.PowerSeries.OnOpenDisc.coe_restrict]
      change ((PowerSeries.derivative (R := K))^[k]) (U.val α γ : K⟦X⟧) =
        (PowerSeries.IsRestricted.subring (R := K) r).subtype
          (∑ l : Fin n, ⟨iterMatrix B k α l, hBr k α l⟩ *
            TauCeti.PowerSeries.OnOpenDisc.restrict ⟨r, ⟨hr0, hr1⟩⟩ (U.val l γ))
      rw [map_sum]
      simp only [Subring.coe_subtype, Subring.coe_mul]
      rw [hentry]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [TauCeti.PowerSeries.OnOpenDisc.coe_restrict]
    rw [hsub, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul]
    rfl
  let rowSet : Set Fr := Set.range (fun γ : Fin n ↦ UF α γ)
  rcases exists_linearIndependent (constSubfield Dr hDr) rowSet with
    ⟨t, ht_sub, ht_span, ht_indep⟩
  have ht_fin : t.Finite := (Set.finite_range _).subset ht_sub
  let : Fintype t := ht_fin.fintype
  have ht_nonempty : t.Nonempty := by
    by_contra hmt
    rw [Set.not_nonempty_iff_eq_empty] at hmt
    have hall : ∀ γ : Fin n, UF α γ = 0 := fun γ ↦ by
      have hmem : UF α γ ∈ Submodule.span (constSubfield Dr hDr) t := by
        rw [ht_span]
        exact Submodule.subset_span ⟨γ, rfl⟩
      rwa [hmt, Submodule.span_empty, Submodule.mem_bot] at hmem
    have h1 := congr_fun (congr_fun hUF_mul α) α
    simp only [Matrix.mul_apply, Matrix.one_apply_eq, hall, zero_mul, Finset.sum_const_zero] at h1
    exact zero_ne_one h1
  have hcard_pos : 0 < Fintype.card t := Fintype.card_pos_iff.mpr ht_nonempty.to_subtype
  have hcard_le : Fintype.card t ≤ n := by
    have hsub_fin : ht_fin.toFinset ⊆ Finset.univ.image (fun γ : Fin n ↦ UF α γ) := by
      intro x hx
      rw [Set.Finite.mem_toFinset] at hx
      rcases ht_sub hx with ⟨γ, rfl⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_univ γ)
    calc Fintype.card t = ht_fin.toFinset.card := (Set.Finite.card_toFinset ht_fin).symm
      _ ≤ (Finset.univ.image (fun γ : Fin n ↦ UF α γ)).card := Finset.card_le_card hsub_fin
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := Fintype.card_fin n
  set d := Fintype.card t - 1
  have hd_eq : d + 1 = Fintype.card t := Nat.sub_add_cancel hcard_pos
  have hd_le : d ≤ n - 1 := by omega
  let e : Fin (d + 1) ≃ t := (Fintype.equivFinOfCardEq hd_eq.symm).symm
  let y : Fin (d + 1) → Fr := fun i ↦ (e i : Fr)
  have hy_indep : LinearIndependent (constSubfield Dr hDr) y := ht_indep.comp e e.injective
  have hy_range : Set.range y = t := by
    ext x
    simp only [Set.mem_range, y]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  rcases abstract_dwork_robba Dr hDr vr Cr hCr (fracVal_hasseOp_le hr0)
      (fracVal_nat_inv_le p hr0) y hy_indep m with ⟨dcoeff, hdcoeff_bound, hdcoeff_eq⟩
  have hrow_eq : ∀ γ : Fin n,
      hasseOp Dr m (UF α γ) = ∑ j : Fin (d + 1), dcoeff j * ((Dr)^[j.val]) (UF α γ) := fun γ ↦
    hdcoeff_eq _ (by rw [hy_range, ht_span]; exact Submodule.subset_span ⟨γ, rfl⟩)
  have hB_eq : BF m α β / (m.factorial : Fr) =
      ∑ j : Fin (d + 1), dcoeff j * BF j.val α β := by
    have hcancel : ∀ g : Fin n → Fr,
        ∑ γ : Fin n, (∑ l : Fin n, g l * UF l γ) * UinvF γ β = g β := fun g ↦ by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hinner : ∀ l : Fin n, ∑ γ : Fin n, g l * UF l γ * UinvF γ β =
          g l * (UF * UinvF) l β := fun l ↦ by
        simp only [Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun γ _ ↦ mul_assoc _ _ _
      simp [hinner, hUF_mul, Matrix.one_apply]
    have hsum : ∑ γ : Fin n, hasseOp Dr m (UF α γ) * UinvF γ β =
        ∑ γ : Fin n, (∑ j : Fin (d + 1), dcoeff j * ((Dr)^[j.val]) (UF α γ)) * UinvF γ β :=
      Finset.sum_congr rfl fun γ _ ↦ by rw [hrow_eq γ]
    have hLHS : ∑ γ : Fin n, hasseOp Dr m (UF α γ) * UinvF γ β =
        BF m α β / (m.factorial : Fr) := by
      simpa only [hasseOp, hDr_UF m, Finset.sum_div, mul_div_right_comm] using
        hcancel (fun l ↦ BF m α l / (m.factorial : Fr))
    have hRHS : ∑ γ : Fin n,
          (∑ j : Fin (d + 1), dcoeff j * ((Dr)^[j.val]) (UF α γ)) * UinvF γ β =
        ∑ j : Fin (d + 1), dcoeff j * BF j.val α β := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simpa only [hDr_UF j.val, Finset.mul_sum, mul_assoc] using
        hcancel (fun l ↦ dcoeff j * BF j.val α l)
    rw [← hLHS, hsum, hRHS]
  have hLHS_ge : ‖((U.val α β : PowerSeries.OnOpenDisc.subring K 1) : K⟦X⟧).coeff m‖ ≤
      (vr (BF m α β / (m.factorial : Fr)) : ℝ) := by
    have hfac_eq := coeff_zero_iterMatrix_eq_factorial_mul B (U.val.map Subtype.val)
      hU0_coe hU_coe m α β
    simp only [Matrix.map_apply] at hfac_eq
    have hfac_ne : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hcoeff0 : ‖(iterMatrix B m α β).coeff 0‖ =
        ‖(m.factorial : K)‖ *
          ‖((U.val α β : PowerSeries.OnOpenDisc.subring K 1) : K⟦X⟧).coeff m‖ := by
      rw [← norm_mul, ← hfac_eq]
    have hle_norm : ‖(iterMatrix B m α β).coeff 0‖ ≤
        (TauCeti.PowerSeries.gaussValuation (R := K) hr0
          ⟨iterMatrix B m α β, hBr m α β⟩ : ℝ) :=
      norm_coeff_zero_le_gaussVal hr0 ⟨iterMatrix B m α β, hBr m α β⟩
    have hcast_fac : (m.factorial : Fr) =
        algebraMap Rr Fr ⟨PowerSeries.C (m.factorial : K),
          PowerSeries.isRestricted_C r (m.factorial : K)⟩ := by
      rw [← map_natCast (algebraMap Rr Fr)]
      congr 1
    have hvr_div : (vr (BF m α β / (m.factorial : Fr)) : ℝ) =
        (TauCeti.PowerSeries.gaussValuation (R := K) hr0
          ⟨iterMatrix B m α β, hBr m α β⟩ : ℝ) / ‖(m.factorial : K)‖ := by
      rw [val_div_eq, NNReal.coe_div, hcast_fac]
      change (vr (algebraMap Rr Fr ⟨iterMatrix B m α β, hBr m α β⟩) : ℝ) /
        (vr (algebraMap Rr Fr ⟨PowerSeries.C (m.factorial : K), _⟩) : ℝ) = _
      rw [fracVal_algebraMap, fracVal_algebraMap, TauCeti.PowerSeries.gaussValuation_C, coe_nnNorm]
    rw [hvr_div, le_div_iff₀ (norm_pos_iff.mpr hfac_ne), mul_comm, ← hcoeff0]
    exact hle_norm
  let Mnn : ℝ≥0 := ⟨M, le_trans zero_le_one hM⟩
  have hMnn : 1 ≤ Mnn := hM
  have hRHS_le : vr (∑ j : Fin (d + 1), dcoeff j * BF j.val α β) ≤
      Mnn ^ (n - 1) * ((m + 1 : ℕ) : ℝ≥0) ^ (n - 1) * Cr ^ m := by
    refine val_sum_le vr Finset.univ _ fun j _ ↦ ?_
    rw [map_mul]
    have hBF_le : vr (BF j.val α β) ≤ Mnn ^ j.val := by
      change vr (algebraMap Rr Fr ⟨iterMatrix B j.val α β, hBr j.val α β⟩) ≤ Mnn ^ j.val
      rw [fracVal_algebraMap, ← NNReal.coe_le_coe, NNReal.coe_pow]
      exact gaussVal_mk_le hr0 hr1 (pow_nonneg (le_trans zero_le_one hM) j.val)
        (norm_coeff_iterMatrix_le hM B hB j.val α β)
    have hBF_le' : vr (BF j.val α β) ≤ Mnn ^ (n - 1) :=
      le_trans hBF_le (pow_le_pow_right₀ hMnn (by omega))
    have hd_le' : vr (dcoeff j) ≤ ((m + 1 : ℕ) : ℝ≥0) ^ (n - 1) * Cr ^ m :=
      le_trans (hdcoeff_bound j) (mul_le_mul'
        (pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos m) hd_le) le_rfl)
    calc vr (dcoeff j) * vr (BF j.val α β)
        ≤ (((m + 1 : ℕ) : ℝ≥0) ^ (n - 1) * Cr ^ m) * Mnn ^ (n - 1) :=
          mul_le_mul' hd_le' hBF_le'
      _ = Mnn ^ (n - 1) * ((m + 1 : ℕ) : ℝ≥0) ^ (n - 1) * Cr ^ m := by ring
  calc ‖((U.val α β : PowerSeries.OnOpenDisc.subring K 1) : K⟦X⟧).coeff m‖
      ≤ (vr (BF m α β / (m.factorial : Fr)) : ℝ) := hLHS_ge
    _ = (vr (∑ j : Fin (d + 1), dcoeff j * BF j.val α β) : ℝ) := by rw [hB_eq]
    _ ≤ ((Mnn ^ (n - 1) * ((m + 1 : ℕ) : ℝ≥0) ^ (n - 1) * Cr ^ m : ℝ≥0) : ℝ) := by
        exact_mod_cast hRHS_le
    _ = M ^ (n - 1) * ((m + 1 : ℕ) : ℝ) ^ (n - 1) * (r⁻¹) ^ m := by
        simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast, hCr_coe]
        rfl

private noncomputable def invOneAddX (K : Type u) [CommRing K] : K⟦X⟧ :=
  PowerSeries.mk fun k ↦ (-1 : K) ^ k

private lemma invOneAddX_mul_one_add_X (K : Type u) [CommRing K] :
    invOneAddX K * (1 + PowerSeries.X) = 1 := by
  ext m
  cases m with
  | zero => simp [invOneAddX, mul_add]
  | succ m =>
    rw [mul_add, mul_one, mul_comm (invOneAddX K) PowerSeries.X, map_add,
      PowerSeries.coeff_succ_X_mul, invOneAddX, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      PowerSeries.coeff_one]
    simp [pow_succ]

private lemma norm_coeff_invOneAddX_mul_le [IsUltrametricDist K] {f : K⟦X⟧} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ m, ‖f.coeff m‖ ≤ M) (m : ℕ) :
    ‖(invOneAddX K * f).coeff m‖ ≤ M := by
  have hinv : ∀ k, ‖(invOneAddX K).coeff k‖ ≤ 1 := fun k ↦ by
    rw [invOneAddX, PowerSeries.coeff_mk, norm_pow, norm_neg, norm_one, one_pow]
  simpa [one_mul] using norm_coeff_mul_le zero_le_one hM hinv hf m

end MatrixSystem

/-- Dwork–Robba effective polynomial coefficient bound for invertible open-disc solutions of a
left-multiplication linear differential system `U' = B * U` with `U(0) = 1`. -/
theorem norm_coeff_le_of_deriv_eq_mul (p : ℕ) [Fact p.Prime] {K : Type u}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    {n : ℕ} {M : ℝ} (hM : 1 ≤ M)
    (B : Matrix (Fin n) (Fin n) K⟦X⟧)
    (hB : ∀ i j m, ‖(B i j).coeff m‖ ≤ M)
    (U : (Matrix (Fin n) (Fin n) (PowerSeries.OnOpenDisc.subring K 1))ˣ)
    (hU0 : (U.val.map fun g ↦ PowerSeries.constantCoeff (g : K⟦X⟧)) = 1)
    (hU : (U.val.map fun g ↦ PowerSeries.derivative (g : K⟦X⟧)) =
      B * (U.val.map Subtype.val)) :
    ∀ (i j : Fin n) (m : ℕ),
      ‖((U.val i j : PowerSeries.OnOpenDisc.subring K 1) : K⟦X⟧).coeff m‖ ≤
        M ^ (n - 1) * ((m + 1 : ℕ) : ℝ) ^ (n - 1) := by
  intro i j m
  let rseq : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)
  have hr_pos : ∀ k, 0 < rseq k := fun k ↦ by positivity
  have hr_lt : ∀ k, rseq k < 1 := fun k ↦ by
    dsimp [rseq]
    rw [div_lt_one (by positivity)]
    exact_mod_cast Nat.lt_succ_self (k + 1)
  have hbound : ∀ k, ‖((U.val i j : PowerSeries.OnOpenDisc.subring K 1) : K⟦X⟧).coeff m‖ ≤
      M ^ (n - 1) * ((m + 1 : ℕ) : ℝ) ^ (n - 1) * (rseq k)⁻¹ ^ m := fun k ↦
    norm_coeff_le_of_radius p hM B hB U hU0 hU (hr_pos k) (hr_lt k)
      (FractionRing (PowerSeries.IsRestricted.subring (R := K) (rseq k))) i j m
  have hlim_r : Filter.Tendsto rseq Filter.atTop (nhds 1) := by
    have h1 : rseq = fun k : ℕ ↦ (1 : ℝ) - (((k + 2 : ℕ) : ℝ))⁻¹ := funext fun k ↦ by
      dsimp [rseq]
      have hk : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hk]
      push_cast
      ring
    rw [h1]
    have h0 : Filter.Tendsto (fun k : ℕ ↦ (((k + 2 : ℕ) : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2))
    have hsub : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) - (((k + 2 : ℕ) : ℝ))⁻¹)
        Filter.atTop (nhds ((1 : ℝ) - 0)) := tendsto_const_nhds.sub h0
    rwa [sub_zero] at hsub
  have hlim : Filter.Tendsto
      (fun k ↦ M ^ (n - 1) * ((m + 1 : ℕ) : ℝ) ^ (n - 1) * (rseq k)⁻¹ ^ m)
      Filter.atTop (nhds (M ^ (n - 1) * ((m + 1 : ℕ) : ℝ) ^ (n - 1))) := by
    have hinv : Filter.Tendsto (fun k ↦ (rseq k)⁻¹ ^ m) Filter.atTop (nhds ((1 : ℝ)⁻¹ ^ m)) :=
      (hlim_r.inv₀ one_ne_zero).pow m
    rw [inv_one, one_pow] at hinv
    have hmul := hinv.const_mul (M ^ (n - 1) * ((m + 1 : ℕ) : ℝ) ^ (n - 1))
    rwa [mul_one] at hmul
  exact ge_of_tendsto' hlim hbound

/-- Dwork–Robba effective polynomial coefficient bound for invertible open-disc solutions of a
dual right-multiplication linear differential system `U' = -(U * B)` with `U(0) = 1`. -/
theorem norm_coeff_le_of_deriv_eq_neg_mul (p : ℕ) [Fact p.Prime] {K : Type u}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    {n : ℕ} {M : ℝ} (hM : 1 ≤ M)
    (B : Matrix (Fin n) (Fin n) K⟦X⟧)
    (hB : ∀ i j m, ‖(B i j).coeff m‖ ≤ M)
    (U : (Matrix (Fin n) (Fin n) (PowerSeries.OnOpenDisc.subring K 1))ˣ)
    (hU0 : (U.val.map fun g ↦ PowerSeries.constantCoeff (g : K⟦X⟧)) = 1)
    (hU : (U.val.map fun g ↦ PowerSeries.derivative (g : K⟦X⟧)) =
      -(U.val.map Subtype.val * B)) :
    ∀ (i j : Fin n) (m : ℕ),
      ‖((U.val i j : PowerSeries.OnOpenDisc.subring K 1) : K⟦X⟧).coeff m‖ ≤
        M ^ (n - 1) * ((m + 1 : ℕ) : ℝ) ^ (n - 1) := by
  let Ut : (Matrix (Fin n) (Fin n) (PowerSeries.OnOpenDisc.subring K 1))ˣ :=
    { val := U.val.transpose
      inv := U.inv.transpose
      val_inv := by rw [← Matrix.transpose_mul, U.inv_val, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, U.val_inv, Matrix.transpose_one] }
  have hBt : ∀ i j m, ‖((-B.transpose) i j).coeff m‖ ≤ M := fun i j m ↦ by
    simp only [Matrix.neg_apply, Matrix.transpose_apply, map_neg, norm_neg]
    exact hB j i m
  have hUt0 : (Ut.val.map fun g ↦ PowerSeries.constantCoeff (g : K⟦X⟧)) = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    have h := congr_fun (congr_fun hU0 j) i
    simpa [Ut, Matrix.one_apply, eq_comm] using h
  have hUt : (Ut.val.map fun g ↦ PowerSeries.derivative (g : K⟦X⟧)) =
      (-B.transpose) * (Ut.val.map Subtype.val) := by
    refine Matrix.ext fun i j ↦ ?_
    have h := congr_fun (congr_fun hU j) i
    simp only [Ut, Matrix.map_apply, Matrix.transpose_apply, Matrix.neg_apply,
      Matrix.mul_apply, neg_mul, Finset.sum_neg_distrib] at h ⊢
    rw [h]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  intro i j m
  exact norm_coeff_le_of_deriv_eq_mul p hM (-B.transpose) hBt Ut hUt0 hUt j i m

/-- Dwork–Robba effective polynomial coefficient bound for invertible open-disc solutions of a
shifted Euler linear differential system `(1 + X) * U' = B * U` with `U(0) = 1`. -/
theorem norm_coeff_le_of_shiftedEulerDeriv_eq_mul (p : ℕ) [Fact p.Prime] {K : Type u}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    {n : ℕ} {M : ℝ} (hM : 1 ≤ M)
    (B : Matrix (Fin n) (Fin n) K⟦X⟧)
    (hB : ∀ i j m, ‖(B i j).coeff m‖ ≤ M)
    (U : (Matrix (Fin n) (Fin n) (PowerSeries.OnOpenDisc.subring K 1))ˣ)
    (hU0 : (U.val.map fun g ↦ PowerSeries.constantCoeff (g : K⟦X⟧)) = 1)
    (hU : (U.val.map fun g ↦ (1 + PowerSeries.X) * PowerSeries.derivative (g : K⟦X⟧)) =
      B * (U.val.map Subtype.val)) :
    ∀ (i j : Fin n) (m : ℕ),
      ‖((U.val i j : PowerSeries.OnOpenDisc.subring K 1) : K⟦X⟧).coeff m‖ ≤
        M ^ (n - 1) * ((m + 1 : ℕ) : ℝ) ^ (n - 1) := by
  let B' : Matrix (Fin n) (Fin n) K⟦X⟧ := invOneAddX K • B
  have hB' : ∀ i j m, ‖(B' i j).coeff m‖ ≤ M := fun i j m ↦
    norm_coeff_invOneAddX_mul_le (le_trans zero_le_one hM) (hB i j) m
  have hU' : (U.val.map fun g ↦ PowerSeries.derivative (g : K⟦X⟧)) =
      B' * (U.val.map Subtype.val) := by
    refine Matrix.ext fun i j ↦ ?_
    have hij := congr_fun (congr_fun hU i) j
    have hmul := congr_arg (fun x ↦ invOneAddX K * x) hij
    simp only [Matrix.map_apply, Matrix.mul_apply, B', Matrix.smul_apply, smul_eq_mul] at hmul ⊢
    rw [← mul_assoc, invOneAddX_mul_one_add_X, one_mul, Finset.mul_sum] at hmul
    rw [hmul]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  exact norm_coeff_le_of_deriv_eq_mul p hM B' hB' U hU0 hU'

/-- Dwork–Robba effective polynomial coefficient bound for invertible open-disc solutions of a
dual shifted Euler linear differential system `(1 + X) * U' = -(U * B)` with `U(0) = 1`. -/
theorem norm_coeff_le_of_shiftedEulerDeriv_eq_neg_mul (p : ℕ) [Fact p.Prime] {K : Type u}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    {n : ℕ} {M : ℝ} (hM : 1 ≤ M)
    (B : Matrix (Fin n) (Fin n) K⟦X⟧)
    (hB : ∀ i j m, ‖(B i j).coeff m‖ ≤ M)
    (U : (Matrix (Fin n) (Fin n) (PowerSeries.OnOpenDisc.subring K 1))ˣ)
    (hU0 : (U.val.map fun g ↦ PowerSeries.constantCoeff (g : K⟦X⟧)) = 1)
    (hU : (U.val.map fun g ↦ (1 + PowerSeries.X) * PowerSeries.derivative (g : K⟦X⟧)) =
      -(U.val.map Subtype.val * B)) :
    ∀ (i j : Fin n) (m : ℕ),
      ‖((U.val i j : PowerSeries.OnOpenDisc.subring K 1) : K⟦X⟧).coeff m‖ ≤
        M ^ (n - 1) * ((m + 1 : ℕ) : ℝ) ^ (n - 1) := by
  let B' : Matrix (Fin n) (Fin n) K⟦X⟧ := invOneAddX K • B
  have hB' : ∀ i j m, ‖(B' i j).coeff m‖ ≤ M := fun i j m ↦
    norm_coeff_invOneAddX_mul_le (le_trans zero_le_one hM) (hB i j) m
  have hU' : (U.val.map fun g ↦ PowerSeries.derivative (g : K⟦X⟧)) =
      -(U.val.map Subtype.val * B') := by
    refine Matrix.ext fun i j ↦ ?_
    have hij := congr_fun (congr_fun hU i) j
    have hmul := congr_arg (fun x ↦ invOneAddX K * x) hij
    simp only [Matrix.map_apply, Matrix.neg_apply, Matrix.mul_apply, B',
      Matrix.smul_apply, smul_eq_mul] at hmul ⊢
    rw [← mul_assoc, invOneAddX_mul_one_add_X, one_mul, mul_neg, Finset.mul_sum] at hmul
    rw [hmul]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  exact norm_coeff_le_of_deriv_eq_neg_mul p hM B' hB' U hU0 hU'

end LaurentSeries.DworkRobba
