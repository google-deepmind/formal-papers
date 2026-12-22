module

public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicBox
public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicFeldman
public import TauCeti.NumberTheory.Height.House
public import TauCeti.NumberTheory.NumberField.SiegelsLemma

import TauCeti.FieldTheory.Minpoly.Primitive
import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.Height.MahlerMeasure

/-!
# Siegel Construction and Liouville Bound for Yu's Theorem

This module builds the algebraic auxiliary function `auxPsi`, its Siegel's lemma construction
`exists_siegel_coeffs`, and the $v$-adic Liouville upper bound `localOrder_auxPsi_mul_le`:

1. Multi-index set `multiIndexFinset m T` and exact cardinality `(T + m + 1).choose (m + 1)`.
2. Denominator-clearing house bounds `natDenominator_and_house_mul_le` and
   `exists_cleared_prod_zpow_house_le` for products `∏_j α_j^{q s x_j}` over a height box.
3. Auxiliary values `auxPsi`, Siegel's lemma construction `exists_siegel_coeffs` with explicit
   $L^1$ coefficient bound, and the $v$-adic Liouville upper bound `localOrder_auxPsi_mul_le`.
-/

public section

open IsDedekindDomain BigOperators
open scoped NumberField

namespace NumberField.YuPadic

/-! ### Multi-Index Counting and Algebraic House / Denominator Clearing -/

section AlgebraicHouseAndCount

/-- The finite set of multi-indices `(m₀, τ) ∈ ℕ × (Fin m → ℕ)` with `m₀ + ∑ τ_a ≤ T`. -/
def multiIndexFinset (m T : ℕ) : Finset (ℕ × (Fin m → ℕ)) :=
  ((Finset.range (T + 1)) ×ˢ
    (Fintype.piFinset fun _ : Fin m ↦ Finset.range (T + 1))).filter
      fun p ↦ p.1 + ∑ a : Fin m, p.2 a ≤ T

theorem mem_multiIndexFinset {m T : ℕ} {p : ℕ × (Fin m → ℕ)} :
    p ∈ multiIndexFinset m T ↔ p.1 + ∑ a : Fin m, p.2 a ≤ T := by
  simp only [multiIndexFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Fintype.mem_piFinset, and_iff_right_iff_imp]
  intro h
  refine ⟨by omega, fun a ↦ ?_⟩
  have hle : p.2 a ≤ ∑ b : Fin m, p.2 b :=
    Finset.single_le_sum (f := fun b ↦ p.2 b) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
  omega

private theorem sum_range_choose_add (k T : ℕ) :
    ∑ j ∈ Finset.range (T + 1), ((T - j) + k).choose k = (T + (k + 1)).choose (k + 1) := by
  have hconv : ∑ j ∈ Finset.range (T + 1), (T + 1 - 1 - j + k).choose k =
      ∑ j ∈ Finset.range (T + 1), (T - j + k).choose k := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show T + 1 - 1 - j = T - j by omega]
  rw [← hconv, Finset.sum_range_reflect (fun j ↦ (j + k).choose k) (T + 1)]
  clear hconv
  induction T with
  | zero => simp
  | succ T ihT =>
    rw [Finset.sum_range_succ, ihT,
      show T + 1 + (k + 1) = (T + (k + 1)) + 1 by omega,
      Nat.choose_succ_succ', show T + 1 + k = T + (k + 1) by omega]
    ring

private theorem card_tuple_sum_le (k T : ℕ) :
    ((Fintype.piFinset fun _ : Fin k ↦ Finset.range (T + 1)).filter
      fun f : Fin k → ℕ ↦ (∑ i : Fin k, f i) ≤ T).card = (T + k).choose k := by
  induction k generalizing T with
  | zero =>
    have h1 : (Fintype.piFinset fun _ : Fin 0 ↦ Finset.range (T + 1)).filter
        (fun f : Fin 0 → ℕ ↦ (∑ i : Fin 0, f i) ≤ T) = {Fin.elim0} := by
      ext f
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
      constructor
      · intro _; exact Subsingleton.elim _ _
      · rintro rfl; exact ⟨fun i ↦ i.elim0, by simp⟩
    rw [h1, Finset.card_singleton, add_zero, Nat.choose_zero_right]
  | succ k ih =>
    let S := (Fintype.piFinset fun _ : Fin (k + 1) ↦ Finset.range (T + 1)).filter
      fun f : Fin (k + 1) → ℕ ↦ (∑ i : Fin (k + 1), f i) ≤ T
    have hbij : S.card = ∑ j ∈ Finset.range (T + 1),
        ((Fintype.piFinset fun _ : Fin k ↦ Finset.range ((T - j) + 1)).filter
          fun g : Fin k → ℕ ↦ (∑ i : Fin k, g i) ≤ T - j).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun f _ ↦ (⟨f 0, fun i : Fin k ↦ f i.succ⟩ : Σ _ : ℕ, Fin k → ℕ))
        (fun f hf ↦ ?_) (fun f₁ _ f₂ _ h ↦ ?_) (fun p hp ↦ ?_)
      · simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
          Fin.sum_univ_succ] at hf
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨by omega, ⟨fun i ↦ ?_, by omega⟩⟩
        have hle : f i.succ ≤ ∑ j : Fin k, f j.succ :=
          Finset.single_le_sum (f := fun j : Fin k ↦ f j.succ) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i)
        omega
      · have h0 : f₁ 0 = f₂ 0 := congrArg Sigma.fst h
        have h1 : (fun i : Fin k ↦ f₁ i.succ) = (fun i : Fin k ↦ f₂ i.succ) :=
          eq_of_heq (Sigma.mk.inj_iff.mp h).2
        ext i
        refine Fin.cases h0 (fun j ↦ congrFun h1 j) i
      · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
          Fintype.mem_piFinset] at hp
        refine ⟨Fin.cons p.1 p.2, ?_, ?_⟩
        · simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
            Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
          refine ⟨fun i ↦ ?_, by omega⟩
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · simp only [Fin.cons_zero]; omega
          · simp only [Fin.cons_succ]
            have hj := hp.2.1 j
            omega
        · ext
          · simp
          · simp
    rw [hbij]
    calc ∑ j ∈ Finset.range (T + 1),
            ((Fintype.piFinset fun _ : Fin k ↦ Finset.range ((T - j) + 1)).filter
              fun g : Fin k → ℕ ↦ (∑ i : Fin k, g i) ≤ T - j).card
        = ∑ j ∈ Finset.range (T + 1), ((T - j) + k).choose k :=
          Finset.sum_congr rfl fun j _ ↦ ih (T - j)
      _ = (T + (k + 1)).choose (k + 1) := sum_range_choose_add k T

theorem card_multiIndexFinset (m T : ℕ) :
    (multiIndexFinset m T).card = (T + m + 1).choose (m + 1) := by
  have h := card_tuple_sum_le (m + 1) T
  rw [← add_assoc] at h
  rw [← h]
  refine Finset.card_bij (fun p _ ↦ Fin.cons p.1 p.2) (fun p hp ↦ ?_)
    (fun p₁ _ p₂ _ heq ↦ ?_) (fun f hf ↦ ?_)
  · rw [mem_multiIndexFinset] at hp
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ]
    refine ⟨fun i ↦ ?_, hp⟩
    refine Fin.cases ?_ (fun a ↦ ?_) i
    · simp only [Fin.cons_zero]; omega
    · simp only [Fin.cons_succ]
      have hle : p.2 a ≤ ∑ b : Fin m, p.2 b :=
        Finset.single_le_sum (f := fun b ↦ p.2 b) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
      omega
  · ext
    · simpa using congrFun heq 0
    · rename_i a
      simpa using congrFun heq a.succ
  · simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_succ] at hf
    refine ⟨(f 0, fun a ↦ f a.succ), mem_multiIndexFinset.mpr hf.2, ?_⟩
    ext i
    refine Fin.cases ?_ (fun a ↦ ?_) i <;> simp

variable {K : Type*} [Field K] [NumberField K]

/-- Both `Algebra.natDenominator x` and `house (natDenominator x * x)` are bounded by
`exp (d * absLogHeight₁ x)`. -/
theorem natDenominator_and_house_mul_le (x : K) :
    (Algebra.natDenominator x : ℝ) ≤
      Real.exp ((Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ x) ∧
    TauCeti.house ((Algebra.natDenominator x : K) * x) ≤
      Real.exp ((Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ x) := by
  have hx_alg : IsAlgebraic ℚ x := (IsIntegral.of_finite ℚ x).isAlgebraic
  have hdeg : (minpoly ℚ x).natDegree ≤ Module.finrank ℚ K := by
    have h1 : (minpoly ℚ x).natDegree = Module.finrank ℚ (IntermediateField.adjoin ℚ {x}) :=
      (IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ x)).symm
    rw [h1]
    exact Submodule.finrank_le (IntermediateField.adjoin ℚ {x}).toSubalgebra.toSubmodule
  have hM_le : TauCeti.mahlerMeasure x ≤
      Real.exp ((Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ x) := by
    rw [TauCeti.mahlerMeasure_eq_absMulHeight₁_pow]
    have hH1 : 1 ≤ NumberField.absMulHeight₁ x := NumberField.one_le_absMulHeight₁ x
    have hpow : NumberField.absMulHeight₁ x ^ (minpoly ℚ x).natDegree ≤
        NumberField.absMulHeight₁ x ^ Module.finrank ℚ K :=
      pow_le_pow_right₀ hH1 hdeg
    refine hpow.trans_eq ?_
    rw [NumberField.absLogHeight₁, Real.exp_natCast_mul,
      Real.exp_log (lt_of_lt_of_le zero_lt_one hH1)]
  have hden_le_a0 : (Algebra.natDenominator x : ℝ) ≤
      ((TauCeti.primitiveMinpoly x).leadingCoeff : ℝ) := by
    have hdvd := TauCeti.natDenominator_dvd_leadingCoeff_primitiveMinpoly hx_alg
    exact_mod_cast Int.le_of_dvd (TauCeti.leadingCoeff_primitiveMinpoly_pos x) hdvd
  have ha0_le_M : ((TauCeti.primitiveMinpoly x).leadingCoeff : ℝ) ≤ TauCeti.mahlerMeasure x :=
    TauCeti.leadingCoeff_le_mahlerMeasure x
  refine ⟨hden_le_a0.trans (ha0_le_M.trans hM_le), ?_⟩
  have hhouse_mul : TauCeti.house ((Algebra.natDenominator x : K) * x) ≤
      (Algebra.natDenominator x : ℝ) * TauCeti.house x := by
    have h1 := TauCeti.house_mul_le
      (IsIntegral.of_finite ℚ (Algebra.natDenominator x : K)).isAlgebraic hx_alg
    simpa [TauCeti.house_natCast] using h1
  have ha0_house : ((TauCeti.primitiveMinpoly x).leadingCoeff : ℝ) * TauCeti.house x ≤
      TauCeti.mahlerMeasure x := by
    have ha0_pos : (0 : ℝ) < (TauCeti.primitiveMinpoly x).leadingCoeff := by
      exact_mod_cast TauCeti.leadingCoeff_primitiveMinpoly_pos x
    rw [TauCeti.mahlerMeasure_eq_leadingCoeff_mul_prod]
    gcongr
    refine (TauCeti.house_le_iff
      (zero_le_one.trans (Polynomial.one_le_prod_max_one_norm_roots _))).mpr fun z hz ↦ ?_
    have hz' : z ∈ (minpoly ℚ x).aroots ℂ :=
      Polynomial.mem_aroots'.mpr (Polynomial.mem_rootSet'.mp hz)
    exact (le_max_right 1 ‖z‖).trans
      (Multiset.mem_le_prod_of_one_le (fun w : ℂ ↦ le_max_left 1 ‖w‖) hz')
  calc TauCeti.house ((Algebra.natDenominator x : K) * x)
      ≤ (Algebra.natDenominator x : ℝ) * TauCeti.house x := hhouse_mul
    _ ≤ ((TauCeti.primitiveMinpoly x).leadingCoeff : ℝ) * TauCeti.house x := by
          gcongr; exact TauCeti.house_nonneg x
    _ ≤ TauCeti.mahlerMeasure x := ha0_house
    _ ≤ Real.exp ((Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ x) := hM_le

private theorem house_mul_le_nf (x y : K) :
    TauCeti.house (x * y) ≤ TauCeti.house x * TauCeti.house y :=
  TauCeti.house_mul_le (IsIntegral.of_finite ℚ x).isAlgebraic (IsIntegral.of_finite ℚ y).isAlgebraic

/-- Uniform integer denominator clearing for `∏_j α_j^{q s x_j}` over the box `|h_j x_j| ≤ U`,
with house bounded by `exp (2 * d * q * s * n * U)`. -/
theorem exists_cleared_prod_zpow_house_le {n : ℕ}
    {α : Fin n → K} {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (hH : ∀ j, NumberField.absLogHeight₁ (α j) ≤ h j)
    (q s : ℕ) {U : ℝ} (hU : 0 ≤ U) :
    ∃ D : ℕ, D ≠ 0 ∧ ∀ x : Fin n → ℤ, (∀ j, |h j * (x j : ℝ)| ≤ U) →
      IsIntegral ℤ ((D : K) * ∏ j, α j ^ ((q * s : ℤ) * x j)) ∧
      TauCeti.house ((D : K) * ∏ j, α j ^ ((q * s : ℤ) * x j)) ≤
        Real.exp (2 * (Module.finrank ℚ K : ℝ) * (q : ℝ) * (s : ℝ) * (n : ℝ) * U) := by
  let a : Fin n → ℕ := fun j ↦ Algebra.natDenominator (α j)
  let a' : Fin n → ℕ := fun j ↦ Algebra.natDenominator (α j)⁻¹
  let X : Fin n → ℕ := fun j ↦ ⌊U / h j⌋₊
  have ha_ne : ∀ j, a j ≠ 0 := fun j ↦
    Algebra.natDenominator_ne_zero_of_isAlgebraic_rat (IsIntegral.of_finite ℚ (α j)).isAlgebraic
  have ha'_ne : ∀ j, a' j ≠ 0 := fun j ↦
    Algebra.natDenominator_ne_zero_of_isAlgebraic_rat (IsIntegral.of_finite ℚ (α j)⁻¹).isAlgebraic
  let D : ℕ := ∏ j : Fin n, (a j * a' j) ^ (q * s * X j)
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦
    pow_ne_zero _ (mul_ne_zero (ha_ne j) (ha'_ne j))
  refine ⟨D, hD_ne, fun x hx ↦ ?_⟩
  have hX_ge : ∀ j : Fin n, (x j).natAbs ≤ X j := fun j ↦ by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ (hh j)]
    have h1 := hx j
    rw [abs_mul, abs_of_pos (hh j), mul_comm] at h1
    have habs : ((x j).natAbs : ℝ) = |(x j : ℝ)| := by
      rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
    rwa [habs]
  have hXh : ∀ j : Fin n, (X j : ℝ) * h j ≤ U := fun j ↦ by
    have h1 : (X j : ℝ) ≤ U / h j := Nat.floor_le (div_nonneg hU (hh j).le)
    exact (le_div_iff₀ (hh j)).mp h1
  have hfac : ∀ j : Fin n,
      IsIntegral ℤ (((a j * a' j : ℕ) : K) ^ (q * s * X j) * α j ^ ((q * s : ℤ) * x j)) ∧
      TauCeti.house (((a j * a' j : ℕ) : K) ^ (q * s * X j) * α j ^ ((q * s : ℤ) * x j)) ≤
        Real.exp (2 * (Module.finrank ℚ K : ℝ) * (q : ℝ) * (s : ℝ) * U) := fun j ↦ by
    set d : ℕ := Module.finrank ℚ K
    have hbh := natDenominator_and_house_mul_le (α j)
    have hbh' := natDenominator_and_house_mul_le (α j)⁻¹
    rw [NumberField.absLogHeight₁_inv] at hbh'
    have hE_le : Real.exp ((d : ℝ) * NumberField.absLogHeight₁ (α j)) ≤
        Real.exp ((d : ℝ) * h j) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hH j)
      (Nat.cast_nonneg d))
    have ha_h : TauCeti.house (a j : K) ≤ Real.exp ((d : ℝ) * h j) := by
      rw [TauCeti.house_natCast]; exact hbh.1.trans hE_le
    have ha'_h : TauCeti.house (a' j : K) ≤ Real.exp ((d : ℝ) * h j) := by
      rw [TauCeti.house_natCast]; exact hbh'.1.trans hE_le
    have haα_h : TauCeti.house ((a j : K) * α j) ≤ Real.exp ((d : ℝ) * h j) :=
      hbh.2.trans hE_le
    have ha'α_h : TauCeti.house ((a' j : K) * (α j)⁻¹) ≤ Real.exp ((d : ℝ) * h j) :=
      hbh'.2.trans hE_le
    have hint_aα : IsIntegral ℤ ((a j : K) * α j) := by
      simpa [a, nsmul_eq_mul] using Algebra.isIntegral_natDenominator_smul (α j)
    have hint_a'α : IsIntegral ℤ ((a' j : K) * (α j)⁻¹) := by
      simpa [a', nsmul_eq_mul] using Algebra.isIntegral_natDenominator_smul (α j)⁻¹
    have hle_X : (x j).natAbs ≤ X j := hX_ge j
    have hle_qX : q * s * (x j).natAbs ≤ q * s * X j := Nat.mul_le_mul_left _ hle_X
    have hexp_bound : (Real.exp ((d : ℝ) * h j)) ^ (2 * (q * s * X j)) ≤
        Real.exp (2 * (d : ℝ) * (q : ℝ) * (s : ℝ) * U) := by
      rw [← Real.exp_natCast_mul]
      refine Real.exp_le_exp.mpr ?_
      push_cast
      have hXhj := hXh j
      have h1 : (0 : ℝ) ≤ 2 * (d : ℝ) * (q : ℝ) * (s : ℝ) := by positivity
      calc 2 * ((q : ℝ) * (s : ℝ) * (X j : ℝ)) * ((d : ℝ) * h j)
          = (2 * (d : ℝ) * (q : ℝ) * (s : ℝ)) * ((X j : ℝ) * h j) := by ring
        _ ≤ (2 * (d : ℝ) * (q : ℝ) * (s : ℝ)) * U := mul_le_mul_of_nonneg_left hXhj h1
    rcases Int.natAbs_eq (x j) with hpos | hneg
    · have heq : ((a j * a' j : ℕ) : K) ^ (q * s * X j) * α j ^ ((q * s : ℤ) * x j) =
          ((a j : K) * α j) ^ (q * s * (x j).natAbs) *
            ((a j : K) ^ (q * s * X j - q * s * (x j).natAbs) *
              (a' j : K) ^ (q * s * X j)) := by
        conv_lhs => rw [hpos]
        rw [show ((q * s : ℤ) * ((x j).natAbs : ℤ)) = ((q * s * (x j).natAbs : ℕ) : ℤ) by
              push_cast; ring,
          zpow_natCast, Nat.cast_mul, mul_pow, mul_pow]
        have hsplit : (a j : K) ^ (q * s * X j) =
            (a j : K) ^ (q * s * (x j).natAbs) *
              (a j : K) ^ (q * s * X j - q * s * (x j).natAbs) := by
          rw [← pow_add, Nat.add_sub_of_le hle_qX]
        rw [hsplit]; ring
      rw [heq]
      refine ⟨(hint_aα.pow _).mul
        (((isIntegral_natCast (a j)).pow _).mul ((isIntegral_natCast (a' j)).pow _)), ?_⟩
      calc TauCeti.house (((a j : K) * α j) ^ (q * s * (x j).natAbs) *
              ((a j : K) ^ (q * s * X j - q * s * (x j).natAbs) *
                (a' j : K) ^ (q * s * X j)))
          ≤ TauCeti.house (((a j : K) * α j) ^ (q * s * (x j).natAbs)) *
              TauCeti.house ((a j : K) ^ (q * s * X j - q * s * (x j).natAbs) *
                (a' j : K) ^ (q * s * X j)) := house_mul_le_nf _ _
        _ ≤ TauCeti.house (((a j : K) * α j) ^ (q * s * (x j).natAbs)) *
              (TauCeti.house ((a j : K) ^ (q * s * X j - q * s * (x j).natAbs)) *
                TauCeti.house ((a' j : K) ^ (q * s * X j))) :=
              mul_le_mul_of_nonneg_left (house_mul_le_nf _ _) (TauCeti.house_nonneg _)
        _ = TauCeti.house ((a j : K) * α j) ^ (q * s * (x j).natAbs) *
              (TauCeti.house (a j : K) ^ (q * s * X j - q * s * (x j).natAbs) *
                TauCeti.house (a' j : K) ^ (q * s * X j)) := by
              rw [TauCeti.house_pow, TauCeti.house_pow, TauCeti.house_pow]
        _ ≤ Real.exp ((d : ℝ) * h j) ^ (q * s * (x j).natAbs) *
              (Real.exp ((d : ℝ) * h j) ^ (q * s * X j - q * s * (x j).natAbs) *
                Real.exp ((d : ℝ) * h j) ^ (q * s * X j)) := by
              refine mul_le_mul (pow_le_pow_left₀ (TauCeti.house_nonneg _) haα_h _)
                (mul_le_mul (pow_le_pow_left₀ (TauCeti.house_nonneg _) ha_h _)
                  (pow_le_pow_left₀ (TauCeti.house_nonneg _) ha'_h _)
                  (pow_nonneg (TauCeti.house_nonneg _) _) (by positivity))
                (mul_nonneg (pow_nonneg (TauCeti.house_nonneg _) _)
                  (pow_nonneg (TauCeti.house_nonneg _) _)) (by positivity)
        _ = Real.exp ((d : ℝ) * h j) ^ (2 * (q * s * X j)) := by
              rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle_qX, ← pow_add, two_mul]
        _ ≤ Real.exp (2 * (d : ℝ) * (q : ℝ) * (s : ℝ) * U) := hexp_bound
    · have heq : ((a j * a' j : ℕ) : K) ^ (q * s * X j) * α j ^ ((q * s : ℤ) * x j) =
          ((a' j : K) * (α j)⁻¹) ^ (q * s * (x j).natAbs) *
            ((a' j : K) ^ (q * s * X j - q * s * (x j).natAbs) *
              (a j : K) ^ (q * s * X j)) := by
        conv_lhs => rw [hneg]
        rw [mul_neg, zpow_neg,
          show ((q * s : ℤ) * ((x j).natAbs : ℤ)) = ((q * s * (x j).natAbs : ℕ) : ℤ) by
            push_cast; ring,
          zpow_natCast, ← inv_pow, Nat.cast_mul, mul_pow, mul_pow]
        have hsplit : (a' j : K) ^ (q * s * X j) =
            (a' j : K) ^ (q * s * (x j).natAbs) *
              (a' j : K) ^ (q * s * X j - q * s * (x j).natAbs) := by
          rw [← pow_add, Nat.add_sub_of_le hle_qX]
        rw [hsplit]; ring
      rw [heq]
      refine ⟨(hint_a'α.pow _).mul
        (((isIntegral_natCast (a' j)).pow _).mul ((isIntegral_natCast (a j)).pow _)), ?_⟩
      calc TauCeti.house (((a' j : K) * (α j)⁻¹) ^ (q * s * (x j).natAbs) *
              ((a' j : K) ^ (q * s * X j - q * s * (x j).natAbs) *
                (a j : K) ^ (q * s * X j)))
          ≤ TauCeti.house (((a' j : K) * (α j)⁻¹) ^ (q * s * (x j).natAbs)) *
              TauCeti.house ((a' j : K) ^ (q * s * X j - q * s * (x j).natAbs) *
                (a j : K) ^ (q * s * X j)) := house_mul_le_nf _ _
        _ ≤ TauCeti.house (((a' j : K) * (α j)⁻¹) ^ (q * s * (x j).natAbs)) *
              (TauCeti.house ((a' j : K) ^ (q * s * X j - q * s * (x j).natAbs)) *
                TauCeti.house ((a j : K) ^ (q * s * X j))) :=
              mul_le_mul_of_nonneg_left (house_mul_le_nf _ _) (TauCeti.house_nonneg _)
        _ = TauCeti.house ((a' j : K) * (α j)⁻¹) ^ (q * s * (x j).natAbs) *
              (TauCeti.house (a' j : K) ^ (q * s * X j - q * s * (x j).natAbs) *
                TauCeti.house (a j : K) ^ (q * s * X j)) := by
              rw [TauCeti.house_pow, TauCeti.house_pow, TauCeti.house_pow]
        _ ≤ Real.exp ((d : ℝ) * h j) ^ (q * s * (x j).natAbs) *
              (Real.exp ((d : ℝ) * h j) ^ (q * s * X j - q * s * (x j).natAbs) *
                Real.exp ((d : ℝ) * h j) ^ (q * s * X j)) := by
              refine mul_le_mul (pow_le_pow_left₀ (TauCeti.house_nonneg _) ha'α_h _)
                (mul_le_mul (pow_le_pow_left₀ (TauCeti.house_nonneg _) ha'_h _)
                  (pow_le_pow_left₀ (TauCeti.house_nonneg _) ha_h _)
                  (pow_nonneg (TauCeti.house_nonneg _) _) (by positivity))
                (mul_nonneg (pow_nonneg (TauCeti.house_nonneg _) _)
                  (pow_nonneg (TauCeti.house_nonneg _) _)) (by positivity)
        _ = Real.exp ((d : ℝ) * h j) ^ (2 * (q * s * X j)) := by
              rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle_qX, ← pow_add, two_mul]
        _ ≤ Real.exp (2 * (d : ℝ) * (q : ℝ) * (s : ℝ) * U) := hexp_bound
  have hprod_eq : (D : K) * ∏ j, α j ^ ((q * s : ℤ) * x j) =
      ∏ j : Fin n, (((a j * a' j : ℕ) : K) ^ (q * s * X j) * α j ^ ((q * s : ℤ) * x j)) := by
    simp only [D, Nat.cast_prod, Nat.cast_pow, Finset.prod_mul_distrib]
  rw [hprod_eq]
  refine ⟨IsIntegral.prod _ fun j _ ↦ (hfac j).1, ?_⟩
  have hhouse_prod : ∀ t : Finset (Fin n),
      TauCeti.house (∏ j ∈ t, (((a j * a' j : ℕ) : K) ^ (q * s * X j) *
          α j ^ ((q * s : ℤ) * x j))) ≤
        ∏ j ∈ t, TauCeti.house (((a j * a' j : ℕ) : K) ^ (q * s * X j) *
          α j ^ ((q * s : ℤ) * x j)) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [TauCeti.house_one]
    | insert j t hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj]
      exact (house_mul_le_nf _ _).trans (mul_le_mul_of_nonneg_left ih (TauCeti.house_nonneg _))
  refine (hhouse_prod Finset.univ).trans ?_
  calc ∏ j : Fin n, TauCeti.house (((a j * a' j : ℕ) : K) ^ (q * s * X j) *
          α j ^ ((q * s : ℤ) * x j))
      ≤ ∏ _j : Fin n, Real.exp (2 * (Module.finrank ℚ K : ℝ) * (q : ℝ) * (s : ℝ) * U) :=
        Finset.prod_le_prod₀ (fun j _ ↦ TauCeti.house_nonneg _) (fun j _ ↦ (hfac j).2)
    _ = Real.exp (2 * (Module.finrank ℚ K : ℝ) * (q : ℝ) * (s : ℝ) * (n : ℝ) * U) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_natCast_mul]
        congr 1; ring

end AlgebraicHouseAndCount

/-! ### Auxiliary Function `auxPsi`, Siegel Construction, and Liouville Upper Bound -/

section SiegelAndLiouville

/-- The cleared-denominator auxiliary algebraic value `Ψ(p, s, m₀, τ) ∈ K`. -/
noncomputable def auxPsi {K : Type*} [Field K] {n m L₀ : ℕ}
    (kF q : ℕ) (α : Fin n → K) (w : Fin m → (Fin n → ℤ) → ℤ)
    (ΩFin : Finset (Fin n → ℤ)) (pCoeff : Fin L₀ × ΩFin → ℤ)
    (s m₀ : ℕ) (τ : Fin m → ℕ) : K :=
  ∑ idx : Fin L₀ × ΩFin,
    (pCoeff idx : K) * (feldmanShiftInt kF idx.1.val (s : ℤ) m₀ : K) *
      (∏ a : Fin m, (intChoose (w a idx.2.val) (τ a) : K)) *
      ∏ j : Fin n, α j ^ ((q * s : ℤ) * idx.2.val j)

theorem auxPsi_eq {K : Type*} [Field K] {n m L₀ : ℕ}
    (kF q : ℕ) (α : Fin n → K) (w : Fin m → (Fin n → ℤ) → ℤ)
    (ΩFin : Finset (Fin n → ℤ)) (pCoeff : Fin L₀ × ΩFin → ℤ)
    (s m₀ : ℕ) (τ : Fin m → ℕ) :
    auxPsi kF q α w ΩFin pCoeff s m₀ τ =
      ∑ idx : Fin L₀ × ΩFin,
        (pCoeff idx : K) * (feldmanShiftInt kF idx.1.val (s : ℤ) m₀ : K) *
          (∏ a : Fin m, (intChoose (w a idx.2.val) (τ a) : K)) *
          ∏ j : Fin n, α j ^ ((q * s : ℤ) * idx.2.val j) := by rfl

variable {K : Type*} [Field K] [NumberField K]

/-- Siegel construction of a nonzero integer table `pCoeff : Fin L₀ × ΩFin → ℤ` whose auxiliary
values `auxPsi` vanish for `s < S₀` and `m₀ + ∑ τ_a ≤ T₀`, with explicit `L¹` coefficient bound. -/
theorem exists_siegel_coeffs {n m L₀ kF q S₀ T₀ : ℕ}
    (hkF : 1 ≤ kF) (hS₀ : 1 ≤ S₀) (hT₀ : 1 ≤ T₀)
    {α : Fin n → K} {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (hH : ∀ j, NumberField.absLogHeight₁ (α j) ≤ h j)
    {U W : ℝ} (hU : 0 ≤ U) (hW : 0 ≤ W)
    (w : Fin m → (Fin n → ℤ) → ℤ) (ΩFin : Finset (Fin n → ℤ))
    (hΩ_box : ∀ x ∈ ΩFin, ∀ j, |h j * (x j : ℝ)| ≤ U)
    (hΩ_w : ∀ x ∈ ΩFin, ∀ a, |(w a x : ℝ)| ≤ W)
    (hN_pos : 1 ≤ L₀ * ΩFin.card)
    (hcount : 2 * Module.finrank ℚ K * (S₀ * (T₀ + m + 1).choose (m + 1)) ≤ L₀ * ΩFin.card) :
    let d := Module.finrank ℚ K
    let N := L₀ * ΩFin.card
    let A_siegel : ℝ :=
      (Nat.lcmUpto kF : ℝ) ^ T₀ *
        (Real.exp 1 * ((S₀ : ℝ) + (kF : ℝ)) / (kF : ℝ)) ^ (L₀ + kF) *
        (Real.exp 1 * (1 + (m : ℝ) * W / (T₀ : ℝ))) ^ T₀ *
        Real.exp (2 * (d : ℝ) * (q : ℝ) * (S₀ : ℝ) * (n : ℝ) * U)
    ∃ pCoeff : Fin L₀ × ΩFin → ℤ,
      pCoeff ≠ 0 ∧
      (∀ s < S₀, ∀ (m₀ : ℕ) (τ : Fin m → ℕ), m₀ + ∑ a : Fin m, τ a ≤ T₀ →
        auxPsi kF q α w ΩFin pCoeff s m₀ τ = 0) ∧
      (∑ idx : Fin L₀ × ΩFin, |(pCoeff idx : ℝ)|) ≤ 3 * (N : ℝ) ^ 2 * A_siegel := by
  classical
  set d := Module.finrank ℚ K
  set N := L₀ * ΩFin.card
  set A_siegel : ℝ :=
    (Nat.lcmUpto kF : ℝ) ^ T₀ *
      (Real.exp 1 * ((S₀ : ℝ) + (kF : ℝ)) / (kF : ℝ)) ^ (L₀ + kF) *
      (Real.exp 1 * (1 + (m : ℝ) * W / (T₀ : ℝ))) ^ T₀ *
      Real.exp (2 * (d : ℝ) * (q : ℝ) * (S₀ : ℝ) * (n : ℝ) * U)
  have hD_ex : ∀ s : Fin S₀, ∃ D : ℕ, D ≠ 0 ∧ ∀ x ∈ ΩFin,
      IsIntegral ℤ ((D : K) * ∏ j, α j ^ ((q * s.val : ℤ) * x j)) ∧
      TauCeti.house ((D : K) * ∏ j, α j ^ ((q * s.val : ℤ) * x j)) ≤
        Real.exp (2 * (d : ℝ) * (q : ℝ) * (s.val : ℝ) * (n : ℝ) * U) := fun s ↦ by
    obtain ⟨D, hD0, hD⟩ := exists_cleared_prod_zpow_house_le hh hH q s.val hU
    exact ⟨D, hD0, fun x hx ↦ hD x (hΩ_box x hx)⟩
  choose D hD_ne hD_prop using hD_ex
  let Row := Fin S₀ × multiIndexFinset m T₀
  let Col := Fin L₀ × ΩFin
  have hcard_row : Fintype.card Row = S₀ * (T₀ + m + 1).choose (m + 1) := by
    simp [Row, Fintype.card_prod, Fintype.card_coe, card_multiIndexFinset]
  have hcard_col : Fintype.card Col = N := by
    simp [Col, N, Fintype.card_prod, Fintype.card_coe]
  have hcard_lt : d * Fintype.card Row < Fintype.card Col := by
    rw [hcard_row, hcard_col]
    have hM_pos : 1 ≤ S₀ * (T₀ + m + 1).choose (m + 1) :=
      Nat.mul_pos hS₀ (Nat.choose_pos (by omega))
    have hd_pos : 1 ≤ d := Module.finrank_pos
    nlinarith
  let entryK : Row → Col → K := fun r c ↦
    (feldmanShiftInt kF c.1.val (r.1.val : ℤ) r.2.val.1 : K) *
      (∏ a : Fin m, (intChoose (w a c.2.val) (r.2.val.2 a) : K)) *
      ((D r.1 : K) * ∏ j : Fin n, α j ^ ((q * r.1.val : ℤ) * c.2.val j))
  have hentry_int : ∀ r c, IsIntegral ℤ (entryK r c) := fun r c ↦ by
    refine (((isIntegral_intCast _).mul (IsIntegral.prod _ fun _ _ ↦ isIntegral_intCast _)).mul
      (hD_prop r.1 c.2.val c.2.property).1)
  let mat : Matrix Row Col (𝓞 K) := fun r c ↦ ⟨entryK r c, hentry_int r c⟩
  have hA1 : 1 ≤ A_siegel := by
    have h1 : (1 : ℝ) ≤ (Nat.lcmUpto kF : ℝ) ^ T₀ :=
      one_le_pow₀ (by exact_mod_cast Nat.lcmUpto_pos kF)
    have h2 : (1 : ℝ) ≤ (Real.exp 1 * ((S₀ : ℝ) + (kF : ℝ)) / (kF : ℝ)) ^ (L₀ + kF) := by
      refine one_le_pow₀ ?_
      have hkF_pos : (0 : ℝ) < (kF : ℝ) := by exact_mod_cast hkF
      rw [le_div_iff₀ hkF_pos, one_mul]
      have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      nlinarith [Nat.cast_nonneg (α := ℝ) S₀]
    have h3 : (1 : ℝ) ≤ (Real.exp 1 * (1 + (m : ℝ) * W / (T₀ : ℝ))) ^ T₀ := by
      refine one_le_pow₀ ?_
      have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have hpos : (0 : ℝ) ≤ (m : ℝ) * W / (T₀ : ℝ) := by positivity
      nlinarith
    have h4 : (1 : ℝ) ≤ Real.exp (2 * (d : ℝ) * (q : ℝ) * (S₀ : ℝ) * (n : ℝ) * U) :=
      Real.one_le_exp (by positivity)
    dsimp only [A_siegel]
    nlinarith [mul_nonneg (zero_le_one.trans h1) (zero_le_one.trans h2),
      mul_le_mul h1 h2 zero_le_one (zero_le_one.trans h1),
      mul_le_mul h3 h4 zero_le_one (zero_le_one.trans h3)]
  have hmat_house : ∀ r c, NumberField.house ((mat r c : 𝓞 K) : K) ≤ A_siegel := by
    intro r c
    change NumberField.house (entryK r c) ≤ A_siegel
    rw [← TauCeti.house_eq_numberField_house]
    have hm₀_le : r.2.val.1 ≤ T₀ := by
      have hm := mem_multiIndexFinset.mp r.2.property; omega
    have hτ_le : (∑ a : Fin m, r.2.val.2 a) ≤ T₀ := by
      have hm := mem_multiIndexFinset.mp r.2.property; omega
    have hs_le : (r.1.val : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast r.1.isLt.le
    have hprod_int : (∏ a : Fin m, (intChoose (w a c.2.val) (r.2.val.2 a) : K)) =
        ((∏ a : Fin m, intChoose (w a c.2.val) (r.2.val.2 a) : ℤ) : K) := by
      simp
    have hH1 : TauCeti.house (feldmanShiftInt kF c.1.val (r.1.val : ℤ) r.2.val.1 : K) ≤
        (Nat.lcmUpto kF : ℝ) ^ T₀ *
          (Real.exp 1 * ((S₀ : ℝ) + (kF : ℝ)) / (kF : ℝ)) ^ (L₀ + kF) := by
      rw [TauCeti.house_intCast]
      refine (abs_feldmanShiftInt_le hkF c.1.isLt r.1.val r.2.val.1).trans ?_
      have hd1 : (1 : ℝ) ≤ (Nat.lcmUpto kF : ℝ) := by
        exact_mod_cast Nat.lcmUpto_pos kF
      gcongr
    have hH2 : TauCeti.house (∏ a : Fin m, (intChoose (w a c.2.val) (r.2.val.2 a) : K)) ≤
        (Real.exp 1 * (1 + (m : ℝ) * W / (T₀ : ℝ))) ^ T₀ := by
      rw [hprod_int, TauCeti.house_intCast, Int.cast_prod, Finset.abs_prod]
      exact prod_abs_intChoose_le hT₀ hW (hΩ_w c.2.val c.2.property) hτ_le
    have hH3 : TauCeti.house ((D r.1 : K) * ∏ j : Fin n, α j ^ ((q * r.1.val : ℤ) * c.2.val j)) ≤
        Real.exp (2 * (d : ℝ) * (q : ℝ) * (S₀ : ℝ) * (n : ℝ) * U) :=
      (hD_prop r.1 c.2.val c.2.property).2.trans (Real.exp_le_exp.mpr (by gcongr))
    have hhmul : TauCeti.house (entryK r c) ≤
        TauCeti.house (feldmanShiftInt kF c.1.val (r.1.val : ℤ) r.2.val.1 : K) *
          TauCeti.house (∏ a : Fin m, (intChoose (w a c.2.val) (r.2.val.2 a) : K)) *
          TauCeti.house ((D r.1 : K) * ∏ j : Fin n, α j ^ ((q * r.1.val : ℤ) * c.2.val j)) := by
      dsimp only [entryK]
      exact (house_mul_le_nf _ _).trans
        (mul_le_mul_of_nonneg_right (house_mul_le_nf _ _) (TauCeti.house_nonneg _))
    refine hhmul.trans ?_
    dsimp only [A_siegel]
    calc TauCeti.house (feldmanShiftInt kF c.1.val (r.1.val : ℤ) r.2.val.1 : K) *
            TauCeti.house (∏ a : Fin m, (intChoose (w a c.2.val) (r.2.val.2 a) : K)) *
            TauCeti.house ((D r.1 : K) * ∏ j : Fin n, α j ^ ((q * r.1.val : ℤ) * c.2.val j))
        ≤ ((Nat.lcmUpto kF : ℝ) ^ T₀ *
              (Real.exp 1 * ((S₀ : ℝ) + (kF : ℝ)) / (kF : ℝ)) ^ (L₀ + kF)) *
            (Real.exp 1 * (1 + (m : ℝ) * W / (T₀ : ℝ))) ^ T₀ *
            Real.exp (2 * (d : ℝ) * (q : ℝ) * (S₀ : ℝ) * (n : ℝ) * U) := by
            gcongr <;> exact TauCeti.house_nonneg _
      _ = _ := by ring
  obtain ⟨pCoeff, hp_ne, hp_sol, hp_abs⟩ :=
    NumberField.exists_ne_zero_int_vec_abs_le_of_house_le mat hA1 hcard_lt hmat_house
  refine ⟨pCoeff, hp_ne, ?_, ?_⟩
  · intro s hs m₀ τ hsum
    let r : Row := (⟨s, hs⟩, ⟨(m₀, τ), mem_multiIndexFinset.mpr hsum⟩)
    have hrow := NumberField.sum_mul_intCast_eq_zero_of_mulVec_eq_zero hp_sol r
    have hD0 : (D ⟨s, hs⟩ : K) ≠ 0 := Nat.cast_ne_zero.mpr (hD_ne ⟨s, hs⟩)
    have hpull : ∑ c : Col, ((mat r c : 𝓞 K) : K) * (pCoeff c : K) =
        (D ⟨s, hs⟩ : K) * auxPsi kF q α w ΩFin pCoeff s m₀ τ := by
      rw [auxPsi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      change entryK r c * (pCoeff c : K) = _
      dsimp only [entryK, r]
      ring
    rw [hpull] at hrow
    exact (mul_eq_zero.mp hrow).resolve_left hD0
  · have hexp_le1 : ((d * Fintype.card Row : ℝ) /
        ((N : ℝ) - (d * Fintype.card Row : ℝ))) ≤ 1 := by
      have hsub_pos : (0 : ℝ) < (N : ℝ) - (d * Fintype.card Row : ℝ) := by
        have : ((d * Fintype.card Row : ℕ) : ℝ) < (N : ℝ) := by
          rw [← hcard_col]; exact_mod_cast hcard_lt
        push_cast at this; linarith
      rw [div_le_one hsub_pos]
      have hc2 : ((2 * d * Fintype.card Row : ℕ) : ℝ) ≤ (N : ℝ) := by
        rw [hcard_row]; exact_mod_cast hcount
      push_cast at hc2; linarith
    have hbase1 : 1 ≤ 3 * (N : ℝ) * A_siegel := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
      nlinarith
    have hcoeff_le : ∀ idx : Col, |(pCoeff idx : ℝ)| ≤ 3 * (N : ℝ) * A_siegel := fun idx ↦ by
      have h1 := hp_abs idx
      rw [hcard_col] at h1
      refine h1.trans ?_
      have h2 := Real.rpow_le_rpow_of_exponent_le hbase1 hexp_le1
      simpa only [Real.rpow_one, d] using h2
    calc ∑ idx : Col, |(pCoeff idx : ℝ)|
        ≤ ∑ _idx : Col, (3 * (N : ℝ) * A_siegel) := Finset.sum_le_sum fun idx _ ↦ hcoeff_le idx
      _ = 3 * (N : ℝ) ^ 2 * A_siegel := by
          rw [Finset.sum_const, Finset.card_univ, hcard_col, nsmul_eq_mul]; ring

/-- $v$-Adic Liouville upper bound on any nonzero auxiliary value `auxPsi`. -/
theorem localOrder_auxPsi_mul_le {n m L₀ kF q T₀ : ℕ}
    (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)})
    (hkF : 1 ≤ kF) (hT₀ : 1 ≤ T₀)
    {α : Fin n → K} {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (hH : ∀ j, NumberField.absLogHeight₁ (α j) ≤ h j)
    {U W : ℝ} (hU : 0 ≤ U) (hW : 0 ≤ W)
    (w : Fin m → (Fin n → ℤ) → ℤ) (ΩFin : Finset (Fin n → ℤ))
    (hΩ_box : ∀ x ∈ ΩFin, ∀ j, |h j * (x j : ℝ)| ≤ U)
    (hΩ_w : ∀ x ∈ ΩFin, ∀ a, |(w a x : ℝ)| ≤ W)
    {pCoeff : Fin L₀ × ΩFin → ℤ} {s S_hi m₀ : ℕ} {τ : Fin m → ℕ}
    (hs : s ≤ S_hi) (hsum : m₀ + ∑ a : Fin m, τ a ≤ T₀)
    (hne : auxPsi kF q α w ΩFin pCoeff s m₀ τ ≠ 0) :
    (localOrder v (auxPsi kF q α w ΩFin pCoeff s m₀ τ) : ℝ) *
        ((v.asIdeal.inertiaDeg ℤ : ℝ) * Real.log (p : ℝ)) ≤
      (Module.finrank ℚ K : ℝ) *
        (Real.log (∑ idx : Fin L₀ × ΩFin, |(pCoeff idx : ℝ)|) +
          (T₀ : ℝ) * Real.log (Nat.lcmUpto kF : ℝ) +
          ((L₀ + kF : ℕ) : ℝ) *
            Real.log (Real.exp 1 * ((S_hi : ℝ) + (kF : ℝ)) / (kF : ℝ)) +
          (T₀ : ℝ) * Real.log (Real.exp 1 * (1 + (m : ℝ) * W / (T₀ : ℝ))) +
          2 * (q : ℝ) * (S_hi : ℝ) * (n : ℝ) * U) := by
  classical
  let z : Fin n ⊕ Fin n → K := Sum.elim α (fun j ↦ (α j)⁻¹)
  let X : Fin n → ℕ := fun j ↦ ⌊U / h j⌋₊
  have hX_ge : ∀ x ∈ ΩFin, ∀ j : Fin n, (x j).natAbs ≤ X j := fun x hx j ↦ by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ (hh j)]
    have h1 := hΩ_box x hx j
    rw [abs_mul, abs_of_pos (hh j), mul_comm] at h1
    have habs : ((x j).natAbs : ℝ) = |(x j : ℝ)| := by
      rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
    rwa [habs]
  let expFun : (Fin n → ℤ) → (Fin n ⊕ Fin n → ℕ) := fun x ↦
    Sum.elim (fun j ↦ if 0 ≤ x j then q * s * (x j).natAbs else 0)
      (fun j ↦ if 0 ≤ x j then 0 else q * s * (x j).natAbs)
  let expVec : (Fin n → ℤ) → (Fin n ⊕ Fin n →₀ ℕ) := fun x ↦
    Finsupp.equivFunOnFinite.symm (expFun x)
  have hexpVec : ∀ x i, expVec x i = expFun x i := fun x i ↦
    congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (expFun x)) i
  let coeffInt : Fin L₀ × ΩFin → ℤ := fun idx ↦
    pCoeff idx * feldmanShiftInt kF idx.1.val (s : ℤ) m₀ *
      ∏ a : Fin m, intChoose (w a idx.2.val) (τ a)
  let P : MvPolynomial (Fin n ⊕ Fin n) ℤ :=
    ∑ idx : Fin L₀ × ΩFin, MvPolynomial.monomial (expVec idx.2.val) (coeffInt idx)
  have haeval : MvPolynomial.aeval z P = auxPsi kF q α w ΩFin pCoeff s m₀ τ := by
    simp only [P, auxPsi, map_sum, MvPolynomial.aeval_monomial, coeffInt]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp only [eq_intCast, Int.cast_mul, Int.cast_prod]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [hexpVec, expFun, z, Sum.elim_inl, Sum.elim_inr]
    rcases Int.natAbs_eq (idx.2.val j) with hpos | hneg
    · have h0 : 0 ≤ idx.2.val j := by omega
      simp only [h0, ↓reduceIte, pow_zero, mul_one]
      conv_rhs => rw [hpos]
      rw [show ((q * s : ℤ) * ((idx.2.val j).natAbs : ℤ)) =
            ((q * s * (idx.2.val j).natAbs : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    · by_cases hz0 : idx.2.val j = 0
      · simp [hz0]
      · have h0 : ¬ (0 ≤ idx.2.val j) := by omega
        simp only [h0, ↓reduceIte, pow_zero, one_mul]
        conv_rhs => rw [hneg]
        rw [mul_neg, zpow_neg,
          show ((q * s : ℤ) * ((idx.2.val j).natAbs : ℤ)) =
            ((q * s * (idx.2.val j).natAbs : ℕ) : ℤ) by push_cast; ring,
          zpow_natCast, inv_pow]
  let L : Fin n ⊕ Fin n → ℕ := Sum.elim (fun j ↦ q * S_hi * X j) (fun j ↦ q * S_hi * X j)
  have hdeg : ∀ i : Fin n ⊕ Fin n, P.degreeOf i ≤ L i := by
    intro i
    rw [MvPolynomial.degreeOf_le_iff]
    intro u hu
    have hmem := MvPolynomial.support_sum hu
    rw [Finset.mem_biUnion] at hmem
    obtain ⟨idx, _, hidx⟩ := hmem
    have hu_eq : u = expVec idx.2.val :=
      Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hidx)
    rw [hu_eq, hexpVec]
    have hle_X := hX_ge idx.2.val idx.2.property
    cases i with
    | inl j =>
      simp only [expFun, L, Sum.elim_inl]
      split_ifs
      · exact Nat.mul_le_mul (Nat.mul_le_mul_left q hs) (hle_X j)
      · exact Nat.zero_le _
    | inr j =>
      simp only [expFun, L, Sum.elim_inr]
      split_ifs
      · exact Nat.zero_le _
      · exact Nat.mul_le_mul (Nat.mul_le_mul_left q hs) (hle_X j)
  have hLio := localOrder_aeval_mul_le v hp hv hdeg z
  rw [haeval] at hLio
  have hsumL : ∑ i : Fin n ⊕ Fin n, (L i : ℝ) * NumberField.absLogHeight₁ (z i) ≤
      2 * (q : ℝ) * (S_hi : ℝ) * (n : ℝ) * U := by
    rw [Fintype.sum_sum_type]
    simp only [L, z, Sum.elim_inl, Sum.elim_inr, NumberField.absLogHeight₁_inv]
    rw [← two_mul]
    have hhalf : ∑ j : Fin n, ((q * S_hi * X j : ℕ) : ℝ) * NumberField.absLogHeight₁ (α j) ≤
        (q : ℝ) * (S_hi : ℝ) * (n : ℝ) * U := by
      calc ∑ j : Fin n, ((q * S_hi * X j : ℕ) : ℝ) * NumberField.absLogHeight₁ (α j)
          ≤ ∑ j : Fin n, ((q : ℝ) * (S_hi : ℝ)) * U := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            push_cast
            have hXh : (X j : ℝ) * h j ≤ U :=
              (le_div_iff₀ (hh j)).mp (Nat.floor_le (div_nonneg hU (hh j).le))
            calc (q : ℝ) * (S_hi : ℝ) * (X j : ℝ) * NumberField.absLogHeight₁ (α j)
                ≤ (q : ℝ) * (S_hi : ℝ) * (X j : ℝ) * h j := by gcongr; exact hH j
              _ = ((q : ℝ) * (S_hi : ℝ)) * ((X j : ℝ) * h j) := by ring
              _ ≤ ((q : ℝ) * (S_hi : ℝ)) * U := by gcongr
        _ = (q : ℝ) * (S_hi : ℝ) * (n : ℝ) * U := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    linarith
  have hP_ne : P ≠ 0 := fun h0 ↦ hne (by rw [← haeval, h0, map_zero])
  have hP_pos : 0 < ∑ u ∈ P.support, |(P.coeff u : ℝ)| := by
    obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.mpr hP_ne
    refine lt_of_lt_of_le (abs_pos.mpr (Int.cast_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hu)))
      (Finset.single_le_sum (f := fun u ↦ |(P.coeff u : ℝ)|) (fun _ _ ↦ abs_nonneg _) hu)
  have hcoeff_sum_le : ∑ u ∈ P.support, |(P.coeff u : ℝ)| ≤
      ∑ idx : Fin L₀ × ΩFin, |(coeffInt idx : ℝ)| := by
    have h1 : ∀ u, |(P.coeff u : ℝ)| ≤
        ∑ idx : Fin L₀ × ΩFin, (if u = expVec idx.2.val then |(coeffInt idx : ℝ)| else 0) := by
      intro u
      simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Int.cast_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun idx _ ↦ ?_)
      split_ifs <;> simp
    calc ∑ u ∈ P.support, |(P.coeff u : ℝ)|
        ≤ ∑ u ∈ P.support, ∑ idx : Fin L₀ × ΩFin,
            (if u = expVec idx.2.val then |(coeffInt idx : ℝ)| else 0) :=
          Finset.sum_le_sum fun u _ ↦ h1 u
      _ = ∑ idx : Fin L₀ × ΩFin, ∑ u ∈ P.support,
            (if u = expVec idx.2.val then |(coeffInt idx : ℝ)| else 0) := Finset.sum_comm
      _ ≤ ∑ idx : Fin L₀ × ΩFin, |(coeffInt idx : ℝ)| := by
          refine Finset.sum_le_sum fun idx _ ↦ ?_
          rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · exact abs_nonneg _
  set B1 : ℝ := (Nat.lcmUpto kF : ℝ) ^ T₀
  set B2 : ℝ := (Real.exp 1 * ((S_hi : ℝ) + (kF : ℝ)) / (kF : ℝ)) ^ (L₀ + kF)
  set B3 : ℝ := (Real.exp 1 * (1 + (m : ℝ) * W / (T₀ : ℝ))) ^ T₀
  have hB1_pos : 0 < B1 := pow_pos (Nat.cast_pos.mpr (Nat.lcmUpto_pos kF)) T₀
  have hB2_pos : 0 < B2 := by
    have : (0 : ℝ) < (kF : ℝ) := by exact_mod_cast hkF
    positivity
  have hB3_pos : 0 < B3 := by
    have : (0 : ℝ) < (T₀ : ℝ) := by exact_mod_cast hT₀
    positivity
  have hterm_le : ∀ idx : Fin L₀ × ΩFin,
      |(coeffInt idx : ℝ)| ≤ |(pCoeff idx : ℝ)| * (B1 * B2 * B3) := fun idx ↦ by
    simp only [coeffInt, Int.cast_mul, Int.cast_prod, abs_mul, Finset.abs_prod]
    have hF1 : |(feldmanShiftInt kF idx.1.val (s : ℤ) m₀ : ℝ)| ≤ B1 * B2 := by
      refine (abs_feldmanShiftInt_le hkF idx.1.isLt s m₀).trans ?_
      have hd1 : (1 : ℝ) ≤ (Nat.lcmUpto kF : ℝ) := by
        exact_mod_cast Nat.lcmUpto_pos kF
      have hm₀_le : m₀ ≤ T₀ := by omega
      have hsR : (s : ℝ) ≤ (S_hi : ℝ) := by exact_mod_cast hs
      dsimp only [B1, B2]
      gcongr
    have hF2 : ∏ a : Fin m, |(intChoose (w a idx.2.val) (τ a) : ℝ)| ≤ B3 :=
      prod_abs_intChoose_le hT₀ hW (hΩ_w idx.2.val idx.2.property) (by omega)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hF1 hF2 (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity))
      (abs_nonneg _)
  have hsum_bound : ∑ u ∈ P.support, |(P.coeff u : ℝ)| ≤
      (∑ idx : Fin L₀ × ΩFin, |(pCoeff idx : ℝ)|) * (B1 * B2 * B3) := by
    refine hcoeff_sum_le.trans ?_
    calc ∑ idx : Fin L₀ × ΩFin, |(coeffInt idx : ℝ)|
        ≤ ∑ idx : Fin L₀ × ΩFin, |(pCoeff idx : ℝ)| * (B1 * B2 * B3) :=
          Finset.sum_le_sum fun idx _ ↦ hterm_le idx
      _ = (∑ idx : Fin L₀ × ΩFin, |(pCoeff idx : ℝ)|) * (B1 * B2 * B3) := by
          rw [← Finset.sum_mul]
  have hp_sum_pos : 0 < ∑ idx : Fin L₀ × ΩFin, |(pCoeff idx : ℝ)| := by
    by_contra hle
    push Not at hle
    have h0 : ∑ idx : Fin L₀ × ΩFin, |(pCoeff idx : ℝ)| = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    rw [h0, zero_mul] at hsum_bound
    linarith
  have hlog_le : Real.log (∑ u ∈ P.support, |(P.coeff u : ℝ)|) ≤
      Real.log (∑ idx : Fin L₀ × ΩFin, |(pCoeff idx : ℝ)|) +
        (T₀ : ℝ) * Real.log (Nat.lcmUpto kF : ℝ) +
        ((L₀ + kF : ℕ) : ℝ) * Real.log (Real.exp 1 * ((S_hi : ℝ) + (kF : ℝ)) / (kF : ℝ)) +
        (T₀ : ℝ) * Real.log (Real.exp 1 * (1 + (m : ℝ) * W / (T₀ : ℝ))) := by
    calc Real.log (∑ u ∈ P.support, |(P.coeff u : ℝ)|)
        ≤ Real.log ((∑ idx : Fin L₀ × ΩFin, |(pCoeff idx : ℝ)|) * (B1 * B2 * B3)) :=
          Real.log_le_log hP_pos hsum_bound
      _ = Real.log (∑ idx : Fin L₀ × ΩFin, |(pCoeff idx : ℝ)|) +
            Real.log B1 + Real.log B2 + Real.log B3 := by
          rw [Real.log_mul hp_sum_pos.ne' (by positivity),
            Real.log_mul (by positivity) hB3_pos.ne', Real.log_mul hB1_pos.ne' hB2_pos.ne']
          ring
      _ = _ := by
          dsimp only [B1, B2, B3]
          rw [Real.log_pow, Real.log_pow, Real.log_pow]
  refine hLio.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  linarith

end SiegelAndLiouville

end NumberField.YuPadic
