module

public import Mathlib.RingTheory.MvPowerSeries.Expand
public import TauCeti.RingTheory.MvPowerSeries.NonZeroDivisors
public import TauCeti.RingTheory.MvPowerSeries.Rename

import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Multivariate Formal $q$-Pochhammer and MacMahon Series over `FormalSeriesField`

This module develops the formal multivariate $q$-Pochhammer and MacMahon generating series in
`FormalSeriesField σ := FractionRing (MvPowerSeries σ ℚ)`, avoiding topological completeness
requirements by constructing infinite tail products via degreewise coefficient stabilization.

## Main declarations

- `MvPowerSeries.FormalSeriesField`: the fraction field of multivariate formal power series
  `MvPowerSeries σ ℚ` over `ℚ`.
- `MvPowerSeries.IsFormalQPair`: formal convergence-pair predicate for `(a, q)` in
  `FormalSeriesField σ`.
- `MvPowerSeries.isFormalQPair_zero`, `MvPowerSeries.isFormalQPair_one`,
  `MvPowerSeries.isFormalQPair_neg`, `MvPowerSeries.isFormalQPair_mul`,
  `MvPowerSeries.isFormalQPair_mul_zpow`, `MvPowerSeries.isFormalQPair_algebraMap`,
  `MvPowerSeries.isFormalQPair_inv_of_mul_eq`, `MvPowerSeries.isFormalQPair_inv_of_dvd_q_pow`.
- `MvPowerSeries.qPochhammerTail`, `MvPowerSeries.macMahonTail`: coefficientwise-stabilizing
  infinite tail products in `MvPowerSeries σ ℚ`.
- `MvPowerSeries.qPochhammerInf`, `MvPowerSeries.macMahon`, `MvPowerSeries.macMahonTilde`.
- `MvPowerSeries.qPochhammerInf_eq_one_sub_mul_shift`,
  `MvPowerSeries.macMahon_eq_shift_inv_mul_qPochhammerInf`, `MvPowerSeries.macMahon_shift_nat`,
  `MvPowerSeries.macMahon_shift_int`, `MvPowerSeries.macMahonTilde_inv`,
  `MvPowerSeries.macMahonTilde_div_q_mul_inv`.
- `MvPowerSeries.renameFormalSeriesField`, `MvPowerSeries.renameFormalSeriesFieldEquiv`,
  `MvPowerSeries.doubleExpRingHom`, `MvPowerSeries.doubleExpFieldHom`.
- `MvPowerSeries.exists_qPochhammerInf_unit_witness`, `MvPowerSeries.qPochhammerInf_one_eq_zero`,
  `MvPowerSeries.macMahon_one_ne_zero`: positive non-vacuity and negative sharpness witnesses.

## Formalization Notes

None.

## References

* Yijie Lin, *On the 1-leg Donaldson-Thomas $\mathbb{Z}_2\times\mathbb{Z}_2$-vertex*,
  arXiv:2512.24196 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MvPowerSeries

open Finsupp

/-! ### Fraction field of multivariate formal power series and formal q-pairs -/

section FieldAndPair

/-- The fraction field of multivariate formal power series over $\mathbb{Q}$ in variables indexed
by `σ`. -/
abbrev FormalSeriesField (σ : Type*) : Type _ :=
  FractionRing (MvPowerSeries σ ℚ)

theorem charZero_formalSeriesField (σ : Type*) : CharZero (FormalSeriesField σ) :=
  ⟨fun _ _ h ↦ CharZero.cast_injective <|
    (algebraMap ℚ (FormalSeriesField σ)).injective (by simpa using h)⟩

theorem algebraMap_injective_formalSeriesField (σ : Type*) :
    Function.Injective (algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ)) :=
  IsFractionRing.injective (MvPowerSeries σ ℚ) (FormalSeriesField σ)

/-- A pair `(a, q)` in `FormalSeriesField σ` is a **formal $q$-pair** when `q` comes from a
power series `q₀` with zero constant coefficient and some `q ^ N₀` clears the denominator of `a`
into `MvPowerSeries σ ℚ`. -/
def IsFormalQPair {σ : Type*} (a q : FormalSeriesField σ) : Prop :=
  ∃ q₀ : MvPowerSeries σ ℚ, constantCoeff q₀ = 0 ∧
    algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) q₀ = q ∧
    ∃ N₀ : ℕ, ∃ w₀ : MvPowerSeries σ ℚ,
      algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) w₀ = a * q ^ N₀

/-- Defining characterization of `IsFormalQPair`. -/
theorem isFormalQPair_def {σ : Type*} (a q : FormalSeriesField σ) :
    IsFormalQPair a q ↔
      ∃ q₀ : MvPowerSeries σ ℚ, constantCoeff q₀ = 0 ∧
        algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) q₀ = q ∧
        ∃ N₀ : ℕ, ∃ w₀ : MvPowerSeries σ ℚ,
          algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) w₀ = a * q ^ N₀ :=
  Iff.rfl

/-- If `q` comes from a power series with zero constant term, then `(0, q)` is a formal
$q$-pair. -/
theorem isFormalQPair_zero {σ : Type*} {q₀ : MvPowerSeries σ ℚ} (hq₀ : constantCoeff q₀ = 0) :
    IsFormalQPair (0 : FormalSeriesField σ)
      (algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) q₀) :=
  ⟨q₀, hq₀, rfl, 0, 0, by simp⟩

/-- If `q` comes from a power series with zero constant term, then `(1, q)` is a formal
$q$-pair. -/
theorem isFormalQPair_one {σ : Type*} {q₀ : MvPowerSeries σ ℚ} (hq₀ : constantCoeff q₀ = 0) :
    IsFormalQPair (1 : FormalSeriesField σ)
      (algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) q₀) :=
  ⟨q₀, hq₀, rfl, 0, 1, by simp⟩

/-- Formal $q$-pairs are closed under negation in the first argument. -/
theorem isFormalQPair_neg {σ : Type*} {a q : FormalSeriesField σ} (h : IsFormalQPair a q) :
    IsFormalQPair (-a) q := by
  rcases h with ⟨q₀, hq₀, rfl, N₀, w₀, hw₀⟩
  exact ⟨q₀, hq₀, rfl, N₀, -w₀, by rw [map_neg, hw₀, neg_mul]⟩

/-- Formal $q$-pairs are closed under multiplication in the first argument for fixed `q`. -/
theorem isFormalQPair_mul {σ : Type*} {a b q : FormalSeriesField σ}
    (ha : IsFormalQPair a q) (hb : IsFormalQPair b q) : IsFormalQPair (a * b) q := by
  rcases ha with ⟨q₀, hq₀, rfl, Na, wa, hwa⟩
  rcases hb with ⟨q₁, _, _, Nb, wb, hwb⟩
  refine ⟨q₀, hq₀, rfl, Na + Nb, wa * wb, ?_⟩
  rw [map_mul, hwa, hwb, pow_add]
  ring

/-- Formal $q$-pairs are closed under multiplication by arbitrary integer powers `q ^ l`. -/
theorem isFormalQPair_mul_zpow {σ : Type*} {a q : FormalSeriesField σ}
    (h : IsFormalQPair a q) (l : ℤ) : IsFormalQPair (a * q ^ l) q := by
  rcases h with ⟨q₀, hq₀, hq, N₀, w₀, hw₀⟩
  rcases eq_or_ne q 0 with rfl | hq_ne
  · refine ⟨q₀, hq₀, hq, N₀ + 1, 0, ?_⟩
    cases l <;> simp [pow_add]
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, 0 ≤ l + (k : ℤ) := ⟨l.natAbs, by omega⟩
    refine ⟨q₀, hq₀, hq, N₀ + k, w₀ * q₀ ^ (l + (k : ℤ)).toNat, ?_⟩
    have hl : l + (k : ℤ) = ((l + (k : ℤ)).toNat : ℤ) := (Int.toNat_of_nonneg hk).symm
    rw [map_mul, map_pow, hw₀, hq]
    calc
      (a * q ^ N₀) * q ^ (l + (k : ℤ)).toNat
        = (a * q ^ N₀) * q ^ ((l + (k : ℤ)).toNat : ℤ) := by rw [zpow_natCast]
      _ = (a * q ^ N₀) * q ^ (l + (k : ℤ)) := by rw [← hl]
      _ = (a * q ^ N₀) * (q ^ l * q ^ (k : ℤ)) := by rw [zpow_add₀ hq_ne]
      _ = (a * q ^ l) * (q ^ N₀ * q ^ k) := by rw [zpow_natCast]; ring
      _ = (a * q ^ l) * q ^ (N₀ + k) := by rw [pow_add]

/-- Any integral power series `f` forms a formal $q$-pair with any `q₀` having zero constant
coefficient. -/
theorem isFormalQPair_algebraMap {σ : Type*} (f : MvPowerSeries σ ℚ) {q₀ : MvPowerSeries σ ℚ}
    (hq₀ : constantCoeff q₀ = 0) :
    IsFormalQPair (algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) f)
      (algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) q₀) :=
  ⟨q₀, hq₀, rfl, 0, f, by simp⟩

/-- If `a * b = q` with `a ≠ 0` and `b` integral, then `(a⁻¹, q)` is a formal $q$-pair. -/
theorem isFormalQPair_inv_of_mul_eq {σ : Type*} {a b : FormalSeriesField σ}
    {q₀ : MvPowerSeries σ ℚ} (hq₀ : constantCoeff q₀ = 0) (ha : a ≠ 0)
    (hb : b ∈ Set.range (algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ)))
    (hab : a * b = algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) q₀) :
    IsFormalQPair a⁻¹ (algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) q₀) := by
  rcases hb with ⟨w₀, rfl⟩
  refine ⟨q₀, hq₀, rfl, 1, w₀, ?_⟩
  rw [pow_one, ← hab, inv_mul_cancel_left₀ ha]

/-- If `a * b = q ^ k` with `a ≠ 0` and `b` integral, then `(a⁻¹, q)` is a formal $q$-pair. -/
theorem isFormalQPair_inv_of_dvd_q_pow {σ : Type*} {a b : FormalSeriesField σ}
    {q₀ : MvPowerSeries σ ℚ} (hq₀ : constantCoeff q₀ = 0) (ha : a ≠ 0) (k : ℕ)
    (hb : b ∈ Set.range (algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ)))
    (hab : a * b = (algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) q₀) ^ k) :
    IsFormalQPair a⁻¹ (algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) q₀) := by
  rcases hb with ⟨w₀, rfl⟩
  refine ⟨q₀, hq₀, rfl, k, w₀, ?_⟩
  rw [← hab, inv_mul_cancel_left₀ ha]

end FieldAndPair

/-! ### Coefficientwise-stabilizing infinite tail products in `MvPowerSeries σ ℚ` -/

section TailProducts

private theorem degree_lt_order_of_lt {σ : Type*} (w₀ q₀ : MvPowerSeries σ ℚ)
    (hq₀ : constantCoeff q₀ = 0) (d : σ →₀ ℕ) {n : ℕ} (hn : d.degree < n) :
    (d.degree : ℕ∞) < (w₀ * q₀ ^ n).order := by
  have hord : (n : ℕ∞) ≤ (w₀ * q₀ ^ n).order := by
    refine le_trans ?_ le_order_mul
    exact le_trans (le_order_pow_of_constantCoeff_eq_zero n hq₀) le_add_self
  exact lt_of_lt_of_le (Nat.cast_lt.mpr hn) hord

private theorem coeff_mul_prod_one_sub_pow_eq {σ : Type*} (w₀ q₀ : MvPowerSeries σ ℚ)
    (hq₀ : constantCoeff q₀ = 0) (d : σ →₀ ℕ) (f : MvPowerSeries σ ℚ) (e : ℕ → ℕ)
    {M₁ M₂ : ℕ} (hM₁ : d.degree < M₁) (hM : M₁ ≤ M₂) :
    coeff d (f * ∏ m ∈ Finset.range M₁, (1 - w₀ * q₀ ^ (m + 1)) ^ e m) =
      coeff d (f * ∏ m ∈ Finset.range M₂, (1 - w₀ * q₀ ^ (m + 1)) ^ e m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
  clear hM
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, ← add_assoc, Finset.prod_range_succ, ← mul_assoc]
    have hpow : (d.degree : ℕ∞) < (w₀ * q₀ ^ (M₁ + k + 1)).order :=
      degree_lt_order_of_lt w₀ q₀ hq₀ d (by omega)
    set G := f * ∏ m ∈ Finset.range (M₁ + k), (1 - w₀ * q₀ ^ (m + 1)) ^ e m
    clear ih
    induction e (M₁ + k) generalizing G with
    | zero => simp
    | succ r ihr =>
      rw [pow_succ, ← mul_assoc, ihr]
      exact (coeff_mul_left_one_sub_of_lt_order d hpow).symm

/-- The degreewise-stabilized infinite $q$-Pochhammer tail product
$\prod_{m \ge 1} (1 - w_0 q_0^m)$ in `MvPowerSeries σ ℚ`, convergent coefficientwise whenever
`constantCoeff q₀ = 0`. -/
noncomputable def qPochhammerTail {σ : Type*} (w₀ q₀ : MvPowerSeries σ ℚ) : MvPowerSeries σ ℚ :=
  fun d ↦ coeff d (∏ m ∈ Finset.range (d.degree + 1), (1 - w₀ * q₀ ^ (m + 1)))

/-- Explicit coefficient formula for `qPochhammerTail`. -/
theorem coeff_qPochhammerTail_def {σ : Type*} (w₀ q₀ : MvPowerSeries σ ℚ) (d : σ →₀ ℕ) :
    coeff d (qPochhammerTail w₀ q₀) =
      coeff d (∏ m ∈ Finset.range (d.degree + 1), (1 - w₀ * q₀ ^ (m + 1))) :=
  rfl

/-- Coefficientwise stabilization of `qPochhammerTail` for any cutoff `M > d.degree`. -/
theorem coeff_qPochhammerTail_eq_prod {σ : Type*} {w₀ q₀ : MvPowerSeries σ ℚ}
    (hq₀ : constantCoeff q₀ = 0) {d : σ →₀ ℕ} {M : ℕ} (hM : d.degree < M) :
    coeff d (qPochhammerTail w₀ q₀) =
      coeff d (∏ m ∈ Finset.range M, (1 - w₀ * q₀ ^ (m + 1))) := by
  rw [coeff_qPochhammerTail_def]
  have h1 := coeff_mul_prod_one_sub_pow_eq w₀ q₀ hq₀ d 1 (fun _ ↦ 1) (Nat.lt_succ_self d.degree) hM
  simpa using h1

/-- Constant coefficient of `qPochhammerTail` is `1`. -/
@[simp, grind =]
theorem constantCoeff_qPochhammerTail {σ : Type*} (w₀ q₀ : MvPowerSeries σ ℚ)
    (hq₀ : constantCoeff q₀ = 0) :
    constantCoeff (qPochhammerTail w₀ q₀) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_qPochhammerTail_def]
  simp only [map_zero, zero_add, Finset.prod_range_one, pow_one]
  rw [coeff_zero_eq_constantCoeff, map_sub, map_one, map_mul, hq₀, mul_zero, sub_zero]

/-- `qPochhammerTail` is always a unit in `MvPowerSeries σ ℚ` when `constantCoeff q₀ = 0`. -/
theorem isUnit_qPochhammerTail {σ : Type*} (w₀ q₀ : MvPowerSeries σ ℚ)
    (hq₀ : constantCoeff q₀ = 0) : IsUnit (qPochhammerTail w₀ q₀) :=
  isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_qPochhammerTail w₀ q₀ hq₀]; exact isUnit_one)

/-- `qPochhammerTail` is nonzero when `constantCoeff q₀ = 0`. -/
theorem qPochhammerTail_ne_zero {σ : Type*} (w₀ q₀ : MvPowerSeries σ ℚ)
    (hq₀ : constantCoeff q₀ = 0) : qPochhammerTail w₀ q₀ ≠ 0 :=
  (isUnit_qPochhammerTail w₀ q₀ hq₀).ne_zero

/-- One-step shift recurrence for `qPochhammerTail`:
`qPochhammerTail w₀ q₀ = (1 - w₀ * q₀) * qPochhammerTail (w₀ * q₀) q₀`. -/
theorem qPochhammerTail_eq_one_sub_mul {σ : Type*} (w₀ q₀ : MvPowerSeries σ ℚ)
    (hq₀ : constantCoeff q₀ = 0) :
    qPochhammerTail w₀ q₀ = (1 - w₀ * q₀) * qPochhammerTail (w₀ * q₀) q₀ := by
  ext d
  set M := d.degree + 1
  have hlhs : coeff d (qPochhammerTail w₀ q₀) =
      coeff d (∏ m ∈ Finset.range (M + 1), (1 - w₀ * q₀ ^ (m + 1))) :=
    coeff_qPochhammerTail_eq_prod hq₀ (by omega)
  have hprod : ∏ m ∈ Finset.range (M + 1), (1 - w₀ * q₀ ^ (m + 1)) =
      (1 - w₀ * q₀) * ∏ m ∈ Finset.range M, (1 - (w₀ * q₀) * q₀ ^ (m + 1)) := by
    rw [Finset.prod_range_succ', zero_add, pow_one, mul_comm _ (1 - w₀ * q₀)]
    congr 1
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [mul_assoc, ← pow_succ']
  have hrhs : coeff d ((1 - w₀ * q₀) * qPochhammerTail (w₀ * q₀) q₀) =
      coeff d ((1 - w₀ * q₀) * ∏ m ∈ Finset.range M, (1 - (w₀ * q₀) * q₀ ^ (m + 1))) := by
    classical
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp2 : p.2.degree < M := by
      rw [Finset.mem_antidiagonal] at hp
      have hle : p.2.degree ≤ d.degree := by rw [← hp, map_add]; exact Nat.le_add_left _ _
      omega
    rw [coeff_qPochhammerTail_eq_prod hq₀ hp2]
  rw [hlhs, hrhs, hprod]

/-- Multi-step shift factorization for `qPochhammerTail`. -/
theorem qPochhammerTail_eq_prod_mul_shift {σ : Type*} (w₀ q₀ : MvPowerSeries σ ℚ)
    (hq₀ : constantCoeff q₀ = 0) (r : ℕ) :
    qPochhammerTail w₀ q₀ =
      (∏ j ∈ Finset.range r, (1 - w₀ * q₀ ^ (j + 1))) * qPochhammerTail (w₀ * q₀ ^ r) q₀ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [ih, Finset.prod_range_succ, mul_assoc]
    congr 1
    rw [qPochhammerTail_eq_one_sub_mul (w₀ * q₀ ^ r) q₀ hq₀, mul_assoc w₀ (q₀ ^ r) q₀,
      ← pow_succ]

/-- The degreewise-stabilized MacMahon denominator tail product
$\prod_{m \ge 0} (1 - w_0 q_0^{m + 1})^{N_0 + m + 1}$ in `MvPowerSeries σ ℚ`. -/
noncomputable def macMahonTail {σ : Type*} (w₀ q₀ : MvPowerSeries σ ℚ) (N₀ : ℕ) :
    MvPowerSeries σ ℚ :=
  fun d ↦ coeff d (∏ m ∈ Finset.range (d.degree + 1), (1 - w₀ * q₀ ^ (m + 1)) ^ (N₀ + m + 1))

/-- Explicit coefficient formula for `macMahonTail`. -/
theorem coeff_macMahonTail_def {σ : Type*} (w₀ q₀ : MvPowerSeries σ ℚ) (N₀ : ℕ) (d : σ →₀ ℕ) :
    coeff d (macMahonTail w₀ q₀ N₀) =
      coeff d (∏ m ∈ Finset.range (d.degree + 1), (1 - w₀ * q₀ ^ (m + 1)) ^ (N₀ + m + 1)) :=
  rfl

/-- Coefficientwise stabilization of `macMahonTail` for any cutoff `M > d.degree`. -/
theorem coeff_macMahonTail_eq_prod {σ : Type*} {w₀ q₀ : MvPowerSeries σ ℚ}
    (hq₀ : constantCoeff q₀ = 0) (N₀ : ℕ) {d : σ →₀ ℕ} {M : ℕ} (hM : d.degree < M) :
    coeff d (macMahonTail w₀ q₀ N₀) =
      coeff d (∏ m ∈ Finset.range M, (1 - w₀ * q₀ ^ (m + 1)) ^ (N₀ + m + 1)) := by
  rw [coeff_macMahonTail_def]
  have h1 := coeff_mul_prod_one_sub_pow_eq w₀ q₀ hq₀ d 1 (fun m ↦ N₀ + m + 1)
    (Nat.lt_succ_self d.degree) hM
  simpa using h1

/-- Constant coefficient of `macMahonTail` is `1`. -/
@[simp, grind =]
theorem constantCoeff_macMahonTail {σ : Type*} (w₀ q₀ : MvPowerSeries σ ℚ)
    (hq₀ : constantCoeff q₀ = 0) (N₀ : ℕ) :
    constantCoeff (macMahonTail w₀ q₀ N₀) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_macMahonTail_def]
  simp only [map_zero, zero_add, Finset.prod_range_one, pow_one]
  rw [coeff_zero_eq_constantCoeff, map_pow, map_sub, map_one, map_mul, hq₀, mul_zero, sub_zero,
    one_pow]

/-- `macMahonTail` is always a unit in `MvPowerSeries σ ℚ` when `constantCoeff q₀ = 0`. -/
theorem isUnit_macMahonTail {σ : Type*} (w₀ q₀ : MvPowerSeries σ ℚ)
    (hq₀ : constantCoeff q₀ = 0) (N₀ : ℕ) : IsUnit (macMahonTail w₀ q₀ N₀) :=
  isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_macMahonTail w₀ q₀ hq₀ N₀]; exact isUnit_one)

/-- `macMahonTail` is nonzero when `constantCoeff q₀ = 0`. -/
theorem macMahonTail_ne_zero {σ : Type*} (w₀ q₀ : MvPowerSeries σ ℚ)
    (hq₀ : constantCoeff q₀ = 0) (N₀ : ℕ) : macMahonTail w₀ q₀ N₀ ≠ 0 :=
  (isUnit_macMahonTail w₀ q₀ hq₀ N₀).ne_zero

/-- One-step shift recurrence for `macMahonTail`:
`macMahonTail w₀ q₀ N₀ = (1 - w₀ * q₀) ^ (N₀ + 1) * macMahonTail (w₀ * q₀) q₀ (N₀ + 1)`. -/
theorem macMahonTail_eq_one_sub_pow_mul {σ : Type*} (w₀ q₀ : MvPowerSeries σ ℚ)
    (hq₀ : constantCoeff q₀ = 0) (N₀ : ℕ) :
    macMahonTail w₀ q₀ N₀ = (1 - w₀ * q₀) ^ (N₀ + 1) * macMahonTail (w₀ * q₀) q₀ (N₀ + 1) := by
  ext d
  set M := d.degree + 1
  have hlhs : coeff d (macMahonTail w₀ q₀ N₀) =
      coeff d (∏ m ∈ Finset.range (M + 1), (1 - w₀ * q₀ ^ (m + 1)) ^ (N₀ + m + 1)) :=
    coeff_macMahonTail_eq_prod hq₀ N₀ (by omega)
  have hprod : ∏ m ∈ Finset.range (M + 1), (1 - w₀ * q₀ ^ (m + 1)) ^ (N₀ + m + 1) =
      (1 - w₀ * q₀) ^ (N₀ + 1) *
        ∏ m ∈ Finset.range M, (1 - (w₀ * q₀) * q₀ ^ (m + 1)) ^ (N₀ + 1 + m + 1) := by
    rw [Finset.prod_range_succ']
    simp only [pow_one, zero_add, mul_comm _ ((1 - w₀ * q₀) ^ (N₀ + 1))]
    congr 1; refine Finset.prod_congr rfl fun m _ ↦ ?_; rw [mul_assoc, ← pow_succ']; ring_nf
  have hrhs : coeff d ((1 - w₀ * q₀) ^ (N₀ + 1) * macMahonTail (w₀ * q₀) q₀ (N₀ + 1)) =
      coeff d ((1 - w₀ * q₀) ^ (N₀ + 1) *
        ∏ m ∈ Finset.range M, (1 - (w₀ * q₀) * q₀ ^ (m + 1)) ^ (N₀ + 1 + m + 1)) := by
    classical
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp2 : p.2.degree < M := by
      rw [Finset.mem_antidiagonal] at hp
      have hle : p.2.degree ≤ d.degree := by rw [← hp, map_add]; exact Nat.le_add_left _ _
      omega
    rw [coeff_macMahonTail_eq_prod hq₀ (N₀ + 1) hp2]
  rw [hlhs, hrhs, hprod]

/-- Level-shift relation between `macMahonTail` and `qPochhammerTail`:
`macMahonTail w₀ q₀ (N₀ + 1) = qPochhammerTail w₀ q₀ * macMahonTail w₀ q₀ N₀`. -/
theorem macMahonTail_succ {σ : Type*} (w₀ q₀ : MvPowerSeries σ ℚ)
    (hq₀ : constantCoeff q₀ = 0) (N₀ : ℕ) :
    macMahonTail w₀ q₀ (N₀ + 1) = qPochhammerTail w₀ q₀ * macMahonTail w₀ q₀ N₀ := by
  ext d; set M := d.degree + 1
  have hlhs : coeff d (macMahonTail w₀ q₀ (N₀ + 1)) =
      coeff d (∏ m ∈ Finset.range M, (1 - w₀ * q₀ ^ (m + 1)) ^ (N₀ + 1 + m + 1)) :=
    coeff_macMahonTail_eq_prod hq₀ (N₀ + 1) (by omega)
  have hprod : ∏ m ∈ Finset.range M, (1 - w₀ * q₀ ^ (m + 1)) ^ (N₀ + 1 + m + 1) =
      (∏ m ∈ Finset.range M, (1 - w₀ * q₀ ^ (m + 1))) *
        ∏ m ∈ Finset.range M, (1 - w₀ * q₀ ^ (m + 1)) ^ (N₀ + m + 1) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [show N₀ + 1 + m + 1 = 1 + (N₀ + m + 1) by omega, pow_add, pow_one]
  have hrhs : coeff d (qPochhammerTail w₀ q₀ * macMahonTail w₀ q₀ N₀) =
      coeff d ((∏ m ∈ Finset.range M, (1 - w₀ * q₀ ^ (m + 1))) *
        ∏ m ∈ Finset.range M, (1 - w₀ * q₀ ^ (m + 1)) ^ (N₀ + m + 1)) := by
    classical
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    have hp1 : p.1.degree < M := by
      have hle : p.1.degree ≤ d.degree := by rw [← hp, map_add]; exact Nat.le_add_right _ _
      omega
    have hp2 : p.2.degree < M := by
      have hle : p.2.degree ≤ d.degree := by rw [← hp, map_add]; exact Nat.le_add_left _ _
      omega
    rw [coeff_qPochhammerTail_eq_prod hq₀ hp1, coeff_macMahonTail_eq_prod hq₀ N₀ hp2]
  rw [hlhs, hrhs, hprod]

/-- Multi-step shift recurrence for `macMahonTail`. -/
theorem macMahonTail_eq_prod_mul_shift {σ : Type*} (w₀ q₀ : MvPowerSeries σ ℚ)
    (hq₀ : constantCoeff q₀ = 0) (N₀ r : ℕ) :
    macMahonTail w₀ q₀ N₀ =
      (∏ j ∈ Finset.range r, (1 - w₀ * q₀ ^ (j + 1)) ^ (N₀ + j + 1)) *
        macMahonTail (w₀ * q₀ ^ r) q₀ (N₀ + r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [ih, Finset.prod_range_succ, mul_assoc]; congr 1
    rw [macMahonTail_eq_one_sub_pow_mul (w₀ * q₀ ^ r) q₀ hq₀ (N₀ + r),
      mul_assoc w₀ (q₀ ^ r) q₀, ← pow_succ, show N₀ + r + 1 = N₀ + (r + 1) by omega]

end TailProducts

/-! ### Lifted $q$-Pochhammer, MacMahon, and compound ratios in `FormalSeriesField σ` -/

section LiftedSeries

private lemma qPochhammerInf_witness_eq_of_le {σ : Type*} {a q : FormalSeriesField σ}
    {q₀ : MvPowerSeries σ ℚ} (hq₀ : constantCoeff q₀ = 0) (hq : algebraMap _ _ q₀ = q)
    {N₀ N₁ : ℕ} (hN : N₀ ≤ N₁) {w₀ w₁ : MvPowerSeries σ ℚ}
    (hw₀ : algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) w₀ = a * q ^ N₀)
    (hw₁ : algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) w₁ = a * q ^ N₁) :
    (∏ k ∈ Finset.range (N₀ + 1), (1 - a * q ^ k)) *
        algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) (qPochhammerTail w₀ q₀) =
      (∏ k ∈ Finset.range (N₁ + 1), (1 - a * q ^ k)) *
        algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) (qPochhammerTail w₁ q₀) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hN
  have hw₁_eq : w₁ = w₀ * q₀ ^ r := by
    apply algebraMap_injective_formalSeriesField σ
    rw [map_mul, map_pow, hw₀, hw₁, hq, pow_add]; ring
  rw [hw₁_eq, qPochhammerTail_eq_prod_mul_shift w₀ q₀ hq₀ r, map_mul, map_prod]
  have hpref : (∏ k ∈ Finset.range (N₀ + r + 1), (1 - a * q ^ k)) =
      (∏ k ∈ Finset.range (N₀ + 1), (1 - a * q ^ k)) *
        ∏ j ∈ Finset.range r, (1 - algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) w₀ *
          algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) q₀ ^ (j + 1)) := by
    rw [show N₀ + r + 1 = (N₀ + 1) + r by omega, Finset.prod_range_add]
    congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hw₀, hq, mul_assoc, ← pow_add, show N₀ + (j + 1) = N₀ + 1 + j by omega]
  have hmap_prod : (∏ j ∈ Finset.range r,
        algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) (1 - w₀ * q₀ ^ (j + 1))) =
      ∏ j ∈ Finset.range r, (1 - algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) w₀ *
        algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) q₀ ^ (j + 1)) :=
    Finset.prod_congr rfl fun j _ ↦ by rw [map_sub, map_one, map_mul, map_pow]
  rw [hmap_prod, ← mul_assoc, ← hpref]

private lemma macMahon_witness_eq_of_le {σ : Type*} {x q : FormalSeriesField σ}
    {q₀ : MvPowerSeries σ ℚ} (hq₀ : constantCoeff q₀ = 0) (hq : algebraMap _ _ q₀ = q)
    {N₀ N₁ : ℕ} (hN : N₀ ≤ N₁) {w₀ w₁ : MvPowerSeries σ ℚ}
    (hw₀ : algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) w₀ = x * q ^ N₀)
    (hw₁ : algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) w₁ = x * q ^ N₁)
    (hne : ∀ k ∈ Finset.Ioc N₀ N₁, (1 - x * q ^ k) ≠ 0) :
    (∏ k ∈ Finset.Icc 1 N₀, (1 - x * q ^ k)⁻¹ ^ k) *
        (algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) (macMahonTail w₀ q₀ N₀))⁻¹ =
      (∏ k ∈ Finset.Icc 1 N₁, (1 - x * q ^ k)⁻¹ ^ k) *
        (algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) (macMahonTail w₁ q₀ N₁))⁻¹ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hN
  have hw₁_eq : w₁ = w₀ * q₀ ^ r := by
    apply algebraMap_injective_formalSeriesField σ
    rw [map_mul, map_pow, hw₀, hw₁, hq, pow_add]; ring
  rw [hw₁_eq, macMahonTail_eq_prod_mul_shift w₀ q₀ hq₀ N₀ r, map_mul, map_prod]
  have hIcc : ∏ k ∈ Finset.Icc 1 (N₀ + r), (1 - x * q ^ k)⁻¹ ^ k =
      (∏ k ∈ Finset.Icc 1 N₀, (1 - x * q ^ k)⁻¹ ^ k) *
        ∏ j ∈ Finset.range r, (1 - x * q ^ (N₀ + j + 1))⁻¹ ^ (N₀ + j + 1) := by
    have hdisj : Disjoint (Finset.Icc 1 N₀) (Finset.Icc (N₀ + 1) (N₀ + r)) :=
      Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega
    have hunion : Finset.Icc 1 (N₀ + r) = Finset.Icc 1 N₀ ∪ Finset.Icc (N₀ + 1) (N₀ + r) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hunion, Finset.prod_union hdisj]; congr 1
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.prod_Ico_eq_prod_range,
      Order.succ_eq_add_one, show N₀ + r + 1 - (N₀ + 1) = r by omega]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [show N₀ + 1 + j = N₀ + j + 1 by omega]
  have hmap_prod : (∏ j ∈ Finset.range r,
        algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ)
          ((1 - w₀ * q₀ ^ (j + 1)) ^ (N₀ + j + 1))) =
      ∏ j ∈ Finset.range r, (1 - x * q ^ (N₀ + j + 1)) ^ (N₀ + j + 1) :=
    Finset.prod_congr rfl fun j _ ↦ by
      rw [map_pow, map_sub, map_one, map_mul, map_pow, hw₀, hq, mul_assoc, ← pow_add,
        show N₀ + (j + 1) = N₀ + j + 1 by omega]
  have hinv : (∏ j ∈ Finset.range r, (1 - x * q ^ (N₀ + j + 1)) ^ (N₀ + j + 1))⁻¹ =
      ∏ j ∈ Finset.range r, (1 - x * q ^ (N₀ + j + 1))⁻¹ ^ (N₀ + j + 1) := by
    suffices ∀ m : ℕ, (∏ j ∈ Finset.range m, (1 - x * q ^ (N₀ + j + 1)) ^ (N₀ + j + 1))⁻¹ =
        ∏ j ∈ Finset.range m, (1 - x * q ^ (N₀ + j + 1))⁻¹ ^ (N₀ + j + 1) from this r
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Finset.prod_range_succ, mul_inv_rev, mul_comm, ihm, Finset.prod_range_succ, inv_pow]
  rw [hmap_prod, mul_inv_rev, hIcc, hinv]
  ring

/-- The formal infinite $q$-Pochhammer series $(a; q)_\infty = \prod_{k \ge 0} (1 - a q^k)$ in
`FormalSeriesField σ`, defined on formal $q$-pairs `(a, q)` and defaulting to `1` outside. -/
noncomputable def qPochhammerInf {σ : Type*} (a q : FormalSeriesField σ) : FormalSeriesField σ := by
  classical
  exact if h : IsFormalQPair a q then
    (∏ k ∈ Finset.range (h.choose_spec.2.2.choose + 1), (1 - a * q ^ k)) *
      algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ)
        (qPochhammerTail h.choose_spec.2.2.choose_spec.choose h.choose)
  else 1

/-- Witness-independent formula for `qPochhammerInf`. -/
theorem qPochhammerInf_eq_of_witness {σ : Type*} {a q : FormalSeriesField σ}
    {q₀ : MvPowerSeries σ ℚ} (hq₀ : constantCoeff q₀ = 0)
    (hq : algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) q₀ = q)
    (N₀ : ℕ) {w₀ : MvPowerSeries σ ℚ}
    (hw₀ : algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) w₀ = a * q ^ N₀) :
    qPochhammerInf a q =
      (∏ k ∈ Finset.range (N₀ + 1), (1 - a * q ^ k)) *
        algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) (qPochhammerTail w₀ q₀) := by
  classical
  have h : IsFormalQPair a q := ⟨q₀, hq₀, hq, N₀, w₀, hw₀⟩
  rw [qPochhammerInf, dite_eq_left h]
  have hq_eq : h.choose = q₀ :=
    algebraMap_injective_formalSeriesField σ (h.choose_spec.2.1.trans hq.symm)
  let N₀' := h.choose_spec.2.2.choose
  let w₀' := h.choose_spec.2.2.choose_spec.choose
  have hw₀' : algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) w₀' = a * q ^ N₀' :=
    h.choose_spec.2.2.choose_spec.choose_spec
  change (∏ k ∈ Finset.range (N₀' + 1), (1 - a * q ^ k)) *
      algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) (qPochhammerTail w₀' h.choose) = _
  rw [hq_eq]
  rcases le_total N₀' N₀ with hle | hle
  · exact qPochhammerInf_witness_eq_of_le hq₀ hq hle hw₀' hw₀
  · exact (qPochhammerInf_witness_eq_of_le hq₀ hq hle hw₀ hw₀').symm

/-- The formal MacMahon series $\mathbf{M}(x, q) = \prod_{n \ge 1} (1 - x q^n)^{-n}$ in
`FormalSeriesField σ`, defined on formal $q$-pairs `(x, q)` and defaulting to `1` outside. -/
noncomputable def macMahon {σ : Type*} (x q : FormalSeriesField σ) : FormalSeriesField σ := by
  classical
  exact if h : IsFormalQPair x q then
    (∏ k ∈ Finset.Icc 1 h.choose_spec.2.2.choose, (1 - x * q ^ k)⁻¹ ^ k) *
      (algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ)
        (macMahonTail h.choose_spec.2.2.choose_spec.choose h.choose h.choose_spec.2.2.choose))⁻¹
  else 1

/-- Witness-independent formula for `macMahon`. -/
theorem macMahon_eq_of_witness {σ : Type*} {x q : FormalSeriesField σ}
    {q₀ : MvPowerSeries σ ℚ} (hq₀ : constantCoeff q₀ = 0)
    (hq : algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) q₀ = q)
    (N₀ : ℕ) {w₀ : MvPowerSeries σ ℚ}
    (hw₀ : algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) w₀ = x * q ^ N₀)
    (hne : ∀ k : ℕ, 1 ≤ k → x * q ^ k ≠ 1) :
    macMahon x q =
      (∏ k ∈ Finset.Icc 1 N₀, (1 - x * q ^ k)⁻¹ ^ k) *
        (algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) (macMahonTail w₀ q₀ N₀))⁻¹ := by
  classical
  have h : IsFormalQPair x q := ⟨q₀, hq₀, hq, N₀, w₀, hw₀⟩
  rw [macMahon, dite_eq_left h]
  have hq_eq : h.choose = q₀ :=
    algebraMap_injective_formalSeriesField σ (h.choose_spec.2.1.trans hq.symm)
  let N₀' := h.choose_spec.2.2.choose
  let w₀' := h.choose_spec.2.2.choose_spec.choose
  have hw₀' : algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) w₀' = x * q ^ N₀' :=
    h.choose_spec.2.2.choose_spec.choose_spec
  change (∏ k ∈ Finset.Icc 1 N₀', (1 - x * q ^ k)⁻¹ ^ k) *
      (algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) (macMahonTail w₀' h.choose N₀'))⁻¹ = _
  rw [hq_eq]
  have hsub : ∀ k : ℕ, 1 ≤ k → 1 - x * q ^ k ≠ 0 := fun k hk ↦ sub_ne_zero.mpr (hne k hk).symm
  rcases le_total N₀' N₀ with hle | hle
  · exact macMahon_witness_eq_of_le hq₀ hq hle hw₀' hw₀ fun k hk ↦
      hsub k (by rw [Finset.mem_Ioc] at hk; omega)
  · exact (macMahon_witness_eq_of_le hq₀ hq hle hw₀ hw₀' fun k hk ↦
      hsub k (by rw [Finset.mem_Ioc] at hk; omega)).symm

/-- When `(a, q)` is not a formal $q$-pair, `qPochhammerInf a q` defaults to `1`. -/
theorem qPochhammerInf_of_not_isFormalQPair {σ : Type*} {a q : FormalSeriesField σ}
    (h : ¬ IsFormalQPair a q) : qPochhammerInf a q = 1 := by
  classical rw [qPochhammerInf, dite_eq_right h]

/-- When `(x, q)` is not a formal $q$-pair, `macMahon x q` defaults to `1`. -/
theorem macMahon_of_not_isFormalQPair {σ : Type*} {x q : FormalSeriesField σ}
    (h : ¬ IsFormalQPair x q) : macMahon x q = 1 := by
  classical rw [macMahon, dite_eq_right h]

/-- Nonvanishing of `qPochhammerInf a q` when `(a, q)` is a formal $q$-pair and `a * q ^ k ≠ 1`
for all `k : ℕ`. -/
theorem qPochhammerInf_ne_zero {σ : Type*} {a q : FormalSeriesField σ}
    (h : IsFormalQPair a q) (hne : ∀ k : ℕ, a * q ^ k ≠ 1) :
    qPochhammerInf a q ≠ 0 := by
  rcases h with ⟨q₀, hq₀, hq, N₀, w₀, hw₀⟩
  rw [qPochhammerInf_eq_of_witness hq₀ hq N₀ hw₀]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ sub_ne_zero.mpr (hne k).symm) ?_
  rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact qPochhammerTail_ne_zero w₀ q₀ hq₀

/-- Nonvanishing of `macMahon x q` when `(x, q)` is a formal $q$-pair and `x * q ^ k ≠ 1`
for all `k ≥ 1`. -/
theorem macMahon_ne_zero {σ : Type*} {x q : FormalSeriesField σ}
    (h : IsFormalQPair x q) (hne : ∀ k : ℕ, 1 ≤ k → x * q ^ k ≠ 1) :
    macMahon x q ≠ 0 := by
  rcases h with ⟨q₀, hq₀, hq, N₀, w₀, hw₀⟩
  rw [macMahon_eq_of_witness hq₀ hq N₀ hw₀ hne]
  refine mul_ne_zero ?_ (inv_ne_zero ?_)
  · exact Finset.prod_ne_zero_iff.mpr fun k hk ↦
      pow_ne_zero _ (inv_ne_zero (sub_ne_zero.mpr (hne k (Finset.mem_Icc.mp hk).1).symm))
  · rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact macMahonTail_ne_zero w₀ q₀ hq₀ N₀

end LiftedSeries

/-! ### Bryan--Young MacMahon tilde series -/

section CompoundDefs

variable {σ : Type*}

/-- The Bryan--Young MacMahon tilde function
$\widetilde{\mathbf{M}}(x, q) = \mathbf{M}(x, q) \cdot \mathbf{M}(x^{-1}, q)$. -/
noncomputable def macMahonTilde (x q : FormalSeriesField σ) : FormalSeriesField σ :=
  macMahon x q * macMahon x⁻¹ q

/-- Defining formula for `macMahonTilde`. -/
theorem macMahonTilde_def (x q : FormalSeriesField σ) :
    macMahonTilde x q = macMahon x q * macMahon x⁻¹ q := rfl

/-- Evaluation formula for `macMahonTilde`. -/
@[simp, grind =]
theorem macMahonTilde_apply (x q : FormalSeriesField σ) :
    macMahonTilde x q = macMahon x q * macMahon x⁻¹ q := rfl

/-- Nonvanishing of `macMahonTilde x q` under formal $q$-pair and non-pole conditions. -/
theorem macMahonTilde_ne_zero {x q : FormalSeriesField σ}
    (hx : IsFormalQPair x q) (hxinv : IsFormalQPair x⁻¹ q)
    (hne₁ : ∀ k : ℕ, 1 ≤ k → x * q ^ k ≠ 1) (hne₂ : ∀ k : ℕ, 1 ≤ k → x⁻¹ * q ^ k ≠ 1) :
    macMahonTilde x q ≠ 0 :=
  mul_ne_zero (macMahon_ne_zero hx hne₁) (macMahon_ne_zero hxinv hne₂)


end CompoundDefs

/-! ### Functional equations and shift identities -/

section FunctionalEquations

variable {σ : Type*}

/-- One-step shift identity $(a; q)_\infty = (1 - a)(a q; q)_\infty$ for every formal
$q$-pair `(a, q)`. -/
theorem qPochhammerInf_eq_one_sub_mul_shift {a q : FormalSeriesField σ} (h : IsFormalQPair a q) :
    qPochhammerInf a q = (1 - a) * qPochhammerInf (a * q) q := by
  rcases h with ⟨q₀, hq₀, hq, N₀, w₀, hw₀⟩
  have hw₀' :
      algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) (w₀ * q₀) = (a * q) * q ^ N₀ := by
    rw [map_mul, hw₀, hq]; ring
  rw [qPochhammerInf_eq_of_witness hq₀ hq N₀ hw₀, qPochhammerInf_eq_of_witness hq₀ hq N₀ hw₀']
  have hprod : ∏ k ∈ Finset.range (N₀ + 1), (1 - a * q ^ k) =
      (1 - a) * ∏ k ∈ Finset.range N₀, (1 - (a * q) * q ^ k) := by
    rw [Finset.prod_range_succ', pow_zero, mul_one, mul_comm _ (1 - a)]; congr 1
    exact Finset.prod_congr rfl fun k _ ↦ by rw [mul_assoc, ← pow_succ']
  have hshift : ∏ k ∈ Finset.range (N₀ + 1), (1 - (a * q) * q ^ k) =
      (∏ k ∈ Finset.range N₀, (1 - (a * q) * q ^ k)) * (1 - (a * q) * q ^ N₀) :=
    Finset.prod_range_succ _ N₀
  have heq_last : 1 - (a * q) * q ^ N₀ =
      algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) (1 - w₀ * q₀) := by
    rw [map_sub, map_one, hw₀']
  rw [hprod, hshift, qPochhammerTail_eq_one_sub_mul w₀ q₀ hq₀, map_mul, heq_last]; ring

/-- Multi-step natural shift for `qPochhammerInf`. -/
theorem qPochhammerInf_eq_prod_mul_shift {a q : FormalSeriesField σ}
    (h : IsFormalQPair a q) (m : ℕ) :
    qPochhammerInf a q =
      (∏ k ∈ Finset.range m, (1 - a * q ^ k)) * qPochhammerInf (a * q ^ m) q := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    have hq : IsFormalQPair (a * q) q := by simpa using isFormalQPair_mul_zpow h 1
    rw [Finset.prod_range_succ', pow_zero, mul_one, mul_comm _ (1 - a), mul_assoc,
      qPochhammerInf_eq_one_sub_mul_shift h, ih hq]; congr 1
    rw [Finset.prod_congr rfl fun x _ ↦ by rw [mul_assoc, ← pow_succ'], mul_assoc a q (q ^ m),
      ← pow_succ']

/-- Fundamental MacMahon shift equation:
$\mathbf{M}(x, q) = \mathbf{M}(x q^{-1}, q) \cdot (x; q)_\infty$. -/
theorem macMahon_eq_shift_inv_mul_qPochhammerInf {x q : FormalSeriesField σ}
    (hx : IsFormalQPair x q) (hq0 : q ≠ 0) (hne : ∀ n : ℕ, x * q ^ n ≠ 1) :
    macMahon x q = macMahon (x * q⁻¹) q * qPochhammerInf x q := by
  rcases hx with ⟨q₀, hq₀, hq, N₀, w₀, hw₀⟩
  have hw₀_inv : algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) w₀ =
      (x * q⁻¹) * q ^ (N₀ + 1) := by
    rw [hw₀, pow_succ', ← mul_assoc (x * q⁻¹), mul_assoc x q⁻¹ q, inv_mul_cancel₀ hq0, mul_one]
  have hshift_q : ∀ k : ℕ, (x * q⁻¹) * q ^ (k + 1) = x * q ^ k := fun k ↦ by
    rw [pow_succ', ← mul_assoc (x * q⁻¹) q (q ^ k), mul_assoc x q⁻¹ q,
      inv_mul_cancel₀ hq0, mul_one]
  have hne_inv : ∀ k : ℕ, 1 ≤ k → (x * q⁻¹) * q ^ k ≠ 1 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [hshift_q m]
    exact hne m
  rw [macMahon_eq_of_witness hq₀ hq N₀ hw₀ (fun k _ ↦ hne k),
    macMahon_eq_of_witness hq₀ hq (N₀ + 1) hw₀_inv hne_inv,
    qPochhammerInf_eq_of_witness hq₀ hq N₀ hw₀, macMahonTail_succ w₀ q₀ hq₀ N₀, map_mul]
  have hIcc : ∏ k ∈ Finset.Icc 1 (N₀ + 1), (1 - (x * q⁻¹) * q ^ k)⁻¹ ^ k =
      (∏ k ∈ Finset.Icc 1 N₀, (1 - x * q ^ k)⁻¹ ^ k) *
        (∏ k ∈ Finset.range (N₀ + 1), (1 - x * q ^ k)⁻¹) := by
    have hshift : ∏ k ∈ Finset.Icc 1 (N₀ + 1), (1 - (x * q⁻¹) * q ^ k)⁻¹ ^ k =
        ∏ j ∈ Finset.range (N₀ + 1), (1 - x * q ^ j)⁻¹ ^ (j + 1) := by
      rw [← Finset.Ico_succ_right_eq_Icc, Finset.prod_Ico_eq_prod_range,
        Order.succ_eq_add_one, show N₀ + 1 + 1 - 1 = N₀ + 1 by omega]
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [add_comm 1 j, hshift_q j]
    rw [hshift]
    have hsplit : ∏ j ∈ Finset.range (N₀ + 1), (1 - x * q ^ j)⁻¹ ^ (j + 1) =
        (∏ j ∈ Finset.range (N₀ + 1), (1 - x * q ^ j)⁻¹ ^ j) *
          (∏ j ∈ Finset.range (N₀ + 1), (1 - x * q ^ j)⁻¹) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ pow_succ _ j
    rw [hsplit]; congr 1
    rw [Finset.prod_range_eq_mul_Ico _ (Nat.succ_pos N₀), pow_zero, one_mul,
      ← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one]
    rfl
  have hcancel : (∏ k ∈ Finset.range (N₀ + 1), (1 - x * q ^ k)⁻¹) *
      (∏ k ∈ Finset.range (N₀ + 1), (1 - x * q ^ k)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun k _ ↦ inv_mul_cancel₀ (sub_ne_zero.mpr (hne k).symm)
  have hqtail_ne :
      algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) (qPochhammerTail w₀ q₀) ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact qPochhammerTail_ne_zero w₀ q₀ hq₀
  rw [hIcc, mul_inv_rev]
  calc
    (∏ k ∈ Finset.Icc 1 N₀, (1 - x * q ^ k)⁻¹ ^ k) *
        (algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) (macMahonTail w₀ q₀ N₀))⁻¹
      = ((∏ k ∈ Finset.Icc 1 N₀, (1 - x * q ^ k)⁻¹ ^ k) *
            ((∏ k ∈ Finset.range (N₀ + 1), (1 - x * q ^ k)⁻¹) *
              (∏ k ∈ Finset.range (N₀ + 1), (1 - x * q ^ k)))) *
          ((algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) (macMahonTail w₀ q₀ N₀))⁻¹ *
            ((algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) (qPochhammerTail w₀ q₀))⁻¹ *
              algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) (qPochhammerTail w₀ q₀))) := by
        rw [hcancel, inv_mul_cancel₀ hqtail_ne, mul_one, mul_one]
    _ = _ := by ring

/-- Forward shift identity $\mathbf{M}(x q, q) = \mathbf{M}(x, q) (x q; q)_\infty$. -/
theorem macMahon_mul_qPochhammerInf_shift {x q : FormalSeriesField σ}
    (hx : IsFormalQPair x q) (hq0 : q ≠ 0) (hne : ∀ n : ℕ, 1 ≤ n → x * q ^ n ≠ 1) :
    macMahon (x * q) q = macMahon x q * qPochhammerInf (x * q) q := by
  have h := macMahon_eq_shift_inv_mul_qPochhammerInf (by simpa using isFormalQPair_mul_zpow hx 1)
    hq0 fun n ↦ by rw [mul_assoc, ← pow_succ']; exact hne (n + 1) (by omega)
  rwa [mul_assoc, mul_inv_cancel₀ hq0, mul_one] at h

/-- Natural-number shift ratio for `macMahon`:
$\mathbf{M}(x q^m, q) / \mathbf{M}(x, q) = \prod_{k = 1}^m (x q^k; q)_\infty$. -/
theorem macMahon_shift_nat {x q : FormalSeriesField σ} (hx : IsFormalQPair x q) (hq0 : q ≠ 0)
    (m : ℕ) (hne : ∀ k : ℕ, 1 ≤ k → x * q ^ k ≠ 1) :
    macMahon (x * q ^ m) q / macMahon x q = ∏ k ∈ Finset.Icc 1 m, qPochhammerInf (x * q ^ k) q := by
  have hm_ne : macMahon x q ≠ 0 := macMahon_ne_zero hx hne
  induction m with
  | zero => simp [div_self hm_ne]
  | succ m ih =>
    have hstep : macMahon (x * q ^ (m + 1)) q =
        macMahon (x * q ^ m) q * qPochhammerInf (x * q ^ (m + 1)) q := by
      have h := macMahon_mul_qPochhammerInf_shift (by simpa using isFormalQPair_mul_zpow hx m)
        hq0 fun k _ ↦ by rw [mul_assoc, ← pow_add]; exact hne (m + k) (by omega)
      simpa [mul_assoc, ← pow_succ] using h
    rw [hstep, mul_div_right_comm, ih, Finset.prod_Icc_succ_top (by omega)]

/-- Integer-exponent shift ratio for `macMahon`. -/
theorem macMahon_shift_int {x q : FormalSeriesField σ} (hx : IsFormalQPair x q) (hq0 : q ≠ 0)
    (l : ℤ) (hne : ∀ k : ℤ, x * q ^ k ≠ 1) :
    macMahon (x * q ^ l) q / macMahon x q =
      if 0 ≤ l then ∏ k ∈ Finset.Icc 1 l.toNat, qPochhammerInf (x * q ^ k) q
      else (∏ k ∈ Finset.range (-l).toNat, qPochhammerInf (x * q ^ (-(k : ℤ))) q)⁻¹ := by
  split_ifs with hl
  · lift l to ℕ using hl
    simp only [zpow_natCast, Int.toNat_natCast]
    exact macMahon_shift_nat hx hq0 l (fun k _ ↦ by simpa using hne k)
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, -l = m := ⟨(-l).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    have hl_eq : l = -(m : ℤ) := by omega
    rw [hm, Int.toNat_natCast, hl_eq]
    have hxl : IsFormalQPair (x * q ^ (-(m : ℤ))) q := isFormalQPair_mul_zpow hx _
    have hne_xl : ∀ k : ℕ, 1 ≤ k → (x * q ^ (-(m : ℤ))) * q ^ k ≠ 1 := fun k _ ↦ by
      rw [mul_assoc, ← zpow_natCast q k, ← zpow_add₀ hq0]; exact hne _
    have hnat := macMahon_shift_nat hxl hq0 m hne_xl
    have hcancel : (x * q ^ (-(m : ℤ))) * q ^ m = x := by
      rw [mul_assoc, ← zpow_natCast q m, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero, mul_one]
    rw [hcancel] at hnat
    have hxl_ne : macMahon (x * q ^ (-(m : ℤ))) q ≠ 0 := macMahon_ne_zero hxl hne_xl
    have hprod_eq : (∏ k ∈ Finset.Icc 1 m, qPochhammerInf ((x * q ^ (-(m : ℤ))) * q ^ k) q) =
        ∏ k ∈ Finset.range m, qPochhammerInf (x * q ^ (-(k : ℤ))) q := by
      rw [← Finset.Ico_succ_right_eq_Icc, Finset.prod_Ico_eq_prod_range,
        Order.succ_eq_add_one, show m + 1 - 1 = m by omega,
        ← Finset.prod_range_reflect (fun k ↦ qPochhammerInf (x * q ^ (-(k : ℤ))) q) m]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_range.mp hj
      have harg : (x * q ^ (-(m : ℤ))) * q ^ (1 + j) = x * q ^ (-((m - 1 - j : ℕ) : ℤ)) := by
        rw [← zpow_natCast q (1 + j), mul_assoc, ← zpow_add₀ hq0]
        congr 2
        omega
      rw [harg]
    rw [hprod_eq] at hnat
    have hdiv : macMahon x q = macMahon (x * q ^ (-(m : ℤ))) q *
        ∏ k ∈ Finset.range m, qPochhammerInf (x * q ^ (-(k : ℤ))) q := by
      rw [mul_comm, ← div_eq_iff hxl_ne]; exact hnat
    rw [hdiv, div_mul_eq_div_div, div_self hxl_ne, one_div]

/-- Inversion symmetry of `macMahonTilde`: $\widetilde{\mathbf{M}}(x^{-1}, q) =
\widetilde{\mathbf{M}}(x, q)$. -/
theorem macMahonTilde_inv (x q : FormalSeriesField σ) :
    macMahonTilde x⁻¹ q = macMahonTilde x q := by
  simp only [macMahonTilde_def, inv_inv, mul_comm]

/-- Ratio of `macMahonTilde` under $x \mapsto q x^{-1}$:
$\widetilde{\mathbf{M}}(x, q) / \widetilde{\mathbf{M}}(q x^{-1}, q) =
(x; q)_\infty / (q x^{-1}; q)_\infty$. -/
theorem macMahonTilde_div_q_mul_inv {x q : FormalSeriesField σ}
    (hx : IsFormalQPair x q) (hxinv : IsFormalQPair x⁻¹ q) (hq0 : q ≠ 0)
    (hne₁ : ∀ n : ℕ, x * q ^ n ≠ 1) (hne₂ : ∀ n : ℕ, (q * x⁻¹) * q ^ n ≠ 1) :
    macMahonTilde x q / macMahonTilde (q * x⁻¹) q =
      qPochhammerInf x q / qPochhammerInf (q * x⁻¹) q := by
  have hqinv : IsFormalQPair (q * x⁻¹) q := by
    rw [mul_comm]; simpa using isFormalQPair_mul_zpow hxinv 1
  have h1 := macMahon_eq_shift_inv_mul_qPochhammerInf hx hq0 hne₁
  have h2 := macMahon_eq_shift_inv_mul_qPochhammerInf hqinv hq0 hne₂
  have hqx_inv : (q * x⁻¹)⁻¹ = x * q⁻¹ := by rw [mul_inv_rev, inv_inv, mul_comm]
  rw [show (q * x⁻¹) * q⁻¹ = x⁻¹ by
    rw [mul_comm q x⁻¹, mul_assoc, mul_inv_cancel₀ hq0, mul_one]] at h2
  have hmxq_ne : macMahon (x * q⁻¹) q ≠ 0 := by
    have hxqinv : IsFormalQPair (x * q⁻¹) q := by
      simpa only [zpow_neg_one] using isFormalQPair_mul_zpow hx (-1)
    refine macMahon_ne_zero hxqinv fun k hk ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [show (x * q⁻¹) * q ^ (m + 1) = x * q ^ m by
      rw [pow_succ', ← mul_assoc (x * q⁻¹) q (q ^ m), mul_assoc x q⁻¹ q,
        inv_mul_cancel₀ hq0, mul_one]]
    exact hne₁ m
  have hmxinv_ne : macMahon x⁻¹ q ≠ 0 := macMahon_ne_zero hxinv fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [pow_succ', ← mul_assoc, mul_comm x⁻¹ q]; exact hne₂ m
  have hqp_ne : qPochhammerInf (q * x⁻¹) q ≠ 0 := qPochhammerInf_ne_zero hqinv hne₂
  rw [macMahonTilde_def, macMahonTilde_def, hqx_inv, h1, h2]
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hmxinv_ne hqp_ne) hmxq_ne) hqp_ne]
  ring

end FunctionalEquations

/-! ### Variable renaming and half-variable square-root embeddings -/

section Embeddings

private theorem degree_mapDomain_injective {σ τ : Type*} (e : σ ↪ τ) (d : σ →₀ ℕ) :
    (Finsupp.mapDomain e d).degree = d.degree := by
  classical
  rw [degree_apply, degree_apply, Finsupp.mapDomain_support_of_injective e.injective,
    Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)]
  exact Finset.sum_congr rfl fun i _ ↦ Finsupp.mapDomain_apply_of_injective e.injective d i

private theorem rename_qPochhammerTail {σ τ : Type*} (e : σ ↪ τ) (w₀ q₀ : MvPowerSeries σ ℚ)
    (hq₀ : constantCoeff q₀ = 0) :
    rename e (qPochhammerTail w₀ q₀) = qPochhammerTail (rename e w₀) (rename e q₀) := by
  classical
  have hq₀' : constantCoeff (rename e q₀) = 0 := by rw [constantCoeff_rename, hq₀]
  ext u
  by_cases hu : u ∈ Set.range (Finsupp.mapDomain e)
  · rcases hu with ⟨d, rfl⟩
    rw [← Finsupp.embDomain_eq_mapDomain, coeff_embDomain_rename, Finsupp.embDomain_eq_mapDomain]
    set M := d.degree + 1
    have hM : (Finsupp.mapDomain e d).degree < M := by rw [degree_mapDomain_injective]; omega
    rw [coeff_qPochhammerTail_eq_prod hq₀ (Nat.lt_succ_self d.degree),
      coeff_qPochhammerTail_eq_prod hq₀' hM,
      show (∏ m ∈ Finset.range M, (1 - rename e w₀ * rename e q₀ ^ (m + 1))) =
        rename e (∏ m ∈ Finset.range M, (1 - w₀ * q₀ ^ (m + 1))) by
          rw [map_prod]; exact Finset.prod_congr rfl fun m _ ↦ by
            rw [map_sub, map_one, map_mul, map_pow],
      ← Finsupp.embDomain_eq_mapDomain, coeff_embDomain_rename]
  · rw [coeff_rename_eq_zero _ _ hu, coeff_qPochhammerTail_eq_prod hq₀' (Nat.lt_succ_self u.degree),
      show (∏ m ∈ Finset.range (u.degree + 1), (1 - rename e w₀ * rename e q₀ ^ (m + 1))) =
        rename e (∏ m ∈ Finset.range (u.degree + 1), (1 - w₀ * q₀ ^ (m + 1))) by
          rw [map_prod]; exact Finset.prod_congr rfl fun m _ ↦ by
            rw [map_sub, map_one, map_mul, map_pow],
      coeff_rename_eq_zero _ _ hu]

private theorem rename_macMahonTail {σ τ : Type*} (e : σ ↪ τ) (w₀ q₀ : MvPowerSeries σ ℚ)
    (hq₀ : constantCoeff q₀ = 0) (N₀ : ℕ) :
    rename e (macMahonTail w₀ q₀ N₀) = macMahonTail (rename e w₀) (rename e q₀) N₀ := by
  classical
  have hq₀' : constantCoeff (rename e q₀) = 0 := by rw [constantCoeff_rename, hq₀]
  ext u
  by_cases hu : u ∈ Set.range (Finsupp.mapDomain e)
  · rcases hu with ⟨d, rfl⟩
    rw [← Finsupp.embDomain_eq_mapDomain, coeff_embDomain_rename, Finsupp.embDomain_eq_mapDomain]
    set M := d.degree + 1
    have hM : (Finsupp.mapDomain e d).degree < M := by rw [degree_mapDomain_injective]; omega
    rw [coeff_macMahonTail_eq_prod hq₀ N₀ (Nat.lt_succ_self d.degree),
      coeff_macMahonTail_eq_prod hq₀' N₀ hM,
      show (∏ m ∈ Finset.range M, (1 - rename e w₀ * rename e q₀ ^ (m + 1)) ^ (N₀ + m + 1)) =
        rename e (∏ m ∈ Finset.range M, (1 - w₀ * q₀ ^ (m + 1)) ^ (N₀ + m + 1)) by
          rw [map_prod]; exact Finset.prod_congr rfl fun m _ ↦ by
            rw [map_pow, map_sub, map_one, map_mul, map_pow],
      ← Finsupp.embDomain_eq_mapDomain, coeff_embDomain_rename]
  · rw [coeff_rename_eq_zero _ _ hu, coeff_macMahonTail_eq_prod hq₀' N₀ (Nat.lt_succ_self u.degree),
      show (∏ m ∈ Finset.range (u.degree + 1),
          (1 - rename e w₀ * rename e q₀ ^ (m + 1)) ^ (N₀ + m + 1)) =
        rename e (∏ m ∈ Finset.range (u.degree + 1), (1 - w₀ * q₀ ^ (m + 1)) ^ (N₀ + m + 1)) by
          rw [map_prod]; exact Finset.prod_congr rfl fun m _ ↦ by
            rw [map_pow, map_sub, map_one, map_mul, map_pow],
      coeff_rename_eq_zero _ _ hu]

/-- Field homomorphism on `FormalSeriesField` induced by an injective variable renaming
`e : σ ↪ τ`. -/
noncomputable def renameFormalSeriesField {σ τ : Type*} (e : σ ↪ τ) :
    FormalSeriesField σ →+* FormalSeriesField τ :=
  IsFractionRing.lift
    (g := (algebraMap (MvPowerSeries τ ℚ) (FormalSeriesField τ)).comp
      (rename (R := ℚ) e).toRingHom)
    ((algebraMap_injective_formalSeriesField τ).comp (rename_injective (R := ℚ) e))

/-- Compatibility of `renameFormalSeriesField` with `algebraMap`. -/
@[simp]
theorem renameFormalSeriesField_algebraMap {σ τ : Type*} (e : σ ↪ τ) (f : MvPowerSeries σ ℚ) :
    renameFormalSeriesField e (algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) f) =
      algebraMap (MvPowerSeries τ ℚ) (FormalSeriesField τ) (rename e f) :=
  IsFractionRing.lift_algebraMap
    (g := (algebraMap (MvPowerSeries τ ℚ) (FormalSeriesField τ)).comp
      (rename (R := ℚ) e).toRingHom)
    ((algebraMap_injective_formalSeriesField τ).comp (rename_injective (R := ℚ) e)) f

/-- Injectivity of `renameFormalSeriesField`. -/
theorem renameFormalSeriesField_injective {σ τ : Type*} (e : σ ↪ τ) :
    Function.Injective (renameFormalSeriesField e) :=
  RingHom.injective (renameFormalSeriesField e)

/-- Ring equivalence on `FormalSeriesField` induced by a variable bijection `e : σ ≃ τ`. -/
noncomputable def renameFormalSeriesFieldEquiv {σ τ : Type*} (e : σ ≃ τ) :
    FormalSeriesField σ ≃+* FormalSeriesField τ :=
  IsFractionRing.ringEquivOfRingEquiv (renameEquiv ℚ e).toRingEquiv

/-- Compatibility of `renameFormalSeriesFieldEquiv` with `algebraMap`. -/
@[simp]
theorem renameFormalSeriesFieldEquiv_algebraMap {σ τ : Type*} (e : σ ≃ τ)
    (f : MvPowerSeries σ ℚ) :
    renameFormalSeriesFieldEquiv e (algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) f) =
      algebraMap (MvPowerSeries τ ℚ) (FormalSeriesField τ) (rename e f) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (renameEquiv ℚ e).toRingEquiv f

/-- Evaluation of `(renameFormalSeriesFieldEquiv e).symm` on `algebraMap`. -/
@[simp]
theorem renameFormalSeriesFieldEquiv_symm_algebraMap {σ τ : Type*} (e : σ ≃ τ)
    (f : MvPowerSeries τ ℚ) :
    (renameFormalSeriesFieldEquiv e).symm
        (algebraMap (MvPowerSeries τ ℚ) (FormalSeriesField τ) f) =
      algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) (rename e.symm f) := by
  rw [renameFormalSeriesFieldEquiv, IsFractionRing.ringEquivOfRingEquiv_symm]
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap _ f

/-- `renameFormalSeriesField` preserves `IsFormalQPair`. -/
theorem isFormalQPair_rename {σ τ : Type*} (e : σ ↪ τ) {a q : FormalSeriesField σ}
    (h : IsFormalQPair a q) :
    IsFormalQPair (renameFormalSeriesField e a) (renameFormalSeriesField e q) := by
  rcases h with ⟨q₀, hq₀, hq, N₀, w₀, hw₀⟩
  refine ⟨rename e q₀, by rw [constantCoeff_rename, hq₀], ?_, N₀, rename e w₀, ?_⟩
  · rw [← hq, renameFormalSeriesField_algebraMap]
  · rw [← renameFormalSeriesField_algebraMap, hw₀, map_mul, map_pow]

/-- `renameFormalSeriesField` commutes with `qPochhammerInf` on formal $q$-pairs. -/
theorem renameFormalSeriesField_qPochhammerInf {σ τ : Type*} (e : σ ↪ τ)
    {a q : FormalSeriesField σ} (h : IsFormalQPair a q) :
    renameFormalSeriesField e (qPochhammerInf a q) =
      qPochhammerInf (renameFormalSeriesField e a) (renameFormalSeriesField e q) := by
  rcases h with ⟨q₀, hq₀, hq, N₀, w₀, hw₀⟩
  have hq₀' : constantCoeff (rename e q₀) = 0 := by rw [constantCoeff_rename, hq₀]
  have hq' : algebraMap (MvPowerSeries τ ℚ) (FormalSeriesField τ) (rename e q₀) =
      renameFormalSeriesField e q := by rw [← hq, renameFormalSeriesField_algebraMap]
  have hw₀' : algebraMap (MvPowerSeries τ ℚ) (FormalSeriesField τ) (rename e w₀) =
      renameFormalSeriesField e a * renameFormalSeriesField e q ^ N₀ := by
    rw [← renameFormalSeriesField_algebraMap, hw₀, map_mul, map_pow]
  rw [qPochhammerInf_eq_of_witness hq₀ hq N₀ hw₀,
    qPochhammerInf_eq_of_witness hq₀' hq' N₀ hw₀', map_mul, map_prod,
    renameFormalSeriesField_algebraMap, rename_qPochhammerTail e w₀ q₀ hq₀]
  congr 1; exact Finset.prod_congr rfl fun k _ ↦ by rw [map_sub, map_one, map_mul, map_pow]

/-- `renameFormalSeriesField` commutes with `macMahon` on formal $q$-pairs away from poles. -/
theorem renameFormalSeriesField_macMahon {σ τ : Type*} (e : σ ↪ τ)
    {x q : FormalSeriesField σ} (h : IsFormalQPair x q)
    (hne : ∀ k : ℕ, 1 ≤ k → x * q ^ k ≠ 1) :
    renameFormalSeriesField e (macMahon x q) =
      macMahon (renameFormalSeriesField e x) (renameFormalSeriesField e q) := by
  rcases h with ⟨q₀, hq₀, hq, N₀, w₀, hw₀⟩
  have hq₀' : constantCoeff (rename e q₀) = 0 := by rw [constantCoeff_rename, hq₀]
  have hq' : algebraMap (MvPowerSeries τ ℚ) (FormalSeriesField τ) (rename e q₀) =
      renameFormalSeriesField e q := by rw [← hq, renameFormalSeriesField_algebraMap]
  have hw₀' : algebraMap (MvPowerSeries τ ℚ) (FormalSeriesField τ) (rename e w₀) =
      renameFormalSeriesField e x * renameFormalSeriesField e q ^ N₀ := by
    rw [← renameFormalSeriesField_algebraMap, hw₀, map_mul, map_pow]
  have hne' : ∀ k : ℕ, 1 ≤ k → renameFormalSeriesField e x * renameFormalSeriesField e q ^ k ≠ 1 :=
    fun k hk heq ↦ hne k hk <| renameFormalSeriesField_injective e (by
      simpa [map_mul, map_pow, map_one] using heq)
  rw [macMahon_eq_of_witness hq₀ hq N₀ hw₀ hne,
    macMahon_eq_of_witness hq₀' hq' N₀ hw₀' hne', map_mul, map_prod, map_inv₀,
    renameFormalSeriesField_algebraMap, rename_macMahonTail e w₀ q₀ hq₀ N₀]
  congr 1; exact Finset.prod_congr rfl fun k _ ↦ by
    rw [map_pow, map_inv₀, map_sub, map_one, map_mul, map_pow]

/-- The degree-doubling $\mathbb{Q}$-algebra embedding
$\delta_\sigma \colon \mathbb{Q}\llbracket \sigma \rrbracket \to
\mathbb{Q}\llbracket \sigma \oplus \mathrm{Fin}\, 2 \rrbracket$ sending $X_i \mapsto
X_{\mathrm{inl}\, i}^2$. -/
noncomputable def doubleExpRingHom (σ : Type*) :
    MvPowerSeries σ ℚ →ₐ[ℚ] MvPowerSeries (σ ⊕ Fin 2) ℚ :=
  (expand 2 (OfNat.ofNat_ne_zero 2)).comp (rename Function.Embedding.inl)

/-- Evaluation of `doubleExpRingHom` on variables. -/
@[simp] theorem doubleExpRingHom_X {σ : Type*} (i : σ) :
    doubleExpRingHom σ (X i) = X (Sum.inl i) ^ 2 := by simp [doubleExpRingHom]

/-- `doubleExpRingHom` preserves constant coefficients. -/
@[simp] theorem constantCoeff_doubleExpRingHom {σ : Type*} (f : MvPowerSeries σ ℚ) :
    constantCoeff (doubleExpRingHom σ f) = constantCoeff f := by simp [doubleExpRingHom]

/-- Injectivity of `doubleExpRingHom`. -/
theorem doubleExpRingHom_injective (σ : Type*) :
    Function.Injective (doubleExpRingHom σ) := by
  intro f g h
  refine rename_injective (R := ℚ) (Function.Embedding.inl : σ ↪ σ ⊕ Fin 2) ?_
  ext d
  have h2 := congrArg (coeff (2 • d)) h
  simpa [doubleExpRingHom] using h2

private theorem coeff_doubleExpRingHom_eq {σ : Type*} (f : MvPowerSeries σ ℚ) (d : σ →₀ ℕ) :
    coeff (2 • Finsupp.mapDomain Sum.inl d) (doubleExpRingHom σ f) = coeff d f := by
  classical
  rw [doubleExpRingHom, AlgHom.coe_comp, Function.comp_apply, coeff_expand_smul,
    show Finsupp.mapDomain (Sum.inl : σ → σ ⊕ Fin 2) d =
      Finsupp.mapDomain (Function.Embedding.inl : σ ↪ σ ⊕ Fin 2) d from rfl,
    ← Finsupp.embDomain_eq_mapDomain, coeff_embDomain_rename]

private theorem coeff_doubleExpRingHom_eq_zero_of_not_mem {σ : Type*} (f : MvPowerSeries σ ℚ)
    {u : (σ ⊕ Fin 2) →₀ ℕ} (hu : ∀ d : σ →₀ ℕ, 2 • Finsupp.mapDomain Sum.inl d ≠ u) :
    coeff u (doubleExpRingHom σ f) = 0 := by
  classical
  by_cases h2 : ∀ j, 2 ∣ u j
  · obtain ⟨m, hm⟩ : ∃ m : (σ ⊕ Fin 2) →₀ ℕ, 2 • m = u :=
      ⟨u.mapRange (fun n ↦ n / 2) (Nat.zero_div 2),
        Finsupp.ext fun j ↦ by simp [Nat.mul_div_cancel' (h2 j)]⟩
    rw [← hm, doubleExpRingHom, AlgHom.coe_comp, Function.comp_apply, coeff_expand_smul]
    exact coeff_rename_eq_zero _ _ fun ⟨d, hd⟩ ↦ hu d (by rw [← hm, ← hd]; rfl)
  · push Not at h2; obtain ⟨j, hj⟩ := h2
    exact coeff_expand_of_not_dvd 2 (OfNat.ofNat_ne_zero 2) _ hj

private theorem doubleExpRingHom_qPochhammerTail {σ : Type*} (w₀ q₀ : MvPowerSeries σ ℚ)
    (hq₀ : constantCoeff q₀ = 0) :
    doubleExpRingHom σ (qPochhammerTail w₀ q₀) =
      qPochhammerTail (doubleExpRingHom σ w₀) (doubleExpRingHom σ q₀) := by
  have hq₀' : constantCoeff (doubleExpRingHom σ q₀) = 0 := by
    rw [constantCoeff_doubleExpRingHom, hq₀]
  ext u
  by_cases hu : ∃ d : σ →₀ ℕ, 2 • Finsupp.mapDomain Sum.inl d = u
  · rcases hu with ⟨d, rfl⟩
    rw [coeff_doubleExpRingHom_eq]
    set M := 2 * d.degree + 1
    have hMd : d.degree < M := by omega
    have hMu : (2 • Finsupp.mapDomain (Sum.inl : σ → σ ⊕ Fin 2) d).degree < M := by
      rw [map_nsmul, smul_eq_mul,
        show Finsupp.mapDomain (Sum.inl : σ → σ ⊕ Fin 2) d =
          Finsupp.mapDomain (Function.Embedding.inl : σ ↪ σ ⊕ Fin 2) d from rfl,
        degree_mapDomain_injective Function.Embedding.inl]
      omega
    rw [coeff_qPochhammerTail_eq_prod hq₀ hMd, coeff_qPochhammerTail_eq_prod hq₀' hMu,
      show (∏ m ∈ Finset.range M, (1 - doubleExpRingHom σ w₀ * doubleExpRingHom σ q₀ ^ (m + 1))) =
        doubleExpRingHom σ (∏ m ∈ Finset.range M, (1 - w₀ * q₀ ^ (m + 1))) by
          rw [map_prod]; exact Finset.prod_congr rfl fun m _ ↦ by
            rw [map_sub, map_one, map_mul, map_pow],
      coeff_doubleExpRingHom_eq]
  · push Not at hu
    rw [coeff_doubleExpRingHom_eq_zero_of_not_mem _ hu,
      coeff_qPochhammerTail_eq_prod hq₀' (Nat.lt_succ_self u.degree),
      show (∏ m ∈ Finset.range (u.degree + 1),
          (1 - doubleExpRingHom σ w₀ * doubleExpRingHom σ q₀ ^ (m + 1))) =
        doubleExpRingHom σ (∏ m ∈ Finset.range (u.degree + 1), (1 - w₀ * q₀ ^ (m + 1))) by
          rw [map_prod]; exact Finset.prod_congr rfl fun m _ ↦ by
            rw [map_sub, map_one, map_mul, map_pow],
      coeff_doubleExpRingHom_eq_zero_of_not_mem _ hu]

private theorem doubleExpRingHom_macMahonTail {σ : Type*} (w₀ q₀ : MvPowerSeries σ ℚ)
    (hq₀ : constantCoeff q₀ = 0) (N₀ : ℕ) :
    doubleExpRingHom σ (macMahonTail w₀ q₀ N₀) =
      macMahonTail (doubleExpRingHom σ w₀) (doubleExpRingHom σ q₀) N₀ := by
  have hq₀' : constantCoeff (doubleExpRingHom σ q₀) = 0 := by
    rw [constantCoeff_doubleExpRingHom, hq₀]
  ext u
  by_cases hu : ∃ d : σ →₀ ℕ, 2 • Finsupp.mapDomain Sum.inl d = u
  · rcases hu with ⟨d, rfl⟩
    rw [coeff_doubleExpRingHom_eq]
    set M := 2 * d.degree + 1
    have hMd : d.degree < M := by omega
    have hMu : (2 • Finsupp.mapDomain (Sum.inl : σ → σ ⊕ Fin 2) d).degree < M := by
      rw [map_nsmul, smul_eq_mul,
        show Finsupp.mapDomain (Sum.inl : σ → σ ⊕ Fin 2) d =
          Finsupp.mapDomain (Function.Embedding.inl : σ ↪ σ ⊕ Fin 2) d from rfl,
        degree_mapDomain_injective Function.Embedding.inl]
      omega
    rw [coeff_macMahonTail_eq_prod hq₀ N₀ hMd, coeff_macMahonTail_eq_prod hq₀' N₀ hMu,
      show (∏ m ∈ Finset.range M,
          (1 - doubleExpRingHom σ w₀ * doubleExpRingHom σ q₀ ^ (m + 1)) ^ (N₀ + m + 1)) =
        doubleExpRingHom σ (∏ m ∈ Finset.range M, (1 - w₀ * q₀ ^ (m + 1)) ^ (N₀ + m + 1)) by
          rw [map_prod]; exact Finset.prod_congr rfl fun m _ ↦ by
            rw [map_pow, map_sub, map_one, map_mul, map_pow],
      coeff_doubleExpRingHom_eq]
  · push Not at hu
    rw [coeff_doubleExpRingHom_eq_zero_of_not_mem _ hu,
      coeff_macMahonTail_eq_prod hq₀' N₀ (Nat.lt_succ_self u.degree),
      show (∏ m ∈ Finset.range (u.degree + 1),
          (1 - doubleExpRingHom σ w₀ * doubleExpRingHom σ q₀ ^ (m + 1)) ^ (N₀ + m + 1)) =
        doubleExpRingHom σ
          (∏ m ∈ Finset.range (u.degree + 1), (1 - w₀ * q₀ ^ (m + 1)) ^ (N₀ + m + 1)) by
          rw [map_prod]; exact Finset.prod_congr rfl fun m _ ↦ by
            rw [map_pow, map_sub, map_one, map_mul, map_pow],
      coeff_doubleExpRingHom_eq_zero_of_not_mem _ hu]

/-- Field embedding $\Delta_\sigma \colon \mathcal{F}(\sigma) \hookrightarrow
\mathcal{F}(\sigma \oplus \mathrm{Fin}\, 2)$ sending each indeterminate $X_i \mapsto
X_{\mathrm{inl}\, i}^2$ so every coordinate variable admits a square root in the target field. -/
noncomputable def doubleExpFieldHom (σ : Type*) :
    FormalSeriesField σ →+* FormalSeriesField (σ ⊕ Fin 2) :=
  IsFractionRing.lift
    (g := (algebraMap (MvPowerSeries (σ ⊕ Fin 2) ℚ) (FormalSeriesField (σ ⊕ Fin 2))).comp
      (doubleExpRingHom σ).toRingHom)
    ((algebraMap_injective_formalSeriesField (σ ⊕ Fin 2)).comp (doubleExpRingHom_injective σ))

/-- Compatibility of `doubleExpFieldHom` with `algebraMap`. -/
@[simp]
theorem doubleExpFieldHom_algebraMap {σ : Type*} (f : MvPowerSeries σ ℚ) :
    doubleExpFieldHom σ (algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) f) =
      algebraMap (MvPowerSeries (σ ⊕ Fin 2) ℚ) (FormalSeriesField (σ ⊕ Fin 2))
        (doubleExpRingHom σ f) :=
  IsFractionRing.lift_algebraMap
    (g := (algebraMap (MvPowerSeries (σ ⊕ Fin 2) ℚ) (FormalSeriesField (σ ⊕ Fin 2))).comp
      (doubleExpRingHom σ).toRingHom)
    ((algebraMap_injective_formalSeriesField (σ ⊕ Fin 2)).comp (doubleExpRingHom_injective σ)) f

/-- Injectivity of `doubleExpFieldHom`. -/
theorem doubleExpFieldHom_injective (σ : Type*) :
    Function.Injective (doubleExpFieldHom σ) :=
  RingHom.injective (doubleExpFieldHom σ)

/-- `doubleExpFieldHom` preserves `IsFormalQPair`. -/
theorem isFormalQPair_doubleExpFieldHom {σ : Type*} {a q : FormalSeriesField σ}
    (h : IsFormalQPair a q) :
    IsFormalQPair (doubleExpFieldHom σ a) (doubleExpFieldHom σ q) := by
  rcases h with ⟨q₀, hq₀, hq, N₀, w₀, hw₀⟩
  refine ⟨doubleExpRingHom σ q₀, by rw [constantCoeff_doubleExpRingHom, hq₀], ?_,
    N₀, doubleExpRingHom σ w₀, ?_⟩
  · rw [← hq, doubleExpFieldHom_algebraMap]
  · rw [← doubleExpFieldHom_algebraMap, hw₀, map_mul, map_pow]

/-- `doubleExpFieldHom` commutes with `qPochhammerInf` on formal $q$-pairs. -/
theorem doubleExpFieldHom_qPochhammerInf {σ : Type*} {a q : FormalSeriesField σ}
    (h : IsFormalQPair a q) :
    doubleExpFieldHom σ (qPochhammerInf a q) =
      qPochhammerInf (doubleExpFieldHom σ a) (doubleExpFieldHom σ q) := by
  rcases h with ⟨q₀, hq₀, hq, N₀, w₀, hw₀⟩
  have hq₀' : constantCoeff (doubleExpRingHom σ q₀) = 0 := by
    rw [constantCoeff_doubleExpRingHom, hq₀]
  have hq' : algebraMap (MvPowerSeries (σ ⊕ Fin 2) ℚ) (FormalSeriesField (σ ⊕ Fin 2))
      (doubleExpRingHom σ q₀) = doubleExpFieldHom σ q := by rw [← hq, doubleExpFieldHom_algebraMap]
  have hw₀' : algebraMap (MvPowerSeries (σ ⊕ Fin 2) ℚ) (FormalSeriesField (σ ⊕ Fin 2))
      (doubleExpRingHom σ w₀) = doubleExpFieldHom σ a * doubleExpFieldHom σ q ^ N₀ := by
    rw [← doubleExpFieldHom_algebraMap, hw₀, map_mul, map_pow]
  rw [qPochhammerInf_eq_of_witness hq₀ hq N₀ hw₀,
    qPochhammerInf_eq_of_witness hq₀' hq' N₀ hw₀', map_mul, map_prod,
    doubleExpFieldHom_algebraMap, doubleExpRingHom_qPochhammerTail w₀ q₀ hq₀]
  congr 1; exact Finset.prod_congr rfl fun k _ ↦ by rw [map_sub, map_one, map_mul, map_pow]

/-- `doubleExpFieldHom` commutes with `macMahon` on formal $q$-pairs away from poles. -/
theorem doubleExpFieldHom_macMahon {σ : Type*} {x q : FormalSeriesField σ}
    (h : IsFormalQPair x q) (hne : ∀ k : ℕ, 1 ≤ k → x * q ^ k ≠ 1) :
    doubleExpFieldHom σ (macMahon x q) =
      macMahon (doubleExpFieldHom σ x) (doubleExpFieldHom σ q) := by
  rcases h with ⟨q₀, hq₀, hq, N₀, w₀, hw₀⟩
  have hq₀' : constantCoeff (doubleExpRingHom σ q₀) = 0 := by
    rw [constantCoeff_doubleExpRingHom, hq₀]
  have hq' : algebraMap (MvPowerSeries (σ ⊕ Fin 2) ℚ) (FormalSeriesField (σ ⊕ Fin 2))
      (doubleExpRingHom σ q₀) = doubleExpFieldHom σ q := by rw [← hq, doubleExpFieldHom_algebraMap]
  have hw₀' : algebraMap (MvPowerSeries (σ ⊕ Fin 2) ℚ) (FormalSeriesField (σ ⊕ Fin 2))
      (doubleExpRingHom σ w₀) = doubleExpFieldHom σ x * doubleExpFieldHom σ q ^ N₀ := by
    rw [← doubleExpFieldHom_algebraMap, hw₀, map_mul, map_pow]
  have hne' : ∀ k : ℕ, 1 ≤ k → doubleExpFieldHom σ x * doubleExpFieldHom σ q ^ k ≠ 1 :=
    fun k hk heq ↦ hne k hk <| doubleExpFieldHom_injective σ (by
      simpa [map_mul, map_pow, map_one] using heq)
  rw [macMahon_eq_of_witness hq₀ hq N₀ hw₀ hne,
    macMahon_eq_of_witness hq₀' hq' N₀ hw₀' hne', map_mul, map_prod, map_inv₀,
    doubleExpFieldHom_algebraMap, doubleExpRingHom_macMahonTail w₀ q₀ hq₀ N₀]
  congr 1; exact Finset.prod_congr rfl fun k _ ↦ by
    rw [map_pow, map_inv₀, map_sub, map_one, map_mul, map_pow]

end Embeddings

/-! ### Positive non-vacuity and negative sharpness witnesses -/

section Witnesses

/-- Positive non-vacuity witness on `Unit`: `(X () : MvPowerSeries Unit ℚ)` yields a formal
$q$-pair `(q, q)` with `qPochhammerInf q q ≠ 0` and `macMahon q q ≠ 0`. -/
theorem exists_qPochhammerInf_unit_witness :
    ∃ q : FormalSeriesField Unit,
      IsFormalQPair q q ∧ qPochhammerInf q q ≠ 0 ∧ macMahon q q ≠ 0 := by
  let q₀ : MvPowerSeries Unit ℚ := X ()
  let q : FormalSeriesField Unit := algebraMap (MvPowerSeries Unit ℚ) (FormalSeriesField Unit) q₀
  have hq₀ : constantCoeff q₀ = 0 := constantCoeff_X ()
  have hpair : IsFormalQPair q q := isFormalQPair_algebraMap q₀ hq₀
  have hne : ∀ k : ℕ, q * q ^ k ≠ 1 := fun k heq ↦ by
    have hcoeff := congrArg (constantCoeff (σ := Unit) (R := ℚ)) <|
      algebraMap_injective_formalSeriesField Unit (by
        simpa [q, map_mul, map_pow, map_one] using heq :
          algebraMap (MvPowerSeries Unit ℚ) (FormalSeriesField Unit) (q₀ * q₀ ^ k) =
            algebraMap (MvPowerSeries Unit ℚ) (FormalSeriesField Unit) 1)
    simp [q₀, hq₀] at hcoeff
  refine ⟨q, hpair, qPochhammerInf_ne_zero hpair hne, macMahon_ne_zero hpair fun k _ ↦ hne k⟩

/-- Negative sharpness witness: on `σ = Unit` with $q = X_*$, $(1; q)_\infty = 0$. -/
theorem qPochhammerInf_one_eq_zero :
    let q : FormalSeriesField Unit :=
      algebraMap (MvPowerSeries Unit ℚ) (FormalSeriesField Unit) (X ())
    qPochhammerInf 1 q = 0 := by
  intro q
  rw [qPochhammerInf_eq_one_sub_mul_shift (isFormalQPair_one (constantCoeff_X ())),
    sub_self, zero_mul]

/-- Sharpness contrast: at $x = 1$ and $q = X_*$ on `σ = Unit`, $\mathbf{M}(1, q) \neq 0$,
demonstrating why `x ≠ 1` (and more generally `x * q ^ n ≠ 1`) is essential in
`macMahon_eq_shift_inv_mul_qPochhammerInf`. -/
theorem macMahon_one_ne_zero :
    let q : FormalSeriesField Unit :=
      algebraMap (MvPowerSeries Unit ℚ) (FormalSeriesField Unit) (X ())
    macMahon 1 q ≠ 0 := by
  intro q
  let q₀ : MvPowerSeries Unit ℚ := X ()
  refine macMahon_ne_zero (isFormalQPair_one (constantCoeff_X ())) fun k hk heq ↦ ?_
  have hcoeff := congrArg (coeff (Finsupp.single () k)) <|
    algebraMap_injective_formalSeriesField Unit (by
      simpa [q, q₀, map_pow, map_one] using heq :
        algebraMap (MvPowerSeries Unit ℚ) (FormalSeriesField Unit) (q₀ ^ k) =
          algebraMap (MvPowerSeries Unit ℚ) (FormalSeriesField Unit) 1)
  have h1 : coeff (Finsupp.single () k) (q₀ ^ k) = 1 := by simp [q₀, coeff_X_pow]
  have h2 : coeff (Finsupp.single () k) (1 : MvPowerSeries Unit ℚ) = 0 := by
    rw [coeff_one, ite_eq_right]; intro h0
    have := Finsupp.ext_iff.mp h0 (); simp at this; omega
  rw [h1, h2] at hcoeff; exact one_ne_zero hcoeff

end Witnesses

end MvPowerSeries
