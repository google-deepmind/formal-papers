module

public import Mathlib.NumberTheory.NumberField.QuadraticField.Basic
public import PaperLib.NumberTheory.QuadraticOrder.ConductorLattice.Discriminant
public import PaperLib.NumberTheory.QuadraticOrder.PellUnits.PellFour
public import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.Narrow.Equivalence
public import TauCeti.NumberTheory.NumberField.Quadratic.DedekindZeta

import PaperLib.NumberTheory.QuadraticOrder.PellUnits.NarrowPicard
import PaperLib.NumberTheory.QuadraticOrder.PellUnits.OrderUnits
import Mathlib.Tactic.NormNum.RealSqrt
import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.OrderOfConductor
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic

/-!
# Analytic Class Number Formula for Real Quadratic Orders

This module develops the fundamental positive-norm Pell unit `ε_d > 1` for every positive
nonsquare integer `d` and establishes the general narrow class number formula for arbitrary real
quadratic orders of positive nonsquare discriminant `d ≡ 0, 1 (mod 4)`:
`h⁺(d) log ε_d = √d L(1, χ_d) = √d L(1, χ_D) ∏_{p ∣ f} (1 - χ_D(p) / p)`,
both in terms of `NarrowPic (numberFieldOrder d hd)` and in terms of `SL(2, ℤ)`-proper equivalence
classes of primitive binary quadratic forms of discriminant `d`.

## Main declarations

* `TauCeti.QuadraticOrder.HasPosPellFourSol`, `TauCeti.QuadraticOrder.exists_hasPosPellFourSol`,
  `TauCeti.QuadraticOrder.fundamentalPellU`, `TauCeti.QuadraticOrder.fundamentalPellT`,
  `TauCeti.QuadraticOrder.fundamentalPellUnit`,
  `TauCeti.QuadraticOrder.fundamentalPellT_sq_sub_mul_sq`,
  `TauCeti.QuadraticOrder.fundamentalPellU_pos`, `TauCeti.QuadraticOrder.fundamentalPellT_pos`,
  `TauCeti.QuadraticOrder.two_lt_fundamentalPellT`,
  `TauCeti.QuadraticOrder.one_lt_fundamentalPellUnit`,
  `TauCeti.QuadraticOrder.log_fundamentalPellUnit_pos`,
  `TauCeti.QuadraticOrder.posPellFour_eq_pow_fundamentalPellUnit`:
  the fundamental positive-norm Pell unit `ε_d = (t_0 + u_0 √d) / 2` and its generator property
  for all positive `+4` Pell solutions.
* `TauCeti.QuadraticOrder.LFunction_kroneckerChar_one_eq_mul_prod`,
  `TauCeti.QuadraticOrder.card_narrowPic_mul_log_fundamentalPellUnit_eq`,
  `TauCeti.QuadraticOrder.narrowClassNumber_mul_log_fundamentalPellUnit_eq`,
  `TauCeti.QuadraticOrder.narrowClassNumber_mul_log_fundamentalPellUnit_eq_kroneckerChar`:
  the analytic narrow class number formula for every real quadratic order of positive nonsquare
  discriminant `d ≡ 0, 1 (mod 4)`.
* `TauCeti.QuadraticOrder.fundamentalPellUnit_five`,
  `TauCeti.QuadraticOrder.fundamentalPellUnit_twelve`,
  `TauCeti.QuadraticOrder.fundamentalPellUnit_twenty`:
  concrete benchmark evaluations of `fundamentalPellUnit`.

## References

* Malik Amir, Yang-Hui He, Kyu-Hwan Lee, Thomas Oliver, Eldar Sultanow, *Machine Learning Class
  Numbers of Real Quadratic Fields*, arXiv:2209.09283 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped MatrixGroups NumberField Real

/-! ### Fundamental positive-norm Pell unit -/

namespace TauCeti.QuadraticOrder

/-- A positive natural number `u` witnesses a positive `+4` Pell solution for `d ∈ ℤ` if there
exists a positive natural number `t` with `t ^ 2 - d * u ^ 2 = 4`. -/
def HasPosPellFourSol (d : ℤ) (u : ℕ) : Prop :=
  0 < u ∧ ∃ t : ℕ, 0 < t ∧ (t : ℤ) ^ 2 - d * (u : ℤ) ^ 2 = 4

/-- Definitional unfolding of `HasPosPellFourSol`. -/
@[simp, grind =]
lemma hasPosPellFourSol_iff {d : ℤ} {u : ℕ} :
    HasPosPellFourSol d u ↔ 0 < u ∧ ∃ t : ℕ, 0 < t ∧ (t : ℤ) ^ 2 - d * (u : ℤ) ^ 2 = 4 :=
  Iff.rfl

/-- Positive non-vacuity witness for `HasPosPellFourSol`: `u = 1`, `t = 3` at `d = 5`. -/
lemma exists_hasPosPellFourSol_witness : ∃ d : ℤ, ∃ u : ℕ, HasPosPellFourSol d u :=
  ⟨5, 1, by decide, 3, by decide, by decide⟩

/-- Negative witness for `HasPosPellFourSol`: `u = 0` never satisfies `HasPosPellFourSol d u`. -/
lemma not_hasPosPellFourSol_zero (d : ℤ) : ¬ HasPosPellFourSol d 0 :=
  fun h ↦ (lt_irrefl 0) h.1

/-- For every positive nonsquare integer `d`, the `+4` Pell equation `t ^ 2 - d * u ^ 2 = 4` has a
solution in positive natural numbers. -/
theorem exists_hasPosPellFourSol {d : ℤ} (hpos : 0 < d) (hns : ¬ IsSquare d) :
    ∃ u : ℕ, HasPosPellFourSol d u := by
  obtain ⟨a, ha⟩ := Pell.IsFundamental.exists_of_not_isSquare hpos hns
  have hx : 0 < a.x := lt_trans zero_lt_one ha.1
  have hy : 0 < a.y := ha.2.1
  refine ⟨(2 * a.y).toNat, by omega, (2 * a.x).toNat, by omega, ?_⟩
  rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
  linear_combination 4 * a.prop

/-- The minimal positive `u ∈ ℕ` solving `t ^ 2 - d * u ^ 2 = 4` in positive integers (`0` if no
solution exists). -/
noncomputable def fundamentalPellU (d : ℤ) : ℕ := by
  classical
  exact if h : ∃ u : ℕ, HasPosPellFourSol d u then Nat.find h else 0

/-- The positive `t`-coordinate `Nat.sqrt (4 + d.toNat * u₀ ^ 2)` paired with
`fundamentalPellU d`. -/
noncomputable def fundamentalPellT (d : ℤ) : ℕ :=
  Nat.sqrt (4 + d.toNat * fundamentalPellU d ^ 2)

/-- The fundamental positive-norm Pell unit `ε_d = (t₀ + u₀ √d) / 2 ∈ ℝ` attached to `d ∈ ℤ`. -/
noncomputable def fundamentalPellUnit (d : ℤ) : ℝ :=
  ((fundamentalPellT d : ℝ) + (fundamentalPellU d : ℝ) * Real.sqrt (d : ℝ)) / 2

/-- Definitional unfolding of `fundamentalPellT`. -/
lemma fundamentalPellT_def (d : ℤ) :
    fundamentalPellT d = Nat.sqrt (4 + d.toNat * fundamentalPellU d ^ 2) := rfl

/-- Definitional unfolding of `fundamentalPellUnit`. -/
lemma fundamentalPellUnit_def (d : ℤ) :
    fundamentalPellUnit d =
      ((fundamentalPellT d : ℝ) + (fundamentalPellU d : ℝ) * Real.sqrt (d : ℝ)) / 2 := rfl

private lemma fundamentalPellU_spec {d : ℤ} (hpos : 0 < d) (hns : ¬ IsSquare d) :
    HasPosPellFourSol d (fundamentalPellU d) := by
  classical
  have hex := exists_hasPosPellFourSol hpos hns
  simpa only [fundamentalPellU, hex, ↓reduceDIte] using Nat.find_spec hex

private lemma fundamentalPellU_le {d : ℤ} (hpos : 0 < d) (hns : ¬ IsSquare d) {u : ℕ}
    (hu : HasPosPellFourSol d u) : fundamentalPellU d ≤ u := by
  classical
  have hex := exists_hasPosPellFourSol hpos hns
  simpa only [fundamentalPellU, hex, ↓reduceDIte] using Nat.find_min' hex hu

/-- Positivity of `fundamentalPellU d` for positive nonsquare `d`. -/
theorem fundamentalPellU_pos {d : ℤ} (hpos : 0 < d) (hns : ¬ IsSquare d) :
    0 < fundamentalPellU d :=
  (fundamentalPellU_spec hpos hns).1

/-- The fundamental Pell pair `(fundamentalPellT d, fundamentalPellU d)` solves
`t ^ 2 - d * u ^ 2 = 4` for every positive nonsquare `d`. -/
theorem fundamentalPellT_sq_sub_mul_sq {d : ℤ} (hpos : 0 < d) (hns : ¬ IsSquare d) :
    (fundamentalPellT d : ℤ) ^ 2 - d * (fundamentalPellU d : ℤ) ^ 2 = 4 := by
  obtain ⟨_, t, _, ht⟩ := fundamentalPellU_spec hpos hns
  have hd : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hpos.le
  have hnat : 4 + d.toNat * fundamentalPellU d ^ 2 = t ^ 2 := by
    have hz : ((4 + d.toNat * fundamentalPellU d ^ 2 : ℕ) : ℤ) = ((t ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [hd]; linarith
    exact_mod_cast hz
  have ht_eq : fundamentalPellT d = t := by
    rw [fundamentalPellT_def, hnat, Nat.sqrt_eq']
  rw [ht_eq]
  exact ht

/-- For every positive nonsquare `d`, `2 < fundamentalPellT d`. -/
theorem two_lt_fundamentalPellT {d : ℤ} (hpos : 0 < d) (hns : ¬ IsSquare d) :
    2 < fundamentalPellT d := by
  have heq := fundamentalPellT_sq_sub_mul_sq hpos hns
  have hu : (1 : ℤ) ≤ fundamentalPellU d := by exact_mod_cast fundamentalPellU_pos hpos hns
  have hsq : (4 : ℤ) < (fundamentalPellT d : ℤ) ^ 2 := by nlinarith
  have hlt : (2 : ℤ) < fundamentalPellT d := by nlinarith
  exact_mod_cast hlt

/-- Positivity of `fundamentalPellT d` for positive nonsquare `d`. -/
theorem fundamentalPellT_pos {d : ℤ} (hpos : 0 < d) (hns : ¬ IsSquare d) :
    0 < fundamentalPellT d :=
  lt_trans (by decide) (two_lt_fundamentalPellT hpos hns)

/-- For every positive nonsquare `d`, `1 < fundamentalPellUnit d`. -/
theorem one_lt_fundamentalPellUnit {d : ℤ} (hpos : 0 < d) (hns : ¬ IsSquare d) :
    1 < fundamentalPellUnit d := by
  rw [fundamentalPellUnit_def]
  have ht : (2 : ℝ) < fundamentalPellT d := by exact_mod_cast two_lt_fundamentalPellT hpos hns
  have hu : (0 : ℝ) < fundamentalPellU d := by exact_mod_cast fundamentalPellU_pos hpos hns
  have hsq : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hpos)
  nlinarith

/-- For every positive nonsquare `d`, `0 < Real.log (fundamentalPellUnit d)`. -/
theorem log_fundamentalPellUnit_pos {d : ℤ} (hpos : 0 < d) (hns : ¬ IsSquare d) :
    0 < Real.log (fundamentalPellUnit d) :=
  Real.log_pos (one_lt_fundamentalPellUnit hpos hns)

/-- The fundamental positive `+4` Pell solution bundled in `Pell.PosPellFourGroup d`. -/
noncomputable def fundamentalPellFourElem {d : ℤ} (hpos : 0 < d) (hns : ¬ IsSquare d) :
    Pell.PosPellFourGroup d :=
  ⟨(fundamentalPellT d, fundamentalPellU d), fundamentalPellT_sq_sub_mul_sq hpos hns⟩

/-- The element `(-2, 0)` representing `-1` in `Pell.PosPellFourGroup d`. -/
def negOnePosPellFour (d : ℤ) : Pell.PosPellFourGroup d :=
  ⟨(-2, 0), by rw [Pell.isPosSignedPellFourSol_iff]; norm_num⟩

private noncomputable def posPellFourRealVal (d : ℤ) (p : Pell.PosPellFourGroup d) : ℝ :=
  ((p.val.1 : ℝ) + (p.val.2 : ℝ) * Real.sqrt (d : ℝ)) / 2

private lemma posPellFourRealVal_one (d : ℤ) : posPellFourRealVal d 1 = 1 := by
  simp [posPellFourRealVal]

private lemma posPellFourRealVal_mul {d : ℤ} (hd0 : 0 ≤ d) (p q : Pell.PosPellFourGroup d) :
    posPellFourRealVal d (p * q) = posPellFourRealVal d p * posPellFourRealVal d q := by
  obtain ⟨hU, hV⟩ :=
    p.property.isSignedPellFourSol.brahmagupta_dvd q.property.isSignedPellFourSol
  have eU : 2 * (((p.val.1 * q.val.1 + d * p.val.2 * q.val.2) / 2 : ℤ) : ℝ) =
      (p.val.1 : ℝ) * (q.val.1 : ℝ) + (d : ℝ) * (p.val.2 : ℝ) * (q.val.2 : ℝ) := by
    exact_mod_cast Int.mul_ediv_cancel' hU
  have eV : 2 * (((p.val.1 * q.val.2 + q.val.1 * p.val.2) / 2 : ℤ) : ℝ) =
      (p.val.1 : ℝ) * (q.val.2 : ℝ) + (q.val.1 : ℝ) * (p.val.2 : ℝ) := by
    exact_mod_cast Int.mul_ediv_cancel' hV
  have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (by exact_mod_cast hd0)
  simp only [posPellFourRealVal, Pell.PosPellFourGroup.fst_mul, Pell.PosPellFourGroup.snd_mul]
  linear_combination (eU + eV * Real.sqrt (d : ℝ) -
    (p.val.2 : ℝ) * (q.val.2 : ℝ) * hsq) / 4

private lemma posPellFourRealVal_inv {d : ℤ} (hd0 : 0 ≤ d) (p : Pell.PosPellFourGroup d) :
    posPellFourRealVal d p⁻¹ = (posPellFourRealVal d p)⁻¹ := by
  have h1 : posPellFourRealVal d p⁻¹ * posPellFourRealVal d p = 1 := by
    rw [← posPellFourRealVal_mul hd0, inv_mul_cancel, posPellFourRealVal_one]
  exact eq_inv_of_mul_eq_one_left h1

private lemma posPellFourRealVal_pow {d : ℤ} (hd0 : 0 ≤ d) (p : Pell.PosPellFourGroup d) (n : ℕ) :
    posPellFourRealVal d (p ^ n) = posPellFourRealVal d p ^ n := by
  induction n with
  | zero => simp [posPellFourRealVal_one]
  | succ n ih => rw [pow_succ, pow_succ, posPellFourRealVal_mul hd0, ih]

private lemma posPellFourRealVal_zpow {d : ℤ} (hd0 : 0 ≤ d) (p : Pell.PosPellFourGroup d) (n : ℤ) :
    posPellFourRealVal d (p ^ n) = posPellFourRealVal d p ^ n := by
  cases n with
  | ofNat k =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using posPellFourRealVal_pow hd0 p k
  | negSucc k =>
    rw [zpow_negSucc, zpow_negSucc, posPellFourRealVal_inv hd0, posPellFourRealVal_pow hd0]

private lemma posPellFourRealVal_injective {d : ℤ} (hpos : 0 < d) (hns : ¬ IsSquare d) :
    Function.Injective (posPellFourRealVal d) := by
  intro p q h
  have hlin : ((p.val.1 - q.val.1 : ℤ) : ℝ) =
      -((p.val.2 - q.val.2 : ℤ) : ℝ) * Real.sqrt (d : ℝ) := by
    simp only [posPellFourRealVal] at h
    push_cast
    linarith
  have hu : p.val.2 = q.val.2 := by
    by_contra hne
    have hsub_ne : (p.val.2 - q.val.2 : ℤ) ≠ 0 := sub_ne_zero.mpr hne
    have hsq_r : ((p.val.1 - q.val.1 : ℤ) : ℝ) ^ 2 =
        ((p.val.2 - q.val.2 : ℤ) : ℝ) ^ 2 * (d : ℝ) := by
      rw [hlin, mul_pow, neg_sq, Real.sq_sqrt (by exact_mod_cast hpos.le)]
    have hsq_z : (p.val.1 - q.val.1) ^ 2 = (p.val.2 - q.val.2) ^ 2 * d := by exact_mod_cast hsq_r
    have hsq_q : IsSquare (d : ℚ) := by
      refine ⟨((p.val.1 - q.val.1 : ℚ) / (p.val.2 - q.val.2 : ℚ)), ?_⟩
      have hsub_q : ((p.val.2 - q.val.2 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hsub_ne
      have hsq_q' : ((p.val.1 - q.val.1 : ℤ) : ℚ) ^ 2 =
          ((p.val.2 - q.val.2 : ℤ) : ℚ) ^ 2 * (d : ℚ) := by
        exact_mod_cast hsq_z
      push_cast at hsub_q hsq_q'
      field_simp [hsub_q]
      linarith
    exact hns (Rat.isSquare_intCast_iff.mp hsq_q)
  have ht : p.val.1 = q.val.1 := by
    rw [hu, sub_self, Int.cast_zero, neg_zero, zero_mul] at hlin
    exact sub_eq_zero.mp (Int.cast_eq_zero.mp hlin)
  exact Pell.PosPellFourGroup.ext ht hu

private lemma pos_coords_of_one_lt_posPellFourRealVal {d : ℤ} (hpos : 0 < d)
    {p : Pell.PosPellFourGroup d} (hgt : 1 < posPellFourRealVal d p) :
    0 < p.val.1 ∧ 0 < p.val.2 := by
  have hinv : posPellFourRealVal d p⁻¹ < 1 := by
    rw [posPellFourRealVal_inv hpos.le]
    exact inv_lt_one_of_one_lt₀ hgt
  have hinv_pos : 0 < posPellFourRealVal d p⁻¹ := by
    rw [posPellFourRealVal_inv hpos.le]
    exact inv_pos.mpr (lt_trans zero_lt_one hgt)
  have hsum : (p.val.1 : ℝ) = posPellFourRealVal d p + posPellFourRealVal d p⁻¹ := by
    simp only [posPellFourRealVal, Pell.PosPellFourGroup.fst_inv, Pell.PosPellFourGroup.snd_inv,
      Int.cast_neg]
    ring
  have hdiff : (p.val.2 : ℝ) * Real.sqrt (d : ℝ) =
      posPellFourRealVal d p - posPellFourRealVal d p⁻¹ := by
    simp only [posPellFourRealVal, Pell.PosPellFourGroup.fst_inv, Pell.PosPellFourGroup.snd_inv,
      Int.cast_neg]
    ring
  have ht : (0 : ℝ) < p.val.1 := by linarith
  have hu_mul : 0 < (p.val.2 : ℝ) * Real.sqrt (d : ℝ) := by linarith
  have hu : (0 : ℝ) < p.val.2 :=
    pos_of_mul_pos_left hu_mul (Real.sqrt_nonneg (d : ℝ))
  exact ⟨by exact_mod_cast ht, by exact_mod_cast hu⟩

private lemma fundamentalPellUnit_le_of_one_lt {d : ℤ} (hpos : 0 < d) (hns : ¬ IsSquare d)
    {p : Pell.PosPellFourGroup d} (hgt : 1 < posPellFourRealVal d p) :
    fundamentalPellUnit d ≤ posPellFourRealVal d p := by
  obtain ⟨ht, hu⟩ := pos_coords_of_one_lt_posPellFourRealVal hpos hgt
  have hsol : HasPosPellFourSol d p.val.2.toNat := by
    refine ⟨by omega, p.val.1.toNat, by omega, ?_⟩
    rw [Int.toNat_of_nonneg ht.le, Int.toNat_of_nonneg hu.le]
    exact Pell.isPosSignedPellFourSol_iff.mp p.property
  have hu_le : fundamentalPellU d ≤ p.val.2.toNat := fundamentalPellU_le hpos hns hsol
  have hu_le_z : (fundamentalPellU d : ℤ) ≤ p.val.2 := by omega
  have ht_sq_le : (fundamentalPellT d : ℤ) ^ 2 ≤ p.val.1 ^ 2 := by
    have h1 := fundamentalPellT_sq_sub_mul_sq hpos hns
    have h2 := Pell.isPosSignedPellFourSol_iff.mp p.property
    have hu0 : (0 : ℤ) ≤ fundamentalPellU d := Nat.cast_nonneg _
    have hu_sq : (fundamentalPellU d : ℤ) ^ 2 ≤ p.val.2 ^ 2 := by nlinarith
    nlinarith
  have ht_le_z : (fundamentalPellT d : ℤ) ≤ p.val.1 := by
    have ht0 : (0 : ℤ) ≤ fundamentalPellT d := Nat.cast_nonneg _
    nlinarith
  have ht_le_r : (fundamentalPellT d : ℝ) ≤ p.val.1 := by exact_mod_cast ht_le_z
  have hu_le_r : (fundamentalPellU d : ℝ) ≤ p.val.2 := by exact_mod_cast hu_le_z
  have hsq_nn : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
  rw [fundamentalPellUnit_def, posPellFourRealVal]
  nlinarith

/-- **Generator property of the fundamental positive-norm Pell unit.** For every positive nonsquare
integer `d` and every positive integer solution `(t, u)` to `t ^ 2 - d * u ^ 2 = 4`, there exists a
unique natural number `k ≥ 1` such that `(t + u √d) / 2 = (fundamentalPellUnit d) ^ k`. -/
theorem posPellFour_eq_pow_fundamentalPellUnit {d : ℤ} (hpos : 0 < d) (hns : ¬ IsSquare d)
    {t u : ℤ} (ht : 0 < t) (hu : 0 < u) (hsol : t ^ 2 - d * u ^ 2 = 4) :
    ∃! k : ℕ, 1 ≤ k ∧ ((t : ℝ) + (u : ℝ) * Real.sqrt (d : ℝ)) / 2 =
      fundamentalPellUnit d ^ k := by
  let p : Pell.PosPellFourGroup d := ⟨(t, u), hsol⟩
  let p₀ : Pell.PosPellFourGroup d := fundamentalPellFourElem hpos hns
  have hp₀_val : posPellFourRealVal d p₀ = fundamentalPellUnit d := rfl
  have hε1 : 1 < fundamentalPellUnit d := one_lt_fundamentalPellUnit hpos hns
  have hlogε : 0 < Real.log (fundamentalPellUnit d) := log_fundamentalPellUnit_pos hpos hns
  have hp_gt : 1 < posPellFourRealVal d p := by
    have ht2 : (2 : ℤ) < t := by nlinarith
    have ht2r : (2 : ℝ) < t := by exact_mod_cast ht2
    have hur : (0 : ℝ) < u := by exact_mod_cast hu
    have hsq : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hpos)
    change 1 < ((t : ℝ) + (u : ℝ) * Real.sqrt (d : ℝ)) / 2
    nlinarith
  have hε_le : fundamentalPellUnit d ≤ posPellFourRealVal d p :=
    fundamentalPellUnit_le_of_one_lt hpos hns hp_gt
  have hratio_ge : 1 ≤ Real.log (posPellFourRealVal d p) / Real.log (fundamentalPellUnit d) := by
    rw [le_div_iff₀ hlogε, one_mul]
    exact Real.log_le_log (lt_trans zero_lt_one hε1) hε_le
  let k : ℕ := Nat.floor (Real.log (posPellFourRealVal d p) / Real.log (fundamentalPellUnit d))
  have hk1 : 1 ≤ k := Nat.le_floor (by simpa only [Nat.cast_one] using hratio_ge)
  have hk_le : (k : ℝ) ≤ Real.log (posPellFourRealVal d p) / Real.log (fundamentalPellUnit d) :=
    Nat.floor_le (le_trans zero_le_one hratio_ge)
  have hk_lt : Real.log (posPellFourRealVal d p) / Real.log (fundamentalPellUnit d) < (k : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hpow_le : fundamentalPellUnit d ^ k ≤ posPellFourRealVal d p := by
    rw [← Real.exp_log (pow_pos (lt_trans zero_lt_one hε1) k),
      ← Real.exp_log (lt_trans zero_lt_one hp_gt), Real.exp_le_exp, Real.log_pow]
    exact (le_div_iff₀ hlogε).mp hk_le
  have hpow_lt : posPellFourRealVal d p < fundamentalPellUnit d ^ (k + 1) := by
    rw [← Real.exp_log (pow_pos (lt_trans zero_lt_one hε1) (k + 1)),
      ← Real.exp_log (lt_trans zero_lt_one hp_gt), Real.exp_lt_exp, Real.log_pow, Nat.cast_add,
      Nat.cast_one]
    exact (div_lt_iff₀ hlogε).mp hk_lt
  have hquot : posPellFourRealVal d (p * (p₀ ^ k)⁻¹) =
      posPellFourRealVal d p / fundamentalPellUnit d ^ k := by
    rw [posPellFourRealVal_mul hpos.le, posPellFourRealVal_inv hpos.le,
      posPellFourRealVal_pow hpos.le, hp₀_val, div_eq_mul_inv]
  have hq_ge : 1 ≤ posPellFourRealVal d (p * (p₀ ^ k)⁻¹) := by
    rw [hquot, le_div_iff₀ (pow_pos (lt_trans zero_lt_one hε1) k), one_mul]
    exact hpow_le
  have hq_lt : posPellFourRealVal d (p * (p₀ ^ k)⁻¹) < fundamentalPellUnit d := by
    rw [hquot, div_lt_iff₀ (pow_pos (lt_trans zero_lt_one hε1) k)]
    simpa only [pow_succ'] using hpow_lt
  have hq_eq : posPellFourRealVal d (p * (p₀ ^ k)⁻¹) = 1 := by
    rcases eq_or_lt_of_le hq_ge with h | h
    · exact h.symm
    · exact absurd (fundamentalPellUnit_le_of_one_lt hpos hns h) (not_le_of_gt hq_lt)
  have hval : ((t : ℝ) + (u : ℝ) * Real.sqrt (d : ℝ)) / 2 = fundamentalPellUnit d ^ k :=
    (div_eq_one_iff_eq (pow_pos (lt_trans zero_lt_one hε1) k).ne').mp (hquot.symm.trans hq_eq)
  refine ⟨k, ⟨hk1, hval⟩, fun m ⟨_, hm⟩ ↦ ?_⟩
  exact (pow_right_strictMono₀ hε1).injective (hm.symm.trans hval)

/-- Every element of `Pell.PosPellFourGroup d` (`d > 0`, nonsquare) is a `ℤ`-power of the
fundamental solution up to sign `(-2, 0)`. -/
theorem posPellFourGroup_eq_zpow_or_neg_zpow {d : ℤ} (hpos : 0 < d) (hns : ¬ IsSquare d)
    (p : Pell.PosPellFourGroup d) :
    ∃ n : ℤ, p = fundamentalPellFourElem hpos hns ^ n ∨
      p = negOnePosPellFour d * fundamentalPellFourElem hpos hns ^ n := by
  let p₀ := fundamentalPellFourElem hpos hns
  have hneg_sq : negOnePosPellFour d * negOnePosPellFour d = 1 := by
    ext
    · change ((-2) * (-2) + d * 0 * 0) / 2 = 2; norm_num
    · change ((-2) * 0 + (-2) * 0) / 2 = 0; norm_num
  have hpos_case : ∀ q : Pell.PosPellFourGroup d, 0 < q.val.1 → ∃ n : ℤ, q = p₀ ^ n := by
    intro q hqt
    rcases lt_trichotomy q.val.2 0 with hqu | hqu | hqu
    · have hqinv_sol : q⁻¹.val.1 ^ 2 - d * q⁻¹.val.2 ^ 2 = 4 :=
        Pell.isPosSignedPellFourSol_iff.mp q⁻¹.property
      obtain ⟨k, ⟨_, hk⟩, _⟩ := posPellFour_eq_pow_fundamentalPellUnit hpos hns hqt
        (by simpa using neg_pos.mpr hqu) hqinv_sol
      refine ⟨-(k : ℤ), ?_⟩
      apply posPellFourRealVal_injective hpos hns
      rw [posPellFourRealVal_zpow hpos.le, zpow_neg, zpow_natCast]
      have hk' : posPellFourRealVal d q⁻¹ = posPellFourRealVal d p₀ ^ k := hk
      rw [posPellFourRealVal_inv hpos.le] at hk'
      rw [← inv_inv (posPellFourRealVal d q), hk']
    · have ht2 : q.val.1 = 2 := by
        have hqsol := Pell.isPosSignedPellFourSol_iff.mp q.property
        rw [hqu] at hqsol
        nlinarith
      refine ⟨0, ?_⟩
      rw [zpow_zero]
      exact Pell.PosPellFourGroup.ext ht2 hqu
    · obtain ⟨k, ⟨_, hk⟩, _⟩ := posPellFour_eq_pow_fundamentalPellUnit hpos hns hqt hqu
        (Pell.isPosSignedPellFourSol_iff.mp q.property)
      refine ⟨(k : ℤ), ?_⟩
      apply posPellFourRealVal_injective hpos hns
      rw [posPellFourRealVal_zpow hpos.le, zpow_natCast]
      exact hk
  have hp_ne : p.val.1 ≠ 0 := by
    intro h0
    have hpsol := Pell.isPosSignedPellFourSol_iff.mp p.property
    rw [h0] at hpsol
    nlinarith [sq_nonneg p.val.2]
  rcases hp_ne.lt_or_gt with hlt | hgt
  · have hq_pos : 0 < (negOnePosPellFour d * p).val.1 := by
      change 0 < ((-2) * p.val.1 + d * 0 * p.val.2) / 2
      omega
    obtain ⟨n, hn⟩ := hpos_case (negOnePosPellFour d * p) hq_pos
    refine ⟨n, Or.inr ?_⟩
    calc p = (negOnePosPellFour d * negOnePosPellFour d) * p := by rw [hneg_sq, one_mul]
      _ = negOnePosPellFour d * (negOnePosPellFour d * p) := mul_assoc _ _ _
      _ = negOnePosPellFour d * p₀ ^ n := by rw [hn]
  · obtain ⟨n, hn⟩ := hpos_case p hgt
    exact ⟨n, Or.inl hn⟩

end TauCeti.QuadraticOrder

/-! ### General real quadratic order narrow class number formula -/

namespace TauCeti.QuadraticOrder

open _root_.NumberField _root_.NumberField.InfinitePlace
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauCeti.Multiquadratic (fundamentalDiscriminantChar)

/-- The real embedding `a + b ω ↦ a + b √d` of `QuadraticAlgebra ℚ (d : ℚ) 0` for `d ≥ 0`. -/
private noncomputable def posRealAlgHom {d : ℤ} (hd0 : 0 ≤ d) :
    QuadraticAlgebra ℚ (d : ℚ) 0 →ₐ[ℚ] ℝ :=
  QuadraticAlgebra.lift ⟨Real.sqrt (d : ℝ), by
    rw [Real.mul_self_sqrt (by exact_mod_cast hd0)]
    simp [Algebra.smul_def]⟩

private lemma posRealAlgHom_apply {d : ℤ} (hd0 : 0 ≤ d) (z : QuadraticAlgebra ℚ (d : ℚ) 0) :
    posRealAlgHom hd0 z = (z.re : ℝ) + (z.im : ℝ) * Real.sqrt (d : ℝ) := by
  simp [posRealAlgHom, QuadraticAlgebra.lift_apply_apply, Algebra.smul_def]

/-- The real infinite place of `QuadraticAlgebra ℚ (d : ℚ) 0` induced by `posRealAlgHom`. -/
private noncomputable def posInfinitePlace {d : ℤ} (hd0 : 0 ≤ d) [Fact (¬ IsSquare d)] :
    InfinitePlace (QuadraticAlgebra ℚ (d : ℚ) 0) :=
  InfinitePlace.mk (Complex.ofRealHom.comp (posRealAlgHom hd0).toRingHom)

private lemma isReal_posInfinitePlace {d : ℤ} (hd0 : 0 ≤ d) [Fact (¬ IsSquare d)] :
    (posInfinitePlace hd0).IsReal := by
  rw [posInfinitePlace, InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
  ext x
  simp

private lemma posInfinitePlace_apply {d : ℤ} (hd0 : 0 ≤ d) [Fact (¬ IsSquare d)]
    (z : QuadraticAlgebra ℚ (d : ℚ) 0) :
    posInfinitePlace hd0 z = |posRealAlgHom hd0 z| := by
  rw [posInfinitePlace, InfinitePlace.apply]
  simp [Real.norm_eq_abs]

/-- Canonical unit embedding `(toSubalgebra d hd)ˣ →* (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))ˣ`. -/
private noncomputable def toSubalgebraUnitsToRingOfIntegers
    (d : ℤ) (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)] :
    (toSubalgebra d hd)ˣ →* (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))ˣ :=
  (numberFieldOrder d hd).unitsToRingOfIntegers.comp
    (Units.map (Subalgebra.equivOfEq _ _ (numberFieldOrder_toSubalgebra d hd).symm).toMonoidHom)

private lemma coe_toSubalgebraUnitsToRingOfIntegers
    (d : ℤ) (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)] (ε : (toSubalgebra d hd)ˣ) :
    ((toSubalgebraUnitsToRingOfIntegers d hd ε : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) :
      QuadraticAlgebra ℚ (d : ℚ) 0) = (ε : toSubalgebra d hd) := by
  simp [toSubalgebraUnitsToRingOfIntegers]

private lemma range_toSubalgebraUnitsToRingOfIntegers
    (d : ℤ) (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)] :
    (toSubalgebraUnitsToRingOfIntegers d hd).range =
      (Units.map ((numberFieldOrder d hd).toRingOfIntegers.val :
        (numberFieldOrder d hd).toRingOfIntegers →* 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))).range := by
  rw [← (numberFieldOrder d hd).range_unitsToRingOfIntegers]
  ext u
  simp only [toSubalgebraUnitsToRingOfIntegers, MonoidHom.mem_range, MonoidHom.comp_apply]
  let e := Subalgebra.equivOfEq _ _ (numberFieldOrder_toSubalgebra d hd)
  refine ⟨fun ⟨ε, hε⟩ ↦ ⟨_, hε⟩, fun ⟨w, hw⟩ ↦ ⟨Units.map e.toMonoidHom w, ?_⟩⟩
  have hinv : Units.map (Subalgebra.equivOfEq _ _
      (numberFieldOrder_toSubalgebra d hd).symm).toMonoidHom (Units.map e.toMonoidHom w) = w :=
    Units.ext (Subtype.ext rfl)
  rwa [hinv]

private lemma mem_normUnits_ker_iff {K : Type*} [Field K] (u : (𝓞 K)ˣ) :
    u ∈ (TauCeti.Algebra.normUnits ℤ : (𝓞 K)ˣ →* ℤˣ).ker ↔
      _root_.Algebra.norm ℤ (u : 𝓞 K) = 1 := by
  rw [MonoidHom.mem_ker, Units.ext_iff, TauCeti.Algebra.coe_normUnits, Units.val_one]

private lemma closure_fundamentalUnit_sup_torsion_eq_inf_normOne
    (d : ℤ) (hpos : 0 < d) (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)] :
    Subgroup.closure ({(toSubalgebraUnitsToRingOfIntegers d hd
        (posPellFourMulEquivNormOneUnits d hd (fundamentalPellFourElem hpos Fact.out)).val)} :
        Set (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))ˣ) ⊔
      _root_.NumberField.Units.torsion (QuadraticAlgebra ℚ (d : ℚ) 0) =
      (Units.map ((numberFieldOrder d hd).toRingOfIntegers.val :
        (numberFieldOrder d hd).toRingOfIntegers →*
          𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))).range ⊓
        (TauCeti.Algebra.normUnits ℤ :
          (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))ˣ →* ℤˣ).ker := by
  set K := QuadraticAlgebra ℚ (d : ℚ) 0
  set O := numberFieldOrder d hd
  have hns : ¬ IsSquare d := Fact.out
  have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two (d : ℚ) 0
  have hw : (posInfinitePlace hpos.le).IsReal := isReal_posInfinitePlace hpos.le
  let p₀ : Pell.PosPellFourGroup d := fundamentalPellFourElem hpos hns
  let ε₀ : normOneUnits d hd := posPellFourMulEquivNormOneUnits d hd p₀
  let u₀ : (𝓞 K)ˣ := toSubalgebraUnitsToRingOfIntegers d hd ε₀.val
  set U : Subgroup (𝓞 K)ˣ :=
    (Units.map (O.toRingOfIntegers.val : O.toRingOfIntegers →* 𝓞 K)).range
  set N1 : Subgroup (𝓞 K)ˣ := (TauCeti.Algebra.normUnits ℤ : (𝓞 K)ˣ →* ℤˣ).ker
  have hU_eq : U = (toSubalgebraUnitsToRingOfIntegers d hd).range :=
    (range_toSubalgebraUnitsToRingOfIntegers d hd).symm
  have hneg1_units : toSubalgebraUnitsToRingOfIntegers d hd (-1) = (-1 : (𝓞 K)ˣ) := by
    apply Units.ext
    apply RingOfIntegers.coe_injective
    change ((toSubalgebraUnitsToRingOfIntegers d hd (-1) : 𝓞 K) : K) = ((-1 : (𝓞 K)ˣ) : K)
    rw [coe_toSubalgebraUnitsToRingOfIntegers]
    simp
  have hneg1_mem_U : (-1 : (𝓞 K)ˣ) ∈ U := hU_eq ▸ ⟨-1, hneg1_units⟩
  have hneg1_mem_N1 : (-1 : (𝓞 K)ˣ) ∈ N1 := by
    rw [show N1 = _ from rfl, mem_normUnits_ker_iff]
    have hq : (_root_.Algebra.norm ℤ ((-1 : (𝓞 K)ˣ) : 𝓞 K) : ℚ) = 1 := by
      rw [_root_.Algebra.coe_norm_int]
      have h1 : (((-1 : (𝓞 K)ˣ) : 𝓞 K) : K) = algebraMap ℚ K (-1) := by simp
      rw [h1, _root_.Algebra.norm_algebraMap, hK]
      norm_num
    exact_mod_cast hq
  have hnorm_coe : ∀ ε : (toSubalgebra d hd)ˣ,
      _root_.Algebra.norm ℤ ((toSubalgebraUnitsToRingOfIntegers d hd ε : (𝓞 K)ˣ) : 𝓞 K) =
        _root_.Algebra.norm ℤ (ε : toSubalgebra d hd) := fun ε ↦ by
    apply Int.cast_injective (α := ℚ)
    rw [_root_.Algebra.coe_norm_int, coe_toSubalgebraUnitsToRingOfIntegers]
    have hcoe := O.coe_norm_toSubalgebra
      (Subalgebra.equivOfEq _ _ (numberFieldOrder_toSubalgebra d hd).symm (ε : toSubalgebra d hd))
    rw [_root_.Algebra.norm_eq_of_algEquiv] at hcoe
    exact hcoe
  have hu₀_mem_UN : u₀ ∈ U ⊓ N1 := by
    refine ⟨hU_eq ▸ ⟨ε₀.val, rfl⟩, (mem_normUnits_ker_iff u₀).mpr ?_⟩
    rw [hnorm_coe]
    exact (mem_normOneUnits_iff d hd ε₀.val).mp ε₀.property
  apply le_antisymm
  · refine sup_le ((Subgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr hu₀_mem_UN)) ?_
    intro x hx
    have hnr : 0 < nrRealPlaces K := Nat.pos_of_ne_zero fun h0 ↦
      not_isReal_iff_isComplex.mpr ((isTotallyComplex_iff K).mp (nrRealPlaces_eq_zero_iff.mp h0) _)
        hw
    rcases _root_.NumberField.Units.torsion_eq_one_or_neg_one_of_nrRealPlaces_pos hnr ⟨x, hx⟩
      with h1 | h1
    · change x = 1 at h1; rw [h1]; exact one_mem _
    · change x = -1 at h1; rw [h1]; exact ⟨hneg1_mem_U, hneg1_mem_N1⟩
  · rintro u ⟨huU, huN1⟩
    rw [hU_eq] at huU
    obtain ⟨ε, rfl⟩ := huU
    have hε_norm : _root_.Algebra.norm ℤ (ε : toSubalgebra d hd) = 1 := by
      rw [← hnorm_coe]
      exact (mem_normUnits_ker_iff _).mp huN1
    let ε' : normOneUnits d hd := ⟨ε, (mem_normOneUnits_iff d hd ε).mpr hε_norm⟩
    let p : Pell.PosPellFourGroup d := (posPellFourMulEquivNormOneUnits d hd).symm ε'
    have hp_map : posPellFourMulEquivNormOneUnits d hd p = ε' :=
      (posPellFourMulEquivNormOneUnits d hd).apply_symm_apply ε'
    have hneg_map : (posPellFourMulEquivNormOneUnits d hd (negOnePosPellFour d) :
        (toSubalgebra d hd)ˣ) = -1 := by
      apply Units.ext; apply Subtype.ext
      rw [coe_posPellFourMulEquivNormOneUnits_apply]
      ext <;> simp [negOnePosPellFour, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    obtain ⟨n, hn | hn⟩ := posPellFourGroup_eq_zpow_or_neg_zpow hpos hns p
    · have hε_eq : ε = ε₀.val ^ n := by
        have := congrArg (fun x : normOneUnits d hd ↦ (x : (toSubalgebra d hd)ˣ))
          (by rw [← hp_map, hn, map_zpow] : posPellFourMulEquivNormOneUnits d hd p₀ ^ n = ε')
        simpa [ε₀] using this.symm
      rw [hε_eq, map_zpow]
      exact Subgroup.mem_sup_left
        (Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_singleton _)) n)
    · have hε_eq : ε = (-1) * ε₀.val ^ n := by
        have := congrArg (fun x : normOneUnits d hd ↦ (x : (toSubalgebra d hd)ˣ))
          (by rw [← hp_map, hn, map_mul, map_zpow] :
            posPellFourMulEquivNormOneUnits d hd (negOnePosPellFour d) *
              posPellFourMulEquivNormOneUnits d hd p₀ ^ n = ε')
        simpa [ε₀, hneg_map] using this.symm
      have hneg1_tor : (-1 : (𝓞 K)ˣ) ∈ _root_.NumberField.Units.torsion K :=
        isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by norm_num⟩
      rw [hε_eq, map_mul, hneg1_units, map_zpow]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hneg1_tor)
        (Subgroup.mem_sup_left
          (Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_singleton _)) n))

/-- Index-cancellation identity for any real quadratic order of discriminant `d > 0`:
`|NarrowPic O_d| * log ε_d = 2 * |Pic O_d| * [(𝓞 K)ˣ : O_dˣ] * R_K`. -/
private theorem card_narrowPic_mul_log_eq_two_mul_card_pic_mul_index_mul_regulator
    (d : ℤ) (hpos : 0 < d) (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)] :
    (Nat.card (NarrowPic (numberFieldOrder d hd)) : ℝ) * Real.log (fundamentalPellUnit d) =
      2 * (Nat.card (Pic (numberFieldOrder d hd)) : ℝ) *
        ((Units.map ((numberFieldOrder d hd).toRingOfIntegers.val :
          (numberFieldOrder d hd).toRingOfIntegers →*
            𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))).range.index : ℝ) *
        _root_.NumberField.Units.regulator (QuadraticAlgebra ℚ (d : ℚ) 0) := by
  set K := QuadraticAlgebra ℚ (d : ℚ) 0
  set O := numberFieldOrder d hd
  have hns : ¬ IsSquare d := Fact.out
  have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two (d : ℚ) 0
  have hw : (posInfinitePlace hpos.le).IsReal := isReal_posInfinitePlace hpos.le
  have hrank : _root_.NumberField.Units.rank K = 1 :=
    _root_.NumberField.Units.rank_eq_one_of_finrank_eq_two_of_isReal hK hw
  have hDpos : 0 < _root_.NumberField.discr K := by
    have hD_eq := O.discr_eq_index_sq_mul
    rw [numberFieldOrder_discr] at hD_eq
    have hidx : (0 : ℤ) < (O.index : ℤ) ^ 2 :=
      pow_pos (by exact_mod_cast Nat.pos_of_ne_zero O.index_ne_zero) 2
    nlinarith
  let p₀ : Pell.PosPellFourGroup d := fundamentalPellFourElem hpos hns
  let ε₀ : normOneUnits d hd := posPellFourMulEquivNormOneUnits d hd p₀
  let u₀ : (𝓞 K)ˣ := toSubalgebraUnitsToRingOfIntegers d hd ε₀.val
  have hu₀_coe : ((u₀ : 𝓞 K) : K) =
      ⟨(fundamentalPellT d : ℚ) / 2, (fundamentalPellU d : ℚ) / 2⟩ := by
    rw [coe_toSubalgebraUnitsToRingOfIntegers]
    exact coe_posPellFourMulEquivNormOneUnits_apply d hd p₀
  have hu₀_real : posRealAlgHom hpos.le ((u₀ : 𝓞 K) : K) = fundamentalPellUnit d := by
    rw [hu₀_coe, posRealAlgHom_apply, fundamentalPellUnit_def]; push_cast; ring
  have hε_gt : 1 < fundamentalPellUnit d := one_lt_fundamentalPellUnit hpos hns
  have hlog_u₀ : Real.log (fundamentalPellUnit d) =
      ((Subgroup.closure {u₀} ⊔ _root_.NumberField.Units.torsion K).index : ℝ) *
        _root_.NumberField.Units.regulator K := by
    have hreg := TauCeti.NumberField.Units.mult_abs_log_eq_index_mul_regulator hrank u₀
      (posInfinitePlace hpos.le)
    rw [hw.mult_eq_one, Nat.cast_one, one_mul] at hreg
    have hval : (posInfinitePlace hpos.le) ((u₀ : 𝓞 K) : K) = fundamentalPellUnit d := by
      rw [posInfinitePlace_apply, hu₀_real, abs_of_pos (lt_trans zero_lt_one hε_gt)]
    rw [hval, abs_of_pos (Real.log_pos hε_gt)] at hreg
    exact hreg
  set U : Subgroup (𝓞 K)ˣ :=
    (Units.map (O.toRingOfIntegers.val : O.toRingOfIntegers →* 𝓞 K)).range
  set N1 : Subgroup (𝓞 K)ˣ := (TauCeti.Algebra.normUnits ℤ : (𝓞 K)ˣ →* ℤˣ).ker
  have hsub_eq : Subgroup.closure {u₀} ⊔ _root_.NumberField.Units.torsion K = U ⊓ N1 :=
    closure_fundamentalUnit_sup_torsion_eq_inf_normOne d hpos hd
  have hcancel : Nat.card (NarrowPic O) * (U ⊓ N1).index = 2 * Nat.card (Pic O) * U.index := by
    by_cases hneg : O.HasNegOneNormUnit
    · have hcard : Nat.card (NarrowPic O) = Nat.card (Pic O) :=
        (card_narrowPic_eq_card_pic_iff_hasNegOneNormUnit hK hDpos O).mpr hneg
      have hrel : (U ⊓ N1).relIndex U = 2 := by
        rw [Subgroup.inf_relIndex_left, Subgroup.relIndex_eq_two_iff_exists_notMem_and]
        obtain ⟨u₁, hu₁, hnorm₁⟩ := O.hasNegOneNormUnit_iff_mem_range_unitsMap.mp hneg
        refine ⟨u₁, hu₁, fun h ↦ by linarith [(mem_normUnits_ker_iff u₁).mp h], fun b _ ↦ ?_⟩
        rcases Int.isUnit_iff.mp (b.isUnit.map (_root_.Algebra.norm ℤ : 𝓞 K →* ℤ)) with hb | hb
        · exact Or.inr ((mem_normUnits_ker_iff b).mpr hb)
        · exact Or.inl ((mem_normUnits_ker_iff (b * u₁)).mpr (by
            rw [Units.val_mul, map_mul, hb, hnorm₁]; rfl))
      have hidx : (U ⊓ N1).index = 2 * U.index := by
        rw [← Subgroup.relIndex_mul_index (inf_le_left : U ⊓ N1 ≤ U), hrel]
      rw [hcard, hidx]; ring
    · have hcard : Nat.card (NarrowPic O) = 2 * Nat.card (Pic O) :=
        card_narrowPic_eq_two_mul_card_pic hK hDpos O hneg
      have hUN1 : U ≤ N1 := fun u hu ↦ (mem_normUnits_ker_iff u).mpr <|
        (Int.isUnit_iff.mp (u.isUnit.map (_root_.Algebra.norm ℤ : 𝓞 K →* ℤ))).resolve_right
          fun h1 ↦ hneg (O.hasNegOneNormUnit_iff_mem_range_unitsMap.mpr ⟨u, hu, h1⟩)
      rw [inf_eq_left.mpr hUN1, hcard]
  have hcancel_r : (Nat.card (NarrowPic O) : ℝ) * ((U ⊓ N1).index : ℝ) =
      2 * (Nat.card (Pic O) : ℝ) * (U.index : ℝ) := by
    exact_mod_cast hcancel
  rw [hlog_u₀, hsub_eq, ← mul_assoc, hcancel_r]

/-- For a positive nonsquare discriminant `d = f ^ 2 * D` with fundamental discriminant `D` and
conductor `f ≥ 1`, the value at `s = 1` of the `L`-function of the Kronecker character `χ_d`
equals `L(1, χ_D) * ∏_{p ∣ f} (1 - χ_D(p) / p)`. -/
theorem LFunction_kroneckerChar_one_eq_mul_prod
    {d D : ℤ} {f : ℕ} [NeZero d.natAbs] [NeZero D.natAbs]
    (hpos : 0 < d) (hd : d % 4 = 0 ∨ d % 4 = 1) (hns : ¬ IsSquare d)
    (hD : D.IsFundamentalDiscr) (hf : 0 < f) (hdecomp : d = (f : ℤ) ^ 2 * D) :
    DirichletCharacter.LFunction (TauCeti.kroneckerChar ℂ d hd hpos.ne') 1 =
      DirichletCharacter.LFunction
          ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ)) 1 *
        ∏ p ∈ f.primeFactors,
          (1 - ((fundamentalDiscriminantChar D hD p : ℤ) : ℂ) / (p : ℂ)) := by
  have hD_mod : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4] := hD.emod_four_eq_zero_or_one
  have hf_ne : (f : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hf.ne'
  have hdiv : D.natAbs ∣ d.natAbs := by
    rw [hdecomp, Int.natAbs_mul, Int.natAbs_pow]
    exact dvd_mul_left _ _
  have hchar_D : TauCeti.kroneckerChar ℂ D hD_mod hD.ne_zero =
      (fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ) := by
    refine MulChar.ext' fun x ↦ ?_
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
    rw [MulChar.ringHomComp_apply, Int.coe_castRingHom, TauCeti.kroneckerChar_intCast,
      TauCeti.Multiquadratic.fundamentalDiscriminantChar_intCast]
  have hchange : DirichletCharacter.changeLevel hdiv (TauCeti.kroneckerChar ℂ D hD_mod hD.ne_zero) =
      TauCeti.kroneckerChar ℂ d hd hpos.ne' := by
    subst hdecomp
    exact TauCeti.changeLevel_kroneckerChar_sq_mul (R := ℂ) hD_mod hD.ne_zero hf_ne
  have hD1 : D ≠ 1 := by
    rintro rfl
    exact hns ⟨(f : ℤ), by rw [hdecomp, mul_one, sq]⟩
  have hne_one : TauCeti.kroneckerChar ℂ D hD_mod hD.ne_zero ≠ 1 := by
    intro h1
    apply TauCeti.Multiquadratic.fundamentalDiscriminantChar_ne_one hD hD1
    refine MulChar.ext' fun x ↦ ?_
    apply Int.cast_injective (α := ℂ)
    have hx := congrArg (fun χ : DirichletCharacter ℂ D.natAbs ↦ χ x) (hchar_D.symm.trans h1)
    rw [MulChar.ringHomComp_apply, Int.coe_castRingHom] at hx
    by_cases hu : IsUnit x
    · rw [hx, MulChar.one_apply hu, MulChar.one_apply hu, Int.cast_one]
    · rw [hx, MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu, Int.cast_zero]
  rw [← hchange, DirichletCharacter.LFunction_changeLevel hdiv _ (Or.inl hne_one), hchar_D]
  congr 1
  have hsub : f.primeFactors ⊆ d.natAbs.primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    refine ⟨hp.1, ?_, Int.natAbs_ne_zero.mpr hpos.ne'⟩
    rw [hdecomp, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact dvd_mul_of_dvd_left (dvd_pow hp.2.1 two_ne_zero) _
  rw [← Finset.prod_subset hsub]
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [Complex.cpow_neg_one, MulChar.ringHomComp_apply, Int.coe_castRingHom, div_eq_mul_inv]
  · intro p hp hpf
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ d.natAbs := Nat.dvd_of_mem_primeFactors hp
    have hpf_ndvd : ¬ p ∣ f := fun h ↦ hpf (Nat.mem_primeFactors.mpr ⟨hp_prime, h, hf.ne'⟩)
    rw [hdecomp, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hpd
    have hpD : p ∣ D.natAbs := (hp_prime.dvd_mul.mp hpd).resolve_left
      (fun h ↦ hpf_ndvd (hp_prime.dvd_of_dvd_pow h))
    have hnu : ¬ IsUnit (p : ZMod D.natAbs) := by
      rw [ZMod.isUnit_iff_coprime]
      intro hcop
      exact hp_prime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpD)
    rw [MulChar.map_nonunit _ hnu, zero_mul, sub_zero]

/-- **Analytic narrow class number formula for a real quadratic order** in terms of `NarrowPic`:
for every positive nonsquare discriminant `d ≡ 0, 1 (mod 4)`,
`|NarrowPic O_d| * log ε_d = √d * L(1, χ_{D_K}) * ∏_{p ∣ f} (1 - χ_{D_K}(p) / p)`. -/
theorem card_narrowPic_mul_log_fundamentalPellUnit_eq
    (d : ℤ) (hpos : 0 < d) (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)] :
    let K := QuadraticAlgebra ℚ (d : ℚ) 0
    let hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two (d : ℚ) 0
    (Nat.card (NarrowPic (numberFieldOrder d hd)) : ℂ) * (Real.log (fundamentalPellUnit d) : ℂ) =
      (Real.sqrt (d : ℝ) : ℂ) *
        (DirichletCharacter.LFunction
            ((fundamentalDiscriminantChar (_root_.NumberField.discr K)
              (@QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩)).ringHomComp
                (Int.castRingHom ℂ)) 1 *
          ∏ p ∈ d.conductorPart.primeFactors,
            (1 - ((fundamentalDiscriminantChar (_root_.NumberField.discr K)
              (@QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩) p : ℤ) : ℂ) / (p : ℂ))) := by
  intro K hK
  let O := numberFieldOrder d hd
  let f : ℕ := d.conductorPart
  have hf_pos : 0 < f := Int.conductorPart_pos hd hpos.ne'
  have : NeZero f := ⟨hf_pos.ne'⟩
  have hO_eq : O = intAddMulOrder K f := numberFieldOrder_eq_intAddMulOrder d hd
  have hD_pos : 0 < _root_.NumberField.discr K := by
    have hD_eq := O.discr_eq_index_sq_mul
    rw [numberFieldOrder_discr] at hD_eq
    have hidx : (0 : ℤ) < (O.index : ℤ) ^ 2 :=
      pow_pos (by exact_mod_cast Nat.pos_of_ne_zero O.index_ne_zero) 2
    nlinarith
  -- Step 1: NarrowPic × log ε_d = 2 × Pic × unitIndex × regulator.
  have hstep1 : (Nat.card (NarrowPic O) : ℂ) * (Real.log (fundamentalPellUnit d) : ℂ) =
      2 * (Nat.card (Pic O) : ℂ) *
        ((Units.map (O.toRingOfIntegers.val : O.toRingOfIntegers →* 𝓞 K)).range.index : ℂ) *
        (_root_.NumberField.Units.regulator K : ℂ) := by
    exact_mod_cast card_narrowPic_mul_log_eq_two_mul_card_pic_mul_index_mul_regulator d hpos hd
  -- Step 2: Pic × unitIndex = classNumber × f × ∏_{p ∣ f} (1 - χ_D(p) / p).
  have hstep2 : (Nat.card (Pic O) : ℂ) *
        ((Units.map (O.toRingOfIntegers.val : O.toRingOfIntegers →* 𝓞 K)).range.index : ℂ) =
      (_root_.NumberField.classNumber K : ℂ) * (f : ℂ) *
        ∏ p ∈ f.primeFactors,
          (1 - ((fundamentalDiscriminantChar (_root_.NumberField.discr K)
            (@QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩) p : ℤ) : ℂ) / (p : ℂ)) := by
    rw [hO_eq]
    have hpic := card_pic_intAddMulOrder_eq (F := ℂ) hK f
    have hI : ((Units.map ((intAddMulOrder K f).toRingOfIntegers.val :
        (intAddMulOrder K f).toRingOfIntegers →* 𝓞 K)).range.index : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (intAddMulOrder K f).index_range_unitsMap_ne_zero
    have hcl : Nat.card (ClassGroup (𝓞 K)) = _root_.NumberField.classNumber K :=
      Nat.card_eq_fintype_card
    rw [hpic, hcl]
    field_simp [hI]
  -- Step 3: 2 × classNumber × regulator = √(discr K) × L(1, χ_D).
  have hstep3 : 2 * (_root_.NumberField.classNumber K : ℂ) *
        (_root_.NumberField.Units.regulator K : ℂ) =
      (Real.sqrt (_root_.NumberField.discr K : ℝ) : ℂ) *
        DirichletCharacter.LFunction
          ((fundamentalDiscriminantChar (_root_.NumberField.discr K)
            (@QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩)).ringHomComp
              (Int.castRingHom ℂ)) 1 := by
    have : IsTotallyReal K := IsTotallyReal.of_zero_lt_discr hD_pos (by omega)
    have h := TauCeti.NumberField.classNumber_mul_regulator_eq_LFunction_one hK
    rw [abs_of_pos (by exact_mod_cast hD_pos : (0 : ℝ) < _root_.NumberField.discr K)] at h
    linear_combination 2 * h
  -- Step 4: f * √(discr K) = √d.
  have hsqrt : (f : ℂ) * (Real.sqrt (_root_.NumberField.discr K : ℝ) : ℂ) =
      (Real.sqrt (d : ℝ) : ℂ) := by
    have hd_eq : (d : ℝ) = (f : ℝ) ^ 2 * (_root_.NumberField.discr K : ℝ) := by
      have h1 : d = (f : ℤ) ^ 2 * _root_.NumberField.discr K := by
        rw [discr_quadraticAlgebra_eq_fundamentalDiscrPart d hd]
        exact Int.eq_conductorPart_sq_mul_fundamentalDiscrPart hd hpos.ne'
      exact_mod_cast h1
    have hreal : (f : ℝ) * Real.sqrt (_root_.NumberField.discr K : ℝ) = Real.sqrt (d : ℝ) := by
      rw [hd_eq, Real.sqrt_mul (sq_nonneg (f : ℝ)), Real.sqrt_sq (Nat.cast_nonneg f)]
    exact_mod_cast hreal
  -- Combine all four steps.
  calc (Nat.card (NarrowPic O) : ℂ) * (Real.log (fundamentalPellUnit d) : ℂ)
      = 2 * ((Nat.card (Pic O) : ℂ) *
          ((Units.map (O.toRingOfIntegers.val : O.toRingOfIntegers →* 𝓞 K)).range.index : ℂ)) *
          (_root_.NumberField.Units.regulator K : ℂ) := by rw [hstep1]; ring
    _ = ((f : ℂ) * (2 * (_root_.NumberField.classNumber K : ℂ) *
          (_root_.NumberField.Units.regulator K : ℂ))) *
          ∏ p ∈ f.primeFactors,
            (1 - ((fundamentalDiscriminantChar (_root_.NumberField.discr K)
              (@QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩) p : ℤ) : ℂ) / (p : ℂ)) := by
        rw [hstep2]; ring
    _ = ((f : ℂ) * (Real.sqrt (_root_.NumberField.discr K : ℝ) : ℂ)) *
          (DirichletCharacter.LFunction
              ((fundamentalDiscriminantChar (_root_.NumberField.discr K)
                (@QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩)).ringHomComp
                  (Int.castRingHom ℂ)) 1 *
            ∏ p ∈ f.primeFactors,
              (1 - ((fundamentalDiscriminantChar (_root_.NumberField.discr K)
                (@QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩) p : ℤ) : ℂ) / (p : ℂ))) := by
        rw [hstep3]; ring
    _ = _ := by rw [hsqrt]

/-- **Analytic narrow class number formula for primitive binary quadratic forms (factored form).**
For every positive nonsquare discriminant `d = f ^ 2 * D` with fundamental discriminant `D` and
conductor `f ≥ 1`,
`h⁺(d) * log ε_d = √d * L(1, χ_D) * ∏_{p ∣ f} (1 - χ_D(p) / p)`,
where `h⁺(d)` is the number of `SL(2, ℤ)`-proper equivalence classes of primitive binary quadratic
forms of discriminant `d`. -/
theorem narrowClassNumber_mul_log_fundamentalPellUnit_eq
    {d D : ℤ} {f : ℕ} [NeZero D.natAbs]
    (hpos : 0 < d) (hns : ¬ IsSquare d)
    (hD : D.IsFundamentalDiscr) (hf : 0 < f) (hdecomp : d = (f : ℤ) ^ 2 * D) :
    (Nat.card (MulAction.orbitRel.Quotient SL(2, ℤ)
        (TauCeti.BinaryQuadraticForm.primitiveForms d)) : ℂ) *
      (Real.log (fundamentalPellUnit d) : ℂ) =
    (Real.sqrt (d : ℝ) : ℂ) *
      (DirichletCharacter.LFunction
          ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ)) 1 *
        ∏ p ∈ f.primeFactors,
          (1 - ((fundamentalDiscriminantChar D hD p : ℤ) : ℂ) / (p : ℂ))) := by
  have hd : d % 4 = 0 ∨ d % 4 = 1 := by
    rw [hdecomp]
    exact hD.isQuadraticDiscr.sq_mul f
  have : Fact (¬ IsSquare d) := ⟨hns⟩
  have hcard : Nat.card (MulAction.orbitRel.Quotient SL(2, ℤ)
        (TauCeti.BinaryQuadraticForm.primitiveForms d)) =
      Nat.card (NarrowPic (numberFieldOrder d hd)) :=
    Nat.card_congr (TauCeti.BinaryQuadraticForm.properClassEquivNarrowPic d hd hpos)
  obtain ⟨hD_eq, hf_eq⟩ := Int.eq_fundamentalDiscrPart_and_conductorPart_of_eq hD hf hdecomp
  have hD_field : _root_.NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0) = D :=
    (discr_quadraticAlgebra_eq_fundamentalDiscrPart d hd).trans hD_eq.symm
  have hmain := card_narrowPic_mul_log_fundamentalPellUnit_eq d hpos hd
  dsimp only at hmain
  rw [hcard, hmain]
  congr 1
  have hcast_eq :
      ∀ (D₁ D₂ : ℤ) (h₁ : D₁.IsFundamentalDiscr) (h₂ : D₂.IsFundamentalDiscr)
        [NeZero D₁.natAbs] [NeZero D₂.natAbs], D₁ = D₂ →
        DirichletCharacter.LFunction
            ((fundamentalDiscriminantChar D₁ h₁).ringHomComp (Int.castRingHom ℂ)) 1 *
          ∏ p ∈ d.conductorPart.primeFactors,
            (1 - ((fundamentalDiscriminantChar D₁ h₁ p : ℤ) : ℂ) / (p : ℂ)) =
        DirichletCharacter.LFunction
            ((fundamentalDiscriminantChar D₂ h₂).ringHomComp (Int.castRingHom ℂ)) 1 *
          ∏ p ∈ f.primeFactors,
            (1 - ((fundamentalDiscriminantChar D₂ h₂ p : ℤ) : ℂ) / (p : ℂ)) := by
    rintro D₁ _ h₁ h₂ _ _ rfl
    rw [hf_eq]
  exact hcast_eq _ D _ hD hD_field

/-- **Analytic narrow class number formula for real quadratic orders in Kronecker character form.**
For every positive nonsquare discriminant `d ≡ 0, 1 (mod 4)`,
`h⁺(d) * log ε_d = √d * L(1, χ_d)`,
where `χ_d = TauCeti.kroneckerChar ℂ d` is the quadratic Kronecker character of discriminant `d`. -/
theorem narrowClassNumber_mul_log_fundamentalPellUnit_eq_kroneckerChar
    {d : ℤ} [NeZero d.natAbs] (hpos : 0 < d) (hd : d % 4 = 0 ∨ d % 4 = 1) (hns : ¬ IsSquare d) :
    (Nat.card (MulAction.orbitRel.Quotient SL(2, ℤ)
        (TauCeti.BinaryQuadraticForm.primitiveForms d)) : ℂ) *
      (Real.log (fundamentalPellUnit d) : ℂ) =
    (Real.sqrt (d : ℝ) : ℂ) *
      DirichletCharacter.LFunction (TauCeti.kroneckerChar ℂ d hd hpos.ne') 1 := by
  have hD : d.fundamentalDiscrPart.IsFundamentalDiscr :=
    Int.isFundamentalDiscr_fundamentalDiscrPart hpos.ne'
  have : NeZero d.fundamentalDiscrPart.natAbs := ⟨Int.natAbs_ne_zero.mpr hD.ne_zero⟩
  have hf : 0 < d.conductorPart := Int.conductorPart_pos hd hpos.ne'
  have hdecomp : d = (d.conductorPart : ℤ) ^ 2 * d.fundamentalDiscrPart :=
    Int.eq_conductorPart_sq_mul_fundamentalDiscrPart hd hpos.ne'
  rw [LFunction_kroneckerChar_one_eq_mul_prod hpos hd hns hD hf hdecomp]
  exact narrowClassNumber_mul_log_fundamentalPellUnit_eq hpos hns hD hf hdecomp

/-! ### Concrete benchmark evaluations -/

private lemma fundamentalPellUnit_eq_of_u_eq {d : ℤ} {u t : ℕ}
    (hu : fundamentalPellU d = u) (ht : 4 + d.toNat * u ^ 2 = t * t) :
    fundamentalPellUnit d = ((t : ℝ) + (u : ℝ) * Real.sqrt (d : ℝ)) / 2 := by
  rw [fundamentalPellUnit_def, fundamentalPellT_def, hu, ht, Nat.sqrt_eq]

/-- Benchmark at fundamental discriminant `d = 5`: `fundamentalPellUnit 5 = (3 + √5) / 2`. -/
theorem fundamentalPellUnit_five : fundamentalPellUnit 5 = (3 + Real.sqrt 5) / 2 := by
  have hns : ¬ IsSquare (5 : ℤ) :=
    (Int.prime_iff_natAbs_prime.mpr (by decide)).not_isSquare
  have hu_le := fundamentalPellU_le (u := 1) (by decide) hns ⟨by decide, 3, by decide, by decide⟩
  have hu_pos := fundamentalPellU_pos (by decide) hns
  rw [fundamentalPellUnit_eq_of_u_eq (u := 1) (t := 3) (by omega) (by decide)]
  norm_num

/-- Benchmark at fundamental discriminant `d = 12`: `fundamentalPellUnit 12 = 2 + √3`. -/
theorem fundamentalPellUnit_twelve : fundamentalPellUnit 12 = 2 + Real.sqrt 3 := by
  have hns : ¬ IsSquare (12 : ℤ) := fun ⟨k, hk⟩ ↦
    (by decide : ∀ a : ZMod 5, a * a ≠ 12) (k : ZMod 5)
      (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 5) hk.symm)
  have hu_le := fundamentalPellU_le (u := 1) (by decide) hns ⟨by decide, 4, by decide, by decide⟩
  have hu_pos := fundamentalPellU_pos (by decide) hns
  have hsqrt : Real.sqrt (12 : ℝ) = 2 * Real.sqrt 3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [fundamentalPellUnit_eq_of_u_eq (u := 1) (t := 4) (by omega) (by decide)]
  push_cast; rw [hsqrt]; ring

/-- Benchmark at non-fundamental discriminant `d = 20 = 2 ^ 2 * 5`:
`fundamentalPellUnit 20 = 9 + 4 * √5`. -/
theorem fundamentalPellUnit_twenty : fundamentalPellUnit 20 = 9 + 4 * Real.sqrt 5 := by
  have hns : ¬ IsSquare (20 : ℤ) := fun ⟨k, hk⟩ ↦
    (by decide : ∀ a : ZMod 3, a * a ≠ 20) (k : ZMod 3)
      (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 3) hk.symm)
  have hu_le := fundamentalPellU_le (u := 4) (by decide) hns ⟨by decide, 18, by decide, by decide⟩
  have hu_pos := fundamentalPellU_pos (by decide) hns
  have hu_eq : fundamentalPellU 20 = 4 := by
    have hspec := fundamentalPellU_spec (by decide) hns
    by_contra hne
    have hcase : fundamentalPellU 20 = 1 ∨ fundamentalPellU 20 = 2 ∨ fundamentalPellU 20 = 3 := by
      omega
    obtain ⟨_, t, _, ht⟩ := hspec
    rcases hcase with h | h | h <;> rw [h] at ht <;> push_cast at ht
    · rcases (by omega : (t : ℤ) ≤ 4 ∨ 5 ≤ t) with h' | h' <;> nlinarith
    · rcases (by omega : (t : ℤ) ≤ 9 ∨ 10 ≤ t) with h' | h' <;> nlinarith
    · rcases (by omega : (t : ℤ) ≤ 13 ∨ 14 ≤ t) with h' | h' <;> nlinarith
  have hsqrt : Real.sqrt (20 : ℝ) = 2 * Real.sqrt 5 := by
    rw [show (20 : ℝ) = 2 ^ 2 * 5 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [fundamentalPellUnit_eq_of_u_eq (u := 4) (t := 18) hu_eq (by decide)]
  push_cast; rw [hsqrt]; ring

end TauCeti.QuadraticOrder
