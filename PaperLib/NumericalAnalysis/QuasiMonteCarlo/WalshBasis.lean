module

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.DickWeight
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Base-`b` Walsh Basis Functions, Orthonormality, and Dirichlet Kernel

This module defines univariate and multivariate base-`b` Walsh functions on the unit cube
`[0, 1)^s`, establishes their unit modulus, cell constancy on `b`-adic intervals, orthonormality
on `[0, 1]`, and the base-`b` Dirichlet kernel identity.

## Main declarations

- `QMC.walshRoot`, `QMC.walsh`, `QMC.walshMulti`: univariate and multivariate base-`b` Walsh
  functions.
- `QMC.unitCube`, `QMC.halfOpenUnitCube`, `QMC.walshCoeff`, `QMC.walshCoeffMulti`: unit cubes and
  Walsh coefficients.
- `QMC.walsh_orthonormal`, `QMC.sum_walsh_dirichletKernel`: orthonormality and Dirichlet kernel.
- `QMC.intervalIntegral_unit_eq_sum`, `QMC.intervalIntegrable_walsh`: `b`-adic interval splitting
  and integrability of Walsh functions.

## References

* Fabian Rohner, Christoph Schwab, *Higher-Order QMC $hp$-FEM UQ for Singular Perturbation:
  Reaction-Diffusion with Gevrey-Parametric Reaction Coefficient*, arXiv:2610.39738 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory Set

namespace QMC

/-- Primitive `b`-th root of unity `exp(2πi / b)` used to define base-`b` Walsh functions. -/
noncomputable def walshRoot (b : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (b : ℂ))

/-- The `k`-th univariate base-`b` Walsh function evaluated at `x ∈ ℝ`. -/
noncomputable def walsh (b k : ℕ) (x : ℝ) : ℂ :=
  ∏ j ∈ Finset.range (digitLen b k), walshRoot b ^ (digit b k j * realDigit b x j)

/-- The `k`-th `s`-dimensional tensor-product base-`b` Walsh function. -/
noncomputable def walshMulti (b : ℕ) {s : ℕ} (k : Fin s → ℕ) (x : Fin s → ℝ) : ℂ :=
  ∏ j : Fin s, walsh b (k j) (x j)

/-- The closed `s`-dimensional unit cube `[0, 1]^s`. -/
def unitCube (s : ℕ) : Set (Fin s → ℝ) :=
  Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1)

/-- The half-open `s`-dimensional unit cube `[0, 1)^s`. -/
def halfOpenUnitCube (s : ℕ) : Set (Fin s → ℝ) :=
  Set.pi Set.univ (fun _ ↦ Set.Ico (0 : ℝ) 1)

/-- The `k`-th univariate base-`b` Walsh coefficient `∫_0^1 f(x) conj(wal_k(x)) dx`. -/
noncomputable def walshCoeff (b k : ℕ) (f : ℝ → ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..1, (f x : ℂ) * star (walsh b k x)

/-- The `k`-th multivariate base-`b` Walsh coefficient on `[0, 1]^s`. -/
noncomputable def walshCoeffMulti (b : ℕ) {s : ℕ} (k : Fin s → ℕ) (F : (Fin s → ℝ) → ℝ) : ℂ :=
  ∫ x in unitCube s, (F x : ℂ) * star (walshMulti b k x)

lemma walshRoot_def (b : ℕ) : walshRoot b = Complex.exp (2 * Real.pi * Complex.I / (b : ℂ)) := rfl

lemma walsh_def (b k : ℕ) (x : ℝ) :
    walsh b k x =
      ∏ j ∈ Finset.range (digitLen b k), walshRoot b ^ (digit b k j * realDigit b x j) := rfl

lemma walshMulti_def (b : ℕ) {s : ℕ} (k : Fin s → ℕ) (x : Fin s → ℝ) :
    walshMulti b k x = ∏ j : Fin s, walsh b (k j) (x j) := rfl

lemma unitCube_def (s : ℕ) : unitCube s = Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1) := rfl

lemma halfOpenUnitCube_def (s : ℕ) :
    halfOpenUnitCube s = Set.pi Set.univ (fun _ ↦ Set.Ico (0 : ℝ) 1) := rfl

lemma walshCoeff_def (b k : ℕ) (f : ℝ → ℝ) :
    walshCoeff b k f = ∫ x in (0 : ℝ)..1, (f x : ℂ) * star (walsh b k x) := rfl

lemma walshCoeffMulti_def (b : ℕ) {s : ℕ} (k : Fin s → ℕ) (F : (Fin s → ℝ) → ℝ) :
    walshCoeffMulti b k F = ∫ x in unitCube s, (F x : ℂ) * star (walshMulti b k x) := rfl

@[simp, grind =]
lemma walsh_zero (b : ℕ) (x : ℝ) : walsh b 0 x = 1 := by simp [walsh]

@[simp, grind =]
lemma walshMulti_zero (b : ℕ) {s : ℕ} (x : Fin s → ℝ) : walshMulti b (0 : Fin s → ℕ) x = 1 := by
  simp [walshMulti]

lemma walshMulti_cons (b : ℕ) {s : ℕ} (k₀ : ℕ) (k' : Fin s → ℕ) (t : ℝ) (y : Fin s → ℝ) :
    walshMulti b (Fin.cons k₀ k') (Fin.cons t y) = walsh b k₀ t * walshMulti b k' y := by
  simp [walshMulti, Fin.prod_univ_succ]

lemma walshCoeff_zero (b : ℕ) (f : ℝ → ℝ) :
    walshCoeff b 0 f = ∫ x in (0 : ℝ)..1, (f x : ℂ) := by
  simp [walshCoeff]

lemma walshCoeffMulti_zero (b : ℕ) {s : ℕ} (F : (Fin s → ℝ) → ℝ) :
    walshCoeffMulti b (0 : Fin s → ℕ) F = ∫ x in unitCube s, (F x : ℂ) := by
  simp [walshCoeffMulti]

lemma norm_walshRoot (b : ℕ) : ‖walshRoot b‖ = 1 := by
  rw [walshRoot, show (2 * Real.pi * Complex.I / (b : ℂ)) =
      ((2 * Real.pi / (b : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma norm_walsh (b k : ℕ) (x : ℝ) : ‖walsh b k x‖ = 1 := by
  rw [walsh, norm_prod]
  exact Finset.prod_eq_one fun j _ ↦ by simp [norm_walshRoot]

lemma norm_walshMulti (b : ℕ) {s : ℕ} (k : Fin s → ℕ) (x : Fin s → ℝ) :
    ‖walshMulti b k x‖ = 1 := by
  rw [walshMulti, norm_prod]
  exact Finset.prod_eq_one fun j _ ↦ norm_walsh b (k j) (x j)

lemma walshRoot_pow_self {b : ℕ} (hb : 0 < b) : walshRoot b ^ b = 1 := by
  rw [walshRoot, ← Complex.exp_natCast_mul]
  have hb0 : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
  rw [show (b : ℂ) * (2 * Real.pi * Complex.I / (b : ℂ)) = 2 * Real.pi * Complex.I by field_simp]
  exact Complex.exp_two_pi_mul_I

lemma walshRoot_pow_mod {b : ℕ} (hb : 0 < b) (n : ℕ) :
    walshRoot b ^ (n % b) = walshRoot b ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n b, pow_add, pow_mul, walshRoot_pow_self hb, one_pow, one_mul]

lemma walshRoot_pow_ne_one {b r : ℕ} (hr0 : 0 < r) (hrb : r < b) :
    walshRoot b ^ r ≠ 1 := by
  rw [walshRoot, ← Complex.exp_natCast_mul]
  intro h
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h
  have hb0 : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero
  have h1 : (r : ℂ) = (m : ℂ) * (b : ℂ) := by
    have := congr_arg (· * (b : ℂ)) hm
    field_simp at this
    exact this.trans (mul_comm _ _)
  have h2 : (r : ℤ) = m * (b : ℤ) := by exact_mod_cast h1
  have hm0 : 0 < m := by nlinarith
  nlinarith

lemma sum_walshRoot_pow {b m : ℕ} (hb : 0 < b) :
    ∑ r ∈ Finset.range b, (walshRoot b ^ m) ^ r = if b ∣ m then (b : ℂ) else 0 := by
  by_cases hdvd : b ∣ m
  · rw [ite_eq_left_iff.2 (fun h ↦ absurd hdvd h)]
    obtain ⟨q, rfl⟩ := hdvd
    simp [pow_mul, walshRoot_pow_self hb]
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hdvd)]
    have hne : walshRoot b ^ m ≠ 1 := by
      rw [← walshRoot_pow_mod hb]
      exact walshRoot_pow_ne_one
        (Nat.pos_of_ne_zero fun h ↦ hdvd (Nat.dvd_of_mod_eq_zero h)) (Nat.mod_lt m hb)
    have hgeom := geom_sum_mul (walshRoot b ^ m) b
    have hpow : (walshRoot b ^ m) ^ b = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, walshRoot_pow_self hb, one_pow]
    rw [hpow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne)

lemma star_walshRoot_pow {b : ℕ} (hb : 0 < b) (n : ℕ) :
    star (walshRoot b ^ n) = walshRoot b ^ (b - n % b) := by
  have hmul : walshRoot b ^ n * walshRoot b ^ (b - n % b) = 1 := by
    rw [← walshRoot_pow_mod hb n, ← pow_add,
      Nat.add_sub_of_le (Nat.mod_lt n hb).le, walshRoot_pow_self hb]
  have hnorm : walshRoot b ^ n * star (walshRoot b ^ n) = 1 := by
    change walshRoot b ^ n * (starRingEnd ℂ) (walshRoot b ^ n) = 1
    rw [Complex.mul_conj', norm_pow, norm_walshRoot, one_pow]
    norm_num
  exact mul_left_cancel₀ (fun h0 ↦ by rw [h0, zero_mul] at hmul; exact zero_ne_one hmul)
    (hnorm.trans hmul.symm)

lemma walsh_eq_prod_of_le {b k M : ℕ} (hb : 1 < b) (hM : digitLen b k ≤ M) (x : ℝ) :
    walsh b k x = ∏ j ∈ Finset.range M, walshRoot b ^ (digit b k j * realDigit b x j) := by
  rw [walsh]
  refine Finset.prod_subset (f := fun j ↦ walshRoot b ^ (digit b k j * realDigit b x j))
    (Finset.range_mono hM) fun j _ hj ↦ ?_
  rw [Finset.mem_range] at hj
  push Not at hj
  rw [digit_eq_zero_of_ge_digitLen hb hj, zero_mul, pow_zero]

lemma walsh_eq_prod_of_lt_pow {b k M : ℕ} (hb : 1 < b) (hk : k < b ^ M) (x : ℝ) :
    walsh b k x = ∏ j ∈ Finset.range M, walshRoot b ^ (digit b k j * realDigit b x j) :=
  walsh_eq_prod_of_le hb (digitLen_le_of_lt_pow hk) x

lemma walsh_eq_pow_sum {b k M : ℕ} (hb : 1 < b) (hM : digitLen b k ≤ M) (x : ℝ) :
    walsh b k x =
      walshRoot b ^ (∑ j ∈ Finset.range M, digit b k j * realDigit b x j) := by
  rw [walsh_eq_prod_of_le hb hM, Finset.prod_pow_eq_pow_sum]

lemma walsh_mul_top_digit {b κ d k' : ℕ} (hb : 1 < b) (hk' : k' < b ^ d) (x : ℝ) :
    walsh b (κ * b ^ d + k') x = walsh b (κ * b ^ d) x * walsh b k' x := by
  let M := max (digitLen b (κ * b ^ d + k')) (max (digitLen b (κ * b ^ d)) (max (digitLen b k') d))
  have hM1 : digitLen b (κ * b ^ d + k') ≤ M := le_max_left _ _
  have hM2 : digitLen b (κ * b ^ d) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM3 : digitLen b k' ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  rw [walsh_eq_prod_of_le hb hM1, walsh_eq_prod_of_le hb hM2, walsh_eq_prod_of_le hb hM3,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [digit_mul_pow_add hk', digit_mul_pow (by omega : 0 < b)]
  split_ifs with hj
  · rw [zero_mul, pow_zero, one_mul]
  · push Not at hj
    have h0 : digit b k' j = 0 :=
      digit_eq_zero_of_lt (hk'.trans_le (Nat.pow_le_pow_right (by omega) hj))
    rw [h0, zero_mul, pow_zero, mul_one]

lemma walsh_single_digit {b κ d : ℕ} (hb : 1 < b) (hκ : κ < b) (x : ℝ) :
    walsh b (κ * b ^ d) x = walshRoot b ^ (κ * realDigit b x d) := by
  have hbpos : 0 < b := by omega
  have hlt : κ * b ^ d < b ^ (d + 1) := by
    rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right hκ (by positivity)
  rw [walsh_eq_prod_of_lt_pow hb hlt, Finset.prod_eq_single d]
  · rw [digit_mul_pow hbpos, ite_eq_right_iff.2 (fun h ↦ absurd h (lt_irrefl _)), Nat.sub_self]
    simp [digit_def, Nat.mod_eq_of_lt hκ]
  · intro j _ hjd
    have h0 : digit b (κ * b ^ d) j = 0 := by
      rw [digit_mul_pow hbpos]
      split_ifs with hltj
      · rfl
      · exact digit_eq_zero_of_lt (hκ.trans_le (Nat.le_self_pow (by omega) b))
    rw [h0, zero_mul, pow_zero]
  · intro h; simp at h

/-- On each `b`-adic cell `[c / b^M, (c + 1) / b^M)`, `walsh b k` is constant whenever `k < b^M`. -/
lemma walsh_eq_on_cell {b k M c : ℕ} (hb : 1 < b) (hk : k < b ^ M) {x : ℝ}
    (hx1 : (c : ℝ) / (b : ℝ) ^ M ≤ x) (hx2 : x < ((c + 1 : ℕ) : ℝ) / (b : ℝ) ^ M) :
    walsh b k x =
      ∏ j ∈ Finset.range M, walshRoot b ^ (digit b k j * digit b c (M - 1 - j)) := by
  rw [walsh_eq_prod_of_lt_pow hb hk]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [realDigit_of_mem_cell hb (Finset.mem_range.1 hj) hx1 hx2]

/-- Single-digit Walsh function `wal_{κ b^d}` is constant with value `walshRoot b ^ (κ * r)` on
`[(c * b + r) / b ^ (d + 1), (c * b + r + 1) / b ^ (d + 1))`. -/
lemma walsh_single_digit_cell {b κ d c r : ℕ} (hb : 1 < b) (hκ : κ < b) (hr : r < b) {x : ℝ}
    (hx1 : ((c * b + r : ℕ) : ℝ) / (b : ℝ) ^ (d + 1) ≤ x)
    (hx2 : x < ((c * b + r + 1 : ℕ) : ℝ) / (b : ℝ) ^ (d + 1)) :
    walsh b (κ * b ^ d) x = walshRoot b ^ (κ * r) := by
  rw [walsh_single_digit hb hκ,
    realDigit_of_mem_cell hb (Nat.lt_succ_self d) hx1 hx2]
  simp [digit_def, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]

/-- Base-`b` Dirichlet kernel: `∑_{k < b^M} wal_k(x) conj(wal_k(t))` equals `b^M` if `x` and `t`
agree in their first `M` base-`b` fractional digits, and `0` otherwise. -/
theorem sum_walsh_dirichletKernel {b : ℕ} (hb : 1 < b) :
    ∀ (M : ℕ) (x t : ℝ),
      ∑ k ∈ Finset.range (b ^ M), walsh b k x * star (walsh b k t) =
        if ∀ a < M, realDigit b x a = realDigit b t a then ((b ^ M : ℕ) : ℂ) else 0
  | 0, x, t => by simp
  | M + 1, x, t => by
    have hbpos : 0 < b := by omega
    have hbij : ∑ k ∈ Finset.range (b ^ (M + 1)), walsh b k x * star (walsh b k t) =
        ∑ κ ∈ Finset.range b, ∑ k' ∈ Finset.range (b ^ M),
          walsh b (κ * b ^ M + k') x * star (walsh b (κ * b ^ M + k') t) := by
      rw [← Finset.sum_product']
      refine Finset.sum_nbij' (fun k ↦ (k / b ^ M, k % b ^ M))
        (fun p ↦ p.1 * b ^ M + p.2) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk
        refine Finset.mem_product.2
          ⟨Finset.mem_range.2 ((Nat.div_lt_iff_lt_mul (by positivity)).2
            (by simpa [pow_succ'] using hk)),
           Finset.mem_range.2 (Nat.mod_lt _ (by positivity))⟩
      · intro p hp
        rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
        rw [Finset.mem_range] at hp1 hp2 ⊢
        calc p.1 * b ^ M + p.2 < (p.1 + 1) * b ^ M := by nlinarith
          _ ≤ b * b ^ M := Nat.mul_le_mul_right _ hp1
          _ = b ^ (M + 1) := by rw [pow_succ']
      · intro k _; dsimp only; rw [mul_comm]; exact Nat.div_add_mod k (b ^ M)
      · intro p hp
        rcases Finset.mem_product.1 hp with ⟨_, hp2⟩
        rw [Finset.mem_range] at hp2
        ext
        · dsimp only
          rw [mul_comm p.1, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hp2, add_zero]
        · dsimp only
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp2]
      · intro k _
        have h : k / b ^ M * b ^ M + k % b ^ M = k := by
          rw [mul_comm]; exact Nat.div_add_mod k (b ^ M)
        dsimp only; rw [h]
    rw [hbij]
    have hfactor : ∀ κ ∈ Finset.range b, ∀ k' ∈ Finset.range (b ^ M),
        walsh b (κ * b ^ M + k') x * star (walsh b (κ * b ^ M + k') t) =
          (walshRoot b ^ (realDigit b x M + (b - realDigit b t M % b))) ^ κ *
            (walsh b k' x * star (walsh b k' t)) := by
      intro κ hκ k' hk'
      rw [Finset.mem_range] at hκ hk'
      rw [walsh_mul_top_digit hb hk' x, walsh_mul_top_digit hb hk' t, star_mul',
        walsh_single_digit hb hκ x, walsh_single_digit hb hκ t]
      have hst : star (walshRoot b ^ (κ * realDigit b t M)) =
          (walshRoot b ^ (b - realDigit b t M % b)) ^ κ := by
        rw [mul_comm κ, pow_mul, star_pow (walshRoot b ^ realDigit b t M) κ,
          star_walshRoot_pow hbpos]
      have hrx : walshRoot b ^ (κ * realDigit b x M) = (walshRoot b ^ realDigit b x M) ^ κ := by
        rw [mul_comm, pow_mul]
      rw [hst, hrx, pow_add, mul_pow]
      ring
    have hsum_eq :
        ∑ κ ∈ Finset.range b, ∑ k' ∈ Finset.range (b ^ M),
          walsh b (κ * b ^ M + k') x * star (walsh b (κ * b ^ M + k') t) =
        (∑ κ ∈ Finset.range b,
          (walshRoot b ^ (realDigit b x M + (b - realDigit b t M % b))) ^ κ) *
        (∑ k' ∈ Finset.range (b ^ M), walsh b k' x * star (walsh b k' t)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun κ hκ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k' hk' ↦ hfactor κ hκ k' hk'
    rw [hsum_eq, sum_walshRoot_pow hbpos, sum_walsh_dirichletKernel hb M x t]
    have hdvd_iff : b ∣ realDigit b x M + (b - realDigit b t M % b) ↔
        realDigit b x M = realDigit b t M := by
      have hxlt : realDigit b x M < b := realDigit_lt hbpos x M
      have htlt : realDigit b t M < b := realDigit_lt hbpos t M
      rw [Nat.mod_eq_of_lt htlt]
      constructor
      · rintro ⟨q, hq⟩
        have hpos : 0 < realDigit b x M + (b - realDigit b t M) := by omega
        have hlt2 : realDigit b x M + (b - realDigit b t M) < 2 * b := by omega
        have hq1 : q = 1 := by nlinarith
        subst hq1; omega
      · intro heq; exact ⟨1, by omega⟩
    by_cases h1 : b ∣ realDigit b x M + (b - realDigit b t M % b)
    · rw [ite_eq_left_iff.2 (fun hn ↦ absurd h1 hn)]
      by_cases h2 : ∀ a < M, realDigit b x a = realDigit b t a
      · have h3 : ∀ a < M + 1, realDigit b x a = realDigit b t a := fun a ha ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.1 ha with hlt | rfl
          · exact h2 a hlt
          · exact hdvd_iff.1 h1
        rw [ite_eq_left_iff.2 (fun hn ↦ absurd h2 hn), ite_eq_left_iff.2 (fun hn ↦ absurd h3 hn)]
        push_cast [pow_succ']; ring
      · have h3 : ¬ ∀ a < M + 1, realDigit b x a = realDigit b t a :=
          fun hall ↦ h2 fun a ha ↦ hall a (by omega)
        rw [ite_eq_right_iff.2 (fun h ↦ absurd h h2), ite_eq_right_iff.2 (fun h ↦ absurd h h3),
          mul_zero]
    · have h3 : ¬ ∀ a < M + 1, realDigit b x a = realDigit b t a :=
        fun hall ↦ h1 (hdvd_iff.2 (hall M (Nat.lt_succ_self M)))
      rw [ite_eq_right_iff.2 (fun h ↦ absurd h h1), zero_mul,
        ite_eq_right_iff.2 (fun h ↦ absurd h h3)]

/-- Transitivity of `IntervalIntegrable` along a finite grid `a 0, a 1, ..., a m`. -/
lemma intervalIntegrable_trans_range {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a : ℕ → ℝ} :
    ∀ m : ℕ, (∀ i < m, IntervalIntegrable f volume (a i) (a (i + 1))) →
      IntervalIntegrable f volume (a 0) (a m)
  | 0, _ => IntervalIntegrable.refl
  | m + 1, hf =>
    (intervalIntegrable_trans_range m fun i hi ↦ hf i (by omega)).trans
      (hf m (Nat.lt_succ_self m))

/-- Splitting an interval integral over `[0, 1]` into `N` equal subintervals
`[c / N, (c + 1) / N]`. -/
lemma intervalIntegral_unit_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (hN : 0 < N) {f : ℝ → E}
    (hf : ∀ c < N, IntervalIntegrable f volume ((c : ℝ) / N) (((c + 1 : ℕ) : ℝ) / N)) :
    ∫ x in (0 : ℝ)..1, f x =
      ∑ c ∈ Finset.range N, ∫ x in ((c : ℝ) / N)..(((c + 1 : ℕ) : ℝ) / N), f x := by
  have haux : ∀ m ≤ N,
      ∑ c ∈ Finset.range m, ∫ x in ((c : ℝ) / N)..(((c + 1 : ℕ) : ℝ) / N), f x =
        ∫ x in (0 : ℝ)..((m : ℝ) / N), f x := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have hprev := intervalIntegrable_trans_range (a := fun i : ℕ ↦ (i : ℝ) / N) m
        fun i hi ↦ hf i (by omega)
      simp only [Nat.cast_zero, zero_div] at hprev
      exact intervalIntegral.integral_add_adjacent_intervals hprev (hf m (by omega))
  have h1 := haux N le_rfl
  rw [div_self (Nat.cast_ne_zero.2 hN.ne')] at h1
  exact h1.symm

/-- Measurability and interval integrability of `walsh b k` on `[0, 1]`. -/
lemma intervalIntegrable_walsh {b k : ℕ} (hb : 1 < b) :
    IntervalIntegrable (walsh b k) volume 0 1 := by
  let M := digitLen b k
  have hk : k < b ^ M := lt_pow_digitLen hb
  have hN : 0 < b ^ M := by positivity
  have hcell : ∀ c < b ^ M,
      IntervalIntegrable (walsh b k) volume ((c : ℝ) / (b ^ M : ℕ))
        (((c + 1 : ℕ) : ℝ) / (b ^ M : ℕ)) := by
    intro c _
    have hle : (c : ℝ) / (b ^ M : ℕ) ≤ ((c + 1 : ℕ) : ℝ) / (b ^ M : ℕ) := by gcongr; omega
    rw [intervalIntegrable_iff_integrableOn_Ico_of_le hle]
    let w : ℂ := ∏ j ∈ Finset.range M, walshRoot b ^ (digit b k j * digit b c (M - 1 - j))
    refine (integrableOn_const (C := w) (by simp)).congr_fun ?_ measurableSet_Ico
    intro x hx
    exact (walsh_eq_on_cell hb hk (by simpa using hx.1) (by simpa using hx.2)).symm
  have hiter := intervalIntegrable_trans_range
    (a := fun i : ℕ ↦ (i : ℝ) / (b ^ M : ℕ)) (b ^ M) hcell
  have hdiv1 : ((b ^ M : ℕ) : ℝ) / ((b ^ M : ℕ) : ℝ) = 1 :=
    div_self (Nat.cast_ne_zero.2 hN.ne')
  rw [Nat.cast_zero, zero_div, hdiv1] at hiter
  exact hiter

/-- `walsh b k` is `AEStronglyMeasurable` on `Icc 0 1`. -/
lemma aestronglyMeasurable_walsh_Icc {b k : ℕ} (hb : 1 < b) :
    AEStronglyMeasurable (walsh b k) (volume.restrict (Icc (0 : ℝ) 1)) :=
  ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1
    (intervalIntegrable_walsh hb (k := k))).aestronglyMeasurable

/-- Orthonormality of univariate base-`b` Walsh functions on `[0, 1]`. -/
theorem walsh_orthonormal {b : ℕ} (hb : 1 < b) (k l : ℕ) :
    ∫ x in (0 : ℝ)..1, walsh b k x * star (walsh b l x) = if k = l then 1 else 0 := by
  have hbpos : 0 < b := by omega
  let M := max (digitLen b k) (digitLen b l)
  have hk : k < b ^ M :=
    (lt_pow_digitLen hb).trans_le (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hl : l < b ^ M :=
    (lt_pow_digitLen hb).trans_le (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hN : 0 < b ^ M := by positivity
  let cellVal : ℕ → ℂ := fun c ↦
    ∏ j ∈ Finset.range M,
      (walshRoot b ^ (digit b k j + (b - digit b l j % b))) ^ digit b c (M - 1 - j)
  have hconst : ∀ c < b ^ M, EqOn (fun x ↦ walsh b k x * star (walsh b l x)) (fun _ ↦ cellVal c)
      (Ico ((c : ℝ) / (b ^ M : ℕ)) (((c + 1 : ℕ) : ℝ) / (b ^ M : ℕ))) := by
    intro c _ x hx
    dsimp only [cellVal]
    rw [walsh_eq_on_cell hb hk (by simpa using hx.1) (by simpa using hx.2),
      walsh_eq_on_cell hb hl (by simpa using hx.1) (by simpa using hx.2),
      star_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hst : star (walshRoot b ^ (digit b l j * digit b c (M - 1 - j))) =
        (walshRoot b ^ (b - digit b l j % b)) ^ digit b c (M - 1 - j) := by
      rw [pow_mul, star_pow (walshRoot b ^ digit b l j) (digit b c (M - 1 - j)),
        star_walshRoot_pow hbpos]
    rw [hst, pow_mul, ← mul_pow, ← pow_add]
  have hcell_int : ∀ c < b ^ M,
      IntervalIntegrable (fun x ↦ walsh b k x * star (walsh b l x)) volume
        ((c : ℝ) / (b ^ M : ℕ)) (((c + 1 : ℕ) : ℝ) / (b ^ M : ℕ)) := fun c hc ↦ by
    have hle : (c : ℝ) / (b ^ M : ℕ) ≤ ((c + 1 : ℕ) : ℝ) / (b ^ M : ℕ) := by gcongr; omega
    rw [intervalIntegrable_iff_integrableOn_Ico_of_le hle]
    exact (integrableOn_const (C := cellVal c) (by simp)).congr_fun (hconst c hc).symm
      measurableSet_Ico
  rw [intervalIntegral_unit_eq_sum hN hcell_int]
  have hcell_eq : ∀ c ∈ Finset.range (b ^ M),
      ∫ x in ((c : ℝ) / (b ^ M : ℕ))..(((c + 1 : ℕ) : ℝ) / (b ^ M : ℕ)),
        walsh b k x * star (walsh b l x) =
      (((1 : ℝ) / (b ^ M : ℕ) : ℝ) : ℂ) * cellVal c := fun c hc ↦ by
    have hle : (c : ℝ) / (b ^ M : ℕ) ≤ ((c + 1 : ℕ) : ℝ) / (b ^ M : ℕ) := by gcongr; omega
    rw [intervalIntegral.integral_of_le hle, ← integral_Ico_eq_integral_Ioc,
      setIntegral_congr_fun measurableSet_Ico (hconst c (Finset.mem_range.1 hc)),
      setIntegral_const, Complex.real_smul, Real.volume_real_Ico_of_le hle]
    have hlen : (((c + 1 : ℕ) : ℝ) / (b ^ M : ℕ) - (c : ℝ) / (b ^ M : ℕ)) = 1 / (b ^ M : ℕ) := by
      push_cast; ring
    rw [hlen]
  rw [Finset.sum_congr rfl hcell_eq, ← Finset.mul_sum]
  have hsum_prod : ∑ c ∈ Finset.range (b ^ M), cellVal c =
      ∏ j ∈ Finset.range M,
        ∑ r ∈ Finset.range b, (walshRoot b ^ (digit b k j + (b - digit b l j % b))) ^ r := by
    rw [Finset.prod_sum]
    refine (Finset.sum_nbij'
      (fun f : ∀ j ∈ Finset.range M, ℕ ↦
        ∑ j ∈ Finset.range M,
          (if h : M - 1 - j ∈ Finset.range M then f (M - 1 - j) h else 0) * b ^ j)
      (fun c j _ ↦ digit b c (M - 1 - j))
      ?_ ?_ ?_ ?_ ?_).symm
    · intro f hf
      rw [Finset.mem_pi] at hf
      refine Finset.mem_range.2 (sum_lt_pow_of_digits_lt hbpos fun j hj ↦ ?_)
      have hmem : M - 1 - j ∈ Finset.range M := Finset.mem_range.2 (by omega)
      simp only [hmem, ↓reduceDIte]
      exact Finset.mem_range.1 (hf (M - 1 - j) hmem)
    · intro c _
      exact Finset.mem_pi.2 fun j _ ↦ Finset.mem_range.2 (digit_lt hbpos c _)
    · intro f hf
      rw [Finset.mem_pi] at hf
      funext j hj
      rw [Finset.mem_range] at hj
      have hdig := digit_sum_mul_pow hbpos (m := M)
        (g := fun i ↦ if h : M - 1 - i ∈ Finset.range M then f (M - 1 - i) h else 0)
        (fun i hi ↦ by
          have hm : M - 1 - i ∈ Finset.range M := Finset.mem_range.2 (by omega)
          simp only [hm, ↓reduceDIte]; exact Finset.mem_range.1 (hf (M - 1 - i) hm))
        (r := M - 1 - j) (by omega)
      have hidx : M - 1 - (M - 1 - j) = j := by omega
      simpa [hidx, hj] using hdig
    · intro c hc
      rw [Finset.mem_range] at hc
      conv_rhs => rw [← sum_digit_mul_pow hb hc]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hm : M - 1 - j ∈ Finset.range M := Finset.mem_range.2 (by omega)
      have hidx : M - 1 - (M - 1 - j) = j := by omega
      simp [hm, hidx]
    · intro f hf
      rw [Finset.mem_pi] at hf
      dsimp only [cellVal]
      conv_rhs => rw [← Finset.prod_attach]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hj := Finset.mem_range.1 j.property
      have hdig := digit_sum_mul_pow hbpos (m := M)
        (g := fun i ↦ if h : M - 1 - i ∈ Finset.range M then f (M - 1 - i) h else 0)
        (fun i hi ↦ by
          have hm : M - 1 - i ∈ Finset.range M := Finset.mem_range.2 (by omega)
          simp only [hm, ↓reduceDIte]; exact Finset.mem_range.1 (hf (M - 1 - i) hm))
        (r := M - 1 - j.val) (by omega)
      have hidx : M - 1 - (M - 1 - j.val) = j.val := by omega
      simp only [hdig, hidx, Finset.mem_range.2 hj, ↓reduceDIte]
  rw [hsum_prod]
  simp_rw [sum_walshRoot_pow hbpos]
  by_cases hkl : k = l
  · subst hkl
    rw [ite_eq_left_iff.2 (fun h ↦ absurd rfl h)]
    have h1 : ∀ j ∈ Finset.range M,
        (if b ∣ digit b k j + (b - digit b k j % b) then (b : ℂ) else 0) = (b : ℂ) := fun j _ ↦ by
      rw [ite_eq_left_iff.2]
      intro hn; exfalso; apply hn
      rw [Nat.mod_eq_of_lt (digit_lt hbpos k j)]; exact ⟨1, by have := digit_lt hbpos k j; omega⟩
    rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_range]
    have hb0 : ((b : ℂ) ^ M) ≠ 0 := pow_ne_zero M (Nat.cast_ne_zero.2 hbpos.ne')
    push_cast; field_simp
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hkl)]
    have hex : ∃ j ∈ Finset.range M, digit b k j ≠ digit b l j := by
      by_contra hall; push Not at hall; apply hkl
      refine nat_eq_of_digit_eq hb fun j ↦ ?_
      by_cases hj : j < M
      · exact hall j (Finset.mem_range.2 hj)
      · push Not at hj
        rw [digit_eq_zero_of_lt (hk.trans_le (Nat.pow_le_pow_right (by omega) hj)),
          digit_eq_zero_of_lt (hl.trans_le (Nat.pow_le_pow_right (by omega) hj))]
    obtain ⟨j₀, hj₀, hne⟩ := hex
    have h0 : ∏ j ∈ Finset.range M,
        (if b ∣ digit b k j + (b - digit b l j % b) then (b : ℂ) else 0) = 0 := by
      refine Finset.prod_eq_zero hj₀ (ite_eq_right_iff.2 fun hdvd ↦ ?_)
      have hklt := digit_lt hbpos k j₀; have hllt := digit_lt hbpos l j₀
      rw [Nat.mod_eq_of_lt hllt] at hdvd
      obtain ⟨q, hq⟩ := hdvd
      have hpos : 0 < digit b k j₀ + (b - digit b l j₀) := by omega
      have hlt2 : digit b k j₀ + (b - digit b l j₀) < 2 * b := by omega
      have hq1 : q = 1 := by nlinarith
      subst hq1
      exact absurd (by omega : digit b k j₀ = digit b l j₀) hne
    rw [h0, mul_zero]

/-- Nontrivial witness for base-`2` Walsh functions: `walsh 2 1 (1/4) = 1` and
`walsh 2 1 (3/4) = -1`. -/
theorem walsh_witness_nontrivial :
    walsh 2 1 (1 / 4 : ℝ) = 1 ∧ walsh 2 1 (3 / 4 : ℝ) = -1 := by
  have h1 : walsh 2 1 (1 / 4 : ℝ) = walshRoot 2 ^ realDigit 2 (1 / 4 : ℝ) 0 := by
    simpa using walsh_single_digit (b := 2) (κ := 1) (d := 0) (by norm_num) (by norm_num)
      (1 / 4 : ℝ)
  have h2 : walsh 2 1 (3 / 4 : ℝ) = walshRoot 2 ^ realDigit 2 (3 / 4 : ℝ) 0 := by
    simpa using walsh_single_digit (b := 2) (κ := 1) (d := 0) (by norm_num) (by norm_num)
      (3 / 4 : ℝ)
  have hd1 : realDigit 2 (1 / 4 : ℝ) 0 = 0 := by
    rw [realDigit_def, Nat.floor_eq_zero.2 (by norm_num)]
  have hd2 : realDigit 2 (3 / 4 : ℝ) 0 = 1 := by
    have hfl : Nat.floor ((3 / 4 : ℝ) * ((2 : ℕ) : ℝ) ^ (0 + 1)) = 1 :=
      (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)
    rw [realDigit_def, hfl]
  have hroot : walshRoot 2 = -1 := by
    rw [walshRoot]
    have : 2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ) = Real.pi * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_pi_mul_I]
  rw [h1, h2, hd1, hd2, pow_zero, pow_one, hroot]
  exact ⟨rfl, rfl⟩

end QMC
