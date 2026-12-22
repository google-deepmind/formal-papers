module

public import PaperLib.Analysis.FunctionalSpaces.GagliardoNirenberg
public import TauCeti.Analysis.Sobolev.W1p.Zero

import PaperLib.Analysis.FunctionalSpaces.SobolevInterpolation
import TauCeti.Analysis.Sobolev.Embedding
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Multiplicative Gagliardo--Nirenberg Interpolation on Homogeneous Dirichlet Spaces

Spatial multiplicative Gagliardo--Nirenberg interpolation inequalities on the homogeneous
Dirichlet Sobolev space `W^{1,2}_0(Ω, μ)` (`TauCeti.w1p0Submodule mu Omega 2`) across all
dimensions `n = Module.finrank ℝ E ≥ 1` and all admissible spatial exponents `2 ≤ q ≤ ∞`
(including `q = ∞` when `n = 1`), together with the Ladyzhenskaya--Solonnikov--Ural'ceva
admissible parabolic Sobolev exponent pair characterization (`IsParabolicSobolevPair`).

## Main declarations

* `TauCeti.dirichletGNAlpha`, `TauCeti.dirichletGNAlpha_def`,
  `TauCeti.dirichletGNAlpha_two`, `TauCeti.dirichletGNAlpha_top`,
  `TauCeti.dirichletGNAlpha_zero_dim`, `TauCeti.dirichletGNAlpha_eq_gagliardoNirenbergExponent`,
  `TauCeti.dirichletGNAlpha_nonneg`, `TauCeti.dirichletGNAlpha_pos`,
  `TauCeti.dirichletGNAlpha_le_one`:
  totalized-division-free interpolation exponent `n * (1 / 2 - (q⁻¹).toReal)` and its bounds.
* `TauCeti.IsDirichletGNExponent`, `TauCeti.isDirichletGNExponent_def`,
  `TauCeti.isDirichletGNExponent_iff`, `TauCeti.isDirichletGNExponent_dim_one_iff`,
  `TauCeti.isDirichletGNExponent_dim_two_iff`,
  `TauCeti.isDirichletGNExponent_dim_ge_three_iff`:
  admissible spatial integrability exponents for `W^{1,2}_0(Ω, μ)`.
* `TauCeti.IsParabolicSobolevPair`, `TauCeti.isParabolicSobolevPair_def`,
  `TauCeti.isParabolicSobolevPair_iff`, `TauCeti.IsParabolicSobolevPair.isDirichletGNExponent`,
  `TauCeti.isParabolicSobolevPair_dim_one_iff`, `TauCeti.isParabolicSobolevPair_dim_two_iff`,
  `TauCeti.isParabolicSobolevPair_dim_two_lt_top`,
  `TauCeti.isParabolicSobolevPair_dim_ge_three_iff`:
  admissible parabolic space-time exponent pairs `(q, r)` and their dimension-by-dimension
  characterizations.
* `TauCeti.exists_pos_eLpNorm_value_le_dirichletGN`, `TauCeti.dirichletGNConst`,
  `TauCeti.dirichletGNConst_pos`, `TauCeti.eLpNorm_value_le_dirichletGNConst`,
  `TauCeti.memLp_value_of_isDirichletGNExponent`,
  `TauCeti.toReal_eLpNorm_value_le_dirichletGNConst`,
  `TauCeti.eLpNorm_value_le_parabolicSobolev`, `TauCeti.toReal_eLpNorm_value_le_parabolicSobolev`:
  unified spatial Gagliardo--Nirenberg inequality on `W^{1,2}_0(Ω, μ)` with constant
  independent of `Ω`.
* `TauCeti.exists_w1p0_euclideanSpace_dirichletGN_pos`,
  `TauCeti.not_exists_dirichletGN_without_zero_boundary`,
  `TauCeti.not_exists_dirichletGN_without_zero_boundary_ball`:
  non-vacuity and boundary-condition necessity witnesses.

## References

* Emilia Anna Alfano, Luisa Fattorusso, Lubomira Softova, *Boundedness of the solutions of a
  kind of nonlinear parabolic systems*, arXiv:2201.13166 (2022) (source licensed under CC0 1.0).
-/

public section
noncomputable section

namespace TauCeti

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### Interpolation exponent and admissible exponent predicates -/

section Exponents

/-- Spatial Gagliardo--Nirenberg interpolation exponent `α = n * (1 / 2 - (q⁻¹).toReal)` for
`W^{1,2}_0(Ω, μ) ↪ L^q(Ω, μ)`. Using `(q⁻¹).toReal` avoids division by zero and yields
`1 / 2` directly at `n = 1, q = ∞`. -/
@[expose] def dirichletGNAlpha (n : ℕ) (q : ℝ≥0∞) : ℝ :=
  (n : ℝ) * (1 / 2 - (q⁻¹).toReal)

theorem dirichletGNAlpha_def (n : ℕ) (q : ℝ≥0∞) :
    dirichletGNAlpha n q = (n : ℝ) * (1 / 2 - (q⁻¹).toReal) := rfl

@[simp, grind =]
theorem dirichletGNAlpha_two (n : ℕ) : dirichletGNAlpha n 2 = 0 := by
  simp [dirichletGNAlpha]

@[simp, grind =]
theorem dirichletGNAlpha_top (n : ℕ) : dirichletGNAlpha n ∞ = (n : ℝ) / 2 := by
  simp [dirichletGNAlpha, div_eq_mul_inv]

@[simp, grind =]
theorem dirichletGNAlpha_zero_dim (q : ℝ≥0∞) : dirichletGNAlpha 0 q = 0 := by
  simp [dirichletGNAlpha]

/-- Expression for `dirichletGNAlpha n q` in terms of `q.toReal⁻¹`. -/
theorem dirichletGNAlpha_eq_of_ne_top {n : ℕ} {q : ℝ≥0∞} :
    dirichletGNAlpha n q = (n : ℝ) * (1 / 2 - q.toReal⁻¹) := by
  simp [dirichletGNAlpha, ENNReal.toReal_inv]

/-- Identification of `dirichletGNAlpha n q` with `MeasureTheory.gagliardoNirenbergExponent`
for finite `q : ℝ≥0` with `0 < q`. -/
theorem dirichletGNAlpha_eq_gagliardoNirenbergExponent (n : ℕ) {q : ℝ≥0} (hq : 0 < q) :
    dirichletGNAlpha n q = MeasureTheory.gagliardoNirenbergExponent n q 2 2 := by
  have hden : (n : ℝ) * 2 - 2 * ((n : ℝ) - 2) ≠ 0 := by
    rw [show (n : ℝ) * 2 - 2 * ((n : ℝ) - 2) = 4 by ring]
    norm_num
  rw [MeasureTheory.gagliardoNirenbergExponent_of_ne (NNReal.coe_pos.mpr hq).ne' two_ne_zero hden,
    dirichletGNAlpha, ENNReal.toReal_inv, ENNReal.coe_toReal]
  have hq0 : (q : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hq).ne'
  field_simp
  ring

/-- Nonnegativity of `dirichletGNAlpha n q` for `2 ≤ q`. -/
theorem dirichletGNAlpha_nonneg {n : ℕ} {q : ℝ≥0∞} (hq : 2 ≤ q) :
    0 ≤ dirichletGNAlpha n q := by
  have hinv : (q⁻¹).toReal ≤ 1 / 2 := by
    simpa using ENNReal.toReal_mono (by simp) (ENNReal.inv_le_inv.mpr hq)
  rw [dirichletGNAlpha]
  exact mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hinv)

/-- Strict positivity of `dirichletGNAlpha n q` for `1 ≤ n` and `2 < q`. -/
theorem dirichletGNAlpha_pos {n : ℕ} {q : ℝ≥0∞} (hn : 1 ≤ n) (hq : 2 < q) :
    0 < dirichletGNAlpha n q := by
  have hinv : (q⁻¹).toReal < 1 / 2 := by
    simpa using ENNReal.toReal_strict_mono (by simp) (ENNReal.inv_lt_inv.mpr hq)
  rw [dirichletGNAlpha]
  exact mul_pos (Nat.cast_pos.mpr hn) (sub_pos.mpr hinv)

/-- Upper bound `dirichletGNAlpha n q ≤ 1` for `2 ≤ q` and `q ≤ 2n / (n - 2)` when `3 ≤ n`. -/
theorem dirichletGNAlpha_le_one {n : ℕ} {q : ℝ≥0∞} (hq2 : 2 ≤ q)
    (hn3 : 3 ≤ n → q ≤ ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) - 2))) :
    dirichletGNAlpha n q ≤ 1 := by
  rcases Nat.lt_trichotomy n 2 with hn2lt | rfl | hn2gt
  · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · simp
    · rw [dirichletGNAlpha]
      have h0 : 0 ≤ (q⁻¹).toReal := ENNReal.toReal_nonneg
      push_cast
      linarith
  · rw [dirichletGNAlpha]
    have h0 : 0 ≤ (q⁻¹).toReal := ENNReal.toReal_nonneg
    push_cast
    linarith
  · have hn3' : 3 ≤ n := by omega
    have hq_crit := hn3 hn3'
    have hq_ne_top : q ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq_crit
    have hq_ne_zero : q ≠ 0 := (lt_of_lt_of_le (by norm_num) hq2).ne'
    have hn_sub : (0 : ℝ) < (n : ℝ) - 2 := by
      have : (2 : ℝ) < n := by exact_mod_cast hn2gt
      linarith
    have hq_real_pos : 0 < q.toReal := ENNReal.toReal_pos hq_ne_zero hq_ne_top
    have hq_real_le : q.toReal ≤ 2 * (n : ℝ) / ((n : ℝ) - 2) := by
      simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * (n : ℝ) / ((n : ℝ) - 2))] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hq_crit
    have hinv_ge : ((n : ℝ) - 2) / (2 * (n : ℝ)) ≤ q.toReal⁻¹ := by
      rw [← one_div, le_div_iff₀ hq_real_pos, div_mul_eq_mul_div,
        div_le_iff₀ (by positivity : (0 : ℝ) < 2 * n), one_mul]
      rw [le_div_iff₀ hn_sub] at hq_real_le
      linarith
    rw [dirichletGNAlpha_eq_of_ne_top]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    calc (n : ℝ) * (1 / 2 - q.toReal⁻¹)
        ≤ (n : ℝ) * (1 / 2 - ((n : ℝ) - 2) / (2 * (n : ℝ))) := by gcongr
      _ = 1 := by field_simp; ring

/-- Admissible spatial integrability exponents `q` for the homogeneous Dirichlet
Gagliardo--Nirenberg inequality `W^{1,2}_0(Ω, μ) ↪ L^q(Ω, μ)` in dimension `n`. -/
@[expose] def IsDirichletGNExponent (n : ℕ) (q : ℝ≥0∞) : Prop :=
  1 ≤ n ∧ 2 ≤ q ∧ (n = 2 → q ≠ ∞) ∧
    (3 ≤ n → q ≤ ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) - 2)))

theorem isDirichletGNExponent_def (n : ℕ) (q : ℝ≥0∞) :
    IsDirichletGNExponent n q = (1 ≤ n ∧ 2 ≤ q ∧ (n = 2 → q ≠ ∞) ∧
      (3 ≤ n → q ≤ ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) - 2)))) := rfl

theorem isDirichletGNExponent_iff {n : ℕ} {q : ℝ≥0∞} :
    IsDirichletGNExponent n q ↔
      1 ≤ n ∧ 2 ≤ q ∧ (n = 2 → q ≠ ∞) ∧
        (3 ≤ n → q ≤ ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) - 2))) := Iff.rfl

/-- In dimension `1`, every `2 ≤ q ≤ ∞` (including `q = ∞`) is GN-admissible. -/
theorem isDirichletGNExponent_dim_one_iff (q : ℝ≥0∞) :
    IsDirichletGNExponent 1 q ↔ 2 ≤ q := by
  simp [IsDirichletGNExponent]

/-- In dimension `2`, `q` is GN-admissible iff `2 ≤ q < ∞`. -/
theorem isDirichletGNExponent_dim_two_iff (q : ℝ≥0∞) :
    IsDirichletGNExponent 2 q ↔ 2 ≤ q ∧ q < ∞ := by
  simp [IsDirichletGNExponent, lt_top_iff_ne_top]

/-- In dimension `n ≥ 3`, `q` is GN-admissible iff `2 ≤ q ≤ 2n / (n - 2)`. -/
theorem isDirichletGNExponent_dim_ge_three_iff {n : ℕ} (hn : 3 ≤ n) (q : ℝ≥0∞) :
    IsDirichletGNExponent n q ↔
      2 ≤ q ∧ q ≤ ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) - 2)) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : n ≠ 2 := by omega
  simp [IsDirichletGNExponent, hn1, hn2, hn]

theorem IsDirichletGNExponent.one_le_dim {n : ℕ} {q : ℝ≥0∞}
    (hq : IsDirichletGNExponent n q) : 1 ≤ n := hq.1

theorem IsDirichletGNExponent.two_le {n : ℕ} {q : ℝ≥0∞}
    (hq : IsDirichletGNExponent n q) : 2 ≤ q := hq.2.1

theorem IsDirichletGNExponent.ne_top_of_two_le_dim {n : ℕ} {q : ℝ≥0∞}
    (hq : IsDirichletGNExponent n q) (hn : 2 ≤ n) : q ≠ ∞ := by
  rcases eq_or_lt_of_le hn with rfl | h2n
  · exact hq.2.2.1 rfl
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hq.2.2.2 (by omega))

theorem IsDirichletGNExponent.lt_top_of_two_le_dim {n : ℕ} {q : ℝ≥0∞}
    (hq : IsDirichletGNExponent n q) (hn : 2 ≤ n) : q < ∞ :=
  lt_top_iff_ne_top.mpr (hq.ne_top_of_two_le_dim hn)

theorem IsDirichletGNExponent.dirichletGNAlpha_nonneg {n : ℕ} {q : ℝ≥0∞}
    (hq : IsDirichletGNExponent n q) : 0 ≤ dirichletGNAlpha n q :=
  TauCeti.dirichletGNAlpha_nonneg hq.2.1

theorem IsDirichletGNExponent.dirichletGNAlpha_le_one {n : ℕ} {q : ℝ≥0∞}
    (hq : IsDirichletGNExponent n q) : dirichletGNAlpha n q ≤ 1 :=
  TauCeti.dirichletGNAlpha_le_one hq.2.1 hq.2.2.2

theorem IsDirichletGNExponent.dirichletGNAlpha_mem_Icc {n : ℕ} {q : ℝ≥0∞}
    (hq : IsDirichletGNExponent n q) : dirichletGNAlpha n q ∈ Set.Icc 0 1 :=
  ⟨hq.dirichletGNAlpha_nonneg, hq.dirichletGNAlpha_le_one⟩

/-- The energy exponent `q = 2` is always GN-admissible for `1 ≤ n`. -/
theorem isDirichletGNExponent_two {n : ℕ} (hn : 1 ≤ n) :
    IsDirichletGNExponent n 2 := by
  refine ⟨hn, le_rfl, fun _ ↦ by norm_num, fun hn3 ↦ ?_⟩
  have h2n : (2 : ℝ) < n := by exact_mod_cast hn3
  have hsub : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  exact ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ hsub]; linarith)

/-- Positive 1D endpoint witness: `q = ∞` is GN-admissible in dimension `1`. -/
theorem isDirichletGNExponent_dim_one_top : IsDirichletGNExponent 1 ∞ := by
  simp [IsDirichletGNExponent]

/-- Negative witness: dimension `0` is never GN-admissible. -/
theorem not_isDirichletGNExponent_zero_dim (q : ℝ≥0∞) : ¬ IsDirichletGNExponent 0 q := by
  simp [IsDirichletGNExponent]

/-- Negative 2D endpoint witness: `q = ∞` fails GN-admissibility in dimension `2`. -/
theorem not_isDirichletGNExponent_dim_two_top : ¬ IsDirichletGNExponent 2 ∞ := by
  simp [IsDirichletGNExponent]

/-- Ladyzhenskaya--Solonnikov--Ural'ceva admissible parabolic Sobolev exponent pair `(q, r)` in
dimension `n`: `1 ≤ n`, `2 ≤ q`, `2 ≤ r`, `r⁻¹ + (n / 2) * q⁻¹ = n / 4`, and `q ≠ ∞` if `n = 2`. -/
@[expose] def IsParabolicSobolevPair (n : ℕ) (q r : ℝ≥0∞) : Prop :=
  1 ≤ n ∧ 2 ≤ q ∧ 2 ≤ r ∧
    (r⁻¹).toReal + ((n : ℝ) / 2) * (q⁻¹).toReal = (n : ℝ) / 4 ∧
    (n = 2 → q ≠ ∞)

theorem isParabolicSobolevPair_def (n : ℕ) (q r : ℝ≥0∞) :
    IsParabolicSobolevPair n q r = (1 ≤ n ∧ 2 ≤ q ∧ 2 ≤ r ∧
      (r⁻¹).toReal + ((n : ℝ) / 2) * (q⁻¹).toReal = (n : ℝ) / 4 ∧
      (n = 2 → q ≠ ∞)) := rfl

theorem isParabolicSobolevPair_iff {n : ℕ} {q r : ℝ≥0∞} :
    IsParabolicSobolevPair n q r ↔
      1 ≤ n ∧ 2 ≤ q ∧ 2 ≤ r ∧
        (r⁻¹).toReal + ((n : ℝ) / 2) * (q⁻¹).toReal = (n : ℝ) / 4 ∧
        (n = 2 → q ≠ ∞) := Iff.rfl

/-- Every admissible parabolic pair `(q, r)` yields an admissible spatial GN exponent `q` with
interpolation exponent `dirichletGNAlpha n q = 2 * (r⁻¹).toReal`. -/
theorem IsParabolicSobolevPair.isDirichletGNExponent {n : ℕ} {q r : ℝ≥0∞}
    (h : IsParabolicSobolevPair n q r) :
    IsDirichletGNExponent n q ∧ dirichletGNAlpha n q = 2 * (r⁻¹).toReal := by
  rcases h with ⟨hn1, hq2, hr2, hbal, hn2⟩
  have halpha : dirichletGNAlpha n q = 2 * (r⁻¹).toReal := by
    rw [dirichletGNAlpha]
    linarith
  refine ⟨⟨hn1, hq2, hn2, fun hn3 ↦ ?_⟩, halpha⟩
  have hr_inv_le : (r⁻¹).toReal ≤ 1 / 2 := by
    simpa using ENNReal.toReal_mono (by simp) (ENNReal.inv_le_inv.mpr hr2)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_sub : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    linarith
  have hq_mul_ge : ((n : ℝ) - 2) / 4 ≤ ((n : ℝ) / 2) * (q⁻¹).toReal := by linarith
  have hq_inv_ge : ((n : ℝ) - 2) / (2 * (n : ℝ)) ≤ (q⁻¹).toReal := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * n)] at *
    have hmul := mul_le_mul_of_nonneg_left hq_mul_ge (by norm_num : (0 : ℝ) ≤ 4)
    linarith
  have hq_inv_pos : 0 < (q⁻¹).toReal := lt_of_lt_of_le (by positivity) hq_inv_ge
  have hq_ne_top : q ≠ ∞ := by
    intro htop
    simp [htop] at hq_inv_pos
  have hq_ne_zero : q ≠ 0 := (lt_of_lt_of_le (by norm_num) hq2).ne'
  rw [ENNReal.toReal_inv] at hq_inv_ge
  have hq_real_pos : 0 < q.toReal := ENNReal.toReal_pos hq_ne_zero hq_ne_top
  have hq_real_le : q.toReal ≤ 2 * (n : ℝ) / ((n : ℝ) - 2) := by
    have hmul := mul_le_mul_of_nonneg_left hq_inv_ge (by positivity : 0 ≤ 2 * (n : ℝ) * q.toReal)
    have h1 : 2 * (n : ℝ) * q.toReal * (((n : ℝ) - 2) / (2 * (n : ℝ))) =
        q.toReal * ((n : ℝ) - 2) := by field_simp
    have h2 : 2 * (n : ℝ) * q.toReal * q.toReal⁻¹ = 2 * (n : ℝ) := by field_simp
    rw [h1, h2] at hmul
    exact (le_div_iff₀ hn_sub).mpr hmul
  calc q = ENNReal.ofReal q.toReal := (ENNReal.ofReal_toReal hq_ne_top).symm
    _ ≤ ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) - 2)) := ENNReal.ofReal_le_ofReal hq_real_le

/-- Dimension `n ≥ 3` characterization of admissible parabolic Sobolev pairs. -/
theorem isParabolicSobolevPair_dim_ge_three_iff {n : ℕ} (hn : 3 ≤ n) (q r : ℝ≥0∞) :
    IsParabolicSobolevPair n q r ↔
      2 ≤ r ∧ 2 ≤ q ∧ q ≤ ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) - 2)) ∧
        (r⁻¹).toReal + ((n : ℝ) / 2) * (q⁻¹).toReal = (n : ℝ) / 4 := by
  constructor
  · intro h
    exact ⟨h.2.2.1, h.2.1, h.isDirichletGNExponent.1.2.2.2 hn, h.2.2.2.1⟩
  · rintro ⟨hr2, hq2, _, hbal⟩
    exact ⟨by omega, hq2, hr2, hbal, fun h2 ↦ by omega⟩

/-- Dimension `2` characterization of admissible parabolic Sobolev pairs. -/
theorem isParabolicSobolevPair_dim_two_iff (q r : ℝ≥0∞) :
    IsParabolicSobolevPair 2 q r ↔
      2 ≤ q ∧ q < ∞ ∧ 2 ≤ r ∧ (r⁻¹).toReal + (q⁻¹).toReal = 1 / 2 := by
  simp only [IsParabolicSobolevPair, Nat.one_le_ofNat, Nat.cast_ofNat, true_and,
    lt_top_iff_ne_top]
  norm_num
  tauto

/-- In dimension `2`, any parabolic pair `(q, r)` with `2 < q` satisfies `2 < r < ∞`. -/
theorem isParabolicSobolevPair_dim_two_lt_top {q r : ℝ≥0∞}
    (h : IsParabolicSobolevPair 2 q r) (hq : 2 < q) : 2 < r ∧ r < ∞ := by
  rw [isParabolicSobolevPair_dim_two_iff] at h
  rcases h with ⟨_, hq_top, hr2, hbal⟩
  have hq_inv_pos : 0 < (q⁻¹).toReal := by
    rw [ENNReal.toReal_inv, inv_pos]
    exact ENNReal.toReal_pos (lt_trans (by norm_num) hq).ne' hq_top.ne
  have hq_inv_lt : (q⁻¹).toReal < 1 / 2 := by
    simpa using ENNReal.toReal_strict_mono (by simp) (ENNReal.inv_lt_inv.mpr hq)
  have hr_inv_lt : (r⁻¹).toReal < 1 / 2 := by linarith
  have hr_inv_pos : 0 < (r⁻¹).toReal := by linarith
  refine ⟨lt_of_le_of_ne hr2 ?_, lt_top_iff_ne_top.mpr ?_⟩
  · rintro rfl
    norm_num at hr_inv_lt
  · intro rfl
    simp at hr_inv_pos

/-- Dimension `1` characterization of admissible parabolic Sobolev pairs (`4 ≤ r`). -/
theorem isParabolicSobolevPair_dim_one_iff (q r : ℝ≥0∞) :
    IsParabolicSobolevPair 1 q r ↔
      2 ≤ q ∧ 4 ≤ r ∧ (r⁻¹).toReal + (1 / 2) * (q⁻¹).toReal = 1 / 4 := by
  constructor
  · rintro ⟨_, hq2, hr2, hbal, _⟩
    simp only [Nat.cast_one] at hbal
    have hq_inv_nn : 0 ≤ (q⁻¹).toReal := ENNReal.toReal_nonneg
    have hr_inv_le : (r⁻¹).toReal ≤ 1 / 4 := by linarith
    have hr_ne0 : r ≠ 0 := (lt_of_lt_of_le (by norm_num) hr2).ne'
    have hr4 : 4 ≤ r := by
      rcases eq_or_ne r ∞ with rfl | hrtop
      · exact le_top
      · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr_ne0 hrtop
        rw [ENNReal.toReal_inv, ← one_div, div_le_iff₀ hr_pos] at hr_inv_le
        have h4 : (4 : ℝ) ≤ r.toReal := by linarith
        simpa [ENNReal.ofReal_toReal hrtop] using
          (ENNReal.ofReal_le_ofReal h4 : ENNReal.ofReal 4 ≤ ENNReal.ofReal r.toReal)
    exact ⟨hq2, hr4, hbal⟩
  · rintro ⟨hq2, hr4, hbal⟩
    refine ⟨le_rfl, hq2, le_trans (by norm_num) hr4, ?_, fun h ↦ by omega⟩
    simpa using hbal

theorem isParabolicSobolevPair_two_inf {n : ℕ} (hn : 1 ≤ n) :
    IsParabolicSobolevPair n 2 ∞ := by
  refine ⟨hn, le_rfl, le_top, ?_, fun _ ↦ by norm_num⟩
  simp [div_eq_mul_inv]
  ring

theorem isParabolicSobolevPair_dim_one_top_four : IsParabolicSobolevPair 1 ∞ 4 := by
  rw [isParabolicSobolevPair_dim_one_iff]
  norm_num

theorem isParabolicSobolevPair_dim_two_four_four : IsParabolicSobolevPair 2 4 4 := by
  rw [isParabolicSobolevPair_dim_two_iff]
  norm_num

theorem isParabolicSobolevPair_dim_three_three_four : IsParabolicSobolevPair 3 3 4 := by
  rw [isParabolicSobolevPair_dim_ge_three_iff (by norm_num)]
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · norm_num

theorem isParabolicSobolevPair_dim_three_six_two : IsParabolicSobolevPair 3 6 2 := by
  rw [isParabolicSobolevPair_dim_ge_three_iff (by norm_num)]
  refine ⟨le_rfl, by norm_num, ?_, ?_⟩
  · rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · norm_num

end Exponents

/-! ### 1D `L^∞` interpolation on test functions -/

section OneDimEndpoint

private lemma eLpNorm_top_le_real_of_hasCompactSupport {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v)
    (hvc : HasCompactSupport v) :
    eLpNorm v ∞ volume ≤
      eLpNorm v 2 volume ^ (1 / 2 : ℝ) * eLpNorm (fderiv ℝ v) 2 volume ^ (1 / 2 : ℝ) := by
  obtain ⟨R, hR⟩ := hvc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set R₀ : ℝ := max R 0
  have hR₀ : tsupport v ⊆ Metric.closedBall (0 : ℝ) R₀ :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))
  let f : ℝ → ℝ := fun t ↦ |v t| * ‖fderiv ℝ v t‖
  have hf_meas : AEStronglyMeasurable f volume :=
    (hv.continuous.abs.mul (hv.continuous_fderiv one_ne_zero).norm).aestronglyMeasurable
  have hv_mem2 : MemLp v 2 volume := hv.continuous.memLp_of_hasCompactSupport hvc
  have hdv_mem2 : MemLp (fderiv ℝ v) 2 volume :=
    (hv.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hvc.fderiv (𝕜 := ℝ))
  have hf_lint : ∫⁻ t, ‖f t‖ₑ ≤ eLpNorm v 2 volume * eLpNorm (fderiv ℝ v) 2 volume := by
    have htr : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 := ⟨by rw [inv_one, ENNReal.inv_two_add_inv_two]⟩
    rw [← eLpNorm_one_eq_lintegral_eNorm hf_meas]
    have hfn : (fun t ↦ ‖f t‖ₑ) = (fun t ↦ ‖v t‖ₑ * ‖fderiv ℝ v t‖ₑ) := by
      ext t
      dsimp [f]
      rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_mul (abs_nonneg _),
        ← Real.eNorm_eq_ofReal (abs_nonneg _), Real.eNorm_abs, ofReal_norm]
    rw [← eLpNorm_eNorm _ hf_meas, hfn]
    exact (eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal
      hv.continuous.aestronglyMeasurable.eNorm.aestronglyMeasurable
      (hv.continuous_fderiv one_ne_zero).aestronglyMeasurable.eNorm.aestronglyMeasurable).trans_eq
      (by rw [eLpNorm_eNorm _ hv.continuous.aestronglyMeasurable,
            eLpNorm_eNorm _ (hv.continuous_fderiv one_ne_zero).aestronglyMeasurable])
  have hf_int : Integrable f volume := by
    rw [← memLp_one_iff_integrable, memLp_iff_eLpNorm_of_ne_zero one_ne_zero,
      eLpNorm_one_eq_lintegral_eNorm hf_meas]
    exact hf_lint.trans_lt (ENNReal.mul_lt_top hv_mem2.eLpNorm_lt_top hdv_mem2.eLpNorm_lt_top)
  have hf_eq : ENNReal.ofReal (∫ t, f t) = ∫⁻ t, ‖f t‖ₑ := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall fun _ ↦ by positivity)]
    congr 1; ext t; rw [Real.eNorm_eq_ofReal (by positivity)]
  have hpoint (x : ℝ) : ‖v x‖ ^ 2 ≤ ∫ t, f t := by
    set a : ℝ := min x (-R₀) - 1
    set b : ℝ := max x R₀ + 1
    have hax : a ≤ x := by linarith [min_le_left x (-R₀)]
    have hxb : x ≤ b := by linarith [le_max_left x R₀]
    have hva : v a = 0 := image_eq_zero_of_notMem_tsupport fun ha ↦ by
      have := hR₀ ha
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at this
      linarith [min_le_right x (-R₀)]
    have hvb : v b = 0 := image_eq_zero_of_notMem_tsupport fun hb ↦ by
      have := hR₀ hb
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at this
      linarith [le_max_right x R₀]
    let w : ℝ → ℝ := fun t ↦ v t ^ 2
    have hw_deriv : ∀ t, HasDerivAt w (2 * v t * deriv v t) t := fun t ↦ by
      have hd := (hv.differentiable one_ne_zero t).hasDerivAt
      have hmul : HasDerivAt (v * v) (deriv v t * v t + v t * deriv v t) t := hd.mul hd
      rw [show (v * v) = w from by ext s; simp [w, pow_two]] at hmul
      exact hmul.congr_deriv (by ring)
    have hw_int (c d : ℝ) : IntervalIntegrable (fun t ↦ 2 * v t * deriv v t) volume c d :=
      ((continuous_const.mul hv.continuous).mul (hv.continuous_deriv le_rfl)).intervalIntegrable c d
    have hleft : v x ^ 2 ≤ ∫ t in Set.Ioc a x, 2 * f t := by
      have hftc :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hw_deriv t) (hw_int a x)
      rw [intervalIntegral.integral_of_le hax] at hftc
      have hwa : w x - w a = v x ^ 2 := by simp [w, hva]
      rw [hwa] at hftc
      calc v x ^ 2 ≤ |∫ t in Set.Ioc a x, 2 * v t * deriv v t| := hftc ▸ le_abs_self _
        _ ≤ ∫ t in Set.Ioc a x, |2 * v t * deriv v t| := abs_integral_le_integral_abs
        _ = ∫ t in Set.Ioc a x, 2 * f t := by
            refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
            dsimp [f]; rw [abs_mul, abs_mul, abs_two, ← Real.norm_eq_abs (deriv v t),
              norm_deriv_eq_norm_fderiv, mul_assoc]
    have hright : v x ^ 2 ≤ ∫ t in Set.Ioc x b, 2 * f t := by
      have hftc :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hw_deriv t) (hw_int x b)
      rw [intervalIntegral.integral_of_le hxb] at hftc
      have hwb : w b - w x = -v x ^ 2 := by simp [w, hvb]
      rw [hwb] at hftc
      have hneg : v x ^ 2 = -(∫ t in Set.Ioc x b, 2 * v t * deriv v t) := by linarith
      calc v x ^ 2 ≤ |∫ t in Set.Ioc x b, 2 * v t * deriv v t| := hneg ▸ neg_le_abs _
        _ ≤ ∫ t in Set.Ioc x b, |2 * v t * deriv v t| := abs_integral_le_integral_abs
        _ = ∫ t in Set.Ioc x b, 2 * f t := by
            refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
            dsimp [f]; rw [abs_mul, abs_mul, abs_two, ← Real.norm_eq_abs (deriv v t),
              norm_deriv_eq_norm_fderiv, mul_assoc]
    have hsum : 2 * v x ^ 2 ≤ ∫ t, 2 * f t := by
      have h2f : Integrable (fun t ↦ 2 * f t) volume := hf_int.const_mul 2
      calc 2 * v x ^ 2 ≤ (∫ t in Set.Ioc a x, 2 * f t) + ∫ t in Set.Ioc x b, 2 * f t := by linarith
        _ = ∫ t in Set.Ioc a b, 2 * f t := by
            rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
              h2f.integrableOn h2f.integrableOn, Set.Ioc_union_Ioc_eq_Ioc hax hxb]
        _ ≤ ∫ t, 2 * f t := setIntegral_le_integral h2f (Eventually.of_forall fun _ ↦ by positivity)
    rw [integral_const_mul] at hsum
    rw [Real.norm_eq_abs, sq_abs]
    linarith
  have hpoint_e (x : ℝ) :
      ‖v x‖ₑ ≤ eLpNorm v 2 volume ^ (1 / 2 : ℝ) * eLpNorm (fderiv ℝ v) 2 volume ^ (1 / 2 : ℝ) := by
    have h2 : ‖v x‖ₑ ^ (2 : ℝ) ≤ eLpNorm v 2 volume * eLpNorm (fderiv ℝ v) 2 volume := by
      rw [← ofReal_norm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow (norm_nonneg _) 2]
      exact (ENNReal.ofReal_le_ofReal (hpoint x)).trans (hf_eq ▸ hf_lint)
    have hpow := ENNReal.rpow_le_rpow h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at hpow
    exact hpow
  rw [eLpNorm_exponent_top hv.continuous.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall hpoint_e)

private lemma exists_pos_eLpNorm_top_le_dim_one {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    (mu : Measure E) [mu.IsAddHaarMeasure] (hdim : finrank ℝ E = 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Omega : Opens E) (phi : 𝓓(Omega, ℝ)),
      eLpNorm (phi : E → ℝ) ∞ mu ≤
        ENNReal.ofReal K * eLpNorm (phi : E → ℝ) 2 mu ^ (1 / 2 : ℝ) *
          eLpNorm (fderiv ℝ (phi : E → ℝ)) 2 mu ^ (1 / 2 : ℝ) := by
  let b := Module.finBasisOfFinrankEq ℝ E hdim
  have hb0 : ‖b 0‖ ≠ 0 := norm_ne_zero_iff.mpr (b.ne_zero 0)
  let φ_lin : ℝ ≃ₗ[ℝ] E := (LinearEquiv.smulOfNeZero ℝ ℝ (‖b 0‖)⁻¹ (inv_ne_zero hb0)).trans
    ((LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans b.equivFun.symm)
  let φ : ℝ ≃ₗᵢ[ℝ] E :=
    { φ_lin with
      norm_map' := fun t ↦ by
        have h : φ_lin t = (‖b 0‖⁻¹ * t) • b 0 := by
          simp [φ_lin, LinearEquiv.funUnique, Basis.equivFun_symm_apply]
        rw [h, norm_smul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), mul_assoc, mul_comm |t|, ← mul_assoc,
          inv_mul_cancel₀ hb0, one_mul]
        rfl }
  let ν : Measure E := Measure.map φ volume
  have : ν.IsAddHaarMeasure := φ.toContinuousLinearEquiv.isAddHaarMeasure_map volume
  let c : ℝ≥0 := Measure.addHaarScalarFactor mu ν
  have hc_pos : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure mu ν
  have hμ_eq : mu = (c : ℝ≥0∞) • ν := by rw [Measure.isAddLeftInvariant_eq_smul mu ν]; rfl
  have hc_ne0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc_pos.ne'
  have hc_nt : (c : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  refine ⟨(c : ℝ) ^ (-1 / 2 : ℝ), Real.rpow_pos_of_pos (mod_cast hc_pos) _, fun Omega phi ↦ ?_⟩
  let u : E → ℝ := phi
  let v : ℝ → ℝ := u ∘ φ
  have hu_cd : ContDiff ℝ 1 u := phi.contDiff.of_le (by simp)
  have hv_cd : ContDiff ℝ 1 v := hu_cd.comp φ.contDiff
  have hv_supp : HasCompactSupport v :=
    phi.hasCompactSupport.comp_homeomorph φ.toHomeomorph
  have hsc_top : eLpNorm u ∞ mu = eLpNorm v ∞ volume := by
    rw [hμ_eq, eLpNorm_smul_measure_of_ne_zero hc_ne0, ENNReal.div_top, ENNReal.toReal_zero,
      ENNReal.rpow_zero, one_smul,
      eLpNorm_map_measure hu_cd.continuous.aestronglyMeasurable φ.continuous.aemeasurable]
  have hsc_two : eLpNorm u 2 mu = (c : ℝ≥0∞) ^ (2 : ℝ)⁻¹ * eLpNorm v 2 volume := by
    rw [hμ_eq, eLpNorm_smul_measure_of_ne_zero hc_ne0, one_div, ENNReal.toReal_inv,
      show (2 : ℝ≥0∞).toReal = 2 by norm_num, smul_eq_mul,
      eLpNorm_map_measure hu_cd.continuous.aestronglyMeasurable φ.continuous.aemeasurable]
  have hsc_du : eLpNorm (fderiv ℝ u) 2 mu =
      (c : ℝ≥0∞) ^ (2 : ℝ)⁻¹ * eLpNorm (fderiv ℝ v) 2 volume := by
    rw [hμ_eq, eLpNorm_smul_measure_of_ne_zero hc_ne0, one_div, ENNReal.toReal_inv,
      show (2 : ℝ≥0∞).toReal = 2 by norm_num, smul_eq_mul,
      ← eLpNorm_norm _ (hu_cd.continuous_fderiv one_ne_zero).aestronglyMeasurable,
      eLpNorm_map_measure (hu_cd.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable
        φ.continuous.aemeasurable,
      ← eLpNorm_norm _ (hv_cd.continuous_fderiv one_ne_zero).aestronglyMeasurable]
    congr 2; ext t
    change ‖fderiv ℝ u (φ t)‖ = ‖fderiv ℝ v t‖
    rw [((hu_cd.differentiable one_ne_zero (φ t)).hasFDerivAt.comp t
        (φ : ℝ →L[ℝ] E).hasFDerivAt).fderiv, (fderiv ℝ u (φ t)).opNorm_comp_linearIsometryEquiv φ]
  have hinv_u : eLpNorm v 2 volume = (c : ℝ≥0∞) ^ (-(2 : ℝ)⁻¹) * eLpNorm u 2 mu := by
    rw [hsc_two, ← mul_assoc, ← ENNReal.rpow_add _ _ hc_ne0 hc_nt, neg_add_cancel,
      ENNReal.rpow_zero, one_mul]
  have hinv_du : eLpNorm (fderiv ℝ v) 2 volume =
      (c : ℝ≥0∞) ^ (-(2 : ℝ)⁻¹) * eLpNorm (fderiv ℝ u) 2 mu := by
    rw [hsc_du, ← mul_assoc, ← ENNReal.rpow_add _ _ hc_ne0 hc_nt, neg_add_cancel,
      ENNReal.rpow_zero, one_mul]
  rw [hsc_top]
  refine (eLpNorm_top_le_real_of_hasCompactSupport hv_cd hv_supp).trans_eq ?_
  rw [hinv_u, hinv_du, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
    show (c : ℝ≥0∞) ^ (-(2 : ℝ)⁻¹ * (1 / 2 : ℝ)) * eLpNorm u 2 mu ^ (1 / 2 : ℝ) *
        ((c : ℝ≥0∞) ^ (-(2 : ℝ)⁻¹ * (1 / 2 : ℝ)) * eLpNorm (fderiv ℝ u) 2 mu ^ (1 / 2 : ℝ)) =
      ((c : ℝ≥0∞) ^ (-(2 : ℝ)⁻¹ * (1 / 2 : ℝ)) * (c : ℝ≥0∞) ^ (-(2 : ℝ)⁻¹ * (1 / 2 : ℝ))) *
        eLpNorm u 2 mu ^ (1 / 2 : ℝ) * eLpNorm (fderiv ℝ u) 2 mu ^ (1 / 2 : ℝ) by ring,
    ← ENNReal.rpow_add _ _ hc_ne0 hc_nt,
    show -(2 : ℝ)⁻¹ * (1 / 2 : ℝ) + -(2 : ℝ)⁻¹ * (1 / 2 : ℝ) = (-1 / 2 : ℝ) by norm_num,
    ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_pos (mod_cast hc_pos)]

end OneDimEndpoint

/-! ### Unified spatial Gagliardo--Nirenberg inequality on `W^{1,2}_0(Ω, μ)` -/

section UnifiedDirichletGN

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]

/-- **Unified spatial multiplicative Gagliardo--Nirenberg inequality on `W^{1,2}_0(Ω, μ)`** across
all dimensions `n = finrank ℝ E ≥ 1` and all admissible exponents `2 ≤ q ≤ ∞` (`q < ∞` if
`n = 2`, `q ≤ 2n / (n - 2)` if `n ≥ 3`). The constant `K > 0` depends only on `(E, μ, q)` and is
independent of the open domain `Ω`. -/
theorem exists_pos_eLpNorm_value_le_dirichletGN (q : ℝ≥0∞)
    (hq : IsDirichletGNExponent (finrank ℝ E) q) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Omega : Opens E) {u : W1p mu Omega 2},
      u ∈ w1p0Submodule mu Omega 2 →
      eLpNorm (W1p.value u : E → ℝ) q (mu.restrict Omega) ≤
        ENNReal.ofReal K *
          eLpNorm (W1p.value u : E → ℝ) 2 (mu.restrict Omega) ^
            (1 - dirichletGNAlpha (finrank ℝ E) q) *
          ‖W1p.gradient u‖ₑ ^ dirichletGNAlpha (finrank ℝ E) q := by
  have hα := hq.dirichletGNAlpha_mem_Icc
  rcases eq_or_ne q ∞ with rfl | hq_top
  · have hdim1 : finrank ℝ E = 1 := by
      have hn1 := hq.1
      have hn2 : finrank ℝ E ≠ 2 := fun h2 ↦ hq.2.2.1 h2 rfl
      have hn3 : ¬ 3 ≤ finrank ℝ E := fun h3 ↦ by
        have := hq.2.2.2 h3
        rw [top_le_iff] at this
        exact ENNReal.ofReal_ne_top this
      omega
    obtain ⟨K, hK, htest⟩ := exists_pos_eLpNorm_top_le_dim_one mu hdim1
    refine ⟨K, hK, fun Omega u hu ↦ ?_⟩
    have hα_half : dirichletGNAlpha (finrank ℝ E) ∞ = 1 / 2 := by
      rw [hdim1, dirichletGNAlpha_top]; norm_num
    rw [hα_half, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Lp.eNorm_def,
      ENNReal.ofReal_eq_coe_nnreal hK.le]
    exact W1p.eLpNorm_value_le_mul_rpow_mul_rpow_of_forall_testFunction
      (by norm_num) (by norm_num)
      (fun phi ↦ by simpa only [ENNReal.ofReal_eq_coe_nnreal hK.le] using htest Omega phi) hu
  · set q' : ℝ≥0 := q.toNNReal
    have hq'_coe : (q' : ℝ≥0∞) = q := ENNReal.coe_toNNReal hq_top
    have h2q' : (2 : ℝ≥0) ≤ q' := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_ofNat, hq'_coe]
      exact hq.2.1
    have hq'_pos : 0 < q' := lt_of_lt_of_le (by norm_num) h2q'
    have hpr : 2 < finrank ℝ E →
        (q' : ℝ) ≤ MeasureTheory.sobolevCriticalExponent (finrank ℝ E) 2 := by
      intro h2n
      rw [MeasureTheory.sobolevCriticalExponent_two h2n.ne']
      have hcrit := hq.2.2.2 (by omega)
      have hsub : (0 : ℝ) < (finrank ℝ E : ℝ) - 2 := by
        have : (2 : ℝ) < finrank ℝ E := by exact_mod_cast h2n
        linarith
      have hnn : 0 ≤ 2 * (finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - 2) := by positivity
      have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcrit
      simpa [q', ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_ofReal hnn] using htoReal
    obtain ⟨K, hK, hgn⟩ := MeasureTheory.exists_pos_eLpNorm_le_gagliardoNirenberg_two mu (F' := ℝ)
      hq.1 (by norm_num : (0 : ℝ≥0) < 2) h2q' hpr
    have hα_eq : dirichletGNAlpha (finrank ℝ E) q =
        MeasureTheory.gagliardoNirenbergExponent (finrank ℝ E) q' 2 2 := by
      rw [← hq'_coe]
      exact dirichletGNAlpha_eq_gagliardoNirenbergExponent (finrank ℝ E) hq'_pos
    refine ⟨K, hK, fun Omega u hu ↦ ?_⟩
    rw [← Lp.eNorm_def, ENNReal.ofReal_eq_coe_nnreal hK.le]
    refine W1p.eLpNorm_value_le_mul_rpow_mul_rpow_of_forall_testFunction
      (sub_nonneg.mpr hα.2) hα.1 (fun phi ↦ ?_) hu
    have hmem := MeasureTheory.memSobolevW1_of_hasCompactSupport (μ := mu)
      (phi.contDiff.of_le (by simp)) phi.hasCompactSupport 2 2
    have hgn_phi := (hgn hmem).2.1
    norm_num at hgn_phi
    simpa only [hq'_coe, hα_eq, ENNReal.ofReal_eq_coe_nnreal hK.le] using hgn_phi

/-- Canonical spatial Gagliardo--Nirenberg interpolation constant `K(E, μ, q) > 0` for
`W^{1,2}_0(Ω, μ) ↪ L^q(Ω, μ)`, independent of the open set `Ω`. -/
def dirichletGNConst (mu : Measure E) [mu.IsAddHaarMeasure] (q : ℝ≥0∞)
    (hq : IsDirichletGNExponent (finrank ℝ E) q) : ℝ :=
  Classical.choose (exists_pos_eLpNorm_value_le_dirichletGN (mu := mu) q hq)

/-- Strict positivity of the canonical Gagliardo--Nirenberg constant `dirichletGNConst mu q hq`. -/
theorem dirichletGNConst_pos {q : ℝ≥0∞} (hq : IsDirichletGNExponent (finrank ℝ E) q) :
    0 < dirichletGNConst mu q hq :=
  (Classical.choose_spec (exists_pos_eLpNorm_value_le_dirichletGN (mu := mu) q hq)).1

/-- Spatial Gagliardo--Nirenberg `eLpNorm` bound on `W^{1,2}_0(Ω, μ)` with named constant
`dirichletGNConst mu q hq`. -/
theorem eLpNorm_value_le_dirichletGNConst {Omega : Opens E} {q : ℝ≥0∞}
    (hq : IsDirichletGNExponent (finrank ℝ E) q) {u : W1p mu Omega 2}
    (hu : u ∈ w1p0Submodule mu Omega 2) :
    eLpNorm (W1p.value u : E → ℝ) q (mu.restrict Omega) ≤
      ENNReal.ofReal (dirichletGNConst mu q hq) *
        eLpNorm (W1p.value u : E → ℝ) 2 (mu.restrict Omega) ^
          (1 - dirichletGNAlpha (finrank ℝ E) q) *
        ‖W1p.gradient u‖ₑ ^ dirichletGNAlpha (finrank ℝ E) q :=
  (Classical.choose_spec (exists_pos_eLpNorm_value_le_dirichletGN (mu := mu) q hq)).2 Omega hu

/-- Every `u ∈ W^{1,2}_0(Ω, μ)` has value in `L^q(Ω, μ)` for every GN-admissible `q`
(including `q = ∞` in dimension `1`). -/
theorem memLp_value_of_isDirichletGNExponent {Omega : Opens E} {q : ℝ≥0∞}
    (hq : IsDirichletGNExponent (finrank ℝ E) q) {u : W1p mu Omega 2}
    (hu : u ∈ w1p0Submodule mu Omega 2) :
    MemLp (W1p.value u : E → ℝ) q (mu.restrict Omega) := by
  have hq0 : q ≠ 0 := (lt_of_lt_of_le (by norm_num) hq.2.1).ne'
  refine (memLp_iff_eLpNorm_of_ne_zero hq0).mpr
    ((eLpNorm_value_le_dirichletGNConst hq hu).trans_lt ?_)
  have hα := hq.dirichletGNAlpha_mem_Icc
  exact ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hα.2) (Lp.memLp (W1p.value u)).eLpNorm_ne_top))
    (ENNReal.rpow_lt_top_of_nonneg hα.1 eNorm_ne_top)

/-- Real-valued spatial Gagliardo--Nirenberg inequality on `W^{1,2}_0(Ω, μ)`. -/
theorem toReal_eLpNorm_value_le_dirichletGNConst {Omega : Opens E} {q : ℝ≥0∞}
    (hq : IsDirichletGNExponent (finrank ℝ E) q) {u : W1p mu Omega 2}
    (hu : u ∈ w1p0Submodule mu Omega 2) :
    (eLpNorm (W1p.value u : E → ℝ) q (mu.restrict Omega)).toReal ≤
      dirichletGNConst mu q hq *
        ‖W1p.value u‖ ^ (1 - dirichletGNAlpha (finrank ℝ E) q) *
        ‖W1p.gradient u‖ ^ dirichletGNAlpha (finrank ℝ E) q := by
  have hα := hq.dirichletGNAlpha_mem_Icc
  have hnt : ENNReal.ofReal (dirichletGNConst mu q hq) *
      eLpNorm (W1p.value u : E → ℝ) 2 (mu.restrict Omega) ^
        (1 - dirichletGNAlpha (finrank ℝ E) q) *
      ‖W1p.gradient u‖ₑ ^ dirichletGNAlpha (finrank ℝ E) q ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hα.2)
          (Lp.memLp (W1p.value u)).eLpNorm_ne_top))
      (ENNReal.rpow_ne_top_of_nonneg hα.1 eNorm_ne_top)
  have hreal := ENNReal.toReal_mono hnt (eLpNorm_value_le_dirichletGNConst hq hu)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (dirichletGNConst_pos hq).le,
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← Lp.norm_def, toReal_eNorm] at hreal

/-- Spatial Gagliardo--Nirenberg `eLpNorm` bound on `W^{1,2}_0(Ω, μ)` indexed by an admissible
parabolic Sobolev pair `(q, r)` with exponent `2 * (r⁻¹).toReal`. -/
theorem eLpNorm_value_le_parabolicSobolev {Omega : Opens E} {q r : ℝ≥0∞}
    (hqr : IsParabolicSobolevPair (finrank ℝ E) q r) {u : W1p mu Omega 2}
    (hu : u ∈ w1p0Submodule mu Omega 2) :
    eLpNorm (W1p.value u : E → ℝ) q (mu.restrict Omega) ≤
      ENNReal.ofReal (dirichletGNConst mu q hqr.isDirichletGNExponent.1) *
        eLpNorm (W1p.value u : E → ℝ) 2 (mu.restrict Omega) ^ (1 - 2 * (r⁻¹).toReal) *
        ‖W1p.gradient u‖ₑ ^ (2 * (r⁻¹).toReal) := by
  simpa only [hqr.isDirichletGNExponent.2] using
    eLpNorm_value_le_dirichletGNConst hqr.isDirichletGNExponent.1 hu

/-- Real-valued spatial Gagliardo--Nirenberg bound on `W^{1,2}_0(Ω, μ)` indexed by an admissible
parabolic Sobolev pair `(q, r)` with exponent `2 * (r⁻¹).toReal`. -/
theorem toReal_eLpNorm_value_le_parabolicSobolev {Omega : Opens E} {q r : ℝ≥0∞}
    (hqr : IsParabolicSobolevPair (finrank ℝ E) q r) {u : W1p mu Omega 2}
    (hu : u ∈ w1p0Submodule mu Omega 2) :
    (eLpNorm (W1p.value u : E → ℝ) q (mu.restrict Omega)).toReal ≤
      dirichletGNConst mu q hqr.isDirichletGNExponent.1 *
        ‖W1p.value u‖ ^ (1 - 2 * (r⁻¹).toReal) *
        ‖W1p.gradient u‖ ^ (2 * (r⁻¹).toReal) := by
  simpa only [hqr.isDirichletGNExponent.2] using
    toReal_eLpNorm_value_le_dirichletGNConst hqr.isDirichletGNExponent.1 hu

end UnifiedDirichletGN

/-! ### Non-vacuity and boundary-condition necessity witnesses -/

section Witnesses

private lemma exists_w1p0_ball_dirichletGN_pos_general {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    (mu : Measure E) [mu.IsAddHaarMeasure] (hn : 1 ≤ finrank ℝ E)
    {q : ℝ≥0∞} (hq : IsDirichletGNExponent (finrank ℝ E) q) :
    let Omega : Opens E := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ u : W1p mu Omega 2, u ∈ w1p0Submodule mu Omega 2 ∧
      0 < ‖W1p.value u‖ ∧ 0 < ‖W1p.gradient u‖ ∧
      0 < eLpNorm (W1p.value u : E → ℝ) q (mu.restrict Omega) ∧
      (eLpNorm (W1p.value u : E → ℝ) q (mu.restrict Omega)).toReal ≤
        dirichletGNConst mu q hq *
          ‖W1p.value u‖ ^ (1 - dirichletGNAlpha (finrank ℝ E) q) *
          ‖W1p.gradient u‖ ^ dirichletGNAlpha (finrank ℝ E) q := by
  intro Omega
  obtain ⟨g, hgs, hgc, hg, _, hgx⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
      (Omega.isOpen.mem_nhds (Metric.mem_ball_self zero_lt_one))
  let phi : 𝓓(Omega, ℝ) := ⟨g, hg, hgc, hgs⟩
  let u : W1p mu Omega 2 := W1p.ofTestFunctionₗ mu Omega 2 phi
  have hu : u ∈ w1p0Submodule mu Omega 2 := W1p.ofTestFunctionₗ_mem_w1p0Submodule phi
  have hval_pos : 0 < ‖W1p.value u‖ := by
    rw [norm_pos_iff]
    intro h0
    have hval_ae : (W1p.value u : E → ℝ) =ᵐ[mu.restrict Omega] 0 := by
      rw [h0]; exact Lp.coeFn_zero ℝ 2 (mu.restrict Omega)
    have hg_ae : g =ᵐ[mu.restrict Omega] (0 : E → ℝ) := by
      have h1 : W1p.value u = testFunctionLp (mu := mu) (Omega := Omega) 2 phi :=
        W1p.value_ofTestFunctionₗ phi
      filter_upwards [testFunctionLp_apply_ae (mu := mu) (Omega := Omega) 2 phi,
        hval_ae] with x hx1 hx2
      have hx1' : W1p.value u x = g x := by rw [h1]; exact hx1
      rw [← hx1', hx2, Pi.zero_apply]
    have hg0 : g 0 = 0 :=
      Measure.eqOn_open_of_ae_eq hg_ae Omega.isOpen (hg.continuous.continuousOn) continuousOn_const
        (Metric.mem_ball_self zero_lt_one)
    linarith
  have hgrad_pos : 0 < ‖W1p.gradient u‖ := by
    rw [norm_pos_iff]
    intro h0
    have hgrad_ae : (W1p.gradient u : E → E) =ᵐ[mu.restrict Omega] 0 := by
      rw [h0]; exact Lp.coeFn_zero E 2 (mu.restrict Omega)
    have hgrad_u_eq : W1p.gradient u =
        gradientTestFunctionLp (mu := mu) (Omega := Omega) 2 phi :=
      W1p.gradient_ofTestFunctionₗ phi
    have hgrad_phi : _root_.gradient g =ᵐ[mu.restrict Omega] (0 : E → E) := by
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) (Omega := Omega) 2 phi,
        hgrad_ae] with x hx1 hx2
      have hx1' : W1p.gradient u x = _root_.gradient g x := by rw [hgrad_u_eq]; exact hx1
      rw [← hx1', hx2]
    have hcont : Continuous (_root_.gradient g) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp
        ((hg.of_le (by simp)).continuous_fderiv one_ne_zero)
    have hgrad_eq : ∀ x ∈ (Omega : Set E), _root_.gradient g x = 0 :=
      Measure.eqOn_open_of_ae_eq hgrad_phi Omega.isOpen hcont.continuousOn continuousOn_const
    have hfd_eq : ∀ x, fderiv ℝ g x = 0 := fun x ↦ by
      by_cases hx : x ∈ (Omega : Set E)
      · have hg0 := hgrad_eq x hx
        have hdual := congrArg (InnerProductSpace.toDual ℝ E) hg0
        simpa [_root_.gradient, map_zero] using hdual
      · have hnot : x ∉ tsupport g := fun hm ↦ hx (hgs hm)
        have hzero_nhds : g =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
        rw [hzero_nhds.fderiv_eq]; simp
    have hconst : ∀ x : E, g x = g 0 := fun x ↦
      is_const_of_fderiv_eq_zero ((hg.of_le (by simp)).differentiable one_ne_zero) hfd_eq x 0
    have hne : Nontrivial E := (finrank_pos_iff (R := ℝ) (M := E)).mp (by omega)
    obtain ⟨v0, hv0⟩ := exists_ne (0 : E)
    let p : E := (2 / ‖v0‖) • v0
    have hp_out : p ∉ (Omega : Set E) := by
      have hv0_norm : ‖v0‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
      simp [Omega, Metric.mem_ball, dist_zero_right, p, norm_smul, div_mul_cancel₀ _ hv0_norm]
    have hp_zero : g p = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hp_out (hgs hm)
    linarith [hconst p, hp_zero, hgx]
  have hq_ne0 : q ≠ 0 := (lt_of_lt_of_le (by norm_num) hq.2.1).ne'
  have hq_pos : 0 < eLpNorm (W1p.value u : E → ℝ) q (mu.restrict Omega) := by
    rw [pos_iff_ne_zero]
    intro h0
    rw [eLpNorm_eq_zero_iff hq_ne0] at h0
    have hval0 : W1p.value u = 0 :=
      Lp.ext (h0.trans (Lp.coeFn_zero ℝ 2 (mu.restrict Omega)).symm)
    rw [hval0, norm_zero] at hval_pos
    exact lt_irrefl _ hval_pos
  exact ⟨u, hu, hval_pos, hgrad_pos, hq_pos, toReal_eLpNorm_value_le_dirichletGNConst hq hu⟩

/-- Active positive witness on `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`): on the unit ball
`B_1(0)`, there exists `u ∈ W^{1,2}_0(B_1(0))` with strictly positive `L^2`, `L^q`, and gradient
norms satisfying the Gagliardo--Nirenberg inequality for every admissible `q`. -/
theorem exists_w1p0_euclideanSpace_dirichletGN_pos {n : ℕ} (hn : 1 ≤ n) {q : ℝ≥0∞}
    (hq : IsDirichletGNExponent n q) :
    ∃ u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n)))
        ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ 2,
      u ∈ w1p0Submodule volume ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ 2 ∧
      0 < ‖W1p.value u‖ ∧ 0 < ‖W1p.gradient u‖ ∧
      0 < eLpNorm (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) q
        (volume.restrict (Metric.ball 0 1)) ∧
      (eLpNorm (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) q
          (volume.restrict (Metric.ball 0 1))).toReal ≤
        dirichletGNConst (volume : Measure (EuclideanSpace ℝ (Fin n))) q
            (by simpa [finrank_euclideanSpace_fin] using hq) *
          ‖W1p.value u‖ ^ (1 - dirichletGNAlpha n q) *
          ‖W1p.gradient u‖ ^ dirichletGNAlpha n q := by
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hq' : IsDirichletGNExponent (finrank ℝ (EuclideanSpace ℝ (Fin n))) q := by
    rw [hfin]; exact hq
  have hres := exists_w1p0_ball_dirichletGN_pos_general
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (by omega) hq'
  simpa only [Opens.coe_mk, hfin] using hres

/-- **Boundary-condition necessity witness**: on any nonempty bounded open set `Ω ⊆ E` with
`1 ≤ finrank ℝ E` and `2 < q` (so `0 < dirichletGNAlpha (finrank ℝ E) q`), the constant function
`W1p.const 1 ∈ W^{1,2}(Ω, μ)` has zero gradient and positive `L^q` norm, refuting the
Gagliardo--Nirenberg inequality without the homogeneous Dirichlet condition
`u ∈ W^{1,2}_0(Ω, μ)`. -/
theorem not_exists_dirichletGN_without_zero_boundary {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    (hn : 1 ≤ finrank ℝ E) (hOmega : (Omega : Set E).Nonempty)
    (hbound : Bornology.IsBounded (Omega : Set E)) {q : ℝ≥0∞} (hq : 2 < q) :
    ¬ ∃ K : ℝ, ∀ u : W1p mu Omega 2,
      eLpNorm (W1p.value u : E → ℝ) q (mu.restrict Omega) ≤
        ENNReal.ofReal K *
          eLpNorm (W1p.value u : E → ℝ) 2 (mu.restrict Omega) ^
            (1 - dirichletGNAlpha (finrank ℝ E) q) *
          ‖W1p.gradient u‖ₑ ^ dirichletGNAlpha (finrank ℝ E) q := by
  have hfin : IsFiniteMeasure (mu.restrict (Omega : Set E)) :=
    isFiniteMeasure_restrict.2 hbound.measure_lt_top.ne
  rintro ⟨K, hK⟩
  let u : W1p mu Omega 2 := W1p.const 1
  have hu := hK u
  have hα_pos : 0 < dirichletGNAlpha (finrank ℝ E) q := dirichletGNAlpha_pos hn hq
  have hrhs : ENNReal.ofReal K *
      eLpNorm (W1p.value u : E → ℝ) 2 (mu.restrict Omega) ^
        (1 - dirichletGNAlpha (finrank ℝ E) q) *
      ‖W1p.gradient u‖ₑ ^ dirichletGNAlpha (finrank ℝ E) q = 0 := by
    rw [show u = W1p.const 1 from rfl, W1p.gradient_const, eNorm_zero,
      ENNReal.zero_rpow_of_pos hα_pos, mul_zero]
  rw [hrhs, nonpos_iff_eq_zero] at hu
  have hval_ae : (W1p.value u : E → ℝ) =ᵐ[mu.restrict Omega] (fun _ ↦ (1 : ℝ)) := by
    rw [show u = W1p.const 1 from rfl, W1p.value_const]
    exact Lp.coeFn_const 2 (mu.restrict Omega) 1
  have hq0 : q ≠ 0 := (lt_trans (by norm_num) hq).ne'
  have hμ_pos : 0 < mu (Omega : Set E) := Omega.isOpen.measure_pos mu hOmega
  have hμ0 : mu.restrict (Omega : Set E) ≠ 0 := by
    intro h0
    have := congrArg (fun m : Measure E ↦ m Set.univ) h0
    simp only [Measure.restrict_apply MeasurableSet.univ, univ_inter, FunLike.coe_zero,
      Pi.zero_apply] at this
    exact hμ_pos.ne' this
  rw [eLpNorm_congr_ae hval_ae, eLpNorm_const (1 : ℝ) hq0 hμ0, eNorm_one, one_mul,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, one_div] at hu
  have hpow_ne0 : mu (Omega : Set E) ^ q.toReal⁻¹ ≠ 0 := by
    intro h0
    rcases ENNReal.rpow_eq_zero_iff.mp h0 with ⟨hzero, _⟩ | ⟨htop, _⟩
    · exact hμ_pos.ne' hzero
    · exact hbound.measure_lt_top.ne htop
  exact hpow_ne0 hu

/-- Concrete `EuclideanSpace ℝ (Fin n)` specialization of
`not_exists_dirichletGN_without_zero_boundary` on the unit ball `B_1(0)`. -/
theorem not_exists_dirichletGN_without_zero_boundary_ball {n : ℕ} (hn : 1 ≤ n)
    {q : ℝ≥0∞} (hq : 2 < q) :
    let E := EuclideanSpace ℝ (Fin n)
    let Omega : Opens E := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ¬ ∃ K : ℝ, ∀ u : W1p (volume : Measure E) Omega 2,
      eLpNorm (W1p.value u : E → ℝ) q (volume.restrict Omega) ≤
        ENNReal.ofReal K *
          eLpNorm (W1p.value u : E → ℝ) 2 (volume.restrict Omega) ^
            (1 - dirichletGNAlpha (finrank ℝ E) q) *
          ‖W1p.gradient u‖ₑ ^ dirichletGNAlpha (finrank ℝ E) q :=
  not_exists_dirichletGN_without_zero_boundary
    (by simpa [finrank_euclideanSpace_fin] using hn)
    ⟨0, Metric.mem_ball_self zero_lt_one⟩ Metric.isBounded_ball hq

/-- Negative witness: `(∞, 2)` fails `IsParabolicSobolevPair` in dimension `2`. -/
theorem not_isParabolicSobolevPair_dim_two_top_two : ¬ IsParabolicSobolevPair 2 ∞ 2 := by
  simp [IsParabolicSobolevPair]

/-- Negative witness: `(2, 2)` fails `IsParabolicSobolevPair` in dimension `1` (where `4 ≤ r`). -/
theorem not_isParabolicSobolevPair_dim_one_two_two : ¬ IsParabolicSobolevPair 1 2 2 := by
  rw [isParabolicSobolevPair_dim_one_iff]
  norm_num

end Witnesses

end TauCeti
