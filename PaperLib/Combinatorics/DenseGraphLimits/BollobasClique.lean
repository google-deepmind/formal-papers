module

public import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Basic
public import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Finite

import TauCeti.Combinatorics.DenseGraphLimits.Sampling.AlmostSure.Basic

/-!
# Bollobás's Piecewise-Linear Triangle Homomorphism Density Bound

Goodman's inequality `2 * x ^ 2 - x ≤ t(K₃, G)` touches the true lower envelope of triangle
homomorphism density `t(K₃, G)` at edge density `x = t(K₂, G)` only at `x = 1` and at the balanced
complete `t`-partite Turán knots `x = 1 - 1 / t` (`1 ≤ t`), where
`t(K₃, K_t) = (t - 1)(t - 2) / t²`. Between consecutive Turán knots `[1 - 1 / t, 1 - 1 / (t + 1)]`,
Bollobás (1976) proved that the sharp lower bound on `t(K₃, G)` is **piecewise affine**, given by
the secant line `bollobasLine t x` joining the `t`-th and `(t + 1)`-st Turán points.

This file develops the piecewise-linear envelope `bollobasTriangleBound`, its admissible epigraph
region `bollobasRegion`, the exact quadratic gap identity above `2 * x ^ 2 - x`, an elementary
combinatorial proof of Bollobás's inequality for all finite simple graphs via Zykov symmetrization
and cubic weight optimization, its transfer to arbitrary graphons via almost-sure `W`-random graph
sampling, and both positive (`K_t` on `ZMod t`) and negative (nonsymmetric/reflexive relation on
`Fin 2`) sharpness witnesses.

## Main declarations

- `DenseGraphLimits.bollobasLine`, `DenseGraphLimits.bollobasTriangleBound`,
  `DenseGraphLimits.bollobasRegion`, `DenseGraphLimits.mem_bollobasRegion_iff`:
  supporting secant lines, piecewise-linear triangle lower bound, and admissible density region.
- `DenseGraphLimits.bollobasTriangleBound_zero`,
  `DenseGraphLimits.bollobasTriangleBound_one`,
  `DenseGraphLimits.bollobasTriangleBound_eq_bollobasLine_of_mem_Ico`,
  `DenseGraphLimits.bollobasTriangleBound_eq_bollobasLine_of_mem_Icc`,
  `DenseGraphLimits.bollobasTriangleBound_one_sub_inv`,
  `DenseGraphLimits.bollobasLine_le_bollobasTriangleBound`,
  `DenseGraphLimits.bollobasTriangleBound_nonneg`,
  `DenseGraphLimits.bollobasTriangleBound_le_one`,
  `DenseGraphLimits.monotoneOn_bollobasTriangleBound`,
  `DenseGraphLimits.continuousOn_bollobasTriangleBound`: evaluation and analytical API.
- `DenseGraphLimits.bollobasTriangleBound_sub_two_mul_sq_sub_of_mem_Icc`,
  `DenseGraphLimits.two_mul_sq_sub_le_bollobasTriangleBound`,
  `DenseGraphLimits.bollobasTriangleBound_eq_two_mul_sq_sub_iff`,
  `DenseGraphLimits.one_sub_inv_pair_mem_bollobasRegion`: exact quadratic gap identity above
  Goodman's bound `2 * x ^ 2 - x` and characterization of equality at Turán knots.
- `DenseGraphLimits.bollobasLine_le_homDensityFin_top_fin_three`,
  `DenseGraphLimits.bollobasTriangleBound_le_homDensityFin_top_fin_three`,
  `DenseGraphLimits.homDensityFin_pair_mem_bollobasRegion`,
  `DenseGraphLimits.bollobasLine_le_homDensity_top_fin_three`,
  `DenseGraphLimits.bollobasTriangleBound_le_homDensity_top_fin_three`,
  `DenseGraphLimits.homDensity_pair_mem_bollobasRegion`: Bollobás's bound for finite simple
  graphs and graphons.
- `DenseGraphLimits.homDensityFin_top_fin_two_top_zmod`,
  `DenseGraphLimits.homDensityFin_top_fin_three_top_zmod`,
  `DenseGraphLimits.bollobasTriangleBound_three_fourths`,
  `DenseGraphLimits.directed_triangle_density_fin_two_lt_bollobasTriangleBound`: Turán
  tightness on `ZMod t` and counterexample for nonsymmetric/reflexive binary relations.

## References

* Yaqiao Li, *Undecidability of Polynomial Inequalities in Subset Densities and Additive
  Energies*, arXiv:2505.07378 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Filter MeasureTheory Set SimpleGraph TauCeti.DenseGraphLimits
open scoped Topology

namespace DenseGraphLimits

/-! ### 1. Bollobás piecewise-linear envelope and epigraph region -/

section Envelope

/-- The `t`-th supporting secant line in Bollobás's piecewise-linear lower bound on triangle
homomorphism density at edge density `x`, joining the `t`-th and `(t + 1)`-st Turán points. -/
def bollobasLine (t : ℕ) (x : ℝ) : ℝ :=
  ((3 * (t : ℝ) ^ 2 - (t : ℝ) - 2) / ((t : ℝ) * ((t : ℝ) + 1))) * x -
    (2 * ((t : ℝ) - 1)) / ((t : ℝ) + 1)

/-- Defining equation for `bollobasLine`. -/
theorem bollobasLine_def (t : ℕ) (x : ℝ) :
    bollobasLine t x = ((3 * (t : ℝ) ^ 2 - (t : ℝ) - 2) / ((t : ℝ) * ((t : ℝ) + 1))) * x -
      (2 * ((t : ℝ) - 1)) / ((t : ℝ) + 1) := by rfl

/-- Bollobás's sharp piecewise-linear lower bound on `t(K₃, G)` in terms of `x = t(K₂, G)`,
clamped to `0` for `x < 0` and `1` for `1 ≤ x`. -/
def bollobasTriangleBound (x : ℝ) : ℝ :=
  if x < 0 then 0 else if 1 ≤ x then 1 else bollobasLine ⌊(1 - x)⁻¹⌋₊ x

/-- Defining equation for `bollobasTriangleBound`. -/
theorem bollobasTriangleBound_def (x : ℝ) : bollobasTriangleBound x =
    if x < 0 then 0 else if 1 ≤ x then 1 else bollobasLine ⌊(1 - x)⁻¹⌋₊ x := by rfl

/-- The Bollobás admissible edge-triangle density region `{(x, y) ∈ [0, 1]² | β(x) ≤ y}`. -/
def bollobasRegion : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1 ∧ bollobasTriangleBound p.1 ≤ p.2}

/-- Defining equation for `bollobasRegion`. -/
theorem bollobasRegion_def : bollobasRegion =
    {p | p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1 ∧ bollobasTriangleBound p.1 ≤ p.2} := by rfl

@[simp, grind =]
theorem mem_bollobasRegion_iff {p : ℝ × ℝ} :
    p ∈ bollobasRegion ↔
      p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1 ∧ bollobasTriangleBound p.1 ≤ p.2 := by
  rw [bollobasRegion_def]; rfl

/-- At `t = 1`, the first Bollobás supporting line vanishes identically. -/
@[simp, grind =]
theorem bollobasLine_one (x : ℝ) : bollobasLine 1 x = 0 := by rw [bollobasLine_def]; norm_num

private theorem bollobasLine_sub_two_mul_sq_sub {t : ℕ} (ht : 1 ≤ t) (x : ℝ) :
    bollobasLine t x - (2 * x ^ 2 - x) =
      2 * (x - (1 - 1 / (t : ℝ))) * ((1 - 1 / ((t : ℝ) + 1)) - x) := by
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
  rw [bollobasLine_def]; field_simp; ring

private theorem bollobasLine_mono {t : ℕ} (ht : 1 ≤ t) : Monotone (bollobasLine t) := by
  intro x y hxy; rw [bollobasLine_def, bollobasLine_def]
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hfac : 3 * (t : ℝ) ^ 2 - (t : ℝ) - 2 = ((t : ℝ) - 1) * (3 * (t : ℝ) + 2) := by ring
  have hslope : 0 ≤ (3 * (t : ℝ) ^ 2 - (t : ℝ) - 2) / ((t : ℝ) * ((t : ℝ) + 1)) :=
    div_nonneg (hfac ▸ mul_nonneg (sub_nonneg.mpr ht1) (by positivity)) (by positivity)
  linarith [mul_le_mul_of_nonneg_left hxy hslope]

private theorem continuous_bollobasLine (t : ℕ) : Continuous (bollobasLine t) := by
  rw [funext (bollobasLine_def t)]; fun_prop

@[simp, grind =]
theorem bollobasTriangleBound_zero : bollobasTriangleBound 0 = 0 := by
  rw [bollobasTriangleBound_def]; norm_num

@[simp, grind =]
theorem bollobasTriangleBound_one : bollobasTriangleBound 1 = 1 := by
  rw [bollobasTriangleBound_def]; norm_num

private theorem nat_floor_inv_one_sub_mem {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    1 ≤ ⌊(1 - x)⁻¹⌋₊ ∧
      x ∈ Set.Ico (1 - 1 / (⌊(1 - x)⁻¹⌋₊ : ℝ)) (1 - 1 / ((⌊(1 - x)⁻¹⌋₊ : ℝ) + 1)) := by
  have hsub_pos : 0 < 1 - x := sub_pos.mpr hx1
  have hone_le_inv : ((1 : ℕ) : ℝ) ≤ (1 - x)⁻¹ := by
    rw [Nat.cast_one]; exact (one_le_inv₀ hsub_pos).mpr (by linarith)
  have ht1 : 1 ≤ ⌊(1 - x)⁻¹⌋₊ := Nat.le_floor hone_le_inv
  have hfloor_le : (⌊(1 - x)⁻¹⌋₊ : ℝ) ≤ (1 - x)⁻¹ := Nat.floor_le (by positivity)
  have hlt_floor_succ : (1 - x)⁻¹ < (⌊(1 - x)⁻¹⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have ht_pos : (0 : ℝ) < (⌊(1 - x)⁻¹⌋₊ : ℝ) := by exact_mod_cast ht1
  have hle : 1 - x ≤ 1 / (⌊(1 - x)⁻¹⌋₊ : ℝ) :=
    one_div (⌊(1 - x)⁻¹⌋₊ : ℝ) ▸ (le_inv_comm₀ ht_pos hsub_pos).mp hfloor_le
  have hlt : 1 / ((⌊(1 - x)⁻¹⌋₊ : ℝ) + 1) < 1 - x :=
    one_div ((⌊(1 - x)⁻¹⌋₊ : ℝ) + 1) ▸ (inv_lt_comm₀ hsub_pos (by linarith)).mp hlt_floor_succ
  exact ⟨ht1, by linarith, by linarith⟩

/-- On the half-open Turán interval `[1 - 1 / t, 1 - 1 / (t + 1))` (`1 ≤ t`),
`bollobasTriangleBound` agrees with `bollobasLine t`. -/
theorem bollobasTriangleBound_eq_bollobasLine_of_mem_Ico {t : ℕ} {x : ℝ} (ht : 1 ≤ t)
    (hx : x ∈ Set.Ico (1 - 1 / (t : ℝ)) (1 - 1 / ((t : ℝ) + 1))) :
    bollobasTriangleBound x = bollobasLine t x := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hone_div_le : 1 / (t : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast ht) ht_pos.le
  have hx0 : ¬ x < 0 := not_lt.mpr (by linarith [hx.1])
  have hx1 : x < 1 := by linarith [hx.2, show (0 : ℝ) < 1 / ((t : ℝ) + 1) by positivity]
  have hsub_pos : 0 < 1 - x := sub_pos.mpr hx1
  have hfloor : ⌊(1 - x)⁻¹⌋₊ = t := by
    rw [Nat.floor_eq_iff (by positivity)]
    refine ⟨(le_inv_comm₀ ht_pos hsub_pos).mpr ?_, (inv_lt_comm₀ hsub_pos (by positivity)).mpr ?_⟩
    · rw [← one_div]; linarith [hx.1]
    · rw [← one_div]; linarith [hx.2]
  simp [bollobasTriangleBound_def, hx0, not_le.mpr hx1, hfloor]

/-- Adjacent Bollobás secant lines `bollobasLine t` and `bollobasLine (t + 1)` agree at the shared
Turán knot `1 - 1 / (t + 1)`, so `bollobasTriangleBound` equals `bollobasLine t` on
`[1 - 1 / t, 1 - 1 / (t + 1)]`. -/
theorem bollobasTriangleBound_eq_bollobasLine_of_mem_Icc {t : ℕ} {x : ℝ} (ht : 1 ≤ t)
    (hx : x ∈ Set.Icc (1 - 1 / (t : ℝ)) (1 - 1 / ((t : ℝ) + 1))) :
    bollobasTriangleBound x = bollobasLine t x := by
  rcases lt_or_eq_of_le hx.2 with hlt | rfl
  · exact bollobasTriangleBound_eq_bollobasLine_of_mem_Ico ht ⟨hx.1, hlt⟩
  · have hmem : 1 - 1 / ((t : ℝ) + 1) ∈
        Set.Ico (1 - 1 / ((t + 1 : ℕ) : ℝ)) (1 - 1 / (((t + 1 : ℕ) : ℝ) + 1)) := by
      push_cast
      have hdiv := one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < (t : ℝ) + 1)
        (by linarith : (t : ℝ) + 1 < (t : ℝ) + 1 + 1)
      exact ⟨le_rfl, by linarith⟩
    rw [bollobasTriangleBound_eq_bollobasLine_of_mem_Ico (by omega) hmem]
    have h1 := bollobasLine_sub_two_mul_sq_sub ht (1 - 1 / ((t : ℝ) + 1))
    have h2 := bollobasLine_sub_two_mul_sq_sub (t := t + 1) (by omega) (1 - 1 / ((t : ℝ) + 1))
    push_cast at h2; linarith

/-- Evaluation of `bollobasTriangleBound` at the Turán knot `1 - (t : ℝ)⁻¹`. -/
@[simp, grind =]
theorem bollobasTriangleBound_one_sub_inv {t : ℕ} (ht : 1 ≤ t) :
    bollobasTriangleBound (1 - (t : ℝ)⁻¹) = ((t : ℝ) - 1) * ((t : ℝ) - 2) / (t : ℝ) ^ 2 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have ht0 : (t : ℝ) ≠ 0 := ht_pos.ne'
  have hle : 1 / ((t : ℝ) + 1) ≤ (t : ℝ)⁻¹ :=
    one_div (t : ℝ) ▸ one_div_le_one_div_of_le ht_pos (by linarith)
  rw [bollobasTriangleBound_eq_bollobasLine_of_mem_Icc ht ⟨by rw [one_div], by linarith⟩]
  have hgap := bollobasLine_sub_two_mul_sq_sub ht (1 - (t : ℝ)⁻¹)
  rw [one_div] at hgap
  have heq : bollobasLine t (1 - (t : ℝ)⁻¹) = 2 * (1 - (t : ℝ)⁻¹) ^ 2 - (1 - (t : ℝ)⁻¹) := by
    linarith
  rw [heq]; field_simp; ring

/-- Evaluation of `bollobasTriangleBound` at `1 - 1 / (t : ℝ)`. -/
@[grind =]
theorem bollobasTriangleBound_one_sub_one_div {t : ℕ} (ht : 1 ≤ t) :
    bollobasTriangleBound (1 - 1 / (t : ℝ)) = ((t : ℝ) - 1) * ((t : ℝ) - 2) / (t : ℝ) ^ 2 := by
  rw [one_div, bollobasTriangleBound_one_sub_inv ht]

/-! ### 2. Exact quadratic gap identity (`2 * x ^ 2 - x`) and envelope properties -/

/-- Exact quadratic gap between `bollobasTriangleBound` and Goodman's bound `2 * x ^ 2 - x` on each
Turán interval `[1 - 1 / t, 1 - 1 / (t + 1)]`. -/
theorem bollobasTriangleBound_sub_two_mul_sq_sub_of_mem_Icc {t : ℕ} {x : ℝ} (ht : 1 ≤ t)
    (hx : x ∈ Set.Icc (1 - 1 / (t : ℝ)) (1 - 1 / ((t : ℝ) + 1))) :
    bollobasTriangleBound x - (2 * x ^ 2 - x) =
      2 * (x - (1 - 1 / (t : ℝ))) * ((1 - 1 / ((t : ℝ) + 1)) - x) := by
  rw [bollobasTriangleBound_eq_bollobasLine_of_mem_Icc ht hx]
  exact bollobasLine_sub_two_mul_sq_sub ht x

/-- Bollobás's piecewise-linear bound dominates Goodman's quadratic bound `2 * x ^ 2 - x` on
`[0, 1]`. -/
theorem two_mul_sq_sub_le_bollobasTriangleBound {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    2 * x ^ 2 - x ≤ bollobasTriangleBound x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · rw [bollobasTriangleBound_one]; norm_num
  · obtain ⟨ht, hmem⟩ := nat_floor_inv_one_sub_mem hx.1 hx1
    have hgap := bollobasTriangleBound_sub_two_mul_sq_sub_of_mem_Icc ht ⟨hmem.1, hmem.2.le⟩
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr hmem.1))
      (sub_nonneg.mpr hmem.2.le)]

/-- On `[0, 1]`, `bollobasTriangleBound x` coincides with Goodman's bound `2 * x ^ 2 - x` if and
only if `x = 1` or `x = 1 - 1 / t` for some integer `1 ≤ t`. -/
theorem bollobasTriangleBound_eq_two_mul_sq_sub_iff {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    bollobasTriangleBound x = 2 * x ^ 2 - x ↔
      x = 1 ∨ ∃ t : ℕ, 1 ≤ t ∧ x = 1 - 1 / (t : ℝ) := by
  constructor
  · intro heq
    rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · exact Or.inl rfl
    · obtain ⟨ht, hmem⟩ := nat_floor_inv_one_sub_mem hx.1 hx1
      have hgap := bollobasTriangleBound_sub_two_mul_sq_sub_of_mem_Icc ht ⟨hmem.1, hmem.2.le⟩
      rw [heq, sub_self] at hgap
      have hpos : 0 < (1 - 1 / ((⌊(1 - x)⁻¹⌋₊ : ℝ) + 1)) - x := sub_pos.mpr hmem.2
      exact Or.inr ⟨⌊(1 - x)⁻¹⌋₊, ht, sub_eq_zero.mp (by nlinarith)⟩
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · rw [bollobasTriangleBound_one]; norm_num
    · have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
      have hle := one_div_le_one_div_of_le ht_pos (by linarith : (t : ℝ) ≤ (t : ℝ) + 1)
      linarith [bollobasTriangleBound_sub_two_mul_sq_sub_of_mem_Icc ht ⟨le_rfl, by linarith⟩]

/-- Every Turán density pair `(1 - 1 / t, 2 * (1 - 1 / t)² - (1 - 1 / t))` (`1 ≤ t`) lies on the
lower boundary of `bollobasRegion`. -/
theorem one_sub_inv_pair_mem_bollobasRegion {t : ℕ} (ht : 1 ≤ t) :
    (1 - 1 / (t : ℝ), 2 * (1 - 1 / (t : ℝ)) ^ 2 - (1 - 1 / (t : ℝ))) ∈ bollobasRegion := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hx0 : 0 ≤ 1 - 1 / (t : ℝ) := sub_nonneg.mpr (div_le_one_of_le₀ ht1 ht_pos.le)
  have hx1 : 1 - 1 / (t : ℝ) ≤ 1 := by linarith [show 0 ≤ 1 / (t : ℝ) by positivity]
  have heq := (bollobasTriangleBound_eq_two_mul_sq_sub_iff ⟨hx0, hx1⟩).mpr (Or.inr ⟨t, ht, rfl⟩)
  have hy_eq : 2 * (1 - 1 / (t : ℝ)) ^ 2 - (1 - 1 / (t : ℝ)) =
      ((t : ℝ) - 1) * ((t : ℝ) - 2) / (t : ℝ) ^ 2 := by
    rw [← heq, bollobasTriangleBound_one_sub_one_div ht]
  have hy0 : 0 ≤ 2 * (1 - 1 / (t : ℝ)) ^ 2 - (1 - 1 / (t : ℝ)) := by
    rcases eq_or_lt_of_le ht with rfl | ht2
    · norm_num
    · rw [hy_eq]; have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  have hy1 : 2 * (1 - 1 / (t : ℝ)) ^ 2 - (1 - 1 / (t : ℝ)) ≤ 1 := by
    rw [hy_eq]; exact div_le_one_of_le₀ (by nlinarith) (by positivity)
  exact mem_bollobasRegion_iff.mpr ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, heq.le⟩

/-- Every supporting line `bollobasLine t` (`1 ≤ t`) lies on or below `bollobasTriangleBound`
across `[0, 1]`. -/
theorem bollobasLine_le_bollobasTriangleBound {t : ℕ} {x : ℝ} (ht : 1 ≤ t)
    (hx : x ∈ Set.Icc 0 1) : bollobasLine t x ≤ bollobasTriangleBound x := by
  by_cases hmem : x ∈ Set.Icc (1 - 1 / (t : ℝ)) (1 - 1 / ((t : ℝ) + 1))
  · rw [bollobasTriangleBound_eq_bollobasLine_of_mem_Icc ht hmem]
  · have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    have hdiv := one_div_le_one_div_of_le ht_pos (by linarith : (t : ℝ) ≤ (t : ℝ) + 1)
    have hgap := bollobasLine_sub_two_mul_sq_sub ht x
    simp only [Set.mem_Icc, not_and_or, not_le] at hmem
    have hle : bollobasLine t x ≤ 2 * x ^ 2 - x := by
      rcases hmem with hleft | hright
      · linarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : 2 * (x - (1 - 1 / (t : ℝ))) ≤ 0)
          (by linarith : 0 ≤ (1 - 1 / ((t : ℝ) + 1)) - x)]
      · linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 2 * (x - (1 - 1 / (t : ℝ))))
          (by linarith : (1 - 1 / ((t : ℝ) + 1)) - x ≤ 0)]
    exact hle.trans (two_mul_sq_sub_le_bollobasTriangleBound hx)

/-- `bollobasTriangleBound` is everywhere nonnegative. -/
theorem bollobasTriangleBound_nonneg (x : ℝ) : 0 ≤ bollobasTriangleBound x := by
  by_cases hx0 : x < 0
  · simp [bollobasTriangleBound_def, hx0]
  · by_cases hx1 : 1 ≤ x
    · simp [bollobasTriangleBound_def, hx0, hx1]
    · simpa using bollobasLine_le_bollobasTriangleBound (t := 1) le_rfl
        ⟨not_lt.mp hx0, (not_le.mp hx1).le⟩

/-- `bollobasTriangleBound` is everywhere bounded above by `1`. -/
theorem bollobasTriangleBound_le_one (x : ℝ) : bollobasTriangleBound x ≤ 1 := by
  by_cases hx0 : x < 0
  · simp [bollobasTriangleBound_def, hx0]
  · by_cases hx1 : 1 ≤ x
    · simp [bollobasTriangleBound_def, hx0, hx1]
    · obtain ⟨ht, hmem⟩ := nat_floor_inv_one_sub_mem (not_lt.mp hx0) (not_le.mp hx1)
      rw [bollobasTriangleBound_eq_bollobasLine_of_mem_Ico ht hmem]
      exact (bollobasLine_mono ht (not_le.mp hx1).le).trans <|
        (bollobasLine_le_bollobasTriangleBound ht ⟨by norm_num, le_rfl⟩).trans_eq
          bollobasTriangleBound_one

/-- `bollobasTriangleBound` is monotone nondecreasing on `[0, 1]`. -/
theorem monotoneOn_bollobasTriangleBound : MonotoneOn bollobasTriangleBound (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hy.2 with rfl | hy1
  · rw [bollobasTriangleBound_one]; exact bollobasTriangleBound_le_one x
  · obtain ⟨ht, hmem⟩ := nat_floor_inv_one_sub_mem hx.1 (hxy.trans_lt hy1)
    rw [bollobasTriangleBound_eq_bollobasLine_of_mem_Ico ht hmem]
    exact (bollobasLine_mono ht hxy).trans (bollobasLine_le_bollobasTriangleBound ht hy)

private theorem bollobasTriangleBound_eq_sup_finset_Icc {N : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc 0 (1 - 1 / ((N : ℝ) + 1))) :
    bollobasTriangleBound x =
      ((Finset.Icc 1 (N + 1)).sup' (Finset.nonempty_Icc.mpr (by omega)) bollobasLine) x := by
  rw [Finset.sup'_apply]
  have hx1 : x < 1 := by linarith [hx.2, show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity]
  apply le_antisymm
  · obtain ⟨hs, hmem⟩ := nat_floor_inv_one_sub_mem hx.1 hx1
    rw [bollobasTriangleBound_eq_bollobasLine_of_mem_Ico hs hmem]
    have hsub_ge : ((N : ℝ) + 1)⁻¹ ≤ 1 - x := by rw [← one_div]; linarith [hx.2]
    have hle_nat := Nat.floor_mono ((inv_le_comm₀ (sub_pos.mpr hx1) (by positivity)).mpr hsub_ge)
    have hfloorN : ⌊(N : ℝ) + 1⌋₊ = N + 1 := by exact_mod_cast Nat.floor_natCast (N + 1)
    exact Finset.le_sup' (f := fun t ↦ bollobasLine t x) (Finset.mem_Icc.mpr ⟨hs, by omega⟩)
  · exact Finset.sup'_le _ _ fun t ht ↦
      bollobasLine_le_bollobasTriangleBound (Finset.mem_Icc.mp ht).1 ⟨hx.1, hx1.le⟩

/-- `bollobasTriangleBound` is continuous on `[0, 1]`. -/
theorem continuousOn_bollobasTriangleBound : ContinuousOn bollobasTriangleBound (Set.Icc 0 1) := by
  intro x₀ hx₀
  rcases eq_or_lt_of_le hx₀.2 with rfl | hx₀1
  · rw [ContinuousWithinAt, bollobasTriangleBound_one]
    have hc : Continuous (fun x : ℝ ↦ 2 * x ^ 2 - x) := by fun_prop
    have hlow : Tendsto (fun x : ℝ ↦ 2 * x ^ 2 - x) (𝓝[Set.Icc 0 1] 1) (𝓝 1) := by
      convert (hc.continuousWithinAt (s := Set.Icc 0 1) (x := 1)).tendsto using 2; norm_num
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
      (Eventually.of_forall bollobasTriangleBound_le_one)
    filter_upwards [self_mem_nhdsWithin] with x hx using two_mul_sq_sub_le_bollobasTriangleBound hx
  · let N : ℕ := ⌊(1 - x₀)⁻¹⌋₊ + 1
    have hN_gt : x₀ < 1 - 1 / ((N : ℝ) + 1) := by
      obtain ⟨_, hmem⟩ := nat_floor_inv_one_sub_mem hx₀.1 hx₀1
      linarith [hmem.2, one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < (⌊(1 - x₀)⁻¹⌋₊ : ℝ) + 1)
        (by dsimp [N]; push_cast; linarith : (⌊(1 - x₀)⁻¹⌋₊ : ℝ) + 1 < (N : ℝ) + 1)]
    let g := (Finset.Icc 1 (N + 1)).sup' (Finset.nonempty_Icc.mpr (by omega)) bollobasLine
    have hg_cont : Continuous g := Continuous.finset_sup' _ fun t _ ↦ continuous_bollobasLine t
    have hev : bollobasTriangleBound =ᶠ[𝓝[Set.Icc 0 1] x₀] g := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hN_gt)] with x hx hlt
      exact bollobasTriangleBound_eq_sup_finset_Icc ⟨hx.1, hlt.le⟩
    exact (hg_cont.continuousWithinAt (s := Set.Icc 0 1)).congr_of_eventuallyEq hev
      (bollobasTriangleBound_eq_sup_finset_Icc ⟨hx₀.1, hN_gt.le⟩)

end Envelope

/-! ### 3. Bollobás's lower bound for finite simple graphs and graphons -/

section FiniteGraphs

private def weightedEdge {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) : ℝ := ∑ u, ∑ v, if G.Adj u v then w u * w v else 0

private def weightedTriangle {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) : ℝ :=
  ∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj z u then w u * w v * w z else 0

private def weightSupport {V : Type*} [Fintype V] (w : V → ℝ) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ 0 < w v

@[simp]
private theorem mem_weightSupport_iff {V : Type*} [Fintype V] {w : V → ℝ} {v : V} :
    v ∈ weightSupport w ↔ 0 < w v := by classical simp [weightSupport]

private def shiftDir {V : Type*} [DecidableEq V] (a b x : V) : ℝ :=
  if x = a then 1 else if x = b then -1 else 0

private def shiftWeight {V : Type*} [DecidableEq V] (w : V → ℝ) (a b : V) (δ : ℝ) (x : V) : ℝ :=
  w x + δ * shiftDir a b x

private theorem shiftWeight_swap {V : Type*} [DecidableEq V] (w : V → ℝ) {a b : V} (hab : a ≠ b)
    (δ : ℝ) : shiftWeight w a b δ = shiftWeight w b a (-δ) := by
  funext x; dsimp [shiftWeight, shiftDir]
  rcases eq_or_ne x a with rfl | hxa
  · simp [hab]
  · rcases eq_or_ne x b with rfl | hxb
    · simp [hxa]
    · simp [hxa, hxb]

private theorem sum_shiftWeight {V : Type*} [Fintype V] [DecidableEq V] (w : V → ℝ) {a b : V}
    (hab : a ≠ b) (δ : ℝ) : ∑ x, shiftWeight w a b δ x = ∑ x, w x := by
  have hpoint : ∀ x,
      shiftWeight w a b δ x = w x + (if x = a then δ else 0) - (if x = b then δ else 0) := by
    intro x; dsimp [shiftWeight, shiftDir]
    rcases eq_or_ne x a with rfl | hxa
    · simp [hab]
    · rcases eq_or_ne x b with rfl | hxb
      · simp [hxa]; ring
      · simp [hxa, hxb]
  simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  ring

private theorem shiftWeight_nonneg_left {V : Type*} [DecidableEq V] {w : V → ℝ}
    (hw : ∀ x, 0 ≤ w x) (a b : V) (x : V) : 0 ≤ shiftWeight w a b (-w a) x := by
  dsimp [shiftWeight, shiftDir]
  rcases eq_or_ne x a with rfl | hxa
  · simp
  · rcases eq_or_ne x b with rfl | hxb
    · simp [hxa]; linarith [hw a, hw x]
    · simp [hxa, hxb, hw x]

private theorem card_weightSupport_shiftWeight_left_lt {V : Type*} [Fintype V] [DecidableEq V]
    {w : V → ℝ} {a b : V} (ha : 0 < w a) (hb : 0 < w b) :
    #(weightSupport (shiftWeight w a b (-w a))) < #(weightSupport w) := by
  have hsub : weightSupport (shiftWeight w a b (-w a)) ⊆ (weightSupport w).erase a := by
    intro x hx
    rw [mem_weightSupport_iff] at hx; rw [Finset.mem_erase, mem_weightSupport_iff]
    dsimp [shiftWeight, shiftDir] at hx
    rcases eq_or_ne x a with rfl | hxa
    · norm_num at hx
    · rcases eq_or_ne x b with rfl | hxb
      · exact ⟨hxa, hb⟩
      · exact ⟨hxa, by simpa [hxa, hxb] using hx⟩
  exact (Finset.card_le_card hsub).trans_lt
    (Finset.card_erase_lt_of_mem (mem_weightSupport_iff.mpr ha))

private theorem shiftDir_mul_eq_zero_of_adj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {a b u v : V} (hnonadj : ¬ G.Adj a b) (huv : G.Adj u v) :
    shiftDir a b u * shiftDir a b v = 0 := by
  dsimp [shiftDir]
  rcases eq_or_ne u a with rfl | hua
  · simp [(G.ne_of_adj huv).symm, show v ≠ b from fun h ↦ hnonadj (h ▸ huv)]
  · rcases eq_or_ne u b with rfl | hub
    · simp [hua, show v ≠ a from fun h ↦ hnonadj (h ▸ huv.symm), (G.ne_of_adj huv).symm]
    · simp [hua, hub]

private theorem weightedEdge_shiftWeight_linear {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) {a b : V} (hnonadj : ¬ G.Adj a b) :
    w b * weightedEdge G (shiftWeight w a b (-w a)) +
        w a * weightedEdge G (shiftWeight w a b (w b)) = (w a + w b) * weightedEdge G w := by
  dsimp only [weightedEdge]; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hxy : G.Adj x y
  · simp only [hxy, ite_true, shiftWeight]
    linear_combination w a * w b * (w a + w b) * shiftDir_mul_eq_zero_of_adj G hnonadj hxy
  · simp [hxy]

private theorem weightedTriangle_shiftWeight_linear {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) {a b : V} (hnonadj : ¬ G.Adj a b) :
    w b * weightedTriangle G (shiftWeight w a b (-w a)) +
        w a * weightedTriangle G (shiftWeight w a b (w b)) =
      (w a + w b) * weightedTriangle G w := by
  dsimp only [weightedTriangle]; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
    Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hxyz : G.Adj x y ∧ G.Adj y z ∧ G.Adj z x
  · obtain ⟨hxy, hyz, hzx⟩ := hxyz
    simp only [hxy, hyz, hzx, and_self, ite_true, shiftWeight]
    linear_combination
      (w a * w b * (w a + w b) * w z + w a * w b * (w b ^ 2 - w a ^ 2) * shiftDir a b z) *
          shiftDir_mul_eq_zero_of_adj G hnonadj hxy +
        w a * w b * (w a + w b) * w x * shiftDir_mul_eq_zero_of_adj G hnonadj hyz +
        w a * w b * (w a + w b) * w y * shiftDir_mul_eq_zero_of_adj G hnonadj hzx
  · simp [hxyz]

private theorem exists_clique_support_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : ℝ) :
    ∀ n : ℕ, ∀ w : V → ℝ, #(weightSupport w) ≤ n → (∀ v, 0 ≤ w v) → ∑ v, w v = 1 →
      ∃ w' : V → ℝ, (∀ v, 0 ≤ w' v) ∧ ∑ v, w' v = 1 ∧ G.IsClique (weightSupport w' : Set V) ∧
        weightedTriangle G w' - c * weightedEdge G w' ≤
          weightedTriangle G w - c * weightedEdge G w := by
  classical
  intro n; induction n with
  | zero =>
    intro w hn hw hsum
    exact ⟨w, hw, hsum, by simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)], le_rfl⟩
  | succ n ih =>
    intro w hn hw hsum
    by_cases hcl : G.IsClique (weightSupport w : Set V)
    · exact ⟨w, hw, hsum, hcl, le_rfl⟩
    · simp only [SimpleGraph.IsClique, Set.Pairwise, Finset.mem_coe, not_forall] at hcl
      obtain ⟨a, haS, b, hbS, hab, hnonadj⟩ := hcl
      have ha := mem_weightSupport_iff.mp haS; have hb := mem_weightSupport_iff.mp hbS
      have hcomb : w b * (weightedTriangle G (shiftWeight w a b (-w a)) -
            c * weightedEdge G (shiftWeight w a b (-w a))) +
          w a * (weightedTriangle G (shiftWeight w a b (w b)) -
            c * weightedEdge G (shiftWeight w a b (w b))) =
          (w a + w b) * (weightedTriangle G w - c * weightedEdge G w) := by
        linear_combination weightedTriangle_shiftWeight_linear G w hnonadj -
          c * weightedEdge_shiftWeight_linear G w hnonadj
      have hmin : weightedTriangle G (shiftWeight w a b (-w a)) -
            c * weightedEdge G (shiftWeight w a b (-w a)) ≤
            weightedTriangle G w - c * weightedEdge G w ∨
          weightedTriangle G (shiftWeight w a b (w b)) -
            c * weightedEdge G (shiftWeight w a b (w b)) ≤
            weightedTriangle G w - c * weightedEdge G w := by
        by_contra! hgt; nlinarith [hgt.1, hgt.2, hcomb]
      rcases hmin with hL | hR
      · obtain ⟨w', hw', hsum', hcl', hle'⟩ := ih _
          (Nat.le_of_lt_succ ((card_weightSupport_shiftWeight_left_lt ha hb).trans_le hn))
          (shiftWeight_nonneg_left hw a b) (by rw [sum_shiftWeight _ hab, hsum])
        exact ⟨w', hw', hsum', hcl', hle'.trans hL⟩
      · rw [shiftWeight_swap w hab (w b)] at hR
        obtain ⟨w', hw', hsum', hcl', hle'⟩ := ih _
          (Nat.le_of_lt_succ ((card_weightSupport_shiftWeight_left_lt hb ha).trans_le hn))
          (shiftWeight_nonneg_left hw b a) (by rw [sum_shiftWeight _ hab.symm, hsum])
        exact ⟨w', hw', hsum', hcl', hle'.trans hR⟩

private theorem weightedEdge_eq_of_isClique {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (hsum : ∑ v, w v = 1)
    (hcl : G.IsClique (weightSupport w : Set V)) : weightedEdge G w = 1 - ∑ v, w v ^ 2 := by
  classical
  have hterm : ∀ u v, (if G.Adj u v then w u * w v else 0) =
      w u * w v - (if u = v then w u * w v else 0) := fun u v ↦ by
    rcases eq_or_ne u v with rfl | huv
    · simp
    · simp only [huv, ite_false, sub_zero]
      by_cases hpos : 0 < w u ∧ 0 < w v
      · simp [hcl (mem_weightSupport_iff.mpr hpos.1) (mem_weightSupport_iff.mpr hpos.2) huv]
      · simp only [not_and_or, not_lt] at hpos
        rcases hpos with hu | hv <;> simp [le_antisymm ‹_› (hw _)]
  dsimp [weightedEdge]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← sq,
    ← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul]

private theorem weightedTriangle_eq_of_isClique {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (hsum : ∑ v, w v = 1)
    (hcl : G.IsClique (weightSupport w : Set V)) :
    weightedTriangle G w = 1 - 3 * (∑ v, w v ^ 2) + 2 * (∑ v, w v ^ 3) := by
  classical
  have hterm : ∀ u v z, (if G.Adj u v ∧ G.Adj v z ∧ G.Adj z u then w u * w v * w z else 0) =
      w u * w v * w z - (if u = v then w u * w v * w z else 0) -
        (if v = z then w u * w v * w z else 0) - (if z = u then w u * w v * w z else 0) +
        2 * (if u = v then if v = z then w u * w v * w z else 0 else 0) := fun u v z ↦ by
    by_cases hne : u ≠ v ∧ v ≠ z ∧ z ≠ u
    · obtain ⟨huv, hvz, hzu⟩ := hne
      simp only [huv, hvz, hzu, ite_false, mul_zero, add_zero, sub_zero]
      by_cases hpos : 0 < w u ∧ 0 < w v ∧ 0 < w z
      · obtain ⟨hu, hv, hz⟩ := hpos
        simp [hcl (mem_weightSupport_iff.mpr hu) (mem_weightSupport_iff.mpr hv) huv,
          hcl (mem_weightSupport_iff.mpr hv) (mem_weightSupport_iff.mpr hz) hvz,
          hcl (mem_weightSupport_iff.mpr hz) (mem_weightSupport_iff.mpr hu) hzu]
      · simp only [not_and_or, not_lt] at hpos
        rcases hpos with hu | hv | hz <;> simp [le_antisymm ‹_› (hw _)]
    · have hnot : ¬ (G.Adj u v ∧ G.Adj v z ∧ G.Adj z u) := fun ⟨h1, h2, h3⟩ ↦
        hne ⟨G.ne_of_adj h1, G.ne_of_adj h2, G.ne_of_adj h3⟩
      simp only [hnot, ite_false]
      rcases eq_or_ne u v with rfl | huv
      · rcases eq_or_ne u z with rfl | huz
        · simp; ring
        · simp [huz, huz.symm]
      · rcases eq_or_ne v z with rfl | hvz
        · simp [huv, huv.symm]
        · obtain rfl : z = u := by tauto
          simp [huv, hvz]
  dsimp [weightedTriangle]; simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ u, ∑ v, ∑ z, w u * w v * w z) = 1 := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hsum, mul_one]
  have h2a : (∑ u, ∑ v, ∑ z, if u = v then w u * w v * w z else 0) = ∑ u, w u ^ 2 := by
    have hinner : ∀ u v, (∑ z, if u = v then w u * w v * w z else 0) =
        if u = v then w u * w v else 0 := fun u v ↦ by
      rcases eq_or_ne u v with rfl | huv
      · simp_rw [ite_true, ← Finset.mul_sum, hsum, mul_one]
      · simp [huv]
    simp_rw [hinner, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sq]
  have h2b : (∑ u, ∑ v, ∑ z, if v = z then w u * w v * w z else 0) = ∑ v, w v ^ 2 := by
    have : (∑ u, ∑ v, ∑ z, if v = z then w u * w v * w z else 0) = (∑ u, w u) * ∑ v, w v ^ 2 := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by simp [sq, mul_assoc]
    rw [this, hsum, one_mul]
  have h2c : (∑ u, ∑ v, ∑ z, if z = u then w u * w v * w z else 0) = ∑ u, w u ^ 2 := by
    simp_rw [Finset.sum_ite_eq' Finset.univ _ (fun z ↦ _ * _ * w z), Finset.mem_univ, ite_true]
    have : (∑ u, ∑ v, w u * w v * w u) = ∑ u, w u ^ 2 * ∑ v, w v := Finset.sum_congr rfl fun u _ ↦
      by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring
    rw [this]; simp_rw [hsum, mul_one]
  have h3 : (∑ u, ∑ v, ∑ z, 2 * (if u = v then if v = z then w u * w v * w z else 0 else 0)) =
      2 * ∑ u, w u ^ 3 := by
    simp_rw [← Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
    have : (∑ v, ∑ z, if u = v then if v = z then w u * w v * w z else 0 else 0) =
        ∑ v, if u = v then w u * w v * w v else 0 :=
      Finset.sum_congr rfl fun v _ ↦ by rcases eq_or_ne u v with rfl | huv <;> simp [*]
    rw [this]; simp [pow_three, mul_assoc]
  rw [h1, h2a, h2b, h2c, h3]; ring

private def bollobasCubic (t : ℕ) (x : ℝ) : ℝ :=
  (t : ℝ) * ((t : ℝ) + 1) * x ^ 3 - (2 * (t : ℝ) + 1) * x ^ 2

private theorem bollobasHomogCubic_nonneg {t m : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) :
    0 ≤ (u + (m : ℝ) * v) ^ 3 -
        (2 * (t : ℝ) + 1) * (u ^ 2 + (m : ℝ) * v ^ 2) * (u + (m : ℝ) * v) +
        (t : ℝ) * ((t : ℝ) + 1) * (u ^ 3 + (m : ℝ) * v ^ 3) := by
  have hv : 0 ≤ v := hu.trans huv
  by_cases htm : t ≤ m
  · have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    have ht1 : (0 : ℝ) ≤ (t : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast ht)
    have hmt : (0 : ℝ) ≤ (m : ℝ) - (t : ℝ) := sub_nonneg.mpr (by exact_mod_cast htm)
    have hmt_prod : (0 : ℝ) ≤ ((m : ℝ) - (t : ℝ)) * ((m : ℝ) - (t : ℝ) - 1) := by
      rcases eq_or_lt_of_le htm with rfl | hlt
      · simp
      · have : (t : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
        exact mul_nonneg (by linarith) (by linarith)
    have hid : (t : ℝ) * ((u + (m : ℝ) * v) ^ 3 -
          (2 * (t : ℝ) + 1) * (u ^ 2 + (m : ℝ) * v ^ 2) * (u + (m : ℝ) * v) +
          (t : ℝ) * ((t : ℝ) + 1) * (u ^ 3 + (m : ℝ) * v ^ 3)) =
        u * (((t : ℝ) - 1) * ((t : ℝ) * u - (m : ℝ) * v) ^ 2 +
            (m : ℝ) * (2 * (t : ℝ) + 1) * ((m : ℝ) - (t : ℝ)) * v ^ 2) +
          (t : ℝ) * (m : ℝ) * (((m : ℝ) - (t : ℝ)) * ((m : ℝ) - (t : ℝ) - 1)) * v ^ 3 := by ring
    exact nonneg_of_mul_nonneg_right (hid ▸ by positivity) ht_pos
  · let r : ℕ := t - m
    have hr : 1 ≤ r := by omega
    have htr : (t : ℝ) = (m : ℝ) + (r : ℝ) := by exact_mod_cast (show t = m + r by omega)
    let s : ℝ := v - u
    have hs : 0 ≤ s := sub_nonneg.mpr huv
    have hv_eq : v = u + s := by dsimp [s]; ring
    have hr1 : (0 : ℝ) ≤ (r : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hr)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hr_ge : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hcoeff : (0 : ℝ) ≤ (m : ℝ) + 3 * (r : ℝ) ^ 2 + (r : ℝ) - 1 := by nlinarith
    rw [htr, hv_eq]
    have hid : (u + (m : ℝ) * (u + s)) ^ 3 -
          (2 * ((m : ℝ) + (r : ℝ)) + 1) * (u ^ 2 + (m : ℝ) * (u + s) ^ 2) *
            (u + (m : ℝ) * (u + s)) +
          ((m : ℝ) + (r : ℝ)) * (((m : ℝ) + (r : ℝ)) + 1) * (u ^ 3 + (m : ℝ) * (u + s) ^ 3) =
        ((m : ℝ) + 1) * (r : ℝ) * ((r : ℝ) - 1) * u ^ 3 +
          3 * (m : ℝ) * (r : ℝ) * ((r : ℝ) - 1) * u ^ 2 * s +
          (m : ℝ) * ((m : ℝ) + 3 * (r : ℝ) ^ 2 + (r : ℝ) - 1) * u * s ^ 2 +
          (m : ℝ) * (r : ℝ) * ((r : ℝ) + 1) * s ^ 3 := by ring
    rw [hid]; positivity

private theorem one_add_sum_bollobasCubic_nonneg_of_pairwise_gt {α : Type*}
    {t : ℕ} (ht : 1 ≤ t) {s : Finset α} {w : α → ℝ} (hs_ne : s.Nonempty) (hcard2 : 2 ≤ #s)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hmerge : ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
      2 * (2 * (t : ℝ) + 1) < 3 * (t : ℝ) * ((t : ℝ) + 1) * (w a + w b)) :
    0 ≤ 1 + ∑ i ∈ s, bollobasCubic t (w i) := by
  classical
  obtain ⟨i₀, hi₀, hmin⟩ := s.exists_min_image w hs_ne
  let s' : Finset α := s.erase i₀
  let m : ℕ := #s'
  have hm : 1 ≤ m := by dsimp [m, s']; rw [Finset.card_erase_of_mem hi₀]; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let u : ℝ := w i₀; let v : ℝ := (∑ j ∈ s', w j) / (m : ℝ)
  have hmv : (m : ℝ) * v = ∑ j ∈ s', w j := mul_div_cancel₀ _ hm_pos.ne'
  have humv : u + (m : ℝ) * v = 1 := by rw [hmv, ← hsum]; exact Finset.add_sum_erase s w hi₀
  have huv : u ≤ v := by
    have hle_sum := Finset.sum_le_sum fun j (hj : j ∈ s') ↦ hmin j (Finset.mem_of_mem_erase hj)
    simp only [Finset.sum_const, nsmul_eq_mul] at hle_sum
    exact (le_div_iff₀ hm_pos).mpr (mul_comm (m : ℝ) u ▸ hle_sum)
  let A : ℝ := (t : ℝ) * ((t : ℝ) + 1); let B : ℝ := 2 * (t : ℝ) + 1
  have hj_large : ∀ j ∈ s', B < 3 * A * w j := fun j hj ↦ by
    have hgt := hmerge i₀ hi₀ j (Finset.mem_of_mem_erase hj) (Finset.mem_erase.mp hj).1.symm
    have hij := hmin j (Finset.mem_of_mem_erase hj)
    have hA_pos : 0 < A := by dsimp [A]; positivity
    dsimp [A, B] at hgt ⊢; nlinarith
  have hv_large : B < 3 * A * v := by
    have hsum_gt := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hm) hj_large
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum_gt
    change (m : ℝ) * B < 3 * A * ∑ j ∈ s', w j at hsum_gt; rw [← hmv] at hsum_gt; nlinarith
  have hjensen : (m : ℝ) * bollobasCubic t v ≤ ∑ j ∈ s', bollobasCubic t (w j) := by
    let slope : ℝ := 3 * A * v ^ 2 - 2 * B * v
    have htan : ∀ j ∈ s', bollobasCubic t v + slope * (w j - v) ≤ bollobasCubic t (w j) := by
      intro j hj
      have hident : bollobasCubic t (w j) - bollobasCubic t v - slope * (w j - v) =
          (w j - v) ^ 2 * (A * (w j + 2 * v) - B) := by dsimp [bollobasCubic, A, B, slope]; ring
      linarith [mul_nonneg (sq_nonneg (w j - v)) (by linarith [hj_large j hj] :
        0 ≤ A * (w j + 2 * v) - B)]
    have hsum_tan := Finset.sum_le_sum htan
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib] at hsum_tan
    have hzero_lin : (∑ j ∈ s', w j) - (#s' : ℝ) * v = 0 := by
      change (∑ j ∈ s', w j) - (m : ℝ) * v = 0; linarith
    rwa [hzero_lin, mul_zero, add_zero] at hsum_tan
  have her := Finset.add_sum_erase s (fun i ↦ bollobasCubic t (w i)) hi₀
  change bollobasCubic t u + ∑ j ∈ s', bollobasCubic t (w j) = ∑ i ∈ s, bollobasCubic t (w i) at her
  have hhomog : 1 + bollobasCubic t u + (m : ℝ) * bollobasCubic t v =
      (u + (m : ℝ) * v) ^ 3 - (2 * (t : ℝ) + 1) * (u ^ 2 + (m : ℝ) * v ^ 2) * (u + (m : ℝ) * v) +
        (t : ℝ) * ((t : ℝ) + 1) * (u ^ 3 + (m : ℝ) * v ^ 3) := by
    have h1 : (u + (m : ℝ) * v) ^ 3 = 1 := by rw [humv]; norm_num
    dsimp [bollobasCubic]; rw [h1, humv]; ring
  linarith [bollobasHomogCubic_nonneg ht hm (hw i₀ hi₀) huv]

private theorem one_add_sum_bollobasCubic_nonneg {α : Type*} {t : ℕ} (ht : 1 ≤ t) :
    ∀ n : ℕ, ∀ (s : Finset α) (w : α → ℝ), #s ≤ n → (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 →
      0 ≤ 1 + ∑ i ∈ s, bollobasCubic t (w i) := by
  classical
  intro n; induction n with
  | zero =>
    intro s _ hn _ hsum
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)] at hsum; norm_num at hsum
  | succ n ih =>
    intro s w hn hw hsum
    by_cases hzero : ∃ i ∈ s, w i = 0
    · obtain ⟨i, hi, hwi⟩ := hzero
      have hcard := Nat.le_of_lt_succ ((Finset.card_erase_lt_of_mem hi).trans_le hn)
      have hsum' : ∑ j ∈ s.erase i, w j = 1 := by linarith [Finset.add_sum_erase s w hi]
      have hc0 : bollobasCubic t (w i) = 0 := by simp [bollobasCubic, hwi]
      have hcub : ∑ j ∈ s.erase i, bollobasCubic t (w j) = ∑ j ∈ s, bollobasCubic t (w j) := by
        linarith [Finset.add_sum_erase s (fun j ↦ bollobasCubic t (w j)) hi]
      exact hcub ▸ ih (s.erase i) w hcard (fun j hj ↦ hw j (Finset.mem_of_mem_erase hj)) hsum'
    · push Not at hzero
      have hs_ne : s.Nonempty := by
        by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0; subst h0; norm_num at hsum
      by_cases hcard1 : #s ≤ 1
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hcard1 hs_ne.card_pos)
        simp only [Finset.sum_singleton] at hsum ⊢; rw [hsum, bollobasCubic]
        have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
        nlinarith
      · by_cases hmerge : ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧
            3 * (t : ℝ) * ((t : ℝ) + 1) * (w a + w b) ≤ 2 * (2 * (t : ℝ) + 1)
        · obtain ⟨a, ha, b, hb, hab, hsmall⟩ := hmerge
          let w' : α → ℝ := fun x ↦ if x = b then w a + w b else w x
          have hcard' := Nat.le_of_lt_succ ((Finset.card_erase_lt_of_mem ha).trans_le hn)
          have hw' : ∀ x ∈ s.erase a, 0 ≤ w' x := fun x hx ↦ by
            dsimp [w']; split_ifs <;> linarith [hw a ha, hw b hb, hw x (Finset.mem_of_mem_erase hx)]
          have hb_er : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
          have hpair : ∀ f : ℝ → ℝ, ∑ x ∈ s.erase a, f (w' x) =
              f (w a + w b) + (∑ x ∈ s, f (w x) - f (w a) - f (w b)) := fun f ↦ by
            have h1 := Finset.add_sum_erase (s.erase a) (fun x ↦ f (w' x)) hb_er
            have h2 : ∑ x ∈ (s.erase a).erase b, f (w' x) = ∑ x ∈ (s.erase a).erase b, f (w x) :=
              Finset.sum_congr rfl fun x hx ↦ by simp [w', (Finset.mem_erase.mp hx).1]
            have hwb : f (w' b) = f (w a + w b) := by simp [w']
            linarith [Finset.add_sum_erase (s.erase a) (fun x ↦ f (w x)) hb_er,
              Finset.add_sum_erase s (fun x ↦ f (w x)) ha]
          have hsum' : ∑ x ∈ s.erase a, w' x = 1 := by have := hpair id; dsimp at this; linarith
          have hih := ih (s.erase a) w' hcard' hw' hsum'
          have hcub := hpair (bollobasCubic t)
          have hident : bollobasCubic t (w a + w b) - bollobasCubic t (w a) -
              bollobasCubic t (w b) =
              w a * w b * (3 * (t : ℝ) * ((t : ℝ) + 1) * (w a + w b) - 2 * (2 * (t : ℝ) + 1)) := by
            dsimp [bollobasCubic]; ring
          linarith [hident ▸ mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (hw a ha) (hw b hb)) (sub_nonpos.mpr hsmall)]
        · push Not at hmerge
          exact one_add_sum_bollobasCubic_nonneg_of_pairwise_gt ht hs_ne (by omega) hw hsum hmerge

private theorem bollobasLine_le_weightedTriangle {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hsum : ∑ v, w v = 1) :
    bollobasLine t (weightedEdge G w) ≤ weightedTriangle G w := by
  let c : ℝ := (3 * (t : ℝ) ^ 2 - (t : ℝ) - 2) / ((t : ℝ) * ((t : ℝ) + 1))
  obtain ⟨w', hw', hsum', hcl', hle'⟩ :=
    exists_clique_support_le G c #(weightSupport w) w le_rfl hw hsum
  suffices hcl_bound : bollobasLine t (weightedEdge G w') ≤ weightedTriangle G w' by
    rw [bollobasLine_def] at hcl_bound ⊢
    change c * weightedEdge G w' - 2 * ((t : ℝ) - 1) / ((t : ℝ) + 1) ≤ weightedTriangle G w'
      at hcl_bound
    change c * weightedEdge G w - 2 * ((t : ℝ) - 1) / ((t : ℝ) + 1) ≤ weightedTriangle G w
    linarith
  rw [weightedEdge_eq_of_isClique G hw' hsum' hcl',
    weightedTriangle_eq_of_isClique G hw' hsum' hcl', bollobasLine_def]
  have ht' : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have ht_pos : (0 : ℝ) < (t : ℝ) * ((t : ℝ) + 1) / 2 := by positivity
  have ht0 : (t : ℝ) ≠ 0 := ht'.ne'
  have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
  have hid : ((t : ℝ) * ((t : ℝ) + 1) / 2) *
      ((1 - 3 * (∑ v, w' v ^ 2) + 2 * (∑ v, w' v ^ 3)) -
        (((3 * (t : ℝ) ^ 2 - (t : ℝ) - 2) / ((t : ℝ) * ((t : ℝ) + 1))) * (1 - ∑ v, w' v ^ 2) -
          (2 * ((t : ℝ) - 1)) / ((t : ℝ) + 1))) = 1 + ∑ v, bollobasCubic t (w' v) := by
    have hcub : ∑ v, bollobasCubic t (w' v) =
        (t : ℝ) * ((t : ℝ) + 1) * (∑ v, w' v ^ 3) - (2 * (t : ℝ) + 1) * (∑ v, w' v ^ 2) := by
      simp_rw [bollobasCubic, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hcub]; field_simp; ring
  linarith [nonneg_of_mul_nonneg_right
    (hid ▸ one_add_sum_bollobasCubic_nonneg ht (Fintype.card V) Finset.univ w' le_rfl
      (fun v _ ↦ hw' v) hsum') ht_pos]

private theorem homDensityFin_top_fin_two_eq_weightedEdge_unif {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    homDensityFin (⊤ : SimpleGraph (Fin 2)) G =
      weightedEdge G (fun _ ↦ (Fintype.card V : ℝ)⁻¹) := by
  have hequiv : ((⊤ : SimpleGraph (Fin 2)) →g G) ≃ {p : V × V // G.Adj p.1 p.2} :=
    { toFun := fun φ ↦ ⟨(φ 0, φ 1), φ.map_rel (by decide)⟩
      invFun := fun p ↦ ⟨![p.val.1, p.val.2], fun {i j} h ↦ by
        fin_cases i <;> fin_cases j; exacts [(h rfl).elim, p.property, p.property.symm,
          (h rfl).elim]⟩
      left_inv := fun φ ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  rw [homDensityFin_def, Nat.card_congr hequiv, Fintype.card_fin, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
  dsimp [weightedEdge]; simp_rw [div_eq_mul_inv, Finset.sum_mul, sq, mul_inv, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]

private theorem homDensityFin_top_fin_three_eq_weightedTriangle_unif {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    homDensityFin (⊤ : SimpleGraph (Fin 3)) G =
      weightedTriangle G (fun _ ↦ (Fintype.card V : ℝ)⁻¹) := by
  have hequiv : ((⊤ : SimpleGraph (Fin 3)) →g G) ≃
      {p : V × V × V // G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2 ∧ G.Adj p.2.2 p.1} :=
    { toFun := fun φ ↦
        ⟨(φ 0, φ 1, φ 2), φ.map_rel (by decide), φ.map_rel (by decide), φ.map_rel (by decide)⟩
      invFun := fun p ↦ ⟨![p.val.1, p.val.2.1, p.val.2.2], fun {i j} h ↦ by
        fin_cases i <;> fin_cases j
        exacts [(h rfl).elim, p.property.1, p.property.2.2.symm, p.property.1.symm, (h rfl).elim,
          p.property.2.1,
          p.property.2.2, p.property.2.1.symm, (h rfl).elim]⟩
      left_inv := fun φ ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  rw [homDensityFin_def, Nat.card_congr hequiv, Fintype.card_fin, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]; dsimp [weightedTriangle]
  simp_rw [div_eq_mul_inv, Finset.sum_mul, pow_three, mul_inv, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, ite_mul, one_mul, zero_mul, mul_assoc]

/-- **Bollobás's supporting-line inequality for finite simple graphs.** For every finite simple
graph `G` and every integer `1 ≤ t`, `bollobasLine t (t(K₂, G)) ≤ t(K₃, G)`. -/
theorem bollobasLine_le_homDensityFin_top_fin_three {V : Type*} [Fintype V] (G : SimpleGraph V)
    {t : ℕ} (ht : 1 ≤ t) :
    bollobasLine t (homDensityFin (⊤ : SimpleGraph (Fin 2)) G) ≤
      homDensityFin (⊤ : SimpleGraph (Fin 3)) G := by
  classical
  by_cases hV : Nonempty V
  · rw [homDensityFin_top_fin_two_eq_weightedEdge_unif G,
      homDensityFin_top_fin_three_eq_weightedTriangle_unif G]
    refine bollobasLine_le_weightedTriangle G ht (fun _ ↦ by positivity) ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  · rw [not_nonempty_iff] at hV
    have hcard : Fintype.card V = 0 := Fintype.card_eq_zero
    rw [homDensityFin_def, homDensityFin_def, hcard, bollobasLine_def]; simp only [Fintype.card_fin]
    norm_num; have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    exact div_nonneg (by linarith) (by positivity)

private theorem homDensityFin_top_fin_two_lt_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    homDensityFin (⊤ : SimpleGraph (Fin 2)) G < 1 := by
  classical
  by_cases hV : Nonempty V
  · have hpos : (0 : ℝ) < (Fintype.card V ^ 2 : ℝ) := by
      have : 0 < Fintype.card V := Fintype.card_pos; positivity
    obtain ⟨v₀⟩ := hV; rw [homDensityFin_def, Fintype.card_fin]
    have hlt : Nat.card ((⊤ : SimpleGraph (Fin 2)) →g G) < Fintype.card V ^ 2 := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_fin 2, ← Fintype.card_fun]
      refine Fintype.card_lt_of_injective_not_surjective DFunLike.coe DFunLike.coe_injective ?_
      intro hsurj; obtain ⟨φ, hφ⟩ := hsurj (fun _ ↦ v₀)
      exact G.ne_of_adj (φ.map_rel (by simp : (⊤ : SimpleGraph (Fin 2)).Adj 0 1))
        ((congrFun hφ 0).trans (congrFun hφ 1).symm)
    exact (div_lt_one hpos).mpr (by exact_mod_cast hlt)
  · rw [not_nonempty_iff] at hV; rw [homDensityFin_def, Fintype.card_eq_zero]; norm_num

/-- **Bollobás's piecewise-linear triangle bound for finite simple graphs.** For every finite
simple graph `G`, `bollobasTriangleBound (t(K₂, G)) ≤ t(K₃, G)`. -/
theorem bollobasTriangleBound_le_homDensityFin_top_fin_three {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    bollobasTriangleBound (homDensityFin (⊤ : SimpleGraph (Fin 2)) G) ≤
      homDensityFin (⊤ : SimpleGraph (Fin 3)) G := by
  obtain ⟨ht, hmem⟩ := nat_floor_inv_one_sub_mem (homDensityFin_nonneg _ _)
    (homDensityFin_top_fin_two_lt_one G)
  rw [bollobasTriangleBound_eq_bollobasLine_of_mem_Ico ht hmem]
  exact bollobasLine_le_homDensityFin_top_fin_three G ht

/-- For every finite simple graph `G`, `(t(K₂, G), t(K₃, G)) ∈ bollobasRegion`. -/
theorem homDensityFin_pair_mem_bollobasRegion {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (homDensityFin (⊤ : SimpleGraph (Fin 2)) G,
      homDensityFin (⊤ : SimpleGraph (Fin 3)) G) ∈ bollobasRegion :=
  mem_bollobasRegion_iff.mpr ⟨⟨homDensityFin_nonneg _ _, homDensityFin_le_one _ _⟩,
    ⟨homDensityFin_nonneg _ _, homDensityFin_le_one _ _⟩,
    bollobasTriangleBound_le_homDensityFin_top_fin_three G⟩

end FiniteGraphs

section Graphons

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Bollobás's piecewise-linear triangle bound for graphons.** For every graphon `W` on a
probability space `(Ω, μ)`, `bollobasTriangleBound (t(K₂, W)) ≤ t(K₃, W)`. -/
theorem bollobasTriangleBound_le_homDensity_top_fin_three (W : Graphon Ω μ) :
    bollobasTriangleBound (homDensity (⊤ : SimpleGraph (Fin 2)) W) ≤
      homDensity (⊤ : SimpleGraph (Fin 3)) W := by
  classical
  obtain ⟨G, hG⟩ := (tendsto_homDensityFin_infiniteSampleLaw_ae_forall W).exists
  have hmemW : homDensity (⊤ : SimpleGraph (Fin 2)) W ∈ Set.Icc 0 1 :=
    ⟨homDensity_nonneg _ _, homDensity_le_one _ _⟩
  have h2_within : Tendsto (fun n ↦ homDensityFin (⊤ : SimpleGraph (Fin 2)) (G.restrictFin n))
      atTop (𝓝[Set.Icc 0 1] homDensity (⊤ : SimpleGraph (Fin 2)) W) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hG 2 (⊤ : SimpleGraph (Fin 2))) <|
      Eventually.of_forall fun n ↦ ⟨homDensityFin_nonneg _ _, homDensityFin_le_one _ _⟩
  exact le_of_tendsto_of_tendsto
    ((continuousOn_bollobasTriangleBound _ hmemW).tendsto.comp h2_within)
    (hG 3 (⊤ : SimpleGraph (Fin 3))) <| Eventually.of_forall fun n ↦
      bollobasTriangleBound_le_homDensityFin_top_fin_three (G.restrictFin n)

/-- **Bollobás's supporting-line inequality for graphons.** For every graphon `W` on `(Ω, μ)` and
`1 ≤ t`, `bollobasLine t (t(K₂, W)) ≤ t(K₃, W)`. -/
theorem bollobasLine_le_homDensity_top_fin_three (W : Graphon Ω μ) {t : ℕ} (ht : 1 ≤ t) :
    bollobasLine t (homDensity (⊤ : SimpleGraph (Fin 2)) W) ≤
      homDensity (⊤ : SimpleGraph (Fin 3)) W :=
  (bollobasLine_le_bollobasTriangleBound ht ⟨homDensity_nonneg _ _, homDensity_le_one _ _⟩).trans
    (bollobasTriangleBound_le_homDensity_top_fin_three W)

/-- For every graphon `W` on `(Ω, μ)`, `(t(K₂, W), t(K₃, W)) ∈ bollobasRegion`. -/
theorem homDensity_pair_mem_bollobasRegion (W : Graphon Ω μ) :
    (homDensity (⊤ : SimpleGraph (Fin 2)) W,
      homDensity (⊤ : SimpleGraph (Fin 3)) W) ∈ bollobasRegion :=
  mem_bollobasRegion_iff.mpr ⟨⟨homDensity_nonneg _ _, homDensity_le_one _ _⟩,
    ⟨homDensity_nonneg _ _, homDensity_le_one _ _⟩,
    bollobasTriangleBound_le_homDensity_top_fin_three W⟩

end Graphons

/-! ### 4. Sharpness witnesses: Turán complete-graph tightness and nonsymmetric counterexample -/

section Witnesses

/-- Complete-graph edge homomorphism density on `ZMod t`: `t(K₂, K_t) = 1 - 1 / t`. -/
theorem homDensityFin_top_fin_two_top_zmod (t : ℕ) [NeZero t] :
    homDensityFin (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (ZMod t)) = 1 - 1 / (t : ℝ) := by
  have ht : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr (NeZero.ne t)
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne t)
  rw [homDensityFin_def, ← SimpleGraph.card_injective_top_hom, SimpleGraph.card_injective_hom_top,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card, Fintype.card_fin]
  have hdesc : (t.descFactorial 2 : ℝ) = (t : ℝ) * ((t : ℝ) - 1) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, mul_comm]; push_cast [Nat.cast_sub ht]; ring
  rw [hdesc]; field_simp

/-- Complete-graph triangle homomorphism density on `ZMod t`: `K_t` achieves equality at
`x = 1 - 1 / t`. -/
theorem homDensityFin_top_fin_three_top_zmod (t : ℕ) [NeZero t] :
    homDensityFin (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (ZMod t)) =
      bollobasTriangleBound (1 - 1 / (t : ℝ)) := by
  have ht : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr (NeZero.ne t)
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne t)
  rw [homDensityFin_def, ← SimpleGraph.card_injective_top_hom, SimpleGraph.card_injective_hom_top,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card, Fintype.card_fin,
    bollobasTriangleBound_one_sub_one_div ht]
  have hdesc : (t.descFactorial 3 : ℝ) = (t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - 2) := by
    rcases eq_or_lt_of_le ht with rfl | ht2
    · norm_num [Nat.descFactorial]
    · rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
      push_cast [Nat.cast_sub ht, Nat.cast_sub (show 2 ≤ t from ht2)]; ring
  rw [hdesc]; field_simp

/-- Evaluation of `bollobasTriangleBound` at `3 / 4 = 1 - 1 / 4`. -/
theorem bollobasTriangleBound_three_fourths : bollobasTriangleBound (3 / 4) = 3 / 8 := by
  have h : (3 / 4 : ℝ) = 1 - 1 / (4 : ℕ) := by norm_num
  rw [h, bollobasTriangleBound_one_sub_one_div (by omega)]; norm_num

/-- **Necessity of symmetry and irreflexivity in Bollobás's bound.** For `R i j := (j.1 ≤ i.1)` on
`Fin 2`, pair density is `3 / 4` while directed `3`-cycle density is `1 / 4 < 3 / 8`. -/
theorem directed_triangle_density_fin_two_lt_bollobasTriangleBound :
    ((Nat.card {p : Fin 2 × Fin 2 // p.2.val ≤ p.1.val} : ℝ) / (Fintype.card (Fin 2) ^ 2 : ℝ) =
        3 / 4) ∧
      ((Nat.card {p : Fin 2 × Fin 2 × Fin 2 //
          p.2.1.val ≤ p.1.val ∧ p.2.2.val ≤ p.2.1.val ∧ p.1.val ≤ p.2.2.val} : ℝ) /
          (Fintype.card (Fin 2) ^ 3 : ℝ) = 1 / 4) ∧
      ((Nat.card {p : Fin 2 × Fin 2 × Fin 2 //
          p.2.1.val ≤ p.1.val ∧ p.2.2.val ≤ p.2.1.val ∧ p.1.val ≤ p.2.2.val} : ℝ) /
          (Fintype.card (Fin 2) ^ 3 : ℝ) <
        bollobasTriangleBound ((Nat.card {p : Fin 2 × Fin 2 // p.2.val ≤ p.1.val} : ℝ) /
          (Fintype.card (Fin 2) ^ 2 : ℝ))) := by
  have h2 : Nat.card {p : Fin 2 × Fin 2 // p.2.val ≤ p.1.val} = 3 :=
    Nat.card_eq_fintype_card.trans (by decide)
  have h3 : Nat.card {p : Fin 2 × Fin 2 × Fin 2 //
      p.2.1.val ≤ p.1.val ∧ p.2.2.val ≤ p.2.1.val ∧ p.1.val ≤ p.2.2.val} = 2 :=
    Nat.card_eq_fintype_card.trans (by decide)
  rw [h2, h3, Fintype.card_fin]; refine ⟨by norm_num, by norm_num, ?_⟩
  have h34 : ((3 : ℕ) : ℝ) / ((2 : ℕ) ^ 2 : ℝ) = 3 / 4 := by norm_num
  rw [h34, bollobasTriangleBound_three_fourths]; norm_num

end Witnesses

end DenseGraphLimits

end
