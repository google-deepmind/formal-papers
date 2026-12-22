module

public import PaperLib.Optimization.Conic.SecondOrderCone

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Three-Dimensional Power Cones, Weighted Geometric-Mean Duality, and Power Epigraphs

This module develops the geometric, topological, and Hilbert-space duality theory of the
three-dimensional primal and dual `α`-power cones (`0 < α < 1`) in `EuclideanSpace ℝ (Fin 3)` inside
`namespace ProperCone`:

1. **Coordinate triples and weighted geometric mean**: `ProperCone.powTriple` constructing points in
   `EuclideanSpace ℝ (Fin 3)` alongside its algebraic, inner-product, norm, and continuity API, and
   superadditivity `ProperCone.geomMean_add_le` of `(x, y) ↦ x ^ α * y ^ (1 - α)` on `ℝ≥0 × ℝ≥0`.
2. **Primal power cone**: `ProperCone.powerCone` with carrier
   `{v | 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ |v 2| ≤ (v 0) ^ α * (v 1) ^ (1 - α)}`, coordinatewise symmetries,
   salience, interior characterization `ProperCone.mem_interior_powerCone_iff`, solidity, and
   regularity.
3. **Dual power cone and exact inner-dual identification**: `ProperCone.dualPowerCone` with carrier
   `{u | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ |u 2| ≤ (u 0 / α) ^ α * (u 1 / (1 - α)) ^ (1 - α)}`, its diagonal
   rescaling equivalence `ProperCone.dualPowerRescaleEquiv`, exact Hilbert inner-dual identification
   `ProperCone.innerDual_powerCone`, and dual interior and regularity.
4. **Non-self-duality, symmetric `α = 1 / 2` rotated Lorentz bridge, and power epigraphs**: strict
   inclusion `powerCone α hα₀ hα₁ < dualPowerCone α hα₀ hα₁` and failure of self-duality for all
   `0 < α < 1`, the continuous linear equivalence `ProperCone.powerConeHalfEquiv` to
   `ProperCone.rotatedSecondOrderCone ℝ`, `p`-power and `α`-concave hypograph characterizations, and
   concrete asymmetric and symmetric benchmark witnesses.

## Main declarations

- `ProperCone.powTriple`, `ProperCone.geomMean_add_le`.
- `ProperCone.powerCone`, `ProperCone.mem_powerCone_iff`, `ProperCone.powTriple_mem_powerCone_iff`,
  `ProperCone.isSalient_powerCone`, `ProperCone.mem_interior_powerCone_iff`,
  `ProperCone.isSolid_powerCone`, `ProperCone.isRegular_powerCone`.
- `ProperCone.dualPowerCone`, `ProperCone.dualPowerRescaleEquiv`,
  `ProperCone.innerDual_powerCone`, `ProperCone.innerDual_dualPowerCone`,
  `ProperCone.mem_interior_dualPowerCone_iff`, `ProperCone.isSalient_dualPowerCone`,
  `ProperCone.isSolid_dualPowerCone`, `ProperCone.isRegular_dualPowerCone`.
- `ProperCone.powerCone_lt_dualPowerCone`, `ProperCone.not_isSelfDual_powerCone`,
  `ProperCone.not_isSelfDual_dualPowerCone`, `ProperCone.powTriple_mem_powerCone_half_iff`,
  `ProperCone.powerConeHalfEquiv`, `ProperCone.rpow_abs_le_iff_powTriple_mem_powerCone`.

## References

* Hao Zhu, Joschka Boedecker, *Generation of Custom Solvers in Rust for Convex Optimization*,
  arXiv:2609.13875 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProperCone

/-! ### Coordinate triple constructor and weighted geometric mean -/

section PowTriple

/-- Constructs a vector in `EuclideanSpace ℝ (Fin 3)` from its three real coordinates
`(x, y, z)`. -/
noncomputable def powTriple (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

/-- Definitional equality for `ProperCone.powTriple`. -/
lemma powTriple_def (x y z : ℝ) : powTriple x y z = WithLp.toLp 2 ![x, y, z] := rfl

/-- Zeroth coordinate of `ProperCone.powTriple x y z` equals `x`. -/
@[simp, grind =] lemma powTriple_apply_zero (x y z : ℝ) : powTriple x y z 0 = x := rfl

/-- First coordinate of `ProperCone.powTriple x y z` equals `y`. -/
@[simp, grind =] lemma powTriple_apply_one (x y z : ℝ) : powTriple x y z 1 = y := rfl

/-- Second coordinate of `ProperCone.powTriple x y z` equals `z`. -/
@[simp, grind =] lemma powTriple_apply_two (x y z : ℝ) : powTriple x y z 2 = z := rfl

/-- Every vector `v : EuclideanSpace ℝ (Fin 3)` equals `powTriple (v 0) (v 1) (v 2)`. -/
theorem eq_powTriple (v : EuclideanSpace ℝ (Fin 3)) : v = powTriple (v 0) (v 1) (v 2) := by
  ext i
  fin_cases i <;> rfl

/-- Injectivity of `ProperCone.powTriple`. -/
theorem powTriple_inj {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ} :
    powTriple x₁ y₁ z₁ = powTriple x₂ y₂ z₂ ↔ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨hx, hy, hz⟩ ↦ by rw [hx, hy, hz]⟩
  · simpa only [powTriple_apply_zero] using congrFun (congrArg WithLp.ofLp h) 0
  · simpa only [powTriple_apply_one] using congrFun (congrArg WithLp.ofLp h) 1
  · simpa only [powTriple_apply_two] using congrFun (congrArg WithLp.ofLp h) 2

/-- Zero triple equality `powTriple 0 0 0 = 0`. -/
@[simp] theorem powTriple_zero : powTriple 0 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise addition law for `ProperCone.powTriple`. -/
@[simp] theorem powTriple_add (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    powTriple x₁ y₁ z₁ + powTriple x₂ y₂ z₂ = powTriple (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise subtraction law for `ProperCone.powTriple`. -/
@[simp] theorem powTriple_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    powTriple x₁ y₁ z₁ - powTriple x₂ y₂ z₂ = powTriple (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise negation law for `ProperCone.powTriple`. -/
@[simp] theorem powTriple_neg (x y z : ℝ) :
    -powTriple x y z = powTriple (-x) (-y) (-z) := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise scalar multiplication law for `ProperCone.powTriple`. -/
@[simp] theorem powTriple_smul (c x y z : ℝ) :
    c • powTriple x y z = powTriple (c * x) (c * y) (c * z) := by
  ext i
  fin_cases i <;> rfl

/-- Inner product formula for `ProperCone.powTriple`. -/
@[simp] theorem inner_powTriple (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    inner ℝ (powTriple x₁ y₁ z₁) (powTriple x₂ y₂ z₂) = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, RCLike.conj_to_real, powTriple_apply_zero, powTriple_apply_one,
    powTriple_apply_two]
  ring

/-- Squared Euclidean norm formula for `ProperCone.powTriple`. -/
@[simp] theorem norm_powTriple_sq (x y z : ℝ) :
    ‖powTriple x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [powTriple_apply_zero, powTriple_apply_one, powTriple_apply_two, add_assoc]

/-- Joint continuity of `ProperCone.powTriple` as a map from `ℝ × ℝ × ℝ` to
`EuclideanSpace ℝ (Fin 3)`. -/
@[fun_prop] theorem continuous_powTriple :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ powTriple p.1 p.2.1 p.2.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact continuous_snd.comp continuous_snd

end PowTriple

section GeomMean

/-- Positive homogeneity of the weighted geometric mean `(x, y) ↦ x ^ α * y ^ (1 - α)` for
`0 < α < 1` and `c, x, y ≥ 0`. -/
theorem geomMean_smul {α c x y : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hc : 0 ≤ c) (hx : 0 ≤ x)
    (hy : 0 ≤ y) : (c * x) ^ α * (c * y) ^ (1 - α) = c * (x ^ α * y ^ (1 - α)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  rw [Real.mul_rpow hc hx, Real.mul_rpow hc hy]
  calc
    c ^ α * x ^ α * (c ^ (1 - α) * y ^ (1 - α))
        = (c ^ α * c ^ (1 - α)) * (x ^ α * y ^ (1 - α)) := by ring
    _ = c * (x ^ α * y ^ (1 - α)) := by
        rcases eq_or_lt_of_le hc with rfl | hc_pos
        · simp [Real.zero_rpow hα₀.ne']
        · rw [← Real.rpow_add hc_pos, add_sub_cancel, Real.rpow_one]

/-- Superadditivity of the weighted geometric mean `(x, y) ↦ x ^ α * y ^ (1 - α)` for `0 < α < 1`
on nonnegative pairs. -/
theorem geomMean_add_le {α x₁ y₁ x₂ y₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁) (hx₂ : 0 ≤ x₂) (hy₂ : 0 ≤ y₂) :
    x₁ ^ α * y₁ ^ (1 - α) + x₂ ^ α * y₂ ^ (1 - α) ≤ (x₁ + x₂) ^ α * (y₁ + y₂) ^ (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  rcases eq_or_lt_of_le (add_nonneg hx₁ hx₂) with hX | hX
  · have hx₁0 : x₁ = 0 := by linarith
    have hx₂0 : x₂ = 0 := by linarith
    simp [hx₁0, hx₂0, Real.zero_rpow hα₀.ne']
  · rcases eq_or_lt_of_le (add_nonneg hy₁ hy₂) with hY | hY
    · have hy₁0 : y₁ = 0 := by linarith
      have hy₂0 : y₂ = 0 := by linarith
      simp [hy₁0, hy₂0, Real.zero_rpow h1α.ne']
    · let X : ℝ := x₁ + x₂
      let Y : ℝ := y₁ + y₂
      have hG : 0 < X ^ α * Y ^ (1 - α) :=
        mul_pos (Real.rpow_pos_of_pos hX α) (Real.rpow_pos_of_pos hY (1 - α))
      have h1 : (x₁ / X) ^ α * (y₁ / Y) ^ (1 - α) ≤ α * (x₁ / X) + (1 - α) * (y₁ / Y) :=
        Real.geom_mean_le_arith_mean2_weighted hα₀.le h1α.le (div_nonneg hx₁ hX.le)
          (div_nonneg hy₁ hY.le) (add_sub_cancel α 1)
      have h2 : (x₂ / X) ^ α * (y₂ / Y) ^ (1 - α) ≤ α * (x₂ / X) + (1 - α) * (y₂ / Y) :=
        Real.geom_mean_le_arith_mean2_weighted hα₀.le h1α.le (div_nonneg hx₂ hX.le)
          (div_nonneg hy₂ hY.le) (add_sub_cancel α 1)
      rw [Real.div_rpow hx₁ hX.le, Real.div_rpow hy₁ hY.le] at h1
      rw [Real.div_rpow hx₂ hX.le, Real.div_rpow hy₂ hY.le] at h2
      have hsum : (x₁ ^ α * y₁ ^ (1 - α) + x₂ ^ α * y₂ ^ (1 - α)) / (X ^ α * Y ^ (1 - α)) ≤ 1 := by
        calc
          (x₁ ^ α * y₁ ^ (1 - α) + x₂ ^ α * y₂ ^ (1 - α)) / (X ^ α * Y ^ (1 - α))
              = (x₁ ^ α / X ^ α) * (y₁ ^ (1 - α) / Y ^ (1 - α)) +
                  (x₂ ^ α / X ^ α) * (y₂ ^ (1 - α) / Y ^ (1 - α)) := by ring
          _ ≤ (α * (x₁ / X) + (1 - α) * (y₁ / Y)) +
                (α * (x₂ / X) + (1 - α) * (y₂ / Y)) := add_le_add h1 h2
          _ = α * ((x₁ + x₂) / X) + (1 - α) * ((y₁ + y₂) / Y) := by ring
          _ = 1 := by
              change α * (X / X) + (1 - α) * (Y / Y) = 1
              rw [div_self hX.ne', div_self hY.ne']
              ring
      exact (div_le_one hG).mp hsum

end GeomMean

/-! ### Three-dimensional primal power cone, topological interior, and regularity -/

section PrimalPowerCone

/-- The three-dimensional primal `α`-power cone
`{v : EuclideanSpace ℝ (Fin 3) | 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ |v 2| ≤ (v 0) ^ α * (v 1) ^ (1 - α)}` for
`0 < α < 1`. -/
noncomputable def powerCone (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1) :
    ProperCone ℝ (EuclideanSpace ℝ (Fin 3)) where
  carrier := {v | 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ |v 2| ≤ (v 0) ^ α * (v 1) ^ (1 - α)}
  add_mem' {a b} ha hb := by
    rcases ha with ⟨ha0, ha1, ha2⟩
    rcases hb with ⟨hb0, hb1, hb2⟩
    simp only [Set.mem_ofPred_eq, PiLp.add_apply]
    refine ⟨add_nonneg ha0 hb0, add_nonneg ha1 hb1, ?_⟩
    exact (abs_add_le (a 2) (b 2)).trans
      ((add_le_add ha2 hb2).trans (geomMean_add_le hα₀ hα₁ ha0 ha1 hb0 hb1))
  zero_mem' := by simp [Real.zero_rpow hα₀.ne']
  smul_mem' c {a} ha := by
    rcases ha with ⟨ha0, ha1, ha2⟩
    simp only [Set.mem_ofPred_eq, PiLp.smul_apply]
    change 0 ≤ c.val * a 0 ∧ 0 ≤ c.val * a 1 ∧
      |c.val * a 2| ≤ (c.val * a 0) ^ α * (c.val * a 1) ^ (1 - α)
    refine ⟨mul_nonneg c.val_nonneg ha0, mul_nonneg c.val_nonneg ha1, ?_⟩
    rw [abs_mul, abs_of_nonneg c.val_nonneg, geomMean_smul hα₀ hα₁ c.val_nonneg ha0 ha1]
    exact mul_le_mul_of_nonneg_left ha2 c.val_nonneg
  isClosed' := by
    have h0 : Continuous fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0 := PiLp.continuous_apply 2 _ 0
    have h1 : Continuous fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1 := PiLp.continuous_apply 2 _ 1
    have h2 : Continuous fun v : EuclideanSpace ℝ (Fin 3) ↦ |v 2| :=
      continuous_abs.comp (PiLp.continuous_apply 2 _ 2)
    have hrpow0 : Continuous fun v : EuclideanSpace ℝ (Fin 3) ↦ (v 0) ^ α :=
      (Real.continuous_rpow_const hα₀.le).comp h0
    have hrpow1 : Continuous fun v : EuclideanSpace ℝ (Fin 3) ↦ (v 1) ^ (1 - α) :=
      (Real.continuous_rpow_const (sub_nonneg.mpr hα₁.le)).comp h1
    rw [show {v : EuclideanSpace ℝ (Fin 3) |
        0 ≤ v 0 ∧ 0 ≤ v 1 ∧ |v 2| ≤ (v 0) ^ α * (v 1) ^ (1 - α)} =
      ({v | 0 ≤ v 0} ∩ {v | 0 ≤ v 1}) ∩ {v | |v 2| ≤ (v 0) ^ α * (v 1) ^ (1 - α)} by
        ext v; simp [and_assoc]]
    exact ((isClosed_le continuous_const h0).inter (isClosed_le continuous_const h1)).inter
      (isClosed_le h2 (hrpow0.mul hrpow1))

/-- Definitional carrier equality for `ProperCone.powerCone`. -/
lemma powerCone_def (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1) :
    (powerCone α hα₀ hα₁ : Set (EuclideanSpace ℝ (Fin 3))) =
      {v | 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ |v 2| ≤ (v 0) ^ α * (v 1) ^ (1 - α)} := rfl

/-- Membership characterization for `ProperCone.powerCone`. -/
@[simp, grind =] lemma mem_powerCone_iff {α : ℝ} {hα₀ : 0 < α} {hα₁ : α < 1}
    {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ powerCone α hα₀ hα₁ ↔
      0 ≤ v 0 ∧ 0 ≤ v 1 ∧ |v 2| ≤ (v 0) ^ α * (v 1) ^ (1 - α) := .rfl

/-- Coordinate triple membership characterization for `ProperCone.powerCone`. -/
@[grind =] lemma powTriple_mem_powerCone_iff {α : ℝ} {hα₀ : 0 < α} {hα₁ : α < 1}
    {x y z : ℝ} :
    powTriple x y z ∈ powerCone α hα₀ hα₁ ↔ 0 ≤ x ∧ 0 ≤ y ∧ |z| ≤ x ^ α * y ^ (1 - α) := by
  simp only [mem_powerCone_iff, powTriple_apply_zero, powTriple_apply_one, powTriple_apply_two]

/-- Every vector in `ProperCone.powerCone` has nonnegative zeroth coordinate. -/
theorem fst_nonneg_of_mem_powerCone {α : ℝ} {hα₀ : 0 < α} {hα₁ : α < 1}
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ powerCone α hα₀ hα₁) : 0 ≤ v 0 := hv.1

/-- Every vector in `ProperCone.powerCone` has nonnegative first coordinate. -/
theorem snd_nonneg_of_mem_powerCone {α : ℝ} {hα₀ : 0 < α} {hα₁ : α < 1}
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ powerCone α hα₀ hα₁) : 0 ≤ v 1 := hv.2.1

/-- If a vector in `ProperCone.powerCone` has zero zeroth coordinate, its second coordinate is
zero. -/
theorem two_eq_zero_of_zero_eq_zero {α : ℝ} {hα₀ : 0 < α} {hα₁ : α < 1}
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ powerCone α hα₀ hα₁) (h0 : v 0 = 0) : v 2 = 0 := by
  have hle : |v 2| ≤ (v 0) ^ α * (v 1) ^ (1 - α) := hv.2.2
  rw [h0, Real.zero_rpow hα₀.ne', zero_mul] at hle
  exact abs_nonpos_iff.mp hle

/-- If a vector in `ProperCone.powerCone` has zero first coordinate, its second coordinate is
zero. -/
theorem two_eq_zero_of_one_eq_zero {α : ℝ} {hα₀ : 0 < α} {hα₁ : α < 1}
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ powerCone α hα₀ hα₁) (h1 : v 1 = 0) : v 2 = 0 := by
  have hle : |v 2| ≤ (v 0) ^ α * (v 1) ^ (1 - α) := hv.2.2
  rw [h1, Real.zero_rpow (sub_ne_zero.mpr hα₁.ne'), mul_zero] at hle
  exact abs_nonpos_iff.mp hle

/-- Reflection symmetry in the third coordinate of `ProperCone.powerCone`. -/
theorem powTriple_neg_two_mem_powerCone_iff {α : ℝ} {hα₀ : 0 < α} {hα₁ : α < 1} {x y z : ℝ} :
    powTriple x y (-z) ∈ powerCone α hα₀ hα₁ ↔ powTriple x y z ∈ powerCone α hα₀ hα₁ := by
  simp only [powTriple_mem_powerCone_iff, abs_neg]

/-- Transposing the first two coordinates swaps `α` and `1 - α` in `ProperCone.powerCone`. -/
theorem powTriple_swap_mem_powerCone_one_sub_iff {α : ℝ} {hα₀ : 0 < α} {hα₁ : α < 1}
    {x y z : ℝ} :
    powTriple y x z ∈ powerCone (1 - α) (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) ↔
      powTriple x y z ∈ powerCone α hα₀ hα₁ := by
  simp only [powTriple_mem_powerCone_iff, sub_sub_cancel, mul_comm, and_left_comm]

/-- `ProperCone.powerCone` is salient for every `0 < α < 1`. -/
theorem isSalient_powerCone {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    (powerCone α hα₀ hα₁).IsSalient := by
  rw [isSalient_iff]
  intro v hv hnv
  have hv_mem : v ∈ powerCone α hα₀ hα₁ := hv
  rw [mem_powerCone_iff] at hv hnv
  simp only [PiLp.neg_apply, neg_nonneg] at hnv
  have hv0 : v 0 = 0 := le_antisymm hnv.1 hv.1
  have hv1 : v 1 = 0 := le_antisymm hnv.2.1 hv.2.1
  have hv2 : v 2 = 0 := two_eq_zero_of_zero_eq_zero hv_mem hv0
  ext i
  fin_cases i <;> assumption

/-- The topological interior of `ProperCone.powerCone` is
`{v | 0 < v 0 ∧ 0 < v 1 ∧ |v 2| < (v 0) ^ α * (v 1) ^ (1 - α)}`. -/
theorem mem_interior_powerCone_iff {α : ℝ} {hα₀ : 0 < α} {hα₁ : α < 1}
    {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ interior (powerCone α hα₀ hα₁ : Set (EuclideanSpace ℝ (Fin 3))) ↔
      0 < v 0 ∧ 0 < v 1 ∧ |v 2| < (v 0) ^ α * (v 1) ^ (1 - α) := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hv)
    let δ : ℝ := r / 2
    have hδ : 0 < δ := by positivity
    have hδ_lt : δ ^ 2 < r ^ 2 := by
      have h1 : δ < r := by dsimp [δ]; linarith
      exact pow_lt_pow_left₀ h1 hδ.le two_ne_zero
    have hnorm0 : ‖powTriple δ 0 0‖ < r := by
      rw [← sq_lt_sq₀ (norm_nonneg _) hr.le, norm_powTriple_sq]
      linarith
    have hnorm1 : ‖powTriple 0 δ 0‖ < r := by
      rw [← sq_lt_sq₀ (norm_nonneg _) hr.le, norm_powTriple_sq]
      linarith
    have hnorm2 : ‖powTriple 0 0 δ‖ < r := by
      rw [← sq_lt_sq₀ (norm_nonneg _) hr.le, norm_powTriple_sq]
      linarith
    have hm0 : v - powTriple δ 0 0 ∈ powerCone α hα₀ hα₁ := hball (by
      simpa [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg] using hnorm0)
    have hm1 : v - powTriple 0 δ 0 ∈ powerCone α hα₀ hα₁ := hball (by
      simpa [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg] using hnorm1)
    have hp2 : v + powTriple 0 0 δ ∈ powerCone α hα₀ hα₁ := hball (by
      simpa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] using hnorm2)
    have hm2 : v - powTriple 0 0 δ ∈ powerCone α hα₀ hα₁ := hball (by
      simpa [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg] using hnorm2)
    rw [mem_powerCone_iff] at hm0 hm1 hp2 hm2
    simp only [PiLp.sub_apply, PiLp.add_apply, powTriple_apply_zero, powTriple_apply_one,
      powTriple_apply_two, sub_zero, add_zero] at hm0 hm1 hp2 hm2
    have hv0 : 0 < v 0 := by linarith [hm0.1]
    have hv1 : 0 < v 1 := by linarith [hm1.2.1]
    have hpos_le : v 2 + δ ≤ (v 0) ^ α * (v 1) ^ (1 - α) := (le_abs_self _).trans hp2.2.2
    have hneg_le : -v 2 + δ ≤ (v 0) ^ α * (v 1) ^ (1 - α) := by
      have := (neg_le_abs (v 2 - δ)).trans hm2.2.2
      linarith
    exact ⟨hv0, hv1, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  · have h0 : Continuous fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0 := PiLp.continuous_apply 2 _ 0
    have h1 : Continuous fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1 := PiLp.continuous_apply 2 _ 1
    have h2 : Continuous fun w : EuclideanSpace ℝ (Fin 3) ↦ |w 2| :=
      continuous_abs.comp (PiLp.continuous_apply 2 _ 2)
    have hrpow0 : Continuous fun w : EuclideanSpace ℝ (Fin 3) ↦ (w 0) ^ α :=
      (Real.continuous_rpow_const hα₀.le).comp h0
    have hrpow1 : Continuous fun w : EuclideanSpace ℝ (Fin 3) ↦ (w 1) ^ (1 - α) :=
      (Real.continuous_rpow_const (sub_nonneg.mpr hα₁.le)).comp h1
    refine mem_interior.mpr ⟨{w : EuclideanSpace ℝ (Fin 3) |
        0 < w 0 ∧ 0 < w 1 ∧ |w 2| < (w 0) ^ α * (w 1) ^ (1 - α)}, ?_, ?_, hv⟩
    · rintro w ⟨hw0, hw1, hw2⟩
      exact ⟨hw0.le, hw1.le, hw2.le⟩
    · rw [show {w : EuclideanSpace ℝ (Fin 3) |
          0 < w 0 ∧ 0 < w 1 ∧ |w 2| < (w 0) ^ α * (w 1) ^ (1 - α)} =
        ({w | 0 < w 0} ∩ {w | 0 < w 1}) ∩ {w | |w 2| < (w 0) ^ α * (w 1) ^ (1 - α)} by
          ext w; simp [and_assoc]]
      exact ((isOpen_lt continuous_const h0).inter (isOpen_lt continuous_const h1)).inter
        (isOpen_lt h2 (hrpow0.mul hrpow1))

/-- Coordinate triple characterization of the interior of `ProperCone.powerCone`. -/
@[simp, grind =] lemma powTriple_mem_interior_powerCone_iff {α : ℝ} {hα₀ : 0 < α} {hα₁ : α < 1}
    {x y z : ℝ} :
    powTriple x y z ∈ interior (powerCone α hα₀ hα₁ : Set (EuclideanSpace ℝ (Fin 3))) ↔
      0 < x ∧ 0 < y ∧ |z| < x ^ α * y ^ (1 - α) := by
  simp only [mem_interior_powerCone_iff, powTriple_apply_zero, powTriple_apply_one,
    powTriple_apply_two]

/-- The point `powTriple 1 1 0` lies in the interior of `ProperCone.powerCone` for all
`0 < α < 1`. -/
theorem powTriple_one_one_zero_mem_interior_powerCone {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    powTriple 1 1 0 ∈ interior (powerCone α hα₀ hα₁ : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [powTriple_mem_interior_powerCone_iff]
  norm_num

/-- `ProperCone.powerCone` is solid for every `0 < α < 1`. -/
theorem isSolid_powerCone {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    (powerCone α hα₀ hα₁).IsSolid :=
  ⟨powTriple 1 1 0, powTriple_one_one_zero_mem_interior_powerCone hα₀ hα₁⟩

/-- `ProperCone.powerCone` is regular (both salient and solid) for every `0 < α < 1`. -/
theorem isRegular_powerCone {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    (powerCone α hα₀ hα₁).IsRegular :=
  ⟨isSalient_powerCone hα₀ hα₁, isSolid_powerCone hα₀ hα₁⟩

end PrimalPowerCone

/-! ### Dual power cone, diagonal rescaling, and exact inner-dual identification -/

section DualPowerCone

/-- Diagonal rescaling continuous linear equivalence `D_α` sending `(u₀, u₁, u₂)` to
`(u₀ / α, u₁ / (1 - α), u₂)`. -/
noncomputable def dualPowerRescaleEquiv (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1) :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun u := powTriple (u 0 / α) (u 1 / (1 - α)) (u 2)
  invFun w := powTriple (α * w 0) ((1 - α) * w 1) (w 2)
  left_inv u := by
    ext i
    fin_cases i
    · change α * (u 0 / α) = u 0; exact mul_div_cancel₀ _ hα₀.ne'
    · change (1 - α) * (u 1 / (1 - α)) = u 1; exact mul_div_cancel₀ _ (sub_ne_zero.mpr hα₁.ne')
    · rfl
  right_inv w := by
    have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα₁.ne'
    ext i
    fin_cases i
    · simp [mul_div_cancel_left₀ _ hα₀.ne']
    · simp [mul_div_cancel_left₀ _ h1α]
    · simp
  map_add' u v := by
    ext i
    fin_cases i <;> simp [add_div]
  map_smul' c u := by
    ext i
    fin_cases i <;> simp [mul_div_assoc]
  continuous_toFun := by
    have h0 : Continuous fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0 / α :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).div_const α
    have h1 : Continuous fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1 / (1 - α) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).div_const (1 - α)
    have h2 : Continuous fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2 :=
      PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2
    exact continuous_powTriple.comp (h0.prodMk (h1.prodMk h2))
  continuous_invFun := by
    have h0 : Continuous fun w : EuclideanSpace ℝ (Fin 3) ↦ α * w 0 :=
      continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0)
    have h1 : Continuous fun w : EuclideanSpace ℝ (Fin 3) ↦ (1 - α) * w 1 :=
      continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1)
    have h2 : Continuous fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2 :=
      PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2
    exact continuous_powTriple.comp (h0.prodMk (h1.prodMk h2))

/-- Coordinate evaluation of `ProperCone.dualPowerRescaleEquiv`. -/
@[simp, grind =] lemma dualPowerRescaleEquiv_apply {α : ℝ} {hα₀ : 0 < α} {hα₁ : α < 1}
    (u : EuclideanSpace ℝ (Fin 3)) :
    dualPowerRescaleEquiv α hα₀ hα₁ u = powTriple (u 0 / α) (u 1 / (1 - α)) (u 2) := rfl

/-- Coordinate evaluation of `(ProperCone.dualPowerRescaleEquiv).symm`. -/
@[simp, grind =] lemma dualPowerRescaleEquiv_symm_apply {α : ℝ} {hα₀ : 0 < α} {hα₁ : α < 1}
    (w : EuclideanSpace ℝ (Fin 3)) :
    (dualPowerRescaleEquiv α hα₀ hα₁).symm w = powTriple (α * w 0) ((1 - α) * w 1) (w 2) := rfl

/-- The three-dimensional dual `α`-power cone
`{u | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ |u 2| ≤ (u 0 / α) ^ α * (u 1 / (1 - α)) ^ (1 - α)}`
in `EuclideanSpace ℝ (Fin 3)` for `0 < α < 1`, corresponding to the preimage of
`ProperCone.powerCone` under `ProperCone.dualPowerRescaleEquiv`. -/
noncomputable def dualPowerCone (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1) :
    ProperCone ℝ (EuclideanSpace ℝ (Fin 3)) where
  carrier := {u | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ |u 2| ≤ (u 0 / α) ^ α * (u 1 / (1 - α)) ^ (1 - α)}
  add_mem' {a b} ha hb := by
    have h1α : 0 < 1 - α := sub_pos.mpr hα₁
    rcases ha with ⟨ha0, ha1, ha2⟩
    rcases hb with ⟨hb0, hb1, hb2⟩
    simp only [Set.mem_ofPred_eq, PiLp.add_apply]
    refine ⟨add_nonneg ha0 hb0, add_nonneg ha1 hb1, ?_⟩
    have ha0' : 0 ≤ a 0 / α := div_nonneg ha0 hα₀.le
    have ha1' : 0 ≤ a 1 / (1 - α) := div_nonneg ha1 h1α.le
    have hb0' : 0 ≤ b 0 / α := div_nonneg hb0 hα₀.le
    have hb1' : 0 ≤ b 1 / (1 - α) := div_nonneg hb1 h1α.le
    rw [add_div, add_div]
    exact (abs_add_le (a 2) (b 2)).trans
      ((add_le_add ha2 hb2).trans (geomMean_add_le hα₀ hα₁ ha0' ha1' hb0' hb1'))
  zero_mem' := by simp [Real.zero_rpow hα₀.ne']
  smul_mem' c {a} ha := by
    have h1α : 0 < 1 - α := sub_pos.mpr hα₁
    rcases ha with ⟨ha0, ha1, ha2⟩
    simp only [Set.mem_ofPred_eq, PiLp.smul_apply]
    change 0 ≤ c.val * a 0 ∧ 0 ≤ c.val * a 1 ∧
      |c.val * a 2| ≤ (c.val * a 0 / α) ^ α * (c.val * a 1 / (1 - α)) ^ (1 - α)
    refine ⟨mul_nonneg c.val_nonneg ha0, mul_nonneg c.val_nonneg ha1, ?_⟩
    rw [abs_mul, abs_of_nonneg c.val_nonneg, mul_div_assoc, mul_div_assoc,
      geomMean_smul hα₀ hα₁ c.val_nonneg (div_nonneg ha0 hα₀.le) (div_nonneg ha1 h1α.le)]
    exact mul_le_mul_of_nonneg_left ha2 c.val_nonneg
  isClosed' := by
    have h0 : Continuous fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0 := PiLp.continuous_apply 2 _ 0
    have h1 : Continuous fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1 := PiLp.continuous_apply 2 _ 1
    have h2 : Continuous fun u : EuclideanSpace ℝ (Fin 3) ↦ |u 2| :=
      continuous_abs.comp (PiLp.continuous_apply 2 _ 2)
    have hrpow0 : Continuous fun u : EuclideanSpace ℝ (Fin 3) ↦ (u 0 / α) ^ α :=
      (Real.continuous_rpow_const hα₀.le).comp (h0.div_const α)
    have hrpow1 : Continuous fun u : EuclideanSpace ℝ (Fin 3) ↦ (u 1 / (1 - α)) ^ (1 - α) :=
      (Real.continuous_rpow_const (sub_nonneg.mpr hα₁.le)).comp (h1.div_const (1 - α))
    rw [show {u : EuclideanSpace ℝ (Fin 3) |
        0 ≤ u 0 ∧ 0 ≤ u 1 ∧ |u 2| ≤ (u 0 / α) ^ α * (u 1 / (1 - α)) ^ (1 - α)} =
      ({u | 0 ≤ u 0} ∩ {u | 0 ≤ u 1}) ∩
        {u | |u 2| ≤ (u 0 / α) ^ α * (u 1 / (1 - α)) ^ (1 - α)} by ext u; simp [and_assoc]]
    exact ((isClosed_le continuous_const h0).inter (isClosed_le continuous_const h1)).inter
      (isClosed_le h2 (hrpow0.mul hrpow1))

/-- Definitional carrier equality for `ProperCone.dualPowerCone`. -/
lemma dualPowerCone_def (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1) :
    (dualPowerCone α hα₀ hα₁ : Set (EuclideanSpace ℝ (Fin 3))) =
      {u | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ |u 2| ≤ (u 0 / α) ^ α * (u 1 / (1 - α)) ^ (1 - α)} := rfl

/-- Membership characterization for `ProperCone.dualPowerCone`. -/
@[simp, grind =] lemma mem_dualPowerCone_iff {α : ℝ} {hα₀ : 0 < α} {hα₁ : α < 1}
    {u : EuclideanSpace ℝ (Fin 3)} :
    u ∈ dualPowerCone α hα₀ hα₁ ↔
      0 ≤ u 0 ∧ 0 ≤ u 1 ∧ |u 2| ≤ (u 0 / α) ^ α * (u 1 / (1 - α)) ^ (1 - α) := .rfl

/-- Coordinate triple membership characterization for `ProperCone.dualPowerCone`. -/
@[grind =] lemma powTriple_mem_dualPowerCone_iff {α : ℝ} {hα₀ : 0 < α} {hα₁ : α < 1}
    {x y z : ℝ} :
    powTriple x y z ∈ dualPowerCone α hα₀ hα₁ ↔
      0 ≤ x ∧ 0 ≤ y ∧ |z| ≤ (x / α) ^ α * (y / (1 - α)) ^ (1 - α) := by
  simp only [mem_dualPowerCone_iff, powTriple_apply_zero, powTriple_apply_one, powTriple_apply_two]

/-- `ProperCone.dualPowerRescaleEquiv` intertwines `ProperCone.dualPowerCone` and
`ProperCone.powerCone`. -/
theorem dualPowerRescaleEquiv_mem_powerCone_iff {α : ℝ} {hα₀ : 0 < α} {hα₁ : α < 1}
    {u : EuclideanSpace ℝ (Fin 3)} :
    dualPowerRescaleEquiv α hα₀ hα₁ u ∈ powerCone α hα₀ hα₁ ↔ u ∈ dualPowerCone α hα₀ hα₁ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  rw [dualPowerRescaleEquiv_apply, powTriple_mem_powerCone_iff, mem_dualPowerCone_iff]
  simp only [div_nonneg_iff, hα₀.le, h1α.le, and_true, hα₀.not_ge, h1α.not_ge, and_false, or_false]

/-- Preimage of `ProperCone.powerCone` under `ProperCone.dualPowerRescaleEquiv` equals
`ProperCone.dualPowerCone`. -/
theorem powerCone_comap_dualPowerRescaleEquiv {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    (powerCone α hα₀ hα₁).comap (dualPowerRescaleEquiv α hα₀ hα₁).toContinuousLinearMap =
      dualPowerCone α hα₀ hα₁ := by
  ext u
  exact dualPowerRescaleEquiv_mem_powerCone_iff

/-- Primal–dual weighted pairing inequality: `|v 2 * u 2| ≤ v 0 * u 0 + v 1 * u 1` for every
`v ∈ powerCone α` and `u ∈ dualPowerCone α`. -/
theorem abs_mul_le_of_mem_powerCone_of_mem_dualPowerCone {α : ℝ} {hα₀ : 0 < α} {hα₁ : α < 1}
    {v u : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ powerCone α hα₀ hα₁)
    (hu : u ∈ dualPowerCone α hα₀ hα₁) :
    |v 2 * u 2| ≤ v 0 * u 0 + v 1 * u 1 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  rcases hv with ⟨hv0, hv1, hv2⟩
  rcases hu with ⟨hu0, hu1, hu2⟩
  have hu0' : 0 ≤ u 0 / α := div_nonneg hu0 hα₀.le
  have hu1' : 0 ≤ u 1 / (1 - α) := div_nonneg hu1 h1α.le
  have hmul : |v 2| * |u 2| ≤
      ((v 0 * u 0) / α) ^ α * ((v 1 * u 1) / (1 - α)) ^ (1 - α) := by
    calc
      |v 2| * |u 2| ≤ ((v 0) ^ α * (v 1) ^ (1 - α)) *
          ((u 0 / α) ^ α * (u 1 / (1 - α)) ^ (1 - α)) :=
        mul_le_mul hv2 hu2 (abs_nonneg _) (by positivity)
      _ = ((v 0) ^ α * (u 0 / α) ^ α) * ((v 1) ^ (1 - α) * (u 1 / (1 - α)) ^ (1 - α)) := by
        ring
      _ = (v 0 * (u 0 / α)) ^ α * (v 1 * (u 1 / (1 - α))) ^ (1 - α) := by
        rw [← Real.mul_rpow hv0 hu0', ← Real.mul_rpow hv1 hu1']
      _ = ((v 0 * u 0) / α) ^ α * ((v 1 * u 1) / (1 - α)) ^ (1 - α) := by
        simp only [mul_div_assoc]
  have hamgm : ((v 0 * u 0) / α) ^ α * ((v 1 * u 1) / (1 - α)) ^ (1 - α) ≤
      α * ((v 0 * u 0) / α) + (1 - α) * ((v 1 * u 1) / (1 - α)) :=
    Real.geom_mean_le_arith_mean2_weighted hα₀.le h1α.le
      (div_nonneg (mul_nonneg hv0 hu0) hα₀.le)
      (div_nonneg (mul_nonneg hv1 hu1) h1α.le)
      (add_sub_cancel α 1)
  have hrhs : α * ((v 0 * u 0) / α) + (1 - α) * ((v 1 * u 1) / (1 - α)) =
      v 0 * u 0 + v 1 * u 1 := by
    rw [mul_div_cancel₀ _ hα₀.ne', mul_div_cancel₀ _ h1α.ne']
  rw [abs_mul]
  exact hmul.trans (hamgm.trans_eq hrhs)

/-- **Exact Hilbert inner-dual identification**: `ProperCone.innerDual (powerCone α hα₀ hα₁)`
equals `ProperCone.dualPowerCone α hα₀ hα₁` in `EuclideanSpace ℝ (Fin 3)`. -/
@[simp] theorem innerDual_powerCone {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ProperCone.innerDual (powerCone α hα₀ hα₁ : Set (EuclideanSpace ℝ (Fin 3))) =
      dualPowerCone α hα₀ hα₁ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  ext u
  simp only [mem_innerDual, SetLike.mem_coe, mem_dualPowerCone_iff]
  refine ⟨fun h ↦ ?_, fun hu v hv ↦ ?_⟩
  · have hu0 : 0 ≤ u 0 := by
      have h0 := h (x := powTriple 1 0 0) (by simp [Real.zero_rpow h1α.ne'])
      rw [eq_powTriple u, inner_powTriple] at h0
      linarith
    have hu1 : 0 ≤ u 1 := by
      have h1 := h (x := powTriple 0 1 0) (by simp [Real.zero_rpow hα₀.ne'])
      rw [eq_powTriple u, inner_powTriple] at h1
      linarith
    refine ⟨hu0, hu1, ?_⟩
    rcases eq_or_lt_of_le hu0 with hu0_eq | hu0_pos
    · have hu2 : u 2 = 0 := by
        by_contra hu2_ne
        have hM_pos : 0 < (u 1 + 1) / |u 2| := div_pos (by linarith) (abs_pos.mpr hu2_ne)
        let t : ℝ := ((u 1 + 1) / |u 2|) ^ (1 / α)
        have ht_nonneg : 0 ≤ t := by positivity
        have ht_rpow : t ^ α = (u 1 + 1) / |u 2| := by
          dsimp [t]
          rw [← Real.rpow_mul hM_pos.le, one_div_mul_cancel hα₀.ne', Real.rpow_one]
        have hpos_mem : powTriple t 1 (t ^ α) ∈ powerCone α hα₀ hα₁ := by
          rw [powTriple_mem_powerCone_iff]
          refine ⟨ht_nonneg, zero_le_one, ?_⟩
          rw [Real.one_rpow, mul_one, abs_of_nonneg (Real.rpow_nonneg ht_nonneg _)]
        have hneg_mem : powTriple t 1 (-(t ^ α)) ∈ powerCone α hα₀ hα₁ := by
          rw [powTriple_neg_two_mem_powerCone_iff]
          exact hpos_mem
        have hp := h hpos_mem
        have hn := h hneg_mem
        rw [eq_powTriple u, inner_powTriple] at hp hn
        rw [← hu0_eq, mul_zero, zero_add, one_mul] at hp hn
        have hmul_le : t ^ α * |u 2| ≤ u 1 := by
          rcases le_total (u 2) 0 with h2 | h2
          · rw [abs_of_nonpos h2]; linarith
          · rw [abs_of_nonneg h2]; linarith
        rw [ht_rpow, div_mul_cancel₀ _ (abs_ne_zero.mpr hu2_ne)] at hmul_le
        linarith
      simp [← hu0_eq, hu2, Real.zero_rpow hα₀.ne']
    · rcases eq_or_lt_of_le hu1 with hu1_eq | hu1_pos
      · have hu2 : u 2 = 0 := by
          by_contra hu2_ne
          have hM_pos : 0 < (u 0 + 1) / |u 2| := div_pos (by linarith) (abs_pos.mpr hu2_ne)
          let t : ℝ := ((u 0 + 1) / |u 2|) ^ (1 / (1 - α))
          have ht_nonneg : 0 ≤ t := by positivity
          have ht_rpow : t ^ (1 - α) = (u 0 + 1) / |u 2| := by
            dsimp [t]
            rw [← Real.rpow_mul hM_pos.le, one_div_mul_cancel h1α.ne', Real.rpow_one]
          have hpos_mem : powTriple 1 t (t ^ (1 - α)) ∈ powerCone α hα₀ hα₁ := by
            rw [powTriple_mem_powerCone_iff]
            refine ⟨zero_le_one, ht_nonneg, ?_⟩
            rw [Real.one_rpow, one_mul, abs_of_nonneg (Real.rpow_nonneg ht_nonneg _)]
          have hneg_mem : powTriple 1 t (-(t ^ (1 - α))) ∈ powerCone α hα₀ hα₁ := by
            rw [powTriple_neg_two_mem_powerCone_iff]
            exact hpos_mem
          have hp := h hpos_mem
          have hn := h hneg_mem
          rw [eq_powTriple u, inner_powTriple] at hp hn
          rw [← hu1_eq, mul_zero, one_mul, add_zero] at hp hn
          have hmul_le : t ^ (1 - α) * |u 2| ≤ u 0 := by
            rcases le_total (u 2) 0 with h2 | h2
            · rw [abs_of_nonpos h2]; linarith
            · rw [abs_of_nonneg h2]; linarith
          rw [ht_rpow, div_mul_cancel₀ _ (abs_ne_zero.mpr hu2_ne)] at hmul_le
          linarith
        simp [← hu1_eq, hu2, Real.zero_rpow h1α.ne']
      · let x : ℝ := α / u 0
        let y : ℝ := (1 - α) / u 1
        let g : ℝ := x ^ α * y ^ (1 - α)
        have hx : 0 < x := div_pos hα₀ hu0_pos
        have hy : 0 < y := div_pos h1α hu1_pos
        have hg : 0 < g := mul_pos (Real.rpow_pos_of_pos hx α) (Real.rpow_pos_of_pos hy (1 - α))
        have hpos_mem : powTriple x y g ∈ powerCone α hα₀ hα₁ := by
          rw [powTriple_mem_powerCone_iff]
          exact ⟨hx.le, hy.le, (abs_of_pos hg).le⟩
        have hneg_mem : powTriple x y (-g) ∈ powerCone α hα₀ hα₁ := by
          rw [powTriple_neg_two_mem_powerCone_iff]
          exact hpos_mem
        have hp := h hpos_mem
        have hn := h hneg_mem
        rw [eq_powTriple u, inner_powTriple] at hp hn
        have hxy : x * u 0 + y * u 1 = 1 := by
          dsimp [x, y]
          rw [div_mul_cancel₀ _ hu0_pos.ne', div_mul_cancel₀ _ hu1_pos.ne']
          ring
        rw [hxy] at hp hn
        have hgle : g * |u 2| ≤ 1 := by
          rcases le_total (u 2) 0 with h2 | h2
          · rw [abs_of_nonpos h2]; linarith
          · rw [abs_of_nonneg h2]; linarith
        have hginv : g * ((u 0 / α) ^ α * (u 1 / (1 - α)) ^ (1 - α)) = 1 := by
          dsimp [g]
          calc
            (x ^ α * y ^ (1 - α)) * ((u 0 / α) ^ α * (u 1 / (1 - α)) ^ (1 - α))
                = (x ^ α * (u 0 / α) ^ α) * (y ^ (1 - α) * (u 1 / (1 - α)) ^ (1 - α)) := by ring
            _ = (x * (u 0 / α)) ^ α * (y * (u 1 / (1 - α))) ^ (1 - α) := by
                rw [← Real.mul_rpow hx.le (div_nonneg hu0 hα₀.le),
                  ← Real.mul_rpow hy.le (div_nonneg hu1 h1α.le)]
            _ = (1 : ℝ) ^ α * (1 : ℝ) ^ (1 - α) := by
                dsimp [x, y]
                rw [div_mul_div_comm, mul_comm α (u 0), div_self (mul_ne_zero hu0_pos.ne' hα₀.ne'),
                  div_mul_div_comm, mul_comm (1 - α) (u 1),
                  div_self (mul_ne_zero hu1_pos.ne' h1α.ne')]
            _ = 1 := by norm_num
        rw [← hginv] at hgle
        exact le_of_mul_le_mul_left hgle hg
  · change 0 ≤ inner ℝ v u
    rw [eq_powTriple v, eq_powTriple u, inner_powTriple]
    have habs :=
      abs_mul_le_of_mem_powerCone_of_mem_dualPowerCone hv ((mem_dualPowerCone_iff).mpr hu)
    linarith [(abs_le.mp habs).1]

/-- Bipolar identification: `ProperCone.innerDual (dualPowerCone α hα₀ hα₁)` equals
`ProperCone.powerCone α hα₀ hα₁`. -/
@[simp] theorem innerDual_dualPowerCone {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ProperCone.innerDual (dualPowerCone α hα₀ hα₁ : Set (EuclideanSpace ℝ (Fin 3))) =
      powerCone α hα₀ hα₁ := by
  rw [← innerDual_powerCone hα₀ hα₁, innerDual_innerDual]

/-- Membership in the polar cone of `ProperCone.powerCone` means `-v ∈ dualPowerCone`. -/
theorem mem_polar_powerCone_iff {α : ℝ} {hα₀ : 0 < α} {hα₁ : α < 1}
    {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ (powerCone α hα₀ hα₁).polar ↔ -v ∈ dualPowerCone α hα₀ hα₁ := by
  rw [mem_polar_iff_neg_mem_innerDual, innerDual_powerCone]

/-- Membership in the polar cone of `ProperCone.dualPowerCone` means `-v ∈ powerCone`. -/
theorem mem_polar_dualPowerCone_iff {α : ℝ} {hα₀ : 0 < α} {hα₁ : α < 1}
    {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ (dualPowerCone α hα₀ hα₁).polar ↔ -v ∈ powerCone α hα₀ hα₁ := by
  rw [mem_polar_iff_neg_mem_innerDual, innerDual_dualPowerCone]

/-- The topological interior of `ProperCone.dualPowerCone` is
`{u | 0 < u 0 ∧ 0 < u 1 ∧ |u 2| < (u 0 / α) ^ α * (u 1 / (1 - α)) ^ (1 - α)}`. -/
theorem mem_interior_dualPowerCone_iff {α : ℝ} {hα₀ : 0 < α} {hα₁ : α < 1}
    {u : EuclideanSpace ℝ (Fin 3)} :
    u ∈ interior (dualPowerCone α hα₀ hα₁ : Set (EuclideanSpace ℝ (Fin 3))) ↔
      0 < u 0 ∧ 0 < u 1 ∧ |u 2| < (u 0 / α) ^ α * (u 1 / (1 - α)) ^ (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  let e := (dualPowerRescaleEquiv α hα₀ hα₁).toHomeomorph
  have hpre : (dualPowerCone α hα₀ hα₁ : Set (EuclideanSpace ℝ (Fin 3))) =
      e ⁻¹' (powerCone α hα₀ hα₁ : Set (EuclideanSpace ℝ (Fin 3))) := by
    ext w
    exact dualPowerRescaleEquiv_mem_powerCone_iff.symm
  rw [hpre, ← e.preimage_interior, Set.mem_preimage]
  change dualPowerRescaleEquiv α hα₀ hα₁ u ∈
      interior (powerCone α hα₀ hα₁ : Set (EuclideanSpace ℝ (Fin 3))) ↔ _
  rw [dualPowerRescaleEquiv_apply, powTriple_mem_interior_powerCone_iff]
  simp only [div_pos_iff, hα₀, h1α, and_true, hα₀.not_gt, h1α.not_gt, and_false, or_false]

/-- `ProperCone.dualPowerCone` is salient for every `0 < α < 1`. -/
theorem isSalient_dualPowerCone {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    (dualPowerCone α hα₀ hα₁).IsSalient := by
  rw [← innerDual_powerCone hα₀ hα₁]
  exact (isSolid_powerCone hα₀ hα₁).isSalient_innerDual

/-- `ProperCone.dualPowerCone` is solid for every `0 < α < 1`. -/
theorem isSolid_dualPowerCone {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    (dualPowerCone α hα₀ hα₁).IsSolid := by
  rw [← innerDual_powerCone hα₀ hα₁, isSolid_innerDual_iff_isSalient]
  exact isSalient_powerCone hα₀ hα₁

/-- `ProperCone.dualPowerCone` is regular (both salient and solid) for every `0 < α < 1`. -/
theorem isRegular_dualPowerCone {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    (dualPowerCone α hα₀ hα₁).IsRegular :=
  ⟨isSalient_dualPowerCone hα₀ hα₁, isSolid_dualPowerCone hα₀ hα₁⟩

end DualPowerCone

/-! ### Non-self-duality, symmetric rotated Lorentz bridge, and power epigraphs -/

section SelfDualityAndBridges

/-- The dual-to-primal boundary scaling constant `(1 / α) ^ α * (1 / (1 - α)) ^ (1 - α)` for
`0 < α < 1`. -/
noncomputable def dualPowerWitnessConst (α : ℝ) : ℝ :=
  (1 / α) ^ α * (1 / (1 - α)) ^ (1 - α)

/-- Definitional equality for `ProperCone.dualPowerWitnessConst`. -/
lemma dualPowerWitnessConst_def (α : ℝ) :
    dualPowerWitnessConst α = (1 / α) ^ α * (1 / (1 - α)) ^ (1 - α) := rfl

/-- For every `0 < α < 1`, `1 < dualPowerWitnessConst α`. -/
theorem one_lt_dualPowerWitnessConst {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    1 < dualPowerWitnessConst α := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have ha : 1 < 1 / α := one_lt_one_div hα₀ hα₁
  have hb : 1 < 1 / (1 - α) := one_lt_one_div h1α (sub_lt_self 1 hα₀)
  have hpa : 1 < (1 / α) ^ α := Real.one_lt_rpow ha hα₀
  have hpb : 1 < (1 / (1 - α)) ^ (1 - α) := Real.one_lt_rpow hb h1α
  rw [dualPowerWitnessConst_def]
  exact one_lt_mul_of_lt_of_le hpa hpb.le

/-- Every vector in `ProperCone.powerCone α` also lies in `ProperCone.dualPowerCone α`. -/
theorem powerCone_le_dualPowerCone {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    powerCone α hα₀ hα₁ ≤ dualPowerCone α hα₀ hα₁ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  intro v hv
  rcases hv with ⟨hv0, hv1, hv2⟩
  refine ⟨hv0, hv1, ?_⟩
  have hc : 1 ≤ dualPowerWitnessConst α := (one_lt_dualPowerWitnessConst hα₀ hα₁).le
  have hprod_nonneg : 0 ≤ (v 0) ^ α * (v 1) ^ (1 - α) := by positivity
  calc
    |v 2| ≤ (v 0) ^ α * (v 1) ^ (1 - α) := hv2
    _ ≤ dualPowerWitnessConst α * ((v 0) ^ α * (v 1) ^ (1 - α)) :=
      le_mul_of_one_le_left hprod_nonneg hc
    _ = ((1 / α) ^ α * (v 0) ^ α) * ((1 / (1 - α)) ^ (1 - α) * (v 1) ^ (1 - α)) := by
      rw [dualPowerWitnessConst_def]; ring
    _ = (v 0 / α) ^ α * (v 1 / (1 - α)) ^ (1 - α) := by
      rw [← Real.mul_rpow (div_nonneg zero_le_one hα₀.le) hv0,
        ← Real.mul_rpow (div_nonneg zero_le_one h1α.le) hv1, one_div_mul_eq_div, one_div_mul_eq_div]

/-- The point `powTriple 1 1 (dualPowerWitnessConst α)` belongs to `ProperCone.dualPowerCone α`. -/
theorem powTriple_one_one_witness_mem_dualPowerCone {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    powTriple 1 1 (dualPowerWitnessConst α) ∈ dualPowerCone α hα₀ hα₁ := by
  rw [powTriple_mem_dualPowerCone_iff]
  refine ⟨zero_le_one, zero_le_one, ?_⟩
  have hpos : 0 < dualPowerWitnessConst α :=
    zero_lt_one.trans (one_lt_dualPowerWitnessConst hα₀ hα₁)
  rw [abs_of_pos hpos, dualPowerWitnessConst_def]

/-- The point `powTriple 1 1 (dualPowerWitnessConst α)` does not belong to
`ProperCone.powerCone α`. -/
theorem powTriple_one_one_witness_not_mem_powerCone {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    powTriple 1 1 (dualPowerWitnessConst α) ∉ powerCone α hα₀ hα₁ := by
  rw [powTriple_mem_powerCone_iff]
  rintro ⟨-, -, hle⟩
  have hlt := one_lt_dualPowerWitnessConst hα₀ hα₁
  rw [Real.one_rpow, Real.one_rpow, mul_one, abs_of_pos (zero_lt_one.trans hlt)] at hle
  linarith

/-- Strict inclusion `powerCone α < dualPowerCone α` for every `0 < α < 1`. -/
theorem powerCone_lt_dualPowerCone {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    powerCone α hα₀ hα₁ < dualPowerCone α hα₀ hα₁ :=
  lt_of_le_not_ge (powerCone_le_dualPowerCone hα₀ hα₁) fun hge ↦
    powTriple_one_one_witness_not_mem_powerCone hα₀ hα₁
      (hge (powTriple_one_one_witness_mem_dualPowerCone hα₀ hα₁))

/-- For every `0 < α < 1` (including `α = 1 / 2`), `ProperCone.powerCone α` is not self-dual. -/
theorem not_isSelfDual_powerCone {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ¬ (powerCone α hα₀ hα₁).IsSelfDual := by
  rw [isSelfDual_iff, innerDual_powerCone]
  exact (powerCone_lt_dualPowerCone hα₀ hα₁).ne'

/-- For every `0 < α < 1` (including `α = 1 / 2`), `ProperCone.dualPowerCone α` is not
self-dual. -/
theorem not_isSelfDual_dualPowerCone {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ¬ (dualPowerCone α hα₀ hα₁).IsSelfDual := by
  rw [isSelfDual_iff, innerDual_dualPowerCone]
  exact (powerCone_lt_dualPowerCone hα₀ hα₁).ne

/-- Algebraic characterization of membership in the symmetric power cone `powerCone (1 / 2)`:
`powTriple x y z ∈ powerCone (1 / 2) ↔ 0 ≤ x ∧ 0 ≤ y ∧ z ^ 2 ≤ x * y`. -/
theorem powTriple_mem_powerCone_half_iff {x y z : ℝ} :
    powTriple x y z ∈ powerCone (1 / 2 : ℝ) (by norm_num) (by norm_num) ↔
      0 ≤ x ∧ 0 ≤ y ∧ z ^ 2 ≤ x * y := by
  rw [powTriple_mem_powerCone_iff]
  norm_num only
  refine and_congr_right fun hx ↦ and_congr_right fun hy ↦ ?_
  rw [← Real.mul_rpow hx hy, ← Real.sqrt_eq_rpow]
  have hsqrt_nonneg : 0 ≤ √(x * y) := Real.sqrt_nonneg _
  rw [← sq_le_sq₀ (abs_nonneg z) hsqrt_nonneg, sq_abs, Real.sq_sqrt (mul_nonneg hx hy)]

/-- Algebraic characterization of membership in the dual symmetric power cone
`dualPowerCone (1 / 2)`:
`powTriple u v w ∈ dualPowerCone (1 / 2) ↔ 0 ≤ u ∧ 0 ≤ v ∧ w ^ 2 ≤ 4 * u * v`. -/
theorem powTriple_mem_dualPowerCone_half_iff {u v w : ℝ} :
    powTriple u v w ∈ dualPowerCone (1 / 2 : ℝ) (by norm_num) (by norm_num) ↔
      0 ≤ u ∧ 0 ≤ v ∧ w ^ 2 ≤ 4 * u * v := by
  rw [powTriple_mem_dualPowerCone_iff]
  norm_num only
  refine and_congr_right fun hu ↦ and_congr_right fun hv ↦ ?_
  rw [← Real.mul_rpow (by linarith) (by linarith), ← Real.sqrt_eq_rpow]
  have hsqrt_nonneg : 0 ≤ √((u / (1 / 2)) * (v / (1 / 2))) := Real.sqrt_nonneg _
  rw [← sq_le_sq₀ (abs_nonneg w) hsqrt_nonneg, sq_abs,
    Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))]
  ring_nf

/-- Continuous linear equivalence between `EuclideanSpace ℝ (Fin 3)` and
`WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)` sending `v` to `((v 0, v 1), √2 * v 2)`, identifying
`ProperCone.powerCone (1 / 2)` with `ProperCone.rotatedSecondOrderCone ℝ`. -/
noncomputable def powerConeHalfEquiv :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) where
  toFun v := WithLp.toLp 2 (WithLp.toLp 2 (v 0, v 1), √2 * v 2)
  invFun w := powTriple w.fst.fst w.fst.snd (w.snd / √2)
  left_inv v := by
    have hrt2 : (√2 : ℝ) ≠ 0 := by positivity
    ext i
    fin_cases i
    · rfl
    · rfl
    · simp [mul_div_cancel_left₀ _ hrt2]
  right_inv w := by
    have hrt2 : (√2 : ℝ) ≠ 0 := by positivity
    apply (WithLp.equiv 2 (WithLp 2 (ℝ × ℝ) × ℝ)).injective
    apply Prod.ext
    · exact (WithLp.equiv 2 (ℝ × ℝ)).injective (Prod.ext rfl rfl)
    · simp [mul_div_cancel₀ _ hrt2]
  map_add' u v := by
    apply (WithLp.equiv 2 (WithLp 2 (ℝ × ℝ) × ℝ)).injective
    apply Prod.ext
    · exact (WithLp.equiv 2 (ℝ × ℝ)).injective (Prod.ext rfl rfl)
    · simp [mul_add]
  map_smul' c v := by
    apply (WithLp.equiv 2 (WithLp 2 (ℝ × ℝ) × ℝ)).injective
    apply Prod.ext
    · exact (WithLp.equiv 2 (ℝ × ℝ)).injective (Prod.ext rfl rfl)
    · change √2 * (c * v 2) = c * (√2 * v 2); ring
  continuous_toFun := by
    have h0 : Continuous fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0 :=
      PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0
    have h1 : Continuous fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1 :=
      PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1
    have h2 : Continuous fun v : EuclideanSpace ℝ (Fin 3) ↦ √2 * v 2 :=
      continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2)
    have hpair : Continuous fun v : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 (v 0, v 1) :=
      (WithLp.prod_continuous_toLp (p := 2) (α := ℝ) (β := ℝ)).comp (h0.prodMk h1)
    exact (WithLp.prod_continuous_toLp (p := 2) (α := WithLp 2 (ℝ × ℝ)) (β := ℝ)).comp
      (hpair.prodMk h2)
  continuous_invFun := by
    have hfst : Continuous fun w : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) ↦ w.fst :=
      WithLp.continuous_fst (p := 2) (α := WithLp 2 (ℝ × ℝ)) (β := ℝ)
    have hf1 : Continuous fun w : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) ↦ w.fst.fst :=
      (WithLp.continuous_fst (p := 2) (α := ℝ) (β := ℝ)).comp hfst
    have hf2 : Continuous fun w : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) ↦ w.fst.snd :=
      (WithLp.continuous_snd (p := 2) (α := ℝ) (β := ℝ)).comp hfst
    have hs : Continuous fun w : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) ↦ w.snd / √2 :=
      (WithLp.continuous_snd (p := 2) (α := WithLp 2 (ℝ × ℝ)) (β := ℝ)).div_const √2
    exact continuous_powTriple.comp (hf1.prodMk (hf2.prodMk hs))

/-- Evaluation formula for `ProperCone.powerConeHalfEquiv`. -/
@[simp, grind =] lemma powerConeHalfEquiv_apply (v : EuclideanSpace ℝ (Fin 3)) :
    powerConeHalfEquiv v = WithLp.toLp 2 (WithLp.toLp 2 (v 0, v 1), √2 * v 2) := rfl

/-- Evaluation formula for `ProperCone.powerConeHalfEquiv.symm`. -/
@[simp, grind =] lemma powerConeHalfEquiv_symm_apply
    (w : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)) :
    powerConeHalfEquiv.symm w = powTriple w.fst.fst w.fst.snd (w.snd / √2) := rfl

/-- `ProperCone.powerConeHalfEquiv` maps `v` into `ProperCone.rotatedSecondOrderCone ℝ` if and
only if `v ∈ powerCone (1 / 2)`. -/
theorem powerConeHalfEquiv_mem_rotatedSecondOrderCone_iff {v : EuclideanSpace ℝ (Fin 3)} :
    powerConeHalfEquiv v ∈ rotatedSecondOrderCone ℝ ↔
      v ∈ powerCone (1 / 2 : ℝ) (by norm_num) (by norm_num) := by
  rw [mem_rotatedSecondOrderCone_iff]
  conv_rhs => rw [eq_powTriple v, powTriple_mem_powerCone_half_iff]
  simp only [powerConeHalfEquiv_apply, WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs,
    sq_abs, mul_pow, Real.sq_sqrt zero_le_two]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor <;> intro h <;> linarith

/-- Coordinate rotated second-order cone bridge: `powTriple x y (z / √2) ∈ powerCone (1 / 2)` if
and only if `WithLp.toLp 2 (WithLp.toLp 2 (x, y), z) ∈ rotatedSecondOrderCone ℝ`. -/
theorem powTriple_div_sqrt_two_mem_powerCone_half_iff {x y z : ℝ} :
    powTriple x y (z / √2) ∈ powerCone (1 / 2 : ℝ) (by norm_num) (by norm_num) ↔
      WithLp.toLp 2 (WithLp.toLp 2 (x, y), z) ∈ rotatedSecondOrderCone ℝ := by
  rw [← powerConeHalfEquiv_mem_rotatedSecondOrderCone_iff]
  have hrt2 : (√2 : ℝ) ≠ 0 := by positivity
  have hmem : powerConeHalfEquiv (powTriple x y (z / √2)) =
      WithLp.toLp 2 (WithLp.toLp 2 (x, y), z) := by
    apply (WithLp.equiv 2 (WithLp 2 (ℝ × ℝ) × ℝ)).injective
    apply Prod.ext
    · exact (WithLp.equiv 2 (ℝ × ℝ)).injective (Prod.ext rfl rfl)
    · simp [mul_div_cancel₀ _ hrt2]
  rw [hmem]

/-- Homogeneous `p`-power cone membership characterization for `1 < p`:
`powTriple x y z ∈ powerCone (1 / p) ↔ 0 ≤ x ∧ 0 ≤ y ∧ |z| ^ p ≤ x * y ^ (p - 1)`. -/
theorem powTriple_mem_powerCone_inv_iff {p x y z : ℝ} (hp : 1 < p) :
    powTriple x y z ∈ powerCone (1 / p) (by positivity)
        (by rw [one_div]; exact inv_lt_one_of_one_lt₀ hp) ↔
      0 ≤ x ∧ 0 ≤ y ∧ |z| ^ p ≤ x * y ^ (p - 1) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hp₁ : 0 < p - 1 := sub_pos.mpr hp
  rw [powTriple_mem_powerCone_iff]
  refine and_congr_right fun hx ↦ and_congr_right fun hy ↦ ?_
  have hG : 0 ≤ x ^ (1 / p) * y ^ (1 - 1 / p) := by positivity
  rw [← Real.rpow_le_rpow_iff (abs_nonneg z) hG hp₀, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hx, ← Real.rpow_mul hy]
  have h1 : (1 / p) * p = 1 := one_div_mul_cancel hp₀.ne'
  have h2 : (1 - 1 / p) * p = p - 1 := by field_simp [hp₀.ne']
  rw [h1, h2, Real.rpow_one]

/-- `p`-power epigraph representation (`1 < p`): `|z| ^ p ≤ x` if and only if
`powTriple x 1 z ∈ powerCone (1 / p)`. -/
theorem rpow_abs_le_iff_powTriple_mem_powerCone {p x z : ℝ} (hp : 1 < p) :
    |z| ^ p ≤ x ↔
      powTriple x 1 z ∈ powerCone (1 / p) (by positivity)
        (by rw [one_div]; exact inv_lt_one_of_one_lt₀ hp) := by
  rw [powTriple_mem_powerCone_inv_iff hp, Real.one_rpow, mul_one]
  exact ⟨fun h ↦ ⟨(Real.rpow_nonneg (abs_nonneg z) p).trans h, zero_le_one, h⟩, fun h ↦ h.2.2⟩

/-- `α`-concave hypograph representation (`0 < α < 1`):
`0 ≤ x ∧ |z| ≤ x ^ α` if and only if `powTriple x 1 z ∈ powerCone α`. -/
theorem abs_le_rpow_iff_powTriple_mem_powerCone {α x z : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    0 ≤ x ∧ |z| ≤ x ^ α ↔ powTriple x 1 z ∈ powerCone α hα₀ hα₁ := by
  rw [powTriple_mem_powerCone_iff, Real.one_rpow, mul_one]
  exact ⟨fun ⟨hx, hz⟩ ↦ ⟨hx, zero_le_one, hz⟩, fun ⟨hx, _, hz⟩ ↦ ⟨hx, hz⟩⟩

end SelfDualityAndBridges

/-! ### Concrete asymmetric and symmetric benchmark witnesses -/

section PowerConeWitnesses

private lemma eight_rpow_one_third : (8 : ℝ) ^ ((1 / 3 : ℝ)) = 2 := by
  rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
  norm_num

/-- Boundary witness: `powTriple 8 1 2 ∈ powerCone (1 / 3)`. -/
theorem powTriple_eight_one_two_mem_powerCone_one_third :
    powTriple 8 1 2 ∈ powerCone (1 / 3 : ℝ) (by norm_num) (by norm_num) := by
  rw [powTriple_mem_powerCone_iff]
  norm_num [eight_rpow_one_third]

/-- Boundary non-interior witness: `powTriple 8 1 2 ∉ interior (powerCone (1 / 3))`. -/
theorem powTriple_eight_one_two_not_mem_interior_powerCone_one_third :
    powTriple 8 1 2 ∉ interior (powerCone (1 / 3 : ℝ) (by norm_num) (by norm_num) : Set _) := by
  rw [powTriple_mem_interior_powerCone_iff]
  norm_num [eight_rpow_one_third]

/-- Strict interior witness: `powTriple 8 1 1 ∈ interior (powerCone (1 / 3))`. -/
theorem powTriple_eight_one_one_mem_interior_powerCone_one_third :
    powTriple 8 1 1 ∈ interior (powerCone (1 / 3 : ℝ) (by norm_num) (by norm_num) : Set _) := by
  rw [powTriple_mem_interior_powerCone_iff]
  norm_num [eight_rpow_one_third]

/-- Exterior witness: `powTriple 8 1 3 ∉ powerCone (1 / 3)`. -/
theorem powTriple_eight_one_three_not_mem_powerCone_one_third :
    powTriple 8 1 3 ∉ powerCone (1 / 3 : ℝ) (by norm_num) (by norm_num) := by
  rw [powTriple_mem_powerCone_iff]
  norm_num [eight_rpow_one_third]

/-- Asymmetric dual-minus-primal witness: `powTriple (1 / 3) (2 / 3) 1 ∈ dualPowerCone (1 / 3)`. -/
theorem powTriple_one_third_two_third_one_mem_dualPowerCone_one_third :
    powTriple (1 / 3) (2 / 3) 1 ∈ dualPowerCone (1 / 3 : ℝ) (by norm_num) (by norm_num) := by
  rw [powTriple_mem_dualPowerCone_iff]
  norm_num

/-- Asymmetric dual-minus-primal witness: `powTriple (1 / 3) (2 / 3) 1 ∉ powerCone (1 / 3)`. -/
theorem powTriple_one_third_two_third_one_not_mem_powerCone_one_third :
    powTriple (1 / 3) (2 / 3) 1 ∉ powerCone (1 / 3 : ℝ) (by norm_num) (by norm_num) := by
  rw [powTriple_mem_powerCone_iff]
  rintro ⟨-, -, hle⟩
  have h1 : ((1 / 3 : ℝ) ^ (1 / 3 : ℝ)) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have h2 : ((2 / 3 : ℝ) ^ (1 - 1 / 3 : ℝ)) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hmul : (1 / 3 : ℝ) ^ (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ (1 - 1 / 3 : ℝ) < 1 := by
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) (1 / 3 : ℝ),
      Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) (1 - 1 / 3 : ℝ)]
  norm_num at hle
  linarith

/-- Cubic epigraph witness: `powTriple 8 1 (-2) ∈ powerCone (1 / 3)`, matching `|-2| ^ 3 ≤ 8`. -/
theorem powTriple_eight_one_neg_two_mem_powerCone_one_third :
    powTriple 8 1 (-2) ∈ powerCone (1 / 3 : ℝ) (by norm_num) (by norm_num) := by
  rw [← rpow_abs_le_iff_powTriple_mem_powerCone (by norm_num : (1 : ℝ) < 3)]
  norm_num

/-- Symmetric dual-minus-primal witness: `powTriple 1 1 2 ∈ dualPowerCone (1 / 2)`. -/
theorem powTriple_one_one_two_mem_dualPowerCone_half :
    powTriple 1 1 2 ∈ dualPowerCone (1 / 2 : ℝ) (by norm_num) (by norm_num) := by
  rw [powTriple_mem_dualPowerCone_half_iff]
  norm_num

/-- Symmetric dual-minus-primal witness: `powTriple 1 1 2 ∉ powerCone (1 / 2)`. -/
theorem powTriple_one_one_two_not_mem_powerCone_half :
    powTriple 1 1 2 ∉ powerCone (1 / 2 : ℝ) (by norm_num) (by norm_num) := by
  rw [powTriple_mem_powerCone_half_iff]
  norm_num

end PowerConeWitnesses

end ProperCone
