module

public import PaperLib.Optimization.Conic.SecondOrderCone

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Polar-to-Rectangular Conic Lifting and Principal-Branch Argument Recovery

This module develops the reusable conic-optimization infrastructure for Jabr's polar-to-rectangular
trigonometric lifting, rotated and Lorentz second-order cone reformulations, convexity via linear
preimages of `ProperCone.rotatedSecondOrderCone` and `ProperCone.secondOrderCone`, and
principal-branch phase angle recovery via `Complex.arg`:

1. **Polar-to-rectangular quadratic lifting**: `ProperCone.polarLiftDiag`,
   `ProperCone.polarLiftCos`, and `ProperCone.polarLiftSin` map polar magnitudes and phase angles
   `(v₁, v₂, θ₁, θ₂)` to diagonal squares `v ^ 2` and off-diagonal trigonometric bilinear terms
   `v₁ * v₂ * Real.cos (θ₁ - θ₂)` and `-(v₁ * v₂ * Real.sin (θ₁ - θ₂))`, satisfying the exact
   quadratic consistency identity `c ^ 2 + s ^ 2 = c₁ * c₂` and anti-symmetry/symmetry laws.
2. **Rotated and Lorentz second-order cone membership**: `ProperCone.polarLiftVec`,
   `ProperCone.polarLiftLinearMap`, `ProperCone.diskVec`, and `ProperCone.diskLinearMap` embed the
   hyperbolic quadratic inequality `0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c ^ 2 + s ^ 2 ≤ c₁ * c₂` into
   `ProperCone.rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ))` and the Euclidean disk inequality
   `0 ≤ r ∧ p ^ 2 + q ^ 2 ≤ r ^ 2` into `ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ))`, with an
   explicit Lorentz-cone reformulation via `ProperCone.rotatedSecondOrderEquiv`.
3. **Convexity from cone preimages**: convexity of the rotated quadratic cone, the epigraph
   quadratic disk, and fixed-radius Euclidean disks follows directly from `ProperCone.convex` via
   `Convex.linear_preimage` and affine/linear pullbacks.
4. **Principal-branch argument recovery**: encoding `(polarLiftCos, polarLiftSin)` as a complex
   number yields exact recovery of `θ₂ - θ₁ ∈ Set.Ioc (-Real.pi) Real.pi` via `Complex.arg` when
   `0 < v₁` and `0 < v₂`, and conversely recovers `(c, s)` from `(√c₁, √c₂)` and
   `θ₂ - θ₁ = Complex.arg ⟨c, s⟩` for all consistent points `0 ≤ c₁`, `0 ≤ c₂`,
   `c ^ 2 + s ^ 2 = c₁ * c₂` (including the zero boundary `c₁ * c₂ = 0`).
5. **Sharpness and non-vacuity witnesses**: explicit witnesses showing failure of angle recovery at
   zero magnitude (`v₁ = 0`), failure outside the principal branch `(-π, π]` (`θ₂ - θ₁ = 2 * π`),
   strict interior membership in the rotated SOC relaxation, and exterior refutation.

## Main declarations

- `ProperCone.polarLiftDiag`, `ProperCone.polarLiftCos`, `ProperCone.polarLiftSin`,
  `ProperCone.polarLiftVec`, `ProperCone.polarLiftLinearMap`, `ProperCone.diskVec`,
  `ProperCone.diskLinearMap`.
- `ProperCone.polarLiftCos_sq_add_polarLiftSin_sq`,
  `ProperCone.mem_rotatedSecondOrderCone_polarLiftVec_iff`,
  `ProperCone.polarLiftVec_mem_rotatedSecondOrderCone_of_polar`,
  `ProperCone.mem_secondOrderCone_diskVec_iff`,
  `ProperCone.mem_secondOrderCone_rotatedSecondOrderEquiv_polarLiftVec_iff`,
  `ProperCone.sq_add_sq_le_mul_iff_lorentz`.
- `ProperCone.convex_rotatedQuadraticCone`, `ProperCone.convex_quadraticDisk`,
  `ProperCone.convex_quadraticDisk_fixedRadius`.
- `ProperCone.polarLift_complex_eq`, `ProperCone.complex_arg_polarLift`,
  `ProperCone.polarLiftCos_sqrt_of_consistency`, `ProperCone.polarLiftSin_sqrt_of_consistency`.
- `ProperCone.complex_arg_polarLift_ne_of_zero_voltage`,
  `ProperCone.complex_arg_polarLift_ne_of_two_pi`,
  `ProperCone.polarLiftVec_mem_interior_rotatedSecondOrderCone_witness`,
  `ProperCone.polarLiftVec_not_mem_rotatedSecondOrderCone_witness`.

## References

* Sezen Ece Kayacık, Albert H. Schrotenboer, Evrim Ursavas, Iris F. A. Vis, *Towards Low-carbon
  Power Networks: Optimal Integration of Renewable Energy Sources and Hydrogen Storage*,
  arXiv:2207.11054 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProperCone

/-! ### Polar-to-rectangular lifting maps and linear cone embeddings -/

section Definitions

/-- Diagonal squared magnitude `v ^ 2` in the polar-to-rectangular Jabr lifting. -/
def polarLiftDiag (v : ℝ) : ℝ := v ^ 2

/-- Definitional function equality for `ProperCone.polarLiftDiag`. -/
lemma polarLiftDiag_def : polarLiftDiag = fun v : ℝ ↦ v ^ 2 := rfl

/-- Evaluation formula `polarLiftDiag v = v ^ 2`. -/
@[simp, grind =] lemma polarLiftDiag_apply (v : ℝ) : polarLiftDiag v = v ^ 2 := rfl

/-- The diagonal lifted variable `polarLiftDiag v` is always nonnegative. -/
theorem polarLiftDiag_nonneg (v : ℝ) : 0 ≤ polarLiftDiag v := sq_nonneg v

/-- The diagonal lifted variable `polarLiftDiag v` is strictly positive whenever `v ≠ 0`. -/
theorem polarLiftDiag_pos {v : ℝ} (hv : v ≠ 0) : 0 < polarLiftDiag v := sq_pos_of_ne_zero hv

/-- Off-diagonal cosine lifting variable `c = v₁ * v₂ * Real.cos (θ₁ - θ₂)` in the
polar-to-rectangular Jabr lifting. -/
noncomputable def polarLiftCos (v₁ v₂ θ₁ θ₂ : ℝ) : ℝ := v₁ * v₂ * Real.cos (θ₁ - θ₂)

/-- Definitional function equality for `ProperCone.polarLiftCos`. -/
lemma polarLiftCos_def :
    polarLiftCos = fun v₁ v₂ θ₁ θ₂ : ℝ ↦ v₁ * v₂ * Real.cos (θ₁ - θ₂) := rfl

/-- Evaluation formula `polarLiftCos v₁ v₂ θ₁ θ₂ = v₁ * v₂ * Real.cos (θ₁ - θ₂)`. -/
@[simp, grind =] lemma polarLiftCos_apply (v₁ v₂ θ₁ θ₂ : ℝ) :
    polarLiftCos v₁ v₂ θ₁ θ₂ = v₁ * v₂ * Real.cos (θ₁ - θ₂) := rfl

/-- Equivalent cosine form using the reversed phase difference `θ₂ - θ₁`. -/
theorem polarLiftCos_eq_cos_sub (v₁ v₂ θ₁ θ₂ : ℝ) :
    polarLiftCos v₁ v₂ θ₁ θ₂ = v₁ * v₂ * Real.cos (θ₂ - θ₁) := by
  rw [polarLiftCos_apply, ← Real.cos_neg (θ₁ - θ₂), neg_sub]

/-- Symmetry of `ProperCone.polarLiftCos` under swapping `(v₁, θ₁)` and `(v₂, θ₂)`. -/
theorem polarLiftCos_symm (v₁ v₂ θ₁ θ₂ : ℝ) :
    polarLiftCos v₁ v₂ θ₁ θ₂ = polarLiftCos v₂ v₁ θ₂ θ₁ := by
  rw [polarLiftCos_eq_cos_sub, polarLiftCos_apply, mul_comm v₁ v₂]

/-- On equal arguments, `polarLiftCos v v θ θ` agrees with `polarLiftDiag v`. -/
theorem polarLiftCos_self (v θ : ℝ) : polarLiftCos v v θ θ = polarLiftDiag v := by
  simp [sq]

/-- Off-diagonal sine lifting variable `s = -(v₁ * v₂ * Real.sin (θ₁ - θ₂))` following Jabr's
orientation convention `s = v₁ * v₂ * Real.sin (θ₂ - θ₁)`. -/
noncomputable def polarLiftSin (v₁ v₂ θ₁ θ₂ : ℝ) : ℝ := -(v₁ * v₂ * Real.sin (θ₁ - θ₂))

/-- Definitional function equality for `ProperCone.polarLiftSin`. -/
lemma polarLiftSin_def :
    polarLiftSin = fun v₁ v₂ θ₁ θ₂ : ℝ ↦ -(v₁ * v₂ * Real.sin (θ₁ - θ₂)) := rfl

/-- Evaluation formula `polarLiftSin v₁ v₂ θ₁ θ₂ = -(v₁ * v₂ * Real.sin (θ₁ - θ₂))`. -/
@[simp, grind =] lemma polarLiftSin_apply (v₁ v₂ θ₁ θ₂ : ℝ) :
    polarLiftSin v₁ v₂ θ₁ θ₂ = -(v₁ * v₂ * Real.sin (θ₁ - θ₂)) := rfl

/-- Equivalent sine form using the reversed phase difference `θ₂ - θ₁`:
`polarLiftSin v₁ v₂ θ₁ θ₂ = v₁ * v₂ * Real.sin (θ₂ - θ₁)`. -/
theorem polarLiftSin_eq_sin_sub (v₁ v₂ θ₁ θ₂ : ℝ) :
    polarLiftSin v₁ v₂ θ₁ θ₂ = v₁ * v₂ * Real.sin (θ₂ - θ₁) := by
  rw [polarLiftSin_apply, ← neg_sub θ₁ θ₂, Real.sin_neg, mul_neg]

/-- Antisymmetry of `ProperCone.polarLiftSin` under swapping `(v₁, θ₁)` and `(v₂, θ₂)`. -/
theorem polarLiftSin_antisymm (v₁ v₂ θ₁ θ₂ : ℝ) :
    polarLiftSin v₁ v₂ θ₁ θ₂ = -polarLiftSin v₂ v₁ θ₂ θ₁ := by
  rw [polarLiftSin_eq_sin_sub, polarLiftSin_apply, mul_comm v₁ v₂, neg_neg]

/-- On equal arguments, `polarLiftSin v v θ θ` vanishes. -/
theorem polarLiftSin_self (v θ : ℝ) : polarLiftSin v v θ θ = 0 := by
  simp

/-- Embedding of lifted coordinates `(c, s, c₁, c₂)` into the ambient `WithLp 2` space of
`ProperCone.rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ))`, scaling the first diagonal coordinate by
`1 / 2` so that `2 * (c₁ / 2) * c₂ = c₁ * c₂`. -/
noncomputable def polarLiftVec (c s c₁ c₂ : ℝ) :
    WithLp 2 (WithLp 2 (ℝ × ℝ) × WithLp 2 (ℝ × ℝ)) :=
  WithLp.toLp 2 (WithLp.toLp 2 (c₁ / 2, c₂), WithLp.toLp 2 (c, s))

/-- Definitional function equality for `ProperCone.polarLiftVec`. -/
lemma polarLiftVec_def :
    polarLiftVec = fun c s c₁ c₂ : ℝ ↦
      WithLp.toLp 2 (WithLp.toLp 2 (c₁ / 2, c₂), WithLp.toLp 2 (c, s)) := rfl

/-- First scalar coordinate of `ProperCone.polarLiftVec c s c₁ c₂`. -/
@[simp, grind =] lemma polarLiftVec_fst_fst (c s c₁ c₂ : ℝ) :
    (polarLiftVec c s c₁ c₂).fst.fst = c₁ / 2 := rfl

/-- Second scalar coordinate of `ProperCone.polarLiftVec c s c₁ c₂`. -/
@[simp, grind =] lemma polarLiftVec_fst_snd (c s c₁ c₂ : ℝ) :
    (polarLiftVec c s c₁ c₂).fst.snd = c₂ := rfl

/-- First spatial coordinate of `ProperCone.polarLiftVec c s c₁ c₂`. -/
@[simp, grind =] lemma polarLiftVec_snd_fst (c s c₁ c₂ : ℝ) :
    (polarLiftVec c s c₁ c₂).snd.fst = c := rfl

/-- Second spatial coordinate of `ProperCone.polarLiftVec c s c₁ c₂`. -/
@[simp, grind =] lemma polarLiftVec_snd_snd (c s c₁ c₂ : ℝ) :
    (polarLiftVec c s c₁ c₂).snd.snd = s := rfl

/-- Real linear map sending `(c, s, c₁, c₂)` to `ProperCone.polarLiftVec c s c₁ c₂`. -/
noncomputable def polarLiftLinearMap :
    (ℝ × ℝ × ℝ × ℝ) →ₗ[ℝ] WithLp 2 (WithLp 2 (ℝ × ℝ) × WithLp 2 (ℝ × ℝ)) where
  toFun x := polarLiftVec x.1 x.2.1 x.2.2.1 x.2.2.2
  map_add' x y := by
    apply (WithLp.equiv 2 _).injective
    refine Prod.ext ((WithLp.equiv 2 _).injective (Prod.ext ?_ rfl))
      ((WithLp.equiv 2 _).injective (Prod.ext rfl rfl))
    change (x.2.2.1 + y.2.2.1) / 2 = x.2.2.1 / 2 + y.2.2.1 / 2
    ring
  map_smul' a x := by
    apply (WithLp.equiv 2 _).injective
    refine Prod.ext ((WithLp.equiv 2 _).injective (Prod.ext ?_ rfl))
      ((WithLp.equiv 2 _).injective (Prod.ext rfl rfl))
    change (a * x.2.2.1) / 2 = a * (x.2.2.1 / 2)
    ring

/-- Definitional equality for `ProperCone.polarLiftLinearMap`. -/
lemma polarLiftLinearMap_def :
    (polarLiftLinearMap : (ℝ × ℝ × ℝ × ℝ) → WithLp 2 (WithLp 2 (ℝ × ℝ) × WithLp 2 (ℝ × ℝ))) =
      fun x ↦ polarLiftVec x.1 x.2.1 x.2.2.1 x.2.2.2 := rfl

/-- Evaluation formula for `ProperCone.polarLiftLinearMap`. -/
@[simp, grind =] lemma polarLiftLinearMap_apply (x : ℝ × ℝ × ℝ × ℝ) :
    polarLiftLinearMap x = polarLiftVec x.1 x.2.1 x.2.2.1 x.2.2.2 := rfl

/-- Embedding of `(p, q, r)` into `WithLp 2 (ℝ × WithLp 2 (ℝ × ℝ))` placing the radius `r` in the
Lorentz scalar coordinate and `(p, q)` in the planar spatial coordinate. -/
def diskVec (p q r : ℝ) : WithLp 2 (ℝ × WithLp 2 (ℝ × ℝ)) :=
  WithLp.toLp 2 (r, WithLp.toLp 2 (p, q))

/-- Definitional function equality for `ProperCone.diskVec`. -/
lemma diskVec_def :
    diskVec = fun p q r : ℝ ↦ WithLp.toLp 2 (r, WithLp.toLp 2 (p, q)) := rfl

/-- Scalar radius coordinate of `ProperCone.diskVec p q r`. -/
@[simp, grind =] lemma diskVec_fst (p q r : ℝ) : (diskVec p q r).fst = r := rfl

/-- First spatial coordinate of `ProperCone.diskVec p q r`. -/
@[simp, grind =] lemma diskVec_snd_fst (p q r : ℝ) : (diskVec p q r).snd.fst = p := rfl

/-- Second spatial coordinate of `ProperCone.diskVec p q r`. -/
@[simp, grind =] lemma diskVec_snd_snd (p q r : ℝ) : (diskVec p q r).snd.snd = q := rfl

/-- Real linear map sending `(p, q, r)` to `ProperCone.diskVec p q r`. -/
def diskLinearMap : (ℝ × ℝ × ℝ) →ₗ[ℝ] WithLp 2 (ℝ × WithLp 2 (ℝ × ℝ)) where
  toFun x := diskVec x.1 x.2.1 x.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional equality for `ProperCone.diskLinearMap`. -/
lemma diskLinearMap_def :
    (diskLinearMap : (ℝ × ℝ × ℝ) → WithLp 2 (ℝ × WithLp 2 (ℝ × ℝ))) =
      fun x ↦ diskVec x.1 x.2.1 x.2.2 := rfl

/-- Evaluation formula for `ProperCone.diskLinearMap`. -/
@[simp, grind =] lemma diskLinearMap_apply (x : ℝ × ℝ × ℝ) :
    diskLinearMap x = diskVec x.1 x.2.1 x.2.2 := rfl

end Definitions

/-! ### Exact quadratic consistency and rotated / Lorentz SOC membership -/

section ConeMembership

private lemma norm_sq_toLp_pair (a b : ℝ) :
    ‖WithLp.toLp 2 (a, b)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

/-- **Exact Jabr quadratic consistency identity**: the off-diagonal lifted coordinates satisfy
`c ^ 2 + s ^ 2 = c₁ * c₂` identically for all real magnitudes and phase angles. -/
theorem polarLiftCos_sq_add_polarLiftSin_sq (v₁ v₂ θ₁ θ₂ : ℝ) :
    (polarLiftCos v₁ v₂ θ₁ θ₂) ^ 2 + (polarLiftSin v₁ v₂ θ₁ θ₂) ^ 2 =
      polarLiftDiag v₁ * polarLiftDiag v₂ := by
  simp only [polarLiftCos_apply, polarLiftSin_apply, polarLiftDiag_apply, neg_sq]
  have htrig : Real.cos (θ₁ - θ₂) ^ 2 + Real.sin (θ₁ - θ₂) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (θ₁ - θ₂)
  calc
    (v₁ * v₂ * Real.cos (θ₁ - θ₂)) ^ 2 + (v₁ * v₂ * Real.sin (θ₁ - θ₂)) ^ 2
        = v₁ ^ 2 * v₂ ^ 2 * (Real.cos (θ₁ - θ₂) ^ 2 + Real.sin (θ₁ - θ₂) ^ 2) := by ring
    _ = v₁ ^ 2 * v₂ ^ 2 := by rw [htrig, mul_one]

/-- Membership of `ProperCone.polarLiftVec c s c₁ c₂` in
`ProperCone.rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ))` is equivalent to the hyperbolic quadratic
system `0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c ^ 2 + s ^ 2 ≤ c₁ * c₂`. -/
@[simp high, grind =] theorem mem_rotatedSecondOrderCone_polarLiftVec_iff (c s c₁ c₂ : ℝ) :
    polarLiftVec c s c₁ c₂ ∈ rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ)) ↔
      0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c ^ 2 + s ^ 2 ≤ c₁ * c₂ := by
  rw [mem_rotatedSecondOrderCone_iff]
  have hnorm : ‖(polarLiftVec c s c₁ c₂).snd‖ ^ 2 = c ^ 2 + s ^ 2 := norm_sq_toLp_pair c s
  have hprod : 2 * (polarLiftVec c s c₁ c₂).fst.fst * (polarLiftVec c s c₁ c₂).fst.snd =
      c₁ * c₂ := by
    simp only [polarLiftVec_fst_fst, polarLiftVec_fst_snd]
    ring
  rw [hnorm, hprod, polarLiftVec_fst_fst, polarLiftVec_fst_snd]
  constructor
  · rintro ⟨hc₁, hc₂, hquad⟩
    exact ⟨by linarith, hc₂, hquad⟩
  · rintro ⟨hc₁, hc₂, hquad⟩
    exact ⟨by linarith, hc₂, hquad⟩

/-- Strict interior membership of `ProperCone.polarLiftVec c s c₁ c₂` in
`ProperCone.rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ))` is equivalent to
`0 < c₁ ∧ 0 < c₂ ∧ c ^ 2 + s ^ 2 < c₁ * c₂`. -/
theorem mem_interior_rotatedSecondOrderCone_polarLiftVec_iff (c s c₁ c₂ : ℝ) :
    polarLiftVec c s c₁ c₂ ∈
        interior (rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ)) :
          Set (WithLp 2 (WithLp 2 (ℝ × ℝ) × WithLp 2 (ℝ × ℝ)))) ↔
      0 < c₁ ∧ 0 < c₂ ∧ c ^ 2 + s ^ 2 < c₁ * c₂ := by
  rw [mem_interior_rotatedSecondOrderCone_iff]
  have hnorm : ‖(polarLiftVec c s c₁ c₂).snd‖ ^ 2 = c ^ 2 + s ^ 2 := norm_sq_toLp_pair c s
  have hprod : 2 * (polarLiftVec c s c₁ c₂).fst.fst * (polarLiftVec c s c₁ c₂).fst.snd =
      c₁ * c₂ := by
    simp only [polarLiftVec_fst_fst, polarLiftVec_fst_snd]
    ring
  rw [hnorm, hprod, polarLiftVec_fst_fst, polarLiftVec_fst_snd]
  constructor
  · rintro ⟨hc₁, hc₂, hquad⟩
    exact ⟨by linarith, hc₂, hquad⟩
  · rintro ⟨hc₁, hc₂, hquad⟩
    exact ⟨by linarith, hc₂, hquad⟩

/-- Every exact polar-lifted tuple `(polarLiftCos, polarLiftSin, polarLiftDiag, polarLiftDiag)`
belongs to `ProperCone.rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ))`. -/
theorem polarLiftVec_mem_rotatedSecondOrderCone_of_polar (v₁ v₂ θ₁ θ₂ : ℝ) :
    polarLiftVec (polarLiftCos v₁ v₂ θ₁ θ₂) (polarLiftSin v₁ v₂ θ₁ θ₂)
        (polarLiftDiag v₁) (polarLiftDiag v₂) ∈
      rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ)) := by
  rw [mem_rotatedSecondOrderCone_polarLiftVec_iff]
  exact ⟨polarLiftDiag_nonneg v₁, polarLiftDiag_nonneg v₂,
    (polarLiftCos_sq_add_polarLiftSin_sq v₁ v₂ θ₁ θ₂).le⟩

/-- Membership of `ProperCone.diskVec p q r` in `ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ))` is
equivalent to `0 ≤ r ∧ p ^ 2 + q ^ 2 ≤ r ^ 2`. -/
@[simp high, grind =] theorem mem_secondOrderCone_diskVec_iff (p q r : ℝ) :
    diskVec p q r ∈ secondOrderCone (WithLp 2 (ℝ × ℝ)) ↔ 0 ≤ r ∧ p ^ 2 + q ^ 2 ≤ r ^ 2 := by
  rw [mem_secondOrderCone_iff, diskVec_fst]
  have hnorm : ‖(diskVec p q r).snd‖ ^ 2 = p ^ 2 + q ^ 2 := norm_sq_toLp_pair p q
  constructor
  · intro h
    have hr : 0 ≤ r := (norm_nonneg _).trans h
    have hsq : ‖(diskVec p q r).snd‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    exact ⟨hr, hnorm ▸ hsq⟩
  · rintro ⟨hr, hsq⟩
    exact (sq_le_sq₀ (norm_nonneg _) hr).mp (hnorm.symm ▸ hsq)

/-- Strict interior membership of `ProperCone.diskVec p q r` in
`ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ))` is equivalent to `0 < r ∧ p ^ 2 + q ^ 2 < r ^ 2`. -/
theorem mem_interior_secondOrderCone_diskVec_iff (p q r : ℝ) :
    diskVec p q r ∈
        interior (secondOrderCone (WithLp 2 (ℝ × ℝ)) :
          Set (WithLp 2 (ℝ × WithLp 2 (ℝ × ℝ)))) ↔
      0 < r ∧ p ^ 2 + q ^ 2 < r ^ 2 := by
  rw [mem_interior_secondOrderCone_iff, diskVec_fst]
  have hnorm : ‖(diskVec p q r).snd‖ ^ 2 = p ^ 2 + q ^ 2 := norm_sq_toLp_pair p q
  constructor
  · intro h
    have hr : 0 < r := (norm_nonneg _).trans_lt h
    have hsq : ‖(diskVec p q r).snd‖ ^ 2 < r ^ 2 :=
      pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
    exact ⟨hr, hnorm ▸ hsq⟩
  · rintro ⟨hr, hsq⟩
    exact (sq_lt_sq₀ (norm_nonneg _) hr.le).mp (hnorm.symm ▸ hsq)

/-- Lorentz second-order cone membership of `rotatedSecondOrderEquiv _ (polarLiftVec c s c₁ c₂)` is
equivalent to the hyperbolic quadratic inequality `0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c ^ 2 + s ^ 2 ≤ c₁ * c₂`. -/
theorem mem_secondOrderCone_rotatedSecondOrderEquiv_polarLiftVec_iff (c s c₁ c₂ : ℝ) :
    rotatedSecondOrderEquiv (WithLp 2 (ℝ × ℝ)) (polarLiftVec c s c₁ c₂) ∈
        secondOrderCone (WithLp 2 (ℝ × WithLp 2 (ℝ × ℝ))) ↔
      0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c ^ 2 + s ^ 2 ≤ c₁ * c₂ := by
  rw [rotatedSecondOrderEquiv_mem_secondOrderCone_iff,
    mem_rotatedSecondOrderCone_polarLiftVec_iff]

/-- **Standard SOCP Lorentz reformulation of the rotated quadratic inequality**:
`0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c ^ 2 + s ^ 2 ≤ c₁ * c₂` holds if and only if
`‖(c₁ - c₂, (2 * c, 2 * s))‖₂ ≤ c₁ + c₂`, proved via `ProperCone.rotatedSecondOrderEquiv` and a
uniform `2 * √2` scaling of the diagonal coordinates `(c₁ / 2, c₂)`. -/
theorem sq_add_sq_le_mul_iff_lorentz (c s c₁ c₂ : ℝ) :
    0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c ^ 2 + s ^ 2 ≤ c₁ * c₂ ↔
      ‖WithLp.toLp 2 (c₁ - c₂, WithLp.toLp 2 (2 * c, 2 * s))‖ ≤ c₁ + c₂ := by
  have hrot :
      (0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c ^ 2 + s ^ 2 ≤ c₁ * c₂) ↔
        rotatedSecondOrderEquiv (WithLp 2 (ℝ × ℝ)) (polarLiftVec (√2 * c) (√2 * s) (2 * c₁) c₂) ∈
          secondOrderCone (WithLp 2 (ℝ × WithLp 2 (ℝ × ℝ))) := by
    rw [mem_secondOrderCone_rotatedSecondOrderEquiv_polarLiftVec_iff]
    have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hlhs : (√2 * c) ^ 2 + (√2 * s) ^ 2 = 2 * (c ^ 2 + s ^ 2) := by
      rw [mul_pow, mul_pow, hsq2]; ring
    rw [hlhs]
    constructor
    · rintro ⟨hc₁, hc₂, hquad⟩
      exact ⟨by linarith, hc₂, by linarith⟩
    · rintro ⟨hc₁, hc₂, hquad⟩
      exact ⟨by linarith, hc₂, by linarith⟩
  rw [hrot, mem_secondOrderCone_iff]
  set z := polarLiftVec (√2 * c) (√2 * s) (2 * c₁) c₂
  have hrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hfst : (rotatedSecondOrderEquiv (WithLp 2 (ℝ × ℝ)) z).fst = (c₁ + c₂) / √2 := by
    simp only [z, rotatedSecondOrderEquiv_fst, polarLiftVec_fst_fst, polarLiftVec_fst_snd]
    ring
  have hsnd_norm :
      ‖(rotatedSecondOrderEquiv (WithLp 2 (ℝ × ℝ)) z).snd‖ =
        ‖WithLp.toLp 2 (c₁ - c₂, WithLp.toLp 2 (2 * c, 2 * s))‖ / √2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (div_nonneg (norm_nonneg _) hrt2.le), div_pow,
      Real.sq_sqrt zero_le_two]
    have hsub : (rotatedSecondOrderEquiv (WithLp 2 (ℝ × ℝ)) z).snd.fst = (c₁ - c₂) / √2 := by
      simp only [z, rotatedSecondOrderEquiv_snd_fst, polarLiftVec_fst_fst, polarLiftVec_fst_snd]
      ring
    have hpair1 : ‖(rotatedSecondOrderEquiv (WithLp 2 (ℝ × ℝ)) z).snd.snd‖ ^ 2 =
        2 * c ^ 2 + 2 * s ^ 2 := by
      rw [rotatedSecondOrderEquiv_snd_snd]
      change ‖WithLp.toLp 2 (√2 * c, √2 * s)‖ ^ 2 = 2 * c ^ 2 + 2 * s ^ 2
      rw [norm_sq_toLp_pair, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
    have hpair2 : ‖WithLp.toLp 2 (2 * c, 2 * s)‖ ^ 2 = 4 * c ^ 2 + 4 * s ^ 2 := by
      rw [norm_sq_toLp_pair]; ring
    have hlhs_sq :
        ‖(rotatedSecondOrderEquiv (WithLp 2 (ℝ × ℝ)) z).snd‖ ^ 2 =
          ((c₁ - c₂) ^ 2 + 4 * c ^ 2 + 4 * s ^ 2) / 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, hsub, hpair1]
      simp only [Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt zero_le_two]
      ring
    have hrhs_sq :
        ‖WithLp.toLp 2 (c₁ - c₂, WithLp.toLp 2 (2 * c, 2 * s))‖ ^ 2 =
          (c₁ - c₂) ^ 2 + 4 * c ^ 2 + 4 * s ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, hpair2, Real.norm_eq_abs, sq_abs]
      ring
    rw [hlhs_sq, hrhs_sq]
  rw [hfst, hsnd_norm, div_le_div_iff_of_pos_right hrt2]

end ConeMembership

/-! ### Convexity and closedness via linear preimages of proper cones -/

section Convexity

/-- **Convexity of the rotated quadratic cone**: the set
`{(c, s, c₁, c₂) : 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c ^ 2 + s ^ 2 ≤ c₁ * c₂}` is convex in `ℝ × ℝ × ℝ × ℝ`,
obtained directly as the linear preimage of `ProperCone.rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ))`
under `ProperCone.polarLiftLinearMap`. -/
theorem convex_rotatedQuadraticCone :
    Convex ℝ {x : ℝ × ℝ × ℝ × ℝ |
      0 ≤ x.2.2.1 ∧ 0 ≤ x.2.2.2 ∧ x.1 ^ 2 + x.2.1 ^ 2 ≤ x.2.2.1 * x.2.2.2} := by
  have hpre :
      {x : ℝ × ℝ × ℝ × ℝ |
          0 ≤ x.2.2.1 ∧ 0 ≤ x.2.2.2 ∧ x.1 ^ 2 + x.2.1 ^ 2 ≤ x.2.2.1 * x.2.2.2} =
        polarLiftLinearMap ⁻¹'
          (rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ)) :
            Set (WithLp 2 (WithLp 2 (ℝ × ℝ) × WithLp 2 (ℝ × ℝ)))) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, polarLiftLinearMap_apply,
      mem_rotatedSecondOrderCone_polarLiftVec_iff]
  rw [hpre]
  exact (rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ))).convex.linear_preimage polarLiftLinearMap

/-- Closedness of the rotated quadratic cone `{(c, s, c₁, c₂) | 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c² + s² ≤ c₁ c₂}`
in `ℝ × ℝ × ℝ × ℝ`. -/
theorem isClosed_rotatedQuadraticCone :
    IsClosed {x : ℝ × ℝ × ℝ × ℝ |
      0 ≤ x.2.2.1 ∧ 0 ≤ x.2.2.2 ∧ x.1 ^ 2 + x.2.1 ^ 2 ≤ x.2.2.1 * x.2.2.2} := by
  have hset :
      {x : ℝ × ℝ × ℝ × ℝ |
          0 ≤ x.2.2.1 ∧ 0 ≤ x.2.2.2 ∧ x.1 ^ 2 + x.2.1 ^ 2 ≤ x.2.2.1 * x.2.2.2} =
        ({x : ℝ × ℝ × ℝ × ℝ | 0 ≤ x.2.2.1} ∩ {x : ℝ × ℝ × ℝ × ℝ | 0 ≤ x.2.2.2}) ∩
          {x : ℝ × ℝ × ℝ × ℝ | x.1 ^ 2 + x.2.1 ^ 2 ≤ x.2.2.1 * x.2.2.2} := by
    ext x; simp [and_assoc]
  rw [hset]
  exact ((isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_le continuous_const (by fun_prop))).inter
    (isClosed_le (by fun_prop) (by fun_prop))

/-- **Convexity of the quadratic disk cone**: the set
`{(p, q, r) : 0 ≤ r ∧ p ^ 2 + q ^ 2 ≤ r ^ 2}` is convex in `ℝ × ℝ × ℝ`, obtained directly as the
linear preimage of `ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ))` under
`ProperCone.diskLinearMap`. -/
theorem convex_quadraticDisk :
    Convex ℝ {x : ℝ × ℝ × ℝ | 0 ≤ x.2.2 ∧ x.1 ^ 2 + x.2.1 ^ 2 ≤ x.2.2 ^ 2} := by
  have hpre :
      {x : ℝ × ℝ × ℝ | 0 ≤ x.2.2 ∧ x.1 ^ 2 + x.2.1 ^ 2 ≤ x.2.2 ^ 2} =
        diskLinearMap ⁻¹'
          (secondOrderCone (WithLp 2 (ℝ × ℝ)) : Set (WithLp 2 (ℝ × WithLp 2 (ℝ × ℝ)))) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, diskLinearMap_apply,
      mem_secondOrderCone_diskVec_iff]
  rw [hpre]
  exact (secondOrderCone (WithLp 2 (ℝ × ℝ))).convex.linear_preimage diskLinearMap

/-- Closedness of the quadratic disk cone `{(p, q, r) | 0 ≤ r ∧ p² + q² ≤ r²}` in `ℝ × ℝ × ℝ`. -/
theorem isClosed_quadraticDisk :
    IsClosed {x : ℝ × ℝ × ℝ | 0 ≤ x.2.2 ∧ x.1 ^ 2 + x.2.1 ^ 2 ≤ x.2.2 ^ 2} := by
  have hset :
      {x : ℝ × ℝ × ℝ | 0 ≤ x.2.2 ∧ x.1 ^ 2 + x.2.1 ^ 2 ≤ x.2.2 ^ 2} =
        {x : ℝ × ℝ × ℝ | 0 ≤ x.2.2} ∩
          {x : ℝ × ℝ × ℝ | x.1 ^ 2 + x.2.1 ^ 2 ≤ x.2.2 ^ 2} := by
    ext x; simp
  rw [hset]
  exact (isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_le (by fun_prop) (by fun_prop))

/-- **Convexity of a fixed-radius quadratic disk**: for any `r ≥ 0`, the Euclidean disk
`{(p, q) : p ^ 2 + q ^ 2 ≤ r ^ 2}` is convex in `ℝ × ℝ`, obtained as a horizontal slice of
`ProperCone.convex_quadraticDisk`. -/
theorem convex_quadraticDisk_fixedRadius {r : ℝ} (hr : 0 ≤ r) :
    Convex ℝ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ r ^ 2} := by
  intro x hx y hy a b ha hb hab
  have hmem := convex_quadraticDisk (x := (x.1, x.2, r)) ⟨hr, hx⟩ (y := (y.1, y.2, r)) ⟨hr, hy⟩
    ha hb hab
  have hr_comb : a * r + b * r = r := by
    calc
      a * r + b * r = (a + b) * r := (add_mul a b r).symm
      _ = r := by rw [hab, one_mul]
  simpa only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hr_comb] using hmem.2

/-- Closedness of the fixed-radius Euclidean disk `{(p, q) | p² + q² ≤ r²}` in `ℝ × ℝ`. -/
theorem isClosed_quadraticDisk_fixedRadius (r : ℝ) :
    IsClosed {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ r ^ 2} :=
  isClosed_le (by fun_prop) continuous_const

end Convexity

/-! ### Principal-branch argument recovery via `Complex.arg` -/

section ArgumentRecovery

/-- Complex polar representation of the Jabr lifted pair `(polarLiftCos, polarLiftSin)`:
`⟨polarLiftCos v₁ v₂ θ₁ θ₂, polarLiftSin v₁ v₂ θ₁ θ₂⟩` equals
`↑(v₁ * v₂) * (Real.cos (θ₂ - θ₁) + Real.sin (θ₂ - θ₁) * Complex.I)`. -/
theorem polarLift_complex_eq (v₁ v₂ θ₁ θ₂ : ℝ) :
    (⟨polarLiftCos v₁ v₂ θ₁ θ₂, polarLiftSin v₁ v₂ θ₁ θ₂⟩ : ℂ) =
      ↑(v₁ * v₂) * (Real.cos (θ₂ - θ₁) + Real.sin (θ₂ - θ₁) * Complex.I) := by
  apply Complex.ext
  · simp only [polarLiftCos_eq_cos_sub, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, sub_self,
      add_zero]
  · simp only [polarLiftSin_eq_sin_sub, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add]

/-- Euclidean norm of the complex polar-lifted number equals `|v₁ * v₂|`. -/
theorem norm_polarLift_complex (v₁ v₂ θ₁ θ₂ : ℝ) :
    ‖(⟨polarLiftCos v₁ v₂ θ₁ θ₂, polarLiftSin v₁ v₂ θ₁ θ₂⟩ : ℂ)‖ = |v₁ * v₂| := by
  rw [polarLift_complex_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hunit : ‖((Real.cos (θ₂ - θ₁) : ℂ) + (Real.sin (θ₂ - θ₁) : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.ofReal_cos, Complex.ofReal_sin, Complex.norm_cos_add_sin_mul_I]
  rw [hunit, mul_one]

/-- **Principal-branch angle recovery**: for strictly positive magnitudes `0 < v₁`, `0 < v₂` and
phase difference `θ₂ - θ₁ ∈ (-π, π]`, the principal argument `Complex.arg` of the complex lifted
pair `⟨polarLiftCos v₁ v₂ θ₁ θ₂, polarLiftSin v₁ v₂ θ₁ θ₂⟩` recovers `θ₂ - θ₁` exactly. -/
theorem complex_arg_polarLift {v₁ v₂ θ₁ θ₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hθ : θ₂ - θ₁ ∈ Set.Ioc (-Real.pi) Real.pi) :
    Complex.arg ⟨polarLiftCos v₁ v₂ θ₁ θ₂, polarLiftSin v₁ v₂ θ₁ θ₂⟩ = θ₂ - θ₁ := by
  rw [polarLift_complex_eq, Complex.ofReal_cos, Complex.ofReal_sin]
  exact Complex.arg_mul_cos_add_sin_mul_I (mul_pos hv₁ hv₂) hθ

private lemma norm_mk_eq_sqrt_mul_of_consistency {c s c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hcons : c ^ 2 + s ^ 2 = c₁ * c₂) :
    ‖(⟨c, s⟩ : ℂ)‖ = √c₁ * √c₂ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg c₁) (Real.sqrt_nonneg c₂)),
    Complex.sq_norm, Complex.normSq_mk, ← sq, ← sq, mul_pow, Real.sq_sqrt hc₁, Real.sq_sqrt hc₂,
    hcons]

/-- **Cosine reconstruction from square-root magnitudes and principal argument**: whenever
`0 ≤ c₁`, `0 ≤ c₂`, `c ^ 2 + s ^ 2 = c₁ * c₂`, and `θ₂ - θ₁ = Complex.arg ⟨c, s⟩`, the cosine
lifting at `(√c₁, √c₂, θ₁, θ₂)` recovers `c` exactly (including on the zero boundary
`c₁ * c₂ = 0`). -/
theorem polarLiftCos_sqrt_of_consistency {c s c₁ c₂ θ₁ θ₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hcons : c ^ 2 + s ^ 2 = c₁ * c₂)
    (hθ : θ₂ - θ₁ = Complex.arg ⟨c, s⟩) :
    polarLiftCos (√c₁) (√c₂) θ₁ θ₂ = c := by
  rw [polarLiftCos_eq_cos_sub, hθ, ← norm_mk_eq_sqrt_mul_of_consistency hc₁ hc₂ hcons]
  exact Complex.norm_mul_cos_arg ⟨c, s⟩

/-- **Sine reconstruction from square-root magnitudes and principal argument**: whenever
`0 ≤ c₁`, `0 ≤ c₂`, `c ^ 2 + s ^ 2 = c₁ * c₂`, and `θ₂ - θ₁ = Complex.arg ⟨c, s⟩`, the sine
lifting at `(√c₁, √c₂, θ₁, θ₂)` recovers `s` exactly (including on the zero boundary
`c₁ * c₂ = 0`). -/
theorem polarLiftSin_sqrt_of_consistency {c s c₁ c₂ θ₁ θ₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hcons : c ^ 2 + s ^ 2 = c₁ * c₂)
    (hθ : θ₂ - θ₁ = Complex.arg ⟨c, s⟩) :
    polarLiftSin (√c₁) (√c₂) θ₁ θ₂ = s := by
  rw [polarLiftSin_eq_sin_sub, hθ, ← norm_mk_eq_sqrt_mul_of_consistency hc₁ hc₂ hcons]
  exact Complex.norm_mul_sin_arg ⟨c, s⟩

/-- Bundled complex reconstruction of `(c, s)` from `(√c₁, √c₂)` and `θ₂ - θ₁ = Complex.arg ⟨c, s⟩`
under `0 ≤ c₁`, `0 ≤ c₂`, and `c ^ 2 + s ^ 2 = c₁ * c₂`. -/
theorem polarLift_complex_sqrt_of_consistency {c s c₁ c₂ θ₁ θ₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hcons : c ^ 2 + s ^ 2 = c₁ * c₂)
    (hθ : θ₂ - θ₁ = Complex.arg ⟨c, s⟩) :
    (⟨polarLiftCos (√c₁) (√c₂) θ₁ θ₂, polarLiftSin (√c₁) (√c₂) θ₁ θ₂⟩ : ℂ) = ⟨c, s⟩ :=
  Complex.ext (polarLiftCos_sqrt_of_consistency hc₁ hc₂ hcons hθ)
    (polarLiftSin_sqrt_of_consistency hc₁ hc₂ hcons hθ)

end ArgumentRecovery

/-! ### Sharpness counterexamples and non-vacuity witnesses -/

section Witnesses

/-- **Sharpness at zero voltage magnitude**: when `v₁ = 0`, `v₂ = 1`, `θ₁ = 0`, and `θ₂ = 1`, the
phase difference `θ₂ - θ₁ = 1` lies in `(-π, π]` yet `Complex.arg` returns `0 ≠ 1`, showing that
positivity `0 < v₁` cannot be dropped from `ProperCone.complex_arg_polarLift`. -/
theorem complex_arg_polarLift_ne_of_zero_voltage :
    (1 : ℝ) - 0 ∈ Set.Ioc (-Real.pi) Real.pi ∧
      Complex.arg ⟨polarLiftCos 0 1 0 1, polarLiftSin 0 1 0 1⟩ ≠ (1 : ℝ) - 0 := by
  refine ⟨⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩, ?_⟩
  have hzero : (⟨polarLiftCos 0 1 0 1, polarLiftSin 0 1 0 1⟩ : ℂ) = 0 := by
    apply Complex.ext <;> simp
  rw [hzero, Complex.arg_zero]
  norm_num

/-- **Sharpness of the principal-branch interval**: when `v₁ = 1`, `v₂ = 1`, `θ₁ = 0`, and
`θ₂ = 2 * π`, both magnitudes are strictly positive yet `θ₂ - θ₁ = 2 * π ∉ (-π, π]` and
`Complex.arg` returns `0 ≠ 2 * π`, showing that `θ₂ - θ₁ ∈ Set.Ioc (-Real.pi) Real.pi` cannot be
dropped from `ProperCone.complex_arg_polarLift`. -/
theorem complex_arg_polarLift_ne_of_two_pi :
    (2 * Real.pi - 0) ∉ Set.Ioc (-Real.pi) Real.pi ∧
      Complex.arg ⟨polarLiftCos 1 1 0 (2 * Real.pi), polarLiftSin 1 1 0 (2 * Real.pi)⟩ ≠
        2 * Real.pi - 0 := by
  refine ⟨fun h ↦ by linarith [h.2, Real.pi_pos], ?_⟩
  have hone : (⟨polarLiftCos 1 1 0 (2 * Real.pi), polarLiftSin 1 1 0 (2 * Real.pi)⟩ : ℂ) = 1 := by
    apply Complex.ext
    · change polarLiftCos 1 1 0 (2 * Real.pi) = 1
      rw [polarLiftCos_eq_cos_sub]
      simp
    · change polarLiftSin 1 1 0 (2 * Real.pi) = 0
      rw [polarLiftSin_eq_sin_sub]
      simp
  rw [hone, Complex.arg_one]
  linarith [Real.pi_pos]

/-- **Strict interior witness for the rotated SOC relaxation**: `(c, s, c₁, c₂) = (0, 0, 1, 1)`
lies strictly in the interior of `ProperCone.rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ))` (and
therefore strictly relaxes the exact consistency manifold `c ^ 2 + s ^ 2 = c₁ * c₂`). -/
theorem polarLiftVec_mem_interior_rotatedSecondOrderCone_witness :
    polarLiftVec 0 0 1 1 ∈
      interior (rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ)) :
        Set (WithLp 2 (WithLp 2 (ℝ × ℝ) × WithLp 2 (ℝ × ℝ)))) := by
  rw [mem_interior_rotatedSecondOrderCone_polarLiftVec_iff]
  norm_num

/-- **Exterior witness for the rotated SOC cone**: `(c, s, c₁, c₂) = (1, 1, 1, 1)` satisfies
`c ^ 2 + s ^ 2 = 2 > 1 = c₁ * c₂` and does not belong to
`ProperCone.rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ))`. -/
theorem polarLiftVec_not_mem_rotatedSecondOrderCone_witness :
    polarLiftVec 1 1 1 1 ∉ rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ)) := by
  rw [mem_rotatedSecondOrderCone_polarLiftVec_iff]
  norm_num

/-- Non-vacuity witness for `ProperCone.diskVec` inside
`ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ))`: `(3, 4, 5)` lies on the cone boundary. -/
theorem diskVec_mem_secondOrderCone_witness :
    diskVec 3 4 5 ∈ secondOrderCone (WithLp 2 (ℝ × ℝ)) := by
  rw [mem_secondOrderCone_diskVec_iff]
  norm_num

/-- Exterior witness for `ProperCone.diskVec`: `(1, 1, 1)` fails `1 ^ 2 + 1 ^ 2 ≤ 1 ^ 2` and does
not belong to `ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ))`. -/
theorem diskVec_not_mem_secondOrderCone_witness :
    diskVec 1 1 1 ∉ secondOrderCone (WithLp 2 (ℝ × ℝ)) := by
  rw [mem_secondOrderCone_diskVec_iff]
  norm_num

end Witnesses

end ProperCone
