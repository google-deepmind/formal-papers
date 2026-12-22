/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Fourth-Order Piecewise Integration by Parts, Lagrange Symmetry, and Beam Modes

Fourth-order and piecewise-smooth integration by parts on compact intervals `[a, b]` with an
interior interface `c ∈ [a, b]`, Lagrange's fourth-order Green symmetry identity, and
trigonometric-hyperbolic eigenmode calculus for `u'''' = μ⁴ u`.

## Main declarations

* `TauCeti.integral_mul_deriv_eq_sub_integral_deriv_mul`,
  `TauCeti.integral_mul_secondDeriv_eq_of_hasDerivWithinAt`,
  `TauCeti.integral_weight_mul_secondDeriv_eq`, `TauCeti.integral_secondDeriv_mul_secondDeriv_eq`,
  `TauCeti.integral_weight_fourthDeriv_sub_eq`,
  `TauCeti.integral_fourthDeriv_mul_sub_mul_fourthDeriv_eq`: single and twice-iterated interval
  integration by parts and variable- and constant-coefficient fourth-order Lagrange symmetry.
* `TauCeti.PiecewiseC4`, `TauCeti.PiecewiseC4.ofSmooth`, `TauCeti.PiecewiseC4.shearJump`,
  `TauCeti.PiecewiseC4.fourthDerivAt`, `TauCeti.IsPiecewiseC4On`, `TauCeti.IsHingedOn`:
  piecewise-`C⁴` jets glued `C²` across an interface, with `AddCommGroup`/`Module ℝ` structure,
  shear jump, piecewise fourth derivative, regularity, and hinged boundary conditions.
* `TauCeti.integral_weight_mul_secondDeriv_piecewise_eq`,
  `TauCeti.IsPiecewiseC4On.integral_deriv2_mul_eq_add_split`,
  `TauCeti.IsPiecewiseC4On.integral_deriv2_mul_eq`,
  `TauCeti.IsPiecewiseC4On.integral_deriv2_mul_eq_of_isHingedOn`,
  `TauCeti.IsPiecewiseC4On.lagrange_symmetry_of_isHingedOn`: piecewise twice-iterated integration
  by parts (variable and constant coefficient) and hinged Lagrange symmetry across `c ∈ [a, b]`.
* `TauCeti.trigHyperMode`, `TauCeti.trigHyperModeDeriv1`..`4`, `TauCeti.hasDerivAt_trigHyperMode`,
  `TauCeti.trigHyperModeDeriv4_eq`, `TauCeti.piecewiseTrigHyperMode`,
  `TauCeti.isPiecewiseC4On_piecewiseTrigHyperMode`, `TauCeti.isHingedOn_piecewiseTrigHyperMode`:
  fourth-order trigonometric-hyperbolic eigenmode calculus and `C²`-glued piecewise modes.
* `TauCeti.exists_smooth_hinged_piecewiseC4_witness`,
  `TauCeti.exists_hinged_piecewiseC4_shearJump_witness`,
  `TauCeti.exists_not_isPiecewiseC4On_and_not_isHingedOn`: non-vacuity and sharpness witnesses.

## References

* Alexander Zuyev, Julia Kalosha, *Observer Design for a Flexible Structure with Distributed and
  Point Sensors*, arXiv:2112.08737 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Interval

namespace TauCeti

/-! ### Standard interval twice-iterated integration by parts and Lagrange symmetry -/

section IntervalIBP

private theorem continuousOn_of_hasDerivWithinAt {f f' : ℝ → ℝ} {s : Set ℝ}
    (h : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x) : ContinuousOn f s :=
  fun x hx ↦ (h x hx).continuousWithinAt

private theorem continuousOn_of_hasDerivAt {f f' : ℝ → ℝ} {s : Set ℝ}
    (h : ∀ x ∈ s, HasDerivAt f (f' x) x) : ContinuousOn f s :=
  fun x hx ↦ (h x hx).continuousAt.continuousWithinAt

private theorem uIcc_left_subset {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    uIcc a c ⊆ uIcc a b := by
  rw [uIcc_of_le hac, uIcc_of_le (hac.trans hcb)]; exact Icc_subset_Icc_right hcb

private theorem uIcc_right_subset {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    uIcc c b ⊆ uIcc a b := by
  rw [uIcc_of_le hcb, uIcc_of_le (hac.trans hcb)]; exact Icc_subset_Icc_left hac

/-- Single integration by parts on `uIcc a b` for functions with continuous derivatives. -/
theorem integral_mul_deriv_eq_sub_integral_deriv_mul {a b : ℝ} {u u' v v' : ℝ → ℝ}
    (hu : ∀ x ∈ uIcc a b, HasDerivAt u (u' x) x) (hv : ∀ x ∈ uIcc a b, HasDerivAt v (v' x) x)
    (hu' : ContinuousOn u' (uIcc a b)) (hv' : ContinuousOn v' (uIcc a b)) :
    (∫ x in a..b, u x * v' x) = u b * v b - u a * v a - ∫ x in a..b, u' x * v x :=
  intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'.intervalIntegrable
    hv'.intervalIntegrable

/-- Twice-iterated integration by parts on `uIcc a b` using one-sided derivatives `HasDerivWithinAt`
for `m' = m1`, `m1' = m2`, `v' = v1`, and `v1' = v2`. -/
theorem integral_mul_secondDeriv_eq_of_hasDerivWithinAt {a b : ℝ} {m m1 m2 v v1 v2 : ℝ → ℝ}
    (hm : ∀ x ∈ uIcc a b, HasDerivWithinAt m (m1 x) (uIcc a b) x)
    (hm1 : ∀ x ∈ uIcc a b, HasDerivWithinAt m1 (m2 x) (uIcc a b) x)
    (hv : ∀ x ∈ uIcc a b, HasDerivWithinAt v (v1 x) (uIcc a b) x)
    (hv1 : ∀ x ∈ uIcc a b, HasDerivWithinAt v1 (v2 x) (uIcc a b) x)
    (hm2 : IntervalIntegrable m2 volume a b) (hv2 : IntervalIntegrable v2 volume a b) :
    (∫ x in a..b, m x * v2 x) =
      (m b * v1 b - m a * v1 a) - (m1 b * v b - m1 a * v a) + ∫ x in a..b, m2 x * v x := by
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hm hv1
    (continuousOn_of_hasDerivWithinAt hm1).intervalIntegrable hv2
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hm1 hv
    hm2 (continuousOn_of_hasDerivWithinAt hv1).intervalIntegrable
  linarith

/-- Variable-coefficient twice-iterated integration by parts on `uIcc a b` for a flexural weight
`p` with `(p * u2)' = q1` and `q1' = q2`. -/
theorem integral_weight_mul_secondDeriv_eq {a b : ℝ} {p u2 q1 q2 v v1 v2 : ℝ → ℝ}
    (hq0 : ∀ x ∈ uIcc a b, HasDerivAt (fun t ↦ p t * u2 t) (q1 x) x)
    (hq1 : ∀ x ∈ uIcc a b, HasDerivAt q1 (q2 x) x)
    (hv0 : ∀ x ∈ uIcc a b, HasDerivAt v (v1 x) x)
    (hv1 : ∀ x ∈ uIcc a b, HasDerivAt v1 (v2 x) x)
    (hq2 : IntervalIntegrable q2 volume a b) (hv2 : IntervalIntegrable v2 volume a b) :
    (∫ x in a..b, (p x * u2 x) * v2 x) =
      ((p b * u2 b) * v1 b - (p a * u2 a) * v1 a) - (q1 b * v b - q1 a * v a) +
        ∫ x in a..b, q2 x * v x :=
  integral_mul_secondDeriv_eq_of_hasDerivWithinAt
    (fun x hx ↦ (hq0 x hx).hasDerivWithinAt) (fun x hx ↦ (hq1 x hx).hasDerivWithinAt)
    (fun x hx ↦ (hv0 x hx).hasDerivWithinAt) (fun x hx ↦ (hv1 x hx).hasDerivWithinAt) hq2 hv2

/-- Constant-coefficient twice-iterated integration by parts on `uIcc a b`. -/
theorem integral_secondDeriv_mul_secondDeriv_eq {a b : ℝ} {u2 u3 u4 v v1 v2 : ℝ → ℝ}
    (hu2 : ∀ x ∈ uIcc a b, HasDerivAt u2 (u3 x) x)
    (hu3 : ∀ x ∈ uIcc a b, HasDerivAt u3 (u4 x) x)
    (hv0 : ∀ x ∈ uIcc a b, HasDerivAt v (v1 x) x)
    (hv1 : ∀ x ∈ uIcc a b, HasDerivAt v1 (v2 x) x)
    (hu4 : IntervalIntegrable u4 volume a b) (hv2 : IntervalIntegrable v2 volume a b) :
    (∫ x in a..b, u2 x * v2 x) =
      (u2 b * v1 b - u2 a * v1 a) - (u3 b * v b - u3 a * v a) + ∫ x in a..b, u4 x * v x :=
  integral_mul_secondDeriv_eq_of_hasDerivWithinAt
    (fun x hx ↦ (hu2 x hx).hasDerivWithinAt) (fun x hx ↦ (hu3 x hx).hasDerivWithinAt)
    (fun x hx ↦ (hv0 x hx).hasDerivWithinAt) (fun x hx ↦ (hv1 x hx).hasDerivWithinAt) hu4 hv2

/-- Variable-coefficient fourth-order Lagrange symmetry identity on `uIcc a b`. -/
theorem integral_weight_fourthDeriv_sub_eq {a b : ℝ}
    {p u u1 u2 q1 q2 v v1 v2 r1 r2 : ℝ → ℝ}
    (hu0 : ∀ x ∈ uIcc a b, HasDerivAt u (u1 x) x)
    (hu1 : ∀ x ∈ uIcc a b, HasDerivAt u1 (u2 x) x)
    (hq0 : ∀ x ∈ uIcc a b, HasDerivAt (fun t ↦ p t * u2 t) (q1 x) x)
    (hq1 : ∀ x ∈ uIcc a b, HasDerivAt q1 (q2 x) x)
    (hv0 : ∀ x ∈ uIcc a b, HasDerivAt v (v1 x) x)
    (hv1 : ∀ x ∈ uIcc a b, HasDerivAt v1 (v2 x) x)
    (hr0 : ∀ x ∈ uIcc a b, HasDerivAt (fun t ↦ p t * v2 t) (r1 x) x)
    (hr1 : ∀ x ∈ uIcc a b, HasDerivAt r1 (r2 x) x)
    (hq2 : IntervalIntegrable q2 volume a b) (hr2 : IntervalIntegrable r2 volume a b)
    (hu2_int : IntervalIntegrable u2 volume a b) (hv2_int : IntervalIntegrable v2 volume a b) :
    (∫ x in a..b, (q2 x * v x - u x * r2 x)) =
      (q1 b * v b - (p b * u2 b) * v1 b + u1 b * (p b * v2 b) - u b * r1 b) -
      (q1 a * v a - (p a * u2 a) * v1 a + u1 a * (p a * v2 a) - u a * r1 a) := by
  have h1 := integral_weight_mul_secondDeriv_eq hq0 hq1 hv0 hv1 hq2 hv2_int
  have h2 := integral_weight_mul_secondDeriv_eq hr0 hr1 hu0 hu1 hr2 hu2_int
  have hcomm : (∫ x in a..b, (p x * u2 x) * v2 x) = ∫ x in a..b, (p x * v2 x) * u2 x :=
    intervalIntegral.integral_congr fun x _ ↦ by ring
  have hsub : (∫ x in a..b, (q2 x * v x - u x * r2 x)) =
      (∫ x in a..b, q2 x * v x) - ∫ x in a..b, r2 x * u x := by
    rw [intervalIntegral.integral_sub (hq2.mul_continuousOn (continuousOn_of_hasDerivAt hv0))
      (hr2.continuousOn_mul (continuousOn_of_hasDerivAt hu0))]
    congr 1; exact intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  linarith

/-- Constant-coefficient fourth-order Lagrange symmetry identity on `uIcc a b`. -/
theorem integral_fourthDeriv_mul_sub_mul_fourthDeriv_eq {a b : ℝ}
    {u u1 u2 u3 u4 v v1 v2 v3 v4 : ℝ → ℝ}
    (hu0 : ∀ x ∈ uIcc a b, HasDerivAt u (u1 x) x)
    (hu1 : ∀ x ∈ uIcc a b, HasDerivAt u1 (u2 x) x)
    (hu2 : ∀ x ∈ uIcc a b, HasDerivAt u2 (u3 x) x)
    (hu3 : ∀ x ∈ uIcc a b, HasDerivAt u3 (u4 x) x)
    (hv0 : ∀ x ∈ uIcc a b, HasDerivAt v (v1 x) x)
    (hv1 : ∀ x ∈ uIcc a b, HasDerivAt v1 (v2 x) x)
    (hv2 : ∀ x ∈ uIcc a b, HasDerivAt v2 (v3 x) x)
    (hv3 : ∀ x ∈ uIcc a b, HasDerivAt v3 (v4 x) x)
    (hu4 : IntervalIntegrable u4 volume a b) (hv4 : IntervalIntegrable v4 volume a b) :
    (∫ x in a..b, (u4 x * v x - u x * v4 x)) =
      (u3 b * v b - u2 b * v1 b + u1 b * v2 b - u b * v3 b) -
      (u3 a * v a - u2 a * v1 a + u1 a * v2 a - u a * v3 a) := by
  have h := integral_weight_fourthDeriv_sub_eq (p := fun _ ↦ (1 : ℝ)) hu0 hu1
    (fun x hx ↦ by simpa only [one_mul] using hu2 x hx) hu3 hv0 hv1
    (fun x hx ↦ by simpa only [one_mul] using hv2 x hx) hv3 hu4 hv4
    (continuousOn_of_hasDerivAt hu2).intervalIntegrable
    (continuousOn_of_hasDerivAt hv2).intervalIntegrable
  simpa only [one_mul] using h

end IntervalIBP

/-! ### Piecewise-smooth `C⁴` functions with `C²` gluing at an interior interface -/

/-- A real-valued function together with its first and second derivatives and its left- and
right-branch third and fourth derivatives across an interior interface point. -/
@[ext]
structure PiecewiseC4 where
  /-- Underlying function values. -/
  val : ℝ → ℝ
  /-- First derivative. -/
  deriv1 : ℝ → ℝ
  /-- Second derivative. -/
  deriv2 : ℝ → ℝ
  /-- Left-branch third derivative. -/
  deriv3L : ℝ → ℝ
  /-- Right-branch third derivative. -/
  deriv3R : ℝ → ℝ
  /-- Left-branch fourth derivative. -/
  deriv4L : ℝ → ℝ
  /-- Right-branch fourth derivative. -/
  deriv4R : ℝ → ℝ

namespace PiecewiseC4

/-- Coercion of `PiecewiseC4` to its underlying real-valued function `val`. -/
instance instCoeFun : CoeFun PiecewiseC4 (fun _ ↦ ℝ → ℝ) := ⟨PiecewiseC4.val⟩

/-- Pointwise zero `PiecewiseC4` jet. -/
@[simps] instance instZero : Zero PiecewiseC4 := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩⟩

/-- Pointwise sum of two `PiecewiseC4` jets. -/
@[simps] instance instAdd : Add PiecewiseC4 :=
  ⟨fun f g ↦ ⟨f.val + g.val, f.deriv1 + g.deriv1, f.deriv2 + g.deriv2,
    f.deriv3L + g.deriv3L, f.deriv3R + g.deriv3R, f.deriv4L + g.deriv4L, f.deriv4R + g.deriv4R⟩⟩

/-- Pointwise negation of a `PiecewiseC4` jet. -/
@[simps] instance instNeg : Neg PiecewiseC4 :=
  ⟨fun f ↦ ⟨-f.val, -f.deriv1, -f.deriv2, -f.deriv3L, -f.deriv3R, -f.deriv4L, -f.deriv4R⟩⟩

/-- Pointwise difference of two `PiecewiseC4` jets. -/
@[simps] instance instSub : Sub PiecewiseC4 :=
  ⟨fun f g ↦ ⟨f.val - g.val, f.deriv1 - g.deriv1, f.deriv2 - g.deriv2,
    f.deriv3L - g.deriv3L, f.deriv3R - g.deriv3R, f.deriv4L - g.deriv4L, f.deriv4R - g.deriv4R⟩⟩

/-- Pointwise scalar multiplication of a `PiecewiseC4` jet by a real number. -/
@[simps] instance instSMul : SMul ℝ PiecewiseC4 :=
  ⟨fun r f ↦ ⟨r • f.val, r • f.deriv1, r • f.deriv2, r • f.deriv3L, r • f.deriv3R,
    r • f.deriv4L, r • f.deriv4R⟩⟩

/-- Pointwise `AddCommGroup` structure on `PiecewiseC4`. -/
instance instAddCommGroup : AddCommGroup PiecewiseC4 where
  add_assoc _ _ _ := by ext x <;> simp [add_assoc]
  zero_add _ := by ext x <;> simp
  add_zero _ := by ext x <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext x <;> simp
  sub_eq_add_neg _ _ := by ext x <;> simp [sub_eq_add_neg]
  add_comm _ _ := by ext x <;> simp [add_comm]

/-- Pointwise `Module ℝ` structure on `PiecewiseC4`. -/
instance instModule : Module ℝ PiecewiseC4 where
  one_smul _ := by ext x <;> simp
  mul_smul _ _ _ := by ext x <;> simp [mul_assoc]
  smul_zero _ := by ext x <;> simp
  smul_add _ _ _ := by ext x <;> simp [mul_add]
  add_smul _ _ _ := by ext x <;> simp [add_mul]
  zero_smul _ := by ext x <;> simp

/-- Construct a `PiecewiseC4` jet from a globally smooth fourth-order derivative chain with
matching left and right third and fourth derivatives. -/
@[expose, simps] def ofSmooth (val deriv1 deriv2 deriv3 deriv4 : ℝ → ℝ) : PiecewiseC4 :=
  ⟨val, deriv1, deriv2, deriv3, deriv3, deriv4, deriv4⟩

/-- The **third-derivative (shear) jump** `f.deriv3R c - f.deriv3L c` of `f` across `c`. -/
def shearJump (f : PiecewiseC4) (c : ℝ) : ℝ := f.deriv3R c - f.deriv3L c

/-- Defining formula for `PiecewiseC4.shearJump`. -/
theorem shearJump_def (f : PiecewiseC4) (c : ℝ) :
    f.shearJump c = f.deriv3R c - f.deriv3L c := (rfl)

@[simp, grind =] theorem shearJump_zero (c : ℝ) : (0 : PiecewiseC4).shearJump c = 0 := by
  simp [shearJump_def]

@[simp, grind =] theorem shearJump_add (f g : PiecewiseC4) (c : ℝ) :
    (f + g).shearJump c = f.shearJump c + g.shearJump c := by simp [shearJump_def]; ring

@[simp, grind =] theorem shearJump_neg (f : PiecewiseC4) (c : ℝ) :
    (-f).shearJump c = -f.shearJump c := by simp [shearJump_def]; ring

@[simp, grind =] theorem shearJump_sub (f g : PiecewiseC4) (c : ℝ) :
    (f - g).shearJump c = f.shearJump c - g.shearJump c := by simp [shearJump_def]; ring

@[simp, grind =] theorem shearJump_smul (r : ℝ) (f : PiecewiseC4) (c : ℝ) :
    (r • f).shearJump c = r * f.shearJump c := by simp [shearJump_def]; ring

@[simp, grind =] theorem shearJump_ofSmooth (v d1 d2 d3 d4 : ℝ → ℝ) (c : ℝ) :
    (ofSmooth v d1 d2 d3 d4).shearJump c = 0 := by simp [shearJump_def]

/-- The **piecewise fourth derivative** of `f` split at `c`, taking `f.deriv4L x` for `x ≤ c` and
`f.deriv4R x` for `c < x`. -/
noncomputable def fourthDerivAt (f : PiecewiseC4) (c x : ℝ) : ℝ :=
  if x ≤ c then f.deriv4L x else f.deriv4R x

/-- Defining formula for `PiecewiseC4.fourthDerivAt`. -/
theorem fourthDerivAt_def (f : PiecewiseC4) (c x : ℝ) :
    f.fourthDerivAt c x = if x ≤ c then f.deriv4L x else f.deriv4R x := (rfl)

@[simp, grind =] theorem fourthDerivAt_of_le (f : PiecewiseC4) {c x : ℝ} (h : x ≤ c) :
    f.fourthDerivAt c x = f.deriv4L x := by simp [fourthDerivAt_def, h]

@[simp, grind =] theorem fourthDerivAt_of_gt (f : PiecewiseC4) {c x : ℝ} (h : c < x) :
    f.fourthDerivAt c x = f.deriv4R x := by simp [fourthDerivAt_def, not_le_of_gt h]

@[simp, grind =] theorem fourthDerivAt_zero (c x : ℝ) :
    (0 : PiecewiseC4).fourthDerivAt c x = 0 := by simp [fourthDerivAt_def]

@[simp, grind =] theorem fourthDerivAt_add (f g : PiecewiseC4) (c x : ℝ) :
    (f + g).fourthDerivAt c x = f.fourthDerivAt c x + g.fourthDerivAt c x := by
  by_cases h : x ≤ c <;> simp [fourthDerivAt_def, h]

@[simp, grind =] theorem fourthDerivAt_neg (f : PiecewiseC4) (c x : ℝ) :
    (-f).fourthDerivAt c x = -f.fourthDerivAt c x := by
  by_cases h : x ≤ c <;> simp [fourthDerivAt_def, h]

@[simp, grind =] theorem fourthDerivAt_sub (f g : PiecewiseC4) (c x : ℝ) :
    (f - g).fourthDerivAt c x = f.fourthDerivAt c x - g.fourthDerivAt c x := by
  by_cases h : x ≤ c <;> simp [fourthDerivAt_def, h]

@[simp, grind =] theorem fourthDerivAt_smul (r : ℝ) (f : PiecewiseC4) (c x : ℝ) :
    (r • f).fourthDerivAt c x = r * f.fourthDerivAt c x := by
  by_cases h : x ≤ c <;> simp [fourthDerivAt_def, h]

@[simp, grind =] theorem fourthDerivAt_ofSmooth (v d1 d2 d3 d4 : ℝ → ℝ) (c x : ℝ) :
    (ofSmooth v d1 d2 d3 d4).fourthDerivAt c x = d4 x := by
  by_cases h : x ≤ c <;> simp [fourthDerivAt_def, h]

end PiecewiseC4

section PiecewiseRegularity

/-- Regularity predicate: `f` is `C²` on `uIcc a b` and `C⁴` separately on `uIcc a c` and
`uIcc c b`, allowing a nonzero shear jump `f.shearJump c` while keeping `f''` continuous at `c`. -/
def IsPiecewiseC4On (a c b : ℝ) (f : PiecewiseC4) : Prop :=
  (∀ x ∈ uIcc a b, HasDerivWithinAt f.val (f.deriv1 x) (uIcc a b) x) ∧
  (∀ x ∈ uIcc a b, HasDerivWithinAt f.deriv1 (f.deriv2 x) (uIcc a b) x) ∧
  (∀ x ∈ uIcc a c, HasDerivWithinAt f.deriv2 (f.deriv3L x) (uIcc a c) x) ∧
  (∀ x ∈ uIcc c b, HasDerivWithinAt f.deriv2 (f.deriv3R x) (uIcc c b) x) ∧
  (∀ x ∈ uIcc a c, HasDerivWithinAt f.deriv3L (f.deriv4L x) (uIcc a c) x) ∧
  (∀ x ∈ uIcc c b, HasDerivWithinAt f.deriv3R (f.deriv4R x) (uIcc c b) x) ∧
  ContinuousOn f.deriv4L (uIcc a c) ∧ ContinuousOn f.deriv4R (uIcc c b)

/-- Defining equivalence for `TauCeti.IsPiecewiseC4On`. -/
theorem isPiecewiseC4On_iff (a c b : ℝ) (f : PiecewiseC4) :
    IsPiecewiseC4On a c b f ↔
      (∀ x ∈ uIcc a b, HasDerivWithinAt f.val (f.deriv1 x) (uIcc a b) x) ∧
      (∀ x ∈ uIcc a b, HasDerivWithinAt f.deriv1 (f.deriv2 x) (uIcc a b) x) ∧
      (∀ x ∈ uIcc a c, HasDerivWithinAt f.deriv2 (f.deriv3L x) (uIcc a c) x) ∧
      (∀ x ∈ uIcc c b, HasDerivWithinAt f.deriv2 (f.deriv3R x) (uIcc c b) x) ∧
      (∀ x ∈ uIcc a c, HasDerivWithinAt f.deriv3L (f.deriv4L x) (uIcc a c) x) ∧
      (∀ x ∈ uIcc c b, HasDerivWithinAt f.deriv3R (f.deriv4R x) (uIcc c b) x) ∧
      ContinuousOn f.deriv4L (uIcc a c) ∧ ContinuousOn f.deriv4R (uIcc c b) := Iff.rfl

/-- Hinged (simply supported) boundary conditions on `[a, b]`: `f a = f b = f'' a = f'' b = 0`. -/
def IsHingedOn (a b : ℝ) (f : PiecewiseC4) : Prop :=
  f.val a = 0 ∧ f.val b = 0 ∧ f.deriv2 a = 0 ∧ f.deriv2 b = 0

@[simp, grind =] theorem isHingedOn_iff (a b : ℝ) (f : PiecewiseC4) :
    IsHingedOn a b f ↔ f.val a = 0 ∧ f.val b = 0 ∧ f.deriv2 a = 0 ∧ f.deriv2 b = 0 := Iff.rfl

@[simp] theorem isPiecewiseC4On_zero (a c b : ℝ) : IsPiecewiseC4On a c b 0 :=
  ⟨fun x _ ↦ hasDerivWithinAt_const x _ 0, fun x _ ↦ hasDerivWithinAt_const x _ 0,
   fun x _ ↦ hasDerivWithinAt_const x _ 0, fun x _ ↦ hasDerivWithinAt_const x _ 0,
   fun x _ ↦ hasDerivWithinAt_const x _ 0, fun x _ ↦ hasDerivWithinAt_const x _ 0,
   continuousOn_const, continuousOn_const⟩

/-- Closure of `TauCeti.IsPiecewiseC4On` under addition. -/
theorem IsPiecewiseC4On.add {a c b : ℝ} {f g : PiecewiseC4}
    (hf : IsPiecewiseC4On a c b f) (hg : IsPiecewiseC4On a c b g) :
    IsPiecewiseC4On a c b (f + g) :=
  ⟨fun x hx ↦ (hf.1 x hx).add (hg.1 x hx), fun x hx ↦ (hf.2.1 x hx).add (hg.2.1 x hx),
   fun x hx ↦ (hf.2.2.1 x hx).add (hg.2.2.1 x hx),
   fun x hx ↦ (hf.2.2.2.1 x hx).add (hg.2.2.2.1 x hx),
   fun x hx ↦ (hf.2.2.2.2.1 x hx).add (hg.2.2.2.2.1 x hx),
   fun x hx ↦ (hf.2.2.2.2.2.1 x hx).add (hg.2.2.2.2.2.1 x hx),
   hf.2.2.2.2.2.2.1.add hg.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.add hg.2.2.2.2.2.2.2⟩

/-- Closure of `TauCeti.IsPiecewiseC4On` under negation. -/
theorem IsPiecewiseC4On.neg {a c b : ℝ} {f : PiecewiseC4} (hf : IsPiecewiseC4On a c b f) :
    IsPiecewiseC4On a c b (-f) :=
  ⟨fun x hx ↦ (hf.1 x hx).neg, fun x hx ↦ (hf.2.1 x hx).neg, fun x hx ↦ (hf.2.2.1 x hx).neg,
   fun x hx ↦ (hf.2.2.2.1 x hx).neg, fun x hx ↦ (hf.2.2.2.2.1 x hx).neg,
   fun x hx ↦ (hf.2.2.2.2.2.1 x hx).neg, hf.2.2.2.2.2.2.1.neg, hf.2.2.2.2.2.2.2.neg⟩

/-- Closure of `TauCeti.IsPiecewiseC4On` under subtraction. -/
theorem IsPiecewiseC4On.sub {a c b : ℝ} {f g : PiecewiseC4}
    (hf : IsPiecewiseC4On a c b f) (hg : IsPiecewiseC4On a c b g) :
    IsPiecewiseC4On a c b (f - g) :=
  ⟨fun x hx ↦ (hf.1 x hx).sub (hg.1 x hx), fun x hx ↦ (hf.2.1 x hx).sub (hg.2.1 x hx),
   fun x hx ↦ (hf.2.2.1 x hx).sub (hg.2.2.1 x hx),
   fun x hx ↦ (hf.2.2.2.1 x hx).sub (hg.2.2.2.1 x hx),
   fun x hx ↦ (hf.2.2.2.2.1 x hx).sub (hg.2.2.2.2.1 x hx),
   fun x hx ↦ (hf.2.2.2.2.2.1 x hx).sub (hg.2.2.2.2.2.1 x hx),
   hf.2.2.2.2.2.2.1.sub hg.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.sub hg.2.2.2.2.2.2.2⟩

/-- Closure of `TauCeti.IsPiecewiseC4On` under scalar multiplication. -/
theorem IsPiecewiseC4On.smul {a c b : ℝ} {f : PiecewiseC4} (r : ℝ)
    (hf : IsPiecewiseC4On a c b f) : IsPiecewiseC4On a c b (r • f) :=
  ⟨fun x hx ↦ (hf.1 x hx).const_mul r, fun x hx ↦ (hf.2.1 x hx).const_mul r,
   fun x hx ↦ (hf.2.2.1 x hx).const_mul r, fun x hx ↦ (hf.2.2.2.1 x hx).const_mul r,
   fun x hx ↦ (hf.2.2.2.2.1 x hx).const_mul r, fun x hx ↦ (hf.2.2.2.2.2.1 x hx).const_mul r,
   continuousOn_const.mul hf.2.2.2.2.2.2.1, continuousOn_const.mul hf.2.2.2.2.2.2.2⟩

/-- Closure of `TauCeti.IsPiecewiseC4On` under finite sums. -/
theorem isPiecewiseC4On_sum {ι : Type*} {s : Finset ι} {a c b : ℝ} {f : ι → PiecewiseC4}
    (hf : ∀ i ∈ s, IsPiecewiseC4On a c b (f i)) : IsPiecewiseC4On a c b (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Every globally `C⁴` function on `uIcc a b` is piecewise `C⁴` on `(a, c, b)` for `a ≤ c ≤ b`. -/
theorem isPiecewiseC4On_ofSmooth {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) {v d1 d2 d3 d4 : ℝ → ℝ}
    (hv : ∀ x ∈ uIcc a b, HasDerivAt v (d1 x) x) (hd1 : ∀ x ∈ uIcc a b, HasDerivAt d1 (d2 x) x)
    (hd2 : ∀ x ∈ uIcc a b, HasDerivAt d2 (d3 x) x) (hd3 : ∀ x ∈ uIcc a b, HasDerivAt d3 (d4 x) x)
    (hd4 : ContinuousOn d4 (uIcc a b)) :
    IsPiecewiseC4On a c b (PiecewiseC4.ofSmooth v d1 d2 d3 d4) :=
  ⟨fun x hx ↦ (hv x hx).hasDerivWithinAt, fun x hx ↦ (hd1 x hx).hasDerivWithinAt,
   fun x hx ↦ (hd2 x (uIcc_left_subset hac hcb hx)).hasDerivWithinAt,
   fun x hx ↦ (hd2 x (uIcc_right_subset hac hcb hx)).hasDerivWithinAt,
   fun x hx ↦ (hd3 x (uIcc_left_subset hac hcb hx)).hasDerivWithinAt,
   fun x hx ↦ (hd3 x (uIcc_right_subset hac hcb hx)).hasDerivWithinAt,
   hd4.mono (uIcc_left_subset hac hcb), hd4.mono (uIcc_right_subset hac hcb)⟩

/-- The zero profile trivially satisfies hinged boundary conditions on `[a, b]`. -/
theorem isHingedOn_zero (a b : ℝ) : IsHingedOn a b 0 := ⟨rfl, rfl, rfl, rfl⟩

/-- Closure of `TauCeti.IsHingedOn` under addition. -/
theorem IsHingedOn.add {a b : ℝ} {f g : PiecewiseC4}
    (hf : IsHingedOn a b f) (hg : IsHingedOn a b g) : IsHingedOn a b (f + g) := by
  simp [isHingedOn_iff, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2]

/-- Closure of `TauCeti.IsHingedOn` under negation. -/
theorem IsHingedOn.neg {a b : ℝ} {f : PiecewiseC4} (hf : IsHingedOn a b f) :
    IsHingedOn a b (-f) := by simp [isHingedOn_iff, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2]

/-- Closure of `TauCeti.IsHingedOn` under subtraction. -/
theorem IsHingedOn.sub {a b : ℝ} {f g : PiecewiseC4}
    (hf : IsHingedOn a b f) (hg : IsHingedOn a b g) : IsHingedOn a b (f - g) := by
  simp [isHingedOn_iff, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2]

/-- Closure of `TauCeti.IsHingedOn` under scalar multiplication. -/
theorem IsHingedOn.smul {a b : ℝ} {f : PiecewiseC4} (r : ℝ) (hf : IsHingedOn a b f) :
    IsHingedOn a b (r • f) := by simp [isHingedOn_iff, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2]

/-- Closure of `TauCeti.IsHingedOn` under finite sums. -/
theorem isHingedOn_sum {ι : Type*} {s : Finset ι} {a b : ℝ} {f : ι → PiecewiseC4}
    (hf : ∀ i ∈ s, IsHingedOn a b (f i)) : IsHingedOn a b (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Continuity of `f.val` on `uIcc a b`. -/
theorem IsPiecewiseC4On.continuousOn_val {a c b : ℝ} {f : PiecewiseC4}
    (hf : IsPiecewiseC4On a c b f) : ContinuousOn f.val (uIcc a b) :=
  continuousOn_of_hasDerivWithinAt hf.1

/-- Continuity of `f.deriv1` on `uIcc a b`. -/
theorem IsPiecewiseC4On.continuousOn_deriv1 {a c b : ℝ} {f : PiecewiseC4}
    (hf : IsPiecewiseC4On a c b f) : ContinuousOn f.deriv1 (uIcc a b) :=
  continuousOn_of_hasDerivWithinAt hf.2.1

/-- Interval integrability of `f.deriv2` on `a..b`. -/
theorem IsPiecewiseC4On.intervalIntegrable_deriv2 {a c b : ℝ} {f : PiecewiseC4}
    (hf : IsPiecewiseC4On a c b f) : IntervalIntegrable f.deriv2 volume a b :=
  (continuousOn_of_hasDerivWithinAt hf.2.2.1).intervalIntegrable.trans
    (continuousOn_of_hasDerivWithinAt hf.2.2.2.1).intervalIntegrable

private theorem IsPiecewiseC4On.intervalIntegrable_fourthDerivAt_mul_left {a c b : ℝ}
    {f : PiecewiseC4} (hac : a ≤ c) (hcb : c ≤ b) (hf : IsPiecewiseC4On a c b f)
    {v : ℝ → ℝ} (hv : ContinuousOn v (uIcc a b)) :
    IntervalIntegrable (fun x ↦ f.fourthDerivAt c x * v x) volume a c :=
  (hf.2.2.2.2.2.2.1.mul (hv.mono (uIcc_left_subset hac hcb))).intervalIntegrable.congr
    fun x hx ↦ by rw [uIoc_of_le hac] at hx; simp [f.fourthDerivAt_of_le hx.2]

private theorem IsPiecewiseC4On.intervalIntegrable_fourthDerivAt_mul_right {a c b : ℝ}
    {f : PiecewiseC4} (hac : a ≤ c) (hcb : c ≤ b) (hf : IsPiecewiseC4On a c b f)
    {v : ℝ → ℝ} (hv : ContinuousOn v (uIcc a b)) :
    IntervalIntegrable (fun x ↦ f.fourthDerivAt c x * v x) volume c b :=
  (hf.2.2.2.2.2.2.2.mul (hv.mono (uIcc_right_subset hac hcb))).intervalIntegrable.congr
    fun x hx ↦ by rw [uIoc_of_le hcb] at hx; simp [f.fourthDerivAt_of_gt hx.1]

/-- Interval integrability of `f.fourthDerivAt c * v` on `a..b` for `a ≤ c ≤ b`. -/
theorem IsPiecewiseC4On.intervalIntegrable_fourthDerivAt_mul {a c b : ℝ} {f : PiecewiseC4}
    (hac : a ≤ c) (hcb : c ≤ b) (hf : IsPiecewiseC4On a c b f) {v : ℝ → ℝ}
    (hv : ContinuousOn v (uIcc a b)) :
    IntervalIntegrable (fun x ↦ f.fourthDerivAt c x * v x) volume a b :=
  (hf.intervalIntegrable_fourthDerivAt_mul_left hac hcb hv).trans
    (hf.intervalIntegrable_fourthDerivAt_mul_right hac hcb hv)

/-- Splitting `∫ x in a..b, f.fourthDerivAt c x * v x` across `c ∈ [a, b]`. -/
theorem IsPiecewiseC4On.integral_fourthDerivAt_mul_eq_add {a c b : ℝ} {f : PiecewiseC4}
    (hac : a ≤ c) (hcb : c ≤ b) (hf : IsPiecewiseC4On a c b f) {v : ℝ → ℝ}
    (hv : ContinuousOn v (uIcc a b)) :
    (∫ x in a..b, f.fourthDerivAt c x * v x) =
      (∫ x in a..c, f.deriv4L x * v x) + ∫ x in c..b, f.deriv4R x * v x := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable_fourthDerivAt_mul_left hac hcb hv)
    (hf.intervalIntegrable_fourthDerivAt_mul_right hac hcb hv)]
  congr 1
  · exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ by
      rw [uIoc_of_le hac] at hx; simp [f.fourthDerivAt_of_le hx.2])
  · exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ by
      rw [uIoc_of_le hcb] at hx; simp [f.fourthDerivAt_of_gt hx.1])

end PiecewiseRegularity

/-! ### Piecewise twice-iterated integration by parts and hinged Lagrange symmetry -/

section PiecewiseIBP

/-- Variable-coefficient piecewise twice-iterated integration by parts across `c ∈ [a, b]`,
yielding boundary terms at `a, b`, the interface shear jump `(q1R c - q1L c) * v c`, and the
split fourth-order integrals over `[a, c]` and `[c, b]`. -/
theorem integral_weight_mul_secondDeriv_piecewise_eq {a c b : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) {p u2 q1L q1R q2L q2R v v1 v2 : ℝ → ℝ}
    (hq0L : ∀ x ∈ uIcc a c, HasDerivWithinAt (fun t ↦ p t * u2 t) (q1L x) (uIcc a c) x)
    (hq0R : ∀ x ∈ uIcc c b, HasDerivWithinAt (fun t ↦ p t * u2 t) (q1R x) (uIcc c b) x)
    (hq1L : ∀ x ∈ uIcc a c, HasDerivWithinAt q1L (q2L x) (uIcc a c) x)
    (hq1R : ∀ x ∈ uIcc c b, HasDerivWithinAt q1R (q2R x) (uIcc c b) x)
    (hv0 : ∀ x ∈ uIcc a b, HasDerivWithinAt v (v1 x) (uIcc a b) x)
    (hv1 : ∀ x ∈ uIcc a b, HasDerivWithinAt v1 (v2 x) (uIcc a b) x)
    (hq2L : IntervalIntegrable q2L volume a c) (hq2R : IntervalIntegrable q2R volume c b)
    (hv2 : IntervalIntegrable v2 volume a b) :
    (∫ x in a..b, (p x * u2 x) * v2 x) =
      ((p b * u2 b) * v1 b - (p a * u2 a) * v1 a) - (q1R b * v b - q1L a * v a) +
        (q1R c - q1L c) * v c + (∫ x in a..c, q2L x * v x) + ∫ x in c..b, q2R x * v x := by
  have hsubL := uIcc_left_subset hac hcb
  have hsubR := uIcc_right_subset hac hcb
  have hv2L : IntervalIntegrable v2 volume a c := hv2.mono_set hsubL
  have hv2R : IntervalIntegrable v2 volume c b := hv2.mono_set hsubR
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hv2L.continuousOn_mul (continuousOn_of_hasDerivWithinAt hq0L))
    (hv2R.continuousOn_mul (continuousOn_of_hasDerivWithinAt hq0R))).symm
  have hL := integral_mul_secondDeriv_eq_of_hasDerivWithinAt hq0L hq1L
    (fun x hx ↦ (hv0 x (hsubL hx)).mono hsubL) (fun x hx ↦ (hv1 x (hsubL hx)).mono hsubL) hq2L hv2L
  have hR := integral_mul_secondDeriv_eq_of_hasDerivWithinAt hq0R hq1R
    (fun x hx ↦ (hv0 x (hsubR hx)).mono hsubR) (fun x hx ↦ (hv1 x (hsubR hx)).mono hsubR) hq2R hv2R
  linarith

/-- Piecewise twice-iterated integration by parts (split-integral form) for `IsPiecewiseC4On`. -/
theorem IsPiecewiseC4On.integral_deriv2_mul_eq_add_split {a c b : ℝ} {u : PiecewiseC4}
    (hac : a ≤ c) (hcb : c ≤ b) (hu : IsPiecewiseC4On a c b u) {v v1 v2 : ℝ → ℝ}
    (hv0 : ∀ x ∈ uIcc a b, HasDerivWithinAt v (v1 x) (uIcc a b) x)
    (hv1 : ∀ x ∈ uIcc a b, HasDerivWithinAt v1 (v2 x) (uIcc a b) x)
    (hv2 : IntervalIntegrable v2 volume a b) :
    (∫ x in a..b, u.deriv2 x * v2 x) =
      (u.deriv2 b * v1 b - u.deriv2 a * v1 a) - (u.deriv3R b * v b - u.deriv3L a * v a) +
        u.shearJump c * v c + (∫ x in a..c, u.deriv4L x * v x) +
        ∫ x in c..b, u.deriv4R x * v x := by
  have h := integral_weight_mul_secondDeriv_piecewise_eq (p := fun _ ↦ (1 : ℝ)) hac hcb
    (fun x hx ↦ by simpa only [one_mul] using hu.2.2.1 x hx)
    (fun x hx ↦ by simpa only [one_mul] using hu.2.2.2.1 x hx)
    hu.2.2.2.2.1 hu.2.2.2.2.2.1 hv0 hv1
    hu.2.2.2.2.2.2.1.intervalIntegrable hu.2.2.2.2.2.2.2.intervalIntegrable hv2
  simpa only [one_mul, PiecewiseC4.shearJump_def] using h

/-- Piecewise twice-iterated integration by parts (assembled form via `u.fourthDerivAt c`). -/
theorem IsPiecewiseC4On.integral_deriv2_mul_eq {a c b : ℝ} {u : PiecewiseC4}
    (hac : a ≤ c) (hcb : c ≤ b) (hu : IsPiecewiseC4On a c b u) {v v1 v2 : ℝ → ℝ}
    (hv0 : ∀ x ∈ uIcc a b, HasDerivWithinAt v (v1 x) (uIcc a b) x)
    (hv1 : ∀ x ∈ uIcc a b, HasDerivWithinAt v1 (v2 x) (uIcc a b) x)
    (hv2 : IntervalIntegrable v2 volume a b) :
    (∫ x in a..b, u.deriv2 x * v2 x) =
      (u.deriv2 b * v1 b - u.deriv2 a * v1 a) - (u.deriv3R b * v b - u.deriv3L a * v a) +
        u.shearJump c * v c + ∫ x in a..b, u.fourthDerivAt c x * v x := by
  rw [hu.integral_deriv2_mul_eq_add_split hac hcb hv0 hv1 hv2,
    hu.integral_fourthDerivAt_mul_eq_add hac hcb (continuousOn_of_hasDerivWithinAt hv0), add_assoc]

/-- Hinged piecewise integration by parts: when `IsHingedOn a b u` and `v a = v b = 0`, all
endpoint terms cancel leaving `u.shearJump c * v c + ∫ x in a..b, u.fourthDerivAt c x * v x`. -/
theorem IsPiecewiseC4On.integral_deriv2_mul_eq_of_isHingedOn {a c b : ℝ} {u : PiecewiseC4}
    (hac : a ≤ c) (hcb : c ≤ b) (hu : IsPiecewiseC4On a c b u) (huh : IsHingedOn a b u)
    {v v1 v2 : ℝ → ℝ} (hv0 : ∀ x ∈ uIcc a b, HasDerivWithinAt v (v1 x) (uIcc a b) x)
    (hv1 : ∀ x ∈ uIcc a b, HasDerivWithinAt v1 (v2 x) (uIcc a b) x)
    (hv2 : IntervalIntegrable v2 volume a b) (hva : v a = 0) (hvb : v b = 0) :
    (∫ x in a..b, u.deriv2 x * v2 x) =
      u.shearJump c * v c + ∫ x in a..b, u.fourthDerivAt c x * v x := by
  rw [hu.integral_deriv2_mul_eq hac hcb hv0 hv1 hv2, huh.2.2.1, huh.2.2.2, hva, hvb]; ring

/-- Hinged piecewise Lagrange symmetry across `c ∈ [a, b]` for two hinged piecewise-`C⁴` jets. -/
theorem IsPiecewiseC4On.lagrange_symmetry_of_isHingedOn {a c b : ℝ} {u v : PiecewiseC4}
    (hac : a ≤ c) (hcb : c ≤ b) (hu : IsPiecewiseC4On a c b u) (hv : IsPiecewiseC4On a c b v)
    (huh : IsHingedOn a b u) (hvh : IsHingedOn a b v) :
    (∫ x in a..b, u.fourthDerivAt c x * v.val x) + u.shearJump c * v.val c =
      (∫ x in a..b, u.val x * v.fourthDerivAt c x) + u.val c * v.shearJump c := by
  have h1 := hu.integral_deriv2_mul_eq_of_isHingedOn hac hcb huh hv.1 hv.2.1
    hv.intervalIntegrable_deriv2 hvh.1 hvh.2.1
  have h2 := hv.integral_deriv2_mul_eq_of_isHingedOn hac hcb hvh hu.1 hu.2.1
    hu.intervalIntegrable_deriv2 huh.1 huh.2.1
  have hcomm_d2 : (∫ x in a..b, u.deriv2 x * v.deriv2 x) =
      ∫ x in a..b, v.deriv2 x * u.deriv2 x := intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  have hcomm_d4 : (∫ x in a..b, v.fourthDerivAt c x * u.val x) =
      ∫ x in a..b, u.val x * v.fourthDerivAt c x :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  linarith

end PiecewiseIBP

/-! ### Fourth-order trigonometric-hyperbolic eigenmode calculus -/

section TrigHyperModes

/-- Fourth-order trigonometric-hyperbolic mode `c1 * sin (μ * (x - x₀)) + c2 * sinh (μ * (x - x₀))`
solving `u'''' = μ⁴ u` with `u(x₀) = u''(x₀) = 0`. -/
noncomputable def trigHyperMode (c1 c2 μ x₀ x : ℝ) : ℝ :=
  c1 * Real.sin (μ * (x - x₀)) + c2 * Real.sinh (μ * (x - x₀))

/-- First derivative of `TauCeti.trigHyperMode`. -/
noncomputable def trigHyperModeDeriv1 (c1 c2 μ x₀ x : ℝ) : ℝ :=
  μ * (c1 * Real.cos (μ * (x - x₀)) + c2 * Real.cosh (μ * (x - x₀)))

/-- Second derivative of `TauCeti.trigHyperMode`. -/
noncomputable def trigHyperModeDeriv2 (c1 c2 μ x₀ x : ℝ) : ℝ :=
  μ ^ 2 * (-c1 * Real.sin (μ * (x - x₀)) + c2 * Real.sinh (μ * (x - x₀)))

/-- Third derivative of `TauCeti.trigHyperMode`. -/
noncomputable def trigHyperModeDeriv3 (c1 c2 μ x₀ x : ℝ) : ℝ :=
  μ ^ 3 * (-c1 * Real.cos (μ * (x - x₀)) + c2 * Real.cosh (μ * (x - x₀)))

/-- Fourth derivative of `TauCeti.trigHyperMode`. -/
noncomputable def trigHyperModeDeriv4 (c1 c2 μ x₀ x : ℝ) : ℝ :=
  μ ^ 4 * (c1 * Real.sin (μ * (x - x₀)) + c2 * Real.sinh (μ * (x - x₀)))

theorem trigHyperMode_def (c1 c2 μ x₀ x : ℝ) :
    trigHyperMode c1 c2 μ x₀ x =
      c1 * Real.sin (μ * (x - x₀)) + c2 * Real.sinh (μ * (x - x₀)) := (rfl)

theorem trigHyperModeDeriv1_def (c1 c2 μ x₀ x : ℝ) :
    trigHyperModeDeriv1 c1 c2 μ x₀ x =
      μ * (c1 * Real.cos (μ * (x - x₀)) + c2 * Real.cosh (μ * (x - x₀))) := (rfl)

theorem trigHyperModeDeriv2_def (c1 c2 μ x₀ x : ℝ) :
    trigHyperModeDeriv2 c1 c2 μ x₀ x =
      μ ^ 2 * (-c1 * Real.sin (μ * (x - x₀)) + c2 * Real.sinh (μ * (x - x₀))) := (rfl)

theorem trigHyperModeDeriv3_def (c1 c2 μ x₀ x : ℝ) :
    trigHyperModeDeriv3 c1 c2 μ x₀ x =
      μ ^ 3 * (-c1 * Real.cos (μ * (x - x₀)) + c2 * Real.cosh (μ * (x - x₀))) := (rfl)

theorem trigHyperModeDeriv4_def (c1 c2 μ x₀ x : ℝ) :
    trigHyperModeDeriv4 c1 c2 μ x₀ x =
      μ ^ 4 * (c1 * Real.sin (μ * (x - x₀)) + c2 * Real.sinh (μ * (x - x₀))) := (rfl)

/-- Fourth-order eigenvalue ODE `u'''' = μ⁴ u` for `TauCeti.trigHyperMode`. -/
@[simp, grind =] theorem trigHyperModeDeriv4_eq (c1 c2 μ x₀ x : ℝ) :
    trigHyperModeDeriv4 c1 c2 μ x₀ x = μ ^ 4 * trigHyperMode c1 c2 μ x₀ x := (rfl)

@[simp, grind =] theorem trigHyperMode_self (c1 c2 μ x₀ : ℝ) :
    trigHyperMode c1 c2 μ x₀ x₀ = 0 := by simp [trigHyperMode_def]

@[simp, grind =] theorem trigHyperModeDeriv1_self (c1 c2 μ x₀ : ℝ) :
    trigHyperModeDeriv1 c1 c2 μ x₀ x₀ = μ * (c1 + c2) := by simp [trigHyperModeDeriv1_def]

@[simp, grind =] theorem trigHyperModeDeriv2_self (c1 c2 μ x₀ : ℝ) :
    trigHyperModeDeriv2 c1 c2 μ x₀ x₀ = 0 := by simp [trigHyperModeDeriv2_def]

@[simp, grind =] theorem trigHyperModeDeriv3_self (c1 c2 μ x₀ : ℝ) :
    trigHyperModeDeriv3 c1 c2 μ x₀ x₀ = μ ^ 3 * (-c1 + c2) := by simp [trigHyperModeDeriv3_def]

/-- Fourth derivative of `trigHyperMode` vanishes at the reference point $x_0$. -/
theorem trigHyperModeDeriv4_self (c1 c2 μ x₀ : ℝ) :
    trigHyperModeDeriv4 c1 c2 μ x₀ x₀ = 0 := by simp

private theorem hasDerivAt_affine_mul (μ x₀ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ μ * (t - x₀)) μ x := by
  have h := ((hasDerivAt_id x).sub_const x₀).const_mul μ; simpa only [id_eq, mul_one] using h

/-- First derivative identity for `TauCeti.trigHyperMode`. -/
theorem hasDerivAt_trigHyperMode (c1 c2 μ x₀ x : ℝ) :
    HasDerivAt (trigHyperMode c1 c2 μ x₀) (trigHyperModeDeriv1 c1 c2 μ x₀ x) x := by
  have harg := hasDerivAt_affine_mul μ x₀ x
  exact (((Real.hasDerivAt_sin _).comp x harg).const_mul c1 |>.add
    (((Real.hasDerivAt_sinh _).comp x harg).const_mul c2)).congr_deriv
    (by simp only [trigHyperModeDeriv1_def]; ring)

/-- Second derivative identity for `TauCeti.trigHyperMode`. -/
theorem hasDerivAt_trigHyperModeDeriv1 (c1 c2 μ x₀ x : ℝ) :
    HasDerivAt (trigHyperModeDeriv1 c1 c2 μ x₀) (trigHyperModeDeriv2 c1 c2 μ x₀ x) x := by
  have harg := hasDerivAt_affine_mul μ x₀ x
  exact ((((Real.hasDerivAt_cos _).comp x harg).const_mul c1 |>.add
    (((Real.hasDerivAt_cosh _).comp x harg).const_mul c2)).const_mul μ).congr_deriv
    (by simp only [trigHyperModeDeriv2_def]; ring)

/-- Third derivative identity for `TauCeti.trigHyperMode`. -/
theorem hasDerivAt_trigHyperModeDeriv2 (c1 c2 μ x₀ x : ℝ) :
    HasDerivAt (trigHyperModeDeriv2 c1 c2 μ x₀) (trigHyperModeDeriv3 c1 c2 μ x₀ x) x := by
  have harg := hasDerivAt_affine_mul μ x₀ x
  exact ((((Real.hasDerivAt_sin _).comp x harg).const_mul (-c1) |>.add
    (((Real.hasDerivAt_sinh _).comp x harg).const_mul c2)).const_mul (μ ^ 2)).congr_deriv
    (by simp only [trigHyperModeDeriv3_def]; ring)

/-- Fourth derivative identity for `TauCeti.trigHyperMode`. -/
theorem hasDerivAt_trigHyperModeDeriv3 (c1 c2 μ x₀ x : ℝ) :
    HasDerivAt (trigHyperModeDeriv3 c1 c2 μ x₀) (trigHyperModeDeriv4 c1 c2 μ x₀ x) x := by
  have harg := hasDerivAt_affine_mul μ x₀ x
  exact ((((Real.hasDerivAt_cos _).comp x harg).const_mul (-c1) |>.add
    (((Real.hasDerivAt_cosh _).comp x harg).const_mul c2)).const_mul (μ ^ 3)).congr_deriv
    (by simp only [trigHyperModeDeriv4_def]; ring)

/-- Continuity of `TauCeti.trigHyperModeDeriv4`. -/
theorem continuous_trigHyperModeDeriv4 (c1 c2 μ x₀ : ℝ) :
    Continuous (trigHyperModeDeriv4 c1 c2 μ x₀) :=
  continuous_const.mul (continuous_iff_continuousAt.2 fun x ↦
    (hasDerivAt_trigHyperMode c1 c2 μ x₀ x).continuousAt)

/-- Piecewise trigonometric-hyperbolic eigenmode on `[0, b]` glued across `c`, with left branch
anchored at `0` (`c1, c2`) and right branch anchored at `b` (`b1, b2`). -/
noncomputable def piecewiseTrigHyperMode (c1 c2 b1 b2 μ c b : ℝ) : PiecewiseC4 where
  val x := if x ≤ c then trigHyperMode c1 c2 μ 0 x else trigHyperMode b1 b2 μ b x
  deriv1 x := if x ≤ c then trigHyperModeDeriv1 c1 c2 μ 0 x else trigHyperModeDeriv1 b1 b2 μ b x
  deriv2 x := if x ≤ c then trigHyperModeDeriv2 c1 c2 μ 0 x else trigHyperModeDeriv2 b1 b2 μ b x
  deriv3L := trigHyperModeDeriv3 c1 c2 μ 0
  deriv3R := trigHyperModeDeriv3 b1 b2 μ b
  deriv4L := trigHyperModeDeriv4 c1 c2 μ 0
  deriv4R := trigHyperModeDeriv4 b1 b2 μ b

@[simp, grind =] theorem piecewiseTrigHyperMode_val_of_le (c1 c2 b1 b2 μ c b : ℝ) {x : ℝ}
    (hx : x ≤ c) :
    (piecewiseTrigHyperMode c1 c2 b1 b2 μ c b).val x = trigHyperMode c1 c2 μ 0 x := by
  simp [piecewiseTrigHyperMode, hx]

@[simp, grind =] theorem piecewiseTrigHyperMode_val_of_gt (c1 c2 b1 b2 μ c b : ℝ) {x : ℝ}
    (hx : c < x) :
    (piecewiseTrigHyperMode c1 c2 b1 b2 μ c b).val x = trigHyperMode b1 b2 μ b x := by
  simp [piecewiseTrigHyperMode, not_le_of_gt hx]

@[simp, grind =] theorem piecewiseTrigHyperMode_deriv2_of_le (c1 c2 b1 b2 μ c b : ℝ) {x : ℝ}
    (hx : x ≤ c) :
    (piecewiseTrigHyperMode c1 c2 b1 b2 μ c b).deriv2 x = trigHyperModeDeriv2 c1 c2 μ 0 x := by
  simp [piecewiseTrigHyperMode, hx]

@[simp, grind =] theorem piecewiseTrigHyperMode_deriv2_of_gt (c1 c2 b1 b2 μ c b : ℝ) {x : ℝ}
    (hx : c < x) :
    (piecewiseTrigHyperMode c1 c2 b1 b2 μ c b).deriv2 x = trigHyperModeDeriv2 b1 b2 μ b x := by
  simp [piecewiseTrigHyperMode, not_le_of_gt hx]

/-- Fourth-order eigenvalue ODE for `TauCeti.piecewiseTrigHyperMode` at every `x : ℝ`. -/
@[simp, grind =] theorem fourthDerivAt_piecewiseTrigHyperMode (c1 c2 b1 b2 μ c b x : ℝ) :
    (piecewiseTrigHyperMode c1 c2 b1 b2 μ c b).fourthDerivAt c x =
      μ ^ 4 * (piecewiseTrigHyperMode c1 c2 b1 b2 μ c b).val x := by
  by_cases hx : x ≤ c
  · simp [piecewiseTrigHyperMode, hx]
  · simp [PiecewiseC4.fourthDerivAt_of_gt _ (lt_of_not_ge hx), piecewiseTrigHyperMode, hx]

/-- Shear jump of `TauCeti.piecewiseTrigHyperMode` at the interface `c`. -/
@[simp, grind =] theorem shearJump_piecewiseTrigHyperMode (c1 c2 b1 b2 μ c b : ℝ) :
    (piecewiseTrigHyperMode c1 c2 b1 b2 μ c b).shearJump c =
      trigHyperModeDeriv3 b1 b2 μ b c - trigHyperModeDeriv3 c1 c2 μ 0 c := (rfl)

private theorem hasDerivAt_piecewise_ite {fL fL' fR fR' : ℝ → ℝ} {c : ℝ}
    (hfL : ∀ x, HasDerivAt fL (fL' x) x) (hfR : ∀ x, HasDerivAt fR (fR' x) x)
    (hval : fL c = fR c) (hder : fL' c = fR' c) (x : ℝ) :
    HasDerivAt (fun t ↦ if t ≤ c then fL t else fR t) (if x ≤ c then fL' x else fR' x) x := by
  rcases lt_trichotomy x c with hlt | hEq | hgt
  · rw [ite_eq_left_iff.2 fun h ↦ absurd hlt.le h]
    exact (hfL x).congr_of_eventuallyEq (by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      exact ite_eq_left_iff.2 fun h ↦ absurd (le_of_lt ht) h)
  · subst hEq
    rw [ite_eq_left_iff.2 fun h ↦ absurd le_rfl h, ← hasDerivWithinAt_univ,
      ← Iic_union_Ici (a := x)]
    have hL : HasDerivWithinAt (fun t ↦ if t ≤ x then fL t else fR t) (fL' x) (Iic x) x :=
      (hfL x).hasDerivWithinAt.congr (fun t (ht : t ≤ x) ↦ by simp [ht]) (by simp)
    have hR : HasDerivWithinAt (fun t ↦ if t ≤ x then fL t else fR t) (fL' x) (Ici x) x := by
      rw [hder]
      refine (hfR x).hasDerivWithinAt.congr (fun t (ht : x ≤ t) ↦ ?_) (by simp [hval])
      rcases eq_or_lt_of_le ht with rfl | hxt
      · simp [hval]
      · simp [not_le_of_gt hxt]
    exact hL.union hR
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h (not_le_of_gt hgt)]
    exact (hfR x).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      exact ite_eq_right_iff.2 fun h ↦ absurd h (not_le_of_gt ht))

private theorem hasDerivWithinAt_piecewise_ite_left {fL fL' fR : ℝ → ℝ} {a c : ℝ} (hac : a ≤ c)
    (hfL : ∀ x, HasDerivAt fL (fL' x) x) :
    ∀ x ∈ uIcc a c, HasDerivWithinAt (fun t ↦ if t ≤ c then fL t else fR t) (fL' x) (uIcc a c) x :=
  fun x hx ↦ by
    rw [uIcc_of_le hac] at hx ⊢
    exact (hfL x).hasDerivWithinAt.congr (fun t ht ↦ by simp [ht.2]) (by simp [hx.2])

private theorem hasDerivWithinAt_piecewise_ite_right {fL fR fR' : ℝ → ℝ} {c b : ℝ} (hcb : c ≤ b)
    (hfR : ∀ x, HasDerivAt fR (fR' x) x) (hval : fL c = fR c) :
    ∀ x ∈ uIcc c b, HasDerivWithinAt (fun t ↦ if t ≤ c then fL t else fR t) (fR' x) (uIcc c b) x :=
  fun x hx ↦ by
    rw [uIcc_of_le hcb] at hx ⊢
    have heq : ∀ t ∈ Icc c b, (if t ≤ c then fL t else fR t) = fR t := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | hct
      · simp [hval]
      · simp [not_le_of_gt hct]
    exact (hfR x).hasDerivWithinAt.congr heq (heq x hx)

/-- Piecewise `C⁴` regularity of `TauCeti.piecewiseTrigHyperMode` on `(0, c, b)` (`0 ≤ c ≤ b`)
whenever the `C²`-gluing equations for `val`, `deriv1`, and `deriv2` hold at `c`. -/
theorem isPiecewiseC4On_piecewiseTrigHyperMode {c1 c2 b1 b2 μ c b : ℝ}
    (h0c : 0 ≤ c) (hcb : c ≤ b)
    (hval : trigHyperMode c1 c2 μ 0 c = trigHyperMode b1 b2 μ b c)
    (hd1 : trigHyperModeDeriv1 c1 c2 μ 0 c = trigHyperModeDeriv1 b1 b2 μ b c)
    (hd2 : trigHyperModeDeriv2 c1 c2 μ 0 c = trigHyperModeDeriv2 b1 b2 μ b c) :
    IsPiecewiseC4On 0 c b (piecewiseTrigHyperMode c1 c2 b1 b2 μ c b) :=
  ⟨fun x _ ↦ (hasDerivAt_piecewise_ite (hasDerivAt_trigHyperMode c1 c2 μ 0)
      (hasDerivAt_trigHyperMode b1 b2 μ b) hval hd1 x).hasDerivWithinAt,
   fun x _ ↦ (hasDerivAt_piecewise_ite (hasDerivAt_trigHyperModeDeriv1 c1 c2 μ 0)
      (hasDerivAt_trigHyperModeDeriv1 b1 b2 μ b) hd1 hd2 x).hasDerivWithinAt,
   hasDerivWithinAt_piecewise_ite_left h0c (hasDerivAt_trigHyperModeDeriv2 c1 c2 μ 0),
   hasDerivWithinAt_piecewise_ite_right hcb (hasDerivAt_trigHyperModeDeriv2 b1 b2 μ b) hd2,
   fun x _ ↦ (hasDerivAt_trigHyperModeDeriv3 c1 c2 μ 0 x).hasDerivWithinAt,
   fun x _ ↦ (hasDerivAt_trigHyperModeDeriv3 b1 b2 μ b x).hasDerivWithinAt,
   (continuous_trigHyperModeDeriv4 c1 c2 μ 0).continuousOn,
   (continuous_trigHyperModeDeriv4 b1 b2 μ b).continuousOn⟩

/-- Hinged boundary conditions for `TauCeti.piecewiseTrigHyperMode` on `[0, b]` (`0 ≤ c < b`). -/
theorem isHingedOn_piecewiseTrigHyperMode {c1 c2 b1 b2 μ c b : ℝ} (h0c : 0 ≤ c) (hcb : c < b) :
    IsHingedOn 0 b (piecewiseTrigHyperMode c1 c2 b1 b2 μ c b) :=
  ⟨by simp [piecewiseTrigHyperMode_val_of_le _ _ _ _ _ _ _ h0c],
   by simp [piecewiseTrigHyperMode_val_of_gt _ _ _ _ _ _ _ hcb],
   by simp [piecewiseTrigHyperMode_deriv2_of_le _ _ _ _ _ _ _ h0c],
   by simp [piecewiseTrigHyperMode_deriv2_of_gt _ _ _ _ _ _ _ hcb]⟩

end TrigHyperModes

/-! ### Non-vacuity and shear-jump sharpness witnesses -/

section Witnesses

/-- Smooth nonzero hinged witness on `[0, 1]` with interface `1 / 2`: `u(x) = sin (π x)` has
`u(1 / 2) = 1`, `u.shearJump (1 / 2) = 0`, and `u.fourthDerivAt (1 / 2) x = π ^ 4 * u.val x`. -/
theorem exists_smooth_hinged_piecewiseC4_witness :
    ∃ u : PiecewiseC4,
      IsPiecewiseC4On 0 (1 / 2) 1 u ∧ IsHingedOn 0 1 u ∧
      u.val (1 / 2) = 1 ∧ u.shearJump (1 / 2) = 0 ∧
      ∀ x, u.fourthDerivAt (1 / 2) x = Real.pi ^ 4 * u.val x := by
  let u : PiecewiseC4 := PiecewiseC4.ofSmooth (trigHyperMode 1 0 Real.pi 0)
    (trigHyperModeDeriv1 1 0 Real.pi 0) (trigHyperModeDeriv2 1 0 Real.pi 0)
    (trigHyperModeDeriv3 1 0 Real.pi 0) (trigHyperModeDeriv4 1 0 Real.pi 0)
  have hu : IsPiecewiseC4On 0 (1 / 2) 1 u :=
    isPiecewiseC4On_ofSmooth (by norm_num) (by norm_num)
      (fun x _ ↦ hasDerivAt_trigHyperMode 1 0 Real.pi 0 x)
      (fun x _ ↦ hasDerivAt_trigHyperModeDeriv1 1 0 Real.pi 0 x)
      (fun x _ ↦ hasDerivAt_trigHyperModeDeriv2 1 0 Real.pi 0 x)
      (fun x _ ↦ hasDerivAt_trigHyperModeDeriv3 1 0 Real.pi 0 x)
      (continuous_trigHyperModeDeriv4 1 0 Real.pi 0).continuousOn
  have hh : IsHingedOn 0 1 u :=
    ⟨by simp [u], by simp [u, trigHyperMode_def], by simp [u], by simp [u, trigHyperModeDeriv2_def]⟩
  have hmid : u.val (1 / 2) = 1 := by
    simp only [u, PiecewiseC4.ofSmooth_val, trigHyperMode_def, sub_zero, one_mul, zero_mul,
      add_zero]
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  exact ⟨u, hu, hh, hmid, PiecewiseC4.shearJump_ofSmooth _ _ _ _ _ _, fun x ↦ by simp [u]⟩

/-- Shear-jump sharpness witness on `[0, 1]` with interface `1 / 2`: the symmetric `C²`-glued
piecewise cubic spline `(3 / 4) x - x³` on `[0, 1 / 2]` and `(3 / 4)(1 - x) - (1 - x)³` on
`(1 / 2, 1]` has `u.fourthDerivAt (1 / 2) = 0`, `u.shearJump (1 / 2) = 12`, and
`∫ x in 0..1, (u'' x)² = 3 ≠ 0`, proving the shear-jump term in hinged IBP is essential. -/
theorem exists_hinged_piecewiseC4_shearJump_witness :
    ∃ u : PiecewiseC4,
      IsPiecewiseC4On 0 (1 / 2) 1 u ∧ IsHingedOn 0 1 u ∧
      u.shearJump (1 / 2) = 12 ∧ (∀ x, u.fourthDerivAt (1 / 2) x = 0) ∧
      (∫ x in (0 : ℝ)..1, u.deriv2 x * u.deriv2 x) = 3 ∧
      (∫ x in (0 : ℝ)..1, u.deriv2 x * u.deriv2 x) ≠
        ∫ x in (0 : ℝ)..1, u.fourthDerivAt (1 / 2) x * u.val x := by
  let pL : ℝ → ℝ := fun x ↦ (3 / 4 : ℝ) * x - x ^ 3
  let pL1 : ℝ → ℝ := fun x ↦ (3 / 4 : ℝ) - 3 * x ^ 2
  let pL2 : ℝ → ℝ := fun x ↦ -6 * x
  let pR : ℝ → ℝ := fun x ↦ (3 / 4 : ℝ) * (1 - x) - (1 - x) ^ 3
  let pR1 : ℝ → ℝ := fun x ↦ -((3 / 4 : ℝ) - 3 * (1 - x) ^ 2)
  let pR2 : ℝ → ℝ := fun x ↦ -6 * (1 - x)
  have h1sub : ∀ x, HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := fun x ↦
    ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).congr_deriv (by norm_num)
  have hpL : ∀ x, HasDerivAt pL (pL1 x) x := fun x ↦
    (((hasDerivAt_id x).const_mul (3 / 4 : ℝ)).sub (hasDerivAt_pow 3 x)).congr_deriv
      (by simp only [pL1]; norm_num)
  have hpL1 : ∀ x, HasDerivAt pL1 (pL2 x) x := fun x ↦
    ((hasDerivAt_const x (3 / 4 : ℝ)).sub ((hasDerivAt_pow 2 x).const_mul 3)).congr_deriv
      (by simp only [pL2]; norm_num; ring)
  have hpL2 : ∀ x, HasDerivAt pL2 (-6) x := fun x ↦ by
    have h := (hasDerivAt_id x).const_mul (-6 : ℝ); simpa only [pL2, id_eq, mul_one] using h
  have hpR : ∀ x, HasDerivAt pR (pR1 x) x := fun x ↦
    (((h1sub x).const_mul (3 / 4 : ℝ)).sub ((h1sub x).pow 3)).congr_deriv
      (by simp only [pR1]; norm_num; ring)
  have hpR1 : ∀ x, HasDerivAt pR1 (pR2 x) x := fun x ↦
    (((hasDerivAt_const x (3 / 4 : ℝ)).sub (((h1sub x).pow 2).const_mul 3)).neg).congr_deriv
      (by simp only [pR2]; norm_num; ring)
  have hpR2 : ∀ x, HasDerivAt pR2 6 x := fun x ↦
    ((h1sub x).const_mul (-6 : ℝ)).congr_deriv (by norm_num)
  let u : PiecewiseC4 :=
    ⟨fun x ↦ if x ≤ (1 / 2 : ℝ) then pL x else pR x,
     fun x ↦ if x ≤ (1 / 2 : ℝ) then pL1 x else pR1 x,
     fun x ↦ if x ≤ (1 / 2 : ℝ) then pL2 x else pR2 x, fun _ ↦ -6, fun _ ↦ 6, 0, 0⟩
  have hu : IsPiecewiseC4On 0 (1 / 2) 1 u :=
    ⟨fun x _ ↦ (hasDerivAt_piecewise_ite hpL hpR (by norm_num [pL, pR])
        (by norm_num [pL1, pR1]) x).hasDerivWithinAt,
     fun x _ ↦ (hasDerivAt_piecewise_ite hpL1 hpR1 (by norm_num [pL1, pR1])
        (by norm_num [pL2, pR2]) x).hasDerivWithinAt,
     hasDerivWithinAt_piecewise_ite_left (by norm_num) hpL2,
     hasDerivWithinAt_piecewise_ite_right (by norm_num) hpR2 (by norm_num [pL2, pR2]),
     fun x _ ↦ hasDerivWithinAt_const x _ (-6 : ℝ), fun x _ ↦ hasDerivWithinAt_const x _ (6 : ℝ),
     continuousOn_const, continuousOn_const⟩
  have hh : IsHingedOn 0 1 u := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [u, pL, pR, pL2, pR2] <;> norm_num
  have hjump : u.shearJump (1 / 2) = 12 := by simp [PiecewiseC4.shearJump_def, u]; norm_num
  have hd4 : ∀ x, u.fourthDerivAt (1 / 2) x = 0 := fun x ↦ by
    simp [PiecewiseC4.fourthDerivAt_def, u]
  have hibp := hu.integral_deriv2_mul_eq_of_isHingedOn (by norm_num) (by norm_num) hh hu.1 hu.2.1
    hu.intervalIntegrable_deriv2 hh.1 hh.2.1
  have hval_mid : u.val (1 / 2) = 1 / 4 := by simp [u, pL]; norm_num
  have hzero_int : (∫ x in (0 : ℝ)..1, u.fourthDerivAt (1 / 2) x * u.val x) = 0 := by
    simp_rw [hd4, zero_mul]; exact intervalIntegral.integral_zero
  have hentry : (∫ x in (0 : ℝ)..1, u.deriv2 x * u.deriv2 x) = 3 := by
    rw [hibp, hjump, hval_mid, hzero_int]; norm_num
  exact ⟨u, hu, hh, hjump, hd4, hentry, by rw [hentry, hzero_int]; norm_num⟩

/-- Negative witnesses showing `IsPiecewiseC4On` and `IsHingedOn` are non-tautological. -/
theorem exists_not_isPiecewiseC4On_and_not_isHingedOn :
    (∃ u : PiecewiseC4, ¬ IsPiecewiseC4On 0 (1 / 2) 1 u) ∧
      (∃ u : PiecewiseC4, IsPiecewiseC4On 0 (1 / 2) 1 u ∧ ¬ IsHingedOn 0 1 u) := by
  constructor
  · refine ⟨⟨0, fun _ ↦ 1, 0, 0, 0, 0, 0⟩, fun h ↦ ?_⟩
    have hmid : (1 / 2 : ℝ) ∈ uIcc (0 : ℝ) 1 := by rw [uIcc_of_le zero_le_one]; norm_num
    have hd1 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 1 (1 / 2) := (h.1 (1 / 2) hmid).hasDerivAt
      (by rw [uIcc_of_le zero_le_one]; exact Icc_mem_nhds (by norm_num) (by norm_num))
    have h01 := hd1.unique (hasDerivAt_const (1 / 2 : ℝ) (0 : ℝ)); norm_num at h01
  · let u : PiecewiseC4 := PiecewiseC4.ofSmooth (fun _ ↦ 1) 0 0 0 0
    refine ⟨u, isPiecewiseC4On_ofSmooth (by norm_num) (by norm_num)
      (fun x _ ↦ hasDerivAt_const x 1) (fun x _ ↦ hasDerivAt_const x 0)
      (fun x _ ↦ hasDerivAt_const x 0) (fun x _ ↦ hasDerivAt_const x 0)
      continuousOn_const, fun h ↦ by have h0 := h.1; simp [u] at h0⟩

end Witnesses

end TauCeti
