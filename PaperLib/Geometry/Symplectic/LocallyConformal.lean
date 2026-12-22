module

public import PaperLib.Geometry.Manifold.CartanCalculus
public import PaperLib.Geometry.Symplectic.ConformalDynamics
public import Mathlib.Basic.Real.Basic
public import TauCeti.Geometry.Manifold.DeRham.Torus
public import TauCeti.Geometry.Manifold.DeRham.Witten
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville

import Mathlib.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Geometry.Manifold.DeRham.DegreeZero
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Interior
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc

/-!
# Lichnerowicz Differential and Locally Conformal Symplectic Geometry

On a smooth manifold `M` modeled on a real normed space `E`, any smooth real one-form
`η : SmoothForm I M ℝ 1` defines the twisted exterior (Lichnerowicz / Lee) differential

`d_η α = dα - η ∧ α`

(`TauCeti.SmoothForm.lichnerowiczDerivₗ`). This module develops the Lichnerowicz calculus and the
foundations of locally conformal symplectic (LCS) geometry directly on `TauCeti` smooth differential
forms, vector fields, and cotangent bundles:

1. **Lichnerowicz differential**: `TauCeti.SmoothForm.lichnerowiczDerivₗ`, its square identity
   `d_η (d_η α) = - (dη) ∧ α` (`TauCeti.SmoothForm.lichnerowiczDerivₗ_lichnerowiczDerivₗ`),
   equivalence of `d_η² = 0` with closedness of `η`
   (`TauCeti.SmoothForm.lichnerowiczDerivₗ_sq_zero_iff_isClosed`), conformal gauge invariance
   `d_{η + df} α = e^f d_η (e^{-f} α)` (`TauCeti.SmoothForm.lichnerowiczDerivₗ_add_mextDeriv`),
   and the modified Cartan magic formula `L_X α = d_η (ι_X α) + ι_X (d_η α) + η(X) α`
   (`TauCeti.SmoothForm.lieDeriv_eq_lichnerowiczDeriv_interior_add`).
2. **Locally conformal symplectic structures and LCS vector fields**:
   `TauCeti.SmoothTwoForm.IsLocallyConformalSymplectic` (closed Lee form `η`, fiberwise
   nondegenerate two-form `ω`, and `d_η ω = 0`), specialization to symplectic forms at `η = 0`,
   conformal gauge equivalence under `(η, ω) ↦ (η + df, e^f ω)`, LCS vector fields
   `IsLCSVectorFieldWith` / `IsLCSVectorField`, and on preconnected manifolds the equivalence
   between LCS vector fields and the existence of a constant `c : ℝ` with `d_η (ι_X ω) = c • ω`
   (`TauCeti.SmoothTwoForm.isLCSVectorFieldWith_iff_exists_const`,
   `TauCeti.SmoothTwoForm.isLCSVectorField_iff_exists_const`).
3. **Exact LCS structures on cotangent bundles**: the twisted symplectic form
   `ω_η = - d_η λ = ω_can + η ∧ λ` (`TauCeti.CotangentBundle.twistedSymplecticForm`), closedness
   under `d_η` when `η` is closed, proof that `(π^* η₀, ω_{π^* η₀})` is an LCS structure on
   `T*M` for any closed one-form `η₀` on `M` (using Hahn--Banach in all dimensions without finite
   dimensionality), and a genuine non-exact LCS witness on the cotangent bundle of the circle
   `T*(AddCircle 1)` using the pulled-back time form.

## Main declarations

- `TauCeti.SmoothForm.lichnerowiczDerivₗ`, `TauCeti.SmoothForm.lichnerowiczDerivₗ_def`,
  `TauCeti.SmoothForm.lichnerowiczDerivₗ_apply`,
  `TauCeti.SmoothForm.lichnerowiczDerivₗ_zero_oneForm`,
  `TauCeti.SmoothForm.lichnerowiczDerivₗ_ofFunction_apply`.
- `TauCeti.SmoothForm.lichnerowiczDerivₗ_lichnerowiczDerivₗ_apply`,
  `TauCeti.SmoothForm.lichnerowiczDerivₗ_lichnerowiczDerivₗ`,
  `TauCeti.SmoothForm.lichnerowiczDerivₗ_comp_lichnerowiczDerivₗ_of_isClosed`,
  `TauCeti.SmoothForm.lichnerowiczDerivₗ_comp_lichnerowiczDerivₗ_zero_iff_isClosed`,
  `TauCeti.SmoothForm.lichnerowiczDerivₗ_sq_zero_iff_isClosed`.
- `TauCeti.SmoothForm.lichnerowiczDerivₗ_add_mextDeriv`,
  `TauCeti.SmoothForm.lichnerowiczDerivₗ_add_mextDeriv_eq_zero_iff`,
  `TauCeti.SmoothForm.lichnerowiczDerivₗ_mextDeriv_eq_zero_iff_isClosed`.
- `TauCeti.SmoothForm.lieDeriv_eq_lichnerowiczDeriv_interior_add`,
  `TauCeti.SmoothForm.lieDeriv_zero_eq_interior_lichnerowiczDeriv_add`.
- `TauCeti.SmoothTwoForm.IsLocallyConformalSymplectic`,
  `TauCeti.SmoothTwoForm.isLocallyConformalSymplectic_zero_iff`,
  `TauCeti.SmoothTwoForm.isLocallyConformalSymplectic_gauge_iff`,
  `TauCeti.SmoothTwoForm.isLocallyConformalSymplectic_mextDeriv_iff`.
- `TauCeti.SmoothTwoForm.IsLCSVectorFieldWith`, `TauCeti.SmoothTwoForm.IsLCSVectorField`,
  `TauCeti.SmoothTwoForm.isLCSVectorFieldWith_iff_exists_const`,
  `TauCeti.SmoothTwoForm.isLCSVectorField_iff_exists_const`,
  `TauCeti.SmoothTwoForm.isLCSVectorFieldWith_zero_iff`.
- `TauCeti.CotangentBundle.twistedSymplecticForm`,
  `TauCeti.CotangentBundle.twistedSymplecticForm_eq_symplecticForm_add_wedge`,
  `TauCeti.CotangentBundle.lichnerowiczDeriv_twistedSymplecticForm_eq_zero`,
  `TauCeti.CotangentBundle.isLocallyConformalSymplectic_twistedSymplecticForm_mpullback_proj`,
  `TauCeti.CotangentBundle.exists_isLocallyConformalSymplectic_notMem_exactForms_circle`.

## References

* Bernhard Albach, Jean-François Barraud, Misha Bialy, Johanna Bimmermann, Ana Chávez Cáliz, et
  al., *Open problems in billiards and quantitative symplectic geometry*, arXiv:2602.12896
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Bundle TauCeti
open scoped ContDiff Manifold

/-! ### Lichnerowicz / Lee differential -/

namespace TauCeti.SmoothForm

section LichnerowiczDeriv

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **The Lichnerowicz (Lee) differential** associated to a smooth real one-form `η`, defined by
`d_η α = dα - η ∧ α` on smooth `k`-forms. -/
def lichnerowiczDerivₗ (η : SmoothForm I M ℝ 1) (k : ℕ) :
    SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ (k + 1) :=
  mextDerivₗ I k -
    (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
      (show 1 + k = k + 1 by omega)).toLinearMap ∘ₗ SmoothForm.wedge η

/-- Defining formula for the Lichnerowicz differential: `d_η α = dα - η ∧ α`. -/
theorem lichnerowiczDerivₗ_def (η : SmoothForm I M ℝ 1) (k : ℕ) (α : SmoothForm I M ℝ k) :
    lichnerowiczDerivₗ η k α =
      mextDerivₗ I k α -
        LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
          (show 1 + k = k + 1 by omega) (SmoothForm.wedge η α) :=
  rfl

/-- Pointwise evaluation formula for `lichnerowiczDerivₗ η k α`. -/
@[simp, grind =]
theorem lichnerowiczDerivₗ_apply (η : SmoothForm I M ℝ 1) {k : ℕ} (α : SmoothForm I M ℝ k)
    (x : M) (v : Fin (k + 1) → TangentSpace I x) :
    (lichnerowiczDerivₗ η k α).val x v =
      mextDeriv α.val x v -
        (SmoothForm.wedge η α).val x (v ∘ Fin.cast (show 1 + k = k + 1 by omega)) := by
  rw [lichnerowiczDerivₗ_def]
  change (mextDerivₗ I k α).val x v -
    (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
      (show 1 + k = k + 1 by omega) (SmoothForm.wedge η α)).val x v = _
  rw [mextDerivₗ_apply, SmoothForm.cast_apply]

/-- For the zero one-form `η = 0`, the Lichnerowicz differential reduces to the ordinary exterior
derivative `d`. -/
@[simp, grind =]
theorem lichnerowiczDerivₗ_zero_oneForm (k : ℕ) :
    lichnerowiczDerivₗ (0 : SmoothForm I M ℝ 1) k = mextDerivₗ I k := by
  ext α : 1
  rw [lichnerowiczDerivₗ_def, map_zero, LinearMap.zero_apply, map_zero, sub_zero]

/-- On a smooth function `f` viewed as a `0`-form, `(d_η f)_x(v) = (df)_x(v) - f(x) η_x(v)`. -/
theorem lichnerowiczDerivₗ_ofFunction_apply (η : SmoothForm I M ℝ 1) (f : C^∞⟮I, M; ℝ⟯)
    (x : M) (v : Fin 1 → TangentSpace I x) :
    (lichnerowiczDerivₗ η 0 (SmoothForm.ofFunction f)).val x v =
      (mextDerivₗ I 0 (SmoothForm.ofFunction f)).val x v - f x * η.val x v := by
  rw [lichnerowiczDerivₗ_apply, mextDerivₗ_apply, SmoothForm.wedge_apply_zero_right,
    SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply, mul_comm, Fin.cast_refl,
    Function.comp_id]

/-- Helper: the exterior wedge of any real one-form with itself vanishes. -/
private theorem wedge_self_oneForm (η : SmoothForm I M ℝ 1) :
    SmoothForm.wedge η η = 0 := by
  apply Subtype.ext
  funext x
  ext v
  have hv : v = ![v 0, v 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hv, SmoothForm.wedge_apply_one_one]
  change η.val x ![v 0] * η.val x ![v 1] - η.val x ![v 1] * η.val x ![v 0] = 0
  ring

/-- **Pointwise square identity for the Lichnerowicz differential**:
`d_η (d_η α) = - (dη) ∧ α` for any smooth one-form `η` and `k`-form `α`. -/
theorem lichnerowiczDerivₗ_lichnerowiczDerivₗ_apply (η : SmoothForm I M ℝ 1) {k : ℕ}
    (α : SmoothForm I M ℝ k) (x : M) (v : Fin (k + 1 + 1) → TangentSpace I x) :
    (lichnerowiczDerivₗ η (k + 1) (lichnerowiczDerivₗ η k α)).val x v =
      -(SmoothForm.wedge (mextDerivₗ I 1 η) α).val x
        (v ∘ Fin.cast (show 2 + k = k + 1 + 1 by omega)) := by
  rw [lichnerowiczDerivₗ_def (k := k + 1), lichnerowiczDerivₗ_def (k := k), map_sub,
    show mextDerivₗ I (k + 1) (mextDerivₗ I k α) = 0 from
      LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I k) α,
    zero_sub, SmoothForm.mextDerivₗ_cast, SmoothForm.mextDerivₗ_wedge, map_sub, map_sub,
    map_add, map_smul, pow_one, neg_one_smul, LinearEquiv.cast_cast, LinearEquiv.cast_cast]
  have hηηα : SmoothForm.wedge η
      (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (show 1 + k = k + 1 by omega) (SmoothForm.wedge η α)) = 0 := by
    apply Subtype.ext
    funext y
    ext u
    have hcast : ∀ (a b : ℕ) (hab : a = b) (φ : SmoothForm I M ℝ a)
        (w : Fin (1 + b) → TangentSpace I y),
        (SmoothForm.wedge η
          (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) hab φ)).val y w =
        (SmoothForm.wedge η φ).val y (w ∘ Fin.cast (congrArg (1 + ·) hab)) := by
      rintro a b rfl φ w
      rfl
    rw [hcast]
    have hassoc := SmoothForm.wedge_assoc_apply η η α y
      (u ∘ Fin.cast (show 1 + 1 + k = 1 + (k + 1) by omega))
    rw [wedge_self_oneForm, map_zero, LinearMap.zero_apply] at hassoc
    exact hassoc.symm
  rw [hηηα, map_zero, sub_zero]
  simp only [sub_eq_add_neg, SmoothForm.neg_toRoughForm, SmoothForm.add_toRoughForm,
    Pi.neg_apply, Pi.add_apply, neg_apply,
    add_apply, SmoothForm.cast_apply]
  set A := (SmoothForm.wedge (mextDerivₗ I 1 η) α).val x
    (v ∘ Fin.cast (show 2 + k = k + 1 + 1 by omega))
  set B := (SmoothForm.wedge η (mextDerivₗ I k α)).val x
    (v ∘ Fin.cast (show 1 + (k + 1) = k + 1 + 1 by omega))
  change -(A + -B) + -B = -A
  ring

/-- **Bundled square identity for the Lichnerowicz differential**:
`d_η (d_η α) = - (dη) ∧ α` (up to canonical degree transport). -/
theorem lichnerowiczDerivₗ_lichnerowiczDerivₗ (η : SmoothForm I M ℝ 1) {k : ℕ}
    (α : SmoothForm I M ℝ k) :
    lichnerowiczDerivₗ η (k + 1) (lichnerowiczDerivₗ η k α) =
      -LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (show 2 + k = k + 1 + 1 by omega) (SmoothForm.wedge (mextDerivₗ I 1 η) α) := by
  apply Subtype.ext
  funext x
  ext v
  rw [lichnerowiczDerivₗ_lichnerowiczDerivₗ_apply]
  change _ = -(LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
    (show 2 + k = k + 1 + 1 by omega) (SmoothForm.wedge (mextDerivₗ I 1 η) α)).val x v
  rw [SmoothForm.cast_apply]

/-- When `η` is closed, the Lichnerowicz differential squares to zero in every degree. -/
theorem lichnerowiczDerivₗ_comp_lichnerowiczDerivₗ_of_isClosed {η : SmoothForm I M ℝ 1}
    (hη : η.IsClosed) (k : ℕ) :
    lichnerowiczDerivₗ η (k + 1) ∘ₗ lichnerowiczDerivₗ η k = 0 := by
  ext α : 1
  rw [LinearMap.comp_apply, LinearMap.zero_apply, lichnerowiczDerivₗ_lichnerowiczDerivₗ,
    (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero η).1 hη, map_zero, LinearMap.zero_apply, map_zero,
    neg_zero]

/-- In degree zero, `d_η ∘ d_η = 0` holds if and only if `η` is closed. -/
theorem lichnerowiczDerivₗ_comp_lichnerowiczDerivₗ_zero_iff_isClosed (η : SmoothForm I M ℝ 1) :
    lichnerowiczDerivₗ η 1 ∘ₗ lichnerowiczDerivₗ η 0 = 0 ↔ η.IsClosed := by
  refine ⟨fun h ↦ ?_, fun hη ↦ lichnerowiczDerivₗ_comp_lichnerowiczDerivₗ_of_isClosed hη 0⟩
  rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero]
  apply Subtype.ext
  funext x
  ext v
  have h1 := congrArg (fun φ : SmoothForm I M ℝ 2 ↦ φ.val x v)
    (LinearMap.congr_fun h (SmoothForm.ofFunction (ContMDiffMap.const 1)))
  rw [LinearMap.comp_apply, LinearMap.zero_apply, lichnerowiczDerivₗ_lichnerowiczDerivₗ_apply,
    SmoothForm.wedge_apply_zero_right, SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply] at h1
  have hconst : (ContMDiffMap.const 1 : C^∞⟮I, M; ℝ⟯) x = 1 := rfl
  simp only [hconst, mul_one, ZeroMemClass.coe_zero, Pi.zero_apply, Fin.cast_refl,
    Function.comp_id] at h1 ⊢
  exact neg_eq_zero.1 h1

/-- The Lichnerowicz differential squares to zero in all degrees if and only if `η` is closed. -/
theorem lichnerowiczDerivₗ_sq_zero_iff_isClosed (η : SmoothForm I M ℝ 1) :
    (∀ k, lichnerowiczDerivₗ η (k + 1) ∘ₗ lichnerowiczDerivₗ η k = 0) ↔ η.IsClosed :=
  ⟨fun h ↦ (lichnerowiczDerivₗ_comp_lichnerowiczDerivₗ_zero_iff_isClosed η).1 (h 0),
    fun hη k ↦ lichnerowiczDerivₗ_comp_lichnerowiczDerivₗ_of_isClosed hη k⟩

/-- **Gauge invariance of the Lichnerowicz differential**:
`d_{η + df} α = e^f d_η (e^{-f} α)`. -/
theorem lichnerowiczDerivₗ_add_mextDeriv (f : C^∞⟮I, M; ℝ⟯) (η : SmoothForm I M ℝ 1) {k : ℕ}
    (α : SmoothForm I M ℝ k) :
    lichnerowiczDerivₗ (η + mextDerivₗ I 0 (SmoothForm.ofFunction f)) k α =
      expSMulEquiv (k + 1) f 1 (lichnerowiczDerivₗ η k (expSMulEquiv k f (-1) α)) := by
  apply Subtype.ext
  funext x
  ext v
  rw [lichnerowiczDerivₗ_apply, coe_expSMulEquiv, smul_apply,
    lichnerowiczDerivₗ_apply, coe_expSMulEquiv, smul_eq_mul]
  rw [mextDeriv_exp_mul_smul (f.contMDiff.mdifferentiableAt (by simp)) (α.mdifferentiableAt x)]
  have hwedge : (SmoothForm.wedge η (expSMulEquiv k f (-1) α)).val x
      (v ∘ Fin.cast (show 1 + k = k + 1 by omega)) =
      Real.exp (-1 * f x) *
        (SmoothForm.wedge η α).val x (v ∘ Fin.cast (show 1 + k = k + 1 by omega)) := by
    rw [SmoothForm.coe_wedge, SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedge_def,
      RoughForm.wedgeWith_apply', RoughForm.wedgeWith_apply', coe_expSMulEquiv,
      ContinuousAlternatingMap.pairedWedge_smul_right, smul_apply,
      smul_eq_mul]
  rw [hwedge, map_add, LinearMap.add_apply]
  have hmul : Real.exp (1 * f x) * Real.exp (-1 * f x) = 1 := by
    rw [← Real.exp_add]
    simp
  have hdf : (SmoothForm.wedge (mextDerivₗ I 0 (SmoothForm.ofFunction f)) α).val x
      (v ∘ Fin.cast (show 1 + k = k + 1 by omega)) =
      (mextDeriv (RoughForm.ofFunction I f)).wedge α.val x
        (v ∘ Fin.cast (show 0 + 1 + k = k + 1 by omega)) := by
    rw [SmoothForm.coe_wedge, mextDerivₗ_apply, SmoothForm.coe_ofFunction]
  change mextDeriv α.val x v -
      ((SmoothForm.wedge η α).val x (v ∘ Fin.cast (show 1 + k = k + 1 by omega)) +
        (SmoothForm.wedge (mextDerivₗ I 0 (SmoothForm.ofFunction f)) α).val x
          (v ∘ Fin.cast (show 1 + k = k + 1 by omega))) =
    Real.exp (1 * f x) *
      (Real.exp (-1 * f x) *
        (mextDeriv α.val x v +
          -1 * (mextDeriv (RoughForm.ofFunction I f)).wedge α.val x
            (v ∘ Fin.cast (show 0 + 1 + k = k + 1 by omega))) -
        Real.exp (-1 * f x) *
          (SmoothForm.wedge η α).val x (v ∘ Fin.cast (show 1 + k = k + 1 by omega)))
  rw [hdf]
  calc
    mextDeriv α.val x v -
        ((SmoothForm.wedge η α).val x (v ∘ Fin.cast (show 1 + k = k + 1 by omega)) +
          (mextDeriv (RoughForm.ofFunction I f)).wedge α.val x
            (v ∘ Fin.cast (show 0 + 1 + k = k + 1 by omega)))
      = (Real.exp (1 * f x) * Real.exp (-1 * f x)) *
          (mextDeriv α.val x v +
            -1 * (mextDeriv (RoughForm.ofFunction I f)).wedge α.val x
              (v ∘ Fin.cast (show 0 + 1 + k = k + 1 by omega)) -
            (SmoothForm.wedge η α).val x (v ∘ Fin.cast (show 1 + k = k + 1 by omega))) := by
        rw [hmul, one_mul]; ring
    _ = Real.exp (1 * f x) *
          (Real.exp (-1 * f x) *
            (mextDeriv α.val x v +
              -1 * (mextDeriv (RoughForm.ofFunction I f)).wedge α.val x
                (v ∘ Fin.cast (show 0 + 1 + k = k + 1 by omega))) -
          Real.exp (-1 * f x) *
            (SmoothForm.wedge η α).val x (v ∘ Fin.cast (show 1 + k = k + 1 by omega))) := by
        ring

/-- Gauge-shifted closedness criterion: `d_{η + df} α = 0 ↔ d_η (e^{-f} α) = 0`. -/
theorem lichnerowiczDerivₗ_add_mextDeriv_eq_zero_iff (f : C^∞⟮I, M; ℝ⟯)
    (η : SmoothForm I M ℝ 1) {k : ℕ} (α : SmoothForm I M ℝ k) :
    lichnerowiczDerivₗ (η + mextDerivₗ I 0 (SmoothForm.ofFunction f)) k α = 0 ↔
      lichnerowiczDerivₗ η k (expSMulEquiv k f (-1) α) = 0 := by
  rw [lichnerowiczDerivₗ_add_mextDeriv, LinearEquiv.map_eq_zero_iff]

/-- Exact Lee form closedness criterion: `d_{df} α = 0 ↔ d (e^{-f} α) = 0`. -/
theorem lichnerowiczDerivₗ_mextDeriv_eq_zero_iff_isClosed (f : C^∞⟮I, M; ℝ⟯) {k : ℕ}
    (α : SmoothForm I M ℝ k) :
    lichnerowiczDerivₗ (mextDerivₗ I 0 (SmoothForm.ofFunction f)) k α = 0 ↔
      (expSMulEquiv k f (-1) α).IsClosed := by
  have h := lichnerowiczDerivₗ_add_mextDeriv_eq_zero_iff f (0 : SmoothForm I M ℝ 1) α
  rw [zero_add, lichnerowiczDerivₗ_zero_oneForm, ← SmoothForm.isClosed_iff_mextDerivₗ_eq_zero] at h
  exact h

end LichnerowiczDeriv

/-! ### Modified Cartan magic formula -/

section ModifiedCartan

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Helper: contracting a `1`-form `η` with `X` recovers the `0`-form of `evalVectorField η X`. -/
private theorem interior_oneForm_apply (η : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (u : Fin 0 → TangentSpace I x) :
    (η.interior X).val x u = evalVectorField η X x := by
  rw [interior_apply, evalVectorField_apply, degreeOneEquiv_apply_apply]
  congr 1
  funext i
  rw [Fin.fin_one_eq_zero i]
  rfl

/-- Helper: `ι_X (η ∧ α) = η(X) • α - η ∧ (ι_X α)` in positive degree. -/
private theorem interior_wedge_oneForm_succ {k : ℕ} (η : SmoothForm I M ℝ 1)
    (α : SmoothForm I M ℝ (k + 1)) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (x : M) (v : Fin (k + 1) → TangentSpace I x) :
    ((LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (show 1 + (k + 1) = k + 1 + 1 by omega) (SmoothForm.wedge η α)).interior X).val x v =
      evalVectorField η X x * α.val x v -
        (SmoothForm.wedge η (α.interior X)).val x (v ∘ Fin.cast (show 1 + k = k + 1 by omega)) := by
  rw [interior_apply, cast_apply]
  have hint := RoughForm.interior_wedge_apply (k := 0) (l := k) X η.val α.val x
    (v ∘ Fin.cast (show 1 + k = k + 1 by omega))
  rw [RoughForm.interior_apply] at hint
  have hveq : (Matrix.vecCons (X x) v ∘ Fin.cast (show 1 + (k + 1) = k + 1 + 1 by omega)) =
      Matrix.vecCons (X x) (v ∘ Fin.cast (show 1 + k = k + 1 by omega)) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  rw [coe_wedge, hveq, hint, pow_one, neg_one_smul]
  have h0 : (RoughForm.interior X η.val).wedge α.val x
      ((v ∘ Fin.cast (show 1 + k = k + 1 by omega)) ∘
        Fin.cast (show 0 + (k + 1) = 1 + k by omega)) =
      evalVectorField η X x * α.val x v := by
    have hη0 : RoughForm.interior X η.val = RoughForm.ofFunction I (evalVectorField η X) := by
      funext y
      ext u
      rw [RoughForm.ofFunction_apply, ← coe_interior, interior_oneForm_apply]
    rw [hη0, RoughForm.ofFunction_wedge_apply]
    congr 2
  rw [h0, coe_wedge, coe_interior, sub_eq_add_neg]

/-- **Modified Cartan magic formula in positive degree**:
`L_X α = d_η (ι_X α) + ι_X (d_η α) + η(X) • α`. -/
theorem lieDeriv_eq_lichnerowiczDeriv_interior_add {k : ℕ} (η : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (α : SmoothForm I M ℝ (k + 1)) :
    lieDeriv X α =
      lichnerowiczDerivₗ η k (α.interior X) +
        (lichnerowiczDerivₗ η (k + 1) α).interior X +
        evalVectorField η X • α := by
  apply Subtype.ext
  funext x
  ext v
  rw [lieDeriv_eq_interior_mextDeriv_add, lichnerowiczDerivₗ_def (k := k + 1), interior_sub]
  change ((mextDerivₗ I (k + 1) α).interior X).val x v + (mextDerivₗ I k (α.interior X)).val x v =
    (lichnerowiczDerivₗ η k (α.interior X)).val x v +
      (((mextDerivₗ I (k + 1) α).interior X).val x v -
        ((LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
          (show 1 + (k + 1) = k + 1 + 1 by omega) (SmoothForm.wedge η α)).interior X).val x v) +
      (evalVectorField η X • α).val x v
  rw [lichnerowiczDerivₗ_apply, mextDerivₗ_apply, smul_contMDiffMap_apply, smul_eq_mul,
    interior_wedge_oneForm_succ]
  ring

/-- **Modified Cartan magic formula in degree zero**:
`L_X α = ι_X (d_η α) + η(X) • α`. -/
theorem lieDeriv_zero_eq_interior_lichnerowiczDeriv_add (η : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (α : SmoothForm I M ℝ 0) :
    lieDeriv X α =
      (lichnerowiczDerivₗ η 0 α).interior X + evalVectorField η X • α := by
  apply Subtype.ext
  funext x
  ext v
  rw [lieDeriv_zero_eq_interior_mextDeriv]
  change ((mextDerivₗ I 0 α).interior X).val x v =
    ((lichnerowiczDerivₗ η 0 α).interior X).val x v + (evalVectorField η X • α).val x v
  rw [interior_apply, interior_apply, lichnerowiczDerivₗ_apply,
    mextDerivₗ_apply, smul_contMDiffMap_apply, smul_eq_mul, wedge_apply_zero_right]
  have h1 : η.val x (Matrix.vecCons (X x) v ∘ Fin.cast (show 1 + 0 = 0 + 1 by omega)) =
      evalVectorField η X x := by
    rw [evalVectorField_apply, degreeOneEquiv_apply_apply]
    congr 1
    funext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  rw [h1, Subsingleton.elim v 0]
  ring

end ModifiedCartan

end TauCeti.SmoothForm

/-! ### Locally conformal symplectic structures and LCS vector fields -/

namespace TauCeti.SmoothTwoForm

open SmoothForm

section LCS

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A pair `(η, σ)` consisting of a smooth one-form `η` (the **Lee form**) and a smooth two-form
`σ` is a **locally conformal symplectic (LCS) structure** on `M` if `η` is closed, `σ` is fiberwise
nondegenerate, and `d_η σ = 0` (i.e., `dσ = η ∧ σ`). -/
structure IsLocallyConformalSymplectic (η : SmoothForm I M ℝ 1) (σ : SmoothTwoForm I M) :
    Prop where
  /-- The Lee one-form `η` is closed. -/
  isClosed_leeForm : η.IsClosed
  /-- The two-form `σ` is fiberwise nondegenerate. -/
  isNondegenerate : σ.IsNondegenerate
  /-- The two-form `σ` is `d_η`-closed: `dσ - η ∧ σ = 0`. -/
  lichnerowiczDeriv_eq_zero : lichnerowiczDerivₗ η 2 σ = 0

/-- An LCS structure with vanishing Lee form `η = 0` is precisely a symplectic form. -/
theorem isLocallyConformalSymplectic_zero_iff (σ : SmoothTwoForm I M) :
    IsLocallyConformalSymplectic (0 : SmoothForm I M ℝ 1) σ ↔ σ.IsSymplectic := by
  constructor
  · intro h
    refine ⟨?_, h.isNondegenerate⟩
    rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, ← lichnerowiczDerivₗ_zero_oneForm 2]
    exact h.lichnerowiczDeriv_eq_zero
  · intro h
    refine ⟨SmoothForm.isClosed_zero, h.isNondegenerate, ?_⟩
    rw [lichnerowiczDerivₗ_zero_oneForm 2, ← SmoothForm.isClosed_iff_mextDerivₗ_eq_zero]
    exact h.isClosed

/-- Multiplying a smooth two-form by `e^{t f}` preserves fiberwise nondegeneracy. -/
private theorem isNondegenerate_expSMulEquiv_iff (f : C^∞⟮I, M; ℝ⟯) (t : ℝ)
    (σ : SmoothTwoForm I M) :
    IsNondegenerate (expSMulEquiv 2 f t σ) ↔ σ.IsNondegenerate := by
  simp only [isNondegenerate_iff_separatingLeft]
  refine ⟨fun h x v hv ↦ h x v fun w ↦ ?_, fun h x v hv ↦ h x v fun w ↦ ?_⟩
  · rw [SmoothBundleForm.eval₂_apply, coe_expSMulEquiv, smul_apply,
      smul_eq_mul, ← SmoothBundleForm.eval₂_apply, hv w, mul_zero]
  · have hw := hv w
    rw [SmoothBundleForm.eval₂_apply, coe_expSMulEquiv, smul_apply,
      smul_eq_mul, ← SmoothBundleForm.eval₂_apply] at hw
    exact (mul_eq_zero.1 hw).resolve_left (Real.exp_pos _).ne'

/-- **Conformal gauge invariance of LCS structures**: `(η + df, e^f σ)` is LCS if and only if
`(η, σ)` is LCS. -/
theorem isLocallyConformalSymplectic_gauge_iff (f : C^∞⟮I, M; ℝ⟯)
    (η : SmoothForm I M ℝ 1) (σ : SmoothTwoForm I M) :
    IsLocallyConformalSymplectic (η + mextDerivₗ I 0 (SmoothForm.ofFunction f))
        (expSMulEquiv 2 f 1 σ) ↔
      IsLocallyConformalSymplectic η σ := by
  have hclosed : (η + mextDerivₗ I 0 (SmoothForm.ofFunction f)).IsClosed ↔ η.IsClosed := by
    constructor
    · intro h
      have hsub := h.sub (SmoothForm.isClosed_mextDerivₗ (SmoothForm.ofFunction f))
      simpa only [add_sub_cancel_right] using hsub
    · intro h
      exact h.add (SmoothForm.isClosed_mextDerivₗ (SmoothForm.ofFunction f))
  have hinv : expSMulEquiv 2 f (-1) (expSMulEquiv 2 f 1 σ) = σ := by
    rw [← expSMulEquiv_symm, LinearEquiv.symm_apply_apply]
  constructor
  · intro h
    refine ⟨hclosed.1 h.isClosed_leeForm, (isNondegenerate_expSMulEquiv_iff f 1 σ).1
      h.isNondegenerate, ?_⟩
    have h0 := (lichnerowiczDerivₗ_add_mextDeriv_eq_zero_iff f η (expSMulEquiv 2 f 1 σ)).1
      h.lichnerowiczDeriv_eq_zero
    rwa [hinv] at h0
  · intro h
    refine ⟨hclosed.2 h.isClosed_leeForm, (isNondegenerate_expSMulEquiv_iff f 1 σ).2
      h.isNondegenerate, ?_⟩
    rw [lichnerowiczDerivₗ_add_mextDeriv_eq_zero_iff, hinv]
    exact h.lichnerowiczDeriv_eq_zero

/-- **Globally conformal symplectic characterization**: `(df, σ)` is an LCS structure if and only
if `e^{-f} σ` is a symplectic form. -/
theorem isLocallyConformalSymplectic_mextDeriv_iff (f : C^∞⟮I, M; ℝ⟯) (σ : SmoothTwoForm I M) :
    IsLocallyConformalSymplectic (mextDerivₗ I 0 (SmoothForm.ofFunction f)) σ ↔
      IsSymplectic (expSMulEquiv 2 f (-1) σ) := by
  have h := isLocallyConformalSymplectic_gauge_iff f (0 : SmoothForm I M ℝ 1)
    (expSMulEquiv 2 f (-1) σ)
  have hinv : expSMulEquiv 2 f 1 (expSMulEquiv 2 f (-1) σ) = σ := by
    rw [← expSMulEquiv_symm (t := 1), LinearEquiv.apply_symm_apply]
  rw [zero_add, hinv, isLocallyConformalSymplectic_zero_iff] at h
  exact h

/-- A smooth vector field `X` is an **LCS vector field with conformal factor `f`** for `(η, σ)`
when `L_X σ = f • σ` and `L_X η = df`. -/
def IsLCSVectorFieldWith (η : SmoothForm I M ℝ 1) (σ : SmoothTwoForm I M)
    (f : C^∞⟮I, M; ℝ⟯) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : Prop :=
  SmoothForm.lieDeriv X σ = f • σ ∧
    SmoothForm.lieDeriv X η = mextDerivₗ I 0 (SmoothForm.ofFunction f)

/-- Unfolding characterization of `IsLCSVectorFieldWith`. -/
@[simp, grind =]
theorem isLCSVectorFieldWith_iff (η : SmoothForm I M ℝ 1) (σ : SmoothTwoForm I M)
    (f : C^∞⟮I, M; ℝ⟯) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    IsLCSVectorFieldWith η σ f X ↔
      SmoothForm.lieDeriv X σ = f • σ ∧
        SmoothForm.lieDeriv X η = mextDerivₗ I 0 (SmoothForm.ofFunction f) :=
  Iff.rfl

/-- A smooth vector field `X` is an **LCS vector field** for `(η, σ)` if there exists a smooth
conformal factor `f` such that `L_X σ = f • σ` and `L_X η = df`. -/
def IsLCSVectorField (η : SmoothForm I M ℝ 1) (σ : SmoothTwoForm I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : Prop :=
  ∃ f : C^∞⟮I, M; ℝ⟯, IsLCSVectorFieldWith η σ f X

/-- Unfolding characterization of `IsLCSVectorField`. -/
@[simp, grind =]
theorem isLCSVectorField_iff (η : SmoothForm I M ℝ 1) (σ : SmoothTwoForm I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    IsLCSVectorField η σ X ↔ ∃ f : C^∞⟮I, M; ℝ⟯, IsLCSVectorFieldWith η σ f X :=
  Iff.rfl

/-- Helper: contracting a closed `1`-form `η` with `X` turns `L_X η` into `d(η(X))`. -/
private theorem lieDeriv_oneForm_of_isClosed {η : SmoothForm I M ℝ 1} (hη : η.IsClosed)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    SmoothForm.lieDeriv X η =
      mextDerivₗ I 0 (SmoothForm.ofFunction (SmoothForm.evalVectorField η X)) := by
  rw [SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed X hη]
  congr 1
  apply Subtype.ext
  funext x
  ext u
  rw [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply, SmoothForm.interior_apply,
    SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply]
  congr 1
  funext i
  rw [Fin.fin_one_eq_zero i]
  rfl

/-- Helper: on a preconnected manifold, `dg = df` iff `f - g` is constant. -/
private theorem mextDeriv_ofFunction_eq_iff_exists_const [PreconnectedSpace M]
    (g f : C^∞⟮I, M; ℝ⟯) :
    mextDerivₗ I 0 (SmoothForm.ofFunction g) = mextDerivₗ I 0 (SmoothForm.ofFunction f) ↔
      ∃ c : ℝ, ∀ x, f x - g x = c := by
  have hsub : SmoothForm.ofFunction (f - g) =
      SmoothForm.ofFunction f - SmoothForm.ofFunction g := by
    apply Subtype.ext
    funext x
    ext u
    simp [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
  constructor
  · intro h
    have h0 : mextDerivₗ I 0 (SmoothForm.ofFunction (f - g)) = 0 := by
      rw [hsub, map_sub, h, sub_self]
    have hlc : IsLocallyConstant fun x ↦ (f - g) x := by
      have hm := (mem_closedForms_zero_iff I (SmoothForm.ofFunction (f - g))).1
        ((mem_closedForms_iff_mextDerivₗ_eq_zero I _).2 h0)
      simpa only [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply] using hm
    obtain ⟨c, hc⟩ := hlc.exists_eq_const
    exact ⟨c, fun x ↦ congrFun hc x⟩
  · rintro ⟨c, hc⟩
    have hlc : IsLocallyConstant fun x ↦ (f - g) x := by
      have : (fun x ↦ (f - g) x) = fun _ ↦ c := funext hc
      rw [this]
      exact IsLocallyConstant.const c
    have h0 : mextDerivₗ I 0 (SmoothForm.ofFunction (f - g)) = 0 := by
      rw [← mem_closedForms_iff_mextDerivₗ_eq_zero, mem_closedForms_zero_iff]
      simpa only [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply] using hlc
    rw [hsub, map_sub, sub_eq_zero] at h0
    exact h0.symm

/-- **LCS vector field characterization (with conformal factor)**: on a preconnected LCS manifold
`(M, η, σ)`, a vector field `X` is LCS with conformal factor `f` if and only if there is a
constant `c : ℝ` such that `f - η(X) = c` and `d_η (ι_X σ) = c • σ`. -/
theorem isLCSVectorFieldWith_iff_exists_const [PreconnectedSpace M]
    {η : SmoothForm I M ℝ 1} {σ : SmoothTwoForm I M}
    (hLCS : IsLocallyConformalSymplectic η σ) (f : C^∞⟮I, M; ℝ⟯)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    IsLCSVectorFieldWith η σ f X ↔
      ∃ c : ℝ, (∀ x, f x - SmoothForm.evalVectorField η X x = c) ∧
        lichnerowiczDerivₗ η 1 (σ.interior X) = c • σ := by
  have hcartan : SmoothForm.lieDeriv X σ =
      lichnerowiczDerivₗ η 1 (σ.interior X) + SmoothForm.evalVectorField η X • σ := by
    rw [SmoothForm.lieDeriv_eq_lichnerowiczDeriv_interior_add η X σ,
      hLCS.lichnerowiczDeriv_eq_zero, SmoothForm.interior_zero, add_zero]
  rw [isLCSVectorFieldWith_iff, lieDeriv_oneForm_of_isClosed hLCS.isClosed_leeForm X,
    mextDeriv_ofFunction_eq_iff_exists_const]
  constructor
  · rintro ⟨hL, c, hc⟩
    refine ⟨c, hc, ?_⟩
    apply Subtype.ext
    funext x
    ext v
    have hx := congrArg (fun φ : SmoothTwoForm I M ↦ φ.val x v) (hcartan.symm.trans hL)
    simp only [SmoothForm.add_toRoughForm, Pi.add_apply, add_apply,
      SmoothForm.smul_contMDiffMap_apply, smul_eq_mul] at hx
    rw [SmoothForm.smul_toRoughForm, Pi.smul_apply, smul_apply,
      smul_eq_mul, ← hc x]
    linarith
  · rintro ⟨c, hc, hd⟩
    refine ⟨?_, c, hc⟩
    rw [hcartan, hd]
    apply Subtype.ext
    funext x
    ext v
    simp only [SmoothForm.add_toRoughForm, SmoothForm.smul_toRoughForm, Pi.add_apply, Pi.smul_apply,
      add_apply, smul_apply,
      SmoothForm.smul_contMDiffMap_apply, smul_eq_mul]
    rw [← hc x]
    ring

/-- **LCS vector field characterization**: on a preconnected LCS manifold `(M, η, σ)`, a smooth
vector field `X` is an LCS vector field if and only if `d_η (ι_X σ) = c • σ` for some constant
`c : ℝ`. -/
theorem isLCSVectorField_iff_exists_const [PreconnectedSpace M]
    {η : SmoothForm I M ℝ 1} {σ : SmoothTwoForm I M}
    (hLCS : IsLocallyConformalSymplectic η σ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    IsLCSVectorField η σ X ↔ ∃ c : ℝ, lichnerowiczDerivₗ η 1 (σ.interior X) = c • σ := by
  rw [isLCSVectorField_iff]
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨c, _, hd⟩ := (isLCSVectorFieldWith_iff_exists_const hLCS f X).1 hf
    exact ⟨c, hd⟩
  · rintro ⟨c, hd⟩
    let f : C^∞⟮I, M; ℝ⟯ := ContMDiffMap.const c + SmoothForm.evalVectorField η X
    refine ⟨f, (isLCSVectorFieldWith_iff_exists_const hLCS f X).2 ⟨c, fun x ↦ ?_, hd⟩⟩
    change (c + SmoothForm.evalVectorField η X x) - SmoothForm.evalVectorField η X x = c
    ring

/-- For a symplectic manifold `(M, σ)` (Lee form `η = 0`) that is preconnected, an LCS vector field
with conformal factor `f` is precisely a conformal symplectic vector field with constant scale
`f = c`. -/
theorem isLCSVectorFieldWith_zero_iff [PreconnectedSpace M]
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) (f : C^∞⟮I, M; ℝ⟯)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    IsLCSVectorFieldWith (0 : SmoothForm I M ℝ 1) σ f X ↔
      ∃ c : ℝ, (∀ x, f x = c) ∧ σ.IsConformalSymplecticVectorField c X := by
  have hLCS : IsLocallyConformalSymplectic (0 : SmoothForm I M ℝ 1) σ :=
    (isLocallyConformalSymplectic_zero_iff σ).2 hσ
  rw [isLCSVectorFieldWith_iff_exists_const hLCS f X]
  refine exists_congr fun c ↦ ?_
  simp only [SmoothForm.evalVectorField_zero_left, ContMDiffMap.coe_zero, Pi.zero_apply, sub_zero,
    lichnerowiczDerivₗ_zero_oneForm, isConformalSymplecticVectorField_iff]
  have hcartan : mextDerivₗ I 1 (σ.interior X) = SmoothForm.lieDeriv X σ :=
    (SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed X hσ.isClosed).symm
  rw [hcartan, ← Subtype.val_inj, SmoothForm.coe_lieDeriv, SmoothForm.smul_toRoughForm]

end LCS

end TauCeti.SmoothTwoForm

/-! ### Exact LCS structures on cotangent bundles -/

namespace TauCeti.CotangentBundle

open SmoothForm

section TwistedLCS

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The **twisted symplectic two-form** `ω_η = - d_η λ` on the cotangent bundle `T*M` associated
to a smooth one-form `η` on `T*M`, where `λ` is the canonical Liouville form. -/
def twistedSymplecticForm
    (η : SmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M) ℝ 1) :
    SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M) :=
  -lichnerowiczDerivₗ η 1 (liouvilleForm I M)

/-- Unfolding lemma for `twistedSymplecticForm`. -/
@[simp, grind =]
theorem twistedSymplecticForm_def
    (η : SmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M) ℝ 1) :
    twistedSymplecticForm η = -lichnerowiczDerivₗ η 1 (liouvilleForm I M) :=
  rfl

/-- The twisted symplectic form splits as `ω_η = ω_can + η ∧ λ`. -/
theorem twistedSymplecticForm_eq_symplecticForm_add_wedge
    (η : SmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M) ℝ 1) :
    twistedSymplecticForm η = symplecticForm I M + SmoothForm.wedge η (liouvilleForm I M) := by
  apply Subtype.ext
  funext z
  apply ContinuousAlternatingMap.ext
  intro v
  rw [twistedSymplecticForm, lichnerowiczDerivₗ_def, symplecticForm_eq_neg_mextDerivₗ]
  change -((mextDerivₗ (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1 (liouvilleForm I M)).val z v -
      (SmoothForm.wedge η (liouvilleForm I M)).val z v) =
    -(mextDerivₗ (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1 (liouvilleForm I M)).val z v +
      (SmoothForm.wedge η (liouvilleForm I M)).val z v
  ring

/-- When `η` is closed on `T*M`, the twisted symplectic form `ω_η = -d_η λ` is `d_η`-closed. -/
theorem lichnerowiczDeriv_twistedSymplecticForm_eq_zero
    {η : SmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M) ℝ 1} (hη : η.IsClosed) :
    lichnerowiczDerivₗ η 2 (twistedSymplecticForm η) = 0 := by
  rw [twistedSymplecticForm, map_neg]
  have h0 := LinearMap.congr_fun
    (lichnerowiczDerivₗ_comp_lichnerowiczDerivₗ_of_isClosed hη 1) (liouvilleForm I M)
  rw [LinearMap.comp_apply, LinearMap.zero_apply] at h0
  rw [h0, neg_zero]

/-- **Exact LCS structure on a cotangent bundle**: for any closed smooth one-form `η₀` on `M`,
pulling `η₀` back along `π : T*M → M` to `η = π^* η₀` makes `(η, -d_η λ)` a locally conformal
symplectic structure on `T*M` (in arbitrary dimension, without finite-dimensionality assumptions).
-/
theorem isLocallyConformalSymplectic_twistedSymplecticForm_mpullback_proj
    {η₀ : SmoothForm I M ℝ 1} (hη₀ : η₀.IsClosed) :
    SmoothTwoForm.IsLocallyConformalSymplectic
      (SmoothForm.mpullback (TotalSpace.proj : CotangentBundle I M → M)
        (Bundle.contMDiff_proj _) η₀)
      (twistedSymplecticForm
        (SmoothForm.mpullback (TotalSpace.proj : CotangentBundle I M → M)
          (Bundle.contMDiff_proj _) η₀)) := by
  let η : SmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M) ℝ 1 :=
    SmoothForm.mpullback (TotalSpace.proj : CotangentBundle I M → M) (Bundle.contMDiff_proj _) η₀
  have hη : η.IsClosed := hη₀.mpullback _ _
  refine ⟨hη, ?_, lichnerowiczDeriv_twistedSymplecticForm_eq_zero hη⟩
  rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft]
  intro z v hv
  let v₁ : TangentSpace I z.proj := v.1
  let v₂ : TangentSpace I z.proj →L[ℝ] ℝ := v.2
  have heval (w₁ : TangentSpace I z.proj) (w₂ : TangentSpace I z.proj →L[ℝ] ℝ) :
      w₂ v₁ - v₂ w₁ + (η₀.val z.proj ![v₁] * z.snd w₁ - η₀.val z.proj ![w₁] * z.snd v₁) = 0 := by
    let w : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z := (w₁, w₂)
    have h0 := hv w
    rw [twistedSymplecticForm_eq_symplecticForm_add_wedge, SmoothBundleForm.eval₂_apply,
      SmoothForm.add_toRoughForm, Pi.add_apply, add_apply,
      ← SmoothBundleForm.eval₂_apply, eval₂_symplecticForm, SmoothForm.wedge_apply_one_one,
      SmoothForm.mpullback_apply, SmoothForm.mpullback_apply, liouvilleForm_apply,
      liouvilleForm_apply] at h0
    have hproj (u : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
        mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
          (TotalSpace.proj : CotangentBundle I M → M) z u = u.1 := by
      rw [Bundle.mfderiv_proj]
      rfl
    have h1 (u : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
        (fun i : Fin 1 ↦ mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
          (TotalSpace.proj : CotangentBundle I M → M) z (![u] i)) = ![u.1] := by
      funext i
      rw [Fin.fin_one_eq_zero i]
      exact hproj u
    rw [h1 v, h1 w, hproj (![w] 0), hproj (![v] 0),
      Matrix.cons_val_zero, Matrix.cons_val_zero,
      strongDualCotangentSymplecticForm_apply (V := E) v w] at h0
    exact h0
  have hη0 : η₀.val z.proj ![(0 : TangentSpace I z.proj)] = 0 := by
    have hz : (![(0 : TangentSpace I z.proj)] : Fin 1 → TangentSpace I z.proj) = 0 := by
      funext i
      fin_cases i
      rfl
    rw [hz]
    exact (η₀.val z.proj).map_zero
  have hv1 : v₁ = 0 := by
    refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) (V := E) fun (β : E →L[ℝ] ℝ) ↦ ?_
    have h := heval 0 β
    rw [hη0, v₂.map_zero, z.snd.map_zero] at h
    ring_nf at h
    exact h
  have hv2 : v₂ = 0 := by
    apply ContinuousLinearMap.ext
    intro (δq : TangentSpace I z.proj)
    have h := heval δq 0
    rw [hv1, hη0, z.snd.map_zero, zero_apply] at h
    ring_nf at h
    rw [zero_apply]
    linarith
  exact Prod.ext hv1 hv2

end TwistedLCS

section NonExactWitness

/-- On the cotangent bundle of the unit-period circle `T*(AddCircle 1)` (modeled as the 1-torus
`∀ _ : Unit, AddCircle 1`), the pullback of the time form yields a genuine locally conformal
symplectic structure whose Lee form is closed and **not** exact. -/
theorem exists_isLocallyConformalSymplectic_notMem_exactForms_circle :
    have : ∀ _ : Unit, Fact (0 < (1 : ℝ)) := fun _ ↦ ⟨zero_lt_one⟩
    ∃ (η : SmoothForm ((ModelWithCorners.pi fun _ : Unit ↦ 𝓘(ℝ)).prod
          𝓘(ℝ, (Unit → ℝ) →L[ℝ] ℝ))
          (CotangentBundle (ModelWithCorners.pi fun _ : Unit ↦ 𝓘(ℝ))
            (∀ _ : Unit, AddCircle (1 : ℝ))) ℝ 1)
      (σ : SmoothTwoForm ((ModelWithCorners.pi fun _ : Unit ↦ 𝓘(ℝ)).prod
          𝓘(ℝ, (Unit → ℝ) →L[ℝ] ℝ))
          (CotangentBundle (ModelWithCorners.pi fun _ : Unit ↦ 𝓘(ℝ))
            (∀ _ : Unit, AddCircle (1 : ℝ)))),
      SmoothTwoForm.IsLocallyConformalSymplectic η σ ∧
        η ∉ exactForms ((ModelWithCorners.pi fun _ : Unit ↦ 𝓘(ℝ)).prod
          𝓘(ℝ, (Unit → ℝ) →L[ℝ] ℝ))
          (CotangentBundle (ModelWithCorners.pi fun _ : Unit ↦ 𝓘(ℝ))
            (∀ _ : Unit, AddCircle (1 : ℝ))) 1 := by
  have : ∀ _ : Unit, Fact (0 < (1 : ℝ)) := fun _ ↦ ⟨zero_lt_one⟩
  let I := ModelWithCorners.pi fun _ : Unit ↦ 𝓘(ℝ)
  let M := ∀ _ : Unit, AddCircle (1 : ℝ)
  let η₀ : SmoothForm I M ℝ 1 := torusTimeForm (fun _ : Unit ↦ (1 : ℝ)) ()
  let η := SmoothForm.mpullback (TotalSpace.proj : CotangentBundle I M → M)
    (Bundle.contMDiff_proj _) η₀
  refine ⟨η, twistedSymplecticForm η,
    isLocallyConformalSymplectic_twistedSymplecticForm_mpullback_proj
      (isClosed_torusTimeForm (fun _ : Unit ↦ (1 : ℝ)) ()), ?_⟩
  intro hexact
  rw [exactForms_succ, LinearMap.mem_range] at hexact
  obtain ⟨φ, hφ⟩ := hexact
  let s : M → CotangentBundle I M := Bundle.zeroSection ((Unit → ℝ) →L[ℝ] ℝ)
    (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)
  have hs : ContMDiff I (I.prod 𝓘(ℝ, (Unit → ℝ) →L[ℝ] ℝ)) ∞ s :=
    Bundle.contMDiff_zeroSection ℝ _
  have hcomp : SmoothForm.mpullback s hs η = η₀ := by
    rw [← LinearMap.comp_apply (SmoothForm.mpullback s hs), ← SmoothForm.mpullback_comp]
    have hid : (TotalSpace.proj : CotangentBundle I M → M) ∘ s = id := rfl
    have heq : SmoothForm.mpullback ((TotalSpace.proj : CotangentBundle I M → M) ∘ s)
        ((Bundle.contMDiff_proj _).comp hs) η₀ =
        SmoothForm.mpullback (id : M → M) contMDiff_id η₀ := by
      apply Subtype.ext
      funext x
      ext v
      simp [hid]
    rw [heq, SmoothForm.mpullback_id, LinearMap.id_apply]
  have hex₀ : η₀ ∈ exactForms I M 1 := by
    rw [exactForms_succ, LinearMap.mem_range]
    refine ⟨SmoothForm.mpullback s hs φ, ?_⟩
    rw [SmoothForm.mextDerivₗ_mpullback, hφ, hcomp]
  exact torusTimeForm_notMem_exactForms (fun _ : Unit ↦ (1 : ℝ)) () hex₀

end NonExactWitness

end TauCeti.CotangentBundle
