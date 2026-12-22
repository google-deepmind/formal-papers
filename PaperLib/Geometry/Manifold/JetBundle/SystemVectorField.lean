module

public import PaperLib.Geometry.Manifold.JetBundle.PdeVectorField
public import Mathlib.Algebra.Lie.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Multi-Component PDE Coordinate Partials, Point Vector Fields, and 2-Jet Realization

Foundational calculus, Lie-algebraic point vector fields, and second-order jet spaces for systems
of partial differential equations in `p` independent variables `Fin p → ℝ` and `q` dependent
variables `Fin q → ℝ`, following Olver (*Applications of Lie Groups to Differential Equations*,
2nd ed., Springer, 1993, Chapter 2) under standard Lean axioms:

- Multi-component base partial derivatives `sysIndepPartial` and `sysDepPartial`, together with
  Fréchet coordinate expansions, smoothness, and Clairaut commutativity;
- Point vector fields `SystemPdeVectorField p q`, canonical generators (`indepTrans`, `depTrans`,
  `depScale`, `fiberShift`), smoothness predicate `IsSmooth`, directional base action `actionBase`,
  Lie bracket `lieBracket`, commutator action, Leibniz identity, and Jacobi identity;
- The bundled smooth Lie algebra `SmoothSystemPdeVectorField p q` equipped with genuine
  `LieRing` and `LieAlgebra ℝ` instances;
- Canonical multi-component 1-jet and 2-jet spaces `SystemJet1 p q` and `SystemJet2 p q`, jet
  extensions `sysJet1Ext` and `sysJet2Ext`, Hessian symmetry `IsSymmSysJet2`, and the smooth
  quadratic realization theorem `exists_contDiff_sysJet2Ext_eq`.

## Main declarations

- `sysIndepPartial`, `sysDepPartial`, `fderiv_eq_sysIndep_sysDep_sum`,
  `contDiff_sysIndepPartial`, `contDiff_sysDepPartial`, `sysIndepPartial_comm`,
  `sysDepPartial_comm`, `sysIndepPartial_sysDepPartial_comm`.
- `SystemPdeVectorField`, `SystemPdeVectorField.indepTrans`, `SystemPdeVectorField.depTrans`,
  `SystemPdeVectorField.depScale`, `SystemPdeVectorField.fiberShift`,
  `SystemPdeVectorField.IsSmooth`, `SystemPdeVectorField.actionBase`,
  `SystemPdeVectorField.lieBracket`, `SystemPdeVectorField.actionBase_lieBracket`,
  `SystemPdeVectorField.lieBracket_jacobi`.
- `SmoothSystemPdeVectorField`, `SmoothSystemPdeVectorField.instLieRing`,
  `SmoothSystemPdeVectorField.instLieAlgebra`.
- `SystemJet1`, `SystemJet2`, `sysJet1Ext`, `sysJet2Ext`, `IsSymmSysJet2`,
  `isSymmSysJet2_sysJet2Ext`, `exists_contDiff_sysJet2Ext_eq`.

## References

* Ahmed Abbas Jaber Al Furaiji, Ghorbanali Haghighatdoost, Mustafa Bazghandi, *Similarity
  Solutions for the Flux limited Keller Segel System with Time Varying Chemical Decay Rate*,
  arXiv:2605.21394 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open ContinuousLinearMap (comp_apply flip_apply proj_apply coe_fst' coe_snd')
open scoped ContDiff

namespace Manifold

/-! ### Private calculus helpers -/
section PrivateHelpers

private theorem hasDerivAt_sysIndepLine {p q : ℕ} (i : Fin p) (z : Fin p → ℝ) (w : Fin q → ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (z + τ • Pi.single i (1 : ℝ), w)) (Pi.single i (1 : ℝ), 0) 0 :=
  (hasDerivAt_spatialLine i z).prodMk (hasDerivAt_const (0 : ℝ) w)

private theorem hasDerivAt_sysDepLine {p q : ℕ} (α : Fin q) (z : Fin p → ℝ) (w : Fin q → ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (z, w + τ • Pi.single α (1 : ℝ))) (0, Pi.single α (1 : ℝ)) 0 :=
  (hasDerivAt_const (0 : ℝ) z).prodMk (hasDerivAt_spatialLine α w)

private theorem decomp_sysBase_prod {p q : ℕ} (δz : Fin p → ℝ) (δw : Fin q → ℝ) :
    (δz, δw) =
      (∑ i : Fin p, δz i • ((Pi.single i (1 : ℝ) : Fin p → ℝ), (0 : Fin q → ℝ))) +
        ∑ α : Fin q, δw α • ((0 : Fin p → ℝ), (Pi.single α (1 : ℝ) : Fin q → ℝ)) := by
  ext k
  · simp [Prod.fst_sum, Pi.single_apply]
  · simp [Prod.snd_sum, Pi.single_apply]

private theorem hasFDerivAt_fderiv_dir_sys {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (v : E) :
    HasFDerivAt (fun y ↦ fderiv ℝ f y v) ((fderiv ℝ (fderiv ℝ f) x).flip v) x := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  simpa using h1.hasFDerivAt.clm_apply (hasFDerivAt_const v x)

private theorem snd_fderiv_comm_sys {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    fderiv ℝ (fderiv ℝ f) x u v = fderiv ℝ (fderiv ℝ f) x v u :=
  hf.isSymmSndFDerivAt (by simp) u v

end PrivateHelpers

/-! ### 1. Multi-component base coordinate partial derivatives -/
section SystemBasePartials
variable {p q : ℕ}

/-- Independent-coordinate partial derivative `∂_{z^i} F(z, w)` of a base function
`F : (Fin p → ℝ) × (Fin q → ℝ) → ℝ`. -/
noncomputable def sysIndepPartial (i : Fin p) (F : (Fin p → ℝ) × (Fin q → ℝ) → ℝ)
    (z : Fin p → ℝ) (w : Fin q → ℝ) : ℝ :=
  deriv (fun τ : ℝ ↦ F (z + τ • Pi.single i (1 : ℝ), w)) 0

/-- Dependent-coordinate partial derivative `∂_{w^α} F(z, w)` of a base function
`F : (Fin p → ℝ) × (Fin q → ℝ) → ℝ`. -/
noncomputable def sysDepPartial (α : Fin q) (F : (Fin p → ℝ) × (Fin q → ℝ) → ℝ)
    (z : Fin p → ℝ) (w : Fin q → ℝ) : ℝ :=
  deriv (fun τ : ℝ ↦ F (z, w + τ • Pi.single α (1 : ℝ))) 0

section Basic
variable (i : Fin p) (α : Fin q) (c : ℝ) (F : (Fin p → ℝ) × (Fin q → ℝ) → ℝ)
  (z : Fin p → ℝ) (w : Fin q → ℝ)

/-- Definitional unfolding of `sysIndepPartial`. -/
lemma sysIndepPartial_def :
    sysIndepPartial i F z w = deriv (fun τ : ℝ ↦ F (z + τ • Pi.single i (1 : ℝ), w)) 0 := by rfl

/-- Definitional unfolding of `sysDepPartial`. -/
lemma sysDepPartial_def :
    sysDepPartial α F z w = deriv (fun τ : ℝ ↦ F (z, w + τ • Pi.single α (1 : ℝ))) 0 := by rfl

/-- `sysIndepPartial` of the zero function vanishes. -/
@[simp] lemma sysIndepPartial_zero :
    sysIndepPartial i (0 : (Fin p → ℝ) × (Fin q → ℝ) → ℝ) z w = 0 := by
  simp [sysIndepPartial_def]

/-- `sysIndepPartial` of a constant function vanishes. -/
@[simp] lemma sysIndepPartial_const :
    sysIndepPartial i (fun _ : (Fin p → ℝ) × (Fin q → ℝ) ↦ c) z w = 0 := by
  simp [sysIndepPartial_def]

/-- `sysIndepPartial` commutes with negation. -/
@[simp] lemma sysIndepPartial_neg :
    sysIndepPartial i (fun r ↦ -F r) z w = -sysIndepPartial i F z w := deriv.neg

/-- `sysIndepPartial` commutes with scalar multiplication. -/
@[simp] lemma sysIndepPartial_smul :
    sysIndepPartial i (fun r ↦ c * F r) z w = c * sysIndepPartial i F z w :=
  deriv_const_mul_field c

/-- `sysDepPartial` of the zero function vanishes. -/
@[simp] lemma sysDepPartial_zero :
    sysDepPartial α (0 : (Fin p → ℝ) × (Fin q → ℝ) → ℝ) z w = 0 := by
  simp [sysDepPartial_def]

/-- `sysDepPartial` of a constant function vanishes. -/
@[simp] lemma sysDepPartial_const :
    sysDepPartial α (fun _ : (Fin p → ℝ) × (Fin q → ℝ) ↦ c) z w = 0 := by
  simp [sysDepPartial_def]

/-- `sysDepPartial` commutes with negation. -/
@[simp] lemma sysDepPartial_neg :
    sysDepPartial α (fun r ↦ -F r) z w = -sysDepPartial α F z w := deriv.neg

/-- `sysDepPartial` commutes with scalar multiplication. -/
@[simp] lemma sysDepPartial_smul :
    sysDepPartial α (fun r ↦ c * F r) z w = c * sysDepPartial α F z w :=
  deriv_const_mul_field c

end Basic

variable {F G : (Fin p → ℝ) × (Fin q → ℝ) → ℝ} {z : Fin p → ℝ} {w : Fin q → ℝ}

/-- Germ congruence for `sysIndepPartial`. -/
lemma sysIndepPartial_congr_nhds (i : Fin p) (h : F =ᶠ[𝓝 (z, w)] G) :
    sysIndepPartial i F z w = sysIndepPartial i G z w :=
  (h.comp_tendsto (by simpa using (hasDerivAt_sysIndepLine i z w).continuousAt.tendsto)).deriv_eq

/-- Germ congruence for `sysDepPartial`. -/
lemma sysDepPartial_congr_nhds (α : Fin q) (h : F =ᶠ[𝓝 (z, w)] G) :
    sysDepPartial α F z w = sysDepPartial α G z w :=
  (h.comp_tendsto (by simpa using (hasDerivAt_sysDepLine α z w).continuousAt.tendsto)).deriv_eq

/-- Evaluation of `sysIndepPartial` from a `HasFDerivAt` witness. -/
lemma sysIndepPartial_of_hasFDerivAt {L : (Fin p → ℝ) × (Fin q → ℝ) →L[ℝ] ℝ} (i : Fin p)
    (hF : HasFDerivAt F L (z, w)) : sysIndepPartial i F z w = L (Pi.single i 1, 0) :=
  (hF.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_sysIndepLine i z w) (by simp)).deriv

/-- Evaluation of `sysDepPartial` from a `HasFDerivAt` witness. -/
lemma sysDepPartial_of_hasFDerivAt {L : (Fin p → ℝ) × (Fin q → ℝ) →L[ℝ] ℝ} (α : Fin q)
    (hF : HasFDerivAt F L (z, w)) : sysDepPartial α F z w = L (0, Pi.single α 1) :=
  (hF.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_sysDepLine α z w) (by simp)).deriv

/-- Representation of `sysIndepPartial` via `fderiv` at a differentiable point. -/
lemma sysIndepPartial_eq_fderiv (i : Fin p) (hF : DifferentiableAt ℝ F (z, w)) :
    sysIndepPartial i F z w = fderiv ℝ F (z, w) (Pi.single i 1, 0) :=
  sysIndepPartial_of_hasFDerivAt i hF.hasFDerivAt

/-- Representation of `sysDepPartial` via `fderiv` at a differentiable point. -/
lemma sysDepPartial_eq_fderiv (α : Fin q) (hF : DifferentiableAt ℝ F (z, w)) :
    sysDepPartial α F z w = fderiv ℝ F (z, w) (0, Pi.single α 1) :=
  sysDepPartial_of_hasFDerivAt α hF.hasFDerivAt

/-- Coordinate expansion of the Fréchet derivative on `(Fin p → ℝ) × (Fin q → ℝ)`. -/
theorem fderiv_eq_sysIndep_sysDep_sum (hF : DifferentiableAt ℝ F (z, w))
    (δz : Fin p → ℝ) (δw : Fin q → ℝ) :
    fderiv ℝ F (z, w) (δz, δw) =
      (∑ i : Fin p, sysIndepPartial i F z w * δz i) +
        ∑ α : Fin q, sysDepPartial α F z w * δw α := by
  conv_lhs => rw [decomp_sysBase_prod δz δw]
  rw [map_add, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul, sysIndepPartial_eq_fderiv _ hF,
    sysDepPartial_eq_fderiv _ hF, mul_comm]

/-- `sysIndepPartial` of a function depending only on `z` reduces to `spatialPartial`. -/
@[simp] lemma sysIndepPartial_fst_only (i : Fin p) (g : (Fin p → ℝ) → ℝ)
    (z : Fin p → ℝ) (w : Fin q → ℝ) :
    sysIndepPartial i (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ g r.1) z w =
      spatialPartial i g z := by
  rw [sysIndepPartial_def, spatialPartial_def]

/-- `sysDepPartial` of a function depending only on `z` vanishes. -/
@[simp] lemma sysDepPartial_fst_only (α : Fin q) (g : (Fin p → ℝ) → ℝ)
    (z : Fin p → ℝ) (w : Fin q → ℝ) :
    sysDepPartial α (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ g r.1) z w = 0 := by
  simp [sysDepPartial_def]

/-- `sysIndepPartial` of a dependent coordinate projection `r ↦ r.2 β` vanishes. -/
@[simp] lemma sysIndepPartial_snd_coord (i : Fin p) (β : Fin q)
    (z : Fin p → ℝ) (w : Fin q → ℝ) :
    sysIndepPartial i (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ r.2 β) z w = 0 := by
  simp [sysIndepPartial_def]

/-- `sysDepPartial` of a dependent coordinate projection `r ↦ r.2 β` equals Kronecker `δ_{α, β}`. -/
@[simp] lemma sysDepPartial_snd_coord (α β : Fin q) (z : Fin p → ℝ) (w : Fin q → ℝ) :
    sysDepPartial α (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ r.2 β) z w =
      (Pi.single α (1 : ℝ) : Fin q → ℝ) β := by
  have hL : HasFDerivAt (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ r.2 β)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) β).comp
        (ContinuousLinearMap.snd ℝ (Fin p → ℝ) (Fin q → ℝ))) (z, w) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) β).comp
      (ContinuousLinearMap.snd ℝ (Fin p → ℝ) (Fin q → ℝ))).hasFDerivAt
  simpa using sysDepPartial_of_hasFDerivAt α hL

/-- Additivity of `sysIndepPartial` at a differentiable point. -/
lemma sysIndepPartial_add (i : Fin p) (hF : DifferentiableAt ℝ F (z, w))
    (hG : DifferentiableAt ℝ G (z, w)) :
    sysIndepPartial i (fun r ↦ F r + G r) z w =
      sysIndepPartial i F z w + sysIndepPartial i G z w := by
  rw [sysIndepPartial_eq_fderiv i (hF.fun_add hG), sysIndepPartial_eq_fderiv i hF,
    sysIndepPartial_eq_fderiv i hG, fderiv_fun_add hF hG, add_apply]

/-- Subtraction rule for `sysIndepPartial` at a differentiable point. -/
lemma sysIndepPartial_sub (i : Fin p) (hF : DifferentiableAt ℝ F (z, w))
    (hG : DifferentiableAt ℝ G (z, w)) :
    sysIndepPartial i (fun r ↦ F r - G r) z w =
      sysIndepPartial i F z w - sysIndepPartial i G z w := by
  rw [sysIndepPartial_eq_fderiv i (hF.fun_sub hG), sysIndepPartial_eq_fderiv i hF,
    sysIndepPartial_eq_fderiv i hG, fderiv_fun_sub hF hG, sub_apply]

/-- Leibniz product rule for `sysIndepPartial` at a differentiable point. -/
lemma sysIndepPartial_mul (i : Fin p) (hF : DifferentiableAt ℝ F (z, w))
    (hG : DifferentiableAt ℝ G (z, w)) :
    sysIndepPartial i (fun r ↦ F r * G r) z w =
      sysIndepPartial i F z w * G (z, w) + F (z, w) * sysIndepPartial i G z w := by
  rw [sysIndepPartial_eq_fderiv i (hF.fun_mul hG), fderiv_fun_mul hF hG]
  simp only [add_apply, smul_apply, smul_eq_mul, ← sysIndepPartial_eq_fderiv i hF,
    ← sysIndepPartial_eq_fderiv i hG]; ring

/-- Additivity of `sysDepPartial` at a differentiable point. -/
lemma sysDepPartial_add (α : Fin q) (hF : DifferentiableAt ℝ F (z, w))
    (hG : DifferentiableAt ℝ G (z, w)) :
    sysDepPartial α (fun r ↦ F r + G r) z w =
      sysDepPartial α F z w + sysDepPartial α G z w := by
  rw [sysDepPartial_eq_fderiv α (hF.fun_add hG), sysDepPartial_eq_fderiv α hF,
    sysDepPartial_eq_fderiv α hG, fderiv_fun_add hF hG, add_apply]

/-- Subtraction rule for `sysDepPartial` at a differentiable point. -/
lemma sysDepPartial_sub (α : Fin q) (hF : DifferentiableAt ℝ F (z, w))
    (hG : DifferentiableAt ℝ G (z, w)) :
    sysDepPartial α (fun r ↦ F r - G r) z w =
      sysDepPartial α F z w - sysDepPartial α G z w := by
  rw [sysDepPartial_eq_fderiv α (hF.fun_sub hG), sysDepPartial_eq_fderiv α hF,
    sysDepPartial_eq_fderiv α hG, fderiv_fun_sub hF hG, sub_apply]

/-- Leibniz product rule for `sysDepPartial` at a differentiable point. -/
lemma sysDepPartial_mul (α : Fin q) (hF : DifferentiableAt ℝ F (z, w))
    (hG : DifferentiableAt ℝ G (z, w)) :
    sysDepPartial α (fun r ↦ F r * G r) z w =
      sysDepPartial α F z w * G (z, w) + F (z, w) * sysDepPartial α G z w := by
  rw [sysDepPartial_eq_fderiv α (hF.fun_mul hG), fderiv_fun_mul hF hG]
  simp only [add_apply, smul_apply, smul_eq_mul, ← sysDepPartial_eq_fderiv α hF,
    ← sysDepPartial_eq_fderiv α hG]; ring

/-- If `F` is smooth (`C^∞`) on `(Fin p → ℝ) × (Fin q → ℝ)`, then `sysIndepPartial i F` is smooth.
-/
theorem contDiff_sysIndepPartial (i : Fin p) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ sysIndepPartial i F r.1 r.2) := by
  have heq : (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ sysIndepPartial i F r.1 r.2) =
      fun r ↦ fderiv ℝ F r (Pi.single i 1, 0) :=
    funext fun r ↦ sysIndepPartial_eq_fderiv i (hF.differentiable (by simp) r)
  rw [heq]; exact (hF.fderiv_right (by simp)).clm_apply contDiff_const

/-- If `F` is smooth (`C^∞`) on `(Fin p → ℝ) × (Fin q → ℝ)`, then `sysDepPartial α F` is smooth.
-/
theorem contDiff_sysDepPartial (α : Fin q) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ sysDepPartial α F r.1 r.2) := by
  have heq : (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ sysDepPartial α F r.1 r.2) =
      fun r ↦ fderiv ℝ F r (0, Pi.single α 1) :=
    funext fun r ↦ sysDepPartial_eq_fderiv α (hF.differentiable (by simp) r)
  rw [heq]; exact (hF.fderiv_right (by simp)).clm_apply contDiff_const

/-- **Clairaut's symmetry theorem** for two independent-coordinate partials on a `C²` germ. -/
theorem sysIndepPartial_comm (i j : Fin p) (hF : ContDiffAt ℝ 2 F (z, w)) :
    sysIndepPartial i (fun r ↦ sysIndepPartial j F r.1 r.2) z w =
      sysIndepPartial j (fun r ↦ sysIndepPartial i F r.1 r.2) z w := by
  have hev : ∀ k : Fin p,
      (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ sysIndepPartial k F r.1 r.2) =ᶠ[𝓝 (z, w)]
        fun r ↦ fderiv ℝ F r (Pi.single k 1, 0) :=
    fun k ↦ (hF.eventually (by norm_num)).mono fun r hr ↦
      sysIndepPartial_eq_fderiv k (hr.differentiableAt (by norm_num))
  have hij : sysIndepPartial i (fun r ↦ sysIndepPartial j F r.1 r.2) z w =
      fderiv ℝ (fderiv ℝ F) (z, w) (Pi.single i 1, 0) (Pi.single j 1, 0) := by
    rw [sysIndepPartial_congr_nhds i (hev j)]
    exact sysIndepPartial_of_hasFDerivAt i (hasFDerivAt_fderiv_dir_sys hF (Pi.single j 1, 0))
  have hji : sysIndepPartial j (fun r ↦ sysIndepPartial i F r.1 r.2) z w =
      fderiv ℝ (fderiv ℝ F) (z, w) (Pi.single j 1, 0) (Pi.single i 1, 0) := by
    rw [sysIndepPartial_congr_nhds j (hev i)]
    exact sysIndepPartial_of_hasFDerivAt j (hasFDerivAt_fderiv_dir_sys hF (Pi.single i 1, 0))
  rw [hij, hji, snd_fderiv_comm_sys hF]

/-- **Clairaut's symmetry theorem** for two dependent-coordinate partials on a `C²` germ. -/
theorem sysDepPartial_comm (α β : Fin q) (hF : ContDiffAt ℝ 2 F (z, w)) :
    sysDepPartial α (fun r ↦ sysDepPartial β F r.1 r.2) z w =
      sysDepPartial β (fun r ↦ sysDepPartial α F r.1 r.2) z w := by
  have hev : ∀ γ : Fin q,
      (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ sysDepPartial γ F r.1 r.2) =ᶠ[𝓝 (z, w)]
        fun r ↦ fderiv ℝ F r (0, Pi.single γ 1) :=
    fun γ ↦ (hF.eventually (by norm_num)).mono fun r hr ↦
      sysDepPartial_eq_fderiv γ (hr.differentiableAt (by norm_num))
  have h1 : sysDepPartial α (fun r ↦ sysDepPartial β F r.1 r.2) z w =
      fderiv ℝ (fderiv ℝ F) (z, w) (0, Pi.single α 1) (0, Pi.single β 1) := by
    rw [sysDepPartial_congr_nhds α (hev β)]
    exact sysDepPartial_of_hasFDerivAt α (hasFDerivAt_fderiv_dir_sys hF (0, Pi.single β 1))
  have h2 : sysDepPartial β (fun r ↦ sysDepPartial α F r.1 r.2) z w =
      fderiv ℝ (fderiv ℝ F) (z, w) (0, Pi.single β 1) (0, Pi.single α 1) := by
    rw [sysDepPartial_congr_nhds β (hev α)]
    exact sysDepPartial_of_hasFDerivAt β (hasFDerivAt_fderiv_dir_sys hF (0, Pi.single α 1))
  rw [h1, h2, snd_fderiv_comm_sys hF]

/-- **Clairaut's symmetry theorem** commuting `sysIndepPartial` and `sysDepPartial` on a `C²` germ.
-/
theorem sysIndepPartial_sysDepPartial_comm (i : Fin p) (α : Fin q)
    (hF : ContDiffAt ℝ 2 F (z, w)) :
    sysIndepPartial i (fun r ↦ sysDepPartial α F r.1 r.2) z w =
      sysDepPartial α (fun r ↦ sysIndepPartial i F r.1 r.2) z w := by
  have hevD : (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ sysDepPartial α F r.1 r.2) =ᶠ[𝓝 (z, w)]
      fun r ↦ fderiv ℝ F r (0, Pi.single α 1) :=
    (hF.eventually (by norm_num)).mono fun r hr ↦
      sysDepPartial_eq_fderiv α (hr.differentiableAt (by norm_num))
  have hevI : (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ sysIndepPartial i F r.1 r.2) =ᶠ[𝓝 (z, w)]
      fun r ↦ fderiv ℝ F r (Pi.single i 1, 0) :=
    (hF.eventually (by norm_num)).mono fun r hr ↦
      sysIndepPartial_eq_fderiv i (hr.differentiableAt (by norm_num))
  have h1 : sysIndepPartial i (fun r ↦ sysDepPartial α F r.1 r.2) z w =
      fderiv ℝ (fderiv ℝ F) (z, w) (Pi.single i 1, 0) (0, Pi.single α 1) := by
    rw [sysIndepPartial_congr_nhds i hevD]
    exact sysIndepPartial_of_hasFDerivAt i (hasFDerivAt_fderiv_dir_sys hF (0, Pi.single α 1))
  have h2 : sysDepPartial α (fun r ↦ sysIndepPartial i F r.1 r.2) z w =
      fderiv ℝ (fderiv ℝ F) (z, w) (0, Pi.single α 1) (Pi.single i 1, 0) := by
    rw [sysDepPartial_congr_nhds α hevI]
    exact sysDepPartial_of_hasFDerivAt α (hasFDerivAt_fderiv_dir_sys hF (Pi.single i 1, 0))
  rw [h1, h2, snd_fderiv_comm_sys hF]

end SystemBasePartials

/-! ### 2. Multi-component PDE point vector fields and Lie bracket -/

/-- A multi-component PDE point vector field
`∑ i, ξ^i(z, w) ∂_{z^i} + ∑ α, η^α(z, w) ∂_{w^α}` on `(Fin p → ℝ) × (Fin q → ℝ)`. -/
@[ext] structure SystemPdeVectorField (p q : ℕ) where
  /-- Components along the independent coordinates `z : Fin p → ℝ`. -/
  xi : (Fin p → ℝ) → (Fin q → ℝ) → (Fin p → ℝ)
  /-- Components along the dependent variables `w : Fin q → ℝ`. -/
  eta : (Fin p → ℝ) → (Fin q → ℝ) → (Fin q → ℝ)

namespace SystemPdeVectorField
variable {p q : ℕ}

/-- Zero multi-component PDE point vector field. -/
instance instZero : Zero (SystemPdeVectorField p q) := ⟨⟨0, 0⟩⟩

/-- Pointwise addition of multi-component PDE point vector fields. -/
instance instAdd : Add (SystemPdeVectorField p q) := ⟨fun X Y ↦ ⟨X.xi + Y.xi, X.eta + Y.eta⟩⟩

/-- Pointwise negation of a multi-component PDE point vector field. -/
instance instNeg : Neg (SystemPdeVectorField p q) := ⟨fun X ↦ ⟨-X.xi, -X.eta⟩⟩

/-- Pointwise subtraction of multi-component PDE point vector fields. -/
instance instSub : Sub (SystemPdeVectorField p q) := ⟨fun X Y ↦ ⟨X.xi - Y.xi, X.eta - Y.eta⟩⟩

/-- Pointwise real scalar multiplication on multi-component PDE point vector fields. -/
instance instSMul : SMul ℝ (SystemPdeVectorField p q) := ⟨fun c X ↦ ⟨c • X.xi, c • X.eta⟩⟩

section AlgebraicSimp
variable (c : ℝ) (X Y : SystemPdeVectorField p q) (z : Fin p → ℝ) (w : Fin q → ℝ)

/-- Independent component of `0`. -/
@[simp] lemma zero_xi : (0 : SystemPdeVectorField p q).xi z w = 0 := by rfl

/-- Dependent component of `0`. -/
@[simp] lemma zero_eta : (0 : SystemPdeVectorField p q).eta z w = 0 := by rfl

/-- Independent component of `X + Y`. -/
@[simp] lemma add_xi : (X + Y).xi z w = X.xi z w + Y.xi z w := by rfl

/-- Dependent component of `X + Y`. -/
@[simp] lemma add_eta : (X + Y).eta z w = X.eta z w + Y.eta z w := by rfl

/-- Independent component of `-X`. -/
@[simp] lemma neg_xi : (-X).xi z w = -X.xi z w := by rfl

/-- Dependent component of `-X`. -/
@[simp] lemma neg_eta : (-X).eta z w = -X.eta z w := by rfl

/-- Independent component of `X - Y`. -/
@[simp] lemma sub_xi : (X - Y).xi z w = X.xi z w - Y.xi z w := by rfl

/-- Dependent component of `X - Y`. -/
@[simp] lemma sub_eta : (X - Y).eta z w = X.eta z w - Y.eta z w := by rfl

/-- Independent component of `c • X`. -/
@[simp] lemma smul_xi : (c • X).xi z w = c • X.xi z w := by rfl

/-- Dependent component of `c • X`. -/
@[simp] lemma smul_eta : (c • X).eta z w = c • X.eta z w := by rfl

end AlgebraicSimp

/-- Pointwise abelian group structure on `SystemPdeVectorField p q`. -/
instance instAddCommGroup : AddCommGroup (SystemPdeVectorField p q) where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]

/-- Pointwise `ℝ`-vector space structure on `SystemPdeVectorField p q`. -/
instance instModule : Module ℝ (SystemPdeVectorField p q) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

/-- Independent component of a finite sum of vector fields. -/
@[simp] lemma sum_xi {ι : Type*} (t : Finset ι) (f : ι → SystemPdeVectorField p q)
    (z : Fin p → ℝ) (w : Fin q → ℝ) : (∑ a ∈ t, f a).xi z w = ∑ a ∈ t, (f a).xi z w := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ ih => simp [Finset.sum_cons, ih]

/-- Dependent component of a finite sum of vector fields. -/
@[simp] lemma sum_eta {ι : Type*} (t : Finset ι) (f : ι → SystemPdeVectorField p q)
    (z : Fin p → ℝ) (w : Fin q → ℝ) : (∑ a ∈ t, f a).eta z w = ∑ a ∈ t, (f a).eta z w := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ ih => simp [Finset.sum_cons, ih]

/-- Independent-coordinate translation generator `∂_{z^i}`. -/
def indepTrans (q : ℕ) (i : Fin p) : SystemPdeVectorField p q :=
  ⟨fun _ _ ↦ Pi.single i 1, fun _ _ ↦ 0⟩

/-- Dependent-coordinate translation generator `∂_{w^α}`. -/
def depTrans (p : ℕ) (α : Fin q) : SystemPdeVectorField p q :=
  ⟨fun _ _ ↦ 0, fun _ _ ↦ Pi.single α 1⟩

/-- Dependent-coordinate scaling generator `w^α ∂_{w^α}`. -/
def depScale (p : ℕ) (α : Fin q) : SystemPdeVectorField p q :=
  ⟨fun _ _ ↦ 0, fun _ w ↦ w α • Pi.single α 1⟩

/-- Vertical fiber-shift generator `∑ α, g^α(z) ∂_{w^α}`. -/
def fiberShift (g : (Fin p → ℝ) → (Fin q → ℝ)) : SystemPdeVectorField p q :=
  ⟨fun _ _ ↦ 0, fun z _ ↦ g z⟩

section GeneratorSimp
variable (i : Fin p) (α : Fin q) (g : (Fin p → ℝ) → (Fin q → ℝ)) (z : Fin p → ℝ) (w : Fin q → ℝ)

/-- Definitional unfolding of `indepTrans`. -/
lemma indepTrans_def : indepTrans q i = ⟨fun _ _ ↦ Pi.single i 1, fun _ _ ↦ 0⟩ := by rfl

/-- Definitional unfolding of `depTrans`. -/
lemma depTrans_def : depTrans p α = ⟨fun _ _ ↦ 0, fun _ _ ↦ Pi.single α 1⟩ := by rfl

/-- Definitional unfolding of `depScale`. -/
lemma depScale_def : depScale p α = ⟨fun _ _ ↦ 0, fun _ w ↦ w α • Pi.single α 1⟩ := by rfl

/-- Definitional unfolding of `fiberShift`. -/
lemma fiberShift_def : fiberShift g = ⟨fun _ _ ↦ 0, fun z _ ↦ g z⟩ := by rfl

/-- Independent component of `indepTrans`. -/
@[simp] lemma indepTrans_xi : (indepTrans q i).xi z w = Pi.single i 1 := by rfl

/-- Dependent component of `indepTrans`. -/
@[simp] lemma indepTrans_eta : (indepTrans q i).eta z w = 0 := by rfl

/-- Independent component of `depTrans`. -/
@[simp] lemma depTrans_xi : (depTrans p α).xi z w = 0 := by rfl

/-- Dependent component of `depTrans`. -/
@[simp] lemma depTrans_eta : (depTrans p α).eta z w = Pi.single α 1 := by rfl

/-- Independent component of `depScale`. -/
@[simp] lemma depScale_xi : (depScale p α).xi z w = 0 := by rfl

/-- Dependent component of `depScale`. -/
@[simp] lemma depScale_eta : (depScale p α).eta z w = w α • Pi.single α 1 := by rfl

/-- Independent component of `fiberShift`. -/
@[simp] lemma fiberShift_xi : (fiberShift g).xi z w = 0 := by rfl

/-- Dependent component of `fiberShift`. -/
@[simp] lemma fiberShift_eta : (fiberShift g).eta z w = g z := by rfl

end GeneratorSimp

/-- Smoothness (`C^∞`) of both components of a point vector field on `(Fin p → ℝ) × (Fin q → ℝ)`. -/
def IsSmooth (X : SystemPdeVectorField p q) : Prop :=
  ContDiff ℝ ∞ (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ X.xi r.1 r.2) ∧
    ContDiff ℝ ∞ (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ X.eta r.1 r.2)

/-- Characterization of `IsSmooth` as smoothness of `xi` and `eta`. -/
@[simp, grind =] lemma isSmooth_iff {X : SystemPdeVectorField p q} :
    X.IsSmooth ↔
      ContDiff ℝ ∞ (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ X.xi r.1 r.2) ∧
        ContDiff ℝ ∞ (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ X.eta r.1 r.2) := by rfl

/-- Smoothness of the `xi` map of a smooth vector field. -/
lemma IsSmooth.contDiff_xi {X : SystemPdeVectorField p q} (hX : X.IsSmooth) :
    ContDiff ℝ ∞ (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ X.xi r.1 r.2) := by exact hX.1

/-- Smoothness of the `eta` map of a smooth vector field. -/
lemma IsSmooth.contDiff_eta {X : SystemPdeVectorField p q} (hX : X.IsSmooth) :
    ContDiff ℝ ∞ (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ X.eta r.1 r.2) := by exact hX.2

/-- Smoothness of each independent coordinate component `X.xi r.1 r.2 i`. -/
lemma IsSmooth.contDiff_xi_coord {X : SystemPdeVectorField p q} (hX : X.IsSmooth) (i : Fin p) :
    ContDiff ℝ ∞ (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ X.xi r.1 r.2 i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) i).contDiff.comp hX.1

/-- Smoothness of each dependent coordinate component `X.eta r.1 r.2 α`. -/
lemma IsSmooth.contDiff_eta_coord {X : SystemPdeVectorField p q} (hX : X.IsSmooth) (α : Fin q) :
    ContDiff ℝ ∞ (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ X.eta r.1 r.2 α) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) α).contDiff.comp hX.2

private def toVec (X : SystemPdeVectorField p q) (r : (Fin p → ℝ) × (Fin q → ℝ)) :
    (Fin p → ℝ) × (Fin q → ℝ) :=
  (X.xi r.1 r.2, X.eta r.1 r.2)

private lemma isSmooth_iff_toVec {X : SystemPdeVectorField p q} :
    X.IsSmooth ↔ ContDiff ℝ ∞ X.toVec :=
  ⟨fun h ↦ h.1.prodMk h.2, fun h ↦ ⟨h.fst, h.snd⟩⟩

/-- The zero vector field is smooth. -/
lemma isSmooth_zero : (0 : SystemPdeVectorField p q).IsSmooth := ⟨contDiff_const, contDiff_const⟩

/-- Smooth vector fields are closed under addition. -/
lemma IsSmooth.add {X Y : SystemPdeVectorField p q} (hX : X.IsSmooth) (hY : Y.IsSmooth) :
    (X + Y).IsSmooth := ⟨hX.1.add hY.1, hX.2.add hY.2⟩

/-- Smooth vector fields are closed under negation. -/
lemma IsSmooth.neg {X : SystemPdeVectorField p q} (hX : X.IsSmooth) : (-X).IsSmooth :=
  ⟨hX.1.neg, hX.2.neg⟩

/-- Smooth vector fields are closed under subtraction. -/
lemma IsSmooth.sub {X Y : SystemPdeVectorField p q} (hX : X.IsSmooth) (hY : Y.IsSmooth) :
    (X - Y).IsSmooth := ⟨hX.1.sub hY.1, hX.2.sub hY.2⟩

/-- Smooth vector fields are closed under scalar multiplication. -/
lemma IsSmooth.smul {X : SystemPdeVectorField p q} (hX : X.IsSmooth) (c : ℝ) :
    (c • X).IsSmooth := ⟨hX.1.const_smul c, hX.2.const_smul c⟩

/-- Smooth vector fields are closed under finite sums. -/
lemma isSmooth_sum {ι : Type*} (t : Finset ι) (f : ι → SystemPdeVectorField p q)
    (hf : ∀ a ∈ t, (f a).IsSmooth) : (∑ a ∈ t, f a).IsSmooth := by
  induction t using Finset.cons_induction with
  | empty => simpa using isSmooth_zero
  | cons a s _ ih =>
    rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

/-- Each `indepTrans` generator is smooth. -/
lemma isSmooth_indepTrans (i : Fin p) : (indepTrans q i).IsSmooth :=
  ⟨contDiff_const, contDiff_const⟩

/-- Each `depTrans` generator is smooth. -/
lemma isSmooth_depTrans (α : Fin q) : (depTrans p α).IsSmooth :=
  ⟨contDiff_const, contDiff_const⟩

/-- Each `depScale` generator is smooth. -/
lemma isSmooth_depScale (α : Fin q) : (depScale p α).IsSmooth :=
  ⟨contDiff_const,
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) α).comp
      (ContinuousLinearMap.snd ℝ (Fin p → ℝ) (Fin q → ℝ))).contDiff).smul contDiff_const⟩

/-- A `fiberShift` generator associated to a smooth profile `g` is smooth. -/
lemma isSmooth_fiberShift {g : (Fin p → ℝ) → (Fin q → ℝ)} (hg : ContDiff ℝ ∞ g) :
    (fiberShift g).IsSmooth :=
  ⟨contDiff_const, hg.comp contDiff_fst⟩

/-- Directional derivative `X(F)(z, w) = dF_(z, w)(ξ(z, w), η(z, w))` on base functions. -/
noncomputable def actionBase (X : SystemPdeVectorField p q)
    (F : (Fin p → ℝ) × (Fin q → ℝ) → ℝ) (z : Fin p → ℝ) (w : Fin q → ℝ) : ℝ :=
  fderiv ℝ F (z, w) (X.xi z w, X.eta z w)

section ActionSimp
variable (c : ℝ) (X Y : SystemPdeVectorField p q) (F : (Fin p → ℝ) × (Fin q → ℝ) → ℝ)
  (z : Fin p → ℝ) (w : Fin q → ℝ)

/-- Definitional unfolding of `actionBase`. -/
lemma actionBase_def : X.actionBase F z w = fderiv ℝ F (z, w) (X.xi z w, X.eta z w) := by rfl

/-- `0` acts trivially on every base function. -/
@[simp] lemma actionBase_zero_left : (0 : SystemPdeVectorField p q).actionBase F z w = 0 := by
  rw [actionBase_def, zero_xi, zero_eta]; exact map_zero _

/-- Any vector field annihilates the zero base function. -/
@[simp] lemma actionBase_zero_right :
    X.actionBase (0 : (Fin p → ℝ) × (Fin q → ℝ) → ℝ) z w = 0 := by
  simp [actionBase_def]

/-- Any vector field annihilates constant base functions. -/
@[simp] lemma actionBase_const : X.actionBase (fun _ ↦ c) z w = 0 := by simp [actionBase_def]

/-- Left additivity of `actionBase`. -/
@[simp] lemma actionBase_add_left :
    (X + Y).actionBase F z w = X.actionBase F z w + Y.actionBase F z w := by
  simp only [actionBase_def, add_xi, add_eta, ← Prod.mk_add_mk, map_add]

/-- Left negation rule for `actionBase`. -/
@[simp] lemma actionBase_neg_left : (-X).actionBase F z w = -X.actionBase F z w := by
  simp only [actionBase_def, neg_xi, neg_eta, ← Prod.neg_mk, map_neg]

/-- Left subtraction rule for `actionBase`. -/
@[simp] lemma actionBase_sub_left :
    (X - Y).actionBase F z w = X.actionBase F z w - Y.actionBase F z w := by
  simp only [actionBase_def, sub_xi, sub_eta, ← Prod.mk_sub_mk, map_sub]

/-- Left scalar-multiplication rule for `actionBase`. -/
@[simp] lemma actionBase_smul_left : (c • X).actionBase F z w = c * X.actionBase F z w := by
  simp only [actionBase_def, smul_xi, smul_eta, ← Prod.smul_mk, map_smul, smul_eq_mul]

/-- Right scalar-multiplication rule for `actionBase`. -/
@[simp] lemma actionBase_smul_right :
    X.actionBase (fun r ↦ c * F r) z w = c * X.actionBase F z w := by
  simp only [actionBase_def, fderiv_const_mul_uncond, smul_apply, smul_eq_mul]

end ActionSimp

variable {X Y Z : SystemPdeVectorField p q} {F G : (Fin p → ℝ) × (Fin q → ℝ) → ℝ}
  {z : Fin p → ℝ} {w : Fin q → ℝ}

/-- Coordinate expansion `X(F) = ∑ i, ξ^i ∂_{z^i} F + ∑ α, η^α ∂_{w^α} F` for differentiable `F`.
-/
theorem actionBase_eq_coord_sum (X : SystemPdeVectorField p q)
    (hF : DifferentiableAt ℝ F (z, w)) :
    X.actionBase F z w =
      (∑ i : Fin p, X.xi z w i * sysIndepPartial i F z w) +
        ∑ α : Fin q, X.eta z w α * sysDepPartial α F z w := by
  rw [actionBase_def, fderiv_eq_sysIndep_sysDep_sum hF]; simp only [mul_comm]

/-- Right additivity of `actionBase` on differentiable base functions. -/
lemma actionBase_add_right (X : SystemPdeVectorField p q) (hF : DifferentiableAt ℝ F (z, w))
    (hG : DifferentiableAt ℝ G (z, w)) :
    X.actionBase (fun r ↦ F r + G r) z w = X.actionBase F z w + X.actionBase G z w := by
  rw [actionBase_def, fderiv_fun_add hF hG, add_apply]; rfl

/-- Right subtraction rule for `actionBase` on differentiable base functions. -/
lemma actionBase_sub_right (X : SystemPdeVectorField p q) (hF : DifferentiableAt ℝ F (z, w))
    (hG : DifferentiableAt ℝ G (z, w)) :
    X.actionBase (fun r ↦ F r - G r) z w = X.actionBase F z w - X.actionBase G z w := by
  rw [actionBase_def, fderiv_fun_sub hF hG, sub_apply]; rfl

/-- If `X` and `F` are smooth, then `X.actionBase F` is smooth on `(Fin p → ℝ) × (Fin q → ℝ)`. -/
lemma IsSmooth.contDiff_actionBase (hX : X.IsSmooth) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ X.actionBase F r.1 r.2) :=
  (hF.fderiv_right (by simp)).clm_apply (isSmooth_iff_toVec.mp hX)

/-- Lie bracket `[X, Y]` of two point vector fields on `(Fin p → ℝ) × (Fin q → ℝ)`. -/
noncomputable def lieBracket (X Y : SystemPdeVectorField p q) : SystemPdeVectorField p q where
  xi z w i := X.actionBase (fun r ↦ Y.xi r.1 r.2 i) z w -
    Y.actionBase (fun r ↦ X.xi r.1 r.2 i) z w
  eta z w α := X.actionBase (fun r ↦ Y.eta r.1 r.2 α) z w -
    Y.actionBase (fun r ↦ X.eta r.1 r.2 α) z w

section LieSimp
variable (c : ℝ) (X Y : SystemPdeVectorField p q) (z : Fin p → ℝ) (w : Fin q → ℝ)
  (i : Fin p) (α : Fin q)

/-- Definitional unfolding of `lieBracket`. -/
lemma lieBracket_def :
    X.lieBracket Y =
      ⟨fun z w i ↦ X.actionBase (fun r ↦ Y.xi r.1 r.2 i) z w -
          Y.actionBase (fun r ↦ X.xi r.1 r.2 i) z w,
        fun z w α ↦ X.actionBase (fun r ↦ Y.eta r.1 r.2 α) z w -
          Y.actionBase (fun r ↦ X.eta r.1 r.2 α) z w⟩ := by rfl

/-- Independent coordinate component of `X.lieBracket Y`. -/
@[simp] lemma lieBracket_xi : (X.lieBracket Y).xi z w i =
    X.actionBase (fun r ↦ Y.xi r.1 r.2 i) z w -
      Y.actionBase (fun r ↦ X.xi r.1 r.2 i) z w := by rfl

/-- Dependent coordinate component of `X.lieBracket Y`. -/
@[simp] lemma lieBracket_eta : (X.lieBracket Y).eta z w α =
    X.actionBase (fun r ↦ Y.eta r.1 r.2 α) z w -
      Y.actionBase (fun r ↦ X.eta r.1 r.2 α) z w := by rfl

/-- Skew-symmetry of the Lie bracket: `[X, Y] = -[Y, X]`. -/
theorem lieBracket_skew : X.lieBracket Y = -(Y.lieBracket X) := by
  ext z w k <;> simp [neg_sub]

/-- Self-bracket vanishes: `[X, X] = 0`. -/
@[simp] lemma lieBracket_self : X.lieBracket X = 0 := by ext <;> simp

/-- Left bracket with `0` vanishes. -/
@[simp] lemma lieBracket_zero_left : (0 : SystemPdeVectorField p q).lieBracket Y = 0 := by
  ext z w k <;> simp

/-- Right bracket with `0` vanishes. -/
@[simp] lemma lieBracket_zero_right : X.lieBracket 0 = 0 := by
  rw [lieBracket_skew, lieBracket_zero_left, neg_zero]

/-- Left scalar linearity of `lieBracket`. -/
lemma lieBracket_smul_left : (c • X).lieBracket Y = c • (X.lieBracket Y) := by
  ext z w k <;> simp [mul_sub]

/-- Right scalar linearity of `lieBracket`. -/
lemma lieBracket_smul_right : X.lieBracket (c • Y) = c • (X.lieBracket Y) := by
  rw [lieBracket_skew, lieBracket_smul_left, ← smul_neg, ← lieBracket_skew]

/-- Left negation rule for `lieBracket`. -/
@[simp] lemma lieBracket_neg_left : (-X).lieBracket Y = -(X.lieBracket Y) := by
  simpa using lieBracket_smul_left (-1 : ℝ) X Y

/-- Right negation rule for `lieBracket`. -/
@[simp] lemma lieBracket_neg_right : X.lieBracket (-Y) = -(X.lieBracket Y) := by
  simpa using lieBracket_smul_right (-1 : ℝ) X Y

end LieSimp

/-- Left additivity of `lieBracket` on differentiable point vector fields. -/
theorem lieBracket_add_left
    (hXxi : ∀ i, Differentiable ℝ (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ X.xi r.1 r.2 i))
    (hYxi : ∀ i, Differentiable ℝ (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ Y.xi r.1 r.2 i))
    (hXeta : ∀ α, Differentiable ℝ (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ X.eta r.1 r.2 α))
    (hYeta : ∀ α, Differentiable ℝ (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ Y.eta r.1 r.2 α)) :
    (X + Y).lieBracket Z = X.lieBracket Z + Y.lieBracket Z := by
  ext z w k
  · simp only [lieBracket_xi, add_xi, Pi.add_apply, actionBase_add_left]
    rw [actionBase_add_right Z (hXxi k (z, w)) (hYxi k (z, w))]; ring
  · simp only [lieBracket_eta, add_eta, Pi.add_apply, actionBase_add_left]
    rw [actionBase_add_right Z (hXeta k (z, w)) (hYeta k (z, w))]; ring

/-- Right additivity of `lieBracket` on differentiable point vector fields. -/
theorem lieBracket_add_right
    (hYxi : ∀ i, Differentiable ℝ (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ Y.xi r.1 r.2 i))
    (hZxi : ∀ i, Differentiable ℝ (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ Z.xi r.1 r.2 i))
    (hYeta : ∀ α, Differentiable ℝ (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ Y.eta r.1 r.2 α))
    (hZeta : ∀ α, Differentiable ℝ (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ Z.eta r.1 r.2 α)) :
    X.lieBracket (Y + Z) = X.lieBracket Y + X.lieBracket Z := by
  rw [lieBracket_skew, lieBracket_add_left hYxi hZxi hYeta hZeta, neg_add, ← lieBracket_skew,
    ← lieBracket_skew]

/-- Left additivity of `lieBracket` on smooth point vector fields. -/
lemma IsSmooth.lieBracket_add_left (hX : X.IsSmooth) (hY : Y.IsSmooth)
    (Z : SystemPdeVectorField p q) :
    (X + Y).lieBracket Z = X.lieBracket Z + Y.lieBracket Z :=
  SystemPdeVectorField.lieBracket_add_left
    (fun i ↦ (hX.contDiff_xi_coord i).differentiable (by simp))
    (fun i ↦ (hY.contDiff_xi_coord i).differentiable (by simp))
    (fun α ↦ (hX.contDiff_eta_coord α).differentiable (by simp))
    (fun α ↦ (hY.contDiff_eta_coord α).differentiable (by simp))

/-- Right additivity of `lieBracket` on smooth point vector fields. -/
lemma IsSmooth.lieBracket_add_right (X : SystemPdeVectorField p q)
    (hY : Y.IsSmooth) (hZ : Z.IsSmooth) :
    X.lieBracket (Y + Z) = X.lieBracket Y + X.lieBracket Z :=
  SystemPdeVectorField.lieBracket_add_right
    (fun i ↦ (hY.contDiff_xi_coord i).differentiable (by simp))
    (fun i ↦ (hZ.contDiff_xi_coord i).differentiable (by simp))
    (fun α ↦ (hY.contDiff_eta_coord α).differentiable (by simp))
    (fun α ↦ (hZ.contDiff_eta_coord α).differentiable (by simp))

private lemma toVec_lieBracket_eq (hX : DifferentiableAt ℝ X.toVec (z, w))
    (hY : DifferentiableAt ℝ Y.toVec (z, w)) :
    (X.lieBracket Y).toVec (z, w) = VectorField.lieBracket ℝ X.toVec Y.toVec (z, w) := by
  have hproj_xi : ∀ (W : SystemPdeVectorField p q) (hW : DifferentiableAt ℝ W.toVec (z, w))
      (i : Fin p) (v : (Fin p → ℝ) × (Fin q → ℝ)),
      fderiv ℝ (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ W.xi r.1 r.2 i) (z, w) v =
        (fderiv ℝ W.toVec (z, w) v).1 i := fun W hW i v ↦ by
    let π : (Fin p → ℝ) × (Fin q → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (Fin p → ℝ) (Fin q → ℝ))
    simpa [π, toVec, Function.comp_def] using
      congrArg (· v) (π.hasFDerivAt.comp (z, w) hW.hasFDerivAt).fderiv
  have hproj_eta : ∀ (W : SystemPdeVectorField p q) (hW : DifferentiableAt ℝ W.toVec (z, w))
      (α : Fin q) (v : (Fin p → ℝ) × (Fin q → ℝ)),
      fderiv ℝ (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ W.eta r.1 r.2 α) (z, w) v =
        (fderiv ℝ W.toVec (z, w) v).2 α := fun W hW α v ↦ by
    let π : (Fin p → ℝ) × (Fin q → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) α).comp
        (ContinuousLinearMap.snd ℝ (Fin p → ℝ) (Fin q → ℝ))
    simpa [π, toVec, Function.comp_def] using
      congrArg (· v) (π.hasFDerivAt.comp (z, w) hW.hasFDerivAt).fderiv
  ext k
  · simp only [toVec, lieBracket_xi, actionBase_def, VectorField.lieBracket, Prod.fst_sub,
      Pi.sub_apply]
    change fderiv ℝ (fun r ↦ Y.xi r.1 r.2 k) (z, w) (X.toVec (z, w)) -
        fderiv ℝ (fun r ↦ X.xi r.1 r.2 k) (z, w) (Y.toVec (z, w)) =
      (fderiv ℝ Y.toVec (z, w) (X.toVec (z, w))).1 k -
        (fderiv ℝ X.toVec (z, w) (Y.toVec (z, w))).1 k
    rw [hproj_xi Y hY k (X.toVec (z, w)), hproj_xi X hX k (Y.toVec (z, w))]
  · simp only [toVec, lieBracket_eta, actionBase_def, VectorField.lieBracket, Prod.snd_sub,
      Pi.sub_apply]
    change fderiv ℝ (fun r ↦ Y.eta r.1 r.2 k) (z, w) (X.toVec (z, w)) -
        fderiv ℝ (fun r ↦ X.eta r.1 r.2 k) (z, w) (Y.toVec (z, w)) =
      (fderiv ℝ Y.toVec (z, w) (X.toVec (z, w))).2 k -
        (fderiv ℝ X.toVec (z, w) (Y.toVec (z, w))).2 k
    rw [hproj_eta Y hY k (X.toVec (z, w)), hproj_eta X hX k (Y.toVec (z, w))]

/-- Smooth multi-component PDE point vector fields are closed under `lieBracket`. -/
theorem IsSmooth.lieBracket (hX : X.IsSmooth) (hY : Y.IsSmooth) : (X.lieBracket Y).IsSmooth := by
  rw [isSmooth_iff_toVec] at hX hY ⊢
  have heq : (X.lieBracket Y).toVec = VectorField.lieBracket ℝ X.toVec Y.toVec :=
    funext fun r ↦ toVec_lieBracket_eq (hX.differentiable (by simp) r)
      (hY.differentiable (by simp) r)
  rw [heq]; exact hX.lieBracket_vectorField hY (by simp)

/-- **Action commutator theorem**: `[X, Y](F) = X(Y(F)) - Y(X(F))` for smooth `X, Y` and `C²` `F`.
-/
theorem actionBase_lieBracket (hX : X.IsSmooth) (hY : Y.IsSmooth)
    (hF : ContDiffAt ℝ 2 F (z, w)) :
    (X.lieBracket Y).actionBase F z w =
      X.actionBase (fun r ↦ Y.actionBase F r.1 r.2) z w -
        Y.actionBase (fun r ↦ X.actionBase F r.1 r.2) z w := by
  have hXd := (isSmooth_iff_toVec.mp hX).differentiable (by simp) (z, w)
  have hYd := (isSmooth_iff_toVec.mp hY).differentiable (by simp) (z, w)
  have hbr := toVec_lieBracket_eq hXd hYd
  change fderiv ℝ F (z, w) ((X.lieBracket Y).toVec (z, w)) = _
  rw [hbr, VectorField.fderiv_apply_lieBracket hF (by simp) hXd hYd]; rfl

/-- Smooth specialization of `actionBase_lieBracket` for `ContDiff ℝ ∞ F`. -/
theorem actionBase_lieBracket_of_contDiff (hX : X.IsSmooth) (hY : Y.IsSmooth)
    (hF : ContDiff ℝ ∞ F) (z : Fin p → ℝ) (w : Fin q → ℝ) :
    (X.lieBracket Y).actionBase F z w =
      X.actionBase (fun r ↦ Y.actionBase F r.1 r.2) z w -
        Y.actionBase (fun r ↦ X.actionBase F r.1 r.2) z w :=
  actionBase_lieBracket hX hY ((hF.of_le (by simp)).contDiffAt)

/-- **Leibniz derivation identity** `[X, [Y, Z]] = [[X, Y], Z] + [Y, [X, Z]]` for smooth point
vector fields. -/
theorem lieBracket_leibniz (hX : X.IsSmooth) (hY : Y.IsSmooth) (hZ : Z.IsSmooth) :
    X.lieBracket (Y.lieBracket Z) =
      (X.lieBracket Y).lieBracket Z + Y.lieBracket (X.lieBracket Z) := by
  have hYZ := hY.lieBracket hZ; have hXY := hX.lieBracket hY; have hXZ := hX.lieBracket hZ
  rw [isSmooth_iff_toVec] at hX hY hZ hYZ hXY hXZ
  have hvec : ∀ r : (Fin p → ℝ) × (Fin q → ℝ),
      (X.lieBracket (Y.lieBracket Z)).toVec r =
        ((X.lieBracket Y).lieBracket Z).toVec r +
          (Y.lieBracket (X.lieBracket Z)).toVec r := fun r ↦ by
    have eYZ : (Y.lieBracket Z).toVec = VectorField.lieBracket ℝ Y.toVec Z.toVec :=
      funext fun s ↦ toVec_lieBracket_eq (hY.differentiable (by simp) s)
        (hZ.differentiable (by simp) s)
    have eXY : (X.lieBracket Y).toVec = VectorField.lieBracket ℝ X.toVec Y.toVec :=
      funext fun s ↦ toVec_lieBracket_eq (hX.differentiable (by simp) s)
        (hY.differentiable (by simp) s)
    have eXZ : (X.lieBracket Z).toVec = VectorField.lieBracket ℝ X.toVec Z.toVec :=
      funext fun s ↦ toVec_lieBracket_eq (hX.differentiable (by simp) s)
        (hZ.differentiable (by simp) s)
    rw [toVec_lieBracket_eq (hX.differentiable (by simp) r) (hYZ.differentiable (by simp) r),
      toVec_lieBracket_eq (hXY.differentiable (by simp) r) (hZ.differentiable (by simp) r),
      toVec_lieBracket_eq (hY.differentiable (by simp) r) (hXZ.differentiable (by simp) r),
      eYZ, eXY, eXZ]
    exact VectorField.leibniz_identity_lieBracket (𝕜 := ℝ) (n := ∞) (by simp)
      hX.contDiffAt hY.contDiffAt hZ.contDiffAt
  ext z w k
  · simpa [toVec] using congrFun (congrArg Prod.fst (hvec (z, w))) k
  · simpa [toVec] using congrFun (congrArg Prod.snd (hvec (z, w))) k

/-- **Jacobi identity** `[X, [Y, Z]] + [Y, [Z, X]] + [Z, [X, Y]] = 0` for smooth point vector
fields. -/
theorem lieBracket_jacobi (hX : X.IsSmooth) (hY : Y.IsSmooth) (hZ : Z.IsSmooth) :
    X.lieBracket (Y.lieBracket Z) + Y.lieBracket (Z.lieBracket X) +
      Z.lieBracket (X.lieBracket Y) = 0 := by
  rw [lieBracket_leibniz hX hY hZ, lieBracket_skew (X.lieBracket Y) Z,
    lieBracket_skew X Z, lieBracket_neg_right]
  abel

end SystemPdeVectorField

/-! ### 3. Bundled Lie algebra of smooth multi-component PDE point vector fields -/

/-- Bundled smooth (`C^∞`) multi-component PDE point vector field on `(Fin p → ℝ) × (Fin q → ℝ)`.
-/
@[ext] structure SmoothSystemPdeVectorField (p q : ℕ) where
  /-- Underlying point vector field. -/
  toVectorField : SystemPdeVectorField p q
  /-- Smoothness witness of the underlying point vector field. -/
  isSmooth' : toVectorField.IsSmooth

namespace SmoothSystemPdeVectorField
variable {p q : ℕ}

/-- Smoothness of `X.toVectorField`. -/
lemma isSmooth (X : SmoothSystemPdeVectorField p q) : X.toVectorField.IsSmooth := by
  exact X.isSmooth'

/-- Zero smooth point vector field. -/
instance instZero : Zero (SmoothSystemPdeVectorField p q) :=
  ⟨⟨0, SystemPdeVectorField.isSmooth_zero⟩⟩

/-- Addition of smooth point vector fields. -/
instance instAdd : Add (SmoothSystemPdeVectorField p q) :=
  ⟨fun X Y ↦ ⟨X.toVectorField + Y.toVectorField, X.isSmooth'.add Y.isSmooth'⟩⟩

/-- Negation of a smooth point vector field. -/
instance instNeg : Neg (SmoothSystemPdeVectorField p q) :=
  ⟨fun X ↦ ⟨-X.toVectorField, X.isSmooth'.neg⟩⟩

/-- Subtraction of smooth point vector fields. -/
instance instSub : Sub (SmoothSystemPdeVectorField p q) :=
  ⟨fun X Y ↦ ⟨X.toVectorField - Y.toVectorField, X.isSmooth'.sub Y.isSmooth'⟩⟩

/-- Real scalar multiplication on smooth point vector fields. -/
instance instSMul : SMul ℝ (SmoothSystemPdeVectorField p q) :=
  ⟨fun c X ↦ ⟨c • X.toVectorField, X.isSmooth'.smul c⟩⟩

/-- Lie bracket on smooth point vector fields. -/
noncomputable instance instBracket :
    Bracket (SmoothSystemPdeVectorField p q) (SmoothSystemPdeVectorField p q) :=
  ⟨fun X Y ↦ ⟨X.toVectorField.lieBracket Y.toVectorField, X.isSmooth'.lieBracket Y.isSmooth'⟩⟩

section ProjectionSimp
variable (c : ℝ) (X Y : SmoothSystemPdeVectorField p q)

/-- Underlying vector field of `0`. -/
@[simp] lemma toVectorField_zero : (0 : SmoothSystemPdeVectorField p q).toVectorField = 0 := by rfl

/-- Underlying vector field of `X + Y`. -/
@[simp] lemma toVectorField_add :
    (X + Y).toVectorField = X.toVectorField + Y.toVectorField := by rfl

/-- Underlying vector field of `-X`. -/
@[simp] lemma toVectorField_neg : (-X).toVectorField = -X.toVectorField := by rfl

/-- Underlying vector field of `X - Y`. -/
@[simp] lemma toVectorField_sub :
    (X - Y).toVectorField = X.toVectorField - Y.toVectorField := by rfl

/-- Underlying vector field of `c • X`. -/
@[simp] lemma toVectorField_smul : (c • X).toVectorField = c • X.toVectorField := by rfl

/-- Underlying vector field of `⁅X, Y⁆`. -/
@[simp] lemma toVectorField_bracket :
    ⁅X, Y⁆.toVectorField = X.toVectorField.lieBracket Y.toVectorField := by rfl

end ProjectionSimp

/-- Abelian group structure on `SmoothSystemPdeVectorField p q`. -/
instance instAddCommGroup : AddCommGroup (SmoothSystemPdeVectorField p q) where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := by ext1; exact add_assoc _ _ _
  zero_add _ := by ext1; exact zero_add _
  add_zero _ := by ext1; exact add_zero _
  add_comm _ _ := by ext1; exact add_comm _ _
  neg_add_cancel _ := by ext1; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext1; exact sub_eq_add_neg _ _

/-- `ℝ`-vector space structure on `SmoothSystemPdeVectorField p q`. -/
instance instModule : Module ℝ (SmoothSystemPdeVectorField p q) where
  one_smul _ := by ext1; exact one_smul ℝ _
  mul_smul _ _ _ := by ext1; exact mul_smul _ _ _
  smul_zero _ := by ext1; exact smul_zero _
  smul_add _ _ _ := by ext1; exact smul_add _ _ _
  add_smul _ _ _ := by ext1; exact add_smul _ _ _
  zero_smul _ := by ext1; exact zero_smul ℝ _

/-- Underlying vector field of a finite sum of smooth point vector fields. -/
@[simp] lemma toVectorField_sum {ι : Type*} (t : Finset ι)
    (f : ι → SmoothSystemPdeVectorField p q) :
    (∑ a ∈ t, f a).toVectorField = ∑ a ∈ t, (f a).toVectorField := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ ih => simp [Finset.sum_cons, ih]

/-- Genuine `LieRing` structure on `SmoothSystemPdeVectorField p q`. -/
noncomputable instance instLieRing : LieRing (SmoothSystemPdeVectorField p q) where
  add_lie X Y Z := by ext1; exact X.isSmooth'.lieBracket_add_left Y.isSmooth' Z.toVectorField
  lie_add X Y Z := by ext1; exact Y.isSmooth'.lieBracket_add_right X.toVectorField Z.isSmooth'
  lie_self X := by ext1; exact SystemPdeVectorField.lieBracket_self X.toVectorField
  leibniz_lie X Y Z := by
    ext1; exact SystemPdeVectorField.lieBracket_leibniz X.isSmooth' Y.isSmooth' Z.isSmooth'

/-- Genuine real `LieAlgebra ℝ` structure on `SmoothSystemPdeVectorField p q`. -/
noncomputable instance instLieAlgebra : LieAlgebra ℝ (SmoothSystemPdeVectorField p q) where
  lie_smul c X Y := by
    ext1; exact SystemPdeVectorField.lieBracket_smul_right c X.toVectorField Y.toVectorField

/-- Bundled smooth independent-coordinate translation generator `∂_{z^i}`. -/
def indepTrans (q : ℕ) (i : Fin p) : SmoothSystemPdeVectorField p q :=
  ⟨SystemPdeVectorField.indepTrans q i, SystemPdeVectorField.isSmooth_indepTrans i⟩

/-- Bundled smooth dependent-coordinate translation generator `∂_{w^α}`. -/
def depTrans (p : ℕ) (α : Fin q) : SmoothSystemPdeVectorField p q :=
  ⟨SystemPdeVectorField.depTrans p α, SystemPdeVectorField.isSmooth_depTrans α⟩

/-- Bundled smooth dependent-coordinate scaling generator `w^α ∂_{w^α}`. -/
def depScale (p : ℕ) (α : Fin q) : SmoothSystemPdeVectorField p q :=
  ⟨SystemPdeVectorField.depScale p α, SystemPdeVectorField.isSmooth_depScale α⟩

/-- Bundled smooth vertical fiber-shift generator `∑ α, g^α(z) ∂_{w^α}` for smooth `g`. -/
def fiberShift (g : (Fin p → ℝ) → (Fin q → ℝ)) (hg : ContDiff ℝ ∞ g) :
    SmoothSystemPdeVectorField p q :=
  ⟨SystemPdeVectorField.fiberShift g, SystemPdeVectorField.isSmooth_fiberShift hg⟩

/-- Underlying vector field of `SmoothSystemPdeVectorField.indepTrans`. -/
@[simp] lemma toVectorField_indepTrans (i : Fin p) :
    (indepTrans q i).toVectorField = SystemPdeVectorField.indepTrans q i := by rfl

/-- Underlying vector field of `SmoothSystemPdeVectorField.depTrans`. -/
@[simp] lemma toVectorField_depTrans (α : Fin q) :
    (depTrans p α).toVectorField = SystemPdeVectorField.depTrans p α := by rfl

/-- Underlying vector field of `SmoothSystemPdeVectorField.depScale`. -/
@[simp] lemma toVectorField_depScale (α : Fin q) :
    (depScale p α).toVectorField = SystemPdeVectorField.depScale p α := by rfl

/-- Underlying vector field of `SmoothSystemPdeVectorField.fiberShift`. -/
@[simp] lemma toVectorField_fiberShift (g : (Fin p → ℝ) → (Fin q → ℝ)) (hg : ContDiff ℝ ∞ g) :
    (fiberShift g hg).toVectorField = SystemPdeVectorField.fiberShift g := by rfl

end SmoothSystemPdeVectorField

/-! ### 4. Canonical multi-component 1-jets, 2-jets, and quadratic realization -/

/-- Canonical first-order jet space `(z, w, w₁)` for `q` dependent fields over `p` independent
coordinates. -/
abbrev SystemJet1 (p q : ℕ) := (Fin p → ℝ) × (Fin q → ℝ) × (Fin q → Fin p → ℝ)

/-- Canonical second-order jet space `(z, w, w₁, w₂)` for `q` dependent fields over `p`
independent coordinates. -/
abbrev SystemJet2 (p q : ℕ) :=
  (Fin p → ℝ) × (Fin q → ℝ) × (Fin q → Fin p → ℝ) × (Fin q → Fin p → Fin p → ℝ)

section SystemJets
variable {p q : ℕ}

/-- First-order jet extension `j¹w(z) = (z, w(z), ∂w(z))` of `w : (Fin p → ℝ) → (Fin q → ℝ)`. -/
noncomputable def sysJet1Ext (w : (Fin p → ℝ) → (Fin q → ℝ)) (z : Fin p → ℝ) : SystemJet1 p q :=
  (z, w z, fun α i ↦ spatialPartial i (fun y ↦ w y α) z)

/-- Second-order jet extension `j²w(z) = (z, w(z), ∂w(z), ∂²w(z))` of
`w : (Fin p → ℝ) → (Fin q → ℝ)`. -/
noncomputable def sysJet2Ext (w : (Fin p → ℝ) → (Fin q → ℝ)) (z : Fin p → ℝ) : SystemJet2 p q :=
  (z, w z, (fun α i ↦ spatialPartial i (fun y ↦ w y α) z),
    fun α i j ↦ spatialPartial i (spatialPartial j (fun y ↦ w y α)) z)

/-- Definitional unfolding of `sysJet1Ext`. -/
lemma sysJet1Ext_def (w : (Fin p → ℝ) → (Fin q → ℝ)) (z : Fin p → ℝ) :
    sysJet1Ext w z = (z, w z, fun α i ↦ spatialPartial i (fun y ↦ w y α) z) := by rfl

/-- Definitional unfolding of `sysJet2Ext`. -/
lemma sysJet2Ext_def (w : (Fin p → ℝ) → (Fin q → ℝ)) (z : Fin p → ℝ) :
    sysJet2Ext w z = (z, w z, (fun α i ↦ spatialPartial i (fun y ↦ w y α) z),
      fun α i j ↦ spatialPartial i (spatialPartial j (fun y ↦ w y α)) z) := by rfl

/-- Hessian symmetry condition `w₂ α i j = w₂ α j i` on second-order system jet arrays. -/
def IsSymmSysJet2 (w₂ : Fin q → Fin p → Fin p → ℝ) : Prop :=
  ∀ α i j, w₂ α i j = w₂ α j i

/-- Characterization of `IsSymmSysJet2`. -/
@[simp, grind =] lemma isSymmSysJet2_iff {w₂ : Fin q → Fin p → Fin p → ℝ} :
    IsSymmSysJet2 w₂ ↔ ∀ α i j, w₂ α i j = w₂ α j i := by rfl

/-- If `w` is `C²` at `z`, then the second-order component of `sysJet2Ext w z` satisfies
`IsSymmSysJet2`. -/
theorem isSymmSysJet2_sysJet2Ext {w : (Fin p → ℝ) → (Fin q → ℝ)} {z : Fin p → ℝ}
    (hw : ContDiffAt ℝ 2 w z) :
    IsSymmSysJet2 (sysJet2Ext w z).2.2.2 := by
  rw [isSymmSysJet2_iff, sysJet2Ext_def]
  intro α i j
  dsimp only
  have hwα : ContDiffAt ℝ 2 (fun y : Fin p → ℝ ↦ w y α) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) α).contDiff.contDiffAt.comp z hw
  exact spatialPartial_comm i j hwα

/-- **Smooth 2-jet realization theorem**: an algebraic 2-jet `(z₀, w₀, w₁, w₂) : SystemJet2 p q`
is realized as `sysJet2Ext w z₀` for a smooth field `w : (Fin p → ℝ) → (Fin q → ℝ)` if and only if
`IsSymmSysJet2 w₂` holds. -/
theorem exists_contDiff_sysJet2Ext_eq (z₀ : Fin p → ℝ) (w₀ : Fin q → ℝ)
    (w₁ : Fin q → Fin p → ℝ) (w₂ : Fin q → Fin p → Fin p → ℝ) :
    (∃ w : (Fin p → ℝ) → (Fin q → ℝ),
      ContDiff ℝ ∞ w ∧ sysJet2Ext w z₀ = (z₀, w₀, w₁, w₂)) ↔
      IsSymmSysJet2 w₂ := by
  constructor
  · rintro ⟨w, hw, hext⟩
    have hsym := isSymmSysJet2_sysJet2Ext ((hw.of_le (by simp)).contDiffAt (x := z₀))
    simpa [hext] using hsym
  · intro hsym
    rw [isSymmSysJet2_iff] at hsym
    have hex : ∀ α : Fin q, ∃ u : (Fin p → ℝ) → ℝ,
        ContDiff ℝ ∞ u ∧ jet3Ext u z₀ = (z₀, w₀ α, w₁ α, w₂ α, 0) :=
      fun α ↦ (exists_contDiff_jet3Ext_eq z₀ (w₀ α) (w₁ α) (w₂ α) 0).mpr
        (isSymmJet3_iff.mpr ⟨fun i j ↦ hsym α i j, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩)
    choose u hu hext using hex
    refine ⟨fun z α ↦ u α z, contDiff_pi.mpr hu, ?_⟩
    simp only [sysJet2Ext_def, Prod.mk.injEq, true_and]
    refine ⟨?_, ?_, ?_⟩
    · funext α
      simpa [jet3Ext_def] using congrArg (fun r : ScalarJet3 p ↦ r.2.1) (hext α)
    · funext α i
      simpa [jet3Ext_def] using congrFun (congrArg (fun r : ScalarJet3 p ↦ r.2.2.1) (hext α)) i
    · funext α i j
      simpa [jet3Ext_def] using
        congrFun (congrFun (congrArg (fun r : ScalarJet3 p ↦ r.2.2.2.1) (hext α)) i) j

end SystemJets

end Manifold
