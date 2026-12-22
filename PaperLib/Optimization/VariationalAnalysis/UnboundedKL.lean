module

public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Basic
public import PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import PaperLib.ModelTheory.OMinimality.Monotonicity.Global
import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Unbounded O-Minimal Kurdyka–Łojasiewicz Inequality

This module establishes the unbounded Kurdyka–Łojasiewicz (`KL`) inequality for real-valued
functions definable in an arbitrary geometric o-minimal structure expanding the real ordered field
(after Kurdyka, *Ann. Inst. Fourier* 48(3), 1998; van den Dries, *Tame Topology and O-Minimal
Structures*, 1998; and Ji and Telgarsky, *NeurIPS* 33, 2020) under standard Lean axioms.

1. **Smooth desingularizing functions (`IsSmoothDesingularizingOn`)**: `C¹` desingularizing
   profiles on `[0, ν)` without concavity assumptions, together with strict monotonicity,
   positivity, horizon restriction, and bridges from `TauCeti.IsDesingularizingOn` and
   `TauCeti.lojasiewiczProfile`.
2. **Radial and spherical gradient decomposition (`radialGrad`, `sphericalGrad`)**: orthogonal
   decomposition `gradient f x = radialGrad f x + sphericalGrad f x` on an arbitrary real Hilbert
   space, Pythagorean norm identity, norm bounds, negation, and additive-constant invariance.
3. **Unbounded o-minimal Kurdyka–Łojasiewicz theorem (`exists_unbounded_oMinimal_kl`)**: on any
   open exterior domain `Ω ⊆ EuclideanSpace ℝ (Fin k)` with `∀ x ∈ Ω, 1 < ‖x‖`, any `D`-definable
   function `f` admits a `D`-definable smooth desingularizing function `Ψ` on `[0, ν)` such that
   `1 ≤ deriv Ψ (f x) * ‖x‖ * ‖gradient f x‖` at every differentiable point `x ∈ Ω` with
   `f x ∈ Set.Ioo 0 ν` satisfying the radial-spherical cone bound
   `c * ‖x‖ ^ η * ‖radialGrad f x‖ ≤ ‖sphericalGrad f x‖`.
4. **Base-case benchmark and cone-condition sharpness**: explicit unbounded `KL` bound for the
   homogeneous degree-zero rational function `x₂² / (x₁² + x₂²)` on `{x | 1 < ‖x‖}`, and failure
   of any smooth desingularizing `KL` inequality for `‖x‖⁻²` when the cone bound is omitted.

## Main declarations

- `VariationalAnalysis.IsSmoothDesingularizingOn`,
  `VariationalAnalysis.isSmoothDesingularizingOn_of_isDesingularizingOn`,
  `VariationalAnalysis.isSmoothDesingularizingOn_lojasiewiczProfile`.
- `VariationalAnalysis.radialGrad`, `VariationalAnalysis.sphericalGrad`,
  `VariationalAnalysis.radialGrad_eq_inner_unit`,
  `VariationalAnalysis.inner_sphericalGrad_self_eq_zero`,
  `VariationalAnalysis.inner_radialGrad_sphericalGrad_eq_zero`,
  `VariationalAnalysis.norm_radialGrad`,
  `VariationalAnalysis.norm_sq_gradient_eq_radialGrad_add_sphericalGrad`.
- `VariationalAnalysis.exists_unbounded_oMinimal_kl`,
  `VariationalAnalysis.exists_unbounded_oMinimal_kl_of_differentiableOn`.
- `VariationalAnalysis.homogeneousAngleSq`, `VariationalAnalysis.invNormSq`,
  `VariationalAnalysis.isSmoothDesingularizingOn_two_mul_sqrt`,
  `VariationalAnalysis.homogeneousAngleSq_unbounded_kl`,
  `VariationalAnalysis.not_exists_unbounded_kl_invNormSq`.

## References

* Akshay Kumar, Jarvis Haupt, *Early Directional Convergence in Deep Homogeneous Neural Networks
  for Small Initializations*, arXiv:2403.08121 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Real.OMinimalStructure
open scoped Topology InnerProductSpace

namespace VariationalAnalysis

/-! ### Smooth Desingularizing Functions -/

section SmoothDesingularizing

/-- A function `Ψ : ℝ → ℝ` is a *smooth desingularizing function on `[0, ν)`* if `0 < ν`,
`Ψ 0 = 0`, `Ψ` is continuous on `Set.Ico 0 ν`, `Ψ` is `C¹` on `Set.Ioo 0 ν`, and `0 < deriv Ψ t`
for every `t ∈ Set.Ioo 0 ν`. Unlike `TauCeti.IsDesingularizingOn`, concavity is not assumed. -/
@[expose] def IsSmoothDesingularizingOn (ν : ℝ) (Ψ : ℝ → ℝ) : Prop :=
  0 < ν ∧ Ψ 0 = 0 ∧ ContinuousOn Ψ (Set.Ico 0 ν) ∧ ContDiffOn ℝ 1 Ψ (Set.Ioo 0 ν) ∧
    ∀ t ∈ Set.Ioo 0 ν, 0 < deriv Ψ t

/-- Definitional unfolding of `VariationalAnalysis.IsSmoothDesingularizingOn`. -/
theorem isSmoothDesingularizingOn_def (ν : ℝ) (Ψ : ℝ → ℝ) :
    IsSmoothDesingularizingOn ν Ψ = (0 < ν ∧ Ψ 0 = 0 ∧ ContinuousOn Ψ (Set.Ico 0 ν) ∧
      ContDiffOn ℝ 1 Ψ (Set.Ioo 0 ν) ∧ ∀ t ∈ Set.Ioo 0 ν, 0 < deriv Ψ t) := rfl

/-- Simplification equivalence for `VariationalAnalysis.IsSmoothDesingularizingOn`. -/
@[simp, grind =]
theorem isSmoothDesingularizingOn_iff {ν : ℝ} {Ψ : ℝ → ℝ} :
    IsSmoothDesingularizingOn ν Ψ ↔ 0 < ν ∧ Ψ 0 = 0 ∧ ContinuousOn Ψ (Set.Ico 0 ν) ∧
      ContDiffOn ℝ 1 Ψ (Set.Ioo 0 ν) ∧ ∀ t ∈ Set.Ioo 0 ν, 0 < deriv Ψ t := Iff.rfl

namespace IsSmoothDesingularizingOn

/-- The horizon `ν` of a smooth desingularizing function is strictly positive. -/
theorem nu_pos {ν : ℝ} {Ψ : ℝ → ℝ} (h : IsSmoothDesingularizingOn ν Ψ) : 0 < ν := h.1

/-- A smooth desingularizing function vanishes at `0`. -/
theorem map_zero {ν : ℝ} {Ψ : ℝ → ℝ} (h : IsSmoothDesingularizingOn ν Ψ) : Ψ 0 = 0 := h.2.1

/-- A smooth desingularizing function is continuous on `Set.Ico 0 ν`. -/
theorem continuousOn {ν : ℝ} {Ψ : ℝ → ℝ} (h : IsSmoothDesingularizingOn ν Ψ) :
    ContinuousOn Ψ (Set.Ico 0 ν) := h.2.2.1

/-- A smooth desingularizing function is `C¹` on `Set.Ioo 0 ν`. -/
theorem contDiffOn {ν : ℝ} {Ψ : ℝ → ℝ} (h : IsSmoothDesingularizingOn ν Ψ) :
    ContDiffOn ℝ 1 Ψ (Set.Ioo 0 ν) := h.2.2.2.1

/-- A smooth desingularizing function is differentiable at every point of `Set.Ioo 0 ν`. -/
theorem differentiableAt {ν : ℝ} {Ψ : ℝ → ℝ} (h : IsSmoothDesingularizingOn ν Ψ) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 ν) : DifferentiableAt ℝ Ψ t :=
  (h.contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt one_ne_zero

/-- A smooth desingularizing function has strictly positive derivative on `Set.Ioo 0 ν`. -/
theorem deriv_pos {ν : ℝ} {Ψ : ℝ → ℝ} (h : IsSmoothDesingularizingOn ν Ψ) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 ν) : 0 < deriv Ψ t := h.2.2.2.2 t ht

/-- A smooth desingularizing function is strictly increasing on `Set.Ico 0 ν`. -/
theorem strictMonoOn {ν : ℝ} {Ψ : ℝ → ℝ} (h : IsSmoothDesingularizingOn ν Ψ) :
    StrictMonoOn Ψ (Set.Ico 0 ν) := strictMonoOn_of_deriv_pos (convex_Ico 0 ν) h.continuousOn
  fun _ ht ↦ h.deriv_pos (by rwa [interior_Ico] at ht)

/-- A smooth desingularizing function is strictly positive on `Set.Ioo 0 ν`. -/
theorem pos {ν : ℝ} {Ψ : ℝ → ℝ} (h : IsSmoothDesingularizingOn ν Ψ) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 ν) : 0 < Ψ t := by
  simpa [h.map_zero] using h.strictMonoOn ⟨le_rfl, h.nu_pos⟩ ⟨ht.1.le, ht.2⟩ ht.1

/-- A smooth desingularizing function is nonnegative on `Set.Ico 0 ν`. -/
theorem nonneg {ν : ℝ} {Ψ : ℝ → ℝ} (h : IsSmoothDesingularizingOn ν Ψ) {t : ℝ}
    (ht : t ∈ Set.Ico 0 ν) : 0 ≤ Ψ t := by
  simpa [h.map_zero] using h.strictMonoOn.monotoneOn ⟨le_rfl, h.nu_pos⟩ ht ht.1

/-- Restriction of a smooth desingularizing function to a smaller positive horizon `0 < ν' ≤ ν`. -/
theorem mono {ν ν' : ℝ} {Ψ : ℝ → ℝ} (h : IsSmoothDesingularizingOn ν Ψ) (hν' : 0 < ν')
    (hle : ν' ≤ ν) : IsSmoothDesingularizingOn ν' Ψ :=
  ⟨hν', h.map_zero, h.continuousOn.mono (Ico_subset_Ico_right hle),
    h.contDiffOn.mono (Ioo_subset_Ioo_right hle),
    fun _ ht ↦ h.deriv_pos (Ioo_subset_Ioo_right hle ht)⟩

end IsSmoothDesingularizingOn

/-- Every concave desingularizing function `TauCeti.IsDesingularizingOn ν Ψ` is automatically a
smooth (`C¹`) desingularizing function on `[0, ν)`. -/
theorem isSmoothDesingularizingOn_of_isDesingularizingOn {ν : ℝ} {Ψ : ℝ → ℝ}
    (h : TauCeti.IsDesingularizingOn ν Ψ) : IsSmoothDesingularizingOn ν Ψ :=
  ⟨h.eta_pos, h.map_zero, h.continuousOn, contDiffOn_one_of_isDesingularizingOn h,
    fun _ ht ↦ h.deriv_pos ht⟩

/-- Every power Łojasiewicz profile `TauCeti.lojasiewiczProfile c θ` (`0 < ν`, `0 < c`,
`θ ∈ Set.Ico 0 1`) is a smooth desingularizing function on `[0, ν)`. -/
theorem isSmoothDesingularizingOn_lojasiewiczProfile {ν c θ : ℝ}
    (hν : 0 < ν) (hc : 0 < c) (hθ : θ ∈ Set.Ico 0 1) :
    IsSmoothDesingularizingOn ν (TauCeti.lojasiewiczProfile c θ) :=
  isSmoothDesingularizingOn_of_isDesingularizingOn
    (TauCeti.isDesingularizingOn_lojasiewiczProfile hν hc hθ)

end SmoothDesingularizing

/-! ### Radial and Spherical Gradient Decomposition -/

section RadialSphericalGradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The *radial gradient* of `f : H → ℝ` at `x : H`, defined as the orthogonal projection
`(⟪gradient f x, x⟫_ℝ / ‖x‖ ^ 2) • x` of `gradient f x` onto `ℝ ∙ x` (vanishing at `x = 0`). -/
@[expose] noncomputable def radialGrad (f : H → ℝ) (x : H) : H :=
  (⟪gradient f x, x⟫_ℝ / ‖x‖ ^ 2) • x

/-- The *spherical gradient* of `f : H → ℝ` at `x : H`, defined as the component
`gradient f x - radialGrad f x` orthogonal to `x`. -/
@[expose] noncomputable def sphericalGrad (f : H → ℝ) (x : H) : H :=
  gradient f x - radialGrad f x

/-- Definitional unfolding of `VariationalAnalysis.radialGrad`. -/
theorem radialGrad_def (f : H → ℝ) :
    radialGrad f = fun x ↦ (⟪gradient f x, x⟫_ℝ / ‖x‖ ^ 2) • x := rfl

/-- Definitional unfolding of `VariationalAnalysis.sphericalGrad`. -/
theorem sphericalGrad_def (f : H → ℝ) :
    sphericalGrad f = fun x ↦ gradient f x - radialGrad f x := rfl

/-- Pointwise evaluation formula for `VariationalAnalysis.radialGrad`. -/
theorem radialGrad_apply (f : H → ℝ) (x : H) :
    radialGrad f x = (⟪gradient f x, x⟫_ℝ / ‖x‖ ^ 2) • x := rfl

/-- Pointwise evaluation formula for `VariationalAnalysis.sphericalGrad`. -/
theorem sphericalGrad_apply (f : H → ℝ) (x : H) :
    sphericalGrad f x = gradient f x - radialGrad f x := rfl

/-- The radial gradient vanishes at the origin. -/
@[simp] theorem radialGrad_zero (f : H → ℝ) :
    radialGrad f (0 : H) = 0 := by rw [radialGrad_apply, smul_zero]

/-- At the origin, the spherical gradient coincides with the full gradient. -/
@[simp] theorem sphericalGrad_zero (f : H → ℝ) :
    sphericalGrad f (0 : H) = gradient f 0 := by rw [sphericalGrad_apply, radialGrad_zero, sub_zero]

/-- Decomposition `gradient f x = radialGrad f x + sphericalGrad f x`. -/
theorem gradient_eq_radialGrad_add_sphericalGrad (f : H → ℝ) (x : H) :
    gradient f x = radialGrad f x + sphericalGrad f x := by rw [sphericalGrad_apply, add_sub_cancel]

/-- Unit-direction representation `radialGrad f x = ⟪gradient f x, ‖x‖⁻¹ • x⟫_ℝ • (‖x‖⁻¹ • x)`. -/
theorem radialGrad_eq_inner_unit (f : H → ℝ) (x : H) :
    radialGrad f x = ⟪gradient f x, ‖x‖⁻¹ • x⟫_ℝ • (‖x‖⁻¹ • x) := by
  rw [radialGrad_apply, inner_smul_right, smul_smul]; congr 1
  rw [sq, div_eq_mul_inv, mul_inv]; ring

/-- The spherical gradient is orthogonal to the position vector `x`. -/
@[simp] theorem inner_sphericalGrad_self_eq_zero (f : H → ℝ) (x : H) :
    ⟪sphericalGrad f x, x⟫_ℝ = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [sphericalGrad_apply, radialGrad_apply, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)), sub_self]

/-- The radial and spherical gradient components are mutually orthogonal. -/
@[simp] theorem inner_radialGrad_sphericalGrad_eq_zero (f : H → ℝ) (x : H) :
    ⟪radialGrad f x, sphericalGrad f x⟫_ℝ = 0 := by
  rw [radialGrad_apply, inner_smul_left, RCLike.conj_to_real,
    real_inner_comm (sphericalGrad f x) x, inner_sphericalGrad_self_eq_zero, mul_zero]

/-- Norm of the radial gradient: `‖radialGrad f x‖ = |⟪gradient f x, x⟫_ℝ| / ‖x‖` (with `0 / 0 = 0`
at `x = 0`). -/
theorem norm_radialGrad (f : H → ℝ) (x : H) : ‖radialGrad f x‖ = |⟪gradient f x, x⟫_ℝ| / ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [radialGrad_apply, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hnorm 2), sq,
      ← div_div, div_mul_cancel₀ _ hnorm.ne']

/-- Pythagorean identity `‖gradient f x‖ ^ 2 = ‖radialGrad f x‖ ^ 2 + ‖sphericalGrad f x‖ ^ 2`. -/
theorem norm_sq_gradient_eq_radialGrad_add_sphericalGrad (f : H → ℝ) (x : H) :
    ‖gradient f x‖ ^ 2 = ‖radialGrad f x‖ ^ 2 + ‖sphericalGrad f x‖ ^ 2 := by
  conv_lhs => rw [gradient_eq_radialGrad_add_sphericalGrad f x]
  rw [norm_add_sq_real, inner_radialGrad_sphericalGrad_eq_zero, mul_zero, add_zero]

/-- The norm of the radial gradient does not exceed the norm of the gradient. -/
theorem norm_radialGrad_le_norm_gradient (f : H → ℝ) (x : H) :
    ‖radialGrad f x‖ ≤ ‖gradient f x‖ := by
  have hsq : ‖radialGrad f x‖ ^ 2 ≤ ‖gradient f x‖ ^ 2 := by
    rw [norm_sq_gradient_eq_radialGrad_add_sphericalGrad]; linarith [sq_nonneg ‖sphericalGrad f x‖]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)

/-- The norm of the spherical gradient does not exceed the norm of the gradient. -/
theorem norm_sphericalGrad_le_norm_gradient (f : H → ℝ) (x : H) :
    ‖sphericalGrad f x‖ ≤ ‖gradient f x‖ := by
  have hsq : ‖sphericalGrad f x‖ ^ 2 ≤ ‖gradient f x‖ ^ 2 := by
    rw [norm_sq_gradient_eq_radialGrad_add_sphericalGrad]; linarith [sq_nonneg ‖radialGrad f x‖]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)

private lemma gradient_neg_eq (f : H → ℝ) (x : H) : gradient (-f) x = -gradient f x := by
  change (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ (-f) x) =
    -(InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f x)
  rw [fderiv_neg, map_neg]

private lemma gradient_const_add_eq (c : ℝ) (f : H → ℝ) (x : H) :
    gradient (fun y ↦ c + f y) x = gradient f x := by
  change (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ (fun y ↦ c + f y) x) =
    (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f x)
  rw [fderiv_const_add]

/-- Negation equivariance of `radialGrad`. -/
@[simp] theorem radialGrad_neg (f : H → ℝ) (x : H) : radialGrad (-f) x = -radialGrad f x := by
  rw [radialGrad_apply, radialGrad_apply, gradient_neg_eq, inner_neg_left, neg_div, neg_smul]

/-- Negation equivariance of `sphericalGrad`. -/
@[simp] theorem sphericalGrad_neg (f : H → ℝ) (x : H) :
    sphericalGrad (-f) x = -sphericalGrad f x := by
  rw [sphericalGrad_apply, sphericalGrad_apply, gradient_neg_eq, radialGrad_neg, neg_sub_neg]
  exact (neg_sub _ _).symm

/-- Additive-constant invariance of `radialGrad`. -/
@[simp] theorem radialGrad_const_add (c : ℝ) (f : H → ℝ) (x : H) :
    radialGrad (fun y ↦ c + f y) x = radialGrad f x := by
  rw [radialGrad_apply, radialGrad_apply, gradient_const_add_eq]

/-- Additive-constant invariance of `sphericalGrad`. -/
@[simp] theorem sphericalGrad_const_add (c : ℝ) (f : H → ℝ) (x : H) :
    sphericalGrad (fun y ↦ c + f y) x = sphericalGrad f x := by
  rw [sphericalGrad_apply, sphericalGrad_apply, gradient_const_add_eq, radialGrad_const_add]

end RadialSphericalGradient

/-! ### Definable Gradient Graph and Polynomial Cone Reduction -/

section DefinableGradientAndCone

private lemma isDefinableFun_finset_sum {D : Real.OMinimalStructure} {ι : Type*} {n : ℕ}
    {U : Set (Fin n → ℝ)} (hU : D.IsDefinable U) (s : Finset ι)
    {F : ι → (Fin n → ℝ) → ℝ} (hF : ∀ i ∈ s, D.IsDefinableFun U (F i)) :
    D.IsDefinableFun U (fun x ↦ ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsDefinableFun.const hU 0
  | insert a t ha ih =>
    exact ((hF a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))).congr fun x _ ↦ by
        simp [Finset.sum_insert ha]

private lemma isDefinableFun_pow {D : Real.OMinimalStructure} {n : ℕ}
    {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} (hf : D.IsDefinableFun U f) (m : ℕ) :
    D.IsDefinableFun U (fun x ↦ f x ^ m) := by
  induction m with
  | zero => simpa using IsDefinableFun.const hf.definable_domain 1
  | succ m ih => exact (ih.mul hf).congr fun x _ ↦ by rw [pow_succ]

private lemma norm_sq_toLp {k : ℕ} (x : Fin k → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : Fin k, x i ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

private lemma inner_toLp {k : ℕ} (x y : Fin k → ℝ) :
    ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℝ = ∑ i : Fin k, x i * y i := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

private lemma mem_image_ofLp_iff {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin k))} (x : Fin k → ℝ) :
    x ∈ WithLp.ofLp '' Ω ↔ WithLp.toLp 2 x ∈ Ω :=
  ⟨fun ⟨_, hz, heq⟩ ↦ heq ▸ hz, fun hx ↦ ⟨WithLp.toLp 2 x, hx, rfl⟩⟩

private lemma isDefinable_hasGradientAt_graph (D : Real.OMinimalStructure) {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ : IsOpen Ω) {f : EuclideanSpace ℝ (Fin k) → ℝ}
    (hf_def : D.IsDefinableFun (WithLp.ofLp '' Ω) (fun x : Fin k → ℝ ↦ f (WithLp.toLp 2 x))) :
    D.IsDefinable {z : Fin (k + k) → ℝ | WithLp.toLp 2 (splitLeft z) ∈ Ω ∧
      HasGradientAt f (WithLp.toLp 2 (splitRight z)) (WithLp.toLp 2 (splitLeft z))} := by
  let U := WithLp.ofLp '' Ω; let f_fin := fun x : Fin k → ℝ ↦ f (WithLp.toLp 2 x)
  have hU := hf_def.definable_domain; let N₁ := (k + k) + 2
  let xOf : (Fin (N₁ + k) → ℝ) → (Fin k → ℝ) :=
    fun w ↦ splitLeft (Fin.init (Fin.init (splitLeft w)))
  let gOf : (Fin (N₁ + k) → ℝ) → (Fin k → ℝ) :=
    fun w ↦ splitRight (Fin.init (Fin.init (splitLeft w)))
  let epsOf : (Fin (N₁ + k) → ℝ) → ℝ := fun w ↦ Fin.init (splitLeft w) (Fin.last (k + k))
  let delOf : (Fin (N₁ + k) → ℝ) → ℝ := fun w ↦ splitLeft w (Fin.last ((k + k) + 1))
  let yOf : (Fin (N₁ + k) → ℝ) → (Fin k → ℝ) := splitRight
  have hx_proj : ∀ i : Fin k, D.IsDefinableFun Set.univ (fun w ↦ xOf w i) := fun i ↦
    IsDefinableFun.proj (IsDefinable.univ D _) (Fin.castAdd k (Fin.castAdd k i).castSucc.castSucc)
  have hg_proj : ∀ i : Fin k, D.IsDefinableFun Set.univ (fun w ↦ gOf w i) := fun i ↦
    IsDefinableFun.proj (IsDefinable.univ D _) (Fin.castAdd k (Fin.natAdd k i).castSucc.castSucc)
  have hy_proj : ∀ i : Fin k, D.IsDefinableFun Set.univ (fun w ↦ yOf w i) := fun i ↦
    IsDefinableFun.proj (IsDefinable.univ D _) (Fin.natAdd N₁ i)
  have heps_proj :=
    IsDefinableFun.proj (IsDefinable.univ D _) (Fin.castAdd k (Fin.last (k + k)).castSucc)
  have hdel_proj :=
    IsDefinableFun.proj (IsDefinable.univ D _) (Fin.castAdd k (Fin.last ((k + k) + 1)))
  let Dom : Set (Fin (N₁ + k) → ℝ) := {w | xOf w ∈ U ∧ yOf w ∈ U}
  have hDom : D.IsDefinable Dom :=
    (hU.preimage_coord fun i ↦ Fin.castAdd k (Fin.castAdd k i).castSucc.castSucc).inter
      (hU.preimage_coord fun i ↦ Fin.natAdd N₁ i)
  have hdist_univ : D.IsDefinableFun Set.univ (fun w ↦ ∑ i : Fin k, (yOf w i - xOf w i) ^ 2) :=
    isDefinableFun_finset_sum (IsDefinable.univ D _) Finset.univ fun i _ ↦
      isDefinableFun_pow ((hy_proj i).sub (hx_proj i)) 2
  have hH : D.IsDefinable {w : Fin (N₁ + k) → ℝ |
      ∑ i : Fin k, (yOf w i - xOf w i) ^ 2 < delOf w ^ 2} :=
    (IsDefinable.lt_fun hdist_univ (isDefinableFun_pow hdel_proj 2)).of_eq
      (Set.ext fun w ↦ by simp only [Set.mem_univ, true_and, mem_ofPred_eq]; rfl)
  have hfx := hf_def.comp_map ⟨hDom, fun i ↦ (hx_proj i).mono hDom (subset_univ _)⟩ fun _ hw ↦ hw.1
  have hfy := hf_def.comp_map ⟨hDom, fun i ↦ (hy_proj i).mono hDom (subset_univ _)⟩ fun _ hw ↦ hw.2
  have hlin : D.IsDefinableFun Dom (fun w ↦ ∑ i : Fin k, gOf w i * (yOf w i - xOf w i)) :=
    isDefinableFun_finset_sum hDom Finset.univ fun i _ ↦
      ((hg_proj i).mono hDom (subset_univ _)).mul
        (((hy_proj i).sub (hx_proj i)).mono hDom (subset_univ _))
  have hP : D.IsDefinable {w : Fin (N₁ + k) → ℝ | w ∈ Dom ∧
      (f_fin (yOf w) - f_fin (xOf w) - ∑ i : Fin k, gOf w i * (yOf w i - xOf w i)) ^ 2 ≤
        epsOf w ^ 2 * ∑ i : Fin k, (yOf w i - xOf w i) ^ 2} :=
    IsDefinable.le_fun (isDefinableFun_pow ((hfy.sub hfx).sub hlin) 2)
      ((isDefinableFun_pow (heps_proj.mono hDom (subset_univ _)) 2).mul
        (hdist_univ.mono hDom (subset_univ _)))
  have hex_del := ((IsDefinable.const_lt_coord D 0 (Fin.last ((k + k) + 1))).inter
    (hH.compl.union hP).forall_append).exists_snoc
  have hall_eps :=
    (((IsDefinable.const_lt_coord D 0 (Fin.last (k + k))).compl).union hex_del).forall_snoc
  refine ((hU.preimage_coord (Fin.castAdd k)).inter hall_eps).of_eq (Set.ext fun z ↦ ?_)
  simp only [mem_inter_iff, mem_ofPred_eq, mem_union, mem_compl_iff, Fin.snoc_last,
    or_iff_not_imp_left, not_not]
  change z ∘ Fin.castAdd k ∈ U ∧ _ ↔ _
  rw [show z ∘ Fin.castAdd k = splitLeft z from rfl, mem_image_ofLp_iff]
  refine and_congr_right fun hxΩ ↦ ?_
  have hxU : splitLeft z ∈ U := (mem_image_ofLp_iff _).mpr hxΩ
  let p := WithLp.toLp 2 (splitLeft z); let G := WithLp.toLp 2 (splitRight z)
  have heval : ∀ (ε δ : ℝ) (y : Fin k → ℝ),
      let w := Fin.append (Fin.snoc (Fin.snoc z ε) δ) y
      xOf w = splitLeft z ∧ gOf w = splitRight z ∧ epsOf w = ε ∧ delOf w = δ ∧ yOf w = y :=
    fun ε δ y ↦ by
      have hs := splitLeft_append (Fin.snoc (Fin.snoc z ε) δ) y
      simp [xOf, gOf, epsOf, delOf, yOf, hs]
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  refine ⟨fun hall c hc ↦ ?_, fun hgrad ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hδy⟩ := hall c hc; rw [Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun y' hy' ↦ ?_⟩; let y : Fin k → ℝ := y'.ofLp
    have hdist_sq : ∑ i : Fin k, (y i - splitLeft z i) ^ 2 < δ ^ 2 := by
      have h2 : ‖y' - p‖ ^ 2 < δ ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hδ]; simpa [dist_eq_norm] using hy')
      rwa [show y' - p = WithLp.toLp 2 (fun i ↦ y i - splitLeft z i) from rfl, norm_sq_toLp] at h2
    have hw := heval c δ y
    have hmemP := hδy y (by rw [hw.1, hw.2.2.2.1, hw.2.2.2.2]; exact hdist_sq)
    simp only [hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.2] at hmemP
    have hsq : (f y' - f p - ⟪G, y' - p⟫_ℝ) ^ 2 ≤ (c * ‖y' - p‖) ^ 2 := by
      rw [mul_pow, show y' - p = WithLp.toLp 2 (fun i ↦ y i - splitLeft z i) from rfl,
        norm_sq_toLp, inner_toLp]; exact hmemP.2
    have habs := sq_le_sq.mp hsq
    rw [abs_mul, abs_of_pos hc, abs_norm] at habs; simpa [Real.norm_eq_abs] using habs
  · obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hΩ p hxΩ
    obtain ⟨δ₁, hδ₁, hδ₁y⟩ := Metric.eventually_nhds_iff.mp (hgrad hε)
    refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun y hyH ↦ ?_⟩
    have hw := heval ε (min δ₀ δ₁) y; simp only [hw.1, hw.2.2.2.1, hw.2.2.2.2] at hyH
    let y' : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 y
    have hdist : dist y' p < min δ₀ δ₁ := by
      have hsq_lt : ‖y' - p‖ ^ 2 < (min δ₀ δ₁) ^ 2 := by
        rwa [show y' - p = WithLp.toLp 2 (fun i ↦ y i - splitLeft z i) from rfl, norm_sq_toLp]
      have habs := sq_lt_sq.mp hsq_lt
      rw [abs_of_nonneg (norm_nonneg _), abs_of_pos (lt_min hδ₀ hδ₁)] at habs; rwa [dist_eq_norm]
    have hle := hδ₁y (hdist.trans_le (min_le_right _ _))
    have hsq : (f y' - f p - ⟪G, y' - p⟫_ℝ) ^ 2 ≤ ε ^ 2 * ‖y' - p‖ ^ 2 := by
      rw [← mul_pow]; refine sq_le_sq.mpr ?_
      rw [abs_mul, abs_of_pos hε, abs_norm]; simpa [Real.norm_eq_abs] using hle
    rw [show y' - p = WithLp.toLp 2 (fun i ↦ y i - splitLeft z i) from rfl, norm_sq_toLp,
      inner_toLp] at hsq
    simp only [mem_ofPred_eq, Dom, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.2]
    exact ⟨⟨hxU, (mem_image_ofLp_iff y).mpr (hball (hdist.trans_le (min_le_left _ _)))⟩, hsq⟩

private lemma cone_poly_iff {k N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc : 0 < c) {x : Fin k → ℝ}
    (hx : 0 < ‖WithLp.toLp 2 x‖) (f : EuclideanSpace ℝ (Fin k) → ℝ) :
    c * ‖WithLp.toLp 2 x‖ ^ ((N : ℝ)⁻¹) * ‖radialGrad f (WithLp.toLp 2 x)‖ ≤
      ‖sphericalGrad f (WithLp.toLp 2 x)‖ ↔
    c ^ (2 * N) * (∑ i, x i ^ 2) *
        (∑ i, (gradient f (WithLp.toLp 2 x)).ofLp i * x i) ^ (2 * N) ≤
      ((∑ i, (gradient f (WithLp.toLp 2 x)).ofLp i ^ 2) * (∑ i, x i ^ 2) -
        (∑ i, (gradient f (WithLp.toLp 2 x)).ofLp i * x i) ^ 2) ^ N := by
  let p := WithLp.toLp 2 x; let g := gradient f p
  have hp_sq_pos : 0 < ‖p‖ ^ 2 := pow_pos hx 2
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrad_sq : ‖radialGrad f p‖ ^ 2 = ⟪g, p⟫_ℝ ^ 2 / ‖p‖ ^ 2 := by
    rw [norm_radialGrad, div_pow, sq_abs]
  have hsph_sq : ‖sphericalGrad f p‖ ^ 2 = (‖g‖ ^ 2 * ‖p‖ ^ 2 - ⟪g, p⟫_ℝ ^ 2) / ‖p‖ ^ 2 := by
    have hmul := congrArg (· * ‖p‖ ^ 2) (norm_sq_gradient_eq_radialGrad_add_sphericalGrad f p)
    rw [hrad_sq, add_mul, div_mul_cancel₀ _ hp_sq_pos.ne'] at hmul
    rw [eq_div_iff hp_sq_pos.ne']; linarith
  have hb_nn : 0 ≤ ‖g‖ ^ 2 * ‖p‖ ^ 2 - ⟪g, p⟫_ℝ ^ 2 := by
    have h := mul_nonneg (sq_nonneg ‖sphericalGrad f p‖) hp_sq_pos.le
    rwa [hsph_sq, div_mul_cancel₀ _ hp_sq_pos.ne'] at h
  have hrpow_N : ((‖p‖ ^ ((N : ℝ)⁻¹)) ^ 2) ^ N = ‖p‖ ^ 2 := by
    rw [← pow_mul, mul_comm 2 N, pow_mul, ← Real.rpow_natCast _ N, ← Real.rpow_mul hx.le,
      inv_mul_cancel₀ hN_ne, Real.rpow_one]
  rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow, mul_pow, hrad_sq, hsph_sq,
    mul_div_assoc', div_le_div_iff_of_pos_right hp_sq_pos,
    ← pow_le_pow_iff_left₀ (by positivity) hb_nn (by omega : N ≠ 0), mul_pow, mul_pow,
    ← pow_mul, hrpow_N, ← pow_mul, norm_sq_toLp x, norm_sq_toLp g.ofLp, inner_toLp]

end DefinableGradientAndCone

/-! ### One-Dimensional Piecewise Smoothness, Monotonicity, and Curve Potentials -/

section OMinimalOneDimHelpers

private lemma isDefinable_Ioo_coord0 (D : Real.OMinimalStructure) {n : ℕ} [NeZero n] (δ : ℝ) :
    D.IsDefinable {x : Fin n → ℝ | x 0 ∈ Set.Ioo 0 δ} :=
  (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 δ)

private lemma exists_Ioo_disjoint_biUnion_of_finite {α : Type*} {s : Set α} (hs : s.Finite)
    {f : α → Set ℝ} (hf : ∀ a ∈ s, ∃ δ > (0 : ℝ), Set.Ioo 0 δ ∩ f a = ∅) :
    ∃ δ > (0 : ℝ), Set.Ioo 0 δ ∩ (⋃ a ∈ s, f a) = ∅ := by
  classical
  by_cases hne : hs.toFinset.Nonempty
  · choose δ hδ hdisj using fun a (ha : a ∈ s) ↦ hf a ha
    refine ⟨hs.toFinset.inf' hne (fun a ↦ if h : a ∈ s then δ a h else 1),
      (Finset.lt_inf'_iff hne).2 fun a ha ↦ by simp [hs.mem_toFinset.1 ha, hδ],
      Set.eq_empty_of_forall_notMem fun x ⟨hx, hxu⟩ ↦ ?_⟩
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.1 hxu
    have hle := Finset.inf'_le (fun b ↦ if h : b ∈ s then δ b h else 1) (hs.mem_toFinset.2 ha)
    simp only [ha, ↓reduceDIte] at hle
    exact Set.notMem_empty x <| hdisj a ha ▸ ⟨⟨hx.1, hx.2.trans_le hle⟩, hxa⟩
  · refine ⟨1, one_pos, Set.eq_empty_of_forall_notMem fun x ⟨_, hxu⟩ ↦ ?_⟩
    obtain ⟨a, ha, _⟩ := Set.mem_iUnion₂.1 hxu; exact hne ⟨a, hs.mem_toFinset.2 ha⟩

private lemma exists_Ioo_disjoint_of_finite {F : Set ℝ} (hF : F.Finite) :
    ∃ δ > (0 : ℝ), Set.Ioo 0 δ ∩ F = ∅ := by
  have h1 : ∀ c ∈ F, ∃ δ > (0 : ℝ), Set.Ioo 0 δ ∩ {c} = ∅ := fun c _ ↦
    if hc : 0 < c then ⟨c, hc, Set.eq_empty_of_forall_notMem fun t ⟨h1, h2⟩ ↦ by
      rw [Set.mem_singleton_iff] at h2; linarith [h1.2]⟩
    else ⟨1, one_pos, Set.eq_empty_of_forall_notMem fun t ⟨h1, h2⟩ ↦ by
      rw [Set.mem_singleton_iff] at h2; linarith [h1.1]⟩
  obtain ⟨δ, hδ, hdisj⟩ := exists_Ioo_disjoint_biUnion_of_finite hF h1
  exact ⟨δ, hδ, Set.eq_empty_of_forall_notMem fun t ⟨ht, htF⟩ ↦
    Set.notMem_empty t (hdisj ▸ ⟨ht, Set.mem_iUnion₂.2 ⟨t, htF, rfl⟩⟩)⟩

private lemma exists_Ioo_disjoint_or_subset_of_openIntervalOrRay {I : Set ℝ}
    (hI : I.IsOpenIntervalOrRay) :
    (∃ δ > (0 : ℝ), Set.Ioo 0 δ ∩ I = ∅) ∨ (∃ δ > (0 : ℝ), Set.Ioo 0 δ ⊆ I) := by
  rcases hI with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · exact Or.inl ⟨1, one_pos, by simp⟩
  · exact Or.inr ⟨1, one_pos, subset_univ _⟩
  · exact if hb : 0 < b then Or.inr ⟨b, hb, fun _ ht ↦ ht.2⟩ else Or.inl ⟨1, one_pos,
      Set.eq_empty_of_forall_notMem fun t ⟨h1, (h2 : t < b)⟩ ↦ by linarith [h1.1, h1.2]⟩
  · exact if ha : 0 < a then Or.inl ⟨a, ha, Set.eq_empty_of_forall_notMem
      fun t ⟨h1, (h2 : a < t)⟩ ↦ by linarith [h1.1, h1.2]⟩
    else Or.inr ⟨1, one_pos, fun _ ht ↦ (not_lt.mp ha).trans_lt ht.1⟩
  · by_cases ha : 0 < a
    · exact Or.inl ⟨a, ha, Set.eq_empty_of_forall_notMem fun t ⟨h1, h2⟩ ↦ by linarith [h1.2, h2.1]⟩
    · exact if hb : 0 < b then Or.inr ⟨b, hb, fun _ ht ↦ ⟨(not_lt.mp ha).trans_lt ht.1, ht.2⟩⟩
      else Or.inl ⟨1, one_pos, Set.eq_empty_of_forall_notMem
        fun t ⟨h1, h2⟩ ↦ by linarith [h1.1, h2.2]⟩

private lemma exists_Ioo_disjoint_or_subset_of_fupi {S : Set ℝ}
    (hS : S.IsFiniteUnionOfPointsAndIntervals) :
    ∃ δ > (0 : ℝ), Set.Ioo 0 δ ∩ S = ∅ ∨ Set.Ioo 0 δ ⊆ S := by
  obtain ⟨F, 𝒥, hF, h𝒥, hopen, hEq⟩ := Set.isFiniteUnionOfPointsAndIntervals_iff_biUnion.1 hS
  by_cases hex : ∃ I ∈ 𝒥, ∃ δ > (0 : ℝ), Set.Ioo 0 δ ⊆ I
  · rcases hex with ⟨I, hI, δ, hδ, hsub⟩
    exact ⟨δ, hδ, Or.inr (hsub.trans (hEq.symm ▸ (Set.subset_biUnion_of_mem (u := id) hI).trans
      Set.subset_union_right))⟩
  · push Not at hex
    obtain ⟨δ₁, hδ₁, h1⟩ := exists_Ioo_disjoint_biUnion_of_finite h𝒥 fun I hI ↦
      (exists_Ioo_disjoint_or_subset_of_openIntervalOrRay (hopen I hI)).resolve_right
        fun ⟨δ, hδ, hsub⟩ ↦ hex I hI δ hδ hsub
    obtain ⟨δ₂, hδ₂, h2⟩ := exists_Ioo_disjoint_of_finite hF
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, Or.inl (Set.eq_empty_of_forall_notMem fun t ⟨ht, htS⟩ ↦ ?_)⟩
    rw [hEq] at htS; rcases htS with htF | htJ
    · exact Set.notMem_empty t <| h2 ▸ ⟨⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩, htF⟩
    · exact Set.notMem_empty t <| h1 ▸ ⟨⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩, htJ⟩

private lemma definableFun_lang_of_fin_one_local {D : Real.OMinimalStructure}
    {U : Set (Fin 1 → ℝ)} {f g₀ : ℝ → ℝ} (hf : D.IsDefinableFun U (fun x ↦ f (x 0)))
    (hg_on : ∀ x ∈ U, g₀ (x 0) = f (x 0)) (hg_off : ∀ x ∉ U, g₀ (x 0) = 0) :
    (Set.univ : Set ℝ).DefinableFun D.lang (fun x : Fin 1 → ℝ ↦ g₀ (x 0)) := by
  have hdef : D.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ g₀ (x 0)) := by
    rw [← union_compl_self U]
    exact IsDefinableFun.glue (hf.congr fun x hx ↦ (hg_on x hx).symm)
      ((IsDefinableFun.const hf.definable_domain.compl 0).congr fun x hx ↦ (hg_off x hx).symm)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  rw [Set.DefinableFun]
  have hlang : (Set.univ : Set ℝ).Definable D.lang
      {z : Fin 2 → ℝ | z (Fin.last 1) = g₀ (Fin.init z 0)} :=
    definable_lang_iff.mpr (hdef.of_eq (by ext z; simp))
  let σ : Fin 2 → Option (Fin 1) := ![some 0, none]
  convert hlang.preimage_comp σ using 1; ext w
  have hinit : Fin.init (w ∘ σ) = fun i ↦ w (some i) := by ext i; fin_cases i; rfl
  change (g₀ (w (some 0)) = w none) ↔ (w (σ (Fin.last 1)) = g₀ (Fin.init (w ∘ σ) 0))
  rw [hinit]; exact eq_comm

private lemma deriv_nonneg_of_monotoneOn_Ioo {a b : ℝ} {g : ℝ → ℝ}
    (hmono : MonotoneOn g (Set.Ioo a b)) {t : ℝ} (ht : t ∈ Set.Ioo a b)
    (hd : DifferentiableAt ℝ g t) : 0 ≤ deriv g t := by
  refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).mono_left
    (nhdsWithin_mono t (fun s (hs : s ∈ Set.Ioi t) ↦ (mem_Ioi.mp hs).ne'))) ?_
  filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs; rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hmono ht ⟨ht.1.trans hs.1, hs.2⟩ hs.1.le))
    (sub_nonneg.mpr hs.1.le)

private lemma exists_Ioo_contDiffOn_and_sign_deriv {D : Real.OMinimalStructure}
    {δ₁ : ℝ} (hδ₁ : 0 < δ₁) {g : ℝ → ℝ}
    (hg : D.IsDefinableFun {x : Fin 1 → ℝ | x 0 ∈ Set.Ioo 0 δ₁} (fun x ↦ g (x 0))) :
    ∃ δ₂ > (0 : ℝ), δ₂ ≤ δ₁ ∧ ContDiffOn ℝ 1 g (Set.Ioo 0 δ₂) ∧
      ∃ s : ℝ, |s| = 1 ∧ ∀ t ∈ Set.Ioo 0 δ₂, s * deriv g t = |deriv g t| := by
  classical
  obtain ⟨δ_cd, hδ_cd, hdisj_cd⟩ := exists_Ioo_disjoint_of_finite
    (finite_not_contDiffAt_one_of_isDefinableFun (isOpen_Ioo.preimage (continuous_apply 0)) hg)
  let g₀ : ℝ → ℝ := fun t ↦ if t ∈ Set.Ioo 0 δ₁ then g t else 0
  have hg₀_lang := definableFun_lang_of_fin_one_local (g₀ := g₀) hg
    (fun x (hx : x 0 ∈ Set.Ioo 0 δ₁) ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h)
    (fun x (hx : x 0 ∉ Set.Ioo 0 δ₁) ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx)
  obtain ⟨P, 𝒥, hpart⟩ :=
    FirstOrder.Language.exists_isContinuousMonotonicityPartition_of_definableFun
      hg₀_lang (Set.IsOpenIntervalOrRay.Ioo 0 δ₁)
  have hex_J : ∃ J ∈ 𝒥, ∃ δ_m > (0 : ℝ), Set.Ioo 0 δ_m ⊆ J := by
    by_contra hnone; push Not at hnone
    obtain ⟨δ_J, hδ_J, hdisj_J⟩ := exists_Ioo_disjoint_biUnion_of_finite
      hpart.isMonotonicityPartition.finite_intervals fun J hJ ↦
        (exists_Ioo_disjoint_or_subset_of_openIntervalOrRay
          (hpart.isMonotonicityPartition.isOpenIntervalOrRay_of_mem hJ)).resolve_right
          fun ⟨δ, hδ, hsub⟩ ↦ hnone J hJ δ hδ hsub
    obtain ⟨δ_P, hδ_P, hdisj_P⟩ :=
      exists_Ioo_disjoint_of_finite hpart.isMonotonicityPartition.finite_points
    let η₀ := min δ₁ (min δ_J δ_P); have hη₀ : 0 < η₀ := lt_min hδ₁ (lt_min hδ_J hδ_P)
    have ht_mem : η₀ / 2 ∈ Set.Ioo 0 δ₁ :=
      ⟨half_pos hη₀, (half_lt_self hη₀).trans_le (min_le_left _ _)⟩
    rw [hpart.isMonotonicityPartition.eq_union] at ht_mem
    rcases ht_mem with htP | ⟨J, hJ, htJ⟩
    · exact Set.notMem_empty (η₀ / 2) <| hdisj_P ▸ ⟨⟨half_pos hη₀,
        (half_lt_self hη₀).trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩, htP⟩
    · exact Set.notMem_empty (η₀ / 2) <| hdisj_J ▸ ⟨⟨half_pos hη₀,
        (half_lt_self hη₀).trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩,
        Set.mem_iUnion₂.2 ⟨J, hJ, htJ⟩⟩
  obtain ⟨J, hJ, δ_m, hδ_m, hsub_J⟩ := hex_J
  let δ₂ := min δ₁ (min δ_cd δ_m); have hδ₂ : 0 < δ₂ := lt_min hδ₁ (lt_min hδ_cd hδ_m)
  have hδ₂_le : δ₂ ≤ δ₁ := min_le_left _ _
  have hcdAt : ∀ t ∈ Set.Ioo 0 δ₂, ContDiffAt ℝ 1 g t := fun t ht ↦ by
    by_contra hnc; exact Set.notMem_empty t (hdisj_cd ▸ ⟨⟨ht.1, ht.2.trans_le
      ((min_le_right _ _).trans (min_le_left _ _))⟩, ⟨ht.1, ht.2.trans_le hδ₂_le⟩, hnc⟩)
  have hsub_J₂ : Set.Ioo 0 δ₂ ⊆ J := fun t ht ↦
    hsub_J ⟨ht.1, ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hg₀_eq : ∀ t ∈ Set.Ioo 0 δ₂, g₀ t = g t :=
    fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht.1, ht.2.trans_le hδ₂_le⟩ h
  refine ⟨δ₂, hδ₂, hδ₂_le, fun t ht ↦ (hcdAt t ht).contDiffWithinAt, ?_⟩
  rcases (hpart.isMonotonicityPartition.isConstOrStrictMonoOn_of_mem hJ).monotoneOn_or_antitoneOn
    with hmono | hanti
  · have hmono_g : MonotoneOn g (Set.Ioo 0 δ₂) := fun x hx y hy hxy ↦
      (hg₀_eq x hx).symm.le.trans ((hmono (hsub_J₂ hx) (hsub_J₂ hy) hxy).trans (hg₀_eq y hy).le)
    refine ⟨1, by norm_num, fun t ht ↦ ?_⟩
    rw [one_mul, abs_of_nonneg (deriv_nonneg_of_monotoneOn_Ioo hmono_g ht
      ((hcdAt t ht).differentiableAt one_ne_zero))]
  · have hmono_neg : MonotoneOn (-g) (Set.Ioo 0 δ₂) := fun x hx y hy hxy ↦ neg_le_neg <|
      (hg₀_eq y hy).symm.le.trans ((hanti (hsub_J₂ hx) (hsub_J₂ hy) hxy).trans (hg₀_eq x hx).le)
    refine ⟨-1, by norm_num, fun t ht ↦ ?_⟩
    have hnn := deriv_nonneg_of_monotoneOn_Ioo hmono_neg ht
      ((hcdAt t ht).differentiableAt one_ne_zero).neg
    rw [deriv.neg] at hnn; rw [neg_one_mul, abs_of_nonpos (by linarith)]

private lemma exists_Ioo_finset_contDiffOn_and_sign_deriv {D : Real.OMinimalStructure}
    {ι : Type*} (s : Finset ι) {δ₁ : ℝ} (hδ₁ : 0 < δ₁) {g : ι → ℝ → ℝ}
    (hg : ∀ i ∈ s, D.IsDefinableFun {x : Fin 1 → ℝ | x 0 ∈ Set.Ioo 0 δ₁} (fun x ↦ g i (x 0))) :
    ∃ δ₂ > (0 : ℝ), δ₂ ≤ δ₁ ∧ ∀ i ∈ s, ContDiffOn ℝ 1 (g i) (Set.Ioo 0 δ₂) ∧
      ∃ ε_i : ℝ, |ε_i| = 1 ∧ ∀ t ∈ Set.Ioo 0 δ₂, ε_i * deriv (g i) t = |deriv (g i) t| := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨δ₁, hδ₁, le_rfl, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | insert a t ha ih =>
    obtain ⟨δ', hδ', hδ'_le, ht_ih⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    obtain ⟨δ₂, hδ₂, hδ₂_le, hcd_a, hsign_a⟩ := exists_Ioo_contDiffOn_and_sign_deriv hδ'
      ((hg a (Finset.mem_insert_self a t)).mono (isDefinable_Ioo_coord0 D δ')
        fun x hx ↦ ⟨hx.1, hx.2.trans_le hδ'_le⟩)
    refine ⟨δ₂, hδ₂, hδ₂_le.trans hδ'_le, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hit
    · exact ⟨hcd_a, hsign_a⟩
    · obtain ⟨hcd_i, ε_i, hε_i, hderiv_i⟩ := ht_ih i hit
      exact ⟨hcd_i.mono (Ioo_subset_Ioo_right hδ₂_le), ε_i, hε_i,
        fun r hr ↦ hderiv_i r (Ioo_subset_Ioo_right hδ₂_le hr)⟩

private lemma norm_toLp_le_sum_abs {k : ℕ} (v : Fin k → ℝ) :
    ‖WithLp.toLp 2 v‖ ≤ ∑ i : Fin k, |v i| := by
  refine (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp ?_
  rw [norm_sq_toLp]
  have h1 : ∀ s : Finset (Fin k), ∑ i ∈ s, v i ^ 2 ≤ (∑ i ∈ s, |v i|) ^ 2 := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq, ← sq_abs (v a)]
      linarith [show 0 ≤ 2 * |v a| * ∑ i ∈ t, |v i| by positivity]
  exact h1 Finset.univ

private lemma exists_smooth_bounded_potential_along_curve {D : Real.OMinimalStructure}
    {k N : ℕ} (hN : 1 ≤ N) {c δ₁ : ℝ} (hc : 0 < c) (hδ₁ : 0 < δ₁)
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ_norm : ∀ x ∈ Ω, 1 < ‖x‖)
    {f : EuclideanSpace ℝ (Fin k) → ℝ} {γ : (Fin 1 → ℝ) → (Fin k → ℝ)}
    (hγ_def : D.IsDefinableMap Set.univ γ)
    (hγ_spec : ∀ t ∈ Set.Ioo 0 δ₁,
      WithLp.toLp 2 (γ ![t]) ∈ Ω ∧ DifferentiableAt ℝ f (WithLp.toLp 2 (γ ![t])) ∧
      f (WithLp.toLp 2 (γ ![t])) = t ∧
      c * ‖WithLp.toLp 2 (γ ![t])‖ ^ ((N : ℝ)⁻¹) * ‖radialGrad f (WithLp.toLp 2 (γ ![t]))‖ ≤
        ‖sphericalGrad f (WithLp.toLp 2 (γ ![t]))‖) :
    ∃ δ₂ > (0 : ℝ), δ₂ ≤ δ₁ ∧ ∃ M : ℝ, ∃ V : ℝ → ℝ,
      ContDiffOn ℝ 1 V (Set.Ioo 0 δ₂) ∧
      D.IsDefinableFun {u : Fin 1 → ℝ | u 0 ∈ Set.Ioo 0 δ₂} (fun u ↦ V (u 0)) ∧
      (∀ t ∈ Set.Ioo 0 δ₂, |V t| ≤ M) ∧ (∀ t ∈ Set.Ioo 0 δ₂, 0 ≤ deriv V t) ∧
      (∀ t ∈ Set.Ioo 0 δ₂,
        1 ≤ (‖WithLp.toLp 2 (γ ![t])‖ * ‖gradient f (WithLp.toLp 2 (γ ![t]))‖) * deriv V t) := by
  have hfin1_eq : ∀ u : Fin 1 → ℝ, (![u 0] : Fin 1 → ℝ) = u := fun u ↦ by ext i; fin_cases i; rfl
  let U₁ : Set (Fin 1 → ℝ) := {u | u 0 ∈ Set.Ioo 0 δ₁}
  have hU₁ : D.IsDefinable U₁ := isDefinable_Ioo_coord0 D δ₁
  let r : ℝ → ℝ := fun t ↦ Real.sqrt (∑ i : Fin k, (γ ![t] i) ^ 2)
  let u_coord : Fin k → ℝ → ℝ := fun i t ↦ γ ![t] i / r t
  have hr_eq_norm : ∀ t, r t = ‖WithLp.toLp 2 (γ ![t])‖ := fun t ↦ by
    rw [EuclideanSpace.norm_eq]
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hr_gt_one : ∀ t ∈ Set.Ioo 0 δ₁, 1 < r t :=
    fun t ht ↦ hr_eq_norm t ▸ hΩ_norm _ (hγ_spec t ht).1
  have hr_def : D.IsDefinableFun U₁ (fun u ↦ r (u 0)) :=
    ((isDefinableFun_finset_sum hU₁ Finset.univ fun i _ ↦ isDefinableFun_pow
      ((hγ_def.2 i).mono hU₁ (subset_univ _)) 2).sqrt
        fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).congr
      fun u _ ↦ by dsimp only [r]; rw [hfin1_eq]
  have hu_def : ∀ i : Fin k, D.IsDefinableFun U₁ (fun u ↦ u_coord i (u 0)) := fun i ↦
    (((hγ_def.2 i).mono hU₁ (subset_univ _)).div hr_def fun u hu ↦
      (zero_lt_one.trans (hr_gt_one (u 0) hu)).ne').congr
      fun u _ ↦ by dsimp only [u_coord]; rw [hfin1_eq]
  obtain ⟨δ', hδ', hδ'_le, hr_cd', ε_r, hε_r_abs, hε_r_deriv⟩ :=
    exists_Ioo_contDiffOn_and_sign_deriv hδ₁ hr_def
  obtain ⟨δ₂, hδ₂, hδ₂_le', hu_all⟩ :=
    exists_Ioo_finset_contDiffOn_and_sign_deriv Finset.univ hδ' (g := u_coord) fun i _ ↦
      (hu_def i).mono (isDefinable_Ioo_coord0 D δ') fun u hu ↦ ⟨hu.1, hu.2.trans_le hδ'_le⟩
  have hδ₂_le : δ₂ ≤ δ₁ := hδ₂_le'.trans hδ'_le
  have hr_cd : ContDiffOn ℝ 1 r (Set.Ioo 0 δ₂) := hr_cd'.mono (Ioo_subset_Ioo_right hδ₂_le')
  have hu_cd : ∀ i : Fin k, ContDiffOn ℝ 1 (u_coord i) (Set.Ioo 0 δ₂) :=
    fun i ↦ (hu_all i (Finset.mem_univ i)).1
  choose ε_u hε_u_abs hε_u_deriv using fun i ↦ (hu_all i (Finset.mem_univ i)).2
  let V : ℝ → ℝ := fun t ↦
    (ε_r * c⁻¹) * (-(N : ℝ) * (r t) ^ (-(N : ℝ)⁻¹)) + ∑ i : Fin k, ε_u i * u_coord i t
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega); have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hr_gt₂ : ∀ t ∈ Set.Ioo 0 δ₂, 1 < r t := fun t ht ↦ hr_gt_one t ⟨ht.1, ht.2.trans_le hδ₂_le⟩
  have hV_hasDeriv : ∀ t ∈ Set.Ioo 0 δ₂, HasDerivAt V
      (c⁻¹ * (r t) ^ (-(N : ℝ)⁻¹ - 1) * |deriv r t| + ∑ i : Fin k, |deriv (u_coord i) t|) t := by
    intro t ht; have hr_pos : 0 < r t := zero_lt_one.trans (hr_gt₂ t ht)
    have hd_r : HasDerivAt r (deriv r t) t :=
      ((hr_cd.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt
    have hd1 := ((hd_r.rpow_const (p := -(N : ℝ)⁻¹) (Or.inl hr_pos.ne')).const_mul
      (-(N : ℝ))).const_mul (ε_r * c⁻¹)
    have hsimp1 : (ε_r * c⁻¹) * (-(N : ℝ) * (deriv r t * (-(N : ℝ)⁻¹) *
        (r t) ^ (-(N : ℝ)⁻¹ - 1))) = c⁻¹ * (r t) ^ (-(N : ℝ)⁻¹ - 1) * |deriv r t| := by
      have h1 : (ε_r * c⁻¹) * (-(N : ℝ) * (deriv r t * (-(N : ℝ)⁻¹) * (r t) ^ (-(N : ℝ)⁻¹ - 1))) =
          c⁻¹ * ((N : ℝ) * (N : ℝ)⁻¹) * (r t) ^ (-(N : ℝ)⁻¹ - 1) * (ε_r * deriv r t) := by ring
      rw [h1, mul_inv_cancel₀ hN_ne, mul_one, hε_r_deriv t ⟨ht.1, ht.2.trans_le hδ₂_le'⟩]
    rw [hsimp1] at hd1
    have hd2 : HasDerivAt (fun s ↦ ∑ i : Fin k, ε_u i * u_coord i s)
        (∑ i : Fin k, |deriv (u_coord i) t|) t := by
      convert HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ (((hu_cd i).contDiffAt
        (isOpen_Ioo.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt.const_mul (ε_u i))
        using 1
      exact (Finset.sum_congr rfl fun i _ ↦ hε_u_deriv i t ht).symm
    exact hd1.add hd2
  have hV_cd : ContDiffOn ℝ 1 V (Set.Ioo 0 δ₂) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun t ht ↦ (hV_hasDeriv t ht).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.mpr ?_⟩
    have hcont_rpow := hr_cd.continuousOn.rpow_const (p := -(N : ℝ)⁻¹ - 1)
      fun t ht ↦ Or.inl (zero_lt_one.trans (hr_gt₂ t ht)).ne'
    have hcont_du : ∀ s : Finset (Fin k),
        ContinuousOn (fun t ↦ ∑ i ∈ s, |deriv (u_coord i) t|) (Set.Ioo 0 δ₂) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | insert a t ha ih =>
        refine ((((hu_cd a).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).abs).add ih).congr
          fun x _ ↦ by simp [Finset.sum_insert ha]
    exact (((continuousOn_const.mul hcont_rpow).mul
      (hr_cd.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).abs).add (hcont_du Finset.univ)).congr
      fun t ht ↦ (hV_hasDeriv t ht).deriv
  let U₂ : Set (Fin 1 → ℝ) := {u | u 0 ∈ Set.Ioo 0 δ₂}
  have hU₂ : D.IsDefinable U₂ := isDefinable_Ioo_coord0 D δ₂
  have hV_def : D.IsDefinableFun U₂ (fun u ↦ V (u 0)) := by
    have hrpow_def : D.IsDefinableFun U₂ (fun u ↦ (r (u 0)) ^ (-(N : ℝ)⁻¹)) := by
      let W₂ : Set (Fin 2 → ℝ) := {z | Fin.init z ∈ U₂}
      have hW₂ : D.IsDefinable W₂ := hU₂.preimage_coord Fin.castSucc
      have hmap0 : D.IsDefinableMap W₂ (fun z : Fin 2 → ℝ ↦ ![z 0]) :=
        ⟨hW₂, fun i ↦ by fin_cases i; exact IsDefinableFun.proj hW₂ 0⟩
      have hprod_W₂ : D.IsDefinableFun W₂
          (fun z ↦ z 1 ^ (2 * N) * ∑ j : Fin k, (γ ![z 0] j) ^ 2) :=
        (isDefinableFun_pow (IsDefinableFun.proj hW₂ 1) (2 * N)).mul
          (isDefinableFun_finset_sum hW₂ Finset.univ fun j _ ↦
            isDefinableFun_pow ((hγ_def.2 j).comp_map hmap0 fun _ _ ↦ trivial) 2)
      have hy₀_prod : ∀ t ∈ Set.Ioo 0 δ₂,
          (r t ^ (-(N : ℝ)⁻¹)) ^ (2 * N) * ∑ j : Fin k, (γ ![t] j) ^ 2 = 1 := fun t ht ↦ by
        have hr0_pos : 0 < r t := zero_lt_one.trans (hr_gt₂ t ht)
        have hsum_eq : ∑ j : Fin k, (γ ![t] j) ^ 2 = r t ^ 2 :=
          (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
        have h1 : (r t ^ (-(N : ℝ)⁻¹)) ^ (2 * N) = (r t ^ 2)⁻¹ := by
          rw [← Real.rpow_natCast _ (2 * N), ← Real.rpow_mul hr0_pos.le,
            show -(N : ℝ)⁻¹ * ((2 * N : ℕ) : ℝ) = -(2 : ℝ) by push_cast; field_simp,
            Real.rpow_neg hr0_pos.le, Real.rpow_two]
        rw [hsum_eq, h1, inv_mul_cancel₀ (pow_ne_zero 2 hr0_pos.ne')]
      refine ((IsDefinable.const_lt_coord D 0 1).inter
        (IsDefinable.eq_fun hprod_W₂ (IsDefinableFun.const hW₂ 1))).of_eq (Set.ext fun z ↦ ?_)
      have hz0_init : Fin.init z ∈ U₂ ↔ z 0 ∈ Set.Ioo 0 δ₂ := Iff.rfl
      have hz_last : z (Fin.last 1) = z 1 := rfl; have hz0_eq : Fin.init z 0 = z 0 := rfl
      simp only [mem_inter_iff, mem_ofPred_eq, W₂, hz0_init, hz_last, hz0_eq]
      refine ⟨fun ⟨hz1_pos, hz0, hprod⟩ ↦ ⟨hz0, ?_⟩, fun ⟨hz0, heq⟩ ↦
        ⟨heq ▸ Real.rpow_pos_of_pos (zero_lt_one.trans (hr_gt₂ (z 0) hz0)) _,
          hz0, heq ▸ hy₀_prod (z 0) hz0⟩⟩
      have hr0_pos : 0 < r (z 0) := zero_lt_one.trans (hr_gt₂ (z 0) hz0)
      have hsum_pos : 0 < ∑ j : Fin k, (γ ![z 0] j) ^ 2 := by
        rw [← Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; exact pow_pos hr0_pos 2
      exact (pow_left_inj₀ hz1_pos.le (Real.rpow_nonneg hr0_pos.le _) (by omega : 2 * N ≠ 0)).mp
        (mul_right_cancel₀ hsum_pos.ne' (hprod.trans (hy₀_prod (z 0) hz0).symm))
    exact ((IsDefinableFun.const hU₂ (ε_r * c⁻¹)).mul
      ((IsDefinableFun.const hU₂ (-(N : ℝ))).mul hrpow_def)).add
      (isDefinableFun_finset_sum hU₂ Finset.univ fun i _ ↦ (IsDefinableFun.const hU₂ (ε_u i)).mul
        ((hu_def i).mono hU₂ fun u hu ↦ ⟨hu.1, hu.2.trans_le hδ₂_le⟩))
  have hV_bdd : ∀ t ∈ Set.Ioo 0 δ₂, |V t| ≤ c⁻¹ * (N : ℝ) + (k : ℝ) := fun t ht ↦ by
    have hr_gt := hr_gt₂ t ht; have hr_pos : 0 < r t := zero_lt_one.trans hr_gt
    have ht1 : |(ε_r * c⁻¹) * (-(N : ℝ) * (r t) ^ (-(N : ℝ)⁻¹))| ≤ c⁻¹ * (N : ℝ) := by
      rw [abs_mul, abs_mul, hε_r_abs, one_mul, abs_inv, abs_of_pos hc, abs_mul, abs_neg,
        abs_of_pos hN_pos, abs_of_nonneg (Real.rpow_nonneg hr_pos.le _), ← mul_assoc]
      exact mul_le_of_le_one_right (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg hr_gt (neg_neg_of_pos (inv_pos.mpr hN_pos))).le
    have ht2 : |∑ i : Fin k, ε_u i * u_coord i t| ≤ (k : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i : Fin k, |ε_u i * u_coord i t|
          ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, hε_u_abs i, one_mul, abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
            refine (sq_le_sq₀ (abs_nonneg _) hr_pos.le).mp ?_
            rw [sq_abs, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
            exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (γ ![t] j)) (Finset.mem_univ i)
        _ = (k : ℝ) := by simp
    exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
  refine ⟨δ₂, hδ₂, hδ₂_le, c⁻¹ * (N : ℝ) + (k : ℝ), V, hV_cd, hV_def, hV_bdd,
    fun t ht ↦ by rw [(hV_hasDeriv t ht).deriv]; positivity, fun t ht ↦ ?_⟩
  have ht₁ : t ∈ Set.Ioo 0 δ₁ := ⟨ht.1, ht.2.trans_le hδ₂_le⟩
  obtain ⟨hxΩ, hdiff, _, hcone⟩ := hγ_spec t ht₁
  let x_t : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (γ ![t])
  let u_lp : ℝ → EuclideanSpace ℝ (Fin k) := fun s ↦ WithLp.toLp 2 (fun i ↦ u_coord i s)
  let u_lp' : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun i ↦ deriv (u_coord i) t)
  have hr_pos : 0 < r t := zero_lt_one.trans (hr_gt₂ t ht)
  have hd_r : HasDerivAt r (deriv r t) t :=
    ((hr_cd.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt
  have hd_ulp_pi : HasDerivAt (fun s i ↦ u_coord i s) (fun i ↦ deriv (u_coord i) t) t := by
    rw [hasDerivAt_iff_hasFDerivAt]
    convert (hasFDerivAt_pi (𝕜 := ℝ)).2 (fun i ↦ hasDerivAt_iff_hasFDerivAt.1
      (((hu_cd i).contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt
        one_ne_zero).hasDerivAt) using 1; ext i; simp
  have hd_ulp : HasDerivAt u_lp u_lp' t :=
    (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (fun i ↦ u_coord i t)).comp_hasDerivAt t hd_ulp_pi
  have hd_xt : HasDerivAt (fun s ↦ WithLp.toLp 2 (γ ![s]))
      (r t • u_lp' + deriv r t • u_lp t) t := by
    refine (hd_r.smul hd_ulp).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    ext i; simp [u_lp, u_coord, mul_div_cancel₀ _ (zero_lt_one.trans (hr_gt₂ s hs)).ne']
  have hd_comp1 : HasDerivAt (fun s ↦ f (WithLp.toLp 2 (γ ![s]))) 1 t :=
    (hasDerivAt_id t).congr_of_eventuallyEq <| by
      filter_upwards [isOpen_Ioo.mem_nhds ht₁] with s hs; exact (hγ_spec s hs).2.2.1
  have h1_eq : 1 = r t * ⟪gradient f x_t, u_lp'⟫_ℝ + deriv r t * ⟪gradient f x_t, u_lp t⟫_ℝ := by
    have hu := hd_comp1.unique (hdiff.hasFDerivAt.comp_hasDerivAt t hd_xt)
    have hgrad_apply : ∀ v, (fderiv ℝ f x_t) v = ⟪gradient f x_t, v⟫_ℝ :=
      fun v ↦ by rw [gradient, InnerProductSpace.toDual_symm_apply]
    rwa [hgrad_apply, inner_add_right, inner_smul_right, inner_smul_right] at hu
  have hulp_eq : u_lp t = (r t)⁻¹ • x_t := by ext i; simp [u_lp, x_t, u_coord, div_eq_inv_mul]
  have hinner_u_le : |⟪gradient f x_t, u_lp t⟫_ℝ| ≤ ‖radialGrad f x_t‖ := by
    rw [hulp_eq, inner_smul_right, abs_mul, abs_inv, abs_of_pos hr_pos, hr_eq_norm,
      inv_mul_eq_div, norm_radialGrad]
  have hrad_bound : ‖radialGrad f x_t‖ ≤
      (r t * ‖gradient f x_t‖) * (c⁻¹ * (r t) ^ (-(N : ℝ)⁻¹ - 1)) := by
    have hle_grad : c * (r t) ^ ((N : ℝ)⁻¹) * ‖radialGrad f x_t‖ ≤ ‖gradient f x_t‖ := by
      rw [hr_eq_norm]; exact hcone.trans (norm_sphericalGrad_le_norm_gradient f x_t)
    refine ((le_div_iff₀' (mul_pos hc (Real.rpow_pos_of_pos hr_pos _))).mpr hle_grad).trans_eq ?_
    rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hr_pos.le, Real.rpow_sub_one hr_pos.ne']
    field_simp [hr_pos.ne', hc.ne']
  have hterm1_le : deriv r t * ⟪gradient f x_t, u_lp t⟫_ℝ ≤
      (r t * ‖gradient f x_t‖) * (c⁻¹ * (r t) ^ (-(N : ℝ)⁻¹ - 1) * |deriv r t|) :=
    ((le_abs_self _).trans_eq (abs_mul (deriv r t) ⟪gradient f x_t, u_lp t⟫_ℝ)).trans
      (mul_le_mul_of_nonneg_left (hinner_u_le.trans hrad_bound) (abs_nonneg (deriv r t)))
      |>.trans_eq (by ring)
  have hterm2_le : r t * ⟪gradient f x_t, u_lp'⟫_ℝ ≤
      (r t * ‖gradient f x_t‖) * ∑ i : Fin k, |deriv (u_coord i) t| :=
    (mul_le_mul_of_nonneg_left (real_inner_le_norm (gradient f x_t) u_lp') hr_pos.le).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (norm_toLp_le_sum_abs fun i ↦ deriv (u_coord i) t) (norm_nonneg (gradient f x_t)))
        hr_pos.le) |>.trans_eq (by ring)
  rw [(hV_hasDeriv t ht).deriv]
  change 1 ≤ (‖x_t‖ * ‖gradient f x_t‖) *
      (c⁻¹ * (r t) ^ (-(N : ℝ)⁻¹ - 1) * |deriv r t| + ∑ i : Fin k, |deriv (u_coord i) t|)
  rw [← hr_eq_norm t, mul_add]; linarith

end OMinimalOneDimHelpers

/-! ### Unbounded O-Minimal Kurdyka–Łojasiewicz Theorem -/

section UnboundedOMinimalKLTheorem

private lemma unbounded_potential_blowup_false {δ₂ M : ℝ} (hδ₂ : 0 < δ₂) {V : ℝ → ℝ}
    (hV_cd : ContDiffOn ℝ 1 V (Set.Ioo 0 δ₂)) (hV_bdd : ∀ t ∈ Set.Ioo 0 δ₂, |V t| ≤ M)
    (hV_ge : ∀ t ∈ Set.Ioo 0 δ₂, (t ^ 2)⁻¹ ≤ deriv V t) : False := by
  let G : ℝ → ℝ := fun s ↦ V s + s⁻¹
  have hG_hasDeriv : ∀ s ∈ Set.Ioo 0 δ₂, HasDerivAt G (deriv V s - (s ^ 2)⁻¹) s := fun s hs ↦ by
    convert ((hV_cd.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt
      one_ne_zero).hasDerivAt.add (hasDerivAt_inv hs.1.ne') using 1
  have hG_mono : MonotoneOn G (Set.Ioo 0 δ₂) := monotoneOn_of_deriv_nonneg (convex_Ioo 0 δ₂)
    (hV_cd.continuousOn.add (continuousOn_inv₀.mono fun s (hs : s ∈ Set.Ioo 0 δ₂) ↦ hs.1.ne'))
    (fun s hs ↦
      (hG_hasDeriv s (by rwa [interior_Ioo] at hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [interior_Ioo] at hs; rw [(hG_hasDeriv s hs).deriv]; linarith [hV_ge s hs])
  let t₂ := δ₂ / 2; have ht₂ : t₂ ∈ Set.Ioo 0 δ₂ := ⟨half_pos hδ₂, half_lt_self hδ₂⟩
  let K := 2 * |M| + t₂⁻¹ + 1; let t₁ := min (t₂ / 2) K⁻¹
  have ht₁_pos : 0 < t₁ := lt_min (half_pos ht₂.1) (inv_pos.mpr (by positivity))
  have ht₁_lt : t₁ < t₂ := (min_le_left _ _).trans_lt (half_lt_self ht₂.1)
  have ht₁ : t₁ ∈ Set.Ioo 0 δ₂ := ⟨ht₁_pos, ht₁_lt.trans ht₂.2⟩
  have hmono_ineq := hG_mono ht₁ ht₂ ht₁_lt.le
  have hVt₁ := (abs_le.mp ((hV_bdd t₁ ht₁).trans (le_abs_self M))).1
  have hVt₂ := (abs_le.mp ((hV_bdd t₂ ht₂).trans (le_abs_self M))).2
  have ht₁_inv : K ≤ t₁⁻¹ := by simpa using inv_anti₀ ht₁_pos (min_le_right (t₂ / 2) K⁻¹)
  linarith

/-- **Unbounded o-minimal Kurdyka–Łojasiewicz inequality**: let `D` be an o-minimal structure on
`ℝ`, let `Ω ⊆ EuclideanSpace ℝ (Fin k)` be open with `∀ x ∈ Ω, 1 < ‖x‖`, let `f` be `D`-definable
on `Ω`, and let `0 < c` and `0 < η`. Then there exist `ν > 0` and `Ψ : ℝ → ℝ` such that `Ψ` is a
smooth desingularizing function on `[0, ν)`, `Ψ` is `D`-definable on `[0, ν)`, and every point
`x ∈ Ω` at which `f` is Fréchet differentiable with `f x ∈ Set.Ioo 0 ν` and
`c * ‖x‖ ^ η * ‖radialGrad f x‖ ≤ ‖sphericalGrad f x‖` satisfies
`1 ≤ deriv Ψ (f x) * ‖x‖ * ‖gradient f x‖`. -/
theorem exists_unbounded_oMinimal_kl (D : Real.OMinimalStructure) {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ : IsOpen Ω) (hΩ_norm : ∀ x ∈ Ω, 1 < ‖x‖)
    {f : EuclideanSpace ℝ (Fin k) → ℝ}
    (hf_def : D.IsDefinableFun (WithLp.ofLp '' Ω) (fun x : Fin k → ℝ ↦ f (WithLp.toLp 2 x)))
    {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    ∃ ν > (0 : ℝ), ∃ Ψ : ℝ → ℝ,
      IsSmoothDesingularizingOn ν Ψ ∧
      D.IsDefinableFun {t : Fin 1 → ℝ | t 0 ∈ Set.Ico 0 ν} (fun t ↦ Ψ (t 0)) ∧
      ∀ x ∈ Ω, DifferentiableAt ℝ f x → f x ∈ Set.Ioo 0 ν →
        c * ‖x‖ ^ η * ‖radialGrad f x‖ ≤ ‖sphericalGrad f x‖ →
        1 ≤ deriv Ψ (f x) * ‖x‖ * ‖gradient f x‖ := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hη
  let N : ℕ := n₀ + 1; have hN : 1 ≤ N := Nat.le_add_left 1 n₀
  have hN_inv_le : (N : ℝ)⁻¹ ≤ η := by simpa [N, one_div] using hn₀.le
  let U := WithLp.ofLp '' Ω; let f_fin := fun x : Fin k → ℝ ↦ f (WithLp.toLp 2 x)
  have hU := hf_def.definable_domain
  let Ux : Set (Fin (k + k) → ℝ) := {z | splitLeft z ∈ U}
  have hUx : D.IsDefinable Ux := hU.preimage_coord (Fin.castAdd k)
  have hf_Ux : D.IsDefinableFun Ux (fun z ↦ f_fin (splitLeft z)) :=
    hf_def.comp_map ⟨hUx, fun i ↦ IsDefinableFun.proj hUx (Fin.castAdd k i)⟩ fun _ hz ↦ hz
  have hx_sq_univ := isDefinableFun_finset_sum (IsDefinable.univ D (k + k)) Finset.univ fun i _ ↦
    isDefinableFun_pow (IsDefinableFun.proj (IsDefinable.univ D (k + k)) (Fin.castAdd k i)) 2
  have hg_sq_univ := isDefinableFun_finset_sum (IsDefinable.univ D (k + k)) Finset.univ fun i _ ↦
    isDefinableFun_pow (IsDefinableFun.proj (IsDefinable.univ D (k + k)) (Fin.natAdd k i)) 2
  have hxg_univ := isDefinableFun_finset_sum (IsDefinable.univ D (k + k)) Finset.univ fun i _ ↦
    (IsDefinableFun.proj (IsDefinable.univ D (k + k)) (Fin.natAdd k i)).mul
      (IsDefinableFun.proj (IsDefinable.univ D (k + k)) (Fin.castAdd k i))
  have hcone_set : D.IsDefinable {z : Fin (k + k) → ℝ |
      c ^ (2 * N) * (∑ i, splitLeft z i ^ 2) * (∑ i, splitRight z i * splitLeft z i) ^ (2 * N) ≤
        ((∑ i, splitRight z i ^ 2) * (∑ i, splitLeft z i ^ 2) -
          (∑ i, splitRight z i * splitLeft z i) ^ 2) ^ N} :=
    (IsDefinable.le_fun (((IsDefinableFun.const (IsDefinable.univ D _) (c ^ (2 * N))).mul
      hx_sq_univ).mul (isDefinableFun_pow hxg_univ (2 * N)))
      (isDefinableFun_pow ((hg_sq_univ.mul hx_sq_univ).sub (isDefinableFun_pow hxg_univ 2))
        N)).of_eq (Set.ext fun z ↦ by simp only [Set.mem_univ, true_and, mem_ofPred_eq]; rfl)
  let S_pair : Set (Fin (k + k) → ℝ) := {z | (WithLp.toLp 2 (splitLeft z) ∈ Ω ∧
      HasGradientAt f (WithLp.toLp 2 (splitRight z)) (WithLp.toLp 2 (splitLeft z))) ∧
    (z ∈ Ux ∧ 0 < f_fin (splitLeft z)) ∧
    c ^ (2 * N) * (∑ i, splitLeft z i ^ 2) * (∑ i, splitRight z i * splitLeft z i) ^ (2 * N) ≤
      ((∑ i, splitRight z i ^ 2) * (∑ i, splitLeft z i ^ 2) -
        (∑ i, splitRight z i * splitLeft z i) ^ 2) ^ N}
  have hSpair_def : D.IsDefinable S_pair := (isDefinable_hasGradientAt_graph D hΩ hf_def).inter
    ((IsDefinable.lt_fun (IsDefinableFun.const hUx 0) hf_Ux).inter hcone_set)
  have hmem_Spair_of : ∀ {y : EuclideanSpace ℝ (Fin k)}, y ∈ Ω → DifferentiableAt ℝ f y →
      0 < f y → c * ‖y‖ ^ η * ‖radialGrad f y‖ ≤ ‖sphericalGrad f y‖ →
      Fin.append y.ofLp (gradient f y).ofLp ∈ S_pair := fun {y} hyΩ hdiff hfy hcone ↦ by
    have hy1 := hΩ_norm _ hyΩ
    have hcone_N : c * ‖WithLp.toLp 2 y.ofLp‖ ^ ((N : ℝ)⁻¹) *
        ‖radialGrad f (WithLp.toLp 2 y.ofLp)‖ ≤ ‖sphericalGrad f (WithLp.toLp 2 y.ofLp)‖ :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hy1.le hN_inv_le) hc.le) (norm_nonneg _)).trans hcone
    have hpoly := (cone_poly_iff hN hc (zero_lt_one.trans hy1) f).mp hcone_N
    exact ⟨⟨by simpa [splitLeft_append] using hyΩ,
        by simpa [splitLeft_append, splitRight_append] using hdiff.hasGradientAt⟩,
      ⟨(mem_image_ofLp_iff _).mpr (by simpa [splitLeft_append] using hyΩ),
        by simpa [f_fin, splitLeft_append] using hfy⟩,
      by simpa [splitLeft_append, splitRight_append] using hpoly⟩
  have hof_mem_Spair : ∀ {z : Fin (k + k) → ℝ}, z ∈ S_pair →
      WithLp.toLp 2 (splitLeft z) ∈ Ω ∧ DifferentiableAt ℝ f (WithLp.toLp 2 (splitLeft z)) ∧
      WithLp.toLp 2 (splitRight z) = gradient f (WithLp.toLp 2 (splitLeft z)) ∧
      0 < f (WithLp.toLp 2 (splitLeft z)) ∧
      c * ‖WithLp.toLp 2 (splitLeft z)‖ ^ ((N : ℝ)⁻¹) *
        ‖radialGrad f (WithLp.toLp 2 (splitLeft z))‖ ≤
        ‖sphericalGrad f (WithLp.toLp 2 (splitLeft z))‖ := by
    rintro z ⟨⟨hxΩ, hgrad⟩, ⟨_, hfpos⟩, hpoly⟩
    have hg_eq := hgrad.gradient.symm
    have hg_ofLp : (gradient f (WithLp.toLp 2 (splitLeft z))).ofLp = splitRight z := by rw [← hg_eq]
    refine ⟨hxΩ, hgrad.differentiableAt, hg_eq, hfpos, ?_⟩
    exact (cone_poly_iff hN hc (zero_lt_one.trans (hΩ_norm _ hxΩ)) f).mpr (by rwa [hg_ofLp])
  let F_rel : Set (Fin (1 + (k + k)) → ℝ) :=
    {w | splitRight w ∈ S_pair ∧ f_fin (splitLeft (splitRight w)) = w 0}
  have hFrel_def : D.IsDefinable F_rel := by
    let Wx : Set (Fin (1 + (k + k)) → ℝ) := {w | splitRight w ∈ Ux}
    have hWx : D.IsDefinable Wx := hUx.preimage_splitRight
    have hfw : D.IsDefinableFun Wx (fun w ↦ f_fin (splitLeft (splitRight w))) :=
      hf_Ux.comp_map ⟨hWx, fun j ↦ IsDefinableFun.proj hWx (Fin.natAdd 1 j)⟩ fun _ hw ↦ hw
    exact (hSpair_def.preimage_splitRight.inter
      (IsDefinable.eq_fun hfw (IsDefinableFun.proj hWx 0))).of_eq
      (Set.ext fun w ↦ ⟨fun ⟨hs, _, heq⟩ ↦ ⟨hs, heq⟩, fun ⟨hs, heq⟩ ↦ ⟨hs, hs.2.1.1, heq⟩⟩)
  have happ0 : ∀ (t : ℝ) (z : Fin (k + k) → ℝ), Fin.append ![t] z 0 = t :=
    fun t z ↦ Fin.append_left ![t] z 0
  let I_fin : Set (Fin 1 → ℝ) := {u | ∃ z : Fin (k + k) → ℝ, Fin.append u z ∈ F_rel}
  obtain ⟨δ₀, hδ₀, hdisj_I | hsub_I⟩ := exists_Ioo_disjoint_or_subset_of_fupi
    (hFrel_def.exists_append).isFiniteUnionOfPointsAndIntervals_fin_one
  · refine ⟨δ₀, hδ₀, id, ⟨hδ₀, rfl, continuousOn_id, contDiffOn_id, fun _ _ ↦ by simp⟩,
      IsDefinableFun.proj ((IsDefinable.const_le_coord D 0 0).inter
        (IsDefinable.coord_lt_const D 0 δ₀)) 0, fun y hyΩ hdiff hfy hcone ↦ ?_⟩
    exfalso
    have hmemI : ![f y] ∈ I_fin := ⟨Fin.append y.ofLp (gradient f y).ofLp,
      by simpa [splitRight_append] using hmem_Spair_of hyΩ hdiff hfy.1 hcone,
      by simp [f_fin, splitLeft_append, splitRight_append, happ0]⟩
    exact Set.notMem_empty (f y) (hdisj_I ▸ ⟨hfy, hmemI⟩)
  · let Q_norm : (Fin (k + k) → ℝ) → ℝ :=
      fun z ↦ (∑ i, splitLeft z i ^ 2) * (∑ i, splitRight z i ^ 2)
    have hQ_univ : D.IsDefinableFun Set.univ Q_norm :=
      (hx_sq_univ.mul hg_sq_univ).of_eq
        (Set.ext fun z ↦ by simp only [mem_ofPred_eq, Set.mem_univ, true_and]; rfl)
    have mk_curve : ∀ {δ₁ : ℝ}, 0 < δ₁ → ∀ {B : Set (Fin (1 + (k + k)) → ℝ)}, D.IsDefinable B →
        (∀ t ∈ Set.Ioo 0 δ₁, ∃ z : Fin (k + k) → ℝ, Fin.append ![t] z ∈ B) →
        (∀ w ∈ B, w ∈ F_rel) → ∃ δ₂ > (0 : ℝ), δ₂ ≤ δ₁ ∧ ∃ M : ℝ, ∃ V : ℝ → ℝ,
          ∃ s : (Fin 1 → ℝ) → (Fin (k + k) → ℝ),
            (∀ t ∈ Set.Ioo 0 δ₁, Fin.append ![t] (s ![t]) ∈ B) ∧
            ContDiffOn ℝ 1 V (Set.Ioo 0 δ₂) ∧
            D.IsDefinableFun {u : Fin 1 → ℝ | u 0 ∈ Set.Ioo 0 δ₂} (fun u ↦ V (u 0)) ∧
            (∀ t ∈ Set.Ioo 0 δ₂, |V t| ≤ M) ∧ (∀ t ∈ Set.Ioo 0 δ₂, 0 ≤ deriv V t) ∧
            (∀ t ∈ Set.Ioo 0 δ₂, 1 ≤ (‖WithLp.toLp 2 (splitLeft (s ![t]))‖ *
              ‖gradient f (WithLp.toLp 2 (splitLeft (s ![t])))‖) * deriv V t) := by
      intro δ₁ hδ₁ B hB_def hB_ex hB_sub
      obtain ⟨s, hs_def, hs_sel⟩ := exists_definableMap_skolem (p := 1) (m := k + k) hB_def
      have hs_mem : ∀ t ∈ Set.Ioo 0 δ₁, Fin.append ![t] (s ![t]) ∈ B :=
        fun t ht ↦ hs_sel ![t] (hB_ex t ht)
      let γ : (Fin 1 → ℝ) → (Fin k → ℝ) := fun u ↦ splitLeft (s u)
      have hγ_spec : ∀ t ∈ Set.Ioo 0 δ₁, WithLp.toLp 2 (γ ![t]) ∈ Ω ∧
          DifferentiableAt ℝ f (WithLp.toLp 2 (γ ![t])) ∧ f (WithLp.toLp 2 (γ ![t])) = t ∧
          c * ‖WithLp.toLp 2 (γ ![t])‖ ^ ((N : ℝ)⁻¹) *
            ‖radialGrad f (WithLp.toLp 2 (γ ![t]))‖ ≤
            ‖sphericalGrad f (WithLp.toLp 2 (γ ![t]))‖ := fun t ht ↦ by
        have hF := hB_sub _ (hs_mem t ht)
        obtain ⟨hxΩ, hdiff, _, _, hcone⟩ :=
          hof_mem_Spair (by simpa [splitRight_append] using hF.1)
        exact ⟨hxΩ, hdiff, by simpa [f_fin, γ, splitRight_append, happ0] using hF.2, hcone⟩
      exact (exists_smooth_bounded_potential_along_curve hN hc hδ₁ hΩ_norm
        ⟨IsDefinable.univ D 1, fun i ↦ hs_def.2 (Fin.castAdd k i)⟩ hγ_spec).elim
        fun δ₂ ⟨hδ₂, hδ₂_le, M, V, hV_cd, hV_def, hV_bdd, hV_nn, hV_ineq⟩ ↦
          ⟨δ₂, hδ₂, hδ₂_le, M, V, s, hs_mem, hV_cd, hV_def, hV_bdd, hV_nn, hV_ineq⟩
    let Z_fin : Set (Fin 1 → ℝ) := {u | u 0 ∈ Set.Ioo 0 δ₀ ∧
      ∀ ε : ℝ, 0 < ε → ∃ z : Fin (k + k) → ℝ, Fin.append u z ∈ F_rel ∧ Q_norm z ≤ ε}
    have hQ_lift : D.IsDefinableFun Set.univ (fun q : Fin (2 + (k + k)) → ℝ ↦
        Q_norm (splitRight q)) := hQ_univ.comp_map ⟨IsDefinable.univ D _, fun j ↦
      IsDefinableFun.proj (IsDefinable.univ D _) (Fin.natAdd 2 j)⟩ fun _ _ ↦ trivial
    have hZ_def : D.IsDefinable Z_fin := by
      let σF : Fin (1 + (k + k)) → Fin (2 + (k + k)) :=
        Fin.addCases (fun _ ↦ Fin.castAdd (k + k) 0) (fun j ↦ Fin.natAdd 2 j)
      have hle_eps : D.IsDefinable {q : Fin (2 + (k + k)) → ℝ |
          Q_norm (splitRight q) ≤ q (Fin.castAdd (k + k) 1)} :=
        (IsDefinable.le_fun hQ_lift (IsDefinableFun.proj (IsDefinable.univ D _)
          (Fin.castAdd (k + k) 1))).of_eq (by ext q; simp)
      have hall_eps := (((IsDefinable.const_lt_coord D 0 (Fin.last 1)).compl).union
        ((hFrel_def.preimage_coord σF).inter hle_eps).exists_append).forall_snoc
      refine ((isDefinable_Ioo_coord0 D δ₀).inter hall_eps).of_eq (Set.ext fun u ↦ ?_)
      simp only [mem_inter_iff, mem_ofPred_eq, mem_union, mem_compl_iff, Fin.snoc_last,
        or_iff_not_imp_left, not_not, Z_fin]
      refine and_congr_right fun _ ↦ forall_congr' fun ε ↦ imp_congr_right fun _ ↦
        exists_congr fun z ↦ ?_
      have hσ : Fin.append (Fin.snoc u ε) z ∘ σF = Fin.append u z := by
        ext m; refine Fin.addCases (fun i ↦ by fin_cases i; simp [σF, Fin.append_left])
          (fun j ↦ by simp [σF, Fin.append_right]) m
      have h1 : Fin.append (Fin.snoc u ε) z (Fin.castAdd (k + k) 1) = ε := by
        rw [Fin.append_left]; exact Fin.snoc_last (α := fun _ ↦ ℝ) ε u
      rw [hσ, h1, splitRight_append]
    obtain ⟨δ₁', hδ₁', hdisj_Z | hsub_Z⟩ :=
      exists_Ioo_disjoint_or_subset_of_fupi hZ_def.isFiniteUnionOfPointsAndIntervals_fin_one
    · let δ₁ := min δ₀ δ₁'; have hδ₁ : 0 < δ₁ := lt_min hδ₀ hδ₁'
      let B₁ : Set (Fin (1 + (k + k)) → ℝ) := {w | w 0 ∈ Set.Ioo 0 δ₁ ∧ w ∈ F_rel ∧
        ∀ z : Fin (k + k) → ℝ, Fin.append ![w 0] z ∈ F_rel → Q_norm (splitRight w) ≤ 4 * Q_norm z}
      have hB₁_def : D.IsDefinable B₁ := by
        let σ₂ : Fin (1 + (k + k)) → Fin ((1 + (k + k)) + (k + k)) :=
          Fin.addCases (fun _ ↦ Fin.castAdd (k + k) 0) (fun j ↦ Fin.natAdd (1 + (k + k)) j)
        have hQw := hQ_univ.comp_map ⟨IsDefinable.univ D ((1 + (k + k)) + (k + k)),
          fun j ↦ IsDefinableFun.proj (IsDefinable.univ D _) (Fin.castAdd (k + k) (Fin.natAdd 1 j))⟩
          fun _ _ ↦ trivial
        have hQz := (IsDefinableFun.const (IsDefinable.univ D ((1 + (k + k)) + (k + k))) 4).mul
          (hQ_univ.comp_map ⟨IsDefinable.univ D _, fun j ↦ IsDefinableFun.proj
            (IsDefinable.univ D _) (Fin.natAdd (1 + (k + k)) j)⟩ fun _ _ ↦ trivial)
        have hle4 : D.IsDefinable {q : Fin ((1 + (k + k)) + (k + k)) → ℝ |
            Q_norm (splitRight (splitLeft q)) ≤ 4 * Q_norm (splitRight q)} :=
          (IsDefinable.le_fun hQw hQz).of_eq
            (Set.ext fun q ↦ by simp only [Set.mem_univ, true_and, mem_ofPred_eq]; rfl)
        have hall_z := (((hFrel_def.preimage_coord σ₂).compl).union hle4).forall_append
        refine ((isDefinable_Ioo_coord0 D δ₁).inter
          (hFrel_def.inter hall_z)).of_eq (Set.ext fun w ↦ ?_)
        simp only [mem_inter_iff, mem_ofPred_eq, mem_union, mem_compl_iff, or_iff_not_imp_left,
          not_not, splitLeft_append, splitRight_append, B₁]
        refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun z ↦ ?_
        have hσ : Fin.append w z ∘ σ₂ = Fin.append ![w 0] z := by
          ext m; refine Fin.addCases (fun i ↦ by fin_cases i; simp [σ₂, Fin.append_left])
            (fun j ↦ by simp [σ₂, Fin.append_right]) m
        rw [hσ]
      have hB₁_ex : ∀ t ∈ Set.Ioo 0 δ₁, ∃ z : Fin (k + k) → ℝ, Fin.append ![t] z ∈ B₁ := by
        intro t ht; have ht₀ : t ∈ Set.Ioo 0 δ₀ := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
        obtain ⟨z₀, hz₀⟩ := hsub_I ht₀
        have hnotZ : ![t] ∉ Z_fin :=
          fun hz ↦ Set.notMem_empty t (hdisj_Z ▸ ⟨⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩, hz⟩)
        simp only [Z_fin, mem_ofPred_eq, Matrix.cons_val_zero, ht₀, true_and, not_forall,
          not_exists, not_and, not_le] at hnotZ
        obtain ⟨ε₀, hε₀, hall_gt⟩ := hnotZ
        let A_t : Set ℝ := {q | ∃ z : Fin (k + k) → ℝ, Fin.append ![t] z ∈ F_rel ∧ q = Q_norm z}
        have hAne : A_t.Nonempty := ⟨Q_norm z₀, z₀, hz₀, rfl⟩
        have hAbdd : BddBelow A_t := ⟨ε₀, fun _ ⟨z, hz, hq⟩ ↦ hq ▸ (hall_gt z hz).le⟩
        have hinf_pos : 0 < sInf A_t :=
          hε₀.trans_le (le_csInf hAne fun _ ⟨z, hz, hq⟩ ↦ hq ▸ (hall_gt z hz).le)
        obtain ⟨_, ⟨z₁, hz₁, rfl⟩, hlt4⟩ :=
          exists_lt_of_csInf_lt hAne (by linarith : sInf A_t < 4 * sInf A_t)
        refine ⟨z₁, ?_⟩
        change (Fin.append ![t] z₁) 0 ∈ Set.Ioo 0 δ₁ ∧ Fin.append ![t] z₁ ∈ F_rel ∧ _
        rw [happ0]; refine ⟨ht, hz₁, fun z hz ↦ ?_⟩
        rw [splitRight_append]; linarith [csInf_le hAbdd ⟨z, hz, rfl⟩]
      obtain ⟨ν, hν, hν_le, M, V, s, hs_mem, hV_cd, hV_def, hV_bdd, hV_deriv_nn, hV_ineq⟩ :=
        mk_curve hδ₁ hB₁_def hB₁_ex fun _ hw ↦ hw.2.1
      let W : ℝ → ℝ := fun t ↦ 2 * V t + t
      have hW_hasDeriv : ∀ t ∈ Set.Ioo 0 ν, HasDerivAt W (2 * deriv V t + 1) t := fun t ht ↦
        (((hV_cd.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt
          one_ne_zero).hasDerivAt.const_mul 2).add (hasDerivAt_id t)
      have hW_mono : MonotoneOn W (Set.Ioo 0 ν) := monotoneOn_of_deriv_nonneg (convex_Ioo 0 ν)
        ((contDiffOn_const.mul hV_cd).add contDiffOn_id).continuousOn
        (fun t ht ↦
          (hW_hasDeriv t (by rwa [interior_Ioo] at ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [interior_Ioo] at ht; rw [(hW_hasDeriv t ht).deriv]; linarith [hV_deriv_nn t ht])
      have hW_ne : (W '' Set.Ioo 0 ν).Nonempty :=
        ⟨W (ν / 2), ν / 2, ⟨half_pos hν, half_lt_self hν⟩, rfl⟩
      have hW_bdd : BddBelow (W '' Set.Ioo 0 ν) := ⟨-2 * |M|, by
        rintro _ ⟨t, ht, rfl⟩; linarith [(abs_le.mp ((hV_bdd t ht).trans (le_abs_self M))).1, ht.1]⟩
      let L₀ := sInf (W '' Set.Ioo 0 ν); let Ψ : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else W t - L₀
      have hΨ_cd : ContDiffOn ℝ 1 Ψ (Set.Ioo 0 ν) :=
        ((((contDiffOn_const (c := (2 : ℝ))).mul hV_cd).add contDiffOn_id).sub
          (contDiffOn_const (c := L₀))).congr fun t ht ↦ by simp [Ψ, W, not_le.mpr ht.1]
      have hΨ_deriv : ∀ t ∈ Set.Ioo 0 ν, deriv Ψ t = 2 * deriv V t + 1 := fun t ht ↦ by
        have heq : Ψ =ᶠ[𝓝 t] fun s ↦ W s - L₀ := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; simp [Ψ, not_le.mpr hs.1]
        rw [heq.deriv_eq, ((hW_hasDeriv t ht).sub_const L₀).deriv]
      have hΨ_cont : ContinuousOn Ψ (Set.Ico 0 ν) := fun t ht ↦ by
        rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
        · rw [Metric.continuousWithinAt_iff]; intro ε hε
          obtain ⟨_, ⟨t_ε, ht_ε, rfl⟩, hWt_lt⟩ :=
            exists_lt_of_csInf_lt hW_ne (lt_add_of_pos_right L₀ hε)
          refine ⟨t_ε, ht_ε.1, fun s hs hdist ↦ ?_⟩
          rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
          · simp [Ψ, hε]
          · have hs_lt : s < t_ε := by rwa [Real.dist_eq, sub_zero, abs_of_pos hs_pos] at hdist
            have hs_Ioo : s ∈ Set.Ioo 0 ν := ⟨hs_pos, hs_lt.trans ht_ε.2⟩
            have hge := csInf_le hW_bdd ⟨s, hs_Ioo, rfl⟩; have hle := hW_mono hs_Ioo ht_ε hs_lt.le
            rw [Real.dist_eq, show Ψ s = W s - L₀ by simp [Ψ, not_le.mpr hs_pos],
              show Ψ 0 = 0 by simp [Ψ], sub_zero]
            exact abs_lt.mpr ⟨by linarith, by linarith⟩
        · exact (hΨ_cd.contDiffAt
            (isOpen_Ioo.mem_nhds ⟨ht_pos, ht.2⟩)).continuousAt.continuousWithinAt
      have hΨ_sm : IsSmoothDesingularizingOn ν Ψ := ⟨hν, by simp [Ψ], hΨ_cont, hΨ_cd,
        fun t ht ↦ by rw [hΨ_deriv t ht]; linarith [hV_deriv_nn t ht]⟩
      have hΨ_def : D.IsDefinableFun {t : Fin 1 → ℝ | t 0 ∈ Set.Ico 0 ν} (fun t ↦ Ψ (t 0)) := by
        let U_pos : Set (Fin 1 → ℝ) := {t | t 0 ∈ Set.Ioo 0 ν}
        have hW_def : D.IsDefinableFun U_pos (fun t ↦ W (t 0) - L₀) :=
          (((IsDefinableFun.const hV_def.definable_domain 2).mul hV_def).add
            (IsDefinableFun.proj hV_def.definable_domain 0)).sub
            (IsDefinableFun.const hV_def.definable_domain L₀)
        refine (IsDefinableFun.glue (h := fun t ↦ Ψ (t 0))
          (IsDefinableFun.const (IsDefinable.coord_eq_const D 0 0) 0) hW_def
          (fun t (ht : t 0 = 0) ↦ by simp [Ψ, ht]) (fun t ht ↦ by simp [Ψ, not_le.mpr ht.1.1])).mono
          ((IsDefinable.const_le_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 ν)) fun t ht ↦
            (eq_or_lt_of_le ht.1).elim (fun h0 ↦ Or.inl h0.symm) fun hp ↦ Or.inr ⟨hp, ht.2⟩
      refine ⟨ν, hν, Ψ, hΨ_sm, hΨ_def, fun y hyΩ hdiff hfy hcone ↦ ?_⟩
      let t := f y
      have hz_y : Fin.append ![t] (Fin.append y.ofLp (gradient f y).ofLp) ∈ F_rel :=
        ⟨by simpa [splitRight_append] using hmem_Spair_of hyΩ hdiff hfy.1 hcone,
          by simp [f_fin, splitLeft_append, splitRight_append, happ0, t]⟩
      have hB := hs_mem t ⟨hfy.1, hfy.2.trans_le hν_le⟩
      have hQ_le := hB.2.2 _ (by rwa [happ0]); rw [splitRight_append] at hQ_le
      have hB_sp := hof_mem_Spair (by simpa [splitRight_append] using hB.2.1.1)
      have hQ_gamma : Q_norm (s ![t]) = (‖WithLp.toLp 2 (splitLeft (s ![t]))‖ *
          ‖gradient f (WithLp.toLp 2 (splitLeft (s ![t])))‖) ^ 2 := by
        simp only [Q_norm, mul_pow, norm_sq_toLp, ← hB_sp.2.2.1]
      have hQ_y : 4 * Q_norm (Fin.append y.ofLp (gradient f y).ofLp) =
          (2 * (‖y‖ * ‖gradient f y‖)) ^ 2 := by
        dsimp only [Q_norm]
        rw [splitLeft_append, splitRight_append, ← norm_sq_toLp, ← norm_sq_toLp]
        change 4 * (‖y‖ ^ 2 * ‖gradient f y‖ ^ 2) = (2 * (‖y‖ * ‖gradient f y‖)) ^ 2; ring
      rw [hQ_gamma, hQ_y] at hQ_le
      have hnorm_le : ‖WithLp.toLp 2 (splitLeft (s ![t]))‖ *
          ‖gradient f (WithLp.toLp 2 (splitLeft (s ![t])))‖ ≤ 2 * (‖y‖ * ‖gradient f y‖) :=
        (sq_le_sq₀ (by positivity) (by positivity)).mp hQ_le
      have h2_le : 1 ≤ (2 * (‖y‖ * ‖gradient f y‖)) * deriv V t :=
        (hV_ineq t hfy).trans (mul_le_mul_of_nonneg_right hnorm_le (hV_deriv_nn t hfy))
      rw [hΨ_deriv t hfy]; linarith [show 0 ≤ ‖y‖ * ‖gradient f y‖ by positivity]
    · let δ₁ := min δ₀ δ₁'; have hδ₁ : 0 < δ₁ := lt_min hδ₀ hδ₁'
      let B₀ : Set (Fin (1 + (k + k)) → ℝ) :=
        {w | w 0 ∈ Set.Ioo 0 δ₁ ∧ w ∈ F_rel ∧ Q_norm (splitRight w) ≤ w 0 ^ 4}
      have hB₀_def : D.IsDefinable B₀ := by
        have hQw : D.IsDefinableFun Set.univ (fun w : Fin (1 + (k + k)) → ℝ ↦
            Q_norm (splitRight w)) := hQ_univ.comp_map ⟨IsDefinable.univ D _, fun j ↦
          IsDefinableFun.proj (IsDefinable.univ D _) (Fin.natAdd 1 j)⟩ fun _ _ ↦ trivial
        exact ((isDefinable_Ioo_coord0 D δ₁).inter (hFrel_def.inter (IsDefinable.le_fun hQw
          (isDefinableFun_pow (IsDefinableFun.proj (IsDefinable.univ D _) 0) 4)))).of_eq
          (by ext w; simp [B₀])
      have hB₀_ex : ∀ t ∈ Set.Ioo 0 δ₁, ∃ z : Fin (k + k) → ℝ, Fin.append ![t] z ∈ B₀ := fun t ht ↦
        let ⟨z, hzF, hzQ⟩ :=
          (hsub_Z ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩).2 (t ^ 4) (pow_pos ht.1 4)
        ⟨z, by rw [happ0]; exact ht, hzF, by simpa [splitRight_append, happ0] using hzQ⟩
      obtain ⟨δ₂, hδ₂, hδ₂_le, M, V, s, hs_mem, hV_cd, _, hV_bdd, hV_deriv_nn, hV_ineq⟩ :=
        mk_curve hδ₁ hB₀_def hB₀_ex fun _ hw ↦ hw.2.1
      refine False.elim (unbounded_potential_blowup_false hδ₂ hV_cd hV_bdd fun t ht ↦ ?_)
      have hB := hs_mem t ⟨ht.1, ht.2.trans_le hδ₂_le⟩
      have hsp := hof_mem_Spair (by simpa [splitRight_append] using hB.2.1.1)
      have hQ : (‖WithLp.toLp 2 (splitLeft (s ![t]))‖ *
          ‖gradient f (WithLp.toLp 2 (splitLeft (s ![t])))‖) ^ 2 ≤ (t ^ 2) ^ 2 := by
        have h2 : Q_norm (s ![t]) = (‖WithLp.toLp 2 (splitLeft (s ![t]))‖ *
            ‖gradient f (WithLp.toLp 2 (splitLeft (s ![t])))‖) ^ 2 := by
          simp only [Q_norm, mul_pow, norm_sq_toLp, ← hsp.2.2.1]
        linarith [show Q_norm (s ![t]) ≤ t ^ 4 by simpa [splitRight_append, happ0] using hB.2.2,
          show (t ^ 2) ^ 2 = t ^ 4 by ring]
      have hprod_le : ‖WithLp.toLp 2 (splitLeft (s ![t]))‖ *
          ‖gradient f (WithLp.toLp 2 (splitLeft (s ![t])))‖ ≤ t ^ 2 :=
        (sq_le_sq₀ (by positivity) (by positivity)).mp hQ
      exact (inv_le_iff_one_le_mul₀' (pow_pos ht.1 2)).mpr
        ((hV_ineq t ht).trans (mul_le_mul_of_nonneg_right hprod_le (hV_deriv_nn t ht)))

/-- Immediate specialization of `exists_unbounded_oMinimal_kl` when `f` is Fréchet differentiable
throughout the open exterior domain `Ω`. -/
theorem exists_unbounded_oMinimal_kl_of_differentiableOn (D : Real.OMinimalStructure) {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ : IsOpen Ω) (hΩ_norm : ∀ x ∈ Ω, 1 < ‖x‖)
    {f : EuclideanSpace ℝ (Fin k) → ℝ}
    (hf_def : D.IsDefinableFun (WithLp.ofLp '' Ω) (fun x : Fin k → ℝ ↦ f (WithLp.toLp 2 x)))
    (hf_diff : DifferentiableOn ℝ f Ω) {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    ∃ ν > (0 : ℝ), ∃ Ψ : ℝ → ℝ,
      IsSmoothDesingularizingOn ν Ψ ∧
      D.IsDefinableFun {t : Fin 1 → ℝ | t 0 ∈ Set.Ico 0 ν} (fun t ↦ Ψ (t 0)) ∧
      ∀ x ∈ Ω, f x ∈ Set.Ioo 0 ν →
        c * ‖x‖ ^ η * ‖radialGrad f x‖ ≤ ‖sphericalGrad f x‖ →
        1 ≤ deriv Ψ (f x) * ‖x‖ * ‖gradient f x‖ := by
  obtain ⟨ν, hν, Ψ, hΨ_sm, hΨ_def, hkl⟩ :=
    exists_unbounded_oMinimal_kl D hΩ hΩ_norm hf_def hc hη
  exact ⟨ν, hν, Ψ, hΨ_sm, hΨ_def,
    fun x hx ↦ hkl x hx (hf_diff.differentiableAt (hΩ.mem_nhds hx))⟩

end UnboundedOMinimalKLTheorem

/-! ### Homogeneous Benchmark and Cone-Condition Sharpness -/

section BenchmarkAndSharpness

/-- The homogeneous degree-zero rational benchmark `x ↦ (x 1) ^ 2 / ‖x‖ ^ 2` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def homogeneousAngleSq (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 1) ^ 2 / ‖x‖ ^ 2

/-- Definitional unfolding of `VariationalAnalysis.homogeneousAngleSq`. -/
theorem homogeneousAngleSq_def :
    homogeneousAngleSq = fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1) ^ 2 / ‖x‖ ^ 2 := rfl

/-- Pointwise evaluation formula for `VariationalAnalysis.homogeneousAngleSq`. -/
@[simp] theorem homogeneousAngleSq_apply (x : EuclideanSpace ℝ (Fin 2)) :
    homogeneousAngleSq x = (x 1) ^ 2 / ‖x‖ ^ 2 := rfl

/-- The square-root profile `t ↦ 2 * Real.sqrt t` is a smooth desingularizing function on `[0, ν)`
for every `0 < ν`. -/
theorem isSmoothDesingularizingOn_two_mul_sqrt {ν : ℝ} (hν : 0 < ν) :
    IsSmoothDesingularizingOn ν (fun t ↦ 2 * Real.sqrt t) := by
  have hderiv : ∀ t ∈ Set.Ioo 0 ν, HasDerivAt (fun s ↦ 2 * Real.sqrt s) (Real.sqrt t)⁻¹ t :=
    fun t ht ↦ by
      convert (Real.hasDerivAt_sqrt ht.1.ne').const_mul 2 using 1
      have hsq_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht.1).ne'; field_simp
  refine ⟨hν, by simp, (continuous_const.mul Real.continuous_sqrt).continuousOn, ?_,
    fun t ht ↦ by rw [(hderiv t ht).deriv]; exact inv_pos.mpr (Real.sqrt_pos.mpr ht.1)⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt, by simp,
    contDiffOn_zero.mpr ((Real.continuous_sqrt.continuousOn.inv₀
      fun t (ht : t ∈ Set.Ioo 0 ν) ↦ (Real.sqrt_pos.mpr ht.1).ne').congr
        fun t ht ↦ (hderiv t ht).deriv)⟩

private lemma hasGradientAt_homogeneousAngleSq {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    HasGradientAt homogeneousAngleSq
      (WithLp.toLp 2 ![-2 * x 0 * (x 1) ^ 2 / ‖x‖ ^ 4, 2 * (x 0) ^ 2 * x 1 / ‖x‖ ^ 4]) x := by
  let L₀ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  let L₁ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hnorm_eq : ∀ y : EuclideanSpace ℝ (Fin 2), ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 :=
    fun y ↦ by have h := norm_sq_toLp y.ofLp; rw [Fin.sum_univ_two] at h; exact h
  have hsq_ne : (x 0) ^ 2 + (x 1) ^ 2 ≠ 0 := hnorm_eq x ▸ pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hd0 := (hasDerivAt_pow 2 (x 0)).comp_hasFDerivAt x L₀.hasFDerivAt
  have hd1 := (hasDerivAt_pow 2 (x 1)).comp_hasFDerivAt x L₁.hasFDerivAt
  have hd_prod := hd1.mul ((hasDerivAt_inv hsq_ne).comp_hasFDerivAt x (hd0.add hd1))
  change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1) ^ 2 * ((y 0) ^ 2 + (y 1) ^ 2)⁻¹)
    _ x at hd_prod
  have hf_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1) ^ 2 * ((y 0) ^ 2 + (y 1) ^ 2)⁻¹) =
      homogeneousAngleSq := by ext y; rw [homogeneousAngleSq_apply, hnorm_eq, div_eq_mul_inv]
  rw [hf_eq] at hd_prod; rw [hasGradientAt_iff_hasFDerivAt]
  convert hd_prod using 1; ext v
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply,
    conj_trivial, add_apply, smul_apply, PiLp.proj_apply, L₀, L₁, smul_eq_mul]
  norm_num; have hnx4 : ‖x‖ ^ 4 = (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) ^ 2 := by rw [← hnorm_eq x]; ring
  rw [hnx4]; field_simp; ring

private lemma isDefinable_exteriorBall (D : Real.OMinimalStructure) (k : ℕ) :
    let Ω : Set (EuclideanSpace ℝ (Fin k)) := {x | 1 < ‖x‖}
    D.IsDefinable (WithLp.ofLp '' Ω) := by
  intro Ω
  have hsum := isDefinableFun_finset_sum (IsDefinable.univ D k) Finset.univ fun i _ ↦
    isDefinableFun_pow (IsDefinableFun.proj (IsDefinable.univ D k) i) 2
  refine (IsDefinable.lt_fun (IsDefinableFun.const (IsDefinable.univ D k) 1) hsum).of_eq ?_
  ext x; rw [mem_ofPred_eq, mem_image_ofLp_iff]; simp only [mem_univ, true_and]
  change 1 < ∑ i, x i ^ 2 ↔ 1 < ‖WithLp.toLp 2 x‖; rw [← norm_sq_toLp]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg (WithLp.toLp 2 x)],
    fun h ↦ by nlinarith [norm_nonneg (WithLp.toLp 2 x)]⟩

/-- **Homogeneous degree-zero benchmark**: on `Ω₂ = {x : EuclideanSpace ℝ (Fin 2) | 1 < ‖x‖}`,
`homogeneousAngleSq` is Fréchet differentiable, definable in every o-minimal structure `D`, takes
values in `Set.Ioo 0 (3 / 4)` on `Ω₂`, has identically vanishing radial gradient, and satisfies the
explicit unbounded `KL` bound `1 ≤ deriv Ψ (homogeneousAngleSq x) * ‖x‖ * ‖gradient ...‖` on
`Set.Ioo 0 (3 / 4)` with `Ψ t = 2 * Real.sqrt t`. -/
theorem homogeneousAngleSq_unbounded_kl :
    let Ω₂ : Set (EuclideanSpace ℝ (Fin 2)) := {x | 1 < ‖x‖}
    (∀ D : Real.OMinimalStructure,
      D.IsDefinableFun (WithLp.ofLp '' Ω₂)
        (fun x : Fin 2 → ℝ ↦ homogeneousAngleSq (WithLp.toLp 2 x))) ∧
    DifferentiableOn ℝ homogeneousAngleSq Ω₂ ∧
    (∃ x ∈ Ω₂, homogeneousAngleSq x ∈ Set.Ioo (0 : ℝ) (3 / 4)) ∧
    (∀ x ∈ Ω₂, radialGrad homogeneousAngleSq x = 0) ∧
    (∀ x ∈ Ω₂, homogeneousAngleSq x ∈ Set.Ioo (0 : ℝ) (3 / 4) →
      1 ≤ deriv (fun t ↦ 2 * Real.sqrt t) (homogeneousAngleSq x) *
        ‖x‖ * ‖gradient homogeneousAngleSq x‖) := by
  intro Ω₂
  refine ⟨fun D ↦ ?_, fun x hx ↦ ?_, ?_, fun x hx ↦ ?_, fun x hx hfx ↦ ?_⟩
  · have hU₂ := isDefinable_exteriorBall D 2
    refine ((isDefinableFun_pow (IsDefinableFun.proj hU₂ 1) 2).div
      ((isDefinableFun_pow (IsDefinableFun.proj hU₂ 0) 2).add
        (isDefinableFun_pow (IsDefinableFun.proj hU₂ 1) 2)) fun x hxU ↦ ?_).congr fun x _ ↦ ?_
    · rw [mem_image_ofLp_iff] at hxU
      have hsq : ‖WithLp.toLp 2 x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by rw [norm_sq_toLp, Fin.sum_univ_two]
      change 1 < ‖WithLp.toLp 2 x‖ at hxU; nlinarith [norm_nonneg (WithLp.toLp 2 x)]
    · rw [homogeneousAngleSq_apply, norm_sq_toLp, Fin.sum_univ_two]
  · exact (hasGradientAt_homogeneousAngleSq
      (norm_ne_zero_iff.mp (zero_lt_one.trans hx).ne')).differentiableAt.differentiableWithinAt
  · let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    have hnorm_sq : ‖x₀‖ ^ 2 = 5 := by rw [norm_sq_toLp, Fin.sum_univ_two]; norm_num
    refine ⟨x₀, show 1 < ‖x₀‖ by nlinarith [norm_nonneg x₀], ?_⟩
    rw [homogeneousAngleSq_apply, hnorm_sq]
    change (1 : ℝ) ^ 2 / 5 ∈ Set.Ioo 0 (3 / 4); constructor <;> norm_num
  · have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hx).ne'
    rw [radialGrad_apply, (hasGradientAt_homogeneousAngleSq hx_ne).gradient]
    have hinner : ⟪WithLp.toLp 2 ![-2 * x 0 * (x 1) ^ 2 / ‖x‖ ^ 4,
        2 * (x 0) ^ 2 * x 1 / ‖x‖ ^ 4], x⟫_ℝ = 0 := by
      simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]; ring
    rw [hinner, zero_div, zero_smul]
  · have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx; have hx_ne := norm_ne_zero_iff.mp hx_pos.ne'
    have hnorm_x : (x 0) ^ 2 + (x 1) ^ 2 = ‖x‖ ^ 2 := by
      have h := norm_sq_toLp x.ofLp; rw [Fin.sum_univ_two] at h; exact h.symm
    have hgnorm_sq : ‖gradient homogeneousAngleSq x‖ ^ 2 =
        (-2 * x 0 * (x 1) ^ 2 / ‖x‖ ^ 4) ^ 2 + (2 * (x 0) ^ 2 * x 1 / ‖x‖ ^ 4) ^ 2 := by
      rw [(hasGradientAt_homogeneousAngleSq hx_ne).gradient, norm_sq_toLp, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hg_sq : ‖x‖ ^ 2 * ‖gradient homogeneousAngleSq x‖ ^ 2 =
        4 * homogeneousAngleSq x * (1 - homogeneousAngleSq x) := by
      rw [hgnorm_sq, homogeneousAngleSq_apply]
      have hne2 := pow_ne_zero 2 hx_pos.ne'; have hne8 := pow_ne_zero 8 hx_pos.ne'
      field_simp; rw [← hnorm_x]; ring
    let t := homogeneousAngleSq x
    have ht_ge : (Real.sqrt t) ^ 2 ≤ (‖x‖ * ‖gradient homogeneousAngleSq x‖) ^ 2 := by
      rw [Real.sq_sqrt hfx.1.le, mul_pow, hg_sq]
      change t ≤ 4 * t * (1 - t); nlinarith [hfx.1, hfx.2]
    have hprod_ge := (sq_le_sq₀ (Real.sqrt_nonneg t) (by positivity)).mp ht_ge
    have hd := (Real.hasDerivAt_sqrt hfx.1.ne').const_mul 2
    have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr hfx.1
    rw [hd.deriv, show (2 : ℝ) * (1 / (2 * Real.sqrt t)) = (Real.sqrt t)⁻¹ by
        have h := hsqrt_pos.ne'; field_simp, mul_assoc]
    exact le_trans (inv_mul_cancel₀ hsqrt_pos.ne').ge
      (mul_le_mul_of_nonneg_left hprod_ge (inv_nonneg.mpr hsqrt_pos.le))

/-- The radial inverse-square potential `x ↦ (‖x‖ ^ 2)⁻¹` on `EuclideanSpace ℝ (Fin 1)`, used to
demonstrate the necessity of the radial-spherical cone condition in
`exists_unbounded_oMinimal_kl`. -/
@[expose] noncomputable def invNormSq (x : EuclideanSpace ℝ (Fin 1)) : ℝ := (‖x‖ ^ 2)⁻¹

/-- Definitional unfolding of `VariationalAnalysis.invNormSq`. -/
theorem invNormSq_def : invNormSq = fun x : EuclideanSpace ℝ (Fin 1) ↦ (‖x‖ ^ 2)⁻¹ := rfl

/-- Pointwise evaluation formula for `VariationalAnalysis.invNormSq`. -/
@[simp] theorem invNormSq_apply (x : EuclideanSpace ℝ (Fin 1)) : invNormSq x = (‖x‖ ^ 2)⁻¹ := rfl

private lemma hasGradientAt_invNormSq {x : EuclideanSpace ℝ (Fin 1)} (hx : x ≠ 0) :
    HasGradientAt invNormSq (WithLp.toLp 2 ![-2 * (x 0)⁻¹ ^ 3]) x := by
  let L₀ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hx0_ne : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
  have hd0 := (hasDerivAt_pow 2 (x 0)).comp_hasFDerivAt x L₀.hasFDerivAt
  change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0) ^ 2) _ x at hd0
  have hd_inv := (hasDerivAt_inv (pow_ne_zero 2 hx0_ne)).comp_hasFDerivAt x hd0
  change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ ((y 0) ^ 2)⁻¹) _ x at hd_inv
  have hf_eq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ ((y 0) ^ 2)⁻¹) = invNormSq := by
    ext y; have h := norm_sq_toLp y.ofLp; rw [Fin.sum_univ_one] at h; rw [invNormSq_apply, ← h]
  rw [hf_eq] at hd_inv; rw [hasGradientAt_iff_hasFDerivAt]
  convert hd_inv using 1; ext v
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_one,
    Matrix.cons_val_zero, RCLike.inner_apply, conj_trivial, smul_apply, PiLp.proj_apply, L₀,
    smul_eq_mul]
  norm_num; field_simp

/-- **Sharpness of the radial-spherical cone condition**: on
`Ω₁ = {x : EuclideanSpace ℝ (Fin 1) | 1 < ‖x‖}`, `invNormSq` is Fréchet differentiable and
definable in every o-minimal structure `D`, with `sphericalGrad invNormSq x = 0` and
`‖x‖ * ‖gradient invNormSq x‖ = 2 * invNormSq x`; yet no `ν > 0` and smooth desingularizing
function `Ψ` on `[0, ν)` can satisfy `1 ≤ deriv Ψ (invNormSq x) * ‖x‖ * ‖gradient invNormSq x‖`
for all `x ∈ Ω₁` with `invNormSq x ∈ Set.Ioo 0 ν`. -/
theorem not_exists_unbounded_kl_invNormSq :
    let Ω₁ : Set (EuclideanSpace ℝ (Fin 1)) := {x | 1 < ‖x‖}
    (∀ D : Real.OMinimalStructure,
      D.IsDefinableFun (WithLp.ofLp '' Ω₁)
        (fun x : Fin 1 → ℝ ↦ invNormSq (WithLp.toLp 2 x))) ∧
    DifferentiableOn ℝ invNormSq Ω₁ ∧
    (∀ x ∈ Ω₁, sphericalGrad invNormSq x = 0 ∧
      ‖x‖ * ‖gradient invNormSq x‖ = 2 * invNormSq x) ∧
    ¬ (∃ ν > (0 : ℝ), ∃ Ψ : ℝ → ℝ, IsSmoothDesingularizingOn ν Ψ ∧
        ∀ x ∈ Ω₁, invNormSq x ∈ Set.Ioo 0 ν →
          1 ≤ deriv Ψ (invNormSq x) * ‖x‖ * ‖gradient invNormSq x‖) := by
  intro Ω₁
  have hgrad_props : ∀ x ∈ Ω₁, sphericalGrad invNormSq x = 0 ∧
      ‖x‖ * ‖gradient invNormSq x‖ = 2 * invNormSq x := fun x hx ↦ by
    have hx_ne := norm_ne_zero_iff.mp (zero_lt_one.trans hx).ne'
    have hx0_ne : x 0 ≠ 0 := fun h0 ↦ hx_ne (by ext i; fin_cases i; exact h0)
    have hsq_x : ‖x‖ ^ 2 = (x 0) ^ 2 := by
      have h := norm_sq_toLp x.ofLp; rw [Fin.sum_univ_one] at h; exact h
    have hnorm_abs : ‖x‖ = |x 0| :=
      (sq_eq_sq₀ (norm_nonneg x) (abs_nonneg (x 0))).mp (hsq_x.trans (sq_abs (x 0)).symm)
    have hg := (hasGradientAt_invNormSq hx_ne).gradient
    have hrad_eq : radialGrad invNormSq x = gradient invNormSq x := by
      rw [radialGrad_apply, hg, hsq_x]; ext i; fin_cases i
      simp only [PiLp.smul_apply, PiLp.inner_apply, Fin.sum_univ_one, Fin.zero_eta,
        Matrix.cons_val_zero, RCLike.inner_apply, conj_trivial, smul_eq_mul]; field_simp
    refine ⟨by rw [sphericalGrad_apply, hrad_eq, sub_self], ?_⟩
    have hgnorm : ‖gradient invNormSq x‖ = 2 * |x 0|⁻¹ ^ 3 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [hg, norm_sq_toLp, Fin.sum_univ_one, Matrix.cons_val_zero, mul_pow, mul_pow,
        show (|x 0|⁻¹ ^ 3) ^ 2 = ((|x 0| ^ 2) ^ 3)⁻¹ by ring, sq_abs]; ring
    have habs_ne : |x 0| ≠ 0 := abs_ne_zero.mpr hx0_ne
    rw [hgnorm, invNormSq_apply, hnorm_abs]; field_simp
  refine ⟨fun D ↦ ?_, fun x hx ↦ ?_, hgrad_props, ?_⟩
  · refine ((isDefinableFun_pow (IsDefinableFun.proj (isDefinable_exteriorBall D 1) 0) 2).inv
      fun x hxU ↦ ?_).congr fun x _ ↦ by rw [invNormSq_apply, norm_sq_toLp, Fin.sum_univ_one]
    rw [mem_image_ofLp_iff] at hxU
    have hsq : ‖WithLp.toLp 2 x‖ ^ 2 = x 0 ^ 2 := by rw [norm_sq_toLp, Fin.sum_univ_one]
    change 1 < ‖WithLp.toLp 2 x‖ at hxU; nlinarith [norm_nonneg (WithLp.toLp 2 x)]
  · exact (hasGradientAt_invNormSq
      (norm_ne_zero_iff.mp (zero_lt_one.trans hx).ne')).differentiableAt.differentiableWithinAt
  · rintro ⟨ν, hν, Ψ, hΨ, hkl⟩
    let t₀ := min (ν / 2) (1 / 2)
    have ht₀_pos : 0 < t₀ := lt_min (half_pos hν) (by norm_num)
    have ht₀_lt_ν : t₀ < ν := (min_le_left _ _).trans_lt (half_lt_self hν)
    have ht₀_lt_one : t₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hderiv_ge : ∀ t ∈ Set.Ioo 0 t₀, (1 / 2 : ℝ) * t⁻¹ ≤ deriv Ψ t := fun t ht ↦ by
      have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht.1
      have hsqrt_lt1 : Real.sqrt t < 1 :=
        (Real.sqrt_lt_sqrt ht.1.le (ht.2.trans ht₀_lt_one)).trans_eq Real.sqrt_one
      let x_t : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(Real.sqrt t)⁻¹]
      have hnorm_xt : ‖x_t‖ = (Real.sqrt t)⁻¹ := by
        have h := norm_sq_toLp x_t.ofLp; rw [Fin.sum_univ_one] at h
        exact (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.mpr hsqrt_pos.le)).mp h
      have hxt_mem : x_t ∈ Ω₁ :=
        show 1 < ‖x_t‖ from hnorm_xt ▸ (one_lt_inv₀ hsqrt_pos).mpr hsqrt_lt1
      have hinv_xt : invNormSq x_t = t := by
        rw [invNormSq_apply, hnorm_xt, inv_pow, Real.sq_sqrt ht.1.le, inv_inv]
      have hineq := hkl x_t hxt_mem (hinv_xt ▸ ⟨ht.1, ht.2.trans ht₀_lt_ν⟩)
      rw [mul_assoc, (hgrad_props x_t hxt_mem).2, hinv_xt] at hineq
      have hdiv := (inv_le_iff_one_le_mul₀' (by linarith [ht.1] : 0 < 2 * t)).mpr
        (by linarith : 1 ≤ (2 * t) * deriv Ψ t)
      exact (by rw [mul_inv]; ring : (1 / 2 : ℝ) * t⁻¹ = (2 * t)⁻¹).trans_le hdiv
    let G : ℝ → ℝ := fun s ↦ Ψ s - (1 / 2 : ℝ) * Real.log s
    have hG_hasDeriv : ∀ s ∈ Set.Ioo 0 t₀, HasDerivAt G (deriv Ψ s - (1 / 2 : ℝ) * s⁻¹) s :=
      fun s hs ↦ (hΨ.differentiableAt ⟨hs.1, hs.2.trans ht₀_lt_ν⟩).hasDerivAt.sub
        ((Real.hasDerivAt_log hs.1.ne').const_mul (1 / 2 : ℝ))
    have hG_mono : MonotoneOn G (Set.Ioo 0 t₀) := monotoneOn_of_deriv_nonneg (convex_Ioo 0 t₀)
      ((hΨ.continuousOn.mono fun s (hs : s ∈ Set.Ioo 0 t₀) ↦ ⟨hs.1.le, hs.2.trans ht₀_lt_ν⟩).sub
        (continuousOn_const.mul (Real.continuousOn_log.mono
          fun s (hs : s ∈ Set.Ioo 0 t₀) ↦ hs.1.ne')))
      (fun s hs ↦
        (hG_hasDeriv s (by rwa [interior_Ioo] at hs)).differentiableAt.differentiableWithinAt)
      (by rw [interior_Ioo]; intro s hs; rw [(hG_hasDeriv s hs).deriv]; linarith [hderiv_ge s hs])
    let t₂ := t₀ / 2; have ht₂ : t₂ ∈ Set.Ioo 0 t₀ := ⟨half_pos ht₀_pos, half_lt_self ht₀_pos⟩
    let B := -(2 * G t₂) - 1; let t₁ := min (t₂ / 2) (Real.exp B)
    have ht₁_pos : 0 < t₁ := lt_min (half_pos ht₂.1) (Real.exp_pos B)
    have ht₁_lt : t₁ < t₂ := (min_le_left _ _).trans_lt (half_lt_self ht₂.1)
    have ht₁ : t₁ ∈ Set.Ioo 0 t₀ := ⟨ht₁_pos, ht₁_lt.trans ht₂.2⟩
    have hmono_ineq := hG_mono ht₁ ht₂ ht₁_lt.le
    have hΨ_nn : 0 ≤ Ψ t₁ := hΨ.nonneg ⟨ht₁.1.le, ht₁.2.trans ht₀_lt_ν⟩
    have hlog_le : Real.log t₁ ≤ B :=
      (Real.log_le_log ht₁_pos (min_le_right _ _)).trans_eq (Real.log_exp B)
    dsimp only [G, B] at hmono_ineq hlog_le; linarith

end BenchmarkAndSharpness

end VariationalAnalysis
