module

public import PaperLib.Analysis.Calculus.VectorCalculus.CrossProduct
public import PaperLib.Analysis.Calculus.VectorCalculus.Operators
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Three-Dimensional Curl and Classical Vector Calculus Identities

This module defines the three-dimensional curl operator `EuclideanSpace.curl3` (and its
coordinate-tuple counterpart `VectorCalculus.curl3` on `Fin 3 → ℝ`) and establishes the classical
first-order, second-order, radial, and whole-space integral identities of vector calculus.

## Main definitions

* `EuclideanSpace.curl3`: the 3D curl of a vector field on `EuclideanSpace ℝ (Fin 3)`.
* `VectorCalculus.curl3`: the 3D curl of a vector field on `Fin 3 → ℝ`.

## Main results

* Component formulas, basis-free cross-product sum formula (`curl3_eq_sum_cross3`), linearity,
  locality, `ContDiff`/`ContDiffAt` regularity, and compact-support preservation for `curl3`.
* Product and chain-rule differential identities: `divergence_smul`, `laplacian_mul`,
  `laplacian_smul`, and `laplacian_comp`.
* Radial formulas on `EuclideanSpace ℝ (Fin n)` away from the origin: `gradient_norm`,
  `norm_gradient_norm`, `laplacian_norm`, and `laplacian_comp_norm`.
* Three-dimensional curl and divergence identities: `curl3_gradient` (`∇ × (∇ f) = 0`),
  `divergence_curl3` (`∇ · (∇ × F) = 0`), `divergence_cross3`
  (`∇ · (F × G) = ⟨G, ∇ × F⟩ - ⟨F, ∇ × G⟩`), `curl3_smul`
  (`∇ × (φ F) = φ (∇ × F) + (∇ φ) × F`), and `curl3_curl3`
  (`∇ × (∇ × F) = ∇ (∇ · F) - Δ F`).
* Whole-space compactly supported integration identities for any additive Haar measure:
  vanishing of `∫ div F` and `∫ Δ f`, divergence integration by parts, Green's first identity,
  and Green's second identity.
* Unconditional `WithLp 2` transport bridges and transported identities in
  `namespace VectorCalculus`, together with concrete non-vacuity and sharpness witnesses.

All results are proved under standard Lean axioms.

## References

* Taosif Ahsan, Samuel A. Cohen, Alan H. Glasser, *Simply Connected Topology in Perturbed
  Vortices and Field-Reversed Configurations*, arXiv:2507.04596 (2025) (source licensed under CC
  BY 4.0).
-/

public section

open Filter MeasureTheory Topology
open scoped InnerProductSpace Laplacian Matrix

namespace EuclideanSpace

private lemma hasCompactSupport_of_local_zero {α β γ : Type*} [TopologicalSpace α]
    [Zero β] [Zero γ] {f : α → β} {g : α → γ} (hf : HasCompactSupport f)
    (hloc : ∀ x, f =ᶠ[𝓝 x] 0 → g x = 0) : HasCompactSupport g := by
  refine hf.mono' fun x hx ↦ ?_
  by_contra hnot
  have hzero : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hnot] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact hx (hloc x hzero)

private lemma coordPartialDeriv_ofLp_coordPartialDeriv {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffAt ℝ 2 F x) (i j k : Fin n) :
    coordPartialDeriv i (fun y ↦ (coordPartialDeriv j F y).ofLp k) x =
      coordPartialDeriv i (coordPartialDeriv j (fun y ↦ (F y).ofLp k)) x := by
  have hev : (fun y ↦ (coordPartialDeriv j F y).ofLp k) =ᶠ[𝓝 x]
      coordPartialDeriv j (fun y ↦ (F y).ofLp k) := by
    filter_upwards [(hF.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp)] with y hy
    exact (coordPartialDeriv_comp_continuousLinearMap (EuclideanSpace.proj (𝕜 := ℝ) k)
      (hy.differentiableAt (by norm_num))).symm
  exact coordPartialDeriv_congr_of_eventuallyEq hev

section Curl3

/-- The three-dimensional curl of a vector field
`F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)` at `x`. -/
noncomputable def curl3 (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![(coordPartialDeriv 1 F x).ofLp 2 - (coordPartialDeriv 2 F x).ofLp 1,
      (coordPartialDeriv 2 F x).ofLp 0 - (coordPartialDeriv 0 F x).ofLp 2,
      (coordPartialDeriv 0 F x).ofLp 1 - (coordPartialDeriv 1 F x).ofLp 0]

/-- Definitional unfolding of `EuclideanSpace.curl3`. -/
theorem curl3_def (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    curl3 F x =
      WithLp.toLp 2
        ![(coordPartialDeriv 1 F x).ofLp 2 - (coordPartialDeriv 2 F x).ofLp 1,
          (coordPartialDeriv 2 F x).ofLp 0 - (coordPartialDeriv 0 F x).ofLp 2,
          (coordPartialDeriv 0 F x).ofLp 1 - (coordPartialDeriv 1 F x).ofLp 0] := by
  rfl

/-- Zeroth coordinate of `EuclideanSpace.curl3`. -/
theorem curl3_apply_zero (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    (curl3 F x).ofLp 0 =
      (coordPartialDeriv 1 F x).ofLp 2 - (coordPartialDeriv 2 F x).ofLp 1 := by
  rfl

/-- First coordinate of `EuclideanSpace.curl3`. -/
theorem curl3_apply_one (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    (curl3 F x).ofLp 1 =
      (coordPartialDeriv 2 F x).ofLp 0 - (coordPartialDeriv 0 F x).ofLp 2 := by
  rfl

/-- Second coordinate of `EuclideanSpace.curl3`. -/
theorem curl3_apply_two (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    (curl3 F x).ofLp 2 =
      (coordPartialDeriv 0 F x).ofLp 1 - (coordPartialDeriv 1 F x).ofLp 0 := by
  rfl

/-- Basis-free cross-product sum formula: `curl3 F x = ∑ i, eᵢ × ∂ᵢ F(x)`. -/
theorem curl3_eq_sum_cross3 (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    curl3 F x = ∑ i : Fin 3, cross3 (EuclideanSpace.single i 1) (coordPartialDeriv i F x) := by
  ext k
  rw [WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_three]
  fin_cases k
  · simp [curl3_apply_zero, cross3_apply_zero]; ring
  · simp [curl3_apply_one, cross3_apply_one]; ring
  · simp [curl3_apply_two, cross3_apply_two]; ring

/-- The curl of the zero vector field vanishes identically. -/
@[simp, grind =]
theorem curl3_zero (x : EuclideanSpace ℝ (Fin 3)) :
    curl3 (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) x = 0 := by
  simp [curl3_eq_sum_cross3]

/-- The curl of a constant vector field vanishes identically. -/
@[simp]
theorem curl3_const (c : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    curl3 (fun _ : EuclideanSpace ℝ (Fin 3) ↦ c) x = 0 := by
  simp [curl3_eq_sum_cross3]

/-- Negation rule for `EuclideanSpace.curl3`. -/
theorem curl3_neg (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : curl3 (fun y ↦ -F y) x = -curl3 F x := by
  simp [curl3_eq_sum_cross3, coordPartialDeriv_neg]

/-- Constant scalar multiplication rule for `EuclideanSpace.curl3`. -/
theorem curl3_const_smul (c : ℝ) (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : curl3 (fun y ↦ c • F y) x = c • curl3 F x := by
  simp [curl3_eq_sum_cross3, coordPartialDeriv_const_smul, Finset.smul_sum]

/-- Additivity of `EuclideanSpace.curl3` for vector fields differentiable at `x`. -/
theorem curl3_add {F G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    curl3 (fun y ↦ F y + G y) x = curl3 F x + curl3 G x := by
  simp [curl3_eq_sum_cross3, coordPartialDeriv_add hF hG, Finset.sum_add_distrib]

/-- Subtractivity of `EuclideanSpace.curl3` for vector fields differentiable at `x`. -/
theorem curl3_sub {F G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    curl3 (fun y ↦ F y - G y) x = curl3 F x - curl3 G x := by
  simp [curl3_eq_sum_cross3, coordPartialDeriv_sub hF hG, Finset.sum_sub_distrib]

/-- Finite-sum linearity of `EuclideanSpace.curl3`. -/
theorem curl3_sum {ι : Type*} {s : Finset ι}
    {F : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hF : ∀ k ∈ s, DifferentiableAt ℝ (F k) x) :
    curl3 (fun y ↦ ∑ k ∈ s, F k y) x = ∑ k ∈ s, curl3 (F k) x := by
  simp only [curl3_eq_sum_cross3, coordPartialDeriv_sum hF, map_sum]
  exact Finset.sum_comm

/-- Locality of `EuclideanSpace.curl3` under eventual equality near `x`. -/
theorem curl3_congr_of_eventuallyEq {F G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (h : F =ᶠ[𝓝 x] G) : curl3 F x = curl3 G x := by
  rw [curl3_eq_sum_cross3, curl3_eq_sum_cross3]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [coordPartialDeriv_congr_of_eventuallyEq h]

/-- `ContDiff` closure of `EuclideanSpace.curl3`: taking the curl drops smoothness by one. -/
theorem ContDiff.curl3 {m k : WithTop ℕ∞}
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : ContDiff ℝ m F) (hk : k + 1 ≤ m) : ContDiff ℝ k (EuclideanSpace.curl3 F) := by
  have heq : EuclideanSpace.curl3 F = fun x ↦
      ∑ i : Fin 3,
        cross3CLM (EuclideanSpace.single i 1) (EuclideanSpace.coordPartialDeriv i F x) := by
    ext x j
    rw [curl3_eq_sum_cross3]
    simp
  rw [heq]
  exact ContDiff.sum fun i _ ↦
    (cross3CLM (EuclideanSpace.single i 1)).contDiff.comp (ContDiff.coordPartialDeriv hF hk i)

/-- `ContDiffAt` closure of `EuclideanSpace.curl3`. -/
theorem ContDiffAt.curl3 {m k : WithTop ℕ∞}
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    (hF : ContDiffAt ℝ m F x) (hk : k + 1 ≤ m) : ContDiffAt ℝ k (EuclideanSpace.curl3 F) x := by
  have heq : EuclideanSpace.curl3 F = fun y ↦
      ∑ i : Fin 3,
        cross3CLM (EuclideanSpace.single i 1) (EuclideanSpace.coordPartialDeriv i F y) := by
    ext y j
    rw [curl3_eq_sum_cross3]
    simp
  rw [heq]
  exact ContDiffAt.sum fun i _ ↦
    (cross3CLM (EuclideanSpace.single i 1)).contDiff.contDiffAt.comp x
      (ContDiffAt.coordPartialDeriv hF hk i)

/-- Compact support is preserved by `EuclideanSpace.curl3`. -/
theorem HasCompactSupport.curl3 {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : HasCompactSupport F) : HasCompactSupport (EuclideanSpace.curl3 F) :=
  hasCompactSupport_of_local_zero hF fun _ hz ↦ by
    rw [curl3_congr_of_eventuallyEq hz, curl3_zero]

end Curl3

section ProductAndChainIdentities

variable {n : ℕ}

/-- Divergence product rule: `div (φ • F) = ⟨grad φ, F⟩ + φ * div F`. -/
theorem divergence_smul {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ x) (hF : DifferentiableAt ℝ F x) :
    divergence (fun y ↦ φ y • F y) x = ⟪gradient φ x, F x⟫_ℝ + φ x * divergence F x := by
  rw [divergence_def, divergence_def, Finset.mul_sum, PiLp.inner_apply]
  have hsum :
      ∑ i : Fin n, (coordPartialDeriv i (fun y ↦ φ y • F y) x).ofLp i =
        ∑ i : Fin n, (coordPartialDeriv i φ x * (F x).ofLp i +
          φ x * (coordPartialDeriv i F x).ofLp i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coordPartialDeriv_smul hφ hF]
    simp
  rw [hsum, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ofLp_gradient_eq_coordPartialDeriv, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Laplacian product rule for `C²` scalar functions at `x`. -/
theorem laplacian_mul {f g : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    laplacian (fun y ↦ f y * g y) x =
      f x * laplacian g x + 2 * ⟪gradient f x, gradient g x⟫_ℝ + g x * laplacian f x := by
  rw [laplacian_eq_innerProductSpace_laplacian_of_contDiffAt (hf.mul hg),
    laplacian_eq_innerProductSpace_laplacian_of_contDiffAt hf,
    laplacian_eq_innerProductSpace_laplacian_of_contDiffAt hg]
  exact hf.laplacian_fun_mul hg

/-- Laplacian product rule for a `C²` scalar function multiplying a `C²` Banach-valued map. -/
theorem laplacian_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {F : EuclideanSpace ℝ (Fin n) → E}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ x) (hF : ContDiffAt ℝ 2 F x) :
    laplacian (fun y ↦ φ y • F y) x =
      φ x • laplacian F x + (2 : ℝ) • fderiv ℝ F x (gradient φ x) + laplacian φ x • F x := by
  have hsmul : ContDiffAt ℝ 2 (fun y ↦ φ y • F y) x := hφ.smul hF
  rw [laplacian_eq_innerProductSpace_laplacian_of_contDiffAt hsmul,
    laplacian_eq_innerProductSpace_laplacian_of_contDiffAt hφ,
    laplacian_eq_innerProductSpace_laplacian_of_contDiffAt hF]
  exact hφ.laplacian_fun_smul hF

/-- Laplacian chain rule for a `C²` scalar composition `φ ∘ f`. -/
theorem laplacian_comp {φ : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ (f x)) (hf : ContDiffAt ℝ 2 f x) :
    laplacian (φ ∘ f) x =
      deriv (deriv φ) (f x) * ‖gradient f x‖ ^ 2 + deriv φ (f x) * laplacian f x := by
  rw [laplacian_eq_innerProductSpace_laplacian_of_contDiffAt (hφ.comp x hf),
    laplacian_eq_innerProductSpace_laplacian_of_contDiffAt hf]
  exact hφ.laplacian_comp hf

end ProductAndChainIdentities

section RadialIdentities

variable {n : ℕ}

/-- Gradient of the Euclidean norm away from the origin: `∇ ‖·‖ (x) = ‖x‖⁻¹ • x`. -/
theorem gradient_norm {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x = ‖x‖⁻¹ • x := by
  have hf := TauCeti.hasFDerivAt_norm_of_ne hx
  have hgrad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) (‖x‖⁻¹ • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hf using 1
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
  exact hgrad.gradient

/-- The gradient of the Euclidean norm has unit length away from the origin. -/
theorem norm_gradient_norm {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ‖gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x‖ = 1 := by
  rw [gradient_norm hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- Laplacian of the Euclidean norm away from the origin: `Δ ‖·‖ (x) = (n - 1) / ‖x‖`. -/
theorem laplacian_norm {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    laplacian (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x = ((n : ℝ) - 1) / ‖x‖ := by
  have hnorm : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x :=
    contDiffAt_norm ℝ hx
  rw [laplacian_eq_innerProductSpace_laplacian_of_contDiffAt hnorm]
  have hid : ContDiffAt ℝ 2 (fun t : ℝ ↦ t) ‖x‖ := contDiff_id.contDiffAt
  have h := hid.laplacian_comp_norm hx
  have hd1 : deriv (fun t : ℝ ↦ t) ‖x‖ = 1 := congrFun (deriv_id'' (𝕜 := ℝ)) ‖x‖
  have hd2 : deriv (deriv fun t : ℝ ↦ t) ‖x‖ = 0 := by
    rw [deriv_id'' (𝕜 := ℝ), deriv_const]
  rw [hd1, hd2, finrank_euclideanSpace_fin] at h
  simpa using h

/-- Radial Laplacian formula: for `g` `C²` at `‖x‖` with `x ≠ 0`,
`Δ (g ∘ ‖·‖) (x) = g''(‖x‖) + ((n - 1) / ‖x‖) * g'(‖x‖)`. -/
theorem laplacian_comp_norm {g : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hg : ContDiffAt ℝ 2 g ‖x‖) (hx : x ≠ 0) :
    laplacian (fun y : EuclideanSpace ℝ (Fin n) ↦ g ‖y‖) x =
      deriv (deriv g) ‖x‖ + ((n : ℝ) - 1) / ‖x‖ * deriv g ‖x‖ := by
  have hnorm : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x :=
    contDiffAt_norm ℝ hx
  have h := laplacian_comp hg hnorm
  rw [norm_gradient_norm hx, laplacian_norm hx] at h
  change laplacian (g ∘ fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x = _
  rw [h]
  ring

end RadialIdentities

section CurlDivIdentities

/-- Curl of a gradient vanishes for `C²` scalar functions: `∇ × (∇ f) = 0`. -/
theorem curl3_gradient {f : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiffAt ℝ 2 f x) : curl3 (gradient f) x = 0 := by
  have hgrad_diff : DifferentiableAt ℝ (gradient f) x :=
    (hf.gradient_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hcomp (i j : Fin 3) :
      (coordPartialDeriv i (gradient f) x).ofLp j =
        coordPartialDeriv i (coordPartialDeriv j f) x := by
    change (EuclideanSpace.proj (𝕜 := ℝ) j) (coordPartialDeriv i (gradient f) x) = _
    rw [← coordPartialDeriv_comp_continuousLinearMap (EuclideanSpace.proj (𝕜 := ℝ) j) hgrad_diff]
    congr 1
    ext y
    exact ofLp_gradient_eq_coordPartialDeriv j f y
  ext k
  fin_cases k
  · simp [curl3_apply_zero, hcomp, coordPartialDeriv_comm hf]
  · simp [curl3_apply_one, hcomp, coordPartialDeriv_comm hf]
  · simp [curl3_apply_two, hcomp, coordPartialDeriv_comm hf]

/-- Divergence of a curl vanishes for `C²` vector fields: `∇ · (∇ × F) = 0`. -/
theorem divergence_curl3 {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hF : ContDiffAt ℝ 2 F x) :
    divergence (curl3 F) x = 0 := by
  have hcurl_diff : DifferentiableAt ℝ (curl3 F) x :=
    (ContDiffAt.curl3 hF (k := 1) (by norm_num)).differentiableAt (by norm_num)
  have hcd (j k : Fin 3) :
      DifferentiableAt ℝ (fun y ↦ (coordPartialDeriv j F y).ofLp k) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp x
      ((ContDiffAt.coordPartialDeriv hF (k := 1) (by norm_num) j).differentiableAt (by norm_num))
  have hFk (k : Fin 3) : ContDiffAt ℝ 2 (fun y ↦ (F y).ofLp k) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp x hF
  rw [divergence_eq_sum_coordPartialDeriv_comp hcurl_diff, Fin.sum_univ_three]
  have h0 : (fun y ↦ (curl3 F y).ofLp 0) =
      fun y ↦ (coordPartialDeriv 1 F y).ofLp 2 - (coordPartialDeriv 2 F y).ofLp 1 := by
    ext y; exact curl3_apply_zero F y
  have h1 : (fun y ↦ (curl3 F y).ofLp 1) =
      fun y ↦ (coordPartialDeriv 2 F y).ofLp 0 - (coordPartialDeriv 0 F y).ofLp 2 := by
    ext y; exact curl3_apply_one F y
  have h2 : (fun y ↦ (curl3 F y).ofLp 2) =
      fun y ↦ (coordPartialDeriv 0 F y).ofLp 1 - (coordPartialDeriv 1 F y).ofLp 0 := by
    ext y; exact curl3_apply_two F y
  rw [h0, h1, h2,
    coordPartialDeriv_sub (hcd 1 2) (hcd 2 1),
    coordPartialDeriv_sub (hcd 2 0) (hcd 0 2),
    coordPartialDeriv_sub (hcd 0 1) (hcd 1 0)]
  simp only [coordPartialDeriv_ofLp_coordPartialDeriv hF]
  rw [coordPartialDeriv_comm (hFk 0) 1 2,
    coordPartialDeriv_comm (hFk 1) 2 0,
    coordPartialDeriv_comm (hFk 2) 0 1]
  ring

/-- Divergence of a cross product: `∇ · (F × G) = ⟨G, ∇ × F⟩ - ⟨F, ∇ × G⟩`. -/
theorem divergence_cross3 {F G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    divergence (fun y ↦ cross3 (F y) (G y)) x =
      ⟪G x, curl3 F x⟫_ℝ - ⟪F x, curl3 G x⟫_ℝ := by
  rw [divergence_eq_sum_inner_fderiv, curl3_eq_sum_cross3 F x, curl3_eq_sum_cross3 G x,
    inner_sum, inner_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_cross3_apply hF hG (EuclideanSpace.single i 1), inner_add_left]
  have h1 : ⟪cross3 (fderiv ℝ F x (EuclideanSpace.single i 1)) (G x),
      EuclideanSpace.single i 1⟫_ℝ =
      ⟪G x, cross3 (EuclideanSpace.single i 1) (coordPartialDeriv i F x)⟫_ℝ := by
    rw [real_inner_comm, inner_cross3_cyclic, inner_cross3_cyclic, coordPartialDeriv_def]
  have h2 : ⟪cross3 (F x) (fderiv ℝ G x (EuclideanSpace.single i 1)),
      EuclideanSpace.single i 1⟫_ℝ =
      -⟪F x, cross3 (EuclideanSpace.single i 1) (coordPartialDeriv i G x)⟫_ℝ := by
    rw [real_inner_comm, inner_cross3_cyclic, cross3_anticomm, inner_neg_right,
      coordPartialDeriv_def]
  rw [h1, h2, sub_eq_add_neg]

/-- Curl of a scalar multiple: `∇ × (φ F) = φ (∇ × F) + (∇ φ) × F`. -/
theorem curl3_smul {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    (hφ : DifferentiableAt ℝ φ x) (hF : DifferentiableAt ℝ F x) :
    curl3 (fun y ↦ φ y • F y) x = φ x • curl3 F x + cross3 (gradient φ x) (F x) := by
  rw [curl3_eq_sum_cross3, curl3_eq_sum_cross3, Finset.smul_sum]
  have hgrad : gradient φ x =
      ∑ i : Fin 3, coordPartialDeriv i φ x • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    rw [WithLp.ofLp_sum, Finset.sum_apply, ofLp_gradient_eq_coordPartialDeriv]
    simp [PiLp.single_apply]
  have hcross : cross3 (gradient φ x) (F x) =
      ∑ i : Fin 3, coordPartialDeriv i φ x • cross3 (EuclideanSpace.single i 1) (F x) := by
    rw [hgrad, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  rw [hcross, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coordPartialDeriv_smul hφ hF, map_add, map_smul, map_smul, add_comm]

/-- Double-curl identity for `C²` vector fields: `∇ × (∇ × F) = ∇ (∇ · F) - Δ F`. -/
theorem curl3_curl3 {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hF : ContDiffAt ℝ 2 F x) :
    curl3 (curl3 F) x = gradient (divergence F) x - vecLaplacian F x := by
  have hcurl_diff : DifferentiableAt ℝ (curl3 F) x :=
    (ContDiffAt.curl3 hF (k := 1) (by norm_num)).differentiableAt (by norm_num)
  have hcd (j k : Fin 3) :
      DifferentiableAt ℝ (fun y ↦ (coordPartialDeriv j F y).ofLp k) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp x
      ((ContDiffAt.coordPartialDeriv hF (k := 1) (by norm_num) j).differentiableAt (by norm_num))
  have hFk (k : Fin 3) : ContDiffAt ℝ 2 (fun y ↦ (F y).ofLp k) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp x hF
  have hcurl_comp (i k : Fin 3) :
      (coordPartialDeriv i (curl3 F) x).ofLp k =
        coordPartialDeriv i (fun y ↦ (curl3 F y).ofLp k) x :=
    (coordPartialDeriv_comp_continuousLinearMap (EuclideanSpace.proj (𝕜 := ℝ) k) hcurl_diff).symm
  have h0 : (fun y ↦ (curl3 F y).ofLp 0) =
      fun y ↦ (coordPartialDeriv 1 F y).ofLp 2 - (coordPartialDeriv 2 F y).ofLp 1 := by
    ext y; exact curl3_apply_zero F y
  have h1 : (fun y ↦ (curl3 F y).ofLp 1) =
      fun y ↦ (coordPartialDeriv 2 F y).ofLp 0 - (coordPartialDeriv 0 F y).ofLp 2 := by
    ext y; exact curl3_apply_one F y
  have h2 : (fun y ↦ (curl3 F y).ofLp 2) =
      fun y ↦ (coordPartialDeriv 0 F y).ofLp 1 - (coordPartialDeriv 1 F y).ofLp 0 := by
    ext y; exact curl3_apply_two F y
  have hdiv : divergence F = fun y ↦ ∑ j : Fin 3, (coordPartialDeriv j F y).ofLp j := by
    ext y; exact divergence_def F y
  ext k
  rw [PiLp.sub_apply, ofLp_gradient_eq_coordPartialDeriv, ofLp_vecLaplacian,
    hdiv, coordPartialDeriv_sum (fun j _ ↦ hcd j j), Fin.sum_univ_three,
    laplacian_def, Fin.sum_univ_three]
  fin_cases k
  · dsimp
    rw [curl3_apply_zero, hcurl_comp 1 2, hcurl_comp 2 1, h2, h1,
      coordPartialDeriv_sub (hcd 0 1) (hcd 1 0),
      coordPartialDeriv_sub (hcd 2 0) (hcd 0 2)]
    simp only [coordPartialDeriv_ofLp_coordPartialDeriv hF]
    rw [coordPartialDeriv_comm (hFk 1) 1 0, coordPartialDeriv_comm (hFk 2) 2 0]
    ring
  · dsimp
    rw [curl3_apply_one, hcurl_comp 2 0, hcurl_comp 0 2, h0, h2,
      coordPartialDeriv_sub (hcd 1 2) (hcd 2 1),
      coordPartialDeriv_sub (hcd 0 1) (hcd 1 0)]
    simp only [coordPartialDeriv_ofLp_coordPartialDeriv hF]
    rw [coordPartialDeriv_comm (hFk 2) 2 1, coordPartialDeriv_comm (hFk 0) 0 1]
    ring
  · dsimp
    rw [curl3_apply_two, hcurl_comp 0 1, hcurl_comp 1 0, h1, h0,
      coordPartialDeriv_sub (hcd 2 0) (hcd 0 2),
      coordPartialDeriv_sub (hcd 1 2) (hcd 2 1)]
    simp only [coordPartialDeriv_ofLp_coordPartialDeriv hF]
    rw [coordPartialDeriv_comm (hFk 0) 0 2, coordPartialDeriv_comm (hFk 1) 1 2]
    ring

end CurlDivIdentities

section IntegralIdentities

variable {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]

/-- Whole-space divergence theorem without boundary: the integral of the divergence of a
compactly supported `C¹` vector field vanishes. -/
theorem integral_divergence_eq_zero_of_hasCompactSupport
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) :
    ∫ x, divergence F x ∂μ = 0 := by
  have hcomp (i : Fin n) : ContDiff ℝ 1 (fun y ↦ (F y).ofLp i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hF
  have hsupp (i : Fin n) : HasCompactSupport (fun y ↦ (F y).ofLp i) :=
    hFc.comp_left (map_zero (EuclideanSpace.proj (𝕜 := ℝ) i))
  have hdiv (x : EuclideanSpace ℝ (Fin n)) :
      divergence F x = ∑ i : Fin n, coordPartialDeriv i (fun y ↦ (F y).ofLp i) x :=
    divergence_eq_sum_coordPartialDeriv_comp (hF.differentiable one_ne_zero x)
  have hint (i : Fin n) :
      Integrable (fun x ↦ coordPartialDeriv i (fun y ↦ (F y).ofLp i) x) μ :=
    (ContDiff.continuous_coordPartialDeriv (hcomp i) i).integrable_of_hasCompactSupport
      (HasCompactSupport.coordPartialDeriv (hsupp i) i)
  simp_rw [hdiv]
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simpa only [coordPartialDeriv_def] using
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := μ)
      (hcomp i) (hsupp i) (EuclideanSpace.single i 1)

/-- The integral of the coordinate Laplacian of a compactly supported `C²` function vanishes. -/
theorem integral_laplacian_eq_zero_of_hasCompactSupport
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    ∫ x, laplacian f x ∂μ = 0 := by
  have heq : ∀ x, laplacian f x = Δ f x := fun x ↦
    laplacian_eq_innerProductSpace_laplacian_of_contDiffAt hf.contDiffAt
  simp_rw [heq]
  exact TauCeti.integral_laplacian_eq_zero_of_hasCompactSupport (μ := μ) hf hfc

/-- Divergence integration by parts when the scalar factor has compact support:
`∫ φ · (∇ · F) = -∫ ⟨∇ φ, F⟩`. -/
theorem integral_divergence_smul_eq_neg_integral_inner_gradient
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiff ℝ 1 φ) (hF : ContDiff ℝ 1 F) (hφc : HasCompactSupport φ) :
    ∫ x, φ x * divergence F x ∂μ = -∫ x, ⟪gradient φ x, F x⟫_ℝ ∂μ := by
  have hsmulc : HasCompactSupport (fun y ↦ φ y • F y) :=
    HasCompactSupport.of_support_subset_isCompact hφc fun x hx ↦
      subset_tsupport _ fun h0 ↦ hx (by simp [h0])
  have h0 : ∫ x, divergence (fun y ↦ φ y • F y) x ∂μ = 0 :=
    integral_divergence_eq_zero_of_hasCompactSupport (hφ.smul hF) hsmulc
  have hpoint (x : EuclideanSpace ℝ (Fin n)) :
      divergence (fun y ↦ φ y • F y) x = ⟪gradient φ x, F x⟫_ℝ + φ x * divergence F x :=
    divergence_smul (hφ.differentiable one_ne_zero x) (hF.differentiable one_ne_zero x)
  have hsupp1 : HasCompactSupport (fun x ↦ ⟪gradient φ x, F x⟫_ℝ) :=
    HasCompactSupport.of_support_subset_isCompact hφc.gradient fun x hx ↦
      subset_tsupport _ fun h0 ↦ hx (by simp [h0])
  have hint1 : Integrable (fun x ↦ ⟪gradient φ x, F x⟫_ℝ) μ :=
    ((hφ.continuous_gradient one_ne_zero).inner hF.continuous).integrable_of_hasCompactSupport
      hsupp1
  have hint2 : Integrable (fun x ↦ φ x * divergence F x) μ :=
    (hφ.continuous.mul (ContDiff.divergence hF (k := 0) (by norm_num)).continuous
      ).integrable_of_hasCompactSupport hφc.mul_right
  simp_rw [hpoint] at h0
  rw [integral_add hint1 hint2] at h0
  linarith

/-- Divergence integration by parts when the vector field has compact support:
`∫ φ · (∇ · F) = -∫ ⟨∇ φ, F⟩`. -/
theorem integral_divergence_smul_eq_neg_integral_inner_gradient_right
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiff ℝ 1 φ) (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) :
    ∫ x, φ x * divergence F x ∂μ = -∫ x, ⟪gradient φ x, F x⟫_ℝ ∂μ := by
  have hsmulc : HasCompactSupport (fun y ↦ φ y • F y) :=
    HasCompactSupport.of_support_subset_isCompact hFc fun x hx ↦
      subset_tsupport _ fun h0 ↦ hx (by simp [h0])
  have h0 : ∫ x, divergence (fun y ↦ φ y • F y) x ∂μ = 0 :=
    integral_divergence_eq_zero_of_hasCompactSupport (hφ.smul hF) hsmulc
  have hpoint (x : EuclideanSpace ℝ (Fin n)) :
      divergence (fun y ↦ φ y • F y) x = ⟪gradient φ x, F x⟫_ℝ + φ x * divergence F x :=
    divergence_smul (hφ.differentiable one_ne_zero x) (hF.differentiable one_ne_zero x)
  have hsupp1 : HasCompactSupport (fun x ↦ ⟪gradient φ x, F x⟫_ℝ) :=
    HasCompactSupport.of_support_subset_isCompact hFc fun x hx ↦
      subset_tsupport _ fun h0 ↦ hx (by simp [h0])
  have hint1 : Integrable (fun x ↦ ⟪gradient φ x, F x⟫_ℝ) μ :=
    ((hφ.continuous_gradient one_ne_zero).inner hF.continuous).integrable_of_hasCompactSupport
      hsupp1
  have hint2 : Integrable (fun x ↦ φ x * divergence F x) μ :=
    (hφ.continuous.mul (ContDiff.divergence hF (k := 0) (by norm_num)).continuous
      ).integrable_of_hasCompactSupport (HasCompactSupport.divergence hFc).mul_left
  simp_rw [hpoint] at h0
  rw [integral_add hint1 hint2] at h0
  linarith

/-- Green's first identity on whole space: for `C²` `u` and compactly supported `C¹` `v`,
`∫ ⟨∇ u, ∇ v⟩ = -∫ v · Δ u`. -/
theorem integral_inner_gradient_eq_neg_integral_mul_laplacian
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v) (hvc : HasCompactSupport v) :
    ∫ x, ⟪gradient u x, gradient v x⟫_ℝ ∂μ = -∫ x, v x * laplacian u x ∂μ := by
  have heq : ∀ x, laplacian u x = Δ u x := fun x ↦
    laplacian_eq_innerProductSpace_laplacian_of_contDiffAt hu.contDiffAt
  simp_rw [heq]
  exact TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := μ)
    (fun _ _ ↦ hu.contDiffAt) hv hvc

/-- Green's first identity (symmetric orientation): for compactly supported `C¹` `u` and `C²` `v`,
`∫ ⟨∇ u, ∇ v⟩ = -∫ u · Δ v`. -/
theorem integral_inner_gradient_eq_neg_integral_mul_laplacian_right
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u) (hv : ContDiff ℝ 2 v) :
    ∫ x, ⟪gradient u x, gradient v x⟫_ℝ ∂μ = -∫ x, u x * laplacian v x ∂μ := by
  have hcomm : (fun x ↦ ⟪gradient u x, gradient v x⟫_ℝ) =
      fun x ↦ ⟪gradient v x, gradient u x⟫_ℝ := funext fun x ↦ real_inner_comm _ _
  rw [hcomm]
  exact integral_inner_gradient_eq_neg_integral_mul_laplacian hv hu huc

/-- Green's second identity (symmetry of the Laplacian): for `C²` `u, v` with `u` compactly
supported, `∫ u · Δ v = ∫ v · Δ u`. -/
theorem integral_mul_laplacian_eq
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (huc : HasCompactSupport u) :
    ∫ x, u x * laplacian v x ∂μ = ∫ x, v x * laplacian u x ∂μ := by
  have h1 : ∫ x, ⟪gradient u x, gradient v x⟫_ℝ ∂μ = -∫ x, u x * laplacian v x ∂μ :=
    integral_inner_gradient_eq_neg_integral_mul_laplacian_right
      (hu.of_le (by norm_num)) huc hv
  have h2 : ∫ x, v x * divergence (gradient u) x ∂μ =
      -∫ x, ⟪gradient v x, gradient u x⟫_ℝ ∂μ :=
    integral_divergence_smul_eq_neg_integral_inner_gradient_right
      (hv.of_le (by norm_num)) (hu.gradient_right (m := 1) (by norm_num)) huc.gradient
  have hdiv : ∀ x, divergence (gradient u) x = laplacian u x := fun x ↦
    divergence_gradient_of_contDiffAt hu.contDiffAt
  have hcomm : (fun x ↦ ⟪gradient v x, gradient u x⟫_ℝ) =
      fun x ↦ ⟪gradient u x, gradient v x⟫_ℝ := funext fun x ↦ real_inner_comm _ _
  simp_rw [hdiv] at h2
  rw [hcomm] at h2
  linarith

/-- Green's second identity (symmetric compact-support hypothesis on `v`): for `C²` `u, v` with `v`
compactly supported, `∫ u · Δ v = ∫ v · Δ u`. -/
theorem integral_mul_laplacian_eq_right
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hvc : HasCompactSupport v) :
    ∫ x, u x * laplacian v x ∂μ = ∫ x, v x * laplacian u x ∂μ :=
  (integral_mul_laplacian_eq hv hu hvc).symm

/-- Green's second identity in difference form: for `C²` `u, v` with `u` compactly supported,
`∫ (u · Δ v - v · Δ u) = 0`. -/
theorem integral_mul_laplacian_sub_mul_laplacian
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (huc : HasCompactSupport u) :
    ∫ x, (u x * laplacian v x - v x * laplacian u x) ∂μ = 0 := by
  have hint1 : Integrable (fun x ↦ u x * laplacian v x) μ :=
    (hu.continuous.mul (ContDiff.laplacian hv (k := 0) (by norm_num)).continuous
      ).integrable_of_hasCompactSupport huc.mul_right
  have hint2 : Integrable (fun x ↦ v x * laplacian u x) μ :=
    (hv.continuous.mul (ContDiff.laplacian hu (k := 0) (by norm_num)).continuous
      ).integrable_of_hasCompactSupport (HasCompactSupport.laplacian huc).mul_left
  rw [integral_sub hint1 hint2, integral_mul_laplacian_eq hu hv huc, sub_self]

/-- Green's second identity in difference form with compact support on `v`. -/
theorem integral_mul_laplacian_sub_mul_laplacian_right
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hvc : HasCompactSupport v) :
    ∫ x, (u x * laplacian v x - v x * laplacian u x) ∂μ = 0 := by
  have h := integral_mul_laplacian_sub_mul_laplacian (μ := μ) hv hu hvc
  have hneg : (fun x ↦ u x * laplacian v x - v x * laplacian u x) =
      fun x ↦ -(v x * laplacian u x - u x * laplacian v x) := by ext x; ring
  rw [hneg, integral_neg, h, neg_zero]

end IntegralIdentities

end EuclideanSpace

namespace VectorCalculus

private lemma inner_toLp_eq_dotProduct {n : ℕ} (a b : Fin n → ℝ) :
    ⟪WithLp.toLp 2 a, WithLp.toLp 2 b⟫_ℝ = a ⬝ᵥ b := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

private lemma coordPartialDeriv_toLp_comp_ofLp {n : ℕ} (i : Fin n)
    (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace.coordPartialDeriv i (fun y ↦ WithLp.toLp 2 (F y.ofLp)) x =
      WithLp.toLp 2 (coordPartialDeriv i F x.ofLp) := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  have hcomp : (fun y : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (F y.ofLp)) =
      e.symm ∘ (fun y : EuclideanSpace ℝ (Fin n) ↦ F y.ofLp) := rfl
  rw [EuclideanSpace.coordPartialDeriv_def, hcomp, e.symm.comp_fderiv,
    ContinuousLinearMap.comp_apply, ← EuclideanSpace.coordPartialDeriv_def,
    coordPartialDeriv_comp_ofLp]
  rfl

section Curl3

/-- The three-dimensional curl of a coordinate-tuple vector field
`F : (Fin 3 → ℝ) → (Fin 3 → ℝ)` at `x`. -/
noncomputable def curl3 (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![coordPartialDeriv 1 F x 2 - coordPartialDeriv 2 F x 1,
    coordPartialDeriv 2 F x 0 - coordPartialDeriv 0 F x 2,
    coordPartialDeriv 0 F x 1 - coordPartialDeriv 1 F x 0]

/-- Definitional unfolding of `VectorCalculus.curl3`. -/
theorem curl3_def (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    curl3 F x =
      ![coordPartialDeriv 1 F x 2 - coordPartialDeriv 2 F x 1,
        coordPartialDeriv 2 F x 0 - coordPartialDeriv 0 F x 2,
        coordPartialDeriv 0 F x 1 - coordPartialDeriv 1 F x 0] := by
  rfl

/-- Zeroth coordinate of `VectorCalculus.curl3`. -/
theorem curl3_apply_zero (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    curl3 F x 0 = coordPartialDeriv 1 F x 2 - coordPartialDeriv 2 F x 1 := by
  rfl

/-- First coordinate of `VectorCalculus.curl3`. -/
theorem curl3_apply_one (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    curl3 F x 1 = coordPartialDeriv 2 F x 0 - coordPartialDeriv 0 F x 2 := by
  rfl

/-- Second coordinate of `VectorCalculus.curl3`. -/
theorem curl3_apply_two (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    curl3 F x 2 = coordPartialDeriv 0 F x 1 - coordPartialDeriv 1 F x 0 := by
  rfl

/-- Unconditional transport of `curl3` along `WithLp.ofLp`. -/
@[simp]
theorem curl3_comp_ofLp (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace.curl3 (fun y ↦ WithLp.toLp 2 (F y.ofLp)) x =
      WithLp.toLp 2 (curl3 F x.ofLp) := by
  ext k
  fin_cases k
  · simp [EuclideanSpace.curl3_apply_zero, curl3_apply_zero, coordPartialDeriv_toLp_comp_ofLp]
  · simp [EuclideanSpace.curl3_apply_one, curl3_apply_one, coordPartialDeriv_toLp_comp_ofLp]
  · simp [EuclideanSpace.curl3_apply_two, curl3_apply_two, coordPartialDeriv_toLp_comp_ofLp]

/-- Unconditional transport of `curl3` along `WithLp.toLp 2`. -/
@[simp]
theorem curl3_comp_toLp (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : Fin 3 → ℝ) :
    curl3 (fun y ↦ (F (WithLp.toLp 2 y)).ofLp) x =
      (EuclideanSpace.curl3 F (WithLp.toLp 2 x)).ofLp := by
  have h := congrArg WithLp.ofLp
    (curl3_comp_ofLp (fun y ↦ (F (WithLp.toLp 2 y)).ofLp) (WithLp.toLp 2 x))
  simpa using h.symm

/-- The curl of the zero tuple vector field vanishes. -/
@[simp, grind =]
theorem curl3_zero (x : Fin 3 → ℝ) :
    curl3 (0 : (Fin 3 → ℝ) → (Fin 3 → ℝ)) x = 0 := by
  have h := congrArg WithLp.ofLp
    (curl3_comp_ofLp (0 : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (WithLp.toLp 2 x))
  simpa [EuclideanSpace.curl3_zero] using h.symm

/-- The curl of a constant tuple vector field vanishes. -/
@[simp]
theorem curl3_const (c : Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    curl3 (fun _ : Fin 3 → ℝ ↦ c) x = 0 := by
  have h := congrArg WithLp.ofLp
    (curl3_comp_ofLp (fun _ : Fin 3 → ℝ ↦ c) (WithLp.toLp 2 x))
  simpa [EuclideanSpace.curl3_const] using h.symm

/-- Negation rule for `VectorCalculus.curl3`. -/
theorem curl3_neg (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    curl3 (fun y ↦ -F y) x = -curl3 F x := by
  ext k
  fin_cases k <;> simp [curl3_apply_zero, curl3_apply_one, curl3_apply_two, coordPartialDeriv_neg]
    <;> ring

/-- Constant scalar multiplication rule for `VectorCalculus.curl3`. -/
theorem curl3_const_smul (c : ℝ) (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    curl3 (fun y ↦ c • F y) x = c • curl3 F x := by
  ext k
  fin_cases k <;>
    simp [curl3_apply_zero, curl3_apply_one, curl3_apply_two, coordPartialDeriv_const_smul] <;>
    ring

/-- Additivity of `VectorCalculus.curl3`. -/
theorem curl3_add {F G : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    curl3 (fun y ↦ F y + G y) x = curl3 F x + curl3 G x := by
  ext k
  fin_cases k <;>
    simp [curl3_apply_zero, curl3_apply_one, curl3_apply_two, coordPartialDeriv_add hF hG] <;>
    ring

/-- Subtractivity of `VectorCalculus.curl3`. -/
theorem curl3_sub {F G : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    curl3 (fun y ↦ F y - G y) x = curl3 F x - curl3 G x := by
  ext k
  fin_cases k <;>
    simp [curl3_apply_zero, curl3_apply_one, curl3_apply_two, coordPartialDeriv_sub hF hG] <;>
    ring

/-- `ContDiff` closure of `VectorCalculus.curl3`. -/
theorem ContDiff.curl3 {m k : WithTop ℕ∞} {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hF : ContDiff ℝ m F) (hk : k + 1 ≤ m) : ContDiff ℝ k (VectorCalculus.curl3 F) := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  have hF' : ContDiff ℝ m (fun y : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 (F y.ofLp)) :=
    e.symm.contDiff.comp (hF.comp e.contDiff)
  have heq : VectorCalculus.curl3 F =
      e ∘ EuclideanSpace.curl3 (fun y ↦ WithLp.toLp 2 (F y.ofLp)) ∘ e.symm := by
    ext x i
    simp [e]
  rw [heq]
  exact e.contDiff.comp ((EuclideanSpace.ContDiff.curl3 hF' hk).comp e.symm.contDiff)

end Curl3

section TransportedIdentities

/-- Divergence product rule on `Fin n → ℝ`: `div (φ • F) = grad φ ⬝ᵥ F + φ * div F`. -/
theorem divergence_smul {n : ℕ} {φ : (Fin n → ℝ) → ℝ} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} (hφ : DifferentiableAt ℝ φ x) (hF : DifferentiableAt ℝ F x) :
    divergence (fun y ↦ φ y • F y) x = gradient φ x ⬝ᵥ F x + φ x * divergence F x := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hφ' : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ φ y.ofLp) (WithLp.toLp 2 x) :=
    hφ.comp (WithLp.toLp 2 x) e.differentiableAt
  have hF' : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (F y.ofLp)) (WithLp.toLp 2 x) :=
    e.symm.differentiableAt.comp (WithLp.toLp 2 x) (hF.comp (WithLp.toLp 2 x) e.differentiableAt)
  have h := EuclideanSpace.divergence_smul hφ' hF'
  have hsmul : (fun y : EuclideanSpace ℝ (Fin n) ↦ φ y.ofLp • WithLp.toLp 2 (F y.ofLp)) =
      fun y ↦ WithLp.toLp 2 (φ y.ofLp • F y.ofLp) := by ext y i; rfl
  have hgrad : _root_.gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ φ y.ofLp) (WithLp.toLp 2 x) =
      WithLp.toLp 2 (gradient φ x) := by
    ext i; exact congrFun (gradient_comp_ofLp φ (WithLp.toLp 2 x)) i
  rw [hsmul, divergence_comp_ofLp (fun y ↦ φ y • F y), divergence_comp_ofLp F,
    hgrad, inner_toLp_eq_dotProduct] at h
  simpa using h

/-- Laplacian product rule on `Fin n → ℝ`. -/
theorem laplacian_mul {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    laplacian (fun y ↦ f y * g y) x =
      f x * laplacian g x + 2 * (gradient f x ⬝ᵥ gradient g x) + g x * laplacian f x := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hf' : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ f y.ofLp) (WithLp.toLp 2 x) :=
    hf.comp (WithLp.toLp 2 x) e.contDiff.contDiffAt
  have hg' : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ g y.ofLp) (WithLp.toLp 2 x) :=
    hg.comp (WithLp.toLp 2 x) e.contDiff.contDiffAt
  have h := EuclideanSpace.laplacian_mul hf' hg'
  have hgf : _root_.gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ f y.ofLp) (WithLp.toLp 2 x) =
      WithLp.toLp 2 (gradient f x) := by
    ext i; exact congrFun (gradient_comp_ofLp f (WithLp.toLp 2 x)) i
  have hgg : _root_.gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ g y.ofLp) (WithLp.toLp 2 x) =
      WithLp.toLp 2 (gradient g x) := by
    ext i; exact congrFun (gradient_comp_ofLp g (WithLp.toLp 2 x)) i
  rw [laplacian_comp_ofLp (fun y ↦ f y * g y), laplacian_comp_ofLp f, laplacian_comp_ofLp g,
    hgf, hgg, inner_toLp_eq_dotProduct] at h
  simpa using h

/-- Curl of a gradient vanishes on `Fin 3 → ℝ`. -/
theorem curl3_gradient {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (hf : ContDiffAt ℝ 2 f x) :
    curl3 (gradient f) x = 0 := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  have hf' : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ f y.ofLp) (WithLp.toLp 2 x) :=
    hf.comp (WithLp.toLp 2 x) e.contDiff.contDiffAt
  have hgrad : _root_.gradient (fun y : EuclideanSpace ℝ (Fin 3) ↦ f y.ofLp) =
      fun y ↦ WithLp.toLp 2 (gradient f y.ofLp) := by
    ext y i; exact congrFun (gradient_comp_ofLp f y) i
  have h := congrArg WithLp.ofLp (EuclideanSpace.curl3_gradient hf')
  rw [hgrad, curl3_comp_ofLp] at h
  simpa using h

/-- Divergence of a curl vanishes on `Fin 3 → ℝ`. -/
theorem divergence_curl3 {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hF : ContDiffAt ℝ 2 F x) : divergence (curl3 F) x = 0 := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  have hF' : ContDiffAt ℝ 2
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 (F y.ofLp)) (WithLp.toLp 2 x) :=
    e.symm.contDiff.contDiffAt.comp (WithLp.toLp 2 x)
      (hF.comp (WithLp.toLp 2 x) e.contDiff.contDiffAt)
  have hcurl : EuclideanSpace.curl3 (fun y ↦ WithLp.toLp 2 (F y.ofLp)) =
      fun y ↦ WithLp.toLp 2 (curl3 F y.ofLp) := funext fun y ↦ curl3_comp_ofLp F y
  have h := EuclideanSpace.divergence_curl3 hF'
  rw [hcurl, divergence_comp_ofLp] at h
  simpa using h

/-- Curl of a scalar multiple on `Fin 3 → ℝ`:
`curl3 (φ • F) = φ • curl3 F + grad φ ⨯₃ F`. -/
theorem curl3_smul {φ : (Fin 3 → ℝ) → ℝ} {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hF : DifferentiableAt ℝ F x) :
    curl3 (fun y ↦ φ y • F y) x = φ x • curl3 F x + gradient φ x ⨯₃ F x := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  have hφ' : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ φ y.ofLp) (WithLp.toLp 2 x) :=
    hφ.comp (WithLp.toLp 2 x) e.differentiableAt
  have hF' : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 (F y.ofLp)) (WithLp.toLp 2 x) :=
    e.symm.differentiableAt.comp (WithLp.toLp 2 x) (hF.comp (WithLp.toLp 2 x) e.differentiableAt)
  have h := congrArg WithLp.ofLp (EuclideanSpace.curl3_smul hφ' hF')
  have hsmul : (fun y : EuclideanSpace ℝ (Fin 3) ↦ φ y.ofLp • WithLp.toLp 2 (F y.ofLp)) =
      fun y ↦ WithLp.toLp 2 (φ y.ofLp • F y.ofLp) := by ext y i; rfl
  have hgrad : _root_.gradient (fun y : EuclideanSpace ℝ (Fin 3) ↦ φ y.ofLp) (WithLp.toLp 2 x) =
      WithLp.toLp 2 (gradient φ x) := by
    ext i; exact congrFun (gradient_comp_ofLp φ (WithLp.toLp 2 x)) i
  rw [hsmul, curl3_comp_ofLp (fun y ↦ φ y • F y), curl3_comp_ofLp F,
    hgrad, EuclideanSpace.cross3_toLp] at h
  simpa using h

/-- Divergence of a cross product on `Fin 3 → ℝ`:
`div (F ⨯₃ G) = G ⬝ᵥ curl3 F - F ⬝ᵥ curl3 G`. -/
theorem divergence_cross3 {F G : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    divergence (fun y ↦ F y ⨯₃ G y) x = G x ⬝ᵥ curl3 F x - F x ⬝ᵥ curl3 G x := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  have hF' : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 (F y.ofLp)) (WithLp.toLp 2 x) :=
    e.symm.differentiableAt.comp (WithLp.toLp 2 x) (hF.comp (WithLp.toLp 2 x) e.differentiableAt)
  have hG' : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 (G y.ofLp)) (WithLp.toLp 2 x) :=
    e.symm.differentiableAt.comp (WithLp.toLp 2 x) (hG.comp (WithLp.toLp 2 x) e.differentiableAt)
  have h := EuclideanSpace.divergence_cross3 hF' hG'
  have hcross : (fun y : EuclideanSpace ℝ (Fin 3) ↦
      EuclideanSpace.cross3 (WithLp.toLp 2 (F y.ofLp)) (WithLp.toLp 2 (G y.ofLp))) =
      fun y ↦ WithLp.toLp 2 (F y.ofLp ⨯₃ G y.ofLp) := by
    ext y i
    exact congrFun (EuclideanSpace.ofLp_cross3 _ _) i
  rw [hcross, divergence_comp_ofLp (fun y ↦ F y ⨯₃ G y), curl3_comp_ofLp F, curl3_comp_ofLp G,
    inner_toLp_eq_dotProduct, inner_toLp_eq_dotProduct] at h
  simpa using h

/-- Double-curl identity on `Fin 3 → ℝ`: `curl3 (curl3 F) = grad (div F) - vecLaplacian F`. -/
theorem curl3_curl3 {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ} (hF : ContDiffAt ℝ 2 F x) :
    curl3 (curl3 F) x = gradient (divergence F) x - vecLaplacian F x := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  have hF' : ContDiffAt ℝ 2
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 (F y.ofLp)) (WithLp.toLp 2 x) :=
    e.symm.contDiff.contDiffAt.comp (WithLp.toLp 2 x)
      (hF.comp (WithLp.toLp 2 x) e.contDiff.contDiffAt)
  have hcurl : EuclideanSpace.curl3 (fun y ↦ WithLp.toLp 2 (F y.ofLp)) =
      fun y ↦ WithLp.toLp 2 (curl3 F y.ofLp) := funext fun y ↦ curl3_comp_ofLp F y
  have hdiv : EuclideanSpace.divergence (fun y ↦ WithLp.toLp 2 (F y.ofLp)) =
      fun y ↦ divergence F y.ofLp := funext fun y ↦ divergence_comp_ofLp F y
  have h := congrArg WithLp.ofLp (EuclideanSpace.curl3_curl3 hF')
  rw [hcurl, curl3_comp_ofLp, hdiv] at h
  simpa [gradient_comp_ofLp, vecLaplacian_comp_ofLp] using h

end TransportedIdentities

section Witnesses

private lemma coordPartialDeriv_rigidRotation (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace.coordPartialDeriv i
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![-y.ofLp 1, y.ofLp 0, 0]) x =
      WithLp.toLp 2 ![if i = 1 then -1 else 0, if i = 0 then 1 else 0, 0] := by
  have hdiff : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![-y.ofLp 1, y.ofLp 0, 0]) x := by
    have hpi : DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ ![-y.ofLp 1, y.ofLp 0, (0 : ℝ)]) x := by
      rw [differentiableAt_pi]; intro j
      fin_cases j
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiableAt.neg
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt
      · exact differentiableAt_const (0 : ℝ)
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.differentiableAt.comp x hpi
  ext k
  have hk := (EuclideanSpace.coordPartialDeriv_comp_continuousLinearMap (i := i)
    (EuclideanSpace.proj (𝕜 := ℝ) k) hdiff).symm
  change (EuclideanSpace.proj (𝕜 := ℝ) k)
      (EuclideanSpace.coordPartialDeriv i
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![-y.ofLp 1, y.ofLp 0, 0]) x) = _
  rw [hk]
  fin_cases k
  · dsimp
    have h0 : ((fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp 0) ∘
        fun y : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![-y.ofLp 1, y.ofLp 0, (0 : ℝ)]) =
        fun y ↦ -y.ofLp 1 := by ext y; rfl
    rw [h0, EuclideanSpace.coordPartialDeriv_neg, EuclideanSpace.coordPartialDeriv_coord]
    fin_cases i <;> simp
  · dsimp
    have h1 : ((fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp 1) ∘
        fun y : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![-y.ofLp 1, y.ofLp 0, (0 : ℝ)]) =
        fun y ↦ y.ofLp 0 := by ext y; rfl
    rw [h1, EuclideanSpace.coordPartialDeriv_coord]
    fin_cases i <;> simp
  · dsimp
    have h2 : ((fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp 2) ∘
        fun y : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![-y.ofLp 1, y.ofLp 0, (0 : ℝ)]) =
        fun _ ↦ (0 : ℝ) := by ext y; rfl
    rw [h2, EuclideanSpace.coordPartialDeriv_const]

/-- Non-vacuity and sharpness witness: the 3D rigid-rotation field `F(x) = (-x₁, x₀, 0)` has
nonzero curl `(0, 0, 2)`, zero divergence, divergence-free curl, and matching coordinate-tuple
curl `![0, 0, 2]`. -/
theorem witness_rigidRotation_curl3 (x : EuclideanSpace ℝ (Fin 3)) :
    let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun y ↦ WithLp.toLp 2 ![-y.ofLp 1, y.ofLp 0, 0]
    EuclideanSpace.curl3 F x = WithLp.toLp 2 ![0, 0, 2] ∧
      EuclideanSpace.curl3 F x ≠ 0 ∧
      EuclideanSpace.divergence F x = 0 ∧
      EuclideanSpace.divergence (EuclideanSpace.curl3 F) x = 0 ∧
      curl3 (fun y : Fin 3 → ℝ ↦ ![-y 1, y 0, 0]) x.ofLp = ![0, 0, 2] := by
  intro F
  have hcurl : EuclideanSpace.curl3 F x = WithLp.toLp 2 ![0, 0, 2] := by
    ext k
    fin_cases k
    · dsimp
      rw [EuclideanSpace.curl3_apply_zero, coordPartialDeriv_rigidRotation 1 x,
        coordPartialDeriv_rigidRotation 2 x]
      norm_num
    · dsimp
      rw [EuclideanSpace.curl3_apply_one, coordPartialDeriv_rigidRotation 2 x,
        coordPartialDeriv_rigidRotation 0 x]
      norm_num
    · dsimp
      rw [EuclideanSpace.curl3_apply_two, coordPartialDeriv_rigidRotation 0 x,
        coordPartialDeriv_rigidRotation 1 x]
      norm_num
  have hne : EuclideanSpace.curl3 F x ≠ 0 := by
    rw [hcurl]
    intro h0
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) h0
    norm_num at h2
  have hdiv : EuclideanSpace.divergence F x = 0 := by
    rw [EuclideanSpace.divergence_def, Fin.sum_univ_three,
      coordPartialDeriv_rigidRotation 0 x, coordPartialDeriv_rigidRotation 1 x,
      coordPartialDeriv_rigidRotation 2 x]
    norm_num
  have hFcd : ContDiffAt ℝ 2 F x := by
    have hpi : ContDiff ℝ 2
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ ![-y.ofLp 1, y.ofLp 0, (0 : ℝ)]) := by
      rw [contDiff_pi]; intro j
      fin_cases j
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.neg
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
      · exact contDiff_const
    exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp hpi).contDiffAt
  have hdivcurl : EuclideanSpace.divergence (EuclideanSpace.curl3 F) x = 0 :=
    EuclideanSpace.divergence_curl3 hFcd
  have htuple : curl3 (fun y : Fin 3 → ℝ ↦ ![-y 1, y 0, 0]) x.ofLp = ![0, 0, 2] := by
    have ht := congrArg WithLp.ofLp
      (curl3_comp_ofLp (fun y : Fin 3 → ℝ ↦ ![-y 1, y 0, 0]) x)
    rw [show (fun y : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![-y.ofLp 1, y.ofLp 0, 0]) = F
      from rfl, hcurl] at ht
    exact ht.symm
  exact ⟨hcurl, hne, hdiv, hdivcurl, htuple⟩

/-- Non-vacuity witness for the 3D radial Laplacian formula: `Δ (‖y‖ ^ 3)` evaluated at
`e₀ = (1, 0, 0)` equals `12 = g''(1) + 2 g'(1)`. -/
theorem witness_radial_cube_laplacian :
    EuclideanSpace.laplacian (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 3)
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 12 := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hnorm : ‖e₀‖ = 1 := by
    simp [e₀]
  have hne : e₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  have hg : ContDiffAt ℝ 2 (fun r : ℝ ↦ r ^ 3) ‖e₀‖ := (contDiff_id.pow 3).contDiffAt
  have h := EuclideanSpace.laplacian_comp_norm hg hne
  have hd1 : deriv (fun r : ℝ ↦ r ^ 3) = fun r : ℝ ↦ 3 * r ^ 2 := by
    ext r
    have hpow := (hasDerivAt_pow 3 r).deriv
    simp [hpow]
  have hd2 : deriv (deriv fun r : ℝ ↦ r ^ 3) ‖e₀‖ = 6 * ‖e₀‖ := by
    rw [hd1]
    have hmul : HasDerivAt (fun r : ℝ ↦ 3 * r ^ 2) (6 * ‖e₀‖) ‖e₀‖ := by
      convert (hasDerivAt_pow 2 ‖e₀‖).const_mul (3 : ℝ) using 1
      ring
    exact hmul.deriv
  rw [hd2, hd1, hnorm] at h
  norm_num at h
  exact h

end Witnesses

end VectorCalculus
