module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Instances.RealVectorSpace

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Local Additive Heyde Functional Equations and Quadratic Forms

This module provides reusable infrastructure under standard Lean axioms for automatic
`ℝ`-linearity of topological additive automorphisms on real topological vector spaces and the
local-to-global quadratic extraction step in Feldman's nonnegative Heyde theorem.

## Mathematical overview

1. **Automatic real-linearity (`PaperLib.ContinuousAddEquiv.toContinuousLinearEquiv`)**:
   Any topological additive equivalence `e : E ≃ₜ+ F` between real topological vector spaces with
   Hausdorff codomain `F` is `ℚ`-linear by additivity and `ℝ`-linear by density of `ℚ` in `ℝ` and
   continuity of scalar multiplication.
2. **Smooth mollification and vanishing third Fréchet derivative**:
   If `φ₁, φ₂ : E → ℝ` are smooth (`C^∞`) and satisfy the local additive Heyde equation
   `φ₁ (u + v) + φ₂ (u + B v) = φ₁ (u - v) + φ₂ (u - B v)` near `0` for an automorphism `B` with
   `I + B` bijective, differentiating along rays and applying trilinear polarization forces
   `D^3 (φ₁ + φ₂) = 0` on a ball around `0`.
3. **Local parallelogram law (`PaperLib.ProbabilityTheory.continuous_heyde_local_parallelogram`)**:
   Smooth even cutoff and Haar-mollifier approximation extend the third-derivative vanishing
   argument to any pair of locally continuous even functions `g₁, g₂` satisfying the local Heyde
   equation near `0` with `g₁ 0 = g₂ 0 = 0`, yielding the local parallelogram identity for
   `g₁ + g₂` on a smaller ball `ball 0 r₀`.
4. **Global quadratic extension
   (`PaperLib.ProbabilityTheory.exists_posSemidef_of_local_parallelogram`)**:
   Dyadic rescaling `4 ^ k * g ((1 / 2) ^ k • x)` extends any continuous nonnegative local
   parallelogram function on `ball 0 r₀` to a global continuous quadratic form on `E`, whose
   polarization defines a continuous symmetric positive-semidefinite bilinear form
   `Q : E →L[ℝ] E →L[ℝ] ℝ` agreeing with `g` on `ball 0 r₀`.

## Main definitions

* `PaperLib.ContinuousAddEquiv.toContinuousLinearEquiv`: upgrades a topological additive
  equivalence `e : E ≃ₜ+ F` between real topological vector spaces with Hausdorff codomain `F` to
  a continuous linear equivalence `E ≃L[ℝ] F`.

## Main results

* `PaperLib.ContinuousAddEquiv.toContinuousLinearEquiv_def`,
  `PaperLib.ContinuousAddEquiv.toContinuousLinearEquiv_apply`,
  `PaperLib.ContinuousAddEquiv.toContinuousLinearEquiv_symm_apply`,
  `PaperLib.ContinuousAddEquiv.coe_toContinuousLinearEquiv`,
  `PaperLib.ContinuousAddEquiv.toContinuousLinearEquiv_symm`.
* `PaperLib.ProbabilityTheory.continuous_heyde_local_parallelogram`.
* `PaperLib.ProbabilityTheory.exists_posSemidef_of_local_parallelogram`.

## References

* G. M. Feldman, *On a characterization theorem for locally compact abelian groups*,
  Probability Theory and Related Fields **133** (2005), 345–357,
  doi:10.1007/s00440-005-0429-4.
* W. Bryc, *The Normal Distribution: Characterizations with Applications*, Lecture Notes in
  Statistics **100**, Springer, New York, 1995, doi:10.1007/978-1-4612-2560-7.
* Gennadiy Feldman, *On a characterization of shifts of Haar distributions on compact open
  subgroups of a compact Abelian group*, arXiv:2304.00417 (2023) (source licensed under CC0
  1.0).
-/

public section

open Filter MeasureTheory Metric Set
open scoped Convolution ContDiff Topology

namespace PaperLib.ContinuousAddEquiv

section RealLinear

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F] [T2Space F]

/-- Every topological additive equivalence between real topological vector spaces (with Hausdorff
codomain) is automatically `ℝ`-linear, upgrading `e : E ≃ₜ+ F` to `E ≃L[ℝ] F`. -/
def toContinuousLinearEquiv (e : E ≃ₜ+ F) : E ≃L[ℝ] F :=
  e.toAddEquiv.toRealLinearEquiv e.continuous e.continuous_symm

/-- Explicit definition of `PaperLib.ContinuousAddEquiv.toContinuousLinearEquiv`. -/
theorem toContinuousLinearEquiv_def (e : E ≃ₜ+ F) :
    toContinuousLinearEquiv e = e.toAddEquiv.toRealLinearEquiv e.continuous e.continuous_symm := by
  rfl

/-- Evaluation of `PaperLib.ContinuousAddEquiv.toContinuousLinearEquiv` agrees with `e`. -/
@[simp, grind =]
theorem toContinuousLinearEquiv_apply (e : E ≃ₜ+ F) (x : E) :
    toContinuousLinearEquiv e x = e x := by
  rfl

/-- Inverse evaluation of `PaperLib.ContinuousAddEquiv.toContinuousLinearEquiv` agrees with
`e.symm`. -/
@[simp, grind =]
theorem toContinuousLinearEquiv_symm_apply (e : E ≃ₜ+ F) (y : F) :
    (toContinuousLinearEquiv e).symm y = e.symm y := by
  rfl

/-- Function coercion of `PaperLib.ContinuousAddEquiv.toContinuousLinearEquiv`. -/
@[simp, grind =]
theorem coe_toContinuousLinearEquiv (e : E ≃ₜ+ F) :
    ⇑(toContinuousLinearEquiv e) = ⇑e := by
  rfl

/-- Inverse compatibility for `PaperLib.ContinuousAddEquiv.toContinuousLinearEquiv`. -/
@[simp, grind =]
theorem toContinuousLinearEquiv_symm [T2Space E] (e : E ≃ₜ+ F) :
    toContinuousLinearEquiv e.symm = (toContinuousLinearEquiv e).symm := by
  ext y
  rfl

end RealLinear

end PaperLib.ContinuousAddEquiv

namespace PaperLib.ProbabilityTheory

/-! ### Local Additive Heyde Functional Equation and Quadratic Extension -/

section LocalHeydeQuadratic

private lemma parallelogram_of_third_fderiv_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} {r : ℝ} (hr : 0 < r)
    (hcd : ContDiff ℝ ∞ φ) (hd1_zero : fderiv ℝ φ 0 = 0)
    (hd3 : ∀ u ∈ ball (0 : E) r, fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) u = 0) :
    ∀ x y : E, x + y ∈ ball (0 : E) r → x - y ∈ ball (0 : E) r →
      x ∈ ball (0 : E) r → y ∈ ball (0 : E) r →
      (φ (x + y) - φ 0) + (φ (x - y) - φ 0) = 2 * (φ x - φ 0) + 2 * (φ y - φ 0) := by
  have hconv : Convex ℝ (ball (0 : E) r) := convex_ball 0 r
  have h0 : (0 : E) ∈ ball (0 : E) r := mem_ball_self hr
  let D2 : E → E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ φ)
  have hD2_cd : ContDiff ℝ ∞ D2 := by
    dsimp only [D2]
    exact (hcd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  have hD2_diff : Differentiable ℝ D2 := hD2_cd.differentiable (by simp)
  have hD2_diffOn : DifferentiableOn ℝ D2 (ball (0 : E) r) := hD2_diff.differentiableOn
  have hD2_const : ∀ u ∈ ball (0 : E) r, D2 u = D2 0 := fun u hu ↦
    hconv.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (G := E →L[ℝ] E →L[ℝ] ℝ) hD2_diffOn
      (fun z hz ↦ by
        rw [fderivWithin_of_isOpen isOpen_ball hz]
        exact hd3 z hz) hu h0
  let B : E →L[ℝ] E →L[ℝ] ℝ := D2 0
  let g1 : E → E →L[ℝ] ℝ := fun u ↦ fderiv ℝ φ u - B u
  have hg1_diff : Differentiable ℝ g1 := by
    dsimp only [g1]
    exact ((hcd.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).sub B.differentiable
  have hg1_fderiv : ∀ u ∈ ball (0 : E) r, fderiv ℝ g1 u = 0 := by
    intro u hu
    have hd_phi : HasFDerivAt (fderiv ℝ φ) (D2 u) u :=
      (((hcd.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) u).hasFDerivAt
    have hd_sub : HasFDerivAt g1 (D2 u - B) u := hd_phi.sub B.hasFDerivAt
    rw [hd_sub.fderiv, hD2_const u hu]
    dsimp only [B]
    abel
  have hg1_zero : ∀ u ∈ ball (0 : E) r, fderiv ℝ φ u = B u := by
    intro u hu
    have hc : g1 u = g1 0 :=
      hconv.is_const_of_fderivWithin_eq_zero hg1_diff.differentiableOn
        (fun z hz ↦ by
          rw [fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffWithinAt hz) (hg1_diff z)]
          exact hg1_fderiv z hz) hu h0
    have hg10 : g1 0 = 0 := by simp [g1, hd1_zero]
    rw [hg10] at hc
    exact sub_eq_zero.mp hc
  have hB_symm : ∀ v w : E, B v w = B w v := by
    have hsym : IsSymmSndFDerivAt ℝ φ 0 := hcd.contDiffAt.isSymmSndFDerivAt (by simp)
    exact fun v w ↦ hsym v w
  let q : E → ℝ := fun u ↦ φ 0 + (1 / 2 : ℝ) * B u u
  have hq_deriv : ∀ u : E, HasFDerivAt q (B u) u := by
    intro u
    have hB_bilin := B.hasFDerivAt_of_bilinear (hasFDerivAt_id u) (hasFDerivAt_id u)
    have hB_simp : B.precompR E (id u) (ContinuousLinearMap.id ℝ E) +
        B.precompL E (ContinuousLinearMap.id ℝ E) (id u) = (2 : ℝ) • B u := by
      ext v
      simp only [add_apply, ContinuousLinearMap.precompR_apply,
        ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, id_eq, smul_apply,
        smul_eq_mul]
      rw [hB_symm v u]
      ring
    rw [hB_simp] at hB_bilin
    have hhalf : HasFDerivAt (fun z : E ↦ (1 / 2 : ℝ) * B z z)
        ((1 / 2 : ℝ) • ((2 : ℝ) • B u)) u := hB_bilin.const_mul (1 / 2 : ℝ)
    have hhalf_eq : (1 / 2 : ℝ) • ((2 : ℝ) • B u) = B u := by
      rw [smul_smul]; norm_num
    rw [hhalf_eq] at hhalf
    exact hhalf.const_add (φ 0)
  let g0 : E → ℝ := fun u ↦ φ u - q u
  have hg0_diff : Differentiable ℝ g0 :=
    (hcd.differentiable (by simp)).sub (fun u ↦ (hq_deriv u).differentiableAt)
  have hg0_zero : ∀ u ∈ ball (0 : E) r, φ u = q u := by
    intro u hu
    have hc : g0 u = g0 0 :=
      hconv.is_const_of_fderivWithin_eq_zero hg0_diff.differentiableOn
        (fun z hz ↦ by
          rw [fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffWithinAt hz) (hg0_diff z)]
          have hd : HasFDerivAt g0 (fderiv ℝ φ z - B z) z :=
            (hcd.differentiable (by simp) z).hasFDerivAt.sub (hq_deriv z)
          rw [hd.fderiv, hg1_zero z hz, sub_self]) hu h0
    have hg00 : g0 0 = 0 := by simp [g0, q]
    rw [hg00] at hc
    exact sub_eq_zero.mp hc
  intro x y hxy hxmy hx hy
  rw [hg0_zero (x + y) hxy, hg0_zero (x - y) hxmy, hg0_zero x hx, hg0_zero y hy]
  dsimp only [q]
  simp only [map_add, map_sub, add_apply, sub_apply]
  rw [hB_symm y x]
  ring

private lemma smooth_heyde_third_fderiv_sum_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {B : E ≃L[ℝ] E} (hIB : Function.Bijective (fun x : E ↦ x + B x))
    {φ₁ φ₂ : E → ℝ} (hcd₁ : ContDiff ℝ ∞ φ₁) (hcd₂ : ContDiff ℝ ∞ φ₂)
    {r₁ r₂ : ℝ} (hr₂ : 0 < r₂)
    (hheyde : ∀ u ∈ ball (0 : E) r₁, ∀ v ∈ ball (0 : E) r₂,
      φ₁ (u + v) + φ₂ (u + B v) = φ₁ (u - v) + φ₂ (u - B v)) :
    ∀ u ∈ ball (0 : E) r₁, fderiv ℝ (fderiv ℝ (fderiv ℝ (φ₁ + φ₂))) u = 0 := by
  have hd1 : ∀ u ∈ ball (0 : E) r₁, ∀ h : E,
      fderiv ℝ φ₁ u h = -fderiv ℝ φ₂ u (B h) := by
    intro u hu h
    by_cases hh : h = 0
    · subst hh
      simp
    · let g : ℝ → ℝ := fun t ↦
        φ₁ (u + t • h) + φ₂ (u + t • B h) - φ₁ (u + t • (-h)) - φ₂ (u + t • (-B h))
      have hg_ev : g =ᶠ[𝓝 0] (fun _ ↦ 0) := by
        have hpos : 0 < r₂ / ‖h‖ := div_pos hr₂ (norm_pos_iff.mpr hh)
        filter_upwards [ball_mem_nhds (0 : ℝ) hpos] with t ht
        rw [mem_ball, Real.dist_eq, sub_zero] at ht
        have hvh : t • h ∈ ball (0 : E) r₂ := by
          rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
          exact (lt_div_iff₀ (norm_pos_iff.mpr hh)).mp ht
        have hBsmul : t • B h = B (t • h) := (B.map_smul t h).symm
        dsimp only [g]
        rw [smul_neg, smul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg, hBsmul]
        linarith [hheyde u hu (t • h) hvh]
      have hray_d1 : ∀ (ψ : E → ℝ), ContDiff ℝ ∞ ψ → ∀ (w : E),
          HasDerivAt (fun t : ℝ ↦ ψ (u + t • w)) (fderiv ℝ ψ u w) 0 := by
        intro ψ hcd w
        have hline : HasDerivAt (fun t : ℝ ↦ u + t • w) w 0 := by
          have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add u
          simpa only [id_eq, one_smul] using h1
        have hf : HasFDerivAt ψ (fderiv ℝ ψ u) (u + (0 : ℝ) • w) := by
          simpa using (hcd.differentiable (by simp) u).hasFDerivAt
        exact hf.comp_hasDerivAt 0 hline
      have hd_g : HasDerivAt g
          (fderiv ℝ φ₁ u h + fderiv ℝ φ₂ u (B h) -
            fderiv ℝ φ₁ u (-h) - fderiv ℝ φ₂ u (-B h)) 0 :=
        (((hray_d1 φ₁ hcd₁ h).add (hray_d1 φ₂ hcd₂ (B h))).sub
          (hray_d1 φ₁ hcd₁ (-h))).sub (hray_d1 φ₂ hcd₂ (-B h))
      have hd_zero : HasDerivAt g 0 0 :=
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hg_ev
      have heq := hd_g.unique hd_zero
      simp only [map_neg] at heq
      linarith
  let D3₁ : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ (fderiv ℝ φ₁))
  let D3₂ : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ (fderiv ℝ φ₂))
  have hD2_rel : ∀ u ∈ ball (0 : E) r₁, ∀ k h : E,
      fderiv ℝ (fderiv ℝ φ₁) u k h = -fderiv ℝ (fderiv ℝ φ₂) u k (B h) := by
    intro u hu k h
    let clm_eval (w : E) : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
    have hev : (fun z : E ↦ fderiv ℝ φ₁ z h) =ᶠ[𝓝 u] (fun z : E ↦ -fderiv ℝ φ₂ z (B h)) := by
      filter_upwards [isOpen_ball.mem_nhds hu] with z hz using hd1 z hz h
    have hdf₁ : HasFDerivAt (fun z : E ↦ fderiv ℝ φ₁ z h)
        ((clm_eval h).comp (fderiv ℝ (fderiv ℝ φ₁) u)) u :=
      (clm_eval h).hasFDerivAt.comp u
        (((hcd₁.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) u).hasFDerivAt
    have hdf₂ : HasFDerivAt (fun z : E ↦ -fderiv ℝ φ₂ z (B h))
        (-((clm_eval (B h)).comp (fderiv ℝ (fderiv ℝ φ₂) u))) u :=
      ((clm_eval (B h)).hasFDerivAt.comp u
        (((hcd₂.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) u).hasFDerivAt).neg
    have heq := DFunLike.congr_fun ((hdf₁.congr_of_eventuallyEq hev.symm).unique hdf₂) k
    simpa [clm_eval] using heq
  have hD3_rel : ∀ u ∈ ball (0 : E) r₁, ∀ x y z : E,
      D3₁ u x y z = -D3₂ u x y (B z) := by
    intro u hu x y z
    let eval2 : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ z).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) y)
    let eval2B : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (B z)).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) y)
    have hev : (fun w : E ↦ fderiv ℝ (fderiv ℝ φ₁) w y z) =ᶠ[𝓝 u]
        (fun w : E ↦ -fderiv ℝ (fderiv ℝ φ₂) w y (B z)) := by
      filter_upwards [isOpen_ball.mem_nhds hu] with w hw using hD2_rel w hw y z
    have hcd_d2₁ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ φ₁)) :=
      (hcd₁.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
    have hcd_d2₂ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ φ₂)) :=
      (hcd₂.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
    have hdf₁ : HasFDerivAt (fun w : E ↦ eval2 (fderiv ℝ (fderiv ℝ φ₁) w))
        (eval2.comp (D3₁ u)) u :=
      (ContinuousLinearMap.hasFDerivAt (E := E →L[ℝ] E →L[ℝ] ℝ) (F := ℝ) eval2).comp u
        (hcd_d2₁.differentiable (by simp) u).hasFDerivAt
    have hdf₂ : HasFDerivAt (fun w : E ↦ -eval2B (fderiv ℝ (fderiv ℝ φ₂) w))
        (-(eval2B.comp (D3₂ u))) u :=
      ((ContinuousLinearMap.hasFDerivAt (E := E →L[ℝ] E →L[ℝ] ℝ) (F := ℝ) eval2B).comp u
        (hcd_d2₂.differentiable (by simp) u).hasFDerivAt).neg
    have heq := DFunLike.congr_fun ((hdf₁.congr_of_eventuallyEq hev.symm).unique hdf₂) x
    simpa [eval2, eval2B, D3₁, D3₂] using heq
  have hsym₂_12 : ∀ u : E, ∀ x y z : E, D3₂ u x y z = D3₂ u y x z := by
    intro u x y z
    have hs : IsSymmSndFDerivAt ℝ (fderiv ℝ φ₂) u :=
      (hcd₂.fderiv_right (m := ∞) (by simp)).contDiffAt.isSymmSndFDerivAt (by simp)
    exact DFunLike.congr_fun (hs x y) z
  have hsym₁_23 : ∀ u : E, ∀ x y z : E, D3₁ u x y z = D3₁ u x z y := by
    intro u x y z
    let evalYZ : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ z).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) y)
    let evalZY : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ y).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) z)
    have hcd_d2₁ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ φ₁)) :=
      (hcd₁.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
    have heq_fn : (fun w : E ↦ evalYZ (fderiv ℝ (fderiv ℝ φ₁) w)) =
        (fun w : E ↦ evalZY (fderiv ℝ (fderiv ℝ φ₁) w)) :=
      funext fun w ↦ (hcd₁.contDiffAt.isSymmSndFDerivAt (by simp)) y z
    have hdf_yz : HasFDerivAt (fun w : E ↦ evalYZ (fderiv ℝ (fderiv ℝ φ₁) w))
        (evalYZ.comp (D3₁ u)) u :=
      (ContinuousLinearMap.hasFDerivAt (E := E →L[ℝ] E →L[ℝ] ℝ) (F := ℝ) evalYZ).comp u
        (hcd_d2₁.differentiable (by simp) u).hasFDerivAt
    have hdf_zy : HasFDerivAt (fun w : E ↦ evalZY (fderiv ℝ (fderiv ℝ φ₁) w))
        (evalZY.comp (D3₁ u)) u :=
      (ContinuousLinearMap.hasFDerivAt (E := E →L[ℝ] E →L[ℝ] ℝ) (F := ℝ) evalZY).comp u
        (hcd_d2₁.differentiable (by simp) u).hasFDerivAt
    rw [heq_fn] at hdf_yz
    simpa [evalYZ, evalZY] using DFunLike.congr_fun (hdf_yz.unique hdf_zy) x
  have hsym₂_23 : ∀ u : E, ∀ x y z : E, D3₂ u x y z = D3₂ u x z y := by
    intro u x y z
    let evalYZ : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ z).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) y)
    let evalZY : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ y).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) z)
    have hcd_d2₂ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ φ₂)) :=
      (hcd₂.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
    have heq_fn : (fun w : E ↦ evalYZ (fderiv ℝ (fderiv ℝ φ₂) w)) =
        (fun w : E ↦ evalZY (fderiv ℝ (fderiv ℝ φ₂) w)) :=
      funext fun w ↦ (hcd₂.contDiffAt.isSymmSndFDerivAt (by simp)) y z
    have hdf_yz : HasFDerivAt (fun w : E ↦ evalYZ (fderiv ℝ (fderiv ℝ φ₂) w))
        (evalYZ.comp (D3₂ u)) u :=
      (ContinuousLinearMap.hasFDerivAt (E := E →L[ℝ] E →L[ℝ] ℝ) (F := ℝ) evalYZ).comp u
        (hcd_d2₂.differentiable (by simp) u).hasFDerivAt
    have hdf_zy : HasFDerivAt (fun w : E ↦ evalZY (fderiv ℝ (fderiv ℝ φ₂) w))
        (evalZY.comp (D3₂ u)) u :=
      (ContinuousLinearMap.hasFDerivAt (E := E →L[ℝ] E →L[ℝ] ℝ) (F := ℝ) evalZY).comp u
        (hcd_d2₂.differentiable (by simp) u).hasFDerivAt
    rw [heq_fn] at hdf_yz
    simpa [evalYZ, evalZY] using DFunLike.congr_fun (hdf_yz.unique hdf_zy) x
  have hB_swap23 : ∀ u ∈ ball (0 : E) r₁, ∀ x y z : E,
      D3₂ u x (B y) z = D3₂ u x y (B z) := by
    intro u hu x y z
    rw [hsym₂_23 u x (B y) z, ← neg_inj, ← hD3_rel u hu x z y, hsym₁_23 u x z y,
      hD3_rel u hu x y z]
  have hB_swap13 : ∀ u ∈ ball (0 : E) r₁, ∀ x y z : E,
      D3₂ u (B x) y z = D3₂ u x y (B z) := by
    intro u hu x y z
    rw [hsym₂_12 u (B x) y z, hB_swap23 u hu y x z, hsym₂_12 u y x (B z)]
  have hd3_v : ∀ u ∈ ball (0 : E) r₁, ∀ h : E,
      D3₁ u h h h + D3₂ u (B h) (B h) (B h) = 0 := by
    intro u hu h
    by_cases hh : h = 0
    · subst hh
      simp
    · let r : ℝ → ℝ := fun t ↦
        φ₁ (u + t • h) + φ₂ (u + t • B h) - φ₁ (u + t • (-h)) - φ₂ (u + t • (-B h))
      have hr_ev : r =ᶠ[𝓝 0] (fun _ ↦ 0) := by
        have hpos : 0 < r₂ / ‖h‖ := div_pos hr₂ (norm_pos_iff.mpr hh)
        filter_upwards [ball_mem_nhds (0 : ℝ) hpos] with t ht
        rw [mem_ball, Real.dist_eq, sub_zero] at ht
        have hvh : t • h ∈ ball (0 : E) r₂ := by
          rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
          exact (lt_div_iff₀ (norm_pos_iff.mpr hh)).mp ht
        have hBsmul : t • B h = B (t • h) := (B.map_smul t h).symm
        dsimp only [r]
        rw [smul_neg, smul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg, hBsmul]
        linarith [hheyde u hu (t • h) hvh]
      have hderiv_ray : ∀ (ψ : E → ℝ), ContDiff ℝ ∞ ψ → ∀ (w : E) (s : ℝ),
          HasDerivAt (fun t : ℝ ↦ ψ (u + t • w)) (fderiv ℝ ψ (u + s • w) w) s ∧
          HasDerivAt (fun t : ℝ ↦ fderiv ℝ ψ (u + t • w) w)
            (fderiv ℝ (fderiv ℝ ψ) (u + s • w) w w) s ∧
          HasDerivAt (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ ψ) (u + t • w) w w)
            (fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) (u + s • w) w w w) s := by
        intro ψ hcd w s
        have hline : HasDerivAt (fun t : ℝ ↦ u + t • w) w s := by
          have h1 := ((hasDerivAt_id s).smul_const w).const_add u
          simpa only [id_eq, one_smul] using h1
        have h1 : HasDerivAt (fun t : ℝ ↦ ψ (u + t • w)) (fderiv ℝ ψ (u + s • w) w) s :=
          ((hcd.differentiable (by simp) (u + s • w)).hasFDerivAt.comp_hasDerivAt s hline)
        let ev1 : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
        have h2 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ ψ (u + t • w) w)
            (fderiv ℝ (fderiv ℝ ψ) (u + s • w) w w) s := by
          have hf2 := ((hcd.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
            (u + s • w)).hasFDerivAt
          exact (ev1.hasFDerivAt.comp (u + s • w) hf2).comp_hasDerivAt s hline
        let ev2 : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
          (ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) w)
        have h3 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ ψ) (u + t • w) w w)
            (fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) (u + s • w) w w w) s := by
          have hf3 := (((hcd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞)
            (by simp)).differentiable (by simp) (u + s • w)).hasFDerivAt
          exact (ev2.hasFDerivAt.comp (u + s • w) hf3).comp_hasDerivAt s hline
        exact ⟨h1, h2, h3⟩
      let r0 : ℝ → ℝ := r
      let r1 : ℝ → ℝ := fun s ↦
        fderiv ℝ φ₁ (u + s • h) h + fderiv ℝ φ₂ (u + s • B h) (B h) -
          fderiv ℝ φ₁ (u + s • (-h)) (-h) - fderiv ℝ φ₂ (u + s • (-B h)) (-B h)
      let r2 : ℝ → ℝ := fun s ↦
        fderiv ℝ (fderiv ℝ φ₁) (u + s • h) h h +
          fderiv ℝ (fderiv ℝ φ₂) (u + s • B h) (B h) (B h) -
          fderiv ℝ (fderiv ℝ φ₁) (u + s • (-h)) (-h) (-h) -
          fderiv ℝ (fderiv ℝ φ₂) (u + s • (-B h)) (-B h) (-B h)
      have hdr0 : deriv r0 = r1 := funext fun s ↦
        ((((hderiv_ray φ₁ hcd₁ h s).1.add (hderiv_ray φ₂ hcd₂ (B h) s).1).sub
          (hderiv_ray φ₁ hcd₁ (-h) s).1).sub (hderiv_ray φ₂ hcd₂ (-B h) s).1).deriv
      have hdr1 : deriv r1 = r2 := funext fun s ↦
        ((((hderiv_ray φ₁ hcd₁ h s).2.1.add (hderiv_ray φ₂ hcd₂ (B h) s).2.1).sub
          (hderiv_ray φ₁ hcd₁ (-h) s).2.1).sub (hderiv_ray φ₂ hcd₂ (-B h) s).2.1).deriv
      have hdr2 : deriv r2 0 =
          D3₁ u h h h + D3₂ u (B h) (B h) (B h) -
            D3₁ u (-h) (-h) (-h) - D3₂ u (-B h) (-B h) (-B h) := by
        have h0 : HasDerivAt r2
            (fderiv ℝ (fderiv ℝ (fderiv ℝ φ₁)) (u + (0 : ℝ) • h) h h h +
              fderiv ℝ (fderiv ℝ (fderiv ℝ φ₂)) (u + (0 : ℝ) • B h) (B h) (B h) (B h) -
              fderiv ℝ (fderiv ℝ (fderiv ℝ φ₁)) (u + (0 : ℝ) • (-h)) (-h) (-h) (-h) -
              fderiv ℝ (fderiv ℝ (fderiv ℝ φ₂)) (u + (0 : ℝ) • (-B h)) (-B h) (-B h) (-B h)) 0 :=
          ((((hderiv_ray φ₁ hcd₁ h 0).2.2.add (hderiv_ray φ₂ hcd₂ (B h) 0).2.2).sub
            (hderiv_ray φ₁ hcd₁ (-h) 0).2.2).sub (hderiv_ray φ₂ hcd₂ (-B h) 0).2.2)
        rw [h0.deriv]
        simp only [zero_smul, add_zero, D3₁, D3₂]
      have hr_it3 : iteratedDeriv 3 r0 0 = 0 := by
        have h0 := (hr_ev.iteratedDeriv 3).eq_of_nhds
        simpa [r0] using h0
      rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ', hdr0,
        show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', hdr1, iteratedDeriv_one, hdr2] at hr_it3
      simp only [map_neg, neg_apply] at hr_it3
      linarith
  have hpolar_cube : ∀ (T : E → E → E → ℝ),
      (∀ a₁ a₂ b c : E, T (a₁ + a₂) b c = T a₁ b c + T a₂ b c) →
      (∀ a b₁ b₂ c : E, T a (b₁ + b₂) c = T a b₁ c + T a b₂ c) →
      (∀ a b c₁ c₂ : E, T a b (c₁ + c₂) = T a b c₁ + T a b c₂) →
      (∀ a₁ a₂ b c : E, T (a₁ - a₂) b c = T a₁ b c - T a₂ b c) →
      (∀ a b₁ b₂ c : E, T a (b₁ - b₂) c = T a b₁ c - T a b₂ c) →
      (∀ a b c₁ c₂ : E, T a b (c₁ - c₂) = T a b c₁ - T a b c₂) →
      (∀ a b c : E, T a b c = T b a c) →
      (∀ a b c : E, T a b c = T a c b) →
      (∀ h : E, T h h h = 0) →
      ∀ x y z : E, T x y z = 0 := by
    intro T ha1 ha2 ha3 hs1 hs2 hs3 hsym12 hsym23 hcube x y z
    have hsym13 : ∀ a b c : E, T a b c = T c b a := fun a b c ↦ by
      rw [hsym12 a b c, hsym23 b a c, hsym12 b c a]
    have hexpand : ∀ a b c : E,
        T (a + b + c) (a + b + c) (a + b + c) -
        T (a + b - c) (a + b - c) (a + b - c) -
        T (a - b + c) (a - b + c) (a - b + c) +
        T (a - b - c) (a - b - c) (a - b - c) = 24 * T a b c := by
      intro a b c
      simp only [ha1, ha2, ha3, hs1, hs2, hs3]
      have hba : T b a c = T a b c := hsym12 b a c
      have hca : T c a b = T a b c := by rw [hsym12 c a b, hsym23 a c b]
      have hcb : T c b a = T a b c := (hsym13 a b c).symm
      have hacb : T a c b = T a b c := (hsym23 a b c).symm
      have hbac : T b c a = T a b c := by rw [hsym23 b c a, hsym12 b a c]
      have haac : T a a c = T c a a := hsym13 a a c
      have haca : T a c a = T c a a := by rw [hsym12 a c a, hsym23 c a a]
      have hbbc : T b b c = T c b b := hsym13 b b c
      have hbcb : T b c b = T c b b := by rw [hsym12 b c b, hsym23 c b b]
      have hcca : T c c a = T a c c := hsym13 c c a
      have hcac : T c a c = T a c c := by rw [hsym12 c a c, hsym23 a c c]
      have hccb : T c c b = T b c c := hsym13 c c b
      have hcbc : T c b c = T b c c := by rw [hsym12 c b c, hsym23 b c c]
      have haab : T a a b = T b a a := hsym13 a a b
      have haba : T a b a = T b a a := by rw [hsym12 a b a, hsym23 b a a]
      have hbba : T b b a = T a b b := hsym13 b b a
      have hbab : T b a b = T a b b := by rw [hsym12 b a b, hsym23 a b b]
      rw [hba, hca, hcb, hacb, hbac, haac, haca, hbbc, hbcb, hcca, hcac, hccb, hcbc,
        haab, haba, hbba, hbab]
      ring
    have h0 := hexpand x y z
    rw [hcube, hcube, hcube, hcube] at h0
    linarith
  intro u hu
  let T : E → E → E → ℝ := fun x y z ↦ D3₂ u x y (B (B (B z)) - B z)
  have hT_sym12 : ∀ a b c : E, T a b c = T b a c := fun a b c ↦ hsym₂_12 u a b _
  have hT_sym23 : ∀ a b c : E, T a b c = T a c b := by
    intro a b c
    dsimp only [T]
    simp only [map_sub]
    have h1 : D3₂ u a b (B (B (B c))) = D3₂ u a c (B (B (B b))) := by
      calc D3₂ u a b (B (B (B c)))
          = D3₂ u a (B b) (B (B c)) := (hB_swap23 u hu a b (B (B c))).symm
        _ = D3₂ u a (B (B b)) (B c) := (hB_swap23 u hu a (B b) (B c)).symm
        _ = D3₂ u a (B (B (B b))) c := (hB_swap23 u hu a (B (B b)) c).symm
        _ = D3₂ u a c (B (B (B b))) := hsym₂_23 u a (B (B (B b))) c
    have h2 : D3₂ u a b (B c) = D3₂ u a c (B b) := by
      calc D3₂ u a b (B c)
          = D3₂ u a (B b) c := (hB_swap23 u hu a b c).symm
        _ = D3₂ u a c (B b) := hsym₂_23 u a (B b) c
    rw [h1, h2]
  have hT_cube : ∀ h : E, T h h h = 0 := by
    intro h
    dsimp only [T]
    rw [map_sub]
    have hB3 : D3₂ u h h (B (B (B h))) = D3₂ u (B h) (B h) (B h) := by
      rw [← hB_swap13 u hu h h (B (B h)), ← hB_swap23 u hu (B h) h (B h)]
    have hB1 : -D3₂ u h h (B h) = D3₁ u h h h := (hD3_rel u hu h h h).symm
    linarith [hd3_v u hu h]
  have hT_zero : ∀ x y z : E, D3₂ u x y (B (B (B z)) - B z) = 0 :=
    hpolar_cube T
      (fun a₁ a₂ b c ↦ by dsimp only [T]; simp only [map_add, add_apply, map_sub]; ring)
      (fun a b₁ b₂ c ↦ by dsimp only [T]; simp only [map_add, add_apply, map_sub]; ring)
      (fun a b c₁ c₂ ↦ by dsimp only [T]; simp only [map_add, map_sub]; ring)
      (fun a₁ a₂ b c ↦ by dsimp only [T]; simp only [map_sub, sub_apply]; ring)
      (fun a b₁ b₂ c ↦ by dsimp only [T]; simp only [map_sub, sub_apply]; ring)
      (fun a b c₁ c₂ ↦ by dsimp only [T]; simp only [map_sub]; ring)
      hT_sym12 hT_sym23 hT_cube
  have hD3_B_eq : ∀ x y z : E, D3₂ u x y (B z) = D3₂ u x y z := by
    intro x y z
    obtain ⟨w₀, hw₀⟩ := hIB.surjective z
    dsimp only at hw₀
    let w : E := B.symm w₀
    have hBw : B w = w₀ := B.apply_symm_apply w₀
    have hfactor : B (B (B w)) - B w = B z - z := by
      calc B (B (B w)) - B w
          = B (B w₀) - w₀ := by rw [hBw]
        _ = B (w₀ + B w₀) - (w₀ + B w₀) := by
            rw [map_add]
            abel
        _ = B z - z := by rw [hw₀]
    have hz0 := hT_zero x y w
    rw [hfactor, map_sub] at hz0
    linarith
  have hd3_sum_apply : ∀ x y z : E,
      fderiv ℝ (fderiv ℝ (fderiv ℝ (φ₁ + φ₂))) u x y z = 0 := by
    intro x y z
    have hcd_d2₁ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ φ₁)) :=
      (hcd₁.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
    have hcd_d2₂ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ φ₂)) :=
      (hcd₂.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
    have hf1_eq : fderiv ℝ (φ₁ + φ₂) = fderiv ℝ φ₁ + fderiv ℝ φ₂ := by
      ext w v
      have h := fderiv_add (hcd₁.differentiable (by simp) w) (hcd₂.differentiable (by simp) w)
      exact DFunLike.congr_fun h v
    have hf2_eq : fderiv ℝ (fderiv ℝ (φ₁ + φ₂)) =
        fun w ↦ fderiv ℝ (fderiv ℝ φ₁) w + fderiv ℝ (fderiv ℝ φ₂) w := by
      rw [hf1_eq]
      ext w v₁ v₂
      have h := fderiv_add
        ((hcd₁.fderiv_right (m := ∞) (by simp)).differentiable (by simp) w)
        ((hcd₂.fderiv_right (m := ∞) (by simp)).differentiable (by simp) w)
      exact DFunLike.congr_fun (DFunLike.congr_fun h v₁) v₂
    have hf3_eq := fderiv_add (hcd_d2₁.differentiable (by simp) u)
      (hcd_d2₂.differentiable (by simp) u)
    rw [hf2_eq, show (fun w ↦ fderiv ℝ (fderiv ℝ φ₁) w + fderiv ℝ (fderiv ℝ φ₂) w) =
        fderiv ℝ (fderiv ℝ φ₁) + fderiv ℝ (fderiv ℝ φ₂) from rfl,
      hf3_eq, add_apply, add_apply, add_apply]
    change D3₁ u x y z + D3₂ u x y z = 0
    rw [hD3_rel u hu x y z, hD3_B_eq x y z]
    ring
  ext x y z
  exact hd3_sum_apply x y z

private lemma bump_mollify_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (b : ContDiffBump (0 : E)) {F : E → ℝ} (hFc : Continuous F) (z : E) :
    Integrable (fun t : E ↦ b.normed Measure.addHaar t * F (z - t)) Measure.addHaar :=
  (b.continuous_normed.mul
    (hFc.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    b.hasCompactSupport_normed.mul_right

private lemma fderiv_zero_of_even {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : E → ℝ} (hcd : ContDiff ℝ ∞ ψ) (heven : ∀ x : E, ψ (-x) = ψ x) :
    fderiv ℝ ψ 0 = 0 := by
  ext h
  have hd_pos : HasFDerivAt ψ (fderiv ℝ ψ 0) 0 := (hcd.differentiable (by simp) 0).hasFDerivAt
  have h1 : HasFDerivAt ψ (fderiv ℝ ψ (-0)) (-0) := by simpa only [neg_zero] using hd_pos
  have hd_neg : HasFDerivAt (ψ ∘ Neg.neg)
      ((fderiv ℝ ψ (-0)).comp (-ContinuousLinearMap.id ℝ E)) 0 :=
    h1.comp (0 : E) (hasFDerivAt_id (0 : E)).neg
  have heq_fn : ψ ∘ Neg.neg = ψ := funext heven
  rw [heq_fn] at hd_neg
  have h0 := DFunLike.congr_fun (hd_pos.unique hd_neg) h
  simp only [neg_zero, ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id,
    neg_apply, zero_apply] at h0 ⊢
  linarith

/-- **Local parallelogram law for continuous additive Heyde solutions**:
if `B : E ≃L[ℝ] E` is a linear topological automorphism of a finite-dimensional real normed space
with `x ↦ x + B x` bijective, and `g₁, g₂ : E → ℝ` are even functions continuous on `ball 0 r`
(`r > 0`) with `g₁ 0 = g₂ 0 = 0` satisfying the local Heyde additive equation
`g₁ (u + v) + g₂ (u + B v) = g₁ (u - v) + g₂ (u - B v)` whenever all four arguments lie in
`ball 0 r`, then there exists `r₀ ∈ (0, r]` such that `g₁ + g₂` satisfies the parallelogram
identity on `ball 0 r₀`. -/
theorem continuous_heyde_local_parallelogram {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {B : E ≃L[ℝ] E} (hIB : Function.Bijective (fun x : E ↦ x + B x))
    {g₁ g₂ : E → ℝ} {r : ℝ} (hr : 0 < r)
    (hcont₁ : ContinuousOn g₁ (ball (0 : E) r))
    (hcont₂ : ContinuousOn g₂ (ball (0 : E) r))
    (hg₁0 : g₁ 0 = 0) (hg₂0 : g₂ 0 = 0)
    (heven₁ : ∀ x ∈ ball (0 : E) r, g₁ (-x) = g₁ x)
    (heven₂ : ∀ x ∈ ball (0 : E) r, g₂ (-x) = g₂ x)
    (hheyde : ∀ u v : E, u + v ∈ ball (0 : E) r → u - v ∈ ball (0 : E) r →
      u + B v ∈ ball (0 : E) r → u - B v ∈ ball (0 : E) r →
      g₁ (u + v) + g₂ (u + B v) = g₁ (u - v) + g₂ (u - B v)) :
    ∃ r₀ > 0, r₀ ≤ r ∧ ∀ x y : E,
      x + y ∈ ball (0 : E) r₀ → x - y ∈ ball (0 : E) r₀ →
      x ∈ ball (0 : E) r₀ → y ∈ ball (0 : E) r₀ →
      (g₁ + g₂) (x + y) + (g₁ + g₂) (x - y) = 2 * (g₁ + g₂) x + 2 * (g₁ + g₂) y := by
  let cutoff : ContDiffBump (0 : E) :=
    ⟨r / 3, 2 * r / 3, by positivity, by linarith⟩
  have hcut_supp : tsupport (cutoff : E → ℝ) ⊆ ball (0 : E) r := by
    rw [cutoff.tsupport_eq]
    intro x hx
    rw [mem_closedBall, dist_zero_right] at hx
    rw [mem_ball, dist_zero_right]
    dsimp only [cutoff] at hx
    linarith
  let F₁ : E → ℝ := fun x ↦ cutoff x * g₁ x
  let F₂ : E → ℝ := fun x ↦ cutoff x * g₂ x
  have hF₁_cont : Continuous F₁ := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    by_cases hx : x ∈ ball (0 : E) r
    · exact cutoff.continuous.continuousAt.mul (hcont₁.continuousAt (isOpen_ball.mem_nhds hx))
    · have hzero : F₁ =ᶠ[𝓝 x] 0 := by
        filter_upwards [isClosed_tsupport cutoff |>.isOpen_compl.mem_nhds
          (fun hm ↦ hx (hcut_supp hm))] with y hy
        simp [F₁, image_eq_zero_of_notMem_tsupport hy]
      exact (continuousAt_const : ContinuousAt (fun _ : E ↦ (0 : ℝ)) x).congr hzero.symm
  have hF₂_cont : Continuous F₂ := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    by_cases hx : x ∈ ball (0 : E) r
    · exact cutoff.continuous.continuousAt.mul (hcont₂.continuousAt (isOpen_ball.mem_nhds hx))
    · have hzero : F₂ =ᶠ[𝓝 x] 0 := by
        filter_upwards [isClosed_tsupport cutoff |>.isOpen_compl.mem_nhds
          (fun hm ↦ hx (hcut_supp hm))] with y hy
        simp [F₂, image_eq_zero_of_notMem_tsupport hy]
      exact (continuousAt_const : ContinuousAt (fun _ : E ↦ (0 : ℝ)) x).congr hzero.symm
  have hF₁_eq : ∀ x ∈ ball (0 : E) (r / 3), F₁ x = g₁ x := by
    intro x hx
    have h1 : cutoff x = 1 := cutoff.one_of_mem_closedBall (ball_subset_closedBall hx)
    simp [F₁, h1]
  have hF₂_eq : ∀ x ∈ ball (0 : E) (r / 3), F₂ x = g₂ x := by
    intro x hx
    have h1 : cutoff x = 1 := cutoff.one_of_mem_closedBall (ball_subset_closedBall hx)
    simp [F₂, h1]
  have hF₁_even : ∀ x : E, F₁ (-x) = F₁ x := by
    intro x
    by_cases hx : x ∈ ball (0 : E) r
    · simp [F₁, cutoff.neg x, heven₁ x hx]
    · have hnot : x ∉ tsupport (cutoff : E → ℝ) := fun hm ↦ hx (hcut_supp hm)
      have hcz : cutoff x = 0 := image_eq_zero_of_notMem_tsupport hnot
      simp [F₁, cutoff.neg x, hcz]
  have hF₂_even : ∀ x : E, F₂ (-x) = F₂ x := by
    intro x
    by_cases hx : x ∈ ball (0 : E) r
    · simp [F₂, cutoff.neg x, heven₂ x hx]
    · have hnot : x ∉ tsupport (cutoff : E → ℝ) := fun hm ↦ hx (hcut_supp hm)
      have hcz : cutoff x = 0 := image_eq_zero_of_notMem_tsupport hnot
      simp [F₂, cutoff.neg x, hcz]
  let r₀ : ℝ := r / 12
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; positivity
  let r₂ : ℝ := (r / 12) / (‖(B : E →L[ℝ] E)‖ + 1)
  have hr₂_pos : 0 < r₂ := div_pos (by positivity) (by positivity)
  let bump : ℕ → ContDiffBump (0 : E) := fun n ↦
    ⟨(r / 24) / ((n : ℝ) + 1), (r / 12) / ((n : ℝ) + 1),
      div_pos (by positivity) (by positivity),
      div_lt_div_of_pos_right (by linarith) (by positivity)⟩
  have hbump_rOut_le : ∀ n : ℕ, (bump n).rOut ≤ r / 12 := fun n ↦
    div_le_self (by positivity) (by linarith)
  have hbump_tendsto : Tendsto (fun n : ℕ ↦ (bump n).rOut) atTop (𝓝 0) := by
    have h1 := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (r / 12)
    simpa [bump, div_eq_mul_inv, mul_comm (r / 12)] using h1
  let φ₁ : ℕ → E → ℝ := fun n ↦
    (bump n).normed Measure.addHaar ⋆[ContinuousLinearMap.lsmul ℝ ℝ, Measure.addHaar] F₁
  let φ₂ : ℕ → E → ℝ := fun n ↦
    (bump n).normed Measure.addHaar ⋆[ContinuousLinearMap.lsmul ℝ ℝ, Measure.addHaar] F₂
  have hφ_apply : ∀ (F : E → ℝ) (n : ℕ) (z : E),
      ((bump n).normed Measure.addHaar ⋆[ContinuousLinearMap.lsmul ℝ ℝ, Measure.addHaar] F) z =
        ∫ t, (bump n).normed Measure.addHaar t * F (z - t) ∂Measure.addHaar := by
    intro F n z
    simp [convolution_def]
  have hφ₁_cd : ∀ n : ℕ, ContDiff ℝ ∞ (φ₁ n) := fun n ↦
    (bump n).hasCompactSupport_normed.contDiff_convolution_left _
      (bump n).contDiff_normed hF₁_cont.locallyIntegrable
  have hφ₂_cd : ∀ n : ℕ, ContDiff ℝ ∞ (φ₂ n) := fun n ↦
    (bump n).hasCompactSupport_normed.contDiff_convolution_left _
      (bump n).contDiff_normed hF₂_cont.locallyIntegrable
  have hφ_even : ∀ (F : E → ℝ) (_ : ∀ x, F (-x) = F x) (n : ℕ) (x : E),
      ((bump n).normed Measure.addHaar ⋆[ContinuousLinearMap.lsmul ℝ ℝ, Measure.addHaar] F)
          (-x) =
        ((bump n).normed Measure.addHaar ⋆[ContinuousLinearMap.lsmul ℝ ℝ, Measure.addHaar] F)
          x := by
    intro F hF_even n x
    rw [hφ_apply, hφ_apply,
      ← integral_neg_eq_self
        (fun t : E ↦ (bump n).normed Measure.addHaar t * F (-x - t)) Measure.addHaar]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    have hsub : -x - -t = -(x - t) := by abel
    rw [(bump n).normed_neg t, hsub, hF_even (x - t)]
  have hsum_even_d1 : ∀ n : ℕ, fderiv ℝ (φ₁ n + φ₂ n) 0 = 0 := fun n ↦
    fderiv_zero_of_even ((hφ₁_cd n).add (hφ₂_cd n)) fun x ↦ by
      dsimp only [Pi.add_apply, φ₁, φ₂]
      rw [hφ_even F₁ hF₁_even n x, hφ_even F₂ hF₂_even n x]
  have hφ_heyde : ∀ n : ℕ, ∀ u ∈ ball (0 : E) r₀, ∀ v ∈ ball (0 : E) r₂,
      φ₁ n (u + v) + φ₂ n (u + B v) = φ₁ n (u - v) + φ₂ n (u - B v) := by
    intro n u hu v hv
    rw [mem_ball, dist_zero_right] at hu hv
    have hBv_norm : ‖B v‖ < r / 12 := by
      calc ‖B v‖ = ‖(B : E →L[ℝ] E) v‖ := rfl
        _ ≤ ‖(B : E →L[ℝ] E)‖ * ‖v‖ := (B : E →L[ℝ] E).le_opNorm v
        _ ≤ (‖(B : E →L[ℝ] E)‖ + 1) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v)
        _ < (‖(B : E →L[ℝ] E)‖ + 1) * r₂ :=
            mul_lt_mul_of_pos_left hv (by positivity)
        _ = r / 12 := mul_div_cancel₀ _ (by positivity)
    have hv_norm : ‖v‖ < r / 12 := by
      calc ‖v‖ = 1 * ‖v‖ := (one_mul _).symm
        _ ≤ (‖(B : E →L[ℝ] E)‖ + 1) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (B : E →L[ℝ] E)]) (norm_nonneg v)
        _ < (‖(B : E →L[ℝ] E)‖ + 1) * r₂ := mul_lt_mul_of_pos_left hv (by positivity)
        _ = r / 12 := mul_div_cancel₀ _ (by positivity)
    dsimp only [φ₁, φ₂]
    rw [hφ_apply, hφ_apply, hφ_apply, hφ_apply,
      ← integral_add (bump_mollify_integrable (bump n) hF₁_cont (u + v))
        (bump_mollify_integrable (bump n) hF₂_cont (u + B v)),
      ← integral_add (bump_mollify_integrable (bump n) hF₁_cont (u - v))
        (bump_mollify_integrable (bump n) hF₂_cont (u - B v))]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    by_cases ht : t ∈ ball (0 : E) (bump n).rOut
    · rw [mem_ball, dist_zero_right] at ht
      have ht_le : ‖t‖ ≤ r / 12 := ht.le.trans (hbump_rOut_le n)
      have h_ut_v_add : (u - t) + v ∈ ball (0 : E) (r / 3) := by
        rw [mem_ball, dist_zero_right]
        calc ‖(u - t) + v‖ ≤ ‖u - t‖ + ‖v‖ := norm_add_le _ _
          _ ≤ ‖u‖ + ‖t‖ + ‖v‖ := by linarith [norm_sub_le u t]
          _ < r₀ + r / 12 + r / 12 := by linarith
          _ < r / 3 := by dsimp only [r₀]; linarith
      have h_ut_v_sub : (u - t) - v ∈ ball (0 : E) (r / 3) := by
        rw [mem_ball, dist_zero_right]
        calc ‖(u - t) - v‖ ≤ ‖u - t‖ + ‖v‖ := norm_sub_le _ _
          _ ≤ ‖u‖ + ‖t‖ + ‖v‖ := by linarith [norm_sub_le u t]
          _ < r₀ + r / 12 + r / 12 := by linarith
          _ < r / 3 := by dsimp only [r₀]; linarith
      have h_ut_Bv_add : (u - t) + B v ∈ ball (0 : E) (r / 3) := by
        rw [mem_ball, dist_zero_right]
        calc ‖(u - t) + B v‖ ≤ ‖u - t‖ + ‖B v‖ := norm_add_le _ _
          _ ≤ ‖u‖ + ‖t‖ + ‖B v‖ := by linarith [norm_sub_le u t]
          _ < r₀ + r / 12 + r / 12 := by linarith
          _ < r / 3 := by dsimp only [r₀]; linarith
      have h_ut_Bv_sub : (u - t) - B v ∈ ball (0 : E) (r / 3) := by
        rw [mem_ball, dist_zero_right]
        calc ‖(u - t) - B v‖ ≤ ‖u - t‖ + ‖B v‖ := norm_sub_le _ _
          _ ≤ ‖u‖ + ‖t‖ + ‖B v‖ := by linarith [norm_sub_le u t]
          _ < r₀ + r / 12 + r / 12 := by linarith
          _ < r / 3 := by dsimp only [r₀]; linarith
      have hsub_r : ball (0 : E) (r / 3) ⊆ ball (0 : E) r := ball_subset_ball (by linarith)
      have ha1 : u + v - t = (u - t) + v := by abel
      have ha2 : u + B v - t = (u - t) + B v := by abel
      have ha3 : u - v - t = (u - t) - v := by abel
      have ha4 : u - B v - t = (u - t) - B v := by abel
      rw [ha1, ha2, ha3, ha4,
        hF₁_eq _ h_ut_v_add, hF₂_eq _ h_ut_Bv_add,
        hF₁_eq _ h_ut_v_sub, hF₂_eq _ h_ut_Bv_sub,
        ← mul_add, ← mul_add,
        hheyde (u - t) v (hsub_r h_ut_v_add) (hsub_r h_ut_v_sub)
          (hsub_r h_ut_Bv_add) (hsub_r h_ut_Bv_sub)]
    · have hnot : t ∉ Function.support ((bump n).normed Measure.addHaar) := by
        rwa [(bump n).support_normed_eq]
      have hz : (bump n).normed Measure.addHaar t = 0 := Function.notMem_support.mp hnot
      simp [hz]
  refine ⟨r₀, hr₀_pos, by dsimp only [r₀]; linarith, fun x y hxy hxmy hx hy ↦ ?_⟩
  have hsub_r3 : ball (0 : E) r₀ ⊆ ball (0 : E) (r / 3) :=
    ball_subset_ball (by dsimp only [r₀]; linarith)
  have hpara_n : ∀ n : ℕ,
      ((φ₁ n + φ₂ n) (x + y) - (φ₁ n + φ₂ n) 0) +
        ((φ₁ n + φ₂ n) (x - y) - (φ₁ n + φ₂ n) 0) =
      2 * ((φ₁ n + φ₂ n) x - (φ₁ n + φ₂ n) 0) +
        2 * ((φ₁ n + φ₂ n) y - (φ₁ n + φ₂ n) 0) := fun n ↦
    parallelogram_of_third_fderiv_zero hr₀_pos ((hφ₁_cd n).add (hφ₂_cd n)) (hsum_even_d1 n)
      (smooth_heyde_third_fderiv_sum_zero hIB (hφ₁_cd n) (hφ₂_cd n) hr₂_pos (hφ_heyde n))
      x y hxy hxmy hx hy
  have htend_sum : ∀ z : E,
      Tendsto (fun n : ℕ ↦ (φ₁ n + φ₂ n) z) atTop (𝓝 ((F₁ + F₂) z)) := fun z ↦
    (ContDiffBump.convolution_tendsto_right_of_continuous hbump_tendsto hF₁_cont z).add
      (ContDiffBump.convolution_tendsto_right_of_continuous hbump_tendsto hF₂_cont z)
  have h0_mem3 : (0 : E) ∈ ball (0 : E) (r / 3) := mem_ball_self (by positivity)
  have hF0 : (F₁ + F₂) 0 = 0 := by
    simp [Pi.add_apply, hF₁_eq 0 h0_mem3, hF₂_eq 0 h0_mem3, hg₁0, hg₂0]
  have hLHS : Tendsto (fun n : ℕ ↦
      ((φ₁ n + φ₂ n) (x + y) - (φ₁ n + φ₂ n) 0) +
        ((φ₁ n + φ₂ n) (x - y) - (φ₁ n + φ₂ n) 0)) atTop
      (𝓝 (((F₁ + F₂) (x + y) - (F₁ + F₂) 0) + ((F₁ + F₂) (x - y) - (F₁ + F₂) 0))) :=
    ((htend_sum (x + y)).sub (htend_sum 0)).add ((htend_sum (x - y)).sub (htend_sum 0))
  have hRHS : Tendsto (fun n : ℕ ↦
      2 * ((φ₁ n + φ₂ n) x - (φ₁ n + φ₂ n) 0) +
        2 * ((φ₁ n + φ₂ n) y - (φ₁ n + φ₂ n) 0)) atTop
      (𝓝 (2 * ((F₁ + F₂) x - (F₁ + F₂) 0) + 2 * ((F₁ + F₂) y - (F₁ + F₂) 0))) :=
    (((htend_sum x).sub (htend_sum 0)).const_mul 2).add
      (((htend_sum y).sub (htend_sum 0)).const_mul 2)
  have hlim_eq := tendsto_nhds_unique (hLHS.congr hpara_n) hRHS
  rw [hF0, sub_zero, sub_zero, sub_zero, sub_zero] at hlim_eq
  have hval : ∀ z ∈ ball (0 : E) r₀, (F₁ + F₂) z = (g₁ + g₂) z := fun z hz ↦ by
    simp [Pi.add_apply, hF₁_eq z (hsub_r3 hz), hF₂_eq z (hsub_r3 hz)]
  rwa [hval (x + y) hxy, hval (x - y) hxmy, hval x hx, hval y hy] at hlim_eq

/-- **Global quadratic extension of local nonnegative parallelogram functions**:
any function `g : E → ℝ` that is continuous, nonnegative, and satisfies the parallelogram identity
on `ball 0 r₀` (`r₀ > 0`) agrees on `ball 0 r₀` with `x ↦ f x x` for a continuous symmetric
positive-semidefinite bilinear form `f : E →L[ℝ] E →L[ℝ] ℝ`. -/
theorem exists_posSemidef_of_local_parallelogram {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hcont : ContinuousOn g (ball (0 : E) r₀))
    (hnonneg : ∀ x ∈ ball (0 : E) r₀, 0 ≤ g x)
    (hpara : ∀ x y : E, x + y ∈ ball (0 : E) r₀ → x - y ∈ ball (0 : E) r₀ →
      x ∈ ball (0 : E) r₀ → y ∈ ball (0 : E) r₀ →
      g (x + y) + g (x - y) = 2 * g x + 2 * g y) :
    ∃ f : E →L[ℝ] E →L[ℝ] ℝ, f.toBilinForm.IsPosSemidef ∧
      ∀ x ∈ ball (0 : E) r₀, g x = f x x := by
  have hg0 : g 0 = 0 := by
    have h0_mem : (0 : E) ∈ ball (0 : E) r₀ := mem_ball_self hr₀
    have h := hpara 0 0 (by simpa using h0_mem) (by simpa using h0_mem) h0_mem h0_mem
    simp only [add_zero, sub_zero] at h
    linarith
  have hdouble : ∀ z : E, (2 : ℝ) • z ∈ ball (0 : E) r₀ → z ∈ ball (0 : E) r₀ →
      g ((2 : ℝ) • z) = 4 * g z := by
    intro z h2z hz
    have h := hpara z z (by rwa [← two_smul ℝ z]) (by simp [mem_ball_self hr₀]) hz hz
    rw [← two_smul ℝ z, sub_self, hg0] at h
    linarith
  have hdyadic_scale : ∀ k : ℕ, ∀ x : E,
      ((1 / 2 : ℝ) ^ k) • x ∈ ball (0 : E) r₀ →
      ((1 / 2 : ℝ) ^ (k + 1)) • x ∈ ball (0 : E) r₀ →
      (4 : ℝ) ^ k * g (((1 / 2 : ℝ) ^ k) • x) =
        (4 : ℝ) ^ (k + 1) * g (((1 / 2 : ℝ) ^ (k + 1)) • x) := by
    intro k x hk hk1
    have h2 : (2 : ℝ) • (((1 / 2 : ℝ) ^ (k + 1)) • x) = ((1 / 2 : ℝ) ^ k) • x := by
      rw [smul_smul, pow_succ]
      congr 1
      ring
    have hd := hdouble (((1 / 2 : ℝ) ^ (k + 1)) • x) (by rwa [h2]) hk1
    rw [h2] at hd
    rw [hd, pow_succ]
    ring
  have hpow_mem : ∀ x : E, ∀ k : ℕ, ‖x‖ < r₀ * (2 : ℝ) ^ k →
      ((1 / 2 : ℝ) ^ k) • x ∈ ball (0 : E) r₀ := by
    intro x k hx
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    have h1 : (1 / 2 : ℝ) ^ k * ‖x‖ < (1 / 2 : ℝ) ^ k * (r₀ * (2 : ℝ) ^ k) :=
      mul_lt_mul_of_pos_left hx (by positivity)
    have h2 : (1 / 2 : ℝ) ^ k * (r₀ * (2 : ℝ) ^ k) = r₀ := by
      calc (1 / 2 : ℝ) ^ k * (r₀ * (2 : ℝ) ^ k)
          = r₀ * ((1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k) := by ring
        _ = r₀ * ((1 / 2 : ℝ) * 2) ^ k := by rw [← mul_pow]
        _ = r₀ := by norm_num
    linarith
  have hscale_ind : ∀ {m n : ℕ}, m ≤ n → ∀ (x : E),
      ‖x‖ < r₀ * (2 : ℝ) ^ m →
      (4 : ℝ) ^ m * g (((1 / 2 : ℝ) ^ m) • x) =
        (4 : ℝ) ^ n * g (((1 / 2 : ℝ) ^ n) • x) := by
    intro m n hmn x hx
    induction hmn with
    | refl => rfl
    | @step k _ ih =>
      have hxm : ‖x‖ < r₀ * (2 : ℝ) ^ k := by
        have hle : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ k :=
          pow_le_pow_right₀ (by norm_num) ‹m ≤ k›
        nlinarith
      have hxk1 : ‖x‖ < r₀ * (2 : ℝ) ^ (k + 1) := by
        rw [pow_succ]
        have h2k_pos : 0 < (2 : ℝ) ^ k := by positivity
        nlinarith
      rw [ih, hdyadic_scale k x (hpow_mem x k hxm) (hpow_mem x (k + 1) hxk1)]
  have hex_k : ∀ R : ℝ, ∃ k : ℕ, R < r₀ * (2 : ℝ) ^ k := by
    intro R
    obtain ⟨n, hn⟩ := exists_nat_gt (R / r₀)
    refine ⟨n, ?_⟩
    have h2n : (n : ℝ) < (2 : ℝ) ^ n := by
      exact_mod_cast Nat.lt_two_pow_self
    have hdiv : R / r₀ < (2 : ℝ) ^ n := hn.trans h2n
    have hlt := (div_lt_iff₀ hr₀).mp hdiv
    linarith
  choose k_of hk_of using fun x : E ↦ hex_k ‖x‖
  let Q : E → ℝ := fun x ↦ (4 : ℝ) ^ (k_of x) * g (((1 / 2 : ℝ) ^ (k_of x)) • x)
  have hQ_indep : ∀ (x : E) (n : ℕ), ‖x‖ < r₀ * (2 : ℝ) ^ n →
      Q x = (4 : ℝ) ^ n * g (((1 / 2 : ℝ) ^ n) • x) := by
    intro x n hxn
    dsimp only [Q]
    rcases le_total (k_of x) n with hkn | hnk
    · exact hscale_ind hkn x (hk_of x)
    · exact (hscale_ind hnk x hxn).symm
  have hQ_on_ball : ∀ x ∈ ball (0 : E) r₀, Q x = g x := by
    intro x hx
    rw [mem_ball, dist_zero_right] at hx
    have h0 := hQ_indep x 0 (by simpa using hx)
    simpa using h0
  have hQ_nonneg : ∀ x : E, 0 ≤ Q x := by
    intro x
    dsimp only [Q]
    exact mul_nonneg (by positivity) (hnonneg _ (hpow_mem x (k_of x) (hk_of x)))
  have hQ_para : ∀ x y : E, Q (x + y) + Q (x - y) = 2 * Q x + 2 * Q y := by
    intro x y
    obtain ⟨n, hn⟩ := hex_k (max (max ‖x + y‖ ‖x - y‖) (max ‖x‖ ‖y‖))
    have hxy : ‖x + y‖ < r₀ * (2 : ℝ) ^ n :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hn
    have hxmy : ‖x - y‖ < r₀ * (2 : ℝ) ^ n :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hn
    have hx_lt : ‖x‖ < r₀ * (2 : ℝ) ^ n :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hn
    have hy_lt : ‖y‖ < r₀ * (2 : ℝ) ^ n :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hn
    rw [hQ_indep (x + y) n hxy, hQ_indep (x - y) n hxmy,
      hQ_indep x n hx_lt, hQ_indep y n hy_lt]
    have hadd_smul : ((1 / 2 : ℝ) ^ n) • (x + y) =
        ((1 / 2 : ℝ) ^ n) • x + ((1 / 2 : ℝ) ^ n) • y := smul_add _ x y
    have hsub_smul : ((1 / 2 : ℝ) ^ n) • (x - y) =
        ((1 / 2 : ℝ) ^ n) • x - ((1 / 2 : ℝ) ^ n) • y := smul_sub _ x y
    have hp := hpara (((1 / 2 : ℝ) ^ n) • x) (((1 / 2 : ℝ) ^ n) • y)
      (by rw [← hadd_smul]; exact hpow_mem (x + y) n hxy)
      (by rw [← hsub_smul]; exact hpow_mem (x - y) n hxmy)
      (hpow_mem x n hx_lt) (hpow_mem y n hy_lt)
    rw [hadd_smul, hsub_smul]
    linear_combination (4 : ℝ) ^ n * hp
  have hQ_cont : Continuous Q := by
    rw [continuous_iff_continuousAt]
    intro x₀
    obtain ⟨n, hn⟩ := hex_k (‖x₀‖ + 1)
    have hball_sub : ∀ x ∈ ball x₀ 1, ‖x‖ < r₀ * (2 : ℝ) ^ n := by
      intro x hx
      rw [mem_ball, dist_eq_norm] at hx
      have : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
        simpa using norm_add_le (x - x₀) x₀
      linarith
    have hev : Q =ᶠ[𝓝 x₀] fun x ↦ (4 : ℝ) ^ n * g (((1 / 2 : ℝ) ^ n) • x) := by
      filter_upwards [ball_mem_nhds x₀ zero_lt_one] with x hx
      exact hQ_indep x n (hball_sub x hx)
    have hmem_x₀ : ((1 / 2 : ℝ) ^ n) • x₀ ∈ ball (0 : E) r₀ :=
      hpow_mem x₀ n (by linarith)
    have hc_smul : ContinuousAt (fun x : E ↦ ((1 / 2 : ℝ) ^ n) • x) x₀ :=
      (continuous_const.smul continuous_id).continuousAt
    have hc_g : ContinuousAt (fun x : E ↦ g (((1 / 2 : ℝ) ^ n) • x)) x₀ :=
      (hcont.continuousAt (isOpen_ball.mem_nhds hmem_x₀)).comp hc_smul
    exact (continuousAt_const.mul hc_g).congr hev.symm
  have hQ0 : Q 0 = 0 := hQ_on_ball 0 (mem_ball_self hr₀) |>.trans hg0
  have hQ_even : ∀ x : E, Q (-x) = Q x := by
    intro x
    have h := hQ_para 0 x
    rw [zero_add, zero_sub, hQ0, mul_zero, zero_add] at h
    linarith
  let Bfn : E → E → ℝ := fun x y ↦ (Q (x + y) - Q (x - y)) / 4
  have hB_diag : ∀ x : E, Bfn x x = Q x := by
    intro x
    dsimp only [Bfn]
    have h := hQ_para x x
    rw [sub_self, hQ0] at h ⊢
    linarith
  have hB_symm : ∀ x y : E, Bfn x y = Bfn y x := by
    intro x y
    dsimp only [Bfn]
    have hsub : y - x = -(x - y) := by abel
    rw [add_comm x y, hsub, hQ_even (x - y)]
  have hB_add_left : ∀ x y z : E, Bfn (x + y) z = Bfn x z + Bfn y z := by
    intro x y z
    dsimp only [Bfn]
    have h1 := hQ_para (x + y + z) (x - z)
    have h2 := hQ_para (x + y - z) (x + z)
    have h3 := hQ_para (y + z) z
    have h4 := hQ_para (y - z) z
    have ha11 : x + y + z + (x - z) = (2 : ℝ) • x + y := by module
    have ha12 : x + y + z - (x - z) = y + (2 : ℝ) • z := by module
    have ha21 : x + y - z + (x + z) = (2 : ℝ) • x + y := by module
    have ha22 : x + y - z - (x + z) = y - (2 : ℝ) • z := by module
    have ha31 : y + z + z = y + (2 : ℝ) • z := by module
    have ha32 : y + z - z = y := by module
    have ha41 : y - z + z = y := by module
    have ha42 : y - z - z = y - (2 : ℝ) • z := by module
    rw [ha11, ha12] at h1
    rw [ha21, ha22] at h2
    rw [ha31, ha32] at h3
    rw [ha41, ha42] at h4
    linarith
  let B_left_add : E → (E →+ ℝ) := fun z ↦
    AddMonoidHom.mk' (fun x ↦ Bfn x z) (fun x y ↦ hB_add_left x y z)
  have hB_left_cont : ∀ _z : E, Continuous (B_left_add _z) := fun _z ↦ by
    change Continuous (fun x : E ↦ (Q (x + _z) - Q (x - _z)) / 4)
    fun_prop
  let B_left_clm : E → E →L[ℝ] ℝ := fun z ↦
    (B_left_add z).toRealLinearMap (hB_left_cont z)
  have hB_left_apply : ∀ z x : E, B_left_clm z x = Bfn x z := fun _ _ ↦ rfl
  let B_lin : E →ₗ[ℝ] E →L[ℝ] ℝ :=
    { toFun := fun x ↦ B_left_clm x
      map_add' := fun x y ↦ by
        ext z
        change Bfn z (x + y) = Bfn z x + Bfn z y
        rw [hB_symm z (x + y), hB_add_left x y z, hB_symm x z, hB_symm y z]
      map_smul' := fun r x ↦ by
        ext z
        change Bfn z (r • x) = r * Bfn z x
        rw [hB_symm z (r • x), ← hB_left_apply z (r • x), (B_left_clm z).map_smul r x,
          smul_eq_mul, hB_left_apply z x, hB_symm x z] }
  let f : E →L[ℝ] E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap B_lin
  have hf_apply : ∀ x y : E, f x y = Bfn x y := by
    intro x y
    change B_left_clm x y = Bfn x y
    rw [hB_left_apply, hB_symm]
  have hf_psd : f.toBilinForm.IsPosSemidef := by
    rw [LinearMap.BilinForm.isPosSemidef_def]
    refine ⟨⟨fun x y ↦ ?_⟩, ⟨fun x ↦ ?_⟩⟩
    · change f x y = f y x
      rw [hf_apply, hf_apply, hB_symm]
    · change 0 ≤ f x x
      rw [hf_apply, hB_diag]
      exact hQ_nonneg x
  refine ⟨f, hf_psd, fun x hx ↦ ?_⟩
  rw [hf_apply, hB_diag, hQ_on_ball x hx]

end LocalHeydeQuadratic

end PaperLib.ProbabilityTheory
