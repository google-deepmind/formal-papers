module

public import PaperLib.Optimization.Conic.SelfConcordant
public import PaperLib.Optimization.SelfConcordant.Defs

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Optimization.SelfConcordant.MatrixBounds
import PaperLib.Optimization.SelfConcordant.Trilinear
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nesterov's Self-Concordant Dikin Bounds, Damped Decrease, and Pure Newton Convergence

Multivariate self-concordant Newton theory on `EuclideanSpace ℝ ι` built on the one-dimensional
calculus engine `Conic.IsSelfConcordant1DOn`, Banach's symmetric trilinear polarization, and
positive-definite Loewner matrix bounds:

1. **One-dimensional restriction bridge**: parameter monotonicity
   `Optimization.IsSelfConcordant.mono` and line restriction
   `Optimization.IsSelfConcordant.isSelfConcordant1DOn_line` showing
   `t ↦ Msc ^ 2 * f (x + t • d)` is standard 1D self-concordant on `Set.univ`.
2. **Automatic Hessian positive definiteness**: `Optimization.IsSelfConcordant.posDef_hessianMat`
   under global strict convexity (even for `Msc = 0`), and its equivalence with strict convexity.
3. **Nesterov's Dikin-ellipsoid Hessian and inverse-Hessian sandwiches**: two-sided Loewner bounds
   for `hessianMat f y` and `(hessianMat f y)⁻¹` on `{y | Msc * hessianLocalNorm f x (y - x) < 1}`.
4. **Damped and pure Newton convergence**: Nesterov's damped Newton decrease in terms of
   `Conic.nesterovOmega`, pure Newton quadratic bound `Msc λ(x)² / (1 - Msc λ(x))²`, contraction
   below `(3 - √5) / (2 Msc)`, iterated quadratic convergence, and a concrete 2D witness.

## Main declarations

* `Optimization.IsSelfConcordant.mono`, `Optimization.IsSelfConcordant.isSelfConcordant1DOn_line`.
* `Optimization.IsSelfConcordant.posDef_hessianMat`,
  `Optimization.IsSelfConcordant.posDef_hessianMat_iff_strictConvexOn`.
* `Optimization.IsSelfConcordant.hessianMat_lower_dikin_of_posDef`,
  `Optimization.IsSelfConcordant.hessianMat_upper_dikin_of_posDef`,
  `Optimization.IsSelfConcordant.hessianMat_inv_upper_dikin_of_posDef`,
  `Optimization.IsSelfConcordant.hessianMat_inv_lower_dikin_of_posDef`,
  `Optimization.IsSelfConcordant.hessianMat_lower_dikin`,
  `Optimization.IsSelfConcordant.hessianMat_upper_dikin`,
  `Optimization.IsSelfConcordant.hessianMat_inv_upper_dikin`,
  `Optimization.IsSelfConcordant.hessianMat_inv_lower_dikin`.
* `Optimization.IsSelfConcordant.mul_hessianLocalNorm_dampedNewtonStep_sub_lt_one`,
  `Optimization.IsSelfConcordant.dampedNewtonStep_le_of_posDef`,
  `Optimization.IsSelfConcordant.dampedNewtonStep_le`.
* `Optimization.IsSelfConcordant.newtonDecrement_pureNewtonStep_le_of_posDef`,
  `Optimization.IsSelfConcordant.newtonDecrement_pureNewtonStep_le`,
  `Optimization.IsSelfConcordant.newtonDecrement_pureNewtonStep_le_quadratic`,
  `Optimization.IsSelfConcordant.newtonDecrement_pureNewtonStep_le_self`,
  `Optimization.IsSelfConcordant.newtonDecrement_pureNewtonStep_lt_self`,
  `Optimization.IsSelfConcordant.newtonDecrement_iterate_pureNewtonStep_le`.
* `Optimization.isSelfConcordant_halfNormSq2D_one`, `Optimization.nesterov_halfNormSq2D_witness`.

## References

* Nick Tsipinakis, Panos Parpas, *Convergence rates of Newton's method for strongly
  self-concordant minimization*, arXiv:2507.23558 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter InnerProductSpace MeasureTheory Set
open scoped Matrix MatrixOrder Matrix.Norms.Elementwise RealInnerProductSpace Topology

namespace Optimization

section SelfConcordantNesterov

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Private directional-calculus helpers -/

omit [DecidableEq ι] in
private lemma hasDerivAt_comp_line_val {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 3 f)
    (x d : EuclideanSpace ℝ ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • d)) (fderiv ℝ f (x + t • d) d) t := by
  have hγ : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add x
  have hd : DifferentiableAt ℝ f (x + t • d) := hf.differentiable (by norm_num) (x + t • d)
  simpa only [Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt t hγ

private lemma hasDerivAt_comp_line_fderiv {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 3 f)
    (x d : EuclideanSpace ℝ ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (x + s • d) d)
      (d.ofLp ⬝ᵥ (hessianMat f (x + t • d) *ᵥ d.ofLp)) t := by
  have hγ : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add x
  have hd1 : DifferentiableAt ℝ (fderiv ℝ f) (x + t • d) :=
    (hf.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num) (x + t • d)
  let ev : (EuclideanSpace ℝ ι →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ d
  have hcomp := (ev.hasFDerivAt.comp (x + t • d) hd1.hasFDerivAt).comp_hasDerivAt t hγ
  simpa only [Function.comp_def, ev, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, dotProduct_hessianMat_mulVec] using hcomp

private lemma hasDerivAt_comp_line_hessianQuad {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 3 f)
    (x h u v : EuclideanSpace ℝ ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ u.ofLp ⬝ᵥ (hessianMat f (x + s • h) *ᵥ v.ofLp))
      (iteratedFDeriv ℝ 3 f (x + t • h) ![h, u, v]) t := by
  have hγ : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
    simpa using ((hasDerivAt_id t).smul_const h).const_add x
  have hd2 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 f) (x + t • h) :=
    (hf.contDiffAt (x := x + t • h)).differentiableAt_iteratedFDeriv
      (by norm_num : (2 : WithTop ℕ∞) < 3)
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ ι) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ ι) ℝ ![v, u]
  have hcomp := (ev.hasFDerivAt.comp (x + t • h) hd2.hasFDerivAt).comp_hasDerivAt t hγ
  have heq : (fun s : ℝ ↦ u.ofLp ⬝ᵥ (hessianMat f (x + s • h) *ᵥ v.ofLp)) =
      (⇑ev ∘ iteratedFDeriv ℝ 2 f) ∘ fun s : ℝ ↦ x + s • h := by
    ext s
    rw [Function.comp_apply, Function.comp_apply, ContinuousMultilinearMap.apply_apply,
      dotProduct_hessianMat_mulVec, iteratedFDeriv_two_apply]
    rfl
  have h3 : (ev.comp (fderiv ℝ (iteratedFDeriv ℝ 2 f) (x + t • h))) h =
      iteratedFDeriv ℝ 3 f (x + t • h) ![h, u, v] := by
    have htail : Fin.tail ![h, v, u] = ![v, u] := by
      ext i
      fin_cases i <;> rfl
    have hsymm := isSymmTrilinear_iteratedFDeriv_three (hf.contDiffAt (x := x + t • h))
    rw [hsymm.apply_swap_12 h u v]
    change fderiv ℝ (iteratedFDeriv ℝ 2 f) (x + t • h) h ![v, u] =
      iteratedFDeriv ℝ 3 f (x + t • h) ![h, v, u]
    rw [iteratedFDeriv_succ_apply_left (m := ![h, v, u]), htail]
    rfl
  rwa [← heq, h3] at hcomp

private lemma line_rescaled_derivs {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 3 f)
    (c : ℝ) (x d : EuclideanSpace ℝ ι) :
    (∀ t : ℝ, deriv (fun s : ℝ ↦ c * f (x + s • d)) t = c * fderiv ℝ f (x + t • d) d) ∧
      (∀ t : ℝ, deriv (deriv (fun s : ℝ ↦ c * f (x + s • d))) t =
        c * (d.ofLp ⬝ᵥ (hessianMat f (x + t • d) *ᵥ d.ofLp))) ∧
      (∀ t : ℝ, deriv (deriv (deriv (fun s : ℝ ↦ c * f (x + s • d)))) t =
        c * iteratedFDeriv ℝ 3 f (x + t • d) ![d, d, d]) := by
  have hd1 : deriv (fun s : ℝ ↦ c * f (x + s • d)) =
      fun t : ℝ ↦ c * fderiv ℝ f (x + t • d) d :=
    funext fun t ↦ ((hasDerivAt_comp_line_val hf x d t).const_mul c).deriv
  have hd2 : deriv (deriv (fun s : ℝ ↦ c * f (x + s • d))) =
      fun t : ℝ ↦ c * (d.ofLp ⬝ᵥ (hessianMat f (x + t • d) *ᵥ d.ofLp)) := by
    rw [hd1]
    exact funext fun t ↦ ((hasDerivAt_comp_line_fderiv hf x d t).const_mul c).deriv
  have hd3 : deriv (deriv (deriv (fun s : ℝ ↦ c * f (x + s • d)))) =
      fun t : ℝ ↦ c * iteratedFDeriv ℝ 3 f (x + t • d) ![d, d, d] := by
    rw [hd2]
    exact funext fun t ↦ ((hasDerivAt_comp_line_hessianQuad hf x d d d t).const_mul c).deriv
  exact ⟨fun t ↦ congrFun hd1 t, fun t ↦ congrFun hd2 t, fun t ↦ congrFun hd3 t⟩

/-! ### 1. Parameter monotonicity and 1D restriction bridge -/

/-- Monotonicity of self-concordance in the parameter `Msc`: any `M₁`-self-concordant function
is also `M₂`-self-concordant whenever `M₁ ≤ M₂`. -/
theorem IsSelfConcordant.mono {f : EuclideanSpace ℝ ι → ℝ} {M₁ M₂ : ℝ}
    (hf : IsSelfConcordant f M₁) (hM : M₁ ≤ M₂) : IsSelfConcordant f M₂ := by
  rw [isSelfConcordant_iff_hessianLocalNorm] at hf ⊢
  refine ⟨hf.1.trans hM, hf.2.1, hf.2.2.1, fun x u ↦ (hf.2.2.2 x u).trans ?_⟩
  have hnonneg : 0 ≤ hessianLocalNorm f x u ^ 3 := pow_nonneg (hessianLocalNorm_nonneg f x u) 3
  gcongr

/-- One-dimensional restriction bridge: if `f` is `Msc`-self-concordant on `EuclideanSpace ℝ ι`,
then for every base point `x` and direction `d`, the rescaled line restriction
`t ↦ Msc ^ 2 * f (x + t • d)` is standard 1D self-concordant on `Set.univ`. -/
theorem IsSelfConcordant.isSelfConcordant1DOn_line {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ}
    (hf : IsSelfConcordant f Msc) (x d : EuclideanSpace ℝ ι) :
    Conic.IsSelfConcordant1DOn (fun t : ℝ ↦ Msc ^ 2 * f (x + t • d)) Set.univ := by
  rw [Conic.isSelfConcordant1DOn_iff_abs_le]
  have hcd : ContDiff ℝ 3 (fun t : ℝ ↦ Msc ^ 2 * f (x + t • d)) :=
    contDiff_const.mul (hf.contDiff.comp (contDiff_const.add (contDiff_id.smul contDiff_const)))
  refine ⟨isOpen_univ, hcd.contDiffOn, fun t _ ↦ ?_⟩
  obtain ⟨_, hd2, hd3⟩ := line_rescaled_derivs hf.contDiff (Msc ^ 2) x d
  rw [hd2 t, hd3 t]
  have hpsd := posSemidef_hessianMat (hf.contDiff.of_le (by norm_num)) hf.convexOn (x + t • d)
  have hq_nonneg : 0 ≤ d.ofLp ⬝ᵥ (hessianMat f (x + t • d) *ᵥ d.ofLp) := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg d.ofLp
  refine ⟨mul_nonneg (sq_nonneg Msc) hq_nonneg, ?_⟩
  rw [abs_mul, abs_of_nonneg (sq_nonneg Msc)]
  have hbound := hf.bound (x + t • d) d
  have hMsc : 0 ≤ Msc := hf.nonneg
  have hrpow : (Msc ^ 2 * (d.ofLp ⬝ᵥ (hessianMat f (x + t • d) *ᵥ d.ofLp))) ^ ((3 : ℝ) / 2) =
      Msc ^ 3 * (d.ofLp ⬝ᵥ (hessianMat f (x + t • d) *ᵥ d.ofLp)) ^ ((3 : ℝ) / 2) := by
    rw [Real.mul_rpow (sq_nonneg Msc) hq_nonneg, ← Real.rpow_natCast Msc 2,
      ← Real.rpow_mul hMsc, show ((2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = (3 : ℕ) by norm_num,
      Real.rpow_natCast]
  rw [hrpow]
  calc
    Msc ^ 2 * |iteratedFDeriv ℝ 3 f (x + t • d) ![d, d, d]|
      ≤ Msc ^ 2 * (2 * Msc * (d.ofLp ⬝ᵥ (hessianMat f (x + t • d) *ᵥ d.ofLp)) ^ ((3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hbound (sq_nonneg Msc)
    _ = 2 * (Msc ^ 3 * (d.ofLp ⬝ᵥ (hessianMat f (x + t • d) *ᵥ d.ofLp)) ^ ((3 : ℝ) / 2)) := by
        ring

/-! ### 2. Automatic Hessian positive definiteness under strict convexity -/

private lemma exists_pos_line_hessianQuad {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 3 f)
    (hconv : ConvexOn ℝ Set.univ f) (hstrict : StrictConvexOn ℝ Set.univ f)
    (x u : EuclideanSpace ℝ ι) (hu : u ≠ 0) :
    ∃ t₁ : ℝ, 0 < u.ofLp ⬝ᵥ (hessianMat f (x + t₁ • u) *ᵥ u.ofLp) := by
  set g : ℝ → ℝ := fun t ↦ u.ofLp ⬝ᵥ (hessianMat f (x + t • u) *ᵥ u.ofLp)
  have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := fun t ↦ by
    simpa only [star_trivial] using
      (posSemidef_hessianMat (hf.of_le (by norm_num)) hconv (x + t • u)).dotProduct_mulVec_nonneg
        u.ofLp
  by_contra hnot; push Not at hnot
  have hall0 : ∀ t : ℝ, g t = 0 := fun t ↦ le_antisymm (hnot t) (hg_nonneg t)
  set ψ : ℝ → ℝ := fun t ↦ ⟪u, gradient f (x + t • u)⟫_ℝ
  set φ : ℝ → ℝ := fun t ↦ f (x + t • u)
  have hγ : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • u) u t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const u).const_add x
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ 0 t := fun t ↦ by
    have hg' := (hf.of_le (by norm_num)).contDiffAt.hasDerivAt_gradient_comp (hγ t)
    have heq : ⟪u, TauCeti.hessianOperator f (x + t • u) u⟫_ℝ = g t := by
      rw [real_inner_comm, ← dotProduct_hessianMat_mulVec_eq_inner_hessianOperator]
    simpa only [Function.comp_def, innerSL_apply_apply, heq, hall0 t] using
      (innerSL ℝ u).hasFDerivAt.comp_hasDerivAt t hg'
  have hψ_const : ∀ t : ℝ, ψ t = ψ 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hψ_deriv s).differentiableAt)
      (fun s ↦ (hψ_deriv s).deriv) t 0
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (ψ t) t := fun t ↦ by
    have hd := (hf.differentiable (by norm_num) (x + t • u)).hasGradientAt.hasFDerivAt
    simpa only [Function.comp_def, toDual_apply_apply, real_inner_comm] using
      hd.comp_hasDerivAt t (hγ t)
  have hlin_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ φ s - s * ψ 0) 0 t := fun t ↦ by
    have h1 := hφ_deriv t; rw [hψ_const t] at h1
    simpa using h1.fun_sub ((hasDerivAt_id t).mul_const (ψ 0))
  have hφ_aff : ∀ t : ℝ, φ t = f x + t * ψ 0 := fun t ↦ by
    have hc := is_const_of_deriv_eq_zero (fun s ↦ (hlin_deriv s).differentiableAt)
      (fun s ↦ (hlin_deriv s).deriv) t 0
    simp only [φ, zero_smul, add_zero, zero_mul, sub_zero] at hc; linarith
  have hne : x ≠ x + u := fun heq ↦ hu (by simpa using heq.symm)
  have hmid := hstrict.2 (mem_univ x) (mem_univ (x + u)) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (x + u) = x + (1 / 2 : ℝ) • u by module] at hmid
  simp only [smul_eq_mul] at hmid
  have hhalf := hφ_aff (1 / 2); have hone := hφ_aff 1
  simp only [φ, one_smul, one_mul] at hhalf hone; linarith

/-- Under global strict convexity, every `Msc`-self-concordant function (`Msc ≥ 0`) has a
positive-definite Hessian matrix at every point. -/
theorem IsSelfConcordant.posDef_hessianMat {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ}
    (hf : IsSelfConcordant f Msc) (hstrict : StrictConvexOn ℝ Set.univ f)
    (x : EuclideanSpace ℝ ι) : (hessianMat f x).PosDef := by
  have hpsd_x : (hessianMat f x).PosSemidef :=
    posSemidef_hessianMat (hf.contDiff.of_le (by norm_num)) hf.convexOn x
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd_x.isHermitian fun w hw ↦ ?_
  rw [star_trivial]
  refine lt_of_le_of_ne' (by simpa only [star_trivial] using hpsd_x.dotProduct_mulVec_nonneg w)
    fun h0 ↦ ?_
  set u : EuclideanSpace ℝ ι := WithLp.toLp 2 w
  have hu : u ≠ 0 := fun hu0 ↦ hw (by simpa [u] using congrArg WithLp.ofLp hu0)
  have hg_zero : u.ofLp ⬝ᵥ (hessianMat f x *ᵥ u.ofLp) = 0 := by simpa [u] using h0
  obtain ⟨t₁, ht₁_pos⟩ := exists_pos_line_hessianQuad hf.contDiff hf.convexOn hstrict x u hu
  set y₁ : EuclideanSpace ℝ ι := x + t₁ • u
  set d : EuclideanSpace ℝ ι := -(t₁ • u)
  set h : ℝ → ℝ := fun s ↦ u.ofLp ⬝ᵥ (hessianMat f (y₁ + s • d) *ᵥ u.ofLp)
  have h_cont : Continuous h := by
    have hH : Continuous (hessianMat f) :=
      continuous_hessianMat (hf.contDiff.of_le (by norm_num))
    let quadCLM : Matrix ι ι ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ u.ofLp ⬝ᵥ (M *ᵥ u.ofLp)
          map_add' := fun M₁ M₂ ↦ by rw [Matrix.add_mulVec, dotProduct_add]
          map_smul' := fun r M ↦ by rw [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply] }
    exact quadCLM.continuous.comp
      (hH.comp (continuous_const.add (continuous_id.smul continuous_const)))
  have hh0 : 0 < h 0 := by simpa [h, y₁] using ht₁_pos
  have hh1 : h 1 = 0 := by
    have hyx : y₁ + (1 : ℝ) • d = x := by simp only [y₁, d]; module
    simpa only [h, hyx] using hg_zero
  let A : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ h ⁻¹' Set.Iic 0
  have hA_ne : A.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, hh1.le⟩
  have hA_bdd : BddBelow A := ⟨0, fun s hs ↦ hs.1.1⟩
  let s₀ : ℝ := sInf A
  have hs₀_mem : s₀ ∈ A := (isClosed_Icc.inter (isClosed_Iic.preimage h_cont)).csInf_mem
    hA_ne hA_bdd
  have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀_mem.1.1 fun hs0 ↦ by
    have hle : h 0 ≤ 0 := by simpa [← hs0] using hs₀_mem.2
    linarith
  have hpos_ico : ∀ s ∈ Set.Ico (0 : ℝ) s₀, 0 < h s := fun s hs ↦ by
    by_contra hle; push Not at hle
    exact (csInf_le hA_bdd ⟨⟨hs.1, hs.2.le.trans hs₀_mem.1.2⟩, hle⟩).not_gt hs.2
  let K : ℝ := Msc * |t₁|
  have hK_nonneg : 0 ≤ K := mul_nonneg hf.nonneg (abs_nonneg t₁)
  have hderiv_bound : ∀ s : ℝ, 0 < h s →
      HasDerivAt (fun r : ℝ ↦ (Real.sqrt (h r))⁻¹)
        (-(iteratedFDeriv ℝ 3 f (y₁ + s • d) ![d, u, u] / (2 * Real.sqrt (h s))) /
          (Real.sqrt (h s)) ^ 2) s ∧
      |-(iteratedFDeriv ℝ 3 f (y₁ + s • d) ![d, u, u] / (2 * Real.sqrt (h s))) /
        (Real.sqrt (h s)) ^ 2| ≤ K := fun s hs_pos ↦ by
    have hd_h := hasDerivAt_comp_line_hessianQuad hf.contDiff y₁ d u u s
    have hsqrt_pos : 0 < Real.sqrt (h s) := Real.sqrt_pos.mpr hs_pos
    refine ⟨(hd_h.sqrt hs_pos.ne').inv hsqrt_pos.ne', ?_⟩
    have hsmul_d : iteratedFDeriv ℝ 3 f (y₁ + s • d) ![d, u, u] =
        (-t₁) * iteratedFDeriv ℝ 3 f (y₁ + s • d) ![u, u, u] := by
      have hd_eq : ![d, u, u] = Function.update ![u, u, u] 0 ((-t₁) • u) := by
        ext k; fin_cases k <;> simp [d, neg_smul]
      have hu_eq : (![u, u, u] : Fin 3 → EuclideanSpace ℝ ι) = Function.update ![u, u, u] 0 u := by
        ext k; fin_cases k <;> rfl
      rw [hd_eq]; nth_rw 2 [hu_eq]
      simpa only [smul_eq_mul] using
        (iteratedFDeriv ℝ 3 f (y₁ + s • d)).map_update_smul ![u, u, u] 0 (-t₁) u
    have hrpow : (h s) ^ ((3 : ℝ) / 2) = h s * Real.sqrt (h s) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hs_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have h3_abs : |iteratedFDeriv ℝ 3 f (y₁ + s • d) ![d, u, u]| ≤
        K * (2 * h s * Real.sqrt (h s)) := by
      have hb := hf.bound (y₁ + s • d) u; rw [hrpow] at hb
      rw [hsmul_d, abs_mul, abs_neg]
      calc |t₁| * |iteratedFDeriv ℝ 3 f (y₁ + s • d) ![u, u, u]|
          ≤ |t₁| * (2 * Msc * (h s * Real.sqrt (h s))) :=
            mul_le_mul_of_nonneg_left hb (abs_nonneg t₁)
        _ = K * (2 * h s * Real.sqrt (h s)) := by simp only [K]; ring
    have hden_pos : 0 < 2 * Real.sqrt (h s) * (Real.sqrt (h s)) ^ 2 := by positivity
    have hden_eq : 2 * Real.sqrt (h s) * (Real.sqrt (h s)) ^ 2 = 2 * h s * Real.sqrt (h s) := by
      rw [Real.sq_sqrt hs_pos.le]; ring
    rw [neg_div, abs_neg, div_div, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos, hden_eq]
    exact h3_abs
  let ψ : ℝ → ℝ := fun s ↦ (Real.sqrt (h s))⁻¹
  have hmono : MonotoneOn (fun s ↦ K * s - ψ s) (Set.Ico (0 : ℝ) s₀) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 s₀)
    · intro s hs; exact (((hasDerivAt_id s).const_mul K).fun_sub
        (hderiv_bound s (hpos_ico s hs)).1).continuousAt.continuousWithinAt
    · intro s hs; rw [interior_Ico] at hs; exact (((hasDerivAt_id s).const_mul K).fun_sub
        (hderiv_bound s (hpos_ico s ⟨hs.1.le, hs.2⟩)).1).hasDerivWithinAt
    · intro s hs; rw [interior_Ico] at hs
      linarith [abs_le.mp (hderiv_bound s (hpos_ico s ⟨hs.1.le, hs.2⟩)).2]
  have hbound : ∀ s ∈ Set.Ico (0 : ℝ) s₀, (ψ 0 + s₀ * K)⁻¹ ^ 2 ≤ h s := fun s hs ↦ by
    have h0s := hmono ⟨le_rfl, hs₀_pos⟩ hs hs.1
    have hψs_pos : 0 < ψ s := inv_pos.mpr (Real.sqrt_pos.mpr (hpos_ico s hs))
    have hsk : K * s ≤ s₀ * K := by
      rw [mul_comm K s]; exact mul_le_mul_of_nonneg_right hs.2.le hK_nonneg
    have hψ_le : ψ s ≤ ψ 0 + s₀ * K := by dsimp only [ψ] at h0s ⊢; linarith
    have hsqrt_ge : (ψ 0 + s₀ * K)⁻¹ ≤ Real.sqrt (h s) := by
      simpa only [ψ, inv_inv] using inv_anti₀ hψs_pos hψ_le
    simpa only [Real.sq_sqrt (hpos_ico s hs).le] using pow_le_pow_left₀ (by positivity) hsqrt_ge 2
  have hle_s₀ : (ψ 0 + s₀ * K)⁻¹ ^ 2 ≤ h s₀ := ge_of_tendsto
    (h_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (Filter.eventually_of_mem (Ico_mem_nhdsLT hs₀_pos) hbound)
  have hψ0_pos : 0 < ψ 0 := inv_pos.mpr (Real.sqrt_pos.mpr hh0)
  have hpos_s₀ : 0 < (ψ 0 + s₀ * K)⁻¹ ^ 2 := by
    have : 0 < ψ 0 + s₀ * K := by nlinarith [mul_nonneg hs₀_pos.le hK_nonneg]
    positivity
  have hhs₀ : h s₀ ≤ 0 := hs₀_mem.2
  linarith

/-- Equivalence between global positive definiteness of `hessianMat f` and global strict
convexity on `Set.univ` for any `Msc`-self-concordant function. -/
theorem IsSelfConcordant.posDef_hessianMat_iff_strictConvexOn {f : EuclideanSpace ℝ ι → ℝ}
    {Msc : ℝ} (hf : IsSelfConcordant f Msc) :
    (∀ x : EuclideanSpace ℝ ι, (hessianMat f x).PosDef) ↔ StrictConvexOn ℝ Set.univ f :=
  ⟨fun hpos ↦ strictConvexOn_univ_of_posDef_hessianMat (hf.contDiff.of_le (by norm_num)) hpos,
    fun hstrict ↦ hf.posDef_hessianMat hstrict⟩

/-! ### 3. Nesterov's Dikin-ellipsoid Hessian and inverse-Hessian sandwiches -/

private lemma dikin_dir_localNorm_le {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ}
    (hf : IsSelfConcordant f Msc) {x d : EuclideanSpace ℝ ι} (hx : (hessianMat f x).PosDef)
    (hM : 0 < Msc) (hd0 : d ≠ 0) (hr : Msc * hessianLocalNorm f x d < 1) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      hessianLocalNorm f (x + t • d) d ≤
        hessianLocalNorm f x d / (1 - t * (Msc * hessianLocalNorm f x d)) := by
  set r : ℝ := hessianLocalNorm f x d
  have hr_pos : 0 < r := (hessianLocalNorm_pos_iff hx d).mpr hd0
  have hMr_nonneg : 0 ≤ Msc * r := mul_nonneg hM.le hr_pos.le
  have h1D := hf.isSelfConcordant1DOn_line x d
  let φ : ℝ → ℝ := fun s ↦ Msc ^ 2 * f (x + s • d)
  have hline_d2 := (line_rescaled_derivs hf.contDiff (Msc ^ 2) x d).2.1
  have hφ''0 : deriv (deriv φ) 0 = (Msc * r) ^ 2 := by
    rw [hline_d2 0, zero_smul, add_zero, ← sq_hessianLocalNorm_of_posSemidef hx.posSemidef d]
    dsimp only [r]; ring
  have hφ''0_pos : 0 < deriv (deriv φ) 0 := by rw [hφ''0]; positivity
  have hsqrt_φ''0 : Real.sqrt (deriv (deriv φ) 0) = Msc * r := by
    rw [hφ''0, Real.sqrt_sq hMr_nonneg]
  have hb : 1 * Real.sqrt (deriv (deriv φ) 0) < 1 := by rwa [one_mul, hsqrt_φ''0]
  intro t ht
  have hsec := (h1D.secondDeriv_pos_and_le (Set.subset_univ _) hφ''0_pos hb ht).2
  rw [hline_d2 t, hsqrt_φ''0, hφ''0] at hsec
  have h1t_pos : 0 < 1 - t * (Msc * r) := by
    linarith [mul_le_mul_of_nonneg_right ht.2 hMr_nonneg]
  have hq_le : d.ofLp ⬝ᵥ (hessianMat f (x + t • d) *ᵥ d.ofLp) ≤
      (r / (1 - t * (Msc * r))) ^ 2 := by
    rw [mul_pow, mul_div_assoc] at hsec; rw [div_pow]
    exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hM)).mp hsec
  rw [hessianLocalNorm_def, Real.sqrt_le_left (div_nonneg hr_pos.le h1t_pos.le)]
  exact hq_le

private lemma dikin_quadForm_bounds_of_posDef {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ}
    (hf : IsSelfConcordant f Msc)
    (hpos : ∀ z : EuclideanSpace ℝ ι, (hessianMat f z).PosDef) (hM : 0 < Msc)
    {x y : EuclideanSpace ℝ ι} (hr : Msc * hessianLocalNorm f x (y - x) < 1)
    (hd_norm_le : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      hessianLocalNorm f (x + t • (y - x)) (y - x) ≤
        hessianLocalNorm f x (y - x) / (1 - t * (Msc * hessianLocalNorm f x (y - x))))
    (w : ι → ℝ) :
    (1 - Msc * hessianLocalNorm f x (y - x)) ^ 2 * (w ⬝ᵥ (hessianMat f x *ᵥ w)) ≤
        w ⬝ᵥ (hessianMat f y *ᵥ w) ∧
      w ⬝ᵥ (hessianMat f y *ᵥ w) ≤
        (1 / (1 - Msc * hessianLocalNorm f x (y - x)) ^ 2) *
          (w ⬝ᵥ (hessianMat f x *ᵥ w)) := by
  set d : EuclideanSpace ℝ ι := y - x
  set r : ℝ := hessianLocalNorm f x d
  by_cases hw0 : w = 0
  · simp [hw0]
  · set v : EuclideanSpace ℝ ι := WithLp.toLp 2 w
    let ψ : ℝ → ℝ := fun t ↦ v.ofLp ⬝ᵥ (hessianMat f (x + t • d) *ᵥ v.ofLp)
    have hMr_nonneg : 0 ≤ Msc * r := mul_nonneg hM.le (hessianLocalNorm_nonneg f x d)
    have hψ_pos : ∀ t : ℝ, 0 < ψ t := fun t ↦ by
      simpa only [ψ, star_trivial] using (hpos (x + t • d)).dotProduct_mulVec_pos hw0
    have hψ_deriv : ∀ t : ℝ,
        HasDerivAt ψ (iteratedFDeriv ℝ 3 f (x + t • d) ![d, v, v]) t := fun t ↦
      hasDerivAt_comp_line_hessianQuad hf.contDiff x d v v t
    have h1t_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - t * (Msc * r) := fun t ht ↦ by
      linarith [mul_le_mul_of_nonneg_right ht.2 hMr_nonneg]
    have hψ'_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |iteratedFDeriv ℝ 3 f (x + t • d) ![d, v, v] / ψ t| ≤
          2 * Msc * r / (1 - t * (Msc * r)) := fun t ht ↦ by
      have hpol := abs_apply_trilinear_le_of_posDef_diag (hpos (x + t • d))
        (isSymmTrilinear_iteratedFDeriv_three (hf.contDiff.contDiffAt (x := x + t • d)))
        (mul_nonneg zero_le_two hM.le) (hf.bound (x + t • d)) d v v
      have hvv : Real.sqrt (ψ t) * Real.sqrt (ψ t) = ψ t := Real.mul_self_sqrt (hψ_pos t).le
      have hpol' : |iteratedFDeriv ℝ 3 f (x + t • d) ![d, v, v]| ≤
          2 * Msc * hessianLocalNorm f (x + t • d) d * ψ t := by
        simpa only [ψ, hessianLocalNorm_def, mul_assoc, hvv] using hpol
      have hnorm := hd_norm_le t ht
      rw [abs_div, abs_of_pos (hψ_pos t), div_le_iff₀ (hψ_pos t)]
      calc |iteratedFDeriv ℝ 3 f (x + t • d) ![d, v, v]|
          ≤ 2 * Msc * hessianLocalNorm f (x + t • d) d * ψ t := hpol'
        _ ≤ 2 * Msc * (r / (1 - t * (Msc * r))) * ψ t := by gcongr; exact (hψ_pos t).le
        _ = 2 * Msc * r / (1 - t * (Msc * r)) * ψ t := by ring
    have hlog1t_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ Real.log (1 - s * (Msc * r)))
          (-(Msc * r) / (1 - t * (Msc * r))) t := fun t ht ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s * (Msc * r)) (-(Msc * r)) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).mul_const (Msc * r))
      exact hlin.log (h1t_pos t ht).ne'
    let L₁ : ℝ → ℝ := fun t ↦ Real.log (ψ t) + 2 * Real.log (1 - t * (Msc * r))
    let L₂ : ℝ → ℝ := fun t ↦ Real.log (ψ t) - 2 * Real.log (1 - t * (Msc * r))
    have hL₁_anti : AntitoneOn L₁ (Set.Icc (0 : ℝ) 1) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      · intro t ht; exact (((hψ_deriv t).log (hψ_pos t).ne').fun_add
          ((hlog1t_deriv t ht).const_mul 2)).continuousAt.continuousWithinAt
      · intro t ht; rw [interior_Icc] at ht; exact (((hψ_deriv t).log (hψ_pos t).ne').fun_add
          ((hlog1t_deriv t ⟨ht.1.le, ht.2.le⟩).const_mul 2)).hasDerivWithinAt
      · intro t ht; rw [interior_Icc] at ht
        have hle' := (abs_le.mp (hψ'_bound t ⟨ht.1.le, ht.2.le⟩)).2
        linarith [show 2 * (-(Msc * r) / (1 - t * (Msc * r))) =
          -(2 * Msc * r / (1 - t * (Msc * r))) by ring]
    have hL₂_mono : MonotoneOn L₂ (Set.Icc (0 : ℝ) 1) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      · intro t ht; exact (((hψ_deriv t).log (hψ_pos t).ne').fun_sub
          ((hlog1t_deriv t ht).const_mul 2)).continuousAt.continuousWithinAt
      · intro t ht; rw [interior_Icc] at ht; exact (((hψ_deriv t).log (hψ_pos t).ne').fun_sub
          ((hlog1t_deriv t ⟨ht.1.le, ht.2.le⟩).const_mul 2)).hasDerivWithinAt
      · intro t ht; rw [interior_Icc] at ht
        have hle' := (abs_le.mp (hψ'_bound t ⟨ht.1.le, ht.2.le⟩)).1
        linarith [show 2 * (-(Msc * r) / (1 - t * (Msc * r))) =
          -(2 * Msc * r / (1 - t * (Msc * r))) by ring]
    have hL₁_01 := hL₁_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    have hL₂_01 := hL₂_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    simp only [L₁, L₂, zero_mul, sub_zero, Real.log_one, mul_zero, add_zero, one_mul]
      at hL₁_01 hL₂_01
    have h1Mr_pos : 0 < 1 - Msc * r := sub_pos.mpr hr
    have hexp_sq : Real.exp (2 * Real.log (1 - Msc * r)) = (1 - Msc * r) ^ 2 := by
      rw [← Real.log_rpow h1Mr_pos, Real.exp_log (Real.rpow_pos_of_pos h1Mr_pos 2),
        show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have hlow : (1 - Msc * r) ^ 2 * ψ 0 ≤ ψ 1 := by
      have hexp := Real.exp_le_exp.mpr hL₂_01
      rw [Real.exp_sub, Real.exp_log (hψ_pos 0), Real.exp_log (hψ_pos 1), hexp_sq] at hexp
      rwa [le_div_iff₀ (sq_pos_of_pos h1Mr_pos), mul_comm] at hexp
    have hup : ψ 1 ≤ (1 / (1 - Msc * r) ^ 2) * ψ 0 := by
      have hexp := Real.exp_le_exp.mpr hL₁_01
      rw [Real.exp_add, Real.exp_log (hψ_pos 0), Real.exp_log (hψ_pos 1), hexp_sq] at hexp
      rwa [one_div, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos h1Mr_pos)]
    have hψ0 : ψ 0 = w ⬝ᵥ (hessianMat f x *ᵥ w) := by simp [ψ, v]
    have hψ1 : ψ 1 = w ⬝ᵥ (hessianMat f y *ᵥ w) := by
      have hxy : x + d = y := by simp [d]
      simp [ψ, v, hxy]
    rw [hψ0, hψ1] at hlow hup; exact ⟨hlow, hup⟩

private lemma dikin_hessianMat_bounds_of_posDef {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ}
    (hf : IsSelfConcordant f Msc)
    (hpos : ∀ z : EuclideanSpace ℝ ι, (hessianMat f z).PosDef) (hM : 0 < Msc)
    {x y : EuclideanSpace ℝ ι} (hr : Msc * hessianLocalNorm f x (y - x) < 1) :
    (1 - Msc * hessianLocalNorm f x (y - x)) ^ 2 • hessianMat f x ≤ hessianMat f y ∧
      hessianMat f y ≤ (1 / (1 - Msc * hessianLocalNorm f x (y - x)) ^ 2) • hessianMat f x := by
  set d : EuclideanSpace ℝ ι := y - x
  set r : ℝ := hessianLocalNorm f x d
  have hsymm_x : (hessianMat f x).IsSymm :=
    isSymm_hessianMat ((hf.contDiff.of_le (by norm_num)).contDiffAt (x := x))
  have hsymm_y : (hessianMat f y).IsSymm :=
    isSymm_hessianMat ((hf.contDiff.of_le (by norm_num)).contDiffAt (x := y))
  by_cases hd0 : d = 0
  · have hyx : y = x := sub_eq_zero.mp hd0
    have hr0 : r = 0 := by simp [r, hd0]
    simp [hyx, hr0]
  · have hd_norm_le := dikin_dir_localNorm_le hf (hpos x) hM hd0 hr
    have hquad := dikin_quadForm_bounds_of_posDef hf hpos hM hr hd_norm_le
    refine ⟨?_, ?_⟩
    · rw [(hsymm_x.smul ((1 - Msc * r) ^ 2)).le_iff_dotProduct_mulVec hsymm_y]
      intro w
      simpa only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using (hquad w).1
    · rw [hsymm_y.le_iff_dotProduct_mulVec (hsymm_x.smul (1 / (1 - Msc * r) ^ 2))]
      intro w
      simpa only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using (hquad w).2

/-- Lower Dikin-ellipsoid Hessian Loewner bound under everywhere positive-definite Hessians:
`(1 - Msc ‖y - x‖_x)² ∇²f(x) ≤ ∇²f(y)` whenever `Msc ‖y - x‖_x < 1`. -/
theorem IsSelfConcordant.hessianMat_lower_dikin_of_posDef {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ}
    (hf : IsSelfConcordant f Msc)
    (hpos : ∀ z : EuclideanSpace ℝ ι, (hessianMat f z).PosDef) (hM : 0 < Msc)
    {x y : EuclideanSpace ℝ ι} (hr : Msc * hessianLocalNorm f x (y - x) < 1) :
    (1 - Msc * hessianLocalNorm f x (y - x)) ^ 2 • hessianMat f x ≤ hessianMat f y :=
  (dikin_hessianMat_bounds_of_posDef hf hpos hM hr).1

/-- Upper Dikin-ellipsoid Hessian Loewner bound under everywhere positive-definite Hessians:
`∇²f(y) ≤ (1 - Msc ‖y - x‖_x)⁻² ∇²f(x)` whenever `Msc ‖y - x‖_x < 1`. -/
theorem IsSelfConcordant.hessianMat_upper_dikin_of_posDef {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ}
    (hf : IsSelfConcordant f Msc)
    (hpos : ∀ z : EuclideanSpace ℝ ι, (hessianMat f z).PosDef) (hM : 0 < Msc)
    {x y : EuclideanSpace ℝ ι} (hr : Msc * hessianLocalNorm f x (y - x) < 1) :
    hessianMat f y ≤ (1 / (1 - Msc * hessianLocalNorm f x (y - x)) ^ 2) • hessianMat f x :=
  (dikin_hessianMat_bounds_of_posDef hf hpos hM hr).2

/-- Upper Dikin-ellipsoid inverse-Hessian Loewner bound under everywhere positive-definite
Hessians: `∇²f(y)⁻¹ ≤ (1 - Msc ‖y - x‖_x)⁻² ∇²f(x)⁻¹` whenever `Msc ‖y - x‖_x < 1`. -/
theorem IsSelfConcordant.hessianMat_inv_upper_dikin_of_posDef {f : EuclideanSpace ℝ ι → ℝ}
    {Msc : ℝ} (hf : IsSelfConcordant f Msc)
    (hpos : ∀ z : EuclideanSpace ℝ ι, (hessianMat f z).PosDef) (hM : 0 < Msc)
    {x y : EuclideanSpace ℝ ι} (hr : Msc * hessianLocalNorm f x (y - x) < 1) :
    (hessianMat f y)⁻¹ ≤
      (1 / (1 - Msc * hessianLocalNorm f x (y - x)) ^ 2) • (hessianMat f x)⁻¹ := by
  have hc_pos : 0 < (1 - Msc * hessianLocalNorm f x (y - x)) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr hr)
  have hinv := ((hpos x).smul hc_pos).inv_le_inv (hf.hessianMat_lower_dikin_of_posDef hpos hM hr)
  let _ : Invertible ((1 - Msc * hessianLocalNorm f x (y - x)) ^ 2) :=
    invertibleOfNonzero hc_pos.ne'
  rw [Matrix.inv_smul (hessianMat f x) _ ((Matrix.isUnit_iff_isUnit_det _).mp (hpos x).isUnit),
    invOf_eq_inv] at hinv
  rwa [one_div]

/-- Lower Dikin-ellipsoid inverse-Hessian Loewner bound under everywhere positive-definite
Hessians: `(1 - Msc ‖y - x‖_x)² ∇²f(x)⁻¹ ≤ ∇²f(y)⁻¹` whenever `Msc ‖y - x‖_x < 1`. -/
theorem IsSelfConcordant.hessianMat_inv_lower_dikin_of_posDef {f : EuclideanSpace ℝ ι → ℝ}
    {Msc : ℝ} (hf : IsSelfConcordant f Msc)
    (hpos : ∀ z : EuclideanSpace ℝ ι, (hessianMat f z).PosDef) (hM : 0 < Msc)
    {x y : EuclideanSpace ℝ ι} (hr : Msc * hessianLocalNorm f x (y - x) < 1) :
    (1 - Msc * hessianLocalNorm f x (y - x)) ^ 2 • (hessianMat f x)⁻¹ ≤
      (hessianMat f y)⁻¹ := by
  have hc_pos : 0 < 1 / (1 - Msc * hessianLocalNorm f x (y - x)) ^ 2 :=
    one_div_pos.mpr (sq_pos_of_pos (sub_pos.mpr hr))
  have hinv := (hpos y).inv_le_inv (hf.hessianMat_upper_dikin_of_posDef hpos hM hr)
  let _ : Invertible (1 / (1 - Msc * hessianLocalNorm f x (y - x)) ^ 2) :=
    invertibleOfNonzero hc_pos.ne'
  rw [Matrix.inv_smul (hessianMat f x) _ ((Matrix.isUnit_iff_isUnit_det _).mp (hpos x).isUnit),
    invOf_eq_inv, one_div, inv_inv] at hinv
  exact hinv

/-- Nesterov's lower Dikin-ellipsoid Hessian Loewner bound under global strict convexity:
`(1 - Msc ‖y - x‖_x)² ∇²f(x) ≤ ∇²f(y)` whenever `Msc ‖y - x‖_x < 1`. -/
theorem IsSelfConcordant.hessianMat_lower_dikin {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ}
    (hf : IsSelfConcordant f Msc) (hstrict : StrictConvexOn ℝ Set.univ f) (hM : 0 < Msc)
    {x y : EuclideanSpace ℝ ι} (hr : Msc * hessianLocalNorm f x (y - x) < 1) :
    (1 - Msc * hessianLocalNorm f x (y - x)) ^ 2 • hessianMat f x ≤ hessianMat f y :=
  hf.hessianMat_lower_dikin_of_posDef (hf.posDef_hessianMat hstrict) hM hr

/-- Nesterov's upper Dikin-ellipsoid Hessian Loewner bound under global strict convexity:
`∇²f(y) ≤ (1 - Msc ‖y - x‖_x)⁻² ∇²f(x)` whenever `Msc ‖y - x‖_x < 1`. -/
theorem IsSelfConcordant.hessianMat_upper_dikin {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ}
    (hf : IsSelfConcordant f Msc) (hstrict : StrictConvexOn ℝ Set.univ f) (hM : 0 < Msc)
    {x y : EuclideanSpace ℝ ι} (hr : Msc * hessianLocalNorm f x (y - x) < 1) :
    hessianMat f y ≤ (1 / (1 - Msc * hessianLocalNorm f x (y - x)) ^ 2) • hessianMat f x :=
  hf.hessianMat_upper_dikin_of_posDef (hf.posDef_hessianMat hstrict) hM hr

/-- Nesterov's upper Dikin-ellipsoid inverse-Hessian Loewner bound under global strict convexity:
`∇²f(y)⁻¹ ≤ (1 - Msc ‖y - x‖_x)⁻² ∇²f(x)⁻¹` whenever `Msc ‖y - x‖_x < 1`. -/
theorem IsSelfConcordant.hessianMat_inv_upper_dikin {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ}
    (hf : IsSelfConcordant f Msc) (hstrict : StrictConvexOn ℝ Set.univ f) (hM : 0 < Msc)
    {x y : EuclideanSpace ℝ ι} (hr : Msc * hessianLocalNorm f x (y - x) < 1) :
    (hessianMat f y)⁻¹ ≤
      (1 / (1 - Msc * hessianLocalNorm f x (y - x)) ^ 2) • (hessianMat f x)⁻¹ :=
  hf.hessianMat_inv_upper_dikin_of_posDef (hf.posDef_hessianMat hstrict) hM hr

/-- Nesterov's lower Dikin-ellipsoid inverse-Hessian Loewner bound under global strict convexity:
`(1 - Msc ‖y - x‖_x)² ∇²f(x)⁻¹ ≤ ∇²f(y)⁻¹` whenever `Msc ‖y - x‖_x < 1`. -/
theorem IsSelfConcordant.hessianMat_inv_lower_dikin {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ}
    (hf : IsSelfConcordant f Msc) (hstrict : StrictConvexOn ℝ Set.univ f) (hM : 0 < Msc)
    {x y : EuclideanSpace ℝ ι} (hr : Msc * hessianLocalNorm f x (y - x) < 1) :
    (1 - Msc * hessianLocalNorm f x (y - x)) ^ 2 • (hessianMat f x)⁻¹ ≤
      (hessianMat f y)⁻¹ :=
  hf.hessianMat_inv_lower_dikin_of_posDef (hf.posDef_hessianMat hstrict) hM hr

/-! ### 4. Nesterov's damped Newton global decrease theorem -/

/-- Damped Newton Dikin-ellipsoid containment: when `0 ≤ Msc`, `(hessianMat f x).PosDef`, and
`α = Msc * newtonDecrement f x`, the damped Newton iterate lies inside the unit Dikin ellipsoid
`Msc * ‖x⁺ - x‖_x < 1`. -/
theorem IsSelfConcordant.mul_hessianLocalNorm_dampedNewtonStep_sub_lt_one
    {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ} (hf : IsSelfConcordant f Msc)
    {x : EuclideanSpace ℝ ι} (hx : (hessianMat f x).PosDef) :
    Msc * hessianLocalNorm f x (dampedNewtonStep f (Msc * newtonDecrement f x) x - x) < 1 := by
  have hτ_nonneg : 0 ≤ Msc * newtonDecrement f x :=
    mul_nonneg hf.nonneg (newtonDecrement_nonneg f x)
  rw [hessianLocalNorm_dampedNewtonStep_sub hτ_nonneg hx, mul_div_assoc']
  exact (div_lt_one (by linarith)).mpr (by linarith)

/-- Nesterov's damped Newton decrease theorem at a point with positive-definite Hessian:
`f(x⁺) ≤ f(x) - (1 / Msc²) ω(Msc λ(x))`. -/
theorem IsSelfConcordant.dampedNewtonStep_le_of_posDef {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ}
    (hf : IsSelfConcordant f Msc) {x : EuclideanSpace ℝ ι} (hx : (hessianMat f x).PosDef)
    (hM : 0 < Msc) :
    f (dampedNewtonStep f (Msc * newtonDecrement f x) x) ≤
      f x - (1 / Msc ^ 2) * Conic.nesterovOmega (Msc * newtonDecrement f x) := by
  by_cases hgrad : gradient f x = 0
  · have hlam0 : newtonDecrement f x = 0 := (newtonDecrement_eq_zero_iff hx).mpr hgrad
    have hstep : dampedNewtonStep f (Msc * newtonDecrement f x) x = x := by
      rw [dampedNewtonStep_def, dampedNewtonDir_def, hgrad]; simp
    rw [hstep, hlam0, mul_zero, Conic.nesterovOmega_zero, mul_zero, sub_zero]
  · set lam : ℝ := newtonDecrement f x
    have hlam_pos : 0 < lam := (newtonDecrement_pos_iff hx).mpr hgrad
    set d : EuclideanSpace ℝ ι := dampedNewtonDir f 0 x
    let φ : ℝ → ℝ := fun t ↦ Msc ^ 2 * f (x + t • d)
    obtain ⟨hd1, hd2, _⟩ := line_rescaled_derivs hf.contDiff (Msc ^ 2) x d
    have hφ'0 : deriv φ 0 = -(Msc ^ 2 * lam ^ 2) := by
      have hfderiv : fderiv ℝ f x d = ⟪gradient f x, d⟫_ℝ := by
        rw [(hf.contDiff.differentiable (by norm_num) x).hasGradientAt.hasFDerivAt.fderiv,
          toDual_apply_apply]
      rw [hd1 0, zero_smul, add_zero, hfderiv, inner_gradient_dampedNewtonDir hx, add_zero,
        div_one]
      dsimp only [lam]; ring
    have hφ''0 : deriv (deriv φ) 0 = Msc ^ 2 * lam ^ 2 := by
      rw [hd2 0, zero_smul, add_zero, ← sq_hessianLocalNorm_of_posSemidef hx.posSemidef d,
        hessianLocalNorm_dampedNewtonDir (by norm_num : (-1 : ℝ) < 0) hx, add_zero, div_one]
    have hsqrt : Real.sqrt (deriv (deriv φ) 0) = Msc * lam := by
      rw [hφ''0, show Msc ^ 2 * lam ^ 2 = (Msc * lam) ^ 2 by ring,
        Real.sqrt_sq (mul_nonneg hM.le hlam_pos.le)]
    have hdec := (hf.isSelfConcordant1DOn_line x d).dampedNewton_decrease_of_Icc_subset
      (by rw [hφ''0]; positivity) (by rw [hφ'0, neg_lt_zero]; positivity) (Set.subset_univ _)
    have harg_lam : (-deriv φ 0) / Real.sqrt (deriv (deriv φ) 0) = Msc * lam := by
      rw [hφ'0, hsqrt, neg_neg]; field_simp [hM.ne', hlam_pos.ne']
    have harg_step : (-deriv φ 0) / ((1 + Msc * lam) * deriv (deriv φ) 0) =
        1 / (1 + Msc * lam) := by
      rw [hφ'0, hφ''0, neg_neg]; field_simp [hM.ne', hlam_pos.ne']
    have hstep_eq : x + (1 / (1 + Msc * lam)) • d = dampedNewtonStep f (Msc * lam) x := by
      rw [dampedNewtonStep_def, dampedNewtonDir_def,
        show d = -WithLp.toLp 2 ((hessianMat f x)⁻¹ *ᵥ (gradient f x).ofLp) from
          dampedNewtonDir_zero f x,
        smul_neg, neg_smul]
    rw [harg_lam, harg_step] at hdec
    change Conic.nesterovOmega (Msc * lam) ≤ φ 0 - φ (1 / (1 + Msc * lam)) at hdec
    dsimp only [φ] at hdec; rw [zero_smul, add_zero, hstep_eq] at hdec
    have hM2_pos : 0 < Msc ^ 2 := sq_pos_of_pos hM
    have hscaled := mul_le_mul_of_nonneg_left hdec (one_div_pos.mpr hM2_pos).le
    rw [mul_sub, ← mul_assoc, ← mul_assoc, one_div_mul_cancel hM2_pos.ne', one_mul, one_mul]
      at hscaled
    linarith

/-- Nesterov's damped Newton global decrease theorem under global strict convexity:
`f(dampedNewtonStep f (Msc * newtonDecrement f x) x) ≤ f x - (1 / Msc ^ 2) * ω(Msc λ(x))`. -/
theorem IsSelfConcordant.dampedNewtonStep_le {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ}
    (hf : IsSelfConcordant f Msc) (hstrict : StrictConvexOn ℝ Set.univ f) (hM : 0 < Msc)
    (x : EuclideanSpace ℝ ι) :
    f (dampedNewtonStep f (Msc * newtonDecrement f x) x) ≤
      f x - (1 / Msc ^ 2) * Conic.nesterovOmega (Msc * newtonDecrement f x) :=
  hf.dampedNewtonStep_le_of_posDef (hf.posDef_hessianMat hstrict x) hM

/-! ### 5. Nesterov's pure Newton local quadratic convergence theorem -/

private lemma averageHessianMat_dikin_sandwich_of_posDef {f : EuclideanSpace ℝ ι → ℝ}
    {Msc : ℝ} (hf : IsSelfConcordant f Msc)
    (hpos : ∀ z : EuclideanSpace ℝ ι, (hessianMat f z).PosDef) (hM : 0 < Msc)
    {x y : EuclideanSpace ℝ ι} (hr : Msc * hessianLocalNorm f x (y - x) < 1) :
    let a : ℝ := Msc * hessianLocalNorm f x (y - x)
    (-a + a ^ 2 / 3) • hessianMat f x ≤ averageHessianMat f x y - hessianMat f x ∧
      averageHessianMat f x y - hessianMat f x ≤ (a / (1 - a)) • hessianMat f x := by
  intro a
  set r : ℝ := hessianLocalNorm f x (y - x)
  have ha_nonneg : 0 ≤ a := mul_nonneg hM.le (hessianLocalNorm_nonneg f x (y - x))
  have h1a_pos : 0 < 1 - a := sub_pos.mpr hr
  set H : Matrix ι ι ℝ := hessianMat f x
  set G : Matrix ι ι ℝ := averageHessianMat f x y
  have hcont_H : Continuous fun t : ℝ ↦ hessianMat f (x + t • (y - x)) :=
    (continuous_hessianMat (hf.contDiff.of_le (by norm_num))).comp (by fun_prop)
  have h1ta_pos : ∀ t ∈ Set.uIcc (0 : ℝ) 1, 0 < 1 - t * a := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    linarith [mul_le_mul_of_nonneg_right ht.2 ha_nonneg]
  have hloew_pt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t * a) ^ 2 • H ≤ hessianMat f (x + t • (y - x)) ∧
        hessianMat f (x + t • (y - x)) ≤ (1 / (1 - t * a) ^ 2) • H := fun t ht ↦ by
    have hnorm_t : hessianLocalNorm f x ((x + t • (y - x)) - x) = t * r := by
      rw [add_sub_cancel_left, hessianLocalNorm_smul, abs_of_nonneg ht.1]
    have hMt_lt : Msc * hessianLocalNorm f x ((x + t • (y - x)) - x) < 1 := by
      rw [hnorm_t, show Msc * (t * r) = t * a by dsimp only [a, r]; ring]
      linarith [mul_le_mul_of_nonneg_right ht.2 ha_nonneg]
    have hlow := hf.hessianMat_lower_dikin_of_posDef hpos hM hMt_lt
    have hup := hf.hessianMat_upper_dikin_of_posDef hpos hM hMt_lt
    rw [hnorm_t, show Msc * (t * r) = t * a by dsimp only [a, r]; ring] at hlow hup
    exact ⟨hlow, hup⟩
  have hA_cont : ContinuousOn (fun t : ℝ ↦ (1 - t * a) ^ 2 • H) (Set.uIcc 0 1) :=
    ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t * a) ^ 2).smul continuous_const).continuousOn
  have hsc_B : ContinuousOn (fun t : ℝ ↦ 1 / (1 - t * a) ^ 2) (Set.uIcc 0 1) :=
    continuousOn_const.div ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t * a) ^ 2).continuousOn)
      fun t ht ↦ pow_ne_zero 2 (h1ta_pos t ht).ne'
  have hB_cont : ContinuousOn (fun t : ℝ ↦ (1 / (1 - t * a) ^ 2) • H) (Set.uIcc 0 1) :=
    hsc_B.smul continuousOn_const
  have hint_A : ∫ t in (0 : ℝ)..1, (1 - t * a) ^ 2 = 1 - a + a ^ 2 / 3 := by
    let F₁ : ℝ → ℝ := fun t ↦ t - a * t ^ 2 + a ^ 2 * t ^ 3 / 3
    have hF₁ : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F₁ ((1 - t * a) ^ 2) t := fun t _ ↦ by
      have h1 := (hasDerivAt_id t).fun_sub ((hasDerivAt_pow 2 t).const_mul a)
      have h2 := ((hasDerivAt_pow 3 t).const_mul (a ^ 2)).div_const 3
      refine (h1.fun_add h2).congr_deriv ?_; norm_num; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF₁
      ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t * a) ^ 2).intervalIntegrable 0 1)]
    simp only [F₁]; ring
  have hint_B : ∫ t in (0 : ℝ)..1, 1 / (1 - t * a) ^ 2 = 1 / (1 - a) := by
    let F₂ : ℝ → ℝ := fun t ↦ t / (1 - t * a)
    have hF₂ : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F₂ (1 / (1 - t * a) ^ 2) t := fun t ht ↦ by
      have hden : HasDerivAt (fun s : ℝ ↦ 1 - s * a) (0 - 1 * a) t :=
        (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).mul_const a)
      have hne : 1 - t * a ≠ 0 := (h1ta_pos t ht).ne'
      refine ((hasDerivAt_id t).fun_div hden hne).congr_deriv ?_
      field_simp [hne]; simp only [id_eq]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF₂ hsc_B.intervalIntegrable]
    simp only [F₂]; ring
  refine ⟨?_, ?_⟩
  · have hmono := Matrix.intervalIntegral_mono_loewner hA_cont hcont_H.continuousOn
      fun t ht ↦ (hloew_pt t ht).1
    rw [intervalIntegral.integral_smul_const, hint_A, ← averageHessianMat_def] at hmono
    have hsub := sub_le_sub_right hmono H
    have hcoeff : 1 - a + a ^ 2 / 3 - 1 = -a + a ^ 2 / 3 := by ring
    rwa [show (1 - a + a ^ 2 / 3) • H - H = (-a + a ^ 2 / 3) • H by
      nth_rw 2 [← one_smul ℝ H]; rw [← sub_smul, hcoeff]] at hsub
  · have hmono := Matrix.intervalIntegral_mono_loewner hcont_H.continuousOn hB_cont
      fun t ht ↦ (hloew_pt t ht).2
    rw [intervalIntegral.integral_smul_const, hint_B, ← averageHessianMat_def] at hmono
    have hsub := sub_le_sub_right hmono H
    have hcoeff : 1 / (1 - a) - 1 = a / (1 - a) := by field_simp [h1a_pos.ne']; ring
    rwa [show (1 / (1 - a)) • H - H = (a / (1 - a)) • H by
      nth_rw 2 [← one_smul ℝ H]; rw [← sub_smul, hcoeff]] at hsub

/-- Nesterov's pure Newton local quadratic convergence bound under everywhere positive-definite
Hessians: `λ(x⁺) ≤ Msc λ(x)² / (1 - Msc λ(x))²` whenever `λ(x) < 1 / Msc`. -/
theorem IsSelfConcordant.newtonDecrement_pureNewtonStep_le_of_posDef {f : EuclideanSpace ℝ ι → ℝ}
    {Msc : ℝ} (hf : IsSelfConcordant f Msc)
    (hpos : ∀ z : EuclideanSpace ℝ ι, (hessianMat f z).PosDef) (hM : 0 < Msc)
    {x : EuclideanSpace ℝ ι} (hlam : newtonDecrement f x < 1 / Msc) :
    newtonDecrement f (pureNewtonStep f x) ≤
      Msc * newtonDecrement f x ^ 2 / (1 - Msc * newtonDecrement f x) ^ 2 := by
  set xNext : EuclideanSpace ℝ ι := pureNewtonStep f x
  set d : EuclideanSpace ℝ ι := dampedNewtonDir f 0 x
  set r : ℝ := newtonDecrement f x
  set a : ℝ := Msc * r
  have ha_nonneg : 0 ≤ a := mul_nonneg hM.le (newtonDecrement_nonneg f x)
  have ha_lt : a < 1 := (lt_div_iff₀' hM).mp hlam
  have h1a_pos : 0 < 1 - a := sub_pos.mpr ha_lt
  have hd_norm : hessianLocalNorm f x (xNext - x) = r :=
    hessianLocalNorm_pureNewtonStep_sub (hpos x)
  have hMa_lt : Msc * hessianLocalNorm f x (xNext - x) < 1 := by rwa [hd_norm]
  have hinv_up := hf.hessianMat_inv_upper_dikin_of_posDef hpos hM hMa_lt
  rw [hd_norm] at hinv_up
  have hgrad_xNext : (gradient f xNext).ofLp =
      (averageHessianMat f x xNext - hessianMat f x) *ᵥ d.ofLp := by
    have hg := gradient_dampedNewtonStep_ofLp (α := 0) (hf.contDiff.of_le (by norm_num))
      (hpos x) (by norm_num : (1 + (0 : ℝ)) ≠ 0)
    simpa only [xNext, d, dampedNewtonStep_zero, add_zero, one_smul] using hg
  set H : Matrix ι ι ℝ := hessianMat f x
  set G : Matrix ι ι ℝ := averageHessianMat f x xNext
  have hGH_symm : (G - H).IsSymm :=
    (isSymm_averageHessianMat (hf.contDiff.of_le (by norm_num)) x xNext).sub
      (isSymm_hessianMat ((hf.contDiff.of_le (by norm_num)).contDiffAt (x := x)))
  obtain ⟨hG_low, hG_up⟩ := averageHessianMat_dikin_sandwich_of_posDef hf hpos hM hMa_lt
  rw [hd_norm] at hG_low hG_up
  have hsand := (hpos x).sub_mul_inv_mul_sub_le
    (isSymm_averageHessianMat (hf.contDiff.of_le (by norm_num)) x xNext) hG_low hG_up
  have hmax_eq : max |-a + a ^ 2 / 3| |a / (1 - a)| = a / (1 - a) := by
    have ha_abs_le : |-a + a ^ 2 / 3| ≤ a / (1 - a) := by
      rw [abs_of_nonpos (by nlinarith), le_div_iff₀ h1a_pos]; nlinarith [sq_nonneg a]
    rw [abs_of_nonneg (div_nonneg ha_nonneg h1a_pos.le), max_eq_right ha_abs_le]
  rw [hmax_eq] at hsand
  have hquad_d : (gradient f xNext).ofLp ⬝ᵥ (H⁻¹ *ᵥ (gradient f xNext).ofLp) ≤
      (a / (1 - a)) ^ 2 * (d.ofLp ⬝ᵥ (H *ᵥ d.ofLp)) := by
    rw [hgrad_xNext]
    have hid : ((G - H) *ᵥ d.ofLp) ⬝ᵥ (H⁻¹ *ᵥ ((G - H) *ᵥ d.ofLp)) =
        d.ofLp ⬝ᵥ (((G - H) * H⁻¹ * (G - H)) *ᵥ d.ofLp) := by
      rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec, hGH_symm.eq,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hid]
    simpa only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
      Matrix.dotProduct_mulVec_le_of_loewner hsand d.ofLp
  have hd_quad_eq : d.ofLp ⬝ᵥ (H *ᵥ d.ofLp) = r ^ 2 := by
    rw [← sq_hessianLocalNorm_of_posSemidef (hpos x).posSemidef d,
      hessianLocalNorm_dampedNewtonDir (by norm_num : (-1 : ℝ) < 0) (hpos x), add_zero, div_one]
  have hdec_sq : newtonDecrement f xNext ^ 2 ≤ (Msc * r ^ 2 / (1 - Msc * r) ^ 2) ^ 2 := by
    rw [sq_newtonDecrement_of_posSemidef (hpos xNext).posSemidef]
    have hinv_quad := Matrix.dotProduct_mulVec_le_of_loewner hinv_up (gradient f xNext).ofLp
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hinv_quad
    calc (gradient f xNext).ofLp ⬝ᵥ ((hessianMat f xNext)⁻¹ *ᵥ (gradient f xNext).ofLp)
        ≤ (1 / (1 - a) ^ 2) * ((gradient f xNext).ofLp ⬝ᵥ (H⁻¹ *ᵥ (gradient f xNext).ofLp)) :=
          hinv_quad
      _ ≤ (1 / (1 - a) ^ 2) * ((a / (1 - a)) ^ 2 * (d.ofLp ⬝ᵥ (H *ᵥ d.ofLp))) :=
          mul_le_mul_of_nonneg_left hquad_d (one_div_nonneg.mpr (sq_nonneg (1 - a)))
      _ = (Msc * r ^ 2 / (1 - Msc * r) ^ 2) ^ 2 := by
          rw [hd_quad_eq]; dsimp only [a]; field_simp [h1a_pos.ne']
  exact (sq_le_sq₀ (newtonDecrement_nonneg f xNext)
    (div_nonneg (mul_nonneg hM.le (sq_nonneg r)) (sq_nonneg (1 - Msc * r)))).mp hdec_sq

/-- Nesterov's pure Newton local quadratic convergence theorem under global strict convexity:
`λ(pureNewtonStep f x) ≤ Msc λ(x)² / (1 - Msc λ(x))²` whenever `λ(x) < 1 / Msc`. -/
theorem IsSelfConcordant.newtonDecrement_pureNewtonStep_le {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ}
    (hf : IsSelfConcordant f Msc) (hstrict : StrictConvexOn ℝ Set.univ f) (hM : 0 < Msc)
    {x : EuclideanSpace ℝ ι} (hlam : newtonDecrement f x < 1 / Msc) :
    newtonDecrement f (pureNewtonStep f x) ≤
      Msc * newtonDecrement f x ^ 2 / (1 - Msc * newtonDecrement f x) ^ 2 :=
  hf.newtonDecrement_pureNewtonStep_le_of_posDef (hf.posDef_hessianMat hstrict) hM hlam

private lemma three_sub_sqrt_five_div_two_props :
    0 < (3 - Real.sqrt 5) / 2 ∧
      (3 - Real.sqrt 5) / 2 < 1 ∧
      (1 - (3 - Real.sqrt 5) / 2) ^ 2 = (3 - Real.sqrt 5) / 2 ∧
      ((3 - Real.sqrt 5) / 2)⁻¹ = (3 + Real.sqrt 5) / 2 := by
  have hsqrt5_lt : Real.sqrt 5 < 3 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have h1_lt_sqrt5 : 1 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · ring_nf; rw [hsq5]; ring
  · refine inv_eq_of_mul_eq_one_right ?_; ring_nf; rw [hsq5]; ring

/-- Explicit quadratic contraction constant `((3 + √5) / 2) Msc` on the region
`λ(x) ≤ (3 - √5) / (2 Msc)`: `λ(pureNewtonStep f x) ≤ ((3 + √5) / 2) * Msc * λ(x)²`. -/
theorem IsSelfConcordant.newtonDecrement_pureNewtonStep_le_quadratic {f : EuclideanSpace ℝ ι → ℝ}
    {Msc : ℝ} (hf : IsSelfConcordant f Msc) (hstrict : StrictConvexOn ℝ Set.univ f) (hM : 0 < Msc)
    {x : EuclideanSpace ℝ ι} (hlam : newtonDecrement f x ≤ (3 - Real.sqrt 5) / (2 * Msc)) :
    newtonDecrement f (pureNewtonStep f x) ≤
      ((3 + Real.sqrt 5) / 2) * Msc * newtonDecrement f x ^ 2 := by
  obtain ⟨hτ_pos, hτ_lt1, hτ_sq, hτ_inv⟩ := three_sub_sqrt_five_div_two_props
  set τ_star : ℝ := (3 - Real.sqrt 5) / 2
  have hτ_le : Msc * newtonDecrement f x ≤ τ_star := by
    have hmul := mul_le_mul_of_nonneg_left hlam hM.le
    rwa [show Msc * ((3 - Real.sqrt 5) / (2 * Msc)) = τ_star by
      dsimp only [τ_star]; field_simp [hM.ne']] at hmul
  have hquad := hf.newtonDecrement_pureNewtonStep_le hstrict hM
    ((lt_div_iff₀' hM).mpr (hτ_le.trans_lt hτ_lt1))
  have hden_le : τ_star ≤ (1 - Msc * newtonDecrement f x) ^ 2 := by
    rw [← hτ_sq]; exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  calc newtonDecrement f (pureNewtonStep f x)
      ≤ Msc * newtonDecrement f x ^ 2 / (1 - Msc * newtonDecrement f x) ^ 2 := hquad
    _ ≤ Msc * newtonDecrement f x ^ 2 / τ_star :=
        div_le_div_of_nonneg_left (mul_nonneg hM.le (sq_nonneg _)) hτ_pos hden_le
    _ = ((3 + Real.sqrt 5) / 2) * Msc * newtonDecrement f x ^ 2 := by
        rw [div_eq_mul_inv, hτ_inv]; ring

/-- Contraction of the Newton decrement under a pure Newton step in the quadratic convergence
zone `λ(x) ≤ (3 - √5) / (2 Msc)`: `λ(pureNewtonStep f x) ≤ λ(x)`. -/
theorem IsSelfConcordant.newtonDecrement_pureNewtonStep_le_self {f : EuclideanSpace ℝ ι → ℝ}
    {Msc : ℝ} (hf : IsSelfConcordant f Msc) (hstrict : StrictConvexOn ℝ Set.univ f) (hM : 0 < Msc)
    {x : EuclideanSpace ℝ ι} (hlam : newtonDecrement f x ≤ (3 - Real.sqrt 5) / (2 * Msc)) :
    newtonDecrement f (pureNewtonStep f x) ≤ newtonDecrement f x := by
  obtain ⟨hτ_pos, _, _, hτ_inv⟩ := three_sub_sqrt_five_div_two_props
  have hprod : ((3 + Real.sqrt 5) / 2) * ((3 - Real.sqrt 5) / 2) = 1 := by
    rw [← hτ_inv]; exact inv_mul_cancel₀ hτ_pos.ne'
  have hτ : Msc * newtonDecrement f x ≤ (3 - Real.sqrt 5) / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hlam hM.le
    rwa [show Msc * ((3 - Real.sqrt 5) / (2 * Msc)) = (3 - Real.sqrt 5) / 2 by
      field_simp [hM.ne']] at hmul
  calc newtonDecrement f (pureNewtonStep f x)
      ≤ ((3 + Real.sqrt 5) / 2) * Msc * newtonDecrement f x ^ 2 :=
        hf.newtonDecrement_pureNewtonStep_le_quadratic hstrict hM hlam
    _ = ((3 + Real.sqrt 5) / 2) * (Msc * newtonDecrement f x) * newtonDecrement f x := by ring
    _ ≤ ((3 + Real.sqrt 5) / 2) * ((3 - Real.sqrt 5) / 2) * newtonDecrement f x := by
        have hc_nonneg : 0 ≤ (3 + Real.sqrt 5) / 2 := by positivity
        have hlam_nonneg : 0 ≤ newtonDecrement f x := newtonDecrement_nonneg f x
        gcongr
    _ = newtonDecrement f x := by rw [hprod, one_mul]

/-- Strict contraction of a nonzero Newton decrement under a pure Newton step when
`0 < λ(x) < (3 - √5) / (2 Msc)`: `λ(pureNewtonStep f x) < λ(x)`. -/
theorem IsSelfConcordant.newtonDecrement_pureNewtonStep_lt_self {f : EuclideanSpace ℝ ι → ℝ}
    {Msc : ℝ} (hf : IsSelfConcordant f Msc) (hstrict : StrictConvexOn ℝ Set.univ f) (hM : 0 < Msc)
    {x : EuclideanSpace ℝ ι} (hlam0 : 0 < newtonDecrement f x)
    (hlam : newtonDecrement f x < (3 - Real.sqrt 5) / (2 * Msc)) :
    newtonDecrement f (pureNewtonStep f x) < newtonDecrement f x := by
  obtain ⟨hτ_pos, _, _, hτ_inv⟩ := three_sub_sqrt_five_div_two_props
  have hprod : ((3 + Real.sqrt 5) / 2) * ((3 - Real.sqrt 5) / 2) = 1 := by
    rw [← hτ_inv]; exact inv_mul_cancel₀ hτ_pos.ne'
  have hτ : Msc * newtonDecrement f x < (3 - Real.sqrt 5) / 2 := by
    have hmul := mul_lt_mul_of_pos_left hlam hM
    rwa [show Msc * ((3 - Real.sqrt 5) / (2 * Msc)) = (3 - Real.sqrt 5) / 2 by
      field_simp [hM.ne']] at hmul
  calc newtonDecrement f (pureNewtonStep f x)
      ≤ ((3 + Real.sqrt 5) / 2) * Msc * newtonDecrement f x ^ 2 :=
        hf.newtonDecrement_pureNewtonStep_le_quadratic hstrict hM hlam.le
    _ = ((3 + Real.sqrt 5) / 2) * (Msc * newtonDecrement f x) * newtonDecrement f x := by ring
    _ < ((3 + Real.sqrt 5) / 2) * ((3 - Real.sqrt 5) / 2) * newtonDecrement f x :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hτ (by positivity)) hlam0
    _ = newtonDecrement f x := by rw [hprod, one_mul]

/-- Iterated pure Newton quadratic convergence: whenever `λ(x₀) ≤ (3 - √5) / (2 Msc)`, every
iterate `xₖ = (pureNewtonStep f)^[k] x₀` remains in the quadratic convergence region and satisfies
`Msc * λ(xₖ) / ((3 - √5) / 2) ≤ (Msc * λ(x₀) / ((3 - √5) / 2)) ^ (2 ^ k)`. -/
theorem IsSelfConcordant.newtonDecrement_iterate_pureNewtonStep_le {f : EuclideanSpace ℝ ι → ℝ}
    {Msc : ℝ} (hf : IsSelfConcordant f Msc) (hstrict : StrictConvexOn ℝ Set.univ f) (hM : 0 < Msc)
    {x₀ : EuclideanSpace ℝ ι} (hlam : newtonDecrement f x₀ ≤ (3 - Real.sqrt 5) / (2 * Msc))
    (k : ℕ) :
    newtonDecrement f ((pureNewtonStep f)^[k] x₀) ≤ (3 - Real.sqrt 5) / (2 * Msc) ∧
      Msc * newtonDecrement f ((pureNewtonStep f)^[k] x₀) / ((3 - Real.sqrt 5) / 2) ≤
        (Msc * newtonDecrement f x₀ / ((3 - Real.sqrt 5) / 2)) ^ (2 ^ k) := by
  obtain ⟨hτ_pos, _, _, hτ_inv⟩ := three_sub_sqrt_five_div_two_props
  set τ_star : ℝ := (3 - Real.sqrt 5) / 2
  induction k with
  | zero => simp [hlam]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hstep_le := (hf.newtonDecrement_pureNewtonStep_le_self hstrict hM ih.1).trans ih.1
    have hnorm : Msc * newtonDecrement f (pureNewtonStep f ((pureNewtonStep f)^[k] x₀)) / τ_star ≤
        (Msc * newtonDecrement f ((pureNewtonStep f)^[k] x₀) / τ_star) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left
        (hf.newtonDecrement_pureNewtonStep_le_quadratic hstrict hM ih.1)
        (div_nonneg hM.le hτ_pos.le)
      have hrhs : Msc / τ_star * (((3 + Real.sqrt 5) / 2) * Msc *
          newtonDecrement f ((pureNewtonStep f)^[k] x₀) ^ 2) =
          (Msc * newtonDecrement f ((pureNewtonStep f)^[k] x₀) / τ_star) ^ 2 := by
        rw [← hτ_inv]; field_simp [hτ_pos.ne']
      rwa [div_mul_eq_mul_div, hrhs] at hmul
    refine ⟨hstep_le, hnorm.trans ?_⟩
    have hpow := pow_le_pow_left₀
      (div_nonneg (mul_nonneg hM.le (newtonDecrement_nonneg f _)) hτ_pos.le) ih.2 2
    rwa [← pow_mul, ← pow_succ] at hpow

end SelfConcordantNesterov

/-! ### 6. Concrete two-dimensional witness -/

section Witnesses

/-- `halfNormSq2D` is self-concordant with parameter `Msc = 1`. -/
theorem isSelfConcordant_halfNormSq2D_one : IsSelfConcordant halfNormSq2D 1 :=
  isSelfConcordant_halfNormSq2D.mono zero_le_one

/-- Concrete 2D witness instantiating Nesterov's damped Newton decrease and pure Newton quadratic
contraction simultaneously on `halfNormSq2D` (`Msc = 1`) at the nonzero point `x₀ = (1 / 4, 0)`. -/
theorem nesterov_halfNormSq2D_witness :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 0]
    x₀ ≠ 0 ∧
      newtonDecrement halfNormSq2D x₀ = 1 / 4 ∧
      newtonDecrement halfNormSq2D x₀ < (3 - Real.sqrt 5) / (2 * 1) ∧
      halfNormSq2D (dampedNewtonStep halfNormSq2D (1 * newtonDecrement halfNormSq2D x₀) x₀) ≤
        halfNormSq2D x₀ -
          (1 / (1 : ℝ) ^ 2) * Conic.nesterovOmega (1 * newtonDecrement halfNormSq2D x₀) ∧
      newtonDecrement halfNormSq2D (pureNewtonStep halfNormSq2D x₀) ≤
        1 * newtonDecrement halfNormSq2D x₀ ^ 2 / (1 - 1 * newtonDecrement halfNormSq2D x₀) ^ 2 ∧
      newtonDecrement halfNormSq2D (pureNewtonStep halfNormSq2D x₀) <
        newtonDecrement halfNormSq2D x₀ := by
  intro x₀
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [x₀] at h0
  have hnorm : ‖x₀‖ = 1 / 4 := by
    have hsq : ‖x₀‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [x₀]
    nlinarith [norm_nonneg x₀]
  have hlam : newtonDecrement halfNormSq2D x₀ = 1 / 4 := by rw [newtonDecrement_halfNormSq2D, hnorm]
  have hlam_lt : newtonDecrement halfNormSq2D x₀ < (3 - Real.sqrt 5) / (2 * 1) := by
    rw [hlam]
    have hsqrt5_lt : Real.sqrt 5 < 5 / 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    linarith
  exact ⟨hx₀_ne, hlam, hlam_lt,
    isSelfConcordant_halfNormSq2D_one.dampedNewtonStep_le strictConvexOn_halfNormSq2D one_pos x₀,
    isSelfConcordant_halfNormSq2D_one.newtonDecrement_pureNewtonStep_le
      strictConvexOn_halfNormSq2D one_pos (by linarith [hlam]),
    isSelfConcordant_halfNormSq2D_one.newtonDecrement_pureNewtonStep_lt_self
      strictConvexOn_halfNormSq2D one_pos (by linarith [hlam]) hlam_lt⟩

end Witnesses

end Optimization
