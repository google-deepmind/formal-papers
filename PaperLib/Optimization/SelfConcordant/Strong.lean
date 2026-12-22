module

public import PaperLib.Optimization.Conic.SelfConcordant
public import PaperLib.Optimization.SelfConcordant.Defs

import PaperLib.Analysis.Convex.HessianTaylor
import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Optimization.SelfConcordant.MatrixBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Convex.Hessian

/-!
# Strongly Self-Concordant Functions: Closure, Rodomanov–Nesterov Sandwiches, and $C^2$ Decrease

Foundational theory of Rodomanov–Nesterov `Optimization.IsStronglySelfConcordant` functions on
`EuclideanSpace ℝ ι`:

1. **Closure, embedding into `IsSelfConcordant`, sufficient criterion, affine invariance, and
   quadratics**: parameter monotonicity, lower four-point bound, `C³` embedding into
   `(M / 2)`-self-concordance, `μ`-strongly convex `L`-Lipschitz-Hessian criterion (both quadratic
   form and `TauCeti.hessianOperator` `LipschitzWith` versions), affine pullback invariance and
   invertible equivalence, and positive-semidefinite quadratic forms.
2. **Rodomanov–Nesterov Hessian and average-Hessian Loewner sandwiches**: global pointwise and
   segment-averaged Hessian sandwiches relative to both endpoints, plus positive definiteness of
   `averageHessianMat` and inverse-Hessian bounds under `StrictConvexOn`.
3. **Direct $C^2$ damped Newton decrease**:
   `Optimization.IsStronglySelfConcordant.dampedNewtonStep_decrease` giving
   `f x - f (dampedNewtonStep f (M * newtonDecrement f x) x) ≥ (1 / (4 * M ^ 2)) * ω(2 M λ(x))`
   without requiring `C³` regularity.
4. **Concrete two-dimensional non-diagonal witness**: `Optimization.nonDiagMat2D`,
   `Optimization.nonDiagQuad2D`, and `Optimization.nonDiagQuad2D_dampedNewton_witness`.

## Main declarations

* `Optimization.IsStronglySelfConcordant.mono`,
  `Optimization.IsStronglySelfConcordant.hessianMat_sub_ge`,
  `Optimization.IsStronglySelfConcordant.isSelfConcordant`,
  `Optimization.isStronglySelfConcordant_of_stronglyConvex_lipschitzHessian`,
  `Optimization.isStronglySelfConcordant_of_stronglyConvex_lipschitzWith_hessianOperator`,
  `Optimization.IsStronglySelfConcordant.comp_affine`,
  `Optimization.isStronglySelfConcordant_comp_equiv_add_iff`,
  `Optimization.IsSelfConcordant.comp_affine`, `Optimization.isSelfConcordant_comp_equiv_add_iff`,
  `Optimization.hessianMat_quadratic`, `Optimization.hessianMat_quadratic_one_div`,
  `Optimization.strictConvexOn_quadratic_of_posDef`,
  `Optimization.isStronglySelfConcordant_quadratic`, `Optimization.isSelfConcordant_quadratic`.
* `Optimization.IsStronglySelfConcordant.hessianMat_lower`,
  `Optimization.IsStronglySelfConcordant.hessianMat_upper`,
  `Optimization.IsStronglySelfConcordant.averageHessianMat_lower_left`,
  `Optimization.IsStronglySelfConcordant.averageHessianMat_upper_left`,
  `Optimization.IsStronglySelfConcordant.averageHessianMat_lower_right`,
  `Optimization.IsStronglySelfConcordant.averageHessianMat_upper_right`,
  `Optimization.IsStronglySelfConcordant.posDef_averageHessianMat`,
  `Optimization.IsStronglySelfConcordant.hessianMat_inv_upper`,
  `Optimization.IsStronglySelfConcordant.hessianMat_inv_lower`,
  `Optimization.IsStronglySelfConcordant.hessianMat_inv_le_averageHessianMat_inv`,
  `Optimization.IsStronglySelfConcordant.averageHessianMat_inv_le_hessianMat_inv`.
* `Optimization.IsStronglySelfConcordant.posDef_dampedNewtonStep`,
  `Optimization.IsStronglySelfConcordant.dampedNewtonStep_decrease_rational`,
  `Optimization.IsStronglySelfConcordant.dampedNewtonStep_decrease`.
* `Optimization.nonDiagMat2D`, `Optimization.nonDiagQuad2D`, `Optimization.posDef_nonDiagMat2D`,
  `Optimization.isStronglySelfConcordant_nonDiagQuad2D`,
  `Optimization.strictConvexOn_nonDiagQuad2D`, `Optimization.nonDiagQuad2D_dampedNewton_witness`.

## References

* Nick Tsipinakis, Panos Parpas, *Convergence rates of Newton's method for strongly
  self-concordant minimization*, arXiv:2507.23558 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter InnerProductSpace MeasureTheory Set
open scoped Matrix MatrixOrder Matrix.Norms.Elementwise NNReal RealInnerProductSpace Topology

namespace Optimization

/-! ### 1. Closure, Embedding, Lipschitz-Hessian Criterion, Affine Invariance, and Quadratics -/

section ClosureAndEmbedding

private lemma hasDerivAt_iteratedFDeriv_two_line {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (hf3 : ContDiff ℝ 3 f) (x u : E) :
    HasDerivAt (fun t : ℝ ↦ iteratedFDeriv ℝ 2 f (x + t • u) ![u, u])
      (iteratedFDeriv ℝ 3 f x ![u, u, u]) 0 := by
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![u, u]
  have hd2 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 f) x :=
    (hf3.contDiffAt (x := x)).differentiableAt_iteratedFDeriv (by norm_num : (2 : WithTop ℕ∞) < 3)
  have hγ : HasDerivAt (fun t : ℝ ↦ x + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq 0 (ev.hasFDerivAt.comp x hd2.hasFDerivAt) hγ
    (by simp)
  have heq : (ev.comp (fderiv ℝ (iteratedFDeriv ℝ 2 f) x)) u =
      iteratedFDeriv ℝ 3 f x ![u, u, u] := by
    simp only [ev, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
      show (![u, u, u] : Fin 3 → E) = Fin.cons u ![u, u] from by ext i; fin_cases i <;> rfl,
      iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons]
  convert hcomp using 1
  · rfl
  · exact heq.symm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Monotonicity of strong self-concordance with respect to the parameter `M`. -/
theorem IsStronglySelfConcordant.mono {f : EuclideanSpace ℝ ι → ℝ} {M M' : ℝ}
    (hf : IsStronglySelfConcordant f M) (hMM' : M ≤ M') : IsStronglySelfConcordant f M' := by
  refine ⟨lt_of_lt_of_le hf.pos hMM', hf.contDiff, hf.convexOn, fun x y z w ↦ ?_⟩
  refine (hf.hessianMat_sub_le x y z w).trans ?_
  have hdiff : 0 ≤ (M' - M) * hessianLocalNorm f z (x - y) :=
    mul_nonneg (sub_nonneg.mpr hMM') (hessianLocalNorm_nonneg f z (x - y))
  have hpsd := (posSemidef_hessianMat hf.contDiff hf.convexOn w).smul hdiff
  rw [sub_mul, sub_smul, ← Matrix.nonneg_iff_posSemidef, sub_nonneg] at hpsd
  exact hpsd

/-- Symmetric lower four-point Loewner bound for `IsStronglySelfConcordant`:
`-(M ‖x - y‖_z) ∇²f(w) ≤ ∇²f(y) - ∇²f(x)`. -/
theorem IsStronglySelfConcordant.hessianMat_sub_ge {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStronglySelfConcordant f M) (x y z w : EuclideanSpace ℝ ι) :
    -(M * hessianLocalNorm f z (x - y)) • hessianMat f w ≤ hessianMat f y - hessianMat f x := by
  have h := hf.hessianMat_sub_le y x z w
  rw [hessianLocalNorm_sub_comm f z y x] at h
  rw [Matrix.le_iff] at h ⊢
  have heq : (hessianMat f y - hessianMat f x) - -(M * hessianLocalNorm f z (x - y)) •
      hessianMat f w = (M * hessianLocalNorm f z (x - y)) • hessianMat f w -
      (hessianMat f x - hessianMat f y) := by
    rw [neg_smul]; abel
  rwa [heq]

/-- Any `C³` function that is `M`-strongly self-concordant is `(M / 2)`-self-concordant. -/
theorem IsStronglySelfConcordant.isSelfConcordant {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStronglySelfConcordant f M) (hf3 : ContDiff ℝ 3 f) : IsSelfConcordant f (M / 2) := by
  refine ⟨by linarith [hf.pos], hf3, hf.convexOn, fun x u ↦ ?_⟩
  let φ : ℝ → ℝ := fun t ↦ u.ofLp ⬝ᵥ (hessianMat f (x + t • u) *ᵥ u.ofLp)
  have hderiv : HasDerivAt φ (iteratedFDeriv ℝ 3 f x ![u, u, u]) 0 := by
    have hφ_eq : φ = fun t ↦ iteratedFDeriv ℝ 2 f (x + t • u) ![u, u] := by
      ext t; dsimp [φ]; rw [dotProduct_hessianMat_mulVec, iteratedFDeriv_two_apply]; rfl
    rw [hφ_eq]; exact hasDerivAt_iteratedFDeriv_two_line hf3 x u
  have hslope_le : ∀ t ∈ Set.Ioi (0 : ℝ),
      |t⁻¹ • (φ (0 + t) - φ 0)| ≤ M * hessianLocalNorm f x u * φ 0 := fun t (ht : 0 < t) ↦ by
    have hlo1 := Matrix.dotProduct_mulVec_le_of_loewner
      (hf.hessianMat_sub_le x (x + t • u) x x) u.ofLp
    have hlo2 := Matrix.dotProduct_mulVec_le_of_loewner
      (hf.hessianMat_sub_le (x + t • u) x x x) u.ofLp
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_add_cancel_left, add_sub_cancel_left, hessianLocalNorm_neg,
      hessianLocalNorm_smul, abs_of_pos ht] at hlo1 hlo2
    have h0 : φ 0 = u.ofLp ⬝ᵥ (hessianMat f x *ᵥ u.ofLp) := by simp [φ]
    have ht_eq : φ (0 + t) = u.ofLp ⬝ᵥ (hessianMat f (x + t • u) *ᵥ u.ofLp) := by simp [φ]
    have habs : |φ (0 + t) - φ 0| ≤ t * (M * hessianLocalNorm f x u * φ 0) := by
      rw [ht_eq, h0, abs_le]; constructor <;> nlinarith
    rw [smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr ht)]
    calc t⁻¹ * |φ (0 + t) - φ 0| ≤ t⁻¹ * (t * (M * hessianLocalNorm f x u * φ 0)) :=
          mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr ht.le)
      _ = M * hessianLocalNorm f x u * φ 0 := by field_simp [ht.ne']
  have hlim : |iteratedFDeriv ℝ 3 f x ![u, u, u]| ≤ M * hessianLocalNorm f x u * φ 0 :=
    le_of_tendsto hderiv.tendsto_slope_zero_right.abs
      (eventually_mem_nhdsWithin.mono fun t ht ↦ hslope_le t ht)
  have hpsd := posSemidef_hessianMat hf.contDiff hf.convexOn x
  have hsq : φ 0 = hessianLocalNorm f x u ^ 2 := by
    simp only [φ, zero_smul, add_zero, sq_hessianLocalNorm_of_posSemidef hpsd u]
  rw [hsq, show M * hessianLocalNorm f x u * hessianLocalNorm f x u ^ 2 =
    2 * (M / 2) * hessianLocalNorm f x u ^ 3 by ring,
    ← rpow_three_div_two_dotProduct_hessianMat hpsd u] at hlim
  exact hlim

/-- A `C²` function whose Hessian satisfies `μ • 1 ≤ ∇²f(x)` (`0 < μ`) and whose Hessian
quadratic form is `L`-Lipschitz (`0 < L`) is `(L / μ ^ (3 / 2))`-strongly self-concordant. -/
theorem isStronglySelfConcordant_of_stronglyConvex_lipschitzHessian
    {f : EuclideanSpace ℝ ι → ℝ} {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hf : ContDiff ℝ 2 f)
    (hstrong : ∀ x : EuclideanSpace ℝ ι, μ • (1 : Matrix ι ι ℝ) ≤ hessianMat f x)
    (hlip : ∀ x y u : EuclideanSpace ℝ ι,
      |u.ofLp ⬝ᵥ ((hessianMat f y - hessianMat f x) *ᵥ u.ofLp)| ≤ L * ‖x - y‖ * ‖u‖ ^ 2) :
    IsStronglySelfConcordant f (L / μ ^ ((3 : ℝ) / 2)) := by
  have hpos : ∀ x : EuclideanSpace ℝ ι, (hessianMat f x).PosDef := fun x ↦ by
    simpa only [add_sub_cancel] using
      (Matrix.PosDef.one.smul hμ).add_posSemidef (Matrix.le_iff.mp (hstrong x))
  refine ⟨div_pos hL (Real.rpow_pos_of_pos hμ _), hf,
    (strictConvexOn_univ_of_posDef_hessianMat hf hpos).convexOn, fun x y z w ↦ ?_⟩
  have hsymmL : (hessianMat f y - hessianMat f x).IsSymm :=
    (isSymm_hessianMat (hf.contDiffAt)).sub (isSymm_hessianMat (hf.contDiffAt))
  have hsymmR : ((L / μ ^ ((3 : ℝ) / 2) * hessianLocalNorm f z (x - y)) •
      hessianMat f w).IsSymm := (isSymm_hessianMat (hf.contDiffAt)).smul _
  rw [Matrix.IsSymm.le_iff_dotProduct_mulVec hsymmL hsymmR]
  intro v
  set u : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hnorm_sq : ∀ q : EuclideanSpace ℝ ι, q.ofLp ⬝ᵥ q.ofLp = ‖q‖ ^ 2 := fun q ↦ by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hcoerc : ∀ (q p : EuclideanSpace ℝ ι),
      μ * ‖p‖ ^ 2 ≤ p.ofLp ⬝ᵥ (hessianMat f q *ᵥ p.ofLp) := fun q p ↦ by
    have hle := Matrix.dotProduct_mulVec_le_of_loewner (hstrong q) p.ofLp
    rwa [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hnorm_sq] at hle
  have hdist : Real.sqrt μ * ‖x - y‖ ≤ hessianLocalNorm f z (x - y) := by
    have hsq_le : (Real.sqrt μ * ‖x - y‖) ^ 2 ≤ hessianLocalNorm f z (x - y) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hμ.le,
        sq_hessianLocalNorm_of_posSemidef (hpos z).posSemidef (x - y)]
      exact hcoerc z (x - y)
    exact (sq_le_sq₀ (by positivity) (hessianLocalNorm_nonneg f z (x - y))).mp hsq_le
  have hxy_le : ‖x - y‖ ≤ hessianLocalNorm f z (x - y) / Real.sqrt μ :=
    (le_div_iff₀' (Real.sqrt_pos.mpr hμ)).mpr hdist
  have hu_le : ‖u‖ ^ 2 ≤ (u.ofLp ⬝ᵥ (hessianMat f w *ᵥ u.ofLp)) / μ :=
    (le_div_iff₀' hμ).mpr (hcoerc w u)
  have hquad_le : u.ofLp ⬝ᵥ ((hessianMat f y - hessianMat f x) *ᵥ u.ofLp) ≤
      L * ‖x - y‖ * ‖u‖ ^ 2 := (le_abs_self _).trans (hlip x y u)
  have hrhs_le : L * ‖x - y‖ * ‖u‖ ^ 2 ≤
      (L / μ ^ ((3 : ℝ) / 2) * hessianLocalNorm f z (x - y)) *
        (u.ofLp ⬝ᵥ (hessianMat f w *ᵥ u.ofLp)) := by
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hxy_le hL.le) hu_le (sq_nonneg ‖u‖)
      (mul_nonneg hL.le (div_nonneg (hessianLocalNorm_nonneg f z (x - y)) (Real.sqrt_nonneg μ)))
    have hpow : Real.sqrt μ * μ = μ ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => rhs; rw [← Real.rpow_one μ]
      rw [← Real.rpow_add hμ]; norm_num
    refine hmul.trans_eq ?_
    rw [← hpow]
    have hsqrt_ne : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
    field_simp [hμ.ne', hsqrt_ne]
  simpa only [u, WithLp.ofLp_toLp, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
    hquad_le.trans hrhs_le

/-- A `C²` function whose Hessian satisfies `μ • 1 ≤ ∇²f(x)` (`0 < μ`) and whose Hessian
operator `TauCeti.hessianOperator f` is `K`-Lipschitz (`0 < (K : ℝ)`) is
`(K / μ ^ (3 / 2))`-strongly self-concordant. -/
theorem isStronglySelfConcordant_of_stronglyConvex_lipschitzWith_hessianOperator
    {f : EuclideanSpace ℝ ι → ℝ} {μ : ℝ} {K : ℝ≥0} (hμ : 0 < μ) (hK : 0 < (K : ℝ))
    (hf : ContDiff ℝ 2 f)
    (hstrong : ∀ x : EuclideanSpace ℝ ι, μ • (1 : Matrix ι ι ℝ) ≤ hessianMat f x)
    (hlip : LipschitzWith K (TauCeti.hessianOperator f)) :
    IsStronglySelfConcordant f ((K : ℝ) / μ ^ ((3 : ℝ) / 2)) := by
  refine isStronglySelfConcordant_of_stronglyConvex_lipschitzHessian hμ hK hf hstrong
    fun x y u ↦ ?_
  have heq : u.ofLp ⬝ᵥ ((hessianMat f y - hessianMat f x) *ᵥ u.ofLp) =
      ⟪(TauCeti.hessianOperator f y - TauCeti.hessianOperator f x) u, u⟫_ℝ := by
    rw [Matrix.sub_mulVec, dotProduct_sub, dotProduct_hessianMat_mulVec_eq_inner_hessianOperator,
      dotProduct_hessianMat_mulVec_eq_inner_hessianOperator, sub_apply, inner_sub_left]
  rw [heq]
  have hcs := abs_real_inner_le_norm
    ((TauCeti.hessianOperator f y - TauCeti.hessianOperator f x) u) u
  have hop := (TauCeti.hessianOperator f y - TauCeti.hessianOperator f x).le_opNorm u
  have hdist : ‖TauCeti.hessianOperator f y - TauCeti.hessianOperator f x‖ ≤ (K : ℝ) * ‖x - y‖ := by
    simpa only [dist_eq_norm, norm_sub_rev] using hlip.dist_le_mul y x
  calc |⟪(TauCeti.hessianOperator f y - TauCeti.hessianOperator f x) u, u⟫_ℝ|
      ≤ ‖(TauCeti.hessianOperator f y - TauCeti.hessianOperator f x) u‖ * ‖u‖ := hcs
    _ ≤ (‖TauCeti.hessianOperator f y - TauCeti.hessianOperator f x‖ * ‖u‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right hop (norm_nonneg u)
    _ = ‖TauCeti.hessianOperator f y - TauCeti.hessianOperator f x‖ * ‖u‖ ^ 2 := by ring
    _ ≤ (K : ℝ) * ‖x - y‖ * ‖u‖ ^ 2 := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hdist (sq_nonneg ‖u‖)

end ClosureAndEmbedding

section AffineInvariance

private lemma convexOn_comp_affine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (A : E →L[ℝ] F) (b : F) : ConvexOn ℝ Set.univ (fun x ↦ f (A x + b)) := by
  refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩
  have haff : A (a • x + c • y) + b = a • (A x + b) + c • (A y + b) := by
    rw [map_add, map_smul, map_smul, smul_add, smul_add, add_add_add_comm, ← add_smul, hac,
      one_smul]
  simpa only [haff] using hconv.2 (mem_univ (A x + b)) (mem_univ (A y + b)) ha hc hac

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private lemma dotProduct_hessianMat_mulVec_comp_affine {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (A : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι)
    (b : EuclideanSpace ℝ ι) (x u : EuclideanSpace ℝ κ) :
    u.ofLp ⬝ᵥ (hessianMat (fun y ↦ f (A y + b)) x *ᵥ u.ofLp) =
      (A u).ofLp ⬝ᵥ (hessianMat f (A x + b) *ᵥ (A u).ofLp) := by
  let φ : EuclideanSpace ℝ κ → EuclideanSpace ℝ ι := fun y ↦ A y + b
  have hφ : ContDiff ℝ 2 φ := A.contDiff.add contDiff_const
  have hfφ : fderiv ℝ (fderiv ℝ φ) x = 0 := by
    have hfd : fderiv ℝ φ = fun _ ↦ (A : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι) :=
      funext fun y ↦ (A.hasFDerivAt.add_const b).fderiv
    rw [hfd, fderiv_const_apply]
  have hD : fderiv ℝ φ x = A := (A.hasFDerivAt.add_const b).fderiv
  rw [dotProduct_hessianMat_mulVec, dotProduct_hessianMat_mulVec]
  change fderiv ℝ (fderiv ℝ (f ∘ φ)) x u u = _
  rw [TauCeti.fderiv_fderiv_comp_apply hf.contDiffAt hφ.contDiffAt u u, hD, hfφ]
  simp [φ]

/-- Precomposition with any continuous affine map `x ↦ A x + b` preserves
`IsStronglySelfConcordant` with the same parameter `M`. -/
theorem IsStronglySelfConcordant.comp_affine {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStronglySelfConcordant f M)
    (A : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ ι) :
    IsStronglySelfConcordant (fun x ↦ f (A x + b)) M := by
  have hg2 : ContDiff ℝ 2 (fun x ↦ f (A x + b)) :=
    hf.contDiff.comp (A.contDiff.add contDiff_const)
  refine ⟨hf.pos, hg2, convexOn_comp_affine hf.convexOn A b, fun x y z w ↦ ?_⟩
  have hsymmL : (hessianMat (fun p ↦ f (A p + b)) y - hessianMat (fun p ↦ f (A p + b)) x).IsSymm :=
    (isSymm_hessianMat (hg2.contDiffAt)).sub (isSymm_hessianMat (hg2.contDiffAt))
  have hsymmR : ((M * hessianLocalNorm (fun p ↦ f (A p + b)) z (x - y)) •
      hessianMat (fun p ↦ f (A p + b)) w).IsSymm := (isSymm_hessianMat (hg2.contDiffAt)).smul _
  rw [Matrix.IsSymm.le_iff_dotProduct_mulVec hsymmL hsymmR]
  intro v
  set u : EuclideanSpace ℝ κ := WithLp.toLp 2 v
  have hlo := Matrix.dotProduct_mulVec_le_of_loewner
    (hf.hessianMat_sub_le (A x + b) (A y + b) (A z + b) (A w + b)) (A u).ofLp
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at hlo ⊢
  have hnorm : hessianLocalNorm (fun p ↦ f (A p + b)) z (x - y) =
      hessianLocalNorm f (A z + b) ((A x + b) - (A y + b)) := by
    rw [show (A x + b) - (A y + b) = A (x - y) by rw [map_sub]; abel,
      hessianLocalNorm_def, hessianLocalNorm_def,
      dotProduct_hessianMat_mulVec_comp_affine hf.contDiff]
  rw [← hnorm, ← dotProduct_hessianMat_mulVec_comp_affine hf.contDiff A b x u,
    ← dotProduct_hessianMat_mulVec_comp_affine hf.contDiff A b y u,
    ← dotProduct_hessianMat_mulVec_comp_affine hf.contDiff A b w u] at hlo
  exact hlo

/-- Precomposition with an invertible continuous affine map `x ↦ A x + b` preserves and reflects
`IsStronglySelfConcordant`. -/
theorem isStronglySelfConcordant_comp_equiv_add_iff {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (A : EuclideanSpace ℝ κ ≃L[ℝ] EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ ι) :
    IsStronglySelfConcordant (fun x ↦ f (A x + b)) M ↔ IsStronglySelfConcordant f M := by
  refine ⟨fun hg ↦ ?_, fun hf ↦ hf.comp_affine (A : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι) b⟩
  have hinv : f = fun y ↦ (fun x ↦ f (A x + b)) (A.symm y + (-A.symm b)) := by
    ext y; simp [map_add, map_neg]
  rw [hinv]
  exact hg.comp_affine (A.symm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (-A.symm b)

/-- Precomposition with any continuous affine map `x ↦ A x + b` preserves `IsSelfConcordant` with
the same parameter `Msc`. -/
theorem IsSelfConcordant.comp_affine {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ}
    (hf : IsSelfConcordant f Msc)
    (A : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ ι) :
    IsSelfConcordant (fun x ↦ f (A x + b)) Msc := by
  let g : EuclideanSpace ℝ κ → ℝ := fun x ↦ f (A x + b)
  have hg3 : ContDiff ℝ 3 g := hf.contDiff.comp (A.contDiff.add contDiff_const)
  have hf2 : ContDiff ℝ 2 f := hf.contDiff.of_le (by norm_num)
  refine ⟨hf.nonneg, hg3, convexOn_comp_affine hf.convexOn A b, fun x u ↦ ?_⟩
  have h2eq : (fun t : ℝ ↦ iteratedFDeriv ℝ 2 g (x + t • u) ![u, u]) =
      (fun t : ℝ ↦ iteratedFDeriv ℝ 2 f ((A x + b) + t • A u) ![A u, A u]) := by
    ext t; rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    change fderiv ℝ (fderiv ℝ g) (x + t • u) u u =
      fderiv ℝ (fderiv ℝ f) ((A x + b) + t • A u) (A u) (A u)
    rw [← dotProduct_hessianMat_mulVec, ← dotProduct_hessianMat_mulVec,
      dotProduct_hessianMat_mulVec_comp_affine hf2 A b (x + t • u) u, map_add, map_smul,
      add_right_comm (A x) (t • A u) b]
  have hd_g := hasDerivAt_iteratedFDeriv_two_line hg3 x u
  rw [h2eq] at hd_g
  rw [hd_g.unique (hasDerivAt_iteratedFDeriv_two_line hf.contDiff (A x + b) (A u)),
    dotProduct_hessianMat_mulVec_comp_affine hf2 A b x u]
  exact hf.bound (A x + b) (A u)

/-- Precomposition with an invertible continuous affine map `x ↦ A x + b` preserves and reflects
`IsSelfConcordant`. -/
theorem isSelfConcordant_comp_equiv_add_iff {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ}
    (A : EuclideanSpace ℝ κ ≃L[ℝ] EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ ι) :
    IsSelfConcordant (fun x ↦ f (A x + b)) Msc ↔ IsSelfConcordant f Msc := by
  refine ⟨fun hg ↦ ?_, fun hf ↦ hf.comp_affine (A : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι) b⟩
  have hinv : f = fun y ↦ (fun x ↦ f (A x + b)) (A.symm y + (-A.symm b)) := by
    ext y; simp [map_add, map_neg]
  rw [hinv]
  exact hg.comp_affine (A.symm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (-A.symm b)

end AffineInvariance

section Quadratics

variable {ι : Type*} [Fintype ι]

private noncomputable def matCLM (Q : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (Q *ᵥ x.ofLp)
      map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun r x ↦ by ext i; simp [Matrix.mulVec_smul] }

private lemma inner_matCLM_eq (Q : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    ⟪u, matCLM Q v⟫_ℝ = u.ofLp ⬝ᵥ (Q *ᵥ v.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl

private lemma inner_matCLM_symm {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    (u v : EuclideanSpace ℝ ι) : ⟪u, matCLM Q v⟫_ℝ = ⟪v, matCLM Q u⟫_ℝ := by
  rw [inner_matCLM_eq, inner_matCLM_eq]
  conv_lhs => rw [Matrix.dotProduct_mulVec, ← hQ.eq, Matrix.vecMul_transpose, dotProduct_comm]

private lemma contDiff_quadratic (Q : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (c : ℝ) :
    ContDiff ℝ ⊤
      (fun x : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) + ⟪b, x⟫_ℝ + c) := by
  have heq : (fun x : EuclideanSpace ℝ ι ↦
        (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) + ⟪b, x⟫_ℝ + c) =
      fun x : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ⟪x, matCLM Q x⟫_ℝ + ⟪b, x⟫_ℝ + c := by
    ext x; rw [inner_matCLM_eq]
  rw [heq]
  exact ((contDiff_const.mul (contDiff_id.inner ℝ (matCLM Q).contDiff)).add
    (contDiff_const.inner ℝ contDiff_id)).add contDiff_const

private lemma hasFDerivAt_quadratic {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    (b : EuclideanSpace ℝ ι) (c : ℝ) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt
      (fun y : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * (y.ofLp ⬝ᵥ (Q *ᵥ y.ofLp)) + ⟪b, y⟫_ℝ + c)
      (innerSL ℝ (matCLM Q x + b)) x := by
  have heq : (fun y : EuclideanSpace ℝ ι ↦
        (1 / 2 : ℝ) * (y.ofLp ⬝ᵥ (Q *ᵥ y.ofLp)) + ⟪b, y⟫_ℝ + c) =
      fun y : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ⟪y, matCLM Q y⟫_ℝ + ⟪b, y⟫_ℝ + c := by
    ext y; rw [inner_matCLM_eq]
  rw [heq]
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ ⟪y, matCLM Q y⟫_ℝ)
      (2 • innerSL ℝ (matCLM Q x)) x := by
    refine ((hasFDerivAt_id x).inner ℝ (matCLM Q).hasFDerivAt).congr_fderiv ?_
    ext v
    simp only [fderivInnerCLM_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, id_eq, smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
      innerSL_apply_apply]
    rw [inner_matCLM_symm hQ x v, real_inner_comm v (matCLM Q x)]; ring
  refine (((h1.const_mul (1 / 2 : ℝ)).add (innerSL ℝ b).hasFDerivAt).add_const c).congr_fderiv ?_
  ext v; simp

private lemma gradient_quadratic {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    (b : EuclideanSpace ℝ ι) (c : ℝ) (x : EuclideanSpace ℝ ι) :
    gradient
      (fun y : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * (y.ofLp ⬝ᵥ (Q *ᵥ y.ofLp)) + ⟪b, y⟫_ℝ + c) x =
      matCLM Q x + b :=
  (toDual ℝ (EuclideanSpace ℝ ι)).injective (by
    rw [toDual_gradient, (hasFDerivAt_quadratic hQ b c x).fderiv]; ext v; simp)

/-- Hessian matrix of a symmetric quadratic form `(2⁻¹) xᵀ Q x + ⟪b, x⟫ + c` is `Q`. -/
@[simp] theorem hessianMat_quadratic {Q : Matrix ι ι ℝ} [DecidableEq ι] (hQ : Q.IsSymm)
    (b : EuclideanSpace ℝ ι) (c : ℝ) (x : EuclideanSpace ℝ ι) :
    hessianMat (fun y : EuclideanSpace ℝ ι ↦
      (2⁻¹ : ℝ) * (y.ofLp ⬝ᵥ (Q *ᵥ y.ofLp)) + ⟪b, y⟫_ℝ + c) x = Q := by
  have hop : TauCeti.hessianOperator
      (fun y : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * (y.ofLp ⬝ᵥ (Q *ᵥ y.ofLp)) + ⟪b, y⟫_ℝ + c) x =
      matCLM Q := by
    rw [← TauCeti.fderiv_gradient, funext (gradient_quadratic hQ b c)]
    exact ((matCLM Q).hasFDerivAt.add_const b).fderiv
  ext i j
  rw [hessianMat_apply, ← TauCeti.inner_hessianOperator_left]
  simp only [one_div] at hop
  rw [hop, real_inner_comm, inner_matCLM_eq]
  simp [Matrix.mulVec_single]

/-- Hessian matrix of a symmetric quadratic form `(1 / 2) xᵀ Q x + ⟪b, x⟫ + c` is `Q`. -/
theorem hessianMat_quadratic_one_div {Q : Matrix ι ι ℝ} [DecidableEq ι] (hQ : Q.IsSymm)
    (b : EuclideanSpace ℝ ι) (c : ℝ) (x : EuclideanSpace ℝ ι) :
    hessianMat (fun y : EuclideanSpace ℝ ι ↦
      (1 / 2 : ℝ) * (y.ofLp ⬝ᵥ (Q *ᵥ y.ofLp)) + ⟪b, y⟫_ℝ + c) x = Q := by
  simpa only [one_div] using hessianMat_quadratic hQ b c x

/-- A quadratic function `(1 / 2) xᵀ Q x + ⟪b, x⟫ + c` with positive-definite matrix `Q` is
strictly convex on `Set.univ`. -/
theorem strictConvexOn_quadratic_of_posDef {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
    (b : EuclideanSpace ℝ ι) (c : ℝ) :
    StrictConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) + ⟪b, x⟫_ℝ + c) := by
  classical
  refine strictConvexOn_univ_of_posDef_hessianMat ((contDiff_quadratic Q b c).of_le le_top)
    fun x ↦ ?_
  rw [hessianMat_quadratic_one_div (Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian) b c x]
  exact hQ

/-- Every positive-semidefinite quadratic function `(1 / 2) xᵀ Q x + ⟪b, x⟫ + c` is
`M`-strongly self-concordant for every `M > 0`. -/
theorem isStronglySelfConcordant_quadratic {Q : Matrix ι ι ℝ} [DecidableEq ι]
    (hQ : Q.PosSemidef) (b : EuclideanSpace ℝ ι) (c : ℝ) {M : ℝ} (hM : 0 < M) :
    IsStronglySelfConcordant
      (fun x : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) + ⟪b, x⟫_ℝ + c) M := by
  have hQ_symm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian
  let q : EuclideanSpace ℝ ι → ℝ :=
    fun x ↦ (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) + ⟪b, x⟫_ℝ + c
  have hq2 : ContDiff ℝ 2 q := (contDiff_quadratic Q b c).of_le le_top
  have hconv : ConvexOn ℝ Set.univ q := by
    refine TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ
      (fun x _ ↦ hq2.differentiable (by norm_num) x)
      (fun x _ ↦ by
        rw [funext (gradient_quadratic hQ_symm b c)]; exact (matCLM Q).hasFDerivAt.add_const b)
      (fun _ _ v ↦ by
        rw [real_inner_comm, inner_matCLM_eq]
        simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg v.ofLp)
  refine ⟨hM, hq2, hconv, fun x y z w ↦ ?_⟩
  simp only [hessianMat_quadratic_one_div hQ_symm b c, sub_self, Matrix.nonneg_iff_posSemidef]
  exact hQ.smul (mul_nonneg hM.le (hessianLocalNorm_nonneg q z (x - y)))

/-- Every positive-semidefinite quadratic function `(1 / 2) xᵀ Q x + ⟪b, x⟫ + c` is
`0`-self-concordant. -/
theorem isSelfConcordant_quadratic {Q : Matrix ι ι ℝ} [DecidableEq ι]
    (hQ : Q.PosSemidef) (b : EuclideanSpace ℝ ι) (c : ℝ) :
    IsSelfConcordant
      (fun x : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) + ⟪b, x⟫_ℝ + c) 0 := by
  have hQ_symm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian
  let q : EuclideanSpace ℝ ι → ℝ :=
    fun x ↦ (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) + ⟪b, x⟫_ℝ + c
  have hq3 : ContDiff ℝ 3 q := (contDiff_quadratic Q b c).of_le le_top
  refine ⟨le_rfl, hq3, (isStronglySelfConcordant_quadratic hQ b c one_pos).convexOn, fun x u ↦ ?_⟩
  let L : EuclideanSpace ℝ ι →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] ℝ) :=
    (innerSL ℝ : EuclideanSpace ℝ ι →L[ℝ] _).comp (matCLM Q)
  have hf1 : fderiv ℝ q = fun y ↦ innerSL ℝ (matCLM Q y + b) :=
    funext fun y ↦ (hasFDerivAt_quadratic hQ_symm b c y).fderiv
  have h2 : iteratedFDeriv ℝ 2 q = fun _ ↦ iteratedFDeriv ℝ 2 q 0 := by
    have hfd : ∀ z, fderiv ℝ (fderiv ℝ q) z = L := fun z ↦ by
      rw [hf1]
      exact ((innerSL ℝ : EuclideanSpace ℝ ι →L[ℝ] _).hasFDerivAt.comp z
        ((matCLM Q).hasFDerivAt.add_const b)).fderiv
    ext y v; simp only [iteratedFDeriv_two_apply, hfd]
  have h3 : iteratedFDeriv ℝ 3 q x = 0 := by
    ext m; rw [iteratedFDeriv_succ_apply_left, h2, fderiv_const_apply]; simp
  change |iteratedFDeriv ℝ 3 q x ![u, u, u]| ≤ _
  rw [h3]; simp

end Quadratics

/-! ### 2. Rodomanov–Nesterov Hessian and Average-Hessian Sandwiches -/

section RodomanovSandwiches

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inv_one_add_sub_tangent_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 / (1 + b) - (a - b) / (1 + b) ^ 2 ≤ 1 / (1 + a) := by
  have h1a : 0 < 1 + a := by linarith
  have h1b : 0 < 1 + b := by linarith
  rw [← sub_nonneg, show 1 / (1 + a) - (1 / (1 + b) - (a - b) / (1 + b) ^ 2) =
      (b - a) ^ 2 / ((1 + a) * (1 + b) ^ 2) by field_simp [h1a.ne', h1b.ne']; ring]
  positivity

private lemma posDef_inv_smul {A : Matrix ι ι ℝ} {c : ℝ} (hA : A.PosDef) (hc : c ≠ 0) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  let _ : Invertible c := invertibleOfNonzero hc
  rw [Matrix.inv_smul A c ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), invOf_eq_inv]

private lemma averageHessianMat_lower_aux {f : EuclideanSpace ℝ ι → ℝ} (hf2 : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) (x y w₀ : EuclideanSpace ℝ ι) {M r : ℝ} (hr : 0 ≤ r)
    (hM : 0 ≤ M) {a g : ℝ → ℝ} (ha_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ a t)
    (ha_sub : ∀ t ∈ Icc (0 : ℝ) 1, a t - M * r / 2 = M * r * g t) (hg_cont : Continuous g)
    (hg_int : ∫ t in (0 : ℝ)..1, g t = 0)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, (1 / (1 + a t)) • hessianMat f w₀ ≤
      hessianMat f (x + t • (y - x))) :
    (1 / (1 + M * r / 2)) • hessianMat f w₀ ≤ averageHessianMat f x y := by
  set b : ℝ := M * r / 2
  have hb : 0 ≤ b := mul_nonneg (mul_nonneg hM hr) (by norm_num)
  have hpsd : (hessianMat f w₀).PosSemidef := posSemidef_hessianMat hf2 hconv w₀
  let A : ℝ → Matrix ι ι ℝ := fun t ↦ (1 / (1 + b) - (M * r / (1 + b) ^ 2) * g t) • hessianMat f w₀
  have hA_cont : ContinuousOn A (uIcc 0 1) :=
    ((continuous_const.sub (continuous_const.mul hg_cont)).smul continuous_const).continuousOn
  have hB_cont : ContinuousOn (fun t : ℝ ↦ hessianMat f (x + t • (y - x))) (uIcc 0 1) :=
    ((continuous_hessianMat hf2).comp
      (by fun_prop : Continuous fun t : ℝ ↦ x + t • (y - x))).continuousOn
  have hAB : ∀ t ∈ Icc (0 : ℝ) 1, A t ≤ hessianMat f (x + t • (y - x)) := fun t ht ↦ by
    have hdiff : 1 / (1 + b) - (M * r / (1 + b) ^ 2) * g t ≤ 1 / (1 + a t) := by
      rw [show (M * r / (1 + b) ^ 2) * g t = (M * r * g t) / (1 + b) ^ 2 by ring]
      dsimp [b]
      rw [← ha_sub t ht]
      exact inv_one_add_sub_tangent_le (ha_nn t ht) hb
    have hle1 : A t ≤ (1 / (1 + a t)) • hessianMat f w₀ := by
      rw [Matrix.le_iff, ← sub_smul]; exact hpsd.smul (sub_nonneg.mpr hdiff)
    exact hle1.trans (hbound t ht)
  have hint := Matrix.intervalIntegral_mono_loewner hA_cont hB_cont hAB
  have hsc_int : (∫ t in (0 : ℝ)..1, (1 / (1 + b) - (M * r / (1 + b) ^ 2) * g t)) =
      1 / (1 + b) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((hg_cont.intervalIntegrable (μ := volume) 0 1).const_mul _),
      intervalIntegral.integral_const_mul, hg_int, mul_zero, sub_zero]
    simp
  dsimp [A] at hint
  rwa [intervalIntegral.integral_smul_const, hsc_int, ← averageHessianMat_def] at hint

private lemma averageHessianMat_upper_aux {f : EuclideanSpace ℝ ι → ℝ} (hf2 : ContDiff ℝ 2 f)
    (x y w₀ : EuclideanSpace ℝ ι) {c : ℝ} {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_int : ∫ t in (0 : ℝ)..1, g t = c)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, hessianMat f (x + t • (y - x)) ≤ g t • hessianMat f w₀) :
    averageHessianMat f x y ≤ c • hessianMat f w₀ := by
  have hA_cont : ContinuousOn (fun t : ℝ ↦ hessianMat f (x + t • (y - x))) (uIcc 0 1) :=
    ((continuous_hessianMat hf2).comp
      (by fun_prop : Continuous fun t : ℝ ↦ x + t • (y - x))).continuousOn
  have hB_cont : ContinuousOn (fun t : ℝ ↦ g t • hessianMat f w₀) (uIcc 0 1) :=
    (hg_cont.smul continuous_const).continuousOn
  have hint := Matrix.intervalIntegral_mono_loewner hA_cont hB_cont hbound
  rwa [intervalIntegral.integral_smul_const, hg_int, ← averageHessianMat_def] at hint

/-- Global pointwise Hessian lower bound (Rodomanov–Nesterov):
`(1 / (1 + M ‖y - x‖_x)) ∇²f(x) ≤ ∇²f(y)`. -/
theorem IsStronglySelfConcordant.hessianMat_lower {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStronglySelfConcordant f M) (x y : EuclideanSpace ℝ ι) :
    (1 / (1 + M * hessianLocalNorm f x (y - x))) • hessianMat f x ≤ hessianMat f y := by
  have h := hf.hessianMat_sub_le y x x y
  have hle : hessianMat f x ≤ (1 + M * hessianLocalNorm f x (y - x)) • hessianMat f y := by
    have h1 := add_le_add_right h (hessianMat f y)
    rw [add_sub_cancel] at h1
    refine h1.trans_eq ?_
    rw [add_smul, one_smul, add_comm]
  have hc : 0 < 1 + M * hessianLocalNorm f x (y - x) := by
    have := hf.pos; have := hessianLocalNorm_nonneg f x (y - x); positivity
  have hscaled := smul_le_smul_of_nonneg_left hle
    (by positivity : 0 ≤ 1 / (1 + M * hessianLocalNorm f x (y - x)))
  rwa [smul_smul, one_div_mul_cancel hc.ne', one_smul] at hscaled

/-- Global pointwise Hessian upper bound (Rodomanov–Nesterov):
`∇²f(y) ≤ (1 + M ‖y - x‖_x) ∇²f(x)`. -/
theorem IsStronglySelfConcordant.hessianMat_upper {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStronglySelfConcordant f M) (x y : EuclideanSpace ℝ ι) :
    hessianMat f y ≤ (1 + M * hessianLocalNorm f x (y - x)) • hessianMat f x := by
  have h := hf.hessianMat_sub_le x y x x
  rw [hessianLocalNorm_sub_comm f x x y] at h
  have h1 := add_le_add_right h (hessianMat f x)
  rw [add_sub_cancel] at h1
  refine h1.trans_eq ?_
  rw [add_smul, one_smul, add_comm]

/-- Global segment-averaged Hessian lower bound relative to the left endpoint:
`(1 / (1 + M ‖y - x‖_x / 2)) ∇²f(x) ≤ G(x, y)`. -/
theorem IsStronglySelfConcordant.averageHessianMat_lower_left {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStronglySelfConcordant f M) (x y : EuclideanSpace ℝ ι) :
    (1 / (1 + M * hessianLocalNorm f x (y - x) / 2)) • hessianMat f x ≤
      averageHessianMat f x y := by
  set r : ℝ := hessianLocalNorm f x (y - x)
  refine averageHessianMat_lower_aux hf.contDiff hf.convexOn x y x
    (hessianLocalNorm_nonneg f x (y - x)) hf.pos.le
    (a := fun t ↦ t * M * r) (g := fun t ↦ t - 1 / 2)
    (fun t ht ↦ mul_nonneg (mul_nonneg ht.1 hf.pos.le) (hessianLocalNorm_nonneg f x (y - x)))
    (fun t _ ↦ by ring) (by fun_prop) ?_ fun t ht ↦ ?_
  · rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun t : ℝ ↦ t).intervalIntegrable
      (μ := volume) 0 1) intervalIntegrable_const]
    simp only [integral_id, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
    norm_num
  · have hlow := hf.hessianMat_lower x (x + t • (y - x))
    rw [add_sub_cancel_left, hessianLocalNorm_smul, abs_of_nonneg ht.1] at hlow
    simpa only [mul_assoc, mul_left_comm] using hlow

/-- Global segment-averaged Hessian upper bound relative to the left endpoint:
`G(x, y) ≤ (1 + M ‖y - x‖_x / 2) ∇²f(x)`. -/
theorem IsStronglySelfConcordant.averageHessianMat_upper_left {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStronglySelfConcordant f M) (x y : EuclideanSpace ℝ ι) :
    averageHessianMat f x y ≤
      (1 + M * hessianLocalNorm f x (y - x) / 2) • hessianMat f x := by
  set r : ℝ := hessianLocalNorm f x (y - x)
  refine averageHessianMat_upper_aux hf.contDiff x y x (g := fun t ↦ 1 + t * (M * r))
    (by fun_prop) ?_ fun t ht ↦ ?_
  · rw [intervalIntegral.integral_add intervalIntegrable_const
      (((by fun_prop : Continuous fun t : ℝ ↦ t).intervalIntegrable (μ := volume) 0 1).mul_const
        _),
      intervalIntegral.integral_mul_const, integral_id]
    simp; ring
  · have hup := hf.hessianMat_upper x (x + t • (y - x))
    rw [add_sub_cancel_left, hessianLocalNorm_smul, abs_of_nonneg ht.1] at hup
    simpa only [r, mul_assoc, mul_left_comm] using hup

/-- Global segment-averaged Hessian lower bound relative to the right endpoint:
`(1 / (1 + M ‖y - x‖_x / 2)) ∇²f(y) ≤ G(x, y)`. -/
theorem IsStronglySelfConcordant.averageHessianMat_lower_right {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStronglySelfConcordant f M) (x y : EuclideanSpace ℝ ι) :
    (1 / (1 + M * hessianLocalNorm f x (y - x) / 2)) • hessianMat f y ≤
      averageHessianMat f x y := by
  set r : ℝ := hessianLocalNorm f x (y - x)
  refine averageHessianMat_lower_aux hf.contDiff hf.convexOn x y y
    (hessianLocalNorm_nonneg f x (y - x)) hf.pos.le
    (a := fun t ↦ (1 - t) * M * r) (g := fun t ↦ 1 / 2 - t)
    (fun t ht ↦ mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hf.pos.le)
      (hessianLocalNorm_nonneg f x (y - x)))
    (fun t _ ↦ by ring) (by fun_prop) ?_ fun t ht ↦ ?_
  · rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun t : ℝ ↦ t).intervalIntegrable (μ := volume) 0 1)]
    simp only [integral_id, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
    norm_num
  · have hlow := hf.hessianMat_sub_le (x + t • (y - x)) y x (x + t • (y - x))
    have hsub : y - (x + t • (y - x)) = (1 - t) • (y - x) := by module
    rw [hessianLocalNorm_sub_comm f x _ y, hsub, hessianLocalNorm_smul,
      abs_of_nonneg (sub_nonneg.mpr ht.2)] at hlow
    have hle_mat : hessianMat f y ≤ (1 + (1 - t) * M * r) • hessianMat f (x + t • (y - x)) := by
      have h1 := add_le_add_right hlow (hessianMat f (x + t • (y - x)))
      rw [add_sub_cancel] at h1
      refine h1.trans_eq ?_
      rw [add_smul, one_smul]; simp only [r, mul_assoc, mul_left_comm]
    have hpos : 0 < 1 + (1 - t) * M * r := by
      have := hf.pos; have := sub_nonneg.mpr ht.2
      have := hessianLocalNorm_nonneg f x (y - x); positivity
    have hs := smul_le_smul_of_nonneg_left hle_mat (div_nonneg zero_le_one hpos.le)
    rwa [smul_smul, one_div_mul_cancel hpos.ne', one_smul] at hs

/-- Global segment-averaged Hessian upper bound relative to the right endpoint:
`G(x, y) ≤ (1 + M ‖y - x‖_x / 2) ∇²f(y)`. -/
theorem IsStronglySelfConcordant.averageHessianMat_upper_right {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStronglySelfConcordant f M) (x y : EuclideanSpace ℝ ι) :
    averageHessianMat f x y ≤
      (1 + M * hessianLocalNorm f x (y - x) / 2) • hessianMat f y := by
  set r : ℝ := hessianLocalNorm f x (y - x)
  refine averageHessianMat_upper_aux hf.contDiff x y y (g := fun t ↦ 1 + (1 - t) * (M * r))
    (by fun_prop) ?_ fun t ht ↦ ?_
  · rw [intervalIntegral.integral_add intervalIntegrable_const
      (((by fun_prop : Continuous fun t : ℝ ↦ 1 - t).intervalIntegrable (μ := volume) 0 1).mul_const
        _),
      intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub intervalIntegrable_const
        ((by fun_prop : Continuous fun t : ℝ ↦ t).intervalIntegrable (μ := volume) 0 1),
      integral_id]
    simp; ring
  · have hup := hf.hessianMat_sub_le y (x + t • (y - x)) x y
    have hsub : y - (x + t • (y - x)) = (1 - t) • (y - x) := by module
    rw [hsub, hessianLocalNorm_smul, abs_of_nonneg (sub_nonneg.mpr ht.2)] at hup
    have h1 := add_le_add_right hup (hessianMat f y)
    rw [add_sub_cancel] at h1
    refine h1.trans_eq ?_
    rw [add_smul, one_smul]; simp only [r, mul_left_comm]

/-- Under strict convexity, the segment-averaged Hessian `averageHessianMat f x y` of a strongly
self-concordant function is positive definite for all `x, y`. -/
theorem IsStronglySelfConcordant.posDef_averageHessianMat {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStronglySelfConcordant f M) (hstrict : StrictConvexOn ℝ Set.univ f)
    (x y : EuclideanSpace ℝ ι) : (averageHessianMat f x y).PosDef := by
  have hc : 0 < 1 / (1 + M * hessianLocalNorm f x (y - x) / 2) := by
    have := hf.pos; have := hessianLocalNorm_nonneg f x (y - x); positivity
  have hbase := (hf.posDef_hessianMat hstrict x).smul hc
  simpa only [add_sub_cancel] using
    hbase.add_posSemidef (Matrix.le_iff.mp (hf.averageHessianMat_lower_left x y))

/-- Inverse pointwise Hessian upper bound: `∇²f(y)⁻¹ ≤ (1 + M ‖y - x‖_x) ∇²f(x)⁻¹`. -/
theorem IsStronglySelfConcordant.hessianMat_inv_upper {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStronglySelfConcordant f M) (hstrict : StrictConvexOn ℝ Set.univ f)
    (x y : EuclideanSpace ℝ ι) :
    (hessianMat f y)⁻¹ ≤ (1 + M * hessianLocalNorm f x (y - x)) • (hessianMat f x)⁻¹ := by
  set c : ℝ := 1 + M * hessianLocalNorm f x (y - x)
  have hc : 0 < c := by have := hf.pos; have := hessianLocalNorm_nonneg f x (y - x); positivity
  have hHx := hf.posDef_hessianMat hstrict x
  have hinv := (hHx.smul (inv_pos.mpr hc)).inv_le_inv
    (by simpa only [one_div] using hf.hessianMat_lower x y)
  rwa [posDef_inv_smul hHx (inv_ne_zero hc.ne'), inv_inv] at hinv

/-- Inverse pointwise Hessian lower bound: `(1 / (1 + M ‖y - x‖_x)) ∇²f(x)⁻¹ ≤ ∇²f(y)⁻¹`. -/
theorem IsStronglySelfConcordant.hessianMat_inv_lower {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStronglySelfConcordant f M) (hstrict : StrictConvexOn ℝ Set.univ f)
    (x y : EuclideanSpace ℝ ι) :
    (1 / (1 + M * hessianLocalNorm f x (y - x))) • (hessianMat f x)⁻¹ ≤ (hessianMat f y)⁻¹ := by
  set c : ℝ := 1 + M * hessianLocalNorm f x (y - x)
  have hc : 0 < c := by have := hf.pos; have := hessianLocalNorm_nonneg f x (y - x); positivity
  have hHx := hf.posDef_hessianMat hstrict x
  have hinv := (hf.posDef_hessianMat hstrict y).inv_le_inv (hf.hessianMat_upper x y)
  rwa [posDef_inv_smul hHx hc.ne', ← one_div] at hinv

/-- Inverse segment-averaged Hessian comparison relative to the right endpoint:
`∇²f(y)⁻¹ ≤ (1 + M ‖y - x‖_x / 2) G(x, y)⁻¹`. -/
theorem IsStronglySelfConcordant.hessianMat_inv_le_averageHessianMat_inv
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStronglySelfConcordant f M)
    (hstrict : StrictConvexOn ℝ Set.univ f) (x y : EuclideanSpace ℝ ι) :
    (hessianMat f y)⁻¹ ≤
      (1 + M * hessianLocalNorm f x (y - x) / 2) • (averageHessianMat f x y)⁻¹ := by
  set c : ℝ := 1 + M * hessianLocalNorm f x (y - x) / 2
  have hc : 0 < c := by have := hf.pos; have := hessianLocalNorm_nonneg f x (y - x); positivity
  have hG := hf.posDef_averageHessianMat hstrict x y
  have hle : c⁻¹ • averageHessianMat f x y ≤ hessianMat f y := by
    have hs := smul_le_smul_of_nonneg_left
      (hf.averageHessianMat_upper_right x y) (inv_nonneg.mpr hc.le)
    rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hs
  have hinv := (hG.smul (inv_pos.mpr hc)).inv_le_inv hle
  rwa [posDef_inv_smul hG (inv_ne_zero hc.ne'), inv_inv] at hinv

/-- Inverse segment-averaged Hessian comparison relative to the left endpoint:
`G(x, y)⁻¹ ≤ (1 + M ‖y - x‖_x / 2) ∇²f(x)⁻¹`. -/
theorem IsStronglySelfConcordant.averageHessianMat_inv_le_hessianMat_inv
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStronglySelfConcordant f M)
    (hstrict : StrictConvexOn ℝ Set.univ f) (x y : EuclideanSpace ℝ ι) :
    (averageHessianMat f x y)⁻¹ ≤
      (1 + M * hessianLocalNorm f x (y - x) / 2) • (hessianMat f x)⁻¹ := by
  set c : ℝ := 1 + M * hessianLocalNorm f x (y - x) / 2
  have hc : 0 < c := by have := hf.pos; have := hessianLocalNorm_nonneg f x (y - x); positivity
  have hHx := hf.posDef_hessianMat hstrict x
  have hinv := (hHx.smul (inv_pos.mpr hc)).inv_le_inv
    (by simpa only [one_div] using hf.averageHessianMat_lower_left x y)
  rwa [posDef_inv_smul hHx (inv_ne_zero hc.ne'), inv_inv] at hinv

end RodomanovSandwiches

/-! ### 3. Direct $C^2$ Damped Newton Decrease -/

section DampedNewtonDecrease

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Positive definiteness of the Hessian at any damped Newton iterate of a strictly convex strongly
self-concordant function. -/
theorem IsStronglySelfConcordant.posDef_dampedNewtonStep {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStronglySelfConcordant f M) (hstrict : StrictConvexOn ℝ Set.univ f)
    (α : ℝ) (x : EuclideanSpace ℝ ι) :
    (hessianMat f (dampedNewtonStep f α x)).PosDef :=
  hf.posDef_hessianMat hstrict (dampedNewtonStep f α x)

/-- Rational lower bound for the direct `C²` damped Newton step with `α = M λ(x)`:
`f x - f x⁺ ≥ τ² (3 + 8 τ + 6 τ²) / (6 M² (1 + τ)³)` where `τ = M λ(x)`. -/
theorem IsStronglySelfConcordant.dampedNewtonStep_decrease_rational
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStronglySelfConcordant f M)
    (hstrict : StrictConvexOn ℝ Set.univ f) (x : EuclideanSpace ℝ ι) :
    let τ : ℝ := M * newtonDecrement f x
    f x - f (dampedNewtonStep f τ x) ≥
      τ ^ 2 * (3 + 8 * τ + 6 * τ ^ 2) / (6 * M ^ 2 * (1 + τ) ^ 3) := by
  intro τ
  set lam : ℝ := newtonDecrement f x
  set d : EuclideanSpace ℝ ι := dampedNewtonDir f τ x
  set xPlus : EuclideanSpace ℝ ι := dampedNewtonStep f τ x
  have hlam : 0 ≤ lam := newtonDecrement_nonneg f x
  have hτ : 0 ≤ τ := mul_nonneg hf.pos.le hlam
  have h1τ : 0 < 1 + τ := by linarith
  have hHx : (hessianMat f x).PosDef := hf.posDef_hessianMat hstrict x
  set r : ℝ := hessianLocalNorm f x d
  have hr_eq : r = lam / (1 + τ) := hessianLocalNorm_dampedNewtonDir (by linarith) hHx
  have hinner : ⟪gradient f x, d⟫_ℝ = -(lam ^ 2) / (1 + τ) :=
    inner_gradient_dampedNewtonDir hHx
  have htay : Convex.taylorRemainder f xPlus x =
      ∫ s in (0 : ℝ)..1, (1 - s) • fderiv ℝ (fderiv ℝ f) (x + s • d) d d := by
    have h := Convex.taylorRemainder_eq_integral_fderiv_fderiv isOpen_univ hf.contDiff.contDiffOn
      (subset_univ (segment ℝ x xPlus))
    simpa only [xPlus, dampedNewtonStep_sub_self] using h
  have hfderiv_eq : fderiv ℝ f x d = ⟪gradient f x, d⟫_ℝ := by
    rw [(hf.contDiff.differentiable (by norm_num) x).hasGradientAt.hasFDerivAt.fderiv,
      toDual_apply_apply]
  have hrem_eq : Convex.taylorRemainder f xPlus x = f xPlus - f x - ⟪gradient f x, d⟫_ℝ := by
    rw [Convex.taylorRemainder_def, dampedNewtonStep_sub_self, hfderiv_eq]
  have hint_le :
      (∫ s in (0 : ℝ)..1, (1 - s) • fderiv ℝ (fderiv ℝ f) (x + s • d) d d) ≤
        r ^ 2 * (1 / 2 + M * r / 6) := by
    have hcd2 : Continuous (fderiv ℝ (fderiv ℝ f)) :=
      ((hf.contDiff.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) le_rfl).continuous
    have hcontL : Continuous fun s : ℝ ↦ (1 - s) • fderiv ℝ (fderiv ℝ f) (x + s • d) d d :=
      (continuous_const.sub continuous_id).smul
        ((ContinuousLinearMap.apply ℝ ℝ d).continuous.comp
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι →L[ℝ] ℝ) d).continuous.comp
            (hcd2.comp (by fun_prop))))
    have hpt : ∀ s ∈ Icc (0 : ℝ) 1,
        (1 - s) • fderiv ℝ (fderiv ℝ f) (x + s • d) d d ≤
          (1 - s) * (1 + s * M * r) * r ^ 2 := fun s hs ↦ by
      have hup := Matrix.dotProduct_mulVec_le_of_loewner (hf.hessianMat_upper x (x + s • d)) d.ofLp
      rw [add_sub_cancel_left, hessianLocalNorm_smul, abs_of_nonneg hs.1,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        ← sq_hessianLocalNorm_of_posSemidef hHx.posSemidef d] at hup
      rw [smul_eq_mul, ← dotProduct_hessianMat_mulVec]
      nlinarith [sub_nonneg.mpr hs.2]
    have hmono := intervalIntegral.integral_mono_on zero_le_one
      (hcontL.intervalIntegrable (μ := volume) 0 1)
      ((by fun_prop : Continuous fun s : ℝ ↦
        (1 - s) * (1 + s * M * r) * r ^ 2).intervalIntegrable (μ := volume) 0 1) hpt
    have hrhs_val : (∫ s in (0 : ℝ)..1, (1 - s) * (1 + s * M * r) * r ^ 2) =
        r ^ 2 * (1 / 2 + M * r / 6) := by
      rw [show (fun s : ℝ ↦ (1 - s) * (1 + s * M * r) * r ^ 2) =
          fun s : ℝ ↦ (1 + (M * r - 1) * s - M * r * s ^ 2) * r ^ 2 from by ext s; ring,
        intervalIntegral.integral_mul_const]
      have hint0 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
      rw [intervalIntegral.integral_sub
        (hint0.add (((by fun_prop : Continuous fun s : ℝ ↦ s).intervalIntegrable 0 1).const_mul _))
        (((by fun_prop : Continuous fun s : ℝ ↦ s ^ 2).intervalIntegrable 0 1).const_mul _),
        intervalIntegral.integral_add hint0
          (((by fun_prop : Continuous fun s : ℝ ↦ s).intervalIntegrable 0 1).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_id, integral_pow]
      norm_num; ring
    exact hmono.trans_eq hrhs_val
  have hdec : f x - f xPlus ≥ lam ^ 2 / (1 + τ) - r ^ 2 * (1 / 2 + M * r / 6) := by
    rw [htay] at hrem_eq; rw [neg_div] at hinner; linarith [hrem_eq, hinner, hint_le]
  have hid : lam ^ 2 / (1 + τ) - r ^ 2 * (1 / 2 + M * r / 6) =
      τ ^ 2 * (3 + 8 * τ + 6 * τ ^ 2) / (6 * M ^ 2 * (1 + τ) ^ 3) := by
    rw [hr_eq, show lam = τ / M by dsimp [τ, lam]; field_simp [hf.pos.ne']]
    field_simp [hf.pos.ne', h1τ.ne']; ring
  rwa [hid] at hdec

private noncomputable def dampedGap (u : ℝ) : ℝ :=
  u ^ 2 * (3 + 8 * u + 6 * u ^ 2) / (6 * (1 + u) ^ 3) - (1 / 4 : ℝ) * Conic.nesterovOmega (2 * u)

private lemma dampedGap_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ dampedGap u := by
  have h0 : dampedGap 0 = 0 := by simp [dampedGap]
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt dampedGap
      (t ^ 2 * (3 + 10 * t + 10 * t ^ 2 + 2 * t ^ 3) / (2 * (1 + t) ^ 4 * (1 + 2 * t))) t :=
    fun t (ht : 0 ≤ t) ↦ by
      have h1t : 1 + t ≠ 0 := by linarith
      have h12t : 1 + 2 * t ≠ 0 := by linarith
      have hnum : HasDerivAt (fun s : ℝ ↦ s ^ 2 * (3 + 8 * s + 6 * s ^ 2))
          (6 * t + 24 * t ^ 2 + 24 * t ^ 3) t := by
        have hp1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
        have hp2 : HasDerivAt (fun s : ℝ ↦ 3 + 8 * s + 6 * s ^ 2) (8 + 12 * t) t := by
          have ha : HasDerivAt (fun s : ℝ ↦ 3 + 8 * s) 8 t := by
            simpa using (hasDerivAt_const t (3 : ℝ)).fun_add ((hasDerivAt_id t).const_mul 8)
          have hb : HasDerivAt (fun s : ℝ ↦ 6 * s ^ 2) (12 * t) t := by
            convert (hasDerivAt_pow 2 t).const_mul 6 using 1; ring
          exact ha.fun_add hb
        convert hp1.fun_mul hp2 using 1; ring
      have hden : HasDerivAt (fun s : ℝ ↦ 6 * (1 + s) ^ 3) (18 * (1 + t) ^ 2) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
        convert (h1.pow 3).const_mul 6 using 1; ring
      have hω : HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * Conic.nesterovOmega (2 * s))
          (t / (1 + 2 * t)) t := by
        have hc := ((Conic.hasDerivAt_nesterovOmega (by linarith : -1 < 2 * t)).comp t
          (by simpa using (hasDerivAt_id t).const_mul 2)).const_mul (1 / 4 : ℝ)
        refine hc.congr_deriv ?_; field_simp [h12t]; ring
      change HasDerivAt (fun s : ℝ ↦ s ^ 2 * (3 + 8 * s + 6 * s ^ 2) / (6 * (1 + s) ^ 3) -
          (1 / 4 : ℝ) * Conic.nesterovOmega (2 * s)) _ t
      refine ((hnum.fun_div hden (by positivity)).fun_sub hω).congr_deriv ?_
      field_simp [h1t, h12t]; ring
  have hmono : MonotoneOn dampedGap (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ by have ht0 : 0 ≤ t := (interior_subset ht : 0 ≤ t); positivity)
  simpa [h0] using hmono (le_refl (0 : ℝ)) hu hu

/-- Direct `C²` damped Newton decrease for strongly self-concordant functions (without `C³`
regularity):
`f x - f (dampedNewtonStep f (M * newtonDecrement f x) x) ≥ (1 / (4 * M ^ 2)) * ω(2 M λ(x))`. -/
theorem IsStronglySelfConcordant.dampedNewtonStep_decrease {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStronglySelfConcordant f M) (hstrict : StrictConvexOn ℝ Set.univ f)
    (x : EuclideanSpace ℝ ι) :
    f x - f (dampedNewtonStep f (M * newtonDecrement f x) x) ≥
      (1 / (4 * M ^ 2)) * Conic.nesterovOmega (2 * M * newtonDecrement f x) := by
  set τ : ℝ := M * newtonDecrement f x
  have hgap := dampedGap_nonneg (mul_nonneg hf.pos.le (newtonDecrement_nonneg f x))
  dsimp [dampedGap] at hgap
  have hM2 : 0 < M ^ 2 := sq_pos_of_pos hf.pos
  have hdiv : (1 / (4 * M ^ 2)) * Conic.nesterovOmega (2 * τ) ≤
      τ ^ 2 * (3 + 8 * τ + 6 * τ ^ 2) / (6 * M ^ 2 * (1 + τ) ^ 3) := by
    have hmul := div_le_div_of_nonneg_right (show (1 / 4 : ℝ) * Conic.nesterovOmega (2 * τ) ≤
      τ ^ 2 * (3 + 8 * τ + 6 * τ ^ 2) / (6 * (1 + τ) ^ 3) by linarith) hM2.le
    refine hmul.trans_eq' ?_ |>.trans (le_of_eq ?_)
    · field_simp [hM2.ne']
    · field_simp [hM2.ne']
  have hrat := hf.dampedNewtonStep_decrease_rational hstrict x
  dsimp only at hrat
  rw [mul_assoc 2 M (newtonDecrement f x)]
  exact hdiv.trans hrat

end DampedNewtonDecrease

/-! ### 4. Concrete Two-Dimensional Non-Diagonal Witness -/

section Witnesses

/-- Non-diagonal `2 × 2` symmetric positive-definite matrix `[[2, 1], [1, 2]]`. -/
@[expose]
noncomputable def nonDiagMat2D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]

theorem nonDiagMat2D_def : nonDiagMat2D = Matrix.of ![![2, 1], ![1, 2]] := rfl

/-- The matrix `nonDiagMat2D` is symmetric positive definite. -/
theorem posDef_nonDiagMat2D : nonDiagMat2D.PosDef := by
  have hsymm : nonDiagMat2D.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [nonDiagMat2D_def]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hsymm)
    fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (nonDiagMat2D *ᵥ x) = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
    rw [star_trivial]; simp [dotProduct, Matrix.mulVec, nonDiagMat2D_def, Fin.sum_univ_two]; ring
  rw [hquad]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h; exact hx (funext fun i ↦ by fin_cases i <;> simp [h])
  rcases hne with h0 | h1
  · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0; positivity
  · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1; positivity

/-- Non-diagonal positive-definite quadratic benchmark `(1 / 2) xᵀ [[2, 1], [1, 2]] x` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
noncomputable def nonDiagQuad2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (nonDiagMat2D *ᵥ x.ofLp))

theorem nonDiagQuad2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    nonDiagQuad2D x = (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (nonDiagMat2D *ᵥ x.ofLp)) := rfl

/-- `nonDiagQuad2D` is `M`-strongly self-concordant for every `M > 0`. -/
theorem isStronglySelfConcordant_nonDiagQuad2D {M : ℝ} (hM : 0 < M) :
    IsStronglySelfConcordant nonDiagQuad2D M := by
  have hq := isStronglySelfConcordant_quadratic posDef_nonDiagMat2D.posSemidef
    (0 : EuclideanSpace ℝ (Fin 2)) 0 hM
  convert hq using 1
  ext x; simp [nonDiagQuad2D_def]

/-- `nonDiagQuad2D` is strictly convex on `Set.univ`. -/
theorem strictConvexOn_nonDiagQuad2D : StrictConvexOn ℝ Set.univ nonDiagQuad2D := by
  have hq := strictConvexOn_quadratic_of_posDef posDef_nonDiagMat2D
    (0 : EuclideanSpace ℝ (Fin 2)) 0
  convert hq using 1
  ext x; simp [nonDiagQuad2D_def]

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness verifying non-diagonality, positive definiteness,
`1`-strong self-concordance, strict convexity, nonzero Newton decrement, and strict damped Newton
decrease at `WithLp.toLp 2 ![1, -1]`. -/
theorem nonDiagQuad2D_dampedNewton_witness :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    nonDiagMat2D 0 1 ≠ 0 ∧ nonDiagMat2D.PosDef ∧
      IsStronglySelfConcordant nonDiagQuad2D 1 ∧ StrictConvexOn ℝ Set.univ nonDiagQuad2D ∧
      x₀ ≠ 0 ∧ 0 < newtonDecrement nonDiagQuad2D x₀ ∧
      0 < (1 / (4 * (1 : ℝ) ^ 2)) *
        Conic.nesterovOmega (2 * 1 * newtonDecrement nonDiagQuad2D x₀) ∧
      nonDiagQuad2D x₀ -
          nonDiagQuad2D
            (dampedNewtonStep nonDiagQuad2D (1 * newtonDecrement nonDiagQuad2D x₀) x₀) ≥
        (1 / (4 * (1 : ℝ) ^ 2)) *
          Conic.nesterovOmega (2 * 1 * newtonDecrement nonDiagQuad2D x₀) := by
  intro x₀
  have hsc := isStronglySelfConcordant_nonDiagQuad2D one_pos
  have hstrict := strictConvexOn_nonDiagQuad2D
  have hx₀ : x₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h; simp [x₀] at h0
  have hH : (hessianMat nonDiagQuad2D x₀).PosDef := hsc.posDef_hessianMat hstrict x₀
  have hgrad_ne : gradient nonDiagQuad2D x₀ ≠ 0 := by
    have hsymm : nonDiagMat2D.IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp posDef_nonDiagMat2D.isHermitian
    have heq : nonDiagQuad2D = fun y : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * (y.ofLp ⬝ᵥ (nonDiagMat2D *ᵥ y.ofLp)) +
          ⟪(0 : EuclideanSpace ℝ (Fin 2)), y⟫_ℝ + 0 := by
      ext y; simp [nonDiagQuad2D_def]
    have hgrad_eq : gradient nonDiagQuad2D x₀ = matCLM nonDiagMat2D x₀ := by
      rw [heq, gradient_quadratic hsymm 0 0 x₀, add_zero]
    intro h0
    rw [hgrad_eq] at h0
    have hdot := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ ⟪x₀, v⟫_ℝ) h0
    rw [inner_zero_right, inner_matCLM_eq] at hdot
    have hx₀_lp : x₀.ofLp ≠ 0 := fun hlp ↦ hx₀ ((WithLp.ofLp_eq_zero _).mp hlp)
    have hpos : 0 < x₀.ofLp ⬝ᵥ (nonDiagMat2D *ᵥ x₀.ofLp) := by
      simpa only [star_trivial] using posDef_nonDiagMat2D.dotProduct_mulVec_pos hx₀_lp
    linarith
  have hlam_pos : 0 < newtonDecrement nonDiagQuad2D x₀ :=
    (newtonDecrement_pos_iff hH).mpr hgrad_ne
  have hω_pos : 0 < (1 / (4 * (1 : ℝ) ^ 2)) *
      Conic.nesterovOmega (2 * 1 * newtonDecrement nonDiagQuad2D x₀) :=
    mul_pos (by norm_num) (Conic.nesterovOmega_pos (by positivity))
  refine ⟨by simp [nonDiagMat2D_def], posDef_nonDiagMat2D, hsc, hstrict, hx₀, hlam_pos, hω_pos,
    hsc.dampedNewtonStep_decrease hstrict x₀⟩

end Witnesses

end Optimization
