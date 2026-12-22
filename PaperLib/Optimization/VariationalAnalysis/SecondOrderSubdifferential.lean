/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.FirstOrder.SemismoothCalculus
public import PaperLib.Optimization.VariationalAnalysis.Coderivative
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace

import PaperLib.Optimization.Minimax.ParametricEnvelope
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Second-Order Subdifferentials, Lower-Definite Multifunctions, and Semismooth Differentiability

Mordukhovich second-order subdifferentials (generalized Hessians) on Hilbert spaces,
$\xi$-lower-definite set-valued operators, surjective existence for $\xi$-lower-definite
second-order subdifferentials, strong local monotonicity and strong metric regularity of $C^{1,1}$
gradients, semismooth differentiability (`IsSemismoothlyDiffAt`), and non-vacuity/sharpness
witnesses.

## Main declarations

- `VariationalAnalysis.innerSecondOrderSubdiff`, `VariationalAnalysis.innerSecondOrderSubdiff_def`,
  `VariationalAnalysis.mem_innerSecondOrderSubdiff_iff`,
  `VariationalAnalysis.smul_mem_innerSecondOrderSubdiff`,
  `VariationalAnalysis.isClosed_innerSecondOrderSubdiff`,
  `VariationalAnalysis.mem_innerSecondOrderSubdiff_of_tendsto`,
  `VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_hasStrictFDerivAt`,
  `VariationalAnalysis.innerLimitingSubdiff_coe_eq_singleton_of_hasStrictFDerivAt`,
  `VariationalAnalysis.innerSecondOrderSubdiff_coe_eq_innerLimitingCoderivative_gradient`,
  `VariationalAnalysis.innerSecondOrderSubdiff_coe_eq_innerLimitingSubdiff_inner`,
  `VariationalAnalysis.innerSecondOrderSubdiff_coe_eq_singleton_hessian_of_contDiffAt`,
  `VariationalAnalysis.innerSecondOrderSubdiff_coe_sub_affine`,
  `VariationalAnalysis.innerSecondOrderSubdiff_coe_add_affine`,
  `VariationalAnalysis.innerSecondOrderSubdiff_coe_add_subset`,
  `VariationalAnalysis.norm_le_of_mem_innerSecondOrderSubdiff`.
- `VariationalAnalysis.IsLowerDefinite`, `VariationalAnalysis.isLowerDefinite_def`,
  `VariationalAnalysis.isLowerDefinite_iff`, `VariationalAnalysis.IsLowerDefinite.apply`,
  `VariationalAnalysis.IsLowerDefinite.mono`, `VariationalAnalysis.IsLowerDefinite.add`,
  `VariationalAnalysis.IsLowerDefinite.add_smul_id`,
  `VariationalAnalysis.isLowerDefinite_singleton_iff`,
  `VariationalAnalysis.isLowerDefinite_toEuclideanLin_minEigenvalue`,
  `VariationalAnalysis.isLowerDefinite_innerSecondOrderSubdiff_of_strongConvexOn`.
- `VariationalAnalysis.exists_ne_zero_neg_mem_innerSecondOrderSubdiff`,
  `VariationalAnalysis.exists_ne_zero_neg_add_smul_mem_innerSecondOrderSubdiff`,
  `VariationalAnalysis.inner_le_neg_mul_norm_sq_of_mem_innerSecondOrderSubdiff`.
- `VariationalAnalysis.lowerDefinite_clarkeJacobian_of_isLowerDefinite_innerSecondOrderSubdiff`,
  `VariationalAnalysis.hasMaximalRankClarkeJacobian_gradient_of_isLowerDefinite`,
  `VariationalAnalysis.isStronglyMetricallyRegularAround_gradient_of_isLowerDefinite`,
  `VariationalAnalysis.exists_strongMonotone_closedBall_of_isLowerDefinite`.
- `VariationalAnalysis.IsSemismoothlyDiffAt`, `VariationalAnalysis.isSemismoothlyDiffAt_def`,
  `VariationalAnalysis.isSemismoothlyDiffAt_iff`,
  `VariationalAnalysis.isSemismoothlyDiffAt_sub_affine`,
  `VariationalAnalysis.isSemismoothlyDiffAt_add_affine`,
  `VariationalAnalysis.isSemismoothlyDiffAt_of_contDiffAt_two`,
  `VariationalAnalysis.eventually_norm_grad_sub_add_le_of_isSemismoothlyDiffAt`.
- Non-vacuity and sharpness witnesses for `innerSecondOrderSubdiff`, `IsLowerDefinite`,
  `IsSemismoothlyDiffAt`, and `Matrix.IsHermitian.minEigenvalue`.

## References

* Francisco J. Aragón-Artacho, Boris S. Mordukhovich, Pedro Pérez-Aros, *Coderivative-Based
  Semi-Newton Method in Nonsmooth Difference Programming*, arXiv:2301.03491 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace

namespace VariationalAnalysis

/-! ### Private Helpers -/

private lemma toDual_eq_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : H) : InnerProductSpace.toDual ℝ H g = innerSL ℝ g := by
  ext v; rfl

private lemma innerSL_injective {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Function.Injective (innerSL ℝ : H → H →L[ℝ] ℝ) := fun _ _ hxy ↦
  ext_inner_right ℝ fun v ↦ DFunLike.congr_fun hxy v

private lemma hasFDerivAt_gradient_of_contDiffAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → ℝ} {x : H} (hg : ContDiffAt ℝ 1 g x) :
    HasFDerivAt g (innerSL ℝ (gradient g x)) x := by
  have hg' := (hg.differentiableAt one_ne_zero).hasFDerivAt
  rwa [← toDual_eq_innerSL, gradient, LinearIsometryEquiv.apply_symm_apply]

private lemma continuousAt_gradient_of_contDiffAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → ℝ} {x : H} (hg : ContDiffAt ℝ 1 g x) :
    ContinuousAt (gradient g) x :=
  (InnerProductSpace.toDual ℝ H).symm.continuous.continuousAt.comp
    (hg.continuousAt_fderiv one_ne_zero)

private lemma hasStrictFDerivAt_sub_affine {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (c : H) (α : ℝ) (z : H) :
    HasStrictFDerivAt (fun y : H ↦ ⟪c, y⟫_ℝ + α) (innerSL ℝ c) z :=
  ((innerSL ℝ c).hasStrictFDerivAt (x := z)).add_const α

private lemma gradient_sub_affine_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {g : H → ℝ} {z : H} (hg : DifferentiableAt ℝ g z) (c : H) (α : ℝ) :
    gradient (fun y ↦ g y - (⟪c, y⟫_ℝ + α)) z = gradient g z - c := by
  have h2 : HasGradientAt (fun y ↦ g y - (⟪c, y⟫_ℝ + α)) (gradient g z - c) z := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sub]
    exact (hasGradientAt_iff_hasFDerivAt.1 hg.hasGradientAt).sub
      ((hasStrictFDerivAt_sub_affine c α z).hasFDerivAt.congr_fderiv
        (toDual_eq_innerSL c).symm)
  exact h2.gradient

private lemma innerLimitingCoderivative_singleton_sub_const {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (F : H₁ → H₂) (c : H₂) (x : H₁) (d : H₂) :
    innerLimitingCoderivative (fun z ↦ {F z - c}) x (F x - c) d =
      innerLimitingCoderivative (fun z ↦ {F z}) x (F x) d := by
  have hreg (u x' : H₁) (y' d' : H₂) :
      u ∈ innerRegularCoderivative (fun z ↦ {F z - c}) x' y' d' ↔
        u ∈ innerRegularCoderivative (fun z ↦ {F z}) x' (y' + c) d' := by
    simp only [mem_innerRegularCoderivative_iff, mem_regularCoderivative_iff,
      mem_frechetNormalCone_iff_exists_pos, SetValuedMap.mem_graph_iff, Set.mem_singleton_iff]
    constructor <;> rintro ⟨hy, hε⟩
    · refine ⟨by rw [hy, sub_add_cancel], fun ε hεpos ↦ ?_⟩
      obtain ⟨δ, hδ, hball⟩ := hε ε hεpos
      refine ⟨δ, hδ, fun p hp hnorm ↦ ?_⟩
      have hsub_eq : (p.1, p.2 - c) - (x', y') = p - (x', y' + c) := by
        ext <;> simp [sub_sub, add_comm c y']
      have hp' : (p.1, p.2 - c) ∈ {q : H₁ × H₂ | q.2 = F q.1 - c} := by
        change p.2 - c = F p.1 - c; rw [hp]
      have hsub := hball (p.1, p.2 - c) hp' (hsub_eq.symm ▸ hnorm)
      rwa [hsub_eq] at hsub
    · refine ⟨eq_sub_of_add_eq hy, fun ε hεpos ↦ ?_⟩
      obtain ⟨δ, hδ, hball⟩ := hε ε hεpos
      refine ⟨δ, hδ, fun p hp hnorm ↦ ?_⟩
      have hsub_eq : (p.1, p.2 + c) - (x', y' + c) = p - (x', y') := by ext <;> simp
      have hp' : (p.1, p.2 + c) ∈ {q : H₁ × H₂ | q.2 = F q.1} := by
        change p.2 + c = F p.1; rw [hp, sub_add_cancel]
      have hsub := hball (p.1, p.2 + c) hp' (hsub_eq.symm ▸ hnorm)
      rwa [hsub_eq] at hsub
  ext u
  simp only [mem_innerLimitingCoderivative_iff_exists_seq]
  constructor
  · rintro ⟨xn, un, yn, dn, hmem, hxn, hyn, hdn, hun⟩
    refine ⟨xn, un, fun n ↦ yn n + c, dn, fun n ↦ (hreg _ _ _ _).1 (hmem n), hxn, ?_, hdn, hun⟩
    simpa [sub_add_cancel] using hyn.add_const c
  · rintro ⟨xn, un, yn, dn, hmem, hxn, hyn, hdn, hun⟩
    refine ⟨xn, un, fun n ↦ yn n - c, dn, fun n ↦ ?_, hxn, hyn.sub_const c, hdn, hun⟩
    rw [hreg, sub_add_cancel]; exact hmem n

private lemma adjoint_fderiv_eq_of_eventually_contDiffAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → ℝ} {u : H}
    (hg : ∀ᶠ y in 𝓝 u, ContDiffAt ℝ 1 g y) (hgrad : DifferentiableAt ℝ (gradient g) u) :
    ContinuousLinearMap.adjoint (fderiv ℝ (gradient g) u) = fderiv ℝ (gradient g) u := by
  have hev : ∀ᶠ y in 𝓝 u, HasFDerivAt g (innerSL ℝ (gradient g y)) y :=
    hg.mono fun _ hy ↦ hasFDerivAt_gradient_of_contDiffAt hy
  have hcomp : HasFDerivAt (fun y ↦ innerSL ℝ (gradient g y))
      ((innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).comp (fderiv ℝ (gradient g) u)) u :=
    (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).hasFDerivAt.comp u hgrad.hasFDerivAt
  ext v
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left,
    real_inner_comm ((fderiv ℝ (gradient g) u) w) v]
  have hsym := second_derivative_symmetric_of_eventually_of_real hev hcomp v w
  simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using hsym.symm

private lemma adjoint_eq_self_of_mem_clarkeJacobian_gradient {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → ℝ} {x : H}
    (hg : ContDiffAt ℝ 1 g x) {M : H →L[ℝ] H} (hM : M ∈ clarkeJacobian (gradient g) x) :
    ContinuousLinearMap.adjoint M = M := by
  have hS_conv : Convex ℝ {A : H →L[ℝ] H | ContinuousLinearMap.adjoint A = A} := by
    intro A hA B hB a b _ _ _
    have hA' : ContinuousLinearMap.adjoint A = A := hA
    have hB' : ContinuousLinearMap.adjoint B = B := hB
    change ContinuousLinearMap.adjoint (a • A + b • B) = a • A + b • B
    simp [hA', hB']
  rw [clarkeJacobian_def] at hM
  refine convexHull_min (fun A hA ↦ ?_) hS_conv hM
  rcases hA with ⟨u, hux, hud, huf⟩
  have hev_c1 : ∀ᶠ k in atTop, ∀ᶠ y in 𝓝 (u k), ContDiffAt ℝ 1 g y :=
    hux.eventually ((hg.eventually (by decide)).eventually_nhds)
  have hadj_ev : ∀ᶠ k in atTop,
      ContinuousLinearMap.adjoint (fderiv ℝ (gradient g) (u k)) = fderiv ℝ (gradient g) (u k) :=
    hev_c1.mono fun k hk ↦ adjoint_fderiv_eq_of_eventually_contDiffAt hk (hud k)
  have hlim_adj : Tendsto (fun k ↦ ContinuousLinearMap.adjoint (fderiv ℝ (gradient g) (u k)))
      atTop (𝓝 (ContinuousLinearMap.adjoint A)) :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := H) (F := H)).continuous.tendsto A).comp huf
  exact tendsto_nhds_unique hlim_adj (huf.congr' (hadj_ev.mono fun _ h ↦ h.symm))

private lemma inner_le_sub_of_convexOn_hasGradientAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {s : Set H} {φ : H → ℝ} {u v grad_u : H}
    (hconv : ConvexOn ℝ s φ) (hu : u ∈ s) (hv : v ∈ s) (hgrad : HasGradientAt φ grad_u u) :
    ⟪grad_u, v - u⟫_ℝ ≤ φ v - φ u := by
  have hline : HasDerivAt (fun t : ℝ ↦ φ (u + t • (v - u))) ⟪grad_u, v - u⟫_ℝ 0 := by
    have hl : HasDerivAt (fun t : ℝ ↦ u + t • (v - u)) (v - u) 0 := by
      simpa only [zero_add, one_smul] using
        ((hasDerivAt_id' (0 : ℝ)).smul_const (v - u)).const_add u
    have hgrad' : HasFDerivAt φ (innerSL ℝ grad_u) (u + (0 : ℝ) • (v - u)) := by
      simpa only [zero_smul, add_zero, toDual_eq_innerSL] using
        hasGradientAt_iff_hasFDerivAt.1 hgrad
    exact hgrad'.comp_hasDerivAt 0 hl
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hline).mono_left
    (nhdsWithin_mono 0 (s := Ioi (0 : ℝ)) (t := {0}ᶜ) fun _ ht ↦ ne_of_gt ht)
  refine le_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [slope_def_field]
  simp only [zero_smul, add_zero, sub_zero]
  rw [div_le_iff₀ ht.1]
  have hcomb : u + t • (v - u) = (1 - t) • u + t • v := by rw [smul_sub, sub_smul, one_smul]; abel
  have hineq := hconv.2 hu hv (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
  rw [← hcomb, smul_eq_mul, smul_eq_mul] at hineq
  linarith

private lemma bouligandJacobian_congr_nhds {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G₁ G₂ : E → F} {x : E} (hEq : G₁ =ᶠ[𝓝 x] G₂) :
    bouligandJacobian G₁ x = bouligandJacobian G₂ x := by
  have hsym : ∀ {A B : E → F}, A =ᶠ[𝓝 x] B → bouligandJacobian A x ⊆ bouligandJacobian B x := by
    intro A B hAB M ⟨u, hux, hud, huf⟩
    obtain ⟨V, hV_sub, hV_open, hxV⟩ := eventually_nhds_iff.1 hAB
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hux.eventually (hV_open.mem_nhds hxV))
    have hev (k : ℕ) : B =ᶠ[𝓝 (u (k + N))] A :=
      Filter.eventually_of_mem (hV_open.mem_nhds (hN (k + N) (Nat.le_add_left N k)))
        fun y hy ↦ (hV_sub y hy).symm
    refine ⟨fun k ↦ u (k + N), hux.comp (tendsto_add_atTop_nat N),
      fun k ↦ (hud (k + N)).congr_of_eventuallyEq (hev k),
      (huf.comp (tendsto_add_atTop_nat N)).congr fun k ↦ (hev k).fderiv_eq.symm⟩
  exact Subset.antisymm (hsym hEq) (hsym hEq.symm)

private lemma clarkeJacobian_congr_nhds {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G₁ G₂ : E → F} {x : E} (hEq : G₁ =ᶠ[𝓝 x] G₂) :
    clarkeJacobian G₁ x = clarkeJacobian G₂ x := by
  rw [clarkeJacobian_def, clarkeJacobian_def, bouligandJacobian_congr_nhds hEq]

private lemma clarkeJacobian_sub_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (G : E → F) (c : F) (x : E) :
    clarkeJacobian (fun z ↦ G z - c) x = clarkeJacobian G x := by
  have hbou : bouligandJacobian (fun z ↦ G z - c) x = bouligandJacobian G x := by
    ext M
    simp only [mem_bouligandJacobian_iff]
    constructor <;> rintro ⟨u, hux, hud, huf⟩
    · refine ⟨u, hux, fun k ↦ by simpa using (hud k).add_const c, huf.congr fun k ↦ ?_⟩
      change fderiv ℝ (fun z ↦ G z - c) (u k) = fderiv ℝ G (u k)
      exact fderiv_sub_const c
    · refine ⟨u, hux, fun k ↦ (hud k).sub_const c, huf.congr fun k ↦ ?_⟩
      change fderiv ℝ G (u k) = fderiv ℝ (fun z ↦ G z - c) (u k)
      exact (fderiv_sub_const c).symm
  rw [clarkeJacobian_def, clarkeJacobian_def, hbou]

/-! ### Part 1: Second-Order Subdifferential (`innerSecondOrderSubdiff`) -/

section SecondOrderSubdiffBasic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Hilbert-space **second-order subdifferential** (generalized Hessian) `∂²f(x, x*)(d)` of
`f : H → EReal` at `(x, x*)` evaluated in direction `d : H`, defined via Mordukhovich's coderivative
construction `∂²f(x, x*)(d) := (D* ∂f)(x, x*)(d)`. -/
def innerSecondOrderSubdiff (f : H → EReal) (x xStar d : H) : Set H :=
  innerLimitingCoderivative (innerLimitingSubdiff f) x xStar d

/-- Definitional unfolding of `VariationalAnalysis.innerSecondOrderSubdiff`. -/
theorem innerSecondOrderSubdiff_def (f : H → EReal) (x xStar d : H) :
    innerSecondOrderSubdiff f x xStar d =
      innerLimitingCoderivative (innerLimitingSubdiff f) x xStar d := rfl

/-- Membership characterization for `VariationalAnalysis.innerSecondOrderSubdiff`. -/
@[simp, grind =]
theorem mem_innerSecondOrderSubdiff_iff {f : H → EReal} {x xStar d u : H} :
    u ∈ innerSecondOrderSubdiff f x xStar d ↔
      u ∈ innerLimitingCoderivative (innerLimitingSubdiff f) x xStar d := Iff.rfl

/-- Positive homogeneity of `innerSecondOrderSubdiff` in the direction and output arguments. -/
theorem smul_mem_innerSecondOrderSubdiff {f : H → EReal} {x xStar d u : H} {c : ℝ}
    (hc : 0 ≤ c) (hu : u ∈ innerSecondOrderSubdiff f x xStar d) :
    c • u ∈ innerSecondOrderSubdiff f x xStar (c • d) :=
  smul_mem_innerLimitingCoderivative hc hu

/-- At every `(x, x*, d)`, `innerSecondOrderSubdiff f x x* d` is norm-closed in `H`. -/
theorem isClosed_innerSecondOrderSubdiff (f : H → EReal) (x xStar d : H) :
    IsClosed (innerSecondOrderSubdiff f x xStar d) :=
  isClosed_innerLimitingCoderivative (innerLimitingSubdiff f) x xStar d

/-- Sequential graph closedness of `innerSecondOrderSubdiff`. -/
theorem mem_innerSecondOrderSubdiff_of_tendsto {f : H → EReal} {x xStar d u : H}
    {xn un yn dn : ℕ → H}
    (hmem : ∀ n, un n ∈ innerSecondOrderSubdiff f (xn n) (yn n) (dn n))
    (hx : Tendsto xn atTop (𝓝 x)) (hy : Tendsto yn atTop (𝓝 xStar))
    (hd : Tendsto dn atTop (𝓝 d)) (hu : Tendsto un atTop (𝓝 u)) :
    u ∈ innerSecondOrderSubdiff f x xStar d :=
  mem_innerLimitingCoderivative_of_tendsto hmem hx hy hd hu

/-- Localization of `innerSecondOrderSubdiff` under eventual equality of `innerLimitingSubdiff`. -/
theorem innerSecondOrderSubdiff_congr_nhds {f₁ f₂ : H → EReal} {x xStar : H}
    (hEq : innerLimitingSubdiff f₁ =ᶠ[𝓝 x] innerLimitingSubdiff f₂) (d : H) :
    innerSecondOrderSubdiff f₁ x xStar d = innerSecondOrderSubdiff f₂ x xStar d :=
  innerLimitingCoderivative_congr_nhds hEq d

end SecondOrderSubdiffBasic

section SmoothCollapses

/-- Strict Fréchet differentiability collapses `limitingSubdiff (g · : EReal) x` to `{L}`. -/
theorem limitingSubdiff_coe_eq_singleton_of_hasStrictFDerivAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ} {L : E →L[ℝ] ℝ} {x : E}
    (hg : HasStrictFDerivAt g L x) :
    limitingSubdiff (fun y ↦ (g y : EReal)) x = {L} := by
  refine Subset.antisymm (fun ξ hξ ↦ ?_) (Set.singleton_subset_iff.2 ?_)
  · rw [Set.mem_singleton_iff]
    rcases hξ with ⟨_, _, u, η, hmem, hu, _, hη⟩
    refine sub_eq_zero.1 <| ContinuousLinearMap.ext fun v ↦
      norm_eq_zero.1 <| le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
    rw [zero_add]
    have hbd : ∀ w : E, (ξ - L) w ≤ ε := fun w ↦ by
      let ε₁ : ℝ := ε / (3 * (‖w‖ + 1))
      have hε₁ : 0 < ε₁ := by positivity
      obtain ⟨r, hr, hstrict⟩ := Metric.mem_nhds_iff.1 (hg.isLittleO.bound hε₁)
      obtain ⟨n, hu_n, hη_n⟩ := ((hu.eventually (Metric.ball_mem_nhds x (half_pos hr))).and
        (hη.eventually (Metric.ball_mem_nhds ξ hε₁))).exists
      obtain ⟨r₁, hr₁, hfre⟩ :=
        Metric.mem_nhds_iff.1 ((mem_frechetSubdiff_coe_iff.1 (hmem n)) ε₁ hε₁)
      let t : ℝ := min (r / (2 * (‖w‖ + 1))) (r₁ / (2 * (‖w‖ + 1)))
      have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
      have htw_r : t * ‖w‖ < r / 2 := calc
        t * ‖w‖ ≤ (r / (2 * (‖w‖ + 1))) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg w)
        _ < (r / (2 * (‖w‖ + 1))) * (‖w‖ + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)
        _ = r / 2 := by field_simp
      have htw_r₁ : t * ‖w‖ < r₁ := calc
        t * ‖w‖ ≤ (r₁ / (2 * (‖w‖ + 1))) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg w)
        _ < (r₁ / (2 * (‖w‖ + 1))) * (‖w‖ + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)
        _ = r₁ / 2 := by field_simp
        _ < r₁ := half_lt_self hr₁
      let y : E := u n + t • w
      have hy_u : dist y (u n) < r₁ := by
        rw [dist_eq_norm, show y - u n = t • w by dsimp [y]; abel,
          norm_smul, Real.norm_of_nonneg ht_pos.le]
        exact htw_r₁
      have hfre_y := hfre hy_u
      have hy_x : dist y x < r := by
        refine (dist_triangle y (u n) x).trans_lt ?_
        have h1 : dist y (u n) < r / 2 := by
          rw [dist_eq_norm, show y - u n = t • w by dsimp [y]; abel,
            norm_smul, Real.norm_of_nonneg ht_pos.le]
          exact htw_r
        linarith [Metric.mem_ball.1 hu_n]
      have hst_y : ‖g y - g (u n) - L (y - u n)‖ ≤ ε₁ * ‖y - u n‖ :=
        hstrict (Metric.mem_ball.2 (Prod.dist_eq.trans_lt
          (max_lt hy_x ((Metric.mem_ball.1 hu_n).trans (half_lt_self hr))) :
          dist (y, u n) (x, x) < r))
      have hst_up := (abs_le.1 (by rwa [Real.norm_eq_abs] at hst_y)).2
      change g (u n) + (η n) (y - u n) - ε₁ * ‖y - u n‖ ≤ g y at hfre_y
      rw [show y - u n = t • w by dsimp [y]; abel, map_smul, smul_eq_mul,
        norm_smul, Real.norm_of_nonneg ht_pos.le] at hfre_y hst_up
      have h_ηL : (η n - L) w ≤ 2 * ε₁ * ‖w‖ := by
        have hmul : t * ((η n - L) w) ≤ t * (2 * ε₁ * ‖w‖) := by
          rw [sub_apply]; linarith
        exact le_of_mul_le_mul_left hmul ht_pos
      have h_ξη : (ξ - η n) w ≤ ε₁ * ‖w‖ := by
        have h1 : ‖η n - ξ‖ < ε₁ := by simpa [dist_eq_norm] using Metric.mem_ball.1 hη_n
        have h2 := ((ξ - η n).le_opNorm w).trans' (Real.le_norm_self _)
        rw [sub_apply] at h2 ⊢
        calc ξ w - η n w ≤ ‖ξ - η n‖ * ‖w‖ := h2
          _ = ‖η n - ξ‖ * ‖w‖ := by rw [norm_sub_rev]
          _ ≤ ε₁ * ‖w‖ := mul_le_mul_of_nonneg_right h1.le (norm_nonneg w)
      have hε₁_bd : 3 * ε₁ * (‖w‖ + 1) = ε := by dsimp [ε₁]; field_simp
      have h3 : (ξ - L) w ≤ 3 * ε₁ * ‖w‖ := by
        rw [sub_apply] at h_ηL h_ξη ⊢; linarith
      calc (ξ - L) w ≤ 3 * ε₁ * (‖w‖ + 1) := by nlinarith [hε₁.le]
        _ = ε := hε₁_bd
    have hpos := hbd v
    have hneg := hbd (-v)
    rw [map_neg] at hneg
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, hpos⟩
  · exact frechetSubdiff_subset_limitingSubdiff _ x <| by
      rw [mem_frechetSubdiff_coe_iff]; intro ε hε
      filter_upwards [hg.hasFDerivAt.isLittleO.bound hε] with y hy
      rw [Real.norm_eq_abs] at hy; linarith [(abs_le.1 hy).1]

/-- Strict Fréchet differentiability collapses `innerLimitingSubdiff (g · : EReal) x` to
`{g'}`. -/
theorem innerLimitingSubdiff_coe_eq_singleton_of_hasStrictFDerivAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {g : H → ℝ} {g' x : H}
    (hg : HasStrictFDerivAt g (innerSL ℝ g') x) :
    innerLimitingSubdiff (fun y ↦ (g y : EReal)) x = {g'} := by
  ext u
  rw [mem_innerLimitingSubdiff_iff, limitingSubdiff_coe_eq_singleton_of_hasStrictFDerivAt hg,
    Set.mem_singleton_iff, Set.mem_singleton_iff]
  exact innerSL_injective.eq_iff

/-- At a `C¹` point `x` of `g : H → ℝ`, `innerLimitingSubdiff (g · : EReal) x` collapses to
`{gradient g x}`. -/
theorem innerLimitingSubdiff_coe_eq_singleton_gradient_of_contDiffAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → ℝ} {x : H}
    (hg : ContDiffAt ℝ 1 g x) :
    innerLimitingSubdiff (fun y ↦ (g y : EReal)) x = {gradient g x} := by
  refine innerLimitingSubdiff_coe_eq_singleton_of_hasStrictFDerivAt ?_
  have hst := hg.hasStrictFDerivAt_fderiv one_ne_zero
  rwa [← toDual_eq_innerSL, gradient, LinearIsometryEquiv.apply_symm_apply]

/-- Near a `C¹` point `x`, `innerLimitingSubdiff (g · : EReal)` eventually equals
`{gradient g ·}`. -/
theorem eventually_innerLimitingSubdiff_coe_eq_singleton_of_contDiffAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → ℝ} {x : H}
    (hg : ContDiffAt ℝ 1 g x) :
    ∀ᶠ z in 𝓝 x, innerLimitingSubdiff (fun y ↦ (g y : EReal)) z = {gradient g z} :=
  (hg.eventually (by decide)).mono fun _ hz ↦
    innerLimitingSubdiff_coe_eq_singleton_gradient_of_contDiffAt hz

/-- At a `C¹` point `x` of `g : H → ℝ`, `innerSecondOrderSubdiff` collapses to the limiting
coderivative of the single-valued gradient map `z ↦ {gradient g z}`. -/
theorem innerSecondOrderSubdiff_coe_eq_innerLimitingCoderivative_gradient {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → ℝ} {x : H}
    (hg : ContDiffAt ℝ 1 g x) (d : H) :
    innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) x (gradient g x) d =
      innerLimitingCoderivative (fun z ↦ {gradient g z}) x (gradient g x) d :=
  innerLimitingCoderivative_congr_nhds
    (eventually_innerLimitingSubdiff_coe_eq_singleton_of_contDiffAt hg) d

/-- **Second-order subdifferential scalarization** in finite dimensions: if `g` is `C¹` at `x`
with locally Lipschitz gradient at `x`, then
`∂²g(x)(d) = ∂(⟨d, ∇g(·)⟩)(x)`. -/
theorem innerSecondOrderSubdiff_coe_eq_innerLimitingSubdiff_inner {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {g : H → ℝ} {x : H}
    (hg : ContDiffAt ℝ 1 g x) (hLip : LocallyLipschitzAt (gradient g) x) (d : H) :
    innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) x (gradient g x) d =
      innerLimitingSubdiff (fun z ↦ (⟪d, gradient g z⟫_ℝ : EReal)) x := by
  rw [innerSecondOrderSubdiff_coe_eq_innerLimitingCoderivative_gradient hg d,
    innerLimitingCoderivative_singleton_eq_innerLimitingSubdiff_inner hLip d]

/-- Self-adjointness of the Hessian `fderiv ℝ (gradient g) x` for a `C²` function `g`. -/
theorem adjoint_fderiv_gradient_eq_of_contDiffAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → ℝ} {x : H} (hg : ContDiffAt ℝ 2 g x) :
    ContinuousLinearMap.adjoint (fderiv ℝ (gradient g) x) = fderiv ℝ (gradient g) x := by
  have hc1 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 g y :=
    (hg.of_le one_le_two).eventually (by decide)
  have hgrad_c1 : ContDiffAt ℝ 1 (gradient g) x :=
    (InnerProductSpace.toDual ℝ H).symm.contDiff.contDiffAt.comp x
      (hg.fderiv_right (m := 1) (by norm_num))
  exact adjoint_fderiv_eq_of_eventually_contDiffAt hc1 (hgrad_c1.differentiableAt one_ne_zero)

/-- **$C^2$ Hessian collapse**: if `g : H → ℝ` is `C²` at `x`, then
`∂²g(x)(d) = {∇²g(x) d}`. -/
theorem innerSecondOrderSubdiff_coe_eq_singleton_hessian_of_contDiffAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → ℝ} {x : H}
    (hg : ContDiffAt ℝ 2 g x) (d : H) :
    innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) x (gradient g x) d =
      {fderiv ℝ (gradient g) x d} := by
  have hgrad_c1 : ContDiffAt ℝ 1 (gradient g) x :=
    (InnerProductSpace.toDual ℝ H).symm.contDiff.contDiffAt.comp x
      (hg.fderiv_right (m := 1) (by norm_num))
  have hst := hgrad_c1.hasStrictFDerivAt_fderiv one_ne_zero
  rw [innerSecondOrderSubdiff_coe_eq_innerLimitingCoderivative_gradient (hg.of_le one_le_two) d,
    innerLimitingCoderivative_singleton_eq_singleton_adjoint_of_hasStrictFDerivAt hst d,
    adjoint_fderiv_gradient_eq_of_contDiffAt hg]

/-- **Affine-subtraction invariance**: subtracting `z ↦ ⟪c, z⟫ + α` from a `C¹` function `g`
leaves `innerSecondOrderSubdiff` invariant at `(x, ∇(g - aff)(x))`. -/
theorem innerSecondOrderSubdiff_coe_sub_affine {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → ℝ} {x : H}
    (hg : ContDiffAt ℝ 1 g x) (c : H) (α : ℝ) (d : H) :
    innerSecondOrderSubdiff (fun z ↦ ((g z - (⟪c, z⟫_ℝ + α) : ℝ) : EReal)) x
        (gradient (fun z ↦ g z - (⟪c, z⟫_ℝ + α)) x) d =
      innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) x (gradient g x) d := by
  have haff : ContDiff ℝ 1 (fun z : H ↦ ⟪c, z⟫_ℝ + α) :=
    ((innerSL ℝ c).contDiff.add contDiff_const).of_le le_top
  have hsub_c1 : ContDiffAt ℝ 1 (fun z ↦ g z - (⟪c, z⟫_ℝ + α)) x :=
    hg.sub haff.contDiffAt
  have hev_diff : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ g z :=
    (hg.eventually (by decide)).mono fun _ hz ↦ hz.differentiableAt one_ne_zero
  have hev_eq : (fun z ↦ {gradient (fun y ↦ g y - (⟪c, y⟫_ℝ + α)) z}) =ᶠ[𝓝 x]
      (fun z ↦ {gradient g z - c}) :=
    hev_diff.mono fun z hz ↦ congrArg (fun v : H ↦ ({v} : Set H)) (gradient_sub_affine_eq hz c α)
  rw [innerSecondOrderSubdiff_coe_eq_innerLimitingCoderivative_gradient hsub_c1 d,
    gradient_sub_affine_eq (hg.differentiableAt one_ne_zero) c α,
    innerLimitingCoderivative_congr_nhds hev_eq d,
    innerLimitingCoderivative_singleton_sub_const (gradient g) c x d,
    ← innerSecondOrderSubdiff_coe_eq_innerLimitingCoderivative_gradient hg d]

/-- **Affine-addition invariance**: adding `z ↦ ⟪c, z⟫ + α` to a `C¹` function `g`
leaves `innerSecondOrderSubdiff` invariant at `(x, ∇(g + aff)(x))`. -/
theorem innerSecondOrderSubdiff_coe_add_affine {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → ℝ} {x : H}
    (hg : ContDiffAt ℝ 1 g x) (c : H) (α : ℝ) (d : H) :
    innerSecondOrderSubdiff (fun z ↦ ((g z + (⟪c, z⟫_ℝ + α) : ℝ) : EReal)) x
        (gradient (fun z ↦ g z + (⟪c, z⟫_ℝ + α)) x) d =
      innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) x (gradient g x) d := by
  have h := innerSecondOrderSubdiff_coe_sub_affine hg (-c) (-α) d
  have hfun (z : H) : g z - (⟪-c, z⟫_ℝ + -α) = g z + (⟪c, z⟫_ℝ + α) := by
    simp only [inner_neg_left]; ring
  simpa only [hfun] using h

end SmoothCollapses

section SublinearityAndLipschitz

/-- **Second-order subdifferential sublinearity** (`[MR3823783]`): in finite dimensions, for `g`
`C¹` at `x` with locally Lipschitz gradient at `x`,
`∂²g(x)(d₁ + d₂) ⊆ ∂²g(x)(d₁) + ∂²g(x)(d₂)`. -/
theorem innerSecondOrderSubdiff_coe_add_subset {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {g : H → ℝ} {x : H}
    (hg : ContDiffAt ℝ 1 g x) (hLip : LocallyLipschitzAt (gradient g) x) (d₁ d₂ : H) :
    innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) x (gradient g x) (d₁ + d₂) ⊆
      innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) x (gradient g x) d₁ +
        innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) x (gradient g x) d₂ := by
  rw [innerSecondOrderSubdiff_coe_eq_innerLimitingSubdiff_inner hg hLip (d₁ + d₂),
    innerSecondOrderSubdiff_coe_eq_innerLimitingSubdiff_inner hg hLip d₁,
    innerSecondOrderSubdiff_coe_eq_innerLimitingSubdiff_inner hg hLip d₂]
  have hfun : (fun z ↦ (⟪d₁ + d₂, gradient g z⟫_ℝ : EReal)) =
      fun z ↦ ((⟪d₁, gradient g z⟫_ℝ + ⟪d₂, gradient g z⟫_ℝ : ℝ) : EReal) := by
    ext z; simp only [inner_add_left]
  rw [hfun]
  have hLip₁ : IsLocallyLipschitzAt (fun z ↦ ⟪d₁, gradient g z⟫_ℝ) x := by
    rw [← locallyLipschitzAt_iff_isLocallyLipschitzAt]
    exact ((innerSL ℝ d₁).lipschitzWith.locallyLipschitzAt (gradient g x)).comp hLip
  have hLip₂ : IsLocallyLipschitzAt (fun z ↦ ⟪d₂, gradient g z⟫_ℝ) x := by
    rw [← locallyLipschitzAt_iff_isLocallyLipschitzAt]
    exact ((innerSL ℝ d₂).lipschitzWith.locallyLipschitzAt (gradient g x)).comp hLip
  exact innerLimitingSubdiff_add_subset_of_isLocallyLipschitzAt hLip₁ hLip₂

/-- **Lipschitz norm bound** for `innerSecondOrderSubdiff`: if `g` is `C¹` at `x` and
`gradient g` is `K`-Lipschitz on a neighborhood `U ∈ 𝓝 x`, then every `v ∈ ∂²g(x)(d)` satisfies
`‖v‖ ≤ K * ‖d‖`. -/
theorem norm_le_of_mem_innerSecondOrderSubdiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → ℝ} {K : ℝ≥0} {U : Set H} {x : H}
    (hg : ContDiffAt ℝ 1 g x) (hU : U ∈ 𝓝 x) (hLip : LipschitzOnWith K (gradient g) U)
    {d v : H} (hv : v ∈ innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) x (gradient g x) d) :
    ‖v‖ ≤ (K : ℝ) * ‖d‖ := by
  rw [innerSecondOrderSubdiff_coe_eq_innerLimitingCoderivative_gradient hg d] at hv
  exact norm_le_of_mem_innerLimitingCoderivative hU hLip hv

end SublinearityAndLipschitz

/-! ### Part 2: $\xi$-Lower-Definite Multifunctions (`IsLowerDefinite`) -/

section LowerDefinite

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A set-valued operator `F : H → Set H` is **`ξ`-lower-definite** (`ξ : ℝ`) if
`ξ * ‖d‖ ^ 2 ≤ ⟪y, d⟫_ℝ` for every `d : H` and `y ∈ F d`. -/
def IsLowerDefinite (F : H → Set H) (ξ : ℝ) : Prop :=
  ∀ d y, y ∈ F d → ξ * ‖d‖ ^ 2 ≤ ⟪y, d⟫_ℝ

/-- Definitional unfolding of `VariationalAnalysis.IsLowerDefinite`. -/
theorem isLowerDefinite_def (F : H → Set H) (ξ : ℝ) :
    IsLowerDefinite F ξ = (∀ d y, y ∈ F d → ξ * ‖d‖ ^ 2 ≤ ⟪y, d⟫_ℝ) := rfl

/-- Membership characterization for `VariationalAnalysis.IsLowerDefinite`. -/
@[simp, grind =]
theorem isLowerDefinite_iff {F : H → Set H} {ξ : ℝ} :
    IsLowerDefinite F ξ ↔ ∀ d y, y ∈ F d → ξ * ‖d‖ ^ 2 ≤ ⟪y, d⟫_ℝ := Iff.rfl

/-- Applying `IsLowerDefinite` to a pair `(d, y)` with `y ∈ F d`. -/
theorem IsLowerDefinite.apply {F : H → Set H} {ξ : ℝ} (hF : IsLowerDefinite F ξ) {d y : H}
    (hy : y ∈ F d) : ξ * ‖d‖ ^ 2 ≤ ⟪y, d⟫_ℝ :=
  hF d y hy

/-- Monotonicity of `IsLowerDefinite` in the modulus `ξ`. -/
theorem IsLowerDefinite.mono {F : H → Set H} {ξ₁ ξ₂ : ℝ} (hF : IsLowerDefinite F ξ₁)
    (hle : ξ₂ ≤ ξ₁) : IsLowerDefinite F ξ₂ := fun d y hy ↦
  (mul_le_mul_of_nonneg_right hle (sq_nonneg ‖d‖)).trans (hF d y hy)

/-- Pointwise Minkowski sum closure of `IsLowerDefinite`. -/
theorem IsLowerDefinite.add {F₁ F₂ : H → Set H} {ξ₁ ξ₂ : ℝ}
    (h₁ : IsLowerDefinite F₁ ξ₁) (h₂ : IsLowerDefinite F₂ ξ₂) :
    IsLowerDefinite (fun d ↦ F₁ d + F₂ d) (ξ₁ + ξ₂) := by
  intro d y hy
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Set.mem_add.1 hy
  rw [inner_add_left, add_mul]
  exact add_le_add (h₁ d y₁ hy₁) (h₂ d y₂ hy₂)

/-- Adding `ρ • id` shifts the lower-definiteness modulus from `ξ` to `ξ + ρ`. -/
theorem IsLowerDefinite.add_smul_id {F : H → Set H} {ξ : ℝ} (hF : IsLowerDefinite F ξ) (ρ : ℝ) :
    IsLowerDefinite (fun d ↦ (fun v ↦ v + ρ • d) '' F d) (ξ + ρ) := by
  rintro d _ ⟨v, hv, rfl⟩
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, add_mul]
  exact add_le_add (hF d v hv) le_rfl

/-- Characterization of `IsLowerDefinite` for a single-valued operator. -/
theorem isLowerDefinite_singleton_iff {f : H → H} {ξ : ℝ} :
    IsLowerDefinite (fun d ↦ {f d}) ξ ↔ ∀ d, ξ * ‖d‖ ^ 2 ≤ ⟪f d, d⟫_ℝ := by
  simp [isLowerDefinite_iff]

/-- A real Hermitian (symmetric) matrix `A` induces a `hA.minEigenvalue`-lower-definite linear
operator on `EuclideanSpace ℝ n`. -/
theorem isLowerDefinite_toEuclideanLin_minEigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    IsLowerDefinite (fun d : EuclideanSpace ℝ n ↦ {A.toEuclideanLin d}) hA.minEigenvalue := by
  rw [isLowerDefinite_singleton_iff]
  intro d
  simpa only [real_inner_comm d (A.toEuclideanLin d), RCLike.re_to_real] using
    hA.minEigenvalue_mul_norm_sq_le_re_inner d

private lemma exists_minty_point_closedBall [CompleteSpace H] {φ : H → ℝ} {T : H → H}
    {x₀ w : H} {ρ t : ℝ} (hρ : 0 < ρ) (ht_pos : 0 < t) (htw : 2 * t * ‖w‖ < ρ)
    (hφ_conv : ConvexOn ℝ (Metric.closedBall x₀ ρ) φ)
    (hφ_grad : ∀ z ∈ Metric.closedBall x₀ ρ, HasGradientAt φ (T z) z) :
    ∃ z ∈ Metric.closedBall x₀ ρ, ∃ a b : H,
      ‖z - x₀‖ ≤ 2 * t * ‖w‖ ∧
      z - x₀ = t • a ∧ T z - T x₀ = t • b ∧
      a + b = w ∧ ‖a‖ ≤ ‖w‖ ∧ ‖b‖ ≤ ‖w‖ ∧
      ‖a - (1 / 2 : ℝ) • w‖ ≤ (1 / 2 : ℝ) * ‖w‖ := by
  let C : Set H := Metric.closedBall x₀ ρ
  let ψ : H → ℝ := fun y ↦ φ y - ⟪T x₀, y⟫_ℝ + (1 / 2 : ℝ) * ‖y - (x₀ + t • w)‖ ^ 2
  have hψ_sc : StrongConvexOn C 1 ψ := by
    have hlin : ConvexOn ℝ C (fun y : H ↦ -⟪T x₀, y⟫_ℝ) :=
      ((-innerSL ℝ (T x₀)).convexOn (convex_closedBall x₀ ρ))
    have hq : StrongConvexOn C 1 (fun y : H ↦ (1 / 2 : ℝ) * ‖y - (x₀ + t • w)‖ ^ 2) := by
      rw [strongConvexOn_iff_convex]
      refine ⟨convex_closedBall x₀ ρ, fun a _ b _ s₁ s₂ _ _ hs ↦ ?_⟩
      have heq (y : H) : (1 / 2 : ℝ) * ‖y - (x₀ + t • w)‖ ^ 2 - (1 : ℝ) / 2 * ‖y‖ ^ 2 =
          -⟪x₀ + t • w, y⟫_ℝ + (1 / 2 : ℝ) * ‖x₀ + t • w‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_comm y (x₀ + t • w)]; ring
      simp only [heq, smul_eq_mul]
      rw [← sub_nonneg, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have hsum_s : (s₁ + s₂) * ((1 / 2 : ℝ) * ‖x₀ + t • w‖ ^ 2) =
          (1 / 2 : ℝ) * ‖x₀ + t • w‖ ^ 2 := by rw [hs, one_mul]
      linarith
    have hsum := ((hφ_conv.add hlin).uniformConvexOn_zero).add hq
    refine ⟨hsum.1, fun a ha b hb s₁ s₂ hs₁ hs₂ hs ↦ ?_⟩
    have h := hsum.2 ha hb hs₁ hs₂ hs
    simpa only [Pi.add_apply, Pi.zero_apply, zero_add, ψ, sub_eq_add_neg] using h
  have hψ_lsc : LowerSemicontinuousOn ψ C := by
    have hφ_cont : ContinuousOn φ C := fun z hz ↦
      (hφ_grad z hz).differentiableAt.continuousAt.continuousWithinAt
    exact ((hφ_cont.sub (continuous_const.inner continuous_id).continuousOn).add
      (continuous_const.mul
        ((continuous_id.sub continuous_const).norm.pow 2)).continuousOn).lowerSemicontinuousOn
  obtain ⟨z, ⟨hzC, hz_min⟩, _⟩ :=
    PaperLib.Optimization.existsUnique_isMinOn_of_strongConvexOn_closed
      Metric.isClosed_closedBall ⟨x₀, Metric.mem_closedBall_self hρ.le⟩ zero_lt_one hψ_sc hψ_lsc
  have hx₀C : x₀ ∈ C := Metric.mem_closedBall_self hρ.le
  have hz_x₀_le : ‖z - x₀‖ ≤ 2 * t * ‖w‖ := by
    have hmin_0 := isMinOn_iff.1 hz_min x₀ hx₀C
    have hconv_0 : 0 ≤ φ z - φ x₀ - ⟪T x₀, z - x₀⟫_ℝ :=
      sub_nonneg.2 (inner_le_sub_of_convexOn_hasGradientAt hφ_conv hx₀C hzC (hφ_grad x₀ hx₀C))
    have hlin_sub : ⟪T x₀, z⟫_ℝ - ⟪T x₀, x₀⟫_ℝ = ⟪T x₀, z - x₀⟫_ℝ := (inner_sub_right _ _ _).symm
    dsimp [ψ] at hmin_0
    rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le] at hmin_0
    have hsq_le : ‖z - (x₀ + t • w)‖ ^ 2 ≤ (t * ‖w‖) ^ 2 := by nlinarith
    have hn_le : ‖z - (x₀ + t • w)‖ ≤ t * ‖w‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by positivity : 0 ≤ t * ‖w‖)]
      exact Real.sqrt_le_sqrt hsq_le
    calc ‖z - x₀‖ = ‖(z - (x₀ + t • w)) + t • w‖ := by congr 1; abel
      _ ≤ ‖z - (x₀ + t • w)‖ + ‖t • w‖ := norm_add_le _ _
      _ ≤ t * ‖w‖ + t * ‖w‖ := by gcongr; rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      _ = 2 * t * ‖w‖ := by ring
  have hz_ball : z ∈ Metric.ball x₀ ρ := Metric.mem_ball.2 <| by
    rw [dist_eq_norm]; exact hz_x₀_le.trans_lt htw
  have hz_loc : IsLocalMin ψ z := hz_min.isLocalMin (Metric.closedBall_mem_nhds_of_mem hz_ball)
  have hψ_grad : HasGradientAt ψ (T z - T x₀ + (z - (x₀ + t • w))) z := by
    have h1 : HasGradientAt (fun y : H ↦ φ y - ⟪T x₀, y⟫_ℝ) (T z - T x₀) z := by
      rw [hasGradientAt_iff_hasFDerivAt, map_sub]
      exact (hasGradientAt_iff_hasFDerivAt.1 (hφ_grad z hzC)).sub
        ((innerSL ℝ (T x₀)).hasFDerivAt.congr_fderiv (toDual_eq_innerSL _).symm)
    have h2 : HasGradientAt (fun y : H ↦ (1 / 2 : ℝ) * ‖y - (x₀ + t • w)‖ ^ 2)
        (z - (x₀ + t • w)) z := by
      rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
      refine (((hasStrictFDerivAt_norm_sq (z - (x₀ + t • w))).hasFDerivAt.comp z
        ((hasFDerivAt_id z).sub_const _)).const_mul (1 / 2)).congr_fderiv ?_
      ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, innerSL_apply_apply]; ring
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact (hasGradientAt_iff_hasFDerivAt.1 h1).add (hasGradientAt_iff_hasFDerivAt.1 h2)
  have hzero : T z - T x₀ + (z - (x₀ + t • w)) = 0 := innerSL_injective (by
    rw [map_zero, ← toDual_eq_innerSL, ← (hasGradientAt_iff_hasFDerivAt.1 hψ_grad).fderiv]
    exact IsLocalMin.fderiv_eq_zero hz_loc)
  let a : H := t⁻¹ • (z - x₀)
  let b : H := t⁻¹ • (T z - T x₀)
  have hab_eq : a + b = w := by
    dsimp [a, b]
    rw [← smul_add, show (z - x₀) + (T z - T x₀) = t • w by
      have h := congrArg (· + t • w) hzero; rw [zero_add] at h
      calc (z - x₀) + (T z - T x₀) = T z - T x₀ + (z - (x₀ + t • w)) + t • w := by abel
        _ = t • w := h, inv_smul_smul₀ ht_pos.ne']
  have hT_mono : 0 ≤ ⟪T z - T x₀, z - x₀⟫_ℝ := by
    have h1 := inner_le_sub_of_convexOn_hasGradientAt hφ_conv hzC hx₀C (hφ_grad z hzC)
    have h2 := inner_le_sub_of_convexOn_hasGradientAt hφ_conv hx₀C hzC (hφ_grad x₀ hx₀C)
    have h1' : -⟪T z, z - x₀⟫_ℝ ≤ φ x₀ - φ z := by rwa [← inner_neg_right, neg_sub]
    rw [inner_sub_left]; linarith
  have hab_inner : 0 ≤ ⟪a, b⟫_ℝ := by
    dsimp [a, b]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (T z - T x₀) (z - x₀)]
    exact mul_nonneg (inv_nonneg.2 ht_pos.le) (mul_nonneg (inv_nonneg.2 ht_pos.le) hT_mono)
  have ha_norm : ‖a‖ ≤ ‖w‖ := by
    have hsq : ‖a‖ ^ 2 ≤ ‖w‖ ^ 2 := by rw [← hab_eq, norm_add_sq_real]; linarith [sq_nonneg ‖b‖]
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg _)))
  have hb_norm : ‖b‖ ≤ ‖w‖ := by
    have hsq : ‖b‖ ^ 2 ≤ ‖w‖ ^ 2 := by rw [← hab_eq, norm_add_sq_real]; linarith [sq_nonneg ‖a‖]
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg _)))
  have ha_mid : ‖a - (1 / 2 : ℝ) • w‖ ≤ (1 / 2 : ℝ) * ‖w‖ := by
    have hdiff : a - (1 / 2 : ℝ) • w = (1 / 2 : ℝ) • (a - b) := by
      rw [← hab_eq, smul_add, smul_sub]; module
    have hsq : ‖a - b‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [norm_sub_sq_real, ← hab_eq, norm_add_sq_real]; linarith
    have hab_le : ‖a - b‖ ≤ ‖w‖ := (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg _)))
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hab_le (by positivity)
  exact ⟨z, hzC, a, b, hz_x₀_le, (smul_inv_smul₀ ht_pos.ne' (z - x₀)).symm,
    (smul_inv_smul₀ ht_pos.ne' (T z - T x₀)).symm, hab_eq, ha_norm, hb_norm, ha_mid⟩

private lemma strongConvexOn_innerRegularCoderivative_step [CompleteSpace H]
    {g φ : H → ℝ} {T : H → H} {x₀ u₀ d₀ : H} {ξ ρ : ℝ} (hρ : 0 < ρ)
    (hc1 : ContDiffAt ℝ 1 g x₀) (hT_def : ∀ z, T z = gradient g z - ξ • z)
    (hφ_conv : ConvexOn ℝ (Metric.closedBall x₀ ρ) φ)
    (hφ_grad : ∀ z ∈ Metric.closedBall x₀ ρ, HasGradientAt φ (T z) z)
    (hm₀ : u₀ ∈ innerRegularCoderivative (fun z ↦ {gradient g z}) x₀ (gradient g x₀) d₀) :
    ξ * ‖d₀‖ ^ 2 ≤ ⟪u₀, d₀⟫_ℝ := by
  by_contra hlt; push Not at hlt
  let u' : H := u₀ - ξ • d₀
  have hu'_neg : ⟪u', d₀⟫_ℝ < 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; linarith
  let w : H := u' - d₀
  have hw_ne : w ≠ 0 := by
    intro h0
    have h1 : ⟪u', d₀⟫_ℝ = ‖d₀‖ ^ 2 := by
      rw [show u' = d₀ from sub_eq_zero.1 h0, real_inner_self_eq_norm_sq]
    linarith [sq_nonneg ‖d₀‖]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw_ne
  have hgap_pos : ‖u' + d₀‖ < ‖u' - d₀‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have h1 : ‖u' + d₀‖ ^ 2 = ‖u'‖ ^ 2 + 2 * ⟪u', d₀⟫_ℝ + ‖d₀‖ ^ 2 := norm_add_sq_real u' d₀
    have h2 : ‖u' - d₀‖ ^ 2 = ‖u'‖ ^ 2 - 2 * ⟪u', d₀⟫_ℝ + ‖d₀‖ ^ 2 := norm_sub_sq_real u' d₀
    linarith
  let c₀ : ℝ := 1 / 2 * ‖w‖ * (‖u' - d₀‖ - ‖u' + d₀‖)
  have hc₀ : 0 < c₀ := by positivity [sub_pos.2 hgap_pos]
  let ε : ℝ := c₀ / (2 * ((1 + |ξ|) * ‖w‖ + 1))
  have hε : 0 < ε := by positivity
  rw [mem_innerRegularCoderivative_iff, mem_regularCoderivative_iff,
    mem_frechetNormalCone_iff_exists_pos] at hm₀
  obtain ⟨δ, hδ, hcone⟩ := hm₀.2 ε hε
  obtain ⟨δg, hδg, hball_g⟩ := Metric.mem_nhds_iff.1
    ((continuousAt_gradient_of_contDiffAt hc1).tendsto.eventually
      (Metric.ball_mem_nhds (gradient g x₀) (half_pos hδ)))
  let t : ℝ := min (ρ / (4 * ‖w‖)) (min (δ / (4 * ‖w‖)) (δg / (4 * ‖w‖)))
  have ht_pos : 0 < t := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have htw_ρ : 2 * t * ‖w‖ < ρ := by
    have h1 : t ≤ ρ / (4 * ‖w‖) := min_le_left _ _
    calc 2 * t * ‖w‖ ≤ 2 * (ρ / (4 * ‖w‖)) * ‖w‖ := by gcongr
      _ = ρ / 2 := by field_simp; norm_num
      _ < ρ := half_lt_self hρ
  obtain ⟨z, _, a, b, hz_x₀_le, hz_x₀_eq, hTz_eq, hab_eq, ha_norm, hb_norm, ha_mid⟩ :=
    exists_minty_point_closedBall hρ ht_pos htw_ρ hφ_conv hφ_grad
  have hz_δ : ‖z - x₀‖ < δ := by
    have h1 : t ≤ δ / (4 * ‖w‖) := (min_le_right _ _).trans (min_le_left _ _)
    calc ‖z - x₀‖ ≤ 2 * t * ‖w‖ := hz_x₀_le
      _ ≤ 2 * (δ / (4 * ‖w‖)) * ‖w‖ := by gcongr
      _ = δ / 2 := by field_simp; norm_num
      _ < δ := half_lt_self hδ
  have hz_δg : dist z x₀ < δg := by
    rw [dist_eq_norm]
    have h1 : t ≤ δg / (4 * ‖w‖) := (min_le_right _ _).trans (min_le_right _ _)
    calc ‖z - x₀‖ ≤ 2 * t * ‖w‖ := hz_x₀_le
      _ ≤ 2 * (δg / (4 * ‖w‖)) * ‖w‖ := by gcongr
      _ = δg / 2 := by field_simp; norm_num
      _ < δg := half_lt_self hδg
  have hgrad_δ : ‖gradient g z - gradient g x₀‖ < δ := by
    have h1 : dist (gradient g z) (gradient g x₀) < δ / 2 := hball_g hz_δg
    rw [dist_eq_norm] at h1; linarith [half_lt_self hδ]
  have hcone_z := hcone (z, gradient g z) rfl (by rw [Prod.norm_def]; exact max_lt hz_δ hgrad_δ)
  change ⟪u₀, z - x₀⟫_ℝ - ⟪d₀, gradient g z - gradient g x₀⟫_ℝ ≤
    ε * ‖(z, gradient g z) - (x₀, gradient g x₀)‖ at hcone_z
  have hgz_eq : gradient g z - gradient g x₀ = t • (b + ξ • a) := calc
    gradient g z - gradient g x₀ = (T z - T x₀) + ξ • (z - x₀) := by
      rw [hT_def z, hT_def x₀, smul_sub]; abel
    _ = t • b + ξ • (t • a) := by rw [hTz_eq, hz_x₀_eq]
    _ = t • (b + ξ • a) := by rw [smul_comm ξ t a, ← smul_add]
  have hLHS_eq : ⟪u₀, z - x₀⟫_ℝ - ⟪d₀, gradient g z - gradient g x₀⟫_ℝ =
      t * (⟪u', a⟫_ℝ - ⟪d₀, b⟫_ℝ) := by
    have h1 : ⟪u₀, z - x₀⟫_ℝ = t * ⟪u₀, a⟫_ℝ := by rw [hz_x₀_eq, real_inner_smul_right]
    have h2 : ⟪d₀, gradient g z - gradient g x₀⟫_ℝ = t * (⟪d₀, b⟫_ℝ + ξ * ⟪d₀, a⟫_ℝ) := by
      rw [hgz_eq, real_inner_smul_right, inner_add_right,
        show ⟪d₀, ξ • a⟫_ℝ = ξ * ⟪d₀, a⟫_ℝ from real_inner_smul_right _ _ _]
    have h3 : ⟪u', a⟫_ℝ = ⟪u₀, a⟫_ℝ - ξ * ⟪d₀, a⟫_ℝ := by
      dsimp [u']; rw [inner_sub_left, real_inner_smul_left]
    rw [h1, h2, h3]; ring
  have hRHS_bd : ‖(z, gradient g z) - (x₀, gradient g x₀)‖ ≤ t * ((1 + |ξ|) * ‖w‖) := by
    rw [Prod.norm_def]
    change max ‖z - x₀‖ ‖gradient g z - gradient g x₀‖ ≤ t * ((1 + |ξ|) * ‖w‖)
    refine max_le ?_ ?_
    · rw [hz_x₀_eq, norm_smul, Real.norm_of_nonneg ht_pos.le]
      exact mul_le_mul_of_nonneg_left
        (ha_norm.trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith [abs_nonneg ξ])))
        ht_pos.le
    · rw [hgz_eq, norm_smul, Real.norm_of_nonneg ht_pos.le]
      refine mul_le_mul_of_nonneg_left ?_ ht_pos.le
      calc ‖b + ξ • a‖ ≤ ‖b‖ + ‖ξ • a‖ := norm_add_le _ _
        _ = ‖b‖ + |ξ| * ‖a‖ := by rw [norm_smul ξ a, Real.norm_eq_abs]
        _ ≤ ‖w‖ + |ξ| * ‖w‖ := by gcongr
        _ = (1 + |ξ|) * ‖w‖ := by ring
  have hupper : ⟪u', a⟫_ℝ - ⟪d₀, b⟫_ℝ ≤ c₀ / 2 := by
    have hmul : t * (⟪u', a⟫_ℝ - ⟪d₀, b⟫_ℝ) ≤ t * (ε * ((1 + |ξ|) * ‖w‖)) := by
      linarith [mul_le_mul_of_nonneg_left hRHS_bd hε.le]
    refine (le_of_mul_le_mul_left hmul ht_pos).trans ?_
    dsimp [ε]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg w, abs_nonneg ξ]
  have hlower : c₀ ≤ ⟪u', a⟫_ℝ - ⟪d₀, b⟫_ℝ := by
    let e : H := a - (1 / 2 : ℝ) • w
    have ha_e : a = (1 / 2 : ℝ) • w + e := by dsimp [e]; abel
    have hsplit : ⟪u', a⟫_ℝ - ⟪d₀, b⟫_ℝ = (1 / 2 : ℝ) * ‖w‖ ^ 2 + ⟪u' + d₀, e⟫_ℝ := by
      have hb' : b = w - a := by rw [← hab_eq]; abel
      rw [hb', inner_sub_right, ha_e, inner_add_right, inner_add_right,
        real_inner_smul_right, real_inner_smul_right]
      have hwd : ⟪u', w⟫_ℝ - ⟪d₀, w⟫_ℝ = ‖w‖ ^ 2 := by
        rw [← inner_sub_left]; exact real_inner_self_eq_norm_sq w
      have hed : ⟪u' + d₀, e⟫_ℝ = ⟪u', e⟫_ℝ + ⟪d₀, e⟫_ℝ := inner_add_left u' d₀ e
      linarith
    have hcs : -⟪u' + d₀, e⟫_ℝ ≤ ‖u' + d₀‖ * ((1 / 2 : ℝ) * ‖w‖) :=
      (neg_le_abs _).trans ((abs_real_inner_le_norm (u' + d₀) e).trans
        (mul_le_mul_of_nonneg_left ha_mid (norm_nonneg _)))
    dsimp [c₀]; change 1 / 2 * ‖w‖ * (‖u' - d₀‖ - ‖u' + d₀‖) ≤ _
    rw [hsplit]; have hwn : ‖u' - d₀‖ = ‖w‖ := rfl; rw [hwn]; nlinarith
  linarith

/-- **Strong convexity implies lower-definiteness of the second-order subdifferential**:
if `g : H → ℝ` is `C¹` at `x` and `ξ`-strongly convex on a neighborhood `U ∈ 𝓝 x` (`ξ : ℝ`
arbitrary), then `∂²g(x)` is `ξ`-lower-definite in any Hilbert space `H`. -/
theorem isLowerDefinite_innerSecondOrderSubdiff_of_strongConvexOn [CompleteSpace H]
    {U : Set H} {g : H → ℝ} {x : H} {ξ : ℝ} (hU : U ∈ 𝓝 x) (hg : ContDiffAt ℝ 1 g x)
    (hsc : StrongConvexOn U ξ g) :
    IsLowerDefinite (innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) x (gradient g x)) ξ := by
  intro d v hv
  rw [innerSecondOrderSubdiff_coe_eq_innerLimitingCoderivative_gradient hg d,
    mem_innerLimitingCoderivative_iff_exists_seq] at hv
  rcases hv with ⟨xn, vn, yn, dn, hmem, hxn, _, hdn, hvn⟩
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.1 (hg.eventually (by decide) :
    ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 1 g z)
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hcb_U : Metric.closedBall x (r / 2) ⊆ U := fun z hz ↦
    hball₁ (Metric.closedBall_subset_ball (by linarith [min_le_left r₁ r₂]) hz)
  have hcb_c1 : ∀ z ∈ Metric.closedBall x (r / 2), ContDiffAt ℝ 1 g z := fun z hz ↦
    hball₂ (Metric.closedBall_subset_ball (by linarith [min_le_right r₁ r₂]) hz)
  let φ : H → ℝ := fun z ↦ g z - ξ / 2 * ‖z‖ ^ 2
  have hsc_cb : StrongConvexOn (Metric.closedBall x (r / 2)) ξ g :=
    ⟨convex_closedBall x (r / 2), fun _ ha _ hb _ _ ha0 hb0 hab ↦
      hsc.2 (hcb_U ha) (hcb_U hb) ha0 hb0 hab⟩
  have hφ_conv : ConvexOn ℝ (Metric.closedBall x (r / 2)) φ :=
    strongConvexOn_iff_convex.1 hsc_cb
  let T : H → H := fun z ↦ gradient g z - ξ • z
  have hφ_grad : ∀ z ∈ Metric.closedBall x (r / 2), HasGradientAt φ (T z) z := fun z hz ↦ by
    have hg_grad : HasGradientAt g (gradient g z) z := by
      rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
      exact hasFDerivAt_gradient_of_contDiffAt (hcb_c1 z hz)
    have hsq_grad : HasGradientAt (fun y : H ↦ ξ / 2 * ‖y‖ ^ 2) (ξ • z) z := by
      rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
      refine ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (ξ / 2)).congr_fderiv ?_
      ext w; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left]; ring
    rw [hasGradientAt_iff_hasFDerivAt, map_sub]
    exact (hasGradientAt_iff_hasFDerivAt.1 hg_grad).sub (hasGradientAt_iff_hasFDerivAt.1 hsq_grad)
  have hstep : ∀ᶠ n in atTop, ξ * ‖dn n‖ ^ 2 ≤ ⟪vn n, dn n⟫_ℝ := by
    filter_upwards [hxn.eventually (Metric.ball_mem_nhds x (by positivity : 0 < r / 4))] with n hn
    have hm₀ := hmem n
    have hy₀ : yn n = gradient g (xn n) := (mem_innerRegularCoderivative_iff.1 hm₀).1
    rw [hy₀] at hm₀
    have hxn_cb : xn n ∈ Metric.closedBall x (r / 2) :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hn)
    have hC_sub : Metric.closedBall (xn n) (r / 4) ⊆ Metric.closedBall x (r / 2) := fun z hz ↦
      Metric.mem_closedBall.2 (by
        linarith [dist_triangle z (xn n) x, Metric.mem_closedBall.1 hz, Metric.mem_ball.1 hn])
    exact strongConvexOn_innerRegularCoderivative_step (by positivity : 0 < r / 4)
      (hcb_c1 (xn n) hxn_cb) (fun _ ↦ rfl)
      (hφ_conv.subset hC_sub (convex_closedBall (xn n) (r / 4)))
      (fun z hz ↦ hφ_grad z (hC_sub hz)) hm₀
  exact le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := ξ)).mul (hdn.norm.pow 2))
    (hvn.inner hdn) hstep

end LowerDefinite

/-! ### Part 3: Surjective Existence for Lower-Definite Second-Order Subdifferentials -/

section SurjectiveExistence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Surjective lower-definite existence**: if `g : H → ℝ` is `C¹` at `xBar` with locally
Lipschitz gradient at `xBar`, `∂²g(xBar)` is `ξ`-lower-definite with `0 < ξ`, and `w ≠ 0`, then
there exists `d ≠ 0` such that `-w ∈ ∂²g(xBar)(d)`. -/
theorem exists_ne_zero_neg_mem_innerSecondOrderSubdiff {g : H → ℝ} {xBar w : H} {ξ : ℝ}
    (hg : ContDiffAt ℝ 1 g xBar) (hLip : LocallyLipschitzAt (gradient g) xBar)
    (hld : IsLowerDefinite (innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) xBar (gradient g xBar))
      ξ)
    (hξ : 0 < ξ) (hw : w ≠ 0) :
    ∃ d ≠ 0, -w ∈ innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) xBar (gradient g xBar) d := by
  obtain ⟨_, R, hR, hLipU⟩ := hLip.exists_ball_lipschitzOnWith
  obtain ⟨A, hA⟩ := nonempty_bouligandJacobian (Metric.ball_mem_nhds xBar hR) hLipU
  have hmem : ∀ v : H, ContinuousLinearMap.adjoint A v ∈
      innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) xBar (gradient g xBar) v := fun v ↦ by
    rw [innerSecondOrderSubdiff_coe_eq_innerLimitingCoderivative_gradient hg v]
    exact adjoint_mem_innerLimitingCoderivative_of_mem_bouligandJacobian hLip hA v
  have hinj : Function.Injective (ContinuousLinearMap.adjoint A) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hle := hld.apply (hmem v)
    rw [hv, inner_zero_left] at hle
    have hsq : ‖v‖ ^ 2 ≤ 0 := le_of_mul_le_mul_left (by simpa only [mul_zero] using hle) hξ
    exact norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg v]) (norm_nonneg v))
  have hsurj : Function.Surjective (ContinuousLinearMap.adjoint A) :=
    LinearMap.injective_iff_surjective.1
      (show Function.Injective (ContinuousLinearMap.adjoint A).toLinearMap from hinj)
  obtain ⟨d, hd⟩ := hsurj (-w)
  refine ⟨d, fun hd0 ↦ hw ?_, hd ▸ hmem d⟩
  have hneg : -w = 0 := by rw [← hd, hd0, map_zero]
  exact neg_eq_zero.1 hneg

/-- **Regularized second-order Newton direction existence**: if `∂²g(xBar)` is `ξ`-lower-definite
(`ξ : ℝ` arbitrary), `0 < ζ`, `ζ - ξ ≤ ρ`, and `w ≠ 0`, then there exists `d ≠ 0` such that
`-(w + ρ • d) ∈ ∂²g(xBar)(d)`. -/
theorem exists_ne_zero_neg_add_smul_mem_innerSecondOrderSubdiff {g : H → ℝ} {xBar w : H}
    {ξ ζ ρ : ℝ} (hg : ContDiffAt ℝ 1 g xBar) (hLip : LocallyLipschitzAt (gradient g) xBar)
    (hld : IsLowerDefinite (innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) xBar (gradient g xBar))
      ξ)
    (hζ : 0 < ζ) (hρ : ζ - ξ ≤ ρ) (hw : w ≠ 0) :
    ∃ d ≠ 0,
      -(w + ρ • d) ∈ innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) xBar (gradient g xBar) d := by
  obtain ⟨_, R, hR, hLipU⟩ := hLip.exists_ball_lipschitzOnWith
  obtain ⟨A, hA⟩ := nonempty_bouligandJacobian (Metric.ball_mem_nhds xBar hR) hLipU
  have hmem : ∀ v : H, ContinuousLinearMap.adjoint A v ∈
      innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) xBar (gradient g xBar) v := fun v ↦ by
    rw [innerSecondOrderSubdiff_coe_eq_innerLimitingCoderivative_gradient hg v]
    exact adjoint_mem_innerLimitingCoderivative_of_mem_bouligandJacobian hLip hA v
  let B : H →L[ℝ] H := ContinuousLinearMap.adjoint A + ρ • ContinuousLinearMap.id ℝ H
  have hB_ld : ∀ v : H, ζ * ‖v‖ ^ 2 ≤ ⟪B v, v⟫_ℝ := fun v ↦ by
    have hle := hld.apply (hmem v)
    change ⟪ContinuousLinearMap.adjoint A v + ρ • v, v⟫_ℝ ≥ _
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hξρ : ζ ≤ ξ + ρ := by linarith
    nlinarith [sq_nonneg ‖v‖]
  have hinj : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hle := hB_ld v
    rw [hv, inner_zero_left] at hle
    have hsq : ‖v‖ ^ 2 ≤ 0 := le_of_mul_le_mul_left (by simpa only [mul_zero] using hle) hζ
    exact norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg v]) (norm_nonneg v))
  have hsurj : Function.Surjective B :=
    LinearMap.injective_iff_surjective.1 (show Function.Injective B.toLinearMap from hinj)
  obtain ⟨d, hd⟩ := hsurj (-w)
  have hadj_eq : ContinuousLinearMap.adjoint A d = -(w + ρ • d) := by
    change ContinuousLinearMap.adjoint A d + ρ • d = -w at hd
    rw [eq_sub_iff_add_eq.2 hd]; abel
  refine ⟨d, fun hd0 ↦ hw ?_, hadj_eq ▸ hmem d⟩
  have hneg : -w = 0 := by rw [← hd, hd0, map_zero]
  exact neg_eq_zero.1 hneg

/-- **Descent inequality for regularized second-order Newton directions**: if `∂²g(xBar)` is
`ξ`-lower-definite, `ζ - ξ ≤ ρ`, and `-(w + ρ • d) ∈ ∂²g(xBar)(d)`, then
`⟪w, d⟫_ℝ ≤ -ζ * ‖d‖ ^ 2`. -/
theorem inner_le_neg_mul_norm_sq_of_mem_innerSecondOrderSubdiff {g : H → ℝ} {xBar w d : H}
    {ξ ζ ρ : ℝ}
    (hld : IsLowerDefinite (innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) xBar (gradient g xBar))
      ξ)
    (hρ : ζ - ξ ≤ ρ)
    (hmem : -(w + ρ • d) ∈
      innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) xBar (gradient g xBar) d) :
    ⟪w, d⟫_ℝ ≤ -ζ * ‖d‖ ^ 2 := by
  have hle := hld.apply hmem
  rw [inner_neg_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hle
  have hξρ : ζ ≤ ξ + ρ := by linarith
  nlinarith [sq_nonneg ‖d‖]

end SurjectiveExistence

/-! ### Part 4: Strong Local Monotonicity and Strong Metric Regularity (`[MR3823783]`) -/

section StrongMonotonicityAndSMR

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Clarke Jacobian lower-definiteness**: if `g` is `C¹` at `xBar` with locally Lipschitz
gradient at `xBar` and `∂²g(xBar)` is `ξ`-lower-definite, then every
`M ∈ clarkeJacobian (gradient g) xBar` satisfies `ξ * ‖d‖ ^ 2 ≤ ⟪M d, d⟫_ℝ`. -/
theorem lowerDefinite_clarkeJacobian_of_isLowerDefinite_innerSecondOrderSubdiff {g : H → ℝ}
    {xBar : H} {ξ : ℝ} (hg : ContDiffAt ℝ 1 g xBar) (hLip : LocallyLipschitzAt (gradient g) xBar)
    (hld : IsLowerDefinite (innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) xBar (gradient g xBar))
      ξ) :
    ∀ M ∈ clarkeJacobian (gradient g) xBar, ∀ d : H, ξ * ‖d‖ ^ 2 ≤ ⟪M d, d⟫_ℝ := by
  intro M hM d
  have hS_conv : Convex ℝ {A : H →L[ℝ] H | ξ * ‖d‖ ^ 2 ≤ ⟪A d, d⟫_ℝ} := by
    intro A hA B hB a b ha hb hab
    change ξ * ‖d‖ ^ 2 ≤ ⟪a • A d + b • B d, d⟫_ℝ
    calc ξ * ‖d‖ ^ 2 = a * (ξ * ‖d‖ ^ 2) + b * (ξ * ‖d‖ ^ 2) := by
          rw [← add_mul, hab, one_mul]
      _ ≤ a * ⟪A d, d⟫_ℝ + b * ⟪B d, d⟫_ℝ :=
          add_le_add (mul_le_mul_of_nonneg_left hA ha) (mul_le_mul_of_nonneg_left hB hb)
      _ = ⟪a • A d + b • B d, d⟫_ℝ := by
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rw [clarkeJacobian_def] at hM
  refine convexHull_min (fun A hA ↦ ?_) hS_conv hM
  have hmem : ContinuousLinearMap.adjoint A d ∈
      innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) xBar (gradient g xBar) d := by
    rw [innerSecondOrderSubdiff_coe_eq_innerLimitingCoderivative_gradient hg d]
    exact adjoint_mem_innerLimitingCoderivative_of_mem_bouligandJacobian hLip hA d
  have hle := hld.apply hmem
  rwa [ContinuousLinearMap.adjoint_inner_left, real_inner_comm] at hle

/-- **Maximal-rank Clarke Jacobian from positive lower-definiteness**: if `0 < ξ` and `∂²g(xBar)`
is `ξ`-lower-definite, then `HasMaximalRankClarkeJacobian (gradient g) xBar`. -/
theorem hasMaximalRankClarkeJacobian_gradient_of_isLowerDefinite {g : H → ℝ} {xBar : H} {ξ : ℝ}
    (hg : ContDiffAt ℝ 1 g xBar) (hLip : LocallyLipschitzAt (gradient g) xBar)
    (hld : IsLowerDefinite (innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) xBar (gradient g xBar))
      ξ)
    (hξ : 0 < ξ) : HasMaximalRankClarkeJacobian (gradient g) xBar := by
  rw [hasMaximalRankClarkeJacobian_iff_forall_injective rfl]
  intro M hM
  rw [injective_iff_map_eq_zero]
  intro d hd
  have hle := lowerDefinite_clarkeJacobian_of_isLowerDefinite_innerSecondOrderSubdiff hg hLip hld M
    hM d
  rw [hd, inner_zero_left] at hle
  have hsq : ‖d‖ ^ 2 ≤ 0 := le_of_mul_le_mul_left (by simpa only [mul_zero] using hle) hξ
  exact norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg d]) (norm_nonneg d))

/-- **Strong metric regularity of `gradient g`**: if `g` is `C¹` at `xBar` with locally Lipschitz
gradient and `∂²g(xBar)` is `ξ`-lower-definite with `0 < ξ`, then `z ↦ {gradient g z}` is
strongly metrically regular around `(xBar, gradient g xBar)`. -/
theorem isStronglyMetricallyRegularAround_gradient_of_isLowerDefinite {g : H → ℝ} {xBar : H}
    {ξ : ℝ} (hg : ContDiffAt ℝ 1 g xBar) (hLip : LocallyLipschitzAt (gradient g) xBar)
    (hld : IsLowerDefinite (innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) xBar (gradient g xBar))
      ξ)
    (hξ : 0 < ξ) :
    IsStronglyMetricallyRegularAround (fun z ↦ {gradient g z}) xBar (gradient g xBar) := by
  obtain ⟨r, hr, r', hr', H, _, _, hRight, hLeft, L, hLipH⟩ :=
    hLip.clarke_inverse_function rfl
      (hasMaximalRankClarkeJacobian_gradient_of_isLowerDefinite hg hLip hld hξ)
  refine ⟨Set.mem_singleton _, r, hr, r', hr', H, L, hLipH, ?_, fun y hy ↦ ?_,
    fun x hx y hy hmem ↦ ?_⟩
  · exact hLeft xBar (Metric.mem_ball_self hr) (Metric.mem_ball_self hr')
  · exact ⟨(hRight y hy).1, Set.mem_singleton_iff.2 (hRight y hy).2.symm⟩
  · rw [Set.mem_singleton_iff.1 hmem] at hy ⊢
    exact (hLeft x hx hy).symm

/-- **Strong local monotonicity of `gradient g`**: if `g` is `C¹` at `xBar` with locally Lipschitz
gradient and `∂²g(xBar)` is `ξ`-lower-definite, then for every `r < ξ`, `gradient g` is strongly
monotone with modulus `r` on a closed ball around `xBar`. -/
theorem exists_strongMonotone_closedBall_of_isLowerDefinite {g : H → ℝ} {xBar : H} {ξ : ℝ}
    (hg : ContDiffAt ℝ 1 g xBar) (hLip : LocallyLipschitzAt (gradient g) xBar)
    (hld : IsLowerDefinite (innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) xBar (gradient g xBar))
      ξ)
    {r : ℝ} (hr : r < ξ) :
    ∃ ε > (0 : ℝ), ∀ x ∈ Metric.closedBall xBar ε, ∀ y ∈ Metric.closedBall xBar ε,
      r * ‖x - y‖ ^ 2 ≤ ⟪gradient g x - gradient g y, x - y⟫_ℝ := by
  let δ : ℝ := ξ - r
  have hδ : 0 < δ := sub_pos.2 hr
  obtain ⟨ρ, hρ, hcj⟩ := hLip.clarkeJacobian_ball_subset_add_ball hδ
  obtain ⟨_, R, hR, hLipR⟩ := hLip.exists_ball_lipschitzOnWith
  let ε : ℝ := min ρ R / 2
  have hε : 0 < ε := by positivity
  refine ⟨ε, hε, fun x hx y hy ↦ ?_⟩
  by_cases hxy : x = y
  · simp [hxy]
  have hcb_ρ : Metric.closedBall xBar ε ⊆ Metric.ball xBar ρ := fun z hz ↦
    Metric.mem_ball.2 ((Metric.mem_closedBall.1 hz).trans_lt (by
      calc ε < min ρ R := half_lt_self (lt_min hρ hR)
        _ ≤ ρ := min_le_left _ _))
  have hcb_R : Metric.closedBall xBar ε ⊆ Metric.ball xBar R := fun z hz ↦
    Metric.mem_ball.2 ((Metric.mem_closedBall.1 hz).trans_lt (by
      calc ε < min ρ R := half_lt_self (lt_min hρ hR)
        _ ≤ R := min_le_right _ _))
  let φ : H → ℝ := fun z ↦ ⟪x - y, gradient g z⟫_ℝ
  have hφ_seg : ∀ z ∈ segment ℝ x y, IsLocallyLipschitzAt φ z := fun z hz ↦ by
    have hz_R : z ∈ Metric.ball xBar R := hcb_R ((convex_closedBall xBar ε).segment_subset hx hy hz)
    rw [← locallyLipschitzAt_iff_isLocallyLipschitzAt]
    exact ((innerSL ℝ (x - y)).lipschitzWith.locallyLipschitzAt (gradient g z)).comp
      (hLipR.locallyLipschitzAt (Metric.isOpen_ball.mem_nhds hz_R))
  obtain ⟨z, hz_open, ζ, hζ, hmv⟩ := exists_mem_openSegment_clarkeSubdiff_eq hxy hφ_seg
  have hz_cb : z ∈ Metric.closedBall xBar ε :=
    (convex_closedBall xBar ε).segment_subset hx hy (openSegment_subset_segment ℝ x y hz_open)
  have hζ_img := clarkeSubdiff_comp_eq_of_hasStrictFDerivAt
    (Metric.isOpen_ball.mem_nhds (hcb_R hz_cb)) hLipR
    ((innerSL ℝ (x - y)).hasStrictFDerivAt (x := gradient g z))
  change ζ ∈ clarkeSubdiff ((innerSL ℝ (x - y)) ∘ gradient g) z at hζ
  rw [hζ_img] at hζ
  obtain ⟨M, hM, rfl⟩ := hζ
  obtain ⟨M₀, hM₀, E, hE, hME⟩ := Set.mem_add.1 (hcj z (hcb_ρ hz_cb) hM)
  have hE_norm : ‖E‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hE
  have hM₀_ld := lowerDefinite_clarkeJacobian_of_isLowerDefinite_innerSecondOrderSubdiff hg hLip hld
    M₀ hM₀ (x - y)
  have hE_bd : ‖E (x - y)‖ ≤ δ * ‖x - y‖ :=
    (E.le_opNorm (x - y)).trans (mul_le_mul_of_nonneg_right hE_norm.le (norm_nonneg _))
  have hcs : -⟪E (x - y), x - y⟫_ℝ ≤ δ * ‖x - y‖ ^ 2 :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm (E (x - y)) (x - y)).trans (by
      calc ‖E (x - y)‖ * ‖x - y‖ ≤ (δ * ‖x - y‖) * ‖x - y‖ :=
            mul_le_mul_of_nonneg_right hE_bd (norm_nonneg _)
        _ = δ * ‖x - y‖ ^ 2 := by ring))
  have hM_ld : r * ‖x - y‖ ^ 2 ≤ ⟪M (x - y), x - y⟫_ℝ := by
    rw [← hME, add_apply, inner_add_left]
    dsimp [δ] at hcs
    linarith
  have hmv' : ⟪gradient g x - gradient g y, x - y⟫_ℝ = ⟪M (x - y), x - y⟫_ℝ := by
    have h1 : φ y - φ x = (innerSL ℝ (x - y)).comp M (y - x) := hmv
    change ⟪x - y, gradient g y⟫_ℝ - ⟪x - y, gradient g x⟫_ℝ = ⟪x - y, M (y - x)⟫_ℝ at h1
    rw [real_inner_comm (x - y) (gradient g x - gradient g y), inner_sub_right,
      real_inner_comm (x - y) (M (x - y))]
    rw [← neg_sub x y, map_neg, inner_neg_right] at h1
    linarith
  linarith

end StrongMonotonicityAndSMR

/-! ### Part 5: Semismoothly Differentiable Functions (`IsSemismoothlyDiffAt`) -/

section SemismoothlyDiff

section DefAndAffine

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A real-valued function `g : H → ℝ` is **semismoothly differentiable** at `xBar` if `g` is
`C¹` at `xBar` and its gradient mapping `gradient g` is semismooth at `xBar` with respect to
`VariationalAnalysis.clarkeJacobian (gradient g)`. -/
def IsSemismoothlyDiffAt (g : H → ℝ) (xBar : H) : Prop :=
  ContDiffAt ℝ 1 g xBar ∧
    Optimization.IsSemismoothWrtAt (gradient g) (VariationalAnalysis.clarkeJacobian (gradient g))
      xBar

/-- Definitional unfolding of `VariationalAnalysis.IsSemismoothlyDiffAt`. -/
theorem isSemismoothlyDiffAt_def (g : H → ℝ) (xBar : H) :
    IsSemismoothlyDiffAt g xBar =
      (ContDiffAt ℝ 1 g xBar ∧
        Optimization.IsSemismoothWrtAt (gradient g)
          (VariationalAnalysis.clarkeJacobian (gradient g)) xBar) := rfl

/-- Membership equivalence for `VariationalAnalysis.IsSemismoothlyDiffAt`. -/
@[simp, grind =]
theorem isSemismoothlyDiffAt_iff {g : H → ℝ} {xBar : H} :
    IsSemismoothlyDiffAt g xBar ↔
      ContDiffAt ℝ 1 g xBar ∧
        Optimization.IsSemismoothWrtAt (gradient g)
          (VariationalAnalysis.clarkeJacobian (gradient g)) xBar := Iff.rfl

/-- `IsSemismoothlyDiffAt g xBar` implies `ContDiffAt ℝ 1 g xBar`. -/
theorem IsSemismoothlyDiffAt.contDiffAt {g : H → ℝ} {xBar : H}
    (h : IsSemismoothlyDiffAt g xBar) : ContDiffAt ℝ 1 g xBar := h.1

/-- `IsSemismoothlyDiffAt g xBar` implies `IsSemismoothWrtAt` for `gradient g`. -/
theorem IsSemismoothlyDiffAt.isSemismoothWrtAt {g : H → ℝ} {xBar : H}
    (h : IsSemismoothlyDiffAt g xBar) :
    Optimization.IsSemismoothWrtAt (gradient g)
      (VariationalAnalysis.clarkeJacobian (gradient g)) xBar := h.2

/-- `IsSemismoothlyDiffAt g xBar` implies `LocallyLipschitzAt (gradient g) xBar`. -/
theorem IsSemismoothlyDiffAt.locallyLipschitzAt_gradient {g : H → ℝ} {xBar : H}
    (h : IsSemismoothlyDiffAt g xBar) : LocallyLipschitzAt (gradient g) xBar := h.2.1

/-- **Affine-subtraction invariance of `IsSemismoothlyDiffAt`**: subtracting `z ↦ ⟪c, z⟫ + α`
preserves `IsSemismoothlyDiffAt`. -/
theorem isSemismoothlyDiffAt_sub_affine {g : H → ℝ} {xBar : H}
    (h : IsSemismoothlyDiffAt g xBar) (c : H) (α : ℝ) :
    IsSemismoothlyDiffAt (fun z ↦ g z - (⟪c, z⟫_ℝ + α)) xBar := by
  have haff : ContDiff ℝ 1 (fun z : H ↦ ⟪c, z⟫_ℝ + α) :=
    ((innerSL ℝ c).contDiff.add contDiff_const).of_le le_top
  have hg1 : ContDiffAt ℝ 1 (fun z ↦ g z - (⟪c, z⟫_ℝ + α)) xBar := h.1.sub haff.contDiffAt
  have hev_diff : ∀ᶠ z in 𝓝 xBar, DifferentiableAt ℝ g z :=
    (h.1.eventually (by decide)).mono fun _ hz ↦ hz.differentiableAt one_ne_zero
  let g₁ : H → ℝ := fun z ↦ g z - (⟪c, z⟫_ℝ + α)
  have hev_grad : gradient g₁ =ᶠ[𝓝 xBar] fun z ↦ gradient g z - c :=
    hev_diff.mono fun z hz ↦ gradient_sub_affine_eq hz c α
  have hev_cj : ∀ᶠ y in 𝓝 xBar, clarkeJacobian (gradient g₁) y = clarkeJacobian (gradient g) y :=
    hev_grad.eventually_nhds.mono fun y hy ↦ by
      rw [clarkeJacobian_congr_nhds hy, clarkeJacobian_sub_const]
  have hcj_eq : clarkeJacobian (gradient g₁) xBar = clarkeJacobian (gradient g) xBar :=
    hev_cj.self_of_nhds
  obtain ⟨⟨K, U, hU, hLip⟩, husc, ⟨D, hD⟩, happrox⟩ := h.2
  have hadd : Tendsto (fun dh : H ↦ xBar + dh) (𝓝 0) (𝓝 xBar) := by
    simpa only [add_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : H ↦ xBar) (𝓝 0) (𝓝 xBar)).add
        (continuous_id'.tendsto (0 : H))
  refine ⟨hg1, ?_, ?_, ⟨D, ?_⟩, ?_⟩
  · obtain ⟨V, hV_sub, hV_open, hxV⟩ := eventually_nhds_iff.1 hev_grad
    refine ⟨K, U ∩ V, Filter.inter_mem hU (hV_open.mem_nhds hxV),
      lipschitzOnWith_iff_dist_le_mul.2 fun a ha b hb ↦ ?_⟩
    rw [hV_sub a ha.2, hV_sub b hb.2, dist_eq_norm,
      show (gradient g a - c) - (gradient g b - c) = gradient g a - gradient g b by abel,
      ← dist_eq_norm]
    exact (lipschitzOnWith_iff_dist_le_mul.1 hLip) a ha.1 b hb.1
  · refine ⟨hcj_eq ▸ husc.1, fun ε hε ↦ ?_⟩
    filter_upwards [husc.2 ε hε, hev_cj] with y hy hy_cj
    rw [hy_cj, hcj_eq]; exact hy
  · intro v
    refine (hD v).congr' ?_
    have ht_smul : Tendsto (fun t : ℝ ↦ xBar + t • v) (𝓝[>] 0) (𝓝 xBar) := by
      simpa only [zero_smul, add_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ xBar) (𝓝[>] 0) (𝓝 xBar)).add
          (((continuous_id'.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).smul_const v)
    filter_upwards [ht_smul.eventually hev_grad,
      Filter.Eventually.of_forall fun _ ↦ hev_grad.self_of_nhds] with t ht h0
    rw [ht, h0, show (gradient g (xBar + t • v) - c) - (gradient g xBar - c) =
      gradient g (xBar + t • v) - gradient g xBar by abel]
  · intro ε hε
    filter_upwards [happrox ε hε, hadd.eventually hev_grad,
      hadd.eventually hev_cj] with dh hdh hgrad_dh hcj_dh M hM
    rw [hcj_dh] at hM
    have h0 := hev_grad.self_of_nhds
    dsimp only at h0
    have hsub : gradient g₁ (xBar + dh) - gradient g₁ xBar =
        gradient g (xBar + dh) - gradient g xBar := by rw [hgrad_dh, h0]; abel
    rw [hsub]; exact hdh M hM

/-- **Affine-addition invariance of `IsSemismoothlyDiffAt`**: adding `z ↦ ⟪c, z⟫ + α` preserves
`IsSemismoothlyDiffAt`. -/
theorem isSemismoothlyDiffAt_add_affine {g : H → ℝ} {xBar : H}
    (h : IsSemismoothlyDiffAt g xBar) (c : H) (α : ℝ) :
    IsSemismoothlyDiffAt (fun z ↦ g z + (⟪c, z⟫_ℝ + α)) xBar := by
  have h1 := isSemismoothlyDiffAt_sub_affine h (-c) (-α)
  have hfun (z : H) : g z - (⟪-c, z⟫_ℝ + -α) = g z + (⟪c, z⟫_ℝ + α) := by
    simp only [inner_neg_left]; ring
  simpa only [hfun] using h1

end DefAndAffine

section FiniteDimSemismooth

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **$C^2$ sufficiency**: if `g : H → ℝ` is `C²` at `xBar` on a finite-dimensional inner product
space `H`, then `g` is semismoothly differentiable at `xBar`. -/
theorem isSemismoothlyDiffAt_of_contDiffAt_two {g : H → ℝ} {xBar : H} (hg : ContDiffAt ℝ 2 g xBar) :
    IsSemismoothlyDiffAt g xBar := by
  have hc1 : ContDiffAt ℝ 1 g xBar := hg.of_le one_le_two
  have hgrad_c1 : ContDiffAt ℝ 1 (gradient g) xBar :=
    (InnerProductSpace.toDual ℝ H).symm.contDiff.contDiffAt.comp xBar
      (hg.fderiv_right (m := 1) (by norm_num))
  obtain ⟨K, U, hU, hLip⟩ := hgrad_c1.locallyLipschitzAt
  refine ⟨hc1, ⟨K, U, hU, hLip⟩, Optimization.isCompactUSCAt_clarkeJacobian hU hLip,
    ⟨fderiv ℝ (gradient g) xBar,
      (hgrad_c1.differentiableAt one_ne_zero).hasFDerivAt.hasRightDirDerivAt⟩,
    fun ε hε ↦ ?_⟩
  have hadd : Tendsto (fun dh : H ↦ xBar + dh) (𝓝 0) (𝓝 xBar) := by
    simpa only [add_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : H ↦ xBar) (𝓝 0) (𝓝 xBar)).add
        (continuous_id'.tendsto (0 : H))
  have hev_c1 : ∀ᶠ y in 𝓝 xBar, ContDiffAt ℝ 1 (gradient g) y := hgrad_c1.eventually (by decide)
  have hev_cj : ∀ᶠ h in 𝓝 (0 : H),
      clarkeJacobian (gradient g) (xBar + h) = {fderiv ℝ (gradient g) (xBar + h)} :=
    (hadd.eventually hev_c1).mono fun h hh ↦
      (hh.hasStrictFDerivAt_fderiv one_ne_zero).clarkeJacobian_eq_singleton
  have hdiff0 : ∀ᶠ h in 𝓝 (0 : H),
      ‖gradient g (xBar + h) - gradient g xBar - fderiv ℝ (gradient g) xBar h‖ ≤
        (ε / 2) * ‖h‖ := by
    have hfd := (hgrad_c1.differentiableAt one_ne_zero).hasFDerivAt.isLittleO.bound (half_pos hε)
    exact (hadd.eventually hfd).mono fun h hh ↦ by simpa [add_sub_cancel_left] using hh
  have hcont_fd : ∀ᶠ h in 𝓝 (0 : H),
      ‖fderiv ℝ (gradient g) (xBar + h) - fderiv ℝ (gradient g) xBar‖ ≤ ε / 2 :=
    (hadd.eventually ((hgrad_c1.continuousAt_fderiv one_ne_zero).tendsto.eventually
      (Metric.closedBall_mem_nhds _ (half_pos hε)))).mono fun h hh ↦ by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hh
  filter_upwards [hev_cj, hdiff0, hcont_fd] with h hcj h1 h2 M hM
  rw [hcj, Set.mem_singleton_iff] at hM; subst hM
  calc ‖gradient g (xBar + h) - gradient g xBar - fderiv ℝ (gradient g) (xBar + h) h‖
      = ‖(gradient g (xBar + h) - gradient g xBar - fderiv ℝ (gradient g) xBar h) -
          (fderiv ℝ (gradient g) (xBar + h) - fderiv ℝ (gradient g) xBar) h‖ := by
        simp only [sub_apply]; abel_nf
    _ ≤ ‖gradient g (xBar + h) - gradient g xBar - fderiv ℝ (gradient g) xBar h‖ +
          ‖(fderiv ℝ (gradient g) (xBar + h) - fderiv ℝ (gradient g) xBar) h‖ :=
        norm_sub_le _ _
    _ ≤ (ε / 2) * ‖h‖ + (ε / 2) * ‖h‖ :=
        add_le_add h1 ((ContinuousLinearMap.le_opNorm _ h).trans
          (mul_le_mul_of_nonneg_right h2 (norm_nonneg h)))
    _ = ε * ‖h‖ := by ring

/-- **$o(\|x - \bar{x}\|)$ second-order coderivative approximation**: if `g : H → ℝ` is
semismoothly differentiable at `xBar` on finite-dimensional `H`, then for every `ε > 0`,
for all `x` sufficiently close to `xBar` and every `z ∈ ∂²g(x)(xBar - x)`,
`‖gradient g x - gradient g xBar + z‖ ≤ ε * ‖x - xBar‖`. -/
theorem eventually_norm_grad_sub_add_le_of_isSemismoothlyDiffAt {g : H → ℝ} {xBar : H}
    (h : IsSemismoothlyDiffAt g xBar) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 xBar,
      ∀ z ∈ innerSecondOrderSubdiff (fun y ↦ (g y : EReal)) x (gradient g x) (xBar - x),
        ‖gradient g x - gradient g xBar + z‖ ≤ ε * ‖x - xBar‖ := by
  have hev_c1 : ∀ᶠ x in 𝓝 xBar, ContDiffAt ℝ 1 g x := h.1.eventually (by decide)
  obtain ⟨K, U, hU, hLip⟩ := h.2.1
  have hev_U : ∀ᶠ x in 𝓝 xBar, U ∈ 𝓝 x :=
    Filter.Eventually.mono (interior_mem_nhds.2 hU) fun _ hx ↦
      Filter.mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset
  have hss : ∀ᶠ x in 𝓝 xBar,
      ∀ M ∈ clarkeJacobian (gradient g) x, ‖gradient g x - gradient g xBar - M (x - xBar)‖ ≤
        ε * ‖x - xBar‖ := by
    have ht : Tendsto (fun x : H ↦ x - xBar) (𝓝 xBar) (𝓝 0) := by
      simpa only [sub_self] using (continuous_id'.tendsto xBar).sub_const xBar
    filter_upwards [ht.eventually (h.2.2.2.2 ε hε)] with x hx M hM
    simpa only [add_sub_cancel] using hx M (by simpa only [add_sub_cancel] using hM)
  filter_upwards [hev_c1, hev_U, hss] with x hx_c1 hx_U hx_ss z hz
  have hx_lip : LocallyLipschitzAt (gradient g) x := ⟨K, U, hx_U, hLip⟩
  rw [innerSecondOrderSubdiff_coe_eq_innerLimitingSubdiff_inner hx_c1 hx_lip (xBar - x)] at hz
  have hz_cg : z ∈ clarkeGradSubdiff (fun y ↦ ⟪xBar - x, gradient g y⟫_ℝ) x := by
    have hloc : IsLocallyLipschitzAt (fun y ↦ ⟪xBar - x, gradient g y⟫_ℝ) x := by
      rw [← locallyLipschitzAt_iff_isLocallyLipschitzAt]
      exact ((innerSL ℝ (xBar - x)).lipschitzWith.locallyLipschitzAt (gradient g x)).comp hx_lip
    rw [clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff hloc]
    exact subset_convexHull ℝ _ hz
  have hcg_eq := clarkeGradSubdiff_comp_eq_of_hasStrictFDerivAt (G := gradient g)
    (f := fun y : H ↦ ⟪xBar - x, y⟫_ℝ) hx_U hLip
    ((innerSL ℝ (xBar - x)).hasStrictFDerivAt (x := gradient g x))
  change z ∈ clarkeGradSubdiff ((fun y : H ↦ ⟪xBar - x, y⟫_ℝ) ∘ gradient g) x at hz_cg
  rw [hcg_eq] at hz_cg
  obtain ⟨M, hM, rfl⟩ := hz_cg
  have hgrad_inner : gradient (fun y : H ↦ ⟪xBar - x, y⟫_ℝ) (gradient g x) = xBar - x := by
    have h1 : HasGradientAt (fun y : H ↦ ⟪xBar - x, y⟫_ℝ) (xBar - x) (gradient g x) := by
      rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
      exact (innerSL ℝ (xBar - x)).hasFDerivAt
    exact h1.gradient
  dsimp only
  rw [hgrad_inner, adjoint_eq_self_of_mem_clarkeJacobian_gradient hx_c1 hM]
  have hM_sub : M (xBar - x) = -M (x - xBar) := by rw [← neg_sub x xBar, map_neg]
  rw [hM_sub, ← sub_eq_add_neg]
  exact hx_ss M hM

end FiniteDimSemismooth

end SemismoothlyDiff

/-! ### Part 6: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma gradient_half_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (x : H) : gradient (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x = x := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
  refine ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2)).congr_fderiv ?_
  ext v; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]; ring

private lemma gradient_neg_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x : H) :
    gradient (fun z : H ↦ -(1 / 2 : ℝ) * ‖z‖ ^ 2) x = -x := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
  refine ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-(1 / 2))).congr_fderiv ?_
  ext v; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, inner_neg_left]; ring

/-- Positive quadratic witness: `∂²((1/2)‖·‖²)(x)(d) = {d}` in any Hilbert space `H`. -/
theorem innerSecondOrderSubdiff_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x d : H) :
    innerSecondOrderSubdiff (fun z : H ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)) x x d = {d} := by
  have hc2 : ContDiff ℝ 2 (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) :=
    contDiff_const.mul (contDiff_norm_sq ℝ)
  have hcol := innerSecondOrderSubdiff_coe_eq_singleton_hessian_of_contDiffAt
    (hc2.contDiffAt (x := x)) d
  rwa [gradient_half_norm_sq x, show gradient (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) = id from
    funext gradient_half_norm_sq, fderiv_id, ContinuousLinearMap.id_apply] at hcol

/-- Positive `1`-lower-definiteness witness for `g(z) = (1/2)‖z‖²`. -/
theorem isLowerDefinite_innerSecondOrderSubdiff_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x : H) :
    IsLowerDefinite
      (innerSecondOrderSubdiff (fun z : H ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)) x x) 1 := by
  intro d y hy
  rw [innerSecondOrderSubdiff_half_norm_sq x d, Set.mem_singleton_iff] at hy
  rw [hy, one_mul, real_inner_self_eq_norm_sq]

/-- Sharpness witness on `[Nontrivial H]`: `∂²((1/2)‖·‖²)(x)` is NOT `ξ`-lower-definite for
any `ξ > 1`. -/
theorem not_isLowerDefinite_innerSecondOrderSubdiff_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] (x : H) {ξ : ℝ} (hξ : 1 < ξ) :
    ¬ IsLowerDefinite
      (innerSecondOrderSubdiff (fun z : H ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)) x x) ξ := by
  intro hld
  obtain ⟨d, hd⟩ := exists_ne (0 : H)
  have hle := hld.apply (by rw [innerSecondOrderSubdiff_half_norm_sq]; exact Set.mem_singleton d)
  rw [real_inner_self_eq_norm_sq] at hle
  have hpos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hd)
  nlinarith

/-- Positive `IsSemismoothlyDiffAt` witness for `g(z) = (1/2)‖z‖²` in finite dimensions. -/
theorem isSemismoothlyDiffAt_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (x : H) :
    IsSemismoothlyDiffAt (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x :=
  isSemismoothlyDiffAt_of_contDiffAt_two
    ((contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffAt (x := x))

/-- Negative-curvature witness: for `g(z) = -(1/2)‖z‖²`, `∂²g(x)` is `(-1)`-lower-definite,
and on `[Nontrivial H]` it is NOT `ξ`-lower-definite for any `ξ > 0`. -/
theorem neg_half_norm_sq_lowerDefinite_witness {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] (x : H) :
    IsLowerDefinite
      (innerSecondOrderSubdiff (fun z : H ↦ ((-(1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)) x (-x))
      (-1) ∧
    ∀ {ξ : ℝ}, 0 < ξ → ¬ IsLowerDefinite
      (innerSecondOrderSubdiff (fun z : H ↦ ((-(1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)) x (-x))
      ξ := by
  have hc2 : ContDiff ℝ 2 (fun z : H ↦ -(1 / 2 : ℝ) * ‖z‖ ^ 2) :=
    contDiff_const.mul (contDiff_norm_sq ℝ)
  have hcol (d : H) :
      innerSecondOrderSubdiff (fun z : H ↦ ((-(1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)) x (-x) d =
        {-d} := by
    have h := innerSecondOrderSubdiff_coe_eq_singleton_hessian_of_contDiffAt
      (hc2.contDiffAt (x := x)) d
    rw [gradient_neg_half_norm_sq x, funext gradient_neg_half_norm_sq] at h
    have hfd : fderiv ℝ (fun z : H ↦ -z) x = -ContinuousLinearMap.id ℝ H :=
      (ContinuousLinearMap.id ℝ H).hasFDerivAt.neg.fderiv
    simpa only [hfd, neg_apply, ContinuousLinearMap.id_apply] using h
  refine ⟨fun d y hy ↦ ?_, fun {ξ} hξ hld ↦ ?_⟩
  · rw [hcol d, Set.mem_singleton_iff] at hy
    rw [hy, inner_neg_left, real_inner_self_eq_norm_sq, neg_one_mul]
  · obtain ⟨d, hd⟩ := exists_ne (0 : H)
    have hle := hld.apply (by rw [hcol d]; exact Set.mem_singleton (-d))
    rw [inner_neg_left, real_inner_self_eq_norm_sq] at hle
    have hpos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hd)
    nlinarith

/-- Non-`C¹` negative witness: `abs : ℝ → ℝ` is NOT semismoothly differentiable at `0`. -/
theorem not_isSemismoothlyDiffAt_abs_zero : ¬ IsSemismoothlyDiffAt (abs : ℝ → ℝ) 0 := fun h ↦
  not_differentiableAt_abs_zero (h.1.differentiableAt one_ne_zero)

/-- Indefinite symmetric `Fin 2` matrix witness: `A = diag(-1, 2)` is `(-1)`-lower-definite
(`hA.minEigenvalue = -1`) and NOT `0`-lower-definite. -/
theorem diag_neg_one_two_lowerDefinite_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(-1 : ℝ), 2]
    let hA : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    hA.minEigenvalue = -1 ∧
      IsLowerDefinite (fun d : EuclideanSpace ℝ (Fin 2) ↦ {A.toEuclideanLin d}) (-1) ∧
      ¬ IsLowerDefinite (fun d : EuclideanSpace ℝ (Fin 2) ↦ {A.toEuclideanLin d}) 0 := by
  intro A hA
  have hld := isLowerDefinite_toEuclideanLin_minEigenvalue hA
  have hmin_ge : -1 ≤ hA.minEigenvalue := by
    rw [hA.minEigenvalue_eq_sInf_range]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro μ ⟨i, rfl⟩
    have hv := hA.mulVec_eigenvectorBasis i
    have hne : (hA.eigenvectorBasis i).ofLp ≠ 0 := fun h0 ↦ by
      have hn := hA.eigenvectorBasis.norm_eq_one i
      rw [show hA.eigenvectorBasis i = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hn
      exact zero_ne_one hn
    set v := (hA.eigenvectorBasis i).ofLp
    have hquad : (-1 : ℝ) * (v 0 ^ 2 + v 1 ^ 2) ≤ dotProduct (A.mulVec v) v := by
      simp [A, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two]; nlinarith [sq_nonneg (v 1)]
    have hmul : dotProduct (A.mulVec v) v = hA.eigenvalues i * (v 0 ^ 2 + v 1 ^ 2) := by
      rw [hv, smul_dotProduct, smul_eq_mul]; simp [dotProduct, Fin.sum_univ_two, sq]
    have hsum_pos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      by_contra hle; push Not at hle
      have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      exact hne (funext fun j ↦ by fin_cases j <;> assumption)
    nlinarith
  have hquad0 : ⟪A.toEuclideanLin (EuclideanSpace.single 0 (1 : ℝ)),
      EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ = -1 := by simp [A, Matrix.toLpLin, PiLp.inner_apply]
  have hmin_le : hA.minEigenvalue ≤ -1 := by
    have h0 := (isLowerDefinite_singleton_iff.1 hld) (EuclideanSpace.single 0 (1 : ℝ))
    have hnorm1 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ^ 2 = 1 := by simp
    rw [hnorm1, mul_one] at h0; linarith
  have hmin_eq : hA.minEigenvalue = -1 := le_antisymm hmin_le hmin_ge
  refine ⟨hmin_eq, hmin_eq ▸ hld, fun h0 ↦ ?_⟩
  have hbad := (isLowerDefinite_singleton_iff.1 h0) (EuclideanSpace.single 0 (1 : ℝ))
  linarith

end Witnesses

end VariationalAnalysis
