module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trace
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Tensor Laplacians and Parabolic Scalar Maximum Principles

This module provides the geometric-analysis foundation for Hamilton's Ricci flow program on compact
manifolds (extended by `CurvatureEvolution.lean` with `IsSmoothRicciFlowOn`, first variations, and
curvature evolution PDEs):

1. **Parabolic scalar maximum principle**: weak comparison principles on compact boundaryless
   manifolds with a time-varying Riemannian metric `g(t)`, including drift terms `⟪X, ∇u⟫`,
   linear exponential bounds, and Riccati quadratic blow-up lower bounds.
2. **Covariant `(0, m)`-tensor algebra & connection Laplacian**: recursive vector bundles
   `CovTensor I M m`, Frobenius inner product `covTensorInner` and squared norm `covTensorNormSq`,
   induced Levi-Civita connection `covTensorConn`, analyst's connection Laplacian
   `covTensorLaplacian` (`Δ = +∑_i ∇²_{e_i, e_i}`), and the Bochner/Weitzenböck identity
   `Δ |T|² = 2 ⟪Δ T, T⟫ + 2 |∇ T|²`.
3. **Universe-polymorphic `(0, 2)`-tensor Laplacian & Ricci identity**: `bilinTensorInner`,
   `bilinTensorNormSq`, `bilinTensorConn`, `bilinTensorLaplacian`, the `(0, 2)`-tensor Ricci
   commutation identity, trace-Hessian/Laplacian commutation, and `Scal² ≤ dim(M) * |Ric|²`.
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace TauCeti.Manifold

/-! ### 1. Parabolic Scalar Maximum Principle on Compact Manifolds -/

section ParabolicMaximumPrinciple

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- At a local minimum of a differentiable function on a boundaryless Riemannian manifold, its
Riemannian gradient vanishes. -/
private theorem mgradient_eq_zero_of_isLocalMin
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} {x : M} (hmin : IsLocalMin f x) :
    mgradient I f x = 0 := by
  have hcrit : mvfderiv I f x = 0 :=
    mem_criticalPoints.1 (hmin.mem_criticalPoints (I := I) BoundarylessManifold.isInteriorPoint)
  have hinner : inner ℝ (mgradient I f x) (mgradient I f x) = 0 := by
    rw [inner_mgradient, hcrit]
    rfl
  exact inner_self_eq_zero.mp hinner

/-- If `f` has derivative `d` within `Icc a b` at `t₀ ∈ Ioc a b` and `f t > f t₀` for all
`t ∈ Ico a t₀`, then `d ≤ 0`. -/
private theorem derivWithin_nonpos_of_gt_on_Ico {f : ℝ → ℝ} {a b t₀ d : ℝ}
    (ht₀ : t₀ ∈ Ioc a b) (hd : HasDerivWithinAt f d (Icc a b) t₀)
    (hgt : ∀ t ∈ Ico a t₀, f t₀ < f t) : d ≤ 0 := by
  have hIco_sub : Ico a t₀ ⊆ Icc a b := fun t ht ↦ ⟨ht.1, le_trans ht.2.le ht₀.2⟩
  have hdiff : Ico a t₀ \ {t₀} = Ico a t₀ :=
    Set.sdiff_singleton_eq_self (fun h ↦ lt_irrefl t₀ h.2)
  have hslope : Tendsto (slope f t₀) (𝓝[<] t₀) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp (hd.mono hIco_sub)).mono_left
      (nhdsWithin_le_iff.mpr (by rw [hdiff]; exact Ico_mem_nhdsLT ht₀.1))
  have hnonpos : ∀ᶠ t in 𝓝[<] t₀, slope f t₀ t ≤ 0 := by
    filter_upwards [Ico_mem_nhdsLT ht₀.1] with t ht
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hgt t ht).le) (sub_nonpos.mpr ht.2.le)
  exact le_of_tendsto hslope hnonpos

variable [CompactSpace M]

/-- **Weak parabolic scalar maximum principle (ODE comparison, lower bound)** on a compact
boundaryless manifold carrying a time-varying Riemannian metric `g(t)`.

If `∂_t u ≥ Δ_{g(t)} u + ⟪X_t, ∇u⟫ + F(t, u)` on `(a, b] × M`, `u(a, ·) ≥ φ(a)`,
`φ'(t) ≤ F(t, φ(t))` on `(a, b]`, and `F(t, ·)` satisfies a one-sided Lipschitz bound where
`u < φ`, then `u(t, x) ≥ φ(t)` for all `(t, x) ∈ [a, b] × M`. -/
theorem parabolic_lower_bound_of_ge_laplaceBeltrami
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b : ℝ} (_hab : a ≤ b)
    {u u_t : ℝ → M → ℝ} {X : (t : ℝ) → (x : M) → TangentSpace I x}
    {φ φ' : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : ℝ × M ↦ u p.1 p.2) (Icc a b ×ˢ univ))
    (hu_space : ∀ t ∈ Ioc a b, ContMDiff I 𝓘(ℝ) 2 (u t))
    (hu_time : ∀ t ∈ Ioc a b, ∀ x : M,
      HasDerivWithinAt (fun τ ↦ u τ x) (u_t t x) (Icc a b) t)
    (hφ_cont : ContinuousOn φ (Icc a b))
    (hφ_time : ∀ t ∈ Ioc a b, HasDerivWithinAt φ (φ' t) (Icc a b) t)
    (hinit : ∀ x : M, φ a ≤ u a x)
    (hode : ∀ t ∈ Ioc a b, φ' t ≤ F t (φ t))
    (hpde : ∀ t ∈ Ioc a b, ∀ x : M,
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      laplaceBeltrami I (u t) x + inner ℝ (X t x) (mgradient I (u t) x) + F t (u t x) ≤ u_t t x)
    (hLip : ∃ C : ℝ, ∀ t ∈ Ioc a b, ∀ x : M, u t x < φ t →
      F t (φ t) - F t (u t x) ≤ C * (φ t - u t x)) :
    ∀ t ∈ Icc a b, ∀ x : M, φ t ≤ u t x := by
  obtain ⟨C, hC⟩ := hLip
  let K : ℝ := max C 0 + 1
  have hK_gt : C < K := lt_of_le_of_lt (le_max_left C 0) (lt_add_one _)
  have hstep : ∀ ε : ℝ, 0 < ε → ∀ t ∈ Icc a b, ∀ x : M,
      φ t - ε * Real.exp (K * (t - a)) < u t x := by
    intro ε hε
    let ψ : ℝ → ℝ := fun t ↦ φ t - ε * Real.exp (K * (t - a))
    let w : ℝ × M → ℝ := fun p ↦ u p.1 p.2 - ψ p.1
    have hψ_cont : ContinuousOn ψ (Icc a b) :=
      hφ_cont.sub (continuousOn_const.mul
        ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn))
    have hw_cont : ContinuousOn w (Icc a b ×ˢ univ) :=
      hu_cont.sub (hψ_cont.comp continuousOn_fst (fun _ hp ↦ hp.1))
    by_contra hnot
    push Not at hnot
    obtain ⟨t₁, ht₁, x₁, hx₁⟩ := hnot
    let S : Set (ℝ × M) := Icc a b ×ˢ (univ : Set M)
    let Z : Set (ℝ × M) := S ∩ {p | w p ≤ 0}
    have hS_comp : IsCompact S := isCompact_Icc.prod isCompact_univ
    let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS_comp
    have hZ_eq : Z = Subtype.val '' {p : S | w p.val ≤ 0} := by
      ext p; simp [Z, and_comm]
    have hZ_comp : IsCompact Z := by
      rw [hZ_eq]
      exact (isClosed_le (continuousOn_iff_continuous_domRestrict.mp hw_cont)
        continuous_const).isCompact.image continuous_subtypeVal
    have hT_comp : IsCompact (Prod.fst '' Z) := hZ_comp.image continuous_fst
    have hT_ne : (Prod.fst '' Z).Nonempty :=
      ⟨t₁, ⟨(t₁, x₁), ⟨⟨ht₁, mem_univ x₁⟩, sub_nonpos.mpr hx₁⟩, rfl⟩⟩
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := hT_comp.exists_isMinOn hT_ne continuousOn_id
    obtain ⟨⟨t₀', x₀⟩, ⟨⟨ht₀_Icc, _⟩, hw₀_le⟩, ht₀_eq⟩ := ht₀_mem
    dsimp only at ht₀_eq ht₀_Icc
    subst ht₀_eq
    have ht₀_gt : a < t₀' := by
      rcases eq_or_lt_of_le ht₀_Icc.1 with h_eq | hlt
      · have hwa : 0 < w (t₀', x₀) := by
          rw [← h_eq]
          simp only [w, ψ, sub_self, mul_zero, Real.exp_zero, mul_one]
          linarith [hinit x₀]
        have hw₀_le' : w (t₀', x₀) ≤ 0 := hw₀_le
        linarith
      · exact hlt
    have ht₀_Ioc : t₀' ∈ Ioc a b := ⟨ht₀_gt, ht₀_Icc.2⟩
    have hw_pos_before : ∀ t ∈ Ico a t₀', ∀ x : M, 0 < w (t, x) := by
      intro t ht x
      by_contra hle
      push Not at hle
      have hmem : t ∈ Prod.fst '' Z :=
        ⟨(t, x), ⟨⟨⟨ht.1, le_trans ht.2.le ht₀_Icc.2⟩, mem_univ x⟩, hle⟩, rfl⟩
      have hmin : t₀' ≤ t := ht₀_min hmem
      linarith [ht.2]
    have hw_nonneg_at : ∀ x : M, 0 ≤ w (t₀', x) := by
      intro x
      have hcont_t : ContinuousWithinAt (fun t ↦ w (t, x)) (Ico a t₀') t₀' := by
        have hcomp := hw_cont (t₀', x) ⟨ht₀_Icc, mem_univ x⟩
        have hmap : MapsTo (fun t : ℝ ↦ (t, x)) (Ico a t₀') S :=
          fun t ht ↦ ⟨⟨ht.1, le_trans ht.2.le ht₀_Icc.2⟩, mem_univ x⟩
        exact hcomp.comp (f := fun t : ℝ ↦ (t, x))
          (continuous_id.prodMk continuous_const).continuousWithinAt hmap
      have hne : (𝓝[Ico a t₀'] t₀').NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT ht₀_gt]; infer_instance
      exact ge_of_tendsto hcont_t
        (eventually_nhdsWithin_of_forall fun t ht ↦ (hw_pos_before t ht x).le)
    have hw₀_eq : w (t₀', x₀) = 0 := le_antisymm hw₀_le (hw_nonneg_at x₀)
    have hmin_x₀ : IsLocalMin (u t₀') x₀ := by
      refine Filter.Eventually.of_forall fun x ↦ ?_
      have h1 := hw_nonneg_at x
      simp only [w] at h1 hw₀_eq
      linarith
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t₀').toRiemannianMetric⟩
    have hlap : 0 ≤ laplaceBeltrami I (u t₀') x₀ :=
      laplaceBeltrami_nonneg_of_isLocalMin (hu_space t₀' ht₀_Ioc x₀)
        BoundarylessManifold.isInteriorPoint hmin_x₀
    have hgrad : mgradient I (u t₀') x₀ = 0 := mgradient_eq_zero_of_isLocalMin hmin_x₀
    have hψ_deriv : HasDerivWithinAt ψ
        (φ' t₀' - ε * (Real.exp (K * (t₀' - a)) * K)) (Icc a b) t₀' := by
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (K * (t - a)))
          (Real.exp (K * (t₀' - a)) * K) t₀' :=
        ((((hasDerivAt_id' t₀').sub_const a).const_mul K).exp).congr_deriv (by ring)
      exact (hφ_time t₀' ht₀_Ioc).sub (hexp.const_mul ε).hasDerivWithinAt
    have hw_deriv : HasDerivWithinAt (fun τ ↦ w (τ, x₀))
        (u_t t₀' x₀ - (φ' t₀' - ε * (Real.exp (K * (t₀' - a)) * K))) (Icc a b) t₀' :=
      (hu_time t₀' ht₀_Ioc x₀).sub hψ_deriv
    have hdt_le : u_t t₀' x₀ - (φ' t₀' - ε * (Real.exp (K * (t₀' - a)) * K)) ≤ 0 :=
      derivWithin_nonpos_of_gt_on_Ico ht₀_Ioc hw_deriv fun t ht ↦ by
        rw [hw₀_eq]; exact hw_pos_before t ht x₀
    have hpde₀ := hpde t₀' ht₀_Ioc x₀
    dsimp only at hpde₀
    rw [hgrad, inner_zero_right, add_zero] at hpde₀
    have hdiff : φ t₀' - u t₀' x₀ = ε * Real.exp (K * (t₀' - a)) := by
      simp only [w, ψ] at hw₀_eq; linarith
    have hdiff_pos : 0 < φ t₀' - u t₀' x₀ := by rw [hdiff]; positivity
    have hF_bound : F t₀' (φ t₀') - F t₀' (u t₀' x₀) ≤ C * (φ t₀' - u t₀' x₀) :=
      hC t₀' ht₀_Ioc x₀ (sub_pos.mp hdiff_pos)
    have hode₀ := hode t₀' ht₀_Ioc
    have hK_mul : C * (φ t₀' - u t₀' x₀) < K * (φ t₀' - u t₀' x₀) :=
      mul_lt_mul_of_pos_right hK_gt hdiff_pos
    have hK_eq : K * (φ t₀' - u t₀' x₀) = ε * (Real.exp (K * (t₀' - a)) * K) := by
      rw [hdiff]; ring
    linarith
  intro t ht x
  by_contra hlt
  push Not at hlt
  have hexp_pos : 0 < Real.exp (K * (t - a)) := Real.exp_pos _
  let ε : ℝ := (φ t - u t x) / (2 * Real.exp (K * (t - a)))
  have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
  have hlt' := hstep ε hε t ht x
  have hmul : ε * Real.exp (K * (t - a)) = (φ t - u t x) / 2 := by
    dsimp only [ε]; field_simp [hexp_pos.ne']
  linarith

/-- **Weak parabolic scalar maximum principle (upper bound)**, dual to
`parabolic_lower_bound_of_ge_laplaceBeltrami`. -/
theorem parabolic_upper_bound_of_le_laplaceBeltrami
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b : ℝ} (hab : a ≤ b)
    {u u_t : ℝ → M → ℝ} {X : (t : ℝ) → (x : M) → TangentSpace I x}
    {φ φ' : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : ℝ × M ↦ u p.1 p.2) (Icc a b ×ˢ univ))
    (hu_space : ∀ t ∈ Ioc a b, ContMDiff I 𝓘(ℝ) 2 (u t))
    (hu_time : ∀ t ∈ Ioc a b, ∀ x : M,
      HasDerivWithinAt (fun τ ↦ u τ x) (u_t t x) (Icc a b) t)
    (hφ_cont : ContinuousOn φ (Icc a b))
    (hφ_time : ∀ t ∈ Ioc a b, HasDerivWithinAt φ (φ' t) (Icc a b) t)
    (hinit : ∀ x : M, u a x ≤ φ a)
    (hode : ∀ t ∈ Ioc a b, F t (φ t) ≤ φ' t)
    (hpde : ∀ t ∈ Ioc a b, ∀ x : M,
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      u_t t x ≤ laplaceBeltrami I (u t) x + inner ℝ (X t x) (mgradient I (u t) x) + F t (u t x))
    (hLip : ∃ C : ℝ, ∀ t ∈ Ioc a b, ∀ x : M, φ t < u t x →
      F t (u t x) - F t (φ t) ≤ C * (u t x - φ t)) :
    ∀ t ∈ Icc a b, ∀ x : M, u t x ≤ φ t := by
  have h := parabolic_lower_bound_of_ge_laplaceBeltrami (g := g) hab
    (u := fun t x ↦ -u t x) (u_t := fun t x ↦ -u_t t x) (X := X)
    (φ := fun t ↦ -φ t) (φ' := fun t ↦ -φ' t) (F := fun t r ↦ -F t (-r))
    hu_cont.neg (fun t ht ↦ (hu_space t ht).neg) (fun t ht x ↦ (hu_time t ht x).neg)
    hφ_cont.neg (fun t ht ↦ (hφ_time t ht).neg) (fun x ↦ neg_le_neg (hinit x))
    (fun t ht ↦ by simpa only [neg_neg] using neg_le_neg (hode t ht))
    (fun t ht x ↦ by
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      have hneg_lap : laplaceBeltrami I (fun y ↦ -u t y) x = -laplaceBeltrami I (u t) x :=
        laplaceBeltrami_neg I (hu_space t ht) x
      have hneg_grad : mgradient I (fun y ↦ -u t y) x = -mgradient I (u t) x := by
        have hsmul := congrFun (mgradient_smul (I := I) (-1 : ℝ) (f := u t)) x
        rw [neg_one_smul, Pi.smul_apply, neg_one_smul] at hsmul
        exact hsmul
      dsimp only
      rw [hneg_lap, hneg_grad, inner_neg_right, neg_neg]
      linarith [hpde t ht x])
    (by
      obtain ⟨C, hC⟩ := hLip
      refine ⟨C, fun t ht x hlt ↦ ?_⟩
      simp only [neg_neg, sub_neg_eq_add]
      have hlt' : φ t < u t x := by linarith
      linarith [hC t ht x hlt'])
  intro t ht x; linarith [h t ht x]

/-- **Linear exponential lower bound**: if `∂_t u ≥ Δ_{g(t)} u + ⟪X_t, ∇u⟫ + c · u` and
`u(a, ·) ≥ m`, then `u(t, x) ≥ m * exp(c * (t - a))` on `[a, b] × M`. -/
theorem parabolic_lower_bound_exp
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b c m : ℝ} (hab : a ≤ b)
    {u u_t : ℝ → M → ℝ} {X : (t : ℝ) → (x : M) → TangentSpace I x}
    (hu_cont : ContinuousOn (fun p : ℝ × M ↦ u p.1 p.2) (Icc a b ×ˢ univ))
    (hu_space : ∀ t ∈ Ioc a b, ContMDiff I 𝓘(ℝ) 2 (u t))
    (hu_time : ∀ t ∈ Ioc a b, ∀ x : M,
      HasDerivWithinAt (fun τ ↦ u τ x) (u_t t x) (Icc a b) t)
    (hinit : ∀ x : M, m ≤ u a x)
    (hpde : ∀ t ∈ Ioc a b, ∀ x : M,
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      laplaceBeltrami I (u t) x + inner ℝ (X t x) (mgradient I (u t) x) + c * u t x ≤ u_t t x) :
    ∀ t ∈ Icc a b, ∀ x : M, m * Real.exp (c * (t - a)) ≤ u t x := by
  refine parabolic_lower_bound_of_ge_laplaceBeltrami (g := g) hab hu_cont hu_space hu_time
    (φ := fun t ↦ m * Real.exp (c * (t - a)))
    (φ' := fun t ↦ c * (m * Real.exp (c * (t - a))))
    (F := fun _ r ↦ c * r)
    (continuousOn_const.mul
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn))
    (fun t _ ↦
      (((((hasDerivAt_id' t).sub_const a).const_mul c).exp).const_mul m |>.congr_deriv
        (by ring)).hasDerivWithinAt)
    (fun x ↦ by simpa [sub_self, mul_zero, Real.exp_zero] using hinit x)
    (fun _ _ ↦ le_rfl) hpde ⟨c, fun _ _ _ _ ↦ by linarith⟩

/-- **Riccati blow-up lower bound**: if `∂_t u ≥ Δ u + ⟪X_t, ∇u⟫ + α · u²` with `α ≥ 0`
and `u(a, ·) ≥ c` with `1 - α * c * (b - a) > 0`, then
`u(t, x) ≥ c / (1 - α * c * (t - a))` for all `(t, x) ∈ [a, b] × M`. -/
theorem parabolic_lower_bound_riccati
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b α c : ℝ} (hab : a ≤ b) (hα : 0 ≤ α)
    (hdenom : 0 < 1 - α * c * (b - a))
    {u u_t : ℝ → M → ℝ} {X : (t : ℝ) → (x : M) → TangentSpace I x}
    (hu_cont : ContinuousOn (fun p : ℝ × M ↦ u p.1 p.2) (Icc a b ×ˢ univ))
    (hu_space : ∀ t ∈ Ioc a b, ContMDiff I 𝓘(ℝ) 2 (u t))
    (hu_time : ∀ t ∈ Ioc a b, ∀ x : M,
      HasDerivWithinAt (fun τ ↦ u τ x) (u_t t x) (Icc a b) t)
    (hinit : ∀ x : M, c ≤ u a x)
    (hpde : ∀ t ∈ Ioc a b, ∀ x : M,
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      laplaceBeltrami I (u t) x + inner ℝ (X t x) (mgradient I (u t) x) + α * (u t x) ^ 2 ≤
        u_t t x) :
    ∀ t ∈ Icc a b, ∀ x : M, c / (1 - α * c * (t - a)) ≤ u t x := by
  have hden_pos : ∀ t ∈ Icc a b, 0 < 1 - α * c * (t - a) := by
    intro t ht
    by_cases hc : 0 ≤ c
    · have : α * c * (t - a) ≤ α * c * (b - a) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) (mul_nonneg hα hc)
      linarith
    · have : α * c * (t - a) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hα (le_of_not_ge hc))
          (sub_nonneg.mpr ht.1)
      linarith
  let φ : ℝ → ℝ := fun t ↦ c / (1 - α * c * (t - a))
  have hφ_cont : ContinuousOn φ (Icc a b) :=
    continuousOn_const.div
      (continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
      (fun t ht ↦ (hden_pos t ht).ne')
  obtain ⟨t_max, _, ht_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩ hφ_cont
  let M₀ : ℝ := φ t_max
  refine parabolic_lower_bound_of_ge_laplaceBeltrami (g := g) hab hu_cont hu_space hu_time
    (φ := φ) (φ' := fun t ↦ α * (φ t) ^ 2) (F := fun _ r ↦ α * r ^ 2)
    hφ_cont
    (fun t ht ↦ by
      have hd_pos : 0 < 1 - α * c * (t - a) := hden_pos t ⟨ht.1.le, ht.2⟩
      have hd : HasDerivAt (fun τ : ℝ ↦ 1 - α * c * (τ - a)) (-(α * c)) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub
          (((hasDerivAt_id' t).sub_const a).const_mul (α * c))).congr_deriv (by ring)
      refine (((hasDerivAt_const t c).div hd hd_pos.ne').congr_deriv ?_).hasDerivWithinAt
      dsimp only [φ]
      field_simp [hd_pos.ne']; ring)
    (fun x ↦ by simpa [φ, sub_self, mul_zero, sub_zero, div_one] using hinit x)
    (fun _ _ ↦ le_rfl) hpde
    ⟨2 * α * max M₀ 0, fun t ht x hlt ↦ by
      have hφ_le : φ t ≤ max M₀ 0 :=
        le_trans (ht_max ⟨ht.1.le, ht.2⟩) (le_max_left M₀ 0)
      have hsum : φ t + u t x ≤ 2 * max M₀ 0 := by linarith
      have hfac : α * (φ t) ^ 2 - α * (u t x) ^ 2 = α * (φ t + u t x) * (φ t - u t x) := by
        ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sub_pos.mpr hlt).le⟩

end ParabolicMaximumPrinciple

/-! ### 2. Covariant `(0, m)`-Tensor Bundles, Inner Product, Connection, and Laplacian -/

section CovTensorAlgebra

/-- Recursive bundle of model-space `(0, m)`-tensors with canonical normed space instances. -/
@[reducible, expose] def covTensorModelPack (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    ℕ → (F : Type) ×' (n : NormedAddCommGroup F) ×'
      @NormedSpace ℝ F _ n.toSeminormedAddCommGroup
  | 0 => ⟨ℝ, inferInstance, inferInstance⟩
  | m + 1 =>
    let ⟨F, nF, sF⟩ := covTensorModelPack E m
    let _ := nF; let _ := sF
    ⟨E →L[ℝ] F, inferInstance, inferInstance⟩

/-- Model fiber of covariant `(0, m)`-tensors over `E`:
`CovTensorModel E 0 = ℝ`, `CovTensorModel E (m + 1) = E →L[ℝ] CovTensorModel E m`. -/
abbrev CovTensorModel (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) : Type :=
  (covTensorModelPack E m).1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

instance instNormedAddCommGroupCovTensorModel (m : ℕ) :
    NormedAddCommGroup (CovTensorModel E m) :=
  (covTensorModelPack E m).2.1

instance instNormedSpaceCovTensorModel (m : ℕ) :
    NormedSpace ℝ (CovTensorModel E m) :=
  (covTensorModelPack E m).2.2

instance instFiniteDimensionalCovTensorModel [FiniteDimensional ℝ E] :
    (m : ℕ) → FiniteDimensional ℝ (CovTensorModel E m)
  | 0 => inferInstanceAs (FiniteDimensional ℝ ℝ)
  | m + 1 =>
    let _ := instFiniteDimensionalCovTensorModel m
    inferInstanceAs (FiniteDimensional ℝ (E →L[ℝ] CovTensorModel E m))

theorem CovTensorModel_zero : CovTensorModel E 0 = ℝ := rfl

theorem CovTensorModel_succ (m : ℕ) :
    CovTensorModel E (m + 1) = (E →L[ℝ] CovTensorModel E m) := rfl

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- Recursive fiber type of covariant `(0, m)`-tensors at `x : M`, packed with its canonical
topological vector space instances. -/
@[reducible, expose] def covTensorFiberPack (m : ℕ) (x : M) :
    (V : Type) ×'
    (t : TopologicalSpace V) ×'
    (a : AddCommGroup V) ×'
    (_ : @Module ℝ V _ a.toAddCommMonoid) ×'
    (@IsTopologicalAddGroup V t a.toAddGroup) ×'
    (@ContinuousSMul ℝ V _ _ t) :=
  match m with
  | 0 => ⟨Bundle.Trivial M ℝ x, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance⟩
  | m + 1 =>
    let ⟨V, tV, aV, sV, tgV, csV⟩ := covTensorFiberPack m x
    let _ := tV; let _ := aV; let _ := sV; let _ := tgV; let _ := csV
    ⟨TangentSpace I x →L[ℝ] V, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance⟩

/-- Fiber of covariant `(0, m)`-tensors at `x : M`:
`CovTensor I M 0 x = Bundle.Trivial M ℝ x` (defeq `ℝ`) and
`CovTensor I M (m + 1) x = TangentSpace I x →L[ℝ] CovTensor I M m x`. -/
abbrev CovTensor (m : ℕ) (x : M) : Type :=
  (covTensorFiberPack I M m x).1

instance instTopologicalSpaceCovTensor (m : ℕ) (x : M) :
    TopologicalSpace (CovTensor I M m x) :=
  (covTensorFiberPack I M m x).2.1

instance instAddCommGroupCovTensor (m : ℕ) (x : M) :
    AddCommGroup (CovTensor I M m x) :=
  (covTensorFiberPack I M m x).2.2.1

instance instModuleCovTensor (m : ℕ) (x : M) :
    Module ℝ (CovTensor I M m x) :=
  (covTensorFiberPack I M m x).2.2.2.1

instance instIsTopologicalAddGroupCovTensor (m : ℕ) (x : M) :
    IsTopologicalAddGroup (CovTensor I M m x) :=
  (covTensorFiberPack I M m x).2.2.2.2.1

instance instContinuousSMulCovTensor (m : ℕ) (x : M) :
    ContinuousSMul ℝ (CovTensor I M m x) :=
  (covTensorFiberPack I M m x).2.2.2.2.2

theorem CovTensor_zero (x : M) : CovTensor I M 0 x = Bundle.Trivial M ℝ x := rfl

theorem CovTensor_succ (m : ℕ) (x : M) :
    CovTensor I M (m + 1) x = (TangentSpace I x →L[ℝ] CovTensor I M m x) := rfl

/-- Recursive total-space topology, fiber-bundle, and vector-bundle instances on
`CovTensor I M m`. -/
@[reducible, expose] def covTensorBundlePack [IsManifold I ∞ M] :
    (m : ℕ) →
    (t : TopologicalSpace (TotalSpace (CovTensorModel E m) (CovTensor I M m))) ×'
    (fb : let _ := t; FiberBundle (CovTensorModel E m) (CovTensor I M m)) ×'
    (let _ := t; let _ := fb; VectorBundle ℝ (CovTensorModel E m) (CovTensor I M m))
  | 0 => ⟨inferInstance, inferInstance, inferInstance⟩
  | m + 1 =>
    let ⟨t, fb, vb⟩ := covTensorBundlePack m
    let _ := t; let _ := fb; let _ := vb
    ⟨inferInstance, inferInstance, inferInstance⟩

instance instTopologicalSpaceTotalSpaceCovTensor [IsManifold I ∞ M] (m : ℕ) :
    TopologicalSpace (TotalSpace (CovTensorModel E m) (CovTensor I M m)) :=
  (covTensorBundlePack I M m).1

instance instFiberBundleCovTensor [IsManifold I ∞ M] (m : ℕ) :
    FiberBundle (CovTensorModel E m) (CovTensor I M m) :=
  (covTensorBundlePack I M m).2.1

instance instVectorBundleCovTensor [IsManifold I ∞ M] (m : ℕ) :
    VectorBundle ℝ (CovTensorModel E m) (CovTensor I M m) :=
  (covTensorBundlePack I M m).2.2

instance instContMDiffVectorBundleCovTensor [IsManifold I ∞ M] :
    (m : ℕ) → ContMDiffVectorBundle ∞ (CovTensorModel E m) (CovTensor I M m) I
  | 0 => inferInstanceAs (ContMDiffVectorBundle ∞ ℝ (Bundle.Trivial M ℝ) I)
  | m + 1 =>
    let _ := instContMDiffVectorBundleCovTensor m
    inferInstanceAs (ContMDiffVectorBundle ∞ (E →L[ℝ] CovTensorModel E m)
      (fun x : M ↦ TangentSpace I x →L[ℝ] CovTensor I M m x) I)

/-- Total-space section map for a `(0, m)`-tensor field, fixing the model fiber explicitly. -/
abbrev covTensorSection (m : ℕ) (T : Π x : M, CovTensor I M m x) :
    M → TotalSpace (CovTensorModel E m) (CovTensor I M m) :=
  fun x ↦ TotalSpace.mk' (CovTensorModel E m) x (T x)

end CovTensorAlgebra

section CovTensorOperators

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Build an orthonormal basis of `T_y M` from an orthonormal family indexed by `Fin (dim E)`. -/
private def tangentOrthonormalBasis {y : M} {v : Fin (finrank ℝ E) → TangentSpace I y}
    (hv : Orthonormal ℝ v) :
    OrthonormalBasis (Fin (finrank ℝ E)) ℝ (TangentSpace I y) :=
  OrthonormalBasis.mk hv
    (hv.linearIndependent.span_eq_top_of_card_eq_finrank'
      (by simp only [Fintype.card_fin]; rfl)).ge

/-- The Frobenius inner product on covariant `(0, m)`-tensors at `x : M`:
`⟪a, b⟫_0 = a * b`, `⟪T, S⟫_{m+1} = ∑_i ⟪T(e_i), S(e_i)⟫_m`. -/
def covTensorInner : (m : ℕ) → {x : M} → CovTensor I M m x → CovTensor I M m x → ℝ
  | 0, _, a, b => a * b
  | m + 1, x, T, S =>
    ∑ i, covTensorInner m
      (T (stdOrthonormalBasis ℝ (TangentSpace I x) i))
      (S (stdOrthonormalBasis ℝ (TangentSpace I x) i))

/-- The squared Frobenius norm of a covariant `(0, m)`-tensor at `x : M`. -/
def covTensorNormSq (m : ℕ) {x : M} (T : CovTensor I M m x) : ℝ :=
  covTensorInner I M m T T

/-- The Frobenius norm of a covariant `(0, m)`-tensor at `x : M`. -/
def covTensorNorm (m : ℕ) {x : M} (T : CovTensor I M m x) : ℝ :=
  Real.sqrt (covTensorNormSq I M m T)

@[simp] theorem covTensorInner_zero {x : M} (a b : CovTensor I M 0 x) :
    covTensorInner I M 0 a b = a * b := by rw [covTensorInner]

@[simp] theorem covTensorNormSq_def (m : ℕ) {x : M} (T : CovTensor I M m x) :
    covTensorNormSq I M m T = covTensorInner I M m T T := by rw [covTensorNormSq]

@[simp] theorem covTensorNorm_def (m : ℕ) {x : M} (T : CovTensor I M m x) :
    covTensorNorm I M m T = Real.sqrt (covTensorNormSq I M m T) := by rw [covTensorNorm]

theorem covTensorInner_symm : ∀ (m : ℕ) {x : M} (T S : CovTensor I M m x),
    covTensorInner I M m T S = covTensorInner I M m S T
  | 0, _, a, b => mul_comm a b
  | m + 1, _, _, _ => Finset.sum_congr rfl fun _ _ ↦ covTensorInner_symm m _ _

theorem covTensorInner_add_left : ∀ (m : ℕ) {x : M} (T₁ T₂ S : CovTensor I M m x),
    covTensorInner I M m (T₁ + T₂) S = covTensorInner I M m T₁ S + covTensorInner I M m T₂ S
  | 0, _, a, b, c => add_mul a b c
  | m + 1, _, T₁, T₂, S => by
    simp only [covTensorInner, FunLike.coe_add, Pi.add_apply,
      covTensorInner_add_left m, Finset.sum_add_distrib]

theorem covTensorInner_add_right (m : ℕ) {x : M} (T S₁ S₂ : CovTensor I M m x) :
    covTensorInner I M m T (S₁ + S₂) =
      covTensorInner I M m T S₁ + covTensorInner I M m T S₂ := by
  rw [covTensorInner_symm, covTensorInner_add_left, covTensorInner_symm I M m S₁ T,
    covTensorInner_symm I M m S₂ T]

theorem covTensorInner_smul_left : ∀ (m : ℕ) {x : M} (c : ℝ) (T S : CovTensor I M m x),
    covTensorInner I M m (c • T) S = c * covTensorInner I M m T S
  | 0, _, c, a, b => by simp [covTensorInner, mul_assoc]
  | m + 1, _, c, T, S => by
    simp only [covTensorInner, FunLike.coe_smul, Pi.smul_apply,
      covTensorInner_smul_left m, ← Finset.mul_sum]

theorem covTensorInner_smul_right (m : ℕ) {x : M} (c : ℝ) (T S : CovTensor I M m x) :
    covTensorInner I M m T (c • S) = c * covTensorInner I M m T S := by
  rw [covTensorInner_symm, covTensorInner_smul_left, covTensorInner_symm]

@[simp]
theorem covTensorInner_zero_left (m : ℕ) {x : M} (S : CovTensor I M m x) :
    covTensorInner I M m 0 S = 0 := by
  simpa using covTensorInner_smul_left I M m 0 0 S

@[simp]
theorem covTensorInner_zero_right (m : ℕ) {x : M} (T : CovTensor I M m x) :
    covTensorInner I M m T 0 = 0 := by
  rw [covTensorInner_symm, covTensorInner_zero_left]

theorem covTensorInner_sub_left (m : ℕ) {x : M} (T₁ T₂ S : CovTensor I M m x) :
    covTensorInner I M m (T₁ - T₂) S =
      covTensorInner I M m T₁ S - covTensorInner I M m T₂ S := by
  rw [sub_eq_add_neg, covTensorInner_add_left, ← neg_one_smul ℝ T₂, covTensorInner_smul_left]
  ring

theorem covTensorInner_sub_right (m : ℕ) {x : M} (T S₁ S₂ : CovTensor I M m x) :
    covTensorInner I M m T (S₁ - S₂) =
      covTensorInner I M m T S₁ - covTensorInner I M m T S₂ := by
  rw [covTensorInner_symm, covTensorInner_sub_left, covTensorInner_symm I M m S₁ T,
    covTensorInner_symm I M m S₂ T]

theorem covTensorInner_sum_left {ι : Type*} (s : Finset ι) (m : ℕ) {x : M}
    (T : ι → CovTensor I M m x) (S : CovTensor I M m x) :
    covTensorInner I M m (∑ i ∈ s, T i) S = ∑ i ∈ s, covTensorInner I M m (T i) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, covTensorInner_add_left, ih, Finset.sum_insert hi]

theorem covTensorInner_sum_right {ι : Type*} (s : Finset ι) (m : ℕ) {x : M}
    (T : CovTensor I M m x) (S : ι → CovTensor I M m x) :
    covTensorInner I M m T (∑ i ∈ s, S i) = ∑ i ∈ s, covTensorInner I M m T (S i) := by
  rw [covTensorInner_symm, covTensorInner_sum_left]
  exact Finset.sum_congr rfl fun _ _ ↦ covTensorInner_symm I M m _ _

/-- **Basis independence**: `⟪T, S⟫_{m+1} = ∑_i ⟪T(b i), S(b i)⟫_m` for any orthonormal basis `b`
of `T_x M`. -/
theorem covTensorInner_succ_eq_sum {ι : Type*} [Fintype ι] (m : ℕ) {x : M}
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (T S : CovTensor I M (m + 1) x) :
    covTensorInner I M (m + 1) T S = ∑ i, covTensorInner I M m (T (b i)) (S (b i)) := by
  let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v ↦ covTensorInner I M m (T u) (S v))
      (fun u₁ u₂ v ↦ by rw [map_add, covTensorInner_add_left])
      (fun c u v ↦ by rw [map_smul, covTensorInner_smul_left]; rfl)
      (fun u v₁ v₂ ↦ by rw [map_add, covTensorInner_add_right])
      (fun c u v ↦ by rw [map_smul, covTensorInner_smul_right]; rfl)
  change ∑ i, B (stdOrthonormalBasis ℝ (TangentSpace I x) i)
      (stdOrthonormalBasis ℝ (TangentSpace I x) i) = ∑ i, B (b i) (b i)
  rw [← LinearMap.BilinMap.metricTrace_eq_sum B (stdOrthonormalBasis ℝ (TangentSpace I x)),
    LinearMap.BilinMap.metricTrace_eq_sum B b]

theorem covTensorInner_two_eq_sum {ι : Type*} [Fintype ι] {x : M}
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (T S : CovTensor I M 2 x) :
    covTensorInner I M 2 T S = ∑ i, ∑ j, T (b i) (b j) * S (b i) (b j) := by
  rw [covTensorInner_succ_eq_sum I M 1 b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [covTensorInner_succ_eq_sum I M 0 b]; rfl

theorem covTensorNormSq_nonneg : ∀ (m : ℕ) {x : M} (T : CovTensor I M m x),
    0 ≤ covTensorNormSq I M m T
  | 0, _, a => by rw [covTensorNormSq_def, covTensorInner_zero]; exact mul_self_nonneg a
  | m + 1, x, T => by
    rw [covTensorNormSq_def, covTensorInner]
    exact Finset.sum_nonneg fun i _ ↦ covTensorNormSq_nonneg m _

theorem covTensorNormSq_eq_zero_iff : ∀ (m : ℕ) {x : M} (T : CovTensor I M m x),
    covTensorNormSq I M m T = 0 ↔ T = 0
  | 0, _, a => by simp [covTensorNormSq, covTensorInner]
  | m + 1, x, T => by
    constructor
    · intro h
      rw [covTensorNormSq_def, covTensorInner] at h
      have h0 : ∀ i,
          covTensorNormSq I M m (T (stdOrthonormalBasis ℝ (TangentSpace I x) i)) = 0 :=
        fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ covTensorNormSq_nonneg I M m _)).mp
          h i (Finset.mem_univ i)
      ext v
      rw [← (stdOrthonormalBasis ℝ (TangentSpace I x)).sum_repr' v, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smul, (covTensorNormSq_eq_zero_iff m _).mp (h0 i), smul_zero]
    · rintro rfl; simp [covTensorNormSq]

theorem covTensorNorm_sq (m : ℕ) {x : M} (T : CovTensor I M m x) :
    covTensorNorm I M m T ^ 2 = covTensorNormSq I M m T :=
  Real.sq_sqrt (covTensorNormSq_nonneg I M m T)

/-- Cauchy–Schwarz inequality for `covTensorInner`. -/
theorem covTensorInner_sq_le (m : ℕ) {x : M} (T S : CovTensor I M m x) :
    covTensorInner I M m T S ^ 2 ≤ covTensorNormSq I M m T * covTensorNormSq I M m S := by
  by_cases hS : covTensorNormSq I M m S = 0
  · rw [(covTensorNormSq_eq_zero_iff I M m S).mp hS]; simp
  · have hS_pos : 0 < covTensorNormSq I M m S :=
      lt_of_le_of_ne (covTensorNormSq_nonneg I M m S) (Ne.symm hS)
    let c : ℝ := covTensorInner I M m T S / covTensorNormSq I M m S
    have hnn : 0 ≤ covTensorNormSq I M m (T - c • S) := covTensorNormSq_nonneg I M m _
    rw [covTensorNormSq_def, covTensorInner_sub_left, covTensorInner_sub_right,
      covTensorInner_sub_right, covTensorInner_smul_left, covTensorInner_smul_right,
      covTensorInner_smul_left, covTensorInner_smul_right, covTensorInner_symm I M m S T] at hnn
    have hmul : 0 ≤ covTensorNormSq I M m S *
        (covTensorNormSq I M m T - c * covTensorInner I M m T S -
          (c * covTensorInner I M m T S - c * (c * covTensorNormSq I M m S))) :=
      mul_nonneg hS_pos.le hnn
    have hid : covTensorNormSq I M m S *
        (covTensorNormSq I M m T - c * covTensorInner I M m T S -
          (c * covTensorInner I M m T S - c * (c * covTensorNormSq I M m S))) =
        covTensorNormSq I M m T * covTensorNormSq I M m S - covTensorInner I M m T S ^ 2 := by
      dsimp only [c]; field_simp [hS_pos.ne']; ring
    linarith

variable [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The induced Levi-Civita covariant derivative on covariant `(0, m)`-tensors:
`covTensorConn I M 0 = trivial ℝ`,
`covTensorConn I M (m + 1) = (leviCivitaConnection I M).hom (covTensorConn I M m)`. -/
def covTensorConn :
    (m : ℕ) → CovariantDerivative I (CovTensorModel E m) (CovTensor I M m)
  | 0 => CovariantDerivative.trivial (I := I) (M := M) ℝ
  | m + 1 => (leviCivitaConnection I M).hom (covTensorConn m)

theorem covTensorConn_zero_apply {f : M → ℝ} (x : M) (v : TangentSpace I x) :
    covTensorConn I M 0 f x v = mvfderiv I f x v :=
  congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L v)
    (CovariantDerivative.trivial_apply (I := I) (F := ℝ) f x)

theorem covTensorConn_succ_apply (m : ℕ)
    {T : Π x : M, CovTensor I M (m + 1) x} {Y : Π x : M, TangentSpace I x} {x : M}
    (hT : MDifferentiableAt I (I.prod 𝓘(ℝ, CovTensorModel E (m + 1)))
      (covTensorSection I M (m + 1) T) x)
    (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    covTensorConn I M (m + 1) T x v (Y x) =
      covTensorConn I M m (fun y ↦ T y (Y y)) x v - T x (leviCivitaConnection I M Y x v) :=
  CovariantDerivative.hom_apply (leviCivitaConnection I M) (covTensorConn I M m) hT hY v

/-- The Frobenius inner product of two `C^∞` `(0, m)`-tensor fields is `C^∞`. -/
theorem contMDiffAt_covTensorInner : ∀ (m : ℕ) {T S : Π x : M, CovTensor I M m x} {x : M},
    ContMDiffAt I (I.prod 𝓘(ℝ, CovTensorModel E m)) ∞ (covTensorSection I M m T) x →
    ContMDiffAt I (I.prod 𝓘(ℝ, CovTensorModel E m)) ∞ (covTensorSection I M m S) x →
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ covTensorInner I M m (T y) (S y)) x
  | 0, T, S, x, hT,
    hS => (contMDiffAt_totalSpace_iff.mp hT).2.mul (contMDiffAt_totalSpace_iff.mp hS).2
  | m + 1, T, S, x, hT, hS => by
    obtain ⟨U, hU, hxU, u, hu_frame, hu_ortho⟩ :=
      TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (F := E) (V := TangentSpace I) (n := ∞) x
    have hsum : ContMDiffAt I 𝓘(ℝ) ∞
        (fun y ↦ ∑ i, covTensorInner I M m (T y (u i y)) (S y (u i y))) x :=
      contMDiffAt_finsetSum fun i _ ↦ contMDiffAt_covTensorInner m
        (hT.clm_bundle_apply (hu_frame.contMDiffAt hU hxU i))
        (hS.clm_bundle_apply (hu_frame.contMDiffAt hU hxU i))
    refine hsum.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hxU] with y hy
    rw [covTensorInner_succ_eq_sum I M m (tangentOrthonormalBasis I M (hu_ortho y hy))]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [tangentOrthonormalBasis, OrthonormalBasis.coe_mk]

/-- Smoothness of `y ↦ covTensorInner I M m (T y) (S y)` globally for smooth `(0, m)`-tensors. -/
theorem contMDiff_covTensorInner (m : ℕ) {T S : Π x : M, CovTensor I M m x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovTensorModel E m)) ∞ (covTensorSection I M m T))
    (hS : ContMDiff I (I.prod 𝓘(ℝ, CovTensorModel E m)) ∞ (covTensorSection I M m S)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ covTensorInner I M m (T y) (S y)) :=
  fun x ↦ contMDiffAt_covTensorInner I M m (hT x) (hS x)

/-- Smoothness of `y ↦ covTensorNormSq I M m (T y)` for a smooth `(0, m)`-tensor. -/
theorem contMDiff_covTensorNormSq (m : ℕ) {T : Π x : M, CovTensor I M m x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovTensorModel E m)) ∞ (covTensorSection I M m T)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ covTensorNormSq I M m (T y)) :=
  contMDiff_covTensorInner I M m hT hT

/-- Differentiability of `y ↦ covTensorInner I M m (T y) (S y)` at `x`. -/
theorem mdifferentiableAt_covTensorInner :
    ∀ (m : ℕ) {T S : Π x : M, CovTensor I M m x} {x : M},
    MDifferentiableAt I (I.prod 𝓘(ℝ, CovTensorModel E m)) (covTensorSection I M m T) x →
    MDifferentiableAt I (I.prod 𝓘(ℝ, CovTensorModel E m)) (covTensorSection I M m S) x →
    MDiffAt (fun y ↦ covTensorInner I M m (T y) (S y)) x
  | 0, T, S, x, hT, hS => by
    rw [mdifferentiableAt_totalSpace_iff] at hT hS
    exact hT.2.mul hS.2
  | m + 1, T, S, x, hT, hS => by
    obtain ⟨U, hU, hxU, u, hu_frame, hu_ortho⟩ :=
      TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (F := E) (V := TangentSpace I) (n := ∞) x
    have hu_at (i : Fin (finrank ℝ E)) : MDiffAt (T% (u i)) x :=
      (hu_frame.contMDiffAt hU hxU i).mdifferentiableAt (by simp)
    have hsum : MDiffAt (fun y ↦ ∑ i, covTensorInner I M m (T y (u i y)) (S y (u i y))) x := by
      simpa only [Finset.sum_fn] using MDifferentiableAt.sum (t := Finset.univ) fun i _ ↦
        mdifferentiableAt_covTensorInner m (hT.clm_bundle_apply (hu_at i))
          (hS.clm_bundle_apply (hu_at i))
    refine hsum.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hxU] with y hy
    rw [covTensorInner_succ_eq_sum I M m (tangentOrthonormalBasis I M (hu_ortho y hy))]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [tangentOrthonormalBasis, OrthonormalBasis.coe_mk]

/-- **Metric compatibility of `covTensorConn` with `covTensorInner`**: for differentiable
`(0, m)`-tensor fields `T, S`,
`d⟪T, S⟫(v) = ⟪∇_v T, S⟫ + ⟪T, ∇_v S⟫`. -/
theorem mvfderiv_covTensorInner : ∀ (m : ℕ) {T S : Π x : M, CovTensor I M m x} {x : M},
    MDifferentiableAt I (I.prod 𝓘(ℝ, CovTensorModel E m)) (covTensorSection I M m T) x →
    MDifferentiableAt I (I.prod 𝓘(ℝ, CovTensorModel E m)) (covTensorSection I M m S) x →
    ∀ (v : TangentSpace I x),
    mvfderiv I (fun y ↦ covTensorInner I M m (T y) (S y)) x v =
      covTensorInner I M m (covTensorConn I M m T x v) (S x) +
        covTensorInner I M m (T x) (covTensorConn I M m S x v)
  | 0, T, S, x, hT, hS, v => by
    rw [mdifferentiableAt_totalSpace_iff] at hT hS
    have hT' : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ (T y : ℝ)) x := hT.2
    have hS' : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ (S y : ℝ)) x := hS.2
    have hm := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L v) (mvfderiv_fun_mul hT' hS')
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hm
    have hT0 : covTensorConn I M 0 T x v = mvfderiv I (fun y ↦ (T y : ℝ)) x v :=
      covTensorConn_zero_apply I M (f := fun y ↦ (T y : ℝ)) x v
    have hS0 : covTensorConn I M 0 S x v = mvfderiv I (fun y ↦ (S y : ℝ)) x v :=
      covTensorConn_zero_apply I M (f := fun y ↦ (S y : ℝ)) x v
    simp only [covTensorInner_zero]
    rw [hT0, hS0]
    change mvfderiv I (fun y ↦ (T y : ℝ) * (S y : ℝ)) x v = _
    linarith
  | m + 1, T, S, x, hT, hS, v => by
    obtain ⟨U, hU, hxU, u, hu_frame, hu_ortho⟩ :=
      TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (F := E) (V := TangentSpace I) (n := ∞) x
    have hu_at (i : Fin (finrank ℝ E)) : MDiffAt (T% (u i)) x :=
      (hu_frame.contMDiffAt hU hxU i).mdifferentiableAt (by simp)
    let bx := tangentOrthonormalBasis I M (hu_ortho x hxU)
    have hbx (i : Fin (finrank ℝ E)) : bx i = u i x := by
      simp [bx, tangentOrthonormalBasis, OrthonormalBasis.coe_mk]
    have hev : (fun y ↦ covTensorInner I M (m + 1) (T y) (S y)) =ᶠ[𝓝 x]
        fun y ↦ ∑ i, covTensorInner I M m (T y (u i y)) (S y (u i y)) := by
      filter_upwards [hU.mem_nhds hxU] with y hy
      rw [covTensorInner_succ_eq_sum I M m (tangentOrthonormalBasis I M (hu_ortho y hy))]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [tangentOrthonormalBasis, OrthonormalBasis.coe_mk]
    have hsum_deriv :
        mvfderiv I (fun y ↦ ∑ i, covTensorInner I M m (T y (u i y)) (S y (u i y))) x v =
          ∑ i, mvfderiv I (fun y ↦ covTensorInner I M m (T y (u i y)) (S y (u i y))) x v := by
      have hfun : (fun y ↦ ∑ i, covTensorInner I M m (T y (u i y)) (S y (u i y))) =
          ∑ i, fun y ↦ covTensorInner I M m (T y (u i y)) (S y (u i y)) := by ext y; simp
      have hH : HasMFDerivAt I 𝓘(ℝ)
          (∑ i, fun y ↦ covTensorInner I M m (T y (u i y)) (S y (u i y))) x
          (∑ i, mvfderiv I (fun y ↦ covTensorInner I M m (T y (u i y)) (S y (u i y))) x) :=
        HasMFDerivAt.sum fun i _ ↦
          (mdifferentiableAt_covTensorInner I M m (hT.clm_bundle_apply (hu_at i))
            (hS.clm_bundle_apply (hu_at i))).hasMFDerivAt
      rw [hfun, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, hH.mfderiv,
        NormedSpace.fromTangentSpace_apply]
      exact _root_.sum_apply ..
    have hskew (i j : Fin (finrank ℝ E)) :
        inner ℝ (leviCivitaConnection I M (u i) x v) (u j x) +
          inner ℝ (u i x) (leviCivitaConnection I M (u j) x v) = 0 := by
      have hconst : (fun y ↦ inner ℝ (u i y) (u j y)) =ᶠ[𝓝 x]
          fun _ ↦ if i = j then (1 : ℝ) else 0 := by
        filter_upwards [hU.mem_nhds hxU] with y hy
        exact orthonormal_iff_ite.mp (hu_ortho y hy) i j
      have h := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
        (extend E v) (hu_at i) (hu_at j)
      rw [hconst.mvfderiv_eq, mvfderiv_const] at h
      simpa [extend_apply_self] using h.symm
    have hcancel :
        ∑ i, (covTensorInner I M m (T x (leviCivitaConnection I M (u i) x v)) (S x (u i x)) +
          covTensorInner I M m (T x (u i x)) (S x (leviCivitaConnection I M (u i) x v))) = 0 := by
      have h1 (i : Fin (finrank ℝ E)) :
          covTensorInner I M m (T x (leviCivitaConnection I M (u i) x v)) (S x (u i x)) =
            ∑ j, inner ℝ (u j x) (leviCivitaConnection I M (u i) x v) *
              covTensorInner I M m (T x (u j x)) (S x (u i x)) := by
        conv_lhs => rw [← bx.sum_repr' (leviCivitaConnection I M (u i) x v)]
        simp only [hbx, map_sum, map_smul, covTensorInner_sum_left, covTensorInner_smul_left]
      have h2 (i : Fin (finrank ℝ E)) :
          covTensorInner I M m (T x (u i x)) (S x (leviCivitaConnection I M (u i) x v)) =
            ∑ j, inner ℝ (u j x) (leviCivitaConnection I M (u i) x v) *
              covTensorInner I M m (T x (u i x)) (S x (u j x)) := by
        conv_lhs => rw [← bx.sum_repr' (leviCivitaConnection I M (u i) x v)]
        simp only [hbx, map_sum, map_smul, covTensorInner_sum_right, covTensorInner_smul_right]
      rw [Finset.sum_add_distrib]
      simp_rw [h1, h2]
      rw [Finset.sum_comm (f := fun i j ↦ inner ℝ (u j x) (leviCivitaConnection I M (u i) x v) *
        covTensorInner I M m (T x (u j x)) (S x (u i x))), ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hs := hskew j i
      rw [real_inner_comm _ (u i x)]
      have hcoeff : inner ℝ (leviCivitaConnection I M (u j) x v) (u i x) +
          inner ℝ (u j x) (leviCivitaConnection I M (u i) x v) = 0 := hs
      calc
        inner ℝ (leviCivitaConnection I M (u j) x v) (u i x) *
            covTensorInner I M m (T x (u i x)) (S x (u j x)) +
          inner ℝ (u j x) (leviCivitaConnection I M (u i) x v) *
            covTensorInner I M m (T x (u i x)) (S x (u j x))
          = (inner ℝ (leviCivitaConnection I M (u j) x v) (u i x) +
              inner ℝ (u j x) (leviCivitaConnection I M (u i) x v)) *
            covTensorInner I M m (T x (u i x)) (S x (u j x)) := by ring
        _ = 0 := by rw [hcoeff, zero_mul]
    rw [hev.mvfderiv_eq, hsum_deriv, covTensorInner_succ_eq_sum I M m bx,
      covTensorInner_succ_eq_sum I M m bx]
    simp_rw [hbx]
    have hterm (i : Fin (finrank ℝ E)) :
        mvfderiv I (fun y ↦ covTensorInner I M m (T y (u i y)) (S y (u i y))) x v =
          covTensorInner I M m (covTensorConn I M (m + 1) T x v (u i x)) (S x (u i x)) +
          covTensorInner I M m (T x (u i x)) (covTensorConn I M (m + 1) S x v (u i x)) +
          (covTensorInner I M m (T x (leviCivitaConnection I M (u i) x v)) (S x (u i x)) +
            covTensorInner I M m (T x (u i x)) (S x (leviCivitaConnection I M (u i) x v))) := by
      rw [mvfderiv_covTensorInner m (hT.clm_bundle_apply (hu_at i))
        (hS.clm_bundle_apply (hu_at i)) v,
        covTensorConn_succ_apply I M m hT (hu_at i) v,
        covTensorConn_succ_apply I M m hS (hu_at i) v,
        covTensorInner_sub_left, covTensorInner_sub_right]
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcancel, add_zero]

/-- The covariant derivative `∇ T` of a `(0, m)`-tensor field as a `(0, m + 1)`-tensor field. -/
def covTensorDeriv (m : ℕ) (T : Π x : M, CovTensor I M m x) (x : M) :
    CovTensor I M (m + 1) x :=
  covTensorConn I M m T x

theorem covTensorDeriv_apply (m : ℕ) (T : Π x : M, CovTensor I M m x) (x : M)
    (v : TangentSpace I x) :
    covTensorDeriv I M m T x v = covTensorConn I M m T x v := by
  rw [covTensorDeriv]

variable [T2Space M]

instance instContMDiffCovariantDerivativeCovTensorConn :
    (m : ℕ) → ContMDiffCovariantDerivative (covTensorConn I M m) ∞
  | 0 => inferInstanceAs (ContMDiffCovariantDerivative
      (CovariantDerivative.trivial (I := I) (M := M) ℝ) ∞)
  | m + 1 =>
    let _ := instContMDiffCovariantDerivativeCovTensorConn m
    inferInstanceAs (ContMDiffCovariantDerivative
      ((leviCivitaConnection I M).hom (covTensorConn I M m)) ∞)

/-- The **analyst's connection Laplacian** on covariant `(0, m)`-tensors:
`Δ T x = -(∇*∇ T) x = ∑_i (∇² T)(e_i, e_i)`. -/
def covTensorLaplacian (m : ℕ) (T : Π x : M, CovTensor I M m x) (x : M) :
    CovTensor I M m x :=
  -((covTensorConn I M m).roughLaplacian (leviCivitaConnection I M) T x)

/-- In any orthonormal basis `b` of `T_x M`, `Δ T x = ∑_i (∇² T)(b i, b i)`. -/
theorem covTensorLaplacian_eq_sum {ι : Type*} [Fintype ι] (m : ℕ)
    (T : Π x : M, CovTensor I M m x) (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    covTensorLaplacian I M m T x =
      ∑ i, (covTensorConn I M m).secondCovariantDerivative
        (leviCivitaConnection I M) T x (b i) (b i) := by
  rw [covTensorLaplacian, CovariantDerivative.roughLaplacian_eq_sum _ _ _ _ b, neg_neg]

/-- On smooth scalar functions (`m = 0`), `covTensorLaplacian` agrees with `laplaceBeltrami`. -/
theorem covTensorLaplacian_zero_eq_laplaceBeltrami {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    covTensorLaplacian I M 0 f x = laplaceBeltrami I f x := by
  dsimp only [covTensorLaplacian, covTensorConn]
  rw [CovariantDerivative.roughLaplacian_trivial hf x, neg_neg]

/-- **Bochner / Weitzenböck norm-squared Laplacian identity** for any smooth `(0, m)`-tensor
field `T`: `Δ (|T|²) = 2 ⟪Δ T, T⟫ + 2 |∇ T|²`. -/
theorem laplaceBeltrami_covTensorNormSq (m : ℕ) {T : Π x : M, CovTensor I M m x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovTensorModel E m)) ∞ (covTensorSection I M m T))
    (x : M) :
    laplaceBeltrami I (fun y ↦ covTensorNormSq I M m (T y)) x =
      2 * covTensorInner I M m (covTensorLaplacian I M m T x) (T x) +
        2 * covTensorNormSq I M (m + 1) (covTensorDeriv I M m T x) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let f : M → ℝ := fun y ↦ covTensorInner I M m (T y) (T y)
  have hf : ContMDiff I 𝓘(ℝ) 2 f := (contMDiff_covTensorNormSq I M m hT).of_le (by simp)
  have hf_eq : (fun y ↦ covTensorNormSq I M m (T y)) = f := by
    funext y; exact covTensorNormSq_def I M m (T y)
  rw [hf_eq, laplaceBeltrami_eq_sum_hessian I f x b, covTensorLaplacian_eq_sum I M m T x b,
    covTensorInner_sum_left, covTensorNormSq_def, covTensorInner_succ_eq_sum I M m b,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨Y, hY, hYx⟩ := exists_contMDiff_section_eq I E ∞ (b i)
  have hYT : ContMDiff I (I.prod 𝓘(ℝ, CovTensorModel E m)) ∞
      (covTensorSection I M m (fun y ↦ covTensorConn I M m T y (Y y))) :=
    (covTensorConn I M m).contMDiff_apply hY hT
  have hfd : (fun y ↦ mvfderiv I f y (Y y)) =
      (2 : ℝ) • fun y ↦ covTensorInner I M m (covTensorConn I M m T y (Y y)) (T y) := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, f]
    rw [mvfderiv_covTensorInner I M m (hT.mdifferentiableAt (by simp))
      (hT.mdifferentiableAt (by simp)) (Y y), covTensorInner_symm I M m (T y)]
    ring
  rw [← hYx, hessian_apply_eq_mvfderiv_sub x (hf x) Y Y (hY.mdifferentiableAt (by simp)), hfd,
    mvfderiv_const_smul_field, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    mvfderiv_covTensorInner I M m (hYT.mdifferentiableAt (by simp))
      (hT.mdifferentiableAt (by simp)) (Y x)]
  dsimp only [f]
  rw [mvfderiv_covTensorInner I M m (hT.mdifferentiableAt (by simp))
      (hT.mdifferentiableAt (by simp)) (leviCivitaConnection I M Y x (Y x)),
    covTensorInner_symm I M m (T x) (covTensorConn I M m T x _),
    CovariantDerivative.secondCovariantDerivative_apply _ _ hT x hY,
    covTensorInner_sub_left, covTensorDeriv_apply]
  ring

end CovTensorOperators

/-! ### 3. Universe-Polymorphic `(0, 2)`-Tensor Connection, Laplacian, and Ricci Identity -/

section BilinTensorOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- Total-space section map for a `(0, 2)`-tensor field, fixing the model fiber explicitly. -/
abbrev bilinTensorSection
    (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    M → TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
    (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (h x)

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The Frobenius inner product on `(0, 2)`-tensors, universe-polymorphic in the model space `E`.
When `E : Type`, this agrees definitionally with `covTensorInner I M 2`. -/
def bilinTensorInner {x : M}
    (T S : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : ℝ :=
  ∑ i, ∑ j, T (stdOrthonormalBasis ℝ (TangentSpace I x) i)
      (stdOrthonormalBasis ℝ (TangentSpace I x) j) *
    S (stdOrthonormalBasis ℝ (TangentSpace I x) i)
      (stdOrthonormalBasis ℝ (TangentSpace I x) j)

/-- The squared Frobenius norm of a `(0, 2)`-tensor at `x : M`. -/
def bilinTensorNormSq {x : M}
    (T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : ℝ :=
  bilinTensorInner I M T T

@[simp]
theorem bilinTensorNormSq_def {x : M}
    (T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    bilinTensorNormSq I M T = bilinTensorInner I M T T := by
  rw [bilinTensorNormSq]

/-- Basis independence of `bilinTensorInner`. -/
theorem bilinTensorInner_eq_sum {ι : Type*} [Fintype ι] {x : M}
    (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (T S : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    bilinTensorInner I M T S = ∑ i, ∑ j, T (b i) (b j) * S (b i) (b j) := by
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hrow (u v : TangentSpace I x) :
      ∑ j, T u (e j) * S v (e j) = ∑ j, T u (b j) * S v (b j) := by
    let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
      LinearMap.mk₂ ℝ (fun a c ↦ T u a * S v c)
        (fun _ _ _ ↦ by rw [map_add, add_mul]) (fun _ _ _ ↦ by rw [map_smul]; simp [mul_assoc])
        (fun _ _ _ ↦ by rw [map_add, mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm])
    change ∑ j, B (e j) (e j) = ∑ j, B (b j) (b j)
    rw [← LinearMap.BilinMap.metricTrace_eq_sum B e, LinearMap.BilinMap.metricTrace_eq_sum B b]
  change ∑ i, ∑ j, T (e i) (e j) * S (e i) (e j) = _
  simp_rw [hrow]; rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let C : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a c ↦ T a (b j) * S c (b j))
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm])
  change ∑ i, C (e i) (e i) = ∑ i, C (b i) (b i)
  rw [← LinearMap.BilinMap.metricTrace_eq_sum C e, LinearMap.BilinMap.metricTrace_eq_sum C b]

theorem bilinTensorNormSq_nonneg {x : M}
    (T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    0 ≤ bilinTensorNormSq I M T := by
  rw [bilinTensorNormSq, bilinTensorInner]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

variable [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The induced Levi-Civita covariant derivative on `(0, 2)`-tensors, universe-polymorphic. -/
def bilinTensorConn :
    CovariantDerivative I (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  (leviCivitaConnection I M).hom
    ((leviCivitaConnection I M).hom (CovariantDerivative.trivial (I := I) (M := M) ℝ))

/-- Evaluation of `bilinTensorConn` on differentiable vector fields. -/
theorem bilinTensorConn_apply
    {b : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {Y Z : Π x : M, TangentSpace I x} {x : M}
    (hb : MDiffAt (bilinTensorSection I M b) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x)
    (v : TangentSpace I x) :
    bilinTensorConn I M b x v (Y x) (Z x) =
      mvfderiv I (fun y ↦ b y (Y y) (Z y)) x v -
        b x (leviCivitaConnection I M Y x v) (Z x) -
        b x (Y x) (leviCivitaConnection I M Z x v) := by
  have hbY : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y (Y y))) x := hb.clm_bundle_apply hY
  have h1 := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (Z x))
    (CovariantDerivative.hom_apply (leviCivitaConnection I M)
      ((leviCivitaConnection I M).hom (CovariantDerivative.trivial (I := I) (M := M) ℝ))
      hb hY v)
  have h2 := CovariantDerivative.hom_apply (leviCivitaConnection I M)
    (CovariantDerivative.trivial (I := I) (M := M) ℝ) hbY hZ v
  simp only [FunLike.coe_sub, Pi.sub_apply] at h1 h2
  have htriv :
      CovariantDerivative.trivial (I := I) (M := M) ℝ (fun y ↦ b y (Y y) (Z y)) x v =
        mvfderiv I (fun y ↦ b y (Y y) (Z y)) x v :=
    congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L v)
      (CovariantDerivative.trivial_apply (I := I) (F := ℝ) (fun y ↦ b y (Y y) (Z y)) x)
  rw [htriv] at h2
  change ((leviCivitaConnection I M).hom ((leviCivitaConnection I M).hom
    (CovariantDerivative.trivial (I := I) (M := M) ℝ)) b x v (Y x)) (Z x) = _
  rw [h1, h2]; ring

/-- `bilinTensorConn` agrees with `derivBilinearTensor` (with direction first instead of last). -/
theorem bilinTensorConn_eq_derivBilinearTensor
    {b : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hb : MDiffAt (bilinTensorSection I M b) x) (u w v : TangentSpace I x) :
    bilinTensorConn I M b x v u w =
      (leviCivitaConnection I M).derivBilinearTensor b x u w v := by
  let Y := extend E u
  let Z := extend E w
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E u
  have hZ : MDiffAt (T% Z) x := mdifferentiableAt_extend I E w
  have hdiff : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x → MDiffAt (fun y ↦ b y (σ y) (τ y)) x := by
    intro σ τ hσ hτ
    have h := hb.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hσ hτ
    rw [mdifferentiableAt_totalSpace_iff] at h
    exact h.2
  have h1 := bilinTensorConn_apply I M hb hY hZ v
  have h2 := (leviCivitaConnection I M).derivBilinearTensor_apply hdiff hY hZ v
  simp only [Y, Z, extend_apply_self] at h1 h2
  rw [h1, h2]

variable [T2Space M]

instance instContMDiffCovariantDerivativeBilinTensorConn :
    ContMDiffCovariantDerivative (bilinTensorConn I M) ∞ :=
  inferInstanceAs (ContMDiffCovariantDerivative
    ((leviCivitaConnection I M).hom
      ((leviCivitaConnection I M).hom (CovariantDerivative.trivial (I := I) (M := M) ℝ))) ∞)

/-- The analyst's connection Laplacian on `(0, 2)`-tensors, universe-polymorphic in `E`:
`Δ h x = -(∇*∇ h) x = ∑_i (∇² h)(e_i, e_i)`. -/
def bilinTensorLaplacian
    (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  -((bilinTensorConn I M).roughLaplacian (leviCivitaConnection I M) T x)

theorem bilinTensorLaplacian_eq_sum {ι : Type*} [Fintype ι]
    (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    bilinTensorLaplacian I M T x =
      ∑ i, (bilinTensorConn I M).secondCovariantDerivative
        (leviCivitaConnection I M) T x (b i) (b i) := by
  rw [bilinTensorLaplacian, CovariantDerivative.roughLaplacian_eq_sum _ _ _ _ b, neg_neg]

/-- Curvature action of `bilinTensorConn` on `(0, 2)`-tensors. -/
theorem curvatureTensor_bilinTensorConn (x : M) (u v a b : TangentSpace I x)
    (h : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    (bilinTensorConn I M).curvatureTensor x u v h a b =
      -h ((leviCivitaConnection I M).curvatureTensor x u v a) b -
        h a ((leviCivitaConnection I M).curvatureTensor x u v b) := by
  have h0 (c : Bundle.Trivial M ℝ x) :
      (CovariantDerivative.trivial (I := I) (M := M) ℝ).curvatureTensor x u v c = 0 := by
    obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
    obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
    let σ : Π y : M, Bundle.Trivial M ℝ y := fun _ ↦ c
    have hσ : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun y ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) y (σ y)) := by
      intro y
      rw [contMDiffAt_totalSpace_iff]
      exact ⟨contMDiffAt_id, contMDiffAt_const⟩
    rw [curvatureTensor_apply (CovariantDerivative.trivial (I := I) (M := M) ℝ) x hX hY hσ,
      curvatureOperator_apply]
    have htriv (f : M → ℝ) (y : M) (w : TangentSpace I y) :
        (CovariantDerivative.trivial (I := I) (M := M) ℝ f y w : ℝ) = mvfderiv I f y w :=
      congrArg (fun L : TangentSpace I y →L[ℝ] ℝ ↦ L w)
        (CovariantDerivative.trivial_apply (I := I) (F := ℝ) f y)
    have hz (Z : Π y : M, TangentSpace I y) :
        (fun y ↦ CovariantDerivative.trivial (I := I) (M := M) ℝ σ y (Z y)) = 0 := by
      funext y; change (CovariantDerivative.trivial (I := I) (M := M) ℝ σ y (Z y) : ℝ) = 0
      rw [htriv (fun _ ↦ (c : ℝ)) y (Z y), mvfderiv_const]; rfl
    simp only [hz]
    change (CovariantDerivative.trivial (I := I) (M := M) ℝ (0 : M → ℝ) x (X x) : ℝ) -
        (CovariantDerivative.trivial (I := I) (M := M) ℝ (0 : M → ℝ) x (Y x) : ℝ) -
        (CovariantDerivative.trivial (I := I) (M := M) ℝ σ x _ : ℝ) = 0
    rw [htriv 0, htriv 0, htriv (fun _ ↦ (c : ℝ)), mvfderiv_const]
    have h0 : mvfderiv I (0 : M → ℝ) x = 0 := mvfderiv_const (I := I) (c := (0 : ℝ))
    rw [h0]; simp only [zero_apply, sub_self]
  change (((leviCivitaConnection I M).hom ((leviCivitaConnection I M).hom
    (CovariantDerivative.trivial (I := I) (M := M) ℝ))).curvatureTensor x u v h a) b = _
  rw [CovariantDerivative.curvatureTensor_hom_apply]
  simp only [FunLike.coe_sub, Pi.sub_apply]
  rw [CovariantDerivative.curvatureTensor_hom_apply, h0]
  ring

/-- **Ricci identity for smooth `(0, 2)`-tensors**:
`(∇² h)(u, v)(a, b) - (∇² h)(v, u)(a, b) = -h(R(u, v) a, b) - h(a, R(u, v) b)`. -/
theorem secondCovariantDerivative_bilinTensor_sub_swap
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hh : CMDiff ∞ (bilinTensorSection I M h)) (x : M) (u v a b : TangentSpace I x) :
    (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x u v a b -
      (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x v u a b =
      -h x ((leviCivitaConnection I M).curvatureTensor x u v a) b -
        h x a ((leviCivitaConnection I M).curvatureTensor x u v b) := by
  have hricci := CovariantDerivative.secondCovariantDerivative_sub_swap_of_isTorsionFree
    (bilinTensorConn I M) (leviCivitaConnection I M)
    ((isTorsionFree_iff_torsion_eq_zero _).mpr (torsion_leviCivitaConnection_eq_zero I))
    hh x u v
  have happ := congrArg
    (fun T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ T a b) hricci
  simpa only [FunLike.coe_sub, Pi.sub_apply, curvatureTensor_bilinTensorConn] using happ

/-- The Hessian of the metric trace of a smooth `(0, 2)`-tensor equals the metric trace of its
second covariant derivative: `Hess (tr_g h)(u, v) = ∑_i (∇² h)(u, v)(e_i, e_i)`. -/
theorem hessian_bilinFormTrace_eq_sum_secondCovariantDerivative {ι : Type*} [Fintype ι]
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hh : CMDiff ∞ (bilinTensorSection I M h)) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    hessian I
        (fun y ↦ LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂ (h y))) x u v =
      ∑ i, (bilinTensorConn I M).secondCovariantDerivative
        (leviCivitaConnection I M) h x u v (b i) (b i) := by
  let f : M → ℝ := fun y ↦
    LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂ (h y))
  have hdiff_h (y : M) : ∀ ⦃σ τ : Π z : M, TangentSpace I z⦄,
      MDiffAt (T% σ) y → MDiffAt (T% τ) y → MDiffAt (fun z ↦ h z (σ z) (τ z)) y := by
    intro σ τ hσ hτ
    have hd := ((hh y).mdifferentiableAt (by simp)).clm_bundle_apply₂
      (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hσ hτ
    rw [mdifferentiableAt_totalSpace_iff] at hd
    exact hd.2
  have hf_smooth : ContMDiff I 𝓘(ℝ) ∞ f := by
    intro y
    obtain ⟨U, hU, hyU, e, he_frame, he_ortho⟩ :=
      TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (F := E) (V := TangentSpace I) (n := ∞) y
    have hsum : ContMDiffAt I 𝓘(ℝ) ∞ (fun z ↦ ∑ i, h z (e i z) (e i z)) y :=
      contMDiffAt_finsetSum fun i _ ↦
        (contMDiffAt_totalSpace_iff.mp ((hh y).clm_bundle_apply₂ (F₃ := ℝ)
          (E₃ := Bundle.Trivial M ℝ) (he_frame.contMDiffAt hU hyU i)
          (he_frame.contMDiffAt hU hyU i))).2
    refine hsum.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hyU] with z hz
    let bz : OrthonormalBasis (Fin (finrank ℝ E)) ℝ (TangentSpace I z) :=
      OrthonormalBasis.mk (he_ortho z hz)
        ((he_ortho z hz).linearIndependent.span_eq_top_of_card_eq_finrank'
          (by simp only [Fintype.card_fin]; rfl)).ge
    dsimp only [f]
    rw [LinearMap.BilinMap.metricTrace_eq_sum _ bz]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [bz, OrthonormalBasis.coe_mk]
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  let β : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ bilinTensorConn I M h y (Y y)
  have hβ : CMDiff ∞ (bilinTensorSection I M β) := (bilinTensorConn I M).contMDiff_apply hY hh
  have hdiff_β (y : M) : ∀ ⦃σ τ : Π z : M, TangentSpace I z⦄,
      MDiffAt (T% σ) y → MDiffAt (T% τ) y → MDiffAt (fun z ↦ β z (σ z) (τ z)) y := by
    intro σ τ hσ hτ
    have hd := ((hβ y).mdifferentiableAt (by simp)).clm_bundle_apply₂
      (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hσ hτ
    rw [mdifferentiableAt_totalSpace_iff] at hd
    exact hd.2
  have htr_β : (fun y ↦ mvfderiv I f y (Y y)) =
      fun y ↦ LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂ (β y)) := by
    funext y
    let by_ := stdOrthonormalBasis ℝ (TangentSpace I y)
    rw [(isMetricCompatible_leviCivitaConnection I).mvfderiv_metricTrace_apply_eq_sum
        (hdiff_h y) by_ (Y y),
      LinearMap.BilinMap.metricTrace_eq_sum _ by_]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa only [β, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply] using
      (bilinTensorConn_eq_derivBilinearTensor I M ((hh y).mdifferentiableAt (by simp))
        (by_ i) (by_ i) (Y y)).symm
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  rw [hessian_apply_eq_mvfderiv_sub x ((hf_smooth.of_le (by simp)) x) X Y
    (hY.mdifferentiableAt (by simp)), htr_β,
    (isMetricCompatible_leviCivitaConnection I).mvfderiv_metricTrace_apply_eq_sum
      (hdiff_β x) b (X x),
    (isMetricCompatible_leviCivitaConnection I).mvfderiv_metricTrace_apply_eq_sum (hdiff_h x) b
      (leviCivitaConnection I M Y x (X x)),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← bilinTensorConn_eq_derivBilinearTensor I M ((hβ x).mdifferentiableAt (by simp)),
    ← bilinTensorConn_eq_derivBilinearTensor I M ((hh x).mdifferentiableAt (by simp)),
    CovariantDerivative.secondCovariantDerivative_apply _ _ hh x hY]
  rfl

/-- The metric trace commutes with the `(0, 2)`-tensor Laplacian:
`∑_i (Δ h)(e_i, e_i) = Δ (tr_g h)`. -/
theorem sum_bilinTensorLaplacian_eq_laplaceBeltrami_trace {ι : Type*} [Fintype ι]
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hh : CMDiff ∞ (bilinTensorSection I M h)) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, bilinTensorLaplacian I M h x (b i) (b i) =
      laplaceBeltrami I
        (fun y ↦ LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂ (h y))) x := by
  rw [laplaceBeltrami_eq_sum_hessian I _ x b, bilinTensorLaplacian_eq_sum I M h x b]
  simp only [FunLike.coe_sum, Finset.sum_apply,
    hessian_bilinFormTrace_eq_sum_secondCovariantDerivative I M hh x b]
  exact Finset.sum_comm

/-- The Ricci tensor packaged as a continuous `(0, 2)`-tensor field. -/
def ricciTensorCLM (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  ((leviCivitaConnection I M).ricciTensor x).toContinuousBilinearMap

@[simp]
theorem ricciTensorCLM_apply (x : M) (u v : TangentSpace I x) :
    ricciTensorCLM I M x u v = (leviCivitaConnection I M).ricciTensor x u v := by
  rw [ricciTensorCLM, LinearMap.toContinuousBilinearMap_apply]

/-- The Ricci tensor is a smooth section of the `(0, 2)`-tensor bundle. -/
theorem contMDiff_ricciTensorCLM : CMDiff ∞ (bilinTensorSection I M (ricciTensorCLM I M)) := by
  apply (TauCeti.Manifold.contMDiff_hom_iff (ricciTensorCLM I M)).2
  intro X hX
  apply (TauCeti.Manifold.contMDiff_hom_iff (fun y ↦ ricciTensorCLM I M y (X y))).2
  intro Y hY x
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, ?_⟩
  simpa [ricciTensorCLM_apply] using
    (leviCivitaConnection I M).contMDiffAt_ricciTensor_apply (hX x) (hY x)

/-- Pointwise Cauchy–Schwarz inequality between scalar curvature and Ricci norm:
`Scal² ≤ dim(M) * |Ric|²`. -/
theorem scalarCurvature_sq_le_finrank_mul_ricciNormSq (x : M) :
    (leviCivitaConnection I M).scalarCurvature x ^ 2 ≤
      (finrank ℝ E : ℝ) * bilinTensorNormSq I M (ricciTensorCLM I M x) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [(leviCivitaConnection I M).scalarCurvature_eq_sum x b, bilinTensorNormSq_def,
    bilinTensorInner_eq_sum I M b]
  have hdiag : ∑ i, ((leviCivitaConnection I M).ricciTensor x (b i) (b i)) ^ 2 ≤
      ∑ i, ∑ j, ricciTensorCLM I M x (b i) (b j) * ricciTensorCLM I M x (b i) (b j) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa only [sq, ricciTensorCLM_apply] using
      Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (ricciTensorCLM I M x (b i) (b j)))
        (Finset.mem_univ i)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (f := fun _ : Fin (finrank ℝ (TangentSpace I x)) ↦ (1 : ℝ))
    (g := fun i : Fin (finrank ℝ (TangentSpace I x)) ↦
      (leviCivitaConnection I M).ricciTensor x (b i) (b i))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg _))

end BilinTensorOperators

end TauCeti.Manifold
