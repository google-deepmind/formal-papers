/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Convex.Subdifferential.Basic
public import TauCeti.Analysis.Convex.Subdifferential.InnerProduct
public import TauCeti.Analysis.Convex.Subdifferential.Intrinsic
public import TauCeti.Analysis.Convex.Subdifferential.MaxFormula
public import TauCeti.Analysis.Convex.Subdifferential.Nonempty
public import TauCeti.Analysis.Convex.Subdifferential.Quadratic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.StrictTangent
import TauCeti.Analysis.Convex.Subgradient.Image

/-!
# Legendre Duality and Parametric Laplace Potentials

This module develops two closely related pieces of smooth convex analysis on real inner product
spaces:

1. **Legendre duality for globally differentiable strictly convex functions** (Rockafellar's
   Legendre-type duality theorem in the globally differentiable setting). On a complete real inner
   product space `V`, a globally differentiable strictly convex function `f : V → ℝ` has a single-
   valued, injective, continuous subdifferential equal to `gradient f`, and the Fenchel–Young
   equality characterizes `gradient f x = y`. When `V` is finite-dimensional,
   `Set.range (gradient f)` is an open convex set equal to the interior of the effective domain of
   the Legendre–Fenchel conjugate `f⋆`, the real representative `y ↦ (f⋆ y).toReal` is `C¹` and
   strictly convex on `Set.range (gradient f)` with gradient inverse to `gradient f`, and
   `gradient f` induces a homeomorphism `V ≃ₜ Set.range (gradient f)`.

2. **Parametric exponential / Laplace potentials**. Given a measure `μ` on `X`, a subset `M ⊆ X`,
   and a map `L : X → V`, the Laplace potential is
   `laplacePotential μ M L x = ∫ v in M, Real.exp ⟪x, L v⟫_ℝ ∂μ`.
   When `M` is compact and measurable with `μ M < ∞` and `L` is continuous on `M`, the potential
   is `C^∞` (with explicit Fréchet derivative and gradient given by differentiating under the
   integral sign) and convex; if moreover `μ` assigns positive measure to every relatively open
   nonempty subset of `M` and `L '' M` spans `V`, then `laplacePotential μ M L` is strictly convex
   on `Set.univ`.

## Main declarations

* **Legendre duality**:
  `StrictConvexOn.gradient_mem_subdifferential`,
  `StrictConvexOn.mem_subdifferential_iff_eq_gradient`,
  `StrictConvexOn.injective_gradient`, `StrictConvexOn.continuous_gradient`,
  `StrictConvexOn.fenchelConjugate_eq_iff_gradient_eq`,
  `StrictConvexOn.exists_fenchelConjugate_eq_iff_mem_range_gradient`,
  `StrictConvexOn.isOpen_range_gradient`,
  `StrictConvexOn.range_gradient_eq_interior_effectiveDomain`,
  `StrictConvexOn.convex_range_gradient`,
  `StrictConvexOn.hasGradientAt_fenchelConjugate_toReal`,
  `StrictConvexOn.gradient_fenchelConjugate_gradient`,
  `StrictConvexOn.gradient_gradient_fenchelConjugate`,
  `StrictConvexOn.contDiffOn_one_fenchelConjugate_toReal`,
  `StrictConvexOn.strictConvexOn_fenchelConjugate_toReal`,
  `StrictConvexOn.gradientHomeomorph`.
* **Parametric Laplace potential**:
  `TauCeti.laplacePotential`, `TauCeti.laplacePotential_def`, `TauCeti.laplacePotential_apply`,
  `TauCeti.laplacePotential_empty`, `TauCeti.laplacePotential_zero_measure`,
  `TauCeti.laplacePotential_nonneg`, `TauCeti.laplacePotential_zero`,
  `TauCeti.laplacePotential_pos`, `TauCeti.integrableOn_exp_inner`,
  `TauCeti.hasFDerivAt_laplacePotential`, `TauCeti.hasGradientAt_laplacePotential`,
  `TauCeti.gradient_laplacePotential`, `TauCeti.differentiable_laplacePotential`,
  `TauCeti.contDiff_laplacePotential`, `TauCeti.convexOn_laplacePotential`,
  `TauCeti.strictConvexOn_laplacePotential`.
* **Witnesses**:
  `TauCeti.strictConvexOn_exp_range_gradient`,
  `TauCeti.fenchelConjugate_exp_toReal_apply`,
  `TauCeti.exists_gradientHomeomorph_exp`,
  `TauCeti.strictConvexOn_laplacePotential_Icc`,
  `TauCeti.contDiff_laplacePotential_Icc`,
  `TauCeti.laplacePotential_Icc_zero`,
  `TauCeti.not_strictConvexOn_laplacePotential_zero_map`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology

namespace TauCeti

/-! ### Legendre duality on complete real inner product spaces -/

section CompleteSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {f : V → ℝ}

/-- At any point of differentiability, the gradient of a globally strictly convex function
is a subgradient of its `EReal` coercion for the inner product pairing. -/
theorem _root_.StrictConvexOn.gradient_mem_subdifferential (hf : StrictConvexOn ℝ univ f)
    {x : V} (hd : DifferentiableAt ℝ f x) :
    gradient f x ∈ subdifferential (innerₗ V) (fun z ↦ (f z : EReal)) x := by
  rw [mem_subdifferential_coe_iff]
  intro x'
  have hle := hf.convexOn.inner_gradient_sub_le hd x'
  rw [innerₗ_apply_apply, real_inner_comm]
  linarith

/-- At any point of differentiability of a globally strictly convex function, the subdifferential
is the singleton consisting of the gradient. -/
theorem _root_.StrictConvexOn.mem_subdifferential_iff_eq_gradient (hf : StrictConvexOn ℝ univ f)
    {x y : V} (hd : DifferentiableAt ℝ f x) :
    y ∈ subdifferential (innerₗ V) (fun z ↦ (f z : EReal)) x ↔ y = gradient f x := by
  refine ⟨fun hy ↦ ?_, fun h ↦ h ▸ hf.gradient_mem_subdifferential hd⟩
  have h := gradient_toReal_eq_of_mem_subdifferential hy
    (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _)
    (by simpa only [EReal.toReal_coe] using hd)
  simpa only [EReal.toReal_coe] using h.symm

/-- The gradient of a globally differentiable strictly convex function is injective. -/
theorem _root_.StrictConvexOn.injective_gradient (hf : StrictConvexOn ℝ univ f)
    (hf_diff : Differentiable ℝ f) : Function.Injective (gradient f) := fun x₁ x₂ h ↦
  hf.eq_of_mem_subdifferential (innerₗ V) (mem_univ x₁) (mem_univ x₂)
    (hf.gradient_mem_subdifferential (hf_diff x₁))
    (h ▸ hf.gradient_mem_subdifferential (hf_diff x₂))

/-- The gradient of a globally differentiable strictly convex function is continuous. -/
theorem _root_.StrictConvexOn.continuous_gradient (hf : StrictConvexOn ℝ univ f)
    (hf_diff : Differentiable ℝ f) : Continuous (gradient f) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (tendsto_snd_subdifferentialNhds (f := fun z ↦ (f z : EReal))
    (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _)
    (by simpa only [EReal.toReal_coe] using (hf_diff x).hasGradientAt)).comp
    (tendsto_subdifferentialNhds tendsto_id
      (Eventually.of_forall fun z ↦ hf.gradient_mem_subdifferential (hf_diff z)))

/-- Fenchel–Young equality for a globally strictly convex function differentiable at `x`:
the conjugate at `y` equals `⟪x, y⟫_ℝ - f x` if and only if `gradient f x = y`. -/
theorem _root_.StrictConvexOn.fenchelConjugate_eq_iff_gradient_eq (hf : StrictConvexOn ℝ univ f)
    {x y : V} (hd : DifferentiableAt ℝ f x) :
    fenchelConjugate (innerₗ V) (fun z ↦ (f z : EReal)) y = ((⟪x, y⟫_ℝ - f x : ℝ) : EReal) ↔
      gradient f x = y := by
  have hsub := (mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ V)
    (f := fun z ↦ (f z : EReal)) (x := x) (y := y)).symm.trans
    (hf.mem_subdifferential_iff_eq_gradient hd)
  rw [eq_comm (a := gradient f x)]
  refine Iff.trans ?_ hsub
  simp only [innerₗ_apply_apply]
  exact ⟨fun h ↦ by rw [h, ← EReal.coe_add, add_sub_cancel],
    fun h ↦ by rw [EReal.coe_sub, ← h, EReal.add_sub_cancel_left]⟩

/-- For a globally differentiable strictly convex function, the conjugate supremum at `y` is
attained at some `x` if and only if `y` lies in the range of `gradient f`. -/
theorem _root_.StrictConvexOn.exists_fenchelConjugate_eq_iff_mem_range_gradient
    (hf : StrictConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f) (y : V) :
    (∃ x : V, fenchelConjugate (innerₗ V) (fun z ↦ (f z : EReal)) y =
      ((⟪x, y⟫_ℝ - f x : ℝ) : EReal)) ↔ y ∈ range (gradient f) := by
  simp only [mem_range, hf.fenchelConjugate_eq_iff_gradient_eq (hf_diff _)]

end CompleteSpace

/-! ### Legendre duality on finite-dimensional real inner product spaces -/

section FiniteDimensional

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {f : V → ℝ}

/-- The range of the gradient of a globally differentiable strictly convex function on a
finite-dimensional real inner product space is open. -/
theorem _root_.StrictConvexOn.isOpen_range_gradient (hf : StrictConvexOn ℝ univ f)
    (hf_diff : Differentiable ℝ f) : IsOpen (range (gradient f)) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · rw [eq_univ_of_forall (s := range (gradient f)) fun _ ↦ ⟨0, Subsingleton.elim _ _⟩]
    exact isOpen_univ
  rw [Metric.isOpen_iff]
  rintro _ ⟨x₀, rfl⟩
  let φ : V → ℝ := fun x ↦ f x - f x₀ - ⟪x - x₀, gradient f x₀⟫_ℝ
  have hφ_cont : Continuous φ :=
    (hf_diff.continuous.sub continuous_const).sub
      ((continuous_id.sub continuous_const).inner continuous_const)
  obtain ⟨xm, hxm_mem, hxm_min⟩ := (isCompact_sphere x₀ 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hφ_cont.continuousOn
  have hδ : 0 < φ xm := by
    have hne : x₀ ≠ xm := by rintro rfl; simp [mem_sphere_iff_norm] at hxm_mem
    have hlt := hf.fderiv_lt_sub_of_mem_closure isOpen_univ
      (by simpa [closure_univ] using hf.convexOn) (mem_univ x₀) (by simp) hne (hf_diff x₀)
    have hfd : fderiv ℝ f x₀ (xm - x₀) = ⟪xm - x₀, gradient f x₀⟫_ℝ := by
      rw [← toDual_gradient, toDual_apply_apply, real_inner_comm]
    dsimp only [φ]
    linarith
  refine ⟨φ xm, hδ, fun y hy ↦ ?_⟩
  let ψ : V → ℝ := fun x ↦ f x - ⟪x, y⟫_ℝ
  obtain ⟨x₁, hx₁_mem, hx₁_min⟩ := (isCompact_closedBall x₀ 1).exists_isMinOn
    ⟨x₀, mem_closedBall_self zero_le_one⟩
    (hf_diff.continuous.sub (continuous_id.inner continuous_const)).continuousOn
  have hx₁_ball : x₁ ∈ ball x₀ 1 := by
    refine mem_ball.2 (lt_of_le_of_ne (mem_closedBall.1 hx₁_mem) fun hdist ↦ ?_)
    have hnorm1 : ‖x₁ - x₀‖ = 1 := by rwa [← dist_eq_norm]
    have hcs : ⟪x₁ - x₀, y - gradient f x₀⟫_ℝ ≤ ‖y - gradient f x₀‖ :=
      (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans_eq (by rw [hnorm1, one_mul]))
    have hy_lt : ‖y - gradient f x₀‖ < φ xm := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hxm_le : φ xm ≤ φ x₁ := hxm_min (mem_sphere.2 hdist)
    have hψ_le : ψ x₁ ≤ ψ x₀ := hx₁_min (mem_closedBall_self zero_le_one)
    have hsub : ψ x₁ - ψ x₀ = φ x₁ - ⟪x₁ - x₀, y - gradient f x₀⟫_ℝ := by
      dsimp only [ψ, φ]
      rw [inner_sub_right, inner_sub_left, inner_sub_left]
      ring
    linarith
  have hloc : IsLocalMin ψ x₁ := hx₁_min.isLocalMin (closedBall_mem_nhds_of_mem hx₁_ball)
  have hderiv : HasFDerivAt ψ (toDual ℝ V (gradient f x₁ - y)) x₁ := by
    have hinner : HasFDerivAt (fun x ↦ ⟪x, y⟫_ℝ) (toDual ℝ V y) x₁ := by
      have heq : (fun x ↦ ⟪x, y⟫_ℝ) = ⇑(toDual ℝ V y) := by
        ext x; rw [toDual_apply_apply, real_inner_comm]
      exact heq ▸ (toDual ℝ V y).hasFDerivAt
    have hsub := (hf_diff x₁).hasGradientAt.hasFDerivAt.sub hinner
    rw [← map_sub] at hsub
    exact hsub
  have hzero : gradient f x₁ - y = 0 :=
    (toDual ℝ V).injective (by simpa only [map_zero] using hloc.hasFDerivAt_eq_zero hderiv)
  exact ⟨x₁, sub_eq_zero.1 hzero⟩

/-- The range of `gradient f` equals the interior of the effective domain of the conjugate `f⋆`. -/
theorem _root_.StrictConvexOn.range_gradient_eq_interior_effectiveDomain
    (hf : StrictConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f) :
    range (gradient f) =
      interior {y : V | fenchelConjugate (innerₗ V) (fun x ↦ (f x : EReal)) y ≠ ⊤} := by
  let fE : V → EReal := fun x ↦ (f x : EReal)
  let fStar : V → EReal := fenchelConjugate (innerₗ V) fE
  refine Subset.antisymm ?_ ?_
  · refine interior_maximal ?_ (hf.isOpen_range_gradient hf_diff)
    rintro _ ⟨x, rfl⟩
    exact fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ V)
      (hf.gradient_mem_subdifferential (hf_diff x))
  · intro y hy
    have hbot : ∀ z, fStar z ≠ ⊥ := fun z ↦
      fenchelConjugate_ne_bot (innerₗ V) (x := 0) (EReal.coe_ne_top (f 0)) z
    obtain ⟨x, hx⟩ := nonempty_subdifferential_of_mem_intrinsicInterior
      (convex_epigraph_fenchelConjugate (innerₗ V) fE) (hbot y)
      (interior_subset_intrinsicInterior (𝕜 := ℝ) hy)
    have hbiconj : fenchelConjugate (innerₗ V).flip fStar x = fE x :=
      fenchelConjugate_flip_fenchelConjugate_eq_of_mem_subdifferential (innerₗ V)
        (hf.gradient_mem_subdifferential (hf_diff x))
    have hy_sub : y ∈ subdifferential (innerₗ V) fE x :=
      (mem_subdifferential_fenchelConjugate_iff (innerₗ V) hbiconj).1
        (by simpa only [flip_innerₗ] using hx)
    exact ⟨x, ((hf.mem_subdifferential_iff_eq_gradient (hf_diff x)).1 hy_sub).symm⟩

/-- The range of the gradient of a globally differentiable strictly convex function on a
finite-dimensional real inner product space is convex. -/
theorem _root_.StrictConvexOn.convex_range_gradient (hf : StrictConvexOn ℝ univ f)
    (hf_diff : Differentiable ℝ f) : Convex ℝ (range (gradient f)) := by
  rw [hf.range_gradient_eq_interior_effectiveDomain hf_diff]
  exact (convex_setOf_ne_top (convex_epigraph_fenchelConjugate (innerₗ V) _)).interior

/-- Continuity of the left inverse of `gradient f` on `range (gradient f)`. -/
private lemma continuousAt_invFun_gradient (hf : StrictConvexOn ℝ univ f)
    (hf_diff : Differentiable ℝ f) {y₀ : V} (hy₀ : y₀ ∈ range (gradient f)) :
    ContinuousAt (Function.invFun (gradient f)) y₀ := by
  let fE : V → EReal := fun x ↦ (f x : EReal)
  let fStar : V → EReal := fenchelConjugate (innerₗ V) fE
  let T : V → V := Function.invFun (gradient f)
  have hT_sub : ∀ y ∈ range (gradient f), T y ∈ subdifferential (innerₗ V) fStar y := fun y hy ↦ by
    have hgrad : y ∈ subdifferential (innerₗ V) fE (T y) :=
      (hf.mem_subdifferential_iff_eq_gradient (hf_diff (T y))).2 (Function.invFun_eq hy).symm
    simpa only [flip_innerₗ] using
      mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ V) hgrad
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, closedBall y₀ r ⊆ range (gradient f) :=
    nhds_basis_closedBall.mem_iff.1 ((hf.isOpen_range_gradient hf_diff).mem_nhds hy₀)
  have hbot : ∀ z, fStar z ≠ ⊥ := fun z ↦
    fenchelConjugate_ne_bot (innerₗ V) (x := 0) (EReal.coe_ne_top (f 0)) z
  obtain ⟨R, hR⟩ := exists_norm_le_of_mem_subdifferential
    (convex_epigraph_fenchelConjugate (innerₗ V) fE) hbot (isCompact_closedBall y₀ r)
    ((hf.range_gradient_eq_interior_effectiveDomain hf_diff) ▸ hball)
  refine (isCompact_closedBall (0 : V) R).tendsto_nhds_of_unique_mapClusterPt
    (eventually_of_mem (closedBall_mem_nhds y₀ hr) fun z hz ↦
      mem_closedBall_zero_iff.2 (hR z hz (T z) (hT_sub z (hball hz)))) ?_
  intro x _ hx
  obtain ⟨u, hTu, hu⟩ := hx.exists_seq_tendsto
  have hgrad_lim : Tendsto (fun n ↦ gradient f (T (u n))) atTop (𝓝 (gradient f x)) :=
    (hf.continuous_gradient hf_diff).continuousAt.tendsto.comp hTu
  have hu_mem : ∀ᶠ n in atTop, u n ∈ range (gradient f) :=
    hu.eventually ((hf.isOpen_range_gradient hf_diff).mem_nhds hy₀)
  have hgrad_eq : Tendsto (fun n ↦ gradient f (T (u n))) atTop (𝓝 y₀) :=
    hu.congr' (hu_mem.mono fun n hn ↦ (Function.invFun_eq hn).symm)
  exact hf.injective_gradient hf_diff
    ((tendsto_nhds_unique hgrad_lim hgrad_eq).trans (Function.invFun_eq hy₀).symm)

/-- The real representative of the Legendre–Fenchel conjugate has gradient `x` at `gradient f x`. -/
theorem _root_.StrictConvexOn.hasGradientAt_fenchelConjugate_toReal
    (hf : StrictConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f) (x : V) :
    HasGradientAt
      (fun y ↦ (fenchelConjugate (innerₗ V) (fun z ↦ (f z : EReal)) y).toReal)
      x (gradient f x) := by
  let fE : V → EReal := fun z ↦ (f z : EReal)
  let T : V → V := Function.invFun (gradient f)
  have hTx : T (gradient f x) = x := Function.leftInverse_invFun (hf.injective_gradient hf_diff) x
  have hmem : ∀ᶠ z in 𝓝 (gradient f x),
      T z ∈ subdifferential (innerₗ V) (fenchelConjugate (innerₗ V) fE) z := by
    filter_upwards [(hf.isOpen_range_gradient hf_diff).mem_nhds ⟨x, rfl⟩] with z hz
    have hgrad : z ∈ subdifferential (innerₗ V) fE (T z) :=
      (hf.mem_subdifferential_iff_eq_gradient (hf_diff (T z))).2 (Function.invFun_eq hz).symm
    simpa only [flip_innerₗ] using
      mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ V) hgrad
  have hgrad := hasGradientAt_toReal_of_continuousAt_subgradient (T := T)
    (continuousAt_invFun_gradient hf hf_diff ⟨x, rfl⟩) hmem
  rw [hTx] at hgrad
  exact hgrad

/-- The gradient of the real representative of `f⋆` is a left inverse to `gradient f`. -/
theorem _root_.StrictConvexOn.gradient_fenchelConjugate_gradient
    (hf : StrictConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f) (x : V) :
    gradient (fun y ↦ (fenchelConjugate (innerₗ V) (fun z ↦ (f z : EReal)) y).toReal)
      (gradient f x) = x :=
  (hf.hasGradientAt_fenchelConjugate_toReal hf_diff x).gradient

/-- On `range (gradient f)`, `gradient f` is a left inverse to the gradient of `(f⋆ ·).toReal`. -/
theorem _root_.StrictConvexOn.gradient_gradient_fenchelConjugate
    (hf : StrictConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f)
    {y : V} (hy : y ∈ range (gradient f)) :
    gradient f
      (gradient (fun z ↦ (fenchelConjugate (innerₗ V) (fun w ↦ (f w : EReal)) z).toReal) y) =
      y := by
  obtain ⟨x, rfl⟩ := hy
  rw [hf.gradient_fenchelConjugate_gradient hf_diff x]

/-- Continuity of `gradient (f⋆ ·).toReal` on `range (gradient f)`. -/
private lemma continuousOn_gradient_fenchelConjugate_toReal (hf : StrictConvexOn ℝ univ f)
    (hf_diff : Differentiable ℝ f) :
    ContinuousOn
      (gradient (fun y ↦ (fenchelConjugate (innerₗ V) (fun z ↦ (f z : EReal)) y).toReal))
      (range (gradient f)) := by
  intro y₀ hy₀
  have heq : EqOn
      (gradient (fun y ↦ (fenchelConjugate (innerₗ V) (fun z ↦ (f z : EReal)) y).toReal))
      (Function.invFun (gradient f)) (range (gradient f)) := by
    rintro _ ⟨x, rfl⟩
    rw [hf.gradient_fenchelConjugate_gradient hf_diff x,
      Function.leftInverse_invFun (hf.injective_gradient hf_diff) x]
  exact ((continuousAt_invFun_gradient hf hf_diff hy₀).continuousWithinAt).congr heq (heq hy₀)

/-- The real representative of the Legendre–Fenchel conjugate is `C¹` on `range (gradient f)`. -/
theorem _root_.StrictConvexOn.contDiffOn_one_fenchelConjugate_toReal
    (hf : StrictConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f) :
    ContDiffOn ℝ 1
      (fun y ↦ (fenchelConjugate (innerₗ V) (fun z ↦ (f z : EReal)) y).toReal)
      (range (gradient f)) := by
  let g : V → ℝ := fun y ↦ (fenchelConjugate (innerₗ V) (fun z ↦ (f z : EReal)) y).toReal
  intro y₀ hy₀
  refine (contDiffAt_one_iff.2 ⟨fun y ↦ toDual ℝ V (gradient g y), range (gradient f),
    (hf.isOpen_range_gradient hf_diff).mem_nhds hy₀,
    (toDual ℝ V).continuous.comp_continuousOn
      (continuousOn_gradient_fenchelConjugate_toReal hf hf_diff), ?_⟩).contDiffWithinAt
  rintro _ ⟨x, rfl⟩
  dsimp only [g]
  rw [hf.gradient_fenchelConjugate_gradient hf_diff x]
  exact (hf.hasGradientAt_fenchelConjugate_toReal hf_diff x).hasFDerivAt

/-- The real representative of the Legendre–Fenchel conjugate is strictly convex on
`range (gradient f)`. -/
theorem _root_.StrictConvexOn.strictConvexOn_fenchelConjugate_toReal
    (hf : StrictConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f) :
    StrictConvexOn ℝ (range (gradient f))
      (fun y ↦ (fenchelConjugate (innerₗ V) (fun z ↦ (f z : EReal)) y).toReal) := by
  let fE : V → EReal := fun z ↦ (f z : EReal)
  let fStar : V → EReal := fenchelConjugate (innerₗ V) fE
  let g : V → ℝ := fun y ↦ (fStar y).toReal
  have hbot : ∀ y, fStar y ≠ ⊥ := fun y ↦
    fenchelConjugate_ne_bot (innerₗ V) (x := 0) (EReal.coe_ne_top (f 0)) y
  have hne_top : ∀ y ∈ range (gradient f), fStar y ≠ ⊤ := fun y hy ↦
    interior_subset ((hf.range_gradient_eq_interior_effectiveDomain hf_diff) ▸ hy)
  have hconv : ConvexOn ℝ (range (gradient f)) g :=
    (convexOn_toReal (convex_epigraph_fenchelConjugate (innerₗ V) fE) hbot).subset
      hne_top (hf.convex_range_gradient hf_diff)
  refine ⟨hf.convex_range_gradient hf_diff, fun y₁ hy₁ y₂ hy₂ hne a b ha hb hab ↦ ?_⟩
  have hle : g (a • y₁ + b • y₂) ≤ a * g y₁ + b * g y₂ := by
    simpa only [smul_eq_mul] using hconv.2 hy₁ hy₂ ha.le hb.le hab
  refine lt_of_le_of_ne hle fun heq ↦ hne ?_
  set y := a • y₁ + b • y₂
  have heq' : g y = a * g y₁ + b * g y₂ := by simpa only [smul_eq_mul] using heq
  obtain ⟨x, hx⟩ := hf.convex_range_gradient hf_diff hy₁ hy₂ ha.le hb.le hab
  have hx_sub : x ∈ subdifferential (innerₗ V) fStar y := by
    simpa only [flip_innerₗ] using mem_subdifferential_fenchelConjugate_of_mem_subdifferential
      (innerₗ V) ((hf.mem_subdifferential_iff_eq_gradient (hf_diff x)).2 hx.symm)
  have h1 : g y + ⟪y₁ - y, x⟫_ℝ ≤ g y₁ := by
    simpa only [innerₗ_apply_apply] using
      toReal_add_le_toReal_of_mem_subdifferential (innerₗ V) hx_sub (hne_top y₁ hy₁)
  have h2 : g y + ⟪y₂ - y, x⟫_ℝ ≤ g y₂ := by
    simpa only [innerₗ_apply_apply] using
      toReal_add_le_toReal_of_mem_subdifferential (innerₗ V) hx_sub (hne_top y₂ hy₂)
  have hlin : a * ⟪y₁ - y, x⟫_ℝ + b * ⟪y₂ - y, x⟫_ℝ = 0 := by
    have hcomb : a • (y₁ - y) + b • (y₂ - y) = 0 := by
      calc a • (y₁ - y) + b • (y₂ - y)
          = a • y₁ + b • y₂ - (a + b) • y := by rw [smul_sub, smul_sub, add_smul]; abel
        _ = 0 := by rw [hab, one_smul, sub_self]
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, hcomb, inner_zero_left]
  have hgy_split : a * g y + b * g y = g y := by rw [← add_mul, hab, one_mul]
  have h1_eq : g y + ⟪y₁ - y, x⟫_ℝ = g y₁ := le_antisymm h1 (le_of_not_gt fun hlt ↦ by
    have := mul_lt_mul_of_pos_left hlt ha; have := mul_le_mul_of_nonneg_left h2 hb.le; linarith)
  have h2_eq : g y + ⟪y₂ - y, x⟫_ℝ = g y₂ := le_antisymm h2 (le_of_not_gt fun hlt ↦ by
    have := mul_le_mul_of_nonneg_left h1 ha.le; have := mul_lt_mul_of_pos_left hlt hb; linarith)
  have hgy : g y = ⟪x, y⟫_ℝ - f x := by
    dsimp only [g, fStar, fE]
    rw [(hf.fenchelConjugate_eq_iff_gradient_eq (hf_diff x)).2 hx, EReal.toReal_coe]
  have hgrad_of : ∀ {z : V}, z ∈ range (gradient f) → g y + ⟪z - y, x⟫_ℝ = g z →
      gradient f x = z := fun {z} hz hzeq ↦ by
    have hgz : g z = ⟪x, z⟫_ℝ - f x := by
      rw [← hzeq, hgy, inner_sub_left, real_inner_comm z x, real_inner_comm y x]; ring
    exact (hf.fenchelConjugate_eq_iff_gradient_eq (hf_diff x)).1
      (by rw [← hgz, EReal.coe_toReal (hne_top z hz) (hbot z)])
  exact (hgrad_of hy₁ h1_eq).symm.trans (hgrad_of hy₂ h2_eq)

/-- The canonical homeomorphism `V ≃ₜ range (gradient f)` induced by the gradient of a globally
differentiable strictly convex function on a finite-dimensional real inner product space, with
explicit inverse given by the gradient of the real representative of `f⋆`. -/
def _root_.StrictConvexOn.gradientHomeomorph (hf : StrictConvexOn ℝ univ f)
    (hf_diff : Differentiable ℝ f) : V ≃ₜ range (gradient f) where
  toFun x := ⟨gradient f x, ⟨x, rfl⟩⟩
  invFun y :=
    gradient (fun z ↦ (fenchelConjugate (innerₗ V) (fun w ↦ (f w : EReal)) z).toReal) y.val
  left_inv x := hf.gradient_fenchelConjugate_gradient hf_diff x
  right_inv y := Subtype.ext (hf.gradient_gradient_fenchelConjugate hf_diff y.property)
  continuous_toFun := (hf.continuous_gradient hf_diff).subtype_mk _
  continuous_invFun :=
    (continuousOn_gradient_fenchelConjugate_toReal hf hf_diff).comp_continuous
      continuous_subtypeVal fun y ↦ y.property

/-- The forward coercion of `StrictConvexOn.gradientHomeomorph` is `gradient f`. -/
@[simp]
theorem _root_.StrictConvexOn.gradientHomeomorph_apply_coe (hf : StrictConvexOn ℝ univ f)
    (hf_diff : Differentiable ℝ f) (x : V) :
    ((hf.gradientHomeomorph hf_diff x : range (gradient f)) : V) = gradient f x := by
  rfl

/-- The inverse of `StrictConvexOn.gradientHomeomorph` is `gradient (f⋆ ·).toReal`. -/
@[simp]
theorem _root_.StrictConvexOn.gradientHomeomorph_symm_apply (hf : StrictConvexOn ℝ univ f)
    (hf_diff : Differentiable ℝ f) (y : range (gradient f)) :
    (hf.gradientHomeomorph hf_diff).symm y =
      gradient (fun z ↦ (fenchelConjugate (innerₗ V) (fun w ↦ (f w : EReal)) z).toReal) y.val := by
  rfl

end FiniteDimensional

/-! ### Parametric exponential / Laplace potential -/

section LaplaceBasic

/-- The parametric Laplace (exponential) potential `x ↦ ∫ v in M, exp ⟪x, L v⟫_ℝ ∂μ`. -/
def laplacePotential {X V : Type*} [MeasurableSpace X] [Inner ℝ V]
    (μ : Measure X) (M : Set X) (L : X → V) (x : V) : ℝ :=
  ∫ v in M, Real.exp ⟪x, L v⟫_ℝ ∂μ

variable {X V : Type*} [MeasurableSpace X] [Inner ℝ V]

/-- Definitional equality for `laplacePotential`. -/
theorem laplacePotential_def (μ : Measure X) (M : Set X) (L : X → V) :
    laplacePotential μ M L = fun x ↦ ∫ v in M, Real.exp ⟪x, L v⟫_ℝ ∂μ := by
  rfl

/-- Pointwise evaluation of `laplacePotential`. -/
@[simp]
theorem laplacePotential_apply (μ : Measure X) (M : Set X) (L : X → V) (x : V) :
    laplacePotential μ M L x = ∫ v in M, Real.exp ⟪x, L v⟫_ℝ ∂μ := by
  rfl

/-- The Laplace potential over the empty set vanishes identically. -/
theorem laplacePotential_empty (μ : Measure X) (L : X → V) (x : V) :
    laplacePotential μ ∅ L x = 0 := by
  simp [laplacePotential_apply]

/-- The Laplace potential with respect to the zero measure vanishes identically. -/
theorem laplacePotential_zero_measure (M : Set X) (L : X → V) (x : V) :
    laplacePotential (0 : Measure X) M L x = 0 := by
  simp [laplacePotential_apply]

/-- The Laplace potential is everywhere nonnegative. -/
theorem laplacePotential_nonneg (μ : Measure X) (M : Set X) (L : X → V) (x : V) :
    0 ≤ laplacePotential μ M L x :=
  integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- The Laplace potential is strictly positive wherever the integrand is integrable on `M`
and `0 < μ M`. -/
theorem laplacePotential_pos {μ : Measure X} {M : Set X} {L : X → V} {x : V}
    (hInt : IntegrableOn (fun v ↦ Real.exp ⟪x, L v⟫_ℝ) M μ) (hμ : 0 < μ M) :
    0 < laplacePotential μ M L x := by
  rw [laplacePotential_apply, integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hInt]
  have hsupp : Function.support (fun v ↦ Real.exp ⟪x, L v⟫_ℝ) = univ :=
    Set.eq_univ_of_forall fun _ ↦ (Real.exp_pos _).ne'
  rw [hsupp, Measure.restrict_apply_univ]
  exact hμ

end LaplaceBasic

section LaplaceZero

variable {X V : Type*} [MeasurableSpace X] [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- At the origin, the Laplace potential evaluates to `μ.real M`. -/
theorem laplacePotential_zero (μ : Measure X) (M : Set X) (L : X → V) :
    laplacePotential μ M L 0 = μ.real M := by
  simp [laplacePotential_apply]

end LaplaceZero

private lemma measure_ne_top_of_restrict {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {M : Set X} [IsFiniteMeasure (μ.restrict M)] : μ M ≠ ⊤ := by
  rw [← Measure.restrict_apply_univ]
  exact measure_ne_top (μ.restrict M) univ

section LaplaceCompact

variable {X V : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- For a compact measurable set `M` of finite measure and `L` continuous on `M`, the
exponential kernel `v ↦ exp ⟪x, L v⟫_ℝ` is integrable on `M`. -/
theorem integrableOn_exp_inner (μ : Measure X) {M : Set X} {L : X → V}
    (hM : IsCompact M) (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    (hL : ContinuousOn L M) (x : V) :
    IntegrableOn (fun v ↦ Real.exp ⟪x, L v⟫_ℝ) M μ := by
  have hcont : ContinuousOn (fun v ↦ Real.exp ⟪x, L v⟫_ℝ) M :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.inner hL)
  exact hcont.integrableOn_of_subset_isCompact hM hM_meas Subset.rfl measure_ne_top_of_restrict

/-- Auxiliary Fréchet derivative of `x ↦ Real.exp ⟪x, w⟫_ℝ`. -/
private lemma hasFDerivAt_exp_inner (w x : V) :
    HasFDerivAt (fun z ↦ Real.exp ⟪z, w⟫_ℝ) (Real.exp ⟪x, w⟫_ℝ • innerSL ℝ w) x := by
  have hlin : HasFDerivAt (fun z ↦ ⟪z, w⟫_ℝ) (innerSL ℝ w) x := by
    have heq : (fun z ↦ ⟪z, w⟫_ℝ) = ⇑(innerSL ℝ w) := by
      ext z; rw [innerSL_apply_apply, real_inner_comm]
    exact heq ▸ (innerSL ℝ w).hasFDerivAt
  exact (Real.hasDerivAt_exp ⟪x, w⟫_ℝ).comp_hasFDerivAt x hlin

/-- The Fréchet derivative of the parametric Laplace potential over a compact measurable set
of finite measure is obtained by differentiating under the integral sign. -/
theorem hasFDerivAt_laplacePotential {μ : Measure X} {M : Set X} {L : X → V}
    (hM : IsCompact M) (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    (hL : ContinuousOn L M) (x : V) :
    HasFDerivAt (laplacePotential μ M L)
      (∫ v in M, Real.exp ⟪x, L v⟫_ℝ • innerSL ℝ (L v) ∂μ) x := by
  have hF₁ : ContinuousOn (fun p : V × X ↦ Real.exp ⟪p.1, L p.2⟫_ℝ) (univ ×ˢ M) :=
    Real.continuous_exp.comp_continuousOn
      ((continuous_fst.continuousOn).inner (hL.comp continuousOn_snd fun _ hp ↦ hp.2))
  have hF₂ : ∀ v ∈ M, DifferentiableOn ℝ (fun z ↦ Real.exp ⟪z, L v⟫_ℝ) univ := fun v _ z _ ↦
    (hasFDerivAt_exp_inner (L v) z).differentiableAt.differentiableWithinAt
  have hfd_eq : ∀ (z : V) (v : X),
      fderiv ℝ (fun y ↦ Real.exp ⟪y, L v⟫_ℝ) z = Real.exp ⟪z, L v⟫_ℝ • innerSL ℝ (L v) :=
    fun z v ↦ (hasFDerivAt_exp_inner (L v) z).fderiv
  have hF₃ : ContinuousOn (fun p : V × X ↦ fderiv ℝ (fun y ↦ Real.exp ⟪y, L p.2⟫_ℝ) p.1)
      (univ ×ˢ M) :=
    (hF₁.smul ((innerSL ℝ).continuous.comp_continuousOn
      (hL.comp continuousOn_snd fun _ hp ↦ hp.2))).congr fun p _ ↦ hfd_eq p.1 p.2
  have hres := hasFDerivAt_integral_of_continuousOn_fderiv (μ := μ)
    (F := fun z v ↦ Real.exp ⟪z, L v⟫_ℝ) (x₀ := x) (u := univ) Filter.univ_mem hM hM_meas
    measure_ne_top_of_restrict Subset.rfl hF₁ hF₂ hF₃
  simpa only [laplacePotential_def, hfd_eq] using hres

/-- The parametric Laplace potential over a compact measurable set of finite measure is
differentiable everywhere. -/
theorem differentiable_laplacePotential {μ : Measure X} {M : Set X} {L : X → V}
    (hM : IsCompact M) (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    (hL : ContinuousOn L M) : Differentiable ℝ (laplacePotential μ M L) := fun x ↦
  (hasFDerivAt_laplacePotential hM hM_meas hL x).differentiableAt

/-- Explicit `i`-th multilinear term `v₁, ..., vᵢ ↦ exp ⟪x, w⟫_ℝ * ∏ j, ⟪vⱼ, w⟫_ℝ` in the
formal Taylor series of `x ↦ exp ⟪x, w⟫_ℝ`. -/
private def expInnerTaylor (w x : V) : FormalMultilinearSeries ℝ V ℝ :=
  fun i ↦ Real.exp ⟪x, w⟫_ℝ •
    (ContinuousMultilinearMap.mkPiRing ℝ (Fin i) (1 : ℝ)).compContinuousLinearMap
      (fun _ ↦ innerSL ℝ w)

/-- Formal Taylor series of `x ↦ exp ⟪x, w⟫_ℝ` of arbitrary order on any set `s`. -/
private lemma hasFTaylorSeriesUpToOn_exp_inner (w : V) (s : Set V) :
    HasFTaylorSeriesUpToOn (⊤ : ℕ∞) (fun x ↦ Real.exp ⟪x, w⟫_ℝ) (expInnerTaylor w) s := by
  constructor
  · intro x _
    simp [expInnerTaylor]
  · intro i _ x _
    let Mᵢ : ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ V) ℝ :=
      (ContinuousMultilinearMap.mkPiRing ℝ (Fin i) (1 : ℝ)).compContinuousLinearMap
        (fun _ ↦ innerSL ℝ w)
    have hcurry : (expInnerTaylor w x i.succ).curryLeft =
        (Real.exp ⟪x, w⟫_ℝ • innerSL ℝ w).smulRight Mᵢ := by
      ext v m
      simp only [ContinuousMultilinearMap.curryLeft_apply, expInnerTaylor, smul_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply,
        ContinuousMultilinearMap.mkPiRing_apply, ContinuousLinearMap.smulRight_apply,
        smul_eq_mul, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Mᵢ]
      ring
    rw [hcurry]
    exact ((hasFDerivAt_exp_inner w x).smul_const Mᵢ).hasFDerivWithinAt
  · intro i _
    exact (Real.continuous_exp.comp (continuous_id.inner continuous_const)).continuousOn.smul
      continuousOn_const

/-- The parametric Laplace potential over a compact measurable set of finite measure is
infinitely continuously differentiable (`C^∞`). -/
theorem contDiff_laplacePotential {μ : Measure X} {M : Set X} {L : X → V}
    (hM : IsCompact M) (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    (hL : ContinuousOn L M) : ContDiff ℝ (⊤ : ℕ∞) (laplacePotential μ M L) := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  obtain ⟨R, hR⟩ := hM.exists_bound_of_continuousOn hL
  let R' : ℝ := max R 0
  have hR' : ∀ v ∈ M, ‖L v‖ ≤ R' := fun v hv ↦ (hR v hv).trans (le_max_left R 0)
  let B : ℕ → X → ℝ := fun i _ ↦ Real.exp ((‖x₀‖ + 1) * R') * R' ^ i
  have htaylor : HasFTaylorSeriesUpToOn (⊤ : ℕ∞)
      (fun x ↦ ∫ v in M, Real.exp ⟪x, L v⟫_ℝ ∂μ)
      (fun x i ↦ ∫ v in M, expInnerTaylor (L v) x i ∂μ) (ball x₀ 1) := by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound (μ := μ.restrict M)
      (F := fun x v ↦ Real.exp ⟪x, L v⟫_ℝ) (p := fun x v ↦ expInnerTaylor (L v) x)
      (bound := B) isOpen_ball ?_ ?_ ?_ ?_
    · intro x _ i _
      let Φ := ContinuousMultilinearMap.compContinuousLinearMapLRight (E := fun _ : Fin i ↦ V)
        (ContinuousMultilinearMap.mkPiRing ℝ (Fin i) (1 : ℝ))
      have hcont : ContinuousOn (fun v ↦ expInnerTaylor (L v) x i) M :=
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.inner hL)).smul
          (Φ.coe_continuous.comp_continuousOn
            (continuousOn_pi.2 fun _ ↦ (innerSL ℝ).continuous.comp_continuousOn hL))
      exact hcont.aestronglyMeasurable_of_subset_isCompact hM hM_meas Subset.rfl
    · refine ae_restrict_of_forall_mem hM_meas fun v hv x hx i _ ↦ ?_
      have hx_norm : ‖x‖ ≤ ‖x₀‖ + 1 := by
        have hdist : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
        have htri := norm_add_le (x - x₀) x₀
        rw [sub_add_cancel] at htri
        linarith
      have hinner_le : ⟪x, L v⟫_ℝ ≤ (‖x₀‖ + 1) * R' :=
        (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul hx_norm (hR' v hv) (norm_nonneg _) (by positivity)))
      have hml_le : ‖(ContinuousMultilinearMap.mkPiRing ℝ (Fin i) (1 : ℝ)).compContinuousLinearMap
          (fun _ ↦ innerSL ℝ (L v))‖ ≤ R' ^ i :=
        (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
          (by simpa [ContinuousMultilinearMap.norm_mkPiRing, innerSL_apply_norm] using
            pow_le_pow_left₀ (norm_nonneg _) (hR' v hv) i)
      dsimp only [expInnerTaylor, B]
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul (Real.exp_le_exp.2 hinner_le) hml_le (norm_nonneg _) (Real.exp_pos _).le
    · intro i _
      exact integrableOn_const measure_ne_top_of_restrict
    · exact Eventually.of_forall fun v ↦ hasFTaylorSeriesUpToOn_exp_inner (L v) (ball x₀ 1)
  exact (show ContDiffOn ℝ (⊤ : ℕ∞) (laplacePotential μ M L) (ball x₀ 1) from
    (laplacePotential_def μ M L).symm ▸ htaylor.contDiffOn).contDiffAt
    (Metric.ball_mem_nhds x₀ zero_lt_one)

/-- The parametric Laplace potential over a compact measurable set of finite measure is
convex on the whole space. -/
theorem convexOn_laplacePotential {μ : Measure X} {M : Set X} {L : X → V}
    (hM : IsCompact M) (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    (hL : ContinuousOn L M) : ConvexOn ℝ univ (laplacePotential μ M L) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hInt_x := integrableOn_exp_inner μ hM hM_meas hL x
  have hInt_y := integrableOn_exp_inner μ hM hM_meas hL y
  have hInt_c := integrableOn_exp_inner μ hM hM_meas hL (a • x + b • y)
  have hpt : ∀ v : X, Real.exp ⟪a • x + b • y, L v⟫_ℝ ≤
      a * Real.exp ⟪x, L v⟫_ℝ + b * Real.exp ⟪y, L v⟫_ℝ := fun v ↦ by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    simpa only [smul_eq_mul] using convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab
  simp only [laplacePotential_apply, smul_eq_mul]
  calc ∫ v in M, Real.exp ⟪a • x + b • y, L v⟫_ℝ ∂μ
      ≤ ∫ v in M, (a * Real.exp ⟪x, L v⟫_ℝ + b * Real.exp ⟪y, L v⟫_ℝ) ∂μ :=
        integral_mono hInt_c ((hInt_x.const_mul a).add (hInt_y.const_mul b)) hpt
    _ = a * ∫ v in M, Real.exp ⟪x, L v⟫_ℝ ∂μ + b * ∫ v in M, Real.exp ⟪y, L v⟫_ℝ ∂μ := by
        rw [integral_add (hInt_x.const_mul a) (hInt_y.const_mul b),
          integral_const_mul, integral_const_mul]

/-- If `μ` charges every nonempty relatively open subset of the compact measurable set `M`
and `L '' M` spans `V`, then the Laplace potential is strictly convex on `Set.univ`. -/
theorem strictConvexOn_laplacePotential {μ : Measure X} {M : Set X} {L : X → V}
    (hM : IsCompact M) (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    (hL : ContinuousOn L M)
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    (hspan : Submodule.span ℝ (L '' M) = ⊤) :
    StrictConvexOn ℝ univ (laplacePotential μ M L) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hInt_x := integrableOn_exp_inner μ hM hM_meas hL x
  have hInt_y := integrableOn_exp_inner μ hM hM_meas hL y
  have hInt_c := integrableOn_exp_inner μ hM hM_meas hL (a • x + b • y)
  have hInt_ab : IntegrableOn
      (fun v ↦ a * Real.exp ⟪x, L v⟫_ℝ + b * Real.exp ⟪y, L v⟫_ℝ) M μ :=
    (hInt_x.const_mul a).add (hInt_y.const_mul b)
  let g : X → ℝ := fun v ↦
    a * Real.exp ⟪x, L v⟫_ℝ + b * Real.exp ⟪y, L v⟫_ℝ - Real.exp ⟪a • x + b • y, L v⟫_ℝ
  have hg_nonneg : ∀ v, 0 ≤ g v := fun v ↦ by
    dsimp only [g]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hle := convexOn_exp.2 (mem_univ ⟪x, L v⟫_ℝ) (mem_univ ⟪y, L v⟫_ℝ) ha.le hb.le hab
    simp only [smul_eq_mul] at hle
    linarith
  have hdiff : ∃ v₀ ∈ M, ⟪x, L v₀⟫_ℝ ≠ ⟪y, L v₀⟫_ℝ := by
    by_contra h
    push Not at h
    have hker : L '' M ⊆ LinearMap.ker (innerₗ V (x - y)) := by
      rintro _ ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, innerₗ_apply_apply, inner_sub_left, sub_eq_zero]
      exact h v hv
    have htop : Submodule.span ℝ (L '' M) ≤ LinearMap.ker (innerₗ V (x - y)) :=
      Submodule.span_le.2 hker
    rw [hspan] at htop
    have hzero : ⟪x - y, x - y⟫_ℝ = 0 := by
      have := htop (Submodule.mem_top : x - y ∈ (⊤ : Submodule ℝ V))
      rwa [LinearMap.mem_ker, innerₗ_apply_apply] at this
    exact hxy (sub_eq_zero.1 (inner_self_eq_zero.1 hzero))
  obtain ⟨v₀, hv₀M, hv₀_ne⟩ := hdiff
  have hg_pos : 0 < g v₀ := by
    dsimp only [g]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hlt := strictConvexOn_exp.2 (mem_univ ⟪x, L v₀⟫_ℝ) (mem_univ ⟪y, L v₀⟫_ℝ)
      hv₀_ne ha hb hab
    simp only [smul_eq_mul] at hlt
    linarith
  have hg_cont : ContinuousOn g M :=
    ((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.inner hL))).add
      (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.inner hL)))).sub
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.inner hL))
  obtain ⟨U, hU_open, hv₀U, hU_sub⟩ :=
    mem_nhdsWithin.1 ((hg_cont v₀ hv₀M).preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds hg_pos))
  have hsupp_pos : 0 < (μ.restrict M) (Function.support g) := by
    calc (0 : ENNReal) < μ (U ∩ M) := hpos U hU_open ⟨v₀, hv₀U, hv₀M⟩
      _ = (μ.restrict M) (U ∩ M) := by
          rw [Measure.restrict_apply (hU_open.measurableSet.inter hM_meas), inter_assoc, inter_self]
      _ ≤ (μ.restrict M) (Function.support g) := measure_mono fun v hv ↦ ne_of_gt (hU_sub hv)
  have hint_pos : 0 < ∫ v in M, g v ∂μ :=
    (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hg_nonneg)
      (hInt_ab.sub hInt_c)).2 hsupp_pos
  have hint_eq : ∫ v in M, g v ∂μ =
      a * laplacePotential μ M L x + b * laplacePotential μ M L y -
        laplacePotential μ M L (a • x + b • y) := by
    dsimp only [g]
    rw [integral_sub hInt_ab hInt_c, integral_add (hInt_x.const_mul a) (hInt_y.const_mul b),
      integral_const_mul, integral_const_mul]
    simp only [laplacePotential_apply]
  simp only [smul_eq_mul]
  linarith

end LaplaceCompact

section LaplaceGradient

variable {X V : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The gradient of the parametric Laplace potential over a compact measurable set of finite
measure is `∫ v in M, exp ⟪x, L v⟫_ℝ • L v ∂μ`. -/
theorem hasGradientAt_laplacePotential {μ : Measure X} {M : Set X} {L : X → V}
    (hM : IsCompact M) (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    (hL : ContinuousOn L M) (x : V) :
    HasGradientAt (laplacePotential μ M L) (∫ v in M, Real.exp ⟪x, L v⟫_ℝ • L v ∂μ) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomm := (toDual ℝ V).toLinearIsometry.integral_comp_comm (μ := μ.restrict M)
    (fun v ↦ Real.exp ⟪x, L v⟫_ℝ • L v)
  have hmap : ∀ v, (toDual ℝ V) (Real.exp ⟪x, L v⟫_ℝ • L v) =
      Real.exp ⟪x, L v⟫_ℝ • innerSL ℝ (L v) := fun v ↦ by rw [map_smul]; rfl
  simp only [LinearIsometryEquiv.coe_toLinearIsometry, hmap] at hcomm
  rw [← hcomm]
  exact hasFDerivAt_laplacePotential hM hM_meas hL x

/-- Formula for `gradient (laplacePotential μ M L) x` over a compact measurable set of finite
measure. -/
theorem gradient_laplacePotential {μ : Measure X} {M : Set X} {L : X → V}
    (hM : IsCompact M) (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    (hL : ContinuousOn L M) (x : V) :
    gradient (laplacePotential μ M L) x = ∫ v in M, Real.exp ⟪x, L v⟫_ℝ • L v ∂μ :=
  (hasGradientAt_laplacePotential hM hM_meas hL x).gradient

end LaplaceGradient

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete witness for Legendre duality: the gradient range of `Real.exp` on `ℝ` is `(0, ∞)`. -/
theorem strictConvexOn_exp_range_gradient :
    range (gradient Real.exp) = Ioi (0 : ℝ) := by
  have hgrad : gradient Real.exp = Real.exp := by
    ext x; rw [gradient_eq_deriv', Real.deriv_exp]
  rw [hgrad, Real.range_exp]

/-- Concrete witness for the Legendre–Fenchel conjugate of `Real.exp`: for every `y > 0`,
`(exp⋆ y).toReal = y * log y - y`. -/
theorem fenchelConjugate_exp_toReal_apply {y : ℝ} (hy : 0 < y) :
    (fenchelConjugate (innerₗ ℝ) (fun z : ℝ ↦ (Real.exp z : EReal)) y).toReal =
      y * Real.log y - y := by
  have hgrad : gradient Real.exp (Real.log y) = y := by
    rw [gradient_eq_deriv', Real.deriv_exp, Real.exp_log hy]
  have heq := (strictConvexOn_exp.fenchelConjugate_eq_iff_gradient_eq
    (Real.differentiable_exp (Real.log y))).2 hgrad
  rw [heq, EReal.toReal_coe, Real.exp_log hy, RCLike.inner_apply, conj_trivial]

/-- Concrete witness for `StrictConvexOn.gradientHomeomorph`: `Real.exp` satisfies the hypotheses
and the inverse of its gradient homeomorphism evaluates to `Real.log`. -/
theorem exists_gradientHomeomorph_exp :
    ∃ (hf : StrictConvexOn ℝ univ Real.exp) (hd : Differentiable ℝ Real.exp),
      ∀ y (hy : y ∈ range (gradient Real.exp)),
        (hf.gradientHomeomorph hd).symm ⟨y, hy⟩ = Real.log y := by
  refine ⟨strictConvexOn_exp, Real.differentiable_exp, fun y hy ↦ ?_⟩
  have hy_pos : 0 < y := by simpa [strictConvexOn_exp_range_gradient] using hy
  have hgrad : gradient Real.exp (Real.log y) = y := by
    rw [gradient_eq_deriv', Real.deriv_exp, Real.exp_log hy_pos]
  simpa only [StrictConvexOn.gradientHomeomorph_symm_apply, hgrad] using
    strictConvexOn_exp.gradient_fenchelConjugate_gradient Real.differentiable_exp (Real.log y)

/-- Concrete witness: the Laplace potential of Lebesgue measure on `[-1, 1]` with `L = id`
is strictly convex on `ℝ`. -/
theorem strictConvexOn_laplacePotential_Icc :
    StrictConvexOn ℝ univ (laplacePotential (volume : Measure ℝ) (Icc (-1 : ℝ) 1) id) := by
  have hpos : ∀ U : Set ℝ, IsOpen U → (U ∩ Icc (-1 : ℝ) 1).Nonempty →
      0 < (volume : Measure ℝ) (U ∩ Icc (-1 : ℝ) 1) := by
    rintro U hU ⟨x, hxU, hx1, hx2⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hxU
    let δ := min ε 1
    have hδ : 0 < δ := lt_min hε zero_lt_one
    by_cases hx0 : x ≤ 0
    · have hsub : Ioo x (x + δ) ⊆ U ∩ Icc (-1 : ℝ) 1 := fun t ht ↦
        ⟨hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith [ht.1])]
          linarith [ht.2, min_le_left ε 1]),
          by linarith [ht.1], by linarith [ht.2, min_le_right ε 1]⟩
      exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; simp [hδ]) (measure_mono hsub)
    · have hsub : Ioo (x - δ) x ⊆ U ∩ Icc (-1 : ℝ) 1 := fun t ht ↦
        ⟨hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith [ht.2])]
          linarith [ht.1, min_le_left ε 1]),
          by linarith [ht.1, min_le_right ε 1], by linarith [ht.2]⟩
      exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; simp [hδ]) (measure_mono hsub)
  have hspan : Submodule.span ℝ (id '' Icc (-1 : ℝ) 1) = ⊤ := by
    rw [Set.image_id, eq_top_iff]
    intro r _
    simpa only [smul_eq_mul, mul_one] using
      Submodule.smul_mem _ r (Submodule.subset_span (show (1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num))
  exact strictConvexOn_laplacePotential isCompact_Icc measurableSet_Icc continuousOn_id hpos hspan

/-- Concrete witness: the Laplace potential of Lebesgue measure on `[-1, 1]` with `L = id`
is infinitely smooth (`C^∞`). -/
theorem contDiff_laplacePotential_Icc :
    ContDiff ℝ (⊤ : ℕ∞) (laplacePotential (volume : Measure ℝ) (Icc (-1 : ℝ) 1) id) :=
  contDiff_laplacePotential isCompact_Icc measurableSet_Icc continuousOn_id

/-- Concrete value witness: the Laplace potential of Lebesgue measure on `[-1, 1]` at `0` is `2`. -/
theorem laplacePotential_Icc_zero :
    laplacePotential (volume : Measure ℝ) (Icc (-1 : ℝ) 1) id 0 = 2 := by
  rw [laplacePotential_zero, Measure.real, Real.volume_Icc]
  norm_num

/-- Sharpness witness: dropping the spanning condition `Submodule.span ℝ (L '' M) = ⊤` destroys
strict convexity of `laplacePotential` (the zero map produces a constant potential). -/
theorem not_strictConvexOn_laplacePotential_zero_map :
    ¬ StrictConvexOn ℝ univ
      (laplacePotential (volume : Measure ℝ) (Icc (-1 : ℝ) 1) (fun _ : ℝ ↦ (0 : ℝ))) := by
  intro hsc
  have hconst : ∀ x : ℝ,
      laplacePotential (volume : Measure ℝ) (Icc (-1 : ℝ) 1) (fun _ : ℝ ↦ (0 : ℝ)) x = 2 := by
    intro x
    simp only [laplacePotential_apply, inner_zero_right, Real.exp_zero, setIntegral_const,
      smul_eq_mul, mul_one, Measure.real, Real.volume_Icc]
    norm_num
  have hlt := hsc.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) zero_ne_one
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [hconst, smul_eq_mul] at hlt
  linarith

end Witnesses

end TauCeti

end

end
