module

public import TauCeti.Analysis.Convex.MongeAmpere.Viscosity

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Fully Nonlinear Monge–Ampère Viscosity Calculus, Symmetries, and Paraboloid Models

This module develops Perron supremum and infimum envelope closure, the complete symmetry group of
viscosity subsolutions, supersolutions, and solutions, and explicit quadratic paraboloid and radial
Dirichlet bowl models and uniqueness theorems for the Monge–Ampère equation $\det D^2 u = f$,
extending `TauCeti.IsMongeAmpereViscositySubsolution`,
`TauCeti.IsMongeAmpereViscositySupersolution`, `TauCeti.IsMongeAmpereViscositySolution`, and
`TauCeti.mongeAmpereMeasure`.

## Main declarations

* `TauCeti.IsMongeAmpereViscositySubsolution.sup`,
  `TauCeti.IsMongeAmpereViscositySubsolution.sup_same`, and
  `TauCeti.IsMongeAmpereViscositySubsolution.finset_sup'`: Perron pointwise binary and finite
  nonempty supremum stability of Monge–Ampère viscosity subsolutions on complete real inner
  product spaces.
* `TauCeti.IsMongeAmpereViscositySupersolution.inf`,
  `TauCeti.IsMongeAmpereViscositySupersolution.inf_same`, and
  `TauCeti.IsMongeAmpereViscositySupersolution.finset_inf'`: Perron pointwise binary and finite
  nonempty infimum stability of Monge–Ampère viscosity supersolutions on complete real inner
  product spaces.
* `TauCeti.isMongeAmpereViscositySubsolution_add_clm_const_iff`,
  `TauCeti.isMongeAmpereViscositySupersolution_add_clm_const_iff`, and
  `TauCeti.isMongeAmpereViscositySolution_add_clm_const_iff`: two-way affine perturbation
  invariance $x \mapsto u(x) + \ell(x) + c$.
* `TauCeti.isMongeAmpereViscositySubsolution_comp_add_iff`,
  `TauCeti.isMongeAmpereViscositySupersolution_comp_add_iff`, and
  `TauCeti.isMongeAmpereViscositySolution_comp_add_iff`: two-way spatial translation invariance
  $x \mapsto u(x + a)$.
* `TauCeti.isMongeAmpereViscositySubsolution_const_mul_iff`,
  `TauCeti.isMongeAmpereViscositySupersolution_const_mul_iff`, and
  `TauCeti.isMongeAmpereViscositySolution_const_mul_iff`: two-way positive amplitude scaling
  homogeneity $x \mapsto \alpha u(x)$ with right-hand side $\alpha^n f$.
* `TauCeti.isMongeAmpereViscositySubsolution_comp_smul_iff`,
  `TauCeti.isMongeAmpereViscositySupersolution_comp_smul_iff`, and
  `TauCeti.isMongeAmpereViscositySolution_comp_smul_iff`: two-way nonzero spatial dilation
  homogeneity $x \mapsto u(r x)$ with right-hand side $r^{2 n} f(r x)$.
* `TauCeti.isMongeAmpereViscositySubsolution_comp_linearIsometryEquiv_iff`,
  `TauCeti.isMongeAmpereViscositySupersolution_comp_linearIsometryEquiv_iff`, and
  `TauCeti.isMongeAmpereViscositySolution_comp_linearIsometryEquiv_iff`: two-way linear isometry
  equivalence invariance $u \circ U$.
* `TauCeti.mongeAmpereParaboloid`: the quadratic potential
  $Q_{\alpha, x_0, \ell, c}(x) = \frac{\alpha}{2} \|x - x_0\|^2 + \ell(x) + c$, together with its
  smoothness, gradient, Hessian endomorphism, Hessian determinant, convexity, viscosity solution
  characterization, and Aleksandrov Monge–Ampère measure evaluation.
* `TauCeti.mongeAmpereBowl` and `TauCeti.eq_mongeAmpereBowl_of_mongeAmpereMeasure_eq`: the radial
  Dirichlet bowl $B_{\alpha, x_0, R}(x) = \frac{\alpha}{2}(\|x - x_0\|^2 - R^2)$ and Aleksandrov
  Dirichlet uniqueness on $\overline{B_R(x_0)}$.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Measure Set Filter Metric Module
open scoped Topology ENNReal Gradient

/-! ### Perron supremum and infimum stability of viscosity solutions -/

section PerronEnvelopes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Pointwise supremum stability for Monge–Ampère viscosity subsolutions: if `u₁` and `u₂` are
viscosity subsolutions on `Ω` with right-hand sides `f₁` and `f₂`, then `x ↦ max (u₁ x) (u₂ x)` is
a viscosity subsolution on `Ω` with right-hand side `x ↦ min (f₁ x) (f₂ x)`. -/
theorem IsMongeAmpereViscositySubsolution.sup {Ω : Set E} {u₁ u₂ f₁ f₂ : E → ℝ}
    (h₁ : IsMongeAmpereViscositySubsolution Ω u₁ f₁)
    (h₂ : IsMongeAmpereViscositySubsolution Ω u₂ f₂) :
    IsMongeAmpereViscositySubsolution Ω (fun x ↦ max (u₁ x) (u₂ x))
      (fun x ↦ min (f₁ x) (f₂ x)) := by
  refine ⟨fun x₀ hx₀ φ hφ hφc hmax ↦ ?_⟩
  rcases max_choice (u₁ x₀) (u₂ x₀) with hmax₀ | hmax₀
  · have hmax₁ : IsLocalMax (fun x ↦ u₁ x - φ x) x₀ := by
      filter_upwards [hmax] with x (hx : max (u₁ x) (u₂ x) - φ x ≤ max (u₁ x₀) (u₂ x₀) - φ x₀)
      linarith [le_max_left (u₁ x) (u₂ x)]
    exact (min_le_left _ _).trans (h₁.le_det hx₀ hφ hφc hmax₁)
  · have hmax₂ : IsLocalMax (fun x ↦ u₂ x - φ x) x₀ := by
      filter_upwards [hmax] with x (hx : max (u₁ x) (u₂ x) - φ x ≤ max (u₁ x₀) (u₂ x₀) - φ x₀)
      linarith [le_max_right (u₁ x) (u₂ x)]
    exact (min_le_right _ _).trans (h₂.le_det hx₀ hφ hφc hmax₂)

/-- Pointwise binary supremum stability of viscosity subsolutions sharing the same right-hand side
`f` on `Ω`. -/
theorem IsMongeAmpereViscositySubsolution.sup_same {Ω : Set E} {u₁ u₂ f : E → ℝ}
    (h₁ : IsMongeAmpereViscositySubsolution Ω u₁ f)
    (h₂ : IsMongeAmpereViscositySubsolution Ω u₂ f) :
    IsMongeAmpereViscositySubsolution Ω (fun x ↦ max (u₁ x) (u₂ x)) f := by
  simpa using h₁.sup h₂

/-- Finite nonempty pointwise supremum stability (`Finset.sup'`) of Monge–Ampère viscosity
subsolutions sharing a common right-hand side `f` on `Ω`. -/
theorem IsMongeAmpereViscositySubsolution.finset_sup' {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {Ω : Set E} {u : ι → E → ℝ} {f : E → ℝ}
    (hu : ∀ i ∈ s, IsMongeAmpereViscositySubsolution Ω (u i) f) :
    IsMongeAmpereViscositySubsolution Ω (fun x ↦ s.sup' hs (fun i ↦ u i x)) f := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hu i (Finset.mem_singleton_self i)
  | cons i t hit hne ih =>
    have hi := hu i (Finset.mem_cons_self i t)
    have ht := ih fun j hj ↦ hu j (Finset.mem_cons_of_mem hj)
    have hfun : (fun x ↦ (Finset.cons i t hit).sup' (Finset.cons_nonempty hit) (fun j ↦ u j x)) =
        fun x ↦ max (u i x) (t.sup' hne (fun j ↦ u j x)) :=
      funext fun x ↦ Finset.sup'_cons hne (fun j ↦ u j x)
    exact hfun ▸ hi.sup_same ht

/-- Pointwise infimum stability for Monge–Ampère viscosity supersolutions: if `v₁` and `v₂` are
viscosity supersolutions on `Ω` with right-hand sides `g₁` and `g₂`, then `x ↦ min (v₁ x) (v₂ x)` is
a viscosity supersolution on `Ω` with right-hand side `x ↦ max (g₁ x) (g₂ x)`. -/
theorem IsMongeAmpereViscositySupersolution.inf {Ω : Set E} {v₁ v₂ g₁ g₂ : E → ℝ}
    (h₁ : IsMongeAmpereViscositySupersolution Ω v₁ g₁)
    (h₂ : IsMongeAmpereViscositySupersolution Ω v₂ g₂) :
    IsMongeAmpereViscositySupersolution Ω (fun x ↦ min (v₁ x) (v₂ x))
      (fun x ↦ max (g₁ x) (g₂ x)) := by
  refine ⟨fun x₀ hx₀ φ hφ hφc hmin ↦ ?_⟩
  rcases min_choice (v₁ x₀) (v₂ x₀) with hmin₀ | hmin₀
  · have hmin₁ : IsLocalMin (fun x ↦ v₁ x - φ x) x₀ := by
      filter_upwards [hmin] with x (hx : min (v₁ x₀) (v₂ x₀) - φ x₀ ≤ min (v₁ x) (v₂ x) - φ x)
      linarith [min_le_left (v₁ x) (v₂ x)]
    exact (h₁.det_le hx₀ hφ hφc hmin₁).trans (le_max_left _ _)
  · have hmin₂ : IsLocalMin (fun x ↦ v₂ x - φ x) x₀ := by
      filter_upwards [hmin] with x (hx : min (v₁ x₀) (v₂ x₀) - φ x₀ ≤ min (v₁ x) (v₂ x) - φ x)
      linarith [min_le_right (v₁ x) (v₂ x)]
    exact (h₂.det_le hx₀ hφ hφc hmin₂).trans (le_max_right _ _)

/-- Pointwise binary infimum stability of viscosity supersolutions sharing the same right-hand side
`g` on `Ω`. -/
theorem IsMongeAmpereViscositySupersolution.inf_same {Ω : Set E} {v₁ v₂ g : E → ℝ}
    (h₁ : IsMongeAmpereViscositySupersolution Ω v₁ g)
    (h₂ : IsMongeAmpereViscositySupersolution Ω v₂ g) :
    IsMongeAmpereViscositySupersolution Ω (fun x ↦ min (v₁ x) (v₂ x)) g := by
  simpa using h₁.inf h₂

/-- Finite nonempty pointwise infimum stability (`Finset.inf'`) of Monge–Ampère viscosity
supersolutions sharing a common right-hand side `g` on `Ω`. -/
theorem IsMongeAmpereViscositySupersolution.finset_inf' {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {Ω : Set E} {v : ι → E → ℝ} {g : E → ℝ}
    (hv : ∀ i ∈ s, IsMongeAmpereViscositySupersolution Ω (v i) g) :
    IsMongeAmpereViscositySupersolution Ω (fun x ↦ s.inf' hs (fun i ↦ v i x)) g := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hv i (Finset.mem_singleton_self i)
  | cons i t hit hne ih =>
    have hi := hv i (Finset.mem_cons_self i t)
    have ht := ih fun j hj ↦ hv j (Finset.mem_cons_of_mem hj)
    have hfun : (fun x ↦ (Finset.cons i t hit).inf' (Finset.cons_nonempty hit) (fun j ↦ v j x)) =
        fun x ↦ min (v i x) (t.inf' hne (fun j ↦ v j x)) :=
      funext fun x ↦ Finset.inf'_cons hne (fun j ↦ v j x)
    exact hfun ▸ hi.inf_same ht

end PerronEnvelopes

/-! ### Symmetry group of the Monge–Ampère viscosity equation -/

section Symmetries

section HilbertSymmetries

private lemma convexOn_add_clm_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {φ : E → ℝ} (hφ : ConvexOn ℝ s φ) (ℓ : E →L[ℝ] ℝ) (c : ℝ) :
    ConvexOn ℝ s (fun x ↦ φ x + ℓ x + c) :=
  ((hφ.add ((ℓ.toLinearMap.convexOn convex_univ).subset (subset_univ s) hφ.1)).add
    (convexOn_const c hφ.1))

private lemma pullback_test_comp_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →ᵃ[ℝ] E) {g : E → E} (hg : ContDiff ℝ 2 g) (hgA : ∀ x, g x = A x)
    {φ : E → ℝ} {x₀ : E} (hφ : ContDiffAt ℝ 2 φ (g x₀)) (hφc : ∃ s ∈ 𝓝 (g x₀), ConvexOn ℝ s φ) :
    ContDiffAt ℝ 2 (fun x ↦ φ (g x)) x₀ ∧
      ∃ t ∈ 𝓝 x₀, ConvexOn ℝ t (fun x ↦ φ (g x)) := by
  have hEq : g = A := funext hgA
  rcases hφc with ⟨s, hs, hφs⟩
  exact ⟨hφ.comp x₀ hg.contDiffAt, g ⁻¹' s, hg.continuous.continuousAt.preimage_mem_nhds hs,
    hEq ▸ hφs.comp_affineMap A⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma fderiv_gradient_add_clm_const {φ : E → ℝ} {x₀ : E} (hφ : ContDiffAt ℝ 2 φ x₀)
    (ℓ : E →L[ℝ] ℝ) (c : ℝ) :
    fderiv ℝ (∇ fun x ↦ φ x + ℓ x + c) x₀ = fderiv ℝ (∇ φ) x₀ := by
  have hev_diff : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ φ x :=
    (hφ.eventually (by simp)).mono fun _ hx ↦ hx.differentiableAt two_ne_zero
  have hev_grad : (∇ fun x ↦ φ x + ℓ x + c) =ᶠ[𝓝 x₀]
      fun x ↦ ∇ φ x + (InnerProductSpace.toDual ℝ E).symm ℓ := by
    filter_upwards [hev_diff] with x hx
    rw [show (fun y ↦ φ y + ℓ y + c) = (φ + ⇑ℓ) + fun _ ↦ c from rfl,
      gradient_add (hx.add ℓ.differentiableAt) (differentiableAt_const c),
      gradient_add hx ℓ.differentiableAt]
    simp [gradient, ℓ.fderiv]
  rw [hev_grad.fderiv_eq, fderiv_add_const]

private lemma isMongeAmpereViscositySubsolution_of_add_clm_const {Ω : Set E} {u f : E → ℝ}
    {ℓ : E →L[ℝ] ℝ} {c : ℝ}
    (h : IsMongeAmpereViscositySubsolution Ω (fun x ↦ u x + ℓ x + c) f) :
    IsMongeAmpereViscositySubsolution Ω u f := by
  refine ⟨fun x₀ hx₀ φ hφ ⟨s, hs, hφs⟩ hmax ↦ ?_⟩
  have hψ : ContDiffAt ℝ 2 (fun x ↦ φ x + ℓ x + c) x₀ :=
    (hφ.add ℓ.contDiff.contDiffAt).add contDiffAt_const
  have hmax' : IsLocalMax (fun x ↦ (u x + ℓ x + c) - (φ x + ℓ x + c)) x₀ :=
    hmax.congr (Eventually.of_forall fun _ ↦ by ring)
  have hdet := h.le_det hx₀ hψ ⟨s, hs, convexOn_add_clm_const hφs ℓ c⟩ hmax'
  rwa [fderiv_gradient_add_clm_const hφ ℓ c] at hdet

private lemma isMongeAmpereViscositySupersolution_of_add_clm_const {Ω : Set E} {u f : E → ℝ}
    {ℓ : E →L[ℝ] ℝ} {c : ℝ}
    (h : IsMongeAmpereViscositySupersolution Ω (fun x ↦ u x + ℓ x + c) f) :
    IsMongeAmpereViscositySupersolution Ω u f := by
  refine ⟨fun x₀ hx₀ φ hφ ⟨s, hs, hφs⟩ hmin ↦ ?_⟩
  have hψ : ContDiffAt ℝ 2 (fun x ↦ φ x + ℓ x + c) x₀ :=
    (hφ.add ℓ.contDiff.contDiffAt).add contDiffAt_const
  have hmin' : IsLocalMin (fun x ↦ (u x + ℓ x + c) - (φ x + ℓ x + c)) x₀ :=
    hmin.congr (Eventually.of_forall fun _ ↦ by ring)
  have hdet := h.det_le hx₀ hψ ⟨s, hs, convexOn_add_clm_const hφs ℓ c⟩ hmin'
  rwa [fderiv_gradient_add_clm_const hφ ℓ c] at hdet

/-- Affine perturbation invariance for Monge–Ampère viscosity subsolutions: adding `x ↦ ℓ x + c`
(`ℓ : E →L[ℝ] ℝ`, `c : ℝ`) preserves viscosity subsolutions as a two-way equivalence. -/
theorem isMongeAmpereViscositySubsolution_add_clm_const_iff {Ω : Set E} {u f : E → ℝ}
    (ℓ : E →L[ℝ] ℝ) (c : ℝ) :
    IsMongeAmpereViscositySubsolution Ω (fun x ↦ u x + ℓ x + c) f ↔
      IsMongeAmpereViscositySubsolution Ω u f := by
  refine ⟨isMongeAmpereViscositySubsolution_of_add_clm_const, fun h ↦ ?_⟩
  refine isMongeAmpereViscositySubsolution_of_add_clm_const (ℓ := -ℓ) (c := -c) ?_
  convert h using 2 with x
  simp only [_root_.neg_apply]
  ring

/-- Affine perturbation invariance for Monge–Ampère viscosity supersolutions: adding `x ↦ ℓ x + c`
(`ℓ : E →L[ℝ] ℝ`, `c : ℝ`) preserves viscosity supersolutions as a two-way equivalence. -/
theorem isMongeAmpereViscositySupersolution_add_clm_const_iff {Ω : Set E} {u f : E → ℝ}
    (ℓ : E →L[ℝ] ℝ) (c : ℝ) :
    IsMongeAmpereViscositySupersolution Ω (fun x ↦ u x + ℓ x + c) f ↔
      IsMongeAmpereViscositySupersolution Ω u f := by
  refine ⟨isMongeAmpereViscositySupersolution_of_add_clm_const, fun h ↦ ?_⟩
  refine isMongeAmpereViscositySupersolution_of_add_clm_const (ℓ := -ℓ) (c := -c) ?_
  convert h using 2 with x
  simp only [_root_.neg_apply]
  ring

/-- Affine perturbation invariance for Monge–Ampère viscosity solutions: adding `x ↦ ℓ x + c`
(`ℓ : E →L[ℝ] ℝ`, `c : ℝ`) preserves viscosity solutions as a two-way equivalence. -/
theorem isMongeAmpereViscositySolution_add_clm_const_iff {Ω : Set E} {u f : E → ℝ}
    (ℓ : E →L[ℝ] ℝ) (c : ℝ) :
    IsMongeAmpereViscositySolution Ω (fun x ↦ u x + ℓ x + c) f ↔
      IsMongeAmpereViscositySolution Ω u f :=
  ⟨fun h ↦
    ⟨(isMongeAmpereViscositySubsolution_add_clm_const_iff ℓ c).1
    h.toIsMongeAmpereViscositySubsolution,
    (isMongeAmpereViscositySupersolution_add_clm_const_iff ℓ c).1
      h.toIsMongeAmpereViscositySupersolution⟩,
   fun h ↦
     ⟨(isMongeAmpereViscositySubsolution_add_clm_const_iff ℓ c).2
     h.toIsMongeAmpereViscositySubsolution,
    (isMongeAmpereViscositySupersolution_add_clm_const_iff ℓ c).2
      h.toIsMongeAmpereViscositySupersolution⟩⟩

private lemma fderiv_gradient_comp_add (a : E) (φ : E → ℝ) (y₀ : E) :
    fderiv ℝ (∇ fun x ↦ φ (x + a)) (y₀ - a) = fderiv ℝ (∇ φ) y₀ := by
  have hgrad : (∇ fun x ↦ φ (x + a)) = fun x ↦ ∇ φ (x + a) := by
    funext x; simp [gradient, fderiv_comp_add_right]
  rw [hgrad, fderiv_comp_add_right, sub_add_cancel]

private lemma isMongeAmpereViscositySubsolution_of_comp_add {Ω : Set E} {u f : E → ℝ} {a : E}
    (h : IsMongeAmpereViscositySubsolution {x | x + a ∈ Ω} (fun x ↦ u (x + a))
      (fun x ↦ f (x + a))) :
    IsMongeAmpereViscositySubsolution Ω u f := by
  refine ⟨fun y₀ hy₀ φ hφ hφc hmax ↦ ?_⟩
  have hg : ContDiff ℝ 2 (fun x : E ↦ x + a) := contDiff_id.add contDiff_const
  have hgy : (y₀ - a) + a = y₀ := sub_add_cancel y₀ a
  obtain ⟨hψ, hψc⟩ := pullback_test_comp_affine (AffineEquiv.vaddConst ℝ a : E ≃ᵃ[ℝ] E)
    hg (fun _ ↦ rfl) (hgy.symm ▸ hφ) (hgy.symm ▸ hφc)
  have hmax' : IsLocalMax (fun x ↦ u (x + a) - φ (x + a)) (y₀ - a) :=
    (hgy.symm ▸ hmax).comp_continuous (g := fun x ↦ x + a) hg.continuous.continuousAt
  have hdet := h.le_det (by simpa using hy₀) hψ hψc hmax'
  simpa [fderiv_gradient_comp_add] using hdet

private lemma isMongeAmpereViscositySupersolution_of_comp_add {Ω : Set E} {u f : E → ℝ} {a : E}
    (h : IsMongeAmpereViscositySupersolution {x | x + a ∈ Ω} (fun x ↦ u (x + a))
      (fun x ↦ f (x + a))) :
    IsMongeAmpereViscositySupersolution Ω u f := by
  refine ⟨fun y₀ hy₀ φ hφ hφc hmin ↦ ?_⟩
  have hg : ContDiff ℝ 2 (fun x : E ↦ x + a) := contDiff_id.add contDiff_const
  have hgy : (y₀ - a) + a = y₀ := sub_add_cancel y₀ a
  obtain ⟨hψ, hψc⟩ := pullback_test_comp_affine (AffineEquiv.vaddConst ℝ a : E ≃ᵃ[ℝ] E)
    hg (fun _ ↦ rfl) (hgy.symm ▸ hφ) (hgy.symm ▸ hφc)
  have hmin' : IsLocalMin (fun x ↦ u (x + a) - φ (x + a)) (y₀ - a) :=
    (hgy.symm ▸ hmin).comp_continuous (g := fun x ↦ x + a) hg.continuous.continuousAt
  have hdet := h.det_le (by simpa using hy₀) hψ hψc hmin'
  simpa [fderiv_gradient_comp_add] using hdet

/-- Spatial translation invariance for Monge–Ampère viscosity subsolutions on `{x | x + a ∈ Ω}`. -/
theorem isMongeAmpereViscositySubsolution_comp_add_iff {Ω : Set E} {u f : E → ℝ} (a : E) :
    IsMongeAmpereViscositySubsolution {x | x + a ∈ Ω} (fun x ↦ u (x + a))
      (fun x ↦ f (x + a)) ↔ IsMongeAmpereViscositySubsolution Ω u f := by
  refine ⟨isMongeAmpereViscositySubsolution_of_comp_add, fun h ↦ ?_⟩
  refine isMongeAmpereViscositySubsolution_of_comp_add (a := -a) ?_
  convert h using 1 <;> (ext x; simp)

/-- Spatial translation invariance for Monge–Ampère viscosity supersolutions on
`{x | x + a ∈ Ω}`. -/
theorem isMongeAmpereViscositySupersolution_comp_add_iff {Ω : Set E} {u f : E → ℝ} (a : E) :
    IsMongeAmpereViscositySupersolution {x | x + a ∈ Ω} (fun x ↦ u (x + a))
      (fun x ↦ f (x + a)) ↔ IsMongeAmpereViscositySupersolution Ω u f := by
  refine ⟨isMongeAmpereViscositySupersolution_of_comp_add, fun h ↦ ?_⟩
  refine isMongeAmpereViscositySupersolution_of_comp_add (a := -a) ?_
  convert h using 1 <;> (ext x; simp)

/-- Spatial translation invariance for Monge–Ampère viscosity solutions on `{x | x + a ∈ Ω}`. -/
theorem isMongeAmpereViscositySolution_comp_add_iff {Ω : Set E} {u f : E → ℝ} (a : E) :
    IsMongeAmpereViscositySolution {x | x + a ∈ Ω} (fun x ↦ u (x + a))
      (fun x ↦ f (x + a)) ↔ IsMongeAmpereViscositySolution Ω u f :=
  ⟨fun h ↦
    ⟨(isMongeAmpereViscositySubsolution_comp_add_iff a).1 h.toIsMongeAmpereViscositySubsolution,
    (isMongeAmpereViscositySupersolution_comp_add_iff a).1 h.toIsMongeAmpereViscositySupersolution⟩,
   fun h ↦
     ⟨(isMongeAmpereViscositySubsolution_comp_add_iff a).2 h.toIsMongeAmpereViscositySubsolution,
    (isMongeAmpereViscositySupersolution_comp_add_iff a).2 h.toIsMongeAmpereViscositySupersolution⟩⟩

private lemma det_fderiv_gradient_comp_linearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E) (φ : E → ℝ) (y₀ : E) :
    (fderiv ℝ (∇ fun x ↦ φ (U x)) (U.symm y₀)).det = (fderiv ℝ (∇ φ) y₀).det := by
  have hgrad : (∇ fun x ↦ φ (U x)) = (U.symm : E ≃L[ℝ] E) ∘ (∇ φ) ∘ (U : E ≃L[ℝ] E) :=
    funext fun x ↦ by simpa [Function.comp_def] using gradient_comp_linearIsometryEquiv_right U φ x
  have hH : fderiv ℝ (∇ fun x ↦ φ (U x)) (U.symm y₀) =
      (U.symm : E →L[ℝ] E).comp ((fderiv ℝ (∇ φ) (U (U.symm y₀))).comp (U : E →L[ℝ] E)) := by
    rw [hgrad, (U.symm : E ≃L[ℝ] E).comp_fderiv, (U : E ≃L[ℝ] E).comp_right_fderiv]; rfl
  rw [hH, U.apply_symm_apply]
  simpa [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.comp_assoc]
    using LinearMap.det_conj (fderiv ℝ (∇ φ) y₀ : E →ₗ[ℝ] E) (U.symm : E ≃ₗ[ℝ] E)

private lemma isMongeAmpereViscositySubsolution_of_comp_linearIsometryEquiv
    {Ω : Set E} {u f : E → ℝ} (U : E ≃ₗᵢ[ℝ] E)
    (h : IsMongeAmpereViscositySubsolution (U ⁻¹' Ω) (u ∘ U) (f ∘ U)) :
    IsMongeAmpereViscositySubsolution Ω u f := by
  refine ⟨fun y₀ hy₀ φ hφ hφc hmax ↦ ?_⟩
  have hgy : U (U.symm y₀) = y₀ := U.apply_symm_apply y₀
  obtain ⟨hψ, hψc⟩ := pullback_test_comp_affine U.toLinearMap.toAffineMap U.contDiff
    (fun _ ↦ rfl) (hgy.symm ▸ hφ) (hgy.symm ▸ hφc)
  have hmax' : IsLocalMax (fun x ↦ (u ∘ U) x - φ (U x)) (U.symm y₀) :=
    (hgy.symm ▸ hmax).comp_continuous (g := U) U.continuous.continuousAt
  have hdet := h.le_det (by simpa using hy₀) hψ hψc hmax'
  simpa [det_fderiv_gradient_comp_linearIsometryEquiv U φ y₀] using hdet

private lemma isMongeAmpereViscositySupersolution_of_comp_linearIsometryEquiv
    {Ω : Set E} {u f : E → ℝ} (U : E ≃ₗᵢ[ℝ] E)
    (h : IsMongeAmpereViscositySupersolution (U ⁻¹' Ω) (u ∘ U) (f ∘ U)) :
    IsMongeAmpereViscositySupersolution Ω u f := by
  refine ⟨fun y₀ hy₀ φ hφ hφc hmin ↦ ?_⟩
  have hgy : U (U.symm y₀) = y₀ := U.apply_symm_apply y₀
  obtain ⟨hψ, hψc⟩ := pullback_test_comp_affine U.toLinearMap.toAffineMap U.contDiff
    (fun _ ↦ rfl) (hgy.symm ▸ hφ) (hgy.symm ▸ hφc)
  have hmin' : IsLocalMin (fun x ↦ (u ∘ U) x - φ (U x)) (U.symm y₀) :=
    (hgy.symm ▸ hmin).comp_continuous (g := U) U.continuous.continuousAt
  have hdet := h.det_le (by simpa using hy₀) hψ hψc hmin'
  simpa [det_fderiv_gradient_comp_linearIsometryEquiv U φ y₀] using hdet

/-- Linear isometry invariance for Monge–Ampère viscosity subsolutions: `u ∘ U` on `U ⁻¹' Ω` with
right-hand side `f ∘ U` is a viscosity subsolution if and only if `u` is on `Ω` with `f`. -/
theorem isMongeAmpereViscositySubsolution_comp_linearIsometryEquiv_iff
    {Ω : Set E} {u f : E → ℝ} (U : E ≃ₗᵢ[ℝ] E) :
    IsMongeAmpereViscositySubsolution (U ⁻¹' Ω) (u ∘ U) (f ∘ U) ↔
      IsMongeAmpereViscositySubsolution Ω u f := by
  refine ⟨isMongeAmpereViscositySubsolution_of_comp_linearIsometryEquiv U, fun h ↦ ?_⟩
  refine isMongeAmpereViscositySubsolution_of_comp_linearIsometryEquiv U.symm ?_
  convert h using 1 <;> (ext x; simp)

/-- Linear isometry invariance for Monge–Ampère viscosity supersolutions: `u ∘ U` on `U ⁻¹' Ω` with
right-hand side `f ∘ U` is a viscosity supersolution if and only if `u` is on `Ω` with `f`. -/
theorem isMongeAmpereViscositySupersolution_comp_linearIsometryEquiv_iff
    {Ω : Set E} {u f : E → ℝ} (U : E ≃ₗᵢ[ℝ] E) :
    IsMongeAmpereViscositySupersolution (U ⁻¹' Ω) (u ∘ U) (f ∘ U) ↔
      IsMongeAmpereViscositySupersolution Ω u f := by
  refine ⟨isMongeAmpereViscositySupersolution_of_comp_linearIsometryEquiv U, fun h ↦ ?_⟩
  refine isMongeAmpereViscositySupersolution_of_comp_linearIsometryEquiv U.symm ?_
  convert h using 1 <;> (ext x; simp)

/-- Linear isometry invariance for Monge–Ampère viscosity solutions: `u ∘ U` on `U ⁻¹' Ω` with
right-hand side `f ∘ U` is a viscosity solution if and only if `u` is on `Ω` with `f`. -/
theorem isMongeAmpereViscositySolution_comp_linearIsometryEquiv_iff
    {Ω : Set E} {u f : E → ℝ} (U : E ≃ₗᵢ[ℝ] E) :
    IsMongeAmpereViscositySolution (U ⁻¹' Ω) (u ∘ U) (f ∘ U) ↔
      IsMongeAmpereViscositySolution Ω u f :=
  ⟨fun h ↦
    ⟨(isMongeAmpereViscositySubsolution_comp_linearIsometryEquiv_iff U).1
    h.toIsMongeAmpereViscositySubsolution,
    (isMongeAmpereViscositySupersolution_comp_linearIsometryEquiv_iff U).1
      h.toIsMongeAmpereViscositySupersolution⟩,
   fun h ↦
     ⟨(isMongeAmpereViscositySubsolution_comp_linearIsometryEquiv_iff U).2
     h.toIsMongeAmpereViscositySubsolution,
    (isMongeAmpereViscositySupersolution_comp_linearIsometryEquiv_iff U).2
      h.toIsMongeAmpereViscositySupersolution⟩⟩

end HilbertSymmetries

section FiniteDimensionalSymmetries

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma det_fderiv_gradient_const_mul (α : ℝ) (φ : E → ℝ) (x₀ : E) :
    (fderiv ℝ (∇ fun x ↦ α * φ x) x₀).det = α ^ finrank ℝ E * (fderiv ℝ (∇ φ) x₀).det := by
  have hgrad : (∇ fun x ↦ α * φ x) = α • ∇ φ := by
    funext x
    simpa [show (fun y ↦ α * φ y) = α • φ from rfl] using gradient_const_smul (f := φ) (x := x) α
  rw [hgrad, fderiv_const_smul_field, Pi.smul_apply]
  simp [ContinuousLinearMap.det]

private lemma isMongeAmpereViscositySubsolution_of_const_mul {Ω : Set E} {u f : E → ℝ} {α : ℝ}
    (hα : 0 < α)
    (h : IsMongeAmpereViscositySubsolution Ω (fun x ↦ α * u x)
      (fun x ↦ α ^ finrank ℝ E * f x)) :
    IsMongeAmpereViscositySubsolution Ω u f := by
  refine ⟨fun x₀ hx₀ φ hφ ⟨s, hs, hφs⟩ hmax ↦ ?_⟩
  have hmax' : IsLocalMax (fun x ↦ α * u x - α * φ x) x₀ := by
    filter_upwards [hmax] with x (hx : u x - φ x ≤ u x₀ - φ x₀); nlinarith
  have hψc : ConvexOn ℝ s (fun x ↦ α * φ x) := hφs.smul hα.le
  have hdet := h.le_det hx₀ (contDiffAt_const.mul hφ) ⟨s, hs, hψc⟩ hmax'
  rw [det_fderiv_gradient_const_mul α φ x₀] at hdet
  exact le_of_mul_le_mul_left hdet (pow_pos hα _)

private lemma isMongeAmpereViscositySupersolution_of_const_mul {Ω : Set E} {u f : E → ℝ} {α : ℝ}
    (hα : 0 < α)
    (h : IsMongeAmpereViscositySupersolution Ω (fun x ↦ α * u x)
      (fun x ↦ α ^ finrank ℝ E * f x)) :
    IsMongeAmpereViscositySupersolution Ω u f := by
  refine ⟨fun x₀ hx₀ φ hφ ⟨s, hs, hφs⟩ hmin ↦ ?_⟩
  have hmin' : IsLocalMin (fun x ↦ α * u x - α * φ x) x₀ := by
    filter_upwards [hmin] with x (hx : u x₀ - φ x₀ ≤ u x - φ x); nlinarith
  have hψc : ConvexOn ℝ s (fun x ↦ α * φ x) := hφs.smul hα.le
  have hdet := h.det_le hx₀ (contDiffAt_const.mul hφ) ⟨s, hs, hψc⟩ hmin'
  rw [det_fderiv_gradient_const_mul α φ x₀] at hdet
  exact le_of_mul_le_mul_left hdet (pow_pos hα _)

/-- Positive amplitude scaling invariance for Monge–Ampère viscosity subsolutions: for `0 < α`,
`x ↦ α * u x` is a viscosity subsolution with right-hand side `x ↦ α ^ finrank ℝ E * f x` on `Ω`
if and only if `u` is a viscosity subsolution with right-hand side `f` on `Ω`. -/
theorem isMongeAmpereViscositySubsolution_const_mul_iff {Ω : Set E} {u f : E → ℝ} {α : ℝ}
    (hα : 0 < α) :
    IsMongeAmpereViscositySubsolution Ω (fun x ↦ α * u x)
      (fun x ↦ α ^ finrank ℝ E * f x) ↔ IsMongeAmpereViscositySubsolution Ω u f := by
  refine ⟨isMongeAmpereViscositySubsolution_of_const_mul hα, fun h ↦ ?_⟩
  refine isMongeAmpereViscositySubsolution_of_const_mul (inv_pos.2 hα) ?_
  have hne : α ≠ 0 := hα.ne'
  convert h using 2 with x
  · exact inv_mul_cancel_left₀ hne (u x)
  · rw [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ hne)]

/-- Positive amplitude scaling invariance for Monge–Ampère viscosity supersolutions: for `0 < α`,
`x ↦ α * u x` is a viscosity supersolution with right-hand side `x ↦ α ^ finrank ℝ E * f x` on `Ω`
if and only if `u` is a viscosity supersolution with right-hand side `f` on `Ω`. -/
theorem isMongeAmpereViscositySupersolution_const_mul_iff {Ω : Set E} {u f : E → ℝ} {α : ℝ}
    (hα : 0 < α) :
    IsMongeAmpereViscositySupersolution Ω (fun x ↦ α * u x)
      (fun x ↦ α ^ finrank ℝ E * f x) ↔ IsMongeAmpereViscositySupersolution Ω u f := by
  refine ⟨isMongeAmpereViscositySupersolution_of_const_mul hα, fun h ↦ ?_⟩
  refine isMongeAmpereViscositySupersolution_of_const_mul (inv_pos.2 hα) ?_
  have hne : α ≠ 0 := hα.ne'
  convert h using 2 with x
  · exact inv_mul_cancel_left₀ hne (u x)
  · rw [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ hne)]

/-- Positive amplitude scaling invariance for Monge–Ampère viscosity solutions: for `0 < α`,
`x ↦ α * u x` is a viscosity solution with right-hand side `x ↦ α ^ finrank ℝ E * f x` on `Ω` if
and only if `u` is a viscosity solution with right-hand side `f` on `Ω`. -/
theorem isMongeAmpereViscositySolution_const_mul_iff {Ω : Set E} {u f : E → ℝ} {α : ℝ}
    (hα : 0 < α) :
    IsMongeAmpereViscositySolution Ω (fun x ↦ α * u x)
      (fun x ↦ α ^ finrank ℝ E * f x) ↔ IsMongeAmpereViscositySolution Ω u f :=
  ⟨fun h ↦
    ⟨(isMongeAmpereViscositySubsolution_const_mul_iff hα).1 h.toIsMongeAmpereViscositySubsolution,
    (isMongeAmpereViscositySupersolution_const_mul_iff hα).1
      h.toIsMongeAmpereViscositySupersolution⟩,
   fun h ↦
     ⟨(isMongeAmpereViscositySubsolution_const_mul_iff hα).2 h.toIsMongeAmpereViscositySubsolution,
    (isMongeAmpereViscositySupersolution_const_mul_iff hα).2
      h.toIsMongeAmpereViscositySupersolution⟩⟩

private lemma det_fderiv_gradient_comp_smul {r : ℝ} (hr : r ≠ 0) (φ : E → ℝ) (y₀ : E) :
    (fderiv ℝ (∇ fun x ↦ φ (r • x)) (r⁻¹ • y₀)).det =
      r ^ (2 * finrank ℝ E) * (fderiv ℝ (∇ φ) y₀).det := by
  have hgrad : (∇ fun x ↦ φ (r • x)) = r • fun x ↦ ∇ φ (r • x) := by
    funext x; simp [gradient, fderiv_comp_smul]
  rw [hgrad, fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, smul_smul,
    show r * r = r ^ 2 by ring, smul_inv_smul₀ hr]
  simp [ContinuousLinearMap.det, ← pow_mul]

private lemma isMongeAmpereViscositySubsolution_of_comp_smul {Ω : Set E} {u f : E → ℝ} {r : ℝ}
    (hr : r ≠ 0)
    (h : IsMongeAmpereViscositySubsolution {x | r • x ∈ Ω} (fun x ↦ u (r • x))
      (fun x ↦ r ^ (2 * finrank ℝ E) * f (r • x))) :
    IsMongeAmpereViscositySubsolution Ω u f := by
  refine ⟨fun y₀ hy₀ φ hφ hφc hmax ↦ ?_⟩
  have hg : ContDiff ℝ 2 (fun x : E ↦ r • x) := contDiff_const.smul contDiff_id
  have hgy : r • r⁻¹ • y₀ = y₀ := smul_inv_smul₀ hr y₀
  obtain ⟨hψ, hψc⟩ := pullback_test_comp_affine (r • LinearMap.id).toAffineMap hg
    (fun _ ↦ rfl) (hgy.symm ▸ hφ) (hgy.symm ▸ hφc)
  have hmax' : IsLocalMax (fun x ↦ u (r • x) - φ (r • x)) (r⁻¹ • y₀) :=
    (hgy.symm ▸ hmax).comp_continuous (g := fun x ↦ r • x) hg.continuous.continuousAt
  have hdet := h.le_det (by simpa [smul_inv_smul₀ hr] using hy₀) hψ hψc hmax'
  rw [det_fderiv_gradient_comp_smul hr φ y₀] at hdet
  have hpos : 0 < r ^ (2 * finrank ℝ E) := by
    rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero hr) _
  exact le_of_mul_le_mul_left (by simpa [smul_inv_smul₀ hr] using hdet) hpos

private lemma isMongeAmpereViscositySupersolution_of_comp_smul {Ω : Set E} {u f : E → ℝ} {r : ℝ}
    (hr : r ≠ 0)
    (h : IsMongeAmpereViscositySupersolution {x | r • x ∈ Ω} (fun x ↦ u (r • x))
      (fun x ↦ r ^ (2 * finrank ℝ E) * f (r • x))) :
    IsMongeAmpereViscositySupersolution Ω u f := by
  refine ⟨fun y₀ hy₀ φ hφ hφc hmin ↦ ?_⟩
  have hg : ContDiff ℝ 2 (fun x : E ↦ r • x) := contDiff_const.smul contDiff_id
  have hgy : r • r⁻¹ • y₀ = y₀ := smul_inv_smul₀ hr y₀
  obtain ⟨hψ, hψc⟩ := pullback_test_comp_affine (r • LinearMap.id).toAffineMap hg
    (fun _ ↦ rfl) (hgy.symm ▸ hφ) (hgy.symm ▸ hφc)
  have hmin' : IsLocalMin (fun x ↦ u (r • x) - φ (r • x)) (r⁻¹ • y₀) :=
    (hgy.symm ▸ hmin).comp_continuous (g := fun x ↦ r • x) hg.continuous.continuousAt
  have hdet := h.det_le (by simpa [smul_inv_smul₀ hr] using hy₀) hψ hψc hmin'
  rw [det_fderiv_gradient_comp_smul hr φ y₀] at hdet
  have hpos : 0 < r ^ (2 * finrank ℝ E) := by
    rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero hr) _
  exact le_of_mul_le_mul_left (by simpa [smul_inv_smul₀ hr] using hdet) hpos

/-- Nonzero spatial dilation invariance for Monge–Ampère viscosity subsolutions: for `r ≠ 0`,
`x ↦ u (r • x)` on `{x | r • x ∈ Ω}` with right-hand side `x ↦ r ^ (2 * finrank ℝ E) * f (r • x)`
is a viscosity subsolution if and only if `u` is on `Ω` with right-hand side `f`. -/
theorem isMongeAmpereViscositySubsolution_comp_smul_iff {Ω : Set E} {u f : E → ℝ} {r : ℝ}
    (hr : r ≠ 0) :
    IsMongeAmpereViscositySubsolution {x | r • x ∈ Ω} (fun x ↦ u (r • x))
      (fun x ↦ r ^ (2 * finrank ℝ E) * f (r • x)) ↔
      IsMongeAmpereViscositySubsolution Ω u f := by
  refine ⟨isMongeAmpereViscositySubsolution_of_comp_smul hr, fun h ↦ ?_⟩
  refine isMongeAmpereViscositySubsolution_of_comp_smul (inv_ne_zero hr) ?_
  convert h using 1
  · ext x; simp [smul_inv_smul₀ hr]
  · ext x; simp [smul_inv_smul₀ hr]
  · ext x; rw [inv_pow, smul_inv_smul₀ hr, inv_mul_cancel_left₀ (pow_ne_zero _ hr)]

/-- Nonzero spatial dilation invariance for Monge–Ampère viscosity supersolutions: for `r ≠ 0`,
`x ↦ u (r • x)` on `{x | r • x ∈ Ω}` with right-hand side `x ↦ r ^ (2 * finrank ℝ E) * f (r • x)`
is a viscosity supersolution if and only if `u` is on `Ω` with right-hand side `f`. -/
theorem isMongeAmpereViscositySupersolution_comp_smul_iff {Ω : Set E} {u f : E → ℝ} {r : ℝ}
    (hr : r ≠ 0) :
    IsMongeAmpereViscositySupersolution {x | r • x ∈ Ω} (fun x ↦ u (r • x))
      (fun x ↦ r ^ (2 * finrank ℝ E) * f (r • x)) ↔
      IsMongeAmpereViscositySupersolution Ω u f := by
  refine ⟨isMongeAmpereViscositySupersolution_of_comp_smul hr, fun h ↦ ?_⟩
  refine isMongeAmpereViscositySupersolution_of_comp_smul (inv_ne_zero hr) ?_
  convert h using 1
  · ext x; simp [smul_inv_smul₀ hr]
  · ext x; simp [smul_inv_smul₀ hr]
  · ext x; rw [inv_pow, smul_inv_smul₀ hr, inv_mul_cancel_left₀ (pow_ne_zero _ hr)]

/-- Nonzero spatial dilation invariance for Monge–Ampère viscosity solutions: for `r ≠ 0`,
`x ↦ u (r • x)` on `{x | r • x ∈ Ω}` with right-hand side `x ↦ r ^ (2 * finrank ℝ E) * f (r • x)`
is a viscosity solution if and only if `u` is on `Ω` with right-hand side `f`. -/
theorem isMongeAmpereViscositySolution_comp_smul_iff {Ω : Set E} {u f : E → ℝ} {r : ℝ}
    (hr : r ≠ 0) :
    IsMongeAmpereViscositySolution {x | r • x ∈ Ω} (fun x ↦ u (r • x))
      (fun x ↦ r ^ (2 * finrank ℝ E) * f (r • x)) ↔
      IsMongeAmpereViscositySolution Ω u f :=
  ⟨fun h ↦
    ⟨(isMongeAmpereViscositySubsolution_comp_smul_iff hr).1 h.toIsMongeAmpereViscositySubsolution,
    (isMongeAmpereViscositySupersolution_comp_smul_iff hr).1
      h.toIsMongeAmpereViscositySupersolution⟩,
   fun h ↦
     ⟨(isMongeAmpereViscositySubsolution_comp_smul_iff hr).2 h.toIsMongeAmpereViscositySubsolution,
    (isMongeAmpereViscositySupersolution_comp_smul_iff hr).2
      h.toIsMongeAmpereViscositySupersolution⟩⟩

end FiniteDimensionalSymmetries

end Symmetries

/-! ### Quadratic paraboloid models, Aleksandrov measure evaluation, and bowl uniqueness -/

section ParaboloidAndBowl

section BowlDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- The radial Monge–Ampère Dirichlet bowl potential
`B_{α, x₀, R}(x) = (α / 2) * (‖x - x₀‖ ^ 2 - R ^ 2)` vanishing on `sphere x₀ R`. -/
def mongeAmpereBowl (α : ℝ) (x₀ : E) (R : ℝ) (x : E) : ℝ :=
  α / 2 * (‖x - x₀‖ ^ 2 - R ^ 2)

/-- Pointwise evaluation of `mongeAmpereBowl`. -/
@[simp, grind =]
theorem mongeAmpereBowl_apply (α : ℝ) (x₀ : E) (R : ℝ) (x : E) :
    mongeAmpereBowl α x₀ R x = α / 2 * (‖x - x₀‖ ^ 2 - R ^ 2) :=
  (rfl)

/-- The radial Dirichlet bowl vanishes at every point of `sphere x₀ R`. -/
theorem mongeAmpereBowl_eq_zero_of_mem_sphere {α : ℝ} {x₀ x : E} {R : ℝ}
    (hx : x ∈ sphere x₀ R) : mongeAmpereBowl α x₀ R x = 0 := by
  rw [mongeAmpereBowl_apply, mem_sphere_iff_norm.1 hx, sub_self, mul_zero]

end BowlDefs

section ParaboloidNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The quadratic Monge–Ampère paraboloid potential
`Q_{α, x₀, ℓ, c}(x) = (α / 2) * ‖x - x₀‖ ^ 2 + ℓ x + c` on a real normed space `E`. -/
def mongeAmpereParaboloid (α : ℝ) (x₀ : E) (ℓ : E →L[ℝ] ℝ) (c : ℝ) (x : E) : ℝ :=
  α / 2 * ‖x - x₀‖ ^ 2 + ℓ x + c

/-- Pointwise evaluation of `mongeAmpereParaboloid`. -/
@[simp, grind =]
theorem mongeAmpereParaboloid_apply (α : ℝ) (x₀ : E) (ℓ : E →L[ℝ] ℝ) (c : ℝ) (x : E) :
    mongeAmpereParaboloid α x₀ ℓ c x = α / 2 * ‖x - x₀‖ ^ 2 + ℓ x + c :=
  (rfl)

/-- Representation of the radial Dirichlet bowl `mongeAmpereBowl α x₀ R` as a special case of
`mongeAmpereParaboloid` with zero linear slope and constant shift `-(α / 2 * R ^ 2)`. -/
theorem mongeAmpereBowl_eq_mongeAmpereParaboloid (α : ℝ) (x₀ : E) (R : ℝ) :
    mongeAmpereBowl α x₀ R = mongeAmpereParaboloid α x₀ 0 (-(α / 2 * R ^ 2)) := by
  funext x
  rw [mongeAmpereBowl_apply, mongeAmpereParaboloid_apply, zero_apply, add_zero]
  ring

end ParaboloidNormedSpace

section ParaboloidInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Smoothness (`C^∞`) of the quadratic paraboloid `mongeAmpereParaboloid α x₀ ℓ c`. -/
theorem contDiff_mongeAmpereParaboloid (α : ℝ) (x₀ : E) (ℓ : E →L[ℝ] ℝ) (c : ℝ) :
    ContDiff ℝ ⊤ (mongeAmpereParaboloid α x₀ ℓ c) :=
  ((contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).add ℓ.contDiff).add
    contDiff_const

end ParaboloidInnerProduct

section ParaboloidHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Gradient formula for `mongeAmpereParaboloid`:
`∇ (mongeAmpereParaboloid α x₀ ℓ c) x = α • (x - x₀) + (InnerProductSpace.toDual ℝ E).symm ℓ`. -/
@[simp]
theorem gradient_mongeAmpereParaboloid (α : ℝ) (x₀ : E) (ℓ : E →L[ℝ] ℝ) (c : ℝ) (x : E) :
    ∇ (mongeAmpereParaboloid α x₀ ℓ c) x =
      α • (x - x₀) + (InnerProductSpace.toDual ℝ E).symm ℓ := by
  have hg : HasGradientAt (mongeAmpereParaboloid α x₀ ℓ c)
      (α • (x - x₀) + (InnerProductSpace.toDual ℝ E).symm ℓ) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hd := (((hasGradientAt_norm_sq_sub x₀ x).hasFDerivAt.const_mul (α / 2)).add
      (ℓ.hasFDerivAt (x := x))).add (hasFDerivAt_const c x)
    refine hd.congr_fderiv ?_
    simp [map_add, map_smul, smul_smul]
  exact hg.gradient

/-- Hessian endomorphism of `mongeAmpereParaboloid`:
`fderiv ℝ (∇ (mongeAmpereParaboloid α x₀ ℓ c)) x = α • ContinuousLinearMap.id ℝ E`. -/
@[simp]
theorem fderiv_gradient_mongeAmpereParaboloid (α : ℝ) (x₀ : E) (ℓ : E →L[ℝ] ℝ) (c : ℝ) (x : E) :
    fderiv ℝ (∇ (mongeAmpereParaboloid α x₀ ℓ c)) x = α • ContinuousLinearMap.id ℝ E := by
  have hfun : ∇ (mongeAmpereParaboloid α x₀ ℓ c) =
      fun y ↦ α • (y - x₀) + (InnerProductSpace.toDual ℝ E).symm ℓ :=
    funext (gradient_mongeAmpereParaboloid α x₀ ℓ c)
  rw [hfun]
  have hd : HasFDerivAt (fun y : E ↦ α • (y - x₀) + (InnerProductSpace.toDual ℝ E).symm ℓ)
      (α • ContinuousLinearMap.id ℝ E + 0) x :=
    (((hasFDerivAt_id x).sub_const x₀).const_smul α).add (hasFDerivAt_const _ x)
  rw [add_zero] at hd
  exact hd.fderiv

/-- Global convexity of `mongeAmpereParaboloid α x₀ ℓ c` on `E` whenever `0 ≤ α`. -/
theorem convexOn_mongeAmpereParaboloid {α : ℝ} (hα : 0 ≤ α) (x₀ : E) (ℓ : E →L[ℝ] ℝ) (c : ℝ) :
    ConvexOn ℝ univ (mongeAmpereParaboloid α x₀ ℓ c) := by
  have hcd := contDiff_mongeAmpereParaboloid α x₀ ℓ c
  refine convexOn_of_hasFDerivAt_gradient (H := fun _ ↦ α • ContinuousLinearMap.id ℝ E)
    convex_univ isOpen_univ (fun x _ ↦ hcd.differentiable (by simp) x)
    (fun x _ ↦ ?_) (fun _ _ v ↦ ?_)
  · have hd : DifferentiableAt ℝ (∇ (mongeAmpereParaboloid α x₀ ℓ c)) x :=
      (hcd.contDiffAt.eventually_differentiableAt_gradient (by simp)).self_of_nhds
    simpa [fderiv_gradient_mongeAmpereParaboloid] using hd.hasFDerivAt
  · simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    positivity

end ParaboloidHilbert

section ParaboloidFiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Hessian determinant of `mongeAmpereParaboloid`:
`(fderiv ℝ (∇ (mongeAmpereParaboloid α x₀ ℓ c)) x).det = α ^ finrank ℝ E`. -/
theorem det_fderiv_gradient_mongeAmpereParaboloid
    (α : ℝ) (x₀ : E) (ℓ : E →L[ℝ] ℝ) (c : ℝ) (x : E) :
    (fderiv ℝ (∇ (mongeAmpereParaboloid α x₀ ℓ c)) x).det = α ^ finrank ℝ E := by
  rw [fderiv_gradient_mongeAmpereParaboloid]
  simp [ContinuousLinearMap.det]

/-- For `0 ≤ α` and any open subset `Ω ⊆ E`, `mongeAmpereParaboloid α x₀ ℓ c` solves
`det D²u = α ^ finrank ℝ E` in the viscosity sense on `Ω` (with no nontriviality hypothesis on
`E`). -/
theorem isMongeAmpereViscositySolution_mongeAmpereParaboloid {Ω : Set E} (hΩ : IsOpen Ω)
    {α : ℝ} (hα : 0 ≤ α) (x₀ : E) (ℓ : E →L[ℝ] ℝ) (c : ℝ) :
    IsMongeAmpereViscositySolution Ω (mongeAmpereParaboloid α x₀ ℓ c)
      (fun _ ↦ α ^ finrank ℝ E) := by
  by_cases hE : Nontrivial E
  · have hball : ∀ y ∈ Ω, ∃ r > 0, IsMongeAmpereViscositySolution (ball y r)
        (mongeAmpereParaboloid α x₀ ℓ c) (fun _ ↦ α ^ finrank ℝ E) := fun y hy ↦ by
      obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ y hy
      refine ⟨r, hr, (isMongeAmpereViscositySolution_iff_forall_det_eq isOpen_ball
        ((convexOn_mongeAmpereParaboloid hα x₀ ℓ c).subset (hrΩ.trans (subset_univ Ω))
          (convex_ball y r))
        ((contDiff_mongeAmpereParaboloid α x₀ ℓ c).of_le (by simp)).contDiffOn).2
        fun x _ ↦ det_fderiv_gradient_mongeAmpereParaboloid α x₀ ℓ c x⟩
    refine { toIsMongeAmpereViscositySubsolution := ⟨fun y hy φ hφ hφc hmax ↦ ?_⟩
             toIsMongeAmpereViscositySupersolution := ⟨fun y hy φ hφ hφc hmin ↦ ?_⟩ }
    · obtain ⟨r, hr, hsol⟩ := hball y hy; exact hsol.le_det (mem_ball_self hr) hφ hφc hmax
    · obtain ⟨r, hr, hsol⟩ := hball y hy; exact hsol.det_le (mem_ball_self hr) hφ hφc hmin
  · rw [not_nontrivial_iff_subsingleton] at hE
    have hfin : finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
    refine { toIsMongeAmpereViscositySubsolution := ⟨fun _ _ _ _ _ _ ↦ ?_⟩
             toIsMongeAmpereViscositySupersolution := ⟨fun _ _ _ _ _ _ ↦ ?_⟩ } <;>
      simp [hfin, ContinuousLinearMap.det, LinearMap.det_eq_one_of_subsingleton]

/-- On any nonempty open subset `Ω ⊆ E` and for `0 ≤ α`, `mongeAmpereParaboloid α x₀ ℓ c` is a
viscosity solution of `det D²u = β` on `Ω` if and only if `β = α ^ finrank ℝ E`. -/
theorem isMongeAmpereViscositySolution_mongeAmpereParaboloid_iff
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩne : Ω.Nonempty)
    {α : ℝ} (hα : 0 ≤ α) (x₀ : E) (ℓ : E →L[ℝ] ℝ) (c β : ℝ) :
    IsMongeAmpereViscositySolution Ω (mongeAmpereParaboloid α x₀ ℓ c) (fun _ ↦ β) ↔
      β = α ^ finrank ℝ E := by
  refine ⟨fun h ↦ ?_, fun h ↦
    h ▸ isMongeAmpereViscositySolution_mongeAmpereParaboloid hΩ hα x₀ ℓ c⟩
  obtain ⟨x₁, hx₁⟩ := hΩne
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ x₁ hx₁
  have hreg : ContDiffAt ℝ 2 (mongeAmpereParaboloid α x₀ ℓ c) x₁ :=
    ((contDiff_mongeAmpereParaboloid α x₀ ℓ c).of_le (by simp)).contDiffAt
  have hconv : ∃ s ∈ 𝓝 x₁, ConvexOn ℝ s (mongeAmpereParaboloid α x₀ ℓ c) :=
    ⟨ball x₁ r, ball_mem_nhds x₁ hr,
      (convexOn_mongeAmpereParaboloid hα x₀ ℓ c).subset (hrΩ.trans (subset_univ Ω))
        (convex_ball x₁ r)⟩
  have hsub := h.le_det hx₁ hreg hconv (by simpa using isLocalMax_const)
  have hsup := h.det_le hx₁ hreg hconv (by simpa using isLocalMin_const)
  rw [det_fderiv_gradient_mongeAmpereParaboloid] at hsub hsup
  exact le_antisymm hsub hsup

/-- Aleksandrov Monge–Ampère measure of `mongeAmpereParaboloid α x₀ ℓ c` (`0 ≤ α`) on any open
convex subset `Ω ⊆ E`, extended by `⊤` off `Ω`: it equals
`ENNReal.ofReal (α ^ finrank ℝ E) • μ.restrict Ω`. -/
theorem mongeAmpereMeasure_ite_mongeAmpereParaboloid
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω)
    {α : ℝ} (hα : 0 ≤ α) (x₀ : E) (ℓ : E →L[ℝ] ℝ) (c : ℝ) :
    mongeAmpereMeasure μ
      (fun x ↦ if x ∈ Ω then ((mongeAmpereParaboloid α x₀ ℓ c x : ℝ) : EReal) else ⊤) =
      ENNReal.ofReal (α ^ finrank ℝ E) • μ.restrict Ω := by
  have hcd := contDiff_mongeAmpereParaboloid α x₀ ℓ c
  have hcd_grad : ContDiff ℝ ⊤ (∇ (mongeAmpereParaboloid α x₀ ℓ c)) :=
    hcd.gradient_right (by simp)
  rw [mongeAmpereMeasure_ite_eq_withDensity_det μ hΩ
    ((convexOn_mongeAmpereParaboloid hα x₀ ℓ c).subset (subset_univ Ω) hΩc)
    (hcd.differentiable (by simp)).differentiableOn
    (hcd_grad.differentiable (by simp)).differentiableOn]
  simp_rw [det_fderiv_gradient_mongeAmpereParaboloid]
  exact withDensity_const _

/-- Global Aleksandrov Monge–Ampère measure of `mongeAmpereParaboloid α x₀ ℓ c` (`0 ≤ α`) on the
whole space `E`. -/
theorem mongeAmpereMeasure_mongeAmpereParaboloid
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 ≤ α) (x₀ : E) (ℓ : E →L[ℝ] ℝ) (c : ℝ) :
    mongeAmpereMeasure μ (fun x ↦ ((mongeAmpereParaboloid α x₀ ℓ c x : ℝ) : EReal)) =
      ENNReal.ofReal (α ^ finrank ℝ E) • μ := by
  simpa using mongeAmpereMeasure_ite_mongeAmpereParaboloid μ isOpen_univ convex_univ hα x₀ ℓ c

/-- Radial bowl uniqueness for the Aleksandrov Monge–Ampère Dirichlet problem on a ball: on a
nontrivial finite-dimensional real inner product space `E` with additive Haar measure `μ`, for
`0 < R` and `0 ≤ α`, if `u : E → ℝ` is continuous on `closedBall x₀ R`, convex on `ball x₀ R`,
vanishes on `sphere x₀ R`, and has Aleksandrov Monge–Ampère measure on `ball x₀ R` equal to
`ENNReal.ofReal (α ^ finrank ℝ E) • μ.restrict (ball x₀ R)`, then `u x = mongeAmpereBowl α x₀ R x`
for every `x ∈ closedBall x₀ R`. -/
theorem eq_mongeAmpereBowl_of_mongeAmpereMeasure_eq [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {x₀ : E} {R α : ℝ} (hR : 0 < R) (hα : 0 ≤ α)
    [DecidablePred (· ∈ ball x₀ R)] {u : E → ℝ}
    (huc : ContinuousOn u (closedBall x₀ R))
    (hu : ConvexOn ℝ (ball x₀ R) u)
    (hsph : ∀ x ∈ sphere x₀ R, u x = 0)
    (hMA : mongeAmpereMeasure μ (fun x ↦ if x ∈ ball x₀ R then (u x : EReal) else ⊤) =
      ENNReal.ofReal (α ^ finrank ℝ E) • μ.restrict (ball x₀ R)) :
    ∀ x ∈ closedBall x₀ R, u x = mongeAmpereBowl α x₀ R x := by
  have hbowl_eq := mongeAmpereBowl_eq_mongeAmpereParaboloid α x₀ R
  have hbowl_cd : ContDiff ℝ ⊤ (mongeAmpereBowl α x₀ R) := by
    rw [hbowl_eq]; exact contDiff_mongeAmpereParaboloid α x₀ 0 _
  have hbowl_conv : ConvexOn ℝ (ball x₀ R) (mongeAmpereBowl α x₀ R) := by
    rw [hbowl_eq]
    exact (convexOn_mongeAmpereParaboloid hα x₀ 0 _).subset (subset_univ _) (convex_ball x₀ R)
  have hbowl_MA : mongeAmpereMeasure μ
      (fun x ↦ if x ∈ ball x₀ R then ((mongeAmpereBowl α x₀ R x : ℝ) : EReal) else ⊤) =
      ENNReal.ofReal (α ^ finrank ℝ E) • μ.restrict (ball x₀ R) := by
    simp_rw [hbowl_eq]
    exact mongeAmpereMeasure_ite_mongeAmpereParaboloid μ isOpen_ball (convex_ball x₀ R) hα x₀ 0 _
  have hcl : closure (ball x₀ R) = closedBall x₀ R := closure_ball x₀ hR.ne'
  have hfr : frontier (ball x₀ R) = sphere x₀ R := frontier_ball x₀ hR.ne'
  have heq_ball : EqOn u (mongeAmpereBowl α x₀ R) (ball x₀ R) := by
    refine eqOn_of_mongeAmpereMeasure_eq_of_eqOn_frontier μ isOpen_ball isBounded_ball hu hbowl_conv
      (hcl.symm ▸ huc) hbowl_cd.continuous.continuousOn (hMA.trans hbowl_MA.symm) ?_
    intro x hx
    rw [hfr] at hx
    rw [hsph x hx, mongeAmpereBowl_eq_zero_of_mem_sphere hx]
  intro x hx
  rcases eq_or_lt_of_le (mem_closedBall_iff_norm.1 hx) with hnorm | hnorm
  · have hxsph : x ∈ sphere x₀ R := mem_sphere_iff_norm.2 hnorm
    rw [hsph x hxsph, mongeAmpereBowl_eq_zero_of_mem_sphere hxsph]
  · exact heq_ball (mem_ball_iff_norm.2 hnorm)

/-- Frontier-form variant of `eq_mongeAmpereBowl_of_mongeAmpereMeasure_eq` assuming `u = 0` on
`frontier (ball x₀ R)`. -/
theorem eq_mongeAmpereBowl_of_mongeAmpereMeasure_eq_of_frontier [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {x₀ : E} {R α : ℝ} (hR : 0 < R) (hα : 0 ≤ α)
    [DecidablePred (· ∈ ball x₀ R)] {u : E → ℝ}
    (huc : ContinuousOn u (closedBall x₀ R))
    (hu : ConvexOn ℝ (ball x₀ R) u)
    (hfr : ∀ x ∈ frontier (ball x₀ R), u x = 0)
    (hMA : mongeAmpereMeasure μ (fun x ↦ if x ∈ ball x₀ R then (u x : EReal) else ⊤) =
      ENNReal.ofReal (α ^ finrank ℝ E) • μ.restrict (ball x₀ R)) :
    ∀ x ∈ closedBall x₀ R, u x = mongeAmpereBowl α x₀ R x :=
  eq_mongeAmpereBowl_of_mongeAmpereMeasure_eq μ hR hα huc hu
    (by rwa [frontier_ball x₀ hR.ne'] at hfr) hMA

end ParaboloidFiniteDimensional

section EuclideanFinTwoWitnesses

/-- Concrete positive witness on `EuclideanSpace ℝ (Fin 2)`: the quadratic paraboloid
`x ↦ ‖x‖ ^ 2` (`α = 2`) solves `det D²u = 4` in the viscosity sense on `ℝ²`. -/
theorem isMongeAmpereViscositySolution_paraboloid_two_fin_two :
    IsMongeAmpereViscositySolution (univ : Set (EuclideanSpace ℝ (Fin 2)))
      (mongeAmpereParaboloid 2 0 0 0) (fun _ ↦ 4) := by
  have h := isMongeAmpereViscositySolution_mongeAmpereParaboloid
    (Ω := (univ : Set (EuclideanSpace ℝ (Fin 2)))) isOpen_univ (by norm_num : (0 : ℝ) ≤ 2) 0 0 0
  have hpow : (2 : ℝ) ^ finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 4 := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
    norm_num
  simpa only [hpow] using h

/-- Concrete negative witness on `EuclideanSpace ℝ (Fin 2)`: the quadratic paraboloid
`x ↦ ‖x‖ ^ 2` (`α = 2`) is not a viscosity solution of `det D²u = 1` on `ℝ²`. -/
theorem not_isMongeAmpereViscositySolution_paraboloid_two_one_fin_two :
    ¬ IsMongeAmpereViscositySolution (univ : Set (EuclideanSpace ℝ (Fin 2)))
      (mongeAmpereParaboloid 2 0 0 0) (fun _ ↦ 1) := by
  rw [isMongeAmpereViscositySolution_mongeAmpereParaboloid_iff isOpen_univ univ_nonempty
    (by norm_num : (0 : ℝ) ≤ 2) 0 0 0 1, finrank_euclideanSpace, Fintype.card_fin]
  norm_num

end EuclideanFinTwoWitnesses

end ParaboloidAndBowl

end TauCeti
