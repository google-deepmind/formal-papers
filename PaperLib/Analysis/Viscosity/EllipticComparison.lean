/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ParabolicViscosity.EllipticSums
public import PaperLib.Analysis.Viscosity.Semijet
public import PaperLib.Topology.Semicontinuity.Envelope
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Elliptic Viscosity Solutions, Stability, Two-Function Crandall–Ishii, and Comparison Principles

Core viscosity solution theory for second-order degenerate elliptic PDEs
$F(x, u(x), \nabla u(x), D^2 u(x)) = 0$ on real Hilbert spaces and Euclidean spaces.

## Main declarations
* `Viscosity.IsSubsolutionOn`, `Viscosity.IsSupersolutionOn`, `Viscosity.IsSolutionOn`,
  `Viscosity.tfae_isSubsolutionOn`, `Viscosity.tfae_isSupersolutionOn`,
  `Viscosity.isSubsolutionOn_iff_classical`, `Viscosity.isSupersolutionOn_iff_classical`,
  `Viscosity.isSolutionOn_iff_classical`, scaling, translation, and isometry invariance.
* `Viscosity.isSubsolutionOn_uscEnvelope_sSup`, `Viscosity.isSubsolutionOn_sSup_of_usc`,
  `Viscosity.isSupersolutionOn_lscEnvelope_sInf`, `Viscosity.isSupersolutionOn_sInf_of_lsc`,
  `Viscosity.isSubsolutionOn_max`, `Viscosity.isSupersolutionOn_min`.
* `Viscosity.isSubsolutionOn_of_tendstoLocallyUniformlyOn`,
  `Viscosity.isSupersolutionOn_of_tendstoLocallyUniformlyOn`,
  `Viscosity.isSolutionOn_of_tendstoLocallyUniformlyOn`, and `*_proper` variants.
* `Viscosity.mem_upperSemijet_of_mem_ellipticSuperjet`,
  `Viscosity.mem_closedUpperSemijet_of_mem_ellipticSuperjetClosure`,
  `Viscosity.mem_closedLowerSemijet_of_mem_ellipticSubjetClosure`,
  `Viscosity.crandallIshii_two_usc`, `Viscosity.crandallIshii_quadratic_usc_lsc`.
* `Viscosity.comparison_of_proper_elliptic`, `Viscosity.comparison_of_strict_subsolution`,
  `Viscosity.le_of_strict_classical_supersolution`,
  `Viscosity.ge_of_strict_classical_subsolution`.

## References

* Isabeau Birindelli, Giulio Galise, Hitoshi Ishii, *Balance between degenerate elliptic
  operators and coercive Hamiltonians*, arXiv:2608.02198 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient Matrix MatrixOrder Matrix.Norms.L2Operator Pointwise

namespace Viscosity

/-! ### Section 1: Viscosity Solution Predicates, Equivalences, and Invariances -/

section CorePredicates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Viscosity subsolution of `F(x, u(x), ∇ u(x), D² u(x)) ≤ 0` on `Ω`. -/
def IsSubsolutionOn (Ω : Set E) (F : E → ℝ → E → (E →L[ℝ] E) → ℝ) (u : E → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x → TauCeti.PDE.TouchesFromAboveOn Ω u φ x →
    F x (u x) (∇ φ x) (TauCeti.hessianOperator φ x) ≤ 0

/-- Viscosity supersolution of `F(x, u(x), ∇ u(x), D² u(x)) ≥ 0` on `Ω`. -/
def IsSupersolutionOn (Ω : Set E) (F : E → ℝ → E → (E →L[ℝ] E) → ℝ) (u : E → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x → TauCeti.PDE.TouchesFromBelowOn Ω u φ x →
    0 ≤ F x (u x) (∇ φ x) (TauCeti.hessianOperator φ x)

/-- Viscosity solution of `F(x, u(x), ∇ u(x), D² u(x)) = 0` on `Ω`. -/
def IsSolutionOn (Ω : Set E) (F : E → ℝ → E → (E →L[ℝ] E) → ℝ) (u : E → ℝ) : Prop :=
  IsSubsolutionOn Ω F u ∧ IsSupersolutionOn Ω F u

/-- Definitional unfolding of `Viscosity.IsSubsolutionOn`. -/
theorem isSubsolutionOn_def (Ω : Set E) (F : E → ℝ → E → (E →L[ℝ] E) → ℝ) (u : E → ℝ) :
    IsSubsolutionOn Ω F u = (∀ x ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x →
      TauCeti.PDE.TouchesFromAboveOn Ω u φ x →
        F x (u x) (∇ φ x) (TauCeti.hessianOperator φ x) ≤ 0) := rfl

/-- Definitional unfolding of `Viscosity.IsSupersolutionOn`. -/
theorem isSupersolutionOn_def (Ω : Set E) (F : E → ℝ → E → (E →L[ℝ] E) → ℝ) (u : E → ℝ) :
    IsSupersolutionOn Ω F u = (∀ x ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x →
      TauCeti.PDE.TouchesFromBelowOn Ω u φ x →
        0 ≤ F x (u x) (∇ φ x) (TauCeti.hessianOperator φ x)) := rfl

/-- Definitional unfolding of `Viscosity.IsSolutionOn`. -/
theorem isSolutionOn_def (Ω : Set E) (F : E → ℝ → E → (E →L[ℝ] E) → ℝ) (u : E → ℝ) :
    IsSolutionOn Ω F u = (IsSubsolutionOn Ω F u ∧ IsSupersolutionOn Ω F u) := rfl

@[simp, grind =]
theorem isSubsolutionOn_iff {Ω : Set E} {F : E → ℝ → E → (E →L[ℝ] E) → ℝ} {u : E → ℝ} :
    IsSubsolutionOn Ω F u ↔ ∀ x ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x →
      TauCeti.PDE.TouchesFromAboveOn Ω u φ x →
        F x (u x) (∇ φ x) (TauCeti.hessianOperator φ x) ≤ 0 := Iff.rfl

@[simp, grind =]
theorem isSupersolutionOn_iff {Ω : Set E} {F : E → ℝ → E → (E →L[ℝ] E) → ℝ} {u : E → ℝ} :
    IsSupersolutionOn Ω F u ↔ ∀ x ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x →
      TauCeti.PDE.TouchesFromBelowOn Ω u φ x →
        0 ≤ F x (u x) (∇ φ x) (TauCeti.hessianOperator φ x) := Iff.rfl

@[simp, grind =]
theorem isSolutionOn_iff {Ω : Set E} {F : E → ℝ → E → (E →L[ℝ] E) → ℝ} {u : E → ℝ} :
    IsSolutionOn Ω F u ↔ IsSubsolutionOn Ω F u ∧ IsSupersolutionOn Ω F u := Iff.rfl

private lemma hessianOperator_neg (f : E → ℝ) (x : E) :
    TauCeti.hessianOperator (-f) x = -TauCeti.hessianOperator f x := by
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
    show ∇ (-f) = -∇ f from funext fun _ ↦ TauCeti.gradient_neg, fderiv_neg]

private lemma gradient_const_mul (c : ℝ) (f : E → ℝ) (x : E) :
    ∇ (fun y ↦ c * f y) x = c • ∇ f x := by
  rw [show (fun y ↦ c * f y) = c • f from rfl, TauCeti.gradient_const_smul, conj_trivial]

private lemma hessianOperator_const_mul (c : ℝ) (f : E → ℝ) (x : E) :
    TauCeti.hessianOperator (fun y ↦ c * f y) x = c • TauCeti.hessianOperator f x := by
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
    show ∇ (fun y ↦ c * f y) = c • ∇ f from funext fun y ↦ gradient_const_mul c f y,
    fderiv_const_smul_field]; rfl

private lemma gradient_add_const (f : E → ℝ) (c : ℝ) (x : E) :
    ∇ (fun y ↦ f y + c) x = ∇ f x := by simp only [gradient, fderiv_add_const]

private lemma hessianOperator_add_const (f : E → ℝ) (c : ℝ) (x : E) :
    TauCeti.hessianOperator (fun y ↦ f y + c) x = TauCeti.hessianOperator f x := by
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
    show ∇ (fun y ↦ f y + c) = ∇ f from funext fun y ↦ gradient_add_const f c y]

private lemma hessianOperator_comp_add_right (f : E → ℝ) (a x : E) :
    TauCeti.hessianOperator (fun y ↦ f (y + a)) x = TauCeti.hessianOperator f (x + a) := by
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
    show ∇ (fun y ↦ f (y + a)) = fun y ↦ ∇ f (y + a) from
      funext fun y ↦ by simp only [gradient, fderiv_comp_add_right], fderiv_comp_add_right]

private lemma hessianOperator_comp_lie {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (L : E₁ ≃ₗᵢ[ℝ] E₂) (f : E₂ → ℝ) (x : E₁) :
    TauCeti.hessianOperator (f ∘ L) x = (L.symm.toContinuousLinearEquiv : E₂ →L[ℝ] E₁).comp
      ((TauCeti.hessianOperator f (L x)).comp (L.toContinuousLinearEquiv : E₁ →L[ℝ] E₂)) := by
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
    show ∇ (f ∘ L) = L.symm.toContinuousLinearEquiv ∘ ((∇ f) ∘ L.toContinuousLinearEquiv) from
      funext fun y ↦ TauCeti.gradient_comp_linearIsometryEquiv_right L f y,
    L.symm.toContinuousLinearEquiv.comp_fderiv, L.toContinuousLinearEquiv.comp_right_fderiv]; rfl

omit [CompleteSpace E] in
/-- Degenerate ellipticity is preserved by the negation dual operator. -/
theorem isDegenerateElliptic_neg_dual {F : E → ℝ → E → (E →L[ℝ] E) → ℝ}
    (hF : TauCeti.PDE.IsDegenerateElliptic F) :
    TauCeti.PDE.IsDegenerateElliptic (fun x r p X ↦ -F x (-r) (-p) (-X)) := by
  rw [TauCeti.PDE.isDegenerateElliptic_iff] at hF ⊢
  intro x r p X Y hX hY hle
  exact neg_le_neg (hF x (-r) (-p) (-Y) (-X)
    (fun v w ↦ by simpa [ContinuousLinearMap.coe_coe] using hY v w)
    (fun v w ↦ by simpa [ContinuousLinearMap.coe_coe] using hX v w)
    fun v ↦ by simpa [neg_apply, inner_neg_left] using hle v)

/-- Negation duality: `u` is a supersolution of `F` iff `-u` is a subsolution of the dual. -/
theorem isSupersolutionOn_iff_isSubsolutionOn_neg {Ω : Set E} {F : E → ℝ → E → (E →L[ℝ] E) → ℝ}
    {u : E → ℝ} :
    IsSupersolutionOn Ω F u ↔ IsSubsolutionOn Ω (fun x r p X ↦ -F x (-r) (-p) (-X)) (-u) := by
  simp only [isSupersolutionOn_iff, isSubsolutionOn_iff, Pi.neg_apply, neg_neg, neg_nonpos]
  refine ⟨fun h x hx φ hφ ht ↦ ?_, fun h x hx φ hφ ht ↦ ?_⟩
  · have hres := h x hx (-φ) hφ.neg (TauCeti.PDE.touchesFromBelowOn_iff_neg.mpr (by simpa using ht))
    rwa [TauCeti.gradient_neg, hessianOperator_neg] at hres
  · have hres := h x hx (-φ) hφ.neg (TauCeti.PDE.touchesFromBelowOn_iff_neg.mp ht)
    rwa [TauCeti.gradient_neg, hessianOperator_neg, neg_neg, neg_neg] at hres

/-- Negation duality: `u` is a subsolution of `F` iff `-u` is a supersolution of the dual. -/
theorem isSubsolutionOn_iff_isSupersolutionOn_neg {Ω : Set E} {F : E → ℝ → E → (E →L[ℝ] E) → ℝ}
    {u : E → ℝ} :
    IsSubsolutionOn Ω F u ↔ IsSupersolutionOn Ω (fun x r p X ↦ -F x (-r) (-p) (-X)) (-u) := by
  rw [isSupersolutionOn_iff_isSubsolutionOn_neg]; simp

/-- Monotonicity of viscosity subsolutions in the operator `F`. -/
theorem IsSubsolutionOn.mono_op {Ω : Set E} {F₁ F₂ : E → ℝ → E → (E →L[ℝ] E) → ℝ} {u : E → ℝ}
    (h : IsSubsolutionOn Ω F₁ u) (hle : ∀ x ∈ Ω, ∀ r p X, F₂ x r p X ≤ F₁ x r p X) :
    IsSubsolutionOn Ω F₂ u := fun x hx φ hφ ht ↦ (hle x hx _ _ _).trans (h x hx φ hφ ht)

/-- Monotonicity of viscosity supersolutions in the operator `F`. -/
theorem IsSupersolutionOn.mono_op {Ω : Set E} {F₁ F₂ : E → ℝ → E → (E →L[ℝ] E) → ℝ} {u : E → ℝ}
    (h : IsSupersolutionOn Ω F₁ u) (hle : ∀ x ∈ Ω, ∀ r p X, F₁ x r p X ≤ F₂ x r p X) :
    IsSupersolutionOn Ω F₂ u := fun x hx φ hφ ht ↦ (h x hx φ hφ ht).trans (hle x hx _ _ _)

/-- Restriction of a viscosity subsolution to an open subset `U ⊆ Ω`. -/
theorem IsSubsolutionOn.mono {Ω U : Set E} {F : E → ℝ → E → (E →L[ℝ] E) → ℝ} {u : E → ℝ}
    (h : IsSubsolutionOn Ω F u) (hU : IsOpen U) (hsub : U ⊆ Ω) : IsSubsolutionOn U F u := by
  intro x hx φ hφ ht
  rw [TauCeti.PDE.touchesFromAboveOn_iff, nhdsWithin_eq_nhds.mpr (hU.mem_nhds hx)] at ht
  exact h x (hsub hx) φ hφ (TauCeti.PDE.touchesFromAboveOn_iff.mpr
    ⟨hsub hx, ht.2.1, ht.2.2.filter_mono nhdsWithin_le_nhds⟩)

/-- Restriction of a viscosity supersolution to an open subset `U ⊆ Ω`. -/
theorem IsSupersolutionOn.mono {Ω U : Set E} {F : E → ℝ → E → (E →L[ℝ] E) → ℝ} {u : E → ℝ}
    (h : IsSupersolutionOn Ω F u) (hU : IsOpen U) (hsub : U ⊆ Ω) : IsSupersolutionOn U F u :=
  isSupersolutionOn_iff_isSubsolutionOn_neg.mpr
    ((isSupersolutionOn_iff_isSubsolutionOn_neg.mp h).mono hU hsub)

/-- Restriction of a viscosity solution to an open subset `U ⊆ Ω`. -/
theorem IsSolutionOn.mono {Ω U : Set E} {F : E → ℝ → E → (E →L[ℝ] E) → ℝ} {u : E → ℝ}
    (h : IsSolutionOn Ω F u) (hU : IsOpen U) (hsub : U ⊆ Ω) : IsSolutionOn U F u :=
  ⟨h.1.mono hU hsub, h.2.mono hU hsub⟩

/-- Congruence of viscosity subsolutions under agreement on `Ω`. -/
theorem IsSubsolutionOn.congr {Ω : Set E} {F₁ F₂ : E → ℝ → E → (E →L[ℝ] E) → ℝ} {u₁ u₂ : E → ℝ}
    (h : IsSubsolutionOn Ω F₁ u₁) (hF : ∀ x ∈ Ω, ∀ r p X, F₁ x r p X = F₂ x r p X)
    (hu : EqOn u₁ u₂ Ω) : IsSubsolutionOn Ω F₂ u₂ := by
  intro x hx φ hφ ht; rw [TauCeti.PDE.touchesFromAboveOn_iff] at ht
  refine (hF x hx _ _ _) ▸ (hu hx) ▸ h x hx φ hφ (TauCeti.PDE.touchesFromAboveOn_iff.mpr
    ⟨hx, (hu hx).trans ht.2.1, ?_⟩)
  filter_upwards [ht.2.2, self_mem_nhdsWithin] with y hy hyΩ; exact (hu hyΩ).symm ▸ hy

/-- Congruence of viscosity supersolutions under agreement on `Ω`. -/
theorem IsSupersolutionOn.congr {Ω : Set E} {F₁ F₂ : E → ℝ → E → (E →L[ℝ] E) → ℝ} {u₁ u₂ : E → ℝ}
    (h : IsSupersolutionOn Ω F₁ u₁) (hF : ∀ x ∈ Ω, ∀ r p X, F₁ x r p X = F₂ x r p X)
    (hu : EqOn u₁ u₂ Ω) : IsSupersolutionOn Ω F₂ u₂ :=
  isSupersolutionOn_iff_isSubsolutionOn_neg.mpr
    ((isSupersolutionOn_iff_isSubsolutionOn_neg.mp h).congr
      (fun x hx r p X ↦ congrArg Neg.neg (hF x hx (-r) (-p) (-X)))
      (fun _ hx ↦ congrArg Neg.neg (hu hx)))

/-- Congruence of viscosity solutions under agreement on `Ω`. -/
theorem IsSolutionOn.congr {Ω : Set E} {F₁ F₂ : E → ℝ → E → (E →L[ℝ] E) → ℝ} {u₁ u₂ : E → ℝ}
    (h : IsSolutionOn Ω F₁ u₁) (hF : ∀ x ∈ Ω, ∀ r p X, F₁ x r p X = F₂ x r p X)
    (hu : EqOn u₁ u₂ Ω) : IsSolutionOn Ω F₂ u₂ := ⟨h.1.congr hF hu, h.2.congr hF hu⟩

omit [CompleteSpace E] in
private lemma continuousOn_neg_quad {Ω : Set E} {F : E → ℝ → E → (E →L[ℝ] E) → ℝ}
    (hF : ContinuousOn (fun q : E × ℝ × E × (E →L[ℝ] E) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)
      (Ω ×ˢ Set.univ)) :
    ContinuousOn (fun q : E × ℝ × E × (E →L[ℝ] E) ↦ -F q.1 (-q.2.1) (-q.2.2.1) (-q.2.2.2))
      (Ω ×ˢ Set.univ) :=
  (hF.comp ((by fun_prop : Continuous fun q : E × ℝ × E × (E →L[ℝ] E) ↦
    (q.1, -q.2.1, -q.2.2.1, -q.2.2.2)).continuousOn)
    (fun (q : E × ℝ × E × (E →L[ℝ] E)) (hq : q ∈ Ω ×ˢ Set.univ) ↦ ⟨hq.1, trivial⟩)).neg

/-- **Four-way equivalence of viscosity subsolutions** for `F` continuous on `Ω ×ˢ Set.univ`. -/
theorem tfae_isSubsolutionOn {Ω : Set E} {u : E → ℝ} {F : E → ℝ → E → (E →L[ℝ] E) → ℝ}
    (hF : ContinuousOn (fun q : E × ℝ × E × (E →L[ℝ] E) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)
      (Ω ×ˢ Set.univ)) :
    List.TFAE
      [ IsSubsolutionOn Ω F u,
        ∀ x ∈ Ω, ∀ φ : E → ℝ, ContDiff ℝ ⊤ φ → TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x →
          F x (u x) (∇ φ x) (TauCeti.hessianOperator φ x) ≤ 0,
        ∀ x ∈ Ω, ∀ (p : E) (X : E →L[ℝ] E), (p, X) ∈ TauCeti.PDE.upperSemijet Ω u x →
          F x (u x) p X ≤ 0,
        ∀ x ∈ Ω, ∀ (p : E) (X : E →L[ℝ] E), (p, X) ∈ TauCeti.PDE.closedUpperSemijet Ω u x →
          F x (u x) p X ≤ 0 ] := by
  tfae_have 1 → 2 := fun h x hx φ hφ ht ↦
    h x hx φ (hφ.contDiffAt.of_le (by simp)) ht.touchesFromAboveOn
  tfae_have 2 → 3 := fun h x hx p X hq ↦ by
    have hseq : ∀ n : ℕ, F x (u x) p (X + ((n : ℝ) + 1)⁻¹ • .id ℝ E) ≤ 0 := fun n ↦ by
      obtain ⟨hcd, hst, hgrad, hhess⟩ :=
        TauCeti.PDE.strictTouchesFromAboveOn_quadratic_of_mem_upperSemijet hq
          (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)
      have hres := h x hx _ hcd hst; rwa [hgrad, hhess] at hres
    have hδ : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hX : Tendsto (fun n : ℕ ↦ X + ((n : ℝ) + 1)⁻¹ • .id ℝ E) atTop (𝓝 X) := by
      simpa using tendsto_const_nhds.add (hδ.smul_const (ContinuousLinearMap.id ℝ E))
    have hq_lim : Tendsto (fun n : ℕ ↦ (x, u x, p, X + ((n : ℝ) + 1)⁻¹ • .id ℝ E)) atTop
        (𝓝[Ω ×ˢ Set.univ] (x, u x, p, X)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
          (tendsto_const_nhds.prodMk_nhds hX)))
        (Eventually.of_forall fun _ ↦ ⟨hx, Set.mem_univ _⟩)
    exact le_of_tendsto ((hF (x, u x, p, X) ⟨hx, trivial⟩).tendsto.comp hq_lim) (.of_forall hseq)
  tfae_have 3 → 4 := fun h x hx p X hq ↦ by
    rw [TauCeti.PDE.mem_closedUpperSemijet_iff] at hq
    rcases hq with ⟨_, _, xs, ps, Xs, hmem, hxs, hus, hps, hXs⟩
    have hq_lim : Tendsto (fun k : ℕ ↦ (xs k, u (xs k), ps k, Xs k)) atTop
        (𝓝[Ω ×ˢ Set.univ] (x, u x, p, X)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hxs.prodMk_nhds (hus.prodMk_nhds (hps.prodMk_nhds hXs))) (Eventually.of_forall fun k ↦
          ⟨(TauCeti.PDE.mem_upperSemijet_iff.mp (hmem k)).1, Set.mem_univ _⟩)
    exact le_of_tendsto ((hF (x, u x, p, X) ⟨hx, trivial⟩).tendsto.comp hq_lim)
      (.of_forall fun k ↦ h _ (TauCeti.PDE.mem_upperSemijet_iff.mp (hmem k)).1 _ _ (hmem k))
  tfae_have 4 → 1 := fun h x hx φ hφ ht ↦ h x hx (∇ φ x) (TauCeti.hessianOperator φ x)
    (TauCeti.PDE.upperSemijet_subset_closedUpperSemijet Ω u x
      (TauCeti.PDE.mem_upperSemijet_of_touchesFromAboveOn hφ ht))
  tfae_finish

/-- **Four-way equivalence of viscosity supersolutions** for `F` continuous on `Ω ×ˢ Set.univ`. -/
theorem tfae_isSupersolutionOn {Ω : Set E} {u : E → ℝ} {F : E → ℝ → E → (E →L[ℝ] E) → ℝ}
    (hF : ContinuousOn (fun q : E × ℝ × E × (E →L[ℝ] E) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)
      (Ω ×ˢ Set.univ)) :
    List.TFAE
      [ IsSupersolutionOn Ω F u,
        ∀ x ∈ Ω, ∀ φ : E → ℝ, ContDiff ℝ ⊤ φ → TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x →
          0 ≤ F x (u x) (∇ φ x) (TauCeti.hessianOperator φ x),
        ∀ x ∈ Ω, ∀ (p : E) (X : E →L[ℝ] E), (p, X) ∈ TauCeti.PDE.lowerSemijet Ω u x →
          0 ≤ F x (u x) p X,
        ∀ x ∈ Ω, ∀ (p : E) (X : E →L[ℝ] E), (p, X) ∈ TauCeti.PDE.closedLowerSemijet Ω u x →
          0 ≤ F x (u x) p X ] := by
  have hT := tfae_isSubsolutionOn (Ω := Ω) (u := -u) (F := fun x r p X ↦ -F x (-r) (-p) (-X))
    (continuousOn_neg_quad hF)
  have h1 : IsSupersolutionOn Ω F u ↔
      IsSubsolutionOn Ω (fun x r p X ↦ -F x (-r) (-p) (-X)) (-u) :=
    isSupersolutionOn_iff_isSubsolutionOn_neg
  tfae_have 1 ↔ 2 := h1.trans <| (hT.out 1 2).trans <| by
    simp only [Pi.neg_apply, neg_neg, neg_nonpos]
    refine ⟨fun h x hx φ hφ ht ↦ ?_, fun h x hx φ hφ ht ↦ ?_⟩
    · have hres := h x hx (-φ) hφ.neg (TauCeti.PDE.strictTouchesFromBelowOn_iff_neg.mp ht)
      rwa [TauCeti.gradient_neg, hessianOperator_neg, neg_neg, neg_neg] at hres
    · have hres := h x hx (-φ) hφ.neg
        (TauCeti.PDE.strictTouchesFromBelowOn_iff_neg.mpr (by simpa using ht))
      rwa [TauCeti.gradient_neg, hessianOperator_neg] at hres
  tfae_have 1 ↔ 3 := h1.trans <| (hT.out 1 3).trans <|
    ⟨fun h x hx p X hq ↦ by
      have hr := h x hx (-p) (-X) (TauCeti.PDE.mem_lowerSemijet_iff_neg_mem_upperSemijet.mp hq)
      simpa using hr,
     fun h x hx p X hq ↦ by
      have hr := h x hx (-p) (-X)
        (TauCeti.PDE.mem_lowerSemijet_iff_neg_mem_upperSemijet.mpr (by simpa using hq))
      simpa using hr⟩
  tfae_have 1 ↔ 4 := h1.trans <| (hT.out 1 4).trans <|
    ⟨fun h x hx p X hq ↦ by
      have hr := h x hx (-p) (-X)
        (TauCeti.PDE.mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet.mp hq)
      simpa using hr,
     fun h x hx p X hq ↦ by
      have hr := h x hx (-p) (-X)
        (TauCeti.PDE.mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet.mpr (by simpa using hq))
      simpa using hr⟩
  tfae_finish

/-- Characterization of viscosity subsolutions via `upperSemijet`. -/
theorem isSubsolutionOn_iff_upperSemijet {Ω : Set E} {u : E → ℝ}
    {F : E → ℝ → E → (E →L[ℝ] E) → ℝ}
    (hF : ContinuousOn (fun q : E × ℝ × E × (E →L[ℝ] E) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)
      (Ω ×ˢ Set.univ)) :
    IsSubsolutionOn Ω F u ↔ ∀ x ∈ Ω, ∀ (p : E) (X : E →L[ℝ] E),
      (p, X) ∈ TauCeti.PDE.upperSemijet Ω u x → F x (u x) p X ≤ 0 :=
  (tfae_isSubsolutionOn hF).out 1 3

/-- Characterization of viscosity subsolutions via `closedUpperSemijet`. -/
theorem isSubsolutionOn_iff_closedUpperSemijet {Ω : Set E} {u : E → ℝ}
    {F : E → ℝ → E → (E →L[ℝ] E) → ℝ}
    (hF : ContinuousOn (fun q : E × ℝ × E × (E →L[ℝ] E) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)
      (Ω ×ˢ Set.univ)) :
    IsSubsolutionOn Ω F u ↔ ∀ x ∈ Ω, ∀ (p : E) (X : E →L[ℝ] E),
      (p, X) ∈ TauCeti.PDE.closedUpperSemijet Ω u x → F x (u x) p X ≤ 0 :=
  (tfae_isSubsolutionOn hF).out 1 4

/-- Characterization of viscosity supersolutions via `lowerSemijet`. -/
theorem isSupersolutionOn_iff_lowerSemijet {Ω : Set E} {u : E → ℝ}
    {F : E → ℝ → E → (E →L[ℝ] E) → ℝ}
    (hF : ContinuousOn (fun q : E × ℝ × E × (E →L[ℝ] E) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)
      (Ω ×ˢ Set.univ)) :
    IsSupersolutionOn Ω F u ↔ ∀ x ∈ Ω, ∀ (p : E) (X : E →L[ℝ] E),
      (p, X) ∈ TauCeti.PDE.lowerSemijet Ω u x → 0 ≤ F x (u x) p X :=
  (tfae_isSupersolutionOn hF).out 1 3

/-- Characterization of viscosity supersolutions via `closedLowerSemijet`. -/
theorem isSupersolutionOn_iff_closedLowerSemijet {Ω : Set E} {u : E → ℝ}
    {F : E → ℝ → E → (E →L[ℝ] E) → ℝ}
    (hF : ContinuousOn (fun q : E × ℝ × E × (E →L[ℝ] E) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)
      (Ω ×ˢ Set.univ)) :
    IsSupersolutionOn Ω F u ↔ ∀ x ∈ Ω, ∀ (p : E) (X : E →L[ℝ] E),
      (p, X) ∈ TauCeti.PDE.closedLowerSemijet Ω u x → 0 ≤ F x (u x) p X :=
  (tfae_isSupersolutionOn hF).out 1 4

/-- **Classical $C^2$ equivalence for viscosity subsolutions** on open `Ω`. -/
theorem isSubsolutionOn_iff_classical {Ω : Set E} {u : E → ℝ} {F : E → ℝ → E → (E →L[ℝ] E) → ℝ}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) (hF : TauCeti.PDE.IsDegenerateElliptic F) :
    IsSubsolutionOn Ω F u ↔ ∀ x ∈ Ω, F x (u x) (∇ u x) (TauCeti.hessianOperator u x) ≤ 0 :=
  ⟨fun h x hx ↦ h x hx u (hu.contDiffAt (hΩ.mem_nhds hx))
      (TauCeti.PDE.touchesFromAboveOn_iff.mpr ⟨hx, rfl, .of_forall fun _ ↦ le_rfl⟩),
    fun h x hx _ hφ ht ↦ (TauCeti.PDE.viscositySubsolution_iff_classical hΩ hu hF).mpr h x hx _ _
      (TauCeti.PDE.mem_upperSemijet_of_touchesFromAboveOn hφ ht)⟩

/-- **Classical $C^2$ equivalence for viscosity supersolutions** on open `Ω`. -/
theorem isSupersolutionOn_iff_classical {Ω : Set E} {u : E → ℝ} {F : E → ℝ → E → (E →L[ℝ] E) → ℝ}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) (hF : TauCeti.PDE.IsDegenerateElliptic F) :
    IsSupersolutionOn Ω F u ↔ ∀ x ∈ Ω, 0 ≤ F x (u x) (∇ u x) (TauCeti.hessianOperator u x) :=
  ⟨fun h x hx ↦ h x hx u (hu.contDiffAt (hΩ.mem_nhds hx))
      (TauCeti.PDE.touchesFromBelowOn_iff.mpr ⟨hx, rfl, .of_forall fun _ ↦ le_rfl⟩),
    fun h x hx _ hφ ht ↦ (TauCeti.PDE.viscositySupersolution_iff_classical hΩ hu hF).mpr h x hx _
      _ (TauCeti.PDE.mem_lowerSemijet_of_touchesFromBelowOn hφ ht)⟩

/-- **Classical $C^2$ equivalence for viscosity solutions** on open `Ω`. -/
theorem isSolutionOn_iff_classical {Ω : Set E} {u : E → ℝ} {F : E → ℝ → E → (E →L[ℝ] E) → ℝ}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) (hF : TauCeti.PDE.IsDegenerateElliptic F) :
    IsSolutionOn Ω F u ↔ ∀ x ∈ Ω, F x (u x) (∇ u x) (TauCeti.hessianOperator u x) = 0 := by
  rw [isSolutionOn_iff, isSubsolutionOn_iff_classical hΩ hu hF,
    isSupersolutionOn_iff_classical hΩ hu hF]
  exact ⟨fun ⟨h1, h2⟩ x hx ↦ le_antisymm (h1 x hx) (h2 x hx),
    fun h ↦ ⟨fun x hx ↦ (h x hx).le, fun x hx ↦ (h x hx).ge⟩⟩

/-- Positive scaling invariance for viscosity subsolutions. -/
theorem isSubsolutionOn_const_mul {Ω : Set E} {F : E → ℝ → E → (E →L[ℝ] E) → ℝ} {u : E → ℝ}
    {c : ℝ} (hc : 0 < c) :
    IsSubsolutionOn Ω (fun x r p X ↦ F x (c⁻¹ * r) (c⁻¹ • p) (c⁻¹ • X)) (fun x ↦ c * u x) ↔
      IsSubsolutionOn Ω F u := by
  have hstep : ∀ {G : E → ℝ → E → (E →L[ℝ] E) → ℝ} {v : E → ℝ} {d : ℝ}, 0 < d →
      IsSubsolutionOn Ω G v → IsSubsolutionOn Ω
        (fun x r p X ↦ G x (d⁻¹ * r) (d⁻¹ • p) (d⁻¹ • X)) (fun x ↦ d * v x) := by
    intro G v d hd hv x hx φ hφ ht; rw [TauCeti.PDE.touchesFromAboveOn_iff] at ht
    have ht' : TauCeti.PDE.TouchesFromAboveOn Ω v (fun y ↦ d⁻¹ * φ y) x :=
      TauCeti.PDE.touchesFromAboveOn_iff.mpr
        ⟨hx, by rw [← ht.2.1, inv_mul_cancel_left₀ hd.ne'], ht.2.2.mono fun y hy ↦ by
          have hm := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hd.le)
          rw [inv_mul_cancel_left₀ hd.ne'] at hm; exact hm⟩
    have hres := hv x hx (fun y ↦ d⁻¹ * φ y) (contDiffAt_const.mul hφ) ht'
    dsimp only; rwa [inv_mul_cancel_left₀ hd.ne', ← gradient_const_mul, ← hessianOperator_const_mul]
  exact ⟨fun h ↦ (hstep (inv_pos.mpr hc) h).congr
      (fun _ _ r p X ↦ by simp [inv_mul_cancel_left₀ hc.ne', inv_smul_smul₀ hc.ne'])
      (fun _ _ ↦ by simp [hc.ne']), hstep hc⟩

/-- Positive scaling invariance for viscosity supersolutions. -/
theorem isSupersolutionOn_const_mul {Ω : Set E} {F : E → ℝ → E → (E →L[ℝ] E) → ℝ} {u : E → ℝ}
    {c : ℝ} (hc : 0 < c) :
    IsSupersolutionOn Ω (fun x r p X ↦ F x (c⁻¹ * r) (c⁻¹ • p) (c⁻¹ • X)) (fun x ↦ c * u x) ↔
      IsSupersolutionOn Ω F u := by
  rw [isSupersolutionOn_iff_isSubsolutionOn_neg, isSupersolutionOn_iff_isSubsolutionOn_neg]
  simpa only [show (-(fun x ↦ c * u x)) = fun x ↦ c * (-u) x from funext fun _ ↦ by simp,
    mul_neg, smul_neg] using
    isSubsolutionOn_const_mul (Ω := Ω) (F := fun x r p X ↦ -F x (-r) (-p) (-X)) (u := -u) hc

private lemma isSubsolutionOn_comp_add_of {Ω : Set E} {F : E → ℝ → E → (E →L[ℝ] E) → ℝ}
    {u : E → ℝ} (a : E) (h : IsSubsolutionOn Ω F u) :
    IsSubsolutionOn ((· + a) ⁻¹' Ω) (fun x r p X ↦ F (x + a) r p X) (fun x ↦ u (x + a)) := by
  intro x hx φ hφ ht; rw [TauCeti.PDE.touchesFromAboveOn_iff] at ht
  have hc_lim : Tendsto (fun y : E ↦ y - a) (𝓝 (x + a)) (𝓝 x) :=
    ((continuous_id.sub continuous_const).tendsto (x + a)).trans_eq
      (congrArg 𝓝 (add_sub_cancel_right x a))
  have hlim : Tendsto (fun y : E ↦ y - a) (𝓝[Ω] (x + a)) (𝓝[(· + a) ⁻¹' Ω] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hc_lim.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun y (hy : y ∈ Ω) ↦ by
        change (y - a) + a ∈ Ω; simpa [sub_add_cancel] using hy)
  have hres := h (x + a) hx (fun y ↦ φ (y - a))
    ((by simpa [add_sub_cancel_right] using hφ : ContDiffAt ℝ 2 φ ((x + a) - a)).comp (x + a)
      (contDiffAt_id.sub contDiffAt_const))
    (TauCeti.PDE.touchesFromAboveOn_iff.mpr ⟨hx, by simpa [add_sub_cancel_right] using ht.2.1,
      (hlim.eventually ht.2.2).mono fun y hy ↦ by simpa [sub_add_cancel] using hy⟩)
  have h1 : (fun y ↦ φ (y - a)) = fun y ↦ φ (y + -a) :=
    funext fun y ↦ congrArg φ (sub_eq_add_neg y a)
  rw [h1] at hres
  simpa only [gradient, fderiv_comp_add_right, hessianOperator_comp_add_right,
    add_neg_cancel_right] using hres

/-- Translation invariance for viscosity subsolutions. -/
theorem isSubsolutionOn_comp_add {Ω : Set E} {F : E → ℝ → E → (E →L[ℝ] E) → ℝ} {u : E → ℝ}
    (a : E) :
    IsSubsolutionOn ((· + a) ⁻¹' Ω) (fun x r p X ↦ F (x + a) r p X) (fun x ↦ u (x + a)) ↔
      IsSubsolutionOn Ω F u := by
  refine ⟨fun h ↦ ?_, isSubsolutionOn_comp_add_of a⟩
  have h2 := isSubsolutionOn_comp_add_of (-a) h
  rw [show (· + -a) ⁻¹' ((· + a) ⁻¹' Ω) = Ω by ext y; simp] at h2
  exact h2.congr (fun _ _ _ _ _ ↦ by simp) (fun _ _ ↦ by simp)

/-- Translation invariance for viscosity supersolutions. -/
theorem isSupersolutionOn_comp_add {Ω : Set E} {F : E → ℝ → E → (E →L[ℝ] E) → ℝ} {u : E → ℝ}
    (a : E) :
    IsSupersolutionOn ((· + a) ⁻¹' Ω) (fun x r p X ↦ F (x + a) r p X) (fun x ↦ u (x + a)) ↔
      IsSupersolutionOn Ω F u := by
  rw [isSupersolutionOn_iff_isSubsolutionOn_neg, isSupersolutionOn_iff_isSubsolutionOn_neg]
  exact isSubsolutionOn_comp_add (F := fun x r p X ↦ -F x (-r) (-p) (-X)) (u := -u) a

private lemma isSubsolutionOn_comp_lie_of {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {Ω : Set E₂} {F : E₂ → ℝ → E₂ → (E₂ →L[ℝ] E₂) → ℝ} {u : E₂ → ℝ} (L : E₁ ≃ₗᵢ[ℝ] E₂)
    (h : IsSubsolutionOn Ω F u) :
    IsSubsolutionOn (L ⁻¹' Ω) (fun x r p X ↦ F (L x) r (L p)
      ((L.toContinuousLinearEquiv : E₁ →L[ℝ] E₂).comp
        (X.comp (L.symm.toContinuousLinearEquiv : E₂ →L[ℝ] E₁)))) (u ∘ L) := by
  intro x hx φ hφ ht; rw [TauCeti.PDE.touchesFromAboveOn_iff] at ht
  have hL_lim : Tendsto (fun z : E₂ ↦ L.symm z) (𝓝 (L x)) (𝓝 x) := by
    simpa only [LinearIsometryEquiv.symm_apply_apply] using L.symm.continuous.tendsto (L x)
  have hlim : Tendsto (fun z : E₂ ↦ L.symm z) (𝓝[Ω] (L x)) (𝓝[L ⁻¹' Ω] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hL_lim.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun z (hz : z ∈ Ω) ↦ by
        change L (L.symm z) ∈ Ω; simpa using hz)
  have hres := h (L x) hx (φ ∘ L.symm)
    ((by simpa using hφ : ContDiffAt ℝ 2 φ (L.symm (L x))).comp (L x)
      L.symm.toContinuousLinearEquiv.contDiff.contDiffAt)
    (TauCeti.PDE.touchesFromAboveOn_iff.mpr ⟨hx, by simpa using ht.2.1,
      (hlim.eventually ht.2.2).mono fun z hz ↦ by simpa using hz⟩)
  have hgrad : ∇ (φ ∘ L.symm) (L x) = L (∇ φ x) := by
    simpa using TauCeti.gradient_comp_linearIsometryEquiv_right L.symm φ (L x)
  have hhess : TauCeti.hessianOperator (φ ∘ L.symm) (L x) =
      (L.toContinuousLinearEquiv : E₁ →L[ℝ] E₂).comp
        ((TauCeti.hessianOperator φ x).comp (L.symm.toContinuousLinearEquiv : E₂ →L[ℝ] E₁)) := by
    simpa using hessianOperator_comp_lie L.symm φ (L x)
  rwa [hgrad, hhess] at hres

/-- Orthogonal / linear-isometry invariance for viscosity subsolutions. -/
theorem isSubsolutionOn_comp_linearIsometryEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {Ω : Set E₂} {F : E₂ → ℝ → E₂ → (E₂ →L[ℝ] E₂) → ℝ} {u : E₂ → ℝ} (L : E₁ ≃ₗᵢ[ℝ] E₂) :
    IsSubsolutionOn (L ⁻¹' Ω) (fun x r p X ↦ F (L x) r (L p)
      ((L.toContinuousLinearEquiv : E₁ →L[ℝ] E₂).comp
        (X.comp (L.symm.toContinuousLinearEquiv : E₂ →L[ℝ] E₁)))) (u ∘ L) ↔
      IsSubsolutionOn Ω F u := by
  refine ⟨fun h ↦ ?_, isSubsolutionOn_comp_lie_of L⟩
  have h2 := isSubsolutionOn_comp_lie_of L.symm h
  rw [show L.symm ⁻¹' (L ⁻¹' Ω) = Ω by ext y; simp] at h2
  refine h2.congr (fun x _ r p X ↦ ?_) (fun _ _ ↦ by simp)
  simp only [LinearIsometryEquiv.apply_symm_apply]; congr 1; ext v; simp

/-- Orthogonal / linear-isometry invariance for viscosity supersolutions. -/
theorem isSupersolutionOn_comp_linearIsometryEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {Ω : Set E₂} {F : E₂ → ℝ → E₂ → (E₂ →L[ℝ] E₂) → ℝ} {u : E₂ → ℝ} (L : E₁ ≃ₗᵢ[ℝ] E₂) :
    IsSupersolutionOn (L ⁻¹' Ω) (fun x r p X ↦ F (L x) r (L p)
      ((L.toContinuousLinearEquiv : E₁ →L[ℝ] E₂).comp
        (X.comp (L.symm.toContinuousLinearEquiv : E₂ →L[ℝ] E₁)))) (u ∘ L) ↔
      IsSupersolutionOn Ω F u := by
  rw [isSupersolutionOn_iff_isSubsolutionOn_neg, isSupersolutionOn_iff_isSubsolutionOn_neg]
  have h := isSubsolutionOn_comp_linearIsometryEquiv (Ω := Ω)
    (F := fun x r p X ↦ -F x (-r) (-p) (-X)) (u := -u) L
  rw [show (-u) ∘ L = -(u ∘ L) from rfl] at h
  simpa only [Pi.neg_apply, map_neg, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg]
    using h

end CorePredicates

/-! ### Section 2: Supremum, Infimum, Max, and Min Stability -/

section SupInfStability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Pointwise maximum of two viscosity subsolutions is a viscosity subsolution. -/
theorem isSubsolutionOn_max {Ω : Set E} {F : E → ℝ → E → (E →L[ℝ] E) → ℝ} {u₁ u₂ : E → ℝ}
    (h₁ : IsSubsolutionOn Ω F u₁) (h₂ : IsSubsolutionOn Ω F u₂) :
    IsSubsolutionOn Ω F (fun x ↦ max (u₁ x) (u₂ x)) := by
  intro x hx φ hφ ht; rw [TauCeti.PDE.touchesFromAboveOn_iff] at ht
  rcases max_choice (u₁ x) (u₂ x) with hmax | hmax
  · simpa only [hmax] using h₁ x hx φ hφ (TauCeti.PDE.touchesFromAboveOn_iff.mpr
      ⟨hx, hmax.symm.trans ht.2.1, ht.2.2.mono fun y hy ↦ (le_max_left _ _).trans hy⟩)
  · simpa only [hmax] using h₂ x hx φ hφ (TauCeti.PDE.touchesFromAboveOn_iff.mpr
      ⟨hx, hmax.symm.trans ht.2.1, ht.2.2.mono fun y hy ↦ (le_max_right _ _).trans hy⟩)

/-- Pointwise minimum of two viscosity supersolutions is a viscosity supersolution. -/
theorem isSupersolutionOn_min {Ω : Set E} {F : E → ℝ → E → (E →L[ℝ] E) → ℝ} {u₁ u₂ : E → ℝ}
    (h₁ : IsSupersolutionOn Ω F u₁) (h₂ : IsSupersolutionOn Ω F u₂) :
    IsSupersolutionOn Ω F (fun x ↦ min (u₁ x) (u₂ x)) := by
  rw [isSupersolutionOn_iff_isSubsolutionOn_neg,
    show -(fun x ↦ min (u₁ x) (u₂ x)) = fun x ↦ max ((-u₁) x) ((-u₂) x) from
      funext fun x ↦ (max_neg_neg (u₁ x) (u₂ x)).symm]
  exact isSubsolutionOn_max (isSupersolutionOn_iff_isSubsolutionOn_neg.mp h₁)
    (isSupersolutionOn_iff_isSubsolutionOn_neg.mp h₂)

/-- On an open subset `Ω ⊆ S`, `uscEnvelope S w` agrees with `uscEnvelope Ω w` on `Ω` whenever
`w` is locally bounded above on `Ω`. -/
theorem uscEnvelope_eqOn_of_isOpen_subset {X : Type*} [TopologicalSpace X] {Ω S : Set X}
    (hΩ : IsOpen Ω) (hsub : Ω ⊆ S) {w : X → ℝ}
    (hbdd : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, BddAbove (w '' (U ∩ Ω))) :
    EqOn (uscEnvelope S w) (uscEnvelope Ω w) Ω := by
  intro x hx; obtain ⟨W₀, hW₀, hbdd₀⟩ := hbdd x hx
  obtain ⟨U₀, hU₀W, hU₀_open, hxU₀⟩ := _root_.mem_nhds_iff.mp hW₀
  have hU₀_bdd : BddAbove (w '' ((U₀ ∩ Ω) ∩ Ω)) := hbdd₀.mono <| by
    rintro _ ⟨y, hy, rfl⟩; exact ⟨y, ⟨hU₀W hy.1.1, hy.2⟩, rfl⟩
  have hU₀_eq : (U₀ ∩ Ω) ∩ S = (U₀ ∩ Ω) ∩ Ω := by
    ext y; exact ⟨fun ⟨h, _⟩ ↦ ⟨h, h.2⟩, fun ⟨h, _⟩ ↦ ⟨h, hsub h.2⟩⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, ⟨U₀ ∩ Ω, ⟨hU₀_open.inter hΩ, ⟨hxU₀, hx⟩, hU₀_bdd⟩, rfl⟩⟩ ?_
    rintro _ ⟨V, ⟨hV_open, hxV, hV_bdd⟩, rfl⟩
    have hVΩ_eq : (V ∩ Ω) ∩ S = V ∩ Ω := by ext y; exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, hsub h.2⟩⟩
    exact (uscEnvelope_le_sSup (hsub hx)
      ⟨hV_open.inter hΩ, ⟨hxV, hx⟩, by rw [hVΩ_eq]; exact hV_bdd⟩).trans_eq (by rw [hVΩ_eq])
  · refine le_csInf ⟨_, ⟨U₀ ∩ Ω, ⟨hU₀_open.inter hΩ, ⟨hxU₀, hx⟩,
        by rw [hU₀_eq]; exact hU₀_bdd⟩, rfl⟩⟩ ?_
    rintro _ ⟨V, ⟨hV_open, hxV, hV_bdd⟩, rfl⟩
    have hsub_im : w '' (V ∩ Ω) ⊆ w '' (V ∩ S) := by
      rintro _ ⟨y, hy, rfl⟩; exact ⟨y, ⟨hy.1, hsub hy.2⟩, rfl⟩
    exact (uscEnvelope_le_sSup hx ⟨hV_open, hxV, hV_bdd.mono hsub_im⟩).trans
      (csSup_le_csSup hV_bdd ⟨w x, x, ⟨hxV, hx⟩, rfl⟩ hsub_im)

/-- On an open subset `Ω ⊆ S`, `lscEnvelope S w` agrees with `lscEnvelope Ω w` on `Ω` whenever
`w` is locally bounded below on `Ω`. -/
theorem lscEnvelope_eqOn_of_isOpen_subset {X : Type*} [TopologicalSpace X] {Ω S : Set X}
    (hΩ : IsOpen Ω) (hsub : Ω ⊆ S) {w : X → ℝ}
    (hbdd : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, BddBelow (w '' (U ∩ Ω))) :
    EqOn (lscEnvelope S w) (lscEnvelope Ω w) Ω := fun x hx ↦ by
  have hneg : ∀ y ∈ Ω, ∃ U ∈ 𝓝 y, BddAbove ((-w) '' (U ∩ Ω)) := fun y hy ↦ by
    obtain ⟨U, hU, m, hm⟩ := hbdd y hy
    exact ⟨U, hU, -m, by rintro _ ⟨z, hz, rfl⟩; exact neg_le_neg (hm ⟨z, hz, rfl⟩)⟩
  simpa only [uscEnvelope_neg, neg_inj] using uscEnvelope_eqOn_of_isOpen_subset hΩ hsub hneg hx

private lemma uscNbhdSet_nonempty_sSup {X : Type*} [TopologicalSpace X] {Ω : Set X}
    {ℱ : Set (X → ℝ)} (hℱ_ne : ℱ.Nonempty)
    (hℱ_bdd : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ u ∈ ℱ, ∀ y ∈ U ∩ Ω, u y ≤ M)
    {y : X} (hy : y ∈ Ω) :
    (uscNbhdSet Ω (fun x ↦ sSup ((fun u : X → ℝ ↦ u x) '' ℱ)) y).Nonempty := by
  obtain ⟨U, hU, M, hM⟩ := hℱ_bdd y hy
  obtain ⟨V, hVU, hV_open, hyV⟩ := _root_.mem_nhds_iff.mp hU
  exact ⟨V, hV_open, hyV, M, by
    rintro _ ⟨z, ⟨hzV, hzΩ⟩, rfl⟩
    exact csSup_le (hℱ_ne.image _) (by rintro _ ⟨u, hu, rfl⟩; exact hM u hu z ⟨hVU hzV, hzΩ⟩)⟩

private lemma le_uscEnvelope_of_bddAbove {X : Type*} [TopologicalSpace X] {s : Set X} {w : X → ℝ}
    {x : X} (hx : x ∈ s) (hne : (uscNbhdSet s w x).Nonempty) : w x ≤ uscEnvelope s w x :=
  le_csInf (hne.image _) <| by
    rintro _ ⟨U, ⟨_, hxU, hbdd⟩, rfl⟩; exact le_csSup hbdd ⟨x, ⟨hxU, hx⟩, rfl⟩

private lemma upperSemicontinuousOn_uscEnvelope_of_bddAbove {X : Type*} [TopologicalSpace X]
    {s : Set X} {w : X → ℝ} (hne : ∀ x ∈ s, (uscNbhdSet s w x).Nonempty) :
    UpperSemicontinuousOn (uscEnvelope s w) s := fun x hx c hc ↦ by
  obtain ⟨_, ⟨U, ⟨hU_open, hxU, hbdd⟩, rfl⟩, hrc⟩ := (csInf_lt_iff ⟨w x, by
    rintro _ ⟨V, ⟨_, hxV, hb⟩, rfl⟩; exact le_csSup hb ⟨x, ⟨hxV, hx⟩, rfl⟩⟩
    ((hne x hx).image _)).mp hc
  rw [eventually_nhdsWithin_iff]; filter_upwards [hU_open.mem_nhds hxU] with y hyU hys
  exact (uscEnvelope_le_sSup hys ⟨hU_open, hyU, hbdd⟩).trans_lt hrc

private lemma usc_sub_lsc {X : Type*} [TopologicalSpace X] {f g : X → ℝ} {s : Set X}
    (hf : UpperSemicontinuousOn f s) (hg : LowerSemicontinuousOn g s) :
    UpperSemicontinuousOn (fun x ↦ f x - g x) s := fun x hx c hc ↦ by
  change f x - g x < c at hc; set ε : ℝ := (c - (f x - g x)) / 2
  have hε : 0 < ε := div_pos (sub_pos.mpr hc) two_pos
  filter_upwards [hf x hx (f x + ε) (lt_add_of_pos_right (f x) hε),
    hg x hx (g x - ε) (sub_lt_self (g x) hε)] with y hyf hyg
  change f y - g y < c; dsimp [ε] at *; linarith

/-- **Supremum stability (Crandall–Ishii–Lions)**: the upper semicontinuous envelope of the
pointwise supremum of a nonempty, locally uniformly upper-bounded family of USC viscosity
subsolutions on an open set `Ω` is a viscosity subsolution on `Ω`. -/
theorem isSubsolutionOn_uscEnvelope_sSup [ProperSpace E] {Ω : Set E} (hΩ : IsOpen Ω)
    {F : E → ℝ → E → (E →L[ℝ] E) → ℝ}
    (hF : ContinuousOn (fun q : E × ℝ × E × (E →L[ℝ] E) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)
      (Ω ×ˢ Set.univ))
    {ℱ : Set (E → ℝ)} (hℱ_ne : ℱ.Nonempty) (hℱ_usc : ∀ u ∈ ℱ, UpperSemicontinuousOn u Ω)
    (hℱ_sub : ∀ u ∈ ℱ, IsSubsolutionOn Ω F u)
    (hℱ_bdd : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ u ∈ ℱ, ∀ y ∈ U ∩ Ω, u y ≤ M) :
    IsSubsolutionOn Ω F (uscEnvelope Ω fun x ↦ sSup ((fun u : E → ℝ ↦ u x) '' ℱ)) := by
  let w : E → ℝ := fun x ↦ sSup ((fun u : E → ℝ ↦ u x) '' ℱ)
  let wStar : E → ℝ := uscEnvelope Ω w
  have hw_bdd_pt : ∀ y ∈ Ω, BddAbove ((fun u : E → ℝ ↦ u y) '' ℱ) := fun y hy ↦ by
    obtain ⟨U, hU, M, hM⟩ := hℱ_bdd y hy
    exact ⟨M, by rintro _ ⟨u, hu, rfl⟩; exact hM u hu y ⟨mem_of_mem_nhds hU, hy⟩⟩
  have hnbhd_ne : ∀ y ∈ Ω, (uscNbhdSet Ω w y).Nonempty := fun y hy ↦
    uscNbhdSet_nonempty_sSup hℱ_ne hℱ_bdd hy
  have hwStar_usc := upperSemicontinuousOn_uscEnvelope_of_bddAbove hnbhd_ne
  refine ((tfae_isSubsolutionOn hF).out 1 2).mpr fun x₀ hx₀ φ hφ ht ↦ ?_
  rw [TauCeti.PDE.strictTouchesFromAboveOn_iff, nhdsWithin_eq_nhds.mpr (hΩ.mem_nhds hx₀)] at ht
  obtain ⟨U₀, hU₀, M₀, hM₀⟩ := hℱ_bdd x₀ hx₀
  have hΩ_ev : ∀ᶠ y in 𝓝 x₀, y ∈ Ω := hΩ.mem_nhds hx₀
  have hU₀_ev : ∀ᶠ y in 𝓝 x₀, y ∈ U₀ := hU₀
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.eventually_nhds_iff.mp (hΩ_ev.and (hU₀_ev.and ht.2.2))
  set r : ℝ := r₀ / 2; have hr : 0 < r := half_pos hr₀
  let K : Set E := closedBall x₀ r
  have hK_sub : ∀ y ∈ K, y ∈ Ω ∧ y ∈ U₀ ∧ (y ≠ x₀ → wStar y < φ y) := fun y hy ↦
    hr₀_sub (lt_of_le_of_lt hy (half_lt_self hr₀))
  have hK_Ω : K ⊆ Ω := fun y hy ↦ (hK_sub y hy).1
  have hK_comp : IsCompact K := isCompact_closedBall x₀ r
  have hstep : ∀ k : ℕ, ∃ u ∈ ℱ, ∃ y ∈ K,
      (∀ z ∈ K, u z - φ z ≤ u y - φ y) ∧ -((k : ℝ) + 1)⁻¹ < u y - φ y := fun k ↦ by
    set ε : ℝ := ((k : ℝ) + 1)⁻¹; have hε : 0 < ε := by positivity
    obtain ⟨ρ₁, hρ₁, hφ_close⟩ := Metric.continuousAt_iff.mp hφ.continuous.continuousAt
      (ε / 2) (half_pos hε)
    set ρ : ℝ := min r ρ₁; have hρ : 0 < ρ := lt_min hr hρ₁
    have hball_sub : ball x₀ ρ ⊆ K :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall (min_le_left _ _))
    have hbdd_ball : BddAbove (w '' (ball x₀ ρ ∩ Ω)) := ⟨M₀, by
      rintro _ ⟨z, ⟨hz, _⟩, rfl⟩
      exact csSup_le (hℱ_ne.image _) (by
        rintro _ ⟨u, hu, rfl⟩
        exact hM₀ u hu z ⟨(hK_sub z (hball_sub hz)).2.1, hK_Ω (hball_sub hz)⟩)⟩
    have hwStar_le : φ x₀ ≤ sSup (w '' (ball x₀ ρ ∩ Ω)) :=
      ht.2.1 ▸ uscEnvelope_le_sSup hx₀ ⟨isOpen_ball, mem_ball_self hρ, hbdd_ball⟩
    obtain ⟨_, ⟨z, ⟨hz_ball, hzΩ⟩, rfl⟩, hz_gt⟩ := (lt_csSup_iff hbdd_ball
      ⟨w x₀, x₀, ⟨mem_ball_self hρ, hx₀⟩, rfl⟩).mp (show φ x₀ - ε / 2 < _ by linarith)
    obtain ⟨_, ⟨u, huℱ, rfl⟩, hu_gt⟩ := (lt_csSup_iff (hw_bdd_pt z hzΩ) (hℱ_ne.image _)).mp hz_gt
    have hz_φ : |φ z - φ x₀| < ε / 2 := by
      simpa [Real.dist_eq] using hφ_close (lt_of_lt_of_le hz_ball (min_le_right _ _))
    obtain ⟨y, hyK, hy_max⟩ := (usc_sub_lsc ((hℱ_usc u huℱ).mono hK_Ω)
      hφ.continuous.continuousOn.lowerSemicontinuousOn).exists_isMaxOn
      ⟨x₀, mem_closedBall_self hr.le⟩ hK_comp
    have hzy : u z - φ z ≤ u y - φ y := hy_max (hball_sub hz_ball)
    exact ⟨u, huℱ, y, hyK, fun t htK ↦ hy_max htK, by linarith [(abs_lt.mp hz_φ).2]⟩
  choose us hus ys hysK hys_max hys_lb using hstep
  have hys_ub : ∀ k, us k (ys k) - φ (ys k) ≤ 0 := fun k ↦ by
    have h1 : us k (ys k) ≤ wStar (ys k) :=
      (le_csSup (hw_bdd_pt _ (hK_Ω (hysK k))) ⟨us k, hus k, rfl⟩).trans
        (le_uscEnvelope_of_bddAbove (hK_Ω (hysK k)) (hnbhd_ne _ (hK_Ω (hysK k))))
    have h2 : wStar (ys k) ≤ φ (ys k) :=
      (eq_or_ne (ys k) x₀).elim (fun h ↦ h ▸ ht.2.1.le) fun hne ↦ ((hK_sub _ (hysK k)).2.2 hne).le
    linarith
  have hinv0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hys_lim : Tendsto ys atTop (𝓝 x₀) := by
    rw [Metric.tendsto_nhds]; intro δ hδ; let A : Set E := K \ ball x₀ δ
    by_cases hA : A.Nonempty
    · obtain ⟨y₁, hy₁A, hy₁_max⟩ := (usc_sub_lsc (hwStar_usc.mono (sdiff_subset.trans hK_Ω))
        hφ.continuous.continuousOn.lowerSemicontinuousOn).exists_isMaxOn hA
          (hK_comp.diff isOpen_ball)
      have hm : 0 < φ y₁ - wStar y₁ :=
        sub_pos.mpr ((hK_sub y₁ hy₁A.1).2.2 fun h ↦ hy₁A.2 (h ▸ mem_ball_self hδ))
      filter_upwards [hinv0.eventually (Iio_mem_nhds hm)] with k hk; by_contra hnot
      have h1 : us k (ys k) ≤ wStar (ys k) :=
        (le_csSup (hw_bdd_pt _ (hK_Ω (hysK k))) ⟨us k, hus k, rfl⟩).trans
          (le_uscEnvelope_of_bddAbove (hK_Ω (hysK k)) (hnbhd_ne _ (hK_Ω (hysK k))))
      have h2 : wStar (ys k) - φ (ys k) ≤ wStar y₁ - φ y₁ := hy₁_max ⟨hysK k, hnot⟩
      linarith [hys_lb k, hk]
    · rw [Set.not_nonempty_iff_eq_empty] at hA
      exact .of_forall fun k ↦ by_contra fun hnot ↦ by
        have hmemA : ys k ∈ A := ⟨hysK k, hnot⟩; rwa [hA] at hmemA
  have hdiff_lim : Tendsto (fun k ↦ us k (ys k) - φ (ys k)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hinv0.neg) tendsto_const_nhds
      (fun k ↦ (hys_lb k).le) hys_ub
  have hu_lim : Tendsto (fun k ↦ us k (ys k)) atTop (𝓝 (wStar x₀)) := by
    simpa only [zero_add, ← ht.2.1, Function.comp_apply, sub_add_cancel] using
      hdiff_lim.add ((hφ.continuous.tendsto x₀).comp hys_lim)
  have hq_lim : Tendsto (fun k : ℕ ↦ (ys k, us k (ys k), ∇ φ (ys k),
      TauCeti.hessianOperator φ (ys k))) atTop
      (𝓝[Ω ×ˢ Set.univ] (x₀, wStar x₀, ∇ φ x₀, TauCeti.hessianOperator φ x₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hys_lim.prodMk_nhds (hu_lim.prodMk_nhds
        ((((hφ.continuous_gradient (by simp)).tendsto x₀).comp hys_lim).prodMk_nhds
          (((hφ.contDiff_hessianOperator (m := 0) (by simp)).continuous.tendsto x₀).comp
            hys_lim))))
      (Eventually.of_forall fun k ↦ Set.mk_mem_prod (hK_Ω (hysK k)) trivial)
  change F x₀ (wStar x₀) (∇ φ x₀) (TauCeti.hessianOperator φ x₀) ≤ 0
  refine le_of_tendsto ((hF _ ⟨hx₀, trivial⟩).tendsto.comp hq_lim) ?_
  filter_upwards [hys_lim.eventually (ball_mem_nhds x₀ hr)] with k hk
  have ht_k : TauCeti.PDE.TouchesFromAboveOn Ω (us k)
      (fun z ↦ φ z + (us k (ys k) - φ (ys k))) (ys k) :=
    TauCeti.PDE.touchesFromAboveOn_iff.mpr ⟨hK_Ω (hysK k), by ring, by
      filter_upwards [nhdsWithin_le_nhds (s := Ω) (isOpen_ball.mem_nhds hk)] with z hz
      linarith [hys_max k z (ball_subset_closedBall hz)]⟩
  have hres := hℱ_sub (us k) (hus k) (ys k) (hK_Ω (hysK k)) _
    ((hφ.contDiffAt.of_le (by simp)).add contDiffAt_const) ht_k
  rwa [gradient_add_const, hessianOperator_add_const] at hres

/-- If the pointwise supremum of a family of USC viscosity subsolutions is USC on `Ω`, then it
is itself a viscosity subsolution on `Ω`. -/
theorem isSubsolutionOn_sSup_of_usc [ProperSpace E] {Ω : Set E} (hΩ : IsOpen Ω)
    {F : E → ℝ → E → (E →L[ℝ] E) → ℝ} (hF : ContinuousOn (fun q : E × ℝ × E × (E →L[ℝ] E) ↦
      F q.1 q.2.1 q.2.2.1 q.2.2.2) (Ω ×ˢ Set.univ))
    {ℱ : Set (E → ℝ)} (hℱ_ne : ℱ.Nonempty) (hℱ_usc : ∀ u ∈ ℱ, UpperSemicontinuousOn u Ω)
    (hℱ_sub : ∀ u ∈ ℱ, IsSubsolutionOn Ω F u)
    (hℱ_bdd : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ u ∈ ℱ, ∀ y ∈ U ∩ Ω, u y ≤ M)
    (hw_usc : UpperSemicontinuousOn (fun x ↦ sSup ((fun u : E → ℝ ↦ u x) '' ℱ)) Ω) :
    IsSubsolutionOn Ω F (fun x ↦ sSup ((fun u : E → ℝ ↦ u x) '' ℱ)) :=
  (isSubsolutionOn_uscEnvelope_sSup hΩ hF hℱ_ne hℱ_usc hℱ_sub hℱ_bdd).congr
    (fun _ _ _ _ _ ↦ rfl) fun _ hx ↦ le_antisymm
      (uscEnvelope_le_of_upperSemicontinuousOn hw_usc (fun _ _ ↦ le_rfl) hx)
      (le_uscEnvelope_of_bddAbove hx (uscNbhdSet_nonempty_sSup hℱ_ne hℱ_bdd hx))

/-- **Infimum stability (Crandall–Ishii–Lions)**: the lower semicontinuous envelope of the
pointwise infimum of a nonempty, locally uniformly lower-bounded family of LSC viscosity
supersolutions on an open set `Ω` is a viscosity supersolution on `Ω`. -/
theorem isSupersolutionOn_lscEnvelope_sInf [ProperSpace E] {Ω : Set E} (hΩ : IsOpen Ω)
    {F : E → ℝ → E → (E →L[ℝ] E) → ℝ} (hF : ContinuousOn (fun q : E × ℝ × E × (E →L[ℝ] E) ↦
      F q.1 q.2.1 q.2.2.1 q.2.2.2) (Ω ×ˢ Set.univ))
    {ℱ : Set (E → ℝ)} (hℱ_ne : ℱ.Nonempty) (hℱ_lsc : ∀ v ∈ ℱ, LowerSemicontinuousOn v Ω)
    (hℱ_sup : ∀ v ∈ ℱ, IsSupersolutionOn Ω F v)
    (hℱ_bdd : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ m : ℝ, ∀ v ∈ ℱ, ∀ y ∈ U ∩ Ω, m ≤ v y) :
    IsSupersolutionOn Ω F (lscEnvelope Ω fun x ↦ sInf ((fun v : E → ℝ ↦ v x) '' ℱ)) := by
  rw [isSupersolutionOn_iff_isSubsolutionOn_neg]; let ℱ' : Set (E → ℝ) := (fun v : E → ℝ ↦ -v) '' ℱ
  have hsub := isSubsolutionOn_uscEnvelope_sSup hΩ (continuousOn_neg_quad hF) (hℱ_ne.image _)
    (by rintro _ ⟨v, hv, rfl⟩; exact upperSemicontinuousOn_neg_iff.mpr (hℱ_lsc v hv))
    (by rintro _ ⟨v, hv, rfl⟩; exact isSupersolutionOn_iff_isSubsolutionOn_neg.mp (hℱ_sup v hv))
    (fun x hx ↦ by obtain ⟨U, hU, m, hm⟩ := hℱ_bdd x hx; exact ⟨U, hU, -m,
      by rintro _ ⟨v, hv, rfl⟩ y hy; exact neg_le_neg (hm v hv y hy)⟩)
  refine hsub.congr (fun _ _ _ _ _ ↦ rfl) fun x _ ↦ ?_
  have h1 : (fun y ↦ sSup ((fun u : E → ℝ ↦ u y) '' ℱ')) =
      -(fun y ↦ sInf ((fun v : E → ℝ ↦ v y) '' ℱ)) := by
    ext y; have himg : (fun u : E → ℝ ↦ u y) '' ℱ' = -((fun v : E → ℝ ↦ v y) '' ℱ) := by
      ext r; simp only [ℱ', mem_image, Set.mem_neg, Pi.neg_apply, exists_exists_and_eq_and]
      exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨v, hv, by linarith⟩, fun ⟨v, hv, h⟩ ↦ ⟨v, hv, by linarith⟩⟩
    rw [Pi.neg_apply, himg, Real.sSup_neg]
  rw [h1, uscEnvelope_neg, Pi.neg_apply]

/-- If the pointwise infimum of a family of LSC viscosity supersolutions is LSC on `Ω`, then it
is itself a viscosity supersolution on `Ω`. -/
theorem isSupersolutionOn_sInf_of_lsc [ProperSpace E] {Ω : Set E} (hΩ : IsOpen Ω)
    {F : E → ℝ → E → (E →L[ℝ] E) → ℝ} (hF : ContinuousOn (fun q : E × ℝ × E × (E →L[ℝ] E) ↦
      F q.1 q.2.1 q.2.2.1 q.2.2.2) (Ω ×ˢ Set.univ))
    {ℱ : Set (E → ℝ)} (hℱ_ne : ℱ.Nonempty) (hℱ_lsc : ∀ v ∈ ℱ, LowerSemicontinuousOn v Ω)
    (hℱ_sup : ∀ v ∈ ℱ, IsSupersolutionOn Ω F v)
    (hℱ_bdd : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ m : ℝ, ∀ v ∈ ℱ, ∀ y ∈ U ∩ Ω, m ≤ v y)
    (hw_lsc : LowerSemicontinuousOn (fun x ↦ sInf ((fun v : E → ℝ ↦ v x) '' ℱ)) Ω) :
    IsSupersolutionOn Ω F (fun x ↦ sInf ((fun v : E → ℝ ↦ v x) '' ℱ)) := by
  let w : E → ℝ := fun x ↦ sInf ((fun v : E → ℝ ↦ v x) '' ℱ)
  have hnbhd_ne : ∀ y ∈ Ω, (lscNbhdSet Ω w y).Nonempty := fun y hy ↦ by
    obtain ⟨U, hU, m, hm⟩ := hℱ_bdd y hy
    obtain ⟨V, hVU, hV_open, hyV⟩ := _root_.mem_nhds_iff.mp hU
    exact ⟨V, hV_open, hyV, m, by
      rintro _ ⟨z, ⟨hzV, hzΩ⟩, rfl⟩
      exact le_csInf (hℱ_ne.image _) (by rintro _ ⟨v, hv, rfl⟩; exact hm v hv z ⟨hVU hzV, hzΩ⟩)⟩
  exact (isSupersolutionOn_lscEnvelope_sInf hΩ hF hℱ_ne hℱ_lsc hℱ_sup hℱ_bdd).congr
    (fun _ _ _ _ _ ↦ rfl) fun x hx ↦ le_antisymm
      (csSup_le ((hnbhd_ne x hx).image _) <| by
        rintro _ ⟨U, ⟨_, hxU, hbdd⟩, rfl⟩; exact csInf_le hbdd ⟨x, ⟨hxU, hx⟩, rfl⟩)
      (le_lscEnvelope_of_lowerSemicontinuousOn hw_lsc (fun _ _ ↦ le_rfl) hx)

end SupInfStability

/-! ### Section 3: Local Uniform Convergence Stability -/

section UniformStability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma tendsto_comp_of_tendstoLocallyUniformlyOn {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsOpen s) {fs : ℕ → X → ℝ} {f : X → ℝ} {xs : ℕ → X} {x₀ : X}
    (hx₀ : x₀ ∈ s) (hf : ContinuousOn f s) (hconv : TendstoLocallyUniformlyOn fs f atTop s)
    (hxs : Tendsto xs atTop (𝓝 x₀)) : Tendsto (fun k ↦ fs k (xs k)) atTop (𝓝 (f x₀)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨t, ht_nhds, hunif⟩ :=
    Metric.tendstoLocallyUniformlyOn_iff.mp hconv (ε / 2) (half_pos hε) x₀ hx₀
  have ht_s : t ∈ 𝓝 x₀ := by rwa [nhdsWithin_eq_nhds.mpr (hs.mem_nhds hx₀)] at ht_nhds
  have hf_at : ContinuousAt f x₀ := (hf x₀ hx₀).continuousAt (hs.mem_nhds hx₀)
  filter_upwards [hxs.eventually ht_s, hunif,
    Metric.tendsto_nhds.mp (hf_at.tendsto.comp hxs) (ε / 2) (half_pos hε)] with k hkt hku hkf
  have h1 : dist (fs k (xs k)) (f (xs k)) < ε / 2 := by rw [dist_comm]; exact hku (xs k) hkt
  change dist (f (xs k)) (f x₀) < ε / 2 at hkf
  exact (dist_triangle _ (f (xs k)) _).trans_lt (by linarith)

/-- **Local uniform convergence stability for viscosity subsolutions**. -/
theorem isSubsolutionOn_of_tendstoLocallyUniformlyOn [ProperSpace E] {Ω : Set E} (hΩ : IsOpen Ω)
    {Fs : ℕ → E → ℝ → E → (E →L[ℝ] E) → ℝ} {F : E → ℝ → E → (E →L[ℝ] E) → ℝ}
    {us : ℕ → E → ℝ} {u : E → ℝ} (hus_cont : ∀ k, ContinuousOn (us k) Ω)
    (hconv_u : TendstoLocallyUniformlyOn us u atTop Ω)
    (hF_cont : ContinuousOn (fun q : E × ℝ × E × (E →L[ℝ] E) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)
      (Ω ×ˢ Set.univ))
    (hconv_F : TendstoLocallyUniformlyOn
      (fun k (q : E × ℝ × E × (E →L[ℝ] E)) ↦ Fs k q.1 q.2.1 q.2.2.1 q.2.2.2)
      (fun q : E × ℝ × E × (E →L[ℝ] E) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) atTop (Ω ×ˢ Set.univ))
    (hsub : ∀ k, IsSubsolutionOn Ω (Fs k) (us k)) : IsSubsolutionOn Ω F u := by
  have hu_cont : ContinuousOn u Ω := hconv_u.continuousOn (.of_forall hus_cont)
  refine ((tfae_isSubsolutionOn hF_cont).out 1 2).mpr fun x₀ hx₀ φ hφ ht ↦ ?_
  obtain ⟨N, xs, hxs_lim, hxs_touch⟩ :=
    TauCeti.PDE.exists_touchesFromAboveOn_of_tendstoLocallyUniformlyOn hΩ hus_cont hconv_u
      (.of_forall fun _ ↦ hφ.continuous.continuousAt) ht
  have hF_lim := tendsto_comp_of_tendstoLocallyUniformlyOn (hΩ.prod isOpen_univ) ⟨hx₀, trivial⟩
    hF_cont hconv_F (hxs_lim.prodMk_nhds
      ((tendsto_comp_of_tendstoLocallyUniformlyOn hΩ hx₀ hu_cont hconv_u hxs_lim).prodMk_nhds
        ((((hφ.continuous_gradient (by simp)).tendsto x₀).comp hxs_lim).prodMk_nhds
          (((hφ.contDiff_hessianOperator (m := 0) (by simp)).continuous.tendsto x₀).comp
            hxs_lim))))
  refine le_of_tendsto hF_lim (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
  have hres := hsub k (xs k) (hxs_touch k hk).1 _
    ((hφ.contDiffAt.of_le (by simp)).add contDiffAt_const) (hxs_touch k hk).2
  rwa [gradient_add_const, hessianOperator_add_const] at hres

/-- **Local uniform convergence stability for viscosity supersolutions**. -/
theorem isSupersolutionOn_of_tendstoLocallyUniformlyOn [ProperSpace E] {Ω : Set E} (hΩ : IsOpen Ω)
    {Fs : ℕ → E → ℝ → E → (E →L[ℝ] E) → ℝ} {F : E → ℝ → E → (E →L[ℝ] E) → ℝ}
    {us : ℕ → E → ℝ} {u : E → ℝ} (hus_cont : ∀ k, ContinuousOn (us k) Ω)
    (hconv_u : TendstoLocallyUniformlyOn us u atTop Ω)
    (hF_cont : ContinuousOn (fun q : E × ℝ × E × (E →L[ℝ] E) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)
      (Ω ×ˢ Set.univ))
    (hconv_F : TendstoLocallyUniformlyOn
      (fun k (q : E × ℝ × E × (E →L[ℝ] E)) ↦ Fs k q.1 q.2.1 q.2.2.1 q.2.2.2)
      (fun q : E × ℝ × E × (E →L[ℝ] E) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) atTop (Ω ×ˢ Set.univ))
    (hsup : ∀ k, IsSupersolutionOn Ω (Fs k) (us k)) : IsSupersolutionOn Ω F u := by
  rw [isSupersolutionOn_iff_isSubsolutionOn_neg]
  let gmap : E × ℝ × E × (E →L[ℝ] E) → E × ℝ × E × (E →L[ℝ] E) :=
    fun q ↦ (q.1, -q.2.1, -q.2.2.1, -q.2.2.2)
  have hF_dual := uniformContinuous_neg.comp_tendstoLocallyUniformlyOn
    (hconv_F.comp gmap (fun _ (hq : _ ∈ Ω ×ˢ Set.univ) ↦ ⟨hq.1, trivial⟩)
      (by fun_prop : Continuous gmap).continuousOn)
  exact isSubsolutionOn_of_tendstoLocallyUniformlyOn hΩ (fun k ↦ (hus_cont k).neg)
    (uniformContinuous_neg.comp_tendstoLocallyUniformlyOn hconv_u) (continuousOn_neg_quad hF_cont)
    hF_dual (fun k ↦ isSupersolutionOn_iff_isSubsolutionOn_neg.mp (hsup k))

/-- **Local uniform convergence stability for viscosity solutions**. -/
theorem isSolutionOn_of_tendstoLocallyUniformlyOn [ProperSpace E] {Ω : Set E} (hΩ : IsOpen Ω)
    {Fs : ℕ → E → ℝ → E → (E →L[ℝ] E) → ℝ} {F : E → ℝ → E → (E →L[ℝ] E) → ℝ}
    {us : ℕ → E → ℝ} {u : E → ℝ} (hus_cont : ∀ k, ContinuousOn (us k) Ω)
    (hconv_u : TendstoLocallyUniformlyOn us u atTop Ω)
    (hF_cont : ContinuousOn (fun q : E × ℝ × E × (E →L[ℝ] E) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)
      (Ω ×ˢ Set.univ))
    (hconv_F : TendstoLocallyUniformlyOn
      (fun k (q : E × ℝ × E × (E →L[ℝ] E)) ↦ Fs k q.1 q.2.1 q.2.2.1 q.2.2.2)
      (fun q : E × ℝ × E × (E →L[ℝ] E) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) atTop (Ω ×ˢ Set.univ))
    (hsol : ∀ k, IsSolutionOn Ω (Fs k) (us k)) : IsSolutionOn Ω F u :=
  ⟨isSubsolutionOn_of_tendstoLocallyUniformlyOn hΩ hus_cont hconv_u hF_cont hconv_F
      fun k ↦ (hsol k).1,
   isSupersolutionOn_of_tendstoLocallyUniformlyOn hΩ hus_cont hconv_u hF_cont hconv_F
      fun k ↦ (hsol k).2⟩

omit [CompleteSpace E] in
private lemma tendstoLocallyUniformlyOn_proper_op {Ω : Set E} (hΩ : IsOpen Ω)
    {G : E → (E →L[ℝ] E) → ℝ} {γs : ℕ → ℝ} {γ : ℝ} {fs : ℕ → E → ℝ} {f : E → ℝ}
    (hγ : Tendsto γs atTop (𝓝 γ)) (hf : TendstoLocallyUniformlyOn fs f atTop Ω) :
    TendstoLocallyUniformlyOn
      (fun k (q : E × ℝ × E × (E →L[ℝ] E)) ↦ G q.2.2.1 q.2.2.2 + γs k * q.2.1 - fs k q.1)
      (fun q : E × ℝ × E × (E →L[ℝ] E) ↦ G q.2.2.1 q.2.2.2 + γ * q.2.1 - f q.1)
      atTop (Ω ×ˢ Set.univ) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]; intro ε hε q₀ hq₀
  obtain ⟨t, ht_nhds, ht_unif⟩ :=
    Metric.tendstoLocallyUniformlyOn_iff.mp hf (ε / 2) (half_pos hε) q₀.1 hq₀.1
  have ht_s : t ∈ 𝓝 q₀.1 := by rwa [nhdsWithin_eq_nhds.mpr (hΩ.mem_nhds hq₀.1)] at ht_nhds
  set M : ℝ := |q₀.2.1| + 1; have hM : 0 < M := by positivity
  have hmem : t ×ˢ (Metric.ball q₀.2.1 1 ×ˢ Set.univ) ∈ 𝓝 q₀ := by
    rw [nhds_prod_eq, nhds_prod_eq]
    exact Filter.prod_mem_prod ht_s
      (Filter.prod_mem_prod (Metric.ball_mem_nhds q₀.2.1 one_pos) univ_mem)
  refine ⟨t ×ˢ (Metric.ball q₀.2.1 1 ×ˢ Set.univ), nhdsWithin_le_nhds hmem, ?_⟩
  filter_upwards [ht_unif, Metric.tendsto_nhds.mp hγ (ε / (2 * M)) (by positivity)] with
      k hfk hγk q hq
  have hq_r : |q.2.1| ≤ M := by
    have hd : |q.2.1 - q₀.2.1| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hq.2.1
    linarith [abs_sub_abs_le_abs_sub q.2.1 q₀.2.1]
  have h1 : |f q.1 - fs k q.1| < ε / 2 := by simpa [Real.dist_eq] using hfk q.1 hq.1
  have h2 : |γ * q.2.1 - γs k * q.2.1| < ε / 2 := by
    rw [← sub_mul, abs_mul, abs_sub_comm]
    have hγ' : |γs k - γ| < ε / (2 * M) := by simpa [Real.dist_eq] using hγk
    calc |γs k - γ| * |q.2.1| ≤ |γs k - γ| * M := mul_le_mul_of_nonneg_left hq_r (abs_nonneg _)
      _ < (ε / (2 * M)) * M := mul_lt_mul_of_pos_right hγ' hM
      _ = ε / 2 := by field_simp [hM.ne']
  rw [Real.dist_eq, show (G q.2.2.1 q.2.2.2 + γ * q.2.1 - f q.1) -
      (G q.2.2.1 q.2.2.2 + γs k * q.2.1 - fs k q.1) =
      (γ * q.2.1 - γs k * q.2.1) - (f q.1 - fs k q.1) by ring]
  exact (abs_sub _ _).trans_lt (by linarith)

omit [CompleteSpace E] in
private lemma continuousOn_proper_op {Ω : Set E} {G : E → (E →L[ℝ] E) → ℝ} (γ : ℝ) {f : E → ℝ}
    (hG : Continuous (Function.uncurry G)) (hf : ContinuousOn f Ω) :
    ContinuousOn (fun q : E × ℝ × E × (E →L[ℝ] E) ↦ G q.2.2.1 q.2.2.2 + γ * q.2.1 - f q.1)
      (Ω ×ˢ Set.univ) :=
  (((hG.comp (continuous_snd.comp continuous_snd)).continuousOn.add
    (continuous_const.mul (continuous_fst.comp continuous_snd)).continuousOn).sub
      (hf.comp continuous_fst.continuousOn fun _ hq ↦ hq.1))

/-- Proper-elliptic specialization of local uniform stability for subsolutions. -/
theorem isSubsolutionOn_of_tendstoLocallyUniformlyOn_proper [ProperSpace E] {Ω : Set E}
    (hΩ : IsOpen Ω) {G : E → (E →L[ℝ] E) → ℝ} {γs : ℕ → ℝ} {γ : ℝ} {fs : ℕ → E → ℝ} {f : E → ℝ}
    {us : ℕ → E → ℝ} {u : E → ℝ} (hG : Continuous (Function.uncurry G))
    (hγ : Tendsto γs atTop (𝓝 γ)) (hf_cont : ContinuousOn f Ω)
    (hconv_f : TendstoLocallyUniformlyOn fs f atTop Ω) (hus_cont : ∀ k, ContinuousOn (us k) Ω)
    (hconv_u : TendstoLocallyUniformlyOn us u atTop Ω)
    (hsub : ∀ k, IsSubsolutionOn Ω (fun x r p X ↦ G p X + γs k * r - fs k x) (us k)) :
    IsSubsolutionOn Ω (fun x r p X ↦ G p X + γ * r - f x) u :=
  isSubsolutionOn_of_tendstoLocallyUniformlyOn hΩ hus_cont hconv_u
    (continuousOn_proper_op γ hG hf_cont) (tendstoLocallyUniformlyOn_proper_op hΩ hγ hconv_f) hsub

/-- Proper-elliptic specialization of local uniform stability for supersolutions. -/
theorem isSupersolutionOn_of_tendstoLocallyUniformlyOn_proper [ProperSpace E] {Ω : Set E}
    (hΩ : IsOpen Ω) {G : E → (E →L[ℝ] E) → ℝ} {γs : ℕ → ℝ} {γ : ℝ} {fs : ℕ → E → ℝ} {f : E → ℝ}
    {us : ℕ → E → ℝ} {u : E → ℝ} (hG : Continuous (Function.uncurry G))
    (hγ : Tendsto γs atTop (𝓝 γ)) (hf_cont : ContinuousOn f Ω)
    (hconv_f : TendstoLocallyUniformlyOn fs f atTop Ω) (hus_cont : ∀ k, ContinuousOn (us k) Ω)
    (hconv_u : TendstoLocallyUniformlyOn us u atTop Ω)
    (hsup : ∀ k, IsSupersolutionOn Ω (fun x r p X ↦ G p X + γs k * r - fs k x) (us k)) :
    IsSupersolutionOn Ω (fun x r p X ↦ G p X + γ * r - f x) u :=
  isSupersolutionOn_of_tendstoLocallyUniformlyOn hΩ hus_cont hconv_u
    (continuousOn_proper_op γ hG hf_cont) (tendstoLocallyUniformlyOn_proper_op hΩ hγ hconv_f) hsup

/-- Proper-elliptic specialization of local uniform stability for solutions. -/
theorem isSolutionOn_of_tendstoLocallyUniformlyOn_proper [ProperSpace E] {Ω : Set E}
    (hΩ : IsOpen Ω) {G : E → (E →L[ℝ] E) → ℝ} {γs : ℕ → ℝ} {γ : ℝ} {fs : ℕ → E → ℝ} {f : E → ℝ}
    {us : ℕ → E → ℝ} {u : E → ℝ} (hG : Continuous (Function.uncurry G))
    (hγ : Tendsto γs atTop (𝓝 γ)) (hf_cont : ContinuousOn f Ω)
    (hconv_f : TendstoLocallyUniformlyOn fs f atTop Ω) (hus_cont : ∀ k, ContinuousOn (us k) Ω)
    (hconv_u : TendstoLocallyUniformlyOn us u atTop Ω)
    (hsol : ∀ k, IsSolutionOn Ω (fun x r p X ↦ G p X + γs k * r - fs k x) (us k)) :
    IsSolutionOn Ω (fun x r p X ↦ G p X + γ * r - f x) u :=
  ⟨isSubsolutionOn_of_tendstoLocallyUniformlyOn_proper hΩ hG hγ hf_cont hconv_f hus_cont hconv_u
      (fun k ↦ (hsol k).1),
   isSupersolutionOn_of_tendstoLocallyUniformlyOn_proper hΩ hG hγ hf_cont hconv_f hus_cont hconv_u
      (fun k ↦ (hsol k).2)⟩

end UniformStability

/-! ### Section 4: Semijet Bridges and Two-Function USC Crandall–Ishii Theorem -/

section TwoFunctionCrandallIshii

private lemma isSymmetric_toEuclideanCLM_of_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℝ} (hX : X.IsSymm) : (Matrix.toEuclideanCLM (𝕜 := ℝ) X).IsSymmetric :=
  fun v w ↦ by
    simpa only [ContinuousLinearMap.coe_coe, Matrix.toEuclideanCLM_apply] using
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hX) v w

/-- Bridge from matrix `ellipticSuperjet` to operator `upperSemijet`. -/
theorem mem_upperSemijet_of_mem_ellipticSuperjet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Set (EuclideanSpace ℝ ι)} {u : EuclideanSpace ℝ ι → ℝ} {x p : EuclideanSpace ℝ ι}
    {X : Matrix ι ι ℝ} (hx : x ∈ Ω) (h : (p, X) ∈ TauCeti.PDE.ellipticSuperjet Ω u x) :
    (p, Matrix.toEuclideanCLM (𝕜 := ℝ) X) ∈ TauCeti.PDE.upperSemijet Ω u x := by
  obtain ⟨hX_symm, hX_est⟩ := TauCeti.PDE.mem_ellipticSuperjet_iff.mp h
  refine TauCeti.PDE.mem_upperSemijet_iff.mpr
    ⟨hx, isSymmetric_toEuclideanCLM_of_isSymm hX_symm, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hle⟩ := hX_est ε hε; refine eventually_nhdsWithin_iff.mpr ?_
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy hyΩ
  rw [show ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) X (y - x), y - x⟫_ℝ =
      (y - x).ofLp ⬝ᵥ (X *ᵥ (y - x).ofLp) by rw [real_inner_comm, Matrix.inner_toEuclideanCLM]]
  exact hle y hyΩ (by simpa [Metric.mem_ball, dist_eq_norm] using hy)

/-- Bridge from matrix `ellipticSuperjetClosure` to operator `closedUpperSemijet`. -/
theorem mem_closedUpperSemijet_of_mem_ellipticSuperjetClosure {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Ω : Set (EuclideanSpace ℝ ι)} {u : EuclideanSpace ℝ ι → ℝ}
    {x p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ} (hx : x ∈ Ω)
    (h : (p, X) ∈ TauCeti.PDE.ellipticSuperjetClosure Ω u x) :
    (p, Matrix.toEuclideanCLM (𝕜 := ℝ) X) ∈ TauCeti.PDE.closedUpperSemijet Ω u x := by
  obtain ⟨hX_symm, xs, ps, Xs, hxΩ, hjet, hxs, hus, hps, hXs⟩ :=
    TauCeti.PDE.mem_ellipticSuperjetClosure_iff.mp h
  exact TauCeti.PDE.mem_closedUpperSemijet_iff.mpr
    ⟨hx, isSymmetric_toEuclideanCLM_of_isSymm hX_symm,
      xs, ps, fun k ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Xs k),
      fun k ↦ mem_upperSemijet_of_mem_ellipticSuperjet (hxΩ k) (hjet k),
      hxs, hus, hps, (Matrix.continuous_toEuclideanCLM.tendsto X).comp hXs⟩

/-- Bridge from matrix `ellipticSubjetClosure` to operator `closedLowerSemijet`. -/
theorem mem_closedLowerSemijet_of_mem_ellipticSubjetClosure {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Ω : Set (EuclideanSpace ℝ ι)} {u : EuclideanSpace ℝ ι → ℝ}
    {x p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ} (hx : x ∈ Ω)
    (h : (p, X) ∈ TauCeti.PDE.ellipticSubjetClosure Ω u x) :
    (p, Matrix.toEuclideanCLM (𝕜 := ℝ) X) ∈ TauCeti.PDE.closedLowerSemijet Ω u x := by
  rw [TauCeti.PDE.mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet, ← map_neg]
  exact mem_closedUpperSemijet_of_mem_ellipticSuperjetClosure hx
    (TauCeti.PDE.mem_ellipticSubjetClosure_iff_neg.mp h)

private def pairEquivSigma {ι : Type*} [Fintype ι] :
    WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Σ _ : Fin 2, ι) where
  toFun z := TauCeti.PDE.sigmaPack
    (fun i : Fin 2 ↦ if i = 0 then (WithLp.ofLp z).1 else (WithLp.ofLp z).2)
  invFun w := WithLp.toLp 2 (TauCeti.PDE.sigmaUnpack w 0, TauCeti.PDE.sigmaUnpack w 1)
  map_add' _ _ := by
    apply PiLp.ext; rintro ⟨i, _⟩; fin_cases i <;> simp [TauCeti.PDE.sigmaPack_apply]
  map_smul' _ _ := by
    apply PiLp.ext; rintro ⟨i, _⟩; fin_cases i <;> simp [TauCeti.PDE.sigmaPack_apply]
  left_inv z := by apply WithLp.ofLp_injective; ext1 <;> apply PiLp.ext <;> intro _ <;> simp
  right_inv w := by
    apply PiLp.ext; rintro ⟨i, _⟩
    fin_cases i <;> simp [TauCeti.PDE.sigmaPack_apply, TauCeti.PDE.sigmaUnpack_apply]
  norm_map' z := by
    have hsq : ‖TauCeti.PDE.sigmaPack
        (fun i : Fin 2 ↦ if i = 0 then (WithLp.ofLp z).1 else (WithLp.ofLp z).2)‖ ^ 2 =
        ‖z‖ ^ 2 := by
      rw [TauCeti.PDE.norm_sq_sigmaPack, Fin.sum_univ_two, WithLp.prod_norm_sq_eq_of_L2]; simp
    have hn1 := norm_nonneg z
    have hn2 := norm_nonneg (TauCeti.PDE.sigmaPack
      (fun i : Fin 2 ↦ if i = 0 then (WithLp.ofLp z).1 else (WithLp.ofLp z).2))
    change ‖TauCeti.PDE.sigmaPack
      (fun i : Fin 2 ↦ if i = 0 then (WithLp.ofLp z).1 else (WithLp.ofLp z).2)‖ = ‖z‖
    nlinarith

/-- **Two-function USC Crandall–Ishii theorem** on `EuclideanSpace ℝ ι`. -/
theorem crandallIshii_two_usc {ι : Type*} [Fintype ι] {Ω₁ Ω₂ : Set (EuclideanSpace ℝ ι)}
    {u v : EuclideanSpace ℝ ι → ℝ} {x₀ y₀ : EuclideanSpace ℝ ι}
    {φ : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) → ℝ} {κ : ℝ}
    (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂) (hx₀ : x₀ ∈ Ω₁) (hy₀ : y₀ ∈ Ω₂)
    (hu : UpperSemicontinuousOn u Ω₁) (hv : UpperSemicontinuousOn v Ω₂)
    (hφ : ContDiffAt ℝ 2 φ (WithLp.toLp 2 (x₀, y₀)))
    (hmax : IsLocalMaxOn
      (fun z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦
        u (WithLp.ofLp z).1 + v (WithLp.ofLp z).2 - φ z)
      {z | (WithLp.ofLp z).1 ∈ Ω₁ ∧ (WithLp.ofLp z).2 ∈ Ω₂} (WithLp.toLp 2 (x₀, y₀)))
    (hκ : 0 < κ) :
    let p := ∇ φ (WithLp.toLp 2 (x₀, y₀))
    let A := TauCeti.hessianOperator φ (WithLp.toLp 2 (x₀, y₀))
    ∃ X Y : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι,
      X.IsSymmetric ∧ Y.IsSymmetric ∧
      ((WithLp.ofLp p).1, X) ∈ TauCeti.PDE.closedUpperSemijet Ω₁ u x₀ ∧
      ((WithLp.ofLp p).2, Y) ∈ TauCeti.PDE.closedUpperSemijet Ω₂ v y₀ ∧
      (∀ ξ η : EuclideanSpace ℝ ι,
        -(κ⁻¹ + ‖A‖) * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) ≤ ⟪X ξ, ξ⟫_ℝ + ⟪Y η, η⟫_ℝ) ∧
      (∀ ξ η : EuclideanSpace ℝ ι, ⟪X ξ, ξ⟫_ℝ + ⟪Y η, η⟫_ℝ ≤
        ⟪A (WithLp.toLp 2 (ξ, η)), WithLp.toLp 2 (ξ, η)⟫_ℝ +
          κ * ‖A (WithLp.toLp 2 (ξ, η))‖ ^ 2) := by
  classical
  intro p A
  let L := pairEquivSigma (ι := ι)
  let Ω : Fin 2 → Set (EuclideanSpace ℝ ι) := fun i ↦ if i = 0 then Ω₁ else Ω₂
  let U : Fin 2 → EuclideanSpace ℝ ι → ℝ := fun i ↦ if i = 0 then u else v
  let z₀ : Fin 2 → EuclideanSpace ℝ ι := fun i ↦ if i = 0 then x₀ else y₀
  let w₀ : EuclideanSpace ℝ (Σ _ : Fin 2, ι) := TauCeti.PDE.sigmaPack z₀
  have hLw₀ : L.symm w₀ = WithLp.toLp 2 (x₀, y₀) := by
    change L.symm (L (WithLp.toLp 2 (x₀, y₀))) = _; exact L.symm_apply_apply _
  have hΩ_open : ∀ i : Fin 2, IsOpen (Ω i) := fun i ↦ by fin_cases i <;> assumption
  let instLC : ∀ i : Fin 2, LocallyCompactSpace (Ω i) := fun i ↦ (hΩ_open i).locallyCompactSpace
  have hφ_L : ContDiffAt ℝ 2 (φ ∘ L.symm) w₀ :=
    (hLw₀.symm ▸ hφ : ContDiffAt ℝ 2 φ (L.symm w₀)).comp w₀
      L.symm.toContinuousLinearEquiv.contDiff.contDiffAt
  have hmax_L : IsLocalMaxOn (fun w ↦ (∑ i : Fin 2, U i (TauCeti.PDE.sigmaUnpack w i)) -
      (φ ∘ L.symm) w) {w | ∀ i : Fin 2, TauCeti.PDE.sigmaUnpack w i ∈ Ω i} w₀ := by
    have hL_lim : Tendsto (fun w : EuclideanSpace ℝ (Σ _ : Fin 2, ι) ↦ L.symm w)
        (𝓝 w₀) (𝓝 (WithLp.toLp 2 (x₀, y₀))) := by
      simpa only [hLw₀] using L.symm.continuous.tendsto w₀
    have hlim : Tendsto (fun w : EuclideanSpace ℝ (Σ _ : Fin 2, ι) ↦ L.symm w)
        (𝓝[{w | ∀ i : Fin 2, TauCeti.PDE.sigmaUnpack w i ∈ Ω i}] w₀)
        (𝓝[{z | (WithLp.ofLp z).1 ∈ Ω₁ ∧ (WithLp.ofLp z).2 ∈ Ω₂}] (WithLp.toLp 2 (x₀, y₀))) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hL_lim.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun _ hw ↦ ⟨hw 0, hw 1⟩)
    exact (hlim.eventually hmax).mono fun w hw ↦ by
      have hsum : ∑ i : Fin 2, U i (TauCeti.PDE.sigmaUnpack w i) =
          u (WithLp.ofLp (L.symm w)).1 + v (WithLp.ofLp (L.symm w)).2 := by
        rw [Fin.sum_univ_two]; rfl
      have hsum0 : ∑ i : Fin 2, U i (TauCeti.PDE.sigmaUnpack w₀ i) = u x₀ + v y₀ := by
        rw [Fin.sum_univ_two]; simp [U, w₀, z₀, TauCeti.PDE.sigmaUnpack_sigmaPack]
      simpa only [hsum, hsum0, Function.comp_apply, hLw₀] using hw
  obtain ⟨Xm, hXm_cl, hXm_lo, hXm_hi⟩ := TauCeti.PDE.crandallIshii_elliptic_of_isLocalMax_sub
    (Ω := Ω) (u := U) (x₀ := z₀) (φ := φ ∘ L.symm)
    (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption) hφ_L hmax_L hκ
  set M := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (TauCeti.hessianOperator (φ ∘ L.symm) w₀)
  have hM_clm : Matrix.toEuclideanCLM (𝕜 := ℝ) M = TauCeti.hessianOperator (φ ∘ L.symm) w₀ :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply _
  have hH_conj : TauCeti.hessianOperator (φ ∘ L.symm) w₀ =
      (L.toContinuousLinearEquiv : _ →L[ℝ] _).comp
        (A.comp (L.symm.toContinuousLinearEquiv : _ →L[ℝ] _)) := by
    have h := hessianOperator_comp_lie L.symm φ w₀; rwa [hLw₀] at h
  have hM_norm : ‖M‖ = ‖A‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, hM_clm, hH_conj]
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun w ↦ ?_)
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ by
        simpa [L.norm_map] using ((L.toContinuousLinearEquiv.toContinuousLinearMap).comp
          (A.comp L.symm.toContinuousLinearEquiv.toContinuousLinearMap)).le_opNorm (L z))
    change ‖L (A (L.symm w))‖ ≤ ‖A‖ * ‖w‖
    rw [L.norm_map]; exact (A.le_opNorm _).trans_eq (by rw [L.symm.norm_map])
  have hgrad_L : ∇ (φ ∘ L.symm) w₀ = L p := by
    have h := TauCeti.gradient_comp_linearIsometryEquiv_right L.symm φ w₀; rwa [hLw₀] at h
  set X := Matrix.toEuclideanCLM (𝕜 := ℝ) (Xm 0)
  set Y := Matrix.toEuclideanCLM (𝕜 := ℝ) (Xm 1)
  have hX_cl : ((WithLp.ofLp p).1, X) ∈ TauCeti.PDE.closedUpperSemijet Ω₁ u x₀ := by
    have h0 := hXm_cl 0; rw [hgrad_L] at h0
    have hu0 : TauCeti.PDE.sigmaUnpack (L p) 0 = (WithLp.ofLp p).1 := by
      change TauCeti.PDE.sigmaUnpack (TauCeti.PDE.sigmaPack _) 0 = _
      rw [TauCeti.PDE.sigmaUnpack_sigmaPack]; rfl
    rw [hu0] at h0; exact mem_closedUpperSemijet_of_mem_ellipticSuperjetClosure hx₀ h0
  have hY_cl : ((WithLp.ofLp p).2, Y) ∈ TauCeti.PDE.closedUpperSemijet Ω₂ v y₀ := by
    have h1 := hXm_cl 1; rw [hgrad_L] at h1
    have hu1 : TauCeti.PDE.sigmaUnpack (L p) 1 = (WithLp.ofLp p).2 := by
      change TauCeti.PDE.sigmaUnpack (TauCeti.PDE.sigmaPack _) 1 = _
      rw [TauCeti.PDE.sigmaUnpack_sigmaPack]; rfl
    rw [hu1] at h1; exact mem_closedUpperSemijet_of_mem_ellipticSuperjetClosure hy₀ h1
  have hquad_bd : ∀ ξ η : EuclideanSpace ℝ ι,
      ⟪L (WithLp.toLp 2 (ξ, η)), Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.blockDiagonal' Xm)
        (L (WithLp.toLp 2 (ξ, η)))⟫_ℝ = ⟪X ξ, ξ⟫_ℝ + ⟪Y η, η⟫_ℝ := fun ξ η ↦ by
    let v : ∀ i : Fin 2, EuclideanSpace ℝ ι := fun i ↦ if i = 0 then ξ else η
    have hLv : L (WithLp.toLp 2 (ξ, η)) = TauCeti.PDE.sigmaPack v := rfl
    have hmat :
        Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.blockDiagonal' Xm) (TauCeti.PDE.sigmaPack v) =
          TauCeti.PDE.sigmaPack
            (fun i : Fin 2 ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Xm i) (v i)) := by
      ext ⟨i, a⟩
      change (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.blockDiagonal' Xm) (TauCeti.PDE.sigmaPack v))
          ⟨i, a⟩ =
        (TauCeti.PDE.sigmaPack (fun i : Fin 2 ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Xm i) (v i)))
          ⟨i, a⟩
      rw [TauCeti.PDE.sigmaPack_apply, Matrix.toEuclideanCLM_apply_apply,
        Matrix.toEuclideanCLM_apply_apply, Fintype.sum_sigma, Finset.sum_eq_single i
          (fun j _ hji ↦ Finset.sum_eq_zero fun b _ ↦ by
            simp [Matrix.blockDiagonal'_apply, hji.symm])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      exact Finset.sum_congr rfl fun b _ ↦ by
        simp [Matrix.blockDiagonal'_apply, TauCeti.PDE.sigmaPack_apply]
    rw [hLv, hmat, TauCeti.PDE.inner_sigmaPack, Fin.sum_univ_two, real_inner_comm ξ (X ξ),
      real_inner_comm η (Y η)]; rfl
  refine ⟨X, Y, (TauCeti.PDE.mem_closedUpperSemijet_iff.mp hX_cl).2.1,
    (TauCeti.PDE.mem_closedUpperSemijet_iff.mp hY_cl).2.1, hX_cl, hY_cl, fun ξ η ↦ ?_,
    fun ξ η ↦ ?_⟩
  · set z := WithLp.toLp 2 (ξ, η)
    have hnn := (Matrix.le_iff.mp hXm_lo).dotProduct_mulVec_nonneg (L z).ofLp
    rw [star_trivial, sub_neg_eq_add, Matrix.add_mulVec, dotProduct_add,
      ← Matrix.inner_toEuclideanCLM, ← Matrix.inner_toEuclideanCLM, map_smul, map_one, smul_apply,
      one_apply_eq_self, real_inner_smul_right, real_inner_self_eq_norm_sq, L.norm_map,
      WithLp.prod_norm_sq_eq_of_L2, hquad_bd, hM_norm] at hnn
    have hnf : ‖z.fst‖ = ‖ξ‖ ∧ ‖z.snd‖ = ‖η‖ := ⟨rfl, rfl⟩
    rw [hnf.1, hnf.2] at hnn; linarith
  · set z := WithLp.toLp 2 (ξ, η)
    have hnn := (Matrix.le_iff.mp hXm_hi).dotProduct_mulVec_nonneg (L z).ofLp
    have hM2 : ⟪L z, Matrix.toEuclideanCLM (𝕜 := ℝ) (M ^ 2) (L z)⟫_ℝ = ‖A z‖ ^ 2 := by
      rw [sq, map_mul, mul_apply_eq_comp, hM_clm, hH_conj]
      change ⟪L z, L (A (L.symm (L (A (L.symm (L z))))))⟫_ℝ = ‖A z‖ ^ 2
      simp only [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.inner_map_map]
      have hsym : ⟪z, A (A z)⟫_ℝ = ⟪A z, A z⟫_ℝ :=
        (hφ.isSelfAdjoint_hessianOperator.isSymmetric z (A z)).symm
      rw [hsym, real_inner_self_eq_norm_sq]
    have hM1 : ⟪L z, Matrix.toEuclideanCLM (𝕜 := ℝ) M (L z)⟫_ℝ = ⟪A z, z⟫_ℝ := by
      rw [hM_clm, hH_conj]; change ⟪L z, L (A (L.symm (L z)))⟫_ℝ = ⟪A z, z⟫_ℝ
      simp [LinearIsometryEquiv.inner_map_map, real_inner_comm]
    rw [star_trivial, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
      ← Matrix.inner_toEuclideanCLM, ← Matrix.inner_toEuclideanCLM, ← Matrix.inner_toEuclideanCLM,
      map_smul, smul_apply, real_inner_smul_right, hM1, hM2, hquad_bd] at hnn
    linarith

/-- **Quadratic-coupling USC/LSC Crandall–Ishii theorem**. -/
theorem crandallIshii_quadratic_usc_lsc {ι : Type*} [Fintype ι]
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ ι)} {u v : EuclideanSpace ℝ ι → ℝ}
    {x₀ y₀ : EuclideanSpace ℝ ι} {α : ℝ} (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂)
    (hx₀ : x₀ ∈ Ω₁) (hy₀ : y₀ ∈ Ω₂) (hu : UpperSemicontinuousOn u Ω₁)
    (hv : LowerSemicontinuousOn v Ω₂) (hα : 0 < α)
    (hmax : IsLocalMaxOn
      (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        u z.1 - v z.2 - (α / 2) * ‖z.1 - z.2‖ ^ 2) (Ω₁ ×ˢ Ω₂) (x₀, y₀)) :
    ∃ X Y : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι,
      X.IsSymmetric ∧ Y.IsSymmetric ∧
      (α • (x₀ - y₀), X) ∈ TauCeti.PDE.closedUpperSemijet Ω₁ u x₀ ∧
      (α • (x₀ - y₀), Y) ∈ TauCeti.PDE.closedLowerSemijet Ω₂ v y₀ ∧
      (∀ ξ : EuclideanSpace ℝ ι, ⟪X ξ, ξ⟫_ℝ ≤ ⟪Y ξ, ξ⟫_ℝ) ∧
      (∀ ξ η : EuclideanSpace ℝ ι, ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ≤ 2 * α * ‖ξ - η‖ ^ 2) := by
  classical
  let E := EuclideanSpace ℝ ι; let E2 := WithLp 2 (E × E)
  let D : E2 →L[ℝ] E := (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E E).toContinuousLinearMap
  let φ : E2 → ℝ := fun z ↦ (α / 2) * ⟪D z, D z⟫_ℝ
  have hD_apply : ∀ z : E2, D z = (WithLp.ofLp z).1 - (WithLp.ofLp z).2 := fun _ ↦ rfl
  have hφ_eq : ∀ z : E2, φ z = (α / 2) * ‖(WithLp.ofLp z).1 - (WithLp.ofLp z).2‖ ^ 2 := fun z ↦ by
    simp [φ, hD_apply]
  have hφ_cd : ContDiff ℝ ⊤ φ := contDiff_const.mul (D.contDiff.inner ℝ D.contDiff)
  have hgrad_φ : ∀ z : E2,
      ∇ φ z = WithLp.toLp 2 (α • ((WithLp.ofLp z).1 - (WithLp.ofLp z).2),
        -(α • ((WithLp.ofLp z).1 - (WithLp.ofLp z).2))) := fun z ↦ by
    have hfd : HasFDerivAt φ (InnerProductSpace.toDual ℝ E2
        (WithLp.toLp 2 (α • D z, -(α • D z)))) z := by
      refine ((D.hasFDerivAt.inner ℝ D.hasFDerivAt).const_mul (α / 2)).congr_fderiv
        (ContinuousLinearMap.ext fun h ↦ ?_)
      simp only [smul_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
        ContinuousLinearMap.prod_apply, InnerProductSpace.toDual_apply_apply,
        smul_eq_mul, hD_apply]
      rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
        real_inner_comm (x := z.ofLp.1 - z.ofLp.2) (y := h.ofLp.1 - h.ofLp.2),
        inner_sub_right, real_inner_smul_left, inner_neg_left, real_inner_smul_left]; ring
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have hhess_φ : ∀ z w : E2, TauCeti.hessianOperator φ z w =
      WithLp.toLp 2 (α • ((WithLp.ofLp w).1 - (WithLp.ofLp w).2),
        -(α • ((WithLp.ofLp w).1 - (WithLp.ofLp w).2))) := fun z w ↦ by
    set H : E2 →L[ℝ] E2 :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.toContinuousLinearMap.comp
        ((α • D).prod (-(α • D)))
    have hEq : ∇ φ = H := funext fun t ↦ hgrad_φ t
    rw [← TauCeti.fderiv_gradient, hEq, H.fderiv]; rfl
  have hmax' : IsLocalMaxOn (fun z : E2 ↦ u (WithLp.ofLp z).1 + (-v) (WithLp.ofLp z).2 - φ z)
      {z | (WithLp.ofLp z).1 ∈ Ω₁ ∧ (WithLp.ofLp z).2 ∈ Ω₂} (WithLp.toLp 2 (x₀, y₀)) := by
    have hlim_ofLp : Tendsto (WithLp.ofLp : E2 → E × E)
        (𝓝 (WithLp.toLp 2 (x₀, y₀))) (𝓝 (x₀, y₀)) := (WithLp.prod_continuous_ofLp 2 E E).tendsto _
    have hlim := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hlim_ofLp.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall
        (s := {z : E2 | (WithLp.ofLp z).1 ∈ Ω₁ ∧ (WithLp.ofLp z).2 ∈ Ω₂})
        fun _ (hz : _ ∈ Ω₁ ∧ _ ∈ Ω₂) ↦ Set.mk_mem_prod hz.1 hz.2)
    exact (hlim.eventually hmax).mono fun z hz ↦ by
      simpa only [hφ_eq, Pi.neg_apply, ← sub_eq_add_neg] using hz
  obtain ⟨X, Y', hX_symm, _, hX_cl, hY'_cl, _, hhi⟩ := crandallIshii_two_usc hΩ₁ hΩ₂ hx₀ hy₀
    hu (upperSemicontinuousOn_neg_iff.mpr hv) (hφ_cd.contDiffAt.of_le (by simp)) hmax'
    (by positivity : (0 : ℝ) < (2 * α)⁻¹)
  rw [hgrad_φ] at hX_cl hY'_cl; set Y := -Y'
  have hY_cl : (α • (x₀ - y₀), Y) ∈ TauCeti.PDE.closedLowerSemijet Ω₂ v y₀ := by
    rw [TauCeti.PDE.mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet]
    simpa only [Y, neg_neg] using hY'_cl
  have hbound : ∀ ξ η : E, ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ≤ 2 * α * ‖ξ - η‖ ^ 2 := fun ξ η ↦ by
    have h1 := hhi ξ η; rw [hhess_φ, WithLp.prod_inner_apply, WithLp.prod_norm_sq_eq_of_L2] at h1
    change ⟪X ξ, ξ⟫_ℝ + ⟪Y' η, η⟫_ℝ ≤ (⟪α • (ξ - η), ξ⟫_ℝ + ⟪-(α • (ξ - η)), η⟫_ℝ) +
      (2 * α)⁻¹ * (‖α • (ξ - η)‖ ^ 2 + ‖-(α • (ξ - η))‖ ^ 2) at h1
    have h2 : ⟪α • (ξ - η), ξ⟫_ℝ + ⟪-(α • (ξ - η)), η⟫_ℝ = α * ‖ξ - η‖ ^ 2 := by
      rw [inner_neg_left, real_inner_smul_left, real_inner_smul_left,
        ← real_inner_self_eq_norm_sq, inner_sub_right]; ring
    have h3 : ‖α • (ξ - η)‖ ^ 2 + ‖-(α • (ξ - η))‖ ^ 2 = 2 * α ^ 2 * ‖ξ - η‖ ^ 2 := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hα.le, mul_pow]; ring
    have h4 : (2 * α)⁻¹ * (2 * α ^ 2 * ‖ξ - η‖ ^ 2) = α * ‖ξ - η‖ ^ 2 := by field_simp [hα.ne']
    have hY' : ⟪Y' η, η⟫_ℝ = -⟪Y η, η⟫_ℝ := by simp [Y, inner_neg_left]
    rw [h2, h3, h4, hY'] at h1; linarith
  exact ⟨X, Y, hX_symm, (TauCeti.PDE.mem_closedLowerSemijet_iff.mp hY_cl).2.1, hX_cl, hY_cl,
    fun ξ ↦ by have hdiag := hbound ξ ξ; simp at hdiag; linarith, hbound⟩

end TwoFunctionCrandallIshii

/-! ### Section 5: Comparison Principles and Classical Barrier Comparisons -/

section ComparisonPrinciples

private lemma exists_doubling_semijets_of_gt {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {u v : EuclideanSpace ℝ ι → ℝ} (hu : UpperSemicontinuousOn u (closure Ω))
    (hv : LowerSemicontinuousOn v (closure Ω)) (hbdry : ∀ x ∈ frontier Ω, u x ≤ v x)
    (hgt : ∃ z ∈ closure Ω, v z < u z) :
    ∃ (xHat : EuclideanSpace ℝ ι) (M : ℝ) (xs ys ps : ℕ → EuclideanSpace ℝ ι)
      (Xs Ys : ℕ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι),
      xHat ∈ Ω ∧ 0 < M ∧ Tendsto xs atTop (𝓝 xHat) ∧ Tendsto ys atTop (𝓝 xHat) ∧
      ∀ k, xs k ∈ Ω ∧ ys k ∈ Ω ∧ M ≤ u (xs k) - v (ys k) ∧
        (ps k, Xs k) ∈ TauCeti.PDE.closedUpperSemijet Ω u (xs k) ∧
        (ps k, Ys k) ∈ TauCeti.PDE.closedLowerSemijet Ω v (ys k) ∧
        ∀ ξ, ⟪Xs k ξ, ξ⟫_ℝ ≤ ⟪Ys k ξ, ξ⟫_ℝ := by
  classical
  let E := EuclideanSpace ℝ ι
  have hK_comp : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  obtain ⟨z₁, hz₁K, hz₁_gt⟩ := hgt
  obtain ⟨z₀, hz₀K, hz₀_max⟩ := (usc_sub_lsc hu hv).exists_isMaxOn ⟨z₁, hz₁K⟩ hK_comp
  set M : ℝ := u z₀ - v z₀; have hM : 0 < M := lt_of_lt_of_le (sub_pos.mpr hz₁_gt) (hz₀_max hz₁K)
  obtain ⟨Cu, hCu⟩ := hu.exists_isMaxOn ⟨z₀, hz₀K⟩ hK_comp
  obtain ⟨Cv, hCv⟩ := hv.exists_isMinOn ⟨z₀, hz₀K⟩ hK_comp
  have hstep : ∀ n : ℕ, ∃ z ∈ closure Ω ×ˢ closure Ω, ∀ w ∈ closure Ω ×ˢ closure Ω,
      u w.1 - v w.2 - (((n : ℝ) + 1) / 2) * ‖w.1 - w.2‖ ^ 2 ≤
        u z.1 - v z.2 - (((n : ℝ) + 1) / 2) * ‖z.1 - z.2‖ ^ 2 := fun n ↦ by
    have h1 := hu.comp continuous_fst.continuousOn (t := closure Ω ×ˢ closure Ω)
      fun _ (hw : _ ∈ closure Ω ×ˢ closure Ω) ↦ hw.1
    have h2 := hv.comp continuous_snd.continuousOn (t := closure Ω ×ˢ closure Ω)
      fun _ (hw : _ ∈ closure Ω ×ˢ closure Ω) ↦ hw.2
    have h3 : Continuous (fun w : E × E ↦ (((n : ℝ) + 1) / 2) * ‖w.1 - w.2‖ ^ 2) := by fun_prop
    exact (usc_sub_lsc (usc_sub_lsc h1 h2) h3.continuousOn.lowerSemicontinuousOn).exists_isMaxOn
      ⟨(z₀, z₀), Set.mk_mem_prod hz₀K hz₀K⟩ (hK_comp.prod hK_comp)
  choose zs hzsK hzs_max using hstep
  have hM_le : ∀ n,
      M ≤ u (zs n).1 - v (zs n).2 - (((n : ℝ) + 1) / 2) * ‖(zs n).1 - (zs n).2‖ ^ 2 :=
    fun n ↦ by simpa [M] using hzs_max n (z₀, z₀) ⟨hz₀K, hz₀K⟩
  have hdiff_lim : Tendsto (fun n ↦ ‖(zs n).1 - (zs n).2‖) atTop (𝓝 0) := by
    set C : ℝ := 2 * (u Cu - v Cv - M)
    have hsq0 : Tendsto (fun n ↦ ‖(zs n).1 - (zs n).2‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _)
        (g := fun n : ℕ ↦ C / ((n : ℝ) + 1)) (fun n ↦ ?_) ?_
      · have h1 := hM_le n; have h2 : u (zs n).1 ≤ u Cu := hCu.2 (hzsK n).1
        have h3 : v Cv ≤ v (zs n).2 := hCv.2 (hzsK n).2
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have h4 : (((n : ℝ) + 1) / 2) * ‖(zs n).1 - (zs n).2‖ ^ 2 ≤ u Cu - v Cv - M := by linarith
        dsimp [C]; linarith
      · have hlim_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := C)).mul hlim_inv
    simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsq0 |>.congr
      fun n ↦ Real.sqrt_sq (norm_nonneg _)
  obtain ⟨xHat, hxHatK, φ, hφ, hx_lim⟩ := hK_comp.tendsto_subseq (fun n ↦ (hzsK n).1)
  have hy_lim : Tendsto (fun n ↦ (zs (φ n)).2) atTop (𝓝 xHat) := by
    simpa only [sub_zero, Function.comp_apply, sub_sub_cancel] using hx_lim.sub
      (tendsto_zero_iff_norm_tendsto_zero.mpr (hdiff_lim.comp hφ.tendsto_atTop))
  have hxHat_gt : M ≤ u xHat - v xHat := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, hn1, hn2⟩ := (((tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_lim
      (.of_forall fun n ↦ (hzsK (φ n)).1)).eventually
        (hu xHat hxHatK (u xHat + ε / 2) (by linarith))).and
      ((tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_lim
        (.of_forall fun n ↦ (hzsK (φ n)).2)).eventually
        (hv xHat hxHatK (v xHat - ε / 2) (by linarith)))).exists
    have hnn : 0 ≤ (((φ n : ℝ) + 1) / 2) * ‖(zs (φ n)).1 - (zs (φ n)).2‖ ^ 2 := by positivity
    have h1 : u (zs (φ n)).1 < u xHat + ε / 2 := hn1
    have h2 : v xHat - ε / 2 < v (zs (φ n)).2 := hn2
    linarith [hM_le (φ n)]
  have hxHat_Ω : xHat ∈ Ω := by
    by_contra hnot; linarith [hbdry xHat ⟨hxHatK, by rwa [hΩ_open.interior_eq]⟩]
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hx_lim.eventually (hΩ_open.mem_nhds hxHat_Ω)).and
      (hy_lim.eventually (hΩ_open.mem_nhds hxHat_Ω)))
  set idx : ℕ → ℕ := fun k ↦ φ (k + N)
  have hxs_Ω : ∀ k, (zs (idx k)).1 ∈ Ω := fun k ↦ (hN (k + N) (Nat.le_add_left N k)).1
  have hys_Ω : ∀ k, (zs (idx k)).2 ∈ Ω := fun k ↦ (hN (k + N) (Nat.le_add_left N k)).2
  have hci : ∀ k, ∃ X Y : E →L[ℝ] E,
      ((((idx k : ℝ) + 1) • ((zs (idx k)).1 - (zs (idx k)).2), X) ∈
        TauCeti.PDE.closedUpperSemijet Ω u (zs (idx k)).1) ∧
      ((((idx k : ℝ) + 1) • ((zs (idx k)).1 - (zs (idx k)).2), Y) ∈
        TauCeti.PDE.closedLowerSemijet Ω v (zs (idx k)).2) ∧
      ∀ ξ, ⟪X ξ, ξ⟫_ℝ ≤ ⟪Y ξ, ξ⟫_ℝ := fun k ↦ by
    obtain ⟨X, Y, _, _, hX, hY, hle, _⟩ := crandallIshii_quadratic_usc_lsc hΩ_open hΩ_open
      (hxs_Ω k) (hys_Ω k) (hu.mono subset_closure) (hv.mono subset_closure)
      (by positivity : (0 : ℝ) < (idx k : ℝ) + 1)
      (eventually_nhdsWithin_of_forall fun w hw ↦
        hzs_max (idx k) w ⟨subset_closure hw.1, subset_closure hw.2⟩)
    exact ⟨X, Y, hX, hY, hle⟩
  choose Xs Ys hXs hYs hXY using hci
  refine ⟨xHat, M, fun k ↦ (zs (idx k)).1, fun k ↦ (zs (idx k)).2,
    fun k ↦ ((idx k : ℝ) + 1) • ((zs (idx k)).1 - (zs (idx k)).2), Xs, Ys,
    hxHat_Ω, hM, hx_lim.comp (tendsto_add_atTop_nat N), hy_lim.comp (tendsto_add_atTop_nat N),
    fun k ↦ ⟨hxs_Ω k, hys_Ω k, ?_, hXs k, hYs k, hXY k⟩⟩
  have hnn : 0 ≤ (((idx k : ℝ) + 1) / 2) * ‖(zs (idx k)).1 - (zs (idx k)).2‖ ^ 2 := by positivity
  linarith [hM_le (idx k)]

/-- **Comparison principle for proper degenerate elliptic equations** on bounded open
`Ω ⊆ EuclideanSpace ℝ ι`. -/
theorem comparison_of_proper_elliptic {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {G : EuclideanSpace ℝ ι → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) → ℝ}
    (hG_cont : Continuous (Function.uncurry G))
    (hG_ell : TauCeti.PDE.IsDegenerateElliptic (fun (_ : EuclideanSpace ℝ ι) (_ : ℝ) p X ↦ G p X))
    {γ : ℝ} (hγ : 0 < γ) {f : EuclideanSpace ℝ ι → ℝ} (hf : ContinuousOn f Ω)
    {u v : EuclideanSpace ℝ ι → ℝ} (hu_usc : UpperSemicontinuousOn u (closure Ω))
    (hv_lsc : LowerSemicontinuousOn v (closure Ω))
    (hu_sub : IsSubsolutionOn Ω (fun x r p X ↦ G p X + γ * r - f x) u)
    (hv_sup : IsSupersolutionOn Ω (fun x r p X ↦ G p X + γ * r - f x) v)
    (hbdry : ∀ x ∈ frontier Ω, u x ≤ v x) : ∀ x ∈ closure Ω, u x ≤ v x := by
  by_contra hnot; push Not at hnot
  obtain ⟨xHat, M, xs, ys, ps, Xs, Ys, hxHat, hM, hxs_lim, hys_lim, hk⟩ :=
    exists_doubling_semijets_of_gt hΩ_open hΩ_bdd hu_usc hv_lsc hbdry hnot
  have hF_cont := continuousOn_proper_op γ hG_cont hf
  have hsub_cl := (isSubsolutionOn_iff_closedUpperSemijet hF_cont).mp hu_sub
  have hsup_cl := (isSupersolutionOn_iff_closedLowerSemijet hF_cont).mp hv_sup
  have hineq : ∀ k, γ * M ≤ f (xs k) - f (ys k) := fun k ↦ by
    obtain ⟨hxk, hyk, hM_k, hXk, hYk, hXYk⟩ := hk k
    have h1 := hsub_cl (xs k) hxk (ps k) (Xs k) hXk
    have h2 := hsup_cl (ys k) hyk (ps k) (Ys k) hYk
    have h3 : G (ps k) (Ys k) ≤ G (ps k) (Xs k) :=
      TauCeti.PDE.isDegenerateElliptic_iff.mp hG_ell xHat 0 (ps k) (Xs k) (Ys k)
        (TauCeti.PDE.mem_closedUpperSemijet_iff.mp hXk).2.1
        (TauCeti.PDE.mem_closedLowerSemijet_iff.mp hYk).2.1 hXYk
    have h4 : γ * M ≤ γ * (u (xs k) - v (ys k)) := mul_le_mul_of_nonneg_left hM_k hγ.le
    linarith
  have hlim0 : Tendsto (fun k ↦ f (xs k) - f (ys k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using
      (((hf xHat hxHat).continuousAt (hΩ_open.mem_nhds hxHat)).tendsto.comp hxs_lim).sub
        (((hf xHat hxHat).continuousAt (hΩ_open.mem_nhds hxHat)).tendsto.comp hys_lim)
  linarith [ge_of_tendsto hlim0 (.of_forall hineq), mul_pos hγ hM]

/-- **Comparison principle with strict subsolution** (without zero-th order term) on bounded
open `Ω ⊆ EuclideanSpace ℝ ι`. -/
theorem comparison_of_strict_subsolution {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {G : EuclideanSpace ℝ ι → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) → ℝ}
    (hG_cont : Continuous (Function.uncurry G))
    (hG_ell : TauCeti.PDE.IsDegenerateElliptic (fun (_ : EuclideanSpace ℝ ι) (_ : ℝ) p X ↦ G p X))
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContinuousOn f Ω) {η : ℝ} (hη : 0 < η)
    {u v : EuclideanSpace ℝ ι → ℝ} (hu_usc : UpperSemicontinuousOn u (closure Ω))
    (hv_lsc : LowerSemicontinuousOn v (closure Ω))
    (hu_sub : IsSubsolutionOn Ω (fun x _ p X ↦ G p X - f x + η) u)
    (hv_sup : IsSupersolutionOn Ω (fun x _ p X ↦ G p X - f x) v)
    (hbdry : ∀ x ∈ frontier Ω, u x ≤ v x) : ∀ x ∈ closure Ω, u x ≤ v x := by
  by_contra hnot; push Not at hnot
  obtain ⟨xHat, _, xs, ys, ps, Xs, Ys, hxHat, _, hxs_lim, hys_lim, hk⟩ :=
    exists_doubling_semijets_of_gt hΩ_open hΩ_bdd hu_usc hv_lsc hbdry hnot
  have hF0_cont : ContinuousOn (fun q : EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι ×
      (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) ↦ G q.2.2.1 q.2.2.2 - f q.1)
      (Ω ×ˢ Set.univ) :=
    (hG_cont.comp (continuous_snd.comp continuous_snd)).continuousOn.sub
      (hf.comp continuous_fst.continuousOn fun _ hq ↦ hq.1)
  have hsub_cl :=
    (isSubsolutionOn_iff_closedUpperSemijet (hF0_cont.add continuousOn_const)).mp hu_sub
  have hsup_cl := (isSupersolutionOn_iff_closedLowerSemijet hF0_cont).mp hv_sup
  have hineq : ∀ k, η ≤ f (xs k) - f (ys k) := fun k ↦ by
    obtain ⟨hxk, hyk, _, hXk, hYk, hXYk⟩ := hk k
    have h1 := hsub_cl (xs k) hxk (ps k) (Xs k) hXk
    have h2 := hsup_cl (ys k) hyk (ps k) (Ys k) hYk
    have h3 : G (ps k) (Ys k) ≤ G (ps k) (Xs k) :=
      TauCeti.PDE.isDegenerateElliptic_iff.mp hG_ell xHat 0 (ps k) (Xs k) (Ys k)
        (TauCeti.PDE.mem_closedUpperSemijet_iff.mp hXk).2.1
        (TauCeti.PDE.mem_closedLowerSemijet_iff.mp hYk).2.1 hXYk
    linarith
  have hlim0 : Tendsto (fun k ↦ f (xs k) - f (ys k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using
      (((hf xHat hxHat).continuousAt (hΩ_open.mem_nhds hxHat)).tendsto.comp hxs_lim).sub
        (((hf xHat hxHat).continuousAt (hΩ_open.mem_nhds hxHat)).tendsto.comp hys_lim)
  linarith [ge_of_tendsto hlim0 (.of_forall hineq)]

/-- **Elementary comparison against a strict classical supersolution** on an arbitrary real
Hilbert space. -/
theorem le_of_strict_classical_supersolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hK_comp : IsCompact (closure Ω)) {F : E → ℝ → E → (E →L[ℝ] E) → ℝ}
    (hF_proper : ∀ x ∈ Ω, ∀ r₁ r₂ p X, r₁ ≤ r₂ → F x r₁ p X ≤ F x r₂ p X)
    {u φ : E → ℝ} (hu_usc : UpperSemicontinuousOn u (closure Ω))
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ_c2 : ContDiffOn ℝ 2 φ Ω)
    (hu_sub : IsSubsolutionOn Ω F u)
    (hφ_strict : ∀ x ∈ Ω, 0 < F x (φ x) (∇ φ x) (TauCeti.hessianOperator φ x))
    (hbdry : ∀ x ∈ frontier Ω, u x ≤ φ x) : ∀ x ∈ closure Ω, u x ≤ φ x := by
  by_contra hnot; push Not at hnot; obtain ⟨z₁, hz₁K, hz₁_gt⟩ := hnot
  obtain ⟨x₀, hx₀K, hx₀_max⟩ :=
    (usc_sub_lsc hu_usc hφ_cont.lowerSemicontinuousOn).exists_isMaxOn ⟨z₁, hz₁K⟩ hK_comp
  set c : ℝ := u x₀ - φ x₀; have hc : 0 < c := lt_of_lt_of_le (sub_pos.mpr hz₁_gt) (hx₀_max hz₁K)
  have hx₀_Ω : x₀ ∈ Ω := by
    by_contra hnotΩ; linarith [hbdry x₀ ⟨hx₀K, by rwa [hΩ_open.interior_eq]⟩]
  have hres := hu_sub x₀ hx₀_Ω (fun y ↦ φ y + c)
    ((hφ_c2.contDiffAt (hΩ_open.mem_nhds hx₀_Ω)).add contDiffAt_const)
    (TauCeti.PDE.touchesFromAboveOn_iff.mpr ⟨hx₀_Ω, by dsimp [c]; ring,
      eventually_nhdsWithin_of_forall fun y hy ↦ by
        have hle : u y - φ y ≤ c := hx₀_max (subset_closure hy); linarith⟩)
  rw [gradient_add_const, hessianOperator_add_const] at hres
  have hprop := hF_proper x₀ hx₀_Ω (φ x₀) (u x₀) (∇ φ x₀) (TauCeti.hessianOperator φ x₀)
    (by dsimp [c] at hc; linarith)
  linarith [hφ_strict x₀ hx₀_Ω]

/-- **Elementary comparison against a strict classical subsolution** on an arbitrary real
Hilbert space (exact dual of `le_of_strict_classical_supersolution`). -/
theorem ge_of_strict_classical_subsolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hK_comp : IsCompact (closure Ω)) {F : E → ℝ → E → (E →L[ℝ] E) → ℝ}
    (hF_proper : ∀ x ∈ Ω, ∀ r₁ r₂ p X, r₁ ≤ r₂ → F x r₁ p X ≤ F x r₂ p X)
    {v φ : E → ℝ} (hv_lsc : LowerSemicontinuousOn v (closure Ω))
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ_c2 : ContDiffOn ℝ 2 φ Ω)
    (hv_sup : IsSupersolutionOn Ω F v)
    (hφ_strict : ∀ x ∈ Ω, F x (φ x) (∇ φ x) (TauCeti.hessianOperator φ x) < 0)
    (hbdry : ∀ x ∈ frontier Ω, φ x ≤ v x) : ∀ x ∈ closure Ω, φ x ≤ v x := fun x hx ↦
  neg_le_neg_iff.mp (le_of_strict_classical_supersolution hΩ_open hK_comp
    (F := fun x r p X ↦ -F x (-r) (-p) (-X))
    (fun x hx r₁ r₂ p X hle ↦ neg_le_neg (hF_proper x hx (-r₂) (-r₁) (-p) (-X) (neg_le_neg hle)))
    (upperSemicontinuousOn_neg_iff.mpr hv_lsc) hφ_cont.neg hφ_c2.neg
    (isSupersolutionOn_iff_isSubsolutionOn_neg.mp hv_sup)
    (fun x hx ↦ by
      simpa only [Pi.neg_apply, TauCeti.gradient_neg, hessianOperator_neg, neg_neg, neg_pos] using
        hφ_strict x hx)
    (fun x hx ↦ neg_le_neg (hbdry x hx)) x hx)

end ComparisonPrinciples

end Viscosity
