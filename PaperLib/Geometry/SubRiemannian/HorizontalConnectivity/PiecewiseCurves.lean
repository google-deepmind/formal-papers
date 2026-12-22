module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import PaperLib.Geometry.SubRiemannian.HorizontalDistribution

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Piecewise Horizontal Curves in Open Domains

Piecewise-`C¹` horizontal step and joinability relations on open subsets `U ⊆ E` of a real normed
space `E` equipped with a subspace distribution `D : E → Submodule ℝ E`:

- `Manifold.HorizontalCurveStepIn`: elementary `C¹` horizontal curves on `[0, 1]` inside `U`.
- `Manifold.PiecewiseHorizontalJoinedIn`: reflexive–transitive closure of elementary steps in `U`,
  equivalence relation on `U`, monotonicity under enlarging `U` or `D`, and smooth pushforwards.
- `Manifold.openSubmanifoldDistribution` and
  `Manifold.carnotCaratheodoryEDist_lt_top_of_piecewiseHorizontalJoinedIn`: bridge to finite
  Carnot–Carathéodory extended distance `Manifold.carnotCaratheodoryEDist` on the open Riemannian
  submanifold `TopologicalSpace.Opens.mk U hU` when `E` is an inner product space.

## Main declarations

- `Manifold.HorizontalCurveStepIn`, `Manifold.horizontalCurveStepIn_def`,
  `Manifold.horizontalCurveStepIn_iff`.
- `Manifold.PiecewiseHorizontalJoinedIn`, `Manifold.piecewiseHorizontalJoinedIn_def`,
  `Manifold.piecewiseHorizontalJoinedIn_iff`, `Manifold.PiecewiseHorizontalJoinedIn.equivalence`,
  `Manifold.PiecewiseHorizontalJoinedIn.mono`, `Manifold.PiecewiseHorizontalJoinedIn.comp`,
  `Manifold.PiecewiseHorizontalJoinedIn.comp_contDiff`.
- `Manifold.openSubmanifoldDistribution`, `Manifold.openSubmanifoldDistribution_def`,
  `Manifold.mem_openSubmanifoldDistribution_iff`,
  `Manifold.carnotCaratheodoryEDist_lt_top_of_piecewiseHorizontalJoinedIn`.

## References

* Der-Chen Chang, Ophir Frieder, Chi-Feng Hung, Hao-Ren Yao, *The Analysis from Nonlinear
  Distance Metric to Kernel-based Drug Prescription Prediction System*, arXiv:2102.02446 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal TauCeti

namespace Manifold

section PiecewiseHorizontalCurves

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {U U' : Set E} {V : Set F} {D D' : E → Submodule ℝ E}
  {p q r : E}

/-- An elementary `C¹` horizontal step in `U` for `D`: there exists a `C¹` curve `γ : ℝ → E`
joining `p` to `q` inside `U` that is horizontal on `[0, 1]` in the sense of
`Manifold.IsHorizontalCurveOn`. -/
@[expose] def HorizontalCurveStepIn (U : Set E) (D : E → Submodule ℝ E) (p q : E) : Prop :=
  ∃ γ : ℝ → E, ContDiff ℝ 1 γ ∧ γ 0 = p ∧ γ 1 = q ∧
    MapsTo γ (Icc 0 1) U ∧ IsHorizontalCurveOn 𝓘(ℝ, E) D γ (Icc 0 1)

/-- Unfolding equivalence for `Manifold.HorizontalCurveStepIn` in terms of `IsHorizontalCurveOn`. -/
lemma horizontalCurveStepIn_iff_isHorizontalCurveOn :
    HorizontalCurveStepIn U D p q ↔
      ∃ γ : ℝ → E, ContDiff ℝ 1 γ ∧ γ 0 = p ∧ γ 1 = q ∧
        MapsTo γ (Icc 0 1) U ∧ IsHorizontalCurveOn 𝓘(ℝ, E) D γ (Icc 0 1) :=
  Iff.rfl

/-- Unfolding equivalence for `Manifold.HorizontalCurveStepIn`. -/
@[grind =]
lemma horizontalCurveStepIn_iff :
    HorizontalCurveStepIn U D p q ↔
      ∃ γ : ℝ → E, ContDiff ℝ 1 γ ∧ γ 0 = p ∧ γ 1 = q ∧
        MapsTo γ (Icc 0 1) U ∧ ∀ t ∈ Icc (0 : ℝ) 1, deriv γ t ∈ D (γ t) := by
  refine exists_congr fun γ ↦ and_congr_right fun hγ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact isHorizontalCurveOn_model_iff_deriv (uniqueDiffOn_Icc zero_lt_one)
    fun t _ ↦ hγ.differentiable one_ne_zero t

/-- Definitional unfolding of `Manifold.HorizontalCurveStepIn`. -/
lemma horizontalCurveStepIn_def (U : Set E) (D : E → Submodule ℝ E) (p q : E) :
    HorizontalCurveStepIn U D p q =
      (∃ γ : ℝ → E, ContDiff ℝ 1 γ ∧ γ 0 = p ∧ γ 1 = q ∧
        MapsTo γ (Icc 0 1) U ∧ ∀ t ∈ Icc (0 : ℝ) 1, deriv γ t ∈ D (γ t)) :=
  propext horizontalCurveStepIn_iff

/-- The starting point of an elementary horizontal step in `U` belongs to `U`. -/
theorem HorizontalCurveStepIn.mem_left (hpq : HorizontalCurveStepIn U D p q) : p ∈ U := by
  obtain ⟨γ, _, rfl, _, hmaps, _⟩ := hpq
  exact hmaps (left_mem_Icc.2 zero_le_one)

/-- The endpoint of an elementary horizontal step in `U` belongs to `U`. -/
theorem HorizontalCurveStepIn.mem_right (hpq : HorizontalCurveStepIn U D p q) : q ∈ U := by
  obtain ⟨γ, _, _, rfl, hmaps, _⟩ := hpq
  exact hmaps (right_mem_Icc.2 zero_le_one)

/-- Every point of `U` is joined to itself by a constant elementary horizontal step. -/
theorem HorizontalCurveStepIn.refl (hp : p ∈ U) : HorizontalCurveStepIn U D p p :=
  ⟨fun _ ↦ p, contDiff_const, rfl, rfl, fun _ _ ↦ hp, isHorizontalCurveOn_const p (Icc 0 1)⟩

/-- Reversing time reverses an elementary `C¹` horizontal step in `U`. -/
theorem HorizontalCurveStepIn.symm (hpq : HorizontalCurveStepIn U D p q) :
    HorizontalCurveStepIn U D q p := by
  obtain ⟨γ, hγ, h0, h1, hmaps, hhor⟩ := hpq
  let φ : ℝ → ℝ := fun t ↦ 1 - t
  have hφ : ContDiff ℝ 1 φ := contDiff_const.sub contDiff_id
  refine ⟨γ ∘ φ, hγ.comp hφ, by simp [φ, h1], by simp [φ, h0],
    fun t ht ↦ hmaps ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
  exact hhor.comp ((hγ.contMDiff.mdifferentiable one_ne_zero).mdifferentiableOn)
    (hφ.differentiable one_ne_zero).differentiableOn
    fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- Enlarging `U` or `D` preserves elementary horizontal steps. -/
theorem HorizontalCurveStepIn.mono (hU : U ⊆ U') (hD : ∀ x ∈ U, D x ≤ D' x)
    (hpq : HorizontalCurveStepIn U D p q) : HorizontalCurveStepIn U' D' p q := by
  rw [horizontalCurveStepIn_iff] at hpq ⊢
  obtain ⟨γ, hγ, h0, h1, hmaps, hhor⟩ := hpq
  exact ⟨γ, hγ, h0, h1, hmaps.mono_right hU, fun t ht ↦ hD (γ t) (hmaps ht) (hhor t ht)⟩

/-- Smooth pushforward of an elementary horizontal step along a `C¹` map on an open domain `U`. -/
theorem HorizontalCurveStepIn.comp (hU : IsOpen U) {D' : F → Submodule ℝ F}
    {f : E → F} (hf : ContDiffOn ℝ 1 f U) (hmaps : MapsTo f U V)
    (hfD : ∀ x ∈ U, (D x).map (fderiv ℝ f x).toLinearMap ≤ D' (f x))
    (hpq : HorizontalCurveStepIn U D p q) :
    HorizontalCurveStepIn V D' (f p) (f q) := by
  rw [horizontalCurveStepIn_iff] at hpq ⊢
  obtain ⟨γ, hγ, h0, h1, hγmaps, hhor⟩ := hpq
  let τ : ℝ → ℝ := fun t ↦ Real.smoothTransition (3 * t - 1)
  have hτ : ContDiff ℝ 1 τ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hτ_mem : ∀ t : ℝ, τ t ∈ Icc (0 : ℝ) 1 := fun t ↦
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hγτ_maps : ∀ t : ℝ, γ (τ t) ∈ U := fun t ↦ hγmaps (hτ_mem t)
  refine ⟨f ∘ γ ∘ τ, hf.comp_contDiff (hγ.comp hτ) hγτ_maps, ?_, ?_,
    fun t _ ↦ hmaps (hγτ_maps t), fun t _ ↦ ?_⟩
  · have hτ0 : τ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    rw [Function.comp_apply, Function.comp_apply, hτ0, h0]
  · have hτ1 : τ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    rw [Function.comp_apply, Function.comp_apply, hτ1, h1]
  · have hfd : DifferentiableAt ℝ f (γ (τ t)) :=
      (hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hγτ_maps t))
    have hγd : DifferentiableAt ℝ (γ ∘ τ) t := (hγ.comp hτ).differentiable one_ne_zero t
    have hderiv_comp : deriv (f ∘ γ ∘ τ) t = fderiv ℝ f (γ (τ t)) (deriv (γ ∘ τ) t) :=
      (hfd.hasFDerivAt.comp_hasDerivAt t hγd.hasDerivAt).deriv
    have hderiv_γτ : deriv (γ ∘ τ) t = deriv τ t • deriv γ (τ t) :=
      ((hγ.differentiable one_ne_zero (τ t)).hasDerivAt.scomp t
        (hτ.differentiable one_ne_zero t).hasDerivAt).deriv
    rw [Function.comp_apply, Function.comp_apply, hderiv_comp, hderiv_γτ]
    exact hfD (γ (τ t)) (hγτ_maps t)
      (Submodule.mem_map_of_mem ((D (γ (τ t))).smul_mem _ (hhor (τ t) (hτ_mem t))))

/-- Smooth pushforward of an elementary horizontal step along a globally `C¹` map. -/
theorem HorizontalCurveStepIn.comp_contDiff {D' : F → Submodule ℝ F}
    {f : E → F} (hf : ContDiff ℝ 1 f) (hmaps : MapsTo f U V)
    (hfD : ∀ x ∈ U, (D x).map (fderiv ℝ f x).toLinearMap ≤ D' (f x))
    (hpq : HorizontalCurveStepIn U D p q) :
    HorizontalCurveStepIn V D' (f p) (f q) := by
  rw [horizontalCurveStepIn_iff] at hpq ⊢
  obtain ⟨γ, hγ, h0, h1, hγmaps, hhor⟩ := hpq
  refine ⟨f ∘ γ, hf.comp hγ, by simp [h0], by simp [h1], hmaps.comp hγmaps, fun t ht ↦ ?_⟩
  have hd : deriv (f ∘ γ) t = fderiv ℝ f (γ t) (deriv γ t) :=
    ((hf.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t
      (hγ.differentiable one_ne_zero t).hasDerivAt).deriv
  rw [Function.comp_apply, hd]
  exact hfD (γ t) (hγmaps ht) (Submodule.mem_map_of_mem (hhor t ht))

/-- Two points `p, q ∈ U` are piecewise-`C¹` horizontally joined in `U` for `D` if `p ∈ U` and
`(p, q)` lies in the reflexive–transitive closure of `HorizontalCurveStepIn U D`. -/
@[expose] def PiecewiseHorizontalJoinedIn (U : Set E) (D : E → Submodule ℝ E) (p q : E) : Prop :=
  p ∈ U ∧ Relation.ReflTransGen (HorizontalCurveStepIn U D) p q

/-- Definitional unfolding of `Manifold.PiecewiseHorizontalJoinedIn`. -/
lemma piecewiseHorizontalJoinedIn_def (U : Set E) (D : E → Submodule ℝ E) (p q : E) :
    PiecewiseHorizontalJoinedIn U D p q =
      (p ∈ U ∧ Relation.ReflTransGen (HorizontalCurveStepIn U D) p q) :=
  rfl

/-- Unfolding equivalence for `Manifold.PiecewiseHorizontalJoinedIn`. -/
@[grind =]
lemma piecewiseHorizontalJoinedIn_iff :
    PiecewiseHorizontalJoinedIn U D p q ↔
      p ∈ U ∧ Relation.ReflTransGen (HorizontalCurveStepIn U D) p q :=
  Iff.rfl

/-- Every elementary horizontal step in `U` gives a piecewise-`C¹` horizontal join in `U`. -/
theorem HorizontalCurveStepIn.piecewiseHorizontalJoinedIn (hpq : HorizontalCurveStepIn U D p q) :
    PiecewiseHorizontalJoinedIn U D p q :=
  ⟨hpq.mem_left, Relation.ReflTransGen.single hpq⟩

/-- The starting point of a piecewise-`C¹` horizontal join in `U` belongs to `U`. -/
theorem PiecewiseHorizontalJoinedIn.mem_left (hpq : PiecewiseHorizontalJoinedIn U D p q) :
    p ∈ U :=
  hpq.1

/-- The endpoint of a piecewise-`C¹` horizontal join in `U` belongs to `U`. -/
theorem PiecewiseHorizontalJoinedIn.mem_right (hpq : PiecewiseHorizontalJoinedIn U D p q) :
    q ∈ U := by
  obtain ⟨hp, hchain⟩ := hpq
  induction hchain with
  | refl => exact hp
  | tail _ hbc _ => exact hbc.mem_right

/-- Reflexivity of `Manifold.PiecewiseHorizontalJoinedIn` on `U`. -/
@[simp]
theorem PiecewiseHorizontalJoinedIn.refl (hp : p ∈ U) : PiecewiseHorizontalJoinedIn U D p p :=
  ⟨hp, Relation.ReflTransGen.refl⟩

/-- Symmetry of `Manifold.PiecewiseHorizontalJoinedIn`. -/
theorem PiecewiseHorizontalJoinedIn.symm (hpq : PiecewiseHorizontalJoinedIn U D p q) :
    PiecewiseHorizontalJoinedIn U D q p := by
  refine ⟨hpq.mem_right, ?_⟩
  obtain ⟨_, hchain⟩ := hpq
  induction hchain with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact (Relation.ReflTransGen.single hbc.symm).trans ih

/-- Transitivity of `Manifold.PiecewiseHorizontalJoinedIn`. -/
theorem PiecewiseHorizontalJoinedIn.trans (hpq : PiecewiseHorizontalJoinedIn U D p q)
    (hqr : PiecewiseHorizontalJoinedIn U D q r) : PiecewiseHorizontalJoinedIn U D p r :=
  ⟨hpq.1, hpq.2.trans hqr.2⟩

/-- On `U`, `PiecewiseHorizontalJoinedIn U D` is an equivalence relation. -/
theorem PiecewiseHorizontalJoinedIn.equivalence (U : Set E) (D : E → Submodule ℝ E) :
    Equivalence (fun x y : U ↦ PiecewiseHorizontalJoinedIn U D x y) where
  refl x := PiecewiseHorizontalJoinedIn.refl x.property
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- Monotonicity of `Manifold.PiecewiseHorizontalJoinedIn` under enlarging `U` or `D`. -/
theorem PiecewiseHorizontalJoinedIn.mono (hU : U ⊆ U') (hD : ∀ x ∈ U, D x ≤ D' x)
    (hpq : PiecewiseHorizontalJoinedIn U D p q) : PiecewiseHorizontalJoinedIn U' D' p q :=
  ⟨hU hpq.1, Relation.ReflTransGen.mono (fun _ _ h ↦ h.mono hU hD) _ _ hpq.2⟩

/-- Smooth pushforward of `PiecewiseHorizontalJoinedIn` along a `C¹` map on an open domain `U`. -/
theorem PiecewiseHorizontalJoinedIn.comp (hU : IsOpen U) {D' : F → Submodule ℝ F}
    {f : E → F} (hf : ContDiffOn ℝ 1 f U) (hmaps : MapsTo f U V)
    (hfD : ∀ x ∈ U, (D x).map (fderiv ℝ f x).toLinearMap ≤ D' (f x))
    (hpq : PiecewiseHorizontalJoinedIn U D p q) :
    PiecewiseHorizontalJoinedIn V D' (f p) (f q) := by
  refine ⟨hmaps hpq.1, ?_⟩
  obtain ⟨_, hchain⟩ := hpq
  induction hchain with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.trans (Relation.ReflTransGen.single (hbc.comp hU hf hmaps hfD))

/-- Smooth pushforward of `PiecewiseHorizontalJoinedIn` along a globally `C¹` map. -/
theorem PiecewiseHorizontalJoinedIn.comp_contDiff {D' : F → Submodule ℝ F}
    {f : E → F} (hf : ContDiff ℝ 1 f) (hmaps : MapsTo f U V)
    (hfD : ∀ x ∈ U, (D x).map (fderiv ℝ f x).toLinearMap ≤ D' (f x))
    (hpq : PiecewiseHorizontalJoinedIn U D p q) :
    PiecewiseHorizontalJoinedIn V D' (f p) (f q) := by
  refine ⟨hmaps hpq.1, ?_⟩
  obtain ⟨_, hchain⟩ := hpq
  induction hchain with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    exact ih.trans (Relation.ReflTransGen.single (hbc.comp_contDiff hf hmaps hfD))

/-- Restrict a subspace distribution `D : E → Submodule ℝ E` to the open submanifold
`TopologicalSpace.Opens.mk U hU`. -/
@[expose] noncomputable def openSubmanifoldDistribution {U : Set E} (hU : IsOpen U)
    (D : E → Submodule ℝ E) (x : TopologicalSpace.Opens.mk U hU) :
    Submodule ℝ (TangentSpace 𝓘(ℝ, E) x) :=
  (D (x : E)).comap ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : E)).toLinearMap.comp
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x).toLinearMap)

/-- Definitional unfolding of `Manifold.openSubmanifoldDistribution`. -/
lemma openSubmanifoldDistribution_def {U : Set E} (hU : IsOpen U) (D : E → Submodule ℝ E)
    (x : TopologicalSpace.Opens.mk U hU) :
    openSubmanifoldDistribution hU D x =
      (D (x : E)).comap ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : E)).toLinearMap.comp
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x).toLinearMap) :=
  rfl

/-- Membership characterization for `Manifold.openSubmanifoldDistribution`. -/
@[simp, grind =]
lemma mem_openSubmanifoldDistribution_iff {U : Set E} (hU : IsOpen U) (D : E → Submodule ℝ E)
    (x : TopologicalSpace.Opens.mk U hU) (v : TangentSpace 𝓘(ℝ, E) x) :
    v ∈ openSubmanifoldDistribution hU D x ↔
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : E)
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x v) ∈ D (x : E) :=
  Iff.rfl

end PiecewiseHorizontalCurves

section InnerProductBridge

private lemma carnotCaratheodoryEDist_lt_top_of_step
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {D : E → Submodule ℝ E}
    {p q : TopologicalSpace.Opens.mk U hU}
    (hpq : HorizontalCurveStepIn U D p q) :
    (let _ : Bundle.RiemannianBundle
        (fun x : TopologicalSpace.Opens.mk U hU ↦ TangentSpace 𝓘(ℝ, E) x) :=
      TauCeti.Manifold.instRiemannianBundleOpen ⟨U, hU⟩;
    carnotCaratheodoryEDist 𝓘(ℝ, E) (openSubmanifoldDistribution hU D) p q) < ⊤ := by
  dsimp only
  rw [horizontalCurveStepIn_iff] at hpq
  obtain ⟨γ, hγ, h0, h1, hmaps, hhor⟩ := hpq
  let τ : ℝ → ℝ := fun t ↦ Real.smoothTransition (3 * t - 1)
  have hτ : ContDiff ℝ 1 τ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hτ_mem : ∀ t : ℝ, τ t ∈ Icc (0 : ℝ) 1 := fun t ↦
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let η : ℝ → TopologicalSpace.Opens.mk U hU := fun t ↦ ⟨γ (τ t), hmaps (hτ_mem t)⟩
  have hval : (Subtype.val : TopologicalSpace.Opens.mk U hU → E) ∘ η = γ ∘ τ := rfl
  have hη_smooth : CMDiff 1 η :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff ⟨U, hU⟩ η).mp (hval ▸ (hγ.comp hτ).contMDiff)
  have hη_hor : IsHorizontalCurve 𝓘(ℝ, E) (openSubmanifoldDistribution hU D) η := by
    rw [isHorizontalCurve_iff]
    intro t
    rw [mem_openSubmanifoldDistribution_iff]
    have hcomp := mfderiv_comp t
      (contMDiff_subtypeVal.mdifferentiableAt (x := η t) one_ne_zero)
      ((hη_smooth t).mdifferentiableAt one_ne_zero)
    have hsub : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
        (Subtype.val : TopologicalSpace.Opens.mk U hU → E) (η t)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) η t 1) =
        TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) (η t)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) η t 1) := by
      rw [TauCeti.Manifold.mfderiv_subtype_val]
      rfl
    have hcomp1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (γ ∘ τ) t 1 =
        TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) (η t)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) η t 1) := by
      rw [← hval, hcomp, ContinuousLinearMap.comp_apply, hsub]
    rw [← hcomp1]
    have hmv : NormedSpace.fromTangentSpace (𝕜 := ℝ) ((η t : TopologicalSpace.Opens.mk U hU) : E)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (γ ∘ τ) t 1) = deriv (γ ∘ τ) t := by
      change NormedSpace.fromTangentSpace (𝕜 := ℝ) ((γ ∘ τ) t)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (γ ∘ τ) t 1) = deriv (γ ∘ τ) t
      rw [← mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply]
      rfl
    rw [hmv]
    have hd : deriv (γ ∘ τ) t = deriv τ t • deriv γ (τ t) :=
      ((hγ.differentiable one_ne_zero (τ t)).hasDerivAt.scomp t
        (hτ.differentiable one_ne_zero t).hasDerivAt).deriv
    rw [hd]
    exact (D (γ (τ t))).smul_mem _ (hhor (τ t) (hτ_mem t))
  have hη0 : η 0 = p := Subtype.ext <| by
    have hτ0 : τ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    simp [η, hτ0, h0]
  have hη1 : η 1 = q := Subtype.ext <| by
    have hτ1 : τ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    simp [η, hτ1, h1]
  have hle : carnotCaratheodoryEDist 𝓘(ℝ, E) (openSubmanifoldDistribution hU D) p q ≤
      Manifold.pathELength 𝓘(ℝ, E) η 0 1 :=
    carnotCaratheodoryEDist_le_pathELength hη_smooth.contMDiffOn
      (hη_hor.isHorizontalCurveOn (hη_smooth.mdifferentiable one_ne_zero) (Icc 0 1))
      hη0 hη1 zero_le_one
  refine hle.trans_lt ?_
  rw [TauCeti.Manifold.pathELength_subtypeVal_comp, hval,
    Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  have hnorm_eq : ∀ t : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (γ ∘ τ) t 1‖ = ‖deriv (γ ∘ τ) t‖ := fun t ↦ by
    rw [norm_tangentSpace_vectorSpace, ← mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
      TauCeti.mvfderiv_eq_fderiv_apply]
    rfl
  have hcont_norm : Continuous (fun t : ℝ ↦ ‖deriv (γ ∘ τ) t‖) :=
    ((hγ.comp hτ).continuous_deriv le_rfl).norm
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_norm.continuousOn
  lift C to ℝ≥0 using (norm_nonneg _).trans (hC 0 (left_mem_Icc.2 zero_le_one))
  calc ∫⁻ t in Icc (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (γ ∘ τ) t 1‖ₑ
      ≤ ∫⁻ _ in Icc (0 : ℝ) 1, (C : ℝ≥0∞) := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
        have hle_t : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (γ ∘ τ) t 1‖ ≤ (C : ℝ) :=
          (hnorm_eq t).le.trans
            ((Real.norm_of_nonneg (norm_nonneg (deriv (γ ∘ τ) t))).symm ▸ hC t ht)
        exact ENNReal.coe_le_coe.mpr hle_t
    _ = (C : ℝ≥0∞) * volume (Icc (0 : ℝ) 1) := setLIntegral_const (Icc (0 : ℝ) 1) (C : ℝ≥0∞)
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top (by simp)

/-- Piecewise-`C¹` horizontal connectivity in an open inner-product domain `U` implies finite
Carnot–Carathéodory extended distance on the open Riemannian submanifold
`TopologicalSpace.Opens.mk U hU`. -/
theorem carnotCaratheodoryEDist_lt_top_of_piecewiseHorizontalJoinedIn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {D : E → Submodule ℝ E}
    {p q : TopologicalSpace.Opens.mk U hU}
    (hpq : PiecewiseHorizontalJoinedIn U D p q) :
    (let _ : Bundle.RiemannianBundle
        (fun x : TopologicalSpace.Opens.mk U hU ↦ TangentSpace 𝓘(ℝ, E) x) :=
      TauCeti.Manifold.instRiemannianBundleOpen ⟨U, hU⟩;
    carnotCaratheodoryEDist 𝓘(ℝ, E) (openSubmanifoldDistribution hU D) p q) < ⊤ := by
  dsimp only
  obtain ⟨_, hchain⟩ := hpq
  suffices H : ∀ {x y : E}, Relation.ReflTransGen (HorizontalCurveStepIn U D) x y →
      ∀ (hx : x ∈ U) (hy : y ∈ U),
        carnotCaratheodoryEDist 𝓘(ℝ, E) (openSubmanifoldDistribution hU D)
          ⟨x, hx⟩ ⟨y, hy⟩ < ⊤ from
    H hchain p.property q.property
  intro x y hxy
  induction hxy with
  | refl =>
    intro hx hy
    have hsub : (⟨x, hx⟩ : TopologicalSpace.Opens.mk U hU) = ⟨x, hy⟩ := rfl
    rw [hsub, carnotCaratheodoryEDist_self]
    exact ENNReal.zero_lt_top
  | @tail b c _ hbc ih =>
    intro hx hc
    have hb : b ∈ U := hbc.mem_left
    exact (carnotCaratheodoryEDist_triangle ⟨x, hx⟩ ⟨b, hb⟩ ⟨c, hc⟩).trans_lt
      (ENNReal.add_lt_top.mpr ⟨ih hx hb, carnotCaratheodoryEDist_lt_top_of_step hU hbc⟩)

end InnerProductBridge

end Manifold

end
