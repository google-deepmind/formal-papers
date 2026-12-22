/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HomogeneousPseudoRiemannian.IsometryAction
public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Lie.Subgroup.OneParameter
public import TauCeti.Geometry.Lie.Subgroup.Torus

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Sard.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.IntegralCurve
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Pseudo-Riemannian Killing Vector Fields, Critical Points, and Torus Approximation

This module develops intrinsic Killing vector fields on smooth pseudo-Riemannian manifolds `(M, g)`
(`TauCeti.Manifold.ContMDiffNondegenerateMetric`), the Killing critical-point geodesic lemma,
periodic isometric flows on compact manifolds, torus rational approximation for precompact
one-parameter subgroups, and the standard Lean axioms compact Lie group base case for compact
homogeneous
pseudo-Riemannian manifolds:

1. **Pseudo-Riemannian Killing vector fields**
   (`ContMDiffNondegenerateMetric.IsPseudoKillingField`): Lie-derivative vanishing along `X`,
   linearity (`zero`, `add`, `const_smul`), skew-adjointness equivalence with
   `g.leviCivitaConnection`, generation by smooth one-parameter isometric flows, and fundamental
   vector fields of smooth isometric Lie group actions.
2. **Killing critical-point lemma**: for `f y := g y (X y) (X y)` with `g.IsPseudoKillingField X`,
   `mvfderiv I f q u = -2 * g q u (g.leviCivitaConnection X q (X q))`; every orbit `t ↦ ψ t p₀`
   through a critical point `p₀` of `f` (in particular any local extremum) is an all-time geodesic.
3. **Periodic isometric flows on compact manifolds**: maximizing/minimizing `f` on compact `M`
   produces spacelike, timelike, or null periodic closed geodesics.
4. **Torus rational approximation & precompact one-parameter subgroups**: for any faithful smooth
   isometric Lie group action on compact `(M, g)`, every nontrivial torus yields a closed geodesic;
   rational approximation in the exponential kernel lattice of a torus preserves strict spacelike or
   timelike sign of `g p (X_v p) (X_v p)`; and the closure of any nontrivial precompact
   one-parameter subgroup is a nontrivial torus.
5. **Compact Lie group base case (under standard Lean axioms)**: a compact connected
   positive-dimensional Lie group
   acting smoothly, transitively, and faithfully by isometries on compact connected `(M, g)` has
   surjective orbit differential (by Sard's theorem in Baire category form) and precompact
   one-parameter subgroups everywhere, yielding closed geodesics matching every nonzero inertia
   index of `g`.
6. **Nontrivial witness**: smooth transitive isometric circle action on
   `(AddCircle 1, circleRiemannianNondegenerateMetric)` instantiating the periodic-flow and Killing
   theorems.

## Main declarations

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsPseudoKillingField`
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.flowGenerator`
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.isPseudoKillingField_iff_skew`
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.isPseudoKillingField_of_isometricFlow`
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.isPseudoKillingField_fundamentalVectorField`
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsPseudoKillingField.mvfderiv_apply_self`
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.isPseudoGeodesicCurve_of_critical_isometricFlow`
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.hasSpacelikeClosedPseudoGeodesic_of_periodicFlow`
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.hasTimelikeClosedPseudoGeodesic_of_periodicFlow`
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.hasNullClosedPseudoGeodesic_of_periodicFlow`
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.hasClosedPseudoGeodesic_of_periodicFlow`
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.hasClosedPseudoGeodesic_of_isTorus`
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.hasSpacelikeClosedPseudoGeodesic_of_isTorus`
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.hasTimelikeClosedPseudoGeodesic_of_isTorus`
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.hasClosedPseudoGeodesic_of_precompactOneParam`
* `hasSpacelikeClosedPseudoGeodesic_of_precompactOneParam`
* `hasTimelikeClosedPseudoGeodesic_of_precompactOneParam`
* `hasSpacelikeClosedPseudoGeodesic_of_compactLieGroup`
* `hasTimelikeClosedPseudoGeodesic_of_compactLieGroup`
* `hasClosedPseudoGeodesic_of_compactLieGroup`

## References

* Souheib Allout, Abderrahmane Belkacem, Abdelghani Zeghib, *On closed geodesics in Lorentz
  manifolds*, arXiv:2307.16810 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set Topology
  VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. Pseudo-Riemannian Killing Vector Fields -/

section KillingDef

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- A **pseudo-Riemannian Killing vector field** on `(M, g)`: a smooth vector field `X` along
which the Lie derivative of `g` vanishes, i.e.
`X (g(Y, Z)) = g([X, Y], Z) + g(Y, [X, Z])` for all smooth vector fields `Y`, `Z`. -/
def IsPseudoKillingField (X : Π x : M, TangentSpace I x) : Prop :=
  CMDiff ∞ (T% X) ∧
    ∀ ⦃Y Z : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) →
      ∀ x : M, mvfderiv I (fun y ↦ g y (Y y) (Z y)) x (X x) =
        g x (mlieBracket I X Y x) (Z x) + g x (Y x) (mlieBracket I X Z x)

theorem isPseudoKillingField_def (X : Π x : M, TangentSpace I x) :
    g.IsPseudoKillingField X =
      (CMDiff ∞ (T% X) ∧
        ∀ ⦃Y Z : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) →
          ∀ x : M, mvfderiv I (fun y ↦ g y (Y y) (Z y)) x (X x) =
            g x (mlieBracket I X Y x) (Z x) + g x (Y x) (mlieBracket I X Z x)) := rfl

@[simp, grind =]
theorem isPseudoKillingField_iff {X : Π x : M, TangentSpace I x} :
    g.IsPseudoKillingField X ↔
      CMDiff ∞ (T% X) ∧
        ∀ ⦃Y Z : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) →
          ∀ x : M, mvfderiv I (fun y ↦ g y (Y y) (Z y)) x (X x) =
            g x (mlieBracket I X Y x) (Z x) + g x (Y x) (mlieBracket I X Z x) := Iff.rfl

/-- The zero vector field is a pseudo-Riemannian Killing field. -/
theorem isPseudoKillingField_zero :
    g.IsPseudoKillingField (0 : Π x : M, TangentSpace I x) := by
  refine ⟨contMDiff_zeroSection ℝ (TangentSpace I), fun Y Z _ _ x ↦ ?_⟩
  simp only [Pi.zero_apply, map_zero, mlieBracket_zero_left, zero_apply, add_zero]

/-- The sum of two pseudo-Riemannian Killing fields is a Killing field. -/
theorem IsPseudoKillingField.add [CompleteSpace E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {X X' : Π x : M, TangentSpace I x} (h : g.IsPseudoKillingField X)
    (h' : g.IsPseudoKillingField X') : g.IsPseudoKillingField (X + X') := by
  refine ⟨h.1.add_section h'.1, fun Y Z hY hZ x ↦ ?_⟩
  have hX := h.1.mdifferentiable (by simp) x
  have hX' := h'.1.mdifferentiable (by simp) x
  rw [Pi.add_apply, map_add, h.2 hY hZ x, h'.2 hY hZ x,
    mlieBracket_add_left hX hX', mlieBracket_add_left hX hX',
    map_add, add_apply, map_add]
  ring

/-- A real scalar multiple of a pseudo-Riemannian Killing field is a Killing field. -/
theorem IsPseudoKillingField.const_smul [CompleteSpace E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {X : Π x : M, TangentSpace I x} (h : g.IsPseudoKillingField X) (c : ℝ) :
    g.IsPseudoKillingField (c • X) := by
  refine ⟨h.1.const_smul_section, fun Y Z hY hZ x ↦ ?_⟩
  have hX := h.1.mdifferentiable (by simp) x
  rw [Pi.smul_apply, map_smul, h.2 hY hZ x, mlieBracket_const_smul_left hX,
    mlieBracket_const_smul_left hX, map_smul, smul_apply, map_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- The infinitesimal generator vector field `X p := curveVelocity I (fun t ↦ ψ t p) 0` of a
one-parameter isometric flow `ψ : ℝ → g.PseudoIsom` satisfying `ψ 0 = 1`, typed as a section of
`TangentSpace I`. -/
def flowGenerator {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (ψ : ℝ → g.PseudoIsom) (p : M) : TangentSpace I p :=
  curveVelocity I (fun t : ℝ ↦ ψ t p) 0

theorem flowGenerator_def {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (ψ : ℝ → g.PseudoIsom) (p : M) :
    (flowGenerator ψ p : E) = (curveVelocity I (fun t : ℝ ↦ ψ t p) 0 : E) := rfl

@[simp, grind =]
theorem flowGenerator_apply {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (ψ : ℝ → g.PseudoIsom) (p : M) :
    (flowGenerator ψ p : E) = (curveVelocity I (fun t : ℝ ↦ ψ t p) 0 : E) := rfl

/-- Every orbit `t ↦ ψ t p` of a smooth one-parameter isometric flow is an integral curve of its
infinitesimal generator `flowGenerator ψ`. -/
theorem curveVelocity_isometricFlow_eq (ψ : ℝ → g.PseudoIsom)
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ ψ p.1 p.2))
    (hadd : ∀ s t : ℝ, ψ (s + t) = ψ s * ψ t) (p : M) (t : ℝ) :
    (curveVelocity I (fun s : ℝ ↦ ψ s p) t : E) = (flowGenerator ψ (ψ t p) : E) := by
  have hslice : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ ψ s (ψ t p)) 0 :=
    ((hψ.comp (contMDiff_id.prodMk contMDiff_const)) 0).mdifferentiableAt (by simp)
  have hshift : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id t).sub_const t
  have hcomp := curveVelocity_comp (I := I) (γ := fun s : ℝ ↦ ψ s (ψ t p)) hshift
    (by simpa only [sub_self] using hslice)
  rw [one_smul] at hcomp
  have hfun : ((fun s : ℝ ↦ ψ s (ψ t p)) ∘ fun s : ℝ ↦ s - t) = fun s : ℝ ↦ ψ s p := by
    funext s
    simp only [Function.comp_apply, ← pseudoIsom_mul_apply, ← hadd, sub_add_cancel]
  rw [hfun] at hcomp
  exact hcomp.trans (congrArg (fun r : ℝ ↦ (curveVelocity I (fun s : ℝ ↦ ψ s (ψ t p)) r : E))
    (sub_self t))

private theorem contMDiff_flowGenerator {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (ψ : ℝ → g.PseudoIsom)
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ ψ p.1 p.2))
    (h0 : ψ 0 = 1) :
    CMDiff ∞ (T% (flowGenerator ψ)) := by
  have hT := (hψ.contMDiff_tangentMap (m := ∞) (by simp)).comp
    (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := I) (M' := M))
  have hF : ContMDiff I (𝓘(ℝ, ℝ).tangent.prod I.tangent) ∞
      (fun x : M ↦ ((⟨(0 : ℝ), (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ),
        (⟨x, (0 : TangentSpace I x)⟩ : TangentBundle I M))) :=
    (contMDiff_tangentBundle_mk_constBase contMDiff_const (0 : ℝ)).prodMk
      (contMDiff_tangentBundle_mk_zero contMDiff_id)
  refine (hT.comp hF).congr fun x ↦ ?_
  have hdiff : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I (fun p : ℝ × M ↦ ψ p.1 p.2) (0, x) :=
    (hψ (0, x)).mdifferentiableAt (by simp)
  have key : (mfderiv (𝓘(ℝ, ℝ).prod I) I (fun p : ℝ × M ↦ ψ p.1 p.2) (0, x) ((1 : ℝ), (0 : E)) :
      E) = (flowGenerator ψ x : E) := by
    have hsum := mfderiv_prod_eq_add_apply (v := ((1 : ℝ), (0 : E))) hdiff
    have h0' : mfderiv I I (fun z : M ↦ ψ 0 z) x (0 : E) = 0 := ContinuousLinearMap.map_zero _
    have hadd' : (mfderiv (𝓘(ℝ, ℝ).prod I) I (fun p : ℝ × M ↦ ψ p.1 p.2) (0, x)
        ((1 : ℝ), (0 : E)) : E) = (mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ ↦ ψ t x) 0 (1 : ℝ) : E) := by
      simpa only [h0', add_zero] using hsum
    exact hadd'.trans (curveVelocity_apply (I := I) (γ := fun t : ℝ ↦ ψ t x) (t := 0)).symm
  simp +instances only [Function.comp_apply, tangentMap, equivTangentBundleProd,
    Equiv.coe_fn_symm_mk]
  have hmk : ∀ (y : M) (v : E), y = x → v = (flowGenerator ψ x : E) →
      (⟨x, flowGenerator ψ x⟩ : TangentBundle I M) = ⟨y, v⟩ := by
    rintro y v rfl rfl; rfl
  exact hmk _ _ (by simp [h0]) key

private theorem apply_at_flow_zero (ψ : ℝ → g.PseudoIsom) (h0 : ψ 0 = 1) (p₀ : M) :
    g (ψ 0 p₀) (curveVelocity I (fun t : ℝ ↦ ψ t p₀) 0) (curveVelocity I (fun t : ℝ ↦ ψ t p₀) 0) =
      g p₀ (flowGenerator ψ p₀) (flowGenerator ψ p₀) := by
  have h0p : ψ 0 p₀ = p₀ := by simp [h0]
  generalize hz : ψ 0 p₀ = z
  have hzp : z = p₀ := hz.symm.trans h0p
  subst hzp
  rfl

private theorem exists_isMaxOn_continuous_apply_self [CompactSpace M]
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (p : M) :
    ∃ p₀ : M, ∀ y : M, g y (X y) (X y) ≤ g p₀ (X p₀) (X p₀) := by
  have hcont : Continuous (fun y : M ↦ g y (X y) (X y)) :=
    continuous_iff_continuousAt.mpr fun y ↦
      (g.mdifferentiableAt_apply (by simp) (hX.mdifferentiable (by simp) y)
        (hX.mdifferentiable (by simp) y)).continuousAt
  obtain ⟨p₀, -, hmax⟩ := isCompact_univ.exists_isMaxOn ⟨p, mem_univ p⟩ hcont.continuousOn
  exact ⟨p₀, fun y ↦ hmax (mem_univ y)⟩

private theorem exists_isMinOn_continuous_apply_self [CompactSpace M]
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (p : M) :
    ∃ p₀ : M, ∀ y : M, g p₀ (X p₀) (X p₀) ≤ g y (X y) (X y) := by
  have hcont : Continuous (fun y : M ↦ g y (X y) (X y)) :=
    continuous_iff_continuousAt.mpr fun y ↦
      (g.mdifferentiableAt_apply (by simp) (hX.mdifferentiable (by simp) y)
        (hX.mdifferentiable (by simp) y)).continuousAt
  obtain ⟨p₀, -, hmin⟩ := isCompact_univ.exists_isMinOn ⟨p, mem_univ p⟩ hcont.continuousOn
  exact ⟨p₀, fun y ↦ hmin (mem_univ y)⟩

end KillingDef

section KillingConnection

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

private theorem mvfderiv_apply_sub_mlieBracket_eq
    {X Y Z : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    mvfderiv I (fun y ↦ g y (Y y) (Z y)) x (X x) -
        g x (mlieBracket I X Y x) (Z x) - g x (Y x) (mlieBracket I X Z x) =
      g x (g.leviCivitaConnection X x (Y x)) (Z x) +
        g x (Y x) (g.leviCivitaConnection X x (Z x)) := by
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  have hmetric := hlc.isMetricCompatible.mvfderiv_eq hY hZ (X x)
  have htXY : g.leviCivitaConnection Y x (X x) - g.leviCivitaConnection X x (Y x) =
      mlieBracket I X Y x :=
    (CovariantDerivative.torsion_eq_zero_iff g.leviCivitaConnection).mp hlc.torsion hX hY
  have htXZ : g.leviCivitaConnection Z x (X x) - g.leviCivitaConnection X x (Z x) =
      mlieBracket I X Z x :=
    (CovariantDerivative.torsion_eq_zero_iff g.leviCivitaConnection).mp hlc.torsion hX hZ
  rw [hmetric, ← htXY, ← htXZ, map_sub, sub_apply, map_sub]
  ring

/-- **Skew-adjointness characterization of pseudo-Riemannian Killing fields**: on a Hausdorff
manifold, a vector field `X` is Killing iff `X` is smooth and `∇X` is `g`-skew-adjoint everywhere:
`g x (∇_u X) v + g x u (∇_v X) = 0`. -/
theorem isPseudoKillingField_iff_skew [T2Space M] {X : Π x : M, TangentSpace I x} :
    g.IsPseudoKillingField X ↔ CMDiff ∞ (T% X) ∧
      ∀ (x : M) (u v : TangentSpace I x),
        g x (g.leviCivitaConnection X x u) v + g x u (g.leviCivitaConnection X x v) = 0 := by
  refine ⟨fun h ↦ ⟨h.1, fun x u v ↦ ?_⟩, fun ⟨hX, hskew⟩ ↦ ⟨hX, fun Y Z hY hZ x ↦ ?_⟩⟩
  · obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
    obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
    have hLie := g.mvfderiv_apply_sub_mlieBracket_eq (h.1.mdifferentiable (by simp) x)
      (hY.mdifferentiable (by simp) x) (hZ.mdifferentiable (by simp) x)
    rw [h.2 hY hZ x] at hLie
    linarith
  · have hLie := g.mvfderiv_apply_sub_mlieBracket_eq (hX.mdifferentiable (by simp) x)
      (hY.mdifferentiable (by simp) x) (hZ.mdifferentiable (by simp) x)
    rw [hskew x (Y x) (Z x)] at hLie
    linarith

/-- **Diagonal Killing equation**: on a Hausdorff manifold, `X` is Killing iff `X` is smooth and
`g x (∇_u X) u = 0` for every tangent vector `u`. -/
theorem isPseudoKillingField_iff_diag [T2Space M] {X : Π x : M, TangentSpace I x} :
    g.IsPseudoKillingField X ↔ CMDiff ∞ (T% X) ∧
      ∀ (x : M) (u : TangentSpace I x), g x (g.leviCivitaConnection X x u) u = 0 := by
  rw [g.isPseudoKillingField_iff_skew]
  refine and_congr_right fun _ ↦ ⟨fun h x u ↦ ?_, fun h x u v ↦ ?_⟩
  · have hd := h x u u
    rw [g.apply_comm x u (g.leviCivitaConnection X x u)] at hd
    linarith
  · have hd := h x (u + v)
    simp only [map_add, add_apply, h] at hd
    rw [g.apply_comm x (g.leviCivitaConnection X x v) u] at hd
    linarith

/-- Skew-adjointness of `∇X` for a pseudo-Riemannian Killing field. -/
theorem IsPseudoKillingField.apply_leviCivitaConnection_add [T2Space M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {X : Π x : M, TangentSpace I x} (h : g.IsPseudoKillingField X)
    (x : M) (u v : TangentSpace I x) :
    g x (g.leviCivitaConnection X x u) v + g x u (g.leviCivitaConnection X x v) = 0 :=
  ((g.isPseudoKillingField_iff_skew).mp h).2 x u v

/-! ### 2. Infinitesimal Generators of Smooth Isometric Flows -/

/-- **Infinitesimal generators of smooth isometric flows are Killing fields.** For any smooth
one-parameter group `ψ : ℝ → g.PseudoIsom` of pseudo-Riemannian isometries, its generator
`flowGenerator ψ` satisfies `g.IsPseudoKillingField (flowGenerator ψ)`. -/
theorem isPseudoKillingField_of_isometricFlow [T2Space M] [I.Boundaryless]
    (ψ : ℝ → g.PseudoIsom)
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ ψ p.1 p.2))
    (h0 : ψ 0 = 1) :
    g.IsPseudoKillingField (flowGenerator ψ) := by
  set X : Π p : M, TangentSpace I p := flowGenerator ψ
  have hX : CMDiff ∞ (T% X) := contMDiff_flowGenerator ψ hψ h0
  rw [g.isPseudoKillingField_iff_diag]
  refine ⟨hX, fun p u ↦ ?_⟩
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  -- Construct a smooth curve `γ : ℝ → M` through `p` with `γ'(0) = u` using the chart at `p`.
  let uE : E := u
  let γ : ℝ → M := fun q ↦ (extChartAt I p).symm (extChartAt I p p + q • uE)
  have htarget_nhds : (extChartAt I p).target ∈ 𝓝 (extChartAt I p p) := by
    have hrange : extChartAt I p p ∈ interior (Set.range I) := by
      rw [I.range_eq_univ, interior_univ]; exact mem_univ _
    rw [← nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hrange)]
    exact extChartAt_target_mem_nhdsWithin (I := I) p
  have hline_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun q : ℝ ↦ extChartAt I p p + q • uE) :=
    contMDiff_iff_contDiff.mpr (by fun_prop)
  have hγ_sm : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ 0 := by
    have hsymm :
        ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I p).symm (extChartAt I p p + (0 : ℝ) • uE) := by
      simpa using (contMDiffOn_extChartAt_symm p).contMDiffAt htarget_nhds
    exact (hsymm.comp (0 : ℝ) (hline_sm (0 : ℝ))).of_le (by simp)
  have hγ0 : γ 0 = p := by simp [γ]
  have hγ_vel : curveVelocity I γ 0 = u := by
    have hline_deriv : HasDerivAt (fun q : ℝ ↦ extChartAt I p p + q • uE) uE 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const uE).const_add (extChartAt I p p)
    have hsymm_md :
        MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I p).symm (extChartAt I p p + (0 : ℝ) • uE) := by
      simpa using ((contMDiffOn_extChartAt_symm p).contMDiffAt htarget_nhds).mdifferentiableAt
        (by norm_num : (∞ : ℕ∞ω) ≠ 0)
    have hcv := hsymm_md.curveVelocity_comp_mfderiv (I := I)
      (g := fun q : ℝ ↦ extChartAt I p p + q • uE) hline_deriv
    have hmf : mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm (extChartAt I p p) =
        ContinuousLinearMap.id ℝ E := by
      rw [← mfderivWithin_univ, ← I.range_eq_univ]
      exact mfderivWithin_range_extChartAt_symm (I := I) (x := p)
    have hmf' :
        (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm (extChartAt I p p + (0 : ℝ) • uE) uE : E) =
          uE := by
      have h0_eq : extChartAt I p p + (0 : ℝ) • uE = extChartAt I p p := by simp
      generalize hz : extChartAt I p p + (0 : ℝ) • uE = z
      have hzp : z = extChartAt I p p := hz.symm.trans h0_eq
      subst hzp
      rw [hmf]
      rfl
    change (curveVelocity I γ 0 : E) = uE
    exact (congrArg (fun v ↦ (v : E)) hcv).trans hmf'
  -- Form the smooth 2-parameter variation `F q t := ψ t (γ q)`.
  let F : ℝ → ℝ → M := fun q t ↦ ψ t (γ q)
  have hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, 0) := by
    have hγ_fst : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ γ z.1) (0, 0) :=
      ContMDiffAt.comp (g := γ) (f := Prod.fst) (0, 0) hγ_sm
        (contMDiff_iff_contDiff.mpr contDiff_fst).contMDiffAt
    have hpair : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod I) 2
        (fun z : ℝ × ℝ ↦ (z.2, γ z.1)) (0, 0) :=
      (contMDiff_iff_contDiff.mpr contDiff_snd).contMDiffAt.prodMk hγ_fst
    exact ((hψ (0, γ 0)).of_le (by simp)).comp (0, 0) hpair
  -- Differentiate `s ↦ g(∂_q F(0,s), ∂_q F(0,s))` at `0` using the symmetry lemma.
  have hγ_time : MDifferentiableAt 𝓘(ℝ, ℝ) I (F 0) 0 :=
    (hF.comp (0 : ℝ) (contMDiff_iff_contDiff.mpr (contDiff_prodMk_right (n := 2) 0)).contMDiffAt
      |>.mdifferentiableAt (by norm_num))
  have hV_diff : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) (F 0) (fun s ↦ curveVelocity I (fun r ↦ F r s) 0) (F 0 0)) 0 :=
    hF.differentiableAt_sectionCoord_curveVelocity_fst
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (F 0 0))
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  have hprod := hlc.isMetricCompatible.hasDerivAt_apply_alongCurve hγ_time hV_diff hV_diff
  have hcurve : ∀ᶠ r in 𝓝 (0 : ℝ), curveVelocity I (F r) 0 = X (F r 0) :=
    Filter.Eventually.of_forall fun r ↦ by
      have h0r : F r 0 = γ r := by simp [F, h0]
      change (curveVelocity I (fun t : ℝ ↦ ψ t (γ r)) 0 : E) = (X (F r 0) : E)
      rw [h0r]; rfl
  have halong := CovariantDerivative.alongCurve_curveVelocity_eq_covariantDerivative
    g.leviCivitaConnection
    ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).mpr hlc.torsion)
    hF (hX.mdifferentiable (by simp) (F 0 0)) hcurve
  rw [halong, g.apply_comm (F 0 0) (curveVelocity I (fun r ↦ F r 0) 0), ← two_mul] at hprod
  -- Each `ψ s` is an isometry, so `s ↦ g(∂_q F(0,s), ∂_q F(0,s))` is constant.
  have hconst : (fun s : ℝ ↦ g (F 0 s) (curveVelocity I (fun r ↦ F r s) 0)
      (curveVelocity I (fun r ↦ F r s) 0)) = fun _ ↦ g p u u := by
    funext s
    have hmap : curveVelocity I (fun r ↦ ψ s (γ r)) 0 =
        mfderiv I I (ψ s) (γ 0) (curveVelocity I γ 0) := by
      have hm := curveVelocityWithin_map (f := ⇑(ψ s)) (γ := γ) (s := univ) (t := 0)
        ((ψ s).mdifferentiableAt (γ 0)) uniqueDiffWithinAt_univ
        (hγ_sm.mdifferentiableAt (by norm_num)).mdifferentiableWithinAt
      simpa only [curveVelocityWithin_univ, Function.comp_def] using hm
    change g (ψ s (γ 0)) (curveVelocity I (fun r ↦ ψ s (γ r)) 0)
        (curveVelocity I (fun r ↦ ψ s (γ r)) 0) = g p u u
    rw [hmap, (ψ s).apply_mfderiv, hγ0, hγ_vel]
  rw [hconst] at hprod
  have hzero : 2 * g (F 0 0) (g.leviCivitaConnection X (F 0 0)
      (curveVelocity I (fun r ↦ F r 0) 0)) (curveVelocity I (fun r ↦ F r 0) 0) = 0 :=
    hprod.unique (hasDerivAt_const 0 (g p u u))
  have hF00 : F 0 0 = p := by simp [F, h0, hγ0]
  have hF_fun : (fun r ↦ F r 0) = γ := funext fun r ↦ by simp [F, h0]
  have hvel0 : (curveVelocity I (fun r ↦ F r 0) 0 : E) = (u : E) := by
    rw [hF_fun, hγ_vel]
  have hzero' : g (F 0 0) (g.leviCivitaConnection X (F 0 0) (curveVelocity I (fun r ↦ F r 0) 0))
      (curveVelocity I (fun r ↦ F r 0) 0) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left two_ne_zero
  revert hzero'
  generalize hq : F 0 0 = q
  have hqp : q = p := hq.symm.trans hF00
  subst hqp
  intro hzero'
  have hv_eq : curveVelocity I (fun r ↦ F r 0) 0 = u := hvel0
  simpa [hv_eq] using hzero'

/-- Smooth isometric Lie group action: every fundamental vector field `ξ_M` generated by a smooth
action of a finite-dimensional real Lie group `G` by pseudo-Riemannian isometries is a Killing
vector field, generated by the smooth one-parameter isometric flow
`t ↦ ρ (mulInvariantExp (t • ξ))`. -/
theorem isPseudoKillingField_fundamentalVectorField [T2Space M] [I.Boundaryless]
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
    {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
    [MulAction G M] [ContMDiffSMul IG I ∞ G M]
    (hiso : ∀ (a : G) (x : M) (u v : TangentSpace I x),
      g (a • x) (mfderiv I I (fun y : M ↦ a • y) x u) (mfderiv I I (fun y : M ↦ a • y) x v) =
        g x u v)
    (ξ : GroupLieAlgebra IG G) :
    g.IsPseudoKillingField (TauCeti.fundamentalVectorField I ξ) := by
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  let ρ : G → g.PseudoIsom := fun a ↦
    { toDiffeomorph :=
        { toEquiv := MulAction.toPerm a
          contMDiff_toFun := ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := I) a
          contMDiff_invFun := ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := I) a⁻¹ }
      apply_mfderiv' := fun x u v ↦ hiso a x u v }
  let ψ : ℝ → g.PseudoIsom := fun t ↦ ρ (mulInvariantExp (I := IG) (t • ξ))
  have hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ ψ p.1 p.2) := by
    have hexp : ContMDiff (𝓘(ℝ, ℝ).prod I) IG ∞
        (fun p : ℝ × M ↦ mulInvariantExp (I := IG) (p.1 • ξ)) :=
      (contMDiff_mulInvariantExp_smul (I := IG) (G := G) ξ).comp contMDiff_fst
    exact ContMDiffSMul.contMDiff_smul.comp (hexp.prodMk contMDiff_snd)
  have h0 : ψ 0 = 1 := PseudoRiemannianIsometry.ext fun x ↦ by
    change mulInvariantExp (I := IG) ((0 : ℝ) • ξ) • x = x
    simp
  have hgen : flowGenerator ψ = TauCeti.fundamentalVectorField I ξ := by
    funext p
    have hic := TauCeti.isMIntegralCurve_mulInvariantExp_smul_smul (I := IG) (I' := I) ξ p 0
    have h1 := DFunLike.congr_fun hic.mfderiv 1
    have h0p : mulInvariantExp (I := IG) ((0 : ℝ) • ξ) • p = p := by simp
    have hcv : (flowGenerator ψ p : E) =
        (mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ ↦ mulInvariantExp (I := IG) (t • ξ) • p) 0 (1 : ℝ) : E) :=
      curveVelocity_apply (I := I) (γ := fun t : ℝ ↦ ψ t p) (t := 0)
    have hrhs : ((1 : ℝ →L[ℝ] ℝ).smulRight (TauCeti.fundamentalVectorField I ξ
        (mulInvariantExp (I := IG) ((0 : ℝ) • ξ) • p)) (1 : ℝ) : E) =
        (TauCeti.fundamentalVectorField I ξ p : E) := by
      have hsm : ((1 : ℝ) • TauCeti.fundamentalVectorField I ξ
          (mulInvariantExp (I := IG) ((0 : ℝ) • ξ) • p) : E) =
          (TauCeti.fundamentalVectorField I ξ (mulInvariantExp (I := IG) ((0 : ℝ) • ξ) • p) : E) :=
        one_smul ℝ _
      exact hsm.trans (congrArg (fun y : M ↦ (TauCeti.fundamentalVectorField I ξ y : E)) h0p)
    exact hcv.trans ((congrArg (fun v ↦ (v : E)) h1).trans hrhs)
  rw [← hgen]
  exact g.isPseudoKillingField_of_isometricFlow ψ hψ h0

/-! ### 3. Killing Critical-Point Lemma -/

/-- **Killing critical-point derivative formula**: for any pseudo-Riemannian Killing field `X`
on `(M, g)` and `f y := g y (X y) (X y)`, we have
`mvfderiv I f q u = -2 * g q u (g.leviCivitaConnection X q (X q))` for all `q : M` and
`u : TangentSpace I q`. -/
theorem IsPseudoKillingField.mvfderiv_apply_self [T2Space M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {X : Π x : M, TangentSpace I x} (hX : g.IsPseudoKillingField X)
    (q : M) (u : TangentSpace I q) :
    mvfderiv I (fun y : M ↦ g y (X y) (X y)) q u =
      -2 * g q u (g.leviCivitaConnection X q (X q)) := by
  have hXd : MDiffAt (T% X) q := hX.1.mdifferentiable (by simp) q
  have hmetric := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
    hXd hXd u
  have hskew := hX.apply_leviCivitaConnection_add q u (X q)
  rw [g.apply_comm q (X q) (g.leviCivitaConnection X q u)] at hmetric
  linarith

omit [FiniteDimensional ℝ E] in
/-- If `f : M → ℝ` has a local extremum at `p₀` on a boundaryless manifold `M` and is
differentiable at `p₀`, then `mvfderiv I f p₀ = 0`. -/
theorem mvfderiv_eq_zero_of_isLocalExtr [I.Boundaryless] {f : M → ℝ} {p₀ : M}
    (hf : MDiffAt f p₀) (hext : IsLocalExtr f p₀) :
    mvfderiv I f p₀ = 0 := by
  have htarget : (extChartAt I p₀).target ∈ 𝓝 (extChartAt I p₀ p₀) := by
    have hrange : extChartAt I p₀ p₀ ∈ interior (Set.range I) := by
      rw [I.range_eq_univ, interior_univ]; exact mem_univ _
    rw [← nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hrange)]
    exact extChartAt_target_mem_nhdsWithin p₀
  have hcont : ContinuousAt (extChartAt I p₀).symm (extChartAt I p₀ p₀) :=
    (continuousOn_extChartAt_symm p₀).continuousAt htarget
  have hinv : (extChartAt I p₀).symm (extChartAt I p₀ p₀) = p₀ :=
    (extChartAt I p₀).left_inv (mem_extChartAt_source p₀)
  have hchart_ext : IsLocalExtr (f ∘ (extChartAt I p₀).symm) (extChartAt I p₀ p₀) := by
    have hcont' : Tendsto (extChartAt I p₀).symm (𝓝 (extChartAt I p₀ p₀)) (𝓝 p₀) := by
      simpa [ContinuousAt, hinv] using hcont
    rcases hext with hmin | hmax
    · exact Or.inl (by
        have h1 : ∀ᶠ z in 𝓝 (extChartAt I p₀ p₀), f p₀ ≤ f ((extChartAt I p₀).symm z) :=
          hcont'.eventually hmin
        simpa [IsLocalMin, IsMinFilter, hinv] using h1)
    · exact Or.inr (by
        have h1 : ∀ᶠ z in 𝓝 (extChartAt I p₀ p₀), f ((extChartAt I p₀).symm z) ≤ f p₀ :=
          hcont'.eventually hmax
        simpa [IsLocalMax, IsMaxFilter, hinv] using h1)
  have hf0 : fderiv ℝ (f ∘ (extChartAt I p₀).symm) (extChartAt I p₀ p₀) = 0 :=
    hchart_ext.fderiv_eq_zero
  have hdiff : DifferentiableAt ℝ (f ∘ (extChartAt I p₀).symm) (extChartAt I p₀ p₀) :=
    hf.differentiableAt_comp_extChartAt_symm
  have hm0 : mfderiv I 𝓘(ℝ) f p₀ = 0 :=
    (TauCeti.mfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm_eq_zero (I := I)
      (mem_extChartAt_source p₀) hdiff).mpr hf0
  ext u
  simp [mvfderiv, hm0]

/-- **Killing critical-point geodesic theorem**: if `ψ : ℝ → g.PseudoIsom` is a smooth
one-parameter isometric flow with generator `flowGenerator ψ`, and `p₀ : M` is a critical point of
`f y := g y (flowGenerator ψ y) (flowGenerator ψ y)`, then the orbit `t ↦ ψ t p₀` is an all-time
pseudo-Riemannian geodesic of `(M, g)`. -/
theorem isPseudoGeodesicCurve_of_critical_isometricFlow [T2Space M] [I.Boundaryless]
    (ψ : ℝ → g.PseudoIsom)
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ ψ p.1 p.2))
    (h0 : ψ 0 = 1) (hadd : ∀ s t : ℝ, ψ (s + t) = ψ s * ψ t) {p₀ : M}
    (hcrit : mvfderiv I (fun y : M ↦ g y (flowGenerator ψ y) (flowGenerator ψ y)) p₀ = 0) :
    g.leviCivitaConnection.IsGeodesicOn (fun t : ℝ ↦ ψ t p₀) univ := by
  set X : Π y : M, TangentSpace I y := flowGenerator ψ
  set f : M → ℝ := fun y ↦ g y (X y) (X y)
  have hX_kill : g.IsPseudoKillingField X := g.isPseudoKillingField_of_isometricFlow ψ hψ h0
  have hX_sm : CMDiff ∞ (T% X) := hX_kill.1
  have hf_md : ∀ y : M, MDiffAt f y := fun y ↦
    g.mdifferentiableAt_apply (by simp) (hX_sm.mdifferentiable (by simp) y)
      (hX_sm.mdifferentiable (by simp) y)
  -- Each `ψ t` preserves `X` (flow commutativity) and hence preserves `f`.
  have hX_inv : ∀ (t : ℝ) (y : M), mfderiv I I (ψ t) y (X y) = X (ψ t y) := fun t y ↦ by
    have hcurve : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ ψ s y) 0 :=
      ((hψ.comp (contMDiff_id.prodMk contMDiff_const)) 0).mdifferentiableAt (by simp)
    have h0y : ψ 0 y = y := by simp [h0]
    have hmd_ψ : MDifferentiableAt I I (ψ t) (ψ 0 y) := h0y.symm ▸ (ψ t).mdifferentiableAt y
    have hmap := curveVelocityWithin_map hmd_ψ uniqueDiffWithinAt_univ
      hcurve.mdifferentiableWithinAt
    rw [curveVelocityWithin_univ, curveVelocityWithin_univ] at hmap
    have hcomm : (fun s : ℝ ↦ ψ t (ψ s y)) = fun s : ℝ ↦ ψ s (ψ t y) := by
      funext s
      simp only [← pseudoIsom_mul_apply, ← hadd, add_comm]
    have hmapE : (curveVelocity I (fun s : ℝ ↦ ψ t (ψ s y)) 0 : E) =
        (mfderiv I I (ψ t) (ψ 0 y) (curveVelocity I (fun s : ℝ ↦ ψ s y) 0) : E) :=
      congrArg (fun v ↦ (v : E)) hmap
    have hmf_eq : (mfderiv I I (ψ t) (ψ 0 y) (curveVelocity I (fun s : ℝ ↦ ψ s y) 0) : E) =
        (mfderiv I I (ψ t) y (X y) : E) := by
      revert hmapE
      generalize hz : ψ 0 y = z
      have hzy : z = y := hz.symm.trans h0y
      subst hzy
      intro _
      rfl
    have hres : (mfderiv I I (ψ t) y (X y) : E) = (X (ψ t y) : E) := by
      rw [← hmf_eq, ← hmapE, hcomm]
      rfl
    exact hres
  have hf_inv : ∀ (t : ℝ) (y : M), f (ψ t y) = f y := fun t y ↦ by
    simp only [f, ← hX_inv t y, (ψ t).apply_mfderiv]
  -- Differentiate `f ∘ ψ t = f` at `p₀` to deduce `df_{ψ t p₀} = 0` for all `t`.
  have hcrit_all : ∀ t : ℝ, mvfderiv I f (ψ t p₀) = 0 := fun t ↦ by
    ext v
    have hcomp : f ∘ (ψ t) = f := funext (hf_inv t)
    have hchain := mfderiv_comp p₀ (hf_md (ψ t p₀)) ((ψ t).mdifferentiableAt p₀)
    rw [hcomp] at hchain
    obtain ⟨w, rfl⟩ : ∃ w : TangentSpace I p₀, mfderiv I I (ψ t) p₀ w = v :=
      ⟨mfderiv I I (ψ t).symm (ψ t p₀) v,
        Diffeomorph.mfderiv_apply_mfderiv_symm_apply (ψ t).toDiffeomorph (by simp) p₀ v⟩
    have h1 := DFunLike.congr_fun hchain w
    have h2 : mvfderiv I f (ψ t p₀) (mfderiv I I (ψ t) p₀ w) = mvfderiv I f p₀ w := by
      change (mfderiv I 𝓘(ℝ) f (ψ t p₀) (mfderiv I I (ψ t) p₀ w) : ℝ) =
        (mfderiv I 𝓘(ℝ) f p₀ w : ℝ)
      exact h1.symm
    rw [h2, hcrit, zero_apply, zero_apply]
  -- Apply `CovariantDerivative.isGeodesicOn_univ_iff`: smoothness + vanishing acceleration.
  rw [CovariantDerivative.isGeodesicOn_univ_iff]
  refine ⟨((hψ.comp (contMDiff_id.prodMk contMDiff_const)).of_le (by simp)), fun t ↦ ?_⟩
  let γ : ℝ → M := fun s ↦ ψ s p₀
  have hγ_vel : ∀ s : ℝ, curveVelocity I γ s = X (γ s) := fun s ↦
    g.curveVelocity_isometricFlow_eq ψ hψ hadd p₀ s
  have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
    ((hψ.comp (contMDiff_id.prodMk contMDiff_const)) t).mdifferentiableAt (by simp)
  have hacc : acceleration g.leviCivitaConnection γ t =
      g.leviCivitaConnection X (γ t) (X (γ t)) := by
    rw [acceleration_def,
      alongCurve_congr g.leviCivitaConnection γ _ (Filter.Eventually.of_forall hγ_vel),
      alongCurve_pullback g.leviCivitaConnection γ X (hasMFDerivAt_curveVelocity hγ_md)
        (hX_sm.mdifferentiable (by simp) (γ t)),
      hγ_vel t]
  rw [hacc]
  refine (g.nondegenerate (γ t)).2 _ fun u ↦ ?_
  have hderiv := hX_kill.mvfderiv_apply_self (γ t) u
  have h0_eq : mvfderiv I f (γ t) u = 0 := by rw [hcrit_all t]; rfl
  change g (γ t) u (g.leviCivitaConnection X (γ t) (X (γ t))) = 0
  linarith

/-! ### 4. Periodic Isometric Flows on Compact Manifolds -/

section PeriodicFlow

variable [T2Space M] [I.Boundaryless] [CompactSpace M]

/-- **Spacelike closed geodesic from a periodic isometric flow**: if `ψ` is a smooth `T`-periodic
isometric flow on compact `(M, g)` whose Killing generator `flowGenerator ψ` is spacelike at some
point, then maximizing `y ↦ g y (X y) (X y)` yields a spacelike periodic closed geodesic. -/
theorem hasSpacelikeClosedPseudoGeodesic_of_periodicFlow
    (ψ : ℝ → g.PseudoIsom) {T : ℝ} (hT : 0 < T)
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ ψ p.1 p.2))
    (h0 : ψ 0 = 1) (hadd : ∀ s t : ℝ, ψ (s + t) = ψ s * ψ t) (hper : ∀ t : ℝ, ψ (t + T) = ψ t)
    (hsp : ∃ p : M, 0 < g p (flowGenerator ψ p) (flowGenerator ψ p)) :
    g.HasSpacelikeClosedPseudoGeodesic := by
  set X : Π y : M, TangentSpace I y := flowGenerator ψ
  have hX : g.IsPseudoKillingField X := g.isPseudoKillingField_of_isometricFlow ψ hψ h0
  obtain ⟨p, hp⟩ := hsp
  obtain ⟨p₀, hp₀_max⟩ := g.exists_isMaxOn_continuous_apply_self hX.1 p
  have hf_md : MDiffAt (fun y : M ↦ g y (X y) (X y)) p₀ :=
    g.mdifferentiableAt_apply (by simp) (hX.1.mdifferentiable (by simp) p₀)
      (hX.1.mdifferentiable (by simp) p₀)
  have hcrit : mvfderiv I (fun y : M ↦ g y (X y) (X y)) p₀ = 0 :=
    mvfderiv_eq_zero_of_isLocalExtr hf_md (Or.inr (Filter.Eventually.of_forall hp₀_max))
  have hgeo := g.isPseudoGeodesicCurve_of_critical_isometricFlow ψ hψ h0 hadd hcrit
  have hp₀_pos : 0 < g p₀ (X p₀) (X p₀) := lt_of_lt_of_le hp (hp₀_max p)
  have hv_ne : curveVelocity I (fun t : ℝ ↦ ψ t p₀) 0 ≠ 0 := fun hzero ↦ by
    have hzeroE : X p₀ = 0 := hzero
    rw [hzeroE, map_zero] at hp₀_pos
    exact lt_irrefl 0 hp₀_pos
  have hper_γ : Periodic (fun t : ℝ ↦ ψ t p₀) T :=
    fun t ↦ congrArg (fun Φ : g.PseudoIsom ↦ Φ p₀) (hper t)
  refine ⟨fun t : ℝ ↦ ψ t p₀, ⟨T, hT, hgeo, hper_γ, hv_ne⟩, ?_⟩
  rw [isSpacelikeAt_iff, g.apply_at_flow_zero ψ h0 p₀]
  exact Or.inl hp₀_pos

/-- **Timelike closed geodesic from a periodic isometric flow**: if `ψ` is a smooth `T`-periodic
isometric flow on compact `(M, g)` whose Killing generator `flowGenerator ψ` is timelike at some
point, then minimizing `y ↦ g y (X y) (X y)` yields a timelike periodic closed geodesic. -/
theorem hasTimelikeClosedPseudoGeodesic_of_periodicFlow
    (ψ : ℝ → g.PseudoIsom) {T : ℝ} (hT : 0 < T)
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ ψ p.1 p.2))
    (h0 : ψ 0 = 1) (hadd : ∀ s t : ℝ, ψ (s + t) = ψ s * ψ t) (hper : ∀ t : ℝ, ψ (t + T) = ψ t)
    (hti : ∃ p : M, g p (flowGenerator ψ p) (flowGenerator ψ p) < 0) :
    g.HasTimelikeClosedPseudoGeodesic := by
  set X : Π y : M, TangentSpace I y := flowGenerator ψ
  have hX : g.IsPseudoKillingField X := g.isPseudoKillingField_of_isometricFlow ψ hψ h0
  obtain ⟨p, hp⟩ := hti
  obtain ⟨p₀, hp₀_min⟩ := g.exists_isMinOn_continuous_apply_self hX.1 p
  have hf_md : MDiffAt (fun y : M ↦ g y (X y) (X y)) p₀ :=
    g.mdifferentiableAt_apply (by simp) (hX.1.mdifferentiable (by simp) p₀)
      (hX.1.mdifferentiable (by simp) p₀)
  have hcrit : mvfderiv I (fun y : M ↦ g y (X y) (X y)) p₀ = 0 :=
    mvfderiv_eq_zero_of_isLocalExtr hf_md (Or.inl (Filter.Eventually.of_forall hp₀_min))
  have hgeo := g.isPseudoGeodesicCurve_of_critical_isometricFlow ψ hψ h0 hadd hcrit
  have hp₀_neg : g p₀ (X p₀) (X p₀) < 0 := lt_of_le_of_lt (hp₀_min p) hp
  have hv_ne : curveVelocity I (fun t : ℝ ↦ ψ t p₀) 0 ≠ 0 := fun hzero ↦ by
    have hzeroE : X p₀ = 0 := hzero
    rw [hzeroE, map_zero] at hp₀_neg
    exact lt_irrefl 0 hp₀_neg
  have hper_γ : Periodic (fun t : ℝ ↦ ψ t p₀) T :=
    fun t ↦ congrArg (fun Φ : g.PseudoIsom ↦ Φ p₀) (hper t)
  refine ⟨fun t : ℝ ↦ ψ t p₀, ⟨T, hT, hgeo, hper_γ, hv_ne⟩, ?_⟩
  rw [isTimelikeAt_iff, g.apply_at_flow_zero ψ h0 p₀]
  exact hp₀_neg

omit [CompactSpace M] in
/-- **Null closed geodesic from an everywhere-null periodic isometric flow**: if `ψ` is a smooth
nontrivial `T`-periodic isometric flow whose generator `flowGenerator ψ` satisfies
`g y (X y) (X y) = 0` for all `y`, then `df ≡ 0` everywhere and every nontrivial orbit is a null
periodic closed geodesic. -/
theorem hasNullClosedPseudoGeodesic_of_periodicFlow
    (ψ : ℝ → g.PseudoIsom) {T : ℝ} (hT : 0 < T)
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ ψ p.1 p.2))
    (h0 : ψ 0 = 1) (hadd : ∀ s t : ℝ, ψ (s + t) = ψ s * ψ t) (hper : ∀ t : ℝ, ψ (t + T) = ψ t)
    (hnt : ∃ p₁ : M, flowGenerator ψ p₁ ≠ 0)
    (hnull : ∀ y : M, g y (flowGenerator ψ y) (flowGenerator ψ y) = 0) :
    g.HasNullClosedPseudoGeodesic := by
  obtain ⟨p₁, hp₁⟩ := hnt
  have hconst : (fun y : M ↦ g y (flowGenerator ψ y) (flowGenerator ψ y)) = fun _ ↦ (0 : ℝ) :=
    funext hnull
  have hcrit : mvfderiv I (fun y : M ↦ g y (flowGenerator ψ y) (flowGenerator ψ y)) p₁ = 0 := by
    rw [hconst]
    ext u
    simp [mvfderiv]
  have hgeo := g.isPseudoGeodesicCurve_of_critical_isometricFlow ψ hψ h0 hadd hcrit
  have hper_γ : Periodic (fun t : ℝ ↦ ψ t p₁) T :=
    fun t ↦ congrArg (fun Φ : g.PseudoIsom ↦ Φ p₁) (hper t)
  refine ⟨fun t : ℝ ↦ ψ t p₁, ⟨T, hT, hgeo, hper_γ, hp₁⟩, ?_⟩
  rw [isNullAt_iff, g.apply_at_flow_zero ψ h0 p₁]
  exact ⟨hnull p₁, hp₁⟩

/-- **Unconditional closed geodesic from a nontrivial periodic isometric flow on compact
`(M, g)`**. -/
theorem hasClosedPseudoGeodesic_of_periodicFlow
    (ψ : ℝ → g.PseudoIsom) {T : ℝ} (hT : 0 < T)
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ ψ p.1 p.2))
    (h0 : ψ 0 = 1) (hadd : ∀ s t : ℝ, ψ (s + t) = ψ s * ψ t) (hper : ∀ t : ℝ, ψ (t + T) = ψ t)
    (hnt : ∃ p₁ : M, flowGenerator ψ p₁ ≠ 0) :
    g.HasClosedPseudoGeodesic := by
  by_cases hsp : ∃ p : M, 0 < g p (flowGenerator ψ p) (flowGenerator ψ p)
  · exact (g.hasSpacelikeClosedPseudoGeodesic_of_periodicFlow ψ hT hψ h0 hadd hper hsp
      ).hasClosedPseudoGeodesic
  · by_cases hti : ∃ p : M, g p (flowGenerator ψ p) (flowGenerator ψ p) < 0
    · exact (g.hasTimelikeClosedPseudoGeodesic_of_periodicFlow ψ hT hψ h0 hadd hper hti
        ).hasClosedPseudoGeodesic
    · push Not at hsp hti
      exact (g.hasNullClosedPseudoGeodesic_of_periodicFlow ψ hT hψ h0 hadd hper hnt
        (fun y ↦ le_antisymm (hsp y) (hti y))).hasClosedPseudoGeodesic

end PeriodicFlow

end KillingConnection

/-! ### 5. Torus Rational Approximation and Precompact One-Parameter Subgroups -/

section TorusHelpers

variable
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]

private theorem exists_periodic_in_torus_of_ne_bot
    {K : Subgroup G} (hK : TauCeti.Lie.IsTorus K) (hne : K ≠ ⊥) :
    ∃ ξ : GroupLieAlgebra IG G, ξ ≠ 0 ∧
      let _ : T2Space G := IG.t2Space_of_lieGroup ∞
      mulInvariantExp (I := IG) ξ = 1 := by
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  have hlie_ne : TauCeti.Lie.lieSubalgebraOfSubgroup (I := IG) K ≠ ⊥ := by
    intro hbot
    apply hne
    exact hK.eq_of_lieSubalgebraOfSubgroup_eq TauCeti.Lie.isTorus_bot
      (by rw [hbot, TauCeti.Lie.lieSubalgebraOfSubgroup_eq_bot_of_isTotallyDisconnected
        (by rw [Subgroup.coe_bot]; exact isTotallyDisconnected_singleton)])
  refine hK.elim (I := IG) fun d ↦ ?_
  intros
  let L := (TauCeti.Lie.lieSubalgebraOfSubgroup (I := IG) K).toSubmodule
  let _ : ChartedSpace L K := d.chartedSpace
  let _ : LieGroup 𝓘(ℝ, L) ∞ K := d.lieGroup
  let _ : T2Space K := inferInstance
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, L) K) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have hL_nontriv : Nontrivial L := by
    rw [Submodule.nontrivial_iff_ne_bot]
    intro hbot
    apply hlie_ne
    ext X
    simpa [L] using congrArg (fun S : Submodule ℝ _ ↦ X ∈ S) hbot
  have hker_ne : (TauCeti.lieExpAddMonoidHom (I := 𝓘(ℝ, L)) (G := K)).ker ≠ ⊥ := by
    intro hbot
    have hspan := TauCeti.span_ker_lieExpAddMonoidHom_eq_top (I := 𝓘(ℝ, L)) (G := K)
    rw [hbot, AddSubgroup.coe_bot, Submodule.span_singleton_eq_bot.mpr rfl] at hspan
    have hfin := finrank_leftInvariantDerivation_eq_modelVectorSpace (I := 𝓘(ℝ, L)) (G := K)
      BoundarylessManifold.isInteriorPoint
    have hpos : 0 < Module.finrank ℝ L := Module.finrank_pos
    have hzero : Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, L) K) = 0 := by
      have : Subsingleton (LeftInvariantDerivation 𝓘(ℝ, L) K) :=
        subsingleton_of_forall_eq 0 fun x ↦ by
          have hx : x ∈ (⊥ : Submodule ℝ (LeftInvariantDerivation 𝓘(ℝ, L) K)) :=
            hspan ▸ Submodule.mem_top
          exact (Submodule.mem_bot ℝ).mp hx
      exact Module.finrank_zero_of_subsingleton
    omega
  obtain ⟨Y, hY_ker, hY_ne⟩ :
      ∃ Y : LeftInvariantDerivation 𝓘(ℝ, L) K,
        Y ∈ (TauCeti.lieExpAddMonoidHom (I := 𝓘(ℝ, L)) (G := K)).ker ∧ Y ≠ 0 := by
    by_contra h
    push Not at h
    apply hker_ne
    ext Y
    simp only [AddSubgroup.mem_bot]
    exact ⟨h Y, fun h0 ↦ h0 ▸ zero_mem _⟩
  let eG := leftInvariantDerivationEquivGroupLieAlgebra (I := IG) (G := G)
    BoundarylessManifold.isInteriorPoint
  let X : LeftInvariantDerivation IG G := d.lieMapSubtypeVal Y
  have hX_ne : X ≠ 0 := fun h0 ↦ hY_ne (d.injective_lieMapSubtypeVal (h0.trans (map_zero _).symm))
  refine ⟨eG X, fun h0 ↦ hX_ne (eG.injective (h0.trans eG.map_zero.symm)), ?_⟩
  have hmap : d.subtypeVal (lieExp (I := 𝓘(ℝ, L)) Y) = lieExp (I := IG) (lieMap d.subtypeVal Y) :=
    map_lieExp d.subtypeVal Y
  have hY1 : lieExp (I := 𝓘(ℝ, L)) Y = (1 : K) :=
    TauCeti.mem_ker_lieExpAddMonoidHom.mp hY_ker
  rw [hY1, map_one] at hmap
  have hX_exp : lieExp (I := IG) X = (1 : G) := by
    have h1 : X = lieMap d.subtypeVal Y := d.lieMapSubtypeVal_apply Y
    rw [h1]
    exact hmap.symm
  have hexp_eq : lieExp (I := IG) X = mulInvariantExp (I := IG) (eG X) :=
    lieExp_eq_mulInvariantExp (I := IG) (G := G) X
  exact hexp_eq.symm.trans hX_exp

private theorem exists_rat_mul_mem_of_isZLattice {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    {Λ : AddSubgroup V} [DiscreteTopology Λ.toIntSubmodule] [IsZLattice ℝ Λ.toIntSubmodule]
    (Φ : V →ₗ[ℝ] W) (hΦ : Continuous Φ)
    {Y₀ : V} {U : Set W} (hU : IsOpen U) (hY₀ : Φ Y₀ ∈ U) :
    ∃ (Y : V) (m : ℕ), 0 < m ∧ Φ Y ∈ U ∧ ((m : ℝ) • Y) ∈ Λ := by
  let Lℤ := Λ.toIntSubmodule
  let _ : Module.Free ℤ Lℤ := ZLattice.module_free ℝ Lℤ
  let _ : Module.Finite ℤ Lℤ := ZLattice.module_finite ℝ Lℤ
  let b : Module.Basis (Fin (Module.finrank ℤ Lℤ)) ℤ Lℤ :=
    Module.finBasisOfFinrankEq ℤ Lℤ rfl
  let bℝ := b.ofZLatticeBasis ℝ Lℤ
  let Ψ : (Fin (Module.finrank ℤ Lℤ) → ℝ) →ₗ[ℝ] W := Φ.comp bℝ.equivFun.symm.toLinearMap
  have hΨ_cont : Continuous Ψ :=
    hΦ.comp (LinearMap.continuous_of_finiteDimensional bℝ.equivFun.symm.toLinearMap)
  let c : Fin (Module.finrank ℤ Lℤ) → ℝ := bℝ.equivFun Y₀
  have hΨc : Ψ c = Φ Y₀ := by simp [Ψ, c]
  have hpre : Ψ ⁻¹' U ∈ 𝓝 c := (hU.preimage hΨ_cont).mem_nhds (by simpa [hΨc] using hY₀)
  rw [Metric.mem_nhds_iff] at hpre
  obtain ⟨ε, hε, hball⟩ := hpre
  have hex_q : ∀ i : Fin (Module.finrank ℤ Lℤ), ∃ q : ℚ, |((q : ℝ) - c i)| < ε := fun i ↦ by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (c i) hε)
    exact ⟨q, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using hex_q
  let qℝ : Fin (Module.finrank ℤ Lℤ) → ℝ := fun i ↦ (q i : ℝ)
  have hq_mem : qℝ ∈ Metric.ball c ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    simpa [Real.dist_eq, qℝ] using hq i
  let m : ℕ := ∏ i : Fin (Module.finrank ℤ Lℤ), (q i).den
  have hm_pos : 0 < m := Finset.prod_pos fun i _ ↦ (q i).den_pos
  have hint : ∀ i : Fin (Module.finrank ℤ Lℤ), ∃ k : ℤ, (m : ℝ) * qℝ i = (k : ℝ) := fun i ↦ by
    have hdvd : (q i).den ∣ m := Finset.dvd_prod_of_mem (fun j ↦ (q j).den) (Finset.mem_univ i)
    obtain ⟨r, hr⟩ := hdvd
    refine ⟨(q i).num * (r : ℤ), ?_⟩
    have hq_eq : (q i : ℝ) = ((q i).num : ℝ) / ((q i).den : ℝ) := Rat.cast_def (q i)
    have hden_ne : ((q i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_ne_zero
    dsimp only [qℝ]
    rw [hq_eq, hr, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    field_simp [hden_ne]
  choose k hk using hint
  refine ⟨bℝ.equivFun.symm qℝ, m, hm_pos, hball hq_mem, ?_⟩
  rw [Module.Basis.equivFun_symm_apply, Finset.smul_sum]
  refine AddSubgroup.sum_mem Λ fun i _ ↦ ?_
  have hbi : bℝ i = (b i : Lℤ).val := Module.Basis.ofZLatticeBasis_apply ℝ Lℤ b i
  rw [smul_smul, hk i, hbi, Int.cast_smul_eq_zsmul ℝ (k i)]
  exact Λ.zsmul_mem (b i).property (k i)

private theorem exists_periodic_approx_in_torus
    {K : Subgroup G} (hK : TauCeti.Lie.IsTorus K)
    {ξ : GroupLieAlgebra IG G}
    (hξ :
      let _ : T2Space G := IG.t2Space_of_lieGroup ∞
      ∀ t : ℝ, mulInvariantExp (I := IG) (t • ξ) ∈ K)
    {U : Set (GroupLieAlgebra IG G)} (hU_open : IsOpen U) (hξU : ξ ∈ U) :
    ∃ (η : GroupLieAlgebra IG G) (T : ℝ), 0 < T ∧ η ∈ U ∧
      let _ : T2Space G := IG.t2Space_of_lieGroup ∞
      mulInvariantExp (I := IG) (T • η) = 1 := by
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  let eG := leftInvariantDerivationEquivGroupLieAlgebra (I := IG) (G := G)
    BoundarylessManifold.isInteriorPoint
  let X₀ : LeftInvariantDerivation IG G := eG.symm ξ
  have hX₀_mem : X₀ ∈ TauCeti.Lie.lieSubalgebraOfSubgroup (I := IG) K := by
    rw [TauCeti.Lie.mem_lieSubalgebraOfSubgroup hK.isClosed]
    intro t
    have : lieExp (I := IG) (t • X₀) = mulInvariantExp (I := IG) (t • ξ) := by
      rw [lieExp_eq_mulInvariantExp, map_smul, eG.apply_symm_apply]
    rw [this]
    exact hξ t
  refine hK.elim (I := IG) fun d ↦ ?_
  intros
  let _ : T2Space K := inferInstance
  let _ : FiniteDimensional ℝ
      (LeftInvariantDerivation 𝓘(ℝ, (TauCeti.Lie.lieSubalgebraOfSubgroup (I := IG) K).toSubmodule)
        K) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have hX₀_range : X₀ ∈ d.lieMapSubtypeVal.range := by
    rw [d.range_lieMapSubtypeVal_eq]; exact hX₀_mem
  obtain ⟨Y₀, hY₀⟩ := hX₀_range
  let Φ := eG.toLinearMap.comp (lieMap d.subtypeVal).toLinearMap
  have hΦ_cont : Continuous Φ := LinearMap.continuous_of_finiteDimensional Φ
  have hΦY₀ : Φ Y₀ = ξ := by
    have hY₀' : lieMap d.subtypeVal Y₀ = X₀ := (d.lieMapSubtypeVal_apply Y₀).symm.trans hY₀
    change eG (lieMap d.subtypeVal Y₀) = ξ
    rw [hY₀']
    exact eG.apply_symm_apply ξ
  obtain ⟨Yq, m, hm_pos, hΦYq, hker_mem⟩ :=
    exists_rat_mul_mem_of_isZLattice
      (Λ := (TauCeti.lieExpAddMonoidHom
        (I := 𝓘(ℝ, (TauCeti.Lie.lieSubalgebraOfSubgroup (I := IG) K).toSubmodule))
        (G := K)).ker)
      Φ hΦ_cont hU_open (hΦY₀.symm ▸ hξU)
  refine ⟨Φ Yq, (m : ℝ), Nat.cast_pos.mpr hm_pos, hΦYq, ?_⟩
  have hY1 :
      lieExp (I := 𝓘(ℝ, (TauCeti.Lie.lieSubalgebraOfSubgroup (I := IG) K).toSubmodule))
        ((m : ℝ) • Yq) = (1 : K) :=
    TauCeti.mem_ker_lieExpAddMonoidHom.mp hker_mem
  have hmap :
      d.subtypeVal
        (lieExp (I := 𝓘(ℝ, (TauCeti.Lie.lieSubalgebraOfSubgroup (I := IG) K).toSubmodule))
          ((m : ℝ) • Yq)) =
      lieExp (I := IG) (lieMap d.subtypeVal ((m : ℝ) • Yq)) :=
    map_lieExp d.subtypeVal ((m : ℝ) • Yq)
  rw [hY1, map_one] at hmap
  have hexp_eq : lieExp (I := IG) (lieMap d.subtypeVal ((m : ℝ) • Yq)) =
      mulInvariantExp (I := IG) ((m : ℝ) • Φ Yq) := by
    have h1 := lieExp_eq_mulInvariantExp (I := IG) (G := G) (lieMap d.subtypeVal ((m : ℝ) • Yq))
    have h2 : leftInvariantDerivationEquivGroupLieAlgebra (I := IG) (G := G)
        BoundarylessManifold.isInteriorPoint (lieMap d.subtypeVal ((m : ℝ) • Yq)) =
        (m : ℝ) • Φ Yq := Φ.map_smul (m : ℝ) Yq
    exact h1.trans (congrArg _ h2)
  exact hexp_eq.symm.trans hmap.symm

/-- The closure of a precompact one-parameter subgroup in a Lie group is a torus. -/
theorem isTorus_closedOneParameterSubgroup_of_isCompact
    (ξ : GroupLieAlgebra IG G)
    (hpre :
      let _ : T2Space G := IG.t2Space_of_lieGroup ∞
      IsCompact (closure (Set.range fun t : ℝ ↦ mulInvariantExp (I := IG) (t • ξ)))) :
    let _ : T2Space G := IG.t2Space_of_lieGroup ∞
    let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
    TauCeti.Lie.IsTorus (TauCeti.Lie.closedOneParameterSubgroup (I := IG) ξ) := by
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  exact
    { isCompact := by
        rw [TauCeti.Lie.coe_closedOneParameterSubgroup]
        exact hpre
      isConnected := TauCeti.Lie.isConnected_closedOneParameterSubgroup ξ
      isMulCommutative := inferInstance }

end TorusHelpers

section TorusAndCompact

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [hLG : LieGroup IG ∞ G]
  [MulAction G M] [hSM : ContMDiffSMul IG I ∞ G M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem exists_periodic_flow_of_exp_eq_one
    (hiso : ∀ (a : G) (x : M) (u v : TangentSpace I x),
      g (a • x) (mfderiv I I (fun y : M ↦ a • y) x u) (mfderiv I I (fun y : M ↦ a • y) x v) =
        g x u v)
    {ξ : GroupLieAlgebra IG G} {T : ℝ}
    (hper_exp :
      let _ : T2Space G := IG.t2Space_of_lieGroup ∞
      mulInvariantExp (I := IG) (T • ξ) = 1) :
    ∃ ψ : ℝ → g.PseudoIsom,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ ψ p.1 p.2) ∧
      ψ 0 = 1 ∧ (∀ s t : ℝ, ψ (s + t) = ψ s * ψ t) ∧ (∀ t : ℝ, ψ (t + T) = ψ t) ∧
      ∀ p : M, flowGenerator ψ p = TauCeti.fundamentalVectorField I ξ p := by
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  let ρ : G → g.PseudoIsom := fun a ↦
    { toDiffeomorph :=
        { toEquiv := MulAction.toPerm a
          contMDiff_toFun := ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := I) a
          contMDiff_invFun := ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := I) a⁻¹ }
      apply_mfderiv' := fun x u v ↦ hiso a x u v }
  let ψ : ℝ → g.PseudoIsom := fun t ↦ ρ (mulInvariantExp (I := IG) (t • ξ))
  have hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ ψ p.1 p.2) := by
    have hexp : ContMDiff (𝓘(ℝ, ℝ).prod I) IG ∞
        (fun p : ℝ × M ↦ mulInvariantExp (I := IG) (p.1 • ξ)) :=
      (contMDiff_mulInvariantExp_smul (I := IG) (G := G) ξ).comp contMDiff_fst
    exact ContMDiffSMul.contMDiff_smul.comp (hexp.prodMk contMDiff_snd)
  have h0 : ψ 0 = 1 := PseudoRiemannianIsometry.ext fun x ↦ by
    change mulInvariantExp (I := IG) ((0 : ℝ) • ξ) • x = x; simp
  have hadd : ∀ s t : ℝ, ψ (s + t) = ψ s * ψ t := fun s t ↦ PseudoRiemannianIsometry.ext fun x ↦ by
    change mulInvariantExp (I := IG) ((s + t) • ξ) • x =
      mulInvariantExp (I := IG) (s • ξ) • (mulInvariantExp (I := IG) (t • ξ) • x)
    rw [mulInvariantExp_add_smul, mul_smul]
  have hper : ∀ t : ℝ, ψ (t + T) = ψ t := fun t ↦ PseudoRiemannianIsometry.ext fun x ↦ by
    change mulInvariantExp (I := IG) ((t + T) • ξ) • x = mulInvariantExp (I := IG) (t • ξ) • x
    rw [mulInvariantExp_add_smul, hper_exp, mul_one]
  refine ⟨ψ, hψ, h0, hadd, hper, fun p ↦ ?_⟩
  have hic := TauCeti.isMIntegralCurve_mulInvariantExp_smul_smul (I := IG) (I' := I) ξ p 0
  have h1 := DFunLike.congr_fun hic.mfderiv 1
  have h0p : mulInvariantExp (I := IG) ((0 : ℝ) • ξ) • p = p := by simp
  have hcv : (flowGenerator ψ p : E) =
      (mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ ↦ mulInvariantExp (I := IG) (t • ξ) • p) 0 (1 : ℝ) : E) :=
    curveVelocity_apply (I := I) (γ := fun t : ℝ ↦ ψ t p) (t := 0)
  have hrhs : ((1 : ℝ →L[ℝ] ℝ).smulRight (TauCeti.fundamentalVectorField I ξ
      (mulInvariantExp (I := IG) ((0 : ℝ) • ξ) • p)) (1 : ℝ) : E) =
      (TauCeti.fundamentalVectorField I ξ p : E) := by
    have hsm : ((1 : ℝ) • TauCeti.fundamentalVectorField I ξ
        (mulInvariantExp (I := IG) ((0 : ℝ) • ξ) • p) : E) =
        (TauCeti.fundamentalVectorField I ξ (mulInvariantExp (I := IG) ((0 : ℝ) • ξ) • p) : E) :=
      one_smul ℝ _
    exact hsm.trans (congrArg (fun y : M ↦ (TauCeti.fundamentalVectorField I ξ y : E)) h0p)
  exact hcv.trans ((congrArg (fun v ↦ (v : E)) h1).trans hrhs)

omit [FiniteDimensional ℝ E] [CompactSpace M] in
private theorem exists_fundamentalVectorField_ne_zero_of_ne_zero [FaithfulSMul G M]
    {ξ : GroupLieAlgebra IG G} (hξ : ξ ≠ 0) :
    ∃ p : M, TauCeti.fundamentalVectorField I ξ p ≠ 0 := by
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  let _ : ContMDiffSMul IG I 2 G M :=
    ContMDiffSMul.of_le (M := M) (show (2 : ℕ∞ω) ≤ ∞ by simp)
  by_contra hall
  push Not at hall
  have hfix : ∀ t : ℝ, mulInvariantExp (I := IG) (t • ξ) = 1 := fun t ↦
    eq_of_smul_eq_smul fun p : M ↦ by
      rw [one_smul]
      exact (TauCeti.mulInvariantExp_smul_smul_eq_iff (I := IG) (I' := I)).mpr (hall p) t
  have hconst : (fun t : ℝ ↦ mulInvariantExp (I := IG) (t • ξ)) = fun _ ↦ (1 : G) := funext hfix
  have hd := (hasMFDerivAt_mulInvariantExp_smul_zero (I := IG) (G := G) ξ).mfderiv
  rw [hconst, mfderiv_const] at hd
  change (0 : ℝ →L[ℝ] GroupLieAlgebra IG G) = (1 : ℝ →L[ℝ] ℝ).smulRight ξ at hd
  have hv := congrArg (fun F : ℝ →L[ℝ] GroupLieAlgebra IG G ↦ F (1 : ℝ)) hd
  exact hξ (by simpa using hv.symm)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M]
  [FiniteDimensional ℝ EG] [LieGroup IG ∞ G] [ContMDiffSMul IG I ∞ G M] in
private theorem continuous_apply_fundamentalVectorField (p : M) :
    Continuous (fun η : GroupLieAlgebra IG G ↦
      g p (TauCeti.fundamentalVectorField I η p) (TauCeti.fundamentalVectorField I η p)) := by
  let eval : GroupLieAlgebra IG G →L[ℝ] TangentSpace I p :=
    mfderiv IG I (fun a : G ↦ a • p) 1
  let gp : E →L[ℝ] E →L[ℝ] ℝ := g p
  have heval_cont : Continuous (fun η : GroupLieAlgebra IG G ↦ (eval η : E)) := eval.continuous
  have hpair : Continuous (fun η : GroupLieAlgebra IG G ↦ gp (eval η) (eval η)) :=
    gp.continuous₂.comp (heval_cont.prodMk heval_cont)
  exact hpair.congr fun η ↦ by
    rw [TauCeti.fundamentalVectorField_apply]
    rfl

include hLG hSM in
/-- **Closed geodesic from a nontrivial torus acting faithfully by isometries on compact
`(M, g)`**. -/
theorem hasClosedPseudoGeodesic_of_isTorus [FaithfulSMul G M]
    (hiso : ∀ (a : G) (x : M) (u v : TangentSpace I x),
      g (a • x) (mfderiv I I (fun y : M ↦ a • y) x u) (mfderiv I I (fun y : M ↦ a • y) x v) =
        g x u v)
    {K : Subgroup G} (hK : TauCeti.Lie.IsTorus K) (hne : K ≠ ⊥) :
    g.HasClosedPseudoGeodesic := by
  obtain ⟨ξ, hξ_ne, hexp1⟩ := exists_periodic_in_torus_of_ne_bot (IG := IG) hK hne
  obtain ⟨p₁, hp₁⟩ :=
    exists_fundamentalVectorField_ne_zero_of_ne_zero (IG := IG) (I := I) (M := M) hξ_ne
  obtain ⟨ψ, hψ, h0, hadd, hper, hgen⟩ := g.exists_periodic_flow_of_exp_eq_one hiso
    (T := 1) (by simpa only [one_smul] using hexp1)
  exact g.hasClosedPseudoGeodesic_of_periodicFlow ψ zero_lt_one hψ h0 hadd hper
    ⟨p₁, by rw [hgen p₁]; exact hp₁⟩

/-- **Torus rational approximation (spacelike case)**: if `ξ` generates a one-parameter subgroup
contained in a torus `K ≤ G` and its fundamental Killing field is spacelike at some point `p`,
then `(M, g)` admits a spacelike closed pseudo-Riemannian geodesic. -/
theorem hasSpacelikeClosedPseudoGeodesic_of_isTorus
    (hiso : ∀ (a : G) (x : M) (u v : TangentSpace I x),
      g (a • x) (mfderiv I I (fun y : M ↦ a • y) x u) (mfderiv I I (fun y : M ↦ a • y) x v) =
        g x u v)
    {K : Subgroup G} (hK : TauCeti.Lie.IsTorus K)
    {ξ : GroupLieAlgebra IG G}
    (hξ :
      let _ : T2Space G := IG.t2Space_of_lieGroup ∞
      ∀ t : ℝ, mulInvariantExp (I := IG) (t • ξ) ∈ K)
    {p : M}
    (hsp : 0 < g p (TauCeti.fundamentalVectorField I ξ p) (TauCeti.fundamentalVectorField I ξ p)) :
    g.HasSpacelikeClosedPseudoGeodesic := by
  let U : Set (GroupLieAlgebra IG G) :=
    {η | 0 < g p (TauCeti.fundamentalVectorField I η p) (TauCeti.fundamentalVectorField I η p)}
  have hU_open : IsOpen U := isOpen_lt continuous_const
    (g.continuous_apply_fundamentalVectorField (IG := IG) (G := G) p)
  obtain ⟨η, T, hT, hηU, hexp1⟩ := exists_periodic_approx_in_torus (IG := IG) hK hξ hU_open hsp
  obtain ⟨ψ, hψ, h0, hadd, hper, hgen⟩ := g.exists_periodic_flow_of_exp_eq_one hiso (T := T) hexp1
  exact g.hasSpacelikeClosedPseudoGeodesic_of_periodicFlow ψ hT hψ h0 hadd hper
    ⟨p, by rw [hgen p]; exact hηU⟩

/-- **Torus rational approximation (timelike case)**: if `ξ` generates a one-parameter subgroup
contained in a torus `K ≤ G` and its fundamental Killing field is timelike at some point `p`,
then `(M, g)` admits a timelike closed pseudo-Riemannian geodesic. -/
theorem hasTimelikeClosedPseudoGeodesic_of_isTorus
    (hiso : ∀ (a : G) (x : M) (u v : TangentSpace I x),
      g (a • x) (mfderiv I I (fun y : M ↦ a • y) x u) (mfderiv I I (fun y : M ↦ a • y) x v) =
        g x u v)
    {K : Subgroup G} (hK : TauCeti.Lie.IsTorus K)
    {ξ : GroupLieAlgebra IG G}
    (hξ :
      let _ : T2Space G := IG.t2Space_of_lieGroup ∞
      ∀ t : ℝ, mulInvariantExp (I := IG) (t • ξ) ∈ K)
    {p : M}
    (hti : g p (TauCeti.fundamentalVectorField I ξ p) (TauCeti.fundamentalVectorField I ξ p) < 0) :
    g.HasTimelikeClosedPseudoGeodesic := by
  let U : Set (GroupLieAlgebra IG G) :=
    {η | g p (TauCeti.fundamentalVectorField I η p) (TauCeti.fundamentalVectorField I η p) < 0}
  have hU_open : IsOpen U := isOpen_lt
    (g.continuous_apply_fundamentalVectorField (IG := IG) (G := G) p) continuous_const
  obtain ⟨η, T, hT, hηU, hexp1⟩ := exists_periodic_approx_in_torus (IG := IG) hK hξ hU_open hti
  obtain ⟨ψ, hψ, h0, hadd, hper, hgen⟩ := g.exists_periodic_flow_of_exp_eq_one hiso (T := T) hexp1
  exact g.hasTimelikeClosedPseudoGeodesic_of_periodicFlow ψ hT hψ h0 hadd hper
    ⟨p, by rw [hgen p]; exact hηU⟩

/-- **Precompact one-parameter subgroup lemma (general case)**: if `ξ ∈ 𝔤` generates a precompact
one-parameter subgroup of `G` and its fundamental Killing field is somewhere nonzero, then `(M, g)`
admits a closed pseudo-Riemannian geodesic. -/
theorem hasClosedPseudoGeodesic_of_precompactOneParam [FaithfulSMul G M]
    (hiso : ∀ (a : G) (x : M) (u v : TangentSpace I x),
      g (a • x) (mfderiv I I (fun y : M ↦ a • y) x u) (mfderiv I I (fun y : M ↦ a • y) x v) =
        g x u v)
    {ξ : GroupLieAlgebra IG G}
    (hpre :
      let _ : T2Space G := IG.t2Space_of_lieGroup ∞
      IsCompact (closure (Set.range fun t : ℝ ↦ mulInvariantExp (I := IG) (t • ξ))))
    (hnt : ∃ p : M, TauCeti.fundamentalVectorField I ξ p ≠ 0) :
    g.HasClosedPseudoGeodesic := by
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  have hT : TauCeti.Lie.IsTorus (TauCeti.Lie.closedOneParameterSubgroup (I := IG) ξ) :=
    isTorus_closedOneParameterSubgroup_of_isCompact ξ hpre
  have hne : TauCeti.Lie.closedOneParameterSubgroup (I := IG) ξ ≠ ⊥ := by
    intro hbot
    obtain ⟨p, hp⟩ := hnt
    have hfix : ∀ t : ℝ, mulInvariantExp (I := IG) (t • ξ) = 1 := fun t ↦ by
      have hm := TauCeti.Lie.mulInvariantExp_smul_mem_closedOneParameterSubgroup (I := IG) ξ t
      rw [hbot, Subgroup.mem_bot] at hm
      exact hm
    have hconst : (fun t : ℝ ↦ mulInvariantExp (I := IG) (t • ξ) • p) = fun _ ↦ p :=
      funext fun t ↦ by rw [hfix t, one_smul]
    have hic := TauCeti.isMIntegralCurve_mulInvariantExp_smul_smul (I := IG) (I' := I) ξ p 0
    have hd := DFunLike.congr_fun hic.mfderiv 1
    rw [hconst, mfderiv_const] at hd
    have h0 : (1 : ℝ) • TauCeti.fundamentalVectorField I ξ p = 0 := hd.symm
    rw [one_smul] at h0
    exact hp h0
  exact g.hasClosedPseudoGeodesic_of_isTorus (IG := IG) (G := G) hiso hT hne

/-- **Precompact one-parameter subgroup lemma (spacelike case)**: if `ξ ∈ 𝔤` generates a precompact
one-parameter subgroup and its fundamental Killing field is spacelike at some point `p`, then
`(M, g)` admits a spacelike closed pseudo-Riemannian geodesic. -/
theorem hasSpacelikeClosedPseudoGeodesic_of_precompactOneParam
    (hiso : ∀ (a : G) (x : M) (u v : TangentSpace I x),
      g (a • x) (mfderiv I I (fun y : M ↦ a • y) x u) (mfderiv I I (fun y : M ↦ a • y) x v) =
        g x u v)
    {ξ : GroupLieAlgebra IG G}
    (hpre :
      let _ : T2Space G := IG.t2Space_of_lieGroup ∞
      IsCompact (closure (Set.range fun t : ℝ ↦ mulInvariantExp (I := IG) (t • ξ))))
    {p : M}
    (hsp : 0 < g p (TauCeti.fundamentalVectorField I ξ p) (TauCeti.fundamentalVectorField I ξ p)) :
    g.HasSpacelikeClosedPseudoGeodesic := by
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  exact g.hasSpacelikeClosedPseudoGeodesic_of_isTorus hiso
    (isTorus_closedOneParameterSubgroup_of_isCompact ξ hpre)
    (fun t ↦ TauCeti.Lie.mulInvariantExp_smul_mem_closedOneParameterSubgroup (I := IG) ξ t) hsp

/-- **Precompact one-parameter subgroup lemma (timelike case)**: if `ξ ∈ 𝔤` generates a precompact
one-parameter subgroup and its fundamental Killing field is timelike at some point `p`, then
`(M, g)` admits a timelike closed pseudo-Riemannian geodesic. -/
theorem hasTimelikeClosedPseudoGeodesic_of_precompactOneParam
    (hiso : ∀ (a : G) (x : M) (u v : TangentSpace I x),
      g (a • x) (mfderiv I I (fun y : M ↦ a • y) x u) (mfderiv I I (fun y : M ↦ a • y) x v) =
        g x u v)
    {ξ : GroupLieAlgebra IG G}
    (hpre :
      let _ : T2Space G := IG.t2Space_of_lieGroup ∞
      IsCompact (closure (Set.range fun t : ℝ ↦ mulInvariantExp (I := IG) (t • ξ))))
    {p : M}
    (hti : g p (TauCeti.fundamentalVectorField I ξ p) (TauCeti.fundamentalVectorField I ξ p) < 0) :
    g.HasTimelikeClosedPseudoGeodesic := by
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  exact g.hasTimelikeClosedPseudoGeodesic_of_isTorus hiso
    (isTorus_closedOneParameterSubgroup_of_isCompact ξ hpre)
    (fun t ↦ TauCeti.Lie.mulInvariantExp_smul_mem_closedOneParameterSubgroup (I := IG) ξ t) hti

/-! ### 6. Compact Lie Group Base Case (under standard Lean axioms) -/

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- **Surjectivity of the orbit differential for a transitive smooth Lie group action**: if a
Lindelöf finite-dimensional real Lie group `G` acts smoothly and transitively on a smooth
finite-dimensional manifold `M`, then for every `p₀ : M` the fundamental vector field evaluation
`ξ ↦ ξ_M(p₀)` is surjective onto `TangentSpace I p₀`. -/
theorem surjective_fundamentalVectorField_of_transitive [IG.Boundaryless] [LindelofSpace G]
    [MulAction.IsPretransitive G M] (p₀ : M) :
    Surjective (fun ξ : GroupLieAlgebra IG G ↦ TauCeti.fundamentalVectorField I ξ p₀) := by
  let orb : G → M := fun a ↦ a • p₀
  have horb_sm : ContMDiff IG I ∞ orb := ContMDiffSMul.contMDiff_smul_const p₀
  have horb_surj : Surjective orb := fun y ↦ MulAction.exists_smul_eq G p₀ y
  have hreg_iff : ∀ a : G,
      IsRegularPoint IG I orb a ↔ IsRegularPoint IG I orb 1 := fun a ↦ by
    let da : M ≃ₘ^∞⟮I, I⟯ M :=
      { toEquiv := MulAction.toPerm a
        contMDiff_toFun := ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := I) a
        contMDiff_invFun := ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := I) a⁻¹ }
    let La : G ≃ₘ^∞⟮IG, IG⟯ G :=
      { toEquiv := Equiv.mulLeft a
        contMDiff_toFun := contMDiff_mul_left
        contMDiff_invFun := contMDiff_mul_left }
    have hcomp : orb ∘ (La : G → G) = (da : M → M) ∘ orb := funext fun b ↦ mul_smul a b p₀
    have hLa1 : La 1 = a := mul_one a
    have hda_md : MDifferentiableAt I I da (orb 1) :=
      (da.contMDiff (orb 1)).mdifferentiableAt (by simp)
    have hLa_md : MDifferentiableAt IG IG La 1 := (La.contMDiff 1).mdifferentiableAt (by simp)
    have horb_a : MDifferentiableAt IG I orb a := (horb_sm a).mdifferentiableAt (by simp)
    have horb_1 : MDifferentiableAt IG I orb 1 := (horb_sm 1).mdifferentiableAt (by simp)
    have hmf_pt : ∀ u : TangentSpace IG 1,
        (mfderiv IG I orb a (mfderiv IG IG La 1 u) : E) =
          (mfderiv I I da (orb 1) (mfderiv IG I orb 1 u) : E) := fun u ↦ by
      have h1 := mfderiv_comp_apply_of_eq (1 : G) horb_a hLa_md hLa1 u
      have h2 := mfderiv_comp_apply_of_eq (1 : G) hda_md horb_1 rfl u
      have hcongr := DFunLike.congr_fun (mfderiv_congr (I := IG) (I' := I) (x := (1 : G)) hcomp) u
      exact (congrArg (fun v ↦ (v : E)) h1.symm).trans
        ((congrArg (fun v ↦ (v : E)) hcongr).trans (congrArg (fun v ↦ (v : E)) h2))
    have hLa_surj : Surjective (mfderiv IG IG La 1) := fun w ↦
      ⟨mfderiv IG IG La.symm (La 1) w,
        Diffeomorph.mfderiv_apply_mfderiv_symm_apply La (by simp) 1 w⟩
    have hda_surj : Surjective (mfderiv I I da (orb 1)) := fun w ↦
      ⟨mfderiv I I da.symm (da (orb 1)) w,
        Diffeomorph.mfderiv_apply_mfderiv_symm_apply da (by simp) (orb 1) w⟩
    have hda_inj : Injective (mfderiv I I da (orb 1)) := fun v₁ v₂ h ↦ by
      have h1 := Diffeomorph.mfderiv_symm_apply_mfderiv_apply da (by simp) (orb 1) v₁
      have h2 := Diffeomorph.mfderiv_symm_apply_mfderiv_apply da (by simp) (orb 1) v₂
      rw [← h1, ← h2, h]
    simp only [TauCeti.isRegularPoint_iff]
    constructor
    · intro ha_surj v
      obtain ⟨w, hw⟩ := ha_surj (mfderiv I I da (orb 1) v)
      obtain ⟨u, rfl⟩ := hLa_surj w
      exact ⟨u, hda_inj ((hmf_pt u).symm.trans hw)⟩
    · intro h1_surj v
      obtain ⟨w, hw⟩ := hda_surj v
      obtain ⟨u, hu⟩ := h1_surj w
      refine ⟨mfderiv IG IG La 1 u, ?_⟩
      exact (hmf_pt u).trans (by rw [hu, hw])
  have hreg1 : IsRegularPoint IG I orb 1 := by
    have hdense : Dense {y : M | TauCeti.IsRegularValue IG I orb y} :=
      horb_sm.dense_isRegularValue (by simp)
    obtain ⟨y, -, hy⟩ := hdense.inter_open_nonempty univ isOpen_univ ⟨p₀, mem_univ p₀⟩
    obtain ⟨a, ha⟩ := horb_surj y
    exact (hreg_iff a).mp (TauCeti.IsRegularValue.isRegularPoint hy ha)
  intro v
  obtain ⟨ξ, hξ⟩ := TauCeti.isRegularPoint_iff.mp hreg1 v
  exact ⟨ξ, (TauCeti.fundamentalVectorField_apply ξ p₀).trans hξ⟩

/-- **Compact Lie group base case (spacelike) (under standard Lean axioms)**: if a compact
  finite-dimensional real
Lie group `G` acts smoothly and transitively by isometries on compact `(M, g)`, and `g` has
positive inertia index `≥ 1` at `p₀`, then `(M, g)` admits a spacelike closed geodesic. -/
theorem hasSpacelikeClosedPseudoGeodesic_of_compactLieGroup [IG.Boundaryless] [CompactSpace G]
    [MulAction.IsPretransitive G M]
    (hiso : ∀ (a : G) (x : M) (u v : TangentSpace I x),
      g (a • x) (mfderiv I I (fun y : M ↦ a • y) x u) (mfderiv I I (fun y : M ↦ a • y) x v) =
        g x u v)
    (p₀ : M) (hpos : 1 ≤ (g.signature p₀).1) :
    g.HasSpacelikeClosedPseudoGeodesic := by
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  let Q : QuadraticForm ℝ (TangentSpace I p₀) := (g p₀).toBilinForm.toQuadraticMap
  have hnot_nonpos : ¬ ∀ v : TangentSpace I p₀, Q v ≤ 0 := by
    intro hle
    have h0 : sigPos Q = 0 := (QuadraticForm.forall_nonpos_iff_sigPos_eq_zero Q).mp hle
    have hpos' : 1 ≤ sigPos Q := by simpa only [g.signature_fst p₀] using hpos
    omega
  push Not at hnot_nonpos
  obtain ⟨v, hv⟩ := hnot_nonpos
  obtain ⟨ξ, hξ⟩ :=
    surjective_fundamentalVectorField_of_transitive (IG := IG) (G := G) (I := I) p₀ v
  have hξ' : TauCeti.fundamentalVectorField I ξ p₀ = v := hξ
  have hpre : IsCompact (closure (Set.range fun t : ℝ ↦ mulInvariantExp (I := IG) (t • ξ))) :=
    isClosed_closure.isCompact
  exact g.hasSpacelikeClosedPseudoGeodesic_of_precompactOneParam hiso hpre (p := p₀)
    (by rw [hξ']; exact hv)

/-- **Compact Lie group base case (timelike) (under standard Lean axioms)**: if a compact
  finite-dimensional real
Lie group `G` acts smoothly and transitively by isometries on compact `(M, g)`, and `g` has
negative inertia index `≥ 1` at `p₀`, then `(M, g)` admits a timelike closed geodesic. -/
theorem hasTimelikeClosedPseudoGeodesic_of_compactLieGroup [IG.Boundaryless] [CompactSpace G]
    [MulAction.IsPretransitive G M]
    (hiso : ∀ (a : G) (x : M) (u v : TangentSpace I x),
      g (a • x) (mfderiv I I (fun y : M ↦ a • y) x u) (mfderiv I I (fun y : M ↦ a • y) x v) =
        g x u v)
    (p₀ : M) (hneg : 1 ≤ (g.signature p₀).2) :
    g.HasTimelikeClosedPseudoGeodesic := by
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  let Q : QuadraticForm ℝ (TangentSpace I p₀) := (g p₀).toBilinForm.toQuadraticMap
  have hnot_nonneg : ¬ ∀ v : TangentSpace I p₀, 0 ≤ Q v := by
    intro hge
    have h0 : sigNeg Q = 0 := (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero Q).mp hge
    have hneg' : 1 ≤ sigNeg Q := by simpa only [g.signature_snd p₀] using hneg
    omega
  push Not at hnot_nonneg
  obtain ⟨v, hv⟩ := hnot_nonneg
  obtain ⟨ξ, hξ⟩ :=
    surjective_fundamentalVectorField_of_transitive (IG := IG) (G := G) (I := I) p₀ v
  have hξ' : TauCeti.fundamentalVectorField I ξ p₀ = v := hξ
  have hpre : IsCompact (closure (Set.range fun t : ℝ ↦ mulInvariantExp (I := IG) (t • ξ))) :=
    isClosed_closure.isCompact
  exact g.hasTimelikeClosedPseudoGeodesic_of_precompactOneParam hiso hpre (p := p₀)
    (by rw [hξ']; exact hv)

/-- **Compact Lie group base case (unconditional) (under standard Lean axioms)**: if a compact
  finite-dimensional
real Lie group `G` acts smoothly and transitively by isometries on compact `(M, g)` of dimension
`≥ 1` with `p₀ : M`, then `(M, g)` admits a closed pseudo-Riemannian geodesic. -/
theorem hasClosedPseudoGeodesic_of_compactLieGroup [IG.Boundaryless] [CompactSpace G]
    [MulAction.IsPretransitive G M]
    (hiso : ∀ (a : G) (x : M) (u v : TangentSpace I x),
      g (a • x) (mfderiv I I (fun y : M ↦ a • y) x u) (mfderiv I I (fun y : M ↦ a • y) x v) =
        g x u v)
    (p₀ : M) (hdim : 1 ≤ Module.finrank ℝ E) :
    g.HasClosedPseudoGeodesic := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let e := (trivializationAt E (TangentSpace I) p₀).continuousLinearEquivAt ℝ p₀
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p₀)
  let _ : FiniteDimensional ℝ (TangentSpace I p₀) := e.symm.toLinearEquiv.finiteDimensional
  let Q : QuadraticForm ℝ (TangentSpace I p₀) := (g p₀).toBilinForm.toQuadraticMap
  have hnd : Q.Nondegenerate :=
    (g.nondegenerate p₀).toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp (g.symm p₀))
  have hsum : sigPos Q + sigNeg Q = Module.finrank ℝ E := by
    have h := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q hnd
    rwa [e.toLinearEquiv.finrank_eq] at h
  have hpos_or_neg : 1 ≤ (g.signature p₀).1 ∨ 1 ≤ (g.signature p₀).2 := by
    rw [g.signature_fst p₀, g.signature_snd p₀]
    change 1 ≤ sigPos Q ∨ 1 ≤ sigNeg Q
    omega
  rcases hpos_or_neg with hp | hn
  · exact (g.hasSpacelikeClosedPseudoGeodesic_of_compactLieGroup (IG := IG) (G := G) hiso p₀ hp
      ).hasClosedPseudoGeodesic
  · exact (g.hasTimelikeClosedPseudoGeodesic_of_compactLieGroup (IG := IG) (G := G) hiso p₀ hn
      ).hasClosedPseudoGeodesic

end TorusAndCompact

/-! ### 7. Nontrivial Witness -/

section Witness

/-- Smooth `1`-periodic isometric rotation flow on
`(AddCircle 1, circleRiemannianNondegenerateMetric)` instantiating
`isPseudoKillingField_of_isometricFlow` and `hasSpacelikeClosedPseudoGeodesic_of_periodicFlow`. -/
def circleRotationFlow (t : ℝ) : circleRiemannianNondegenerateMetric.PseudoIsom where
  toDiffeomorph :=
    { toEquiv := Equiv.addLeft (t : AddCircle (1 : ℝ))
      contMDiff_toFun := contMDiff_add_left (I := 𝓘(ℝ)) (G := AddCircle (1 : ℝ))
        (a := (t : AddCircle (1 : ℝ)))
      contMDiff_invFun := contMDiff_add_left (I := 𝓘(ℝ)) (G := AddCircle (1 : ℝ))
        (a := -(t : AddCircle (1 : ℝ))) }
  apply_mfderiv' x u v := by
    change circleRiemannianNondegenerateMetric ((t : AddCircle (1 : ℝ)) + x)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun y : AddCircle (1 : ℝ) ↦ (t : AddCircle (1 : ℝ)) + y) x u)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun y : AddCircle (1 : ℝ) ↦ (t : AddCircle (1 : ℝ)) + y) x v) =
      circleRiemannianNondegenerateMetric x u v
    have hfun : (fun y : AddCircle (1 : ℝ) ↦ (t : AddCircle (1 : ℝ)) + y) =
        (· + (t : AddCircle (1 : ℝ))) := funext fun y ↦ add_comm _ _
    rw [hfun, AddCircle.mfderiv_add_right 1 (t : AddCircle (1 : ℝ)) x]
    rw [circleRiemannianNondegenerateMetric_apply, circleRiemannianNondegenerateMetric_apply]
    rfl

theorem circleRotationFlow_def (t : ℝ) (x : AddCircle (1 : ℝ)) :
    circleRotationFlow t x = (t : AddCircle (1 : ℝ)) + x := rfl

@[simp, grind =]
theorem circleRotationFlow_apply (t : ℝ) (x : AddCircle (1 : ℝ)) :
    circleRotationFlow t x = (t : AddCircle (1 : ℝ)) + x := rfl

/-- `[Nontrivial]` witness: the unit circle `AddCircle 1` with `circleRiemannianNondegenerateMetric`
is nontrivial, compact, and admits a nontrivial `1`-periodic smooth isometric flow whose generator
is a spacelike Killing vector field yielding a spacelike closed geodesic via
`hasSpacelikeClosedPseudoGeodesic_of_periodicFlow`. -/
theorem circleRotationFlow_witness :
    Nontrivial (AddCircle (1 : ℝ)) ∧
      circleRiemannianNondegenerateMetric.IsPseudoKillingField
        (flowGenerator circleRotationFlow) ∧
      circleRiemannianNondegenerateMetric.HasSpacelikeClosedPseudoGeodesic := by
  have hnt : Nontrivial (AddCircle (1 : ℝ)) := by
    refine ⟨(0 : AddCircle (1 : ℝ)), ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), fun h ↦ ?_⟩
    have hmem : (1 / 2 : ℝ) ∈ AddSubgroup.zmultiples (1 : ℝ) := by
      have h0 : ((0 : ℝ) : AddCircle (1 : ℝ)) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := h
      rw [QuotientAddGroup.eq, neg_zero, zero_add] at h0
      exact h0
    obtain ⟨k, hk⟩ := hmem
    dsimp only at hk
    rw [zsmul_eq_mul, mul_one] at hk
    have hk2 : (2 : ℝ) * (k : ℝ) = 1 := by linarith
    have hk_int : (2 : ℤ) * k = 1 := by exact_mod_cast hk2
    omega
  have hψ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun p : ℝ × AddCircle (1 : ℝ) ↦ circleRotationFlow p.1 p.2) := by
    have hcoe : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ ((↑) : ℝ → AddCircle (1 : ℝ)) :=
      (AddCircle.isLocalDiffeomorph_coe 1 ∞).contMDiff
    exact (hcoe.comp contMDiff_fst).add contMDiff_snd
  have h0 : circleRotationFlow 0 = 1 := PseudoRiemannianIsometry.ext fun x ↦ by
    change ((0 : ℝ) : AddCircle (1 : ℝ)) + x = x; simp
  have hadd : ∀ s t : ℝ, circleRotationFlow (s + t) = circleRotationFlow s * circleRotationFlow t :=
    fun s t ↦ PseudoRiemannianIsometry.ext fun x ↦ by
      change (((s + t : ℝ) : AddCircle (1 : ℝ)) + x) =
        (s : AddCircle (1 : ℝ)) + ((t : AddCircle (1 : ℝ)) + x)
      rw [QuotientAddGroup.mk_add, add_assoc]
  have hper : ∀ t : ℝ, circleRotationFlow (t + 1) = circleRotationFlow t :=
    fun t ↦ PseudoRiemannianIsometry.ext fun x ↦ by
      change (((t + 1 : ℝ) : AddCircle (1 : ℝ)) + x) = (t : AddCircle (1 : ℝ)) + x
      rw [QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
  have hvel0 : (flowGenerator circleRotationFlow (0 : AddCircle (1 : ℝ)) : ℝ) = (1 : ℝ) := by
    have hfun : (fun t : ℝ ↦ circleRotationFlow t (0 : AddCircle (1 : ℝ))) =
        ((↑) : ℝ → AddCircle (1 : ℝ)) := funext fun t ↦ by simp
    have hcv : (flowGenerator circleRotationFlow (0 : AddCircle (1 : ℝ)) : ℝ) =
        (curveVelocity 𝓘(ℝ) ((↑) : ℝ → AddCircle (1 : ℝ)) 0 : ℝ) := by
      change (curveVelocity 𝓘(ℝ)
        (fun t : ℝ ↦ circleRotationFlow t (0 : AddCircle (1 : ℝ))) 0 : ℝ) = _
      rw [hfun]
    rw [hcv, curveVelocity_apply]
    exact (DFunLike.congr_fun (AddCircle.mfderiv_coe 1 (0 : ℝ)) (1 : ℝ)).trans rfl
  refine ⟨hnt,
    circleRiemannianNondegenerateMetric.isPseudoKillingField_of_isometricFlow
      circleRotationFlow hψ h0,
    circleRiemannianNondegenerateMetric.hasSpacelikeClosedPseudoGeodesic_of_periodicFlow
      circleRotationFlow zero_lt_one hψ h0 hadd hper ⟨(0 : AddCircle (1 : ℝ)), ?_⟩⟩
  rw [circleRiemannianNondegenerateMetric_apply, hvel0]
  norm_num

end Witness

end TauCeti.Manifold.ContMDiffNondegenerateMetric

end
end
